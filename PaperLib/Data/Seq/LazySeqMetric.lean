module

public import Mathlib.Data.Seq.Defs
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.OmegaCompletePartialOrder
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Data.Seq.Basic
import Mathlib.Data.Stream.Init
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Finite.Range
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Directed
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Basic.NNReal.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Prefix Domain and Baire Ultrametric on Potentially Infinite Sequences

This module develops both the order-theoretic (Scott domain) and metric-topological
(complete Baire ultrametric) structures on `Stream'.Seq α`, the type of finite or countably
infinite sequences over an arbitrary alphabet `α : Type u`, formalized under standard Lean axioms.

## Main results

1. **Prefix partial order, directed completeness, and algebraicity**:
   - `PaperLib.Data.Seq.SeqPrefixLE` and `PaperLib.Data.Seq.seqPrefixOrder`:
     the explicit prefix partial order on `Stream'.Seq α` (`s ⊑ t` iff every defined entry of `s`
     is preserved at the same index in `t`).
   - `PaperLib.Data.Seq.seqDirectedSup`, `PaperLib.Data.Seq.seqPrefixOrder_dcpo`,
     `PaperLib.Data.Seq.seqPrefixOrderOmegaCPO`, and
     `PaperLib.Data.Seq.get_ωSup_seqPrefixOrderOmegaCPO_eq_some_iff`: directed completeness
     (every nonempty directed family has an explicit least upper bound) and the induced `ω`-cpo
     structure with its entrywise `ωSup` characterization.
   - `PaperLib.Data.Seq.seqTrunc`, `PaperLib.Data.Seq.isLUB_range_seqTrunc`, and
     `PaperLib.Data.Seq.isCompactElement_seqPrefixOrder_iff_terminates`: every sequence is the
     directed supremum of its finite truncations, and the domain-theoretic compact elements are
     precisely the terminating (finite) sequences `Stream'.Seq.ofList l`.

2. **First-disagreement `2⁻ⁿ` Baire ultrametric, diagonal limit, and compactness**:
   - `PaperLib.Data.Seq.seqFirstDiffDist` and
     `PaperLib.Data.Seq.seqFirstDiffMetricSpace`: the `2⁻ⁿ` Baire ultrametric measuring
     the least index of disagreement between two sequences.
   - `PaperLib.Data.Seq.seqCauchyDiagonalLimit`,
     `PaperLib.Data.Seq.tendsto_seqCauchyDiagonalLimit`, and
     `PaperLib.Data.Seq.seqFirstDiff_completeUltrametric`: explicit diagonal-limit
     construction proving that `seqFirstDiffMetricSpace α` is a complete ultrametric space.
   - `PaperLib.Data.Seq.seqFirstDiff_compactSpace_of_finite` and
     `PaperLib.Data.Seq.seqFirstDiff_exists_subseq_tendsto_of_finite`: total boundedness
     via length-bounded finite truncations yields compactness and a sequential-compactness
     (König-type) extraction theorem whenever `[Finite α]`.

3. **Guarded sequence transformers and Banach fixed points**:
   - `PaperLib.Data.Seq.IsGuardedSeqMap`,
     `PaperLib.Data.Seq.isGuardedSeqMap_contractingWith`, and
     `PaperLib.Data.Seq.exists_unique_fixedPoint_of_isGuardedSeqMap`: every `k`-guarded
     map (`k ≥ 1`) is a `2⁻ᵏ`-contraction and hence admits a unique fixed point to which all
     orbit iterates converge.

4. **Non-vacuity witnesses**:
   - `Stream'.Seq.cons a` is `1`-guarded with unique fixed point `Stream'.Seq.ofStream
     (Stream'.const a)`.
   - `Stream'.Seq.ofList [a]` is compact, whereas `Stream'.Seq.ofStream (Stream'.const a)` is
     non-compact and strictly above every finite truncation.

All order and metric structures are provided as explicit definitions rather than global instances
on `Stream'.Seq α`, avoiding global instance pollution.

## References

* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, Chapters 8–9, doi:10.1017/cbo9780511809088, ISBN 0-521-78451-4.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer-Verlag, 1995, Chapter I, Section 2, doi:10.1007/978-1-4612-4190-4, ISBN 0-387-94374-9.
* P. America and J. Rutten, *Solving reflexive domain equations in a category of complete metric
  spaces*, Journal of Computer and System Sciences 39 (3), 1989, 343–375,
  doi:10.1016/0022-0000(89)90027-5.
* S. G. Matthews, *Partial Metric Topology*, Annals of the New York Academy of Sciences 728 (1),
  1994, 183–197, doi:10.1111/j.1749-6632.1994.tb44144.x.
-/

public section

namespace PaperLib.Data.Seq

universe u v

/-! ### Section 1: Prefix Partial Order, Directed Completeness, and Algebraicity -/

/-- The prefix order on `Stream'.Seq α`: `s` is a prefix of `t` if every defined entry of `s`
appears at the same index in `t`. -/
@[expose]
def SeqPrefixLE {α : Type u} (s t : Stream'.Seq α) : Prop :=
  ∀ n a, s.get? n = some a → t.get? n = some a

/-- Definitional characterization of `SeqPrefixLE`. -/
theorem seqPrefixLE_iff {α : Type u} {s t : Stream'.Seq α} :
    SeqPrefixLE s t ↔ ∀ n a, s.get? n = some a → t.get? n = some a :=
  Iff.rfl

/-- Reflexivity of the sequence prefix order. -/
@[simp]
theorem seqPrefixLE_refl {α : Type u} (s : Stream'.Seq α) : SeqPrefixLE s s :=
  fun _ _ h ↦ h

/-- Transitivity of the sequence prefix order. -/
theorem seqPrefixLE_trans {α : Type u} {s t u : Stream'.Seq α}
    (hst : SeqPrefixLE s t) (htu : SeqPrefixLE t u) : SeqPrefixLE s u :=
  fun n a hs ↦ htu n a (hst n a hs)

/-- Antisymmetry of the sequence prefix order. -/
theorem seqPrefixLE_antisymm {α : Type u} {s t : Stream'.Seq α}
    (hst : SeqPrefixLE s t) (hts : SeqPrefixLE t s) : s = t := by
  apply Stream'.Seq.ext
  intro n
  cases hs : s.get? n with
  | none =>
    cases ht : t.get? n with
    | none => rfl
    | some b =>
      have := hts n b ht
      rw [hs] at this
      exact absurd this (by simp)
  | some a =>
    exact (hst n a hs).symm

/-- The empty sequence `Stream'.Seq.nil` is the least element under `SeqPrefixLE`. -/
@[simp]
theorem nil_seqPrefixLE {α : Type u} (s : Stream'.Seq α) :
    SeqPrefixLE Stream'.Seq.nil s := by
  intro n a h
  rw [Stream'.Seq.get?_nil] at h
  exact absurd h (by simp)

/-- Only `Stream'.Seq.nil` is a prefix of `Stream'.Seq.nil`. -/
@[simp]
theorem seqPrefixLE_nil_iff {α : Type u} {s : Stream'.Seq α} :
    SeqPrefixLE s Stream'.Seq.nil ↔ s = Stream'.Seq.nil := by
  constructor
  · intro h
    exact seqPrefixLE_antisymm h (nil_seqPrefixLE s)
  · rintro rfl
    exact seqPrefixLE_refl _

/-- Prefix relation between two `cons` sequences reduces to head equality and tail prefix. -/
@[simp]
theorem seqPrefixLE_cons_iff {α : Type u} {a b : α} {s t : Stream'.Seq α} :
    SeqPrefixLE (Stream'.Seq.cons a s) (Stream'.Seq.cons b t) ↔ a = b ∧ SeqPrefixLE s t := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h 0 a (Stream'.Seq.get?_cons_zero a s)
      rw [Stream'.Seq.get?_cons_zero] at h0
      exact (Option.some.inj h0).symm
    · intro n x hx
      have hn := h (n + 1) x (by simpa [Stream'.Seq.get?_cons_succ] using hx)
      simpa [Stream'.Seq.get?_cons_succ] using hn
  · rintro ⟨rfl, hst⟩ n x hx
    cases n with
    | zero =>
      rw [Stream'.Seq.get?_cons_zero] at hx ⊢
      exact hx
    | succ m =>
      rw [Stream'.Seq.get?_cons_succ] at hx ⊢
      exact hst m x hx

/-- Prepending an element is monotone with respect to `SeqPrefixLE`. -/
theorem seqPrefixLE_cons {α : Type u} (a : α) {s t : Stream'.Seq α}
    (h : SeqPrefixLE s t) : SeqPrefixLE (Stream'.Seq.cons a s) (Stream'.Seq.cons a t) :=
  seqPrefixLE_cons_iff.mpr ⟨rfl, h⟩

/-- Mapping a function over sequences is monotone with respect to `SeqPrefixLE`. -/
theorem seqPrefixLE_map {α : Type u} {β : Type v} (f : α → β) {s t : Stream'.Seq α}
    (h : SeqPrefixLE s t) : SeqPrefixLE (s.map f) (t.map f) := by
  intro n b hb
  rw [Stream'.Seq.map_get?] at hb ⊢
  cases hs : s.get? n with
  | none =>
    rw [hs] at hb
    simp at hb
  | some a =>
    rw [hs] at hb
    rw [h n a hs]
    exact hb

/-- On finite lists embedded via `Stream'.Seq.ofList`, `SeqPrefixLE` coincides with
`List.IsPrefix`. -/
@[simp]
theorem seqPrefixLE_ofList_iff {α : Type u} {l₁ l₂ : List α} :
    SeqPrefixLE (Stream'.Seq.ofList l₁) (Stream'.Seq.ofList l₂) ↔ l₁ <+: l₂ := by
  constructor
  · intro h
    refine ⟨l₂.drop l₁.length, ?_⟩
    apply List.ext_getElem?
    intro i
    by_cases hi : i < l₁.length
    · rw [List.getElem?_append_left hi]
      have h1 : (Stream'.Seq.ofList l₁).get? i = some l₁[i] := by
        rw [Stream'.Seq.ofList_get?, List.getElem?_eq_getElem hi]
      have h2 := h i l₁[i] h1
      rw [Stream'.Seq.ofList_get?] at h2
      rw [List.getElem?_eq_getElem hi, h2]
    · have hge : l₁.length ≤ i := Nat.le_of_not_lt hi
      rw [List.getElem?_append_right hge, List.getElem?_drop, Nat.add_sub_cancel' hge]
  · rintro ⟨l₃, rfl⟩ n a ha
    rw [Stream'.Seq.ofList_get?] at ha ⊢
    have hlt : n < l₁.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at ha
      exact absurd ha (by simp)
    rw [List.getElem?_append_left hlt]
    exact ha

/-- Every non-terminating (infinite) sequence is maximal in the prefix order. -/
theorem seqPrefixLE_eq_of_not_terminates {α : Type u} {s t : Stream'.Seq α}
    (hst : SeqPrefixLE s t) (hinf : ¬ s.Terminates) : s = t := by
  apply Stream'.Seq.ext
  intro n
  have hsome : (s.get? n).isSome := Stream'.Seq.not_terminates_iff.mp hinf n
  rcases Option.isSome_iff_exists.mp hsome with ⟨a, ha⟩
  rw [ha, hst n a ha]

/-- Explicit prefix `PartialOrder` structure on `Stream'.Seq α` (not registered as a global
instance). -/
@[expose, instance_reducible]
def seqPrefixOrder (α : Type u) : PartialOrder (Stream'.Seq α) where
  le := SeqPrefixLE
  le_refl := seqPrefixLE_refl
  le_trans _ _ _ := seqPrefixLE_trans
  le_antisymm _ _ := seqPrefixLE_antisymm

/-- Unfolding the `≤` relation of `seqPrefixOrder`. -/
@[simp]
theorem seqPrefixOrder_le_iff {α : Type u} {s t : Stream'.Seq α} :
    (let _ : PartialOrder (Stream'.Seq α) := seqPrefixOrder α; s ≤ t) ↔ SeqPrefixLE s t := by
  rfl

private lemma eq_of_mem_directedOn_get? {α : Type u} {D : Set (Stream'.Seq α)}
    (hdir : DirectedOn SeqPrefixLE D) {s t : Stream'.Seq α} (hs : s ∈ D) (ht : t ∈ D)
    {n : ℕ} {a b : α} (hsa : s.get? n = some a) (htb : t.get? n = some b) : a = b := by
  rcases hdir s hs t ht with ⟨u, _, hsu, htu⟩
  have h1 := hsu n a hsa
  have h2 := htu n b htb
  rw [h1] at h2
  exact Option.some.inj h2

private lemma exists_seqDirectedSup {α : Type u} (D : Set (Stream'.Seq α))
    (hne : D.Nonempty) (hdir : DirectedOn SeqPrefixLE D) :
    ∃ u : Stream'.Seq α,
      (∀ n a, u.get? n = some a ↔ ∃ s ∈ D, s.get? n = some a) ∧
      (∃ s₀ ∈ D, SeqPrefixLE s₀ u) := by
  classical
  let f : Stream' (Option α) := fun n ↦
    if h : ∃ s ∈ D, (s.get? n).isSome then (Classical.choose h).get? n else none
  have hf : Stream'.IsSeq f := by
    intro n hn
    by_contra hne'
    have hex1 : ∃ s ∈ D, (s.get? (n + 1)).isSome := by
      by_contra hno
      have : f (n + 1) = none := by simp [f, hno]
      exact hne' this
    rcases hex1 with ⟨s, hsD, hs1⟩
    rcases Option.isSome_iff_exists.mp hs1 with ⟨a, hsa⟩
    rcases s.ge_stable (Nat.le_succ n) hsa with ⟨b, hsb⟩
    have hex0 : ∃ s ∈ D, (s.get? n).isSome := ⟨s, hsD, by simp [hsb]⟩
    have hf0 : f n = (Classical.choose hex0).get? n := by simp [f, hex0]
    have hch : ((Classical.choose hex0).get? n).isSome := (Classical.choose_spec hex0).2
    rw [← hf0, hn] at hch
    simp at hch
  let u : Stream'.Seq α := ⟨f, hf⟩
  have hchar : ∀ n a, u.get? n = some a ↔ ∃ s ∈ D, s.get? n = some a := by
    intro n a
    change f n = some a ↔ ∃ s ∈ D, s.get? n = some a
    constructor
    · intro hfa
      by_cases hex : ∃ s ∈ D, (s.get? n).isSome
      · simp only [f, hex, ↓reduceDIte] at hfa
        exact ⟨Classical.choose hex, (Classical.choose_spec hex).1, hfa⟩
      · simp only [f, hex, ↓reduceDIte] at hfa
        exact absurd hfa (by simp)
    · rintro ⟨s, hsD, hsa⟩
      have hex : ∃ t ∈ D, (t.get? n).isSome := ⟨s, hsD, by simp [hsa]⟩
      simp only [f, hex, ↓reduceDIte]
      have hch_mem : Classical.choose hex ∈ D := (Classical.choose_spec hex).1
      have hch_some : ((Classical.choose hex).get? n).isSome := (Classical.choose_spec hex).2
      rcases Option.isSome_iff_exists.mp hch_some with ⟨b, hb⟩
      have hba : b = a := eq_of_mem_directedOn_get? hdir hch_mem hsD hb hsa
      rw [hb, hba]
  rcases hne with ⟨s₀, hs₀⟩
  refine ⟨u, hchar, s₀, hs₀, fun n a ha ↦ (hchar n a).mpr ⟨s₀, hs₀, ha⟩⟩

/-- The directed supremum of a nonempty directed family of sequences under `SeqPrefixLE`. -/
noncomputable def seqDirectedSup {α : Type u} (D : Set (Stream'.Seq α))
    (hne : D.Nonempty) (hdir : DirectedOn SeqPrefixLE D) : Stream'.Seq α :=
  Classical.choose (exists_seqDirectedSup D hne hdir)

/-- Pointwise entry characterization of `seqDirectedSup`: the supremum has value `some a` at
index `n` if and only if some member of the directed family `D` has value `some a` at `n`. -/
theorem mem_get?_seqDirectedSup_iff {α : Type u} {D : Set (Stream'.Seq α)}
    (hne : D.Nonempty) (hdir : DirectedOn SeqPrefixLE D) (n : ℕ) (a : α) :
    (seqDirectedSup D hne hdir).get? n = some a ↔ ∃ s ∈ D, s.get? n = some a :=
  (Classical.choose_spec (exists_seqDirectedSup D hne hdir)).1 n a

/-- `seqDirectedSup D hne hdir` is the least upper bound of `D` in `seqPrefixOrder α`. -/
theorem isLUB_seqDirectedSup {α : Type u} {D : Set (Stream'.Seq α)}
    (hne : D.Nonempty) (hdir : DirectedOn SeqPrefixLE D) :
    let _ : PartialOrder (Stream'.Seq α) := seqPrefixOrder α
    IsLUB D (seqDirectedSup D hne hdir) := by
  let _ : PartialOrder (Stream'.Seq α) := seqPrefixOrder α
  refine ⟨?_, ?_⟩
  · intro s hs n a ha
    exact (mem_get?_seqDirectedSup_iff hne hdir n a).mpr ⟨s, hs, ha⟩
  · intro u hu n a ha
    rcases (mem_get?_seqDirectedSup_iff hne hdir n a).mp ha with ⟨s, hs, hsa⟩
    exact hu hs n a hsa

/-- Directed completeness (`dcpo`) of the prefix partial order on `Stream'.Seq α`: every
nonempty directed subset admits a least upper bound. -/
theorem seqPrefixOrder_dcpo (α : Type u) :
    let _ : PartialOrder (Stream'.Seq α) := seqPrefixOrder α
    ∀ D : Set (Stream'.Seq α), D.Nonempty → DirectedOn (· ≤ ·) D →
      ∃ s : Stream'.Seq α, IsLUB D s := by
  dsimp only
  intro D hne hdir
  exact ⟨seqDirectedSup D hne hdir, isLUB_seqDirectedSup hne hdir⟩

/-- Explicit `OmegaCompletePartialOrder` structure on `Stream'.Seq α` extending `seqPrefixOrder`
(not registered as a global instance). -/
@[expose, instance_reducible]
noncomputable def seqPrefixOrderOmegaCPO (α : Type u) :
    OmegaCompletePartialOrder (Stream'.Seq α) where
  toPartialOrder := seqPrefixOrder α
  ωSup c :=
    let _ : PartialOrder (Stream'.Seq α) := seqPrefixOrder α
    seqDirectedSup (Set.range c) (Set.range_nonempty c)
      (by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
        exact ⟨c (max i j), ⟨max i j, rfl⟩,
          c.monotone (le_max_left i j), c.monotone (le_max_right i j)⟩)
  le_ωSup c i := by
    let _ : PartialOrder (Stream'.Seq α) := seqPrefixOrder α
    have hdir : DirectedOn SeqPrefixLE (Set.range c) := by
      rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
      exact ⟨c (max j k), ⟨max j k, rfl⟩,
        c.monotone (le_max_left j k), c.monotone (le_max_right j k)⟩
    exact (isLUB_seqDirectedSup (Set.range_nonempty c) hdir).1 ⟨i, rfl⟩
  ωSup_le c x hx := by
    let _ : PartialOrder (Stream'.Seq α) := seqPrefixOrder α
    have hdir : DirectedOn SeqPrefixLE (Set.range c) := by
      rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
      exact ⟨c (max j k), ⟨max j k, rfl⟩,
        c.monotone (le_max_left j k), c.monotone (le_max_right j k)⟩
    refine (isLUB_seqDirectedSup (Set.range_nonempty c) hdir).2 ?_
    rintro _ ⟨i, rfl⟩
    exact hx i

/-- Entrywise characterization of `ωSup` in `seqPrefixOrderOmegaCPO α`. -/
theorem get_ωSup_seqPrefixOrderOmegaCPO_eq_some_iff {α : Type u}
    (c : let _ := seqPrefixOrder α; OmegaCompletePartialOrder.Chain (Stream'.Seq α))
    (n : ℕ) (a : α) :
    (let _ := seqPrefixOrderOmegaCPO α
     (OmegaCompletePartialOrder.ωSup c).get? n = some a) ↔
      ∃ i : ℕ, (c i).get? n = some a := by
  dsimp only; let _ := seqPrefixOrderOmegaCPO α
  have hdir : DirectedOn SeqPrefixLE (Set.range c) := by
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
    exact ⟨c (max j k), ⟨max j k, rfl⟩,
      c.monotone (le_max_left j k), c.monotone (le_max_right j k)⟩
  have hlub : IsLUB (Set.range c) (OmegaCompletePartialOrder.ωSup c) :=
    ⟨fun _ ⟨i, hi⟩ ↦ hi ▸ OmegaCompletePartialOrder.le_ωSup c i,
     fun x hx ↦ OmegaCompletePartialOrder.ωSup_le c x fun i ↦ hx ⟨i, rfl⟩⟩
  have heq : OmegaCompletePartialOrder.ωSup c =
      seqDirectedSup (Set.range c) (Set.range_nonempty c) hdir :=
    hlub.unique (isLUB_seqDirectedSup (Set.range_nonempty c) hdir)
  rw [heq, mem_get?_seqDirectedSup_iff]
  simp

/-- Finite prefix truncation of length at most `n` of a sequence `s : Stream'.Seq α`. -/
@[expose]
def seqTrunc {α : Type u} (n : ℕ) (s : Stream'.Seq α) : Stream'.Seq α :=
  Stream'.Seq.ofList (s.take n)

/-- Entry lookup of `seqTrunc n s`. -/
@[simp]
theorem seqTrunc_get? {α : Type u} (n k : ℕ) (s : Stream'.Seq α) :
    (seqTrunc n s).get? k = if k < n then s.get? k else none := by
  rw [seqTrunc, Stream'.Seq.ofList_get?, Stream'.Seq.getElem?_take]

/-- Truncating to length `0` yields `Stream'.Seq.nil`. -/
@[simp]
theorem seqTrunc_zero {α : Type u} (s : Stream'.Seq α) :
    seqTrunc 0 s = Stream'.Seq.nil := by
  rw [seqTrunc, Stream'.Seq.take_zero, Stream'.Seq.ofList_nil]

/-- Every truncation of `Stream'.Seq.nil` is `Stream'.Seq.nil`. -/
@[simp]
theorem seqTrunc_nil {α : Type u} (n : ℕ) :
    seqTrunc n (Stream'.Seq.nil : Stream'.Seq α) = Stream'.Seq.nil := by
  rw [seqTrunc, Stream'.Seq.take_nil, Stream'.Seq.ofList_nil]

/-- Every finite truncation terminates. -/
theorem seqTrunc_terminates {α : Type u} (n : ℕ) (s : Stream'.Seq α) :
    (seqTrunc n s).Terminates :=
  Stream'.Seq.terminates_ofList (s.take n)

/-- Truncation is monotone in the length bound `n`. -/
theorem seqTrunc_mono {α : Type u} {m n : ℕ} (hmn : m ≤ n) (s : Stream'.Seq α) :
    SeqPrefixLE (seqTrunc m s) (seqTrunc n s) := by
  intro k a ha
  rw [seqTrunc_get?] at ha ⊢
  by_cases hkm : k < m
  · simp only [hkm, ↓reduceIte] at ha
    simp only [lt_of_lt_of_le hkm hmn, ↓reduceIte]
    exact ha
  · simp only [hkm, ↓reduceIte] at ha
    exact absurd ha (by simp)

/-- Truncation is monotone in the sequence argument. -/
theorem seqTrunc_mono_seq {α : Type u} (n : ℕ) {s t : Stream'.Seq α}
    (hst : SeqPrefixLE s t) : SeqPrefixLE (seqTrunc n s) (seqTrunc n t) := by
  intro k a ha
  rw [seqTrunc_get?] at ha ⊢
  by_cases hkn : k < n
  · simp only [hkn, ↓reduceIte] at ha ⊢
    exact hst k a ha
  · simp only [hkn, ↓reduceIte] at ha
    exact absurd ha (by simp)

/-- Every finite truncation of `s` is a prefix of `s`. -/
theorem seqTrunc_le_self {α : Type u} (n : ℕ) (s : Stream'.Seq α) :
    SeqPrefixLE (seqTrunc n s) s := by
  intro k a ha
  rw [seqTrunc_get?] at ha
  by_cases hkn : k < n
  · simp only [hkn, ↓reduceIte] at ha
    exact ha
  · simp only [hkn, ↓reduceIte] at ha
    exact absurd ha (by simp)

/-- If `s` has already terminated by index `n`, truncating at `n` recovers `s`. -/
theorem seqTrunc_eq_self_of_terminatedAt {α : Type u} {n : ℕ} {s : Stream'.Seq α}
    (h : s.TerminatedAt n) : seqTrunc n s = s := by
  apply Stream'.Seq.ext
  intro k
  rw [seqTrunc_get?]
  split_ifs with hkn
  · rfl
  · exact (s.le_stable (Nat.le_of_not_lt hkn) h).symm

/-- The family of finite truncations of `s` is directed under `SeqPrefixLE`. -/
theorem directedOn_range_seqTrunc {α : Type u} (s : Stream'.Seq α) :
    DirectedOn SeqPrefixLE (Set.range fun n ↦ seqTrunc n s) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  exact ⟨seqTrunc (max m n) s, ⟨max m n, rfl⟩,
    seqTrunc_mono (le_max_left m n) s, seqTrunc_mono (le_max_right m n) s⟩

/-- Every sequence `s` is the least upper bound of its chain of finite truncations. -/
theorem isLUB_range_seqTrunc {α : Type u} (s : Stream'.Seq α) :
    let _ : PartialOrder (Stream'.Seq α) := seqPrefixOrder α
    IsLUB (Set.range fun n ↦ seqTrunc n s) s := by
  let _ : PartialOrder (Stream'.Seq α) := seqPrefixOrder α
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact seqTrunc_le_self n s
  · intro u hu k a ha
    have hmem : seqTrunc (k + 1) s ∈ Set.range (fun n ↦ seqTrunc n s) := ⟨k + 1, rfl⟩
    have hk : (seqTrunc (k + 1) s).get? k = some a := by
      simp only [seqTrunc_get?, Nat.lt_succ_self, ↓reduceIte]
      exact ha
    exact hu hmem k a hk

private lemma exists_mem_ge_seqTrunc {α : Type u} {s : Stream'.Seq α}
    {D : Set (Stream'.Seq α)} (hne : D.Nonempty) (hdir : DirectedOn SeqPrefixLE D)
    (hs : SeqPrefixLE s (seqDirectedSup D hne hdir)) :
    ∀ n : ℕ, ∃ d ∈ D, SeqPrefixLE (seqTrunc n s) d := by
  intro n
  induction n with
  | zero =>
    rcases hne with ⟨d₀, hd₀⟩
    exact ⟨d₀, hd₀, by rw [seqTrunc_zero]; exact nil_seqPrefixLE d₀⟩
  | succ m ih =>
    rcases ih with ⟨d₁, hd₁, hle₁⟩
    cases hsm : s.get? m with
    | none =>
      refine ⟨d₁, hd₁, ?_⟩
      intro k a ha
      rw [seqTrunc_get?] at ha
      by_cases hkm : k < m + 1
      · simp only [hkm, ↓reduceIte] at ha
        cases lt_or_eq_of_le (Nat.lt_succ_iff.mp hkm) with
        | inl hklt =>
          exact hle₁ k a (by simp only [seqTrunc_get?, hklt, ↓reduceIte]; exact ha)
        | inr hkeq =>
          subst hkeq
          rw [hsm] at ha
          exact absurd ha (by simp)
      · simp only [hkm, ↓reduceIte] at ha
        exact absurd ha (by simp)
    | some a =>
      have hsup : (seqDirectedSup D hne hdir).get? m = some a := hs m a hsm
      rcases (mem_get?_seqDirectedSup_iff hne hdir m a).mp hsup with ⟨d₂, hd₂, hd₂m⟩
      rcases hdir d₁ hd₁ d₂ hd₂ with ⟨d, hdD, hd₁d, hd₂d⟩
      refine ⟨d, hdD, ?_⟩
      intro k b hb
      rw [seqTrunc_get?] at hb
      by_cases hkm : k < m + 1
      · simp only [hkm, ↓reduceIte] at hb
        cases lt_or_eq_of_le (Nat.lt_succ_iff.mp hkm) with
        | inl hklt =>
          exact hd₁d k b (hle₁ k b (by simp only [seqTrunc_get?, hklt, ↓reduceIte]; exact hb))
        | inr hkeq =>
          subst hkeq
          rw [hsm] at hb
          have hba : a = b := Option.some.inj hb
          subst hba
          exact hd₂d k a hd₂m
      · simp only [hkm, ↓reduceIte] at hb
        exact absurd hb (by simp)

/-- Algebraicity characterization: the compact elements of `(Stream'.Seq α, seqPrefixOrder α)`
are precisely the terminating sequences. -/
theorem isCompactElement_seqPrefixOrder_iff_terminates {α : Type u} {s : Stream'.Seq α} :
    (let _ := seqPrefixOrder α; IsCompactElement s) ↔ s.Terminates := by
  dsimp only
  let _ := seqPrefixOrder α
  constructor
  · intro hcomp
    let D : Set (Stream'.Seq α) := Set.range (fun n ↦ seqTrunc n s)
    have hne : D.Nonempty := ⟨seqTrunc 0 s, 0, rfl⟩
    have hdir : DirectedOn SeqPrefixLE D := directedOn_range_seqTrunc s
    let u : Stream'.Seq α := seqDirectedSup D hne hdir
    have hlub : IsLUB D u := isLUB_seqDirectedSup hne hdir
    have hsup_eq : u = s := hlub.unique (isLUB_range_seqTrunc s)
    have hle : s ≤ u := hsup_eq ▸ le_rfl
    rcases hcomp D u hne hdir hlub hle with ⟨d, ⟨n, rfl⟩, hsd⟩
    refine ⟨n, ?_⟩
    change s.get? n = none
    cases hsn : s.get? n with
    | none => rfl
    | some a =>
      have hcontra := hsd n a hsn
      simp only [seqTrunc_get?, lt_irrefl, ↓reduceIte] at hcontra
      exact absurd hcontra (by simp)
  · rintro ⟨N, hN⟩ D u hne hdir hlub hs
    rw [hlub.unique (isLUB_seqDirectedSup hne hdir)] at hs
    rcases exists_mem_ge_seqTrunc hne hdir hs N with ⟨d, hdD, hle⟩
    rw [seqTrunc_eq_self_of_terminatedAt hN] at hle
    exact ⟨d, hdD, hle⟩

/-- Compact elements of `(Stream'.Seq α, seqPrefixOrder α)` are precisely `Stream'.Seq.ofList l`. -/
theorem isCompactElement_seqPrefixOrder_iff_exists_ofList {α : Type u} {s : Stream'.Seq α} :
    (let _ := seqPrefixOrder α; IsCompactElement s) ↔
      ∃ l : List α, s = Stream'.Seq.ofList l := by
  rw [isCompactElement_seqPrefixOrder_iff_terminates]
  constructor
  · intro h
    exact ⟨s.toList h, (Stream'.Seq.ofList_toList s h).symm⟩
  · rintro ⟨l, rfl⟩
    exact Stream'.Seq.terminates_ofList l

/-- Every finite sequence `Stream'.Seq.ofList l` is a compact element of `seqPrefixOrder α`. -/
theorem isCompactElement_ofList {α : Type u} (l : List α) :
    let _ := seqPrefixOrder α
    IsCompactElement (Stream'.Seq.ofList l) :=
  isCompactElement_seqPrefixOrder_iff_exists_ofList.mpr ⟨l, rfl⟩

/-! ### Section 2: First-Disagreement `2⁻ⁿ` Baire Ultrametric and Diagonal-Limit Completeness -/

/-- If two sequences differ, they differ at some coordinate index. -/
theorem exists_get?_ne_of_ne {α : Type u} {s t : Stream'.Seq α} (h : s ≠ t) :
    ∃ n : ℕ, s.get? n ≠ t.get? n := by
  by_contra hall
  push Not at hall
  exact h (Stream'.Seq.ext hall)

private lemma inv_two_pos : (0 : ℝ) < (2 : ℝ)⁻¹ := by norm_num

private lemma inv_two_lt_one : (2 : ℝ)⁻¹ < (1 : ℝ) := by norm_num

private lemma inv_two_pow_pos (n : ℕ) : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ n :=
  pow_pos inv_two_pos n

private lemma inv_two_pow_le_iff {m n : ℕ} :
    ((2 : ℝ)⁻¹) ^ m ≤ ((2 : ℝ)⁻¹) ^ n ↔ n ≤ m :=
  pow_le_pow_iff_right_of_lt_one₀ inv_two_pos inv_two_lt_one

private lemma inv_two_pow_lt_iff {m n : ℕ} :
    ((2 : ℝ)⁻¹) ^ m < ((2 : ℝ)⁻¹) ^ n ↔ n < m :=
  pow_lt_pow_iff_right_of_lt_one₀ inv_two_pos inv_two_lt_one

private noncomputable def seqFirstDiffIdx {α : Type u} (s t : Stream'.Seq α)
    (h : s ≠ t) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_get?_ne_of_ne h)

private lemma seqFirstDiffIdx_spec {α : Type u} {s t : Stream'.Seq α} (h : s ≠ t) :
    s.get? (seqFirstDiffIdx s t h) ≠ t.get? (seqFirstDiffIdx s t h) := by
  classical
  exact @Nat.find_spec _ (Classical.decPred _) (exists_get?_ne_of_ne h)

private lemma seqFirstDiffIdx_min {α : Type u} {s t : Stream'.Seq α} (h : s ≠ t) {k : ℕ}
    (hk : k < seqFirstDiffIdx s t h) : s.get? k = t.get? k := by
  classical
  by_contra hne
  exact @Nat.find_min _ (Classical.decPred _) (exists_get?_ne_of_ne h) k hk hne

/-- The first-disagreement `2⁻ⁿ` Baire ultrametric distance on `Stream'.Seq α`:
zero when `s = t`, and `2⁻ⁿ` where `n` is the least index with `s.get? n ≠ t.get? n`. -/
noncomputable def seqFirstDiffDist {α : Type u} (s t : Stream'.Seq α) : ℝ :=
  @dite ℝ (s = t) (Classical.propDecidable _) (fun _ ↦ 0)
    (fun h ↦ ((2 : ℝ)⁻¹) ^ (seqFirstDiffIdx s t h))

/-- Self-distance is zero. -/
@[simp]
theorem seqFirstDiffDist_self {α : Type u} (s : Stream'.Seq α) :
    seqFirstDiffDist s s = 0 := by
  classical
  simp [seqFirstDiffDist]

/-- Nonnegativity of `seqFirstDiffDist`. -/
theorem seqFirstDiffDist_nonneg {α : Type u} (s t : Stream'.Seq α) :
    0 ≤ seqFirstDiffDist s t := by
  classical
  unfold seqFirstDiffDist
  split_ifs
  · exact le_refl 0
  · exact le_of_lt (inv_two_pow_pos _)

/-- Definiteness of `seqFirstDiffDist`: distance is zero iff the sequences are equal. -/
@[simp]
theorem seqFirstDiffDist_eq_zero {α : Type u} {s t : Stream'.Seq α} :
    seqFirstDiffDist s t = 0 ↔ s = t := by
  classical
  unfold seqFirstDiffDist
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Symmetry of `seqFirstDiffDist`. -/
theorem seqFirstDiffDist_comm {α : Type u} (s t : Stream'.Seq α) :
    seqFirstDiffDist s t = seqFirstDiffDist t s := by
  classical
  unfold seqFirstDiffDist
  by_cases h : s = t
  · subst h
    simp
  · have h' : t ≠ s := Ne.symm h
    rw [dite_eq_right h, dite_eq_right h']
    congr 1
    exact @Nat.find_congr' _ _ (Classical.decPred _) (Classical.decPred _)
      (exists_get?_ne_of_ne h) (exists_get?_ne_of_ne h') (fun {_} ↦ ne_comm)

/-- Distance is bounded by `2⁻ⁿ` if and only if the two sequences agree on all indices `< n`. -/
theorem seqFirstDiffDist_le_pow_iff {α : Type u} (s t : Stream'.Seq α) (n : ℕ) :
    seqFirstDiffDist s t ≤ ((2 : ℝ)⁻¹) ^ n ↔ ∀ k < n, s.get? k = t.get? k := by
  classical
  unfold seqFirstDiffDist
  by_cases h : s = t
  · subst h
    simp
  · rw [dite_eq_right h, inv_two_pow_le_iff]
    constructor
    · intro hle k hk
      exact seqFirstDiffIdx_min h (lt_of_lt_of_le hk hle)
    · intro hall
      by_contra hlt
      push Not at hlt
      exact seqFirstDiffIdx_spec h (hall _ hlt)

/-- Distance is strictly less than `2⁻ⁿ` if and only if the two sequences agree on all indices
`≤ n`. -/
theorem seqFirstDiffDist_lt_pow_iff {α : Type u} (s t : Stream'.Seq α) (n : ℕ) :
    seqFirstDiffDist s t < ((2 : ℝ)⁻¹) ^ n ↔ ∀ k ≤ n, s.get? k = t.get? k := by
  classical
  unfold seqFirstDiffDist
  by_cases h : s = t
  · subst h
    simp
  · rw [dite_eq_right h, inv_two_pow_lt_iff]
    constructor
    · intro hlt k hk
      exact seqFirstDiffIdx_min h (lt_of_le_of_lt hk hlt)
    · intro hall
      by_contra hle
      push Not at hle
      exact seqFirstDiffIdx_spec h (hall _ hle)

/-- Every two sequences have distance at most `1`. -/
theorem seqFirstDiffDist_le_one {α : Type u} (s t : Stream'.Seq α) :
    seqFirstDiffDist s t ≤ 1 := by
  simpa using (seqFirstDiffDist_le_pow_iff s t 0).mpr (fun k hk ↦ absurd hk (Nat.not_lt_zero k))

/-- Strong ultrametric triangle inequality for `seqFirstDiffDist`. -/
theorem seqFirstDiffDist_triangle_max {α : Type u} (s t u : Stream'.Seq α) :
    seqFirstDiffDist s u ≤ max (seqFirstDiffDist s t) (seqFirstDiffDist t u) := by
  classical
  by_cases hsu : s = u
  · subst hsu
    rw [seqFirstDiffDist_self]
    exact le_max_of_le_left (seqFirstDiffDist_nonneg _ _)
  by_cases hst : s = t
  · subst hst
    rw [seqFirstDiffDist_self, max_eq_right (seqFirstDiffDist_nonneg _ _)]
  by_cases htu : t = u
  · subst htu
    rw [seqFirstDiffDist_self, max_eq_left (seqFirstDiffDist_nonneg _ _)]
  let m₁ : ℕ := seqFirstDiffIdx s t hst
  let m₂ : ℕ := seqFirstDiffIdx t u htu
  have hagree : ∀ k < min m₁ m₂, s.get? k = u.get? k := by
    intro k hk
    have hk1 : s.get? k = t.get? k := seqFirstDiffIdx_min hst (lt_of_lt_of_le hk (min_le_left _ _))
    have hk2 : t.get? k = u.get? k := seqFirstDiffIdx_min htu (lt_of_lt_of_le hk (min_le_right _ _))
    exact hk1.trans hk2
  have hle : seqFirstDiffDist s u ≤ ((2 : ℝ)⁻¹) ^ (min m₁ m₂) :=
    (seqFirstDiffDist_le_pow_iff s u (min m₁ m₂)).mpr hagree
  have hst_eq : seqFirstDiffDist s t = ((2 : ℝ)⁻¹) ^ m₁ := by
    unfold seqFirstDiffDist
    exact dite_eq_right hst
  have htu_eq : seqFirstDiffDist t u = ((2 : ℝ)⁻¹) ^ m₂ := by
    unfold seqFirstDiffDist
    exact dite_eq_right htu
  rw [hst_eq, htu_eq]
  rcases le_total m₁ m₂ with h12 | h21
  · rw [min_eq_left h12] at hle
    exact le_trans hle (le_max_left _ _)
  · rw [min_eq_right h21] at hle
    exact le_trans hle (le_max_right _ _)

/-- Ordinary triangle inequality for `seqFirstDiffDist`. -/
theorem seqFirstDiffDist_triangle {α : Type u} (s t u : Stream'.Seq α) :
    seqFirstDiffDist s u ≤ seqFirstDiffDist s t + seqFirstDiffDist t u := by
  refine le_trans (seqFirstDiffDist_triangle_max s t u) ?_
  exact max_le (le_add_of_nonneg_right (seqFirstDiffDist_nonneg t u))
    (le_add_of_nonneg_left (seqFirstDiffDist_nonneg s t))

/-- Explicit Baire `MetricSpace` structure on `Stream'.Seq α` induced by `seqFirstDiffDist`
(not registered as a global instance). -/
@[expose, instance_reducible]
noncomputable def seqFirstDiffMetricSpace (α : Type u) : MetricSpace (Stream'.Seq α) where
  dist := seqFirstDiffDist
  dist_self := seqFirstDiffDist_self
  dist_comm := seqFirstDiffDist_comm
  dist_triangle := seqFirstDiffDist_triangle
  eq_of_dist_eq_zero := seqFirstDiffDist_eq_zero.mp

/-- Unfolding `dist` under `seqFirstDiffMetricSpace`. -/
@[simp]
theorem seqFirstDiffMetricSpace_dist {α : Type u} (s t : Stream'.Seq α) :
    (let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α; dist s t) =
      seqFirstDiffDist s t :=
  rfl

private lemma exists_stabilization_of_cauchySeq {α : Type u} (u : ℕ → Stream'.Seq α)
    (hu : let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α; CauchySeq u)
    (n : ℕ) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ k ≤ n, (u i).get? k = (u j).get? k := by
  let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
  rcases Metric.cauchySeq_iff.mp hu (((2 : ℝ)⁻¹) ^ n) (inv_two_pow_pos n) with ⟨N, hN⟩
  refine ⟨N, fun i hi j hj k hk ↦ ?_⟩
  exact (seqFirstDiffDist_lt_pow_iff (u i) (u j) n).mp (hN i hi j hj) k hk

/-- Canonical stabilization modulus of a Cauchy sequence in `seqFirstDiffMetricSpace α`:
the least index `N` from which all entries up to coordinate `n` are permanently constant. -/
noncomputable def seqCauchyModulus {α : Type u} (u : ℕ → Stream'.Seq α)
    (hu : let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α; CauchySeq u)
    (n : ℕ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_stabilization_of_cauchySeq u hu n)

private lemma seqCauchyModulus_spec {α : Type u} (u : ℕ → Stream'.Seq α)
    (hu : let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α; CauchySeq u)
    (n : ℕ) {i j k : ℕ}
    (hi : seqCauchyModulus u hu n ≤ i) (hj : seqCauchyModulus u hu n ≤ j) (hk : k ≤ n) :
    (u i).get? k = (u j).get? k := by
  exact @Nat.find_spec _ (Classical.decPred _) (exists_stabilization_of_cauchySeq u hu n)
    i hi j hj k hk

/-- Diagonal limit of a Cauchy sequence `u : ℕ → Stream'.Seq α`, defined at coordinate `n` by
sampling `u` at its stabilization modulus `seqCauchyModulus u hu n`. -/
noncomputable def seqCauchyDiagonalLimit {α : Type u} (u : ℕ → Stream'.Seq α)
    (hu : let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α; CauchySeq u) :
    Stream'.Seq α :=
  ⟨fun n ↦ (u (seqCauchyModulus u hu n)).get? n, by
    intro n hn
    let N₀ := seqCauchyModulus u hu n
    let N₁ := seqCauchyModulus u hu (n + 1)
    let M := max N₀ N₁
    have hM0 : (u M).get? n = none := by
      have h1 := seqCauchyModulus_spec u hu n (le_max_left N₀ N₁) (le_refl N₀) (le_refl n)
      exact h1.trans hn
    have hM1 : (u M).get? (n + 1) = none := (u M).le_stable (Nat.le_succ n) hM0
    have h2 := seqCauchyModulus_spec u hu (n + 1) (le_refl N₁) (le_max_right N₀ N₁) (le_refl _)
    exact h2.trans hM1⟩

/-- Coordinatewise formula for the diagonal limit `seqCauchyDiagonalLimit`. -/
@[simp]
theorem seqCauchyDiagonalLimit_get? {α : Type u} (u : ℕ → Stream'.Seq α)
    (hu : let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α; CauchySeq u)
    (n : ℕ) :
    (seqCauchyDiagonalLimit u hu).get? n = (u (seqCauchyModulus u hu n)).get? n := by
  rfl

/-- Every Cauchy sequence in `seqFirstDiffMetricSpace α` converges to its diagonal limit
`seqCauchyDiagonalLimit`. -/
theorem tendsto_seqCauchyDiagonalLimit {α : Type u} (u : ℕ → Stream'.Seq α)
    (hu : let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α; CauchySeq u) :
    let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
    Filter.Tendsto u Filter.atTop (nhds (seqCauchyDiagonalLimit u hu)) := by
  let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases exists_pow_lt_of_lt_one hε inv_two_lt_one with ⟨m, hm⟩
  refine ⟨seqCauchyModulus u hu m, fun i hi ↦ ?_⟩
  refine lt_of_le_of_lt ?_ hm
  change seqFirstDiffDist (u i) (seqCauchyDiagonalLimit u hu) ≤ ((2 : ℝ)⁻¹) ^ m
  rw [seqFirstDiffDist_le_pow_iff]
  intro k hk
  rw [seqCauchyDiagonalLimit_get?]
  let M := max i (seqCauchyModulus u hu k)
  have h1 : (u i).get? k = (u M).get? k :=
    seqCauchyModulus_spec u hu m hi (le_trans hi (le_max_left _ _)) (le_of_lt hk)
  have h2 : (u M).get? k = (u (seqCauchyModulus u hu k)).get? k :=
    seqCauchyModulus_spec u hu k (le_max_right _ _) (le_refl _) (le_refl k)
  exact h1.trans h2

/-- Main metric theorem: `Stream'.Seq α` equipped with `seqFirstDiffMetricSpace α` is a complete
ultrametric space. -/
theorem seqFirstDiff_completeUltrametric (α : Type u) :
    let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
    IsUltrametricDist (Stream'.Seq α) ∧ CompleteSpace (Stream'.Seq α) := by
  let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
  refine ⟨⟨seqFirstDiffDist_triangle_max⟩, ?_⟩
  exact Metric.complete_of_cauchySeq_tendsto fun u hu ↦
    ⟨seqCauchyDiagonalLimit u hu, tendsto_seqCauchyDiagonalLimit u hu⟩

/-- When `α` is finite, `Stream'.Seq α` is totally bounded in the Baire ultrametric via finite
truncations of bounded length. -/
theorem seqFirstDiff_totallyBounded_of_finite (α : Type u) [Finite α] :
    let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
    TotallyBounded (Set.univ : Set (Stream'.Seq α)) := by
  let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
  rw [Metric.totallyBounded_iff]
  intro ε hε
  rcases exists_pow_lt_of_lt_one hε inv_two_lt_one with ⟨n, hn⟩
  let enc : (Σ k : Fin (n + 1), Fin k.val → α) → Stream'.Seq α :=
    fun p ↦ Stream'.Seq.ofList (List.ofFn p.2)
  refine ⟨Set.range enc, Set.finite_range enc, ?_⟩
  intro s _
  let l : List α := s.take n
  have hlen : l.length < n + 1 := Nat.lt_succ_of_le Stream'.Seq.length_take_le
  let p : Σ k : Fin (n + 1), Fin k.val → α := ⟨⟨l.length, hlen⟩, fun i ↦ l[i.val]'i.isLt⟩
  have hof : List.ofFn p.2 = l := List.ofFn_getElem (xs := l)
  have henc : enc p = seqTrunc n s := by
    change Stream'.Seq.ofList (List.ofFn p.2) = Stream'.Seq.ofList l
    rw [hof]
  refine Set.mem_iUnion₂.mpr ⟨seqTrunc n s, ⟨p, henc⟩, ?_⟩
  rw [Metric.mem_ball]
  refine lt_of_le_of_lt ?_ hn
  change seqFirstDiffDist s (seqTrunc n s) ≤ ((2 : ℝ)⁻¹) ^ n
  rw [seqFirstDiffDist_le_pow_iff]
  intro k hk
  rw [seqTrunc_get?, ite_eq_left hk]

/-- When `α` is finite, `Stream'.Seq α` with the Baire ultrametric is compact. -/
theorem seqFirstDiff_compactSpace_of_finite (α : Type u) [Finite α] :
    let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
    CompactSpace (Stream'.Seq α) := by
  let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
  have _ : CompleteSpace (Stream'.Seq α) := (seqFirstDiff_completeUltrametric α).2
  refine isCompact_univ_iff.mp ?_
  rw [isCompact_iff_totallyBounded_isComplete]
  exact ⟨seqFirstDiff_totallyBounded_of_finite α, isClosed_univ.isComplete⟩

/-- König-type sequential compactness corollary: over a finite alphabet `α`, every sequence in
`Stream'.Seq α` admits a convergent subsequence in the Baire ultrametric. -/
theorem seqFirstDiff_exists_subseq_tendsto_of_finite {α : Type u} [Finite α]
    (u : ℕ → Stream'.Seq α) :
    let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
    ∃ s : Stream'.Seq α, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.Tendsto (u ∘ φ) Filter.atTop (nhds s) := by
  let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
  have _ : CompactSpace (Stream'.Seq α) := seqFirstDiff_compactSpace_of_finite α
  rcases isCompact_univ.tendsto_subseq (x := u) (fun _ ↦ Set.mem_univ _) with
    ⟨s, _, φ, hφ, htend⟩
  exact ⟨s, φ, hφ, htend⟩

/-! ### Section 3: Guarded Sequence Transformers and Banach Fixed-Point Theorem -/

/-- A sequence transformer `f : Stream'.Seq α → Stream'.Seq α` is `k`-guarded (productive with
lookahead gain `k`) if agreement on the first `n` coordinates of the input guarantees agreement
on the first `n + k` coordinates of the output. -/
@[expose]
def IsGuardedSeqMap {α : Type u} (k : ℕ) (f : Stream'.Seq α → Stream'.Seq α) : Prop :=
  ∀ s t n, (∀ i < n, s.get? i = t.get? i) → ∀ i < n + k, (f s).get? i = (f t).get? i

/-- Definitional characterization of `IsGuardedSeqMap`. -/
theorem isGuardedSeqMap_iff {α : Type u} {k : ℕ} {f : Stream'.Seq α → Stream'.Seq α} :
    IsGuardedSeqMap k f ↔
      ∀ s t n, (∀ i < n, s.get? i = t.get? i) → ∀ i < n + k, (f s).get? i = (f t).get? i :=
  Iff.rfl

/-- Guardedness is antimonotone in the guard depth `k`. -/
theorem isGuardedSeqMap_mono {α : Type u} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    {f : Stream'.Seq α → Stream'.Seq α} (hf : IsGuardedSeqMap k₂ f) :
    IsGuardedSeqMap k₁ f :=
  fun s t n h i hi ↦ hf s t n h i (lt_of_lt_of_le hi (Nat.add_le_add_left hle n))

/-- Composition of guarded sequence transformers adds their guard depths. -/
theorem isGuardedSeqMap_comp {α : Type u} {k₁ k₂ : ℕ}
    {f g : Stream'.Seq α → Stream'.Seq α}
    (hf : IsGuardedSeqMap k₁ f) (hg : IsGuardedSeqMap k₂ g) :
    IsGuardedSeqMap (k₁ + k₂) (f ∘ g) := by
  intro s t n h i hi
  have hg' : ∀ j < n + k₂, (g s).get? j = (g t).get? j := hg s t n h
  have hi' : i < n + k₂ + k₁ := by omega
  exact hf (g s) (g t) (n + k₂) hg' i hi'

/-- Every `k`-guarded sequence map with `1 ≤ k` is a `2⁻ᵏ`-contraction on
`seqFirstDiffMetricSpace α`. -/
theorem isGuardedSeqMap_contractingWith {α : Type u} {k : ℕ}
    {f : Stream'.Seq α → Stream'.Seq α} (hk : 1 ≤ k) (hf : IsGuardedSeqMap k f) :
    let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
    ContractingWith (((2 : NNReal)⁻¹) ^ k) f := by
  let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
  refine ⟨?_, ?_⟩
  · have hlt : (2 : NNReal)⁻¹ < 1 := by
      exact_mod_cast inv_two_lt_one
    exact pow_lt_one₀ (by positivity) hlt (by omega)
  · rw [lipschitzWith_iff_dist_le_mul]
    intro s t
    by_cases hst : s = t
    · subst hst
      simp
    · classical
      let n : ℕ := seqFirstDiffIdx s t hst
      have hdist : seqFirstDiffDist s t = ((2 : ℝ)⁻¹) ^ n := by
        unfold seqFirstDiffDist
        exact dite_eq_right hst
      have hagree : ∀ i < n, s.get? i = t.get? i :=
        fun _ hi ↦ seqFirstDiffIdx_min hst hi
      have hfagree : ∀ i < n + k, (f s).get? i = (f t).get? i := hf s t n hagree
      have hfle : seqFirstDiffDist (f s) (f t) ≤ ((2 : ℝ)⁻¹) ^ (n + k) :=
        (seqFirstDiffDist_le_pow_iff (f s) (f t) (n + k)).mpr hfagree
      change seqFirstDiffDist (f s) (f t) ≤ ((((2 : NNReal)⁻¹) ^ k : NNReal) : ℝ) *
        seqFirstDiffDist s t
      rw [hdist]
      have hcoe : ((((2 : NNReal)⁻¹) ^ k : NNReal) : ℝ) = ((2 : ℝ)⁻¹) ^ k := by
        push_cast
        rfl
      rw [hcoe, ← pow_add, Nat.add_comm k n]
      exact hfle

/-- Banach contraction fixed-point theorem for guarded sequence transformers: every `k`-guarded
map (`1 ≤ k`) admits a unique fixed point `s`, and iterates `f^[n] s₀` converge to `s` in the
Baire ultrametric from every starting sequence `s₀`. -/
theorem exists_unique_fixedPoint_of_isGuardedSeqMap {α : Type u} {k : ℕ}
    {f : Stream'.Seq α → Stream'.Seq α} (hk : 1 ≤ k) (hf : IsGuardedSeqMap k f) :
    let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
    ∃ s : Stream'.Seq α,
      Function.IsFixedPt f s ∧
      (∀ t : Stream'.Seq α, Function.IsFixedPt f t → t = s) ∧
      ∀ s₀ : Stream'.Seq α, Filter.Tendsto (fun n ↦ f^[n] s₀) Filter.atTop (nhds s) := by
  let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
  have _ : CompleteSpace (Stream'.Seq α) := (seqFirstDiff_completeUltrametric α).2
  have _ : Nonempty (Stream'.Seq α) := ⟨Stream'.Seq.nil⟩
  have hc : ContractingWith (((2 : NNReal)⁻¹) ^ k) f := isGuardedSeqMap_contractingWith hk hf
  refine ⟨hc.fixedPoint f, hc.fixedPoint_isFixedPt, fun t ht ↦ hc.fixedPoint_unique ht,
    fun s₀ ↦ hc.tendsto_iterate_fixedPoint s₀⟩

/-! ### Section 4: Concrete Non-Vacuity Witnesses -/

/-- Prepending a fixed element `a : α` is a `1`-guarded sequence transformer. -/
theorem isGuardedSeqMap_cons {α : Type u} (a : α) :
    IsGuardedSeqMap 1 (Stream'.Seq.cons a) := by
  intro s t n h i hi
  cases i with
  | zero =>
    rw [Stream'.Seq.get?_cons_zero, Stream'.Seq.get?_cons_zero]
  | succ j =>
    rw [Stream'.Seq.get?_cons_succ, Stream'.Seq.get?_cons_succ]
    exact h j (Nat.lt_of_succ_lt_succ hi)

private lemma ofStream_get? {α : Type u} (s : Stream' α) (n : ℕ) :
    (Stream'.Seq.ofStream s).get? n = some (s n) :=
  rfl

/-- The constant infinite stream `Stream'.Seq.ofStream (Stream'.const a)` is a fixed point of
`Stream'.Seq.cons a`. -/
theorem isFixedPt_cons_ofStream_const {α : Type u} (a : α) :
    Function.IsFixedPt (Stream'.Seq.cons a) (Stream'.Seq.ofStream (Stream'.const a)) := by
  change Stream'.Seq.cons a (Stream'.Seq.ofStream (Stream'.const a)) =
    Stream'.Seq.ofStream (Stream'.const a)
  rw [← Stream'.Seq.ofStream_cons, ← Stream'.const_eq a]

/-- `Stream'.Seq.ofStream (Stream'.const a)` is the unique fixed point of `Stream'.Seq.cons a`. -/
theorem eq_ofStream_const_of_isFixedPt_cons {α : Type u} {a : α} {s : Stream'.Seq α}
    (hs : Function.IsFixedPt (Stream'.Seq.cons a) s) :
    s = Stream'.Seq.ofStream (Stream'.const a) := by
  rcases exists_unique_fixedPoint_of_isGuardedSeqMap (le_refl 1) (isGuardedSeqMap_cons a) with
    ⟨u, _, huniq, _⟩
  exact (huniq s hs).trans (huniq _ (isFixedPt_cons_ofStream_const a)).symm

/-- Iterating `Stream'.Seq.cons a` from any starting sequence `s₀` converges in the Baire
ultrametric to the constant infinite stream `Stream'.Seq.ofStream (Stream'.const a)`. -/
theorem tendsto_iterate_cons_ofStream_const {α : Type u} (a : α) (s₀ : Stream'.Seq α) :
    let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
    Filter.Tendsto (fun n ↦ (Stream'.Seq.cons a)^[n] s₀) Filter.atTop
      (nhds (Stream'.Seq.ofStream (Stream'.const a))) := by
  let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
  rcases exists_unique_fixedPoint_of_isGuardedSeqMap (le_refl 1) (isGuardedSeqMap_cons a) with
    ⟨u, _, huniq, htend⟩
  have hu : u = Stream'.Seq.ofStream (Stream'.const a) :=
    (huniq _ (isFixedPt_cons_ofStream_const a)).symm
  rw [← hu]
  exact htend s₀

/-- Concrete compact element witness: the singleton list `ofList [a]` is compact in the prefix
dcpo. -/
theorem isCompactElement_ofList_singleton {α : Type u} (a : α) :
    let _ := seqPrefixOrder α
    IsCompactElement (Stream'.Seq.ofList [a]) :=
  isCompactElement_ofList [a]

/-- Concrete non-compact element witness: the constant infinite stream is not compact in the
prefix dcpo. -/
theorem not_isCompactElement_ofStream_const {α : Type u} (a : α) :
    let _ := seqPrefixOrder α
    ¬ IsCompactElement (Stream'.Seq.ofStream (Stream'.const a)) := by
  dsimp only
  rw [isCompactElement_seqPrefixOrder_iff_terminates]
  rintro ⟨n, hn⟩
  have hget : (Stream'.Seq.ofStream (Stream'.const a)).get? n = some a :=
    ofStream_get? (Stream'.const a) n
  change (Stream'.Seq.ofStream (Stream'.const a)).get? n = none at hn
  rw [hget] at hn
  exact absurd hn (by simp)

/-- The constant infinite stream lies strictly above every one of its finite truncations in the
prefix partial order. -/
theorem seqTrunc_lt_ofStream_const {α : Type u} (a : α) (n : ℕ) :
    let _ : PartialOrder (Stream'.Seq α) := seqPrefixOrder α
    seqTrunc n (Stream'.Seq.ofStream (Stream'.const a)) <
      Stream'.Seq.ofStream (Stream'.const a) := by
  let _ : PartialOrder (Stream'.Seq α) := seqPrefixOrder α
  refine lt_of_le_of_ne (seqTrunc_le_self n _) ?_
  intro heq
  have h1 : (seqTrunc n (Stream'.Seq.ofStream (Stream'.const a))).get? n = none := by
    rw [seqTrunc_get?, ite_eq_right (lt_irrefl n)]
  have h2 : (Stream'.Seq.ofStream (Stream'.const a)).get? n = some a :=
    ofStream_get? (Stream'.const a) n
  rw [heq, h2] at h1
  exact absurd h1 (by simp)

end PaperLib.Data.Seq
