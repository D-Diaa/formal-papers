module

public import PaperLib.Data.Seq.LazySeqMetric
public import PaperLib.Order.Domain.Algebraic
public import PaperLib.Order.Domain.TarskiKantorovich

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Option.Basic
import Mathlib.Data.Seq.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Image
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Bounds.Image
import Mathlib.Order.Directed
import Mathlib.Order.MinMax
import Mathlib.Order.ScottContinuity

/-!
# Prefix Algebraic `ω`-CPO, Guarded Unfold, and Fair Diagonal Merge on Partial Sequences

This module extends the canonical prefix domain structures
`PaperLib.Data.Seq.{SeqPrefixLE, seqPrefixOrder, seqDirectedSup, seqPrefixOrderOmegaCPO,
seqTrunc}` from `PaperLib.Data.Seq.LazySeqMetric` on `Stream'.Seq α` (potentially infinite lazy
sequences). It develops concatenation indexing and suffix-extension characterizations of
`SeqPrefixLE`, bridges the prefix domain to `Order.IsDirectedComplete`, `Order.IsOmegaCpo`, and
`Order.IsAlgebraicPreorder` using the upstream `IsCompactElement` characterization, proves Scott
and `ω`-Scott continuity of `map`, right-argument `append`, finite prefix truncation `seqTrunc`,
and guarded corecursive unfolds (with Kleene least and unique fixed-point semantics for
`Stream'.Seq.corec`), and constructs the countable Cantor fair diagonalization merge. All results
are proved under standard Lean axioms.

## Main declarations

- `PaperLib.Data.Seq.seqPrefixLE_tail`, `seqPrefixLE_drop`, `get?_append_ofList`,
  `get?_append_of_terminates`, `seqPrefixLE_append_right`, `append_eq_left_of_not_terminates`,
  `seqPrefixLE_iff_exists_append`, `seqPrefixLE_ofList_left_iff_forall_get?`,
  `seqPrefixLE_ofList_left_iff_take`, `take_prefix_take_of_seqPrefixLE`: suffix-extension,
  concatenation indexing, and finite-prefix characterizations extending `SeqPrefixLE`.
- `PaperLib.Data.Seq.isBot_nil_seqPrefixOrder`,
  `isMax_seqPrefixOrder_iff_not_terminates`, `isDirectedComplete_seqPrefixOrder`,
  `isOmegaCpo_seqPrefixOrder`: bottom/maximal characterization and
  `Order.IsDirectedComplete`/`Order.IsOmegaCpo` bridge on `seqPrefixOrder`.
- `PaperLib.Data.Seq.isAlgebraicPreorder_seqPrefixOrder`,
  `seq_prefixOrder_algebraicOmegaCpo_compact`: algebraicity and bundled domain-theoretic
  characterization building on the upstream `IsCompactElement` API.
- `PaperLib.Data.Seq.scottContinuous_seqMap`, `scottContinuous_seqAppend_right`,
  `not_monotone_seqAppend_left`, `scottContinuous_seqTrunc`: Scott and `ω`-Scott continuity of
  `map`, right-argument `append`, and `seqTrunc n`, plus non-monotonicity of left `append`.
- `PaperLib.Data.Seq.seqCorecStepF`, `seqCorecStepF_of_none`, `seqCorecStepF_of_some`,
  `scottContinuous_seqCorecStepF`, `iterate_seqCorecStepF_nil_eq_seqTrunc`,
  `isLeast_and_unique_fixedPt_seqCorecStepF`: Scott-continuous guarded unfold operator and Kleene
  least/unique fixed-point theorem for `corec`.
- `PaperLib.Data.Seq.seqFairDiagonalMerge`, `mem_seqFairDiagonalMerge_iff`,
  `terminates_seqFairDiagonalMerge_iff`, `seq_fairDiagonalMerge_cantorCompleteness`: countable
  Cantor fair diagonalization merge packing all defined entries without premature `none` holes.

## References

* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, Chapters 8–9, doi:10.1017/cbo9780511809088, ISBN 0-521-78451-4.
* S. Abramsky and A. Jung, *Domain theory*, in *Handbook of Logic in Computer Science, Vol. 3:
  Semantic Structures*, Clarendon Press, Oxford, 1994, ISBN 0-19-853762-X.
-/

public section

namespace PaperLib.Data.Seq

universe u v

/-! ### Section 1: Prefix Order Extensions and Concatenation -/

/-- Taking the tail preserves `SeqPrefixLE`. -/
theorem seqPrefixLE_tail {α : Type u} {s t : Stream'.Seq α} (h : SeqPrefixLE s t) :
    SeqPrefixLE s.tail t.tail :=
  fun n a hn => h (n + 1) a hn

/-- Dropping `m` elements preserves `SeqPrefixLE`. -/
theorem seqPrefixLE_drop {α : Type u} {s t : Stream'.Seq α} (h : SeqPrefixLE s t) (m : ℕ) :
    SeqPrefixLE (s.drop m) (t.drop m) := by
  intro n a hn; rw [Stream'.Seq.drop_get?] at hn ⊢; exact h (m + n) a hn

/-- Exact indexing formula for appending a finite list prefix `ofList l` before a sequence `t`. -/
theorem get?_append_ofList {α : Type u} (l : List α) (t : Stream'.Seq α) (n : ℕ) :
    (Stream'.Seq.append (Stream'.Seq.ofList l) t).get? n =
      if n < l.length then l[n]? else t.get? (n - l.length) := by
  induction l generalizing n with
  | nil => simp [Stream'.Seq.ofList_nil, Stream'.Seq.nil_append]
  | cons a l ih =>
    rw [Stream'.Seq.ofList_cons, Stream'.Seq.cons_append]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Stream'.Seq.get?_cons_succ, List.length_cons, Nat.add_lt_add_iff_right,
        List.getElem?_cons_succ, Nat.add_sub_add_right]
      exact ih n

/-- Exact indexing formula for `Stream'.Seq.append s t` when `s` terminates. -/
theorem get?_append_of_terminates {α : Type u} {s t : Stream'.Seq α}
    (hs : s.Terminates) (n : ℕ) :
    (Stream'.Seq.append s t).get? n =
      if n < s.length hs then s.get? n else t.get? (n - s.length hs) := by
  have h1 := get?_append_ofList (s.toList hs) t n
  rwa [Stream'.Seq.ofList_toList s hs, Stream'.Seq.length_toList s hs,
    Stream'.Seq.getElem?_toList s hs] at h1

/-- If `s.get? n = some a`, appending any `t` preserves the entry at index `n`. -/
theorem get?_append_of_get?_eq_some {α : Type u} {s t : Stream'.Seq α} {n : ℕ} {a : α}
    (h : s.get? n = some a) : (Stream'.Seq.append s t).get? n = some a := by
  induction n generalizing s with
  | zero =>
    cases s using Stream'.Seq.recOn with
    | nil => simp at h
    | cons x s' => simp only [Stream'.Seq.get?_cons_zero] at h; simp [Stream'.Seq.cons_append, h]
  | succ n ih =>
    cases s using Stream'.Seq.recOn with
    | nil => simp at h
    | cons x s' =>
      simp only [Stream'.Seq.get?_cons_succ] at h
      simpa [Stream'.Seq.cons_append] using ih h

/-- Every sequence is a prefix of its right-concatenation `s.append t`. -/
theorem seqPrefixLE_append_right {α : Type u} (s t : Stream'.Seq α) :
    SeqPrefixLE s (Stream'.Seq.append s t) :=
  fun _ _ h => get?_append_of_get?_eq_some h

/-- Appending any sequence to an infinite sequence leaves it unchanged. -/
theorem append_eq_left_of_not_terminates {α : Type u} {s : Stream'.Seq α}
    (hinf : ¬ s.Terminates) (t : Stream'.Seq α) : Stream'.Seq.append s t = s :=
  (seqPrefixLE_eq_of_not_terminates (seqPrefixLE_append_right s t) hinf).symm

/-- `SeqPrefixLE s t` holds if and only if `t = s.append u` for some suffix sequence `u`. -/
theorem seqPrefixLE_iff_exists_append {α : Type u} {s t : Stream'.Seq α} :
    SeqPrefixLE s t ↔ ∃ u : Stream'.Seq α, t = Stream'.Seq.append s u := by
  constructor
  · intro hst
    by_cases hs : s.Terminates
    · refine ⟨t.drop (s.length hs), Stream'.Seq.ext fun n => ?_⟩
      rw [get?_append_of_terminates hs n]
      split_ifs with hn
      · obtain ⟨a, ha⟩ := (Stream'.Seq.lt_length_iff (h := hs)).mp hn
        have hs_eq : s.get? n = some a := ha
        rw [hs_eq]; exact hst n a hs_eq
      · rw [Stream'.Seq.drop_get?]; congr 1; omega
    · exact ⟨Stream'.Seq.nil, by
        rw [Stream'.Seq.append_nil]; exact (seqPrefixLE_eq_of_not_terminates hst hs).symm⟩
  · rintro ⟨u, rfl⟩; exact seqPrefixLE_append_right s u

/-- Prefix comparison against a finite list `ofList l` reduces to `l.length`-bounded indexing. -/
theorem seqPrefixLE_ofList_left_iff_forall_get? {α : Type u} (l : List α) (s : Stream'.Seq α) :
    SeqPrefixLE (Stream'.Seq.ofList l) s ↔
      ∀ k (hk : k < l.length), s.get? k = some l[k] := by
  constructor
  · intro h k hk
    exact h k l[k] (by rw [Stream'.Seq.ofList_get?, List.getElem?_eq_getElem hk])
  · intro h n a hn
    rw [Stream'.Seq.ofList_get?] at hn
    by_cases hlt : n < l.length
    · rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hn; exact hn ▸ h n hlt
    · rw [List.getElem?_eq_none (Nat.not_lt.mp hlt)] at hn; cases hn

/-- Prefix comparison `ofList l ≤ s` holds iff taking `l.length` elements of `s` recovers `l`. -/
theorem seqPrefixLE_ofList_left_iff_take {α : Type u} (l : List α) (s : Stream'.Seq α) :
    SeqPrefixLE (Stream'.Seq.ofList l) s ↔ s.take l.length = l := by
  rw [seqPrefixLE_ofList_left_iff_forall_get?]
  constructor
  · intro h; apply List.ext_getElem?; intro k; rw [Stream'.Seq.getElem?_take]
    split_ifs with hk
    · rw [List.getElem?_eq_getElem hk]; exact h k hk
    · rw [List.getElem?_eq_none (Nat.not_lt.mp hk)]
  · intro h k hk
    have hget := congrArg (fun m : List α => m[k]?) h
    rw [Stream'.Seq.getElem?_take, List.getElem?_eq_getElem hk] at hget
    simpa [hk] using hget

/-- Taking `n` elements is monotone from `SeqPrefixLE` to the list prefix relation. -/
theorem take_prefix_take_of_seqPrefixLE {α : Type u} (n : ℕ) {s t : Stream'.Seq α}
    (hst : SeqPrefixLE s t) : s.take n <+: t.take n :=
  seqPrefixLE_ofList_iff.mp (seqTrunc_mono_seq n hst)

/-! ### Section 2: Bottom, Maximal Elements, and `Order` Completeness Bridge -/

/-- `Stream'.Seq.nil` is the least element of `(Stream'.Seq α, seqPrefixOrder α)`. -/
theorem isBot_nil_seqPrefixOrder (α : Type u) :
    let _ := seqPrefixOrder α
    IsBot (Stream'.Seq.nil : Stream'.Seq α) := fun s => nil_seqPrefixLE s

/-- Over a nonempty alphabet, maximal elements in `seqPrefixOrder α` are precisely the infinite
(non-terminating) sequences. -/
theorem isMax_seqPrefixOrder_iff_not_terminates {α : Type u} [Nonempty α] {s : Stream'.Seq α} :
    (let _ := seqPrefixOrder α; IsMax s) ↔ ¬ s.Terminates := by
  dsimp only
  let _ := seqPrefixOrder α
  constructor
  · intro hmax hs
    obtain ⟨a⟩ := ‹Nonempty α›
    let t := Stream'.Seq.append s (Stream'.Seq.ofList [a])
    have hEq : s = t := le_antisymm (seqPrefixLE_append_right s _)
      (hmax (seqPrefixLE_append_right s _))
    have ht_some : t.get? (s.length hs) = some a := by
      dsimp [t]; rw [get?_append_of_terminates hs (s.length hs)]; simp
    have hs_none : s.get? (s.length hs) = none :=
      (Stream'.Seq.length_le_iff (h := hs)).mp (le_refl _)
    rw [← hEq, hs_none] at ht_some; cases ht_some
  · intro hinf t hst
    rw [seqPrefixLE_eq_of_not_terminates hst hinf]

/-- `(Stream'.Seq α, seqPrefixOrder α)` is directed-complete (`Order.IsDirectedComplete`). -/
theorem isDirectedComplete_seqPrefixOrder (α : Type u) :
    let _ := seqPrefixOrder α
    Order.IsDirectedComplete (Stream'.Seq α) := by
  dsimp only; let _ := seqPrefixOrder α
  exact ⟨seqPrefixOrder_dcpo α⟩

/-- `(Stream'.Seq α, seqPrefixOrder α)` is an `ω`-cpo (`Order.IsOmegaCpo`). -/
theorem isOmegaCpo_seqPrefixOrder (α : Type u) :
    let _ := seqPrefixOrder α
    Order.IsOmegaCpo (Stream'.Seq α) := by
  dsimp only; let _ := seqPrefixOrderOmegaCPO α
  exact Order.isOmegaCpo_of_omegaCompletePartialOrder

/-! ### Section 3: Algebraicity and Domain Characterization -/

/-- `(Stream'.Seq α, seqPrefixOrder α)` is an algebraic preorder (`Order.IsAlgebraicPreorder`). -/
theorem isAlgebraicPreorder_seqPrefixOrder (α : Type u) :
    let _ := seqPrefixOrder α
    Order.IsAlgebraicPreorder (Stream'.Seq α) := by
  dsimp only; let _ := seqPrefixOrder α
  rw [Order.isAlgebraicPreorder_iff_compact_le]
  refine ⟨fun s =>
      ⟨Stream'.Seq.nil, Stream'.Seq.ofList_nil ▸ isCompactElement_ofList [], nil_seqPrefixLE s⟩,
    ?_, fun s => ⟨fun _ hx => hx.2, fun u hu => (isLUB_range_seqTrunc s).2 ?_⟩⟩
  · intro s x hx y hy
    obtain ⟨lx, rfl⟩ := isCompactElement_seqPrefixOrder_iff_exists_ofList.mp hx.1
    obtain ⟨ly, rfl⟩ := isCompactElement_seqPrefixOrder_iff_exists_ofList.mp hy.1
    let N := max lx.length ly.length
    have hlt_of : ∀ (l : List α) {k a}, (Stream'.Seq.ofList l).get? k = some a → k < l.length := by
      intro l k a hk; rw [Stream'.Seq.ofList_get?] at hk; by_contra hge
      rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hk; cases hk
    refine ⟨seqTrunc N s,
      ⟨isCompactElement_ofList (s.take N), seqTrunc_le_self N s⟩,
      fun k a hk => by
        rw [seqTrunc_get?]
        have hN : k < N := lt_of_lt_of_le (hlt_of lx hk) (le_max_left _ _)
        simpa [hN] using hx.2 k a hk,
      fun k a hk => by
        rw [seqTrunc_get?]
        have hN : k < N := lt_of_lt_of_le (hlt_of ly hk) (le_max_right _ _)
        simpa [hN] using hy.2 k a hk⟩
  · rintro _ ⟨n, rfl⟩
    exact hu ⟨isCompactElement_ofList (s.take n), seqTrunc_le_self n s⟩

/-- Bundled domain-theoretic theorem for `(Stream'.Seq α, seqPrefixOrder α)`: directed
completeness, `ω`-cpo property, algebraicity, characterization of compact elements as finite
sequences `ofList l`, and `l.length`-bounded prefix checks. -/
theorem seq_prefixOrder_algebraicOmegaCpo_compact (α : Type u) :
    let _ := seqPrefixOrder α
    Order.IsDirectedComplete (Stream'.Seq α) ∧
    Order.IsOmegaCpo (Stream'.Seq α) ∧
    Order.IsAlgebraicPreorder (Stream'.Seq α) ∧
    (∀ s : Stream'.Seq α, IsCompactElement s ↔ ∃ l : List α, s = Stream'.Seq.ofList l) ∧
    (∀ (l : List α) (s : Stream'.Seq α),
      SeqPrefixLE (Stream'.Seq.ofList l) s ↔
        ∀ k (hk : k < l.length), s.get? k = some l[k]) :=
  ⟨isDirectedComplete_seqPrefixOrder α,
   isOmegaCpo_seqPrefixOrder α,
   isAlgebraicPreorder_seqPrefixOrder α,
   fun _ => isCompactElement_seqPrefixOrder_iff_exists_ofList,
   fun l s => seqPrefixLE_ofList_left_iff_forall_get? l s⟩

/-! ### Section 4: Scott Continuity of Sequence Operations and Sharpness Counterexample -/

private theorem scottContinuous_of_get?_seqDirectedSup {α : Type u} {β : Type v}
    (F : Stream'.Seq α → Stream'.Seq β)
    (hmono : ∀ ⦃s t⦄, SeqPrefixLE s t → SeqPrefixLE (F s) (F t))
    (hget : ∀ (D : Set (Stream'.Seq α)) (hne : D.Nonempty) (hdir : DirectedOn SeqPrefixLE D)
      (n : ℕ) (b : β),
      (F (seqDirectedSup D hne hdir)).get? n = some b ↔ ∃ s ∈ D, (F s).get? n = some b) :
    let _ := seqPrefixOrder α
    let _ := seqPrefixOrder β
    ScottContinuous F := by
  dsimp only; let _ := seqPrefixOrder α; let _ := seqPrefixOrder β
  intro D hne hdir a hlub
  have ha_eq : a = seqDirectedSup D hne hdir := hlub.unique (isLUB_seqDirectedSup hne hdir)
  have hdir_img : DirectedOn SeqPrefixLE (F '' D) := hdir.mono_comp (fun _ _ h => hmono h)
  have hEq : F a = seqDirectedSup (F '' D) (hne.image F) hdir_img := by
    apply Stream'.Seq.ext; intro n; apply Option.ext; intro b
    rw [ha_eq, mem_get?_seqDirectedSup_iff, hget D hne hdir n b]; simp
  rw [hEq]; exact isLUB_seqDirectedSup (hne.image F) hdir_img

/-- `Stream'.Seq.map f` is Scott-continuous with respect to `seqPrefixOrder`. -/
theorem scottContinuous_seqMap {α : Type u} {β : Type v} (f : α → β) :
    let _ := seqPrefixOrder α
    let _ := seqPrefixOrder β
    ScottContinuous (Stream'.Seq.map f) := by
  apply scottContinuous_of_get?_seqDirectedSup (Stream'.Seq.map f) (fun _ _ => seqPrefixLE_map f)
  intro D hne hdir n b; rw [Stream'.Seq.map_get?]
  constructor
  · intro h
    cases hget : (seqDirectedSup D hne hdir).get? n with
    | none => simp [hget] at h
    | some x =>
      rw [hget, Option.map_some, Option.some.injEq] at h
      obtain ⟨s, hsD, hs⟩ := (mem_get?_seqDirectedSup_iff hne hdir n x).mp hget
      exact ⟨s, hsD, by rw [Stream'.Seq.map_get?, hs, Option.map_some, h]⟩
  · rintro ⟨s, hsD, hs⟩; rw [Stream'.Seq.map_get?] at hs
    cases hget : s.get? n with
    | none => simp [hget] at hs
    | some x =>
      rw [hget, Option.map_some, Option.some.injEq] at hs
      rw [(mem_get?_seqDirectedSup_iff hne hdir n x).mpr ⟨s, hsD, hget⟩, Option.map_some, hs]

/-- `Stream'.Seq.map f` is `ω`-Scott-continuous with respect to `seqPrefixOrderOmegaCPO`. -/
theorem ωScottContinuous_seqMap {α : Type u} {β : Type v} (f : α → β) :
    let _ := seqPrefixOrderOmegaCPO α
    let _ := seqPrefixOrderOmegaCPO β
    OmegaCompletePartialOrder.ωScottContinuous (Stream'.Seq.map f) := by
  dsimp only; let _ := seqPrefixOrderOmegaCPO α; let _ := seqPrefixOrderOmegaCPO β
  exact (scottContinuous_seqMap f).ωScottContinuous

/-- Right-argument concatenation is monotone in its second argument under `SeqPrefixLE`. -/
theorem seqPrefixLE_append_mono_right {α : Type u} (s : Stream'.Seq α) {t₁ t₂ : Stream'.Seq α}
    (h : SeqPrefixLE t₁ t₂) :
    SeqPrefixLE (Stream'.Seq.append s t₁) (Stream'.Seq.append s t₂) := by
  by_cases hs : s.Terminates
  · intro n a ha; rw [get?_append_of_terminates hs n] at ha ⊢
    split_ifs at ha with hn
    · simpa [hn] using ha
    · simpa [hn] using h (n - s.length hs) a ha
  · rw [append_eq_left_of_not_terminates hs t₁, append_eq_left_of_not_terminates hs t₂]
    exact seqPrefixLE_refl s

/-- Right-argument concatenation `fun t => s.append t` is Scott-continuous. -/
theorem scottContinuous_seqAppend_right {α : Type u} (s : Stream'.Seq α) :
    let _ := seqPrefixOrder α
    ScottContinuous (Stream'.Seq.append s) := by
  apply scottContinuous_of_get?_seqDirectedSup (Stream'.Seq.append s)
    (fun _ _ => seqPrefixLE_append_mono_right s)
  intro D hne hdir n x
  by_cases hs : s.Terminates
  · rw [get?_append_of_terminates hs n]
    split_ifs with hn
    · exact ⟨fun hsn => let ⟨t, htD⟩ := hne;
        ⟨t, htD, by rw [get?_append_of_terminates hs n]; simpa [hn] using hsn⟩,
        fun ⟨t, _, ht⟩ => by rw [get?_append_of_terminates hs n] at ht; simpa [hn] using ht⟩
    · rw [mem_get?_seqDirectedSup_iff]
      exact ⟨fun ⟨t, htD, ht⟩ =>
        ⟨t, htD, by rw [get?_append_of_terminates hs n]; simpa [hn] using ht⟩,
        fun ⟨t, htD, ht⟩ => by
          rw [get?_append_of_terminates hs n] at ht; exact ⟨t, htD, by simpa [hn] using ht⟩⟩
  · simp only [append_eq_left_of_not_terminates hs]
    exact ⟨fun h => let ⟨t, htD⟩ := hne; ⟨t, htD, h⟩, fun ⟨_, _, h⟩ => h⟩

/-- Right-argument concatenation `fun t => s.append t` is `ω`-Scott-continuous. -/
theorem ωScottContinuous_seqAppend_right {α : Type u} (s : Stream'.Seq α) :
    let _ := seqPrefixOrderOmegaCPO α
    OmegaCompletePartialOrder.ωScottContinuous (Stream'.Seq.append s) := by
  dsimp only; let _ := seqPrefixOrderOmegaCPO α
  exact (scottContinuous_seqAppend_right s).ωScottContinuous

/-- Sharpness counterexample: over any nontrivial alphabet, left-argument concatenation
`fun s => s.append t` fails to be monotone whenever `t ≠ Stream'.Seq.nil`. -/
theorem not_monotone_seqAppend_left {α : Type u} [Nontrivial α] {t : Stream'.Seq α}
    (ht : t ≠ Stream'.Seq.nil) :
    let _ := seqPrefixOrder α
    ¬ Monotone (fun s : Stream'.Seq α => Stream'.Seq.append s t) := by
  dsimp only; let _ := seqPrefixOrder α
  intro hmono
  cases ht0 : t.get? 0 with
  | none => exact ht (Stream'.Seq.get?_zero_eq_none.mp ht0)
  | some b =>
    obtain ⟨a, hab⟩ := exists_ne b
    have hle : (Stream'.Seq.nil : Stream'.Seq α) ≤ Stream'.Seq.cons a Stream'.Seq.nil :=
      nil_seqPrefixLE _
    have hres := hmono hle 0 b (by simpa [Stream'.Seq.nil_append] using ht0)
    dsimp only at hres
    rw [Stream'.Seq.cons_append, Stream'.Seq.get?_cons_zero, Option.some.injEq] at hres
    exact hab hres

/-- Finite prefix truncation `seqTrunc n` is monotone with respect to `seqPrefixOrder α`. -/
theorem monotone_seqTrunc {α : Type u} (n : ℕ) :
    let _ := seqPrefixOrder α
    Monotone (seqTrunc (α := α) n) :=
  fun _ _ h => seqTrunc_mono_seq n h

/-- Finite prefix truncation `seqTrunc n` is Scott-continuous with respect to `seqPrefixOrder α`. -/
theorem scottContinuous_seqTrunc {α : Type u} (n : ℕ) :
    let _ := seqPrefixOrder α
    ScottContinuous (seqTrunc (α := α) n) := by
  apply scottContinuous_of_get?_seqDirectedSup (seqTrunc (α := α) n)
    (fun _ _ => seqTrunc_mono_seq n)
  intro D hne hdir k x; rw [seqTrunc_get?]
  split_ifs with hkn
  · rw [mem_get?_seqDirectedSup_iff]
    exact ⟨fun ⟨s, hsD, hs⟩ => ⟨s, hsD, by rw [seqTrunc_get?]; simpa [hkn] using hs⟩,
      fun ⟨s, hsD, hs⟩ => by rw [seqTrunc_get?] at hs; exact ⟨s, hsD, by simpa [hkn] using hs⟩⟩
  · exact ⟨False.elim,
      fun ⟨s, _, hs⟩ => by rw [seqTrunc_get?] at hs; simp [hkn] at hs⟩

/-- Finite prefix truncation `seqTrunc n` is `ω`-Scott-continuous with respect to
`seqPrefixOrderOmegaCPO α`. -/
theorem ωScottContinuous_seqTrunc {α : Type u} (n : ℕ) :
    let _ := seqPrefixOrderOmegaCPO α
    OmegaCompletePartialOrder.ωScottContinuous (seqTrunc (α := α) n) := by
  dsimp only; let _ := seqPrefixOrderOmegaCPO α
  exact (scottContinuous_seqTrunc n).ωScottContinuous

/-! ### Section 5: Guarded Corecursive Unfold as Kleene Least and Unique Fixed Point -/

/-- One-step guarded corecursive unfold functional associated to a coalgebra
`step : β → Option (α × β)`. -/
@[expose] def seqCorecStepF {α : Type u} {β : Type v}
    (step : β → Option (α × β)) (g : β → Stream'.Seq α) : β → Stream'.Seq α :=
  fun b =>
    match step b with
    | none => Stream'.Seq.nil
    | some (a, b') => Stream'.Seq.cons a (g b')

/-- Value of `seqCorecStepF step g b` when `step b = none`. -/
@[simp]
theorem seqCorecStepF_of_none {α : Type u} {β : Type v}
    {step : β → Option (α × β)} (g : β → Stream'.Seq α) {b : β}
    (hb : step b = none) :
    seqCorecStepF step g b = Stream'.Seq.nil := by
  simp [seqCorecStepF, hb]

/-- Value of `seqCorecStepF step g b` when `step b = some (a, b')`. -/
theorem seqCorecStepF_of_some {α : Type u} {β : Type v}
    {step : β → Option (α × β)} (g : β → Stream'.Seq α) {b : β}
    {a : α} {b' : β} (hb : step b = some (a, b')) :
    seqCorecStepF step g b = Stream'.Seq.cons a (g b') := by
  simp [seqCorecStepF, hb]

/-- Pointwise evaluation of `seqCorecStepF`. -/
theorem seqCorecStepF_apply {α : Type u} {β : Type v}
    (step : β → Option (α × β)) (g : β → Stream'.Seq α) (b : β) :
    seqCorecStepF step g b =
      match step b with
      | none => Stream'.Seq.nil
      | some (a, b') => Stream'.Seq.cons a (g b') := rfl

/-- Prepending a fixed element `Stream'.Seq.cons a` is Scott-continuous. -/
theorem scottContinuous_seqCons {α : Type u} (a : α) :
    let _ := seqPrefixOrder α
    ScottContinuous (Stream'.Seq.cons a) := by
  dsimp only; let _ := seqPrefixOrder α
  have hfun : Stream'.Seq.cons a = Stream'.Seq.append (Stream'.Seq.ofList [a]) := by
    funext s
    rw [Stream'.Seq.ofList_cons, Stream'.Seq.ofList_nil, Stream'.Seq.cons_append,
      Stream'.Seq.nil_append]
  rw [hfun]; exact scottContinuous_seqAppend_right (Stream'.Seq.ofList [a])

/-- The one-step corecursive unfold operator `seqCorecStepF step` is monotone on
`β → Stream'.Seq α` under the pointwise prefix order. -/
theorem monotone_seqCorecStepF {α : Type u} {β : Type v} (step : β → Option (α × β)) :
    let _ := seqPrefixOrder α
    Monotone (seqCorecStepF step) := by
  dsimp only; let _ := seqPrefixOrder α
  intro g₁ g₂ hle b; simp only [seqCorecStepF_apply]
  cases step b with
  | none => exact seqPrefixLE_refl _
  | some p => exact seqPrefixLE_cons p.1 (hle p.2)

/-- The one-step corecursive unfold operator `seqCorecStepF step` is Scott-continuous on
`β → Stream'.Seq α` under the pointwise prefix order. -/
theorem scottContinuous_seqCorecStepF {α : Type u} {β : Type v} (step : β → Option (α × β)) :
    let _ := seqPrefixOrder α
    ScottContinuous (seqCorecStepF step) := by
  dsimp only; let _ := seqPrefixOrder α
  intro D hne hdir u hlub
  rw [isLUB_pi] at hlub ⊢; intro b
  have hImg : Function.eval b '' (seqCorecStepF step '' D) =
      (fun g : β → Stream'.Seq α => seqCorecStepF step g b) '' D := by ext x; simp [Function.eval]
  rw [hImg, seqCorecStepF_apply]
  cases hstep : step b with
  | none =>
    have hconst : (fun g : β → Stream'.Seq α => seqCorecStepF step g b) '' D =
        {Stream'.Seq.nil} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff, seqCorecStepF_apply, hstep]
      exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => let ⟨g, hg⟩ := hne; ⟨g, hg, h.symm⟩⟩
    rw [hconst]; exact isLUB_singleton
  | some p =>
    rcases p with ⟨a, b'⟩
    have hcomp : (fun g : β → Stream'.Seq α => seqCorecStepF step g b) '' D =
        Stream'.Seq.cons a '' (Function.eval b' '' D) := by
      ext y; simp only [Set.mem_image, seqCorecStepF_apply, hstep, Function.eval]
      exact ⟨fun ⟨g, hgD, h⟩ => ⟨g b', ⟨g, hgD, rfl⟩, h⟩,
        fun ⟨_, ⟨g, hgD, rfl⟩, h⟩ => ⟨g, hgD, h⟩⟩
    rw [hcomp]
    exact scottContinuous_seqCons a (hne.image _) (hdir.mono_comp (fun _ _ h => h b')) (hlub b')

/-- The one-step corecursive unfold operator `seqCorecStepF step` is `ω`-Scott-continuous on
`β → Stream'.Seq α`. -/
theorem ωScottContinuous_seqCorecStepF {α : Type u} {β : Type v} (step : β → Option (α × β)) :
    let _ := seqPrefixOrderOmegaCPO α
    OmegaCompletePartialOrder.ωScottContinuous (seqCorecStepF step) := by
  dsimp only; let _ := seqPrefixOrderOmegaCPO α
  exact (scottContinuous_seqCorecStepF step).ωScottContinuous

/-- The `n`-th Kleene iterate of `seqCorecStepF step` from `fun _ => .nil` produces the exact
`n`-prefix truncation `seqTrunc n` of `Stream'.Seq.corec step`. -/
theorem iterate_seqCorecStepF_nil_eq_seqTrunc {α : Type u} {β : Type v}
    (step : β → Option (α × β)) (n : ℕ) (b : β) :
    ((seqCorecStepF step)^[n] (fun _ => Stream'.Seq.nil)) b =
      seqTrunc n (Stream'.Seq.corec step b) := by
  induction n generalizing b with
  | zero => simp [seqTrunc_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', seqCorecStepF_apply]
    cases hstep : step b with
    | none => rw [Stream'.Seq.corec_nil step b hstep, seqTrunc_nil]
    | some p =>
      rcases p with ⟨a, b'⟩; dsimp only
      rw [Stream'.Seq.corec_cons hstep, ih b']
      apply Stream'.Seq.ext; intro k
      cases k with
      | zero => simp [seqTrunc_get?]
      | succ k => simp [seqTrunc_get?]

/-- `Stream'.Seq.corec step` is the least upper bound of the Kleene iterates of `seqCorecStepF step`
starting from `fun _ => Stream'.Seq.nil`. -/
theorem isLUB_range_iterate_seqCorecStepF {α : Type u} {β : Type v}
    (step : β → Option (α × β)) :
    let _ := seqPrefixOrder α
    IsLUB (Set.range fun n : ℕ => (seqCorecStepF step)^[n] (fun _ => Stream'.Seq.nil))
      (Stream'.Seq.corec step) := by
  dsimp only; let _ := seqPrefixOrder α
  rw [isLUB_pi]; intro b
  have hEq : Function.eval b ''
      Set.range (fun n : ℕ => (seqCorecStepF step)^[n] (fun _ => Stream'.Seq.nil)) =
      Set.range (fun n : ℕ => seqTrunc n (Stream'.Seq.corec step b)) := by
    ext x; simp only [Set.mem_image, Set.mem_range, Function.eval]
    refine ⟨fun ⟨_, ⟨n, rfl⟩, h⟩ => ?_, fun ⟨n, h⟩ => ?_⟩
    · exact ⟨n, (iterate_seqCorecStepF_nil_eq_seqTrunc step n b).symm.trans h⟩
    · exact ⟨(seqCorecStepF step)^[n] (fun _ => Stream'.Seq.nil), ⟨n, rfl⟩,
        (iterate_seqCorecStepF_nil_eq_seqTrunc step n b).trans h⟩
  rw [hEq]; exact isLUB_range_seqTrunc (Stream'.Seq.corec step b)

/-- `Stream'.Seq.corec step` equals the `ω`-supremum of the Kleene iteration chain in
`seqPrefixOrderOmegaCPO α`. -/
theorem ωSup_iterateChain_seqCorecStepF_eq_corec {α : Type u} {β : Type v}
    (step : β → Option (α × β)) :
    let _ := seqPrefixOrderOmegaCPO α
    OmegaCompletePartialOrder.ωSup
      (OmegaCompletePartialOrder.fixedPoints.iterateChain
        ⟨seqCorecStepF step, monotone_seqCorecStepF step⟩
        (fun _ => Stream'.Seq.nil) (fun _ => nil_seqPrefixLE _)) =
      Stream'.Seq.corec step := by
  dsimp only; let _ := seqPrefixOrderOmegaCPO α
  refine (OmegaCompletePartialOrder.ωSup_eq_of_isLUB ?_).symm
  have hrange : Set.range (OmegaCompletePartialOrder.fixedPoints.iterateChain
      ⟨seqCorecStepF step, monotone_seqCorecStepF step⟩
      (fun _ => Stream'.Seq.nil) (fun _ => nil_seqPrefixLE _)) =
      Set.range (fun n : ℕ => (seqCorecStepF step)^[n] (fun _ => Stream'.Seq.nil)) := by
    ext g; rfl
  rw [hrange]; exact isLUB_range_iterate_seqCorecStepF step

/-- `Stream'.Seq.corec step` is a fixed point of `seqCorecStepF step`. -/
theorem isFixedPt_seqCorecStepF_corec {α : Type u} {β : Type v}
    (step : β → Option (α × β)) :
    Function.IsFixedPt (seqCorecStepF step) (Stream'.Seq.corec step) := by
  funext b; rw [seqCorecStepF_apply]
  cases hstep : step b with
  | none => exact (Stream'.Seq.corec_nil step b hstep).symm
  | some p => exact (Stream'.Seq.corec_cons hstep).symm

/-- Uniqueness of fixed points of the guarded corecursive step operator `seqCorecStepF step`. -/
theorem eq_corec_of_isFixedPt_seqCorecStepF {α : Type u} {β : Type v}
    (step : β → Option (α × β)) {g : β → Stream'.Seq α}
    (hg : Function.IsFixedPt (seqCorecStepF step) g) :
    g = Stream'.Seq.corec step := by
  funext b; apply Stream'.Seq.ext; intro n
  induction n generalizing b with
  | zero =>
    rw [(congrFun hg b).symm, seqCorecStepF_apply]
    cases hstep : step b with
    | none => rw [Stream'.Seq.corec_nil step b hstep]
    | some p => rw [Stream'.Seq.corec_cons hstep]; simp
  | succ n ih =>
    rw [(congrFun hg b).symm, seqCorecStepF_apply]
    cases hstep : step b with
    | none => rw [Stream'.Seq.corec_nil step b hstep]
    | some p =>
      rw [Stream'.Seq.corec_cons hstep]; simp only [Stream'.Seq.get?_cons_succ]; exact ih p.2

/-- `Stream'.Seq.corec step` is both the Kleene least fixed point and the unique fixed point of
`seqCorecStepF step`. -/
theorem isLeast_and_unique_fixedPt_seqCorecStepF {α : Type u} {β : Type v}
    (step : β → Option (α × β)) :
    let _ := seqPrefixOrder α
    IsLUB (Set.range fun n : ℕ => (seqCorecStepF step)^[n] (fun _ => Stream'.Seq.nil))
      (Stream'.Seq.corec step) ∧
    IsLeast {g : β → Stream'.Seq α | Function.IsFixedPt (seqCorecStepF step) g}
      (Stream'.Seq.corec step) ∧
    (∀ g : β → Stream'.Seq α,
      Function.IsFixedPt (seqCorecStepF step) g ↔ g = Stream'.Seq.corec step) := by
  dsimp only; let _ := seqPrefixOrder α
  exact ⟨isLUB_range_iterate_seqCorecStepF step,
    ⟨isFixedPt_seqCorecStepF_corec step,
      fun g hg => by rw [eq_corec_of_isFixedPt_seqCorecStepF step hg]⟩,
    fun g => ⟨eq_corec_of_isFixedPt_seqCorecStepF step,
      fun h => h ▸ isFixedPt_seqCorecStepF_corec step⟩⟩

/-! ### Section 6: Countable Cantor Fair Diagonalization Merge -/

private def cantorDefinedPred {α : Type u} (f : ℕ → Stream'.Seq α) (k : ℕ) : Prop :=
  ((f k.unpair.1).get? k.unpair.2).isSome

private theorem finite_cantorDefinedPred_iff {α : Type u} (f : ℕ → Stream'.Seq α) :
    (Set.ofPred (cantorDefinedPred f)).Finite ↔
      {p : ℕ × ℕ | ((f p.1).get? p.2).isSome}.Finite := by
  have himg : Nat.unpair '' Set.ofPred (cantorDefinedPred f) =
      {p : ℕ × ℕ | ((f p.1).get? p.2).isSome} := by
    ext ⟨i, j⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, cantorDefinedPred]
    exact ⟨fun ⟨_, hk, hEq⟩ => by rw [hEq] at hk; exact hk,
      fun hij => ⟨Nat.pair i j, by simpa [Nat.unpair_pair] using hij, Nat.unpair_pair i j⟩⟩
  rw [← himg]
  refine ⟨Set.Finite.image Nat.unpair, fun hfin => hfin.of_finite_image fun k₁ _ k₂ _ hEq => ?_⟩
  have h1 := congrArg (fun p : ℕ × ℕ => Nat.pair p.1 p.2) hEq
  simpa [Nat.pair_unpair] using h1

/-- Countable Cantor fair diagonalization merge of a family `f : ℕ → Stream'.Seq α`, packing all
defined entries `(f k.unpair.1).get? k.unpair.2` in strictly increasing Cantor code order via
`Nat.nth` without premature `none` holes. -/
noncomputable def seqFairDiagonalMerge {α : Type u} (f : ℕ → Stream'.Seq α) : Stream'.Seq α := by
  classical
  exact ⟨fun n =>
    if _ : ∀ hf : (Set.ofPred (cantorDefinedPred f)).Finite, n < hf.toFinset.card then
      (f (Nat.nth (cantorDefinedPred f) n).unpair.1).get? (Nat.nth (cantorDefinedPred f) n).unpair.2
    else none,
   by
     intro n hn
     dsimp only at hn ⊢
     split_ifs with hsucc
     · exfalso
       have hn_lt : ∀ hf : (Set.ofPred (cantorDefinedPred f)).Finite, n < hf.toFinset.card :=
         fun hf => Nat.lt_of_succ_lt (hsucc hf)
       split_ifs at hn
       have hsome : cantorDefinedPred f (Nat.nth (cantorDefinedPred f) n) := Nat.nth_mem n hn_lt
       dsimp [cantorDefinedPred] at hsome
       simp [hn] at hsome
     · rfl⟩

private theorem get?_seqFairDiagonalMerge_eq_some_iff {α : Type u} (f : ℕ → Stream'.Seq α)
    (n : ℕ) (a : α) :
    (seqFairDiagonalMerge f).get? n = some a ↔
      (∀ hf : (Set.ofPred (cantorDefinedPred f)).Finite, n < hf.toFinset.card) ∧
      (f (Nat.nth (cantorDefinedPred f) n).unpair.1).get?
        (Nat.nth (cantorDefinedPred f) n).unpair.2 = some a := by
  classical
  change (if _ : ∀ hf : (Set.ofPred (cantorDefinedPred f)).Finite, n < hf.toFinset.card then
    (f (Nat.nth (cantorDefinedPred f) n).unpair.1).get? (Nat.nth (cantorDefinedPred f) n).unpair.2
  else none) = some a ↔ _
  split_ifs with hn
  · exact ⟨fun h => ⟨hn, h⟩, fun ⟨_, h⟩ => h⟩
  · exact ⟨False.elim, fun ⟨h, _⟩ => (hn h).elim⟩

/-- Cantor membership completeness of countable fair diagonalization merge: an element occurs in
`seqFairDiagonalMerge f` if and only if it occurs in `f i` for some `i : ℕ`. -/
theorem mem_seqFairDiagonalMerge_iff {α : Type u} {f : ℕ → Stream'.Seq α} {a : α} :
    a ∈ seqFairDiagonalMerge f ↔ ∃ i : ℕ, a ∈ f i := by
  constructor
  · intro ha
    obtain ⟨n, hn⟩ := Stream'.Seq.mem_iff_exists_get?.mp ha
    obtain ⟨_, hget⟩ := (get?_seqFairDiagonalMerge_eq_some_iff f n a).mp hn.symm
    exact ⟨(Nat.nth (cantorDefinedPred f) n).unpair.1, Stream'.Seq.get?_mem hget⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := Stream'.Seq.mem_iff_exists_get?.mp hi
    have hp : cantorDefinedPred f (Nat.pair i j) := by
      dsimp [cantorDefinedPred]; rw [Nat.unpair_pair, ← hj]; rfl
    obtain ⟨n, hn, hnth⟩ := Nat.exists_lt_card_nth_eq hp
    have hget : (seqFairDiagonalMerge f).get? n = some a :=
      (get?_seqFairDiagonalMerge_eq_some_iff f n a).mpr ⟨hn, by
        rw [hnth, Nat.unpair_pair]; exact hj.symm⟩
    exact Stream'.Seq.get?_mem hget

/-- Termination characterization of `seqFairDiagonalMerge f`: the merged sequence terminates if
and only if the set of defined `(row, index)` slots across `f` is finite. -/
theorem terminates_seqFairDiagonalMerge_iff {α : Type u} (f : ℕ → Stream'.Seq α) :
    (seqFairDiagonalMerge f).Terminates ↔
      {p : ℕ × ℕ | ((f p.1).get? p.2).isSome}.Finite := by
  classical
  rw [← finite_cantorDefinedPred_iff f]
  constructor
  · rintro ⟨n, hn⟩
    change (if _ : ∀ hf : (Set.ofPred (cantorDefinedPred f)).Finite, n < hf.toFinset.card then
      (f (Nat.nth (cantorDefinedPred f) n).unpair.1).get? (Nat.nth (cantorDefinedPred f) n).unpair.2
    else none) = none at hn
    split_ifs at hn with hlt
    · have hsome : cantorDefinedPred f (Nat.nth (cantorDefinedPred f) n) := Nat.nth_mem n hlt
      dsimp [cantorDefinedPred] at hsome; simp [hn] at hsome
    · push Not at hlt; exact hlt.choose
  · intro hf
    refine ⟨hf.toFinset.card, ?_⟩
    change (if _ : ∀ hf' : (Set.ofPred (cantorDefinedPred f)).Finite,
        hf.toFinset.card < hf'.toFinset.card then
      (f (Nat.nth (cantorDefinedPred f) hf.toFinset.card).unpair.1).get?
        (Nat.nth (cantorDefinedPred f) hf.toFinset.card).unpair.2
    else none) = none
    split_ifs with h
    · exact (Nat.lt_irrefl _ (h hf)).elim
    · rfl

/-- Bundled Cantor completeness and termination theorem for `seqFairDiagonalMerge`: every
element of every sequence `f i` appears in `seqFairDiagonalMerge f`, no spurious elements appear,
and termination holds iff only finitely many `(i, j)` entries are defined across the family. -/
theorem seq_fairDiagonalMerge_cantorCompleteness {α : Type u} (f : ℕ → Stream'.Seq α) :
    (∀ a : α, a ∈ seqFairDiagonalMerge f ↔ ∃ i : ℕ, a ∈ f i) ∧
    ((seqFairDiagonalMerge f).Terminates ↔
      {p : ℕ × ℕ | ((f p.1).get? p.2).isSome}.Finite) :=
  ⟨fun _ => mem_seqFairDiagonalMerge_iff, terminates_seqFairDiagonalMerge_iff f⟩

/-- Merging an all-empty family of sequences yields `Stream'.Seq.nil`. -/
@[simp]
theorem seqFairDiagonalMerge_const_nil {α : Type u} :
    seqFairDiagonalMerge (fun _ : ℕ => (Stream'.Seq.nil : Stream'.Seq α)) = Stream'.Seq.nil := by
  apply Stream'.Seq.ext; intro n
  cases h : (seqFairDiagonalMerge (fun _ : ℕ => (Stream'.Seq.nil : Stream'.Seq α))).get? n with
  | none => rfl
  | some a =>
    obtain ⟨_, hi⟩ := mem_seqFairDiagonalMerge_iff.mp (Stream'.Seq.get?_mem h)
    exact (Stream'.Seq.notMem_nil a hi).elim

/-! ### Section 7: Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness: `[0, 1]` is compact and non-maximal in `seqPrefixOrder ℕ`, while
`Stream'.Seq.nats` is maximal and non-compact. -/
private theorem witness_compact_and_maximal_nat :
    let _ := seqPrefixOrder ℕ
    IsCompactElement (Stream'.Seq.ofList [0, 1]) ∧
    ¬ IsMax (Stream'.Seq.ofList [0, 1]) ∧
    ¬ IsCompactElement Stream'.Seq.nats ∧
    IsMax Stream'.Seq.nats := by
  dsimp only; let _ := seqPrefixOrder ℕ
  have hninf : ¬ Stream'.Seq.nats.Terminates := by
    rw [Stream'.Seq.not_terminates_iff]; intro _; simp [Stream'.Seq.nats_get?]
  refine ⟨isCompactElement_ofList [0, 1], ?_, ?_, ?_⟩
  · rw [isMax_seqPrefixOrder_iff_not_terminates]
    exact not_not.mpr (Stream'.Seq.terminates_ofList [0, 1])
  · rw [isCompactElement_seqPrefixOrder_iff_terminates]; exact hninf
  · rw [isMax_seqPrefixOrder_iff_not_terminates]; exact hninf

/-- Concrete sharpness witness: left-argument append with `[1]` is not monotone on
`(Stream'.Seq ℕ, seqPrefixOrder ℕ)`. -/
private theorem witness_not_monotone_seqAppend_left_nat :
    let _ := seqPrefixOrder ℕ
    ¬ Monotone (fun s : Stream'.Seq ℕ => Stream'.Seq.append s (Stream'.Seq.ofList [1])) := by
  apply not_monotone_seqAppend_left
  intro h; have h0 := congrArg (fun s : Stream'.Seq ℕ => s.get? 0) h; simp at h0

/-- Concrete infinite fair diagonalization witness: merging singletons `fun i => ofList [i]`
yields a non-terminating sequence containing every `n : ℕ`. -/
private theorem witness_seqFairDiagonalMerge_singletons :
    let f : ℕ → Stream'.Seq ℕ := fun i => Stream'.Seq.ofList [i]
    (∀ n : ℕ, n ∈ seqFairDiagonalMerge f) ∧ ¬ (seqFairDiagonalMerge f).Terminates := by
  let f : ℕ → Stream'.Seq ℕ := fun i => Stream'.Seq.ofList [i]
  constructor
  · intro n; rw [mem_seqFairDiagonalMerge_iff]
    exact ⟨n, Stream'.Seq.get?_mem (n := 0) (by simp)⟩
  · rw [terminates_seqFairDiagonalMerge_iff]; intro hfin
    have hsub : Set.range (fun i : ℕ => (i, 0)) ⊆ {p : ℕ × ℕ | ((f p.1).get? p.2).isSome} := by
      rintro _ ⟨i, rfl⟩; simp [f]
    have : Finite (Set.range fun i : ℕ => (i, 0)) := (hfin.subset hsub).to_subtype
    exact Set.infinite_univ (Set.finite_univ_iff.mpr (Finite.of_injective
      (fun i => (⟨(i, 0), ⟨i, rfl⟩⟩ : Set.range (fun i : ℕ => (i, 0))))
      (fun _ _ h => (Prod.mk.inj (congrArg Subtype.val h)).1)))

/-- Concrete finite fair diagonalization witness: merging a family supported on row `0` with
`[0, 1]` yields a terminating sequence containing `0` and `1` and excluding `2`. -/
private theorem witness_seqFairDiagonalMerge_finite :
    let f : ℕ → Stream'.Seq ℕ :=
      fun i => if i = 0 then Stream'.Seq.ofList [0, 1] else Stream'.Seq.nil
    (0 : ℕ) ∈ seqFairDiagonalMerge f ∧
    (1 : ℕ) ∈ seqFairDiagonalMerge f ∧
    (2 : ℕ) ∉ seqFairDiagonalMerge f ∧
    (seqFairDiagonalMerge f).Terminates := by
  let f : ℕ → Stream'.Seq ℕ :=
    fun i => if i = 0 then Stream'.Seq.ofList [0, 1] else Stream'.Seq.nil
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_seqFairDiagonalMerge_iff]; exact ⟨0, Stream'.Seq.get?_mem (n := 0) (by simp)⟩
  · rw [mem_seqFairDiagonalMerge_iff]; exact ⟨0, Stream'.Seq.get?_mem (n := 1) (by simp)⟩
  · rw [mem_seqFairDiagonalMerge_iff]; rintro ⟨i, hi⟩
    by_cases h0 : i = 0
    · subst h0; obtain ⟨j, hj⟩ := Stream'.Seq.mem_iff_exists_get?.mp hi
      simp only [↓reduceIte, Stream'.Seq.ofList_get?] at hj
      match j with | 0 => simp at hj | 1 => simp at hj | j + 2 => simp at hj
    · simp only [h0, ↓reduceIte] at hi; exact Stream'.Seq.notMem_nil 2 hi
  · rw [terminates_seqFairDiagonalMerge_iff]
    have hsub : {p : ℕ × ℕ | ((f p.1).get? p.2).isSome} ⊆ {(0, 0), (0, 1)} := by
      rintro ⟨i, j⟩ hij; simp only [Set.mem_ofPred_eq] at hij
      by_cases hi : i = 0
      · subst hi; simp only [f, ↓reduceIte, Stream'.Seq.ofList_get?] at hij
        match j with | 0 => simp | 1 => simp | j + 2 => simp at hij
      · simp [f, hi] at hij
    exact (Set.toFinite ({(0, 0), (0, 1)} : Set (ℕ × ℕ))).subset hsub

/-- Concrete guarded corecursive unfold witness: `corec (fun n => some (n, n + 1)) 0 = nats`. -/
private theorem witness_corec_nats :
    Stream'.Seq.corec (fun n : ℕ => some (n, n + 1)) 0 = Stream'.Seq.nats := by
  have hfix : Function.IsFixedPt (seqCorecStepF (fun n : ℕ => some (n, n + 1)))
      (fun k : ℕ => Stream'.Seq.nats.drop k) := by
    funext k; rw [seqCorecStepF_apply]; apply Stream'.Seq.ext; intro m
    cases m with
    | zero => simp [Stream'.Seq.drop_get?, Stream'.Seq.nats_get?]
    | succ m =>
      simp only [Stream'.Seq.get?_cons_succ, Stream'.Seq.drop_get?, Stream'.Seq.nats_get?]
      congr 1; omega
  have hEq := eq_corec_of_isFixedPt_seqCorecStepF (fun n : ℕ => some (n, n + 1)) hfix
  simpa [Stream'.Seq.drop_zero] using (congrFun hEq 0).symm

end PaperLib.Data.Seq

end
