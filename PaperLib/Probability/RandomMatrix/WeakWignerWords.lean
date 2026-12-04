module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Sym.Sym2

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# Weak Wigner Words, Equivalence Classes, and Canonical Word Counting

Combinatorial theory of closed weak Wigner words `w : Fin (N + 1) → α` (possibly with self-loops)
and the Anderson–Zeitouni canonical word counting upper bound.

## Main declarations

* `ProbabilityTheory.wordEdge`, `ProbabilityTheory.wordEdgeMult`,
  `ProbabilityTheory.wordSupport`, `ProbabilityTheory.wignerWordWeight`,
  `ProbabilityTheory.IsClosedWord`, `ProbabilityTheory.IsWeakWignerWord`: undirected edges,
  multiplicities, support, distinct-letter weight (`wignerWordWeight` avoids collision with
  `ProbabilityTheory.wordWeight`), and weak Wigner words (every edge traversed at least twice,
  allowing self-loops).
* `ProbabilityTheory.WeakWignerRel`, `ProbabilityTheory.weakWignerSetoid`,
  `ProbabilityTheory.firstAppear`, `ProbabilityTheory.IsCanonicalWeakWignerWord`,
  `ProbabilityTheory.canonicalWeakWignerWord`, `ProbabilityTheory.IsBipartiteRel`,
  `ProbabilityTheory.isBipartiteRel_iff_weakWignerRel`: word equivalence, unique canonical
  representatives, and bipartite word equivalence on `L ⊕ R`.
* `ProbabilityTheory.card_canonicalWeakWignerWord_le`,
  `ProbabilityTheory.card_canonicalWeakWignerWord_four_mul_le`,
  `ProbabilityTheory.card_weakWigner_classes_le`: Anderson–Zeitouni bound
  `2 ^ N * N ^ (3 * (N - 2 * W + 2))`, `N = 4 * p` specialization, and self-loop witnesses.
-/

public section

open scoped Sym2

namespace ProbabilityTheory

/-! ### 1. Closed Words, Edges, Multiplicity, Support, and Weight -/

section WordBasics

/-- The undirected step edge traversed at step `m : Fin N` of a word `w : Fin (N + 1) → α`. -/
@[expose] def wordEdge {N : ℕ} {α : Type*} (w : Fin (N + 1) → α) (m : Fin N) : Sym2 α :=
  s(w m.castSucc, w m.succ)

@[simp, grind =]
theorem wordEdge_def {N : ℕ} {α : Type*} (w : Fin (N + 1) → α) (m : Fin N) :
    wordEdge w m = s(w m.castSucc, w m.succ) := rfl

/-- The multiplicity of an undirected edge `e : Sym2 α` in a word `w : Fin (N + 1) → α`. -/
@[expose] def wordEdgeMult {N : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin (N + 1) → α) (e : Sym2 α) : ℕ :=
  (Finset.univ.filter fun m : Fin N ↦ wordEdge w m = e).card

theorem wordEdgeMult_def {N : ℕ} {α : Type*} [DecidableEq α] (w : Fin (N + 1) → α) (e : Sym2 α) :
    wordEdgeMult w e = (Finset.univ.filter fun m : Fin N ↦ wordEdge w m = e).card := rfl

/-- Every edge traversed by `w` has multiplicity at least `1`. -/
theorem one_le_wordEdgeMult {N : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin (N + 1) → α) (m : Fin N) : 1 ≤ wordEdgeMult w (wordEdge w m) :=
  (wordEdgeMult_def w _ ▸ Finset.one_le_card).mpr
    ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, rfl⟩⟩

/-- The edge multiplicities summed over all traversed undirected edges equal `N`. -/
theorem sum_wordEdgeMult_eq {N : ℕ} {α : Type*} [DecidableEq α] (w : Fin (N + 1) → α) :
    ∑ e ∈ Finset.univ.image (wordEdge w), wordEdgeMult w e = N := by
  have hfib := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Fin N)) (Finset.univ.image (wordEdge w)) (wordEdge w)
  have hfilt : (Finset.univ.filter fun m : Fin N ↦
      wordEdge w m ∈ Finset.univ.image (wordEdge w)) = Finset.univ :=
    Finset.ext fun m ↦ ⟨fun _ ↦ Finset.mem_univ m, fun _ ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ m, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩⟩
  rw [hfilt, Finset.card_univ, Fintype.card_fin] at hfib
  simpa only [wordEdgeMult_def] using hfib

/-- The finite set of distinct letters visited by a word `w : Fin (N + 1) → α`. -/
@[expose] def wordSupport {N : ℕ} {α : Type*} [DecidableEq α] (w : Fin (N + 1) → α) : Finset α :=
  Finset.univ.image w

theorem wordSupport_def {N : ℕ} {α : Type*} [DecidableEq α] (w : Fin (N + 1) → α) :
    wordSupport w = Finset.univ.image w := rfl

@[simp, grind =]
theorem mem_wordSupport_iff {N : ℕ} {α : Type*} [DecidableEq α] (w : Fin (N + 1) → α) (x : α) :
    x ∈ wordSupport w ↔ ∃ i : Fin (N + 1), w i = x := by simp [wordSupport_def]

/-- The letter support of any word of length `N + 1` is nonempty. -/
theorem wordSupport_nonempty {N : ℕ} {α : Type*} [DecidableEq α] (w : Fin (N + 1) → α) :
    (wordSupport w).Nonempty := ⟨w 0, (mem_wordSupport_iff w (w 0)).mpr ⟨0, rfl⟩⟩

/-- The weight of a word `w : Fin (N + 1) → α`, namely its number of distinct letters. -/
@[expose] def wignerWordWeight {N : ℕ} {α : Type*} [DecidableEq α] (w : Fin (N + 1) → α) : ℕ :=
  (wordSupport w).card

theorem wignerWordWeight_def {N : ℕ} {α : Type*} [DecidableEq α] (w : Fin (N + 1) → α) :
    wignerWordWeight w = (wordSupport w).card := rfl

/-- Every word of length `N + 1` has positive weight. -/
theorem wignerWordWeight_pos {N : ℕ} {α : Type*} [DecidableEq α] (w : Fin (N + 1) → α) :
    0 < wignerWordWeight w := Finset.card_pos.mpr (wordSupport_nonempty w)

/-- The weight of a word of length `N + 1` is at most `N + 1`. -/
theorem wignerWordWeight_le {N : ℕ} {α : Type*} [DecidableEq α] (w : Fin (N + 1) → α) :
    wignerWordWeight w ≤ N + 1 :=
  (Finset.card_image_le (s := Finset.univ) (f := w)).trans (by simp)

/-- Surjective words onto `Fin W` have weight `W`. -/
theorem wignerWordWeight_eq_of_surjective {N W : ℕ} {w : Fin (N + 1) → Fin W}
    (hw : Function.Surjective w) : wignerWordWeight w = W := by
  have hsup : wordSupport w = Finset.univ := by ext y; simp [mem_wordSupport_iff, hw y]
  rw [wignerWordWeight_def, hsup, Finset.card_univ, Fintype.card_fin]

/-- A word `w : Fin (N + 1) → α` is closed if its first and last letters coincide. -/
@[expose] def IsClosedWord {N : ℕ} {α : Type*} (w : Fin (N + 1) → α) : Prop :=
  w 0 = w (Fin.last N)

@[simp, grind =]
theorem isClosedWord_iff {N : ℕ} {α : Type*} (w : Fin (N + 1) → α) :
    IsClosedWord w ↔ w 0 = w (Fin.last N) := Iff.rfl

/-- A word `w : Fin (N + 1) → α` is a weak Wigner word if it is closed and traverses every
undirected edge at least twice (self-loops are allowed). -/
@[expose] def IsWeakWignerWord {N : ℕ} {α : Type*} [DecidableEq α] (w : Fin (N + 1) → α) : Prop :=
  IsClosedWord w ∧ ∀ m : Fin N, 2 ≤ wordEdgeMult w (wordEdge w m)

theorem isWeakWignerWord_def {N : ℕ} {α : Type*} [DecidableEq α] (w : Fin (N + 1) → α) :
    IsWeakWignerWord w ↔ IsClosedWord w ∧ ∀ m : Fin N, 2 ≤ wordEdgeMult w (wordEdge w m) := Iff.rfl

@[simp, grind =]
theorem isWeakWignerWord_iff {N : ℕ} {α : Type*} [DecidableEq α] (w : Fin (N + 1) → α) :
    IsWeakWignerWord w ↔
      w 0 = w (Fin.last N) ∧ ∀ m : Fin N, 2 ≤ wordEdgeMult w (wordEdge w m) := Iff.rfl

/-- Decidability of `IsWeakWignerWord`. -/
instance instDecidableIsWeakWignerWord {N : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin (N + 1) → α) : Decidable (IsWeakWignerWord w) :=
  decidable_of_iff (w 0 = w (Fin.last N) ∧ ∀ m : Fin N, 2 ≤ wordEdgeMult w (wordEdge w m))
    (isWeakWignerWord_iff w).symm

/-- A weak Wigner word is closed. -/
theorem IsWeakWignerWord.isClosedWord {N : ℕ} {α : Type*} [DecidableEq α]
    {w : Fin (N + 1) → α} (hw : IsWeakWignerWord w) : IsClosedWord w := hw.1

/-- Every edge traversed by a weak Wigner word has multiplicity at least `2`. -/
theorem IsWeakWignerWord.two_le_wordEdgeMult {N : ℕ} {α : Type*} [DecidableEq α]
    {w : Fin (N + 1) → α} (hw : IsWeakWignerWord w) (m : Fin N) :
    2 ≤ wordEdgeMult w (wordEdge w m) := hw.2 m

end WordBasics

/-! ### 2. Word Equivalence, Canonical Representatives, and Bipartite Equivalence -/

section WordEquivalence

/-- Two words `w : Fin (N + 1) → α` and `w' : Fin (N + 1) → β` are equivalent if there is a
bijection between their ranges intertwining `w` and `w'`. -/
@[expose] def WeakWignerRel {N : ℕ} {α β : Type*}
    (w : Fin (N + 1) → α) (w' : Fin (N + 1) → β) : Prop :=
  ∃ e : Set.range w ≃ Set.range w', ∀ i : Fin (N + 1), (e ⟨w i, i, rfl⟩).1 = w' i

theorem weakWignerRel_def {N : ℕ} {α β : Type*} (w : Fin (N + 1) → α) (w' : Fin (N + 1) → β) :
    WeakWignerRel w w' ↔
      ∃ e : Set.range w ≃ Set.range w', ∀ i : Fin (N + 1), (e ⟨w i, i, rfl⟩).1 = w' i := Iff.rfl

/-- Two words are equivalent iff they induce the same equality relation on positions. -/
theorem weakWignerRel_iff_eq_iff {N : ℕ} {α β : Type*}
    (w : Fin (N + 1) → α) (w' : Fin (N + 1) → β) :
    WeakWignerRel w w' ↔ ∀ i j : Fin (N + 1), w i = w j ↔ w' i = w' j := by
  constructor
  · rintro ⟨e, he⟩ i j; refine ⟨fun hij ↦ ?_, fun hij' ↦ ?_⟩
    · exact (he i).symm.trans ((congrArg (fun x ↦ (e x).1) (Subtype.ext hij)).trans (he j))
    · exact congrArg Subtype.val (e.injective (Subtype.ext ((he i).trans (hij'.trans (he j).symm))))
  · intro h; classical
    let toF : Set.range w → Set.range w' := fun x ↦ ⟨w' x.2.choose, x.2.choose, rfl⟩
    let invF : Set.range w' → Set.range w := fun y ↦ ⟨w y.2.choose, y.2.choose, rfl⟩
    refine ⟨⟨toF, invF,
      fun x ↦ Subtype.ext (((h _ _).mpr (toF x).2.choose_spec).trans x.2.choose_spec),
      fun y ↦ Subtype.ext (((h _ _).mp (invF y).2.choose_spec).trans y.2.choose_spec)⟩,
      fun i ↦ (h _ _).mp (⟨w i, i, rfl⟩ : Set.range w).2.choose_spec⟩

/-- `WeakWignerRel` is reflexive. -/
theorem weakWignerRel_refl {N : ℕ} {α : Type*} (w : Fin (N + 1) → α) :
    WeakWignerRel w w := ⟨Equiv.refl _, fun _ ↦ rfl⟩

/-- `WeakWignerRel` is symmetric across arbitrary alphabets. -/
theorem weakWignerRel_symm {N : ℕ} {α β : Type*} {w : Fin (N + 1) → α} {w' : Fin (N + 1) → β}
    (h : WeakWignerRel w w') : WeakWignerRel w' w :=
  (weakWignerRel_iff_eq_iff _ _).mpr fun i j ↦ ((weakWignerRel_iff_eq_iff _ _).mp h i j).symm

/-- `WeakWignerRel` is transitive across arbitrary alphabets. -/
theorem weakWignerRel_trans {N : ℕ} {α β γ : Type*} {w : Fin (N + 1) → α}
    {w' : Fin (N + 1) → β} {w'' : Fin (N + 1) → γ}
    (h₁ : WeakWignerRel w w') (h₂ : WeakWignerRel w' w'') : WeakWignerRel w w'' :=
  (weakWignerRel_iff_eq_iff _ _).mpr fun i j ↦
    ((weakWignerRel_iff_eq_iff _ _).mp h₁ i j).trans ((weakWignerRel_iff_eq_iff _ _).mp h₂ i j)

/-- `WeakWignerRel` is an equivalence relation on `Fin (N + 1) → α`. -/
theorem weakWignerRel_equivalence (N : ℕ) (α : Type*) :
    Equivalence (WeakWignerRel (N := N) (α := α) (β := α)) :=
  ⟨weakWignerRel_refl, weakWignerRel_symm, weakWignerRel_trans⟩

/-- Setoid of words of length `N + 1` over `α` modulo letter relabelings. -/
@[expose] def weakWignerSetoid (N : ℕ) (α : Type*) : Setoid (Fin (N + 1) → α) :=
  ⟨WeakWignerRel, weakWignerRel_equivalence N α⟩

/-- Closedness is invariant under `WeakWignerRel`. -/
theorem isClosedWord_iff_of_weakWignerRel {N : ℕ} {α β : Type*} {w : Fin (N + 1) → α}
    {w' : Fin (N + 1) → β} (h : WeakWignerRel w w') : IsClosedWord w ↔ IsClosedWord w' :=
  (weakWignerRel_iff_eq_iff w w').mp h 0 (Fin.last N)

/-- Edge coincidences are preserved under `WeakWignerRel`. -/
theorem wordEdge_eq_iff_of_weakWignerRel {N : ℕ} {α β : Type*} {w : Fin (N + 1) → α}
    {w' : Fin (N + 1) → β} (h : WeakWignerRel w w') (m₁ m₂ : Fin N) :
    wordEdge w m₁ = wordEdge w m₂ ↔ wordEdge w' m₁ = wordEdge w' m₂ := by
  have heq := (weakWignerRel_iff_eq_iff w w').mp h; simp only [wordEdge_def, Sym2.eq_iff, heq]

/-- Edge multiplicities of traversed steps are invariant under `WeakWignerRel`. -/
theorem wordEdgeMult_wordEdge_eq_of_weakWignerRel {N : ℕ} {α β : Type*} [DecidableEq α]
    [DecidableEq β] {w : Fin (N + 1) → α} {w' : Fin (N + 1) → β} (h : WeakWignerRel w w')
    (m : Fin N) : wordEdgeMult w (wordEdge w m) = wordEdgeMult w' (wordEdge w' m) := by
  simp only [wordEdgeMult_def]; congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, wordEdge_eq_iff_of_weakWignerRel h]

/-- Being a weak Wigner word is invariant under `WeakWignerRel`. -/
theorem isWeakWignerWord_iff_of_weakWignerRel {N : ℕ} {α β : Type*} [DecidableEq α]
    [DecidableEq β] {w : Fin (N + 1) → α} {w' : Fin (N + 1) → β} (h : WeakWignerRel w w') :
    IsWeakWignerWord w ↔ IsWeakWignerWord w' := by
  simp only [isWeakWignerWord_def, isClosedWord_iff_of_weakWignerRel h,
    wordEdgeMult_wordEdge_eq_of_weakWignerRel h]

/-- Word weight is invariant under `WeakWignerRel`. -/
theorem wignerWordWeight_eq_of_weakWignerRel {N : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : Fin (N + 1) → α} {w' : Fin (N + 1) → β} (h : WeakWignerRel w w') :
    wignerWordWeight w = wignerWordWeight w' := by
  obtain ⟨e, he⟩ := h
  refine Finset.card_bij (fun x hx ↦ (e ⟨x, by simpa [wordSupport_def] using hx⟩).1)
    (fun x hx ↦ let ⟨i, hi⟩ := (e ⟨x, by simpa [wordSupport_def] using hx⟩).2
      (mem_wordSupport_iff w' _).mpr ⟨i, hi⟩)
    (fun _ _ _ _ hEq ↦ congrArg Subtype.val (e.injective (Subtype.ext hEq)))
    fun y hy ↦ let ⟨i, hi⟩ := (mem_wordSupport_iff w' y).mp hy
      ⟨w i, (mem_wordSupport_iff w (w i)).mpr ⟨i, rfl⟩, hi ▸ he i⟩

/-- The first index `i : Fin (N + 1)` with `w i = x`, or `N + 1` if `x ∉ wordSupport w`. -/
@[expose] def firstAppear {N : ℕ} {α : Type*} [DecidableEq α] (w : Fin (N + 1) → α) (x : α) : ℕ :=
  if h : (Finset.univ.filter fun i : Fin (N + 1) ↦ w i = x).Nonempty then
    ((Finset.univ.filter fun i : Fin (N + 1) ↦ w i = x).min' h).val
  else N + 1

theorem firstAppear_def {N : ℕ} {α : Type*} [DecidableEq α] (w : Fin (N + 1) → α) (x : α) :
    firstAppear w x = if h : (Finset.univ.filter fun i : Fin (N + 1) ↦ w i = x).Nonempty then
      ((Finset.univ.filter fun i : Fin (N + 1) ↦ w i = x).min' h).val else N + 1 := rfl

/-- If `x ∈ wordSupport w`, then `firstAppear w x < N + 1`. -/
theorem firstAppear_lt_of_mem {N : ℕ} {α : Type*} [DecidableEq α] {w : Fin (N + 1) → α} {x : α}
    (hx : x ∈ wordSupport w) : firstAppear w x < N + 1 := by
  rcases (mem_wordSupport_iff w x).mp hx with ⟨i, hi⟩
  have hne : (Finset.univ.filter fun j : Fin (N + 1) ↦ w j = x).Nonempty := ⟨i, by simp [hi]⟩
  rw [firstAppear_def, dite_eq_left hne]; exact ((Finset.univ.filter _).min' hne).isLt

/-- If `x ∉ wordSupport w`, then `firstAppear w x = N + 1`. -/
theorem firstAppear_eq_of_not_mem {N : ℕ} {α : Type*} [DecidableEq α] {w : Fin (N + 1) → α} {x : α}
    (hx : x ∉ wordSupport w) : firstAppear w x = N + 1 := by
  have hempty : ¬ (Finset.univ.filter fun j : Fin (N + 1) ↦ w j = x).Nonempty := fun ⟨i, hi⟩ ↦
    hx ((mem_wordSupport_iff w x).mpr ⟨i, (Finset.mem_filter.mp hi).2⟩)
  rw [firstAppear_def, dite_eq_right hempty]

/-- If `w i = x`, then `firstAppear w x ≤ i.val`. -/
theorem firstAppear_le_of_eq {N : ℕ} {α : Type*} [DecidableEq α] {w : Fin (N + 1) → α}
    {i : Fin (N + 1)} {x : α} (hi : w i = x) : firstAppear w x ≤ i.val := by
  have hne : (Finset.univ.filter fun j : Fin (N + 1) ↦ w j = x).Nonempty := ⟨i, by simp [hi]⟩
  rw [firstAppear_def, dite_eq_left hne]
  exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- Evaluating `w` at `firstAppear w x` recovers `x` whenever `x ∈ wordSupport w`. -/
theorem apply_firstAppear {N : ℕ} {α : Type*} [DecidableEq α] {w : Fin (N + 1) → α} {x : α}
    (hx : x ∈ wordSupport w) : w ⟨firstAppear w x, firstAppear_lt_of_mem hx⟩ = x := by
  rcases (mem_wordSupport_iff w x).mp hx with ⟨i, hi⟩
  have hne : (Finset.univ.filter fun j : Fin (N + 1) ↦ w j = x).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  rw [show (⟨firstAppear w x, firstAppear_lt_of_mem hx⟩ : Fin (N + 1)) =
    (Finset.univ.filter fun j : Fin (N + 1) ↦ w j = x).min' hne from
      Fin.ext (by simp [firstAppear_def, dite_eq_left hne])]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

/-- `firstAppear w` is injective on `wordSupport w`. -/
theorem firstAppear_injOn {N : ℕ} {α : Type*} [DecidableEq α] (w : Fin (N + 1) → α) :
    Set.InjOn (firstAppear w) ↑(wordSupport w) := fun x hx y hy hxy ↦ by
  rw [← apply_firstAppear hx, show (⟨firstAppear w x, firstAppear_lt_of_mem hx⟩ : Fin (N + 1)) =
    ⟨firstAppear w y, firstAppear_lt_of_mem hy⟩ from Fin.ext hxy, apply_firstAppear hy]

/-- A canonical weak Wigner word discovers letters of `Fin W` in strictly increasing order. -/
@[expose] def IsCanonicalWeakWignerWord {N W : ℕ} (w : Fin (N + 1) → Fin W) : Prop :=
  IsWeakWignerWord w ∧ Function.Surjective w ∧ StrictMono (firstAppear w)

theorem isCanonicalWeakWignerWord_def {N W : ℕ} (w : Fin (N + 1) → Fin W) :
    IsCanonicalWeakWignerWord w ↔
      IsWeakWignerWord w ∧ Function.Surjective w ∧ StrictMono (firstAppear w) := Iff.rfl

@[simp, grind =]
theorem isCanonicalWeakWignerWord_iff {N W : ℕ} (w : Fin (N + 1) → Fin W) :
    IsCanonicalWeakWignerWord w ↔
      (w 0 = w (Fin.last N) ∧ ∀ m : Fin N, 2 ≤ wordEdgeMult w (wordEdge w m)) ∧
        Function.Surjective w ∧ StrictMono (firstAppear w) := Iff.rfl

/-- Decidability of `IsCanonicalWeakWignerWord`. -/
instance instDecidableIsCanonicalWeakWignerWord {N W : ℕ} (w : Fin (N + 1) → Fin W) :
    Decidable (IsCanonicalWeakWignerWord w) :=
  decidable_of_iff ((w 0 = w (Fin.last N) ∧ ∀ m : Fin N, 2 ≤ wordEdgeMult w (wordEdge w m)) ∧
      (∀ y : Fin W, ∃ i : Fin (N + 1), w i = y) ∧
      ∀ a b : Fin W, a < b → firstAppear w a < firstAppear w b)
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun _ _ hab ↦ h3 _ _ hab⟩,
     fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun _ _ hab ↦ h3 hab⟩⟩

theorem IsCanonicalWeakWignerWord.isWeakWignerWord {N W : ℕ} {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) : IsWeakWignerWord w := hw.1

theorem IsCanonicalWeakWignerWord.surjective {N W : ℕ} {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) : Function.Surjective w := hw.2.1

theorem IsCanonicalWeakWignerWord.strictMono_firstAppear {N W : ℕ} {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) : StrictMono (firstAppear w) := hw.2.2

/-- In a canonical weak Wigner word on `Fin W` with `1 ≤ W`, letter `0` appears at index `0`. -/
theorem firstAppear_zero_of_isCanonical {N W : ℕ} (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) : firstAppear w ⟨0, hW⟩ = 0 := by
  have hle0 : firstAppear w (w 0) ≤ 0 := firstAppear_le_of_eq (i := 0) rfl
  by_contra hne
  have hpos : (⟨0, hW⟩ : Fin W) < w 0 := Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun hx0 ↦
    hne (Nat.eq_zero_of_le_zero (by rwa [show w 0 = ⟨0, hW⟩ from Fin.ext hx0] at hle0)))
  have hlt := hw.strictMono_firstAppear hpos; omega

/-- A canonical weak Wigner word on `Fin W` (`0 < W`) starts at letter `0`. -/
theorem apply_zero_of_isCanonical {N W : ℕ} (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) : w 0 = ⟨0, hW⟩ := by
  have hx := (mem_wordSupport_iff w ⟨0, hW⟩).mpr (hw.surjective ⟨0, hW⟩)
  simpa [firstAppear_zero_of_isCanonical hW hw] using apply_firstAppear hx

/-- A canonical weak Wigner word on `Fin W` (`0 < W`) ends at letter `0`. -/
theorem apply_last_of_isCanonical {N W : ℕ} (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) : w (Fin.last N) = ⟨0, hW⟩ :=
  hw.isWeakWignerWord.isClosedWord.symm.trans (apply_zero_of_isCanonical hW hw)

/-- Letters strictly preceding `firstAppear w (w i)` are fewer than `wignerWordWeight w`. -/
theorem card_filter_firstAppear_lt_weight {N : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin (N + 1) → α) (i : Fin (N + 1)) :
    ((wordSupport w).filter fun y ↦ firstAppear w y < firstAppear w (w i)).card <
      wignerWordWeight w := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  intro heq
  have hmem : w i ∈ (wordSupport w).filter fun y ↦ firstAppear w y < firstAppear w (w i) := by
    rw [heq]; exact (mem_wordSupport_iff w (w i)).mpr ⟨i, rfl⟩
  exact (Nat.lt_irrefl _) (Finset.mem_filter.mp hmem).2

/-- Relabels each `w i` to the number of letters appearing strictly before `w i`. -/
@[expose] def canonicalWeakWignerWord {N : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin (N + 1) → α) : Fin (N + 1) → Fin (wignerWordWeight w) :=
  fun i ↦ ⟨((wordSupport w).filter fun y ↦ firstAppear w y < firstAppear w (w i)).card,
    card_filter_firstAppear_lt_weight w i⟩

theorem canonicalWeakWignerWord_apply_val {N : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin (N + 1) → α) (i : Fin (N + 1)) :
    (canonicalWeakWignerWord w i).val =
      ((wordSupport w).filter fun y ↦ firstAppear w y < firstAppear w (w i)).card := rfl

/-- `canonicalWeakWignerWord w` strictly preserves first-appearance order. -/
theorem canonicalWeakWignerWord_lt_iff {N : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin (N + 1) → α) (i j : Fin (N + 1)) :
    canonicalWeakWignerWord w i < canonicalWeakWignerWord w j ↔
      firstAppear w (w i) < firstAppear w (w j) := by
  constructor
  · intro hlt; by_contra hge
    refine Nat.not_lt_of_le (Finset.card_le_card fun y hy ↦ ?_) (Fin.mk_lt_mk.mp hlt)
    rcases Finset.mem_filter.mp hy with ⟨hyS, hyF⟩
    exact Finset.mem_filter.mpr ⟨hyS, lt_of_lt_of_le hyF (Nat.le_of_not_lt hge)⟩
  · intro hlt; refine Fin.mk_lt_mk.mpr (Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩))
    · rcases Finset.mem_filter.mp hy with ⟨hyS, hyF⟩
      exact Finset.mem_filter.mpr ⟨hyS, hyF.trans hlt⟩
    · have hmem : w i ∈ (wordSupport w).filter fun y ↦ firstAppear w y < firstAppear w (w i) := by
        rw [heq]; exact Finset.mem_filter.mpr ⟨(mem_wordSupport_iff w (w i)).mpr ⟨i, rfl⟩, hlt⟩
      exact (Nat.lt_irrefl _) (Finset.mem_filter.mp hmem).2

/-- `canonicalWeakWignerWord w` takes equal values at `i` and `j` iff `w` does. -/
theorem canonicalWeakWignerWord_eq_iff {N : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin (N + 1) → α) (i j : Fin (N + 1)) :
    canonicalWeakWignerWord w i = canonicalWeakWignerWord w j ↔ w i = w j := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ by ext; simp only [canonicalWeakWignerWord_apply_val, heq]⟩
  have h1 : ¬ firstAppear w (w i) < firstAppear w (w j) :=
    fun h ↦ lt_irrefl _ (heq ▸ (canonicalWeakWignerWord_lt_iff w i j).mpr h)
  have h2 : ¬ firstAppear w (w j) < firstAppear w (w i) :=
    fun h ↦ lt_irrefl _ (heq ▸ (canonicalWeakWignerWord_lt_iff w j i).mpr h)
  exact firstAppear_injOn w ((mem_wordSupport_iff w (w i)).mpr ⟨i, rfl⟩)
    ((mem_wordSupport_iff w (w j)).mpr ⟨j, rfl⟩) (by omega)

/-- Every word is equivalent to its canonical representative `canonicalWeakWignerWord w`. -/
theorem weakWignerRel_canonicalWeakWignerWord {N : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin (N + 1) → α) : WeakWignerRel w (canonicalWeakWignerWord w) :=
  (weakWignerRel_iff_eq_iff _ _).mpr fun i j ↦ (canonicalWeakWignerWord_eq_iff w i j).symm

/-- `canonicalWeakWignerWord w` is surjective onto `Fin (wignerWordWeight w)`. -/
theorem surjective_canonicalWeakWignerWord {N : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin (N + 1) → α) : Function.Surjective (canonicalWeakWignerWord w) := by
  intro a; let I : Finset ℕ := (wordSupport w).image (firstAppear w)
  have hIcard : I.card = wignerWordWeight w := Finset.card_image_of_injOn (firstAppear_injOn w)
  let e := I.orderEmbOfFin hIcard
  rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem I hIcard a) with ⟨x, hxS, hxn⟩
  rcases (mem_wordSupport_iff w x).mp hxS with ⟨i, rfl⟩
  refine ⟨i, Fin.ext ?_⟩; rw [canonicalWeakWignerWord_apply_val, hxn]
  have himg : ((wordSupport w).filter fun y ↦ firstAppear w y < e a).image (firstAppear w) =
      I.filter (· < e a) := by
    ext k; simp only [Finset.mem_image, Finset.mem_filter, I]
    exact ⟨fun ⟨y, ⟨h1, h2⟩, h3⟩ ↦ ⟨⟨y, h1, h3⟩, h3 ▸ h2⟩,
      fun ⟨⟨y, h1, h3⟩, h2⟩ ↦ ⟨y, ⟨h1, h3.symm ▸ h2⟩, h3⟩⟩
  rw [← Finset.card_image_of_injOn ((firstAppear_injOn w).mono
    (Finset.coe_subset.mpr (Finset.filter_subset _ _))), himg,
    ← Fintype.card_fin a.val, ← Finset.card_univ]
  symm; refine Finset.card_bij (fun j _ ↦ e ⟨j.val, lt_trans j.isLt a.isLt⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem I hIcard _,
      e.strictMono (Fin.mk_lt_mk.mpr j.isLt)⟩)
    (fun _ _ _ _ hj ↦ Fin.ext (Fin.mk.inj (e.injective hj))) fun k hk ↦ ?_
  rcases Finset.mem_filter.mp hk with ⟨hkI, hkn⟩
  rcases (by rw [Finset.range_orderEmbOfFin]; exact hkI : k ∈ Set.range e) with ⟨q, rfl⟩
  exact ⟨⟨q.val, e.strictMono.lt_iff_lt.mp hkn⟩, Finset.mem_univ _, rfl⟩

/-- The canonical relabeling of any weak Wigner word is a canonical weak Wigner word. -/
theorem isCanonicalWeakWignerWord_canonicalWeakWignerWord {N : ℕ} {α : Type*} [DecidableEq α]
    {w : Fin (N + 1) → α} (hw : IsWeakWignerWord w) :
    IsCanonicalWeakWignerWord (canonicalWeakWignerWord w) := by
  refine ⟨(isWeakWignerWord_iff_of_weakWignerRel (weakWignerRel_canonicalWeakWignerWord w)).mp hw,
    surjective_canonicalWeakWignerWord w, fun a b hab ↦ ?_⟩
  obtain ⟨i, hi⟩ := surjective_canonicalWeakWignerWord w a
  obtain ⟨j, hj⟩ := surjective_canonicalWeakWignerWord w b
  have hfa : ∀ k : Fin (N + 1), firstAppear (canonicalWeakWignerWord w)
      (canonicalWeakWignerWord w k) = firstAppear w (w k) := fun k ↦ by
    simp only [firstAppear_def, show (Finset.univ.filter fun r ↦ canonicalWeakWignerWord w r =
      canonicalWeakWignerWord w k) = Finset.univ.filter fun r ↦ w r = w k from
        Finset.ext fun r ↦ by simp [canonicalWeakWignerWord_eq_iff]]
  rw [← hi, ← hj, hfa i, hfa j, ← canonicalWeakWignerWord_lt_iff, hi, hj]; exact hab

/-- Equivalent words produce the exact same canonical coordinates. -/
theorem canonicalWeakWignerWord_eq_of_weakWignerRel {N : ℕ} {α β : Type*} [DecidableEq α]
    [DecidableEq β] {w : Fin (N + 1) → α} {w' : Fin (N + 1) → β} (h : WeakWignerRel w w')
    (i : Fin (N + 1)) : (canonicalWeakWignerWord w i).val = (canonicalWeakWignerWord w' i).val := by
  have hfa : ∀ k : Fin (N + 1), firstAppear w (w k) = firstAppear w' (w' k) := fun k ↦ by
    simp only [firstAppear_def, show (Finset.univ.filter fun r ↦ w r = w k) =
      Finset.univ.filter fun r ↦ w' r = w' k from
        Finset.ext fun r ↦ by simp [(weakWignerRel_iff_eq_iff w w').mp h r k]]
  obtain ⟨e, he⟩ := h; simp only [canonicalWeakWignerWord_apply_val]
  refine Finset.card_bij
    (fun x hx ↦ (e ⟨x, by simpa [wordSupport_def] using (Finset.mem_filter.mp hx).1⟩).1)
    (fun x hx ↦ ?_) (fun _ _ _ _ h12 ↦ congrArg Subtype.val (e.injective (Subtype.ext h12)))
    fun y hy ↦ ?_
  · rcases Finset.mem_filter.mp hx with ⟨hxS, hxlt⟩
    rcases (mem_wordSupport_iff w x).mp hxS with ⟨k, rfl⟩
    exact Finset.mem_filter.mpr ⟨(mem_wordSupport_iff w' _).mpr ⟨k, (he k).symm⟩,
      by rw [he k, ← hfa k, ← hfa i]; exact hxlt⟩
  · rcases Finset.mem_filter.mp hy with ⟨hyS, hylt⟩
    rcases (mem_wordSupport_iff w' y).mp hyS with ⟨k, rfl⟩
    exact ⟨w k, Finset.mem_filter.mpr ⟨(mem_wordSupport_iff w (w k)).mpr ⟨k, rfl⟩,
      by rwa [hfa k, hfa i]⟩, he k⟩

/-- A canonical weak Wigner word agrees coordinatewise with `canonicalWeakWignerWord`. -/
theorem canonicalWeakWignerWord_val_of_isCanonical {N W : ℕ} {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) (i : Fin (N + 1)) :
    (canonicalWeakWignerWord w i).val = (w i).val := by
  have hfilt : ((wordSupport w).filter fun y ↦ firstAppear w y < firstAppear w (w i)) =
      Finset.univ.filter fun y : Fin W ↦ y < w i := Finset.ext fun y ↦ by
    simp only [Finset.mem_filter, mem_wordSupport_iff, hw.surjective y, true_and,
      Finset.mem_univ, hw.strictMono_firstAppear.lt_iff_lt]
  rw [canonicalWeakWignerWord_apply_val, hfilt, ← Fintype.card_fin (w i).val, ← Finset.card_univ]
  exact Finset.card_bij (fun y hy ↦ ⟨y.val, (Finset.mem_filter.mp hy).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) fun j _ ↦
      ⟨⟨j.val, lt_trans j.isLt (w i).isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩

/-- Two equivalent canonical weak Wigner words in `Fin (N + 1) → Fin W` are equal. -/
theorem eq_of_weakWignerRel_of_isCanonical {N W : ℕ} {w w' : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) (hw' : IsCanonicalWeakWignerWord w')
    (hrel : WeakWignerRel w w') : w = w' := funext fun i ↦ Fin.ext <| by
  rw [← canonicalWeakWignerWord_val_of_isCanonical hw i,
    ← canonicalWeakWignerWord_val_of_isCanonical hw' i]
  exact canonicalWeakWignerWord_eq_of_weakWignerRel hrel i

/-- Every weak Wigner word has a unique canonical representative on `Fin (wignerWordWeight w)`. -/
theorem exists_unique_canonical_of_weakWignerRel {N : ℕ} {α : Type*} [DecidableEq α]
    {w : Fin (N + 1) → α} (hw : IsWeakWignerWord w) :
    ∃! w₀ : Fin (N + 1) → Fin (wignerWordWeight w),
      IsCanonicalWeakWignerWord w₀ ∧ WeakWignerRel w w₀ :=
  ⟨canonicalWeakWignerWord w, ⟨isCanonicalWeakWignerWord_canonicalWeakWignerWord hw,
      weakWignerRel_canonicalWeakWignerWord w⟩, fun _ ⟨hw₀, hrel⟩ ↦
    eq_of_weakWignerRel_of_isCanonical hw₀ (isCanonicalWeakWignerWord_canonicalWeakWignerWord hw)
      (weakWignerRel_trans (weakWignerRel_symm hrel) (weakWignerRel_canonicalWeakWignerWord w))⟩

/-- Bipartite equivalence of `w : Fin (N + 1) → L ⊕ R` and `w' : Fin (N + 1) → L' ⊕ R'`. -/
@[expose] def IsBipartiteRel {N : ℕ} {L R L' R' : Type*}
    (w : Fin (N + 1) → L ⊕ R) (w' : Fin (N + 1) → L' ⊕ R') : Prop :=
  ∃ (eL : {x : L // ∃ i, w i = Sum.inl x} ≃ {x' : L' // ∃ i, w' i = Sum.inl x'})
    (eR : {y : R // ∃ i, w i = Sum.inr y} ≃ {y' : R' // ∃ i, w' i = Sum.inr y'}),
    (∀ i x (hx : w i = Sum.inl x), w' i = Sum.inl (eL ⟨x, i, hx⟩).1) ∧
    (∀ i y (hy : w i = Sum.inr y), w' i = Sum.inr (eR ⟨y, i, hy⟩).1)

theorem isBipartiteRel_def {N : ℕ} {L R L' R' : Type*}
    (w : Fin (N + 1) → L ⊕ R) (w' : Fin (N + 1) → L' ⊕ R') :
    IsBipartiteRel w w' ↔
      ∃ (eL : {x : L // ∃ i, w i = Sum.inl x} ≃ {x' : L' // ∃ i, w' i = Sum.inl x'})
        (eR : {y : R // ∃ i, w i = Sum.inr y} ≃ {y' : R' // ∃ i, w' i = Sum.inr y'}),
        (∀ i x (hx : w i = Sum.inl x), w' i = Sum.inl (eL ⟨x, i, hx⟩).1) ∧
        (∀ i y (hy : w i = Sum.inr y), w' i = Sum.inr (eR ⟨y, i, hy⟩).1) := Iff.rfl

/-- `IsBipartiteRel` is reflexive. -/
theorem isBipartiteRel_refl {N : ℕ} {L R : Type*} (w : Fin (N + 1) → L ⊕ R) :
    IsBipartiteRel w w := ⟨Equiv.refl _, Equiv.refl _, fun _ _ hx ↦ hx, fun _ _ hy ↦ hy⟩

/-- `IsBipartiteRel` is symmetric. -/
theorem isBipartiteRel_symm {N : ℕ} {L R L' R' : Type*} {w : Fin (N + 1) → L ⊕ R}
    {w' : Fin (N + 1) → L' ⊕ R'} (h : IsBipartiteRel w w') : IsBipartiteRel w' w := by
  rcases h with ⟨eL, eR, hL, hR⟩
  refine ⟨eL.symm, eR.symm, fun i x' hx' ↦ ?_, fun i y' hy' ↦ ?_⟩
  · cases hwi : w i with
    | inl x => rw [show (⟨x', i, hx'⟩ : _) = eL ⟨x, i, hwi⟩ from
        Subtype.ext (Sum.inl.inj (hx'.symm.trans (hL i _ hwi))), eL.symm_apply_apply]
    | inr y => exact absurd (hx'.symm.trans (hR i y hwi)) (by simp)
  · cases hwi : w i with
    | inl x => exact absurd (hy'.symm.trans (hL i x hwi)) (by simp)
    | inr y => rw [show (⟨y', i, hy'⟩ : _) = eR ⟨y, i, hwi⟩ from
        Subtype.ext (Sum.inr.inj (hy'.symm.trans (hR i _ hwi))), eR.symm_apply_apply]

/-- `IsBipartiteRel` is transitive. -/
theorem isBipartiteRel_trans {N : ℕ} {L₁ R₁ L₂ R₂ L₃ R₃ : Type*}
    {w₁ : Fin (N + 1) → L₁ ⊕ R₁} {w₂ : Fin (N + 1) → L₂ ⊕ R₂} {w₃ : Fin (N + 1) → L₃ ⊕ R₃}
    (h₁₂ : IsBipartiteRel w₁ w₂) (h₂₃ : IsBipartiteRel w₂ w₃) : IsBipartiteRel w₁ w₃ :=
  let ⟨eL₁, eR₁, hL₁, hR₁⟩ := h₁₂; let ⟨eL₂, eR₂, hL₂, hR₂⟩ := h₂₃
  ⟨eL₁.trans eL₂, eR₁.trans eR₂, fun i _ h ↦ hL₂ i _ (hL₁ i _ h), fun i _ h ↦ hR₂ i _ (hR₁ i _ h)⟩

/-- Bipartite word equivalence implies general word equivalence `WeakWignerRel`. -/
theorem IsBipartiteRel.weakWignerRel {N : ℕ} {L R L' R' : Type*}
    {w : Fin (N + 1) → L ⊕ R} {w' : Fin (N + 1) → L' ⊕ R'} (h : IsBipartiteRel w w') :
    WeakWignerRel w w' := by
  rw [weakWignerRel_iff_eq_iff]; rcases h with ⟨eL, eR, hL, hR⟩; intro i j; constructor
  · intro hij; rcases hwi : w i with x | y
    · rw [hL i x hwi, hL j x (hij.symm.trans hwi)]
    · rw [hR i y hwi, hR j y (hij.symm.trans hwi)]
  · intro hij'; rcases hwi : w i with x₀ | y₀ <;> rcases hwj : w j with x₁ | y₁
    · exact congrArg (Sum.inl ∘ Subtype.val) (eL.injective (Subtype.ext (Sum.inl.inj
        ((hL i x₀ hwi).symm.trans (hij'.trans (hL j x₁ hwj))))))
    · exact absurd ((hL i x₀ hwi).symm.trans (hij'.trans (hR j y₁ hwj))) (by simp)
    · exact absurd ((hR i y₀ hwi).symm.trans (hij'.trans (hL j x₁ hwj))) (by simp)
    · exact congrArg (Sum.inr ∘ Subtype.val) (eR.injective (Subtype.ext (Sum.inr.inj
        ((hR i y₀ hwi).symm.trans (hij'.trans (hR j y₁ hwj))))))

private noncomputable def sideEquiv {N : ℕ} {A B C D : Type*}
    {w : Fin (N + 1) → A} {w' : Fin (N + 1) → B} (f : C → A) (g : D → B)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (heq : ∀ i j : Fin (N + 1), w i = w j ↔ w' i = w' j)
    (hmem : ∀ i : Fin (N + 1), (∃ c, w i = f c) ↔ ∃ d, w' i = g d) :
    {e : {c : C // ∃ i, w i = f c} ≃ {d : D // ∃ i, w' i = g d} //
      ∀ i c (hc : w i = f c), w' i = g (e ⟨c, i, hc⟩).1} := by
  classical
  let toF : {c : C // ∃ i, w i = f c} → {d : D // ∃ i, w' i = g d} := fun c ↦
    ⟨((hmem c.2.choose).mp ⟨c.1, c.2.choose_spec⟩).choose, c.2.choose,
      ((hmem c.2.choose).mp ⟨c.1, c.2.choose_spec⟩).choose_spec⟩
  let invF : {d : D // ∃ i, w' i = g d} → {c : C // ∃ i, w i = f c} := fun d ↦
    ⟨((hmem d.2.choose).mpr ⟨d.1, d.2.choose_spec⟩).choose, d.2.choose,
      ((hmem d.2.choose).mpr ⟨d.1, d.2.choose_spec⟩).choose_spec⟩
  refine ⟨⟨toF, invF, fun c ↦ Subtype.ext <| hf ?_, fun d ↦ Subtype.ext <| hg ?_⟩, fun i c hc ↦ ?_⟩
  · have hc' : w' (toF c).2.choose = w' c.2.choose :=
      (toF c).2.choose_spec.trans ((hmem c.2.choose).mp ⟨c.1, c.2.choose_spec⟩).choose_spec.symm
    exact ((hmem _).mpr ⟨(toF c).1, (toF c).2.choose_spec⟩).choose_spec.symm.trans
      (((heq _ _).mpr hc').trans c.2.choose_spec)
  · have hd' : w (invF d).2.choose = w d.2.choose :=
      (invF d).2.choose_spec.trans ((hmem d.2.choose).mpr ⟨d.1, d.2.choose_spec⟩).choose_spec.symm
    exact ((hmem _).mp ⟨(invF d).1, (invF d).2.choose_spec⟩).choose_spec.symm.trans
      (((heq _ _).mp hd').trans d.2.choose_spec)
  · let x : {c : C // ∃ j, w j = f c} := ⟨c, i, hc⟩
    exact ((heq x.2.choose i).mp (x.2.choose_spec.trans hc.symm)).symm.trans
      ((hmem x.2.choose).mp ⟨c, x.2.choose_spec⟩).choose_spec

/-- When `w` and `w'` agree on left/right summands, `IsBipartiteRel` equals `WeakWignerRel`. -/
theorem isBipartiteRel_iff_weakWignerRel_of_isLeft {N : ℕ} {L R L' R' : Type*}
    {w : Fin (N + 1) → L ⊕ R} {w' : Fin (N + 1) → L' ⊕ R'}
    (hLR : ∀ i : Fin (N + 1), (w i).isLeft ↔ (w' i).isLeft) :
    IsBipartiteRel w w' ↔ WeakWignerRel w w' := by
  refine ⟨IsBipartiteRel.weakWignerRel, fun hrel ↦ ?_⟩
  have heq := (weakWignerRel_iff_eq_iff w w').mp hrel
  obtain ⟨eL, hL⟩ := sideEquiv Sum.inl Sum.inl (fun _ _ ↦ Sum.inl.inj) (fun _ _ ↦ Sum.inl.inj)
    heq fun i ↦ by have := hLR i; cases h1 : w i <;> cases h2 : w' i <;> simp_all
  obtain ⟨eR, hR⟩ := sideEquiv Sum.inr Sum.inr (fun _ _ ↦ Sum.inr.inj) (fun _ _ ↦ Sum.inr.inj)
    heq fun i ↦ by have := hLR i; cases h1 : w i <;> cases h2 : w' i <;> simp_all
  exact ⟨eL, eR, hL, hR⟩

/-- Alternating words in `L ⊕ R` and `L' ⊕ R'` satisfy `IsBipartiteRel ↔ WeakWignerRel`. -/
theorem isBipartiteRel_iff_weakWignerRel {N : ℕ} {L R L' R' : Type*}
    {w : Fin (N + 1) → L ⊕ R} {w' : Fin (N + 1) → L' ⊕ R'}
    (hw : ∀ i : Fin (N + 1), (Even i.val → (w i).isLeft) ∧ (Odd i.val → (w i).isRight))
    (hw' : ∀ i : Fin (N + 1), (Even i.val → (w' i).isLeft) ∧ (Odd i.val → (w' i).isRight)) :
    IsBipartiteRel w w' ↔ WeakWignerRel w w' := by
  refine isBipartiteRel_iff_weakWignerRel_of_isLeft fun i ↦ ?_
  rcases Nat.even_or_odd i.val with he | ho
  · simp [(hw i).1 he, (hw' i).1 he]
  · have := (hw i).2 ho; have := (hw' i).2 ho; cases h₁ : w i <;> cases h₂ : w' i <;> simp_all

/-- A bipartite word alternating `.inl` and `.inr` at even/odd indices has no self-loops. -/
theorem ne_step_of_bipartite {N : ℕ} {L R : Type*} {w : Fin (N + 1) → L ⊕ R}
    (hw : ∀ i : Fin (N + 1), (Even i.val → (w i).isLeft) ∧ (Odd i.val → (w i).isRight))
    (m : Fin N) : w m.castSucc ≠ w m.succ := fun heq ↦ by
  rcases Nat.even_or_odd m.val with he | ho
  · have h1 := (hw m.castSucc).1 (by simpa using he)
    have h2 := (hw m.succ).2 (by simpa [Fin.val_succ] using he.add_one)
    rw [heq] at h1; cases h : w m.succ <;> simp_all
  · have h1 := (hw m.castSucc).2 (by simpa using ho)
    have h2 := (hw m.succ).1 (by simpa [Fin.val_succ] using ho.add_one)
    rw [heq] at h1; cases h : w m.succ <;> simp_all

/-- A closed bipartite word alternating `.inl` and `.inr` at even/odd indices has even `N`. -/
theorem even_length_of_isClosedWord_bipartite {N : ℕ} {L R : Type*} {w : Fin (N + 1) → L ⊕ R}
    (hw : ∀ i : Fin (N + 1), (Even i.val → (w i).isLeft) ∧ (Odd i.val → (w i).isRight))
    (hclosed : IsClosedWord w) : Even N := by
  by_contra hnot; have hodd := Nat.not_even_iff_odd.mp hnot
  have h0 := (hw 0).1 (by simp); have hN := (hw (Fin.last N)).2 (by simpa using hodd)
  rw [hclosed] at h0; cases h : w (Fin.last N) <;> simp_all

end WordEquivalence

/-! ### 3. Tree Discovery, Subtree Trap, and Anderson–Zeitouni Proposition 7.9 -/

section AndersonZeitouniCounting

private lemma firstAppear_pos_of_pos {N W : ℕ} (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) {x : Fin W} (hx : 0 < x.val) : 0 < firstAppear w x := by
  have hlt := hw.strictMono_firstAppear (a := ⟨0, hW⟩) (b := x) (Fin.mk_lt_mk.mpr hx)
  rwa [firstAppear_zero_of_isCanonical hW hw] at hlt

private def discStep {N W : ℕ} (hN : 0 < N) (w : Fin (N + 1) → Fin W) (x : Fin W) : Fin N :=
  if h : 0 < firstAppear w x ∧ firstAppear w x < N + 1 then ⟨firstAppear w x - 1, by omega⟩
  else ⟨0, hN⟩

private def parentFn {N W : ℕ} (w : Fin (N + 1) → Fin W) (x : Fin W) : Fin W :=
  if h : 0 < firstAppear w x ∧ firstAppear w x < N + 1 then w ⟨firstAppear w x - 1, by omega⟩
  else x

private lemma discStep_val {N W : ℕ} (hN : 0 < N) (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) {x : Fin W} (hx : 0 < x.val) :
    (discStep hN w x).val = firstAppear w x - 1 := by
  simp [discStep, firstAppear_pos_of_pos hW hw hx,
    firstAppear_lt_of_mem ((mem_wordSupport_iff w x).mpr (hw.surjective x))]

private lemma w_discStep_succ {N W : ℕ} (hN : 0 < N) (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) {x : Fin W} (hx : 0 < x.val) :
    w (discStep hN w x).succ = x := by
  have hxS := (mem_wordSupport_iff w x).mpr (hw.surjective x)
  have hpos := firstAppear_pos_of_pos hW hw hx
  rw [show (discStep hN w x).succ = ⟨firstAppear w x, firstAppear_lt_of_mem hxS⟩ from
    Fin.ext (by simp [Fin.val_succ, discStep_val hN hW hw hx]; omega), apply_firstAppear hxS]

private lemma parentFn_lt {N W : ℕ} (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) {x : Fin W} (hx : 0 < x.val) : parentFn w x < x := by
  have hpos := firstAppear_pos_of_pos hW hw hx
  have hlt := firstAppear_lt_of_mem ((mem_wordSupport_iff w x).mpr (hw.surjective x))
  have hfa : firstAppear w (w ⟨firstAppear w x - 1, by omega⟩) ≤ firstAppear w x - 1 :=
    firstAppear_le_of_eq rfl
  simp only [parentFn, hpos, hlt, and_self, ↓reduceDIte]
  exact hw.strictMono_firstAppear.lt_iff_lt.mp (by omega)

private lemma parentFn_zero {N W : ℕ} (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) : parentFn w ⟨0, hW⟩ = ⟨0, hW⟩ := by
  simp [parentFn, firstAppear_zero_of_isCanonical hW hw]

private lemma wordEdge_discStep {N W : ℕ} (hN : 0 < N) (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) {x : Fin W} (hx : 0 < x.val) :
    wordEdge w (discStep hN w x) = s(parentFn w x, x) := by
  have hpos := firstAppear_pos_of_pos hW hw hx
  have hlt := firstAppear_lt_of_mem ((mem_wordSupport_iff w x).mpr (hw.surjective x))
  have hcast : (discStep hN w x).castSucc = ⟨firstAppear w x - 1, by omega⟩ :=
    Fin.ext (by simp [Fin.val_castSucc, discStep_val hN hW hw hx])
  rw [wordEdge_def, show w (discStep hN w x).castSucc = parentFn w x by
    rw [hcast]; simp [parentFn, hpos, hlt], w_discStep_succ hN hW hw hx]

private def treeEdges {N W : ℕ} (w : Fin (N + 1) → Fin W) : Finset (Sym2 (Fin W)) :=
  (Finset.univ.filter fun x : Fin W ↦ 0 < x.val).image fun x ↦ s(parentFn w x, x)

private lemma treeEdges_injOn {N W : ℕ} (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) : Set.InjOn (fun x : Fin W ↦ s(parentFn w x, x))
      ↑(Finset.univ.filter fun x : Fin W ↦ 0 < x.val) := fun x hx y hy hxy ↦ by
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hx hy
  have hpx := parentFn_lt hW hw hx; have hpy := parentFn_lt hW hw hy
  rw [Sym2.eq_iff] at hxy; rcases hxy with ⟨_, rfl⟩ | ⟨h1, h2⟩
  · rfl
  · exact absurd (hpx.trans_eq h2) (not_lt_of_gt (hpy.trans_eq h1.symm))

private lemma card_treeEdges {N W : ℕ} (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) : (treeEdges w).card = W - 1 := by
  have hfilt : (Finset.univ.filter fun x : Fin W ↦ 0 < x.val) = Finset.univ.erase ⟨0, hW⟩ := by
    ext x; simp [Fin.ext_iff, Nat.pos_iff_ne_zero]
  rw [treeEdges, Finset.card_image_of_injOn (treeEdges_injOn hW hw), hfilt,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Every canonical weak Wigner word of length `N + 1` and weight `W ≥ 1` has `2 * (W - 1) ≤ N`. -/
theorem two_mul_sub_one_le_length_of_isCanonical {N W : ℕ} (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) : 2 * (W - 1) ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hW1 : W = 1 := by_contra fun hne ↦ by
      obtain ⟨i, hi⟩ := hw.surjective ⟨1, by omega⟩
      rw [show i = 0 from Fin.ext (by omega), apply_zero_of_isCanonical hW hw] at hi
      exact absurd (congrArg Fin.val hi) (by simp)
    subst hW1; simp
  · let E := Finset.univ.image (wordEdge w)
    have hsub : treeEdges w ⊆ E := fun e he ↦
      let ⟨x, hx, hxe⟩ := Finset.mem_image.mp he
      hxe ▸ Finset.mem_image.mpr ⟨discStep hN w x, Finset.mem_univ _,
        wordEdge_discStep hN hW hw (Finset.mem_filter.mp hx).2⟩
    calc 2 * (W - 1) = 2 * (treeEdges w).card := by rw [card_treeEdges hW hw]
      _ ≤ 2 * E.card := Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)
      _ = ∑ _e ∈ E, 2 := by simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ e ∈ E, wordEdgeMult w e := Finset.sum_le_sum fun e he ↦
        let ⟨m, _, hm⟩ := Finset.mem_image.mp he; hm ▸ hw.isWeakWignerWord.two_le_wordEdgeMult m
      _ = N := sum_wordEdgeMult_eq w

private def discSet {N W : ℕ} (hN : 0 < N) (w : Fin (N + 1) → Fin W) : Finset (Fin N) :=
  (Finset.univ.filter fun x : Fin W ↦ 0 < x.val).image (discStep hN w)

private lemma card_discSet {N W : ℕ} (hN : 0 < N) (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) : (discSet hN w).card = W - 1 := by
  have hinj : Set.InjOn (discStep hN w) ↑(Finset.univ.filter fun x : Fin W ↦ 0 < x.val) :=
    fun x hx y hy hxy ↦ by
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hx hy
      rw [← w_discStep_succ hN hW hw hx, ← w_discStep_succ hN hW hw hy, hxy]
  rw [discSet, Finset.card_image_of_injOn hinj, ← Finset.card_image_of_injOn
    (treeEdges_injOn hW hw), ← treeEdges, card_treeEdges hW hw]

private lemma mem_discSet_iff {N W : ℕ} (hN : 0 < N) (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) (s : Fin N) :
    s ∈ discSet hN w ↔ 0 < (w s.succ).val ∧ firstAppear w (w s.succ) = s.val + 1 := by
  refine ⟨fun hs ↦ ?_, fun ⟨hxpos, hfa⟩ ↦ Finset.mem_image.mpr ⟨w s.succ,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxpos⟩,
    Fin.ext (by rw [discStep_val hN hW hw hxpos, hfa]; omega)⟩⟩
  rcases Finset.mem_image.mp hs with ⟨x, hx, rfl⟩
  have hxpos := (Finset.mem_filter.mp hx).2
  rw [w_discStep_succ hN hW hw hxpos, discStep_val hN hW hw hxpos]
  have := firstAppear_pos_of_pos hW hw hxpos; exact ⟨hxpos, by omega⟩

private lemma discSet_spec {N W : ℕ} (hN : 0 < N) (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) {s : Fin N} (hs : s ∈ discSet hN w) :
    0 < (w s.succ).val ∧ firstAppear w (w s.succ) = s.val + 1 ∧
      discStep hN w (w s.succ) = s ∧ wordEdge w s = s(parentFn w (w s.succ), w s.succ) := by
  obtain ⟨hxpos, hfa⟩ := (mem_discSet_iff hN hW hw s).mp hs
  have hds : discStep hN w (w s.succ) = s := by ext; rw [discStep_val hN hW hw hxpos, hfa]; omega
  have hwe := wordEdge_discStep hN hW hw hxpos; rw [hds] at hwe; exact ⟨hxpos, hfa, hds, hwe⟩

private lemma wordEdge_injOn_discSet {N W : ℕ} (hN : 0 < N) (hW : 0 < W)
    {w : Fin (N + 1) → Fin W} (hw : IsCanonicalWeakWignerWord w) :
    Set.InjOn (wordEdge w) ↑(discSet hN w) := fun s₁ hs₁ s₂ hs₂ heq ↦ by
  obtain ⟨hx₁, _, hds₁, hwe₁⟩ := discSet_spec hN hW hw hs₁
  obtain ⟨hx₂, _, hds₂, hwe₂⟩ := discSet_spec hN hW hw hs₂
  have hxy := treeEdges_injOn hW hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₂⟩) (hwe₁.symm.trans (heq.trans hwe₂))
  rw [← hds₁, ← hds₂, hxy]

private def laterEdgeSteps {N W : ℕ} (w : Fin (N + 1) → Fin W) (s : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun m : Fin N ↦ s.val < m.val ∧ wordEdge w m = wordEdge w s

private lemma laterEdgeSteps_nonempty {N W : ℕ} (hN : 0 < N) (hW : 0 < W)
    {w : Fin (N + 1) → Fin W} (hw : IsCanonicalWeakWignerWord w) {s : Fin N}
    (hs : s ∈ discSet hN w) : (laterEdgeSteps w s).Nonempty := by
  let A := Finset.univ.filter fun m : Fin N ↦ wordEdge w m = wordEdge w s
  have hmult : 2 ≤ A.card := hw.isWeakWignerWord.two_le_wordEdgeMult s
  have hsA : s ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl⟩
  have hpos : 0 < (A.erase s).card := by rw [Finset.card_erase_of_mem hsA]; omega
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos; rcases Finset.mem_erase.mp hm with ⟨hms, hmA⟩
  have hm_eq : wordEdge w m = wordEdge w s := (Finset.mem_filter.mp hmA).2
  obtain ⟨_, hfa, _, hwe⟩ := discSet_spec hN hW hw hs
  have hle : s.val ≤ m.val := by
    rw [hwe, wordEdge_def, Sym2.eq_iff] at hm_eq; rcases hm_eq with ⟨_, h2⟩ | ⟨h1, _⟩
    · have := firstAppear_le_of_eq h2; rw [hfa, Fin.val_succ] at this; omega
    · have := firstAppear_le_of_eq h1; rw [hfa, Fin.val_castSucc] at this; omega
  exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m,
    by have : s.val ≠ m.val := fun h ↦ hms (Fin.ext h.symm); omega, hm_eq⟩⟩

private def nextEdgeStep {N W : ℕ} (w : Fin (N + 1) → Fin W) (s : Fin N) : Fin N :=
  if h : (laterEdgeSteps w s).Nonempty then (laterEdgeSteps w s).min' h else s

private lemma nextEdgeStep_gt {N W : ℕ} (hN : 0 < N) (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) {s : Fin N} (hs : s ∈ discSet hN w) :
    s.val < (nextEdgeStep w s).val := by
  have hne := laterEdgeSteps_nonempty hN hW hw hs; rw [nextEdgeStep, dite_eq_left hne]
  exact (Finset.mem_filter.mp (Finset.min'_mem (laterEdgeSteps w s) hne)).2.1

private lemma wordEdge_nextEdgeStep {N W : ℕ} (hN : 0 < N) (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) {s : Fin N} (hs : s ∈ discSet hN w) :
    wordEdge w (nextEdgeStep w s) = wordEdge w s := by
  have hne := laterEdgeSteps_nonempty hN hW hw hs; rw [nextEdgeStep, dite_eq_left hne]
  exact (Finset.mem_filter.mp (Finset.min'_mem (laterEdgeSteps w s) hne)).2.2

private def secondSet {N W : ℕ} (hN : 0 < N) (w : Fin (N + 1) → Fin W) : Finset (Fin N) :=
  (discSet hN w).image (nextEdgeStep w)

private lemma disjoint_discSet_secondSet {N W : ℕ} (hN : 0 < N) (hW : 0 < W)
    {w : Fin (N + 1) → Fin W} (hw : IsCanonicalWeakWignerWord w) :
    Disjoint (discSet hN w) (secondSet hN w) := Finset.disjoint_left.mpr fun s' hs'F hs'F2 ↦ by
  rcases Finset.mem_image.mp hs'F2 with ⟨s, hsF, rfl⟩
  have heq := wordEdge_injOn_discSet hN hW hw hs'F hsF (wordEdge_nextEdgeStep hN hW hw hsF)
  exact lt_irrefl _ (heq ▸ nextEdgeStep_gt hN hW hw hsF)

private lemma card_secondSet {N W : ℕ} (hN : 0 < N) (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) : (secondSet hN w).card = W - 1 := by
  have hinj : Set.InjOn (nextEdgeStep w) ↑(discSet hN w) := fun s₁ hs₁ s₂ hs₂ h12 ↦
    wordEdge_injOn_discSet hN hW hw hs₁ hs₂ ((wordEdge_nextEdgeStep hN hW hw hs₁).symm.trans
      (by rw [h12, wordEdge_nextEdgeStep hN hW hw hs₂]))
  rw [secondSet, Finset.card_image_of_injOn hinj, card_discSet hN hW hw]

private def stepSet {N W : ℕ} (hN : 0 < N) (w : Fin (N + 1) → Fin W) : Finset (Fin N) :=
  Finset.univ \ (discSet hN w ∪ secondSet hN w)

private lemma card_stepSet {N W : ℕ} (hN : 0 < N) (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) : (stepSet hN w).card = N - 2 * (W - 1) := by
  rw [stepSet, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_union_of_disjoint (disjoint_discSet_secondSet hN hW hw),
    card_discSet hN hW hw, card_secondSet hN hW hw]; omega

private lemma mem_secondSet_iff_notMem {N W : ℕ} (hN : 0 < N) (hW : 0 < W)
    {w : Fin (N + 1) → Fin W} (hw : IsCanonicalWeakWignerWord w) (m : Fin N) :
    m ∈ secondSet hN w ↔ m ∉ discSet hN w ∧ m ∉ stepSet hN w :=
  ⟨fun hm ↦ ⟨fun hF ↦ Finset.disjoint_left.mp (disjoint_discSet_secondSet hN hW hw) hF hm,
      fun hS ↦ (Finset.mem_sdiff.mp hS).2 (Finset.mem_union_right _ hm)⟩,
    fun ⟨hmF, hmS⟩ ↦ by_contra fun hmF2 ↦ hmS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ m,
      fun hu ↦ (Finset.mem_union.mp hu).elim hmF hmF2⟩)⟩

private lemma wordEdge_mem_treeEdges_of_notMem_stepSet {N W : ℕ} (hN : 0 < N) (hW : 0 < W)
    {w : Fin (N + 1) → Fin W} (hw : IsCanonicalWeakWignerWord w) {m : Fin N}
    (hm : m ∉ stepSet hN w) : wordEdge w m ∈ treeEdges w := by
  have hdisc : ∀ {s}, s ∈ discSet hN w → wordEdge w s ∈ treeEdges w := fun {s} hs ↦
    let ⟨hxpos, _, _, hwe⟩ := discSet_spec hN hW hw hs
    hwe ▸ Finset.mem_image.mpr ⟨w s.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxpos⟩, rfl⟩
  by_cases hmF : m ∈ discSet hN w
  · exact hdisc hmF
  · rcases Finset.mem_image.mp ((mem_secondSet_iff_notMem hN hW hw m).mpr ⟨hmF, hm⟩)
      with ⟨s, hs, rfl⟩
    exact (wordEdge_nextEdgeStep hN hW hw hs).symm ▸ hdisc hs

private lemma wordEdge_ne_of_notMem_stepSet_gt_second {N W : ℕ} (hN : 0 < N) (hW : 0 < W)
    {w : Fin (N + 1) → Fin W} (hw : IsCanonicalWeakWignerWord w) {s j : Fin N}
    (hs : s ∈ discSet hN w) (hgt : (nextEdgeStep w s).val < j.val)
    (hj : j ∉ stepSet hN w) : wordEdge w j ≠ wordEdge w s := fun heq ↦ by
  by_cases hjF : j ∈ discSet hN w
  · have hjs := wordEdge_injOn_discSet hN hW hw hjF hs heq
    have := nextEdgeStep_gt hN hW hw hs; rw [hjs] at hgt; omega
  · rcases Finset.mem_image.mp ((mem_secondSet_iff_notMem hN hW hw j).mpr ⟨hjF, hj⟩)
      with ⟨s', hs'F, rfl⟩
    rw [wordEdge_injOn_discSet hN hW hw hs'F hs
      ((wordEdge_nextEdgeStep hN hW hw hs'F).symm.trans heq)] at hgt; exact lt_irrefl _ hgt

private def inSubtreeAux {N W : ℕ} (w : Fin (N + 1) → Fin W) : ℕ → Fin W → Fin W → Bool
  | 0, x, y => decide (y = x)
  | n + 1, x, y => if y = x then true else inSubtreeAux w n x (parentFn w y)

private def inSubtree {N W : ℕ} (w : Fin (N + 1) → Fin W) (x y : Fin W) : Bool :=
  inSubtreeAux w W x y

private lemma inSubtree_self {N W : ℕ} (w : Fin (N + 1) → Fin W) (x : Fin W) :
    inSubtree w x x = true := by cases W <;> simp [inSubtree, inSubtreeAux]

private lemma inSubtreeAux_zero_of_ne {N W : ℕ} (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) (n : ℕ) {x : Fin W} (hx : 0 < x.val) :
    inSubtreeAux w n x ⟨0, hW⟩ = false := by
  induction n with
  | zero => simp only [inSubtreeAux, decide_eq_false_iff_not, Fin.ext_iff]; change 0 ≠ x.val; omega
  | succ n ih =>
    have hne : (⟨0, hW⟩ : Fin W) ≠ x := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    simp only [inSubtreeAux, hne, ↓reduceIte, parentFn_zero hW hw]; exact ih

private lemma inSubtreeAux_eq_of_le {N W : ℕ} (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) (n : ℕ) (x y : Fin W) (hy : y.val ≤ n) :
    inSubtreeAux w (n + 1) x y = inSubtreeAux w n x y := by
  have hz : ∀ m (z : Fin W), z.val = 0 → inSubtreeAux w (m + 1) x z = inSubtreeAux w m x z :=
    fun m z hz0 ↦ by
      rw [show z = ⟨0, hW⟩ from Fin.ext hz0]; by_cases hx : x = ⟨0, hW⟩
      · subst hx; cases m <;> simp [inSubtreeAux]
      · have hxpos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx (Fin.ext h)
        rw [inSubtreeAux_zero_of_ne hW hw _ hxpos, inSubtreeAux_zero_of_ne hW hw _ hxpos]
  induction n generalizing y with
  | zero => exact hz 0 y (by omega)
  | succ n ih =>
    by_cases hy0 : y.val = 0
    · exact hz (n + 1) y hy0
    · conv_lhs => rw [inSubtreeAux]
      conv_rhs => rw [inSubtreeAux]
      split_ifs
      · rfl
      · have hlt := parentFn_lt hW hw (Nat.pos_of_ne_zero hy0); exact ih (parentFn w y) (by omega)

private lemma inSubtree_step {N W : ℕ} (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) {x y : Fin W} (hy : y ≠ x) :
    inSubtree w x y = inSubtree w x (parentFn w y) := by
  cases W with
  | zero => omega
  | succ m =>
    rw [inSubtree, inSubtree]; conv_lhs => rw [inSubtreeAux, ite_eq_right hy]
    by_cases hy0 : y.val = 0
    · have hxpos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hy (Fin.ext (hy0.trans h.symm))
      rw [show y = ⟨0, hW⟩ from Fin.ext hy0, parentFn_zero hW hw,
        inSubtreeAux_zero_of_ne hW hw m hxpos, inSubtreeAux_zero_of_ne hW hw (m + 1) hxpos]
    · have hlt := parentFn_lt hW hw (Nat.pos_of_ne_zero hy0)
      exact (inSubtreeAux_eq_of_le hW hw m x (parentFn w y) (by omega)).symm

private lemma le_of_inSubtree {N W : ℕ} (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) {x y : Fin W} (h : inSubtree w x y = true) : x ≤ y := by
  suffices ∀ n (y : Fin W), inSubtreeAux w n x y = true → x ≤ y from this W y h
  intro n; induction n with
  | zero => intro y hy; simp only [inSubtreeAux, decide_eq_true_eq] at hy; exact hy ▸ le_rfl
  | succ n ih =>
    intro y hy; simp only [inSubtreeAux] at hy; split_ifs at hy with hxy
    · exact hxy ▸ le_rfl
    · by_cases hy0 : y.val = 0
      · have hxpos : 0 < x.val := Nat.pos_of_ne_zero fun h' ↦ hxy (Fin.ext (hy0.trans h'.symm))
        rw [show y = ⟨0, hW⟩ from Fin.ext hy0, parentFn_zero hW hw,
          inSubtreeAux_zero_of_ne hW hw n hxpos] at hy; cases hy
      · exact (ih (parentFn w y) hy).trans (parentFn_lt hW hw (Nat.pos_of_ne_zero hy0)).le

private lemma inSubtree_parent_of_inSubtree {N W : ℕ} (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) {y x : Fin W} (hy : 0 < y.val)
    (h : inSubtree w y x = true) : inSubtree w (parentFn w y) x = true := by
  suffices ∀ n (z : Fin W), inSubtreeAux w n y z = true → inSubtree w (parentFn w y) z = true from
    this W x h
  intro n; induction n with
  | zero => intro z hz; simp only [inSubtreeAux, decide_eq_true_eq] at hz
            rw [hz, inSubtree_step hW hw (parentFn_lt hW hw hy).ne', inSubtree_self]
  | succ n ih =>
    intro z hz; simp only [inSubtreeAux] at hz; split_ifs at hz with hzy
    · rw [hzy, inSubtree_step hW hw (parentFn_lt hW hw hy).ne', inSubtree_self]
    · by_cases hzp : z = parentFn w y
      · rw [hzp, inSubtree_self]
      · rw [inSubtree_step hW hw hzp]; exact ih (parentFn w z) hz

private lemma boundary_crossing_eq {N W : ℕ} (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) {x : Fin W} {j : Fin N} (hT : wordEdge w j ∈ treeEdges w)
    (hne : inSubtree w x (w j.castSucc) ≠ inSubtree w x (w j.succ)) :
    wordEdge w j = s(parentFn w x, x) := by
  rcases Finset.mem_image.mp hT with ⟨z, _, hz_eq⟩
  have hzx : z = x := by_contra fun hne_zx ↦ by
    have hstep := inSubtree_step hW hw hne_zx; rw [wordEdge_def, Sym2.eq_iff] at hz_eq
    rcases hz_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hne (by rw [← h1, ← h2, hstep])
  rw [← hz_eq, hzx]

private lemma inSubtree_eq_on_interval {N W : ℕ} (hN : 0 < N) (hW : 0 < W)
    {w : Fin (N + 1) → Fin W} (hw : IsCanonicalWeakWignerWord w) (x : Fin W)
    {a b : Fin (N + 1)} (hab : a.val ≤ b.val)
    (hno : ∀ j : Fin N, a.val ≤ j.val → j.val < b.val →
      j ∉ stepSet hN w ∧ wordEdge w j ≠ s(parentFn w x, x)) :
    inSubtree w x (w a) = inSubtree w x (w b) := by
  suffices ∀ k (hk : k < N + 1), a.val ≤ k → k ≤ b.val →
      inSubtree w x (w a) = inSubtree w x (w ⟨k, hk⟩) from this b.val b.isLt hab le_rfl
  intro k hk hak hkb; induction k with
  | zero => rw [show a = ⟨0, hk⟩ from Fin.ext (Nat.eq_zero_of_le_zero hak)]
  | succ k ih =>
    rcases eq_or_lt_of_le hak with hEq | hlt
    · rw [show a = ⟨k + 1, hk⟩ from Fin.ext hEq]
    · let j : Fin N := ⟨k, by omega⟩
      obtain ⟨hj_notS, hj_ne⟩ := hno j (by dsimp [j]; omega) (by dsimp [j]; omega)
      have hstep : inSubtree w x (w j.castSucc) = inSubtree w x (w j.succ) := by_contra fun hne ↦
        hj_ne (boundary_crossing_eq hW hw
          (wordEdge_mem_treeEdges_of_notMem_stepSet hN hW hw hj_notS) hne)
      exact (ih (by omega) (by omega) (by omega)).trans hstep

private lemma secondSet_dichotomy {N W : ℕ} (hN : 0 < N) (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) {m : Fin N} (hm : m ∈ secondSet hN w) :
    (0 < (w m.succ).val ∧ w m.castSucc = parentFn w (w m.succ) ∧ w m.castSucc < w m.succ ∧
      m = nextEdgeStep w (discStep hN w (w m.succ)) ∧ discStep hN w (w m.succ) ∈ discSet hN w) ∨
    (0 < (w m.castSucc).val ∧ w m.succ = parentFn w (w m.castSucc) ∧ w m.succ < w m.castSucc ∧
      m = nextEdgeStep w (discStep hN w (w m.castSucc)) ∧
        discStep hN w (w m.castSucc) ∈ discSet hN w) := by
  rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
  obtain ⟨hxpos, _, hds, hwe_s⟩ := discSet_spec hN hW hw hs
  have hwe_m := wordEdge_nextEdgeStep hN hW hw hs; rw [hwe_s, wordEdge_def, Sym2.eq_iff] at hwe_m
  rcases hwe_m with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [h2]; exact ⟨hxpos, h1, h1 ▸ parentFn_lt hW hw hxpos, by rw [hds], by rwa [hds]⟩
  · right; rw [h1]; exact ⟨hxpos, h2, h2 ▸ parentFn_lt hW hw hxpos, by rw [hds], by rwa [hds]⟩

private lemma inSubtree_const_after_secondSet {N W : ℕ} (hN : 0 < N) (hW : 0 < W)
    {w : Fin (N + 1) → Fin W} (hw : IsCanonicalWeakWignerWord w) {s m : Fin N}
    (hsF : s ∈ discSet hN w) (hm_eq : m = nextEdgeStep w s) {x : Fin W}
    (hxpos : 0 < x.val) (hds : discStep hN w x = s) {b : Fin (N + 1)} (hmb : m.val + 1 ≤ b.val)
    (hnoS : ∀ j : Fin N, m.val < j.val → j.val < b.val → j ∉ stepSet hN w) :
    inSubtree w x (w b) = inSubtree w x (w m.succ) := by
  symm; refine inSubtree_eq_on_interval hN hW hw x (a := m.succ) (b := b)
    (by simp only [Fin.val_succ]; exact hmb) fun j hj1 hj2 ↦ ?_
  simp only [Fin.val_succ] at hj1; refine ⟨hnoS j hj1 hj2, ?_⟩
  rw [← wordEdge_discStep hN hW hw hxpos, hds]
  exact wordEdge_ne_of_notMem_stepSet_gt_second hN hW hw hsF (hm_eq ▸ hj1) (hnoS j hj1 hj2)

private lemma subtree_trap_secondSet {N W : ℕ} (hN : 0 < N) (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) {m : Fin N} (hm : m ∈ secondSet hN w)
    (hdown : w m.castSucc < w m.succ) {b : Fin (N + 1)} (hmb : m.val + 1 ≤ b.val)
    (hnoS : ∀ j : Fin N, m.val < j.val → j.val < b.val → j ∉ stepSet hN w) :
    inSubtree w (w m.succ) (w b) = true := by
  rcases secondSet_dichotomy hN hW hw hm with ⟨hxpos, _, _, hm_eq, hsF⟩ | ⟨_, _, hlt, _, _⟩
  · rw [inSubtree_const_after_secondSet hN hW hw hsF hm_eq hxpos rfl hmb hnoS, inSubtree_self]
  · exact absurd hdown hlt.asymm

private lemma not_inSubtree_after_upward {N W : ℕ} (hN : 0 < N) (hW : 0 < W)
    {w : Fin (N + 1) → Fin W} (hw : IsCanonicalWeakWignerWord w) {m : Fin N}
    (hm : m ∈ secondSet hN w) (hup : w m.succ < w m.castSucc) {b : Fin (N + 1)}
    (hmb : m.val + 1 ≤ b.val)
    (hnoS : ∀ j : Fin N, m.val < j.val → j.val < b.val → j ∉ stepSet hN w) :
    inSubtree w (w m.castSucc) (w b) = false := by
  rcases secondSet_dichotomy hN hW hw hm with ⟨_, _, hlt, _, _⟩ | ⟨hxpos, hpar, _, hm_eq, hsF⟩
  · exact absurd hup hlt.asymm
  · rw [inSubtree_const_after_secondSet hN hW hw hsF hm_eq hxpos rfl hmb hnoS, Bool.eq_false_iff]
    exact fun htr ↦ (parentFn_lt hW hw hxpos).not_ge (hpar ▸ le_of_inSubtree hW hw htr)

private lemma exists_step_lt_of_secondSet_downward {N W : ℕ} (hN : 0 < N) (hW : 0 < W)
    {w : Fin (N + 1) → Fin W} (hw : IsCanonicalWeakWignerWord w) {m : Fin N}
    (hm : m ∈ secondSet hN w) (hdown : w m.castSucc < w m.succ) :
    ∃ j ∈ stepSet hN w, (discStep hN w (w m.succ)).val < j.val ∧ j.val < m.val := by
  rcases secondSet_dichotomy hN hW hw hm with ⟨hxpos, hpar, _, hm_eq, hsF⟩ | ⟨_, _, hlt, _, _⟩
  · let x := w m.succ; let s := discStep hN w x
    have hs_lt_m : s.val < m.val := hm_eq ▸ nextEdgeStep_gt hN hW hw hsF
    by_contra hnone; push Not at hnone
    have hconst := inSubtree_eq_on_interval hN hW hw x (a := s.succ) (b := m.castSucc)
      (by simp only [Fin.val_succ, Fin.val_castSucc]; exact hs_lt_m) fun q hq1 hq2 ↦ by
        simp only [Fin.val_succ, Fin.val_castSucc] at hq1 hq2; have hqs : s.val < q.val := by omega
        refine ⟨fun hqS ↦ Nat.not_lt_of_ge (hnone q hqS hqs) hq2, ?_⟩
        rw [← wordEdge_discStep hN hW hw hxpos]; intro heq
        have hle : (nextEdgeStep w s).val ≤ q.val := by
          dsimp only [nextEdgeStep]; split_ifs with hne'
          · exact Finset.min'_le _ q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqs, heq⟩)
          · exact absurd (laterEdgeSteps_nonempty hN hW hw hsF) hne'
        rw [← hm_eq] at hle; omega
    have hstart : inSubtree w x (w s.succ) = true :=
      (w_discStep_succ hN hW hw hxpos).symm ▸ inSubtree_self w x
    rw [hstart, eq_comm] at hconst
    exact (parentFn_lt hW hw hxpos).not_ge (hpar ▸ le_of_inSubtree hW hw hconst)
  · exact absurd hdown hlt.asymm

private lemma unique_child_inSubtree {N W : ℕ} (hW : 0 < W) {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) {u xstar y z : Fin W} (hypos : 0 < y.val)
    (hzpos : 0 < z.val) (hypar : parentFn w y = u) (hzpar : parentFn w z = u)
    (hysub : inSubtree w y xstar = true) (hzsub : inSubtree w z xstar = true) : y = z := by
  suffices ∀ n (x : Fin W), x.val ≤ n → inSubtree w y x = true → inSubtree w z x = true → y = z
    from this xstar.val xstar le_rfl hysub hzsub
  intro n; induction n with
  | zero => intro x hx hyx _; have := le_of_inSubtree hW hw hyx; omega
  | succ n ih =>
    intro x hx hyx hzx; by_cases hyEq : x = y
    · subst hyEq; by_contra hne; rw [inSubtree_step hW hw (x := z) (y := x) hne, hypar] at hzx
      exact (hzpar ▸ parentFn_lt hW hw hzpos).not_ge (le_of_inSubtree hW hw hzx)
    · by_cases hzEq : x = z
      · subst hzEq; rw [inSubtree_step hW hw (x := y) (y := x) hyEq, hzpar] at hyx
        exact ((hypar ▸ parentFn_lt hW hw hypos).not_ge (le_of_inSubtree hW hw hyx)).elim
      · have hxpos : 0 < x.val := by have := le_of_inSubtree hW hw hyx; omega
        have hpx_lt := parentFn_lt hW hw hxpos
        rw [inSubtree_step hW hw hyEq] at hyx; rw [inSubtree_step hW hw hzEq] at hzx
        exact ih (parentFn w x) (by omega) hyx hzx

private def segNextS {N W k : ℕ} (hN : 0 < N) (w : Fin (N + 1) → Fin W)
    (hk : (stepSet hN w).card = k) (r : Fin k) : ℕ :=
  if hr : r.val + 1 < k then ((stepSet hN w).orderEmbOfFin hk ⟨r.val + 1, hr⟩).val else N

private lemma segNextS_eq {N W k : ℕ} (hN : 0 < N) {w₁ w₂ : Fin (N + 1) → Fin W}
    {hk₁ : (stepSet hN w₁).card = k} {hk₂ : (stepSet hN w₂).card = k}
    (ht_eq : ∀ r : Fin k, (stepSet hN w₁).orderEmbOfFin hk₁ r =
      (stepSet hN w₂).orderEmbOfFin hk₂ r) (r : Fin k) :
    segNextS hN w₁ hk₁ r = segNextS hN w₂ hk₂ r := by
  simp only [segNextS]; split_ifs with hr; exacts [congrArg Fin.val (ht_eq ⟨r.val + 1, hr⟩), rfl]

private def segDownSteps {N W k : ℕ} (hN : 0 < N) (w : Fin (N + 1) → Fin W)
    (hk : (stepSet hN w).card = k) (r : Fin k) : Finset (Fin N) :=
  let tr := (stepSet hN w).orderEmbOfFin hk r
  Finset.univ.filter fun m : Fin N ↦
    m ∈ secondSet hN w ∧ tr.val < m.val ∧ m.val < segNextS hN w hk r ∧ w m.castSucc < w m.succ

private def segTarget {N W k : ℕ} (hN : 0 < N) (hW : 0 < W) (w : Fin (N + 1) → Fin W)
    (hk : (stepSet hN w).card = k) (r : Fin k) : Fin W :=
  if hd : (segDownSteps hN w hk r).Nonempty then w ((segDownSteps hN w hk r).max' hd).succ
  else ⟨0, hW⟩

private lemma notMem_stepSet_in_seg {N W k : ℕ} (hN : 0 < N) (w : Fin (N + 1) → Fin W)
    (hk : (stepSet hN w).card = k) (r : Fin k) {q : Fin N}
    (hq1 : ((stepSet hN w).orderEmbOfFin hk r).val < q.val) (hq2 : q.val < segNextS hN w hk r) :
    q ∉ stepSet hN w := by
  intro hqS; let t := (stepSet hN w).orderEmbOfFin hk
  rcases (by rw [Finset.range_orderEmbOfFin]; exact hqS : q ∈ Set.range t) with ⟨r', hr'⟩
  have hlt1 : r.val < r'.val := t.strictMono.lt_iff_lt.mp (by rw [hr']; exact hq1)
  by_cases hr_next : r.val + 1 < k
  · have hq2' : q.val < (t ⟨r.val + 1, hr_next⟩).val := by simpa [segNextS, hr_next, t] using hq2
    have hlt2 : r' < ⟨r.val + 1, hr_next⟩ :=
      t.strictMono.lt_iff_lt.mp (Fin.lt_def.mpr (hr'.symm ▸ hq2'))
    change r'.val < r.val + 1 at hlt2; omega
  · have := r'.isLt; omega

private lemma segTarget_inSubtree_of_mem {N W k : ℕ} (hN : 0 < N) (hW : 0 < W)
    {w : Fin (N + 1) → Fin W} (hw : IsCanonicalWeakWignerWord w) (hk : (stepSet hN w).card = k)
    {r : Fin k} {m : Fin N} (hm : m ∈ segDownSteps hN w hk r) :
    inSubtree w (w m.succ) (segTarget hN hW w hk r) = true := by
  have hd_ne : (segDownSteps hN w hk r).Nonempty := ⟨m, hm⟩
  let mstar : Fin N := (segDownSteps hN w hk r).max' hd_ne
  obtain ⟨_, hmF2, hm_gt, _, hmdown⟩ := Finset.mem_filter.mp hm
  obtain ⟨_, hmstarF2, _, hmstar_lt, _⟩ :=
    Finset.mem_filter.mp (Finset.max'_mem (segDownSteps hN w hk r) hd_ne)
  rw [show segTarget hN hW w hk r = w mstar.succ by simp [segTarget, hd_ne, mstar]]
  rcases eq_or_lt_of_le (Finset.le_max' (segDownSteps hN w hk r) m hm) with heqm | hltm
  · rw [show mstar = m from heqm.symm, inSubtree_self]
  · refine subtree_trap_secondSet hN hW hw hmF2 hmdown (b := mstar.succ)
      (by change m.val < mstar.val at hltm; simp only [Fin.val_succ]; omega)
      fun q hmq hq_star hqS ↦ ?_
    simp only [Fin.val_succ] at hq_star
    have hq_ne : q ≠ mstar := fun h ↦
      (Finset.mem_sdiff.mp (h ▸ hqS)).2 (Finset.mem_union_right _ hmstarF2)
    exact notMem_stepSet_in_seg hN w hk r (hm_gt.trans hmq)
      ((lt_of_le_of_ne (Nat.lt_succ_iff.mp hq_star) fun h ↦ hq_ne (Fin.ext h)).trans hmstar_lt) hqS

private lemma segTarget_of_downward {N W k : ℕ} (hN : 0 < N) (hW : 0 < W)
    {w : Fin (N + 1) → Fin W} (hw : IsCanonicalWeakWignerWord w) (hk : (stepSet hN w).card = k)
    {m : Fin N} (hm : m ∈ secondSet hN w) (hdown : w m.castSucc < w m.succ) :
    ∃ r : Fin k, m ∈ segDownSteps hN w hk r ∧ 0 < (segTarget hN hW w hk r).val ∧
      firstAppear w (segTarget hN hW w hk r) ≤ ((stepSet hN w).orderEmbOfFin hk r).val ∧
      inSubtree w (w m.succ) (segTarget hN hW w hk r) = true := by
  obtain ⟨j₁, hj₁S, _, hj₁_lt⟩ := exists_step_lt_of_secondSet_downward hN hW hw hm hdown
  let Slt := (stepSet hN w).filter fun j : Fin N ↦ j.val < m.val
  have hSlt_ne : Slt.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨hj₁S, hj₁_lt⟩⟩
  let tr := Slt.max' hSlt_ne; let t := (stepSet hN w).orderEmbOfFin hk
  obtain ⟨htrS, htr_lt⟩ := Finset.mem_filter.mp (Finset.max'_mem Slt hSlt_ne)
  rcases (by rw [Finset.range_orderEmbOfFin]; exact htrS : tr ∈ Set.range t) with ⟨r, hr⟩
  have hm_lt_next : m.val < segNextS hN w hk r := by
    simp only [segNextS]; split_ifs with hr_next
    · by_contra hle
      have hne : t ⟨r.val + 1, hr_next⟩ ≠ m := fun heq ↦
        (Finset.mem_sdiff.mp (heq ▸ Finset.orderEmbOfFin_mem (stepSet hN w) hk _)).2
          (Finset.mem_union_right _ hm)
      have hle_max : (t ⟨r.val + 1, hr_next⟩).val ≤ tr.val := Finset.le_max' Slt _
        (Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem (stepSet hN w) hk _,
          lt_of_le_of_ne (Nat.le_of_not_lt hle) fun h ↦ hne (Fin.ext h)⟩)
      have hstrict : t r < t ⟨r.val + 1, hr_next⟩ := t.strictMono (Fin.mk_lt_mk.mpr (by omega))
      change (t r).val < (t ⟨r.val + 1, hr_next⟩).val at hstrict; rw [hr] at hstrict; omega
    · exact m.isLt
  have hm_mem : m ∈ segDownSteps hN w hk r :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm, hr ▸ htr_lt, hm_lt_next, hdown⟩
  have hd_ne : (segDownSteps hN w hk r).Nonempty := ⟨m, hm_mem⟩
  let mstar : Fin N := (segDownSteps hN w hk r).max' hd_ne
  obtain ⟨_, hmstarF2, _, hmstar_lt, hmstar_down⟩ :=
    Finset.mem_filter.mp (Finset.max'_mem (segDownSteps hN w hk r) hd_ne)
  have htarget : segTarget hN hW w hk r = w mstar.succ := by simp [segTarget, hd_ne, mstar]
  have hxpos : 0 < (w mstar.succ).val :=
    (secondSet_dichotomy hN hW hw hmstarF2).elim (·.1) fun h ↦ absurd hmstar_down h.2.2.1.asymm
  refine ⟨r, hm_mem, by rwa [htarget], ?_, segTarget_inSubtree_of_mem hN hW hw hk hm_mem⟩
  obtain ⟨j, hjS, hj_gt, hj_lt⟩ :=
    exists_step_lt_of_secondSet_downward hN hW hw hmstarF2 hmstar_down
  change (discStep hN w (w mstar.succ)).val < j.val at hj_gt
  have hj_le : j.val ≤ ((stepSet hN w).orderEmbOfFin hk r).val :=
    by_contra fun hgt ↦ notMem_stepSet_in_seg hN w hk r (by omega) (hj_lt.trans hmstar_lt) hjS
  have hds := discStep_val hN hW hw hxpos; have hfa := firstAppear_pos_of_pos hW hw hxpos
  rw [htarget]; omega

private lemma mixed_down_up_absurd {N W k : ℕ} (hN : 0 < N) (hW : 0 < W)
    {w₁ w₂ : Fin (N + 1) → Fin W} (hw₁ : IsCanonicalWeakWignerWord w₁)
    (hw₂ : IsCanonicalWeakWignerWord w₂) (hk₁ : (stepSet hN w₁).card = k)
    (hk₂ : (stepSet hN w₂).card = k) (ht_eq : ∀ r : Fin k,
      (stepSet hN w₁).orderEmbOfFin hk₁ r = (stepSet hN w₂).orderEmbOfFin hk₂ r)
    (hseg_eq : ∀ r : Fin k, segTarget hN hW w₁ hk₁ r = segTarget hN hW w₂ hk₂ r)
    {m : Fin N} (hm₁ : m ∈ secondSet hN w₁) (hm₂ : m ∈ secondSet hN w₂)
    (hdown₁ : w₁ m.castSucc < w₁ m.succ) (hup₂ : w₂ m.succ < w₂ m.castSucc)
    (hcast_eq : w₁ m.castSucc = w₂ m.castSucc) (hsub_eq : ∀ x y : Fin W,
      firstAppear w₁ y ≤ m.val → inSubtree w₁ x y = inSubtree w₂ x y) : False := by
  obtain ⟨r, hm₁_mem, hxpos, hfa_le, hsub_m⟩ := segTarget_of_downward hN hW hw₁ hk₁ hm₁ hdown₁
  let xstar : Fin W := segTarget hN hW w₁ hk₁ r
  have hxstar2 : segTarget hN hW w₂ hk₂ r = xstar := (hseg_eq r).symm
  have hd₂_ne : (segDownSteps hN w₂ hk₂ r).Nonempty := by_contra fun hempty ↦ by
    have h0 : segTarget hN hW w₂ hk₂ r = ⟨0, hW⟩ := by simp [segTarget, hempty]
    rw [hseg_eq r, h0] at hxpos; simp at hxpos
  let m₂star : Fin N := (segDownSteps hN w₂ hk₂ r).max' hd₂_ne
  obtain ⟨_, hm₂F2, hm₂_gt, _, hm₂_down⟩ :=
    Finset.mem_filter.mp (Finset.max'_mem (segDownSteps hN w₂ hk₂ r) hd₂_ne)
  change w₂ m₂star.castSucc < w₂ m₂star.succ at hm₂_down
  have hm₂_succ : w₂ m₂star.succ = xstar := by rw [← hxstar2]; simp [segTarget, hd₂_ne, m₂star]
  obtain ⟨_, _, hm₁_gt, hm₁_lt, _⟩ := Finset.mem_filter.mp hm₁_mem
  rcases secondSet_dichotomy hN hW hw₁ hm₁ with ⟨hy₁pos, hy₁par, _, _, _⟩ | ⟨_, _, hlt, _, _⟩
  · have hsub2_u : inSubtree w₂ (w₁ m.castSucc) xstar = true := by
      rw [← hsub_eq (w₁ m.castSucc) xstar (hfa_le.trans hm₁_gt.le), hy₁par]
      exact inSubtree_parent_of_inSubtree hW hw₁ hy₁pos hsub_m
    have hu_lt_xstar : w₁ m.castSucc < xstar := lt_of_lt_of_le
      (by rw [hy₁par]; exact parentFn_lt hW hw₁ hy₁pos) (le_of_inSubtree hW hw₁ hsub_m)
    have hne_m : m₂star ≠ m := fun heq ↦ absurd hup₂ (heq ▸ hm₂_down).asymm
    rcases lt_or_gt_of_ne (fun h ↦ hne_m (Fin.ext h)) with hlt_m | hgt_m
    · have htrap := subtree_trap_secondSet hN hW hw₂ hm₂F2 hm₂_down (b := m.castSucc)
        (by simp only [Fin.val_castSucc]; exact hlt_m) fun q h1 h2 ↦
          notMem_stepSet_in_seg hN w₂ hk₂ r (hm₂_gt.trans h1)
            (by rw [Fin.val_castSucc] at h2; rw [← segNextS_eq hN ht_eq r]; exact h2.trans hm₁_lt)
      rw [hm₂_succ, ← hcast_eq] at htrap; exact hu_lt_xstar.not_ge (le_of_inSubtree hW hw₂ htrap)
    · have hnot := not_inSubtree_after_upward hN hW hw₂ hm₂ hup₂ (b := m₂star.succ)
        (by simp only [Fin.val_succ]; omega) fun q h1 h2 ↦ notMem_stepSet_in_seg hN w₂ hk₂ r
          (ht_eq r ▸ hm₁_gt.trans h1) (by simp only [Fin.val_succ] at h2; omega)
      rw [hm₂_succ, ← hcast_eq, hsub2_u] at hnot; exact Bool.false_ne_true hnot.symm
  · exact absurd hdown₁ hlt.asymm

private lemma apply_firstAppear_surj {N W : ℕ} {w : Fin (N + 1) → Fin W}
    (hw : IsCanonicalWeakWignerWord w) (y : Fin W) :
    w ⟨firstAppear w y, firstAppear_lt_of_mem ((mem_wordSupport_iff w y).mpr (hw.surjective y))⟩ =
      y := apply_firstAppear ((mem_wordSupport_iff w y).mpr (hw.surjective y))

private lemma prefix_inSubtree_eq {N W : ℕ} (hW : 0 < W) {w₁ w₂ : Fin (N + 1) → Fin W}
    (hw₁ : IsCanonicalWeakWignerWord w₁) (hw₂ : IsCanonicalWeakWignerWord w₂) (sval : ℕ)
    (hprev : ∀ j : Fin (N + 1), j.val ≤ sval → w₁ j = w₂ j) :
    (∀ y : Fin W, firstAppear w₁ y ≤ sval → parentFn w₁ y = parentFn w₂ y) ∧
    (∀ x y : Fin W, firstAppear w₁ y ≤ sval → inSubtree w₁ x y = inSubtree w₂ x y) ∧
    (∀ x y : Fin W, firstAppear w₂ y ≤ sval → inSubtree w₂ x y = inSubtree w₁ x y) := by
  have hfv_eq : ∀ y, firstAppear w₁ y ≤ sval → firstAppear w₂ y = firstAppear w₁ y := fun y hy ↦ by
    have hle1 : firstAppear w₂ y ≤ firstAppear w₁ y :=
      firstAppear_le_of_eq ((hprev _ hy).symm.trans (apply_firstAppear_surj hw₁ y))
    have hle2 : firstAppear w₁ y ≤ firstAppear w₂ y :=
      firstAppear_le_of_eq ((hprev _ (hle1.trans hy)).trans (apply_firstAppear_surj hw₂ y)); omega
  have hpar_eq : ∀ y, firstAppear w₁ y ≤ sval → parentFn w₁ y = parentFn w₂ y := fun y hy ↦ by
    have hfv := hfv_eq y hy
    have h1 := firstAppear_lt_of_mem ((mem_wordSupport_iff w₁ y).mpr (hw₁.surjective y))
    by_cases h0 : firstAppear w₁ y = 0
    · simp [parentFn, hfv, h0]
    · simp only [parentFn, hfv, h1, show 0 < firstAppear w₁ y by omega, and_self, ↓reduceDIte]
      exact hprev ⟨firstAppear w₁ y - 1, by omega⟩ (by dsimp; omega)
  have hsub1 : ∀ x y, firstAppear w₁ y ≤ sval → inSubtree w₁ x y = inSubtree w₂ x y :=
    fun x y hy ↦ by
      suffices ∀ n (z : Fin W), firstAppear w₁ z ≤ sval →
          inSubtreeAux w₁ n x z = inSubtreeAux w₂ n x z from this W y hy
      intro n; induction n with
      | zero => intro _ _; rfl
      | succ n ihn =>
        intro z hz; simp only [inSubtreeAux]; split_ifs with hzx
        · rfl
        · rw [hpar_eq z hz]; by_cases hz0 : z.val = 0
          · rw [show z = ⟨0, hW⟩ from Fin.ext hz0, parentFn_zero hW hw₂]
            exact ihn ⟨0, hW⟩ (by rw [firstAppear_zero_of_isCanonical hW hw₁]; omega)
          · exact ihn (parentFn w₂ z) (by rw [← hpar_eq z hz]; exact (hw₁.strictMono_firstAppear
              (parentFn_lt hW hw₁ (Nat.pos_of_ne_zero hz0))).le.trans hz)
  exact ⟨hpar_eq, hsub1, fun x y hy2 ↦ (hsub1 x y ((firstAppear_le_of_eq
    ((hprev _ hy2).trans (apply_firstAppear_surj hw₂ y))).trans hy2)).symm⟩

private def azEncode {N W : ℕ} (hN : 1 ≤ N) (hW : 1 ≤ W) (hWN : W ≤ N) (w : Fin (N + 1) → Fin W) :
    (Fin N → Bool) × (Fin (N - 2 * (W - 1)) → Fin N × Fin N × Fin N) :=
  (fun m ↦ decide (m ∈ discSet hN w), fun r ↦
    if hw : IsCanonicalWeakWignerWord w then
      let tr := (stepSet hN w).orderEmbOfFin (card_stepSet hN hW hw) r
      let y' := segTarget hN hW w (card_stepSet hN hW hw) r
      (tr, ⟨(w tr.succ).val, lt_of_lt_of_le (w tr.succ).isLt hWN⟩,
        ⟨y'.val, lt_of_lt_of_le y'.isLt hWN⟩)
    else (⟨0, hN⟩, ⟨0, hN⟩, ⟨0, hN⟩))

private lemma azEncode_injOn {N W : ℕ} (hN : 1 ≤ N) (hW : 1 ≤ W) (hWN : W ≤ N)
    (CW : Finset (Fin (N + 1) → Fin W)) (hCW : ∀ w ∈ CW, IsCanonicalWeakWignerWord w) :
    Set.InjOn (azEncode hN hW hWN) ↑CW := by
  intro w₁ hw₁mem w₂ hw₂mem henc; have hw₁ := hCW w₁ hw₁mem; have hw₂ := hCW w₂ hw₂mem
  have hF_eq : discSet hN w₁ = discSet hN w₂ := by
    ext m; simpa [azEncode] using congrFun (congrArg Prod.fst henc) m
  have hk₁ := card_stepSet hN hW hw₁; have hk₂ := card_stepSet hN hW hw₂
  have ht_eq : ∀ r, (stepSet hN w₁).orderEmbOfFin hk₁ r =
      (stepSet hN w₂).orderEmbOfFin hk₂ r := fun r ↦ by
    simpa only [azEncode, dite_eq_left hw₁, dite_eq_left hw₂] using
      congrArg Prod.fst (congrFun (congrArg Prod.snd henc) r)
  have hseg_eq : ∀ r, segTarget hN hW w₁ hk₁ r = segTarget hN hW w₂ hk₂ r := fun r ↦ Fin.ext <| by
    simpa only [azEncode, dite_eq_left hw₁, dite_eq_left hw₂] using
      congrArg (fun p : Fin N × Fin N × Fin N ↦ p.2.2.val) (congrFun (congrArg Prod.snd henc) r)
  have hS_eq : stepSet hN w₁ = stepSet hN w₂ := Finset.coe_injective <| by
    rw [← Finset.range_orderEmbOfFin (stepSet hN w₁) hk₁,
      ← Finset.range_orderEmbOfFin (stepSet hN w₂) hk₂]; congr 1; exact funext ht_eq
  have hF2_eq : secondSet hN w₁ = secondSet hN w₂ := Finset.ext fun m ↦ by
    simp [mem_secondSet_iff_notMem hN hW hw₁, mem_secondSet_iff_notMem hN hW hw₂, hF_eq, hS_eq]
  suffices ∀ m : ℕ, ∀ i : Fin (N + 1), i.val = m → w₁ i = w₂ i by funext i; exact this i.val i rfl
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih => intro i hi; cases m with
    | zero => rw [show i = 0 from Fin.ext hi, apply_zero_of_isCanonical hW hw₁,
        apply_zero_of_isCanonical hW hw₂]
    | succ s_val =>
      have hs_lt : s_val < N := by omega
      let s : Fin N := ⟨s_val, hs_lt⟩
      have hprev : ∀ j : Fin (N + 1), j.val ≤ s.val → w₁ j = w₂ j :=
        fun j hj ↦ ih j.val (by dsimp [s] at hj; omega) j rfl
      obtain ⟨hpar_eq, hsub_eq, hsub_eq_sym⟩ := prefix_inSubtree_eq hW hw₁ hw₂ s.val hprev
      rw [← show s.succ = i from Fin.ext (by simp [s, hi])]; by_cases hsF : s ∈ discSet hN w₁
      · have hdisc_lt : ∀ {u v : Fin (N + 1) → Fin W}, IsCanonicalWeakWignerWord u →
            IsCanonicalWeakWignerWord v → (∀ j : Fin (N + 1), j.val ≤ s.val → u j = v j) →
            firstAppear u (u s.succ) = s.val + 1 → firstAppear v (v s.succ) = s.val + 1 →
            u s.succ < v s.succ → False := fun {u v} _ hv huv hfu hfv hlt ↦ by
          have hlt' : firstAppear v (u s.succ) < s.val + 1 := hfv ▸ hv.strictMono_firstAppear hlt
          have hle : firstAppear u (u s.succ) ≤ firstAppear v (u s.succ) := firstAppear_le_of_eq
            ((huv _ (Nat.lt_succ_iff.mp hlt')).trans (apply_firstAppear_surj hv _)); omega
        have hf1 := ((mem_discSet_iff hN hW hw₁ s).mp hsF).2
        have hf2 := ((mem_discSet_iff hN hW hw₂ s).mp (hF_eq ▸ hsF)).2
        rcases lt_trichotomy (w₁ s.succ) (w₂ s.succ) with hlt | heq | hgt
        · exact False.elim (hdisc_lt hw₁ hw₂ hprev hf1 hf2 hlt)
        · exact heq
        · exact False.elim (hdisc_lt hw₂ hw₁ (fun j hj ↦ (hprev j hj).symm) hf2 hf1 hgt)
      · by_cases hsS : s ∈ stepSet hN w₁
        · rcases (by rw [Finset.range_orderEmbOfFin]; exact hsS :
              s ∈ Set.range ((stepSet hN w₁).orderEmbOfFin hk₁)) with ⟨r, hr⟩
          have hv := congrArg (fun p : Fin N × Fin N × Fin N ↦ p.2.1.val)
            (congrFun (congrArg Prod.snd henc) r)
          simp only [azEncode, dite_eq_left hw₁, dite_eq_left hw₂] at hv
          rw [← ht_eq r, hr] at hv; exact Fin.ext hv
        · have hsF2 := (mem_secondSet_iff_notMem hN hW hw₁ s).mpr ⟨hsF, hsS⟩
          have hsF2' : s ∈ secondSet hN w₂ := hF2_eq ▸ hsF2
          have hcast_eq : w₁ s.castSucc = w₂ s.castSucc :=
            hprev s.castSucc (Fin.val_castSucc s).le
          rcases secondSet_dichotomy hN hW hw₁ hsF2 with
            ⟨hy₁pos, hy₁par, hdown₁, _, _⟩ | ⟨_, hx₁par, hup₁, _, _⟩
          · rcases secondSet_dichotomy hN hW hw₂ hsF2' with
              ⟨hy₂pos, hy₂par, hdown₂, _, _⟩ | ⟨_, _, hup₂, _, _⟩
            · obtain ⟨r, hm₁_mem, _, hfa_le, hsub₁⟩ :=
                segTarget_of_downward hN hW hw₁ hk₁ hsF2 hdown₁
              let xstar := segTarget hN hW w₁ hk₁ r
              obtain ⟨_, _, hm₁_gt, hm₁_lt, _⟩ := Finset.mem_filter.mp hm₁_mem
              have hsub₂ := hseg_eq r ▸ segTarget_inSubtree_of_mem hN hW hw₂ hk₂
                (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsF2', ht_eq r ▸ hm₁_gt,
                  segNextS_eq hN ht_eq r ▸ hm₁_lt, hdown₂⟩)
              have hfa_s : firstAppear w₁ xstar ≤ s.val := hfa_le.trans hm₁_gt.le
              have hsub₂_1 : inSubtree w₁ (w₂ s.succ) xstar = true :=
                hsub_eq (w₂ s.succ) xstar hfa_s ▸ hsub₂
              have hfv_y₂ : firstAppear w₁ (w₂ s.succ) ≤ s.val :=
                (hw₁.strictMono_firstAppear.monotone (le_of_inSubtree hW hw₁ hsub₂_1)).trans hfa_s
              exact unique_child_inSubtree hW hw₁ hy₁pos hy₂pos hy₁par.symm
                (by rw [hpar_eq (w₂ s.succ) hfv_y₂, ← hy₂par, hcast_eq]) hsub₁ hsub₂_1
            · exact False.elim (mixed_down_up_absurd hN hW hw₁ hw₂ hk₁ hk₂ ht_eq hseg_eq
                hsF2 hsF2' hdown₁ hup₂ hcast_eq hsub_eq)
          · rcases secondSet_dichotomy hN hW hw₂ hsF2' with
              ⟨_, _, hdown₂, _, _⟩ | ⟨_, hx₂par, _, _, _⟩
            · exact False.elim (mixed_down_up_absurd hN hW hw₂ hw₁ hk₂ hk₁
                (fun r ↦ (ht_eq r).symm) (fun r ↦ (hseg_eq r).symm)
                hsF2' hsF2 hdown₂ hup₁ hcast_eq.symm hsub_eq_sym)
            · rw [hx₁par, hx₂par, ← hcast_eq]
              exact hpar_eq (w₁ s.castSucc) (firstAppear_le_of_eq (i := s.castSucc) rfl)

/-- **Anderson–Zeitouni canonical weak Wigner word bound (arbitrary subset)**: for `1 ≤ N`,
`1 ≤ W`, and `2 * W - 2 ≤ N`, any finite set `CW` of canonical weak Wigner words in
`Fin (N + 1) → Fin W` has cardinality at most `2 ^ N * N ^ (3 * (N - 2 * (W - 1)))`. -/
theorem card_le_of_isCanonicalWeakWignerWord {N W : ℕ} (hN : 1 ≤ N) (hW : 1 ≤ W)
    (hNW : 2 * W - 2 ≤ N) (CW : Finset (Fin (N + 1) → Fin W))
    (hCW : ∀ w ∈ CW, IsCanonicalWeakWignerWord w) :
    CW.card ≤ 2 ^ N * N ^ (3 * (N - 2 * (W - 1))) := by
  have hcard_le := Finset.card_le_card_of_injOn (azEncode hN hW (by omega))
    (fun _ _ ↦ Finset.mem_univ _) (azEncode_injOn hN hW (by omega) CW hCW)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at hcard_le
  calc CW.card ≤ 2 ^ N * (N * (N * N)) ^ (N - 2 * (W - 1)) := hcard_le
    _ = 2 ^ N * N ^ (3 * (N - 2 * (W - 1))) := by rw [← pow_two, ← pow_succ', ← pow_mul]

/-- **Anderson–Zeitouni canonical weak Wigner word bound (sharp form)**: for `1 ≤ N`, `1 ≤ W`,
and `2 * W - 2 ≤ N`, the number of canonical weak Wigner words in `Fin (N + 1) → Fin W` is at
most `2 ^ N * N ^ (3 * (N - 2 * (W - 1)))`. -/
theorem card_canonicalWeakWignerWord_le_sharp {N W : ℕ} (hN : 1 ≤ N) (hW : 1 ≤ W)
    (hNW : 2 * W - 2 ≤ N) :
    (Finset.univ.filter fun w : Fin (N + 1) → Fin W ↦ IsCanonicalWeakWignerWord w).card ≤
      2 ^ N * N ^ (3 * (N - 2 * (W - 1))) :=
  card_le_of_isCanonicalWeakWignerWord hN hW hNW _ fun _ hw ↦ (Finset.mem_filter.mp hw).2

/-- **Anderson–Zeitouni Proposition 7.9**: for `1 ≤ N`, `1 ≤ W`, and `2 * W - 2 ≤ N`, the
number of canonical weak Wigner words in `Fin (N + 1) → Fin W` is at most
`2 ^ N * N ^ (3 * (N + 2 - 2 * W))`. -/
theorem card_canonicalWeakWignerWord_le {N W : ℕ} (hN : 1 ≤ N) (hW : 1 ≤ W)
    (hNW : 2 * W - 2 ≤ N) :
    (Finset.univ.filter fun w : Fin (N + 1) → Fin W ↦ IsCanonicalWeakWignerWord w).card ≤
      2 ^ N * N ^ (3 * (N + 2 - 2 * W)) :=
  (card_canonicalWeakWignerWord_le_sharp hN hW hNW).trans_eq (by congr 2; omega)

private lemma isCanonical_finCast {N W₁ W₂ : ℕ} (hW : W₁ = W₂) {w : Fin (N + 1) → Fin W₁}
    (hw : IsCanonicalWeakWignerWord w) :
    IsCanonicalWeakWignerWord (fun i ↦ Fin.cast hW (w i)) := by subst hW; exact hw

private lemma weakWignerRel_finCast {N W₁ W₂ : ℕ} (hW : W₁ = W₂) (w : Fin (N + 1) → Fin W₁) :
    WeakWignerRel w (fun i ↦ Fin.cast hW (w i)) := by subst hW; exact weakWignerRel_refl w

/-- Any finite set of `weakWignerSetoid`-equivalence classes of weak Wigner words of weight `W`
and length `N + 1` has cardinality at most `2 ^ N * N ^ (3 * (N - 2 * (W - 1)))`. -/
theorem card_weakWigner_quotient_le_sharp {N W : ℕ} {α : Type*} [DecidableEq α]
    (hN : 1 ≤ N) (hW : 1 ≤ W) (hNW : 2 * W - 2 ≤ N)
    (C : Finset (Quotient (weakWignerSetoid N α))) (hC : ∀ q ∈ C, ∃ w : Fin (N + 1) → α,
      Quotient.mk (weakWignerSetoid N α) w = q ∧ IsWeakWignerWord w ∧ wignerWordWeight w = W) :
    C.card ≤ 2 ^ N * N ^ (3 * (N - 2 * (W - 1))) := by
  classical
  let toCan (q : Quotient (weakWignerSetoid N α)) : Fin (N + 1) → Fin W := if hq : q ∈ C then
    fun i ↦ Fin.cast (hC q hq).choose_spec.2.2 (canonicalWeakWignerWord (hC q hq).choose i)
    else fun _ ↦ ⟨0, hW⟩
  have hrel : ∀ q (hq : q ∈ C), WeakWignerRel (hC q hq).choose (toCan q) := fun q hq ↦ by
    dsimp only [toCan]; rw [dite_eq_left hq]
    exact weakWignerRel_trans (weakWignerRel_canonicalWeakWignerWord _)
      (weakWignerRel_finCast (hC q hq).choose_spec.2.2 _)
  refine (Finset.card_le_card_of_injOn toCan (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by have hqC : q ∈ C := hq; dsimp only [toCan]; rw [dite_eq_left hqC]
         exact isCanonical_finCast (hC q hqC).choose_spec.2.2
           (isCanonicalWeakWignerWord_canonicalWeakWignerWord (hC q hqC).choose_spec.2.1)⟩)
    fun q₁ (hq₁ : q₁ ∈ C) q₂ (hq₂ : q₂ ∈ C) h12 ↦ by
      rw [← (hC q₁ hq₁).choose_spec.1, ← (hC q₂ hq₂).choose_spec.1]; exact Quotient.sound
        (weakWignerRel_trans (hrel q₁ hq₁) (h12 ▸ weakWignerRel_symm (hrel q₂ hq₂)))).trans
    (card_canonicalWeakWignerWord_le_sharp hN hW hNW)

/-- Any finite set of `weakWignerSetoid`-equivalence classes of weak Wigner words of weight `W`
and length `N + 1` has cardinality at most `2 ^ N * N ^ (3 * (N + 2 - 2 * W))`. -/
theorem card_weakWigner_quotient_le {N W : ℕ} {α : Type*} [DecidableEq α]
    (hN : 1 ≤ N) (hW : 1 ≤ W) (hNW : 2 * W - 2 ≤ N)
    (C : Finset (Quotient (weakWignerSetoid N α))) (hC : ∀ q ∈ C, ∃ w : Fin (N + 1) → α,
      Quotient.mk (weakWignerSetoid N α) w = q ∧ IsWeakWignerWord w ∧ wignerWordWeight w = W) :
    C.card ≤ 2 ^ N * N ^ (3 * (N + 2 - 2 * W)) :=
  (card_weakWigner_quotient_le_sharp hN hW hNW C hC).trans_eq (by congr 2; omega)

/-- Over any finite alphabet `α`, the number of equivalence classes of weak Wigner words of
length `N + 1` and weight `W` is at most `2 ^ N * N ^ (3 * (N + 2 - 2 * W))`. -/
theorem card_weakWigner_classes_le {N W : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq (Quotient (weakWignerSetoid N α))]
    (hN : 1 ≤ N) (hW : 1 ≤ W) (hNW : 2 * W - 2 ≤ N) :
    ((Finset.univ.filter fun w : Fin (N + 1) → α ↦
        IsWeakWignerWord w ∧ wignerWordWeight w = W).image
        (Quotient.mk (weakWignerSetoid N α))).card ≤ 2 ^ N * N ^ (3 * (N + 2 - 2 * W)) :=
  card_weakWigner_quotient_le hN hW hNW _ fun q hq ↦ by
    rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩; exact ⟨w, rfl, (Finset.mem_filter.mp hw).2⟩

/-- Specialization of Anderson–Zeitouni Proposition 7.9 to `N = 4 * p` and `W = 2 * p + 1 - Δ`:
for `1 ≤ p` and `Δ ≤ 2 * p`, there are at most `16 ^ p * (4 * p) ^ (6 * Δ)` canonical weak
Wigner words of length `4 * p + 1` and weight `2 * p + 1 - Δ`. -/
theorem card_canonicalWeakWignerWord_four_mul_le {p Δ : ℕ} (hp : 1 ≤ p) (hΔ : Δ ≤ 2 * p) :
    (Finset.univ.filter fun w : Fin (4 * p + 1) → Fin (2 * p + 1 - Δ) ↦
        IsCanonicalWeakWignerWord w).card ≤ 16 ^ p * (4 * p) ^ (6 * Δ) := by
  have h1 := card_canonicalWeakWignerWord_le_sharp (N := 4 * p) (W := 2 * p + 1 - Δ)
    (by omega) (by omega) (by omega)
  rwa [show 3 * (4 * p - 2 * (2 * p + 1 - Δ - 1)) = 6 * Δ by omega,
    show 2 ^ (4 * p) = 16 ^ p by rw [pow_mul]; rfl] at h1

/-- Equivalence-class bound for `N = 4 * p`, `W = 2 * p + 1 - Δ` over any finite alphabet `α`. -/
theorem card_weakWigner_classes_four_mul_le {p Δ : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq (Quotient (weakWignerSetoid (4 * p) α))] (hp : 1 ≤ p) (hΔ : Δ ≤ 2 * p) :
    ((Finset.univ.filter fun w : Fin (4 * p + 1) → α ↦
        IsWeakWignerWord w ∧ wignerWordWeight w = 2 * p + 1 - Δ).image
        (Quotient.mk (weakWignerSetoid (4 * p) α))).card ≤ 16 ^ p * (4 * p) ^ (6 * Δ) :=
  (card_weakWigner_quotient_le_sharp (N := 4 * p) (W := 2 * p + 1 - Δ) (α := α)
    (by omega) (by omega) (by omega) _ fun q hq ↦ by
      rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
      exact ⟨w, rfl, (Finset.mem_filter.mp hw).2⟩).trans_eq
    (by rw [show 3 * (4 * p - 2 * (2 * p + 1 - Δ - 1)) = 6 * Δ by omega,
      show 2 ^ (4 * p) = 16 ^ p by rw [pow_mul]; rfl])

end AndersonZeitouniCounting

/-! ### 4. Non-Vacuity and Self-Loop Witnesses -/

section Witnesses

/-- Non-vacuity witness for `N = 2, W = 2`: `0 → 1 → 0` is a canonical weak Wigner word. -/
theorem isCanonicalWeakWignerWord_two_two :
    IsCanonicalWeakWignerWord (fun i : Fin 3 ↦ if i.val = 1 then (1 : Fin 2) else 0) := by decide

/-- Self-loop witness (`N = 2, W = 1`): `0 → 0 → 0` is canonical even with only self-loops. -/
theorem isCanonicalWeakWignerWord_two_one_selfLoop :
    IsCanonicalWeakWignerWord (fun _ : Fin 3 ↦ (0 : Fin 1)) ∧
      (fun _ : Fin 3 ↦ (0 : Fin 1)) 0 = (fun _ : Fin 3 ↦ (0 : Fin 1)) 1 := by decide

/-- Mixed witness (`N = 4, W = 2`): `0 → 0 → 0 → 1 → 0` combines self-loops and distinct edges. -/
theorem isCanonicalWeakWignerWord_four_two_mixed :
    IsCanonicalWeakWignerWord (fun i : Fin 5 ↦ if i.val = 3 then (1 : Fin 2) else 0) ∧
      (fun i : Fin 5 ↦ if i.val = 3 then (1 : Fin 2) else 0) 0 =
        (fun i : Fin 5 ↦ if i.val = 3 then (1 : Fin 2) else 0) 1 := by decide

end Witnesses

end ProbabilityTheory
