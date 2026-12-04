module

public import Mathlib.Computability.Language
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Count
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sublists

/-!
# Shuffle Product of Finite Words and Languages

This module develops the shuffle (interleaving) operation on finite words, formal languages, and
finite tuples of words over an arbitrary alphabet under standard Lean axioms.

## Main definitions

* `PaperLib.Language.WordShuffle`: inductive interleaving relation on three words `u`, `v`, `w`.
* `PaperLib.Language.wordShuffle`: the set of all interleavings `u ⊔⊔ v` of two words `u` and `v`.
* `PaperLib.Language.shuffle`: the shuffle product of two formal languages `L₁` and `L₂`.
* `PaperLib.Language.tupleShuffle`: the iterated shuffle of a finite list of words.
* `PaperLib.Language.selectByMask`: the subword selected by matching a Boolean mask.
* `PaperLib.Language.subword`: the subword indexed by a `Finset (Fin w.length)` in increasing order.

## Main results

* `PaperLib.Language.WordShuffle.comm`, `PaperLib.Language.wordShuffle_comm`: commutativity of
  binary word shuffle.
* `PaperLib.Language.wordShuffle_assoc`: associativity of binary word shuffle.
* `PaperLib.Language.mem_wordShuffle_iff_exists_mask`: Boolean-mask partition characterization.
* `PaperLib.Language.mem_wordShuffle_iff_finset_partition`: position-set partition characterization.
* `PaperLib.Language.WordShuffle.length_eq`, `PaperLib.Language.WordShuffle.countP_eq`,
  `PaperLib.Language.WordShuffle.count_eq`: length and letter-occurrence additivity.
* `PaperLib.Language.tupleShuffle_append`, `PaperLib.Language.tupleShuffle_concat`,
  `PaperLib.Language.tupleShuffle_perm`: algebraic laws for iterated tuple shuffle.

## References

* S. Eilenberg, *Automata, Languages, and Machines, Vol. A*, Academic Press, 1974, ISBN
  978-0-12-234001-7.
* J. Sakarovitch, *Elements of Automata Theory*, Cambridge University Press, 2009,
  doi:10.1017/CBO9781139195218.
* M. K. Warmuth and D. Haussler, "On the complexity of iterated shuffle", *Journal of Computer and
  System Sciences* 28(3) (1984), 345--358, doi:10.1016/0022-0000(84)90018-7.

## Tags

formal language, word shuffle, interleaving, iterated shuffle
-/

public section

namespace PaperLib.Language

section WordShuffle

variable {α β : Type*}

/-- `WordShuffle u v w` holds when the word `w` is an interleaving of `u` and `v`. -/
inductive WordShuffle : List α → List α → List α → Prop
  | nil : WordShuffle [] [] []
  | left (a : α) {u v w : List α} : WordShuffle u v w → WordShuffle (a :: u) v (a :: w)
  | right (b : α) {u v w : List α} : WordShuffle u v w → WordShuffle u (b :: v) (b :: w)

/-- The set of all words obtained by interleaving `u` and `v`. -/
def wordShuffle (u v : List α) : Set (List α) :=
  {w | WordShuffle u v w}

/-- The shuffle product of two formal languages `L₁` and `L₂`. -/
def shuffle (L₁ L₂ : _root_.Language α) : _root_.Language α :=
  {w | ∃ u ∈ L₁, ∃ v ∈ L₂, WordShuffle u v w}

/-- The iterated shuffle of a finite tuple (list) of words, defined so that `tupleShuffle [] = {[]}`
and each additional word is interleaved with the shuffle of the remaining words. -/
def tupleShuffle : List (List α) → Set (List α)
  | [] => {[]}
  | u :: U => {w | ∃ v ∈ tupleShuffle U, WordShuffle u v w}

/-- Membership in `wordShuffle u v` is `WordShuffle u v w`. -/
theorem mem_wordShuffle_iff {u v w : List α} : w ∈ wordShuffle u v ↔ WordShuffle u v w :=
  Iff.rfl

/-- Membership in `shuffle L₁ L₂` holds iff `w` interleaves a word of `L₁` and a word of `L₂`. -/
theorem mem_shuffle_iff {L₁ L₂ : _root_.Language α} {w : List α} :
    w ∈ shuffle L₁ L₂ ↔ ∃ u ∈ L₁, ∃ v ∈ L₂, WordShuffle u v w :=
  Iff.rfl

/-- The empty word is a shuffle of two empty words. -/
theorem wordShuffle_nil_nil : WordShuffle ([] : List α) [] [] :=
  WordShuffle.nil

/-- Interleaving the empty word on the left leaves `v` unchanged. -/
theorem WordShuffle.nil_left : ∀ v : List α, WordShuffle [] v v
  | [] => .nil
  | b :: v => .right b (nil_left v)

/-- Interleaving the empty word on the right leaves `u` unchanged. -/
theorem WordShuffle.nil_right : ∀ u : List α, WordShuffle u [] u
  | [] => .nil
  | a :: u => .left a (nil_right u)

@[simp]
theorem wordShuffle_nil_left_iff {v w : List α} : WordShuffle [] v w ↔ w = v := by
  constructor
  · intro h
    generalize hu : ([] : List α) = u at h
    induction h with
    | nil => rfl
    | left _ _ => cases hu
    | right b _ ih => rw [ih hu]
  · intro h
    subst h
    exact WordShuffle.nil_left w

@[simp]
theorem wordShuffle_nil_right_iff {u w : List α} : WordShuffle u [] w ↔ w = u := by
  constructor
  · intro h
    generalize hv : ([] : List α) = v at h
    induction h with
    | nil => rfl
    | left a _ ih => rw [ih hv]
    | right _ _ => cases hv
  · intro h
    subst h
    exact WordShuffle.nil_right w

@[simp]
theorem wordShuffle_nil_target_iff {u v : List α} : WordShuffle u v [] ↔ u = [] ∧ v = [] := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .nil

@[simp]
theorem wordShuffle_set_nil_left (v : List α) : wordShuffle [] v = {v} := by
  ext w
  simp [wordShuffle]

@[simp]
theorem wordShuffle_set_nil_right (u : List α) : wordShuffle u [] = {u} := by
  ext w
  simp [wordShuffle]

/-- Word shuffle is symmetric in its first two arguments. -/
theorem WordShuffle.comm {u v w : List α} (h : WordShuffle u v w) : WordShuffle v u w := by
  induction h with
  | nil => exact .nil
  | left a _ ih => exact .right a ih
  | right b _ ih => exact .left b ih

/-- `wordShuffle` is commutative. -/
theorem wordShuffle_comm (u v : List α) : wordShuffle u v = wordShuffle v u := by
  ext w
  exact ⟨WordShuffle.comm, WordShuffle.comm⟩

/-- Concatenation `u ++ v` is always an interleaving of `u` and `v`. -/
theorem WordShuffle.append (u v : List α) : WordShuffle u v (u ++ v) := by
  induction u with
  | nil => simp
  | cons a u ih => exact .left a ih

/-- `wordShuffle u v` is always nonempty (witnessed by `u ++ v`). -/
theorem wordShuffle_nonempty (u v : List α) : (wordShuffle u v).Nonempty :=
  ⟨u ++ v, WordShuffle.append u v⟩

/-- Concatenating two shuffles yields a shuffle of the concatenations. -/
theorem WordShuffle.append_both {u₁ v₁ w₁ u₂ v₂ w₂ : List α}
    (h₁ : WordShuffle u₁ v₁ w₁) (h₂ : WordShuffle u₂ v₂ w₂) :
    WordShuffle (u₁ ++ u₂) (v₁ ++ v₂) (w₁ ++ w₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | left a _ ih => exact .left a ih
  | right b _ ih => exact .right b ih

/-- Splitting the target word `w₁ ++ w₂` of a shuffle splits both source words accordingly. -/
theorem WordShuffle.of_append_target {u v w₁ w₂ : List α} (h : WordShuffle u v (w₁ ++ w₂)) :
    ∃ u₁ u₂ v₁ v₂, u = u₁ ++ u₂ ∧ v = v₁ ++ v₂ ∧
      WordShuffle u₁ v₁ w₁ ∧ WordShuffle u₂ v₂ w₂ := by
  induction w₁ generalizing u v with
  | nil =>
    exact ⟨[], u, [], v, rfl, rfl, .nil, by simpa using h⟩
  | cons c w₁ ih =>
    cases h with
    | left _ h' =>
      obtain ⟨u₁, u₂, v₁, v₂, rfl, rfl, hw₁, hw₂⟩ := ih h'
      exact ⟨c :: u₁, u₂, v₁, v₂, rfl, rfl, .left c hw₁, hw₂⟩
    | right _ h' =>
      obtain ⟨u₁, u₂, v₁, v₂, rfl, rfl, hw₁, hw₂⟩ := ih h'
      exact ⟨u₁, u₂, c :: v₁, v₂, rfl, rfl, .right c hw₁, hw₂⟩

/-- Left associativity step for `WordShuffle`. -/
theorem WordShuffle.assoc_right {u v t uv w : List α}
    (huv : WordShuffle u v uv) (hw : WordShuffle uv t w) :
    ∃ vt, WordShuffle v t vt ∧ WordShuffle u vt w := by
  induction hw generalizing u v with
  | nil =>
    cases huv
    exact ⟨[], .nil, .nil⟩
  | left a _ ih =>
    cases huv with
    | left _ huv' =>
      obtain ⟨vt, hvt, huw⟩ := ih huv'
      exact ⟨vt, hvt, .left a huw⟩
    | right _ huv' =>
      obtain ⟨vt, hvt, huw⟩ := ih huv'
      exact ⟨a :: vt, .left a hvt, .right a huw⟩
  | right c _ ih =>
    obtain ⟨vt, hvt, huw⟩ := ih huv
    exact ⟨c :: vt, .right c hvt, .right c huw⟩

/-- Right associativity step for `WordShuffle`. -/
theorem WordShuffle.assoc_left {u v t vt w : List α}
    (hvt : WordShuffle v t vt) (hw : WordShuffle u vt w) :
    ∃ uv, WordShuffle u v uv ∧ WordShuffle uv t w := by
  obtain ⟨ut, hut, hvw⟩ := hvt.comm.assoc_right hw.comm
  exact ⟨ut, hut.comm, hvw.comm⟩

/-- Binary word shuffle is associative. -/
theorem wordShuffle_assoc (u v t : List α) :
    {w | ∃ uv ∈ wordShuffle u v, w ∈ wordShuffle uv t} =
      {w | ∃ vt ∈ wordShuffle v t, w ∈ wordShuffle u vt} := by
  ext w
  constructor
  · rintro ⟨uv, huv, hw⟩
    exact huv.assoc_right hw
  · rintro ⟨vt, hvt, hw⟩
    exact hvt.assoc_left hw

/-- The length of an interleaving is the sum of the lengths of its inputs. -/
theorem WordShuffle.length_eq {u v w : List α} (h : WordShuffle u v w) :
    w.length = u.length + v.length := by
  induction h with
  | nil => rfl
  | left _ _ ih => simp [ih, Nat.add_right_comm]
  | right _ _ ih => simp [ih, Nat.add_assoc]

/-- Predicate counts add across an interleaving. -/
theorem WordShuffle.countP_eq (p : α → Bool) {u v w : List α} (h : WordShuffle u v w) :
    w.countP p = u.countP p + v.countP p := by
  induction h with
  | nil => rfl
  | left a _ ih =>
    simp only [List.countP_cons, ih]
    omega
  | right b _ ih =>
    simp only [List.countP_cons, ih]
    omega

/-- Letter occurrence counts add across an interleaving. -/
theorem WordShuffle.count_eq [BEq α] (a : α) {u v w : List α} (h : WordShuffle u v w) :
    w.count a = u.count a + v.count a := by
  simpa only [List.count] using h.countP_eq (· == a)

/-- An interleaved word is a permutation of the concatenation `u ++ v`. -/
theorem WordShuffle.perm_append {u v w : List α} (h : WordShuffle u v w) :
    w.Perm (u ++ v) := by
  induction h with
  | nil => exact List.Perm.nil
  | left a _ ih => exact ih.cons a
  | right b _ ih =>
    exact (ih.cons b).trans List.perm_middle.symm

/-- The left input of a shuffle is a sublist of the output. -/
theorem WordShuffle.sublist_left {u v w : List α} (h : WordShuffle u v w) : u.Sublist w := by
  induction h with
  | nil => exact .slnil
  | left a _ ih => exact .cons_cons a ih
  | right b _ ih => exact .cons b ih

/-- The right input of a shuffle is a sublist of the output. -/
theorem WordShuffle.sublist_right {u v w : List α} (h : WordShuffle u v w) : v.Sublist w :=
  h.comm.sublist_left

/-- Mapping a function over letters preserves `WordShuffle`. -/
theorem WordShuffle.map (f : α → β) {u v w : List α} (h : WordShuffle u v w) :
    WordShuffle (u.map f) (v.map f) (w.map f) := by
  induction h with
  | nil => exact .nil
  | left a _ ih => exact .left (f a) ih
  | right b _ ih => exact .right (f b) ih

/-- Appending a single letter on the left preserves `WordShuffle`. -/
theorem WordShuffle.concat_left (a : α) {u v w : List α} (h : WordShuffle u v w) :
    WordShuffle (u ++ [a]) v (w ++ [a]) := by
  simpa using h.append_both (WordShuffle.nil_right [a])

/-- Appending a single letter on the right preserves `WordShuffle`. -/
theorem WordShuffle.concat_right (b : α) {u v w : List α} (h : WordShuffle u v w) :
    WordShuffle u (v ++ [b]) (w ++ [b]) := by
  simpa using h.append_both (WordShuffle.nil_left [b])

/-- Reversing all three words preserves `WordShuffle`. -/
theorem WordShuffle.reverse {u v w : List α} (h : WordShuffle u v w) :
    WordShuffle u.reverse v.reverse w.reverse := by
  induction h with
  | nil => exact .nil
  | left a _ ih => simpa using ih.concat_left a
  | right b _ ih => simpa using ih.concat_right b

/-- Filtering all three words by a Boolean predicate preserves `WordShuffle`. -/
theorem WordShuffle.filter (p : α → Bool) {u v w : List α} (h : WordShuffle u v w) :
    WordShuffle (u.filter p) (v.filter p) (w.filter p) := by
  induction h with
  | nil => exact .nil
  | left a _ ih =>
    simp only [List.filter_cons]
    split
    · exact .left a ih
    · exact ih
  | right b _ ih =>
    simp only [List.filter_cons]
    split
    · exact .right b ih
    · exact ih

/-- Interleaving two pure powers of the same letter yields only the combined power. -/
theorem wordShuffle_replicate_iff {a : α} {m n : ℕ} {w : List α} :
    WordShuffle (List.replicate m a) (List.replicate n a) w ↔ w = List.replicate (m + n) a := by
  constructor
  · intro h
    apply List.eq_replicate_iff.mpr
    refine ⟨h.length_eq.trans (by simp), fun x hx => ?_⟩
    have hx' : x ∈ List.replicate m a ++ List.replicate n a := h.perm_append.mem_iff.mp hx
    simp only [List.mem_append, List.mem_replicate] at hx'
    rcases hx' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  · rintro rfl
    rw [List.replicate_add]
    exact WordShuffle.append _ _

/-- Selects the letters of `w` at positions where `mask` equals `flag`. -/
def selectByMask : List Bool → Bool → List α → List α
  | b :: bs, flag, x :: xs =>
    if b = flag then x :: selectByMask bs flag xs else selectByMask bs flag xs
  | _, _, _ => []

@[simp]
theorem selectByMask_nil_left (flag : Bool) (w : List α) :
    selectByMask [] flag w = [] := by
  cases w <;> rfl

@[simp]
theorem selectByMask_nil_right (mask : List Bool) (flag : Bool) :
    selectByMask mask flag ([] : List α) = [] := by
  cases mask <;> rfl

@[simp]
theorem selectByMask_cons (b flag : Bool) (bs : List Bool) (x : α) (xs : List α) :
    selectByMask (b :: bs) flag (x :: xs) =
      if b = flag then x :: selectByMask bs flag xs else selectByMask bs flag xs := by
  rfl

/-- Boolean-mask characterization of binary word shuffle. -/
theorem mem_wordShuffle_iff_exists_mask {u v w : List α} :
    w ∈ wordShuffle u v ↔
      ∃ mask : List Bool, mask.length = w.length ∧
        selectByMask mask true w = u ∧ selectByMask mask false w = v := by
  rw [mem_wordShuffle_iff]
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[], rfl, rfl, rfl⟩
    | left a _ ih =>
      obtain ⟨mask, hlen, ht, hf⟩ := ih
      exact ⟨true :: mask, by simp [hlen], by simp [ht], by simp [hf]⟩
    | right b _ ih =>
      obtain ⟨mask, hlen, ht, hf⟩ := ih
      exact ⟨false :: mask, by simp [hlen], by simp [ht], by simp [hf]⟩
  · rintro ⟨mask, hlen, rfl, rfl⟩
    induction w generalizing mask with
    | nil =>
      cases mask with
      | nil => exact .nil
      | cons _ _ => cases hlen
    | cons x xs ih =>
      cases mask with
      | nil => cases hlen
      | cons b bs =>
        have hlen' : bs.length = xs.length := Nat.succ.inj hlen
        cases b
        · simpa using WordShuffle.right x (ih bs hlen')
        · simpa using WordShuffle.left x (ih bs hlen')

/-- The subword of `w` formed by retaining the positions in `P : Finset (Fin w.length)` in
increasing index order. -/
def subword (w : List α) (P : Finset (Fin w.length)) : List α :=
  ((List.finRange w.length).filter (· ∈ P)).map fun i ↦ w[i.val]

@[simp]
theorem subword_empty (w : List α) : subword w ∅ = [] := by
  simp [subword]

@[simp]
theorem subword_univ (w : List α) : subword w Finset.univ = w := by
  simp only [subword, Finset.mem_univ, decide_true, List.filter_true]
  exact List.ext_getElem (by simp) (fun i _ _ => by simp)

private theorem subword_cons_zero (x : α) (xs : List α) (P : Finset (Fin (xs.length + 1)))
    (h0 : (0 : Fin (xs.length + 1)) ∈ P) :
    subword (x :: xs) P = x :: subword xs (Finset.univ.filter fun i ↦ i.succ ∈ P) := by
  simp [subword, List.finRange_succ, h0, List.filter_map, Function.comp_def]

private theorem subword_cons_not_zero (x : α) (xs : List α) (P : Finset (Fin (xs.length + 1)))
    (h0 : (0 : Fin (xs.length + 1)) ∉ P) :
    subword (x :: xs) P = subword xs (Finset.univ.filter fun i ↦ i.succ ∈ P) := by
  simp [subword, List.finRange_succ, h0, List.filter_map, Function.comp_def]

private theorem selectByMask_eq_subword :
    ∀ (w : List α) (mask : List Bool) (h : mask.length = w.length) (flag : Bool),
      selectByMask mask flag w =
        subword w
          (Finset.univ.filter fun i : Fin w.length ↦ mask[i.val]'(by omega) = flag)
  | [], [], _, _ => by simp [subword]
  | x :: xs, b :: bs, h, flag => by
    have h' : bs.length = xs.length := Nat.succ.inj h
    let P : Finset (Fin (xs.length + 1)) :=
      Finset.univ.filter fun i : Fin (xs.length + 1) ↦
        (b :: bs)[i.val]'(by simp only [List.length_cons]; omega) = flag
    have hpre : (Finset.univ.filter fun i : Fin xs.length ↦ i.succ ∈ P) =
        Finset.univ.filter fun i : Fin xs.length ↦ bs[i.val]'(by omega) = flag := by
      ext i
      simp [P]
    by_cases hb : b = flag
    · have h0 : (0 : Fin (xs.length + 1)) ∈ P := by simp [P, hb]
      change selectByMask (b :: bs) flag (x :: xs) = subword (x :: xs) P
      rw [selectByMask_cons, subword_cons_zero x xs P h0, hpre,
        ← selectByMask_eq_subword xs bs h' flag]
      simp [hb]
    · have h0 : (0 : Fin (xs.length + 1)) ∉ P := by simp [P, hb]
      change selectByMask (b :: bs) flag (x :: xs) = subword (x :: xs) P
      rw [selectByMask_cons, subword_cons_not_zero x xs P h0, hpre,
        ← selectByMask_eq_subword xs bs h' flag]
      simp [hb]

/-- Position-partition characterization of `wordShuffle`: `w ∈ wordShuffle u v` iff the positions
`Fin w.length` partition into disjoint sets `P ⊔ Q` with `subword w P = u` and `subword w Q = v`. -/
theorem mem_wordShuffle_iff_finset_partition {u v w : List α} :
    w ∈ wordShuffle u v ↔
      ∃ P Q : Finset (Fin w.length), Disjoint P Q ∧ P ∪ Q = Finset.univ ∧
        subword w P = u ∧ subword w Q = v := by
  rw [mem_wordShuffle_iff_exists_mask]
  constructor
  · rintro ⟨mask, hlen, rfl, rfl⟩
    refine ⟨Finset.univ.filter fun i : Fin w.length ↦ mask[i.val]'(by omega) = true,
      Finset.univ.filter fun i : Fin w.length ↦ mask[i.val]'(by omega) = false,
      ?_, ?_, (selectByMask_eq_subword w mask hlen true).symm,
      (selectByMask_eq_subword w mask hlen false).symm⟩
    · rw [Finset.disjoint_left]
      intro i ht hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht hf
      rw [ht] at hf
      cases hf
    · ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Bool.eq_false_or_eq_true (mask[i.val]'(by omega))
  · rintro ⟨P, Q, hdisj, hunion, rfl, rfl⟩
    let mask : List Bool := (List.finRange w.length).map fun i ↦ decide (i ∈ P)
    have hlen : mask.length = w.length := by simp [mask]
    refine ⟨mask, hlen, ?_, ?_⟩
    · rw [selectByMask_eq_subword w mask hlen true]
      congr 1
      ext i
      simp [mask]
    · rw [selectByMask_eq_subword w mask hlen false]
      congr 1
      ext i
      have hmem : i ∈ P ∪ Q := hunion ▸ Finset.mem_univ i
      have hnot : ¬ (i ∈ P ∧ i ∈ Q) := fun ⟨hp, hq⟩ ↦ Finset.disjoint_left.mp hdisj hp hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mask, List.getElem_map,
        List.getElem_finRange, decide_eq_false_iff_not]
      rw [Finset.mem_union] at hmem
      tauto

/-- Strictly increasing index-embedding characterization of `WordShuffle`: the letters of `u` and
`v` embed at disjoint, complementary, strictly increasing positions of `w`. -/
theorem WordShuffle.exists_strictMono {u v w : List α} (h : WordShuffle u v w) :
    ∃ (f : Fin u.length → Fin w.length) (g : Fin v.length → Fin w.length),
      StrictMono f ∧ StrictMono g ∧
      (∀ i, w[(f i).val] = u[i.val]) ∧ (∀ j, w[(g j).val] = v[j.val]) ∧
      Disjoint (Set.range f) (Set.range g) ∧
      Set.range f ∪ Set.range g = Set.univ := by
  induction h with
  | nil =>
    refine ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0,
      fun i ↦ i.elim0, fun j ↦ j.elim0, by simp, ?_⟩
    ext k
    exact k.elim0
  | @left a u' v' w' _ ih =>
    obtain ⟨f, g, hf, hg, hfw, hgw, hdisj, hunion⟩ := ih
    let f' : Fin (u'.length + 1) → Fin (w'.length + 1) := Fin.cases 0 (fun i ↦ (f i).succ)
    let g' : Fin v'.length → Fin (w'.length + 1) := fun j ↦ (g j).succ
    refine ⟨f', g', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ hlt
      rcases Fin.eq_zero_or_eq_succ i₁ with rfl | ⟨i₁', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ i₂ with rfl | ⟨i₂', rfl⟩
      · exact absurd hlt (lt_irrefl 0)
      · exact Fin.succ_pos _
      · exact absurd hlt (Nat.not_lt_zero _)
      · exact Fin.succ_lt_succ_iff.mpr (hf (Fin.succ_lt_succ_iff.mp hlt))
    · intro j₁ j₂ hlt
      exact Fin.succ_lt_succ_iff.mpr (hg hlt)
    · intro i
      exact i.cases rfl (fun i' ↦ hfw i')
    · intro j
      exact hgw j
    · rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hfg⟩
      refine i.cases ?_ (fun i' hfg' ↦ ?_) hfg
      · exact fun h0 ↦ Fin.succ_ne_zero (g j) h0
      · have hval : (g j).succ = (f i').succ := hfg'
        exact Set.disjoint_left.mp hdisj ⟨i', rfl⟩ ⟨j, Fin.succ_inj.mp hval⟩
    · ext k
      simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      refine k.cases (Or.inl ⟨0, rfl⟩) (fun k' ↦ ?_)
      have hk' : k' ∈ Set.range f ∪ Set.range g := hunion ▸ Set.mem_univ k'
      rcases hk' with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl ⟨i.succ, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
  | @right b u' v' w' _ ih =>
    obtain ⟨f, g, hf, hg, hfw, hgw, hdisj, hunion⟩ := ih
    let f' : Fin u'.length → Fin (w'.length + 1) := fun i ↦ (f i).succ
    let g' : Fin (v'.length + 1) → Fin (w'.length + 1) := Fin.cases 0 (fun j ↦ (g j).succ)
    refine ⟨f', g', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ hlt
      exact Fin.succ_lt_succ_iff.mpr (hf hlt)
    · intro j₁ j₂ hlt
      rcases Fin.eq_zero_or_eq_succ j₁ with rfl | ⟨j₁', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j₂ with rfl | ⟨j₂', rfl⟩
      · exact absurd hlt (lt_irrefl 0)
      · exact Fin.succ_pos _
      · exact absurd hlt (Nat.not_lt_zero _)
      · exact Fin.succ_lt_succ_iff.mpr (hg (Fin.succ_lt_succ_iff.mp hlt))
    · intro i
      exact hfw i
    · intro j
      exact j.cases rfl (fun j' ↦ hgw j')
    · rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hfg⟩
      refine j.cases ?_ (fun j' hfg' ↦ ?_) hfg
      · exact fun h0 ↦ Fin.succ_ne_zero (f i) h0.symm
      · have hval : (g j').succ = (f i).succ := hfg'
        exact Set.disjoint_left.mp hdisj ⟨i, rfl⟩ ⟨j', Fin.succ_inj.mp hval⟩
    · ext k
      simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      refine k.cases (Or.inr ⟨0, rfl⟩) (fun k' ↦ ?_)
      have hk' : k' ∈ Set.range f ∪ Set.range g := hunion ▸ Set.mem_univ k'
      rcases hk' with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨j.succ, rfl⟩

/-- Computable Boolean decision procedure for `WordShuffle`. -/
def wordShuffleBool [DecidableEq α] : List α → List α → List α → Bool
  | [], [], [] => true
  | a :: u, [], c :: w => decide (a = c) && wordShuffleBool u [] w
  | [], b :: v, c :: w => decide (b = c) && wordShuffleBool [] v w
  | a :: u, b :: v, c :: w =>
    (decide (a = c) && wordShuffleBool u (b :: v) w) ||
      (decide (b = c) && wordShuffleBool (a :: u) v w)
  | _, _, _ => false

/-- `wordShuffleBool` decides `WordShuffle`. -/
theorem wordShuffleBool_eq_true_iff [DecidableEq α] :
    ∀ u v w : List α, wordShuffleBool u v w = true ↔ WordShuffle u v w
  | [], [], [] => by simp [wordShuffleBool]
  | [], [], _ :: _ => by simp [wordShuffleBool]
  | _ :: _, [], [] => by simp [wordShuffleBool]
  | [], _ :: _, [] => by simp [wordShuffleBool]
  | _ :: _, _ :: _, [] => by simp [wordShuffleBool]
  | a :: u, [], c :: w => by
    simp only [wordShuffleBool, Bool.and_eq_true, decide_eq_true_eq,
      wordShuffleBool_eq_true_iff u [] w]
    constructor
    · rintro ⟨rfl, h⟩
      exact .left a h
    · intro h
      cases h with
      | left _ h' => exact ⟨rfl, h'⟩
  | [], b :: v, c :: w => by
    simp only [wordShuffleBool, Bool.and_eq_true, decide_eq_true_eq,
      wordShuffleBool_eq_true_iff [] v w]
    constructor
    · rintro ⟨rfl, h⟩
      exact .right b h
    · intro h
      cases h with
      | right _ h' => exact ⟨rfl, h'⟩
  | a :: u, b :: v, c :: w => by
    simp only [wordShuffleBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      wordShuffleBool_eq_true_iff u (b :: v) w, wordShuffleBool_eq_true_iff (a :: u) v w]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact .left a h
      · exact .right b h
    · intro h
      cases h with
      | left _ h' => exact Or.inl ⟨rfl, h'⟩
      | right _ h' => exact Or.inr ⟨rfl, h'⟩

/-- Computable decidability instance for `WordShuffle`. -/
instance instDecidableWordShuffle [DecidableEq α] (u v w : List α) :
    Decidable (WordShuffle u v w) :=
  decidable_of_iff (wordShuffleBool u v w = true) (wordShuffleBool_eq_true_iff u v w)

/-! ### Iterated tuple shuffle -/

@[simp]
theorem tupleShuffle_nil : tupleShuffle ([] : List (List α)) = {[]} := by
  rfl

theorem tupleShuffle_cons (u : List α) (U : List (List α)) :
    tupleShuffle (u :: U) = {w | ∃ v ∈ tupleShuffle U, WordShuffle u v w} := by
  rfl

@[simp]
theorem tupleShuffle_singleton (u : List α) : tupleShuffle [u] = {u} := by
  ext w
  simp [tupleShuffle]

@[simp]
theorem tupleShuffle_cons_nil (U : List (List α)) :
    tupleShuffle ([] :: U) = tupleShuffle U := by
  ext w
  simp [tupleShuffle]

/-- Filtering out empty words does not change `tupleShuffle`. -/
theorem tupleShuffle_filter_ne_nil (U : List (List α)) :
    tupleShuffle (U.filter fun u ↦ !u.isEmpty) = tupleShuffle U := by
  induction U with
  | nil => rfl
  | cons u U ih =>
    cases u with
    | nil => simpa using ih
    | cons a u => simp [tupleShuffle, ih]

/-- Binary word shuffle agrees with `tupleShuffle [u, v]`. -/
theorem tupleShuffle_pair (u v : List α) : tupleShuffle [u, v] = wordShuffle u v := by
  ext w
  simp [tupleShuffle, wordShuffle]

/-- Flattening a tuple of words always produces an element of its `tupleShuffle`. -/
theorem flatten_mem_tupleShuffle : ∀ U : List (List α), U.flatten ∈ tupleShuffle U
  | [] => rfl
  | u :: U => ⟨U.flatten, flatten_mem_tupleShuffle U, WordShuffle.append u U.flatten⟩

/-- `tupleShuffle U` is always nonempty. -/
theorem tupleShuffle_nonempty (U : List (List α)) : (tupleShuffle U).Nonempty :=
  ⟨U.flatten, flatten_mem_tupleShuffle U⟩

/-- `tupleShuffle (U₁ ++ U₂)` interleaves words from `tupleShuffle U₁` and `tupleShuffle U₂`. -/
theorem tupleShuffle_append (U₁ U₂ : List (List α)) :
    tupleShuffle (U₁ ++ U₂) =
      {w | ∃ w₁ ∈ tupleShuffle U₁, ∃ w₂ ∈ tupleShuffle U₂, WordShuffle w₁ w₂ w} := by
  induction U₁ with
  | nil =>
    ext w
    simp [tupleShuffle]
  | cons u U₁ ih =>
    ext w
    simp only [List.cons_append, tupleShuffle_cons, ih, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, ⟨w₁, hw₁, w₂, hw₂, hv⟩, hw⟩
      obtain ⟨uw₁, huw₁, hw'⟩ := hv.assoc_left hw
      exact ⟨uw₁, ⟨w₁, hw₁, huw₁⟩, w₂, hw₂, hw'⟩
    · rintro ⟨uw₁, ⟨w₁, hw₁, huw₁⟩, w₂, hw₂, hw⟩
      obtain ⟨v, hv, hw'⟩ := huw₁.assoc_right hw
      exact ⟨v, ⟨w₁, hw₁, w₂, hw₂, hv⟩, hw'⟩

/-- Right-inductive step: `tupleShuffle (U ++ [u])` interleaves `tupleShuffle U` with `u`. -/
theorem tupleShuffle_concat (U : List (List α)) (u : List α) :
    tupleShuffle (U ++ [u]) = {w | ∃ v ∈ tupleShuffle U, WordShuffle v u w} := by
  ext w
  simp [tupleShuffle_append]

/-- Permuting the list of input strings leaves `tupleShuffle` unchanged. -/
theorem tupleShuffle_perm {U₁ U₂ : List (List α)} (h : U₁.Perm U₂) :
    tupleShuffle U₁ = tupleShuffle U₂ := by
  induction h with
  | nil => rfl
  | cons u _ ih => simp [tupleShuffle, ih]
  | swap u₁ u₂ U =>
    ext w
    simp only [tupleShuffle_cons, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, ⟨t, ht, hv⟩, hw⟩
      obtain ⟨u₂u₁, hu, hw'⟩ := hv.assoc_left hw
      obtain ⟨v', hv', hw''⟩ := hu.comm.assoc_right hw'
      exact ⟨v', ⟨t, ht, hv'⟩, hw''⟩
    · rintro ⟨v, ⟨t, ht, hv⟩, hw⟩
      obtain ⟨u₁u₂, hu, hw'⟩ := hv.assoc_left hw
      obtain ⟨v', hv', hw''⟩ := hu.comm.assoc_right hw'
      exact ⟨v', ⟨t, ht, hv'⟩, hw''⟩
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every word in `tupleShuffle U` is a permutation of `U.flatten`. -/
theorem perm_flatten_of_mem_tupleShuffle {U : List (List α)} {w : List α}
    (h : w ∈ tupleShuffle U) : w.Perm U.flatten := by
  induction U generalizing w with
  | nil =>
    simp only [tupleShuffle_nil, Set.mem_singleton_iff] at h
    subst h
    exact List.Perm.nil
  | cons u U ih =>
    obtain ⟨v, hv, hw⟩ := h
    exact hw.perm_append.trans ((ih hv).append_left u)

/-- Every word in `tupleShuffle U` has length equal to `U.flatten.length`. -/
theorem length_eq_of_mem_tupleShuffle {U : List (List α)} {w : List α}
    (h : w ∈ tupleShuffle U) : w.length = U.flatten.length :=
  (perm_flatten_of_mem_tupleShuffle h).length_eq

/-- Predicate counts on any word in `tupleShuffle U` equal the sum of counts over `U`. -/
theorem countP_eq_of_mem_tupleShuffle (p : α → Bool) {U : List (List α)} {w : List α}
    (h : w ∈ tupleShuffle U) : w.countP p = U.flatten.countP p :=
  (perm_flatten_of_mem_tupleShuffle h).countP_eq p

/-- Letter occurrence counts on any word in `tupleShuffle U` match `U.flatten`. -/
theorem count_eq_of_mem_tupleShuffle [BEq α] (a : α) {U : List (List α)} {w : List α}
    (h : w ∈ tupleShuffle U) : w.count a = U.flatten.count a :=
  (perm_flatten_of_mem_tupleShuffle h).count_eq a

/-- Mapping a function over every string commutes with `tupleShuffle`. -/
theorem mem_tupleShuffle_map {f : α → β} {U : List (List α)} {v : List α}
    (h : v ∈ tupleShuffle U) : v.map f ∈ tupleShuffle (U.map (List.map f)) := by
  induction U generalizing v with
  | nil =>
    simp only [tupleShuffle_nil, Set.mem_singleton_iff] at h
    subst h
    simp
  | cons u U ih =>
    obtain ⟨t, ht, hv⟩ := h
    exact ⟨t.map f, ih ht, hv.map f⟩

/-- Every word in `tupleShuffle (U.map (List.map f))` is the `map f`-image of a word in
`tupleShuffle U`. -/
theorem tupleShuffle_map (f : α → β) (U : List (List α)) :
    tupleShuffle (U.map (List.map f)) = (List.map f) '' tupleShuffle U := by
  induction U with
  | nil => simp
  | cons u U ih =>
    ext w
    simp only [List.map_cons, tupleShuffle_cons, ih, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hw⟩
      have hsub : ∀ (a : List α) (b : List α) (c : List β),
          WordShuffle (a.map f) (b.map f) c → ∃ d, WordShuffle a b d ∧ d.map f = c := by
        intro a b c habc
        generalize ha : a.map f = af at habc
        generalize hb : b.map f = bf at habc
        induction habc generalizing a b with
        | nil =>
          cases a <;> cases b <;> simp at ha hb
          exact ⟨[], .nil, rfl⟩
        | left x _ ih' =>
          cases a with
          | nil => simp at ha
          | cons a₀ a' =>
            simp only [List.map_cons, List.cons.injEq] at ha
            obtain ⟨rfl, rfl⟩ := ha
            obtain ⟨d, hd, rfl⟩ := ih' a' b rfl hb
            exact ⟨a₀ :: d, .left a₀ hd, rfl⟩
        | right y _ ih' =>
          cases b with
          | nil => simp at hb
          | cons b₀ b' =>
            simp only [List.map_cons, List.cons.injEq] at hb
            obtain ⟨rfl, rfl⟩ := hb
            obtain ⟨d, hd, rfl⟩ := ih' a b' ha rfl
            exact ⟨b₀ :: d, .right b₀ hd, rfl⟩
      obtain ⟨d, hd, rfl⟩ := hsub u t w hw
      exact ⟨d, ⟨t, ht, hd⟩, rfl⟩
    · rintro ⟨d, ⟨t, ht, hd⟩, rfl⟩
      exact ⟨t.map f, ⟨t, ht, rfl⟩, hd.map f⟩

/-- Reversing all strings in `U` reverses the words of `tupleShuffle U`. -/
theorem mem_tupleShuffle_reverse_iff {U : List (List α)} {w : List α} :
    w.reverse ∈ tupleShuffle (U.map List.reverse) ↔ w ∈ tupleShuffle U := by
  induction U generalizing w with
  | nil => simp
  | cons u U ih =>
    simp only [List.map_cons, tupleShuffle_cons, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, hw⟩
      refine ⟨v.reverse, ih.mp (by simpa using hv), ?_⟩
      simpa using hw.reverse
    · rintro ⟨v, hv, hw⟩
      exact ⟨v.reverse, ih.mpr hv, hw.reverse⟩

/-- Shuffling a tuple of pure single-letter strings yields only the single merged string. -/
theorem tupleShuffle_of_forall_eq_replicate {a : α} {U : List (List α)}
    (h : ∀ u ∈ U, u = List.replicate u.length a) :
    tupleShuffle U = {List.replicate U.flatten.length a} := by
  induction U with
  | nil => simp
  | cons u U ih =>
    have hu : u = List.replicate u.length a := h u List.mem_cons_self
    have hU : tupleShuffle U = {List.replicate U.flatten.length a} :=
      ih fun v hv ↦ h v (List.mem_cons_of_mem u hv)
    ext w
    simp only [tupleShuffle_cons, hU, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq,
      List.flatten_cons, List.length_append]
    conv_lhs => rw [hu]
    rw [wordShuffle_replicate_iff]

/-- Monotonicity of `shuffle` in both language arguments. -/
@[gcongr]
theorem shuffle_mono {L₁ L₁' L₂ L₂' : _root_.Language α} (h₁ : L₁ ≤ L₁') (h₂ : L₂ ≤ L₂') :
    shuffle L₁ L₂ ≤ shuffle L₁' L₂' := by
  rintro w ⟨u, hu, v, hv, hw⟩
  exact ⟨u, h₁ hu, v, h₂ hv, hw⟩

/-- Commutativity of language shuffle product. -/
theorem shuffle_comm (L₁ L₂ : _root_.Language α) : shuffle L₁ L₂ = shuffle L₂ L₁ := by
  ext w
  exact ⟨fun ⟨u, hu, v, hv, h⟩ ↦ ⟨v, hv, u, hu, h.comm⟩,
    fun ⟨v, hv, u, hu, h⟩ ↦ ⟨u, hu, v, hv, h.comm⟩⟩

/-- Associativity of language shuffle product. -/
theorem shuffle_assoc (L₁ L₂ L₃ : _root_.Language α) :
    shuffle (shuffle L₁ L₂) L₃ = shuffle L₁ (shuffle L₂ L₃) := by
  ext w
  constructor
  · rintro ⟨uv, ⟨u, hu, v, hv, huv⟩, t, ht, hw⟩
    obtain ⟨vt, hvt, huw⟩ := huv.assoc_right hw
    exact ⟨u, hu, vt, ⟨v, hv, t, ht, hvt⟩, huw⟩
  · rintro ⟨u, hu, vt, ⟨v, hv, t, ht, hvt⟩, hw⟩
    obtain ⟨uv, huv, htw⟩ := hvt.assoc_left hw
    exact ⟨uv, ⟨u, hu, v, hv, huv⟩, t, ht, htw⟩

-- Non-vacuity check on a genuine two-letter interleaving.
example : [true, false, true, false] ∈ wordShuffle [true, true] [false, false] :=
  .left true (.right false (.left true (.right false .nil)))

end WordShuffle

end PaperLib.Language
