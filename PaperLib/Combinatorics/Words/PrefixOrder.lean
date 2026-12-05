module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Shortlex

import Mathlib.Data.List.Lex

/-!
# Word Prefix Partial Orders, Lexicographic Orders, and Shortlex Comparison

This module develops strict prefixes and finite prefix sets of finite words (`List α`), together
with four canonical comparison orders over an ordered alphabet:

- the **prefix partial order** (`List.PrefixPartialOrder`), generated as the reflexive-transitive
  closure of prefixes $x \sqsubseteq y$ and sibling steps $z a \to z b$ ($a < b$);
- the **lexicographic partial order** (`List.LexPartialOrder`), generated as the
  reflexive-transitive closure of strict prefixes $x \sqsubset y$ and sibling steps $z a \to z b$;
- the **word lexicographic order** (`List.WordLexLe`), the reflexive closure of `List.Lex (· < ·)`;
- the **word levelwise lexicographic (shortlex) order** (`List.WordLevelLexLe`), comparing first by
  word length and then by `List.WordLexLe`.

We prove equivalence of `List.LexPartialOrder` and `List.PrefixPartialOrder`, establish the
normal-form characterization `List.prefixPartialOrder_iff`, verify the order laws (`refl`, `trans`,
`antisymm`, `total`) at their minimal typeclass assumptions (`LT`, `Preorder`, `PartialOrder`,
`LinearOrder`), prove both linear-extension inclusions into `List.WordLexLe` and
`List.WordLevelLexLe`, and provide concrete positive, negative, and strict-separation witnesses on
`List ℕ`.

## Main declarations

- `List.StrictPrefix`, `List.strictPrefix_iff`, `List.StrictPrefix.isPrefix`,
  `List.StrictPrefix.ne`, `List.StrictPrefix.length_lt`,
  `List.strictPrefix_iff_isPrefix_and_length_lt`, `List.StrictPrefix.trans`,
  `List.not_strictPrefix_self`, `List.StrictPrefix.append_left`:
  strict prefix relation on `List α` and its basic API.
- `List.wordPrefixes`, `List.mem_wordPrefixes_iff`, `List.self_mem_wordPrefixes`,
  `List.nil_mem_wordPrefixes`, `List.prefix_append_singleton_iff`, `List.card_wordPrefixes`:
  finite set of prefixes of a word and its exact cardinality $|x| + 1$.
- `List.PrefixPartialStep`, `List.PrefixPartialOrder`, `List.LexPartialStep`,
  `List.LexPartialOrder`, `List.lexPartialOrder_iff_prefixPartialOrder`,
  `List.prefixPartialOrder_iff`: single-step and reflexive-transitive prefix and lexicographic
  partial orders, their equivalence, and normal-form characterization.
- `List.WordLexLe`, `List.WordLevelLexLe`, `List.prefixPartialOrder_imp_wordLexLe`,
  `List.prefixPartialOrder_imp_wordLevelLexLe`: reflexive lexicographic and shortlex orders and
  linear-extension embeddings from `List.PrefixPartialOrder`.
-/

@[expose] public section

namespace List

section StrictPrefix

variable {α β : Type*}

/-- A word `x : List α` is a strict prefix of `y : List α` when `x <+: y` and `x ≠ y`. -/
def StrictPrefix (x y : List α) : Prop := x <+: y ∧ x ≠ y

lemma strictPrefix_def (x y : List α) : StrictPrefix x y = (x <+: y ∧ x ≠ y) := rfl

/-- Logical characterization of `List.StrictPrefix`. -/
@[simp, grind =] lemma strictPrefix_iff {x y : List α} : StrictPrefix x y ↔ x <+: y ∧ x ≠ y :=
  Iff.rfl

/-- Every strict prefix of `y` is a prefix of `y`. -/
lemma StrictPrefix.isPrefix {x y : List α} (h : StrictPrefix x y) : x <+: y := h.1

/-- A strict prefix of `y` is distinct from `y`. -/
lemma StrictPrefix.ne {x y : List α} (h : StrictPrefix x y) : x ≠ y := h.2

/-- Every strict prefix of `y` is strictly shorter than `y`. -/
lemma StrictPrefix.length_lt {x y : List α} (h : StrictPrefix x y) : x.length < y.length :=
  Nat.lt_of_le_of_ne h.1.length_le fun hlen ↦ h.2 (h.1.eq_of_length hlen)

/-- A word `x` is a strict prefix of `y` iff `x <+: y` and `x.length < y.length`. -/
lemma strictPrefix_iff_isPrefix_and_length_lt {x y : List α} :
    StrictPrefix x y ↔ x <+: y ∧ x.length < y.length :=
  ⟨fun h ↦ ⟨h.isPrefix, h.length_lt⟩,
    fun ⟨hp, hlen⟩ ↦ ⟨hp, fun heq ↦ by subst heq; exact Nat.lt_irrefl _ hlen⟩⟩

lemma strictPrefix_iff_exists_cons_append {x y : List α} :
    StrictPrefix x y ↔ ∃ a z, y = x ++ a :: z := by
  constructor
  · rintro ⟨⟨t, rfl⟩, hne⟩
    rcases t with _ | ⟨a, z⟩
    · exact absurd (append_nil x).symm hne
    · exact ⟨a, z, rfl⟩
  · rintro ⟨a, z, rfl⟩
    refine ⟨prefix_append x (a :: z), fun h ↦ ?_⟩
    have hlen := congrArg length h
    simp only [length_append, length_cons] at hlen
    omega

lemma isPrefix_iff_eq_or_strictPrefix {x y : List α} :
    x <+: y ↔ x = y ∨ StrictPrefix x y := by
  by_cases h : x = y <;> simp [h]

/-- Transitivity of `List.StrictPrefix`. -/
lemma StrictPrefix.trans {x y z : List α} (hxy : StrictPrefix x y) (hyz : StrictPrefix y z) :
    StrictPrefix x z :=
  ⟨hxy.isPrefix.trans hyz.isPrefix, fun heq ↦ by
    have hlt := hxy.length_lt.trans hyz.length_lt
    subst heq
    exact Nat.lt_irrefl _ hlt⟩

/-- Irreflexivity of `List.StrictPrefix`. -/
lemma not_strictPrefix_self (x : List α) : ¬ StrictPrefix x x := fun h ↦ h.ne rfl

lemma StrictPrefix.asymm {x y : List α} (hxy : StrictPrefix x y) (hyx : StrictPrefix y x) :
    False :=
  Nat.lt_asymm hxy.length_lt hyx.length_lt

/-- Left concatenation preserves `List.StrictPrefix`. -/
lemma StrictPrefix.append_left {x y : List α} (h : StrictPrefix x y) (z : List α) :
    StrictPrefix (z ++ x) (z ++ y) := by
  rcases h.isPrefix with ⟨w, rfl⟩
  exact ⟨⟨w, append_assoc z x w⟩, fun heq ↦ h.ne (append_cancel_left heq)⟩

lemma StrictPrefix.append_right {x y : List α} (h : StrictPrefix x y) (z : List α) :
    StrictPrefix x (y ++ z) :=
  ⟨h.isPrefix.trans (prefix_append y z), fun heq ↦ by
    have hlt := h.length_lt
    rw [heq, length_append] at hlt
    omega⟩

lemma StrictPrefix.cons (a : α) {x y : List α} (h : StrictPrefix x y) :
    StrictPrefix (a :: x) (a :: y) := h.append_left [a]

lemma strictPrefix_cons_iff {a : α} {x y : List α} :
    StrictPrefix (a :: x) (a :: y) ↔ StrictPrefix x y :=
  ⟨fun ⟨hp, hne⟩ ↦ ⟨(cons_prefix_cons.mp hp).2, fun h ↦ hne (congrArg (a :: ·) h)⟩,
    fun h ↦ h.cons a⟩

lemma strictPrefix_append_left_iff {z x y : List α} :
    StrictPrefix (z ++ x) (z ++ y) ↔ StrictPrefix x y := by
  induction z with
  | nil => simp
  | cons a z ih => simpa only [cons_append, strictPrefix_cons_iff] using ih

lemma strictPrefix_nil_left {x : List α} (hx : x ≠ []) : StrictPrefix [] x := ⟨nil_prefix, hx.symm⟩

lemma not_strictPrefix_nil_right (x : List α) : ¬ StrictPrefix x [] := fun h ↦ by
  have hlt := h.length_lt
  simp only [length_nil] at hlt
  omega

lemma StrictPrefix.isInfix {x y : List α} (h : StrictPrefix x y) : x <:+: y := h.isPrefix.isInfix

lemma StrictPrefix.sublist {x y : List α} (h : StrictPrefix x y) : x <+ y := h.isPrefix.sublist

lemma StrictPrefix.map (f : α → β) {x y : List α} (h : StrictPrefix x y) :
    StrictPrefix (x.map f) (y.map f) :=
  ⟨h.isPrefix.map f, fun heq ↦ by
    have hlen := congrArg length heq
    simp only [length_map] at hlen
    exact h.length_lt.ne hlen⟩

/-- `List.StrictPrefix` is a strict partial order on `List α`. -/
instance instIsStrictOrderStrictPrefix : IsStrictOrder (List α) StrictPrefix where
  irrefl := not_strictPrefix_self
  trans _ _ _ := StrictPrefix.trans

/-- Decidability of `List.StrictPrefix` when `α` has decidable equality. -/
instance instDecidableRelStrictPrefix [DecidableEq α] :
    DecidableRel (StrictPrefix (α := α)) := fun x y ↦
  decidable_of_iff (x = y.take x.length ∧ x.length < y.length) <| by
    rw [strictPrefix_iff_isPrefix_and_length_lt, prefix_iff_eq_take]

/-- Characterization of prefixes of `x ++ [a]` as prefixes of `x` or `x ++ [a]` itself. -/
lemma prefix_append_singleton_iff {x y : List α} {a : α} :
    y <+: x ++ [a] ↔ y <+: x ∨ y = x ++ [a] := by
  constructor
  · intro hy
    rcases Nat.lt_or_eq_of_le hy.length_le with hlt | hlen
    · rw [length_append, length_singleton, Nat.lt_succ_iff] at hlt
      exact Or.inl ((isPrefix_append_of_length hlt).mp hy)
    · exact Or.inr (hy.eq_of_length hlen)
  · rintro (hy | rfl)
    · exact hy.trans (prefix_append x [a])
    · exact prefix_rfl

private lemma snoc_eq_snoc_iff {z₁ z₂ : List α} {a₁ a₂ : α} :
    z₁ ++ [a₁] = z₂ ++ [a₂] ↔ z₁ = z₂ ∧ a₁ = a₂ := by
  constructor
  · intro h
    have hlen := congrArg length h
    simp only [length_append, length_singleton, Nat.add_right_cancel_iff] at hlen
    simpa using append_inj h hlen
  · rintro ⟨rfl, rfl⟩
    rfl

end StrictPrefix

section WordPrefixes

variable {α : Type*} [DecidableEq α]

/-- The finite set of all non-strict prefixes of a word `x : List α`. -/
def wordPrefixes (x : List α) : Finset (List α) := x.inits.toFinset

lemma wordPrefixes_def (x : List α) : wordPrefixes x = x.inits.toFinset := rfl

/-- Membership characterization of `List.wordPrefixes`. -/
@[simp, grind =] lemma mem_wordPrefixes_iff {x y : List α} : y ∈ wordPrefixes x ↔ y <+: x := by
  simp only [wordPrefixes_def, mem_toFinset, mem_inits]

/-- Every word belongs to its own finite prefix set. -/
lemma self_mem_wordPrefixes (x : List α) : x ∈ wordPrefixes x := mem_wordPrefixes_iff.mpr prefix_rfl

/-- The empty word belongs to the prefix set of every word. -/
lemma nil_mem_wordPrefixes (x : List α) : [] ∈ wordPrefixes x :=
  mem_wordPrefixes_iff.mpr nil_prefix

lemma nonempty_wordPrefixes (x : List α) : (wordPrefixes x).Nonempty := ⟨[], nil_mem_wordPrefixes x⟩

@[simp] lemma wordPrefixes_nil : wordPrefixes ([] : List α) = {[]} := by ext y; simp

lemma wordPrefixes_append_singleton (x : List α) (a : α) :
    wordPrefixes (x ++ [a]) = insert (x ++ [a]) (wordPrefixes x) := by
  ext y
  simp only [mem_wordPrefixes_iff, Finset.mem_insert, prefix_append_singleton_iff, or_comm]

/-- A word `x` has exactly `x.length + 1` prefixes. -/
@[simp, grind =] lemma card_wordPrefixes (x : List α) : (wordPrefixes x).card = x.length + 1 := by
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x a ih =>
    have hnot : x ++ [a] ∉ wordPrefixes x := by
      rw [mem_wordPrefixes_iff]
      intro h
      have hlen := h.length_le
      simp only [length_append, length_singleton] at hlen
      omega
    rw [wordPrefixes_append_singleton, Finset.card_insert_of_notMem hnot, ih,
      length_append, length_singleton]

lemma wordPrefixes_subset_iff {x y : List α} : wordPrefixes x ⊆ wordPrefixes y ↔ x <+: y :=
  ⟨fun h ↦ mem_wordPrefixes_iff.mp (h (self_mem_wordPrefixes x)),
    fun hxy _ hz ↦ mem_wordPrefixes_iff.mpr ((mem_wordPrefixes_iff.mp hz).trans hxy)⟩

lemma wordPrefixes_inj {x y : List α} : wordPrefixes x = wordPrefixes y ↔ x = y := by
  refine ⟨fun h ↦ ?_, by rintro rfl; rfl⟩
  have hxy := wordPrefixes_subset_iff.mp h.subset
  have hyx := wordPrefixes_subset_iff.mp h.symm.subset
  exact hxy.eq_of_length (le_antisymm hxy.length_le hyx.length_le)

end WordPrefixes

section WordOrderDefs

variable {α : Type*} [LT α]

/-- One-step relation generating the prefix partial order: either `x <+: y` or `x = z ++ [a]` and
`y = z ++ [b]` with `a < b`. -/
def PrefixPartialStep (x y : List α) : Prop :=
  x <+: y ∨ ∃ z a b, a < b ∧ x = z ++ [a] ∧ y = z ++ [b]

lemma prefixPartialStep_def (x y : List α) :
    PrefixPartialStep x y = (x <+: y ∨ ∃ z a b, a < b ∧ x = z ++ [a] ∧ y = z ++ [b]) := rfl

@[simp, grind =] lemma prefixPartialStep_iff {x y : List α} :
    PrefixPartialStep x y ↔ x <+: y ∨ ∃ z a b, a < b ∧ x = z ++ [a] ∧ y = z ++ [b] := Iff.rfl

lemma PrefixPartialStep.of_isPrefix {x y : List α} (h : x <+: y) : PrefixPartialStep x y := Or.inl h

lemma PrefixPartialStep.snoc_of_lt (z : List α) {a b : α} (hab : a < b) :
    PrefixPartialStep (z ++ [a]) (z ++ [b]) := Or.inr ⟨z, a, b, hab, rfl, rfl⟩

lemma PrefixPartialStep.refl (x : List α) : PrefixPartialStep x x := Or.inl prefix_rfl

lemma PrefixPartialStep.length_le {x y : List α} (h : PrefixPartialStep x y) :
    x.length ≤ y.length := by
  rcases h with hp | ⟨z, a, b, _, rfl, rfl⟩
  · exact hp.length_le
  · simp

lemma PrefixPartialStep.append_left {x y : List α} (h : PrefixPartialStep x y) (z : List α) :
    PrefixPartialStep (z ++ x) (z ++ y) := by
  rcases h with ⟨w, rfl⟩ | ⟨u, a, b, hab, rfl, rfl⟩
  · exact Or.inl ⟨w, append_assoc z x w⟩
  · exact Or.inr ⟨z ++ u, a, b, hab, by simp [append_assoc], by simp [append_assoc]⟩

/-- The prefix partial order on `List α`, defined as the reflexive-transitive closure of
`List.PrefixPartialStep`. -/
def PrefixPartialOrder : List α → List α → Prop := Relation.ReflTransGen PrefixPartialStep

lemma prefixPartialOrder_def (x y : List α) :
    PrefixPartialOrder x y = Relation.ReflTransGen PrefixPartialStep x y := rfl

/-- One-step relation generating the lexicographic partial order: either `StrictPrefix x y` or
`x = z ++ [a]` and `y = z ++ [b]` with `a < b`. -/
def LexPartialStep (x y : List α) : Prop :=
  StrictPrefix x y ∨ ∃ z a b, a < b ∧ x = z ++ [a] ∧ y = z ++ [b]

lemma lexPartialStep_def (x y : List α) :
    LexPartialStep x y = (StrictPrefix x y ∨ ∃ z a b, a < b ∧ x = z ++ [a] ∧ y = z ++ [b]) := rfl

@[simp, grind =] lemma lexPartialStep_iff {x y : List α} :
    LexPartialStep x y ↔ StrictPrefix x y ∨ ∃ z a b, a < b ∧ x = z ++ [a] ∧ y = z ++ [b] :=
  Iff.rfl

lemma LexPartialStep.of_strictPrefix {x y : List α} (h : StrictPrefix x y) :
    LexPartialStep x y := Or.inl h

lemma LexPartialStep.snoc_of_lt (z : List α) {a b : α} (hab : a < b) :
    LexPartialStep (z ++ [a]) (z ++ [b]) := Or.inr ⟨z, a, b, hab, rfl, rfl⟩

lemma LexPartialStep.to_prefixPartialStep {x y : List α} (h : LexPartialStep x y) :
    PrefixPartialStep x y := by
  rcases h with hsp | hsib
  · exact Or.inl hsp.isPrefix
  · exact Or.inr hsib

lemma LexPartialStep.length_le {x y : List α} (h : LexPartialStep x y) : x.length ≤ y.length :=
  h.to_prefixPartialStep.length_le

lemma LexPartialStep.append_left {x y : List α} (h : LexPartialStep x y) (z : List α) :
    LexPartialStep (z ++ x) (z ++ y) := by
  rcases h with hsp | ⟨u, a, b, hab, rfl, rfl⟩
  · exact Or.inl (hsp.append_left z)
  · exact Or.inr ⟨z ++ u, a, b, hab, by simp [append_assoc], by simp [append_assoc]⟩

/-- The lexicographic partial order on `List α`, defined as the reflexive-transitive closure of
`List.LexPartialStep`. -/
def LexPartialOrder : List α → List α → Prop := Relation.ReflTransGen LexPartialStep

lemma lexPartialOrder_def (x y : List α) :
    LexPartialOrder x y = Relation.ReflTransGen LexPartialStep x y := rfl

/-- The reflexive word lexicographic order: `x = y` or `List.Lex (· < ·) x y`. -/
def WordLexLe (x y : List α) : Prop := x = y ∨ List.Lex (· < ·) x y

lemma wordLexLe_def (x y : List α) : WordLexLe x y = (x = y ∨ List.Lex (· < ·) x y) := rfl

@[simp, grind =] lemma wordLexLe_iff {x y : List α} :
    WordLexLe x y ↔ x = y ∨ List.Lex (· < ·) x y := Iff.rfl

/-- The reflexive levelwise lexicographic (shortlex) order: shorter words precede longer words, and
equal-length words are compared by `List.WordLexLe`. -/
def WordLevelLexLe (x y : List α) : Prop :=
  x.length < y.length ∨ (x.length = y.length ∧ WordLexLe x y)

lemma wordLevelLexLe_def (x y : List α) :
    WordLevelLexLe x y = (x.length < y.length ∨ (x.length = y.length ∧ WordLexLe x y)) := rfl

@[simp, grind =] lemma wordLevelLexLe_iff {x y : List α} :
    WordLevelLexLe x y ↔ x.length < y.length ∨ (x.length = y.length ∧ WordLexLe x y) := Iff.rfl

lemma wordLevelLexLe_iff_eq_or_shortlex {x y : List α} :
    WordLevelLexLe x y ↔ x = y ∨ List.Shortlex (· < ·) x y := by
  constructor
  · rintro (hlt | ⟨hlen, rfl | hlex⟩)
    · exact Or.inr (Shortlex.of_length_lt hlt)
    · exact Or.inl rfl
    · exact Or.inr (Shortlex.of_lex hlen hlex)
  · rintro (rfl | hslex)
    · exact Or.inr ⟨rfl, Or.inl rfl⟩
    · rcases shortlex_def.mp hslex with hlt | ⟨hlen, hlex⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨hlen, Or.inr hlex⟩

lemma wordLevelLexLe_iff_wordLexLe_of_length_eq {x y : List α} (h : x.length = y.length) :
    WordLevelLexLe x y ↔ WordLexLe x y := by simp [h]

/-- Equivalence of `List.LexPartialOrder` and `List.PrefixPartialOrder` for any `[LT α]`. -/
theorem lexPartialOrder_iff_prefixPartialOrder {x y : List α} :
    LexPartialOrder x y ↔ PrefixPartialOrder x y := by
  constructor
  · exact Relation.ReflTransGen.mono (fun _ _ hs ↦ LexPartialStep.to_prefixPartialStep hs) x y
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      refine Relation.ReflTransGen.trans ih ?_
      rcases hstep with hp | ⟨z, a, b, hab, rfl, rfl⟩
      · rcases isPrefix_iff_eq_or_strictPrefix.mp hp with rfl | hsp
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single (Or.inl hsp)
      · exact Relation.ReflTransGen.single (Or.inr ⟨z, a, b, hab, rfl, rfl⟩)

/-- Every prefix relation `x <+: y` lies in `List.PrefixPartialOrder`. -/
lemma prefixPartialOrder_of_isPrefix {x y : List α} (h : x <+: y) : PrefixPartialOrder x y :=
  Relation.ReflTransGen.single (Or.inl h)

lemma prefixPartialOrder_of_strictPrefix {x y : List α} (h : StrictPrefix x y) :
    PrefixPartialOrder x y := prefixPartialOrder_of_isPrefix h.isPrefix

/-- Sibling inequality `a < b` yields `PrefixPartialOrder (z ++ [a]) (z ++ [b])`. -/
lemma prefixPartialOrder_snoc_of_lt (z : List α) {a b : α} (hab : a < b) :
    PrefixPartialOrder (z ++ [a]) (z ++ [b]) :=
  Relation.ReflTransGen.single (Or.inr ⟨z, a, b, hab, rfl, rfl⟩)

/-- Reflexivity of `List.PrefixPartialOrder`. -/
lemma prefixPartialOrder_refl (x : List α) : PrefixPartialOrder x x := Relation.ReflTransGen.refl

/-- Transitivity of `List.PrefixPartialOrder`. -/
lemma prefixPartialOrder_trans {x y z : List α}
    (hxy : PrefixPartialOrder x y) (hyz : PrefixPartialOrder y z) : PrefixPartialOrder x z :=
  Relation.ReflTransGen.trans hxy hyz

/-- Extending a larger sibling on the right gives
`PrefixPartialOrder (z ++ [a]) (z ++ [b] ++ w)`. -/
lemma prefixPartialOrder_append_right_of_lt (z w : List α) {a b : α} (hab : a < b) :
    PrefixPartialOrder (z ++ [a]) (z ++ [b] ++ w) :=
  prefixPartialOrder_trans (prefixPartialOrder_snoc_of_lt z hab)
    (prefixPartialOrder_of_isPrefix (prefix_append (z ++ [b]) w))

/-- The empty word is below every word in `List.PrefixPartialOrder`. -/
lemma prefixPartialOrder_nil_left (x : List α) : PrefixPartialOrder [] x :=
  prefixPartialOrder_of_isPrefix nil_prefix

/-- `List.PrefixPartialOrder` is non-decreasing in word length. -/
lemma prefixPartialOrder_length_le {x y : List α} (h : PrefixPartialOrder x y) :
    x.length ≤ y.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans hs.length_le

lemma PrefixPartialOrder.append_left {x y : List α} (h : PrefixPartialOrder x y) (z : List α) :
    PrefixPartialOrder (z ++ x) (z ++ y) :=
  Relation.ReflTransGen.lift (z ++ ·) (fun _ _ hs ↦ PrefixPartialStep.append_left hs z) x y h

lemma PrefixPartialOrder.cons (a : α) {x y : List α} (h : PrefixPartialOrder x y) :
    PrefixPartialOrder (a :: x) (a :: y) := h.append_left [a]

lemma PrefixPartialOrder.append_right {x y : List α} (h : PrefixPartialOrder x y) (w : List α) :
    PrefixPartialOrder x (y ++ w) :=
  prefixPartialOrder_trans h (prefixPartialOrder_of_isPrefix (prefix_append y w))

lemma PrefixPartialOrder.map {β : Type*} [LT β] {f : α → β} (hf : ∀ ⦃a b⦄, a < b → f a < f b)
    {x y : List α} (h : PrefixPartialOrder x y) : PrefixPartialOrder (x.map f) (y.map f) := by
  refine Relation.ReflTransGen.lift (List.map f) (fun u v huv ↦ ?_) x y h
  rcases huv with hp | ⟨z, a, b, hab, rfl, rfl⟩
  · exact Or.inl (hp.map f)
  · exact Or.inr ⟨z.map f, f a, f b, hf hab, by simp, by simp⟩

/-- Reflexivity of `List.LexPartialOrder`. -/
lemma lexPartialOrder_refl (x : List α) : LexPartialOrder x x := Relation.ReflTransGen.refl

/-- Transitivity of `List.LexPartialOrder`. -/
lemma lexPartialOrder_trans {x y z : List α}
    (hxy : LexPartialOrder x y) (hyz : LexPartialOrder y z) : LexPartialOrder x z :=
  Relation.ReflTransGen.trans hxy hyz

lemma lexPartialOrder_nil_left (x : List α) : LexPartialOrder [] x :=
  lexPartialOrder_iff_prefixPartialOrder.mpr (prefixPartialOrder_nil_left x)

lemma lexPartialOrder_length_le {x y : List α} (h : LexPartialOrder x y) : x.length ≤ y.length :=
  prefixPartialOrder_length_le (lexPartialOrder_iff_prefixPartialOrder.mp h)

/-- Reflexivity of `List.WordLexLe`. -/
lemma wordLexLe_refl (x : List α) : WordLexLe x x := Or.inl rfl

lemma wordLexLe_nil_left (x : List α) : WordLexLe [] x := by
  cases x with
  | nil => exact Or.inl rfl
  | cons a x => exact Or.inr List.Lex.nil

lemma wordLexLe_of_isPrefix {x y : List α} (h : x <+: y) : WordLexLe x y := by
  rcases isPrefix_iff_eq_or_strictPrefix.mp h with rfl | hsp
  · exact wordLexLe_refl x
  · rcases strictPrefix_iff_exists_cons_append.mp hsp with ⟨a, w, rfl⟩
    exact Or.inr (by simpa using List.Lex.append_left (· < ·) List.Lex.nil x)

lemma WordLexLe.append_left {x y : List α} (h : WordLexLe x y) (z : List α) :
    WordLexLe (z ++ x) (z ++ y) := by
  rcases h with rfl | hlex
  · exact Or.inl rfl
  · exact Or.inr (List.Lex.append_left (· < ·) hlex z)

lemma WordLexLe.append_right {x y : List α} (h : WordLexLe x y) (w : List α) :
    WordLexLe x (y ++ w) := by
  rcases h with rfl | hlex
  · exact wordLexLe_of_isPrefix (prefix_append x w)
  · exact Or.inr (List.Lex.append_right (· < ·) w hlex)

lemma WordLexLe.map {β : Type*} [LT β] {f : α → β} (hf : ∀ ⦃a b⦄, a < b → f a < f b)
    {x y : List α} (h : WordLexLe x y) : WordLexLe (x.map f) (y.map f) := by
  rcases h with rfl | hlex
  · exact Or.inl rfl
  · refine Or.inr ?_
    induction hlex with
    | nil => exact List.Lex.nil
    | cons _ ih => exact List.Lex.cons ih
    | rel hab => exact List.Lex.rel (hf hab)

/-- Reflexivity of `List.WordLevelLexLe`. -/
lemma wordLevelLexLe_refl (x : List α) : WordLevelLexLe x x := Or.inr ⟨rfl, wordLexLe_refl x⟩

lemma wordLevelLexLe_nil_left (x : List α) : WordLevelLexLe [] x := by
  cases x with
  | nil => exact wordLevelLexLe_refl []
  | cons a x => exact Or.inl (by simp)

lemma wordLevelLexLe_length_le {x y : List α} (h : WordLevelLexLe x y) : x.length ≤ y.length := by
  rcases h with hlt | ⟨hlen, _⟩
  · exact hlt.le
  · exact hlen.le

lemma wordLevelLexLe_of_isPrefix {x y : List α} (h : x <+: y) : WordLevelLexLe x y := by
  rcases Nat.lt_or_eq_of_le h.length_le with hlt | hlen
  · exact Or.inl hlt
  · exact Or.inr ⟨hlen, Or.inl (h.eq_of_length hlen)⟩

lemma WordLevelLexLe.append_left {x y : List α} (h : WordLevelLexLe x y) (z : List α) :
    WordLevelLexLe (z ++ x) (z ++ y) := by
  rcases h with hlt | ⟨hlen, hlex⟩
  · exact Or.inl (by simp [hlt])
  · exact Or.inr ⟨by simp [hlen], hlex.append_left z⟩

lemma WordLevelLexLe.append_right {x y : List α} (h : WordLevelLexLe x y) (w : List α) :
    WordLevelLexLe x (y ++ w) := by
  rcases h with hlt | ⟨hlen, hlex⟩
  · exact Or.inl (Nat.lt_of_lt_of_le hlt (by simp))
  · cases w with
    | nil => simpa using Or.inr ⟨hlen, hlex⟩
    | cons a w => exact Or.inl (by rw [hlen, length_append, length_cons]; omega)

lemma WordLevelLexLe.map {β : Type*} [LT β] {f : α → β} (hf : ∀ ⦃a b⦄, a < b → f a < f b)
    {x y : List α} (h : WordLevelLexLe x y) : WordLevelLexLe (x.map f) (y.map f) := by
  rcases h with hlt | ⟨hlen, hlex⟩
  · exact Or.inl (by simpa using hlt)
  · exact Or.inr ⟨by simpa using hlen, hlex.map hf⟩

end WordOrderDefs

section WordOrderPreorder

variable {α : Type*} [Preorder α]

private lemma lex_lt_trans {x y z : List α}
    (hxy : List.Lex (· < ·) x y) (hyz : List.Lex (· < ·) y z) : List.Lex (· < ·) x z := by
  induction hxy generalizing z with
  | nil => cases hyz with | rel _ => exact List.Lex.nil | cons _ => exact List.Lex.nil
  | rel hab =>
    cases hyz with
    | rel hbc => exact List.Lex.rel (lt_trans hab hbc)
    | cons _ => exact List.Lex.rel hab
  | cons _ ih =>
    cases hyz with
    | rel hbc => exact List.Lex.rel hbc
    | cons hyz' => exact List.Lex.cons (ih hyz')

private lemma not_isPrefix_of_snoc_lt {x y z w : List α} {a b : α}
    (hab : a < b) (hp : y <+: x) (hx : x = z ++ [a]) (hy : y = z ++ [b] ++ w) : False := by
  have hlen_y : y.length ≤ x.length := hp.length_le
  have h1 : x.length = z.length + 1 := by rw [hx, length_append, length_singleton]
  have h2 : y.length = z.length + 1 + w.length := by
    rw [hy, length_append, length_append, length_singleton]
  have hw : w = [] := length_eq_zero_iff.mp (by omega)
  have heq : y = x := hp.eq_of_length (by omega)
  rw [heq, hx, hw, append_nil] at hy
  exact lt_irrefl b ((snoc_eq_snoc_iff.mp hy).2 ▸ hab)

/-- Normal-form characterization of `List.PrefixPartialOrder` over any `[Preorder α]`:
either `x <+: y` or `x = z ++ [a]` and `y = z ++ [b] ++ w` for some `a < b`. -/
theorem prefixPartialOrder_iff {x y : List α} :
    PrefixPartialOrder x y ↔
      x <+: y ∨ ∃ z w a b, a < b ∧ x = z ++ [a] ∧ y = z ++ [b] ++ w := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl prefix_rfl
    | @tail y u _ hstep ih =>
      rcases ih with hxy_pref | ⟨z, w, a, b, hab, hx_eq, hy_eq⟩
      · rcases hstep with hyu_pref | ⟨z', c, d, hcd, hy_eq', hu_eq⟩
        · exact Or.inl (hxy_pref.trans hyu_pref)
        · rw [hy_eq', prefix_append_singleton_iff] at hxy_pref
          rcases hxy_pref with hx_pref_z | hx_eq_zc
          · exact Or.inl (hx_pref_z.trans (hu_eq ▸ prefix_append z' [d]))
          · exact Or.inr ⟨z', [], c, d, hcd, hx_eq_zc, by simpa using hu_eq⟩
      · rcases hstep with ⟨v, rfl⟩ | ⟨z', c, d, hcd, hy_eq', hu_eq⟩
        · exact Or.inr ⟨z, w ++ v, a, b, hab, hx_eq, by rw [hy_eq]; simp [append_assoc]⟩
        · induction w using List.reverseRecOn with
          | nil =>
            have hy_eq'' : z ++ [b] = z' ++ [c] := by simpa [hy_eq] using hy_eq'
            obtain ⟨rfl, rfl⟩ := snoc_eq_snoc_iff.mp hy_eq''
            exact Or.inr ⟨z, [], a, d, lt_trans hab hcd, hx_eq, by simpa using hu_eq⟩
          | append_singleton w₀ e _ =>
            have hy_eq'' : (z ++ [b] ++ w₀) ++ [e] = z' ++ [c] := by
              simpa [hy_eq, append_assoc] using hy_eq'
            obtain ⟨hz', rfl⟩ := snoc_eq_snoc_iff.mp hy_eq''
            exact Or.inr ⟨z, w₀ ++ [d], a, b, hab, hx_eq,
              by rw [hu_eq, ← hz']; simp [append_assoc]⟩
  · rintro (hp | ⟨z, w, a, b, hab, rfl, rfl⟩)
    · exact prefixPartialOrder_of_isPrefix hp
    · exact prefixPartialOrder_append_right_of_lt z w hab

lemma prefixPartialOrder_iff_take {x y : List α} :
    PrefixPartialOrder x y ↔
      x <+: y ∨ ∃ (hx : 0 < x.length) (hy : x.length ≤ y.length),
        x.take (x.length - 1) = y.take (x.length - 1) ∧ x[x.length - 1] < y[x.length - 1] := by
  rw [prefixPartialOrder_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨z, w, a, b, hab, rfl, rfl⟩
    refine ⟨by simp, by simp, by simp [take_left'], ?_⟩
    have hlen : (z ++ [a]).length - 1 = z.length := by simp
    simp only [hlen, append_assoc, getElem_append_right (le_refl z.length),
      Nat.sub_self, getElem_cons_zero]
    exact hab
  · rintro ⟨hx, hy, htake, hlt⟩
    refine ⟨x.take (x.length - 1), y.drop x.length, x[x.length - 1], y[x.length - 1], hlt, ?_, ?_⟩
    · have htake_x : x.take (x.length - 1) ++ [x[x.length - 1]] = x := by
        simp [Nat.sub_add_cancel hx]
      exact htake_x.symm
    · have htake_y : y.take (x.length - 1) ++ [y[x.length - 1]] = y.take x.length := by
        simp [Nat.sub_add_cancel hx]
      rw [htake, htake_y, take_append_drop]

/-- Decidability of `List.PrefixPartialOrder` over a preorder with decidable equality and `<`. -/
instance instDecidableRelPrefixPartialOrder [DecidableEq α] [DecidableRel (α := α) (· < ·)] :
    DecidableRel (PrefixPartialOrder (α := α)) := fun x y ↦
  decidable_of_iff (x = y.take x.length ∨ ∃ (hx : 0 < x.length) (hy : x.length ≤ y.length),
      x.take (x.length - 1) = y.take (x.length - 1) ∧
        x[x.length - 1] < y[x.length - 1]) <| by
    rw [prefixPartialOrder_iff_take, ← prefix_iff_eq_take]

lemma prefixPartialOrder_append_left_iff {z x y : List α} :
    PrefixPartialOrder (z ++ x) (z ++ y) ↔ PrefixPartialOrder x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.append_left z⟩
  rcases prefixPartialOrder_iff.mp h with ⟨w, hw⟩ | ⟨u, w, a, b, hab, hzx, hzy⟩
  · refine prefixPartialOrder_of_isPrefix ⟨w, ?_⟩
    exact append_cancel_left ((append_assoc z x w).symm.trans hw)
  · have hzu : z.length ≤ u.length := by
      by_contra hlt
      have hlt' : u.length < z.length := Nat.lt_of_not_ge hlt
      have h1 : (z ++ x)[u.length]? = some z[u.length] := by
        rw [getElem?_append_left hlt', getElem?_eq_getElem hlt']
      have h2 : (z ++ y)[u.length]? = some z[u.length] := by
        rw [getElem?_append_left hlt', getElem?_eq_getElem hlt']
      have h1' : (z ++ x)[u.length]? = some a := by rw [hzx]; simp
      have h2' : (z ++ y)[u.length]? = some b := by rw [hzy, append_assoc]; simp
      have ha : z[u.length] = a := Option.some.inj (h1.symm.trans h1')
      have hb : z[u.length] = b := Option.some.inj (h2.symm.trans h2')
      rw [← ha, ← hb] at hab
      exact lt_irrefl _ hab
    have hzp : z <+: u := by
      have ht := congrArg (List.take z.length) hzx
      rw [take_left, take_append_of_le_length hzu] at ht
      exact ht ▸ take_prefix z.length u
    rcases hzp with ⟨u', rfl⟩
    exact prefixPartialOrder_iff.mpr (Or.inr ⟨u', w, a, b, hab,
      by simpa [append_assoc] using hzx, by simpa [append_assoc] using hzy⟩)

lemma prefixPartialOrder_cons_iff {a : α} {x y : List α} :
    PrefixPartialOrder (a :: x) (a :: y) ↔ PrefixPartialOrder x y :=
  prefixPartialOrder_append_left_iff (z := [a])

/-- Antisymmetry of `List.PrefixPartialOrder` over `[Preorder α]`. -/
theorem prefixPartialOrder_antisymm {x y : List α}
    (hxy : PrefixPartialOrder x y) (hyx : PrefixPartialOrder y x) : x = y := by
  rcases prefixPartialOrder_iff.mp hxy with hp₁ | ⟨z₁, w₁, a₁, b₁, hab₁, hx₁, hy₁⟩
  · rcases prefixPartialOrder_iff.mp hyx with hp₂ | ⟨z₂, w₂, a₂, b₂, hab₂, hy₂, hx₂⟩
    · exact hp₁.eq_of_length (le_antisymm hp₁.length_le hp₂.length_le)
    · exact absurd (not_isPrefix_of_snoc_lt hab₂ hp₁ hy₂ hx₂) id
  · rcases prefixPartialOrder_iff.mp hyx with hp₂ | ⟨z₂, w₂, a₂, b₂, hab₂, hy₂, hx₂⟩
    · exact absurd (not_isPrefix_of_snoc_lt hab₁ hp₂ hx₁ hy₁) id
    · have hlen_x : x.length = z₁.length + 1 := by rw [hx₁, length_append, length_singleton]
      have hlen_y : y.length = z₁.length + 1 + w₁.length := by
        rw [hy₁, length_append, length_append, length_singleton]
      have hlen_y2 : y.length = z₂.length + 1 := by rw [hy₂, length_append, length_singleton]
      have hlen_x2 : x.length = z₂.length + 1 + w₂.length := by
        rw [hx₂, length_append, length_append, length_singleton]
      have hw₁ : w₁ = [] := length_eq_zero_iff.mp (by omega)
      have hw₂ : w₂ = [] := length_eq_zero_iff.mp (by omega)
      rw [hw₁, append_nil] at hy₁
      rw [hw₂, append_nil] at hx₂
      obtain ⟨rfl, rfl⟩ := snoc_eq_snoc_iff.mp (hx₁.symm.trans hx₂)
      obtain ⟨_, rfl⟩ := snoc_eq_snoc_iff.mp (hy₁.symm.trans hy₂)
      exact absurd (lt_trans hab₁ hab₂) (lt_irrefl a₁)

/-- `List.PrefixPartialOrder` is a partial order over `[Preorder α]`. -/
instance instIsPartialOrderPrefixPartialOrder : IsPartialOrder (List α) PrefixPartialOrder where
  refl := prefixPartialOrder_refl
  trans _ _ _ := prefixPartialOrder_trans
  antisymm _ _ := prefixPartialOrder_antisymm

/-- Antisymmetry of `List.LexPartialOrder` over `[Preorder α]`. -/
theorem lexPartialOrder_antisymm {x y : List α}
    (hxy : LexPartialOrder x y) (hyx : LexPartialOrder y x) : x = y :=
  prefixPartialOrder_antisymm
    (lexPartialOrder_iff_prefixPartialOrder.mp hxy)
    (lexPartialOrder_iff_prefixPartialOrder.mp hyx)

/-- `List.LexPartialOrder` is a partial order over `[Preorder α]`. -/
instance instIsPartialOrderLexPartialOrder : IsPartialOrder (List α) LexPartialOrder where
  refl := lexPartialOrder_refl
  trans _ _ _ := lexPartialOrder_trans
  antisymm _ _ := lexPartialOrder_antisymm

/-- Transitivity of `List.WordLexLe` over `[Preorder α]`. -/
theorem wordLexLe_trans {x y z : List α}
    (hxy : WordLexLe x y) (hyz : WordLexLe y z) : WordLexLe x z := by
  rcases hxy with rfl | hxy'
  · exact hyz
  · rcases hyz with rfl | hyz'
    · exact Or.inr hxy'
    · exact Or.inr (lex_lt_trans hxy' hyz')

/-- Antisymmetry of `List.WordLexLe` over `[Preorder α]`. -/
theorem wordLexLe_antisymm {x y : List α}
    (hxy : WordLexLe x y) (hyx : WordLexLe y x) : x = y := by
  rcases hxy with rfl | hxy'
  · rfl
  · rcases hyx with rfl | hyx'
    · rfl
    · exact absurd hxy' (asymm hyx')

/-- `List.WordLexLe` is a partial order over `[Preorder α]`. -/
instance instIsPartialOrderWordLexLe : IsPartialOrder (List α) WordLexLe where
  refl := wordLexLe_refl
  trans _ _ _ := wordLexLe_trans
  antisymm _ _ := wordLexLe_antisymm

lemma wordLexLe_cons_iff {a : α} {x y : List α} :
    WordLexLe (a :: x) (a :: y) ↔ WordLexLe x y := by simp [wordLexLe_iff, List.lex_cons_iff]

lemma wordLexLe_append_left_iff {z x y : List α} :
    WordLexLe (z ++ x) (z ++ y) ↔ WordLexLe x y := by
  induction z with
  | nil => simp
  | cons a z ih => simpa only [cons_append, wordLexLe_cons_iff] using ih

/-- Transitivity of `List.WordLevelLexLe` over `[Preorder α]`. -/
theorem wordLevelLexLe_trans {x y z : List α}
    (hxy : WordLevelLexLe x y) (hyz : WordLevelLexLe y z) : WordLevelLexLe x z := by
  rcases hxy with hlt₁ | ⟨hlen₁, hlex₁⟩
  · exact Or.inl (Nat.lt_of_lt_of_le hlt₁ (wordLevelLexLe_length_le hyz))
  · rcases hyz with hlt₂ | ⟨hlen₂, hlex₂⟩
    · exact Or.inl (hlen₁ ▸ hlt₂)
    · exact Or.inr ⟨hlen₁.trans hlen₂, wordLexLe_trans hlex₁ hlex₂⟩

/-- Antisymmetry of `List.WordLevelLexLe` over `[Preorder α]`. -/
theorem wordLevelLexLe_antisymm {x y : List α}
    (hxy : WordLevelLexLe x y) (hyx : WordLevelLexLe y x) : x = y := by
  have hlen : x.length = y.length :=
    le_antisymm (wordLevelLexLe_length_le hxy) (wordLevelLexLe_length_le hyx)
  exact wordLexLe_antisymm
    ((wordLevelLexLe_iff_wordLexLe_of_length_eq hlen).mp hxy)
    ((wordLevelLexLe_iff_wordLexLe_of_length_eq hlen.symm).mp hyx)

/-- `List.WordLevelLexLe` is a partial order over `[Preorder α]`. -/
instance instIsPartialOrderWordLevelLexLe : IsPartialOrder (List α) WordLevelLexLe where
  refl := wordLevelLexLe_refl
  trans _ _ _ := wordLevelLexLe_trans
  antisymm _ _ := wordLevelLexLe_antisymm

lemma wordLevelLexLe_cons_iff {a : α} {x y : List α} :
    WordLevelLexLe (a :: x) (a :: y) ↔ WordLevelLexLe x y := by
  rw [wordLevelLexLe_iff, wordLevelLexLe_iff, length_cons, length_cons,
    Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff, wordLexLe_cons_iff]

lemma wordLevelLexLe_append_left_iff {z x y : List α} :
    WordLevelLexLe (z ++ x) (z ++ y) ↔ WordLevelLexLe x y := by
  induction z with
  | nil => simp
  | cons a z ih => simpa only [cons_append, wordLevelLexLe_cons_iff] using ih

/-- `List.WordLexLe` is a linear extension of `List.PrefixPartialOrder` over `[Preorder α]`. -/
theorem prefixPartialOrder_imp_wordLexLe {x y : List α} (h : PrefixPartialOrder x y) :
    WordLexLe x y := by
  induction h with
  | refl => exact wordLexLe_refl x
  | tail _ hstep ih =>
    refine wordLexLe_trans ih ?_
    rcases hstep with hp | ⟨z, a, b, hab, rfl, rfl⟩
    · exact wordLexLe_of_isPrefix hp
    · exact Or.inr (List.Lex.append_left (· < ·) (List.Lex.rel hab) z)

/-- `List.WordLevelLexLe` is a linear extension of `List.PrefixPartialOrder` over
`[Preorder α]`. -/
theorem prefixPartialOrder_imp_wordLevelLexLe {x y : List α} (h : PrefixPartialOrder x y) :
    WordLevelLexLe x y := by
  rcases Nat.lt_or_eq_of_le (prefixPartialOrder_length_le h) with hlt | hlen
  · exact Or.inl hlt
  · exact Or.inr ⟨hlen, prefixPartialOrder_imp_wordLexLe h⟩

end WordOrderPreorder

section WordOrderPartialOrder

variable {α : Type*} [PartialOrder α]

/-- Weak sibling inequality `a ≤ b` yields `PrefixPartialOrder (z ++ [a]) (z ++ [b])`. -/
theorem prefixPartialOrder_snoc_of_le (z : List α) {a b : α} (hab : a ≤ b) :
    PrefixPartialOrder (z ++ [a]) (z ++ [b]) := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact prefixPartialOrder_refl (z ++ [a])
  · exact prefixPartialOrder_snoc_of_lt z hlt

lemma prefixPartialOrder_append_right_of_le (z w : List α) {a b : α} (hab : a ≤ b) :
    PrefixPartialOrder (z ++ [a]) (z ++ [b] ++ w) :=
  (prefixPartialOrder_snoc_of_le z hab).append_right w

lemma lexPartialOrder_snoc_of_le (z : List α) {a b : α} (hab : a ≤ b) :
    LexPartialOrder (z ++ [a]) (z ++ [b]) :=
  lexPartialOrder_iff_prefixPartialOrder.mpr (prefixPartialOrder_snoc_of_le z hab)

end WordOrderPartialOrder

section WordOrderLinearOrder

variable {α : Type*} [LinearOrder α]

/-- Totality of `List.WordLexLe` over `[LinearOrder α]`. -/
theorem wordLexLe_total (x y : List α) : WordLexLe x y ∨ WordLexLe y x := by
  classical
  by_cases hxy : List.Lex (· < ·) x y
  · exact Or.inl (Or.inr hxy)
  · by_cases hyx : List.Lex (· < ·) y x
    · exact Or.inr (Or.inr hyx)
    · have : Std.Trichotomous (α := α) (· < ·) :=
        ⟨fun _ _ h₁ h₂ ↦ le_antisymm (not_lt.mp h₂) (not_lt.mp h₁)⟩
      exact Or.inl (Or.inl ((List.Lex.trichotomous (· < ·)).trichotomous x y hxy hyx))

/-- `List.WordLexLe` is a total order over `[LinearOrder α]`. -/
instance instIsLinearOrderWordLexLe : IsLinearOrder (List α) WordLexLe where
  total := wordLexLe_total

/-- Totality of `List.WordLevelLexLe` over `[LinearOrder α]`. -/
theorem wordLevelLexLe_total (x y : List α) : WordLevelLexLe x y ∨ WordLevelLexLe y x := by
  rcases lt_trichotomy x.length y.length with hlt | hlen | hgt
  · exact Or.inl (Or.inl hlt)
  · exact (wordLexLe_total x y).imp (fun h ↦ Or.inr ⟨hlen, h⟩) (fun h ↦ Or.inr ⟨hlen.symm, h⟩)
  · exact Or.inr (Or.inl hgt)

/-- `List.WordLevelLexLe` is a total order over `[LinearOrder α]`. -/
instance instIsLinearOrderWordLevelLexLe : IsLinearOrder (List α) WordLevelLexLe where
  total := wordLevelLexLe_total

end WordOrderLinearOrder

section PrefixOrderWitnesses

/-- Positive witness for `List.wordPrefixes`: `[0] ∈ wordPrefixes ([0, 1] : List ℕ)`. -/
theorem mem_wordPrefixes_zero_one_nat : ([0] : List ℕ) ∈ wordPrefixes [0, 1] := by decide

/-- Negative witness for `List.wordPrefixes`: `[1] ∉ wordPrefixes ([0, 1] : List ℕ)`. -/
theorem notMem_wordPrefixes_zero_one_nat : ([1] : List ℕ) ∉ wordPrefixes [0, 1] := by decide

/-- Positive witness for `List.StrictPrefix`: `StrictPrefix ([0] : List ℕ) [0, 1]`. -/
theorem strictPrefix_zero_zeroOne_nat : StrictPrefix ([0] : List ℕ) [0, 1] := by decide

/-- Negative witness for `List.StrictPrefix`: `¬ StrictPrefix ([0] : List ℕ) [0]`. -/
theorem not_strictPrefix_zero_zero_nat : ¬ StrictPrefix ([0] : List ℕ) [0] := by decide

/-- Positive witness for `List.PrefixPartialStep`: `PrefixPartialStep ([0] : List ℕ) [1]`. -/
theorem prefixPartialStep_zero_one_nat : PrefixPartialStep ([0] : List ℕ) [1] :=
  PrefixPartialStep.snoc_of_lt [] (by decide : (0 : ℕ) < 1)

/-- Negative witness for `List.PrefixPartialStep`: `¬ PrefixPartialStep ([0] : List ℕ) [1, 0]`,
showing `PrefixPartialStep` is not transitively closed. -/
theorem not_prefixPartialStep_zero_oneZero_nat : ¬ PrefixPartialStep ([0] : List ℕ) [1, 0] := by
  rintro (⟨_, h⟩ | ⟨z, a, b, _, h1, h2⟩)
  · simp at h
  · have hz : z = [] := by
      have hlen := congrArg length h1
      simp only [length_singleton, length_append] at hlen
      exact length_eq_zero_iff.mp (by omega)
    subst hz
    simp at h2

/-- Positive multi-step witness for `List.PrefixPartialOrder`:
`PrefixPartialOrder ([0] : List ℕ) [1, 0]`. -/
theorem prefixPartialOrder_zero_oneZero_nat : PrefixPartialOrder ([0] : List ℕ) [1, 0] :=
  prefixPartialOrder_append_right_of_lt [] [0] (by decide : (0 : ℕ) < 1)

/-- Negative witness for `List.PrefixPartialOrder`:
`¬ PrefixPartialOrder ([1] : List ℕ) [0, 0]`. -/
theorem not_prefixPartialOrder_one_zeroZero_nat : ¬ PrefixPartialOrder ([1] : List ℕ) [0, 0] := by
  decide

/-- Negative witness for `List.PrefixPartialOrder`:
`¬ PrefixPartialOrder ([0, 0] : List ℕ) [1]`. -/
theorem not_prefixPartialOrder_zeroZero_one_nat : ¬ PrefixPartialOrder ([0, 0] : List ℕ) [1] :=
  fun h ↦ by
    have hlen := prefixPartialOrder_length_le h
    simp at hlen

/-- Positive witness for `List.LexPartialStep`: `LexPartialStep ([0] : List ℕ) [0, 1]`. -/
theorem lexPartialStep_zero_zeroOne_nat : LexPartialStep ([0] : List ℕ) [0, 1] :=
  LexPartialStep.of_strictPrefix strictPrefix_zero_zeroOne_nat

/-- Negative witness for `List.LexPartialStep`: `¬ LexPartialStep ([0] : List ℕ) [0]`. -/
theorem not_lexPartialStep_zero_zero_nat : ¬ LexPartialStep ([0] : List ℕ) [0] := by
  rintro (hsp | ⟨z, a, b, hab, h1, h2⟩)
  · exact not_strictPrefix_self [0] hsp
  · exact lt_irrefl a ((snoc_eq_snoc_iff.mp (h1.symm.trans h2)).2 ▸ hab)

/-- Positive multi-step witness for `List.LexPartialOrder`:
`LexPartialOrder ([0] : List ℕ) [1, 0]`. -/
theorem lexPartialOrder_zero_oneZero_nat : LexPartialOrder ([0] : List ℕ) [1, 0] :=
  lexPartialOrder_iff_prefixPartialOrder.mpr prefixPartialOrder_zero_oneZero_nat

/-- Negative witness for `List.LexPartialOrder`:
`¬ LexPartialOrder ([1] : List ℕ) [0, 0]`. -/
theorem not_lexPartialOrder_one_zeroZero_nat : ¬ LexPartialOrder ([1] : List ℕ) [0, 0] := by
  rw [lexPartialOrder_iff_prefixPartialOrder]
  exact not_prefixPartialOrder_one_zeroZero_nat

/-- Positive witness for `List.WordLexLe`: `WordLexLe ([0, 0] : List ℕ) [1]`. -/
theorem wordLexLe_zeroZero_one_nat : WordLexLe ([0, 0] : List ℕ) [1] :=
  Or.inr (List.Lex.rel (by decide : (0 : ℕ) < 1))

/-- Negative witness for `List.WordLexLe`: `¬ WordLexLe ([1] : List ℕ) [0, 0]`. -/
theorem not_wordLexLe_one_zeroZero_nat : ¬ WordLexLe ([1] : List ℕ) [0, 0] := by
  rintro (h | h)
  · simp at h
  · cases h with | rel hlt => omega

/-- Positive witness for `List.WordLevelLexLe`: `WordLevelLexLe ([1] : List ℕ) [0, 0]`. -/
theorem wordLevelLexLe_one_zeroZero_nat : WordLevelLexLe ([1] : List ℕ) [0, 0] :=
  Or.inl (by decide)

/-- Negative witness for `List.WordLevelLexLe`: `¬ WordLevelLexLe ([0, 0] : List ℕ) [1]`. -/
theorem not_wordLevelLexLe_zeroZero_one_nat : ¬ WordLevelLexLe ([0, 0] : List ℕ) [1] := by
  rintro (hlt | ⟨hlen, _⟩) <;> simp at *

/-- Strict extension witness separating `List.WordLevelLexLe` from `List.PrefixPartialOrder`:
`[1]` precedes `[0, 0]` levelwise, while `¬ PrefixPartialOrder [1] [0, 0]`. -/
theorem wordLevelLexLe_one_zeroZero_and_not_prefixPartialOrder :
    WordLevelLexLe ([1] : List ℕ) [0, 0] ∧ ¬ PrefixPartialOrder ([1] : List ℕ) [0, 0] :=
  ⟨wordLevelLexLe_one_zeroZero_nat, not_prefixPartialOrder_one_zeroZero_nat⟩

/-- Strict separation witness between `List.WordLexLe` and `List.WordLevelLexLe`:
`[0, 0]` precedes `[1]` lexicographically, while `¬ WordLevelLexLe [0, 0] [1]`. -/
theorem wordLexLe_zeroZero_one_and_not_wordLevelLexLe :
    WordLexLe ([0, 0] : List ℕ) [1] ∧ ¬ WordLevelLexLe ([0, 0] : List ℕ) [1] :=
  ⟨wordLexLe_zeroZero_one_nat, not_wordLevelLexLe_zeroZero_one_nat⟩

/-- Strict extension witness separating `List.WordLexLe` from `List.PrefixPartialOrder`:
`[0, 0]` precedes `[1]` lexicographically, while `¬ PrefixPartialOrder [0, 0] [1]`. -/
theorem wordLexLe_zeroZero_one_and_not_prefixPartialOrder :
    WordLexLe ([0, 0] : List ℕ) [1] ∧ ¬ PrefixPartialOrder ([0, 0] : List ℕ) [1] :=
  ⟨wordLexLe_zeroZero_one_nat, not_prefixPartialOrder_zeroZero_one_nat⟩

end PrefixOrderWitnesses

end List
