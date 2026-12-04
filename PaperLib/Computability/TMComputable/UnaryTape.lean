module

public import Mathlib.Data.Finset.Card

/-!
# Unary Tape Coding and Bitwise Complementation

This module develops unary tape encodings and bitwise tape complementation on one-way infinite
binary tapes `ℕ → Bool`:

- Unary tape encoding (`unaryTape`), cell-level truth characterizations (`unaryTape_eq_true_iff`,
  `unaryTape_eq_false_iff`), the blank tape (`unaryTape_zero`), single-cell updates
  (`update_unaryTape_self`, `update_unaryTape_of_lt`, `update_unaryTape_false_self`,
  `update_unaryTape_false_of_le`), and bounded `true`-cell filter and cardinality identities
  (`filter_range_unaryTape_eq`, `card_filter_unaryTape_eq`).
- Strict monotonicity, injectivity, and pointwise order embedding of unary coding
  (`unaryTape_mono`, `unaryTape_strictMono`, `unaryTape_le_iff`, `unaryTape_lt_iff`,
  `unaryTape_injective`, `unaryTape_inj`, `unaryTapeOrderEmbedding`), together with the unary-tape
  predicate (`IsUnaryTape`), unique decoding (`IsUnaryTape.existsUnique`), and nontrivial positive
  and negative witnesses (`nontrivial_tape`, `exists_isUnaryTape`, `exists_not_isUnaryTape`).
- Bitwise tape complementation (`negTape`), agreement with the Boolean algebra complement
  (`negTape_eq_compl`), order reversal (`negTape_le_negTape_iff`), involutivity and injectivity
  (`negTape_negTape`, `negTape_involutive`, `negTape_injective`, `negTape_inj`), interaction with
  cell updates (`negTape_update`), and the bundled permutation (`negTapeEquiv`).

## Main declarations

- `unaryTape`, `unaryTapeOrderEmbedding`: unary tape encoding $\widehat{n} : \mathbb{N} \to
  \mathrm{Bool}$ and its bundled order embedding $\mathbb{N} \hookrightarrow_o
  (\mathbb{N} \to \mathrm{Bool})$.
- `update_unaryTape_self`, `update_unaryTape_false_self`, `filter_range_unaryTape_eq`,
  `card_filter_unaryTape_eq`: cell-update transitions between $\widehat{n}$ and $\widehat{n + 1}$,
  and bounded `true`-cell filter and cardinality identities.
- `IsUnaryTape`, `IsUnaryTape.existsUnique`, `not_isUnaryTape_indicator_one`: unary-tape predicate,
  unique natural-number decoding, and non-unary indicator witness.
- `negTape`, `negTape_eq_compl`, `negTapeEquiv`: bitwise tape complementation, Boolean complement
  bridge, and involutive permutation of `ℕ → Bool`.
-/

@[expose] public section

section UnaryTapeCoding

/-- The unary tape encoding $\widehat{n} : \mathbb{N} \to \mathrm{Bool}$ of a natural number
$n \in \mathbb{N}$, taking value `true` on cells $0, \dots, n - 1$ and `false` on all cells
$i \ge n$. -/
def unaryTape (n : ℕ) : ℕ → Bool :=
  fun i ↦ decide (i < n)

/-- Definitional equality for `unaryTape`. -/
lemma unaryTape_def (n : ℕ) : unaryTape n = fun i ↦ decide (i < n) :=
  rfl

/-- Evaluation of `unaryTape n` at cell index `i`. -/
@[simp, grind =]
lemma unaryTape_apply (n i : ℕ) : unaryTape n i = decide (i < n) :=
  rfl

/-- Cell $i$ of $\widehat{n}$ holds `true` if and only if $i < n$. -/
lemma unaryTape_eq_true_iff {n i : ℕ} : unaryTape n i = true ↔ i < n :=
  decide_eq_true_iff

/-- Cell $i$ of $\widehat{n}$ holds `false` if and only if $n \le i$. -/
lemma unaryTape_eq_false_iff {n i : ℕ} : unaryTape n i = false ↔ n ≤ i := by
  rw [unaryTape_apply, decide_eq_false_iff_not, not_lt]

/-- The unary encoding $\widehat{0}$ of $0$ is the blank (all-`false`) tape. -/
theorem unaryTape_zero : unaryTape 0 = fun _ ↦ false := by
  ext i
  simp

/-- Updating cell $n$ of the unary tape $\widehat{n}$ to `true` yields $\widehat{n + 1}$. -/
@[simp, grind =]
theorem update_unaryTape_self (n : ℕ) :
    Function.update (unaryTape n) n true = unaryTape (n + 1) := by
  ext i
  rcases eq_or_ne i n with rfl | hne
  · simp
  · rw [Function.update_of_ne hne, unaryTape_apply, unaryTape_apply]
    exact decide_eq_decide.mpr ⟨Nat.lt_succ_of_lt,
      fun h ↦ Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne⟩

/-- Updating cell $i < n$ of $\widehat{n}$ to `true` leaves $\widehat{n}$ unchanged. -/
theorem update_unaryTape_of_lt {n i : ℕ} (hi : i < n) :
    Function.update (unaryTape n) i true = unaryTape n := by
  ext j
  rcases eq_or_ne j i with rfl | hne
  · rw [Function.update_self, unaryTape_eq_true_iff.mpr hi]
  · rw [Function.update_of_ne hne]

/-- Updating cell $n$ of the unary tape $\widehat{n + 1}$ to `false` yields $\widehat{n}$. -/
@[simp, grind =]
theorem update_unaryTape_false_self (n : ℕ) :
    Function.update (unaryTape (n + 1)) n false = unaryTape n := by
  ext i
  rcases eq_or_ne i n with rfl | hne
  · simp
  · rw [Function.update_of_ne hne, unaryTape_apply, unaryTape_apply]
    exact decide_eq_decide.mpr ⟨fun h ↦ Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne,
      Nat.lt_succ_of_lt⟩

/-- Updating cell $i \ge n$ of $\widehat{n}$ to `false` leaves $\widehat{n}$ unchanged. -/
theorem update_unaryTape_false_of_le {n i : ℕ} (hi : n ≤ i) :
    Function.update (unaryTape n) i false = unaryTape n := by
  ext j
  rcases eq_or_ne j i with rfl | hne
  · rw [Function.update_self, unaryTape_eq_false_iff.mpr hi]
  · rw [Function.update_of_ne hne]

/-- For every $m \le B$, the subset of cells in $\{0, \dots, B - 1\}$ where $\widehat{m}$ holds
`true` is $\{0, \dots, m - 1\}$. -/
theorem filter_range_unaryTape_eq (m B : ℕ) (hB : m ≤ B) :
    (Finset.range B).filter (fun i ↦ unaryTape m i = true) = Finset.range m := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, unaryTape_eq_true_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h hB, h⟩⟩

/-- For every $m \le B$, the number of `true` cells of $\widehat{m}$ in $\{0, \dots, B - 1\}$
equals $m$. -/
theorem card_filter_unaryTape_eq (m B : ℕ) (hB : m ≤ B) :
    ((Finset.range B).filter (fun i ↦ unaryTape m i = true)).card = m := by
  rw [filter_range_unaryTape_eq m B hB, Finset.card_range]

end UnaryTapeCoding

section UnaryTapeOrderAndPredicate

/-- The unary tape encoding $n \mapsto \widehat{n}$ is monotone with respect to the pointwise
Boolean order on $\mathbb{N} \to \mathrm{Bool}$. -/
theorem unaryTape_mono : Monotone unaryTape := by
  intro m n hmn i
  rw [unaryTape_apply, unaryTape_apply, Bool.le_iff_imp, decide_eq_true_iff, decide_eq_true_iff]
  exact fun hi ↦ lt_of_lt_of_le hi hmn

/-- The unary tape encoding $n \mapsto \widehat{n}$ is strictly monotone with respect to the
pointwise Boolean order on $\mathbb{N} \to \mathrm{Bool}$. -/
theorem unaryTape_strictMono : StrictMono unaryTape := by
  intro m n hmn
  refine lt_of_le_of_ne (unaryTape_mono hmn.le) (fun h ↦ ?_)
  have hm := congrFun h m
  simp [hmn] at hm

/-- Pointwise comparison $\widehat{m} \le \widehat{n}$ holds if and only if $m \le n$. -/
@[simp, grind =]
theorem unaryTape_le_iff {m n : ℕ} : unaryTape m ≤ unaryTape n ↔ m ≤ n :=
  unaryTape_strictMono.le_iff_le

/-- Strict pointwise comparison $\widehat{m} < \widehat{n}$ holds if and only if $m < n$. -/
@[simp, grind =]
theorem unaryTape_lt_iff {m n : ℕ} : unaryTape m < unaryTape n ↔ m < n :=
  unaryTape_strictMono.lt_iff_lt

/-- The unary tape encoding $n \mapsto \widehat{n}$ is injective. -/
theorem unaryTape_injective : Function.Injective unaryTape :=
  unaryTape_strictMono.injective

/-- Two unary tapes $\widehat{m}$ and $\widehat{n}$ are equal if and only if $m = n$. -/
@[simp, grind =]
theorem unaryTape_inj {m n : ℕ} : unaryTape m = unaryTape n ↔ m = n :=
  unaryTape_injective.eq_iff

/-- The unary tape encoding bundled as an order embedding $\mathbb{N} \hookrightarrow_o
(\mathbb{N} \to \mathrm{Bool})$. -/
def unaryTapeOrderEmbedding : ℕ ↪o (ℕ → Bool) :=
  ⟨⟨unaryTape, unaryTape_injective⟩, unaryTape_le_iff⟩

/-- Definitional equality for `unaryTapeOrderEmbedding`. -/
lemma unaryTapeOrderEmbedding_def :
    unaryTapeOrderEmbedding = ⟨⟨unaryTape, unaryTape_injective⟩, unaryTape_le_iff⟩ :=
  rfl

/-- Applying `unaryTapeOrderEmbedding` to $n$ yields `unaryTape n`. -/
@[simp, grind =]
lemma unaryTapeOrderEmbedding_apply (n : ℕ) :
    unaryTapeOrderEmbedding n = unaryTape n :=
  rfl

/-- The binary tape space $\mathbb{N} \to \mathrm{Bool}$ is nontrivial, witnessed by
$\widehat{0} \ne \widehat{1}$. -/
theorem nontrivial_tape : Nontrivial (ℕ → Bool) :=
  ⟨⟨unaryTape 0, unaryTape 1, unaryTape_injective.ne (by decide)⟩⟩

/-- Predicate asserting that a binary tape $T : \mathbb{N} \to \mathrm{Bool}$ is of the form
$\widehat{n}$ for some $n \in \mathbb{N}$. -/
def IsUnaryTape (T : ℕ → Bool) : Prop :=
  ∃ n : ℕ, T = unaryTape n

/-- Definitional equality for `IsUnaryTape`. -/
lemma isUnaryTape_def (T : ℕ → Bool) : IsUnaryTape T = (∃ n : ℕ, T = unaryTape n) :=
  rfl

/-- Unfolding equivalence characterizing `IsUnaryTape T` by $T = \widehat{n}$ for some
$n \in \mathbb{N}$. -/
@[simp, grind =]
lemma isUnaryTape_iff {T : ℕ → Bool} : IsUnaryTape T ↔ ∃ n : ℕ, T = unaryTape n :=
  Iff.rfl

/-- Every encoded tape `unaryTape n` satisfies `IsUnaryTape`. -/
lemma isUnaryTape_unaryTape (n : ℕ) : IsUnaryTape (unaryTape n) :=
  ⟨n, rfl⟩

/-- Every unary tape $T$ is the unary encoding $\widehat{n}$ of a unique natural number
$n \in \mathbb{N}$. -/
theorem IsUnaryTape.existsUnique {T : ℕ → Bool} (h : IsUnaryTape T) :
    ∃! n : ℕ, T = unaryTape n := by
  rcases h with ⟨n, rfl⟩
  exact ⟨n, rfl, fun m hm ↦ unaryTape_injective hm.symm⟩

/-- Negative witness for `IsUnaryTape`: the single-cell indicator tape at index $1$ is not a unary
tape because cell $0$ is `false` while cell $1$ is `true`. -/
theorem not_isUnaryTape_indicator_one : ¬ IsUnaryTape (fun i ↦ decide (i = 1)) := by
  rintro ⟨n, hn⟩
  have h0 := congrFun hn 0
  have h1 := congrFun hn 1
  simp only [unaryTape_apply] at h0 h1
  cases n with
  | zero => simp at h1
  | succ m => simp at h0

/-- Non-vacuity witness: there exists a binary tape satisfying `IsUnaryTape`. -/
theorem exists_isUnaryTape : ∃ T : ℕ → Bool, IsUnaryTape T :=
  ⟨unaryTape 1, isUnaryTape_unaryTape 1⟩

/-- Non-tautology witness: there exists a binary tape not satisfying `IsUnaryTape`. -/
theorem exists_not_isUnaryTape : ∃ T : ℕ → Bool, ¬ IsUnaryTape T :=
  ⟨fun i ↦ decide (i = 1), not_isUnaryTape_indicator_one⟩

end UnaryTapeOrderAndPredicate

section NegTape

/-- Bitwise complementation $\neg T : \mathbb{N} \to \mathrm{Bool}$ of a binary tape $T$, flipping
`false` and `true` at every cell index $i \in \mathbb{N}$. -/
def negTape (T : ℕ → Bool) : ℕ → Bool :=
  fun i ↦ !(T i)

/-- Definitional equality for `negTape`. -/
lemma negTape_def (T : ℕ → Bool) : negTape T = fun i ↦ !(T i) :=
  rfl

/-- Evaluation of `negTape T` at cell index `i`. -/
@[simp, grind =]
lemma negTape_apply (T : ℕ → Bool) (i : ℕ) : negTape T i = !(T i) :=
  rfl

/-- Bitwise tape complementation coincides with the Boolean algebra complement on
$\mathbb{N} \to \mathrm{Bool}$. -/
theorem negTape_eq_compl (T : ℕ → Bool) : negTape T = Tᶜ := by
  ext i
  rw [negTape_apply, Pi.compl_apply]
  cases T i <;> rfl

/-- Bitwise tape complementation reverses the pointwise order on $\mathbb{N} \to \mathrm{Bool}$. -/
@[simp, grind =]
theorem negTape_le_negTape_iff {T₁ T₂ : ℕ → Bool} :
    negTape T₁ ≤ negTape T₂ ↔ T₂ ≤ T₁ := by
  rw [negTape_eq_compl, negTape_eq_compl, compl_le_compl_iff_le]

/-- Applying `negTape` twice returns the original tape. -/
@[simp, grind =]
theorem negTape_negTape (T : ℕ → Bool) : negTape (negTape T) = T := by
  ext i
  simp

/-- Bitwise tape complementation `negTape` is an involution on $\mathbb{N} \to \mathrm{Bool}$. -/
theorem negTape_involutive : Function.Involutive negTape :=
  negTape_negTape

/-- Bitwise tape complementation `negTape` is injective. -/
theorem negTape_injective : Function.Injective negTape :=
  negTape_involutive.injective

/-- Two complemented tapes `negTape T₁` and `negTape T₂` are equal if and only if $T_1 = T_2$. -/
@[simp, grind =]
theorem negTape_inj {T₁ T₂ : ℕ → Bool} : negTape T₁ = negTape T₂ ↔ T₁ = T₂ :=
  negTape_injective.eq_iff

/-- Bitwise tape complementation commutes with single-cell updates by negating the written bit. -/
@[simp, grind =]
theorem negTape_update (T : ℕ → Bool) (i : ℕ) (b : Bool) :
    negTape (Function.update T i b) = Function.update (negTape T) i (!b) := by
  ext j
  rcases eq_or_ne j i with rfl | hne
  · simp
  · simp [hne]

/-- Bitwise tape complementation bundled as an involutive permutation of
$\mathbb{N} \to \mathrm{Bool}$. -/
def negTapeEquiv : Equiv.Perm (ℕ → Bool) :=
  ⟨negTape, negTape, negTape_involutive, negTape_involutive⟩

/-- Definitional equality for `negTapeEquiv`. -/
lemma negTapeEquiv_def :
    negTapeEquiv = ⟨negTape, negTape, negTape_involutive, negTape_involutive⟩ :=
  rfl

/-- Applying `negTapeEquiv` to $T$ yields `negTape T`. -/
@[simp, grind =]
lemma negTapeEquiv_apply (T : ℕ → Bool) : negTapeEquiv T = negTape T :=
  rfl

/-- Applying `negTapeEquiv.symm` to $T$ yields `negTape T`. -/
@[simp, grind =]
lemma negTapeEquiv_symm_apply (T : ℕ → Bool) : negTapeEquiv.symm T = negTape T :=
  rfl

end NegTape
