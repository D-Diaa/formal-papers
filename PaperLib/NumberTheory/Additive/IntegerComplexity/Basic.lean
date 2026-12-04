module

public import Mathlib.Data.ENat.Lattice

/-!
# Arithmetic Expression Trees and Mahler–Popken Integer Complexity

This module develops rooted binary addition-multiplication expression trees
`PaperLib.Nat.AddMulExpr`, their evaluation, leaf lists, leaf counts, monotonic leaf predicates,
unary expression trees, and the Mahler–Popken integer complexity function
`PaperLib.Nat.integerComplexity` (alongside its `ℕ∞`-valued extension
`PaperLib.Nat.integerComplexityENat`), including subadditivity, submultiplicativity, exact small
evaluations, and the proper-divisor and unrestricted-divisor dynamic-programming recursions.

Every declaration in this module is proved under standard Lean axioms.

## Main definitions

- `PaperLib.Nat.AddMulExpr`: inductive type of rooted binary expression trees built from
  `ℕ`-labeled leaves via formal addition (`add`) and multiplication (`mul`).
- `PaperLib.Nat.AddMulExpr.eval`, `PaperLib.Nat.AddMulExpr.leaves`,
  `PaperLib.Nat.AddMulExpr.leafCount`: evaluation, ordered leaf list, and leaf count.
- `PaperLib.Nat.AddMulExpr.AllLeaves`, `PaperLib.Nat.AddMulExpr.IsUnary`: leaf predicates and
  unary expression trees.
- `PaperLib.Nat.AddMulExpr.ofOnes`: canonical unary sum tree realizing `n` with `n` leaves for
  `1 ≤ n`.
- `PaperLib.Nat.integerComplexity`, `PaperLib.Nat.integerComplexityENat`: Mahler–Popken integer
  complexity on `ℕ` and its `ℕ∞`-valued extension.

## Main results

- `PaperLib.Nat.AddMulExpr.leafCount_eq_length_leaves`, `PaperLib.Nat.AddMulExpr.leafCount_pos`,
  `PaperLib.Nat.AddMulExpr.one_le_leafCount`: basic leaf-count identities and positivity.
- `PaperLib.Nat.AddMulExpr.allLeaves_iff_forall_mem_leaves`,
  `PaperLib.Nat.AddMulExpr.AllLeaves.mono`, `PaperLib.Nat.AddMulExpr.one_le_eval_of_allLeaves`,
  `PaperLib.Nat.AddMulExpr.IsUnary.one_le_eval`,
  `PaperLib.Nat.AddMulExpr.IsUnary.eval_le_leafCount_of_le_four`: leaf-predicate characterization,
  positivity of evaluation, and value bound on unary trees with at most four leaves.
- `PaperLib.Nat.AddMulExpr.isUnary_ofOnes`, `PaperLib.Nat.AddMulExpr.eval_ofOnes`,
  `PaperLib.Nat.AddMulExpr.leafCount_ofOnes`: properties of canonical unary sum trees.
- `PaperLib.Nat.integerComplexityENat_eq_top_iff`, `PaperLib.Nat.integerComplexityENat_of_one_le`,
  `PaperLib.Nat.integerComplexity_le_of_isUnary`,
  `PaperLib.Nat.exists_isUnary_eval_eq_and_leafCount_eq`: `ℕ∞` extension and existence of minimal
  unary expression trees.
- `PaperLib.Nat.integerComplexity_zero`, `PaperLib.Nat.integerComplexity_eq_zero_iff`,
  `PaperLib.Nat.one_le_integerComplexity_iff`, `PaperLib.Nat.integerComplexity_le_self`,
  `PaperLib.Nat.integerComplexity_add_le`, `PaperLib.Nat.integerComplexity_mul_le`: zero-value
  characterization, linear upper bound, subadditivity, and submultiplicativity.
- `PaperLib.Nat.integerComplexity_eq_sInf_proper_of_two_le`,
  `PaperLib.Nat.integerComplexity_eq_sInf_of_two_le`: dynamic-programming recursions over proper
  divisors and over all divisors for `2 ≤ n`.
- `PaperLib.Nat.five_le_integerComplexity_of_five_le`, `PaperLib.Nat.integerComplexity_one`,
  `PaperLib.Nat.integerComplexity_two`, `PaperLib.Nat.integerComplexity_three`,
  `PaperLib.Nat.integerComplexity_four`, `PaperLib.Nat.integerComplexity_five`,
  `PaperLib.Nat.integerComplexity_six`, `PaperLib.Nat.integerComplexity_seven`,
  `PaperLib.Nat.integerComplexity_eight`, `PaperLib.Nat.integerComplexity_nine`: exact
  small-integer evaluations.

## References

- K. Mahler and J. Popken, *On a maximum problem in arithmetic*, Nieuw Archief voor Wiskunde (3)
  **1** (1953), 1–15.
- R. K. Guy, *Some suspiciously simple sequences*, American Mathematical Monthly **93** (1986),
  186–190.
- R. K. Guy, *Unsolved Problems in Number Theory*, 2nd ed., Springer, New York, 1994,
  DOI: 10.1007/978-1-4899-3585-4.
- W. de Melo and B. F. Svaiter, *The cost of computing integers*, Proceedings of the American
  Mathematical Society **124** (1996), 1377–1378, DOI: 10.1090/s0002-9939-96-03173-5.
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008, DOI: 10.1093/oso/9780199219858.001.0001.
-/

public section

namespace PaperLib.Nat

/-! ### 1. Arithmetic Expression Trees and Leaf Predicates -/

/-- Rooted binary arithmetic expression trees built from natural-number leaf constants using formal
binary addition and multiplication. -/
inductive AddMulExpr : Type
  /-- A leaf node carrying a natural-number constant `val`. -/
  | leaf (val : ℕ) : AddMulExpr
  /-- Formal binary addition of two subexpressions. -/
  | add (left right : AddMulExpr) : AddMulExpr
  /-- Formal binary multiplication of two subexpressions. -/
  | mul (left right : AddMulExpr) : AddMulExpr
  deriving DecidableEq, Repr

namespace AddMulExpr

/-- Evaluate an arithmetic expression tree in `ℕ`. -/
def eval : AddMulExpr → ℕ
  | .leaf val => val
  | .add left right => left.eval + right.eval
  | .mul left right => left.eval * right.eval

@[simp, grind =]
theorem eval_leaf (val : ℕ) : (leaf val).eval = val := by
  rfl

@[simp, grind =]
theorem eval_add (left right : AddMulExpr) :
    (add left right).eval = left.eval + right.eval := by
  rfl

@[simp, grind =]
theorem eval_mul (left right : AddMulExpr) :
    (mul left right).eval = left.eval * right.eval := by
  rfl

/-- Left-to-right ordered list of leaf constants occurring in an arithmetic expression tree. -/
def leaves : AddMulExpr → List ℕ
  | .leaf val => [val]
  | .add left right => left.leaves ++ right.leaves
  | .mul left right => left.leaves ++ right.leaves

@[simp, grind =]
theorem leaves_leaf (val : ℕ) : (leaf val).leaves = [val] := by
  rfl

@[simp, grind =]
theorem leaves_add (left right : AddMulExpr) :
    (add left right).leaves = left.leaves ++ right.leaves := by
  rfl

@[simp, grind =]
theorem leaves_mul (left right : AddMulExpr) :
    (mul left right).leaves = left.leaves ++ right.leaves := by
  rfl

/-- Total number of leaves in an arithmetic expression tree. -/
def leafCount : AddMulExpr → ℕ
  | .leaf _ => 1
  | .add left right => left.leafCount + right.leafCount
  | .mul left right => left.leafCount + right.leafCount

@[simp, grind =]
theorem leafCount_leaf (val : ℕ) : (leaf val).leafCount = 1 := by
  rfl

@[simp, grind =]
theorem leafCount_add (left right : AddMulExpr) :
    (add left right).leafCount = left.leafCount + right.leafCount := by
  rfl

@[simp, grind =]
theorem leafCount_mul (left right : AddMulExpr) :
    (mul left right).leafCount = left.leafCount + right.leafCount := by
  rfl

/-- The leaf count of an expression tree equals the length of its ordered leaf list. -/
theorem leafCount_eq_length_leaves (e : AddMulExpr) : e.leafCount = e.leaves.length := by
  induction e <;> simp [*]

/-- Every arithmetic expression tree has strictly positive leaf count. -/
theorem leafCount_pos (e : AddMulExpr) : 0 < e.leafCount := by
  induction e with
  | leaf _ => simp
  | add _ _ ih₁ ih₂ =>
    simp only [leafCount_add]
    omega
  | mul _ _ ih₁ ih₂ =>
    simp only [leafCount_mul]
    omega

/-- Every arithmetic expression tree has at least one leaf. -/
theorem one_le_leafCount (e : AddMulExpr) : 1 ≤ e.leafCount :=
  e.leafCount_pos

/-- Predicate asserting that every leaf constant in an expression tree satisfies `P`. -/
def AllLeaves (P : ℕ → Prop) : AddMulExpr → Prop
  | .leaf val => P val
  | .add left right => AllLeaves P left ∧ AllLeaves P right
  | .mul left right => AllLeaves P left ∧ AllLeaves P right

@[simp, grind =]
theorem allLeaves_leaf (P : ℕ → Prop) (val : ℕ) : (leaf val).AllLeaves P ↔ P val := by
  exact Iff.rfl

@[simp, grind =]
theorem allLeaves_add (P : ℕ → Prop) (left right : AddMulExpr) :
    (add left right).AllLeaves P ↔ left.AllLeaves P ∧ right.AllLeaves P := by
  exact Iff.rfl

@[simp, grind =]
theorem allLeaves_mul (P : ℕ → Prop) (left right : AddMulExpr) :
    (mul left right).AllLeaves P ↔ left.AllLeaves P ∧ right.AllLeaves P := by
  exact Iff.rfl

/-- `e.AllLeaves P` holds if and only if every element of `e.leaves` satisfies `P`. -/
theorem allLeaves_iff_forall_mem_leaves {P : ℕ → Prop} {e : AddMulExpr} :
    e.AllLeaves P ↔ ∀ x ∈ e.leaves, P x := by
  induction e with
  | leaf _ => simp
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂, or_imp, forall_and]
  | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂, or_imp, forall_and]

/-- Monotonicity of `AllLeaves` with respect to pointwise implication of predicates. -/
theorem AllLeaves.mono {P Q : ℕ → Prop} {e : AddMulExpr} (hPQ : ∀ x, P x → Q x)
    (he : e.AllLeaves P) : e.AllLeaves Q := by
  rw [allLeaves_iff_forall_mem_leaves] at he ⊢
  exact fun x hx ↦ hPQ x (he x hx)

/-- `AllLeaves P` is decidable whenever `P` is decidable. -/
instance instDecidablePredAllLeaves (P : ℕ → Prop) [DecidablePred P] :
    DecidablePred (AllLeaves P)
  | .leaf val => inferInstanceAs (Decidable (P val))
  | .add left right =>
    let _ := instDecidablePredAllLeaves P left
    let _ := instDecidablePredAllLeaves P right
    inferInstanceAs (Decidable (left.AllLeaves P ∧ right.AllLeaves P))
  | .mul left right =>
    let _ := instDecidablePredAllLeaves P left
    let _ := instDecidablePredAllLeaves P right
    inferInstanceAs (Decidable (left.AllLeaves P ∧ right.AllLeaves P))

/-- Any expression tree whose leaves are all at least `1` evaluates to at least `1`. -/
theorem one_le_eval_of_allLeaves {e : AddMulExpr} (h : e.AllLeaves (1 ≤ ·)) : 1 ≤ e.eval := by
  induction e with
  | leaf _ => exact h
  | add _ _ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := h
    have := ih₁ h₁
    have := ih₂ h₂
    simp only [eval_add]
    omega
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := h
    exact Nat.mul_pos (ih₁ h₁) (ih₂ h₂)

/-- Predicate asserting that an expression tree is *unary*, i.e., every leaf constant equals `1`. -/
def IsUnary (e : AddMulExpr) : Prop :=
  e.AllLeaves (· = 1)

/-- Definitional equality for `PaperLib.Nat.AddMulExpr.IsUnary`. -/
theorem isUnary_def (e : AddMulExpr) : e.IsUnary = e.AllLeaves (· = 1) := by
  rfl

/-- Unfolding equivalence for `PaperLib.Nat.AddMulExpr.IsUnary`. -/
theorem isUnary_iff {e : AddMulExpr} : e.IsUnary ↔ e.AllLeaves (· = 1) := by
  exact Iff.rfl

@[simp, grind =]
theorem isUnary_leaf (val : ℕ) : (leaf val).IsUnary ↔ val = 1 := by
  exact Iff.rfl

@[simp, grind =]
theorem isUnary_add (left right : AddMulExpr) :
    (add left right).IsUnary ↔ left.IsUnary ∧ right.IsUnary := by
  exact Iff.rfl

@[simp, grind =]
theorem isUnary_mul (left right : AddMulExpr) :
    (mul left right).IsUnary ↔ left.IsUnary ∧ right.IsUnary := by
  exact Iff.rfl

/-- Decidability of `IsUnary`. -/
instance instDecidablePredIsUnary : DecidablePred IsUnary :=
  fun e ↦ inferInstanceAs (Decidable (e.AllLeaves (· = 1)))

/-- Every unary expression tree evaluates to at least `1`. -/
theorem IsUnary.one_le_eval {e : AddMulExpr} (h : e.IsUnary) : 1 ≤ e.eval := by
  rw [isUnary_def] at h
  exact one_le_eval_of_allLeaves (h.mono fun _ hx ↦ by omega)

/-- Every unary expression tree with at most `4` leaves evaluates to at most its leaf count. -/
theorem IsUnary.eval_le_leafCount_of_le_four {e : AddMulExpr} (he : e.IsUnary)
    (hk : e.leafCount ≤ 4) : e.eval ≤ e.leafCount := by
  induction e with
  | leaf val =>
    rw [isUnary_leaf] at he
    subst he
    simp
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := isUnary_add _ _ |>.mp he
    simp only [leafCount_add] at hk
    have le₁ := ih₁ h₁ (by omega)
    have le₂ := ih₂ h₂ (by omega)
    simp only [eval_add, leafCount_add]
    omega
  | mul e₁ e₂ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := isUnary_mul _ _ |>.mp he
    simp only [leafCount_mul] at hk
    have hj : 1 ≤ e₁.leafCount := e₁.one_le_leafCount
    have hle₁ := ih₁ h₁ (by omega)
    have hle₂ := ih₂ h₂ (by omega)
    have hprod : e₁.eval * e₂.eval ≤ e₁.leafCount * e₂.leafCount := Nat.mul_le_mul hle₁ hle₂
    have hj_cases : e₁.leafCount = 1 ∨ e₁.leafCount = 2 ∨ e₁.leafCount = 3 := by
      have := e₂.one_le_leafCount
      omega
    simp only [eval_mul, leafCount_mul]
    rcases hj_cases with hj1 | hj2 | hj3
    · simp only [hj1, Nat.one_mul] at hprod hk ⊢; omega
    · simp only [hj2] at hprod hk ⊢; omega
    · simp only [hj3] at hprod hk ⊢; omega

/-- Canonical left-associated unary sum tree of `n` ones (with `ofOnes 0 = leaf 1`). -/
def ofOnes : ℕ → AddMulExpr
  | 0 => .leaf 1
  | 1 => .leaf 1
  | n + 2 => .add (ofOnes (n + 1)) (.leaf 1)

@[simp, grind =]
theorem ofOnes_zero : ofOnes 0 = .leaf 1 := by
  rfl

@[simp, grind =]
theorem ofOnes_one : ofOnes 1 = .leaf 1 := by
  rfl

@[simp, grind =]
theorem ofOnes_add_two (n : ℕ) : ofOnes (n + 2) = .add (ofOnes (n + 1)) (.leaf 1) := by
  rfl

/-- `ofOnes n` is unary for every `n : ℕ`. -/
theorem isUnary_ofOnes (n : ℕ) : (ofOnes n).IsUnary := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k => simp [ih]

/-- For every `1 ≤ n`, `ofOnes n` evaluates to `n`. -/
theorem eval_ofOnes {n : ℕ} (hn : 1 ≤ n) : (ofOnes n).eval = n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      simp only [ofOnes_add_two, eval_add, eval_leaf]
      rw [ih (by omega)]

/-- For every `1 ≤ n`, `ofOnes n` has exactly `n` leaves. -/
theorem leafCount_ofOnes {n : ℕ} (hn : 1 ≤ n) : (ofOnes n).leafCount = n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      simp only [ofOnes_add_two, leafCount_add, leafCount_leaf]
      rw [ih (by omega)]

end AddMulExpr

/-! ### 2. Mahler–Popken Integer Complexity and Dynamic Programming -/

/-- **Mahler–Popken integer complexity** `‖n‖`: for `1 ≤ n`, the minimum leaf count among all
unary arithmetic expression trees evaluating to `n`, and `0` at `n = 0`. -/
noncomputable def integerComplexity (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ e : AddMulExpr, e.IsUnary ∧ e.eval = n ∧ e.leafCount = k}

/-- Definitional equality for `PaperLib.Nat.integerComplexity`. -/
theorem integerComplexity_def (n : ℕ) :
    integerComplexity n =
      sInf {k : ℕ | ∃ e : AddMulExpr, e.IsUnary ∧ e.eval = n ∧ e.leafCount = k} := by
  rfl

/-- Extended Mahler–Popken integer complexity valued in `ℕ∞`, equal to `⊤` at `0` and
`(integerComplexity n : ℕ∞)` for `1 ≤ n`. -/
noncomputable def integerComplexityENat (n : ℕ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ e : AddMulExpr, e.IsUnary ∧ e.eval = n ∧ (e.leafCount : ℕ∞) = k}

/-- Definitional equality for `PaperLib.Nat.integerComplexityENat`. -/
theorem integerComplexityENat_def (n : ℕ) :
    integerComplexityENat n =
      sInf {k : ℕ∞ | ∃ e : AddMulExpr, e.IsUnary ∧ e.eval = n ∧ (e.leafCount : ℕ∞) = k} := by
  rfl

/-- `integerComplexityENat n = ⊤` if and only if `n = 0`. -/
theorem integerComplexityENat_eq_top_iff {n : ℕ} : integerComplexityENat n = ⊤ ↔ n = 0 := by
  rw [integerComplexityENat_def, sInf_eq_top]
  constructor
  · intro h
    by_contra hn
    have hn1 : 1 ≤ n := by omega
    have hmem : ((n : ℕ) : ℕ∞) ∈
        {k : ℕ∞ | ∃ e : AddMulExpr, e.IsUnary ∧ e.eval = n ∧ (e.leafCount : ℕ∞) = k} :=
      ⟨AddMulExpr.ofOnes n, AddMulExpr.isUnary_ofOnes n, AddMulExpr.eval_ofOnes hn1,
        congrArg Nat.cast (AddMulExpr.leafCount_ofOnes hn1)⟩
    exact ENat.natCast_ne_top n (h _ hmem)
  · rintro rfl _ ⟨e, he, heval, _⟩
    have := he.one_le_eval
    omega

@[simp, grind =]
theorem integerComplexityENat_zero : integerComplexityENat 0 = ⊤ :=
  integerComplexityENat_eq_top_iff.mpr rfl

/-- Every unary expression tree `e` bounds `integerComplexity e.eval` above by `e.leafCount`. -/
theorem integerComplexity_le_of_isUnary {e : AddMulExpr} (he : e.IsUnary) :
    integerComplexity e.eval ≤ e.leafCount := by
  rw [integerComplexity_def]
  exact Nat.sInf_le ⟨e, he, rfl, rfl⟩

/-- Every positive integer `1 ≤ n` admits a minimal unary expression tree evaluating to `n` of leaf
count `integerComplexity n`. -/
theorem exists_isUnary_eval_eq_and_leafCount_eq {n : ℕ} (hn : 1 ≤ n) :
    ∃ e : AddMulExpr, e.IsUnary ∧ e.eval = n ∧ e.leafCount = integerComplexity n := by
  have hne : ({k : ℕ | ∃ e : AddMulExpr, e.IsUnary ∧ e.eval = n ∧ e.leafCount = k}).Nonempty :=
    ⟨n, AddMulExpr.ofOnes n, AddMulExpr.isUnary_ofOnes n, AddMulExpr.eval_ofOnes hn,
      AddMulExpr.leafCount_ofOnes hn⟩
  simpa only [Set.mem_ofPred_eq, ← integerComplexity_def] using Nat.sInf_mem hne

/-- For every `1 ≤ n`, `integerComplexityENat n` agrees with `(integerComplexity n : ℕ∞)`. -/
theorem integerComplexityENat_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    integerComplexityENat n = (integerComplexity n : ℕ∞) := by
  rw [integerComplexityENat_def]
  apply le_antisymm
  · obtain ⟨e, he, heval, hleaf⟩ := exists_isUnary_eval_eq_and_leafCount_eq hn
    exact sInf_le ⟨e, he, heval, congrArg Nat.cast hleaf⟩
  · refine le_sInf fun x hx ↦ ?_
    rcases hx with ⟨e, he, rfl, rfl⟩
    exact ENat.natCast_le_natCast.mpr (integerComplexity_le_of_isUnary he)

@[simp, grind =]
theorem integerComplexity_zero : integerComplexity 0 = 0 := by
  rw [integerComplexity_def]
  have hemp : {k : ℕ | ∃ e : AddMulExpr, e.IsUnary ∧ e.eval = 0 ∧ e.leafCount = k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨e, he, heval, _⟩
    have := he.one_le_eval
    omega
  rw [hemp, Nat.sInf_empty]

/-- `integerComplexity n = 0` if and only if `n = 0`. -/
theorem integerComplexity_eq_zero_iff {n : ℕ} : integerComplexity n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨e, _, _, hleaf⟩ := exists_isUnary_eval_eq_and_leafCount_eq (by omega : 1 ≤ n)
    have := e.one_le_leafCount
    omega
  · rintro rfl
    exact integerComplexity_zero

/-- `1 ≤ integerComplexity n` if and only if `1 ≤ n`. -/
theorem one_le_integerComplexity_iff {n : ℕ} : 1 ≤ integerComplexity n ↔ 1 ≤ n := by
  have := integerComplexity_eq_zero_iff (n := n)
  omega

/-- Linear upper bound `integerComplexity n ≤ n` for all `n : ℕ`. -/
theorem integerComplexity_le_self (n : ℕ) : integerComplexity n ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn1 : 1 ≤ n := by omega
    have h := integerComplexity_le_of_isUnary (AddMulExpr.isUnary_ofOnes n)
    rwa [AddMulExpr.eval_ofOnes hn1, AddMulExpr.leafCount_ofOnes hn1] at h

/-- Subadditivity of Mahler–Popken integer complexity on positive integers. -/
theorem integerComplexity_add_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    integerComplexity (n + m) ≤ integerComplexity n + integerComplexity m := by
  obtain ⟨e₁, he₁, hv₁, hl₁⟩ := exists_isUnary_eval_eq_and_leafCount_eq hn
  obtain ⟨e₂, he₂, hv₂, hl₂⟩ := exists_isUnary_eval_eq_and_leafCount_eq hm
  have h := integerComplexity_le_of_isUnary (e := .add e₁ e₂) (by simp [he₁, he₂])
  simpa [hv₁, hv₂, hl₁, hl₂] using h

/-- Submultiplicativity of Mahler–Popken integer complexity on positive integers. -/
theorem integerComplexity_mul_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    integerComplexity (n * m) ≤ integerComplexity n + integerComplexity m := by
  obtain ⟨e₁, he₁, hv₁, hl₁⟩ := exists_isUnary_eval_eq_and_leafCount_eq hn
  obtain ⟨e₂, he₂, hv₂, hl₂⟩ := exists_isUnary_eval_eq_and_leafCount_eq hm
  have h := integerComplexity_le_of_isUnary (e := .mul e₁ e₂) (by simp [he₁, he₂])
  simpa [hv₁, hv₂, hl₁, hl₂] using h

/-- Dynamic-programming recursion for `integerComplexity n` (`2 ≤ n`) over proper divisors
`1 < d < n` and proper additive splits `1 ≤ m < n`. -/
theorem integerComplexity_eq_sInf_proper_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    integerComplexity n =
      sInf ({k : ℕ | ∃ d : ℕ, d ∣ n ∧ 1 < d ∧ d < n ∧
          k = integerComplexity d + integerComplexity (n / d)} ∪
        {k : ℕ | ∃ m : ℕ, 1 ≤ m ∧ m < n ∧
          k = integerComplexity m + integerComplexity (n - m)}) := by
  set S := {k : ℕ | ∃ d : ℕ, d ∣ n ∧ 1 < d ∧ d < n ∧
      k = integerComplexity d + integerComplexity (n / d)} ∪
    {k : ℕ | ∃ m : ℕ, 1 ≤ m ∧ m < n ∧
      k = integerComplexity m + integerComplexity (n - m)}
  have hS_ne : S.Nonempty :=
    ⟨integerComplexity 1 + integerComplexity (n - 1), Or.inr ⟨1, le_rfl, by omega, rfl⟩⟩
  apply le_antisymm
  · rcases Nat.sInf_mem hS_ne with ⟨d, hd, hd1, hdn, hk⟩ | ⟨m, hm1, hmn, hk⟩
    · have hq1 : 1 ≤ n / d := Nat.div_pos (by omega) (by omega)
      have hmul := integerComplexity_mul_le (by omega : 1 ≤ d) hq1
      rw [Nat.mul_div_cancel' hd] at hmul
      omega
    · have hadd := integerComplexity_add_le hm1 (by omega : 1 ≤ n - m)
      rw [Nat.add_sub_of_le (by omega)] at hadd
      omega
  · obtain ⟨e, he, heval, hleaf⟩ := exists_isUnary_eval_eq_and_leafCount_eq (by omega : 1 ≤ n)
    cases e with
    | leaf val =>
      rw [AddMulExpr.isUnary_leaf] at he
      subst he
      simp only [AddMulExpr.eval_leaf] at heval
      omega
    | add e₁ e₂ =>
      obtain ⟨he₁, he₂⟩ := (AddMulExpr.isUnary_add e₁ e₂).mp he
      simp only [AddMulExpr.eval_add] at heval
      simp only [AddMulExpr.leafCount_add] at hleaf
      have hm1 : 1 ≤ e₁.eval := he₁.one_le_eval
      have hr1 : 1 ≤ e₂.eval := he₂.one_le_eval
      have hsub : e₂.eval = n - e₁.eval := by omega
      have hmem : integerComplexity e₁.eval + integerComplexity (n - e₁.eval) ∈ S :=
        Or.inr ⟨e₁.eval, hm1, by omega, rfl⟩
      have hle := Nat.sInf_le hmem
      have hle₁ := integerComplexity_le_of_isUnary he₁
      have hle₂ := hsub ▸ integerComplexity_le_of_isUnary he₂
      omega
    | mul e₁ e₂ =>
      obtain ⟨he₁, he₂⟩ := (AddMulExpr.isUnary_mul e₁ e₂).mp he
      simp only [AddMulExpr.eval_mul] at heval
      simp only [AddMulExpr.leafCount_mul] at hleaf
      have hd1 : 1 ≤ e₁.eval := he₁.one_le_eval
      have hq1 : 1 ≤ e₂.eval := he₂.one_le_eval
      have hd_ne_one : e₁.eval ≠ 1 := by
        intro h1
        have heval₂ : e₂.eval = n := by rw [h1, Nat.one_mul] at heval; exact heval
        have hle₂ : integerComplexity n ≤ e₂.leafCount :=
          heval₂ ▸ integerComplexity_le_of_isUnary he₂
        have := e₁.one_le_leafCount
        omega
      have hq_ne_one : e₂.eval ≠ 1 := by
        intro h1
        have heval₁ : e₁.eval = n := by rw [h1, Nat.mul_one] at heval; exact heval
        have hle₁ : integerComplexity n ≤ e₁.leafCount :=
          heval₁ ▸ integerComplexity_le_of_isUnary he₁
        have := e₂.one_le_leafCount
        omega
      have hd_lt_n : e₁.eval < n := by
        have h2le : 2 ≤ e₂.eval := by omega
        have hmul_le : e₁.eval * 2 ≤ e₁.eval * e₂.eval := Nat.mul_le_mul_left e₁.eval h2le
        omega
      have hdvd : e₁.eval ∣ n := ⟨e₂.eval, heval.symm⟩
      have hdiv : n / e₁.eval = e₂.eval := by
        rw [← heval, Nat.mul_div_cancel_left _ (by omega)]
      have hmem : integerComplexity e₁.eval + integerComplexity (n / e₁.eval) ∈ S :=
        Or.inl ⟨e₁.eval, hdvd, by omega, hd_lt_n, rfl⟩
      have hle := Nat.sInf_le hmem
      have hle₁ := integerComplexity_le_of_isUnary he₁
      have hle₂ := hdiv.symm ▸ integerComplexity_le_of_isUnary he₂
      omega

/-- Dynamic-programming recursion for `integerComplexity n` (`2 ≤ n`) ranging over all divisors
`d ∣ n` and proper additive splits `1 ≤ m < n`. -/
theorem integerComplexity_eq_sInf_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    integerComplexity n =
      sInf ({k : ℕ | ∃ d : ℕ, d ∣ n ∧ k = integerComplexity d + integerComplexity (n / d)} ∪
        {k : ℕ | ∃ m : ℕ, 1 ≤ m ∧ m < n ∧
          k = integerComplexity m + integerComplexity (n - m)}) := by
  set S_prop := {k : ℕ | ∃ d : ℕ, d ∣ n ∧ 1 < d ∧ d < n ∧
      k = integerComplexity d + integerComplexity (n / d)} ∪
    {k : ℕ | ∃ m : ℕ, 1 ≤ m ∧ m < n ∧
      k = integerComplexity m + integerComplexity (n - m)}
  set S_all := {k : ℕ | ∃ d : ℕ, d ∣ n ∧ k = integerComplexity d + integerComplexity (n / d)} ∪
    {k : ℕ | ∃ m : ℕ, 1 ≤ m ∧ m < n ∧
      k = integerComplexity m + integerComplexity (n - m)}
  have hsub : S_prop ⊆ S_all := by
    rintro k (⟨d, hd, _, _, hk⟩ | hm)
    · exact Or.inl ⟨d, hd, hk⟩
    · exact Or.inr hm
  have hprop_ne : S_prop.Nonempty :=
    ⟨integerComplexity 1 + integerComplexity (n - 1), Or.inr ⟨1, le_rfl, by omega, rfl⟩⟩
  have hall_ne : S_all.Nonempty := hprop_ne.mono hsub
  apply le_antisymm
  · rcases Nat.sInf_mem hall_ne with ⟨d, hd, hk⟩ | ⟨m, hm1, hmn, hk⟩
    · have hd0 : d ≠ 0 := by
        rintro rfl
        rcases hd with ⟨c, hc⟩
        rw [Nat.zero_mul] at hc
        omega
      have hd_le_n : d ≤ n := Nat.le_of_dvd (by omega) hd
      have hq1 : 1 ≤ n / d := Nat.div_pos hd_le_n (by omega)
      have hmul := integerComplexity_mul_le (by omega : 1 ≤ d) hq1
      rw [Nat.mul_div_cancel' hd] at hmul
      omega
    · have hadd := integerComplexity_add_le hm1 (by omega : 1 ≤ n - m)
      rw [Nat.add_sub_of_le (by omega)] at hadd
      omega
  · rw [integerComplexity_eq_sInf_proper_of_two_le hn]
    exact Nat.sInf_le (hsub (Nat.sInf_mem hprop_ne))

/-! ### 3. Exact Small Values -/

/-- Every integer `5 ≤ n` has Mahler–Popken complexity at least `5`. -/
theorem five_le_integerComplexity_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    5 ≤ integerComplexity n := by
  obtain ⟨e, he, heval, hleaf⟩ := exists_isUnary_eval_eq_and_leafCount_eq (by omega : 1 ≤ n)
  by_contra hlt
  have hle := he.eval_le_leafCount_of_le_four (by omega)
  omega

private lemma le_integerComplexity_of_le_four {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    n ≤ integerComplexity n := by
  obtain ⟨e, he, heval, hleaf⟩ := exists_isUnary_eval_eq_and_leafCount_eq hn1
  have hself := integerComplexity_le_self n
  have hle := he.eval_le_leafCount_of_le_four (by omega)
  omega

@[simp, grind =]
theorem integerComplexity_one : integerComplexity 1 = 1 :=
  le_antisymm (integerComplexity_le_self 1) (le_integerComplexity_of_le_four le_rfl (by omega))

@[simp, grind =]
theorem integerComplexity_two : integerComplexity 2 = 2 :=
  le_antisymm (integerComplexity_le_self 2) (le_integerComplexity_of_le_four (by omega) (by omega))

@[simp, grind =]
theorem integerComplexity_three : integerComplexity 3 = 3 :=
  le_antisymm (integerComplexity_le_self 3) (le_integerComplexity_of_le_four (by omega) (by omega))

@[simp, grind =]
theorem integerComplexity_four : integerComplexity 4 = 4 :=
  le_antisymm (integerComplexity_le_self 4) (le_integerComplexity_of_le_four (by omega) (by omega))

@[simp, grind =]
theorem integerComplexity_five : integerComplexity 5 = 5 :=
  le_antisymm (integerComplexity_le_self 5) (five_le_integerComplexity_of_five_le le_rfl)

@[simp, grind =]
theorem integerComplexity_six : integerComplexity 6 = 5 := by
  apply le_antisymm
  · have h := integerComplexity_mul_le (n := 2) (m := 3) (by omega) (by omega)
    simpa using h
  · exact five_le_integerComplexity_of_five_le (by omega)

/-- Exact Mahler–Popken complexity `‖7‖ = 6`. -/
theorem integerComplexity_seven : integerComplexity 7 = 6 := by
  rw [integerComplexity_eq_sInf_proper_of_two_le (by omega)]
  apply le_antisymm
  · refine Nat.sInf_le (Or.inr ⟨1, le_rfl, by omega, ?_⟩)
    simp
  · have hne : ({k : ℕ | ∃ d : ℕ, d ∣ 7 ∧ 1 < d ∧ d < 7 ∧
        k = integerComplexity d + integerComplexity (7 / d)} ∪
      {k : ℕ | ∃ m : ℕ, 1 ≤ m ∧ m < 7 ∧
        k = integerComplexity m + integerComplexity (7 - m)}).Nonempty :=
      ⟨integerComplexity 1 + integerComplexity 6, Or.inr ⟨1, le_rfl, by omega, rfl⟩⟩
    rcases Nat.sInf_mem hne with ⟨d, hd, hd1, hd7, hk⟩ | ⟨m, hm1, hm7, hk⟩
    · have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
    · have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Nat.reduceSub, integerComplexity_one, integerComplexity_two,
          integerComplexity_three, integerComplexity_four, integerComplexity_five,
          integerComplexity_six] at hk <;> omega

/-- Exact Mahler–Popken complexity `‖8‖ = 6`. -/
theorem integerComplexity_eight : integerComplexity 8 = 6 := by
  rw [integerComplexity_eq_sInf_proper_of_two_le (by omega)]
  apply le_antisymm
  · refine Nat.sInf_le (Or.inl ⟨2, by decide, by omega, by omega, ?_⟩)
    simp
  · have hne : ({k : ℕ | ∃ d : ℕ, d ∣ 8 ∧ 1 < d ∧ d < 8 ∧
        k = integerComplexity d + integerComplexity (8 / d)} ∪
      {k : ℕ | ∃ m : ℕ, 1 ≤ m ∧ m < 8 ∧
        k = integerComplexity m + integerComplexity (8 - m)}).Nonempty :=
      ⟨integerComplexity 1 + integerComplexity 7, Or.inr ⟨1, le_rfl, by omega, rfl⟩⟩
    rcases Nat.sInf_mem hne with ⟨d, hd, hd1, hd8, hk⟩ | ⟨m, hm1, hm8, hk⟩
    · have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [Nat.reduceDiv, integerComplexity_two, integerComplexity_four] at hk; omega
      · omega
      · simp only [Nat.reduceDiv, integerComplexity_two, integerComplexity_four] at hk; omega
      · omega
      · omega
      · omega
    · have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Nat.reduceSub, integerComplexity_one, integerComplexity_two,
          integerComplexity_three, integerComplexity_four, integerComplexity_five,
          integerComplexity_six, integerComplexity_seven] at hk <;> omega

/-- Exact Mahler–Popken complexity `‖9‖ = 6`. -/
theorem integerComplexity_nine : integerComplexity 9 = 6 := by
  rw [integerComplexity_eq_sInf_proper_of_two_le (by omega)]
  apply le_antisymm
  · refine Nat.sInf_le (Or.inl ⟨3, by decide, by omega, by omega, ?_⟩)
    simp
  · have hne : ({k : ℕ | ∃ d : ℕ, d ∣ 9 ∧ 1 < d ∧ d < 9 ∧
        k = integerComplexity d + integerComplexity (9 / d)} ∪
      {k : ℕ | ∃ m : ℕ, 1 ≤ m ∧ m < 9 ∧
        k = integerComplexity m + integerComplexity (9 - m)}).Nonempty :=
      ⟨integerComplexity 1 + integerComplexity 8, Or.inr ⟨1, le_rfl, by omega, rfl⟩⟩
    rcases Nat.sInf_mem hne with ⟨d, hd, hd1, hd9, hk⟩ | ⟨m, hm1, hm9, hk⟩
    · have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · simp only [Nat.reduceDiv, integerComplexity_three] at hk; omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Nat.reduceSub, integerComplexity_one, integerComplexity_two,
          integerComplexity_three, integerComplexity_four, integerComplexity_five,
          integerComplexity_six, integerComplexity_seven, integerComplexity_eight] at hk <;> omega

end PaperLib.Nat
