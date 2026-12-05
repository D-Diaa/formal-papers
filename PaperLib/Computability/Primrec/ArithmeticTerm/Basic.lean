module

public import PaperLib.Computability.Primrec.KalmarElementary
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.BigOperators.Fin

/-!
# Mazzanti Arithmetic Terms, Integer-Parameter Terms, and Kalmár Elementary Closure

This module develops Mazzanti's natural-number arithmetic terms (`PaperLib.Nat.ArithTerm`) built
from variables, constants, addition, truncated subtraction, multiplication, floor division, and
base-`2` exponentiation, alongside integer-parameter arithmetic terms (`PaperLib.Int.ArithTerm`)
with Euclidean division and base-`2` exponentiation.

To guard against totalized division by zero, truncated natural-number subtraction underflow, and
negative integer exponents, we equip natural-number terms with recursive domain predicates
`PaperLib.Nat.ArithTerm.WellDefinedAt` and `PaperLib.Nat.ArithTerm.NoUnderflowAt`, and integer
terms with `PaperLib.Int.ArithTerm.WellDefinedAt`. Within `PaperLib.Nat.ArithTerm`, we establish
constant elimination for positive arities (`PaperLib.Nat.ArithTerm.exists_isConstFree_eq_eval`),
construct remainder, fixed-exponent powers, finite sums and products, and underflow-free
two-variable exponentiation (`PaperLib.Nat.ArithTerm.pow`) via the identity
`2 ^ (((x + 1) * (y + 1)) * y) % (2 ^ ((x + 1) * (y + 1)) - x) = x ^ y`, and prove that every
natural-number arithmetic term defines a Kalmár elementary function
(`PaperLib.Nat.ArithTerm.kalmarElementary`). We then bridge Euclidean integer division and remainder
to rational floors (`PaperLib.Int.ediv_eq_floor_rat`, `PaperLib.Int.emod_eq_sub_mul_floor_rat`) and
translate underflow-free natural-number terms into integer-parameter terms via
`PaperLib.Nat.ArithTerm.toIntArithTerm` and `PaperLib.Nat.ArithTerm.liftInt`.

## Main declarations

- `PaperLib.Nat.lt_two_pow_add_one_mul_add_one`,
  `PaperLib.Nat.pow_lt_two_pow_add_one_mul_add_one_sub`,
  `PaperLib.Nat.two_pow_mul_mod_two_pow_sub_eq_pow`: arithmetic bounds and congruence identity
  expressing `x ^ y` via base-`2` powers, subtraction, and remainder without underflow or zero
  divisors.
- `PaperLib.Nat.ArithTerm`, `PaperLib.Nat.ArithTerm.eval`, `PaperLib.Nat.ArithTerm.subst`,
  `PaperLib.Nat.ArithTerm.WellDefinedAt`, `PaperLib.Nat.ArithTerm.NoUnderflowAt`,
  `PaperLib.Nat.ArithTerm.IsConstFree`, `PaperLib.Nat.ArithTerm.exists_isConstFree_eq_eval`:
  syntax, semantics, simultaneous substitution, domain/underflow guards, and constant elimination
  for natural-number Mazzanti terms.
- `PaperLib.Nat.ArithTerm.mod`, `PaperLib.Nat.ArithTerm.npow`,
  `PaperLib.Nat.ArithTerm.finSum`, `PaperLib.Nat.ArithTerm.listSum`,
  `PaperLib.Nat.ArithTerm.finProd`, `PaperLib.Nat.ArithTerm.pow`,
  `PaperLib.Nat.ArithTerm.kalmarElementary`: derived combinators, two-variable exponentiation, and
  Kalmár elementary closure.
- `PaperLib.Nat.IsArithTermRepresentable`, `PaperLib.Nat.IsArithTermRepresentable.kalmarElementary`,
  `PaperLib.Nat.isArithTermRepresentable_pow`,
  `PaperLib.Nat.not_isArithTermRepresentable_expTowerTwo`,
  `PaperLib.Nat.exists_arithTerm_not_wellDefinedAt`,
  `PaperLib.Nat.exists_arithTerm_not_noUnderflowAt`: total underflow-free representability,
  Kalmár elementary inclusion, and separation witnesses.
- `PaperLib.Int.ediv_eq_floor_rat`, `PaperLib.Int.emod_eq_sub_mul_floor_rat`: rational-floor
  characterizations of Euclidean division and remainder for positive integer divisors.
- `PaperLib.Int.ArithTerm`, `PaperLib.Int.ArithTerm.eval`, `PaperLib.Int.ArithTerm.subst`,
  `PaperLib.Int.ArithTerm.WellDefinedAt`, `PaperLib.Int.ArithTerm.emod`,
  `PaperLib.Int.ArithTerm.npow`, `PaperLib.Int.ArithTerm.finSum`,
  `PaperLib.Int.ArithTerm.listSum`, `PaperLib.Int.ArithTerm.finProd`,
  `PaperLib.Int.ArithTerm.pow`, `PaperLib.Int.exists_arithTerm_not_wellDefinedAt`:
  integer-parameter arithmetic terms, domain guards, derived combinators, and exponentiation.
- `PaperLib.Nat.ArithTerm.toIntArithTerm`, `PaperLib.Nat.ArithTerm.eval_toIntArithTerm`,
  `PaperLib.Nat.ArithTerm.wellDefinedAt_toIntArithTerm`,
  `PaperLib.Nat.ArithTerm.wellDefinedAt_toIntArithTerm_iff`, `PaperLib.Nat.ArithTerm.liftInt`,
  `PaperLib.Nat.ArithTerm.eval_liftInt`, `PaperLib.Nat.ArithTerm.wellDefinedAt_liftInt`,
  `PaperLib.Nat.ArithTerm.exists_toIntArithTerm_eval_ne_of_not_noUnderflowAt`:
  semantics-preserving translation of underflow-free natural-number terms into integer-parameter
  terms and sharpness of the no-underflow hypothesis.

## References

- S. Mazzanti, *Plain Bases for Classes of Primitive Recursive Functions*, Math. Logic Quart.
  **48** (2002), no. 1, 93–104, `doi:10.1002/1521-3870(200201)48:1<93::aid-malq93>3.0.co;2-8`.
- S. S. Marchenkov, *Superpositions of elementary arithmetic functions*, J. Appl. Ind. Math.
  (2007), `doi:10.1134/s1990478907030106`.
- L. Kalmár, *Ein einfaches Beispiel für ein unentscheidbares arithmetisches Problem*, Mat. Fiz.
  Lapok **50** (1943), 1–23, `Zbl 0063.03115`.
- A. Grzegorczyk, *Some classes of recursive functions*, Rozprawy Mat. **4** (1953),
  `Zbl 0052.24902`.
- Yu. V. Matiyasevich, *Hilbert's Tenth Problem*, MIT Press, Cambridge, MA, 1993,
  `ISBN 0-262-13295-8`, `Zbl 0790.03008`.
- H. E. Rose, *Subrecursion: Functions and Hierarchies*, Oxford Logic Guides, Clarendon Press,
  Oxford, 1984.
- P. Odifreddi, *Classical Recursion Theory: The Theory of Functions and Sets of Natural Numbers*,
  North-Holland, Amsterdam, 1989, `ISBN 978-0-444-87295-1`, `Zbl 0661.03029`.

## Tags

arithmetic terms, Mazzanti bases, Kalmár elementary functions, Euclidean division, exponentiation
-/

public section

namespace PaperLib

namespace Nat

/-! ### Exponential Congruence Identity for Natural-Number Exponentiation -/

private lemma pow_add_self_succ_le_two_pow_add_one_mul_add_one (x y : ℕ) :
    x ^ y + x + 1 ≤ 2 ^ ((x + 1) * (y + 1)) := by
  have hx : x + 1 ≤ 2 ^ x := x.lt_two_pow_self
  have hxy : x ^ y ≤ 2 ^ (x * y) :=
    ((_root_.Nat.pow_le_pow_left (_root_.Nat.le_succ x) y).trans
      (_root_.Nat.pow_le_pow_left hx y)).trans_eq (_root_.Nat.pow_mul 2 x y).symm
  have ha : 1 ≤ 2 ^ (x * y) := _root_.Nat.one_le_two_pow
  have hb : 1 ≤ 2 ^ x := _root_.Nat.one_le_two_pow
  have hab : 2 ^ (x * y) + 2 ^ x ≤ 2 ^ (x * y + x + 1) := by
    have h1 : 2 ^ (x * y) ≤ 2 ^ (x * y) * 2 ^ x := _root_.Nat.le_mul_of_pos_right _ hb
    have h2 : 2 ^ x ≤ 2 ^ (x * y) * 2 ^ x := _root_.Nat.le_mul_of_pos_left _ ha
    have h3 : 2 ^ (x * y + x + 1) = 2 ^ (x * y) * 2 ^ x + 2 ^ (x * y) * 2 ^ x := by
      rw [_root_.Nat.pow_add, _root_.Nat.pow_add, _root_.Nat.pow_one]; ring
    omega
  have hexp : x * y + x + 1 ≤ (x + 1) * (y + 1) := by
    have : (x + 1) * (y + 1) = x * y + x + y + 1 := by ring
    omega
  exact (by omega : x ^ y + x + 1 ≤ 2 ^ (x * y) + 2 ^ x).trans
    (hab.trans (_root_.Nat.pow_le_pow_right (by omega) hexp))

/-- For all `x y : ℕ`, the base `x` is strictly smaller than `2 ^ ((x + 1) * (y + 1))`. -/
theorem lt_two_pow_add_one_mul_add_one (x y : ℕ) : x < 2 ^ ((x + 1) * (y + 1)) := by
  have := pow_add_self_succ_le_two_pow_add_one_mul_add_one x y; omega

/-- For all `x y : ℕ`, `x ^ y` is strictly smaller than `2 ^ ((x + 1) * (y + 1)) - x`. -/
theorem pow_lt_two_pow_add_one_mul_add_one_sub (x y : ℕ) :
    x ^ y < 2 ^ ((x + 1) * (y + 1)) - x := by
  have := pow_add_self_succ_le_two_pow_add_one_mul_add_one x y; omega

private lemma pow_mod_eq_pow_mod_of_mod_eq {a b d : ℕ} (h : a % d = b % d) (y : ℕ) :
    a ^ y % d = b ^ y % d := by
  induction y with
  | zero => rfl
  | succ y ih =>
    rw [_root_.Nat.pow_succ, _root_.Nat.pow_succ, _root_.Nat.mul_mod, ih, h, ← _root_.Nat.mul_mod]

/-- Two-variable natural-number exponentiation `x ^ y` expressed unconditionally via base-`2`
exponentiation, multiplication, subtraction, and remainder. -/
theorem two_pow_mul_mod_two_pow_sub_eq_pow (x y : ℕ) :
    2 ^ (((x + 1) * (y + 1)) * y) % (2 ^ ((x + 1) * (y + 1)) - x) = x ^ y := by
  set B := (x + 1) * (y + 1)
  set d := 2 ^ B - x
  have hxlt : x < 2 ^ B := lt_two_pow_add_one_mul_add_one x y
  have hpowlt : x ^ y < d := pow_lt_two_pow_add_one_mul_add_one_sub x y
  have hmod : 2 ^ B % d = x % d := by
    have heq : 2 ^ B = d + x := by omega
    rw [heq, _root_.Nat.add_mod_left]
  rw [_root_.Nat.pow_mul, pow_mod_eq_pow_mod_of_mod_eq hmod y, _root_.Nat.mod_eq_of_lt hpowlt]

/-! ### Natural-Number Mazzanti Arithmetic Terms -/

/-- Mazzanti arithmetic terms in `k` natural-number variables, built from variable projections,
constants, addition, truncated subtraction, multiplication, floor division, and base-`2`
exponentiation. -/
inductive ArithTerm (k : ℕ) : Type
  /-- The `i`-th input variable `x_i`. -/
  | var (i : Fin k) : ArithTerm k
  /-- Constant natural-number literal `c`. -/
  | const (c : ℕ) : ArithTerm k
  /-- Sum of two arithmetic terms. -/
  | add (t₁ t₂ : ArithTerm k) : ArithTerm k
  /-- Truncated difference of two arithmetic terms. -/
  | sub (t₁ t₂ : ArithTerm k) : ArithTerm k
  /-- Product of two arithmetic terms. -/
  | mul (t₁ t₂ : ArithTerm k) : ArithTerm k
  /-- Natural-number floor quotient of two arithmetic terms. -/
  | div (t₁ t₂ : ArithTerm k) : ArithTerm k
  /-- Base-`2` exponential `2 ^ t` of an arithmetic term. -/
  | twoPow (t : ArithTerm k) : ArithTerm k
  deriving DecidableEq, Repr

namespace ArithTerm

/-- Default `PaperLib.Nat.ArithTerm k` given by `const 0`. -/
instance instInhabited (k : ℕ) : Inhabited (ArithTerm k) := ⟨const 0⟩

/-- `PaperLib.Nat.ArithTerm k` is nontrivial, witnessed by `const 0` and `const 1`. -/
instance instNontrivial (k : ℕ) : Nontrivial (ArithTerm k) := ⟨⟨const 0, const 1, by rintro ⟨⟩⟩⟩

/-- Evaluates a natural-number arithmetic term `t : PaperLib.Nat.ArithTerm k` at
`x : Fin k → ℕ`. -/
def eval {k : ℕ} : ArithTerm k → (Fin k → ℕ) → ℕ
  | var i, x => x i
  | const c, _ => c
  | add t₁ t₂, x => t₁.eval x + t₂.eval x
  | sub t₁ t₂, x => t₁.eval x - t₂.eval x
  | mul t₁ t₂, x => t₁.eval x * t₂.eval x
  | div t₁ t₂, x => t₁.eval x / t₂.eval x
  | twoPow t, x => 2 ^ t.eval x

/-- Definitional unfolding of `PaperLib.Nat.ArithTerm.eval`. -/
theorem eval_def {k : ℕ} (t : ArithTerm k) (x : Fin k → ℕ) :
    t.eval x =
      match t with
      | var i => x i | const c => c | add t₁ t₂ => t₁.eval x + t₂.eval x
      | sub t₁ t₂ => t₁.eval x - t₂.eval x | mul t₁ t₂ => t₁.eval x * t₂.eval x
      | div t₁ t₂ => t₁.eval x / t₂.eval x | twoPow t => 2 ^ t.eval x := by
  cases t <;> rfl

@[simp, grind =] theorem eval_var {k : ℕ} (i : Fin k) (x : Fin k → ℕ) :
    (var i).eval x = x i := by rfl

@[simp, grind =] theorem eval_const {k : ℕ} (c : ℕ) (x : Fin k → ℕ) :
    (const c : ArithTerm k).eval x = c := by rfl

@[simp, grind =] theorem eval_add {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℕ) :
    (add t₁ t₂).eval x = t₁.eval x + t₂.eval x := by rfl

@[simp, grind =] theorem eval_sub {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℕ) :
    (sub t₁ t₂).eval x = t₁.eval x - t₂.eval x := by rfl

@[simp, grind =] theorem eval_mul {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℕ) :
    (mul t₁ t₂).eval x = t₁.eval x * t₂.eval x := by rfl

@[simp, grind =] theorem eval_div {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℕ) :
    (div t₁ t₂).eval x = t₁.eval x / t₂.eval x := by rfl

@[simp, grind =] theorem eval_twoPow {k : ℕ} (t : ArithTerm k) (x : Fin k → ℕ) :
    (twoPow t).eval x = 2 ^ t.eval x := by rfl

/-- Pointwise congruence for `PaperLib.Nat.ArithTerm.eval`. -/
theorem eval_congr {k : ℕ} (t : ArithTerm k) {x y : Fin k → ℕ} (h : ∀ i, x i = y i) :
    t.eval x = t.eval y := congrArg t.eval (funext h)

/-- Simultaneous substitution of `σ : Fin m → PaperLib.Nat.ArithTerm k` into
`t : PaperLib.Nat.ArithTerm m`. -/
def subst {m k : ℕ} (t : ArithTerm m) (σ : Fin m → ArithTerm k) : ArithTerm k :=
  match t with
  | var i => σ i
  | const c => const c
  | add t₁ t₂ => add (t₁.subst σ) (t₂.subst σ)
  | sub t₁ t₂ => sub (t₁.subst σ) (t₂.subst σ)
  | mul t₁ t₂ => mul (t₁.subst σ) (t₂.subst σ)
  | div t₁ t₂ => div (t₁.subst σ) (t₂.subst σ)
  | twoPow t => twoPow (t.subst σ)

/-- Definitional unfolding of `PaperLib.Nat.ArithTerm.subst`. -/
theorem subst_def {m k : ℕ} (t : ArithTerm m) (σ : Fin m → ArithTerm k) :
    t.subst σ =
      match t with
      | var i => σ i | const c => const c | add t₁ t₂ => add (t₁.subst σ) (t₂.subst σ)
      | sub t₁ t₂ => sub (t₁.subst σ) (t₂.subst σ) | mul t₁ t₂ => mul (t₁.subst σ) (t₂.subst σ)
      | div t₁ t₂ => div (t₁.subst σ) (t₂.subst σ) | twoPow t => twoPow (t.subst σ) := by
  cases t <;> rfl

@[simp, grind =] theorem subst_var {m k : ℕ} (i : Fin m) (σ : Fin m → ArithTerm k) :
    (var i).subst σ = σ i := by rfl

@[simp, grind =] theorem subst_const {m k : ℕ} (c : ℕ) (σ : Fin m → ArithTerm k) :
    (const c : ArithTerm m).subst σ = const c := by rfl

@[simp, grind =] theorem subst_add {m k : ℕ} (t₁ t₂ : ArithTerm m) (σ : Fin m → ArithTerm k) :
    (add t₁ t₂).subst σ = add (t₁.subst σ) (t₂.subst σ) := by rfl

@[simp, grind =] theorem subst_sub {m k : ℕ} (t₁ t₂ : ArithTerm m) (σ : Fin m → ArithTerm k) :
    (sub t₁ t₂).subst σ = sub (t₁.subst σ) (t₂.subst σ) := by rfl

@[simp, grind =] theorem subst_mul {m k : ℕ} (t₁ t₂ : ArithTerm m) (σ : Fin m → ArithTerm k) :
    (mul t₁ t₂).subst σ = mul (t₁.subst σ) (t₂.subst σ) := by rfl

@[simp, grind =] theorem subst_div {m k : ℕ} (t₁ t₂ : ArithTerm m) (σ : Fin m → ArithTerm k) :
    (div t₁ t₂).subst σ = div (t₁.subst σ) (t₂.subst σ) := by rfl

@[simp, grind =] theorem subst_twoPow {m k : ℕ} (t : ArithTerm m) (σ : Fin m → ArithTerm k) :
    (twoPow t).subst σ = twoPow (t.subst σ) := by rfl

/-- Evaluating `t.subst σ` at `x` agrees with evaluating `t` at `fun i ↦ (σ i).eval x`. -/
@[simp, grind =] theorem eval_subst {m k : ℕ} (t : ArithTerm m) (σ : Fin m → ArithTerm k)
    (x : Fin k → ℕ) : (t.subst σ).eval x = t.eval fun i ↦ (σ i).eval x := by
  induction t <;> simp [*]

@[simp, grind =] theorem subst_id {k : ℕ} (t : ArithTerm k) : t.subst var = t := by
  induction t <;> simp [*]

/-- Associativity of simultaneous substitution on `PaperLib.Nat.ArithTerm`. -/
theorem subst_comp {m n k : ℕ} (t : ArithTerm m) (σ : Fin m → ArithTerm n)
    (τ : Fin n → ArithTerm k) : (t.subst σ).subst τ = t.subst fun i ↦ (σ i).subst τ := by
  induction t <;> simp [*]

/-! ### Guards Against Division by Zero and Truncated-Subtraction Underflow -/

/-- Recursive domain guard ensuring that every division subterm `div t₁ t₂` occurring in `t` has
a strictly positive divisor `0 < t₂.eval x` at assignment `x`. -/
def WellDefinedAt {k : ℕ} : ArithTerm k → (Fin k → ℕ) → Prop
  | var _, _ => True
  | const _, _ => True
  | add t₁ t₂, x => t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x
  | sub t₁ t₂, x => t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x
  | mul t₁ t₂, x => t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x
  | div t₁ t₂, x => t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x ∧ 0 < t₂.eval x
  | twoPow t, x => t.WellDefinedAt x

/-- Definitional unfolding of `PaperLib.Nat.ArithTerm.WellDefinedAt`. -/
theorem wellDefinedAt_def {k : ℕ} (t : ArithTerm k) (x : Fin k → ℕ) :
    t.WellDefinedAt x =
      match t with
      | var _ => True | const _ => True
      | add t₁ t₂ => t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x
      | sub t₁ t₂ => t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x
      | mul t₁ t₂ => t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x
      | div t₁ t₂ => t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x ∧ 0 < t₂.eval x
      | twoPow t => t.WellDefinedAt x := by
  cases t <;> rfl

@[simp, grind =] theorem wellDefinedAt_var {k : ℕ} (i : Fin k) (x : Fin k → ℕ) :
    (var i).WellDefinedAt x ↔ True := Iff.rfl

@[simp, grind =] theorem wellDefinedAt_const {k : ℕ} (c : ℕ) (x : Fin k → ℕ) :
    (const c : ArithTerm k).WellDefinedAt x ↔ True := Iff.rfl

@[simp, grind =] theorem wellDefinedAt_add {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℕ) :
    (add t₁ t₂).WellDefinedAt x ↔ t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x := Iff.rfl

@[simp, grind =] theorem wellDefinedAt_sub {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℕ) :
    (sub t₁ t₂).WellDefinedAt x ↔ t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x := Iff.rfl

@[simp, grind =] theorem wellDefinedAt_mul {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℕ) :
    (mul t₁ t₂).WellDefinedAt x ↔ t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x := Iff.rfl

@[simp, grind =] theorem wellDefinedAt_div {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℕ) :
    (div t₁ t₂).WellDefinedAt x ↔
      t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x ∧ 0 < t₂.eval x := Iff.rfl

@[simp, grind =] theorem wellDefinedAt_twoPow {k : ℕ} (t : ArithTerm k) (x : Fin k → ℕ) :
    (twoPow t).WellDefinedAt x ↔ t.WellDefinedAt x := Iff.rfl

/-- Simultaneous substitution preserves `WellDefinedAt` whenever each substituted term `σ i` is
well-defined at `x` and `t` is well-defined at `fun i ↦ (σ i).eval x`. -/
theorem WellDefinedAt.subst {m k : ℕ} {t : ArithTerm m} {σ : Fin m → ArithTerm k} {x : Fin k → ℕ}
    (ht : t.WellDefinedAt fun i ↦ (σ i).eval x) (hσ : ∀ i, (σ i).WellDefinedAt x) :
    (t.subst σ).WellDefinedAt x := by
  induction t with
  | var i => exact hσ i
  | const _ => trivial
  | add _ _ ih₁ ih₂ | sub _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩
  | div _ _ ih₁ ih₂ => refine ⟨ih₁ ht.1, ih₂ ht.2.1, ?_⟩; rw [eval_subst]; exact ht.2.2
  | twoPow _ ih => exact ih ht

/-- Recursive guard ensuring that every subtraction subterm `sub t₁ t₂` occurring in `t` satisfies
`t₂.eval x ≤ t₁.eval x` at assignment `x`, so truncated subtraction agrees with exact integer
subtraction. -/
def NoUnderflowAt {k : ℕ} : ArithTerm k → (Fin k → ℕ) → Prop
  | var _, _ => True
  | const _, _ => True
  | add t₁ t₂, x => t₁.NoUnderflowAt x ∧ t₂.NoUnderflowAt x
  | sub t₁ t₂, x => t₁.NoUnderflowAt x ∧ t₂.NoUnderflowAt x ∧ t₂.eval x ≤ t₁.eval x
  | mul t₁ t₂, x => t₁.NoUnderflowAt x ∧ t₂.NoUnderflowAt x
  | div t₁ t₂, x => t₁.NoUnderflowAt x ∧ t₂.NoUnderflowAt x
  | twoPow t, x => t.NoUnderflowAt x

/-- Definitional unfolding of `PaperLib.Nat.ArithTerm.NoUnderflowAt`. -/
theorem noUnderflowAt_def {k : ℕ} (t : ArithTerm k) (x : Fin k → ℕ) :
    t.NoUnderflowAt x =
      match t with
      | var _ => True | const _ => True
      | add t₁ t₂ => t₁.NoUnderflowAt x ∧ t₂.NoUnderflowAt x
      | sub t₁ t₂ => t₁.NoUnderflowAt x ∧ t₂.NoUnderflowAt x ∧ t₂.eval x ≤ t₁.eval x
      | mul t₁ t₂ => t₁.NoUnderflowAt x ∧ t₂.NoUnderflowAt x
      | div t₁ t₂ => t₁.NoUnderflowAt x ∧ t₂.NoUnderflowAt x
      | twoPow t => t.NoUnderflowAt x := by
  cases t <;> rfl

@[simp, grind =] theorem noUnderflowAt_var {k : ℕ} (i : Fin k) (x : Fin k → ℕ) :
    (var i).NoUnderflowAt x ↔ True := Iff.rfl

@[simp, grind =] theorem noUnderflowAt_const {k : ℕ} (c : ℕ) (x : Fin k → ℕ) :
    (const c : ArithTerm k).NoUnderflowAt x ↔ True := Iff.rfl

@[simp, grind =] theorem noUnderflowAt_add {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℕ) :
    (add t₁ t₂).NoUnderflowAt x ↔ t₁.NoUnderflowAt x ∧ t₂.NoUnderflowAt x := Iff.rfl

@[simp, grind =] theorem noUnderflowAt_sub {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℕ) :
    (sub t₁ t₂).NoUnderflowAt x ↔
      t₁.NoUnderflowAt x ∧ t₂.NoUnderflowAt x ∧ t₂.eval x ≤ t₁.eval x := Iff.rfl

@[simp, grind =] theorem noUnderflowAt_mul {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℕ) :
    (mul t₁ t₂).NoUnderflowAt x ↔ t₁.NoUnderflowAt x ∧ t₂.NoUnderflowAt x := Iff.rfl

@[simp, grind =] theorem noUnderflowAt_div {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℕ) :
    (div t₁ t₂).NoUnderflowAt x ↔ t₁.NoUnderflowAt x ∧ t₂.NoUnderflowAt x := Iff.rfl

@[simp, grind =] theorem noUnderflowAt_twoPow {k : ℕ} (t : ArithTerm k) (x : Fin k → ℕ) :
    (twoPow t).NoUnderflowAt x ↔ t.NoUnderflowAt x := Iff.rfl

/-- Simultaneous substitution preserves `NoUnderflowAt` whenever each substituted term `σ i` has no
underflow at `x` and `t` has no underflow at `fun i ↦ (σ i).eval x`. -/
theorem NoUnderflowAt.subst {m k : ℕ} {t : ArithTerm m} {σ : Fin m → ArithTerm k} {x : Fin k → ℕ}
    (ht : t.NoUnderflowAt fun i ↦ (σ i).eval x) (hσ : ∀ i, (σ i).NoUnderflowAt x) :
    (t.subst σ).NoUnderflowAt x := by
  induction t with
  | var i => exact hσ i
  | const _ => trivial
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ | div _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩
  | sub _ _ ih₁ ih₂ => refine ⟨ih₁ ht.1, ih₂ ht.2.1, ?_⟩; rw [eval_subst, eval_subst]; exact ht.2.2
  | twoPow _ ih => exact ih ht

/-! ### Constant-Free Terms and Constant Elimination for `k ≥ 1` -/

/-- Syntactic predicate asserting that `t : PaperLib.Nat.ArithTerm k` contains no `const`
literals. -/
def IsConstFree {k : ℕ} : ArithTerm k → Prop
  | var _ => True
  | const _ => False
  | add t₁ t₂ => t₁.IsConstFree ∧ t₂.IsConstFree
  | sub t₁ t₂ => t₁.IsConstFree ∧ t₂.IsConstFree
  | mul t₁ t₂ => t₁.IsConstFree ∧ t₂.IsConstFree
  | div t₁ t₂ => t₁.IsConstFree ∧ t₂.IsConstFree
  | twoPow t => t.IsConstFree

/-- Definitional unfolding of `PaperLib.Nat.ArithTerm.IsConstFree`. -/
theorem isConstFree_def {k : ℕ} (t : ArithTerm k) :
    t.IsConstFree =
      match t with
      | var _ => True | const _ => False
      | add t₁ t₂ => t₁.IsConstFree ∧ t₂.IsConstFree
      | sub t₁ t₂ => t₁.IsConstFree ∧ t₂.IsConstFree
      | mul t₁ t₂ => t₁.IsConstFree ∧ t₂.IsConstFree
      | div t₁ t₂ => t₁.IsConstFree ∧ t₂.IsConstFree
      | twoPow t => t.IsConstFree := by
  cases t <;> rfl

@[simp, grind =] theorem isConstFree_var {k : ℕ} (i : Fin k) : (var i).IsConstFree ↔ True := Iff.rfl

@[simp, grind =] theorem isConstFree_const {k : ℕ} (c : ℕ) :
    (const c : ArithTerm k).IsConstFree ↔ False := Iff.rfl

@[simp, grind =] theorem isConstFree_add {k : ℕ} (t₁ t₂ : ArithTerm k) :
    (add t₁ t₂).IsConstFree ↔ t₁.IsConstFree ∧ t₂.IsConstFree := Iff.rfl

@[simp, grind =] theorem isConstFree_sub {k : ℕ} (t₁ t₂ : ArithTerm k) :
    (sub t₁ t₂).IsConstFree ↔ t₁.IsConstFree ∧ t₂.IsConstFree := Iff.rfl

@[simp, grind =] theorem isConstFree_mul {k : ℕ} (t₁ t₂ : ArithTerm k) :
    (mul t₁ t₂).IsConstFree ↔ t₁.IsConstFree ∧ t₂.IsConstFree := Iff.rfl

@[simp, grind =] theorem isConstFree_div {k : ℕ} (t₁ t₂ : ArithTerm k) :
    (div t₁ t₂).IsConstFree ↔ t₁.IsConstFree ∧ t₂.IsConstFree := Iff.rfl

@[simp, grind =] theorem isConstFree_twoPow {k : ℕ} (t : ArithTerm k) :
    (twoPow t).IsConstFree ↔ t.IsConstFree := Iff.rfl

private def constFreeNat {k : ℕ} (hk : 1 ≤ k) : ℕ → ArithTerm k
  | 0 => sub (var ⟨0, hk⟩) (var ⟨0, hk⟩)
  | c + 1 => add (constFreeNat hk c) (twoPow (sub (var ⟨0, hk⟩) (var ⟨0, hk⟩)))

private lemma constFreeNat_spec {k : ℕ} (hk : 1 ≤ k) (c : ℕ) :
    (constFreeNat hk c).IsConstFree ∧
      ∀ x, (constFreeNat hk c).eval x = c ∧
        (constFreeNat hk c).WellDefinedAt x ∧
        (constFreeNat hk c).NoUnderflowAt x := by
  induction c with
  | zero => simp [constFreeNat]
  | succ c ih =>
    refine ⟨⟨ih.1, by simp⟩, fun x ↦ ?_⟩
    obtain ⟨heval, hwd, hnu⟩ := ih.2 x
    simp [constFreeNat, heval, hwd, hnu]

private def elimConsts {k : ℕ} (hk : 1 ≤ k) : ArithTerm k → ArithTerm k
  | var i => var i
  | const c => constFreeNat hk c
  | add t₁ t₂ => add (elimConsts hk t₁) (elimConsts hk t₂)
  | sub t₁ t₂ => sub (elimConsts hk t₁) (elimConsts hk t₂)
  | mul t₁ t₂ => mul (elimConsts hk t₁) (elimConsts hk t₂)
  | div t₁ t₂ => div (elimConsts hk t₁) (elimConsts hk t₂)
  | twoPow t => twoPow (elimConsts hk t)

/-- Whenever `1 ≤ k`, every `t : PaperLib.Nat.ArithTerm k` is equivalent in evaluation,
`WellDefinedAt`, and `NoUnderflowAt` at all inputs to a constant-free term constructed using
`x_0 - x_0` and `2 ^ (x_0 - x_0)`. -/
theorem exists_isConstFree_eq_eval {k : ℕ} (hk : 1 ≤ k) (t : ArithTerm k) :
    ∃ t' : ArithTerm k, t'.IsConstFree ∧
      ∀ x, t'.eval x = t.eval x ∧
        (t'.WellDefinedAt x ↔ t.WellDefinedAt x) ∧
        (t'.NoUnderflowAt x ↔ t.NoUnderflowAt x) := by
  refine ⟨elimConsts hk t, ?_, ?_⟩
  · induction t with
    | var _ => trivial
    | const c => exact (constFreeNat_spec hk c).1
    | add _ _ ih₁ ih₂ | sub _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ | div _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
    | twoPow _ ih => exact ih
  · induction t with
    | var _ => intro x; simp [elimConsts]
    | const c =>
      intro x; obtain ⟨heval, hwd, hnu⟩ := (constFreeNat_spec hk c).2 x
      simp [elimConsts, heval, hwd, hnu]
    | add _ _ ih₁ ih₂ | sub _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ | div _ _ ih₁ ih₂ =>
      intro x; obtain ⟨e₁, w₁, u₁⟩ := ih₁ x; obtain ⟨e₂, w₂, u₂⟩ := ih₂ x
      simp [elimConsts, e₁, e₂, w₁, w₂, u₁, u₂]
    | twoPow _ ih =>
      intro x; obtain ⟨e, w, u⟩ := ih x; simp [elimConsts, e, w, u]

/-! ### Derived Combinators and Two-Variable Exponentiation on `PaperLib.Nat.ArithTerm` -/

/-- Natural-number remainder combinator `t₁ - t₂ * (t₁ / t₂)` on `PaperLib.Nat.ArithTerm`. -/
def mod {k : ℕ} (t₁ t₂ : ArithTerm k) : ArithTerm k := t₁.sub (t₂.mul (t₁.div t₂))

/-- Definitional unfolding of `PaperLib.Nat.ArithTerm.mod`. -/
theorem mod_def {k : ℕ} (t₁ t₂ : ArithTerm k) :
    mod t₁ t₂ = t₁.sub (t₂.mul (t₁.div t₂)) := by rfl

@[simp, grind =] theorem eval_mod {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℕ) :
    (mod t₁ t₂).eval x = t₁.eval x % t₂.eval x := by
  simp only [mod, eval_sub, eval_mul, eval_div]
  have := _root_.Nat.div_add_mod (t₁.eval x) (t₂.eval x); omega

@[simp, grind =] theorem wellDefinedAt_mod {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℕ) :
    (mod t₁ t₂).WellDefinedAt x ↔
      t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x ∧ 0 < t₂.eval x := by
  simp only [mod, wellDefinedAt_sub, wellDefinedAt_mul, wellDefinedAt_div]; tauto

@[simp, grind =] theorem noUnderflowAt_mod {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℕ) :
    (mod t₁ t₂).NoUnderflowAt x ↔ t₁.NoUnderflowAt x ∧ t₂.NoUnderflowAt x := by
  simp only [mod, noUnderflowAt_sub, noUnderflowAt_mul, noUnderflowAt_div, eval_mul, eval_div]
  have hle : t₂.eval x * (t₁.eval x / t₂.eval x) ≤ t₁.eval x := _root_.Nat.mul_div_le _ _
  tauto

/-- Fixed natural-exponent power `t ^ n` constructed by iterated multiplication in
`PaperLib.Nat.ArithTerm`. -/
def npow {k : ℕ} (t : ArithTerm k) : ℕ → ArithTerm k
  | 0 => const 1
  | n + 1 => mul (npow t n) t

/-- Definitional unfolding of `PaperLib.Nat.ArithTerm.npow`. -/
theorem npow_def {k : ℕ} (t : ArithTerm k) (n : ℕ) :
    t.npow n = match n with | 0 => const 1 | n + 1 => mul (t.npow n) t := by cases n <;> rfl

@[simp, grind =] theorem eval_npow {k : ℕ} (t : ArithTerm k) (n : ℕ) (x : Fin k → ℕ) :
    (t.npow n).eval x = t.eval x ^ n := by
  induction n with | zero => simp [npow] | succ n ih => simp [npow, ih, _root_.Nat.pow_succ]

@[simp, grind =] theorem wellDefinedAt_npow {k : ℕ} (t : ArithTerm k) (n : ℕ) (x : Fin k → ℕ) :
    (t.npow n).WellDefinedAt x ↔ n = 0 ∨ t.WellDefinedAt x := by
  induction n with
  | zero => simp [npow]
  | succ _ ih =>
    simp only [npow, wellDefinedAt_mul, ih, _root_.Nat.add_one_ne_zero, false_or]; tauto

/-- If `t` is well-defined at `x`, then `t.npow n` is well-defined at `x` for every `n : ℕ`. -/
theorem WellDefinedAt.npow {k : ℕ} {t : ArithTerm k} {x : Fin k → ℕ} (ht : t.WellDefinedAt x)
    (n : ℕ) : (t.npow n).WellDefinedAt x := (wellDefinedAt_npow t n x).2 (.inr ht)

@[simp, grind =] theorem noUnderflowAt_npow {k : ℕ} (t : ArithTerm k) (n : ℕ) (x : Fin k → ℕ) :
    (t.npow n).NoUnderflowAt x ↔ n = 0 ∨ t.NoUnderflowAt x := by
  induction n with
  | zero => simp [npow]
  | succ _ ih =>
    simp only [npow, noUnderflowAt_mul, ih, _root_.Nat.add_one_ne_zero, false_or]; tauto

/-- If `t` has no underflow at `x`, then `t.npow n` has no underflow at `x` for every `n : ℕ`. -/
theorem NoUnderflowAt.npow {k : ℕ} {t : ArithTerm k} {x : Fin k → ℕ} (ht : t.NoUnderflowAt x)
    (n : ℕ) : (t.npow n).NoUnderflowAt x := (noUnderflowAt_npow t n x).2 (.inr ht)

/-- Finite indexed sum `∑ i : Fin n, f i` of natural-number arithmetic terms. -/
def finSum {k : ℕ} : ∀ {n : ℕ}, (Fin n → ArithTerm k) → ArithTerm k
  | 0, _ => const 0
  | n + 1, f => add (finSum fun i ↦ f i.castSucc) (f (Fin.last n))

/-- Definitional unfolding of `PaperLib.Nat.ArithTerm.finSum`. -/
theorem finSum_def {k n : ℕ} (f : Fin n → ArithTerm k) :
    finSum f =
      match n, f with
      | 0, _ => const 0
      | m + 1, g => add (finSum fun i ↦ g i.castSucc) (g (Fin.last m)) := by cases n <;> rfl

@[simp, grind =] theorem eval_finSum {k n : ℕ} (f : Fin n → ArithTerm k) (x : Fin k → ℕ) :
    (finSum f).eval x = ∑ i, (f i).eval x := by
  induction n with | zero => simp [finSum] | succ n ih => simp [finSum, ih, Fin.sum_univ_castSucc]

@[simp, grind =] theorem wellDefinedAt_finSum {k n : ℕ} (f : Fin n → ArithTerm k) (x : Fin k → ℕ) :
    (finSum f).WellDefinedAt x ↔ ∀ i, (f i).WellDefinedAt x := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, wellDefinedAt_add, ih]
    exact ⟨fun h i ↦ Fin.lastCases h.2 h.1 i, fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last n)⟩⟩

@[simp, grind =] theorem noUnderflowAt_finSum {k n : ℕ} (f : Fin n → ArithTerm k) (x : Fin k → ℕ) :
    (finSum f).NoUnderflowAt x ↔ ∀ i, (f i).NoUnderflowAt x := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, noUnderflowAt_add, ih]
    exact ⟨fun h i ↦ Fin.lastCases h.2 h.1 i, fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last n)⟩⟩

/-- Sum of a list of natural-number arithmetic terms. -/
def listSum {k : ℕ} : List (ArithTerm k) → ArithTerm k
  | [] => const 0
  | t :: L => add t (listSum L)

/-- Definitional unfolding of `PaperLib.Nat.ArithTerm.listSum`. -/
theorem listSum_def {k : ℕ} (L : List (ArithTerm k)) :
    listSum L = match L with | [] => const 0 | t :: L => add t (listSum L) := by cases L <;> rfl

@[simp, grind =] theorem eval_listSum {k : ℕ} (L : List (ArithTerm k)) (x : Fin k → ℕ) :
    (listSum L).eval x = (L.map fun t ↦ t.eval x).sum := by
  induction L with | nil => simp [listSum] | cons _ _ ih => simp [listSum, ih]

@[simp, grind =] theorem wellDefinedAt_listSum {k : ℕ} (L : List (ArithTerm k)) (x : Fin k → ℕ) :
    (listSum L).WellDefinedAt x ↔ ∀ t ∈ L, t.WellDefinedAt x := by
  induction L with | nil => simp [listSum] | cons _ _ ih => simp [listSum, ih]

@[simp, grind =] theorem noUnderflowAt_listSum {k : ℕ} (L : List (ArithTerm k)) (x : Fin k → ℕ) :
    (listSum L).NoUnderflowAt x ↔ ∀ t ∈ L, t.NoUnderflowAt x := by
  induction L with | nil => simp [listSum] | cons _ _ ih => simp [listSum, ih]

/-- Finite indexed product `∏ i : Fin n, f i` of natural-number arithmetic terms. -/
def finProd {k : ℕ} : ∀ {n : ℕ}, (Fin n → ArithTerm k) → ArithTerm k
  | 0, _ => const 1
  | n + 1, f => mul (finProd fun i ↦ f i.castSucc) (f (Fin.last n))

/-- Definitional unfolding of `PaperLib.Nat.ArithTerm.finProd`. -/
theorem finProd_def {k n : ℕ} (f : Fin n → ArithTerm k) :
    finProd f =
      match n, f with
      | 0, _ => const 1
      | m + 1, g => mul (finProd fun i ↦ g i.castSucc) (g (Fin.last m)) := by cases n <;> rfl

@[simp, grind =] theorem eval_finProd {k n : ℕ} (f : Fin n → ArithTerm k) (x : Fin k → ℕ) :
    (finProd f).eval x = ∏ i, (f i).eval x := by
  induction n with
  | zero => simp [finProd]
  | succ n ih => simp [finProd, ih, Fin.prod_univ_castSucc]

@[simp, grind =] theorem wellDefinedAt_finProd {k n : ℕ} (f : Fin n → ArithTerm k) (x : Fin k → ℕ) :
    (finProd f).WellDefinedAt x ↔ ∀ i, (f i).WellDefinedAt x := by
  induction n with
  | zero => simp [finProd]
  | succ n ih =>
    simp only [finProd, wellDefinedAt_mul, ih]
    exact ⟨fun h i ↦ Fin.lastCases h.2 h.1 i, fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last n)⟩⟩

@[simp, grind =] theorem noUnderflowAt_finProd {k n : ℕ} (f : Fin n → ArithTerm k) (x : Fin k → ℕ) :
    (finProd f).NoUnderflowAt x ↔ ∀ i, (f i).NoUnderflowAt x := by
  induction n with
  | zero => simp [finProd]
  | succ n ih =>
    simp only [finProd, noUnderflowAt_mul, ih]
    exact ⟨fun h i ↦ Fin.lastCases h.2 h.1 i, fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last n)⟩⟩

/-- Two-variable exponentiation combinator `t₁ ^ t₂` on `PaperLib.Nat.ArithTerm`, constructed
without division by zero or subtraction underflow via `B := (t₁ + 1) * (t₂ + 1)` and
`2 ^ (B * t₂) % (2 ^ B - t₁)`. -/
def pow {k : ℕ} (t₁ t₂ : ArithTerm k) : ArithTerm k :=
  let B := mul (add t₁ (const 1)) (add t₂ (const 1))
  mod (twoPow (mul B t₂)) (sub (twoPow B) t₁)

/-- Definitional unfolding of `PaperLib.Nat.ArithTerm.pow`. -/
theorem pow_def {k : ℕ} (t₁ t₂ : ArithTerm k) :
    pow t₁ t₂ =
      mod (twoPow (mul (mul (add t₁ (const 1)) (add t₂ (const 1))) t₂))
        (sub (twoPow (mul (add t₁ (const 1)) (add t₂ (const 1)))) t₁) := by rfl

/-- `PaperLib.Nat.ArithTerm.pow t₁ t₂` evaluates unconditionally to `t₁.eval x ^ t₂.eval x`. -/
@[simp, grind =] theorem eval_pow {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℕ) :
    (pow t₁ t₂).eval x = t₁.eval x ^ t₂.eval x := by
  simp only [pow, eval_mod, eval_twoPow, eval_mul, eval_add, eval_const, eval_sub]
  exact two_pow_mul_mod_two_pow_sub_eq_pow (t₁.eval x) (t₂.eval x)

/-- `PaperLib.Nat.ArithTerm.pow t₁ t₂` is well-defined at `x` iff both `t₁` and `t₂` are
well-defined at `x`. -/
@[simp, grind =] theorem wellDefinedAt_pow {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℕ) :
    (pow t₁ t₂).WellDefinedAt x ↔ t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x := by
  simp only [pow, wellDefinedAt_mod, wellDefinedAt_twoPow, wellDefinedAt_mul, wellDefinedAt_add,
    wellDefinedAt_const, wellDefinedAt_sub, eval_sub, eval_twoPow, eval_mul, eval_add, eval_const]
  have hpos : 0 < 2 ^ ((t₁.eval x + 1) * (t₂.eval x + 1)) - t₁.eval x := by
    have := lt_two_pow_add_one_mul_add_one (t₁.eval x) (t₂.eval x); omega
  tauto

/-- `PaperLib.Nat.ArithTerm.pow t₁ t₂` has no subtraction underflow at `x` iff both `t₁` and `t₂`
have no underflow at `x`. -/
@[simp, grind =] theorem noUnderflowAt_pow {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℕ) :
    (pow t₁ t₂).NoUnderflowAt x ↔ t₁.NoUnderflowAt x ∧ t₂.NoUnderflowAt x := by
  simp only [pow, noUnderflowAt_mod, noUnderflowAt_twoPow, noUnderflowAt_mul, noUnderflowAt_add,
    noUnderflowAt_const, noUnderflowAt_sub, eval_twoPow, eval_mul, eval_add, eval_const]
  have hle : t₁.eval x ≤ 2 ^ ((t₁.eval x + 1) * (t₂.eval x + 1)) :=
    (lt_two_pow_add_one_mul_add_one (t₁.eval x) (t₂.eval x)).le
  tauto

/-! ### Kalmár Elementary Closure of Mazzanti Arithmetic Terms -/

/-- Every Mazzanti arithmetic term `t : PaperLib.Nat.ArithTerm k` defines a multivariate Kalmár
elementary function on `List.Vector ℕ k`. -/
theorem kalmarElementary {k : ℕ} (t : ArithTerm k) :
    _root_.Nat.KalmarElementary fun v : List.Vector ℕ k ↦ t.eval v.get := by
  rw [_root_.Nat.kalmarElementary_iff]
  induction t with
  | var i => exact _root_.Nat.GrzegorczykRec.get i
  | const c => exact _root_.Nat.GrzegorczykRec.const c
  | add _ _ ih₁ ih₂ =>
    exact (_root_.Nat.kalmarElementary₂_iff.1 _root_.Nat.kalmarElementary₂_add).comp₂ ih₁ ih₂
  | sub _ _ ih₁ ih₂ =>
    exact (_root_.Nat.kalmarElementary₂_iff.1 _root_.Nat.kalmarElementary₂_sub).comp₂ ih₁ ih₂
  | mul _ _ ih₁ ih₂ =>
    exact (_root_.Nat.kalmarElementary₂_iff.1 _root_.Nat.kalmarElementary₂_mul).comp₂ ih₁ ih₂
  | div _ _ ih₁ ih₂ =>
    exact (_root_.Nat.kalmarElementary₂_iff.1 _root_.Nat.kalmarElementary₂_div).comp₂ ih₁ ih₂
  | twoPow _ ih =>
    exact (_root_.Nat.kalmarElementary₁_iff.1 _root_.Nat.kalmarElementary₁_two_pow).comp₁ ih

end ArithTerm

/-- A function `f : (Fin k → ℕ) → ℕ` is representable by a Mazzanti arithmetic term if some
`t : PaperLib.Nat.ArithTerm k` evaluates to `f` at every input without division by zero or
subtraction underflow. -/
def IsArithTermRepresentable {k : ℕ} (f : (Fin k → ℕ) → ℕ) : Prop :=
  ∃ t : ArithTerm k, ∀ x, t.WellDefinedAt x ∧ t.NoUnderflowAt x ∧ t.eval x = f x

/-- Definitional unfolding of `PaperLib.Nat.IsArithTermRepresentable`. -/
theorem isArithTermRepresentable_def {k : ℕ} (f : (Fin k → ℕ) → ℕ) :
    IsArithTermRepresentable f =
      ∃ t : ArithTerm k, ∀ x, t.WellDefinedAt x ∧ t.NoUnderflowAt x ∧ t.eval x = f x := by rfl

@[grind =] theorem isArithTermRepresentable_iff {k : ℕ} {f : (Fin k → ℕ) → ℕ} :
    IsArithTermRepresentable f ↔
      ∃ t : ArithTerm k, ∀ x, t.WellDefinedAt x ∧ t.NoUnderflowAt x ∧ t.eval x = f x := Iff.rfl

/-- Every function representable by a Mazzanti arithmetic term is Kalmár elementary on
`List.Vector ℕ k`. -/
theorem IsArithTermRepresentable.kalmarElementary {k : ℕ} {f : (Fin k → ℕ) → ℕ}
    (hf : IsArithTermRepresentable f) :
    _root_.Nat.KalmarElementary fun v : List.Vector ℕ k ↦ f v.get := by
  obtain ⟨t, ht⟩ := hf
  exact _root_.Nat.kalmarElementary_iff.2
    ((_root_.Nat.kalmarElementary_iff.1 t.kalmarElementary).of_eq fun v ↦ (ht v.get).2.2)

/-- Two-variable natural-number exponentiation `(x 0) ^ (x 1)` is representable by a Mazzanti
arithmetic term without division by zero or subtraction underflow. -/
theorem isArithTermRepresentable_pow :
    IsArithTermRepresentable fun x : Fin 2 → ℕ ↦ x 0 ^ x 1 :=
  ⟨ArithTerm.pow (.var 0) (.var 1), fun x ↦ by simp⟩

/-- The unary iterated base-`2` exponential tower `Nat.expTowerTwo` is not representable by any
Mazzanti arithmetic term. -/
theorem not_isArithTermRepresentable_expTowerTwo :
    ¬ IsArithTermRepresentable fun x : Fin 1 → ℕ ↦ _root_.Nat.expTowerTwo (x 0) := by
  intro hf
  exact _root_.Nat.not_kalmarElementary₁_expTowerTwo <|
    _root_.Nat.kalmarElementary₁_iff.2 <|
      (_root_.Nat.kalmarElementary_iff.1 hf.kalmarElementary).of_eq fun v ↦ by
        simp [List.Vector.get_zero]

/-- Benchmark witness: at every arity `k`, `div (const 1) (const 0)` fails `WellDefinedAt` at all
assignments. -/
theorem exists_arithTerm_not_wellDefinedAt (k : ℕ) :
    ∃ t : ArithTerm k, ∀ x, ¬ t.WellDefinedAt x :=
  ⟨.div (.const 1) (.const 0), fun _ ↦ by simp⟩

/-- Benchmark witness: at every arity `k`, `sub (const 0) (const 1)` is well-defined everywhere
yet fails `NoUnderflowAt` at all assignments. -/
theorem exists_arithTerm_not_noUnderflowAt (k : ℕ) :
    ∃ t : ArithTerm k, ∀ x, t.WellDefinedAt x ∧ ¬ t.NoUnderflowAt x :=
  ⟨.sub (.const 0) (.const 1), fun _ ↦ by simp⟩

end Nat

namespace Int

/-! ### Rational Floor Characterizations of Euclidean Division and Remainder -/

/-- For any integer `c` and positive integer `n`, Euclidean division `c / n` equals the floor of
the rational quotient `(c : ℚ) / (n : ℚ)`. -/
theorem ediv_eq_floor_rat (c : ℤ) {n : ℤ} (hn : 0 < n) :
    c / n = ⌊(c : ℚ) / (n : ℚ)⌋ := by
  obtain ⟨d, rfl⟩ := _root_.Int.eq_ofNat_of_zero_le hn.le
  push_cast
  exact (Rat.floor_intCast_div_natCast c d).symm

/-- For any integer `c` and positive integer `n`, Euclidean remainder `c % n` equals
`c - n * ⌊(c : ℚ) / (n : ℚ)⌋`. -/
theorem emod_eq_sub_mul_floor_rat (c : ℤ) {n : ℤ} (hn : 0 < n) :
    c % n = c - n * ⌊(c : ℚ) / (n : ℚ)⌋ := by
  rw [← ediv_eq_floor_rat c hn, _root_.Int.emod_def]

/-! ### Integer-Parameter Arithmetic Terms -/

/-- Integer-parameter arithmetic terms in `k` integer variables, built from variable projections,
integer constants, addition, subtraction, multiplication, Euclidean division `ediv`, and base-`2`
exponentiation `twoPow`. -/
inductive ArithTerm (k : ℕ) : Type
  /-- The `i`-th integer input variable `x_i`. -/
  | var (i : Fin k) : ArithTerm k
  /-- Constant integer literal `c`. -/
  | const (c : ℤ) : ArithTerm k
  /-- Sum of two integer arithmetic terms. -/
  | add (t₁ t₂ : ArithTerm k) : ArithTerm k
  /-- Difference of two integer arithmetic terms. -/
  | sub (t₁ t₂ : ArithTerm k) : ArithTerm k
  /-- Product of two integer arithmetic terms. -/
  | mul (t₁ t₂ : ArithTerm k) : ArithTerm k
  /-- Euclidean integer quotient `t₁ / t₂` of two integer arithmetic terms. -/
  | ediv (t₁ t₂ : ArithTerm k) : ArithTerm k
  /-- Base-`2` integer exponential `2 ^ t` of an integer arithmetic term. -/
  | twoPow (t : ArithTerm k) : ArithTerm k
  deriving DecidableEq, Repr

namespace ArithTerm

/-- Default `PaperLib.Int.ArithTerm k` given by `const 0`. -/
instance instInhabited (k : ℕ) : Inhabited (ArithTerm k) := ⟨const 0⟩

/-- `PaperLib.Int.ArithTerm k` is nontrivial, witnessed by `const 0` and `const 1`. -/
instance instNontrivial (k : ℕ) : Nontrivial (ArithTerm k) := ⟨⟨const 0, const 1, by rintro ⟨⟩⟩⟩

/-- Evaluates an integer arithmetic term `t : PaperLib.Int.ArithTerm k` at `x : Fin k → ℤ`,
interpreting `ediv` as `Int.ediv` and `twoPow t` as `(2 : ℤ) ^ (t.eval x).toNat`. -/
def eval {k : ℕ} : ArithTerm k → (Fin k → ℤ) → ℤ
  | var i, x => x i
  | const c, _ => c
  | add t₁ t₂, x => t₁.eval x + t₂.eval x
  | sub t₁ t₂, x => t₁.eval x - t₂.eval x
  | mul t₁ t₂, x => t₁.eval x * t₂.eval x
  | ediv t₁ t₂, x => t₁.eval x / t₂.eval x
  | twoPow t, x => (2 : ℤ) ^ (t.eval x).toNat

/-- Definitional unfolding of `PaperLib.Int.ArithTerm.eval`. -/
theorem eval_def {k : ℕ} (t : ArithTerm k) (x : Fin k → ℤ) :
    t.eval x =
      match t with
      | var i => x i | const c => c | add t₁ t₂ => t₁.eval x + t₂.eval x
      | sub t₁ t₂ => t₁.eval x - t₂.eval x | mul t₁ t₂ => t₁.eval x * t₂.eval x
      | ediv t₁ t₂ => t₁.eval x / t₂.eval x
      | twoPow t => (2 : ℤ) ^ (t.eval x).toNat := by
  cases t <;> rfl

@[simp, grind =] theorem eval_var {k : ℕ} (i : Fin k) (x : Fin k → ℤ) :
    (var i).eval x = x i := by rfl

@[simp, grind =] theorem eval_const {k : ℕ} (c : ℤ) (x : Fin k → ℤ) :
    (const c : ArithTerm k).eval x = c := by rfl

@[simp, grind =] theorem eval_add {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℤ) :
    (add t₁ t₂).eval x = t₁.eval x + t₂.eval x := by rfl

@[simp, grind =] theorem eval_sub {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℤ) :
    (sub t₁ t₂).eval x = t₁.eval x - t₂.eval x := by rfl

@[simp, grind =] theorem eval_mul {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℤ) :
    (mul t₁ t₂).eval x = t₁.eval x * t₂.eval x := by rfl

@[simp, grind =] theorem eval_ediv {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℤ) :
    (ediv t₁ t₂).eval x = t₁.eval x / t₂.eval x := by rfl

@[simp, grind =] theorem eval_twoPow {k : ℕ} (t : ArithTerm k) (x : Fin k → ℤ) :
    (twoPow t).eval x = (2 : ℤ) ^ (t.eval x).toNat := by rfl

/-- Pointwise congruence for `PaperLib.Int.ArithTerm.eval`. -/
theorem eval_congr {k : ℕ} (t : ArithTerm k) {x y : Fin k → ℤ} (h : ∀ i, x i = y i) :
    t.eval x = t.eval y := congrArg t.eval (funext h)

/-- When `0 < t₂.eval x`, `(ediv t₁ t₂).eval x` equals `⌊(t₁.eval x : ℚ) / (t₂.eval x : ℚ)⌋`. -/
theorem eval_ediv_eq_floor_rat {k : ℕ} (t₁ t₂ : ArithTerm k) {x : Fin k → ℤ} (h : 0 < t₂.eval x) :
    (ediv t₁ t₂).eval x = ⌊(t₁.eval x : ℚ) / (t₂.eval x : ℚ)⌋ :=
  ediv_eq_floor_rat (t₁.eval x) h

/-- Simultaneous substitution of `σ : Fin m → PaperLib.Int.ArithTerm k` into
`t : PaperLib.Int.ArithTerm m`. -/
def subst {m k : ℕ} (t : ArithTerm m) (σ : Fin m → ArithTerm k) : ArithTerm k :=
  match t with
  | var i => σ i
  | const c => const c
  | add t₁ t₂ => add (t₁.subst σ) (t₂.subst σ)
  | sub t₁ t₂ => sub (t₁.subst σ) (t₂.subst σ)
  | mul t₁ t₂ => mul (t₁.subst σ) (t₂.subst σ)
  | ediv t₁ t₂ => ediv (t₁.subst σ) (t₂.subst σ)
  | twoPow t => twoPow (t.subst σ)

/-- Definitional unfolding of `PaperLib.Int.ArithTerm.subst`. -/
theorem subst_def {m k : ℕ} (t : ArithTerm m) (σ : Fin m → ArithTerm k) :
    t.subst σ =
      match t with
      | var i => σ i | const c => const c | add t₁ t₂ => add (t₁.subst σ) (t₂.subst σ)
      | sub t₁ t₂ => sub (t₁.subst σ) (t₂.subst σ) | mul t₁ t₂ => mul (t₁.subst σ) (t₂.subst σ)
      | ediv t₁ t₂ => ediv (t₁.subst σ) (t₂.subst σ) | twoPow t => twoPow (t.subst σ) := by
  cases t <;> rfl

@[simp, grind =] theorem subst_var {m k : ℕ} (i : Fin m) (σ : Fin m → ArithTerm k) :
    (var i).subst σ = σ i := by rfl

@[simp, grind =] theorem subst_const {m k : ℕ} (c : ℤ) (σ : Fin m → ArithTerm k) :
    (const c : ArithTerm m).subst σ = const c := by rfl

@[simp, grind =] theorem subst_add {m k : ℕ} (t₁ t₂ : ArithTerm m) (σ : Fin m → ArithTerm k) :
    (add t₁ t₂).subst σ = add (t₁.subst σ) (t₂.subst σ) := by rfl

@[simp, grind =] theorem subst_sub {m k : ℕ} (t₁ t₂ : ArithTerm m) (σ : Fin m → ArithTerm k) :
    (sub t₁ t₂).subst σ = sub (t₁.subst σ) (t₂.subst σ) := by rfl

@[simp, grind =] theorem subst_mul {m k : ℕ} (t₁ t₂ : ArithTerm m) (σ : Fin m → ArithTerm k) :
    (mul t₁ t₂).subst σ = mul (t₁.subst σ) (t₂.subst σ) := by rfl

@[simp, grind =] theorem subst_ediv {m k : ℕ} (t₁ t₂ : ArithTerm m) (σ : Fin m → ArithTerm k) :
    (ediv t₁ t₂).subst σ = ediv (t₁.subst σ) (t₂.subst σ) := by rfl

@[simp, grind =] theorem subst_twoPow {m k : ℕ} (t : ArithTerm m) (σ : Fin m → ArithTerm k) :
    (twoPow t).subst σ = twoPow (t.subst σ) := by rfl

/-- Evaluating `t.subst σ` at `x` agrees with evaluating `t` at `fun i ↦ (σ i).eval x`. -/
@[simp, grind =] theorem eval_subst {m k : ℕ} (t : ArithTerm m) (σ : Fin m → ArithTerm k)
    (x : Fin k → ℤ) : (t.subst σ).eval x = t.eval fun i ↦ (σ i).eval x := by
  induction t <;> simp [*]

@[simp, grind =] theorem subst_id {k : ℕ} (t : ArithTerm k) : t.subst var = t := by
  induction t <;> simp [*]

/-- Associativity of simultaneous substitution on `PaperLib.Int.ArithTerm`. -/
theorem subst_comp {m n k : ℕ} (t : ArithTerm m) (σ : Fin m → ArithTerm n)
    (τ : Fin n → ArithTerm k) : (t.subst σ).subst τ = t.subst fun i ↦ (σ i).subst τ := by
  induction t <;> simp [*]

/-- Recursive domain guard on `PaperLib.Int.ArithTerm` ensuring that every `ediv t₁ t₂` subterm has
a strictly positive divisor `0 < t₂.eval x` and every `twoPow t` subterm has a nonnegative exponent
`0 ≤ t.eval x` at assignment `x`. -/
def WellDefinedAt {k : ℕ} : ArithTerm k → (Fin k → ℤ) → Prop
  | var _, _ => True
  | const _, _ => True
  | add t₁ t₂, x => t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x
  | sub t₁ t₂, x => t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x
  | mul t₁ t₂, x => t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x
  | ediv t₁ t₂, x => t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x ∧ 0 < t₂.eval x
  | twoPow t, x => t.WellDefinedAt x ∧ 0 ≤ t.eval x

/-- Definitional unfolding of `PaperLib.Int.ArithTerm.WellDefinedAt`. -/
theorem wellDefinedAt_def {k : ℕ} (t : ArithTerm k) (x : Fin k → ℤ) :
    t.WellDefinedAt x =
      match t with
      | var _ => True | const _ => True
      | add t₁ t₂ => t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x
      | sub t₁ t₂ => t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x
      | mul t₁ t₂ => t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x
      | ediv t₁ t₂ => t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x ∧ 0 < t₂.eval x
      | twoPow t => t.WellDefinedAt x ∧ 0 ≤ t.eval x := by
  cases t <;> rfl

@[simp, grind =] theorem wellDefinedAt_var {k : ℕ} (i : Fin k) (x : Fin k → ℤ) :
    (var i).WellDefinedAt x ↔ True := Iff.rfl

@[simp, grind =] theorem wellDefinedAt_const {k : ℕ} (c : ℤ) (x : Fin k → ℤ) :
    (const c : ArithTerm k).WellDefinedAt x ↔ True := Iff.rfl

@[simp, grind =] theorem wellDefinedAt_add {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℤ) :
    (add t₁ t₂).WellDefinedAt x ↔ t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x := Iff.rfl

@[simp, grind =] theorem wellDefinedAt_sub {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℤ) :
    (sub t₁ t₂).WellDefinedAt x ↔ t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x := Iff.rfl

@[simp, grind =] theorem wellDefinedAt_mul {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℤ) :
    (mul t₁ t₂).WellDefinedAt x ↔ t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x := Iff.rfl

@[simp, grind =] theorem wellDefinedAt_ediv {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℤ) :
    (ediv t₁ t₂).WellDefinedAt x ↔
      t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x ∧ 0 < t₂.eval x := Iff.rfl

@[simp, grind =] theorem wellDefinedAt_twoPow {k : ℕ} (t : ArithTerm k) (x : Fin k → ℤ) :
    (twoPow t).WellDefinedAt x ↔ t.WellDefinedAt x ∧ 0 ≤ t.eval x := Iff.rfl

/-- Simultaneous substitution preserves `PaperLib.Int.ArithTerm.WellDefinedAt` whenever each
substituted term `σ i` is well-defined at `x` and `t` is well-defined at
`fun i ↦ (σ i).eval x`. -/
theorem WellDefinedAt.subst {m k : ℕ} {t : ArithTerm m} {σ : Fin m → ArithTerm k} {x : Fin k → ℤ}
    (ht : t.WellDefinedAt fun i ↦ (σ i).eval x) (hσ : ∀ i, (σ i).WellDefinedAt x) :
    (t.subst σ).WellDefinedAt x := by
  induction t with
  | var i => exact hσ i
  | const _ => trivial
  | add _ _ ih₁ ih₂ | sub _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩
  | ediv _ _ ih₁ ih₂ => refine ⟨ih₁ ht.1, ih₂ ht.2.1, ?_⟩; rw [eval_subst]; exact ht.2.2
  | twoPow _ ih => refine ⟨ih ht.1, ?_⟩; rw [eval_subst]; exact ht.2

/-! ### Derived Combinators and Exponentiation on `PaperLib.Int.ArithTerm` -/

/-- Euclidean remainder combinator `t₁ - t₂ * (t₁ / t₂)` on `PaperLib.Int.ArithTerm`. -/
def emod {k : ℕ} (t₁ t₂ : ArithTerm k) : ArithTerm k := t₁.sub (t₂.mul (t₁.ediv t₂))

/-- Definitional unfolding of `PaperLib.Int.ArithTerm.emod`. -/
theorem emod_def {k : ℕ} (t₁ t₂ : ArithTerm k) :
    emod t₁ t₂ = t₁.sub (t₂.mul (t₁.ediv t₂)) := by rfl

@[simp, grind =] theorem eval_emod {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℤ) :
    (emod t₁ t₂).eval x = t₁.eval x % t₂.eval x := by
  simp only [emod, eval_sub, eval_mul, eval_ediv]
  exact (_root_.Int.emod_def (t₁.eval x) (t₂.eval x)).symm

/-- When `0 < t₂.eval x`, the Euclidean remainder term `emod t₁ t₂` evaluates to a nonnegative
integer. -/
theorem eval_emod_nonneg {k : ℕ} (t₁ t₂ : ArithTerm k) {x : Fin k → ℤ} (h : 0 < t₂.eval x) :
    0 ≤ (emod t₁ t₂).eval x := by
  rw [eval_emod]; exact _root_.Int.emod_nonneg (t₁.eval x) h.ne'

/-- When `0 < t₂.eval x`, the Euclidean remainder term `emod t₁ t₂` evaluates strictly below
`t₂.eval x`. -/
theorem eval_emod_lt {k : ℕ} (t₁ t₂ : ArithTerm k) {x : Fin k → ℤ} (h : 0 < t₂.eval x) :
    (emod t₁ t₂).eval x < t₂.eval x := by
  rw [eval_emod]; exact _root_.Int.emod_lt_of_pos (t₁.eval x) h

@[simp, grind =] theorem wellDefinedAt_emod {k : ℕ} (t₁ t₂ : ArithTerm k) (x : Fin k → ℤ) :
    (emod t₁ t₂).WellDefinedAt x ↔
      t₁.WellDefinedAt x ∧ t₂.WellDefinedAt x ∧ 0 < t₂.eval x := by
  simp only [emod, wellDefinedAt_sub, wellDefinedAt_mul, wellDefinedAt_ediv]; tauto

/-- Fixed natural-exponent power `t ^ n` constructed by iterated multiplication in
`PaperLib.Int.ArithTerm`. -/
def npow {k : ℕ} (t : ArithTerm k) : ℕ → ArithTerm k
  | 0 => const 1
  | n + 1 => mul (npow t n) t

/-- Definitional unfolding of `PaperLib.Int.ArithTerm.npow`. -/
theorem npow_def {k : ℕ} (t : ArithTerm k) (n : ℕ) :
    t.npow n = match n with | 0 => const 1 | n + 1 => mul (t.npow n) t := by cases n <;> rfl

@[simp, grind =] theorem eval_npow {k : ℕ} (t : ArithTerm k) (n : ℕ) (x : Fin k → ℤ) :
    (t.npow n).eval x = t.eval x ^ n := by
  induction n with | zero => simp [npow] | succ n ih => simp [npow, ih, pow_succ]

@[simp, grind =] theorem wellDefinedAt_npow {k : ℕ} (t : ArithTerm k) (n : ℕ) (x : Fin k → ℤ) :
    (t.npow n).WellDefinedAt x ↔ n = 0 ∨ t.WellDefinedAt x := by
  induction n with
  | zero => simp [npow]
  | succ _ ih =>
    simp only [npow, wellDefinedAt_mul, ih, _root_.Nat.add_one_ne_zero, false_or]; tauto

/-- If `t` is well-defined at `x`, then `t.npow n` is well-defined at `x` for every `n : ℕ`. -/
theorem WellDefinedAt.npow {k : ℕ} {t : ArithTerm k} {x : Fin k → ℤ} (ht : t.WellDefinedAt x)
    (n : ℕ) : (t.npow n).WellDefinedAt x := (wellDefinedAt_npow t n x).2 (.inr ht)

/-- Finite indexed sum `∑ i : Fin n, f i` of integer arithmetic terms. -/
def finSum {k : ℕ} : ∀ {n : ℕ}, (Fin n → ArithTerm k) → ArithTerm k
  | 0, _ => const 0
  | n + 1, f => add (finSum fun i ↦ f i.castSucc) (f (Fin.last n))

/-- Definitional unfolding of `PaperLib.Int.ArithTerm.finSum`. -/
theorem finSum_def {k n : ℕ} (f : Fin n → ArithTerm k) :
    finSum f =
      match n, f with
      | 0, _ => const 0
      | m + 1, g => add (finSum fun i ↦ g i.castSucc) (g (Fin.last m)) := by cases n <;> rfl

@[simp, grind =] theorem eval_finSum {k n : ℕ} (f : Fin n → ArithTerm k) (x : Fin k → ℤ) :
    (finSum f).eval x = ∑ i, (f i).eval x := by
  induction n with | zero => simp [finSum] | succ n ih => simp [finSum, ih, Fin.sum_univ_castSucc]

@[simp, grind =] theorem wellDefinedAt_finSum {k n : ℕ} (f : Fin n → ArithTerm k) (x : Fin k → ℤ) :
    (finSum f).WellDefinedAt x ↔ ∀ i, (f i).WellDefinedAt x := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, wellDefinedAt_add, ih]
    exact ⟨fun h i ↦ Fin.lastCases h.2 h.1 i, fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last n)⟩⟩

/-- Sum of a list of integer arithmetic terms. -/
def listSum {k : ℕ} : List (ArithTerm k) → ArithTerm k
  | [] => const 0
  | t :: L => add t (listSum L)

/-- Definitional unfolding of `PaperLib.Int.ArithTerm.listSum`. -/
theorem listSum_def {k : ℕ} (L : List (ArithTerm k)) :
    listSum L = match L with | [] => const 0 | t :: L => add t (listSum L) := by cases L <;> rfl

@[simp, grind =] theorem eval_listSum {k : ℕ} (L : List (ArithTerm k)) (x : Fin k → ℤ) :
    (listSum L).eval x = (L.map fun t ↦ t.eval x).sum := by
  induction L with | nil => simp [listSum] | cons _ _ ih => simp [listSum, ih]

@[simp, grind =] theorem wellDefinedAt_listSum {k : ℕ} (L : List (ArithTerm k)) (x : Fin k → ℤ) :
    (listSum L).WellDefinedAt x ↔ ∀ t ∈ L, t.WellDefinedAt x := by
  induction L with | nil => simp [listSum] | cons _ _ ih => simp [listSum, ih]

/-- Finite indexed product `∏ i : Fin n, f i` of integer arithmetic terms. -/
def finProd {k : ℕ} : ∀ {n : ℕ}, (Fin n → ArithTerm k) → ArithTerm k
  | 0, _ => const 1
  | n + 1, f => mul (finProd fun i ↦ f i.castSucc) (f (Fin.last n))

/-- Definitional unfolding of `PaperLib.Int.ArithTerm.finProd`. -/
theorem finProd_def {k n : ℕ} (f : Fin n → ArithTerm k) :
    finProd f =
      match n, f with
      | 0, _ => const 1
      | m + 1, g => mul (finProd fun i ↦ g i.castSucc) (g (Fin.last m)) := by cases n <;> rfl

@[simp, grind =] theorem eval_finProd {k n : ℕ} (f : Fin n → ArithTerm k) (x : Fin k → ℤ) :
    (finProd f).eval x = ∏ i, (f i).eval x := by
  induction n with
  | zero => simp [finProd]
  | succ n ih => simp [finProd, ih, Fin.prod_univ_castSucc]

@[simp, grind =] theorem wellDefinedAt_finProd {k n : ℕ} (f : Fin n → ArithTerm k) (x : Fin k → ℤ) :
    (finProd f).WellDefinedAt x ↔ ∀ i, (f i).WellDefinedAt x := by
  induction n with
  | zero => simp [finProd]
  | succ n ih =>
    simp only [finProd, wellDefinedAt_mul, ih]
    exact ⟨fun h i ↦ Fin.lastCases h.2 h.1 i, fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last n)⟩⟩

/-- Two-variable exponentiation combinator on `PaperLib.Int.ArithTerm`, built via
`B := (t₁ + 1) * (t₂ + 1)` and `emod (twoPow (B * t₂)) (sub (twoPow B) t₁)`. -/
def pow {k : ℕ} (t₁ t₂ : ArithTerm k) : ArithTerm k :=
  let B := mul (add t₁ (const 1)) (add t₂ (const 1))
  emod (twoPow (mul B t₂)) (sub (twoPow B) t₁)

/-- Definitional unfolding of `PaperLib.Int.ArithTerm.pow`. -/
theorem pow_def {k : ℕ} (t₁ t₂ : ArithTerm k) :
    pow t₁ t₂ =
      emod (twoPow (mul (mul (add t₁ (const 1)) (add t₂ (const 1))) t₂))
        (sub (twoPow (mul (add t₁ (const 1)) (add t₂ (const 1)))) t₁) := by rfl

/-- Whenever `0 ≤ t₁.eval x` and `0 ≤ t₂.eval x`, `(pow t₁ t₂).eval x` equals
`t₁.eval x ^ (t₂.eval x).toNat`. -/
theorem eval_pow {k : ℕ} {t₁ t₂ : ArithTerm k} {x : Fin k → ℤ} (h₁ : 0 ≤ t₁.eval x)
    (h₂ : 0 ≤ t₂.eval x) :
    (pow t₁ t₂).eval x = t₁.eval x ^ (t₂.eval x).toNat := by
  simp only [pow, eval_emod, eval_twoPow, eval_mul, eval_add, eval_const, eval_sub]
  set a := (t₁.eval x).toNat
  set b := (t₂.eval x).toNat
  have ha : t₁.eval x = (a : ℤ) := (_root_.Int.toNat_of_nonneg h₁).symm
  have hb : t₂.eval x = (b : ℤ) := (_root_.Int.toNat_of_nonneg h₂).symm
  rw [ha, hb]
  have hB : ((a : ℤ) + 1) * ((b : ℤ) + 1) = (((a + 1) * (b + 1) : ℕ) : ℤ) := by push_cast; rfl
  have hBb : (((a + 1) * (b + 1) : ℕ) : ℤ) * (b : ℤ) =
      ((((a + 1) * (b + 1)) * b : ℕ) : ℤ) := by push_cast; rfl
  rw [hB, hBb, _root_.Int.toNat_natCast, _root_.Int.toNat_natCast]
  have hlt : a ≤ 2 ^ ((a + 1) * (b + 1)) := (Nat.lt_two_pow_add_one_mul_add_one a b).le
  have hnum : (2 : ℤ) ^ (((a + 1) * (b + 1)) * b) =
      ((2 ^ (((a + 1) * (b + 1)) * b) : ℕ) : ℤ) := by norm_cast
  have hden : (2 : ℤ) ^ ((a + 1) * (b + 1)) - (a : ℤ) =
      ((2 ^ ((a + 1) * (b + 1)) - a : ℕ) : ℤ) := by
    rw [_root_.Nat.cast_sub hlt]; norm_cast
  rw [hnum, hden]
  exact_mod_cast Nat.two_pow_mul_mod_two_pow_sub_eq_pow a b

/-- Whenever `t₁` and `t₂` are well-defined at `x` with `0 ≤ t₁.eval x` and `0 ≤ t₂.eval x`,
`PaperLib.Int.ArithTerm.pow t₁ t₂` is well-defined at `x`. -/
theorem wellDefinedAt_pow {k : ℕ} {t₁ t₂ : ArithTerm k} {x : Fin k → ℤ}
    (ht₁ : t₁.WellDefinedAt x) (ht₂ : t₂.WellDefinedAt x)
    (h₁ : 0 ≤ t₁.eval x) (h₂ : 0 ≤ t₂.eval x) :
    (pow t₁ t₂).WellDefinedAt x := by
  simp only [pow, wellDefinedAt_emod, wellDefinedAt_twoPow, wellDefinedAt_mul, wellDefinedAt_add,
    wellDefinedAt_const, wellDefinedAt_sub, eval_sub, eval_twoPow, eval_mul, eval_add, eval_const]
  set a := (t₁.eval x).toNat
  set b := (t₂.eval x).toNat
  have ha : t₁.eval x = (a : ℤ) := (_root_.Int.toNat_of_nonneg h₁).symm
  have hb : t₂.eval x = (b : ℤ) := (_root_.Int.toNat_of_nonneg h₂).symm
  have hB_nonneg : 0 ≤ (t₁.eval x + 1) * (t₂.eval x + 1) := by positivity
  have hBt_nonneg : 0 ≤ (t₁.eval x + 1) * (t₂.eval x + 1) * t₂.eval x := by positivity
  have hden_pos : 0 < (2 : ℤ) ^ ((t₁.eval x + 1) * (t₂.eval x + 1)).toNat - t₁.eval x := by
    rw [ha, hb]
    have hB : ((a : ℤ) + 1) * ((b : ℤ) + 1) = (((a + 1) * (b + 1) : ℕ) : ℤ) := by push_cast; rfl
    rw [hB, _root_.Int.toNat_natCast]
    have hlt : (a : ℤ) < ((2 ^ ((a + 1) * (b + 1)) : ℕ) : ℤ) := by
      exact_mod_cast Nat.lt_two_pow_add_one_mul_add_one a b
    have hpow : (2 : ℤ) ^ ((a + 1) * (b + 1)) = ((2 ^ ((a + 1) * (b + 1)) : ℕ) : ℤ) := by
      norm_cast
    linarith
  exact ⟨⟨⟨⟨⟨ht₁, trivial⟩, ⟨ht₂, trivial⟩⟩, ht₂⟩, hBt_nonneg⟩,
    ⟨⟨⟨⟨ht₁, trivial⟩, ⟨ht₂, trivial⟩⟩, hB_nonneg⟩, ht₁⟩, hden_pos⟩

end ArithTerm

/-- Benchmark witness: at every arity `k`, `twoPow (const (-1))` fails
`PaperLib.Int.ArithTerm.WellDefinedAt` at all integer assignments. -/
theorem exists_arithTerm_not_wellDefinedAt (k : ℕ) :
    ∃ t : ArithTerm k, ∀ x, ¬ t.WellDefinedAt x :=
  ⟨.twoPow (.const (-1)), fun _ ↦ by simp⟩

end Int

namespace Nat.ArithTerm

/-! ### Translation from Natural-Number Terms to Integer-Parameter Terms -/

/-- Translates a natural-number arithmetic term `t : PaperLib.Nat.ArithTerm k` into an
integer-parameter arithmetic term `PaperLib.Int.ArithTerm k`, mapping `const c` to `const (c : ℤ)`
and `div` to `ediv`. -/
def toIntArithTerm {k : ℕ} : Nat.ArithTerm k → Int.ArithTerm k
  | var i => .var i
  | const c => .const (c : ℤ)
  | add t₁ t₂ => .add t₁.toIntArithTerm t₂.toIntArithTerm
  | sub t₁ t₂ => .sub t₁.toIntArithTerm t₂.toIntArithTerm
  | mul t₁ t₂ => .mul t₁.toIntArithTerm t₂.toIntArithTerm
  | div t₁ t₂ => .ediv t₁.toIntArithTerm t₂.toIntArithTerm
  | twoPow t => .twoPow t.toIntArithTerm

/-- Definitional unfolding of `PaperLib.Nat.ArithTerm.toIntArithTerm`. -/
theorem toIntArithTerm_def {k : ℕ} (t : Nat.ArithTerm k) :
    t.toIntArithTerm =
      match t with
      | var i => .var i | const c => .const (c : ℤ)
      | add t₁ t₂ => .add t₁.toIntArithTerm t₂.toIntArithTerm
      | sub t₁ t₂ => .sub t₁.toIntArithTerm t₂.toIntArithTerm
      | mul t₁ t₂ => .mul t₁.toIntArithTerm t₂.toIntArithTerm
      | div t₁ t₂ => .ediv t₁.toIntArithTerm t₂.toIntArithTerm
      | twoPow t => .twoPow t.toIntArithTerm := by
  cases t <;> rfl

@[simp, grind =] theorem toIntArithTerm_var {k : ℕ} (i : Fin k) :
    (var i).toIntArithTerm = .var i := by rfl

@[simp, grind =] theorem toIntArithTerm_const {k : ℕ} (c : ℕ) :
    (const c : Nat.ArithTerm k).toIntArithTerm = .const (c : ℤ) := by rfl

@[simp, grind =] theorem toIntArithTerm_add {k : ℕ} (t₁ t₂ : Nat.ArithTerm k) :
    (add t₁ t₂).toIntArithTerm = .add t₁.toIntArithTerm t₂.toIntArithTerm := by rfl

@[simp, grind =] theorem toIntArithTerm_sub {k : ℕ} (t₁ t₂ : Nat.ArithTerm k) :
    (sub t₁ t₂).toIntArithTerm = .sub t₁.toIntArithTerm t₂.toIntArithTerm := by rfl

@[simp, grind =] theorem toIntArithTerm_mul {k : ℕ} (t₁ t₂ : Nat.ArithTerm k) :
    (mul t₁ t₂).toIntArithTerm = .mul t₁.toIntArithTerm t₂.toIntArithTerm := by rfl

@[simp, grind =] theorem toIntArithTerm_div {k : ℕ} (t₁ t₂ : Nat.ArithTerm k) :
    (div t₁ t₂).toIntArithTerm = .ediv t₁.toIntArithTerm t₂.toIntArithTerm := by rfl

@[simp, grind =] theorem toIntArithTerm_twoPow {k : ℕ} (t : Nat.ArithTerm k) :
    (twoPow t).toIntArithTerm = .twoPow t.toIntArithTerm := by rfl

/-- If `t : PaperLib.Nat.ArithTerm k` has no subtraction underflow at `x : Fin k → ℕ`, then
evaluating `t.toIntArithTerm` at the cast assignment `fun i ↦ (x i : ℤ)` equals `(t.eval x : ℤ)`.
-/
theorem eval_toIntArithTerm {k : ℕ} {t : Nat.ArithTerm k} {x : Fin k → ℕ}
    (hu : t.NoUnderflowAt x) :
    t.toIntArithTerm.eval (fun i ↦ (x i : ℤ)) = (t.eval x : ℤ) := by
  induction t with
  | var _ => rfl
  | const _ => rfl
  | add _ _ ih₁ ih₂ =>
    simp only [toIntArithTerm_add, Int.ArithTerm.eval_add, ih₁ hu.1, ih₂ hu.2, eval_add,
      _root_.Nat.cast_add]
  | sub _ _ ih₁ ih₂ =>
    simp only [toIntArithTerm_sub, Int.ArithTerm.eval_sub, ih₁ hu.1, ih₂ hu.2.1, eval_sub,
      _root_.Nat.cast_sub hu.2.2]
  | mul _ _ ih₁ ih₂ =>
    simp only [toIntArithTerm_mul, Int.ArithTerm.eval_mul, ih₁ hu.1, ih₂ hu.2, eval_mul,
      _root_.Nat.cast_mul]
  | div _ _ ih₁ ih₂ =>
    simp only [toIntArithTerm_div, Int.ArithTerm.eval_ediv, ih₁ hu.1, ih₂ hu.2, eval_div]
    norm_cast
  | twoPow _ ih =>
    simp only [toIntArithTerm_twoPow, Int.ArithTerm.eval_twoPow, ih hu, _root_.Int.toNat_natCast,
      eval_twoPow, _root_.Nat.cast_pow, _root_.Nat.cast_ofNat]

/-- Under `t.NoUnderflowAt x`, `t.toIntArithTerm` is well-defined at `fun i ↦ (x i : ℤ)` if and
only if `t` is well-defined at `x`. -/
theorem wellDefinedAt_toIntArithTerm_iff {k : ℕ} {t : Nat.ArithTerm k} {x : Fin k → ℕ}
    (hu : t.NoUnderflowAt x) :
    t.toIntArithTerm.WellDefinedAt (fun i ↦ (x i : ℤ)) ↔ t.WellDefinedAt x := by
  induction t with
  | var _ | const _ => simp
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => simp [ih₁ hu.1, ih₂ hu.2]
  | sub _ _ ih₁ ih₂ => simp [ih₁ hu.1, ih₂ hu.2.1]
  | div _ _ ih₁ ih₂ =>
    simp only [toIntArithTerm_div, Int.ArithTerm.wellDefinedAt_ediv, ih₁ hu.1, ih₂ hu.2,
      eval_toIntArithTerm hu.2, _root_.Int.natCast_pos, wellDefinedAt_div]
  | twoPow t ih =>
    rw [noUnderflowAt_twoPow] at hu
    simp only [toIntArithTerm_twoPow, Int.ArithTerm.wellDefinedAt_twoPow, ih hu,
      eval_toIntArithTerm hu, _root_.Int.natCast_nonneg, and_true, wellDefinedAt_twoPow]

/-- If `t : PaperLib.Nat.ArithTerm k` is well-defined and has no subtraction underflow at `x`, then
`t.toIntArithTerm` is well-defined at `fun i ↦ (x i : ℤ)`. -/
theorem wellDefinedAt_toIntArithTerm {k : ℕ} {t : Nat.ArithTerm k} {x : Fin k → ℕ}
    (hw : t.WellDefinedAt x) (hu : t.NoUnderflowAt x) :
    t.toIntArithTerm.WellDefinedAt (fun i ↦ (x i : ℤ)) :=
  (wellDefinedAt_toIntArithTerm_iff hu).2 hw

/-- Lifts `t : PaperLib.Nat.ArithTerm m` along a tuple `σ : Fin m → PaperLib.Int.ArithTerm k` of
integer-parameter terms via `t.toIntArithTerm.subst σ`. -/
def liftInt {m k : ℕ} (t : Nat.ArithTerm m) (σ : Fin m → Int.ArithTerm k) : Int.ArithTerm k :=
  t.toIntArithTerm.subst σ

/-- Definitional unfolding of `PaperLib.Nat.ArithTerm.liftInt`. -/
theorem liftInt_def {m k : ℕ} (t : Nat.ArithTerm m) (σ : Fin m → Int.ArithTerm k) :
    t.liftInt σ = t.toIntArithTerm.subst σ := by rfl

/-- If each `(σ i).eval v` is nonnegative and `t` has no subtraction underflow at
`fun i ↦ ((σ i).eval v).toNat`, then `(t.liftInt σ).eval v` equals the cast evaluation
`(t.eval (fun i ↦ ((σ i).eval v).toNat) : ℤ)`. -/
theorem eval_liftInt {m k : ℕ} {t : Nat.ArithTerm m} {σ : Fin m → Int.ArithTerm k}
    {v : Fin k → ℤ} (hσ_nonneg : ∀ i, 0 ≤ (σ i).eval v)
    (hu : t.NoUnderflowAt fun i ↦ ((σ i).eval v).toNat) :
    (t.liftInt σ).eval v = (t.eval (fun i ↦ ((σ i).eval v).toNat) : ℤ) := by
  rw [liftInt, Int.ArithTerm.eval_subst]
  have hcast : (fun i ↦ (σ i).eval v) = fun i ↦ (((σ i).eval v).toNat : ℤ) :=
    funext fun i ↦ (_root_.Int.toNat_of_nonneg (hσ_nonneg i)).symm
  rw [hcast, eval_toIntArithTerm hu]

/-- If each `σ i` is well-defined and nonnegative at `v`, and `t` is well-defined and underflow-free
at `fun i ↦ ((σ i).eval v).toNat`, then `t.liftInt σ` is well-defined at `v`. -/
theorem wellDefinedAt_liftInt {m k : ℕ} {t : Nat.ArithTerm m} {σ : Fin m → Int.ArithTerm k}
    {v : Fin k → ℤ} (hσ_wd : ∀ i, (σ i).WellDefinedAt v)
    (hσ_nonneg : ∀ i, 0 ≤ (σ i).eval v)
    (hw : t.WellDefinedAt fun i ↦ ((σ i).eval v).toNat)
    (hu : t.NoUnderflowAt fun i ↦ ((σ i).eval v).toNat) :
    (t.liftInt σ).WellDefinedAt v := by
  refine Int.ArithTerm.WellDefinedAt.subst ?_ hσ_wd
  have hcast : (fun i ↦ (σ i).eval v) = fun i ↦ (((σ i).eval v).toNat : ℤ) :=
    funext fun i ↦ (_root_.Int.toNat_of_nonneg (hσ_nonneg i)).symm
  rw [hcast]
  exact wellDefinedAt_toIntArithTerm hw hu

/-- Sharpness witness for `eval_toIntArithTerm`: without `NoUnderflowAt`, `sub (const 0) (const 1)`
is well-defined yet `toIntArithTerm` evaluates to `-1` while natural-number evaluation truncates to
`0`. -/
theorem exists_toIntArithTerm_eval_ne_of_not_noUnderflowAt :
    ∃ (t : Nat.ArithTerm 0) (x : Fin 0 → ℕ),
      t.WellDefinedAt x ∧ ¬ t.NoUnderflowAt x ∧
        t.toIntArithTerm.eval (fun i ↦ (x i : ℤ)) ≠ (t.eval x : ℤ) :=
  ⟨sub (const 0) (const 1), Fin.elim0, by simp⟩

end Nat.ArithTerm

end PaperLib
