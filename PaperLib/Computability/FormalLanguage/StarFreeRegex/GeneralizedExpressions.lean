/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Automata.AntimirovChart
public import Mathlib.Computability.RegularExpressions

/-!
# Regular Expressions, Complemented Generalized Expressions, and Star-Free Fragment

This module defines syntactic complexity measures (`size` and `starCount`) on ordinary regular
expressions (`RegularExpression α`) alongside comparison bounds with the imported star height
(`PaperLib.RegularExpression.starHeight` from `PaperLib.Computability.Automata.AntimirovChart`),
introduces generalized regular expressions (`PaperLib.GeneralizedRegularExpression α`) enriched with
a syntactic complement constructor (`neg`) and derived intersection (`inter`), embeds ordinary
regular expressions into generalized ones, and characterizes the star-free fragment (`IsStarFree`)
as well as regular expressions over star-free subexpressions (`IsReOverStarFree`). On the semantic
side, it defines star-free languages (`PaperLib.Language.IsStarFree`), proves closure under Boolean
operations and concatenation, and develops basic properties of language separation
(`PaperLib.Language.Separates`). All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.RegularExpression.size`, `PaperLib.RegularExpression.starCount`: structural size and
  total Kleene-star count of ordinary regular expressions.
* `PaperLib.GeneralizedRegularExpression`: regular expressions over an alphabet `α` extended with
  formal complement `neg`, together with derived intersection
  `PaperLib.GeneralizedRegularExpression.inter` and language semantics
  `PaperLib.GeneralizedRegularExpression.matches'`.
* `PaperLib.GeneralizedRegularExpression.size`, `PaperLib.GeneralizedRegularExpression.starCount`,
  `PaperLib.GeneralizedRegularExpression.starHeight`: structural size, total star count, and star
  height on generalized regular expressions.
* `PaperLib.GeneralizedRegularExpression.ofRegularExpression`: canonical embedding of ordinary
  regular expressions into generalized regular expressions.
* `PaperLib.GeneralizedRegularExpression.IsStarFree`: predicate selecting star-free generalized
  regular expressions (`starCount = 0`).
* `PaperLib.GeneralizedRegularExpression.IsReOverStarFree`: inductive closure of star-free
  generalized regular expressions under union, concatenation, and Kleene star.
* `PaperLib.Language.IsStarFree`: predicate asserting that a formal language is matched by some
  star-free generalized regular expression.
* `PaperLib.Language.Separates`: predicate `Separates L A B` stating `A ≤ L` and `L ≤ Bᶜ`.

## Main results

* `PaperLib.RegularExpression.starCount_lt_size`,
  `PaperLib.RegularExpression.starHeight_le_starCount`,
  `PaperLib.RegularExpression.starHeight_lt_size`: comparison bounds `starHeight ≤ starCount < size`
  on ordinary regular expressions.
* `PaperLib.GeneralizedRegularExpression.matches'_inter`,
  `PaperLib.GeneralizedRegularExpression.size_inter`,
  `PaperLib.GeneralizedRegularExpression.starCount_inter`,
  `PaperLib.GeneralizedRegularExpression.starHeight_inter`: semantic and complexity formulas for
  derived intersection.
* `PaperLib.GeneralizedRegularExpression.starHeight_le_starCount`,
  `PaperLib.GeneralizedRegularExpression.starHeight_lt_size`: comparison bounds
  `starHeight ≤ starCount < size` on generalized regular expressions.
* `PaperLib.GeneralizedRegularExpression.matches'_ofRegularExpression`,
  `PaperLib.GeneralizedRegularExpression.size_ofRegularExpression`,
  `PaperLib.GeneralizedRegularExpression.starCount_ofRegularExpression`,
  `PaperLib.GeneralizedRegularExpression.starHeight_ofRegularExpression`: preservation of matched
  languages and structural measures under embedding.
* `PaperLib.GeneralizedRegularExpression.starHeight_eq_zero_iff_isStarFree`,
  `PaperLib.GeneralizedRegularExpression.isReOverStarFree_ofRegularExpression`: zero-star-height
  characterization of star-free expressions and structural characterization of `IsReOverStarFree`.
* `PaperLib.Language.IsStarFree.add`, `PaperLib.Language.IsStarFree.compl`,
  `PaperLib.Language.isStarFree_top`, `PaperLib.Language.isStarFree_compl_iff`,
  `PaperLib.Language.IsStarFree.inf`, `PaperLib.Language.IsStarFree.mul`,
  `PaperLib.Language.IsStarFree.sdiff`, `PaperLib.Language.isStarFree_ofRegularExpression`:
  Boolean, concatenation, and star-free ordinary-expression closure of star-free languages.
* `PaperLib.Language.separates_iff_le`, `PaperLib.Language.separates_compl_iff_eq`,
  `PaperLib.Language.Separates.mono`, `PaperLib.Language.separates_compl_left_iff`,
  `PaperLib.Language.Separates.disjoint`, `PaperLib.Language.Separates.add_left`,
  `PaperLib.Language.Separates.inf_right`: order, complement, disjointness, and Boolean combination
  properties of language separation.

## References

* M.-P. Schützenberger, *On finite monoids having only trivial subgroups* (1965), Information and
  Control 8(2), 190--194.
* R. McNaughton and S. Papert, *Counter-Free Automata* (1971), MIT Press, Cambridge, MA, Chapter 1.
* [D. Kozen, *A Completeness Theorem for Kleene Algebras and the Algebra of Regular
  Events*][kozen1994] (1994), Information and Computation 110(2), 366--390,
  doi:10.1006/inco.1994.1037.
* [D. F. Holt, S. Rees, and C. E. Röver, *Groups, languages and automata*][HoltReesRover2017]
  (2017), London Mathematical Society Student Texts 88, Cambridge University Press, Cambridge,
  doi:10.1017/9781316588246, ISBN 978-1-107-15235-9.

## Tags

regular expressions, generalized regular expressions, star-free languages, star height, separation
-/

public section

universe u

open scoped Computability

namespace PaperLib

namespace RegularExpression

variable {α : Type u}

/-- Syntactic tree size of a regular expression, counting every constructor node as `1`. -/
@[expose] def size : _root_.RegularExpression α → ℕ
  | 0 => 1
  | 1 => 1
  | .char _ => 1
  | P + Q => size P + size Q + 1
  | P * Q => size P + size Q + 1
  | .star P => size P + 1

/-- Unfolding equation for `PaperLib.RegularExpression.size`. -/
theorem size_def (P : _root_.RegularExpression α) :
    size P = match P with
      | 0 => 1
      | 1 => 1
      | .char _ => 1
      | Q + R => size Q + size R + 1
      | Q * R => size Q + size R + 1
      | .star Q => size Q + 1 := by
  cases P <;> rfl

/-- Syntactic size of the empty regular expression `0` is `1`. -/
@[simp, grind =]
theorem size_zero : size (0 : _root_.RegularExpression α) = 1 :=
  rfl

/-- Syntactic size of the empty-word regular expression `1` is `1`. -/
@[simp, grind =]
theorem size_one : size (1 : _root_.RegularExpression α) = 1 :=
  rfl

/-- Syntactic size of an atomic character expression `char a` is `1`. -/
@[simp, grind =]
theorem size_char (a : α) : size (_root_.RegularExpression.char a) = 1 :=
  rfl

/-- Syntactic size of a sum `P + Q` is `size P + size Q + 1`. -/
@[simp, grind =]
theorem size_add (P Q : _root_.RegularExpression α) : size (P + Q) = size P + size Q + 1 :=
  rfl

/-- Syntactic size of a product `P * Q` is `size P + size Q + 1`. -/
@[simp, grind =]
theorem size_mul (P Q : _root_.RegularExpression α) : size (P * Q) = size P + size Q + 1 :=
  rfl

/-- Syntactic size of a Kleene star `P.star` is `size P + 1`. -/
@[simp, grind =]
theorem size_star (P : _root_.RegularExpression α) : size P.star = size P + 1 :=
  rfl

/-- Every regular expression has strictly positive syntactic size. -/
theorem size_pos (P : _root_.RegularExpression α) : 0 < size P := by
  cases P <;> simp

/-- Total number of Kleene-star constructors occurring in a regular expression. -/
@[expose] def starCount : _root_.RegularExpression α → ℕ
  | 0 => 0
  | 1 => 0
  | .char _ => 0
  | P + Q => starCount P + starCount Q
  | P * Q => starCount P + starCount Q
  | .star P => starCount P + 1

/-- Unfolding equation for `PaperLib.RegularExpression.starCount`. -/
theorem starCount_def (P : _root_.RegularExpression α) :
    starCount P = match P with
      | 0 => 0
      | 1 => 0
      | .char _ => 0
      | Q + R => starCount Q + starCount R
      | Q * R => starCount Q + starCount R
      | .star Q => starCount Q + 1 := by
  cases P <;> rfl

/-- Total star count of `0` is `0`. -/
@[simp, grind =]
theorem starCount_zero : starCount (0 : _root_.RegularExpression α) = 0 :=
  rfl

/-- Total star count of `1` is `0`. -/
@[simp, grind =]
theorem starCount_one : starCount (1 : _root_.RegularExpression α) = 0 :=
  rfl

/-- Total star count of `char a` is `0`. -/
@[simp, grind =]
theorem starCount_char (a : α) : starCount (_root_.RegularExpression.char a) = 0 :=
  rfl

/-- Total star count of `P + Q` is `starCount P + starCount Q`. -/
@[simp, grind =]
theorem starCount_add (P Q : _root_.RegularExpression α) :
    starCount (P + Q) = starCount P + starCount Q :=
  rfl

/-- Total star count of `P * Q` is `starCount P + starCount Q`. -/
@[simp, grind =]
theorem starCount_mul (P Q : _root_.RegularExpression α) :
    starCount (P * Q) = starCount P + starCount Q :=
  rfl

/-- Total star count of `P.star` is `starCount P + 1`. -/
@[simp, grind =]
theorem starCount_star (P : _root_.RegularExpression α) : starCount P.star = starCount P + 1 :=
  rfl

/-- The number of Kleene stars in a regular expression is strictly less than its size. -/
theorem starCount_lt_size (P : _root_.RegularExpression α) : starCount P < size P := by
  induction P with
  | zero | epsilon | char _ => simp
  | plus P Q ihP ihQ =>
    simp only [_root_.RegularExpression.plus_def, starCount_add, size_add]
    omega
  | comp P Q ihP ihQ =>
    simp only [_root_.RegularExpression.comp_def, starCount_mul, size_mul]
    omega
  | star P ihP =>
    simp only [starCount_star, size_star]
    omega

/-- The number of Kleene stars in a regular expression is bounded by its size. -/
theorem starCount_le_size (P : _root_.RegularExpression α) : starCount P ≤ size P :=
  (starCount_lt_size P).le

/-- The star height of a regular expression never exceeds its total star count. -/
theorem starHeight_le_starCount (P : _root_.RegularExpression α) :
    starHeight P ≤ starCount P := by
  induction P with
  | zero | epsilon | char _ => simp
  | plus P Q ihP ihQ =>
    simp only [_root_.RegularExpression.plus_def, starHeight_add, starCount_add]
    omega
  | comp P Q ihP ihQ =>
    simp only [_root_.RegularExpression.comp_def, starHeight_mul, starCount_mul]
    omega
  | star P ihP =>
    simp only [starHeight_star, starCount_star]
    omega

/-- The star height of a regular expression is strictly less than its syntactic size. -/
theorem starHeight_lt_size (P : _root_.RegularExpression α) : starHeight P < size P :=
  lt_of_le_of_lt (starHeight_le_starCount P) (starCount_lt_size P)

end RegularExpression

/-- Generalized regular expressions over an alphabet `α`, extending ordinary regular expressions
with a formal complement constructor `neg`. -/
inductive GeneralizedRegularExpression (α : Type u) : Type u
  /-- Empty-language expression `0`. -/
  | zero : GeneralizedRegularExpression α
  /-- Empty-word expression `1`. -/
  | epsilon : GeneralizedRegularExpression α
  /-- Atomic single-character expression. -/
  | char : α → GeneralizedRegularExpression α
  /-- Disjunction (union) of two generalized regular expressions. -/
  | plus :
      GeneralizedRegularExpression α → GeneralizedRegularExpression α →
        GeneralizedRegularExpression α
  /-- Concatenation (product) of two generalized regular expressions. -/
  | comp :
      GeneralizedRegularExpression α → GeneralizedRegularExpression α →
        GeneralizedRegularExpression α
  /-- Kleene iteration (star) of a generalized regular expression. -/
  | star : GeneralizedRegularExpression α → GeneralizedRegularExpression α
  /-- Formal complement of a generalized regular expression. -/
  | neg : GeneralizedRegularExpression α → GeneralizedRegularExpression α
  deriving DecidableEq

namespace GeneralizedRegularExpression

variable {α : Type u}

instance : Inhabited (GeneralizedRegularExpression α) :=
  ⟨zero⟩

instance : Zero (GeneralizedRegularExpression α) :=
  ⟨zero⟩

instance : One (GeneralizedRegularExpression α) :=
  ⟨epsilon⟩

instance : Add (GeneralizedRegularExpression α) :=
  ⟨plus⟩

instance : Mul (GeneralizedRegularExpression α) :=
  ⟨comp⟩

/-- Constructor `zero` coincides with `0`. -/
theorem zero_eq : (zero : GeneralizedRegularExpression α) = 0 :=
  rfl

/-- Constructor `epsilon` coincides with `1`. -/
theorem epsilon_eq : (epsilon : GeneralizedRegularExpression α) = 1 :=
  rfl

/-- Constructor `plus P Q` coincides with `P + Q`. -/
theorem plus_eq (P Q : GeneralizedRegularExpression α) : plus P Q = P + Q :=
  rfl

/-- Constructor `comp P Q` coincides with `P * Q`. -/
theorem comp_eq (P Q : GeneralizedRegularExpression α) : comp P Q = P * Q :=
  rfl

/-- Derived formal intersection of two generalized regular expressions via De Morgan duality:
`neg (neg P + neg Q)`. -/
@[expose] def inter (P Q : GeneralizedRegularExpression α) : GeneralizedRegularExpression α :=
  neg (neg P + neg Q)

/-- Definitional unfolding of `PaperLib.GeneralizedRegularExpression.inter`. -/
theorem inter_def (P Q : GeneralizedRegularExpression α) :
    P.inter Q = neg (neg P + neg Q) :=
  rfl

/-- Formal language matched by a generalized regular expression. -/
def matches' : GeneralizedRegularExpression α → _root_.Language α
  | 0 => 0
  | 1 => 1
  | char a => {[a]}
  | P + Q => P.matches' + Q.matches'
  | P * Q => P.matches' * Q.matches'
  | star P => P.matches'∗
  | neg P => P.matches'ᶜ

/-- Unfolding equation for `PaperLib.GeneralizedRegularExpression.matches'`. -/
theorem matches'_def (P : GeneralizedRegularExpression α) :
    P.matches' = match P with
      | 0 => 0
      | 1 => 1
      | char a => {[a]}
      | Q + R => Q.matches' + R.matches'
      | Q * R => Q.matches' * R.matches'
      | star Q => Q.matches'∗
      | neg Q => Q.matches'ᶜ := by
  cases P <;> rfl

/-- The empty generalized expression `0` matches the empty language. -/
@[simp, grind =]
theorem matches'_zero : (0 : GeneralizedRegularExpression α).matches' = 0 := by
  rfl

/-- The unit generalized expression `1` matches `{[]}`. -/
@[simp, grind =]
theorem matches'_one : (1 : GeneralizedRegularExpression α).matches' = 1 := by
  rfl

/-- An atomic character expression `char a` matches `{[a]}`. -/
@[simp, grind =]
theorem matches'_char (a : α) : (char a).matches' = {[a]} := by
  rfl

/-- The matched language of a sum `P + Q` is the language union `P.matches' + Q.matches'`. -/
@[simp, grind =]
theorem matches'_add (P Q : GeneralizedRegularExpression α) :
    (P + Q).matches' = P.matches' + Q.matches' := by
  rfl

/-- The matched language of a product `P * Q` is the concatenation `P.matches' * Q.matches'`. -/
@[simp, grind =]
theorem matches'_mul (P Q : GeneralizedRegularExpression α) :
    (P * Q).matches' = P.matches' * Q.matches' := by
  rfl

/-- The matched language of `P.star` is the Kleene star `P.matches'∗`. -/
@[simp, grind =]
theorem matches'_star (P : GeneralizedRegularExpression α) : P.star.matches' = P.matches'∗ := by
  rfl

/-- The matched language of `P.neg` is the complement `P.matches'ᶜ`. -/
@[simp, grind =]
theorem matches'_neg (P : GeneralizedRegularExpression α) : P.neg.matches' = P.matches'ᶜ := by
  rfl

/-- The matched language of derived intersection `P.inter Q` is `P.matches' ⊓ Q.matches'`. -/
@[simp, grind =]
theorem matches'_inter (P Q : GeneralizedRegularExpression α) :
    (P.inter Q).matches' = P.matches' ⊓ Q.matches' := by
  ext w
  simp [inter]

/-- Syntactic tree size of a generalized regular expression. -/
@[expose] def size : GeneralizedRegularExpression α → ℕ
  | 0 => 1
  | 1 => 1
  | char _ => 1
  | P + Q => P.size + Q.size + 1
  | P * Q => P.size + Q.size + 1
  | star P => P.size + 1
  | neg P => P.size + 1

/-- Unfolding equation for `PaperLib.GeneralizedRegularExpression.size`. -/
theorem size_def (P : GeneralizedRegularExpression α) :
    P.size = match P with
      | 0 => 1
      | 1 => 1
      | char _ => 1
      | Q + R => Q.size + R.size + 1
      | Q * R => Q.size + R.size + 1
      | star Q => Q.size + 1
      | neg Q => Q.size + 1 := by
  cases P <;> rfl

/-- Syntactic size of `0` is `1`. -/
@[simp, grind =]
theorem size_zero : (0 : GeneralizedRegularExpression α).size = 1 :=
  rfl

/-- Syntactic size of `1` is `1`. -/
@[simp, grind =]
theorem size_one : (1 : GeneralizedRegularExpression α).size = 1 :=
  rfl

/-- Syntactic size of `char a` is `1`. -/
@[simp, grind =]
theorem size_char (a : α) : (char a).size = 1 :=
  rfl

/-- Syntactic size of `P + Q` is `P.size + Q.size + 1`. -/
@[simp, grind =]
theorem size_add (P Q : GeneralizedRegularExpression α) : (P + Q).size = P.size + Q.size + 1 :=
  rfl

/-- Syntactic size of `P * Q` is `P.size + Q.size + 1`. -/
@[simp, grind =]
theorem size_mul (P Q : GeneralizedRegularExpression α) : (P * Q).size = P.size + Q.size + 1 :=
  rfl

/-- Syntactic size of `P.star` is `P.size + 1`. -/
@[simp, grind =]
theorem size_star (P : GeneralizedRegularExpression α) : P.star.size = P.size + 1 :=
  rfl

/-- Syntactic size of `P.neg` is `P.size + 1`. -/
@[simp, grind =]
theorem size_neg (P : GeneralizedRegularExpression α) : P.neg.size = P.size + 1 :=
  rfl

/-- Syntactic size of `P.inter Q` is `P.size + Q.size + 4`. -/
@[simp, grind =]
theorem size_inter (P Q : GeneralizedRegularExpression α) :
    (P.inter Q).size = P.size + Q.size + 4 := by
  simp only [inter, size_neg, size_add]
  omega

/-- Every generalized regular expression has strictly positive syntactic size. -/
theorem size_pos (P : GeneralizedRegularExpression α) : 0 < P.size := by
  cases P <;> simp [zero_eq, epsilon_eq, plus_eq, comp_eq]

/-- Total number of Kleene-star constructors occurring in a generalized regular expression. -/
@[expose] def starCount : GeneralizedRegularExpression α → ℕ
  | 0 => 0
  | 1 => 0
  | char _ => 0
  | P + Q => P.starCount + Q.starCount
  | P * Q => P.starCount + Q.starCount
  | star P => P.starCount + 1
  | neg P => P.starCount

/-- Unfolding equation for `PaperLib.GeneralizedRegularExpression.starCount`. -/
theorem starCount_def (P : GeneralizedRegularExpression α) :
    P.starCount = match P with
      | 0 => 0
      | 1 => 0
      | char _ => 0
      | Q + R => Q.starCount + R.starCount
      | Q * R => Q.starCount + R.starCount
      | star Q => Q.starCount + 1
      | neg Q => Q.starCount := by
  cases P <;> rfl

/-- Total star count of `0` is `0`. -/
@[simp, grind =]
theorem starCount_zero : (0 : GeneralizedRegularExpression α).starCount = 0 :=
  rfl

/-- Total star count of `1` is `0`. -/
@[simp, grind =]
theorem starCount_one : (1 : GeneralizedRegularExpression α).starCount = 0 :=
  rfl

/-- Total star count of `char a` is `0`. -/
@[simp, grind =]
theorem starCount_char (a : α) : (char a).starCount = 0 :=
  rfl

/-- Total star count of `P + Q` is `P.starCount + Q.starCount`. -/
@[simp, grind =]
theorem starCount_add (P Q : GeneralizedRegularExpression α) :
    (P + Q).starCount = P.starCount + Q.starCount :=
  rfl

/-- Total star count of `P * Q` is `P.starCount + Q.starCount`. -/
@[simp, grind =]
theorem starCount_mul (P Q : GeneralizedRegularExpression α) :
    (P * Q).starCount = P.starCount + Q.starCount :=
  rfl

/-- Total star count of `P.star` is `P.starCount + 1`. -/
@[simp, grind =]
theorem starCount_star (P : GeneralizedRegularExpression α) : P.star.starCount = P.starCount + 1 :=
  rfl

/-- Total star count of `P.neg` equals `P.starCount`. -/
@[simp, grind =]
theorem starCount_neg (P : GeneralizedRegularExpression α) : P.neg.starCount = P.starCount :=
  rfl

/-- Total star count of `P.inter Q` is `P.starCount + Q.starCount`. -/
@[simp, grind =]
theorem starCount_inter (P Q : GeneralizedRegularExpression α) :
    (P.inter Q).starCount = P.starCount + Q.starCount :=
  rfl

/-- The number of Kleene stars in a generalized regular expression is strictly less than its
syntactic size. -/
theorem starCount_lt_size (P : GeneralizedRegularExpression α) : P.starCount < P.size := by
  induction P with
  | zero | epsilon | char _ => simp [zero_eq, epsilon_eq]
  | plus P Q ihP ihQ =>
    simp only [plus_eq, starCount_add, size_add]
    omega
  | comp P Q ihP ihQ =>
    simp only [comp_eq, starCount_mul, size_mul]
    omega
  | star P ihP =>
    simp only [starCount_star, size_star]
    omega
  | neg P ihP =>
    simp only [starCount_neg, size_neg]
    omega

/-- The number of Kleene stars in a generalized regular expression is bounded by its size. -/
theorem starCount_le_size (P : GeneralizedRegularExpression α) : P.starCount ≤ P.size :=
  (starCount_lt_size P).le

/-- Maximum nesting depth of Kleene stars in a generalized regular expression. -/
@[expose] def starHeight : GeneralizedRegularExpression α → ℕ
  | 0 => 0
  | 1 => 0
  | char _ => 0
  | P + Q => max P.starHeight Q.starHeight
  | P * Q => max P.starHeight Q.starHeight
  | star P => P.starHeight + 1
  | neg P => P.starHeight

/-- Unfolding equation for `PaperLib.GeneralizedRegularExpression.starHeight`. -/
theorem starHeight_def (P : GeneralizedRegularExpression α) :
    P.starHeight = match P with
      | 0 => 0
      | 1 => 0
      | char _ => 0
      | Q + R => max Q.starHeight R.starHeight
      | Q * R => max Q.starHeight R.starHeight
      | star Q => Q.starHeight + 1
      | neg Q => Q.starHeight := by
  cases P <;> rfl

/-- Star height of `0` is `0`. -/
@[simp, grind =]
theorem starHeight_zero : (0 : GeneralizedRegularExpression α).starHeight = 0 :=
  rfl

/-- Star height of `1` is `0`. -/
@[simp, grind =]
theorem starHeight_one : (1 : GeneralizedRegularExpression α).starHeight = 0 :=
  rfl

/-- Star height of `char a` is `0`. -/
@[simp, grind =]
theorem starHeight_char (a : α) : (char a).starHeight = 0 :=
  rfl

/-- Star height of `P + Q` is `max P.starHeight Q.starHeight`. -/
@[simp, grind =]
theorem starHeight_add (P Q : GeneralizedRegularExpression α) :
    (P + Q).starHeight = max P.starHeight Q.starHeight :=
  rfl

/-- Star height of `P * Q` is `max P.starHeight Q.starHeight`. -/
@[simp, grind =]
theorem starHeight_mul (P Q : GeneralizedRegularExpression α) :
    (P * Q).starHeight = max P.starHeight Q.starHeight :=
  rfl

/-- Star height of `P.star` is `P.starHeight + 1`. -/
@[simp, grind =]
theorem starHeight_star (P : GeneralizedRegularExpression α) :
    P.star.starHeight = P.starHeight + 1 :=
  rfl

/-- Star height of `P.neg` equals `P.starHeight`. -/
@[simp, grind =]
theorem starHeight_neg (P : GeneralizedRegularExpression α) : P.neg.starHeight = P.starHeight :=
  rfl

/-- Star height of `P.inter Q` is `max P.starHeight Q.starHeight`. -/
@[simp, grind =]
theorem starHeight_inter (P Q : GeneralizedRegularExpression α) :
    (P.inter Q).starHeight = max P.starHeight Q.starHeight :=
  rfl

/-- The star height of a generalized regular expression never exceeds its total star count. -/
theorem starHeight_le_starCount (P : GeneralizedRegularExpression α) :
    P.starHeight ≤ P.starCount := by
  induction P with
  | zero | epsilon | char _ => simp [zero_eq, epsilon_eq]
  | plus P Q ihP ihQ =>
    simp only [plus_eq, starHeight_add, starCount_add]
    omega
  | comp P Q ihP ihQ =>
    simp only [comp_eq, starHeight_mul, starCount_mul]
    omega
  | star P ihP =>
    simp only [starHeight_star, starCount_star]
    omega
  | neg P ihP =>
    simp only [starHeight_neg, starCount_neg]
    omega

/-- The star height of a generalized regular expression is strictly less than its size. -/
theorem starHeight_lt_size (P : GeneralizedRegularExpression α) : P.starHeight < P.size :=
  lt_of_le_of_lt (starHeight_le_starCount P) (starCount_lt_size P)

/-- Canonical embedding of ordinary regular expressions into generalized regular expressions. -/
@[expose] def ofRegularExpression : _root_.RegularExpression α → GeneralizedRegularExpression α
  | 0 => 0
  | 1 => 1
  | .char a => char a
  | P + Q => ofRegularExpression P + ofRegularExpression Q
  | P * Q => ofRegularExpression P * ofRegularExpression Q
  | .star P => (ofRegularExpression P).star

/-- Unfolding equation for `PaperLib.GeneralizedRegularExpression.ofRegularExpression`. -/
theorem ofRegularExpression_def (P : _root_.RegularExpression α) :
    ofRegularExpression P = match P with
      | 0 => 0
      | 1 => 1
      | .char a => char a
      | Q + R => ofRegularExpression Q + ofRegularExpression R
      | Q * R => ofRegularExpression Q * ofRegularExpression R
      | .star Q => (ofRegularExpression Q).star := by
  cases P <;> rfl

/-- The canonical embedding sends `0` to `0`. -/
@[simp, grind =]
theorem ofRegularExpression_zero :
    ofRegularExpression (0 : _root_.RegularExpression α) = 0 :=
  rfl

/-- The canonical embedding sends `1` to `1`. -/
@[simp, grind =]
theorem ofRegularExpression_one :
    ofRegularExpression (1 : _root_.RegularExpression α) = 1 :=
  rfl

/-- The canonical embedding sends `char a` to `char a`. -/
@[simp, grind =]
theorem ofRegularExpression_char (a : α) :
    ofRegularExpression (_root_.RegularExpression.char a) = char a :=
  rfl

/-- The canonical embedding distributes over `+`. -/
@[simp, grind =]
theorem ofRegularExpression_add (P Q : _root_.RegularExpression α) :
    ofRegularExpression (P + Q) = ofRegularExpression P + ofRegularExpression Q :=
  rfl

/-- The canonical embedding distributes over `*`. -/
@[simp, grind =]
theorem ofRegularExpression_mul (P Q : _root_.RegularExpression α) :
    ofRegularExpression (P * Q) = ofRegularExpression P * ofRegularExpression Q :=
  rfl

/-- The canonical embedding commutes with Kleene star. -/
@[simp, grind =]
theorem ofRegularExpression_star (P : _root_.RegularExpression α) :
    ofRegularExpression P.star = (ofRegularExpression P).star :=
  rfl

/-- The canonical embedding preserves matched languages. -/
@[simp, grind =]
theorem matches'_ofRegularExpression (P : _root_.RegularExpression α) :
    (ofRegularExpression P).matches' = P.matches' := by
  induction P with
  | zero => simp [matches'_zero]
  | epsilon => simp [matches'_one]
  | char _ => simp [matches'_char]
  | plus P Q ihP ihQ => simp [ihP, ihQ]
  | comp P Q ihP ihQ => simp [ihP, ihQ]
  | star P ihP => simp [ihP]

/-- The canonical embedding preserves syntactic size. -/
@[simp, grind =]
theorem size_ofRegularExpression (P : _root_.RegularExpression α) :
    (ofRegularExpression P).size = PaperLib.RegularExpression.size P := by
  induction P with
  | zero | epsilon | char _ => rfl
  | plus P Q ihP ihQ => simp [ihP, ihQ]
  | comp P Q ihP ihQ => simp [ihP, ihQ]
  | star P ihP => simp [ihP]

/-- The canonical embedding preserves total star count. -/
@[simp, grind =]
theorem starCount_ofRegularExpression (P : _root_.RegularExpression α) :
    (ofRegularExpression P).starCount = PaperLib.RegularExpression.starCount P := by
  induction P with
  | zero | epsilon | char _ => rfl
  | plus P Q ihP ihQ => simp [ihP, ihQ]
  | comp P Q ihP ihQ => simp [ihP, ihQ]
  | star P ihP => simp [ihP]

/-- The canonical embedding preserves star height. -/
@[simp, grind =]
theorem starHeight_ofRegularExpression (P : _root_.RegularExpression α) :
    (ofRegularExpression P).starHeight = RegularExpression.starHeight P := by
  induction P with
  | zero | epsilon | char _ => rfl
  | plus P Q ihP ihQ => simp [ihP, ihQ]
  | comp P Q ihP ihQ => simp [ihP, ihQ]
  | star P ihP => simp [ihP, Nat.add_comm]

/-- A generalized regular expression is *star-free* if it contains no Kleene-star constructors. -/
def IsStarFree (R : GeneralizedRegularExpression α) : Prop :=
  R.starCount = 0

/-- Characterization of `PaperLib.GeneralizedRegularExpression.IsStarFree` via `starCount`. -/
theorem isStarFree_iff (R : GeneralizedRegularExpression α) :
    R.IsStarFree ↔ R.starCount = 0 := by
  rfl

instance (R : GeneralizedRegularExpression α) : Decidable R.IsStarFree :=
  decidable_of_iff (R.starCount = 0) (isStarFree_iff R).symm

/-- The empty-language expression `0` is star-free. -/
@[simp]
theorem isStarFree_zero : (0 : GeneralizedRegularExpression α).IsStarFree := by
  simp [IsStarFree]

/-- The empty-word expression `1` is star-free. -/
@[simp]
theorem isStarFree_one : (1 : GeneralizedRegularExpression α).IsStarFree := by
  simp [IsStarFree]

/-- Every single-letter expression `char a` is star-free. -/
@[simp]
theorem isStarFree_char (a : α) : (char a).IsStarFree := by
  simp [IsStarFree]

/-- A sum `P + Q` is star-free if and only if both `P` and `Q` are star-free. -/
@[grind =]
theorem isStarFree_add {P Q : GeneralizedRegularExpression α} :
    (P + Q).IsStarFree ↔ P.IsStarFree ∧ Q.IsStarFree := by
  simp [IsStarFree]

/-- A product `P * Q` is star-free if and only if both `P` and `Q` are star-free. -/
@[grind =]
theorem isStarFree_mul {P Q : GeneralizedRegularExpression α} :
    (P * Q).IsStarFree ↔ P.IsStarFree ∧ Q.IsStarFree := by
  simp [IsStarFree]

/-- No Kleene-star expression `P.star` is star-free. -/
@[simp]
theorem isStarFree_star (P : GeneralizedRegularExpression α) : ¬P.star.IsStarFree := by
  simp [IsStarFree]

/-- A complement `P.neg` is star-free if and only if `P` is star-free. -/
@[simp, grind =]
theorem isStarFree_neg {P : GeneralizedRegularExpression α} :
    P.neg.IsStarFree ↔ P.IsStarFree := by
  rfl

/-- A derived intersection `P.inter Q` is star-free if and only if both `P` and `Q` are
star-free. -/
@[grind =]
theorem isStarFree_inter {P Q : GeneralizedRegularExpression α} :
    (P.inter Q).IsStarFree ↔ P.IsStarFree ∧ Q.IsStarFree := by
  simp [IsStarFree]

/-- A generalized regular expression has star height `0` if and only if it is star-free. -/
theorem starHeight_eq_zero_iff_isStarFree (R : GeneralizedRegularExpression α) :
    R.starHeight = 0 ↔ R.IsStarFree := by
  induction R with
  | zero | epsilon | char _ => simp [zero_eq, epsilon_eq]
  | plus P Q ihP ihQ => simp [plus_eq, ihP, ihQ, isStarFree_add]
  | comp P Q ihP ihQ => simp [comp_eq, ihP, ihQ, isStarFree_mul]
  | star P _ => simp
  | neg P ihP => simp [ihP]

/-- Applying Kleene star to a star-free expression yields star height at most `1`. -/
theorem IsStarFree.star_starHeight_le_one {R : GeneralizedRegularExpression α}
    (h : R.IsStarFree) : R.star.starHeight ≤ 1 := by
  have h0 : R.starHeight = 0 := (starHeight_eq_zero_iff_isStarFree R).mpr h
  simp [h0]

/-- Inductive fragment of regular expressions over star-free generalized regular expressions:
closed under star-free expressions, union, concatenation, and Kleene star. -/
inductive IsReOverStarFree : GeneralizedRegularExpression α → Prop
  /-- Every star-free generalized regular expression belongs to `IsReOverStarFree`. -/
  | of_isStarFree {R : GeneralizedRegularExpression α} : R.IsStarFree → IsReOverStarFree R
  /-- Closure under binary disjunction `P + Q`. -/
  | plus {P Q : GeneralizedRegularExpression α} :
      IsReOverStarFree P → IsReOverStarFree Q → IsReOverStarFree (P + Q)
  /-- Closure under binary concatenation `P * Q`. -/
  | comp {P Q : GeneralizedRegularExpression α} :
      IsReOverStarFree P → IsReOverStarFree Q → IsReOverStarFree (P * Q)
  /-- Closure under Kleene star `P.star`. -/
  | star {P : GeneralizedRegularExpression α} :
      IsReOverStarFree P → IsReOverStarFree P.star

/-- The empty expression `0` is a regular expression over star-free expressions. -/
@[simp]
theorem isReOverStarFree_zero : (0 : GeneralizedRegularExpression α).IsReOverStarFree :=
  .of_isStarFree isStarFree_zero

/-- The empty-word expression `1` is a regular expression over star-free expressions. -/
@[simp]
theorem isReOverStarFree_one : (1 : GeneralizedRegularExpression α).IsReOverStarFree :=
  .of_isStarFree isStarFree_one

/-- Every single-character expression `char a` is a regular expression over star-free
expressions. -/
@[simp]
theorem isReOverStarFree_char (a : α) : (char a).IsReOverStarFree :=
  .of_isStarFree (isStarFree_char a)

/-- `P + Q` belongs to `IsReOverStarFree` if and only if both `P` and `Q` do. -/
theorem isReOverStarFree_add_iff {P Q : GeneralizedRegularExpression α} :
    (P + Q).IsReOverStarFree ↔ P.IsReOverStarFree ∧ Q.IsReOverStarFree := by
  constructor
  · intro h
    cases h with
    | of_isStarFree h0 =>
      obtain ⟨hP, hQ⟩ := (isStarFree_add (P := P) (Q := Q)).mp h0
      exact ⟨.of_isStarFree hP, .of_isStarFree hQ⟩
    | plus hP hQ => exact ⟨hP, hQ⟩
  · rintro ⟨hP, hQ⟩
    exact hP.plus hQ

/-- `P * Q` belongs to `IsReOverStarFree` if and only if both `P` and `Q` do. -/
theorem isReOverStarFree_mul_iff {P Q : GeneralizedRegularExpression α} :
    (P * Q).IsReOverStarFree ↔ P.IsReOverStarFree ∧ Q.IsReOverStarFree := by
  constructor
  · intro h
    cases h with
    | of_isStarFree h0 =>
      obtain ⟨hP, hQ⟩ := (isStarFree_mul (P := P) (Q := Q)).mp h0
      exact ⟨.of_isStarFree hP, .of_isStarFree hQ⟩
    | comp hP hQ => exact ⟨hP, hQ⟩
  · rintro ⟨hP, hQ⟩
    exact hP.comp hQ

/-- `P.star` belongs to `IsReOverStarFree` if and only if `P` does. -/
@[simp]
theorem isReOverStarFree_star_iff {P : GeneralizedRegularExpression α} :
    P.star.IsReOverStarFree ↔ P.IsReOverStarFree := by
  constructor
  · intro h
    cases h with
    | of_isStarFree h0 => exact absurd h0 (isStarFree_star P)
    | star hP => exact hP
  · exact IsReOverStarFree.star

/-- `P.neg` belongs to `IsReOverStarFree` if and only if `P` is star-free. -/
@[simp]
theorem isReOverStarFree_neg_iff {P : GeneralizedRegularExpression α} :
    P.neg.IsReOverStarFree ↔ P.IsStarFree := by
  constructor
  · intro h
    cases h with
    | of_isStarFree h0 => exact (isStarFree_neg (P := P)).mp h0
  · intro h
    exact .of_isStarFree ((isStarFree_neg (P := P)).mpr h)

/-- `P.inter Q` belongs to `IsReOverStarFree` if and only if both `P` and `Q` are star-free. -/
theorem isReOverStarFree_inter_iff {P Q : GeneralizedRegularExpression α} :
    (P.inter Q).IsReOverStarFree ↔ P.IsStarFree ∧ Q.IsStarFree := by
  rw [inter_def, isReOverStarFree_neg_iff, isStarFree_add, isStarFree_neg, isStarFree_neg]

/-- Every star-free generalized regular expression is a regular expression over star-free
expressions. -/
theorem IsStarFree.isReOverStarFree {R : GeneralizedRegularExpression α}
    (h : R.IsStarFree) : R.IsReOverStarFree :=
  .of_isStarFree h

/-- Every ordinary regular expression embeds into `IsReOverStarFree`. -/
theorem isReOverStarFree_ofRegularExpression (P : _root_.RegularExpression α) :
    (ofRegularExpression P).IsReOverStarFree := by
  induction P with
  | zero => exact isReOverStarFree_zero
  | epsilon => exact isReOverStarFree_one
  | char a => exact isReOverStarFree_char a
  | plus P Q ihP ihQ => exact ihP.plus ihQ
  | comp P Q ihP ihQ => exact ihP.comp ihQ
  | star P ihP => exact ihP.star

example :
    let R : GeneralizedRegularExpression Bool := char true + (char false).neg
    R.IsStarFree ∧ R.IsReOverStarFree ∧ [true] ∈ R.matches' ∧ [false] ∉ R.matches' := by
  intro R
  refine ⟨by simp [R, isStarFree_add], ?_, ?_, ?_⟩
  · exact (show R.IsStarFree by simp [R, isStarFree_add]).isReOverStarFree
  · rw [matches'_add, matches'_char, _root_.Language.mem_add]
    exact Or.inl rfl
  · rw [matches'_add, matches'_char, matches'_neg, _root_.Language.mem_add]
    rintro (h | h)
    · cases h
    · exact h rfl

example :
    ¬(GeneralizedRegularExpression.char true).star.IsStarFree ∧
      (GeneralizedRegularExpression.char true).star.IsReOverStarFree :=
  ⟨isStarFree_star _, (isReOverStarFree_char true).star⟩

end GeneralizedRegularExpression

namespace Language

variable {α : Type u}

/-- A formal language is *star-free* if it is matched by some star-free generalized regular
expression. -/
def IsStarFree (L : _root_.Language α) : Prop :=
  ∃ R : GeneralizedRegularExpression α, R.IsStarFree ∧ R.matches' = L

/-- Definitional characterization of `PaperLib.Language.IsStarFree`. -/
theorem isStarFree_def (L : _root_.Language α) :
    IsStarFree L ↔ ∃ R : GeneralizedRegularExpression α, R.IsStarFree ∧ R.matches' = L := by
  rfl

/-- The empty language `0` is star-free. -/
@[simp]
theorem isStarFree_zero : IsStarFree (0 : _root_.Language α) :=
  ⟨0, GeneralizedRegularExpression.isStarFree_zero, GeneralizedRegularExpression.matches'_zero⟩

/-- The singleton empty-word language `1` is star-free. -/
@[simp]
theorem isStarFree_one : IsStarFree (1 : _root_.Language α) :=
  ⟨1, GeneralizedRegularExpression.isStarFree_one, GeneralizedRegularExpression.matches'_one⟩

/-- Every single-character language `{[a]}` is star-free. -/
@[simp]
theorem isStarFree_singleton_char (a : α) : IsStarFree ({[a]} : _root_.Language α) :=
  ⟨.char a, GeneralizedRegularExpression.isStarFree_char a,
    GeneralizedRegularExpression.matches'_char a⟩

/-- Star-free languages are closed under union. -/
theorem IsStarFree.add {L₁ L₂ : _root_.Language α} (h₁ : IsStarFree L₁) (h₂ : IsStarFree L₂) :
    IsStarFree (L₁ + L₂) := by
  obtain ⟨R₁, hR₁, rfl⟩ := h₁
  obtain ⟨R₂, hR₂, rfl⟩ := h₂
  exact ⟨R₁ + R₂, GeneralizedRegularExpression.isStarFree_add.mpr ⟨hR₁, hR₂⟩,
    GeneralizedRegularExpression.matches'_add R₁ R₂⟩

/-- Star-free languages are closed under complement. -/
theorem IsStarFree.compl {L : _root_.Language α} (h : IsStarFree L) : IsStarFree Lᶜ := by
  obtain ⟨R, hR, rfl⟩ := h
  exact ⟨R.neg, hR, GeneralizedRegularExpression.matches'_neg R⟩

/-- The universal language `⊤` is star-free. -/
@[simp]
theorem isStarFree_top : IsStarFree (⊤ : _root_.Language α) := by
  rw [← compl_bot]
  exact isStarFree_zero.compl

/-- A language's complement is star-free if and only if the language itself is star-free. -/
@[simp]
theorem isStarFree_compl_iff {L : _root_.Language α} : IsStarFree Lᶜ ↔ IsStarFree L :=
  ⟨fun h ↦ by rw [← _root_.Language.compl_compl L]; exact h.compl, IsStarFree.compl⟩

/-- Star-free languages are closed under intersection. -/
theorem IsStarFree.inf {L₁ L₂ : _root_.Language α} (h₁ : IsStarFree L₁) (h₂ : IsStarFree L₂) :
    IsStarFree (L₁ ⊓ L₂) := by
  obtain ⟨R₁, hR₁, rfl⟩ := h₁
  obtain ⟨R₂, hR₂, rfl⟩ := h₂
  exact ⟨R₁.inter R₂, GeneralizedRegularExpression.isStarFree_inter.mpr ⟨hR₁, hR₂⟩,
    GeneralizedRegularExpression.matches'_inter R₁ R₂⟩

/-- Star-free languages are closed under concatenation. -/
theorem IsStarFree.mul {L₁ L₂ : _root_.Language α} (h₁ : IsStarFree L₁) (h₂ : IsStarFree L₂) :
    IsStarFree (L₁ * L₂) := by
  obtain ⟨R₁, hR₁, rfl⟩ := h₁
  obtain ⟨R₂, hR₂, rfl⟩ := h₂
  exact ⟨R₁ * R₂, GeneralizedRegularExpression.isStarFree_mul.mpr ⟨hR₁, hR₂⟩,
    GeneralizedRegularExpression.matches'_mul R₁ R₂⟩

/-- Star-free languages are closed under set difference. -/
theorem IsStarFree.sdiff {L₁ L₂ : _root_.Language α} (h₁ : IsStarFree L₁) (h₂ : IsStarFree L₂) :
    IsStarFree (L₁ \ L₂) := by
  rw [sdiff_eq]
  exact h₁.inf h₂.compl

/-- An ordinary regular expression with `starCount = 0` matches a star-free language. -/
theorem isStarFree_ofRegularExpression {P : _root_.RegularExpression α}
    (h : PaperLib.RegularExpression.starCount P = 0) : IsStarFree P.matches' :=
  ⟨.ofRegularExpression P,
    (GeneralizedRegularExpression.isStarFree_iff _).mpr
      ((GeneralizedRegularExpression.starCount_ofRegularExpression P).trans h),
    GeneralizedRegularExpression.matches'_ofRegularExpression P⟩

/-- A language `L` *separates* `A` from `B` if `L` contains all words in `A` and is disjoint from
`B`. -/
def Separates (L A B : _root_.Language α) : Prop :=
  (∀ w ∈ A, w ∈ L) ∧ (∀ w ∈ B, w ∉ L)

/-- Definitional characterization of `PaperLib.Language.Separates`. -/
theorem separates_def (L A B : _root_.Language α) :
    Separates L A B ↔ (∀ w ∈ A, w ∈ L) ∧ (∀ w ∈ B, w ∉ L) := by
  rfl

/-- `L` separates `A` from `B` if and only if `A ≤ L` and `L ≤ Bᶜ`. -/
theorem separates_iff_le (L A B : _root_.Language α) :
    Separates L A B ↔ A ≤ L ∧ L ≤ Bᶜ := by
  constructor
  · rintro ⟨hA, hB⟩
    exact ⟨hA, fun _ hwL hwB ↦ hB _ hwB hwL⟩
  · rintro ⟨hA, hB⟩
    exact ⟨hA, fun _ hwB hwL ↦ hB hwL hwB⟩

/-- `L` separates `A` from `Aᶜ` if and only if `L = A`. -/
theorem separates_compl_iff_eq (L A : _root_.Language α) :
    Separates L A Aᶜ ↔ L = A := by
  rw [separates_iff_le, compl_compl, and_comm, le_antisymm_iff]

/-- Separation is antitonic in both separated languages. -/
theorem Separates.mono {L A B A' B' : _root_.Language α} (h : Separates L A B)
    (hA : A' ≤ A) (hB : B' ≤ B) : Separates L A' B' :=
  ⟨fun w hw ↦ h.1 w (hA hw), fun w hw ↦ h.2 w (hB hw)⟩

/-- Complementing the separator swaps the two separated languages. -/
theorem separates_compl_left_iff (L A B : _root_.Language α) :
    Separates Lᶜ A B ↔ Separates L B A :=
  ⟨fun ⟨hA, hB⟩ ↦ ⟨fun w hw ↦ Classical.not_not.mp (hB w hw), hA⟩,
    fun ⟨hB, hA⟩ ↦ ⟨hA, fun w hw hL ↦ hL (hB w hw)⟩⟩

/-- Any two separable languages are disjoint. -/
theorem Separates.disjoint {L A B : _root_.Language α} (h : Separates L A B) : Disjoint A B :=
  Set.disjoint_left.mpr fun w hwA hwB ↦ h.2 w hwB (h.1 w hwA)

/-- If `L₁` separates `A₁` from `B` and `L₂` separates `A₂` from `B`, then `L₁ + L₂` separates
`A₁ + A₂` from `B`. -/
theorem Separates.add_left {L₁ L₂ A₁ A₂ B : _root_.Language α}
    (h₁ : Separates L₁ A₁ B) (h₂ : Separates L₂ A₂ B) :
    Separates (L₁ + L₂) (A₁ + A₂) B := by
  refine ⟨?_, ?_⟩
  · rintro w (hw | hw)
    · exact Or.inl (h₁.1 w hw)
    · exact Or.inr (h₂.1 w hw)
  · intro w hw hmem
    rcases hmem with hmem | hmem
    · exact h₁.2 w hw hmem
    · exact h₂.2 w hw hmem

/-- If `L₁` separates `A` from `B₁` and `L₂` separates `A` from `B₂`, then `L₁ ⊓ L₂` separates
`A` from `B₁ + B₂`. -/
theorem Separates.inf_right {L₁ L₂ A B₁ B₂ : _root_.Language α}
    (h₁ : Separates L₁ A B₁) (h₂ : Separates L₂ A B₂) :
    Separates (L₁ ⊓ L₂) A (B₁ + B₂) := by
  refine ⟨fun w hw ↦ ⟨h₁.1 w hw, h₂.1 w hw⟩, ?_⟩
  · rintro w (hw | hw) ⟨hmem₁, hmem₂⟩
    · exact h₁.2 w hw hmem₁
    · exact h₂.2 w hw hmem₂

example :
    IsStarFree (({[true]} : _root_.Language Bool) + ({[false]} : _root_.Language Bool)ᶜ) ∧
      Separates ({[true]} : _root_.Language Bool) {[true]} {[false]} := by
  refine ⟨(isStarFree_singleton_char true).add (isStarFree_singleton_char false).compl, ?_⟩
  rw [separates_def]
  refine ⟨fun w hw ↦ hw, fun w hw hmem ↦ ?_⟩
  change w = [false] at hw
  change w = [true] at hmem
  cases hw.symm.trans hmem

end Language

end PaperLib
