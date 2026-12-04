module

public import Mathlib.Data.Set.BooleanAlgebra

/-!
# Leibniz–Cayley Algebras and Relational Term-Logic Calculus

This module develops the equational and relational algebraic foundations of Leibniz–Cayley term
logic (`PaperLib.TermLogic.LeibnizCayleyRelAlgebra` and `PaperLib.TermLogic.LeibnizCayleyAlgebra`),
the canonical bridge from Boolean algebras
(`PaperLib.TermLogic.BooleanAlgebra.toLeibnizCayleyAlgebra`), the concrete power-set instance
(`PaperLib.TermLogic.Set.instLeibnizCayleyAlgebra`), the derived syllogistic and term-algebraic
calculus, and separation witnesses showing that neither idempotence of multiplication, involutivity
of complementation, nor empty-element absorption in general relational models follows without the
full Leibniz–Cayley axioms:

1. **Relational and inequality-based Leibniz–Cayley algebras**:
   - `PaperLib.TermLogic.LeibnizCayleyRelAlgebra`: an algebraic structure
     `(α, mul, compl, empty, rel)` equipped with a commutative, associative term product `mul`,
     term complementation `compl`, a distinguished empty term `empty`, and an arbitrary dyadic
     relation `rel` satisfying right factor inhabitation `rel (mul b c) empty → rel c empty`,
     universal affirmative contraposition `mul b c = b ↔ mul (compl c) (compl b) = compl c`, and
     universal negative conversion `mul b (compl c) = b ↔ mul c (compl b) = c`.
   - `PaperLib.TermLogic.LeibnizCayleyAlgebra`: the inequality specialization where inhabitation is
     non-emptiness `b ≠ empty`, together with the reducible conversion
     `PaperLib.TermLogic.LeibnizCayleyAlgebra.toLeibnizCayleyRelAlgebra`.
2. **Boolean and power-set bridges**:
   - `PaperLib.TermLogic.BooleanAlgebra.toLeibnizCayleyAlgebra`: canonical bridge on any
     `BooleanAlgebra B` with `mul := (· ⊓ ·)`, `compl := compl`, and `empty := ⊥`.
   - `PaperLib.TermLogic.Set.instLeibnizCayleyAlgebra`: concrete instance on `Set α` with
     intersection, set complement, and `∅`, alongside characterizations of `mul s t = s` (`s ⊆ t`)
     and `mul s (compl t) = s` (`Disjoint s t`).
3. **Leibniz–Cayley calculus and separation witnesses**:
   - Left factor inhabitation (`mul_rel_left`, `mul_ne_empty_left`), empty absorption (`mul_empty`,
     `empty_mul`), universal unit absorption (`mul_compl_empty`, `compl_empty_mul`), subalternation
     with inhabited subject, transposed subalternation, greatest lower bound composition,
     monotonicity of inhabitation, and classical syllogistic moods (Barbara, Celarent, Darii,
     Ferio, Darapti, Felapton).
   - Non-Boolean witness on `Option ℕ` (`exists_nonIdempotent_leibnizCayleyAlgebra`) and relational
     non-absorption witness on `Bool` (`exists_leibnizCayleyRelAlgebra_not_mul_empty`).

## Main declarations

- `PaperLib.TermLogic.LeibnizCayleyRelAlgebra`, `PaperLib.TermLogic.LeibnizCayleyAlgebra`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.toLeibnizCayleyRelAlgebra`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.toLeibnizCayleyRelAlgebra_mul`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.toLeibnizCayleyRelAlgebra_compl`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.toLeibnizCayleyRelAlgebra_empty`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.toLeibnizCayleyRelAlgebra_rel`.
- `PaperLib.TermLogic.BooleanAlgebra.toLeibnizCayleyAlgebra`,
  `PaperLib.TermLogic.BooleanAlgebra.toLeibnizCayleyAlgebra_mul`,
  `PaperLib.TermLogic.BooleanAlgebra.toLeibnizCayleyAlgebra_compl`,
  `PaperLib.TermLogic.BooleanAlgebra.toLeibnizCayleyAlgebra_empty`.
- `PaperLib.TermLogic.Set.instLeibnizCayleyAlgebra`,
  `PaperLib.TermLogic.Set.leibnizCayley_mul`, `PaperLib.TermLogic.Set.leibnizCayley_compl`,
  `PaperLib.TermLogic.Set.leibnizCayley_empty`,
  `PaperLib.TermLogic.Set.leibnizCayley_mul_eq_self_iff`,
  `PaperLib.TermLogic.Set.leibnizCayley_mul_compl_eq_self_iff`.
- `PaperLib.TermLogic.LeibnizCayleyRelAlgebra.mul_rel_left`,
  `PaperLib.TermLogic.LeibnizCayleyRelAlgebra.mul_rel_comm`,
  `PaperLib.TermLogic.LeibnizCayleyRelAlgebra.mul_rel_empty_of_mul_eq_self`,
  `PaperLib.TermLogic.LeibnizCayleyRelAlgebra.mul_compl_rel_empty_of_mul_compl_eq_self`,
  `PaperLib.TermLogic.LeibnizCayleyRelAlgebra.mul_mul_eq_self`,
  `PaperLib.TermLogic.LeibnizCayleyRelAlgebra.rel_empty_of_mul_eq_self`,
  `PaperLib.TermLogic.LeibnizCayleyRelAlgebra.mul_eq_self_trans`,
  `PaperLib.TermLogic.LeibnizCayleyRelAlgebra.mul_compl_eq_self_of_mul_eq_self`,
  `PaperLib.TermLogic.LeibnizCayleyRelAlgebra.mul_rel_of_mul_eq_self_right`,
  `PaperLib.TermLogic.LeibnizCayleyRelAlgebra.mul_compl_rel_of_mul_compl_eq_self_right`.
- `PaperLib.TermLogic.LeibnizCayleyAlgebra.mul_ne_empty_left`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.mul_ne_empty_comm`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.mul_empty`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.empty_mul`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.mul_compl_empty`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.compl_empty_mul`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.mul_empty_eq_self_iff`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.mul_ne_empty_of_mul_eq_self`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.mul_compl_ne_empty_of_mul_compl_eq_self`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.eq_empty_or_mul_compl_ne_empty`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.eq_empty_or_mul_ne_empty`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.mul_mul_eq_self`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.ne_empty_of_mul_eq_self`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.mul_eq_self_trans`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.mul_compl_eq_self_of_mul_eq_self`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.mul_ne_empty_of_mul_eq_self_right`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.mul_compl_ne_empty_of_mul_compl_eq_self_right`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.mul_ne_empty_of_mul_eq_self_of_ne_empty`,
  `PaperLib.TermLogic.LeibnizCayleyAlgebra.mul_compl_ne_empty_of_mul_compl_eq_self_of_ne_empty`.
- `PaperLib.TermLogic.exists_nonIdempotent_leibnizCayleyAlgebra`,
  `PaperLib.TermLogic.exists_leibnizCayleyRelAlgebra_not_mul_empty`.

## References

- H.-N. Castañeda, *Leibniz's syllogistico-propositional calculus*, Notre Dame Journal of Formal
  Logic, 1976, DOI `10.1305/ndjfl/1093887721`.
- D. D. Merrill, *Augustus De Morgan and the Logic of Relations*, Springer, 1990,
  DOI `10.1007/978-94-009-2047-7`.
- A. G. Rodrigues and E. M. Dias, *Proofs of valid categorical syllogisms in one diagrammatic and
  two symbolic axiomatic systems*, 2023, DOI `10.48550/arxiv.2308.12973`.
-/

public section

namespace PaperLib

namespace TermLogic

/-! ### Relational and Inequality-Based Leibniz–Cayley Algebras -/

/-- A relational Leibniz–Cayley algebra `(α, mul, compl, empty, rel)` generalizes Leibniz–Cayley
term algebras by replacing non-emptiness `· ≠ empty` with an arbitrary dyadic relation `rel`
satisfying right factor inhabitation `rel (mul b c) empty → rel c empty`. -/
@[ext]
class LeibnizCayleyRelAlgebra (α : Type*) where
  /-- Term multiplication (conjunction / juxtaposition) on `α`. -/
  mul : α → α → α
  /-- Term complementation (negation) on `α`. -/
  compl : α → α
  /-- Distinguished empty (null / contradictory) term of `α`. -/
  empty : α
  /-- Graph of the dyadic relation on `α` generalizing inequality `· ≠ empty`. -/
  relSet : Set (α × α)
  /-- Commutativity of term multiplication: `mul b c = mul c b`. -/
  mul_comm : ∀ b c : α, mul b c = mul c b
  /-- Associativity of term multiplication: `mul b (mul c d) = mul (mul b c) d`. -/
  mul_assoc : ∀ b c d : α, mul b (mul c d) = mul (mul b c) d
  /-- Right factor inhabitation: if `(mul b c, empty) ∈ relSet`, then `(c, empty) ∈ relSet`. -/
  mul_rel_right : ∀ {b c : α}, (mul b c, empty) ∈ relSet → (c, empty) ∈ relSet
  /-- Contraposition for universal affirmative propositions:
  `mul b c = b ↔ mul (compl c) (compl b) = compl c`. -/
  mul_eq_self_iff_compl : ∀ b c : α, mul b c = b ↔ mul (compl c) (compl b) = compl c
  /-- Conversion for universal negative propositions:
  `mul b (compl c) = b ↔ mul c (compl b) = c`. -/
  mul_compl_eq_self_iff : ∀ b c : α, mul b (compl c) = b ↔ mul c (compl b) = c

/-- Dyadic relation `rel b c` of a `LeibnizCayleyRelAlgebra`, defined as `(b, c) ∈ relSet`. -/
abbrev LeibnizCayleyRelAlgebra.rel {α : Type*} [LeibnizCayleyRelAlgebra α] (b c : α) :
    Prop :=
  (b, c) ∈ LeibnizCayleyRelAlgebra.relSet

/-- A Leibniz–Cayley algebra `(α, mul, compl, empty)` models algebraic term logic with commutative
and associative term multiplication `mul`, term complementation `compl`, and empty term `empty`
satisfying right factor non-emptiness, contraposition, and negative conversion. -/
@[ext]
class LeibnizCayleyAlgebra (α : Type*) where
  /-- Term multiplication (conjunction / juxtaposition) on `α`. -/
  mul : α → α → α
  /-- Term complementation (negation) on `α`. -/
  compl : α → α
  /-- Distinguished empty (null / contradictory) term of `α`. -/
  empty : α
  /-- Commutativity of term multiplication: `mul b c = mul c b`. -/
  mul_comm : ∀ b c : α, mul b c = mul c b
  /-- Associativity of term multiplication: `mul b (mul c d) = mul (mul b c) d`. -/
  mul_assoc : ∀ b c d : α, mul b (mul c d) = mul (mul b c) d
  /-- Right factor non-emptiness: if `mul b c ≠ empty`, then `c ≠ empty`. -/
  mul_ne_empty_right : ∀ {b c : α}, mul b c ≠ empty → c ≠ empty
  /-- Contraposition for universal affirmative propositions:
  `mul b c = b ↔ mul (compl c) (compl b) = compl c`. -/
  mul_eq_self_iff_compl : ∀ b c : α, mul b c = b ↔ mul (compl c) (compl b) = compl c
  /-- Conversion for universal negative propositions:
  `mul b (compl c) = b ↔ mul c (compl b) = c`. -/
  mul_compl_eq_self_iff : ∀ b c : α, mul b (compl c) = b ↔ mul c (compl b) = c

/-! ### Calculus of Relational Leibniz–Cayley Algebras -/

namespace LeibnizCayleyRelAlgebra

section Calculus

variable {α : Type*} [LeibnizCayleyRelAlgebra α]

/-- Left factor inhabitation: if `rel (mul b c) empty`, then `rel b empty`. -/
theorem mul_rel_left {b c : α} (h : rel (mul b c) empty) : rel b empty := by
  rw [mul_comm] at h
  exact mul_rel_right h

/-- Symmetry of product inhabitation: `rel (mul b c) empty ↔ rel (mul c b) empty`. -/
theorem mul_rel_comm {b c : α} : rel (mul b c) empty ↔ rel (mul c b) empty := by
  rw [mul_comm]

/-- Subalternation with inhabited subject for universal affirmative propositions: if `mul b c = b`
and `rel b empty`, then `rel (mul b c) empty`. -/
theorem mul_rel_empty_of_mul_eq_self {b c : α} (hbc : mul b c = b) (hb : rel b empty) :
    rel (mul b c) empty := by
  rwa [hbc]

/-- Subalternation with inhabited subject for universal negative propositions: if
`mul b (compl c) = b` and `rel b empty`, then `rel (mul b (compl c)) empty`. -/
theorem mul_compl_rel_empty_of_mul_compl_eq_self {b c : α} (hbc : mul b (compl c) = b)
    (hb : rel b empty) : rel (mul b (compl c)) empty := by
  rwa [hbc]

/-- Greatest lower bound property for universal affirmative propositions: if `mul b c = b` and
`mul b d = b`, then `mul b (mul c d) = b`. -/
theorem mul_mul_eq_self {b c d : α} (hbc : mul b c = b) (hbd : mul b d = b) :
    mul b (mul c d) = b := by
  rw [mul_assoc, hbc, hbd]

/-- Monotonicity of inhabitation: if `rel b empty` and `mul b c = b`, then `rel c empty`. -/
theorem rel_empty_of_mul_eq_self {b c : α} (hb : rel b empty) (hbc : mul b c = b) :
    rel c empty :=
  mul_rel_right (hbc ▸ hb)

/-- Transitivity of universal affirmative propositions (Barbara): if `mul b c = b` and
`mul c d = c`, then `mul b d = b`. -/
theorem mul_eq_self_trans {b c d : α} (hbc : mul b c = b) (hcd : mul c d = c) :
    mul b d = b := by
  calc
    mul b d = mul (mul b c) d := by rw [hbc]
    _ = mul b (mul c d) := (mul_assoc b c d).symm
    _ = mul b c := by rw [hcd]
    _ = b := hbc

/-- Mixed transitivity with universal negative major premise (Celarent): if `mul b c = b` and
`mul c (compl d) = c`, then `mul b (compl d) = b`. -/
theorem mul_compl_eq_self_of_mul_eq_self {b c d : α} (hbc : mul b c = b)
    (hcd : mul c (compl d) = c) : mul b (compl d) = b :=
  mul_eq_self_trans hbc hcd

/-- Relational particular affirmative syllogism (Darii): if `rel (mul a b) empty` and
`mul b c = b`, then `rel (mul a c) empty`. -/
theorem mul_rel_of_mul_eq_self_right {a b c : α} (hab : rel (mul a b) empty)
    (hbc : mul b c = b) : rel (mul a c) empty := by
  have h : rel (mul (mul a c) b) empty := by
    rwa [← mul_assoc, mul_comm c b, hbc]
  exact mul_rel_left h

/-- Relational particular negative syllogism (Ferio): if `rel (mul a b) empty` and
`mul b (compl c) = b`, then `rel (mul a (compl c)) empty`. -/
theorem mul_compl_rel_of_mul_compl_eq_self_right {a b c : α} (hab : rel (mul a b) empty)
    (hbc : mul b (compl c) = b) : rel (mul a (compl c)) empty :=
  mul_rel_of_mul_eq_self_right hab hbc

end Calculus

end LeibnizCayleyRelAlgebra

/-! ### Relational Bridge and Calculus of Leibniz–Cayley Algebras -/

namespace LeibnizCayleyAlgebra

/-- Every `LeibnizCayleyAlgebra` induces a `LeibnizCayleyRelAlgebra` with `rel := (· ≠ ·)`.
Exposed as an `@[instance_reducible] def` rather than a global instance to avoid typeclass
diamonds. -/
@[expose, instance_reducible]
def toLeibnizCayleyRelAlgebra {α : Type*} [LeibnizCayleyAlgebra α] :
    LeibnizCayleyRelAlgebra α where
  mul := mul
  compl := compl
  empty := empty
  relSet := {p | p.1 ≠ p.2}
  mul_comm := mul_comm
  mul_assoc := mul_assoc
  mul_rel_right := mul_ne_empty_right
  mul_eq_self_iff_compl := mul_eq_self_iff_compl
  mul_compl_eq_self_iff := mul_compl_eq_self_iff

/-- Projection lemma for `mul` on `LeibnizCayleyAlgebra.toLeibnizCayleyRelAlgebra`. -/
@[simp]
theorem toLeibnizCayleyRelAlgebra_mul {α : Type*} [LeibnizCayleyAlgebra α] (b c : α) :
    @LeibnizCayleyRelAlgebra.mul α toLeibnizCayleyRelAlgebra b c = mul b c := rfl

/-- Projection lemma for `compl` on `LeibnizCayleyAlgebra.toLeibnizCayleyRelAlgebra`. -/
@[simp]
theorem toLeibnizCayleyRelAlgebra_compl {α : Type*} [LeibnizCayleyAlgebra α] (b : α) :
    @LeibnizCayleyRelAlgebra.compl α toLeibnizCayleyRelAlgebra b = compl b := rfl

/-- Projection lemma for `empty` on `LeibnizCayleyAlgebra.toLeibnizCayleyRelAlgebra`. -/
@[simp]
theorem toLeibnizCayleyRelAlgebra_empty {α : Type*} [LeibnizCayleyAlgebra α] :
    @LeibnizCayleyRelAlgebra.empty α toLeibnizCayleyRelAlgebra = empty := rfl

/-- Projection lemma for `rel` on `LeibnizCayleyAlgebra.toLeibnizCayleyRelAlgebra`. -/
@[simp]
theorem toLeibnizCayleyRelAlgebra_rel {α : Type*} [LeibnizCayleyAlgebra α] (b c : α) :
    @LeibnizCayleyRelAlgebra.rel α toLeibnizCayleyRelAlgebra b c ↔ b ≠ c := Iff.rfl

section Calculus

variable {α : Type*} [LeibnizCayleyAlgebra α]

/-- Left factor non-emptiness: if `mul b c ≠ empty`, then `b ≠ empty`. -/
theorem mul_ne_empty_left {b c : α} (h : mul b c ≠ empty) : b ≠ empty :=
  @LeibnizCayleyRelAlgebra.mul_rel_left α toLeibnizCayleyRelAlgebra b c h

/-- Symmetry of product non-emptiness: `mul b c ≠ empty ↔ mul c b ≠ empty`. -/
theorem mul_ne_empty_comm {b c : α} : mul b c ≠ empty ↔ mul c b ≠ empty := by
  rw [mul_comm]

/-- Right absorption of the empty term: `mul b empty = empty`. -/
@[simp, grind =]
theorem mul_empty (b : α) : mul b empty = empty := by
  by_contra h
  exact mul_ne_empty_right h rfl

/-- Left absorption of the empty term: `mul empty c = empty`. -/
@[simp, grind =]
theorem empty_mul (c : α) : mul empty c = empty := by
  rw [mul_comm, mul_empty]

/-- Right identity law for the universal term `compl empty`: `mul b (compl empty) = b`. -/
@[simp, grind =]
theorem mul_compl_empty (b : α) : mul b (compl empty) = b :=
  (mul_compl_eq_self_iff b empty).mpr (empty_mul (compl b))

/-- Left identity law for the universal term `compl empty`: `mul (compl empty) b = b`. -/
@[simp, grind =]
theorem compl_empty_mul (b : α) : mul (compl empty) b = b := by
  rw [mul_comm, mul_compl_empty]

/-- An element `b` satisfies `mul b empty = b` if and only if `b = empty`. -/
theorem mul_empty_eq_self_iff (b : α) : mul b empty = b ↔ b = empty := by
  rw [mul_empty, eq_comm]

/-- Subalternation with inhabited subject for universal affirmative propositions: if `mul b c = b`
and `b ≠ empty`, then `mul b c ≠ empty`. -/
theorem mul_ne_empty_of_mul_eq_self {b c : α} (hbc : mul b c = b) (hb : b ≠ empty) :
    mul b c ≠ empty := by
  rwa [hbc]

/-- Subalternation with inhabited subject for universal negative propositions: if
`mul b (compl c) = b` and `b ≠ empty`, then `mul b (compl c) ≠ empty`. -/
theorem mul_compl_ne_empty_of_mul_compl_eq_self {b c : α} (hbc : mul b (compl c) = b)
    (hb : b ≠ empty) : mul b (compl c) ≠ empty := by
  rwa [hbc]

/-- Transposed subalternation for universal negative propositions: if `mul b (compl c) = b`, then
either `b = empty` or `mul b (compl c) ≠ empty`. -/
theorem eq_empty_or_mul_compl_ne_empty {b c : α} (hbc : mul b (compl c) = b) :
    b = empty ∨ mul b (compl c) ≠ empty := by
  by_cases hb : b = empty
  · exact Or.inl hb
  · exact Or.inr (mul_compl_ne_empty_of_mul_compl_eq_self hbc hb)

/-- Transposed subalternation for universal affirmative propositions: if `mul b c = b`, then
either `b = empty` or `mul b c ≠ empty`. -/
theorem eq_empty_or_mul_ne_empty {b c : α} (hbc : mul b c = b) :
    b = empty ∨ mul b c ≠ empty := by
  by_cases hb : b = empty
  · exact Or.inl hb
  · exact Or.inr (mul_ne_empty_of_mul_eq_self hbc hb)

/-- Greatest lower bound property for universal affirmative propositions: if `mul b c = b` and
`mul b d = b`, then `mul b (mul c d) = b`. -/
theorem mul_mul_eq_self {b c d : α} (hbc : mul b c = b) (hbd : mul b d = b) :
    mul b (mul c d) = b :=
  @LeibnizCayleyRelAlgebra.mul_mul_eq_self α toLeibnizCayleyRelAlgebra b c d hbc hbd

/-- Monotonicity of non-emptiness: if `b ≠ empty` and `mul b c = b`, then `c ≠ empty`. -/
theorem ne_empty_of_mul_eq_self {b c : α} (hb : b ≠ empty) (hbc : mul b c = b) :
    c ≠ empty :=
  mul_ne_empty_right (hbc ▸ hb)

/-- Transitivity of universal affirmative propositions (Barbara): if `mul b c = b` and
`mul c d = c`, then `mul b d = b`. -/
theorem mul_eq_self_trans {b c d : α} (hbc : mul b c = b) (hcd : mul c d = c) :
    mul b d = b :=
  @LeibnizCayleyRelAlgebra.mul_eq_self_trans α toLeibnizCayleyRelAlgebra b c d hbc hcd

/-- Mixed transitivity with universal negative major premise (Celarent): if `mul b c = b` and
`mul c (compl d) = c`, then `mul b (compl d) = b`. -/
theorem mul_compl_eq_self_of_mul_eq_self {b c d : α} (hbc : mul b c = b)
    (hcd : mul c (compl d) = c) : mul b (compl d) = b :=
  mul_eq_self_trans hbc hcd

/-- Particular affirmative syllogism (Darii): if `mul a b ≠ empty` and `mul b c = b`, then
`mul a c ≠ empty`. -/
theorem mul_ne_empty_of_mul_eq_self_right {a b c : α} (hab : mul a b ≠ empty)
    (hbc : mul b c = b) : mul a c ≠ empty :=
  @LeibnizCayleyRelAlgebra.mul_rel_of_mul_eq_self_right α toLeibnizCayleyRelAlgebra a b c hab hbc

/-- Particular negative syllogism (Ferio): if `mul a b ≠ empty` and `mul b (compl c) = b`, then
`mul a (compl c) ≠ empty`. -/
theorem mul_compl_ne_empty_of_mul_compl_eq_self_right {a b c : α} (hab : mul a b ≠ empty)
    (hbc : mul b (compl c) = b) : mul a (compl c) ≠ empty :=
  mul_ne_empty_of_mul_eq_self_right hab hbc

/-- Existential-import affirmative syllogism (Darapti): if `mul b a = b`, `mul b c = b`, and
`b ≠ empty`, then `mul a c ≠ empty`. -/
theorem mul_ne_empty_of_mul_eq_self_of_ne_empty {b a c : α} (hba : mul b a = b)
    (hbc : mul b c = b) (hb : b ≠ empty) : mul a c ≠ empty := by
  have h1 : mul a b ≠ empty := by
    rw [mul_comm]
    exact mul_ne_empty_of_mul_eq_self hba hb
  exact mul_ne_empty_of_mul_eq_self_right h1 hbc

/-- Existential-import negative syllogism (Felapton): if `mul b a = b`, `mul b (compl c) = b`, and
`b ≠ empty`, then `mul a (compl c) ≠ empty`. -/
theorem mul_compl_ne_empty_of_mul_compl_eq_self_of_ne_empty {b a c : α} (hba : mul b a = b)
    (hbc : mul b (compl c) = b) (hb : b ≠ empty) : mul a (compl c) ≠ empty :=
  mul_ne_empty_of_mul_eq_self_of_ne_empty hba hbc hb

end Calculus

end LeibnizCayleyAlgebra

/-! ### Canonical Boolean Algebra Bridge and Power-Set Instance -/

namespace BooleanAlgebra

/-- Canonical `LeibnizCayleyAlgebra` structure on any `BooleanAlgebra B`, interpreting term
multiplication as lattice meet `(· ⊓ ·)`, term complementation as Boolean complement `compl`,
and the empty term as `⊥`. Exposed as an `@[instance_reducible] def` rather than a global
instance to avoid typeclass diamonds. -/
@[expose, instance_reducible]
def toLeibnizCayleyAlgebra {B : Type*} [BooleanAlgebra B] : LeibnizCayleyAlgebra B where
  mul := (· ⊓ ·)
  compl := compl
  empty := ⊥
  mul_comm := inf_comm
  mul_assoc b c d := (inf_assoc b c d).symm
  mul_ne_empty_right h hc := h (by rw [hc, inf_bot_eq])
  mul_eq_self_iff_compl b c := by
    rw [inf_eq_left, inf_eq_left, compl_le_compl_iff_le]
  mul_compl_eq_self_iff b c := by
    rw [inf_eq_left, inf_eq_left, ← compl_le_compl_iff_le (x := b) (y := cᶜ), compl_compl]

/-- Evaluation of `LeibnizCayleyAlgebra.mul` on `BooleanAlgebra.toLeibnizCayleyAlgebra`. -/
@[simp]
theorem toLeibnizCayleyAlgebra_mul {B : Type*} [BooleanAlgebra B] (b c : B) :
    @LeibnizCayleyAlgebra.mul B toLeibnizCayleyAlgebra b c = b ⊓ c := rfl

/-- Evaluation of `LeibnizCayleyAlgebra.compl` on `BooleanAlgebra.toLeibnizCayleyAlgebra`. -/
@[simp]
theorem toLeibnizCayleyAlgebra_compl {B : Type*} [BooleanAlgebra B] (b : B) :
    @LeibnizCayleyAlgebra.compl B toLeibnizCayleyAlgebra b = bᶜ := rfl

/-- Evaluation of `LeibnizCayleyAlgebra.empty` on `BooleanAlgebra.toLeibnizCayleyAlgebra`. -/
@[simp]
theorem toLeibnizCayleyAlgebra_empty {B : Type*} [BooleanAlgebra B] :
    @LeibnizCayleyAlgebra.empty B toLeibnizCayleyAlgebra = (⊥ : B) := rfl

end BooleanAlgebra

namespace Set

/-- Canonical `LeibnizCayleyAlgebra` instance on the power-set Boolean algebra `Set α`, with
multiplication `s ∩ t`, complement `sᶜ`, and empty term `∅`. -/
instance instLeibnizCayleyAlgebra {α : Type*} : LeibnizCayleyAlgebra (Set α) :=
  BooleanAlgebra.toLeibnizCayleyAlgebra

/-- In `Set α`, `LeibnizCayleyAlgebra.mul` is set intersection `s ∩ t`. -/
@[simp]
theorem leibnizCayley_mul {α : Type*} (s t : Set α) :
    LeibnizCayleyAlgebra.mul s t = s ∩ t := rfl

/-- In `Set α`, `LeibnizCayleyAlgebra.compl` is set complement `sᶜ`. -/
@[simp]
theorem leibnizCayley_compl {α : Type*} (s : Set α) :
    LeibnizCayleyAlgebra.compl s = sᶜ := rfl

/-- In `Set α`, `LeibnizCayleyAlgebra.empty` is the empty set `∅`. -/
@[simp]
theorem leibnizCayley_empty {α : Type*} :
    (LeibnizCayleyAlgebra.empty : Set α) = ∅ := rfl

/-- In `Set α`, universal affirmative inclusion `mul s t = s` coincides with `s ⊆ t`. -/
theorem leibnizCayley_mul_eq_self_iff {α : Type*} {s t : Set α} :
    LeibnizCayleyAlgebra.mul s t = s ↔ s ⊆ t :=
  _root_.Set.inter_eq_left

/-- In `Set α`, universal negative exclusion `mul s (compl t) = s` coincides with
`Disjoint s t`. -/
theorem leibnizCayley_mul_compl_eq_self_iff {α : Type*} {s t : Set α} :
    LeibnizCayleyAlgebra.mul s (LeibnizCayleyAlgebra.compl t) = s ↔ Disjoint s t :=
  _root_.Set.inter_eq_left.trans _root_.Set.subset_compl_iff_disjoint_right

end Set

/-! ### Non-Boolean and Relational Separation Witnesses -/

private def optAddMul : Option ℕ → Option ℕ → Option ℕ
  | some m, some n => some (m + n)
  | _, _ => none

private def optAddCompl : Option ℕ → Option ℕ
  | none => some 0
  | some 0 => none
  | some (_ + 1) => some 1

private lemma optAddMul_eq_self_iff (b c : Option ℕ) :
    optAddMul b c = b ↔ b = none ∨ c = some 0 := by
  rcases b with _ | b <;> rcases c with _ | c <;> simp [optAddMul]

private lemma optAddCompl_eq_none_iff (b : Option ℕ) :
    optAddCompl b = none ↔ b = some 0 := by
  rcases b with _ | (_ | b) <;> simp [optAddCompl]

private lemma optAddCompl_eq_some_zero_iff (b : Option ℕ) :
    optAddCompl b = some 0 ↔ b = none := by
  rcases b with _ | (_ | b) <;> simp [optAddCompl]

/-- Non-Boolean witness: `Option ℕ` equipped with extended addition (`none` as `empty`) forms a
`LeibnizCayleyAlgebra` in which neither idempotence `mul b b = b` nor involutivity
`compl (compl b) = b` holds in general. -/
theorem exists_nonIdempotent_leibnizCayleyAlgebra :
    ∃ L : LeibnizCayleyAlgebra (Option ℕ),
      (∃ b : Option ℕ, @LeibnizCayleyAlgebra.mul (Option ℕ) L b b ≠ b) ∧
      (∃ b : Option ℕ,
        @LeibnizCayleyAlgebra.compl (Option ℕ) L
          (@LeibnizCayleyAlgebra.compl (Option ℕ) L b) ≠ b) := by
  let L : LeibnizCayleyAlgebra (Option ℕ) :=
    { mul := optAddMul
      compl := optAddCompl
      empty := none
      mul_comm := fun b c ↦ by
        rcases b with _ | b <;> rcases c with _ | c <;> simp [optAddMul, Nat.add_comm]
      mul_assoc := fun b c d ↦ by
        rcases b with _ | b <;> rcases c with _ | c <;> rcases d with _ | d <;>
          simp [optAddMul, Nat.add_assoc]
      mul_ne_empty_right := fun {b c} h hc ↦ by
        subst hc
        cases b <;> exact h rfl
      mul_eq_self_iff_compl := fun b c ↦ by
        rw [optAddMul_eq_self_iff, optAddMul_eq_self_iff, optAddCompl_eq_none_iff,
          optAddCompl_eq_some_zero_iff, or_comm]
      mul_compl_eq_self_iff := fun b c ↦ by
        rw [optAddMul_eq_self_iff, optAddMul_eq_self_iff, optAddCompl_eq_some_zero_iff,
          optAddCompl_eq_some_zero_iff, or_comm] }
  refine ⟨L, ⟨some 1, by decide⟩, ⟨some 2, by decide⟩⟩

/-- Relational separation witness: `Bool` with Boolean disjunction `(· || ·)`, `empty := false`,
and the empty relation `fun _ _ ↦ False` forms a `LeibnizCayleyRelAlgebra` in which
`mul b empty = empty` fails at `b = true`, demonstrating that `mul_ne_empty_right` cannot be
dropped in `LeibnizCayleyAlgebra.mul_empty`. -/
theorem exists_leibnizCayleyRelAlgebra_not_mul_empty :
    ∃ R : LeibnizCayleyRelAlgebra Bool,
      ∃ b : Bool,
        @LeibnizCayleyRelAlgebra.mul Bool R b (@LeibnizCayleyRelAlgebra.empty Bool R) ≠
          @LeibnizCayleyRelAlgebra.empty Bool R := by
  let R : LeibnizCayleyRelAlgebra Bool :=
    { mul := (· || ·)
      compl := not
      empty := false
      relSet := ∅
      mul_comm := Bool.or_comm
      mul_assoc := fun b c d ↦ (Bool.or_assoc b c d).symm
      mul_rel_right := fun h ↦ h
      mul_eq_self_iff_compl := by decide
      mul_compl_eq_self_iff := by decide }
  exact ⟨R, true, by decide⟩

end TermLogic

end PaperLib
