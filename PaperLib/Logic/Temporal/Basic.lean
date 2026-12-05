module

public import Mathlib.Order.Interval.Finset.Defs

/-!
# Bounded-Horizon Signal Temporal Logic: Syntax and Tarskian Trace Semantics

This module develops bounded-horizon Signal Temporal Logic (STL) over an arbitrary atomic
proposition type `P` and preordered time domain `(T, ≤)`:
- Nonempty closed order windows `IntervalWindow T` with degenerate point windows, full-horizon
  windows over bounded preorders, and finite support `Finset`s over locally finite preorders.
- Inductive temporal syntax `STLFormula P T` with Boolean connectives, windowed `eventually` and
  `always` modalities, causal prefix modalities (`alwaysBefore`, `eventuallyBefore`), future suffix
  modalities (`alwaysAfter`, `eventuallyAfter`), derived connectives (`imp`, `iff`, `xor`,
  `«until»`, `untilFull`), syntactic positivity (`IsPositive`), operator depth (`depth`), and
  covariant atomic renaming (`mapAtom`).
- Tarskian Boolean trace satisfaction `STLFormula.SatisfiesBool`, strict-positivity and
  nonnegativity signal threshold specializations `STLFormula.Satisfies` and
  `STLFormula.SatisfiesNonneg`, semantic equivalence `STLFormula.SemanticEquiv`, classical Boolean
  and temporal De Morgan equivalences, valuation monotonicity of positive formulas, and concrete
  two-step separation witnesses on `Fin 2`.

## Main declarations

- `IntervalWindow`, `IntervalWindow.point`, `IntervalWindow.full`, `IntervalWindow.toFinset`:
  bounded closed interval windows $[I.\mathrm{lower}, I.\mathrm{upper}]$ on preorders and locally
  finite orders.
- `STLFormula`, `STLFormula.imp`, `STLFormula.iff`, `STLFormula.xor`, `STLFormula.«until»`,
  `STLFormula.untilFull`: primitive and derived bounded-horizon Signal Temporal Logic syntax.
- `STLFormula.IsPositive`, `STLFormula.depth`, `STLFormula.mapAtom`: negation-freeness, operator
  depth, and functorial atomic renaming.
- `STLFormula.SatisfiesBool`, `STLFormula.Satisfies`, `STLFormula.SatisfiesNonneg`,
  `STLFormula.SemanticEquiv`: Boolean and signal-threshold Tarskian trace semantics and semantic
  equivalence.
- `STLFormula.IsPositive.satisfiesBool_mono`, `STLFormula.Satisfies.satisfiesNonneg`: valuation
  monotonicity and strict-to-nonnegative threshold relaxation on the positive fragment.
- `STLFormula.not_semanticEquiv_alwaysBefore_alwaysAfter`,
  `STLFormula.not_semanticEquiv_untilFull_eventually_alwaysAfter`: concrete `Fin 2` witnesses
  separating past-prefix operators from future-suffix counterparts.
-/

@[expose] public section

section IntervalWindows

/-- A nonempty closed order window `[lower, upper]` on a preordered time domain `T`. -/
@[ext]
structure IntervalWindow (T : Type*) [Preorder T] where
  /-- Lower endpoint of the time window. -/
  lower : T
  /-- Upper endpoint of the time window. -/
  upper : T
  /-- Order witness certifying `lower ≤ upper` so the closed interval is nonempty. -/
  lower_le_upper : lower ≤ upper

namespace IntervalWindow

section Preorder

variable {T : Type*} [Preorder T]

/-- Degenerate singleton window `[t, t]` centered at `t : T`. -/
def point (t : T) : IntervalWindow T := ⟨t, t, le_rfl⟩

/-- Definitional formula for `IntervalWindow.point`. -/
lemma point_def (t : T) : point t = ⟨t, t, le_rfl⟩ := rfl

/-- Lower endpoint of `IntervalWindow.point t`. -/
@[simp, grind =] theorem point_lower (t : T) : (point t).lower = t := rfl

/-- Upper endpoint of `IntervalWindow.point t`. -/
@[simp, grind =] theorem point_upper (t : T) : (point t).upper = t := rfl

/-- The lower endpoint `I.lower` belongs to `Set.Icc I.lower I.upper`. -/
theorem mem_Icc_lower (I : IntervalWindow T) : I.lower ∈ Set.Icc I.lower I.upper :=
  ⟨le_rfl, I.lower_le_upper⟩

/-- The upper endpoint `I.upper` belongs to `Set.Icc I.lower I.upper`. -/
theorem mem_Icc_upper (I : IntervalWindow T) : I.upper ∈ Set.Icc I.lower I.upper :=
  ⟨I.lower_le_upper, le_rfl⟩

/-- Every `IntervalWindow T` has nonempty underlying closed interval `Set.Icc I.lower I.upper`. -/
theorem nonempty_Icc (I : IntervalWindow T) : (Set.Icc I.lower I.upper).Nonempty :=
  ⟨I.lower, I.mem_Icc_lower⟩

end Preorder

section BoundedPreorder

variable {T : Type*} [Preorder T] [OrderBot T] [OrderTop T]

/-- The full-horizon interval window `[⊥, ⊤]` over a bounded preorder `T`. -/
def full : IntervalWindow T := ⟨⊥, ⊤, bot_le⟩

/-- Definitional formula for `IntervalWindow.full`. -/
lemma full_def : (full : IntervalWindow T) = ⟨⊥, ⊤, bot_le⟩ := rfl

/-- Lower endpoint of `IntervalWindow.full`. -/
@[simp, grind =] theorem full_lower : (full : IntervalWindow T).lower = ⊥ := rfl

/-- Upper endpoint of `IntervalWindow.full`. -/
@[simp, grind =] theorem full_upper : (full : IntervalWindow T).upper = ⊤ := rfl

/-- Every instant `t : T` belongs to the closed interval of `IntervalWindow.full`. -/
theorem mem_Icc_full (t : T) : t ∈ Set.Icc (full : IntervalWindow T).lower full.upper :=
  ⟨bot_le, le_top⟩

end BoundedPreorder

section LocallyFinite

variable {T : Type*} [Preorder T] [LocallyFiniteOrder T]

/-- Finite closed interval `Finset.Icc I.lower I.upper` associated to `I : IntervalWindow T`. -/
def toFinset (I : IntervalWindow T) : Finset T := Finset.Icc I.lower I.upper

/-- Definitional formula for `IntervalWindow.toFinset`. -/
lemma toFinset_def (I : IntervalWindow T) : I.toFinset = Finset.Icc I.lower I.upper := rfl

/-- Membership in `I.toFinset` holds iff `I.lower ≤ t ∧ t ≤ I.upper`. -/
@[simp, grind =]
theorem mem_toFinset {I : IntervalWindow T} {t : T} :
    t ∈ I.toFinset ↔ I.lower ≤ t ∧ t ≤ I.upper := Finset.mem_Icc

/-- The lower endpoint `I.lower` belongs to `I.toFinset`. -/
theorem mem_toFinset_lower (I : IntervalWindow T) : I.lower ∈ I.toFinset :=
  mem_toFinset.2 ⟨le_rfl, I.lower_le_upper⟩

/-- The upper endpoint `I.upper` belongs to `I.toFinset`. -/
theorem mem_toFinset_upper (I : IntervalWindow T) : I.upper ∈ I.toFinset :=
  mem_toFinset.2 ⟨I.lower_le_upper, le_rfl⟩

/-- The finite support `I.toFinset` of any `IntervalWindow T` is nonempty. -/
theorem toFinset_nonempty (I : IntervalWindow T) : I.toFinset.Nonempty :=
  ⟨I.lower, I.mem_toFinset_lower⟩

end LocallyFinite

end IntervalWindow

end IntervalWindows

section SyntaxAndSemantics

/-- Inductive syntax of bounded-horizon Signal Temporal Logic formulas over atomic propositions `P`
and preordered time domain `T`. -/
inductive STLFormula (P T : Type*) [Preorder T] : Type _ where
  /-- Atomic proposition `p : P`. -/
  | atom (p : P) : STLFormula P T
  /-- Boolean negation `¬ φ`. -/
  | neg (φ : STLFormula P T) : STLFormula P T
  /-- Boolean conjunction `φ ∧ ψ`. -/
  | conj (φ ψ : STLFormula P T) : STLFormula P T
  /-- Boolean disjunction `φ ∨ ψ`. -/
  | disj (φ ψ : STLFormula P T) : STLFormula P T
  /-- Windowed eventuality `◇_I φ` over `[I.lower, I.upper]`. -/
  | eventually (I : IntervalWindow T) (φ : STLFormula P T) : STLFormula P T
  /-- Windowed universality `□_I φ` over `[I.lower, I.upper]`. -/
  | always (I : IntervalWindow T) (φ : STLFormula P T) : STLFormula P T
  /-- Causal prefix universality `□_{≤} φ` over `{k | k ≤ t}`. -/
  | alwaysBefore (φ : STLFormula P T) : STLFormula P T
  /-- Future suffix universality `□_{≥} φ` over `{k | t ≤ k}`. -/
  | alwaysAfter (φ : STLFormula P T) : STLFormula P T
  /-- Causal prefix eventuality `◇_{≤} φ` over `{k | k ≤ t}`. -/
  | eventuallyBefore (φ : STLFormula P T) : STLFormula P T
  /-- Future suffix eventuality `◇_{≥} φ` over `{k | t ≤ k}`. -/
  | eventuallyAfter (φ : STLFormula P T) : STLFormula P T

namespace STLFormula

section PreorderSyntax

variable {P Q S T : Type*} [Preorder T]

/-- Material implication `φ → ψ := (¬ φ) ∨ ψ`. -/
def imp (φ ψ : STLFormula P T) : STLFormula P T := disj (neg φ) ψ

/-- Definitional formula for `STLFormula.imp`. -/
lemma imp_def (φ ψ : STLFormula P T) : φ.imp ψ = disj (neg φ) ψ := rfl

/-- Logical bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : STLFormula P T) : STLFormula P T := conj (imp φ ψ) (imp ψ φ)

/-- Definitional formula for `STLFormula.iff`. -/
lemma iff_def (φ ψ : STLFormula P T) : φ.iff ψ = conj (imp φ ψ) (imp ψ φ) := rfl

/-- Exclusive disjunction `φ ⊕ ψ := (φ ∧ ¬ ψ) ∨ ((¬ φ) ∧ ψ)`. -/
def xor (φ ψ : STLFormula P T) : STLFormula P T := disj (conj φ (neg ψ)) (conj (neg φ) ψ)

/-- Definitional formula for `STLFormula.xor`. -/
lemma xor_def (φ ψ : STLFormula P T) : φ.xor ψ = disj (conj φ (neg ψ)) (conj (neg φ) ψ) := rfl

/-- Windowed until `φ U_I ψ := ◇_I (ψ ∧ □_{≤} φ)`. -/
def «until» (I : IntervalWindow T) (φ ψ : STLFormula P T) : STLFormula P T :=
  eventually I (conj ψ (alwaysBefore φ))

/-- Definitional formula for `STLFormula.until`. -/
lemma until_def (I : IntervalWindow T) (φ ψ : STLFormula P T) :
    «until» I φ ψ = eventually I (conj ψ (alwaysBefore φ)) := rfl

/-- Full-horizon until `φ U ψ := φ U_{[⊥, ⊤]} ψ` over a bounded preorder `T`. -/
def untilFull [OrderBot T] [OrderTop T] (φ ψ : STLFormula P T) : STLFormula P T :=
  «until» IntervalWindow.full φ ψ

/-- Definitional formula for `STLFormula.untilFull`. -/
lemma untilFull_def [OrderBot T] [OrderTop T] (φ ψ : STLFormula P T) :
    untilFull φ ψ = «until» IntervalWindow.full φ ψ := rfl

/-- Syntactic positivity predicate holding iff no `neg` constructor occurs in the formula. -/
def IsPositive : STLFormula P T → Prop
  | atom _ => True
  | neg _ => False
  | conj φ ψ => φ.IsPositive ∧ ψ.IsPositive
  | disj φ ψ => φ.IsPositive ∧ ψ.IsPositive
  | eventually _ φ => φ.IsPositive
  | always _ φ => φ.IsPositive
  | alwaysBefore φ => φ.IsPositive
  | alwaysAfter φ => φ.IsPositive
  | eventuallyBefore φ => φ.IsPositive
  | eventuallyAfter φ => φ.IsPositive

/-- Structural match expansion of `STLFormula.IsPositive`. -/
lemma isPositive_def (φ : STLFormula P T) :
    φ.IsPositive = match φ with
      | atom _ => True | neg _ => False
      | conj ψ χ => ψ.IsPositive ∧ χ.IsPositive | disj ψ χ => ψ.IsPositive ∧ χ.IsPositive
      | eventually _ ψ => ψ.IsPositive | always _ ψ => ψ.IsPositive
      | alwaysBefore ψ => ψ.IsPositive | alwaysAfter ψ => ψ.IsPositive
      | eventuallyBefore ψ => ψ.IsPositive | eventuallyAfter ψ => ψ.IsPositive := by
  cases φ <;> rfl

@[simp] theorem isPositive_atom (p : P) : (atom p : STLFormula P T).IsPositive := trivial

@[simp] theorem isPositive_neg (φ : STLFormula P T) : ¬ φ.neg.IsPositive := id

@[simp, grind =] theorem isPositive_conj {φ ψ : STLFormula P T} :
    (φ.conj ψ).IsPositive ↔ φ.IsPositive ∧ ψ.IsPositive := Iff.rfl

@[simp, grind =] theorem isPositive_disj {φ ψ : STLFormula P T} :
    (φ.disj ψ).IsPositive ↔ φ.IsPositive ∧ ψ.IsPositive := Iff.rfl

@[simp, grind =] theorem isPositive_eventually {I : IntervalWindow T} {φ : STLFormula P T} :
    (eventually I φ).IsPositive ↔ φ.IsPositive := Iff.rfl

@[simp, grind =] theorem isPositive_always {I : IntervalWindow T} {φ : STLFormula P T} :
    (always I φ).IsPositive ↔ φ.IsPositive := Iff.rfl

@[simp, grind =] theorem isPositive_alwaysBefore {φ : STLFormula P T} :
    φ.alwaysBefore.IsPositive ↔ φ.IsPositive := Iff.rfl

@[simp, grind =] theorem isPositive_alwaysAfter {φ : STLFormula P T} :
    φ.alwaysAfter.IsPositive ↔ φ.IsPositive := Iff.rfl

@[simp, grind =] theorem isPositive_eventuallyBefore {φ : STLFormula P T} :
    φ.eventuallyBefore.IsPositive ↔ φ.IsPositive := Iff.rfl

@[simp, grind =] theorem isPositive_eventuallyAfter {φ : STLFormula P T} :
    φ.eventuallyAfter.IsPositive ↔ φ.IsPositive := Iff.rfl

/-- Material implication is never syntactically positive. -/
@[simp] theorem isPositive_imp (φ ψ : STLFormula P T) : ¬ (φ.imp ψ).IsPositive := fun h ↦ h.1

/-- Logical bi-implication is never syntactically positive. -/
@[simp] theorem isPositive_iff (φ ψ : STLFormula P T) : ¬ (φ.iff ψ).IsPositive := fun h ↦ h.1.1

/-- Exclusive disjunction is never syntactically positive. -/
@[simp] theorem isPositive_xor (φ ψ : STLFormula P T) : ¬ (φ.xor ψ).IsPositive := by simp [xor_def]

/-- Windowed until is positive iff both operand formulas are positive. -/
@[simp, grind =] theorem isPositive_until {I : IntervalWindow T} {φ ψ : STLFormula P T} :
    («until» I φ ψ).IsPositive ↔ ψ.IsPositive ∧ φ.IsPositive := Iff.rfl

/-- Full-horizon until is positive iff both operand formulas are positive. -/
@[simp, grind =] theorem isPositive_untilFull [OrderBot T] [OrderTop T] {φ ψ : STLFormula P T} :
    (untilFull φ ψ).IsPositive ↔ ψ.IsPositive ∧ φ.IsPositive := Iff.rfl

/-- Syntactic operator depth of a `STLFormula`. -/
def depth : STLFormula P T → ℕ
  | atom _ => 0
  | neg φ => φ.depth + 1
  | conj φ ψ => max φ.depth ψ.depth + 1
  | disj φ ψ => max φ.depth ψ.depth + 1
  | eventually _ φ => φ.depth + 1
  | always _ φ => φ.depth + 1
  | alwaysBefore φ => φ.depth + 1
  | alwaysAfter φ => φ.depth + 1
  | eventuallyBefore φ => φ.depth + 1
  | eventuallyAfter φ => φ.depth + 1

/-- Structural match expansion of `STLFormula.depth`. -/
lemma depth_def (φ : STLFormula P T) :
    φ.depth = match φ with
      | atom _ => 0 | neg ψ => ψ.depth + 1
      | conj ψ χ => max ψ.depth χ.depth + 1 | disj ψ χ => max ψ.depth χ.depth + 1
      | eventually _ ψ => ψ.depth + 1 | always _ ψ => ψ.depth + 1
      | alwaysBefore ψ => ψ.depth + 1 | alwaysAfter ψ => ψ.depth + 1
      | eventuallyBefore ψ => ψ.depth + 1 | eventuallyAfter ψ => ψ.depth + 1 := by
  cases φ <;> rfl

@[simp, grind =] theorem depth_atom (p : P) : (atom p : STLFormula P T).depth = 0 := rfl

@[simp, grind =] theorem depth_neg (φ : STLFormula P T) : φ.neg.depth = φ.depth + 1 := rfl

@[simp, grind =] theorem depth_conj (φ ψ : STLFormula P T) :
    (φ.conj ψ).depth = max φ.depth ψ.depth + 1 := rfl

@[simp, grind =] theorem depth_disj (φ ψ : STLFormula P T) :
    (φ.disj ψ).depth = max φ.depth ψ.depth + 1 := rfl

@[simp, grind =] theorem depth_eventually (I : IntervalWindow T) (φ : STLFormula P T) :
    (eventually I φ).depth = φ.depth + 1 := rfl

@[simp, grind =] theorem depth_always (I : IntervalWindow T) (φ : STLFormula P T) :
    (always I φ).depth = φ.depth + 1 := rfl

@[simp, grind =] theorem depth_alwaysBefore (φ : STLFormula P T) :
    φ.alwaysBefore.depth = φ.depth + 1 := rfl

@[simp, grind =] theorem depth_alwaysAfter (φ : STLFormula P T) :
    φ.alwaysAfter.depth = φ.depth + 1 := rfl

@[simp, grind =] theorem depth_eventuallyBefore (φ : STLFormula P T) :
    φ.eventuallyBefore.depth = φ.depth + 1 := rfl

@[simp, grind =] theorem depth_eventuallyAfter (φ : STLFormula P T) :
    φ.eventuallyAfter.depth = φ.depth + 1 := rfl

/-- Covariant renaming of atomic propositions in an `STLFormula` along `f : P → Q`. -/
def mapAtom (f : P → Q) : STLFormula P T → STLFormula Q T
  | atom p => atom (f p)
  | neg φ => neg (mapAtom f φ)
  | conj φ ψ => conj (mapAtom f φ) (mapAtom f ψ)
  | disj φ ψ => disj (mapAtom f φ) (mapAtom f ψ)
  | eventually I φ => eventually I (mapAtom f φ)
  | always I φ => always I (mapAtom f φ)
  | alwaysBefore φ => alwaysBefore (mapAtom f φ)
  | alwaysAfter φ => alwaysAfter (mapAtom f φ)
  | eventuallyBefore φ => eventuallyBefore (mapAtom f φ)
  | eventuallyAfter φ => eventuallyAfter (mapAtom f φ)

/-- Structural match expansion of `STLFormula.mapAtom`. -/
lemma mapAtom_def (f : P → Q) (φ : STLFormula P T) :
    φ.mapAtom f = match φ with
      | atom p => atom (f p) | neg ψ => neg (ψ.mapAtom f)
      | conj ψ χ => conj (ψ.mapAtom f) (χ.mapAtom f)
      | disj ψ χ => disj (ψ.mapAtom f) (χ.mapAtom f)
      | eventually I ψ => eventually I (ψ.mapAtom f)
      | always I ψ => always I (ψ.mapAtom f)
      | alwaysBefore ψ => alwaysBefore (ψ.mapAtom f)
      | alwaysAfter ψ => alwaysAfter (ψ.mapAtom f)
      | eventuallyBefore ψ => eventuallyBefore (ψ.mapAtom f)
      | eventuallyAfter ψ => eventuallyAfter (ψ.mapAtom f) := by
  cases φ <;> rfl

@[simp, grind =] theorem mapAtom_atom (f : P → Q) (p : P) :
    (atom p : STLFormula P T).mapAtom f = atom (f p) := rfl

@[simp, grind =] theorem mapAtom_neg (f : P → Q) (φ : STLFormula P T) :
    φ.neg.mapAtom f = (φ.mapAtom f).neg := rfl

@[simp, grind =] theorem mapAtom_conj (f : P → Q) (φ ψ : STLFormula P T) :
    (φ.conj ψ).mapAtom f = (φ.mapAtom f).conj (ψ.mapAtom f) := rfl

@[simp, grind =] theorem mapAtom_disj (f : P → Q) (φ ψ : STLFormula P T) :
    (φ.disj ψ).mapAtom f = (φ.mapAtom f).disj (ψ.mapAtom f) := rfl

@[simp, grind =] theorem mapAtom_eventually (f : P → Q) (I : IntervalWindow T)
    (φ : STLFormula P T) : (eventually I φ).mapAtom f = eventually I (φ.mapAtom f) := rfl

@[simp, grind =] theorem mapAtom_always (f : P → Q) (I : IntervalWindow T) (φ : STLFormula P T) :
    (always I φ).mapAtom f = always I (φ.mapAtom f) := rfl

@[simp, grind =] theorem mapAtom_alwaysBefore (f : P → Q) (φ : STLFormula P T) :
    φ.alwaysBefore.mapAtom f = (φ.mapAtom f).alwaysBefore := rfl

@[simp, grind =] theorem mapAtom_alwaysAfter (f : P → Q) (φ : STLFormula P T) :
    φ.alwaysAfter.mapAtom f = (φ.mapAtom f).alwaysAfter := rfl

@[simp, grind =] theorem mapAtom_eventuallyBefore (f : P → Q) (φ : STLFormula P T) :
    φ.eventuallyBefore.mapAtom f = (φ.mapAtom f).eventuallyBefore := rfl

@[simp, grind =] theorem mapAtom_eventuallyAfter (f : P → Q) (φ : STLFormula P T) :
    φ.eventuallyAfter.mapAtom f = (φ.mapAtom f).eventuallyAfter := rfl

@[simp, grind =] theorem mapAtom_imp (f : P → Q) (φ ψ : STLFormula P T) :
    (φ.imp ψ).mapAtom f = (φ.mapAtom f).imp (ψ.mapAtom f) := rfl

@[simp, grind =] theorem mapAtom_iff (f : P → Q) (φ ψ : STLFormula P T) :
    (φ.iff ψ).mapAtom f = (φ.mapAtom f).iff (ψ.mapAtom f) := rfl

@[simp, grind =] theorem mapAtom_xor (f : P → Q) (φ ψ : STLFormula P T) :
    (φ.xor ψ).mapAtom f = (φ.mapAtom f).xor (ψ.mapAtom f) := rfl

@[simp, grind =] theorem mapAtom_until (f : P → Q) (I : IntervalWindow T) (φ ψ : STLFormula P T) :
    («until» I φ ψ).mapAtom f = «until» I (φ.mapAtom f) (ψ.mapAtom f) := rfl

@[simp, grind =] theorem mapAtom_untilFull [OrderBot T] [OrderTop T] (f : P → Q)
    (φ ψ : STLFormula P T) :
    (untilFull φ ψ).mapAtom f = untilFull (φ.mapAtom f) (ψ.mapAtom f) := rfl

/-- Atomic renaming along `id` acts as the identity on formulas. -/
@[simp, grind =]
theorem mapAtom_id (φ : STLFormula P T) : φ.mapAtom id = φ := by
  induction φ <;> simp [*]

/-- Functorial composition law `(φ.mapAtom f).mapAtom g = φ.mapAtom (g ∘ f)`. -/
@[simp, grind =]
theorem mapAtom_mapAtom (f : P → Q) (g : Q → S) (φ : STLFormula P T) :
    (φ.mapAtom f).mapAtom g = φ.mapAtom (g ∘ f) := by
  induction φ <;> simp [*]

/-- Atomic renaming preserves syntactic operator depth. -/
@[simp, grind =]
theorem depth_mapAtom (f : P → Q) (φ : STLFormula P T) : (φ.mapAtom f).depth = φ.depth := by
  induction φ <;> simp [*]

/-- Atomic renaming preserves and reflects syntactic positivity. -/
@[simp, grind =]
theorem isPositive_mapAtom {f : P → Q} {φ : STLFormula P T} :
    (φ.mapAtom f).IsPositive ↔ φ.IsPositive := by
  induction φ <;> simp [*]

end PreorderSyntax

section BooleanSemantics

variable {P Q T : Type*} [Preorder T]

/-- Tarskian Boolean trace satisfaction `(V, t) ⊨ φ` of `φ : STLFormula P T` at instant `t : T`
under Boolean trace valuation `V : P → T → Prop`. -/
def SatisfiesBool (V : P → T → Prop) : STLFormula P T → T → Prop
  | atom p, t => V p t
  | neg φ, t => ¬ SatisfiesBool V φ t
  | conj φ ψ, t => SatisfiesBool V φ t ∧ SatisfiesBool V ψ t
  | disj φ ψ, t => SatisfiesBool V φ t ∨ SatisfiesBool V ψ t
  | eventually I φ, _ => ∃ k ∈ Set.Icc I.lower I.upper, SatisfiesBool V φ k
  | always I φ, _ => ∀ k ∈ Set.Icc I.lower I.upper, SatisfiesBool V φ k
  | alwaysBefore φ, t => ∀ k ≤ t, SatisfiesBool V φ k
  | alwaysAfter φ, t => ∀ k, t ≤ k → SatisfiesBool V φ k
  | eventuallyBefore φ, t => ∃ k ≤ t, SatisfiesBool V φ k
  | eventuallyAfter φ, t => ∃ k, t ≤ k ∧ SatisfiesBool V φ k

/-- Structural match expansion of `STLFormula.SatisfiesBool`. -/
lemma satisfiesBool_def (V : P → T → Prop) (φ : STLFormula P T) (t : T) :
    φ.SatisfiesBool V t = match φ with
      | atom p => V p t | neg ψ => ¬ ψ.SatisfiesBool V t
      | conj ψ χ => ψ.SatisfiesBool V t ∧ χ.SatisfiesBool V t
      | disj ψ χ => ψ.SatisfiesBool V t ∨ χ.SatisfiesBool V t
      | eventually I ψ => ∃ k ∈ Set.Icc I.lower I.upper, ψ.SatisfiesBool V k
      | always I ψ => ∀ k ∈ Set.Icc I.lower I.upper, ψ.SatisfiesBool V k
      | alwaysBefore ψ => ∀ k ≤ t, ψ.SatisfiesBool V k
      | alwaysAfter ψ => ∀ k, t ≤ k → ψ.SatisfiesBool V k
      | eventuallyBefore ψ => ∃ k ≤ t, ψ.SatisfiesBool V k
      | eventuallyAfter ψ => ∃ k, t ≤ k ∧ ψ.SatisfiesBool V k := by
  cases φ <;> rfl

@[simp, grind =] theorem satisfiesBool_atom {V : P → T → Prop} {p : P} {t : T} :
    (atom p : STLFormula P T).SatisfiesBool V t ↔ V p t := Iff.rfl

@[simp, grind =] theorem satisfiesBool_neg {V : P → T → Prop} {φ : STLFormula P T} {t : T} :
    φ.neg.SatisfiesBool V t ↔ ¬ φ.SatisfiesBool V t := Iff.rfl

@[simp, grind =] theorem satisfiesBool_conj {V : P → T → Prop} {φ ψ : STLFormula P T} {t : T} :
    (φ.conj ψ).SatisfiesBool V t ↔ φ.SatisfiesBool V t ∧ ψ.SatisfiesBool V t := Iff.rfl

@[simp, grind =] theorem satisfiesBool_disj {V : P → T → Prop} {φ ψ : STLFormula P T} {t : T} :
    (φ.disj ψ).SatisfiesBool V t ↔ φ.SatisfiesBool V t ∨ ψ.SatisfiesBool V t := Iff.rfl

@[simp, grind =] theorem satisfiesBool_eventually {V : P → T → Prop} {I : IntervalWindow T}
    {φ : STLFormula P T} {t : T} :
    (eventually I φ).SatisfiesBool V t ↔
      ∃ k ∈ Set.Icc I.lower I.upper, φ.SatisfiesBool V k := Iff.rfl

@[simp, grind =] theorem satisfiesBool_always {V : P → T → Prop} {I : IntervalWindow T}
    {φ : STLFormula P T} {t : T} :
    (always I φ).SatisfiesBool V t ↔
      ∀ k ∈ Set.Icc I.lower I.upper, φ.SatisfiesBool V k := Iff.rfl

@[simp, grind =] theorem satisfiesBool_alwaysBefore {V : P → T → Prop} {φ : STLFormula P T}
    {t : T} : φ.alwaysBefore.SatisfiesBool V t ↔ ∀ k ≤ t, φ.SatisfiesBool V k := Iff.rfl

@[simp, grind =] theorem satisfiesBool_alwaysAfter {V : P → T → Prop} {φ : STLFormula P T}
    {t : T} : φ.alwaysAfter.SatisfiesBool V t ↔ ∀ k, t ≤ k → φ.SatisfiesBool V k := Iff.rfl

@[simp, grind =] theorem satisfiesBool_eventuallyBefore {V : P → T → Prop} {φ : STLFormula P T}
    {t : T} : φ.eventuallyBefore.SatisfiesBool V t ↔ ∃ k ≤ t, φ.SatisfiesBool V k := Iff.rfl

@[simp, grind =] theorem satisfiesBool_eventuallyAfter {V : P → T → Prop} {φ : STLFormula P T}
    {t : T} : φ.eventuallyAfter.SatisfiesBool V t ↔ ∃ k, t ≤ k ∧ φ.SatisfiesBool V k := Iff.rfl

/-- Boolean trace satisfaction clause for material implication `φ.imp ψ`. -/
@[simp, grind =] theorem satisfiesBool_imp {V : P → T → Prop} {φ ψ : STLFormula P T} {t : T} :
    (φ.imp ψ).SatisfiesBool V t ↔ (φ.SatisfiesBool V t → ψ.SatisfiesBool V t) := by
  classical simp [imp_def, imp_iff_not_or]

/-- Boolean trace satisfaction clause for bi-implication `φ.iff ψ`. -/
@[simp, grind =] theorem satisfiesBool_iff {V : P → T → Prop} {φ ψ : STLFormula P T} {t : T} :
    (φ.iff ψ).SatisfiesBool V t ↔ (φ.SatisfiesBool V t ↔ ψ.SatisfiesBool V t) := by
  simp [iff_def, iff_iff_implies_and_implies]

/-- Boolean trace satisfaction clause for exclusive disjunction `φ.xor ψ`. -/
@[simp, grind =] theorem satisfiesBool_xor {V : P → T → Prop} {φ ψ : STLFormula P T} {t : T} :
    (φ.xor ψ).SatisfiesBool V t ↔ ¬ (φ.SatisfiesBool V t ↔ ψ.SatisfiesBool V t) := by
  classical simp only [xor_def, satisfiesBool_disj, satisfiesBool_conj, satisfiesBool_neg]; tauto

/-- Boolean trace satisfaction clause for windowed until `STLFormula.«until» I φ ψ`. -/
@[simp, grind =] theorem satisfiesBool_until {V : P → T → Prop} {I : IntervalWindow T}
    {φ ψ : STLFormula P T} {t : T} :
    («until» I φ ψ).SatisfiesBool V t ↔
      ∃ k ∈ Set.Icc I.lower I.upper, ψ.SatisfiesBool V k ∧ ∀ s ≤ k, φ.SatisfiesBool V s :=
  Iff.rfl

/-- Boolean trace satisfaction clause for full-horizon until `STLFormula.untilFull φ ψ`. -/
@[simp, grind =] theorem satisfiesBool_untilFull [OrderBot T] [OrderTop T] {V : P → T → Prop}
    {φ ψ : STLFormula P T} {t : T} :
    (untilFull φ ψ).SatisfiesBool V t ↔
      ∃ k : T, ψ.SatisfiesBool V k ∧ ∀ s ≤ k, φ.SatisfiesBool V s := by
  simp [untilFull_def]

/-- Pullback law for Boolean trace satisfaction under `STLFormula.mapAtom`. -/
@[simp, grind =]
theorem satisfiesBool_mapAtom {W : Q → T → Prop} {f : P → Q} {φ : STLFormula P T} {t : T} :
    (φ.mapAtom f).SatisfiesBool W t ↔ φ.SatisfiesBool (fun p s ↦ W (f p) s) t := by
  induction φ generalizing t <;> simp [*]

end BooleanSemantics

section SignalSemantics

variable {P Q T : Type*} [Preorder T]

/-- Strict-positivity signal satisfaction `(μ, t) ⊨_{>0} φ`, specializing `SatisfiesBool` to the
threshold valuation `0 < μ p s`. -/
def Satisfies {R : Type*} [Zero R] [LT R] (μ : P → T → R) (φ : STLFormula P T) (t : T) : Prop :=
  φ.SatisfiesBool (fun p s ↦ 0 < μ p s) t

/-- Definitional expansion of `STLFormula.Satisfies`. -/
lemma satisfies_def {R : Type*} [Zero R] [LT R] (μ : P → T → R) (φ : STLFormula P T) (t : T) :
    φ.Satisfies μ t = φ.SatisfiesBool (fun p s ↦ 0 < μ p s) t := rfl

/-- Equivalence form of `STLFormula.satisfies_def`. -/
lemma satisfies_iff_satisfiesBool {R : Type*} [Zero R] [LT R] {μ : P → T → R}
    {φ : STLFormula P T} {t : T} :
    φ.Satisfies μ t ↔ φ.SatisfiesBool (fun p s ↦ 0 < μ p s) t := Iff.rfl

@[simp, grind =] theorem satisfies_atom {R : Type*} [Zero R] [LT R] {μ : P → T → R} {p : P}
    {t : T} : (atom p : STLFormula P T).Satisfies μ t ↔ 0 < μ p t := Iff.rfl

@[simp, grind =] theorem satisfies_neg {R : Type*} [Zero R] [LT R] {μ : P → T → R}
    {φ : STLFormula P T} {t : T} : φ.neg.Satisfies μ t ↔ ¬ φ.Satisfies μ t := Iff.rfl

@[simp, grind =] theorem satisfies_conj {R : Type*} [Zero R] [LT R] {μ : P → T → R}
    {φ ψ : STLFormula P T} {t : T} :
    (φ.conj ψ).Satisfies μ t ↔ φ.Satisfies μ t ∧ ψ.Satisfies μ t := Iff.rfl

@[simp, grind =] theorem satisfies_disj {R : Type*} [Zero R] [LT R] {μ : P → T → R}
    {φ ψ : STLFormula P T} {t : T} :
    (φ.disj ψ).Satisfies μ t ↔ φ.Satisfies μ t ∨ ψ.Satisfies μ t := Iff.rfl

@[simp, grind =] theorem satisfies_eventually {R : Type*} [Zero R] [LT R] {μ : P → T → R}
    {I : IntervalWindow T} {φ : STLFormula P T} {t : T} :
    (eventually I φ).Satisfies μ t ↔
      ∃ k ∈ Set.Icc I.lower I.upper, φ.Satisfies μ k := Iff.rfl

@[simp, grind =] theorem satisfies_always {R : Type*} [Zero R] [LT R] {μ : P → T → R}
    {I : IntervalWindow T} {φ : STLFormula P T} {t : T} :
    (always I φ).Satisfies μ t ↔
      ∀ k ∈ Set.Icc I.lower I.upper, φ.Satisfies μ k := Iff.rfl

@[simp, grind =] theorem satisfies_alwaysBefore {R : Type*} [Zero R] [LT R] {μ : P → T → R}
    {φ : STLFormula P T} {t : T} :
    φ.alwaysBefore.Satisfies μ t ↔ ∀ k ≤ t, φ.Satisfies μ k := Iff.rfl

@[simp, grind =] theorem satisfies_alwaysAfter {R : Type*} [Zero R] [LT R] {μ : P → T → R}
    {φ : STLFormula P T} {t : T} :
    φ.alwaysAfter.Satisfies μ t ↔ ∀ k, t ≤ k → φ.Satisfies μ k := Iff.rfl

@[simp, grind =] theorem satisfies_eventuallyBefore {R : Type*} [Zero R] [LT R] {μ : P → T → R}
    {φ : STLFormula P T} {t : T} :
    φ.eventuallyBefore.Satisfies μ t ↔ ∃ k ≤ t, φ.Satisfies μ k := Iff.rfl

@[simp, grind =] theorem satisfies_eventuallyAfter {R : Type*} [Zero R] [LT R] {μ : P → T → R}
    {φ : STLFormula P T} {t : T} :
    φ.eventuallyAfter.Satisfies μ t ↔ ∃ k, t ≤ k ∧ φ.Satisfies μ k := Iff.rfl

@[simp, grind =] theorem satisfies_imp {R : Type*} [Zero R] [LT R] {μ : P → T → R}
    {φ ψ : STLFormula P T} {t : T} :
    (φ.imp ψ).Satisfies μ t ↔ (φ.Satisfies μ t → ψ.Satisfies μ t) := satisfiesBool_imp

@[simp, grind =] theorem satisfies_iff {R : Type*} [Zero R] [LT R] {μ : P → T → R}
    {φ ψ : STLFormula P T} {t : T} :
    (φ.iff ψ).Satisfies μ t ↔ (φ.Satisfies μ t ↔ ψ.Satisfies μ t) := satisfiesBool_iff

@[simp, grind =] theorem satisfies_xor {R : Type*} [Zero R] [LT R] {μ : P → T → R}
    {φ ψ : STLFormula P T} {t : T} :
    (φ.xor ψ).Satisfies μ t ↔ ¬ (φ.Satisfies μ t ↔ ψ.Satisfies μ t) := satisfiesBool_xor

@[simp, grind =] theorem satisfies_until {R : Type*} [Zero R] [LT R] {μ : P → T → R}
    {I : IntervalWindow T} {φ ψ : STLFormula P T} {t : T} :
    («until» I φ ψ).Satisfies μ t ↔
      ∃ k ∈ Set.Icc I.lower I.upper, ψ.Satisfies μ k ∧ ∀ s ≤ k, φ.Satisfies μ s := Iff.rfl

@[simp, grind =] theorem satisfies_untilFull [OrderBot T] [OrderTop T] {R : Type*} [Zero R]
    [LT R] {μ : P → T → R} {φ ψ : STLFormula P T} {t : T} :
    (untilFull φ ψ).Satisfies μ t ↔
      ∃ k : T, ψ.Satisfies μ k ∧ ∀ s ≤ k, φ.Satisfies μ s := satisfiesBool_untilFull

@[simp, grind =] theorem satisfies_mapAtom {R : Type*} [Zero R] [LT R] {ν : Q → T → R}
    {f : P → Q} {φ : STLFormula P T} {t : T} :
    (φ.mapAtom f).Satisfies ν t ↔ φ.Satisfies (fun p s ↦ ν (f p) s) t := satisfiesBool_mapAtom

/-- Nonnegative signal satisfaction `(μ, t) ⊨_{≥0} φ`, specializing `SatisfiesBool` to the
threshold valuation `0 ≤ μ p s`. -/
def SatisfiesNonneg {R : Type*} [Zero R] [LE R] (μ : P → T → R) (φ : STLFormula P T)
    (t : T) : Prop :=
  φ.SatisfiesBool (fun p s ↦ 0 ≤ μ p s) t

/-- Definitional expansion of `STLFormula.SatisfiesNonneg`. -/
lemma satisfiesNonneg_def {R : Type*} [Zero R] [LE R] (μ : P → T → R) (φ : STLFormula P T)
    (t : T) :
    φ.SatisfiesNonneg μ t = φ.SatisfiesBool (fun p s ↦ 0 ≤ μ p s) t := rfl

/-- Equivalence form of `STLFormula.satisfiesNonneg_def`. -/
lemma satisfiesNonneg_iff_satisfiesBool {R : Type*} [Zero R] [LE R] {μ : P → T → R}
    {φ : STLFormula P T} {t : T} :
    φ.SatisfiesNonneg μ t ↔ φ.SatisfiesBool (fun p s ↦ 0 ≤ μ p s) t := Iff.rfl

@[simp, grind =] theorem satisfiesNonneg_atom {R : Type*} [Zero R] [LE R] {μ : P → T → R} {p : P}
    {t : T} : (atom p : STLFormula P T).SatisfiesNonneg μ t ↔ 0 ≤ μ p t := Iff.rfl

@[simp, grind =] theorem satisfiesNonneg_neg {R : Type*} [Zero R] [LE R] {μ : P → T → R}
    {φ : STLFormula P T} {t : T} :
    φ.neg.SatisfiesNonneg μ t ↔ ¬ φ.SatisfiesNonneg μ t := Iff.rfl

@[simp, grind =] theorem satisfiesNonneg_conj {R : Type*} [Zero R] [LE R] {μ : P → T → R}
    {φ ψ : STLFormula P T} {t : T} :
    (φ.conj ψ).SatisfiesNonneg μ t ↔ φ.SatisfiesNonneg μ t ∧ ψ.SatisfiesNonneg μ t := Iff.rfl

@[simp, grind =] theorem satisfiesNonneg_disj {R : Type*} [Zero R] [LE R] {μ : P → T → R}
    {φ ψ : STLFormula P T} {t : T} :
    (φ.disj ψ).SatisfiesNonneg μ t ↔ φ.SatisfiesNonneg μ t ∨ ψ.SatisfiesNonneg μ t := Iff.rfl

@[simp, grind =] theorem satisfiesNonneg_eventually {R : Type*} [Zero R] [LE R] {μ : P → T → R}
    {I : IntervalWindow T} {φ : STLFormula P T} {t : T} :
    (eventually I φ).SatisfiesNonneg μ t ↔
      ∃ k ∈ Set.Icc I.lower I.upper, φ.SatisfiesNonneg μ k := Iff.rfl

@[simp, grind =] theorem satisfiesNonneg_always {R : Type*} [Zero R] [LE R] {μ : P → T → R}
    {I : IntervalWindow T} {φ : STLFormula P T} {t : T} :
    (always I φ).SatisfiesNonneg μ t ↔
      ∀ k ∈ Set.Icc I.lower I.upper, φ.SatisfiesNonneg μ k := Iff.rfl

@[simp, grind =] theorem satisfiesNonneg_alwaysBefore {R : Type*} [Zero R] [LE R]
    {μ : P → T → R} {φ : STLFormula P T} {t : T} :
    φ.alwaysBefore.SatisfiesNonneg μ t ↔ ∀ k ≤ t, φ.SatisfiesNonneg μ k := Iff.rfl

@[simp, grind =] theorem satisfiesNonneg_alwaysAfter {R : Type*} [Zero R] [LE R] {μ : P → T → R}
    {φ : STLFormula P T} {t : T} :
    φ.alwaysAfter.SatisfiesNonneg μ t ↔ ∀ k, t ≤ k → φ.SatisfiesNonneg μ k := Iff.rfl

@[simp, grind =] theorem satisfiesNonneg_eventuallyBefore {R : Type*} [Zero R] [LE R]
    {μ : P → T → R} {φ : STLFormula P T} {t : T} :
    φ.eventuallyBefore.SatisfiesNonneg μ t ↔ ∃ k ≤ t, φ.SatisfiesNonneg μ k := Iff.rfl

@[simp, grind =] theorem satisfiesNonneg_eventuallyAfter {R : Type*} [Zero R] [LE R]
    {μ : P → T → R} {φ : STLFormula P T} {t : T} :
    φ.eventuallyAfter.SatisfiesNonneg μ t ↔ ∃ k, t ≤ k ∧ φ.SatisfiesNonneg μ k := Iff.rfl

@[simp, grind =] theorem satisfiesNonneg_imp {R : Type*} [Zero R] [LE R] {μ : P → T → R}
    {φ ψ : STLFormula P T} {t : T} :
    (φ.imp ψ).SatisfiesNonneg μ t ↔ (φ.SatisfiesNonneg μ t → ψ.SatisfiesNonneg μ t) :=
  satisfiesBool_imp

@[simp, grind =] theorem satisfiesNonneg_iff {R : Type*} [Zero R] [LE R] {μ : P → T → R}
    {φ ψ : STLFormula P T} {t : T} :
    (φ.iff ψ).SatisfiesNonneg μ t ↔ (φ.SatisfiesNonneg μ t ↔ ψ.SatisfiesNonneg μ t) :=
  satisfiesBool_iff

@[simp, grind =] theorem satisfiesNonneg_xor {R : Type*} [Zero R] [LE R] {μ : P → T → R}
    {φ ψ : STLFormula P T} {t : T} :
    (φ.xor ψ).SatisfiesNonneg μ t ↔ ¬ (φ.SatisfiesNonneg μ t ↔ ψ.SatisfiesNonneg μ t) :=
  satisfiesBool_xor

@[simp, grind =] theorem satisfiesNonneg_until {R : Type*} [Zero R] [LE R] {μ : P → T → R}
    {I : IntervalWindow T} {φ ψ : STLFormula P T} {t : T} :
    («until» I φ ψ).SatisfiesNonneg μ t ↔
      ∃ k ∈ Set.Icc I.lower I.upper,
        ψ.SatisfiesNonneg μ k ∧ ∀ s ≤ k, φ.SatisfiesNonneg μ s := Iff.rfl

@[simp, grind =] theorem satisfiesNonneg_untilFull [OrderBot T] [OrderTop T] {R : Type*}
    [Zero R] [LE R] {μ : P → T → R} {φ ψ : STLFormula P T} {t : T} :
    (untilFull φ ψ).SatisfiesNonneg μ t ↔
      ∃ k : T, ψ.SatisfiesNonneg μ k ∧ ∀ s ≤ k, φ.SatisfiesNonneg μ s := satisfiesBool_untilFull

@[simp, grind =] theorem satisfiesNonneg_mapAtom {R : Type*} [Zero R] [LE R] {ν : Q → T → R}
    {f : P → Q} {φ : STLFormula P T} {t : T} :
    (φ.mapAtom f).SatisfiesNonneg ν t ↔ φ.SatisfiesNonneg (fun p s ↦ ν (f p) s) t :=
  satisfiesBool_mapAtom

end SignalSemantics

section EquivalencesAndMonotonicity

variable {P T : Type*} [Preorder T]

/-- Semantic equivalence of two `STLFormula`s across all Boolean trace valuations and instants. -/
def SemanticEquiv (φ ψ : STLFormula P T) : Prop :=
  ∀ (V : P → T → Prop) (t : T), φ.SatisfiesBool V t ↔ ψ.SatisfiesBool V t

/-- Definitional expansion of `STLFormula.SemanticEquiv`. -/
lemma semanticEquiv_def (φ ψ : STLFormula P T) :
    φ.SemanticEquiv ψ = ∀ (V : P → T → Prop) (t : T), φ.SatisfiesBool V t ↔ ψ.SatisfiesBool V t :=
  rfl

/-- Unfolding equivalence for `STLFormula.SemanticEquiv`. -/
@[grind =]
theorem semanticEquiv_iff {φ ψ : STLFormula P T} :
    φ.SemanticEquiv ψ ↔ ∀ (V : P → T → Prop) (t : T), φ.SatisfiesBool V t ↔ ψ.SatisfiesBool V t :=
  Iff.rfl

/-- Reflexivity of `STLFormula.SemanticEquiv`. -/
@[refl, simp]
theorem SemanticEquiv.refl (φ : STLFormula P T) : φ.SemanticEquiv φ := fun _ _ ↦ Iff.rfl

/-- Symmetry of `STLFormula.SemanticEquiv`. -/
@[symm]
theorem SemanticEquiv.symm {φ ψ : STLFormula P T} (h : φ.SemanticEquiv ψ) : ψ.SemanticEquiv φ :=
  fun V t ↦ (h V t).symm

/-- Transitivity of `STLFormula.SemanticEquiv`. -/
@[trans]
theorem SemanticEquiv.trans {φ ψ χ : STLFormula P T} (h₁ : φ.SemanticEquiv ψ)
    (h₂ : ψ.SemanticEquiv χ) : φ.SemanticEquiv χ :=
  fun V t ↦ (h₁ V t).trans (h₂ V t)

/-- Semantic equivalence preserves `STLFormula.SatisfiesBool`. -/
theorem SemanticEquiv.satisfiesBool_iff {φ ψ : STLFormula P T} (h : φ.SemanticEquiv ψ)
    (V : P → T → Prop) (t : T) : φ.SatisfiesBool V t ↔ ψ.SatisfiesBool V t := h V t

/-- Semantic equivalence preserves strict-positivity signal satisfaction `STLFormula.Satisfies`. -/
theorem SemanticEquiv.satisfies_iff {R : Type*} [Zero R] [LT R] {φ ψ : STLFormula P T}
    (h : φ.SemanticEquiv ψ) (μ : P → T → R) (t : T) : φ.Satisfies μ t ↔ ψ.Satisfies μ t :=
  h _ t

/-- Semantic equivalence preserves nonnegative signal satisfaction `STLFormula.SatisfiesNonneg`. -/
theorem SemanticEquiv.satisfiesNonneg_iff {R : Type*} [Zero R] [LE R] {φ ψ : STLFormula P T}
    (h : φ.SemanticEquiv ψ) (μ : P → T → R) (t : T) :
    φ.SatisfiesNonneg μ t ↔ ψ.SatisfiesNonneg μ t :=
  h _ t

/-- Double-negation semantic equivalence `¬¬φ ≡ φ`. -/
theorem semanticEquiv_neg_neg (φ : STLFormula P T) : φ.neg.neg.SemanticEquiv φ := by
  intro V t; classical simp

/-- Boolean De Morgan semantic equivalence `¬(φ ∧ ψ) ≡ (¬φ) ∨ (¬ψ)`. -/
theorem semanticEquiv_neg_conj (φ ψ : STLFormula P T) :
    (φ.conj ψ).neg.SemanticEquiv (φ.neg.disj ψ.neg) := by
  intro V t; classical simp only [satisfiesBool_neg, satisfiesBool_conj, satisfiesBool_disj,
    not_and_or]

/-- Boolean De Morgan semantic equivalence `¬(φ ∨ ψ) ≡ (¬φ) ∧ (¬ψ)`. -/
theorem semanticEquiv_neg_disj (φ ψ : STLFormula P T) :
    (φ.disj ψ).neg.SemanticEquiv (φ.neg.conj ψ.neg) := by
  intro V t; simp [not_or]

/-- Windowed temporal De Morgan semantic equivalence `¬(□_I φ) ≡ ◇_I (¬φ)`. -/
theorem semanticEquiv_neg_always (I : IntervalWindow T) (φ : STLFormula P T) :
    (always I φ).neg.SemanticEquiv (eventually I φ.neg) := by
  intro V t; classical simp only [satisfiesBool_neg, satisfiesBool_always, satisfiesBool_eventually,
    not_forall, exists_prop]

/-- Windowed temporal De Morgan semantic equivalence `¬(◇_I φ) ≡ □_I (¬φ)`. -/
theorem semanticEquiv_neg_eventually (I : IntervalWindow T) (φ : STLFormula P T) :
    (eventually I φ).neg.SemanticEquiv (always I φ.neg) := by
  intro V t; simp

/-- Causal-prefix De Morgan semantic equivalence `¬(□_{≤} φ) ≡ ◇_{≤} (¬φ)`. -/
theorem semanticEquiv_neg_alwaysBefore (φ : STLFormula P T) :
    φ.alwaysBefore.neg.SemanticEquiv φ.neg.eventuallyBefore := by
  intro V t; classical simp

/-- Future-suffix De Morgan semantic equivalence `¬(□_{≥} φ) ≡ ◇_{≥} (¬φ)`. -/
theorem semanticEquiv_neg_alwaysAfter (φ : STLFormula P T) :
    φ.alwaysAfter.neg.SemanticEquiv φ.neg.eventuallyAfter := by
  intro V t; classical simp

/-- Causal-prefix De Morgan semantic equivalence `¬(◇_{≤} φ) ≡ □_{≤} (¬φ)`. -/
theorem semanticEquiv_neg_eventuallyBefore (φ : STLFormula P T) :
    φ.eventuallyBefore.neg.SemanticEquiv φ.neg.alwaysBefore := by
  intro V t; simp

/-- Future-suffix De Morgan semantic equivalence `¬(◇_{≥} φ) ≡ □_{≥} (¬φ)`. -/
theorem semanticEquiv_neg_eventuallyAfter (φ : STLFormula P T) :
    φ.eventuallyAfter.neg.SemanticEquiv φ.neg.alwaysAfter := by
  intro V t; simp

/-- Exclusive disjunction `φ ⊕ ψ` is semantically equivalent to `¬(φ ↔ ψ)`. -/
theorem semanticEquiv_xor_neg_iff (φ ψ : STLFormula P T) :
    (φ.xor ψ).SemanticEquiv (φ.iff ψ).neg := by
  intro V t; simp

/-- Material implication `φ → ψ` is semantically equivalent to `(¬φ) ∨ (φ ∧ ψ)`. -/
theorem semanticEquiv_imp_disj_neg_conj (φ ψ : STLFormula P T) :
    (φ.imp ψ).SemanticEquiv (φ.neg.disj (φ.conj ψ)) := by
  intro V t
  classical
  simp only [satisfiesBool_imp, satisfiesBool_disj, satisfiesBool_neg, satisfiesBool_conj]
  tauto

/-- Valuation monotonicity: every positive formula `φ` is monotone with respect to pointwise
implication of Boolean trace valuations. -/
theorem IsPositive.satisfiesBool_mono {φ : STLFormula P T} (hpos : φ.IsPositive)
    {V₁ V₂ : P → T → Prop} (hV : ∀ p s, V₁ p s → V₂ p s) {t : T} (h : φ.SatisfiesBool V₁ t) :
    φ.SatisfiesBool V₂ t := by
  induction φ generalizing t with
  | atom p => exact hV p t h
  | neg _ => exact False.elim hpos
  | conj φ ψ ihφ ihψ => exact ⟨ihφ hpos.1 h.1, ihψ hpos.2 h.2⟩
  | disj φ ψ ihφ ihψ =>
    exact h.elim (fun h₁ ↦ Or.inl (ihφ hpos.1 h₁)) fun h₂ ↦ Or.inr (ihψ hpos.2 h₂)
  | eventually I φ ih =>
    rcases h with ⟨k, hk, hφ⟩
    exact ⟨k, hk, ih hpos hφ⟩
  | always I φ ih => exact fun k hk ↦ ih hpos (h k hk)
  | alwaysBefore φ ih => exact fun k hk ↦ ih hpos (h k hk)
  | alwaysAfter φ ih => exact fun k hk ↦ ih hpos (h k hk)
  | eventuallyBefore φ ih =>
    rcases h with ⟨k, hk, hφ⟩
    exact ⟨k, hk, ih hpos hφ⟩
  | eventuallyAfter φ ih =>
    rcases h with ⟨k, hk, hφ⟩
    exact ⟨k, hk, ih hpos hφ⟩

/-- Strict-positivity satisfaction implies nonnegative satisfaction for positive formulas over any
preorder `R` with `0` (where `0 < x → 0 ≤ x`). -/
theorem Satisfies.satisfiesNonneg {R : Type*} [Zero R] [Preorder R] {μ : P → T → R}
    {φ : STLFormula P T} {t : T} (h : φ.Satisfies μ t) (hpos : φ.IsPositive) :
    φ.SatisfiesNonneg μ t :=
  hpos.satisfiesBool_mono (fun _ _ hlt ↦ le_of_lt hlt) h

end EquivalencesAndMonotonicity

section SeparationFin2

/-- Concrete trace valuation on `Fin 2` at `t = 0` satisfying `alwaysBefore (atom ())` while
refuting `alwaysAfter (atom ())`. -/
theorem satisfiesBool_alwaysBefore_not_alwaysAfter_fin2 :
    let V : Unit → Fin 2 → Prop := fun _ k ↦ k = 0
    let φ : STLFormula Unit (Fin 2) := atom ()
    φ.alwaysBefore.SatisfiesBool V 0 ∧ ¬ φ.alwaysAfter.SatisfiesBool V 0 := by
  refine ⟨fun k hk ↦ Fin.le_zero_iff.mp hk, ?_⟩
  intro h
  have h1 : (1 : Fin 2) = 0 := h 1 (Fin.zero_le 1)
  exact absurd h1 (by decide)

/-- Past-prefix universality `alwaysBefore` and future-suffix universality `alwaysAfter` are not
semantically equivalent on the two-element horizon `Fin 2`. -/
theorem not_semanticEquiv_alwaysBefore_alwaysAfter :
    ¬ (alwaysBefore (atom () : STLFormula Unit (Fin 2))).SemanticEquiv
        (alwaysAfter (atom ())) := by
  intro heq
  have hsep := satisfiesBool_alwaysBefore_not_alwaysAfter_fin2
  exact hsep.2 ((heq (fun _ k ↦ k = 0) 0).mp hsep.1)

/-- Concrete trace valuation on `Fin 2` at `t = 0` satisfying `untilFull (atom ()) (atom ())` while
refuting `eventually IntervalWindow.full (conj (atom ()) (alwaysAfter (atom ())))`. -/
theorem satisfiesBool_untilFull_not_eventually_alwaysAfter_fin2 :
    let V : Unit → Fin 2 → Prop := fun _ k ↦ k = 0
    let φ : STLFormula Unit (Fin 2) := atom ()
    (untilFull φ φ).SatisfiesBool V 0 ∧
      ¬ (eventually IntervalWindow.full (conj φ (alwaysAfter φ))).SatisfiesBool V 0 := by
  refine ⟨?_, ?_⟩
  · rw [satisfiesBool_untilFull]
    exact ⟨0, rfl, fun s hs ↦ Fin.le_zero_iff.mp hs⟩
  · rw [satisfiesBool_eventually]
    rintro ⟨k, _, hk0, hkafter⟩
    have hk : k = 0 := hk0
    subst hk
    have h1 : (1 : Fin 2) = 0 := hkafter 1 (Fin.zero_le 1)
    exact absurd h1 (by decide)

/-- Full-horizon `untilFull φ ψ` is not semantically equivalent to replacing causal `alwaysBefore`
by future `alwaysAfter` on `Fin 2`. -/
theorem not_semanticEquiv_untilFull_eventually_alwaysAfter :
    let φ : STLFormula Unit (Fin 2) := atom ()
    ¬ (untilFull φ φ).SemanticEquiv
        (eventually IntervalWindow.full (conj φ (alwaysAfter φ))) := by
  intro φ heq
  have hsep := satisfiesBool_untilFull_not_eventually_alwaysAfter_fin2
  exact hsep.2 ((heq (fun _ k ↦ k = 0) 0).mp hsep.1)

end SeparationFin2

end STLFormula

end SyntaxAndSemantics
