module

public import Mathlib.ModelTheory.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Two-Variable Logic with Local and Global Presburger Quantifiers

This module develops finite loopless relational structures over unary-binary vocabularies,
1-types and 2-types with duality and asymmetry, two-variable logic extended with local and
global Presburger quantifiers ($\mathrm{GandLP}^2$, $\mathrm{GP}^2$, $\mathrm{OutP}^2$,
$\mathrm{OutGandLP}^2$), global cardinality constraints ($\mathrm{GCC}$), and normal-form
$\mathrm{GP}^2$ sentences together with type-conformance and isomorphism-invariance lemmas.

## Main declarations

- `FirstOrder.PresburgerTwoVar.RelVocab`, `FirstOrder.PresburgerTwoVar.RelVocab.coloredGraph`,
  `FirstOrder.PresburgerTwoVar.RelVocab.toLanguage`: finite unary-binary relational vocabularies
  and their induced first-order languages.
- `FirstOrder.PresburgerTwoVar.FinStructure`,
  `FirstOrder.PresburgerTwoVar.FinStructure.toFirstOrderStructure`,
  `FirstOrder.PresburgerTwoVar.FinStructure.mapEquiv`: finite loopless structures, canonical
  first-order structures, and transport along bijections.
- `FirstOrder.PresburgerTwoVar.OneType`, `FirstOrder.PresburgerTwoVar.TwoType`,
  `FirstOrder.PresburgerTwoVar.TwoType.null`, `FirstOrder.PresburgerTwoVar.TwoType.dual`,
  `FirstOrder.PresburgerTwoVar.TwoType.IsNonNull`,
  `FirstOrder.PresburgerTwoVar.TwoType.IsAsymmetric`,
  `FirstOrder.PresburgerTwoVar.TwoType.IsOutgoing`,
  `FirstOrder.PresburgerTwoVar.FinStructure.oneTypeOf`,
  `FirstOrder.PresburgerTwoVar.FinStructure.twoTypeOf`,
  `FirstOrder.PresburgerTwoVar.FinStructure.IsAsymmetric`: 1-types, 2-types, duality, asymmetry,
  and outgoing 2-types.
- `FirstOrder.PresburgerTwoVar.ArithCmp`, `FirstOrder.PresburgerTwoVar.Var2`,
  `FirstOrder.PresburgerTwoVar.GuardDir`, `FirstOrder.PresburgerTwoVar.BinGuard`,
  `FirstOrder.PresburgerTwoVar.Pres2Formula`: two-variable Presburger syntax, derived
  connectives, free variables, fragments (`IsQuantifierFree`, `IsGandLP2`, `IsGP2`, `IsOutP2`,
  `IsOutGandLP2`), computable semantics (`evalBool`, `Satisfies`, `SatisfiesAt`,
  `SatisfiesSentence`), finite/asymmetric models and spectra, isomorphism invariance
  (`evalBool_mapEquiv`, `satisfies_mapEquiv`), and free-variable locality
  (`evalBool_congr_freeVars`).
- `FirstOrder.PresburgerTwoVar.AtomicGCC`, `FirstOrder.PresburgerTwoVar.GCC`,
  `FirstOrder.PresburgerTwoVar.NormalFormGP2`, `FirstOrder.PresburgerTwoVar.OneType.evalQF`,
  `FirstOrder.PresburgerTwoVar.TwoType.evalQF`,
  `FirstOrder.PresburgerTwoVar.NormalFormGP2.IsConformantOneType`,
  `FirstOrder.PresburgerTwoVar.NormalFormGP2.IsConformantTwoType`: global cardinality
  constraints, normal-form $\mathrm{GP}^2$ sentences, quantifier-free evaluation on 1-types and
  2-types, conformant type sets, and a concrete non-vacuity witness.
-/

namespace FirstOrder.PresburgerTwoVar

universe u v

public section

/-! ### 1. Vocabularies and Finite Loopless Structures -/

/-- A finite relational vocabulary consisting of unary and binary relation symbols. -/
structure RelVocab where
  /-- Number of unary relation symbols. -/
  numUnary : ℕ
  /-- Number of binary relation symbols. -/
  numBinary : ℕ
  deriving DecidableEq, Repr

/-- The relational vocabulary of graphs with `n` unary vertex colors and one binary edge
relation. -/
@[expose]
def RelVocab.coloredGraph (n : ℕ) : RelVocab := ⟨n, 1⟩

theorem RelVocab.coloredGraph_def (n : ℕ) : RelVocab.coloredGraph n = ⟨n, 1⟩ := by rfl

@[simp]
theorem RelVocab.coloredGraph_numUnary (n : ℕ) : (RelVocab.coloredGraph n).numUnary = n := by rfl

@[simp]
theorem RelVocab.coloredGraph_numBinary (n : ℕ) : (RelVocab.coloredGraph n).numBinary = 1 := by rfl

/-- The first-order language associated to a unary-binary relational vocabulary, with no function
symbols, `Fin V.numUnary` unary relations, and `Fin V.numBinary` binary relations. -/
@[expose]
def RelVocab.toLanguage (V : RelVocab) : FirstOrder.Language where
  Functions _ := Empty
  Relations
    | 1 => Fin V.numUnary
    | 2 => Fin V.numBinary
    | _ => Empty

theorem RelVocab.toLanguage_def (V : RelVocab) :
    V.toLanguage =
      ⟨fun _ ↦ Empty, fun | 1 => Fin V.numUnary | 2 => Fin V.numBinary | _ => Empty⟩ := by rfl

/-- A loopless relational structure over a unary-binary vocabulary `V` on carrier `α`. -/
@[ext]
structure FinStructure (V : RelVocab) (α : Type u) where
  /-- Interpretation of each unary relation symbol as a Boolean predicate. -/
  unary : Fin V.numUnary → α → Bool
  /-- Interpretation of each binary relation symbol as a Boolean binary relation. -/
  binary : Fin V.numBinary → α → α → Bool
  /-- Every binary relation is irreflexive (loopless). -/
  loopless : ∀ r x, binary r x x = false

/-- The canonical `FirstOrder.Language.Structure` on `α` induced by a `FinStructure`. -/
@[expose, instance_reducible]
def FinStructure.toFirstOrderStructure {V : RelVocab} {α : Type u}
    (G : FinStructure V α) : V.toLanguage.Structure α where
  funMap {_} f := f.elim
  RelMap {n} r x :=
    match n, r, x with
    | 1, u, x => G.unary u (x 0) = true
    | 2, r, x => G.binary r (x 0) (x 1) = true
    | 0, f, _ => f.elim
    | _ + 3, f, _ => f.elim

@[simp] theorem FinStructure.toFirstOrderStructure_RelMap_unary {V : RelVocab} {α : Type u}
    (G : FinStructure V α) (u : Fin V.numUnary) (x : Fin 1 → α) :
    @FirstOrder.Language.Structure.RelMap V.toLanguage α G.toFirstOrderStructure 1 u x ↔
      G.unary u (x 0) = true := Iff.rfl

@[simp] theorem FinStructure.toFirstOrderStructure_RelMap_binary {V : RelVocab} {α : Type u}
    (G : FinStructure V α) (r : Fin V.numBinary) (x : Fin 2 → α) :
    @FirstOrder.Language.Structure.RelMap V.toLanguage α G.toFirstOrderStructure 2 r x ↔
      G.binary r (x 0) (x 1) = true := Iff.rfl

/-- Transports a loopless relational structure along a bijection `e : α ≃ β`. -/
def FinStructure.mapEquiv {V : RelVocab} {α : Type u} {β : Type v}
    (G : FinStructure V α) (e : α ≃ β) : FinStructure V β where
  unary u b := G.unary u (e.symm b)
  binary r b₁ b₂ := G.binary r (e.symm b₁) (e.symm b₂)
  loopless r b := G.loopless r (e.symm b)

@[simp] theorem FinStructure.mapEquiv_unary {V : RelVocab} {α : Type u} {β : Type v}
    (G : FinStructure V α) (e : α ≃ β) (u : Fin V.numUnary) (b : β) :
    (G.mapEquiv e).unary u b = G.unary u (e.symm b) := by rfl

@[simp] theorem FinStructure.mapEquiv_binary {V : RelVocab} {α : Type u} {β : Type v}
    (G : FinStructure V α) (e : α ≃ β) (r : Fin V.numBinary) (b₁ b₂ : β) :
    (G.mapEquiv e).binary r b₁ b₂ = G.binary r (e.symm b₁) (e.symm b₂) := by rfl

/-! ### 2. 1-Types, 2-Types, Duality, Asymmetry, and Outgoing 2-Types -/

/-- A 1-type over vocabulary `V`: an assignment of truth values to all unary relations. -/
abbrev OneType (V : RelVocab) : Type := Fin V.numUnary → Bool

/-- A 2-type over vocabulary `V`: forward and backward assignments of truth values to all binary
relations between an ordered pair of distinct elements. -/
abbrev TwoType (V : RelVocab) : Type := (Fin V.numBinary → Bool) × (Fin V.numBinary → Bool)

/-- The null 2-type in which no binary relation holds in either direction. -/
def TwoType.null {V : RelVocab} : TwoType V := (fun _ ↦ false, fun _ ↦ false)

theorem TwoType.null_def {V : RelVocab} :
    (TwoType.null : TwoType V) = (fun _ ↦ false, fun _ ↦ false) := by rfl

@[simp] theorem TwoType.null_fst {V : RelVocab} (r : Fin V.numBinary) :
    (TwoType.null : TwoType V).1 r = false := by rfl

@[simp] theorem TwoType.null_snd {V : RelVocab} (r : Fin V.numBinary) :
    (TwoType.null : TwoType V).2 r = false := by rfl

/-- The dual (converse) of a 2-type, swapping forward and backward binary relations. -/
def TwoType.dual {V : RelVocab} (η : TwoType V) : TwoType V := (η.2, η.1)

theorem TwoType.dual_def {V : RelVocab} (η : TwoType V) : η.dual = (η.2, η.1) := by rfl

@[simp] theorem TwoType.dual_fst {V : RelVocab} (η : TwoType V) : η.dual.1 = η.2 := by rfl

@[simp] theorem TwoType.dual_snd {V : RelVocab} (η : TwoType V) : η.dual.2 = η.1 := by rfl

/-- Predicate stating that a 2-type is non-null (at least one binary relation holds). -/
def TwoType.IsNonNull {V : RelVocab} (η : TwoType V) : Prop := η ≠ TwoType.null

theorem TwoType.isNonNull_iff {V : RelVocab} (η : TwoType V) :
    η.IsNonNull ↔ η ≠ TwoType.null := Iff.rfl

/-- Predicate stating that a 2-type is asymmetric (strictly distinct from its dual). -/
def TwoType.IsAsymmetric {V : RelVocab} (η : TwoType V) : Prop := η ≠ η.dual

theorem TwoType.isAsymmetric_iff {V : RelVocab} (η : TwoType V) :
    η.IsAsymmetric ↔ η ≠ η.dual := Iff.rfl

/-- Predicate stating that a 2-type has no backward binary relations. -/
def TwoType.IsOutgoing {V : RelVocab} (η : TwoType V) : Prop := η.2 = fun _ ↦ false

theorem TwoType.isOutgoing_iff {V : RelVocab} (η : TwoType V) :
    η.IsOutgoing ↔ η.2 = fun _ ↦ false := Iff.rfl

/-- Decidability of `TwoType.IsNonNull`. -/
instance TwoType.instDecidableIsNonNull {V : RelVocab} (η : TwoType V) :
    Decidable η.IsNonNull :=
  inferInstanceAs (Decidable (η ≠ TwoType.null))

/-- Decidability of `TwoType.IsAsymmetric`. -/
instance TwoType.instDecidableIsAsymmetric {V : RelVocab} (η : TwoType V) :
    Decidable η.IsAsymmetric :=
  inferInstanceAs (Decidable (η ≠ η.dual))

/-- Decidability of `TwoType.IsOutgoing`. -/
instance TwoType.instDecidableIsOutgoing {V : RelVocab} (η : TwoType V) :
    Decidable η.IsOutgoing :=
  inferInstanceAs (Decidable (η.2 = fun _ ↦ false))

@[simp] theorem TwoType.dual_dual {V : RelVocab} (η : TwoType V) : η.dual.dual = η := by
  cases η; rfl

@[simp] theorem TwoType.dual_null {V : RelVocab} :
    (TwoType.null : TwoType V).dual = TwoType.null := by rfl

@[simp] theorem TwoType.dual_eq_null_iff {V : RelVocab} (η : TwoType V) :
    η.dual = TwoType.null ↔ η = TwoType.null := by
  constructor
  · intro h
    have := congrArg TwoType.dual h
    simpa using this
  · intro h
    rw [h, TwoType.dual_null]

@[simp] theorem TwoType.dual_isAsymmetric_iff {V : RelVocab} (η : TwoType V) :
    η.dual.IsAsymmetric ↔ η.IsAsymmetric := by
  rw [TwoType.isAsymmetric_iff, TwoType.isAsymmetric_iff, TwoType.dual_dual]
  exact ne_comm

/-- Every asymmetric 2-type is non-null. -/
theorem TwoType.IsAsymmetric.isNonNull {V : RelVocab} {η : TwoType V}
    (h : η.IsAsymmetric) : η.IsNonNull := by
  intro hnull
  apply h
  rw [hnull, TwoType.dual_null]

/-- Every asymmetric 2-type is unequal to `TwoType.null`. -/
theorem TwoType.IsAsymmetric.ne_null {V : RelVocab} {η : TwoType V}
    (h : η.IsAsymmetric) : η ≠ TwoType.null :=
  h.isNonNull

/-- The 1-type realized by a vertex `v` in a loopless structure `G`. -/
def FinStructure.oneTypeOf {V : RelVocab} {α : Type u}
    (G : FinStructure V α) (v : α) : OneType V :=
  fun u ↦ G.unary u v

@[simp] theorem FinStructure.oneTypeOf_apply {V : RelVocab} {α : Type u}
    (G : FinStructure V α) (v : α) (u : Fin V.numUnary) :
    G.oneTypeOf v u = G.unary u v := by rfl

/-- The 2-type realized by an ordered pair `(u, v)` in a loopless structure `G`. -/
def FinStructure.twoTypeOf {V : RelVocab} {α : Type u}
    (G : FinStructure V α) (u v : α) : TwoType V :=
  (fun r ↦ G.binary r u v, fun r ↦ G.binary r v u)

@[simp] theorem FinStructure.twoTypeOf_fst {V : RelVocab} {α : Type u}
    (G : FinStructure V α) (u v : α) (r : Fin V.numBinary) :
    (G.twoTypeOf u v).1 r = G.binary r u v := by rfl

@[simp] theorem FinStructure.twoTypeOf_snd {V : RelVocab} {α : Type u}
    (G : FinStructure V α) (u v : α) (r : Fin V.numBinary) :
    (G.twoTypeOf u v).2 r = G.binary r v u := by rfl

/-- A loopless structure is asymmetric if every pair of distinct elements realizes either an
asymmetric 2-type or the null 2-type. -/
def FinStructure.IsAsymmetric {V : RelVocab} {α : Type u} (G : FinStructure V α) : Prop :=
  ∀ u v : α, u ≠ v → (G.twoTypeOf u v).IsAsymmetric ∨ G.twoTypeOf u v = TwoType.null

theorem FinStructure.isAsymmetric_iff {V : RelVocab} {α : Type u} (G : FinStructure V α) :
    G.IsAsymmetric ↔
      ∀ u v : α, u ≠ v → (G.twoTypeOf u v).IsAsymmetric ∨ G.twoTypeOf u v = TwoType.null :=
  Iff.rfl

@[simp] theorem FinStructure.twoTypeOf_self {V : RelVocab} {α : Type u}
    (G : FinStructure V α) (u : α) : G.twoTypeOf u u = TwoType.null := by
  ext r <;> simp [G.loopless]

@[simp] theorem FinStructure.twoTypeOf_swap {V : RelVocab} {α : Type u}
    (G : FinStructure V α) (u v : α) : (G.twoTypeOf u v).dual = G.twoTypeOf v u := by rfl

@[simp] theorem FinStructure.oneTypeOf_mapEquiv {V : RelVocab} {α : Type u} {β : Type v}
    (G : FinStructure V α) (e : α ≃ β) (b : β) :
    (G.mapEquiv e).oneTypeOf b = G.oneTypeOf (e.symm b) := by rfl

@[simp] theorem FinStructure.twoTypeOf_mapEquiv {V : RelVocab} {α : Type u} {β : Type v}
    (G : FinStructure V α) (e : α ≃ β) (b₁ b₂ : β) :
    (G.mapEquiv e).twoTypeOf b₁ b₂ = G.twoTypeOf (e.symm b₁) (e.symm b₂) := by rfl

@[simp] theorem FinStructure.isAsymmetric_mapEquiv_iff {V : RelVocab} {α : Type u} {β : Type v}
    (G : FinStructure V α) (e : α ≃ β) :
    (G.mapEquiv e).IsAsymmetric ↔ G.IsAsymmetric := by
  constructor
  · intro h u v huv
    have h' := h (e u) (e v) (fun heq ↦ huv (e.injective heq))
    simpa [FinStructure.twoTypeOf_mapEquiv] using h'
  · intro h b₁ b₂ hb
    have h' := h (e.symm b₁) (e.symm b₂) (fun heq ↦ hb (e.symm.injective heq))
    simpa [FinStructure.twoTypeOf_mapEquiv] using h'

/-! ### 3. Two-Variable Presburger Logic (`Pres2Formula`), Semantics, and Fragments -/

/-- Integer comparison operators used in Presburger counting quantifiers. -/
inductive ArithCmp
  /-- Equality (`=`). -/
  | eq
  /-- Inequality (`≠`). -/
  | ne
  /-- Less than or equal (`≤`). -/
  | le
  /-- Greater than or equal (`≥`). -/
  | ge
  /-- Strictly less than (`<`). -/
  | lt
  /-- Strictly greater than (`>`). -/
  | gt
  deriving DecidableEq, Repr

/-- Propositional interpretation of an integer comparison operator. -/
def ArithCmp.eval : ArithCmp → ℤ → ℤ → Prop
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b
  | .le, a, b => a ≤ b
  | .ge, a, b => a ≥ b
  | .lt, a, b => a < b
  | .gt, a, b => a > b

/-- Boolean interpretation of an integer comparison operator. -/
def ArithCmp.evalBool : ArithCmp → ℤ → ℤ → Bool
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)
  | .le, a, b => decide (a ≤ b)
  | .ge, a, b => decide (a ≥ b)
  | .lt, a, b => decide (a < b)
  | .gt, a, b => decide (a > b)

@[simp] theorem ArithCmp.eval_eq (a b : ℤ) : ArithCmp.eq.eval a b ↔ a = b := Iff.rfl

@[simp] theorem ArithCmp.eval_ne (a b : ℤ) : ArithCmp.ne.eval a b ↔ a ≠ b := Iff.rfl

@[simp] theorem ArithCmp.eval_le (a b : ℤ) : ArithCmp.le.eval a b ↔ a ≤ b := Iff.rfl

@[simp] theorem ArithCmp.eval_ge (a b : ℤ) : ArithCmp.ge.eval a b ↔ a ≥ b := Iff.rfl

@[simp] theorem ArithCmp.eval_lt (a b : ℤ) : ArithCmp.lt.eval a b ↔ a < b := Iff.rfl

@[simp] theorem ArithCmp.eval_gt (a b : ℤ) : ArithCmp.gt.eval a b ↔ a > b := Iff.rfl

@[simp] theorem ArithCmp.evalBool_eq_true_iff (c : ArithCmp) (a b : ℤ) :
    c.evalBool a b = true ↔ c.eval a b := by
  cases c <;> simp [ArithCmp.evalBool, ArithCmp.eval]

/-- The two individual variables `x` and `y` of two-variable logic. -/
inductive Var2
  /-- The first variable `x`. -/
  | x
  /-- The second variable `y`. -/
  | y
  deriving DecidableEq, Repr

/-- Swaps the two variables `x` and `y`. -/
def Var2.swap : Var2 → Var2
  | .x => .y
  | .y => .x

/-- Finite enumeration of the two variables `Var2`. -/
instance Var2.instFintype : Fintype Var2 where
  elems := {.x, .y}
  complete v := by cases v <;> simp

@[simp] theorem Var2.swap_x : Var2.x.swap = .y := by rfl

@[simp] theorem Var2.swap_y : Var2.y.swap = .x := by rfl

@[simp] theorem Var2.swap_swap (v : Var2) : v.swap.swap = v := by
  cases v <;> rfl

theorem Var2.swap_ne (v : Var2) : v.swap ≠ v := by
  cases v <;> decide

theorem Var2.ne_swap (v : Var2) : v ≠ v.swap :=
  (Var2.swap_ne v).symm

/-- Orientation of a binary relation guard relative to the free and bound variables. -/
inductive GuardDir
  /-- Forward orientation `r(free, bound)`. -/
  | fwd
  /-- Backward orientation `r(bound, free)`. -/
  | bwd
  deriving DecidableEq, Repr

/-- A directed binary atomic guard over vocabulary `V`. -/
structure BinGuard (V : RelVocab) where
  /-- The binary relation symbol used in the guard. -/
  rel : Fin V.numBinary
  /-- Direction of the binary relation relative to the anchor and neighbor variables. -/
  dir : GuardDir
  deriving DecidableEq, Repr

/-- Evaluates a binary guard `g` in `G` with anchor `a` and candidate neighbor `b`. -/
def BinGuard.eval {V : RelVocab} {α : Type u}
    (g : BinGuard V) (G : FinStructure V α) (a b : α) : Bool :=
  match g.dir with
  | .fwd => G.binary g.rel a b
  | .bwd => G.binary g.rel b a

@[simp] theorem BinGuard.eval_fwd {V : RelVocab} {α : Type u}
    (r : Fin V.numBinary) (G : FinStructure V α) (a b : α) :
    (BinGuard.mk r .fwd).eval G a b = G.binary r a b := by rfl

@[simp] theorem BinGuard.eval_bwd {V : RelVocab} {α : Type u}
    (r : Fin V.numBinary) (G : FinStructure V α) (a b : α) :
    (BinGuard.mk r .bwd).eval G a b = G.binary r b a := by rfl

@[simp] theorem BinGuard.eval_mapEquiv {V : RelVocab} {α : Type u} {β : Type v}
    (g : BinGuard V) (G : FinStructure V α) (e : α ≃ β) (a b : α) :
    g.eval (G.mapEquiv e) (e a) (e b) = g.eval G a b := by
  cases g with
  | mk r d => cases d <;> simp [BinGuard.eval]

/-- Formulas of two-variable logic extended with guarded quantification and local/global
Presburger counting quantifiers over vocabulary `V`. -/
inductive Pres2Formula (V : RelVocab) : Type
  /-- Unary atomic formula `U_u(v)`. -/
  | unary (u : Fin V.numUnary) (v : Var2)
  /-- Binary atomic formula `R_r(v₁, v₂)`. -/
  | binary (r : Fin V.numBinary) (v₁ v₂ : Var2)
  /-- Equality atomic formula `v₁ = v₂`. -/
  | eq (v₁ v₂ : Var2)
  /-- Boolean negation. -/
  | neg (φ : Pres2Formula V)
  /-- Boolean conjunction. -/
  | and (φ ψ : Pres2Formula V)
  /-- Existential quantification `∃ v, φ`. -/
  | existsVar (v : Var2) (φ : Pres2Formula V)
  /-- Guarded existential quantification `∃ boundVar, guard(boundVar.swap, boundVar) ∧ φ`. -/
  | guardedExists (boundVar : Var2) (guard : BinGuard V) (φ : Pres2Formula V)
  /-- Presburger quantifier at `freeVar` comparing a weighted sum of local guarded counts and
  global unary counts against `rhs` via `cmp`. -/
  | presQuant (freeVar : Var2)
      (localTerms : List (ℤ × BinGuard V × Pres2Formula V))
      (globalTerms : List (ℤ × Var2 × Pres2Formula V))
      (cmp : ArithCmp) (rhs : ℤ)

/-- Logical truth encoded as `x = x`. -/
def Pres2Formula.top {V : RelVocab} : Pres2Formula V := .eq .x .x

/-- Logical falsity encoded as `¬⊤`. -/
def Pres2Formula.bot {V : RelVocab} : Pres2Formula V := .neg .top

/-- Boolean disjunction. -/
def Pres2Formula.or {V : RelVocab} (φ ψ : Pres2Formula V) : Pres2Formula V :=
  .neg (.and (.neg φ) (.neg ψ))

/-- Boolean implication. -/
def Pres2Formula.imp {V : RelVocab} (φ ψ : Pres2Formula V) : Pres2Formula V :=
  .or (.neg φ) ψ

/-- Boolean biconditional. -/
def Pres2Formula.iff {V : RelVocab} (φ ψ : Pres2Formula V) : Pres2Formula V :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Universal quantification `∀ v, φ`. -/
def Pres2Formula.forallVar {V : RelVocab} (v : Var2) (φ : Pres2Formula V) : Pres2Formula V :=
  .neg (.existsVar v (.neg φ))

/-- Guarded universal quantification `∀ boundVar, guard(boundVar.swap, boundVar) → φ`. -/
def Pres2Formula.guardedForall {V : RelVocab} (boundVar : Var2) (guard : BinGuard V)
    (φ : Pres2Formula V) : Pres2Formula V :=
  .neg (.guardedExists boundVar guard (.neg φ))

/-- A purely local Presburger quantifier at `fv`. -/
def Pres2Formula.localPres {V : RelVocab} (fv : Var2)
    (terms : List (ℤ × BinGuard V × Pres2Formula V)) (cmp : ArithCmp) (rhs : ℤ) :
    Pres2Formula V :=
  .presQuant fv terms [] cmp rhs

/-- A purely global Presburger quantifier anchored at `fv`. -/
def Pres2Formula.globalPres {V : RelVocab} (fv : Var2)
    (terms : List (ℤ × Var2 × Pres2Formula V)) (cmp : ArithCmp) (rhs : ℤ) :
    Pres2Formula V :=
  .presQuant fv [] terms cmp rhs

theorem Pres2Formula.top_def {V : RelVocab} :
    (Pres2Formula.top : Pres2Formula V) = .eq .x .x := by rfl

theorem Pres2Formula.bot_def {V : RelVocab} :
    (Pres2Formula.bot : Pres2Formula V) = .neg .top := by rfl

theorem Pres2Formula.or_def {V : RelVocab} (φ ψ : Pres2Formula V) :
    φ.or ψ = .neg (.and (.neg φ) (.neg ψ)) := by rfl

theorem Pres2Formula.imp_def {V : RelVocab} (φ ψ : Pres2Formula V) :
    φ.imp ψ = .or (.neg φ) ψ := by rfl

theorem Pres2Formula.iff_def {V : RelVocab} (φ ψ : Pres2Formula V) :
    φ.iff ψ = .and (.imp φ ψ) (.imp ψ φ) := by rfl

theorem Pres2Formula.forallVar_def {V : RelVocab} (v : Var2) (φ : Pres2Formula V) :
    Pres2Formula.forallVar v φ = .neg (.existsVar v (.neg φ)) := by rfl

theorem Pres2Formula.guardedForall_def {V : RelVocab} (bv : Var2) (g : BinGuard V)
    (φ : Pres2Formula V) :
    Pres2Formula.guardedForall bv g φ = .neg (.guardedExists bv g (.neg φ)) := by rfl

theorem Pres2Formula.localPres_def {V : RelVocab} (fv : Var2)
    (terms : List (ℤ × BinGuard V × Pres2Formula V)) (cmp : ArithCmp) (rhs : ℤ) :
    Pres2Formula.localPres fv terms cmp rhs = .presQuant fv terms [] cmp rhs := by rfl

theorem Pres2Formula.globalPres_def {V : RelVocab} (fv : Var2)
    (terms : List (ℤ × Var2 × Pres2Formula V)) (cmp : ArithCmp) (rhs : ℤ) :
    Pres2Formula.globalPres fv terms cmp rhs = .presQuant fv [] terms cmp rhs := by rfl

/-- The finite set of free variables of a `Pres2Formula`, using the convention that
`presQuant fv ...` has free variable set `{fv}`. -/
@[expose] def Pres2Formula.freeVars {V : RelVocab} : Pres2Formula V → Finset Var2
  | .unary _ v => {v}
  | .binary _ v₁ v₂ => {v₁, v₂}
  | .eq v₁ v₂ => {v₁, v₂}
  | .neg φ => φ.freeVars
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | .existsVar v φ => φ.freeVars.erase v
  | .guardedExists boundVar _ _ => {boundVar.swap}
  | .presQuant fv _ _ _ _ => {fv}

/-- A `Pres2Formula` is a sentence if it has no free variables. -/
@[expose] def Pres2Formula.IsSentence {V : RelVocab} (φ : Pres2Formula V) : Prop :=
  φ.freeVars = ∅

theorem Pres2Formula.isSentence_iff {V : RelVocab} (φ : Pres2Formula V) :
    φ.IsSentence ↔ φ.freeVars = ∅ := Iff.rfl

/-- Predicate identifying quantifier-free `Pres2Formula` formulas. -/
@[expose] def Pres2Formula.IsQuantifierFree {V : RelVocab} : Pres2Formula V → Prop
  | .unary _ _ => True
  | .binary _ _ _ => True
  | .eq _ _ => True
  | .neg φ => φ.IsQuantifierFree
  | .and φ ψ => φ.IsQuantifierFree ∧ ψ.IsQuantifierFree
  | .existsVar _ _ => False
  | .guardedExists _ _ _ => False
  | .presQuant _ _ _ _ _ => False

private lemma sizeOf_term_lt {α β γ : Type*} [SizeOf α] [SizeOf β] [SizeOf γ]
    {t : α × β × γ} {l : List (α × β × γ)} (h : t ∈ l) : sizeOf t.2.2 < sizeOf l := by
  have hlt := List.sizeOf_lt_of_mem h
  rcases t with ⟨_, _, _⟩; simp only [Prod.mk.sizeOf_spec] at hlt; dsimp only; omega

/-- Predicate identifying formulas of the fragment $\mathrm{GandLP}^2$ (unmixed local and global
Presburger quantifiers, with unary bodies in unrestricted existential and global terms). -/
@[expose] def Pres2Formula.IsGandLP2 {V : RelVocab} : Pres2Formula V → Prop
  | .unary _ _ => True
  | .binary _ _ _ => True
  | .eq _ _ => True
  | .neg φ => φ.IsGandLP2
  | .and φ ψ => φ.IsGandLP2 ∧ ψ.IsGandLP2
  | .existsVar v φ => φ.freeVars ⊆ {v} ∧ φ.IsGandLP2
  | .guardedExists _ _ φ => φ.IsGandLP2
  | .presQuant _ localTerms globalTerms _ _ =>
    (localTerms = [] ∨ globalTerms = []) ∧
    (∀ t ∈ localTerms, t.2.2.IsGandLP2) ∧
    (∀ t ∈ globalTerms, t.2.2.freeVars ⊆ {t.2.1} ∧ t.2.2.IsGandLP2)
termination_by φ => sizeOf φ
decreasing_by all_goals first | decreasing_tactic | (simp_wf; have := sizeOf_term_lt ‹_›; omega)

/-- Predicate identifying formulas of the local-only fragment $\mathrm{GP}^2$. -/
@[expose] def Pres2Formula.IsGP2 {V : RelVocab} : Pres2Formula V → Prop
  | .unary _ _ => True
  | .binary _ _ _ => True
  | .eq _ _ => True
  | .neg φ => φ.IsGP2
  | .and φ ψ => φ.IsGP2 ∧ ψ.IsGP2
  | .existsVar v φ => φ.freeVars ⊆ {v} ∧ φ.IsGP2
  | .guardedExists _ _ φ => φ.IsGP2
  | .presQuant _ localTerms globalTerms _ _ =>
    globalTerms = [] ∧ ∀ t ∈ localTerms, t.2.2.IsGP2
termination_by φ => sizeOf φ
decreasing_by all_goals first | decreasing_tactic | (simp_wf; have := sizeOf_term_lt ‹_›; omega)

/-- Predicate identifying formulas of the outgoing fragment $\mathrm{OutP}^2$ (forward guards
only, no unguarded binary atoms, unary bodies in guarded/local/global quantifiers, mixing
allowed). -/
@[expose] def Pres2Formula.IsOutP2 {V : RelVocab} : Pres2Formula V → Prop
  | .unary _ _ => True
  | .binary _ _ _ => False
  | .eq _ _ => True
  | .neg φ => φ.IsOutP2
  | .and φ ψ => φ.IsOutP2 ∧ ψ.IsOutP2
  | .existsVar v φ => φ.freeVars ⊆ {v} ∧ φ.IsOutP2
  | .guardedExists bv g φ => g.dir = .fwd ∧ φ.freeVars ⊆ {bv} ∧ φ.IsOutP2
  | .presQuant fv localTerms globalTerms _ _ =>
    (∀ t ∈ localTerms, t.2.1.dir = .fwd ∧ t.2.2.freeVars ⊆ {fv.swap} ∧ t.2.2.IsOutP2) ∧
    (∀ t ∈ globalTerms, t.2.2.freeVars ⊆ {t.2.1} ∧ t.2.2.IsOutP2)
termination_by φ => sizeOf φ
decreasing_by all_goals first | decreasing_tactic | (simp_wf; have := sizeOf_term_lt ‹_›; omega)

/-- Predicate identifying formulas of $\mathrm{OutGandLP}^2$ (outgoing formulas whose Presburger
quantifiers are unmixed). -/
@[expose] def Pres2Formula.IsOutGandLP2 {V : RelVocab} : Pres2Formula V → Prop
  | .unary _ _ => True
  | .binary _ _ _ => False
  | .eq _ _ => True
  | .neg φ => φ.IsOutGandLP2
  | .and φ ψ => φ.IsOutGandLP2 ∧ ψ.IsOutGandLP2
  | .existsVar v φ => φ.freeVars ⊆ {v} ∧ φ.IsOutGandLP2
  | .guardedExists bv g φ => g.dir = .fwd ∧ φ.freeVars ⊆ {bv} ∧ φ.IsOutGandLP2
  | .presQuant fv localTerms globalTerms _ _ =>
    (localTerms = [] ∨ globalTerms = []) ∧
    (∀ t ∈ localTerms, t.2.1.dir = .fwd ∧ t.2.2.freeVars ⊆ {fv.swap} ∧ t.2.2.IsOutGandLP2) ∧
    (∀ t ∈ globalTerms, t.2.2.freeVars ⊆ {t.2.1} ∧ t.2.2.IsOutGandLP2)
termination_by φ => sizeOf φ
decreasing_by all_goals first | decreasing_tactic | (simp_wf; have := sizeOf_term_lt ‹_›; omega)

/-- Every $\mathrm{GP}^2$ formula belongs to $\mathrm{GandLP}^2$. -/
theorem Pres2Formula.IsGP2.isGandLP2 {V : RelVocab} :
    ∀ {φ : Pres2Formula V}, φ.IsGP2 → φ.IsGandLP2
  | .unary _ _, _ => by simp [Pres2Formula.IsGandLP2]
  | .binary _ _ _, _ => by simp [Pres2Formula.IsGandLP2]
  | .eq _ _, _ => by simp [Pres2Formula.IsGandLP2]
  | .neg _, h => by simp only [Pres2Formula.IsGP2, Pres2Formula.IsGandLP2] at h ⊢; exact h.isGandLP2
  | .and _ _, h => by
    simp only [Pres2Formula.IsGP2, Pres2Formula.IsGandLP2] at h ⊢
    exact ⟨h.1.isGandLP2, h.2.isGandLP2⟩
  | .existsVar _ _, h => by
    simp only [Pres2Formula.IsGP2, Pres2Formula.IsGandLP2] at h ⊢; exact ⟨h.1, h.2.isGandLP2⟩
  | .guardedExists _ _ _, h => by
    simp only [Pres2Formula.IsGP2, Pres2Formula.IsGandLP2] at h ⊢; exact h.isGandLP2
  | .presQuant _ _ _ _ _, h => by
    simp only [Pres2Formula.IsGP2, Pres2Formula.IsGandLP2] at h ⊢
    exact ⟨Or.inr h.1, fun t ht ↦ (h.2 t ht).isGandLP2, by simp [h.1]⟩
termination_by φ => sizeOf φ
decreasing_by all_goals first | decreasing_tactic | (simp_wf; have := sizeOf_term_lt ‹_›; omega)

/-- Every $\mathrm{OutGandLP}^2$ formula belongs to $\mathrm{OutP}^2$. -/
theorem Pres2Formula.IsOutGandLP2.isOutP2 {V : RelVocab} :
    ∀ {φ : Pres2Formula V}, φ.IsOutGandLP2 → φ.IsOutP2
  | .unary _ _, _ => by simp [Pres2Formula.IsOutP2]
  | .binary _ _ _, h => by simp [Pres2Formula.IsOutGandLP2] at h
  | .eq _ _, _ => by simp [Pres2Formula.IsOutP2]
  | .neg _, h => by
    simp only [Pres2Formula.IsOutGandLP2, Pres2Formula.IsOutP2] at h ⊢; exact h.isOutP2
  | .and _ _, h => by
    simp only [Pres2Formula.IsOutGandLP2, Pres2Formula.IsOutP2] at h ⊢
    exact ⟨h.1.isOutP2, h.2.isOutP2⟩
  | .existsVar _ _, h => by
    simp only [Pres2Formula.IsOutGandLP2, Pres2Formula.IsOutP2] at h ⊢; exact ⟨h.1, h.2.isOutP2⟩
  | .guardedExists _ _ _, h => by
    simp only [Pres2Formula.IsOutGandLP2, Pres2Formula.IsOutP2] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.isOutP2⟩
  | .presQuant _ _ _ _ _, h => by
    simp only [Pres2Formula.IsOutGandLP2, Pres2Formula.IsOutP2] at h ⊢
    exact ⟨fun t ht ↦ ⟨(h.2.1 t ht).1, (h.2.1 t ht).2.1, (h.2.1 t ht).2.2.isOutP2⟩,
      fun t ht ↦ ⟨(h.2.2 t ht).1, (h.2.2 t ht).2.isOutP2⟩⟩
termination_by φ => sizeOf φ
decreasing_by all_goals first | decreasing_tactic | (simp_wf; have := sizeOf_term_lt ‹_›; omega)

/-- Every $\mathrm{OutGandLP}^2$ formula belongs to $\mathrm{GandLP}^2$. -/
theorem Pres2Formula.IsOutGandLP2.isGandLP2 {V : RelVocab} :
    ∀ {φ : Pres2Formula V}, φ.IsOutGandLP2 → φ.IsGandLP2
  | .unary _ _, _ => by simp [Pres2Formula.IsGandLP2]
  | .binary _ _ _, h => by simp [Pres2Formula.IsOutGandLP2] at h
  | .eq _ _, _ => by simp [Pres2Formula.IsGandLP2]
  | .neg _, h => by
    simp only [Pres2Formula.IsOutGandLP2, Pres2Formula.IsGandLP2] at h ⊢; exact h.isGandLP2
  | .and _ _, h => by
    simp only [Pres2Formula.IsOutGandLP2, Pres2Formula.IsGandLP2] at h ⊢
    exact ⟨h.1.isGandLP2, h.2.isGandLP2⟩
  | .existsVar _ _, h => by
    simp only [Pres2Formula.IsOutGandLP2, Pres2Formula.IsGandLP2] at h ⊢; exact ⟨h.1, h.2.isGandLP2⟩
  | .guardedExists _ _ _, h => by
    simp only [Pres2Formula.IsOutGandLP2, Pres2Formula.IsGandLP2] at h ⊢; exact h.2.2.isGandLP2
  | .presQuant _ _ _ _ _, h => by
    simp only [Pres2Formula.IsOutGandLP2, Pres2Formula.IsGandLP2] at h ⊢
    exact ⟨h.1, fun t ht ↦ (h.2.1 t ht).2.2.isGandLP2,
      fun t ht ↦ ⟨(h.2.2 t ht).1, (h.2.2 t ht).2.isGandLP2⟩⟩
termination_by φ => sizeOf φ
decreasing_by all_goals first | decreasing_tactic | (simp_wf; have := sizeOf_term_lt ‹_›; omega)

mutual
  /-- Computable Boolean semantics of a `Pres2Formula` in a finite loopless structure `G` under
  assignment `env : Var2 → α`. -/
  def Pres2Formula.evalBool {V : RelVocab} {α : Type u} [Fintype α] [DecidableEq α]
      (G : FinStructure V α) (env : Var2 → α) : Pres2Formula V → Bool
    | .unary u v => G.unary u (env v)
    | .binary r v₁ v₂ => G.binary r (env v₁) (env v₂)
    | .eq v₁ v₂ => decide (env v₁ = env v₂)
    | .neg φ => !(φ.evalBool G env)
    | .and φ ψ => φ.evalBool G env && ψ.evalBool G env
    | .existsVar v φ =>
      decide (∃ a : α, φ.evalBool G (Function.update env v a) = true)
    | .guardedExists bv g φ =>
      decide (∃ a : α, g.eval G (env bv.swap) a = true ∧
        φ.evalBool G (Function.update env bv a) = true)
    | .presQuant fv localTerms globalTerms cmp rhs =>
      let lhs := Pres2Formula.evalLocalSum G env fv localTerms +
        Pres2Formula.evalGlobalSum G globalTerms
      cmp.evalBool lhs rhs

  /-- Evaluates the weighted sum of local guarded counts for a Presburger quantifier at `fv`. -/
  def Pres2Formula.evalLocalSum {V : RelVocab} {α : Type u} [Fintype α] [DecidableEq α]
      (G : FinStructure V α) (env : Var2 → α) (fv : Var2) :
      List (ℤ × BinGuard V × Pres2Formula V) → ℤ
    | [] => 0
    | (c, g, ψ) :: rest =>
      let cnt : ℕ := (Finset.univ.filter fun b : α ↦
        g.eval G (env fv) b = true ∧
          ψ.evalBool G (Function.update env fv.swap b) = true).card
      c * (cnt : ℤ) + Pres2Formula.evalLocalSum G env fv rest

  /-- Evaluates the weighted sum of global unary counts for a Presburger quantifier. -/
  def Pres2Formula.evalGlobalSum {V : RelVocab} {α : Type u} [Fintype α] [DecidableEq α]
      (G : FinStructure V α) : List (ℤ × Var2 × Pres2Formula V) → ℤ
    | [] => 0
    | (c, _, ψ) :: rest =>
      let cnt : ℕ := (Finset.univ.filter fun b : α ↦
        ψ.evalBool G (fun _ ↦ b) = true).card
      c * (cnt : ℤ) + Pres2Formula.evalGlobalSum G rest
end

@[simp]
theorem Pres2Formula.evalLocalSum_nil {V : RelVocab} {α : Type u} [Fintype α] [DecidableEq α]
    (G : FinStructure V α) (env : Var2 → α) (fv : Var2) :
    Pres2Formula.evalLocalSum G env fv [] = 0 := by simp [Pres2Formula.evalLocalSum]

@[simp]
theorem Pres2Formula.evalGlobalSum_nil {V : RelVocab} {α : Type u} [Fintype α] [DecidableEq α]
    (G : FinStructure V α) : Pres2Formula.evalGlobalSum G [] = 0 := by
  simp [Pres2Formula.evalGlobalSum]

/-- Satisfaction of a `Pres2Formula` in `G` under assignment `env`. -/
@[expose] def Pres2Formula.Satisfies {V : RelVocab} {α : Type u} [Fintype α] [DecidableEq α]
    (G : FinStructure V α) (env : Var2 → α) (φ : Pres2Formula V) : Prop :=
  φ.evalBool G env = true

theorem Pres2Formula.satisfies_iff_evalBool {V : RelVocab} {α : Type u} [Fintype α]
    [DecidableEq α] (G : FinStructure V α) (env : Var2 → α) (φ : Pres2Formula V) :
    φ.Satisfies G env ↔ φ.evalBool G env = true := Iff.rfl

/-- Satisfaction of a `Pres2Formula` at a single element `v` (assigning both variables to `v`). -/
@[expose] def Pres2Formula.SatisfiesAt {V : RelVocab} {α : Type u} [Fintype α] [DecidableEq α]
    (G : FinStructure V α) (v : α) (φ : Pres2Formula V) : Prop :=
  φ.Satisfies G (fun _ ↦ v)

/-- Satisfaction of a `Pres2Formula` as a sentence in a finite structure `G` (under every
variable assignment). -/
@[expose] def Pres2Formula.SatisfiesSentence {V : RelVocab} {α : Type u} [Fintype α] [DecidableEq α]
    (G : FinStructure V α) (φ : Pres2Formula V) : Prop :=
  ∀ env : Var2 → α, φ.Satisfies G env

/-- Existence of a finite loopless model of size `k > 0` on `Fin k`. -/
@[expose] def Pres2Formula.HasModelOfSize {V : RelVocab} (φ : Pres2Formula V) (k : ℕ) : Prop :=
  0 < k ∧ ∃ G : FinStructure V (Fin k), φ.SatisfiesSentence G

/-- Existence of a nonempty finite loopless model. -/
@[expose] def Pres2Formula.HasFiniteModel {V : RelVocab} (φ : Pres2Formula V) : Prop :=
  ∃ k, φ.HasModelOfSize k

/-- Existence of an asymmetric finite loopless model of size `k > 0` on `Fin k`. -/
@[expose] def Pres2Formula.HasAsymmetricModelOfSize {V : RelVocab}
    (φ : Pres2Formula V) (k : ℕ) : Prop :=
  0 < k ∧ ∃ G : FinStructure V (Fin k), G.IsAsymmetric ∧ φ.SatisfiesSentence G

/-- Existence of an asymmetric nonempty finite loopless model. -/
@[expose] def Pres2Formula.HasAsymmetricModel {V : RelVocab} (φ : Pres2Formula V) : Prop :=
  ∃ k, φ.HasAsymmetricModelOfSize k

/-- The finite spectrum of `φ`: the set of cardinalities of its finite loopless models. -/
@[expose] def Pres2Formula.spectrum {V : RelVocab} (φ : Pres2Formula V) : Set ℕ :=
  {k | φ.HasModelOfSize k}

theorem Pres2Formula.mem_spectrum_iff {V : RelVocab} (φ : Pres2Formula V) (k : ℕ) :
    k ∈ φ.spectrum ↔ φ.HasModelOfSize k := Iff.rfl

section SatisfiesSimp

variable {V : RelVocab} {α : Type u} [Fintype α] [DecidableEq α]
variable (G : FinStructure V α) (env : Var2 → α)

@[simp] theorem Pres2Formula.satisfies_unary (u : Fin V.numUnary) (v : Var2) :
    (Pres2Formula.unary u v).Satisfies G env ↔ G.unary u (env v) = true := by
  simp [Pres2Formula.Satisfies, Pres2Formula.evalBool]

@[simp] theorem Pres2Formula.satisfies_binary (r : Fin V.numBinary) (v₁ v₂ : Var2) :
    (Pres2Formula.binary r v₁ v₂).Satisfies G env ↔ G.binary r (env v₁) (env v₂) = true := by
  simp [Pres2Formula.Satisfies, Pres2Formula.evalBool]

@[simp] theorem Pres2Formula.satisfies_eq (v₁ v₂ : Var2) :
    (Pres2Formula.eq v₁ v₂).Satisfies G env ↔ env v₁ = env v₂ := by
  simp [Pres2Formula.Satisfies, Pres2Formula.evalBool]

@[simp] theorem Pres2Formula.satisfies_neg (φ : Pres2Formula V) :
    (Pres2Formula.neg φ).Satisfies G env ↔ ¬φ.Satisfies G env := by
  simp [Pres2Formula.Satisfies, Pres2Formula.evalBool]

@[simp] theorem Pres2Formula.satisfies_and (φ ψ : Pres2Formula V) :
    (Pres2Formula.and φ ψ).Satisfies G env ↔ φ.Satisfies G env ∧ ψ.Satisfies G env := by
  simp [Pres2Formula.Satisfies, Pres2Formula.evalBool]

@[simp] theorem Pres2Formula.satisfies_top :
    (Pres2Formula.top (V := V)).Satisfies G env := by
  simp [Pres2Formula.top]

@[simp] theorem Pres2Formula.satisfies_bot :
    ¬(Pres2Formula.bot (V := V)).Satisfies G env := by
  simp [Pres2Formula.bot]

@[simp] theorem Pres2Formula.satisfies_or (φ ψ : Pres2Formula V) :
    (φ.or ψ).Satisfies G env ↔ φ.Satisfies G env ∨ ψ.Satisfies G env := by
  simp [Pres2Formula.or, not_and, Classical.or_iff_not_imp_left]

@[simp] theorem Pres2Formula.satisfies_imp (φ ψ : Pres2Formula V) :
    (φ.imp ψ).Satisfies G env ↔ (φ.Satisfies G env → ψ.Satisfies G env) := by
  simp [Pres2Formula.imp, imp_iff_not_or]

@[simp] theorem Pres2Formula.satisfies_iff (φ ψ : Pres2Formula V) :
    (φ.iff ψ).Satisfies G env ↔ (φ.Satisfies G env ↔ ψ.Satisfies G env) := by
  simp [Pres2Formula.iff, iff_iff_implies_and_implies]

@[simp] theorem Pres2Formula.satisfies_existsVar (v : Var2) (φ : Pres2Formula V) :
    (Pres2Formula.existsVar v φ).Satisfies G env ↔
      ∃ a : α, φ.Satisfies G (Function.update env v a) := by
  simp [Pres2Formula.Satisfies, Pres2Formula.evalBool]

@[simp] theorem Pres2Formula.satisfies_forallVar (v : Var2) (φ : Pres2Formula V) :
    (Pres2Formula.forallVar v φ).Satisfies G env ↔
      ∀ a : α, φ.Satisfies G (Function.update env v a) := by
  simp [Pres2Formula.forallVar]

@[simp] theorem Pres2Formula.satisfies_guardedExists (bv : Var2) (g : BinGuard V)
    (φ : Pres2Formula V) :
    (Pres2Formula.guardedExists bv g φ).Satisfies G env ↔
      ∃ a : α, g.eval G (env bv.swap) a = true ∧
        φ.Satisfies G (Function.update env bv a) := by
  simp [Pres2Formula.Satisfies, Pres2Formula.evalBool]

@[simp] theorem Pres2Formula.satisfies_guardedForall (bv : Var2) (g : BinGuard V)
    (φ : Pres2Formula V) :
    (Pres2Formula.guardedForall bv g φ).Satisfies G env ↔
      ∀ a : α, g.eval G (env bv.swap) a = true →
        φ.Satisfies G (Function.update env bv a) := by
  simp [Pres2Formula.guardedForall]

@[simp] theorem Pres2Formula.satisfies_presQuant (fv : Var2)
    (localTerms : List (ℤ × BinGuard V × Pres2Formula V))
    (globalTerms : List (ℤ × Var2 × Pres2Formula V)) (cmp : ArithCmp) (rhs : ℤ) :
    (Pres2Formula.presQuant fv localTerms globalTerms cmp rhs).Satisfies G env ↔
      cmp.eval (Pres2Formula.evalLocalSum G env fv localTerms +
        Pres2Formula.evalGlobalSum G globalTerms) rhs := by
  simp [Pres2Formula.Satisfies, Pres2Formula.evalBool]

end SatisfiesSimp

private lemma update_comp_equiv {α : Type u} {β : Type v} (e : α ≃ β)
    (env : Var2 → α) (v : Var2) (a : α) :
    Function.update (e ∘ env) v (e a) = e ∘ Function.update env v a := by
  funext w
  by_cases h : w = v
  · subst h; simp
  · simp [h]

private lemma card_filter_equiv {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ a, q (e a) ↔ p a) :
    (Finset.univ.filter q).card = (Finset.univ.filter p).card := by
  refine Finset.card_bij (fun b _ ↦ e.symm b) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact (h (e.symm b)).mp (by simpa using hb)
  · intro b₁ _ b₂ _ heq
    exact e.symm.injective heq
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ⟨e a, by simp [(h a).mpr ha], by simp⟩

mutual
  /-- Boolean semantics of `Pres2Formula` is invariant under structure isomorphisms. -/
  theorem Pres2Formula.evalBool_mapEquiv {V : RelVocab} {α : Type u} {β : Type v}
      [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (G : FinStructure V α) (e : α ≃ β) (env : Var2 → α) :
      ∀ φ : Pres2Formula V, φ.evalBool (G.mapEquiv e) (e ∘ env) = φ.evalBool G env
    | .unary u v => by simp [Pres2Formula.evalBool]
    | .binary r v₁ v₂ => by simp [Pres2Formula.evalBool]
    | .eq v₁ v₂ => by simp [Pres2Formula.evalBool]
    | .neg φ => by simp [Pres2Formula.evalBool, Pres2Formula.evalBool_mapEquiv G e env φ]
    | .and φ ψ => by
      simp [Pres2Formula.evalBool, Pres2Formula.evalBool_mapEquiv G e env φ,
        Pres2Formula.evalBool_mapEquiv G e env ψ]
    | .existsVar v φ => by
      simp only [Pres2Formula.evalBool, decide_eq_decide]
      constructor
      · rintro ⟨b, hb⟩
        refine ⟨e.symm b, ?_⟩
        rw [← Pres2Formula.evalBool_mapEquiv G e (Function.update env v (e.symm b)) φ]
        simpa [← update_comp_equiv] using hb
      · rintro ⟨a, ha⟩
        refine ⟨e a, ?_⟩
        rw [update_comp_equiv, Pres2Formula.evalBool_mapEquiv G e _ φ]
        exact ha
    | .guardedExists bv g φ => by
      simp only [Pres2Formula.evalBool, decide_eq_decide]
      constructor
      · rintro ⟨b, hg, hb⟩
        refine ⟨e.symm b, ?_, ?_⟩
        · rw [← BinGuard.eval_mapEquiv g G e (env bv.swap) (e.symm b)]
          simpa using hg
        · rw [← Pres2Formula.evalBool_mapEquiv G e (Function.update env bv (e.symm b)) φ]
          simpa [← update_comp_equiv] using hb
      · rintro ⟨a, hg, ha⟩
        refine ⟨e a, ?_, ?_⟩
        · simpa [BinGuard.eval_mapEquiv] using hg
        · rw [update_comp_equiv, Pres2Formula.evalBool_mapEquiv G e _ φ]
          exact ha
    | .presQuant fv localTerms globalTerms cmp rhs => by
      simp only [Pres2Formula.evalBool]
      rw [Pres2Formula.evalLocalSum_mapEquiv G e env fv localTerms,
        Pres2Formula.evalGlobalSum_mapEquiv G e globalTerms]

  /-- Weighted local neighbor sums are invariant under structure isomorphisms. -/
  theorem Pres2Formula.evalLocalSum_mapEquiv {V : RelVocab} {α : Type u} {β : Type v}
      [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (G : FinStructure V α) (e : α ≃ β) (env : Var2 → α) (fv : Var2) :
      ∀ terms : List (ℤ × BinGuard V × Pres2Formula V),
        Pres2Formula.evalLocalSum (G.mapEquiv e) (e ∘ env) fv terms =
          Pres2Formula.evalLocalSum G env fv terms
    | [] => by simp
    | (c, g, ψ) :: rest => by
      simp only [Pres2Formula.evalLocalSum]
      have hcard := card_filter_equiv e
        (fun a ↦ g.eval G (env fv) a = true ∧
          ψ.evalBool G (Function.update env fv.swap a) = true)
        (fun b ↦ g.eval (G.mapEquiv e) ((e ∘ env) fv) b = true ∧
          ψ.evalBool (G.mapEquiv e) (Function.update (e ∘ env) fv.swap b) = true)
        (fun a ↦ by
          simp only [Function.comp_apply, BinGuard.eval_mapEquiv, update_comp_equiv,
            Pres2Formula.evalBool_mapEquiv G e _ ψ])
      rw [hcard, Pres2Formula.evalLocalSum_mapEquiv G e env fv rest]

  /-- Weighted global cardinality sums are invariant under structure isomorphisms. -/
  theorem Pres2Formula.evalGlobalSum_mapEquiv {V : RelVocab} {α : Type u} {β : Type v}
      [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (G : FinStructure V α) (e : α ≃ β) :
      ∀ terms : List (ℤ × Var2 × Pres2Formula V),
        Pres2Formula.evalGlobalSum (G.mapEquiv e) terms =
          Pres2Formula.evalGlobalSum G terms
    | [] => by simp
    | (c, _, ψ) :: rest => by
      simp only [Pres2Formula.evalGlobalSum]
      have hcard := card_filter_equiv e
        (fun a ↦ ψ.evalBool G (fun _ ↦ a) = true)
        (fun b ↦ ψ.evalBool (G.mapEquiv e) (fun _ ↦ b) = true)
        (fun a ↦ by
          have hcomp : (fun _ : Var2 ↦ e a) = e ∘ (fun _ : Var2 ↦ a) := rfl
          rw [hcomp, Pres2Formula.evalBool_mapEquiv G e (fun _ ↦ a) ψ])
      rw [hcard, Pres2Formula.evalGlobalSum_mapEquiv G e rest]
end

/-- Satisfaction of a `Pres2Formula` is invariant under structure isomorphisms. -/
theorem Pres2Formula.satisfies_mapEquiv {V : RelVocab} {α : Type u} {β : Type v}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (G : FinStructure V α) (e : α ≃ β) (env : Var2 → α) (φ : Pres2Formula V) :
    φ.Satisfies (G.mapEquiv e) (e ∘ env) ↔ φ.Satisfies G env := by
  simp [Pres2Formula.Satisfies, Pres2Formula.evalBool_mapEquiv]

/-- Sentence satisfaction is invariant under structure isomorphisms. -/
theorem Pres2Formula.satisfiesSentence_mapEquiv {V : RelVocab} {α : Type u} {β : Type v}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (G : FinStructure V α) (e : α ≃ β) (φ : Pres2Formula V) :
    φ.SatisfiesSentence (G.mapEquiv e) ↔ φ.SatisfiesSentence G := by
  constructor
  · intro h env
    exact (φ.satisfies_mapEquiv G e env).mp (h (e ∘ env))
  · intro h env
    have hcomp : env = e ∘ (e.symm ∘ env) := by funext v; simp
    rw [hcomp]
    exact (φ.satisfies_mapEquiv G e (e.symm ∘ env)).mpr (h (e.symm ∘ env))

private lemma update_eq_of_swap_eq {α : Type u} {env₁ env₂ : Var2 → α} {v : Var2}
    (h : env₁ v.swap = env₂ v.swap) (a : α) :
    Function.update env₁ v a = Function.update env₂ v a := by
  funext w
  by_cases hw : w = v
  · subst hw; simp
  · have hw' : w = v.swap := by cases v <;> cases w <;> simp_all
    subst hw'
    simp [hw, h]

private lemma evalLocalSum_congr_fv {V : RelVocab} {α : Type u} [Fintype α] [DecidableEq α]
    (G : FinStructure V α) {env₁ env₂ : Var2 → α} {fv : Var2}
    (h : env₁ fv = env₂ fv) :
    ∀ terms : List (ℤ × BinGuard V × Pres2Formula V),
      Pres2Formula.evalLocalSum G env₁ fv terms = Pres2Formula.evalLocalSum G env₂ fv terms
  | [] => by simp
  | (c, g, ψ) :: rest => by
    simp only [Pres2Formula.evalLocalSum, h]
    have hupd : ∀ b : α,
        Function.update env₁ fv.swap b = Function.update env₂ fv.swap b :=
      fun b ↦ update_eq_of_swap_eq (by simpa using h) b
    simp_rw [hupd]
    rw [evalLocalSum_congr_fv G h rest]

/-- The truth value of a `Pres2Formula` depends only on the assignment to its free variables. -/
theorem Pres2Formula.evalBool_congr_freeVars {V : RelVocab} {α : Type u}
    [Fintype α] [DecidableEq α] (G : FinStructure V α) {env₁ env₂ : Var2 → α} :
    ∀ {φ : Pres2Formula V}, (∀ v ∈ φ.freeVars, env₁ v = env₂ v) →
      φ.evalBool G env₁ = φ.evalBool G env₂
  | .unary u v, h => by
    simp [Pres2Formula.evalBool, h v (by simp [Pres2Formula.freeVars])]
  | .binary r v₁ v₂, h => by
    simp [Pres2Formula.evalBool,
      h v₁ (by simp [Pres2Formula.freeVars]), h v₂ (by simp [Pres2Formula.freeVars])]
  | .eq v₁ v₂, h => by
    simp [Pres2Formula.evalBool,
      h v₁ (by simp [Pres2Formula.freeVars]), h v₂ (by simp [Pres2Formula.freeVars])]
  | .neg φ, h => by
    simp [Pres2Formula.evalBool, Pres2Formula.evalBool_congr_freeVars G (φ := φ) h]
  | .and φ ψ, h => by
    have h₁ : ∀ v ∈ φ.freeVars, env₁ v = env₂ v :=
      fun v hv ↦ h v (Finset.mem_union_left _ hv)
    have h₂ : ∀ v ∈ ψ.freeVars, env₁ v = env₂ v :=
      fun v hv ↦ h v (Finset.mem_union_right _ hv)
    simp [Pres2Formula.evalBool,
      Pres2Formula.evalBool_congr_freeVars G h₁, Pres2Formula.evalBool_congr_freeVars G h₂]
  | .existsVar v φ, h => by
    simp only [Pres2Formula.evalBool, decide_eq_decide]
    have hstep : ∀ a : α,
        φ.evalBool G (Function.update env₁ v a) = φ.evalBool G (Function.update env₂ v a) := by
      intro a
      apply Pres2Formula.evalBool_congr_freeVars G
      intro w hw
      by_cases hwv : w = v
      · subst hwv; simp
      · simp [hwv, h w (Finset.mem_erase.mpr ⟨hwv, hw⟩)]
    simp_rw [hstep]
  | .guardedExists bv g φ, h => by
    have hsw : env₁ bv.swap = env₂ bv.swap := h bv.swap (by simp [Pres2Formula.freeVars])
    simp only [Pres2Formula.evalBool, hsw]
    simp_rw [update_eq_of_swap_eq hsw]
  | .presQuant fv localTerms globalTerms cmp rhs, h => by
    have hfv : env₁ fv = env₂ fv := h fv (by simp [Pres2Formula.freeVars])
    simp only [Pres2Formula.evalBool, evalLocalSum_congr_fv G hfv localTerms]

/-- Any finite nonempty structure satisfying `φ` yields a canonical model on `Fin (card α)`. -/
theorem Pres2Formula.hasModelOfSize_of_finStructure {V : RelVocab} {α : Type u}
    [Fintype α] [DecidableEq α] [Nonempty α] {G : FinStructure V α} {φ : Pres2Formula V}
    (h : φ.SatisfiesSentence G) : φ.HasModelOfSize (Fintype.card α) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  exact ⟨Fintype.card_pos, G.mapEquiv e, (φ.satisfiesSentence_mapEquiv G e).mpr h⟩

/-- Any finite nonempty asymmetric structure satisfying `φ` yields an asymmetric canonical model
on `Fin (card α)`. -/
theorem Pres2Formula.hasAsymmetricModelOfSize_of_finStructure {V : RelVocab} {α : Type u}
    [Fintype α] [DecidableEq α] [Nonempty α] {G : FinStructure V α} {φ : Pres2Formula V}
    (hasym : G.IsAsymmetric) (h : φ.SatisfiesSentence G) :
    φ.HasAsymmetricModelOfSize (Fintype.card α) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  exact ⟨Fintype.card_pos, G.mapEquiv e, (G.isAsymmetric_mapEquiv_iff e).mpr hasym,
    (φ.satisfiesSentence_mapEquiv G e).mpr h⟩

/-! ### 4. Global Cardinality Constraints (`GCC`) and Normal Form `GP2` -/

/-- An atomic global cardinality constraint `∑ cᵢ · |Uᵢ| ≤ rhs`. -/
structure AtomicGCC (V : RelVocab) where
  /-- Weighted unary relation terms `(cᵢ, uᵢ)`. -/
  terms : List (ℤ × Fin V.numUnary)
  /-- Right-hand side integer bound. -/
  rhs : ℤ
  deriving DecidableEq, Repr

/-- Evaluates the weighted cardinality sum `∑ cᵢ · |Uᵢ|` of an atomic GCC in `G`. -/
@[expose] def AtomicGCC.evalSum {V : RelVocab} {α : Type u} [Fintype α]
    (G : FinStructure V α) (a : AtomicGCC V) : ℤ :=
  (a.terms.map fun p ↦
    p.1 * ((Finset.univ.filter fun x : α ↦ G.unary p.2 x = true).card : ℤ)).sum

/-- Boolean combinations of atomic global cardinality constraints. -/
inductive GCC (V : RelVocab) : Type
  /-- Atomic cardinality inequality. -/
  | atom (a : AtomicGCC V)
  /-- Logical truth. -/
  | top
  /-- Boolean negation. -/
  | neg (g : GCC V)
  /-- Boolean conjunction. -/
  | and (g₁ g₂ : GCC V)
  deriving DecidableEq, Repr

/-- Falsity in `GCC`. -/
@[expose] def GCC.bot {V : RelVocab} : GCC V := .neg .top

/-- Disjunction in `GCC`. -/
@[expose] def GCC.or {V : RelVocab} (g₁ g₂ : GCC V) : GCC V := .neg (.and (.neg g₁) (.neg g₂))

/-- Implication in `GCC`. -/
@[expose] def GCC.imp {V : RelVocab} (g₁ g₂ : GCC V) : GCC V := .or (.neg g₁) g₂

/-- Biconditional in `GCC`. -/
@[expose] def GCC.iff {V : RelVocab} (g₁ g₂ : GCC V) : GCC V := .and (.imp g₁ g₂) (.imp g₂ g₁)

theorem GCC.bot_def {V : RelVocab} : (GCC.bot : GCC V) = .neg .top := by rfl

theorem GCC.or_def {V : RelVocab} (g₁ g₂ : GCC V) :
    g₁.or g₂ = .neg (.and (.neg g₁) (.neg g₂)) := by rfl

theorem GCC.imp_def {V : RelVocab} (g₁ g₂ : GCC V) : g₁.imp g₂ = .or (.neg g₁) g₂ := by rfl

theorem GCC.iff_def {V : RelVocab} (g₁ g₂ : GCC V) :
    g₁.iff g₂ = .and (.imp g₁ g₂) (.imp g₂ g₁) := by rfl

/-- Computable Boolean evaluation of a global cardinality constraint `g` in `G`. -/
@[expose] def GCC.evalBool {V : RelVocab} {α : Type u} [Fintype α]
    (G : FinStructure V α) : GCC V → Bool
  | .atom a => decide (a.evalSum G ≤ a.rhs)
  | .top => true
  | .neg g => !(g.evalBool G)
  | .and g₁ g₂ => g₁.evalBool G && g₂.evalBool G

/-- Satisfaction of a global cardinality constraint `g` in `G`. -/
@[expose] def GCC.Satisfies {V : RelVocab} {α : Type u} [Fintype α]
    (G : FinStructure V α) (g : GCC V) : Prop :=
  g.evalBool G = true

@[simp] theorem GCC.satisfies_atom {V : RelVocab} {α : Type u} [Fintype α]
    (G : FinStructure V α) (a : AtomicGCC V) :
    (GCC.atom a).Satisfies G ↔ a.evalSum G ≤ a.rhs := by
  simp [GCC.Satisfies, GCC.evalBool]

@[simp] theorem GCC.satisfies_top {V : RelVocab} {α : Type u} [Fintype α] (G : FinStructure V α) :
    (GCC.top (V := V)).Satisfies G := by
  simp [GCC.Satisfies, GCC.evalBool]

@[simp] theorem GCC.satisfies_bot {V : RelVocab} {α : Type u} [Fintype α] (G : FinStructure V α) :
    ¬(GCC.bot (V := V)).Satisfies G := by
  simp [GCC.bot, GCC.Satisfies, GCC.evalBool]

@[simp] theorem GCC.satisfies_neg {V : RelVocab} {α : Type u} [Fintype α]
    (G : FinStructure V α) (g : GCC V) :
    (GCC.neg g).Satisfies G ↔ ¬g.Satisfies G := by
  simp [GCC.Satisfies, GCC.evalBool]

@[simp] theorem GCC.satisfies_and {V : RelVocab} {α : Type u} [Fintype α]
    (G : FinStructure V α) (g₁ g₂ : GCC V) :
    (GCC.and g₁ g₂).Satisfies G ↔ g₁.Satisfies G ∧ g₂.Satisfies G := by
  simp [GCC.Satisfies, GCC.evalBool]

@[simp] theorem GCC.satisfies_or {V : RelVocab} {α : Type u} [Fintype α]
    (G : FinStructure V α) (g₁ g₂ : GCC V) :
    (g₁.or g₂).Satisfies G ↔ g₁.Satisfies G ∨ g₂.Satisfies G := by
  simp [GCC.or, not_and, Classical.or_iff_not_imp_left]

@[simp] theorem GCC.satisfies_imp {V : RelVocab} {α : Type u} [Fintype α]
    (G : FinStructure V α) (g₁ g₂ : GCC V) :
    (g₁.imp g₂).Satisfies G ↔ (g₁.Satisfies G → g₂.Satisfies G) := by
  simp [GCC.imp, imp_iff_not_or]

@[simp] theorem GCC.satisfies_iff {V : RelVocab} {α : Type u} [Fintype α]
    (G : FinStructure V α) (g₁ g₂ : GCC V) :
    (g₁.iff g₂).Satisfies G ↔ (g₁.Satisfies G ↔ g₂.Satisfies G) := by
  simp [GCC.iff, iff_iff_implies_and_implies]

private lemma atomicGCC_evalSum_mapEquiv {V : RelVocab} {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] (G : FinStructure V α) (e : α ≃ β) (a : AtomicGCC V) :
    a.evalSum (G.mapEquiv e) = a.evalSum G := by
  simp only [AtomicGCC.evalSum]
  congr 1
  apply List.map_congr_left
  intro p _
  congr 2
  exact card_filter_equiv e
    (fun x ↦ G.unary p.2 x = true) (fun b ↦ (G.mapEquiv e).unary p.2 b = true)
    (fun x ↦ by simp)

/-- Satisfaction of a global cardinality constraint is invariant under structure isomorphisms. -/
theorem GCC.satisfies_mapEquiv {V : RelVocab} {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] (G : FinStructure V α) (e : α ≃ β) :
    ∀ g : GCC V, g.Satisfies (G.mapEquiv e) ↔ g.Satisfies G
  | .atom a => by simp [atomicGCC_evalSum_mapEquiv]
  | .top => by simp
  | .neg g => by simp [GCC.satisfies_mapEquiv G e g]
  | .and g₁ g₂ => by simp [GCC.satisfies_mapEquiv G e g₁, GCC.satisfies_mapEquiv G e g₂]

/-- Normal form for a $\mathrm{GP}^2$ sentence consisting of a unary quantifier-free universal
part, guarded universal binary rules `r(x, y) → ψ(x, y)`, and local degree counting rules
`u(x) → ∑ cᵢ · deg_{rᵢ}(x) ≤ rhs`. -/
structure NormalFormGP2 (V : RelVocab) where
  /-- Quantifier-free unary formula enforced at every vertex. -/
  qfPart : Pres2Formula V
  /-- Proof that `qfPart` is quantifier-free. -/
  qfPart_qf : qfPart.IsQuantifierFree
  /-- Proof that `qfPart` has at most `x` free. -/
  qfPart_vars : qfPart.freeVars ⊆ {Var2.x}
  /-- Guarded universal clauses `(r, ψ)` enforcing `∀ x y, r(x, y) → ψ(x, y)`. -/
  guardedRules : List (Fin V.numBinary × Pres2Formula V)
  /-- Proof that every guarded rule body is quantifier-free. -/
  guardedRules_qf : ∀ p ∈ guardedRules, p.2.IsQuantifierFree
  /-- Local Presburger counting rules `(u, terms, rhs)` enforcing
  `∀ x, u(x) → ∑ (c, r) ∈ terms, c · #{y | r(x, y)} ≤ rhs`. -/
  countingRules : List (Fin V.numUnary × List (ℤ × Fin V.numBinary) × ℤ)

/-- Evaluates the weighted outgoing-degree sum `∑ (c, r) ∈ terms, c · #{w | r(v, w)}` at `v`. -/
@[expose] def NormalFormGP2.evalCountSum {V : RelVocab} {α : Type u} [Fintype α]
    (G : FinStructure V α) (v : α) (terms : List (ℤ × Fin V.numBinary)) : ℤ :=
  (terms.map fun p ↦
    p.1 * ((Finset.univ.filter fun w : α ↦ G.binary p.2 v w = true).card : ℤ)).sum

/-- Pointwise satisfaction of the universal body of a normal-form $\mathrm{GP}^2$ sentence at a
vertex `v`. -/
@[expose] def NormalFormGP2.SatisfiesAt {V : RelVocab} {α : Type u} [Fintype α] [DecidableEq α]
    (nf : NormalFormGP2 V) (G : FinStructure V α) (v : α) : Prop :=
  nf.qfPart.SatisfiesAt G v ∧
  (∀ p ∈ nf.guardedRules, ∀ w : α, G.binary p.1 v w = true →
    p.2.Satisfies G (fun | .x => v | .y => w)) ∧
  (∀ rule ∈ nf.countingRules, G.unary rule.1 v = true →
    NormalFormGP2.evalCountSum G v rule.2.1 ≤ rule.2.2)

/-- Global satisfaction of a normal-form $\mathrm{GP}^2$ sentence in a finite structure `G`. -/
@[expose] def NormalFormGP2.Satisfies {V : RelVocab} {α : Type u} [Fintype α] [DecidableEq α]
    (nf : NormalFormGP2 V) (G : FinStructure V α) : Prop :=
  ∀ v : α, nf.SatisfiesAt G v

/-- Evaluates a quantifier-free `Pres2Formula` on a 1-type `π` (with both variables interpreted at
the same element of a loopless structure). -/
@[expose] def OneType.evalQF {V : RelVocab} (π : OneType V) : Pres2Formula V → Bool
  | .unary u _ => π u
  | .binary _ _ _ => false
  | .eq _ _ => true
  | .neg φ => !(π.evalQF φ)
  | .and φ ψ => π.evalQF φ && π.evalQF ψ
  | .existsVar _ _ => false
  | .guardedExists _ _ _ => false
  | .presQuant _ _ _ _ _ => false

/-- Evaluates a quantifier-free `Pres2Formula` on a pair of distinct elements with 1-types `π₁`,
`π₂` and 2-type `η` (`x` mapped to the first element, `y` to the second). -/
@[expose] def TwoType.evalQF {V : RelVocab} (π₁ : OneType V) (η : TwoType V) (π₂ : OneType V) :
    Pres2Formula V → Bool
  | .unary u .x => π₁ u
  | .unary u .y => π₂ u
  | .binary _ .x .x => false
  | .binary _ .y .y => false
  | .binary r .x .y => η.1 r
  | .binary r .y .x => η.2 r
  | .eq v₁ v₂ => decide (v₁ = v₂)
  | .neg φ => !(TwoType.evalQF π₁ η π₂ φ)
  | .and φ ψ => TwoType.evalQF π₁ η π₂ φ && TwoType.evalQF π₁ η π₂ ψ
  | .existsVar _ _ => false
  | .guardedExists _ _ _ => false
  | .presQuant _ _ _ _ _ => false

/-- Evaluating a quantifier-free formula on `G.oneTypeOf v` agrees with `evalBool` at `v`. -/
theorem oneType_evalQF_eq_evalBool {V : RelVocab} {α : Type u} [Fintype α] [DecidableEq α]
    (G : FinStructure V α) (v : α) :
    ∀ {φ : Pres2Formula V}, φ.IsQuantifierFree →
      (G.oneTypeOf v).evalQF φ = φ.evalBool G (fun _ ↦ v)
  | .unary u w, _ => by simp [OneType.evalQF, Pres2Formula.evalBool]
  | .binary r w₁ w₂, _ => by simp [OneType.evalQF, Pres2Formula.evalBool, G.loopless]
  | .eq w₁ w₂, _ => by simp [OneType.evalQF, Pres2Formula.evalBool]
  | .neg φ, h => by
    simp [OneType.evalQF, Pres2Formula.evalBool, oneType_evalQF_eq_evalBool G v (φ := φ) h]
  | .and φ ψ, ⟨h₁, h₂⟩ => by
    simp [OneType.evalQF, Pres2Formula.evalBool,
      oneType_evalQF_eq_evalBool G v h₁, oneType_evalQF_eq_evalBool G v h₂]
  | .existsVar _ _, h => False.elim h
  | .guardedExists _ _ _, h => False.elim h
  | .presQuant _ _ _ _ _, h => False.elim h

/-- Evaluating a quantifier-free formula on `(oneTypeOf u, twoTypeOf u v, oneTypeOf v)` for
distinct `u ≠ v` agrees with `evalBool` under `x ↦ u, y ↦ v`. -/
theorem twoType_evalQF_eq_evalBool {V : RelVocab} {α : Type u} [Fintype α] [DecidableEq α]
    (G : FinStructure V α) {u v : α} (huv : u ≠ v) :
    ∀ {φ : Pres2Formula V}, φ.IsQuantifierFree →
      TwoType.evalQF (G.oneTypeOf u) (G.twoTypeOf u v) (G.oneTypeOf v) φ =
        φ.evalBool G (fun | .x => u | .y => v)
  | .unary _ .x, _ => by simp [TwoType.evalQF, Pres2Formula.evalBool]
  | .unary _ .y, _ => by simp [TwoType.evalQF, Pres2Formula.evalBool]
  | .binary _ .x .x, _ => by simp [TwoType.evalQF, Pres2Formula.evalBool, G.loopless]
  | .binary _ .y .y, _ => by simp [TwoType.evalQF, Pres2Formula.evalBool, G.loopless]
  | .binary _ .x .y, _ => by simp [TwoType.evalQF, Pres2Formula.evalBool]
  | .binary _ .y .x, _ => by simp [TwoType.evalQF, Pres2Formula.evalBool]
  | .eq v₁ v₂, _ => by
    cases v₁ <;> cases v₂ <;> simp [TwoType.evalQF, Pres2Formula.evalBool, huv, huv.symm]
  | .neg φ, h => by
    simp [TwoType.evalQF, Pres2Formula.evalBool, twoType_evalQF_eq_evalBool G huv (φ := φ) h]
  | .and φ ψ, ⟨h₁, h₂⟩ => by
    simp [TwoType.evalQF, Pres2Formula.evalBool,
      twoType_evalQF_eq_evalBool G huv h₁, twoType_evalQF_eq_evalBool G huv h₂]
  | .existsVar _ _, h => False.elim h
  | .guardedExists _ _ _, h => False.elim h
  | .presQuant _ _ _ _ _, h => False.elim h

/-- A 1-type `π` conforms to `nf` if it satisfies the quantifier-free universal part `nf.qfPart`. -/
@[expose] def NormalFormGP2.IsConformantOneType {V : RelVocab} (nf : NormalFormGP2 V)
    (π : OneType V) : Prop :=
  π.evalQF nf.qfPart = true

/-- Decidability of `NormalFormGP2.IsConformantOneType`. -/
instance NormalFormGP2.instDecidableIsConformantOneType {V : RelVocab}
    (nf : NormalFormGP2 V) (π : OneType V) : Decidable (nf.IsConformantOneType π) :=
  inferInstanceAs (Decidable (π.evalQF nf.qfPart = true))

/-- The finite set of all 1-types conforming to `nf`. -/
@[expose] def NormalFormGP2.conformantOneTypes {V : RelVocab} (nf : NormalFormGP2 V) :
    Finset (OneType V) :=
  Finset.univ.filter (nf.IsConformantOneType ·)

@[simp] theorem NormalFormGP2.mem_conformantOneTypes {V : RelVocab} (nf : NormalFormGP2 V)
    (π : OneType V) : π ∈ nf.conformantOneTypes ↔ nf.IsConformantOneType π := by
  simp [NormalFormGP2.conformantOneTypes]

/-- A 2-type `η` conforms to `nf` between 1-types `π₁` and `π₂` if `η` is asymmetric and both
`(π₁, η, π₂)` and `(π₂, η.dual, π₁)` satisfy every guarded rule in `nf.guardedRules`. -/
@[expose] def NormalFormGP2.IsConformantTwoType {V : RelVocab} (nf : NormalFormGP2 V)
    (π₁ π₂ : OneType V) (η : TwoType V) : Prop :=
  η.IsAsymmetric ∧
  (∀ p ∈ nf.guardedRules, η.1 p.1 = true → TwoType.evalQF π₁ η π₂ p.2 = true) ∧
  (∀ p ∈ nf.guardedRules, η.2 p.1 = true → TwoType.evalQF π₂ η.dual π₁ p.2 = true)

/-- Decidability of `NormalFormGP2.IsConformantTwoType`. -/
instance NormalFormGP2.instDecidableIsConformantTwoType {V : RelVocab}
    (nf : NormalFormGP2 V) (π₁ π₂ : OneType V) (η : TwoType V) :
    Decidable (nf.IsConformantTwoType π₁ π₂ η) :=
  inferInstanceAs (Decidable (η.IsAsymmetric ∧
    (∀ p ∈ nf.guardedRules, η.1 p.1 = true → TwoType.evalQF π₁ η π₂ p.2 = true) ∧
    (∀ p ∈ nf.guardedRules, η.2 p.1 = true → TwoType.evalQF π₂ η.dual π₁ p.2 = true)))

/-- The finite set of all 2-types conforming to `nf` between 1-types `π₁` and `π₂`. -/
@[expose] def NormalFormGP2.conformantTwoTypes {V : RelVocab} (nf : NormalFormGP2 V)
    (π₁ π₂ : OneType V) : Finset (TwoType V) :=
  Finset.univ.filter (nf.IsConformantTwoType π₁ π₂ ·)

@[simp] theorem NormalFormGP2.mem_conformantTwoTypes {V : RelVocab} (nf : NormalFormGP2 V)
    (π₁ π₂ : OneType V) (η : TwoType V) :
    η ∈ nf.conformantTwoTypes π₁ π₂ ↔ nf.IsConformantTwoType π₁ π₂ η := by
  simp [NormalFormGP2.conformantTwoTypes]

/-- Conformant 2-types are closed under duality with swapped endpoint 1-types. -/
theorem NormalFormGP2.isConformantTwoType_dual_iff {V : RelVocab} (nf : NormalFormGP2 V)
    (π₁ π₂ : OneType V) (η : TwoType V) :
    nf.IsConformantTwoType π₂ π₁ η.dual ↔ nf.IsConformantTwoType π₁ π₂ η := by
  simp only [NormalFormGP2.IsConformantTwoType, TwoType.dual_isAsymmetric_iff,
    TwoType.dual_fst, TwoType.dual_snd, TwoType.dual_dual]
  tauto

/-- In any model of a normal-form $\mathrm{GP}^2$ sentence, every vertex realizes a conformant
1-type. -/
theorem NormalFormGP2.isConformantOneType_of_satisfies {V : RelVocab} {α : Type u}
    [Fintype α] [DecidableEq α] {nf : NormalFormGP2 V} {G : FinStructure V α}
    (hG : nf.Satisfies G) (v : α) : nf.IsConformantOneType (G.oneTypeOf v) := by
  rw [NormalFormGP2.IsConformantOneType, oneType_evalQF_eq_evalBool G v nf.qfPart_qf]
  exact (hG v).1

/-- In any asymmetric model of a normal-form $\mathrm{GP}^2$ sentence, every pair of distinct
vertices with a non-null 2-type realizes a conformant 2-type. -/
theorem NormalFormGP2.isConformantTwoType_of_satisfies {V : RelVocab} {α : Type u}
    [Fintype α] [DecidableEq α] {nf : NormalFormGP2 V} {G : FinStructure V α}
    (hasym : G.IsAsymmetric) (hG : nf.Satisfies G) {u v : α} (huv : u ≠ v)
    (hne : G.twoTypeOf u v ≠ TwoType.null) :
    nf.IsConformantTwoType (G.oneTypeOf u) (G.oneTypeOf v) (G.twoTypeOf u v) := by
  refine ⟨(hasym u v huv).resolve_right hne, ?_, ?_⟩
  · intro p hp hr
    rw [twoType_evalQF_eq_evalBool G huv (nf.guardedRules_qf p hp)]
    exact (hG u).2.1 p hp v hr
  · intro p hp hr
    rw [FinStructure.twoTypeOf_swap,
      twoType_evalQF_eq_evalBool G huv.symm (nf.guardedRules_qf p hp)]
    exact (hG v).2.1 p hp u hr

/-! ### 5. Non-Vacuity Witness -/

/-- A 2-vertex loopless 2-colored directed graph with one red vertex (`0`), one blue vertex (`1`),
and a single directed edge `0 → 1`. -/
@[expose] def exampleColoredGraph : FinStructure (RelVocab.coloredGraph 2) (Fin 2) where
  unary u v := decide (u.val = v.val)
  binary _ u v := decide (u = 0 ∧ v = 1)
  loopless _ x := by fin_cases x <;> rfl

/-- `exampleColoredGraph` is an asymmetric loopless structure. -/
theorem exampleColoredGraph_isAsymmetric : exampleColoredGraph.IsAsymmetric := by
  intro u v huv
  left
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · intro h
    have h0 := congrFun (congrArg Prod.fst h) ⟨0, by simp⟩
    simp [exampleColoredGraph, FinStructure.twoTypeOf, TwoType.dual] at h0
  · intro h
    have h0 := congrFun (congrArg Prod.fst h) ⟨0, by simp⟩
    simp [exampleColoredGraph, FinStructure.twoTypeOf, TwoType.dual] at h0
  · exact absurd rfl huv

/-- A nontrivial $\mathrm{OutGandLP}^2$ (and hence $\mathrm{GandLP}^2$) sentence asserting that
every color-0 vertex has exactly one color-1 out-neighbor, colors 0 and 1 have equal global
cardinality, and at least one color-0 vertex exists. -/
@[expose] def exampleGandLP2Sentence : Pres2Formula (RelVocab.coloredGraph 2) :=
  let c0 : Fin (RelVocab.coloredGraph 2).numUnary := ⟨0, by simp⟩
  let c1 : Fin (RelVocab.coloredGraph 2).numUnary := ⟨1, by simp⟩
  let e0 : Fin (RelVocab.coloredGraph 2).numBinary := ⟨0, by simp⟩
  let redOutOne : Pres2Formula (RelVocab.coloredGraph 2) :=
    .forallVar .x <|
      (Pres2Formula.unary c0 .x).imp <|
        .localPres .x [(1, ⟨e0, .fwd⟩, .unary c1 .y)] .eq 1
  let balancedColors : Pres2Formula (RelVocab.coloredGraph 2) :=
    .forallVar .x <|
      .globalPres .x [(1, .x, .unary c0 .x), (-1, .x, .unary c1 .x)] .eq 0
  let hasRed : Pres2Formula (RelVocab.coloredGraph 2) :=
    .existsVar .x (.unary c0 .x)
  (redOutOne.and balancedColors).and hasRed

/-- `exampleGandLP2Sentence` is a sentence. -/
theorem exampleGandLP2Sentence_isSentence : exampleGandLP2Sentence.IsSentence := by
  rw [Pres2Formula.isSentence_iff]
  simp [exampleGandLP2Sentence, Pres2Formula.forallVar, Pres2Formula.imp, Pres2Formula.or,
    Pres2Formula.localPres, Pres2Formula.globalPres, Pres2Formula.freeVars]

/-- `exampleGandLP2Sentence` belongs to $\mathrm{OutGandLP}^2$. -/
theorem exampleGandLP2Sentence_isOutGandLP2 : exampleGandLP2Sentence.IsOutGandLP2 := by
  simp [exampleGandLP2Sentence, Pres2Formula.IsOutGandLP2, Pres2Formula.forallVar,
    Pres2Formula.imp, Pres2Formula.or, Pres2Formula.localPres, Pres2Formula.globalPres,
    Pres2Formula.freeVars]

/-- `exampleGandLP2Sentence` belongs to $\mathrm{GandLP}^2$. -/
theorem exampleGandLP2Sentence_isGandLP2 : exampleGandLP2Sentence.IsGandLP2 :=
  exampleGandLP2Sentence_isOutGandLP2.isGandLP2

/-- `exampleColoredGraph` satisfies `exampleGandLP2Sentence`, witnessing non-vacuity of
asymmetric finite models for $\mathrm{GandLP}^2$. -/
theorem exampleGandLP2Sentence_hasAsymmetricModel :
    exampleGandLP2Sentence.HasAsymmetricModelOfSize 2 := by
  refine ⟨by decide, exampleColoredGraph, exampleColoredGraph_isAsymmetric, ?_⟩
  intro env
  let c0 : Fin (RelVocab.coloredGraph 2).numUnary := ⟨0, by simp⟩
  let c1 : Fin (RelVocab.coloredGraph 2).numUnary := ⟨1, by simp⟩
  let e0 : Fin (RelVocab.coloredGraph 2).numBinary := ⟨0, by simp⟩
  have h1 : (Pres2Formula.forallVar .x
      ((Pres2Formula.unary c0 .x).imp
        (.localPres .x [(1, ⟨e0, .fwd⟩, .unary c1 .y)] .eq 1))).Satisfies
      exampleColoredGraph env := by
    rw [Pres2Formula.satisfies_forallVar]
    intro a
    rw [Pres2Formula.satisfies_imp, Pres2Formula.satisfies_unary]
    intro ha
    fin_cases a
    · simp only [Pres2Formula.localPres, Pres2Formula.satisfies_presQuant,
        Pres2Formula.evalLocalSum, Pres2Formula.evalGlobalSum, ArithCmp.eval_eq,
        Function.update_self, BinGuard.eval_fwd, Pres2Formula.evalBool, Var2.swap_x]
      decide
    · simp [exampleColoredGraph, c0] at ha
  have h2 : (Pres2Formula.forallVar .x
      (Pres2Formula.globalPres .x
        [(1, .x, .unary c0 .x), (-1, .x, .unary c1 .x)] .eq 0)).Satisfies
      exampleColoredGraph env := by
    rw [Pres2Formula.satisfies_forallVar]
    intro a
    simp only [Pres2Formula.globalPres, Pres2Formula.satisfies_presQuant,
      Pres2Formula.evalLocalSum, Pres2Formula.evalGlobalSum, ArithCmp.eval_eq,
      Pres2Formula.evalBool]
    decide
  have h3 : (Pres2Formula.existsVar .x (.unary c0 .x)).Satisfies
      exampleColoredGraph env := by
    rw [Pres2Formula.satisfies_existsVar]
    exact ⟨0, by simp [exampleColoredGraph, c0]⟩
  simp only [exampleGandLP2Sentence, Pres2Formula.satisfies_and]
  exact ⟨⟨h1, h2⟩, h3⟩

end

end FirstOrder.PresburgerTwoVar
