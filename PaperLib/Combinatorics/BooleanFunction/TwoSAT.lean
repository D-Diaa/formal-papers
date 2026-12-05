module

public import PaperLib.Combinatorics.Digraph.AntiAut
public import Mathlib.Order.Extension.Linear

/-!
# Two-Satisfiability, Implication Digraphs, and Krom Median Closure

This module develops propositional two-conjunctive normal form ($2$-CNF / Krom) formulas over an
arbitrary variable type `V` (with no finiteness assumptions required unless stated explicitly),
their contrapositive implication digraphs on signed literals, the Aspvall–Plass–Tarjan
satisfiability characterization, and Krom–Schaefer ternary median closure:

1. **Signed literals (`TwoSAT.SignedLit`)**:
   signed literals `⟨var, polarity⟩` over `V`, positive and negative literal constructors
   `SignedLit.pos` and `SignedLit.neg`, product equivalence `SignedLit.equivProd` with finite
   cardinality `TwoSAT.card_signedLit` ($2|V|$), fixed-point-free polarity involution
   `SignedLit.flip` and `SignedLit.flipEquiv`, and truth-assignment evaluation `SignedLit.eval`.
2. **Binary clauses (`TwoSAT.Clause`) and material-implication duality**:
   ordered $2$-clauses `⟨fst, snd⟩` with product equivalence `Clause.equivProd` and finite
   cardinality `TwoSAT.card_clause` ($4|V|^2$), unit clauses `Clause.unit`, literal transposition
   `Clause.swap`, Boolean evaluation `Clause.eval`, and equivalence between disjunctive truth and
   contrapositive material implications (`Clause.eval_eq_true_iff_imp`).
3. **$2$-CNF formulas, satisfaction, and satisfiability (`TwoSAT.Formula`)**:
   set-indexed $2$-CNF formulas `Formula V := Set (Clause V)`, satisfaction predicate `Satisfies`
   (`φ ⊨ F`), satisfiability predicate `IsSatisfiable`, and algebraic laws over `∅`, `insert`, `∪`,
   and subset inclusion.
4. **Implication digraphs (`TwoSAT.implicationDigraph`), anti-automorphisms, and walk soundness**:
   implication digraph on `SignedLit V`, contrapositive skew-symmetry bundled as an involutive
   digraph anti-automorphism `implicationDigraphAntiAut : (implicationDigraph F).AntiAut`, directed
   walk and SCC order reversal under literal negation, single-step and multi-step walk soundness
   (`Satisfies.eval_eq_true_of_reflTransGen`), and constancy of satisfying assignments on strongly
   connected components (`Satisfies.eval_eq_of_toSCC_eq`).
5. **Aspvall–Plass–Tarjan theorem over arbitrary variable types**:
   explicit assignment construction `sccOrderAssignment` from any linear-order monotone map out of
   `(implicationDigraph F).SCC`, canonical Szpilrajn witness `aptAssignment` via
   `toLinearExtension`, and the unconditional equivalences
   `isSatisfiable_iff_not_exists_reflTransGen`, `isSatisfiable_iff_not_exists_arrowWalk`,
   `isSatisfiable_iff_forall_toSCC_ne`, and `isSatisfiable_iff_forall_flip_toSCC_ne`.
6. **Krom ternary median closure and finite benchmarks**:
   ternary Boolean median (majority) operation `boolMedian` with majority, $S_3$-symmetry, and De
   Morgan self-duality laws, commutation with literal evaluation
   `SignedLit.eval_pointwise_boolMedian`, pointwise Krom median closure of satisfying assignments
   `Satisfies.pointwise_boolMedian`, and concrete finite positive, negative, and width-$3$
   sharpness benchmarks (`satisfiableExampleFin3`, `unsatisfiableExampleFin1`, and width-$3$ median
   refutation).

## Main declarations

- `TwoSAT.SignedLit`, `TwoSAT.SignedLit.pos`, `TwoSAT.SignedLit.neg`, `TwoSAT.SignedLit.equivProd`,
  `TwoSAT.card_signedLit`, `TwoSAT.SignedLit.flip`, `TwoSAT.SignedLit.flipEquiv`,
  `TwoSAT.SignedLit.eval`
- `TwoSAT.Clause`, `TwoSAT.Clause.equivProd`, `TwoSAT.card_clause`, `TwoSAT.Clause.unit`,
  `TwoSAT.Clause.swap`, `TwoSAT.Clause.eval`, `TwoSAT.Clause.eval_eq_true_iff`,
  `TwoSAT.Clause.eval_eq_true_iff_imp`
- `TwoSAT.Formula`, `TwoSAT.Satisfies`, `TwoSAT.IsSatisfiable`, `TwoSAT.satisfies_iff`,
  `TwoSAT.satisfies_empty`, `TwoSAT.satisfies_insert`, `TwoSAT.satisfies_union`,
  `TwoSAT.Satisfies.mono`, `TwoSAT.IsSatisfiable.mono`
- `TwoSAT.implicationDigraph`, `TwoSAT.implicationDigraph_adj`,
  `TwoSAT.implicationDigraph_adj_comm_flip`, `TwoSAT.implicationDigraphAntiAut`,
  `TwoSAT.isInvolutive_implicationDigraphAntiAut`,
  `TwoSAT.reflTransGen_implicationDigraph_flip_iff`,
  `TwoSAT.Satisfies.eval_eq_true_of_reflTransGen`, `TwoSAT.Satisfies.eval_eq_of_toSCC_eq`
- `TwoSAT.sccOrderAssignment`, `TwoSAT.aptAssignment`,
  `TwoSAT.satisfies_aptAssignment_of_forall_toSCC_ne`,
  `TwoSAT.isSatisfiable_iff_not_exists_reflTransGen`,
  `TwoSAT.isSatisfiable_iff_not_exists_arrowWalk`,
  `TwoSAT.isSatisfiable_iff_forall_toSCC_ne`,
  `TwoSAT.isSatisfiable_iff_forall_flip_toSCC_ne`
- `TwoSAT.boolMedian`, `TwoSAT.SignedLit.eval_pointwise_boolMedian`,
  `TwoSAT.Clause.eval_pointwise_boolMedian_eq_true`, `TwoSAT.Satisfies.pointwise_boolMedian`,
  `TwoSAT.satisfiableExampleFin3`, `TwoSAT.isSatisfiable_satisfiableExampleFin3`,
  `TwoSAT.unsatisfiableExampleFin1`, `TwoSAT.not_isSatisfiable_unsatisfiableExampleFin1`,
  `TwoSAT.exists_three_disj_not_preserved_by_boolMedian`
-/

@[expose] public section

open Function Relation

namespace TwoSAT

/-! ### 1. Signed Literals, Polarity Involution, and Truth Evaluation -/

/-- A signed propositional literal over a variable type `V`, pairing an underlying variable
`var : V` with a Boolean `polarity : Bool` (`true` for positive, `false` for negated). -/
@[ext]
structure SignedLit (V : Type*) where
  /-- The underlying propositional variable of the literal. -/
  var : V
  /-- The Boolean polarity of the literal (`true` for positive, `false` for negative). -/
  polarity : Bool
  deriving DecidableEq, Repr

section SignedLit
variable {V : Type*}

namespace SignedLit

/-- The positive literal $v^+$ over variable `v : V`, with polarity `true`. -/
def pos (v : V) : SignedLit V := ⟨v, true⟩

lemma pos_def (v : V) : pos v = ⟨v, true⟩ := rfl

@[simp, grind =] theorem var_pos (v : V) : (pos v).var = v := rfl

@[simp, grind =] theorem polarity_pos (v : V) : (pos v).polarity = true := rfl

/-- The negative literal $v^-$ over variable `v : V`, with polarity `false`. -/
def neg (v : V) : SignedLit V := ⟨v, false⟩

lemma neg_def (v : V) : neg v = ⟨v, false⟩ := rfl

@[simp, grind =] theorem var_neg (v : V) : (neg v).var = v := rfl

@[simp, grind =] theorem polarity_neg (v : V) : (neg v).polarity = false := rfl

/-- The positive literal constructor `SignedLit.pos` is injective. -/
theorem pos_injective : Injective (pos (V := V)) := fun _ _ h ↦ congrArg var h

@[simp, grind =] theorem pos_inj {u v : V} : pos u = pos v ↔ u = v := pos_injective.eq_iff

/-- The negative literal constructor `SignedLit.neg` is injective. -/
theorem neg_injective : Injective (neg (V := V)) := fun _ _ h ↦ congrArg var h

@[simp, grind =] theorem neg_inj {u v : V} : neg u = neg v ↔ u = v := neg_injective.eq_iff

@[simp] theorem pos_ne_neg (u v : V) : pos u ≠ neg v := fun h ↦ by
  have hp := congrArg polarity h; simp at hp

@[simp] theorem neg_ne_pos (u v : V) : neg u ≠ pos v := (pos_ne_neg v u).symm

/-- Every signed literal is either the positive or the negative literal on its underlying
variable. -/
theorem eq_pos_or_eq_neg (l : SignedLit V) : l = pos l.var ∨ l = neg l.var := by
  rcases l with ⟨v, _ | _⟩; exacts [.inr rfl, .inl rfl]

/-- Canonical equivalence between `SignedLit V` and the Cartesian product `V × Bool`. -/
def equivProd : SignedLit V ≃ V × Bool where
  toFun l := (l.var, l.polarity)
  invFun p := ⟨p.1, p.2⟩
  left_inv l := by cases l; rfl
  right_inv p := by cases p; rfl

lemma equivProd_def (l : SignedLit V) : equivProd l = (l.var, l.polarity) := rfl

@[simp, grind =] theorem equivProd_apply (l : SignedLit V) : equivProd l = (l.var, l.polarity) :=
  rfl

@[simp, grind =] theorem equivProd_symm_apply (p : V × Bool) : equivProd.symm p = ⟨p.1, p.2⟩ := rfl

/-- Finite enumeration of `SignedLit V` transported from `V × Bool`. -/
instance instFintype [Fintype V] : Fintype (SignedLit V) :=
  Fintype.ofEquiv (V × Bool) equivProd.symm

/-- `Finite` instance on `SignedLit V` transported from `V × Bool`. -/
instance instFinite [Finite V] : Finite (SignedLit V) :=
  Finite.of_equiv (V × Bool) equivProd.symm

/-- Default signed literal on an inhabited variable type `V`. -/
instance instInhabited [Inhabited V] : Inhabited (SignedLit V) := ⟨pos default⟩

/-- Nonemptiness of `SignedLit V` over a nonempty variable type `V`. -/
instance instNonempty [Nonempty V] : Nonempty (SignedLit V) := Nonempty.map pos ‹Nonempty V›

/-- Polarity negation $\overline{\ell}$ of a signed literal, preserving `var` and negating
`polarity`. -/
def flip (l : SignedLit V) : SignedLit V := ⟨l.var, !l.polarity⟩

lemma flip_def (l : SignedLit V) : l.flip = ⟨l.var, !l.polarity⟩ := rfl

@[simp, grind =] theorem var_flip (l : SignedLit V) : l.flip.var = l.var := rfl

@[simp, grind =] theorem polarity_flip (l : SignedLit V) : l.flip.polarity = !l.polarity := rfl

@[simp, grind =] theorem flip_pos (v : V) : (pos v).flip = neg v := rfl

@[simp, grind =] theorem flip_neg (v : V) : (neg v).flip = pos v := rfl

@[simp, grind =] theorem flip_flip (l : SignedLit V) : l.flip.flip = l := by ext <;> simp

/-- Polarity negation `SignedLit.flip` is an involution on `SignedLit V`. -/
theorem flip_involutive : Involutive (flip (V := V)) := flip_flip

/-- Polarity negation `SignedLit.flip` is injective. -/
theorem flip_injective : Injective (flip (V := V)) := flip_involutive.injective

/-- Polarity negation `SignedLit.flip` is bijective. -/
theorem flip_bijective : Bijective (flip (V := V)) := flip_involutive.bijective

@[simp, grind =] theorem flip_inj {l₁ l₂ : SignedLit V} : l₁.flip = l₂.flip ↔ l₁ = l₂ :=
  flip_injective.eq_iff

/-- Moving `SignedLit.flip` across an equality of signed literals. -/
theorem flip_eq_iff {l₁ l₂ : SignedLit V} : l₁.flip = l₂ ↔ l₁ = l₂.flip :=
  ⟨fun h ↦ by rw [← h, flip_flip], fun h ↦ by rw [h, flip_flip]⟩

@[simp] theorem flip_ne_self (l : SignedLit V) : l.flip ≠ l := fun h ↦ by
  have hp := congrArg polarity h; cases l.polarity <;> simp at hp

@[simp] theorem self_ne_flip (l : SignedLit V) : l ≠ l.flip := (flip_ne_self l).symm

/-- Two signed literals share the same underlying variable if and only if they are equal or
polarity negations of one another. -/
theorem var_eq_iff {l₁ l₂ : SignedLit V} : l₁.var = l₂.var ↔ l₁ = l₂ ∨ l₁ = l₂.flip := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  rcases l₁ with ⟨v₁, b₁⟩; rcases l₂ with ⟨v₂, b₂⟩
  dsimp at h; subst h; cases b₁ <;> cases b₂ <;> simp [flip]

/-- Self-inverse equivalence `SignedLit V ≃ SignedLit V` induced by `SignedLit.flip`. -/
def flipEquiv : SignedLit V ≃ SignedLit V where
  toFun := flip
  invFun := flip
  left_inv := flip_flip
  right_inv := flip_flip

lemma flipEquiv_def (l : SignedLit V) : flipEquiv l = l.flip := rfl

@[simp, grind =] theorem flipEquiv_apply (l : SignedLit V) : flipEquiv l = l.flip := rfl

@[simp, grind =] theorem flipEquiv_symm : (flipEquiv (V := V)).symm = flipEquiv := rfl

/-- Truth value of a signed literal `l` under a Boolean assignment `φ : V → Bool`, equal to `true`
precisely when `φ l.var` agrees with `l.polarity`. -/
def eval (l : SignedLit V) (φ : V → Bool) : Bool := φ l.var == l.polarity

lemma eval_def (l : SignedLit V) (φ : V → Bool) : l.eval φ = (φ l.var == l.polarity) := rfl

@[simp, grind =] theorem eval_pos (v : V) (φ : V → Bool) : (pos v).eval φ = φ v := by
  simp [eval_def]

@[simp, grind =] theorem eval_neg (v : V) (φ : V → Bool) : (neg v).eval φ = !(φ v) := by
  rw [eval_def, var_neg, polarity_neg]; cases φ v <;> rfl

@[simp, grind =] theorem eval_flip (l : SignedLit V) (φ : V → Bool) :
    l.flip.eval φ = !(l.eval φ) := by
  rcases l with ⟨v, b⟩; simp only [eval_def, var_flip, polarity_flip]
  cases φ v <;> cases b <;> rfl

theorem eval_eq_true_iff {l : SignedLit V} {φ : V → Bool} :
    l.eval φ = true ↔ φ l.var = l.polarity := by simp [eval_def]

theorem eval_eq_false_iff {l : SignedLit V} {φ : V → Bool} :
    l.eval φ = false ↔ φ l.var = !l.polarity := by
  rcases l with ⟨v, b⟩; simp only [eval_def]; cases φ v <;> cases b <;> decide

theorem eval_flip_eq_true_iff {l : SignedLit V} {φ : V → Bool} :
    l.flip.eval φ = true ↔ l.eval φ = false := by rw [eval_flip, Bool.not_eq_true']

theorem eval_flip_eq_false_iff {l : SignedLit V} {φ : V → Bool} :
    l.flip.eval φ = false ↔ l.eval φ = true := by
  rw [eval_flip]; cases l.eval φ <;> decide

end SignedLit

/-- Over a finite variable type `V`, there are exactly `2 * Fintype.card V` signed literals. -/
@[simp] theorem card_signedLit [Fintype V] : Fintype.card (SignedLit V) = 2 * Fintype.card V := by
  rw [Fintype.card_congr SignedLit.equivProd, Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]

end SignedLit

/-! ### 2. Binary Clauses and Contrapositive Material-Implication Duality -/

/-- An ordered binary clause $(\ell_1 \lor \ell_2)$ over variable type `V`, consisting of two
signed literals `fst` and `snd`. -/
@[ext]
structure Clause (V : Type*) where
  /-- The first signed literal of the binary clause. -/
  fst : SignedLit V
  /-- The second signed literal of the binary clause. -/
  snd : SignedLit V
  deriving DecidableEq, Repr

section Clause
variable {V : Type*}

namespace Clause

/-- Canonical equivalence between `Clause V` and `SignedLit V × SignedLit V`. -/
def equivProd : Clause V ≃ SignedLit V × SignedLit V where
  toFun c := (c.fst, c.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by cases p; rfl

lemma equivProd_def (c : Clause V) : equivProd c = (c.fst, c.snd) := rfl

@[simp, grind =] theorem equivProd_apply (c : Clause V) : equivProd c = (c.fst, c.snd) := rfl

@[simp, grind =] theorem equivProd_symm_apply (p : SignedLit V × SignedLit V) :
    equivProd.symm p = ⟨p.1, p.2⟩ := rfl

/-- Finite enumeration of `Clause V` over a finite variable type `V`. -/
instance instFintype [Fintype V] : Fintype (Clause V) :=
  Fintype.ofEquiv (SignedLit V × SignedLit V) equivProd.symm

/-- `Finite` instance on `Clause V` over a finite variable type `V`. -/
instance instFinite [Finite V] : Finite (Clause V) :=
  Finite.of_equiv (SignedLit V × SignedLit V) equivProd.symm

/-- Default binary clause on an inhabited variable type `V`. -/
instance instInhabited [Inhabited V] : Inhabited (Clause V) := ⟨⟨default, default⟩⟩

/-- Unit binary clause $(\ell \lor \ell)$ repeating a single signed literal `l`. -/
def unit (l : SignedLit V) : Clause V := ⟨l, l⟩

lemma unit_def (l : SignedLit V) : unit l = ⟨l, l⟩ := rfl

@[simp, grind =] theorem fst_unit (l : SignedLit V) : (unit l).fst = l := rfl

@[simp, grind =] theorem snd_unit (l : SignedLit V) : (unit l).snd = l := rfl

/-- Transposed binary clause $(\ell_2 \lor \ell_1)$ obtained by swapping `fst` and `snd`. -/
def swap (c : Clause V) : Clause V := ⟨c.snd, c.fst⟩

lemma swap_def (c : Clause V) : c.swap = ⟨c.snd, c.fst⟩ := rfl

@[simp, grind =] theorem fst_swap (c : Clause V) : c.swap.fst = c.snd := rfl

@[simp, grind =] theorem snd_swap (c : Clause V) : c.swap.snd = c.fst := rfl

@[simp, grind =] theorem swap_swap (c : Clause V) : c.swap.swap = c := by cases c; rfl

/-- Disjunctive Boolean evaluation $\llbracket \ell_1 \rrbracket_\varphi \lor \llbracket \ell_2
\rrbracket_\varphi$ of a binary clause `c` under a truth assignment `φ : V → Bool`. -/
def eval (c : Clause V) (φ : V → Bool) : Bool := c.fst.eval φ || c.snd.eval φ

lemma eval_def (c : Clause V) (φ : V → Bool) : c.eval φ = (c.fst.eval φ || c.snd.eval φ) := rfl

@[simp, grind =] theorem eval_mk (l₁ l₂ : SignedLit V) (φ : V → Bool) :
    (Clause.mk l₁ l₂).eval φ = (l₁.eval φ || l₂.eval φ) := rfl

@[simp, grind =] theorem eval_unit (l : SignedLit V) (φ : V → Bool) : (unit l).eval φ = l.eval φ :=
  Bool.or_self (l.eval φ)

@[simp, grind =] theorem eval_swap (c : Clause V) (φ : V → Bool) : c.swap.eval φ = c.eval φ :=
  Bool.or_comm (c.snd.eval φ) (c.fst.eval φ)

/-- A binary clause evaluates to `true` iff at least one of its two literals evaluates to
`true`. -/
@[grind =] theorem eval_eq_true_iff {c : Clause V} {φ : V → Bool} :
    c.eval φ = true ↔ c.fst.eval φ = true ∨ c.snd.eval φ = true := by
  simp [eval_def]

/-- A binary clause evaluates to `false` iff both of its literals evaluate to `false`. -/
@[grind =] theorem eval_eq_false_iff {c : Clause V} {φ : V → Bool} :
    c.eval φ = false ↔ c.fst.eval φ = false ∧ c.snd.eval φ = false :=
  Bool.or_eq_false_iff

/-- First material-implication form: `c.eval φ = true` iff `¬c.fst` implies `c.snd` under `φ`. -/
theorem eval_eq_true_iff_fst_flip_imp {c : Clause V} {φ : V → Bool} :
    c.eval φ = true ↔ (c.fst.flip.eval φ = true → c.snd.eval φ = true) := by
  rw [eval_eq_true_iff, SignedLit.eval_flip_eq_true_iff]
  cases c.fst.eval φ <;> cases c.snd.eval φ <;> decide

/-- Second material-implication form: `c.eval φ = true` iff `¬c.snd` implies `c.fst` under `φ`. -/
theorem eval_eq_true_iff_snd_flip_imp {c : Clause V} {φ : V → Bool} :
    c.eval φ = true ↔ (c.snd.flip.eval φ = true → c.fst.eval φ = true) := by
  rw [eval_eq_true_iff, SignedLit.eval_flip_eq_true_iff]
  cases c.fst.eval φ <;> cases c.snd.eval φ <;> decide

/-- Symmetric contrapositive material-implication equivalence: a binary clause `(fst ∨ snd)` is
satisfied under `φ` iff both `fst.flip → snd` and `snd.flip → fst` hold under `φ`. -/
theorem eval_eq_true_iff_imp {c : Clause V} {φ : V → Bool} :
    c.eval φ = true ↔
      (c.fst.flip.eval φ = true → c.snd.eval φ = true) ∧
        (c.snd.flip.eval φ = true → c.fst.eval φ = true) := by
  rw [← eval_eq_true_iff_fst_flip_imp, ← eval_eq_true_iff_snd_flip_imp, and_self]

end Clause

/-- Over a finite variable type `V`, there are `4 * Fintype.card V ^ 2` ordered binary clauses. -/
@[simp] theorem card_clause [Fintype V] : Fintype.card (Clause V) = 4 * Fintype.card V ^ 2 := by
  rw [Fintype.card_congr Clause.equivProd, Fintype.card_prod, card_signedLit]; ring

end Clause

/-! ### 3. Two-CNF Formulas, Satisfaction, and Satisfiability -/

/-- A $2$-CNF formula over variable type `V`, modeled as an arbitrary (possibly infinite) set of
binary clauses `Set (Clause V)`. -/
abbrev Formula (V : Type*) := Set (Clause V)

section Formula
variable {V : Type*}

/-- A truth assignment `φ : V → Bool` satisfies a $2$-CNF formula `F : Formula V` if every clause
`c ∈ F` evaluates to `true` under `φ`. -/
def Formula.Satisfies (F : Formula V) (φ : V → Bool) : Prop := ∀ c ∈ F, c.eval φ = true

/-- A $2$-CNF formula `F : Formula V` is satisfiable if it admits at least one satisfying truth
assignment `φ : V → Bool`. -/
def Formula.IsSatisfiable (F : Formula V) : Prop := ∃ φ : V → Bool, F.Satisfies φ

export Formula (Satisfies IsSatisfiable)

lemma satisfies_def (F : Formula V) (φ : V → Bool) :
    F.Satisfies φ = (∀ c ∈ F, c.eval φ = true) := rfl

@[simp, grind =] theorem satisfies_iff {F : Formula V} {φ : V → Bool} :
    F.Satisfies φ ↔ ∀ c ∈ F, c.eval φ = true := .rfl

/-- Every truth assignment satisfies the empty $2$-CNF formula. -/
theorem satisfies_empty (φ : V → Bool) : (∅ : Formula V).Satisfies φ := by simp

/-- Adjoining a clause `c` to `F` requires `c.eval φ = true` together with `F.Satisfies φ`. -/
theorem satisfies_insert {c : Clause V} {F : Formula V} {φ : V → Bool} :
    (insert c F).Satisfies φ ↔ c.eval φ = true ∧ F.Satisfies φ := by simp

/-- A truth assignment satisfies `F₁ ∪ F₂` iff it satisfies both `F₁` and `F₂`. -/
theorem satisfies_union {F₁ F₂ : Formula V} {φ : V → Bool} :
    (F₁ ∪ F₂).Satisfies φ ↔ F₁.Satisfies φ ∧ F₂.Satisfies φ := by
  simp [or_imp, forall_and]

/-- Anti-monotonicity of formula satisfaction: if `φ` satisfies `F₂` and `F₁ ⊆ F₂`, then `φ`
satisfies `F₁`. -/
theorem Formula.Satisfies.mono {F₁ F₂ : Formula V} {φ : V → Bool} (h : F₂.Satisfies φ)
    (hsub : F₁ ⊆ F₂) : F₁.Satisfies φ :=
  fun c hc ↦ h c (hsub hc)

lemma isSatisfiable_def (F : Formula V) :
    F.IsSatisfiable = ∃ φ : V → Bool, F.Satisfies φ := rfl

@[grind =] theorem isSatisfiable_iff {F : Formula V} :
    F.IsSatisfiable ↔ ∃ φ : V → Bool, F.Satisfies φ := .rfl

/-- The empty $2$-CNF formula is satisfiable over any variable type `V`. -/
@[simp] theorem isSatisfiable_empty : (∅ : Formula V).IsSatisfiable :=
  ⟨fun _ ↦ false, satisfies_empty _⟩

/-- Satisfiability is downward-closed under clause-set inclusion `F₁ ⊆ F₂`. -/
theorem Formula.IsSatisfiable.mono {F₁ F₂ : Formula V} (h : F₂.IsSatisfiable) (hsub : F₁ ⊆ F₂) :
    F₁.IsSatisfiable :=
  let ⟨φ, hφ⟩ := h; ⟨φ, hφ.mono hsub⟩

end Formula

/-! ### 4. Implication Digraphs, Contrapositive Anti-Automorphism, and Walk Soundness -/

section ImplicationDigraph
variable {V : Type*}

/-- The implication digraph $\mathcal{G}(F)$ of a $2$-CNF formula `F : Formula V` on vertex type
`SignedLit V`, with directed arcs `c.fst.flip → c.snd` and `c.snd.flip → c.fst` for each clause
`c ∈ F`. -/
def Formula.implicationDigraph (F : Formula V) : Digraph (SignedLit V) where
  Adj l₁ l₂ := ∃ c ∈ F, (c.fst.flip = l₁ ∧ c.snd = l₂) ∨ (c.snd.flip = l₁ ∧ c.fst = l₂)

export Formula (implicationDigraph)

lemma implicationDigraph_def (F : Formula V) :
    implicationDigraph F =
      { Adj := fun l₁ l₂ ↦
          ∃ c ∈ F, (c.fst.flip = l₁ ∧ c.snd = l₂) ∨ (c.snd.flip = l₁ ∧ c.fst = l₂) } := rfl

@[simp, grind =] theorem implicationDigraph_adj {F : Formula V} {l₁ l₂ : SignedLit V} :
    (implicationDigraph F).Adj l₁ l₂ ↔
      ∃ c ∈ F, (c.fst.flip = l₁ ∧ c.snd = l₂) ∨ (c.snd.flip = l₁ ∧ c.fst = l₂) := .rfl

/-- Every clause `c ∈ F` contributes its first material-implication arc `c.fst.flip → c.snd` to
`implicationDigraph F`. -/
theorem adj_implicationDigraph_of_mem_left {F : Formula V} {c : Clause V} (hc : c ∈ F) :
    (implicationDigraph F).Adj c.fst.flip c.snd :=
  ⟨c, hc, .inl ⟨rfl, rfl⟩⟩

/-- Every clause `c ∈ F` contributes its second material-implication arc `c.snd.flip → c.fst` to
`implicationDigraph F`. -/
theorem adj_implicationDigraph_of_mem_right {F : Formula V} {c : Clause V} (hc : c ∈ F) :
    (implicationDigraph F).Adj c.snd.flip c.fst :=
  ⟨c, hc, .inr ⟨rfl, rfl⟩⟩

/-- The implication digraph of the empty formula is the edgeless digraph `⊥`. -/
@[simp] theorem implicationDigraph_empty : implicationDigraph (∅ : Formula V) = ⊥ := by
  ext l₁ l₂; simp

/-- Taking the implication digraph commutes with binary union of $2$-CNF formulas. -/
theorem implicationDigraph_union (F₁ F₂ : Formula V) :
    implicationDigraph (F₁ ∪ F₂) = implicationDigraph F₁ ⊔ implicationDigraph F₂ := by
  ext l₁ l₂; simp only [implicationDigraph_adj, Set.mem_union, Digraph.sup_adj]; aesop

/-- Monotonicity of `implicationDigraph` with respect to formula inclusion `F₁ ⊆ F₂`. -/
theorem implicationDigraph_mono {F₁ F₂ : Formula V} (h : F₁ ⊆ F₂) :
    implicationDigraph F₁ ≤ implicationDigraph F₂ :=
  fun _ _ ⟨c, hc, hor⟩ ↦ ⟨c, h hc, hor⟩

/-- Contrapositive skew-symmetry of `implicationDigraph F`: `l₁ → l₂` is an arc if and only if
`l₂.flip → l₁.flip` is an arc. -/
theorem implicationDigraph_adj_comm_flip {F : Formula V} {l₁ l₂ : SignedLit V} :
    (implicationDigraph F).Adj l₁ l₂ ↔ (implicationDigraph F).Adj l₂.flip l₁.flip := by
  have hstep : ∀ {a b : SignedLit V},
      (implicationDigraph F).Adj a b → (implicationDigraph F).Adj b.flip a.flip := by
    rintro a b ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨c, hc, .inr ⟨rfl, c.fst.flip_flip.symm⟩⟩
    · exact ⟨c, hc, .inl ⟨rfl, c.snd.flip_flip.symm⟩⟩
  exact ⟨hstep, fun h ↦ by simpa using hstep h⟩

/-- Polarity negation `SignedLit.flipEquiv` bundled as a canonical digraph anti-automorphism of
`implicationDigraph F`. -/
def Formula.implicationDigraphAntiAut (F : Formula V) : (implicationDigraph F).AntiAut where
  toEquiv := SignedLit.flipEquiv
  map_rel_iff' := by
    intro l₁ l₂; rw [Digraph.reverse_adj]; exact implicationDigraph_adj_comm_flip.symm

export Formula (implicationDigraphAntiAut)

lemma implicationDigraphAntiAut_def (F : Formula V) :
    (implicationDigraphAntiAut F).toEquiv = SignedLit.flipEquiv := rfl

@[simp, grind =] theorem implicationDigraphAntiAut_apply (F : Formula V) (l : SignedLit V) :
    implicationDigraphAntiAut F l = l.flip := rfl

@[simp, grind =] theorem implicationDigraphAntiAut_symm_apply (F : Formula V) (l : SignedLit V) :
    (implicationDigraphAntiAut F).symm l = l.flip := rfl

/-- The contrapositive anti-automorphism `implicationDigraphAntiAut F` is involutive. -/
theorem isInvolutive_implicationDigraphAntiAut (F : Formula V) :
    (implicationDigraphAntiAut F).IsInvolutive :=
  Digraph.AntiAut.isInvolutive_iff.mpr SignedLit.flip_flip

/-- Walk reversal in `implicationDigraph F`: `l₁` reaches `l₂` along `ReflTransGen` if and only if
`l₂.flip` reaches `l₁.flip`. -/
theorem reflTransGen_implicationDigraph_flip_iff {F : Formula V} {l₁ l₂ : SignedLit V} :
    ReflTransGen (implicationDigraph F).Adj l₁ l₂ ↔
      ReflTransGen (implicationDigraph F).Adj l₂.flip l₁.flip :=
  (implicationDigraphAntiAut F).reflTransGen_iff.symm

/-- Positive-length walk reversal in `implicationDigraph F`. -/
theorem transGen_implicationDigraph_flip_iff {F : Formula V} {l₁ l₂ : SignedLit V} :
    TransGen (implicationDigraph F).Adj l₁ l₂ ↔
      TransGen (implicationDigraph F).Adj l₂.flip l₁.flip :=
  (implicationDigraphAntiAut F).transGen_iff.symm

/-- Polarity negation reverses the reachability partial order on `(implicationDigraph F).SCC`. -/
theorem toSCC_implicationDigraph_flip_le_iff {F : Formula V} {l₁ l₂ : SignedLit V} :
    (implicationDigraph F).toSCC l₂.flip ≤ (implicationDigraph F).toSCC l₁.flip ↔
      (implicationDigraph F).toSCC l₁ ≤ (implicationDigraph F).toSCC l₂ :=
  (implicationDigraphAntiAut F).toSCC_le_iff

/-- Polarity negation preserves and reflects strong-component equivalence in
`implicationDigraph F`. -/
theorem toSCC_implicationDigraph_flip_eq_iff {F : Formula V} {l₁ l₂ : SignedLit V} :
    (implicationDigraph F).toSCC l₁.flip = (implicationDigraph F).toSCC l₂.flip ↔
      (implicationDigraph F).toSCC l₁ = (implicationDigraph F).toSCC l₂ :=
  (implicationDigraphAntiAut F).toSCC_eq_iff

/-- Single-arc soundness: if `φ` satisfies `F` and `l₁ → l₂` in `implicationDigraph F`, then
`l₁.eval φ = true` implies `l₂.eval φ = true`. -/
theorem Formula.Satisfies.eval_eq_true_of_adj {F : Formula V} {φ : V → Bool} (hF : F.Satisfies φ)
    {l₁ l₂ : SignedLit V} (hadj : (implicationDigraph F).Adj l₁ l₂) (hl₁ : l₁.eval φ = true) :
    l₂.eval φ = true := by
  rcases hadj with ⟨c, hcF, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact (Clause.eval_eq_true_iff_imp.mp (hF c hcF)).1 hl₁
  · exact (Clause.eval_eq_true_iff_imp.mp (hF c hcF)).2 hl₁

/-- Walk soundness: if `φ` satisfies `F` and `l₁` reaches `l₂` in `implicationDigraph F`, then
`l₁.eval φ = true` implies `l₂.eval φ = true`. -/
theorem Formula.Satisfies.eval_eq_true_of_reflTransGen {F : Formula V} {φ : V → Bool}
    (hF : F.Satisfies φ) {l₁ l₂ : SignedLit V}
    (hwalk : ReflTransGen (implicationDigraph F).Adj l₁ l₂) (hl₁ : l₁.eval φ = true) :
    l₂.eval φ = true := by
  induction hwalk with
  | refl => exact hl₁
  | tail _ hadj ih => exact hF.eval_eq_true_of_adj hadj ih

/-- Backward walk soundness of falsity: if `φ` satisfies `F` and `l₁` reaches `l₂` in
`implicationDigraph F`, then `l₂.eval φ = false` forces `l₁.eval φ = false`. -/
theorem Formula.Satisfies.eval_eq_false_of_reflTransGen {F : Formula V} {φ : V → Bool}
    (hF : F.Satisfies φ) {l₁ l₂ : SignedLit V}
    (hwalk : ReflTransGen (implicationDigraph F).Adj l₁ l₂) (hl₂ : l₂.eval φ = false) :
    l₁.eval φ = false := by
  cases hl₁ : l₁.eval φ
  · rfl
  · have htrue := hF.eval_eq_true_of_reflTransGen hwalk hl₁
    rw [hl₂] at htrue; cases htrue

/-- Every satisfying truth assignment of `F` assigns the same Boolean value to all literals within
the same strongly connected component of `implicationDigraph F`. -/
theorem Formula.Satisfies.eval_eq_of_toSCC_eq {F : Formula V} {φ : V → Bool} (hF : F.Satisfies φ)
    {l₁ l₂ : SignedLit V}
    (hscc : (implicationDigraph F).toSCC l₁ = (implicationDigraph F).toSCC l₂) :
    l₁.eval φ = l₂.eval φ := by
  obtain ⟨h₁₂, h₂₁⟩ := Digraph.toSCC_eq_iff.mp hscc
  exact Bool.eq_iff_iff.mpr
    ⟨hF.eval_eq_true_of_reflTransGen h₁₂, hF.eval_eq_true_of_reflTransGen h₂₁⟩

end ImplicationDigraph

/-! ### 5. The Aspvall–Plass–Tarjan Satisfiability Theorem over Arbitrary Variable Types -/

section AspvallPlassTarjan
variable {V : Type*}

/-- Truth assignment induced by any monotone map `f : (implicationDigraph F).SCC →o α` into a
linear order `α`, assigning `true` to `x` precisely when `f` places `neg x`'s SCC strictly below
`pos x`'s SCC. -/
noncomputable def sccOrderAssignment {α : Type*} [LinearOrder α] (F : Formula V)
    (f : (implicationDigraph F).SCC →o α) (x : V) : Bool := by
  classical
  exact decide (f ((implicationDigraph F).toSCC (SignedLit.neg x)) <
    f ((implicationDigraph F).toSCC (SignedLit.pos x)))

/-- Definitional characterization of `TwoSAT.sccOrderAssignment`. -/
theorem sccOrderAssignment_eq_true_iff {α : Type*} [LinearOrder α] (F : Formula V)
    (f : (implicationDigraph F).SCC →o α) (x : V) :
    sccOrderAssignment F f x = true ↔
      f ((implicationDigraph F).toSCC (SignedLit.neg x)) <
        f ((implicationDigraph F).toSCC (SignedLit.pos x)) := by
  classical simp [sccOrderAssignment]

/-- Uniform literal-evaluation law for `sccOrderAssignment`: whenever `f` separates `pos x` and
`neg x` for `x = l.var`, a literal `l` evaluates to `true` iff `f` places `l.flip`'s SCC strictly
below `l`'s SCC. -/
theorem eval_sccOrderAssignment_eq_true_iff {α : Type*} [LinearOrder α] {F : Formula V}
    {f : (implicationDigraph F).SCC →o α} (l : SignedLit V)
    (hne : f ((implicationDigraph F).toSCC (SignedLit.pos l.var)) ≠
      f ((implicationDigraph F).toSCC (SignedLit.neg l.var))) :
    l.eval (sccOrderAssignment F f) = true ↔
      f ((implicationDigraph F).toSCC l.flip) < f ((implicationDigraph F).toSCC l) := by
  rcases l.eq_pos_or_eq_neg with hpos | hneg
  · rw [hpos] at hne ⊢
    simp [sccOrderAssignment_eq_true_iff]
  · rw [hneg] at hne ⊢
    simp only [SignedLit.eval_neg, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      sccOrderAssignment_eq_true_iff, SignedLit.flip_neg, not_lt]
    exact ⟨fun hle ↦ lt_of_le_of_ne hle hne, le_of_lt⟩

/-- Any monotone map `f : (implicationDigraph F).SCC →o α` into a linear order `α` that separates
every complementary pair `pos x, neg x` induces a satisfying assignment of `F`. -/
theorem satisfies_sccOrderAssignment_of_forall_ne {α : Type*} [LinearOrder α] {F : Formula V}
    {f : (implicationDigraph F).SCC →o α}
    (hne : ∀ x : V, f ((implicationDigraph F).toSCC (SignedLit.pos x)) ≠
      f ((implicationDigraph F).toSCC (SignedLit.neg x))) :
    F.Satisfies (sccOrderAssignment F f) := by
  have hflip_ne : ∀ l : SignedLit V,
      f ((implicationDigraph F).toSCC l) ≠ f ((implicationDigraph F).toSCC l.flip) := by
    intro l
    rcases l.eq_pos_or_eq_neg with hpos | hneg
    · rw [hpos, SignedLit.flip_pos]; exact hne l.var
    · rw [hneg, SignedLit.flip_neg]; exact (hne l.var).symm
  intro c hc
  by_contra hnot
  have hnot₁ : ¬(c.fst.eval (sccOrderAssignment F f) = true) :=
    fun h₁ ↦ hnot (Clause.eval_eq_true_iff.mpr (.inl h₁))
  have hnot₂ : ¬(c.snd.eval (sccOrderAssignment F f) = true) :=
    fun h₂ ↦ hnot (Clause.eval_eq_true_iff.mpr (.inr h₂))
  rw [eval_sccOrderAssignment_eq_true_iff c.fst (hne c.fst.var), not_lt] at hnot₁
  rw [eval_sccOrderAssignment_eq_true_iff c.snd (hne c.snd.var), not_lt] at hnot₂
  have hlt₁ : f ((implicationDigraph F).toSCC c.fst) <
      f ((implicationDigraph F).toSCC c.fst.flip) := lt_of_le_of_ne hnot₁ (hflip_ne c.fst)
  have hlt₂ : f ((implicationDigraph F).toSCC c.snd) <
      f ((implicationDigraph F).toSCC c.snd.flip) := lt_of_le_of_ne hnot₂ (hflip_ne c.snd)
  have hle₁₂ : f ((implicationDigraph F).toSCC c.fst.flip) ≤
      f ((implicationDigraph F).toSCC c.snd) :=
    f.monotone (Digraph.toSCC_le_of_adj (adj_implicationDigraph_of_mem_left hc))
  have hle₂₁ : f ((implicationDigraph F).toSCC c.snd.flip) ≤
      f ((implicationDigraph F).toSCC c.fst) :=
    f.monotone (Digraph.toSCC_le_of_adj (adj_implicationDigraph_of_mem_right hc))
  exact lt_irrefl _ (((hlt₁.trans_le hle₁₂).trans hlt₂).trans_le hle₂₁)

/-- Canonical Aspvall–Plass–Tarjan–Szpilrajn truth assignment on an arbitrary variable type `V`,
defined via `toLinearExtension` on `(implicationDigraph F).SCC`. -/
noncomputable def aptAssignment (F : Formula V) : V → Bool :=
  sccOrderAssignment F toLinearExtension

lemma aptAssignment_def (F : Formula V) :
    aptAssignment F = sccOrderAssignment F toLinearExtension := rfl

/-- Whenever no variable `x : V` has `pos x` and `neg x` in the same strongly connected component
of `implicationDigraph F`, `aptAssignment F` satisfies `F`. -/
theorem satisfies_aptAssignment_of_forall_toSCC_ne {F : Formula V}
    (hne : ∀ x : V,
      (implicationDigraph F).toSCC (SignedLit.pos x) ≠
        (implicationDigraph F).toSCC (SignedLit.neg x)) :
    F.Satisfies (aptAssignment F) := by
  have hinj : Injective (toLinearExtension (α := (implicationDigraph F).SCC)) := fun _ _ h ↦ h
  exact satisfies_sccOrderAssignment_of_forall_ne fun x hEq ↦ hne x (hinj hEq)

/-- **Aspvall–Plass–Tarjan Theorem (SCC formulation)**: a $2$-CNF formula `F` over an arbitrary
variable type `V` is satisfiable if and only if for every variable `x : V`, `pos x` and `neg x` lie
in distinct strongly connected components of `implicationDigraph F`. -/
theorem isSatisfiable_iff_forall_toSCC_ne (F : Formula V) :
    F.IsSatisfiable ↔
      ∀ x : V,
        (implicationDigraph F).toSCC (SignedLit.pos x) ≠
          (implicationDigraph F).toSCC (SignedLit.neg x) := by
  refine ⟨fun ⟨φ, hφ⟩ x hEq ↦ ?_, fun hne ↦ ⟨aptAssignment F,
    satisfies_aptAssignment_of_forall_toSCC_ne hne⟩⟩
  have heval := hφ.eval_eq_of_toSCC_eq hEq
  simp only [SignedLit.eval_pos, SignedLit.eval_neg] at heval
  cases hx : φ x <;> simp [hx] at heval

/-- Literal-symmetric SCC formulation of the Aspvall–Plass–Tarjan theorem: `F` is satisfiable iff
no signed literal `l` lies in the same SCC of `implicationDigraph F` as its negation `l.flip`. -/
theorem isSatisfiable_iff_forall_flip_toSCC_ne (F : Formula V) :
    F.IsSatisfiable ↔
      ∀ l : SignedLit V,
        (implicationDigraph F).toSCC l ≠ (implicationDigraph F).toSCC l.flip := by
  rw [isSatisfiable_iff_forall_toSCC_ne]
  refine ⟨fun h l ↦ ?_, fun h x ↦ h (SignedLit.pos x)⟩
  rcases l.eq_pos_or_eq_neg with hpos | hneg
  · rw [hpos, SignedLit.flip_pos]; exact h l.var
  · rw [hneg, SignedLit.flip_neg]; exact (h l.var).symm

/-- **Aspvall–Plass–Tarjan Theorem (`ReflTransGen` formulation)**: a $2$-CNF formula `F` over an
arbitrary variable type `V` is satisfiable if and only if there is no variable `x : V` such that
`pos x` and `neg x` are mutually reachable in `implicationDigraph F`. -/
theorem isSatisfiable_iff_not_exists_reflTransGen (F : Formula V) :
    F.IsSatisfiable ↔
      ¬∃ x : V,
        ReflTransGen (implicationDigraph F).Adj (SignedLit.pos x) (SignedLit.neg x) ∧
          ReflTransGen (implicationDigraph F).Adj (SignedLit.neg x) (SignedLit.pos x) := by
  rw [isSatisfiable_iff_forall_toSCC_ne, not_exists]
  exact forall_congr' fun x ↦ not_congr Digraph.toSCC_eq_iff

/-- **Aspvall–Plass–Tarjan Theorem (`TauCeti.ArrowWalk` formulation)**: a $2$-CNF formula `F` over
an arbitrary variable type `V` is satisfiable if and only if no variable `x : V` admits directed
arrow walks in both directions between `pos x` and `neg x` in `implicationDigraph F`. -/
theorem isSatisfiable_iff_not_exists_arrowWalk (F : Formula V) :
    F.IsSatisfiable ↔
      ¬∃ x : V,
        Nonempty (TauCeti.ArrowWalk (implicationDigraph F).AdjHom
          (SignedLit.pos x) (SignedLit.neg x)) ∧
        Nonempty (TauCeti.ArrowWalk (implicationDigraph F).AdjHom
          (SignedLit.neg x) (SignedLit.pos x)) := by
  rw [isSatisfiable_iff_not_exists_reflTransGen]
  refine not_congr (exists_congr fun x ↦ ?_)
  rw [Digraph.nonempty_arrowWalk_iff_reflTransGen, Digraph.nonempty_arrowWalk_iff_reflTransGen]

end AspvallPlassTarjan

/-! ### 6. Krom Ternary Median Closure and Satisfiability Benchmarks -/

section KromMedian
variable {V : Type*}

/-- The ternary Boolean median (majority) operation `(a && b) || (b && c) || (c && a)`. -/
def boolMedian (a b c : Bool) : Bool := (a && b) || (b && c) || (c && a)

lemma boolMedian_def (a b c : Bool) :
    boolMedian a b c = ((a && b) || (b && c) || (c && a)) := rfl

@[simp, grind =] theorem boolMedian_self_left (a b : Bool) : boolMedian a a b = a := by
  cases a <;> cases b <;> rfl

@[simp, grind =] theorem boolMedian_self_mid (a b : Bool) : boolMedian a b a = a := by
  cases a <;> cases b <;> rfl

@[simp, grind =] theorem boolMedian_self_right (a b : Bool) : boolMedian a b b = b := by
  cases a <;> cases b <;> rfl

/-- Transposing the first two inputs preserves `boolMedian`. -/
theorem boolMedian_comm_left (a b c : Bool) : boolMedian b a c = boolMedian a b c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Transposing the last two inputs preserves `boolMedian`. -/
theorem boolMedian_comm_right (a b c : Bool) : boolMedian a c b = boolMedian a b c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Cyclic permutation of inputs preserves `boolMedian`. -/
theorem boolMedian_rotate (a b c : Bool) : boolMedian b c a = boolMedian a b c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- De Morgan self-duality of `boolMedian`: negating all three inputs negates the median. -/
@[simp, grind =] theorem boolMedian_not (a b c : Bool) :
    boolMedian (!a) (!b) (!c) = !(boolMedian a b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- `boolMedian a b c = true` iff at least two of `a, b, c` equal `true`. -/
theorem boolMedian_eq_true_iff {a b c : Bool} :
    boolMedian a b c = true ↔
      (a = true ∧ b = true) ∨ (b = true ∧ c = true) ∨ (c = true ∧ a = true) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Literal evaluation commutes with the pointwise ternary Boolean median of assignments. -/
theorem SignedLit.eval_pointwise_boolMedian (l : SignedLit V) (φ₁ φ₂ φ₃ : V → Bool) :
    l.eval (fun v ↦ boolMedian (φ₁ v) (φ₂ v) (φ₃ v)) =
      boolMedian (l.eval φ₁) (l.eval φ₂) (l.eval φ₃) := by
  rcases l.eq_pos_or_eq_neg with hpos | hneg
  · rw [hpos]; simp
  · rw [hneg]; simp

private lemma boolMedian_or_eq_true {a₁ b₁ a₂ b₂ a₃ b₃ : Bool}
    (h₁ : (a₁ || b₁) = true) (h₂ : (a₂ || b₂) = true) (h₃ : (a₃ || b₃) = true) :
    (boolMedian a₁ a₂ a₃ || boolMedian b₁ b₂ b₃) = true := by
  revert h₁ h₂ h₃
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> cases a₃ <;> cases b₃ <;> decide

/-- Binary clause Krom median preservation: if three assignments each satisfy a binary clause `c`,
then their pointwise `boolMedian` also satisfies `c`. -/
theorem Clause.eval_pointwise_boolMedian_eq_true {c : Clause V} {φ₁ φ₂ φ₃ : V → Bool}
    (h₁ : c.eval φ₁ = true) (h₂ : c.eval φ₂ = true) (h₃ : c.eval φ₃ = true) :
    c.eval (fun v ↦ boolMedian (φ₁ v) (φ₂ v) (φ₃ v)) = true := by
  rw [Clause.eval_def, c.fst.eval_pointwise_boolMedian, c.snd.eval_pointwise_boolMedian]
  exact boolMedian_or_eq_true h₁ h₂ h₃

/-- **Krom–Schaefer Median Closure**: the set of satisfying truth assignments of any $2$-CNF
formula `F : Formula V` is closed under the pointwise ternary Boolean median `boolMedian`. -/
theorem Formula.Satisfies.pointwise_boolMedian {F : Formula V} {φ₁ φ₂ φ₃ : V → Bool}
    (h₁ : F.Satisfies φ₁) (h₂ : F.Satisfies φ₂) (h₃ : F.Satisfies φ₃) :
    F.Satisfies (fun v ↦ boolMedian (φ₁ v) (φ₂ v) (φ₃ v)) :=
  fun c hc ↦ Clause.eval_pointwise_boolMedian_eq_true (h₁ c hc) (h₂ c hc) (h₃ c hc)

namespace Satisfies
export Formula.Satisfies (mono eval_eq_true_of_adj eval_eq_true_of_reflTransGen
  eval_eq_false_of_reflTransGen eval_eq_of_toSCC_eq pointwise_boolMedian)
end Satisfies

namespace IsSatisfiable
export Formula.IsSatisfiable (mono)
end IsSatisfiable

end KromMedian

/-! ### 7. Concrete Finite Positive, Negative, and Width-Sharpness Benchmarks -/

section Benchmarks

/-- Satisfiable $3$-variable benchmark formula $(x_0 \lor x_1) \land (\neg x_1 \lor x_2) \land
(x_1 \lor x_1)$ on `Fin 3`. -/
def satisfiableExampleFin3 : Formula (Fin 3) :=
  {⟨SignedLit.pos 0, SignedLit.pos 1⟩,
   ⟨SignedLit.neg 1, SignedLit.pos 2⟩,
   ⟨SignedLit.pos 1, SignedLit.pos 1⟩}

lemma satisfiableExampleFin3_def :
    satisfiableExampleFin3 =
      ({⟨SignedLit.pos 0, SignedLit.pos 1⟩,
        ⟨SignedLit.neg 1, SignedLit.pos 2⟩,
        ⟨SignedLit.pos 1, SignedLit.pos 1⟩} : Formula (Fin 3)) := rfl

/-- Exact characterization of the satisfying assignments of `satisfiableExampleFin3`: `φ` satisfies
`(x₀ ∨ x₁) ∧ (¬x₁ ∨ x₂) ∧ (x₁ ∨ x₁)` iff `φ 1 = true` and `φ 2 = true`. -/
theorem satisfies_satisfiableExampleFin3_iff (φ : Fin 3 → Bool) :
    satisfiableExampleFin3.Satisfies φ ↔ φ 1 = true ∧ φ 2 = true := by
  simp only [satisfiableExampleFin3_def, satisfies_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, Clause.eval_mk, SignedLit.eval_pos, SignedLit.eval_neg]
  cases φ 0 <;> cases φ 1 <;> cases φ 2 <;> decide

/-- The $3$-variable benchmark formula `satisfiableExampleFin3` is satisfiable. -/
theorem isSatisfiable_satisfiableExampleFin3 : satisfiableExampleFin3.IsSatisfiable :=
  ⟨fun _ ↦ true, (satisfies_satisfiableExampleFin3_iff _).mpr ⟨rfl, rfl⟩⟩

/-- Unsatisfiable contradictory $1$-variable benchmark formula
$(x_0 \lor x_0) \land (\neg x_0 \lor \neg x_0)$ on `Fin 1`. -/
def unsatisfiableExampleFin1 : Formula (Fin 1) :=
  {⟨SignedLit.pos 0, SignedLit.pos 0⟩, ⟨SignedLit.neg 0, SignedLit.neg 0⟩}

lemma unsatisfiableExampleFin1_def :
    unsatisfiableExampleFin1 =
      ({⟨SignedLit.pos 0, SignedLit.pos 0⟩,
        ⟨SignedLit.neg 0, SignedLit.neg 0⟩} : Formula (Fin 1)) := rfl

/-- In `implicationDigraph unsatisfiableExampleFin1`, the complementary literals `pos 0` and
`neg 0` lie in the same strongly connected component. -/
theorem toSCC_pos_eq_neg_unsatisfiableExampleFin1 :
    (implicationDigraph unsatisfiableExampleFin1).toSCC (SignedLit.pos 0) =
      (implicationDigraph unsatisfiableExampleFin1).toSCC (SignedLit.neg 0) := by
  apply Digraph.toSCC_eq_iff.mpr
  refine ⟨.single ?_, .single ?_⟩
  · exact ⟨⟨SignedLit.neg 0, SignedLit.neg 0⟩, .inr rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨SignedLit.pos 0, SignedLit.pos 0⟩, .inl rfl, .inl ⟨rfl, rfl⟩⟩

/-- The contradictory $1$-variable benchmark formula `unsatisfiableExampleFin1` is unsatisfiable. -/
theorem not_isSatisfiable_unsatisfiableExampleFin1 :
    ¬unsatisfiableExampleFin1.IsSatisfiable := by
  rw [isSatisfiable_iff_forall_toSCC_ne]
  intro hall
  exact hall 0 toSCC_pos_eq_neg_unsatisfiableExampleFin1

/-- Width-$2$ sharpness of Krom median closure: on `Fin 3`, there exist three assignments each
satisfying the ternary disjunction `φ 0 || φ 1 || φ 2 = true` whose pointwise `boolMedian` sets
every variable to `false`. -/
theorem exists_three_disj_not_preserved_by_boolMedian :
    ∃ φ₁ φ₂ φ₃ : Fin 3 → Bool,
      (φ₁ 0 || φ₁ 1 || φ₁ 2) = true ∧
      (φ₂ 0 || φ₂ 1 || φ₂ 2) = true ∧
      (φ₃ 0 || φ₃ 1 || φ₃ 2) = true ∧
      ((fun v ↦ boolMedian (φ₁ v) (φ₂ v) (φ₃ v)) 0 ||
        (fun v ↦ boolMedian (φ₁ v) (φ₂ v) (φ₃ v)) 1 ||
        (fun v ↦ boolMedian (φ₁ v) (φ₂ v) (φ₃ v)) 2) = false :=
  ⟨fun i ↦ i == 0, fun i ↦ i == 1, fun i ↦ i == 2, rfl, rfl, rfl, rfl⟩

end Benchmarks

end TwoSAT
