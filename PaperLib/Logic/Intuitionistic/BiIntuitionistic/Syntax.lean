module

public import Mathlib.ModelTheory.Syntax
import TauCeti.ModelTheory.Term.Substitution

/-!
# First-Order Bi-Intuitionistic Syntax, Simultaneous Substitution, and Variables

Locally nameless first-order bi-intuitionistic syntax (`BiIntBoundedFormula` and `BiIntFormula`)
over an arbitrary `FirstOrder.Language`, featuring both intuitionistic implication (`imp`) and its
dual co-implication / subtraction (`exc`), derived connectives (`neg`, `biimp`, `bigAnd`, `bigOr`),
structural formula complexity (`complexity`), the intuitionistic (`exc`-free) fragment
(`IsIntuitionistic`) with its bridge `toFirstOrderFormula` to Mathlib's
`FirstOrder.Language.BoundedFormula`, free variable sets and finsets (`freeVarSet`,
`freeVarFinset`), simultaneous capture-avoiding substitution (`bind`), free-variable substitution
(`substFree`), free-variable relabelling (`relabelFree`), single-variable substitution
(`substSingle`), bound variable instantiation (`instantiate`, `instantiate₀`), variable abstraction
(`closeVar`), universal closure (`allClosure`), and the full substitution algebra.

## Main declarations

- `PaperLib.BiIntFirstOrder.BiIntBoundedFormula`, `PaperLib.BiIntFirstOrder.BiIntFormula`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.instInhabited`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.neg`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.biimp`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.bigAnd`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.bigOr`.
- `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.complexity`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.IsIntuitionistic`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.exists_isIntuitionistic`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.exists_not_isIntuitionistic`.
- `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.termVarSet`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.termVarSetLeft`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.freeVarSet`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.freeVarFinset`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.mem_freeVarFinset_iff`.
- `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.liftTermStep`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.bind`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.substFree`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.relabelFree`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.substSingle`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.instantiate`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.instantiate₀`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.closeVar`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.allClosure`.
- `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.bind_var`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.bind_bind`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.bind_congr`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.substFree_var`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.substFree_substFree`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.substFree_congr`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.substSingle_self`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.substSingle_of_not_mem`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.substSingle_instantiate₀_var`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.substFree_instantiate`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.substFree_instantiate₀`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.instantiate_closeVar`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.instantiate₀_closeVar`.
- `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.toFirstOrderFormula`.

## References

- Cecylia Rauszer, *Model theory for an extension of intuitionistic logic*, Studia Logica (1977),
  DOI: `10.1007/bf02121116`.
- Dirk van Dalen, *Logic and Structure*, Universitext, Springer (1980),
  DOI: `10.1007/978-1-4471-4558-5`.
-/

public section

universe uL vL uα uβ uγ uδ

namespace PaperLib.BiIntFirstOrder

open FirstOrder Language

/-! ### First-Order Bi-Intuitionistic Syntax and Derived Connectives -/

/-- Locally nameless bounded formulas of first-order bi-intuitionistic logic over a language `L`
with free variables indexed by `α` and `n` bound variables in scope indexed by `Fin n`. -/
inductive BiIntBoundedFormula (L : FirstOrder.Language.{uL, vL}) (α : Type uα) :
    ℕ → Type (max uL vL uα)
  /-- Falsum constant `⊥`. -/
  | bot {n} : BiIntBoundedFormula L α n
  /-- Verum constant `⊤`. -/
  | top {n} : BiIntBoundedFormula L α n
  /-- Atomic relation symbol `R` applied to a tuple of terms. -/
  | rel {n l} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) : BiIntBoundedFormula L α n
  /-- Conjunction `φ ∧ ψ`. -/
  | and {n} (φ ψ : BiIntBoundedFormula L α n) : BiIntBoundedFormula L α n
  /-- Disjunction `φ ∨ ψ`. -/
  | or {n} (φ ψ : BiIntBoundedFormula L α n) : BiIntBoundedFormula L α n
  /-- Intuitionistic implication `φ → ψ`. -/
  | imp {n} (φ ψ : BiIntBoundedFormula L α n) : BiIntBoundedFormula L α n
  /-- Co-implication (exclusion / subtraction) `φ ≺ ψ`. -/
  | exc {n} (φ ψ : BiIntBoundedFormula L α n) : BiIntBoundedFormula L α n
  /-- Universal quantifier `∀ φ` binding variable `Fin.last n`. -/
  | all {n} (φ : BiIntBoundedFormula L α (n + 1)) : BiIntBoundedFormula L α n
  /-- Existential quantifier `∃ φ` binding variable `Fin.last n`. -/
  | ex {n} (φ : BiIntBoundedFormula L α (n + 1)) : BiIntBoundedFormula L α n

/-- First-order bi-intuitionistic formulas with free variables in `α` and no open bound
variables (`n = 0`). -/
abbrev BiIntFormula (L : FirstOrder.Language.{uL, vL}) (α : Type uα) : Type (max uL vL uα) :=
  BiIntBoundedFormula L α 0

namespace BiIntBoundedFormula

section Connectives
variable {L : FirstOrder.Language.{uL, vL}} {α : Type uα} {n : ℕ}
/-- `BiIntBoundedFormula L α n` is inhabited by `.bot`. -/
instance instInhabited : Inhabited (BiIntBoundedFormula L α n) := ⟨.bot⟩
/-- Syntactic falsum `bot` and verum `top` are distinct formulas. -/
theorem bot_ne_top : (bot : BiIntBoundedFormula L α n) ≠ top := nofun
/-- `BiIntBoundedFormula L α n` is nontrivial (`bot ≠ top`). -/
instance instNontrivial : Nontrivial (BiIntBoundedFormula L α n) := ⟨⟨bot, top, bot_ne_top⟩⟩
/-- Syntactic intuitionistic negation `¬ φ := φ → ⊥`. -/
@[expose] def neg (φ : BiIntBoundedFormula L α n) : BiIntBoundedFormula L α n := φ.imp .bot
/-- Definitional unfolding of `BiIntBoundedFormula.neg`. -/
lemma neg_def (φ : BiIntBoundedFormula L α n) : φ.neg = φ.imp .bot := rfl
/-- Syntactic negation `BiIntBoundedFormula.neg` is injective. -/
@[simp, grind =] lemma neg_inj {φ ψ : BiIntBoundedFormula L α n} : φ.neg = ψ.neg ↔ φ = ψ :=
  ⟨fun h ↦ (imp.inj h).1, congrArg neg⟩
/-- Syntactic bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
@[expose] def biimp (φ ψ : BiIntBoundedFormula L α n) : BiIntBoundedFormula L α n :=
  (φ.imp ψ).and (ψ.imp φ)
/-- Definitional unfolding of `BiIntBoundedFormula.biimp`. -/
lemma biimp_def (φ ψ : BiIntBoundedFormula L α n) :
    φ.biimp ψ = (φ.imp ψ).and (ψ.imp φ) := rfl
/-- Syntactic bi-implication `BiIntBoundedFormula.biimp` is injective in both arguments. -/
@[simp, grind =] lemma biimp_inj {φ₁ ψ₁ φ₂ ψ₂ : BiIntBoundedFormula L α n} :
    φ₁.biimp ψ₁ = φ₂.biimp ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ :=
  ⟨fun h ↦ let h₁ := (and.inj h).1; ⟨(imp.inj h₁).1, (imp.inj h₁).2⟩,
   fun ⟨h₁, h₂⟩ ↦ by subst h₁; subst h₂; rfl⟩
/-- Finite right-folded conjunction over a list of formulas, defaulting to `.top`. -/
@[expose]
def bigAnd (l : List (BiIntBoundedFormula L α n)) : BiIntBoundedFormula L α n := l.foldr .and .top
/-- Definitional unfolding of `BiIntBoundedFormula.bigAnd`. -/
lemma bigAnd_def (l : List (BiIntBoundedFormula L α n)) : bigAnd l = l.foldr .and .top := rfl
/-- The empty `bigAnd` is syntactic verum `.top`. -/
@[simp, grind =] lemma bigAnd_nil : bigAnd ([] : List (BiIntBoundedFormula L α n)) = .top := rfl
/-- Cons equation for `BiIntBoundedFormula.bigAnd`. -/
@[simp, grind =] lemma bigAnd_cons (φ : BiIntBoundedFormula L α n)
    (l : List (BiIntBoundedFormula L α n)) : bigAnd (φ :: l) = φ.and (bigAnd l) := rfl
/-- Finite right-folded disjunction over a list of formulas, defaulting to `.bot`. -/
@[expose]
def bigOr (l : List (BiIntBoundedFormula L α n)) : BiIntBoundedFormula L α n := l.foldr .or .bot
/-- Definitional unfolding of `BiIntBoundedFormula.bigOr`. -/
lemma bigOr_def (l : List (BiIntBoundedFormula L α n)) : bigOr l = l.foldr .or .bot := rfl
/-- The empty `bigOr` is syntactic falsum `.bot`. -/
@[simp, grind =] lemma bigOr_nil : bigOr ([] : List (BiIntBoundedFormula L α n)) = .bot := rfl
/-- Cons equation for `BiIntBoundedFormula.bigOr`. -/
@[simp, grind =] lemma bigOr_cons (φ : BiIntBoundedFormula L α n)
    (l : List (BiIntBoundedFormula L α n)) : bigOr (φ :: l) = φ.or (bigOr l) := rfl
end Connectives

/-! ### Formula Complexity and Intuitionistic Fragment -/

section ComplexityAndFragment
variable {L : FirstOrder.Language.{uL, vL}} {α : Type uα} {n : ℕ}
/-- Structural connective-and-quantifier complexity of a `BiIntBoundedFormula`. -/
@[expose]
def complexity : ∀ {n}, BiIntBoundedFormula L α n → ℕ
  | _, .bot | _, .top | _, .rel _ _ => 0
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ | _, .exc φ ψ => φ.complexity + ψ.complexity + 1
  | _, .all φ | _, .ex φ => φ.complexity + 1
/-- Falsum `bot` has complexity `0`. -/
@[simp, grind =] lemma complexity_bot : (bot : BiIntBoundedFormula L α n).complexity = 0 := rfl
/-- Verum `top` has complexity `0`. -/
@[simp, grind =] lemma complexity_top : (top : BiIntBoundedFormula L α n).complexity = 0 := rfl
/-- Atomic relation formulas have complexity `0`. -/
@[simp, grind =] lemma complexity_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) : (rel R ts).complexity = 0 := rfl
/-- Complexity of a conjunction `φ.and ψ`. -/
@[simp, grind =] lemma complexity_and (φ ψ : BiIntBoundedFormula L α n) :
    (φ.and ψ).complexity = φ.complexity + ψ.complexity + 1 := rfl
/-- Complexity of a disjunction `φ.or ψ`. -/
@[simp, grind =] lemma complexity_or (φ ψ : BiIntBoundedFormula L α n) :
    (φ.or ψ).complexity = φ.complexity + ψ.complexity + 1 := rfl
/-- Complexity of an implication `φ.imp ψ`. -/
@[simp, grind =] lemma complexity_imp (φ ψ : BiIntBoundedFormula L α n) :
    (φ.imp ψ).complexity = φ.complexity + ψ.complexity + 1 := rfl
/-- Complexity of a co-implication `φ.exc ψ`. -/
@[simp, grind =] lemma complexity_exc (φ ψ : BiIntBoundedFormula L α n) :
    (φ.exc ψ).complexity = φ.complexity + ψ.complexity + 1 := rfl
/-- Complexity of a universal quantification `φ.all`. -/
@[simp, grind =] lemma complexity_all (φ : BiIntBoundedFormula L α (n + 1)) :
    φ.all.complexity = φ.complexity + 1 := rfl
/-- Complexity of an existential quantification `φ.ex`. -/
@[simp, grind =] lemma complexity_ex (φ : BiIntBoundedFormula L α (n + 1)) :
    φ.ex.complexity = φ.complexity + 1 := rfl
/-- Complexity of syntactic negation `φ.neg`. -/
@[simp, grind =] lemma complexity_neg (φ : BiIntBoundedFormula L α n) :
    φ.neg.complexity = φ.complexity + 1 := rfl
/-- Complexity of syntactic bi-implication `φ.biimp ψ`. -/
@[simp, grind =] lemma complexity_biimp (φ ψ : BiIntBoundedFormula L α n) :
    (φ.biimp ψ).complexity = 2 * (φ.complexity + ψ.complexity) + 3 := by
  simp only [biimp_def, complexity_and, complexity_imp]; omega
/-- Predicate characterizing intuitionistic (`exc`-free) bi-intuitionistic formulas. -/
@[expose] def IsIntuitionistic : ∀ {n}, BiIntBoundedFormula L α n → Prop
  | _, .bot | _, .top | _, .rel _ _ => True
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ => φ.IsIntuitionistic ∧ ψ.IsIntuitionistic
  | _, .exc _ _ => False
  | _, .all φ | _, .ex φ => φ.IsIntuitionistic
/-- Falsum `bot` is intuitionistic. -/
@[simp, grind =] lemma isIntuitionistic_bot :
    (bot : BiIntBoundedFormula L α n).IsIntuitionistic ↔ True := Iff.rfl
/-- Verum `top` is intuitionistic. -/
@[simp, grind =] lemma isIntuitionistic_top :
    (top : BiIntBoundedFormula L α n).IsIntuitionistic ↔ True := Iff.rfl
/-- Every atomic relation formula is intuitionistic. -/
@[simp, grind =] lemma isIntuitionistic_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) : (rel R ts).IsIntuitionistic ↔ True := Iff.rfl
/-- A conjunction `φ.and ψ` is intuitionistic iff both conjuncts are intuitionistic. -/
@[simp, grind =] lemma isIntuitionistic_and (φ ψ : BiIntBoundedFormula L α n) :
    (φ.and ψ).IsIntuitionistic ↔ φ.IsIntuitionistic ∧ ψ.IsIntuitionistic := Iff.rfl
/-- A disjunction `φ.or ψ` is intuitionistic iff both disjuncts are intuitionistic. -/
@[simp, grind =] lemma isIntuitionistic_or (φ ψ : BiIntBoundedFormula L α n) :
    (φ.or ψ).IsIntuitionistic ↔ φ.IsIntuitionistic ∧ ψ.IsIntuitionistic := Iff.rfl
/-- An implication `φ.imp ψ` is intuitionistic iff both components are intuitionistic. -/
@[simp, grind =] lemma isIntuitionistic_imp (φ ψ : BiIntBoundedFormula L α n) :
    (φ.imp ψ).IsIntuitionistic ↔ φ.IsIntuitionistic ∧ ψ.IsIntuitionistic := Iff.rfl
/-- No co-implication `φ.exc ψ` is intuitionistic. -/
@[simp, grind =] lemma isIntuitionistic_exc (φ ψ : BiIntBoundedFormula L α n) :
    (φ.exc ψ).IsIntuitionistic ↔ False := Iff.rfl
/-- Universal quantification `φ.all` is intuitionistic iff `φ` is intuitionistic. -/
@[simp, grind =] lemma isIntuitionistic_all (φ : BiIntBoundedFormula L α (n + 1)) :
    φ.all.IsIntuitionistic ↔ φ.IsIntuitionistic := Iff.rfl
/-- Existential quantification `φ.ex` is intuitionistic iff `φ` is intuitionistic. -/
@[simp, grind =] lemma isIntuitionistic_ex (φ : BiIntBoundedFormula L α (n + 1)) :
    φ.ex.IsIntuitionistic ↔ φ.IsIntuitionistic := Iff.rfl
/-- Syntactic negation `φ.neg` is intuitionistic iff `φ` is intuitionistic. -/
@[simp, grind =] lemma isIntuitionistic_neg (φ : BiIntBoundedFormula L α n) :
    φ.neg.IsIntuitionistic ↔ φ.IsIntuitionistic := by simp [neg_def]
/-- Syntactic bi-implication `φ.biimp ψ` is intuitionistic iff both `φ` and `ψ` are. -/
@[simp, grind =] lemma isIntuitionistic_biimp (φ ψ : BiIntBoundedFormula L α n) :
    (φ.biimp ψ).IsIntuitionistic ↔ φ.IsIntuitionistic ∧ ψ.IsIntuitionistic := by
  simp [biimp_def, and_comm]
/-- A finite conjunction `bigAnd l` is intuitionistic iff every formula in `l` is. -/
@[simp, grind =] lemma isIntuitionistic_bigAnd (l : List (BiIntBoundedFormula L α n)) :
    (bigAnd l).IsIntuitionistic ↔ ∀ φ ∈ l, φ.IsIntuitionistic := by
  induction l with | nil => simp | cons φ l ih => simp [ih]
/-- A finite disjunction `bigOr l` is intuitionistic iff every formula in `l` is. -/
@[simp, grind =] lemma isIntuitionistic_bigOr (l : List (BiIntBoundedFormula L α n)) :
    (bigOr l).IsIntuitionistic ↔ ∀ φ ∈ l, φ.IsIntuitionistic := by
  induction l with | nil => simp | cons φ l ih => simp [ih]
/-- Positive witness: there exists an intuitionistic (`exc`-free) formula. -/
theorem exists_isIntuitionistic : ∃ φ : BiIntBoundedFormula L α n, φ.IsIntuitionistic :=
  ⟨.top, by simp⟩
/-- Negative witness: there exists a formula outside the intuitionistic fragment. -/
theorem exists_not_isIntuitionistic : ∃ φ : BiIntBoundedFormula L α n, ¬ φ.IsIntuitionistic :=
  ⟨.exc .bot .bot, by simp⟩
end ComplexityAndFragment

/-! ### Variable Support -/

section Variables
variable {L : FirstOrder.Language.{uL, vL}} {α : Type uα} {β : Type uβ}
  {γ : Type uγ} {δ : Type uδ} {n : ℕ}
/-- The set of variables occurring in a first-order term `t : L.Term γ`. -/
@[expose]
def termVarSet : L.Term γ → Set γ
  | .var x => {x}
  | .func _ ts => ⋃ i, termVarSet (ts i)
/-- Variable set of a variable term `Term.var x` is `{x}`. -/
@[simp, grind =] lemma termVarSet_var (x : γ) : termVarSet (.var x : L.Term γ) = {x} := rfl
/-- Variable set of a function application `Term.func f ts`. -/
@[simp, grind =] lemma termVarSet_func {l : ℕ} (f : L.Functions l) (ts : Fin l → L.Term γ) :
    termVarSet (.func f ts) = ⋃ i, termVarSet (ts i) := rfl
/-- The set of left-summand variables occurring in a term `t : L.Term (γ ⊕ δ)`. -/
@[expose]
def termVarSetLeft : L.Term (γ ⊕ δ) → Set γ
  | .var (.inl x) => {x}
  | .var (.inr _) => ∅
  | .func _ ts => ⋃ i, termVarSetLeft (ts i)
/-- Left variable set of `Term.var (Sum.inl x)` is `{x}`. -/
@[simp, grind =] lemma termVarSetLeft_var_inl (x : γ) :
    termVarSetLeft (.var (.inl x) : L.Term (γ ⊕ δ)) = {x} := rfl
/-- Left variable set of `Term.var (Sum.inr y)` is `∅`. -/
@[simp, grind =] lemma termVarSetLeft_var_inr (y : δ) :
    termVarSetLeft (.var (.inr y) : L.Term (γ ⊕ δ)) = ∅ := rfl
/-- Left variable set of `Term.func f ts`. -/
@[simp, grind =] lemma termVarSetLeft_func {l : ℕ} (f : L.Functions l)
    (ts : Fin l → L.Term (γ ⊕ δ)) :
    termVarSetLeft (.func f ts) = ⋃ i, termVarSetLeft (ts i) := rfl
/-- `x ∈ termVarSetLeft t` if and only if `Sum.inl x ∈ termVarSet t`. -/
theorem mem_termVarSetLeft_iff {t : L.Term (γ ⊕ δ)} {x : γ} :
    x ∈ termVarSetLeft t ↔ Sum.inl x ∈ termVarSet t := by
  induction t with | var y => cases y <;> simp | func _ ts ih => simp [ih]
/-- Membership in `termVarSet (t.relabel f)`. -/
@[simp] theorem mem_termVarSet_relabel {t : L.Term γ} {f : γ → δ} {y : δ} :
    y ∈ termVarSet (t.relabel f) ↔ ∃ x ∈ termVarSet t, f x = y := by
  induction t with
  | var x => simp [eq_comm]
  | func _ ts ih =>
    simp only [Term.relabel, termVarSet_func, Set.mem_iUnion, ih]
    exact ⟨fun ⟨i, x, hx, h⟩ ↦ ⟨x, ⟨i, hx⟩, h⟩, fun ⟨x, ⟨i, hx⟩, h⟩ ↦ ⟨i, x, hx, h⟩⟩
/-- Membership in `termVarSetLeft (t.relabel f)`. -/
@[simp] theorem mem_termVarSetLeft_relabel {t : L.Term γ} {f : γ → β ⊕ δ} {b : β} :
    b ∈ termVarSetLeft (t.relabel f) ↔ ∃ x ∈ termVarSet t, f x = Sum.inl b := by
  simp [mem_termVarSetLeft_iff]
/-- Left variable set of `t.relabel Sum.inl` coincides with `termVarSet t`. -/
@[simp, grind =] theorem termVarSetLeft_relabel_sumInl (t : L.Term γ) :
    termVarSetLeft (t.relabel (Sum.inl : γ → γ ⊕ δ)) = termVarSet t := by
  ext x; simp
/-- Relabelling only the right summand preserves `termVarSetLeft`. -/
@[simp, grind =] theorem termVarSetLeft_relabel_sumMap {ε : Type*} (t : L.Term (γ ⊕ δ))
    (g : δ → ε) : termVarSetLeft (t.relabel (Sum.map id g)) = termVarSetLeft t := by
  ext b
  simp only [mem_termVarSetLeft_relabel]
  constructor
  · rintro ⟨x, hx, hfx⟩
    cases x with
    | inl x' =>
      simp only [Sum.map_inl, id_eq, Sum.inl.injEq] at hfx
      subst hfx; exact mem_termVarSetLeft_iff.mpr hx
    | inr y => simp at hfx
  · intro hb; exact ⟨Sum.inl b, mem_termVarSetLeft_iff.mp hb, rfl⟩
/-- Membership in `termVarSet (t.subst σ)`. -/
@[simp] theorem mem_termVarSet_subst {t : L.Term γ} {σ : γ → L.Term δ} {y : δ} :
    y ∈ termVarSet (t.subst σ) ↔ ∃ x ∈ termVarSet t, y ∈ termVarSet (σ x) := by
  induction t with
  | var x => simp
  | func _ ts ih =>
    simp only [Term.subst, termVarSet_func, Set.mem_iUnion, ih]
    exact ⟨fun ⟨i, x, hx, h⟩ ↦ ⟨x, ⟨i, hx⟩, h⟩, fun ⟨x, ⟨i, hx⟩, h⟩ ↦ ⟨i, x, hx, h⟩⟩
/-- Membership in `termVarSetLeft (t.subst σ)`. -/
@[simp] theorem mem_termVarSetLeft_subst {t : L.Term γ} {σ : γ → L.Term (β ⊕ δ)} {b : β} :
    b ∈ termVarSetLeft (t.subst σ) ↔ ∃ x ∈ termVarSet t, b ∈ termVarSetLeft (σ x) := by
  simp [mem_termVarSetLeft_iff]
/-- Congruence of `Term.relabel` on `termVarSet`. -/
theorem term_relabel_congr {t : L.Term γ} {f₁ f₂ : γ → δ}
    (h : ∀ x ∈ termVarSet t, f₁ x = f₂ x) : t.relabel f₁ = t.relabel f₂ := by
  induction t with
  | var x => exact congrArg Term.var (h x (Set.mem_singleton x))
  | func f ts ih =>
    exact congrArg (Term.func f) (funext fun i ↦ ih i fun x hx ↦ h x (Set.mem_iUnion.mpr ⟨i, hx⟩))
/-- Congruence of `Term.subst` on `termVarSet`. -/
theorem term_subst_congr {t : L.Term γ} {σ₁ σ₂ : γ → L.Term δ}
    (h : ∀ x ∈ termVarSet t, σ₁ x = σ₂ x) : t.subst σ₁ = t.subst σ₂ := by
  induction t with
  | var x => exact h x (Set.mem_singleton x)
  | func f ts ih =>
    exact congrArg (Term.func f) (funext fun i ↦ ih i fun x hx ↦ h x (Set.mem_iUnion.mpr ⟨i, hx⟩))
/-- Bridge between Mathlib's `Term.varFinset` and `termVarSet`. -/
theorem mem_varFinset_iff_mem_termVarSet [DecidableEq γ] {t : L.Term γ} {x : γ} :
    x ∈ t.varFinset ↔ x ∈ termVarSet t := by
  induction t with | var y => simp | func _ ts ih => simp [ih]
/-- Bridge between Mathlib's `Term.varFinsetLeft` and `termVarSetLeft`. -/
theorem mem_varFinsetLeft_iff_mem_termVarSetLeft [DecidableEq γ] {t : L.Term (γ ⊕ δ)} {x : γ} :
    x ∈ t.varFinsetLeft ↔ x ∈ termVarSetLeft t := by
  induction t with | var y => cases y <;> simp | func _ ts ih => simp [ih]
/-- Set of free variables occurring in a `BiIntBoundedFormula`. -/
@[expose]
def freeVarSet : ∀ {n}, BiIntBoundedFormula L α n → Set α
  | _, .bot | _, .top => ∅
  | _, .rel _ ts => ⋃ i, termVarSetLeft (ts i)
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ | _, .exc φ ψ => φ.freeVarSet ∪ ψ.freeVarSet
  | _, .all φ | _, .ex φ => φ.freeVarSet
/-- Free variables of `bot`. -/
@[simp, grind =] lemma freeVarSet_bot : (bot : BiIntBoundedFormula L α n).freeVarSet = ∅ := rfl
/-- Free variables of `top`. -/
@[simp, grind =] lemma freeVarSet_top : (top : BiIntBoundedFormula L α n).freeVarSet = ∅ := rfl
/-- Free variables of `rel R ts`. -/
@[simp, grind =] lemma freeVarSet_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) : (rel R ts).freeVarSet = ⋃ i, termVarSetLeft (ts i) := rfl
/-- Free variables of `φ.and ψ`. -/
@[simp, grind =] lemma freeVarSet_and (φ ψ : BiIntBoundedFormula L α n) :
    (φ.and ψ).freeVarSet = φ.freeVarSet ∪ ψ.freeVarSet := rfl
/-- Free variables of `φ.or ψ`. -/
@[simp, grind =] lemma freeVarSet_or (φ ψ : BiIntBoundedFormula L α n) :
    (φ.or ψ).freeVarSet = φ.freeVarSet ∪ ψ.freeVarSet := rfl
/-- Free variables of `φ.imp ψ`. -/
@[simp, grind =] lemma freeVarSet_imp (φ ψ : BiIntBoundedFormula L α n) :
    (φ.imp ψ).freeVarSet = φ.freeVarSet ∪ ψ.freeVarSet := rfl
/-- Free variables of `φ.exc ψ`. -/
@[simp, grind =] lemma freeVarSet_exc (φ ψ : BiIntBoundedFormula L α n) :
    (φ.exc ψ).freeVarSet = φ.freeVarSet ∪ ψ.freeVarSet := rfl
/-- Free variables of `φ.all`. -/
@[simp, grind =] lemma freeVarSet_all (φ : BiIntBoundedFormula L α (n + 1)) :
    φ.all.freeVarSet = φ.freeVarSet := rfl
/-- Free variables of `φ.ex`. -/
@[simp, grind =] lemma freeVarSet_ex (φ : BiIntBoundedFormula L α (n + 1)) :
    φ.ex.freeVarSet = φ.freeVarSet := rfl
/-- Free variables of `φ.neg`. -/
@[simp, grind =] lemma freeVarSet_neg (φ : BiIntBoundedFormula L α n) :
    φ.neg.freeVarSet = φ.freeVarSet := by simp [neg_def]
/-- Free variables of `φ.biimp ψ`. -/
@[simp, grind =] lemma freeVarSet_biimp (φ ψ : BiIntBoundedFormula L α n) :
    (φ.biimp ψ).freeVarSet = φ.freeVarSet ∪ ψ.freeVarSet := by simp [biimp_def, Set.union_comm]
/-- Free variables of `bigAnd l`. -/
@[simp, grind =] lemma freeVarSet_bigAnd (l : List (BiIntBoundedFormula L α n)) :
    (bigAnd l).freeVarSet = ⋃ φ ∈ l, φ.freeVarSet := by
  induction l with | nil => simp | cons φ l ih => simp [ih]
/-- Free variables of `bigOr l`. -/
@[simp, grind =] lemma freeVarSet_bigOr (l : List (BiIntBoundedFormula L α n)) :
    (bigOr l).freeVarSet = ⋃ φ ∈ l, φ.freeVarSet := by
  induction l with | nil => simp | cons φ l ih => simp [ih]
/-- `Finset` of free variables occurring in a `BiIntBoundedFormula`, using `Term.varFinsetLeft`
on atomic relations. -/
@[expose]
def freeVarFinset [DecidableEq α] : ∀ {n}, BiIntBoundedFormula L α n → Finset α
  | _, .bot | _, .top => ∅
  | _, .rel _ ts => Finset.univ.biUnion fun i ↦ (ts i).varFinsetLeft
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ | _, .exc φ ψ => φ.freeVarFinset ∪ ψ.freeVarFinset
  | _, .all φ | _, .ex φ => φ.freeVarFinset
/-- Free variable finset of `bot`. -/
@[simp, grind =] lemma freeVarFinset_bot [DecidableEq α] :
    (bot : BiIntBoundedFormula L α n).freeVarFinset = ∅ := rfl
/-- Free variable finset of `top`. -/
@[simp, grind =] lemma freeVarFinset_top [DecidableEq α] :
    (top : BiIntBoundedFormula L α n).freeVarFinset = ∅ := rfl
/-- Free variable finset of `rel R ts`. -/
@[simp, grind =] lemma freeVarFinset_rel [DecidableEq α] {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).freeVarFinset = Finset.univ.biUnion fun i ↦ (ts i).varFinsetLeft := rfl
/-- Free variable finset of `φ.and ψ`. -/
@[simp, grind =] lemma freeVarFinset_and [DecidableEq α] (φ ψ : BiIntBoundedFormula L α n) :
    (φ.and ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := rfl
/-- Free variable finset of `φ.or ψ`. -/
@[simp, grind =] lemma freeVarFinset_or [DecidableEq α] (φ ψ : BiIntBoundedFormula L α n) :
    (φ.or ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := rfl
/-- Free variable finset of `φ.imp ψ`. -/
@[simp, grind =] lemma freeVarFinset_imp [DecidableEq α] (φ ψ : BiIntBoundedFormula L α n) :
    (φ.imp ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := rfl
/-- Free variable finset of `φ.exc ψ`. -/
@[simp, grind =] lemma freeVarFinset_exc [DecidableEq α] (φ ψ : BiIntBoundedFormula L α n) :
    (φ.exc ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := rfl
/-- Free variable finset of `φ.all`. -/
@[simp, grind =] lemma freeVarFinset_all [DecidableEq α] (φ : BiIntBoundedFormula L α (n + 1)) :
    φ.all.freeVarFinset = φ.freeVarFinset := rfl
/-- Free variable finset of `φ.ex`. -/
@[simp, grind =] lemma freeVarFinset_ex [DecidableEq α] (φ : BiIntBoundedFormula L α (n + 1)) :
    φ.ex.freeVarFinset = φ.freeVarFinset := rfl
/-- Free variable finset of `φ.neg`. -/
@[simp, grind =] lemma freeVarFinset_neg [DecidableEq α] (φ : BiIntBoundedFormula L α n) :
    φ.neg.freeVarFinset = φ.freeVarFinset := by simp [neg_def]
/-- Free variable finset of `φ.biimp ψ`. -/
@[simp, grind =] lemma freeVarFinset_biimp [DecidableEq α] (φ ψ : BiIntBoundedFormula L α n) :
    (φ.biimp ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  simp [biimp_def, Finset.union_comm]
/-- Membership in `freeVarFinset` coincides with membership in `freeVarSet`. -/
theorem mem_freeVarFinset_iff [DecidableEq α] {φ : BiIntBoundedFormula L α n} {a : α} :
    a ∈ φ.freeVarFinset ↔ a ∈ φ.freeVarSet := by
  induction φ with
  | bot | top => simp
  | rel _ ts => simp [mem_varFinsetLeft_iff_mem_termVarSetLeft]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | exc _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih]
end Variables

/-! ### Simultaneous Capture-Avoiding Substitution and Specializations -/

section Substitution
variable {L : FirstOrder.Language.{uL, vL}}
  {α : Type uα} {β : Type uβ} {γ : Type uγ} {m n k : ℕ}
/-- Lifts a term over `β ⊕ Fin n` under one additional quantifier binder by shifting bound
indices via `Fin.castSucc`, keeping `Fin.last n` fresh. -/
@[expose]
def liftTermStep (t : L.Term (β ⊕ Fin n)) : L.Term (β ⊕ Fin (n + 1)) :=
  t.relabel (Sum.map id Fin.castSucc)
/-- Definitional unfolding of `BiIntBoundedFormula.liftTermStep`. -/
lemma liftTermStep_def (t : L.Term (β ⊕ Fin n)) :
    liftTermStep t = t.relabel (Sum.map id Fin.castSucc) := rfl
/-- `liftTermStep` fixes free variables `Term.var (Sum.inl b)`. -/
@[simp, grind =] lemma liftTermStep_var_inl (b : β) :
    liftTermStep (L := L) (.var (.inl b) : L.Term (β ⊕ Fin n)) = .var (.inl b) := rfl
/-- `liftTermStep` shifts bound variables `Term.var (Sum.inr i)` by `Fin.castSucc`. -/
@[simp, grind =] lemma liftTermStep_var_inr (i : Fin n) :
    liftTermStep (L := L) (.var (.inr i) : L.Term (β ⊕ Fin n)) = .var (.inr i.castSucc) := rfl
/-- `liftTermStep` fixes terms containing no bound variables. -/
@[simp, grind =] lemma liftTermStep_relabel_sumInl (t : L.Term β) :
    liftTermStep (n := n) (t.relabel Sum.inl) = t.relabel Sum.inl := by
  simp [liftTermStep_def, Function.comp_def]
/-- `liftTermStep` preserves left (free) variables of a term. -/
@[simp, grind =] lemma termVarSetLeft_liftTermStep (t : L.Term (β ⊕ Fin n)) :
    termVarSetLeft (liftTermStep t) = termVarSetLeft t :=
  termVarSetLeft_relabel_sumMap t Fin.castSucc
private lemma liftTermStep_subst (t : L.Term (β ⊕ Fin n))
    (σ : β → L.Term (γ ⊕ Fin k)) (τ : Fin n → L.Term (γ ⊕ Fin k)) :
    (liftTermStep t).subst
        (Sum.elim (liftTermStep ∘ σ)
          (Fin.snoc (fun i ↦ liftTermStep (τ i)) (.var (.inr (Fin.last k))))) =
      liftTermStep (t.subst (Sum.elim σ τ)) := by
  rw [liftTermStep_def, liftTermStep_def, Term.subst_relabel, Term.relabel_subst]
  congr 1; funext x; cases x <;> simp [liftTermStep_def]
private lemma snoc_var_castSucc_last :
    Fin.snoc (fun i : Fin n ↦ (Term.var (.inr i.castSucc) : L.Term (β ⊕ Fin (n + 1))))
        (.var (.inr (Fin.last n))) = Term.var ∘ Sum.inr := by
  funext j
  induction j using Fin.lastCases with | last => simp | cast i => simp
/-- Simultaneous capture-avoiding substitution `φ.bind σ τ` replacing free variables `α` by `σ`
and bound variables `Fin m` by `τ`. -/
@[expose]
def bind :
    ∀ {m n : ℕ}, (α → L.Term (β ⊕ Fin n)) → (Fin m → L.Term (β ⊕ Fin n)) →
      BiIntBoundedFormula L α m → BiIntBoundedFormula L β n
  | _, _, _, _, .bot => .bot
  | _, _, _, _, .top => .top
  | _, _, σ, τ, .rel R ts => .rel R fun i ↦ (ts i).subst (Sum.elim σ τ)
  | _, _, σ, τ, .and φ ψ => (φ.bind σ τ).and (ψ.bind σ τ)
  | _, _, σ, τ, .or φ ψ => (φ.bind σ τ).or (ψ.bind σ τ)
  | _, _, σ, τ, .imp φ ψ => (φ.bind σ τ).imp (ψ.bind σ τ)
  | _, _, σ, τ, .exc φ ψ => (φ.bind σ τ).exc (ψ.bind σ τ)
  | _, _, σ, τ, .all φ =>
    .all (φ.bind (liftTermStep ∘ σ)
      (Fin.snoc (fun i ↦ liftTermStep (τ i)) (.var (.inr (Fin.last _)))))
  | _, _, σ, τ, .ex φ =>
    .ex (φ.bind (liftTermStep ∘ σ)
      (Fin.snoc (fun i ↦ liftTermStep (τ i)) (.var (.inr (Fin.last _)))))
/-- Simultaneous substitution on `bot`. -/
@[simp, grind =] lemma bind_bot (σ : α → L.Term (β ⊕ Fin n)) (τ : Fin m → L.Term (β ⊕ Fin n)) :
    (bot : BiIntBoundedFormula L α m).bind σ τ = bot := rfl
/-- Simultaneous substitution on `top`. -/
@[simp, grind =] lemma bind_top (σ : α → L.Term (β ⊕ Fin n)) (τ : Fin m → L.Term (β ⊕ Fin n)) :
    (top : BiIntBoundedFormula L α m).bind σ τ = top := rfl
/-- Simultaneous substitution on `rel R ts`. -/
@[simp, grind =] lemma bind_rel (σ : α → L.Term (β ⊕ Fin n)) (τ : Fin m → L.Term (β ⊕ Fin n))
    {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin m)) :
    (rel R ts).bind σ τ = rel R fun i ↦ (ts i).subst (Sum.elim σ τ) := rfl
/-- Simultaneous substitution on `φ.and ψ`. -/
@[simp, grind =] lemma bind_and (σ : α → L.Term (β ⊕ Fin n)) (τ : Fin m → L.Term (β ⊕ Fin n))
    (φ ψ : BiIntBoundedFormula L α m) : (φ.and ψ).bind σ τ = (φ.bind σ τ).and (ψ.bind σ τ) := rfl
/-- Simultaneous substitution on `φ.or ψ`. -/
@[simp, grind =] lemma bind_or (σ : α → L.Term (β ⊕ Fin n)) (τ : Fin m → L.Term (β ⊕ Fin n))
    (φ ψ : BiIntBoundedFormula L α m) : (φ.or ψ).bind σ τ = (φ.bind σ τ).or (ψ.bind σ τ) := rfl
/-- Simultaneous substitution on `φ.imp ψ`. -/
@[simp, grind =] lemma bind_imp (σ : α → L.Term (β ⊕ Fin n)) (τ : Fin m → L.Term (β ⊕ Fin n))
    (φ ψ : BiIntBoundedFormula L α m) : (φ.imp ψ).bind σ τ = (φ.bind σ τ).imp (ψ.bind σ τ) := rfl
/-- Simultaneous substitution on `φ.exc ψ`. -/
@[simp, grind =] lemma bind_exc (σ : α → L.Term (β ⊕ Fin n)) (τ : Fin m → L.Term (β ⊕ Fin n))
    (φ ψ : BiIntBoundedFormula L α m) : (φ.exc ψ).bind σ τ = (φ.bind σ τ).exc (ψ.bind σ τ) := rfl
/-- Simultaneous substitution on `φ.all`. -/
@[simp, grind =] lemma bind_all (σ : α → L.Term (β ⊕ Fin n)) (τ : Fin m → L.Term (β ⊕ Fin n))
    (φ : BiIntBoundedFormula L α (m + 1)) :
    φ.all.bind σ τ = .all (φ.bind (liftTermStep ∘ σ)
      (Fin.snoc (fun i ↦ liftTermStep (τ i)) (.var (.inr (Fin.last n))))) := rfl
/-- Simultaneous substitution on `φ.ex`. -/
@[simp, grind =] lemma bind_ex (σ : α → L.Term (β ⊕ Fin n)) (τ : Fin m → L.Term (β ⊕ Fin n))
    (φ : BiIntBoundedFormula L α (m + 1)) :
    φ.ex.bind σ τ = .ex (φ.bind (liftTermStep ∘ σ)
      (Fin.snoc (fun i ↦ liftTermStep (τ i)) (.var (.inr (Fin.last n))))) := rfl
/-- Simultaneous substitution on `φ.neg`. -/
@[simp, grind =] lemma bind_neg (σ : α → L.Term (β ⊕ Fin n)) (τ : Fin m → L.Term (β ⊕ Fin n))
    (φ : BiIntBoundedFormula L α m) : φ.neg.bind σ τ = (φ.bind σ τ).neg := rfl
/-- Simultaneous substitution on `φ.biimp ψ`. -/
@[simp, grind =] lemma bind_biimp (σ : α → L.Term (β ⊕ Fin n)) (τ : Fin m → L.Term (β ⊕ Fin n))
    (φ ψ : BiIntBoundedFormula L α m) :
    (φ.biimp ψ).bind σ τ = (φ.bind σ τ).biimp (ψ.bind σ τ) := rfl
/-- Simultaneous substitution on `bigAnd l`. -/
@[simp, grind =] lemma bind_bigAnd (σ : α → L.Term (β ⊕ Fin n)) (τ : Fin m → L.Term (β ⊕ Fin n))
    (l : List (BiIntBoundedFormula L α m)) : (bigAnd l).bind σ τ = bigAnd (l.map (bind σ τ)) := by
  induction l with | nil => rfl | cons φ l ih => simp [ih]
/-- Simultaneous substitution on `bigOr l`. -/
@[simp, grind =] lemma bind_bigOr (σ : α → L.Term (β ⊕ Fin n)) (τ : Fin m → L.Term (β ⊕ Fin n))
    (l : List (BiIntBoundedFormula L α m)) : (bigOr l).bind σ τ = bigOr (l.map (bind σ τ)) := by
  induction l with | nil => rfl | cons φ l ih => simp [ih]
/-- Simultaneous substitution of free variables `α` by `σ : α → L.Term β`. -/
@[expose]
def substFree (σ : α → L.Term β) (φ : BiIntBoundedFormula L α n) : BiIntBoundedFormula L β n :=
  φ.bind (fun a ↦ (σ a).relabel Sum.inl) (Term.var ∘ Sum.inr)
/-- Definitional unfolding of `BiIntBoundedFormula.substFree`. -/
lemma substFree_def (σ : α → L.Term β) (φ : BiIntBoundedFormula L α n) :
    φ.substFree σ = φ.bind (fun a ↦ (σ a).relabel Sum.inl) (Term.var ∘ Sum.inr) := rfl
private lemma liftTermStep_comp_relabel_sumInl (σ : α → L.Term β) :
    liftTermStep (n := n) ∘ (fun a ↦ (σ a).relabel Sum.inl) =
      fun a ↦ (σ a).relabel Sum.inl := by
  funext a; exact liftTermStep_relabel_sumInl (σ a)
/-- Free-variable substitution on `bot`. -/
@[simp, grind =] lemma substFree_bot (σ : α → L.Term β) :
    (bot : BiIntBoundedFormula L α n).substFree σ = bot := rfl
/-- Free-variable substitution on `top`. -/
@[simp, grind =] lemma substFree_top (σ : α → L.Term β) :
    (top : BiIntBoundedFormula L α n).substFree σ = top := rfl
/-- Free-variable substitution on `rel R ts`. -/
@[simp, grind =] lemma substFree_rel (σ : α → L.Term β) {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) : (rel R ts).substFree σ =
      rel R fun i ↦ (ts i).subst (Sum.elim (fun a ↦ (σ a).relabel Sum.inl) (Term.var ∘ Sum.inr)) :=
  rfl
/-- Free-variable substitution on `φ.and ψ`. -/
@[simp, grind =] lemma substFree_and (σ : α → L.Term β) (φ ψ : BiIntBoundedFormula L α n) :
    (φ.and ψ).substFree σ = (φ.substFree σ).and (ψ.substFree σ) := rfl
/-- Free-variable substitution on `φ.or ψ`. -/
@[simp, grind =] lemma substFree_or (σ : α → L.Term β) (φ ψ : BiIntBoundedFormula L α n) :
    (φ.or ψ).substFree σ = (φ.substFree σ).or (ψ.substFree σ) := rfl
/-- Free-variable substitution on `φ.imp ψ`. -/
@[simp, grind =] lemma substFree_imp (σ : α → L.Term β) (φ ψ : BiIntBoundedFormula L α n) :
    (φ.imp ψ).substFree σ = (φ.substFree σ).imp (ψ.substFree σ) := rfl
/-- Free-variable substitution on `φ.exc ψ`. -/
@[simp, grind =] lemma substFree_exc (σ : α → L.Term β) (φ ψ : BiIntBoundedFormula L α n) :
    (φ.exc ψ).substFree σ = (φ.substFree σ).exc (ψ.substFree σ) := rfl
/-- Free-variable substitution commutes with `all`. -/
@[simp, grind =] lemma substFree_all (σ : α → L.Term β) (φ : BiIntBoundedFormula L α (n + 1)) :
    φ.all.substFree σ = (φ.substFree σ).all := by
  simp [substFree_def, liftTermStep_comp_relabel_sumInl, snoc_var_castSucc_last]
/-- Free-variable substitution commutes with `ex`. -/
@[simp, grind =] lemma substFree_ex (σ : α → L.Term β) (φ : BiIntBoundedFormula L α (n + 1)) :
    φ.ex.substFree σ = (φ.substFree σ).ex := by
  simp [substFree_def, liftTermStep_comp_relabel_sumInl, snoc_var_castSucc_last]
/-- Free-variable substitution commutes with `neg`. -/
@[simp, grind =] lemma substFree_neg (σ : α → L.Term β) (φ : BiIntBoundedFormula L α n) :
    φ.neg.substFree σ = (φ.substFree σ).neg := rfl
/-- Free-variable substitution commutes with `biimp`. -/
@[simp, grind =] lemma substFree_biimp (σ : α → L.Term β) (φ ψ : BiIntBoundedFormula L α n) :
    (φ.biimp ψ).substFree σ = (φ.substFree σ).biimp (ψ.substFree σ) := rfl
/-- Free-variable substitution commutes with `bigAnd`. -/
@[simp, grind =] lemma substFree_bigAnd (σ : α → L.Term β)
    (l : List (BiIntBoundedFormula L α n)) :
    (bigAnd l).substFree σ = bigAnd (l.map (substFree σ)) := bind_bigAnd _ _ l
/-- Free-variable substitution commutes with `bigOr`. -/
@[simp, grind =] lemma substFree_bigOr (σ : α → L.Term β)
    (l : List (BiIntBoundedFormula L α n)) :
    (bigOr l).substFree σ = bigOr (l.map (substFree σ)) := bind_bigOr _ _ l
/-- Relabelling of free variables along `f : α → β`. -/
@[expose]
def relabelFree (f : α → β) (φ : BiIntBoundedFormula L α n) : BiIntBoundedFormula L β n :=
  φ.substFree (Term.var ∘ f)
/-- Definitional unfolding of `BiIntBoundedFormula.relabelFree`. -/
lemma relabelFree_def (f : α → β) (φ : BiIntBoundedFormula L α n) :
    φ.relabelFree f = φ.substFree (Term.var ∘ f) := rfl
/-- Free-variable relabelling on `bot`. -/
@[simp, grind =] lemma relabelFree_bot (f : α → β) :
    (bot : BiIntBoundedFormula L α n).relabelFree f = bot := rfl
/-- Free-variable relabelling on `top`. -/
@[simp, grind =] lemma relabelFree_top (f : α → β) :
    (top : BiIntBoundedFormula L α n).relabelFree f = top := rfl
/-- Free-variable relabelling on `rel R ts`. -/
@[simp, grind =] lemma relabelFree_rel (f : α → β) {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).relabelFree f = rel R fun i ↦ (ts i).relabel (Sum.map f id) := by
  simp only [relabelFree_def, substFree_rel, Function.comp_apply, Term.relabel_eq_subst]
  congr 1; funext i; congr 1; funext x; cases x <;> rfl
/-- Free-variable relabelling on `φ.and ψ`. -/
@[simp, grind =] lemma relabelFree_and (f : α → β) (φ ψ : BiIntBoundedFormula L α n) :
    (φ.and ψ).relabelFree f = (φ.relabelFree f).and (ψ.relabelFree f) := rfl
/-- Free-variable relabelling on `φ.or ψ`. -/
@[simp, grind =] lemma relabelFree_or (f : α → β) (φ ψ : BiIntBoundedFormula L α n) :
    (φ.or ψ).relabelFree f = (φ.relabelFree f).or (ψ.relabelFree f) := rfl
/-- Free-variable relabelling on `φ.imp ψ`. -/
@[simp, grind =] lemma relabelFree_imp (f : α → β) (φ ψ : BiIntBoundedFormula L α n) :
    (φ.imp ψ).relabelFree f = (φ.relabelFree f).imp (ψ.relabelFree f) := rfl
/-- Free-variable relabelling on `φ.exc ψ`. -/
@[simp, grind =] lemma relabelFree_exc (f : α → β) (φ ψ : BiIntBoundedFormula L α n) :
    (φ.exc ψ).relabelFree f = (φ.relabelFree f).exc (ψ.relabelFree f) := rfl
/-- Free-variable relabelling commutes with `all`. -/
@[simp, grind =] lemma relabelFree_all (f : α → β) (φ : BiIntBoundedFormula L α (n + 1)) :
    φ.all.relabelFree f = (φ.relabelFree f).all := substFree_all _ φ
/-- Free-variable relabelling commutes with `ex`. -/
@[simp, grind =] lemma relabelFree_ex (f : α → β) (φ : BiIntBoundedFormula L α (n + 1)) :
    φ.ex.relabelFree f = (φ.relabelFree f).ex := substFree_ex _ φ
/-- Free-variable relabelling commutes with `neg`. -/
@[simp, grind =] lemma relabelFree_neg (f : α → β) (φ : BiIntBoundedFormula L α n) :
    φ.neg.relabelFree f = (φ.relabelFree f).neg := rfl
/-- Free-variable relabelling commutes with `biimp`. -/
@[simp, grind =] lemma relabelFree_biimp (f : α → β) (φ ψ : BiIntBoundedFormula L α n) :
    (φ.biimp ψ).relabelFree f = (φ.relabelFree f).biimp (ψ.relabelFree f) := rfl
/-- Single-variable free substitution `φ.substSingle x t` replacing `x : α` with `t : L.Term α`. -/
@[expose]
def substSingle [DecidableEq α] (x : α) (t : L.Term α) (φ : BiIntBoundedFormula L α n) :
    BiIntBoundedFormula L α n :=
  φ.substFree (Function.update Term.var x t)
/-- Definitional unfolding of `BiIntBoundedFormula.substSingle`. -/
lemma substSingle_def [DecidableEq α] (x : α) (t : L.Term α) (φ : BiIntBoundedFormula L α n) :
    φ.substSingle x t = φ.substFree (Function.update Term.var x t) := rfl
/-- Single-variable substitution on `bot`. -/
@[simp, grind =] lemma substSingle_bot [DecidableEq α] (x : α) (t : L.Term α) :
    (bot : BiIntBoundedFormula L α n).substSingle x t = bot := rfl
/-- Single-variable substitution on `top`. -/
@[simp, grind =] lemma substSingle_top [DecidableEq α] (x : α) (t : L.Term α) :
    (top : BiIntBoundedFormula L α n).substSingle x t = top := rfl
/-- Single-variable substitution on `rel R ts`. -/
@[simp, grind =] lemma substSingle_rel [DecidableEq α] (x : α) (t : L.Term α) {l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).substSingle x t = rel R fun i ↦
      (ts i).subst (Sum.elim (Function.update (Term.var ∘ Sum.inl) x (t.relabel Sum.inl))
        (Term.var ∘ Sum.inr)) := by
  simp only [substSingle_def, substFree_rel]
  congr 1; funext i; congr 1; funext s
  cases s with
  | inl a => by_cases ha : a = x <;> simp [Function.update, ha]
  | inr j => rfl
/-- Single-variable substitution on `φ.and ψ`. -/
@[simp, grind =] lemma substSingle_and [DecidableEq α] (x : α) (t : L.Term α)
    (φ ψ : BiIntBoundedFormula L α n) :
    (φ.and ψ).substSingle x t = (φ.substSingle x t).and (ψ.substSingle x t) := rfl
/-- Single-variable substitution on `φ.or ψ`. -/
@[simp, grind =] lemma substSingle_or [DecidableEq α] (x : α) (t : L.Term α)
    (φ ψ : BiIntBoundedFormula L α n) :
    (φ.or ψ).substSingle x t = (φ.substSingle x t).or (ψ.substSingle x t) := rfl
/-- Single-variable substitution on `φ.imp ψ`. -/
@[simp, grind =] lemma substSingle_imp [DecidableEq α] (x : α) (t : L.Term α)
    (φ ψ : BiIntBoundedFormula L α n) :
    (φ.imp ψ).substSingle x t = (φ.substSingle x t).imp (ψ.substSingle x t) := rfl
/-- Single-variable substitution on `φ.exc ψ`. -/
@[simp, grind =] lemma substSingle_exc [DecidableEq α] (x : α) (t : L.Term α)
    (φ ψ : BiIntBoundedFormula L α n) :
    (φ.exc ψ).substSingle x t = (φ.substSingle x t).exc (ψ.substSingle x t) := rfl
/-- Single-variable substitution commutes with `all`. -/
@[simp, grind =] lemma substSingle_all [DecidableEq α] (x : α) (t : L.Term α)
    (φ : BiIntBoundedFormula L α (n + 1)) : φ.all.substSingle x t = (φ.substSingle x t).all :=
  substFree_all _ φ
/-- Single-variable substitution commutes with `ex`. -/
@[simp, grind =] lemma substSingle_ex [DecidableEq α] (x : α) (t : L.Term α)
    (φ : BiIntBoundedFormula L α (n + 1)) : φ.ex.substSingle x t = (φ.substSingle x t).ex :=
  substFree_ex _ φ
/-- Single-variable substitution commutes with `neg`. -/
@[simp, grind =] lemma substSingle_neg [DecidableEq α] (x : α) (t : L.Term α)
    (φ : BiIntBoundedFormula L α n) : φ.neg.substSingle x t = (φ.substSingle x t).neg := rfl
/-- Single-variable substitution commutes with `biimp`. -/
@[simp, grind =] lemma substSingle_biimp [DecidableEq α] (x : α) (t : L.Term α)
    (φ ψ : BiIntBoundedFormula L α n) :
    (φ.biimp ψ).substSingle x t = (φ.substSingle x t).biimp (ψ.substSingle x t) := rfl
/-- Instantiation of the outermost bound variable `Fin.last n` in
`φ : BiIntBoundedFormula L α (n + 1)` by a term `t : L.Term (α ⊕ Fin n)`. -/
@[expose]
def instantiate (φ : BiIntBoundedFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    BiIntBoundedFormula L α n :=
  φ.bind (Term.var ∘ Sum.inl) (Fin.snoc (Term.var ∘ Sum.inr) t)
/-- Definitional unfolding of `BiIntBoundedFormula.instantiate`. -/
lemma instantiate_def (φ : BiIntBoundedFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    φ.instantiate t = φ.bind (Term.var ∘ Sum.inl) (Fin.snoc (Term.var ∘ Sum.inr) t) := rfl
/-- Instantiation on `bot`. -/
@[simp, grind =] lemma instantiate_bot (t : L.Term (α ⊕ Fin n)) :
    (bot : BiIntBoundedFormula L α (n + 1)).instantiate t = bot := rfl
/-- Instantiation on `top`. -/
@[simp, grind =] lemma instantiate_top (t : L.Term (α ⊕ Fin n)) :
    (top : BiIntBoundedFormula L α (n + 1)).instantiate t = top := rfl
/-- Instantiation on `rel R ts`. -/
@[simp, grind =] lemma instantiate_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin (n + 1))) (t : L.Term (α ⊕ Fin n)) :
    (rel R ts).instantiate t = rel R fun i ↦
      (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) (Fin.snoc (Term.var ∘ Sum.inr) t)) := rfl
/-- Instantiation on `φ.and ψ`. -/
@[simp, grind =] lemma instantiate_and (φ ψ : BiIntBoundedFormula L α (n + 1))
    (t : L.Term (α ⊕ Fin n)) : (φ.and ψ).instantiate t = (φ.instantiate t).and (ψ.instantiate t) :=
  rfl
/-- Instantiation on `φ.or ψ`. -/
@[simp, grind =] lemma instantiate_or (φ ψ : BiIntBoundedFormula L α (n + 1))
    (t : L.Term (α ⊕ Fin n)) : (φ.or ψ).instantiate t = (φ.instantiate t).or (ψ.instantiate t) :=
  rfl
/-- Instantiation on `φ.imp ψ`. -/
@[simp, grind =] lemma instantiate_imp (φ ψ : BiIntBoundedFormula L α (n + 1))
    (t : L.Term (α ⊕ Fin n)) : (φ.imp ψ).instantiate t = (φ.instantiate t).imp (ψ.instantiate t) :=
  rfl
/-- Instantiation on `φ.exc ψ`. -/
@[simp, grind =] lemma instantiate_exc (φ ψ : BiIntBoundedFormula L α (n + 1))
    (t : L.Term (α ⊕ Fin n)) : (φ.exc ψ).instantiate t = (φ.instantiate t).exc (ψ.instantiate t) :=
  rfl
/-- Instantiation commutes with `neg`. -/
@[simp, grind =] lemma instantiate_neg (φ : BiIntBoundedFormula L α (n + 1))
    (t : L.Term (α ⊕ Fin n)) : φ.neg.instantiate t = (φ.instantiate t).neg := rfl
/-- Instantiation commutes with `biimp`. -/
@[simp, grind =] lemma instantiate_biimp (φ ψ : BiIntBoundedFormula L α (n + 1))
    (t : L.Term (α ⊕ Fin n)) :
    (φ.biimp ψ).instantiate t = (φ.instantiate t).biimp (ψ.instantiate t) := rfl
/-- Instantiation of the sole bound variable of `φ : BiIntBoundedFormula L α 1` by `t`. -/
@[expose]
def instantiate₀ (φ : BiIntBoundedFormula L α 1) (t : L.Term α) : BiIntFormula L α :=
  φ.instantiate (t.relabel Sum.inl)
/-- Definitional unfolding of `BiIntBoundedFormula.instantiate₀`. -/
lemma instantiate₀_def (φ : BiIntBoundedFormula L α 1) (t : L.Term α) :
    φ.instantiate₀ t = φ.instantiate (t.relabel Sum.inl) := rfl
private lemma snoc_fin_zero (u : L.Term (α ⊕ Fin 0)) :
    Fin.snoc (Term.var ∘ Sum.inr : Fin 0 → L.Term (α ⊕ Fin 0)) u = fun _ ↦ u := by
  funext j; rw [Fin.eq_zero j]; exact Fin.snoc_last _ _
/-- Zero-context instantiation on `bot`. -/
@[simp, grind =] lemma instantiate₀_bot (t : L.Term α) :
    (bot : BiIntBoundedFormula L α 1).instantiate₀ t = bot := rfl
/-- Zero-context instantiation on `top`. -/
@[simp, grind =] lemma instantiate₀_top (t : L.Term α) :
    (top : BiIntBoundedFormula L α 1).instantiate₀ t = top := rfl
/-- Zero-context instantiation on `rel R ts`. -/
@[simp, grind =] lemma instantiate₀_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin 1)) (t : L.Term α) :
    (rel R ts).instantiate₀ t =
      rel R fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) (fun _ ↦ t.relabel Sum.inl)) := by
  rw [instantiate₀_def, instantiate_rel, snoc_fin_zero]
/-- Zero-context instantiation on `φ.and ψ`. -/
@[simp, grind =] lemma instantiate₀_and (φ ψ : BiIntBoundedFormula L α 1) (t : L.Term α) :
    (φ.and ψ).instantiate₀ t = (φ.instantiate₀ t).and (ψ.instantiate₀ t) := rfl
/-- Zero-context instantiation on `φ.or ψ`. -/
@[simp, grind =] lemma instantiate₀_or (φ ψ : BiIntBoundedFormula L α 1) (t : L.Term α) :
    (φ.or ψ).instantiate₀ t = (φ.instantiate₀ t).or (ψ.instantiate₀ t) := rfl
/-- Zero-context instantiation on `φ.imp ψ`. -/
@[simp, grind =] lemma instantiate₀_imp (φ ψ : BiIntBoundedFormula L α 1) (t : L.Term α) :
    (φ.imp ψ).instantiate₀ t = (φ.instantiate₀ t).imp (ψ.instantiate₀ t) := rfl
/-- Zero-context instantiation on `φ.exc ψ`. -/
@[simp, grind =] lemma instantiate₀_exc (φ ψ : BiIntBoundedFormula L α 1) (t : L.Term α) :
    (φ.exc ψ).instantiate₀ t = (φ.instantiate₀ t).exc (ψ.instantiate₀ t) := rfl
/-- Zero-context instantiation commutes with `neg`. -/
@[simp, grind =] lemma instantiate₀_neg (φ : BiIntBoundedFormula L α 1) (t : L.Term α) :
    φ.neg.instantiate₀ t = (φ.instantiate₀ t).neg := rfl
/-- Zero-context instantiation commutes with `biimp`. -/
@[simp, grind =] lemma instantiate₀_biimp (φ ψ : BiIntBoundedFormula L α 1) (t : L.Term α) :
    (φ.biimp ψ).instantiate₀ t = (φ.instantiate₀ t).biimp (ψ.instantiate₀ t) := rfl
/-- Abstracts a free variable `x : α` into the outermost bound variable `Fin.last n`,
shifting existing bound variables by `Fin.castSucc`. -/
@[expose]
def closeVar [DecidableEq α] (x : α) (φ : BiIntBoundedFormula L α n) :
    BiIntBoundedFormula L α (n + 1) :=
  φ.bind (Function.update (Term.var ∘ Sum.inl) x (.var (.inr (Fin.last n))))
    (Term.var ∘ Sum.inr ∘ Fin.castSucc)
/-- Definitional unfolding of `BiIntBoundedFormula.closeVar`. -/
lemma closeVar_def [DecidableEq α] (x : α) (φ : BiIntBoundedFormula L α n) :
    φ.closeVar x =
      φ.bind (Function.update (Term.var ∘ Sum.inl) x (.var (.inr (Fin.last n))))
        (Term.var ∘ Sum.inr ∘ Fin.castSucc) := rfl
/-- Variable abstraction on `bot`. -/
@[simp, grind =] lemma closeVar_bot [DecidableEq α] (x : α) :
    (bot : BiIntBoundedFormula L α n).closeVar x = bot := rfl
/-- Variable abstraction on `top`. -/
@[simp, grind =] lemma closeVar_top [DecidableEq α] (x : α) :
    (top : BiIntBoundedFormula L α n).closeVar x = top := rfl
/-- Variable abstraction on `rel R ts`. -/
@[simp, grind =] lemma closeVar_rel [DecidableEq α] (x : α) {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).closeVar x = rel R fun i ↦
      (ts i).subst (Sum.elim (Function.update (Term.var ∘ Sum.inl) x (.var (.inr (Fin.last n))))
        (Term.var ∘ Sum.inr ∘ Fin.castSucc)) := rfl
/-- Variable abstraction on `φ.and ψ`. -/
@[simp, grind =] lemma closeVar_and [DecidableEq α] (x : α) (φ ψ : BiIntBoundedFormula L α n) :
    (φ.and ψ).closeVar x = (φ.closeVar x).and (ψ.closeVar x) := rfl
/-- Variable abstraction on `φ.or ψ`. -/
@[simp, grind =] lemma closeVar_or [DecidableEq α] (x : α) (φ ψ : BiIntBoundedFormula L α n) :
    (φ.or ψ).closeVar x = (φ.closeVar x).or (ψ.closeVar x) := rfl
/-- Variable abstraction on `φ.imp ψ`. -/
@[simp, grind =] lemma closeVar_imp [DecidableEq α] (x : α) (φ ψ : BiIntBoundedFormula L α n) :
    (φ.imp ψ).closeVar x = (φ.closeVar x).imp (ψ.closeVar x) := rfl
/-- Variable abstraction on `φ.exc ψ`. -/
@[simp, grind =] lemma closeVar_exc [DecidableEq α] (x : α) (φ ψ : BiIntBoundedFormula L α n) :
    (φ.exc ψ).closeVar x = (φ.closeVar x).exc (ψ.closeVar x) := rfl
/-- Variable abstraction commutes with `neg`. -/
@[simp, grind =] lemma closeVar_neg [DecidableEq α] (x : α) (φ : BiIntBoundedFormula L α n) :
    φ.neg.closeVar x = (φ.closeVar x).neg := rfl
/-- Variable abstraction commutes with `biimp`. -/
@[simp, grind =] lemma closeVar_biimp [DecidableEq α] (x : α) (φ ψ : BiIntBoundedFormula L α n) :
    (φ.biimp ψ).closeVar x = (φ.closeVar x).biimp (ψ.closeVar x) := rfl
/-- Universal closure of `φ : BiIntFormula L α` over `xs : List α`
(`[x, y]` gives `∀ x, ∀ y, φ`). -/
@[expose]
def allClosure [DecidableEq α] (xs : List α) (φ : BiIntFormula L α) : BiIntFormula L α :=
  xs.foldr (fun x ψ ↦ (ψ.closeVar x).all) φ
/-- Definitional unfolding of `BiIntBoundedFormula.allClosure`. -/
lemma allClosure_def [DecidableEq α] (xs : List α) (φ : BiIntFormula L α) :
    φ.allClosure xs = xs.foldr (fun x ψ ↦ (ψ.closeVar x).all) φ := rfl
/-- Empty universal closure leaves `φ` unchanged. -/
@[simp, grind =] lemma allClosure_nil [DecidableEq α] (φ : BiIntFormula L α) :
    φ.allClosure [] = φ := rfl
/-- Cons equation for `BiIntBoundedFormula.allClosure`. -/
@[simp, grind =] lemma allClosure_cons [DecidableEq α] (x : α) (xs : List α)
    (φ : BiIntFormula L α) : φ.allClosure (x :: xs) = ((φ.allClosure xs).closeVar x).all := rfl
end Substitution

/-! ### Substitution Algebra, Invariants, and Variable Laws -/

section Laws
variable {L : FirstOrder.Language.{uL, vL}}
  {α : Type uα} {β : Type uβ} {γ : Type uγ} {m n k : ℕ}
private lemma liftTermStep_comp_var_sumInl :
    liftTermStep (L := L) (n := n) ∘ (Term.var ∘ Sum.inl : α → L.Term (α ⊕ Fin n)) =
      Term.var ∘ Sum.inl := rfl
/-- Identity law for simultaneous substitution `bind`. -/
@[simp, grind =] theorem bind_var (φ : BiIntBoundedFormula L α n) :
    φ.bind (Term.var ∘ Sum.inl) (Term.var ∘ Sum.inr) = φ := by
  induction φ with
  | bot | top => rfl
  | rel R ts => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | exc _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [liftTermStep_comp_var_sumInl, snoc_var_castSucc_last, ih]
/-- Associativity / composition law for simultaneous substitution `bind`. -/
theorem bind_bind (φ : BiIntBoundedFormula L α m)
    (σ₁ : α → L.Term (β ⊕ Fin n)) (τ₁ : Fin m → L.Term (β ⊕ Fin n))
    (σ₂ : β → L.Term (γ ⊕ Fin k)) (τ₂ : Fin n → L.Term (γ ⊕ Fin k)) :
    (φ.bind σ₁ τ₁).bind σ₂ τ₂ =
      φ.bind (fun a ↦ (σ₁ a).subst (Sum.elim σ₂ τ₂))
        (fun i ↦ (τ₁ i).subst (Sum.elim σ₂ τ₂)) := by
  induction φ generalizing n k with
  | bot | top => rfl
  | rel R ts =>
    simp only [bind_rel]
    congr 1; funext i; rw [Term.subst_subst]; congr 1; funext x; cases x <;> rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | exc _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih =>
    simp only [bind_all, bind_ex]
    congr 1; rw [ih]; congr 1
    · funext a; exact liftTermStep_subst (σ₁ a) σ₂ τ₂
    · funext j
      induction j using Fin.lastCases with
      | last => simp
      | cast i => simp only [Fin.snoc_castSucc]; exact liftTermStep_subst (τ₁ i) σ₂ τ₂
/-- Congruence law for `bind` on free and bound variable maps. -/
theorem bind_congr {φ : BiIntBoundedFormula L α m}
    {σ₁ σ₂ : α → L.Term (β ⊕ Fin n)} {τ₁ τ₂ : Fin m → L.Term (β ⊕ Fin n)}
    (hσ : ∀ a ∈ φ.freeVarSet, σ₁ a = σ₂ a) (hτ : ∀ i, τ₁ i = τ₂ i) :
    φ.bind σ₁ τ₁ = φ.bind σ₂ τ₂ := by
  induction φ generalizing n with
  | bot | top => rfl
  | rel R ts =>
    simp only [bind_rel]
    congr 1; funext i
    refine term_subst_congr fun x hx ↦ ?_
    cases x with
    | inl a => exact hσ a (Set.mem_iUnion.mpr ⟨i, mem_termVarSetLeft_iff.mpr hx⟩)
    | inr j => exact hτ j
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | exc _ _ ih₁ ih₂ =>
    simp [ih₁ (fun a ha ↦ hσ a (Or.inl ha)) hτ, ih₂ (fun a ha ↦ hσ a (Or.inr ha)) hτ]
  | all _ ih | ex _ ih =>
    simp only [bind_all, bind_ex]
    congr 1
    refine ih (fun a ha ↦ congrArg liftTermStep (hσ a ha)) fun j ↦ ?_
    induction j using Fin.lastCases with | last => simp | cast i => simp [hτ i]
/-- Identity law for `substFree`. -/
@[simp, grind =] theorem substFree_var (φ : BiIntBoundedFormula L α n) :
    φ.substFree Term.var = φ :=
  bind_var φ
/-- Composition law for `substFree`. -/
theorem substFree_substFree (φ : BiIntBoundedFormula L α n)
    (σ₁ : α → L.Term β) (σ₂ : β → L.Term γ) :
    (φ.substFree σ₁).substFree σ₂ = φ.substFree (fun a ↦ (σ₁ a).subst σ₂) := by
  simp only [substFree_def, bind_bind]
  congr 1; funext a; rw [Term.subst_relabel, Term.relabel_subst]; rfl
/-- Congruence law for `substFree` restricted to `φ.freeVarSet`. -/
theorem substFree_congr {φ : BiIntBoundedFormula L α n} {σ₁ σ₂ : α → L.Term β}
    (h : ∀ a ∈ φ.freeVarSet, σ₁ a = σ₂ a) : φ.substFree σ₁ = φ.substFree σ₂ :=
  bind_congr (fun a ha ↦ congrArg (Term.relabel Sum.inl) (h a ha)) (fun _ ↦ rfl)
/-- Identity law for `relabelFree`. -/
@[simp, grind =] theorem relabelFree_id (φ : BiIntBoundedFormula L α n) :
    φ.relabelFree id = φ :=
  substFree_var φ
/-- Composition law for `relabelFree`. -/
theorem relabelFree_relabelFree (φ : BiIntBoundedFormula L α n) (f : α → β) (g : β → γ) :
    (φ.relabelFree f).relabelFree g = φ.relabelFree (g ∘ f) := by
  simp [relabelFree_def, substFree_substFree, Function.comp_def]
/-- Congruence law for `relabelFree` restricted to `φ.freeVarSet`. -/
theorem relabelFree_congr {φ : BiIntBoundedFormula L α n} {f₁ f₂ : α → β}
    (h : ∀ a ∈ φ.freeVarSet, f₁ a = f₂ a) : φ.relabelFree f₁ = φ.relabelFree f₂ :=
  substFree_congr fun a ha ↦ congrArg Term.var (h a ha)
/-- Substituting a free variable `x` by `Term.var x` leaves `φ` unchanged. -/
@[simp, grind =] theorem substSingle_self [DecidableEq α] (x : α)
    (φ : BiIntBoundedFormula L α n) : φ.substSingle x (.var x) = φ := by
  simp [substSingle_def]
/-- Substituting a variable `x ∉ φ.freeVarSet` leaves `φ` unchanged. -/
theorem substSingle_of_not_mem [DecidableEq α] {x : α} {φ : BiIntBoundedFormula L α n}
    (hx : x ∉ φ.freeVarSet) (t : L.Term α) : φ.substSingle x t = φ := by
  rw [substSingle_def]
  refine (substFree_congr fun a ha ↦ ?_).trans (substFree_var φ)
  by_cases hax : a = x
  · exact (hx (hax ▸ ha)).elim
  · simp [Function.update, hax]
/-- Free-variable substitution commutes with bound-variable instantiation `instantiate`. -/
theorem substFree_instantiate (φ : BiIntBoundedFormula L α (n + 1))
    (t : L.Term (α ⊕ Fin n)) (σ : α → L.Term β) :
    (φ.instantiate t).substFree σ = (φ.substFree σ).instantiate
      (t.subst (Sum.elim (fun a ↦ (σ a).relabel Sum.inl) (Term.var ∘ Sum.inr))) := by
  simp only [instantiate_def, substFree_def, bind_bind]
  congr 1
  · funext a
    simp [Term.relabel_eq_subst]; rfl
  · funext j; induction j using Fin.lastCases with | last => simp | cast i => simp
/-- Free-variable substitution commutes with zero-context instantiation `instantiate₀`. -/
theorem substFree_instantiate₀ (φ : BiIntBoundedFormula L α 1)
    (t : L.Term α) (σ : α → L.Term β) :
    (φ.instantiate₀ t).substFree σ = (φ.substFree σ).instantiate₀ (t.subst σ) := by
  rw [instantiate₀_def, substFree_instantiate, instantiate₀_def]
  congr 1; rw [Term.subst_relabel, Term.relabel_subst]; rfl
/-- Instantiating the sole bound variable of `φ` with a fresh variable `y ∉ φ.freeVarSet` and
then replacing `y` by `t` is the same as directly instantiating `φ` with `t`. -/
theorem substSingle_instantiate₀_var [DecidableEq α] (φ : BiIntBoundedFormula L α 1)
    {y : α} (hy : y ∉ φ.freeVarSet) (t : L.Term α) :
    (φ.instantiate₀ (.var y)).substSingle y t = φ.instantiate₀ t := by
  rw [substSingle_def, substFree_instantiate₀, ← substSingle_def, substSingle_of_not_mem hy]
  simp
/-- Instantiating `φ.closeVar x` with `t : L.Term (α ⊕ Fin n)` replaces `x` by `t`. -/
theorem instantiate_closeVar [DecidableEq α] (x : α) (φ : BiIntBoundedFormula L α n)
    (t : L.Term (α ⊕ Fin n)) : (φ.closeVar x).instantiate t =
      φ.bind (Function.update (Term.var ∘ Sum.inl) x t) (Term.var ∘ Sum.inr) := by
  simp only [closeVar_def, instantiate_def, bind_bind]
  congr 1
  · funext a; by_cases ha : a = x <;> simp [ha]
  · funext i; simp
/-- Instantiating `φ.closeVar x` with `t.relabel Sum.inl` equals `φ.substSingle x t`. -/
theorem instantiate_closeVar_inl [DecidableEq α] (x : α) (φ : BiIntBoundedFormula L α n)
    (t : L.Term α) : (φ.closeVar x).instantiate (t.relabel Sum.inl) = φ.substSingle x t := by
  rw [instantiate_closeVar, substSingle_def, substFree_def]
  congr 1; funext a; by_cases ha : a = x <;> simp [ha]
/-- Instantiating `φ.closeVar x` on a zero-context formula with `t` equals `φ.substSingle x t`. -/
theorem instantiate₀_closeVar [DecidableEq α] (x : α) (φ : BiIntFormula L α) (t : L.Term α) :
    (φ.closeVar x).instantiate₀ t = φ.substSingle x t :=
  instantiate_closeVar_inl x φ t
/-- Instantiating `φ.closeVar x` with `Term.var x` recovers `φ`. -/
@[simp, grind =] theorem instantiate₀_closeVar_var [DecidableEq α] (x : α)
    (φ : BiIntFormula L α) : (φ.closeVar x).instantiate₀ (.var x) = φ := by
  rw [instantiate₀_closeVar, substSingle_self]
/-- Abstracting a fresh variable `y ∉ φ.freeVarSet` after instantiating with `y` recovers `φ`. -/
theorem closeVar_instantiate_var [DecidableEq α] {y : α} (φ : BiIntBoundedFormula L α (n + 1))
    (hy : y ∉ φ.freeVarSet) : (φ.instantiate (.var (.inl y))).closeVar y = φ := by
  rw [instantiate_def, closeVar_def, bind_bind]
  refine (bind_congr ?_ ?_).trans (bind_var φ)
  · intro a ha
    have hay : a ≠ y := fun h ↦ hy (h ▸ ha)
    simp only [Function.comp_apply, Term.subst, Sum.elim_inl, Function.update_of_ne hay]
  · intro j
    induction j using Fin.lastCases with
    | last => simp only [Fin.snoc_last, Term.subst, Sum.elim_inl, Function.update_self]; rfl
    | cast i => simp only [Fin.snoc_castSucc, Function.comp_apply, Term.subst, Sum.elim_inr]
/-- Zero-context abstraction after fresh-variable instantiation recovers `φ`. -/
theorem closeVar_instantiate₀_var [DecidableEq α] {y : α} (φ : BiIntBoundedFormula L α 1)
    (hy : y ∉ φ.freeVarSet) : (φ.instantiate₀ (.var y)).closeVar y = φ :=
  closeVar_instantiate_var φ hy
/-- Simultaneous substitution `bind` preserves structural complexity. -/
@[simp, grind =] theorem complexity_bind (φ : BiIntBoundedFormula L α m)
    (σ : α → L.Term (β ⊕ Fin n)) (τ : Fin m → L.Term (β ⊕ Fin n)) :
    (φ.bind σ τ).complexity = φ.complexity := by
  induction φ generalizing n with
  | bot | top | rel => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | exc _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih]
/-- Free-variable substitution `substFree` preserves structural complexity. -/
@[simp, grind =] theorem complexity_substFree (φ : BiIntBoundedFormula L α n) (σ : α → L.Term β) :
    (φ.substFree σ).complexity = φ.complexity := complexity_bind φ _ _
/-- Free-variable relabelling `relabelFree` preserves structural complexity. -/
@[simp, grind =] theorem complexity_relabelFree (φ : BiIntBoundedFormula L α n) (f : α → β) :
    (φ.relabelFree f).complexity = φ.complexity := complexity_substFree φ _
/-- Single-variable substitution `substSingle` preserves structural complexity. -/
@[simp, grind =] theorem complexity_substSingle [DecidableEq α] (x : α) (t : L.Term α)
    (φ : BiIntBoundedFormula L α n) : (φ.substSingle x t).complexity = φ.complexity :=
  complexity_substFree φ _
/-- Bound-variable instantiation `instantiate` preserves structural complexity. -/
@[simp, grind =] theorem complexity_instantiate (φ : BiIntBoundedFormula L α (n + 1))
    (t : L.Term (α ⊕ Fin n)) : (φ.instantiate t).complexity = φ.complexity :=
  complexity_bind φ _ _
/-- Zero-context instantiation `instantiate₀` preserves structural complexity. -/
@[simp, grind =] theorem complexity_instantiate₀ (φ : BiIntBoundedFormula L α 1) (t : L.Term α) :
    (φ.instantiate₀ t).complexity = φ.complexity := complexity_instantiate φ _
/-- Variable abstraction `closeVar` preserves structural complexity. -/
@[simp, grind =] theorem complexity_closeVar [DecidableEq α] (x : α)
    (φ : BiIntBoundedFormula L α n) : (φ.closeVar x).complexity = φ.complexity :=
  complexity_bind φ _ _
/-- Universal closure `allClosure xs` increases complexity by `xs.length`. -/
@[simp, grind =] theorem complexity_allClosure [DecidableEq α] (xs : List α)
    (φ : BiIntFormula L α) : (φ.allClosure xs).complexity = φ.complexity + xs.length := by
  induction xs with | nil => simp | cons x xs ih => simp [ih]; omega
/-- Simultaneous substitution `bind` preserves and reflects `IsIntuitionistic`. -/
@[simp, grind =] theorem isIntuitionistic_bind (φ : BiIntBoundedFormula L α m)
    (σ : α → L.Term (β ⊕ Fin n)) (τ : Fin m → L.Term (β ⊕ Fin n)) :
    (φ.bind σ τ).IsIntuitionistic ↔ φ.IsIntuitionistic := by
  induction φ generalizing n with
  | bot | top | rel | exc => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih]
/-- Free-variable substitution `substFree` preserves and reflects `IsIntuitionistic`. -/
@[simp, grind =] theorem isIntuitionistic_substFree (φ : BiIntBoundedFormula L α n)
    (σ : α → L.Term β) : (φ.substFree σ).IsIntuitionistic ↔ φ.IsIntuitionistic :=
  isIntuitionistic_bind φ _ _
/-- Free-variable relabelling `relabelFree` preserves and reflects `IsIntuitionistic`. -/
@[simp, grind =] theorem isIntuitionistic_relabelFree (φ : BiIntBoundedFormula L α n)
    (f : α → β) : (φ.relabelFree f).IsIntuitionistic ↔ φ.IsIntuitionistic :=
  isIntuitionistic_substFree φ _
/-- Single-variable substitution `substSingle` preserves and reflects `IsIntuitionistic`. -/
@[simp, grind =] theorem isIntuitionistic_substSingle [DecidableEq α] (x : α) (t : L.Term α)
    (φ : BiIntBoundedFormula L α n) : (φ.substSingle x t).IsIntuitionistic ↔ φ.IsIntuitionistic :=
  isIntuitionistic_substFree φ _
/-- Bound-variable instantiation `instantiate` preserves and reflects `IsIntuitionistic`. -/
@[simp, grind =] theorem isIntuitionistic_instantiate (φ : BiIntBoundedFormula L α (n + 1))
    (t : L.Term (α ⊕ Fin n)) : (φ.instantiate t).IsIntuitionistic ↔ φ.IsIntuitionistic :=
  isIntuitionistic_bind φ _ _
/-- Zero-context instantiation `instantiate₀` preserves and reflects `IsIntuitionistic`. -/
@[simp, grind =] theorem isIntuitionistic_instantiate₀ (φ : BiIntBoundedFormula L α 1)
    (t : L.Term α) : (φ.instantiate₀ t).IsIntuitionistic ↔ φ.IsIntuitionistic :=
  isIntuitionistic_instantiate φ _
/-- Variable abstraction `closeVar` preserves and reflects `IsIntuitionistic`. -/
@[simp, grind =] theorem isIntuitionistic_closeVar [DecidableEq α] (x : α)
    (φ : BiIntBoundedFormula L α n) : (φ.closeVar x).IsIntuitionistic ↔ φ.IsIntuitionistic :=
  isIntuitionistic_bind φ _ _
/-- Universal closure `allClosure` preserves and reflects `IsIntuitionistic`. -/
@[simp, grind =] theorem isIntuitionistic_allClosure [DecidableEq α] (xs : List α)
    (φ : BiIntFormula L α) : (φ.allClosure xs).IsIntuitionistic ↔ φ.IsIntuitionistic := by
  induction xs with | nil => simp | cons x xs ih => simp [ih]
private lemma freeVarSet_bind_quant {ψ : BiIntBoundedFormula L α (m + 1)}
    (ih : ∀ {n : ℕ} (σ : α → L.Term (β ⊕ Fin n)) (τ : Fin (m + 1) → L.Term (β ⊕ Fin n)),
      (ψ.bind σ τ).freeVarSet ⊆
        (⋃ a ∈ ψ.freeVarSet, termVarSetLeft (σ a)) ∪ (⋃ j, termVarSetLeft (τ j)))
    (σ : α → L.Term (β ⊕ Fin n)) (τ : Fin m → L.Term (β ⊕ Fin n)) {b : β}
    (hb : b ∈ (ψ.bind (liftTermStep ∘ σ)
      (Fin.snoc (fun i ↦ liftTermStep (τ i)) (.var (.inr (Fin.last n))))).freeVarSet) :
    b ∈ (⋃ a ∈ ψ.freeVarSet, termVarSetLeft (σ a)) ∪ (⋃ i, termVarSetLeft (τ i)) := by
  rcases ih (liftTermStep ∘ σ)
      (Fin.snoc (fun i ↦ liftTermStep (τ i)) (.var (.inr (Fin.last n)))) hb with hψ | hψ
  · left
    rcases Set.mem_iUnion₂.mp hψ with ⟨a, ha, hba⟩
    simp only [Function.comp_apply, termVarSetLeft_liftTermStep] at hba
    exact Set.mem_iUnion₂.mpr ⟨a, ha, hba⟩
  · right
    rcases Set.mem_iUnion.mp hψ with ⟨j, hbj⟩
    induction j using Fin.lastCases with
    | last => simp at hbj
    | cast i =>
      simp only [Fin.snoc_castSucc, termVarSetLeft_liftTermStep] at hbj
      exact Set.mem_iUnion.mpr ⟨i, hbj⟩
/-- Upper bound on the free variables of `φ.bind σ τ`. -/
theorem freeVarSet_bind (φ : BiIntBoundedFormula L α m)
    (σ : α → L.Term (β ⊕ Fin n)) (τ : Fin m → L.Term (β ⊕ Fin n)) :
    (φ.bind σ τ).freeVarSet ⊆
      (⋃ a ∈ φ.freeVarSet, termVarSetLeft (σ a)) ∪ (⋃ i, termVarSetLeft (τ i)) := by
  induction φ generalizing n with
  | bot | top => simp
  | rel R ts =>
    intro b hb
    simp only [freeVarSet_rel, bind_rel, Set.mem_iUnion, mem_termVarSetLeft_subst] at hb
    rcases hb with ⟨i, x, hx, hbx⟩
    cases x with
    | inl a =>
      left
      exact Set.mem_iUnion₂.mpr ⟨a, Set.mem_iUnion.mpr ⟨i, mem_termVarSetLeft_iff.mpr hx⟩, hbx⟩
    | inr j => right; exact Set.mem_iUnion.mpr ⟨j, hbx⟩
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | exc _ _ ih₁ ih₂ =>
    intro b hb
    rcases hb with hb | hb
    · rcases ih₁ σ τ hb with h | h
      · rcases Set.mem_iUnion₂.mp h with ⟨a, ha, hba⟩
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨a, Or.inl ha, hba⟩)
      · exact Or.inr h
    · rcases ih₂ σ τ hb with h | h
      · rcases Set.mem_iUnion₂.mp h with ⟨a, ha, hba⟩
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨a, Or.inr ha, hba⟩)
      · exact Or.inr h
  | all _ ih | ex _ ih => intro b hb; exact freeVarSet_bind_quant ih σ τ hb
/-- Exact free-variable set for `bind` when the bound-variable substitution introduces no free
variables. -/
theorem freeVarSet_bind_of_termVarSetLeft_eq_empty (φ : BiIntBoundedFormula L α m)
    (σ : α → L.Term (β ⊕ Fin n)) (τ : Fin m → L.Term (β ⊕ Fin n))
    (hτ : ∀ i, termVarSetLeft (τ i) = ∅) :
    (φ.bind σ τ).freeVarSet = ⋃ a ∈ φ.freeVarSet, termVarSetLeft (σ a) := by
  induction φ generalizing n with
  | bot | top => simp
  | rel R ts =>
    ext b
    simp only [freeVarSet_rel, bind_rel, Set.mem_iUnion, mem_termVarSetLeft_subst]
    constructor
    · rintro ⟨i, x, hx, hbx⟩
      cases x with
      | inl a => exact ⟨a, ⟨i, mem_termVarSetLeft_iff.mpr hx⟩, hbx⟩
      | inr j => simp [hτ j] at hbx
    · rintro ⟨a, ⟨i, ha⟩, hba⟩; exact ⟨i, Sum.inl a, mem_termVarSetLeft_iff.mp ha, hba⟩
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | exc _ _ ih₁ ih₂ =>
    ext b
    simp only [freeVarSet_and, freeVarSet_or, freeVarSet_imp, freeVarSet_exc,
      bind_and, bind_or, bind_imp, bind_exc, Set.mem_union, ih₁ σ τ hτ, ih₂ σ τ hτ,
      Set.mem_iUnion, exists_prop]
    exact ⟨by rintro (⟨a, ha, hb⟩ | ⟨a, ha, hb⟩) <;> exact ⟨a, by simp [ha], hb⟩,
      fun ⟨a, ha, hb⟩ ↦ ha.elim (fun h ↦ Or.inl ⟨a, h, hb⟩) (fun h ↦ Or.inr ⟨a, h, hb⟩)⟩
  | all _ ih | ex _ ih =>
    simpa [freeVarSet_all, freeVarSet_ex, bind_all, bind_ex] using
      ih (liftTermStep ∘ σ)
        (Fin.snoc (fun i ↦ liftTermStep (τ i)) (.var (.inr (Fin.last n))))
        fun j ↦ by induction j using Fin.lastCases with | last => simp | cast i => simp [hτ i]
/-- Free variables of `φ.substFree σ`. -/
@[simp, grind =] theorem freeVarSet_substFree (φ : BiIntBoundedFormula L α n)
    (σ : α → L.Term β) : (φ.substFree σ).freeVarSet = ⋃ a ∈ φ.freeVarSet, termVarSet (σ a) := by
  rw [substFree_def, freeVarSet_bind_of_termVarSetLeft_eq_empty _ _ _ (fun _ ↦ rfl)]; simp
/-- Free variables of `φ.relabelFree f`. -/
@[simp, grind =] theorem freeVarSet_relabelFree (φ : BiIntBoundedFormula L α n) (f : α → β) :
    (φ.relabelFree f).freeVarSet = f '' φ.freeVarSet := by
  rw [relabelFree_def, freeVarSet_substFree]; ext b; simp [eq_comm]
/-- Upper bound on the free variables of `φ.instantiate t`. -/
theorem freeVarSet_instantiate (φ : BiIntBoundedFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    (φ.instantiate t).freeVarSet ⊆ φ.freeVarSet ∪ termVarSetLeft t := by
  intro a ha
  rcases freeVarSet_bind φ (Term.var ∘ Sum.inl) (Fin.snoc (Term.var ∘ Sum.inr) t) ha with h | h
  · rcases Set.mem_iUnion₂.mp h with ⟨x, hx, hax⟩
    simp only [Function.comp_apply, termVarSetLeft_var_inl, Set.mem_singleton_iff] at hax
    subst hax; exact Or.inl hx
  · rcases Set.mem_iUnion.mp h with ⟨j, haj⟩
    induction j using Fin.lastCases with
    | last => simp only [Fin.snoc_last] at haj; exact Or.inr haj
    | cast i => simp at haj
private lemma freeVarSet_subset_bind_of_left (φ : BiIntBoundedFormula L α m)
    (σ : α → L.Term (α ⊕ Fin n)) (τ : Fin m → L.Term (α ⊕ Fin n))
    (hσ : ∀ a, a ∈ termVarSetLeft (σ a)) : φ.freeVarSet ⊆ (φ.bind σ τ).freeVarSet := by
  induction φ generalizing n with
  | bot | top => intro a ha; simp at ha
  | rel R ts =>
    intro a ha
    simp only [freeVarSet_rel, bind_rel, Set.mem_iUnion, mem_termVarSetLeft_subst] at ha ⊢
    rcases ha with ⟨i, hai⟩; exact ⟨i, Sum.inl a, mem_termVarSetLeft_iff.mp hai, hσ a⟩
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | exc _ _ ih₁ ih₂ =>
    intro a ha
    rcases ha with ha | ha
    · exact Or.inl (ih₁ σ τ hσ ha)
    · exact Or.inr (ih₂ σ τ hσ ha)
  | all _ ih | ex _ ih =>
    intro a ha; exact ih (liftTermStep ∘ σ) _ (fun b ↦ by simp [hσ b]) ha
/-- Every free variable of `φ` remains free in `φ.instantiate t`. -/
theorem freeVarSet_subset_instantiate (φ : BiIntBoundedFormula L α (n + 1))
    (t : L.Term (α ⊕ Fin n)) : φ.freeVarSet ⊆ (φ.instantiate t).freeVarSet :=
  freeVarSet_subset_bind_of_left φ _ _ fun a ↦ Set.mem_singleton a
/-- Upper bound on the free variables of `φ.instantiate₀ t`. -/
theorem freeVarSet_instantiate₀ (φ : BiIntBoundedFormula L α 1) (t : L.Term α) :
    (φ.instantiate₀ t).freeVarSet ⊆ φ.freeVarSet ∪ termVarSet t := by
  simpa [instantiate₀_def] using freeVarSet_instantiate φ (t.relabel Sum.inl)
/-- Every free variable of `φ` remains free in `φ.instantiate₀ t`. -/
theorem freeVarSet_subset_instantiate₀ (φ : BiIntBoundedFormula L α 1) (t : L.Term α) :
    φ.freeVarSet ⊆ (φ.instantiate₀ t).freeVarSet :=
  freeVarSet_subset_instantiate φ (t.relabel Sum.inl)
/-- Free variables of `φ.closeVar x` equal `φ.freeVarSet \ {x}`. -/
@[simp, grind =] theorem freeVarSet_closeVar [DecidableEq α] (x : α)
    (φ : BiIntBoundedFormula L α n) : (φ.closeVar x).freeVarSet = φ.freeVarSet \ {x} := by
  rw [closeVar_def, freeVarSet_bind_of_termVarSetLeft_eq_empty _ _ _ (fun _ ↦ rfl)]
  ext a
  simp only [Set.mem_iUnion, exists_prop, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, hb, hab⟩
    by_cases hbx : b = x
    · subst hbx; simp at hab
    · simp only [Function.update_of_ne hbx, Function.comp_apply, termVarSetLeft_var_inl,
        Set.mem_singleton_iff] at hab
      subst hab; exact ⟨hb, hbx⟩
  · rintro ⟨ha, hax⟩; exact ⟨a, ha, by simp [hax]⟩
/-- Free variables of `φ.allClosure xs` equal `φ.freeVarSet \ {a | a ∈ xs}`. -/
@[simp, grind =] theorem freeVarSet_allClosure [DecidableEq α] (xs : List α)
    (φ : BiIntFormula L α) : (φ.allClosure xs).freeVarSet = φ.freeVarSet \ {a | a ∈ xs} := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    ext a
    simp only [allClosure_cons, freeVarSet_all, freeVarSet_closeVar, ih, Set.mem_sdiff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons, not_or]
    tauto
/-- Free variable finset of `φ.substFree σ`. -/
@[simp, grind =] theorem freeVarFinset_substFree [DecidableEq α] [DecidableEq β]
    (φ : BiIntBoundedFormula L α n) (σ : α → L.Term β) :
    (φ.substFree σ).freeVarFinset = φ.freeVarFinset.biUnion fun a ↦ (σ a).varFinset := by
  ext b; simp [mem_freeVarFinset_iff, mem_varFinset_iff_mem_termVarSet]
/-- Free variable finset of `φ.relabelFree f`. -/
@[simp, grind =] theorem freeVarFinset_relabelFree [DecidableEq α] [DecidableEq β]
    (φ : BiIntBoundedFormula L α n) (f : α → β) :
    (φ.relabelFree f).freeVarFinset = φ.freeVarFinset.image f := by
  ext b; simp [mem_freeVarFinset_iff, eq_comm]
/-- Upper bound on the free variable finset of `φ.instantiate t`. -/
theorem freeVarFinset_instantiate [DecidableEq α]
    (φ : BiIntBoundedFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    (φ.instantiate t).freeVarFinset ⊆ φ.freeVarFinset ∪ t.varFinsetLeft := by
  intro a ha
  rw [mem_freeVarFinset_iff] at ha
  rcases freeVarSet_instantiate φ t ha with hφ | ht
  · exact Finset.mem_union_left _ (mem_freeVarFinset_iff.mpr hφ)
  · exact Finset.mem_union_right _ (mem_varFinsetLeft_iff_mem_termVarSetLeft.mpr ht)
/-- Upper bound on the free variable finset of `φ.instantiate₀ t`. -/
theorem freeVarFinset_instantiate₀ [DecidableEq α]
    (φ : BiIntBoundedFormula L α 1) (t : L.Term α) :
    (φ.instantiate₀ t).freeVarFinset ⊆ φ.freeVarFinset ∪ t.varFinset := by
  intro a ha
  rw [mem_freeVarFinset_iff] at ha
  rcases freeVarSet_instantiate₀ φ t ha with hφ | ht
  · exact Finset.mem_union_left _ (mem_freeVarFinset_iff.mpr hφ)
  · exact Finset.mem_union_right _ (mem_varFinset_iff_mem_termVarSet.mpr ht)
/-- Free variable finset of `φ.closeVar x`. -/
@[simp, grind =] theorem freeVarFinset_closeVar [DecidableEq α] (x : α)
    (φ : BiIntBoundedFormula L α n) : (φ.closeVar x).freeVarFinset = φ.freeVarFinset.erase x := by
  ext a; simp [mem_freeVarFinset_iff, and_comm]
/-- Free variable finset of `φ.allClosure xs`. -/
@[simp, grind =] theorem freeVarFinset_allClosure [DecidableEq α] (xs : List α)
    (φ : BiIntFormula L α) : (φ.allClosure xs).freeVarFinset = φ.freeVarFinset \ xs.toFinset := by
  ext a; simp [mem_freeVarFinset_iff]
/-- Membership in `(bigAnd l).freeVarFinset`. -/
@[simp, grind =] theorem mem_freeVarFinset_bigAnd [DecidableEq α]
    (l : List (BiIntBoundedFormula L α n)) (a : α) :
    a ∈ (bigAnd l).freeVarFinset ↔ ∃ φ ∈ l, a ∈ φ.freeVarFinset := by
  simp [mem_freeVarFinset_iff]
/-- Membership in `(bigOr l).freeVarFinset`. -/
@[simp, grind =] theorem mem_freeVarFinset_bigOr [DecidableEq α]
    (l : List (BiIntBoundedFormula L α n)) (a : α) :
    a ∈ (bigOr l).freeVarFinset ↔ ∃ φ ∈ l, a ∈ φ.freeVarFinset := by
  simp [mem_freeVarFinset_iff]
end Laws

/-! ### Bridge to Mathlib's First-Order Formulas and Concrete Witnesses -/

section BridgeAndWitnesses
variable {L : FirstOrder.Language.{uL, vL}} {α : Type uα} {β : Type uβ}
/-- Translates an `exc`-free (`IsIntuitionistic`) bi-intuitionistic bounded formula into
Mathlib's classical `FirstOrder.Language.BoundedFormula`. -/
@[expose]
def toFirstOrderFormula :
    ∀ {n : ℕ}, (φ : BiIntBoundedFormula L α n) → φ.IsIntuitionistic → L.BoundedFormula α n
  | _, .bot, _ => ⊥
  | _, .top, _ => ⊤
  | _, .rel R ts, _ => .rel R ts
  | _, .and φ ψ, h => φ.toFirstOrderFormula h.1 ⊓ ψ.toFirstOrderFormula h.2
  | _, .or φ ψ, h => φ.toFirstOrderFormula h.1 ⊔ ψ.toFirstOrderFormula h.2
  | _, .imp φ ψ, h => (φ.toFirstOrderFormula h.1).imp (ψ.toFirstOrderFormula h.2)
  | _, .exc _ _, h => False.elim h
  | _, .all φ, h => (φ.toFirstOrderFormula h).all
  | _, .ex φ, h => (φ.toFirstOrderFormula h).ex
/-- `toFirstOrderFormula` maps `bot` to `⊥`. -/
@[simp] lemma toFirstOrderFormula_bot {n : ℕ}
    (h : (bot : BiIntBoundedFormula L α n).IsIntuitionistic) :
    (bot : BiIntBoundedFormula L α n).toFirstOrderFormula h = ⊥ := rfl
/-- `toFirstOrderFormula` maps `top` to `⊤`. -/
@[simp] lemma toFirstOrderFormula_top {n : ℕ}
    (h : (top : BiIntBoundedFormula L α n).IsIntuitionistic) :
    (top : BiIntBoundedFormula L α n).toFirstOrderFormula h = ⊤ := rfl
/-- `toFirstOrderFormula` maps `rel R ts` to `BoundedFormula.rel R ts`. -/
@[simp] lemma toFirstOrderFormula_rel {n l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) (h : (rel R ts).IsIntuitionistic) :
    (rel R ts).toFirstOrderFormula h = .rel R ts := rfl
/-- `toFirstOrderFormula` maps `φ.and ψ` to `⊓`. -/
@[simp] lemma toFirstOrderFormula_and {n : ℕ} (φ ψ : BiIntBoundedFormula L α n)
    (h : (φ.and ψ).IsIntuitionistic) :
    (φ.and ψ).toFirstOrderFormula h = φ.toFirstOrderFormula h.1 ⊓ ψ.toFirstOrderFormula h.2 := rfl
/-- `toFirstOrderFormula` maps `φ.or ψ` to `⊔`. -/
@[simp] lemma toFirstOrderFormula_or {n : ℕ} (φ ψ : BiIntBoundedFormula L α n)
    (h : (φ.or ψ).IsIntuitionistic) :
    (φ.or ψ).toFirstOrderFormula h = φ.toFirstOrderFormula h.1 ⊔ ψ.toFirstOrderFormula h.2 := rfl
/-- `toFirstOrderFormula` maps `φ.imp ψ` to `BoundedFormula.imp`. -/
@[simp] lemma toFirstOrderFormula_imp {n : ℕ} (φ ψ : BiIntBoundedFormula L α n)
    (h : (φ.imp ψ).IsIntuitionistic) :
    (φ.imp ψ).toFirstOrderFormula h =
      (φ.toFirstOrderFormula h.1).imp (ψ.toFirstOrderFormula h.2) := rfl
/-- `toFirstOrderFormula` maps `φ.all` to `BoundedFormula.all`. -/
@[simp] lemma toFirstOrderFormula_all {n : ℕ} (φ : BiIntBoundedFormula L α (n + 1))
    (h : φ.all.IsIntuitionistic) : φ.all.toFirstOrderFormula h = (φ.toFirstOrderFormula h).all :=
  rfl
/-- `toFirstOrderFormula` maps `φ.ex` to `BoundedFormula.ex`. -/
@[simp] lemma toFirstOrderFormula_ex {n : ℕ} (φ : BiIntBoundedFormula L α (n + 1))
    (h : φ.ex.IsIntuitionistic) : φ.ex.toFirstOrderFormula h = (φ.toFirstOrderFormula h).ex := rfl
/-- `toFirstOrderFormula` maps `φ.neg` to `BoundedFormula.not`. -/
@[simp] lemma toFirstOrderFormula_neg {n : ℕ} (φ : BiIntBoundedFormula L α n)
    (h : φ.neg.IsIntuitionistic) :
    φ.neg.toFirstOrderFormula h = (φ.toFirstOrderFormula ((isIntuitionistic_neg φ).mp h)).not :=
  rfl
/-- `toFirstOrderFormula` maps `φ.biimp ψ` to `BoundedFormula.iff`. -/
@[simp] lemma toFirstOrderFormula_biimp {n : ℕ} (φ ψ : BiIntBoundedFormula L α n)
    (h : (φ.biimp ψ).IsIntuitionistic) :
    (φ.biimp ψ).toFirstOrderFormula h =
      (φ.toFirstOrderFormula h.1.1).iff (ψ.toFirstOrderFormula h.1.2) := rfl
/-- `toFirstOrderFormula` preserves `freeVarFinset`. -/
@[simp] theorem freeVarFinset_toFirstOrderFormula [DecidableEq α] {n : ℕ}
    (φ : BiIntBoundedFormula L α n) (h : φ.IsIntuitionistic) :
    (φ.toFirstOrderFormula h).freeVarFinset = φ.freeVarFinset := by
  induction φ with
  | bot => simp
  | top => ext a; simp [Top.top, BoundedFormula.not]
  | rel _ ts => simp
  | and _ _ ih₁ ih₂ => ext a; simp [Min.min, BoundedFormula.not, ih₁ h.1, ih₂ h.2]
  | or _ _ ih₁ ih₂ => ext a; simp [Max.max, BoundedFormula.not, ih₁ h.1, ih₂ h.2]
  | imp _ _ ih₁ ih₂ => simp [ih₁ h.1, ih₂ h.2]
  | exc _ _ => exact False.elim h
  | all _ ih => simp [ih h]
  | ex _ ih => ext a; simp [BoundedFormula.ex, BoundedFormula.not, ih h]
private lemma toFirstOrderFormula_cast {n : ℕ} {φ ψ : BiIntBoundedFormula L α n}
    (e : φ = ψ) (hφ : φ.IsIntuitionistic) (hψ : ψ.IsIntuitionistic) :
    φ.toFirstOrderFormula hφ = ψ.toFirstOrderFormula hψ := by
  subst e; rfl
/-- `toFirstOrderFormula` commutes with `substFree` and Mathlib's `BoundedFormula.subst`. -/
theorem toFirstOrderFormula_substFree {n : ℕ} (φ : BiIntBoundedFormula L α n)
    (σ : α → L.Term β) (h : φ.IsIntuitionistic)
    (h' : (φ.substFree σ).IsIntuitionistic := (isIntuitionistic_substFree φ σ).mpr h) :
    (φ.substFree σ).toFirstOrderFormula h' = (φ.toFirstOrderFormula h).subst σ := by
  induction φ with
  | bot | top | rel => rfl
  | and _ _ ih₁ ih₂ => exact congrArg₂ (· ⊓ ·) (ih₁ h.1 h'.1) (ih₂ h.2 h'.2)
  | or _ _ ih₁ ih₂ => exact congrArg₂ (· ⊔ ·) (ih₁ h.1 h'.1) (ih₂ h.2 h'.2)
  | imp _ _ ih₁ ih₂ => exact congrArg₂ BoundedFormula.imp (ih₁ h.1 h'.1) (ih₂ h.2 h'.2)
  | exc _ _ => exact False.elim h
  | all ψ ih =>
    calc (ψ.all.substFree σ).toFirstOrderFormula h'
        _ = (ψ.substFree σ).all.toFirstOrderFormula ((isIntuitionistic_substFree ψ σ).mpr h) :=
          toFirstOrderFormula_cast (substFree_all σ ψ) _ _
        _ = ((ψ.toFirstOrderFormula h).subst σ).all := congrArg BoundedFormula.all (ih h _)
  | ex ψ ih =>
    calc (ψ.ex.substFree σ).toFirstOrderFormula h'
        _ = (ψ.substFree σ).ex.toFirstOrderFormula ((isIntuitionistic_substFree ψ σ).mpr h) :=
          toFirstOrderFormula_cast (substFree_ex σ ψ) _ _
        _ = ((ψ.toFirstOrderFormula h).subst σ).ex := congrArg BoundedFormula.ex (ih h _)
-- Capture-avoiding witness on `∀` over `Fin 2`: `substSingle` updates free variable `0` to `1`
-- under `all` without touching or colliding with the bound variable `Fin.last 0`.
example (R : L.Relations 2) :
    (all (rel R ![Term.var (.inl 0), Term.var (.inr 0)]) : BiIntFormula L (Fin 2)).substSingle
        0 (.var 1) =
      all (rel R ![Term.var (.inl 1), Term.var (.inr 0)]) := by
  simp only [substSingle_all, substSingle_rel]
  congr 1; congr 1; funext i
  rcases i with ⟨_ | _ | i, hi⟩
  · simp
  · simp [show (⟨1, hi⟩ : Fin 2) = Fin.last 1 from rfl]
  · omega
-- Capture-avoiding witness on nested `∀` over `Fin 2`: substituting outer bound variable
-- `0 : Fin 1` under `all` via `bind` shifts it to `0 : Fin 2`, keeping it distinct from the inner
-- quantifier variable `1 : Fin 2`.
example (R : L.Relations 2) :
    (all (rel R ![Term.var (.inl 0), Term.var (.inr 1)]) :
          BiIntBoundedFormula L (Fin 2) 1).bind
        (Function.update (Term.var ∘ Sum.inl) 0 (.var (.inr 0))) (Term.var ∘ Sum.inr) =
      all (rel R ![Term.var (.inr (0 : Fin 2)), Term.var (.inr (1 : Fin 2))]) := by
  simp only [bind_all, bind_rel]
  congr 1; congr 1; funext i
  rcases i with ⟨_ | _ | i, hi⟩
  · simp
  · simp only [Nat.reduceAdd, Fin.isValue, zero_add, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Term.subst, Sum.elim_inr]
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  · omega
end BridgeAndWitnesses

end BiIntBoundedFormula

end PaperLib.BiIntFirstOrder
