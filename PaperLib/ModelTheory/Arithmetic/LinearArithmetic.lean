module

public import PaperLib.ModelTheory.Decidability.ProofSystem
public import PaperLib.ModelTheory.Interpretation.PrenexHierarchy
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Field.Rat

/-!
# Shoenfield's First-Order Linear Arithmetic with Predecessor

Develops `FirstOrder.Language.linearArithmetic` `(0, s, p, +)`, its `p`-free sublanguage
`FirstOrder.Language.predFreeLinearArithmetic` `(0, s, +)`, Shoenfield's (1958) axiom systems and
open/literal induction schemata, $\Sigma_1$-completeness of `shoenfieldBaseTheory`, derivability of
`shoenfieldAlgTheory` from literal induction, and nonstandard countermodels.

## Main declarations

- `FirstOrder.LinearArithmetic.FuncSym`, `FirstOrder.Language.linearArithmetic`,
  `FirstOrder.Language.predFreeLinearArithmetic`, `FirstOrder.Language.predFreeToLinearArithmetic`,
  `FirstOrder.Language.Term.IsPredFree`, `FirstOrder.Language.BoundedFormula.IsPredFree`.
- `FirstOrder.LinearArithmetic.CompatibleLinearArithmetic`, `FirstOrder.LinearArithmetic.numeral`,
  `FirstOrder.LinearArithmetic.nsmulTerm`, `FirstOrder.LinearArithmetic.shoenfieldBaseTheory`,
  `FirstOrder.LinearArithmetic.shoenfieldAlgTheory`,
  `FirstOrder.LinearArithmetic.openInductionTheory`,
  `FirstOrder.LinearArithmetic.literalInductionTheory`,
  `FirstOrder.LinearArithmetic.shoenfieldCompleteTheory`,
  `FirstOrder.LinearArithmetic.standardEmbedding`,
  `FirstOrder.LinearArithmetic.provable_of_isSigma_one_of_models_nat`,
  `FirstOrder.LinearArithmetic.provable_shoenfieldAlgTheory_of_mem`,
  `FirstOrder.LinearArithmetic.TorsionCountermodel`,
  `FirstOrder.LinearArithmetic.DivisibleCountermodel`.
-/

public section

namespace FirstOrder
namespace LinearArithmetic
/-- Function symbols `(0, s, p, +)` of first-order linear arithmetic with predecessor. -/
inductive FuncSym : ℕ → Type
  | zero : FuncSym 0 | succ : FuncSym 1 | pred : FuncSym 1 | add : FuncSym 2
  deriving DecidableEq

/-- Finite enumeration of `Σ n, FuncSym n`. -/
instance instFintypeSigmaFuncSym : Fintype (Σ n, FuncSym n) := Fintype.ofEquiv (Fin 4)
  { toFun := fun | 0 => ⟨0, .zero⟩ | 1 => ⟨1, .succ⟩ | 2 => ⟨1, .pred⟩ | 3 => ⟨2, .add⟩
    invFun := fun | ⟨0, .zero⟩ => 0 | ⟨1, .succ⟩ => 1 | ⟨1, .pred⟩ => 2 | ⟨2, .add⟩ => 3
    left_inv := fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
    right_inv := fun | ⟨0, .zero⟩ | ⟨1, .succ⟩ | ⟨1, .pred⟩ | ⟨2, .add⟩ => rfl }

/-- Function symbols `(0, s, +)` of the predecessor-free linear arithmetic sublanguage. -/
inductive PredFreeFuncSym : ℕ → Type
  | zero : PredFreeFuncSym 0 | succ : PredFreeFuncSym 1 | add : PredFreeFuncSym 2
  deriving DecidableEq

/-- Finite enumeration of `Σ n, PredFreeFuncSym n`. -/
instance instFintypeSigmaPredFreeFuncSym : Fintype (Σ n, PredFreeFuncSym n) :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun | 0 => ⟨0, .zero⟩ | 1 => ⟨1, .succ⟩ | 2 => ⟨2, .add⟩
      invFun := fun | ⟨0, .zero⟩ => 0 | ⟨1, .succ⟩ => 1 | ⟨2, .add⟩ => 2
      left_inv := fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
      right_inv := fun | ⟨0, .zero⟩ | ⟨1, .succ⟩ | ⟨2, .add⟩ => rfl }
end LinearArithmetic

namespace Language
/-- The algebraic first-order language `(0, s, p, +)` of linear arithmetic with predecessor. -/
@[expose] def linearArithmetic : Language.{0, 0} := ⟨LinearArithmetic.FuncSym, fun _ ↦ Empty⟩

/-- `Language.linearArithmetic` has no relation symbols and is therefore algebraic. -/
instance instIsAlgebraicLinearArithmetic : linearArithmetic.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- The predecessor-free algebraic sublanguage `(0, s, +)`. -/
@[expose] def predFreeLinearArithmetic : Language.{0, 0} :=
  ⟨LinearArithmetic.PredFreeFuncSym, fun _ ↦ Empty⟩

/-- `Language.predFreeLinearArithmetic` has no relation symbols and is therefore algebraic. -/
instance instIsAlgebraicPredFreeLinearArithmetic : predFreeLinearArithmetic.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Canonical language inclusion from `(0, s, +)` into `(0, s, p, +)`. -/
def predFreeToLinearArithmetic : predFreeLinearArithmetic →ᴸ linearArithmetic where
  onFunction {_} | .zero => .zero | .succ => .succ | .add => .add
  onRelation {_} r := r.elim

@[simp] theorem predFreeToLinearArithmetic_zero :
    predFreeToLinearArithmetic.onFunction LinearArithmetic.PredFreeFuncSym.zero = .zero := by rfl

@[simp] theorem predFreeToLinearArithmetic_succ :
    predFreeToLinearArithmetic.onFunction LinearArithmetic.PredFreeFuncSym.succ = .succ := by rfl

@[simp] theorem predFreeToLinearArithmetic_add :
    predFreeToLinearArithmetic.onFunction LinearArithmetic.PredFreeFuncSym.add = .add := by rfl

/-- The sublanguage inclusion `predFreeToLinearArithmetic` is symbol-injective. -/
theorem predFreeToLinearArithmetic_injective : predFreeToLinearArithmetic.Injective where
  onFunction {_} f₁ f₂ h := by cases f₁ <;> cases f₂ <;> cases h <;> rfl
  onRelation {_} r := r.elim

section PredFreeSyntax
variable {α : Type*} {n : ℕ}
/-- Syntactic predicate asserting that a `linearArithmetic`-term does not contain `pred`. -/
def Term.IsPredFree : linearArithmetic.Term α → Prop
  | .var _ => True | .func .zero _ => True | .func .succ ts => (ts 0).IsPredFree
  | .func .pred _ => False | .func .add ts => (ts 0).IsPredFree ∧ (ts 1).IsPredFree

@[simp] theorem Term.isPredFree_var (a : α) :
    (Term.var a : linearArithmetic.Term α).IsPredFree := by trivial

@[simp] theorem Term.isPredFree_onTerm (t : predFreeLinearArithmetic.Term α) :
    (predFreeToLinearArithmetic.onTerm t).IsPredFree := by
  induction t with
  | var _ => trivial
  | func f _ ih => cases f with | zero => trivial | succ => exact ih 0 | add => exact ⟨ih 0, ih 1⟩

/-- A `linearArithmetic`-term is `p`-free iff it lies in `Set.range predFreeToLinearArithmetic`. -/
theorem Term.isPredFree_iff_mem_range (t : linearArithmetic.Term α) :
    t.IsPredFree ↔ t ∈ Set.range (predFreeToLinearArithmetic.onTerm (α := α)) := by
  refine ⟨fun ht ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ Term.isPredFree_onTerm u⟩
  induction t with
  | var a => exact ⟨.var a, rfl⟩
  | func f _ ih => cases f with
    | zero => exact ⟨.func .zero ![], congrArg _ (funext fun i ↦ i.elim0)⟩
    | succ => obtain ⟨u, hu⟩ := ih 0 ht
              exact ⟨.func .succ ![u], congrArg _ (funext fun i ↦ by fin_cases i; exact hu)⟩
    | pred => exact ht.elim
    | add => obtain ⟨u₀, h₀⟩ := ih 0 ht.1; obtain ⟨u₁, h₁⟩ := ih 1 ht.2
             exact ⟨.func .add ![u₀, u₁],
               congrArg _ (funext fun i ↦ by fin_cases i; exacts [h₀, h₁])⟩

/-- Syntactic predicate asserting that a bounded `linearArithmetic`-formula does not contain `p`. -/
def BoundedFormula.IsPredFree : ∀ {k : ℕ}, linearArithmetic.BoundedFormula α k → Prop
  | _, .falsum => True | _, .equal t₁ t₂ => t₁.IsPredFree ∧ t₂.IsPredFree
  | _, .rel r _ => r.elim | _, .imp φ₁ φ₂ => φ₁.IsPredFree ∧ φ₂.IsPredFree
  | _, .all φ => φ.IsPredFree

@[simp] theorem BoundedFormula.isPredFree_falsum :
    (⊥ : linearArithmetic.BoundedFormula α n).IsPredFree := by trivial

@[simp] theorem BoundedFormula.isPredFree_equal (t₁ t₂ : linearArithmetic.Term (α ⊕ Fin n)) :
    (t₁ =' t₂).IsPredFree ↔ t₁.IsPredFree ∧ t₂.IsPredFree := by rfl

@[simp] theorem BoundedFormula.isPredFree_imp (φ₁ φ₂ : linearArithmetic.BoundedFormula α n) :
    (φ₁ ⟹ φ₂).IsPredFree ↔ φ₁.IsPredFree ∧ φ₂.IsPredFree := by rfl

@[simp] theorem BoundedFormula.isPredFree_not (φ : linearArithmetic.BoundedFormula α n) :
    (∼φ).IsPredFree ↔ φ.IsPredFree := by change (φ ⟹ ⊥).IsPredFree ↔ _; simp

@[simp] theorem BoundedFormula.isPredFree_all (φ : linearArithmetic.BoundedFormula α (n + 1)) :
    (∀' φ).IsPredFree ↔ φ.IsPredFree := by rfl

@[simp] theorem BoundedFormula.isPredFree_onBoundedFormula
    (φ : predFreeLinearArithmetic.BoundedFormula α n) :
    (predFreeToLinearArithmetic.onBoundedFormula φ).IsPredFree := by
  induction φ with
  | falsum => trivial | equal t₁ t₂ => exact ⟨Term.isPredFree_onTerm t₁, Term.isPredFree_onTerm t₂⟩
  | rel r _ => exact r.elim | imp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩ | all _ ih => exact ih

/-- A bounded `linearArithmetic`-formula is `p`-free iff it lies in `Set.range onBoundedFormula`. -/
theorem BoundedFormula.isPredFree_iff_mem_range (φ : linearArithmetic.BoundedFormula α n) :
    φ.IsPredFree ↔ φ ∈ Set.range
      (predFreeToLinearArithmetic.onBoundedFormula :
        predFreeLinearArithmetic.BoundedFormula α n → _) := by
  refine ⟨fun h ↦ ?_, fun ⟨ψ, hψ⟩ ↦ hψ ▸ BoundedFormula.isPredFree_onBoundedFormula ψ⟩
  induction φ with
  | falsum => exact ⟨.falsum, rfl⟩ | rel r _ => exact r.elim
  | equal t₁ t₂ =>
    obtain ⟨u₁, h₁⟩ := (Term.isPredFree_iff_mem_range t₁).mp h.1
    obtain ⟨u₂, h₂⟩ := (Term.isPredFree_iff_mem_range t₂).mp h.2
    exact ⟨.equal u₁ u₂, congrArg₂ _ h₁ h₂⟩
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, h₁⟩ := ih₁ h.1; obtain ⟨ψ₂, h₂⟩ := ih₂ h.2; exact ⟨ψ₁ ⟹ ψ₂, congrArg₂ _ h₁ h₂⟩
  | all _ ih => obtain ⟨ψ, hψ⟩ := ih h; exact ⟨∀' ψ, congrArg _ hψ⟩
end PredFreeSyntax
end Language

namespace LinearArithmetic
open Language Structure BoundedFormula
open scoped FirstOrder

/-! ### 1. Compatible Structures and Term Constructors -/

/-- Unary successor and predecessor operations on a carrier `M` equipped with `0` and `+`. -/
class LinearArithOps (M : Type*) [Zero M] [Add M] where
  /-- Unary successor map `s : M → M`. -/ succ : M → M
  /-- Unary predecessor map `p : M → M`. -/ pred : M → M

/-- A `Language.linearArithmetic.Structure` on `M` agreeing with `(0, succ, pred, +)`. -/
class CompatibleLinearArithmetic (M : Type*) [Zero M] [Add M] [LinearArithOps M]
    extends linearArithmetic.Structure M where
  /-- Interpretation of `FuncSym.zero` is `0`. -/ funMap_zero : ∀ x, funMap FuncSym.zero x = 0
  /-- Interpretation of `FuncSym.succ` is `LinearArithOps.succ`. -/
  funMap_succ : ∀ x, funMap FuncSym.succ x = LinearArithOps.succ (x 0)
  /-- Interpretation of `FuncSym.pred` is `LinearArithOps.pred`. -/
  funMap_pred : ∀ x, funMap FuncSym.pred x = LinearArithOps.pred (x 0)
  /-- Interpretation of `FuncSym.add` is `+`. -/ funMap_add : ∀ x, funMap FuncSym.add x = x 0 + x 1

attribute [simp] CompatibleLinearArithmetic.funMap_zero CompatibleLinearArithmetic.funMap_succ
  CompatibleLinearArithmetic.funMap_pred CompatibleLinearArithmetic.funMap_add

/-- Canonical `CompatibleLinearArithmetic` instance induced by `(0, succ, pred, +)` on `M`. -/
@[instance_reducible] def compatibleLinearArithmeticOf (M : Type*) [Zero M] [Add M]
    [LinearArithOps M] : CompatibleLinearArithmetic M where
  funMap {_} | .zero => fun _ ↦ 0 | .succ => fun x ↦ LinearArithOps.succ (x 0)
             | .pred => fun x ↦ LinearArithOps.pred (x 0) | .add => fun x ↦ x 0 + x 1
  RelMap {_} r := r.elim
  funMap_zero _ := rfl; funMap_succ _ := rfl; funMap_pred _ := rfl; funMap_add _ := rfl

/-- Standard `LinearArithOps` on `ℕ` (`succ := · + 1`, `pred := · - 1`). -/
instance instLinearArithOpsNat : LinearArithOps ℕ where succ := (· + 1); pred := (· - 1)

/-- Canonical `CompatibleLinearArithmetic` structure on `ℕ`. -/
instance instCompatibleLinearArithmeticNat : CompatibleLinearArithmetic ℕ :=
  compatibleLinearArithmeticOf ℕ

@[simp] theorem succ_nat (n : ℕ) : LinearArithOps.succ n = n + 1 := by rfl

@[simp] theorem pred_nat (n : ℕ) : LinearArithOps.pred n = n - 1 := by rfl

@[simp] theorem succ_iterate_nat (n k : ℕ) : (LinearArithOps.succ : ℕ → ℕ)^[n] k = k + n := by
  induction n generalizing k with
  | zero => simp | succ _ ih => rw [Function.iterate_succ_apply, ih, succ_nat]; omega

/-- Canonical `predFreeLinearArithmetic.Structure` on any `[Zero M] [One M] [Add M]`. -/
@[instance_reducible] def predFreeStructureOf (M : Type*) [Zero M] [One M] [Add M] :
    predFreeLinearArithmetic.Structure M where
  funMap {_} | .zero => fun _ ↦ 0 | .succ => fun x ↦ x 0 + 1 | .add => fun x ↦ x 0 + x 1
  RelMap {_} r := r.elim

/-- Canonical `(0, s, +)`-structure on `ℕ`. -/
instance instStructurePredFreeNat : predFreeLinearArithmetic.Structure ℕ := predFreeStructureOf ℕ

/-- Canonical `(0, s, +)`-structure on `ℤ`. -/
instance instStructurePredFreeInt : predFreeLinearArithmetic.Structure ℤ := predFreeStructureOf ℤ

section Terms
variable {α : Type*}
/-- Constant term `0` in `linearArithmetic.Term α`. -/
def zeroTerm : linearArithmetic.Term α := .func FuncSym.zero ![]

/-- `Zero` instance on `linearArithmetic.Term α`. -/
instance instZeroTerm : Zero (linearArithmetic.Term α) := ⟨zeroTerm⟩

theorem zero_def : (0 : linearArithmetic.Term α) = .func FuncSym.zero ![] := by rfl

/-- Successor term `s(t)` in `linearArithmetic.Term α`. -/
def succTerm (t : linearArithmetic.Term α) : linearArithmetic.Term α := .func FuncSym.succ ![t]

theorem succTerm_def (t : linearArithmetic.Term α) : succTerm t = .func FuncSym.succ ![t] := by rfl

/-- Predecessor term `p(t)` in `linearArithmetic.Term α`. -/
def predTerm (t : linearArithmetic.Term α) : linearArithmetic.Term α := .func FuncSym.pred ![t]

theorem predTerm_def (t : linearArithmetic.Term α) : predTerm t = .func FuncSym.pred ![t] := by rfl

/-- Binary sum term `t₁ + t₂` in `linearArithmetic.Term α`. -/
def addTerm (t₁ t₂ : linearArithmetic.Term α) : linearArithmetic.Term α := .func .add ![t₁, t₂]

/-- `Add` instance on `linearArithmetic.Term α`. -/
instance instAddTerm : Add (linearArithmetic.Term α) := ⟨addTerm⟩

theorem add_def (t₁ t₂ : linearArithmetic.Term α) : t₁ + t₂ = .func FuncSym.add ![t₁, t₂] := by rfl

/-- Iterated successor term `s^n(t)`. -/
def succIter : ℕ → linearArithmetic.Term α → linearArithmetic.Term α
  | 0, t => t | n + 1, t => succTerm (succIter n t)

@[simp] theorem succIter_zero (t : linearArithmetic.Term α) : succIter 0 t = t := by rfl

@[simp] theorem succIter_succ (n : ℕ) (t : linearArithmetic.Term α) :
    succIter (n + 1) t = succTerm (succIter n t) := by rfl

/-- Iterated predecessor term `p^n(t)`. -/
def predIter : ℕ → linearArithmetic.Term α → linearArithmetic.Term α
  | 0, t => t | n + 1, t => predTerm (predIter n t)

@[simp] theorem predIter_zero (t : linearArithmetic.Term α) : predIter 0 t = t := by rfl

@[simp] theorem predIter_succ (n : ℕ) (t) :
    predIter (n + 1) (t : linearArithmetic.Term α) = predTerm (predIter n t) := by rfl

/-- Unary numeral term `s^n(0)` representing `n : ℕ`. -/
def numeral (n : ℕ) : linearArithmetic.Term α := succIter n 0

theorem numeral_def (n : ℕ) : (numeral n : linearArithmetic.Term α) = succIter n 0 := by rfl

@[simp] theorem numeral_zero : (numeral 0 : linearArithmetic.Term α) = 0 := by rfl

@[simp] theorem numeral_succ (n : ℕ) :
    (numeral (n + 1) : linearArithmetic.Term α) = succTerm (numeral n) := by rfl

/-- Syntactic scalar multiple term `m · t` (`0 ↦ 0`, `m + 1 ↦ t + m · t`). -/
def nsmulTerm : ℕ → linearArithmetic.Term α → linearArithmetic.Term α
  | 0, _ => 0 | m + 1, t => t + nsmulTerm m t

@[simp] theorem nsmulTerm_zero (t : linearArithmetic.Term α) : nsmulTerm 0 t = 0 := by rfl

@[simp] theorem nsmulTerm_succ (m : ℕ) (t) :
    nsmulTerm (m + 1) (t : linearArithmetic.Term α) = t + nsmulTerm m t := by rfl

@[simp] theorem isPredFree_zero : (0 : linearArithmetic.Term α).IsPredFree := by trivial

@[simp] theorem isPredFree_succTerm (t : linearArithmetic.Term α) :
    (succTerm t).IsPredFree ↔ t.IsPredFree := by rfl

@[simp] theorem not_isPredFree_predTerm (t) : ¬ (predTerm (α := α) t).IsPredFree := id

@[simp] theorem isPredFree_add (t₁ t₂ : linearArithmetic.Term α) :
    (t₁ + t₂).IsPredFree ↔ t₁.IsPredFree ∧ t₂.IsPredFree := by rfl

@[simp] theorem isPredFree_succIter (n : ℕ) (t : linearArithmetic.Term α) :
    (succIter n t).IsPredFree ↔ t.IsPredFree := by
  induction n with | zero => rfl | succ _ ih => simp [ih]

@[simp] theorem isPredFree_numeral (n : ℕ) : (numeral n : linearArithmetic.Term α).IsPredFree := by
  simp [numeral]

@[simp] theorem isPredFree_nsmulTerm (m : ℕ) (t : linearArithmetic.Term α) :
    (nsmulTerm m t).IsPredFree ↔ m = 0 ∨ t.IsPredFree := by
  induction m with | zero => simp | succ _ ih => simp [ih]; tauto
end Terms
/-- Right-associated natural-number multiple `m · x` on any `[Zero M] [Add M]` carrier. -/
def nsmulVal {M : Type*} [Zero M] [Add M] : ℕ → M → M | 0, _ => 0 | m + 1, x => x + nsmulVal m x

@[simp] theorem nsmulVal_zero {M : Type*} [Zero M] [Add M] (x : M) : nsmulVal 0 x = 0 := by rfl

@[simp] theorem nsmulVal_succ {M : Type*} [Zero M] [Add M] (m : ℕ) (x : M) :
    nsmulVal (m + 1) x = x + nsmulVal m x := by rfl

@[simp] theorem nsmulVal_eq_nsmul {M : Type*} [AddMonoid M] (m : ℕ) (x : M) :
    nsmulVal m x = m • x := by
  induction m with | zero => simp | succ _ ih => rw [nsmulVal_succ, ih, succ_nsmul']

section TermAPI
variable {α M : Type*} [Zero M] [Add M] [LinearArithOps M] [CompatibleLinearArithmetic M]
@[simp] theorem realize_zero (v : α → M) : Term.realize v (0 : linearArithmetic.Term α) = 0 := by
  simp [zero_def, Term.realize]

@[simp] theorem realize_succTerm (t) (v : α → M) :
    Term.realize v (succTerm t) = LinearArithOps.succ (Term.realize v t) := by
  simp [succTerm, Term.realize]

@[simp] theorem realize_predTerm (t) (v : α → M) :
    Term.realize v (predTerm t) = LinearArithOps.pred (Term.realize v t) := by
  simp [predTerm, Term.realize]

@[simp] theorem realize_add (t₁ t₂ : linearArithmetic.Term α) (v : α → M) :
    Term.realize v (t₁ + t₂) = Term.realize v t₁ + Term.realize v t₂ := by
  simp [add_def, Term.realize]

@[simp] theorem realize_succIter (n : ℕ) (t) (v : α → M) :
    Term.realize v (succIter n t) = (LinearArithOps.succ)^[n] (Term.realize v t) := by
  induction n with | zero => rfl | succ _ ih => simp [ih, Function.iterate_succ_apply']

@[simp] theorem realize_predIter (n : ℕ) (t) (v : α → M) :
    Term.realize v (predIter n t) = (LinearArithOps.pred)^[n] (Term.realize v t) := by
  induction n with | zero => rfl | succ _ ih => simp [ih, Function.iterate_succ_apply']

@[simp] theorem realize_numeral (n : ℕ) (v : α → M) :
    Term.realize v (numeral n : linearArithmetic.Term α) = (LinearArithOps.succ)^[n] (0 : M) := by
  simp [numeral]

@[simp] theorem realize_nsmulTerm (m : ℕ) (t) (v : α → M) :
    Term.realize v (nsmulTerm m t) = nsmulVal m (Term.realize v t) := by
  induction m with | zero => simp | succ _ ih => simp [ih]
end TermAPI

/-! ### 2. Shoenfield's Axioms, Induction Schemata, and Open-Complete Theory -/

/-- Axiom `(A1)`: `∀ x, 0 ≠ s(x)`. -/
def axZeroNeSucc : linearArithmetic.Sentence := ∀' (∼(0 =' succTerm &0))

/-- Axiom `(A2)`: `p(0) = 0`. -/
def axPredZero : linearArithmetic.Sentence := predTerm 0 =' 0

/-- Axiom `(A3)`: `∀ x, p(s(x)) = x`. -/
def axPredSucc : linearArithmetic.Sentence := ∀' (predTerm (succTerm &0) =' &0)

/-- Axiom `(A4)`: `∀ x, x + 0 = x`. -/
def axAddZero : linearArithmetic.Sentence := ∀' (((&0 : linearArithmetic.Term _) + 0) =' &0)

/-- Axiom `(A5)`: `∀ x y, x + s(y) = s(x + y)`. -/
def axAddSucc : linearArithmetic.Sentence := ∀' ∀' ((&0 + succTerm &1) =' succTerm (&0 + &1))

/-- Shoenfield's five-axiom base theory `{A1, A2, A3, A4, A5}`. -/
def shoenfieldBaseTheory : linearArithmetic.Theory :=
  {axZeroNeSucc, axPredZero, axPredSucc, axAddZero, axAddSucc}

theorem shoenfieldBaseTheory_def : shoenfieldBaseTheory =
    {axZeroNeSucc, axPredZero, axPredSucc, axAddZero, axAddSucc} := by rfl

/-- Axiom `(B1)`: `∀ x, x ≠ 0 → x = s(p(x))`. -/
def axSuccPred : linearArithmetic.Sentence := ∀' (∼(&0 =' 0) ⟹ (&0 =' succTerm (predTerm &0)))

/-- Axiom `(B2)`: `∀ x y, x + y = y + x`. -/
def axAddComm : linearArithmetic.Sentence :=
  ∀' ∀' (((&0 : linearArithmetic.Term _) + &1) =' (&1 + &0))

/-- Axiom `(B3)`: `∀ x y z, (x + y) + z = x + (y + z)`. -/
def axAddAssoc : linearArithmetic.Sentence :=
  ∀' ∀' ∀' ((((&0 : linearArithmetic.Term _) + &1) + &2) =' (&0 + (&1 + &2)))

/-- Axiom `(B4)`: `∀ x y z, x + y = x + z → y = z`. -/
def axAddLeftCancel : linearArithmetic.Sentence :=
  ∀' ∀' ∀' ((((&0 : linearArithmetic.Term _) + &1) =' (&0 + &2)) ⟹ (&1 =' &2))

/-- Successor injectivity sentence `∀ x y, s(x) = s(y) → x = y`. -/
def axSuccInj : linearArithmetic.Sentence := ∀' ∀' ((succTerm &0 =' succTerm &1) ⟹ (&0 =' &1))

/-- Shoenfield's algebraic linear-arithmetic theory `shoenfieldBaseTheory ∪ {B1, B2, B3, B4}`. -/
def shoenfieldAlgTheory : linearArithmetic.Theory :=
  shoenfieldBaseTheory ∪ {axSuccPred, axAddComm, axAddAssoc, axAddLeftCancel}

theorem shoenfieldAlgTheory_def : shoenfieldAlgTheory =
    shoenfieldBaseTheory ∪ {axSuccPred, axAddComm, axAddAssoc, axAddLeftCancel} := by rfl

theorem shoenfieldBaseTheory_subset_alg : shoenfieldBaseTheory ⊆ shoenfieldAlgTheory :=
  Set.subset_union_left

/-- Substitutes `s(x)` for the outermost bound variable `Fin.last k` of `φ` via `substLast`. -/
def substLastSucc {k : ℕ} (φ : linearArithmetic.BoundedFormula Empty (k + 1)) :
    linearArithmetic.BoundedFormula Empty (k + 1) :=
  (φ.liftAt 1 k).substLast (succTerm &(Fin.last k))

/-- Parametric induction sentence `∀ z, (φ(z, 0) ∧ ∀ x, (φ(z, x) → φ(z, s(x)))) → ∀ x, φ(z, x)`. -/
def inductionSentence {k : ℕ} (φ : linearArithmetic.BoundedFormula Empty (k + 1)) :
    linearArithmetic.Sentence := ((φ.substLast 0 ⊓ ∀' (φ ⟹ substLastSucc φ)) ⟹ ∀' φ).alls

theorem inductionSentence_def {k : ℕ} (φ : linearArithmetic.BoundedFormula Empty (k + 1)) :
    inductionSentence φ = ((φ.substLast 0 ⊓ ∀' (φ ⟹ substLastSucc φ)) ⟹ ∀' φ).alls := by rfl

/-- Theory of parametric open (quantifier-free) induction instances. -/
def openInductionTheory : linearArithmetic.Theory :=
  {σ | ∃ (k : ℕ) (φ : linearArithmetic.BoundedFormula Empty (k + 1)),
    φ.IsQF ∧ σ = inductionSentence φ}

theorem mem_openInductionTheory_iff {σ : linearArithmetic.Sentence} :
    σ ∈ openInductionTheory ↔ ∃ (k : ℕ) (φ : linearArithmetic.BoundedFormula Empty (k + 1)),
      φ.IsQF ∧ σ = inductionSentence φ := by rfl

/-- Theory of parametric literal (atomic or negated-atomic) induction instances. -/
def literalInductionTheory : linearArithmetic.Theory :=
  {σ | ∃ (k : ℕ) (φ : linearArithmetic.BoundedFormula Empty (k + 1)),
    φ.IsLiteral ∧ σ = inductionSentence φ}

theorem mem_literalInductionTheory_iff {σ : linearArithmetic.Sentence} :
    σ ∈ literalInductionTheory ↔ ∃ (k : ℕ) (φ : linearArithmetic.BoundedFormula Empty (k + 1)),
      φ.IsLiteral ∧ σ = inductionSentence φ := by rfl

/-- Torsion-freeness sentence `(C_m)`: `∀ x y, m · x = m · y → x = y`. -/
def torsionFreeSentence (m : ℕ) : linearArithmetic.Sentence :=
  ∀' ∀' ((nsmulTerm m &0 =' nsmulTerm m &1) ⟹ (&0 =' &1))

/-- Indivisibility sentence `(D_{m,n})`: `∀ x y, s^n(m · x) ≠ m · y`. -/
def nonDivisibleSentence (m n : ℕ) : linearArithmetic.Sentence :=
  ∀' ∀' (∼(succIter n (nsmulTerm m &0) =' nsmulTerm m &1))

/-- Shoenfield's theory adjoining `(C_m)` (`0 < m`) and `(D_{m,n})` (`0 < n < m`) to
`shoenfieldAlgTheory`. It is complete for open (universal) sentences, axiomatizing the universal
theory of `ℕ`, rather than a complete first-order theory. -/
def shoenfieldCompleteTheory : linearArithmetic.Theory :=
  shoenfieldAlgTheory ∪ {σ | ∃ m : ℕ, 0 < m ∧ σ = torsionFreeSentence m} ∪
    {σ | ∃ m n : ℕ, 0 < n ∧ n < m ∧ σ = nonDivisibleSentence m n}

theorem shoenfieldCompleteTheory_def : shoenfieldCompleteTheory =
    shoenfieldAlgTheory ∪ {σ | ∃ m : ℕ, 0 < m ∧ σ = torsionFreeSentence m} ∪
      {σ | ∃ m n : ℕ, 0 < n ∧ n < m ∧ σ = nonDivisibleSentence m n} := by rfl

theorem shoenfieldAlgTheory_subset_complete : shoenfieldAlgTheory ⊆ shoenfieldCompleteTheory :=
  Set.subset_union_left.trans Set.subset_union_left

private lemma snoc1_0 {α} (f : Fin 0 → α) (a : α) : Fin.snoc (α := fun _ ↦ α) f a 0 = a := rfl

private lemma snoc2_1 {α} (f : Fin 1 → α) (a : α) : Fin.snoc (α := fun _ ↦ α) f a 1 = a := rfl

private lemma snoc3_1 {α} (f : Fin 2 → α) (a : α) : Fin.snoc (α := fun _ ↦ α) f a 1 = f 1 := rfl

private lemma snoc3_2 {α} (f : Fin 2 → α) (a : α) : Fin.snoc (α := fun _ ↦ α) f a 2 = a := rfl

section RealizeSentences
variable {M : Type*} [Zero M] [Add M] [LinearArithOps M] [CompatibleLinearArithmetic M]
@[simp] theorem realize_axZeroNeSucc :
    M ⊨ axZeroNeSucc ↔ ∀ x : M, (0 : M) ≠ LinearArithOps.succ x := by
  simp [axZeroNeSucc, Sentence.Realize, Formula.Realize, snoc1_0]

@[simp] theorem realize_axPredZero : M ⊨ axPredZero ↔ LinearArithOps.pred (0 : M) = 0 := by
  simp [axPredZero, Sentence.Realize, Formula.Realize]

@[simp] theorem realize_axPredSucc :
    M ⊨ axPredSucc ↔ ∀ x : M, LinearArithOps.pred (LinearArithOps.succ x) = x := by
  simp [axPredSucc, Sentence.Realize, Formula.Realize, snoc1_0]

@[simp] theorem realize_axAddZero : M ⊨ axAddZero ↔ ∀ x : M, x + (0 : M) = x := by
  simp [axAddZero, Sentence.Realize, Formula.Realize, snoc1_0]

@[simp] theorem realize_axAddSucc :
    M ⊨ axAddSucc ↔ ∀ x y : M, x + LinearArithOps.succ y = LinearArithOps.succ (x + y) := by
  simp [axAddSucc, Sentence.Realize, Formula.Realize, snoc1_0, snoc2_1]

@[simp] theorem realize_axSuccPred :
    M ⊨ axSuccPred ↔ ∀ x : M, x ≠ 0 → x = LinearArithOps.succ (LinearArithOps.pred x) := by
  simp [axSuccPred, Sentence.Realize, Formula.Realize, snoc1_0]

@[simp] theorem realize_axAddComm : M ⊨ axAddComm ↔ ∀ x y : M, x + y = y + x := by
  simp [axAddComm, Sentence.Realize, Formula.Realize, snoc1_0, snoc2_1]

@[simp] theorem realize_axAddAssoc : M ⊨ axAddAssoc ↔ ∀ x y z : M, (x + y) + z = x + (y + z) := by
  simp [axAddAssoc, Sentence.Realize, Formula.Realize, snoc1_0, snoc2_1, snoc3_1, snoc3_2]

@[simp] theorem realize_axAddLeftCancel :
    M ⊨ axAddLeftCancel ↔ ∀ x y z : M, x + y = x + z → y = z := by
  simp [axAddLeftCancel, Sentence.Realize, Formula.Realize, snoc1_0, snoc2_1, snoc3_1, snoc3_2]

@[simp] theorem realize_axSuccInj :
    M ⊨ axSuccInj ↔ ∀ x y : M, LinearArithOps.succ x = LinearArithOps.succ y → x = y := by
  simp [axSuccInj, Sentence.Realize, Formula.Realize, snoc1_0, snoc2_1]

@[simp] theorem realize_substLastSucc {k : ℕ}
    (φ : linearArithmetic.BoundedFormula Empty (k + 1)) (xs : Fin (k + 1) → M) :
    (substLastSucc φ).Realize Empty.elim xs ↔
      φ.Realize Empty.elim (Fin.snoc (Fin.init xs) (LinearArithOps.succ (xs (Fin.last k)))) := by
  rw [substLastSucc, BoundedFormula.realize_substLast,
    BoundedFormula.realize_liftAt_one (Nat.le_succ k)]
  refine iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ ?_))
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.init, *]

@[simp] theorem realize_inductionSentence {k : ℕ}
    (φ : linearArithmetic.BoundedFormula Empty (k + 1)) :
    M ⊨ inductionSentence φ ↔ ∀ xs : Fin k → M,
      (φ.Realize Empty.elim (Fin.snoc xs 0) ∧ ∀ x : M, φ.Realize Empty.elim (Fin.snoc xs x) →
        φ.Realize Empty.elim (Fin.snoc xs (LinearArithOps.succ x))) →
          ∀ x : M, φ.Realize Empty.elim (Fin.snoc xs x) := by
  rw [inductionSentence, Sentence.Realize, BoundedFormula.realize_alls]
  have hv : (@default (Empty → M) _) = Empty.elim := Subsingleton.elim _ _
  simp [hv, Fin.init_snoc]

@[simp] theorem realize_torsionFreeSentence (m : ℕ) :
    M ⊨ torsionFreeSentence m ↔ ∀ x y : M, nsmulVal m x = nsmulVal m y → x = y := by
  simp [torsionFreeSentence, Sentence.Realize, Formula.Realize, snoc1_0, snoc2_1]

@[simp] theorem realize_nonDivisibleSentence (m n : ℕ) :
    M ⊨ nonDivisibleSentence m n ↔
      ∀ x y : M, (LinearArithOps.succ)^[n] (nsmulVal m x) ≠ nsmulVal m y := by
  simp [nonDivisibleSentence, Sentence.Realize, Formula.Realize, snoc1_0, snoc2_1]

theorem models_shoenfieldBaseTheory_iff : M ⊨ shoenfieldBaseTheory ↔
    (∀ x : M, (0 : M) ≠ LinearArithOps.succ x) ∧ LinearArithOps.pred (0 : M) = 0 ∧
    (∀ x : M, LinearArithOps.pred (LinearArithOps.succ x) = x) ∧ (∀ x : M, x + (0 : M) = x) ∧
    (∀ x y : M, x + LinearArithOps.succ y = LinearArithOps.succ (x + y)) := by
  simp [shoenfieldBaseTheory, Theory.model_iff]

theorem models_shoenfieldAlgTheory_iff : M ⊨ shoenfieldAlgTheory ↔
    M ⊨ shoenfieldBaseTheory ∧
    (∀ x : M, x ≠ 0 → x = LinearArithOps.succ (LinearArithOps.pred x)) ∧
    (∀ x y : M, x + y = y + x) ∧ (∀ x y z : M, (x + y) + z = x + (y + z)) ∧
    (∀ x y z : M, x + y = x + z → y = z) := by
  simp only [shoenfieldAlgTheory, Theory.model_iff, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, or_imp, forall_and, forall_eq, realize_axSuccPred, realize_axAddComm,
    realize_axAddAssoc, realize_axAddLeftCancel]

theorem models_shoenfieldCompleteTheory_iff : M ⊨ shoenfieldCompleteTheory ↔
    M ⊨ shoenfieldAlgTheory ∧
    (∀ m : ℕ, 0 < m → ∀ x y : M, nsmulVal m x = nsmulVal m y → x = y) ∧
    (∀ m n : ℕ, 0 < n → n < m →
      ∀ x y : M, (LinearArithOps.succ)^[n] (nsmulVal m x) ≠ nsmulVal m y) := by
  rw [shoenfieldCompleteTheory, Theory.model_iff, Theory.model_iff]
  refine ⟨fun h ↦ ⟨fun σ hσ ↦ h σ (.inl (.inl hσ)), fun m hm ↦ ?_, fun m n hn hnm ↦ ?_⟩, ?_⟩
  · simpa using h (torsionFreeSentence m) (.inl (.inr ⟨m, hm, rfl⟩))
  · simpa using h (nonDivisibleSentence m n) (.inr ⟨m, n, hn, hnm, rfl⟩)
  · rintro ⟨halg, htor, hdiv⟩ σ ((hσ | ⟨m, hm, rfl⟩) | ⟨m, n, hn, hnm, rfl⟩)
    exacts [halg σ hσ, by simpa using htor m hm, by simpa using hdiv m n hn hnm]
end RealizeSentences

/-! ### 3. Standard Model `ℕ`, Canonical Embedding, and $\Sigma_1$-Completeness -/

theorem models_shoenfieldBaseTheory_nat : ℕ ⊨ shoenfieldBaseTheory := by
  rw [models_shoenfieldBaseTheory_iff]; simp only [succ_nat, pred_nat]
  exact ⟨by omega, rfl, by omega, Nat.add_zero, fun _ _ ↦ rfl⟩

/-- `Theory.Model` instance for `ℕ ⊨ shoenfieldBaseTheory`. -/
instance instModelsShoenfieldBaseTheoryNat : ℕ ⊨ shoenfieldBaseTheory :=
  models_shoenfieldBaseTheory_nat

theorem models_shoenfieldAlgTheory_nat : ℕ ⊨ shoenfieldAlgTheory := by
  rw [models_shoenfieldAlgTheory_iff]; simp only [succ_nat, pred_nat]
  exact ⟨models_shoenfieldBaseTheory_nat, by omega, Nat.add_comm, Nat.add_assoc,
    fun _ _ _ ↦ Nat.add_left_cancel⟩

/-- The standard structure `ℕ` models `shoenfieldCompleteTheory`. -/
theorem models_shoenfieldCompleteTheory_nat : ℕ ⊨ shoenfieldCompleteTheory := by
  rw [models_shoenfieldCompleteTheory_iff]
  refine ⟨models_shoenfieldAlgTheory_nat, fun m hm _ _ hxy ↦ ?_, fun m n _ hnm _ _ heq ↦ ?_⟩
  · simp only [nsmulVal_eq_nsmul, smul_eq_mul] at hxy; exact Nat.eq_of_mul_eq_mul_left hm hxy
  · simp only [nsmulVal_eq_nsmul, smul_eq_mul, succ_iterate_nat] at heq
    have hmod := congrArg (· % m) heq
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hnm, Nat.mul_mod_right] at hmod; omega

theorem models_inductionSentence_nat {k : ℕ}
    (φ : linearArithmetic.BoundedFormula Empty (k + 1)) : ℕ ⊨ inductionSentence φ := by
  rw [realize_inductionSentence]; intro xs ⟨h0, hstep⟩ x
  induction x with | zero => exact h0 | succ x ih => exact hstep x ih

theorem models_openInductionTheory_nat : ℕ ⊨ openInductionTheory := by
  rw [Theory.model_iff]; rintro _ ⟨_, φ, _, rfl⟩; exact models_inductionSentence_nat φ

theorem models_literalInductionTheory_nat : ℕ ⊨ literalInductionTheory :=
  Theory.Model.mono models_openInductionTheory_nat fun _ ⟨k, φ, h, hσ⟩ ↦ ⟨k, φ, h.isQF, hσ⟩

/-- Reduces `Theory.Provable T σ` over `linearArithmetic` to compatible nonempty models of `T`. -/
theorem provable_of_forall_compatible {T : linearArithmetic.Theory} {σ : linearArithmetic.Sentence}
    (h : ∀ (M : Type) [Zero M] [Add M] [LinearArithOps M] [CompatibleLinearArithmetic M]
      [Nonempty M] [M ⊨ T], M ⊨ σ) : Theory.Provable T σ := by
  rw [Theory.provable_iff_models, Theory.models_sentence_iff]; intro M
  let z : Zero M := ⟨funMap (L := linearArithmetic) FuncSym.zero ![]⟩
  let a : Add M := ⟨fun x y ↦ funMap (L := linearArithmetic) FuncSym.add ![x, y]⟩
  let o : @LinearArithOps M z a :=
    { succ := fun x ↦ funMap (L := linearArithmetic) FuncSym.succ ![x]
      pred := fun x ↦ funMap (L := linearArithmetic) FuncSym.pred ![x] }
  exact @h M z a o (@CompatibleLinearArithmetic.mk M z a o inferInstance
    (fun x ↦ congrArg _ (Subsingleton.elim x ![]))
    (fun _ ↦ congrArg _ (funext fun | ⟨0, _⟩ => rfl))
    (fun _ ↦ congrArg _ (funext fun | ⟨0, _⟩ => rfl))
    (fun _ ↦ congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl))) inferInstance M.is_model

/-- `shoenfieldBaseTheory` proves successor injectivity `∀ x y, s(x) = s(y) → x = y`. -/
theorem provable_succ_inj : Theory.Provable shoenfieldBaseTheory axSuccInj :=
  provable_of_forall_compatible fun _ _ _ _ _ _ hM ↦ by
    obtain ⟨_, _, hps, _, _⟩ := models_shoenfieldBaseTheory_iff.mp hM
    rw [realize_axSuccInj]; intro x y hxy; rw [← hps x, hxy, hps y]

/-- Canonical embedding `n ↦ s^n(0)` of `ℕ` into any compatible model of `shoenfieldBaseTheory`. -/
def standardEmbedding (M : Type*) [Zero M] [Add M] [LinearArithOps M]
    [CompatibleLinearArithmetic M] [hM : M ⊨ shoenfieldBaseTheory] : ℕ ↪[linearArithmetic] M where
  toFun n := (LinearArithOps.succ)^[n] (0 : M)
  inj' {m n} h := by
    dsimp only at h; obtain ⟨h0s, _, hps, _, _⟩ := models_shoenfieldBaseTheory_iff.mp hM
    induction m generalizing n with
    | zero => cases n with
      | zero => rfl
      | succ n => exact (h0s _ (by simpa [Function.iterate_succ_apply'] using h)).elim
    | succ m ih => cases n with
      | zero => exact (h0s _ (by simpa [Function.iterate_succ_apply'] using h.symm)).elim
      | succ n => rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
                  exact congrArg Nat.succ (ih (by rw [← hps (_^[m] 0), h, hps]))
  map_fun' {_} f x := by
    obtain ⟨_, hp0, hps, ha0, has⟩ := models_shoenfieldBaseTheory_iff.mp hM
    cases f with
    | zero => simp | succ => simp [Function.iterate_succ_apply']
    | pred =>
      simp only [CompatibleLinearArithmetic.funMap_pred, pred_nat, Function.comp_apply]
      cases x 0 with | zero => simp [hp0] | succ _ => simp [Function.iterate_succ_apply', hps]
    | add =>
      simp only [CompatibleLinearArithmetic.funMap_add, Function.comp_apply]
      induction x 1 with
      | zero => simp [ha0]
      | succ _ ih =>
        rw [Nat.add_succ, Function.iterate_succ_apply', Function.iterate_succ_apply', has, ih]
  map_rel' {_} r := r.elim

@[simp] theorem standardEmbedding_apply (M : Type*) [Zero M] [Add M] [LinearArithOps M]
    [CompatibleLinearArithmetic M] [M ⊨ shoenfieldBaseTheory] (n : ℕ) :
    standardEmbedding M n = (LinearArithOps.succ)^[n] (0 : M) := by rfl

/-- Ground term evaluation for `Term Empty` in `shoenfieldBaseTheory`. -/
theorem provable_closedTerm_eq_numeral (t : linearArithmetic.Term Empty) :
    Theory.Provable shoenfieldBaseTheory
      ((t.relabel Sum.inl : linearArithmetic.Term (Empty ⊕ Fin 0)) ='
        numeral (t.realize Empty.elim)) :=
  provable_of_forall_compatible fun M _ _ _ _ _ _ ↦ by
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
      Term.realize_relabel, realize_numeral]
    have hcomp : (Sum.elim (default : Empty → M) (default : Fin 0 → M) ∘ Sum.inl) =
        (standardEmbedding M ∘ Empty.elim) := funext fun e ↦ e.elim
    rw [hcomp, HomClass.realize_term (standardEmbedding M), standardEmbedding_apply]

/-- Distinct numerals are provably unequal in `shoenfieldBaseTheory`. -/
theorem provable_numeral_ne_of_ne {m n : ℕ} (hmn : m ≠ n) :
    Theory.Provable shoenfieldBaseTheory
      (∼((numeral m : linearArithmetic.Term (Empty ⊕ Fin 0)) =' numeral n)) :=
  provable_of_forall_compatible fun M _ _ _ _ _ _ ↦ by
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, realize_numeral]
    exact (standardEmbedding M).injective.ne hmn

theorem provable_of_isQF_of_models_nat {φ : linearArithmetic.Sentence}
    (hφ : φ.IsQF) (hnat : ℕ ⊨ φ) : Theory.Provable shoenfieldBaseTheory φ :=
  provable_of_forall_compatible fun M _ _ _ _ _ _ ↦ by
    simp only [Sentence.Realize, Formula.Realize] at hnat ⊢
    convert (hφ.realize_embedding (standardEmbedding M)).mpr hnat

/-- Every quantifier-free sentence is decided by `shoenfieldBaseTheory`. -/
theorem provable_or_provable_not_of_isQF {φ : linearArithmetic.Sentence} (hφ : φ.IsQF) :
    Theory.Provable shoenfieldBaseTheory φ ∨ Theory.Provable shoenfieldBaseTheory (∼φ) := by
  by_cases h : ℕ ⊨ φ
  · exact .inl (provable_of_isQF_of_models_nat hφ h)
  · exact .inr (provable_of_isQF_of_models_nat hφ.not
      (by simpa [Sentence.Realize, Formula.Realize] using h))

private lemma isExistential_of_isSigma_one {L : Language} {α : Type*} :
    ∀ {k : ℕ} {φ : L.BoundedFormula α k}, BoundedFormula.IsSigma 1 φ → φ.IsExistential :=
  fun h ↦ BoundedFormula.IsSigmaSucc.recOn h BoundedFormula.IsExistential.of_isQF fun _ ih ↦ ih.ex

/-- $\Sigma_1$-completeness (`∃₁`-completeness) of `shoenfieldBaseTheory`. -/
theorem provable_of_isSigma_one_of_models_nat {σ : linearArithmetic.Sentence}
    (hσ : BoundedFormula.IsSigma 1 σ) (hnat : ℕ ⊨ σ) : Theory.Provable shoenfieldBaseTheory σ :=
  provable_of_forall_compatible fun M _ _ _ _ _ _ ↦ by
    simp only [Sentence.Realize, Formula.Realize] at hnat ⊢
    convert (isExistential_of_isSigma_one hσ).realize_embedding (standardEmbedding M) hnat

/-! ### 4. Literal Induction Derives `shoenfieldAlgTheory` -/

private lemma litInd_apply {M : Type*} [Zero M] [Add M] [LinearArithOps M]
    [CompatibleLinearArithmetic M] (hlit : M ⊨ literalInductionTheory) {k : ℕ}
    (φ : linearArithmetic.BoundedFormula Empty (k + 1)) (hφ : φ.IsLiteral) (xs : Fin k → M)
    (h0 : φ.Realize Empty.elim (Fin.snoc xs 0))
    (hs : ∀ x, φ.Realize Empty.elim (Fin.snoc xs x) →
      φ.Realize Empty.elim (Fin.snoc xs (LinearArithOps.succ x))) (x : M) :
    φ.Realize Empty.elim (Fin.snoc xs x) :=
  (realize_inductionSentence φ).mp
    (hlit.realize_of_mem (inductionSentence φ) ⟨k, φ, hφ, rfl⟩) xs ⟨h0, hs⟩ x

/-- Compatible models of `shoenfieldBaseTheory ∪ literalInductionTheory` satisfy `(B1)`–`(B4)`. -/
theorem models_shoenfieldAlgTheory_of_literalInduction {M : Type*} [Zero M] [Add M]
    [LinearArithOps M] [CompatibleLinearArithmetic M]
    (hbase : M ⊨ shoenfieldBaseTheory) (hlit : M ⊨ literalInductionTheory) :
    M ⊨ shoenfieldAlgTheory := by
  obtain ⟨_, _, hps, ha0, has⟩ := models_shoenfieldBaseTheory_iff.mp hbase
  let BF := linearArithmetic.BoundedFormula Empty
  have hzero_add : ∀ x : M, (0 : M) + x = x := fun x ↦ by
    let φ : BF 1 := ((0 : linearArithmetic.Term _) + &0) =' &0
    simpa [φ] using litInd_apply hlit φ (IsAtomic.equal _ _).isLiteral ![] (by simp [φ, ha0])
      (fun y ih ↦ by simp_all [φ]) x
  have hsucc_add : ∀ x y : M, LinearArithOps.succ x + y = LinearArithOps.succ (x + y) :=
    fun x y ↦ by
      let φ : BF 2 := (succTerm &0 + &1) =' succTerm (&0 + &1)
      simpa [φ, snoc2_1] using litInd_apply hlit φ (IsAtomic.equal _ _).isLiteral ![x]
        (by simp [φ, ha0]) (fun z ih ↦ by simp_all [φ]) y
  have hcomm : ∀ x y : M, x + y = y + x := fun x y ↦ by
    let φ : BF 2 := ((&0 : linearArithmetic.Term _) + &1) =' (&1 + &0)
    simpa [φ, snoc2_1] using litInd_apply hlit φ (IsAtomic.equal _ _).isLiteral ![x]
      (by simp [φ, ha0, hzero_add]) (fun z ih ↦ by simp_all [φ]) y
  have hassoc : ∀ x y z : M, (x + y) + z = x + (y + z) := fun x y z ↦ by
    let φ : BF 3 := (((&0 : linearArithmetic.Term _) + &1) + &2) =' (&0 + (&1 + &2))
    simpa [φ, snoc3_1, snoc3_2] using litInd_apply hlit φ (IsAtomic.equal _ _).isLiteral ![x, y]
      (by simp [φ, ha0]) (fun w ih ↦ by simp_all [φ]) z
  have hsp : ∀ a : M, a ≠ 0 → a = LinearArithOps.succ (LinearArithOps.pred a) := fun a ha ↦ by
    by_contra hne; let ψ : BF 2 := ∼((&1 : linearArithmetic.Term _) =' &0)
    have hall := litInd_apply hlit ψ (IsAtomic.equal _ _).isLiteral_not ![a] (by simp [ψ, ha.symm])
      (fun x _ hsx ↦ hne (by
        have h1 : LinearArithOps.succ x = a := by simpa [ψ] using hsx
        rw [← h1, hps])) a
    simp [ψ] at hall
  have hcancel : ∀ x y z : M, x + y = x + z → y = z := fun x y z hxyz ↦ by
    by_contra hyz; let χ : BF 3 := ∼(((&2 : linearArithmetic.Term _) + &0) =' (&2 + &1))
    have hall := litInd_apply hlit χ (IsAtomic.equal _ _).isLiteral_not ![y, z]
      (by simp [χ, hzero_add, hyz]) (fun w ih hsw ↦ ih (by
        have h1 : LinearArithOps.succ (w + y) = LinearArithOps.succ (w + z) := by
          simpa [χ, snoc3_1, snoc3_2, hsucc_add] using hsw
        simpa [χ, snoc3_1, snoc3_2] using (by rw [← hps (w + y), h1, hps] : w + y = w + z))) x
    exact (by simpa [χ, snoc3_1, snoc3_2] using hall : x + y ≠ x + z) hxyz
  exact models_shoenfieldAlgTheory_iff.mpr ⟨hbase, hsp, hcomm, hassoc, hcancel⟩

/-- `shoenfieldBaseTheory ∪ literalInductionTheory` proves every axiom of `shoenfieldAlgTheory`. -/
theorem provable_shoenfieldAlgTheory_of_mem {σ : linearArithmetic.Sentence}
    (hσ : σ ∈ shoenfieldAlgTheory) :
    Theory.Provable (shoenfieldBaseTheory ∪ literalInductionTheory) σ :=
  provable_of_forall_compatible fun _ _ _ _ _ _ hM ↦
    (models_shoenfieldAlgTheory_of_literalInduction (Theory.Model.mono hM Set.subset_union_left)
      (Theory.Model.mono hM Set.subset_union_right)).realize_of_mem σ hσ

/-! ### 5. Nonstandard Countermodels for Torsion-Freeness and Indivisibility -/

private lemma proj_nsmulVal {M B : Type*} [Zero M] [Add M] [AddMonoid B] (π : M → B)
    (h0 : π 0 = 0) (ha : ∀ x y, π (x + y) = π x + π y) (m : ℕ) (x : M) :
    π (nsmulVal m x) = m • π x := by
  induction m with | zero => simp [h0] | succ _ ih => rw [nsmulVal_succ, ha, ih, succ_nsmul']

private lemma models_alg_of_proj {M A : Type*} [Zero M] [Add M] [LinearArithOps M]
    [CompatibleLinearArithmetic M] [AddCommGroup A] (π : M → ℕ × A) (hπ : Function.Injective π)
    (u : A) (h0 : π 0 = (0, 0)) (ha : ∀ x y, π (x + y) = π x + π y)
    (hs : ∀ x, π (LinearArithOps.succ x) = ((π x).1, (π x).2 + u))
    (hp0 : LinearArithOps.pred (0 : M) = 0)
    (hp : ∀ x : M, x ≠ 0 → π (LinearArithOps.pred x) = ((π x).1, (π x).2 - u))
    (hne : ∀ x : M, LinearArithOps.succ x ≠ 0) : M ⊨ shoenfieldAlgTheory := by
  rw [models_shoenfieldAlgTheory_iff, models_shoenfieldBaseTheory_iff]
  refine ⟨⟨fun x ↦ (hne x).symm, hp0, fun x ↦ hπ (by rw [hp _ (hne x), hs]; simp),
    fun x ↦ hπ (by rw [ha, h0]; exact add_zero (π x)),
    fun x y ↦ hπ (by rw [ha, hs, hs, ha]; exact Prod.ext rfl (add_assoc _ _ _).symm)⟩,
    fun x hx ↦ hπ (by rw [hs, hp x hx]; simp), fun x y ↦ hπ (by rw [ha, ha, add_comm]),
    fun x y z ↦ hπ (by rw [ha, ha, ha, ha, add_assoc]), fun x y z h ↦ hπ ?_⟩
  have hv : π x + π y = π x + π z := by rw [← ha, h, ha]
  exact Prod.ext (Nat.add_left_cancel (congrArg Prod.fst hv))
    (add_left_cancel (congrArg Prod.snd hv))

/-- Nonstandard countermodel `{(a, z, r) : ℕ × ℤ × ZMod m // a = 0 → 0 ≤ z ∧ r = 0}`. -/
@[expose] def TorsionCountermodel (m : ℕ) : Type :=
  {p : ℕ × ℤ × ZMod m // p.1 = 0 → 0 ≤ p.2.1 ∧ p.2.2 = 0}

/-- Zero `(0, 0, 0)` on `TorsionCountermodel m`. -/
instance instZeroTorsionCountermodel (m : ℕ) : Zero (TorsionCountermodel m) :=
  ⟨Subtype.mk (0, 0, 0) fun _ ↦ ⟨le_rfl, rfl⟩⟩

/-- Componentwise addition on `TorsionCountermodel m`. -/
instance instAddTorsionCountermodel (m : ℕ) : Add (TorsionCountermodel m) :=
  ⟨fun x y ↦ Subtype.mk (x.val + y.val) fun h0 ↦
    ⟨add_nonneg (x.property (Nat.eq_zero_of_add_eq_zero_right h0)).1
      (y.property (Nat.eq_zero_of_add_eq_zero_left h0)).1,
     by simp [(x.property (Nat.eq_zero_of_add_eq_zero_right h0)).2,
       (y.property (Nat.eq_zero_of_add_eq_zero_left h0)).2]⟩⟩

/-- `(0, s, p, +)` operations on `TorsionCountermodel m`. -/
instance instLinearArithOpsTorsion (m : ℕ) : LinearArithOps (TorsionCountermodel m) where
  succ x := Subtype.mk (x.val.1, x.val.2.1 + 1, x.val.2.2) fun h0 ↦
    ⟨add_nonneg (x.property h0).1 zero_le_one, (x.property h0).2⟩
  pred x := if h : x.val.1 = 0 ∧ x.val.2.1 = 0 then 0
    else Subtype.mk (x.val.1, x.val.2.1 - 1, x.val.2.2) fun h0 ↦ by
      dsimp only at h0 ⊢; have : x.val.2.1 ≠ 0 := fun hz ↦ h ⟨h0, hz⟩
      exact ⟨by have := (x.property h0).1; omega, (x.property h0).2⟩

/-- Canonical `CompatibleLinearArithmetic` instance on `TorsionCountermodel m`. -/
instance instCompatibleLinearArithmeticTorsion (m : ℕ) :
    CompatibleLinearArithmetic (TorsionCountermodel m) :=
  compatibleLinearArithmeticOf (TorsionCountermodel m)

/-- For every `m : ℕ`, `TorsionCountermodel m` models `shoenfieldAlgTheory`. -/
theorem models_shoenfieldAlgTheory_torsionCountermodel (m : ℕ) :
    TorsionCountermodel m ⊨ shoenfieldAlgTheory :=
  models_alg_of_proj (fun u : TorsionCountermodel m ↦ u.val) Subtype.val_injective (1, 0)
    rfl (fun _ _ ↦ rfl) (fun x ↦ Prod.ext rfl (Prod.ext rfl (add_zero x.val.2.2).symm))
    (by simp [LinearArithOps.pred]; rfl)
    (fun x hx ↦ by
      have hn : ¬ (x.val.1 = 0 ∧ x.val.2.1 = 0) := fun ⟨ha, hz⟩ ↦
        hx (Subtype.ext (Prod.ext ha (Prod.ext hz (x.property ha).2)))
      simp only [LinearArithOps.pred, hn, ↓reduceDIte]
      exact Prod.ext rfl (Prod.ext rfl (sub_zero _).symm))
    (fun x hx ↦ by
      have hv := congrArg Subtype.val hx; have := (x.property (Prod.mk.inj hv).1).1
      have := (Prod.mk.inj (Prod.mk.inj hv).2).1; omega)

/-- For every `2 ≤ m`, `TorsionCountermodel m` refutes `torsionFreeSentence m`. -/
theorem not_models_torsionFreeSentence_torsionCountermodel {m : ℕ} (hm : 2 ≤ m) :
    ¬ (TorsionCountermodel m ⊨ torsionFreeSentence m) := by
  rw [realize_torsionFreeSentence]; push Not; let π := fun u : TorsionCountermodel m ↦ u.val
  let x : TorsionCountermodel m := Subtype.mk (1, 0, 0) (by simp)
  let y : TorsionCountermodel m := Subtype.mk (1, 0, 1) (by simp)
  refine ⟨x, y, Subtype.ext ?_, fun hxy ↦ ?_⟩
  · change π (nsmulVal m x) = π (nsmulVal m y)
    rw [proj_nsmulVal π rfl (fun _ _ ↦ rfl), proj_nsmulVal π rfl (fun _ _ ↦ rfl)]; simp [π, x, y]
  · have : Fact (1 < m) := ⟨by omega⟩
    exact one_ne_zero (congrArg (fun u : TorsionCountermodel m ↦ u.val.2.2) hxy).symm

/-- Nonstandard countermodel `{(a, q) : ℕ × ℚ // a = 0 → ∃ k : ℕ, q = k}`. -/
@[expose] def DivisibleCountermodel : Type := {p : ℕ × ℚ // p.1 = 0 → ∃ k : ℕ, p.2 = k}

/-- Zero `(0, 0)` on `DivisibleCountermodel`. -/
instance instZeroDivisibleCountermodel : Zero DivisibleCountermodel :=
  ⟨Subtype.mk (0, 0) fun _ ↦ ⟨0, by simp⟩⟩

/-- Componentwise addition on `DivisibleCountermodel`. -/
instance instAddDivisibleCountermodel : Add DivisibleCountermodel :=
  ⟨fun x y ↦ Subtype.mk (x.val + y.val) fun h0 ↦ by
    obtain ⟨k₁, h₁⟩ := x.property (Nat.eq_zero_of_add_eq_zero_right h0)
    obtain ⟨k₂, h₂⟩ := y.property (Nat.eq_zero_of_add_eq_zero_left h0)
    exact ⟨k₁ + k₂, by simp [h₁, h₂]⟩⟩

/-- `(0, s, p, +)` operations on `DivisibleCountermodel`. -/
instance instLinearArithOpsDivisible : LinearArithOps DivisibleCountermodel where
  succ x := Subtype.mk (x.val.1, x.val.2 + 1) fun h0 ↦ by
    obtain ⟨k, hk⟩ := x.property h0; exact ⟨k + 1, by simp [hk]⟩
  pred x := if h : x.val.1 = 0 ∧ x.val.2 = 0 then 0
    else Subtype.mk (x.val.1, x.val.2 - 1) fun h0 ↦ by
      obtain ⟨k, hk⟩ := x.property h0; rcases k with _ | k
      · exact (h ⟨h0, by simpa using hk⟩).elim
      · exact ⟨k, by simp [hk]⟩

/-- Canonical `CompatibleLinearArithmetic` instance on `DivisibleCountermodel`. -/
instance instCompatibleLinearArithmeticDivisible :
    CompatibleLinearArithmetic DivisibleCountermodel :=
  compatibleLinearArithmeticOf DivisibleCountermodel

/-- `DivisibleCountermodel` models `shoenfieldAlgTheory`. -/
theorem models_shoenfieldAlgTheory_divisibleCountermodel :
    DivisibleCountermodel ⊨ shoenfieldAlgTheory :=
  models_alg_of_proj (fun u : DivisibleCountermodel ↦ u.val) Subtype.val_injective 1
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (by simp [LinearArithOps.pred]; rfl)
    (fun x hx ↦ by
      have hn : ¬ (x.val.1 = 0 ∧ x.val.2 = 0) := fun ⟨ha, hq⟩ ↦ hx (Subtype.ext (Prod.ext ha hq))
      simp [LinearArithOps.pred, hn])
    (fun x hx ↦ by
      have hv := congrArg Subtype.val hx; obtain ⟨k, hk⟩ := x.property (Prod.mk.inj hv).1
      have hq : (k : ℚ) + 1 = 0 := by rw [← hk]; exact (Prod.mk.inj hv).2
      exact absurd hq (ne_of_gt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one)))

/-- For all `0 < n` and `n < m`, `DivisibleCountermodel` refutes `nonDivisibleSentence m n`. -/
theorem not_models_nonDivisibleSentence_divisibleCountermodel {m n : ℕ}
    (hn : 0 < n) (hnm : n < m) : ¬ (DivisibleCountermodel ⊨ nonDivisibleSentence m n) := by
  let π := fun u : DivisibleCountermodel ↦ u.val
  have hiter : ∀ (k : ℕ) (u : DivisibleCountermodel),
      π ((LinearArithOps.succ)^[k] u) = ((π u).1, (π u).2 + (k : ℚ)) := fun k u ↦ by
    induction k generalizing u with
    | zero => simp [π]
    | succ k ih => rw [Function.iterate_succ_apply, ih]; dsimp [π, LinearArithOps.succ]
                   rw [Nat.cast_succ, ← add_assoc, add_right_comm u.val.2 1 (k : ℚ)]
  rw [realize_nonDivisibleSentence]; push Not
  let x : DivisibleCountermodel := Subtype.mk (1, 0) (by simp)
  let y : DivisibleCountermodel := Subtype.mk (1, (n : ℚ) / (m : ℚ)) (by simp)
  refine ⟨x, y, Subtype.ext ?_⟩
  change π ((LinearArithOps.succ)^[n] (nsmulVal m x)) = π (nsmulVal m y)
  rw [hiter, proj_nsmulVal π rfl (fun _ _ ↦ rfl), proj_nsmulVal π rfl (fun _ _ ↦ rfl)]
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hn.trans hnm))
  simp [π, x, y, mul_div_cancel₀ _ hm0]
end LinearArithmetic
end FirstOrder
