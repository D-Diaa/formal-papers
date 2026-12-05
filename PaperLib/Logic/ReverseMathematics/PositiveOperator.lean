module

public import PaperLib.Logic.ReverseMathematics.ArithmeticalFormula
public import PaperLib.Logic.ReverseMathematics.OperatorStage

import Mathlib.Tactic.FinCases

/-!
# Positive Arithmetical Formulas, Monotone Operators, and the Fixed-Point Schema $\mathsf{FP}$

This module formalizes $X$-positive first-order arithmetical formulas in negation normal form,
monotone positive arithmetical operators and their Knaster–Tarski least fixed points, models of the
positive fixed-point schema ($\mathsf{FP}$), the implication $\mathsf{FP} \implies \mathsf{ACA}_0$,
and the inductive accessibility bridge over $\mathsf{ACA}_0$ $\omega$-models:
- $X$-positive first-order arithmetical formulas `PosArithFormula m k` with Tarskian satisfaction
  `PosArithFormula.Holds`, monotonicity in the positive target set $X$
  (`PosArithFormula.holds_mono`), variable renaming/substitution, set-parameter shifting,
  single-parameter compilation (`PosArithFormula.packToSingleParam`), hierarchy pre-union
  compilation (`PosArithFormula.toPreUnionFormula`), and injective Gödel coding
  (`PosArithFormula.encode`, `PosArithFormula.decode`, `PosArithFormula.encode_injective`);
- induced monotone set operators `PosArithFormula.operator`, bundled order homomorphisms
  `PosArithFormula.orderHom`, Knaster–Tarski least fixed points `PosArithFormula.lfp` bridged to
  `opLfp` and `operatorStageUnion`, the definability predicate `IsPosArithOperatorOver`, and
  concrete positive and negative operator witnesses (`id`, `X ↦ {0} ∪ (· + 1) '' X`, `compl`);
- $\omega$-models `IsFPModel` of the positive fixed-point schema $\mathsf{FP}$, the implication
  `IsFPModel.isACA0Model` ($\mathsf{FP} \implies \mathsf{ACA}_0$), and nontrivial positive and
  negative model witnesses;
- the $\mathsf{ACA}_0$ inductive least-fixed-point and $\mathcal{M}$-well-foundedness bridge
  (`IsACA0Model.isRelWellFounded_of_forall_pair_mem`,
  `IsACA0Model.forall_pair_mem_of_isRelWellFounded`,
  `IsACA0Model.forall_pair_mem_iff_isRelWellFounded`) together with syntactic progressive-closure
  encoding `PosArithFormula.paramProgFormula`.

## Main declarations

* `PosArithFormula`, `PosArithFormula.Holds`, `PosArithFormula.holds_mono`,
  `PosArithFormula.substVars`, `PosArithFormula.renameVars`, `PosArithFormula.liftVar`,
  `PosArithFormula.specSecond`, `PosArithFormula.mapParams`, `PosArithFormula.shiftParams`,
  `PosArithFormula.packToSingleParam`, `PosArithFormula.toPreUnionFormula`,
  `PosArithFormula.encode`, `PosArithFormula.decode`, `PosArithFormula.encode_injective`:
  $X$-positive arithmetical formulas, Tarskian semantics, transformations, and Gödel coding.
* `PosArithFormula.operator`, `PosArithFormula.operator_mono`, `PosArithFormula.orderHom`,
  `PosArithFormula.lfp`, `PosArithFormula.lfp_eq_operatorStageUnion`,
  `PosArithFormula.operator_lfp_eq`, `PosArithFormula.lfp_subset_of_operator_subset`,
  `PosArithFormula.isLeast_lfp`: positive set operators and Knaster–Tarski least fixed points.
* `IsPosArithOperatorOver`, `IsPosArithOperatorOver.monotone`, `isPosArithOperatorOver_id`,
  `isPosArithOperatorOver_zero_union_succ_image`, `not_isPosArithOperatorOver_compl`, `IsFPModel`,
  `IsFPModel.isACA0Model`, `isFPModel_univ`, `not_isFPModel_empty`, `not_isFPModel_singleton_univ`,
  `not_isFPModel_singleton_empty`, `exists_isFPModel_nontrivial`,
  `exists_not_isFPModel_nontrivial`: positive operators over $\mathcal{M}$ and $\mathsf{FP}$
  $\omega$-models.
* `IsACA0Model.isRelWellFounded_of_forall_pair_mem`,
  `IsACA0Model.forall_pair_mem_of_isRelWellFounded`,
  `IsACA0Model.forall_pair_mem_iff_isRelWellFounded`, `PosArithFormula.paramProgFormula`,
  `PosArithFormula.operator_paramProgFormula_subset_iff`,
  `IsACA0Model.forall_pair_mem_lfp_paramProgFormula_iff_isRelWellFounded`: $\mathsf{ACA}_0$
  inductive accessibility bridge and syntactic progressive-closure operator.
-/

@[expose] public section

section PosArithFormulas

/-- $X$-positive first-order arithmetical formulas in negation normal form with $m$ free number
variables, a distinguished positive set variable $X$, and $k$ set parameters. -/
inductive PosArithFormula : ℕ → ℕ → Type
  /-- $X$-free first-order arithmetical base formula $\psi \in \mathrm{ArithFormula}\;m\;k$. -/
  | base {m k : ℕ} (ψ : ArithFormula m k) : PosArithFormula m k
  /-- Positive membership atom $t \in X$ in the distinguished target set $X$. -/
  | memTarget {m k : ℕ} (t : ArithTerm m) : PosArithFormula m k
  /-- Conjunction $\varphi_1 \land \varphi_2$. -/
  | and {m k : ℕ} (φ₁ φ₂ : PosArithFormula m k) : PosArithFormula m k
  /-- Disjunction $\varphi_1 \lor \varphi_2$. -/
  | or {m k : ℕ} (φ₁ φ₂ : PosArithFormula m k) : PosArithFormula m k
  /-- Universal number quantification $\forall x \in \mathbb{N}$ binding variable $0$. -/
  | all {m k : ℕ} (φ : PosArithFormula (m + 1) k) : PosArithFormula m k
  /-- Existential number quantification $\exists x \in \mathbb{N}$ binding variable $0$. -/
  | ex {m k : ℕ} (φ : PosArithFormula (m + 1) k) : PosArithFormula m k
  deriving DecidableEq

namespace PosArithFormula

/-- Default $X$-positive arithmetical formula `base .bot`. -/
instance instInhabited (m k : ℕ) : Inhabited (PosArithFormula m k) := ⟨.base .bot⟩

/-- `PosArithFormula m k` is nontrivial, witnessed by `base .bot` and `memTarget (.const 0)`. -/
instance instNontrivial (m k : ℕ) : Nontrivial (PosArithFormula m k) :=
  ⟨⟨.base .bot, .memTarget (.const 0), fun h ↦ by nomatch h⟩⟩

/-- Derived falsity constant $\bot$ in `PosArithFormula m k`. -/
def bot {m k : ℕ} : PosArithFormula m k := .base .bot

/-- Definitional unfolding of `PosArithFormula.bot`. -/
theorem bot_def {m k : ℕ} : (bot : PosArithFormula m k) = .base .bot := rfl

/-- Derived truth constant $\top$ in `PosArithFormula m k`. -/
def top {m k : ℕ} : PosArithFormula m k := .base .top

/-- Definitional unfolding of `PosArithFormula.top`. -/
theorem top_def {m k : ℕ} : (top : PosArithFormula m k) = .base .top := rfl

/-- Negation-normal-form bounded universal quantifier $\forall x < b,\; \varphi(x, \dots)$. -/
def ball {m k : ℕ} (b : ArithTerm m) (φ : PosArithFormula (m + 1) k) : PosArithFormula m k :=
  .all (.or (.base (.le b.lift (.var 0))) φ)

/-- Definitional unfolding of `PosArithFormula.ball`. -/
theorem ball_def {m k : ℕ} (b : ArithTerm m) (φ : PosArithFormula (m + 1) k) :
    ball b φ = .all (.or (.base (.le b.lift (.var 0))) φ) := rfl

/-- Bounded existential quantifier $\exists x < b,\; \varphi(x, \dots)$. -/
def bex {m k : ℕ} (b : ArithTerm m) (φ : PosArithFormula (m + 1) k) : PosArithFormula m k :=
  .ex (.and (.base (.lt (.var 0) b.lift)) φ)

/-- Definitional unfolding of `PosArithFormula.bex`. -/
theorem bex_def {m k : ℕ} (b : ArithTerm m) (φ : PosArithFormula (m + 1) k) :
    bex b φ = .ex (.and (.base (.lt (.var 0) b.lift)) φ) := rfl

/-- Tarskian satisfaction $\mathbb{N} \vDash \varphi[v, X, Y]$ for an $X$-positive formula. -/
def Holds {m k : ℕ} (φ : PosArithFormula m k) (v : Fin m → ℕ) (X : Set ℕ)
    (Y : Fin k → Set ℕ) : Prop :=
  match φ with
  | .base ψ => ψ.Holds v Y
  | .memTarget t => t.eval v ∈ X
  | .and φ₁ φ₂ => φ₁.Holds v X Y ∧ φ₂.Holds v X Y
  | .or φ₁ φ₂ => φ₁.Holds v X Y ∨ φ₂.Holds v X Y
  | .all φ => ∀ x : ℕ, φ.Holds (Fin.cons x v) X Y
  | .ex φ => ∃ x : ℕ, φ.Holds (Fin.cons x v) X Y

section HoldsSimp
variable {m k : ℕ} (φ₁ φ₂ : PosArithFormula m k) (v : Fin m → ℕ) (X : Set ℕ) (Y : Fin k → Set ℕ)
/-- Satisfaction of `base ψ` agrees with `ψ.Holds v Y`. -/
@[simp, grind =] theorem holds_base (ψ : ArithFormula m k) :
    (base ψ).Holds v X Y ↔ ψ.Holds v Y := Iff.rfl

/-- Satisfaction of `memTarget t` holds iff `t.eval v ∈ X`. -/
@[simp, grind =] theorem holds_memTarget (t : ArithTerm m) :
    (memTarget (k := k) t).Holds v X Y ↔ t.eval v ∈ X := Iff.rfl

/-- Satisfaction of `and φ₁ φ₂` is conjunction of satisfaction. -/
@[simp, grind =] theorem holds_and :
    (and φ₁ φ₂).Holds v X Y ↔ φ₁.Holds v X Y ∧ φ₂.Holds v X Y := Iff.rfl

/-- Satisfaction of `or φ₁ φ₂` is disjunction of satisfaction. -/
@[simp, grind =] theorem holds_or :
    (or φ₁ φ₂).Holds v X Y ↔ φ₁.Holds v X Y ∨ φ₂.Holds v X Y := Iff.rfl

/-- Satisfaction of `φ.all` universally quantifies over `ℕ` in variable $0$. -/
@[simp, grind =] theorem holds_all (φ : PosArithFormula (m + 1) k) :
    φ.all.Holds v X Y ↔ ∀ x : ℕ, φ.Holds (Fin.cons x v) X Y := Iff.rfl

/-- Satisfaction of `φ.ex` existentially quantifies over `ℕ` in variable $0$. -/
@[simp, grind =] theorem holds_ex (φ : PosArithFormula (m + 1) k) :
    φ.ex.Holds v X Y ↔ ∃ x : ℕ, φ.Holds (Fin.cons x v) X Y := Iff.rfl

/-- Satisfaction of `PosArithFormula.bot` is `False`. -/
@[simp, grind =] theorem holds_bot : (bot : PosArithFormula m k).Holds v X Y ↔ False := Iff.rfl

/-- Satisfaction of `PosArithFormula.top` is `True`. -/
@[simp, grind =] theorem holds_top : (top : PosArithFormula m k).Holds v X Y ↔ True := by
  simp [top_def]

/-- Satisfaction of `ball b φ` universally quantifies over `x < b.eval v`. -/
@[simp, grind =] theorem holds_ball (b : ArithTerm m) (φ : PosArithFormula (m + 1) k) :
    (ball b φ).Holds v X Y ↔ ∀ x < b.eval v, φ.Holds (Fin.cons x v) X Y := by
  simp only [ball_def, holds_all, holds_or, holds_base, ArithFormula.holds_le,
    ArithTerm.eval_lift, ArithTerm.eval_var, Fin.cons_zero]
  refine forall_congr' fun x ↦
    ⟨fun h hx ↦ h.elim (fun hle ↦ absurd hx (not_lt_of_ge hle)) id, fun h ↦ ?_⟩
  rcases le_or_gt (b.eval v) x with hle | hlt
  · exact Or.inl hle
  · exact Or.inr (h hlt)

/-- Satisfaction of `bex b φ` existentially quantifies over `x < b.eval v`. -/
@[simp, grind =] theorem holds_bex (b : ArithTerm m) (φ : PosArithFormula (m + 1) k) :
    (bex b φ).Holds v X Y ↔ ∃ x < b.eval v, φ.Holds (Fin.cons x v) X Y := by
  simp [bex_def]
end HoldsSimp

/-- Congruence of `PosArithFormula.Holds` under pointwise equal assignments and parameters. -/
theorem holds_congr {m k : ℕ} (φ : PosArithFormula m k) {v₁ v₂ : Fin m → ℕ} {X₁ X₂ : Set ℕ}
    {Y₁ Y₂ : Fin k → Set ℕ} (hv : ∀ j : Fin m, v₁ j = v₂ j) (hX : X₁ = X₂)
    (hY : ∀ i : Fin k, Y₁ i = Y₂ i) : φ.Holds v₁ X₁ Y₁ ↔ φ.Holds v₂ X₂ Y₂ := by
  rw [funext hv, hX, funext hY]

/-- Monotonicity of `PosArithFormula.Holds` in the positive target set $X \subseteq X'$. -/
theorem holds_mono {m k : ℕ} (φ : PosArithFormula m k) {v : Fin m → ℕ} {X X' : Set ℕ}
    {Y : Fin k → Set ℕ} (hXX' : X ⊆ X') (h : φ.Holds v X Y) : φ.Holds v X' Y := by
  induction φ with
  | base _ => exact h
  | memTarget _ => exact hXX' h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ ih₁ ih₂ => exact h.elim (Or.inl ∘ ih₁) (Or.inr ∘ ih₂)
  | all _ ih => exact fun x ↦ ih (h x)
  | ex _ ih => rcases h with ⟨x, hx⟩; exact ⟨x, ih hx⟩

/-- Simultaneous substitution of arithmetical terms for free number variables in $\varphi$. -/
def substVars {m m' k : ℕ} (σ : Fin m → ArithTerm m') : PosArithFormula m k → PosArithFormula m' k
  | .base ψ => .base (ψ.substVars σ)
  | .memTarget t => .memTarget (t.subst σ)
  | .and φ₁ φ₂ => .and (φ₁.substVars σ) (φ₂.substVars σ)
  | .or φ₁ φ₂ => .or (φ₁.substVars σ) (φ₂.substVars σ)
  | .all φ => .all (φ.substVars (ArithTerm.liftSubst σ))
  | .ex φ => .ex (φ.substVars (ArithTerm.liftSubst σ))

/-- Satisfaction of $X$-positive formulas commutes with simultaneous term substitution. -/
@[simp, grind =] theorem holds_substVars {m m' k : ℕ} (σ : Fin m → ArithTerm m')
    (φ : PosArithFormula m k) (v : Fin m' → ℕ) (X : Set ℕ) (Y : Fin k → Set ℕ) :
    (φ.substVars σ).Holds v X Y ↔ φ.Holds (fun i ↦ (σ i).eval v) X Y := by
  induction φ generalizing m' with
  | base ψ => simp [substVars]
  | memTarget t => simp [substVars]
  | and φ₁ φ₂ ih₁ ih₂ => simp [substVars, ih₁, ih₂]
  | or φ₁ φ₂ ih₁ ih₂ => simp [substVars, ih₁, ih₂]
  | all φ ih => simp [substVars, ih, ArithTerm.eval_liftSubst]
  | ex φ ih => simp [substVars, ih, ArithTerm.eval_liftSubst]

/-- Renames free variables in $\varphi$ along $\rho : \mathrm{Fin}\;m \to \mathrm{Fin}\;m'$. -/
def renameVars {m m' k : ℕ} (ρ : Fin m → Fin m') (φ : PosArithFormula m k) : PosArithFormula m' k :=
  φ.substVars (fun i ↦ .var (ρ i))

/-- Definitional unfolding of `PosArithFormula.renameVars`. -/
theorem renameVars_def {m m' k : ℕ} (ρ : Fin m → Fin m') (φ : PosArithFormula m k) :
    φ.renameVars ρ = φ.substVars (fun i ↦ .var (ρ i)) := rfl

/-- Satisfaction of a variable-renamed positive formula composes the valuation with $\rho$. -/
@[simp, grind =] theorem holds_renameVars {m m' k : ℕ} (ρ : Fin m → Fin m')
    (φ : PosArithFormula m k) (v : Fin m' → ℕ) (X : Set ℕ) (Y : Fin k → Set ℕ) :
    (φ.renameVars ρ).Holds v X Y ↔ φ.Holds (v ∘ ρ) X Y := by
  rw [renameVars_def, holds_substVars]; rfl

/-- Lifts $\varphi \in \mathrm{PosArithFormula}\;m\;k$ across a bound variable at index $0$. -/
def liftVar {m k : ℕ} (φ : PosArithFormula m k) : PosArithFormula (m + 1) k :=
  φ.renameVars Fin.succ

/-- Definitional unfolding of `PosArithFormula.liftVar`. -/
theorem liftVar_def {m k : ℕ} (φ : PosArithFormula m k) : φ.liftVar = φ.renameVars Fin.succ := rfl

/-- Satisfaction of `φ.liftVar` under `Fin.cons x v` ignores $x$ and evaluates at $v$. -/
@[simp, grind =] theorem holds_liftVar {m k : ℕ} (φ : PosArithFormula m k) (x : ℕ)
    (v : Fin m → ℕ) (X : Set ℕ) (Y : Fin k → Set ℕ) :
    φ.liftVar.Holds (Fin.cons x v) X Y ↔ φ.Holds v X Y := by
  rw [liftVar_def, holds_renameVars]; rfl

/-- Satisfaction of `φ.liftVar` under `Matrix.vecCons x v` ignores $x$ and evaluates at $v$. -/
@[simp, grind =] theorem holds_liftVar_vecCons {m k : ℕ} (φ : PosArithFormula m k) (x : ℕ)
    (v : Fin m → ℕ) (X : Set ℕ) (Y : Fin k → Set ℕ) :
    φ.liftVar.Holds (Matrix.vecCons x v) X Y ↔ φ.Holds v X Y := by
  rw [liftVar_def, holds_renameVars]; rfl

/-- Specializes the second free variable of $\varphi(x_0, x_1, X; Y)$ to $b \in \mathbb{N}$. -/
def specSecond {k : ℕ} (φ : PosArithFormula 2 k) (b : ℕ) : PosArithFormula 1 k :=
  φ.substVars ![.var 0, .const b]

/-- Definitional unfolding of `PosArithFormula.specSecond`. -/
theorem specSecond_def {k : ℕ} (φ : PosArithFormula 2 k) (b : ℕ) :
    φ.specSecond b = φ.substVars ![.var 0, .const b] := rfl

/-- Satisfaction of `φ.specSecond b` evaluates $\varphi$ at `![v 0, b]`. -/
@[simp, grind =] theorem holds_specSecond {k : ℕ} (φ : PosArithFormula 2 k) (b : ℕ)
    (v : Fin 1 → ℕ) (X : Set ℕ) (Y : Fin k → Set ℕ) :
    (φ.specSecond b).Holds v X Y ↔ φ.Holds ![v 0, b] X Y := by
  rw [specSecond_def, holds_substVars]
  exact holds_congr φ (fun j ↦ by fin_cases j <;> rfl) rfl (fun _ ↦ rfl)

/-- Reindexes set parameters in $\varphi$ along $\pi : \mathrm{Fin}\;k \to \mathrm{Fin}\;k'$. -/
def mapParams {m k k' : ℕ} (π : Fin k → Fin k') : PosArithFormula m k → PosArithFormula m k'
  | .base ψ => .base (ψ.mapParams π)
  | .memTarget t => .memTarget t
  | .and φ₁ φ₂ => .and (φ₁.mapParams π) (φ₂.mapParams π)
  | .or φ₁ φ₂ => .or (φ₁.mapParams π) (φ₂.mapParams π)
  | .all φ => .all (φ.mapParams π)
  | .ex φ => .ex (φ.mapParams π)

/-- Satisfaction of `φ.mapParams π` composes the set-parameter tuple with $\pi$. -/
@[simp, grind =] theorem holds_mapParams {m k k' : ℕ} (π : Fin k → Fin k')
    (φ : PosArithFormula m k) (v : Fin m → ℕ) (X : Set ℕ) (Y : Fin k' → Set ℕ) :
    (φ.mapParams π).Holds v X Y ↔ φ.Holds v X (Y ∘ π) := by
  induction φ <;> simp [mapParams, *]

/-- Shifts set-parameter indices in $\varphi$ by $j \mapsto j + 1$ so parameter $0$ is ignored. -/
def shiftParams {m k : ℕ} (φ : PosArithFormula m k) : PosArithFormula m (k + 1) :=
  φ.mapParams Fin.succ

/-- Definitional unfolding of `PosArithFormula.shiftParams`. -/
theorem shiftParams_def {m k : ℕ} (φ : PosArithFormula m k) :
    φ.shiftParams = φ.mapParams Fin.succ := rfl

/-- Satisfaction of `φ.shiftParams` under `Fin.cons Y₀ Y` ignores $Y_0$. -/
@[simp, grind =] theorem holds_shiftParams {m k : ℕ} (φ : PosArithFormula m k) (v : Fin m → ℕ)
    (X Y₀ : Set ℕ) (Y : Fin k → Set ℕ) :
    φ.shiftParams.Holds v X (Fin.cons Y₀ Y) ↔ φ.Holds v X Y := by
  rw [shiftParams_def, holds_mapParams]; rfl

/-- Satisfaction of `φ.shiftParams` under `Matrix.vecCons Y₀ Y` ignores $Y_0$. -/
@[simp, grind =] theorem holds_shiftParams_vecCons {m k : ℕ} (φ : PosArithFormula m k)
    (v : Fin m → ℕ) (X Y₀ : Set ℕ) (Y : Fin k → Set ℕ) :
    φ.shiftParams.Holds v X (Matrix.vecCons Y₀ Y) ↔ φ.Holds v X Y := by
  rw [shiftParams_def, holds_mapParams]; rfl

/-- Compiles $\varphi \in \mathrm{PosArithFormula}\;m\;k$ to one set parameter querying
`packParams Y`. -/
def packToSingleParam {m k : ℕ} : PosArithFormula m k → PosArithFormula m 1
  | .base ψ => .base ψ.packToSingleParam
  | .memTarget t => .memTarget t
  | .and φ₁ φ₂ => .and φ₁.packToSingleParam φ₂.packToSingleParam
  | .or φ₁ φ₂ => .or φ₁.packToSingleParam φ₂.packToSingleParam
  | .all φ => .all φ.packToSingleParam
  | .ex φ => .ex φ.packToSingleParam

/-- `φ.packToSingleParam` holds over `![packParams Y]` iff `φ` holds over `Y`. -/
@[simp, grind =] theorem holds_packToSingleParam_iff {m k : ℕ} (φ : PosArithFormula m k)
    (v : Fin m → ℕ) (X : Set ℕ) (Y : Fin k → Set ℕ) :
    φ.packToSingleParam.Holds v X ![packParams Y] ↔ φ.Holds v X Y := by
  induction φ <;> simp [packToSingleParam, *]

/-- Compiles $\varphi \in \mathrm{PosArithFormula}\;m\;k$ into an $X$-free first-order formula
$\varphi^\cup \in \mathrm{ArithFormula}\;m\;(k + 1)$ replacing $t \in X$ by
$\exists a \in \mathbb{N},\; \langle a, t \rangle \in Y_0$ and shifting $Y_0, \dots, Y_{k-1}$ to
$Y_1, \dots, Y_k$. -/
def toPreUnionFormula {m k : ℕ} : PosArithFormula m k → ArithFormula m (k + 1)
  | .base ψ => ψ.shiftParams
  | .memTarget t => .ex (.mem 0 (.pair (.var 0) t.lift))
  | .and φ₁ φ₂ => .and φ₁.toPreUnionFormula φ₂.toPreUnionFormula
  | .or φ₁ φ₂ => .or φ₁.toPreUnionFormula φ₂.toPreUnionFormula
  | .all φ => .all φ.toPreUnionFormula
  | .ex φ => .ex φ.toPreUnionFormula

/-- `φ.toPreUnionFormula` holds at `(Matrix.vecCons H Y)` iff `φ` holds at the pre-union
`{n : ℕ | ∃ a : ℕ, Nat.pair a n ∈ H}` and `Y`. -/
@[simp, grind =] theorem holds_toPreUnionFormula_iff {m k : ℕ} (φ : PosArithFormula m k)
    (v : Fin m → ℕ) (H : Set ℕ) (Y : Fin k → Set ℕ) :
    φ.toPreUnionFormula.Holds v (Matrix.vecCons H Y) ↔
      φ.Holds v {n : ℕ | ∃ a : ℕ, Nat.pair a n ∈ H} Y := by
  induction φ <;> simp [toPreUnionFormula, *]

/-- Satisfaction of `φ.toPreUnionFormula` at `Fin.cons H Y` evaluates the target set as the
projected union $\{n \in \mathbb{N} \mid \exists a,\; \langle a, n \rangle \in H\}$. -/
@[simp, grind =] theorem holds_toPreUnionFormula_cons_iff {m k : ℕ} (φ : PosArithFormula m k)
    (v : Fin m → ℕ) (H : Set ℕ) (Y : Fin k → Set ℕ) :
    φ.toPreUnionFormula.Holds v (Fin.cons H Y) ↔
      φ.Holds v {n : ℕ | ∃ a : ℕ, Nat.pair a n ∈ H} Y := by
  induction φ <;> simp [toPreUnionFormula, *]

/-- Explicit Gödel numbering of `PosArithFormula m k` into $\mathbb{N}$. -/
def encode {m k : ℕ} : PosArithFormula m k → ℕ
  | .base ψ => Nat.pair 0 ψ.encode + 1
  | .memTarget t => Nat.pair 1 t.encode + 1
  | .and φ₁ φ₂ => Nat.pair 2 (Nat.pair φ₁.encode φ₂.encode) + 1
  | .or φ₁ φ₂ => Nat.pair 3 (Nat.pair φ₁.encode φ₂.encode) + 1
  | .all φ => Nat.pair 4 φ.encode + 1
  | .ex φ => Nat.pair 5 φ.encode + 1

/-- Partial inverse decoding of Gödel codes into `Option (PosArithFormula m k)`. -/
def decode (m k c : ℕ) : Option (PosArithFormula m k) :=
  match c with
  | 0 => none
  | n + 1 =>
    match n.unpair.1 with
    | 0 => (ArithFormula.decode m k n.unpair.2).map .base
    | 1 => (ArithTerm.decode m n.unpair.2).map .memTarget
    | 2 => (decode m k n.unpair.2.unpair.1).bind ((decode m k n.unpair.2.unpair.2).map ∘ .and)
    | 3 => (decode m k n.unpair.2.unpair.1).bind ((decode m k n.unpair.2.unpair.2).map ∘ .or)
    | 4 => (decode (m + 1) k n.unpair.2).map .all
    | 5 => (decode (m + 1) k n.unpair.2).map .ex
    | _ => none
termination_by c
decreasing_by
  all_goals
    first
    | exact Nat.lt_succ_of_le (Nat.unpair_right_le _)
    | exact lt_of_le_of_lt (Nat.unpair_left_le _) (Nat.lt_succ_of_le (Nat.unpair_right_le _))
    | exact lt_of_le_of_lt (Nat.unpair_right_le _) (Nat.lt_succ_of_le (Nat.unpair_right_le _))

/-- Decoding the Gödel code of $\varphi \in \mathrm{PosArithFormula}\;m\;k$ recovers `some φ`. -/
@[simp, grind =] theorem decode_encode {m k : ℕ} (φ : PosArithFormula m k) :
    decode m k φ.encode = some φ := by induction φ <;> simp [encode, decode, *]

/-- Gödel coding `PosArithFormula.encode` is injective for all $m, k \in \mathbb{N}$. -/
theorem encode_injective {m k : ℕ} :
    Function.Injective (PosArithFormula.encode (m := m) (k := k)) :=
  fun φ₁ φ₂ h ↦ Option.some.inj (by rw [← decode_encode φ₁, ← decode_encode φ₂, h])

/-- Two positive arithmetical formulas have equal Gödel codes iff they are equal. -/
@[simp, grind =] theorem encode_inj {m k : ℕ} {φ₁ φ₂ : PosArithFormula m k} :
    φ₁.encode = φ₂.encode ↔ φ₁ = φ₂ := encode_injective.eq_iff

/-- Countability of `PosArithFormula m k` via `PosArithFormula.encode`. -/
instance instCountable (m k : ℕ) : Countable (PosArithFormula m k) := encode_injective.countable

end PosArithFormula

end PosArithFormulas

section PositiveOperatorsAndFP

namespace PosArithFormula

/-- Positive set operator $\Phi_{\varphi, Y}(X) = \{n \in \mathbb{N} \mid \mathbb{N} \vDash
\varphi[n, X, Y]\}$ induced by a unary $X$-positive formula $\varphi$. -/
def operator {k : ℕ} (φ : PosArithFormula 1 k) (Y : Fin k → Set ℕ) (X : Set ℕ) : Set ℕ :=
  {n : ℕ | φ.Holds ![n] X Y}

/-- Definitional unfolding of `PosArithFormula.operator`. -/
theorem operator_def {k : ℕ} (φ : PosArithFormula 1 k) (Y : Fin k → Set ℕ) (X : Set ℕ) :
    φ.operator Y X = {n : ℕ | φ.Holds ![n] X Y} := rfl

/-- Membership characterization of `φ.operator Y X`. -/
@[simp, grind =] theorem mem_operator_iff {k : ℕ} (φ : PosArithFormula 1 k) (Y : Fin k → Set ℕ)
    (X : Set ℕ) (n : ℕ) : n ∈ φ.operator Y X ↔ φ.Holds ![n] X Y := Iff.rfl

/-- Every positive set operator `φ.operator Y` is monotone on `(Set ℕ, ⊆)`. -/
theorem operator_mono {k : ℕ} (φ : PosArithFormula 1 k) (Y : Fin k → Set ℕ) :
    Monotone (φ.operator Y) :=
  fun _ _ hXX' _ hn ↦ φ.holds_mono hXX' hn

/-- Bundled `OrderHom` (`Set ℕ →o Set ℕ`) induced by `φ.operator Y`. -/
def orderHom {k : ℕ} (φ : PosArithFormula 1 k) (Y : Fin k → Set ℕ) : Set ℕ →o Set ℕ :=
  ⟨φ.operator Y, φ.operator_mono Y⟩

/-- Definitional unfolding of `PosArithFormula.orderHom`. -/
theorem orderHom_def {k : ℕ} (φ : PosArithFormula 1 k) (Y : Fin k → Set ℕ) :
    φ.orderHom Y = ⟨φ.operator Y, φ.operator_mono Y⟩ := rfl

/-- Coercing `φ.orderHom Y` to a function recovers `φ.operator Y`. -/
@[simp, grind =] theorem coe_orderHom {k : ℕ} (φ : PosArithFormula 1 k) (Y : Fin k → Set ℕ) :
    (φ.orderHom Y : Set ℕ → Set ℕ) = φ.operator Y := rfl

/-- Pointwise application of `φ.orderHom Y` equals `φ.operator Y`. -/
@[grind =] theorem orderHom_apply {k : ℕ} (φ : PosArithFormula 1 k) (Y : Fin k → Set ℕ)
    (X : Set ℕ) : φ.orderHom Y X = φ.operator Y X := rfl

/-- Knaster–Tarski least fixed point $\mathrm{lfp}(\Phi_{\varphi, Y}) = \bigcap \{S \mid
\Phi_{\varphi, Y}(S) \subseteq S\}$ of a unary $X$-positive formula $\varphi$. -/
def lfp {k : ℕ} (φ : PosArithFormula 1 k) (Y : Fin k → Set ℕ) : Set ℕ :=
  opLfp (φ.operator Y)

/-- Definitional unfolding of `PosArithFormula.lfp`. -/
theorem lfp_def {k : ℕ} (φ : PosArithFormula 1 k) (Y : Fin k → Set ℕ) :
    φ.lfp Y = opLfp (φ.operator Y) := rfl

/-- Membership characterization of `φ.lfp Y` via pre-fixed points. -/
@[grind =] theorem mem_lfp_iff {k : ℕ} (φ : PosArithFormula 1 k) (Y : Fin k → Set ℕ) (n : ℕ) :
    n ∈ φ.lfp Y ↔ ∀ S : Set ℕ, φ.operator Y S ⊆ S → n ∈ S := mem_opLfp_iff

/-- `φ.lfp Y` agrees with `OrderHom.lfp` of `φ.orderHom Y`. -/
theorem lfp_eq_orderHom_lfp {k : ℕ} (φ : PosArithFormula 1 k) (Y : Fin k → Set ℕ) :
    φ.lfp Y = (φ.orderHom Y).lfp := rfl

/-- `φ.lfp Y` equals the Bourbaki–Witt stage union `operatorStageUnion (φ.operator Y)`. -/
theorem lfp_eq_operatorStageUnion {k : ℕ} (φ : PosArithFormula 1 k) (Y : Fin k → Set ℕ) :
    φ.lfp Y = operatorStageUnion (φ.operator Y) :=
  (operatorStageUnion_eq_opLfp (φ.operator_mono Y)).symm

/-- `φ.lfp Y` is a fixed point of `φ.operator Y`. -/
@[simp, grind =] theorem operator_lfp_eq {k : ℕ} (φ : PosArithFormula 1 k) (Y : Fin k → Set ℕ) :
    φ.operator Y (φ.lfp Y) = φ.lfp Y :=
  apply_opLfp_eq (φ.operator_mono Y)

/-- `φ.lfp Y` is contained in every pre-fixed point $S$ (`φ.operator Y S ⊆ S`). -/
theorem lfp_subset_of_operator_subset {k : ℕ} {φ : PosArithFormula 1 k} {Y : Fin k → Set ℕ}
    {S : Set ℕ} (hS : φ.operator Y S ⊆ S) : φ.lfp Y ⊆ S :=
  opLfp_subset_of_apply_subset hS

/-- `φ.lfp Y` is contained in every fixed point $S$ (`φ.operator Y S = S`). -/
theorem lfp_subset_of_operator_eq {k : ℕ} {φ : PosArithFormula 1 k} {Y : Fin k → Set ℕ}
    {S : Set ℕ} (hS : φ.operator Y S = S) : φ.lfp Y ⊆ S :=
  opLfp_subset_of_fixed hS

/-- `φ.lfp Y` is the least fixed point of `φ.operator Y` under `⊆`. -/
theorem isLeast_lfp {k : ℕ} (φ : PosArithFormula 1 k) (Y : Fin k → Set ℕ) :
    IsLeast (Function.fixedPoints (φ.operator Y)) (φ.lfp Y) :=
  isLeast_opLfp (φ.operator_mono Y)

/-- Single-parameter compilation preserves the induced positive set operator. -/
@[simp, grind =] theorem operator_packToSingleParam {k : ℕ} (φ : PosArithFormula 1 k)
    (Y : Fin k → Set ℕ) : φ.packToSingleParam.operator ![packParams Y] = φ.operator Y := by
  ext X n; simp

/-- Single-parameter compilation preserves the Knaster–Tarski least fixed point. -/
@[simp, grind =] theorem lfp_packToSingleParam {k : ℕ} (φ : PosArithFormula 1 k)
    (Y : Fin k → Set ℕ) : φ.packToSingleParam.lfp ![packParams Y] = φ.lfp Y := by
  rw [lfp_def, lfp_def, operator_packToSingleParam]

end PosArithFormula

/-- $\Phi : \mathcal{P}(\mathbb{N}) \to \mathcal{P}(\mathbb{N})$ is a **positive arithmetical
operator over $\mathcal{M}$** if $\Phi = \Phi_{\varphi, Y}$ for some unary $X$-positive formula
$\varphi$ and parameters $Y_i \in \mathcal{M}$. -/
def IsPosArithOperatorOver (M : Set (Set ℕ)) (Φ : Set ℕ → Set ℕ) : Prop :=
  ∃ (k : ℕ) (φ : PosArithFormula 1 k) (Y : Fin k → Set ℕ), (∀ i, Y i ∈ M) ∧ Φ = φ.operator Y

/-- Definitional unfolding of `IsPosArithOperatorOver`. -/
theorem isPosArithOperatorOver_def (M : Set (Set ℕ)) (Φ : Set ℕ → Set ℕ) :
    IsPosArithOperatorOver M Φ =
      ∃ (k : ℕ) (φ : PosArithFormula 1 k) (Y : Fin k → Set ℕ),
        (∀ i, Y i ∈ M) ∧ Φ = φ.operator Y := rfl

/-- Equivalence characterization of `IsPosArithOperatorOver`. -/
@[simp, grind =] theorem isPosArithOperatorOver_iff {M : Set (Set ℕ)} {Φ : Set ℕ → Set ℕ} :
    IsPosArithOperatorOver M Φ ↔
      ∃ (k : ℕ) (φ : PosArithFormula 1 k) (Y : Fin k → Set ℕ),
        (∀ i, Y i ∈ M) ∧ Φ = φ.operator Y := Iff.rfl

namespace IsPosArithOperatorOver

/-- Every positive arithmetical operator over $\mathcal{M}$ is monotone. -/
theorem monotone {M : Set (Set ℕ)} {Φ : Set ℕ → Set ℕ} (hΦ : IsPosArithOperatorOver M Φ) :
    Monotone Φ := by
  rcases hΦ with ⟨_, φ, Y, _, rfl⟩; exact φ.operator_mono Y

/-- Monotonicity of `IsPosArithOperatorOver` in the parameter collection $\mathcal{M}$. -/
theorem mono_model {M₁ M₂ : Set (Set ℕ)} {Φ : Set ℕ → Set ℕ} (hM : M₁ ⊆ M₂)
    (hΦ : IsPosArithOperatorOver M₁ Φ) : IsPosArithOperatorOver M₂ Φ := by
  rcases hΦ with ⟨k, φ, Y, hY, rfl⟩; exact ⟨k, φ, Y, fun i ↦ hM (hY i), rfl⟩

/-- Every positive arithmetical operator over $\mathcal{M}$ admits a fixed point `opLfp Φ`. -/
theorem exists_fixedPoint {M : Set (Set ℕ)} {Φ : Set ℕ → Set ℕ}
    (hΦ : IsPosArithOperatorOver M Φ) : ∃ X : Set ℕ, Φ X = X :=
  exists_fixedPoint_of_monotone hΦ.monotone

end IsPosArithOperatorOver

/-- Any constant comprehension operator $X \mapsto \psi.\mathrm{comprehensionSet}\;Y$ with
$Y_i \in \mathcal{M}$ is a positive arithmetical operator over $\mathcal{M}$. -/
theorem isPosArithOperatorOver_const_comprehensionSet {M : Set (Set ℕ)} {k : ℕ}
    (ψ : ArithFormula 1 k) {Y : Fin k → Set ℕ} (hY : ∀ i, Y i ∈ M) :
    IsPosArithOperatorOver M (fun _ ↦ ψ.comprehensionSet Y) :=
  ⟨k, .base ψ, Y, hY, rfl⟩

/-- The identity operator `id` on `Set ℕ` is a positive arithmetical operator over every
$\mathcal{M}$. -/
theorem isPosArithOperatorOver_id (M : Set (Set ℕ)) :
    IsPosArithOperatorOver M (id : Set ℕ → Set ℕ) :=
  ⟨0, .memTarget (.var 0), ![], fun i ↦ Fin.elim0 i, by ext X n; simp⟩

/-- Successor-closure $X \mapsto \{0\} \cup \{n + 1 \mid n \in X\}$ is a positive arithmetical
operator over every $\mathcal{M}$. -/
theorem isPosArithOperatorOver_zero_union_succ_image (M : Set (Set ℕ)) :
    IsPosArithOperatorOver M (fun X : Set ℕ ↦ {0} ∪ (· + 1) '' X) := by
  refine ⟨0, .or (.base (.eq (.var 0) (.const 0)))
    (.and (.base (.ne (.var 0) (.const 0))) (.memTarget (.pred (.var 0)))),
    ![], fun i ↦ Fin.elim0 i, ?_⟩
  ext X n
  cases n with
  | zero => simp
  | succ m => simp

/-- Complementation $X \mapsto X^{\mathrm{c}}$ is not a positive arithmetical operator over any
$\mathcal{M}$. -/
theorem not_isPosArithOperatorOver_compl (M : Set (Set ℕ)) :
    ¬ IsPosArithOperatorOver M (compl : Set ℕ → Set ℕ) :=
  fun h ↦ not_monotone_compl_set_nat h.monotone

/-- Nontrivial positive witness: there exists a non-identity positive arithmetical operator over
$\mathcal{M}$. -/
theorem exists_isPosArithOperatorOver_ne_id (M : Set (Set ℕ)) :
    ∃ Φ : Set ℕ → Set ℕ, Φ ≠ id ∧ IsPosArithOperatorOver M Φ := by
  refine ⟨fun X ↦ {0} ∪ (· + 1) '' X, fun h ↦ ?_, isPosArithOperatorOver_zero_union_succ_image M⟩
  have h0 : (0 : ℕ) ∈ (id ∅ : Set ℕ) := h ▸ Or.inl (Set.mem_singleton 0)
  exact h0

/-- Negative witness: there exists an operator on `Set ℕ` that is not a positive arithmetical
operator over $\mathcal{M}$. -/
theorem exists_not_isPosArithOperatorOver (M : Set (Set ℕ)) :
    ∃ Φ : Set ℕ → Set ℕ, ¬ IsPosArithOperatorOver M Φ :=
  ⟨compl, not_isPosArithOperatorOver_compl M⟩

/-- An $\omega$-model $\mathcal{M} \subseteq \mathcal{P}(\mathbb{N})$ satisfies the **positive
fixed-point schema** ($\mathcal{M} \vDash \mathsf{FP}$) if $\emptyset \in \mathcal{M}$ and every
positive arithmetical operator over $\mathcal{M}$ admits a fixed point in $\mathcal{M}$. -/
def IsFPModel (M : Set (Set ℕ)) : Prop :=
  ∅ ∈ M ∧ ∀ ⦃Φ : Set ℕ → Set ℕ⦄, IsPosArithOperatorOver M Φ → ∃ X ∈ M, Φ X = X

/-- Definitional unfolding of `IsFPModel`. -/
theorem isFPModel_def (M : Set (Set ℕ)) :
    IsFPModel M =
      (∅ ∈ M ∧ ∀ ⦃Φ : Set ℕ → Set ℕ⦄, IsPosArithOperatorOver M Φ → ∃ X ∈ M, Φ X = X) := rfl

/-- Equivalence characterization of `IsFPModel`. -/
@[simp, grind =] theorem isFPModel_iff {M : Set (Set ℕ)} :
    IsFPModel M ↔ ∅ ∈ M ∧ ∀ ⦃Φ : Set ℕ → Set ℕ⦄, IsPosArithOperatorOver M Φ → ∃ X ∈ M, Φ X = X :=
  Iff.rfl

namespace IsFPModel

/-- Every $\mathsf{FP}$ $\omega$-model contains $\emptyset$. -/
theorem empty_mem {M : Set (Set ℕ)} (hM : IsFPModel M) : ∅ ∈ M := hM.1

/-- Every positive arithmetical operator over an $\mathsf{FP}$ $\omega$-model $\mathcal{M}$ admits a
fixed point in $\mathcal{M}$. -/
theorem exists_fixedPoint {M : Set (Set ℕ)} (hM : IsFPModel M) {Φ : Set ℕ → Set ℕ}
    (hΦ : IsPosArithOperatorOver M Φ) : ∃ X ∈ M, Φ X = X := hM.2 hΦ

/-- Every unary $X$-positive formula with parameters in an $\mathsf{FP}$ $\omega$-model
$\mathcal{M}$ admits a fixed point `φ.operator Y X = X` in $\mathcal{M}$. -/
theorem exists_operator_fixedPoint {M : Set (Set ℕ)} (hM : IsFPModel M) {k : ℕ}
    (φ : PosArithFormula 1 k) {Y : Fin k → Set ℕ} (hY : ∀ i, Y i ∈ M) :
    ∃ X ∈ M, φ.operator Y X = X :=
  hM.exists_fixedPoint ⟨k, φ, Y, hY, rfl⟩

/-- **$\mathsf{FP} \implies \mathsf{ACA}_0$**: every $\omega$-model satisfying the positive
fixed-point schema satisfies arithmetical comprehension. -/
theorem isACA0Model {M : Set (Set ℕ)} (hM : IsFPModel M) : IsACA0Model M := by
  refine ⟨hM.empty_mem, fun ψ Y hY ↦ ?_⟩
  obtain ⟨X, hXM, hXfix⟩ :=
    hM.exists_fixedPoint (isPosArithOperatorOver_const_comprehensionSet ψ hY)
  exact hXfix ▸ hXM

/-- Every $\mathsf{FP}$ $\omega$-model contains $\mathbb{N} = \mathrm{Set.univ}$. -/
theorem univ_mem {M : Set (Set ℕ)} (hM : IsFPModel M) : Set.univ ∈ M := hM.isACA0Model.univ_mem

/-- Every $\mathsf{FP}$ $\omega$-model is nonempty. -/
theorem nonempty {M : Set (Set ℕ)} (hM : IsFPModel M) : M.Nonempty := hM.isACA0Model.nonempty

/-- Every $\mathsf{FP}$ $\omega$-model has at least two distinct elements. -/
theorem nontrivial {M : Set (Set ℕ)} (hM : IsFPModel M) : M.Nontrivial := hM.isACA0Model.nontrivial

end IsFPModel

/-- The full power set $\mathcal{P}(\mathbb{N}) = \mathrm{Set.univ}$ satisfies $\mathsf{FP}$. -/
theorem isFPModel_univ : IsFPModel Set.univ :=
  ⟨Set.mem_univ ∅, fun Φ hΦ ↦ ⟨opLfp Φ, Set.mem_univ _, apply_opLfp_eq hΦ.monotone⟩⟩

/-- The empty collection $\emptyset \subseteq \mathcal{P}(\mathbb{N})$ fails $\mathsf{FP}$. -/
theorem not_isFPModel_empty : ¬ IsFPModel ∅ := fun h ↦ not_isACA0Model_empty h.isACA0Model

/-- The singleton $\{\mathbb{N}\}$ fails $\mathsf{FP}$ since it omits $\emptyset$. -/
theorem not_isFPModel_singleton_univ : ¬ IsFPModel {Set.univ} :=
  fun h ↦ not_isACA0Model_singleton_univ h.isACA0Model

/-- The singleton $\{\emptyset\}$ fails $\mathsf{FP}$ since it fails $\mathsf{ACA}_0$. -/
theorem not_isFPModel_singleton_empty : ¬ IsFPModel {∅} :=
  fun h ↦ not_isACA0Model_singleton_empty h.isACA0Model

/-- Nontrivial positive witness: there exists a nontrivial $\omega$-model satisfying
$\mathsf{FP}$. -/
theorem exists_isFPModel_nontrivial : ∃ M : Set (Set ℕ), M.Nontrivial ∧ IsFPModel M :=
  ⟨Set.univ, isFPModel_univ.nontrivial, isFPModel_univ⟩

/-- Nonempty negative witness: there exists a nonempty $\omega$-model failing $\mathsf{FP}$. -/
theorem exists_not_isFPModel_nonempty : ∃ M : Set (Set ℕ), M.Nonempty ∧ ¬ IsFPModel M :=
  ⟨{∅}, ⟨∅, Set.mem_singleton ∅⟩, not_isFPModel_singleton_empty⟩

/-- Nontrivial negative witness: there exists a nontrivial $\omega$-model failing $\mathsf{FP}$. -/
theorem exists_not_isFPModel_nontrivial : ∃ M : Set (Set ℕ), M.Nontrivial ∧ ¬ IsFPModel M := by
  obtain ⟨M, hnt, hnot⟩ := exists_not_isACA0Model_nontrivial
  exact ⟨M, hnt, fun hFP ↦ hnot hFP.isACA0Model⟩

end PositiveOperatorsAndFP

section InductiveAccessibilityBridge

/-- Over an $\mathsf{ACA}_0$ $\omega$-model $\mathcal{M}$, if $W \subseteq \mathbb{N}$ satisfies the
least-fixed-point induction rule along $R$ over $\mathcal{M}$ and $\forall y,\; \langle x, y \rangle
\in W$, then $R_x$ is $\mathcal{M}$-well-founded. -/
theorem IsACA0Model.isRelWellFounded_of_forall_pair_mem {M : Set (Set ℕ)} (hM : IsACA0Model M)
    {R : ℕ → ℕ → ℕ → Prop} {W : Set ℕ} {x : ℕ}
    (hW_ind : ∀ U ∈ M, IsParamProgressive R U → W ⊆ U)
    (hx : ∀ y : ℕ, Nat.pair x y ∈ W) : IsRelWellFounded M (R x) :=
  _root_.isRelWellFounded_of_forall_pair_mem hW_ind
    (fun _ hVM ↦ hM.mem_of_arith1 hVM
      (.imp (.eq (.unpair1 (.var 0)) (.const x)) (.not (.mem 0 (.unpair2 (.var 0)))))
      (fun _ ↦ by simp))
    hx

/-- Over an $\mathsf{ACA}_0$ $\omega$-model $\mathcal{M}$, if $W \in \mathcal{M}$ is progressively
closed along $R$ and $R_x$ is $\mathcal{M}$-well-founded, then $\forall y,\; \langle x, y \rangle
\in W$. -/
theorem IsACA0Model.forall_pair_mem_of_isRelWellFounded {M : Set (Set ℕ)} (hM : IsACA0Model M)
    {R : ℕ → ℕ → ℕ → Prop} {W : Set ℕ} {x : ℕ} (hWM : W ∈ M) (hW_prog : IsParamProgressive R W)
    (hwf : IsRelWellFounded M (R x)) : ∀ y : ℕ, Nat.pair x y ∈ W :=
  _root_.forall_pair_mem_of_isRelWellFounded hW_prog
    (hM.compl_mem (hM.cantorSection_mem hWM x)) hwf

/-- **Inductive least-fixed-point and $\mathcal{M}$-well-foundedness bridge over $\mathsf{ACA}_0$**:
for $W \in \mathcal{M}$ progressively closed and $\mathcal{M}$-least along $R$,
$(\forall y,\; \langle x, y \rangle \in W) \iff \mathrm{IsRelWellFounded}\;M\;(R\;x)$. -/
theorem IsACA0Model.forall_pair_mem_iff_isRelWellFounded {M : Set (Set ℕ)} (hM : IsACA0Model M)
    {R : ℕ → ℕ → ℕ → Prop} {W : Set ℕ} {x : ℕ} (hWM : W ∈ M) (hW_prog : IsParamProgressive R W)
    (hW_ind : ∀ U ∈ M, IsParamProgressive R U → W ⊆ U) :
    (∀ y : ℕ, Nat.pair x y ∈ W) ↔ IsRelWellFounded M (R x) :=
  ⟨hM.isRelWellFounded_of_forall_pair_mem hW_ind,
    hM.forall_pair_mem_of_isRelWellFounded hWM hW_prog⟩

namespace PosArithFormula

/-- Unary $X$-positive formula expressing progressive accessibility
$p \mapsto \forall y' \in \mathbb{N},\; \rho(\pi_1(p), y', \pi_2(p); Y) \to \langle \pi_1(p), y'
\rangle \in X$ along a ternary relation formula $\rho \in \mathrm{ArithFormula}\;3\;k$. -/
def paramProgFormula {k : ℕ} (ρ : ArithFormula 3 k) : PosArithFormula 1 k :=
  .all (.or (.base (.not (ρ.substVars ![.unpair1 (.var 1), .var 0, .unpair2 (.var 1)])))
    (.memTarget (.pair (.unpair1 (.var 1)) (.var 0))))

/-- Definitional unfolding of `PosArithFormula.paramProgFormula`. -/
theorem paramProgFormula_def {k : ℕ} (ρ : ArithFormula 3 k) :
    paramProgFormula ρ =
      .all (.or (.base (.not (ρ.substVars ![.unpair1 (.var 1), .var 0, .unpair2 (.var 1)])))
        (.memTarget (.pair (.unpair1 (.var 1)) (.var 0)))) := rfl

/-- Evaluation of `paramProgFormula ρ` at `![p]`, target set $U$, and parameters $Y$. -/
@[simp, grind =] theorem holds_paramProgFormula_iff {k : ℕ} (ρ : ArithFormula 3 k) (p : ℕ)
    (U : Set ℕ) (Y : Fin k → Set ℕ) :
    (paramProgFormula ρ).Holds ![p] U Y ↔
      ∀ y' : ℕ, ρ.Holds ![p.unpair.1, y', p.unpair.2] Y → Nat.pair p.unpair.1 y' ∈ U := by
  classical
  simp only [paramProgFormula_def, holds_all, holds_or, holds_base, ArithFormula.holds_not,
    ArithFormula.holds_substVars, holds_memTarget, ArithTerm.eval_pair, ArithTerm.eval_unpair1,
    ArithTerm.eval_var, Fin.cons_one, Fin.cons_zero, Matrix.cons_val_zero]
  refine forall_congr' fun y' ↦ ?_
  have hcongr : ρ.Holds (fun i : Fin 3 ↦
      (![ArithTerm.unpair1 (.var 1), .var 0, .unpair2 (.var 1)] i).eval (Fin.cons y' ![p])) Y ↔
      ρ.Holds ![p.unpair.1, y', p.unpair.2] Y :=
    ArithFormula.holds_congr ρ (fun i ↦ by fin_cases i <;> rfl) (fun _ ↦ rfl)
  rw [hcongr, or_iff_not_imp_left, Classical.not_not]

/-- Pre-fixed points of `(paramProgFormula ρ).operator Y` are precisely sets satisfying
`IsParamProgressive R` whenever $R_x(y', y) \iff \mathbb{N} \vDash \rho[x, y', y, Y]$. -/
theorem operator_paramProgFormula_subset_iff {k : ℕ} (ρ : ArithFormula 3 k) (Y : Fin k → Set ℕ)
    {R : ℕ → ℕ → ℕ → Prop} (hR : ∀ x y' y : ℕ, R x y' y ↔ ρ.Holds ![x, y', y] Y) (U : Set ℕ) :
    (paramProgFormula ρ).operator Y U ⊆ U ↔ IsParamProgressive R U := by
  rw [isParamProgressive_iff]
  constructor
  · intro hsub x y ih
    refine hsub ?_
    rw [mem_operator_iff, holds_paramProgFormula_iff, Nat.unpair_pair]
    exact fun y' hy' ↦ ih y' ((hR x y' y).mpr hy')
  · intro hprog p hp
    rw [mem_operator_iff, holds_paramProgFormula_iff] at hp
    have hpair := hprog p.unpair.1 p.unpair.2 fun y' hy' ↦
      hp y' ((hR p.unpair.1 y' p.unpair.2).mp hy')
    rwa [Nat.pair_unpair] at hpair

/-- The least fixed point `(paramProgFormula ρ).lfp Y` satisfies `IsParamProgressive R`. -/
theorem isParamProgressive_lfp_paramProgFormula {k : ℕ} (ρ : ArithFormula 3 k) (Y : Fin k → Set ℕ)
    {R : ℕ → ℕ → ℕ → Prop} (hR : ∀ x y' y : ℕ, R x y' y ↔ ρ.Holds ![x, y', y] Y) :
    IsParamProgressive R ((paramProgFormula ρ).lfp Y) :=
  (operator_paramProgFormula_subset_iff ρ Y hR _).mp ((paramProgFormula ρ).operator_lfp_eq Y).subset

/-- `(paramProgFormula ρ).lfp Y` is contained in every $U \subseteq \mathbb{N}$ satisfying
`IsParamProgressive R`. -/
theorem lfp_paramProgFormula_subset_of_isParamProgressive {k : ℕ} (ρ : ArithFormula 3 k)
    (Y : Fin k → Set ℕ) {R : ℕ → ℕ → ℕ → Prop}
    (hR : ∀ x y' y : ℕ, R x y' y ↔ ρ.Holds ![x, y', y] Y) {U : Set ℕ}
    (hU : IsParamProgressive R U) : (paramProgFormula ρ).lfp Y ⊆ U :=
  lfp_subset_of_operator_subset ((operator_paramProgFormula_subset_iff ρ Y hR U).mpr hU)

end PosArithFormula

/-- If $W = (\mathrm{paramProgFormula}\;\rho).\mathrm{lfp}\;Y \in \mathcal{M}$ in an
$\mathsf{ACA}_0$ $\omega$-model $\mathcal{M}$ for a formula $\rho$ defining $R$ over $Y$, then
$(\forall y,\; \langle x, y \rangle \in W) \iff \mathrm{IsRelWellFounded}\;M\;(R\;x)$. -/
theorem IsACA0Model.forall_pair_mem_lfp_paramProgFormula_iff_isRelWellFounded {M : Set (Set ℕ)}
    (hM : IsACA0Model M) {k : ℕ} (ρ : ArithFormula 3 k) (Y : Fin k → Set ℕ)
    {R : ℕ → ℕ → ℕ → Prop} (hR : ∀ x y' y : ℕ, R x y' y ↔ ρ.Holds ![x, y', y] Y)
    (hWM : (PosArithFormula.paramProgFormula ρ).lfp Y ∈ M) (x : ℕ) :
    (∀ y : ℕ, Nat.pair x y ∈ (PosArithFormula.paramProgFormula ρ).lfp Y) ↔
      IsRelWellFounded M (R x) :=
  hM.forall_pair_mem_iff_isRelWellFounded hWM
    (PosArithFormula.isParamProgressive_lfp_paramProgFormula ρ Y hR)
    fun _ _ hU ↦ PosArithFormula.lfp_paramProgFormula_subset_of_isParamProgressive ρ Y hR hU

end InductiveAccessibilityBridge
