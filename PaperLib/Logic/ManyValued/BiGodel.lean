module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Order.Heyting.Basic
public import Mathlib.Order.Heyting.Hom
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.PrimeSeparator
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Bi-Gödel Logic and Bi-Intuitionistic Hilbert Calculi

This module formalizes the syntax, algebraic and unit-interval semantics, and Hilbert-style
deductive calculi for bi-intuitionistic logic ($\mathsf{HB}$) and bi-Gödel logic ($\mathsf{biG}$)
over an arbitrary universe-polymorphic set of propositional variables `V : Type u`.

## Main declarations

- `BiGodelLogic.BiGodelFormula`: inductive bi-intuitionistic / bi-Gödel propositional formulas
  (`var`, `and`, `or`, `imp`, `coimp`), with derived `topOf`, `botOf`, `negOf`, `deltaOf`,
  `biimp`, `varSet`, `map`, `bind`, and `Countable`.
- `BiGodelLogic.eval`, `BiGodelLogic.evalUnit`, `BiGodelLogic.unitInf`, `BiGodelLogic.Valid`,
  `BiGodelLogic.Entails`, `BiGodelLogic.BiheytingValid`: bi-Heyting and standard `[0, 1]`
  semantics, plus `BiGodelLogic.biheytingHomOfStrictMono` for bounded linear orders.
- `BiGodelLogic.IsHBAxiom`, `BiGodelLogic.IsBiGAxiom`, `BiGodelLogic.IsTopDiffPrelinearity`,
  `BiGodelLogic.BiGodelProvable`, `BiGodelLogic.HHBProvable`, `BiGodelLogic.HbiGProvable`:
  Hilbert calculi with modus ponens and theorem-restricted $\triangle$-necessitation.
- `BiGodelLogic.BiGodelProvable.deduction`, `BiGodelLogic.HHBProvable.deduction`,
  `BiGodelLogic.HbiGProvable.deduction`: deduction theorem and syntactic compactness.
- `BiGodelLogic.BiGodelLindenbaum`: Lindenbaum–Tarski `BiheytingAlgebra` over theorems, proving
  `BiGodelLogic.HHBProvable.iff_biheytingValid`.
- `BiGodelLogic.exists_strictMono_unitInterval`, `BiGodelLogic.HbiGProvable.iff_entails`,
  `BiGodelLogic.HbiGProvable.iff_valid`, `BiGodelLogic.Entails.iff_exists_finset_subset`:
  prime-filter chain representation, countable linear-order embedding into `[0, 1]`, strong
  completeness of $\mathcal{H}\mathsf{biG}$ under standard Lean axioms, and semantic compactness.
-/

public section

universe u v w

namespace BiGodelLogic

/-! ### Propositional Syntax, Derived Connectives, and Substitution -/

/-- Bi-intuitionistic / bi-Gödel propositional formulas over variable type `V : Type u`. -/
inductive BiGodelFormula (V : Type u) : Type u where
  /-- Propositional variable `p : V`. -/
  | var (p : V) : BiGodelFormula V
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : BiGodelFormula V) : BiGodelFormula V
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : BiGodelFormula V) : BiGodelFormula V
  /-- Implication `φ → ψ`. -/
  | imp (φ ψ : BiGodelFormula V) : BiGodelFormula V
  /-- Co-implication (subtraction / exclusion) `φ -< ψ`. -/
  | coimp (φ ψ : BiGodelFormula V) : BiGodelFormula V
  deriving DecidableEq

namespace BiGodelFormula

section Syntax

variable {V : Type u} {W : Type v} {X : Type w}

/-- Syntactic verum `⊤_G := p₀ → p₀` anchored at a reference variable `p₀ : V`. -/
def topOf (p₀ : V) : BiGodelFormula V := imp (var p₀) (var p₀)

/-- Definitional unfolding of `topOf`. -/
lemma topOf_def (p₀ : V) : (topOf p₀ : BiGodelFormula V) = imp (var p₀) (var p₀) := (rfl)

/-- Syntactic falsum `⊥_G := p₀ -< p₀` anchored at a reference variable `p₀ : V`. -/
def botOf (p₀ : V) : BiGodelFormula V := coimp (var p₀) (var p₀)

/-- Definitional unfolding of `botOf`. -/
lemma botOf_def (p₀ : V) : (botOf p₀ : BiGodelFormula V) = coimp (var p₀) (var p₀) := (rfl)

/-- Gödel negation `∼_G φ := φ → ⊥_G`. -/
def negOf (p₀ : V) (φ : BiGodelFormula V) : BiGodelFormula V := imp φ (botOf p₀)

/-- Definitional unfolding of `negOf`. -/
lemma negOf_def (p₀ : V) (φ : BiGodelFormula V) : negOf p₀ φ = imp φ (botOf p₀) := (rfl)

/-- Baaz–Monteiro delta modality `△ φ := (⊤_G -< φ) → ⊥_G`. -/
def deltaOf (p₀ : V) (φ : BiGodelFormula V) : BiGodelFormula V :=
  imp (coimp (topOf p₀) φ) (botOf p₀)

/-- Definitional unfolding of `deltaOf`. -/
lemma deltaOf_def (p₀ : V) (φ : BiGodelFormula V) :
    deltaOf p₀ φ = imp (coimp (topOf p₀) φ) (botOf p₀) := (rfl)

/-- Bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def biimp (φ ψ : BiGodelFormula V) : BiGodelFormula V := and (imp φ ψ) (imp ψ φ)

/-- Definitional unfolding of `biimp`. -/
lemma biimp_def (φ ψ : BiGodelFormula V) : φ.biimp ψ = and (imp φ ψ) (imp ψ φ) := (rfl)

/-- `BiGodelFormula V` is inhabited whenever `V` is inhabited. -/
instance instInhabited [Inhabited V] : Inhabited (BiGodelFormula V) := ⟨var default⟩

/-- Set of propositional variables occurring in a formula. -/
def varSet : BiGodelFormula V → Set V
  | var p => {p}
  | and φ ψ | or φ ψ | imp φ ψ | coimp φ ψ => φ.varSet ∪ ψ.varSet

@[simp, grind =] lemma varSet_var (p : V) : (var p).varSet = {p} := (rfl)

@[simp, grind =] lemma varSet_and (φ ψ : BiGodelFormula V) :
    (φ.and ψ).varSet = φ.varSet ∪ ψ.varSet := (rfl)

@[simp, grind =] lemma varSet_or (φ ψ : BiGodelFormula V) :
    (φ.or ψ).varSet = φ.varSet ∪ ψ.varSet := (rfl)

@[simp, grind =] lemma varSet_imp (φ ψ : BiGodelFormula V) :
    (φ.imp ψ).varSet = φ.varSet ∪ ψ.varSet := (rfl)

@[simp, grind =] lemma varSet_coimp (φ ψ : BiGodelFormula V) :
    (φ.coimp ψ).varSet = φ.varSet ∪ ψ.varSet := (rfl)

/-- Variable renaming along `f : V → W`. -/
def map (f : V → W) : BiGodelFormula V → BiGodelFormula W
  | var p => var (f p)
  | and φ ψ => and (φ.map f) (ψ.map f)
  | or φ ψ => or (φ.map f) (ψ.map f)
  | imp φ ψ => imp (φ.map f) (ψ.map f)
  | coimp φ ψ => coimp (φ.map f) (ψ.map f)

@[simp, grind =] lemma map_var (f : V → W) (p : V) : (var p).map f = var (f p) := (rfl)

@[simp, grind =] lemma map_and (f : V → W) (φ ψ : BiGodelFormula V) :
    (φ.and ψ).map f = (φ.map f).and (ψ.map f) := (rfl)

@[simp, grind =] lemma map_or (f : V → W) (φ ψ : BiGodelFormula V) :
    (φ.or ψ).map f = (φ.map f).or (ψ.map f) := (rfl)

@[simp, grind =] lemma map_imp (f : V → W) (φ ψ : BiGodelFormula V) :
    (φ.imp ψ).map f = (φ.map f).imp (ψ.map f) := (rfl)

@[simp, grind =] lemma map_coimp (f : V → W) (φ ψ : BiGodelFormula V) :
    (φ.coimp ψ).map f = (φ.map f).coimp (ψ.map f) := (rfl)

/-- Renaming along `id` is the identity. -/
@[simp] theorem map_id (φ : BiGodelFormula V) : φ.map id = φ := by
  induction φ <;> simp [*]

/-- Renaming commutes with function composition. -/
theorem map_comp (g : W → X) (f : V → W) (φ : BiGodelFormula V) :
    (φ.map f).map g = φ.map (g ∘ f) := by
  induction φ <;> simp [*]

/-- Simultaneous substitution along `σ : V → BiGodelFormula W`. -/
def bind (σ : V → BiGodelFormula W) : BiGodelFormula V → BiGodelFormula W
  | var p => σ p
  | and φ ψ => and (φ.bind σ) (ψ.bind σ)
  | or φ ψ => or (φ.bind σ) (ψ.bind σ)
  | imp φ ψ => imp (φ.bind σ) (ψ.bind σ)
  | coimp φ ψ => coimp (φ.bind σ) (ψ.bind σ)

@[simp, grind =] lemma bind_var (σ : V → BiGodelFormula W) (p : V) :
    (var p).bind σ = σ p := (rfl)

@[simp, grind =] lemma bind_and (σ : V → BiGodelFormula W) (φ ψ : BiGodelFormula V) :
    (φ.and ψ).bind σ = (φ.bind σ).and (ψ.bind σ) := (rfl)

@[simp, grind =] lemma bind_or (σ : V → BiGodelFormula W) (φ ψ : BiGodelFormula V) :
    (φ.or ψ).bind σ = (φ.bind σ).or (ψ.bind σ) := (rfl)

@[simp, grind =] lemma bind_imp (σ : V → BiGodelFormula W) (φ ψ : BiGodelFormula V) :
    (φ.imp ψ).bind σ = (φ.bind σ).imp (ψ.bind σ) := (rfl)

@[simp, grind =] lemma bind_coimp (σ : V → BiGodelFormula W) (φ ψ : BiGodelFormula V) :
    (φ.coimp ψ).bind σ = (φ.bind σ).coimp (ψ.bind σ) := (rfl)

/-- Substituting every variable `p` by `var p` is the identity. -/
@[simp] theorem bind_pure (φ : BiGodelFormula V) : φ.bind var = φ := by
  induction φ <;> simp [*]

/-- Associativity of simultaneous substitution. -/
theorem bind_bind (σ : V → BiGodelFormula W) (τ : W → BiGodelFormula X)
    (φ : BiGodelFormula V) : (φ.bind σ).bind τ = φ.bind (fun p ↦ (σ p).bind τ) := by
  induction φ <;> simp [*]

/-- Variable renaming is substitution by `var ∘ f`. -/
theorem map_eq_bind (f : V → W) (φ : BiGodelFormula V) :
    φ.map f = φ.bind (var ∘ f) := by
  induction φ <;> simp [*]

private def encodeFormula (ι : V → ℕ) : BiGodelFormula V → ℕ
  | var p => Nat.pair 0 (ι p)
  | and φ ψ => Nat.pair 1 (Nat.pair (encodeFormula ι φ) (encodeFormula ι ψ))
  | or φ ψ => Nat.pair 2 (Nat.pair (encodeFormula ι φ) (encodeFormula ι ψ))
  | imp φ ψ => Nat.pair 3 (Nat.pair (encodeFormula ι φ) (encodeFormula ι ψ))
  | coimp φ ψ => Nat.pair 4 (Nat.pair (encodeFormula ι φ) (encodeFormula ι ψ))

private lemma encodeFormula_injective {ι : V → ℕ} (hι : Function.Injective ι) :
    Function.Injective (encodeFormula ι) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | var p => cases ψ <;> simp only [encodeFormula, Nat.pair_eq_pair] at h <;> first
    | exact congrArg var (hι h.2) | exact absurd h.1 (by decide)
  | and _ _ ih₁ ih₂ => cases ψ <;> simp only [encodeFormula, Nat.pair_eq_pair] at h <;> first
    | exact congrArg₂ and (ih₁ h.2.1) (ih₂ h.2.2) | exact absurd h.1 (by decide)
  | or _ _ ih₁ ih₂ => cases ψ <;> simp only [encodeFormula, Nat.pair_eq_pair] at h <;> first
    | exact congrArg₂ or (ih₁ h.2.1) (ih₂ h.2.2) | exact absurd h.1 (by decide)
  | imp _ _ ih₁ ih₂ => cases ψ <;> simp only [encodeFormula, Nat.pair_eq_pair] at h <;> first
    | exact congrArg₂ imp (ih₁ h.2.1) (ih₂ h.2.2) | exact absurd h.1 (by decide)
  | coimp _ _ ih₁ ih₂ => cases ψ <;> simp only [encodeFormula, Nat.pair_eq_pair] at h <;> first
    | exact congrArg₂ coimp (ih₁ h.2.1) (ih₂ h.2.2) | exact absurd h.1 (by decide)

/-- Formulas over a countable variable type form a countable type. -/
instance instCountable [Countable V] : Countable (BiGodelFormula V) := by
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat V
  exact (encodeFormula_injective hι).countable

end Syntax

end BiGodelFormula

/-! ### Algebraic, Linear, and Unit-Interval Semantics -/

section Semantics

variable {V : Type u} {W : Type v}

/-- Evaluate a formula in an arbitrary bi-Heyting algebra `L` under valuation `e : V → L`. -/
def eval {L : Type*} [BiheytingAlgebra L] (e : V → L) : BiGodelFormula V → L
  | .var p => e p
  | .and φ ψ => eval e φ ⊓ eval e ψ
  | .or φ ψ => eval e φ ⊔ eval e ψ
  | .imp φ ψ => eval e φ ⇨ eval e ψ
  | .coimp φ ψ => eval e φ \ eval e ψ

@[simp, grind =] lemma eval_var {L : Type*} [BiheytingAlgebra L] (e : V → L) (p : V) :
    eval e (.var p) = e p := (rfl)

@[simp, grind =] lemma eval_and {L : Type*} [BiheytingAlgebra L] (e : V → L)
    (φ ψ : BiGodelFormula V) : eval e (φ.and ψ) = eval e φ ⊓ eval e ψ := (rfl)

@[simp, grind =] lemma eval_or {L : Type*} [BiheytingAlgebra L] (e : V → L)
    (φ ψ : BiGodelFormula V) : eval e (φ.or ψ) = eval e φ ⊔ eval e ψ := (rfl)

@[simp, grind =] lemma eval_imp {L : Type*} [BiheytingAlgebra L] (e : V → L)
    (φ ψ : BiGodelFormula V) : eval e (φ.imp ψ) = eval e φ ⇨ eval e ψ := (rfl)

@[simp, grind =] lemma eval_coimp {L : Type*} [BiheytingAlgebra L] (e : V → L)
    (φ ψ : BiGodelFormula V) : eval e (φ.coimp ψ) = eval e φ \ eval e ψ := (rfl)

@[simp, grind =] lemma eval_topOf {L : Type*} [BiheytingAlgebra L] (e : V → L) (p₀ : V) :
    eval e (.topOf p₀) = ⊤ := by simp [BiGodelFormula.topOf_def]

@[simp, grind =] lemma eval_botOf {L : Type*} [BiheytingAlgebra L] (e : V → L) (p₀ : V) :
    eval e (.botOf p₀) = ⊥ := by simp [BiGodelFormula.botOf_def]

@[simp, grind =] lemma eval_negOf {L : Type*} [BiheytingAlgebra L] (e : V → L) (p₀ : V)
    (φ : BiGodelFormula V) : eval e (.negOf p₀ φ) = (eval e φ)ᶜ := by
  simp [BiGodelFormula.negOf_def]

@[simp, grind =] lemma eval_deltaOf {L : Type*} [BiheytingAlgebra L] (e : V → L) (p₀ : V)
    (φ : BiGodelFormula V) : eval e (.deltaOf p₀ φ) = (￢eval e φ)ᶜ := by
  simp [BiGodelFormula.deltaOf_def, top_sdiff']

@[simp, grind =] lemma eval_biimp {L : Type*} [BiheytingAlgebra L] (e : V → L)
    (φ ψ : BiGodelFormula V) :
    eval e (φ.biimp ψ) = (eval e φ ⇨ eval e ψ) ⊓ (eval e ψ ⇨ eval e φ) := by
  simp [BiGodelFormula.biimp_def]

/-- Valuation congruence on variables occurring in a formula. -/
theorem eval_congr {L : Type*} [BiheytingAlgebra L] {e₁ e₂ : V → L} {φ : BiGodelFormula V}
    (h : ∀ p ∈ φ.varSet, e₁ p = e₂ p) : eval e₁ φ = eval e₂ φ := by
  induction φ with
  | var p => exact h p (by simp)
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | coimp _ _ ih₁ ih₂ =>
    simp only [eval_and, eval_or, eval_imp, eval_coimp]
    rw [ih₁ (fun p hp ↦ h p (Set.mem_union_left _ hp)),
      ih₂ (fun p hp ↦ h p (Set.mem_union_right _ hp))]

/-- Evaluation commutes with variable renaming. -/
theorem eval_map {L : Type*} [BiheytingAlgebra L] (f : V → W) (e : W → L)
    (φ : BiGodelFormula V) : eval e (φ.map f) = eval (e ∘ f) φ := by
  induction φ <;> simp [*]

/-- Evaluation commutes with simultaneous substitution. -/
theorem eval_bind {L : Type*} [BiheytingAlgebra L] (σ : V → BiGodelFormula W) (e : W → L)
    (φ : BiGodelFormula V) : eval e (φ.bind σ) = eval (fun p ↦ eval e (σ p)) φ := by
  induction φ <;> simp [*]

/-- Bi-Heyting homomorphisms commute with formula evaluation. -/
theorem map_eval {F L₁ L₂ : Type*} [BiheytingAlgebra L₁] [BiheytingAlgebra L₂]
    [FunLike F L₁ L₂] [BiheytingHomClass F L₁ L₂] (f : F) (e : V → L₁)
    (φ : BiGodelFormula V) : f (eval e φ) = eval (fun p ↦ f (e p)) φ := by
  induction φ <;> simp [map_inf, map_sup, map_himp, map_sdiff, *]

/-- In a bounded linear order with `LinearOrder.toBiheytingAlgebra`, implication is
`if a ≤ b then ⊤ else b`. -/
theorem linear_himp_eq_ite {L : Type*} [LinearOrder L] [BoundedOrder L] (a b : L) :
    @himp L (LinearOrder.toBiheytingAlgebra L).toHImp a b = if a ≤ b then ⊤ else b := by
  classical
  convert (rfl : (if a ≤ b then (⊤ : L) else b) = if a ≤ b then ⊤ else b)

/-- In a bounded linear order with `LinearOrder.toBiheytingAlgebra`, co-implication is
`if a ≤ b then ⊥ else a`. -/
theorem linear_sdiff_eq_ite {L : Type*} [LinearOrder L] [BoundedOrder L] (a b : L) :
    @sdiff L (LinearOrder.toBiheytingAlgebra L).toSDiff a b = if a ≤ b then ⊥ else a := by
  classical
  convert (rfl : (if a ≤ b then (⊥ : L) else a) = if a ≤ b then ⊥ else a)

/-- Prelinearity for implication holds in every bounded linear order. -/
theorem linear_himp_prel {L : Type*} [LinearOrder L] [BoundedOrder L] (a b : L) :
    max (@himp L (LinearOrder.toBiheytingAlgebra L).toHImp a b)
      (@himp L (LinearOrder.toBiheytingAlgebra L).toHImp b a) = ⊤ := by
  let _ := LinearOrder.toBiheytingAlgebra L
  rcases le_total a b with hab | hba
  · change (a ⇨ b) ⊔ (b ⇨ a) = ⊤
    rw [linear_himp_eq_ite, ite_eq_left_iff.mpr (fun h ↦ absurd hab h), top_sup_eq]
  · change (a ⇨ b) ⊔ (b ⇨ a) = ⊤
    rw [linear_himp_eq_ite (a := b), ite_eq_left_iff.mpr (fun h ↦ absurd hba h), sup_top_eq]

/-- Prelinearity for co-implication holds in every bounded linear order. -/
theorem linear_sdiff_prel {L : Type*} [LinearOrder L] [BoundedOrder L] (a b : L) :
    @compl L (LinearOrder.toBiheytingAlgebra L).toCompl
      (min (@sdiff L (LinearOrder.toBiheytingAlgebra L).toSDiff a b)
        (@sdiff L (LinearOrder.toBiheytingAlgebra L).toSDiff b a)) = ⊤ := by
  let _ := LinearOrder.toBiheytingAlgebra L
  change ((a \ b) ⊓ (b \ a))ᶜ = ⊤
  have hbot : (a \ b) ⊓ (b \ a) = ⊥ := by
    rcases le_total a b with hab | hba
    · rw [linear_sdiff_eq_ite, ite_eq_left_iff.mpr (fun h ↦ absurd hab h), bot_inf_eq]
    · rw [linear_sdiff_eq_ite (a := b), ite_eq_left_iff.mpr (fun h ↦ absurd hba h), inf_bot_eq]
  rw [hbot, compl_bot]

/-- Any strictly monotone map preserving `⊥` and `⊤` between bounded linear orders is a
`BiheytingHom` with respect to `LinearOrder.toBiheytingAlgebra`. -/
def biheytingHomOfStrictMono {α β : Type*} [LinearOrder α] [BoundedOrder α]
    [LinearOrder β] [BoundedOrder β] (f : α → β) (hf : StrictMono f)
    (hbot : f ⊥ = ⊥) (htop : f ⊤ = ⊤) :
    @BiheytingHom α β (LinearOrder.toBiheytingAlgebra α) (LinearOrder.toBiheytingAlgebra β) :=
  let _ := LinearOrder.toBiheytingAlgebra α
  let _ := LinearOrder.toBiheytingAlgebra β
  { toFun := f
    map_sup' := fun a b ↦ hf.monotone.map_sup a b
    map_inf' := fun a b ↦ hf.monotone.map_inf a b
    map_himp' := fun a b ↦ by
      rw [linear_himp_eq_ite, linear_himp_eq_ite]
      split_ifs with h₁ h₂ h₂
      · exact htop
      · exact absurd (hf.monotone h₁) h₂
      · exact absurd (hf.le_iff_le.mp h₂) h₁
      · rfl
    map_sdiff' := fun a b ↦ by
      rw [linear_sdiff_eq_ite, linear_sdiff_eq_ite]
      split_ifs with h₁ h₂ h₂
      · exact hbot
      · exact absurd (hf.monotone h₁) h₂
      · exact absurd (hf.le_iff_le.mp h₂) h₁
      · rfl }

/-- Application of `biheytingHomOfStrictMono`. -/
@[simp, grind =]
lemma biheytingHomOfStrictMono_apply {α β : Type*} [LinearOrder α] [BoundedOrder α]
    [LinearOrder β] [BoundedOrder β] (f : α → β) (hf : StrictMono f)
    (hbot : f ⊥ = ⊥) (htop : f ⊤ = ⊤) (x : α) :
    (biheytingHomOfStrictMono f hf hbot htop : α → β) x = f x := (rfl)

/-- Standard `[0, 1]` Gödel evaluation with co-implication. -/
noncomputable def evalUnit (e : V → unitInterval) (φ : BiGodelFormula V) : unitInterval :=
  @eval V unitInterval (LinearOrder.toBiheytingAlgebra unitInterval) e φ

/-- Definitional unfolding of `evalUnit`. -/
lemma evalUnit_def (e : V → unitInterval) :
    evalUnit e = @eval V unitInterval (LinearOrder.toBiheytingAlgebra unitInterval) e := (rfl)

@[simp, grind =] lemma evalUnit_var (e : V → unitInterval) (p : V) :
    evalUnit e (.var p) = e p := (rfl)

@[simp, grind =] lemma evalUnit_and (e : V → unitInterval) (φ ψ : BiGodelFormula V) :
    evalUnit e (φ.and ψ) = min (evalUnit e φ) (evalUnit e ψ) := (rfl)

@[simp, grind =] lemma evalUnit_or (e : V → unitInterval) (φ ψ : BiGodelFormula V) :
    evalUnit e (φ.or ψ) = max (evalUnit e φ) (evalUnit e ψ) := (rfl)

@[simp, grind =] lemma evalUnit_imp (e : V → unitInterval) (φ ψ : BiGodelFormula V) :
    evalUnit e (φ.imp ψ) = if evalUnit e φ ≤ evalUnit e ψ then 1 else evalUnit e ψ := by
  rw [evalUnit_def, eval_imp, linear_himp_eq_ite]; rfl

@[simp, grind =] lemma evalUnit_coimp (e : V → unitInterval) (φ ψ : BiGodelFormula V) :
    evalUnit e (φ.coimp ψ) = if evalUnit e φ ≤ evalUnit e ψ then 0 else evalUnit e φ := by
  rw [evalUnit_def, eval_coimp, linear_sdiff_eq_ite]; rfl

@[simp, grind =] lemma evalUnit_topOf (e : V → unitInterval) (p₀ : V) :
    evalUnit e (.topOf p₀) = 1 := by simp [BiGodelFormula.topOf_def]

@[simp, grind =] lemma evalUnit_botOf (e : V → unitInterval) (p₀ : V) :
    evalUnit e (.botOf p₀) = 0 := by simp [BiGodelFormula.botOf_def]

@[simp, grind =] lemma evalUnit_negOf (e : V → unitInterval) (p₀ : V) (φ : BiGodelFormula V) :
    evalUnit e (.negOf p₀ φ) = if evalUnit e φ = 0 then 1 else 0 := by
  simp only [BiGodelFormula.negOf_def, evalUnit_imp, evalUnit_botOf, le_zero_iff]

@[simp, grind =] lemma evalUnit_deltaOf (e : V → unitInterval) (p₀ : V) (φ : BiGodelFormula V) :
    evalUnit e (.deltaOf p₀ φ) = if evalUnit e φ = 1 then 1 else 0 := by
  simp only [BiGodelFormula.deltaOf_def, evalUnit_imp, evalUnit_coimp, evalUnit_topOf,
    evalUnit_botOf, le_zero_iff]
  by_cases h : evalUnit e φ = 1
  · simp [h]
  · have hntop : ¬ (1 : unitInterval) ≤ evalUnit e φ :=
      fun hle ↦ h (le_antisymm unitInterval.le_one' hle)
    simp [h, hntop]

@[simp, grind =] lemma evalUnit_biimp (e : V → unitInterval) (φ ψ : BiGodelFormula V) :
    evalUnit e (φ.biimp ψ) =
      min (if evalUnit e φ ≤ evalUnit e ψ then 1 else evalUnit e ψ)
          (if evalUnit e ψ ≤ evalUnit e φ then 1 else evalUnit e φ) := by
  simp [BiGodelFormula.biimp_def]

/-- Complete-lattice infimum on `unitInterval`, returning `1` on the empty set. -/
noncomputable def unitInf (S : Set unitInterval) : unitInterval :=
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  sInf S

/-- Definitional unfolding of `unitInf`. -/
lemma unitInf_def (S : Set unitInterval) :
    unitInf S = @sInf unitInterval (@Set.Icc.completeLattice ℝ _ 0 1 ⟨zero_le_one⟩).toInfSet S :=
  (rfl)

/-- The infimum of the empty subset of `unitInterval` is `1`. -/
@[simp, grind =]
theorem unitInf_empty : unitInf ∅ = 1 := by
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  change sInf (∅ : Set unitInterval) = 1
  exact sInf_empty

/-- Characterization of lower bounds of a subset of `unitInterval` via `unitInf`. -/
theorem le_unitInf_iff {x : unitInterval} {S : Set unitInterval} :
    x ≤ unitInf S ↔ ∀ y ∈ S, x ≤ y := by
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  exact le_sInf_iff

/-- Every element of `S` bounds `unitInf S` from above. -/
theorem unitInf_le {y : unitInterval} {S : Set unitInterval} (hy : y ∈ S) :
    unitInf S ≤ y := by
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  exact sInf_le hy

/-- A bi-Gödel formula is valid if it evaluates to `1` under every `[0, 1]`-valuation. -/
def Valid (φ : BiGodelFormula V) : Prop :=
  ∀ e : V → unitInterval, evalUnit e φ = 1

/-- Definitional expansion of `Valid`. -/
lemma valid_def (φ : BiGodelFormula V) :
    Valid φ = ∀ e : V → unitInterval, evalUnit e φ = 1 := (rfl)

/-- Semantic characterization of `Valid`. -/
theorem valid_iff {φ : BiGodelFormula V} :
    Valid φ ↔ ∀ e : V → unitInterval, evalUnit e φ = 1 := (Iff.rfl)

/-- Bi-Gödel semantic entailment: `Γ ⊨ φ` iff `inf e[Γ] ≤ e(φ)` for all `e : V → [0, 1]`. -/
def Entails (Γ : Set (BiGodelFormula V)) (φ : BiGodelFormula V) : Prop :=
  ∀ e : V → unitInterval, unitInf (evalUnit e '' Γ) ≤ evalUnit e φ

/-- Definitional expansion of `Entails`. -/
lemma entails_def (Γ : Set (BiGodelFormula V)) (φ : BiGodelFormula V) :
    Entails Γ φ = ∀ e : V → unitInterval, unitInf (evalUnit e '' Γ) ≤ evalUnit e φ := (rfl)

/-- Semantic characterization of `Entails`. -/
theorem entails_iff {Γ : Set (BiGodelFormula V)} {φ : BiGodelFormula V} :
    Entails Γ φ ↔ ∀ e : V → unitInterval, unitInf (evalUnit e '' Γ) ≤ evalUnit e φ := (Iff.rfl)

/-- Empty-premise entailment coincides with validity. -/
theorem entails_empty_iff_valid {φ : BiGodelFormula V} :
    Entails (∅ : Set (BiGodelFormula V)) φ ↔ Valid φ := by
  simp only [entails_iff, valid_iff, Set.image_empty, unitInf_empty]
  exact forall_congr' fun e ↦ ⟨fun h ↦ le_antisymm unitInterval.le_one' h, fun h ↦ h.symm.le⟩

/-- Validity in all bi-Heyting algebras in universe `u`. -/
def BiheytingValid (φ : BiGodelFormula V) : Prop :=
  ∀ (L : Type u) [BiheytingAlgebra L] (e : V → L), eval e φ = ⊤

/-- Definitional expansion of `BiheytingValid`. -/
lemma biheytingValid_def (φ : BiGodelFormula V) :
    BiheytingValid φ = ∀ (L : Type u) [BiheytingAlgebra L] (e : V → L), eval e φ = ⊤ := (rfl)

/-- Characterization of `BiheytingValid`. -/
theorem biheytingValid_iff {φ : BiGodelFormula V} :
    BiheytingValid φ ↔ ∀ (L : Type u) [BiheytingAlgebra L] (e : V → L), eval e φ = ⊤ := (Iff.rfl)

end Semantics

/-! ### Hilbert Calculi `HHB` and `HbiG` -/

section Calculi

variable {V : Type u}

/-- Axiom schemas 1–9 of the bi-intuitionistic Hilbert calculus $\mathcal{H}\mathsf{HB}$,
with `⊤_G`, `⊥_G`, and `∼_G` anchored at `p₀ : V`. -/
inductive IsHBAxiom (p₀ : V) : BiGodelFormula V → Prop where
  | ax1 (φ χ ψ : BiGodelFormula V) :
      IsHBAxiom p₀ ((φ.imp χ).imp ((χ.imp ψ).imp (φ.imp ψ)))
  | ax2l (φ χ : BiGodelFormula V) : IsHBAxiom p₀ (φ.imp (φ.or χ))
  | ax2r (φ χ : BiGodelFormula V) : IsHBAxiom p₀ (χ.imp (φ.or χ))
  | ax3 (φ χ ψ : BiGodelFormula V) :
      IsHBAxiom p₀ ((φ.imp ψ).imp ((χ.imp ψ).imp ((φ.or χ).imp ψ)))
  | ax4l (φ χ : BiGodelFormula V) : IsHBAxiom p₀ ((φ.and χ).imp φ)
  | ax4r (φ χ : BiGodelFormula V) : IsHBAxiom p₀ ((φ.and χ).imp χ)
  | ax5 (φ χ ψ : BiGodelFormula V) :
      IsHBAxiom p₀ ((φ.imp χ).imp ((φ.imp ψ).imp (φ.imp (χ.and ψ))))
  | ax6l (φ χ ψ : BiGodelFormula V) :
      IsHBAxiom p₀ ((φ.imp (χ.imp ψ)).imp ((φ.and χ).imp ψ))
  | ax6r (φ χ ψ : BiGodelFormula V) :
      IsHBAxiom p₀ (((φ.and χ).imp ψ).imp (φ.imp (χ.imp ψ)))
  | ax7 (φ χ : BiGodelFormula V) :
      IsHBAxiom p₀ ((φ.imp χ).imp
        ((BiGodelFormula.negOf p₀ χ).imp (BiGodelFormula.negOf p₀ φ)))
  | ax8l (φ χ : BiGodelFormula V) :
      IsHBAxiom p₀ ((φ.coimp χ).imp ((BiGodelFormula.topOf p₀).coimp (φ.imp χ)))
  | ax8r (φ χ : BiGodelFormula V) :
      IsHBAxiom p₀ ((BiGodelFormula.negOf p₀ (φ.coimp χ)).imp (φ.imp χ))
  | ax9l (φ χ : BiGodelFormula V) : IsHBAxiom p₀ (φ.imp (χ.or (φ.coimp χ)))
  | ax9r (φ χ ψ : BiGodelFormula V) :
      IsHBAxiom p₀ (((φ.coimp χ).coimp ψ).imp (φ.coimp (χ.or ψ)))

/-- Axiom schemas of the bi-Gödel Hilbert calculus $\mathcal{H}\mathsf{biG}$: all
$\mathcal{H}\mathsf{HB}$ schemas together with implication prelinearity `(φ → χ) ∨ (χ → φ)` and
co-implication prelinearity `∼_G ((φ -< χ) ∧ (χ -< φ))`. -/
inductive IsBiGAxiom (p₀ : V) : BiGodelFormula V → Prop where
  | hb {φ : BiGodelFormula V} : IsHBAxiom p₀ φ → IsBiGAxiom p₀ φ
  | prel1 (φ χ : BiGodelFormula V) : IsBiGAxiom p₀ ((φ.imp χ).or (χ.imp φ))
  | prel2 (φ χ : BiGodelFormula V) :
      IsBiGAxiom p₀ (BiGodelFormula.negOf p₀ ((φ.coimp χ).and (χ.coimp φ)))

/-- Co-negation prelinearity schema `⊤_G -< ((φ -< χ) ∧ (χ -< φ))` (corresponding algebraically
to `￢((a \ b) ⊓ (b \ a)) = ⊤` rather than `((a \ b) ⊓ (b \ a))ᶜ = ⊤`). -/
def IsTopDiffPrelinearity (p₀ : V) (φ : BiGodelFormula V) : Prop :=
  ∃ α β : BiGodelFormula V,
    φ = (BiGodelFormula.topOf p₀).coimp ((α.coimp β).and (β.coimp α))

/-- Definitional expansion of `IsTopDiffPrelinearity`. -/
lemma isTopDiffPrelinearity_def (p₀ : V) (φ : BiGodelFormula V) :
    IsTopDiffPrelinearity p₀ φ =
      ∃ α β : BiGodelFormula V,
        φ = (BiGodelFormula.topOf p₀).coimp ((α.coimp β).and (β.coimp α)) := (rfl)

/-- Characterization of `IsTopDiffPrelinearity`. -/
theorem isTopDiffPrelinearity_iff (p₀ : V) (φ : BiGodelFormula V) :
    IsTopDiffPrelinearity p₀ φ ↔
      ∃ α β : BiGodelFormula V,
        φ = (BiGodelFormula.topOf p₀).coimp ((α.coimp β).and (β.coimp α)) := (Iff.rfl)

/-- Hilbert-style derivability relative to an axiom schema `Ax`, with modus ponens `mp` and
theorem-restricted $\triangle$-necessitation `nec`. -/
inductive BiGodelProvable (Ax : BiGodelFormula V → Prop) (p₀ : V) :
    Set (BiGodelFormula V) → BiGodelFormula V → Prop where
  | hyp {Γ : Set (BiGodelFormula V)} {φ : BiGodelFormula V} :
      φ ∈ Γ → BiGodelProvable Ax p₀ Γ φ
  | ax {Γ : Set (BiGodelFormula V)} {φ : BiGodelFormula V} :
      Ax φ → BiGodelProvable Ax p₀ Γ φ
  | mp {Γ : Set (BiGodelFormula V)} {φ ψ : BiGodelFormula V} :
      BiGodelProvable Ax p₀ Γ φ → BiGodelProvable Ax p₀ Γ (φ.imp ψ) →
      BiGodelProvable Ax p₀ Γ ψ
  | nec {Γ : Set (BiGodelFormula V)} {φ : BiGodelFormula V} :
      BiGodelProvable Ax p₀ ∅ φ → BiGodelProvable Ax p₀ Γ (BiGodelFormula.deltaOf p₀ φ)

/-- Derivability in the bi-intuitionistic Hilbert calculus $\mathcal{H}\mathsf{HB}$. -/
def HHBProvable (p₀ : V) (Γ : Set (BiGodelFormula V)) (φ : BiGodelFormula V) : Prop :=
  BiGodelProvable (IsHBAxiom p₀) p₀ Γ φ

/-- Definitional expansion of `HHBProvable`. -/
lemma hhbProvable_def (p₀ : V) (Γ : Set (BiGodelFormula V)) (φ : BiGodelFormula V) :
    HHBProvable p₀ Γ φ = BiGodelProvable (IsHBAxiom p₀) p₀ Γ φ := (rfl)

/-- Equivalence characterization of `HHBProvable`. -/
theorem hhbProvable_iff {p₀ : V} {Γ : Set (BiGodelFormula V)} {φ : BiGodelFormula V} :
    HHBProvable p₀ Γ φ ↔ BiGodelProvable (IsHBAxiom p₀) p₀ Γ φ := (Iff.rfl)

/-- Derivability in the bi-Gödel Hilbert calculus $\mathcal{H}\mathsf{biG}$. -/
def HbiGProvable (p₀ : V) (Γ : Set (BiGodelFormula V)) (φ : BiGodelFormula V) : Prop :=
  BiGodelProvable (IsBiGAxiom p₀) p₀ Γ φ

/-- Definitional expansion of `HbiGProvable`. -/
lemma hbiGProvable_def (p₀ : V) (Γ : Set (BiGodelFormula V)) (φ : BiGodelFormula V) :
    HbiGProvable p₀ Γ φ = BiGodelProvable (IsBiGAxiom p₀) p₀ Γ φ := (rfl)

/-- Equivalence characterization of `HbiGProvable`. -/
theorem hbiGProvable_iff {p₀ : V} {Γ : Set (BiGodelFormula V)} {φ : BiGodelFormula V} :
    HbiGProvable p₀ Γ φ ↔ BiGodelProvable (IsBiGAxiom p₀) p₀ Γ φ := (Iff.rfl)

/-- Every $\mathcal{H}\mathsf{HB}$-derivable formula is $\mathcal{H}\mathsf{biG}$-derivable. -/
theorem HHBProvable.toHbiG {p₀ : V} {Γ : Set (BiGodelFormula V)} {φ : BiGodelFormula V}
    (h : HHBProvable p₀ Γ φ) : HbiGProvable p₀ Γ φ := by
  rw [hhbProvable_iff] at h
  rw [hbiGProvable_iff]
  induction h with
  | hyp hmem => exact .hyp hmem
  | ax hax => exact .ax (.hb hax)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec _ ih => exact .nec ih

end Calculi

/-! ### Soundness -/

section Soundness

variable {V : Type u}

/-- Every schema of $\mathcal{H}\mathsf{HB}$ evaluates to `⊤` in every bi-Heyting algebra. -/
theorem IsHBAxiom.eval_eq_top {p₀ : V} {φ : BiGodelFormula V} (h : IsHBAxiom p₀ φ)
    {L : Type*} [BiheytingAlgebra L] (e : V → L) : eval e φ = ⊤ := by
  cases h with
  | ax1 φ χ ψ =>
    rw [eval_imp, eval_imp, eval_imp, eval_imp, eval_imp, ← top_le_iff, le_himp_iff, top_inf_eq,
      le_himp_iff, le_himp_iff, inf_right_comm]
    exact le_trans (inf_le_inf_right _ himp_inf_le) inf_himp_le
  | ax2l _ _ | ax2r _ _ | ax4l _ _ | ax4r _ _ => simp
  | ax3 φ χ ψ =>
    rw [eval_imp, eval_imp, eval_imp, eval_imp, eval_imp, eval_or, ← top_le_iff, le_himp_iff,
      top_inf_eq, le_himp_iff, le_himp_iff, inf_sup_left]
    exact sup_le (le_trans (inf_le_inf_right _ inf_le_left) himp_inf_le)
      (le_trans (inf_le_inf_right _ inf_le_right) himp_inf_le)
  | ax5 φ χ ψ =>
    rw [eval_imp, eval_imp, eval_imp, eval_imp, eval_imp, eval_and, ← top_le_iff, le_himp_iff,
      top_inf_eq, le_himp_iff, le_himp_iff]
    exact le_inf (le_trans (inf_le_inf_right _ inf_le_left) himp_inf_le)
      (le_trans (inf_le_inf_right _ inf_le_right) himp_inf_le)
  | ax6l φ χ ψ =>
    rw [eval_imp, eval_imp, eval_imp, eval_imp, eval_and, ← top_le_iff, le_himp_iff, top_inf_eq,
      le_himp_iff, ← inf_assoc]
    exact le_trans (inf_le_inf_right _ himp_inf_le) himp_inf_le
  | ax6r φ χ ψ =>
    rw [eval_imp, eval_imp, eval_and, eval_imp, eval_imp, ← top_le_iff, le_himp_iff, top_inf_eq,
      le_himp_iff, le_himp_iff, inf_assoc]
    exact himp_inf_le
  | ax7 φ χ =>
    rw [eval_imp, eval_imp, eval_imp, eval_negOf, eval_negOf, ← top_le_iff, le_himp_iff,
      top_inf_eq, le_himp_iff, le_compl_iff_disjoint_left, disjoint_iff_inf_le, ← inf_assoc,
      inf_comm (eval e φ)]
    exact le_trans (inf_le_inf_right _ himp_inf_le) inf_compl_eq_bot.le
  | ax8l φ χ =>
    rw [eval_imp, eval_coimp, eval_coimp, eval_topOf, eval_imp, ← top_le_iff, le_himp_iff,
      top_inf_eq, sdiff_le_iff]
    have htop : (⊤ : L) ≤ (eval e φ ⇨ eval e χ) ⊔ (⊤ \ (eval e φ ⇨ eval e χ)) :=
      sdiff_le_iff.mp le_rfl
    calc eval e φ ≤ eval e φ ⊓ ((eval e φ ⇨ eval e χ) ⊔ (⊤ \ (eval e φ ⇨ eval e χ))) :=
          le_inf le_rfl (le_top.trans htop)
      _ = _ := inf_sup_left _ _ _
      _ ≤ _ := sup_le_sup inf_himp_le inf_le_right
  | ax8r φ χ =>
    rw [eval_imp, eval_negOf, eval_coimp, eval_imp, ← top_le_iff, le_himp_iff, top_inf_eq,
      le_himp_iff]
    have hco : eval e φ ≤ eval e χ ⊔ (eval e φ \ eval e χ) := sdiff_le_iff.mp le_rfl
    refine le_trans (inf_le_inf_left _ hco) ?_
    rw [inf_sup_left, compl_inf_eq_bot, sup_bot_eq]
    exact inf_le_right
  | ax9l φ χ =>
    rw [eval_imp, eval_or, eval_coimp, ← top_le_iff, le_himp_iff, top_inf_eq]
    exact sdiff_le_iff.mp le_rfl
  | ax9r φ χ ψ =>
    rw [eval_imp, eval_coimp, eval_coimp, eval_coimp, eval_or, ← top_le_iff, le_himp_iff,
      top_inf_eq, sdiff_le_iff, sdiff_le_iff, ← sup_assoc]
    exact sdiff_le_iff.mp le_rfl

/-- General lower-bound soundness for `BiGodelProvable` in any bi-Heyting algebra validating `Ax`.
-/
theorem BiGodelProvable.eval_le {Ax : BiGodelFormula V → Prop} {p₀ : V}
    {L : Type*} [BiheytingAlgebra L]
    (hAx : ∀ {ψ : BiGodelFormula V}, Ax ψ → ∀ (e : V → L), eval e ψ = ⊤)
    {Γ : Set (BiGodelFormula V)} {φ : BiGodelFormula V}
    (hprov : BiGodelProvable Ax p₀ Γ φ) (e : V → L) (x : L)
    (hΓ : ∀ γ ∈ Γ, x ≤ eval e γ) : x ≤ eval e φ := by
  induction hprov generalizing x with
  | hyp hmem => exact hΓ _ hmem
  | ax hax => rw [hAx hax e]; exact le_top
  | mp _ _ ih₁ ih₂ => exact le_trans (le_inf (ih₂ x hΓ) (ih₁ x hΓ)) himp_inf_le
  | @nec _ θ _ ih =>
    have htop : eval e θ = ⊤ :=
      top_le_iff.mp (ih ⊤ (fun _ h ↦ absurd h (Set.notMem_empty _)))
    simp [htop]

/-- Soundness of $\mathcal{H}\mathsf{HB}$ in any bi-Heyting algebra. -/
theorem HHBProvable.eval_le {p₀ : V} {Γ : Set (BiGodelFormula V)} {φ : BiGodelFormula V}
    (hprov : HHBProvable p₀ Γ φ) {L : Type*} [BiheytingAlgebra L] (e : V → L) (x : L)
    (hΓ : ∀ γ ∈ Γ, x ≤ eval e γ) : x ≤ eval e φ :=
  BiGodelProvable.eval_le (fun hax e' ↦ IsHBAxiom.eval_eq_top hax e')
    ((hhbProvable_iff).mp hprov) e x hΓ

/-- Theorem soundness of $\mathcal{H}\mathsf{HB}$ in any bi-Heyting algebra. -/
theorem HHBProvable.eval_eq_top {p₀ : V} {φ : BiGodelFormula V}
    (hprov : HHBProvable p₀ ∅ φ) {L : Type*} [BiheytingAlgebra L] (e : V → L) :
    eval e φ = ⊤ :=
  top_le_iff.mp (hprov.eval_le e ⊤ (fun _ h ↦ absurd h (Set.notMem_empty _)))

/-- Every schema of $\mathcal{H}\mathsf{biG}$ evaluates to `⊤` in every bounded linear order. -/
theorem IsBiGAxiom.eval_eq_top_linear {p₀ : V} {φ : BiGodelFormula V} (h : IsBiGAxiom p₀ φ)
    {L : Type*} [LinearOrder L] [BoundedOrder L] (e : V → L) :
    @eval V L (LinearOrder.toBiheytingAlgebra L) e φ = ⊤ := by
  let _ := LinearOrder.toBiheytingAlgebra L
  cases h with
  | hb hhb => exact IsHBAxiom.eval_eq_top hhb e
  | prel1 α β => rw [eval_or, eval_imp, eval_imp]; exact linear_himp_prel (eval e α) (eval e β)
  | prel2 α β =>
    rw [eval_negOf, eval_and, eval_coimp, eval_coimp]
    exact linear_sdiff_prel (eval e α) (eval e β)

/-- Soundness of $\mathcal{H}\mathsf{biG}$ with respect to unit-interval entailment `Entails`. -/
theorem HbiGProvable.entails {p₀ : V} {Γ : Set (BiGodelFormula V)} {φ : BiGodelFormula V}
    (hprov : HbiGProvable p₀ Γ φ) : Entails Γ φ := by
  intro e
  rw [evalUnit_def]
  let _ := LinearOrder.toBiheytingAlgebra unitInterval
  exact BiGodelProvable.eval_le (fun hax e' ↦ IsBiGAxiom.eval_eq_top_linear hax e')
    ((hbiGProvable_iff).mp hprov) e (unitInf (evalUnit e '' Γ))
    (fun γ hγ ↦ unitInf_le (Set.mem_image_of_mem (evalUnit e) hγ))

/-- Theorem soundness of $\mathcal{H}\mathsf{biG}$ with respect to `Valid`. -/
theorem HbiGProvable.valid {p₀ : V} {φ : BiGodelFormula V}
    (hprov : HbiGProvable p₀ ∅ φ) : Valid φ :=
  entails_empty_iff_valid.mp hprov.entails

end Soundness

/-! ### Deduction Theorem, Compactness, and Co-Residuation Calculus -/

section DeductionAndCalculus

variable {V : Type u}

/-- Weakening / monotonicity of `BiGodelProvable` in the premise set. -/
theorem BiGodelProvable.mono {Ax : BiGodelFormula V → Prop} {p₀ : V}
    {Γ Δ : Set (BiGodelFormula V)} {φ : BiGodelFormula V} (hsub : Γ ⊆ Δ)
    (h : BiGodelProvable Ax p₀ Γ φ) : BiGodelProvable Ax p₀ Δ φ := by
  induction h generalizing Δ with
  | hyp hmem => exact .hyp (hsub hmem)
  | ax hax => exact .ax hax
  | mp _ _ ih₁ ih₂ => exact .mp (ih₁ hsub) (ih₂ hsub)
  | nec h₀ => exact .nec h₀

/-- Weakening for `HHBProvable`. -/
theorem HHBProvable.mono {p₀ : V} {Γ Δ : Set (BiGodelFormula V)} {φ : BiGodelFormula V}
    (hsub : Γ ⊆ Δ) (h : HHBProvable p₀ Γ φ) : HHBProvable p₀ Δ φ :=
  BiGodelProvable.mono hsub h

/-- Weakening for `HbiGProvable`. -/
theorem HbiGProvable.mono {p₀ : V} {Γ Δ : Set (BiGodelFormula V)} {φ : BiGodelFormula V}
    (hsub : Γ ⊆ Δ) (h : HbiGProvable p₀ Γ φ) : HbiGProvable p₀ Δ φ :=
  BiGodelProvable.mono hsub h

/-- Syntactic compactness for `BiGodelProvable`: every derivation uses finitely many premises. -/
theorem BiGodelProvable.iff_exists_finset_subset {Ax : BiGodelFormula V → Prop} {p₀ : V}
    {Γ : Set (BiGodelFormula V)} {φ : BiGodelFormula V} :
    BiGodelProvable Ax p₀ Γ φ ↔
      ∃ Δ : Finset (BiGodelFormula V),
        (Δ : Set (BiGodelFormula V)) ⊆ Γ ∧ BiGodelProvable Ax p₀ Δ φ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨Δ, hsub, hΔ⟩ ↦ hΔ.mono hsub⟩
  induction h with
  | @hyp _ θ hmem => exact ⟨{θ}, by simp [hmem], .hyp (Finset.mem_singleton_self θ)⟩
  | ax hax => exact ⟨∅, by simp, .ax hax⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Δ₁, h₁, hd₁⟩
    rcases ih₂ with ⟨Δ₂, h₂, hd₂⟩
    exact ⟨Δ₁ ∪ Δ₂, by simpa [Finset.coe_union] using Set.union_subset h₁ h₂,
      .mp (hd₁.mono Finset.subset_union_left) (hd₂.mono Finset.subset_union_right)⟩
  | nec h₀ => exact ⟨∅, by simp, .nec h₀⟩

/-- Syntactic compactness for `HHBProvable`. -/
theorem HHBProvable.iff_exists_finset_subset {p₀ : V} {Γ : Set (BiGodelFormula V)}
    {φ : BiGodelFormula V} :
    HHBProvable p₀ Γ φ ↔
      ∃ Δ : Finset (BiGodelFormula V),
        (Δ : Set (BiGodelFormula V)) ⊆ Γ ∧ HHBProvable p₀ Δ φ :=
  BiGodelProvable.iff_exists_finset_subset

/-- Syntactic compactness for `HbiGProvable`. -/
theorem HbiGProvable.iff_exists_finset_subset {p₀ : V} {Γ : Set (BiGodelFormula V)}
    {φ : BiGodelFormula V} :
    HbiGProvable p₀ Γ φ ↔
      ∃ Δ : Finset (BiGodelFormula V),
        (Δ : Set (BiGodelFormula V)) ⊆ Γ ∧ HbiGProvable p₀ Δ φ :=
  BiGodelProvable.iff_exists_finset_subset

/-- Weakening combinator `⊢ φ → (ψ → φ)`. -/
theorem BiGodelProvable.imp_k {Ax : BiGodelFormula V → Prop} {p₀ : V}
    (hAx : ∀ {ψ}, IsHBAxiom p₀ ψ → Ax ψ) (Γ : Set (BiGodelFormula V))
    (φ ψ : BiGodelFormula V) : BiGodelProvable Ax p₀ Γ (φ.imp (ψ.imp φ)) :=
  .mp (.ax (hAx (.ax4l φ ψ))) (.ax (hAx (.ax6r φ ψ φ)))

/-- Identity theorem `⊢ φ → φ`. -/
theorem BiGodelProvable.imp_self {Ax : BiGodelFormula V → Prop} {p₀ : V}
    (hAx : ∀ {ψ}, IsHBAxiom p₀ ψ → Ax ψ) (Γ : Set (BiGodelFormula V))
    (φ : BiGodelFormula V) : BiGodelProvable Ax p₀ Γ (φ.imp φ) := by
  let T := (φ.and φ).imp φ
  have hT : BiGodelProvable Ax p₀ Γ T := .ax (hAx (.ax4l φ φ))
  exact .mp hT (.mp (.ax (hAx (.ax4r T φ))) (.ax (hAx (.ax6r T φ φ))))

/-- Internal modus ponens `⊢ ((φ → ψ) ∧ φ) → ψ`. -/
theorem BiGodelProvable.eval_mp {Ax : BiGodelFormula V → Prop} {p₀ : V}
    (hAx : ∀ {ψ}, IsHBAxiom p₀ ψ → Ax ψ) (Γ : Set (BiGodelFormula V))
    (φ ψ : BiGodelFormula V) : BiGodelProvable Ax p₀ Γ (((φ.imp ψ).and φ).imp ψ) :=
  .mp (BiGodelProvable.imp_self hAx Γ (φ.imp ψ)) (.ax (hAx (.ax6l (φ.imp ψ) φ ψ)))

/-- Transitivity of provable implication. -/
theorem BiGodelProvable.imp_trans {Ax : BiGodelFormula V → Prop} {p₀ : V}
    (hAx : ∀ {ψ}, IsHBAxiom p₀ ψ → Ax ψ) {Γ : Set (BiGodelFormula V)}
    {φ χ ψ : BiGodelFormula V}
    (h₁ : BiGodelProvable Ax p₀ Γ (φ.imp χ))
    (h₂ : BiGodelProvable Ax p₀ Γ (χ.imp ψ)) : BiGodelProvable Ax p₀ Γ (φ.imp ψ) :=
  .mp h₂ (.mp h₁ (.ax (hAx (.ax1 φ χ ψ))))

/-- Conjunction introduction under an antecedent. -/
theorem BiGodelProvable.and_intro_imp {Ax : BiGodelFormula V → Prop} {p₀ : V}
    (hAx : ∀ {ψ}, IsHBAxiom p₀ ψ → Ax ψ) {Γ : Set (BiGodelFormula V)}
    {φ χ ψ : BiGodelFormula V}
    (h₁ : BiGodelProvable Ax p₀ Γ (φ.imp χ))
    (h₂ : BiGodelProvable Ax p₀ Γ (φ.imp ψ)) : BiGodelProvable Ax p₀ Γ (φ.imp (χ.and ψ)) :=
  .mp h₂ (.mp h₁ (.ax (hAx (.ax5 φ χ ψ))))

/-- Distribution combinator `⊢ (φ → (χ → ψ)) → ((φ → χ) → (φ → ψ))`. -/
theorem BiGodelProvable.imp_s {Ax : BiGodelFormula V → Prop} {p₀ : V}
    (hAx : ∀ {ψ}, IsHBAxiom p₀ ψ → Ax ψ) (Γ : Set (BiGodelFormula V))
    (φ χ ψ : BiGodelFormula V) :
    BiGodelProvable Ax p₀ Γ ((φ.imp (χ.imp ψ)).imp ((φ.imp χ).imp (φ.imp ψ))) := by
  let A := φ.imp (χ.imp ψ); let B := φ.imp χ; let X := (A.and B).and φ
  have hA := BiGodelProvable.imp_trans (Γ := Γ) hAx
    (.ax (hAx (.ax4l (A.and B) φ))) (.ax (hAx (.ax4l A B)))
  have hB := BiGodelProvable.imp_trans (Γ := Γ) hAx
    (.ax (hAx (.ax4l (A.and B) φ))) (.ax (hAx (.ax4r A B)))
  have hφ : BiGodelProvable Ax p₀ Γ (X.imp φ) := .ax (hAx (.ax4r (A.and B) φ))
  have hχ := BiGodelProvable.imp_trans (Γ := Γ) hAx
    (BiGodelProvable.and_intro_imp hAx hB hφ) (BiGodelProvable.eval_mp hAx Γ φ χ)
  have hχψ := BiGodelProvable.imp_trans (Γ := Γ) hAx
    (BiGodelProvable.and_intro_imp hAx hA hφ) (BiGodelProvable.eval_mp hAx Γ φ (χ.imp ψ))
  have hXψ := BiGodelProvable.imp_trans (Γ := Γ) hAx
    (BiGodelProvable.and_intro_imp hAx hχψ hχ) (BiGodelProvable.eval_mp hAx Γ χ ψ)
  exact .mp (.mp hXψ (.ax (hAx (.ax6r (A.and B) φ ψ)))) (.ax (hAx (.ax6r A B (φ.imp ψ))))

/-- Deduction theorem for any Hilbert calculus `BiGodelProvable Ax p₀` extending
$\mathcal{H}\mathsf{HB}$. -/
theorem BiGodelProvable.deduction {Ax : BiGodelFormula V → Prop} {p₀ : V}
    (hAx : ∀ {θ}, IsHBAxiom p₀ θ → Ax θ) {Γ : Set (BiGodelFormula V)}
    {ψ φ : BiGodelFormula V} :
    BiGodelProvable Ax p₀ (insert ψ Γ) φ ↔ BiGodelProvable Ax p₀ Γ (ψ.imp φ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ .mp (.hyp (Set.mem_insert _ _)) (h.mono (Set.subset_insert _ _))⟩
  generalize hΓ₀ : insert ψ Γ = Γ₀ at h
  induction h generalizing Γ with
  | @hyp _ θ hmem =>
    subst hΓ₀
    rcases Set.mem_insert_iff.mp hmem with rfl | hΓ
    · exact BiGodelProvable.imp_self hAx Γ θ
    · exact .mp (.hyp hΓ) (BiGodelProvable.imp_k hAx Γ θ ψ)
  | ax hax => exact .mp (.ax hax) (BiGodelProvable.imp_k hAx Γ _ ψ)
  | mp _ _ ih₁ ih₂ => exact .mp (ih₁ hΓ₀) (.mp (ih₂ hΓ₀) (BiGodelProvable.imp_s hAx Γ ψ _ _))
  | nec h₀ => exact .mp (.nec h₀) (BiGodelProvable.imp_k hAx Γ _ ψ)

/-- Deduction theorem for $\mathcal{H}\mathsf{HB}$. -/
theorem HHBProvable.deduction {p₀ : V} {Γ : Set (BiGodelFormula V)} {ψ φ : BiGodelFormula V} :
    HHBProvable p₀ (insert ψ Γ) φ ↔ HHBProvable p₀ Γ (ψ.imp φ) :=
  BiGodelProvable.deduction (fun h ↦ h)

/-- Deduction theorem for $\mathcal{H}\mathsf{biG}$. -/
theorem HbiGProvable.deduction {p₀ : V} {Γ : Set (BiGodelFormula V)} {ψ φ : BiGodelFormula V} :
    HbiGProvable p₀ (insert ψ Γ) φ ↔ HbiGProvable p₀ Γ (ψ.imp φ) :=
  BiGodelProvable.deduction (fun h ↦ .hb h)

/-- Conjunction introduction in any context `Γ`. -/
theorem BiGodelProvable.and_intro {Ax : BiGodelFormula V → Prop} {p₀ : V}
    (hAx : ∀ {θ}, IsHBAxiom p₀ θ → Ax θ) {Γ : Set (BiGodelFormula V)} {φ ψ : BiGodelFormula V}
    (h₁ : BiGodelProvable Ax p₀ Γ φ) (h₂ : BiGodelProvable Ax p₀ Γ ψ) :
    BiGodelProvable Ax p₀ Γ (φ.and ψ) :=
  .mp h₂ (.mp h₁ (.mp (BiGodelProvable.imp_self hAx Γ (φ.and ψ))
    (.ax (hAx (.ax6r φ ψ (φ.and ψ))))))

/-- Disjunction monotonicity. -/
theorem BiGodelProvable.or_mono {Ax : BiGodelFormula V → Prop} {p₀ : V}
    (hAx : ∀ {θ}, IsHBAxiom p₀ θ → Ax θ) {Γ : Set (BiGodelFormula V)}
    {φ₁ φ₂ ψ₁ ψ₂ : BiGodelFormula V}
    (hφ : BiGodelProvable Ax p₀ Γ (φ₁.imp φ₂))
    (hψ : BiGodelProvable Ax p₀ Γ (ψ₁.imp ψ₂)) :
    BiGodelProvable Ax p₀ Γ ((φ₁.or ψ₁).imp (φ₂.or ψ₂)) :=
  .mp (BiGodelProvable.imp_trans hAx hψ (.ax (hAx (.ax2r φ₂ ψ₂))))
    (.mp (BiGodelProvable.imp_trans hAx hφ (.ax (hAx (.ax2l φ₂ ψ₂))))
      (.ax (hAx (.ax3 φ₁ ψ₁ (φ₂.or ψ₂)))))

/-- Co-residuation theorem equivalence `∅ ⊢ (φ -< ψ) → χ ↔ ∅ ⊢ φ → (ψ ∨ χ)`. -/
theorem BiGodelProvable.coimp_resid_iff {Ax : BiGodelFormula V → Prop} {p₀ : V}
    (hAx : ∀ {θ}, IsHBAxiom p₀ θ → Ax θ) {φ ψ χ : BiGodelFormula V} :
    BiGodelProvable Ax p₀ ∅ ((φ.coimp ψ).imp χ) ↔ BiGodelProvable Ax p₀ ∅ (φ.imp (ψ.or χ)) := by
  refine ⟨fun h ↦ BiGodelProvable.imp_trans hAx (.ax (hAx (.ax9l φ ψ)))
    (BiGodelProvable.or_mono hAx (BiGodelProvable.imp_self hAx ∅ ψ) h), fun h ↦ ?_⟩
  have h₁ : BiGodelProvable Ax p₀ ∅ ((φ.coimp (ψ.or χ)).imp (BiGodelFormula.botOf p₀)) :=
    BiGodelProvable.imp_trans hAx (.ax (hAx (.ax8l φ (ψ.or χ)))) (.nec h)
  have h₂ : BiGodelProvable Ax p₀ ∅ (((φ.coimp ψ).coimp χ).imp (BiGodelFormula.botOf p₀)) :=
    BiGodelProvable.imp_trans hAx (.ax (hAx (.ax9r φ ψ χ))) h₁
  exact .mp h₂ (.ax (hAx (.ax8r (φ.coimp ψ) χ)))

/-- Ex falso quodlibet `∅ ⊢ ⊥_G → φ`. -/
theorem BiGodelProvable.bot_imp {Ax : BiGodelFormula V → Prop} {p₀ : V}
    (hAx : ∀ {θ}, IsHBAxiom p₀ θ → Ax θ) (φ : BiGodelFormula V) :
    BiGodelProvable Ax p₀ ∅ ((BiGodelFormula.botOf p₀).imp φ) :=
  (BiGodelProvable.coimp_resid_iff hAx).mpr (.ax (hAx (.ax2l (.var p₀) φ)))

/-- Verum implication `∅ ⊢ φ → ⊤_G`. -/
theorem BiGodelProvable.imp_top {Ax : BiGodelFormula V → Prop} {p₀ : V}
    (hAx : ∀ {θ}, IsHBAxiom p₀ θ → Ax θ) (φ : BiGodelFormula V) :
    BiGodelProvable Ax p₀ ∅ (φ.imp (BiGodelFormula.topOf p₀)) :=
  .mp (BiGodelProvable.imp_self hAx ∅ (.var p₀))
    (BiGodelProvable.imp_k hAx ∅ (.topOf p₀) φ)

/-- Co-implication congruence/monotonicity. -/
theorem BiGodelProvable.coimp_mono {Ax : BiGodelFormula V → Prop} {p₀ : V}
    (hAx : ∀ {θ}, IsHBAxiom p₀ θ → Ax θ) {φ₁ φ₂ ψ₁ ψ₂ : BiGodelFormula V}
    (hφ : BiGodelProvable Ax p₀ ∅ (φ₁.imp φ₂))
    (hψ : BiGodelProvable Ax p₀ ∅ (ψ₂.imp ψ₁)) :
    BiGodelProvable Ax p₀ ∅ ((φ₁.coimp ψ₁).imp (φ₂.coimp ψ₂)) :=
  (BiGodelProvable.coimp_resid_iff hAx).mpr
    (BiGodelProvable.imp_trans hAx hφ
      (BiGodelProvable.imp_trans hAx (.ax (hAx (.ax9l φ₂ ψ₂)))
        (BiGodelProvable.or_mono hAx hψ (BiGodelProvable.imp_self hAx ∅ _))))

/-- Implication monotonicity (antitone left, monotone right). -/
theorem BiGodelProvable.imp_mono {Ax : BiGodelFormula V → Prop} {p₀ : V}
    (hAx : ∀ {θ}, IsHBAxiom p₀ θ → Ax θ) {φ₁ φ₂ ψ₁ ψ₂ : BiGodelFormula V}
    (hφ : BiGodelProvable Ax p₀ ∅ (φ₂.imp φ₁))
    (hψ : BiGodelProvable Ax p₀ ∅ (ψ₁.imp ψ₂)) :
    BiGodelProvable Ax p₀ ∅ ((φ₁.imp ψ₁).imp (φ₂.imp ψ₂)) :=
  .mp (BiGodelProvable.imp_trans hAx
    (BiGodelProvable.and_intro_imp hAx (.ax (hAx (.ax4l (φ₁.imp ψ₁) φ₂)))
      (BiGodelProvable.imp_trans hAx (.ax (hAx (.ax4r (φ₁.imp ψ₁) φ₂))) hφ))
    (BiGodelProvable.imp_trans hAx (BiGodelProvable.eval_mp hAx ∅ φ₁ ψ₁) hψ))
    (.ax (hAx (.ax6r (φ₁.imp ψ₁) φ₂ ψ₂)))

/-- Conjunction monotonicity. -/
theorem BiGodelProvable.and_mono {Ax : BiGodelFormula V → Prop} {p₀ : V}
    (hAx : ∀ {θ}, IsHBAxiom p₀ θ → Ax θ) {φ₁ φ₂ ψ₁ ψ₂ : BiGodelFormula V}
    (hφ : BiGodelProvable Ax p₀ ∅ (φ₁.imp φ₂))
    (hψ : BiGodelProvable Ax p₀ ∅ (ψ₁.imp ψ₂)) :
    BiGodelProvable Ax p₀ ∅ ((φ₁.and ψ₁).imp (φ₂.and ψ₂)) :=
  BiGodelProvable.and_intro_imp hAx
    (BiGodelProvable.imp_trans hAx (.ax (hAx (.ax4l φ₁ ψ₁))) hφ)
    (BiGodelProvable.imp_trans hAx (.ax (hAx (.ax4r φ₁ ψ₁))) hψ)

end DeductionAndCalculus

/-! ### Lindenbaum–Tarski Bi-Heyting Algebra and `HHB` Completeness -/

section Lindenbaum

variable {V : Type u}

/-- Provable equivalence relation modulo theorems of `BiGodelProvable Ax p₀ ∅`. -/
@[expose] def biGodelSetoid (Ax : BiGodelFormula V → Prop) (p₀ : V)
    (hAx : ∀ {θ}, IsHBAxiom p₀ θ → Ax θ) : Setoid (BiGodelFormula V) where
  r φ ψ := BiGodelProvable Ax p₀ ∅ (φ.imp ψ) ∧ BiGodelProvable Ax p₀ ∅ (ψ.imp φ)
  iseqv :=
    { refl := fun φ ↦ ⟨BiGodelProvable.imp_self hAx ∅ φ, BiGodelProvable.imp_self hAx ∅ φ⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h₁₂ h₂₃ ↦ ⟨BiGodelProvable.imp_trans hAx h₁₂.1 h₂₃.1,
        BiGodelProvable.imp_trans hAx h₂₃.2 h₁₂.2⟩ }

/-- Lindenbaum–Tarski quotient algebra of `BiGodelFormula V` modulo theorems of `Ax`. -/
@[expose] def BiGodelLindenbaum (Ax : BiGodelFormula V → Prop) (p₀ : V)
    (hAx : ∀ {θ}, IsHBAxiom p₀ θ → Ax θ) : Type u :=
  Quotient (biGodelSetoid Ax p₀ hAx)

namespace BiGodelLindenbaum

variable {Ax : BiGodelFormula V → Prop} {p₀ : V} {hAx : ∀ {θ}, IsHBAxiom p₀ θ → Ax θ}

/-- Canonical quotient projection into `BiGodelLindenbaum`. -/
@[expose] def mk (φ : BiGodelFormula V) : BiGodelLindenbaum Ax p₀ hAx :=
  Quotient.mk (biGodelSetoid Ax p₀ hAx) φ

/-- Definitional unfolding of `BiGodelLindenbaum.mk`. -/
lemma mk_def (φ : BiGodelFormula V) :
    (mk φ : BiGodelLindenbaum Ax p₀ hAx) = Quotient.mk (biGodelSetoid Ax p₀ hAx) φ := (rfl)

/-- Countable variable types yield countable Lindenbaum algebras. -/
instance instCountable [Countable V] : Countable (BiGodelLindenbaum Ax p₀ hAx) :=
  Quotient.countable

/-- The Lindenbaum–Tarski quotient `BiGodelLindenbaum` is a `BiheytingAlgebra`. -/
instance instBiheytingAlgebra : BiheytingAlgebra (BiGodelLindenbaum Ax p₀ hAx) where
  le := Quotient.lift₂ (fun φ ψ ↦ BiGodelProvable Ax p₀ ∅ (φ.imp ψ))
    fun _ _ _ _ ⟨hl₁, hr₁⟩ ⟨hl₂, hr₂⟩ ↦ propext
      ⟨fun h ↦ BiGodelProvable.imp_trans hAx hr₁ (BiGodelProvable.imp_trans hAx h hl₂),
       fun h ↦ BiGodelProvable.imp_trans hAx hl₁ (BiGodelProvable.imp_trans hAx h hr₂)⟩
  le_refl x := Quotient.inductionOn x fun φ ↦ BiGodelProvable.imp_self hAx ∅ φ
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ h₁ h₂ ↦
    BiGodelProvable.imp_trans hAx h₁ h₂
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h₁ h₂ ↦ Quotient.sound ⟨h₁, h₂⟩
  sup := Quotient.map₂ BiGodelFormula.or fun _ _ ⟨hl₁, hr₁⟩ _ _ ⟨hl₂, hr₂⟩ ↦
    ⟨BiGodelProvable.or_mono hAx hl₁ hl₂, BiGodelProvable.or_mono hAx hr₁ hr₂⟩
  le_sup_left a b := Quotient.inductionOn₂ a b fun φ ψ ↦ .ax (hAx (.ax2l φ ψ))
  le_sup_right a b := Quotient.inductionOn₂ a b fun φ ψ ↦ .ax (hAx (.ax2r φ ψ))
  sup_le a b c := Quotient.inductionOn₃ a b c fun φ ψ χ h₁ h₂ ↦
    .mp h₂ (.mp h₁ (.ax (hAx (.ax3 φ ψ χ))))
  inf := Quotient.map₂ BiGodelFormula.and fun _ _ ⟨hl₁, hr₁⟩ _ _ ⟨hl₂, hr₂⟩ ↦
    ⟨BiGodelProvable.and_mono hAx hl₁ hl₂, BiGodelProvable.and_mono hAx hr₁ hr₂⟩
  inf_le_left a b := Quotient.inductionOn₂ a b fun φ ψ ↦ .ax (hAx (.ax4l φ ψ))
  inf_le_right a b := Quotient.inductionOn₂ a b fun φ ψ ↦ .ax (hAx (.ax4r φ ψ))
  le_inf a b c := Quotient.inductionOn₃ a b c fun φ ψ χ h₁ h₂ ↦
    BiGodelProvable.and_intro_imp hAx h₁ h₂
  top := mk (BiGodelFormula.topOf p₀)
  le_top a := Quotient.inductionOn a fun φ ↦ BiGodelProvable.imp_top hAx φ
  bot := mk (BiGodelFormula.botOf p₀)
  bot_le a := Quotient.inductionOn a fun φ ↦ BiGodelProvable.bot_imp hAx φ
  himp := Quotient.map₂ BiGodelFormula.imp fun _ _ ⟨hl₁, hr₁⟩ _ _ ⟨hl₂, hr₂⟩ ↦
    ⟨BiGodelProvable.imp_mono hAx hr₁ hl₂, BiGodelProvable.imp_mono hAx hl₁ hr₂⟩
  compl := Quotient.map (BiGodelFormula.negOf p₀) fun _ _ ⟨hl, hr⟩ ↦ by
    simp only [BiGodelFormula.negOf_def]
    exact ⟨BiGodelProvable.imp_mono hAx hr (BiGodelProvable.imp_self hAx ∅ _),
      BiGodelProvable.imp_mono hAx hl (BiGodelProvable.imp_self hAx ∅ _)⟩
  le_himp_iff a b c := Quotient.inductionOn₃ a b c fun φ ψ χ ↦
    ⟨fun h ↦ .mp h (.ax (hAx (.ax6l φ ψ χ))), fun h ↦ .mp h (.ax (hAx (.ax6r φ ψ χ)))⟩
  himp_bot a := Quotient.inductionOn a fun φ ↦ by
    change Quotient.mk (biGodelSetoid Ax p₀ hAx) (φ.imp (BiGodelFormula.botOf p₀)) =
      Quotient.mk (biGodelSetoid Ax p₀ hAx) (BiGodelFormula.negOf p₀ φ)
    rw [BiGodelFormula.negOf_def]
  sdiff := Quotient.map₂ BiGodelFormula.coimp fun _ _ ⟨hl₁, hr₁⟩ _ _ ⟨hl₂, hr₂⟩ ↦
    ⟨BiGodelProvable.coimp_mono hAx hl₁ hr₂, BiGodelProvable.coimp_mono hAx hr₁ hl₂⟩
  hnot := Quotient.map (fun ψ ↦ (BiGodelFormula.topOf p₀).coimp ψ) fun _ _ ⟨hl, hr⟩ ↦
    ⟨BiGodelProvable.coimp_mono hAx (BiGodelProvable.imp_self hAx ∅ _) hr,
     BiGodelProvable.coimp_mono hAx (BiGodelProvable.imp_self hAx ∅ _) hl⟩
  sdiff_le_iff a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦
    BiGodelProvable.coimp_resid_iff hAx
  top_sdiff a := Quotient.inductionOn a fun _ ↦ rfl

/-- Order characterization in `BiGodelLindenbaum`: `[φ] ≤ [ψ] ↔ ∅ ⊢ φ → ψ`. -/
@[simp, grind =]
theorem mk_le_mk_iff {φ ψ : BiGodelFormula V} :
    (mk φ : BiGodelLindenbaum Ax p₀ hAx) ≤ mk ψ ↔ BiGodelProvable Ax p₀ ∅ (φ.imp ψ) :=
  (Iff.rfl)

/-- Equality characterization in `BiGodelLindenbaum`. -/
theorem mk_eq_mk_iff {φ ψ : BiGodelFormula V} :
    (mk φ : BiGodelLindenbaum Ax p₀ hAx) = mk ψ ↔
      BiGodelProvable Ax p₀ ∅ (φ.imp ψ) ∧ BiGodelProvable Ax p₀ ∅ (ψ.imp φ) :=
  Quotient.eq

@[simp, grind =] lemma mk_and (φ ψ : BiGodelFormula V) :
    (mk (φ.and ψ) : BiGodelLindenbaum Ax p₀ hAx) = mk φ ⊓ mk ψ := (rfl)

@[simp, grind =] lemma mk_or (φ ψ : BiGodelFormula V) :
    (mk (φ.or ψ) : BiGodelLindenbaum Ax p₀ hAx) = mk φ ⊔ mk ψ := (rfl)

@[simp, grind =] lemma mk_imp (φ ψ : BiGodelFormula V) :
    (mk (φ.imp ψ) : BiGodelLindenbaum Ax p₀ hAx) = mk φ ⇨ mk ψ := (rfl)

@[simp, grind =] lemma mk_coimp (φ ψ : BiGodelFormula V) :
    (mk (φ.coimp ψ) : BiGodelLindenbaum Ax p₀ hAx) = mk φ \ mk ψ := (rfl)

@[simp, grind =] lemma mk_topOf :
    (mk (BiGodelFormula.topOf p₀) : BiGodelLindenbaum Ax p₀ hAx) = ⊤ := (rfl)

@[simp, grind =] lemma mk_botOf :
    (mk (BiGodelFormula.botOf p₀) : BiGodelLindenbaum Ax p₀ hAx) = ⊥ := (rfl)

@[simp, grind =] lemma mk_negOf (φ : BiGodelFormula V) :
    (mk (BiGodelFormula.negOf p₀ φ) : BiGodelLindenbaum Ax p₀ hAx) = (mk φ)ᶜ := rfl

/-- Canonical valuation evaluates every formula to its quotient class. -/
@[simp]
theorem eval_mk_var (φ : BiGodelFormula V) :
    eval (fun p ↦ (mk (.var p) : BiGodelLindenbaum Ax p₀ hAx)) φ = mk φ := by
  induction φ with
  | var _ => rfl
  | and _ _ ih₁ ih₂ => rw [eval_and, ih₁, ih₂, mk_and]
  | or _ _ ih₁ ih₂ => rw [eval_or, ih₁, ih₂, mk_or]
  | imp _ _ ih₁ ih₂ => rw [eval_imp, ih₁, ih₂, mk_imp]
  | coimp _ _ ih₁ ih₂ => rw [eval_coimp, ih₁, ih₂, mk_coimp]

/-- Theorem characterization in `BiGodelLindenbaum`: `[φ] = ⊤ ↔ ∅ ⊢ φ`. -/
@[simp, grind =]
theorem mk_eq_top_iff {φ : BiGodelFormula V} :
    (mk φ : BiGodelLindenbaum Ax p₀ hAx) = ⊤ ↔ BiGodelProvable Ax p₀ ∅ φ := by
  rw [← top_le_iff, ← mk_topOf, mk_le_mk_iff]
  refine ⟨fun h ↦ .mp (BiGodelProvable.imp_self hAx ∅ (.var p₀)) h, fun h ↦ ?_⟩
  exact .mp h (BiGodelProvable.imp_k hAx ∅ φ (BiGodelFormula.topOf p₀))

end BiGodelLindenbaum

/-- Completeness of $\mathcal{H}\mathsf{HB}$ theorems with respect to validity in all bi-Heyting
algebras. -/
theorem HHBProvable.iff_biheytingValid {p₀ : V} {φ : BiGodelFormula V} :
    HHBProvable p₀ ∅ φ ↔ BiheytingValid φ := by
  refine ⟨fun h L _ e ↦ h.eval_eq_top e, fun hvalid ↦ ?_⟩
  have hL := hvalid (BiGodelLindenbaum (IsHBAxiom p₀) p₀ (fun hax ↦ hax))
    (fun p ↦ BiGodelLindenbaum.mk (.var p))
  rw [BiGodelLindenbaum.eval_mk_var] at hL
  exact (BiGodelLindenbaum.mk_eq_top_iff).mp hL

end Lindenbaum

/-! ### Prime-Filter Chain Representation, Unit-Interval Embedding, and Strong Completeness -/

section Completeness

variable {V : Type u}

/-- Any countable nontrivial bounded linear order embeds strictly monotonically into `unitInterval`
preserving `⊥ ↦ 0` and `⊤ ↦ 1`. -/
theorem exists_strictMono_unitInterval (α : Type*) [LinearOrder α] [BoundedOrder α]
    [Nontrivial α] [Countable α] :
    ∃ f : α → unitInterval, StrictMono f ∧ f ⊥ = 0 ∧ f ⊤ = 1 := by
  classical
  have : Nonempty α := ⟨⊥⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat α
  let u : α → ℝ := fun x ↦ ∑' n : ℕ, if g n < x then (1 / 2 : ℝ) ^ (n + 1) else 0
  have hsum_geom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
    simpa [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)
  have hu_le : ∀ {x y : α}, x ≤ y → ∀ n : ℕ,
      (if g n < x then (1 / 2 : ℝ) ^ (n + 1) else 0) ≤
        if g n < y then (1 / 2 : ℝ) ^ (n + 1) else 0 := fun hxy n ↦ by
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h₁ hxy) h₂
    · positivity
    · exact le_rfl
  have hu_sum : ∀ x : α, Summable (fun n ↦ if g n < x then (1 / 2 : ℝ) ^ (n + 1) else 0) :=
    fun x ↦ Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
      (fun n ↦ by split_ifs <;> first | exact le_rfl | positivity) hsum_geom
  have hu_nonneg : ∀ x : α, 0 ≤ u x := fun x ↦ tsum_nonneg fun n ↦ by split_ifs <;> positivity
  have hu_bot : u ⊥ = 0 := by simp [u]
  have hu_mono : Monotone u := fun x y hxy ↦ Summable.tsum_le_tsum (hu_le hxy) (hu_sum x) (hu_sum y)
  have hu_strict : StrictMono u := by
    intro x y hxy
    obtain ⟨n₀, hn₀⟩ := hg x
    refine Summable.tsum_lt_tsum_of_nonneg (fun n ↦ by split_ifs <;> positivity)
      (hu_le hxy.le) (i := n₀) ?_ (hu_sum y)
    have hnot : ¬ g n₀ < x := by rw [hn₀]; exact lt_irrefl x
    have hlt : g n₀ < y := by rw [hn₀]; exact hxy
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
    positivity
  have hu_top_pos : 0 < u ⊤ := hu_bot ▸ hu_strict bot_lt_top
  let f : α → unitInterval := fun x ↦
    ⟨u x / u ⊤, div_nonneg (hu_nonneg x) hu_top_pos.le,
      div_le_one_of_le₀ (hu_mono le_top) hu_top_pos.le⟩
  refine ⟨f, fun x y hxy ↦ Subtype.coe_lt_coe.mp (div_lt_div_of_pos_right (hu_strict hxy)
    hu_top_pos), Subtype.ext (by simp [f, hu_bot]), Subtype.ext (div_self hu_top_pos.ne')⟩

private lemma exists_prime_filter_separating {L : Type*} [DistribLattice L]
    (F₀ : Order.PFilter L) {a : L} (ha : a ∉ F₀) :
    ∃ F : Order.PFilter L, F.IsPrime ∧ F₀ ≤ F ∧ a ∉ F := by
  have hdisj : Disjoint (F₀ : Set L) (Order.Ideal.principal a : Set L) := by
    rw [Set.disjoint_left]
    exact fun z hzF hzI ↦ ha (F₀.mem_of_le (Order.Ideal.mem_principal.mp hzI) hzF)
  obtain ⟨J, hJprime, hIJ, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hdisj
  let pair := hJprime.toPrimePair
  refine ⟨pair.F, pair.F_isPrime, fun x hx ↦ ?_, fun haP ↦ ?_⟩
  · rw [← SetLike.mem_coe, ← pair.compl_I_eq_F]; exact Set.disjoint_left.mp hFJ hx
  · rw [← SetLike.mem_coe, ← pair.compl_I_eq_F] at haP
    exact haP (hIJ Order.Ideal.mem_principal_self)

private lemma prime_filter_bot_notMem {L : Type*} [DistribLattice L] [OrderBot L]
    (P : Order.PFilter L) [hP : P.IsPrime] : (⊥ : L) ∉ P := by
  let pair := hP.toPrimePair
  have hbot : (⊥ : L) ∈ pair.I := Order.Ideal.bot_mem pair.I
  rw [← SetLike.mem_coe, ← pair.compl_F_eq_I] at hbot
  exact hbot

private lemma prime_filter_sup_mem_iff {L : Type*} [DistribLattice L]
    (P : Order.PFilter L) [hP : P.IsPrime] {a b : L} :
    a ⊔ b ∈ P ↔ a ∈ P ∨ b ∈ P := by
  refine ⟨fun hab ↦ ?_, fun h ↦ h.elim (P.mem_of_le le_sup_left) (P.mem_of_le le_sup_right)⟩
  by_contra hcon
  push Not at hcon
  let pair := hP.toPrimePair
  have habI : a ⊔ b ∈ pair.I := pair.I.sup_mem
    (by rw [← SetLike.mem_coe, ← pair.compl_F_eq_I]; exact hcon.1)
    (by rw [← SetLike.mem_coe, ← pair.compl_F_eq_I]; exact hcon.2)
  rw [← SetLike.mem_coe, ← pair.compl_F_eq_I] at habI
  exact habI hab

private lemma exists_prime_filter_himp {L : Type*} [BiheytingAlgebra L]
    (P : Order.PFilter L) (a b : L) (hab : a ⇨ b ∉ P) :
    ∃ Q : Order.PFilter L, Q.IsPrime ∧ P ≤ Q ∧ a ∈ Q ∧ b ∉ Q := by
  let Fset : Set L := { z : L | ∃ p ∈ P, p ⊓ a ≤ z }
  have hF : Order.IsPFilter Fset := Order.IsPFilter.of_def ⟨a, ⊤, P.top_mem, by simp⟩
    (fun x ⟨p₁, hp₁, hx⟩ y ⟨p₂, hp₂, hy⟩ ↦
      ⟨x ⊓ y, ⟨p₁ ⊓ p₂, P.inf_mem hp₁ hp₂,
        (by ac_rfl : (p₁ ⊓ p₂) ⊓ a = (p₁ ⊓ a) ⊓ (p₂ ⊓ a)).trans_le (inf_le_inf hx hy)⟩,
        inf_le_left, inf_le_right⟩)
    (fun hxy ⟨p, hp, hpx⟩ ↦ ⟨p, hp, hpx.trans hxy⟩)
  let F := hF.toPFilter
  have hdisj : Disjoint (F : Set L) (Order.Ideal.principal b : Set L) := by
    rw [Set.disjoint_left]
    intro z ⟨p, hpP, hpaz⟩ hzb
    exact hab (P.mem_of_le (le_himp_iff.mpr (hpaz.trans (Order.Ideal.mem_principal.mp hzb))) hpP)
  obtain ⟨J, hJprime, hIJ, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hdisj
  let pair := hJprime.toPrimePair
  refine ⟨pair.F, pair.F_isPrime, fun p hpP ↦ ?_, ?_, ?_⟩
  · rw [← SetLike.mem_coe, ← pair.compl_I_eq_F]
    exact Set.disjoint_left.mp hFJ ⟨p, hpP, inf_le_left⟩
  · rw [← SetLike.mem_coe, ← pair.compl_I_eq_F]
    exact Set.disjoint_left.mp hFJ ⟨⊤, P.top_mem, by simp⟩
  · intro hbQ
    rw [← SetLike.mem_coe, ← pair.compl_I_eq_F] at hbQ
    exact hbQ (hIJ Order.Ideal.mem_principal_self)

private lemma exists_prime_filter_sdiff {L : Type*} [BiheytingAlgebra L]
    (P : Order.PFilter L) [hP : P.IsPrime] (a b : L) (hab : a \ b ∈ P) :
    ∃ Q : Order.PFilter L, Q.IsPrime ∧ Q ≤ P ∧ a ∈ Q ∧ b ∉ Q := by
  let Iset : Set L := { z : L | ∃ q ∉ P, z ≤ q ⊔ b }
  have hbotP : (⊥ : L) ∉ P := prime_filter_bot_notMem P
  let I₀ : Order.Ideal L :=
    { carrier := Iset
      lower' := fun _ _ hxy ⟨q, hq, hqy⟩ ↦ ⟨q, hq, hxy.trans hqy⟩
      nonempty' := ⟨b, ⊥, hbotP, le_sup_right⟩
      directed' := fun x ⟨q₁, hq₁, hx⟩ y ⟨q₂, hq₂, hy⟩ ↦
        ⟨x ⊔ y, ⟨q₁ ⊔ q₂, fun hmem ↦ ((prime_filter_sup_mem_iff P).mp hmem).elim hq₁ hq₂,
          (sup_le_sup hx hy).trans_eq (by ac_rfl)⟩, le_sup_left, le_sup_right⟩ }
  have hdisj : Disjoint (Order.PFilter.principal a : Set L) (I₀ : Set L) := by
    rw [Set.disjoint_left]
    intro z hza ⟨q, hqP, hzq⟩
    have haqb : a ≤ b ⊔ q :=
      ((Order.PFilter.mem_principal.mp hza).trans hzq).trans_eq (sup_comm q b)
    exact hqP (P.mem_of_le (sdiff_le_iff.mpr haqb) hab)
  obtain ⟨J, hJprime, hIJ, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hdisj
  let pair := hJprime.toPrimePair
  refine ⟨pair.F, pair.F_isPrime, fun x hxQ ↦ ?_, ?_, ?_⟩
  · by_contra hxP
    rw [← SetLike.mem_coe, ← pair.compl_I_eq_F] at hxQ
    exact hxQ (hIJ ⟨x, hxP, le_sup_left⟩)
  · rw [← SetLike.mem_coe, ← pair.compl_I_eq_F]
    exact Set.disjoint_left.mp hFJ (Order.PFilter.mem_principal.mpr le_rfl)
  · intro hbQ
    rw [← SetLike.mem_coe, ← pair.compl_I_eq_F] at hbQ
    exact hbQ (hIJ ⟨⊥, hbotP, le_sup_right⟩)

private lemma prime_filter_linear_above {L : Type*} [BiheytingAlgebra L]
    (hprel1 : ∀ a b : L, (a ⇨ b) ⊔ (b ⇨ a) = ⊤)
    (F P Q : Order.PFilter L) [hF : F.IsPrime] (hFP : F ≤ P) (hFQ : F ≤ Q) :
    P ≤ Q ∨ Q ≤ P := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, haP, haQ⟩ := Set.not_subset.mp hcon.1
  obtain ⟨b, hbQ, hbP⟩ := Set.not_subset.mp hcon.2
  have habF : a ⇨ b ∉ F := fun hm ↦ hbP (P.mem_of_le himp_inf_le (P.inf_mem (hFP hm) haP))
  have hbaF : b ⇨ a ∉ F := fun hm ↦ haQ (Q.mem_of_le himp_inf_le (Q.inf_mem (hFQ hm) hbQ))
  have hsup : (a ⇨ b) ⊔ (b ⇨ a) ∉ F := by
    rw [prime_filter_sup_mem_iff]; exact fun h ↦ h.elim habF hbaF
  rw [hprel1 a b] at hsup
  exact hsup F.top_mem

private lemma prime_filter_linear_below {L : Type*} [BiheytingAlgebra L]
    (hprel2 : ∀ a b : L, (a \ b) ⊓ (b \ a) = ⊥)
    (F P Q : Order.PFilter L) [hF : F.IsPrime] [hP : P.IsPrime] [hQ : Q.IsPrime]
    (hPF : P ≤ F) (hQF : Q ≤ F) : P ≤ Q ∨ Q ≤ P := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, haP, haQ⟩ := Set.not_subset.mp hcon.1
  obtain ⟨b, hbQ, hbP⟩ := Set.not_subset.mp hcon.2
  have habP : a \ b ∈ P :=
    ((prime_filter_sup_mem_iff P).mp (P.mem_of_le (sdiff_le_iff.mp le_rfl) haP)).resolve_left hbP
  have hbaQ : b \ a ∈ Q :=
    ((prime_filter_sup_mem_iff Q).mp (Q.mem_of_le (sdiff_le_iff.mp le_rfl) hbQ)).resolve_left haQ
  have hinfF : (a \ b) ⊓ (b \ a) ∈ F := F.inf_mem (hPF habP) (hQF hbaQ)
  rw [hprel2 a b] at hinfF
  exact prime_filter_bot_notMem F hinfF

/-- Strong completeness and semantic compactness for $\mathcal{H}\mathsf{biG}$ over any
countable variable type `V : Type u`. -/
theorem HbiGProvable.iff_entails [Countable V] {p₀ : V} {Γ : Set (BiGodelFormula V)}
    {φ : BiGodelFormula V} :
    HbiGProvable p₀ Γ φ ↔ Entails Γ φ := by
  classical
  refine ⟨fun h ↦ h.entails, fun hentails ↦ ?_⟩
  by_contra hnot
  let L := BiGodelLindenbaum (IsBiGAxiom p₀) p₀ (fun hax ↦ .hb hax)
  let hprel1 : ∀ a b : L, (a ⇨ b) ⊔ (b ⇨ a) = ⊤ := fun a b ↦
    Quotient.inductionOn₂ a b fun ψ₁ ψ₂ ↦ by
      rw [← BiGodelLindenbaum.mk_def, ← BiGodelLindenbaum.mk_def,
        ← BiGodelLindenbaum.mk_imp, ← BiGodelLindenbaum.mk_imp,
        ← BiGodelLindenbaum.mk_or, BiGodelLindenbaum.mk_eq_top_iff]
      exact .ax (.prel1 ψ₁ ψ₂)
  let hprel2 : ∀ a b : L, (a \ b) ⊓ (b \ a) = ⊥ := fun a b ↦
    Quotient.inductionOn₂ a b fun ψ₁ ψ₂ ↦ by
      rw [← BiGodelLindenbaum.mk_def, ← BiGodelLindenbaum.mk_def,
        ← BiGodelLindenbaum.mk_coimp, ← BiGodelLindenbaum.mk_coimp, ← BiGodelLindenbaum.mk_and]
      have hneg : (BiGodelLindenbaum.mk ((ψ₁.coimp ψ₂).and (ψ₂.coimp ψ₁)) : L)ᶜ = ⊤ := by
        rw [← BiGodelLindenbaum.mk_negOf, BiGodelLindenbaum.mk_eq_top_iff]
        exact .ax (.prel2 ψ₁ ψ₂)
      have htop : (⊤ : L) ≤ (BiGodelLindenbaum.mk ((ψ₁.coimp ψ₂).and (ψ₂.coimp ψ₁)) : L)ᶜ :=
        hneg.symm.le
      rw [le_compl_iff_disjoint_left, disjoint_iff_inf_le, inf_top_eq] at htop
      exact le_bot_iff.mp htop
  let F₀Set : Set L := { x : L | ∃ ψ : BiGodelFormula V, x = BiGodelLindenbaum.mk ψ ∧
    HbiGProvable p₀ Γ ψ }
  have hF₀ : Order.IsPFilter F₀Set := Order.IsPFilter.of_def
    ⟨⊤, BiGodelFormula.topOf p₀, BiGodelLindenbaum.mk_topOf.symm,
      BiGodelProvable.imp_self (fun hax ↦ .hb hax) Γ _⟩
    (fun x hx y hy ↦ by
      rcases hx with ⟨ψ₁, rfl, h₁⟩
      rcases hy with ⟨ψ₂, rfl, h₂⟩
      exact ⟨_, ⟨ψ₁.and ψ₂, (BiGodelLindenbaum.mk_and ψ₁ ψ₂).symm,
        BiGodelProvable.and_intro (fun hax ↦ .hb hax) h₁ h₂⟩, inf_le_left, inf_le_right⟩)
    (fun {x y} hxy ⟨ψ₁, hx, h₁⟩ ↦ by
      rcases Quotient.exists_rep y with ⟨ψ₂, hy⟩
      have hle : (BiGodelLindenbaum.mk ψ₁ : L) ≤ BiGodelLindenbaum.mk ψ₂ := by
        simpa [hx, hy, BiGodelLindenbaum.mk_def] using hxy
      exact ⟨ψ₂, hy.symm, .mp h₁ (((BiGodelLindenbaum.mk_le_mk_iff).mp hle).mono
        (Set.empty_subset _))⟩)
  let F₀ := hF₀.toPFilter
  have hφF₀ : (BiGodelLindenbaum.mk φ : L) ∉ F₀ := by
    rintro ⟨ψ, hEq, hΓψ⟩
    exact hnot (.mp hΓψ (((BiGodelLindenbaum.mk_le_mk_iff).mp hEq.symm.le).mono
      (Set.empty_subset _)))
  obtain ⟨F, hFprime, hF₀F, hφF⟩ := exists_prime_filter_separating F₀ hφF₀
  let _ : F.IsPrime := hFprime
  let ChainNode := { P : Order.PFilter L // P.IsPrime ∧ (P ≤ F ∨ F ≤ P) }
  let _ : PartialOrder ChainNode := Subtype.partialOrder _
  have hChainTotal : ∀ P Q : ChainNode, P ≤ Q ∨ Q ≤ P := fun ⟨P, hP, hPF⟩ ⟨Q, hQ, hQF⟩ ↦ by
    let _ := hP; let _ := hQ
    rcases hPF with hPF | hFP <;> rcases hQF with hQF | hFQ
    · exact prime_filter_linear_below hprel2 F P Q hPF hQF
    · exact Or.inl (show P ≤ Q from le_trans hPF hFQ)
    · exact Or.inr (show Q ≤ P from le_trans hQF hFP)
    · exact prime_filter_linear_above hprel1 F P Q hFP hFQ
  let _ : LinearOrder ChainNode :=
    { toPartialOrder := Subtype.partialOrder _
      le_total := hChainTotal
      toDecidableLE := Classical.decRel _ }
  let truthSet (a : L) : Set ChainNode := { P : ChainNode | a ∈ P.1 }
  have htruth_upper : ∀ a : L, IsUpperSet (truthSet a) := fun a P Q hPQ ha ↦ hPQ ha
  have htruth_himp : ∀ a b : L,
      truthSet (a ⇨ b) = if truthSet a ⊆ truthSet b then Set.univ else truthSet b := by
    intro a b; split_ifs with hsub
    · ext P; simp only [truthSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; by_contra hnotmem
      obtain ⟨Q, hQprime, hPQ, haQ, hbQ⟩ := exists_prime_filter_himp P.1 a b hnotmem
      have hQF : Q ≤ F ∨ F ≤ Q := P.2.2.elim
        (fun hPF ↦ let _ := P.2.1; let _ := hQprime
          prime_filter_linear_above hprel1 P.1 Q F hPQ hPF)
        (fun hFP ↦ Or.inr (le_trans hFP hPQ))
      exact hbQ (hsub (show (⟨Q, hQprime, hQF⟩ : ChainNode) ∈ truthSet a from haQ))
    · ext P; simp only [truthSet, Set.mem_ofPred_eq]
      refine ⟨fun habP ↦ ?_, fun hbP ↦ ?_⟩
      · obtain ⟨R, haR, hbR⟩ := Set.not_subset.mp hsub; by_contra hbP
        rcases le_total P R with hPR | hRP
        · exact hbR (R.1.mem_of_le himp_inf_le (R.1.inf_mem (hPR habP) haR))
        · exact hbP (P.1.mem_of_le himp_inf_le (P.1.inf_mem habP (hRP haR)))
      · by_contra hnotmem
        obtain ⟨Q, _, hPQ, _, hbQ⟩ := exists_prime_filter_himp P.1 a b hnotmem
        exact hbQ (hPQ hbP)
  have htruth_sdiff : ∀ a b : L,
      truthSet (a \ b) = if truthSet a ⊆ truthSet b then ∅ else truthSet a := by
    intro a b; split_ifs with hsub
    · ext P; simp only [truthSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hmem; let _ := P.2.1
      obtain ⟨Q, hQprime, hQP, haQ, hbQ⟩ := exists_prime_filter_sdiff P.1 a b hmem
      have hQF : Q ≤ F ∨ F ≤ Q := P.2.2.elim (fun hPF ↦ Or.inl (le_trans hQP hPF))
        (fun hFP ↦ let _ := P.2.1; let _ := hQprime
          prime_filter_linear_below hprel2 P.1 Q F hQP hFP)
      exact hbQ (hsub (show (⟨Q, hQprime, hQF⟩ : ChainNode) ∈ truthSet a from haQ))
    · ext P; simp only [truthSet, Set.mem_ofPred_eq]
      refine ⟨fun hmem ↦ ?_, fun haP ↦ ?_⟩
      · let _ := P.2.1; obtain ⟨Q, _, hQP, haQ, _⟩ := exists_prime_filter_sdiff P.1 a b hmem
        exact hQP haQ
      · obtain ⟨R, haR, hbR⟩ := Set.not_subset.mp hsub; let _ := P.2.1
        rcases le_total R P with hRP | hPR
        · let _ := R.2.1
          exact hRP (((prime_filter_sup_mem_iff R.1).mp
            (R.1.mem_of_le (sdiff_le_iff.mp le_rfl) haR)).resolve_left hbR)
        · exact ((prime_filter_sup_mem_iff P.1).mp
            (P.1.mem_of_le (sdiff_le_iff.mp le_rfl) haP)).resolve_left (fun hbP ↦ hbR (hPR hbP))
  let Fnode : ChainNode := ⟨F, hFprime, Or.inl le_rfl⟩
  let ChainVal := { U : Set ChainNode //
    IsUpperSet U ∧ (U = ∅ ∨ U = Set.univ ∨ U = Set.Ici Fnode ∨ ∃ a : L, U = truthSet a) }
  let _ : PartialOrder ChainVal := Subtype.partialOrder _
  have hValTotal : ∀ U W : ChainVal, U ≤ W ∨ W ≤ U := fun U W ↦ by
    by_cases hUW : (U : Set ChainNode) ⊆ W
    · exact Or.inl hUW
    · obtain ⟨x, hxU, hxW⟩ := Set.not_subset.mp hUW
      exact Or.inr fun y hyW ↦ (le_total x y).elim (fun h ↦ U.2.1 h hxU)
        (fun h ↦ absurd (W.2.1 h hyW) hxW)
  let _ : LinearOrder ChainVal :=
    { toPartialOrder := Subtype.partialOrder _
      le_total := hValTotal
      toDecidableLE := Classical.decRel _ }
  let _ : BoundedOrder ChainVal :=
    { top := ⟨Set.univ, isUpperSet_univ, Or.inr (Or.inl rfl)⟩
      le_top := fun _ _ _ ↦ Set.mem_univ _
      bot := ⟨∅, isUpperSet_empty, Or.inl rfl⟩
      bot_le := fun _ _ h ↦ absurd h (Set.notMem_empty _) }
  have hValNontrivial : Nontrivial ChainVal :=
    ⟨⟨⊤, ⊥, fun h ↦ absurd (h ▸ Set.mem_univ Fnode : Fnode ∈ (⊥ : ChainVal).1)
      (Set.notMem_empty _)⟩⟩
  have hValCountable : Countable ChainVal := by
    let g : Option (Option (Option L)) → ChainVal
      | none => ⊥
      | some none => ⊤
      | some (some none) => ⟨Set.Ici Fnode, IsUpperSet.Ici Fnode, Or.inr (Or.inr (Or.inl rfl))⟩
      | some (some (some a)) => ⟨truthSet a, htruth_upper a, Or.inr (Or.inr (Or.inr ⟨a, rfl⟩))⟩
    refine Function.Surjective.countable (f := g) fun U ↦ ?_
    rcases U.2.2 with hbot | htop | hF | ⟨a, ha⟩
    · exact ⟨none, Subtype.ext hbot.symm⟩
    · exact ⟨some none, Subtype.ext htop.symm⟩
    · exact ⟨some (some none), Subtype.ext hF.symm⟩
    · exact ⟨some (some (some a)), Subtype.ext ha.symm⟩
  obtain ⟨f, hf, hfbot, hftop⟩ := exists_strictMono_unitInterval ChainVal
  let fHom := biheytingHomOfStrictMono f hf hfbot hftop
  let valMap : L → ChainVal :=
    fun a ↦ ⟨truthSet a, htruth_upper a, Or.inr (Or.inr (Or.inr ⟨a, rfl⟩))⟩
  let valHom : @BiheytingHom L ChainVal _ (LinearOrder.toBiheytingAlgebra ChainVal) :=
    let _ := LinearOrder.toBiheytingAlgebra ChainVal
    { toFun := valMap
      map_sup' := fun a b ↦ Subtype.ext <| by
        have hmax : ((valMap a ⊔ valMap b : ChainVal) : Set ChainNode) =
            truthSet a ∪ truthSet b := by
          rcases hValTotal (valMap a) (valMap b) with h | h
          · rw [sup_eq_right.mpr h, Set.union_eq_right.mpr h]
          · rw [sup_eq_left.mpr h, Set.union_eq_left.mpr h]
        rw [hmax]; ext P; let _ := P.2.1; exact prime_filter_sup_mem_iff P.1
      map_inf' := fun a b ↦ Subtype.ext <| by
        have hmin : ((valMap a ⊓ valMap b : ChainVal) : Set ChainNode) =
            truthSet a ∩ truthSet b := by
          rcases hValTotal (valMap a) (valMap b) with h | h
          · rw [inf_eq_left.mpr h, Set.inter_eq_left.mpr h]
          · rw [inf_eq_right.mpr h, Set.inter_eq_right.mpr h]
        rw [hmin]; ext P; exact P.1.inf_mem_iff
      map_himp' := fun a b ↦ Subtype.ext <| by
        change truthSet (a ⇨ b) = ((valMap a ⇨ valMap b : ChainVal) : Set ChainNode)
        rw [htruth_himp a b, linear_himp_eq_ite]
        by_cases hsub : truthSet a ⊆ truthSet b
        · have hle : valMap a ≤ valMap b := hsub
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hsub h,
            ite_eq_left_iff.mpr fun h ↦ absurd hle h]; rfl
        · have hnle : ¬ valMap a ≤ valMap b := hsub
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsub,
            ite_eq_right_iff.mpr fun h ↦ absurd h hnle]
      map_sdiff' := fun a b ↦ Subtype.ext <| by
        change truthSet (a \ b) = ((valMap a \ valMap b : ChainVal) : Set ChainNode)
        rw [htruth_sdiff a b, linear_sdiff_eq_ite]
        by_cases hsub : truthSet a ⊆ truthSet b
        · have hle : valMap a ≤ valMap b := hsub
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hsub h,
            ite_eq_left_iff.mpr fun h ↦ absurd hle h]; rfl
        · have hnle : ¬ valMap a ≤ valMap b := hsub
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsub,
            ite_eq_right_iff.mpr fun h ↦ absurd h hnle] }
  let e : V → unitInterval := fun p ↦ fHom (valHom (BiGodelLindenbaum.mk (.var p)))
  have he_eq : ∀ ψ : BiGodelFormula V, evalUnit e ψ = f (valMap (BiGodelLindenbaum.mk ψ)) := by
    intro ψ; rw [evalUnit_def, ← BiGodelLindenbaum.eval_mk_var ψ]
    let _ := LinearOrder.toBiheytingAlgebra ChainVal
    let _ := LinearOrder.toBiheytingAlgebra unitInterval
    have h₁ := map_eval valHom (fun p ↦ (BiGodelLindenbaum.mk (.var p) : L)) ψ
    have h₂ := map_eval fHom (fun p ↦ valHom (BiGodelLindenbaum.mk (.var p))) ψ
    rw [← h₁] at h₂; exact h₂.symm
  let c₀ : ChainVal := ⟨Set.Ici Fnode, IsUpperSet.Ici Fnode, Or.inr (Or.inr (Or.inl rfl))⟩
  have hα_lt : valMap (BiGodelLindenbaum.mk φ) < c₀ := by
    refine lt_of_le_not_ge (fun Q hQ ↦ ?_) (fun hle ↦ hφF (hle (Set.mem_Ici.mpr le_rfl)))
    rcases Q.2.2 with hQF | hFQ
    · exact absurd (hQF hQ) hφF
    · exact hFQ
  have hΓ_ge : ∀ γ ∈ Γ, c₀ ≤ valMap (BiGodelLindenbaum.mk γ) := fun γ hγ _ hFQ ↦
    hFQ (hF₀F ⟨γ, rfl, .hyp hγ⟩)
  have hinf_ge : f c₀ ≤ unitInf (evalUnit e '' Γ) := by
    rw [le_unitInf_iff]
    rintro _ ⟨γ, hγ, rfl⟩
    rw [he_eq γ]
    exact hf.monotone (hΓ_ge γ hγ)
  exact not_le_of_gt (lt_of_lt_of_le (hf hα_lt) hinf_ge) (he_eq φ ▸ hentails e)

/-- Validity completeness of $\mathcal{H}\mathsf{biG}$ over any countable variable type `V`. -/
theorem HbiGProvable.iff_valid [Countable V] {p₀ : V} {φ : BiGodelFormula V} :
    HbiGProvable p₀ ∅ φ ↔ Valid φ :=
  HbiGProvable.iff_entails.trans entails_empty_iff_valid

/-- Semantic compactness of bi-Gödel entailment over any countable variable type `V`. -/
theorem Entails.iff_exists_finset_subset [Countable V] {Γ : Set (BiGodelFormula V)}
    {φ : BiGodelFormula V} (hne : Nonempty V) :
    Entails Γ φ ↔
      ∃ Δ : Finset (BiGodelFormula V), (Δ : Set (BiGodelFormula V)) ⊆ Γ ∧ Entails Δ φ := by
  obtain ⟨p₀⟩ := hne
  rw [← HbiGProvable.iff_entails (p₀ := p₀), HbiGProvable.iff_exists_finset_subset]
  simp_rw [HbiGProvable.iff_entails (p₀ := p₀)]

/-- Consistency of $\mathcal{H}\mathsf{biG}$: `⊥_G` is unprovable from `∅`. -/
theorem not_hbiGProvable_empty_botOf (p₀ : V) :
    ¬ HbiGProvable p₀ ∅ (BiGodelFormula.botOf p₀) := by
  intro h
  have hval := h.valid (fun _ ↦ (0 : unitInterval))
  simp at hval

/-- Consistency of $\mathcal{H}\mathsf{HB}$: `⊥_G` is unprovable from `∅`. -/
theorem not_hhbProvable_empty_botOf (p₀ : V) :
    ¬ HHBProvable p₀ ∅ (BiGodelFormula.botOf p₀) :=
  fun h ↦ not_hbiGProvable_empty_botOf p₀ h.toHbiG

end Completeness

end BiGodelLogic
