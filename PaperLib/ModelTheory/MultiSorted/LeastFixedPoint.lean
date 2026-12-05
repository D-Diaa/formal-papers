module

public import PaperLib.ModelTheory.MultiSorted.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.FixedPoints
import Mathlib.Logic.Relation

/-!
# Multi-Sorted First-Order Logic with Least Fixed Points

Develops multi-sorted first-order logic with least fixed-point operators
($\mathrm{FO}(\mathrm{LFP})$) over an arbitrary sort type `S : Type w`, allowing empty sort
carriers throughout. Second-order relation variables of finite arity profile `δ : List S` are
tracked in dual positive and negative contexts `(Ξpos, Ξneg)` swapped by negation, guaranteeing
syntactic positivity of every `lfp` binder. Semantics combines Tarski satisfaction with
Knaster--Tarski least fixed points `OrderHom.lfp`, together with variable renaming, conservative
first-order embedding, language morphism and sublanguage preservation, structure isomorphism
invariance, finite Kleene stage stabilization and computable Boolean model checking, and
transitive closure definability under standard Lean axioms.

## Main declarations

- `FirstOrder.MSLanguage.BVar.append`, `FirstOrder.MSLanguage.BVar.liftVarMapAppend`,
  `FirstOrder.MSLanguage.RelTuple`: tuple bound-variable concatenation, variable-map lifting, and
  sorted tuple spaces with `DecidableEq` and `Fintype` instances on finite structures.
- `FirstOrder.MSLanguage.MSLFPFormula`, `FirstOrder.MSLanguage.MSLFPBoundedFormula`,
  `FirstOrder.MSLanguage.MSLFPClosedFormula`, `FirstOrder.MSLanguage.MSLFPSentence`:
  polarity-tracked multi-sorted $\mathrm{FO}(\mathrm{LFP})$ formulas and closed-relation fragments.
- `FirstOrder.MSLanguage.MSLFPFormula.Realize`, `FirstOrder.MSLanguage.MSLFPFormula.lfpOperator`,
  `FirstOrder.MSLanguage.MSLFPFormula.Realize.mono_anti`,
  `FirstOrder.MSLanguage.MSLFPFormula.realize_lfp`,
  `FirstOrder.MSLanguage.MSLFPFormula.mem_lfp_lfpOperator_iff`: Tarski--Knaster--Tarski semantics,
  polarity monotonicity, monotone stage operators, and fixed-point unfolding.
- `FirstOrder.MSLanguage.MSLFPFormula.mapVars`, `FirstOrder.MSLanguage.MSBoundedFormula.toLFP`,
  `FirstOrder.MSLanguage.LHom.onLFPFormula`,
  `FirstOrder.MSLanguage.Sublanguage.realize_onLFPBoundedFormula`,
  `FirstOrder.MSLanguage.Equiv.realize_lfpBoundedFormula`: variable renaming, first-order
  embedding, language morphisms, sublanguage reducts, and isomorphism invariance.
- `FirstOrder.MSLanguage.lfp_eq_iterate_card`, `FirstOrder.MSLanguage.MSLFPFormula.evalBool`,
  `FirstOrder.MSLanguage.MSLFPFormula.evalBool_eq_true_iff`,
  `FirstOrder.MSLanguage.MSLFPBoundedFormula.decidableRealize`,
  `FirstOrder.MSLanguage.MSLFPSentence.decidableRealize`,
  `FirstOrder.MSLanguage.tcFormula`, `FirstOrder.MSLanguage.realize_tcFormula_iff`: finite Kleene
  stabilization, computable evaluation on finite structures, and transitive closure definability.

## Source correspondence

- Literature: Neil Immerman, *Descriptive Complexity* (Springer, 1999), Chapter 4;
  Heinz-Dieter Ebbinghaus and Jörg Flum, *Finite Model Theory* (Springer, 1995), Chapter 8.
- Definition `\label{def:ms-lfp-bvar-tuples}`: `FirstOrder.MSLanguage.BVar.append`,
  `FirstOrder.MSLanguage.BVar.liftVarMapAppend`, `FirstOrder.MSLanguage.RelTuple`,
  `FirstOrder.MSLanguage.relTupleNilEquiv`, `FirstOrder.MSLanguage.relTupleConsEquiv`,
  `FirstOrder.MSLanguage.instDecidableEqRelTuple`, `FirstOrder.MSLanguage.instFintypeRelTuple`
- Definition `\label{def:ms-lfp-syntax}`: `FirstOrder.MSLanguage.MSLFPFormula`,
  `FirstOrder.MSLanguage.MSLFPFormula.verum`, `FirstOrder.MSLanguage.MSLFPFormula.imp`,
  `FirstOrder.MSLanguage.MSLFPFormula.alls`, `FirstOrder.MSLanguage.MSLFPFormula.exs`,
  `FirstOrder.MSLanguage.MSLFPBoundedFormula`, `FirstOrder.MSLanguage.MSLFPBoundedFormula.iff`,
  `FirstOrder.MSLanguage.MSLFPClosedFormula`, `FirstOrder.MSLanguage.MSLFPSentence`
- Definition `\label{def:ms-lfp-semantics}`: `FirstOrder.MSLanguage.MSLFPFormula.Realize`,
  `FirstOrder.MSLanguage.MSLFPBoundedFormula.Realize`,
  `FirstOrder.MSLanguage.MSLFPClosedFormula.Realize`, `FirstOrder.MSLanguage.MSLFPSentence.Realize`
- Theorem `\label{thm:ms-lfp-monotonicity}`:
  `FirstOrder.MSLanguage.MSLFPFormula.Realize.mono_anti`,
  `FirstOrder.MSLanguage.MSLFPFormula.lfpOperator`,
  `FirstOrder.MSLanguage.MSLFPFormula.realize_lfp`,
  `FirstOrder.MSLanguage.MSLFPFormula.mem_lfp_lfpOperator_iff`,
  `FirstOrder.MSLanguage.MSLFPFormula.lfp_lfpOperator_le`
- Proposition `\label{prop:ms-lfp-renaming-fo}`: `FirstOrder.MSLanguage.MSLFPFormula.mapVars`,
  `FirstOrder.MSLanguage.MSLFPFormula.relabelFree`,
  `FirstOrder.MSLanguage.MSLFPFormula.renameBound`,
  `FirstOrder.MSLanguage.MSLFPFormula.realize_mapVars`,
  `FirstOrder.MSLanguage.MSLFPBoundedFormula.realize_mapVars`,
  `FirstOrder.MSLanguage.MSLFPBoundedFormula.realize_relabelFree`,
  `FirstOrder.MSLanguage.MSLFPBoundedFormula.realize_renameBound`,
  `FirstOrder.MSLanguage.MSBoundedFormula.toLFP`,
  `FirstOrder.MSLanguage.MSBoundedFormula.realize_toLFP`,
  `FirstOrder.MSLanguage.MSSentence.toLFP`, `FirstOrder.MSLanguage.MSSentence.realize_toLFP`
- Theorem `\label{thm:ms-lfp-morphism}`: `FirstOrder.MSLanguage.LHom.onLFPFormula`,
  `FirstOrder.MSLanguage.LHom.onLFPBoundedFormula`, `FirstOrder.MSLanguage.LHom.onLFPSentence`,
  `FirstOrder.MSLanguage.LHom.realize_onLFPFormula`,
  `FirstOrder.MSLanguage.LHom.realize_onLFPBoundedFormula`,
  `FirstOrder.MSLanguage.Sublanguage.realize_onLFPBoundedFormula`,
  `FirstOrder.MSLanguage.Equiv.relTupleEquiv`, `FirstOrder.MSLanguage.Equiv.realize_lfpFormula`,
  `FirstOrder.MSLanguage.Equiv.realize_lfpBoundedFormula`,
  `FirstOrder.MSLanguage.Equiv.realize_lfpSentence`
- Theorem `\label{thm:ms-lfp-kleene-stabilization}`: `FirstOrder.MSLanguage.lfp_eq_iterate_card`
- Theorem `\label{thm:ms-lfp-finite-decidable}`: `FirstOrder.MSLanguage.MSLFPFormula.evalBool`,
  `FirstOrder.MSLanguage.MSLFPFormula.evalBool_eq_true_iff`,
  `FirstOrder.MSLanguage.MSLFPBoundedFormula.decidableRealize`,
  `FirstOrder.MSLanguage.MSLFPSentence.decidableRealize`
- Proposition `\label{prop:ms-lfp-transitive-closure}`: `FirstOrder.MSLanguage.tcFormula`,
  `FirstOrder.MSLanguage.realize_tcFormula_iff`
-/

public section

universe u v u' v' u'' v'' w w₁ w₂ z z'

namespace FirstOrder

namespace MSLanguage

open scoped FirstOrder.MSLanguage

section TuplesAndSyntax

variable {S : Type w}

namespace BVar

/-- Concatenates bound-variable assignments `tup` on `δ` and `xs` on `Γ` onto `δ ++ Γ`. -/
def append {M : S → Sort*} : ∀ {δ Γ : List S},
    (∀ ⦃s⦄, BVar δ s → M s) → (∀ ⦃s⦄, BVar Γ s → M s) → ∀ ⦃s⦄, BVar (δ ++ Γ) s → M s
  | [], _, _, xs, _, v => xs v
  | _ :: _, _, tup, _, _, .zero => tup .zero
  | _ :: _, _, tup, xs, _, .succ v => append (fun ⦃_⦄ w ↦ tup (.succ w)) xs v

@[simp, grind =] lemma append_nil_left {M : S → Sort*} {Γ : List S}
    (tup : ∀ ⦃s⦄, BVar [] s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    append tup xs = xs := by rfl

@[simp, grind =] lemma append_cons_left {M : S → Sort*} {s₀ : S} {δ Γ : List S}
    (a : M s₀) (tup : ∀ ⦃s⦄, BVar δ s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    append (cons a tup) xs = cons a (append tup xs) := by funext s v; cases v <;> rfl

private lemma eq_cons_head_tail {M : S → Sort*} {s₀ : S} {δ : List S}
    (tup : ∀ ⦃s⦄, BVar (s₀ :: δ) s → M s) :
    tup = cons (tup .zero) (fun ⦃_⦄ w ↦ tup (.succ w)) := by funext s v; cases v <;> rfl

/-- Post-composing `BVar.append tup xs` with a sort-wise map `f` distributes across `append`. -/
lemma comp_append {M : S → Type*} {N : S → Type*} (f : ∀ s, M s → N s) {δ Γ : List S}
    (tup : ∀ ⦃s⦄, BVar δ s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    (fun ⦃s⦄ (v : BVar (δ ++ Γ) s) ↦ f s (append tup xs v)) =
      append (fun ⦃s⦄ v ↦ f s (tup v)) (fun ⦃s⦄ v ↦ f s (xs v)) := by
  induction δ with
  | nil => rfl
  | cons _ _ ih =>
    funext s v; cases v with
    | zero => rfl
    | succ w => exact congr_fun (congr_fun (ih fun ⦃_⦄ u ↦ tup (.succ u)) s) w

/-- Lifts a combined free/bound variable mapping across an inner bound-variable prefix `δ`. -/
def liftVarMapAppend {α : S → Type z} {β : S → Type z'} :
    ∀ (δ : List S) {Γ Δ : List S},
      (∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s) →
        ∀ ⦃s⦄, α s ⊕ BVar (δ ++ Γ) s → β s ⊕ BVar (δ ++ Δ) s
  | [], _, _, g => g
  | _ :: δ, _, _, g => liftVarMap (liftVarMapAppend δ g)

@[simp, grind =] lemma liftVarMapAppend_nil {α : S → Type z} {β : S → Type z'} {Γ Δ : List S}
    (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s) : liftVarMapAppend [] g = g := by rfl

@[simp, grind =] lemma liftVarMapAppend_cons {α : S → Type z} {β : S → Type z'} {s₀ : S}
    (δ : List S) {Γ Δ : List S} (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s) :
    liftVarMapAppend (s₀ :: δ) g = liftVarMap (liftVarMapAppend δ g) := by rfl

@[simp] lemma liftVarMapAppend_id {α : S → Type z} (δ : List S) {Γ : List S} :
    liftVarMapAppend (α := α) (β := α) δ (Γ := Γ) (fun ⦃_⦄ x ↦ x) = fun ⦃_⦄ x ↦ x := by
  induction δ with | nil => rfl | cons _ _ ih => simp [ih]

private lemma sumElim_append_liftVarMapAppend_inl {α : S → Type z} {β : S → Type z'}
    {M : S → Type w₁} (δ : List S) {Γ Δ : List S}
    (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s)
    (v' : ∀ s, β s → M s) (tup : ∀ ⦃s⦄, BVar δ s → M s) (xs' : ∀ ⦃s⦄, BVar Δ s → M s) :
    (fun s (a : α s) ↦
      Sum.elim (v' s) (@append S M δ Δ tup xs' s) (liftVarMapAppend δ g (Sum.inl a))) =
      fun s a ↦ Sum.elim (v' s) (@xs' s) (g (Sum.inl a)) := by
  induction δ with
  | nil => rfl
  | cons _ δ ih =>
    rw [eq_cons_head_tail tup, append_cons_left, liftVarMapAppend_cons]; funext s a
    have hstep : Sum.elim (v' s)
          (fun z ↦ cons (tup .zero) (append (fun ⦃_⦄ w ↦ tup (.succ w)) xs') z)
          (liftVarMap (liftVarMapAppend δ g) (Sum.inl a)) =
        Sum.elim (v' s) (fun z ↦ append (fun ⦃_⦄ w ↦ tup (.succ w)) xs' z)
          (liftVarMapAppend δ g (Sum.inl a)) := by
      change Sum.elim (v' s)
        (fun z ↦ cons (tup .zero) (append (fun ⦃_⦄ w ↦ tup (.succ w)) xs') z)
        ((liftVarMapAppend δ g (Sum.inl a)).map id BVar.succ) = _
      cases liftVarMapAppend δ g (Sum.inl a) <;> rfl
    exact hstep.trans (congr_fun (congr_fun (ih fun ⦃_⦄ w ↦ tup (.succ w)) s) a)

private lemma sumElim_append_liftVarMapAppend_inr {α : S → Type z} {β : S → Type z'}
    {M : S → Type w₁} (δ : List S) {Γ Δ : List S}
    (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s)
    (v' : ∀ s, β s → M s) (tup : ∀ ⦃s⦄, BVar δ s → M s) (xs' : ∀ ⦃s⦄, BVar Δ s → M s) :
    (fun ⦃s⦄ (u : BVar (δ ++ Γ) s) ↦
      Sum.elim (v' s) (@append S M δ Δ tup xs' s) (liftVarMapAppend δ g (Sum.inr u))) =
      append tup (fun ⦃s⦄ w ↦ Sum.elim (v' s) (@xs' s) (g (Sum.inr w))) := by
  induction δ with
  | nil => rfl
  | cons _ δ ih =>
    rw [eq_cons_head_tail tup, append_cons_left, append_cons_left, liftVarMapAppend_cons]
    funext s u; cases u with
    | zero => rfl
    | succ w =>
      have hstep : Sum.elim (v' s)
            (fun z ↦ cons (tup .zero) (append (fun ⦃_⦄ r ↦ tup (.succ r)) xs') z)
            (liftVarMap (liftVarMapAppend δ g) (Sum.inr (.succ w))) =
          Sum.elim (v' s) (fun z ↦ append (fun ⦃_⦄ r ↦ tup (.succ r)) xs' z)
            (liftVarMapAppend δ g (Sum.inr w)) := by
        change Sum.elim (v' s)
          (fun z ↦ cons (tup .zero) (append (fun ⦃_⦄ r ↦ tup (.succ r)) xs') z)
          ((liftVarMapAppend δ g (Sum.inr w)).map id BVar.succ) = _
        cases liftVarMapAppend δ g (Sum.inr w) <;> rfl
      exact hstep.trans (congr_fun (congr_fun (ih fun ⦃_⦄ r ↦ tup (.succ r)) s) w)

end BVar

/-- Typed `δ`-tuple of elements of `M`, represented as a sort-preserving valuation on `BVar δ`. -/
abbrev RelTuple (M : S → Type w₁) (δ : List S) : Type (max w w₁) := ∀ ⦃s : S⦄, BVar δ s → M s

/-- Canonical equivalence between the empty-arity tuple space `RelTuple M []` and `PUnit`. -/
def relTupleNilEquiv (M : S → Type w₁) : RelTuple M [] ≃ PUnit.{max w w₁ + 1} where
  toFun _ := PUnit.unit
  invFun _ := BVar.elimNil
  left_inv tup := (BVar.eq_elimNil tup).symm
  right_inv u := by cases u; rfl

/-- Canonical equivalence decomposing `RelTuple M (s₀ :: δ)` into `M s₀ × RelTuple M δ`. -/
def relTupleConsEquiv (M : S → Type w₁) (s₀ : S) (δ : List S) :
    RelTuple M (s₀ :: δ) ≃ M s₀ × RelTuple M δ where
  toFun tup := (tup .zero, fun ⦃_⦄ v ↦ tup (.succ v))
  invFun p := BVar.cons p.1 p.2
  left_inv tup := by funext s v; cases v <;> rfl
  right_inv p := by cases p; rfl

/-- Decidable equality on `RelTuple M δ` when each sort carrier `M s` has decidable equality. -/
instance instDecidableEqRelTuple {M : S → Type w₁} [∀ s, DecidableEq (M s)] :
    ∀ {δ : List S}, DecidableEq (RelTuple M δ)
  | [] => Equiv.decidableEq (relTupleNilEquiv M)
  | s₀ :: δ =>
      let _ := instDecidableEqRelTuple (M := M) (δ := δ)
      Equiv.decidableEq (relTupleConsEquiv M s₀ δ)

/-- Finiteness of `RelTuple M δ` when each sort carrier `M s` is finite. -/
instance instFintypeRelTuple {M : S → Type w₁} [∀ s, Fintype (M s)] :
    ∀ {δ : List S}, Fintype (RelTuple M δ)
  | [] => Fintype.ofEquiv PUnit.{max w w₁ + 1} (relTupleNilEquiv M).symm
  | s₀ :: δ =>
      let _ := instFintypeRelTuple (M := M) (δ := δ)
      Fintype.ofEquiv (M s₀ × RelTuple M δ) (relTupleConsEquiv M s₀ δ).symm

@[simp] lemma card_relTuple_nil (M : S → Type w₁) [∀ s, Fintype (M s)] :
    Fintype.card (RelTuple M []) = 1 := Fintype.card_congr (relTupleNilEquiv M)

@[simp] lemma card_relTuple_cons (M : S → Type w₁) [∀ s, Fintype (M s)] (s₀ : S) (δ : List S) :
    Fintype.card (RelTuple M (s₀ :: δ)) = Fintype.card (M s₀) * Fintype.card (RelTuple M δ) := by
  rw [Fintype.card_congr (relTupleConsEquiv M s₀ δ), Fintype.card_prod]

/-- Polarity-tracked multi-sorted $\mathrm{FO}(\mathrm{LFP})$ formulas over `L` in free variables
`α`, positive and negative relation-variable contexts `(Ξpos, Ξneg)`, and bound context `Γ`. -/
inductive MSLFPFormula (L : MSLanguage.{u, v, w} S) (α : S → Type z) :
    List (List S) → List (List S) → List S → Type (max u v w z)
  /-- Logical falsehood `⊥`. -/
  | falsum {Ξpos Ξneg : List (List S)} {Γ : List S} : MSLFPFormula L α Ξpos Ξneg Γ
  /-- Sorted term equality `t₁ = t₂`. -/
  | equal {Ξpos Ξneg : List (List S)} {Γ : List S} {s : S}
      (t₁ t₂ : L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s) : MSLFPFormula L α Ξpos Ξneg Γ
  /-- Atomic language-relation application `R(t₀, …, t_{n-1})`. -/
  | rel {Ξpos Ξneg : List (List S)} {Γ : List S} {n : ℕ} {σ : Fin n → S}
      (R : L.Relations n σ) (ts : ∀ i, L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) (σ i)) :
      MSLFPFormula L α Ξpos Ξneg Γ
  /-- Positive second-order relation-variable application `X(t)`. -/
  | relVar {Ξpos Ξneg : List (List S)} {Γ : List S} {δ : List S} (X : BVar Ξpos δ)
      (ts : ∀ ⦃s⦄, BVar δ s → L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s) :
      MSLFPFormula L α Ξpos Ξneg Γ
  /-- Negation, swapping positive and negative relation-variable contexts `(Ξpos, Ξneg)`. -/
  | not {Ξpos Ξneg : List (List S)} {Γ : List S}
      (φ : MSLFPFormula L α Ξneg Ξpos Γ) : MSLFPFormula L α Ξpos Ξneg Γ
  /-- Conjunction `φ ⊓ ψ`. -/
  | inf {Ξpos Ξneg : List (List S)} {Γ : List S}
      (φ ψ : MSLFPFormula L α Ξpos Ξneg Γ) : MSLFPFormula L α Ξpos Ξneg Γ
  /-- Disjunction `φ ⊔ ψ`. -/
  | sup {Ξpos Ξneg : List (List S)} {Γ : List S}
      (φ ψ : MSLFPFormula L α Ξpos Ξneg Γ) : MSLFPFormula L α Ξpos Ξneg Γ
  /-- Sorted universal quantification `∀ x : s, φ`. -/
  | all {Ξpos Ξneg : List (List S)} {Γ : List S} (s : S)
      (φ : MSLFPFormula L α Ξpos Ξneg (s :: Γ)) : MSLFPFormula L α Ξpos Ξneg Γ
  /-- Sorted existential quantification `∃ x : s, φ`. -/
  | ex {Ξpos Ξneg : List (List S)} {Γ : List S} (s : S)
      (φ : MSLFPFormula L α Ξpos Ξneg (s :: Γ)) : MSLFPFormula L α Ξpos Ξneg Γ
  /-- Least fixed-point application binding a positive relation variable of arity `δ`. -/
  | lfp {Ξpos Ξneg : List (List S)} {Γ : List S} (δ : List S)
      (φ : MSLFPFormula L α (δ :: Ξpos) Ξneg (δ ++ Γ))
      (ts : ∀ ⦃s⦄, BVar δ s → L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s) :
      MSLFPFormula L α Ξpos Ξneg Γ

namespace MSLFPFormula

variable {L : MSLanguage.{u, v, w} S} {α : S → Type z} {Ξpos Ξneg : List (List S)} {Γ : List S}

/-- `⊥` on `MSLFPFormula` is `falsum`. -/
instance instBot : Bot (MSLFPFormula L α Ξpos Ξneg Γ) := ⟨.falsum⟩

/-- `MSLFPFormula` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (MSLFPFormula L α Ξpos Ξneg Γ) := ⟨⊥⟩

/-- Logical truth `⊤`, defined as `not falsum`. -/
def verum : MSLFPFormula L α Ξpos Ξneg Γ := .not .falsum

lemma verum_def : (verum : MSLFPFormula L α Ξpos Ξneg Γ) = .not .falsum := by rfl

/-- `⊤` on `MSLFPFormula` is `verum`. -/
instance instTop : Top (MSLFPFormula L α Ξpos Ξneg Γ) := ⟨verum⟩

/-- Binary meet `φ ⊓ ψ` on `MSLFPFormula` is conjunction `inf`. -/
instance instMin : Min (MSLFPFormula L α Ξpos Ξneg Γ) := ⟨.inf⟩

/-- Binary join `φ ⊔ ψ` on `MSLFPFormula` is disjunction `sup`. -/
instance instMax : Max (MSLFPFormula L α Ξpos Ξneg Γ) := ⟨.sup⟩

/-- Material implication `φ → ψ`, taking `φ` in the swapped polarity context `(Ξneg, Ξpos)`. -/
def imp (φ : MSLFPFormula L α Ξneg Ξpos Γ) (ψ : MSLFPFormula L α Ξpos Ξneg Γ) :
    MSLFPFormula L α Ξpos Ξneg Γ := φ.not.sup ψ

lemma imp_def (φ : MSLFPFormula L α Ξneg Ξpos Γ) (ψ : MSLFPFormula L α Ξpos Ξneg Γ) :
    φ.imp ψ = φ.not.sup ψ := by rfl

/-- Iterated universal quantification across an inner sort prefix `Δ : List S`. -/
def alls : ∀ (Δ : List S) {Ξpos Ξneg : List (List S)} {Γ : List S},
    MSLFPFormula L α Ξpos Ξneg (Δ ++ Γ) → MSLFPFormula L α Ξpos Ξneg Γ
  | [], _, _, _, φ => φ
  | s :: Δ, _, _, _, φ => alls Δ (φ.all s)

@[simp] lemma alls_nil (φ : MSLFPFormula L α Ξpos Ξneg Γ) : alls [] φ = φ := by rfl

@[simp] lemma alls_cons (s : S) (Δ : List S) (φ : MSLFPFormula L α Ξpos Ξneg ((s :: Δ) ++ Γ)) :
    alls (s :: Δ) φ = alls Δ (φ.all s) := by rfl

/-- Iterated existential quantification across an inner sort prefix `Δ : List S`. -/
def exs : ∀ (Δ : List S) {Ξpos Ξneg : List (List S)} {Γ : List S},
    MSLFPFormula L α Ξpos Ξneg (Δ ++ Γ) → MSLFPFormula L α Ξpos Ξneg Γ
  | [], _, _, _, φ => φ
  | s :: Δ, _, _, _, φ => exs Δ (φ.ex s)

@[simp] lemma exs_nil (φ : MSLFPFormula L α Ξpos Ξneg Γ) : exs [] φ = φ := by rfl

@[simp] lemma exs_cons (s : S) (Δ : List S) (φ : MSLFPFormula L α Ξpos Ξneg ((s :: Δ) ++ Γ)) :
    exs (s :: Δ) φ = exs Δ (φ.ex s) := by rfl

end MSLFPFormula

/-- Closed-relation multi-sorted $\mathrm{FO}(\mathrm{LFP})$ bounded formula (empty `Ξpos`,
`Ξneg`). -/
abbrev MSLFPBoundedFormula (L : MSLanguage.{u, v, w} S) (α : S → Type z) (Γ : List S) :
    Type (max u v w z) := MSLFPFormula L α [] [] Γ

/-- Closed-relation multi-sorted $\mathrm{FO}(\mathrm{LFP})$ formula with free variables `α`. -/
abbrev MSLFPClosedFormula (L : MSLanguage.{u, v, w} S) (α : S → Type z) :
    Type (max u v w z) := L.MSLFPBoundedFormula α []

/-- Multi-sorted $\mathrm{FO}(\mathrm{LFP})$ sentence (no free or bound variables). -/
abbrev MSLFPSentence (L : MSLanguage.{u, v, w} S) : Type (max u v w) :=
  L.MSLFPBoundedFormula (fun _ ↦ Empty) []

namespace MSLFPBoundedFormula

variable {L : MSLanguage.{u, v, w} S} {α : S → Type z} {Γ : List S}

/-- Negation on `MSLFPBoundedFormula`. -/
protected abbrev not (φ : L.MSLFPBoundedFormula α Γ) : L.MSLFPBoundedFormula α Γ :=
  MSLFPFormula.not φ

/-- Implication on `MSLFPBoundedFormula`. -/
protected abbrev imp (φ ψ : L.MSLFPBoundedFormula α Γ) : L.MSLFPBoundedFormula α Γ :=
  MSLFPFormula.imp φ ψ

/-- Bi-implication `φ ↔ ψ` on closed-relation `MSLFPBoundedFormula`s. -/
protected def iff (φ ψ : L.MSLFPBoundedFormula α Γ) : L.MSLFPBoundedFormula α Γ :=
  (MSLFPFormula.imp φ ψ) ⊓ (MSLFPFormula.imp ψ φ)

lemma iff_def (φ ψ : L.MSLFPBoundedFormula α Γ) :
    MSLFPBoundedFormula.iff φ ψ = (MSLFPFormula.imp φ ψ) ⊓ (MSLFPFormula.imp ψ φ) := by rfl

/-- Universal quantification on `MSLFPBoundedFormula`. -/
protected abbrev all (s : S) (φ : L.MSLFPBoundedFormula α (s :: Γ)) : L.MSLFPBoundedFormula α Γ :=
  MSLFPFormula.all s φ

/-- Existential quantification on `MSLFPBoundedFormula`. -/
protected abbrev ex (s : S) (φ : L.MSLFPBoundedFormula α (s :: Γ)) : L.MSLFPBoundedFormula α Γ :=
  MSLFPFormula.ex s φ

/-- Iterated universal quantification on `MSLFPBoundedFormula`. -/
protected abbrev alls (Δ : List S) (φ : L.MSLFPBoundedFormula α (Δ ++ Γ)) :
    L.MSLFPBoundedFormula α Γ := MSLFPFormula.alls Δ φ

/-- Iterated existential quantification on `MSLFPBoundedFormula`. -/
protected abbrev exs (Δ : List S) (φ : L.MSLFPBoundedFormula α (Δ ++ Γ)) :
    L.MSLFPBoundedFormula α Γ := MSLFPFormula.exs Δ φ

end MSLFPBoundedFormula

end TuplesAndSyntax

section Semantics

variable {S : Type w} {L : MSLanguage.{u, v, w} S} {M : S → Type w₁} [L.MSStructure M]
  {α : S → Type z}

namespace MSLFPFormula

/-- Tarski--Knaster--Tarski satisfaction of `MSLFPFormula` in `M` under valuation `v`, relation
environments `(Rpos, Rneg)`, and bound environment `xs`. -/
def Realize :
    ∀ {Ξpos Ξneg : List (List S)} {Γ : List S},
      MSLFPFormula L α Ξpos Ξneg Γ → (∀ s, α s → M s) →
      (∀ ⦃δ⦄, BVar Ξpos δ → Set (RelTuple M δ)) →
      (∀ ⦃δ⦄, BVar Ξneg δ → Set (RelTuple M δ)) →
      (∀ ⦃s⦄, BVar Γ s → M s) → Prop
  | _, _, _, .falsum, _, _, _, _ => False
  | _, _, _, .equal t₁ t₂, v, _, _, xs =>
      t₁.realize (fun s ↦ Sum.elim (v s) (@xs s)) = t₂.realize (fun s ↦ Sum.elim (v s) (@xs s))
  | _, _, _, .rel R ts, v, _, _, xs =>
      (fun i ↦ (ts i).realize (fun s ↦ Sum.elim (v s) (@xs s))) ∈ MSStructure.relMap R
  | _, _, _, .relVar X ts, v, Rpos, _, xs =>
      (fun ⦃_⦄ u ↦ (ts u).realize (fun r ↦ Sum.elim (v r) (@xs r))) ∈ Rpos X
  | _, _, _, .not φ, v, Rpos, Rneg, xs => ¬ φ.Realize v Rneg Rpos xs
  | _, _, _, .inf φ ψ, v, Rpos, Rneg, xs => φ.Realize v Rpos Rneg xs ∧ ψ.Realize v Rpos Rneg xs
  | _, _, _, .sup φ ψ, v, Rpos, Rneg, xs => φ.Realize v Rpos Rneg xs ∨ ψ.Realize v Rpos Rneg xs
  | _, _, _, .all s₀ φ, v, Rpos, Rneg, xs => ∀ a : M s₀, φ.Realize v Rpos Rneg (BVar.cons a xs)
  | _, _, _, .ex s₀ φ, v, Rpos, Rneg, xs => ∃ a : M s₀, φ.Realize v Rpos Rneg (BVar.cons a xs)
  | _, _, _, .lfp δ φ ts, v, Rpos, Rneg, xs =>
      (fun ⦃_⦄ u ↦ (ts u).realize (fun r ↦ Sum.elim (v r) (@xs r))) ∈
        sInf { U : Set (RelTuple M δ) |
          ∀ tup : RelTuple M δ,
            φ.Realize v (BVar.cons (M := fun δ' ↦ Set (RelTuple M δ')) U Rpos) Rneg
              (BVar.append tup xs) → tup ∈ U }

variable {Ξpos Ξneg : List (List S)} {Γ : List S} {v : ∀ s, α s → M s}
  {Rpos : ∀ ⦃δ⦄, BVar Ξpos δ → Set (RelTuple M δ)}
  {Rneg : ∀ ⦃δ⦄, BVar Ξneg δ → Set (RelTuple M δ)} {xs : ∀ ⦃s⦄, BVar Γ s → M s}

@[simp, grind =] lemma realize_falsum :
    (falsum : MSLFPFormula L α Ξpos Ξneg Γ).Realize v Rpos Rneg xs ↔ False := by rfl

@[simp, grind =] lemma realize_bot :
    (⊥ : MSLFPFormula L α Ξpos Ξneg Γ).Realize v Rpos Rneg xs ↔ False := by rfl

@[simp, grind =] lemma realize_equal {s : S} (t₁ t₂ : L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s) :
    (equal t₁ t₂ : MSLFPFormula L α Ξpos Ξneg Γ).Realize v Rpos Rneg xs ↔
      t₁.realize (fun r ↦ Sum.elim (v r) (@xs r)) =
        t₂.realize (fun r ↦ Sum.elim (v r) (@xs r)) := by rfl

@[simp, grind =] lemma realize_rel {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
    (ts : ∀ i, L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) (σ i)) :
    (rel R ts : MSLFPFormula L α Ξpos Ξneg Γ).Realize v Rpos Rneg xs ↔
      (fun i ↦ (ts i).realize (fun r ↦ Sum.elim (v r) (@xs r))) ∈ MSStructure.relMap R := by rfl

@[simp, grind =] lemma realize_relVar {δ : List S} (X : BVar Ξpos δ)
    (ts : ∀ ⦃s⦄, BVar δ s → L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s) :
    (relVar X ts : MSLFPFormula L α Ξpos Ξneg Γ).Realize v Rpos Rneg xs ↔
      (fun ⦃_⦄ u ↦ (ts u).realize (fun r ↦ Sum.elim (v r) (@xs r))) ∈ Rpos X := by rfl

@[simp, grind =] lemma realize_not (φ : MSLFPFormula L α Ξneg Ξpos Γ) :
    φ.not.Realize v Rpos Rneg xs ↔ ¬ φ.Realize v Rneg Rpos xs := by rfl

@[simp, grind =] lemma realize_verum :
    (verum : MSLFPFormula L α Ξpos Ξneg Γ).Realize v Rpos Rneg xs ↔ True :=
  Iff.of_eq (eq_true not_false)

@[simp, grind =] lemma realize_top :
    (⊤ : MSLFPFormula L α Ξpos Ξneg Γ).Realize v Rpos Rneg xs ↔ True :=
  Iff.of_eq (eq_true not_false)

@[simp, grind =] lemma realize_inf (φ ψ : MSLFPFormula L α Ξpos Ξneg Γ) :
    (φ.inf ψ).Realize v Rpos Rneg xs ↔
      φ.Realize v Rpos Rneg xs ∧ ψ.Realize v Rpos Rneg xs := by rfl

@[simp, grind =] lemma realize_min (φ ψ : MSLFPFormula L α Ξpos Ξneg Γ) :
    (φ ⊓ ψ).Realize v Rpos Rneg xs ↔
      φ.Realize v Rpos Rneg xs ∧ ψ.Realize v Rpos Rneg xs := by rfl

@[simp, grind =] lemma realize_sup (φ ψ : MSLFPFormula L α Ξpos Ξneg Γ) :
    (φ.sup ψ).Realize v Rpos Rneg xs ↔
      φ.Realize v Rpos Rneg xs ∨ ψ.Realize v Rpos Rneg xs := by rfl

@[simp, grind =] lemma realize_max (φ ψ : MSLFPFormula L α Ξpos Ξneg Γ) :
    (φ ⊔ ψ).Realize v Rpos Rneg xs ↔
      φ.Realize v Rpos Rneg xs ∨ ψ.Realize v Rpos Rneg xs := by rfl

@[simp, grind =] lemma realize_imp (φ : MSLFPFormula L α Ξneg Ξpos Γ)
    (ψ : MSLFPFormula L α Ξpos Ξneg Γ) :
    (φ.imp ψ).Realize v Rpos Rneg xs ↔
      (φ.Realize v Rneg Rpos xs → ψ.Realize v Rpos Rneg xs) := by
  simp [imp_def, or_iff_not_imp_left]

@[simp, grind =] lemma realize_all (s₀ : S) (φ : MSLFPFormula L α Ξpos Ξneg (s₀ :: Γ)) :
    (φ.all s₀).Realize v Rpos Rneg xs ↔
      ∀ a : M s₀, φ.Realize v Rpos Rneg (BVar.cons a xs) := by rfl

@[simp, grind =] lemma realize_ex (s₀ : S) (φ : MSLFPFormula L α Ξpos Ξneg (s₀ :: Γ)) :
    (φ.ex s₀).Realize v Rpos Rneg xs ↔
      ∃ a : M s₀, φ.Realize v Rpos Rneg (BVar.cons a xs) := by rfl

/-- Polarity monotonicity and antitonicity of `MSLFPFormula.Realize`: enlarging `Rpos` and
shrinking `Rneg` preserves satisfaction. -/
theorem Realize.mono_anti {Ξpos Ξneg : List (List S)} {Γ : List S}
    {φ : MSLFPFormula L α Ξpos Ξneg Γ} {v : ∀ s, α s → M s}
    {Rpos₁ Rpos₂ : ∀ ⦃δ⦄, BVar Ξpos δ → Set (RelTuple M δ)}
    {Rneg₁ Rneg₂ : ∀ ⦃δ⦄, BVar Ξneg δ → Set (RelTuple M δ)} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (hpos : ∀ ⦃δ⦄ (X : BVar Ξpos δ), Rpos₁ X ⊆ Rpos₂ X)
    (hneg : ∀ ⦃δ⦄ (Y : BVar Ξneg δ), Rneg₂ Y ⊆ Rneg₁ Y)
    (h : φ.Realize v Rpos₁ Rneg₁ xs) : φ.Realize v Rpos₂ Rneg₂ xs := by
  induction φ with
  | falsum | equal | rel => exact h
  | relVar X _ => exact hpos X h
  | not _ ih => exact fun h₂ ↦ h (ih hneg hpos h₂)
  | inf _ _ ih₁ ih₂ => exact ⟨ih₁ hpos hneg h.1, ih₂ hpos hneg h.2⟩
  | sup _ _ ih₁ ih₂ =>
    exact h.elim (fun h₁ ↦ Or.inl (ih₁ hpos hneg h₁)) fun h₂ ↦ Or.inr (ih₂ hpos hneg h₂)
  | all _ _ ih => exact fun a ↦ ih hpos hneg (h a)
  | ex _ _ ih => obtain ⟨a, ha⟩ := h; exact ⟨a, ih hpos hneg ha⟩
  | lfp δ _ _ ih =>
    intro U hU
    refine h U fun tup htup ↦ hU tup (ih (fun ⦃_⦄ X ↦ ?_) hneg htup)
    cases X with
    | zero => exact Set.Subset.rfl
    | succ Z => exact hpos Z

/-- Monotone stage operator on `Set (RelTuple M δ)` induced by the body `φ` of an `lfp` binder. -/
def lfpOperator {Ξpos Ξneg : List (List S)} {Γ : List S} {δ : List S}
    (φ : MSLFPFormula L α (δ :: Ξpos) Ξneg (δ ++ Γ)) (v : ∀ s, α s → M s)
    (Rpos : ∀ ⦃δ'⦄, BVar Ξpos δ' → Set (RelTuple M δ'))
    (Rneg : ∀ ⦃δ'⦄, BVar Ξneg δ' → Set (RelTuple M δ'))
    (xs : ∀ ⦃s⦄, BVar Γ s → M s) : Set (RelTuple M δ) →o Set (RelTuple M δ) where
  toFun U := { tup : RelTuple M δ |
    φ.Realize v (BVar.cons (M := fun δ' ↦ Set (RelTuple M δ')) U Rpos) Rneg (BVar.append tup xs) }
  monotone' _ _ hU _ htup :=
    htup.mono_anti
      (fun ⦃_⦄ X ↦ by cases X with | zero => exact hU | succ _ => exact Set.Subset.rfl)
      (fun ⦃_⦄ _ ↦ Set.Subset.rfl)

lemma lfpOperator_apply {δ : List S} (φ : MSLFPFormula L α (δ :: Ξpos) Ξneg (δ ++ Γ))
    (v : ∀ s, α s → M s) (Rpos : ∀ ⦃δ'⦄, BVar Ξpos δ' → Set (RelTuple M δ'))
    (Rneg : ∀ ⦃δ'⦄, BVar Ξneg δ' → Set (RelTuple M δ'))
    (xs : ∀ ⦃s⦄, BVar Γ s → M s) (U : Set (RelTuple M δ)) :
    φ.lfpOperator v Rpos Rneg xs U = { tup : RelTuple M δ |
      φ.Realize v (BVar.cons (M := fun δ' ↦ Set (RelTuple M δ')) U Rpos) Rneg
        (BVar.append tup xs) } := by rfl

@[simp, grind =] lemma mem_lfpOperator_iff {δ : List S}
    (φ : MSLFPFormula L α (δ :: Ξpos) Ξneg (δ ++ Γ))
    (U : Set (RelTuple M δ)) (tup : RelTuple M δ) :
    tup ∈ φ.lfpOperator v Rpos Rneg xs U ↔
      φ.Realize v (BVar.cons (M := fun δ' ↦ Set (RelTuple M δ')) U Rpos) Rneg
        (BVar.append tup xs) := by rfl

/-- Satisfaction of `lfp δ φ ts` is membership in `OrderHom.lfp (φ.lfpOperator v Rpos Rneg xs)`. -/
@[simp, grind =] theorem realize_lfp {δ : List S} (φ : MSLFPFormula L α (δ :: Ξpos) Ξneg (δ ++ Γ))
    (ts : ∀ ⦃s⦄, BVar δ s → L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s) :
    (lfp δ φ ts).Realize v Rpos Rneg xs ↔
      (fun ⦃_⦄ u ↦ (ts u).realize (fun r ↦ Sum.elim (v r) (@xs r))) ∈
        OrderHom.lfp (φ.lfpOperator v Rpos Rneg xs) := by rfl

/-- Knaster--Tarski fixed-point unfolding equation for `φ.lfpOperator`. -/
theorem mem_lfp_lfpOperator_iff {δ : List S} (φ : MSLFPFormula L α (δ :: Ξpos) Ξneg (δ ++ Γ))
    {tup : RelTuple M δ} :
    tup ∈ OrderHom.lfp (φ.lfpOperator v Rpos Rneg xs) ↔
      φ.Realize v (BVar.cons (M := fun δ' ↦ Set (RelTuple M δ'))
          (OrderHom.lfp (φ.lfpOperator v Rpos Rneg xs)) Rpos) Rneg
        (BVar.append tup xs) := by
  conv_lhs => rw [← OrderHom.map_lfp (φ.lfpOperator v Rpos Rneg xs)]
  rfl

/-- Pre-fixed point induction principle for `OrderHom.lfp (φ.lfpOperator v Rpos Rneg xs)`. -/
theorem lfp_lfpOperator_le {δ : List S} (φ : MSLFPFormula L α (δ :: Ξpos) Ξneg (δ ++ Γ))
    {U : Set (RelTuple M δ)}
    (hU : ∀ tup : RelTuple M δ,
      φ.Realize v (BVar.cons (M := fun δ' ↦ Set (RelTuple M δ')) U Rpos) Rneg
        (BVar.append tup xs) → tup ∈ U) :
    OrderHom.lfp (φ.lfpOperator v Rpos Rneg xs) ⊆ U :=
  OrderHom.lfp_le (φ.lfpOperator v Rpos Rneg xs) hU

end MSLFPFormula

/-- Satisfaction of a closed-relation `MSLFPBoundedFormula` in `M`. -/
def MSLFPBoundedFormula.Realize {Γ : List S} (φ : L.MSLFPBoundedFormula α Γ)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) : Prop :=
  MSLFPFormula.Realize φ v BVar.elimNil BVar.elimNil xs

/-- Satisfaction of a closed-relation `MSLFPClosedFormula` in `M`. -/
def MSLFPClosedFormula.Realize (φ : L.MSLFPClosedFormula α) (v : ∀ s, α s → M s) : Prop :=
  MSLFPBoundedFormula.Realize φ v BVar.elimNil

variable (M) in
/-- Satisfaction of an `MSLFPSentence` in `M`. -/
def MSLFPSentence.Realize (φ : L.MSLFPSentence) : Prop :=
  MSLFPBoundedFormula.Realize (M := M) φ (fun _ ↦ Empty.elim) BVar.elimNil

namespace MSLFPBoundedFormula

variable {Γ : List S} {φ ψ : L.MSLFPBoundedFormula α Γ}
  {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}

lemma realize_def :
    MSLFPBoundedFormula.Realize φ v xs ↔
      MSLFPFormula.Realize φ v BVar.elimNil BVar.elimNil xs := by rfl

@[simp, grind =] lemma realize_bot :
    MSLFPBoundedFormula.Realize (⊥ : L.MSLFPBoundedFormula α Γ) v xs ↔ False := by rfl

@[simp, grind =] lemma realize_top :
    MSLFPBoundedFormula.Realize (⊤ : L.MSLFPBoundedFormula α Γ) v xs ↔ True :=
  MSLFPFormula.realize_top

@[simp, grind =] lemma realize_equal {s : S} (t₁ t₂ : L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s) :
    MSLFPBoundedFormula.Realize (MSLFPFormula.equal t₁ t₂) v xs ↔
      t₁.realize (fun r ↦ Sum.elim (v r) (@xs r)) =
        t₂.realize (fun r ↦ Sum.elim (v r) (@xs r)) := by rfl

@[simp, grind =] lemma realize_rel {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
    (ts : ∀ i, L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) (σ i)) :
    MSLFPBoundedFormula.Realize (MSLFPFormula.rel R ts) v xs ↔
      (fun i ↦ (ts i).realize (fun r ↦ Sum.elim (v r) (@xs r))) ∈ MSStructure.relMap R := by rfl

@[simp, grind =] lemma realize_not :
    MSLFPBoundedFormula.Realize (MSLFPBoundedFormula.not φ) v xs ↔ ¬ φ.Realize v xs := by rfl

@[simp, grind =] lemma realize_imp :
    MSLFPBoundedFormula.Realize (MSLFPBoundedFormula.imp φ ψ) v xs ↔
      (φ.Realize v xs → ψ.Realize v xs) := MSLFPFormula.realize_imp φ ψ

@[simp, grind =] lemma realize_inf :
    MSLFPBoundedFormula.Realize (φ ⊓ ψ) v xs ↔ φ.Realize v xs ∧ ψ.Realize v xs := by rfl

@[simp, grind =] lemma realize_sup :
    MSLFPBoundedFormula.Realize (φ ⊔ ψ) v xs ↔ φ.Realize v xs ∨ ψ.Realize v xs := by rfl

@[simp, grind =] lemma realize_iff :
    MSLFPBoundedFormula.Realize (MSLFPBoundedFormula.iff φ ψ) v xs ↔
      (φ.Realize v xs ↔ ψ.Realize v xs) := by
  simp [iff_def, realize_def, iff_iff_implies_and_implies]

@[simp, grind =] lemma realize_all {s₀ : S} {θ : L.MSLFPBoundedFormula α (s₀ :: Γ)} :
    MSLFPBoundedFormula.Realize (MSLFPBoundedFormula.all s₀ θ) v xs ↔
      ∀ a : M s₀, θ.Realize v (BVar.cons a xs) := by rfl

@[simp, grind =] lemma realize_ex {s₀ : S} {θ : L.MSLFPBoundedFormula α (s₀ :: Γ)} :
    MSLFPBoundedFormula.Realize (MSLFPBoundedFormula.ex s₀ θ) v xs ↔
      ∃ a : M s₀, θ.Realize v (BVar.cons a xs) := by rfl

@[simp, grind =] lemma realize_lfp {δ : List S} (θ : MSLFPFormula L α [δ] [] (δ ++ Γ))
    (ts : ∀ ⦃s⦄, BVar δ s → L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s) :
    MSLFPBoundedFormula.Realize (MSLFPFormula.lfp δ θ ts) v xs ↔
      (fun ⦃_⦄ u ↦ (ts u).realize (fun r ↦ Sum.elim (v r) (@xs r))) ∈
        OrderHom.lfp (θ.lfpOperator v BVar.elimNil BVar.elimNil xs) := by rfl

end MSLFPBoundedFormula

lemma MSLFPClosedFormula.realize_iff {φ : L.MSLFPClosedFormula α} {v : ∀ s, α s → M s} :
    MSLFPClosedFormula.Realize φ v ↔ MSLFPBoundedFormula.Realize φ v BVar.elimNil := by rfl

lemma MSLFPSentence.realize_iff {φ : L.MSLFPSentence} :
    MSLFPSentence.Realize M φ ↔
      MSLFPBoundedFormula.Realize (M := M) φ (fun _ ↦ Empty.elim) BVar.elimNil := by rfl

@[simp, grind =] lemma MSLFPSentence.realize_bot :
    MSLFPSentence.Realize M (⊥ : L.MSLFPSentence) ↔ False := by rfl

@[simp, grind =] lemma MSLFPSentence.realize_top :
    MSLFPSentence.Realize M (⊤ : L.MSLFPSentence) ↔ True := MSLFPBoundedFormula.realize_top

@[simp, grind =] lemma MSLFPSentence.realize_not {φ : L.MSLFPSentence} :
    MSLFPSentence.Realize M (MSLFPBoundedFormula.not φ) ↔ ¬ MSLFPSentence.Realize M φ := by rfl

@[simp, grind =] lemma MSLFPSentence.realize_inf {φ ψ : L.MSLFPSentence} :
    MSLFPSentence.Realize M (φ ⊓ ψ) ↔
      MSLFPSentence.Realize M φ ∧ MSLFPSentence.Realize M ψ := by rfl

@[simp, grind =] lemma MSLFPSentence.realize_sup {φ ψ : L.MSLFPSentence} :
    MSLFPSentence.Realize M (φ ⊔ ψ) ↔
      MSLFPSentence.Realize M φ ∨ MSLFPSentence.Realize M ψ := by rfl

@[simp, grind =] lemma MSLFPSentence.realize_imp {φ ψ : L.MSLFPSentence} :
    MSLFPSentence.Realize M (MSLFPBoundedFormula.imp φ ψ) ↔
      (MSLFPSentence.Realize M φ → MSLFPSentence.Realize M ψ) := MSLFPBoundedFormula.realize_imp

@[simp, grind =] lemma MSLFPSentence.realize_iff_conn {φ ψ : L.MSLFPSentence} :
    MSLFPSentence.Realize M (MSLFPBoundedFormula.iff φ ψ) ↔
      (MSLFPSentence.Realize M φ ↔ MSLFPSentence.Realize M ψ) := MSLFPBoundedFormula.realize_iff

end Semantics

section TranslationsAndMorphisms

variable {S : Type w} {L : MSLanguage.{u, v, w} S} {L' : MSLanguage.{u', v', w} S}
  {L'' : MSLanguage.{u'', v'', w} S} {M : S → Type w₁} {N : S → Type w₂}
  {α : S → Type z} {β : S → Type z'}

namespace MSLFPFormula

/-- Simultaneous renaming of free and bound first-order variables in an `MSLFPFormula`. -/
@[simp] def mapVars :
    ∀ {Ξpos Ξneg : List (List S)} {Γ Δ : List S},
      (∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s) →
      MSLFPFormula L α Ξpos Ξneg Γ → MSLFPFormula L β Ξpos Ξneg Δ
  | _, _, _, _, _, .falsum => .falsum
  | _, _, _, _, g, .equal t₁ t₂ => .equal (t₁.relabel g) (t₂.relabel g)
  | _, _, _, _, g, .rel R ts => .rel R (fun i ↦ (ts i).relabel g)
  | _, _, _, _, g, .relVar X ts => .relVar X (fun ⦃_⦄ u ↦ (ts u).relabel g)
  | _, _, _, _, g, .not φ => .not (φ.mapVars g)
  | _, _, _, _, g, .inf φ ψ => .inf (φ.mapVars g) (ψ.mapVars g)
  | _, _, _, _, g, .sup φ ψ => .sup (φ.mapVars g) (ψ.mapVars g)
  | _, _, _, _, g, .all s φ => .all s (φ.mapVars (BVar.liftVarMap g))
  | _, _, _, _, g, .ex s φ => .ex s (φ.mapVars (BVar.liftVarMap g))
  | _, _, _, _, g, .lfp δ φ ts =>
      .lfp δ (φ.mapVars (BVar.liftVarMapAppend δ g)) (fun ⦃_⦄ u ↦ (ts u).relabel g)

@[simp, grind =] lemma mapVars_id {Ξpos Ξneg : List (List S)} {Γ : List S}
    (φ : MSLFPFormula L α Ξpos Ξneg Γ) : φ.mapVars (fun ⦃_⦄ x ↦ x) = φ := by
  induction φ with
  | falsum => rfl
  | equal | rel | relVar => simp
  | not _ ih | all _ _ ih | ex _ _ ih | lfp _ _ _ ih => simp [ih]
  | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Renames free first-order variables in an `MSLFPFormula`. -/
def relabelFree (g : ∀ ⦃s⦄, α s → β s) {Ξpos Ξneg : List (List S)} {Γ : List S}
    (φ : MSLFPFormula L α Ξpos Ξneg Γ) : MSLFPFormula L β Ξpos Ξneg Γ :=
  φ.mapVars fun _ ↦ Sum.map (fun a ↦ g a) id

lemma relabelFree_def (g : ∀ ⦃s⦄, α s → β s) {Ξpos Ξneg : List (List S)} {Γ : List S}
    (φ : MSLFPFormula L α Ξpos Ξneg Γ) :
    φ.relabelFree g = φ.mapVars fun _ ↦ Sum.map (fun a ↦ g a) id := by rfl

/-- Renames bound first-order variables in an `MSLFPFormula`. -/
def renameBound {Ξpos Ξneg : List (List S)} {Γ Δ : List S}
    (ρ : ∀ ⦃s⦄, BVar Γ s → BVar Δ s) (φ : MSLFPFormula L α Ξpos Ξneg Γ) :
    MSLFPFormula L α Ξpos Ξneg Δ :=
  φ.mapVars fun _ ↦ Sum.map id fun v ↦ ρ v

lemma renameBound_def {Ξpos Ξneg : List (List S)} {Γ Δ : List S}
    (ρ : ∀ ⦃s⦄, BVar Γ s → BVar Δ s) (φ : MSLFPFormula L α Ξpos Ξneg Γ) :
    φ.renameBound ρ = φ.mapVars fun _ ↦ Sum.map id fun v ↦ ρ v := by rfl

/-- Satisfaction of an `MSLFPFormula` commutes with variable mappings `mapVars`. -/
@[simp] theorem realize_mapVars [L.MSStructure M] {Ξpos Ξneg : List (List S)} {Γ Δ : List S}
    {g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s} {φ : MSLFPFormula L α Ξpos Ξneg Γ}
    {v' : ∀ s, β s → M s} {Rpos : ∀ ⦃δ⦄, BVar Ξpos δ → Set (RelTuple M δ)}
    {Rneg : ∀ ⦃δ⦄, BVar Ξneg δ → Set (RelTuple M δ)} {xs' : ∀ ⦃s⦄, BVar Δ s → M s} :
    (φ.mapVars g).Realize v' Rpos Rneg xs' ↔
      φ.Realize (fun s a ↦ Sum.elim (v' s) (@xs' s) (g (Sum.inl a))) Rpos Rneg
        (fun ⦃s⦄ u ↦ Sum.elim (v' s) (@xs' s) (g (Sum.inr u))) := by
  induction φ generalizing Δ xs' with
  | falsum => rfl
  | equal =>
    simp only [mapVars, realize_equal, MSTerm.realize_relabel]
    congr! 2 <;> funext s x <;> cases x <;> rfl
  | rel =>
    simp only [mapVars, realize_rel, MSTerm.realize_relabel]
    congr! 3; funext s x; cases x <;> rfl
  | relVar X ts =>
    simp only [mapVars, realize_relVar, MSTerm.realize_relabel]
    suffices h : (fun ⦃_⦄ u ↦ (ts u).realize (fun r a ↦ Sum.elim (v' r) (@xs' r) (g a))) =
        (fun ⦃_⦄ u ↦ (ts u).realize (fun r ↦ Sum.elim
          (fun a ↦ Sum.elim (v' r) (@xs' r) (g (Sum.inl a)))
          (fun w ↦ Sum.elim (v' r) (@xs' r) (g (Sum.inr w))))) by rw [h]
    funext s u; congr 1; funext r x; cases x <;> rfl
  | not _ ih => simp [ih]
  | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all s₀ _ ih =>
    simp only [mapVars, realize_all, ih]; refine forall_congr' fun a ↦ ?_
    have hinl := BVar.sumElim_append_liftVarMapAppend_inl [s₀] g v' (BVar.cons a BVar.elimNil) xs'
    have hinr := BVar.sumElim_append_liftVarMapAppend_inr [s₀] g v' (BVar.cons a BVar.elimNil) xs'
    simp only [List.singleton_append, BVar.append_cons_left, BVar.append_nil_left,
      BVar.liftVarMapAppend_cons, BVar.liftVarMapAppend_nil] at hinl hinr
    rw [hinl, hinr]
  | ex s₀ _ ih =>
    simp only [mapVars, realize_ex, ih]; refine exists_congr fun a ↦ ?_
    have hinl := BVar.sumElim_append_liftVarMapAppend_inl [s₀] g v' (BVar.cons a BVar.elimNil) xs'
    have hinr := BVar.sumElim_append_liftVarMapAppend_inr [s₀] g v' (BVar.cons a BVar.elimNil) xs'
    simp only [List.singleton_append, BVar.append_cons_left, BVar.append_nil_left,
      BVar.liftVarMapAppend_cons, BVar.liftVarMapAppend_nil] at hinl hinr
    rw [hinl, hinr]
  | lfp δ θ ts ih =>
    simp only [mapVars, realize_lfp, MSTerm.realize_relabel]
    have hts : ((fun ⦃_⦄ u ↦ (ts u).realize (fun s' a ↦ Sum.elim (v' s') (@xs' s') (g a))) :
          RelTuple M δ) =
        (fun ⦃_⦄ u ↦ (ts u).realize (fun r ↦ Sum.elim
          (fun a ↦ Sum.elim (v' r) (@xs' r) (g (Sum.inl a)))
          (fun w ↦ Sum.elim (v' r) (@xs' r) (g (Sum.inr w))))) := by
      funext s u; congr 1; funext r x; cases x <;> rfl
    have hop : (θ.mapVars (BVar.liftVarMapAppend δ g)).lfpOperator v' Rpos Rneg xs' =
        θ.lfpOperator (fun s a ↦ Sum.elim (v' s) (@xs' s) (g (Sum.inl a))) Rpos Rneg
          (fun ⦃s⦄ u ↦ Sum.elim (v' s) (@xs' s) (g (Sum.inr u))) := by
      ext U tup; simp only [mem_lfpOperator_iff, ih]
      rw [BVar.sumElim_append_liftVarMapAppend_inl, BVar.sumElim_append_liftVarMapAppend_inr]
    rw [hts, hop]

end MSLFPFormula

namespace MSLFPBoundedFormula

/-- Variable renaming on closed-relation `MSLFPBoundedFormula`s. -/
protected abbrev mapVars {Γ Δ : List S} (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s)
    (φ : L.MSLFPBoundedFormula α Γ) : L.MSLFPBoundedFormula β Δ := MSLFPFormula.mapVars g φ

/-- Free-variable renaming on closed-relation `MSLFPBoundedFormula`s. -/
protected abbrev relabelFree (g : ∀ ⦃s⦄, α s → β s) {Γ : List S}
    (φ : L.MSLFPBoundedFormula α Γ) : L.MSLFPBoundedFormula β Γ := MSLFPFormula.relabelFree g φ

/-- Bound-variable renaming on closed-relation `MSLFPBoundedFormula`s. -/
protected abbrev renameBound {Γ Δ : List S} (ρ : ∀ ⦃s⦄, BVar Γ s → BVar Δ s)
    (φ : L.MSLFPBoundedFormula α Γ) : L.MSLFPBoundedFormula α Δ := MSLFPFormula.renameBound ρ φ

/-- Satisfaction of an `MSLFPBoundedFormula` commutes with `mapVars`. -/
@[simp] theorem realize_mapVars [L.MSStructure M] {Γ Δ : List S}
    {g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s} {φ : L.MSLFPBoundedFormula α Γ}
    {v' : ∀ s, β s → M s} {xs' : ∀ ⦃s⦄, BVar Δ s → M s} :
    MSLFPBoundedFormula.Realize (MSLFPBoundedFormula.mapVars g φ) v' xs' ↔
      φ.Realize (fun s a ↦ Sum.elim (v' s) (@xs' s) (g (Sum.inl a)))
        (fun ⦃s⦄ u ↦ Sum.elim (v' s) (@xs' s) (g (Sum.inr u))) := MSLFPFormula.realize_mapVars

/-- Satisfaction of an `MSLFPBoundedFormula` commutes with `relabelFree`. -/
@[simp] lemma realize_relabelFree [L.MSStructure M] {Γ : List S} {g : ∀ ⦃s⦄, α s → β s}
    {φ : L.MSLFPBoundedFormula α Γ} {v' : ∀ s, β s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s} :
    MSLFPBoundedFormula.Realize (MSLFPBoundedFormula.relabelFree g φ) v' xs ↔
      φ.Realize (fun s a ↦ v' s (g a)) xs := by
  simp [realize_def, MSLFPFormula.relabelFree_def]

/-- Satisfaction of an `MSLFPBoundedFormula` commutes with `renameBound`. -/
@[simp] lemma realize_renameBound [L.MSStructure M] {Γ Δ : List S}
    {ρ : ∀ ⦃s⦄, BVar Γ s → BVar Δ s} {φ : L.MSLFPBoundedFormula α Γ}
    {v : ∀ s, α s → M s} {xs' : ∀ ⦃s⦄, BVar Δ s → M s} :
    MSLFPBoundedFormula.Realize (MSLFPBoundedFormula.renameBound ρ φ) v xs' ↔
      φ.Realize v (fun ⦃_⦄ u ↦ xs' (ρ u)) := by
  simp [realize_def, MSLFPFormula.renameBound_def]

end MSLFPBoundedFormula

/-- Canonical embedding of multi-sorted first-order bounded formulas into `MSLFPBoundedFormula`. -/
@[simp] def MSBoundedFormula.toLFP : ∀ {Γ : List S},
    L.MSBoundedFormula α Γ → L.MSLFPBoundedFormula α Γ
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .rel R ts => .rel R ts
  | _, .imp φ₁ φ₂ => MSLFPBoundedFormula.imp φ₁.toLFP φ₂.toLFP
  | _, .all s φ => .all s φ.toLFP

/-- `MSBoundedFormula.toLFP` preserves and reflects Tarski satisfaction on all structures. -/
@[simp] theorem MSBoundedFormula.realize_toLFP [L.MSStructure M] {Γ : List S}
    (φ : L.MSBoundedFormula α Γ) (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    φ.toLFP.Realize v xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum | equal | rel => rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ _ ih => simp [ih]

/-- Canonical embedding of multi-sorted first-order sentences into `MSLFPSentence`. -/
def MSSentence.toLFP (φ : L.MSSentence) : L.MSLFPSentence := MSBoundedFormula.toLFP φ

lemma MSSentence.toLFP_def (φ : L.MSSentence) : φ.toLFP = MSBoundedFormula.toLFP φ := by rfl

/-- `MSSentence.toLFP` preserves and reflects sentence satisfaction. -/
@[simp] theorem MSSentence.realize_toLFP [L.MSStructure M] (φ : L.MSSentence) :
    φ.toLFP.Realize M ↔ M ⊨ φ :=
  MSBoundedFormula.realize_toLFP φ (fun _ ↦ Empty.elim) BVar.elimNil

namespace LHom

/-- Translates a polarity-tracked `MSLFPFormula` along a language morphism `ϕ : L →ᴸ L'`. -/
@[simp] def onLFPFormula (ϕ : L →ᴸ L') :
    ∀ {Ξpos Ξneg : List (List S)} {Γ : List S},
      MSLFPFormula L α Ξpos Ξneg Γ → MSLFPFormula L' α Ξpos Ξneg Γ
  | _, _, _, .falsum => .falsum
  | _, _, _, .equal t₁ t₂ => .equal (ϕ.onTerm t₁) (ϕ.onTerm t₂)
  | _, _, _, .rel R ts => .rel (ϕ.onRelation R) (fun i ↦ ϕ.onTerm (ts i))
  | _, _, _, .relVar X ts => .relVar X (fun ⦃_⦄ u ↦ ϕ.onTerm (ts u))
  | _, _, _, .not φ => .not (ϕ.onLFPFormula φ)
  | _, _, _, .inf φ ψ => .inf (ϕ.onLFPFormula φ) (ϕ.onLFPFormula ψ)
  | _, _, _, .sup φ ψ => .sup (ϕ.onLFPFormula φ) (ϕ.onLFPFormula ψ)
  | _, _, _, .all s φ => .all s (ϕ.onLFPFormula φ)
  | _, _, _, .ex s φ => .ex s (ϕ.onLFPFormula φ)
  | _, _, _, .lfp δ φ ts => .lfp δ (ϕ.onLFPFormula φ) (fun ⦃_⦄ u ↦ ϕ.onTerm (ts u))

/-- Translates a closed-relation `MSLFPBoundedFormula` along `ϕ : L →ᴸ L'`. -/
abbrev onLFPBoundedFormula (ϕ : L →ᴸ L') {Γ : List S} (φ : L.MSLFPBoundedFormula α Γ) :
    L'.MSLFPBoundedFormula α Γ := ϕ.onLFPFormula φ

/-- Translates an `MSLFPSentence` along `ϕ : L →ᴸ L'`. -/
abbrev onLFPSentence (ϕ : L →ᴸ L') (φ : L.MSLFPSentence) : L'.MSLFPSentence :=
  ϕ.onLFPBoundedFormula φ

@[simp, grind =] lemma id_onLFPFormula {Ξpos Ξneg : List (List S)} {Γ : List S}
    (φ : MSLFPFormula L α Ξpos Ξneg Γ) : (LHom.id L).onLFPFormula φ = φ := by
  induction φ with
  | falsum => rfl
  | equal | rel | relVar => simp
  | not _ ih | all _ _ ih | ex _ _ ih | lfp _ _ _ ih => simp [ih]
  | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ => simp [ih₁, ih₂]

lemma comp_onLFPFormula (ψ : L' →ᴸ L'') (ϕ : L →ᴸ L')
    {Ξpos Ξneg : List (List S)} {Γ : List S} (φ : MSLFPFormula L α Ξpos Ξneg Γ) :
    (ψ.comp ϕ).onLFPFormula φ = ψ.onLFPFormula (ϕ.onLFPFormula φ) := by
  induction φ with
  | falsum => rfl
  | equal | rel | relVar => simp [comp_onTerm]
  | not _ ih | all _ _ ih | ex _ _ ih => simp [ih]
  | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lfp _ _ _ ih => simp [ih, comp_onTerm]

section Expansion

variable [MSStructure L M]

/-- Satisfaction of an `MSLFPFormula` commutes with language morphisms on expansions. -/
@[simp] theorem realize_onLFPFormula [MSStructure L' M] (ϕ : L →ᴸ L')
    [ϕ.IsExpansionOn M] {Ξpos Ξneg : List (List S)} {Γ : List S}
    (φ : MSLFPFormula L α Ξpos Ξneg Γ) (v : ∀ s, α s → M s)
    (Rpos : ∀ ⦃δ⦄, BVar Ξpos δ → Set (RelTuple M δ))
    (Rneg : ∀ ⦃δ⦄, BVar Ξneg δ → Set (RelTuple M δ)) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    (ϕ.onLFPFormula φ).Realize v Rpos Rneg xs ↔ φ.Realize v Rpos Rneg xs := by
  induction φ with
  | falsum => rfl
  | equal | relVar => simp
  | rel => simp [LHom.map_onRelation (ϕ := ϕ)]
  | not _ ih | all _ _ ih | ex _ _ ih => simp [ih]
  | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lfp δ θ ts ih =>
    simp only [onLFPFormula, MSLFPFormula.realize_lfp, ϕ.realize_onTerm]
    have hop : (ϕ.onLFPFormula θ).lfpOperator v Rpos Rneg xs = θ.lfpOperator v Rpos Rneg xs := by
      ext U tup
      exact ih (BVar.cons (M := fun δ' ↦ Set (RelTuple M δ')) U Rpos) Rneg (BVar.append tup xs)
    rw [hop]

/-- Satisfaction of an `MSLFPBoundedFormula` commutes with language morphisms on expansions. -/
@[simp] theorem realize_onLFPBoundedFormula [MSStructure L' M] (ϕ : L →ᴸ L')
    [ϕ.IsExpansionOn M] {Γ : List S} (φ : L.MSLFPBoundedFormula α Γ)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    MSLFPBoundedFormula.Realize (ϕ.onLFPBoundedFormula φ) v xs ↔ φ.Realize v xs :=
  ϕ.realize_onLFPFormula φ v BVar.elimNil BVar.elimNil xs

@[simp] lemma realize_onLFPSentence [MSStructure L' M] (ϕ : L →ᴸ L')
    [ϕ.IsExpansionOn M] (φ : L.MSLFPSentence) :
    MSLFPSentence.Realize M (ϕ.onLFPSentence φ) ↔ φ.Realize M :=
  ϕ.realize_onLFPBoundedFormula φ (fun _ ↦ Empty.elim) BVar.elimNil

end Expansion

end LHom

/-- Translating an `MSLFPBoundedFormula` along `L₀.toLHom` agrees with satisfaction in
`L₀.reductAmbient M`. -/
theorem Sublanguage.realize_onLFPBoundedFormula [L.MSStructure M] (L₀ : L.Sublanguage)
    {Γ : List S} (φ : L₀.toLanguage.MSLFPBoundedFormula α Γ)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    MSLFPBoundedFormula.Realize (L₀.toLHom.onLFPBoundedFormula φ) v xs ↔
      @MSLFPBoundedFormula.Realize S L₀.toLanguage M (L₀.reductAmbient M) α Γ φ v xs := by
  let _ : L₀.toLanguage.MSStructure M := L₀.reductAmbient M
  rw [Sublanguage.reductAmbient_def]
  have _ : L₀.toLHom.IsExpansionOn M := L₀.toLHom.isExpansionOn_reduct M
  exact L₀.toLHom.realize_onLFPBoundedFormula φ v xs

/-- Equivalence on `δ`-tuples induced by a multi-sorted structure isomorphism `e : M ≃[L] N`. -/
def Equiv.relTupleEquiv [L.MSStructure M] [L.MSStructure N] (e : M ≃[L] N) (δ : List S) :
    RelTuple M δ ≃ RelTuple N δ where
  toFun tup := fun ⦃s⦄ u ↦ e s (tup u)
  invFun tup' := fun ⦃s⦄ u ↦ e.symm s (tup' u)
  left_inv tup := by funext s u; simp
  right_inv tup' := by funext s u; simp

@[simp] lemma Equiv.relTupleEquiv_apply [L.MSStructure M] [L.MSStructure N] (e : M ≃[L] N)
    (δ : List S) (tup : RelTuple M δ) {s : S} (u : BVar δ s) :
    e.relTupleEquiv δ tup u = e s (tup u) := by rfl

@[simp] lemma Equiv.relTupleEquiv_symm_apply [L.MSStructure M] [L.MSStructure N] (e : M ≃[L] N)
    (δ : List S) (tup' : RelTuple N δ) {s : S} (u : BVar δ s) :
    (e.relTupleEquiv δ).symm tup' u = e.symm s (tup' u) := by rfl

/-- Multi-sorted structure isomorphisms preserve and reflect satisfaction of `MSLFPFormula`s. -/
theorem Equiv.realize_lfpFormula [L.MSStructure M] [L.MSStructure N] (e : M ≃[L] N)
    {Ξpos Ξneg : List (List S)} {Γ : List S} (φ : MSLFPFormula L α Ξpos Ξneg Γ)
    (v : ∀ s, α s → M s) (Rpos : ∀ ⦃δ⦄, BVar Ξpos δ → Set (RelTuple M δ))
    (Rneg : ∀ ⦃δ⦄, BVar Ξneg δ → Set (RelTuple M δ)) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    φ.Realize (fun s a ↦ e s (v s a))
      (fun ⦃δ⦄ X ↦ (e.relTupleEquiv δ).symm ⁻¹' Rpos X)
      (fun ⦃δ⦄ Y ↦ (e.relTupleEquiv δ).symm ⁻¹' Rneg Y)
      (fun ⦃s⦄ u ↦ e s (xs u)) ↔ φ.Realize v Rpos Rneg xs := by
  have hsum : ∀ {Δ : List S} (ys : ∀ ⦃s⦄, BVar Δ s → M s) {s : S}
      (t : L.MSTerm (fun r ↦ α r ⊕ BVar Δ r) s),
      t.realize (fun r ↦ Sum.elim (fun a ↦ e r (v r a)) (fun u ↦ e r (ys u))) =
        e s (t.realize (fun r ↦ Sum.elim (v r) (@ys r))) := by
    intro Δ ys s t; rw [← e.realize_term]; congr 1; funext r x; cases x <;> rfl
  induction φ with
  | falsum => rfl
  | equal => simp [hsum, (e.toEquiv _).injective.eq_iff]
  | rel => simp [hsum, e.map_rel]
  | relVar X ts =>
    simp only [MSLFPFormula.realize_relVar, Set.mem_preimage]
    suffices h : (e.relTupleEquiv _).symm
        (fun ⦃_⦄ u ↦ (ts u).realize (fun r ↦ Sum.elim (fun a ↦ e r (v r a))
          (fun w ↦ e r (xs w)))) =
        (fun ⦃_⦄ u ↦ (ts u).realize (fun r ↦ Sum.elim (v r) (@xs r))) by rw [h]
    funext s u; simp [hsum]
  | not _ ih => simp [ih]
  | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all s₀ _ ih =>
    simp only [MSLFPFormula.realize_all]
    refine ⟨fun h a ↦ (ih Rpos Rneg (BVar.cons a xs)).mp ?_, fun h b ↦ ?_⟩
    · rw [BVar.comp_cons (fun s x ↦ e s x) a xs]; exact h (e s₀ a)
    · have h' := (ih Rpos Rneg (BVar.cons (e.symm s₀ b) xs)).mpr (h (e.symm s₀ b))
      rwa [BVar.comp_cons (fun s x ↦ e s x) (e.symm s₀ b) xs, e.apply_symm_apply s₀ b] at h'
  | ex s₀ _ ih =>
    simp only [MSLFPFormula.realize_ex]; refine ⟨?_, ?_⟩
    · rintro ⟨b, hb⟩
      refine ⟨e.symm s₀ b, (ih Rpos Rneg (BVar.cons (e.symm s₀ b) xs)).mp ?_⟩
      rwa [BVar.comp_cons (fun s x ↦ e s x) (e.symm s₀ b) xs, e.apply_symm_apply s₀ b]
    · rintro ⟨a, ha⟩; refine ⟨e s₀ a, ?_⟩
      rw [← BVar.comp_cons (fun s x ↦ e s x) a xs]; exact (ih Rpos Rneg (BVar.cons a xs)).mpr ha
  | lfp δ θ ts ih =>
    simp only [MSLFPFormula.realize_lfp]
    have hcons : ∀ (U : Set (RelTuple M δ)),
        BVar.cons (M := fun δ' ↦ Set (RelTuple N δ')) ((e.relTupleEquiv δ).symm ⁻¹' U)
          (fun ⦃δ'⦄ X ↦ (e.relTupleEquiv δ').symm ⁻¹' Rpos X) =
        fun ⦃δ'⦄ X ↦ (e.relTupleEquiv δ').symm ⁻¹'
          (BVar.cons (M := fun δ'' ↦ Set (RelTuple M δ'')) U Rpos X) := by
      intro U; funext δ' X; cases X <;> rfl
    refine ⟨fun hN U hU ↦ ?_, fun hM V hV ↦ ?_⟩
    · have hV : θ.lfpOperator (fun s a ↦ e s (v s a))
          (fun ⦃δ'⦄ X ↦ (e.relTupleEquiv δ').symm ⁻¹' Rpos X)
          (fun ⦃δ'⦄ Y ↦ (e.relTupleEquiv δ').symm ⁻¹' Rneg Y)
          (fun ⦃s⦄ u ↦ e s (xs u)) ((e.relTupleEquiv δ).symm ⁻¹' U) ⊆
          (e.relTupleEquiv δ).symm ⁻¹' U := by
        intro tup' htup'
        simp only [MSLFPFormula.mem_lfpOperator_iff] at htup'
        rw [hcons U] at htup'
        have happ : BVar.append tup' (fun ⦃s⦄ u ↦ e s (xs u)) =
            fun ⦃s⦄ u ↦ e s (BVar.append ((e.relTupleEquiv δ).symm tup') xs u) := by
          rw [BVar.comp_append (fun s x ↦ e s x)]; congr 1; funext s u; simp
        rw [happ] at htup'
        exact hU ((ih (BVar.cons (M := fun δ' ↦ Set (RelTuple M δ')) U Rpos) Rneg
          (BVar.append ((e.relTupleEquiv δ).symm tup') xs)).mp htup')
      have hmem : (fun ⦃_⦄ u ↦ (ts u).realize (fun r ↦ Sum.elim (fun a ↦ e r (v r a))
          (fun w ↦ e r (xs w)))) ∈ (e.relTupleEquiv δ).symm ⁻¹' U := hN _ hV
      simp only [Set.mem_preimage] at hmem
      convert hmem using 1; funext s u; simp [hsum]
    · have hU : θ.lfpOperator v Rpos Rneg xs (e.relTupleEquiv δ ⁻¹' V) ⊆
          e.relTupleEquiv δ ⁻¹' V := by
        intro tup htup
        have htup' := (ih (BVar.cons (M := fun δ' ↦ Set (RelTuple M δ'))
          (e.relTupleEquiv δ ⁻¹' V) Rpos) Rneg (BVar.append tup xs)).mpr htup
        rw [← hcons (e.relTupleEquiv δ ⁻¹' V), BVar.comp_append (fun s x ↦ e s x)] at htup'
        have hpre : (e.relTupleEquiv δ).symm ⁻¹' (e.relTupleEquiv δ ⁻¹' V) = V := by ext w; simp
        rw [hpre] at htup'
        exact hV htup'
      have hmem : (fun ⦃_⦄ u ↦ (ts u).realize (fun r ↦ Sum.elim (v r) (@xs r))) ∈
          e.relTupleEquiv δ ⁻¹' V := hM _ hU
      simp only [Set.mem_preimage] at hmem
      convert hmem using 1; funext s u; exact hsum xs (ts u)

/-- Multi-sorted structure isomorphisms preserve and reflect all `MSLFPBoundedFormula`s. -/
@[simp] theorem Equiv.realize_lfpBoundedFormula [L.MSStructure M] [L.MSStructure N] (e : M ≃[L] N)
    {Γ : List S} (φ : L.MSLFPBoundedFormula α Γ)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    MSLFPBoundedFormula.Realize φ (fun s a ↦ e s (v s a)) (fun ⦃s⦄ u ↦ e s (xs u)) ↔
      φ.Realize v xs := by
  rw [MSLFPBoundedFormula.realize_def, MSLFPBoundedFormula.realize_def]
  have hnil : (fun ⦃δ : List S⦄ (X : BVar ([] : List (List S)) δ) ↦
      (e.relTupleEquiv δ).symm ⁻¹'
        (BVar.elimNil (M := fun δ' ↦ Set (RelTuple M δ')) X)) = BVar.elimNil :=
    BVar.eq_elimNil _
  have h := e.realize_lfpFormula φ v BVar.elimNil BVar.elimNil xs
  rwa [hnil] at h

/-- Isomorphic multi-sorted structures satisfy the exact same `MSLFPSentence`s. -/
theorem Equiv.realize_lfpSentence [L.MSStructure M] [L.MSStructure N] (e : M ≃[L] N)
    (φ : L.MSLFPSentence) : φ.Realize M ↔ φ.Realize N := by
  have h := e.realize_lfpBoundedFormula φ (fun _ ↦ Empty.elim) BVar.elimNil
  have hv : (fun s (a : Empty) ↦ e s (Empty.elim a)) = fun _ ↦ Empty.elim :=
    funext fun _ ↦ funext fun a ↦ a.elim
  have hxs : (fun ⦃s⦄ (u : BVar ([] : List S) s) ↦ e s (BVar.elimNil u)) = BVar.elimNil :=
    BVar.eq_elimNil _
  rw [MSLFPSentence.realize_iff, MSLFPSentence.realize_iff]
  rw [hv, hxs] at h
  exact h.symm

end TranslationsAndMorphisms

section FiniteStructuresAndTransitiveClosure

variable {S : Type w} {L : MSLanguage.{u, v, w} S} {M : S → Type w₁} {α : S → Type z}

/-- Finite Kleene stabilization: on a finite carrier `τ`, `OrderHom.lfp F` stabilizes after
`Fintype.card τ` iterations of `F` from `⊥`. -/
theorem lfp_eq_iterate_card {τ : Type*} [Fintype τ] (F : Set τ →o Set τ) :
    OrderHom.lfp F = (F^[Fintype.card τ]) ⊥ := by
  classical
  set seq : ℕ → Set τ := fun k ↦ (F^[k]) ⊥
  have hle_lfp : ∀ k, seq k ≤ OrderHom.lfp F := fun k ↦ by
    induction k with
    | zero => exact bot_le
    | succ k ih =>
      calc seq (k + 1) = F (seq k) := Function.iterate_succ_apply' F k ⊥
        _ ≤ F (OrderHom.lfp F) := F.monotone ih
        _ = OrderHom.lfp F := OrderHom.map_lfp F
  have hstep : ∀ k, seq k ≤ seq (k + 1) := fun k ↦ by
    induction k with
    | zero => exact bot_le
    | succ k ih =>
      calc seq (k + 1) = F (seq k) := Function.iterate_succ_apply' F k ⊥
        _ ≤ F (seq (k + 1)) := F.monotone ih
        _ = seq (k + 2) := (Function.iterate_succ_apply' F (k + 1) ⊥).symm
  have hfixed_from : ∀ {k m : ℕ}, seq (k + 1) = seq k → k ≤ m → seq (m + 1) = seq m := by
    intro k m hk hkm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    induction d with
    | zero => simpa using hk
    | succ d ih =>
      calc seq (k + (d + 1) + 1) = F (seq (k + d + 1)) :=
            Function.iterate_succ_apply' F (k + d + 1) ⊥
        _ = F (seq (k + d)) := by rw [ih (Nat.le_add_right k d)]
        _ = seq (k + d + 1) := (Function.iterate_succ_apply' F (k + d) ⊥).symm
  have hpre : F (seq (Fintype.card τ)) ≤ seq (Fintype.card τ) := by
    rw [← Function.iterate_succ_apply' F (Fintype.card τ) ⊥]
    by_cases hex : ∃ k < Fintype.card τ, seq (k + 1) = seq k
    · obtain ⟨k, hk, heq⟩ := hex
      exact le_of_eq (hfixed_from heq (Nat.le_of_lt hk))
    · push Not at hex
      have hcard : ∀ j ≤ Fintype.card τ, j ≤ (seq j).toFinset.card := fun j hj ↦ by
        induction j with
        | zero => exact Nat.zero_le _
        | succ j ih =>
          have hjlt : j < Fintype.card τ := Nat.lt_of_succ_le hj
          have hss : (seq j).toFinset ⊂ (seq (j + 1)).toFinset := by
            rw [Set.toFinset_ssubset_toFinset]
            exact ssubset_of_subset_of_ne (hstep j) (Ne.symm (hex j hjlt))
          exact Nat.succ_le_of_lt
            (lt_of_le_of_lt (ih (Nat.le_of_lt hjlt)) (Finset.card_lt_card hss))
      have huniv : (seq (Fintype.card τ)).toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (hcard _ le_rfl))
      have htop : seq (Fintype.card τ) = Set.univ := Set.toFinset_inj.mp (by simpa using huniv)
      rw [htop]; exact Set.subset_univ _
  exact le_antisymm (OrderHom.lfp_le F hpre) (hle_lfp (Fintype.card τ))

namespace MSLFPFormula

/-- Computable Boolean evaluator for `MSLFPFormula` on a finite structure with decidable equality
and decidable base relations, iterating each `lfp` operator `Fintype.card (RelTuple M δ)` times. -/
def evalBool [L.MSStructure M] [∀ s, Fintype (M s)] [∀ s, DecidableEq (M s)]
    (hrel : ∀ {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ) (xs : ∀ i, M (σ i)),
      Decidable (xs ∈ MSStructure.relMap R)) :
    ∀ {Ξpos Ξneg : List (List S)} {Γ : List S},
      MSLFPFormula L α Ξpos Ξneg Γ → (∀ s, α s → M s) →
      (∀ ⦃δ⦄, BVar Ξpos δ → Finset (RelTuple M δ)) →
      (∀ ⦃δ⦄, BVar Ξneg δ → Finset (RelTuple M δ)) →
      (∀ ⦃s⦄, BVar Γ s → M s) → Bool
  | _, _, _, .falsum, _, _, _, _ => false
  | _, _, _, .equal t₁ t₂, v, _, _, xs =>
      decide (t₁.realize (fun s ↦ Sum.elim (v s) (@xs s)) =
        t₂.realize (fun s ↦ Sum.elim (v s) (@xs s)))
  | _, _, _, .rel R ts, v, _, _, xs =>
      @decide _ (hrel R (fun i ↦ (ts i).realize (fun s ↦ Sum.elim (v s) (@xs s))))
  | _, _, _, .relVar X ts, v, Rpos, _, xs =>
      decide ((fun ⦃_⦄ u ↦ (ts u).realize (fun r ↦ Sum.elim (v r) (@xs r))) ∈ Rpos X)
  | _, _, _, .not φ, v, Rpos, Rneg, xs => !(φ.evalBool hrel v Rneg Rpos xs)
  | _, _, _, .inf φ ψ, v, Rpos, Rneg, xs =>
      (φ.evalBool hrel v Rpos Rneg xs) && (ψ.evalBool hrel v Rpos Rneg xs)
  | _, _, _, .sup φ ψ, v, Rpos, Rneg, xs =>
      (φ.evalBool hrel v Rpos Rneg xs) || (ψ.evalBool hrel v Rpos Rneg xs)
  | _, _, _, .all s₀ φ, v, Rpos, Rneg, xs =>
      decide (∀ a : M s₀, φ.evalBool hrel v Rpos Rneg (BVar.cons a xs) = true)
  | _, _, _, .ex s₀ φ, v, Rpos, Rneg, xs =>
      decide (∃ a : M s₀, φ.evalBool hrel v Rpos Rneg (BVar.cons a xs) = true)
  | _, _, _, .lfp δ φ ts, v, Rpos, Rneg, xs =>
      let step : Finset (RelTuple M δ) → Finset (RelTuple M δ) :=
        fun U ↦ Finset.univ.filter fun tup ↦
          φ.evalBool hrel v (BVar.cons (M := fun δ' ↦ Finset (RelTuple M δ')) U Rpos) Rneg
            (BVar.append tup xs)
      decide ((fun ⦃_⦄ u ↦ (ts u).realize (fun r ↦ Sum.elim (v r) (@xs r))) ∈
        (step^[Fintype.card (RelTuple M δ)]) ∅)

/-- Soundness and completeness of `MSLFPFormula.evalBool` on finite structures. -/
theorem evalBool_eq_true_iff [L.MSStructure M] [∀ s, Fintype (M s)] [∀ s, DecidableEq (M s)]
    (hrel : ∀ {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ) (xs : ∀ i, M (σ i)),
      Decidable (xs ∈ MSStructure.relMap R))
    {Ξpos Ξneg : List (List S)} {Γ : List S} (φ : MSLFPFormula L α Ξpos Ξneg Γ)
    (v : ∀ s, α s → M s) (Rpos : ∀ ⦃δ⦄, BVar Ξpos δ → Finset (RelTuple M δ))
    (Rneg : ∀ ⦃δ⦄, BVar Ξneg δ → Finset (RelTuple M δ)) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    φ.evalBool hrel v Rpos Rneg xs = true ↔
      φ.Realize v (fun ⦃δ⦄ X ↦ (Rpos X : Set (RelTuple M δ)))
        (fun ⦃δ⦄ Y ↦ (Rneg Y : Set (RelTuple M δ))) xs := by
  induction φ with
  | falsum | equal | relVar => simp [evalBool]
  | rel R ts =>
    let _ := hrel R (fun i ↦ (ts i).realize (fun s ↦ Sum.elim (v s) (@xs s)))
    simp [evalBool]
  | not _ ih => rw [evalBool, Bool.not_eq_true', ← Bool.not_eq_true, ih]; rfl
  | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ => simp [evalBool, ih₁, ih₂]
  | all _ _ ih | ex _ _ ih => simp [evalBool, ih]
  | lfp δ θ ts ih =>
    simp only [evalBool, decide_eq_true_eq, realize_lfp]
    set step : Finset (RelTuple M δ) → Finset (RelTuple M δ) :=
      fun U ↦ Finset.univ.filter fun tup ↦
        θ.evalBool hrel v (BVar.cons (M := fun δ' ↦ Finset (RelTuple M δ')) U Rpos) Rneg
          (BVar.append tup xs)
    set F := θ.lfpOperator v (fun ⦃δ'⦄ X ↦ (Rpos X : Set (RelTuple M δ')))
      (fun ⦃δ'⦄ Y ↦ (Rneg Y : Set (RelTuple M δ'))) xs
    have hstep_coe : ∀ U : Finset (RelTuple M δ),
        ((step U : Finset (RelTuple M δ)) : Set (RelTuple M δ)) = F (U : Set (RelTuple M δ)) := by
      intro U; ext tup
      have hcons : (fun ⦃δ'⦄ (X : BVar _ δ') ↦
            ((BVar.cons (M := fun δ'' ↦ Finset (RelTuple M δ'')) U Rpos X :
              Finset (RelTuple M δ')) : Set (RelTuple M δ'))) =
          BVar.cons (M := fun δ' ↦ Set (RelTuple M δ')) (U : Set (RelTuple M δ))
            (fun ⦃δ'⦄ X ↦ (Rpos X : Set (RelTuple M δ'))) := by
        funext δ' X; cases X <;> rfl
      simp [step, F, ih, hcons]
    have hiter_coe : ∀ k : ℕ,
        (((step^[k]) ∅ : Finset (RelTuple M δ)) : Set (RelTuple M δ)) = (F^[k]) ⊥ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep_coe, ihk]
    rw [← Finset.mem_coe, hiter_coe, ← lfp_eq_iterate_card F]

end MSLFPFormula

/-- Effective decidability of `MSLFPBoundedFormula.Realize` on finite structures. -/
def MSLFPBoundedFormula.decidableRealize [L.MSStructure M] [∀ s, Fintype (M s)]
    [∀ s, DecidableEq (M s)]
    (hrel : ∀ {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ) (xs : ∀ i, M (σ i)),
      Decidable (xs ∈ MSStructure.relMap R))
    {Γ : List S} (φ : L.MSLFPBoundedFormula α Γ)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) : Decidable (φ.Realize v xs) :=
  decidable_of_iff (φ.evalBool hrel v BVar.elimNil BVar.elimNil xs = true) <| by
    rw [MSLFPFormula.evalBool_eq_true_iff, MSLFPBoundedFormula.realize_def]
    have hnil : (fun ⦃δ : List S⦄ (X : BVar ([] : List (List S)) δ) ↦
        ((BVar.elimNil (M := fun δ' ↦ Finset (RelTuple M δ')) X :
          Finset (RelTuple M δ)) : Set (RelTuple M δ))) = BVar.elimNil := BVar.eq_elimNil _
    rw [hnil]

/-- Effective decidability of `MSLFPSentence.Realize` on finite structures. -/
def MSLFPSentence.decidableRealize [L.MSStructure M] [∀ s, Fintype (M s)] [∀ s, DecidableEq (M s)]
    (hrel : ∀ {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ) (xs : ∀ i, M (σ i)),
      Decidable (xs ∈ MSStructure.relMap R))
    (φ : L.MSLFPSentence) : Decidable (φ.Realize M) :=
  MSLFPBoundedFormula.decidableRealize hrel φ (fun _ ↦ Empty.elim) BVar.elimNil

/-- Closed-relation $\mathrm{FO}(\mathrm{LFP})$ bounded formula expressing the transitive closure
of a homogeneous binary relation symbol `R : L.Relations 2 (fun _ ↦ s)`. -/
def tcFormula {s : S} (R : L.Relations 2 (fun _ ↦ s)) {Γ : List S}
    (t₁ t₂ : L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s) : L.MSLFPBoundedFormula α Γ :=
  .lfp [s, s]
    (.sup
      (.rel R ![.var (.inr .zero), .var (.inr (.succ .zero))])
      (.ex s
        (.inf
          (.rel R ![.var (.inr (.succ .zero)), .var (.inr .zero)])
          (.relVar .zero
            (BVar.cons (.var (.inr .zero))
              (BVar.cons (.var (.inr (.succ (.succ .zero)))) BVar.elimNil))))))
    (BVar.cons t₁ (BVar.cons t₂ BVar.elimNil))

/-- Satisfaction of `tcFormula R t₁ t₂` coincides with `Relation.TransGen` of `R`. -/
theorem realize_tcFormula_iff [L.MSStructure M] {s : S} (R : L.Relations 2 (fun _ ↦ s))
    {Γ : List S} (t₁ t₂ : L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s)
    (v : ∀ r, α r → M r) (xs : ∀ ⦃r⦄, BVar Γ r → M r) :
    (tcFormula R t₁ t₂).Realize v xs ↔
      Relation.TransGen (fun a b : M s ↦ ![a, b] ∈ MSStructure.relMap R)
        (t₁.realize (fun r ↦ Sum.elim (v r) (@xs r)))
        (t₂.realize (fun r ↦ Sum.elim (v r) (@xs r))) := by
  set r : M s → M s → Prop := fun a b ↦ ![a, b] ∈ MSStructure.relMap R
  set body : MSLFPFormula L α [[s, s]] [] ([s, s] ++ Γ) :=
    .sup (.rel R ![.var (.inr .zero), .var (.inr (.succ .zero))])
      (.ex s (.inf (.rel R ![.var (.inr (.succ .zero)), .var (.inr .zero)])
        (.relVar .zero (BVar.cons (.var (.inr .zero))
          (BVar.cons (.var (.inr (.succ (.succ .zero)))) BVar.elimNil)))))
  have hpair : ∀ {Δ : List S} (ta tb : L.MSTerm (fun t ↦ α t ⊕ BVar Δ t) s)
      (ys : ∀ ⦃q⦄, BVar Δ q → M q),
      (fun i : Fin 2 ↦ (![ta, tb] i).realize (fun q ↦ Sum.elim (v q) (@ys q))) =
        ![ta.realize (fun q ↦ Sum.elim (v q) (@ys q)),
          tb.realize (fun q ↦ Sum.elim (v q) (@ys q))] := by
    intro Δ ta tb ys; funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  have hbtup : ∀ {Δ : List S} (ta tb : L.MSTerm (fun t ↦ α t ⊕ BVar Δ t) s)
      (ys : ∀ ⦃q⦄, BVar Δ q → M q),
      (fun ⦃_⦄ (u : BVar [s, s] _) ↦
        (BVar.cons ta (BVar.cons tb BVar.elimNil) u).realize (fun p ↦ Sum.elim (v p) (@ys p))) =
        BVar.cons (ta.realize (fun p ↦ Sum.elim (v p) (@ys p)))
          (BVar.cons (tb.realize (fun p ↦ Sum.elim (v p) (@ys p))) BVar.elimNil) := by
    intro Δ ta tb ys; funext q u
    cases u with | zero => rfl | succ u' => cases u' with | zero => rfl | succ u'' => nomatch u''
  have hbody : ∀ (U : Set (RelTuple M [s, s])) (tup : RelTuple M [s, s]),
      body.Realize v (BVar.cons (M := fun δ' ↦ Set (RelTuple M δ')) U BVar.elimNil) BVar.elimNil
        (BVar.append tup xs) ↔
        r (tup .zero) (tup (.succ .zero)) ∨
          ∃ z : M s, r (tup .zero) z ∧
            BVar.cons z (BVar.cons (tup (.succ .zero)) BVar.elimNil) ∈ U := by
    intro U tup
    have ha₀ : BVar.append tup xs BVar.zero = tup .zero := rfl
    have ha₁ : BVar.append tup xs (BVar.succ BVar.zero) = tup (.succ .zero) := rfl
    simp only [body, MSLFPFormula.realize_sup, MSLFPFormula.realize_rel, MSLFPFormula.realize_ex,
      MSLFPFormula.realize_inf, MSLFPFormula.realize_relVar, BVar.cons_zero, BVar.cons_succ,
      hpair, hbtup, MSTerm.realize_var, Sum.elim_inr, ha₀, ha₁]
    rfl
  rw [tcFormula, MSLFPBoundedFormula.realize_lfp, hbtup]
  refine ⟨fun hmem ↦ ?_, fun htr ↦ ?_⟩
  · have hle : OrderHom.lfp (body.lfpOperator v BVar.elimNil BVar.elimNil xs) ⊆
        { tup : RelTuple M [s, s] | Relation.TransGen r (tup .zero) (tup (.succ .zero)) } := by
      refine MSLFPFormula.lfp_lfpOperator_le body fun tup htup ↦ ?_
      rw [hbody] at htup
      rcases htup with hr | ⟨z, hrz, hz⟩
      · exact Relation.TransGen.single hr
      · exact Relation.TransGen.head hrz hz
    exact hle hmem
  · generalize t₁.realize (fun q ↦ Sum.elim (v q) (@xs q)) = a,
      t₂.realize (fun q ↦ Sum.elim (v q) (@xs q)) = b at htr ⊢
    induction htr using Relation.TransGen.head_induction_on with
    | single hr => rw [MSLFPFormula.mem_lfp_lfpOperator_iff, hbody]; exact .inl hr
    | head hr _ ih => rw [MSLFPFormula.mem_lfp_lfpOperator_iff, hbody]; exact .inr ⟨_, hr, ih⟩

end FiniteStructuresAndTransitiveClosure

end MSLanguage

end FirstOrder
