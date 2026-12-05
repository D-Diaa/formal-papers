module

public import PaperLib.ModelTheory.Infinitary.BooleanValued.Fragment
public import PaperLib.Order.BooleanAlgebra.Quotient
public import PaperLib.SetTheory.Forcing.BooleanCompletion
public import PaperLib.SetTheory.Forcing.GenericValuation

import Mathlib.Order.Zorn

/-!
# Boolean-Valued Models for Infinitary Logics, Mixing, Fullness, and Łoś's Theorem

This module develops Boolean-valued semantics for the infinitary logics $\mathrm{L}_{\kappa\lambda}$
and $\mathrm{L}_{\infty\infty}$ over relational $\lambda$-signatures:

- **Boolean-valued structures (`BVStructure`)**: a nonempty carrier `M`, Boolean equality
  `eqVal : M → M → B` satisfying reflexivity, symmetry, and transitivity, relation interpretations
  `relVal R : (L.arity R → M) → B` satisfying infinitary substitution invariance, and constant
  interpretations `constVal : L.Const → M`. Includes the two-valued (`Bool`) and `Set PUnit`
  Tarski specializations (`TarskiStructure`, `TarskiStructure.toBVStructure`,
  `TarskiStructure.toTwoValuedBV`), reducts along signature morphisms (`BVStructure.reduct`),
  constant expansions (`BVStructure.expandConstants`), and principal-interval relativizations
  `BVStructure.restrictIic` to `Set.Iic a`.
- **Boolean evaluation (`BVStructure.eval`, `BVStructure.evalSentence`)**: recursive truth values
  in a complete Boolean algebra `B`, substitution and renaming laws, signature-morphism
  invariance (`BVStructure.eval_reduct`), and equivalence of `φ.neg` and `φ.moveNegInside`.
- **Substitution invariance for all $\mathrm{L}_{\infty\infty}$ formulas
  (`BVStructure.eval_eq_congr_le`)**: proving that infinitary equality congruence lifts from
  atomic relations to arbitrary $\mathrm{L}_{\infty\infty}$ formulas.
- **Mixing property and existential fullness (`BVStructure.HasMixing`, `BVStructure.IsFull`,
  `BVStructure.HasMixing.isFull`)**: every Boolean-valued model over a complete Boolean algebra
  with the mixing property is full for $\mathrm{L}_{\infty\infty}$.
- **Filter quotients and Łoś's theorem (`BVStructure.quotient`, `BVStructure.los_iff`)**: for a
  `< λ`-complete filter `F`, the quotient structure `M / F` is a well-defined Tarski structure;
  when `M` is full for $\mathrm{L}_{\kappa\lambda}$ and `U` is a `< max κ λ`-complete ultrafilter,
  `M / U ⊨ φ([τ]_U) ↔ ⟦φ(τ)⟧ ∈ U`.
- **Boolean satisfiability and semantic entailment (`IsWeaklyBVSatisfiable`, `IsBVSatisfiable`,
  `IsShSatisfiable`, `IsTarskiSatisfiable`, `ModelsBVM`, `ModelsSh`)**: weak Boolean satisfiability,
  Boolean satisfiability, mixing Boolean satisfiability, semantic consequence over all
  Boolean-valued models ($\models_{\mathrm{BVM}}$) and over mixing models ($\models_{\mathrm{Sh}}$).

## Main declarations

- `InfinitaryLogic.BVStructure`, `InfinitaryLogic.TarskiStructure`,
  `InfinitaryLogic.TarskiStructure.toBVStructure`, `InfinitaryLogic.BVStructure.reduct`,
  `InfinitaryLogic.BVStructure.expandConstants`, `InfinitaryLogic.BVStructure.restrictIic`
- `InfinitaryLogic.BVStructure.evalTerm`, `InfinitaryLogic.BVStructure.eval`,
  `InfinitaryLogic.BVStructure.evalSentence`, `InfinitaryLogic.BVStructure.eval_moveNegInside`,
  `InfinitaryLogic.BVStructure.eval_subst`, `InfinitaryLogic.BVStructure.eval_reduct`
- `InfinitaryLogic.BVStructure.eval_eq_congr_le`,
  `InfinitaryLogic.BVStructure.eval_eq_congr_inf`
- `InfinitaryLogic.BVStructure.HasMixing`, `InfinitaryLogic.BVStructure.IsFullFor`,
  `InfinitaryLogic.BVStructure.IsFull`, `InfinitaryLogic.BVStructure.HasMixing.isFull`,
  `InfinitaryLogic.BVStructure.HasMixing.restrictIic`
- `InfinitaryLogic.BVStructure.quotient`, `InfinitaryLogic.BVStructure.los_iff`
- `InfinitaryLogic.IsWeaklyBVSatisfiable`, `InfinitaryLogic.IsBVSatisfiable`,
  `InfinitaryLogic.IsShSatisfiable`, `InfinitaryLogic.IsTarskiSatisfiable`,
  `InfinitaryLogic.ModelsBVM`, `InfinitaryLogic.ModelsSh`,
  `InfinitaryLogic.EquivBVM`, `InfinitaryLogic.EquivSh`

## Source correspondence

- Literature: John L. Bell, *Set Theory: Boolean-Valued Models and Independence Proofs*
  (Oxford University Press, 2005); Helena Rasiowa and Roman Sikorski, *The Mathematics of
  Metamathematics* (PWN, 1963).
-/

@[expose] public section

universe u v w

open scoped Cardinal

namespace InfinitaryLogic

/-! ### Boolean-valued structures over a complete Boolean algebra -/

/-- A **$\mathsf{B}$-valued model** for a relational signature `L` over a complete Boolean algebra
`B`: a nonempty carrier `M`, Boolean equality satisfying reflexivity/symmetry/transitivity,
relation interpretations satisfying infinitary substitution invariance, and constant
interpretations. -/
structure BVStructure (L : RelSignature.{u}) (B : Type v) [CompleteBooleanAlgebra B]
    (M : Type w) where
  /-- The underlying carrier is nonempty. -/
  nonempty : Nonempty M
  /-- Boolean truth value of equality $\llbracket x = y \rrbracket$. -/
  eqVal : M → M → B
  /-- Reflexivity: $\llbracket x = x \rrbracket = \top$. -/
  eqVal_refl : ∀ x : M, eqVal x x = ⊤
  /-- Symmetry: $\llbracket x = y \rrbracket = \llbracket y = x \rrbracket$. -/
  eqVal_symm : ∀ x y : M, eqVal x y = eqVal y x
  /-- Transitivity: $\llbracket x = y \rrbracket \wedge \llbracket y = z \rrbracket \le
  \llbracket x = z \rrbracket$. -/
  eqVal_trans : ∀ x y z : M, eqVal x y ⊓ eqVal y z ≤ eqVal x z
  /-- Boolean truth value of each relation symbol $R \in L$. -/
  relVal : (R : L.Rel) → (L.arity R → M) → B
  /-- Infinitary substitution invariance for relations:
  $(\bigwedge_i \llbracket x_i = y_i \rrbracket) \wedge \llbracket R(\vec{x}) \rrbracket \le
  \llbracket R(\vec{y}) \rrbracket$. -/
  relVal_congr : ∀ (R : L.Rel) (x y : L.arity R → M),
    (⨅ i, eqVal (x i) (y i)) ⊓ relVal R x ≤ relVal R y
  /-- Interpretation of each constant symbol $c \in L$. -/
  constVal : L.Const → M

/-- A **Tarski structure** for a relational signature `L` is a nonempty carrier with ordinary
`Prop`-valued relation interpretations and constant interpretations. -/
structure TarskiStructure (L : RelSignature.{u}) (M : Type w) where
  /-- The underlying carrier is nonempty. -/
  nonempty : Nonempty M
  /-- Interpretation of each relation symbol. -/
  relMap : (R : L.Rel) → (L.arity R → M) → Prop
  /-- Interpretation of each constant symbol. -/
  constMap : L.Const → M

namespace TarskiStructure

variable {L : RelSignature.{u}} {M : Type w}

/-- Every Tarski structure is canonically a `Bool`-valued `BVStructure` (with discrete equality). -/
noncomputable def toBVStructure (ℳ : TarskiStructure L M) : BVStructure L Bool M where
  nonempty := ℳ.nonempty
  eqVal x y := by classical exact decide (x = y)
  eqVal_refl x := by classical simp
  eqVal_symm x y := by classical exact decide_eq_decide.mpr eq_comm
  eqVal_trans x y z := by
    classical
    by_cases hxy : x = y <;> by_cases hyz : y = z <;> simp [hxy, hyz]
  relVal R xs := by classical exact decide (ℳ.relMap R xs)
  relVal_congr R x y := by
    classical
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : ∃ i, x i ≠ y i := by
        by_contra hall
        push Not at hall
        exact hxy (funext hall)
      obtain ⟨i, hi⟩ := hne
      have hinf : (⨅ j, decide (x j = y j)) = false := by
        change (⨅ j, decide (x j = y j)) = ⊥
        rw [← le_bot_iff]
        exact (iInf_le _ i).trans (by simp [hi])
      simp [hinf]
  constVal := ℳ.constMap

/-- Term evaluation in a Tarski structure. -/
def evalTerm (ℳ : TarskiStructure L M) {V : Type u} (ρ : V → M) : InfTerm L V → M
  | .var v => ρ v
  | .const c => ℳ.constMap c

@[simp, grind =]
theorem evalTerm_var (ℳ : TarskiStructure L M) {V : Type u} (ρ : V → M) (v : V) :
    ℳ.evalTerm ρ (.var v) = ρ v := rfl

@[simp, grind =]
theorem evalTerm_const (ℳ : TarskiStructure L M) {V : Type u} (ρ : V → M) (c : L.Const) :
    ℳ.evalTerm ρ (.const c) = ℳ.constMap c := rfl

/-- Ordinary Tarski satisfaction of an $\mathrm{L}_{\infty\infty}$-formula under assignment `ρ`. -/
def Realize (ℳ : TarskiStructure L M) : ∀ {V : Type u}, InfFormula L V → (V → M) → Prop
  | _, .equal t₁ t₂, ρ => ℳ.evalTerm ρ t₁ = ℳ.evalTerm ρ t₂
  | _, .rel R ts, ρ => ℳ.relMap R (fun a ↦ ℳ.evalTerm ρ (ts a))
  | _, .neg φ, ρ => ¬ ℳ.Realize φ ρ
  | _, .conj _ φs, ρ => ∀ i, ℳ.Realize (φs i) ρ
  | _, .disj _ φs, ρ => ∃ i, ℳ.Realize (φs i) ρ
  | _, .all B φ, ρ => ∀ f : B → M, ℳ.Realize φ (Sum.elim ρ f)
  | _, .ex B φ, ρ => ∃ f : B → M, ℳ.Realize φ (Sum.elim ρ f)

@[simp, grind =]
theorem realize_equal (ℳ : TarskiStructure L M) {V : Type u} (t₁ t₂ : InfTerm L V)
    (ρ : V → M) : ℳ.Realize (.equal t₁ t₂) ρ ↔ ℳ.evalTerm ρ t₁ = ℳ.evalTerm ρ t₂ := Iff.rfl

@[simp, grind =]
theorem realize_rel (ℳ : TarskiStructure L M) {V : Type u} (R : L.Rel)
    (ts : L.arity R → InfTerm L V) (ρ : V → M) :
    ℳ.Realize (.rel R ts) ρ ↔ ℳ.relMap R (fun a ↦ ℳ.evalTerm ρ (ts a)) := Iff.rfl

@[simp, grind =]
theorem realize_neg (ℳ : TarskiStructure L M) {V : Type u} (φ : InfFormula L V) (ρ : V → M) :
    ℳ.Realize φ.neg ρ ↔ ¬ ℳ.Realize φ ρ := Iff.rfl

@[simp, grind =]
theorem realize_conj (ℳ : TarskiStructure L M) {V I : Type u} (φs : I → InfFormula L V)
    (ρ : V → M) : ℳ.Realize (.conj I φs) ρ ↔ ∀ i, ℳ.Realize (φs i) ρ := Iff.rfl

@[simp, grind =]
theorem realize_disj (ℳ : TarskiStructure L M) {V I : Type u} (φs : I → InfFormula L V)
    (ρ : V → M) : ℳ.Realize (.disj I φs) ρ ↔ ∃ i, ℳ.Realize (φs i) ρ := Iff.rfl

@[simp, grind =]
theorem realize_all (ℳ : TarskiStructure L M) {V B : Type u} (φ : InfFormula L (V ⊕ B))
    (ρ : V → M) : ℳ.Realize (.all B φ) ρ ↔ ∀ f : B → M, ℳ.Realize φ (Sum.elim ρ f) := Iff.rfl

@[simp, grind =]
theorem realize_ex (ℳ : TarskiStructure L M) {V B : Type u} (φ : InfFormula L (V ⊕ B))
    (ρ : V → M) : ℳ.Realize (.ex B φ) ρ ↔ ∃ f : B → M, ℳ.Realize φ (Sum.elim ρ f) := Iff.rfl

/-- Tarski satisfaction of an infinitary sentence. -/
def RealizeSentence (ℳ : TarskiStructure L M) (φ : InfSentence L) : Prop :=
  ℳ.Realize φ PEmpty.elim

theorem realizeSentence_def (ℳ : TarskiStructure L M) (φ : InfSentence L) :
    ℳ.RealizeSentence φ = ℳ.Realize φ PEmpty.elim := rfl

theorem realizeSentence_iff (ℳ : TarskiStructure L M) (φ : InfSentence L) :
    ℳ.RealizeSentence φ ↔ ℳ.Realize φ PEmpty.elim := Iff.rfl

end TarskiStructure

/-! ### Boolean-valued evaluation and basic laws -/

namespace BVStructure

variable {L L' : RelSignature.{u}} {B : Type v} [CompleteBooleanAlgebra B] {M : Type w}

/-- Term evaluation in a Boolean-valued structure under assignment `ρ : V → M`. -/
def evalTerm (ℳ : BVStructure L B M) {V : Type u} (ρ : V → M) : InfTerm L V → M
  | .var v => ρ v
  | .const c => ℳ.constVal c

@[simp, grind =] theorem evalTerm_var (ℳ : BVStructure L B M) {V : Type u} (ρ : V → M) (v : V) :
    ℳ.evalTerm ρ (.var v) = ρ v := rfl

@[simp, grind =] theorem evalTerm_const (ℳ : BVStructure L B M) {V : Type u} (ρ : V → M)
    (c : L.Const) : ℳ.evalTerm ρ (.const c) = ℳ.constVal c := rfl

theorem evalTerm_subst (ℳ : BVStructure L B M) {V W : Type u} (σ : V → InfTerm L W)
    (ρ : W → M) (t : InfTerm L V) :
    ℳ.evalTerm ρ (t.subst σ) = ℳ.evalTerm (fun v ↦ ℳ.evalTerm ρ (σ v)) t := by
  cases t <;> rfl

theorem evalTerm_mapVar (ℳ : BVStructure L B M) {V W : Type u} (f : V → W)
    (ρ : W → M) (t : InfTerm L V) :
    ℳ.evalTerm ρ (t.mapVar f) = ℳ.evalTerm (ρ ∘ f) t := by
  cases t <;> rfl

/-- Boolean truth value $\llbracket \phi[\rho] \rrbracket^{\mathcal{M}}_{\mathsf{B}} \in B$ of an
$\mathrm{L}_{\infty\infty}$-formula in a `BVStructure` over a complete Boolean algebra `B`. -/
noncomputable def eval (ℳ : BVStructure L B M) : ∀ {V : Type u}, InfFormula L V → (V → M) → B
  | _, .equal t₁ t₂, ρ => ℳ.eqVal (ℳ.evalTerm ρ t₁) (ℳ.evalTerm ρ t₂)
  | _, .rel R ts, ρ => ℳ.relVal R (fun a ↦ ℳ.evalTerm ρ (ts a))
  | _, .neg φ, ρ => (ℳ.eval φ ρ)ᶜ
  | _, .conj _ φs, ρ => ⨅ i, ℳ.eval (φs i) ρ
  | _, .disj _ φs, ρ => ⨆ i, ℳ.eval (φs i) ρ
  | _, .all B φ, ρ => ⨅ f : B → M, ℳ.eval φ (Sum.elim ρ f)
  | _, .ex B φ, ρ => ⨆ f : B → M, ℳ.eval φ (Sum.elim ρ f)

/-- Boolean truth value $\llbracket \phi \rrbracket^{\mathcal{M}}_{\mathsf{B}}$ of a sentence. -/
noncomputable def evalSentence (ℳ : BVStructure L B M) (φ : InfSentence L) : B :=
  ℳ.eval φ PEmpty.elim

@[simp, grind =] theorem eval_equal (ℳ : BVStructure L B M) {V : Type u}
    (t₁ t₂ : InfTerm L V) (ρ : V → M) :
    ℳ.eval (.equal t₁ t₂) ρ = ℳ.eqVal (ℳ.evalTerm ρ t₁) (ℳ.evalTerm ρ t₂) := rfl

@[simp, grind =] theorem eval_rel (ℳ : BVStructure L B M) {V : Type u} (R : L.Rel)
    (ts : L.arity R → InfTerm L V) (ρ : V → M) :
    ℳ.eval (.rel R ts) ρ = ℳ.relVal R (fun a ↦ ℳ.evalTerm ρ (ts a)) := rfl

@[simp, grind =] theorem eval_neg (ℳ : BVStructure L B M) {V : Type u} (φ : InfFormula L V)
    (ρ : V → M) : ℳ.eval φ.neg ρ = (ℳ.eval φ ρ)ᶜ := rfl

theorem evalSentence_def (ℳ : BVStructure L B M) (φ : InfSentence L) :
    ℳ.evalSentence φ = ℳ.eval φ PEmpty.elim := rfl

@[simp, grind =] theorem evalSentence_equal (ℳ : BVStructure L B M)
    (t₁ t₂ : InfTerm L PEmpty.{u + 1}) :
    ℳ.evalSentence (.equal t₁ t₂) =
      ℳ.eqVal (ℳ.evalTerm PEmpty.elim t₁) (ℳ.evalTerm PEmpty.elim t₂) := rfl

@[simp, grind =] theorem evalSentence_rel (ℳ : BVStructure L B M) (R : L.Rel)
    (ts : L.arity R → InfTerm L PEmpty.{u + 1}) :
    ℳ.evalSentence (.rel R ts) =
      ℳ.relVal R (fun a ↦ ℳ.evalTerm PEmpty.elim (ts a)) := rfl

@[simp, grind =] theorem evalSentence_neg (ℳ : BVStructure L B M) (φ : InfSentence L) :
    ℳ.evalSentence φ.neg = (ℳ.evalSentence φ)ᶜ := rfl

@[simp, grind =] theorem eval_conj (ℳ : BVStructure L B M) {V I : Type u}
    (φs : I → InfFormula L V) (ρ : V → M) :
    ℳ.eval (.conj I φs) ρ = ⨅ i, ℳ.eval (φs i) ρ := rfl

@[simp, grind =] theorem evalSentence_conj (ℳ : BVStructure L B M) {I : Type u}
    (φs : I → InfSentence L) :
    ℳ.evalSentence (.conj I φs) = ⨅ i, ℳ.evalSentence (φs i) := rfl

@[simp, grind =] theorem eval_disj (ℳ : BVStructure L B M) {V I : Type u}
    (φs : I → InfFormula L V) (ρ : V → M) :
    ℳ.eval (.disj I φs) ρ = ⨆ i, ℳ.eval (φs i) ρ := rfl

@[simp, grind =] theorem evalSentence_disj (ℳ : BVStructure L B M) {I : Type u}
    (φs : I → InfSentence L) :
    ℳ.evalSentence (.disj I φs) = ⨆ i, ℳ.evalSentence (φs i) := rfl

@[simp, grind =] theorem eval_all (ℳ : BVStructure L B M) {V B_ : Type u}
    (φ : InfFormula L (V ⊕ B_)) (ρ : V → M) :
    ℳ.eval (.all B_ φ) ρ = ⨅ f : B_ → M, ℳ.eval φ (Sum.elim ρ f) := rfl

@[simp, grind =] theorem evalSentence_all (ℳ : BVStructure L B M) {B_ : Type u}
    (φ : InfFormula L (PEmpty.{u + 1} ⊕ B_)) :
    ℳ.evalSentence (.all B_ φ) = ⨅ f : B_ → M, ℳ.eval φ (Sum.elim PEmpty.elim f) := rfl

@[simp, grind =] theorem eval_ex (ℳ : BVStructure L B M) {V B_ : Type u}
    (φ : InfFormula L (V ⊕ B_)) (ρ : V → M) :
    ℳ.eval (.ex B_ φ) ρ = ⨆ f : B_ → M, ℳ.eval φ (Sum.elim ρ f) := rfl

@[simp, grind =] theorem evalSentence_ex (ℳ : BVStructure L B M) {B_ : Type u}
    (φ : InfFormula L (PEmpty.{u + 1} ⊕ B_)) :
    ℳ.evalSentence (.ex B_ φ) = ⨆ f : B_ → M, ℳ.eval φ (Sum.elim PEmpty.elim f) := rfl

@[simp, grind =] theorem eval_verum (ℳ : BVStructure L B M) {V : Type u} (ρ : V → M) :
    ℳ.eval InfFormula.verum ρ = ⊤ := by
  simp [InfFormula.verum_def]

@[simp, grind =] theorem evalSentence_verum (ℳ : BVStructure L B M) :
    ℳ.evalSentence InfFormula.verum = ⊤ :=
  ℳ.eval_verum PEmpty.elim

@[simp, grind =] theorem eval_falsum (ℳ : BVStructure L B M) {V : Type u} (ρ : V → M) :
    ℳ.eval InfFormula.falsum ρ = ⊥ := by
  simp [InfFormula.falsum_def]

@[simp, grind =] theorem evalSentence_falsum (ℳ : BVStructure L B M) :
    ℳ.evalSentence InfFormula.falsum = ⊥ :=
  ℳ.eval_falsum PEmpty.elim

@[simp, grind =] theorem eval_and (ℳ : BVStructure L B M) {V : Type u}
    (φ ψ : InfFormula L V) (ρ : V → M) :
    ℳ.eval (φ.and ψ) ρ = ℳ.eval φ ρ ⊓ ℳ.eval ψ ρ := by
  rw [InfFormula.and_def, eval_conj, ← Equiv.ulift.symm.iInf_comp, iInf_bool_eq]
  rfl

@[simp, grind =] theorem evalSentence_and (ℳ : BVStructure L B M) (φ ψ : InfSentence L) :
    ℳ.evalSentence (φ.and ψ) = ℳ.evalSentence φ ⊓ ℳ.evalSentence ψ :=
  ℳ.eval_and φ ψ PEmpty.elim

@[simp, grind =] theorem eval_or (ℳ : BVStructure L B M) {V : Type u}
    (φ ψ : InfFormula L V) (ρ : V → M) :
    ℳ.eval (φ.or ψ) ρ = ℳ.eval φ ρ ⊔ ℳ.eval ψ ρ := by
  rw [InfFormula.or_def, eval_disj, ← Equiv.ulift.symm.iSup_comp, iSup_bool_eq]
  rfl

@[simp, grind =] theorem evalSentence_or (ℳ : BVStructure L B M) (φ ψ : InfSentence L) :
    ℳ.evalSentence (φ.or ψ) = ℳ.evalSentence φ ⊔ ℳ.evalSentence ψ :=
  ℳ.eval_or φ ψ PEmpty.elim

@[simp, grind =] theorem eval_imp (ℳ : BVStructure L B M) {V : Type u}
    (φ ψ : InfFormula L V) (ρ : V → M) :
    ℳ.eval (φ.imp ψ) ρ = ℳ.eval φ ρ ⇨ ℳ.eval ψ ρ := by
  rw [InfFormula.imp_def, eval_or, eval_neg, himp_eq, sup_comm]

@[simp, grind =] theorem evalSentence_imp (ℳ : BVStructure L B M) (φ ψ : InfSentence L) :
    ℳ.evalSentence (φ.imp ψ) = ℳ.evalSentence φ ⇨ ℳ.evalSentence ψ :=
  ℳ.eval_imp φ ψ PEmpty.elim

@[simp, grind =] theorem eval_iff (ℳ : BVStructure L B M) {V : Type u}
    (φ ψ : InfFormula L V) (ρ : V → M) :
    ℳ.eval (φ.iff ψ) ρ = (ℳ.eval φ ρ ⇨ ℳ.eval ψ ρ) ⊓ (ℳ.eval ψ ρ ⇨ ℳ.eval φ ρ) := by
  rw [InfFormula.iff_def, eval_and, eval_imp, eval_imp]

@[simp, grind =] theorem evalSentence_iff (ℳ : BVStructure L B M) (φ ψ : InfSentence L) :
    ℳ.evalSentence (φ.iff ψ) =
      (ℳ.evalSentence φ ⇨ ℳ.evalSentence ψ) ⊓ (ℳ.evalSentence ψ ⇨ ℳ.evalSentence φ) :=
  ℳ.eval_iff φ ψ PEmpty.elim

/-- Moving negation inside preserves Boolean truth value:
$\llbracket \phi\neg \rrbracket = \llbracket \neg\phi \rrbracket$. -/
@[simp]
theorem eval_moveNegInside (ℳ : BVStructure L B M) {V : Type u} (φ : InfFormula L V)
    (ρ : V → M) : ℳ.eval φ.moveNegInside ρ = (ℳ.eval φ ρ)ᶜ := by
  cases φ with
  | equal _ _ => rfl
  | rel _ _ => rfl
  | neg ψ => simp
  | conj I φs => simp [compl_iInf]
  | disj I φs => simp [compl_iSup]
  | all B_ ψ => simp [compl_iInf]
  | ex B_ ψ => simp [compl_iSup]

@[simp]
theorem evalSentence_moveNegInside (ℳ : BVStructure L B M) (φ : InfSentence L) :
    ℳ.evalSentence φ.moveNegInside = (ℳ.evalSentence φ)ᶜ :=
  ℳ.eval_moveNegInside φ PEmpty.elim

/-- Substitution lemma for Boolean-valued semantics. -/
theorem eval_subst (ℳ : BVStructure L B M) {V W : Type u} (σ : V → InfTerm L W)
    (φ : InfFormula L V) (ρ : W → M) :
    ℳ.eval (φ.subst σ) ρ = ℳ.eval φ (fun v ↦ ℳ.evalTerm ρ (σ v)) := by
  induction φ generalizing W with
  | equal t₁ t₂ => simp [evalTerm_subst]
  | rel R ts => simp [evalTerm_subst]
  | neg _ ih => simp [ih]
  | conj I φs ih => simp [ih]
  | disj I φs ih => simp [ih]
  | all B_ φ ih =>
    simp only [InfFormula.subst_all, eval_all]
    refine iInf_congr fun f ↦ ?_
    rw [ih (InfFormula.liftSubst σ) (Sum.elim ρ f)]
    congr 1
    funext x
    cases x with
    | inl v =>
      rw [InfFormula.liftSubst_inl, evalTerm_mapVar]
      rfl
    | inr b => rfl
  | ex B_ φ ih =>
    simp only [InfFormula.subst_ex, eval_ex]
    refine iSup_congr fun f ↦ ?_
    rw [ih (InfFormula.liftSubst σ) (Sum.elim ρ f)]
    congr 1
    funext x
    cases x with
    | inl v =>
      rw [InfFormula.liftSubst_inl, evalTerm_mapVar]
      rfl
    | inr b => rfl

theorem eval_mapVar (ℳ : BVStructure L B M) {V W : Type u} (f : V → W) (φ : InfFormula L V)
    (ρ : W → M) : ℳ.eval (φ.mapVar f) ρ = ℳ.eval φ (ρ ∘ f) := by
  rw [InfFormula.mapVar_def, eval_subst]
  rfl

theorem eval_inst (ℳ : BVStructure L B M) {V B_ : Type u} (φ : InfFormula L (V ⊕ B_))
    (ts : B_ → InfTerm L V) (ρ : V → M) :
    ℳ.eval (φ.inst ts) ρ = ℳ.eval φ (Sum.elim ρ (fun b ↦ ℳ.evalTerm ρ (ts b))) := by
  rw [InfFormula.inst_def, eval_subst]
  congr 1
  funext x
  cases x <;> rfl

theorem evalSentence_instConsts (ℳ : BVStructure L B M) {B_ : Type u}
    (φ : InfFormula L (PEmpty.{u + 1} ⊕ B_)) (cs : B_ → L.Const) :
    ℳ.evalSentence (φ.instConsts cs) =
      ℳ.eval φ (Sum.elim PEmpty.elim (fun b ↦ ℳ.constVal (cs b))) :=
  ℳ.eval_inst φ (fun b ↦ .const (cs b)) PEmpty.elim

/-- Agreement between `TarskiStructure.Realize` and `Bool`-valued `BVStructure.eval`. -/
theorem toBVStructure_eval_eq_true_iff (ℳ : TarskiStructure L M) {V : Type u}
    (φ : InfFormula L V) (ρ : V → M) :
    ℳ.toBVStructure.eval φ ρ = true ↔ ℳ.Realize φ ρ := by
  induction φ with
  | equal t₁ t₂ =>
    classical
    have hev : ∀ t : InfTerm L _, ℳ.toBVStructure.evalTerm ρ t = ℳ.evalTerm ρ t := by
      intro t; cases t <;> rfl
    rw [eval_equal, hev, hev]
    change decide (ℳ.evalTerm ρ t₁ = ℳ.evalTerm ρ t₂) = true ↔ _
    exact decide_eq_true_iff
  | rel R ts =>
    classical
    have hev : ∀ t : InfTerm L _, ℳ.toBVStructure.evalTerm ρ t = ℳ.evalTerm ρ t := by
      intro t; cases t <;> rfl
    rw [eval_rel]
    simp only [hev]
    change decide (ℳ.relMap R fun a ↦ ℳ.evalTerm ρ (ts a)) = true ↔ _
    exact decide_eq_true_iff
  | neg φ ih =>
    rw [eval_neg, TarskiStructure.Realize, ← ih ρ]
    cases ℳ.toBVStructure.eval φ ρ <;> decide
  | conj I φs ih =>
    rw [eval_conj, TarskiStructure.Realize]
    change (⨅ i, ℳ.toBVStructure.eval (φs i) ρ) = ⊤ ↔ _
    rw [iInf_eq_top]
    exact forall_congr' fun i ↦ ih i ρ
  | disj I φs ih =>
    simp only [eval_disj, TarskiStructure.Realize]
    constructor
    · intro h
      by_contra hall
      push Not at hall
      have hbot : (⨆ i, ℳ.toBVStructure.eval (φs i) ρ) = false :=
        iSup_eq_bot.mpr fun i ↦ Bool.eq_false_iff.mpr (mt (ih i ρ).mp (hall i))
      rw [hbot] at h
      exact Bool.false_ne_true h
    · rintro ⟨i, hi⟩
      exact eq_top_iff.mpr (le_iSup_of_le i (le_of_eq ((ih i ρ).mpr hi).symm))
  | all B_ φ ih =>
    rw [eval_all, TarskiStructure.Realize]
    change (⨅ f : B_ → M, ℳ.toBVStructure.eval φ (Sum.elim ρ f)) = ⊤ ↔ _
    rw [iInf_eq_top]
    exact forall_congr' fun f ↦ ih (Sum.elim ρ f)
  | ex B_ φ ih =>
    simp only [eval_ex, TarskiStructure.Realize]
    constructor
    · intro h
      by_contra hall
      push Not at hall
      have hbot : (⨆ f : B_ → M, ℳ.toBVStructure.eval φ (Sum.elim ρ f)) = false :=
        iSup_eq_bot.mpr fun f ↦ Bool.eq_false_iff.mpr (mt (ih (Sum.elim ρ f)).mp (hall f))
      rw [hbot] at h
      exact Bool.false_ne_true h
    · rintro ⟨f, hf⟩
      exact eq_top_iff.mpr (le_iSup_of_le f (le_of_eq ((ih (Sum.elim ρ f)).mpr hf).symm))

/-! ### Substitution invariance for arbitrary $\mathrm{L}_{\infty\infty}$ formulas -/

/-- **Infinitary Substitution Invariance**: in any Boolean-valued
model `ℳ` over a complete Boolean algebra `B`, for any $\mathrm{L}_{\infty\infty}$-formula `φ`
and any two assignments `ρ, σ : V → M`,
$(\bigwedge_{v \in V} \llbracket \rho(v) = \sigma(v) \rrbracket) \wedge
\llbracket \phi[\rho] \rrbracket \le \llbracket \phi[\sigma] \rrbracket$. -/
theorem eval_eq_congr_le (ℳ : BVStructure L B M) {V : Type u} (φ : InfFormula L V)
    (ρ σ : V → M) :
    (⨅ v : V, ℳ.eqVal (ρ v) (σ v)) ⊓ ℳ.eval φ ρ ≤ ℳ.eval φ σ := by
  have heq_inf : ∀ {W : Type u} (ψ : InfFormula L W) (ρ₁ ρ₂ : W → M),
      (⨅ v, ℳ.eqVal (ρ₁ v) (ρ₂ v)) ⊓ ℳ.eval ψ ρ₁ =
        (⨅ v, ℳ.eqVal (ρ₁ v) (ρ₂ v)) ⊓ ℳ.eval ψ ρ₂ := by
    intro W ψ
    induction ψ with
    | equal t₁ t₂ =>
      intro ρ₁ ρ₂
      have hterm : ∀ t : InfTerm L _,
          (⨅ v, ℳ.eqVal (ρ₁ v) (ρ₂ v)) ≤ ℳ.eqVal (ℳ.evalTerm ρ₁ t) (ℳ.evalTerm ρ₂ t) := by
        intro t
        cases t with
        | var v => exact iInf_le _ v
        | const c => simp [ℳ.eqVal_refl]
      have hdir : ∀ (a b : _ → M),
          (⨅ v, ℳ.eqVal (a v) (b v)) ≤ ℳ.eqVal (ℳ.evalTerm a t₁) (ℳ.evalTerm b t₁) →
          (⨅ v, ℳ.eqVal (a v) (b v)) ≤ ℳ.eqVal (ℳ.evalTerm a t₂) (ℳ.evalTerm b t₂) →
          (⨅ v, ℳ.eqVal (a v) (b v)) ⊓ ℳ.eqVal (ℳ.evalTerm a t₁) (ℳ.evalTerm a t₂) ≤
            ℳ.eqVal (ℳ.evalTerm b t₁) (ℳ.evalTerm b t₂) := by
        intro a b h₁ h₂
        have hstep1 : (⨅ v, ℳ.eqVal (a v) (b v)) ⊓ ℳ.eqVal (ℳ.evalTerm a t₁) (ℳ.evalTerm a t₂) ≤
            ℳ.eqVal (ℳ.evalTerm b t₁) (ℳ.evalTerm a t₂) := by
          calc _ ≤ ℳ.eqVal (ℳ.evalTerm b t₁) (ℳ.evalTerm a t₁) ⊓
                  ℳ.eqVal (ℳ.evalTerm a t₁) (ℳ.evalTerm a t₂) :=
                inf_le_inf_right _ (by rw [ℳ.eqVal_symm]; exact h₁)
            _ ≤ ℳ.eqVal (ℳ.evalTerm b t₁) (ℳ.evalTerm a t₂) := ℳ.eqVal_trans _ _ _
        calc (⨅ v, ℳ.eqVal (a v) (b v)) ⊓ ℳ.eqVal (ℳ.evalTerm a t₁) (ℳ.evalTerm a t₂)
            ≤ ℳ.eqVal (ℳ.evalTerm b t₁) (ℳ.evalTerm a t₂) ⊓
                ℳ.eqVal (ℳ.evalTerm a t₂) (ℳ.evalTerm b t₂) :=
              le_inf hstep1 (inf_le_left.trans h₂)
          _ ≤ ℳ.eqVal (ℳ.evalTerm b t₁) (ℳ.evalTerm b t₂) := ℳ.eqVal_trans _ _ _
      refine le_antisymm (le_inf inf_le_left (hdir ρ₁ ρ₂ (hterm t₁) (hterm t₂)))
        (le_inf inf_le_left ?_)
      have hsym : (⨅ v, ℳ.eqVal (ρ₁ v) (ρ₂ v)) = ⨅ v, ℳ.eqVal (ρ₂ v) (ρ₁ v) :=
        iInf_congr fun v ↦ ℳ.eqVal_symm _ _
      rw [hsym]
      refine hdir ρ₂ ρ₁ ?_ ?_
      · cases t₁ with
        | var v => exact iInf_le _ v
        | const c => simp [ℳ.eqVal_refl]
      · cases t₂ with
        | var v => exact iInf_le _ v
        | const c => simp [ℳ.eqVal_refl]
    | rel R ts =>
      intro ρ₁ ρ₂
      have hdir : ∀ (a b : _ → M),
          (⨅ v, ℳ.eqVal (a v) (b v)) ⊓ ℳ.relVal R (fun i ↦ ℳ.evalTerm a (ts i)) ≤
            ℳ.relVal R (fun i ↦ ℳ.evalTerm b (ts i)) := by
        intro a b
        have hle : (⨅ v, ℳ.eqVal (a v) (b v)) ≤
            ⨅ i, ℳ.eqVal (ℳ.evalTerm a (ts i)) (ℳ.evalTerm b (ts i)) := by
          refine le_iInf fun i ↦ ?_
          cases ts i with
          | var v => exact iInf_le _ v
          | const c => simp [ℳ.eqVal_refl]
        exact (inf_le_inf_right _ hle).trans (ℳ.relVal_congr R _ _)
      refine le_antisymm (le_inf inf_le_left (hdir ρ₁ ρ₂)) (le_inf inf_le_left ?_)
      have hsym : (⨅ v, ℳ.eqVal (ρ₁ v) (ρ₂ v)) = ⨅ v, ℳ.eqVal (ρ₂ v) (ρ₁ v) :=
        iInf_congr fun v ↦ ℳ.eqVal_symm _ _
      rw [hsym]
      exact hdir ρ₂ ρ₁
    | neg ψ ih =>
      intro ρ₁ ρ₂
      set d := ⨅ v, ℳ.eqVal (ρ₁ v) (ρ₂ v)
      have hψ : d ⊓ ℳ.eval ψ ρ₁ = d ⊓ ℳ.eval ψ ρ₂ := ih ρ₁ ρ₂
      have hle : ∀ x y : B, d ⊓ x = d ⊓ y → d ⊓ xᶜ ≤ d ⊓ yᶜ := fun x y hxy ↦
        le_inf inf_le_left (le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr <| by
          calc y ⊓ (d ⊓ xᶜ) = (d ⊓ y) ⊓ xᶜ := by ac_rfl
            _ = (d ⊓ x) ⊓ xᶜ := by rw [← hxy]
            _ = d ⊓ (x ⊓ xᶜ) := by ac_rfl
            _ = ⊥ := by rw [inf_compl_eq_bot, inf_bot_eq]))
      exact le_antisymm (hle _ _ hψ) (hle _ _ hψ.symm)
    | conj I φs ih =>
      intro ρ₁ ρ₂
      simp only [eval_conj]
      refine le_antisymm (le_inf inf_le_left (le_iInf fun i ↦ ?_))
        (le_inf inf_le_left (le_iInf fun i ↦ ?_))
      · exact (inf_le_inf_left _ (iInf_le _ i)).trans ((ih i ρ₁ ρ₂).le.trans inf_le_right)
      · exact (inf_le_inf_left _ (iInf_le _ i)).trans ((ih i ρ₁ ρ₂).symm.le.trans inf_le_right)
    | disj I φs ih =>
      intro ρ₁ ρ₂
      simp only [eval_disj, inf_iSup_eq]
      exact iSup_congr fun i ↦ ih i ρ₁ ρ₂
    | all B_ ψ ih =>
      intro ρ₁ ρ₂
      simp only [eval_all]
      have hsum : ∀ f : B_ → M,
          (⨅ x, ℳ.eqVal (Sum.elim ρ₁ f x) (Sum.elim ρ₂ f x)) = ⨅ v, ℳ.eqVal (ρ₁ v) (ρ₂ v) := by
        intro f
        rw [iInf_sum]
        have htop : (⨅ b : B_, ℳ.eqVal (f b) (f b)) = ⊤ := by simp [ℳ.eqVal_refl]
        simp [htop]
      refine le_antisymm (le_inf inf_le_left (le_iInf fun f ↦ ?_))
        (le_inf inf_le_left (le_iInf fun f ↦ ?_))
      · have hf := ih (Sum.elim ρ₁ f) (Sum.elim ρ₂ f); rw [hsum f] at hf
        exact (inf_le_inf_left _ (iInf_le _ f)).trans (hf.le.trans inf_le_right)
      · have hf := ih (Sum.elim ρ₁ f) (Sum.elim ρ₂ f); rw [hsum f] at hf
        exact (inf_le_inf_left _ (iInf_le _ f)).trans (hf.symm.le.trans inf_le_right)
    | ex B_ ψ ih =>
      intro ρ₁ ρ₂
      simp only [eval_ex, inf_iSup_eq]
      refine iSup_congr fun f ↦ ?_
      have hsum : (⨅ x, ℳ.eqVal (Sum.elim ρ₁ f x) (Sum.elim ρ₂ f x)) =
          ⨅ v, ℳ.eqVal (ρ₁ v) (ρ₂ v) := by
        rw [iInf_sum]
        have htop : (⨅ b : B_, ℳ.eqVal (f b) (f b)) = ⊤ := by simp [ℳ.eqVal_refl]
        simp [htop]
      have h := ih (Sum.elim ρ₁ f) (Sum.elim ρ₂ f)
      rwa [hsum] at h
  exact (heq_inf φ ρ σ).le.trans inf_le_right

/-- Symmetric meet form of infinitary substitution invariance. -/
theorem eval_eq_congr_inf (ℳ : BVStructure L B M) {V : Type u} (φ : InfFormula L V)
    (ρ σ : V → M) :
    (⨅ v : V, ℳ.eqVal (ρ v) (σ v)) ⊓ ℳ.eval φ ρ =
      (⨅ v : V, ℳ.eqVal (ρ v) (σ v)) ⊓ ℳ.eval φ σ := by
  refine le_antisymm (le_inf inf_le_left (ℳ.eval_eq_congr_le φ ρ σ)) (le_inf inf_le_left ?_)
  have hsym : (⨅ v, ℳ.eqVal (ρ v) (σ v)) = ⨅ v, ℳ.eqVal (σ v) (ρ v) :=
    iInf_congr fun v ↦ ℳ.eqVal_symm _ _
  rw [hsym]
  exact ℳ.eval_eq_congr_le φ σ ρ

/-! ### Functoriality: reducts, constant expansions, and principal-interval relativizations -/

/-- The **reduct** of a `BVStructure` along a signature morphism `h : L → L'`. -/
def reduct (h : L.Hom L') (ℳ : BVStructure L' B M) : BVStructure L B M where
  nonempty := ℳ.nonempty
  eqVal := ℳ.eqVal
  eqVal_refl := ℳ.eqVal_refl
  eqVal_symm := ℳ.eqVal_symm
  eqVal_trans := ℳ.eqVal_trans
  relVal R xs := ℳ.relVal (h.onRel R) (xs ∘ (h.arityEquiv R).symm)
  relVal_congr R x y := by
    have hinf : (⨅ i : L.arity R, ℳ.eqVal (x i) (y i)) =
        ⨅ j : L'.arity (h.onRel R), ℳ.eqVal (x ((h.arityEquiv R).symm j))
          (y ((h.arityEquiv R).symm j)) :=
      ((h.arityEquiv R).symm.iInf_comp (g := fun i ↦ ℳ.eqVal (x i) (y i))).symm
    rw [hinf]
    exact ℳ.relVal_congr (h.onRel R) _ _
  constVal c := ℳ.constVal (h.onConst c)

/-- Evaluation in a reduct matches evaluation of the translated formula. -/
theorem eval_reduct (h : L.Hom L') (ℳ : BVStructure L' B M) {V : Type u}
    (φ : InfFormula L V) (ρ : V → M) :
    (ℳ.reduct h).eval φ ρ = ℳ.eval (φ.mapHom h) ρ := by
  induction φ with
  | equal t₁ t₂ =>
    have ht : ∀ t : InfTerm L _, (ℳ.reduct h).evalTerm ρ t = ℳ.evalTerm ρ (t.mapHom h) := by
      intro t; cases t <;> rfl
    rw [eval_equal, InfFormula.mapHom_equal, eval_equal, ht, ht]
    rfl
  | rel R ts =>
    have ht : ∀ t : InfTerm L _, (ℳ.reduct h).evalTerm ρ t = ℳ.evalTerm ρ (t.mapHom h) := by
      intro t; cases t <;> rfl
    rw [eval_rel, InfFormula.mapHom_rel, eval_rel]
    change ℳ.relVal (h.onRel R) (fun j ↦ (ℳ.reduct h).evalTerm ρ (ts ((h.arityEquiv R).symm j))) =
      ℳ.relVal (h.onRel R) (fun a ↦ ℳ.evalTerm ρ ((ts ((h.arityEquiv R).symm a)).mapHom h))
    simp only [ht]
  | neg _ ih => simp [ih]
  | conj _ _ ih => simp [ih]
  | disj _ _ ih => simp [ih]
  | all _ _ ih => simp [ih]
  | ex _ _ ih => simp [ih]

/-- Expand a `BVStructure` for `L` to `L.withConstants C` by specifying `f : C → M`. -/
def expandConstants (ℳ : BVStructure L B M) {C : Type u} (f : C → M) :
    BVStructure (L.withConstants C) B M where
  nonempty := ℳ.nonempty
  eqVal := ℳ.eqVal
  eqVal_refl := ℳ.eqVal_refl
  eqVal_symm := ℳ.eqVal_symm
  eqVal_trans := ℳ.eqVal_trans
  relVal := ℳ.relVal
  relVal_congr := ℳ.relVal_congr
  constVal := Sum.elim ℳ.constVal f

@[simp, grind =]
theorem expandConstants_eqVal (ℳ : BVStructure L B M) {C : Type u} (f : C → M) (x y : M) :
    (ℳ.expandConstants f).eqVal x y = ℳ.eqVal x y := rfl

@[simp, grind =]
theorem expandConstants_relVal (ℳ : BVStructure L B M) {C : Type u} (f : C → M)
    (R : (L.withConstants C).Rel) (xs : (L.withConstants C).arity R → M) :
    (ℳ.expandConstants f).relVal R xs = ℳ.relVal R xs := rfl

@[simp, grind =]
theorem expandConstants_constVal_inl (ℳ : BVStructure L B M) {C : Type u} (f : C → M)
    (d : L.Const) : (ℳ.expandConstants f).constVal (Sum.inl d) = ℳ.constVal d := rfl

@[simp, grind =]
theorem expandConstants_constVal_inr (ℳ : BVStructure L B M) {C : Type u} (f : C → M)
    (c : C) : (ℳ.expandConstants f).constVal (Sum.inr c) = f c := rfl

@[simp]
theorem expandConstants_constVal (ℳ : BVStructure L B M) {C : Type u} (f : C → M) :
    (ℳ.expandConstants f).constVal = Sum.elim ℳ.constVal f := rfl

@[simp]
theorem reduct_expandConstants (ℳ : BVStructure L B M) {C : Type u} (f : C → M) :
    (ℳ.expandConstants f).reduct (RelSignature.Hom.withConstantsInl L C) = ℳ := by
  cases ℳ; rfl

/-- Update a single constant interpretation in a `BVStructure` while preserving all relations and
other constants. -/
def updateConst (ℳ : BVStructure L B M) (f : L.Const → M) : BVStructure L B M where
  nonempty := ℳ.nonempty
  eqVal := ℳ.eqVal
  eqVal_refl := ℳ.eqVal_refl
  eqVal_symm := ℳ.eqVal_symm
  eqVal_trans := ℳ.eqVal_trans
  relVal := ℳ.relVal
  relVal_congr := ℳ.relVal_congr
  constVal := f

/-- Evaluation of a formula depends only on the interpretations of constants occurring in it. -/
theorem eval_congr_constVal (ℳ : BVStructure L B M) (f : L.Const → M) {V : Type u}
    (φ : InfFormula L V) (ρ : V → M) (h : ∀ c ∈ φ.constsIn, ℳ.constVal c = f c) :
    (ℳ.updateConst f).eval φ ρ = ℳ.eval φ ρ := by
  induction φ with
  | equal t₁ t₂ =>
    have ht : ∀ t : InfTerm L _, (∀ c ∈ t.constsIn, ℳ.constVal c = f c) →
        (ℳ.updateConst f).evalTerm ρ t = ℳ.evalTerm ρ t := by
      intro t ht
      cases t with
      | var _ => rfl
      | const c => exact (ht c (Set.mem_singleton c)).symm
    rw [eval_equal, eval_equal, ht t₁ (fun c hc ↦ h c (Or.inl hc)),
      ht t₂ (fun c hc ↦ h c (Or.inr hc))]
    rfl
  | rel R ts =>
    have ht : ∀ a, (ℳ.updateConst f).evalTerm ρ (ts a) = ℳ.evalTerm ρ (ts a) := by
      intro a
      cases hts : ts a with
      | var _ => rfl
      | const c =>
        exact (h c (Set.mem_iUnion.mpr ⟨a, by simp [hts]⟩)).symm
    rw [eval_rel, eval_rel]
    simp only [ht]
    rfl
  | neg _ ih => simp [ih ρ h]
  | conj _ _ ih =>
    simp only [eval_conj]
    exact iInf_congr fun i ↦ ih i ρ (fun c hc ↦ h c (Set.mem_iUnion.mpr ⟨i, hc⟩))
  | disj _ _ ih =>
    simp only [eval_disj]
    exact iSup_congr fun i ↦ ih i ρ (fun c hc ↦ h c (Set.mem_iUnion.mpr ⟨i, hc⟩))
  | all _ _ ih =>
    simp only [eval_all]
    exact iInf_congr fun g ↦ ih (Sum.elim ρ g) h
  | ex _ _ ih =>
    simp only [eval_ex]
    exact iSup_congr fun g ↦ ih (Sum.elim ρ g) h

private lemma coe_iInf_restrictIic_eq {ι : Sort*} (a : B) (f : ι → B) :
    (↑(⨅ i : ι, (⟨f i ⊓ a, inf_le_right⟩ : Set.Iic a)) : B) = (⨅ i : ι, f i) ⊓ a := by
  rw [Set.Iic.coe_iInf]
  refine le_antisymm (le_inf (le_iInf fun i ↦ inf_le_right.trans ((iInf_le _ i).trans inf_le_left))
    inf_le_left) (le_inf inf_le_right (le_iInf fun i ↦ inf_le_inf_right a (iInf_le _ i)))

/-- Principal-interval relativization of a `B`-valued model to `Set.Iic a`, sending every atomic
truth value `x` to `x ⊓ a`. -/
def restrictIic (ℳ : BVStructure L B M) (a : B) : BVStructure L (Set.Iic a) M where
  nonempty := ℳ.nonempty
  eqVal x y := ⟨ℳ.eqVal x y ⊓ a, inf_le_right⟩
  eqVal_refl x := Subtype.ext (by simp [ℳ.eqVal_refl])
  eqVal_symm x y := Subtype.ext (by simp [ℳ.eqVal_symm])
  eqVal_trans x y z := Subtype.mk_le_mk.mpr <| by
    change (ℳ.eqVal x y ⊓ a) ⊓ (ℳ.eqVal y z ⊓ a) ≤ ℳ.eqVal x z ⊓ a
    exact le_inf ((inf_le_inf inf_le_left inf_le_left).trans (ℳ.eqVal_trans x y z))
      (inf_le_left.trans inf_le_right)
  relVal R xs := ⟨ℳ.relVal R xs ⊓ a, inf_le_right⟩
  relVal_congr R x y := Subtype.mk_le_mk.mpr <| by
    change (↑(⨅ i : L.arity R, (⟨ℳ.eqVal (x i) (y i) ⊓ a, inf_le_right⟩ : Set.Iic a)) : B) ⊓
        (ℳ.relVal R x ⊓ a) ≤ ℳ.relVal R y ⊓ a
    rw [coe_iInf_restrictIic_eq]
    exact le_inf ((inf_le_inf inf_le_left inf_le_left).trans (ℳ.relVal_congr R x y))
      (inf_le_right.trans inf_le_right)
  constVal := ℳ.constVal

/-- Evaluation in the relativized model `ℳ.restrictIic a` satisfies
`((ℳ.restrictIic a).eval φ ρ : B) = ℳ.eval φ ρ ⊓ a` for every $\mathrm{L}_{\infty\infty}$-formula
`φ`. -/
@[simp]
theorem coe_eval_restrictIic (ℳ : BVStructure L B M) (a : B) {V : Type u}
    (φ : InfFormula L V) (ρ : V → M) :
    ((ℳ.restrictIic a).eval φ ρ : B) = ℳ.eval φ ρ ⊓ a := by
  induction φ with
  | equal t₁ t₂ =>
    have ht : ∀ t : InfTerm L _, (ℳ.restrictIic a).evalTerm ρ t = ℳ.evalTerm ρ t := by
      intro t; cases t <;> rfl
    rw [eval_equal, eval_equal, ht, ht]
    rfl
  | rel R ts =>
    have ht : ∀ t : InfTerm L _, (ℳ.restrictIic a).evalTerm ρ t = ℳ.evalTerm ρ t := by
      intro t; cases t <;> rfl
    rw [eval_rel, eval_rel]
    simp only [ht]
    rfl
  | neg ψ ih =>
    simp only [eval_neg, Set.Iic.coe_compl, ih]
    rw [sdiff_eq, compl_inf, inf_sup_left, inf_compl_eq_bot, sup_bot_eq, inf_comm]
  | conj I φs ih =>
    simp only [eval_conj]
    have hfun : (fun i ↦ (ℳ.restrictIic a).eval (φs i) ρ) =
        fun i ↦ (⟨ℳ.eval (φs i) ρ ⊓ a, inf_le_right⟩ : Set.Iic a) :=
      funext fun i ↦ Subtype.ext (ih i ρ)
    rw [hfun, coe_iInf_restrictIic_eq]
  | disj I φs ih =>
    simp only [eval_disj]
    rw [Set.Iic.coe_iSup]
    simp only [ih, iSup_inf_eq]
  | all B_ ψ ih =>
    simp only [eval_all]
    have hfun : (fun f : B_ → M ↦ (ℳ.restrictIic a).eval ψ (Sum.elim ρ f)) =
        fun f ↦ (⟨ℳ.eval ψ (Sum.elim ρ f) ⊓ a, inf_le_right⟩ : Set.Iic a) :=
      funext fun f ↦ Subtype.ext (ih (Sum.elim ρ f))
    rw [hfun, coe_iInf_restrictIic_eq]
  | ex B_ ψ ih =>
    simp only [eval_ex]
    rw [Set.Iic.coe_iSup]
    simp only [ih, iSup_inf_eq]

/-! ### Mixing property and existential fullness -/

/-- A `B`-valued model `ℳ` has the **mixing property** if for every pairwise disjoint family
`A ⊆ B` (antichain) and family `τ : A → M`, there exists `x : M` with
`a ≤ ⟦x = τ a⟧` for all `a ∈ A`. -/
def HasMixing (ℳ : BVStructure L B M) : Prop :=
  ∀ (A : Set B), A.Pairwise Disjoint → ∀ τ : A → M, ∃ x : M, ∀ a : A, (a : B) ≤ ℳ.eqVal x (τ a)

theorem hasMixing_def (ℳ : BVStructure L B M) :
    ℳ.HasMixing = ∀ (A : Set B), A.Pairwise Disjoint → ∀ τ : A → M,
      ∃ x : M, ∀ a : A, (a : B) ≤ ℳ.eqVal x (τ a) := rfl

/-- Relativizing to `Set.Iic a` preserves the mixing property. -/
theorem HasMixing.restrictIic {ℳ : BVStructure L B M} (hM : ℳ.HasMixing) (a : B) :
    (ℳ.restrictIic a).HasMixing := by
  intro A hA τ
  let A' : Set B := Subtype.val '' A
  have hA' : A'.Pairwise Disjoint := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    have huv : u ≠ v := fun h ↦ hne (congrArg Subtype.val h)
    have hdisj := hA hu hv huv
    rw [disjoint_iff] at hdisj ⊢
    exact congrArg Subtype.val hdisj
  have hsub : ∀ b : A', b.1 ≤ a := fun b ↦ by
    obtain ⟨u, _, hu⟩ := b.2; exact hu ▸ u.2
  have hmemA : ∀ b : A', (⟨b.1, hsub b⟩ : Set.Iic a) ∈ A := fun b ↦ by
    obtain ⟨u, hu, heq⟩ := b.2
    have : (⟨b.1, hsub b⟩ : Set.Iic a) = u := Subtype.ext heq.symm
    exact this ▸ hu
  let τ' : A' → M := fun b ↦ τ ⟨⟨b.1, hsub b⟩, hmemA b⟩
  obtain ⟨x, hx⟩ := hM A' hA' τ'
  refine ⟨x, fun u ↦ Subtype.mk_le_mk.mpr ?_⟩
  have hmem : (u.1 : B) ∈ A' := ⟨u.1, u.2, rfl⟩
  have hxu := hx ⟨u.1, hmem⟩
  have hτ : τ' ⟨u.1, hmem⟩ = τ u := rfl
  rw [hτ] at hxu
  exact le_inf hxu u.1.2

/-- A `B`-valued model `ℳ` is **full for $\mathrm{L}_{\kappa\lambda}$** if every
$\mathrm{L}_{\kappa\lambda}$ existential formula attains its Boolean truth value at a single
witnessing tuple in `M^B`. -/
def IsFullFor (ℳ : BVStructure L B M) (κ lam : Cardinal.{u}) : Prop :=
  ∀ {V B_ : Type u} (φ : InfFormula L (V ⊕ B_)),
    (InfFormula.ex B_ φ).IsInL κ lam → ∀ ρ : V → M,
      ∃ g : B_ → M, ℳ.eval (.ex B_ φ) ρ = ℳ.eval φ (Sum.elim ρ g)

/-- A `B`-valued model `ℳ` is **full for $\mathrm{L}_{\infty\infty}$** if every
$\mathrm{L}_{\infty\infty}$ existential formula attains its Boolean truth value at a witnessing
tuple `g : B_ → M`. -/
def IsFull (ℳ : BVStructure L B M) : Prop :=
  ∀ {V B_ : Type u} (φ : InfFormula L (V ⊕ B_)) (ρ : V → M),
    ∃ g : B_ → M, ℳ.eval (.ex B_ φ) ρ = ℳ.eval φ (Sum.elim ρ g)

/-- Fullness for $\mathrm{L}_{\infty\infty}$ implies fullness for $\mathrm{L}_{\kappa\lambda}$. -/
theorem IsFull.isFullFor {ℳ : BVStructure L B M} (h : ℳ.IsFull) (κ lam : Cardinal.{u}) :
    ℳ.IsFullFor κ lam :=
  fun φ _ ρ ↦ h φ ρ

/-- **Mixing implies Fullness for $\mathrm{L}_{\infty\infty}$**:
every `B`-valued model over a complete Boolean algebra `B` with the mixing property is full for
$\mathrm{L}_{\infty\infty}$. -/
theorem HasMixing.isFull {ℳ : BVStructure L B M} (hM : ℳ.HasMixing) : ℳ.IsFull := by
  intro V B_ φ ρ
  let b : B := ℳ.eval (.ex B_ φ) ρ
  let W : Set B := {c : B | c ≠ ⊥ ∧ ∃ g : B_ → M, c ≤ ℳ.eval φ (Sum.elim ρ g)}
  let S : Set (Set B) := {A : Set B | A ⊆ W ∧ A.Pairwise Disjoint}
  have hZorn : ∃ A, Maximal (· ∈ S) A := by
    refine zorn_subset S fun C hCS hC ↦ ⟨⋃₀ C, ⟨?_, ?_⟩, fun _ ↦ Set.subset_sUnion_of_mem⟩
    · rintro c ⟨A, hAC, hcA⟩; exact (hCS hAC).1 hcA
    · rintro c₁ ⟨A₁, hA₁, hc₁⟩ c₂ ⟨A₂, hA₂, hc₂⟩ hne
      rcases hC.total hA₁ hA₂ with hsub | hsub
      · exact (hCS hA₂).2 (hsub hc₁) hc₂ hne
      · exact (hCS hA₁).2 hc₁ (hsub hc₂) hne
  obtain ⟨A, hA⟩ := hZorn
  have hAW : A ⊆ W := hA.prop.1
  have hAdisj : A.Pairwise Disjoint := hA.prop.2
  let s : B := ⨆ a : A, (a : B)
  have hbs : b ≤ s := by
    by_contra hnot
    let d : B := b ⊓ sᶜ
    have hd_ne : d ≠ ⊥ := fun hd ↦ hnot (disjoint_compl_right_iff.mp (disjoint_iff.mpr hd))
    have hd_sup : (⨆ g : B_ → M, d ⊓ ℳ.eval φ (Sum.elim ρ g)) ≠ ⊥ := by
      rw [← inf_iSup_eq]
      change d ⊓ b ≠ ⊥
      rwa [inf_eq_left.mpr inf_le_left]
    have hex : ∃ g : B_ → M, d ⊓ ℳ.eval φ (Sum.elim ρ g) ≠ ⊥ := by
      by_contra hall
      push Not at hall
      exact hd_sup (iSup_eq_bot.mpr hall)
    obtain ⟨g₀, hc₀_ne⟩ := hex
    let c₀ : B := d ⊓ ℳ.eval φ (Sum.elim ρ g₀)
    have hc₀_disj : ∀ a ∈ A, Disjoint c₀ a := fun a ha ↦ disjoint_iff.mpr <| le_antisymm
      ((inf_le_inf (inf_le_left.trans inf_le_right)
        (le_iSup (fun p : A ↦ (p : B)) ⟨a, ha⟩)).trans compl_inf_eq_bot.le) bot_le
    have hc₀_notMem : c₀ ∉ A := fun hc₀A ↦ hc₀_ne (disjoint_self.mp (hc₀_disj c₀ hc₀A))
    have hins : insert c₀ A ∈ S :=
      ⟨Set.insert_subset ⟨hc₀_ne, g₀, inf_le_right⟩ hAW,
        hAdisj.insert fun a ha _ ↦ ⟨hc₀_disj a ha, (hc₀_disj a ha).symm⟩⟩
    exact hc₀_notMem ((hA.eq_of_subset hins (Set.subset_insert c₀ A)).symm ▸ Set.mem_insert c₀ A)
  choose gA hgA using fun a : A ↦ (hAW a.2).2
  have hmix : ∀ i : B_, ∃ m : M, ∀ a : A, (a : B) ≤ ℳ.eqVal m (gA a i) :=
    fun i ↦ hM A hAdisj (fun a ↦ gA a i)
  choose g hg using hmix
  refine ⟨g, le_antisymm (hbs.trans (iSup_le fun a ↦ ?_))
    (le_iSup (fun f ↦ ℳ.eval φ (Sum.elim ρ f)) g)⟩
  have hcongr : (a : B) ≤ ⨅ x : V ⊕ B_, ℳ.eqVal (Sum.elim ρ (gA a) x) (Sum.elim ρ g x) := by
    refine le_iInf fun x ↦ ?_
    cases x with
    | inl v => simp [ℳ.eqVal_refl]
    | inr i =>
      simp only [Sum.elim_inr]
      rw [ℳ.eqVal_symm]
      exact hg i a
  exact (le_inf hcongr (hgA a)).trans (ℳ.eval_eq_congr_le φ (Sum.elim ρ (gA a)) (Sum.elim ρ g))

/-! ### Quotient structures and Łoś's Theorem -/

/-- A filter `F : Order.PFilter B` is **`< lam`-complete** if it is closed under infima of
families of cardinality `< lam`. -/
def IsLtCompleteFilter (F : Order.PFilter B) (lam : Cardinal.{u}) : Prop :=
  ∀ (I : Type u), #I < lam → ∀ f : I → B, (∀ i, f i ∈ F) → (⨅ i, f i) ∈ F

theorem isLtCompleteFilter_def (F : Order.PFilter B) (lam : Cardinal.{u}) :
    IsLtCompleteFilter F lam =
      ∀ (I : Type u), #I < lam → ∀ f : I → B, (∀ i, f i ∈ F) → (⨅ i, f i) ∈ F := rfl

/-- Every filter is `< ℵ₀`-complete (closed under finite infima). -/
theorem isLtCompleteFilter_aleph0 (F : Order.PFilter B) :
    IsLtCompleteFilter F Cardinal.aleph0 := by
  classical
  intro I hI f hf
  have : Finite I := Cardinal.lt_aleph0_iff_finite.mp hI
  cases nonempty_fintype I
  have hfin : (⨅ i : I, f i) = Finset.univ.inf f := by
    rw [Finset.inf_eq_iInf]
    simp
  rw [hfin]
  refine Finset.induction_on (Finset.univ : Finset I) ?_ ?_
  · simp [F.top_mem]
  · intro a s _ ih
    rw [Finset.inf_insert]
    exact F.inf_mem (hf a) ih

/-- In a Boolean algebra, a `< κ`-complete ultrafilter splits suprema of size `< κ`. -/
theorem IsLtCompleteFilter.exists_mem_of_iSup_mem {F : Order.PFilter B} {κ : Cardinal.{u}}
    (hF : IsLtCompleteFilter F κ) (hU : F.IsPrime) {I : Type u} (hI : #I < κ) {f : I → B}
    (hsup : (⨆ i, f i) ∈ F) : ∃ i : I, f i ∈ F := by
  by_contra hall
  push Not at hall
  have hc : ∀ i, (f i)ᶜ ∈ F := fun i ↦ hU.compl_mem_iff_notMem.mpr (hall i)
  have hinf : (⨅ i, (f i)ᶜ) ∈ F := hF I hI (fun i ↦ (f i)ᶜ) hc
  rw [← compl_iSup] at hinf
  exact hU.compl_mem_iff_notMem.mp hinf hsup

/-- Equivalence relation `x ≡_F y ↔ ⟦x = y⟧ ∈ F` on `M` induced by a filter `F` on `B`. -/
def filterSetoid (ℳ : BVStructure L B M) (F : Order.PFilter B) : Setoid M where
  r x y := ℳ.eqVal x y ∈ F
  iseqv :=
    { refl x := by rw [ℳ.eqVal_refl]; exact F.top_mem
      symm h := by rwa [ℳ.eqVal_symm]
      trans h₁ h₂ := F.mem_of_le (ℳ.eqVal_trans _ _ _) (F.inf_mem h₁ h₂) }

/-- The quotient carrier `M / F`. -/
abbrev QuotientCarrier (ℳ : BVStructure L B M) (F : Order.PFilter B) : Type w :=
  Quotient (ℳ.filterSetoid F)

/-- The **quotient Tarski structure** `ℳ / F` of a Boolean-valued model `ℳ` by a filter `F`
(well-defined independent of representatives whenever `L` is a relational `λ`-signature and `F`
is `< λ`-complete, see `quotient_relMap_mk`). -/
noncomputable def quotient (ℳ : BVStructure L B M) (F : Order.PFilter B) :
    TarskiStructure L (ℳ.QuotientCarrier F) where
  nonempty := let ⟨m⟩ := ℳ.nonempty; ⟨Quotient.mk (ℳ.filterSetoid F) m⟩
  relMap R qs := ℳ.relVal R (fun i ↦ Quotient.out (qs i)) ∈ F
  constMap c := Quotient.mk (ℳ.filterSetoid F) (ℳ.constVal c)

/-- Membership in a quotient relation is independent of chosen representatives when `L` is a
relational `λ`-signature and `F` is `< λ`-complete. -/
theorem quotient_relMap_mk (ℳ : BVStructure L B M) (F : Order.PFilter B) {lam : Cardinal.{u}}
    (hL : L.IsLambdaSig lam) (hF : IsLtCompleteFilter F lam) (R : L.Rel) (xs : L.arity R → M) :
    (ℳ.quotient F).relMap R (fun i ↦ Quotient.mk (ℳ.filterSetoid F) (xs i)) ↔
      ℳ.relVal R xs ∈ F := by
  change ℳ.relVal R (fun i ↦ Quotient.out (Quotient.mk (ℳ.filterSetoid F) (xs i))) ∈ F ↔ _
  have hrel : ∀ i, ℳ.eqVal (Quotient.out (Quotient.mk (ℳ.filterSetoid F) (xs i))) (xs i) ∈ F :=
    fun i ↦ Quotient.exact (Quotient.out_eq (Quotient.mk (ℳ.filterSetoid F) (xs i)))
  have hrel' : ∀ i, ℳ.eqVal (xs i) (Quotient.out (Quotient.mk (ℳ.filterSetoid F) (xs i))) ∈ F :=
    fun i ↦ by rw [ℳ.eqVal_symm]; exact hrel i
  exact ⟨fun h ↦ F.mem_of_le (ℳ.relVal_congr R _ xs) (F.inf_mem (hF _ (hL R) _ hrel) h),
    fun h ↦ F.mem_of_le (ℳ.relVal_congr R xs _) (F.inf_mem (hF _ (hL R) _ hrel') h)⟩

/-- **Łoś's Theorem for Infinitary Boolean-Valued Models**:
if `L` is a relational `λ`-signature, `ℳ` is an $\mathrm{L}_{\kappa\lambda}$-full `B`-valued model,
and `U` is a `< max κ λ`-complete ultrafilter on `B`, then for every $\mathrm{L}_{\kappa\lambda}$
formula `φ` and assignment `ρ : V → M`,
`ℳ / U ⊨ φ([ρ]_U) ↔ ⟦φ(ρ)⟧ ∈ U`. -/
theorem los_iff (ℳ : BVStructure L B M) {κ lam : Cardinal.{u}} (hL : L.IsLambdaSig lam)
    (hfull : ℳ.IsFullFor κ lam) {U : Order.PFilter B} (hU : U.IsPrime)
    (hUcomp : IsLtCompleteFilter U (max κ lam))
    {V : Type u} {φ : InfFormula L V} (hφ : φ.IsInL κ lam) (ρ : V → M) :
    (ℳ.quotient U).Realize φ
      (fun v ↦ Quotient.mk (ℳ.filterSetoid U) (ρ v)) ↔ ℳ.eval φ ρ ∈ U := by
  let hUlam : IsLtCompleteFilter U lam := fun I hI ↦ hUcomp I (hI.trans_le (le_max_right κ lam))
  let hUkap : IsLtCompleteFilter U κ := fun I hI ↦ hUcomp I (hI.trans_le (le_max_left κ lam))
  induction φ with
  | equal t₁ t₂ =>
    have ht : ∀ t : InfTerm L _,
        (ℳ.quotient U).evalTerm (fun v ↦ Quotient.mk (ℳ.filterSetoid U) (ρ v)) t =
          Quotient.mk (ℳ.filterSetoid U) (ℳ.evalTerm ρ t) := by
      intro t; cases t <;> rfl
    simp only [TarskiStructure.Realize, ht, eval_equal]
    exact ⟨Quotient.exact, fun h ↦ Quotient.sound (s := ℳ.filterSetoid U) h⟩
  | rel R ts =>
    have ht : ∀ a,
        (ℳ.quotient U).evalTerm (fun v ↦ Quotient.mk (ℳ.filterSetoid U) (ρ v)) (ts a) =
          Quotient.mk (ℳ.filterSetoid U) (ℳ.evalTerm ρ (ts a)) := by
      intro a; cases ts a <;> rfl
    simp only [TarskiStructure.Realize, ht, eval_rel]
    exact ℳ.quotient_relMap_mk U hL hUlam R _
  | neg ψ ih =>
    simp only [TarskiStructure.Realize, eval_neg, ih hφ ρ]
    exact hU.compl_mem_iff_notMem.symm
  | conj I φs ih =>
    simp only [TarskiStructure.Realize, eval_conj]
    refine ⟨fun h ↦ hUkap I hφ.1 _ fun i ↦ (ih i (hφ.2 i) ρ).mp (h i),
      fun h i ↦ (ih i (hφ.2 i) ρ).mpr (U.mem_of_le (iInf_le _ i) h)⟩
  | disj I φs ih =>
    simp only [TarskiStructure.Realize, eval_disj]
    refine ⟨fun ⟨i, hi⟩ ↦ U.mem_of_le (le_iSup _ i) ((ih i (hφ.2 i) ρ).mp hi),
      fun h ↦ ?_⟩
    obtain ⟨i, hi⟩ := hUkap.exists_mem_of_iSup_mem hU hφ.1 h
    exact ⟨i, (ih i (hφ.2 i) ρ).mpr hi⟩
  | all B_ ψ ih =>
    simp only [TarskiStructure.Realize, eval_all]
    constructor
    · intro hall
      have hneg_full : (InfFormula.ex B_ ψ.neg).IsInL κ lam := ⟨hφ.1, hφ.2⟩
      obtain ⟨g, hg⟩ := hfull ψ.neg hneg_full ρ
      by_contra hnot
      have hc : (⨅ f : B_ → M, ℳ.eval ψ (Sum.elim ρ f))ᶜ ∈ U :=
        hU.compl_mem_iff_notMem.mpr hnot
      rw [compl_iInf] at hc
      change ℳ.eval (.ex B_ ψ.neg) ρ ∈ U at hc
      rw [hg, eval_neg] at hc
      have hreal : (ℳ.quotient U).Realize ψ
          (fun x ↦ Quotient.mk (ℳ.filterSetoid U) (Sum.elim ρ g x)) := by
        have hsum : (fun x ↦ Quotient.mk (ℳ.filterSetoid U) (Sum.elim ρ g x)) =
            Sum.elim (fun v ↦ Quotient.mk (ℳ.filterSetoid U) (ρ v))
              (fun b ↦ Quotient.mk (ℳ.filterSetoid U) (g b)) := by
          funext x; cases x <;> rfl
        rw [hsum]
        exact hall (fun b ↦ Quotient.mk (ℳ.filterSetoid U) (g b))
      exact hU.compl_mem_iff_notMem.mp hc ((ih hφ.2 (Sum.elim ρ g)).mp hreal)
    · intro h f
      let g : B_ → M := fun b ↦ Quotient.out (f b)
      have hsum : Sum.elim (fun v ↦ Quotient.mk (ℳ.filterSetoid U) (ρ v)) f =
          fun x ↦ Quotient.mk (ℳ.filterSetoid U) (Sum.elim ρ g x) := by
        funext x
        cases x with
        | inl v => rfl
        | inr b => simp [g, Quotient.out_eq]
      rw [hsum]
      exact (ih hφ.2 (Sum.elim ρ g)).mpr (U.mem_of_le (iInf_le _ g) h)
  | ex B_ ψ ih =>
    simp only [TarskiStructure.Realize, eval_ex]
    constructor
    · rintro ⟨f, hf⟩
      let g : B_ → M := fun b ↦ Quotient.out (f b)
      have hsum : Sum.elim (fun v ↦ Quotient.mk (ℳ.filterSetoid U) (ρ v)) f =
          fun x ↦ Quotient.mk (ℳ.filterSetoid U) (Sum.elim ρ g x) := by
        funext x
        cases x with
        | inl v => rfl
        | inr b => simp [g, Quotient.out_eq]
      rw [hsum] at hf
      exact U.mem_of_le (le_iSup _ g) ((ih hφ.2 (Sum.elim ρ g)).mp hf)
    · intro h
      obtain ⟨g, hg⟩ := hfull ψ hφ ρ
      rw [eval_ex] at hg
      rw [hg] at h
      refine ⟨fun b ↦ Quotient.mk (ℳ.filterSetoid U) (g b), ?_⟩
      have hsum : Sum.elim (fun v ↦ Quotient.mk (ℳ.filterSetoid U) (ρ v))
            (fun b ↦ Quotient.mk (ℳ.filterSetoid U) (g b)) =
          fun x ↦ Quotient.mk (ℳ.filterSetoid U) (Sum.elim ρ g x) := by
        funext x; cases x <;> rfl
      rw [hsum]
      exact (ih hφ.2 (Sum.elim ρ g)).mpr h

end BVStructure

/-! ### Boolean satisfiability and semantic consequence -/

section Satisfiability

variable {L : RelSignature.{u}}

/-- A set `Γ` of sentences is **weakly Boolean satisfiable** if there exists a complete Boolean
algebra `B` and a `B`-valued model `ℳ` assigning strictly positive Boolean value (`⊥ < ⟦φ⟧`)
to every `φ ∈ Γ`. -/
def IsWeaklyBVSatisfiable (Γ : Set (InfSentence L)) : Prop :=
  ∃ (B : Type v) (_ : CompleteBooleanAlgebra B) (M : Type w) (ℳ : BVStructure L B M),
    ∀ φ ∈ Γ, (⊥ : B) < ℳ.evalSentence φ

/-- A set `Γ` of sentences is **Boolean satisfiable** if there exists a nontrivial complete
Boolean algebra `B` and a `B`-valued model `ℳ` assigning `⊤` to every `φ ∈ Γ`. -/
def IsBVSatisfiable (Γ : Set (InfSentence L)) : Prop :=
  ∃ (B : Type v) (_ : CompleteBooleanAlgebra B) (_ : Nontrivial B) (M : Type w)
    (ℳ : BVStructure L B M), ∀ φ ∈ Γ, ℳ.evalSentence φ = ⊤

/-- A set `Γ` of sentences is **Boolean satisfiable by a mixing model** ($\mathrm{Sh}$-satisfiable)
if there exists a nontrivial complete Boolean algebra `B` and a `B`-valued model `ℳ` with the
mixing property assigning `⊤` to every `φ ∈ Γ`. -/
def IsShSatisfiable (Γ : Set (InfSentence L)) : Prop :=
  ∃ (B : Type v) (_ : CompleteBooleanAlgebra B) (_ : Nontrivial B) (M : Type w)
    (ℳ : BVStructure L B M), ℳ.HasMixing ∧ ∀ φ ∈ Γ, ℳ.evalSentence φ = ⊤

/-- A set `Γ` of sentences is **Tarski satisfiable** if it has a Tarski model. -/
def IsTarskiSatisfiable (Γ : Set (InfSentence L)) : Prop :=
  ∃ (M : Type w) (ℳ : TarskiStructure L M), ∀ φ ∈ Γ, ℳ.RealizeSentence φ

/-- Semantic consequence over all Boolean-valued models ($\Gamma \models_{\mathrm{BVM}} \Delta$):
in every complete Boolean algebra `B` and `B`-valued model `ℳ`,
$\bigwedge_{\phi \in \Gamma} \llbracket \phi \rrbracket \le
\bigvee_{\psi \in \Delta} \llbracket \psi \rrbracket$. -/
def ModelsBVM (Γ Δ : Set (InfSentence L)) : Prop :=
  ∀ (B : Type v) [CompleteBooleanAlgebra B] (M : Type w) (ℳ : BVStructure L B M),
    (⨅ φ ∈ Γ, ℳ.evalSentence φ) ≤ ⨆ ψ ∈ Δ, ℳ.evalSentence ψ

/-- Semantic consequence over Boolean-valued models with the mixing property
($\Gamma \models_{\mathrm{Sh}} \Delta$). -/
def ModelsSh (Γ Δ : Set (InfSentence L)) : Prop :=
  ∀ (B : Type v) [CompleteBooleanAlgebra B] (M : Type w) (ℳ : BVStructure L B M),
    ℳ.HasMixing → (⨅ φ ∈ Γ, ℳ.evalSentence φ) ≤ ⨆ ψ ∈ Δ, ℳ.evalSentence ψ

/-- Semantic equivalence over $\mathrm{BVM}$: $\Gamma \equiv_{\mathrm{BVM}} \Delta$. -/
def EquivBVM (Γ Δ : Set (InfSentence L)) : Prop :=
  ModelsBVM.{u, v, w} Γ Δ ∧ ModelsBVM.{u, v, w} Δ Γ

/-- Semantic equivalence over $\mathrm{Sh}$: $\Gamma \equiv_{\mathrm{Sh}} \Delta$. -/
def EquivSh (Γ Δ : Set (InfSentence L)) : Prop :=
  ModelsSh.{u, v, w} Γ Δ ∧ ModelsSh.{u, v, w} Δ Γ

/-- `ModelsBVM` implies `ModelsSh` (since every mixing model is a Boolean-valued model). -/
theorem ModelsBVM.modelsSh {Γ Δ : Set (InfSentence L)} (h : ModelsBVM.{u, v, w} Γ Δ) :
    ModelsSh.{u, v, w} Γ Δ :=
  fun B _ M ℳ _ ↦ h B M ℳ

/-- View a Tarski structure as a two-valued `BVStructure` valued in the two-element complete
Boolean algebra `Set (PUnit.{v + 1})` (which lives in `Type v`). -/
def TarskiStructure.toTwoValuedBV {M : Type w} (ℳ : TarskiStructure L M) :
    BVStructure L (Set PUnit.{v + 1}) M where
  nonempty := ℳ.nonempty
  eqVal x y := { _u | x = y }
  eqVal_refl x := by ext u; simp
  eqVal_symm x y := by ext u; exact eq_comm
  eqVal_trans x y z := fun _ ⟨h1, h2⟩ ↦ h1.trans h2
  relVal R xs := { _u | ℳ.relMap R xs }
  relVal_congr R x y := fun u ⟨heq, hx⟩ ↦ by
    have hxy : x = y := funext fun i ↦ by
      rw [Set.iInf_eq_iInter, Set.mem_iInter] at heq
      exact heq i
    exact hxy ▸ hx
  constVal := ℳ.constMap

/-- Every two-valued `BVStructure` coming from a Tarski structure has the mixing property. -/
theorem TarskiStructure.hasMixing_toTwoValuedBV {M : Type w} (ℳ : TarskiStructure L M) :
    (ℳ.toTwoValuedBV : BVStructure L (Set PUnit.{v + 1}) M).HasMixing := by
  intro A _ τ
  by_cases htop : (Set.univ : Set PUnit.{v + 1}) ∈ A
  · refine ⟨τ ⟨Set.univ, htop⟩, fun a u hua ↦ ?_⟩
    have ha : a.1 = Set.univ := by ext ⟨⟩; simp [hua]
    have heq : a = ⟨Set.univ, htop⟩ := Subtype.ext ha
    rw [heq]; rfl
  · obtain ⟨m⟩ := ℳ.nonempty
    refine ⟨m, fun a u hua ↦ ?_⟩
    have ha : a.1 = Set.univ := by ext ⟨⟩; simp [hua]
    exact False.elim (htop (ha ▸ a.2))

/-- Membership of `PUnit.unit` in `toTwoValuedBV.eval φ ρ` coincides with Tarski satisfaction
`ℳ.Realize φ ρ`. -/
theorem TarskiStructure.mem_eval_toTwoValuedBV_iff {M : Type w} (ℳ : TarskiStructure L M)
    {V : Type u} (φ : InfFormula L V) (ρ : V → M) :
    PUnit.unit ∈ (ℳ.toTwoValuedBV : BVStructure L (Set PUnit.{v + 1}) M).eval φ ρ ↔
      ℳ.Realize φ ρ := by
  induction φ with
  | equal t₁ t₂ =>
    have hev : ∀ t : InfTerm L _,
        (ℳ.toTwoValuedBV : BVStructure L (Set PUnit.{v + 1}) M).evalTerm ρ t = ℳ.evalTerm ρ t := by
      intro t; cases t <;> rfl
    rw [BVStructure.eval_equal, hev, hev]
    rfl
  | rel R ts =>
    have hev : ∀ t : InfTerm L _,
        (ℳ.toTwoValuedBV : BVStructure L (Set PUnit.{v + 1}) M).evalTerm ρ t = ℳ.evalTerm ρ t := by
      intro t; cases t <;> rfl
    rw [BVStructure.eval_rel]
    simp only [hev]
    rfl
  | neg _ ih =>
    rw [BVStructure.eval_neg, Set.mem_compl_iff, ih ρ]
    rfl
  | conj I φs ih =>
    rw [BVStructure.eval_conj, Set.iInf_eq_iInter, Set.mem_iInter]
    exact forall_congr' fun i ↦ ih i ρ
  | disj I φs ih =>
    rw [BVStructure.eval_disj, Set.iSup_eq_iUnion, Set.mem_iUnion]
    exact exists_congr fun i ↦ ih i ρ
  | all B_ ψ ih =>
    rw [BVStructure.eval_all, Set.iInf_eq_iInter, Set.mem_iInter]
    exact forall_congr' fun f ↦ ih (Sum.elim ρ f)
  | ex B_ ψ ih =>
    rw [BVStructure.eval_ex, Set.iSup_eq_iUnion, Set.mem_iUnion]
    exact exists_congr fun f ↦ ih (Sum.elim ρ f)

/-- Every Tarski-satisfiable theory is Sh-satisfiable (via `toTwoValuedBV`). -/
theorem IsTarskiSatisfiable.isShSatisfiable {Γ : Set (InfSentence L)}
    (h : IsTarskiSatisfiable.{u, w} Γ) : IsShSatisfiable.{u, v, w} Γ := by
  obtain ⟨M, ℳ, hℳ⟩ := h
  refine ⟨Set PUnit.{v + 1}, inferInstance, inferInstance, M,
    (ℳ.toTwoValuedBV : BVStructure L (Set PUnit.{v + 1}) M),
    ℳ.hasMixing_toTwoValuedBV, fun φ hφ ↦ ?_⟩
  ext ⟨⟩
  simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
  exact (ℳ.mem_eval_toTwoValuedBV_iff φ PEmpty.elim).mpr (hℳ φ hφ)

/-- Every `Sh`-satisfiable theory is Boolean satisfiable. -/
theorem IsShSatisfiable.isBVSatisfiable {Γ : Set (InfSentence L)}
    (h : IsShSatisfiable.{u, v, w} Γ) : IsBVSatisfiable.{u, v, w} Γ :=
  let ⟨B, _, _, M, ℳ, _, hℳ⟩ := h
  ⟨B, inferInstance, inferInstance, M, ℳ, hℳ⟩

/-- Every Boolean-satisfiable theory is weakly Boolean satisfiable. -/
theorem IsBVSatisfiable.isWeaklyBVSatisfiable {Γ : Set (InfSentence L)}
    (h : IsBVSatisfiable.{u, v, w} Γ) : IsWeaklyBVSatisfiable.{u, v, w} Γ :=
  let ⟨B, _, _, M, ℳ, hℳ⟩ := h
  ⟨B, inferInstance, M, ℳ, fun φ hφ ↦ by rw [hℳ φ hφ]; exact bot_lt_top⟩

/-- `Γ` is NOT `Sh`-satisfiable iff `Γ ⊨_Sh ∅`. -/
theorem not_isShSatisfiable_iff_modelsSh_empty {Γ : Set (InfSentence L)} :
    ¬ IsShSatisfiable.{u, v, w} Γ ↔ ModelsSh.{u, v, w} Γ ∅ := by
  constructor
  · intro hnot B _ M ℳ hmix
    rw [iSup_emptyset, le_bot_iff]
    by_contra hne
    let a : B := ⨅ φ ∈ Γ, ℳ.evalSentence φ
    have ha : a ≠ ⊥ := hne
    have : Nontrivial (Set.Iic a) := ⟨⟨⊥, ⊤, fun h ↦ ha (congrArg Subtype.val h).symm⟩⟩
    refine hnot ⟨Set.Iic a, inferInstance, inferInstance, M,
      ℳ.restrictIic a, hmix.restrictIic a, ?_⟩
    intro φ hφ
    apply Subtype.ext
    change ((ℳ.restrictIic a).eval φ PEmpty.elim : B) = a
    rw [ℳ.coe_eval_restrictIic a φ PEmpty.elim]
    exact inf_eq_right.mpr (iInf₂_le φ hφ)
  · rintro hmod ⟨B, _, _, M, ℳ, hmix, hℳ⟩
    have hle := hmod B M ℳ hmix
    rw [iSup_emptyset] at hle
    have htop : (⨅ φ ∈ Γ, ℳ.evalSentence φ) = ⊤ := by
      rw [eq_top_iff]
      exact le_iInf fun φ ↦ le_iInf fun hφ ↦ le_of_eq (hℳ φ hφ).symm
    rw [htop] at hle
    exact top_ne_bot (le_bot_iff.mp hle)

/-- `Γ` is NOT Boolean satisfiable iff `Γ ⊨_BVM ∅`. -/
theorem not_isBVSatisfiable_iff_modelsBVM_empty {Γ : Set (InfSentence L)} :
    ¬ IsBVSatisfiable.{u, v, w} Γ ↔ ModelsBVM.{u, v, w} Γ ∅ := by
  constructor
  · intro hnot B _ M ℳ
    rw [iSup_emptyset, le_bot_iff]
    by_contra hne
    let a : B := ⨅ φ ∈ Γ, ℳ.evalSentence φ
    have ha : a ≠ ⊥ := hne
    have : Nontrivial (Set.Iic a) := ⟨⟨⊥, ⊤, fun h ↦ ha (congrArg Subtype.val h).symm⟩⟩
    refine hnot ⟨Set.Iic a, inferInstance, inferInstance, M, ℳ.restrictIic a, ?_⟩
    intro φ hφ
    apply Subtype.ext
    change ((ℳ.restrictIic a).eval φ PEmpty.elim : B) = a
    rw [ℳ.coe_eval_restrictIic a φ PEmpty.elim]
    exact inf_eq_right.mpr (iInf₂_le φ hφ)
  · rintro hmod ⟨B, _, _, M, ℳ, hℳ⟩
    have hle := hmod B M ℳ
    rw [iSup_emptyset] at hle
    have htop : (⨅ φ ∈ Γ, ℳ.evalSentence φ) = ⊤ := by
      rw [eq_top_iff]
      exact le_iInf fun φ ↦ le_iInf fun hφ ↦ le_of_eq (hℳ φ hφ).symm
    rw [htop] at hle
    exact top_ne_bot (le_bot_iff.mp hle)

end Satisfiability

end InfinitaryLogic
