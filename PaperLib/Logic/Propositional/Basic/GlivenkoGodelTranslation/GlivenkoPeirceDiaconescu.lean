module

public import PaperLib.Logic.Intuitionistic.Kripke
import PaperLib.Logic.Intuitionistic.Glivenko
import PaperLib.Logic.Intuitionistic.Disjunction
import Mathlib.Tactic.TFAE
import Mathlib.Order.Heyting.Regular
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card

/-!
# Double-Negation Translations, Peirce's Law, Diaconescu's Theorem, and Jankov--De Morgan Frames

This module develops a unified algebraic, proof-theoretic, and Kripke-semantic account of the
boundary between intuitionistic propositional calculus (`IPC`), classical propositional calculus
(`CPC`), and intermediate logics over the canonical intuitionistic formula carrier `IntFormula`.

## Main Results

1. **Negative Translations (`godelGentzenTranslation`, `kolmogorovTranslation`,
   `kurodaTranslation`)**:
   - Definitional simp/grind API for the Gödel--Gentzen, Kolmogorov, and Kuroda translations on
     `IntFormula`.
   - Mutual intuitionistic equivalence of all three translations (`godelGentzen_biimp_kolmogorov`,
     `godelGentzen_biimp_kuroda`, `kolmogorov_biimp_kuroda`) and double-negation stability.
   - Fidelity of the Gödel--Gentzen and Kolmogorov embeddings of `CPC` into `IPC`, both with
     translated contexts and with untranslated contexts.

2. **Glivenko's Theorem**:
   - `glivenko_classical_iff_ipc_negNeg`: `ClassicIntProvable Γ φ ↔ IntProvable Γ φ.neg.neg`,
     together with the double-negated context form, negated-formula conservation, and
     equiconsistency (`glivenko_equiconsistency`).

3. **Completeness and Disjunction Property**:
   - `heytingAlgebra_soundness_completeness`: Lindenbaum--Tarski soundness and completeness of
     `IPC` with respect to `HeytingAlgebra`.
   - `booleanAlgebra_soundness_completeness`: soundness and completeness of `CPC` with respect to
     `BooleanAlgebra`.
   - `finiteKripke_completeness`: finite Kripke-frame completeness of `IPC`.
   - `ipc_disjunction_property`: the disjunction property for `IPC` over the empty theory.

4. **Equivalence of Classical Schemata over `IPC` and Heyting Algebras**:
   - `classicalSchema_tfae`: `List.TFAE` equivalence over any theory `Γ` among all instances of
     the law of excluded middle (`lemSchema`), double-negation elimination (`dneSchema`),
     Peirce's law (`peirceSchema`), classical contraposition (`contrapositionSchema`),
     implication-as-disjunction (`impDisjSchema`), Clavius's law (`claviusSchema`), and classical
     collapse (`∀ φ, ClassicIntProvable Γ φ ↔ IntProvable Γ φ`).
   - `heytingAlgebra_boolean_tfae`: the corresponding `List.TFAE` characterization of when a
     `HeytingAlgebra` is Boolean.
   - Explicit finite countermodels (`Fin 3`) refuting Peirce's law, classical contraposition,
     Clavius's law, and implication-as-disjunction over the empty theory in `IPC`.

5. **Diaconescu's Theorem (Constructive Proof)**:
   - `diaconescu_choice_implies_em` and `diaconescu_surjection_section_implies_em`: constructive
     proofs (avoiding `Classical.em` and `Classical.choice`) via the Goodman--Myhill / Diaconescu
     two-subset construction `U = {b | b = false ∨ P}`, `V = {b | b = true ∨ P}` showing that
     choice on two-element families of inhabited subsets of `Bool` (or splitting of surjections
     onto quotients) implies the law of excluded middle `∀ P : Prop, P ∨ ¬ P`.

6. **Jankov--De Morgan Law, Stone Heyting Algebras, and Linear Kripke Frames**:
   - `heytingAlgebra_deMorgan_tfae`: algebraic equivalence on any `HeytingAlgebra` between the
     Stone / weak excluded middle identity `aᶜ ⊔ aᶜᶜ = ⊤` and the second De Morgan law
     `(a ⊓ b)ᶜ = aᶜ ⊔ bᶜ`.
   - `ipc_weakEM_iff_deMorgan`: syntactic equivalence over `IPC` between all instances of
     Jankov's law `¬φ ∨ ¬¬φ` and all instances of De Morgan's law `¬(φ ∧ ψ) → (¬φ ∨ ¬ψ)`.
   - Frame correspondence for Jankov's law (`Order.IsUpwardDirectedAbove`) and Dummett's law
     (`Order.IsUpwardLinear`), showing that upward-linear frames validate both, together with
     concrete `[Nontrivial]` separation witnesses (`Bool`, `Bool × Bool`, `Order.ForkPoset`,
     `Fin 3`).

All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib.Logic.GlivenkoSmallObjectTopo

universe u v

/-- Canonical carrier for intuitionistic propositional formulas over atoms `P`. -/
public abbrev IntuitionisticPropFormula := IntFormula

/-! ### Section 1: Gödel--Gentzen, Kolmogorov, and Kuroda Negative Translations -/

/-- The Gödel--Gentzen negative translation on `IntFormula`, mapping atoms `p` to `¬¬p`,
`⊥` to `⊥`, conjunction and implication structurally, and `φ ∨ ψ` to `¬(¬φᵍ ∧ ¬ψᵍ)`. -/
public def godelGentzenTranslation {P : Type u} : IntFormula P → IntFormula P :=
  IntFormula.goedelGentzen

/-- The Kolmogorov negative translation on `IntFormula`, placing double negation in front of
every subformula. -/
public def kolmogorovTranslation {P : Type u} : IntFormula P → IntFormula P :=
  IntFormula.kolmogorov

/-- The propositional Kuroda negative translation on `IntFormula`, prefixing a formula by
double negation. -/
public def kurodaTranslation {P : Type u} : IntFormula P → IntFormula P :=
  IntFormula.kuroda

@[simp, grind =]
lemma godelGentzenTranslation_var {P : Type u} (p : P) :
    godelGentzenTranslation (IntFormula.var p) = (IntFormula.var p).neg.neg :=
  IntFormula.goedelGentzen_var p

@[simp, grind =]
lemma godelGentzenTranslation_bot {P : Type u} :
    godelGentzenTranslation (IntFormula.bot : IntFormula P) = IntFormula.bot :=
  IntFormula.goedelGentzen_bot

@[simp, grind =]
lemma godelGentzenTranslation_and {P : Type u} (φ ψ : IntFormula P) :
    godelGentzenTranslation (φ.and ψ) =
      (godelGentzenTranslation φ).and (godelGentzenTranslation ψ) :=
  IntFormula.goedelGentzen_and φ ψ

@[simp, grind =]
lemma godelGentzenTranslation_or {P : Type u} (φ ψ : IntFormula P) :
    godelGentzenTranslation (φ.or ψ) =
      ((godelGentzenTranslation φ).neg.and (godelGentzenTranslation ψ).neg).neg :=
  IntFormula.goedelGentzen_or φ ψ

@[simp, grind =]
lemma godelGentzenTranslation_imp {P : Type u} (φ ψ : IntFormula P) :
    godelGentzenTranslation (φ.imp ψ) =
      (godelGentzenTranslation φ).imp (godelGentzenTranslation ψ) :=
  IntFormula.goedelGentzen_imp φ ψ

@[simp, grind =]
lemma godelGentzenTranslation_top {P : Type u} :
    godelGentzenTranslation (IntFormula.top : IntFormula P) = IntFormula.top :=
  IntFormula.goedelGentzen_top

@[simp, grind =]
lemma godelGentzenTranslation_neg {P : Type u} (φ : IntFormula P) :
    godelGentzenTranslation φ.neg = (godelGentzenTranslation φ).neg :=
  IntFormula.goedelGentzen_neg φ

@[simp, grind =]
lemma godelGentzenTranslation_biimp {P : Type u} (φ ψ : IntFormula P) :
    godelGentzenTranslation (φ.biimp ψ) =
      (godelGentzenTranslation φ).biimp (godelGentzenTranslation ψ) :=
  IntFormula.goedelGentzen_biimp φ ψ

@[simp, grind =]
lemma kolmogorovTranslation_var {P : Type u} (p : P) :
    kolmogorovTranslation (IntFormula.var p) = (IntFormula.var p).neg.neg :=
  IntFormula.kolmogorov_var p

@[simp, grind =]
lemma kolmogorovTranslation_bot {P : Type u} :
    kolmogorovTranslation (IntFormula.bot : IntFormula P) = IntFormula.bot.neg.neg :=
  IntFormula.kolmogorov_bot

@[simp, grind =]
lemma kolmogorovTranslation_and {P : Type u} (φ ψ : IntFormula P) :
    kolmogorovTranslation (φ.and ψ) =
      ((kolmogorovTranslation φ).and (kolmogorovTranslation ψ)).neg.neg :=
  IntFormula.kolmogorov_and φ ψ

@[simp, grind =]
lemma kolmogorovTranslation_or {P : Type u} (φ ψ : IntFormula P) :
    kolmogorovTranslation (φ.or ψ) =
      ((kolmogorovTranslation φ).or (kolmogorovTranslation ψ)).neg.neg :=
  IntFormula.kolmogorov_or φ ψ

@[simp, grind =]
lemma kolmogorovTranslation_imp {P : Type u} (φ ψ : IntFormula P) :
    kolmogorovTranslation (φ.imp ψ) =
      ((kolmogorovTranslation φ).imp (kolmogorovTranslation ψ)).neg.neg :=
  IntFormula.kolmogorov_imp φ ψ

@[simp, grind =]
lemma kurodaTranslation_apply {P : Type u} (φ : IntFormula P) :
    kurodaTranslation φ = φ.neg.neg :=
  IntFormula.kuroda_def φ

/-- In any Heyting algebra, the Gödel--Gentzen translation evaluates to the double negation. -/
theorem eval_godelGentzenTranslation {P : Type u} {H : Type*} [HeytingAlgebra H]
    (v : P → H) (φ : IntFormula P) :
    (godelGentzenTranslation φ).eval v = (φ.eval v)ᶜᶜ :=
  IntFormula.eval_goedelGentzen v φ

/-- In any Heyting algebra, the Kolmogorov translation evaluates to the double negation. -/
theorem eval_kolmogorovTranslation {P : Type u} {H : Type*} [HeytingAlgebra H]
    (v : P → H) (φ : IntFormula P) :
    (kolmogorovTranslation φ).eval v = (φ.eval v)ᶜᶜ :=
  IntFormula.eval_kolmogorov v φ

/-- In any Heyting algebra, the Kuroda translation evaluates to the double negation. -/
theorem eval_kurodaTranslation {P : Type u} {H : Type*} [HeytingAlgebra H]
    (v : P → H) (φ : IntFormula P) :
    (kurodaTranslation φ).eval v = (φ.eval v)ᶜᶜ :=
  IntFormula.eval_kuroda v φ

/-- The Gödel--Gentzen and Kolmogorov translations are intuitionistically equivalent. -/
theorem godelGentzen_biimp_kolmogorov {P : Type u} (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    IntProvable Γ ((godelGentzenTranslation φ).biimp (kolmogorovTranslation φ)) :=
  IntProvable.goedelGentzen_biimp_kolmogorov Γ φ

/-- The Gödel--Gentzen and Kuroda translations are intuitionistically equivalent. -/
theorem godelGentzen_biimp_kuroda {P : Type u} (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    IntProvable Γ ((godelGentzenTranslation φ).biimp (kurodaTranslation φ)) :=
  IntProvable.goedelGentzen_biimp_kuroda Γ φ

/-- The Kolmogorov and Kuroda translations are intuitionistically equivalent. -/
theorem kolmogorov_biimp_kuroda {P : Type u} (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    IntProvable Γ ((kolmogorovTranslation φ).biimp (kurodaTranslation φ)) :=
  IntProvable.kolmogorov_biimp_kuroda Γ φ

/-- The Gödel--Gentzen translation is intuitionistically double-negation stable. -/
theorem double_neg_godelGentzen_imp {P : Type u} (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    IntProvable Γ ((godelGentzenTranslation φ).neg.neg.imp (godelGentzenTranslation φ)) :=
  IntProvable.double_neg_goedelGentzen_imp Γ φ

/-- The Kolmogorov translation is intuitionistically double-negation stable. -/
theorem double_neg_kolmogorov_imp {P : Type u} (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    IntProvable Γ ((kolmogorovTranslation φ).neg.neg.imp (kolmogorovTranslation φ)) :=
  IntProvable.double_neg_kolmogorov_imp Γ φ

/-- Fidelity of the Gödel--Gentzen translation with translated hypotheses. -/
theorem classicIntProvable_iff_ipc_godelGentzen {P : Type u}
    {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    ClassicIntProvable Γ φ ↔
      IntProvable (godelGentzenTranslation '' Γ) (godelGentzenTranslation φ) :=
  ClassicIntProvable.iff_intProvable_goedelGentzen

/-- Fidelity of the Gödel--Gentzen translation with untranslated hypotheses. -/
theorem classicIntProvable_iff_ipc_godelGentzen_context {P : Type u}
    {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    ClassicIntProvable Γ φ ↔ IntProvable Γ (godelGentzenTranslation φ) :=
  ClassicIntProvable.iff_intProvable_goedelGentzen_of_context

/-- Fidelity of the Kolmogorov translation with translated hypotheses. -/
theorem classicIntProvable_iff_ipc_kolmogorov {P : Type u}
    {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    ClassicIntProvable Γ φ ↔
      IntProvable (kolmogorovTranslation '' Γ) (kolmogorovTranslation φ) :=
  ClassicIntProvable.iff_intProvable_kolmogorov

/-- Fidelity of the Kolmogorov translation with untranslated hypotheses. -/
theorem classicIntProvable_iff_ipc_kolmogorov_context {P : Type u}
    {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    ClassicIntProvable Γ φ ↔ IntProvable Γ (kolmogorovTranslation φ) :=
  ClassicIntProvable.iff_intProvable_kolmogorov_of_context

/-! ### Section 2: Glivenko's Theorem -/

/-- Glivenko's theorem: `φ` is classically provable from `Γ` if and only if `¬¬φ` is
intuitionistically provable from `Γ`. -/
theorem glivenko_classical_iff_ipc_negNeg {P : Type u}
    {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    ClassicIntProvable Γ φ ↔ IntProvable Γ φ.neg.neg :=
  ClassicIntProvable.iff_intProvable_neg_neg

/-- Glivenko's theorem with double-negated context: `Γ ⊢_CPC φ` if and only if
`{¬¬ψ | ψ ∈ Γ} ⊢_IPC ¬¬φ`. -/
theorem glivenko_classical_iff_ipc_doubleNeg_context {P : Type u}
    {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    ClassicIntProvable Γ φ ↔
      IntProvable ((fun ψ : IntFormula P ↦ ψ.neg.neg) '' Γ) φ.neg.neg :=
  ClassicIntProvable.iff_intProvable_double_neg

/-- Conservation of negated formulas: `Γ ⊢_CPC ¬φ` if and only if `Γ ⊢_IPC ¬φ`. -/
theorem glivenko_neg_conservative {P : Type u}
    {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    ClassicIntProvable Γ φ.neg ↔ IntProvable Γ φ.neg :=
  ClassicIntProvable.iff_intProvable_neg

/-- Equiconsistency of classical and intuitionistic propositional logic over any theory `Γ`. -/
theorem glivenko_equiconsistency {P : Type u} {Γ : Set (IntFormula P)} :
    ClassicIntProvable Γ .bot ↔ IntProvable Γ .bot :=
  ClassicIntProvable.iff_intProvable_bot

/-- Equiconsistency with double-negated hypotheses. -/
theorem glivenko_equiconsistency_doubleNeg_context {P : Type u} {Γ : Set (IntFormula P)} :
    ClassicIntProvable Γ .bot ↔
      IntProvable ((fun ψ : IntFormula P ↦ ψ.neg.neg) '' Γ) .bot :=
  ClassicIntProvable.iff_intProvable_double_neg_bot

/-! ### Section 3: Algebraic Completeness, Finite Kripke Completeness, and Disjunction Property -/

/-- Lindenbaum--Tarski soundness and completeness of `IPC` with respect to Heyting algebras. -/
theorem heytingAlgebra_soundness_completeness {P : Type u}
    {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    IntProvable Γ φ ↔
      ∀ (H : Type u) [HeytingAlgebra H] (v : P → H),
        IntFormula.ModelsTheory v Γ → φ.eval v = ⊤ :=
  IntProvable.iff_forall_eval_eq_top

/-- Lindenbaum--Tarski soundness and completeness of `CPC` with respect to Boolean algebras. -/
theorem booleanAlgebra_soundness_completeness {P : Type u}
    {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    ClassicIntProvable Γ φ ↔
      ∀ (B : Type u) [BooleanAlgebra B] (v : P → B),
        IntFormula.ModelsTheory v Γ → φ.eval v = ⊤ :=
  ClassicIntProvable.iff_forall_eval_eq_top

/-- Finite Kripke-frame soundness and completeness of `IPC` over the empty theory. -/
theorem finiteKripke_completeness {P : Type u} {φ : IntFormula P} :
    IntProvable (∅ : Set (IntFormula P)) φ ↔
      ∀ (W : Type) [PartialOrder W] [Finite W], IntFormula.KripkeValidOn W φ :=
  IntProvable.iff_forall_finite_poset_kripkeValidOn

/-- Disjunction property of intuitionistic propositional logic over the empty theory. -/
theorem ipc_disjunction_property {P : Type u} {φ ψ : IntFormula P} :
    IntProvable (∅ : Set (IntFormula P)) (φ.or ψ) ↔
      IntProvable (∅ : Set (IntFormula P)) φ ∨ IntProvable (∅ : Set (IntFormula P)) ψ :=
  IntProvable.empty_or_iff

/-! ### Section 4: Equivalence of Classical Schemata over `IPC` and Heyting Algebras -/

/-- The law of excluded middle instance `φ ∨ ¬φ`. -/
@[expose]
public def lemSchema {P : Type u} (φ : IntFormula P) : IntFormula P :=
  φ.or φ.neg

/-- The double-negation elimination instance `¬¬φ → φ`. -/
@[expose]
public def dneSchema {P : Type u} (φ : IntFormula P) : IntFormula P :=
  φ.neg.neg.imp φ

/-- Peirce's law instance `((φ → ψ) → φ) → φ`. -/
@[expose]
public def peirceSchema {P : Type u} (φ ψ : IntFormula P) : IntFormula P :=
  ((φ.imp ψ).imp φ).imp φ

/-- The classical contraposition instance `(¬ψ → ¬φ) → (φ → ψ)`. -/
@[expose]
public def contrapositionSchema {P : Type u} (φ ψ : IntFormula P) : IntFormula P :=
  (ψ.neg.imp φ.neg).imp (φ.imp ψ)

/-- The implication-as-disjunction instance `(φ → ψ) → (¬φ ∨ ψ)`. -/
@[expose]
public def impDisjSchema {P : Type u} (φ ψ : IntFormula P) : IntFormula P :=
  (φ.imp ψ).imp (φ.neg.or ψ)

/-- Clavius's law (consequentia mirabilis) instance `(¬φ → φ) → φ`. -/
@[expose]
public def claviusSchema {P : Type u} (φ : IntFormula P) : IntFormula P :=
  (φ.neg.imp φ).imp φ

lemma lemSchema_def {P : Type u} (φ : IntFormula P) :
    lemSchema φ = φ.or φ.neg := rfl

lemma dneSchema_def {P : Type u} (φ : IntFormula P) :
    dneSchema φ = φ.neg.neg.imp φ := rfl

lemma peirceSchema_def {P : Type u} (φ ψ : IntFormula P) :
    peirceSchema φ ψ = ((φ.imp ψ).imp φ).imp φ := rfl

lemma contrapositionSchema_def {P : Type u} (φ ψ : IntFormula P) :
    contrapositionSchema φ ψ = (ψ.neg.imp φ.neg).imp (φ.imp ψ) := rfl

lemma impDisjSchema_def {P : Type u} (φ ψ : IntFormula P) :
    impDisjSchema φ ψ = (φ.imp ψ).imp (φ.neg.or ψ) := rfl

lemma claviusSchema_def {P : Type u} (φ : IntFormula P) :
    claviusSchema φ = (φ.neg.imp φ).imp φ := rfl

private lemma heyting_top_of_peirce {H : Type*} [HeytingAlgebra H]
    (h : ∀ a b : H, ((a ⇨ b) ⇨ a) ⇨ a = ⊤) (a : H) : aᶜᶜ = a := by
  have hbot := h a ⊥
  rw [himp_eq_top_iff] at hbot
  have hle : aᶜᶜ ≤ a := by
    have h2 : aᶜᶜ ≤ (a ⇨ ⊥) ⇨ a := by
      rw [himp_bot]
      exact le_himp_iff.mpr (by rw [inf_comm]; simp)
    exact h2.trans hbot
  exact le_antisymm hle le_compl_compl

private lemma heyting_boolean_of_dne {H : Type*} [HeytingAlgebra H]
    (h : ∀ a : H, aᶜᶜ = a) (a : H) : a ⊔ aᶜ = ⊤ := by
  have h1 : (a ⊔ aᶜ)ᶜ = ⊥ := by simp
  have h2 : (a ⊔ aᶜ)ᶜᶜ = ⊤ := by rw [h1, compl_bot]
  rwa [h] at h2

private lemma heyting_peirce_of_lem {H : Type*} [HeytingAlgebra H]
    (h : ∀ a : H, a ⊔ aᶜ = ⊤) (a b : H) : ((a ⇨ b) ⇨ a) ⇨ a = ⊤ := by
  rw [himp_eq_top_iff]
  have htop : ((a ⇨ b) ⇨ a) = ((a ⇨ b) ⇨ a) ⊓ (a ⊔ aᶜ) := by
    rw [h a, inf_top_eq]
  rw [htop, inf_sup_left]
  refine sup_le inf_le_right ?_
  have hcompl : aᶜ ≤ a ⇨ b := le_himp_iff.mpr (by rw [inf_comm]; simp)
  calc
    ((a ⇨ b) ⇨ a) ⊓ aᶜ ≤ ((a ⇨ b) ⇨ a) ⊓ (a ⇨ b) := inf_le_inf_left _ hcompl
    _ ≤ a := himp_inf_le

private lemma heyting_contrapos_of_lem {H : Type*} [HeytingAlgebra H]
    (h : ∀ a : H, a ⊔ aᶜ = ⊤) (a b : H) : (bᶜ ⇨ aᶜ) ⇨ (a ⇨ b) = ⊤ := by
  rw [himp_eq_top_iff, le_himp_iff]
  have htop : (bᶜ ⇨ aᶜ) ⊓ a = ((bᶜ ⇨ aᶜ) ⊓ a) ⊓ (b ⊔ bᶜ) := by
    rw [h b, inf_top_eq]
  rw [htop, inf_sup_left]
  refine sup_le inf_le_right ?_
  have h1 : ((bᶜ ⇨ aᶜ) ⊓ a) ⊓ bᶜ ≤ aᶜ ⊓ a := by
    refine le_inf ?_ (inf_le_left.trans inf_le_right)
    calc
      ((bᶜ ⇨ aᶜ) ⊓ a) ⊓ bᶜ ≤ (bᶜ ⇨ aᶜ) ⊓ bᶜ := inf_le_inf_right _ inf_le_left
      _ ≤ aᶜ := himp_inf_le
  exact h1.trans (by rw [compl_inf_self]; exact bot_le)

private lemma heyting_dne_of_contrapos {H : Type*} [HeytingAlgebra H]
    (h : ∀ a b : H, (bᶜ ⇨ aᶜ) ⇨ (a ⇨ b) = ⊤) (a : H) : aᶜᶜ = a := by
  have htop := h ⊤ a
  rw [himp_eq_top_iff, top_himp, compl_top, himp_bot] at htop
  exact le_antisymm htop le_compl_compl

private lemma heyting_impDisj_of_lem {H : Type*} [HeytingAlgebra H]
    (h : ∀ a : H, a ⊔ aᶜ = ⊤) (a b : H) : (a ⇨ b) ⇨ (aᶜ ⊔ b) = ⊤ := by
  rw [himp_eq_top_iff]
  have htop : (a ⇨ b) = (a ⇨ b) ⊓ (a ⊔ aᶜ) := by rw [h a, inf_top_eq]
  rw [htop, inf_sup_left]
  refine sup_le ?_ (inf_le_right.trans le_sup_left)
  exact himp_inf_le.trans le_sup_right

private lemma heyting_lem_of_impDisj {H : Type*} [HeytingAlgebra H]
    (h : ∀ a b : H, (a ⇨ b) ⇨ (aᶜ ⊔ b) = ⊤) (a : H) : a ⊔ aᶜ = ⊤ := by
  have h1 := h a a
  rw [himp_self, top_himp, sup_comm] at h1
  exact h1

private lemma heyting_clavius_of_lem {H : Type*} [HeytingAlgebra H]
    (h : ∀ a : H, a ⊔ aᶜ = ⊤) (a : H) : (aᶜ ⇨ a) ⇨ a = ⊤ := by
  have hpeirce := heyting_peirce_of_lem h a ⊥
  simpa [himp_bot] using hpeirce

private lemma heyting_dne_of_clavius {H : Type*} [HeytingAlgebra H]
    (h : ∀ a : H, (aᶜ ⇨ a) ⇨ a = ⊤) (a : H) : aᶜᶜ = a := by
  have hclav := h a
  rw [himp_eq_top_iff] at hclav
  have hle : aᶜᶜ ≤ aᶜ ⇨ a := le_himp_iff.mpr (by simp)
  exact le_antisymm (hle.trans hclav) le_compl_compl

/-- Algebraic equivalence of the classical laws on any Heyting algebra `H`:
excluded middle, double-negation elimination, Peirce's law, classical contraposition,
implication-as-disjunction, and Clavius's law are all equivalent. -/
theorem heytingAlgebra_boolean_tfae (H : Type*) [HeytingAlgebra H] :
    [ ∀ a : H, a ⊔ aᶜ = ⊤,
      ∀ a : H, aᶜᶜ = a,
      ∀ a b : H, ((a ⇨ b) ⇨ a) ⇨ a = ⊤,
      ∀ a b : H, (bᶜ ⇨ aᶜ) ⇨ (a ⇨ b) = ⊤,
      ∀ a b : H, (a ⇨ b) ⇨ (aᶜ ⊔ b) = ⊤,
      ∀ a : H, (aᶜ ⇨ a) ⇨ a = ⊤ ].TFAE := by
  tfae_have 1 → 2 := fun h a ↦
    heyting_top_of_peirce (heyting_peirce_of_lem h) a
  tfae_have 2 → 1 := heyting_boolean_of_dne
  tfae_have 1 → 3 := heyting_peirce_of_lem
  tfae_have 3 → 2 := heyting_top_of_peirce
  tfae_have 1 → 4 := heyting_contrapos_of_lem
  tfae_have 4 → 2 := heyting_dne_of_contrapos
  tfae_have 1 → 5 := heyting_impDisj_of_lem
  tfae_have 5 → 1 := heyting_lem_of_impDisj
  tfae_have 1 → 6 := heyting_clavius_of_lem
  tfae_have 6 → 2 := heyting_dne_of_clavius
  tfae_finish

/-- Over any intuitionistic theory `Γ`, all classical axiom schemata (LEM, DNE, Peirce's law,
classical contraposition, implication-as-disjunction, Clavius's law) and classical collapse
`∀ φ, ClassicIntProvable Γ φ ↔ IntProvable Γ φ` are pairwise equivalent. -/
theorem classicalSchema_tfae {P : Type u} (Γ : Set (IntFormula P)) :
    [ ∀ φ : IntFormula P, IntProvable Γ (lemSchema φ),
      ∀ φ : IntFormula P, IntProvable Γ (dneSchema φ),
      ∀ φ ψ : IntFormula P, IntProvable Γ (peirceSchema φ ψ),
      ∀ φ ψ : IntFormula P, IntProvable Γ (contrapositionSchema φ ψ),
      ∀ φ ψ : IntFormula P, IntProvable Γ (impDisjSchema φ ψ),
      ∀ φ : IntFormula P, IntProvable Γ (claviusSchema φ),
      ∀ φ : IntFormula P, ClassicIntProvable Γ φ ↔ IntProvable Γ φ ].TFAE := by
  have hlin := heytingAlgebra_boolean_tfae (IntLindenbaum Γ)
  have h1 : (∀ φ : IntFormula P, IntProvable Γ (lemSchema φ)) ↔
      (∀ a : IntLindenbaum Γ, a ⊔ aᶜ = ⊤) := by
    constructor
    · intro h a
      obtain ⟨φ, rfl⟩ := IntLindenbaum.surjective_mk Γ a
      have htop := (IntLindenbaum.mk_eq_top_iff).mpr (h φ)
      simpa [lemSchema, IntLindenbaum.mk_sup, IntLindenbaum.mk_compl] using htop
    · intro h φ
      rw [← IntLindenbaum.mk_eq_top_iff]
      simpa [lemSchema, IntLindenbaum.mk_sup, IntLindenbaum.mk_compl] using
        h (IntLindenbaum.mk Γ φ)
  have h2 : (∀ φ : IntFormula P, IntProvable Γ (dneSchema φ)) ↔
      (∀ a : IntLindenbaum Γ, aᶜᶜ = a) := by
    constructor
    · intro h a
      obtain ⟨φ, rfl⟩ := IntLindenbaum.surjective_mk Γ a
      have hle : (IntLindenbaum.mk Γ φ)ᶜᶜ ≤ IntLindenbaum.mk Γ φ := by
        rw [← IntLindenbaum.mk_compl, ← IntLindenbaum.mk_compl, IntLindenbaum.mk_le_mk_iff]
        exact h φ
      exact le_antisymm hle le_compl_compl
    · intro h φ
      rw [dneSchema, ← IntLindenbaum.mk_le_mk_iff, IntLindenbaum.mk_compl, IntLindenbaum.mk_compl]
      exact (h (IntLindenbaum.mk Γ φ)).le
  have h3 : (∀ φ ψ : IntFormula P, IntProvable Γ (peirceSchema φ ψ)) ↔
      (∀ a b : IntLindenbaum Γ, ((a ⇨ b) ⇨ a) ⇨ a = ⊤) := by
    constructor
    · intro h a b
      obtain ⟨φ, rfl⟩ := IntLindenbaum.surjective_mk Γ a
      obtain ⟨ψ, rfl⟩ := IntLindenbaum.surjective_mk Γ b
      have htop := (IntLindenbaum.mk_eq_top_iff).mpr (h φ ψ)
      simpa [peirceSchema, IntLindenbaum.mk_himp] using htop
    · intro h φ ψ
      rw [← IntLindenbaum.mk_eq_top_iff]
      simpa [peirceSchema, IntLindenbaum.mk_himp] using
        h (IntLindenbaum.mk Γ φ) (IntLindenbaum.mk Γ ψ)
  have h4 : (∀ φ ψ : IntFormula P, IntProvable Γ (contrapositionSchema φ ψ)) ↔
      (∀ a b : IntLindenbaum Γ, (bᶜ ⇨ aᶜ) ⇨ (a ⇨ b) = ⊤) := by
    constructor
    · intro h a b
      obtain ⟨φ, rfl⟩ := IntLindenbaum.surjective_mk Γ a
      obtain ⟨ψ, rfl⟩ := IntLindenbaum.surjective_mk Γ b
      have htop := (IntLindenbaum.mk_eq_top_iff).mpr (h φ ψ)
      simpa [contrapositionSchema, IntLindenbaum.mk_himp, IntLindenbaum.mk_compl] using htop
    · intro h φ ψ
      rw [← IntLindenbaum.mk_eq_top_iff]
      simpa [contrapositionSchema, IntLindenbaum.mk_himp, IntLindenbaum.mk_compl] using
        h (IntLindenbaum.mk Γ φ) (IntLindenbaum.mk Γ ψ)
  have h5 : (∀ φ ψ : IntFormula P, IntProvable Γ (impDisjSchema φ ψ)) ↔
      (∀ a b : IntLindenbaum Γ, (a ⇨ b) ⇨ (aᶜ ⊔ b) = ⊤) := by
    constructor
    · intro h a b
      obtain ⟨φ, rfl⟩ := IntLindenbaum.surjective_mk Γ a
      obtain ⟨ψ, rfl⟩ := IntLindenbaum.surjective_mk Γ b
      have htop := (IntLindenbaum.mk_eq_top_iff).mpr (h φ ψ)
      simpa [impDisjSchema, IntLindenbaum.mk_himp, IntLindenbaum.mk_sup,
        IntLindenbaum.mk_compl] using htop
    · intro h φ ψ
      rw [← IntLindenbaum.mk_eq_top_iff]
      simpa [impDisjSchema, IntLindenbaum.mk_himp, IntLindenbaum.mk_sup,
        IntLindenbaum.mk_compl] using h (IntLindenbaum.mk Γ φ) (IntLindenbaum.mk Γ ψ)
  have h6 : (∀ φ : IntFormula P, IntProvable Γ (claviusSchema φ)) ↔
      (∀ a : IntLindenbaum Γ, (aᶜ ⇨ a) ⇨ a = ⊤) := by
    constructor
    · intro h a
      obtain ⟨φ, rfl⟩ := IntLindenbaum.surjective_mk Γ a
      have htop := (IntLindenbaum.mk_eq_top_iff).mpr (h φ)
      simpa [claviusSchema, IntLindenbaum.mk_himp, IntLindenbaum.mk_compl] using htop
    · intro h φ
      rw [← IntLindenbaum.mk_eq_top_iff]
      simpa [claviusSchema, IntLindenbaum.mk_himp, IntLindenbaum.mk_compl] using
        h (IntLindenbaum.mk Γ φ)
  have h27 : (∀ φ : IntFormula P, IntProvable Γ (dneSchema φ)) ↔
      (∀ φ : IntFormula P, ClassicIntProvable Γ φ ↔ IntProvable Γ φ) := by
    constructor
    · intro hdne φ
      refine ⟨fun hc ↦ ?_, IntProvable.toClassic⟩
      have hnn : IntProvable Γ φ.neg.neg := glivenko_classical_iff_ipc_negNeg.mp hc
      exact IntProvable.mp (hdne φ) hnn
    · intro hcol φ
      exact (hcol (dneSchema φ)).mp (ClassicIntProvable.axDNE φ)
  tfae_have 1 ↔ 2 := h1.trans ((hlin.out 1 2).trans h2.symm)
  tfae_have 1 ↔ 3 := h1.trans ((hlin.out 1 3).trans h3.symm)
  tfae_have 1 ↔ 4 := h1.trans ((hlin.out 1 4).trans h4.symm)
  tfae_have 1 ↔ 5 := h1.trans ((hlin.out 1 5).trans h5.symm)
  tfae_have 1 ↔ 6 := h1.trans ((hlin.out 1 6).trans h6.symm)
  tfae_have 2 ↔ 7 := h27
  tfae_finish

private lemma fin3_himp_one_zero : ((1 : Fin 3) ⇨ 0) = 0 := by
  decide

private lemma fin3_compl_one : ((1 : Fin 3)ᶜ) = 0 := by
  decide

private lemma fin3_himp_zero_one : ((0 : Fin 3) ⇨ 1) = 2 := by
  decide

/-- Peirce's law is not provable in `IPC` over the empty theory (refuted on the 3-element chain
`Fin 3` with `v p = 1`, `v q = 0`). -/
theorem not_ipc_peirce {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ IntProvable (∅ : Set (IntFormula P)) (peirceSchema (.var p) (.var q)) := by
  classical
  intro hprov
  let v : P → Fin 3 := fun r ↦ if r = p then 1 else 0
  have hev := IntProvable.eval_eq_top (H := Fin 3) (v := v) hprov (IntFormula.modelsTheory_empty v)
  have hvp : v p = 1 := by simp [v]
  have hvq : v q = 0 := by simp [v, hpq.symm]
  simp only [peirceSchema, IntFormula.eval_imp, IntFormula.eval_var, hvp, hvq] at hev
  have hval : ((((1 : Fin 3) ⇨ 0) ⇨ 1) ⇨ 1) = (1 : Fin 3) := by decide
  rw [hval] at hev
  exact absurd hev (by decide)

/-- Classical contraposition is not provable in `IPC` over the empty theory (refuted on `Fin 3`
with `v p = 2`, `v q = 1`). -/
theorem not_ipc_contraposition {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ IntProvable (∅ : Set (IntFormula P)) (contrapositionSchema (.var p) (.var q)) := by
  classical
  intro hprov
  let v : P → Fin 3 := fun r ↦ if r = p then 2 else 1
  have hev := IntProvable.eval_eq_top (H := Fin 3) (v := v) hprov (IntFormula.modelsTheory_empty v)
  have hvp : v p = 2 := by simp [v]
  have hvq : v q = 1 := by simp [v, hpq.symm]
  simp only [contrapositionSchema, IntFormula.eval_imp, IntFormula.eval_neg,
    IntFormula.eval_var, hvp, hvq] at hev
  have hval : (((1 : Fin 3)ᶜ ⇨ (2 : Fin 3)ᶜ) ⇨ ((2 : Fin 3) ⇨ 1)) = (1 : Fin 3) := by decide
  rw [hval] at hev
  exact absurd hev (by decide)

/-- Clavius's law `(¬p → p) → p` is not provable in `IPC` over the empty theory (refuted on
`Fin 3` with `v p = 1`). -/
theorem not_ipc_clavius {P : Type u} (p : P) :
    ¬ IntProvable (∅ : Set (IntFormula P)) (claviusSchema (.var p)) := by
  intro hprov
  let v : P → Fin 3 := fun _ ↦ 1
  have hev := IntProvable.eval_eq_top (H := Fin 3) (v := v) hprov (IntFormula.modelsTheory_empty v)
  simp only [claviusSchema, IntFormula.eval_imp, IntFormula.eval_neg, IntFormula.eval_var, v] at hev
  have hval : (((1 : Fin 3)ᶜ ⇨ 1) ⇨ 1) = (1 : Fin 3) := by decide
  rw [hval] at hev
  exact absurd hev (by decide)

/-- Implication-as-disjunction `(p → q) → (¬p ∨ q)` is not provable in `IPC` over the empty
theory (refuted on `Fin 3` with `v p = 1`, `v q = 1`). -/
theorem not_ipc_impDisj {P : Type u} (p q : P) :
    ¬ IntProvable (∅ : Set (IntFormula P)) (impDisjSchema (.var p) (.var q)) := by
  intro hprov
  let v : P → Fin 3 := fun _ ↦ 1
  have hev := IntProvable.eval_eq_top (H := Fin 3) (v := v) hprov (IntFormula.modelsTheory_empty v)
  simp only [impDisjSchema, IntFormula.eval_imp, IntFormula.eval_or, IntFormula.eval_neg,
    IntFormula.eval_var, v] at hev
  have hval : (((1 : Fin 3) ⇨ 1) ⇨ ((1 : Fin 3)ᶜ ⊔ 1)) = (1 : Fin 3) := by decide
  rw [hval] at hev
  exact absurd hev (by decide)

/-- Non-vacuity: the finite Heyting algebra `Fin 3 × Fin 3 × Fin 3` witnesses that `IntFormula`
evaluations simultaneously refute Peirce's law, Clavius's law, implication-as-disjunction, and
classical contraposition. -/
theorem exists_finite_heyting_refuting_classical_schemata :
    ∃ (H : Type) (_ : HeytingAlgebra H) (_ : Finite H) (_ : Nontrivial H) (a b : H),
      ((a ⇨ b) ⇨ a) ⇨ a ≠ ⊤ ∧ (aᶜ ⇨ a) ⇨ a ≠ ⊤ ∧ (a ⇨ b) ⇨ (aᶜ ⊔ b) ≠ ⊤ ∧
        (bᶜ ⇨ aᶜ) ⇨ (a ⇨ b) ≠ ⊤ :=
  ⟨Fin 3 × Fin 3 × Fin 3, inferInstance, inferInstance, inferInstance, (1, 1, 2), (0, 1, 1),
    by decide, by decide, by decide, by decide⟩

/-! ### Section 5: Diaconescu's Theorem (Constructive Proof) -/

/-- The Goodman--Myhill / Diaconescu left subset `U_P = {b : Bool | b = false ∨ P}`. -/
@[expose]
public def diaconescuLeft (P : Prop) : Set Bool :=
  {b : Bool | b = false ∨ P}

/-- The Goodman--Myhill / Diaconescu right subset `V_P = {b : Bool | b = true ∨ P}`. -/
@[expose]
public def diaconescuRight (P : Prop) : Set Bool :=
  {b : Bool | b = true ∨ P}

@[simp, grind =]
lemma mem_diaconescuLeft_iff {P : Prop} {b : Bool} :
    b ∈ diaconescuLeft P ↔ b = false ∨ P := Iff.rfl

@[simp, grind =]
lemma mem_diaconescuRight_iff {P : Prop} {b : Bool} :
    b ∈ diaconescuRight P ↔ b = true ∨ P := Iff.rfl

/-- `false` belongs to `diaconescuLeft P`. -/
lemma false_mem_diaconescuLeft (P : Prop) : false ∈ diaconescuLeft P :=
  Or.inl rfl

/-- `true` belongs to `diaconescuRight P`. -/
lemma true_mem_diaconescuRight (P : Prop) : true ∈ diaconescuRight P :=
  Or.inl rfl

/-- When `P` holds, the two Diaconescu subsets coincide (using propositional and set
extensionality, without `Classical.em`). -/
theorem diaconescuLeft_eq_diaconescuRight_of_true {P : Prop} (hP : P) :
    diaconescuLeft P = diaconescuRight P := by
  ext b
  exact ⟨fun _ ↦ Or.inr hP, fun _ ↦ Or.inr hP⟩

/-- Diaconescu's theorem (choice-function form): if there is a choice function selecting an
element from every inhabited subset of `Bool`, then every proposition satisfies the law of
excluded middle `P ∨ ¬ P`.

This proof is completely constructive (it does not invoke `Classical.em` or `Classical.choice`,
using only `propext`, `funext`, and `Bool` decidability). -/
theorem diaconescu_choice_implies_em
    (hChoice : ∃ f : {S : Set Bool // S.Nonempty} → Bool, ∀ S, f S ∈ S.1) :
    ∀ P : Prop, P ∨ ¬ P := by
  rcases hChoice with ⟨f, hf⟩
  intro P
  let U : {S : Set Bool // S.Nonempty} := ⟨diaconescuLeft P, ⟨false, false_mem_diaconescuLeft P⟩⟩
  let V : {S : Set Bool // S.Nonempty} := ⟨diaconescuRight P, ⟨true, true_mem_diaconescuRight P⟩⟩
  have hU : f U = false ∨ P := hf U
  have hV : f V = true ∨ P := hf V
  cases hU with
  | inr hP => exact Or.inl hP
  | inl hfU =>
    cases hV with
    | inr hP => exact Or.inl hP
    | inl hfV =>
      right
      intro hP
      have hUV : U = V := Subtype.ext (diaconescuLeft_eq_diaconescuRight_of_true hP)
      have heq : f U = f V := congrArg f hUV
      rw [hfU, hfV] at heq
      exact Bool.false_ne_true heq

/-- Constructive equivalence relation on `Bool` identifying `false` and `true` exactly when
`P` holds. -/
private def diaconescuRel (P : Prop) (a b : Bool) : Prop :=
  a = b ∨ P

private lemma diaconescuRel_equivalence (P : Prop) : Equivalence (diaconescuRel P) where
  refl _ := Or.inl rfl
  symm h := h.elim (fun hab ↦ Or.inl hab.symm) Or.inr
  trans h1 h2 := h1.elim (fun hab ↦ h2.elim (fun hbc ↦ Or.inl (hab.trans hbc)) Or.inr) Or.inr

/-- Diaconescu's theorem (surjection-section / projective-quotient form): if every surjection
`Bool → Quot r` onto a quotient of `Bool` admits a section `s` with `Quot.mk r (s q) = q`,
then the law of excluded middle `∀ P : Prop, P ∨ ¬ P` holds.

This proof uses only `propext`, `Quot.sound`, and `Bool` decidability (no `Classical.em` or
`Classical.choice`). -/
theorem diaconescu_surjection_section_implies_em
    (hSplit : ∀ r : Bool → Bool → Prop,
      ∃ s : Quot r → Bool, ∀ q : Quot r, Quot.mk r (s q) = q) :
    ∀ P : Prop, P ∨ ¬ P := by
  intro P
  let r : Bool → Bool → Prop := diaconescuRel P
  rcases hSplit r with ⟨s, hs⟩
  let qF : Quot r := Quot.mk r false
  let qT : Quot r := Quot.mk r true
  have hEqv := diaconescuRel_equivalence P
  have hSound : ∀ a b : Bool, Quot.mk r a = Quot.mk r b → r a b := by
    intro a b hq
    have hlift : Quot.lift (fun x ↦ r a x)
        (fun x y hxy ↦ propext ⟨fun hax ↦ hEqv.trans hax hxy,
          fun hay ↦ hEqv.trans hay (hEqv.symm hxy)⟩) (Quot.mk r a) =
        Quot.lift (fun x ↦ r a x)
          (fun x y hxy ↦ propext ⟨fun hax ↦ hEqv.trans hax hxy,
            fun hay ↦ hEqv.trans hay (hEqv.symm hxy)⟩) (Quot.mk r b) :=
      congrArg _ hq
    exact hlift.mp (hEqv.refl a)
  have hF : r (s qF) false := hSound (s qF) false (hs qF)
  have hT : r (s qT) true := hSound (s qT) true (hs qT)
  cases hF with
  | inr hP => exact Or.inl hP
  | inl hsF =>
    cases hT with
    | inr hP => exact Or.inl hP
    | inl hsT =>
      right
      intro hP
      have hq : qF = qT := Quot.sound (Or.inr hP)
      have hseq : s qF = s qT := congrArg s hq
      rw [hsF, hsT] at hseq
      exact Bool.false_ne_true hseq

/-! ### Section 6: Jankov--De Morgan Law, Stone Heyting Algebras, and Linear Kripke Frames -/

/-- The second De Morgan schema instance `¬(φ ∧ ψ) → (¬φ ∨ ¬ψ)`. -/
@[expose]
public def deMorganSchema {P : Type u} (φ ψ : IntFormula P) : IntFormula P :=
  (φ.and ψ).neg.imp (φ.neg.or ψ.neg)

lemma deMorganSchema_def {P : Type u} (φ ψ : IntFormula P) :
    deMorganSchema φ ψ = (φ.and ψ).neg.imp (φ.neg.or ψ.neg) := rfl

private lemma heyting_deMorgan_of_stone {H : Type*} [HeytingAlgebra H]
    (h : ∀ a : H, aᶜ ⊔ aᶜᶜ = ⊤) (a b : H) : (a ⊓ b)ᶜ = aᶜ ⊔ bᶜ := by
  refine le_antisymm ?_ (sup_le (compl_le_compl inf_le_left) (compl_le_compl inf_le_right))
  have htop : (a ⊓ b)ᶜ = (a ⊓ b)ᶜ ⊓ (aᶜ ⊔ aᶜᶜ) := by rw [h a, inf_top_eq]
  rw [htop, inf_sup_left]
  refine sup_le (inf_le_right.trans le_sup_left) ?_
  have hle : (a ⊓ b)ᶜ ⊓ aᶜᶜ ≤ bᶜ := by
    rw [le_compl_iff_disjoint_right, disjoint_iff]
    have hdisj : (a ⊓ b)ᶜ ⊓ b ≤ aᶜ := by
      rw [le_compl_iff_disjoint_right, disjoint_iff]
      calc
        ((a ⊓ b)ᶜ ⊓ b) ⊓ a = (a ⊓ b)ᶜ ⊓ (a ⊓ b) := by
          rw [inf_assoc, inf_comm b a]
        _ = ⊥ := compl_inf_self (a ⊓ b)
    exact eq_bot_iff.mpr <| calc
      ((a ⊓ b)ᶜ ⊓ aᶜᶜ) ⊓ b = ((a ⊓ b)ᶜ ⊓ b) ⊓ aᶜᶜ := by
        rw [inf_assoc, inf_comm aᶜᶜ b, ← inf_assoc]
      _ ≤ aᶜ ⊓ aᶜᶜ := inf_le_inf_right _ hdisj
      _ = ⊥ := inf_compl_self aᶜ
  exact hle.trans le_sup_right

private lemma heyting_stone_of_deMorgan {H : Type*} [HeytingAlgebra H]
    (h : ∀ a b : H, (a ⊓ b)ᶜ = aᶜ ⊔ bᶜ) (a : H) : aᶜ ⊔ aᶜᶜ = ⊤ := by
  have hdm := h a aᶜ
  rw [inf_compl_self, compl_bot] at hdm
  exact hdm.symm

private lemma heyting_deMorgan_le_iff {H : Type*} [HeytingAlgebra H] (a b : H) :
    (a ⊓ b)ᶜ = aᶜ ⊔ bᶜ ↔ (a ⊓ b)ᶜ ⇨ (aᶜ ⊔ bᶜ) = ⊤ := by
  rw [himp_eq_top_iff]
  exact ⟨fun h ↦ h.le, fun hle ↦
    le_antisymm hle (sup_le (compl_le_compl inf_le_left) (compl_le_compl inf_le_right))⟩

/-- Algebraic characterization of Stone / De Morgan Heyting algebras: in any Heyting algebra `H`,
the Jankov / Stone identity `∀ a, aᶜ ⊔ aᶜᶜ = ⊤`, the second De Morgan law
`∀ a b, (a ⊓ b)ᶜ = aᶜ ⊔ bᶜ`, and the implication form `∀ a b, (a ⊓ b)ᶜ ⇨ (aᶜ ⊔ bᶜ) = ⊤` are
equivalent. -/
theorem heytingAlgebra_deMorgan_tfae (H : Type*) [HeytingAlgebra H] :
    [ ∀ a : H, aᶜ ⊔ aᶜᶜ = ⊤,
      ∀ a b : H, (a ⊓ b)ᶜ = aᶜ ⊔ bᶜ,
      ∀ a b : H, (a ⊓ b)ᶜ ⇨ (aᶜ ⊔ bᶜ) = ⊤ ].TFAE := by
  tfae_have 1 → 2 := heyting_deMorgan_of_stone
  tfae_have 2 → 1 := heyting_stone_of_deMorgan
  tfae_have 2 ↔ 3 := forall₂_congr fun a b ↦ heyting_deMorgan_le_iff a b
  tfae_finish

/-- Syntactic equivalence over any intuitionistic theory `Γ` between Jankov's weak excluded
middle schema `¬φ ∨ ¬¬φ` and De Morgan's law `¬(φ ∧ ψ) → (¬φ ∨ ¬ψ)`. -/
theorem ipc_weakEM_iff_deMorgan {P : Type u} (Γ : Set (IntFormula P)) :
    (∀ φ : IntFormula P, IntProvable Γ (IntFormula.weakEM φ)) ↔
      (∀ φ ψ : IntFormula P, IntProvable Γ (deMorganSchema φ ψ)) := by
  have hdm := heytingAlgebra_deMorgan_tfae (IntLindenbaum Γ)
  have hwem : (∀ φ : IntFormula P, IntProvable Γ (IntFormula.weakEM φ)) ↔
      (∀ a : IntLindenbaum Γ, aᶜ ⊔ aᶜᶜ = ⊤) := by
    constructor
    · intro h a
      obtain ⟨φ, rfl⟩ := IntLindenbaum.surjective_mk Γ a
      have htop := (IntLindenbaum.mk_eq_top_iff).mpr (h φ)
      simpa [IntFormula.weakEM_def, IntLindenbaum.mk_sup, IntLindenbaum.mk_compl] using htop
    · intro h φ
      rw [← IntLindenbaum.mk_eq_top_iff]
      simpa [IntFormula.weakEM_def, IntLindenbaum.mk_sup, IntLindenbaum.mk_compl] using
        h (IntLindenbaum.mk Γ φ)
  have hdm' : (∀ φ ψ : IntFormula P, IntProvable Γ (deMorganSchema φ ψ)) ↔
      (∀ a b : IntLindenbaum Γ, (a ⊓ b)ᶜ ⇨ (aᶜ ⊔ bᶜ) = ⊤) := by
    constructor
    · intro h a b
      obtain ⟨φ, rfl⟩ := IntLindenbaum.surjective_mk Γ a
      obtain ⟨ψ, rfl⟩ := IntLindenbaum.surjective_mk Γ b
      have htop := (IntLindenbaum.mk_eq_top_iff).mpr (h φ ψ)
      simpa [deMorganSchema, IntLindenbaum.mk_himp, IntLindenbaum.mk_inf, IntLindenbaum.mk_sup,
        IntLindenbaum.mk_compl] using htop
    · intro h φ ψ
      rw [← IntLindenbaum.mk_eq_top_iff]
      simpa [deMorganSchema, IntLindenbaum.mk_himp, IntLindenbaum.mk_inf, IntLindenbaum.mk_sup,
        IntLindenbaum.mk_compl] using h (IntLindenbaum.mk Γ φ) (IntLindenbaum.mk Γ ψ)
  exact hwem.trans ((hdm.out 1 3).trans hdm'.symm)

/-- Frame correspondence for Jankov's weak excluded middle: a Kripke frame `W` validates all
instances of `¬φ ∨ ¬¬φ` if and only if `W` is upward-directed above every world. -/
theorem kripkeFrame_weakEM_iff_isUpwardDirectedAbove {W : Type*} [Preorder W]
    (P : Type u) [Nonempty P] :
    Order.IsUpwardDirectedAbove W ↔
      ∀ φ : IntFormula P, IntFormula.KripkeValidOn W (IntFormula.weakEM φ) :=
  Order.isUpwardDirectedAbove_iff_forall_kripkeValidOn_weakEM P

/-- Frame correspondence for Dummett's prelinearity law: a Kripke frame `W` validates all
instances of `(φ → ψ) ∨ (ψ → φ)` if and only if `W` is upward-linear above every world. -/
theorem kripkeFrame_dummett_iff_isUpwardLinear {W : Type*} [Preorder W]
    (P : Type u) [Nontrivial P] :
    Order.IsUpwardLinear W ↔
      ∀ φ ψ : IntFormula P, IntFormula.KripkeValidOn W (IntFormula.dummett φ ψ) :=
  Order.isUpwardLinear_iff_forall_kripkeValidOn_dummett P

/-- Frame correspondence for De Morgan's law: an upward-directed Kripke frame validates all
instances of `¬(φ ∧ ψ) → (¬φ ∨ ¬ψ)`. -/
theorem isUpwardDirectedAbove_kripkeValidOn_deMorgan {W : Type*} [Preorder W]
    (hdir : Order.IsUpwardDirectedAbove W) {P : Type u} (φ ψ : IntFormula P) :
    IntFormula.KripkeValidOn W (deMorganSchema φ ψ) := by
  intro V w
  rw [deMorganSchema, IntFormula.forces_imp]
  intro u _ hneg
  rw [IntFormula.forces_or, IntFormula.forces_neg, IntFormula.forces_neg]
  by_contra h
  push Not at h
  rcases h with ⟨⟨u₁, huu₁, hφ⟩, ⟨u₂, huu₂, hψ⟩⟩
  rcases hdir huu₁ huu₂ with ⟨z, hu₁z, hu₂z⟩
  have huz : u ≤ z := huu₁.trans hu₁z
  have hneg_z := IntFormula.forces_neg V u (φ.and ψ) |>.mp hneg huz
  exact hneg_z ((IntFormula.forces_and V z φ ψ).mpr ⟨hφ.mono hu₁z, hψ.mono hu₂z⟩)

/-- Every upward-linear Kripke frame validates both Dummett's law and Jankov--De Morgan's laws. -/
theorem isUpwardLinear_kripkeValidOn_dummett_and_deMorgan {W : Type*} [Preorder W]
    (hlin : Order.IsUpwardLinear W) {P : Type u} (φ ψ : IntFormula P) :
    IntFormula.KripkeValidOn W (IntFormula.dummett φ ψ) ∧
      IntFormula.KripkeValidOn W (IntFormula.weakEM φ) ∧
      IntFormula.KripkeValidOn W (deMorganSchema φ ψ) :=
  ⟨hlin.kripkeValidOn_dummett φ ψ,
   hlin.isUpwardDirectedAbove.kripkeValidOn_weakEM φ,
   isUpwardDirectedAbove_kripkeValidOn_deMorgan hlin.isUpwardDirectedAbove φ ψ⟩

/-- Every linearly ordered Kripke frame (such as `Fin 3` or `Bool`) validates Dummett's law,
Jankov's weak excluded middle, and De Morgan's law. -/
theorem linearOrder_kripkeValidOn_dummett_and_deMorgan {L : Type*} [LinearOrder L]
    {P : Type u} (φ ψ : IntFormula P) :
    IntFormula.KripkeValidOn L (IntFormula.dummett φ ψ) ∧
      IntFormula.KripkeValidOn L (IntFormula.weakEM φ) ∧
      IntFormula.KripkeValidOn L (deMorganSchema φ ψ) :=
  isUpwardLinear_kripkeValidOn_dummett_and_deMorgan Order.isUpwardLinear_of_linearOrder φ ψ

/-- Concrete `[Nontrivial]` separation witness 1: `Bool` (linear order of size 2) is
upward-linear, validates Dummett's law and Jankov--De Morgan's law, yet refutes classical
excluded middle. -/
private theorem witness_bool_linear_nonclassical {P : Type u} (p : P) :
    Nontrivial Bool ∧
      Order.IsUpwardLinear Bool ∧
      (∀ φ ψ : IntFormula P, IntFormula.KripkeValidOn Bool (IntFormula.dummett φ ψ)) ∧
      (∀ φ : IntFormula P, IntFormula.KripkeValidOn Bool (IntFormula.weakEM φ)) ∧
      ¬ IntFormula.KripkeValidOn Bool (lemSchema (.var p)) := by
  refine ⟨inferInstance, Order.isUpwardLinear_of_linearOrder,
    fun φ ψ ↦ (linearOrder_kripkeValidOn_dummett_and_deMorgan φ ψ).1,
    fun φ ↦ (linearOrder_kripkeValidOn_dummett_and_deMorgan φ φ).2.1, ?_⟩
  intro hvalid
  have hsym := IntFormula.symm_of_kripkeValidOn_em p hvalid
  have htf : (true : Bool) ≤ false := hsym.symm false true (by decide)
  exact absurd htf (by decide)

/-- Concrete `[Nontrivial]` separation witness 2: `Bool × Bool` is upward-directed (hence
validates Jankov--De Morgan) but not upward-linear (hence refutes Dummett's law). -/
private theorem witness_boolProd_deMorgan_not_dummett {P : Type u} {p q : P} (hpq : p ≠ q) :
    Nontrivial (Bool × Bool) ∧
      Order.IsUpwardDirectedAbove (Bool × Bool) ∧
      ¬ Order.IsUpwardLinear (Bool × Bool) ∧
      (∀ φ ψ : IntFormula P, IntFormula.KripkeValidOn (Bool × Bool) (deMorganSchema φ ψ)) ∧
      ¬ IntFormula.KripkeValidOn (Bool × Bool) (IntFormula.dummett (.var p) (.var q)) :=
  ⟨inferInstance,
   Order.isUpwardDirectedAbove_bool_prod,
   Order.not_isUpwardLinear_bool_prod,
   fun φ ψ ↦ isUpwardDirectedAbove_kripkeValidOn_deMorgan
     Order.isUpwardDirectedAbove_bool_prod φ ψ,
   Order.not_kripkeValidOn_dummett_bool_prod hpq⟩

/-- Concrete `[Nontrivial]` separation witness 3: `Order.ForkPoset` is neither upward-directed
nor upward-linear, refuting both Jankov's weak excluded middle and Dummett's law. -/
private theorem witness_forkPoset_refutes_weakEM_and_dummett {P : Type u} {p q : P} (hpq : p ≠ q) :
    Nontrivial Order.ForkPoset ∧
      ¬ Order.IsUpwardDirectedAbove Order.ForkPoset ∧
      ¬ Order.IsUpwardLinear Order.ForkPoset ∧
      ¬ IntFormula.KripkeValidOn Order.ForkPoset (IntFormula.weakEM (.var p)) ∧
      ¬ IntFormula.KripkeValidOn Order.ForkPoset (IntFormula.dummett (.var p) (.var q)) := by
  have hnt : Nontrivial Order.ForkPoset :=
    ⟨⟨Order.ForkPoset.left, Order.ForkPoset.right, fun h ↦
      Order.ForkPoset.not_left_le_right h.le⟩⟩
  exact ⟨hnt,
    Order.ForkPoset.not_isUpwardDirectedAbove,
    Order.ForkPoset.not_isUpwardLinear,
    Order.ForkPoset.not_kripkeValidOn_weakEM p,
    Order.ForkPoset.not_kripkeValidOn_dummett hpq⟩

/-- Concrete `[Nontrivial]` separation witness 4: `Fin 3` is a nontrivial linear Kripke frame
validating Dummett's law, Jankov's law, and De Morgan's law, while failing excluded middle and
Peirce's law as a Heyting algebra. -/
private theorem witness_fin3_linear_heyting_separation {P : Type u} (p : P) :
    Nontrivial (Fin 3) ∧
      Order.IsUpwardLinear (Fin 3) ∧
      (∀ φ ψ : IntFormula P, IntFormula.KripkeValidOn (Fin 3) (IntFormula.dummett φ ψ)) ∧
      (∀ φ : IntFormula P, IntFormula.KripkeValidOn (Fin 3) (IntFormula.weakEM φ)) ∧
      (∀ a b : Fin 3, (a ⊓ b)ᶜ = aᶜ ⊔ bᶜ) ∧
      ¬ (∀ a : Fin 3, a ⊔ aᶜ = ⊤) ∧
      ¬ IntFormula.KripkeValidOn (Fin 3) (lemSchema (.var p)) := by
  refine ⟨inferInstance, Order.isUpwardLinear_of_linearOrder,
    fun φ ψ ↦ (linearOrder_kripkeValidOn_dummett_and_deMorgan φ ψ).1,
    fun φ ↦ (linearOrder_kripkeValidOn_dummett_and_deMorgan φ φ).2.1,
    by decide, ?_, ?_⟩
  · intro h
    have h1 := h 1
    exact absurd h1 (by decide)
  · intro hvalid
    have hsym := IntFormula.symm_of_kripkeValidOn_em p hvalid
    have h10 : (1 : Fin 3) ≤ 0 := hsym.symm 0 1 (by decide)
    exact absurd h10 (by decide)

end PaperLib.Logic.GlivenkoSmallObjectTopo

end
