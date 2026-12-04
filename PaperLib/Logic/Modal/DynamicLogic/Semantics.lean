module

public import PaperLib.Logic.Modal.DynamicLogic.Syntax
public import Mathlib.Basic.Rel

/-!
# Propositional Dynamic Logic: Kripke Semantics, Coincidence, and Substitution

This module develops the Kripke semantics of Propositional Dynamic Logic ($\mathrm{PDL}$) on top of
`PaperLib.PDL.Formula` and `PaperLib.PDL.Program` under standard Lean axioms:

- Kripke models (`PaperLib.PDL.KripkeSemantics`) on Mathlib's `SetRel` and `Set` carriers, universe
  lifting (`KripkeSemantics.ulift`), vocabulary comaps (`KripkeSemantics.comap`), substitution
  models (`KripkeSemantics.substModel`), and bounded morphisms (`PaperLib.PDL.IsPMorphism`).
- Mutual inductive truth `KripkeSemantics.Eval` ($\mathcal{M}, w \Vdash \varphi$) and program
  reachability `KripkeSemantics.Rel` ($w \xrightarrow{\alpha}_{\mathcal{M}} v$), plus sequential
  list reachability `KripkeSemantics.RelSeq` ($w \xrightarrow{\vec{\delta}}_{\mathcal{M}} v$).
- Semantic consequence (`PaperLib.PDL.SemEntails`), validity (`PaperLib.PDL.SemValid`),
  satisfiability (`PaperLib.PDL.Satisfiable`), and equivalence (`PaperLib.PDL.SemEquiv`).
- Vocabulary coincidence (`PaperLib.PDL.eval_eq_of_eq_on`), vocabulary comap
  (`PaperLib.PDL.eval_comap`), the Substitution Lemma (`PaperLib.PDL.substitutionLemma`), the
  Local Deduction Theorem (`PaperLib.PDL.deduction`), and the Step-to-Star induction rule
  (`PaperLib.PDL.stepToStar`).

## Main definitions

- `PaperLib.PDL.KripkeSemantics`, `PaperLib.PDL.KripkeSemantics.Eval`,
  `PaperLib.PDL.KripkeSemantics.Rel`, `PaperLib.PDL.KripkeSemantics.RelSeq`: Kripke models and
  relational semantics of PDL.
- `PaperLib.PDL.SemEntails`, `PaperLib.PDL.SemValid`, `PaperLib.PDL.Satisfiable`,
  `PaperLib.PDL.SemEquiv`: semantic consequence, validity, satisfiability, and equivalence.
- `PaperLib.PDL.IsPMorphism`, `PaperLib.PDL.KripkeSemantics.ulift`,
  `PaperLib.PDL.KripkeSemantics.comap`, `PaperLib.PDL.KripkeSemantics.substModel`: bounded
  morphisms and model transformations.

## Main results

- `PaperLib.PDL.IsPMorphism.eval_and_rel`, `PaperLib.PDL.IsPMorphism.eval_iff`,
  `PaperLib.PDL.eval_eq_of_eq_on`, `PaperLib.PDL.eval_comap`: bounded morphism invariance,
  coincidence, and vocabulary comap.
- `PaperLib.PDL.substitutionLemma`, `PaperLib.PDL.semValid_subst`, `PaperLib.PDL.deduction`,
  `PaperLib.PDL.stepToStar`: uniform substitution, deduction, and star induction.

## References

* M. J. Fischer and R. E. Ladner, *Propositional dynamic logic of regular programs*, Journal of
  Computer and System Sciences 18 (1979), 194–211, doi:10.1016/0022-0000(79)90046-1.
* S. Abramsky, D. M. Gabbay, and T. S. E. Maibaum (eds.), *Handbook of Logic in Computer Science,
  Vol. 3: Semantic Structures*, Oxford University Press (1994), ISBN 0-19-853762-X.
* D. Kozen, *A completeness theorem for Kleene algebras and the algebra of regular events*,
  Information and Computation 110 (1994), 366–390, doi:10.1006/inco.1994.1037.
* R. A. Bull, *Cut elimination for propositional dynamic logic without*, Zeitschrift für
  mathematische Logik und Grundlagen der Mathematik (Mathematical Logic Quarterly) 38 (1992),
  doi:10.1002/malq.19920380107.
-/

public section

namespace PaperLib.PDL

universe u v u' v' w w'

/-! ### Kripke Models, Formula Truth, and Program Relations -/

/-- A Kripke model $\mathcal{M} = (W, \{R_a \mid a \in \mathrm{Prog}\}, V)$ for PDL over
state type `State`, atomic propositions `Atom`, and atomic programs `Prog`. -/
@[ext]
structure KripkeSemantics (State : Type w) (Atom : Type u) (Prog : Type v) where
  /-- Accessibility relation $R_a \subseteq W \times W$ for each atomic program $a$. -/
  rel : Prog → SetRel State State
  /-- Valuation $V(p) \subseteq W$ for each atomic proposition $p$. -/
  val : Atom → Set State

mutual
  /-- Truth of a PDL formula $\varphi$ at state $s$ in a Kripke model $\mathcal{M}$. -/
  @[expose]
  def KripkeSemantics.Eval {State : Type w} {Atom : Type u} {Prog : Type v}
      (M : KripkeSemantics State Atom Prog) : State → Formula Atom Prog → Prop
    | _, .bot => False
    | s, .atom p => s ∈ M.val p
    | s, .neg φ => ¬ M.Eval s φ
    | s, .and φ ψ => M.Eval s φ ∧ M.Eval s ψ
    | s, .box α φ => ∀ t, M.Rel α s t → M.Eval t φ

  /-- Accessibility relation $R_\alpha \subseteq W \times W$ of a PDL program $\alpha$ in
  $\mathcal{M}$. -/
  @[expose]
  def KripkeSemantics.Rel {State : Type w} {Atom : Type u} {Prog : Type v}
      (M : KripkeSemantics State Atom Prog) : Program Atom Prog → State → State → Prop
    | .atom a, s, t => (s, t) ∈ M.rel a
    | .test τ, s, t => s = t ∧ M.Eval s τ
    | .choice α β, s, t => M.Rel α s t ∨ M.Rel β s t
    | .seq α β, s, t => ∃ u, M.Rel α s u ∧ M.Rel β u t
    | .star α, s, t => Relation.ReflTransGen (M.Rel α) s t
end

section BasicEval

variable {State : Type w} {Atom : Type u} {Prog : Type v} (M : KripkeSemantics State Atom Prog)

@[simp, grind =]
theorem eval_bot (s : State) : M.Eval s .bot ↔ False := Iff.rfl

@[simp, grind =]
theorem eval_atom (s : State) (p : Atom) : M.Eval s (.atom p) ↔ s ∈ M.val p := Iff.rfl

@[simp, grind =]
theorem eval_neg (s : State) (φ : Formula Atom Prog) : M.Eval s (.neg φ) ↔ ¬ M.Eval s φ :=
  Iff.rfl

@[simp, grind =]
theorem eval_and (s : State) (φ ψ : Formula Atom Prog) :
    M.Eval s (.and φ ψ) ↔ M.Eval s φ ∧ M.Eval s ψ := Iff.rfl

@[simp, grind =]
theorem eval_box (s : State) (α : Program Atom Prog) (φ : Formula Atom Prog) :
    M.Eval s (.box α φ) ↔ ∀ t, M.Rel α s t → M.Eval t φ := Iff.rfl

@[simp, grind =]
theorem rel_atom (a : Prog) (s t : State) : M.Rel (.atom a) s t ↔ (s, t) ∈ M.rel a := Iff.rfl

@[simp, grind =]
theorem rel_test (τ : Formula Atom Prog) (s t : State) :
    M.Rel (.test τ) s t ↔ s = t ∧ M.Eval s τ := Iff.rfl

@[simp, grind =]
theorem rel_choice (α β : Program Atom Prog) (s t : State) :
    M.Rel (.choice α β) s t ↔ M.Rel α s t ∨ M.Rel β s t := Iff.rfl

@[simp, grind =]
theorem rel_seq (α β : Program Atom Prog) (s t : State) :
    M.Rel (.seq α β) s t ↔ ∃ u, M.Rel α s u ∧ M.Rel β u t := Iff.rfl

@[simp, grind =]
theorem rel_star (α : Program Atom Prog) (s t : State) :
    M.Rel (.star α) s t ↔ Relation.ReflTransGen (M.Rel α) s t := Iff.rfl

@[simp, grind =]
theorem eval_top (s : State) : M.Eval s Formula.top ↔ True := by
  rw [Formula.top_def, eval_neg, eval_bot]
  exact not_false_iff

@[simp, grind =]
theorem eval_or (s : State) (φ ψ : Formula Atom Prog) :
    M.Eval s (φ.or ψ) ↔ M.Eval s φ ∨ M.Eval s ψ := by
  rw [Formula.or_def, eval_neg, eval_and, eval_neg, eval_neg]
  tauto

@[simp, grind =]
theorem eval_imp (s : State) (φ ψ : Formula Atom Prog) :
    M.Eval s (φ.imp ψ) ↔ (M.Eval s φ → M.Eval s ψ) := by
  rw [Formula.imp_def, eval_neg, eval_and, eval_neg]
  tauto

@[simp, grind =]
theorem eval_iff (s : State) (φ ψ : Formula Atom Prog) :
    M.Eval s (φ.iff ψ) ↔ (M.Eval s φ ↔ M.Eval s ψ) := by
  rw [Formula.iff_def, eval_and, eval_imp, eval_imp]
  tauto

@[simp, grind =]
theorem eval_dia (s : State) (α : Program Atom Prog) (φ : Formula Atom Prog) :
    M.Eval s (Formula.dia α φ) ↔ ∃ t, M.Rel α s t ∧ M.Eval t φ := by
  rw [Formula.dia_def, eval_neg, eval_box]
  push Not
  simp only [eval_neg, not_not]

@[simp, grind =]
theorem eval_singleNeg (s : State) (φ : Formula Atom Prog) :
    M.Eval s φ.singleNeg ↔ ¬ M.Eval s φ := by
  cases φ with
  | neg ψ => rw [Formula.singleNeg_neg, eval_neg, not_not]
  | bot | atom _ | and _ _ | box _ _ => rfl

@[simp, grind =]
theorem eval_conjList (s : State) (l : List (Formula Atom Prog)) :
    M.Eval s (Formula.conjList l) ↔ ∀ φ ∈ l, M.Eval s φ := by
  induction l with
  | nil => simp
  | cons φ l ih =>
    rw [Formula.conjList_cons, eval_and, ih, List.forall_mem_cons]

@[simp, grind =]
theorem eval_disjList (s : State) (l : List (Formula Atom Prog)) :
    M.Eval s (Formula.disjList l) ↔ ∃ φ ∈ l, M.Eval s φ := by
  induction l with
  | nil => simp
  | cons φ l ih =>
    rw [Formula.disjList_cons, eval_or, ih]
    simp

@[simp, grind =]
theorem eval_conjFinset (s : State) (Γ : Finset (Formula Atom Prog)) :
    M.Eval s (Formula.conjFinset Γ) ↔ ∀ φ ∈ Γ, M.Eval s φ := by
  rw [Formula.conjFinset_def, eval_conjList]
  simp

@[simp, grind =]
theorem eval_disjFinset (s : State) (Γ : Finset (Formula Atom Prog)) :
    M.Eval s (Formula.disjFinset Γ) ↔ ∃ φ ∈ Γ, M.Eval s φ := by
  rw [Formula.disjFinset_def, eval_disjList]
  simp

/-- Sequential relational semantics $R_{\vec{\delta}}$ of a finite list of programs. -/
@[expose] def KripkeSemantics.RelSeq {State : Type w} {Atom : Type u} {Prog : Type v}
    (M : KripkeSemantics State Atom Prog) : List (Program Atom Prog) → State → State → Prop
  | [], s, t => s = t
  | α :: δs, s, t => ∃ u, M.Rel α s u ∧ M.RelSeq δs u t

@[simp, grind =]
theorem relSeq_nil (s t : State) : M.RelSeq [] s t ↔ s = t := Iff.rfl

@[simp, grind =]
theorem relSeq_cons (α : Program Atom Prog) (δs : List (Program Atom Prog)) (s t : State) :
    M.RelSeq (α :: δs) s t ↔ ∃ u, M.Rel α s u ∧ M.RelSeq δs u t := Iff.rfl

theorem relSeq_singleton (α : Program Atom Prog) (s t : State) :
    M.RelSeq [α] s t ↔ M.Rel α s t := by
  simp

/-- Relational composition law for `KripkeSemantics.RelSeq` under list concatenation. -/
@[simp, grind =]
theorem relSeq_append (δs₁ δs₂ : List (Program Atom Prog)) (s t : State) :
    M.RelSeq (δs₁ ++ δs₂) s t ↔ ∃ u, M.RelSeq δs₁ s u ∧ M.RelSeq δs₂ u t := by
  induction δs₁ generalizing s with
  | nil => simp
  | cons α δs₁ ih =>
    simp only [List.cons_append, relSeq_cons, ih]
    constructor
    · rintro ⟨u, hα, v, h1, h2⟩
      exact ⟨v, ⟨u, hα, h1⟩, h2⟩
    · rintro ⟨v, ⟨u, hα, h1⟩, h2⟩
      exact ⟨u, hα, v, h1, h2⟩

/-- Semantic characterization of iterated box prefixes `Formula.boxes`. -/
@[simp, grind =]
theorem eval_boxes (s : State) (δs : List (Program Atom Prog)) (φ : Formula Atom Prog) :
    M.Eval s (Formula.boxes δs φ) ↔ ∀ t, M.RelSeq δs s t → M.Eval t φ := by
  induction δs generalizing s with
  | nil => simp
  | cons α δs ih =>
    simp only [Formula.boxes_cons, eval_box, relSeq_cons, ih]
    constructor
    · rintro h t ⟨u, hα, hδ⟩
      exact h u hα t hδ
    · intro h u hα t hδ
      exact h t ⟨u, hα, hδ⟩

/-- Satisfaction of a set $X$ of formulas at state $s$ in $\mathcal{M}$. -/
@[expose] def KripkeSemantics.SatSet (s : State) (X : Set (Formula Atom Prog)) : Prop :=
  ∀ φ ∈ X, M.Eval s φ

/-- Satisfaction of a finite sequent $\Gamma$ at state $s$ in $\mathcal{M}$. -/
@[expose] def KripkeSemantics.SatFinset (s : State) (Γ : Finset (Formula Atom Prog)) : Prop :=
  ∀ φ ∈ Γ, M.Eval s φ

@[simp, grind =]
theorem satSet_coe (s : State) (Γ : Finset (Formula Atom Prog)) :
    M.SatSet s (Γ : Set (Formula Atom Prog)) ↔ M.SatFinset s Γ := Iff.rfl

@[simp, grind =]
theorem satFinset_empty (s : State) : M.SatFinset s ∅ ↔ True := by
  simp [KripkeSemantics.SatFinset]

@[simp, grind =]
theorem satFinset_insert [DecidableEq Atom] [DecidableEq Prog]
    (s : State) (φ : Formula Atom Prog) (Γ : Finset (Formula Atom Prog)) :
    M.SatFinset s (insert φ Γ) ↔ M.Eval s φ ∧ M.SatFinset s Γ := by
  simp [KripkeSemantics.SatFinset]

@[simp, grind =]
theorem satFinset_union [DecidableEq Atom] [DecidableEq Prog]
    (s : State) (Γ Δ : Finset (Formula Atom Prog)) :
    M.SatFinset s (Γ ∪ Δ) ↔ M.SatFinset s Γ ∧ M.SatFinset s Δ := by
  simp [KripkeSemantics.SatFinset, or_imp, forall_and]

theorem satFinset_iff_eval_conjFinset (s : State) (Γ : Finset (Formula Atom Prog)) :
    M.SatFinset s Γ ↔ M.Eval s (Formula.conjFinset Γ) := by
  simp [KripkeSemantics.SatFinset]

end BasicEval

/-! ### Semantic Consequence, Validity, Satisfiability, and Equivalence -/

section Entailment

variable {Atom : Type u} {Prog : Type v}

/-- Local semantic consequence $X \models \varphi$ over Kripke models with state universe `w`. -/
@[expose] def SemEntailsIn (X : Set (Formula Atom Prog)) (φ : Formula Atom Prog) : Prop :=
  ∀ {State : Type w} (M : KripkeSemantics State Atom Prog) (s : State), M.SatSet s X → M.Eval s φ

/-- Local semantic consequence $X \models \varphi$ at the canonical universe `max u v`. -/
abbrev SemEntails (X : Set (Formula Atom Prog)) (φ : Formula Atom Prog) : Prop :=
  SemEntailsIn.{u, v, max u v} X φ

/-- Semantic validity $\models \varphi$ over Kripke models with state universe `w`. -/
@[expose] def SemValidIn (φ : Formula Atom Prog) : Prop :=
  ∀ {State : Type w} (M : KripkeSemantics State Atom Prog) (s : State), M.Eval s φ

/-- Semantic validity $\models \varphi$ at the canonical universe `max u v`. -/
abbrev SemValid (φ : Formula Atom Prog) : Prop :=
  SemValidIn.{u, v, max u v} φ

/-- Satisfiability of a set $X$ of formulas in some Kripke model with state universe `w`. -/
@[expose] def SatisfiableIn (X : Set (Formula Atom Prog)) : Prop :=
  ∃ (State : Type w) (M : KripkeSemantics State Atom Prog) (s : State), M.SatSet s X

/-- Satisfiability of a set $X$ of formulas at the canonical universe `max u v`. -/
abbrev Satisfiable (X : Set (Formula Atom Prog)) : Prop :=
  SatisfiableIn.{u, v, max u v} X

/-- Semantic equivalence $\varphi \equiv \psi$ over Kripke models with state universe `w`. -/
@[expose] def SemEquivIn (φ ψ : Formula Atom Prog) : Prop :=
  ∀ {State : Type w} (M : KripkeSemantics State Atom Prog) (s : State), M.Eval s φ ↔ M.Eval s ψ

/-- Semantic equivalence $\varphi \equiv \psi$ at the canonical universe `max u v`. -/
abbrev SemEquiv (φ ψ : Formula Atom Prog) : Prop :=
  SemEquivIn.{u, v, max u v} φ ψ

/-- Local Deduction Theorem: $X \cup \{\psi\} \models \varphi$ iff $X \models \psi \to \varphi$.
-/
theorem deductionIn (X : Set (Formula Atom Prog)) (ψ φ : Formula Atom Prog) :
    SemEntailsIn.{u, v, w} (insert ψ X) φ ↔ SemEntailsIn.{u, v, w} X (ψ.imp φ) := by
  constructor
  · intro h State M s hs
    rw [eval_imp]
    intro hψ
    exact h M s fun χ hχ ↦ by
      rcases Set.mem_insert_iff.mp hχ with rfl | hχ
      · exact hψ
      · exact hs χ hχ
  · intro h State M s hs
    exact (eval_imp M s ψ φ).mp (h M s fun χ hχ ↦ hs χ (Set.mem_insert_of_mem ψ hχ))
      (hs ψ (Set.mem_insert ψ X))

/-- Local Deduction Theorem at the canonical universe `max u v`. -/
theorem deduction (X : Set (Formula Atom Prog)) (ψ φ : Formula Atom Prog) :
    SemEntails (insert ψ X) φ ↔ SemEntails X (ψ.imp φ) :=
  deductionIn.{u, v, max u v} X ψ φ

/-- Semantic consequence from empty assumptions is equivalent to semantic validity. -/
theorem semEntails_empty_iff_semValid (φ : Formula Atom Prog) :
    SemEntails (∅ : Set (Formula Atom Prog)) φ ↔ SemValid φ := by
  constructor
  · intro h State M s
    exact h M s fun _ hmem ↦ False.elim hmem
  · intro h State M s _
    exact h M s

/-- Validity of $\varphi \to \psi$ is equivalent to unsatisfiability of $\{\varphi, \neg\psi\}$. -/
theorem semValid_imp_iff_not_satisfiable (φ ψ : Formula Atom Prog) :
    SemValid (φ.imp ψ) ↔ ¬ Satisfiable ({φ, Formula.neg ψ} : Set (Formula Atom Prog)) := by
  constructor
  · rintro h ⟨State, M, s, hs⟩
    have hφ : M.Eval s φ := hs φ (Set.mem_insert φ _)
    have hnψ : M.Eval s (.neg ψ) := hs (.neg ψ) (Set.mem_insert_of_mem φ (Set.mem_singleton _))
    exact hnψ ((eval_imp M s φ ψ).mp (h M s) hφ)
  · intro h State M s
    rw [eval_imp]
    intro hφ
    by_contra hnψ
    refine h ⟨State, M, s, fun χ hχ ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hχ with rfl | hχ
    · exact hφ
    · rw [Set.mem_singleton_iff.mp hχ]
      exact hnψ

/-- A finite sequent $\Gamma$ is unsatisfiable iff its conjunction implies $\bot$. -/
theorem not_satisfiable_finset_iff (Γ : Finset (Formula Atom Prog)) :
    ¬ Satisfiable (Γ : Set (Formula Atom Prog)) ↔
      SemValid ((Formula.conjFinset Γ).imp .bot) := by
  constructor
  · intro h State M s
    rw [eval_imp, eval_bot]
    intro hΓ
    exact h ⟨State, M, s, (satSet_coe M s Γ).mpr ((satFinset_iff_eval_conjFinset M s Γ).mpr hΓ)⟩
  · rintro h ⟨State, M, s, hs⟩
    have hbot : M.Eval s ((Formula.conjFinset Γ).imp .bot) := h M s
    rw [eval_imp, eval_bot] at hbot
    exact hbot ((satFinset_iff_eval_conjFinset M s Γ).mp ((satSet_coe M s Γ).mp hs))

/-- Semantic equivalence is reflexive. -/
theorem semEquiv_refl (φ : Formula Atom Prog) : SemEquiv φ φ :=
  fun _ _ ↦ Iff.rfl

/-- Semantic equivalence is symmetric. -/
theorem semEquiv_symm {φ ψ : Formula Atom Prog} (h : SemEquiv φ ψ) : SemEquiv ψ φ :=
  fun M s ↦ (h M s).symm

/-- Semantic equivalence is transitive. -/
theorem semEquiv_trans {φ ψ χ : Formula Atom Prog}
    (h₁ : SemEquiv φ ψ) (h₂ : SemEquiv ψ χ) : SemEquiv φ χ :=
  fun M s ↦ (h₁ M s).trans (h₂ M s)

/-- Step-to-Star induction rule: if $\varphi \models \psi \land [\alpha]\varphi$ everywhere, then
$\varphi \models [\alpha^\ast]\psi$. -/
theorem stepToStarIn (φ ψ : Formula Atom Prog) (α : Program Atom Prog)
    (h : SemEntailsIn.{u, v, w} {φ} (ψ.and (.box α φ))) :
    SemEntailsIn.{u, v, w} {φ} (.box (.star α) ψ) := by
  intro State M s hs t hstar
  have hsφ : M.Eval s φ := hs φ (Set.mem_singleton φ)
  have hinv : ∀ u v, M.Rel α u v → M.Eval u φ → M.Eval v φ := fun u v huv huφ ↦
    (h M u fun χ hχ ↦ (Set.mem_singleton_iff.mp hχ) ▸ huφ).2 v huv
  have htφ : M.Eval t φ := by
    induction hstar with
    | refl => exact hsφ
    | @tail b c _ hbc ih => exact hinv b c hbc ih
  exact (h M t fun χ hχ ↦ (Set.mem_singleton_iff.mp hχ) ▸ htφ).1

/-- Step-to-Star induction rule at the canonical universe `max u v`. -/
theorem stepToStar (φ ψ : Formula Atom Prog) (α : Program Atom Prog)
    (h : SemEntails {φ} (ψ.and (.box α φ))) :
    SemEntails {φ} (.box (.star α) ψ) :=
  @stepToStarIn Atom Prog φ ψ α h

end Entailment

/-! ### Bounded Morphisms, Universe Lifting, Coincidence, and Substitution -/

section ModelTransformations

variable {State : Type w} {State' : Type w'} {Atom : Type u} {Prog : Type v}
  {Atom' : Type u'} {Prog' : Type v'}

/-- Lift a Kripke model along `ULift.{w'}` on states. -/
@[expose] def KripkeSemantics.ulift (M : KripkeSemantics State Atom Prog) :
    KripkeSemantics (ULift.{w'} State) Atom Prog where
  rel a := {q | (q.1.down, q.2.down) ∈ M.rel a}
  val p := {x | x.down ∈ M.val p}

@[simp]
theorem mem_rel_ulift (M : KripkeSemantics State Atom Prog) (a : Prog) (x y : ULift.{w'} State) :
    (x, y) ∈ (M.ulift : KripkeSemantics (ULift.{w'} State) Atom Prog).rel a ↔
      (x.down, y.down) ∈ M.rel a := Iff.rfl

@[simp]
theorem mem_val_ulift (M : KripkeSemantics State Atom Prog) (p : Atom) (x : ULift.{w'} State) :
    x ∈ (M.ulift : KripkeSemantics (ULift.{w'} State) Atom Prog).val p ↔
      x.down ∈ M.val p := Iff.rfl

/-- Bounded morphism (p-morphism) predicate between Kripke models. -/
structure IsPMorphism (M₁ : KripkeSemantics State Atom Prog) (M₂ : KripkeSemantics State' Atom Prog)
    (f : State → State') : Prop where
  /-- Atomic valuation invariance along `f`. -/
  val_iff : ∀ p s, s ∈ M₁.val p ↔ f s ∈ M₂.val p
  /-- Forward condition (forth) for atomic program relations. -/
  forth : ∀ a s t, (s, t) ∈ M₁.rel a → (f s, f t) ∈ M₂.rel a
  /-- Backward condition (back) for atomic program relations. -/
  back : ∀ a s t', (f s, t') ∈ M₂.rel a → ∃ t, (s, t) ∈ M₁.rel a ∧ f t = t'

/-- Bounded morphisms preserve all PDL formulas and satisfy forth/back for all complex programs.
-/
theorem IsPMorphism.eval_and_rel {M₁ : KripkeSemantics State Atom Prog}
    {M₂ : KripkeSemantics State' Atom Prog} {f : State → State'} (hf : IsPMorphism M₁ M₂ f) :
    (∀ φ : Formula Atom Prog, ∀ s, M₁.Eval s φ ↔ M₂.Eval (f s) φ) ∧
    (∀ α : Program Atom Prog,
      (∀ s t, M₁.Rel α s t → M₂.Rel α (f s) (f t)) ∧
      (∀ s t', M₂.Rel α (f s) t' → ∃ t, M₁.Rel α s t ∧ f t = t')) := by
  refine mutual_rec
    (motive_1 := fun φ ↦ ∀ s, M₁.Eval s φ ↔ M₂.Eval (f s) φ)
    (motive_2 := fun α ↦
      (∀ s t, M₁.Rel α s t → M₂.Rel α (f s) (f t)) ∧
      (∀ s t', M₂.Rel α (f s) t' → ∃ t, M₁.Rel α s t ∧ f t = t'))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s; rfl
  · intro p s; exact hf.val_iff p s
  · intro φ ih s; simp [ih s]
  · intro φ ψ ih₁ ih₂ s; simp [ih₁ s, ih₂ s]
  · intro α φ ihα ihφ s
    refine ⟨fun h t' ht' ↦ ?_, fun h t ht ↦ ?_⟩
    · rcases ihα.2 s t' ht' with ⟨t, hst, rfl⟩
      exact (ihφ t).mp (h t hst)
    · exact (ihφ t).mpr (h (f t) (ihα.1 s t ht))
  · intro a
    exact ⟨hf.forth a, hf.back a⟩
  · intro τ ih
    refine ⟨?_, ?_⟩
    · rintro s t ⟨rfl, hτ⟩
      exact ⟨rfl, (ih s).mp hτ⟩
    · rintro s t' ⟨hEq, hτ⟩
      subst hEq
      exact ⟨s, ⟨rfl, (ih s).mpr hτ⟩, rfl⟩
  · intro α β ihα ihβ
    refine ⟨?_, ?_⟩
    · rintro s t (h | h)
      · exact Or.inl (ihα.1 s t h)
      · exact Or.inr (ihβ.1 s t h)
    · rintro s t' (h | h)
      · rcases ihα.2 s t' h with ⟨t, hst, rfl⟩
        exact ⟨t, Or.inl hst, rfl⟩
      · rcases ihβ.2 s t' h with ⟨t, hst, rfl⟩
        exact ⟨t, Or.inr hst, rfl⟩
  · intro α β ihα ihβ
    refine ⟨?_, ?_⟩
    · rintro s t ⟨u, hsu, hut⟩
      exact ⟨f u, ihα.1 s u hsu, ihβ.1 u t hut⟩
    · rintro s t' ⟨u', hsu', hu't'⟩
      rcases ihα.2 s u' hsu' with ⟨u, hsu, rfl⟩
      rcases ihβ.2 u t' hu't' with ⟨t, hut, rfl⟩
      exact ⟨t, ⟨u, hsu, hut⟩, rfl⟩
  · intro α ihα
    refine ⟨?_, ?_⟩
    · intro s t hst
      induction hst with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih => exact ih.tail (ihα.1 b c hbc)
    · intro s t' hst'
      generalize hfs : f s = s' at hst'
      induction hst' generalizing s with
      | refl => exact ⟨s, Relation.ReflTransGen.refl, hfs⟩
      | @tail b' c' _ hbc' ih =>
        rcases ih s hfs with ⟨b, hsb, rfl⟩
        rcases ihα.2 b c' hbc' with ⟨c, hbc, rfl⟩
        exact ⟨c, hsb.tail hbc, rfl⟩

/-- Bounded morphisms preserve formula truth. -/
theorem IsPMorphism.eval_iff {M₁ : KripkeSemantics State Atom Prog}
    {M₂ : KripkeSemantics State' Atom Prog} {f : State → State'} (hf : IsPMorphism M₁ M₂ f)
    (s : State) (φ : Formula Atom Prog) : M₁.Eval s φ ↔ M₂.Eval (f s) φ :=
  hf.eval_and_rel.1 φ s

/-- `ULift.down` is a bounded morphism from `M.ulift` to `M`. -/
theorem isPMorphism_ulift_down (M : KripkeSemantics State Atom Prog) :
    IsPMorphism (M.ulift : KripkeSemantics (ULift.{w'} State) Atom Prog) M ULift.down :=
  ⟨fun _ _ ↦ Iff.rfl, fun _ _ _ h ↦ h, fun _ _ t' h ↦ ⟨⟨t'⟩, h, rfl⟩⟩

/-- Universe lifting preserves formula truth. -/
@[simp]
theorem eval_ulift (M : KripkeSemantics State Atom Prog) (s : State) (φ : Formula Atom Prog) :
    (M.ulift : KripkeSemantics (ULift.{w'} State) Atom Prog).Eval ⟨s⟩ φ ↔ M.Eval s φ :=
  (isPMorphism_ulift_down M).eval_iff ⟨s⟩ φ

/-- Lifting a satisfiable set from universe `w` to `max w w'`. -/
theorem satisfiableIn_ulift {X : Set (Formula Atom Prog)}
    (h : SatisfiableIn.{u, v, w} X) : SatisfiableIn.{u, v, max w w'} X := by
  rcases h with ⟨State, M, s, hs⟩
  exact ⟨ULift.{w'} State, (M.ulift : KripkeSemantics (ULift.{w'} State) Atom Prog), ⟨s⟩,
    fun φ hφ ↦ (eval_ulift M s φ).mpr (hs φ hφ)⟩

/-- Coincidence Lemma: if two Kripke models over the same state space agree on all atoms in
`φ.atomVoc` and all atomic programs in `φ.progVoc`, they agree on `Eval s φ` for every state `s`.
-/
theorem eval_eq_of_eq_on [DecidableEq Atom] [DecidableEq Prog]
    {M₁ M₂ : KripkeSemantics State Atom Prog} :
    (∀ φ : Formula Atom Prog,
      (∀ p ∈ φ.atomVoc, ∀ s, s ∈ M₁.val p ↔ s ∈ M₂.val p) →
      (∀ a ∈ φ.progVoc, ∀ s t, (s, t) ∈ M₁.rel a ↔ (s, t) ∈ M₂.rel a) →
      ∀ s, M₁.Eval s φ ↔ M₂.Eval s φ) ∧
    (∀ α : Program Atom Prog,
      (∀ p ∈ α.atomVoc, ∀ s, s ∈ M₁.val p ↔ s ∈ M₂.val p) →
      (∀ a ∈ α.progVoc, ∀ s t, (s, t) ∈ M₁.rel a ↔ (s, t) ∈ M₂.rel a) →
      ∀ s t, M₁.Rel α s t ↔ M₂.Rel α s t) := by
  refine mutual_rec
    (motive_1 := fun φ ↦
      (∀ p ∈ φ.atomVoc, ∀ s, s ∈ M₁.val p ↔ s ∈ M₂.val p) →
      (∀ a ∈ φ.progVoc, ∀ s t, (s, t) ∈ M₁.rel a ↔ (s, t) ∈ M₂.rel a) →
      ∀ s, M₁.Eval s φ ↔ M₂.Eval s φ)
    (motive_2 := fun α ↦
      (∀ p ∈ α.atomVoc, ∀ s, s ∈ M₁.val p ↔ s ∈ M₂.val p) →
      (∀ a ∈ α.progVoc, ∀ s t, (s, t) ∈ M₁.rel a ↔ (s, t) ∈ M₂.rel a) →
      ∀ s t, M₁.Rel α s t ↔ M₂.Rel α s t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _; rfl
  · intro p hp _ s; exact hp p (Finset.mem_singleton_self p) s
  · intro φ ih hp ha s; simp [ih hp ha s]
  · intro φ ψ ih₁ ih₂ hp ha s
    simp only [Formula.atomVoc_and, Formula.progVoc_and, Finset.mem_union] at hp ha
    simp [ih₁ (fun p h ↦ hp p (Or.inl h)) (fun a h ↦ ha a (Or.inl h)) s,
      ih₂ (fun p h ↦ hp p (Or.inr h)) (fun a h ↦ ha a (Or.inr h)) s]
  · intro α φ ih₁ ih₂ hp ha s
    simp only [Formula.atomVoc_box, Formula.progVoc_box, Finset.mem_union] at hp ha
    have hα := ih₁ (fun p h ↦ hp p (Or.inl h)) (fun a h ↦ ha a (Or.inl h))
    have hφ := ih₂ (fun p h ↦ hp p (Or.inr h)) (fun a h ↦ ha a (Or.inr h))
    simp only [eval_box]
    exact forall_congr' fun t ↦ imp_congr (hα s t) (hφ t)
  · intro a _ ha s t; exact ha a (Finset.mem_singleton_self a) s t
  · intro τ ih hp ha s t
    simp only [rel_test]
    exact and_congr_right fun _ ↦ ih hp ha s
  · intro α β ih₁ ih₂ hp ha s t
    simp only [Program.atomVoc_choice, Program.progVoc_choice, Finset.mem_union] at hp ha
    simp [ih₁ (fun p h ↦ hp p (Or.inl h)) (fun a h ↦ ha a (Or.inl h)) s t,
      ih₂ (fun p h ↦ hp p (Or.inr h)) (fun a h ↦ ha a (Or.inr h)) s t]
  · intro α β ih₁ ih₂ hp ha s t
    simp only [Program.atomVoc_seq, Program.progVoc_seq, Finset.mem_union] at hp ha
    have hα := ih₁ (fun p h ↦ hp p (Or.inl h)) (fun a h ↦ ha a (Or.inl h))
    have hβ := ih₂ (fun p h ↦ hp p (Or.inr h)) (fun a h ↦ ha a (Or.inr h))
    simp only [rel_seq]
    exact exists_congr fun u ↦ and_congr (hα s u) (hβ u t)
  · intro α ih hp ha s t
    have hα := ih hp ha
    simp only [rel_star]
    constructor
    · intro hst
      induction hst with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ihbc => exact ihbc.tail ((hα b c).mp hbc)
    · intro hst
      induction hst with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ihbc => exact ihbc.tail ((hα b c).mpr hbc)

/-- Vocabulary comap of a Kripke model along atom/program maps `f` and `g`. -/
@[expose] def KripkeSemantics.comap (M : KripkeSemantics State Atom' Prog') (f : Atom → Atom')
    (g : Prog → Prog') : KripkeSemantics State Atom Prog where
  rel a := M.rel (g a)
  val p := M.val (f p)

@[simp]
theorem rel_comap (M : KripkeSemantics State Atom' Prog') (f : Atom → Atom') (g : Prog → Prog')
    (a : Prog) : (M.comap f g).rel a = M.rel (g a) := rfl

@[simp]
theorem val_comap (M : KripkeSemantics State Atom' Prog') (f : Atom → Atom') (g : Prog → Prog')
    (p : Atom) : (M.comap f g).val p = M.val (f p) := rfl

/-- Semantic truth commutes with `Formula.map` and `KripkeSemantics.comap`. -/
theorem eval_and_rel_comap (M : KripkeSemantics State Atom' Prog') (f : Atom → Atom')
    (g : Prog → Prog') :
    (∀ φ : Formula Atom Prog, ∀ s, (M.comap f g).Eval s φ ↔ M.Eval s (φ.map f g)) ∧
    (∀ α : Program Atom Prog, ∀ s t, (M.comap f g).Rel α s t ↔ M.Rel (α.map f g) s t) := by
  refine mutual_rec
    (motive_1 := fun φ ↦ ∀ s, (M.comap f g).Eval s φ ↔ M.Eval s (φ.map f g))
    (motive_2 := fun α ↦ ∀ s t, (M.comap f g).Rel α s t ↔ M.Rel (α.map f g) s t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; rfl
  · intro _ _; rfl
  · intro φ ih s; simp [Formula.map, ih s]
  · intro φ ψ ih₁ ih₂ s; simp [Formula.map, ih₁ s, ih₂ s]
  · intro α φ ih₁ ih₂ s
    simp only [Formula.map, eval_box]
    exact forall_congr' fun t ↦ imp_congr (ih₁ s t) (ih₂ t)
  · intro _ _ _; rfl
  · intro τ ih s t
    simp only [Program.map, rel_test]
    exact and_congr_right fun _ ↦ ih s
  · intro α β ih₁ ih₂ s t; simp [Program.map, ih₁ s t, ih₂ s t]
  · intro α β ih₁ ih₂ s t
    simp only [Program.map, rel_seq]
    exact exists_congr fun u ↦ and_congr (ih₁ s u) (ih₂ u t)
  · intro α ih s t
    simp only [Program.map, rel_star]
    constructor
    · intro hst
      induction hst with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ihbc => exact ihbc.tail ((ih b c).mp hbc)
    · intro hst
      induction hst with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ihbc => exact ihbc.tail ((ih b c).mpr hbc)

/-- Truth of `φ.map f g` in `M` coincides with truth of `φ` in `M.comap f g`. -/
@[simp]
theorem eval_comap (M : KripkeSemantics State Atom' Prog') (f : Atom → Atom') (g : Prog → Prog')
    (s : State) (φ : Formula Atom Prog) :
    M.Eval s (φ.map f g) ↔ (M.comap f g).Eval s φ :=
  ((eval_and_rel_comap M f g).1 φ s).symm

/-- Model `M^σ` induced by a substitution `σ : Atom → Formula Atom' Prog`. -/
@[expose] def KripkeSemantics.substModel (M : KripkeSemantics State Atom' Prog)
    (σ : Atom → Formula Atom' Prog) : KripkeSemantics State Atom Prog where
  rel := M.rel
  val p := {s | M.Eval s (σ p)}

@[simp]
theorem rel_substModel (M : KripkeSemantics State Atom' Prog) (σ : Atom → Formula Atom' Prog)
    (a : Prog) : (M.substModel σ).rel a = M.rel a := rfl

@[simp]
theorem mem_val_substModel (M : KripkeSemantics State Atom' Prog) (σ : Atom → Formula Atom' Prog)
    (p : Atom) (s : State) : s ∈ (M.substModel σ).val p ↔ M.Eval s (σ p) := Iff.rfl

/-- Mutual Substitution Lemma for PDL formulas and programs. -/
theorem eval_and_rel_subst (M : KripkeSemantics State Atom' Prog) (σ : Atom → Formula Atom' Prog) :
    (∀ φ : Formula Atom Prog, ∀ s, M.Eval s (φ.subst σ) ↔ (M.substModel σ).Eval s φ) ∧
    (∀ α : Program Atom Prog, ∀ s t, M.Rel (α.subst σ) s t ↔ (M.substModel σ).Rel α s t) := by
  refine mutual_rec
    (motive_1 := fun φ ↦ ∀ s, M.Eval s (φ.subst σ) ↔ (M.substModel σ).Eval s φ)
    (motive_2 := fun α ↦ ∀ s t, M.Rel (α.subst σ) s t ↔ (M.substModel σ).Rel α s t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; rfl
  · intro _ _; rfl
  · intro φ ih s; simp [Formula.subst, ih s]
  · intro φ ψ ih₁ ih₂ s; simp [Formula.subst, ih₁ s, ih₂ s]
  · intro α φ ih₁ ih₂ s
    simp only [Formula.subst, eval_box]
    exact forall_congr' fun t ↦ imp_congr (ih₁ s t) (ih₂ t)
  · intro _ _ _; rfl
  · intro τ ih s t
    simp only [Program.subst, rel_test]
    exact and_congr_right fun _ ↦ ih s
  · intro α β ih₁ ih₂ s t; simp [Program.subst, ih₁ s t, ih₂ s t]
  · intro α β ih₁ ih₂ s t
    simp only [Program.subst, rel_seq]
    exact exists_congr fun u ↦ and_congr (ih₁ s u) (ih₂ u t)
  · intro α ih s t
    simp only [Program.subst, rel_star]
    constructor
    · intro hst
      induction hst with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ihbc => exact ihbc.tail ((ih b c).mp hbc)
    · intro hst
      induction hst with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ihbc => exact ihbc.tail ((ih b c).mpr hbc)

/-- Substitution Lemma: $\mathcal{M}, s \Vdash \varphi\langle\sigma\rangle \iff
\mathcal{M}^\sigma, s \Vdash \varphi$. -/
theorem substitutionLemma (M : KripkeSemantics State Atom' Prog) (σ : Atom → Formula Atom' Prog)
    (s : State) (φ : Formula Atom Prog) :
    M.Eval s (φ.subst σ) ↔ (M.substModel σ).Eval s φ :=
  (eval_and_rel_subst M σ).1 φ s

/-- Uniform substitution preserves semantic validity. -/
theorem semValid_subst {φ : Formula Atom Prog} (hφ : SemValid φ)
    (σ : Atom → Formula Atom Prog) : SemValid (φ.subst σ) :=
  fun M s ↦ (substitutionLemma M σ s φ).mpr (hφ (M.substModel σ) s)

end ModelTransformations

end PaperLib.PDL
