module

public import PaperLib.Logic.ManyValued.ThreeValued.Consequence
public import PaperLib.Logic.ManyValued.ThreeValued.Formula
public import PaperLib.Order.Lattice.BelnapBilattice

/-!
# Belnap–Dunn Four-Valued Logic and First-Degree Entailment

This module formalizes Belnap–Dunn four-valued paraconsistent logic ($\mathsf{BD}$ / First-Degree
Entailment) over `PaperLib.ThreeValuedLogic.PropositionalFormula V`
(`PaperLib.Logic.ManyValued.ThreeValued`, `PaperLib.Logic.ManyValued.ThreeValued.Formula`) and
`BelnapFour` (`PaperLib.Order.Lattice.BelnapBilattice`) for arbitrary universe-polymorphic variable
and world types:

1. **Four-valued algebraic semantics (`PaperLib.BelnapDunnLogic.evalFour`,
   `PaperLib.BelnapDunnLogic.AlgEntails`)**:
   - Evaluation `evalFour` on `BelnapFour` interpreting negation by `BelnapFour.neg`, conjunction by
     truth meet `⊓`, and disjunction by truth join `⊔`, with bool-pair coordinate laws, congruence,
     renaming/substitution naturality, classical agreement, and `AlgEntails` (pointwise truth-order
     entailment, equivalently preservation of designated values `BelnapFour.IsDesignated`).
   - Anderson–Belnap variable-sharing (`PaperLib.BelnapDunnLogic.exists_shared_atom_of_algEntails`)
     and subclassicality (`PaperLib.BelnapDunnLogic.algEntails_implies_classicalEntailsSingle`).
2. **Double-valuation frame semantics (`PaperLib.BelnapDunnLogic.SupportsPos`,
   `PaperLib.BelnapDunnLogic.SupportsNeg`, `PaperLib.BelnapDunnLogic.FrameEntails`)**:
   - Positive and negative support relations `SupportsPos` ($w \models^+ \varphi$) and `SupportsNeg`
     ($w \models^- \varphi$), extension sets `posSet` ($|\varphi|^+$) and `negSet` ($|\varphi|^-$),
     frame validity `FrameValid`, universe-polymorphic frame entailment `FrameEntails`, and the
     correspondence theorem `PaperLib.BelnapDunnLogic.algEntails_iff_frameEntails`.
3. **Hilbert calculus $\mathbf{R}_{\mathsf{fde}}$ (`PaperLib.BelnapDunnLogic.RFDEProvable`)**:
   - Dunn's axiom-and-rule system `RFDEProvable` for first-degree entailment, admissible structural
     rules (reflexivity, commutativity, congruences, dual distributivity, contraposition), soundness
     (`PaperLib.BelnapDunnLogic.rfdeProvable_sound`), and constructive completeness
     (`PaperLib.BelnapDunnLogic.rfdeProvable_complete`) via DNF/CNF literal-clause overlap.
4. **Absence of tautologies and separation witnesses**:
   - Constant-neither preservation (`PaperLib.BelnapDunnLogic.evalFour_constN`), non-validity of
     excluded middle, and failure of explosion ($p \wedge \neg p \nvdash q$) and modus ponens
     ($p \wedge (\neg p \vee q) \nvdash q$) in all three semantics.

## Main definitions

- `PaperLib.BelnapDunnLogic.evalFour`, `PaperLib.BelnapDunnLogic.AlgEntails`:
  four-valued algebraic evaluation and truth-order entailment on `BelnapFour`.
- `PaperLib.BelnapDunnLogic.SupportsPos`, `PaperLib.BelnapDunnLogic.SupportsNeg`,
  `PaperLib.BelnapDunnLogic.posSet`, `PaperLib.BelnapDunnLogic.negSet`,
  `PaperLib.BelnapDunnLogic.FrameValid`, `PaperLib.BelnapDunnLogic.FrameEntails`:
  double-valuation Kripke frame semantics and universal frame entailment.
- `PaperLib.BelnapDunnLogic.RFDEProvable`:
  Hilbert calculus $\mathbf{R}_{\mathsf{fde}}$ for first-degree entailment.

## Main results

- `PaperLib.BelnapDunnLogic.algEntails_iff_forall_isDesignated`,
  `PaperLib.BelnapDunnLogic.exists_shared_atom_of_algEntails`,
  `PaperLib.BelnapDunnLogic.algEntails_implies_classicalEntailsSingle`:
  designated-value characterization, Anderson–Belnap variable sharing, and subclassicality.
- `PaperLib.BelnapDunnLogic.algEntails_iff_frameEntails`,
  `PaperLib.BelnapDunnLogic.frameEntails_univ_iff`:
  algebraic-frame equivalence and universe invariance.
- `PaperLib.BelnapDunnLogic.rfdeProvable_refl`,
  `PaperLib.BelnapDunnLogic.rfdeProvable_contrapose`,
  `PaperLib.BelnapDunnLogic.rfdeProvable_sound`,
  `PaperLib.BelnapDunnLogic.rfdeProvable_complete`,
  `PaperLib.BelnapDunnLogic.rfdeProvable_iff_algEntails`,
  `PaperLib.BelnapDunnLogic.rfdeProvable_iff_frameEntails`:
  admissible structural rules, soundness, and constructive completeness under standard Lean axioms.
- `PaperLib.BelnapDunnLogic.evalFour_constN`,
  `PaperLib.BelnapDunnLogic.not_algEntails_exFalso`,
  `PaperLib.BelnapDunnLogic.not_rfdeProvable_exFalso`,
  `PaperLib.BelnapDunnLogic.not_algEntails_modusPonens`,
  `PaperLib.BelnapDunnLogic.not_algEntails_excludedMiddle`:
  non-tautology and paraconsistent separation witnesses.

## References

- A. R. Anderson and N. D. Belnap, *First degree entailments*, Mathematische Annalen **149**
  (1963), 302–319, `DOI: 10.1007/bf01471125`.
- A. R. Anderson and N. D. Belnap, *Entailment: The Logic of Relevance and Necessity, Vol. I*,
  Princeton University Press, 1975, `ISBN 0-691-07192-6`.
- A. P. Pynko, *Characterizing Belnap's Logic via De Morgan's Laws*, Mathematical Logic Quarterly
  **41** (1995), 442–454, `DOI: 10.1002/malq.19950410403`.
-/

public section

namespace PaperLib

namespace BelnapDunnLogic

open PaperLib.ThreeValuedLogic

/-! ### Four-valued algebraic semantics on `BelnapFour` -/

section AlgebraicSemantics

variable {V W : Type*}

/-- Recursive evaluation of a constant-free De Morgan formula `φ` in the four-valued Belnap–Dunn
bilattice `BelnapFour` under an atomic valuation `v : V → BelnapFour`. -/
@[expose] def evalFour (v : V → BelnapFour) : PropositionalFormula V → BelnapFour
  | .atom p => v p
  | .neg φ => BelnapFour.neg (evalFour v φ)
  | .conj φ ψ => evalFour v φ ⊓ evalFour v ψ
  | .disj φ ψ => evalFour v φ ⊔ evalFour v ψ

/-- Four-valued evaluation of an atomic formula `PropositionalFormula.atom p`. -/
@[simp, grind =] theorem evalFour_atom (v : V → BelnapFour) (p : V) :
    evalFour v (.atom p) = v p := (rfl)

/-- Four-valued evaluation of a negated formula `PropositionalFormula.neg φ`. -/
@[simp, grind =] theorem evalFour_neg (v : V → BelnapFour) (φ : PropositionalFormula V) :
    evalFour v (.neg φ) = BelnapFour.neg (evalFour v φ) := (rfl)

/-- Four-valued evaluation of a conjunction `PropositionalFormula.conj φ ψ`. -/
@[simp, grind =] theorem evalFour_conj (v : V → BelnapFour) (φ ψ : PropositionalFormula V) :
    evalFour v (.conj φ ψ) = evalFour v φ ⊓ evalFour v ψ := (rfl)

/-- Four-valued evaluation of a disjunction `PropositionalFormula.disj φ ψ`. -/
@[simp, grind =] theorem evalFour_disj (v : V → BelnapFour) (φ ψ : PropositionalFormula V) :
    evalFour v (.disj φ ψ) = evalFour v φ ⊔ evalFour v ψ := (rfl)

/-- Four-valued evaluation depends only on the atomic values assigned to `φ.atoms`. -/
theorem evalFour_congr {v v' : V → BelnapFour} {φ : PropositionalFormula V}
    (h : ∀ p ∈ φ.atoms, v p = v' p) : evalFour v φ = evalFour v' φ := by
  induction φ with
  | atom p => exact h p (Set.mem_singleton p)
  | neg _ ih => exact congrArg BelnapFour.neg (ih h)
  | conj φ ψ ih₁ ih₂ =>
    exact congrArg₂ (· ⊓ ·)
      (ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp))
      (ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp))
  | disj φ ψ ih₁ ih₂ =>
    exact congrArg₂ (· ⊔ ·)
      (ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp))
      (ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp))

/-- Naturality of `evalFour` under variable renaming `PropositionalFormula.renameVars`. -/
@[simp, grind =]
theorem evalFour_renameVars (w : W → BelnapFour) (f : V → W) (φ : PropositionalFormula V) :
    evalFour w (φ.renameVars f) = evalFour (w ∘ f) φ := by
  induction φ <;> simp_all

/-- Substitution law for `evalFour` under `PropositionalFormula.bind`. -/
@[simp, grind =]
theorem evalFour_bind (w : W → BelnapFour) (σ : V →
    PropositionalFormula W) (φ : PropositionalFormula V) :
    evalFour w (φ.bind σ) = evalFour (fun p ↦ evalFour w (σ p)) φ := by
  induction φ <;> simp_all

@[elab_as_elim]
private lemma neListRec {P : (l : List (PropositionalFormula V)) → l ≠ [] → Prop}
    (l : List (PropositionalFormula V)) (hl : l ≠ [])
    (singleton : ∀ φ hl, P [φ] hl)
    (cons : ∀ φ ψ tl hl, P (ψ :: tl) (List.cons_ne_nil ψ tl) → P (φ :: ψ :: tl) hl) :
    P l hl :=
  match l, hl with
  | [], hl => absurd rfl hl
  | [φ], hl => singleton φ hl
  | φ :: ψ :: tl, hl =>
    cons φ ψ tl hl (neListRec (ψ :: tl) (List.cons_ne_nil ψ tl) singleton cons)

/-- Positive support coordinate of `evalFour` on a nonempty list conjunction `conjList l hl`. -/
@[grind =]
theorem toBoolPair_fst_evalFour_conjList (v : V → BelnapFour) (l : List (PropositionalFormula V))
    (hl : l ≠ []) :
    (evalFour v (PropositionalFormula.conjList l hl)).toBoolPair.1 = true ↔
      ∀ φ ∈ l, (evalFour v φ).toBoolPair.1 = true := by
  refine neListRec l hl (fun φ _ ↦ by simp) fun φ ψ tl _ ih ↦ ?_
  simp only [PropositionalFormula.conjList_cons_cons, evalFour_conj, BelnapFour.toBoolPair_inf,
    Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

/-- Negative support coordinate of `evalFour` on a nonempty list conjunction `conjList l hl`. -/
@[grind =]
theorem toBoolPair_snd_evalFour_conjList (v : V → BelnapFour) (l : List (PropositionalFormula V))
    (hl : l ≠ []) :
    (evalFour v (PropositionalFormula.conjList l hl)).toBoolPair.2 = true ↔
      ∃ φ ∈ l, (evalFour v φ).toBoolPair.2 = true := by
  refine neListRec l hl (fun φ _ ↦ by simp) fun φ ψ tl _ ih ↦ ?_
  simp only [PropositionalFormula.conjList_cons_cons, evalFour_conj, BelnapFour.toBoolPair_inf,
    Bool.or_eq_true, ih, List.mem_cons, exists_eq_or_imp]

/-- Positive support coordinate of `evalFour` on a nonempty list disjunction `disjList l hl`. -/
@[grind =]
theorem toBoolPair_fst_evalFour_disjList (v : V → BelnapFour) (l : List (PropositionalFormula V))
    (hl : l ≠ []) :
    (evalFour v (PropositionalFormula.disjList l hl)).toBoolPair.1 = true ↔
      ∃ φ ∈ l, (evalFour v φ).toBoolPair.1 = true := by
  refine neListRec l hl (fun φ _ ↦ by simp) fun φ ψ tl _ ih ↦ ?_
  simp only [PropositionalFormula.disjList_cons_cons, evalFour_disj, BelnapFour.toBoolPair_sup,
    Bool.or_eq_true, ih, List.mem_cons, exists_eq_or_imp]

/-- Negative support coordinate of `evalFour` on a nonempty list disjunction `disjList l hl`. -/
@[grind =]
theorem toBoolPair_snd_evalFour_disjList (v : V → BelnapFour) (l : List (PropositionalFormula V))
    (hl : l ≠ []) :
    (evalFour v (PropositionalFormula.disjList l hl)).toBoolPair.2 = true ↔
      ∀ φ ∈ l, (evalFour v φ).toBoolPair.2 = true := by
  refine neListRec l hl (fun φ _ ↦ by simp) fun φ ψ tl _ ih ↦ ?_
  simp only [PropositionalFormula.disjList_cons_cons, evalFour_disj, BelnapFour.toBoolPair_sup,
    Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

/-- Classical Boolean valuations embed into `BelnapFour` valuations via
`p ↦ BelnapFour.ofBool (b p) (!(b p))`. -/
@[simp]
theorem evalFour_ofBool (b : V → Bool) (φ : PropositionalFormula V) :
    evalFour (fun p ↦ BelnapFour.ofBool (b p) (!(b p))) φ =
      BelnapFour.ofBool (φ.evalBool b) (!(φ.evalBool b)) := by
  induction φ with
  | atom p => rfl
  | neg φ ih =>
    rw [evalFour_neg, ih, PropositionalFormula.evalBool_neg]
    cases φ.evalBool b <;> rfl
  | conj φ ψ ih₁ ih₂ =>
    rw [evalFour_conj, ih₁, ih₂, PropositionalFormula.evalBool_conj]
    cases φ.evalBool b <;> cases ψ.evalBool b <;> rfl
  | disj φ ψ ih₁ ih₂ =>
    rw [evalFour_disj, ih₁, ih₂, PropositionalFormula.evalBool_disj]
    cases φ.evalBool b <;> cases ψ.evalBool b <;> rfl

/-- If every atom occurring in `φ` is assigned `BelnapFour.n`, then `evalFour v φ = .n`. -/
theorem evalFour_eq_n_of_forall_atoms {v : V → BelnapFour} {φ : PropositionalFormula V}
    (h : ∀ p ∈ φ.atoms, v p = .n) : evalFour v φ = .n := by
  induction φ with
  | atom p => exact h p (Set.mem_singleton p)
  | neg _ ih => rw [evalFour_neg, ih h, BelnapFour.neg_n]
  | conj _ _ ih₁ ih₂ =>
    rw [evalFour_conj, ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp),
      ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp), inf_idem]
  | disj _ _ ih₁ ih₂ =>
    rw [evalFour_disj, ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp),
      ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp), sup_idem]

/-- Evaluating any constant-free De Morgan formula under the constant-neither valuation yields
`BelnapFour.n`. -/
@[simp, grind =]
theorem evalFour_constN (φ : PropositionalFormula V) : evalFour (fun _ ↦ .n) φ = .n :=
  evalFour_eq_n_of_forall_atoms fun _ _ ↦ rfl

/-- If every atom occurring in `φ` is assigned `BelnapFour.b`, then `evalFour v φ = .b`. -/
theorem evalFour_eq_b_of_forall_atoms {v : V → BelnapFour} {φ : PropositionalFormula V}
    (h : ∀ p ∈ φ.atoms, v p = .b) : evalFour v φ = .b := by
  induction φ with
  | atom p => exact h p (Set.mem_singleton p)
  | neg _ ih => rw [evalFour_neg, ih h, BelnapFour.neg_b]
  | conj _ _ ih₁ ih₂ =>
    rw [evalFour_conj, ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp),
      ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp), inf_idem]
  | disj _ _ ih₁ ih₂ =>
    rw [evalFour_disj, ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp),
      ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp), sup_idem]

/-- Evaluating any constant-free De Morgan formula under the constant-both valuation yields
`BelnapFour.b`. -/
@[simp, grind =]
theorem evalFour_constB (φ : PropositionalFormula V) : evalFour (fun _ ↦ .b) φ = .b :=
  evalFour_eq_b_of_forall_atoms fun _ _ ↦ rfl

/-- Algebraic entailment in Belnap–Dunn logic: `φ` entails `ψ` when `evalFour v φ ≤ evalFour v ψ`
in the truth order on `BelnapFour` for every valuation `v : V → BelnapFour`. -/
@[expose] def AlgEntails (φ ψ : PropositionalFormula V) : Prop :=
  ∀ v : V → BelnapFour, evalFour v φ ≤ evalFour v ψ

/-- Logical characterization of `BelnapDunnLogic.AlgEntails`. -/
@[grind =]
theorem algEntails_iff (φ ψ : PropositionalFormula V) :
    AlgEntails φ ψ ↔ ∀ v : V → BelnapFour, evalFour v φ ≤ evalFour v ψ :=
  (Iff.rfl)

/-- Coordinatewise support-pair characterization of `BelnapDunnLogic.AlgEntails`. -/
theorem algEntails_iff_boolPair (φ ψ : PropositionalFormula V) :
    AlgEntails φ ψ ↔
      ∀ v : V → BelnapFour,
        ((evalFour v φ).toBoolPair.1 = true → (evalFour v ψ).toBoolPair.1 = true) ∧
          ((evalFour v ψ).toBoolPair.2 = true → (evalFour v φ).toBoolPair.2 = true) := by
  simp only [algEntails_iff, BelnapFour.le_iff]

private def swapDualFlip (x : BelnapFour) : BelnapFour :=
  BelnapFour.ofBool (!(x.toBoolPair.2)) (!(x.toBoolPair.1))

private lemma evalFour_swapDualFlip (v : V → BelnapFour) (φ : PropositionalFormula V) :
    evalFour (fun p ↦ swapDualFlip (v p)) φ = swapDualFlip (evalFour v φ) := by
  induction φ with
  | atom p => rfl
  | neg φ ih =>
    rw [evalFour_neg, ih, evalFour_neg]
    cases evalFour v φ <;> rfl
  | conj φ ψ ih₁ ih₂ =>
    rw [evalFour_conj, ih₁, ih₂, evalFour_conj]
    cases evalFour v φ <;> cases evalFour v ψ <;> rfl
  | disj φ ψ ih₁ ih₂ =>
    rw [evalFour_disj, ih₁, ih₂, evalFour_disj]
    cases evalFour v φ <;> cases evalFour v ψ <;> rfl

/-- Designated-value characterization of algebraic entailment: `AlgEntails φ ψ` holds if and only
if every `BelnapFour`-valuation making `φ` designated (`BelnapFour.IsDesignated`) also makes `ψ`
designated. -/
theorem algEntails_iff_forall_isDesignated (φ ψ : PropositionalFormula V) :
    AlgEntails φ ψ ↔
      ∀ v : V → BelnapFour, (evalFour v φ).IsDesignated → (evalFour v ψ).IsDesignated := by
  constructor
  · intro h v hv
    exact ((BelnapFour.le_iff _ _).mp (h v)).1 hv
  · intro h v
    rw [BelnapFour.le_iff]
    refine ⟨h v, fun hψ_neg ↦ ?_⟩
    by_contra hφ_neg
    have hφ_des : (evalFour (fun p ↦ swapDualFlip (v p)) φ).IsDesignated := by
      rw [evalFour_swapDualFlip, BelnapFour.isDesignated_iff_toBoolPair_fst]
      simp only [swapDualFlip, BelnapFour.toBoolPair_ofBool, Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr hφ_neg
    have hψ_des := h _ hφ_des
    rw [evalFour_swapDualFlip, BelnapFour.isDesignated_iff_toBoolPair_fst] at hψ_des
    simp only [swapDualFlip, BelnapFour.toBoolPair_ofBool, Bool.not_eq_true'] at hψ_des
    exact absurd hψ_neg (by rw [hψ_des]; decide)

/-- Reflexivity of `BelnapDunnLogic.AlgEntails`. -/
theorem algEntails_refl (φ : PropositionalFormula V) : AlgEntails φ φ :=
  fun _ ↦ le_rfl

/-- Transitivity of `BelnapDunnLogic.AlgEntails`. -/
theorem algEntails_trans {φ χ ψ : PropositionalFormula V}
    (h₁ : AlgEntails φ χ) (h₂ : AlgEntails χ ψ) : AlgEntails φ ψ :=
  fun v ↦ le_trans (h₁ v) (h₂ v)

/-- Contraposition equivalence for `BelnapDunnLogic.AlgEntails`. -/
theorem algEntails_contrapose (φ ψ : PropositionalFormula V) :
    AlgEntails φ ψ ↔ AlgEntails (.neg ψ) (.neg φ) := by
  simp only [algEntails_iff, evalFour_neg, ← BelnapFour.involution_eq_neg]
  exact ⟨fun h v ↦ InvolutionLattice.inv_antitone (h v), fun h v ↦ by
    simpa only [InvolutionLattice.inv_inv] using InvolutionLattice.inv_antitone (h v)⟩

/-- Algebraic entailment into a conjunction splits into entailments of both conjuncts. -/
theorem algEntails_conj_iff (φ ψ χ : PropositionalFormula V) :
    AlgEntails φ (.conj ψ χ) ↔ AlgEntails φ ψ ∧ AlgEntails φ χ := by
  simp only [algEntails_iff, evalFour_conj, le_inf_iff, forall_and]

/-- Algebraic entailment from a disjunction splits into entailments from both disjuncts. -/
theorem algEntails_disj_iff (φ ψ χ : PropositionalFormula V) :
    AlgEntails (.disj φ χ) ψ ↔ AlgEntails φ ψ ∧ AlgEntails χ ψ := by
  simp only [algEntails_iff, evalFour_disj, sup_le_iff, forall_and]

/-- Subclassicality of Belnap–Dunn algebraic entailment: every `AlgEntails φ ψ` implies
classical propositional entailment `PropositionalFormula.ClassicalEntailsSingle φ ψ`. -/
theorem algEntails_implies_classicalEntailsSingle {φ ψ : PropositionalFormula V}
    (h : AlgEntails φ ψ) : PropositionalFormula.ClassicalEntailsSingle φ ψ := by
  intro b hb
  have hle := h (fun p ↦ BelnapFour.ofBool (b p) (!(b p)))
  rw [evalFour_ofBool, evalFour_ofBool, hb, BelnapFour.le_iff] at hle
  simpa only [BelnapFour.toBoolPair_ofBool, Bool.not_true, Bool.false_eq_true, imp_false,
    Bool.not_eq_true', true_implies] using hle.1 rfl

/-- Anderson–Belnap variable-sharing (relevance) property: if `AlgEntails φ ψ`, then `φ` and `ψ`
share at least one propositional atom. -/
theorem exists_shared_atom_of_algEntails {φ ψ : PropositionalFormula V}
    (h : AlgEntails φ ψ) : (φ.atoms ∩ ψ.atoms).Nonempty := by
  classical
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  let v : V → BelnapFour := fun p ↦ if p ∈ φ.atoms then .b else .n
  have hφ : evalFour v φ = .b :=
    evalFour_eq_b_of_forall_atoms fun p hp ↦ by simp only [v, hp, ↓reduceIte]
  have hψ : evalFour v ψ = .n := by
    refine evalFour_eq_n_of_forall_atoms fun p hp ↦ ?_
    have hpφ : p ∉ φ.atoms := fun hpφ ↦ by
      have hmem : p ∈ (∅ : Set V) := hdisj ▸ ⟨hpφ, hp⟩
      exact hmem.elim
    simp only [v, hpφ, ↓reduceIte]
  have hle := h v
  rw [hφ, hψ] at hle
  exact absurd hle (by decide)

end AlgebraicSemantics

/-! ### Double-valuation Kripke frame semantics -/

section FrameSemantics

variable {V : Type*}

mutual
  /-- Positive support relation $w \models^+ \varphi$ in a Belnap–Dunn double-valuation frame
  `(vPos, vNeg)`. -/
  @[expose] def SupportsPos {W : Type*} (vPos vNeg : V → Set W) (w : W) : PropositionalFormula V →
    Prop
    | .atom p => w ∈ vPos p
    | .neg φ => SupportsNeg vPos vNeg w φ
    | .conj φ ψ => SupportsPos vPos vNeg w φ ∧ SupportsPos vPos vNeg w ψ
    | .disj φ ψ => SupportsPos vPos vNeg w φ ∨ SupportsPos vPos vNeg w ψ

  /-- Negative support relation $w \models^- \varphi$ in a Belnap–Dunn double-valuation frame
  `(vPos, vNeg)`. -/
  @[expose] def SupportsNeg {W : Type*} (vPos vNeg : V → Set W) (w : W) : PropositionalFormula V →
    Prop
    | .atom p => w ∈ vNeg p
    | .neg φ => SupportsPos vPos vNeg w φ
    | .conj φ ψ => SupportsNeg vPos vNeg w φ ∨ SupportsNeg vPos vNeg w ψ
    | .disj φ ψ => SupportsNeg vPos vNeg w φ ∧ SupportsNeg vPos vNeg w ψ
end

/-- Positive support of an atomic formula `atom p`. -/
@[simp, grind =] theorem supportsPos_atom {W : Type*} (vPos vNeg : V → Set W) (w : W) (p : V) :
    SupportsPos vPos vNeg w (.atom p) ↔ w ∈ vPos p := (Iff.rfl)

/-- Positive support of a negated formula `neg φ`. -/
@[simp, grind =] theorem supportsPos_neg {W : Type*} (vPos vNeg : V → Set W) (w : W)
    (φ : PropositionalFormula V) :
    SupportsPos vPos vNeg w (.neg φ) ↔ SupportsNeg vPos vNeg w φ := (Iff.rfl)

/-- Positive support of a conjunction `conj φ ψ`. -/
@[simp, grind =] theorem supportsPos_conj {W : Type*} (vPos vNeg : V → Set W) (w : W)
    (φ ψ : PropositionalFormula V) :
    SupportsPos vPos vNeg w (.conj φ ψ) ↔
      SupportsPos vPos vNeg w φ ∧ SupportsPos vPos vNeg w ψ := (Iff.rfl)

/-- Positive support of a disjunction `disj φ ψ`. -/
@[simp, grind =] theorem supportsPos_disj {W : Type*} (vPos vNeg : V → Set W) (w : W)
    (φ ψ : PropositionalFormula V) :
    SupportsPos vPos vNeg w (.disj φ ψ) ↔
      SupportsPos vPos vNeg w φ ∨ SupportsPos vPos vNeg w ψ := (Iff.rfl)

/-- Negative support of an atomic formula `atom p`. -/
@[simp, grind =] theorem supportsNeg_atom {W : Type*} (vPos vNeg : V → Set W) (w : W) (p : V) :
    SupportsNeg vPos vNeg w (.atom p) ↔ w ∈ vNeg p := (Iff.rfl)

/-- Negative support of a negated formula `neg φ`. -/
@[simp, grind =] theorem supportsNeg_neg {W : Type*} (vPos vNeg : V → Set W) (w : W)
    (φ : PropositionalFormula V) :
    SupportsNeg vPos vNeg w (.neg φ) ↔ SupportsPos vPos vNeg w φ := (Iff.rfl)

/-- Negative support of a conjunction `conj φ ψ`. -/
@[simp, grind =] theorem supportsNeg_conj {W : Type*} (vPos vNeg : V → Set W) (w : W)
    (φ ψ : PropositionalFormula V) :
    SupportsNeg vPos vNeg w (.conj φ ψ) ↔
      SupportsNeg vPos vNeg w φ ∨ SupportsNeg vPos vNeg w ψ := (Iff.rfl)

/-- Negative support of a disjunction `disj φ ψ`. -/
@[simp, grind =] theorem supportsNeg_disj {W : Type*} (vPos vNeg : V → Set W) (w : W)
    (φ ψ : PropositionalFormula V) :
    SupportsNeg vPos vNeg w (.disj φ ψ) ↔
      SupportsNeg vPos vNeg w φ ∧ SupportsNeg vPos vNeg w ψ := (Iff.rfl)

/-- Positive extension $|\varphi|^+ = \{w \in W \mid w \models^+ \varphi\}$ of a formula `φ` in
a double-valuation frame `(vPos, vNeg)`. -/
@[expose] def posSet {W : Type*} (vPos vNeg : V → Set W) (φ : PropositionalFormula V) : Set W :=
  {w : W | SupportsPos vPos vNeg w φ}

/-- Negative extension $|\varphi|^- = \{w \in W \mid w \models^- \varphi\}$ of a formula `φ` in
a double-valuation frame `(vPos, vNeg)`. -/
@[expose] def negSet {W : Type*} (vPos vNeg : V → Set W) (φ : PropositionalFormula V) : Set W :=
  {w : W | SupportsNeg vPos vNeg w φ}

/-- Membership characterization for `BelnapDunnLogic.posSet`. -/
@[simp, grind =]
theorem mem_posSet_iff {W : Type*} (vPos vNeg : V → Set W) (w : W) (φ : PropositionalFormula V) :
    w ∈ posSet vPos vNeg φ ↔ SupportsPos vPos vNeg w φ :=
  (Iff.rfl)

/-- Membership characterization for `BelnapDunnLogic.negSet`. -/
@[simp, grind =]
theorem mem_negSet_iff {W : Type*} (vPos vNeg : V → Set W) (w : W) (φ : PropositionalFormula V) :
    w ∈ negSet vPos vNeg φ ↔ SupportsNeg vPos vNeg w φ :=
  (Iff.rfl)

/-- Positive extension of an atomic formula `atom p`. -/
@[simp, grind =] theorem posSet_atom {W : Type*} (vPos vNeg : V → Set W) (p : V) :
    posSet vPos vNeg (.atom p) = vPos p := (rfl)

/-- Positive extension of a negated formula `neg φ`. -/
@[simp, grind =] theorem posSet_neg {W : Type*} (vPos vNeg : V →
  Set W) (φ : PropositionalFormula V) :
    posSet vPos vNeg (.neg φ) = negSet vPos vNeg φ := (rfl)

/-- Positive extension of a conjunction `conj φ ψ`. -/
@[simp, grind =] theorem posSet_conj {W : Type*} (vPos vNeg : V → Set W)
    (φ ψ : PropositionalFormula V) :
    posSet vPos vNeg (.conj φ ψ) = posSet vPos vNeg φ ∩ posSet vPos vNeg ψ := (rfl)

/-- Positive extension of a disjunction `disj φ ψ`. -/
@[simp, grind =] theorem posSet_disj {W : Type*} (vPos vNeg : V → Set W)
    (φ ψ : PropositionalFormula V) :
    posSet vPos vNeg (.disj φ ψ) = posSet vPos vNeg φ ∪ posSet vPos vNeg ψ := (rfl)

/-- Negative extension of an atomic formula `atom p`. -/
@[simp, grind =] theorem negSet_atom {W : Type*} (vPos vNeg : V → Set W) (p : V) :
    negSet vPos vNeg (.atom p) = vNeg p := (rfl)

/-- Negative extension of a negated formula `neg φ`. -/
@[simp, grind =] theorem negSet_neg {W : Type*} (vPos vNeg : V →
  Set W) (φ : PropositionalFormula V) :
    negSet vPos vNeg (.neg φ) = posSet vPos vNeg φ := (rfl)

/-- Negative extension of a conjunction `conj φ ψ`. -/
@[simp, grind =] theorem negSet_conj {W : Type*} (vPos vNeg : V → Set W)
    (φ ψ : PropositionalFormula V) :
    negSet vPos vNeg (.conj φ ψ) = negSet vPos vNeg φ ∪ negSet vPos vNeg ψ := (rfl)

/-- Negative extension of a disjunction `disj φ ψ`. -/
@[simp, grind =] theorem negSet_disj {W : Type*} (vPos vNeg : V → Set W)
    (φ ψ : PropositionalFormula V) :
    negSet vPos vNeg (.disj φ ψ) = negSet vPos vNeg φ ∩ negSet vPos vNeg ψ := (rfl)

/-- Validity of a sequent `φ ⊢ ψ` on a Belnap–Dunn double-valuation frame `(W, vPos, vNeg)`:
every state supporting `φ` positively supports `ψ` positively, and every state supporting `ψ`
negatively supports `φ` negatively. -/
@[expose] def FrameValid {W : Type*} (vPos vNeg : V →
  Set W) (φ ψ : PropositionalFormula V) : Prop :=
  posSet vPos vNeg φ ⊆ posSet vPos vNeg ψ ∧ negSet vPos vNeg ψ ⊆ negSet vPos vNeg φ

/-- Logical characterization of `BelnapDunnLogic.FrameValid`. -/
@[grind =]
theorem frameValid_iff {W : Type*} (vPos vNeg : V → Set W) (φ ψ : PropositionalFormula V) :
    FrameValid vPos vNeg φ ψ ↔
      posSet vPos vNeg φ ⊆ posSet vPos vNeg ψ ∧ negSet vPos vNeg ψ ⊆ negSet vPos vNeg φ :=
  (Iff.rfl)

/-- Pointwise state-support characterization of `BelnapDunnLogic.FrameValid`. -/
theorem frameValid_iff_supports {W : Type*} (vPos vNeg : V → Set W) (φ ψ : PropositionalFormula V) :
    FrameValid vPos vNeg φ ψ ↔
      (∀ w : W, SupportsPos vPos vNeg w φ → SupportsPos vPos vNeg w ψ) ∧
        (∀ w : W, SupportsNeg vPos vNeg w ψ → SupportsNeg vPos vNeg w φ) :=
  (Iff.rfl)

/-- Universal Belnap–Dunn frame entailment quantifying over all nonempty world types
`W : Type u` and double valuations `vPos vNeg : V → Set W`. -/
@[expose] def FrameEntails.{u, v} {V : Type v} (φ ψ : PropositionalFormula V) : Prop :=
  ∀ (W : Type u) [Nonempty W] (vPos vNeg : V → Set W), FrameValid vPos vNeg φ ψ

/-- Logical characterization of `BelnapDunnLogic.FrameEntails`. -/
@[grind =]
theorem frameEntails_iff.{u, v} {V : Type v} (φ ψ : PropositionalFormula V) :
    FrameEntails.{u, v} φ ψ ↔
      ∀ (W : Type u) [Nonempty W] (vPos vNeg : V → Set W), FrameValid vPos vNeg φ ψ :=
  (Iff.rfl)

/-- Structural bridge equating Boolean support-pair coordinates of `evalFour` with positive and
negative frame support at a world `w`. -/
theorem toBoolPair_evalFour_of_frame {W : Type*} (vPos vNeg : V → Set W) (w : W)
    (v : V → BelnapFour)
    (hvPos : ∀ p, (v p).toBoolPair.1 = true ↔ w ∈ vPos p)
    (hvNeg : ∀ p, (v p).toBoolPair.2 = true ↔ w ∈ vNeg p)
    (φ : PropositionalFormula V) :
    ((evalFour v φ).toBoolPair.1 = true ↔ SupportsPos vPos vNeg w φ) ∧
      ((evalFour v φ).toBoolPair.2 = true ↔ SupportsNeg vPos vNeg w φ) := by
  induction φ with
  | atom p => exact ⟨hvPos p, hvNeg p⟩
  | neg _ ih =>
    simp only [evalFour_neg, BelnapFour.toBoolPair_neg, supportsPos_neg, supportsNeg_neg]
    exact ⟨ih.2, ih.1⟩
  | conj _ _ ih₁ ih₂ =>
    simp only [evalFour_conj, BelnapFour.toBoolPair_inf, Bool.and_eq_true, Bool.or_eq_true,
      supportsPos_conj, supportsNeg_conj]
    exact ⟨and_congr ih₁.1 ih₂.1, or_congr ih₁.2 ih₂.2⟩
  | disj _ _ ih₁ ih₂ =>
    simp only [evalFour_disj, BelnapFour.toBoolPair_sup, Bool.or_eq_true, Bool.and_eq_true,
      supportsPos_disj, supportsNeg_disj]
    exact ⟨or_congr ih₁.1 ih₂.1, and_congr ih₁.2 ih₂.2⟩

/-- **Equivalence of algebraic and frame semantics**: for any world universe `u` and variable
universe `v`, four-valued algebraic entailment `AlgEntails φ ψ` coincides with universal frame
entailment `FrameEntails.{u, v} φ ψ`. -/
theorem algEntails_iff_frameEntails.{u, v} {V : Type v} (φ ψ : PropositionalFormula V) :
    AlgEntails φ ψ ↔ FrameEntails.{u, v} φ ψ := by
  classical
  constructor
  · intro halg W _ vPos vNeg
    rw [frameValid_iff_supports]
    have hpt : ∀ w : W,
        (SupportsPos vPos vNeg w φ → SupportsPos vPos vNeg w ψ) ∧
          (SupportsNeg vPos vNeg w ψ → SupportsNeg vPos vNeg w φ) := by
      intro w
      let val : V → BelnapFour :=
        fun p ↦ BelnapFour.ofBool (decide (w ∈ vPos p)) (decide (w ∈ vNeg p))
      have hφ := toBoolPair_evalFour_of_frame vPos vNeg w val
        (fun p ↦ by simp [val]) (fun p ↦ by simp [val]) φ
      have hψ := toBoolPair_evalFour_of_frame vPos vNeg w val
        (fun p ↦ by simp [val]) (fun p ↦ by simp [val]) ψ
      have hle := (BelnapFour.le_iff _ _).mp (halg val)
      exact ⟨fun hwφ ↦ hψ.1.mp (hle.1 (hφ.1.mpr hwφ)),
        fun hwψ ↦ hφ.2.mp (hle.2 (hψ.2.mpr hwψ))⟩
    exact ⟨fun w hw ↦ (hpt w).1 hw, fun w hw ↦ (hpt w).2 hw⟩
  · intro hfrm val
    let vPos : V → Set PUnit.{u + 1} :=
      fun p ↦ { _w : PUnit.{u + 1} | (val p).toBoolPair.1 = true }
    let vNeg : V → Set PUnit.{u + 1} :=
      fun p ↦ { _w : PUnit.{u + 1} | (val p).toBoolPair.2 = true }
    have hv := (frameValid_iff_supports vPos vNeg φ ψ).mp (hfrm PUnit.{u + 1} vPos vNeg)
    have hφ := toBoolPair_evalFour_of_frame vPos vNeg PUnit.unit val
      (fun _ ↦ by simp [vPos]) (fun _ ↦ by simp [vNeg]) φ
    have hψ := toBoolPair_evalFour_of_frame vPos vNeg PUnit.unit val
      (fun _ ↦ by simp [vPos]) (fun _ ↦ by simp [vNeg]) ψ
    rw [BelnapFour.le_iff]
    exact ⟨fun h1 ↦ hψ.1.mpr (hv.1 PUnit.unit (hφ.1.mp h1)),
      fun h2 ↦ hφ.2.mpr (hv.2 PUnit.unit (hψ.2.mp h2))⟩

/-- Universe invariance of `BelnapDunnLogic.FrameEntails`: validity across nonempty world types
in `Type u` is equivalent to validity across nonempty world types in `Type 0`. -/
theorem frameEntails_univ_iff.{u, v} {V : Type v} (φ ψ : PropositionalFormula V) :
    FrameEntails.{u, v} φ ψ ↔ FrameEntails.{0, v} φ ψ :=
  (algEntails_iff_frameEntails.{u, v} φ ψ).symm.trans
    (algEntails_iff_frameEntails.{0, v} φ ψ)

end FrameSemantics

/-! ### Hilbert calculus $\mathbf{R}_{\mathsf{fde}}$: axioms, structural rules, and soundness -/

section ProofSystem

variable {V : Type*}

/-- Provability of a sequent `φ ⊢ ψ` in Dunn's Hilbert-style calculus $\mathbf{R}_{\mathsf{fde}}$
for first-degree entailment (Belnap–Dunn logic). -/
inductive RFDEProvable : PropositionalFormula V → PropositionalFormula V → Prop
  /-- Conjunction elimination on the left: `(φ ∧ χ) ⊢ φ`. -/
  | conj_elim_left (φ χ : PropositionalFormula V) : RFDEProvable (.conj φ χ) φ
  /-- Conjunction elimination on the right: `(φ ∧ χ) ⊢ χ`. -/
  | conj_elim_right (φ χ : PropositionalFormula V) : RFDEProvable (.conj φ χ) χ
  /-- Disjunction introduction on the left: `φ ⊢ (φ ∨ χ)`. -/
  | disj_intro_left (φ χ : PropositionalFormula V) : RFDEProvable φ (.disj φ χ)
  /-- Disjunction introduction on the right: `χ ⊢ (φ ∨ χ)`. -/
  | disj_intro_right (φ χ : PropositionalFormula V) : RFDEProvable χ (.disj φ χ)
  /-- De Morgan conjunction negation elimination: `¬(φ ∧ χ) ⊢ (¬φ ∨ ¬χ)`. -/
  | deMorgan_conj_left (φ χ : PropositionalFormula V) :
      RFDEProvable (.neg (.conj φ χ)) (.disj (.neg φ) (.neg χ))
  /-- De Morgan conjunction negation introduction: `(¬φ ∨ ¬χ) ⊢ ¬(φ ∧ χ)`. -/
  | deMorgan_conj_right (φ χ : PropositionalFormula V) :
      RFDEProvable (.disj (.neg φ) (.neg χ)) (.neg (.conj φ χ))
  /-- De Morgan disjunction negation elimination: `¬(φ ∨ χ) ⊢ (¬φ ∧ ¬χ)`. -/
  | deMorgan_disj_left (φ χ : PropositionalFormula V) :
      RFDEProvable (.neg (.disj φ χ)) (.conj (.neg φ) (.neg χ))
  /-- De Morgan disjunction negation introduction: `(¬φ ∧ ¬χ) ⊢ ¬(φ ∨ χ)`. -/
  | deMorgan_disj_right (φ χ : PropositionalFormula V) :
      RFDEProvable (.conj (.neg φ) (.neg χ)) (.neg (.disj φ χ))
  /-- Double negation elimination: `¬¬φ ⊢ φ`. -/
  | dne (φ : PropositionalFormula V) : RFDEProvable (.neg (.neg φ)) φ
  /-- Double negation introduction: `φ ⊢ ¬¬φ`. -/
  | dni (φ : PropositionalFormula V) : RFDEProvable φ (.neg (.neg φ))
  /-- Distributivity of conjunction over disjunction: `(φ ∧ (χ ∨ ψ)) ⊢ ((φ ∧ χ) ∨ (φ ∧ ψ))`. -/
  | distrib (φ χ ψ : PropositionalFormula V) :
      RFDEProvable (.conj φ (.disj χ ψ)) (.disj (.conj φ χ) (.conj φ ψ))
  /-- Transitivity (cut): `φ ⊢ χ → χ ⊢ ψ → φ ⊢ ψ`. -/
  | trans {φ χ ψ : PropositionalFormula V} :
      RFDEProvable φ χ → RFDEProvable χ ψ → RFDEProvable φ ψ
  /-- Conjunction introduction ($\wedge_i$): `φ ⊢ χ → φ ⊢ ψ → φ ⊢ (χ ∧ ψ)`. -/
  | conj_intro {φ χ ψ : PropositionalFormula V} :
      RFDEProvable φ χ → RFDEProvable φ ψ → RFDEProvable φ (.conj χ ψ)
  /-- Disjunction elimination ($\vee_e$): `φ ⊢ ψ → χ ⊢ ψ → (φ ∨ χ) ⊢ ψ`. -/
  | disj_elim {φ χ ψ : PropositionalFormula V} :
      RFDEProvable φ ψ → RFDEProvable χ ψ → RFDEProvable (.disj φ χ) ψ

/-- Reflexivity `φ ⊢ φ` in $\mathbf{R}_{\mathsf{fde}}$, derived from double negation. -/
theorem rfdeProvable_refl (φ : PropositionalFormula V) : RFDEProvable φ φ :=
  .trans (.dni φ) (.dne φ)

/-- Commutativity of conjunction in $\mathbf{R}_{\mathsf{fde}}$. -/
theorem rfdeProvable_conj_comm (φ ψ : PropositionalFormula V) :
    RFDEProvable (.conj φ ψ) (.conj ψ φ) :=
  .conj_intro (.conj_elim_right φ ψ) (.conj_elim_left φ ψ)

/-- Commutativity of disjunction in $\mathbf{R}_{\mathsf{fde}}$. -/
theorem rfdeProvable_disj_comm (φ ψ : PropositionalFormula V) :
    RFDEProvable (.disj φ ψ) (.disj ψ φ) :=
  .disj_elim (.disj_intro_right ψ φ) (.disj_intro_left ψ φ)

/-- Monotonicity/congruence of conjunction in $\mathbf{R}_{\mathsf{fde}}$. -/
theorem rfdeProvable_conj_congr {φ₁ φ₂ ψ₁ ψ₂ : PropositionalFormula V}
    (h₁ : RFDEProvable φ₁ φ₂) (h₂ : RFDEProvable ψ₁ ψ₂) :
    RFDEProvable (.conj φ₁ ψ₁) (.conj φ₂ ψ₂) :=
  .conj_intro (.trans (.conj_elim_left φ₁ ψ₁) h₁) (.trans (.conj_elim_right φ₁ ψ₁) h₂)

/-- Monotonicity/congruence of disjunction in $\mathbf{R}_{\mathsf{fde}}$. -/
theorem rfdeProvable_disj_congr {φ₁ φ₂ ψ₁ ψ₂ : PropositionalFormula V}
    (h₁ : RFDEProvable φ₁ φ₂) (h₂ : RFDEProvable ψ₁ ψ₂) :
    RFDEProvable (.disj φ₁ ψ₁) (.disj φ₂ ψ₂) :=
  .disj_elim (.trans h₁ (.disj_intro_left φ₂ ψ₂)) (.trans h₂ (.disj_intro_right φ₂ ψ₂))

/-- Right-hand distributivity `((φ ∨ χ) ∧ ψ) ⊢ ((φ ∧ ψ) ∨ (χ ∧ ψ))` in
$\mathbf{R}_{\mathsf{fde}}$. -/
theorem rfdeProvable_distrib_right (φ χ ψ : PropositionalFormula V) :
    RFDEProvable (.conj (.disj φ χ) ψ) (.disj (.conj φ ψ) (.conj χ ψ)) :=
  .trans (rfdeProvable_conj_comm (.disj φ χ) ψ)
    (.trans (.distrib ψ φ χ)
      (rfdeProvable_disj_congr (rfdeProvable_conj_comm ψ φ) (rfdeProvable_conj_comm ψ χ)))

/-- Dual distributivity `((φ ∨ ψ) ∧ (φ ∨ χ)) ⊢ (φ ∨ (ψ ∧ χ))` in
$\mathbf{R}_{\mathsf{fde}}$. -/
theorem rfdeProvable_dual_distrib (φ ψ χ : PropositionalFormula V) :
    RFDEProvable (.conj (.disj φ ψ) (.disj φ χ)) (.disj φ (.conj ψ χ)) := by
  refine .trans (.distrib (.disj φ ψ) φ χ) (.disj_elim ?_ ?_)
  · exact .trans (.conj_elim_right (.disj φ ψ) φ) (.disj_intro_left φ (.conj ψ χ))
  · refine .trans (rfdeProvable_distrib_right φ ψ χ) (.disj_elim ?_ ?_)
    · exact .trans (.conj_elim_left φ χ) (.disj_intro_left φ (.conj ψ χ))
    · exact .disj_intro_right φ (.conj ψ χ)

/-- Admissibility of contraposition in $\mathbf{R}_{\mathsf{fde}}$: if `φ ⊢ ψ`, then
`¬ψ ⊢ ¬φ`. -/
theorem rfdeProvable_contrapose {φ ψ : PropositionalFormula V} (h : RFDEProvable φ ψ) :
    RFDEProvable (.neg ψ) (.neg φ) := by
  induction h with
  | conj_elim_left φ χ =>
    exact .trans (.disj_intro_left (.neg φ) (.neg χ)) (.deMorgan_conj_right φ χ)
  | conj_elim_right φ χ =>
    exact .trans (.disj_intro_right (.neg φ) (.neg χ)) (.deMorgan_conj_right φ χ)
  | disj_intro_left φ χ =>
    exact .trans (.deMorgan_disj_left φ χ) (.conj_elim_left (.neg φ) (.neg χ))
  | disj_intro_right φ χ =>
    exact .trans (.deMorgan_disj_left φ χ) (.conj_elim_right (.neg φ) (.neg χ))
  | deMorgan_conj_left φ χ =>
    exact .trans (.deMorgan_disj_left (.neg φ) (.neg χ))
      (.trans (rfdeProvable_conj_congr (.dne φ) (.dne χ)) (.dni (.conj φ χ)))
  | deMorgan_conj_right φ χ =>
    exact .trans (.dne (.conj φ χ))
      (.trans (rfdeProvable_conj_congr (.dni φ) (.dni χ)) (.deMorgan_disj_right (.neg φ) (.neg χ)))
  | deMorgan_disj_left φ χ =>
    exact .trans (.deMorgan_conj_left (.neg φ) (.neg χ))
      (.trans (rfdeProvable_disj_congr (.dne φ) (.dne χ)) (.dni (.disj φ χ)))
  | deMorgan_disj_right φ χ =>
    exact .trans (.dne (.disj φ χ))
      (.trans (rfdeProvable_disj_congr (.dni φ) (.dni χ)) (.deMorgan_conj_right (.neg φ) (.neg χ)))
  | dne φ => exact .dni (.neg φ)
  | dni φ => exact .dne (.neg φ)
  | distrib φ χ ψ =>
    refine .trans (.deMorgan_disj_left (.conj φ χ) (.conj φ ψ)) ?_
    refine .trans (rfdeProvable_conj_congr (.deMorgan_conj_left φ χ) (.deMorgan_conj_left φ ψ)) ?_
    refine .trans (rfdeProvable_dual_distrib (.neg φ) (.neg χ) (.neg ψ)) ?_
    exact .trans (rfdeProvable_disj_congr (rfdeProvable_refl (.neg φ))
      (.deMorgan_disj_right χ ψ)) (.deMorgan_conj_right φ (.disj χ ψ))
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁
  | conj_intro _ _ ih₁ ih₂ => exact .trans (.deMorgan_conj_left _ _) (.disj_elim ih₁ ih₂)
  | disj_elim _ _ ih₁ ih₂ => exact .trans (.conj_intro ih₁ ih₂) (.deMorgan_disj_right _ _)

/-- Eliminating any member `φ ∈ l` from a nonempty list conjunction
`PropositionalFormula.conjList l hl` in $\mathbf{R}_{\mathsf{fde}}$. -/
theorem rfdeProvable_conjList_elim {l : List (PropositionalFormula V)} (hl : l ≠ [])
    {φ : PropositionalFormula V} (hφ : φ ∈ l) :
    RFDEProvable (PropositionalFormula.conjList l hl) φ := by
  revert hφ
  refine neListRec l hl (fun ψ _ h ↦ ?_) fun a b tl _ ih h ↦ ?_
  · rw [List.mem_singleton.mp h]
    exact rfdeProvable_refl ψ
  · rw [PropositionalFormula.conjList_cons_cons]
    rcases List.mem_cons.mp h with rfl | htl
    · exact .conj_elim_left φ (PropositionalFormula.conjList (b :: tl) (List.cons_ne_nil b tl))
    · exact .trans
        (.conj_elim_right a (PropositionalFormula.conjList (b :: tl) (List.cons_ne_nil b tl)))
        (ih htl)

/-- Introducing a nonempty list conjunction `PropositionalFormula.conjList l hl` from derivations
of each member in $\mathbf{R}_{\mathsf{fde}}$. -/
theorem rfdeProvable_conjList_intro {φ : PropositionalFormula V} {l : List (PropositionalFormula V)}
    (hl : l ≠ []) (h : ∀ ψ ∈ l, RFDEProvable φ ψ) :
    RFDEProvable φ (PropositionalFormula.conjList l hl) := by
  revert h
  refine neListRec l hl (fun ψ _ h ↦ h ψ (List.mem_singleton_self ψ)) fun a b tl _ ih h ↦ ?_
  rw [PropositionalFormula.conjList_cons_cons]
  exact .conj_intro (h a (List.mem_cons_self ..))
    (ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem a hψ))

/-- Introducing a nonempty list disjunction `PropositionalFormula.disjList l hl` from any member
`φ ∈ l` in $\mathbf{R}_{\mathsf{fde}}$. -/
theorem rfdeProvable_disjList_intro {l : List (PropositionalFormula V)} (hl : l ≠ [])
    {φ : PropositionalFormula V} (hφ : φ ∈ l) :
    RFDEProvable φ (PropositionalFormula.disjList l hl) := by
  revert hφ
  refine neListRec l hl (fun ψ _ h ↦ ?_) fun a b tl _ ih h ↦ ?_
  · rw [List.mem_singleton.mp h]
    exact rfdeProvable_refl ψ
  · rw [PropositionalFormula.disjList_cons_cons]
    rcases List.mem_cons.mp h with rfl | htl
    · exact .disj_intro_left φ (PropositionalFormula.disjList (b :: tl) (List.cons_ne_nil b tl))
    · exact .trans (ih htl)
        (.disj_intro_right a (PropositionalFormula.disjList (b :: tl) (List.cons_ne_nil b tl)))

/-- Eliminating a nonempty list disjunction `PropositionalFormula.disjList l hl` into a common
consequent `ψ` in $\mathbf{R}_{\mathsf{fde}}$. -/
theorem rfdeProvable_disjList_elim {l : List (PropositionalFormula V)} (hl : l ≠ [])
    {ψ : PropositionalFormula V} (h : ∀ φ ∈ l, RFDEProvable φ ψ) :
    RFDEProvable (PropositionalFormula.disjList l hl) ψ := by
  revert h
  refine neListRec l hl (fun φ _ h ↦ h φ (List.mem_singleton_self φ)) fun a b tl _ ih h ↦ ?_
  rw [PropositionalFormula.disjList_cons_cons]
  exact .disj_elim (h a (List.mem_cons_self ..))
    (ih fun φ hφ ↦ h φ (List.mem_cons_of_mem a hφ))

/-- **Soundness of $\mathbf{R}_{\mathsf{fde}}$**: every provable sequent `RFDEProvable φ ψ` is
algebraically valid (`AlgEntails φ ψ`). -/
theorem rfdeProvable_sound {φ ψ : PropositionalFormula V} (h : RFDEProvable φ ψ)
    : AlgEntails φ ψ := by
  induction h with
  | conj_elim_left _ _ => intro _; exact inf_le_left
  | conj_elim_right _ _ => intro _; exact inf_le_right
  | disj_intro_left _ _ => intro _; exact le_sup_left
  | disj_intro_right _ _ => intro _; exact le_sup_right
  | deMorgan_conj_left φ χ =>
    intro v; simp only [evalFour_neg, evalFour_conj, evalFour_disj]
    cases evalFour v φ <;> cases evalFour v χ <;> decide
  | deMorgan_conj_right φ χ =>
    intro v; simp only [evalFour_neg, evalFour_conj, evalFour_disj]
    cases evalFour v φ <;> cases evalFour v χ <;> decide
  | deMorgan_disj_left φ χ =>
    intro v; simp only [evalFour_neg, evalFour_disj, evalFour_conj]
    cases evalFour v φ <;> cases evalFour v χ <;> decide
  | deMorgan_disj_right φ χ =>
    intro v; simp only [evalFour_neg, evalFour_disj, evalFour_conj]
    cases evalFour v φ <;> cases evalFour v χ <;> decide
  | dne φ =>
    intro v; simp only [evalFour_neg, BelnapFour.neg_neg]; exact le_rfl
  | dni φ =>
    intro v; simp only [evalFour_neg, BelnapFour.neg_neg]; exact le_rfl
  | distrib _ _ _ =>
    intro v
    simp only [evalFour_conj, evalFour_disj]
    exact le_of_eq (inf_sup_left _ _ _)
  | trans _ _ ih₁ ih₂ => exact algEntails_trans ih₁ ih₂
  | conj_intro _ _ ih₁ ih₂ => intro v; exact le_inf (ih₁ v) (ih₂ v)
  | disj_elim _ _ ih₁ ih₂ => intro v; exact sup_le (ih₁ v) (ih₂ v)

end ProofSystem

/-! ### Constructive completeness of $\mathbf{R}_{\mathsf{fde}}$ via DNF/CNF overlap -/

section Completeness

variable {V : Type*}

private inductive Lit (V : Type*) : Type _
  | pos (p : V) : Lit V
  | neg (p : V) : Lit V

private def Lit.dual : Lit V → Lit V
  | .pos p => .neg p
  | .neg p => .pos p

private def Lit.toForm : Lit V → PropositionalFormula V
  | .pos p => .atom p
  | .neg p => .neg (.atom p)

private structure NEList (α : Type*) : Type _ where
  head : α
  tail : List α

private def NEList.toList {α : Type*} (l : NEList α) : List α :=
  l.head :: l.tail

private lemma NEList.toList_ne_nil {α : Type*} (l : NEList α) : l.toList ≠ [] :=
  List.cons_ne_nil l.head l.tail

private def NEList.singleton {α : Type*} (a : α) : NEList α :=
  ⟨a, []⟩

private def NEList.map {α β : Type*} (f : α → β) (l : NEList α) : NEList β :=
  ⟨f l.head, l.tail.map f⟩

private def NEList.append {α : Type*} (l₁ l₂ : NEList α) : NEList α :=
  ⟨l₁.head, l₁.tail ++ l₂.toList⟩

private def NEList.concatMap {α β : Type*} : NEList α → (α → NEList β) → NEList β
  | ⟨a, []⟩, f => f a
  | ⟨a, b :: tl⟩, f => (f a).append (NEList.concatMap ⟨b, tl⟩ f)

private lemma NEList.mem_toList_singleton {α : Type*} {a x : α} :
    x ∈ (NEList.singleton a).toList ↔ x = a :=
  List.mem_singleton

private lemma NEList.mem_toList_map {α β : Type*} {f : α → β} {l : NEList α} {y : β} :
    y ∈ (l.map f).toList ↔ ∃ x ∈ l.toList, f x = y := by
  change y ∈ l.toList.map f ↔ _
  exact List.mem_map

private lemma NEList.mem_toList_append {α : Type*} {l₁ l₂ : NEList α} {x : α} :
    x ∈ (l₁.append l₂).toList ↔ x ∈ l₁.toList ∨ x ∈ l₂.toList := by
  change x ∈ l₁.head :: (l₁.tail ++ l₂.toList) ↔ x ∈ l₁.head :: l₁.tail ∨ x ∈ l₂.toList
  simp only [List.mem_cons, List.mem_append, or_assoc]

private lemma NEList.mem_toList_concatMap {α β : Type*} {l : NEList α} {f : α → NEList β}
    {y : β} :
    y ∈ (l.concatMap f).toList ↔ ∃ x ∈ l.toList, y ∈ (f x).toList := by
  rcases l with ⟨a, tl⟩
  induction tl generalizing a with
  | nil =>
    simp only [NEList.concatMap, NEList.toList, List.mem_singleton, exists_eq_left]
  | cons b tl ih =>
    simp only [NEList.concatMap, NEList.mem_toList_append, ih]
    simp only [NEList.toList, List.mem_cons, exists_eq_or_imp]

private def conjLit (c : NEList (Lit V)) : PropositionalFormula V :=
  PropositionalFormula.conjList (c.map Lit.toForm).toList (c.map Lit.toForm).toList_ne_nil

private def disjLit (c : NEList (Lit V)) : PropositionalFormula V :=
  PropositionalFormula.disjList (c.map Lit.toForm).toList (c.map Lit.toForm).toList_ne_nil

private def dnfForm (L : NEList (NEList (Lit V))) : PropositionalFormula V :=
  PropositionalFormula.disjList (L.map conjLit).toList (L.map conjLit).toList_ne_nil

private def cnfForm (L : NEList (NEList (Lit V))) : PropositionalFormula V :=
  PropositionalFormula.conjList (L.map disjLit).toList (L.map disjLit).toList_ne_nil

private def RFDEEquiv (φ ψ : PropositionalFormula V) : Prop :=
  RFDEProvable φ ψ ∧ RFDEProvable ψ φ

private lemma rfdeEquiv_refl (φ : PropositionalFormula V) : RFDEEquiv φ φ :=
  ⟨rfdeProvable_refl φ, rfdeProvable_refl φ⟩

private lemma rfdeEquiv_trans {φ χ ψ : PropositionalFormula V}
    (h₁ : RFDEEquiv φ χ) (h₂ : RFDEEquiv χ ψ) : RFDEEquiv φ ψ :=
  ⟨.trans h₁.1 h₂.1, .trans h₂.2 h₁.2⟩

private lemma rfdeEquiv_neg {φ ψ : PropositionalFormula V} (h : RFDEEquiv φ ψ) :
    RFDEEquiv (.neg φ) (.neg ψ) :=
  ⟨rfdeProvable_contrapose h.2, rfdeProvable_contrapose h.1⟩

private lemma rfdeEquiv_conj {φ₁ φ₂ ψ₁ ψ₂ : PropositionalFormula V}
    (h₁ : RFDEEquiv φ₁ φ₂) (h₂ : RFDEEquiv ψ₁ ψ₂) :
    RFDEEquiv (.conj φ₁ ψ₁) (.conj φ₂ ψ₂) :=
  ⟨rfdeProvable_conj_congr h₁.1 h₂.1, rfdeProvable_conj_congr h₁.2 h₂.2⟩

private lemma rfdeEquiv_disj {φ₁ φ₂ ψ₁ ψ₂ : PropositionalFormula V}
    (h₁ : RFDEEquiv φ₁ φ₂) (h₂ : RFDEEquiv ψ₁ ψ₂) :
    RFDEEquiv (.disj φ₁ ψ₁) (.disj φ₂ ψ₂) :=
  ⟨rfdeProvable_disj_congr h₁.1 h₂.1, rfdeProvable_disj_congr h₁.2 h₂.2⟩

private lemma rfdeEquiv_conjList_append {α : Type*} (f : α → PropositionalFormula V)
    (l₁ l₂ : NEList α) :
    RFDEEquiv (PropositionalFormula.conjList ((l₁.append l₂).map f).toList
        ((l₁.append l₂).map f).toList_ne_nil)
      (.conj (PropositionalFormula.conjList (l₁.map f).toList (l₁.map f).toList_ne_nil)
        (PropositionalFormula.conjList (l₂.map f).toList (l₂.map f).toList_ne_nil)) := by
  constructor
  · refine .conj_intro ?_ ?_
    · refine rfdeProvable_conjList_intro _ fun θ hθ ↦ ?_
      obtain ⟨x, hx, rfl⟩ := NEList.mem_toList_map.mp hθ
      exact rfdeProvable_conjList_elim _
        (NEList.mem_toList_map.mpr ⟨x, NEList.mem_toList_append.mpr (Or.inl hx), rfl⟩)
    · refine rfdeProvable_conjList_intro _ fun θ hθ ↦ ?_
      obtain ⟨x, hx, rfl⟩ := NEList.mem_toList_map.mp hθ
      exact rfdeProvable_conjList_elim _
        (NEList.mem_toList_map.mpr ⟨x, NEList.mem_toList_append.mpr (Or.inr hx), rfl⟩)
  · refine rfdeProvable_conjList_intro _ fun θ hθ ↦ ?_
    obtain ⟨x, hx, rfl⟩ := NEList.mem_toList_map.mp hθ
    rcases NEList.mem_toList_append.mp hx with hx₁ | hx₂
    · exact .trans (.conj_elim_left _ _)
        (rfdeProvable_conjList_elim _ (NEList.mem_toList_map.mpr ⟨x, hx₁, rfl⟩))
    · exact .trans (.conj_elim_right _ _)
        (rfdeProvable_conjList_elim _ (NEList.mem_toList_map.mpr ⟨x, hx₂, rfl⟩))

private lemma rfdeEquiv_disjList_append {α : Type*} (f : α → PropositionalFormula V)
    (l₁ l₂ : NEList α) :
    RFDEEquiv (PropositionalFormula.disjList ((l₁.append l₂).map f).toList
        ((l₁.append l₂).map f).toList_ne_nil)
      (.disj (PropositionalFormula.disjList (l₁.map f).toList (l₁.map f).toList_ne_nil)
        (PropositionalFormula.disjList (l₂.map f).toList (l₂.map f).toList_ne_nil)) := by
  constructor
  · refine rfdeProvable_disjList_elim _ fun θ hθ ↦ ?_
    obtain ⟨x, hx, rfl⟩ := NEList.mem_toList_map.mp hθ
    rcases NEList.mem_toList_append.mp hx with hx₁ | hx₂
    · exact .trans (rfdeProvable_disjList_intro _ (NEList.mem_toList_map.mpr ⟨x, hx₁, rfl⟩))
        (.disj_intro_left _ _)
    · exact .trans (rfdeProvable_disjList_intro _ (NEList.mem_toList_map.mpr ⟨x, hx₂, rfl⟩))
        (.disj_intro_right _ _)
  · refine .disj_elim ?_ ?_
    · refine rfdeProvable_disjList_elim _ fun θ hθ ↦ ?_
      obtain ⟨x, hx, rfl⟩ := NEList.mem_toList_map.mp hθ
      exact rfdeProvable_disjList_intro _
        (NEList.mem_toList_map.mpr ⟨x, NEList.mem_toList_append.mpr (Or.inl hx), rfl⟩)
    · refine rfdeProvable_disjList_elim _ fun θ hθ ↦ ?_
      obtain ⟨x, hx, rfl⟩ := NEList.mem_toList_map.mp hθ
      exact rfdeProvable_disjList_intro _
        (NEList.mem_toList_map.mpr ⟨x, NEList.mem_toList_append.mpr (Or.inr hx), rfl⟩)

private lemma rfdeProvable_conj_disjList (φ : PropositionalFormula V)
    (L : NEList (PropositionalFormula V))
    {ψ : PropositionalFormula V} (h : ∀ χ ∈ L.toList, RFDEProvable (.conj φ χ) ψ) :
    RFDEProvable (.conj φ (PropositionalFormula.disjList L.toList L.toList_ne_nil)) ψ := by
  rcases L with ⟨a, tl⟩
  induction tl generalizing a with
  | nil => exact h a (List.mem_singleton_self a)
  | cons b tl ih =>
    refine .trans
      (.distrib φ a (PropositionalFormula.disjList (b :: tl) (List.cons_ne_nil b tl))) ?_
    exact .disj_elim (h a (List.mem_cons_self ..))
      (ih b fun χ hχ ↦ h χ (List.mem_cons_of_mem a hχ))

private lemma rfdeProvable_disjList_conj (L : NEList (PropositionalFormula V))
    (φ : PropositionalFormula V)
    {ψ : PropositionalFormula V} (h : ∀ χ ∈ L.toList, RFDEProvable (.conj χ φ) ψ) :
    RFDEProvable (.conj (PropositionalFormula.disjList L.toList L.toList_ne_nil) φ) ψ :=
  .trans (rfdeProvable_conj_comm _ φ)
    (rfdeProvable_conj_disjList φ L fun χ hχ ↦ .trans (rfdeProvable_conj_comm φ χ) (h χ hχ))

private lemma rfdeProvable_conjList_disj (φ : PropositionalFormula V)
    (L : NEList (PropositionalFormula V)) :
    RFDEProvable
      (PropositionalFormula.conjList (L.map (PropositionalFormula.disj φ)).toList
        (L.map (PropositionalFormula.disj φ)).toList_ne_nil)
      (.disj φ (PropositionalFormula.conjList L.toList L.toList_ne_nil)) := by
  rcases L with ⟨a, tl⟩
  induction tl generalizing a with
  | nil => exact rfdeProvable_refl (.disj φ a)
  | cons b tl ih =>
    exact .trans
      (rfdeProvable_conj_congr (rfdeProvable_refl (.disj φ a)) (ih b))
      (rfdeProvable_dual_distrib φ a
        (PropositionalFormula.conjList (b :: tl) (List.cons_ne_nil b tl)))

private lemma rfdeProvable_disj_conjList_distrib (φ : PropositionalFormula V)
    (L : NEList (PropositionalFormula V)) {ψ : PropositionalFormula V}
    (h : ∀ χ ∈ L.toList, RFDEProvable ψ (.disj φ χ)) :
    RFDEProvable ψ (.disj φ (PropositionalFormula.conjList L.toList L.toList_ne_nil)) := by
  refine .trans (rfdeProvable_conjList_intro _ fun θ hθ ↦ ?_) (rfdeProvable_conjList_disj φ L)
  obtain ⟨χ, hχ, rfl⟩ := NEList.mem_toList_map.mp hθ
  exact h χ hχ

private lemma rfdeProvable_conjList_disj_distrib (L : NEList (PropositionalFormula V))
    (φ : PropositionalFormula V) {ψ : PropositionalFormula V}
    (h : ∀ χ ∈ L.toList, RFDEProvable ψ (.disj χ φ)) :
    RFDEProvable ψ (.disj (PropositionalFormula.conjList L.toList L.toList_ne_nil) φ) :=
  .trans (rfdeProvable_disj_conjList_distrib φ L fun χ hχ ↦
      .trans (h χ hχ) (rfdeProvable_disj_comm χ φ))
    (rfdeProvable_disj_comm φ _)

private lemma rfdeEquiv_dnfForm_product (L₁ L₂ : NEList (NEList (Lit V))) :
    RFDEEquiv (dnfForm (L₁.concatMap fun c₁ ↦ L₂.map fun c₂ ↦ c₁.append c₂))
      (.conj (dnfForm L₁) (dnfForm L₂)) := by
  constructor
  · refine rfdeProvable_disjList_elim _ fun θ hθ ↦ ?_
    obtain ⟨c, hc, rfl⟩ := NEList.mem_toList_map.mp hθ
    obtain ⟨c₁, hc₁, hc'⟩ := NEList.mem_toList_concatMap.mp hc
    obtain ⟨c₂, hc₂, rfl⟩ := NEList.mem_toList_map.mp hc'
    refine .trans (rfdeEquiv_conjList_append Lit.toForm c₁ c₂).1 ?_
    exact rfdeProvable_conj_congr
      (rfdeProvable_disjList_intro _ (NEList.mem_toList_map.mpr ⟨c₁, hc₁, rfl⟩))
      (rfdeProvable_disjList_intro _ (NEList.mem_toList_map.mpr ⟨c₂, hc₂, rfl⟩))
  · refine rfdeProvable_disjList_conj (L₁.map conjLit) (dnfForm L₂) fun θ₁ hθ₁ ↦ ?_
    obtain ⟨c₁, hc₁, rfl⟩ := NEList.mem_toList_map.mp hθ₁
    refine rfdeProvable_conj_disjList (conjLit c₁) (L₂.map conjLit) fun θ₂ hθ₂ ↦ ?_
    obtain ⟨c₂, hc₂, rfl⟩ := NEList.mem_toList_map.mp hθ₂
    refine .trans (rfdeEquiv_conjList_append Lit.toForm c₁ c₂).2 ?_
    exact rfdeProvable_disjList_intro _
      (NEList.mem_toList_map.mpr ⟨c₁.append c₂,
        NEList.mem_toList_concatMap.mpr ⟨c₁, hc₁, NEList.mem_toList_map.mpr ⟨c₂, hc₂, rfl⟩⟩, rfl⟩)

private lemma rfdeEquiv_cnfForm_product (L₁ L₂ : NEList (NEList (Lit V))) :
    RFDEEquiv (cnfForm (L₁.concatMap fun c₁ ↦ L₂.map fun c₂ ↦ c₁.append c₂))
      (.disj (cnfForm L₁) (cnfForm L₂)) := by
  constructor
  · refine rfdeProvable_conjList_disj_distrib (L₁.map disjLit) (cnfForm L₂) fun θ₁ hθ₁ ↦ ?_
    obtain ⟨c₁, hc₁, rfl⟩ := NEList.mem_toList_map.mp hθ₁
    refine rfdeProvable_disj_conjList_distrib (disjLit c₁) (L₂.map disjLit) fun θ₂ hθ₂ ↦ ?_
    obtain ⟨c₂, hc₂, rfl⟩ := NEList.mem_toList_map.mp hθ₂
    refine .trans ?_ (rfdeEquiv_disjList_append Lit.toForm c₁ c₂).1
    exact rfdeProvable_conjList_elim _
      (NEList.mem_toList_map.mpr ⟨c₁.append c₂,
        NEList.mem_toList_concatMap.mpr ⟨c₁, hc₁, NEList.mem_toList_map.mpr ⟨c₂, hc₂, rfl⟩⟩, rfl⟩)
  · refine rfdeProvable_conjList_intro _ fun θ hθ ↦ ?_
    obtain ⟨c, hc, rfl⟩ := NEList.mem_toList_map.mp hθ
    obtain ⟨c₁, hc₁, hc'⟩ := NEList.mem_toList_concatMap.mp hc
    obtain ⟨c₂, hc₂, rfl⟩ := NEList.mem_toList_map.mp hc'
    refine .trans ?_ (rfdeEquiv_disjList_append Lit.toForm c₁ c₂).2
    exact rfdeProvable_disj_congr
      (rfdeProvable_conjList_elim _ (NEList.mem_toList_map.mpr ⟨c₁, hc₁, rfl⟩))
      (rfdeProvable_conjList_elim _ (NEList.mem_toList_map.mpr ⟨c₂, hc₂, rfl⟩))

private lemma rfdeEquiv_neg_lit (l : Lit V) : RFDEEquiv (.neg l.toForm) l.dual.toForm := by
  cases l with
  | pos p => exact rfdeEquiv_refl _
  | neg p => exact ⟨.dne (.atom p), .dni (.atom p)⟩

private lemma rfdeEquiv_neg_conjList_map {α : Type*} (f f' : α → PropositionalFormula V)
    (h : α → α) (hfg : ∀ x : α, RFDEEquiv (.neg (f x)) (f' (h x))) (l : NEList α) :
    RFDEEquiv (.neg (PropositionalFormula.conjList (l.map f).toList (l.map f).toList_ne_nil))
      (PropositionalFormula.disjList ((l.map h).map f').toList ((l.map h).map f').toList_ne_nil)
        := by
  rcases l with ⟨a, tl⟩
  induction tl generalizing a with
  | nil => exact hfg a
  | cons b tl ih =>
    refine rfdeEquiv_trans ⟨.deMorgan_conj_left _ _, .deMorgan_conj_right _ _⟩ ?_
    exact rfdeEquiv_disj (hfg a) (ih b)

private lemma rfdeEquiv_neg_disjList_map {α : Type*} (f f' : α → PropositionalFormula V)
    (h : α → α) (hfg : ∀ x : α, RFDEEquiv (.neg (f x)) (f' (h x))) (l : NEList α) :
    RFDEEquiv (.neg (PropositionalFormula.disjList (l.map f).toList (l.map f).toList_ne_nil))
      (PropositionalFormula.conjList ((l.map h).map f').toList ((l.map h).map f').toList_ne_nil)
        := by
  rcases l with ⟨a, tl⟩
  induction tl generalizing a with
  | nil => exact hfg a
  | cons b tl ih =>
    refine rfdeEquiv_trans ⟨.deMorgan_disj_left _ _, .deMorgan_disj_right _ _⟩ ?_
    exact rfdeEquiv_conj (hfg a) (ih b)

private lemma rfdeEquiv_neg_conjLit (c : NEList (Lit V)) :
    RFDEEquiv (.neg (conjLit c)) (disjLit (c.map Lit.dual)) :=
  rfdeEquiv_neg_conjList_map Lit.toForm Lit.toForm Lit.dual rfdeEquiv_neg_lit c

private lemma rfdeEquiv_neg_disjLit (c : NEList (Lit V)) :
    RFDEEquiv (.neg (disjLit c)) (conjLit (c.map Lit.dual)) :=
  rfdeEquiv_neg_disjList_map Lit.toForm Lit.toForm Lit.dual rfdeEquiv_neg_lit c

mutual
  private def dnfClauses : PropositionalFormula V → NEList (NEList (Lit V))
    | .atom p => NEList.singleton (NEList.singleton (.pos p))
    | .neg φ => (cnfClauses φ).map (NEList.map Lit.dual)
    | .conj φ ψ => (dnfClauses φ).concatMap fun c₁ ↦ (dnfClauses ψ).map fun c₂ ↦ c₁.append c₂
    | .disj φ ψ => (dnfClauses φ).append (dnfClauses ψ)

  private def cnfClauses : PropositionalFormula V → NEList (NEList (Lit V))
    | .atom p => NEList.singleton (NEList.singleton (.pos p))
    | .neg φ => (dnfClauses φ).map (NEList.map Lit.dual)
    | .conj φ ψ => (cnfClauses φ).append (cnfClauses ψ)
    | .disj φ ψ => (cnfClauses φ).concatMap fun c₁ ↦ (cnfClauses ψ).map fun c₂ ↦ c₁.append c₂
end

private lemma rfdeEquiv_dnf_and_cnf (φ : PropositionalFormula V) :
    RFDEEquiv φ (dnfForm (dnfClauses φ)) ∧ RFDEEquiv φ (cnfForm (cnfClauses φ)) := by
  induction φ with
  | atom p => exact ⟨rfdeEquiv_refl _, rfdeEquiv_refl _⟩
  | neg φ ih =>
    exact ⟨rfdeEquiv_trans (rfdeEquiv_neg ih.2)
        (rfdeEquiv_neg_conjList_map disjLit conjLit (NEList.map Lit.dual)
          rfdeEquiv_neg_disjLit (cnfClauses φ)),
      rfdeEquiv_trans (rfdeEquiv_neg ih.1)
        (rfdeEquiv_neg_disjList_map conjLit disjLit (NEList.map Lit.dual)
          rfdeEquiv_neg_conjLit (dnfClauses φ))⟩
  | conj φ ψ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · refine rfdeEquiv_trans (rfdeEquiv_conj ih₁.1 ih₂.1) ?_
      exact ⟨(rfdeEquiv_dnfForm_product (dnfClauses φ) (dnfClauses ψ)).2,
        (rfdeEquiv_dnfForm_product (dnfClauses φ) (dnfClauses ψ)).1⟩
    · refine rfdeEquiv_trans (rfdeEquiv_conj ih₁.2 ih₂.2) ?_
      exact ⟨(rfdeEquiv_conjList_append disjLit (cnfClauses φ) (cnfClauses ψ)).2,
        (rfdeEquiv_conjList_append disjLit (cnfClauses φ) (cnfClauses ψ)).1⟩
  | disj φ ψ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · refine rfdeEquiv_trans (rfdeEquiv_disj ih₁.1 ih₂.1) ?_
      exact ⟨(rfdeEquiv_disjList_append conjLit (dnfClauses φ) (dnfClauses ψ)).2,
        (rfdeEquiv_disjList_append conjLit (dnfClauses φ) (dnfClauses ψ)).1⟩
    · refine rfdeEquiv_trans (rfdeEquiv_disj ih₁.2 ih₂.2) ?_
      exact ⟨(rfdeEquiv_cnfForm_product (cnfClauses φ) (cnfClauses ψ)).2,
        (rfdeEquiv_cnfForm_product (cnfClauses φ) (cnfClauses ψ)).1⟩

private lemma exists_lit_overlap_of_algEntails (c d : NEList (Lit V))
    (h : AlgEntails (conjLit c) (disjLit d)) :
    ∃ l, l ∈ c.toList ∧ l ∈ d.toList := by
  classical
  by_contra hoverlap
  push Not at hoverlap
  let v : V → BelnapFour :=
    fun p ↦ BelnapFour.ofBool (decide (Lit.pos p ∈ c.toList)) (decide (Lit.neg p ∈ c.toList))
  have hlit : ∀ l : Lit V, (evalFour v l.toForm).toBoolPair.1 = true ↔ l ∈ c.toList := by
    intro l
    cases l with
    | pos p => simp [v, Lit.toForm]
    | neg p => simp [v, Lit.toForm]
  have hc_pos : (evalFour v (conjLit c)).toBoolPair.1 = true := by
    rw [conjLit, toBoolPair_fst_evalFour_conjList]
    intro θ hθ
    obtain ⟨l, hl, rfl⟩ := NEList.mem_toList_map.mp hθ
    exact (hlit l).mpr hl
  have hd_pos : (evalFour v (disjLit d)).toBoolPair.1 = true :=
    ((BelnapFour.le_iff _ _).mp (h v)).1 hc_pos
  rw [disjLit, toBoolPair_fst_evalFour_disjList] at hd_pos
  obtain ⟨θ, hθ, hθ_pos⟩ := hd_pos
  obtain ⟨l, hl_d, rfl⟩ := NEList.mem_toList_map.mp hθ
  exact hoverlap l ((hlit l).mp hθ_pos) hl_d

/-- **Constructive completeness of $\mathbf{R}_{\mathsf{fde}}$** (Dunn 2000): every algebraically
valid entailment `AlgEntails φ ψ` is provable in `RFDEProvable φ ψ`. -/
theorem rfdeProvable_complete {φ ψ : PropositionalFormula V} (h : AlgEntails φ ψ) :
    RFDEProvable φ ψ := by
  have hdnf := (rfdeEquiv_dnf_and_cnf φ).1
  have hcnf := (rfdeEquiv_dnf_and_cnf ψ).2
  refine .trans hdnf.1 (.trans ?_ hcnf.2)
  refine rfdeProvable_disjList_elim _ fun θ₁ hθ₁ ↦ ?_
  obtain ⟨c, hc, rfl⟩ := NEList.mem_toList_map.mp hθ₁
  refine rfdeProvable_conjList_intro _ fun θ₂ hθ₂ ↦ ?_
  obtain ⟨d, hd, rfl⟩ := NEList.mem_toList_map.mp hθ₂
  have hcd_alg : AlgEntails (conjLit c) (disjLit d) := by
    have h₁ : AlgEntails (conjLit c) φ :=
      rfdeProvable_sound
        (.trans (rfdeProvable_disjList_intro _ (NEList.mem_toList_map.mpr ⟨c, hc, rfl⟩)) hdnf.2)
    have h₂ : AlgEntails ψ (disjLit d) :=
      rfdeProvable_sound
        (.trans hcnf.1 (rfdeProvable_conjList_elim _ (NEList.mem_toList_map.mpr ⟨d, hd, rfl⟩)))
    exact algEntails_trans h₁ (algEntails_trans h h₂)
  obtain ⟨l, hl_c, hl_d⟩ := exists_lit_overlap_of_algEntails c d hcd_alg
  exact .trans
    (rfdeProvable_conjList_elim _ (NEList.mem_toList_map.mpr ⟨l, hl_c, rfl⟩))
    (rfdeProvable_disjList_intro _ (NEList.mem_toList_map.mpr ⟨l, hl_d, rfl⟩))

/-- **Soundness and completeness equivalence for $\mathbf{R}_{\mathsf{fde}}$** with respect to
four-valued algebraic entailment. -/
theorem rfdeProvable_iff_algEntails (φ ψ : PropositionalFormula V) :
    RFDEProvable φ ψ ↔ AlgEntails φ ψ :=
  ⟨rfdeProvable_sound, rfdeProvable_complete⟩

/-- **Soundness and completeness equivalence for $\mathbf{R}_{\mathsf{fde}}$** with respect to
double-valuation Kripke frame entailment across arbitrary world universes `u`. -/
theorem rfdeProvable_iff_frameEntails.{u, v} {V : Type v} (φ ψ : PropositionalFormula V) :
    RFDEProvable φ ψ ↔ FrameEntails.{u, v} φ ψ :=
  (rfdeProvable_iff_algEntails φ ψ).trans (algEntails_iff_frameEntails.{u, v} φ ψ)

end Completeness

/-! ### Absence of tautologies and paraconsistent separation witnesses -/

section SeparationWitnesses

variable {V : Type*}

/-- Belnap–Dunn logic has no designated tautologies: for every formula
`φ : PropositionalFormula V`, the constant-neither valuation makes `φ` non-designated. -/
theorem exists_evalFour_not_isDesignated (φ : PropositionalFormula V) :
    ∃ v : V → BelnapFour, ¬(evalFour v φ).IsDesignated :=
  ⟨fun _ ↦ .n, by rw [evalFour_constN]; exact BelnapFour.not_isDesignated_n⟩

/-- For every formula `φ : PropositionalFormula V`, some valuation assigns `φ` a value distinct from
`BelnapFour.t`. -/
theorem exists_evalFour_ne_top (φ : PropositionalFormula V) :
    ∃ v : V → BelnapFour, evalFour v φ ≠ ⊤ :=
  ⟨fun _ ↦ .n, by rw [evalFour_constN]; decide⟩

/-- Failure of *ex falso quodlibet* (explosion) in `AlgEntails`: for distinct variables `p ≠ q`,
`p ∧ ¬p` does not entail `q`. -/
theorem not_algEntails_exFalso {p q : V} (hpq : p ≠ q) :
    ¬AlgEntails (.conj (.atom p) (.neg (.atom p))) (.atom q) := by
  intro h
  obtain ⟨r, hr⟩ := exists_shared_atom_of_algEntails h
  simp only [Set.mem_inter_iff, PropositionalFormula.atoms_conj, PropositionalFormula.atoms_atom,
    PropositionalFormula.atoms_neg, Set.union_self, Set.mem_singleton_iff] at hr
  exact hpq (hr.1.symm.trans hr.2)

/-- Failure of *ex falso quodlibet* (explosion) in `RFDEProvable`. -/
theorem not_rfdeProvable_exFalso {p q : V} (hpq : p ≠ q) :
    ¬RFDEProvable (.conj (.atom p) (.neg (.atom p))) (.atom q) :=
  mt rfdeProvable_sound (not_algEntails_exFalso hpq)

/-- Failure of *ex falso quodlibet* (explosion) in `FrameEntails`. -/
theorem not_frameEntails_exFalso.{u, v} {V : Type v} {p q : V} (hpq : p ≠ q) :
    ¬FrameEntails.{u, v} (.conj (.atom p) (.neg (.atom p))) (.atom q) :=
  mt (algEntails_iff_frameEntails.{u, v} _ _).mpr (not_algEntails_exFalso hpq)

/-- Failure of modus ponens for material implication `¬p ∨ q` in Belnap–Dunn logic: for `p ≠ q`,
`p ∧ (¬p ∨ q)` does not entail `q` (witnessed by `v p = .b` and `v q = .f`). -/
theorem not_algEntails_modusPonens {p q : V} (hpq : p ≠ q) :
    ¬AlgEntails (.conj (.atom p) (.disj (.neg (.atom p)) (.atom q))) (.atom q) := by
  classical
  intro h
  let v : V → BelnapFour := fun r ↦ if r = p then .b else .f
  have hle := h v
  have hvp : v p = .b := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hvq : v q = .f := ite_eq_right_iff.mpr fun h ↦ absurd h.symm hpq
  simp only [evalFour_conj, evalFour_atom, evalFour_disj, evalFour_neg, hvp, hvq] at hle
  exact absurd hle (by decide)

/-- Failure of excluded middle weakening `p ⊢ q ∨ ¬q` for distinct variables `p ≠ q`. -/
theorem not_algEntails_excludedMiddle {p q : V} (hpq : p ≠ q) :
    ¬AlgEntails (.atom p) (.disj (.atom q) (.neg (.atom q))) := by
  intro h
  obtain ⟨r, hr⟩ := exists_shared_atom_of_algEntails h
  simp only [Set.mem_inter_iff, PropositionalFormula.atoms_atom, PropositionalFormula.atoms_disj,
    PropositionalFormula.atoms_neg, Set.union_self, Set.mem_singleton_iff] at hr
  exact hpq (hr.1.symm.trans hr.2)

end SeparationWitnesses

end BelnapDunnLogic

end PaperLib
