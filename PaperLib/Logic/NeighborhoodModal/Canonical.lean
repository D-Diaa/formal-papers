module

public import PaperLib.Logic.NeighborhoodModal.Defs
public import Mathlib.Data.Finset.Card

import Mathlib.Order.Zorn

/-!
# Classical Modal Logics, Maximally Consistent Sets, and Canonical Neighborhood Models

This module develops classical (non-normal) propositional modal logics, syntactic consequence,
Lindenbaum's extension lemma, canonical neighborhood frames and models, the Truth Lemma, and
strong completeness for classical modal systems over an arbitrary propositional-variable type $K$:

- **Classical modal logics**: `ModalLogic.IsClosed` characterizes sets of modal formulas containing
  all classical Boolean tautologies and closed under modus ponens `(MP)`, uniform substitution
  `(Sub)`, and congruence `(RE)`. The smallest classical modal logic containing an axiom set $A$
  is defined inductively as `ModalLogic.Generated A` (`ofAxioms A`), with `ModalLogic.add L Γ` for
  extensions $L + \Gamma$.
- **Classical tautologies and syntactic consequence**: propositional Boolean evaluations of modal
  formulas (`ModalFormula.propEval`), classical propositional tautologies
  (`ModalFormula.IsTautology`), and local syntactic consequence `ModalLogic.Derives L Γ φ`
  ($\Gamma \vdash_L \varphi$) with the Deduction Theorem and soundness.
- **Consistency, Lindenbaum's lemma, and canonical frames**: `ModalLogic.IsConsistent`,
  `ModalLogic.IsConsistentLogic`, `ModalLogic.IsMCS`, `ModalLogic.exists_mcs_superset`,
  `ModalLogic.MCS L`, proof sets `ModalLogic.proofSet L φ` ($|\varphi|_L$),
  `ModalLogic.IsCanonicalFrame`, the minimal canonical frame `ModalLogic.minCanonicalFrame`, its
  supplementation for monotonic logics (`ModalLogic.isCanonicalFrame_supplement_minCanonicalFrame`),
  and the Truth Lemma `ModalLogic.truthLemma`.
- **Standard systems and strong completeness**: `E`, `E4`, `EC`, `ET`, `EM`, `EMC4`, `EK4`, `S04`,
  canonical frame transitivity/regularity/reflexivity/monotonicity, strong completeness of every
  canonical logic, and the strict inclusion $\mathrm{EK4} \subsetneq \mathrm{EMC4}$.

## Main declarations

- `ModalFormula.IsTautology`, `ModalLogic.IsClosed`, `ModalLogic.Generated`, `ModalLogic.ofAxioms`,
  `ModalLogic.add`, `ModalLogic.Derives`, `ModalLogic.IsConsistent`,
  `ModalLogic.IsConsistentLogic`, `ModalLogic.IsMCS`, `ModalLogic.MCS`, `ModalLogic.proofSet`.
- `ModalLogic.exists_mcs_superset`: Lindenbaum's extension lemma.
- `ModalLogic.proofSet_and`, `ModalLogic.proofSet_neg`, `ModalLogic.proofSet_or`,
  `ModalLogic.proofSet_subset_iff`, `ModalLogic.proofSet_eq_iff`,
  `ModalLogic.IsMCS.mp`, `ModalLogic.IsMCS.mem_of_mem_logic`: canonical MCS lemma.
- `ModalLogic.IsCanonicalFrame`, `ModalLogic.canonicalVal`, `ModalLogic.truthLemma`,
  `ModalLogic.IsCanonical`, `ModalLogic.IsStronglyComplete`, `ModalLogic.IsDeterminedBy`,
  `ModalLogic.HasFMP`, `ModalLogic.stronglyComplete_of_isCanonical`.
- `ModalLogic.minCanonicalFrame`, `ModalLogic.isCanonicalFrame_minCanonicalFrame`,
  `ModalLogic.isCanonicalFrame_supplement_minCanonicalFrame`,
  `ModalLogic.isTransitive_minCanonicalFrame`, `ModalLogic.isRegular_minCanonicalFrame`,
  `ModalLogic.isReflexive_minCanonicalFrame`.
- `ModalLogic.axFour`, `ModalLogic.axT`, `ModalLogic.axM`, `ModalLogic.axC`, `ModalLogic.axK`,
  `ModalLogic.logicE`, `ModalLogic.logicE4`, `ModalLogic.logicEC`, `ModalLogic.logicET`,
  `ModalLogic.logicEM`, `ModalLogic.logicEMC4`, `ModalLogic.logicEK4`, `ModalLogic.logicS04`,
  `ModalLogic.logicEK4_subset_logicEMC4`, `ModalLogic.not_axM_mem_logicEK4`,
  `ModalLogic.not_axC_mem_logicEK4`.
-/

@[expose] public section

universe u w

namespace ModalFormula

variable {K : Type u}

/-- Propositional Boolean valuation of a modal formula, assigning truth values to variables via
`v : K → Bool` and to boxed subformulas via `bBox : ModalFormula K → Bool` (interpreting
$\Diamond \varphi$ dually as $\neg \Box \neg \varphi$). -/
def propEval (v : K → Bool) (bBox : ModalFormula K → Bool) : ModalFormula K → Bool
  | .var k => v k
  | .top => true
  | .bot => false
  | .and φ ψ => propEval v bBox φ && propEval v bBox ψ
  | .or φ ψ => propEval v bBox φ || propEval v bBox ψ
  | .neg φ => !(propEval v bBox φ)
  | .box φ => bBox φ
  | .dia φ => !(bBox φ.neg)

/-- Definitional match expansion of `ModalFormula.propEval`. -/
lemma propEval_def (v : K → Bool) (bBox : ModalFormula K → Bool) (φ : ModalFormula K) :
    φ.propEval v bBox = match φ with
      | .var k => v k | .top => true | .bot => false
      | .and ψ χ => ψ.propEval v bBox && χ.propEval v bBox
      | .or ψ χ => ψ.propEval v bBox || χ.propEval v bBox
      | .neg ψ => !(ψ.propEval v bBox)
      | .box ψ => bBox ψ
      | .dia ψ => !(bBox ψ.neg) := by cases φ <;> rfl

/-- Evaluation of a variable under `propEval`. -/
@[simp, grind =] theorem propEval_var (v : K → Bool) (bBox : ModalFormula K → Bool) (k : K) :
    (var k).propEval v bBox = v k := rfl

/-- Evaluation of $\top$ under `propEval`. -/
@[simp, grind =] theorem propEval_top (v : K → Bool) (bBox : ModalFormula K → Bool) :
    (top : ModalFormula K).propEval v bBox = true := rfl

/-- Evaluation of $\bot$ under `propEval`. -/
@[simp, grind =] theorem propEval_bot (v : K → Bool) (bBox : ModalFormula K → Bool) :
    (bot : ModalFormula K).propEval v bBox = false := rfl

/-- Evaluation of conjunction under `propEval`. -/
@[simp, grind =] theorem propEval_and (v : K → Bool) (bBox : ModalFormula K → Bool)
    (φ ψ : ModalFormula K) :
    (φ.and ψ).propEval v bBox = (φ.propEval v bBox && ψ.propEval v bBox) := rfl

/-- Evaluation of disjunction under `propEval`. -/
@[simp, grind =] theorem propEval_or (v : K → Bool) (bBox : ModalFormula K → Bool)
    (φ ψ : ModalFormula K) :
    (φ.or ψ).propEval v bBox = (φ.propEval v bBox || ψ.propEval v bBox) := rfl

/-- Evaluation of negation under `propEval`. -/
@[simp, grind =] theorem propEval_neg (v : K → Bool) (bBox : ModalFormula K → Bool)
    (φ : ModalFormula K) : φ.neg.propEval v bBox = !(φ.propEval v bBox) := rfl

/-- Evaluation of $\Box \varphi$ under `propEval`. -/
@[simp, grind =] theorem propEval_box (v : K → Bool) (bBox : ModalFormula K → Bool)
    (φ : ModalFormula K) : φ.box.propEval v bBox = bBox φ := rfl

/-- Evaluation of $\Diamond \varphi$ under `propEval`. -/
@[simp, grind =] theorem propEval_dia (v : K → Bool) (bBox : ModalFormula K → Bool)
    (φ : ModalFormula K) : φ.dia.propEval v bBox = !(bBox φ.neg) := rfl

/-- Evaluation of derived implication under `propEval`. -/
@[simp, grind =] theorem propEval_nbhdImp (v : K → Bool) (bBox : ModalFormula K → Bool)
    (φ ψ : ModalFormula K) :
    (φ.nbhdImp ψ).propEval v bBox = (!(φ.propEval v bBox) || ψ.propEval v bBox) := rfl

/-- Evaluation of derived biconditional under `propEval`. -/
@[simp, grind =] theorem propEval_iff (v : K → Bool) (bBox : ModalFormula K → Bool)
    (φ ψ : ModalFormula K) :
    (φ.iff ψ).propEval v bBox = (φ.propEval v bBox == ψ.propEval v bBox) := by
  rw [iff_def, propEval_and, propEval_nbhdImp, propEval_nbhdImp]
  cases φ.propEval v bBox <;> cases ψ.propEval v bBox <;> rfl

/-- A modal formula is a *classical propositional tautology* if it evaluates to `true` under every
Boolean assignment to propositional variables and boxed subformulas (with $\Diamond \varphi$
abbreviating $\neg \Box \neg \varphi$). -/
def IsTautology (φ : ModalFormula K) : Prop :=
  ∀ (v : K → Bool) (bBox : ModalFormula K → Bool), φ.propEval v bBox = true

/-- Definitional expansion of `ModalFormula.IsTautology`. -/
lemma isTautology_def (φ : ModalFormula K) :
    φ.IsTautology =
      ∀ (v : K → Bool) (bBox : ModalFormula K → Bool), φ.propEval v bBox = true := rfl

/-- Characterization of `ModalFormula.IsTautology`. -/
@[simp, grind =] theorem isTautology_iff {φ : ModalFormula K} :
    φ.IsTautology ↔ ∀ (v : K → Bool) (bBox : ModalFormula K → Bool), φ.propEval v bBox = true :=
  Iff.rfl

/-- Every classical tautology is valid on every neighborhood frame. -/
theorem IsTautology.nbhdValidOnFrame {W : Type w} {φ : ModalFormula K} (h : φ.IsTautology)
    (F : NeighborhoodFrame W) : φ.NbhdValidOnFrame F := by
  classical
  intro V w
  let v : K → Bool := fun k ↦ decide (w ∈ V k)
  let bBox : ModalFormula K → Bool := fun ψ ↦ decide (w ∈ F.box (ψ.nbhdTruthSet F V))
  have hagree : ∀ ψ : ModalFormula K, ψ.propEval v bBox = true ↔ ψ.NbhdSatisfies F V w := by
    intro ψ
    induction ψ with
    | var k => simp [v]
    | top => simp
    | bot => simp
    | and ψ₁ ψ₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | or ψ₁ ψ₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | neg ψ₁ ih =>
      simp only [propEval_neg, Bool.not_eq_true', nbhdSatisfies_neg]
      rw [← ih, Bool.eq_false_iff]
    | box ψ₁ => simp [bBox]
    | dia ψ₁ =>
      simp only [propEval_dia, Bool.not_eq_true', nbhdSatisfies_dia, bBox, decide_eq_false_iff_not]
      rfl
  exact (hagree φ).mp (h v bBox)

/-- Substitution preserves classical propositional tautologies. -/
theorem IsTautology.subst {φ : ModalFormula K} (h : φ.IsTautology) (σ : K → ModalFormula K) :
    (φ.subst σ).IsTautology := by
  intro v bBox
  have heval : ∀ ψ : ModalFormula K,
      (ψ.subst σ).propEval v bBox =
        ψ.propEval (fun k ↦ (σ k).propEval v bBox) (fun χ ↦ bBox (χ.subst σ)) := by
    intro ψ
    induction ψ with
    | var _ | top | bot => rfl
    | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | neg _ ih => simp [ih]
    | box _ => rfl
    | dia _ => rfl
  rw [heval φ]
  exact h _ _

/-- Modus ponens preserves classical propositional tautologies. -/
theorem IsTautology.mp {φ ψ : ModalFormula K} (h1 : (φ.nbhdImp ψ).IsTautology)
    (h2 : φ.IsTautology) : ψ.IsTautology := by
  intro v bBox
  have := h1 v bBox
  rw [propEval_nbhdImp, h2 v bBox] at this
  simpa using this

/-- Finite conjunction $\bigwedge_{\varphi \in l} \varphi$ evaluated by `propEval`. -/
theorem propEval_conjList (v : K → Bool) (bBox : ModalFormula K → Bool)
    (l : List (ModalFormula K)) :
    (conjList l).propEval v bBox = true ↔ ∀ φ ∈ l, φ.propEval v bBox = true := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]

/-- Satisfaction of `ModalFormula.conjList` in a neighborhood model. -/
theorem nbhdSatisfies_conjList {W : Type w} {F : NeighborhoodFrame W} {V : K → Set W} {w : W}
    (l : List (ModalFormula K)) :
    (conjList l).NbhdSatisfies F V w ↔ ∀ φ ∈ l, φ.NbhdSatisfies F V w := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]

/-- Satisfaction of `ModalFormula.disjList` in a neighborhood model. -/
theorem nbhdSatisfies_disjList {W : Type w} {F : NeighborhoodFrame W} {V : K → Set W} {w : W}
    (l : List (ModalFormula K)) :
    (disjList l).NbhdSatisfies F V w ↔ ∃ φ ∈ l, φ.NbhdSatisfies F V w := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]

end ModalFormula

/-! ### Classical Modal Logics and Syntactic Consequence -/

namespace ModalLogic

variable {K : Type u}

/-- A set of modal formulas `L : Set (ModalFormula K)` is a *classical modal logic* if it contains
all classical propositional tautologies and is closed under modus ponens `(MP)`, uniform
substitution `(Sub)`, and congruence `(RE)`. -/
structure IsClosed (L : Set (ModalFormula K)) : Prop where
  /-- Contains all classical propositional tautologies. -/
  taut : ∀ {φ : ModalFormula K}, φ.IsTautology → φ ∈ L
  /-- Closed under modus ponens `(MP)`. -/
  mp : ∀ {φ ψ : ModalFormula K}, φ.nbhdImp ψ ∈ L → φ ∈ L → ψ ∈ L
  /-- Closed under uniform substitution `(Sub)`. -/
  subst : ∀ {φ : ModalFormula K} (σ : K → ModalFormula K), φ ∈ L → φ.subst σ ∈ L
  /-- Closed under congruence `(RE)`. -/
  re : ∀ {φ ψ : ModalFormula K}, φ.iff ψ ∈ L → φ.box.iff ψ.box ∈ L

/-- The smallest classical modal logic generated by an axiom set `A : Set (ModalFormula K)`. -/
inductive Generated (A : Set (ModalFormula K)) : ModalFormula K → Prop
  /-- Axiom inclusion. -/
  | ax {φ : ModalFormula K} (h : φ ∈ A) : Generated A φ
  /-- Classical propositional tautology. -/
  | taut {φ : ModalFormula K} (h : φ.IsTautology) : Generated A φ
  /-- Modus ponens `(MP)`. -/
  | mp {φ ψ : ModalFormula K} : Generated A (φ.nbhdImp ψ) → Generated A φ → Generated A ψ
  /-- Uniform substitution `(Sub)`. -/
  | subst {φ : ModalFormula K} (σ : K → ModalFormula K) : Generated A φ → Generated A (φ.subst σ)
  /-- Congruence `(RE)`. -/
  | re {φ ψ : ModalFormula K} : Generated A (φ.iff ψ) → Generated A (φ.box.iff ψ.box)

/-- The set of theorems `{φ | Generated A φ}` generated by an axiom set `A`. -/
def ofAxioms (A : Set (ModalFormula K)) : Set (ModalFormula K) := {φ | Generated A φ}

/-- Definitional expansion of `ModalLogic.ofAxioms`. -/
lemma ofAxioms_def (A : Set (ModalFormula K)) : ofAxioms A = {φ | Generated A φ} := rfl

/-- Membership in `ofAxioms A` is equivalent to `Generated A φ`. -/
@[simp, grind =] theorem mem_ofAxioms_iff {A : Set (ModalFormula K)} {φ : ModalFormula K} :
    φ ∈ ofAxioms A ↔ Generated A φ := Iff.rfl

/-- `ofAxioms A` is a classical modal logic. -/
theorem isClosed_ofAxioms (A : Set (ModalFormula K)) : IsClosed (ofAxioms A) where
  taut h := .taut h
  mp h1 h2 := .mp h1 h2
  subst σ h := .subst σ h
  re h := .re h

/-- `A ⊆ ofAxioms A`. -/
theorem subset_ofAxioms (A : Set (ModalFormula K)) : A ⊆ ofAxioms A := fun _ h ↦ .ax h

/-- `ofAxioms A` is the least classical modal logic containing `A`. -/
theorem ofAxioms_subset {A L : Set (ModalFormula K)} (hL : IsClosed L) (hA : A ⊆ L) :
    ofAxioms A ⊆ L := by
  intro φ hφ
  induction hφ with
  | ax h => exact hA h
  | taut h => exact hL.taut h
  | mp _ _ ih1 ih2 => exact hL.mp ih1 ih2
  | subst σ _ ih => exact hL.subst σ ih
  | re _ ih => exact hL.re ih

/-- Monotonicity of `ofAxioms`. -/
theorem ofAxioms_mono {A B : Set (ModalFormula K)} (h : A ⊆ B) : ofAxioms A ⊆ ofAxioms B :=
  ofAxioms_subset (isClosed_ofAxioms B) (h.trans (subset_ofAxioms B))

/-- If `L` is already closed, `ofAxioms L = L`. -/
theorem ofAxioms_eq_self {L : Set (ModalFormula K)} (hL : IsClosed L) : ofAxioms L = L :=
  Set.Subset.antisymm (ofAxioms_subset hL Set.Subset.rfl) (subset_ofAxioms L)

/-- The logic `L + Γ`: the smallest classical modal logic containing `L ∪ Γ`. -/
def add (L Γ : Set (ModalFormula K)) : Set (ModalFormula K) := ofAxioms (L ∪ Γ)

/-- Definitional expansion of `ModalLogic.add`. -/
lemma add_def (L Γ : Set (ModalFormula K)) : add L Γ = ofAxioms (L ∪ Γ) := rfl

/-- `L + Γ` is a classical modal logic. -/
theorem isClosed_add (L Γ : Set (ModalFormula K)) : IsClosed (add L Γ) :=
  isClosed_ofAxioms (L ∪ Γ)

/-- `L ⊆ add L Γ`. -/
theorem subset_add_left (L Γ : Set (ModalFormula K)) : L ⊆ add L Γ :=
  Set.subset_union_left.trans (subset_ofAxioms (L ∪ Γ))

/-- `Γ ⊆ add L Γ`. -/
theorem subset_add_right (L Γ : Set (ModalFormula K)) : Γ ⊆ add L Γ :=
  Set.subset_union_right.trans (subset_ofAxioms (L ∪ Γ))

/-- The set of formulas valid on every frame in a class `P` is a classical modal logic. -/
theorem isClosed_frameValid
    (P : ∀ (W : Type w) [Nonempty W], NeighborhoodFrame W → Prop) :
    IsClosed {φ : ModalFormula K |
      ∀ (W : Type w) [Nonempty W] (F : NeighborhoodFrame W), P W F → φ.NbhdValidOnFrame F} where
  taut h _ _ F _ := h.nbhdValidOnFrame F
  mp h1 h2 W _ F hP := (h1 W F hP).mp (h2 W F hP)
  subst σ h W _ F hP := (h W F hP).subst σ
  re h W _ F hP := (h W F hP).re

/-- Soundness of `ofAxioms A` with respect to any frame validating every axiom in `A`. -/
theorem nbhdValidOnFrame_of_mem_ofAxioms {W : Type w} {F : NeighborhoodFrame W}
    {A : Set (ModalFormula K)} (hA : ∀ ψ ∈ A, ψ.NbhdValidOnFrame F) {φ : ModalFormula K}
    (hφ : φ ∈ ofAxioms A) : φ.NbhdValidOnFrame F := by
  induction hφ with
  | ax h => exact hA _ h
  | taut h => exact h.nbhdValidOnFrame F
  | mp _ _ ih1 ih2 => exact ih1.mp ih2
  | subst σ _ ih => exact ih.subst σ
  | re _ ih => exact ih.re

/-! #### Basic Propositional Helpers inside Any Classical Modal Logic -/

/-- Reflexivity of implication in any closed logic: $\vdash_L \varphi \to \varphi$. -/
theorem IsClosed.imp_refl {L : Set (ModalFormula K)} (hL : IsClosed L) (φ : ModalFormula K) :
    φ.nbhdImp φ ∈ L := hL.taut fun v b ↦ by
  simp only [ModalFormula.propEval_nbhdImp]; cases φ.propEval v b <;> rfl

/-- Transitivity of implication in any closed logic. -/
theorem IsClosed.imp_trans {L : Set (ModalFormula K)} (hL : IsClosed L)
    {φ ψ χ : ModalFormula K} (h1 : φ.nbhdImp ψ ∈ L) (h2 : ψ.nbhdImp χ ∈ L) :
    φ.nbhdImp χ ∈ L := by
  have ht : ((φ.nbhdImp ψ).nbhdImp ((ψ.nbhdImp χ).nbhdImp (φ.nbhdImp χ))).IsTautology := by
    intro v b; simp only [ModalFormula.propEval_nbhdImp]
    cases φ.propEval v b <;> cases ψ.propEval v b <;> cases χ.propEval v b <;> rfl
  exact hL.mp (hL.mp (hL.taut ht) h1) h2

/-- Introduction of biconditional from both implications in any closed logic. -/
theorem IsClosed.iff_intro {L : Set (ModalFormula K)} (hL : IsClosed L)
    {φ ψ : ModalFormula K} (h1 : φ.nbhdImp ψ ∈ L) (h2 : ψ.nbhdImp φ ∈ L) :
    φ.iff ψ ∈ L := by
  have ht : ((φ.nbhdImp ψ).nbhdImp ((ψ.nbhdImp φ).nbhdImp (φ.iff ψ))).IsTautology := by
    intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_iff]
    cases φ.propEval v b <;> cases ψ.propEval v b <;> rfl
  exact hL.mp (hL.mp (hL.taut ht) h1) h2

/-- Left elimination of biconditional in any closed logic. -/
theorem IsClosed.iff_mp {L : Set (ModalFormula K)} (hL : IsClosed L)
    {φ ψ : ModalFormula K} (h : φ.iff ψ ∈ L) : φ.nbhdImp ψ ∈ L := by
  have ht : ((φ.iff ψ).nbhdImp (φ.nbhdImp ψ)).IsTautology := by
    intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_iff]
    cases φ.propEval v b <;> cases ψ.propEval v b <;> rfl
  exact hL.mp (hL.taut ht) h

/-- Right elimination of biconditional in any closed logic. -/
theorem IsClosed.iff_mpr {L : Set (ModalFormula K)} (hL : IsClosed L)
    {φ ψ : ModalFormula K} (h : φ.iff ψ ∈ L) : ψ.nbhdImp φ ∈ L := by
  have ht : ((φ.iff ψ).nbhdImp (ψ.nbhdImp φ)).IsTautology := by
    intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_iff]
    cases φ.propEval v b <;> cases ψ.propEval v b <;> rfl
  exact hL.mp (hL.taut ht) h

/-- Introduction of conjunction in any closed logic. -/
theorem IsClosed.and_intro {L : Set (ModalFormula K)} (hL : IsClosed L)
    {φ ψ : ModalFormula K} (h1 : φ ∈ L) (h2 : ψ ∈ L) : φ.and ψ ∈ L := by
  have ht : (φ.nbhdImp (ψ.nbhdImp (φ.and ψ))).IsTautology := by
    intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
    cases φ.propEval v b <;> cases ψ.propEval v b <;> rfl
  exact hL.mp (hL.mp (hL.taut ht) h1) h2

/-- Left projection of conjunction in any closed logic. -/
theorem IsClosed.and_left {L : Set (ModalFormula K)} (hL : IsClosed L)
    {φ ψ : ModalFormula K} (h : φ.and ψ ∈ L) : φ ∈ L := by
  have ht : ((φ.and ψ).nbhdImp φ).IsTautology := by
    intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
    cases φ.propEval v b <;> cases ψ.propEval v b <;> rfl
  exact hL.mp (hL.taut ht) h

/-- Right projection of conjunction in any closed logic. -/
theorem IsClosed.and_right {L : Set (ModalFormula K)} (hL : IsClosed L)
    {φ ψ : ModalFormula K} (h : φ.and ψ ∈ L) : ψ ∈ L := by
  have ht : ((φ.and ψ).nbhdImp ψ).IsTautology := by
    intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
    cases φ.propEval v b <;> cases ψ.propEval v b <;> rfl
  exact hL.mp (hL.taut ht) h

/-! #### Local Syntactic Consequence $\Gamma \vdash_L \varphi$ -/

/-- Local syntactic consequence $\Gamma \vdash_L \varphi$ over a logic `L`: there exists a finite
list of premises `l` from `Γ` such that $(\bigwedge l \to \varphi) \in L$. -/
def Derives (L Γ : Set (ModalFormula K)) (φ : ModalFormula K) : Prop :=
  ∃ l : List (ModalFormula K), (∀ ψ ∈ l, ψ ∈ Γ) ∧ (ModalFormula.conjList l).nbhdImp φ ∈ L

/-- Definitional expansion of `ModalLogic.Derives`. -/
lemma derives_def (L Γ : Set (ModalFormula K)) (φ : ModalFormula K) :
    Derives L Γ φ =
      ∃ l : List (ModalFormula K), (∀ ψ ∈ l, ψ ∈ Γ) ∧
        (ModalFormula.conjList l).nbhdImp φ ∈ L := rfl

/-- Unfolding characterization of `ModalLogic.Derives`. -/
@[simp, grind =] theorem derives_iff {L Γ : Set (ModalFormula K)} {φ : ModalFormula K} :
    Derives L Γ φ ↔
      ∃ l : List (ModalFormula K), (∀ ψ ∈ l, ψ ∈ Γ) ∧
        (ModalFormula.conjList l).nbhdImp φ ∈ L := Iff.rfl

/-- Every theorem of a closed logic `L` is derivable from any premise set `Γ`. -/
theorem derives_of_mem_logic {L : Set (ModalFormula K)} (hL : IsClosed L)
    (Γ : Set (ModalFormula K)) {φ : ModalFormula K} (hφ : φ ∈ L) : Derives L Γ φ := by
  refine ⟨[], by simp, ?_⟩
  have ht : (φ.nbhdImp (ModalFormula.top.nbhdImp φ)).IsTautology := by
    intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_top]
    cases φ.propEval v b <;> rfl
  exact hL.mp (hL.taut ht) hφ

/-- Deriving from `∅` in a closed logic is equivalent to membership in `L`. -/
theorem derives_empty_iff {L : Set (ModalFormula K)} (hL : IsClosed L) {φ : ModalFormula K} :
    Derives L ∅ φ ↔ φ ∈ L := by
  constructor
  · rintro ⟨l, hl, hmem⟩
    cases l with
    | nil => exact hL.mp hmem (hL.taut fun _ _ ↦ rfl)
    | cons a _ => exact False.elim (hl a List.mem_cons_self)
  · exact derives_of_mem_logic hL ∅

/-- Every premise in `Γ` is derivable from `Γ`. -/
theorem derives_of_mem {L : Set (ModalFormula K)} (hL : IsClosed L)
    {Γ : Set (ModalFormula K)} {φ : ModalFormula K} (hφ : φ ∈ Γ) : Derives L Γ φ := by
  refine ⟨[φ], fun _ h ↦ (List.mem_singleton.mp h) ▸ hφ, ?_⟩
  exact hL.taut fun v b ↦ by
    simp only [ModalFormula.conjList_cons, ModalFormula.conjList_nil,
      ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and, ModalFormula.propEval_top]
    cases φ.propEval v b <;> rfl

/-- Monotonicity of `Derives` in the premise set. -/
theorem Derives.mono {L Γ Δ : Set (ModalFormula K)} {φ : ModalFormula K}
    (h : Derives L Γ φ) (hsub : Γ ⊆ Δ) : Derives L Δ φ := by
  rcases h with ⟨l, hl, hmem⟩
  exact ⟨l, fun ψ hψ ↦ hsub (hl ψ hψ), hmem⟩

private lemma taut_conjList_append_imp_left (l₁ l₂ : List (ModalFormula K)) :
    ((ModalFormula.conjList (l₁ ++ l₂)).nbhdImp (ModalFormula.conjList l₁)).IsTautology := by
  intro v b
  by_cases h1 : (ModalFormula.conjList (l₁ ++ l₂)).propEval v b = true
  · have hall := (ModalFormula.propEval_conjList v b (l₁ ++ l₂)).mp h1
    have h2 := (ModalFormula.propEval_conjList v b l₁).mpr
      fun ψ hψ ↦ hall ψ (List.mem_append_left l₂ hψ)
    simp [h1, h2]
  · simp [Bool.eq_false_iff.mpr h1]

private lemma taut_conjList_append_imp_right (l₁ l₂ : List (ModalFormula K)) :
    ((ModalFormula.conjList (l₁ ++ l₂)).nbhdImp (ModalFormula.conjList l₂)).IsTautology := by
  intro v b
  by_cases h1 : (ModalFormula.conjList (l₁ ++ l₂)).propEval v b = true
  · have hall := (ModalFormula.propEval_conjList v b (l₁ ++ l₂)).mp h1
    have h2 := (ModalFormula.propEval_conjList v b l₂).mpr
      fun ψ hψ ↦ hall ψ (List.mem_append_right l₁ hψ)
    simp [h1, h2]
  · simp [Bool.eq_false_iff.mpr h1]

/-- Modus ponens for local syntactic consequence `Derives`. -/
theorem Derives.mp {L : Set (ModalFormula K)} (hL : IsClosed L) {Γ : Set (ModalFormula K)}
    {φ ψ : ModalFormula K} (h1 : Derives L Γ (φ.nbhdImp ψ)) (h2 : Derives L Γ φ) :
    Derives L Γ ψ := by
  rcases h1 with ⟨l₁, hl₁, hm₁⟩
  rcases h2 with ⟨l₂, hl₂, hm₂⟩
  refine ⟨l₁ ++ l₂, fun χ hχ ↦ (List.mem_append.mp hχ).elim (hl₁ χ) (hl₂ χ), ?_⟩
  have h1' : (ModalFormula.conjList (l₁ ++ l₂)).nbhdImp (φ.nbhdImp ψ) ∈ L :=
    hL.imp_trans (hL.taut (taut_conjList_append_imp_left l₁ l₂)) hm₁
  have h2' : (ModalFormula.conjList (l₁ ++ l₂)).nbhdImp φ ∈ L :=
    hL.imp_trans (hL.taut (taut_conjList_append_imp_right l₁ l₂)) hm₂
  have ht : (((ModalFormula.conjList (l₁ ++ l₂)).nbhdImp (φ.nbhdImp ψ)).nbhdImp
      (((ModalFormula.conjList (l₁ ++ l₂)).nbhdImp φ).nbhdImp
        ((ModalFormula.conjList (l₁ ++ l₂)).nbhdImp ψ))).IsTautology := by
    intro v b; simp only [ModalFormula.propEval_nbhdImp]
    cases (ModalFormula.conjList (l₁ ++ l₂)).propEval v b <;>
      cases φ.propEval v b <;> cases ψ.propEval v b <;> rfl
  exact hL.mp (hL.mp (hL.taut ht) h1') h2'

/-- Deduction theorem for `Derives`: `insert φ Γ ⊢_L ψ ↔ Γ ⊢_L φ → ψ`. -/
theorem derives_insert_iff {L : Set (ModalFormula K)} (hL : IsClosed L)
    (Γ : Set (ModalFormula K)) (φ ψ : ModalFormula K) :
    Derives L (insert φ Γ) ψ ↔ Derives L Γ (φ.nbhdImp ψ) := by
  classical
  constructor
  · rintro ⟨l, hl, hmem⟩
    let l' := l.filter (fun χ ↦ decide (χ ≠ φ))
    refine ⟨l', fun χ hχ ↦ ?_, ?_⟩
    · have hmem' := List.mem_filter.mp hχ
      have hne : χ ≠ φ := by simpa using hmem'.2
      exact (Set.mem_insert_iff.mp (hl χ hmem'.1)).resolve_left hne
    · have ht : (((ModalFormula.conjList l).nbhdImp ψ).nbhdImp
          ((ModalFormula.conjList l').nbhdImp (φ.nbhdImp ψ))).IsTautology := by
        intro v b
        simp only [ModalFormula.propEval_nbhdImp]
        by_cases hcl' : (ModalFormula.conjList l').propEval v b = true
        · by_cases hφ : φ.propEval v b = true
          · have hcl : (ModalFormula.conjList l).propEval v b = true := by
              rw [ModalFormula.propEval_conjList]
              intro χ hχ
              by_cases hχφ : χ = φ
              · exact hχφ ▸ hφ
              · exact (ModalFormula.propEval_conjList v b l').mp hcl' χ
                  (List.mem_filter.mpr ⟨hχ, by simpa using hχφ⟩)
            rw [hcl, hcl', hφ]
            cases ψ.propEval v b <;> rfl
          · rw [Bool.eq_false_iff.mpr hφ]; simp
        · rw [Bool.eq_false_iff.mpr hcl']; simp
      exact hL.mp (hL.taut ht) hmem
  · intro h
    exact (h.mono (Set.subset_insert φ Γ)).mp hL (derives_of_mem hL (Set.mem_insert φ Γ))

/-- Soundness of local syntactic consequence `Derives` with respect to any frame class validating
`L`. -/
theorem Derives.nbhdEntails {L : Set (ModalFormula K)}
    {P : ∀ (W : Type w) [Nonempty W], NeighborhoodFrame W → Prop}
    (hsound : ∀ (W : Type w) [Nonempty W] (F : NeighborhoodFrame W), P W F →
      ∀ ψ ∈ L, ψ.NbhdValidOnFrame F)
    {Γ : Set (ModalFormula K)} {φ : ModalFormula K} (h : Derives L Γ φ) :
    ModalFormula.NbhdEntails P Γ φ := by
  rcases h with ⟨l, hl, hmem⟩
  intro W _ F hP V w hw
  have hval := hsound W F hP _ hmem V w
  have hconj : (ModalFormula.conjList l).NbhdSatisfies F V w :=
    (ModalFormula.nbhdSatisfies_conjList l).mpr fun ψ hψ ↦ hw ψ (hl ψ hψ)
  exact (ModalFormula.nbhdSatisfies_nbhdImp.mp hval) hconj

/-! #### Consistency, Maximal Consistent Sets, and Lindenbaum's Extension Lemma -/

/-- A set of formulas `Γ` is *$L$-consistent* if `Γ ⊬_L ⊥`. -/
def IsConsistent (L Γ : Set (ModalFormula K)) : Prop := ¬ Derives L Γ .bot

/-- Definitional expansion of `ModalLogic.IsConsistent`. -/
lemma isConsistent_def (L Γ : Set (ModalFormula K)) :
    IsConsistent L Γ = ¬ Derives L Γ .bot := rfl

/-- Characterization of `ModalLogic.IsConsistent`. -/
@[simp, grind =] theorem isConsistent_iff {L Γ : Set (ModalFormula K)} :
    IsConsistent L Γ ↔ ¬ Derives L Γ .bot := Iff.rfl

/-- A logic `L` is *consistent* if `⊥ ∉ L` (equivalently `IsConsistent L ∅`). -/
def IsConsistentLogic (L : Set (ModalFormula K)) : Prop := ModalFormula.bot ∉ L

/-- Definitional expansion of `ModalLogic.IsConsistentLogic`. -/
lemma isConsistentLogic_def (L : Set (ModalFormula K)) :
    IsConsistentLogic L = (ModalFormula.bot ∉ L) := rfl

/-- For a closed logic `L`, `IsConsistentLogic L ↔ IsConsistent L ∅`. -/
theorem isConsistentLogic_iff_isConsistent_empty {L : Set (ModalFormula K)} (hL : IsClosed L) :
    IsConsistentLogic L ↔ IsConsistent L ∅ := by
  rw [isConsistentLogic_def, isConsistent_iff, derives_empty_iff hL]

/-- Ex falso for `Derives`: `Derives L Γ ⊥` implies `Derives L Γ φ` for every `φ`. -/
theorem Derives.efq {L : Set (ModalFormula K)} (hL : IsClosed L) {Γ : Set (ModalFormula K)}
    (h : Derives L Γ .bot) (φ : ModalFormula K) : Derives L Γ φ := by
  have ht : ((ModalFormula.bot : ModalFormula K).nbhdImp φ).IsTautology := fun _ _ ↦ rfl
  exact (derives_of_mem_logic hL Γ (hL.taut ht)).mp hL h

/-- `¬ Derives L Γ φ ↔ IsConsistent L (insert φ.neg Γ)` in any closed logic `L`. -/
theorem not_derives_iff_isConsistent_insert_neg {L : Set (ModalFormula K)} (hL : IsClosed L)
    (Γ : Set (ModalFormula K)) (φ : ModalFormula K) :
    ¬ Derives L Γ φ ↔ IsConsistent L (insert φ.neg Γ) := by
  rw [isConsistent_iff, derives_insert_iff hL]
  constructor
  · intro hnot hbot
    have ht : ((φ.neg.nbhdImp .bot).nbhdImp φ).IsTautology := by
      intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_neg,
        ModalFormula.propEval_bot]
      cases φ.propEval v b <;> rfl
    exact hnot ((derives_of_mem_logic hL Γ (hL.taut ht)).mp hL hbot)
  · intro hcons hφ
    have ht : (φ.nbhdImp (φ.neg.nbhdImp .bot)).IsTautology := by
      intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_neg,
        ModalFormula.propEval_bot]
      cases φ.propEval v b <;> rfl
    exact hcons ((derives_of_mem_logic hL Γ (hL.taut ht)).mp hL hφ)

/-- A set `Γ` is a *maximal $L$-consistent set* (`L-MCS`) if it is $L$-consistent and has no
strictly larger $L$-consistent superset. -/
def IsMCS (L Γ : Set (ModalFormula K)) : Prop :=
  IsConsistent L Γ ∧ ∀ Δ : Set (ModalFormula K), Γ ⊆ Δ → IsConsistent L Δ → Δ = Γ

/-- Definitional expansion of `ModalLogic.IsMCS`. -/
lemma isMCS_def (L Γ : Set (ModalFormula K)) :
    IsMCS L Γ = (IsConsistent L Γ ∧
      ∀ Δ : Set (ModalFormula K), Γ ⊆ Δ → IsConsistent L Δ → Δ = Γ) := rfl

/-- Characterization of `ModalLogic.IsMCS`. -/
@[simp, grind =] theorem isMCS_iff {L Γ : Set (ModalFormula K)} :
    IsMCS L Γ ↔ IsConsistent L Γ ∧
      ∀ Δ : Set (ModalFormula K), Γ ⊆ Δ → IsConsistent L Δ → Δ = Γ := Iff.rfl

private lemma exists_mem_chain_of_list_subset_sUnion {β : Type*} {c : Set (Set β)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (l : List β) (hl : ∀ x ∈ l, x ∈ ⋃₀ c) :
    ∃ U ∈ c, ∀ x ∈ l, x ∈ U := by
  induction l with
  | nil =>
    rcases hne with ⟨U, hU⟩
    exact ⟨U, hU, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons a tl ih =>
    rcases hl a List.mem_cons_self with ⟨U₁, hU₁, haU₁⟩
    rcases ih (fun x hx ↦ hl x (List.mem_cons_of_mem a hx)) with ⟨U₂, hU₂, htlU₂⟩
    rcases hc.directedOn U₁ hU₁ U₂ hU₂ with ⟨W, hW, hU₁W, hU₂W⟩
    exact ⟨W, hW, fun x hx ↦ (List.mem_cons.mp hx).elim
      (fun hEq ↦ hEq ▸ hU₁W haU₁) (fun hxtl ↦ hU₂W (htlU₂ x hxtl))⟩

/-- Lindenbaum's Extension Lemma: every $L$-consistent set `Γ` extends to a maximal
$L$-consistent set `Δ ⊇ Γ`. -/
theorem exists_mcs_superset {L Γ : Set (ModalFormula K)} (hcons : IsConsistent L Γ) :
    ∃ Δ : Set (ModalFormula K), Γ ⊆ Δ ∧ IsMCS L Δ := by
  let S : Set (Set (ModalFormula K)) := {Δ | Γ ⊆ Δ ∧ IsConsistent L Δ}
  have hZorn : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc
    by_cases hne : c.Nonempty
    · refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
      · rcases hne with ⟨s₀, hs₀⟩
        exact (hcS hs₀).1.trans (Set.subset_sUnion_of_mem hs₀)
      · rintro ⟨l, hl, hmem⟩
        rcases exists_mem_chain_of_list_subset_sUnion hc hne l hl with ⟨U, hUc, hU⟩
        exact (hcS hUc).2 ⟨l, hU, hmem⟩
    · refine ⟨Γ, ⟨Set.Subset.rfl, hcons⟩, fun s hs ↦ False.elim (hne ⟨s, hs⟩)⟩
  obtain ⟨M, ⟨hΓM, hMcons⟩, hmax⟩ := zorn_subset S hZorn
  refine ⟨M, hΓM, hMcons, fun Δ hMΔ hΔcons ↦ ?_⟩
  exact Set.Subset.antisymm (hmax ⟨hΓM.trans hMΔ, hΔcons⟩ hMΔ) hMΔ

/-- Deductive closure of any `L-MCS`: if `Γ ⊢_L φ`, then `φ ∈ Γ`. -/
theorem IsMCS.mem_of_derives {L : Set (ModalFormula K)} (hL : IsClosed L)
    {Γ : Set (ModalFormula K)} (hΓ : IsMCS L Γ) {φ : ModalFormula K} (hφ : Derives L Γ φ) :
    φ ∈ Γ := by
  have hcons : IsConsistent L (insert φ Γ) := by
    intro hbot
    have himp : Derives L Γ (φ.nbhdImp .bot) := (derives_insert_iff hL Γ φ .bot).mp hbot
    exact hΓ.1 (himp.mp hL hφ)
  have heq : insert φ Γ = Γ := hΓ.2 (insert φ Γ) (Set.subset_insert φ Γ) hcons
  exact heq ▸ Set.mem_insert φ Γ

/-- Every theorem of `L` belongs to every `L-MCS`. -/
theorem IsMCS.mem_of_mem_logic {L : Set (ModalFormula K)} (hL : IsClosed L)
    {Γ : Set (ModalFormula K)} (hΓ : IsMCS L Γ) {φ : ModalFormula K} (hφ : φ ∈ L) :
    φ ∈ Γ := hΓ.mem_of_derives hL (derives_of_mem_logic hL Γ hφ)

/-- Modus ponens inside any `L-MCS`. -/
theorem IsMCS.mp {L : Set (ModalFormula K)} (hL : IsClosed L) {Γ : Set (ModalFormula K)}
    (hΓ : IsMCS L Γ) {φ ψ : ModalFormula K} (h1 : φ.nbhdImp ψ ∈ Γ) (h2 : φ ∈ Γ) : ψ ∈ Γ :=
  hΓ.mem_of_derives hL ((derives_of_mem hL h1).mp hL (derives_of_mem hL h2))

/-- Negation completeness of any `L-MCS`: `φ.neg ∈ Γ ↔ φ ∉ Γ`. -/
theorem IsMCS.neg_mem_iff {L : Set (ModalFormula K)} (hL : IsClosed L) {Γ : Set (ModalFormula K)}
    (hΓ : IsMCS L Γ) (φ : ModalFormula K) : φ.neg ∈ Γ ↔ φ ∉ Γ := by
  constructor
  · intro hneg hpos
    have ht : (φ.nbhdImp (φ.neg.nbhdImp .bot)).IsTautology := by
      intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_neg,
        ModalFormula.propEval_bot]
      cases φ.propEval v b <;> rfl
    have hbot : ModalFormula.bot ∈ Γ :=
      hΓ.mp hL (hΓ.mp hL (hΓ.mem_of_mem_logic hL (hL.taut ht)) hpos) hneg
    exact hΓ.1 (derives_of_mem hL hbot)
  · intro hnot
    have hnotd : ¬ Derives L Γ φ := fun hd ↦ hnot (hΓ.mem_of_derives hL hd)
    have hcons : IsConsistent L (insert φ.neg Γ) :=
      (not_derives_iff_isConsistent_insert_neg hL Γ φ).mp hnotd
    have heq : insert φ.neg Γ = Γ := hΓ.2 (insert φ.neg Γ) (Set.subset_insert _ Γ) hcons
    exact heq ▸ Set.mem_insert φ.neg Γ

/-- Conjunction characterization inside any `L-MCS`. -/
theorem IsMCS.and_mem_iff {L : Set (ModalFormula K)} (hL : IsClosed L) {Γ : Set (ModalFormula K)}
    (hΓ : IsMCS L Γ) (φ ψ : ModalFormula K) : φ.and ψ ∈ Γ ↔ φ ∈ Γ ∧ ψ ∈ Γ := by
  constructor
  · intro h
    have ht1 : ((φ.and ψ).nbhdImp φ).IsTautology := by
      intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
      cases φ.propEval v b <;> cases ψ.propEval v b <;> rfl
    have ht2 : ((φ.and ψ).nbhdImp ψ).IsTautology := by
      intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
      cases φ.propEval v b <;> cases ψ.propEval v b <;> rfl
    exact ⟨hΓ.mp hL (hΓ.mem_of_mem_logic hL (hL.taut ht1)) h,
      hΓ.mp hL (hΓ.mem_of_mem_logic hL (hL.taut ht2)) h⟩
  · rintro ⟨h1, h2⟩
    have ht : (φ.nbhdImp (ψ.nbhdImp (φ.and ψ))).IsTautology := by
      intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
      cases φ.propEval v b <;> cases ψ.propEval v b <;> rfl
    exact hΓ.mp hL (hΓ.mp hL (hΓ.mem_of_mem_logic hL (hL.taut ht)) h1) h2

/-- Disjunction characterization inside any `L-MCS`. -/
theorem IsMCS.or_mem_iff {L : Set (ModalFormula K)} (hL : IsClosed L) {Γ : Set (ModalFormula K)}
    (hΓ : IsMCS L Γ) (φ ψ : ModalFormula K) : φ.or ψ ∈ Γ ↔ φ ∈ Γ ∨ ψ ∈ Γ := by
  constructor
  · intro h
    by_cases hφ : φ ∈ Γ
    · exact Or.inl hφ
    · right
      have hneg : φ.neg ∈ Γ := (hΓ.neg_mem_iff hL φ).mpr hφ
      have ht : ((φ.or ψ).nbhdImp (φ.neg.nbhdImp ψ)).IsTautology := by
        intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_or,
          ModalFormula.propEval_neg]
        cases φ.propEval v b <;> cases ψ.propEval v b <;> rfl
      exact hΓ.mp hL (hΓ.mp hL (hΓ.mem_of_mem_logic hL (hL.taut ht)) h) hneg
  · rintro (h | h)
    · have ht : (φ.nbhdImp (φ.or ψ)).IsTautology := by
        intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_or]
        cases φ.propEval v b <;> cases ψ.propEval v b <;> rfl
      exact hΓ.mp hL (hΓ.mem_of_mem_logic hL (hL.taut ht)) h
    · have ht : (ψ.nbhdImp (φ.or ψ)).IsTautology := by
        intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_or]
        cases φ.propEval v b <;> cases ψ.propEval v b <;> rfl
      exact hΓ.mp hL (hΓ.mem_of_mem_logic hL (hL.taut ht)) h

/-- Implication characterization inside any `L-MCS`. -/
theorem IsMCS.nbhdImp_mem_iff {L : Set (ModalFormula K)} (hL : IsClosed L)
    {Γ : Set (ModalFormula K)} (hΓ : IsMCS L Γ) (φ ψ : ModalFormula K) :
    φ.nbhdImp ψ ∈ Γ ↔ (φ ∈ Γ → ψ ∈ Γ) := by
  rw [ModalFormula.nbhdImp_def, hΓ.or_mem_iff hL, hΓ.neg_mem_iff hL, imp_iff_not_or]

/-- $\top$ belongs to every `L-MCS`. -/
theorem IsMCS.top_mem {L : Set (ModalFormula K)} (hL : IsClosed L) {Γ : Set (ModalFormula K)}
    (hΓ : IsMCS L Γ) : (ModalFormula.top : ModalFormula K) ∈ Γ :=
  hΓ.mem_of_mem_logic hL (hL.taut fun _ _ ↦ rfl)

/-- $\bot$ belongs to no `L-MCS`. -/
theorem IsMCS.bot_notMem {L : Set (ModalFormula K)} (hL : IsClosed L) {Γ : Set (ModalFormula K)}
    (hΓ : IsMCS L Γ) : (ModalFormula.bot : ModalFormula K) ∉ Γ :=
  fun hbot ↦ hΓ.1 (derives_of_mem hL hbot)

/-! ### Canonical World Carrier, Proof Sets, and Canonical Frames -/

/-- The type `MCS L` of maximal $L$-consistent sets of formulas. -/
abbrev MCS (L : Set (ModalFormula K)) : Type u := {Γ : Set (ModalFormula K) // IsMCS L Γ}

/-- Whenever `L` is closed and consistent, `MCS L` is nonempty. -/
theorem nonempty_mcs_of_isConsistentLogic {L : Set (ModalFormula K)} (hL : IsClosed L)
    (hcons : IsConsistentLogic L) : Nonempty (MCS L) := by
  obtain ⟨Γ, _, hΓ⟩ := exists_mcs_superset ((isConsistentLogic_iff_isConsistent_empty hL).mp hcons)
  exact ⟨⟨Γ, hΓ⟩⟩

/-- Proof set $|\varphi|_L = \{\Gamma \in W_L \mid \varphi \in \Gamma\}$ of a formula $\varphi$. -/
def proofSet (L : Set (ModalFormula K)) (φ : ModalFormula K) : Set (MCS L) :=
  {Γ : MCS L | φ ∈ Γ.1}

/-- Definitional expansion of `ModalLogic.proofSet`. -/
lemma proofSet_def (L : Set (ModalFormula K)) (φ : ModalFormula K) :
    proofSet L φ = {Γ : MCS L | φ ∈ Γ.1} := rfl

/-- Membership characterization of `ModalLogic.proofSet`. -/
@[simp, grind =] theorem mem_proofSet_iff {L : Set (ModalFormula K)} {φ : ModalFormula K}
    {Γ : MCS L} : Γ ∈ proofSet L φ ↔ φ ∈ Γ.1 := Iff.rfl

/-- Proof set of conjunction equals the intersection of proof sets:
$|\varphi \land \psi|_L = |\varphi|_L \cap |\psi|_L$. -/
theorem proofSet_and {L : Set (ModalFormula K)} (hL : IsClosed L) (φ ψ : ModalFormula K) :
    proofSet L (φ.and ψ) = proofSet L φ ∩ proofSet L ψ := by
  ext Γ; exact Γ.2.and_mem_iff hL φ ψ

/-- Proof set of negation equals the complement of the proof set:
$|\neg \varphi|_L = W_L \setminus |\varphi|_L$. -/
theorem proofSet_neg {L : Set (ModalFormula K)} (hL : IsClosed L) (φ : ModalFormula K) :
    proofSet L φ.neg = (proofSet L φ)ᶜ := by
  ext Γ; exact Γ.2.neg_mem_iff hL φ

/-- Proof set of disjunction equals the union of proof sets:
$|\varphi \lor \psi|_L = |\varphi|_L \cup |\psi|_L$. -/
theorem proofSet_or {L : Set (ModalFormula K)} (hL : IsClosed L) (φ ψ : ModalFormula K) :
    proofSet L (φ.or ψ) = proofSet L φ ∪ proofSet L ψ := by
  ext Γ; exact Γ.2.or_mem_iff hL φ ψ

/-- Proof set of $\top$ is `Set.univ`. -/
theorem proofSet_top {L : Set (ModalFormula K)} (hL : IsClosed L) :
    proofSet L (ModalFormula.top : ModalFormula K) = Set.univ := by
  ext Γ; simp [Γ.2.top_mem hL]

/-- Proof set of $\bot$ is `∅`. -/
theorem proofSet_bot {L : Set (ModalFormula K)} (hL : IsClosed L) :
    proofSet L (ModalFormula.bot : ModalFormula K) = ∅ := by
  ext Γ; simp [Γ.2.bot_notMem hL]

/-- Proof-set inclusion characterizes theoremhood of implication:
$|\varphi|_L \subseteq |\psi|_L \iff (\varphi \to \psi) \in L$. -/
theorem proofSet_subset_iff {L : Set (ModalFormula K)} (hL : IsClosed L) (φ ψ : ModalFormula K) :
    proofSet L φ ⊆ proofSet L ψ ↔ φ.nbhdImp ψ ∈ L := by
  constructor
  · intro hsub
    by_contra hnot
    have hnotd : ¬ Derives L ∅ (φ.nbhdImp ψ) := by rwa [derives_empty_iff hL]
    have hcons : IsConsistent L {(φ.nbhdImp ψ).neg} := by
      simpa using (not_derives_iff_isConsistent_insert_neg hL ∅ (φ.nbhdImp ψ)).mp hnotd
    obtain ⟨Γ, hΓsub, hΓmcs⟩ := exists_mcs_superset hcons
    have hneg : (φ.nbhdImp ψ).neg ∈ Γ := hΓsub rfl
    have hnotimp : φ.nbhdImp ψ ∉ Γ := fun h ↦ (hΓmcs.neg_mem_iff hL _).mp hneg h
    have hφ : φ ∈ Γ := by
      by_contra hφnot
      exact hnotimp ((hΓmcs.nbhdImp_mem_iff hL φ ψ).mpr fun h ↦ False.elim (hφnot h))
    have hψ : ψ ∈ Γ := hsub (a := ⟨Γ, hΓmcs⟩) hφ
    exact hnotimp ((hΓmcs.nbhdImp_mem_iff hL φ ψ).mpr fun _ ↦ hψ)
  · intro himp Γ hφ
    exact Γ.2.mp hL (Γ.2.mem_of_mem_logic hL himp) hφ

/-- Proof-set equality characterizes theoremhood of biconditional:
$|\varphi|_L = |\psi|_L \iff (\varphi \leftrightarrow \psi) \in L$. -/
theorem proofSet_eq_iff {L : Set (ModalFormula K)} (hL : IsClosed L) (φ ψ : ModalFormula K) :
    proofSet L φ = proofSet L ψ ↔ φ.iff ψ ∈ L := by
  rw [Set.Subset.antisymm_iff, proofSet_subset_iff hL, proofSet_subset_iff hL]
  exact ⟨fun ⟨h1, h2⟩ ↦ hL.iff_intro h1 h2, fun h ↦ ⟨hL.iff_mp h, hL.iff_mpr h⟩⟩

/-- Canonical valuation $V_L(p) = |p|_L$ on `MCS L`. -/
def canonicalVal (L : Set (ModalFormula K)) (k : K) : Set (MCS L) := proofSet L (.var k)

/-- Definitional expansion of `ModalLogic.canonicalVal`. -/
lemma canonicalVal_def (L : Set (ModalFormula K)) (k : K) :
    canonicalVal L k = proofSet L (.var k) := rfl

/-- Membership characterization for `ModalLogic.canonicalVal`. -/
@[simp, grind =] theorem mem_canonicalVal_iff {L : Set (ModalFormula K)} {k : K} {Γ : MCS L} :
    Γ ∈ canonicalVal L k ↔ ModalFormula.var k ∈ Γ.1 := Iff.rfl

/-- A neighborhood frame `F : NeighborhoodFrame (MCS L)` is a *canonical frame* for `L` if
$\bm{\Box}_L |\varphi|_L = |\Box \varphi|_L$ for every formula $\varphi$. -/
def IsCanonicalFrame (L : Set (ModalFormula K)) (F : NeighborhoodFrame (MCS L)) : Prop :=
  ∀ φ : ModalFormula K, F.box (proofSet L φ) = proofSet L φ.box

/-- Definitional expansion of `ModalLogic.IsCanonicalFrame`. -/
lemma isCanonicalFrame_def (L : Set (ModalFormula K)) (F : NeighborhoodFrame (MCS L)) :
    IsCanonicalFrame L F = ∀ φ : ModalFormula K, F.box (proofSet L φ) = proofSet L φ.box := rfl

/-- Characterization of `ModalLogic.IsCanonicalFrame`. -/
@[simp, grind =] theorem isCanonicalFrame_iff {L : Set (ModalFormula K)}
    {F : NeighborhoodFrame (MCS L)} :
    IsCanonicalFrame L F ↔ ∀ φ : ModalFormula K, F.box (proofSet L φ) = proofSet L φ.box := Iff.rfl

/-- Truth Lemma for canonical neighborhood models: for any closed logic `L`, any canonical frame
`F` for `L`, and any formula $\varphi$, $|\varphi|_{(F, V_L)} = |\varphi|_L$. -/
theorem truthLemma {L : Set (ModalFormula K)} (hL : IsClosed L) {F : NeighborhoodFrame (MCS L)}
    (hF : IsCanonicalFrame L F) (φ : ModalFormula K) :
    φ.nbhdTruthSet F (canonicalVal L) = proofSet L φ := by
  induction φ with
  | var k => rfl
  | top => exact (proofSet_top hL).symm
  | bot => exact (proofSet_bot hL).symm
  | and ψ χ ih₁ ih₂ => rw [ModalFormula.nbhdTruthSet_and, ih₁, ih₂, proofSet_and hL]
  | or ψ χ ih₁ ih₂ => rw [ModalFormula.nbhdTruthSet_or, ih₁, ih₂, proofSet_or hL]
  | neg ψ ih => rw [ModalFormula.nbhdTruthSet_neg, ih, proofSet_neg hL]
  | box ψ ih => rw [ModalFormula.nbhdTruthSet_box, ih, hF ψ]
  | dia ψ ih =>
    rw [ModalFormula.nbhdTruthSet_dia, ih, ← proofSet_neg hL, hF ψ.neg, ← proofSet_neg hL]
    ext Γ
    simp only [mem_proofSet_iff]
    have ht : (ψ.dia.iff ψ.neg.box.neg).IsTautology := by
      intro v b; simp only [ModalFormula.propEval_iff, ModalFormula.propEval_dia,
        ModalFormula.propEval_neg, ModalFormula.propEval_box]
      cases b ψ.neg <;> rfl
    have heq := (proofSet_eq_iff hL ψ.dia ψ.neg.box.neg).mpr (hL.taut ht)
    exact (Set.ext_iff.mp heq Γ).symm

/-- A logic `L` is *strongly complete* with respect to a frame class `P` if for every
`Γ : Set (ModalFormula K)` and `φ : ModalFormula K`, `Γ ⊨_P φ → Γ ⊢_L φ`. -/
def IsStronglyComplete (L : Set (ModalFormula K))
    (P : ∀ (W : Type u) [Nonempty W], NeighborhoodFrame W → Prop) : Prop :=
  ∀ (Γ : Set (ModalFormula K)) (φ : ModalFormula K),
    ModalFormula.NbhdEntails P Γ φ → Derives L Γ φ

/-- Definitional expansion of `ModalLogic.IsStronglyComplete`. -/
lemma isStronglyComplete_def (L : Set (ModalFormula K))
    (P : ∀ (W : Type u) [Nonempty W], NeighborhoodFrame W → Prop) :
    IsStronglyComplete L P =
      (∀ (Γ : Set (ModalFormula K)) (φ : ModalFormula K),
        ModalFormula.NbhdEntails P Γ φ → Derives L Γ φ) := rfl

/-- A logic `L` is *determined* by a frame class `P` if its theorems are exactly the formulas
valid on every frame in `P`. -/
def IsDeterminedBy (L : Set (ModalFormula K))
    (P : ∀ (W : Type w) [Nonempty W], NeighborhoodFrame W → Prop) : Prop :=
  ∀ φ : ModalFormula K, φ ∈ L ↔
    ∀ (W : Type w) [Nonempty W] (F : NeighborhoodFrame W), P W F → φ.NbhdValidOnFrame F

/-- Definitional expansion of `ModalLogic.IsDeterminedBy`. -/
lemma isDeterminedBy_def (L : Set (ModalFormula K))
    (P : ∀ (W : Type w) [Nonempty W], NeighborhoodFrame W → Prop) :
    IsDeterminedBy L P =
      (∀ φ : ModalFormula K, φ ∈ L ↔
        ∀ (W : Type w) [Nonempty W] (F : NeighborhoodFrame W), P W F → φ.NbhdValidOnFrame F) :=
  rfl

/-- A logic `L` has the *finite model property* (FMP) if there exists a class of finite nonempty
frames determining `L`. -/
def HasFMP (L : Set (ModalFormula K)) : Prop :=
  ∃ P : ∀ (W : Type) [Nonempty W], NeighborhoodFrame W → Prop,
    (∀ (W : Type) [Nonempty W] (F : NeighborhoodFrame W), P W F → Finite W) ∧
    IsDeterminedBy L P

/-- Definitional expansion of `ModalLogic.HasFMP`. -/
lemma hasFMP_def (L : Set (ModalFormula K)) :
    HasFMP L =
      (∃ P : ∀ (W : Type) [Nonempty W], NeighborhoodFrame W → Prop,
        (∀ (W : Type) [Nonempty W] (F : NeighborhoodFrame W), P W F → Finite W) ∧
        IsDeterminedBy L P) := rfl

/-- A logic `L` is *canonical* if it possesses a canonical frame validating every theorem of `L`. -/
def IsCanonical (L : Set (ModalFormula K)) : Prop :=
  ∃ F : NeighborhoodFrame (MCS L), IsCanonicalFrame L F ∧ ∀ φ ∈ L, φ.NbhdValidOnFrame F

/-- Definitional expansion of `ModalLogic.IsCanonical`. -/
lemma isCanonical_def (L : Set (ModalFormula K)) :
    IsCanonical L =
      (∃ F : NeighborhoodFrame (MCS L), IsCanonicalFrame L F ∧ ∀ φ ∈ L, φ.NbhdValidOnFrame F) :=
  rfl

/-- Strong completeness from membership of a canonical frame in a frame class `P`: if `L` is closed
and consistent and admits a canonical frame `F` satisfying `P (MCS L) F`, then `L` is strongly
complete with respect to `P`. -/
theorem isStronglyComplete_of_canonical_mem {L : Set (ModalFormula K)} (hL : IsClosed L)
    (hcons : IsConsistentLogic L)
    {P : ∀ (W : Type u) [Nonempty W], NeighborhoodFrame W → Prop}
    (F : NeighborhoodFrame (MCS L)) (hcan : IsCanonicalFrame L F)
    (hP : have : Nonempty (MCS L) := nonempty_mcs_of_isConsistentLogic hL hcons; P (MCS L) F) :
    IsStronglyComplete L P := by
  intro Γ φ hent
  by_contra hnot
  have hcons' : IsConsistent L (insert φ.neg Γ) :=
    (not_derives_iff_isConsistent_insert_neg hL Γ φ).mp hnot
  obtain ⟨Δ, hΔsub, hΔmcs⟩ := exists_mcs_superset hcons'
  have : Nonempty (MCS L) := nonempty_mcs_of_isConsistentLogic hL hcons
  have hsatΓ : ∀ ψ ∈ Γ, ψ.NbhdSatisfies F (canonicalVal L) ⟨Δ, hΔmcs⟩ := by
    intro ψ hψ
    rw [ModalFormula.nbhdSatisfies_iff, truthLemma hL hcan ψ]
    exact hΔsub (Set.mem_insert_of_mem _ hψ)
  have hsatφ : φ.NbhdSatisfies F (canonicalVal L) ⟨Δ, hΔmcs⟩ :=
    hent (MCS L) F hP (canonicalVal L) ⟨Δ, hΔmcs⟩ hsatΓ
  rw [ModalFormula.nbhdSatisfies_iff, truthLemma hL hcan φ] at hsatφ
  have hneg : φ.neg ∈ Δ := hΔsub (Set.mem_insert _ _)
  exact (hΔmcs.neg_mem_iff hL φ).mp hneg hsatφ

/-- Every consistent closed canonical logic is strongly complete with respect to the class of
frames validating `L`. -/
theorem stronglyComplete_of_isCanonical {L : Set (ModalFormula K)} (hL : IsClosed L)
    (hcons : IsConsistentLogic L) (hcan : IsCanonical L) :
    IsStronglyComplete L (fun _ _ F ↦ ∀ ψ ∈ L, ψ.NbhdValidOnFrame F) := by
  rcases hcan with ⟨F, hFcan, hFval⟩
  exact isStronglyComplete_of_canonical_mem hL hcons F hFcan hFval

/-! ### Minimal Canonical Frame and Supplementation -/

/-- The minimal canonical frame $F^-_L = (W_L, \bm{\Box}^-_L)$ of a logic `L`:
$\bm{\Box}^-_L X = |\Box \varphi|_L$ if $X = |\varphi|_L$ for some $\varphi$, and $\emptyset$
otherwise. -/
noncomputable def minCanonicalFrame (L : Set (ModalFormula K)) : NeighborhoodFrame (MCS L) where
  box X := by
    classical
    exact if h : ∃ φ : ModalFormula K, proofSet L φ = X then
      proofSet L (Classical.choose h).box
    else ∅

/-- Evaluation of `(minCanonicalFrame L).box` on a proof set $|\varphi|_L$ for any closed logic
`L`: $\bm{\Box}^-_L |\varphi|_L = |\Box \varphi|_L$. -/
theorem minCanonicalFrame_box_proofSet {L : Set (ModalFormula K)} (hL : IsClosed L)
    (φ : ModalFormula K) :
    (minCanonicalFrame L).box (proofSet L φ) = proofSet L φ.box := by
  classical
  have hex : ∃ ψ : ModalFormula K, proofSet L ψ = proofSet L φ := ⟨φ, rfl⟩
  have hdef : (minCanonicalFrame L).box (proofSet L φ) = proofSet L (Classical.choose hex).box := by
    simp only [minCanonicalFrame, hex, ↓reduceDIte]
  rw [hdef]
  have hψ : proofSet L (Classical.choose hex) = proofSet L φ := Classical.choose_spec hex
  have hiff : (Classical.choose hex).iff φ ∈ L := (proofSet_eq_iff hL _ _).mp hψ
  exact (proofSet_eq_iff hL _ _).mpr (hL.re hiff)

/-- Characterization of membership in `(minCanonicalFrame L).box X` for a closed logic `L`. -/
theorem mem_minCanonicalFrame_box_iff {L : Set (ModalFormula K)} (hL : IsClosed L)
    {X : Set (MCS L)} {Γ : MCS L} :
    Γ ∈ (minCanonicalFrame L).box X ↔
      ∃ φ : ModalFormula K, proofSet L φ = X ∧ Γ ∈ proofSet L φ.box := by
  classical
  constructor
  · intro h
    by_cases hex : ∃ φ : ModalFormula K, proofSet L φ = X
    · refine ⟨Classical.choose hex, Classical.choose_spec hex, ?_⟩
      simpa only [minCanonicalFrame, hex, ↓reduceDIte] using h
    · simp only [minCanonicalFrame, hex, ↓reduceDIte] at h
      exact False.elim h
  · rintro ⟨φ, rfl, hφ⟩
    rwa [minCanonicalFrame_box_proofSet hL φ]

/-- The minimal canonical frame $F^-_L$ is a canonical frame for every closed logic `L`. -/
theorem isCanonicalFrame_minCanonicalFrame {L : Set (ModalFormula K)} (hL : IsClosed L) :
    IsCanonicalFrame L (minCanonicalFrame L) :=
  minCanonicalFrame_box_proofSet hL

/-! ### Standard Classical Modal Logics: E, E4, EC, ET, EM, EMC4, EK4, S04 -/

section StandardLogics

/-- Axiom $(4)$: $\Box p \to \Box \Box p$. -/
def axFour (p : K) : ModalFormula K := (ModalFormula.var p).box.nbhdImp (ModalFormula.var p).box.box

/-- Axiom $(\mathrm{T})$: $\Box p \to p$. -/
def axT (p : K) : ModalFormula K := (ModalFormula.var p).box.nbhdImp (ModalFormula.var p)

/-- Axiom $(\mathrm{M})$: $\Box(p \land q) \to (\Box p \land \Box q)$. -/
def axM (p q : K) : ModalFormula K :=
  ((ModalFormula.var p).and (ModalFormula.var q)).box.nbhdImp
    ((ModalFormula.var p).box.and (ModalFormula.var q).box)

/-- Axiom $(\mathrm{C})$: $(\Box p \land \Box q) \to \Box(p \land q)$. -/
def axC (p q : K) : ModalFormula K :=
  ((ModalFormula.var p).box.and (ModalFormula.var q).box).nbhdImp
    ((ModalFormula.var p).and (ModalFormula.var q)).box

/-- Axiom $(\mathrm{K})$: $\Box(p \to q) \to (\Box p \to \Box q)$. -/
def axK (p q : K) : ModalFormula K :=
  ((ModalFormula.var p).nbhdImp (ModalFormula.var q)).box.nbhdImp
    ((ModalFormula.var p).box.nbhdImp (ModalFormula.var q).box)

/-- The minimal classical modal logic $\mathrm{E}$ over variable type `K`. -/
def logicE (K : Type u) : Set (ModalFormula K) := ofAxioms ∅

/-- $\mathrm{E}$ is a closed modal logic. -/
theorem isClosed_logicE (K : Type u) : IsClosed (logicE K) := isClosed_ofAxioms ∅

/-- $\mathrm{E4} = \mathrm{E} + (4)$ over `ℕ`-indexed propositional variables. -/
def logicE4 : Set (ModalFormula ℕ) := ofAxioms {axFour 0}

/-- $\mathrm{EC} = \mathrm{E} + (\mathrm{C})$ over `ℕ`-indexed propositional variables. -/
def logicEC : Set (ModalFormula ℕ) := ofAxioms {axC 0 1}

/-- $\mathrm{ET} = \mathrm{E} + (\mathrm{T})$ over `ℕ`-indexed propositional variables. -/
def logicET : Set (ModalFormula ℕ) := ofAxioms {axT 0}

/-- $\mathrm{EM} = \mathrm{E} + (\mathrm{M})$ over `ℕ`-indexed propositional variables. -/
def logicEM : Set (ModalFormula ℕ) := ofAxioms {axM 0 1}

/-- $\mathrm{EMC4} = \mathrm{E4} + \mathrm{M} + \mathrm{C}$ over `ℕ`-indexed variables. -/
def logicEMC4 : Set (ModalFormula ℕ) := ofAxioms {axFour 0, axM 0 1, axC 0 1}

/-- $\mathrm{EK4} = \mathrm{E4} + \mathrm{K}$ over `ℕ`-indexed variables. -/
def logicEK4 : Set (ModalFormula ℕ) := ofAxioms {axFour 0, axK 0 1}

/-- $\mathrm{S04} = \mathrm{E4} + \mathrm{T} + \mathrm{M}$ over `ℕ`-indexed variables. -/
def logicS04 : Set (ModalFormula ℕ) := ofAxioms {axFour 0, axT 0, axM 0 1}

/-- `logicE4` is closed. -/
theorem isClosed_logicE4 : IsClosed logicE4 := isClosed_ofAxioms _

/-- `logicEC` is closed. -/
theorem isClosed_logicEC : IsClosed logicEC := isClosed_ofAxioms _

/-- `logicET` is closed. -/
theorem isClosed_logicET : IsClosed logicET := isClosed_ofAxioms _

/-- `logicEM` is closed. -/
theorem isClosed_logicEM : IsClosed logicEM := isClosed_ofAxioms _

/-- `logicEMC4` is closed. -/
theorem isClosed_logicEMC4 : IsClosed logicEMC4 := isClosed_ofAxioms _

/-- `logicEK4` is closed. -/
theorem isClosed_logicEK4 : IsClosed logicEK4 := isClosed_ofAxioms _

/-- `logicS04` is closed. -/
theorem isClosed_logicS04 : IsClosed logicS04 := isClosed_ofAxioms _

/-- `logicE4` consists of formulas generated by `{axFour 0}`. -/
lemma logicE4_def : logicE4 = ofAxioms {axFour 0} := rfl

/-- `logicEMC4` consists of formulas generated by `{axFour 0, axM 0 1, axC 0 1}`. -/
lemma logicEMC4_def : logicEMC4 = ofAxioms {axFour 0, axM 0 1, axC 0 1} := rfl

/-- `logicS04` consists of formulas generated by `{axFour 0, axT 0, axM 0 1}`. -/
lemma logicS04_def : logicS04 = ofAxioms {axFour 0, axT 0, axM 0 1} := rfl

/-- Frame validity criterion for `logicE4`. -/
theorem nbhdValidOnFrame_of_mem_logicE4 {W : Type*} {F : NeighborhoodFrame W}
    (h4 : (axFour 0).NbhdValidOnFrame F) {φ : ModalFormula ℕ} (hφ : φ ∈ logicE4) :
    φ.NbhdValidOnFrame F :=
  nbhdValidOnFrame_of_mem_ofAxioms (by rintro _ rfl; exact h4) hφ

/-- Frame validity criterion for `logicEMC4`. -/
theorem nbhdValidOnFrame_of_mem_logicEMC4 {W : Type*} {F : NeighborhoodFrame W}
    (h4 : (axFour 0).NbhdValidOnFrame F) (hM : (axM 0 1).NbhdValidOnFrame F)
    (hC : (axC 0 1).NbhdValidOnFrame F) {φ : ModalFormula ℕ} (hφ : φ ∈ logicEMC4) :
    φ.NbhdValidOnFrame F :=
  nbhdValidOnFrame_of_mem_ofAxioms (by rintro _ (rfl | rfl | rfl); exacts [h4, hM, hC]) hφ

/-- Frame validity criterion for `logicS04`. -/
theorem nbhdValidOnFrame_of_mem_logicS04 {W : Type*} {F : NeighborhoodFrame W}
    (h4 : (axFour 0).NbhdValidOnFrame F) (hT : (axT 0).NbhdValidOnFrame F)
    (hM : (axM 0 1).NbhdValidOnFrame F) {φ : ModalFormula ℕ} (hφ : φ ∈ logicS04) :
    φ.NbhdValidOnFrame F :=
  nbhdValidOnFrame_of_mem_ofAxioms (by rintro _ (rfl | rfl | rfl); exacts [h4, hT, hM]) hφ

/-- `logicE4 ⊆ logicEMC4`. -/
theorem logicE4_subset_logicEMC4 : logicE4 ⊆ logicEMC4 :=
  ofAxioms_subset isClosed_logicEMC4 (by
    rintro _ rfl; exact subset_ofAxioms _ (Or.inl rfl))

/-- `logicEM ⊆ logicEMC4`. -/
theorem logicEM_subset_logicEMC4 : logicEM ⊆ logicEMC4 :=
  ofAxioms_subset isClosed_logicEMC4 (by
    rintro _ rfl; exact subset_ofAxioms _ (Or.inr (Or.inl rfl)))

/-- `logicEC ⊆ logicEMC4`. -/
theorem logicEC_subset_logicEMC4 : logicEC ⊆ logicEMC4 :=
  ofAxioms_subset isClosed_logicEMC4 (by
    rintro _ rfl; exact subset_ofAxioms _ (Or.inr (Or.inr rfl)))

/-- `logicE4 ⊆ logicS04`. -/
theorem logicE4_subset_logicS04 : logicE4 ⊆ logicS04 :=
  ofAxioms_subset isClosed_logicS04 (by
    rintro _ rfl; exact subset_ofAxioms _ (Or.inl rfl))

/-- `logicET ⊆ logicS04`. -/
theorem logicET_subset_logicS04 : logicET ⊆ logicS04 :=
  ofAxioms_subset isClosed_logicS04 (by
    rintro _ rfl; exact subset_ofAxioms _ (Or.inr (Or.inl rfl)))

/-- `logicEM ⊆ logicS04`. -/
theorem logicEM_subset_logicS04 : logicEM ⊆ logicS04 :=
  ofAxioms_subset isClosed_logicS04 (by
    rintro _ rfl; exact subset_ofAxioms _ (Or.inr (Or.inr rfl)))

/-- Every formula instance of `(4)` belongs to any closed logic containing `logicE4`. -/
theorem axFour_instance_mem {L : Set (ModalFormula ℕ)} (hL : IsClosed L) (hsub : logicE4 ⊆ L)
    (φ : ModalFormula ℕ) : φ.box.nbhdImp φ.box.box ∈ L := by
  have h0 : axFour 0 ∈ L := hsub (subset_ofAxioms _ rfl)
  simpa [axFour] using hL.subst (fun _ ↦ φ) h0

/-- Every formula instance of `(T)` belongs to any closed logic containing `logicET`. -/
theorem axT_instance_mem {L : Set (ModalFormula ℕ)} (hL : IsClosed L) (hsub : logicET ⊆ L)
    (φ : ModalFormula ℕ) : φ.box.nbhdImp φ ∈ L := by
  have h0 : axT 0 ∈ L := hsub (subset_ofAxioms _ rfl)
  simpa [axT] using hL.subst (fun _ ↦ φ) h0

/-- Every formula instance of `(M)` belongs to any closed logic containing `logicEM`. -/
theorem axM_instance_mem {L : Set (ModalFormula ℕ)} (hL : IsClosed L) (hsub : logicEM ⊆ L)
    (φ ψ : ModalFormula ℕ) : (φ.and ψ).box.nbhdImp (φ.box.and ψ.box) ∈ L := by
  have h0 : axM 0 1 ∈ L := hsub (subset_ofAxioms _ rfl)
  have := hL.subst (fun n ↦ if n = 0 then φ else ψ) h0
  simpa [axM] using this

/-- Every formula instance of `(C)` belongs to any closed logic containing `logicEC`. -/
theorem axC_instance_mem {L : Set (ModalFormula ℕ)} (hL : IsClosed L) (hsub : logicEC ⊆ L)
    (φ ψ : ModalFormula ℕ) : (φ.box.and ψ.box).nbhdImp (φ.and ψ).box ∈ L := by
  have h0 : axC 0 1 ∈ L := hsub (subset_ofAxioms _ rfl)
  have := hL.subst (fun n ↦ if n = 0 then φ else ψ) h0
  simpa [axC] using this

/-- Monotonicity rule `(RM)`: if $\mathrm{EM} \subseteq L$ and $(\varphi \to \psi) \in L$, then
$(\Box \varphi \to \Box \psi) \in L$. -/
theorem IsClosed.rm_of_logicEM_subset {L : Set (ModalFormula ℕ)} (hL : IsClosed L)
    (hEM : logicEM ⊆ L) {φ ψ : ModalFormula ℕ} (h : φ.nbhdImp ψ ∈ L) :
    φ.box.nbhdImp ψ.box ∈ L := by
  have hiff : φ.iff (φ.and ψ) ∈ L := by
    have ht : ((φ.nbhdImp ψ).nbhdImp (φ.iff (φ.and ψ))).IsTautology := by
      intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_iff,
        ModalFormula.propEval_and]
      cases φ.propEval v b <;> cases ψ.propEval v b <;> rfl
    exact hL.mp (hL.taut ht) h
  have h1 : φ.box.nbhdImp (φ.and ψ).box ∈ L := hL.iff_mp (hL.re hiff)
  have h2 : (φ.and ψ).box.nbhdImp (φ.box.and ψ.box) ∈ L := axM_instance_mem hL hEM φ ψ
  have h3 : (φ.box.and ψ.box).nbhdImp ψ.box ∈ L := hL.taut fun v b ↦ by
    simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
    cases φ.box.propEval v b <;> cases ψ.box.propEval v b <;> rfl
  exact hL.imp_trans h1 (hL.imp_trans h2 h3)

/-- The minimal canonical frame $F^-_L$ is transitive whenever $\mathrm{E4} \subseteq L$. -/
theorem isTransitive_minCanonicalFrame {L : Set (ModalFormula ℕ)} (hL : IsClosed L)
    (hsub : logicE4 ⊆ L) : (minCanonicalFrame L).IsTransitive := by
  intro X Γ hΓ
  rcases (mem_minCanonicalFrame_box_iff hL).mp hΓ with ⟨φ, rfl, hφ⟩
  rw [minCanonicalFrame_box_proofSet hL φ, minCanonicalFrame_box_proofSet hL φ.box]
  exact Γ.2.mp hL (Γ.2.mem_of_mem_logic hL (axFour_instance_mem hL hsub φ)) hφ

/-- The minimal canonical frame $F^-_L$ is regular whenever $\mathrm{EC} \subseteq L$. -/
theorem isRegular_minCanonicalFrame {L : Set (ModalFormula ℕ)} (hL : IsClosed L)
    (hsub : logicEC ⊆ L) : (minCanonicalFrame L).IsRegular := by
  intro X Y Γ ⟨hX, hY⟩
  rcases (mem_minCanonicalFrame_box_iff hL).mp hX with ⟨φ, rfl, hφ⟩
  rcases (mem_minCanonicalFrame_box_iff hL).mp hY with ⟨ψ, rfl, hψ⟩
  rw [← proofSet_and hL φ ψ, minCanonicalFrame_box_proofSet hL (φ.and ψ)]
  have hand : (φ.box.and ψ.box) ∈ Γ.1 := (Γ.2.and_mem_iff hL φ.box ψ.box).mpr ⟨hφ, hψ⟩
  exact Γ.2.mp hL (Γ.2.mem_of_mem_logic hL (axC_instance_mem hL hsub φ ψ)) hand

/-- The minimal canonical frame $F^-_L$ is reflexive whenever $\mathrm{ET} \subseteq L$. -/
theorem isReflexive_minCanonicalFrame {L : Set (ModalFormula ℕ)} (hL : IsClosed L)
    (hsub : logicET ⊆ L) : (minCanonicalFrame L).IsReflexive := by
  intro X Γ hΓ
  rcases (mem_minCanonicalFrame_box_iff hL).mp hΓ with ⟨φ, rfl, hφ⟩
  exact Γ.2.mp hL (Γ.2.mem_of_mem_logic hL (axT_instance_mem hL hsub φ)) hφ

/-- For any closed logic $L \supseteq \mathrm{EM}$, the supplementation $(F^-_L)^{\#}$ of the
minimal canonical frame is still a canonical frame for $L$. -/
theorem isCanonicalFrame_supplement_minCanonicalFrame {L : Set (ModalFormula ℕ)} (hL : IsClosed L)
    (hEM : logicEM ⊆ L) : IsCanonicalFrame L (minCanonicalFrame L).supplement := by
  intro φ
  apply Set.Subset.antisymm
  · intro Γ hΓ
    rcases NeighborhoodFrame.mem_supplement_box_iff.mp hΓ with ⟨Y, hYsub, hΓY⟩
    rcases (mem_minCanonicalFrame_box_iff hL).mp hΓY with ⟨ψ, rfl, hψ⟩
    have himp : ψ.nbhdImp φ ∈ L := (proofSet_subset_iff hL ψ φ).mp hYsub
    have hbox : ψ.box.nbhdImp φ.box ∈ L := hL.rm_of_logicEM_subset hEM himp
    exact Γ.2.mp hL (Γ.2.mem_of_mem_logic hL hbox) hψ
  · intro Γ hΓ
    exact (minCanonicalFrame L).box_subset_supplement_box (proofSet L φ)
      ((minCanonicalFrame_box_proofSet hL φ).symm ▸ hΓ)

/-- Axiom $(\mathrm{K})$ is provable in $\mathrm{EMC4}$, so $\mathrm{EK4} \subseteq \mathrm{EMC4}$.
-/
theorem logicEK4_subset_logicEMC4 : logicEK4 ⊆ logicEMC4 := by
  refine ofAxioms_subset isClosed_logicEMC4 ?_
  rintro _ (rfl | rfl)
  · exact subset_ofAxioms _ (Or.inl rfl)
  · have hEM : logicEM ⊆ logicEMC4 := ofAxioms_subset isClosed_logicEMC4
      (by rintro _ rfl; exact subset_ofAxioms _ (Or.inr (Or.inl rfl)))
    have hEC : logicEC ⊆ logicEMC4 := ofAxioms_subset isClosed_logicEMC4
      (by rintro _ rfl; exact subset_ofAxioms _ (Or.inr (Or.inr rfl)))
    let p : ModalFormula ℕ := .var 0
    let q : ModalFormula ℕ := .var 1
    have hC := axC_instance_mem isClosed_logicEMC4 hEC (p.nbhdImp q) p
    have hMP_taut : ((p.nbhdImp q).and p).nbhdImp q ∈ logicEMC4 :=
      isClosed_logicEMC4.taut fun v b ↦ by
        simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
        cases p.propEval v b <;> cases q.propEval v b <;> rfl
    have hM := isClosed_logicEMC4.rm_of_logicEM_subset hEM hMP_taut
    have hcomb := isClosed_logicEMC4.imp_trans hC hM
    have hcurry : ((((p.nbhdImp q).box.and p.box).nbhdImp q.box).nbhdImp
        ((p.nbhdImp q).box.nbhdImp (p.box.nbhdImp q.box))).IsTautology := by
      intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
      cases (p.nbhdImp q).box.propEval v b <;> cases p.box.propEval v b <;>
        cases q.box.propEval v b <;> rfl
    exact isClosed_logicEMC4.mp (isClosed_logicEMC4.taut hcurry) hcomb

/-- Countermodel separating $\mathrm{EK4}$ from $\mathrm{EMC4}$: on the two-world neighborhood
frame with $\bm{\Box} X = \{\mathrm{true}\}$ if $X = \{\mathrm{true}\}$ and $\emptyset$ otherwise,
both $(4)$ and $(\mathrm{K})$ are valid while $(\mathrm{M})$ fails; hence
$(\mathrm{M}) \notin \mathrm{EK4}$. -/
theorem not_axM_mem_logicEK4 : axM 0 1 ∉ logicEK4 := by
  classical
  let F : NeighborhoodFrame Bool := ⟨fun X ↦ if X = {true} then {true} else ∅⟩
  have hbox_t : F.box {true} = {true} := by simp [F]
  have hbox_other : ∀ X : Set Bool, X ≠ {true} → F.box X = ∅ := fun X hX ↦ by simp [F, hX]
  have h4 : (axFour 0).NbhdValidOnFrame F := by
    intro V w
    rw [axFour, ModalFormula.nbhdSatisfies_nbhdImp, ModalFormula.nbhdSatisfies_box,
      ModalFormula.nbhdSatisfies_box, ModalFormula.nbhdTruthSet_box, ModalFormula.nbhdTruthSet_var]
    intro hw
    by_cases hV : V 0 = {true}
    · rw [hV, hbox_t] at hw ⊢; rw [hbox_t]; exact hw
    · rw [hbox_other (V 0) hV] at hw; exact False.elim hw
  have hK : (axK 0 1).NbhdValidOnFrame F := by
    intro V w
    rw [axK, ModalFormula.nbhdSatisfies_nbhdImp, ModalFormula.nbhdSatisfies_nbhdImp,
      ModalFormula.nbhdSatisfies_box, ModalFormula.nbhdSatisfies_box,
      ModalFormula.nbhdSatisfies_box, ModalFormula.nbhdTruthSet_nbhdImp,
      ModalFormula.nbhdTruthSet_var, ModalFormula.nbhdTruthSet_var]
    intro himp hp
    have hV0 : V 0 = {true} := by
      by_contra hnot; rw [hbox_other (V 0) hnot] at hp; exact hp
    have hVimp : (V 0)ᶜ ∪ V 1 = {true} := by
      by_contra hnot; rw [hbox_other _ hnot] at himp; exact himp
    exfalso
    have hfalse_in : false ∈ (V 0)ᶜ ∪ V 1 := Or.inl (by rw [hV0]; simp)
    rw [hVimp] at hfalse_in
    simp at hfalse_in
  intro hM
  have hval := nbhdValidOnFrame_of_mem_ofAxioms (F := F) (by
    rintro _ (rfl | rfl); exacts [h4, hK]) hM
  let V : ℕ → Set Bool := fun n ↦ if n = 0 then {true} else Set.univ
  have hV0 : V 0 = {true} := by simp [V]
  have hV1 : V 1 = Set.univ := by simp [V]
  have hv := hval V true
  rw [axM, ModalFormula.nbhdSatisfies_nbhdImp, ModalFormula.nbhdSatisfies_box,
    ModalFormula.nbhdSatisfies_and, ModalFormula.nbhdSatisfies_box,
    ModalFormula.nbhdSatisfies_box, ModalFormula.nbhdTruthSet_and,
    ModalFormula.nbhdTruthSet_var, ModalFormula.nbhdTruthSet_var, hV0, hV1,
    Set.inter_univ, hbox_t] at hv
  have huniv_ne : (Set.univ : Set Bool) ≠ {true} := by
    intro h; have : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ false; simp at this
  have h2 := (hv rfl).2
  rw [hbox_other Set.univ huniv_ne] at h2
  exact h2

/-- Countermodel showing $(\mathrm{C}) \notin \mathrm{EK4}$: on the three-world neighborhood frame
`Fin 3` with $\bm{\Box} X = \{0\}$ iff $X$ is a singleton and $\emptyset$ otherwise, both $(4)$
and $(\mathrm{K})$ are valid while $(\mathrm{C})$ fails on $V(0) = \{0\}$, $V(1) = \{1\}$. -/
theorem not_axC_mem_logicEK4 : axC 0 1 ∉ logicEK4 := by
  classical
  let singletons : Set (Set (Fin 3)) := {{(0 : Fin 3)}, {(1 : Fin 3)}, {(2 : Fin 3)}}
  let F : NeighborhoodFrame (Fin 3) := ⟨fun X ↦ if X ∈ singletons then {0} else ∅⟩
  have hmem0 : ({(0 : Fin 3)} : Set (Fin 3)) ∈ singletons := Or.inl rfl
  have hmem1 : ({(1 : Fin 3)} : Set (Fin 3)) ∈ singletons := Or.inr (Or.inl rfl)
  have hbox_mem : ∀ X : Set (Fin 3), X ∈ singletons → F.box X = {0} := fun X hX ↦ by simp [F, hX]
  have hbox_nmem : ∀ X : Set (Fin 3), X ∉ singletons → F.box X = ∅ := fun X hX ↦ by simp [F, hX]
  have h4 : (axFour 0).NbhdValidOnFrame F := by
    intro V w
    rw [axFour, ModalFormula.nbhdSatisfies_nbhdImp, ModalFormula.nbhdSatisfies_box,
      ModalFormula.nbhdSatisfies_box, ModalFormula.nbhdTruthSet_box, ModalFormula.nbhdTruthSet_var]
    intro hw
    by_cases hV : V 0 ∈ singletons
    · rw [hbox_mem (V 0) hV] at hw ⊢; rw [hbox_mem {0} hmem0]; exact hw
    · rw [hbox_nmem (V 0) hV] at hw; exact False.elim hw
  have hK : (axK 0 1).NbhdValidOnFrame F := by
    intro V w
    rw [axK, ModalFormula.nbhdSatisfies_nbhdImp, ModalFormula.nbhdSatisfies_nbhdImp,
      ModalFormula.nbhdSatisfies_box, ModalFormula.nbhdSatisfies_box,
      ModalFormula.nbhdSatisfies_box, ModalFormula.nbhdTruthSet_nbhdImp,
      ModalFormula.nbhdTruthSet_var, ModalFormula.nbhdTruthSet_var]
    intro himp hp
    have hV0 : V 0 ∈ singletons := by
      by_contra hnot; rw [hbox_nmem (V 0) hnot] at hp; exact hp
    have hVimp : (V 0)ᶜ ∪ V 1 ∈ singletons := by
      by_contra hnot; rw [hbox_nmem _ hnot] at himp; exact himp
    exfalso
    have htwo : ∀ a : Fin 3, V 0 = {a} → ∀ b : Fin 3, (V 0)ᶜ ∪ V 1 = {b} → False := by
      intro a ha b hb
      have hex : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
        have h : ∀ x y : Fin 3, ∃ z : Fin 3, z ≠ x ∧ z ≠ y := by decide
        exact h a b
      rcases hex with ⟨c, hca, hcb⟩
      have hc : c ∈ (V 0)ᶜ ∪ V 1 := Or.inl (by rw [ha]; exact hca)
      rw [hb] at hc
      exact hcb hc
    rcases hV0 with h0 | h0 | h0 <;> rcases hVimp with h1 | h1 | h1
    · exact htwo 0 h0 0 h1
    · exact htwo 0 h0 1 h1
    · exact htwo 0 h0 2 h1
    · exact htwo 1 h0 0 h1
    · exact htwo 1 h0 1 h1
    · exact htwo 1 h0 2 h1
    · exact htwo 2 h0 0 h1
    · exact htwo 2 h0 1 h1
    · exact htwo 2 h0 2 h1
  intro hC
  have hval := nbhdValidOnFrame_of_mem_ofAxioms (F := F) (by
    rintro _ (rfl | rfl); exacts [h4, hK]) hC
  let V : ℕ → Set (Fin 3) := fun n ↦ if n = 0 then {0} else {1}
  have hV0 : V 0 = {0} := by simp [V]
  have hV1 : V 1 = {1} := by simp [V]
  have hv := hval V 0
  rw [axC, ModalFormula.nbhdSatisfies_nbhdImp, ModalFormula.nbhdSatisfies_and,
    ModalFormula.nbhdSatisfies_box, ModalFormula.nbhdSatisfies_box,
    ModalFormula.nbhdSatisfies_box, ModalFormula.nbhdTruthSet_and,
    ModalFormula.nbhdTruthSet_var, ModalFormula.nbhdTruthSet_var, hV0, hV1,
    hbox_mem {0} hmem0, hbox_mem {1} hmem1] at hv
  have hinter : ({(0 : Fin 3)} : Set (Fin 3)) ∩ {1} = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, h⟩; exact absurd h (by decide)
  rw [hinter] at hv
  have hempty_nmem : (∅ : Set (Fin 3)) ∉ singletons := by
    rintro (h | h | h)
    · have : (0 : Fin 3) ∈ (∅ : Set (Fin 3)) := h ▸ rfl; exact this
    · have : (1 : Fin 3) ∈ (∅ : Set (Fin 3)) := h ▸ rfl; exact this
    · have : (2 : Fin 3) ∈ (∅ : Set (Fin 3)) := h ▸ rfl; exact this
  have hbot := hv ⟨rfl, rfl⟩
  rw [hbox_nmem ∅ hempty_nmem] at hbot
  exact hbot

end StandardLogics

end ModalLogic
