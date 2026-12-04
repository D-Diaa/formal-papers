module

public import PaperLib.Logic.Modal.Correspondence
public import PaperLib.Logic.NeighborhoodModal.Syntax
public import PaperLib.Logic.NeighborhoodModal.Semantics
public import PaperLib.Logic.NeighborhoodModal.UltrafilterExtension
public import PaperLib.Logic.Modal.StandardTranslation
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax

/-!
# Euclidean Normal Modal Logic, Frame Definability, and Effective Frame Syntax

This module develops Euclidean normal modal logic ($\mathbf{K5}$ and its consistent normal
extensions), relational frame properties, modal weakness, point-generated subframes, first-order
frame theories, modal and first-order definability within a frame class, and an explicit computable
encoding of the single-relation frame signature
`PaperLib.FirstOrder.Language.multiFrameLanguage Unit`.

## Main declarations

- **Syntax and Axiom 5 (`MultiModal.Formula`)**: `Formula.axiomFive`,
  `Formula.kripkeValidOnFrame_axiomFive_of_isEuclidean`, `Formula.kripkeValidOnFrame_axiomFive_iff`,
  `Formula.varFinset`, `Formula.kripkeTruthSet_eq_of_val_eq_on_varFinset`,
  `Formula.kripkeSatisfies_iff_of_val_eq_on_varFinset`, `Formula.size`, `Formula.size_pos`,
  `Formula.univBox`, `Formula.univDia`, `Formula.kripkeSatisfies_univBox_iff`,
  `Formula.kripkeSatisfies_univDia_iff`.
- **Euclidean normal modal logics (`MultiModal`)**: `logicUniK5`, `isNormalLogic_logicUniK5`,
  `axiomFive_mem_logicUniK5`, `logicUniK5_subset_kripkeFrameLogic_iff`, `IsConsistentNormalLogic`,
  `IsEuclideanLogic`, `isEuclideanLogic_iff_forall_axiomFive`, `isEuclideanLogic_logicUniK5`,
  `mem_kripkeFrameClass_logicUniK5_iff`, `IsEuclideanLogic.isEuclidean_of_mem_kripkeFrameClass`.
- **Frame properties, modal weakness, and point-generated subframes (`MultiModal.KripkeFrame`)**:
  `KripkeFrame.IsIrreflexive`, `KripkeFrame.IsSymmetric`, `KripkeFrame.IsTransitive`,
  `KripkeFrame.IsEuclidean`, `KripkeFrame.ModallyWeaker`, `KripkeFrame.pointGeneratedCarrier`,
  `KripkeFrame.pointGeneratedSubframe`, `KripkeFrame.modallyWeaker_pointGeneratedSubframe`,
  `KripkeFrame.isEuclidean_pointGeneratedSubframe`.
- **First-order frame theories, definability, and computability**: `KripkeFrame.SatisfiesSentence`,
  `kripkeClassTheory`, `isDeductivelyClosed_kripkeClassTheory`, `CorrespondsIn`,
  `IsFirstOrderDefinableIn`, `IsModallyDefinableIn`, `computableMultiFrameLanguageUnit`,
  `exists_nontrivial_euclidean_kripkeFrame`, `exists_nontrivial_not_euclidean_kripkeFrame`.
-/

public section

namespace MultiModal

open FirstOrder FirstOrder.Language
open PaperLib.FirstOrder.Language (multiFrameLanguage multiFrameAccRel)

universe u v w w₁ w₂ w₃

/-! ### 1. Formula Syntax, Coincidence, Euclidean Universal Modality, and Axiom 5 -/

namespace Formula

variable {I : Type u} {P : Type v} {W : Type w}

/-- Euclidean modal axiom schema $(5_i)$: $\Diamond_i \varphi \to \Box_i \Diamond_i \varphi$. -/
def axiomFive (i : I) (φ : Formula I P) : Formula I P :=
  (dia i φ).imp (box i (dia i φ))

/-- Definitional expansion of `MultiModal.Formula.axiomFive`. -/
lemma axiomFive_def (i : I) (φ : Formula I P) :
    axiomFive i φ = (dia i φ).imp (box i (dia i φ)) := by rfl

/-- Simultaneous substitution commutes with `MultiModal.Formula.axiomFive`. -/
@[simp] theorem subst_axiomFive {P' : Type*} (σ : P → Formula I P') (i : I) (φ : Formula I P) :
    (axiomFive i φ).subst σ = axiomFive i (φ.subst σ) := by
  simp [axiomFive_def]

/-- Modality relabelling commutes with `MultiModal.Formula.axiomFive`. -/
@[simp] theorem mapModality_axiomFive {I₁ I₂ : Type*} (f : I₁ → I₂) (i : I₁)
    (φ : Formula I₁ P) :
    (axiomFive i φ).mapModality f = axiomFive (f i) (φ.mapModality f) := by
  simp [axiomFive_def]

/-- Soundness of $(5_i)$ on any Kripke frame whose $i$-th relation $R_i$ is Euclidean. -/
theorem kripkeValidOnFrame_axiomFive_of_isEuclidean {R : I → SetRel W W} {i : I}
    (hR : (R i).IsEuclidean) (φ : Formula I P) :
    (axiomFive i φ).KripkeValidOnFrame R := by
  intro V w
  simp only [axiomFive_def, kripkeSatisfies_imp, kripkeSatisfies_dia, kripkeSatisfies_box]
  rintro ⟨u, hwu, hu⟩ v hwv
  exact ⟨u, hR hwv hwu, hu⟩

/-- Kripke frame correspondence for $(5_i)$: $R \models \Diamond_i p \to \Box_i \Diamond_i p$ iff
$R_i$ is Euclidean. -/
theorem kripkeValidOnFrame_axiomFive_iff {R : I → SetRel W W} {i : I} (p : P) :
    (axiomFive i (.var p)).KripkeValidOnFrame R ↔ (R i).IsEuclidean := by
  refine ⟨fun h w v u hwv hwu ↦ ?_, fun h ↦ kripkeValidOnFrame_axiomFive_of_isEuclidean h (.var p)⟩
  have hsat := h (fun _ ↦ {u}) w
  simp only [axiomFive_def, kripkeSatisfies_imp, kripkeSatisfies_dia, kripkeSatisfies_box,
    kripkeSatisfies_var, Set.mem_singleton_iff] at hsat
  obtain ⟨u', hvu', rfl⟩ := hsat ⟨u, hwu, rfl⟩ v hwv
  exact hvu'

/-- Finite set of propositional variables occurring in a modal formula. -/
def varFinset [DecidableEq P] : Formula I P → Finset P
  | .bot => ∅
  | .var p => {p}
  | .neg φ => φ.varFinset
  | .and φ ψ => φ.varFinset ∪ ψ.varFinset
  | .box _ φ => φ.varFinset

/-- Structural match expansion of `MultiModal.Formula.varFinset`. -/
lemma varFinset_def [DecidableEq P] (φ : Formula I P) :
    φ.varFinset = match φ with
      | .bot => ∅
      | .var p => {p}
      | .neg ψ => ψ.varFinset
      | .and ψ χ => ψ.varFinset ∪ χ.varFinset
      | .box _ ψ => ψ.varFinset := by
  cases φ <;> rfl

/-- Falsum contains no propositional variables. -/
@[simp, grind =] theorem varFinset_bot [DecidableEq P] :
    (Formula.bot : Formula I P).varFinset = ∅ := by rfl

/-- An atomic formula contains only its own propositional variable. -/
@[simp, grind =] theorem varFinset_var [DecidableEq P] (p : P) :
    (Formula.var p : Formula I P).varFinset = {p} := by rfl

/-- Negation preserves the variable finset of a modal formula. -/
@[simp, grind =] theorem varFinset_neg [DecidableEq P] (φ : Formula I P) :
    φ.neg.varFinset = φ.varFinset := by rfl

/-- Conjunction takes the union of the variable finsets of its conjuncts. -/
@[simp, grind =] theorem varFinset_and [DecidableEq P] (φ ψ : Formula I P) :
    (φ.and ψ).varFinset = φ.varFinset ∪ ψ.varFinset := by rfl

/-- Necessity preserves the variable finset of its argument. -/
@[simp, grind =] theorem varFinset_box [DecidableEq P] (i : I) (φ : Formula I P) :
    (Formula.box i φ).varFinset = φ.varFinset := by rfl

/-- Verum contains no propositional variables. -/
@[simp, grind =] theorem varFinset_top [DecidableEq P] :
    (Formula.top : Formula I P).varFinset = ∅ := by
  simp [top_def]

/-- Disjunction takes the union of the variable finsets of its disjuncts. -/
@[simp, grind =] theorem varFinset_or [DecidableEq P] (φ ψ : Formula I P) :
    (φ.or ψ).varFinset = φ.varFinset ∪ ψ.varFinset := by
  simp [or_def]

/-- Material implication takes the union of the variable finsets of its components. -/
@[simp, grind =] theorem varFinset_imp [DecidableEq P] (φ ψ : Formula I P) :
    (φ.imp ψ).varFinset = φ.varFinset ∪ ψ.varFinset := by
  simp [imp_def]

/-- Biconditional takes the union of the variable finsets of its components. -/
@[simp, grind =] theorem varFinset_iff [DecidableEq P] (φ ψ : Formula I P) :
    (φ.iff ψ).varFinset = φ.varFinset ∪ ψ.varFinset := by
  simp [iff_def, Finset.union_comm ψ.varFinset φ.varFinset]

/-- Possibility preserves the variable finset of its argument. -/
@[simp, grind =] theorem varFinset_dia [DecidableEq P] (i : I) (φ : Formula I P) :
    (Formula.dia i φ).varFinset = φ.varFinset := by
  simp [dia_def]

/-- Coincidence lemma for truth sets: two valuations agreeing on all variables in `φ.varFinset`
assign the same Kripke truth set to `φ`. -/
theorem kripkeTruthSet_eq_of_val_eq_on_varFinset [DecidableEq P] {R : I → SetRel W W}
    {V₁ V₂ : P → Set W} {φ : Formula I P} (hV : ∀ p ∈ φ.varFinset, V₁ p = V₂ p) :
    φ.kripkeTruthSet R V₁ = φ.kripkeTruthSet R V₂ := by
  induction φ with
  | bot => rfl
  | var p => exact hV p (by simp)
  | neg ψ ih =>
    simp [ih (fun p hp ↦ hV p (by simpa using hp))]
  | and ψ χ ih₁ ih₂ =>
    simp [ih₁ (fun p hp ↦ hV p (by simp [hp])), ih₂ (fun p hp ↦ hV p (by simp [hp]))]
  | box i ψ ih =>
    simp [ih (fun p hp ↦ hV p (by simpa using hp))]

/-- Coincidence lemma for satisfaction: satisfaction of `φ` at a world depends only on the
valuation values on `φ.varFinset`. -/
theorem kripkeSatisfies_iff_of_val_eq_on_varFinset [DecidableEq P] {R : I → SetRel W W}
    {V₁ V₂ : P → Set W} {w : W} {φ : Formula I P} (hV : ∀ p ∈ φ.varFinset, V₁ p = V₂ p) :
    φ.KripkeSatisfies R V₁ w ↔ φ.KripkeSatisfies R V₂ w := by
  simp only [kripkeSatisfies_def, kripkeTruthSet_eq_of_val_eq_on_varFinset hV]

/-- Syntax tree size (number of primitive constructors) of a modal formula. -/
def size : Formula I P → ℕ
  | .bot => 1
  | .var _ => 1
  | .neg φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .box _ φ => φ.size + 1

/-- Structural match expansion of `MultiModal.Formula.size`. -/
lemma size_def (φ : Formula I P) :
    φ.size = match φ with
      | .bot => 1
      | .var _ => 1
      | .neg ψ => ψ.size + 1
      | .and ψ χ => ψ.size + χ.size + 1
      | .box _ ψ => ψ.size + 1 := by
  cases φ <;> rfl

/-- Size of falsum is $1$. -/
@[simp, grind =] theorem size_bot : (Formula.bot : Formula I P).size = 1 := by rfl

/-- Size of an atomic formula is $1$. -/
@[simp, grind =] theorem size_var (p : P) : (Formula.var p : Formula I P).size = 1 := by rfl

/-- Size of a negation increments the subformula size by $1$. -/
@[simp, grind =] theorem size_neg (φ : Formula I P) : φ.neg.size = φ.size + 1 := by rfl

/-- Size of a conjunction is the sum of its conjunct sizes plus $1$. -/
@[simp, grind =] theorem size_and (φ ψ : Formula I P) :
    (φ.and ψ).size = φ.size + ψ.size + 1 := by rfl

/-- Size of a boxed formula increments the subformula size by $1$. -/
@[simp, grind =] theorem size_box (i : I) (φ : Formula I P) :
    (Formula.box i φ).size = φ.size + 1 := by rfl

/-- Every modal formula has strictly positive syntax tree size. -/
theorem size_pos (φ : Formula I P) : 0 < φ.size := by
  cases φ <;> simp

/-- Euclidean universal necessity abbreviation $\Box_i^{+} \varphi := \varphi \land \Box_i \Box_i
\varphi$, which acts as the universal modality on point-generated Euclidean frames. -/
def univBox (i : I) (φ : Formula I P) : Formula I P :=
  φ.and (.box i (.box i φ))

/-- Definitional expansion of `MultiModal.Formula.univBox`. -/
lemma univBox_def (i : I) (φ : Formula I P) :
    univBox i φ = φ.and (.box i (.box i φ)) := by rfl

/-- Euclidean universal possibility abbreviation
$\Diamond_i^{+} \varphi := \neg \Box_i^{+} \neg \varphi$, which acts as the existential modality on
point-generated Euclidean frames. -/
def univDia (i : I) (φ : Formula I P) : Formula I P :=
  (univBox i φ.neg).neg

/-- Definitional expansion of `MultiModal.Formula.univDia`. -/
lemma univDia_def (i : I) (φ : Formula I P) :
    univDia i φ = (univBox i φ.neg).neg := by rfl

/-- Kripke satisfaction characterization for `MultiModal.Formula.univBox`. -/
theorem kripkeSatisfies_univBox_iff {R : I → SetRel W W} {V : P → Set W}
    {w : W} {i : I} {φ : Formula I P} :
    (univBox i φ).KripkeSatisfies R V w ↔
      φ.KripkeSatisfies R V w ∧
        ∀ v : W, (w, v) ∈ R i → ∀ u : W, (v, u) ∈ R i → φ.KripkeSatisfies R V u := by
  simp [univBox_def]

/-- Kripke satisfaction characterization for `MultiModal.Formula.univDia`. -/
theorem kripkeSatisfies_univDia_iff {R : I → SetRel W W} {V : P → Set W}
    {w : W} {i : I} {φ : Formula I P} :
    (univDia i φ).KripkeSatisfies R V w ↔
      φ.KripkeSatisfies R V w ∨
        ∃ v : W, (w, v) ∈ R i ∧ ∃ u : W, (v, u) ∈ R i ∧ φ.KripkeSatisfies R V u := by
  simp only [univDia_def, univBox_def, kripkeSatisfies_neg, kripkeSatisfies_and,
    kripkeSatisfies_box, not_and, not_forall, Classical.not_not]
  tauto

end Formula

/-! ### 2. Normal Modal Logic K5 and Euclidean Normal Modal Logics -/

section EuclideanLogics

variable {I : Type u} {P : Type v} {W : Type w}

/-- Unimodal Euclidean logic $\mathbf{K5} = \mathbf{K} \oplus 5$. -/
def logicUniK5 : Set (Formula Unit P) :=
  normalLogicClosure {Formula.axiomFive () φ | φ : Formula Unit P}

/-- Definitional expansion of `MultiModal.logicUniK5`. -/
lemma logicUniK5_def :
    (logicUniK5 : Set (Formula Unit P)) =
      normalLogicClosure {Formula.axiomFive () φ | φ : Formula Unit P} := by rfl

/-- `MultiModal.logicUniK5` is a normal unimodal logic. -/
theorem isNormalLogic_logicUniK5 : IsNormalLogic (logicUniK5 : Set (Formula Unit P)) :=
  isNormalLogic_normalLogicClosure _

/-- Every instance of Axiom 5 belongs to `MultiModal.logicUniK5`. -/
theorem axiomFive_mem_logicUniK5 (φ : Formula Unit P) :
    Formula.axiomFive () φ ∈ (logicUniK5 : Set (Formula Unit P)) :=
  subset_normalLogicClosure _ ⟨φ, rfl⟩

/-- For any propositional variable `p : P`, $\mathbf{K5} = \mathbf{K} \oplus 5(p)$. -/
theorem logicUniK5_eq_logicAdd_var (p : P) :
    (logicUniK5 : Set (Formula Unit P)) = logicAdd logicK (Formula.axiomFive () (.var p)) := by
  apply Set.Subset.antisymm
  · refine normalLogicClosure_minimal ?_ (isNormalLogic_logicAdd _ _)
    rintro _ ⟨ψ, rfl⟩
    have hmem : Formula.axiomFive () (.var p) ∈
        logicAdd logicK (Formula.axiomFive () (.var p)) :=
      subset_normalLogicClosure _ (Set.mem_insert _ _)
    have hsub := (isNormalLogic_logicAdd logicK (Formula.axiomFive () (.var p))).subst_closed
      hmem (fun _ ↦ ψ)
    simpa using hsub
  · refine normalLogicClosure_minimal ?_ isNormalLogic_logicUniK5
    exact Set.insert_subset (axiomFive_mem_logicUniK5 (.var p))
      (logicK_subset isNormalLogic_logicUniK5)

/-- A unimodal Kripke frame `(W, R)` validates $\mathbf{K5}$ iff `R ()` is Euclidean. -/
theorem logicUniK5_subset_kripkeFrameLogic_iff [Nonempty P] {R : Unit → SetRel W W} :
    (logicUniK5 : Set (Formula Unit P)) ⊆ kripkeFrameLogic R ↔ (R ()).IsEuclidean := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨p⟩ := ‹Nonempty P›
    exact (Formula.kripkeValidOnFrame_axiomFive_iff p).mp (h (axiomFive_mem_logicUniK5 (.var p)))
  · rw [logicUniK5_def]
    refine normalLogicClosure_minimal ?_ (isNormalLogic_kripkeFrameLogic R)
    rintro _ ⟨ψ, rfl⟩
    exact Formula.kripkeValidOnFrame_axiomFive_of_isEuclidean h ψ

/-- A normal modal logic $\Lambda$ is *consistent* if $\bot \notin \Lambda$. -/
def IsConsistentNormalLogic (Λ : Set (Formula I P)) : Prop :=
  IsNormalLogic Λ ∧ Formula.bot ∉ Λ

/-- Definitional expansion of `MultiModal.IsConsistentNormalLogic`. -/
lemma isConsistentNormalLogic_def (Λ : Set (Formula I P)) :
    IsConsistentNormalLogic Λ = (IsNormalLogic Λ ∧ Formula.bot ∉ Λ) := by rfl

/-- Unfolding characterization of `MultiModal.IsConsistentNormalLogic`. -/
@[simp, grind =] theorem isConsistentNormalLogic_iff {Λ : Set (Formula I P)} :
    IsConsistentNormalLogic Λ ↔ IsNormalLogic Λ ∧ Formula.bot ∉ Λ := by exact Iff.rfl

/-- A unimodal logic $\Lambda$ is *Euclidean* if it is a consistent normal extension of
$\mathbf{K5}$. -/
def IsEuclideanLogic (Λ : Set (Formula Unit P)) : Prop :=
  IsConsistentNormalLogic Λ ∧ (logicUniK5 : Set (Formula Unit P)) ⊆ Λ

/-- Definitional expansion of `MultiModal.IsEuclideanLogic`. -/
lemma isEuclideanLogic_def (Λ : Set (Formula Unit P)) :
    IsEuclideanLogic Λ =
      (IsConsistentNormalLogic Λ ∧ (logicUniK5 : Set (Formula Unit P)) ⊆ Λ) := by rfl

/-- Unfolding characterization of `MultiModal.IsEuclideanLogic` expanding
`IsConsistentNormalLogic`. -/
@[simp, grind =] theorem isEuclideanLogic_iff {Λ : Set (Formula Unit P)} :
    IsEuclideanLogic Λ ↔
      (IsNormalLogic Λ ∧ Formula.bot ∉ Λ) ∧ (logicUniK5 : Set (Formula Unit P)) ⊆ Λ := by
  exact Iff.rfl

/-- A unimodal logic is Euclidean iff it is a consistent normal logic containing every instance of
Axiom 5. -/
theorem isEuclideanLogic_iff_forall_axiomFive {Λ : Set (Formula Unit P)} :
    IsEuclideanLogic Λ ↔
      IsConsistentNormalLogic Λ ∧ ∀ φ : Formula Unit P, Formula.axiomFive () φ ∈ Λ := by
  refine ⟨fun ⟨hcons, hsub⟩ ↦ ⟨hcons, fun φ ↦ hsub (axiomFive_mem_logicUniK5 φ)⟩,
    fun ⟨hcons, hfive⟩ ↦ ⟨hcons, ?_⟩⟩
  rw [logicUniK5_def]
  refine normalLogicClosure_minimal ?_ hcons.1
  rintro _ ⟨φ, rfl⟩
  exact hfive φ

/-- $\mathbf{K5}$ itself is a Euclidean logic over any variable type `P : Type v`. -/
theorem isEuclideanLogic_logicUniK5 : IsEuclideanLogic (logicUniK5 : Set (Formula Unit P)) := by
  refine ⟨⟨isNormalLogic_logicUniK5, fun hbot ↦ ?_⟩, Set.Subset.rfl⟩
  let R : Unit → SetRel Unit Unit := fun _ ↦ ∅
  have hsub : (logicUniK5 : Set (Formula Unit P)) ⊆ kripkeFrameLogic R := by
    rw [logicUniK5_def]
    refine normalLogicClosure_minimal ?_ (isNormalLogic_kripkeFrameLogic R)
    rintro _ ⟨φ, rfl⟩
    exact Formula.kripkeValidOnFrame_axiomFive_of_isEuclidean (fun _ _ _ h _ ↦ False.elim h) φ
  exact hsub hbot (fun _ ↦ ∅) ()

/-- A unimodal Kripke frame lies in the frame class of $\mathbf{K5}$ iff its accessibility relation
is Euclidean. -/
theorem mem_kripkeFrameClass_logicUniK5_iff [Nonempty P] {F : KripkeFrame.{0, w} Unit} :
    F ∈ (kripkeFrameClass (logicUniK5 : Set (Formula Unit P))) ↔ (F.rel ()).IsEuclidean := by
  rw [mem_kripkeFrameClass_iff, KripkeFrame.logic_def, logicUniK5_subset_kripkeFrameLogic_iff]

/-- Every frame validating a Euclidean logic has a Euclidean accessibility relation. -/
theorem IsEuclideanLogic.isEuclidean_of_mem_kripkeFrameClass [Nonempty P]
    {Λ : Set (Formula Unit P)} (hΛ : IsEuclideanLogic Λ) {F : KripkeFrame.{0, w} Unit}
    (hF : F ∈ kripkeFrameClass Λ) : (F.rel ()).IsEuclidean :=
  (mem_kripkeFrameClass_logicUniK5_iff (P := P)).mp
    (kripkeFrameClass_antitone hΛ.2 hF)

end EuclideanLogics

/-! ### 3. Frame Properties, Modal Weakness, and Point-Generated Subframes -/

namespace KripkeFrame

/-- A unimodal Kripke frame is *irreflexive* if no world accesses itself. -/
def IsIrreflexive (F : KripkeFrame.{0, w} Unit) : Prop :=
  ∀ w : F.World, (w, w) ∉ F.rel ()

/-- Definitional expansion of `MultiModal.KripkeFrame.IsIrreflexive`. -/
lemma isIrreflexive_def (F : KripkeFrame.{0, w} Unit) :
    F.IsIrreflexive = ∀ w : F.World, (w, w) ∉ F.rel () := by rfl

/-- Unfolding characterization of `MultiModal.KripkeFrame.IsIrreflexive`. -/
theorem isIrreflexive_iff {F : KripkeFrame.{0, w} Unit} :
    F.IsIrreflexive ↔ ∀ w : F.World, (w, w) ∉ F.rel () := by exact Iff.rfl

/-- A unimodal Kripke frame is *symmetric* if $(w, v) \in R \implies (v, w) \in R$. -/
def IsSymmetric (F : KripkeFrame.{0, w} Unit) : Prop :=
  ∀ ⦃w v : F.World⦄, (w, v) ∈ F.rel () → (v, w) ∈ F.rel ()

/-- Definitional expansion of `MultiModal.KripkeFrame.IsSymmetric`. -/
lemma isSymmetric_def (F : KripkeFrame.{0, w} Unit) :
    F.IsSymmetric = ∀ ⦃w v : F.World⦄, (w, v) ∈ F.rel () → (v, w) ∈ F.rel () := by rfl

/-- Unfolding characterization of `MultiModal.KripkeFrame.IsSymmetric`. -/
theorem isSymmetric_iff {F : KripkeFrame.{0, w} Unit} :
    F.IsSymmetric ↔ ∀ ⦃w v : F.World⦄, (w, v) ∈ F.rel () → (v, w) ∈ F.rel () := by exact Iff.rfl

/-- A unimodal Kripke frame is *transitive* if $(w, v), (v, u) \in R \implies (w, u) \in R$. -/
def IsTransitive (F : KripkeFrame.{0, w} Unit) : Prop :=
  ∀ ⦃w v u : F.World⦄, (w, v) ∈ F.rel () → (v, u) ∈ F.rel () → (w, u) ∈ F.rel ()

/-- Definitional expansion of `MultiModal.KripkeFrame.IsTransitive`. -/
lemma isTransitive_def (F : KripkeFrame.{0, w} Unit) :
    F.IsTransitive =
      ∀ ⦃w v u : F.World⦄, (w, v) ∈ F.rel () → (v, u) ∈ F.rel () → (w, u) ∈ F.rel () := by rfl

/-- Unfolding characterization of `MultiModal.KripkeFrame.IsTransitive`. -/
theorem isTransitive_iff {F : KripkeFrame.{0, w} Unit} :
    F.IsTransitive ↔
      ∀ ⦃w v u : F.World⦄, (w, v) ∈ F.rel () → (v, u) ∈ F.rel () → (w, u) ∈ F.rel () := by
  exact Iff.rfl

/-- A unimodal Kripke frame is *Euclidean* if its accessibility relation is Euclidean. -/
def IsEuclidean (F : KripkeFrame.{0, w} Unit) : Prop :=
  (F.rel ()).IsEuclidean

/-- Definitional expansion of `MultiModal.KripkeFrame.IsEuclidean`. -/
lemma isEuclidean_def (F : KripkeFrame.{0, w} Unit) :
    F.IsEuclidean = (F.rel ()).IsEuclidean := by rfl

/-- Unfolding characterization of `MultiModal.KripkeFrame.IsEuclidean`. -/
theorem isEuclidean_iff {F : KripkeFrame.{0, w} Unit} :
    F.IsEuclidean ↔ ∀ ⦃w v u : F.World⦄, (w, v) ∈ F.rel () → (w, u) ∈ F.rel () →
      (v, u) ∈ F.rel () := by exact Iff.rfl

/-- Frame $F_1$ is *modally weaker* than $F_2$ over variable type `P` if
$\mathrm{Log}(F_1) \subseteq \mathrm{Log}(F_2)$. -/
def ModallyWeaker {I : Type u} (P : Type v) (F₁ : KripkeFrame.{u, w₁} I)
    (F₂ : KripkeFrame.{u, w₂} I) : Prop :=
  (F₁.logic : Set (Formula I P)) ⊆ F₂.logic

/-- Definitional expansion of `MultiModal.KripkeFrame.ModallyWeaker`. -/
lemma modallyWeaker_def {I : Type u} (P : Type v) (F₁ : KripkeFrame.{u, w₁} I)
    (F₂ : KripkeFrame.{u, w₂} I) :
    ModallyWeaker P F₁ F₂ = ((F₁.logic : Set (Formula I P)) ⊆ F₂.logic) := by rfl

/-- Unfolding characterization of `MultiModal.KripkeFrame.ModallyWeaker`. -/
@[simp, grind =] theorem modallyWeaker_iff {I : Type u} {P : Type v}
    {F₁ : KripkeFrame.{u, w₁} I} {F₂ : KripkeFrame.{u, w₂} I} :
    ModallyWeaker P F₁ F₂ ↔ (F₁.logic : Set (Formula I P)) ⊆ F₂.logic := by exact Iff.rfl

/-- Reflexivity of the modal weakness preorder. -/
theorem ModallyWeaker.refl {I : Type u} (P : Type v) (F : KripkeFrame.{u, w} I) :
    ModallyWeaker P F F := Set.Subset.rfl

/-- Transitivity of the modal weakness preorder. -/
theorem ModallyWeaker.trans {I : Type u} {P : Type v} {F₁ : KripkeFrame.{u, w₁} I}
    {F₂ : KripkeFrame.{u, w₂} I} {F₃ : KripkeFrame.{u, w₃} I}
    (h₁₂ : ModallyWeaker P F₁ F₂) (h₂₃ : ModallyWeaker P F₂ F₃) :
    ModallyWeaker P F₁ F₃ := Set.Subset.trans h₁₂ h₂₃

/-- Surjective bounded morphisms witness modal weakness. -/
theorem ModallyWeaker.of_surjective_boundedMorphism {I : Type u} {P : Type v}
    {F₁ : KripkeFrame.{u, w₁} I} {F₂ : KripkeFrame.{u, w₂} I} {f : F₁.World → F₂.World}
    (hf : IsKripkeBoundedMorphism F₁.rel F₂.rel f) (hsurj : Function.Surjective f) :
    ModallyWeaker P F₁ F₂ :=
  hf.logic_subset_of_surjective hsurj

/-- Upward-closed generated subframes are modally stronger than their ambient frame. -/
theorem ModallyWeaker.of_isUpwardClosed {I : Type u} {P : Type v} {F : KripkeFrame.{u, w} I}
    {U : Set F.World} [Nonempty U] (hU : IsKripkeUpwardClosed F.rel U) :
    ModallyWeaker P F (F.induce U) :=
  F.logic_subset_logic_induce hU

/-- The carrier set of the point-generated subframe of `F` rooted at `s`. -/
def pointGeneratedCarrier (F : KripkeFrame.{0, w} Unit) (s : F.World) : Set F.World :=
  (F.rel ()).generatedSubcarrier {s}

/-- Definitional expansion of `MultiModal.KripkeFrame.pointGeneratedCarrier`. -/
lemma pointGeneratedCarrier_def (F : KripkeFrame.{0, w} Unit) (s : F.World) :
    F.pointGeneratedCarrier s = (F.rel ()).generatedSubcarrier {s} := by rfl

/-- A world belongs to `F.pointGeneratedCarrier s` iff it is reachable from `s` in zero or more
steps along `F.rel ()`. -/
@[simp, grind =] theorem mem_pointGeneratedCarrier_iff {F : KripkeFrame.{0, w} Unit}
    {s v : F.World} :
    v ∈ F.pointGeneratedCarrier s ↔
      Relation.ReflTransGen (fun a b ↦ (a, b) ∈ F.rel ()) s v := by
  simp [pointGeneratedCarrier_def]

/-- The root world `s` belongs to its own point-generated carrier. -/
theorem mem_pointGeneratedCarrier_self (F : KripkeFrame.{0, w} Unit) (s : F.World) :
    s ∈ F.pointGeneratedCarrier s :=
  SetRel.subset_generatedSubcarrier (F.rel ()) {s} rfl

/-- The point-generated carrier rooted at `s` is upward closed under `F.rel`. -/
theorem isKripkeUpwardClosed_pointGeneratedCarrier (F : KripkeFrame.{0, w} Unit) (s : F.World) :
    IsKripkeUpwardClosed F.rel (F.pointGeneratedCarrier s) := by
  rw [isKripkeUpwardClosed_iff]
  intro i w v hw hv
  cases i
  exact SetRel.isUpwardClosed_generatedSubcarrier (F.rel ()) {s} hw hv

/-- The point-generated subframe of `F` rooted at `s : F.World`. -/
@[expose] def pointGeneratedSubframe (F : KripkeFrame.{0, w} Unit) (s : F.World) :
    KripkeFrame.{0, w} Unit :=
  @KripkeFrame.induce Unit F (F.pointGeneratedCarrier s)
    ⟨⟨s, F.mem_pointGeneratedCarrier_self s⟩⟩

/-- Definitional expansion of `MultiModal.KripkeFrame.pointGeneratedSubframe`. -/
lemma pointGeneratedSubframe_def (F : KripkeFrame.{0, w} Unit) (s : F.World) :
    F.pointGeneratedSubframe s =
      @KripkeFrame.induce Unit F (F.pointGeneratedCarrier s)
        ⟨⟨s, F.mem_pointGeneratedCarrier_self s⟩⟩ := by rfl

/-- The world type of `F.pointGeneratedSubframe s` is `F.pointGeneratedCarrier s`. -/
lemma pointGeneratedSubframe_world (F : KripkeFrame.{0, w} Unit) (s : F.World) :
    (F.pointGeneratedSubframe s).World = F.pointGeneratedCarrier s := by rfl

/-- The accessibility relation of `F.pointGeneratedSubframe s` is the induced relation on
`F.pointGeneratedCarrier s`. -/
@[simp] theorem pointGeneratedSubframe_rel (F : KripkeFrame.{0, w} Unit) (s : F.World) :
    (F.pointGeneratedSubframe s).rel = induceRel F.rel (F.pointGeneratedCarrier s) := by rfl

/-- Every unimodal Kripke frame is modally weaker than each of its point-generated subframes. -/
theorem modallyWeaker_pointGeneratedSubframe (P : Type v) (F : KripkeFrame.{0, w} Unit)
    (s : F.World) : ModallyWeaker P F (F.pointGeneratedSubframe s) :=
  @ModallyWeaker.of_isUpwardClosed Unit P F (F.pointGeneratedCarrier s)
    ⟨⟨s, F.mem_pointGeneratedCarrier_self s⟩⟩ (F.isKripkeUpwardClosed_pointGeneratedCarrier s)

/-- Point-generated subframes of a Euclidean Kripke frame are Euclidean. -/
theorem isEuclidean_pointGeneratedSubframe {F : KripkeFrame.{0, w} Unit} (hF : F.IsEuclidean)
    (s : F.World) : (F.pointGeneratedSubframe s).IsEuclidean := by
  rw [isEuclidean_iff]
  intro (w : F.pointGeneratedCarrier s) (v : F.pointGeneratedCarrier s)
    (u : F.pointGeneratedCarrier s) hwv hwu
  exact mem_induceRel_iff.mpr (hF (mem_induceRel_iff.mp hwv) (mem_induceRel_iff.mp hwu))

end KripkeFrame

/-! ### 4. First-Order Frame Theories, Definability, Correspondence, and Effective Syntax -/

section FirstOrderFrameTheory

/-- Satisfaction of a first-order frame sentence $\sigma$ in a unimodal Kripke frame $F$. -/
def KripkeFrame.SatisfiesSentence (F : KripkeFrame.{0, w} Unit)
    (σ : (multiFrameLanguage Unit).Sentence) : Prop :=
  @FirstOrder.Language.Sentence.Realize _ F.World
    (PaperLib.MultiModal.KripkeFrame.toStructure F) σ

/-- Definitional expansion of `MultiModal.KripkeFrame.SatisfiesSentence`. -/
lemma KripkeFrame.satisfiesSentence_def (F : KripkeFrame.{0, w} Unit)
    (σ : (multiFrameLanguage Unit).Sentence) :
    F.SatisfiesSentence σ =
      @FirstOrder.Language.Sentence.Realize _ F.World
        (PaperLib.MultiModal.KripkeFrame.toStructure F) σ := by rfl

/-- Unfolding characterization of `MultiModal.KripkeFrame.SatisfiesSentence`. -/
@[simp, grind =] theorem KripkeFrame.satisfiesSentence_iff {F : KripkeFrame.{0, w} Unit}
    {σ : (multiFrameLanguage Unit).Sentence} :
    F.SatisfiesSentence σ ↔
      @FirstOrder.Language.Sentence.Realize _ F.World
        (PaperLib.MultiModal.KripkeFrame.toStructure F) σ := by exact Iff.rfl

/-- The first-order theory $\mathrm{Th}(\mathcal{C})$ of a class $\mathcal{C}$ of unimodal Kripke
frames. -/
def kripkeClassTheory (C : Set (KripkeFrame.{0, w} Unit)) :
    (multiFrameLanguage Unit).Theory :=
  {σ | ∀ F ∈ C, F.SatisfiesSentence σ}

/-- Definitional expansion of `MultiModal.kripkeClassTheory`. -/
lemma kripkeClassTheory_def (C : Set (KripkeFrame.{0, w} Unit)) :
    kripkeClassTheory C = {σ | ∀ F ∈ C, F.SatisfiesSentence σ} := by rfl

/-- Membership characterization for `MultiModal.kripkeClassTheory`. -/
theorem mem_kripkeClassTheory_iff {C : Set (KripkeFrame.{0, w} Unit)}
    {σ : (multiFrameLanguage Unit).Sentence} :
    σ ∈ kripkeClassTheory C ↔ ∀ F ∈ C, F.SatisfiesSentence σ := by exact Iff.rfl

/-- Enlarging a frame class shrinks its first-order theory. -/
theorem kripkeClassTheory_antitone {C₁ C₂ : Set (KripkeFrame.{0, w} Unit)} (h : C₁ ⊆ C₂) :
    kripkeClassTheory C₂ ⊆ kripkeClassTheory C₁ :=
  fun _ hσ F hF ↦ hσ F (h hF)

/-- The first-order theory of any class of unimodal Kripke frames is deductively closed. -/
theorem isDeductivelyClosed_kripkeClassTheory (C : Set (KripkeFrame.{0, w} Unit)) :
    (kripkeClassTheory C).IsDeductivelyClosed := by
  intro σ hσ F hF
  let _ : (multiFrameLanguage Unit).Structure F.World :=
    PaperLib.MultiModal.KripkeFrame.toStructure F
  have : (kripkeClassTheory C).Model F.World :=
    (Theory.model_iff (kripkeClassTheory C)).2 fun τ hτ ↦ hτ F hF
  exact hσ.realize_sentence F.World

/-- A modal formula `φ` and a first-order frame sentence `σ` *correspond* in a class `C` of
unimodal Kripke frames if they define the same subclass of `C`. -/
def CorrespondsIn {P : Type v} (C : Set (KripkeFrame.{0, w} Unit)) (φ : Formula Unit P)
    (σ : (multiFrameLanguage Unit).Sentence) : Prop :=
  ∀ F ∈ C, φ.KripkeValidOnFrame F.rel ↔ F.SatisfiesSentence σ

/-- Definitional expansion of `MultiModal.CorrespondsIn`. -/
lemma correspondsIn_def {P : Type v} (C : Set (KripkeFrame.{0, w} Unit)) (φ : Formula Unit P)
    (σ : (multiFrameLanguage Unit).Sentence) :
    CorrespondsIn C φ σ =
      ∀ F ∈ C, φ.KripkeValidOnFrame F.rel ↔ F.SatisfiesSentence σ := by rfl

/-- Unfolding characterization of `MultiModal.CorrespondsIn`. -/
@[simp, grind =] theorem correspondsIn_iff {P : Type v} {C : Set (KripkeFrame.{0, w} Unit)}
    {φ : Formula Unit P} {σ : (multiFrameLanguage Unit).Sentence} :
    CorrespondsIn C φ σ ↔
      ∀ F ∈ C, φ.KripkeValidOnFrame F.rel ↔ F.SatisfiesSentence σ := by exact Iff.rfl

/-- A modal formula `φ` is *first-order definable* in a frame class `C` if there is a first-order
frame sentence corresponding to `φ` in `C`. -/
def IsFirstOrderDefinableIn {P : Type v} (C : Set (KripkeFrame.{0, w} Unit))
    (φ : Formula Unit P) : Prop :=
  ∃ σ : (multiFrameLanguage Unit).Sentence,
    ∀ F ∈ C, φ.KripkeValidOnFrame F.rel ↔ F.SatisfiesSentence σ

/-- Definitional expansion of `MultiModal.IsFirstOrderDefinableIn`. -/
lemma isFirstOrderDefinableIn_def {P : Type v} (C : Set (KripkeFrame.{0, w} Unit))
    (φ : Formula Unit P) :
    IsFirstOrderDefinableIn C φ =
      ∃ σ : (multiFrameLanguage Unit).Sentence,
        ∀ F ∈ C, φ.KripkeValidOnFrame F.rel ↔ F.SatisfiesSentence σ := by rfl

/-- Unfolding characterization of `MultiModal.IsFirstOrderDefinableIn`. -/
@[simp, grind =] theorem isFirstOrderDefinableIn_iff {P : Type v}
    {C : Set (KripkeFrame.{0, w} Unit)} {φ : Formula Unit P} :
    IsFirstOrderDefinableIn C φ ↔
      ∃ σ : (multiFrameLanguage Unit).Sentence,
        ∀ F ∈ C, φ.KripkeValidOnFrame F.rel ↔ F.SatisfiesSentence σ := by exact Iff.rfl

/-- A first-order frame sentence `σ` is *modally definable* over variable type `P` in a frame
class `C` if there is a modal formula corresponding to `σ` in `C`. -/
def IsModallyDefinableIn (P : Type v) (C : Set (KripkeFrame.{0, w} Unit))
    (σ : (multiFrameLanguage Unit).Sentence) : Prop :=
  ∃ φ : Formula Unit P, ∀ F ∈ C, φ.KripkeValidOnFrame F.rel ↔ F.SatisfiesSentence σ

/-- Definitional expansion of `MultiModal.IsModallyDefinableIn`. -/
lemma isModallyDefinableIn_def (P : Type v) (C : Set (KripkeFrame.{0, w} Unit))
    (σ : (multiFrameLanguage Unit).Sentence) :
    IsModallyDefinableIn P C σ =
      ∃ φ : Formula Unit P,
        ∀ F ∈ C, φ.KripkeValidOnFrame F.rel ↔ F.SatisfiesSentence σ := by rfl

/-- Unfolding characterization of `MultiModal.IsModallyDefinableIn`. -/
@[simp, grind =] theorem isModallyDefinableIn_iff {P : Type v}
    {C : Set (KripkeFrame.{0, w} Unit)} {σ : (multiFrameLanguage Unit).Sentence} :
    IsModallyDefinableIn P C σ ↔
      ∃ φ : Formula Unit P,
        ∀ F ∈ C, φ.KripkeValidOnFrame F.rel ↔ F.SatisfiesSentence σ := by exact Iff.rfl

/-- Correspondence witnesses first-order definability of the modal formula in `C`. -/
theorem CorrespondsIn.isFirstOrderDefinableIn {P : Type v} {C : Set (KripkeFrame.{0, w} Unit)}
    {φ : Formula Unit P} {σ : (multiFrameLanguage Unit).Sentence} (h : CorrespondsIn C φ σ) :
    IsFirstOrderDefinableIn C φ :=
  ⟨σ, h⟩

/-- Correspondence witnesses modal definability of the first-order sentence in `C`. -/
theorem CorrespondsIn.isModallyDefinableIn {P : Type v} {C : Set (KripkeFrame.{0, w} Unit)}
    {φ : Formula Unit P} {σ : (multiFrameLanguage Unit).Sentence} (h : CorrespondsIn C φ σ) :
    IsModallyDefinableIn P C σ :=
  ⟨φ, h⟩

/-- Explicit computable encoding of the single-relation frame signature
`FirstOrder.Language.multiFrameLanguage Unit`, assigning code `0` to the unique binary relation
symbol. -/
@[instance_reducible]
def computableMultiFrameLanguageUnit :
    ComputableLanguage (multiFrameLanguage Unit) where
  encodeFunc {_} f := f.elim
  encodeFunc_injective {_} f := f.elim
  encodeRel {n} r := match n, r with
    | 2, () => 0
    | 0, r => r.elim
    | 1, r => r.elim
    | _ + 3, r => r.elim
  encodeRel_injective {n} r₁ r₂ _ := by
    match n, r₁, r₂ with
    | 2, (), () => rfl
    | 0, r, _ => exact r.elim
    | 1, r, _ => exact r.elim
    | _ + 3, r, _ => exact r.elim
  computablePred_funcRange := by
    have hpred : ComputablePred (fun _ : ℕ × ℕ ↦ False) :=
      (Computable.computablePred (p := fun _ : ℕ × ℕ ↦ (false : Bool) = true)
        (Primrec.const false).to_comp).of_eq (fun _ ↦ by simp)
    exact hpred.of_eq fun p ↦ by
      simp only [false_iff, not_exists]
      intro f
      exact f.elim
  computablePred_relRange := by
    obtain ⟨hdec, hprim⟩ := PrimrecRel.comp Primrec.eq Primrec.id (Primrec.const (2, 0))
    have hpred : ComputablePred (fun p : ℕ × ℕ ↦ p = (2, 0)) := ⟨hdec, hprim.to_comp⟩
    refine hpred.of_eq fun p ↦ ?_
    rcases p with ⟨n, c⟩
    constructor
    · rintro h
      cases h
      exact ⟨(), rfl⟩
    · rintro ⟨r, hr⟩
      match n, r with
      | 2, () =>
        cases hr
        rfl
      | 0, r => exact r.elim
      | 1, r => exact r.elim
      | _ + 3, r => exact r.elim

/-- The unique binary accessibility symbol of `multiFrameLanguage Unit` has code `0`. -/
@[simp] theorem computableMultiFrameLanguageUnit_encodeRel_two :
    computableMultiFrameLanguageUnit.encodeRel (multiFrameAccRel ()) = 0 := by rfl

/-- Scoped `ComputableLanguage` instance for `FirstOrder.Language.multiFrameLanguage Unit` inside
`namespace MultiModal`. -/
scoped instance instComputableLanguageMultiFrameLanguageUnit :
    ComputableLanguage (multiFrameLanguage Unit) :=
  computableMultiFrameLanguageUnit

end FirstOrderFrameTheory

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- There exists a nontrivial Euclidean Kripke frame that is neither reflexive nor symmetric
(namely `Fin 2` with edges `(0, 1)` and `(1, 1)`). -/
theorem exists_nontrivial_euclidean_kripkeFrame :
    ∃ (F : KripkeFrame.{0, 0} Unit) (_ : Nontrivial F.World),
      F.IsEuclidean ∧ ¬ (∀ w : F.World, (w, w) ∈ F.rel ()) ∧ ¬ F.IsSymmetric := by
  let F : KripkeFrame.{0, 0} Unit :=
    { World := Fin 2
      nonempty := ⟨0⟩
      rel := fun _ ↦ {p : Fin 2 × Fin 2 | p.2 = 1} }
  refine ⟨F, inferInstance, ?_, ?_, ?_⟩
  · intro w v u hwv hwu
    exact hwu
  · intro hrefl
    have h0 : ((0 : Fin 2), (0 : Fin 2)) ∈ F.rel () := hrefl 0
    exact absurd h0 (by decide)
  · intro hsymm
    have h10 : ((1 : Fin 2), (0 : Fin 2)) ∈ F.rel () := hsymm (w := 0) (v := 1) rfl
    exact absurd h10 (by decide)

/-- There exists a nontrivial unimodal Kripke frame with a nonempty accessibility relation that is
not Euclidean (namely `Fin 2` with the single edge `(0, 1)`). -/
theorem exists_nontrivial_not_euclidean_kripkeFrame :
    ∃ (F : KripkeFrame.{0, 0} Unit) (_ : Nontrivial F.World),
      ¬ F.IsEuclidean ∧ ∃ w v : F.World, (w, v) ∈ F.rel () := by
  let F : KripkeFrame.{0, 0} Unit :=
    { World := Fin 2
      nonempty := ⟨0⟩
      rel := fun _ ↦ {(0, 1)} }
  refine ⟨F, inferInstance, ?_, 0, 1, rfl⟩
  intro heucl
  have h11 : ((1 : Fin 2), (1 : Fin 2)) ∈ F.rel () := heucl (w := 0) (v := 1) (u := 1) rfl rfl
  have : ((1 : Fin 2), (1 : Fin 2)) = (0, 1) := h11
  exact absurd (congrArg Prod.fst this) (by decide)

end Witnesses

end MultiModal
