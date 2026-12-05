module

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.DirectLimit

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Order.Directed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Diagrams, Robinson's Joint Consistency, Craig Interpolation, and Beth Definability

Develops the first-order diagram hierarchy (`positiveDiagram`, `basicDiagram`,
`fullElementaryDiagram`), Tarski–Vaught elementary chain theorem, Abraham Robinson's Joint
Consistency Theorem via alternating elementary chains, Craig's Interpolation Theorem,
Beth's Definability Theorem, and concrete sharpness witnesses using standard Lean axioms.
-/

public section

namespace PaperLib.ModelTheory.AECContinuousRobinson

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u v u' v' u₀ v₀ u₁ v₁ u₂ v₂ w w'

/-! ### Private Semantic Helpers -/

private theorem realize_onSentence_reduct {L : Language.{u, v}} {L' : Language.{u', v'}}
    (ι : L →ᴸ L') (M : Type w) [L'.Structure M] (φ : L.Sentence) :
    M ⊨ ι.onSentence φ ↔ @Sentence.Realize L M (ι.reduct M) φ :=
  @LHom.realize_onSentence L L' M (ι.reduct M) _ ι (LHom.isExpansionOn_reduct ι M) φ

private theorem model_reduct_of_model_onTheory {L : Language.{u, v}} {L' : Language.{u', v'}}
    (ι : L →ᴸ L') (M : Type w) [L'.Structure M] {T : L.Theory} (hM : M ⊨ ι.onTheory T) :
    @Theory.Model L M (ι.reduct M) T :=
  let _ : L.Structure M := ι.reduct M
  ⟨fun φ hφ => (realize_onSentence_reduct ι M φ).mp
    (@Theory.realize_sentence_of_mem L' M _ _ hM _ ⟨φ, hφ, rfl⟩)⟩

private theorem onTerm_comp {L₁ : Language.{u₀, v₀}} {L₂ : Language.{u₁, v₁}}
    {L₃ : Language.{u₂, v₂}} (g : L₂ →ᴸ L₃) (f : L₁ →ᴸ L₂) {α : Type*} (t : L₁.Term α) :
    (g.comp f).onTerm t = g.onTerm (f.onTerm t) := by
  induction t with | var _ => rfl | func _ _ ih => simp only [LHom.onTerm, LHom.comp_onFunction, ih]

private theorem onBoundedFormula_comp {L₁ : Language.{u₀, v₀}} {L₂ : Language.{u₁, v₁}}
    {L₃ : Language.{u₂, v₂}} (g : L₂ →ᴸ L₃) (f : L₁ →ᴸ L₂) {α : Type*} {n : ℕ}
    (φ : L₁.BoundedFormula α n) :
    (g.comp f).onBoundedFormula φ = g.onBoundedFormula (f.onBoundedFormula φ) := by
  induction φ with
  | falsum => rfl
  | equal _ _ => simp only [LHom.onBoundedFormula, Term.bdEqual, onTerm_comp]
  | rel _ ts =>
    simp only [LHom.onBoundedFormula, Relations.boundedFormula, LHom.comp_onRelation]
    exact congrArg _ (funext fun i => onTerm_comp g f (ts i))
  | imp _ _ ih₁ ih₂ => simp only [LHom.onBoundedFormula, ih₁, ih₂]
  | all _ ih => simp only [LHom.onBoundedFormula, ih]

private theorem onSentence_comp {L₁ : Language.{u₀, v₀}} {L₂ : Language.{u₁, v₁}}
    {L₃ : Language.{u₂, v₂}} (g : L₂ →ᴸ L₃) (f : L₁ →ᴸ L₂) (φ : L₁.Sentence) :
    (g.comp f).onSentence φ = g.onSentence (f.onSentence φ) := onBoundedFormula_comp g f φ

private theorem onTerm_relabel {L₁ : Language.{u₀, v₀}} {L₂ : Language.{u₁, v₁}} (f : L₁ →ᴸ L₂)
    {α β : Type*} (g : α → β) (t : L₁.Term α) :
    f.onTerm (t.relabel g) = (f.onTerm t).relabel g := by
  induction t with | var _ => rfl | func _ _ ih => simp only [Term.relabel, LHom.onTerm, ih]

private theorem onTerm_subst {L₁ : Language.{u₀, v₀}} {L₂ : Language.{u₁, v₁}} (f : L₁ →ᴸ L₂)
    {α β : Type*} (t : L₁.Term α) (g : α → L₁.Term β) :
    f.onTerm (t.subst g) = (f.onTerm t).subst (f.onTerm ∘ g) := by
  induction t with
  | var _ => rfl | func _ _ ih => simp only [Term.subst, LHom.onTerm, Function.comp_def, ih]

private theorem onBoundedFormula_subst {L₁ : Language.{u₀, v₀}} {L₂ : Language.{u₁, v₁}}
    (f : L₁ →ᴸ L₂) {α β : Type*} {n : ℕ} (φ : L₁.BoundedFormula α n) (g : α → L₁.Term β) :
    f.onBoundedFormula (φ.subst g) = (f.onBoundedFormula φ).subst (f.onTerm ∘ g) := by
  have hsub : ∀ {m : ℕ} (t : L₁.Term (α ⊕ Fin m)),
      f.onTerm (t.subst (Sum.elim (Term.relabel Sum.inl ∘ g) (Term.var ∘ Sum.inr))) =
      (f.onTerm t).subst (Sum.elim (Term.relabel Sum.inl ∘ (f.onTerm ∘ g))
        (Term.var ∘ Sum.inr)) := fun t => by
    rw [onTerm_subst]; congr 1; ext x; cases x with
    | inl a => exact onTerm_relabel f Sum.inl (g a) | inr _ => rfl
  induction φ with
  | falsum => rfl
  | equal _ _ => simp only [BoundedFormula.subst, BoundedFormula.mapTermRel, LHom.onBoundedFormula,
      Term.bdEqual, hsub]
  | rel _ ts =>
    simp only [BoundedFormula.subst, BoundedFormula.mapTermRel, LHom.onBoundedFormula,
      Relations.boundedFormula]; exact congrArg _ (funext fun i => hsub (ts i))
  | imp _ _ ih₁ ih₂ => simp only [BoundedFormula.subst, BoundedFormula.mapTermRel,
      LHom.onBoundedFormula] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
  | all _ ih => simp only [BoundedFormula.subst, BoundedFormula.mapTermRel,
      LHom.onBoundedFormula, id_eq] at ih ⊢; rw [ih]

private theorem realize_equivSentence_symm_iff {L : Language.{u, v}} {α : Type w} {M : Type w'}
    [L.Structure M] [(L.withConstants α).Structure M] [(L.lhomWithConstants α).IsExpansionOn M]
    (σ : L[[α]].Sentence) :
    (Formula.equivSentence.symm σ).Realize (fun a : α => (L.con a : M)) ↔ M ⊨ σ := by
  have hv : (fun a : α => (L.con a : M)) ∘ (Equiv.sumEmpty α Empty) =
      Sum.elim (fun a : α => (L.con a : M)) (default : Empty → M) :=
    funext fun x => match x with | Sum.inl _ => rfl | Sum.inr e => e.elim
  change (BoundedFormula.relabelEquiv (Equiv.sumEmpty α Empty)
      (BoundedFormula.constantsVarsEquiv σ)).Realize (fun a : α => (L.con a : M)) default ↔ _
  rw [BoundedFormula.realize_relabelEquiv, hv,
    BoundedFormula.realize_constantsVarsEquiv (L := L) (M := M) (φ := σ)]; rfl

private theorem models_not_of_not_isSatisfiable_union_singleton
    {L : Language.{u, v}} {T : L.Theory} {φ : L.Sentence}
    (hunsat : ¬ (T ∪ {φ}).IsSatisfiable) : T ⊨ᵇ φ.not := by
  rw [Theory.models_iff_not_satisfiable]; intro ⟨M⟩
  have hMnot : M ⊨ φ.not.not :=
    Theory.realize_sentence_of_mem (T ∪ {φ.not.not}) (Set.mem_union_right T (Set.mem_singleton _))
  have hMφ : M ⊨ φ := by
    rw [Sentence.realize_not, Sentence.realize_not] at hMnot; exact Classical.not_not.mp hMnot
  have _ : M ⊨ (T ∪ {φ}) := Theory.model_union_iff.mpr
    ⟨@Theory.Model.mono L M _ T (T ∪ {φ.not.not}) inferInstance Set.subset_union_left,
     Theory.model_singleton_iff.mpr hMφ⟩
  exact hunsat (Theory.Model.isSatisfiable M)

private theorem isSatisfiable_union_onTheory_of_forall_conj
    {L₀ : Language.{u₀, v₀}} {L₁ : Language.{u₁, v₁}} (ι : L₀ →ᴸ L₁)
    (T : L₁.Theory) (T₀ : L₀.Theory)
    (hconj : ∀ (S : Finset L₀.Sentence), (S : L₀.Theory) ⊆ T₀ →
      (T ∪ {ι.onSentence (BoundedFormula.iInf (fun s : S => s.1))}).IsSatisfiable) :
    (T ∪ ι.onTheory T₀).IsSatisfiable := by
  classical
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro F hF
  let FC : Finset L₁.Sentence := F.filter (fun ψ => ψ ∈ ι.onTheory T₀)
  have hFC : ∀ ψ : FC, ∃ θ : L₀.Sentence, θ ∈ T₀ ∧ ι.onSentence θ = ψ.1 := fun ψ => by
    simpa only [LHom.onTheory, Set.mem_image] using (Finset.mem_filter.mp ψ.2).2
  let S : Finset L₀.Sentence := FC.attach.image (fun ψ => (hFC ψ).choose)
  obtain ⟨M⟩ := hconj S fun θ hθ => by
    rcases Finset.mem_image.mp hθ with ⟨ψ, _, rfl⟩; exact (hFC ψ).choose_spec.1
  have hMT : M ⊨ T :=
    @Theory.Model.mono L₁ M _ T (T ∪ {ι.onSentence (BoundedFormula.iInf (fun s : S => s.1))})
      inferInstance Set.subset_union_left
  have hred : @Sentence.Realize L₀ M (ι.reduct M) (BoundedFormula.iInf (fun s : S => s.1)) :=
    (realize_onSentence_reduct ι M _).mp <|
      Theory.realize_sentence_of_mem (T ∪ {ι.onSentence (BoundedFormula.iInf (fun s : S => s.1))})
        (Set.mem_union_right T (Set.mem_singleton _))
  have _ : M ⊨ (F : L₁.Theory) := ⟨fun ψ hψ => by
    by_cases hψC : ψ ∈ ι.onTheory T₀
    · let ψ' : FC := ⟨ψ, Finset.mem_filter.mpr ⟨hψ, hψC⟩⟩
      have hredψ : @Sentence.Realize L₀ M (ι.reduct M) (hFC ψ').choose := by
        let _ : L₀.Structure M := ι.reduct M
        change BoundedFormula.Realize (BoundedFormula.iInf _) (default : Empty → M) default at hred
        rw [BoundedFormula.realize_iInf] at hred
        exact hred ⟨(hFC ψ').choose, Finset.mem_image.mpr ⟨ψ', Finset.mem_attach _ _, rfl⟩⟩
      have heqψ : ι.onSentence (hFC ψ').choose = ψ := (hFC ψ').choose_spec.2
      rw [← heqψ]; exact (realize_onSentence_reduct ι M _).mpr hredψ
    · rcases hF hψ with h1 | h2
      · exact @Theory.realize_sentence_of_mem L₁ M _ T hMT _ h1
      · exact absurd h2 hψC⟩
  exact Theory.Model.isSatisfiable M

/-! ### Section 1: Positive, Basic, and Elementary Diagrams -/

section Diagrams

/-- The positive diagram of `M`: all atomic `L[[M]]`-sentences satisfied by `M`. -/
def positiveDiagram (L : Language.{u, v}) (M : Type w) [L.Structure M] : L[[M]].Theory :=
  { φ : L[[M]].Sentence | φ.IsAtomic ∧ M ⊨ φ }

/-- Definitional unfolding of `positiveDiagram`. -/
theorem positiveDiagram_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    positiveDiagram L M = { φ : L[[M]].Sentence | φ.IsAtomic ∧ M ⊨ φ } := by rfl

/-- Membership characterization for `positiveDiagram`. -/
@[simp] theorem mem_positiveDiagram_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {φ : L[[M]].Sentence} : φ ∈ positiveDiagram L M ↔ φ.IsAtomic ∧ M ⊨ φ := by rfl

/-- The basic diagram of `M`: all quantifier-free `L[[M]]`-sentences satisfied by `M`. -/
def basicDiagram (L : Language.{u, v}) (M : Type w) [L.Structure M] : L[[M]].Theory :=
  { φ : L[[M]].Sentence | φ.IsQF ∧ M ⊨ φ }

/-- Definitional unfolding of `basicDiagram`. -/
theorem basicDiagram_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    basicDiagram L M = { φ : L[[M]].Sentence | φ.IsQF ∧ M ⊨ φ } := by rfl

/-- Membership characterization for `basicDiagram`. -/
@[simp] theorem mem_basicDiagram_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {φ : L[[M]].Sentence} : φ ∈ basicDiagram L M ↔ φ.IsQF ∧ M ⊨ φ := by rfl

/-- Every negated atomic sentence true in `M` belongs to `basicDiagram L M`. -/
theorem mem_basicDiagram_of_isAtomic_not {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {φ : L[[M]].Sentence} (hA : φ.IsAtomic) (hM : M ⊨ φ.not) : φ.not ∈ basicDiagram L M :=
  ⟨hA.isQF.not, hM⟩

/-- The full elementary diagram of `M`, agreeing with `L.elementaryDiagram M`. -/
def fullElementaryDiagram (L : Language.{u, v}) (M : Type w) [L.Structure M] : L[[M]].Theory :=
  L.elementaryDiagram M

/-- Definitional unfolding of `fullElementaryDiagram`. -/
theorem fullElementaryDiagram_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    fullElementaryDiagram L M = L.elementaryDiagram M := by rfl

/-- Membership characterization for `fullElementaryDiagram`. -/
@[simp] theorem mem_fullElementaryDiagram_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {φ : L[[M]].Sentence} : φ ∈ fullElementaryDiagram L M ↔ M ⊨ φ := by rfl

/-- The positive diagram is contained in the basic diagram. -/
theorem positiveDiagram_subset_basicDiagram (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    positiveDiagram L M ⊆ basicDiagram L M := fun _ h => ⟨h.1.isQF, h.2⟩

/-- The basic diagram is contained in the full elementary diagram. -/
theorem basicDiagram_subset_fullElementaryDiagram (L : Language.{u, v}) (M : Type w)
    [L.Structure M] : basicDiagram L M ⊆ fullElementaryDiagram L M := fun _ h => h.2

/-- The positive diagram is contained in the full elementary diagram. -/
theorem positiveDiagram_subset_fullElementaryDiagram (L : Language.{u, v}) (M : Type w)
    [L.Structure M] : positiveDiagram L M ⊆ fullElementaryDiagram L M :=
  (positiveDiagram_subset_basicDiagram L M).trans (basicDiagram_subset_fullElementaryDiagram L M)

private theorem realize_term_withConstants_hom {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M →[L] N) {α : Type*} (v : α → M) (t : L[[M]].Term α) :
    @Term.realize L[[M]] N (@withConstantsStructure L N _ M (constantsOn.structure f)) α
      (f ∘ v) t = f (t.realize v) := by
  let _ : (constantsOn M).Structure N := constantsOn.structure f
  induction t with
  | var _ => rfl
  | func g ts ih => cases g with
    | inl gL =>
      simp only [Term.realize, withConstants_funMap_sumInl]
      rw [f.map_fun]; exact congrArg (funMap gL) (funext ih)
    | inr c => rename_i n; cases n with | zero => rfl | succ _ => exact PEmpty.elim c

private theorem realize_rel_const {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure N] [(L.withConstants M).Structure N] [(L.lhomWithConstants M).IsExpansionOn N]
    {n : ℕ} (R : L.Relations n) (x : Fin n → M) :
    N ⊨ (Relations.formula (Sum.inl R : L[[M]].Relations n)
      (fun i => Constants.term (L.con (x i))) : L[[M]].Sentence) ↔
      RelMap R (fun i => (L.con (x i) : N)) := by
  change BoundedFormula.Realize _ (default : Empty → N) default ↔ _
  dsimp only [Relations.formula, Relations.boundedFormula, BoundedFormula.Realize]
  simp only [Term.realize_relabel, withConstants_relMap_sumInl, Term.realize_constants]

/-- An `L`-homomorphism `f : M →[L] N` makes `N` a model of `positiveDiagram L M`. -/
theorem models_positiveDiagram_of_hom {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M →[L] N) :
    @Theory.Model L[[M]] N (@withConstantsStructure L N _ M (constantsOn.structure f))
      (positiveDiagram L M) := by
  let _ : (constantsOn M).Structure N := constantsOn.structure f
  refine ⟨fun φ ⟨hA, hM⟩ => ?_⟩; change BoundedFormula.Realize φ (default : Empty → N) default
  have hM' : BoundedFormula.Realize φ (default : Empty → M) default := hM
  have hse : f ∘ Sum.elim (default : Empty → M) (default : Fin 0 → M) =
      Sum.elim (default : Empty → N) (default : Fin 0 → N) :=
    funext fun x => match x with | Sum.inl e => e.elim | Sum.inr i => Fin.elim0 i
  cases hA with
  | equal t₁ t₂ =>
    rw [BoundedFormula.realize_bdEqual] at hM' ⊢
    have ht₁ := realize_term_withConstants_hom f (Sum.elim (default : Empty → M) default) t₁
    have ht₂ := realize_term_withConstants_hom f (Sum.elim (default : Empty → M) default) t₂
    rw [hse] at ht₁ ht₂; rw [ht₁, ht₂, hM']
  | rel R ts =>
    rw [BoundedFormula.realize_rel] at hM' ⊢; cases R with | inr e => exact e.elim | inl RL =>
      simp only [withConstants_relMap_sumInl] at hM' ⊢
      rw [show (fun i => Term.realize (Sum.elim (default : Empty → N) default) (ts i)) =
          f ∘ (fun i => Term.realize (Sum.elim (default : Empty → M) default) (ts i)) from
        funext fun i => by
          have hti := realize_term_withConstants_hom f
            (Sum.elim (default : Empty → M) default) (ts i)
          rw [hse] at hti; exact hti]
      exact f.map_rel RL _ hM'

/-- Any `L[[M]]`-expansion of `N` modeling `positiveDiagram L M` induces `M →[L] N`. -/
def homOfModelsPositiveDiagram (L : Language.{u, v}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] [(L.withConstants M).Structure N]
    [(L.lhomWithConstants M).IsExpansionOn N] [N ⊨ positiveDiagram L M] : M →[L] N where
  toFun m := (L.con m : N)
  map_fun' {n} f x := by
    let φ : L[[M]].Sentence := Term.equal (Term.func (Sum.inl f : L[[M]].Functions n)
      (fun i => Constants.term (L.con (x i)))) (Constants.term (L.con (funMap f x)))
    have hN : N ⊨ φ := Theory.realize_sentence_of_mem (positiveDiagram L M)
      ⟨BoundedFormula.IsAtomic.equal _ _, by
        change BoundedFormula.Realize φ (default : Empty → M) default
        simp only [φ, Term.equal, BoundedFormula.realize_bdEqual, Term.realize_relabel,
          Term.realize, withConstants_funMap_sumInl, Term.realize_constants]; rfl⟩
    change BoundedFormula.Realize φ (default : Empty → N) default at hN
    simp only [φ, Term.equal, BoundedFormula.realize_bdEqual, Term.realize_relabel,
      Term.realize, withConstants_funMap_sumInl, Term.realize_constants] at hN; exact hN.symm
  map_rel' {n} R x hR := (realize_rel_const (N := N) R x).mp <|
    Theory.realize_sentence_of_mem (positiveDiagram L M)
      ⟨BoundedFormula.IsAtomic.rel _ _, (realize_rel_const (N := M) R x).mpr hR⟩

/-- Evaluation of `homOfModelsPositiveDiagram` at `m : M`. -/
@[simp] theorem homOfModelsPositiveDiagram_apply (L : Language.{u, v}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] [(L.withConstants M).Structure N]
    [(L.lhomWithConstants M).IsExpansionOn N] [N ⊨ positiveDiagram L M] (m : M) :
    homOfModelsPositiveDiagram L M N m = (L.con m : N) := by rfl

/-- `c : M → N` underlies an `L`-homomorphism iff `(N, c)` models `positiveDiagram L M`. -/
theorem isHom_iff_models_positiveDiagram {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (c : M → N) :
    (∃ f : M →[L] N, (f : M → N) = c) ↔
      @Theory.Model L[[M]] N (@withConstantsStructure L N _ M (constantsOn.structure c))
        (positiveDiagram L M) := by
  refine ⟨by rintro ⟨f, rfl⟩; exact models_positiveDiagram_of_hom f, fun hM => ?_⟩
  let _ : (constantsOn M).Structure N := constantsOn.structure c
  have _ : N ⊨ positiveDiagram L M := hM; exact ⟨homOfModelsPositiveDiagram L M N, rfl⟩

/-- Bidirectional characterization of `L`-homomorphisms via the positive diagram. -/
theorem exists_hom_iff_exists_expansion_models_positiveDiagram (L : Language.{u, v}) (M : Type w)
    (N : Type w') [L.Structure M] [L.Structure N] :
    Nonempty (M →[L] N) ↔ ∃ c : M → N,
      @Theory.Model L[[M]] N (@withConstantsStructure L N _ M (constantsOn.structure c))
        (positiveDiagram L M) :=
  ⟨fun ⟨f⟩ => ⟨f, models_positiveDiagram_of_hom f⟩,
   fun ⟨c, hc⟩ => let ⟨f, _⟩ := (isHom_iff_models_positiveDiagram c).mpr hc; ⟨f⟩⟩

/-- An `L`-embedding `f : M ↪[L] N` makes `N` a model of `basicDiagram L M`. -/
theorem models_basicDiagram_of_embedding {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N) :
    @Theory.Model L[[M]] N (@withConstantsStructure L N _ M (constantsOn.structure f))
      (basicDiagram L M) := by
  let _ : (constantsOn M).Structure N := constantsOn.structure f
  let f' : M ↪[L[[M]]] N :=
    { toFun := f, inj' := f.injective
      map_fun' := fun {n} g x => by cases g with
        | inl gL => simp only [withConstants_funMap_sumInl]; exact f.map_fun gL x
        | inr c => cases n with | zero => rfl | succ _ => exact PEmpty.elim c
      map_rel' := fun {n} R x => by cases R with
        | inl RL => simp only [withConstants_relMap_sumInl]; exact f.map_rel RL x
        | inr e => exact e.elim }
  refine ⟨fun φ ⟨hQF, hM⟩ => ?_⟩
  have h1 : (f' ∘ (default : Empty → M)) = default := funext fun e => e.elim
  have h2 : (f' ∘ (default : Fin 0 → M)) = default := funext fun i => Fin.elim0 i
  have h := hQF.realize_embedding f' (v := (default : Empty → M)) (xs := default)
  rw [h1, h2] at h; exact h.mpr hM

/-- Any `L[[M]]`-expansion of `N` modeling `basicDiagram L M` induces `M ↪[L] N`. -/
def embeddingOfModelsBasicDiagram (L : Language.{u, v}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] [(L.withConstants M).Structure N]
    [(L.lhomWithConstants M).IsExpansionOn N] [N ⊨ basicDiagram L M] : M ↪[L] N where
  toFun m := (L.con m : N)
  inj' a b hab := by
    by_contra hne
    let ψ : L[[M]].Sentence := Term.equal (Constants.term (L.con a)) (Constants.term (L.con b))
    have hN : N ⊨ ψ.not := Theory.realize_sentence_of_mem (basicDiagram L M)
      (mem_basicDiagram_of_isAtomic_not (BoundedFormula.IsAtomic.equal _ _) (by
        rw [Sentence.realize_not]; change ¬ BoundedFormula.Realize ψ (default : Empty → M) default
        simp only [ψ, Term.equal, BoundedFormula.realize_bdEqual, Term.realize_relabel,
          Term.realize_constants]; exact hne))
    rw [Sentence.realize_not] at hN; change ¬ BoundedFormula.Realize ψ (default : Empty →
      N) default at hN
    simp only [ψ, Term.equal, BoundedFormula.realize_bdEqual, Term.realize_relabel,
      Term.realize_constants] at hN; exact hN hab
  map_fun' {n} f x :=
    let _ : N ⊨ positiveDiagram L M :=
      Theory.Model.mono ‹N ⊨ basicDiagram L M› (positiveDiagram_subset_basicDiagram L M)
    (homOfModelsPositiveDiagram L M N).map_fun f x
  map_rel' {n} R x :=
    let _ : N ⊨ positiveDiagram L M :=
      Theory.Model.mono ‹N ⊨ basicDiagram L M› (positiveDiagram_subset_basicDiagram L M)
    ⟨fun hRN => by
      by_contra hRM
      have hmem : (Relations.formula (Sum.inl R : L[[M]].Relations n)
          (fun i => Constants.term (L.con (x i))) : L[[M]].Sentence).not ∈ basicDiagram L M :=
        mem_basicDiagram_of_isAtomic_not (BoundedFormula.IsAtomic.rel _ _)
          ((Sentence.realize_not (M := M) (φ := _)).mpr fun h =>
            hRM ((realize_rel_const (N := M) R x).mp h))
      exact ((Sentence.realize_not (M := N) (φ := _)).mp
        (Theory.realize_sentence_of_mem (basicDiagram L M) hmem))
        ((realize_rel_const (N := N) R x).mpr hRN),
     fun hRM => (homOfModelsPositiveDiagram L M N).map_rel R x hRM⟩

/-- Evaluation of `embeddingOfModelsBasicDiagram` at `m : M`. -/
@[simp] theorem embeddingOfModelsBasicDiagram_apply (L : Language.{u, v}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] [(L.withConstants M).Structure N]
    [(L.lhomWithConstants M).IsExpansionOn N] [N ⊨ basicDiagram L M] (m : M) :
    embeddingOfModelsBasicDiagram L M N m = (L.con m : N) := by rfl

/-- `c : M → N` underlies an `L`-embedding iff `(N, c)` models `basicDiagram L M`. -/
theorem isEmbedding_iff_models_basicDiagram {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (c : M → N) :
    (∃ f : M ↪[L] N, (f : M → N) = c) ↔
      @Theory.Model L[[M]] N (@withConstantsStructure L N _ M (constantsOn.structure c))
        (basicDiagram L M) := by
  refine ⟨by rintro ⟨f, rfl⟩; exact models_basicDiagram_of_embedding f, fun hM => ?_⟩
  let _ : (constantsOn M).Structure N := constantsOn.structure c
  have _ : N ⊨ basicDiagram L M := hM; exact ⟨embeddingOfModelsBasicDiagram L M N, rfl⟩

/-- Bidirectional characterization of `L`-embeddings via the basic diagram. -/
theorem exists_embedding_iff_exists_expansion_models_basicDiagram (L : Language.{u, v}) (M : Type w)
    (N : Type w') [L.Structure M] [L.Structure N] :
    Nonempty (M ↪[L] N) ↔ ∃ c : M → N,
      @Theory.Model L[[M]] N (@withConstantsStructure L N _ M (constantsOn.structure c))
        (basicDiagram L M) :=
  ⟨fun ⟨f⟩ => ⟨f, models_basicDiagram_of_embedding f⟩,
   fun ⟨c, hc⟩ => let ⟨f, _⟩ := (isEmbedding_iff_models_basicDiagram c).mpr hc; ⟨f⟩⟩

/-- An elementary embedding `f : M ↪ₑ[L] N` makes `N` a model of `fullElementaryDiagram L M`. -/
theorem models_fullElementaryDiagram_of_elementaryEmbedding {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N) :
    @Theory.Model L[[M]] N (@withConstantsStructure L N _ M (constantsOn.structure f))
      (fullElementaryDiagram L M) := by
  let _ : (constantsOn M).Structure N := constantsOn.structure f
  refine ⟨fun φ hM => ?_⟩
  have h1 := (BoundedFormula.realize_constantsVarsEquiv (M := M) (φ := φ)).mpr hM
  have h2 := (f.map_boundedFormula (BoundedFormula.constantsVarsEquiv φ)
      (Sum.elim (fun a : M => (L.con a : M)) (default : Empty → M)) default).mpr h1
  have hv : f ∘ Sum.elim (fun a : M => (L.con a : M)) (default : Empty → M) =
      Sum.elim (fun a : M => (L.con a : N)) (default : Empty → N) :=
    funext fun x => match x with | Sum.inl _ => rfl | Sum.inr e => e.elim
  have hxs : f ∘ (default : Fin 0 → M) = default := funext fun i => Fin.elim0 i
  rw [hv, hxs] at h2; exact (BoundedFormula.realize_constantsVarsEquiv (M := N) (φ := φ)).mp h2

/-- Any `L[[M]]`-expansion of `N` modeling `fullElementaryDiagram L M` induces `M ↪ₑ[L] N`. -/
def elementaryEmbeddingOfModelsFullElementaryDiagram (L : Language.{u, v}) (M : Type w)
    (N : Type w') [L.Structure M] [L.Structure N] [(L.withConstants M).Structure N]
    [(L.lhomWithConstants M).IsExpansionOn N] [h : N ⊨ fullElementaryDiagram L M] : M ↪ₑ[L] N :=
  have _ : N ⊨ L.elementaryDiagram M := h
  ElementaryEmbedding.ofModelsElementaryDiagram L M N

/-- Evaluation of `elementaryEmbeddingOfModelsFullElementaryDiagram` at `m : M`. -/
@[simp] theorem elementaryEmbeddingOfModelsFullElementaryDiagram_apply (L : Language.{u, v})
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] [(L.withConstants M).Structure N]
    [(L.lhomWithConstants M).IsExpansionOn N] [N ⊨ fullElementaryDiagram L M] (m : M) :
    elementaryEmbeddingOfModelsFullElementaryDiagram L M N m = (L.con m : N) := by rfl

/-- `c : M → N` underlies an elementary embedding iff `(N, c)` models
`fullElementaryDiagram L M`. -/
theorem isElementaryEmbedding_iff_models_fullElementaryDiagram {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] (c : M → N) :
    (∃ f : M ↪ₑ[L] N, (f : M → N) = c) ↔
      @Theory.Model L[[M]] N (@withConstantsStructure L N _ M (constantsOn.structure c))
        (fullElementaryDiagram L M) := by
  refine ⟨by rintro ⟨f, rfl⟩; exact models_fullElementaryDiagram_of_elementaryEmbedding f,
    fun hM => ?_⟩
  let _ : (constantsOn M).Structure N := constantsOn.structure c
  have _ : N ⊨ fullElementaryDiagram L M := hM
  exact ⟨elementaryEmbeddingOfModelsFullElementaryDiagram L M N, rfl⟩

/-- Bidirectional characterization of elementary embeddings via the full elementary diagram. -/
theorem exists_elementaryEmbedding_iff_exists_expansion_models_fullElementaryDiagram
    (L : Language.{u, v}) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    Nonempty (M ↪ₑ[L] N) ↔ ∃ c : M → N,
      @Theory.Model L[[M]] N (@withConstantsStructure L N _ M (constantsOn.structure c))
        (fullElementaryDiagram L M) :=
  ⟨fun ⟨f⟩ => ⟨f, models_fullElementaryDiagram_of_elementaryEmbedding f⟩, fun ⟨c, hc⟩ =>
    let ⟨f, _⟩ := (isElementaryEmbedding_iff_models_fullElementaryDiagram c).mpr hc; ⟨f⟩⟩
end Diagrams
/-! ### Section 2: Tarski–Vaught Elementary Chain Theorem -/
section ElementaryChain
variable {L : Language.{u, v}}
/-- The Tarski–Vaught elementary chain theorem for directed systems of elementary embeddings. -/
theorem tarskiVaught_directLimit {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {G : ι → Type w} [∀ i, L.Structure (G i)] (e : ∀ i j, i ≤ j → G i ↪ₑ[L] G j)
    [DirectedSystem G fun i j h => (e i j h).toEmbedding] :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (i : ι) (xs : Fin n → G i),
      φ.Realize default
        (Language.DirectLimit.of L ι G (fun i j h => (e i j h).toEmbedding) i ∘ xs) ↔
        φ.Realize default xs := by
  let f : ∀ i j, i ≤ j → G i ↪[L] G j := fun i j h => (e i j h).toEmbedding
  have hcomp : ∀ {i : ι} {m : ℕ} (xs : Fin m → G i),
      Sum.elim (default : Empty → Language.DirectLimit G f) (Language.DirectLimit.of L ι G f i ∘ xs)
      = Language.DirectLimit.of L ι G f i ∘ Sum.elim (default : Empty → G i) xs :=
    fun _ => funext fun x => match x with | Sum.inl a => a.elim | Sum.inr _ => rfl
  intro n φ; induction φ with
  | falsum => intro _ _; exact Iff.rfl
  | equal t₁ t₂ =>
    intro i xs
    change Term.realize (Sum.elim default (Language.DirectLimit.of L ι G f i ∘ xs)) t₁ =
        Term.realize (Sum.elim default (Language.DirectLimit.of L ι G f i ∘ xs)) t₂ ↔ _
    rw [hcomp, HomClass.realize_term, HomClass.realize_term]
    exact (Language.DirectLimit.of L ι G f i).injective.eq_iff
  | rel R ts =>
    intro i xs
    change RelMap R (fun k => Term.realize
        (Sum.elim default (Language.DirectLimit.of L ι G f i ∘ xs)) (ts k)) ↔ _
    simp_rw [hcomp, HomClass.realize_term]; exact (Language.DirectLimit.of L ι G f i).map_rel R _
  | imp _ _ ih₁ ih₂ => intro i xs; exact imp_congr (ih₁ i xs) (ih₂ i xs)
  | all φ ih =>
    intro i xs; simp only [BoundedFormula.Realize]; constructor
    · intro h a
      have hsnoc : Fin.snoc (Language.DirectLimit.of L ι G f i ∘ xs)
            (Language.DirectLimit.of L ι G f i a) =
          Language.DirectLimit.of L ι G f i ∘ Fin.snoc xs a := by
        ext j; refine Fin.lastCases ?_ ?_ j
        · simp only [Fin.snoc_last, Function.comp_apply]
        · intro k; simp only [Fin.snoc_castSucc, Function.comp_apply]
      specialize h (Language.DirectLimit.of L ι G f i a); rw [hsnoc] at h
      exact (ih i (Fin.snoc xs a)).mp h
    · intro h z; obtain ⟨j, b, rfl⟩ := Language.DirectLimit.exists_of z
      obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
      have hof_i : Language.DirectLimit.of L ι G f i ∘ xs =
          Language.DirectLimit.of L ι G f k ∘ (e i k hik ∘ xs) :=
        funext fun a => (Language.DirectLimit.of_f (f := f) (hij := hik) (x := xs a)).symm
      have hof_j : Language.DirectLimit.of L ι G f j b =
          Language.DirectLimit.of L ι G f k (e j k hjk b) :=
        (Language.DirectLimit.of_f (f := f) (hij := hjk) (x := b)).symm
      have hsnoc : Fin.snoc (Language.DirectLimit.of L ι G f i ∘ xs)
            (Language.DirectLimit.of L ι G f j b) =
          Language.DirectLimit.of L ι G f k ∘ Fin.snoc (e i k hik ∘ xs) (e j k hjk b) := by
        rw [hof_i, hof_j]; ext a; refine Fin.lastCases ?_ ?_ a
        · simp only [Fin.snoc_last, Function.comp_apply]
        · intro r; simp only [Fin.snoc_castSucc, Function.comp_apply]
      rw [hsnoc, ih k]
      have hdef : (e i k hik ∘ (default : Empty → G i)) = default := funext fun a => a.elim
      have hall := (e i k hik).map_boundedFormula φ.all default xs
      rw [hdef] at hall; exact (hall.mpr h) (e j k hjk b)

/-- Canonical elementary embedding from stage `i` into the direct limit. -/
noncomputable def directLimitElementaryOf {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {G : ι → Type w} [∀ i, L.Structure (G i)] (e : ∀ i j, i ≤ j → G i ↪ₑ[L] G j)
    [DirectedSystem G fun i j h => (e i j h).toEmbedding] (i : ι) :
    G i ↪ₑ[L] Language.DirectLimit G (fun i j h => (e i j h).toEmbedding) where
  toFun := Language.DirectLimit.of L ι G (fun i j h => (e i j h).toEmbedding) i
  map_formula' {_} φ xs := φ.realize_relabel_sumInr.symm.trans
    ((tarskiVaught_directLimit e (BoundedFormula.relabel Sum.inr φ) i xs).trans
      φ.realize_relabel_sumInr)

/-- Evaluation of `directLimitElementaryOf` agrees with `DirectLimit.of`. -/
@[simp] theorem directLimitElementaryOf_apply {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {G : ι → Type w} [∀ i, L.Structure (G i)]
    (e : ∀ i j, i ≤ j → G i ↪ₑ[L] G j)
    [DirectedSystem G fun i j h => (e i j h).toEmbedding] (i : ι) (x : G i) :
    directLimitElementaryOf e i x =
      Language.DirectLimit.of L ι G (fun i j h => (e i j h).toEmbedding) i x := by rfl

/-- Composed elementary transition maps along an `ℕ`-chain of elementary embeddings. -/
def natChainMap {G : ℕ → Type w} [∀ n, L.Structure (G n)]
    (step : ∀ n, G n ↪ₑ[L] G (n + 1)) : ∀ m n, m ≤ n → G m ↪ₑ[L] G n
  | m, 0, h => by
    have hm : m = 0 := Nat.eq_zero_of_le_zero h; subst hm; exact ElementaryEmbedding.refl L (G 0)
  | m, n + 1, h => if hlt : m ≤ n then (step n).comp (natChainMap step m n hlt)
    else by
      have hm : m = n + 1 := le_antisymm h (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))
      subst hm; exact ElementaryEmbedding.refl L (G (n + 1))

/-- Diagonal transition of `natChainMap` is the identity. -/
@[simp] theorem natChainMap_self {G : ℕ → Type w} [∀ n, L.Structure (G n)]
    (step : ∀ n, G n ↪ₑ[L] G (n + 1)) (m : ℕ) (x : G m) :
    natChainMap step m m le_rfl x = x := by
  cases m with | zero => rfl | succ n => simp [natChainMap]

/-- Step recursion for `natChainMap`. -/
theorem natChainMap_succ {G : ℕ → Type w} [∀ n, L.Structure (G n)]
    (step : ∀ n, G n ↪ₑ[L] G (n + 1)) {m n : ℕ} (h : m ≤ n) (x : G m) :
    natChainMap step m (n + 1) (Nat.le_succ_of_le h) x = step n (natChainMap step m n h x) := by
  simp [natChainMap, h]

/-- One-step transition of `natChainMap` equals `step`. -/
@[simp] theorem natChainMap_step {G : ℕ → Type w} [∀ n, L.Structure (G n)]
    (step : ∀ n, G n ↪ₑ[L] G (n + 1)) (n : ℕ) (x : G n) :
    natChainMap step n (n + 1) (Nat.le_succ n) x = step n x := by
  rw [natChainMap_succ step le_rfl, natChainMap_self]

/-- Composition law for `natChainMap`. -/
theorem natChainMap_comp {G : ℕ → Type w} [∀ n, L.Structure (G n)]
    (step : ∀ n, G n ↪ₑ[L] G (n + 1)) {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k) (x : G m) :
    natChainMap step n k hnk (natChainMap step m n hmn x) =
      natChainMap step m k (le_trans hmn hnk) x := by
  induction k with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero hnk
    have hm : m = 0 := Nat.eq_zero_of_le_zero (le_trans hmn hnk); subst hn; subst hm; simp
  | succ k ih =>
    by_cases hnk' : n ≤ k
    · rw [natChainMap_succ step hnk', natChainMap_succ step (le_trans hmn hnk'), ih hnk']
    · have hn : n = k + 1 := le_antisymm hnk (Nat.succ_le_of_lt (Nat.lt_of_not_ge hnk'))
      subst hn; rw [natChainMap_self]

/-- Every `ℕ`-chain of elementary embeddings forms a `DirectedSystem` of embeddings. -/
instance instDirectedSystemNatChain {G : ℕ → Type w} [∀ n, L.Structure (G n)]
    (step : ∀ n, G n ↪ₑ[L] G (n + 1)) :
    DirectedSystem G (fun m n h => (natChainMap step m n h).toEmbedding) where
  map_self := natChainMap_self step
  map_map _ _ _ := natChainMap_comp step

/-- Tarski–Vaught elementary chain theorem specialized to `ℕ`-chains. -/
noncomputable def natChainDirectLimitElementaryOf {G : ℕ → Type w} [∀ n, L.Structure (G n)]
    (step : ∀ n, G n ↪ₑ[L] G (n + 1)) (n : ℕ) :
    G n ↪ₑ[L] Language.DirectLimit G (fun i j h => (natChainMap step i j h).toEmbedding) :=
  directLimitElementaryOf (natChainMap step) n
end ElementaryChain
/-! ### Section 3: One-Step Amalgamation, Alternating Elementary Chain, and Robinson's Theorem -/
/-- Canonical embedding of `L₀.sum L₁'` into `L₀.sum (L₁'.sum L₂')`. -/
def jointInl (L₀ : Language.{u₀, v₀}) (L₁' : Language.{u₁, v₁}) (L₂' : Language.{u₂, v₂}) :
    L₀.sum L₁' →ᴸ L₀.sum (L₁'.sum L₂') := (LHom.id L₀).sumMap LHom.sumInl

/-- Canonical embedding of `L₀.sum L₂'` into `L₀.sum (L₁'.sum L₂')`. -/
def jointInr (L₀ : Language.{u₀, v₀}) (L₁' : Language.{u₁, v₁}) (L₂' : Language.{u₂, v₂}) :
    L₀.sum L₂' →ᴸ L₀.sum (L₁'.sum L₂') := (LHom.id L₀).sumMap LHom.sumInr

/-- Definitional unfolding of `jointInl`. -/
theorem jointInl_def (L₀ : Language.{u₀, v₀}) (L₁' : Language.{u₁, v₁}) (L₂' : Language.{u₂, v₂}) :
    jointInl L₀ L₁' L₂' = (LHom.id L₀).sumMap LHom.sumInl := by rfl

/-- Definitional unfolding of `jointInr`. -/
theorem jointInr_def (L₀ : Language.{u₀, v₀}) (L₁' : Language.{u₁, v₁}) (L₂' : Language.{u₂, v₂}) :
    jointInr L₀ L₁' L₂' = (LHom.id L₀).sumMap LHom.sumInr := by rfl

/-- `jointInl` agrees with `LHom.sumInl` on `L₀`. -/
@[simp] theorem jointInl_comp_sumInl (L₀ : Language.{u₀, v₀}) (L₁' : Language.{u₁, v₁})
    (L₂' : Language.{u₂, v₂}) : (jointInl L₀ L₁' L₂').comp LHom.sumInl = LHom.sumInl := by
  ext <;> rfl

/-- `jointInr` agrees with `LHom.sumInl` on `L₀`. -/
@[simp] theorem jointInr_comp_sumInl (L₀ : Language.{u₀, v₀}) (L₁' : Language.{u₁, v₁})
    (L₂' : Language.{u₂, v₂}) : (jointInr L₀ L₁' L₂').comp LHom.sumInl = LHom.sumInl := by
  ext <;> rfl

private theorem realize_iInf_sentence {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {S : Finset L.Sentence} (h : ∀ s : S, M ⊨ s.1) :
    M ⊨ (BoundedFormula.iInf (fun s : S => s.1) : L.Sentence) := by
  change BoundedFormula.Realize (BoundedFormula.iInf _) (default : Empty → M) default
  rw [BoundedFormula.realize_iInf]; exact h

/-- One-step elementary amalgamation lemma via compactness and elementary diagrams. -/
theorem oneStepElementaryAmalgamation
    {L₀ : Language.{u₀, v₀}} {L₁ : Language.{u₁, v₁}} (ι : L₀ →ᴸ L₁)
    {M : Type w} [L₁.Structure M] [Nonempty M] {N : Type w} [L₀.Structure N]
    (f : @ElementaryEmbedding L₀ M N (ι.reduct M) _) :
    ∃ (M' : Type (max (max u₁ w) v₁)) (_ : L₁.Structure M') (_ : Nonempty M')
      (e : M ↪ₑ[L₁] M') (g : @ElementaryEmbedding L₀ N M' _ (ι.reduct M')),
      ∀ x : M, g (f x) = e x := by
  classical
  let _ : L₀.Structure M := ι.reduct M
  let hM : L₁[[M]] →ᴸ L₁[[N]] := L₁.lhomWithConstantsMap f
  let hN : L₀[[N]] →ᴸ L₁[[N]] := ι.addConstants N
  let T : L₁[[N]].Theory :=
    hM.onTheory (fullElementaryDiagram L₁ M) ∪ hN.onTheory (fullElementaryDiagram L₀ N)
  have hsat : T.IsSatisfiable := by
    refine isSatisfiable_union_onTheory_of_forall_conj hN _ _ fun S hS => ?_
    let σ : L₀[[N]].Sentence := BoundedFormula.iInf (fun s : S => s.1)
    let φ : L₀.Formula N := Formula.equivSentence.symm σ
    have hNφ : φ.Realize (id : N → N) := (realize_equivSentence_symm_iff (L := L₀) (M := N) σ).mpr
      (realize_iInf_sentence fun s => hS s.2)
    let A : Finset N := φ.freeVarFinset
    let B := { a : A // (a : N) ∉ Set.range f }
    let r : A → M ⊕ B :=
      fun a => if h : (a : N) ∈ Set.range f then Sum.inl h.choose else Sum.inr ⟨a, h⟩
    have hNφex : (Formula.iExs B (φ.restrictFreeVar r)).Realize f := by
      rw [Formula.realize_iExs]; refine ⟨fun b => (b.1 : N), ?_⟩
      change BoundedFormula.Realize (φ.restrictFreeVar r)
        (Sum.elim f (fun b : B => (b.1 : N))) default
      rw [BoundedFormula.realize_restrictFreeVar (v' := id)]; · exact hNφ
      · intro a; dsimp only [r]; split_ifs with h; · exact h.choose_spec
        · rfl
    obtain ⟨ys, hys⟩ := Formula.realize_iExs.mp ((f.map_formula _ id).mp hNφex)
    let c : N → M := fun n => if h : n ∈ Set.range f then h.choose
      else if hA : n ∈ A then ys ⟨⟨n, hA⟩, h⟩ else Classical.arbitrary M
    have hcf : c ∘ f = id := funext fun m => by
      have hm : f m ∈ Set.range f := ⟨m, rfl⟩
      simp only [c, hm, ↓reduceDIte, Function.comp_apply, id_eq]; exact f.injective hm.choose_spec
    let sc : (constantsOn N).Structure M := constantsOn.structure c
    let sMc : L₁[[N]].Structure M := @withConstantsStructure L₁ M _ N sc
    have hMσc : @Sentence.Realize L₀[[N]] M (@withConstantsStructure L₀ M _ N sc) σ := by
      let _ : (constantsOn N).Structure M := sc
      refine (realize_equivSentence_symm_iff (L := L₀) (M := M) σ).mp ?_
      change BoundedFormula.Realize φ c default
      rw [← BoundedFormula.realize_restrictFreeVar (M := M) (φ := φ) (f := r)
        (v := Sum.elim id ys) (v' := c) (fun a => by
          dsimp only [c, r]; split_ifs with h hA <;> [rfl; rfl; exact absurd a.2 hA])]
      exact hys
    have hmod : @Theory.Model L₁[[N]] M sMc
        (hM.onTheory (fullElementaryDiagram L₁ M) ∪ {hN.onSentence σ}) := by
      let _ : (constantsOn M).Structure M := constantsOn.structure id
      let _ : (constantsOn N).Structure M := sc
      refine Theory.model_union_iff.mpr ⟨⟨fun _ ⟨τ, hτ, h⟩ => h ▸ (@LHom.realize_onSentence L₁[[M]]
        L₁[[N]] M (@withConstantsStructure L₁ M _ M (constantsOn.structure id)) sMc hM
          (@LHom.sumMap_isExpansionOn L₁ L₁ (LHom.id L₁) (constantsOn M) (constantsOn N)
            (LHom.constantsOnMap f) M _ _ _ _ _ (constantsOnMap_isExpansionOn hcf)) τ).mpr hτ⟩,
        Theory.model_singleton_iff.mpr ((@LHom.realize_onSentence L₀[[N]] L₁[[N]] M
          (@withConstantsStructure L₀ M _ N sc) sMc hN inferInstance σ).mpr hMσc)⟩
    exact @Theory.Model.isSatisfiable L₁[[N]] _ M _ sMc hmod
  obtain ⟨M'⟩ := hsat
  let sL₁ : L₁.Structure M' := (L₁.lhomWithConstants N).reduct M'
  let sL₀M' : L₀.Structure M' := @LHom.reduct L₀ L₁ ι M' sL₁
  let sM : L₁[[M]].Structure M' := hM.reduct M'; let sN : L₀[[N]].Structure M' := hN.reduct M'
  exact ⟨M'.Carrier, sL₁, inferInstance,
    @elementaryEmbeddingOfModelsFullElementaryDiagram L₁ M M' _ sL₁ sM
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (model_reduct_of_model_onTheory hM M'
        (@Theory.Model.mono L₁[[N]] M' _ _ T inferInstance Set.subset_union_left)),
    @elementaryEmbeddingOfModelsFullElementaryDiagram L₀ N M' _ sL₀M' sN
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (model_reduct_of_model_onTheory hN M'
        (@Theory.Model.mono L₁[[N]] M' _ _ T inferInstance Set.subset_union_right)), fun _ => rfl⟩

/-- Base amalgamation step from elementary equivalence. -/
theorem exists_elementaryEmbedding_of_elementarilyEquivalent
    {L₀ : Language.{u₀, v₀}} {L₂ : Language.{u₂, v₂}} (ι : L₀ →ᴸ L₂)
    {M : Type w} [L₀.Structure M] {N : Type w} [L₂.Structure N] [Nonempty N]
    (heq : @ElementarilyEquivalent L₀ M N _ (ι.reduct N)) :
    ∃ (N' : Type (max (max u₂ w) v₂)) (_ : L₂.Structure N') (_ : Nonempty N'),
      (N ≅[L₂] N') ∧ Nonempty (@ElementaryEmbedding L₀ M N' _ (ι.reduct N')) := by
  classical
  let _ : L₀.Structure N := ι.reduct N
  let hN : L₂ →ᴸ L₂[[M]] := L₂.lhomWithConstants M; let hM : L₀[[M]] →ᴸ L₂[[M]] := ι.addConstants M
  let T : L₂[[M]].Theory :=
    hN.onTheory (L₂.completeTheory N) ∪ hM.onTheory (fullElementaryDiagram L₀ M)
  have hsat : T.IsSatisfiable := by
    refine isSatisfiable_union_onTheory_of_forall_conj hM _ _ fun S hS => ?_
    let σ : L₀[[M]].Sentence := BoundedFormula.iInf (fun s : S => s.1)
    let φ : L₀.Formula M := Formula.equivSentence.symm σ
    have hMex : M ⊨ φ.exClosure := by
      apply Formula.realize_exClosure_of_realize_equivSentence (L := L₀) (M := M)
      simpa only [φ, Equiv.apply_symm_apply] using realize_iInf_sentence fun s => hS s.2
    obtain ⟨v, hv⟩ := (Formula.exists_realize_equivSentence_iff_realize_exClosure
      (L := L₀) (M := N) (φ := φ)).mpr ((heq.realize_sentence φ.exClosure).mp hMex)
    let sc : (constantsOn M).Structure N := constantsOn.structure v
    let sNv : L₂[[M]].Structure N := @withConstantsStructure L₂ N _ M sc
    have hmod : @Theory.Model L₂[[M]] N sNv
        (hN.onTheory (L₂.completeTheory N) ∪ {hM.onSentence σ}) := by
      let _ : (constantsOn M).Structure N := sc
      refine Theory.model_union_iff.mpr ⟨⟨fun _ ⟨τ, hτ, h⟩ => h ▸ (@LHom.realize_onSentence L₂
        L₂[[M]] N _ sNv hN (LHom.sumInl_isExpansionOn N) τ).mpr hτ⟩,
        Theory.model_singleton_iff.mpr ((@LHom.realize_onSentence L₀[[M]] L₂[[M]] N
          (@withConstantsStructure L₀ N _ M sc) sNv hM inferInstance σ).mpr
            (by simpa only [φ, Equiv.apply_symm_apply] using hv))⟩
    exact @Theory.Model.isSatisfiable L₂[[M]] _ N _ sNv hmod
  obtain ⟨N'⟩ := hsat
  let sL₂ : L₂.Structure N' := hN.reduct N'
  let sL₀N' : L₀.Structure N' := @LHom.reduct L₀ L₂ ι N' sL₂
  let sM : L₀[[M]].Structure N' := hM.reduct N'
  have hmodCT := model_reduct_of_model_onTheory hN N'
    (@Theory.Model.mono L₂[[M]] N' _ _ T inferInstance Set.subset_union_left)
  have heqN : @ElementarilyEquivalent L₂ N N' _ sL₂ := by
    change L₂.completeTheory N = @completeTheory L₂ N' sL₂; ext τ
    change (N ⊨ τ) ↔ @Sentence.Realize L₂ N' sL₂ τ
    have hcomp := completeTheory.isComplete (L := L₂) (M := N)
    exact (hcomp.realize_sentence_iff τ N).trans
      (@Theory.IsComplete.realize_sentence_iff L₂ _ hcomp τ N' sL₂ hmodCT inferInstance).symm
  exact ⟨N'.Carrier, sL₂, inferInstance, heqN,
    ⟨@elementaryEmbeddingOfModelsFullElementaryDiagram L₀ M N' _ sL₀N' sM
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (model_reduct_of_model_onTheory hM N'
        (@Theory.Model.mono L₂[[M]] N' _ _ T inferInstance Set.subset_union_right))⟩⟩

private structure AltStage (L₀ : Language.{u₀, v₀}) (L₁' : Language.{u₁, v₁})
    (L₂' : Language.{u₂, v₂}) where
  M : Type (max (max u₀ v₀) (max (max u₁ v₁) (max u₂ v₂)))
  N : Type (max (max u₀ v₀) (max (max u₁ v₁) (max u₂ v₂)))
  sM : (L₀.sum L₁').Structure M
  sN : (L₀.sum L₂').Structure N
  hM : Nonempty M
  hN : Nonempty N
  f : @ElementaryEmbedding L₀ M N (@LHom.reduct L₀ (L₀.sum L₁') LHom.sumInl M sM)
    (@LHom.reduct L₀ (L₀.sum L₂') LHom.sumInl N sN)

private structure AltStep {L₀ : Language.{u₀, v₀}} {L₁' : Language.{u₁, v₁}}
    {L₂' : Language.{u₂, v₂}} (s : AltStage L₀ L₁' L₂') where
  next : AltStage L₀ L₁' L₂'
  eM : @ElementaryEmbedding (L₀.sum L₁') s.M next.M s.sM next.sM
  eN : @ElementaryEmbedding (L₀.sum L₂') s.N next.N s.sN next.sN
  g : @ElementaryEmbedding L₀ s.N next.M (@LHom.reduct L₀ (L₀.sum L₂') LHom.sumInl s.N s.sN)
    (@LHom.reduct L₀ (L₀.sum L₁') LHom.sumInl next.M next.sM)
  h_gf : ∀ x : s.M, g (s.f x) = eM x
  h_fg : ∀ y : s.N, next.f (g y) = eN y

private noncomputable def mkAltStep {L₀ : Language.{u₀, v₀}} {L₁' : Language.{u₁, v₁}}
    {L₂' : Language.{u₂, v₂}} (s : AltStage L₀ L₁' L₂') : AltStep s :=
  let h1 := @oneStepElementaryAmalgamation L₀ (L₀.sum L₁') LHom.sumInl s.M s.sM s.hM
    s.N (@LHom.reduct L₀ (L₀.sum L₂') LHom.sumInl s.N s.sN) s.f
  let M' := h1.choose; let sM' := h1.choose_spec.choose
  let hM' := h1.choose_spec.choose_spec.choose
  let eM := h1.choose_spec.choose_spec.choose_spec.choose
  let g := h1.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let h2 := @oneStepElementaryAmalgamation L₀ (L₀.sum L₂') LHom.sumInl s.N s.sN s.hN
    M' (@LHom.reduct L₀ (L₀.sum L₁') LHom.sumInl M' sM') g
  ⟨⟨M', h2.choose, sM', h2.choose_spec.choose, hM', h2.choose_spec.choose_spec.choose,
    h2.choose_spec.choose_spec.choose_spec.choose_spec.choose⟩,
   eM, h2.choose_spec.choose_spec.choose_spec.choose, g,
   h1.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec,
   h2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec⟩

private noncomputable def altChain {L₀ : Language.{u₀, v₀}} {L₁' : Language.{u₁, v₁}}
    {L₂' : Language.{u₂, v₂}} (s₀ : AltStage L₀ L₁' L₂') : ℕ → AltStage L₀ L₁' L₂'
  | 0 => s₀ | n + 1 => (mkAltStep (altChain s₀ n)).next

private noncomputable def directLimitNatLift
    {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}}
    {G : ℕ → Type w} {G' : ℕ → Type w'}
    [∀ n, L.Structure (G n)] [∀ n, L'.Structure (G' n)]
    (e : ∀ m n, m ≤ n → G m ↪[L] G n) (e' : ∀ m n, m ≤ n → G' m ↪[L'] G' n)
    [DirectedSystem G fun i j h => (e i j h : G i → G j)]
    [DirectedSystem G' fun i j h => (e' i j h : G' i → G' j)]
    (koff : ℕ → ℕ) (hk : ∀ m n, m ≤ n → koff m ≤ koff n) (hm : ∀ n, G n → G' (koff n))
    (hnat : ∀ m n (h : m ≤ n) (x : G m),
      e' (koff m) (koff n) (hk m n h) (hm m x) = hm n (e m n h x)) :
    Language.DirectLimit G (fun i j h => e i j h) →
      Language.DirectLimit G' (fun i j h => e' i j h) :=
  Quotient.lift (fun s : Σ n, G n => Language.DirectLimit.of L' ℕ G' e' (koff s.1) (hm s.1 s.2))
    (by
      rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, hik, hjk, hxy⟩; dsimp only
      rw [← Language.DirectLimit.of_f (f := e') (hij := hk i k hik),
        ← Language.DirectLimit.of_f (f := e') (hij := hk j k hjk),
        hnat i k hik x, hnat j k hjk y]
      exact congrArg (fun z => Language.DirectLimit.of L' ℕ G' e' (koff k) (hm k z)) hxy)

/-- Alternating elementary-chain amalgamation theorem: two models `M₀ ⊨ T₁` and `N₀ ⊨ T₂` whose
`L₀`-reducts are elementarily equivalent yield a joint `L₀.sum (L₁'.sum L₂')`-model of
`(jointInl L₀ L₁' L₂').onTheory T₁ ∪ (jointInr L₀ L₁' L₂').onTheory T₂`. -/
theorem alternatingChain_jointModel
    {L₀ : Language.{u₀, v₀}} {L₁' : Language.{u₁, v₁}} {L₂' : Language.{u₂, v₂}}
    {T₁ : (L₀.sum L₁').Theory} {T₂ : (L₀.sum L₂').Theory}
    {M₀ : Type (max (max u₀ v₀) (max (max u₁ v₁) (max u₂ v₂)))}
    {N₀ : Type (max (max u₀ v₀) (max (max u₁ v₁) (max u₂ v₂)))}
    [(L₀.sum L₁').Structure M₀] [Nonempty M₀] [M₀ ⊨ T₁]
    [(L₀.sum L₂').Structure N₀] [Nonempty N₀] [N₀ ⊨ T₂]
    (heq : @ElementarilyEquivalent L₀ M₀ N₀
      ((LHom.sumInl : L₀ →ᴸ L₀.sum L₁').reduct M₀)
      ((LHom.sumInl : L₀ →ᴸ L₀.sum L₂').reduct N₀)) :
    ((jointInl L₀ L₁' L₂').onTheory T₁ ∪ (jointInr L₀ L₁' L₂').onTheory T₂).IsSatisfiable := by
  obtain ⟨N₀', sN₀', hN₀', heqN, ⟨f₀⟩⟩ :=
    @exists_elementaryEmbedding_of_elementarilyEquivalent L₀ (L₀.sum L₂') LHom.sumInl
      M₀ ((LHom.sumInl : L₀ →ᴸ L₀.sum L₁').reduct M₀) N₀ _ inferInstance heq
  have hN₀'T₂ : @Theory.Model (L₀.sum L₂') N₀' sN₀' T₂ := @Theory.Model.mk _ N₀' sN₀' T₂
    (fun φ hφ => (heqN.realize_sentence φ).mp (Theory.realize_sentence_of_mem T₂ hφ))
  let C := altChain (⟨M₀, N₀', inferInstance, sN₀', inferInstance, hN₀', f₀⟩ : AltStage L₀ L₁' L₂')
  let G₁ : ℕ → Type _ := fun n => (C n).M; let G₂ : ℕ → Type _ := fun n => (C n).N
  let _ : ∀ n, (L₀.sum L₁').Structure (G₁ n) := fun n => (C n).sM
  let _ : ∀ n, (L₀.sum L₂').Structure (G₂ n) := fun n => (C n).sN
  let stepM : ∀ n, G₁ n ↪ₑ[L₀.sum L₁'] G₁ (n + 1) := fun n => (mkAltStep (C n)).eM
  let stepN : ∀ n, G₂ n ↪ₑ[L₀.sum L₂'] G₂ (n + 1) := fun n => (mkAltStep (C n)).eN
  let gMap : ∀ n, G₂ n → G₁ (n + 1) := fun n => (mkAltStep (C n)).g
  have h_gf : ∀ n (x : G₁ n), gMap n ((C n).f x) = stepM n x := fun n x => (mkAltStep (C n)).h_gf x
  have h_fg : ∀ n (y : G₂ n), (C (n + 1)).f (gMap n y) = stepN n y :=
    fun n y => (mkAltStep (C n)).h_fg y
  let eM := fun m n h => (natChainMap stepM m n h).toEmbedding
  let eN := fun m n h => (natChainMap stepN m n h).toEmbedding
  let DM := Language.DirectLimit G₁ eM; let DN := Language.DirectLimit G₂ eN
  let ofM : ∀ n, G₁ n ↪[L₀.sum L₁'] DM := Language.DirectLimit.of (L₀.sum L₁') ℕ G₁ eM
  let ofN : ∀ n, G₂ n ↪[L₀.sum L₂'] DN := Language.DirectLimit.of (L₀.sum L₂') ℕ G₂ eN
  let Φ : DM → DN :=
    directLimitNatLift eM eN id (fun _ _ h => h) (fun n => (C n).f) fun m n h x => by
    induction n with
    | zero => have hm : m = 0 := Nat.eq_zero_of_le_zero h; subst hm; simp [eM, eN]
    | succ k ih =>
      by_cases hmk : m ≤ k
      · simp only [eM, eN, ElementaryEmbedding.coe_toEmbedding, id_eq] at ih ⊢
        rw [natChainMap_succ stepN hmk, natChainMap_succ stepM hmk, ih hmk, ← h_gf, h_fg]
      · have hm : m = k + 1 :=
          le_antisymm h (Nat.succ_le_of_lt (Nat.lt_of_not_ge hmk)); subst hm; simp [eM, eN]
  let Ψ : DN → DM :=
    directLimitNatLift eN eM (· + 1) (fun _ _ => Nat.succ_le_succ) gMap fun m n h y => by
      induction n with
      | zero => have hm : m = 0 := Nat.eq_zero_of_le_zero h; subst hm; simp [eM, eN]
      | succ k ih =>
        by_cases hmk : m ≤ k
        · simp only [eM, eN, ElementaryEmbedding.coe_toEmbedding] at ih ⊢
          rw [natChainMap_succ stepM (Nat.succ_le_succ hmk), natChainMap_succ stepN hmk,
            ih hmk, ← h_gf, h_fg]
        · have hm : m = k + 1 :=
            le_antisymm h (Nat.succ_le_of_lt (Nat.lt_of_not_ge hmk)); subst hm; simp [eM, eN]
  let eqMN : DM ≃ DN := ⟨Φ, Ψ,
    fun z => Language.DirectLimit.inductionOn z fun n x => by
      change ofM (n + 1) (gMap n ((C n).f x)) = ofM n x; rw [h_gf, ← natChainMap_step stepM n x]
      exact Language.DirectLimit.of_f (f := eM) (hij := Nat.le_succ n) (x := x),
    fun z => Language.DirectLimit.inductionOn z fun n y => by
      change ofN (n + 1) ((C (n + 1)).f (gMap n y)) = ofN n y
      rw [h_fg, ← natChainMap_step stepN n y]
      exact Language.DirectLimit.of_f (f := eN) (hij := Nat.le_succ n) (x := y)⟩
  let sDM : (L₀.sum L₁').Structure DM := inferInstance
  let sDN : (L₀.sum L₂').Structure DN := inferInstance
  let sL₁₂ : (L₀.sum (L₁'.sum L₂')).Structure DM := @sumStructure L₀ (L₁'.sum L₂') DM
    (@LHom.reduct L₀ (L₀.sum L₁') LHom.sumInl DM sDM) (@sumStructure L₁' L₂' DM
      (@LHom.reduct L₁' (L₀.sum L₁') LHom.sumInr DM sDM)
      (@Equiv.inducedStructure L₂' DN DM
        (@LHom.reduct L₂' (L₀.sum L₂') LHom.sumInr DN sDN) eqMN.symm))
  have hmodT₁ : @Theory.Model (L₀.sum (L₁'.sum L₂')) DM sL₁₂ ((jointInl L₀ L₁' L₂').onTheory T₁)
    := by
    have hDM_T₁ : @Theory.Model (L₀.sum L₁') DM sDM T₁ :=
      (@ElementaryEmbedding.theory_model_iff (L₀.sum L₁') (G₁ 0) DM (C 0).sM sDM
        (natChainDirectLimitElementaryOf stepM 0) T₁).mp ‹M₀ ⊨ T₁›
    have hexp₁ : @LHom.IsExpansionOn (L₀.sum L₁') (L₀.sum (L₁'.sum L₂'))
        (jointInl L₀ L₁' L₂') DM sDM sL₁₂ :=
      ⟨fun F _ => by cases F <;> rfl, fun R _ => by cases R <;> rfl⟩
    refine ⟨fun _ ⟨φ, hφ, h⟩ => h ▸ (@LHom.realize_onSentence (L₀.sum L₁')
      (L₀.sum (L₁'.sum L₂')) DM sDM sL₁₂ (jointInl L₀ L₁' L₂') hexp₁ φ).mpr
        (@Theory.realize_sentence_of_mem (L₀.sum L₁') DM sDM T₁ hDM_T₁ φ hφ)⟩
  have hmodT₂ : @Theory.Model (L₀.sum (L₁'.sum L₂')) DM sL₁₂ ((jointInr L₀ L₁' L₂').onTheory T₂)
    := by
    have hDN_T₂ : @Theory.Model (L₀.sum L₂') DN sDN T₂ :=
      (@ElementaryEmbedding.theory_model_iff (L₀.sum L₂') (G₂ 0) DN (C 0).sN sDN
        (natChainDirectLimitElementaryOf stepN 0) T₂).mp hN₀'T₂
    let sDM₂ : (L₀.sum L₂').Structure DM :=
      @LHom.reduct (L₀.sum L₂') (L₀.sum (L₁'.sum L₂')) (jointInr L₀ L₁' L₂') DM sL₁₂
    let eqL₂ : @Language.Equiv (L₀.sum L₂') DM DN sDM₂ sDN :=
      { toEquiv := eqMN
        map_fun' := fun {n} F xs => by cases F with
          | inr _ => exact Equiv.apply_symm_apply eqMN _
          | inl F₀ =>
            obtain ⟨i, ys, rfl⟩ := @Language.DirectLimit.exists_quotient_mk'_sigma_mk'_eq
              (L₀.sum L₁') ℕ _ G₁ _ eM _ _ _ (Fin n) _ xs
            let _ : L₀.Structure (C i).M := (LHom.sumInl : L₀ →ᴸ L₀.sum L₁').reduct (C i).M
            let _ : L₀.Structure (C i).N := (LHom.sumInl : L₀ →ᴸ L₀.sum L₂').reduct (C i).N
            change Φ (@funMap (L₀.sum L₁') DM sDM n (Sum.inl F₀) (ofM i ∘ ys)) =
              @funMap (L₀.sum L₂') DN sDN n (Sum.inl F₀) (ofN i ∘ ((C i).f ∘ ys))
            rw [(@Embedding.map_fun (L₀.sum L₁') (G₁ i) DM _ sDM (ofM i) n (Sum.inl F₀) ys).symm,
              (@Embedding.map_fun (L₀.sum L₂') (G₂ i) DN _ sDN (ofN i) n
                (Sum.inl F₀) ((C i).f ∘ ys)).symm]; exact congrArg (ofN i) ((C i).f.map_fun F₀ ys)
        map_rel' := fun {n} R xs => by cases R with
          | inr _ => rfl
          | inl R₀ =>
            obtain ⟨i, ys, rfl⟩ := @Language.DirectLimit.exists_quotient_mk'_sigma_mk'_eq
              (L₀.sum L₁') ℕ _ G₁ _ eM _ _ _ (Fin n) _ xs
            let _ : L₀.Structure (C i).M := (LHom.sumInl : L₀ →ᴸ L₀.sum L₁').reduct (C i).M
            let _ : L₀.Structure (C i).N := (LHom.sumInl : L₀ →ᴸ L₀.sum L₂').reduct (C i).N
            change @RelMap (L₀.sum L₂') DN sDN n (Sum.inl R₀) (ofN i ∘ ((C i).f ∘ ys)) ↔
              @RelMap (L₀.sum L₁') DM sDM n (Sum.inl R₀) (ofM i ∘ ys)
            rw [@Embedding.map_rel (L₀.sum L₂') (G₂ i) DN _ sDN (ofN i)
                n (Sum.inl R₀) ((C i).f ∘ ys),
              @Embedding.map_rel (L₀.sum L₁') (G₁ i) DM _ sDM (ofM i) n (Sum.inl R₀) ys]
            exact (C i).f.map_rel R₀ ys }
    have hredT₂ : @Theory.Model (L₀.sum L₂') DM sDM₂ T₂ :=
      (@ElementaryEmbedding.theory_model_iff (L₀.sum L₂') DM DN sDM₂ sDN
        (@Language.Equiv.toElementaryEmbedding (L₀.sum L₂') DM DN sDM₂ sDN eqL₂) T₂).mpr hDN_T₂
    refine ⟨fun _ ⟨φ, hφ, h⟩ => h ▸ (@realize_onSentence_reduct (L₀.sum L₂')
      (L₀.sum (L₁'.sum L₂')) (jointInr L₀ L₁' L₂') DM sL₁₂ φ).mpr
        (@Theory.realize_sentence_of_mem (L₀.sum L₂') DM sDM₂ T₂ hredT₂ φ hφ)⟩
  exact @Theory.Model.isSatisfiable (L₀.sum (L₁'.sum L₂')) _ DM ⟨ofM 0 (Classical.arbitrary M₀)⟩
    sL₁₂ (Theory.model_union_iff.mpr ⟨hmodT₁, hmodT₂⟩)

/-- Robinson's Joint Consistency Theorem (complete common theory form). -/
theorem robinsonJointConsistency_of_isComplete
    {L₀ : Language.{u₀, v₀}} {L₁' : Language.{u₁, v₁}} {L₂' : Language.{u₂, v₂}}
    {T₀ : L₀.Theory} (hT₀ : T₀.IsComplete)
    {T₁ : (L₀.sum L₁').Theory} {T₂ : (L₀.sum L₂').Theory}
    (h1 : (LHom.sumInl : L₀ →ᴸ L₀.sum L₁').onTheory T₀ ⊆ T₁)
    (h2 : (LHom.sumInl : L₀ →ᴸ L₀.sum L₂').onTheory T₀ ⊆ T₂)
    (hsat1 : T₁.IsSatisfiable) (hsat2 : T₂.IsSatisfiable) :
    ((jointInl L₀ L₁' L₂').onTheory T₁ ∪ (jointInr L₀ L₁' L₂').onTheory T₂).IsSatisfiable := by
  obtain ⟨M₁⟩ := hsat1; obtain ⟨M₂⟩ := hsat2
  let M₁' := ULift.{max (max u₀ v₀) (max (max u₁ v₁) (max u₂ v₂))} M₁.Carrier
  let M₂' := ULift.{max (max u₀ v₀) (max (max u₁ v₁) (max u₂ v₂))} M₂.Carrier
  let sM₁' : (L₀.sum L₁').Structure M₁' := Equiv.ulift.symm.inducedStructure
  let sM₂' : (L₀.sum L₂').Structure M₂' := Equiv.ulift.symm.inducedStructure
  have hM₁' : @Theory.Model (L₀.sum L₁') M₁' sM₁' T₁ := ((Equiv.ulift.symm.inducedStructureEquiv
    (L := L₀.sum L₁')).toElementaryEmbedding.theory_model_iff T₁).mp inferInstance
  have hM₂' : @Theory.Model (L₀.sum L₂') M₂' sM₂' T₂ := ((Equiv.ulift.symm.inducedStructureEquiv
    (L := L₀.sum L₂')).toElementaryEmbedding.theory_model_iff T₂).mp inferInstance
  exact @alternatingChain_jointModel L₀ L₁' L₂' T₁ T₂ M₁' M₂' sM₁' inferInstance hM₁'
    sM₂' inferInstance hM₂' (@Theory.IsComplete.models_elementarily_equivalent L₀ T₀ hT₀ M₁' M₂'
      (@LHom.reduct L₀ (L₀.sum L₁') LHom.sumInl M₁' sM₁')
      (@LHom.reduct L₀ (L₀.sum L₂') LHom.sumInl M₂' sM₂')
      (@model_reduct_of_model_onTheory L₀ (L₀.sum L₁') LHom.sumInl M₁' sM₁' T₀
        (@Theory.Model.mono _ M₁' sM₁' _ _ hM₁' h1))
      (@model_reduct_of_model_onTheory L₀ (L₀.sum L₂') LHom.sumInl M₂' sM₂' T₀
        (@Theory.Model.mono _ M₂' sM₂' _ _ hM₂' h2)) inferInstance inferInstance)

/-- Abraham Robinson's Joint Consistency Theorem (general inseparability form). -/
theorem robinsonJointConsistency
    {L₀ : Language.{u₀, v₀}} {L₁' : Language.{u₁, v₁}} {L₂' : Language.{u₂, v₂}}
    {T₁ : (L₀.sum L₁').Theory} {T₂ : (L₀.sum L₂').Theory}
    (hno_sep : ¬ ∃ θ : L₀.Sentence,
      (T₁ ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁').onSentence θ) ∧
      (T₂ ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₂').onSentence θ.not)) :
    ((jointInl L₀ L₁' L₂').onTheory T₁ ∪ (jointInr L₀ L₁' L₂').onTheory T₂).IsSatisfiable := by
  let Conseq₁ : L₀.Theory :=
    { θ : L₀.Sentence | T₁ ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁').onSentence θ }
  have hsat₂C : (T₂ ∪ (LHom.sumInl : L₀ →ᴸ L₀.sum L₂').onTheory Conseq₁).IsSatisfiable := by
    refine isSatisfiable_union_onTheory_of_forall_conj LHom.sumInl T₂ Conseq₁ fun S hS => ?_
    let θ : L₀.Sentence := BoundedFormula.iInf (fun s : S => s.1)
    have hT₁θ : T₁ ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁').onSentence θ := by
      rw [Theory.models_sentence_iff]; intro M; rw [realize_onSentence_reduct LHom.sumInl M θ]
      let _ : L₀.Structure M := (LHom.sumInl : L₀ →ᴸ L₀.sum L₁').reduct M
      exact realize_iInf_sentence fun s =>
        (realize_onSentence_reduct LHom.sumInl M s.1).mp ((hS s.2).realize_sentence M)
    by_contra hunsat
    exact hno_sep ⟨θ, hT₁θ, models_not_of_not_isSatisfiable_union_singleton hunsat⟩
  obtain ⟨N₀⟩ := hsat₂C
  let T₀ : L₀.Theory := @completeTheory L₀ N₀ ((LHom.sumInl : L₀ →ᴸ L₀.sum L₂').reduct N₀)
  have hT₀ : T₀.IsComplete :=
    @completeTheory.isComplete L₀ N₀ ((LHom.sumInl : L₀ →ᴸ L₀.sum L₂').reduct N₀) inferInstance
  have hsat₂' : (T₂ ∪ (LHom.sumInl : L₀ →ᴸ L₀.sum L₂').onTheory T₀).IsSatisfiable := by
    have _ : N₀ ⊨ (T₂ ∪ (LHom.sumInl : L₀ →ᴸ L₀.sum L₂').onTheory T₀) := Theory.model_union_iff.mpr
      ⟨@Theory.Model.mono (L₀.sum L₂') N₀ _ T₂
        (T₂ ∪ (LHom.sumInl : L₀ →ᴸ L₀.sum L₂').onTheory Conseq₁) inferInstance
          Set.subset_union_left,
       ⟨fun _ ⟨φ, hφ, h⟩ => h ▸ (realize_onSentence_reduct LHom.sumInl N₀ φ).mpr hφ⟩⟩
    exact Theory.Model.isSatisfiable N₀
  have hsat₁' : (T₁ ∪ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁').onTheory T₀).IsSatisfiable := by
    refine isSatisfiable_union_onTheory_of_forall_conj LHom.sumInl T₁ T₀ fun S hS => ?_
    let ψ₀ : L₀.Sentence := BoundedFormula.iInf (fun s : S => s.1)
    have hψ₀T₀ : ψ₀ ∈ T₀ := by
      let _ : L₀.Structure N₀ := (LHom.sumInl : L₀ →ᴸ L₀.sum L₂').reduct N₀
      exact realize_iInf_sentence fun s => hS s.2
    by_contra hunsat
    have hN₀not : N₀ ⊨ (LHom.sumInl : L₀ →ᴸ L₀.sum L₂').onSentence ψ₀.not :=
      Theory.realize_sentence_of_mem (T₂ ∪ (LHom.sumInl : L₀ →ᴸ L₀.sum L₂').onTheory Conseq₁)
        (Set.mem_union_right T₂ ⟨ψ₀.not, models_not_of_not_isSatisfiable_union_singleton hunsat,
          rfl⟩)
    exact ((@Sentence.realize_not L₀ N₀ ((LHom.sumInl : L₀ →ᴸ L₀.sum L₂').reduct N₀) ψ₀).mp
      ((realize_onSentence_reduct LHom.sumInl N₀ ψ₀.not).mp hN₀not)) hψ₀T₀
  exact (robinsonJointConsistency_of_isComplete hT₀ Set.subset_union_right Set.subset_union_right
    hsat₁' hsat₂').mono (Set.union_subset_union (Set.image_mono Set.subset_union_left)
      (Set.image_mono Set.subset_union_left))

/-- Bidirectional characterization of Robinson's Joint Consistency Theorem. -/
theorem robinsonJointConsistency_iff
    {L₀ : Language.{u₀, v₀}} {L₁' : Language.{u₁, v₁}} {L₂' : Language.{u₂, v₂}}
    (T₁ : (L₀.sum L₁').Theory) (T₂ : (L₀.sum L₂').Theory) :
    ((jointInl L₀ L₁' L₂').onTheory T₁ ∪ (jointInr L₀ L₁' L₂').onTheory T₂).IsSatisfiable ↔
      ¬ ∃ θ : L₀.Sentence,
        (T₁ ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁').onSentence θ) ∧
        (T₂ ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₂').onSentence θ.not) := by
  refine ⟨fun ⟨M⟩ ⟨θ, h1, h2⟩ => ?_, robinsonJointConsistency⟩
  let TU := (jointInl L₀ L₁' L₂').onTheory T₁ ∪ (jointInr L₀ L₁' L₂').onTheory T₂
  have hθ1 := (realize_onSentence_reduct (jointInl L₀ L₁' L₂') M _).mpr
    (@Theory.ModelsBoundedFormula.realize_sentence _ T₁ _ h1 M ((jointInl L₀ L₁' L₂').reduct M)
      (model_reduct_of_model_onTheory _ M (@Theory.Model.mono _ M _ _ TU inferInstance
        Set.subset_union_left)) inferInstance)
  have hθ2 := (realize_onSentence_reduct (jointInr L₀ L₁' L₂') M _).mpr
    (@Theory.ModelsBoundedFormula.realize_sentence _ T₂ _ h2 M ((jointInr L₀ L₁' L₂').reduct M)
      (model_reduct_of_model_onTheory _ M (@Theory.Model.mono _ M _ _ TU inferInstance
        Set.subset_union_right)) inferInstance)
  rw [← onSentence_comp, jointInl_comp_sumInl] at hθ1
  rw [← onSentence_comp, jointInr_comp_sumInl] at hθ2
  exact ((Sentence.realize_not (M := M) (φ := _)).mp hθ2) hθ1

/-! ### Section 4: Craig's Interpolation Theorem and Beth's Definability Theorem -/

/-- Craig's First-Order Interpolation Theorem (theory-entailment form). -/
theorem craigInterpolation_theory
    {L₀ : Language.{u₀, v₀}} {L₁' : Language.{u₁, v₁}} {L₂' : Language.{u₂, v₂}}
    (T₁ : (L₀.sum L₁').Theory) (φ₂ : (L₀.sum L₂').Sentence)
    (h : (jointInl L₀ L₁' L₂').onTheory T₁ ⊨ᵇ (jointInr L₀ L₁' L₂').onSentence φ₂) :
    ∃ θ : L₀.Sentence, (T₁ ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁').onSentence θ) ∧
      ({(LHom.sumInl : L₀ →ᴸ L₀.sum L₂').onSentence θ} ⊨ᵇ φ₂) := by
  have hunsat : ¬ ((jointInl L₀ L₁' L₂').onTheory T₁ ∪
      (jointInr L₀ L₁' L₂').onTheory {φ₂.not}).IsSatisfiable := by
    have h' := (Theory.models_iff_not_satisfiable _).mp h
    change ¬ ((jointInl L₀ L₁' L₂').onTheory T₁ ∪
      {(jointInr L₀ L₁' L₂').onSentence φ₂.not}).IsSatisfiable at h'
    simpa only [LHom.onTheory, Set.image_singleton] using h'
  have hsep : ∃ θ : L₀.Sentence, (T₁ ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁').onSentence θ) ∧
      (({φ₂.not} : (L₀.sum L₂').Theory) ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₂').onSentence θ.not) := by
    by_contra hno; exact hunsat (robinsonJointConsistency hno)
  obtain ⟨θ, h1, h2⟩ := hsep; refine ⟨θ, h1, ?_⟩
  rw [Theory.models_iff_not_satisfiable]; intro ⟨M⟩
  let TS : (L₀.sum L₂').Theory := {(LHom.sumInl : L₀ →ᴸ L₀.sum L₂').onSentence θ} ∪ {φ₂.not}
  have hMθ : M ⊨ (LHom.sumInl : L₀ →ᴸ L₀.sum L₂').onSentence θ :=
    Theory.realize_sentence_of_mem TS (Set.mem_union_left _ (Set.mem_singleton _))
  have _ : M ⊨ ({φ₂.not} : (L₀.sum L₂').Theory) := Theory.model_singleton_iff.mpr
    (Theory.realize_sentence_of_mem TS (Set.mem_union_right _ (Set.mem_singleton _)))
  exact ((Sentence.realize_not (M := M) (φ := _)).mp (h2.realize_sentence M)) hMθ

/-- Craig's First-Order Interpolation Theorem (sentence form). -/
theorem craigInterpolation
    {L₀ : Language.{u₀, v₀}} {L₁' : Language.{u₁, v₁}} {L₂' : Language.{u₂, v₂}}
    (φ₁ : (L₀.sum L₁').Sentence) (φ₂ : (L₀.sum L₂').Sentence)
    (h : ({(jointInl L₀ L₁' L₂').onSentence φ₁} : (L₀.sum (L₁'.sum L₂')).Theory) ⊨ᵇ
      (jointInr L₀ L₁' L₂').onSentence φ₂) :
    ∃ θ : L₀.Sentence, ({φ₁} ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁').onSentence θ) ∧
      ({(LHom.sumInl : L₀ →ᴸ L₀.sum L₂').onSentence θ} ⊨ᵇ φ₂) :=
  craigInterpolation_theory {φ₁} φ₂ (by simpa only [LHom.onTheory, Set.image_singleton] using h)
section BethDefinability
variable {L₀ : Language.{u₀, v₀}} {L₁' : Language.{u₁, v₁}}
/-- Implicit definability of a relation symbol `R : L₁'.Relations n` over `L₀` in `T`. -/
def ImplicitlyDefinesRel (T : (L₀.sum L₁').Theory) {n : ℕ} (R : L₁'.Relations n) : Prop :=
  ∀ (M : Type (max (max u₀ u₁) (max v₀ v₁))) [Nonempty M] [L₀.Structure M]
    (S₁ S₂ : L₁'.Structure M),
    @Theory.Model (L₀.sum L₁') M (@sumStructure L₀ L₁' M _ S₁) T →
    @Theory.Model (L₀.sum L₁') M (@sumStructure L₀ L₁' M _ S₂) T →
    ∀ x : Fin n → M, @Structure.RelMap L₁' M S₁ n R x ↔ @Structure.RelMap L₁' M S₂ n R x

/-- Definitional unfolding of `ImplicitlyDefinesRel`. -/
theorem implicitlyDefinesRel_def (T : (L₀.sum L₁').Theory) {n : ℕ} (R : L₁'.Relations n) :
    ImplicitlyDefinesRel T R =
      ∀ (M : Type (max (max u₀ u₁) (max v₀ v₁))) [Nonempty M] [L₀.Structure M]
        (S₁ S₂ : L₁'.Structure M),
        @Theory.Model (L₀.sum L₁') M (@sumStructure L₀ L₁' M _ S₁) T →
        @Theory.Model (L₀.sum L₁') M (@sumStructure L₀ L₁' M _ S₂) T →
        ∀ x : Fin n → M,
          @Structure.RelMap L₁' M S₁ n R x ↔ @Structure.RelMap L₁' M S₂ n R x := by rfl

/-- Explicit definability of a relation symbol `R : L₁'.Relations n` over `L₀` in `T`. -/
def ExplicitlyDefinesRel (T : (L₀.sum L₁').Theory) {n : ℕ} (R : L₁'.Relations n) : Prop :=
  ∃ φ : L₀.Formula (Fin n),
    T ⊨ᵇ (Relations.formula (Sum.inr R : (L₀.sum L₁').Relations n) Term.var).iff
      ((LHom.sumInl : L₀ →ᴸ L₀.sum L₁').onFormula φ)

/-- Definitional unfolding of `ExplicitlyDefinesRel`. -/
theorem explicitlyDefinesRel_def (T : (L₀.sum L₁').Theory) {n : ℕ} (R : L₁'.Relations n) :
    ExplicitlyDefinesRel T R =
      ∃ φ : L₀.Formula (Fin n),
        T ⊨ᵇ (Relations.formula (Sum.inr R : (L₀.sum L₁').Relations n) Term.var).iff
          ((LHom.sumInl : L₀ →ᴸ L₀.sum L₁').onFormula φ) := by rfl

/-- Monotonicity of `ImplicitlyDefinesRel` under theory extensions. -/
theorem ImplicitlyDefinesRel.mono {T T' : (L₀.sum L₁').Theory} {n : ℕ} {R : L₁'.Relations n}
    (h : ImplicitlyDefinesRel T R) (hsub : T ⊆ T') : ImplicitlyDefinesRel T' R := fun M _ _ S₁ S₂
  h1 h2 => h M S₁ S₂ (@Theory.Model.mono (L₀.sum L₁') M (@sumStructure L₀ L₁' M _ S₁) T T' h1 hsub)
    (@Theory.Model.mono (L₀.sum L₁') M (@sumStructure L₀ L₁' M _ S₂) T T' h2 hsub)

/-- Monotonicity of `ExplicitlyDefinesRel` under theory extensions. -/
theorem ExplicitlyDefinesRel.mono {T T' : (L₀.sum L₁').Theory} {n : ℕ} {R : L₁'.Relations n}
    (h : ExplicitlyDefinesRel T R) (hsub : T ⊆ T') : ExplicitlyDefinesRel T' R :=
  let ⟨φ, hφ⟩ := h; ⟨φ, Theory.models_of_models_theory
    (fun _ hmem => Theory.models_sentence_of_mem (hsub hmem)) hφ⟩

/-- Implicit definability of a function symbol `f : L₁'.Functions n` over `L₀` in `T`. -/
def ImplicitlyDefinesFun (T : (L₀.sum L₁').Theory) {n : ℕ} (f : L₁'.Functions n) : Prop :=
  ∀ (M : Type (max (max u₀ u₁) (max v₀ v₁))) [Nonempty M] [L₀.Structure M]
    (S₁ S₂ : L₁'.Structure M),
    @Theory.Model (L₀.sum L₁') M (@sumStructure L₀ L₁' M _ S₁) T →
    @Theory.Model (L₀.sum L₁') M (@sumStructure L₀ L₁' M _ S₂) T →
    ∀ x : Fin n → M, @Structure.funMap L₁' M S₁ n f x = @Structure.funMap L₁' M S₂ n f x

/-- Definitional unfolding of `ImplicitlyDefinesFun`. -/
theorem implicitlyDefinesFun_def (T : (L₀.sum L₁').Theory) {n : ℕ} (f : L₁'.Functions n) :
    ImplicitlyDefinesFun T f =
      ∀ (M : Type (max (max u₀ u₁) (max v₀ v₁))) [Nonempty M] [L₀.Structure M]
        (S₁ S₂ : L₁'.Structure M),
        @Theory.Model (L₀.sum L₁') M (@sumStructure L₀ L₁' M _ S₁) T →
        @Theory.Model (L₀.sum L₁') M (@sumStructure L₀ L₁' M _ S₂) T →
        ∀ x : Fin n → M,
          @Structure.funMap L₁' M S₁ n f x = @Structure.funMap L₁' M S₂ n f x := by rfl

/-- Explicit definability of a function symbol `f : L₁'.Functions n` over `L₀` in `T`. -/
def ExplicitlyDefinesFun (T : (L₀.sum L₁').Theory) {n : ℕ} (f : L₁'.Functions n) : Prop :=
  ∃ φ : L₀.Formula (Fin (n + 1)),
    T ⊨ᵇ (Formula.graph (Sum.inr f : (L₀.sum L₁').Functions n)).iff
      ((LHom.sumInl : L₀ →ᴸ L₀.sum L₁').onFormula φ)

/-- Definitional unfolding of `ExplicitlyDefinesFun`. -/
theorem explicitlyDefinesFun_def (T : (L₀.sum L₁').Theory) {n : ℕ} (f : L₁'.Functions n) :
    ExplicitlyDefinesFun T f =
      ∃ φ : L₀.Formula (Fin (n + 1)),
        T ⊨ᵇ (Formula.graph (Sum.inr f : (L₀.sum L₁').Functions n)).iff
          ((LHom.sumInl : L₀ →ᴸ L₀.sum L₁').onFormula φ) := by rfl

/-- Monotonicity of `ImplicitlyDefinesFun` under theory extensions. -/
theorem ImplicitlyDefinesFun.mono {T T' : (L₀.sum L₁').Theory} {n : ℕ} {f : L₁'.Functions n}
    (h : ImplicitlyDefinesFun T f) (hsub : T ⊆ T') : ImplicitlyDefinesFun T' f := fun M _ _ S₁ S₂
  h1 h2 => h M S₁ S₂ (@Theory.Model.mono (L₀.sum L₁') M (@sumStructure L₀ L₁' M _ S₁) T T' h1 hsub)
    (@Theory.Model.mono (L₀.sum L₁') M (@sumStructure L₀ L₁' M _ S₂) T T' h2 hsub)

/-- Monotonicity of `ExplicitlyDefinesFun` under theory extensions. -/
theorem ExplicitlyDefinesFun.mono {T T' : (L₀.sum L₁').Theory} {n : ℕ} {f : L₁'.Functions n}
    (h : ExplicitlyDefinesFun T f) (hsub : T ⊆ T') : ExplicitlyDefinesFun T' f :=
  let ⟨φ, hφ⟩ := h; ⟨φ, Theory.models_of_models_theory
    (fun _ hmem => Theory.models_sentence_of_mem (hsub hmem)) hφ⟩

private theorem beth_explicit_of_implicit_formula {k : ℕ} (T : (L₀.sum L₁').Theory)
    (ψ : (L₀.sum L₁').Formula (Fin k))
    (himp : ∀ (M : Type (max (max u₀ u₁) (max v₀ v₁))) [Nonempty M] [L₀.Structure M]
      (S₁ S₂ : L₁'.Structure M),
      @Theory.Model (L₀.sum L₁') M (@sumStructure L₀ L₁' M _ S₁) T →
      @Theory.Model (L₀.sum L₁') M (@sumStructure L₀ L₁' M _ S₂) T →
      ∀ x : Fin k → M,
        @Formula.Realize (L₀.sum L₁') M (@sumStructure L₀ L₁' M _ S₁) _ ψ x ↔
        @Formula.Realize (L₀.sum L₁') M (@sumStructure L₀ L₁' M _ S₂) _ ψ x) :
    ∃ φ : L₀.Formula (Fin k), T ⊨ᵇ ψ.iff ((LHom.sumInl : L₀ →ᴸ L₀.sum L₁').onFormula φ) := by
  let L₀c := L₀[[Fin k]]
  let addFin : L₀.sum L₁' →ᴸ L₀c.sum L₁' := (L₀.lhomWithConstants (Fin k)).sumMap (LHom.id L₁')
  let ψconst : (L₀c.sum L₁').Sentence :=
    (addFin.onFormula ψ).subst (fun i => Constants.term (Sum.inl (L₀.con i)))
  let T₁ : (L₀c.sum L₁').Theory := addFin.onTheory T ∪ {ψconst}
  let T₂ : (L₀c.sum L₁').Theory := addFin.onTheory T ∪ {ψconst.not}
  have hunsat : ¬ ((jointInl L₀c L₁' L₁').onTheory T₁ ∪
      (jointInr L₀c L₁' L₁').onTheory T₂).IsSatisfiable := by
    rintro ⟨M⟩
    let TU := (jointInl L₀c L₁' L₁').onTheory T₁ ∪ (jointInr L₀c L₁' L₁').onTheory T₂
    have hMT₁ : M ⊨ (jointInl L₀c L₁' L₁').onTheory T₁ :=
      @Theory.Model.mono _ M _ _ TU inferInstance Set.subset_union_left
    have hMT₂ : M ⊨ (jointInr L₀c L₁' L₁').onTheory T₂ :=
      @Theory.Model.mono _ M _ _ TU inferInstance Set.subset_union_right
    let s₀ : L₀.Structure M :=
      ((LHom.sumInl : L₀c →ᴸ L₀c.sum (L₁'.sum L₁')).comp (L₀.lhomWithConstants (Fin k))).reduct M
    let s₁ : L₁'.Structure M :=
      ((LHom.sumInr : L₁'.sum L₁' →ᴸ L₀c.sum (L₁'.sum L₁')).comp LHom.sumInl).reduct M
    let s₂ : L₁'.Structure M :=
      ((LHom.sumInr : L₁'.sum L₁' →ᴸ L₀c.sum (L₁'.sum L₁')).comp LHom.sumInr).reduct M
    let sM₁ : (L₀.sum L₁').Structure M := @sumStructure L₀ L₁' M s₀ s₁
    let sM₂ : (L₀.sum L₁').Structure M := @sumStructure L₀ L₁' M s₀ s₂
    have hexp1 : @LHom.IsExpansionOn (L₀.sum L₁') (L₀c.sum (L₁'.sum L₁'))
        ((jointInl L₀c L₁' L₁').comp addFin) M sM₁ inferInstance :=
      @LHom.IsExpansionOn.mk _ _ _ M sM₁ inferInstance (fun _ _ => by rename_i F _; cases F <;> rfl)
        (fun _ _ => by rename_i R _; cases R <;> rfl)
    have hexp2 : @LHom.IsExpansionOn (L₀.sum L₁') (L₀c.sum (L₁'.sum L₁'))
        ((jointInr L₀c L₁' L₁').comp addFin) M sM₂ inferInstance :=
      @LHom.IsExpansionOn.mk _ _ _ M sM₂ inferInstance (fun _ _ => by rename_i F _; cases F <;> rfl)
        (fun _ _ => by rename_i R _; cases R <;> rfl)
    have hmod1 : @Theory.Model (L₀.sum L₁') M sM₁ T := @Theory.Model.mk _ M sM₁ T (fun τ hτ =>
      (@LHom.realize_onSentence (L₀.sum L₁') (L₀c.sum (L₁'.sum L₁')) M sM₁ inferInstance
        ((jointInl L₀c L₁' L₁').comp addFin) hexp1 τ).mp <| by
          rw [onSentence_comp]; exact @Theory.realize_sentence_of_mem _ M _ _ hMT₁ _
            ⟨addFin.onSentence τ, Set.mem_union_left _ ⟨τ, hτ, rfl⟩, rfl⟩)
    have hmod2 : @Theory.Model (L₀.sum L₁') M sM₂ T := @Theory.Model.mk _ M sM₂ T (fun τ hτ =>
      (@LHom.realize_onSentence (L₀.sum L₁') (L₀c.sum (L₁'.sum L₁')) M sM₂ inferInstance
        ((jointInr L₀c L₁' L₁').comp addFin) hexp2 τ).mp <| by
          rw [onSentence_comp]; exact @Theory.realize_sentence_of_mem _ M _ _ hMT₂ _
            ⟨addFin.onSentence τ, Set.mem_union_left _ ⟨τ, hτ, rfl⟩, rfl⟩)
    let c : Fin k → M := fun i => constantMap (L := L₀c.sum (L₁'.sum L₁')) (Sum.inl (L₀.con i))
    have hc' : (fun a => Term.realize (default : Empty → M)
        (Constants.term (L := L₀c.sum (L₁'.sum L₁')) (α := Empty) (Sum.inl (L₀.con a)))) = c :=
      funext fun _ => Term.realize_constants
    have hsubF : ∀ (ι : L₀c.sum L₁' →ᴸ L₀c.sum (L₁'.sum L₁')),
        (∀ i : Fin k, ι.onTerm (Constants.term (Sum.inl (L₀.con i))) =
          Constants.term (L := L₀c.sum (L₁'.sum L₁')) (α := Empty) (Sum.inl (L₀.con i))) →
        ι.onSentence ψconst = ((ι.comp addFin).onFormula ψ).subst (fun i =>
          Constants.term (L := L₀c.sum (L₁'.sum L₁')) (α := Empty) (Sum.inl (L₀.con i))) :=
      fun ι hι => by simp only [ψconst, LHom.onSentence, LHom.onFormula, onBoundedFormula_subst,
        onBoundedFormula_comp]; exact congrArg _ (funext hι)
    have hψ1 : @Formula.Realize (L₀.sum L₁') M sM₁ _ ψ c := by
      have hMψ := @Theory.realize_sentence_of_mem _ M _ _ hMT₁ _
        ⟨ψconst, Set.mem_union_right _ (Set.mem_singleton _), rfl⟩
      rw [hsubF _ fun i => by
        simp only [Constants.term, LHom.onTerm, jointInl]; congr 1; ext j; exact j.elim0] at hMψ
      change BoundedFormula.Realize _ (default : Empty → M) default at hMψ
      rw [BoundedFormula.realize_subst, hc'] at hMψ
      exact (@LHom.realize_onBoundedFormula (L₀.sum L₁') (L₀c.sum (L₁'.sum L₁')) M sM₁
        (Fin k) _ ((jointInl L₀c L₁' L₁').comp addFin) hexp1 0 ψ c default).mp hMψ
    have hψ2 : ¬ @Formula.Realize (L₀.sum L₁') M sM₂ _ ψ c := by
      have hMψ := @Theory.realize_sentence_of_mem _ M _ _ hMT₂ _
        ⟨ψconst.not, Set.mem_union_right _ (Set.mem_singleton _), rfl⟩
      change M ⊨ ((jointInr L₀c L₁' L₁').onSentence ψconst).not at hMψ
      rw [Sentence.realize_not] at hMψ; intro h2; apply hMψ
      rw [hsubF _ fun i => by
        simp only [Constants.term, LHom.onTerm, jointInr]; congr 1; ext j; exact j.elim0]
      change BoundedFormula.Realize _ (default : Empty → M) default
      rw [BoundedFormula.realize_subst, hc']
      exact (@LHom.realize_onBoundedFormula (L₀.sum L₁') (L₀c.sum (L₁'.sum L₁')) M sM₂
        (Fin k) _ ((jointInr L₀c L₁' L₁').comp addFin) hexp2 0 ψ c default).mpr h2
    exact hψ2 ((@himp M.Carrier inferInstance s₀ s₁ s₂ hmod1 hmod2 c).mp hψ1)
  have hsep : ∃ θ : L₀c.Sentence, (T₁ ⊨ᵇ (LHom.sumInl : L₀c →ᴸ L₀c.sum L₁').onSentence θ) ∧
      (T₂ ⊨ᵇ (LHom.sumInl : L₀c →ᴸ L₀c.sum L₁').onSentence θ.not) := by
    by_contra hno; exact hunsat (robinsonJointConsistency hno)
  obtain ⟨θ, h1, h2⟩ := hsep; refine ⟨Formula.equivSentence.symm θ, ?_⟩
  rw [Theory.models_formula_iff]; intro M v
  let s₀ : L₀.Structure M := (LHom.sumInl : L₀ →ᴸ L₀.sum L₁').reduct M
  let s₁ : L₁'.Structure M := (LHom.sumInr : L₁' →ᴸ L₀.sum L₁').reduct M
  let sL₀c : L₀c.Structure M := @withConstantsStructure L₀ M s₀ (Fin k) (constantsOn.structure v)
  let sExp : (L₀c.sum L₁').Structure M := @sumStructure L₀c L₁' M sL₀c s₁
  let sMOrig : (L₀.sum L₁').Structure M := inferInstance
  have hexpAdd : @LHom.IsExpansionOn (L₀.sum L₁') (L₀c.sum L₁') addFin M sMOrig sExp :=
    ⟨fun _ _ => by rename_i F _; cases F <;> rfl, fun _ _ => by rename_i R _; cases R <;> rfl⟩
  have hMadd : @Theory.Model (L₀c.sum L₁') M sExp (addFin.onTheory T) :=
    @Theory.Model.mk _ M sExp _ (fun _ ⟨τ, hτ, h⟩ => h ▸ (@LHom.realize_onSentence _ _ M _ sExp
      addFin hexpAdd τ).mpr (Theory.realize_sentence_of_mem T hτ))
  have hψconst_iff : @Sentence.Realize (L₀c.sum L₁') M sExp ψconst ↔ ψ.Realize v := by
    change @BoundedFormula.Realize (L₀c.sum L₁') M sExp Empty 0 ψconst default default ↔ _
    rw [BoundedFormula.realize_subst, show (fun i => @Term.realize (L₀c.sum L₁') M sExp Empty
      default (Constants.term (L := L₀c.sum L₁') (α := Empty) (Sum.inl (L₀.con i)))) = v from
        funext fun _ => Term.realize_constants]
    exact @LHom.realize_onBoundedFormula (L₀.sum L₁') (L₀c.sum L₁') M _
      (Fin k) sExp addFin hexpAdd 0 ψ v default
  have hθ_iff : @Sentence.Realize (L₀c.sum L₁') M sExp
      ((LHom.sumInl : L₀c →ᴸ L₀c.sum L₁').onSentence θ) ↔
      ((LHom.sumInl : L₀ →ᴸ L₀.sum L₁').onFormula (Formula.equivSentence.symm θ)).Realize v :=
    (@LHom.realize_onSentence L₀c (L₀c.sum L₁') M sL₀c sExp LHom.sumInl
      (@LHom.sumInl_isExpansionOn L₀c L₁' M sL₀c s₁) θ).trans
      ((@realize_equivSentence_symm_iff L₀ (Fin k) M s₀ sL₀c
        (@withConstants_expansion L₀ M s₀ (Fin k) (constantsOn.structure v)) θ).symm.trans
        (@LHom.realize_onFormula L₀ (L₀.sum L₁') M s₀ (Fin k) _ LHom.sumInl
          (LHom.isExpansionOn_reduct _ _) (Formula.equivSentence.symm θ) v).symm)
  rw [Formula.realize_iff, ← hψconst_iff, ← hθ_iff]; refine ⟨fun hψ => ?_, fun hθ => ?_⟩
  · have _ : @Theory.Model (L₀c.sum L₁') M sExp T₁ :=
      @Theory.model_union_iff (L₀c.sum L₁') M sExp _ _ |>.mpr
        ⟨hMadd, @Theory.model_singleton_iff (L₀c.sum L₁') M sExp _ |>.mpr hψ⟩
    exact @Theory.ModelsBoundedFormula.realize_sentence _ T₁ _ h1 M sExp inferInstance inferInstance
  · by_contra hψ
    have _ : @Theory.Model (L₀c.sum L₁') M sExp T₂ :=
      @Theory.model_union_iff (L₀c.sum L₁') M sExp _ _ |>.mpr
        ⟨hMadd, @Theory.model_singleton_iff (L₀c.sum L₁') M sExp _ |>.mpr
          ((@Sentence.realize_not _ M sExp ψconst).mpr hψ)⟩
    exact ((@Sentence.realize_not _ M sExp _).mp (@Theory.ModelsBoundedFormula.realize_sentence _
      T₂ _ h2 M sExp inferInstance inferInstance)) hθ

/-- Beth's Definability Theorem for relation symbols. -/
theorem bethDefinability_rel (T : (L₀.sum L₁').Theory) {n : ℕ} (R : L₁'.Relations n) :
    ImplicitlyDefinesRel T R ↔ ExplicitlyDefinesRel T R := by
  have hrelReal : ∀ (M : Type (max (max u₀ u₁) (max v₀ v₁))) [L₀.Structure M]
      (S : L₁'.Structure M) (x : Fin n → M),
      @Formula.Realize (L₀.sum L₁') M (@sumStructure L₀ L₁' M _ S) _
        (Relations.formula (Sum.inr R : (L₀.sum L₁').Relations n) Term.var) x ↔
      @Structure.RelMap L₁' M S n R x := fun M _ S x => by
    let _ : L₁'.Structure M := S
    dsimp only [Formula.Realize, Relations.formula, Relations.boundedFormula,
      BoundedFormula.Realize]; simp only [Term.realize_relabel, Term.realize_var]; rfl
  refine ⟨fun himp => beth_explicit_of_implicit_formula T _ fun M _ _ S₁ S₂ h1 h2 x =>
      (hrelReal M S₁ x).trans ((@himp M _ _ S₁ S₂ h1 h2 x).trans (hrelReal M S₂ x).symm),
    fun ⟨φ, hφ⟩ M _ _ S₁ S₂ h1 h2 x => ?_⟩
  have hside : ∀ (S : L₁'.Structure M),
      @Theory.Model (L₀.sum L₁') M (@sumStructure L₀ L₁' M _ S) T →
      (@Structure.RelMap L₁' M S n R x ↔ φ.Realize x) := fun S hS => by
    let _ : L₁'.Structure M := S
    have hr := @Theory.ModelsBoundedFormula.realize_formula _ T _ _ hφ M
      (@sumStructure L₀ L₁' M _ S) hS inferInstance x
    rwa [Formula.realize_iff, hrelReal M S x, LHom.realize_onFormula] at hr
  exact (hside S₁ h1).trans (hside S₂ h2).symm

/-- Beth's Definability Theorem for function symbols. -/
theorem bethDefinability_fun (T : (L₀.sum L₁').Theory) {n : ℕ} (f : L₁'.Functions n) :
    ImplicitlyDefinesFun T f ↔ ExplicitlyDefinesFun T f := by
  have hgrReal : ∀ (M : Type (max (max u₀ u₁) (max v₀ v₁))) [L₀.Structure M]
      (S : L₁'.Structure M) (v : Fin (n + 1) → M),
      @Formula.Realize (L₀.sum L₁') M (@sumStructure L₀ L₁' M _ S) _
        (Formula.graph (Sum.inr f : (L₀.sum L₁').Functions n)) v ↔
      v 0 = @Structure.funMap L₁' M S n f (v ∘ Fin.succ) := fun M _ S v => by
    let _ : (L₀.sum L₁').Structure M := @sumStructure L₀ L₁' M _ S
    have hcons : Fin.cons (v 0) (v ∘ Fin.succ) = v := Fin.cons_self_tail v
    have hr := @Formula.realize_graph (L₀.sum L₁') M _ n
      (Sum.inr f : (L₀.sum L₁').Functions n) (v ∘ Fin.succ) (v 0)
    rw [hcons] at hr; exact hr.trans eq_comm
  refine ⟨fun himp => beth_explicit_of_implicit_formula T _ fun M _ _ S₁ S₂ h1 h2 v => by
      rw [hgrReal M S₁ v, hgrReal M S₂ v, @himp M _ _ S₁ S₂ h1 h2 (v ∘ Fin.succ)],
    fun ⟨φ, hφ⟩ M _ _ S₁ S₂ h1 h2 x => ?_⟩
  let v : Fin (n + 1) → M := Fin.cons (@Structure.funMap L₁' M S₁ n f x) x
  have hside : ∀ (S : L₁'.Structure M),
      @Theory.Model (L₀.sum L₁') M (@sumStructure L₀ L₁' M _ S) T →
      (@Structure.funMap L₁' M S₁ n f x = @Structure.funMap L₁' M S n f x ↔ φ.Realize v) :=
    fun S hS => by
      let _ : L₁'.Structure M := S
      have hr := @Theory.ModelsBoundedFormula.realize_formula _ T _ _ hφ M
        (@sumStructure L₀ L₁' M _ S) hS inferInstance v
      rwa [Formula.realize_iff, hgrReal M S v, LHom.realize_onFormula] at hr
  exact (hside S₂ h2).mpr ((hside S₁ h1).mp rfl)
end BethDefinability

/-- Combined Craig Interpolation and Beth Definability Theorem. -/
theorem craigInterpolation_bethDefinability
    {L₀ : Language.{u₀, v₀}} {L₁' : Language.{u₁, v₁}} {L₂' : Language.{u₂, v₂}} :
    (∀ (φ₁ : (L₀.sum L₁').Sentence) (φ₂ : (L₀.sum L₂').Sentence),
      ({(jointInl L₀ L₁' L₂').onSentence φ₁} : (L₀.sum (L₁'.sum L₂')).Theory) ⊨ᵇ
        (jointInr L₀ L₁' L₂').onSentence φ₂ →
      ∃ θ : L₀.Sentence,
        ({φ₁} ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁').onSentence θ) ∧
        ({(LHom.sumInl : L₀ →ᴸ L₀.sum L₂').onSentence θ} ⊨ᵇ φ₂)) ∧
    (∀ (T : (L₀.sum L₁').Theory) {n : ℕ} (R : L₁'.Relations n),
      ImplicitlyDefinesRel T R ↔ ExplicitlyDefinesRel T R) ∧
    (∀ (T : (L₀.sum L₁').Theory) {n : ℕ} (f : L₁'.Functions n),
      ImplicitlyDefinesFun T f ↔ ExplicitlyDefinesFun T f) :=
  ⟨fun φ₁ φ₂ h => craigInterpolation φ₁ φ₂ h,
   fun T _ R => bethDefinability_rel T R, fun T _ f => bethDefinability_fun T f⟩

/-! ### Section 5: Concrete Non-Vacuity and Sharpness Witnesses -/

private noncomputable def unaryPredLang : Language.{0, 0} where
  Functions _ := Empty; Relations | 1 => Unit | _ => Empty

/-- Sharpness witness for diagrams: `positiveDiagram ⊊ basicDiagram ⊊ fullElementaryDiagram`. -/
private theorem diagram_hierarchy_sharpness_witness :
    (∃ (L : Language.{0, 0}) (sM sN : L.Structure Bool) (c : Bool → Bool),
      @Theory.Model L[[Bool]] Bool
        (@withConstantsStructure L Bool sN Bool (constantsOn.structure c))
        (@positiveDiagram L Bool sM) ∧
      ¬ @Theory.Model L[[Bool]] Bool
        (@withConstantsStructure L Bool sN Bool (constantsOn.structure c))
        (@basicDiagram L Bool sM)) ∧
    (∃ (c : PUnit.{1} → Bool),
      @Theory.Model Language.empty[[PUnit.{1}]] Bool
        (@withConstantsStructure Language.empty Bool emptyStructure PUnit.{1}
          (constantsOn.structure c))
        (@basicDiagram Language.empty PUnit.{1} emptyStructure) ∧
      ¬ @Theory.Model Language.empty[[PUnit.{1}]] Bool
        (@withConstantsStructure Language.empty Bool emptyStructure PUnit.{1}
          (constantsOn.structure c))
        (@fullElementaryDiagram Language.empty PUnit.{1} emptyStructure)) := by
  constructor
  · let sF : unaryPredLang.Structure Bool :=
      ⟨fun f => Empty.elim f, fun {n} r _ => match n, r with | 1, () => False⟩
    let sT : unaryPredLang.Structure Bool :=
      ⟨fun f => Empty.elim f, fun {n} r _ => match n, r with | 1, () => True⟩
    refine ⟨unaryPredLang, sF, sT, id, ?_, fun hmod => ?_⟩
    · exact @models_positiveDiagram_of_hom unaryPredLang Bool Bool sF sT
        (@Hom.mk unaryPredLang Bool Bool sF sT id (fun fn _ => Empty.elim fn) fun {n} R _ _ => by
          cases n with | zero => exact Empty.elim R | succ m => cases m with
            | zero => exact trivial | succ _ => exact Empty.elim R)
    · obtain ⟨e, he⟩ :=
        (@isEmbedding_iff_models_basicDiagram unaryPredLang Bool Bool sF sT id).mpr hmod
      have h1 : @Structure.RelMap unaryPredLang Bool sT 1 () (e ∘ fun _ : Fin 1 => false) := by
        rw [show (e ∘ fun _ : Fin 1 => false) = fun _ => false from funext fun _ => by
          rw [he]; rfl]; exact trivial
      exact (@Embedding.map_rel unaryPredLang Bool Bool sF sT e 1 () (fun _ => false)).mp h1
  · let _ : Language.empty.Structure Bool := emptyStructure
    let _ : Language.empty.Structure PUnit.{1} := emptyStructure
    refine ⟨fun _ => false, models_basicDiagram_of_embedding
      ⟨⟨fun _ => false, fun a b _ => Subsingleton.elim a b⟩, fun fn _ => Empty.elim fn,
        fun r _ => Empty.elim r⟩, fun hmod => ?_⟩
    obtain ⟨e, _⟩ := (@isElementaryEmbedding_iff_models_fullElementaryDiagram Language.empty
      PUnit.{1} Bool emptyStructure emptyStructure (fun _ => false)).mpr hmod
    exact Bool.false_ne_true (((e.map_sentence (∀' ∀' ((&0) =' (&1)))).mp (fun _ _ => rfl))
      false true)

/-- Positive and negative sharpness witnesses for Beth definability. -/
private theorem bethDefinability_positive_and_negative_witness :
    (∃ (L₀ L₁' : Language.{0, 0}) (T : (L₀.sum L₁').Theory) (R : L₁'.Relations 1),
      ExplicitlyDefinesRel T R ∧ ImplicitlyDefinesRel T R) ∧
    (∃ (L₁' : Language.{0, 0}) (T : (Language.empty.sum L₁').Theory) (R : L₁'.Relations 1),
      T.IsSatisfiable ∧ ¬ ImplicitlyDefinesRel T R ∧ ¬ ExplicitlyDefinesRel T R) := by
  constructor
  · let R₁ : (unaryPredLang.sum unaryPredLang).Relations 1 := Sum.inr ()
    let R₀ : (unaryPredLang.sum unaryPredLang).Relations 1 := Sum.inl ()
    let T : (unaryPredLang.sum unaryPredLang).Theory :=
      {∀' ((Relations.boundedFormula R₁ (fun _ => &0)).iff
        (Relations.boundedFormula R₀ (fun _ => &0)).not)}
    have hexp : ExplicitlyDefinesRel T (n := 1) () := by
      refine ⟨(Relations.formula (() : unaryPredLang.Relations 1) Term.var).not, ?_⟩
      rw [Theory.models_formula_iff]; intro M v
      let s₀ : unaryPredLang.Structure M :=
        (LHom.sumInl : unaryPredLang →ᴸ unaryPredLang.sum unaryPredLang).reduct M
      have hv := (Theory.realize_sentence_of_mem T (Set.mem_singleton _)) (v 0)
      rw [Formula.realize_iff,
        @LHom.realize_onFormula unaryPredLang (unaryPredLang.sum unaryPredLang) M s₀ (Fin 1) _
          LHom.sumInl (LHom.isExpansionOn_reduct LHom.sumInl M) _ v,
        @Formula.realize_not unaryPredLang M s₀ (Fin 1) _ v]
      dsimp only [Formula.Realize, Relations.formula, Relations.boundedFormula,
        BoundedFormula.Realize]; simp only [Term.realize_relabel, Term.realize_var]
      rw [BoundedFormula.realize_iff, BoundedFormula.realize_not] at hv
      dsimp only [Relations.boundedFormula, BoundedFormula.Realize] at hv
      rw [show (fun i : Fin 1 => (Sum.elim v (default : Fin 0 → M) ∘ Sum.inl) i) =
        fun _ => v 0 from funext fun i => by fin_cases i; rfl]; exact hv
    exact ⟨unaryPredLang, unaryPredLang, T, (), hexp, (bethDefinability_rel T (n := 1) ()).mpr hexp⟩
  · let R₁ : (Language.empty.sum unaryPredLang).Relations 1 := Sum.inr ()
    let T : (Language.empty.sum unaryPredLang).Theory :=
      {∃' Relations.boundedFormula R₁ (fun _ => &0),
       ∃' (Relations.boundedFormula R₁ (fun _ => &0)).not}
    let S₁ : unaryPredLang.Structure Bool :=
      ⟨fun f => Empty.elim f, fun {n} r x => match n, r with | 1, () => x 0 = true⟩
    let S₂ : unaryPredLang.Structure Bool :=
      ⟨fun f => Empty.elim f, fun {n} r x => match n, r with | 1, () => x 0 = false⟩
    let sB₁ := @sumStructure Language.empty unaryPredLang Bool emptyStructure S₁
    let sB₂ := @sumStructure Language.empty unaryPredLang Bool emptyStructure S₂
    have hM1 : @Theory.Model (Language.empty.sum unaryPredLang) Bool sB₁ T :=
      @Theory.Model.mk _ Bool sB₁ T (fun _ hφ => by
        let _ := sB₁; rcases hφ with rfl | rfl
        · exact BoundedFormula.realize_ex.mpr ⟨true, rfl⟩
        · exact BoundedFormula.realize_ex.mpr ⟨false, Bool.false_ne_true⟩)
    have hM2 : @Theory.Model (Language.empty.sum unaryPredLang) Bool sB₂ T :=
      @Theory.Model.mk _ Bool sB₂ T (fun _ hφ => by
        let _ := sB₂; rcases hφ with rfl | rfl
        · exact BoundedFormula.realize_ex.mpr ⟨false, rfl⟩
        · exact BoundedFormula.realize_ex.mpr ⟨true, fun h => Bool.false_ne_true h.symm⟩)
    have hnotImp : ¬ ImplicitlyDefinesRel T (n := 1) () := fun himp =>
      Bool.false_ne_true ((@himp Bool inferInstance emptyStructure S₁ S₂ hM1 hM2
        (fun _ => true)).mp rfl).symm
    exact ⟨unaryPredLang, T, (), @Theory.Model.isSatisfiable _ T Bool _ sB₁ hM1, hnotImp,
      fun hexp => hnotImp ((bethDefinability_rel T (n := 1) ()).mpr hexp)⟩

/-- Concrete non-vacuity witness for `robinsonJointConsistency` and `craigInterpolation`. -/
private theorem robinson_craig_nonvacuity_witness :
    ∃ (L₁' L₂' : Language.{0, 0}) (T₁ : (Language.empty.sum L₁').Theory)
      (T₂ : (Language.empty.sum L₂').Theory),
      ((jointInl Language.empty L₁' L₂').onTheory T₁ ∪
        (jointInr Language.empty L₁' L₂').onTheory T₂).IsSatisfiable ∧
      (∃ θ : Language.empty.Sentence,
        ({(⊤ : (Language.empty.sum L₁').Sentence)} ⊨ᵇ
          (LHom.sumInl : Language.empty →ᴸ Language.empty.sum L₁').onSentence θ) ∧
        ({(LHom.sumInl : Language.empty →ᴸ Language.empty.sum L₂').onSentence θ} ⊨ᵇ
          (⊤ : (Language.empty.sum L₂').Sentence))) := by
  let ax : (Language.empty.sum unaryPredLang).Sentence :=
    ∃' Relations.boundedFormula (Sum.inr () : (Language.empty.sum unaryPredLang).Relations 1)
      (fun _ => &0)
  have hno_sep : ¬ ∃ θ : Language.empty.Sentence,
      (({ax} : (Language.empty.sum unaryPredLang).Theory) ⊨ᵇ
        (LHom.sumInl : Language.empty →ᴸ Language.empty.sum unaryPredLang).onSentence θ) ∧
      (({ax} : (Language.empty.sum unaryPredLang).Theory) ⊨ᵇ
        (LHom.sumInl : Language.empty →ᴸ Language.empty.sum unaryPredLang).onSentence θ.not) := by
    rintro ⟨θ, h1, h2⟩
    let S : unaryPredLang.Structure Bool :=
      ⟨fun f => Empty.elim f, fun {n} r _ => match n, r with | 1, () => True⟩
    let sB := @sumStructure Language.empty unaryPredLang Bool emptyStructure S; let _ := sB
    have hM : @Theory.Model (Language.empty.sum unaryPredLang) Bool sB {ax} :=
      Theory.model_singleton_iff.mpr (BoundedFormula.realize_ex.mpr ⟨true, trivial⟩)
    exact ((@Sentence.realize_not _ Bool sB _).mp (@Theory.ModelsBoundedFormula.realize_sentence _
      {ax} _ h2 Bool sB hM inferInstance)) (@Theory.ModelsBoundedFormula.realize_sentence _ {ax} _
        h1 Bool sB hM inferInstance)
  exact ⟨unaryPredLang, unaryPredLang, {ax}, {ax},
    robinsonJointConsistency (L₀ := Language.empty) (L₁' := unaryPredLang)
      (L₂' := unaryPredLang) hno_sep,
    craigInterpolation (L₀ := Language.empty) (L₁' := unaryPredLang) (L₂' := unaryPredLang) ⊤ ⊤
      (by rw [Theory.models_sentence_iff]; intro M; exact BoundedFormula.realize_top.mpr trivial)⟩
end PaperLib.ModelTheory.AECContinuousRobinson
