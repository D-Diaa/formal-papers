module

public import PaperLib.Logic.ProofTheory.BaseExtension.Sandqvist
public import PaperLib.ModelTheory.Arithmetic.FirstOrderProof

/-!
# Soundness of Classical First-Order Provability in Sandqvist Semantics

This module connects the Hilbert-style classical first-order proof calculus
(`PaperLib.FirstOrder.Language.Theory.HilbertProves`) to Sandqvist's inferentialist
base-extension semantics (`PaperLib.BaseExtension.Sandqvist.BaseSupports` and
`PaperLib.BaseExtension.Sandqvist.TheoryEntails`).

## Main definitions

- `PaperLib.BaseExtension.Sandqvist.eqReflSentence`,
  `PaperLib.BaseExtension.Sandqvist.eqSymmSentence`,
  `PaperLib.BaseExtension.Sandqvist.eqTransSentence`,
  `PaperLib.BaseExtension.Sandqvist.eqSubstSentence`,
  `PaperLib.BaseExtension.Sandqvist.eqFuncSentence`,
  `PaperLib.BaseExtension.Sandqvist.eqRelSentence`: closed first-order equality and congruence
  axiom sentences.
- `PaperLib.BaseExtension.Sandqvist.SupportsEquality`: support predicate for equality on atomic
  bases.

## Main results

- `PaperLib.BaseExtension.Sandqvist.SupportsEquality.mono`,
  `PaperLib.BaseExtension.Sandqvist.SupportsEquality.refl`,
  `PaperLib.BaseExtension.Sandqvist.SupportsEquality.symm`,
  `PaperLib.BaseExtension.Sandqvist.SupportsEquality.subst`,
  `PaperLib.BaseExtension.Sandqvist.SupportsEquality.trans`,
  `PaperLib.BaseExtension.Sandqvist.supportsEquality_eqSymmSentence`,
  `PaperLib.BaseExtension.Sandqvist.supportsEquality_eqTransSentence`,
  `PaperLib.BaseExtension.Sandqvist.supportsEquality_eqFuncSentence`,
  `PaperLib.BaseExtension.Sandqvist.supportsEquality_eqRelSentence`: derived congruence and
  sentence-support laws under equality support.
- `PaperLib.BaseExtension.Sandqvist.BaseSupports.of_hilbertProves`,
  `PaperLib.BaseExtension.Sandqvist.TheoryEntails.of_hilbertProves`,
  `PaperLib.BaseExtension.Sandqvist.not_hilbertProves_bot_of_baseSupports`: soundness of classical
  Hilbert provability with respect to Sandqvist base support and compact base-extension
  consequence.

## References

- Alexander V. Gheorghiu and David J. Pym, *Definite Formulae, Negation-as-Failure, and the
  Base-Extension Semantics of Intuitionistic Propositional Logic*, Bulletin of the Section of
  Logic 52 (2023), DOI `10.18778/0138-0680.2023.16`.
- Alexander V. Gheorghiu and David J. Pym, *From Proof-Theoretic Validity to Base-Extension
  Semantics for Intuitionistic Propositional Logic*, Studia Logica (2025),
  DOI `10.1007/s11225-024-10163-9`.
- Dirk van Dalen, *Logic and Structure*, Universitext, Springer (1980),
  DOI `10.1007/978-1-4471-4558-5`.
-/

public section

universe u v

namespace PaperLib.BaseExtension.Sandqvist

open _root_.FirstOrder _root_.FirstOrder.Language
open PaperLib.FirstOrder.BoundedFormula (substBound)
open PaperLib.FirstOrder.Language (IsLogicalAxiom)
open PaperLib.FirstOrder.Language.BoundedFormula
  (weakenLast weakenLast_def substLast substLast_def impOfFin impOfFin_zero impOfFin_succ
    substBound_id substBound_substBound)
open PaperLib.FirstOrder.Language.Theory (HilbertProves)

private lemma substBound_equal {L : Language.{u, v}} {α : Type*} {n m : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin n)) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    substBound (BoundedFormula.equal t₁ t₂) σ =
      BoundedFormula.equal (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := rfl

private lemma substBound_bdEqual {L : Language.{u, v}} {α : Type*} {n m : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin n)) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    substBound (t₁ =' t₂) σ =
      (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ) ='
       t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := rfl

private lemma substBound_rel {L : Language.{u, v}} {α : Type*} {n m l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    substBound (BoundedFormula.rel R ts) σ =
      BoundedFormula.rel R (fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := rfl

private lemma substBound_imp {L : Language.{u, v}} {α : Type*} {n m : ℕ}
    (φ₁ φ₂ : L.BoundedFormula α n) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    substBound (φ₁ ⟹ φ₂) σ = (substBound φ₁ σ) ⟹ (substBound φ₂ σ) := rfl

private lemma substBound_all {L : Language.{u, v}} {α : Type*} {n m : ℕ}
    (φ : L.BoundedFormula α (n + 1)) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    substBound (∀' φ) σ = ∀' (substBound φ
      (Fin.snoc (fun i : Fin n ↦ (σ i).relabel (Sum.map id Fin.castSucc)) (&(Fin.last m)))) :=
  rfl

private lemma closedTerm_relabel_elim0 {L : Language.{u, v}} (s u : ClosedTerm L) :
    (s.relabel (Sum.map id (Fin.elim0 : Fin 0 → Fin 1))).subst
      (Sum.elim (Term.var ∘ Sum.inl) (Fin.snoc (fun i : Fin 0 ↦ &i) u)) = s := by
  induction s with
  | var x => cases x with | inl e => exact e.elim | inr i => exact Fin.elim0 i
  | func _ _ ih => simp only [Term.relabel, Term.subst, ih]

private lemma closedTerm_relabel_castSucc_snoc' {L : Language.{u, v}}
    (s t : ClosedTerm L) :
    (s.relabel (Sum.map id (Fin.castSucc : Fin 0 → Fin 1))).subst
      (Sum.elim (Term.var ∘ Sum.inl) (Fin.snoc (fun i : Fin 0 ↦ &i) t)) = s := by
  induction s with
  | var x => cases x with | inl e => exact e.elim | inr i => exact Fin.elim0 i
  | func _ _ ih => simp only [Term.relabel, Term.subst, ih]

private lemma substBound_snoc_relabel' {L : Language.{u, v}} {k : ℕ}
    (φ : L.BoundedFormula Empty (k + 1)) (σ : Fin k → ClosedTerm L) (t : ClosedTerm L) :
    substLast (substBound φ
      (Fin.snoc (fun i : Fin k ↦ (σ i).relabel (Sum.map id Fin.castSucc)) (&(Fin.last 0)))) t =
      substBound φ (Fin.snoc σ t) := by
  rw [substLast_def, substBound_substBound]
  congr 1; funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last, Fin.snoc_last]
    rfl
  · simp only [Fin.snoc_castSucc]
    exact closedTerm_relabel_castSucc_snoc' (σ j) t

private lemma weakenLast_substBound_snoc {L : Language.{u, v}} {k : ℕ}
    (φ : L.BoundedFormula Empty k) (σ : Fin k → ClosedTerm L) (t : ClosedTerm L) :
    substLast (substBound (weakenLast φ)
      (Fin.snoc (fun i : Fin k ↦ (σ i).relabel (Sum.map id Fin.castSucc)) (&(Fin.last 0)))) t =
      substBound φ σ := by
  rw [weakenLast_def, substBound_substBound, substLast_def, substBound_substBound]
  congr 1; funext i
  simp only [Term.subst, Function.comp_apply, Sum.elim_inr, Fin.snoc_castSucc]
  exact closedTerm_relabel_castSucc_snoc' (σ i) t

private lemma substLast_substBound {L : Language.{u, v}} {k : ℕ}
    (φ : L.BoundedFormula Empty (k + 1)) (t : L.Term (Empty ⊕ Fin k))
    (σ : Fin k → ClosedTerm L) :
    substBound (substLast φ t) σ =
      substLast (substBound φ
        (Fin.snoc (fun i : Fin k ↦ (σ i).relabel (Sum.map id Fin.castSucc)) (&(Fin.last 0))))
        (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  rw [substLast_def, substBound_substBound, substLast_def, substBound_substBound]
  congr 1; funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last, Fin.snoc_last]
    rfl
  · simp only [Fin.snoc_castSucc]
    exact (closedTerm_relabel_castSucc_snoc' (σ j) _).symm

/-- Closed equality reflexivity sentence `∀ x, x = x`. -/
@[expose]
def eqReflSentence (L : Language.{u, v}) : L.Sentence :=
  (BoundedFormula.equal (&0 : L.Term (Empty ⊕ Fin 1)) &0).alls

/-- Closed equality symmetry sentence `∀ x y, x = y → y = x`. -/
@[expose]
def eqSymmSentence (L : Language.{u, v}) : L.Sentence :=
  (((&0 : L.Term (Empty ⊕ Fin 2)) =' &1) ⟹ (&1 =' &0)).alls

/-- Closed equality transitivity sentence `∀ x y z, x = y → y = z → x = z`. -/
@[expose]
def eqTransSentence (L : Language.{u, v}) : L.Sentence :=
  (((&0 : L.Term (Empty ⊕ Fin 3)) =' &1) ⟹ (&1 =' &2) ⟹ (&0 =' &2)).alls

/-- Closed equality substitution sentence `∀ x y, x = y → φ(x) → φ(y)` for a one-variable
formula `φ : L.BoundedFormula Empty 1`. -/
@[expose]
def eqSubstSentence {L : Language.{u, v}} (φ : L.BoundedFormula Empty 1) : L.Sentence :=
  (((&0 : L.Term (Empty ⊕ Fin 2)) =' &1) ⟹
    (substBound φ (fun _ ↦ (&0 : L.Term (Empty ⊕ Fin 2)))) ⟹
    (substBound φ (fun _ ↦ (&1 : L.Term (Empty ⊕ Fin 2))))).alls

/-- Closed function congruence sentence for `f : L.Functions n`. -/
@[expose]
def eqFuncSentence {L : Language.{u, v}} {n : ℕ} (f : L.Functions n) : L.Sentence :=
  (impOfFin
    (fun i : Fin n ↦
      (&⟨i.1, Nat.lt_add_right n i.2⟩ : L.Term (Empty ⊕ Fin (n + n))) ='
      &⟨n + i.1, Nat.add_lt_add_left i.2 n⟩)
    (Term.func f (fun i : Fin n ↦ &⟨i.1, Nat.lt_add_right n i.2⟩) ='
     Term.func f (fun i : Fin n ↦ &⟨n + i.1, Nat.add_lt_add_left i.2 n⟩))).alls

/-- Closed relation congruence sentence for `R : L.Relations n`. -/
@[expose]
def eqRelSentence {L : Language.{u, v}} {n : ℕ} (R : L.Relations n) : L.Sentence :=
  (impOfFin
    (fun i : Fin n ↦
      (&⟨i.1, Nat.lt_add_right n i.2⟩ : L.Term (Empty ⊕ Fin (n + n))) ='
      &⟨n + i.1, Nat.add_lt_add_left i.2 n⟩)
    (BoundedFormula.rel R (fun i : Fin n ↦ &⟨i.1, Nat.lt_add_right n i.2⟩) ⟹
     BoundedFormula.rel R (fun i : Fin n ↦ &⟨n + i.1, Nat.add_lt_add_left i.2 n⟩))).alls

/-- Support predicate for equality in an atomic base `B`: `B` supports reflexivity `∀ x, x = x`
and the substitution schema `∀ x y, x = y → φ(x) → φ(y)` for all `1`-variable formulas `φ`. -/
@[expose]
def SupportsEquality {L : Language.{u, v}} (B : AtomicBase L) : Prop :=
  BaseSupports B (eqReflSentence L) ∧
    ∀ φ : L.BoundedFormula Empty 1, BaseSupports B (eqSubstSentence φ)

@[grind =]
theorem supportsEquality_iff {L : Language.{u, v}} (B : AtomicBase L) :
    SupportsEquality B ↔
      BaseSupports B (eqReflSentence L) ∧
        ∀ φ : L.BoundedFormula Empty 1, BaseSupports B (eqSubstSentence φ) := Iff.rfl

/-- Any base supporting equality supports the closed reflexivity sentence `∀ x, x = x`. -/
@[simp]
theorem supportsEquality_eqReflSentence {L : Language.{u, v}} {B : AtomicBase L}
    (heq : SupportsEquality B) : BaseSupports B (eqReflSentence L) :=
  heq.1

/-- Any base supporting equality supports each substitution sentence `eqSubstSentence φ`. -/
@[simp]
theorem supportsEquality_eqSubstSentence {L : Language.{u, v}} {B : AtomicBase L}
    (heq : SupportsEquality B) (φ : L.BoundedFormula Empty 1) :
    BaseSupports B (eqSubstSentence φ) :=
  heq.2 φ

/-- Base extension monotonicity for equality support. -/
theorem SupportsEquality.mono {L : Language.{u, v}} {B C : AtomicBase L} (hsub : B ⊆ C)
    (heq : SupportsEquality B) : SupportsEquality C :=
  ⟨heq.1.mono hsub, fun φ ↦ (heq.2 φ).mono hsub⟩

/-- Any base supporting equality supports reflexivity `t = t` for every closed term `t`. -/
theorem SupportsEquality.refl {L : Language.{u, v}} {B : AtomicBase L}
    (heq : SupportsEquality B) (t : ClosedTerm L) : BaseSupports B (t =' t) := by
  have h := (baseSupports_alls_iff B _).mp heq.1 ![t]
  simpa [substBound_equal, Term.bdEqual, Term.subst] using h

/-- Substitution of equals in a base supporting equality. -/
theorem SupportsEquality.subst {L : Language.{u, v}} {B : AtomicBase L}
    (heq : SupportsEquality B) (φ : L.BoundedFormula Empty 1) (t₁ t₂ : ClosedTerm L)
    (heqt : BaseSupports B (t₁ =' t₂)) (hφ : BaseSupports B (substLast φ t₁)) :
    BaseSupports B (substLast φ t₂) := by
  have h := (baseSupports_alls_iff B _).mp (heq.2 φ) ![t₁, t₂]
  have hsub0 : substBound (substBound φ (fun _ ↦ (&0 : L.Term (Empty ⊕ Fin 2)))) ![t₁, t₂] =
      substLast φ t₁ := by
    rw [substBound_substBound, substLast_def]
    congr 1
  have hsub1 : substBound (substBound φ (fun _ ↦ (&1 : L.Term (Empty ⊕ Fin 2)))) ![t₁, t₂] =
      substLast φ t₂ := by
    rw [substBound_substBound, substLast_def]
    congr 1
  rw [substBound_imp, substBound_imp, hsub0, hsub1] at h
  have heq' : substBound ((&0 : L.Term (Empty ⊕ Fin 2)) =' &1) ![t₁, t₂] = (t₁ =' t₂) := by
    rw [substBound_bdEqual]
    simp [Term.subst]
  rw [heq', baseSupports_imp] at h
  exact (baseSupports_imp B _ _).mp (h B Set.Subset.rfl heqt) B Set.Subset.rfl hφ

/-- Symmetry of equality in a base supporting equality. -/
theorem SupportsEquality.symm {L : Language.{u, v}} {B : AtomicBase L}
    (heq : SupportsEquality B) {t₁ t₂ : ClosedTerm L}
    (h : BaseSupports B (t₁ =' t₂)) : BaseSupports B (t₂ =' t₁) := by
  let φ : L.BoundedFormula Empty 1 :=
    (&0 =' (t₁.relabel (Sum.map id (Fin.elim0 : Fin 0 → Fin 1))))
  have hsub : ∀ s : ClosedTerm L, substLast φ s = (s =' t₁) := by
    intro s
    rw [substLast_def, substBound_bdEqual]
    congr 1
    exact closedTerm_relabel_elim0 t₁ s
  have hφ1 : BaseSupports B (substLast φ t₁) := by
    rw [hsub t₁]; exact heq.refl t₁
  have hφ2 := heq.subst φ t₁ t₂ h hφ1
  rwa [hsub t₂] at hφ2

/-- Transitivity of equality in a base supporting equality. -/
theorem SupportsEquality.trans {L : Language.{u, v}} {B : AtomicBase L}
    (heq : SupportsEquality B) {t₁ t₂ t₃ : ClosedTerm L}
    (h₁ : BaseSupports B (t₁ =' t₂)) (h₂ : BaseSupports B (t₂ =' t₃)) :
    BaseSupports B (t₁ =' t₃) := by
  let φ : L.BoundedFormula Empty 1 :=
    ((t₁.relabel (Sum.map id (Fin.elim0 : Fin 0 → Fin 1))) =' &0)
  have hsub : ∀ s : ClosedTerm L, substLast φ s = (t₁ =' s) := by
    intro s
    rw [substLast_def, substBound_bdEqual]
    congr 1
    exact closedTerm_relabel_elim0 t₁ s
  have hφ2 : BaseSupports B (substLast φ t₂) := by rw [hsub t₂]; exact h₁
  have hφ3 := heq.subst φ t₂ t₃ h₂ hφ2
  rwa [hsub t₃] at hφ3

private lemma supportsEquality_congr_fun {L : Language.{u, v}} {B : AtomicBase L}
    (heq : SupportsEquality B) {n : ℕ} (f : L.Functions n)
    (ts₁ ts₂ : Fin n → ClosedTerm L)
    (hts : ∀ i : Fin n, BaseSupports B (ts₁ i =' ts₂ i)) :
    BaseSupports B (Term.func f ts₁ =' Term.func f ts₂) := by
  have hstep : ∀ m : ℕ, m ≤ n →
      BaseSupports B
        (Term.func f ts₁ =' Term.func f (fun i : Fin n ↦ if i.1 < m then ts₂ i else ts₁ i)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte]
      exact heq.refl _
    | succ m ih =>
      have hm_lt : m < n := hm
      have ih' := ih (Nat.le_of_lt hm_lt)
      let mix : Fin n → ClosedTerm L := fun i ↦ if i.1 < m then ts₂ i else ts₁ i
      let φ : L.BoundedFormula Empty 1 :=
        (Term.func f (fun i ↦ (ts₁ i).relabel (Sum.map id Fin.elim0))) ='
        (Term.func f (fun i ↦
          if i.1 = m then &0 else (mix i).relabel (Sum.map id Fin.elim0)))
      have hφ_eval : ∀ (u : ClosedTerm L),
          substLast φ u =
            (Term.func f ts₁ ='
              Term.func f (fun i : Fin n ↦ if i.1 = m then u else mix i)) := by
        intro u
        rw [substLast_def, substBound_bdEqual]
        rw [Term.subst, Term.subst]
        congr 1
        · congr 1; funext i; exact closedTerm_relabel_elim0 (ts₁ i) u
        · congr 1; funext i
          split_ifs with him
          · rfl
          · exact closedTerm_relabel_elim0 (mix i) u
      have heq_m1 : (fun i : Fin n ↦ if i.1 < m + 1 then ts₂ i else ts₁ i) =
          (fun i : Fin n ↦ if i.1 = m then ts₂ ⟨m, hm_lt⟩ else mix i) := by
        funext i
        by_cases him : i.1 = m
        · have hi : i = ⟨m, hm_lt⟩ := Fin.ext him
          subst hi
          simp [mix]
        · have hilt : (i.1 < m + 1) ↔ (i.1 < m) := by omega
          simp [him, hilt, mix]
      have heq_m0 : mix = (fun i : Fin n ↦ if i.1 = m then ts₁ ⟨m, hm_lt⟩ else mix i) := by
        funext i
        by_cases him : i.1 = m
        · have hi : i = ⟨m, hm_lt⟩ := Fin.ext him
          subst hi
          simp [mix]
        · simp [him]
      have hφ_m : BaseSupports B (substLast φ (ts₁ ⟨m, hm_lt⟩)) := by
        rw [hφ_eval, ← heq_m0]; exact ih'
      have hφ_succ := heq.subst φ (ts₁ ⟨m, hm_lt⟩) (ts₂ ⟨m, hm_lt⟩) (hts ⟨m, hm_lt⟩) hφ_m
      rwa [hφ_eval, ← heq_m1] at hφ_succ
  simpa using hstep n le_rfl

private lemma supportsEquality_congr_rel {L : Language.{u, v}} {B : AtomicBase L}
    (heq : SupportsEquality B) {n : ℕ} (R : L.Relations n)
    (ts₁ ts₂ : Fin n → ClosedTerm L)
    (hts : ∀ i : Fin n, BaseSupports B (ts₁ i =' ts₂ i))
    (hR : BaseSupports B (BoundedFormula.rel R ts₁)) :
    BaseSupports B (BoundedFormula.rel R ts₂) := by
  have hstep : ∀ m : ℕ, m ≤ n →
      BaseSupports B
        (BoundedFormula.rel R (fun i : Fin n ↦ if i.1 < m then ts₂ i else ts₁ i)) := by
    intro m hm
    induction m with
    | zero => simpa using hR
    | succ m ih =>
      have hm_lt : m < n := hm
      have ih' := ih (Nat.le_of_lt hm_lt)
      let mix : Fin n → ClosedTerm L := fun i ↦ if i.1 < m then ts₂ i else ts₁ i
      let φ : L.BoundedFormula Empty 1 :=
        BoundedFormula.rel R (fun i ↦
          if i.1 = m then &0 else (mix i).relabel (Sum.map id Fin.elim0))
      have hφ_eval : ∀ (u : ClosedTerm L),
          substLast φ u =
            BoundedFormula.rel R (fun i : Fin n ↦ if i.1 = m then u else mix i) := by
        intro u
        rw [substLast_def, substBound_rel]
        congr 1; funext i
        split_ifs with him
        · rfl
        · exact closedTerm_relabel_elim0 (mix i) u
      have heq_m1 : (fun i : Fin n ↦ if i.1 < m + 1 then ts₂ i else ts₁ i) =
          (fun i : Fin n ↦ if i.1 = m then ts₂ ⟨m, hm_lt⟩ else mix i) := by
        funext i
        by_cases him : i.1 = m
        · have hi : i = ⟨m, hm_lt⟩ := Fin.ext him
          subst hi
          simp [mix]
        · have hilt : (i.1 < m + 1) ↔ (i.1 < m) := by omega
          simp [him, hilt, mix]
      have heq_m0 : mix = (fun i : Fin n ↦ if i.1 = m then ts₁ ⟨m, hm_lt⟩ else mix i) := by
        funext i
        by_cases him : i.1 = m
        · have hi : i = ⟨m, hm_lt⟩ := Fin.ext him
          subst hi
          simp [mix]
        · simp [him]
      have hφ_m : BaseSupports B (substLast φ (ts₁ ⟨m, hm_lt⟩)) := by
        rw [hφ_eval, ← heq_m0]; exact ih'
      have hφ_succ := heq.subst φ (ts₁ ⟨m, hm_lt⟩) (ts₂ ⟨m, hm_lt⟩) (hts ⟨m, hm_lt⟩) hφ_m
      rwa [hφ_eval, ← heq_m1] at hφ_succ
  have hfin := hstep n le_rfl
  have hfun : (fun i : Fin n ↦ if i.1 < n then ts₂ i else ts₁ i) = ts₂ := by
    funext i; simp [i.2]
  rwa [hfun] at hfin

private lemma baseSupports_impOfFin_iff {L : Language.{u, v}} (B : AtomicBase L) :
    ∀ {n : ℕ} (φs : Fin n → L.Sentence) (ψ : L.Sentence),
      BaseSupports B (impOfFin φs ψ) ↔
        ∀ C : AtomicBase L, B ⊆ C → (∀ i : Fin n, BaseSupports C (φs i)) → BaseSupports C ψ
  | 0, _, ψ => by
    simp only [impOfFin_zero, IsEmpty.forall_iff, forall_true_left]
    exact ⟨fun h _ hBC ↦ h.mono hBC, fun h ↦ h B Set.Subset.rfl⟩
  | n + 1, φs, ψ => by
    rw [impOfFin_succ, baseSupports_imp]
    constructor
    · intro h C hBC hall
      have hrec := (baseSupports_impOfFin_iff C (fun i ↦ φs i.succ) ψ).mp (h C hBC (hall 0))
      exact hrec C Set.Subset.rfl (fun i ↦ hall i.succ)
    · intro h C hBC h0
      rw [baseSupports_impOfFin_iff]
      intro D hCD hs
      refine h D (hBC.trans hCD) (Fin.cases (h0.mono hCD) hs)

private lemma substBound_impOfFin {L : Language.{u, v}} {k n : ℕ}
    (φs : Fin n → L.BoundedFormula Empty k) (ψ : L.BoundedFormula Empty k)
    (σ : Fin k → ClosedTerm L) :
    substBound (impOfFin φs ψ) σ =
      impOfFin (fun i ↦ substBound (φs i) σ) (substBound ψ σ) := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [impOfFin_succ, substBound_imp, ih]

private lemma baseSupports_eqFunc_of_sentence {L : Language.{u, v}} {B : AtomicBase L}
    {n : ℕ} {f : L.Functions n} (hf : BaseSupports B (eqFuncSentence f))
    {k : ℕ} (ts₁ ts₂ : Fin n → L.Term (Empty ⊕ Fin k)) (σ : Fin k → ClosedTerm L) :
    BaseSupports B
      (substBound (impOfFin (fun i ↦ ts₁ i =' ts₂ i)
        (Term.func f ts₁ =' Term.func f ts₂)) σ) := by
  rw [substBound_impOfFin]
  let τ : Fin (n + n) → ClosedTerm L := fun i ↦
    if hlt : i.1 < n then (ts₁ ⟨i.1, hlt⟩).subst (Sum.elim (Term.var ∘ Sum.inl) σ)
    else (ts₂ ⟨i.1 - n, by omega⟩).subst (Sum.elim (Term.var ∘ Sum.inl) σ)
  have h := (baseSupports_alls_iff B _).mp hf τ
  rw [substBound_impOfFin] at h
  have hsimp : impOfFin
      (fun i : Fin n ↦
        substBound
          ((&⟨i.1, Nat.lt_add_right n i.2⟩ : L.Term (Empty ⊕ Fin (n + n))) ='
           &⟨n + i.1, Nat.add_lt_add_left i.2 n⟩) τ)
      (substBound (Term.func f (fun i : Fin n ↦ &⟨i.1, Nat.lt_add_right n i.2⟩) ='
        Term.func f (fun i : Fin n ↦ &⟨n + i.1, Nat.add_lt_add_left i.2 n⟩)) τ) =
      impOfFin
        (fun i : Fin n ↦ substBound (ts₁ i =' ts₂ i) σ)
        (substBound (Term.func f ts₁ =' Term.func f ts₂) σ) := by
    congr 1
    · funext i
      rw [substBound_bdEqual, substBound_bdEqual]
      simp [Term.subst, τ, i.2]
    · rw [substBound_bdEqual, substBound_bdEqual]
      simp only [Term.subst]
      congr 1 <;> congr 1 <;> funext i
      · simp [τ, i.2]
      · have hnot : ¬ (n + i.1 < n) := by omega
        simp [τ, hnot]
  rwa [hsimp] at h

private lemma baseSupports_eqRel_of_sentence {L : Language.{u, v}} {B : AtomicBase L}
    {n : ℕ} {R : L.Relations n} (hr : BaseSupports B (eqRelSentence R))
    {k : ℕ} (ts₁ ts₂ : Fin n → L.Term (Empty ⊕ Fin k)) (σ : Fin k → ClosedTerm L) :
    BaseSupports B
      (substBound (impOfFin (fun i ↦ ts₁ i =' ts₂ i)
        (BoundedFormula.rel R ts₁ ⟹ BoundedFormula.rel R ts₂)) σ) := by
  rw [substBound_impOfFin]
  let τ : Fin (n + n) → ClosedTerm L := fun i ↦
    if hlt : i.1 < n then (ts₁ ⟨i.1, hlt⟩).subst (Sum.elim (Term.var ∘ Sum.inl) σ)
    else (ts₂ ⟨i.1 - n, by omega⟩).subst (Sum.elim (Term.var ∘ Sum.inl) σ)
  have h := (baseSupports_alls_iff B _).mp hr τ
  rw [substBound_impOfFin] at h
  have hsimp : impOfFin
      (fun i : Fin n ↦
        substBound
          ((&⟨i.1, Nat.lt_add_right n i.2⟩ : L.Term (Empty ⊕ Fin (n + n))) ='
           &⟨n + i.1, Nat.add_lt_add_left i.2 n⟩) τ)
      (substBound
        (BoundedFormula.rel R (fun i : Fin n ↦ &⟨i.1, Nat.lt_add_right n i.2⟩) ⟹
          BoundedFormula.rel R (fun i : Fin n ↦ &⟨n + i.1, Nat.add_lt_add_left i.2 n⟩)) τ) =
      impOfFin
        (fun i : Fin n ↦ substBound (ts₁ i =' ts₂ i) σ)
        (substBound (BoundedFormula.rel R ts₁ ⟹ BoundedFormula.rel R ts₂) σ) := by
    congr 1
    · funext i
      rw [substBound_bdEqual, substBound_bdEqual]
      simp [Term.subst, τ, i.2]
    · simp only [substBound_imp, substBound_rel]
      congr 1 <;> congr 1 <;> funext i
      · simp [Term.subst, τ, i.2]
      · have hnot : ¬ (n + i.1 < n) := by omega
        simp [Term.subst, τ, hnot]
  rwa [hsimp] at h

private lemma isLogicalAxiom_baseSupports_of_props {L : Language.{u, v}}
    (hclosed : Nonempty (ClosedTerm L)) {B : AtomicBase L}
    (hrefl : BaseSupports B (eqReflSentence L))
    (hsymm : BaseSupports B (eqSymmSentence L))
    (htrans : BaseSupports B (eqTransSentence L))
    (hfunc : ∀ {n : ℕ} (f : L.Functions n), BaseSupports B (eqFuncSentence f))
    (hrel : ∀ {n : ℕ} (R : L.Relations n), BaseSupports B (eqRelSentence R))
    {k : ℕ} {φ : L.BoundedFormula Empty k} (hlog : IsLogicalAxiom φ)
    (σ : Fin k → ClosedTerm L) :
    BaseSupports B (substBound φ σ) := by
  cases hlog with
  | propK φ₁ φ₂ =>
    rw [substBound_imp, substBound_imp, baseSupports_imp]
    intro C _ h₁
    rw [baseSupports_imp]
    exact fun D hCD _ ↦ h₁.mono hCD
  | propS φ₁ φ₂ φ₃ =>
    rw [substBound_imp, substBound_imp, substBound_imp, substBound_imp, substBound_imp,
      baseSupports_imp]
    intro C _ h123
    rw [baseSupports_imp]
    intro D hCD h12
    rw [substBound_imp, baseSupports_imp]
    intro E hDE h1
    have h123' : BaseSupports E ((substBound φ₂ σ) ⟹ (substBound φ₃ σ)) :=
      (baseSupports_imp C _ _).mp h123 E (hCD.trans hDE) h1
    have h12' : BaseSupports E (substBound φ₂ σ) :=
      (baseSupports_imp D _ _).mp h12 E hDE h1
    exact (baseSupports_imp E _ _).mp h123' E Set.Subset.rfl h12'
  | propDN φ₁ =>
    rw [substBound_imp, baseSupports_imp]
    intro C _ hnn
    exact BaseSupports.dne hnn
  | allDist φ₁ φ₂ =>
    rw [substBound_imp, substBound_imp, substBound_all, substBound_all, substBound_all,
      baseSupports_imp]
    intro C _ hall
    rw [baseSupports_imp]
    intro D hCD h1
    rw [baseSupports_all]
    intro t
    rw [baseSupports_all] at hall h1
    have h12 := hall t
    rw [substLast_def, substBound_imp] at h12
    exact (baseSupports_imp C _ _).mp h12 D hCD (h1 t)
  | allVac φ₁ =>
    rw [substBound_imp, substBound_all, baseSupports_imp]
    intro C _ hφ
    rw [baseSupports_all]
    intro t
    rw [weakenLast_substBound_snoc]
    exact hφ
  | allNonempty φ₁ =>
    rw [substBound_imp, substBound_all, baseSupports_imp]
    intro C _ hall
    rw [baseSupports_all] at hall
    obtain ⟨t⟩ := hclosed
    have ht := hall t
    rwa [weakenLast_substBound_snoc] at ht
  | allInst φ₁ t =>
    rw [substBound_imp, substBound_all, baseSupports_imp]
    intro C _ hall
    rw [baseSupports_all] at hall
    rw [substLast_substBound]
    exact hall _
  | eqRefl t =>
    rw [substBound_bdEqual]
    have h := (baseSupports_alls_iff B _).mp hrefl ![t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)]
    simpa [substBound_equal, Term.bdEqual, Term.subst] using h
  | eqSymm t₁ t₂ =>
    rw [substBound_imp, substBound_bdEqual, substBound_bdEqual]
    have h := (baseSupports_alls_iff B _).mp hsymm
      ![t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ),
        t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)]
    rw [substBound_imp, substBound_bdEqual, substBound_bdEqual] at h
    simpa [Term.subst] using h
  | eqTrans t₁ t₂ t₃ =>
    rw [substBound_imp, substBound_imp, substBound_bdEqual, substBound_bdEqual, substBound_bdEqual]
    have h := (baseSupports_alls_iff B _).mp htrans
      ![t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ),
        t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ),
        t₃.subst (Sum.elim (Term.var ∘ Sum.inl) σ)]
    rw [substBound_imp, substBound_imp, substBound_bdEqual, substBound_bdEqual,
      substBound_bdEqual] at h
    simpa [Term.subst] using h
  | eqFunc f ts₁ ts₂ => exact baseSupports_eqFunc_of_sentence (hfunc f) ts₁ ts₂ σ
  | eqRel R ts₁ ts₂ => exact baseSupports_eqRel_of_sentence (hrel R) ts₁ ts₂ σ

/-- Any base supporting equality supports the closed symmetry sentence `∀ x y, x = y → y = x`. -/
@[simp]
theorem supportsEquality_eqSymmSentence {L : Language.{u, v}} {B : AtomicBase L}
    (heq : SupportsEquality B) : BaseSupports B (eqSymmSentence L) := by
  rw [eqSymmSentence, baseSupports_alls_iff]
  intro τ
  rw [substBound_imp, substBound_bdEqual, substBound_bdEqual, baseSupports_imp]
  exact fun C hBC h ↦ (heq.mono hBC).symm (by simpa [Term.subst] using h)

/-- Any base supporting equality supports the closed transitivity sentence
`∀ x y z, x = y → y = z → x = z`. -/
@[simp]
theorem supportsEquality_eqTransSentence {L : Language.{u, v}} {B : AtomicBase L}
    (heq : SupportsEquality B) : BaseSupports B (eqTransSentence L) := by
  rw [eqTransSentence, baseSupports_alls_iff]
  intro τ
  rw [substBound_imp, substBound_imp, substBound_bdEqual, substBound_bdEqual, substBound_bdEqual,
    baseSupports_imp]
  intro C hBC h₁
  rw [baseSupports_imp]
  intro D hCD h₂
  simpa [Term.subst] using
    (heq.mono (hBC.trans hCD)).trans
      (by simpa [Term.subst] using h₁.mono hCD)
      (by simpa [Term.subst] using h₂)

/-- Any base supporting equality supports the function congruence sentence `eqFuncSentence f`. -/
@[simp]
theorem supportsEquality_eqFuncSentence {L : Language.{u, v}} {B : AtomicBase L}
    (heq : SupportsEquality B) {n : ℕ} (f : L.Functions n) :
    BaseSupports B (eqFuncSentence f) := by
  rw [eqFuncSentence, baseSupports_alls_iff]
  intro τ
  rw [substBound_impOfFin, baseSupports_impOfFin_iff]
  intro C hBC hts
  rw [substBound_bdEqual]
  simp only [Term.subst]
  exact supportsEquality_congr_fun (heq.mono hBC) f _ _
    (fun i ↦ by simpa [substBound_bdEqual, Term.subst] using hts i)

/-- Any base supporting equality supports the relation congruence sentence `eqRelSentence R`. -/
@[simp]
theorem supportsEquality_eqRelSentence {L : Language.{u, v}} {B : AtomicBase L}
    (heq : SupportsEquality B) {n : ℕ} (R : L.Relations n) :
    BaseSupports B (eqRelSentence R) := by
  rw [eqRelSentence, baseSupports_alls_iff]
  intro τ
  rw [substBound_impOfFin, baseSupports_impOfFin_iff]
  intro C hBC hts
  rw [substBound_imp, substBound_rel, substBound_rel, baseSupports_imp]
  intro D hCD hR
  simpa [Term.subst] using supportsEquality_congr_rel (heq.mono (hBC.trans hCD)) R _ _
    (fun i ↦ by simpa [substBound_bdEqual, Term.subst] using (hts i).mono hCD)
    (by simpa [Term.subst] using hR)

/-- **Soundness of Hilbert provability w.r.t. Sandqvist support**: if `L` has a closed term and
`B` supports `T` and equality, then every bounded formula provable from `T` is supported by `B`
under every closed substitution. -/
theorem BaseSupports.of_hilbertProves {L : Language.{u, v}} (hclosed : Nonempty (ClosedTerm L))
    {T : L.Theory} {B : AtomicBase L} (heq : SupportsEquality B)
    (hT : ∀ σ ∈ T, BaseSupports B σ) {k : ℕ} {φ : L.BoundedFormula Empty k}
    (hp : HilbertProves T φ) (σ : Fin k → ClosedTerm L) :
    BaseSupports B (substBound φ σ) := by
  induction hp with
  | @ax τ hτ =>
    have hid : substBound τ (fun i : Fin 0 ↦ Term.var (.inr i)) = τ :=
      substBound_id τ
    simpa [Subsingleton.elim σ (fun i : Fin 0 ↦ Term.var (.inr i)), hid] using hT τ hτ
  | logicAx hlog =>
    exact isLogicalAxiom_baseSupports_of_props hclosed heq.1
      (supportsEquality_eqSymmSentence heq) (supportsEquality_eqTransSentence heq)
      (fun f ↦ supportsEquality_eqFuncSentence heq f)
      (fun R ↦ supportsEquality_eqRelSentence heq R) hlog σ
  | @mp _ φ₁ φ₂ _ _ ih₁ ih₂ =>
    have himp := ih₁ σ
    rw [substBound_imp, baseSupports_imp] at himp
    exact himp B Set.Subset.rfl (ih₂ σ)
  | gen _ ih =>
    rw [substBound_all, baseSupports_all]
    intro t
    rw [substBound_snoc_relabel']
    exact ih (Fin.snoc σ t)
  | weaken _ ih =>
    have h := ih (fun i ↦ σ (Fin.castSucc i))
    rwa [weakenLast_def, substBound_substBound]

/-- **Soundness transfer for consistency**: if `L` has a closed term and `B` supports `T` and
equality while refuting `⊥`, then `T` is syntactically consistent in the Hilbert calculus. -/
theorem not_hilbertProves_bot_of_baseSupports {L : Language.{u, v}}
    (hclosed : Nonempty (ClosedTerm L)) {T : L.Theory} {B : AtomicBase L}
    (heq : SupportsEquality B) (hT : ∀ σ ∈ T, BaseSupports B σ)
    (hbot : ¬ BaseSupports B (⊥ : L.Sentence)) :
    ¬ HilbertProves T (⊥ : L.Sentence) := by
  intro hp
  have h := BaseSupports.of_hilbertProves hclosed heq hT hp finZeroElim
  exact hbot h

/-- **Soundness of Hilbert provability w.r.t. Sandqvist consequence**: if `L` has a closed term and
`T` entails the equality axioms in Sandqvist's semantics, then `T ⊢ σ` implies `T ⊩ σ`. -/
theorem TheoryEntails.of_hilbertProves {L : Language.{u, v}}
    (hclosed : Nonempty (ClosedTerm L)) {T : L.Theory}
    (hrefl : TheoryEntails T (eqReflSentence L))
    (hsymm : TheoryEntails T (eqSymmSentence L))
    (htrans : TheoryEntails T (eqTransSentence L))
    (hfunc : ∀ {n : ℕ} (f : L.Functions n), TheoryEntails T (eqFuncSentence f))
    (hrel : ∀ {n : ℕ} (R : L.Relations n), TheoryEntails T (eqRelSentence R))
    {σ : L.Sentence} (hp : HilbertProves T σ) : TheoryEntails T σ := by
  classical
  have haux : ∀ {k : ℕ} {φ : L.BoundedFormula Empty k}, HilbertProves T φ →
      ∃ Δ : Finset L.Sentence, (Δ : L.Theory) ⊆ T ∧
        ∀ B : AtomicBase L, (∀ τ ∈ Δ, BaseSupports B τ) →
          ∀ σ' : Fin k → ClosedTerm L, BaseSupports B (substBound φ σ') := by
    intro k φ hp'
    induction hp' with
    | @ax τ hτ =>
      refine ⟨{τ}, by simpa using hτ, fun B hB σ' ↦ ?_⟩
      have hid : substBound τ (fun i : Fin 0 ↦ Term.var (.inr i)) = τ :=
        substBound_id τ
      simpa [Subsingleton.elim σ' (fun i : Fin 0 ↦ Term.var (.inr i)), hid] using
        hB τ (Finset.mem_singleton_self τ)
    | logicAx hlog =>
      cases hlog with
      | propK φ₁ φ₂ =>
        refine ⟨∅, by simp, fun B _ σ' ↦ ?_⟩
        rw [substBound_imp, substBound_imp, baseSupports_imp]
        intro C _ h₁
        rw [baseSupports_imp]
        exact fun D hCD _ ↦ h₁.mono hCD
      | propS φ₁ φ₂ φ₃ =>
        refine ⟨∅, by simp, fun B _ σ' ↦ ?_⟩
        rw [substBound_imp, substBound_imp, substBound_imp, substBound_imp, substBound_imp,
          baseSupports_imp]
        intro C _ h123
        rw [baseSupports_imp]
        intro D hCD h12
        rw [substBound_imp, baseSupports_imp]
        intro E hDE h1
        have h123' : BaseSupports E ((substBound φ₂ σ') ⟹ (substBound φ₃ σ')) :=
          (baseSupports_imp C _ _).mp h123 E (hCD.trans hDE) h1
        have h12' : BaseSupports E (substBound φ₂ σ') :=
          (baseSupports_imp D _ _).mp h12 E hDE h1
        exact (baseSupports_imp E _ _).mp h123' E Set.Subset.rfl h12'
      | propDN φ₁ =>
        refine ⟨∅, by simp, fun B _ σ' ↦ ?_⟩
        rw [substBound_imp, baseSupports_imp]
        intro C _ hnn
        exact BaseSupports.dne hnn
      | allDist φ₁ φ₂ =>
        refine ⟨∅, by simp, fun B _ σ' ↦ ?_⟩
        rw [substBound_imp, substBound_imp, substBound_all, substBound_all, substBound_all,
          baseSupports_imp]
        intro C _ hall
        rw [baseSupports_imp]
        intro D hCD h1
        rw [baseSupports_all]
        intro t
        rw [baseSupports_all] at hall h1
        have h12 := hall t
        rw [substLast_def, substBound_imp] at h12
        exact (baseSupports_imp C _ _).mp h12 D hCD (h1 t)
      | allVac φ₁ =>
        refine ⟨∅, by simp, fun B _ σ' ↦ ?_⟩
        rw [substBound_imp, substBound_all, baseSupports_imp]
        intro C _ hφ
        rw [baseSupports_all]
        intro t
        rw [weakenLast_substBound_snoc]
        exact hφ
      | allNonempty φ₁ =>
        refine ⟨∅, by simp, fun B _ σ' ↦ ?_⟩
        rw [substBound_imp, substBound_all, baseSupports_imp]
        intro C _ hall
        rw [baseSupports_all] at hall
        obtain ⟨t⟩ := hclosed
        have ht := hall t
        rwa [weakenLast_substBound_snoc] at ht
      | allInst φ₁ t =>
        refine ⟨∅, by simp, fun B _ σ' ↦ ?_⟩
        rw [substBound_imp, substBound_all, baseSupports_imp]
        intro C _ hall
        rw [baseSupports_all] at hall
        rw [substLast_substBound]
        exact hall _
      | eqRefl t =>
        obtain ⟨Δ, hΔ, hent⟩ := hrefl
        refine ⟨Δ, hΔ, fun B hB σ' ↦ ?_⟩
        have hr := (entailsFinset_iff.mp hent) B hB
        rw [substBound_bdEqual]
        have h := (baseSupports_alls_iff B _).mp hr ![t.subst (Sum.elim (Term.var ∘ Sum.inl) σ')]
        simpa [substBound_equal, Term.bdEqual, Term.subst] using h
      | eqSymm t₁ t₂ =>
        obtain ⟨Δ, hΔ, hent⟩ := hsymm
        refine ⟨Δ, hΔ, fun B hB σ' ↦ ?_⟩
        have hs := (entailsFinset_iff.mp hent) B hB
        rw [substBound_imp, substBound_bdEqual, substBound_bdEqual]
        have h := (baseSupports_alls_iff B _).mp hs
          ![t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ'),
            t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ')]
        rw [substBound_imp, substBound_bdEqual, substBound_bdEqual] at h
        simpa [Term.subst] using h
      | eqTrans t₁ t₂ t₃ =>
        obtain ⟨Δ, hΔ, hent⟩ := htrans
        refine ⟨Δ, hΔ, fun B hB σ' ↦ ?_⟩
        have ht := (entailsFinset_iff.mp hent) B hB
        rw [substBound_imp, substBound_imp, substBound_bdEqual, substBound_bdEqual,
          substBound_bdEqual]
        have h := (baseSupports_alls_iff B _).mp ht
          ![t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ'),
            t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ'),
            t₃.subst (Sum.elim (Term.var ∘ Sum.inl) σ')]
        rw [substBound_imp, substBound_imp, substBound_bdEqual, substBound_bdEqual,
          substBound_bdEqual] at h
        simpa [Term.subst] using h
      | eqFunc f ts₁ ts₂ =>
        obtain ⟨Δ, hΔ, hent⟩ := hfunc f
        refine ⟨Δ, hΔ, fun B hB σ' ↦ ?_⟩
        exact baseSupports_eqFunc_of_sentence ((entailsFinset_iff.mp hent) B hB) ts₁ ts₂ σ'
      | eqRel R ts₁ ts₂ =>
        obtain ⟨Δ, hΔ, hent⟩ := hrel R
        refine ⟨Δ, hΔ, fun B hB σ' ↦ ?_⟩
        exact baseSupports_eqRel_of_sentence ((entailsFinset_iff.mp hent) B hB) ts₁ ts₂ σ'
    | mp _ _ ih₁ ih₂ =>
      obtain ⟨Δ₁, hΔ₁, hs₁⟩ := ih₁
      obtain ⟨Δ₂, hΔ₂, hs₂⟩ := ih₂
      refine ⟨Δ₁ ∪ Δ₂, by simpa [Finset.coe_union] using Set.union_subset hΔ₁ hΔ₂, fun B hB σ' ↦ ?_⟩
      have h1 := hs₁ B (fun τ hτ ↦ hB τ (Finset.mem_union_left Δ₂ hτ)) σ'
      have h2 := hs₂ B (fun τ hτ ↦ hB τ (Finset.mem_union_right Δ₁ hτ)) σ'
      rw [substBound_imp, baseSupports_imp] at h1
      exact h1 B Set.Subset.rfl h2
    | gen _ ih =>
      obtain ⟨Δ, hΔ, hs⟩ := ih
      refine ⟨Δ, hΔ, fun B hB σ' ↦ ?_⟩
      rw [substBound_all, baseSupports_all]
      intro t
      rw [substBound_snoc_relabel']
      exact hs B hB (Fin.snoc σ' t)
    | weaken _ ih =>
      obtain ⟨Δ, hΔ, hs⟩ := ih
      refine ⟨Δ, hΔ, fun B hB σ' ↦ ?_⟩
      have h := hs B hB (fun i ↦ σ' (Fin.castSucc i))
      rwa [weakenLast_def, substBound_substBound]
  obtain ⟨Δ, hΔ, hs⟩ := haux hp
  refine ⟨Δ, hΔ, entailsFinset_iff.mpr fun B hB ↦ ?_⟩
  have h0 := hs B hB (fun i : Fin 0 ↦ Term.var (.inr i))
  rwa [substBound_id] at h0

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

private def natSuccLang : Language.{0, 0} where
  Functions
    | 0 => Unit
    | 1 => Unit
    | _ + 2 => Empty
  Relations _ := Empty

private noncomputable local instance instNatSuccLangStructureNat :
    natSuccLang.Structure ℕ where
  funMap {n} :=
    match n with
    | 0 => fun _ _ ↦ 0
    | 1 => fun _ xs ↦ xs 0 + 1
    | _ + 2 => fun f _ ↦ f.elim
  RelMap r _ := r.elim

private noncomputable def natZeroTerm : ClosedTerm natSuccLang :=
  Term.func (l := 0) () finZeroElim

private noncomputable def natSuccTerm (t : ClosedTerm natSuccLang) : ClosedTerm natSuccLang :=
  Term.func (l := 1) () ![t]

private noncomputable def natNumTerm : ℕ → ClosedTerm natSuccLang
  | 0 => natZeroTerm
  | n + 1 => natSuccTerm (natNumTerm n)

private lemma natNumTerm_realize (n : ℕ) (v : Empty ⊕ Fin 0 → ℕ) :
    (natNumTerm n).realize v = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natNumTerm, natSuccTerm, Term.realize, Structure.funMap, ih,
      Matrix.cons_val_zero]

private lemma natSuccLang_isTermGenerated : IsTermGenerated natSuccLang ℕ :=
  fun n ↦ ⟨natNumTerm n, natNumTerm_realize n _⟩

private lemma natSuccLang_exists_not_models :
    ∃ a : ClosedAtom natSuccLang, ¬ (ℕ ⊨ a.toSentence) := by
  refine ⟨.equal (natNumTerm 0) (natNumTerm 1), fun h ↦ ?_⟩
  change (natNumTerm 0).realize _ = (natNumTerm 1).realize _ at h
  rw [natNumTerm_realize 0, natNumTerm_realize 1] at h
  exact Nat.zero_ne_one h

private lemma models_eqSubstSentence {L : Language.{u, v}} {M : Type*} [L.Structure M]
    (φ : L.BoundedFormula Empty 1) : M ⊨ eqSubstSentence φ := by
  rw [eqSubstSentence, Sentence.Realize, BoundedFormula.realize_alls]
  intro xs
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, PaperLib.FirstOrder.BoundedFormula.realize_substBound]
  intro heq hφ
  have hfun : (fun _ : Fin 1 ↦ xs 0) = (fun _ : Fin 1 ↦ xs 1) := by
    funext _
    exact heq
  rwa [← hfun]

private lemma supportsEquality_saturatedBase_natSuccLang :
    SupportsEquality (saturatedBase natSuccLang ℕ) := by
  have hiff := baseSupports_saturatedBase_iff natSuccLang_isTermGenerated
    natSuccLang_exists_not_models
  refine ⟨(hiff (eqReflSentence natSuccLang)).mpr ?_,
    fun φ ↦ (hiff (eqSubstSentence φ)).mpr ?_⟩
  · rw [eqReflSentence, Sentence.Realize, BoundedFormula.realize_alls]
    intro xs
    exact (IsLogicalAxiom.eqRefl (&0 : natSuccLang.Term (Empty ⊕ Fin 1))).realize xs
  · exact models_eqSubstSentence φ

private def natSuccEqTheory : natSuccLang.Theory :=
  {eqReflSentence natSuccLang, eqSymmSentence natSuccLang, eqTransSentence natSuccLang,
    eqFuncSentence (n := 0) (), eqFuncSentence (n := 1) ()}

example :
    ¬ Subsingleton ℕ ∧
      Nonempty (ClosedTerm natSuccLang) ∧
      SupportsEquality (saturatedBase natSuccLang ℕ) ∧
      ¬ BaseSupports (saturatedBase natSuccLang ℕ) (⊥ : natSuccLang.Sentence) ∧
      (∀ σ ∈ ({∀' ((&0 : natSuccLang.Term (Empty ⊕ Fin 1)) =' &0)} : natSuccLang.Theory),
        BaseSupports (saturatedBase natSuccLang ℕ) σ) ∧
      BaseSupports (saturatedBase natSuccLang ℕ)
        (substBound (natSuccTerm natZeroTerm =' natSuccTerm natZeroTerm) finZeroElim) ∧
      ¬ HilbertProves
        ({∀' ((&0 : natSuccLang.Term (Empty ⊕ Fin 1)) =' &0)} : natSuccLang.Theory)
        (⊥ : natSuccLang.Sentence) := by
  let B : AtomicBase natSuccLang := saturatedBase natSuccLang ℕ
  let T : natSuccLang.Theory := {∀' ((&0 : natSuccLang.Term (Empty ⊕ Fin 1)) =' &0)}
  have hnonSub : ¬ Subsingleton ℕ := fun _ ↦ Nat.zero_ne_one (Subsingleton.elim 0 1)
  have hclosed : Nonempty (ClosedTerm natSuccLang) := ⟨natZeroTerm⟩
  have heq : SupportsEquality B := supportsEquality_saturatedBase_natSuccLang
  have hbot : ¬ BaseSupports B (⊥ : natSuccLang.Sentence) :=
    not_baseSupports_bot_saturatedBase natSuccLang_exists_not_models
  have hT : ∀ σ ∈ T, BaseSupports B σ := by
    intro σ hσ
    rw [Set.mem_singleton_iff.mp hσ]
    exact supportsEquality_eqReflSentence heq
  have hp : HilbertProves T (natSuccTerm natZeroTerm =' natSuccTerm natZeroTerm) := by
    have hax : HilbertProves T (∀' ((&0 : natSuccLang.Term (Empty ⊕ Fin 1)) =' &0)) :=
      .ax (Set.mem_singleton _)
    have hinst := HilbertProves.all_inst (natSuccTerm natZeroTerm) hax
    simpa [substLast_def, substBound_bdEqual, Term.subst, Fin.snoc] using hinst
  exact ⟨hnonSub, hclosed, heq, hbot, hT,
    BaseSupports.of_hilbertProves hclosed heq hT hp finZeroElim,
    not_hilbertProves_bot_of_baseSupports hclosed heq hT hbot⟩

example :
    ¬ Subsingleton ℕ ∧
      Nonempty (ClosedTerm natSuccLang) ∧
      (∀ σ ∈ natSuccEqTheory, BaseSupports (saturatedBase natSuccLang ℕ) σ) ∧
      TheoryEntails natSuccEqTheory (natSuccTerm natZeroTerm =' natSuccTerm natZeroTerm) ∧
      ¬ TheoryEntails natSuccEqTheory (⊥ : natSuccLang.Sentence) ∧
      ¬ HilbertProves natSuccEqTheory (⊥ : natSuccLang.Sentence) := by
  let B : AtomicBase natSuccLang := saturatedBase natSuccLang ℕ
  have hnonSub : ¬ Subsingleton ℕ := fun _ ↦ Nat.zero_ne_one (Subsingleton.elim 0 1)
  have hclosed : Nonempty (ClosedTerm natSuccLang) := ⟨natZeroTerm⟩
  have heq : SupportsEquality B := supportsEquality_saturatedBase_natSuccLang
  have hbot : ¬ BaseSupports B (⊥ : natSuccLang.Sentence) :=
    not_baseSupports_bot_saturatedBase natSuccLang_exists_not_models
  have hB : ∀ σ ∈ natSuccEqTheory, BaseSupports B σ := by
    intro σ hσ
    simp only [natSuccEqTheory, Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl
    · exact supportsEquality_eqReflSentence heq
    · exact supportsEquality_eqSymmSentence heq
    · exact supportsEquality_eqTransSentence heq
    · exact supportsEquality_eqFuncSentence heq (n := 0) ()
    · exact supportsEquality_eqFuncSentence heq (n := 1) ()
  have hrefl : TheoryEntails natSuccEqTheory (eqReflSentence natSuccLang) :=
    TheoryEntails.mem (by simp only [natSuccEqTheory, Set.mem_insert_iff, true_or])
  have hsymm : TheoryEntails natSuccEqTheory (eqSymmSentence natSuccLang) :=
    TheoryEntails.mem (by simp only [natSuccEqTheory, Set.mem_insert_iff, true_or, or_true])
  have htrans : TheoryEntails natSuccEqTheory (eqTransSentence natSuccLang) :=
    TheoryEntails.mem (by simp only [natSuccEqTheory, Set.mem_insert_iff, true_or, or_true])
  have hfunc : ∀ {n : ℕ} (f : natSuccLang.Functions n),
      TheoryEntails natSuccEqTheory (eqFuncSentence f) := by
    intro n f
    match n, f with
    | 0, () =>
      exact TheoryEntails.mem
        (by simp only [natSuccEqTheory, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
          or_true])
    | 1, () =>
      exact TheoryEntails.mem
        (by simp only [natSuccEqTheory, Set.mem_insert_iff, Set.mem_singleton_iff, or_true])
    | _ + 2, f => exact f.elim
  have hrel : ∀ {n : ℕ} (R : natSuccLang.Relations n),
      TheoryEntails natSuccEqTheory (eqRelSentence R) :=
    fun {_} R ↦ R.elim
  have hp : HilbertProves natSuccEqTheory
      (natSuccTerm natZeroTerm =' natSuccTerm natZeroTerm) := by
    have hax : HilbertProves natSuccEqTheory
        (∀' ((&0 : natSuccLang.Term (Empty ⊕ Fin 1)) =' &0)) :=
      .ax (Or.inl rfl)
    have hrefl0 : HilbertProves natSuccEqTheory (natZeroTerm =' natZeroTerm) := by
      have hinst := HilbertProves.all_inst natZeroTerm hax
      simpa [substLast_def, substBound_bdEqual, Term.subst, Fin.snoc] using hinst
    have hfn := HilbertProves.logicAx (T := natSuccEqTheory)
      (.eqFunc (n := 1) () ![natZeroTerm] ![natZeroTerm])
    rw [impOfFin_succ, impOfFin_zero] at hfn
    exact .mp hfn hrefl0
  have hent : TheoryEntails natSuccEqTheory
      (natSuccTerm natZeroTerm =' natSuccTerm natZeroTerm) :=
    TheoryEntails.of_hilbertProves hclosed hrefl hsymm htrans hfunc hrel hp
  have hnotBot : ¬ TheoryEntails natSuccEqTheory (⊥ : natSuccLang.Sentence) :=
    TheoryEntails.not_bot_of_baseSupports hB hbot
  have hcons : ¬ HilbertProves natSuccEqTheory (⊥ : natSuccLang.Sentence) :=
    fun hbotP ↦ hnotBot
      (TheoryEntails.of_hilbertProves hclosed hrefl hsymm htrans hfunc hrel hbotP)
  exact ⟨hnonSub, hclosed, hB, hent, hnotBot, hcons⟩

end NonVacuity

end PaperLib.BaseExtension.Sandqvist
