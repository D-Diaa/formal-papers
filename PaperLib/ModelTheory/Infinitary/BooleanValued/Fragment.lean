module

public import PaperLib.ModelTheory.Infinitary.BooleanValued.Syntax
public import Mathlib.SetTheory.Ordinal.Basic

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.SetTheory.Ordinal.Family

/-!
# Symbol Occurrences, Negation Push-In, Well-Founded Rank, Fragments, and TauCeti Bridge

This module extends `PaperLib.ModelTheory.Infinitary.BooleanValued.Syntax` with:

- **Symbol occurrence tracking and subsignature descent** (`InfFormula.relsIn`,
  `InfFormula.constsIn`, `InfFormula.freeVarsIn`, `InfFormula.extraConstsIn`,
  `InfFormula.HasFiniteExtraConsts`, `InfFormula.abstractExtraConsts`,
  `InfFormula.exists_mapHom_withConstantsInl_eq`, `InfFormula.exists_mapHom_withRelSome_eq`).
- **Moving negation inside ($\phi\neg$) and well-founded negation-normal rank**
  (`InfFormula.moveNegInside`, `InfFormula.structRank`, `InfFormula.outerNegs`,
  `InfFormula.negRank`, `InfFormula.negRank_wf`, `InfFormula.negRank_moveNegInside_lt`,
  `InfFormula.sentence_neg_induction`).
- **Fragments of $\mathrm{L}_{\infty\omega}$** (`InfFormula.Fragment`,
  `InfFormula.Fragment.full`, `InfFormula.FragmentClosure`, `InfFormula.Fragment.generated`).
- **Bridge from TauCeti's `FirstOrder.Language.BoundedFormulaInf`**
  (`InfFormula.ofFirstOrderTerm`, `InfFormula.ofBoundedFormulaInf`).
- **Concrete separating witnesses** on `natBinRelSig`.

## Main declarations

- `InfinitaryLogic.InfFormula.relsIn`, `InfinitaryLogic.InfFormula.constsIn`,
  `InfinitaryLogic.InfFormula.freeVarsIn`, `InfinitaryLogic.InfFormula.extraConstsIn`,
  `InfinitaryLogic.InfFormula.HasFiniteExtraConsts`,
  `InfinitaryLogic.InfFormula.abstractExtraConsts`,
  `InfinitaryLogic.InfFormula.exists_mapHom_withConstantsInl_eq`,
  `InfinitaryLogic.InfFormula.exists_mapHom_withRelSome_eq`
- `InfinitaryLogic.InfFormula.moveNegInside`, `InfinitaryLogic.InfFormula.structRank`,
  `InfinitaryLogic.InfFormula.outerNegs`, `InfinitaryLogic.InfFormula.negRank`,
  `InfinitaryLogic.InfFormula.negRank_wf`, `InfinitaryLogic.InfFormula.negRank_moveNegInside_lt`,
  `InfinitaryLogic.InfFormula.sentence_neg_induction`
- `InfinitaryLogic.InfFormula.Fragment`, `InfinitaryLogic.InfFormula.Fragment.full`,
  `InfinitaryLogic.InfFormula.FragmentClosure`, `InfinitaryLogic.InfFormula.Fragment.generated`
- `InfinitaryLogic.InfFormula.ofFirstOrderTerm`, `InfinitaryLogic.InfFormula.ofBoundedFormulaInf`
-/

@[expose] public section

universe u

open scoped Cardinal

namespace InfinitaryLogic

namespace InfFormula

variable {L L' : RelSignature.{u}}

/-! ### Symbol occurrences, finite extra constants, and subsignature descent -/

/-- The set of relation symbols occurring in a formula. -/
def relsIn : ∀ {V : Type u}, InfFormula L V → Set L.Rel
  | _, .equal _ _ => ∅
  | _, .rel R _ => {R}
  | _, .neg φ => relsIn φ
  | _, .conj _ φs => ⋃ i, relsIn (φs i)
  | _, .disj _ φs => ⋃ i, relsIn (φs i)
  | _, .all _ φ => relsIn φ
  | _, .ex _ φ => relsIn φ

/-- The set of constant symbols occurring in a formula. -/
def constsIn : ∀ {V : Type u}, InfFormula L V → Set L.Const
  | _, .equal t₁ t₂ => t₁.constsIn ∪ t₂.constsIn
  | _, .rel _ ts => ⋃ a, (ts a).constsIn
  | _, .neg φ => constsIn φ
  | _, .conj _ φs => ⋃ i, constsIn (φs i)
  | _, .disj _ φs => ⋃ i, constsIn (φs i)
  | _, .all _ φ => constsIn φ
  | _, .ex _ φ => constsIn φ

/-- The set of free variables occurring in a formula. -/
def freeVarsIn : ∀ {V : Type u}, InfFormula L V → Set V
  | _, .equal t₁ t₂ => t₁.varsIn ∪ t₂.varsIn
  | _, .rel _ ts => ⋃ a, (ts a).varsIn
  | _, .neg φ => freeVarsIn φ
  | _, .conj _ φs => ⋃ i, freeVarsIn (φs i)
  | _, .disj _ φs => ⋃ i, freeVarsIn (φs i)
  | _, .all _ φ => Sum.inl ⁻¹' freeVarsIn φ
  | _, .ex _ φ => Sum.inl ⁻¹' freeVarsIn φ

@[simp, grind =] theorem relsIn_equal {V : Type u} (t₁ t₂ : InfTerm L V) :
    (InfFormula.equal t₁ t₂).relsIn = ∅ := rfl

@[simp, grind =] theorem relsIn_rel {V : Type u} (R : L.Rel) (ts : L.arity R → InfTerm L V) :
    (InfFormula.rel R ts).relsIn = {R} := rfl

@[simp, grind =] theorem relsIn_neg {V : Type u} (φ : InfFormula L V) :
    φ.neg.relsIn = φ.relsIn := rfl

@[simp, grind =] theorem relsIn_conj {V : Type u} (I : Type u) (φs : I → InfFormula L V) :
    (InfFormula.conj I φs).relsIn = ⋃ i, (φs i).relsIn := rfl

@[simp, grind =] theorem relsIn_disj {V : Type u} (I : Type u) (φs : I → InfFormula L V) :
    (InfFormula.disj I φs).relsIn = ⋃ i, (φs i).relsIn := rfl

@[simp, grind =] theorem relsIn_all {V : Type u} (B : Type u) (φ : InfFormula L (V ⊕ B)) :
    (InfFormula.all B φ).relsIn = φ.relsIn := rfl

@[simp, grind =] theorem relsIn_ex {V : Type u} (B : Type u) (φ : InfFormula L (V ⊕ B)) :
    (InfFormula.ex B φ).relsIn = φ.relsIn := rfl

@[simp, grind =] theorem constsIn_equal {V : Type u} (t₁ t₂ : InfTerm L V) :
    (InfFormula.equal t₁ t₂).constsIn = t₁.constsIn ∪ t₂.constsIn := rfl

@[simp, grind =] theorem constsIn_rel {V : Type u} (R : L.Rel) (ts : L.arity R → InfTerm L V) :
    (InfFormula.rel R ts).constsIn = ⋃ a, (ts a).constsIn := rfl

@[simp, grind =] theorem constsIn_neg {V : Type u} (φ : InfFormula L V) :
    φ.neg.constsIn = φ.constsIn := rfl

@[simp, grind =] theorem constsIn_conj {V : Type u} (I : Type u) (φs : I → InfFormula L V) :
    (InfFormula.conj I φs).constsIn = ⋃ i, (φs i).constsIn := rfl

@[simp, grind =] theorem constsIn_disj {V : Type u} (I : Type u) (φs : I → InfFormula L V) :
    (InfFormula.disj I φs).constsIn = ⋃ i, (φs i).constsIn := rfl

@[simp, grind =] theorem constsIn_all {V : Type u} (B : Type u) (φ : InfFormula L (V ⊕ B)) :
    (InfFormula.all B φ).constsIn = φ.constsIn := rfl

@[simp, grind =] theorem constsIn_ex {V : Type u} (B : Type u) (φ : InfFormula L (V ⊕ B)) :
    (InfFormula.ex B φ).constsIn = φ.constsIn := rfl

@[simp]
theorem relsIn_subst {V W : Type u} (σ : V → InfTerm L W) (φ : InfFormula L V) :
    (φ.subst σ).relsIn = φ.relsIn := by
  induction φ generalizing W with
  | equal _ _ => rfl
  | rel _ _ => rfl
  | neg _ ih => exact ih σ
  | conj _ _ ih => simp [ih]
  | disj _ _ ih => simp [ih]
  | all _ _ ih => exact ih (liftSubst σ)
  | ex _ _ ih => exact ih (liftSubst σ)

@[simp]
theorem relsIn_mapHom (h : L.Hom L') {V : Type u} (φ : InfFormula L V) :
    (φ.mapHom h).relsIn = h.onRel '' φ.relsIn := by
  induction φ with
  | equal _ _ => simp
  | rel _ _ => simp
  | neg _ ih => exact ih
  | conj _ _ ih => simp [ih, Set.image_iUnion]
  | disj _ _ ih => simp [ih, Set.image_iUnion]
  | all _ _ ih => exact ih
  | ex _ _ ih => exact ih

@[simp]
theorem constsIn_mapHom (h : L.Hom L') {V : Type u} (φ : InfFormula L V) :
    (φ.mapHom h).constsIn = h.onConst '' φ.constsIn := by
  induction φ with
  | equal t₁ t₂ => simp [Set.image_union]
  | rel R ts =>
    simp only [mapHom_rel, constsIn_rel, InfTerm.constsIn_mapHom, Set.image_iUnion]
    ext c
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨(h.arityEquiv R).symm a, ha⟩,
      fun ⟨a, ha⟩ ↦ ⟨h.arityEquiv R a, by simpa using ha⟩⟩
  | neg _ ih => exact ih
  | conj _ _ ih => simp [ih, Set.image_iUnion]
  | disj _ _ ih => simp [ih, Set.image_iUnion]
  | all _ _ ih => exact ih
  | ex _ _ ih => exact ih

theorem constsIn_subst_subset {V W : Type u} (σ : V → InfTerm L W) (φ : InfFormula L V) :
    (φ.subst σ).constsIn ⊆ φ.constsIn ∪ ⋃ v : V, (σ v).constsIn := by
  induction φ generalizing W with
  | equal t₁ t₂ =>
    intro c hc
    simp only [subst_equal, constsIn_equal, Set.mem_union] at hc ⊢
    rcases hc with h₁ | h₂
    · rcases InfTerm.constsIn_subst_subset σ t₁ h₁ with ht | hv
      · exact Or.inl (Or.inl ht)
      · simp only [Set.mem_iUnion] at hv ⊢
        obtain ⟨v, _, hcv⟩ := hv
        exact Or.inr ⟨v, hcv⟩
    · rcases InfTerm.constsIn_subst_subset σ t₂ h₂ with ht | hv
      · exact Or.inl (Or.inr ht)
      · simp only [Set.mem_iUnion] at hv ⊢
        obtain ⟨v, _, hcv⟩ := hv
        exact Or.inr ⟨v, hcv⟩
  | rel R ts =>
    intro c hc
    simp only [subst_rel, constsIn_rel, Set.mem_iUnion, Set.mem_union] at hc ⊢
    obtain ⟨a, ha⟩ := hc
    rcases InfTerm.constsIn_subst_subset σ (ts a) ha with ht | hv
    · exact Or.inl ⟨a, ht⟩
    · simp only [Set.mem_iUnion] at hv
      obtain ⟨v, _, hcv⟩ := hv
      exact Or.inr ⟨v, hcv⟩
  | neg _ ih => exact ih σ
  | conj _ _ ih =>
    intro c hc
    simp only [subst_conj, constsIn_conj, Set.mem_iUnion, Set.mem_union] at hc ⊢
    obtain ⟨i, hi⟩ := hc
    rcases ih i σ hi with hφ | hv
    · exact Or.inl ⟨i, hφ⟩
    · exact Or.inr (Set.mem_iUnion.mp hv)
  | disj _ _ ih =>
    intro c hc
    simp only [subst_disj, constsIn_disj, Set.mem_iUnion, Set.mem_union] at hc ⊢
    obtain ⟨i, hi⟩ := hc
    rcases ih i σ hi with hφ | hv
    · exact Or.inl ⟨i, hφ⟩
    · exact Or.inr (Set.mem_iUnion.mp hv)
  | all B φ ih =>
    intro c hc
    rcases ih (liftSubst σ) hc with hφ | hv
    · exact Or.inl hφ
    · simp only [Set.mem_iUnion] at hv
      obtain ⟨x, hx⟩ := hv
      cases x with
      | inl v =>
        simp only [liftSubst_inl, InfTerm.constsIn_mapVar] at hx
        exact Or.inr (Set.mem_iUnion.mpr ⟨v, hx⟩)
      | inr b => simp at hx
  | ex B φ ih =>
    intro c hc
    rcases ih (liftSubst σ) hc with hφ | hv
    · exact Or.inl hφ
    · simp only [Set.mem_iUnion] at hv
      obtain ⟨x, hx⟩ := hv
      cases x with
      | inl v =>
        simp only [liftSubst_inl, InfTerm.constsIn_mapVar] at hx
        exact Or.inr (Set.mem_iUnion.mpr ⟨v, hx⟩)
      | inr b => simp at hx

theorem constsIn_subset_subst {V W : Type u} (σ : V → InfTerm L W) (φ : InfFormula L V) :
    φ.constsIn ⊆ (φ.subst σ).constsIn := by
  induction φ generalizing W with
  | equal t₁ t₂ =>
    intro c hc
    rcases hc with hc₁ | hc₂
    · exact Or.inl (by cases t₁ with | var _ => exact hc₁.elim | const _ => exact hc₁)
    · exact Or.inr (by cases t₂ with | var _ => exact hc₂.elim | const _ => exact hc₂)
  | rel R ts =>
    intro c hc
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hc
    refine Set.mem_iUnion.mpr ⟨a, ?_⟩
    cases hts : ts a with
    | var _ => rw [hts] at ha; exact ha.elim
    | const d =>
      rw [hts] at ha
      change c ∈ (InfTerm.subst σ (ts a)).constsIn
      rw [hts]
      exact ha
  | neg _ ih => exact ih σ
  | conj _ _ ih =>
    intro c hc
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hc
    exact Set.mem_iUnion.mpr ⟨i, ih i σ hi⟩
  | disj _ _ ih =>
    intro c hc
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hc
    exact Set.mem_iUnion.mpr ⟨i, ih i σ hi⟩
  | all _ _ ih => exact ih (liftSubst σ)
  | ex _ _ ih => exact ih (liftSubst σ)

@[simp]
theorem isInL_subst_iff {κ lam : Cardinal.{u}} {V W : Type u} (σ : V → InfTerm L W)
    (φ : InfFormula L V) : (φ.subst σ).IsInL κ lam ↔ φ.IsInL κ lam := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.subst σ⟩
  induction φ generalizing W with
  | equal _ _ => trivial
  | rel _ _ => trivial
  | neg _ ih => exact ih σ h
  | conj _ _ ih => exact ⟨h.1, fun i ↦ ih i σ (h.2 i)⟩
  | disj _ _ ih => exact ⟨h.1, fun i ↦ ih i σ (h.2 i)⟩
  | all _ _ ih => exact ⟨h.1, ih (liftSubst σ) h.2⟩
  | ex _ _ ih => exact ⟨h.1, ih (liftSubst σ) h.2⟩

@[simp]
theorem isInLInfOmega_subst_iff {V W : Type u} (σ : V → InfTerm L W) (φ : InfFormula L V) :
    (φ.subst σ).IsInLInfOmega ↔ φ.IsInLInfOmega := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.subst σ⟩
  induction φ generalizing W with
  | equal _ _ => trivial
  | rel _ _ => trivial
  | neg _ ih => exact ih σ h
  | conj _ _ ih => exact fun i ↦ ih i σ (h i)
  | disj _ _ ih => exact fun i ↦ ih i σ (h i)
  | all _ _ ih => exact ⟨h.1, ih (liftSubst σ) h.2⟩
  | ex _ _ ih => exact ⟨h.1, ih (liftSubst σ) h.2⟩

theorem mapHom_mapConst_eq_self {V : Type u} (f : L.Const → L.Const)
    (φ : InfFormula L V) (h : ∀ c ∈ φ.constsIn, f c = c) :
    φ.mapHom (RelSignature.Hom.mapConst f) = φ := by
  have ht : ∀ {W : Type u} (t : InfTerm L W), (∀ c ∈ t.constsIn, f c = c) →
      t.mapHom (RelSignature.Hom.mapConst f) = t := by
    intro W t ht
    cases t with
    | var _ => rfl
    | const c => exact congrArg InfTerm.const (ht c (Set.mem_singleton c))
  induction φ with
  | equal t₁ t₂ =>
    simp only [mapHom_equal]
    congr 1
    · exact ht t₁ (fun c hc ↦ h c (Or.inl hc))
    · exact ht t₂ (fun c hc ↦ h c (Or.inr hc))
  | rel R ts =>
    simp only [mapHom_rel, RelSignature.Hom.mapConst_onRel, RelSignature.Hom.mapConst_arityEquiv,
      Equiv.refl_symm]
    congr 1; funext a
    exact ht (ts a) (fun c hc ↦ h c (Set.mem_iUnion.mpr ⟨a, hc⟩))
  | neg _ ih => simp only [mapHom_neg, ih h]
  | conj _ _ ih =>
    simp only [mapHom_conj]
    congr 1; funext i
    exact ih i (fun c hc ↦ h c (Set.mem_iUnion.mpr ⟨i, hc⟩))
  | disj _ _ ih =>
    simp only [mapHom_disj]
    congr 1; funext i
    exact ih i (fun c hc ↦ h c (Set.mem_iUnion.mpr ⟨i, hc⟩))
  | all _ _ ih => simp only [mapHom_all, ih h]
  | ex _ _ ih => simp only [mapHom_ex, ih h]

/-- The set of fresh constants from `C` occurring in a formula over `L.withConstants C`. -/
def extraConstsIn {C V : Type u} (φ : InfFormula (L.withConstants C) V) : Set C :=
  Sum.inr ⁻¹' φ.constsIn

theorem extraConstsIn_def {C V : Type u} (φ : InfFormula (L.withConstants C) V) :
    φ.extraConstsIn = Sum.inr ⁻¹' φ.constsIn := rfl

@[simp, grind =]
theorem mem_extraConstsIn_iff {C V : Type u} {φ : InfFormula (L.withConstants C) V} {c : C} :
    c ∈ φ.extraConstsIn ↔ Sum.inr c ∈ φ.constsIn := Iff.rfl

/-- A formula over `L(C)` has **finitely many extra constants** if only finitely many symbols
from `C` occur in it. -/
def HasFiniteExtraConsts {C V : Type u} (φ : InfFormula (L.withConstants C) V) : Prop :=
  φ.extraConstsIn.Finite

theorem hasFiniteExtraConsts_def {C V : Type u} (φ : InfFormula (L.withConstants C) V) :
    φ.HasFiniteExtraConsts = φ.extraConstsIn.Finite := rfl

/-- Any formula lifted from `L` into `L(C)` has no extra constants from `C`. -/
@[simp]
theorem extraConstsIn_mapHom_withConstantsInl {C V : Type u} (φ : InfFormula L V) :
    (φ.mapHom (RelSignature.Hom.withConstantsInl L C)).extraConstsIn = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_
  rw [mem_extraConstsIn_iff, constsIn_mapHom] at hc
  obtain ⟨d, _, hd⟩ := hc
  exact Sum.inl_ne_inr hd

theorem hasFiniteExtraConsts_mapHom_withConstantsInl {C V : Type u} (φ : InfFormula L V) :
    (φ.mapHom (RelSignature.Hom.withConstantsInl L C)).HasFiniteExtraConsts := by
  rw [hasFiniteExtraConsts_def, extraConstsIn_mapHom_withConstantsInl]
  exact Set.finite_empty

/-- Reassociate `(V ⊕ B) ⊕ C` to `(V ⊕ C) ⊕ B`. -/
def reindexAbstract {C V B : Type u} : (V ⊕ B) ⊕ C → (V ⊕ C) ⊕ B
  | Sum.inl (Sum.inl v) => Sum.inl (Sum.inl v)
  | Sum.inl (Sum.inr b) => Sum.inr b
  | Sum.inr c => Sum.inl (Sum.inr c)

@[simp, grind =] theorem reindexAbstract_inl_inl {C V B : Type u} (v : V) :
    (reindexAbstract (C := C) (V := V) (B := B)) (Sum.inl (Sum.inl v)) = Sum.inl (Sum.inl v) :=
  rfl

@[simp, grind =] theorem reindexAbstract_inl_inr {C V B : Type u} (b : B) :
    (reindexAbstract (C := C) (V := V) (B := B)) (Sum.inl (Sum.inr b)) = Sum.inr b :=
  rfl

@[simp, grind =] theorem reindexAbstract_inr {C V B : Type u} (c : C) :
    (reindexAbstract (C := C) (V := V) (B := B)) (Sum.inr c) = Sum.inl (Sum.inr c) :=
  rfl

/-- Abstract all extra constants from `C` in a formula over `L(C)` into free variables `V ⊕ C`. -/
def abstractExtraConsts {C : Type u} :
    ∀ {V : Type u}, InfFormula (L.withConstants C) V → InfFormula L (V ⊕ C)
  | _, .equal t₁ t₂ => .equal t₁.abstractExtraConsts t₂.abstractExtraConsts
  | _, .rel R ts => .rel R (fun a ↦ (ts a).abstractExtraConsts)
  | _, .neg φ => (abstractExtraConsts φ).neg
  | _, .conj I φs => .conj I (fun i ↦ abstractExtraConsts (φs i))
  | _, .disj I φs => .disj I (fun i ↦ abstractExtraConsts (φs i))
  | _, .all B φ => .all B ((abstractExtraConsts φ).mapVar reindexAbstract)
  | _, .ex B φ => .ex B ((abstractExtraConsts φ).mapVar reindexAbstract)

@[simp, grind =] theorem abstractExtraConsts_equal {C V : Type u}
    (t₁ t₂ : InfTerm (L.withConstants C) V) :
    (InfFormula.equal t₁ t₂).abstractExtraConsts =
      .equal t₁.abstractExtraConsts t₂.abstractExtraConsts := rfl

@[simp, grind =] theorem abstractExtraConsts_rel {C V : Type u} (R : (L.withConstants C).Rel)
    (ts : (L.withConstants C).arity R → InfTerm (L.withConstants C) V) :
    (InfFormula.rel R ts).abstractExtraConsts =
      .rel (L := L) R (fun a ↦ (ts a).abstractExtraConsts) := rfl

@[simp, grind =] theorem abstractExtraConsts_neg {C V : Type u}
    (φ : InfFormula (L.withConstants C) V) :
    φ.neg.abstractExtraConsts = φ.abstractExtraConsts.neg := rfl

@[simp, grind =] theorem abstractExtraConsts_conj {C V I : Type u}
    (φs : I → InfFormula (L.withConstants C) V) :
    (InfFormula.conj I φs).abstractExtraConsts =
      .conj I (fun i ↦ (φs i).abstractExtraConsts) := rfl

@[simp, grind =] theorem abstractExtraConsts_disj {C V I : Type u}
    (φs : I → InfFormula (L.withConstants C) V) :
    (InfFormula.disj I φs).abstractExtraConsts =
      .disj I (fun i ↦ (φs i).abstractExtraConsts) := rfl

@[simp, grind =] theorem abstractExtraConsts_all {C V B : Type u}
    (φ : InfFormula (L.withConstants C) (V ⊕ B)) :
    (InfFormula.all B φ).abstractExtraConsts =
      .all B (φ.abstractExtraConsts.mapVar reindexAbstract) := rfl

@[simp, grind =] theorem abstractExtraConsts_ex {C V B : Type u}
    (φ : InfFormula (L.withConstants C) (V ⊕ B)) :
    (InfFormula.ex B φ).abstractExtraConsts =
      .ex B (φ.abstractExtraConsts.mapVar reindexAbstract) := rfl

/-- If a term over `L(C)` uses no constants from `C`, it comes from a term over `L`. -/
theorem exists_mapHom_withConstantsInl_term {C V : Type u} (t : InfTerm (L.withConstants C) V)
    (ht : Sum.inr ⁻¹' t.constsIn = ∅) :
    ∃ t₀ : InfTerm L V, t₀.mapHom (RelSignature.Hom.withConstantsInl L C) = t := by
  cases t with
  | var v => exact ⟨.var v, rfl⟩
  | const x =>
    cases x with
    | inl d => exact ⟨.const d, rfl⟩
    | inr c =>
      have hc : c ∈ Sum.inr ⁻¹'
          (InfTerm.const (Sum.inr c) : InfTerm (L.withConstants C) V).constsIn :=
        Set.mem_singleton _
      rw [ht] at hc
      exact hc.elim

/-- Subsignature descent for `withConstants`: any formula over `L(C)` in which no constant of `C`
occurs is the image under `withConstantsInl` of a formula over `L`. -/
theorem exists_mapHom_withConstantsInl_eq {C V : Type u}
    (φ : InfFormula (L.withConstants C) V) (hφ : φ.extraConstsIn = ∅) :
    ∃ φ₀ : InfFormula L V,
      φ₀.mapHom (RelSignature.Hom.withConstantsInl L C) = φ ∧
      (∀ κ lam, φ.IsInL κ lam → φ₀.IsInL κ lam) ∧
      (φ.IsInLInfOmega → φ₀.IsInLInfOmega) := by
  induction φ with
  | equal t₁ t₂ =>
    have h₁ : Sum.inr ⁻¹' t₁.constsIn = ∅ := Set.eq_empty_of_subset_empty
      (hφ ▸ fun c hc ↦ Or.inl hc)
    have h₂ : Sum.inr ⁻¹' t₂.constsIn = ∅ := Set.eq_empty_of_subset_empty
      (hφ ▸ fun c hc ↦ Or.inr hc)
    obtain ⟨u₁, rfl⟩ := exists_mapHom_withConstantsInl_term t₁ h₁
    obtain ⟨u₂, rfl⟩ := exists_mapHom_withConstantsInl_term t₂ h₂
    exact ⟨.equal u₁ u₂, rfl, fun _ _ _ ↦ trivial, fun _ ↦ trivial⟩
  | rel R ts =>
    let R₀ : L.Rel := R
    have hts : ∀ a : L.arity R₀, ∃ u : InfTerm L _,
        u.mapHom (RelSignature.Hom.withConstantsInl L C) = ts a := fun a ↦
      exists_mapHom_withConstantsInl_term (ts a) (Set.eq_empty_of_subset_empty
        (hφ ▸ fun c hc ↦ Set.mem_iUnion.mpr ⟨a, hc⟩))
    choose us hus using hts
    refine ⟨.rel R₀ us, ?_, fun _ _ _ ↦ trivial, fun _ ↦ trivial⟩
    rw [mapHom_rel]
    congr 1
    funext a
    exact hus a
  | neg φ ih =>
    obtain ⟨φ₀, hmap, hL, hω⟩ := ih hφ
    exact ⟨φ₀.neg, by simp [hmap], fun κ lam h ↦ hL κ lam h, fun h ↦ hω h⟩
  | conj I φs ih =>
    have hi : ∀ i, (φs i).extraConstsIn = ∅ := fun i ↦ Set.eq_empty_of_subset_empty
      (hφ ▸ fun c hc ↦ Set.mem_iUnion.mpr ⟨i, hc⟩)
    choose ψs hmap hL hω using fun i ↦ ih i (hi i)
    refine ⟨.conj I ψs, ?_, fun κ lam h ↦ ⟨h.1, fun i ↦ hL i κ lam (h.2 i)⟩,
      fun h i ↦ hω i (h i)⟩
    simp [hmap]
  | disj I φs ih =>
    have hi : ∀ i, (φs i).extraConstsIn = ∅ := fun i ↦ Set.eq_empty_of_subset_empty
      (hφ ▸ fun c hc ↦ Set.mem_iUnion.mpr ⟨i, hc⟩)
    choose ψs hmap hL hω using fun i ↦ ih i (hi i)
    refine ⟨.disj I ψs, ?_, fun κ lam h ↦ ⟨h.1, fun i ↦ hL i κ lam (h.2 i)⟩,
      fun h i ↦ hω i (h i)⟩
    simp [hmap]
  | all B φ ih =>
    obtain ⟨φ₀, hmap, hL, hω⟩ := ih hφ
    exact ⟨.all B φ₀, by simp [hmap], fun κ lam h ↦ ⟨h.1, hL κ lam h.2⟩,
      fun h ↦ ⟨h.1, hω h.2⟩⟩
  | ex B φ ih =>
    obtain ⟨φ₀, hmap, hL, hω⟩ := ih hφ
    exact ⟨.ex B φ₀, by simp [hmap], fun κ lam h ↦ ⟨h.1, hL κ lam h.2⟩,
      fun h ↦ ⟨h.1, hω h.2⟩⟩

/-- Cast a term over `L.withRel A` back to `L` (both share the exact same `Const` type). -/
def castTermOfWithRel {A V : Type u} : InfTerm (L.withRel A) V → InfTerm L V
  | .var v => .var v
  | .const c => .const c

@[simp]
theorem mapHom_withRelSome_castTermOfWithRel {A V : Type u} (t : InfTerm (L.withRel A) V) :
    (castTermOfWithRel t).mapHom (RelSignature.Hom.withRelSome L A) = t := by
  cases t <;> rfl

/-- Subsignature descent for `withRel`: any formula over `L.withRel A` in which `none` does not
occur is the image under `withRelSome` of a formula over `L`. -/
theorem exists_mapHom_withRelSome_eq {A V : Type u}
    (φ : InfFormula (L.withRel A) V) (hφ : none ∉ φ.relsIn) :
    ∃ φ₀ : InfFormula L V,
      φ₀.mapHom (RelSignature.Hom.withRelSome L A) = φ ∧
      (∀ κ lam, φ.IsInL κ lam → φ₀.IsInL κ lam) ∧
      (φ.IsInLInfOmega → φ₀.IsInLInfOmega) := by
  induction φ with
  | equal t₁ t₂ =>
    exact ⟨.equal (castTermOfWithRel t₁) (castTermOfWithRel t₂), by simp,
      fun _ _ _ ↦ trivial, fun _ ↦ trivial⟩
  | rel R ts =>
    cases R with
    | none => exact False.elim (hφ (Set.mem_singleton none))
    | some R₀ =>
      refine ⟨.rel R₀ (fun a ↦ castTermOfWithRel (ts a)), ?_, fun _ _ _ ↦ trivial, fun _ ↦ trivial⟩
      rw [mapHom_rel]
      congr 1
      funext a
      exact mapHom_withRelSome_castTermOfWithRel (ts a)
  | neg φ ih =>
    obtain ⟨φ₀, hmap, hL, hω⟩ := ih hφ
    exact ⟨φ₀.neg, by simp [hmap], fun κ lam h ↦ hL κ lam h, fun h ↦ hω h⟩
  | conj I φs ih =>
    have hi : ∀ i, none ∉ (φs i).relsIn := fun i h ↦ hφ (Set.mem_iUnion.mpr ⟨i, h⟩)
    choose ψs hmap hL hω using fun i ↦ ih i (hi i)
    exact ⟨.conj I ψs, by simp [hmap], fun κ lam h ↦ ⟨h.1, fun i ↦ hL i κ lam (h.2 i)⟩,
      fun h i ↦ hω i (h i)⟩
  | disj I φs ih =>
    have hi : ∀ i, none ∉ (φs i).relsIn := fun i h ↦ hφ (Set.mem_iUnion.mpr ⟨i, h⟩)
    choose ψs hmap hL hω using fun i ↦ ih i (hi i)
    exact ⟨.disj I ψs, by simp [hmap], fun κ lam h ↦ ⟨h.1, fun i ↦ hL i κ lam (h.2 i)⟩,
      fun h i ↦ hω i (h i)⟩
  | all B φ ih =>
    obtain ⟨φ₀, hmap, hL, hω⟩ := ih hφ
    exact ⟨.all B φ₀, by simp [hmap], fun κ lam h ↦ ⟨h.1, hL κ lam h.2⟩,
      fun h ↦ ⟨h.1, hω h.2⟩⟩
  | ex B φ ih =>
    obtain ⟨φ₀, hmap, hL, hω⟩ := ih hφ
    exact ⟨.ex B φ₀, by simp [hmap], fun κ lam h ↦ ⟨h.1, hL κ lam h.2⟩,
      fun h ↦ ⟨h.1, hω h.2⟩⟩

/-! ### Moving negation inside ($\phi\neg$) and well-founded negation-normal rank -/

/-- Moving a negation one step inside a formula ($\phi\neg$): leaves atomic formulas negated,
cancels double negation, dualizes `conj`/`disj`, and dualizes `all`/`ex`. -/
def moveNegInside {V : Type u} : InfFormula L V → InfFormula L V
  | .equal t₁ t₂ => InfFormula.neg (.equal t₁ t₂)
  | .rel R ts => InfFormula.neg (.rel R ts)
  | .neg φ => φ
  | .conj I φs => .disj I (fun i ↦ (φs i).neg)
  | .disj I φs => .conj I (fun i ↦ (φs i).neg)
  | .all B φ => .ex B φ.neg
  | .ex B φ => .all B φ.neg

@[simp, grind =] theorem moveNegInside_equal {V : Type u} (t₁ t₂ : InfTerm L V) :
    (InfFormula.equal t₁ t₂).moveNegInside = InfFormula.neg (.equal t₁ t₂) := rfl

@[simp, grind =] theorem moveNegInside_rel {V : Type u} (R : L.Rel)
    (ts : L.arity R → InfTerm L V) :
    (InfFormula.rel R ts).moveNegInside = InfFormula.neg (.rel R ts) := rfl

@[simp, grind =] theorem moveNegInside_neg {V : Type u} (φ : InfFormula L V) :
    φ.neg.moveNegInside = φ := rfl

@[simp, grind =] theorem moveNegInside_conj {V : Type u} (I : Type u) (φs : I → InfFormula L V) :
    (InfFormula.conj I φs).moveNegInside = .disj I (fun i ↦ (φs i).neg) := rfl

@[simp, grind =] theorem moveNegInside_disj {V : Type u} (I : Type u) (φs : I → InfFormula L V) :
    (InfFormula.disj I φs).moveNegInside = .conj I (fun i ↦ (φs i).neg) := rfl

@[simp, grind =] theorem moveNegInside_all {V : Type u} (B : Type u) (φ : InfFormula L (V ⊕ B)) :
    (InfFormula.all B φ).moveNegInside = .ex B φ.neg := rfl

@[simp, grind =] theorem moveNegInside_ex {V : Type u} (B : Type u) (φ : InfFormula L (V ⊕ B)) :
    (InfFormula.ex B φ).moveNegInside = .all B φ.neg := rfl

theorem moveNegInside_subst {V W : Type u} (σ : V → InfTerm L W) (φ : InfFormula L V) :
    (φ.moveNegInside).subst σ = (φ.subst σ).moveNegInside := by
  cases φ <;> rfl

theorem moveNegInside_mapHom (h : L.Hom L') {V : Type u} (φ : InfFormula L V) :
    (φ.moveNegInside).mapHom h = (φ.mapHom h).moveNegInside := by
  cases φ <;> rfl

@[simp]
theorem relsIn_moveNegInside {V : Type u} (φ : InfFormula L V) :
    φ.moveNegInside.relsIn = φ.relsIn := by
  cases φ <;> rfl

@[simp]
theorem constsIn_moveNegInside {V : Type u} (φ : InfFormula L V) :
    φ.moveNegInside.constsIn = φ.constsIn := by
  cases φ <;> rfl

@[simp]
theorem extraConstsIn_moveNegInside {C V : Type u} (φ : InfFormula (L.withConstants C) V) :
    φ.moveNegInside.extraConstsIn = φ.extraConstsIn := by
  cases φ <;> rfl

theorem IsInL.moveNegInside {κ lam : Cardinal.{u}} {V : Type u} {φ : InfFormula L V}
    (h : φ.IsInL κ lam) : φ.moveNegInside.IsInL κ lam := by
  cases φ <;> exact h

theorem IsInLInfOmega.moveNegInside {V : Type u} {φ : InfFormula L V}
    (h : φ.IsInLInfOmega) : φ.moveNegInside.IsInLInfOmega := by
  cases φ <;> exact h

/-- Structural ordinal rank of a formula ignoring all negation constructors. -/
noncomputable def structRank : ∀ {V : Type u}, InfFormula L V → Ordinal.{u}
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .neg φ => structRank φ
  | _, .conj I φs => ⨆ i : I, Order.succ (structRank (φs i))
  | _, .disj I φs => ⨆ i : I, Order.succ (structRank (φs i))
  | _, .all _ φ => Order.succ (structRank φ)
  | _, .ex _ φ => Order.succ (structRank φ)

/-- Number of leading negation constructors at the root of a formula. -/
def outerNegs : ∀ {V : Type u}, InfFormula L V → ℕ
  | _, .neg φ => outerNegs φ + 1
  | _, _ => 0

@[simp, grind =] theorem structRank_equal {V : Type u} (t₁ t₂ : InfTerm L V) :
    (InfFormula.equal t₁ t₂).structRank = 0 := rfl

@[simp, grind =] theorem structRank_rel {V : Type u} (R : L.Rel) (ts : L.arity R → InfTerm L V) :
    (InfFormula.rel R ts).structRank = 0 := rfl

@[simp, grind =] theorem structRank_neg {V : Type u} (φ : InfFormula L V) :
    φ.neg.structRank = φ.structRank := rfl

@[simp, grind =] theorem structRank_conj {V : Type u} (I : Type u) (φs : I → InfFormula L V) :
    (InfFormula.conj I φs).structRank = ⨆ i : I, Order.succ (φs i).structRank := rfl

@[simp, grind =] theorem structRank_disj {V : Type u} (I : Type u) (φs : I → InfFormula L V) :
    (InfFormula.disj I φs).structRank = ⨆ i : I, Order.succ (φs i).structRank := rfl

@[simp, grind =] theorem structRank_all {V : Type u} (B : Type u) (φ : InfFormula L (V ⊕ B)) :
    (InfFormula.all B φ).structRank = Order.succ φ.structRank := rfl

@[simp, grind =] theorem structRank_ex {V : Type u} (B : Type u) (φ : InfFormula L (V ⊕ B)) :
    (InfFormula.ex B φ).structRank = Order.succ φ.structRank := rfl

@[simp, grind =] theorem outerNegs_neg {V : Type u} (φ : InfFormula L V) :
    φ.neg.outerNegs = φ.outerNegs + 1 := rfl

/-- Substitution preserves `structRank`. -/
@[simp]
theorem structRank_subst {V W : Type u} (σ : V → InfTerm L W) (φ : InfFormula L V) :
    (φ.subst σ).structRank = φ.structRank := by
  induction φ generalizing W with
  | equal _ _ => rfl
  | rel _ _ => rfl
  | neg _ ih => exact ih σ
  | conj _ _ ih => simp [ih]
  | disj _ _ ih => simp [ih]
  | all _ _ ih => simp [ih]
  | ex _ _ ih => simp [ih]

/-- Moving negation inside preserves `structRank`. -/
@[simp]
theorem structRank_moveNegInside {V : Type u} (φ : InfFormula L V) :
    φ.moveNegInside.structRank = φ.structRank := by
  cases φ <;> rfl

/-- Each conjunct has strictly smaller `structRank` than the conjunction. -/
theorem structRank_lt_conj {V : Type u} (I : Type u) (φs : I → InfFormula L V) (i : I) :
    (φs i).structRank < (InfFormula.conj I φs).structRank :=
  Order.succ_le_iff.mp (Ordinal.le_iSup (fun j ↦ Order.succ (φs j).structRank) i)

/-- Each disjunct has strictly smaller `structRank` than the disjunction. -/
theorem structRank_lt_disj {V : Type u} (I : Type u) (φs : I → InfFormula L V) (i : I) :
    (φs i).structRank < (InfFormula.disj I φs).structRank :=
  Order.succ_le_iff.mp (Ordinal.le_iSup (fun j ↦ Order.succ (φs j).structRank) i)

/-- The lexicographic measure `(structRank φ, outerNegs φ)` used for well-founded induction
compatible with `moveNegInside` and substitution. -/
noncomputable def negRank {V : Type u} (φ : InfFormula L V) : Ordinal.{u} × ℕ :=
  (φ.structRank, φ.outerNegs)

/-- The strict lexicographic relation on `Ordinal × ℕ` is well-founded. -/
theorem negRank_wf : WellFounded (Prod.Lex (· < ·) (· < ·) :
    Ordinal.{u} × ℕ → Ordinal.{u} × ℕ → Prop) :=
  WellFounded.prod_lex wellFounded_lt wellFounded_lt

/-- For every non-atomic formula `φ`, `φ.moveNegInside` has strictly smaller `negRank` than
`φ.neg`. -/
theorem negRank_moveNegInside_lt {V : Type u} {φ : InfFormula L V} (h : ¬ φ.IsAtomic) :
    Prod.Lex (· < ·) (· < ·) φ.moveNegInside.negRank φ.neg.negRank := by
  cases φ with
  | equal _ _ => exact False.elim (h trivial)
  | rel _ _ => exact False.elim (h trivial)
  | neg ψ =>
    refine Prod.Lex.right _ ?_
    simp [outerNegs]
  | conj I φs =>
    refine Prod.Lex.right _ ?_
    simp [moveNegInside, outerNegs]
  | disj I φs =>
    refine Prod.Lex.right _ ?_
    simp [moveNegInside, outerNegs]
  | all B ψ =>
    refine Prod.Lex.right _ ?_
    simp [moveNegInside, outerNegs]
  | ex B ψ =>
    refine Prod.Lex.right _ ?_
    simp [moveNegInside, outerNegs]

/-- Instantiating a universal formula strictly decreases `negRank`. -/
theorem negRank_inst_lt_all {V B : Type u} (φ : InfFormula L (V ⊕ B)) (ts : B → InfTerm L V) :
    Prod.Lex (· < ·) (· < ·) (φ.inst ts).negRank (InfFormula.all B φ).negRank := by
  refine Prod.Lex.left _ _ ?_
  simp [inst_def]

/-- Instantiating an existential formula strictly decreases `negRank`. -/
theorem negRank_inst_lt_ex {V B : Type u} (φ : InfFormula L (V ⊕ B)) (ts : B → InfTerm L V) :
    Prod.Lex (· < ·) (· < ·) (φ.inst ts).negRank (InfFormula.ex B φ).negRank := by
  refine Prod.Lex.left _ _ ?_
  simp [inst_def]

/-- Well-founded induction on sentences using `negRank` (handles `moveNegInside` on non-atomic
negations and arbitrary constant instantiations of quantifiers). -/
theorem sentence_neg_induction {P : InfSentence L → Prop}
    (h : ∀ φ : InfSentence L,
      (∀ ψ : InfSentence L, Prod.Lex (· < ·) (· < ·) ψ.negRank φ.negRank → P ψ) → P φ)
    (φ : InfSentence L) : P φ :=
  (InvImage.wf negRank negRank_wf).induction φ h

/-! ### Fragments of $\mathrm{L}_{\infty\omega}$ -/

/-- A **fragment** of $\mathrm{L}_{\infty\omega}$: a set of
formulas closed under subformulas (components), finite Boolean connectives, single-variable
quantification, moving negation inside, and term substitution. -/
structure Fragment (L : RelSignature.{u}) where
  /-- Predicate picking out formulas in the fragment for each free-variable type `V`. -/
  mem : ∀ {V : Type u}, InfFormula L V → Prop
  /-- Every formula in the fragment belongs to $\mathrm{L}_{\infty\omega}$. -/
  isInLInfOmega : ∀ {V : Type u} {φ : InfFormula L V}, mem φ → φ.IsInLInfOmega
  /-- Closed under negation. -/
  neg_mem : ∀ {V : Type u} {φ : InfFormula L V}, mem φ → mem φ.neg
  /-- Closed under binary conjunction. -/
  and_mem : ∀ {V : Type u} {φ ψ : InfFormula L V}, mem φ → mem ψ → mem (φ.and ψ)
  /-- Closed under binary disjunction. -/
  or_mem : ∀ {V : Type u} {φ ψ : InfFormula L V}, mem φ → mem ψ → mem (φ.or ψ)
  /-- Closed under single-variable universal quantification. -/
  allOne_mem : ∀ {V : Type u} {φ : InfFormula L (V ⊕ PUnit.{u + 1})}, mem φ → mem φ.allOne
  /-- Closed under single-variable existential quantification. -/
  exOne_mem : ∀ {V : Type u} {φ : InfFormula L (V ⊕ PUnit.{u + 1})}, mem φ → mem φ.exOne
  /-- Closed under moving negation inside. -/
  moveNegInside_mem : ∀ {V : Type u} {φ : InfFormula L V}, mem φ → mem φ.moveNegInside
  /-- Closed under arbitrary term substitution. -/
  subst_mem : ∀ {V W : Type u} (σ : V → InfTerm L W) {φ : InfFormula L V},
    mem φ → mem (φ.subst σ)
  /-- Closed under components of negations. -/
  of_neg_mem : ∀ {V : Type u} {φ : InfFormula L V}, mem φ.neg → mem φ
  /-- Closed under components of conjunctions. -/
  of_conj_mem : ∀ {V I : Type u} {φs : I → InfFormula L V},
    mem (.conj I φs) → ∀ i, mem (φs i)
  /-- Closed under components of disjunctions. -/
  of_disj_mem : ∀ {V I : Type u} {φs : I → InfFormula L V},
    mem (.disj I φs) → ∀ i, mem (φs i)
  /-- Closed under bodies of universal quantifications. -/
  of_all_mem : ∀ {V B : Type u} {φ : InfFormula L (V ⊕ B)}, mem (.all B φ) → mem φ
  /-- Closed under bodies of existential quantifications. -/
  of_ex_mem : ∀ {V B : Type u} {φ : InfFormula L (V ⊕ B)}, mem (.ex B φ) → mem φ
  /-- Contains all equality atoms. -/
  equal_mem : ∀ {V : Type u} (t₁ t₂ : InfTerm L V), mem (.equal t₁ t₂)

/-- The full $\mathrm{L}_{\infty\omega}$ fragment containing every $\mathrm{L}_{\infty\omega}$
formula. -/
def Fragment.full (L : RelSignature.{u}) : Fragment L where
  mem φ := φ.IsInLInfOmega
  isInLInfOmega h := h
  neg_mem h := h
  and_mem h₁ h₂ := h₁.and h₂
  or_mem h₁ h₂ := h₁.or h₂
  allOne_mem h := ⟨inferInstance, h⟩
  exOne_mem h := ⟨inferInstance, h⟩
  moveNegInside_mem h := h.moveNegInside
  subst_mem := fun σ _ h ↦ h.subst σ
  of_neg_mem h := h
  of_conj_mem h := h
  of_disj_mem h := h
  of_all_mem h := h.2
  of_ex_mem h := h.2
  equal_mem _ _ := trivial

/-- Inductive closure defining the smallest fragment containing a family `G` of
$\mathrm{L}_{\infty\omega}$-formulas. -/
inductive FragmentClosure (L : RelSignature.{u})
    (G : ∀ {V : Type u}, InfFormula L V → Prop) : ∀ {V : Type u}, InfFormula L V → Prop
  | of_gen {V : Type u} {φ : InfFormula L V} : G φ → FragmentClosure L G φ
  | equal {V : Type u} (t₁ t₂ : InfTerm L V) : FragmentClosure L G (.equal t₁ t₂)
  | neg {V : Type u} {φ : InfFormula L V} : FragmentClosure L G φ → FragmentClosure L G φ.neg
  | and {V : Type u} {φ ψ : InfFormula L V} :
      FragmentClosure L G φ → FragmentClosure L G ψ → FragmentClosure L G (φ.and ψ)
  | or {V : Type u} {φ ψ : InfFormula L V} :
      FragmentClosure L G φ → FragmentClosure L G ψ → FragmentClosure L G (φ.or ψ)
  | allOne {V : Type u} {φ : InfFormula L (V ⊕ PUnit.{u + 1})} :
      FragmentClosure L G φ → FragmentClosure L G φ.allOne
  | exOne {V : Type u} {φ : InfFormula L (V ⊕ PUnit.{u + 1})} :
      FragmentClosure L G φ → FragmentClosure L G φ.exOne
  | moveNegInside {V : Type u} {φ : InfFormula L V} :
      FragmentClosure L G φ → FragmentClosure L G φ.moveNegInside
  | subst {V W : Type u} (σ : V → InfTerm L W) {φ : InfFormula L V} :
      FragmentClosure L G φ → FragmentClosure L G (φ.subst σ)
  | of_neg {V : Type u} {φ : InfFormula L V} : FragmentClosure L G φ.neg → FragmentClosure L G φ
  | of_conj {V I : Type u} {φs : I → InfFormula L V} :
      FragmentClosure L G (.conj I φs) → ∀ i, FragmentClosure L G (φs i)
  | of_disj {V I : Type u} {φs : I → InfFormula L V} :
      FragmentClosure L G (.disj I φs) → ∀ i, FragmentClosure L G (φs i)
  | of_all {V B : Type u} {φ : InfFormula L (V ⊕ B)} :
      FragmentClosure L G (.all B φ) → FragmentClosure L G φ
  | of_ex {V B : Type u} {φ : InfFormula L (V ⊕ B)} :
      FragmentClosure L G (.ex B φ) → FragmentClosure L G φ

/-- Every formula in `FragmentClosure L G` belongs to $\mathrm{L}_{\infty\omega}$ whenever all
generators in `G` do. -/
theorem FragmentClosure.isInLInfOmega {G : ∀ {V : Type u}, InfFormula L V → Prop}
    (hG : ∀ {V : Type u} {φ : InfFormula L V}, G φ → φ.IsInLInfOmega)
    {V : Type u} {φ : InfFormula L V} (h : FragmentClosure L G φ) : φ.IsInLInfOmega := by
  induction h with
  | of_gen hg => exact hG hg
  | equal _ _ => trivial
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ => exact ih₁.and ih₂
  | or _ _ ih₁ ih₂ => exact ih₁.or ih₂
  | allOne _ ih => exact ⟨inferInstance, ih⟩
  | exOne _ ih => exact ⟨inferInstance, ih⟩
  | moveNegInside _ ih => exact ih.moveNegInside
  | subst σ _ ih => exact ih.subst σ
  | of_neg _ ih => exact ih
  | of_conj _ i ih => exact ih i
  | of_disj _ i ih => exact ih i
  | of_all _ ih => exact ih.2
  | of_ex _ ih => exact ih.2

/-- The smallest fragment generated by a family `G` of $\mathrm{L}_{\infty\omega}$-formulas. -/
def Fragment.generated (G : ∀ {V : Type u}, InfFormula L V → Prop)
    (hG : ∀ {V : Type u} {φ : InfFormula L V}, G φ → φ.IsInLInfOmega) : Fragment L where
  mem := FragmentClosure L G
  isInLInfOmega h := h.isInLInfOmega hG
  neg_mem := FragmentClosure.neg
  and_mem := FragmentClosure.and
  or_mem := FragmentClosure.or
  allOne_mem := FragmentClosure.allOne
  exOne_mem := FragmentClosure.exOne
  moveNegInside_mem := FragmentClosure.moveNegInside
  subst_mem := FragmentClosure.subst
  of_neg_mem := FragmentClosure.of_neg
  of_conj_mem := FragmentClosure.of_conj
  of_disj_mem := FragmentClosure.of_disj
  of_all_mem := FragmentClosure.of_all
  of_ex_mem := FragmentClosure.of_ex
  equal_mem := FragmentClosure.equal

/-- Minimality of `Fragment.generated`: any fragment containing `G` contains
`Fragment.generated`. -/
theorem Fragment.generated_le {G : ∀ {V : Type u}, InfFormula L V → Prop}
    (hG : ∀ {V : Type u} {φ : InfFormula L V}, G φ → φ.IsInLInfOmega)
    (F : Fragment L) (hGF : ∀ {V : Type u} {φ : InfFormula L V}, G φ → F.mem φ)
    {V : Type u} {φ : InfFormula L V} (h : (Fragment.generated G hG).mem φ) : F.mem φ := by
  induction h with
  | of_gen hg => exact hGF hg
  | equal t₁ t₂ => exact F.equal_mem t₁ t₂
  | neg _ ih => exact F.neg_mem ih
  | and _ _ ih₁ ih₂ => exact F.and_mem ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact F.or_mem ih₁ ih₂
  | allOne _ ih => exact F.allOne_mem ih
  | exOne _ ih => exact F.exOne_mem ih
  | moveNegInside _ ih => exact F.moveNegInside_mem ih
  | subst σ _ ih => exact F.subst_mem σ ih
  | of_neg _ ih => exact F.of_neg_mem ih
  | of_conj _ i ih => exact F.of_conj_mem ih i
  | of_disj _ i ih => exact F.of_disj_mem ih i
  | of_all _ ih => exact F.of_all_mem ih
  | of_ex _ ih => exact F.of_ex_mem ih

/-! ### Bridge from `FirstOrder.Language.BoundedFormulaInf` -/

/-- Translate a term of a relational `FirstOrder.Language` (no function symbols of positive arity)
into an `InfTerm (RelSignature.ofFirstOrder L)`. -/
def ofFirstOrderTerm {L : FirstOrder.Language.{u, u}}
    (hrel : ∀ n : ℕ, IsEmpty (L.Functions (n + 1))) {V : Type u} :
    L.Term V → InfTerm (RelSignature.ofFirstOrder L) V
  | .var v => .var v
  | .func (l := 0) c _ => .const c
  | .func (l := n + 1) f _ => (hrel n).elim f

/-- Translate a `TauCeti` infinitary formula `L.BoundedFormulaInf ι α n` over a relational
first-order language `L` into an `InfFormula (RelSignature.ofFirstOrder L)` with free variables
`α ⊕ ULift (Fin n)`. -/
def ofBoundedFormulaInf {L : FirstOrder.Language.{u, u}}
    (hrel : ∀ n : ℕ, IsEmpty (L.Functions (n + 1))) {ι α : Type u} :
    ∀ {n : ℕ}, L.BoundedFormulaInf ι α n →
      InfFormula (RelSignature.ofFirstOrder L) (α ⊕ ULift.{u} (Fin n))
  | _, .falsum => falsum
  | _, .equal t₁ t₂ =>
    .equal
      ((ofFirstOrderTerm hrel t₁).mapVar (Sum.map id ULift.up))
      ((ofFirstOrderTerm hrel t₂).mapVar (Sum.map id ULift.up))
  | _, .rel (l := k) R ts =>
    .rel ⟨k, R⟩ (fun i ↦ (ofFirstOrderTerm hrel (ts i.down)).mapVar (Sum.map id ULift.up))
  | _, .imp φ ψ => (ofBoundedFormulaInf hrel φ).imp (ofBoundedFormulaInf hrel ψ)
  | n, .all φ =>
    let e : α ⊕ ULift.{u} (Fin (n + 1)) → (α ⊕ ULift.{u} (Fin n)) ⊕ PUnit.{u + 1} :=
      Sum.elim (fun a ↦ Sum.inl (Sum.inl a))
        (fun i ↦ Fin.lastCases (Sum.inr PUnit.unit) (fun j ↦ Sum.inl (Sum.inr ⟨j⟩)) i.down)
    .all PUnit ((ofBoundedFormulaInf hrel φ).mapVar e)
  | _, .iSup φs => .disj ι (fun i ↦ ofBoundedFormulaInf hrel (φs i))
  | _, .iInf φs => .conj ι (fun i ↦ ofBoundedFormulaInf hrel (φs i))

/-- Every translated `BoundedFormulaInf` belongs to $\mathrm{L}_{\infty\omega}$. -/
theorem isInLInfOmega_ofBoundedFormulaInf {L : FirstOrder.Language.{u, u}}
    (hrel : ∀ n : ℕ, IsEmpty (L.Functions (n + 1))) {ι α : Type u} {n : ℕ}
    (φ : L.BoundedFormulaInf ι α n) : (ofBoundedFormulaInf hrel φ).IsInLInfOmega := by
  induction φ with
  | falsum => exact isInLInfOmega_falsum
  | equal _ _ => trivial
  | rel _ _ => trivial
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  | all _ ih => exact ⟨inferInstance, ih.subst _⟩
  | iSup _ ih => exact ih
  | iInf _ ih => exact ih

end InfFormula

/-! ### Concrete separating witnesses -/

section Witnesses

/-- A concrete relational $\omega$-signature with one binary relation and `ℕ`-indexed constants. -/
def natBinRelSig : RelSignature.{0} where
  Rel := Unit
  arity _ := Fin 2
  Const := ℕ

theorem isOmegaSig_natBinRelSig : natBinRelSig.IsOmegaSig :=
  fun _ ↦ (inferInstance : Finite (Fin 2))

/-- Positive witness: an $\mathrm{L}_{\omega_1\omega}$-sentence asserting `∀ x, ⋁_n x = c_n`. -/
def natCoveringSentence : InfSentence natBinRelSig :=
  .all Unit (.disj ℕ (fun n : ℕ ↦ .equal (.var (Sum.inr ())) (.const (n : natBinRelSig.Const))))

theorem isInLInfOmega_natCoveringSentence : natCoveringSentence.IsInLInfOmega :=
  ⟨inferInstance, fun _ ↦ trivial⟩

/-- Negative witness: an $\mathrm{L}_{\infty\infty}$-sentence with a countably infinite
quantifier block `∀ (v : ℕ), v_0 = c_0`, failing `IsInLInfOmega`. -/
def infBlockSentence : InfSentence natBinRelSig :=
  .all ℕ (.equal (.var (Sum.inr (0 : ℕ))) (.const ((0 : ℕ) : natBinRelSig.Const)))

theorem not_isInLInfOmega_infBlockSentence : ¬ infBlockSentence.IsInLInfOmega := by
  rintro ⟨hfin, _⟩
  exact not_finite ℕ

end Witnesses

end InfinitaryLogic
