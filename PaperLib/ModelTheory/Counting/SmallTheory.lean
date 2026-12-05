module

public import PaperLib.ModelTheory.Stability.Categoricity.Spectrum
public import PaperLib.ModelTheory.TypeSpace.PrimeModel
public import PaperLib.ModelTheory.Semantics.Lindenbaum.StoneDuality
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.ModelTheory.Scott.NatPredicate

import PaperLib.ModelTheory.Stability.Categoricity.Basic
import PaperLib.ModelTheory.Counting.GraphTranslation
import Mathlib.ModelTheory.Skolem
import TauCeti.Topology.Bases

/-!
# Small First-Order Theories, Stone-Space Dichotomy, and Parameter-Naming Spectra

This module develops small first-order theories (`FirstOrder.Language.Theory.IsSmall`),
Baire-category isolation in countable closed subsets of compact Hausdorff spaces and Stone type
spaces (`T.CompleteType α`), Polish topology and the Cantor–Bendixson continuum dichotomy on type
spaces over countable signatures, the equality $I(T, \aleph_0) = \mathfrak{c}$ for non-small
complete theories with infinite models, and countable spectrum bounds under naming finitely many
parameters ($I(T(A), \aleph_0) \le I(T, \aleph_0) \cdot \aleph_0$).

## Main declarations

- `IsClosed.exists_isOpen_inter_eq_singleton`,
  `FirstOrder.Language.Theory.CompleteType.exists_typesWith_inter_eq_singleton`,
  `FirstOrder.Language.Theory.CompleteType.exists_formula_typesWith_inter_eq_singleton`,
  `FirstOrder.Language.Theory.CompleteType.exists_boundedFormula_typesWith_inter_eq_singleton`
- `FirstOrder.Language.Theory.CompleteType.comap`,
  `FirstOrder.Language.Theory.CompleteType.reindexHomeomorph`,
  `FirstOrder.Language.Theory.IsSmall`, `FirstOrder.Language.Theory.isSmall_iff_countable_sigma`,
  `FirstOrder.Language.Theory.IsSmall.countable_completeType`,
  `FirstOrder.Language.Theory.IsSmall.exists_primeModel`
- `FirstOrder.Language.namedParamCompleteTypeMap`, `FirstOrder.Language.rangeCompleteTypeMap`,
  `FirstOrder.Language.singletonCompleteTypeMap`,
  `FirstOrder.Language.countable_completeType_singleton_of_countable_fin_two`,
  `FirstOrder.Language.Theory.IsSmall.withConstants_of_finite`
- `FirstOrder.Language.Theory.CompleteType.instPolishSpace`,
  `FirstOrder.Language.Theory.CompleteType.card_eq_continuum_of_not_countable`,
  `FirstOrder.Language.Theory.CarrierModelClasses.realizedTypes`,
  `FirstOrder.Language.Theory.IsComplete.exists_carrierModel_nat_mem_realizedTypes`,
  `FirstOrder.Language.Theory.IsComplete.isomorphismSpectrum_aleph0_eq_continuum_of_not_isSmall`,
  `FirstOrder.Language.Theory.IsComplete.isSmall_of_isomorphismSpectrum_aleph0_lt_continuum`
- `FirstOrder.Language.Theory.reductCarrierModelClasses`,
  `FirstOrder.Language.Theory.isomorphismSpectrum_aleph0_le_lift_mul_aleph0_of_onTheory_subset`,
  `FirstOrder.Language.isomorphismSpectrum_withConstants_aleph0_le_lift_mul_aleph0`,
  `FirstOrder.Language.isomorphismSpectrum_withConstants_aleph0_le_mul_aleph0`,
  `FirstOrder.Language.isomorphismSpectrum_singleton_aleph0_le_lift_mul_aleph0`,
  `FirstOrder.Language.isomorphismSpectrum_singleton_aleph0_le_mul_aleph0`,
  `FirstOrder.Language.isomorphismSpectrum_aleph0_eq_continuum_of_withConstants_finite`,
  `FirstOrder.Language.isomorphismSpectrum_aleph0_eq_continuum_of_withConstants_singleton`
- `FirstOrder.Language.isSmall_completeTheory_empty_nat`,
  `FirstOrder.Language.isomorphismSpectrum_completeTheory_empty_nat_aleph0`,
  `FirstOrder.Language.natPredicateSetStructure`,
  `FirstOrder.Language.not_isSmall_completeTheory_natPredicate_set_nat`,
  `FirstOrder.Language.isomorphismSpectrum_completeTheory_natPredicate_set_nat_aleph0`

## Source correspondence

- Literature: D. Marker, *Model Theory: An Introduction*, Springer, 2002, §§4.2–4.3;
  W. Hodges, *Model Theory*, Cambridge University Press, 1993, §6.3 and §7.2;
  A. S. Kechris, *Classical Descriptive Set Theory*, Springer, 1995, §6.A–6.B.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language Set TopologicalSpace

/-! ### 1. Isolated Points in Countable Closed Subsets of Compact Hausdorff and Stone Spaces -/

section IsolatedPointsInCountableClosed
universe u v w

/-- **Baire Isolation in Countable Closed Subsets of Compact Hausdorff Spaces**: every nonempty,
countable, closed subset `s` of a compact Hausdorff space `X` contains a point isolated in `s`. -/
theorem IsClosed.exists_isOpen_inter_eq_singleton {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {s : Set X} (hs : IsClosed s) (hne : s.Nonempty) (hcnt : s.Countable) :
    ∃ x ∈ s, ∃ U : Set X, IsOpen U ∧ s ∩ U = {x} := by
  have _ : Nonempty s := hne.to_subtype; have _ : Countable s := hcnt.to_subtype
  have _ : LocallyCompactSpace s := hs.locallyCompactSpace
  have _ : BaireSpace s := .of_t2Space_locallyCompactSpace
  have hex : ∃ y : s, IsOpen ({y} : Set s) := by
    by_contra hno; push Not at hno
    have hopen : ∀ y : s, IsOpen ({y}ᶜ : Set s) := fun _ ↦ isClosed_singleton.isOpen_compl
    have hdense : ∀ y : s, Dense ({y}ᶜ : Set s) :=
      fun y ↦ dense_compl_singleton_iff_not_open.mpr (hno y)
    obtain ⟨z, hz⟩ := (dense_iInter_of_isOpen hopen hdense).nonempty
    exact (mem_iInter.mp hz z) rfl
  obtain ⟨⟨x, hxs⟩, hx_open⟩ := hex
  obtain ⟨U, hU_open, hU_pre⟩ := isOpen_induced_iff.mp hx_open
  refine ⟨x, hxs, U, hU_open, Subset.antisymm (fun z hz ↦ ?_) ?_⟩
  · have hmem : (⟨z, hz.1⟩ : s) ∈ (Subtype.val ⁻¹' U : Set s) := hz.2
    rw [hU_pre, mem_singleton_iff] at hmem
    exact mem_singleton_iff.mpr (congrArg Subtype.val hmem)
  · have hm : (⟨x, hxs⟩ : s) ∈ ({⟨x, hxs⟩} : Set s) := mem_singleton _
    rw [← hU_pre] at hm; exact singleton_subset_iff.mpr ⟨hxs, hm⟩

namespace FirstOrder.Language
variable {L : Language.{u, v}} {T : L.Theory} {α : Type w}

namespace Theory.CompleteType
/-- Every nonempty, countable, closed `s : Set (T.CompleteType α)` has a point isolated in `s` by a
sentence `φ : L[[α]].Sentence`. -/
theorem exists_typesWith_inter_eq_singleton {s : Set (T.CompleteType α)} (hs : IsClosed s)
    (hne : s.Nonempty) (hcnt : s.Countable) :
    ∃ p ∈ s, ∃ φ : L[[α]].Sentence, φ ∈ p ∧ s ∩ T.typesWith φ = {p} := by
  obtain ⟨p, hps, U, hUo, hsU⟩ := hs.exists_isOpen_inter_eq_singleton hne hcnt
  have hpU : p ∈ U := ((hsU.symm ▸ mem_singleton p) : p ∈ s ∩ U).2
  obtain ⟨_, ⟨⟨φ, rfl⟩, hpφ, hsub⟩⟩ :=
    _root_.CompleteType.isTopologicalBasis_range_typesWith.isOpen_iff.mp hUo p hpU
  exact ⟨p, hps, φ, (mem_typesWith_iff φ p).mp hpφ,
    Subset.antisymm ((inter_subset_inter_right s hsub).trans hsU.le)
      (singleton_subset_iff.mpr ⟨hps, hpφ⟩)⟩

/-- Every nonempty, countable, closed `s : Set (T.CompleteType α)` has a point isolated in `s` by a
formula `ψ : L.Formula α`. -/
theorem exists_formula_typesWith_inter_eq_singleton {s : Set (T.CompleteType α)} (hs : IsClosed s)
    (hne : s.Nonempty) (hcnt : s.Countable) :
    ∃ p ∈ s, ∃ ψ : L.Formula α,
      Formula.equivSentence ψ ∈ p ∧ s ∩ T.typesWith (Formula.equivSentence ψ) = {p} := by
  obtain ⟨p, hps, φ, hpφ, hsφ⟩ := exists_typesWith_inter_eq_singleton hs hne hcnt
  exact ⟨p, hps, Formula.equivSentence.symm φ, by simpa using hpφ, by simpa using hsφ⟩

/-- Every nonempty, countable, closed `s : Set (T.CompleteType (Fin n))` has a point isolated in `s`
by `ψ : L.BoundedFormula Empty n`. -/
theorem exists_boundedFormula_typesWith_inter_eq_singleton {n : ℕ}
    {s : Set (T.CompleteType (Fin n))} (hs : IsClosed s) (hne : s.Nonempty) (hcnt : s.Countable) :
    ∃ p ∈ s, ∃ ψ : L.BoundedFormula Empty n,
      PaperLib.FirstOrder.Language.BoundedFormula.toFinSentence ψ ∈ p ∧
        s ∩ T.typesWith (PaperLib.FirstOrder.Language.BoundedFormula.toFinSentence ψ) = {p} := by
  obtain ⟨p, hps, σ, hpσ, hsσ⟩ := exists_typesWith_inter_eq_singleton hs hne hcnt
  refine ⟨p, hps, PaperLib.FirstOrder.Language.Sentence.toBoundedFormulaFin σ, ?_, ?_⟩
  · have hmem : p ∈ T.typesWith
        (PaperLib.FirstOrder.Language.BoundedFormula.toFinSentence
          (PaperLib.FirstOrder.Language.Sentence.toBoundedFormulaFin σ)) := by
      rwa [PaperLib.FirstOrder.Language.Theory.typesWith_toBoundedFormulaFin_toFinSentence,
        mem_typesWith_iff]
    exact (mem_typesWith_iff _ p).mp hmem
  · rwa [PaperLib.FirstOrder.Language.Theory.typesWith_toBoundedFormulaFin_toFinSentence]
end Theory.CompleteType
end FirstOrder.Language
end IsolatedPointsInCountableClosed

/-! ### 2. Small Theories, Type-Space Reindexing, and Parameter Naming on Type Spaces -/

section SmallTheoriesAndParameterNaming
universe u v w w₁ w₂
namespace FirstOrder.Language

section ReindexAndIsSmall
variable {L : Language.{u, v}}

namespace Theory.CompleteType
/-- Pullback of a complete `β`-type along an arbitrary variable map `f : α → β`. -/
noncomputable def comap (T : L.Theory) {α : Type w₁} {β : Type w₂} (f : α → β)
    (q : T.CompleteType β) : T.CompleteType α :=
  T.typeOf ((T.exists_modelType_is_realized_in q).choose_spec.choose ∘ f)

/-- Definitional unfolding of `CompleteType.comap`. -/
theorem comap_def (T : L.Theory) {α : Type w₁} {β : Type w₂} (f : α → β) (q : T.CompleteType β) :
    comap T f q = T.typeOf ((T.exists_modelType_is_realized_in q).choose_spec.choose ∘ f) := rfl

@[simp, grind =] theorem formula_mem_comap (T : L.Theory) {α : Type w₁} {β : Type w₂} (f : α → β)
    (q : T.CompleteType β) (ψ : L.Formula α) :
    Formula.equivSentence ψ ∈ comap T f q ↔ Formula.equivSentence (ψ.relabel f) ∈ q := by
  have hv := (T.exists_modelType_is_realized_in q).choose_spec.choose_spec
  rw [comap, formula_mem_typeOf, ← Formula.realize_relabel, ← formula_mem_typeOf (T := T), hv]

/-- `CompleteType.comap T f` is continuous with respect to the Stone topologies. -/
theorem continuous_comap (T : L.Theory) {α : Type w₁} {β : Type w₂} (f : α → β) :
    Continuous (comap T f) := by
  refine _root_.CompleteType.isTopologicalBasis_range_typesWith.continuous_iff.mpr ?_
  rintro _ ⟨σ, rfl⟩; obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ
  have hpre : comap T f ⁻¹' T.typesWith (Formula.equivSentence ψ) =
      T.typesWith (Formula.equivSentence (ψ.relabel f)) := Set.ext fun q ↦ formula_mem_comap T f q ψ
  exact hpre ▸ _root_.CompleteType.isOpen_typesWith _

/-- Canonical Stone-space homeomorphism `T.CompleteType α ≃ₜ T.CompleteType β` along `e : α ≃ β`. -/
noncomputable def reindexHomeomorph (T : L.Theory) {α : Type w₁} {β : Type w₂} (e : α ≃ β) :
    T.CompleteType α ≃ₜ T.CompleteType β where
  toFun := comap T e.symm
  invFun := comap T e
  left_inv p := SetLike.ext fun σ ↦ by
    obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ
    obtain ⟨N, v, rfl⟩ := T.exists_modelType_is_realized_in p
    rw [formula_mem_comap, formula_mem_comap, formula_mem_typeOf, formula_mem_typeOf,
      Formula.realize_relabel, Formula.realize_relabel]
    exact iff_of_eq (congrArg ψ.Realize (funext fun a ↦ congrArg v (e.symm_apply_apply a)))
  right_inv q := SetLike.ext fun σ ↦ by
    obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ
    obtain ⟨N, v, rfl⟩ := T.exists_modelType_is_realized_in q
    rw [formula_mem_comap, formula_mem_comap, formula_mem_typeOf, formula_mem_typeOf,
      Formula.realize_relabel, Formula.realize_relabel]
    exact iff_of_eq (congrArg ψ.Realize (funext fun b ↦ congrArg v (e.apply_symm_apply b)))
  continuous_toFun := continuous_comap T e.symm
  continuous_invFun := continuous_comap T e

/-- Explicit evaluation of `reindexHomeomorph T e` in terms of `CompleteType.comap`. -/
theorem reindexHomeomorph_def (T : L.Theory) {α : Type w₁} {β : Type w₂} (e : α ≃ β)
    (p : T.CompleteType α) : reindexHomeomorph T e p = comap T e.symm p := rfl

@[simp, grind =] theorem formula_mem_reindexHomeomorph (T : L.Theory) {α : Type w₁} {β : Type w₂}
    (e : α ≃ β) (p : T.CompleteType α) (ψ : L.Formula β) :
    Formula.equivSentence ψ ∈ reindexHomeomorph T e p ↔
      Formula.equivSentence (ψ.relabel e.symm) ∈ p := formula_mem_comap T e.symm p ψ

@[simp] theorem reindexHomeomorph_symm (T : L.Theory) {α : Type w₁} {β : Type w₂} (e : α ≃ β) :
    (reindexHomeomorph T e).symm = reindexHomeomorph T e.symm := rfl

@[simp] theorem reindexHomeomorph_refl (T : L.Theory) (α : Type w₁) :
    reindexHomeomorph T (_root_.Equiv.refl α) = Homeomorph.refl (T.CompleteType α) := by
  ext p; apply SetLike.ext; intro σ
  obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ
  obtain ⟨N, v, rfl⟩ := T.exists_modelType_is_realized_in p
  rw [formula_mem_reindexHomeomorph, Homeomorph.refl_apply, id_eq, formula_mem_typeOf,
    formula_mem_typeOf, Formula.realize_relabel]
  rfl
end Theory.CompleteType

namespace Theory
/-- A theory `T : L.Theory` is *small* if `T.CompleteType (Fin n)` is countable for all `n : ℕ`. -/
def IsSmall (T : L.Theory) : Prop := ∀ n : ℕ, Countable (T.CompleteType (Fin n))

/-- Definitional equality for `FirstOrder.Language.Theory.IsSmall`. -/
theorem isSmall_def (T : L.Theory) :
    T.IsSmall = ∀ n : ℕ, Countable (T.CompleteType (Fin n)) := rfl

@[grind =] theorem isSmall_iff {T : L.Theory} :
    T.IsSmall ↔ ∀ n : ℕ, Countable (T.CompleteType (Fin n)) := Iff.rfl

/-- Direct elimination of `Theory.IsSmall` at arity `n : ℕ`. -/
theorem IsSmall.countable_completeType_fin {T : L.Theory} (hT : T.IsSmall) (n : ℕ) :
    Countable (T.CompleteType (Fin n)) := hT n

@[simp, grind =] theorem isSmall_iff_countable_sigma {T : L.Theory} :
    T.IsSmall ↔ Countable (Σ n : ℕ, T.CompleteType (Fin n)) := by
  refine ⟨fun h ↦ @instCountableSigma ℕ (fun n ↦ T.CompleteType (Fin n)) inferInstance h,
    fun _ n ↦ ?_⟩
  have hinj : Function.Injective
      (fun p : T.CompleteType (Fin n) ↦ (⟨n, p⟩ : Σ k : ℕ, T.CompleteType (Fin k))) :=
    fun _ _ hpq ↦ eq_of_heq (Sigma.mk.inj hpq).2
  exact hinj.countable

/-- If `T` is small, then `T.CompleteType α` is countable for every `[Finite α]`. -/
theorem IsSmall.countable_completeType {T : L.Theory} (hT : T.IsSmall) (α : Type w) [Finite α] :
    Countable (T.CompleteType α) := by
  let e : α ≃ Fin (Nat.card α) := Finite.equivFin α
  have _ : Countable (T.CompleteType (Fin (Nat.card α))) := hT (Nat.card α)
  exact (CompleteType.reindexHomeomorph T e).injective.countable

/-- Upward monotonicity of smallness along theory extensions `T₁ ⊆ T₂`. -/
theorem IsSmall.mono {T₁ T₂ : L.Theory} (hsub : T₁ ⊆ T₂) (h₁ : T₁.IsSmall) : T₂.IsSmall := by
  intro n; have _ : Countable (T₁.CompleteType (Fin n)) := h₁ n
  let f : T₂.CompleteType (Fin n) → T₁.CompleteType (Fin n) :=
    fun p ↦ ⟨p.toTheory, (Set.image_mono hsub).trans p.subset, p.isMaximal⟩
  have hinj : Function.Injective f := fun p q hpq ↦
    SetLike.ext (Set.ext_iff.mp (congrArg (CompleteType.toTheory (T := T₁)) hpq))
  exact hinj.countable

/-- Over `[Countable L.Symbols]`, every small complete theory `T` admits a prime model. -/
theorem IsSmall.exists_primeModel [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete)
    (hsmall : T.IsSmall) :
    ∃ (M : Type w) (_ : L.Structure M), PaperLib.FirstOrder.Language.Theory.IsPrimeModel T M :=
  PaperLib.FirstOrder.Language.Theory.exists_primeModel_of_countable_completeType.{u, v, w}
    hT hsmall
end Theory

/-- Elementarily equivalent structures have the same smallness of their complete theories. -/
theorem ElementarilyEquivalent.isSmall_completeTheory_iff {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (h : M ≅[L] N) :
    (L.completeTheory M).IsSmall ↔ (L.completeTheory N).IsSmall := by rw [h.completeTheory_eq]
end ReindexAndIsSmall

section ParameterNamingOnTypes
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Pushing `L.completeTheory M` into `L[[A]]` lands inside `L[[A]].completeTheory M`. -/
theorem onTheory_lhomWithConstants_completeTheory_subset (A : Set M) :
    (L.lhomWithConstants A).onTheory (L.completeTheory M) ⊆ L[[A]].completeTheory M := by
  rintro _ ⟨φ, hφ, rfl⟩; exact (LHom.realize_onSentence M (L.lhomWithConstants A) φ).mpr hφ

/-- Reduct satisfaction of `L.completeTheory M` for bundled models of `L[[A]].completeTheory M`. -/
theorem model_reduct_completeTheory {A : Set M} (N₀ : (L[[A]].completeTheory M).ModelType) :
    @Theory.Model L N₀ ((L.lhomWithConstants A).reduct N₀) (L.completeTheory M) :=
  (@LHom.onTheory_model L L[[A]] N₀ ((L.lhomWithConstants A).reduct N₀) N₀.struc
    (L.lhomWithConstants A) ((L.lhomWithConstants A).isExpansionOn_reduct N₀)
    (L.completeTheory M)).mp
    (Theory.Model.mono N₀.is_model (onTheory_lhomWithConstants_completeTheory_subset A))

/-- Map sending an `m`-type over `L[[A]].completeTheory M` to a `(k + m)`-type over
`L.completeTheory M` along `a : Fin k → A`. -/
noncomputable def namedParamCompleteTypeMap {A : Set M} {k m : ℕ} (a : Fin k → A)
    (p : (L[[A]].completeTheory M).CompleteType (Fin m)) :
    (L.completeTheory M).CompleteType (Fin (k + m)) :=
  let hreal := (L[[A]].completeTheory M).exists_modelType_is_realized_in p
  @Theory.typeOf L (L.completeTheory M) (Fin (k + m)) hreal.choose
    ((L.lhomWithConstants A).reduct hreal.choose) hreal.choose.nonempty'
    (model_reduct_completeTheory hreal.choose)
    (Fin.addCases (fun i : Fin k ↦ (@Language.con L A (a i) : hreal.choose))
      hreal.choose_spec.choose)

/-- Definitional unfolding of `namedParamCompleteTypeMap`. -/
theorem namedParamCompleteTypeMap_def {A : Set M} {k m : ℕ} (a : Fin k → A)
    (p : (L[[A]].completeTheory M).CompleteType (Fin m)) :
    namedParamCompleteTypeMap a p =
      let hreal := (L[[A]].completeTheory M).exists_modelType_is_realized_in p
      @Theory.typeOf L (L.completeTheory M) (Fin (k + m)) hreal.choose
        ((L.lhomWithConstants A).reduct hreal.choose) hreal.choose.nonempty'
        (model_reduct_completeTheory hreal.choose)
        (Fin.addCases (fun i : Fin k ↦ (@Language.con L A (a i) : hreal.choose))
          hreal.choose_spec.choose) := rfl

@[simp, grind =] theorem formula_mem_namedParamCompleteTypeMap {A : Set M} {k m : ℕ}
    (a : Fin k → A) (p : (L[[A]].completeTheory M).CompleteType (Fin m))
    (θ : L.Formula (Fin (k + m))) :
    Formula.equivSentence θ ∈ namedParamCompleteTypeMap a p ↔
      Formula.equivSentence (BoundedFormula.constantsVarsEquiv.symm
        (θ.relabel (Fin.addCases (Sum.inl ∘ a) Sum.inr))) ∈ p := by
  let hreal := (L[[A]].completeTheory M).exists_modelType_is_realized_in p
  let N₀ := hreal.choose; let b : Fin m → N₀ := hreal.choose_spec.choose
  have hb : (L[[A]].completeTheory M).typeOf b = p := hreal.choose_spec.choose_spec
  let _ : L.Structure N₀ := (L.lhomWithConstants A).reduct N₀
  have _ : (L.lhomWithConstants A).IsExpansionOn N₀ :=
    (L.lhomWithConstants A).isExpansionOn_reduct N₀
  have _ : (N₀ : Type _) ⊨ L.completeTheory M := model_reduct_completeTheory N₀
  change Formula.equivSentence θ ∈ (L.completeTheory M).typeOf
      (Fin.addCases (fun i : Fin k ↦ (@Language.con L A (a i) : N₀)) b) ↔ _
  rw [Theory.CompleteType.formula_mem_typeOf, ← hb, Theory.CompleteType.formula_mem_typeOf]
  have hcv : Formula.Realize (BoundedFormula.constantsVarsEquiv.symm
      (θ.relabel (Fin.addCases (Sum.inl ∘ a) Sum.inr))) b ↔
      (θ.relabel (Fin.addCases (Sum.inl ∘ a) Sum.inr)).Realize
        (Sum.elim (fun x : A ↦ (@Language.con L A x : N₀)) b) := by
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv,
      _root_.Equiv.apply_symm_apply, Formula.Realize]
  rw [hcv, Formula.realize_relabel]
  refine iff_of_eq (congrArg θ.Realize (funext fun idx ↦ ?_))
  exact idx.addCases (fun _ ↦ by simp [Function.comp_apply])
    (fun _ ↦ by simp [Function.comp_apply])

/-- `namedParamCompleteTypeMap a` is continuous with respect to the Stone topologies. -/
theorem continuous_namedParamCompleteTypeMap {A : Set M} {k m : ℕ} (a : Fin k → A) :
    Continuous (namedParamCompleteTypeMap (L := L) (M := M) (m := m) a) := by
  refine _root_.CompleteType.isTopologicalBasis_range_typesWith.continuous_iff.mpr ?_
  rintro _ ⟨σ, rfl⟩; obtain ⟨θ, rfl⟩ := Formula.equivSentence.surjective σ
  have hpre : namedParamCompleteTypeMap (L := L) (M := M) (m := m) a ⁻¹'
      (L.completeTheory M).typesWith (Formula.equivSentence θ) =
      (L[[A]].completeTheory M).typesWith (Formula.equivSentence
        (BoundedFormula.constantsVarsEquiv.symm
          (θ.relabel (Fin.addCases (Sum.inl ∘ a) Sum.inr)))) :=
    Set.ext fun p ↦ formula_mem_namedParamCompleteTypeMap a p θ
  exact hpre ▸ _root_.CompleteType.isOpen_typesWith _

/-- When `a : Fin k → A` is surjective onto `A`, `namedParamCompleteTypeMap a` is injective. -/
theorem namedParamCompleteTypeMap_injective {A : Set M} {k m : ℕ} {a : Fin k → A}
    (ha : Function.Surjective a) :
    Function.Injective (namedParamCompleteTypeMap (L := L) (M := M) (m := m) a) := by
  intro p₁ p₂ hp; apply SetLike.ext; intro σ
  obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ
  let s : A → Fin k := fun x ↦ (ha x).choose
  have hs : ∀ x : A, a (s x) = x := fun x ↦ (ha x).choose_spec
  let g : Fin (k + m) → A ⊕ Fin m := Fin.addCases (Sum.inl ∘ a) Sum.inr
  let h : A ⊕ Fin m → Fin (k + m) := Sum.elim (Fin.castAdd m ∘ s) (Fin.natAdd k)
  let ψ₀ : L.Formula (A ⊕ Fin m) := BoundedFormula.constantsVarsEquiv ψ
  let θ : L.Formula (Fin (k + m)) := ψ₀.relabel h
  have hmem_iff (p : (L[[A]].completeTheory M).CompleteType (Fin m)) :
      Formula.equivSentence (BoundedFormula.constantsVarsEquiv.symm (θ.relabel g)) ∈ p ↔
        Formula.equivSentence ψ ∈ p := by
    obtain ⟨N, b, rfl⟩ := (L[[A]].completeTheory M).exists_modelType_is_realized_in p
    let _ : L.Structure N := (L.lhomWithConstants A).reduct N
    have _ : (L.lhomWithConstants A).IsExpansionOn N :=
      (L.lhomWithConstants A).isExpansionOn_reduct N
    rw [Theory.CompleteType.formula_mem_typeOf, Theory.CompleteType.formula_mem_typeOf,
      Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, _root_.Equiv.apply_symm_apply,
      Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, ← Formula.Realize,
      ← Formula.Realize, Formula.realize_relabel, Formula.realize_relabel]
    refine iff_of_eq (congrArg ψ₀.Realize (funext fun z ↦ ?_))
    cases z with
    | inl x => simp [g, h, hs x]
    | inr j => simp [g, h]
  have hm₁ := (formula_mem_namedParamCompleteTypeMap a p₁ θ).trans (hmem_iff p₁)
  have hm₂ := (formula_mem_namedParamCompleteTypeMap a p₂ θ).trans (hmem_iff p₂)
  rw [hp] at hm₁; exact hm₁.symm.trans hm₂

/-- Injection from complete `m`-types over `Set.range a` (`a : Fin k → M`) into complete `(k + m)`
types over `L.completeTheory M`. -/
noncomputable def rangeCompleteTypeMap {k m : ℕ} (a : Fin k → M) :
    (L[[↑(Set.range a)]].completeTheory M).CompleteType (Fin m) →
      (L.completeTheory M).CompleteType (Fin (k + m)) :=
  namedParamCompleteTypeMap (fun i : Fin k ↦ (⟨a i, i, rfl⟩ : ↑(Set.range a)))

/-- Definitional unfolding of `rangeCompleteTypeMap` via `namedParamCompleteTypeMap`. -/
theorem rangeCompleteTypeMap_def {k m : ℕ} (a : Fin k → M) :
    rangeCompleteTypeMap (L := L) (m := m) a =
      namedParamCompleteTypeMap (fun i : Fin k ↦ (⟨a i, i, rfl⟩ : ↑(Set.range a))) := rfl

@[simp, grind =] theorem formula_mem_rangeCompleteTypeMap {k m : ℕ} (a : Fin k → M)
    (p : (L[[↑(Set.range a)]].completeTheory M).CompleteType (Fin m))
    (θ : L.Formula (Fin (k + m))) :
    Formula.equivSentence θ ∈ rangeCompleteTypeMap a p ↔
      Formula.equivSentence (BoundedFormula.constantsVarsEquiv.symm
        (θ.relabel (Fin.addCases (fun i ↦ Sum.inl ⟨a i, i, rfl⟩) Sum.inr))) ∈ p :=
  formula_mem_namedParamCompleteTypeMap (fun i : Fin k ↦ (⟨a i, i, rfl⟩ : ↑(Set.range a))) p θ

/-- `rangeCompleteTypeMap a` is injective for every finite tuple `a : Fin k → M`. -/
theorem rangeCompleteTypeMap_injective {k m : ℕ} (a : Fin k → M) :
    Function.Injective (rangeCompleteTypeMap (L := L) (m := m) a) :=
  namedParamCompleteTypeMap_injective fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩

/-- Injection from complete $1$-types over `{c}` (`c : M`) into complete $2$-types over
`L.completeTheory M`. -/
noncomputable def singletonCompleteTypeMap (c : M) :
    (L[[({c} : Set M)]].completeTheory M).CompleteType (Fin 1) →
      (L.completeTheory M).CompleteType (Fin 2) :=
  namedParamCompleteTypeMap (k := 1) (m := 1)
    (fun _ : Fin 1 ↦ (⟨c, mem_singleton c⟩ : ↑({c} : Set M)))

/-- Definitional unfolding of `singletonCompleteTypeMap` via `namedParamCompleteTypeMap`. -/
theorem singletonCompleteTypeMap_def (c : M) :
    singletonCompleteTypeMap (L := L) c =
      namedParamCompleteTypeMap (k := 1) (m := 1)
        (fun _ : Fin 1 ↦ (⟨c, mem_singleton c⟩ : ↑({c} : Set M))) := rfl

@[simp, grind =] theorem formula_mem_singletonCompleteTypeMap (c : M)
    (p : (L[[({c} : Set M)]].completeTheory M).CompleteType (Fin 1)) (θ : L.Formula (Fin 2)) :
    Formula.equivSentence θ ∈ singletonCompleteTypeMap c p ↔
      Formula.equivSentence (BoundedFormula.constantsVarsEquiv.symm
        (θ.relabel (Fin.addCases (fun _ : Fin 1 ↦ Sum.inl ⟨c, mem_singleton c⟩) Sum.inr))) ∈ p :=
  formula_mem_namedParamCompleteTypeMap (k := 1) (m := 1)
    (fun _ : Fin 1 ↦ (⟨c, mem_singleton c⟩ : ↑({c} : Set M))) p θ

/-- `singletonCompleteTypeMap c` is injective for every element `c : M`. -/
theorem singletonCompleteTypeMap_injective (c : M) :
    Function.Injective (singletonCompleteTypeMap (L := L) c) :=
  namedParamCompleteTypeMap_injective (k := 1) (m := 1)
    fun ⟨_, hx⟩ ↦ ⟨0, Subtype.ext (mem_singleton_iff.mp hx).symm⟩

/-- If `(L.completeTheory M).CompleteType (Fin 2)` is countable, then for every `c : M`,
`(L[[({c} : Set M)]].completeTheory M).CompleteType (Fin 1)` is countable. -/
theorem countable_completeType_singleton_of_countable_fin_two
    (h : Countable ((L.completeTheory M).CompleteType (Fin 2))) (c : M) :
    Countable ((L[[({c} : Set M)]].completeTheory M).CompleteType (Fin 1)) :=
  have _ := h; (singletonCompleteTypeMap_injective (L := L) c).countable

/-- Naming any finite set `A : Set M` of parameters preserves smallness of `L.completeTheory M`. -/
theorem Theory.IsSmall.withConstants_of_finite (h : (L.completeTheory M).IsSmall) {A : Set M}
    (hA : A.Finite) : (L[[A]].completeTheory M).IsSmall := by
  intro m; have _ : Finite A := hA.to_subtype
  let e : Fin (Nat.card A) ≃ A := (Finite.equivFin A).symm
  have _ : Countable ((L.completeTheory M).CompleteType (Fin (Nat.card A + m))) :=
    h (Nat.card A + m)
  exact (namedParamCompleteTypeMap_injective (L := L) (M := M) (m := m) e.surjective).countable

/-- Naming a single parameter `c : M` preserves smallness of `L.completeTheory M`. -/
theorem Theory.IsSmall.withConstants_singleton (h : (L.completeTheory M).IsSmall) (c : M) :
    (L[[({c} : Set M)]].completeTheory M).IsSmall :=
  h.withConstants_of_finite (finite_singleton c)
end ParameterNamingOnTypes
end FirstOrder.Language
end SmallTheoriesAndParameterNaming

/-! ### 3. Polish Type Spaces and Continuum Countable Spectrum of Non-Small Theories -/

section NonSmallContinuumSpectrum
universe u v w w'

private lemma continuum_le_of_continuum_le_mul_aleph0 {κ : Cardinal.{w}}
    (h : (𝔠 : Cardinal.{w}) ≤ κ * ℵ₀) : (𝔠 : Cardinal.{w}) ≤ κ := by
  rcases le_or_gt ℵ₀ κ with hinf | hfin
  · rwa [(Cardinal.mul_eq_max hinf le_rfl).trans (max_eq_left hinf)] at h
  · exfalso
    have hle : κ * ℵ₀ ≤ ℵ₀ :=
      (mul_le_mul' hfin.le le_rfl).trans (Cardinal.mul_eq_self le_rfl).le
    exact not_lt_of_ge (h.trans hle) Cardinal.aleph0_lt_continuum

private lemma isomorphismSpectrum_aleph0_le_continuum_aux {L : Language.{u, v}}
    [Countable L.Symbols] (T : L.Theory) :
    PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) ≤ 𝔠 :=
  (T.isomorphismSpectrum_aleph0_le_aleph_one_or_eq_continuum).elim
    (fun hle ↦ hle.trans Cardinal.aleph_one_le_continuum) le_of_eq

namespace FirstOrder.Language
section PolishTypeSpace
variable {L : Language.{u, v}} {T : L.Theory} {α : Type w}
namespace Theory.CompleteType
/-- Over `[Countable L.Symbols]` and `[Countable α]`, `T.CompleteType α` is a Polish space. -/
scoped instance instPolishSpace [Countable L.Symbols] [Countable α] :
    PolishSpace (T.CompleteType α) := by
  classical
  let f : T.CompleteType α → (L[[α]].Sentence → ℕ) := fun p φ ↦ if φ ∈ p then 1 else 0
  have hcont : Continuous f := by
    refine continuous_pi fun φ ↦ continuous_def.mpr fun s _ ↦ ?_
    have heq : (fun p : T.CompleteType α ↦ if φ ∈ p then (1 : ℕ) else 0) ⁻¹' s =
        (if (1 : ℕ) ∈ s then T.typesWith φ else ∅) ∪
          (if (0 : ℕ) ∈ s then (T.typesWith φ)ᶜ else ∅) := by
      ext p
      by_cases hp : φ ∈ p <;> by_cases h1 : (1 : ℕ) ∈ s <;> by_cases h0 : (0 : ℕ) ∈ s <;>
        simp [hp, h1, h0]
    rw [heq]; refine IsOpen.union ?_ ?_
    · split_ifs; exacts [_root_.CompleteType.isOpen_typesWith φ, isOpen_empty]
    · split_ifs; exacts [(_root_.CompleteType.isClosed_typesWith φ).isOpen_compl, isOpen_empty]
  have hinj : Function.Injective f := fun p q hpq ↦ SetLike.ext fun φ ↦ by
    have hφ := congrFun hpq φ; dsimp only [f] at hφ
    by_cases hp : φ ∈ p <;> by_cases hq : φ ∈ q <;> simp_all
  exact (hcont.isClosedEmbedding hinj).polishSpace

/-- Over `[Countable L.Symbols]` and `[Countable α]`, `#(T.CompleteType α) ≤ 𝔠`. -/
theorem card_le_continuum [Countable L.Symbols] [Countable α] : #(T.CompleteType α) ≤ 𝔠 :=
  TauCeti.mk_le_continuum_of_secondCountableTopology (T.CompleteType α)

/-- Over `[Countable L.Symbols]` and `[Countable α]`, any uncountable `T.CompleteType α` admits a
continuous injection from Cantor space `ℕ → Bool`. -/
theorem exists_nat_bool_injection_of_not_countable [Countable L.Symbols] [Countable α]
    (hunc : ¬ Countable (T.CompleteType α)) :
    ∃ f : (ℕ → Bool) → T.CompleteType α, Continuous f ∧ Function.Injective f := by
  have hunc_univ : ¬ (Set.univ : Set (T.CompleteType α)).Countable :=
    fun hc ↦ hunc (countable_univ_iff.mp hc)
  obtain ⟨f, _, hcf, hif⟩ := isClosed_univ.exists_nat_bool_injection_of_not_countable hunc_univ
  exact ⟨f, hcf, hif⟩

/-- Over `[Countable L.Symbols]` and `[Countable α]`, if `¬ Countable (T.CompleteType α)`, then
`#(T.CompleteType α) = 𝔠`. -/
theorem card_eq_continuum_of_not_countable [Countable L.Symbols] [Countable α]
    (hunc : ¬ Countable (T.CompleteType α)) : #(T.CompleteType α) = 𝔠 := by
  refine le_antisymm card_le_continuum ?_
  obtain ⟨f, -, hf⟩ := exists_nat_bool_injection_of_not_countable hunc
  simpa only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.two_power_aleph0,
    Cardinal.lift_continuum, Cardinal.lift_id'.{max u v w, 0}] using
    Cardinal.lift_mk_le_lift_mk_of_injective hf

/-- Over `[Countable L.Symbols]` and `[Countable α]`, `T.CompleteType α` is countable or has
cardinality `𝔠`. -/
theorem countable_or_card_eq_continuum [Countable L.Symbols] [Countable α] :
    Countable (T.CompleteType α) ∨ #(T.CompleteType α) = 𝔠 :=
  (Classical.em (Countable (T.CompleteType α))).imp_right card_eq_continuum_of_not_countable
end Theory.CompleteType
end PolishTypeSpace

section RealizedTypesOnCarrierModels
open PaperLib.FirstOrder.Language.Theory
  (CarrierModel CarrierModelClasses carrierModelIsoSetoid
    card_carrierModelClasses_eq_isomorphismSpectrum isomorphismSpectrum
    isomorphismSpectrum_pos_iff_exists_structure)
variable {L : Language.{u, v}} {T : L.Theory}
/-- Set of complete `α`-types over `T` realized in `S : CarrierModel T V`. -/
def Theory.CarrierModel.realizedTypes {V : Type w} (S : CarrierModel T V) (α : Type w') :
    Set (T.CompleteType α) := @Theory.realizedTypes L T V S.1 S.nonempty S.is_model α

/-- Definitional unfolding of `CarrierModel.realizedTypes`. -/
theorem Theory.CarrierModel.realizedTypes_def {V : Type w} (S : CarrierModel T V) (α : Type w') :
    Theory.CarrierModel.realizedTypes S α =
      @Theory.realizedTypes L T V S.1 S.nonempty S.is_model α := rfl

@[simp, grind =] theorem Theory.CarrierModel.mem_realizedTypes_iff {V : Type w}
    (S : CarrierModel T V) {α : Type w'} {p : T.CompleteType α} :
    p ∈ Theory.CarrierModel.realizedTypes S α ↔
      ∃ v : α → V, @Theory.typeOf L T α V S.1 S.nonempty S.is_model v = p := Iff.rfl

/-- Isomorphic fixed-carrier models on `V` realize the same set of complete `α`-types. -/
theorem Theory.CarrierModel.realizedTypes_eq_of_equiv {V : Type w} {S₁ S₂ : CarrierModel T V}
    (e : @Language.Equiv L V V S₁.1 S₂.1) (α : Type w') :
    Theory.CarrierModel.realizedTypes S₁ α = Theory.CarrierModel.realizedTypes S₂ α := by
  have hsub {A B : CarrierModel T V} (g : @Language.Equiv L V V A.1 B.1) :
      Theory.CarrierModel.realizedTypes A α ⊆ Theory.CarrierModel.realizedTypes B α := by
    rintro _ ⟨v, rfl⟩; refine ⟨g ∘ v, SetLike.ext fun σ ↦ ?_⟩
    obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ
    rw [@Theory.CompleteType.formula_mem_typeOf L T α V A.1 A.nonempty A.is_model v ψ,
      @Theory.CompleteType.formula_mem_typeOf L T α V B.1 B.nonempty B.is_model (g ∘ v) ψ]
    exact @ElementaryEmbedding.map_formula L V V A.1 B.1
      (@Language.Equiv.toElementaryEmbedding L V V A.1 B.1 g) α ψ v
  exact Subset.antisymm (hsub e) (hsub (@Language.Equiv.symm L V V S₁.1 S₂.1 e))

/-- Isomorphism-invariant set of complete `α`-types realized in `q : CarrierModelClasses T V`. -/
def Theory.CarrierModelClasses.realizedTypes {V : Type w} (q : CarrierModelClasses T V)
    (α : Type w') : Set (T.CompleteType α) :=
  Quotient.lift (s := carrierModelIsoSetoid T V)
    (fun S ↦ Theory.CarrierModel.realizedTypes S α)
    (fun _ _ ⟨e⟩ ↦ Theory.CarrierModel.realizedTypes_eq_of_equiv e α) q

/-- Definitional unfolding of `CarrierModelClasses.realizedTypes`. -/
theorem Theory.CarrierModelClasses.realizedTypes_def {V : Type w} (q : CarrierModelClasses T V)
    (α : Type w') :
    Theory.CarrierModelClasses.realizedTypes q α =
      Quotient.lift (s := carrierModelIsoSetoid T V)
        (fun S ↦ Theory.CarrierModel.realizedTypes S α)
        (fun _ _ ⟨e⟩ ↦ Theory.CarrierModel.realizedTypes_eq_of_equiv e α) q := rfl

@[simp, grind =] theorem Theory.CarrierModelClasses.realizedTypes_mk {V : Type w}
    (S : CarrierModel T V) (α : Type w') :
    Theory.CarrierModelClasses.realizedTypes (CarrierModelClasses.mk S) α =
      Theory.CarrierModel.realizedTypes S α := rfl

/-- Every class on `[Countable V]` realizes countably many `α`-types for `[Finite α]`. -/
theorem Theory.CarrierModelClasses.countable_realizedTypes {V : Type w} [Countable V]
    {α : Type w'} [Finite α] (q : CarrierModelClasses T V) :
    (Theory.CarrierModelClasses.realizedTypes q α).Countable :=
  Quotient.inductionOn q fun S ↦
    Set.countable_range (@Theory.typeOf L T α V S.1 S.nonempty S.is_model)

/-- On any countable `V : Type w`, each isomorphism class realizes at most `ℵ₀` complete
`n`-types. -/
theorem Theory.CarrierModelClasses.card_realizedTypes_fin_le_aleph0 {V : Type w} [Countable V]
    (q : CarrierModelClasses T V) (n : ℕ) :
    #(Theory.CarrierModelClasses.realizedTypes q (Fin n)) ≤ ℵ₀ := by
  have _ : Countable (Theory.CarrierModelClasses.realizedTypes q (Fin n)) :=
    (Theory.CarrierModelClasses.countable_realizedTypes q).to_subtype
  exact Cardinal.mk_le_aleph0

/-- Over `[Countable L.Symbols]`, if `T` is complete with an infinite model `M₀`, then every
`p : T.CompleteType α` (`[Countable α]`) is realized in some `S : CarrierModel T ℕ`. -/
theorem Theory.IsComplete.exists_carrierModel_nat_mem_realizedTypes [Countable L.Symbols]
    {α : Type w} [Countable α] {T : L.Theory} (hT : T.IsComplete) (M₀ : Type w') [L.Structure M₀]
    [M₀ ⊨ T] [Infinite M₀] (p : T.CompleteType α) :
    ∃ S : CarrierModel T ℕ, p ∈ Theory.CarrierModel.realizedTypes S α := by
  obtain ⟨N, v, rfl⟩ := T.exists_modelType_is_realized_in p
  have hEE : M₀ ≅[L] N := hT.models_elementarily_equivalent M₀ N
  have _ : Infinite N := not_finite_iff_infinite.mp fun hf ↦
    not_finite_iff_infinite.mpr ‹Infinite M₀›
      ((PaperLib.FirstOrder.Language.ElementarilyEquivalent.finite_iff hEE).mpr hf)
  have _ : Countable (Set.range v) := (Set.countable_range v).to_subtype
  have hcard_range : Cardinal.lift.{0} #(Set.range v) ≤
      Cardinal.lift.{max u v w} (ℵ₀ : Cardinal.{0}) := by
    simp only [Cardinal.lift_uzero, Cardinal.lift_aleph0, Cardinal.mk_le_aleph0]
  have hcard_L : Cardinal.lift.{0} L.card ≤ Cardinal.lift.{max u v} (ℵ₀ : Cardinal.{0}) := by
    simp only [Cardinal.lift_uzero, Cardinal.lift_aleph0]; exact Cardinal.mk_le_aleph0
  have hcard_N : Cardinal.lift.{max u v w} (ℵ₀ : Cardinal.{0}) ≤ Cardinal.lift.{0} #N := by
    simp only [Cardinal.lift_uzero, Cardinal.lift_aleph0, Cardinal.aleph0_le_mk]
  obtain ⟨E, hvE, hEcard⟩ := exists_elementarySubstructure_card_eq L
    (Set.range v) (ℵ₀ : Cardinal.{0}) le_rfl hcard_range hcard_L hcard_N
  rw [← Cardinal.mk_nat] at hEcard; obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp hEcard
  let SE : L.Structure ℕ := e.inducedStructure
  have hSET : @Theory.Model L ℕ SE T := @StrongHomClass.theory_model L E ℕ _ SE T _ _ _
    e.inducedStructureEquiv ((E.subtype.theory_model_iff T).mpr N.is_model)
  let vE : α → E := fun i ↦ ⟨v i, hvE ⟨i, rfl⟩⟩
  refine ⟨⟨SE, inferInstance, hSET⟩, ⟨e ∘ vE, SetLike.ext fun σ ↦ ?_⟩⟩
  obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ
  rw [@Theory.CompleteType.formula_mem_typeOf L T α ℕ SE inferInstance hSET (e ∘ vE) ψ,
    Theory.CompleteType.formula_mem_typeOf]
  exact (@ElementaryEmbedding.map_formula L E ℕ _ SE
    (@Language.Equiv.toElementaryEmbedding L E ℕ _ SE e.inducedStructureEquiv) α ψ vE).trans
    (E.subtype.map_formula ψ vE).symm

/-- Over `[Countable L.Symbols]`, if `T` is complete with an infinite model `M₀`, then the realized
type sets of `CarrierModelClasses T ℕ` cover `T.CompleteType α` for every `[Countable α]`. -/
theorem Theory.IsComplete.iUnion_realizedTypes_carrierModelClasses_nat [Countable L.Symbols]
    {α : Type w} [Countable α] {T : L.Theory} (hT : T.IsComplete) (M₀ : Type w') [L.Structure M₀]
    [M₀ ⊨ T] [Infinite M₀] :
    (⋃ q : CarrierModelClasses T ℕ, Theory.CarrierModelClasses.realizedTypes q α) = Set.univ :=
  eq_univ_iff_forall.mpr fun p ↦
    let ⟨S, hpS⟩ := hT.exists_carrierModel_nat_mem_realizedTypes M₀ p
    mem_iUnion.mpr ⟨CarrierModelClasses.mk S, hpS⟩

/-- Over `[Countable L.Symbols]`, if `T` is complete with an infinite model `M₀` and
`¬ Countable (T.CompleteType (Fin n))`, then `isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) = 𝔠`. -/
theorem Theory.IsComplete.isomorphismSpectrum_aleph0_eq_continuum_of_not_countable_completeType
    [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete) (M₀ : Type w') [L.Structure M₀]
    [M₀ ⊨ T] [Infinite M₀] {n : ℕ} (hunc : ¬ Countable (T.CompleteType (Fin n))) :
    isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) = 𝔠 := by
  refine le_antisymm (isomorphismSpectrum_aleph0_le_continuum_aux T) ?_
  have hcov := hT.iUnion_realizedTypes_carrierModelClasses_nat (α := Fin n) M₀
  have hsurj : Function.Surjective
      (fun x : Σ q : CarrierModelClasses T ℕ,
          Theory.CarrierModelClasses.realizedTypes q (Fin n) ↦ x.2.1) := fun p ↦
    let ⟨q, hpq⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ p); ⟨⟨q, ⟨p, hpq⟩⟩, rfl⟩
  have hcont : #(T.CompleteType (Fin n)) = 𝔠 :=
    Theory.CompleteType.card_eq_continuum_of_not_countable hunc
  have hmul : (𝔠 : Cardinal.{max u v}) ≤ isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) * ℵ₀ := by
    calc (𝔠 : Cardinal.{max u v}) = #(T.CompleteType (Fin n)) := hcont.symm
      _ ≤ #(Σ q : CarrierModelClasses T ℕ,
              Theory.CarrierModelClasses.realizedTypes q (Fin n)) :=
          Cardinal.mk_le_of_surjective hsurj
      _ = Cardinal.sum
            (fun q : CarrierModelClasses T ℕ ↦
              #(Theory.CarrierModelClasses.realizedTypes q (Fin n))) :=
          Cardinal.mk_sigma _
      _ ≤ Cardinal.sum (fun _ : CarrierModelClasses T ℕ ↦ (ℵ₀ : Cardinal.{max u v})) :=
          Cardinal.sum_le_sum _ _ fun q ↦
            Theory.CarrierModelClasses.card_realizedTypes_fin_le_aleph0 q n
      _ = #(CarrierModelClasses T ℕ) * ℵ₀ := by simp only [Cardinal.sum_const, Cardinal.lift_id]
      _ = isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) * ℵ₀ := by
          rw [card_carrierModelClasses_eq_isomorphismSpectrum T Cardinal.mk_nat]
  exact continuum_le_of_continuum_le_mul_aleph0 hmul

/-- Over `[Countable L.Symbols]`, if `T` is complete with an infinite model `M₀` and `¬ T.IsSmall`,
then `isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) = 𝔠`. -/
theorem Theory.IsComplete.isomorphismSpectrum_aleph0_eq_continuum_of_not_isSmall
    [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete) (M₀ : Type w') [L.Structure M₀]
    [M₀ ⊨ T] [Infinite M₀] (hns : ¬ T.IsSmall) :
    isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) = 𝔠 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ¬ Countable (T.CompleteType (Fin n)) :=
    by_contra fun hall ↦ hns fun n ↦ Classical.not_not.mp fun hn ↦ hall ⟨n, hn⟩
  exact hT.isomorphismSpectrum_aleph0_eq_continuum_of_not_countable_completeType M₀ hn

/-- Existential infinite-model entry point for `¬ T.IsSmall → I(T, ℵ₀) = 𝔠`. -/
theorem Theory.IsComplete.isomorphismSpectrum_aleph0_eq_continuum_of_exists_infinite
    [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete)
    (hinf : ∃ (M : Type w') (_ : L.Structure M), M ⊨ T ∧ Infinite M) (hns : ¬ T.IsSmall) :
    isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) = 𝔠 :=
  let ⟨M, _, _, _⟩ := hinf; hT.isomorphismSpectrum_aleph0_eq_continuum_of_not_isSmall M hns

/-- Spectrum-positivity entry point for `¬ T.IsSmall → I(T, ℵ₀) = 𝔠`. -/
theorem Theory.IsComplete.isomorphismSpectrum_aleph0_eq_continuum_of_pos_of_not_isSmall
    [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete)
    (hpos : 0 < isomorphismSpectrum T (ℵ₀ : Cardinal.{0})) (hns : ¬ T.IsSmall) :
    isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) = 𝔠 := by
  obtain ⟨M, _, _, _, hMcard⟩ := isomorphismSpectrum_pos_iff_exists_structure.mp hpos
  have _ : Infinite M := Cardinal.infinite_iff.mpr (by rw [hMcard])
  exact hT.isomorphismSpectrum_aleph0_eq_continuum_of_not_isSmall M hns

/-- For `[Infinite M]` over `[Countable L.Symbols]`, `¬ (L.completeTheory M).IsSmall` implies
`isomorphismSpectrum (L.completeTheory M) (ℵ₀ : Cardinal.{0}) = 𝔠`. -/
theorem isomorphismSpectrum_completeTheory_aleph0_eq_continuum_of_not_isSmall
    [Countable L.Symbols] {M : Type w'} [L.Structure M] [Infinite M]
    (hns : ¬ (L.completeTheory M).IsSmall) :
    isomorphismSpectrum (L.completeTheory M) (ℵ₀ : Cardinal.{0}) = 𝔠 :=
  (completeTheory.isComplete L M).isomorphismSpectrum_aleph0_eq_continuum_of_not_isSmall M hns

/-- Over `[Countable L.Symbols]`, if `T` is complete with an infinite model `M₀` and
`isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) < 𝔠`, then `T.IsSmall`. -/
theorem Theory.IsComplete.isSmall_of_isomorphismSpectrum_aleph0_lt_continuum [Countable L.Symbols]
    {T : L.Theory} (hT : T.IsComplete) (M₀ : Type w') [L.Structure M₀] [M₀ ⊨ T] [Infinite M₀]
    (hlt : isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) < 𝔠) : T.IsSmall :=
  by_contra fun hns ↦ hlt.ne (hT.isomorphismSpectrum_aleph0_eq_continuum_of_not_isSmall M₀ hns)

/-- Spectrum-positivity contrapositive for `I(T, ℵ₀) < 𝔠 → T.IsSmall`. -/
theorem Theory.IsComplete.isSmall_of_pos_of_isomorphismSpectrum_aleph0_lt_continuum
    [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete)
    (hpos : 0 < isomorphismSpectrum T (ℵ₀ : Cardinal.{0}))
    (hlt : isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) < 𝔠) : T.IsSmall :=
  by_contra fun hns ↦
    hlt.ne (hT.isomorphismSpectrum_aleph0_eq_continuum_of_pos_of_not_isSmall hpos hns)

/-- Over `[Countable L.Symbols]`, if `T` is complete with an infinite model `M₀` and
`isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) < 𝔠`, then `T.CompleteType (Fin 2)` is countable. -/
theorem Theory.IsComplete.countable_completeType_fin_two_of_isomorphismSpectrum_aleph0_lt_continuum
    [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete) (M₀ : Type w') [L.Structure M₀]
    [M₀ ⊨ T] [Infinite M₀] (hlt : isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) < 𝔠) :
    Countable (T.CompleteType (Fin 2)) :=
  (hT.isSmall_of_isomorphismSpectrum_aleph0_lt_continuum M₀ hlt) 2

/-- For `[Infinite M]` over `[Countable L.Symbols]`, `isomorphismSpectrum (L.completeTheory M) ℵ₀
< 𝔠` implies `(L.completeTheory M).IsSmall`. -/
theorem isSmall_completeTheory_of_isomorphismSpectrum_aleph0_lt_continuum [Countable L.Symbols]
    {M : Type w'} [L.Structure M] [Infinite M]
    (hlt : isomorphismSpectrum (L.completeTheory M) (ℵ₀ : Cardinal.{0}) < 𝔠) :
    (L.completeTheory M).IsSmall :=
  (completeTheory.isComplete L M).isSmall_of_isomorphismSpectrum_aleph0_lt_continuum M hlt

/-- For `[Infinite M]` over `[Countable L.Symbols]`, if
`isomorphismSpectrum (L.completeTheory M) ℵ₀ < 𝔠`, then
`(L[[({c} : Set M)]].completeTheory M).CompleteType (Fin 1)` is countable. -/
theorem countable_completeType_singleton_of_isomorphismSpectrum_aleph0_lt_continuum
    [Countable L.Symbols] {M : Type w'} [L.Structure M] [Infinite M]
    (hlt : isomorphismSpectrum (L.completeTheory M) (ℵ₀ : Cardinal.{0}) < 𝔠) (c : M) :
    Countable ((L[[({c} : Set M)]].completeTheory M).CompleteType (Fin 1)) :=
  countable_completeType_singleton_of_countable_fin_two
    ((isSmall_completeTheory_of_isomorphismSpectrum_aleph0_lt_continuum hlt) 2) c
end RealizedTypesOnCarrierModels
end FirstOrder.Language
end NonSmallContinuumSpectrum

/-! ### 4. Parameter-Naming Countable Spectrum Inequality -/

section ParameterNamingSpectrum
universe u v w w'
namespace FirstOrder.Language
open PaperLib.FirstOrder.Language.Theory (isomorphismSpectrum)
namespace Theory
open PaperLib.FirstOrder.Language.Theory
  (CarrierModel CarrierModelClasses carrierModelIsoSetoid carrierModelEquivOfEquiv
    card_carrierModelClasses_eq_isomorphismSpectrum)

/-- Canonical `L`-reduct of `S : CarrierModel T' V` when `(L.lhomWithConstants α).onTheory T ⊆ T'`.
-/
def reductCarrierModel {L : Language.{u, v}} {α : Type w} {T : L.Theory} {T' : L[[α]].Theory}
    (hsub : (L.lhomWithConstants α).onTheory T ⊆ T') {V : Type w'} (S : CarrierModel T' V) :
    CarrierModel T V :=
  let _ : L[[α]].Structure V := S.1
  ⟨@LHom.reduct L L[[α]] (L.lhomWithConstants α) V S.1, S.nonempty,
    (@LHom.onTheory_model L L[[α]] V (@LHom.reduct L L[[α]] (L.lhomWithConstants α) V S.1) S.1
      (L.lhomWithConstants α) (@LHom.isExpansionOn_reduct L L[[α]] (L.lhomWithConstants α) V S.1)
      T).mp (Theory.Model.mono S.is_model hsub)⟩

/-- Definitional unfolding of `reductCarrierModel`. -/
theorem reductCarrierModel_def {L : Language.{u, v}} {α : Type w} {T : L.Theory}
    {T' : L[[α]].Theory} (hsub : (L.lhomWithConstants α).onTheory T ⊆ T') {V : Type w'}
    (S : CarrierModel T' V) :
    reductCarrierModel hsub S =
      let _ : L[[α]].Structure V := S.1
      ⟨@LHom.reduct L L[[α]] (L.lhomWithConstants α) V S.1, S.nonempty,
        (@LHom.onTheory_model L L[[α]] V (@LHom.reduct L L[[α]] (L.lhomWithConstants α) V S.1) S.1
          (L.lhomWithConstants α)
          (@LHom.isExpansionOn_reduct L L[[α]] (L.lhomWithConstants α) V S.1) T).mp
          (Theory.Model.mono S.is_model hsub)⟩ := rfl

@[simp, grind =] theorem reductCarrierModel_fst {L : Language.{u, v}} {α : Type w} {T : L.Theory}
    {T' : L[[α]].Theory} (hsub : (L.lhomWithConstants α).onTheory T ⊆ T') {V : Type w'}
    (S : CarrierModel T' V) :
    (reductCarrierModel hsub S).1 = @LHom.reduct L L[[α]] (L.lhomWithConstants α) V S.1 := rfl

/-- Taking the `L`-reduct preserves first-order isomorphism on `V`. -/
theorem nonempty_reduct_equiv_of_withConstants_equiv {L : Language.{u, v}} {α : Type w}
    {V : Type w'} {S₁ S₂ : L[[α]].Structure V} (h : Nonempty (@Language.Equiv L[[α]] V V S₁ S₂)) :
    Nonempty (@Language.Equiv L V V (@LHom.reduct L L[[α]] (L.lhomWithConstants α) V S₁)
      (@LHom.reduct L L[[α]] (L.lhomWithConstants α) V S₂)) :=
  let ⟨e⟩ := h
  ⟨@Language.Equiv.mk L V V (@LHom.reduct L L[[α]] (L.lhomWithConstants α) V S₁)
    (@LHom.reduct L L[[α]] (L.lhomWithConstants α) V S₂)
    (@Language.Equiv.toEquiv L[[α]] V V S₁ S₂ e)
    (fun f xs ↦ @Language.Equiv.map_fun' L[[α]] V V S₁ S₂ e _ (Sum.inl f) xs)
    (fun R xs ↦ @Language.Equiv.map_rel' L[[α]] V V S₁ S₂ e _ (Sum.inl R) xs)⟩

/-- Canonical `L`-reduct map `CarrierModelClasses T' V → CarrierModelClasses T V`. -/
def reductCarrierModelClasses {L : Language.{u, v}} {α : Type w} {T : L.Theory}
    {T' : L[[α]].Theory} (hsub : (L.lhomWithConstants α).onTheory T ⊆ T') {V : Type w'} :
    CarrierModelClasses T' V → CarrierModelClasses T V :=
  Quotient.map (sa := carrierModelIsoSetoid T' V) (sb := carrierModelIsoSetoid T V)
    (reductCarrierModel hsub) fun _ _ h ↦ nonempty_reduct_equiv_of_withConstants_equiv h

/-- Definitional unfolding of `reductCarrierModelClasses`. -/
theorem reductCarrierModelClasses_def {L : Language.{u, v}} {α : Type w} {T : L.Theory}
    {T' : L[[α]].Theory} (hsub : (L.lhomWithConstants α).onTheory T ⊆ T') {V : Type w'} :
    reductCarrierModelClasses (V := V) hsub =
      Quotient.map (sa := carrierModelIsoSetoid T' V) (sb := carrierModelIsoSetoid T V)
        (reductCarrierModel hsub) (fun _ _ h ↦ nonempty_reduct_equiv_of_withConstants_equiv h) :=
  rfl

@[simp, grind =] theorem reductCarrierModelClasses_mk {L : Language.{u, v}} {α : Type w}
    {T : L.Theory} {T' : L[[α]].Theory} (hsub : (L.lhomWithConstants α).onTheory T ⊆ T')
    {V : Type w'} (S : CarrierModel T' V) :
    reductCarrierModelClasses hsub (CarrierModelClasses.mk S) =
      CarrierModelClasses.mk (reductCarrierModel hsub S) := rfl

private lemma reduct_inducedStructure_eq_of_equiv {L : Language.{u, v}} {α : Type w} {V : Type w'}
    (S : L[[α]].Structure V) (S₀ : L.Structure V)
    (e : @Language.Equiv L V V (@LHom.reduct L L[[α]] (L.lhomWithConstants α) V S) S₀) :
    @LHom.reduct L L[[α]] (L.lhomWithConstants α) V
      (@_root_.Equiv.inducedStructure L[[α]] V V S
        (@Language.Equiv.toEquiv L V V
          (@LHom.reduct L L[[α]] (L.lhomWithConstants α) V S) S₀ e)) = S₀ := by
  let S_red : L.Structure V := @LHom.reduct L L[[α]] (L.lhomWithConstants α) V S
  let g : V ≃ V := @Language.Equiv.toEquiv L V V S_red S₀ e
  apply Structure.ext
  · funext n f xs
    have hm := @Language.Equiv.map_fun' L V V S_red S₀ e n f (g.symm ∘ xs)
    exact hm.trans (congrArg (S₀.funMap f) (funext fun i ↦ g.apply_symm_apply (xs i)))
  · funext n R xs; apply propext
    have hm := (@Language.Equiv.map_rel' L V V S_red S₀ e n R (g.symm ∘ xs)).symm
    exact hm.trans (iff_of_eq (congrArg (S₀.RelMap R) (funext fun i ↦ g.apply_symm_apply (xs i))))

private lemma eq_of_reduct_eq_and_constants_eq {L : Language.{u, v}} {α : Type w} {V : Type w'}
    {S₁ S₂ : L[[α]].Structure V}
    (hred : @LHom.reduct L L[[α]] (L.lhomWithConstants α) V S₁ =
      @LHom.reduct L L[[α]] (L.lhomWithConstants α) V S₂)
    (hcon : ∀ a : α, @Structure.funMap L[[α]] V S₁ 0 (Sum.inr a) Fin.elim0 =
      @Structure.funMap L[[α]] V S₂ 0 (Sum.inr a) Fin.elim0) : S₁ = S₂ := by
  apply Structure.ext
  · funext n f xs; cases f with
    | inl f₀ =>
      change (@LHom.reduct L L[[α]] (L.lhomWithConstants α) V S₁).funMap f₀ xs =
        (@LHom.reduct L L[[α]] (L.lhomWithConstants α) V S₂).funMap f₀ xs
      rw [hred]
    | inr c => cases n with
      | zero => rw [Subsingleton.elim xs Fin.elim0]; exact hcon c
      | succ _ => exact PEmpty.elim c
  · funext n R xs; cases R with
    | inl R₀ =>
      change (@LHom.reduct L L[[α]] (L.lhomWithConstants α) V S₁).RelMap R₀ xs =
        (@LHom.reduct L L[[α]] (L.lhomWithConstants α) V S₂).RelMap R₀ xs
      rw [hred]
    | inr r => exact isEmptyElim r

/-- **Finite-Constant Countable Spectrum Inequality**: for `[Finite α]` and
`(L.lhomWithConstants α).onTheory T ⊆ T'`,
`isomorphismSpectrum T' (ℵ₀ : Cardinal.{0}) ≤ Cardinal.lift.{w} (isomorphismSpectrum T ℵ₀) * ℵ₀`.
-/
theorem isomorphismSpectrum_aleph0_le_lift_mul_aleph0_of_onTheory_subset {L : Language.{u, v}}
    {α : Type w} [Finite α] {T : L.Theory} {T' : L[[α]].Theory}
    (hsub : (L.lhomWithConstants α).onTheory T ⊆ T') :
    isomorphismSpectrum T' (ℵ₀ : Cardinal.{0}) ≤
      Cardinal.lift.{w} (isomorphismSpectrum T (ℵ₀ : Cardinal.{0})) * ℵ₀ := by
  let proj : CarrierModelClasses T' ℕ → CarrierModelClasses T ℕ := reductCarrierModelClasses hsub
  have hfiber : ∀ q₀ : CarrierModelClasses T ℕ,
      #{q : CarrierModelClasses T' ℕ // proj q = q₀} ≤ (ℵ₀ : Cardinal.{max (max u w) v}) := by
    intro q₀; let S₀ : CarrierModel T ℕ := Quotient.out q₀
    have hrep : ∀ q : {q : CarrierModelClasses T' ℕ // proj q = q₀},
        ∃ S' : CarrierModel T' ℕ, CarrierModelClasses.mk S' = q.1 ∧
          @LHom.reduct L L[[α]] (L.lhomWithConstants α) ℕ S'.1 = S₀.1 := by
      intro ⟨q, hq⟩; let S : CarrierModel T' ℕ := Quotient.out q
      have hmkS : CarrierModelClasses.mk S = q := Quotient.out_eq q
      have hprojS :
          CarrierModelClasses.mk (reductCarrierModel hsub S) = CarrierModelClasses.mk S₀ :=
        (congrArg proj hmkS).trans (hq.trans (Quotient.out_eq q₀).symm)
      obtain ⟨e⟩ := CarrierModelClasses.mk_eq_mk_iff.mp hprojS
      let g : ℕ ≃ ℕ := @Language.Equiv.toEquiv L ℕ ℕ (reductCarrierModel hsub S).1 S₀.1 e
      let S' : CarrierModel T' ℕ := carrierModelEquivOfEquiv T' g S
      have hisoS : Nonempty (@Language.Equiv L[[α]] ℕ ℕ S'.1 S.1) :=
        ⟨@Language.Equiv.symm L[[α]] ℕ ℕ S.1 S'.1
          (@_root_.Equiv.inducedStructureEquiv L[[α]] ℕ ℕ S.1 g)⟩
      exact ⟨S', (CarrierModelClasses.mk_eq_mk_iff.mpr hisoS).trans hmkS,
        reduct_inducedStructure_eq_of_equiv S.1 S₀.1 e⟩
    choose S' hS'_mk hS'_red using hrep
    let constVal : {q : CarrierModelClasses T' ℕ // proj q = q₀} → (α → ℕ) :=
      fun q a ↦ @Structure.funMap L[[α]] ℕ (S' q).1 0 (Sum.inr a) Fin.elim0
    have hinj : Function.Injective constVal := fun q₁ q₂ hcv ↦ Subtype.ext <| by
      rw [← hS'_mk q₁, ← hS'_mk q₂]
      exact congrArg CarrierModelClasses.mk (CarrierModel.ext (eq_of_reduct_eq_and_constants_eq
        ((hS'_red q₁).trans (hS'_red q₂).symm) (fun a ↦ congrFun hcv a)))
    have _ : Countable (α → ℕ) := inferInstance
    have _ : Countable {q : CarrierModelClasses T' ℕ // proj q = q₀} := hinj.countable
    exact Cardinal.mk_le_aleph0
  rw [← card_carrierModelClasses_eq_isomorphismSpectrum T' Cardinal.mk_nat,
    ← card_carrierModelClasses_eq_isomorphismSpectrum T Cardinal.mk_nat,
    Cardinal.mk_congr (_root_.Equiv.sigmaFiberEquiv proj).symm, Cardinal.mk_sigma]
  calc Cardinal.sum (fun q₀ : CarrierModelClasses T ℕ ↦ #{q // proj q = q₀})
      ≤ Cardinal.sum (fun _ : CarrierModelClasses T ℕ ↦ (ℵ₀ : Cardinal.{max (max u w) v})) :=
        Cardinal.sum_le_sum _ _ hfiber
    _ = Cardinal.lift.{max (max u w) v} #(CarrierModelClasses T ℕ) * ℵ₀ := by
        simp only [Cardinal.sum_const, Cardinal.lift_aleph0]
    _ = Cardinal.lift.{w} #(CarrierModelClasses T ℕ) * ℵ₀ := by
        congr 1; exact congrFun Cardinal.lift_umax.{max u v, w} #(CarrierModelClasses T ℕ)
end Theory

/-- Universe-polymorphic countable spectrum bound under naming a finite set `A : Set M`. -/
theorem isomorphismSpectrum_withConstants_aleph0_le_lift_mul_aleph0 {L : Language.{u, v}}
    {M : Type w} [L.Structure M] {A : Set M} (hA : A.Finite) :
    isomorphismSpectrum (L[[A]].completeTheory M) (ℵ₀ : Cardinal.{0}) ≤
      Cardinal.lift.{w} (isomorphismSpectrum (L.completeTheory M) (ℵ₀ : Cardinal.{0})) * ℵ₀ := by
  have _ : Finite A := hA.to_subtype
  exact Theory.isomorphismSpectrum_aleph0_le_lift_mul_aleph0_of_onTheory_subset
    (onTheory_lhomWithConstants_completeTheory_subset A)

/-- Same-universe countable spectrum bound under naming a finite set `A : Set M`. -/
theorem isomorphismSpectrum_withConstants_aleph0_le_mul_aleph0 {L : Language.{u, v}} {M : Type u}
    [L.Structure M] {A : Set M} (hA : A.Finite) :
    isomorphismSpectrum (L[[A]].completeTheory M) (ℵ₀ : Cardinal.{0}) ≤
      isomorphismSpectrum (L.completeTheory M) (ℵ₀ : Cardinal.{0}) * ℵ₀ := by
  have h := isomorphismSpectrum_withConstants_aleph0_le_lift_mul_aleph0 (L := L) hA
  rwa [Cardinal.lift_id'.{u, v}] at h

/-- Universe-polymorphic countable spectrum bound under naming a single parameter `c : M`. -/
theorem isomorphismSpectrum_singleton_aleph0_le_lift_mul_aleph0 {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (c : M) :
    isomorphismSpectrum (L[[({c} : Set M)]].completeTheory M) (ℵ₀ : Cardinal.{0}) ≤
      Cardinal.lift.{w} (isomorphismSpectrum (L.completeTheory M) (ℵ₀ : Cardinal.{0})) * ℵ₀ :=
  isomorphismSpectrum_withConstants_aleph0_le_lift_mul_aleph0 (finite_singleton c)

/-- Same-universe countable spectrum bound under naming a single parameter `c : M`. -/
theorem isomorphismSpectrum_singleton_aleph0_le_mul_aleph0 {L : Language.{u, v}} {M : Type u}
    [L.Structure M] (c : M) :
    isomorphismSpectrum (L[[({c} : Set M)]].completeTheory M) (ℵ₀ : Cardinal.{0}) ≤
      isomorphismSpectrum (L.completeTheory M) (ℵ₀ : Cardinal.{0}) * ℵ₀ :=
  isomorphismSpectrum_withConstants_aleph0_le_mul_aleph0 (finite_singleton c)

/-- Over `[Countable L.Symbols]`, if `A : Set M` is finite and
`isomorphismSpectrum (L[[A]].completeTheory M) ℵ₀ = 𝔠`, then
`isomorphismSpectrum (L.completeTheory M) ℵ₀ = 𝔠`. -/
theorem isomorphismSpectrum_aleph0_eq_continuum_of_withConstants_finite {L : Language.{u, v}}
    [Countable L.Symbols] {M : Type w} [L.Structure M] {A : Set M} (hA : A.Finite)
    (h : isomorphismSpectrum (L[[A]].completeTheory M) (ℵ₀ : Cardinal.{0}) = 𝔠) :
    isomorphismSpectrum (L.completeTheory M) (ℵ₀ : Cardinal.{0}) = 𝔠 := by
  refine le_antisymm (isomorphismSpectrum_aleph0_le_continuum_aux (L.completeTheory M)) ?_
  have hmul : (𝔠 : Cardinal.{max (max u w) v}) ≤
      Cardinal.lift.{w} (isomorphismSpectrum (L.completeTheory M) (ℵ₀ : Cardinal.{0})) * ℵ₀ :=
    h ▸ isomorphismSpectrum_withConstants_aleph0_le_lift_mul_aleph0 hA
  have hle := continuum_le_of_continuum_le_mul_aleph0 hmul
  have hcont : (𝔠 : Cardinal.{max (max u w) v}) =
      Cardinal.lift.{w} (𝔠 : Cardinal.{max u v}) := Cardinal.lift_continuum.symm
  rwa [hcont, Cardinal.lift_le] at hle

/-- Over `[Countable L.Symbols]`, if
`isomorphismSpectrum (L[[({c} : Set M)]].completeTheory M) ℵ₀ = 𝔠`, then
`isomorphismSpectrum (L.completeTheory M) ℵ₀ = 𝔠`. -/
theorem isomorphismSpectrum_aleph0_eq_continuum_of_withConstants_singleton {L : Language.{u, v}}
    [Countable L.Symbols] {M : Type w} [L.Structure M] {c : M}
    (h : isomorphismSpectrum (L[[({c} : Set M)]].completeTheory M) (ℵ₀ : Cardinal.{0}) = 𝔠) :
    isomorphismSpectrum (L.completeTheory M) (ℵ₀ : Cardinal.{0}) = 𝔠 :=
  isomorphismSpectrum_aleph0_eq_continuum_of_withConstants_finite (finite_singleton c) h
end FirstOrder.Language
end ParameterNamingSpectrum

/-! ### 5. Nontrivial Positive and Negative Benchmark Witnesses -/

section BenchmarkWitnesses
namespace FirstOrder.Language
open PaperLib.FirstOrder.Language.Theory (isomorphismSpectrum isomorphismSpectrum_eq_one_iff)
section EmptyNatWitness
attribute [local instance] Language.emptyStructure
/-- `Language.empty.completeTheory ℕ` is $\aleph_0$-categorical (`isomorphismSpectrum ℵ₀ = 1`). -/
theorem isomorphismSpectrum_completeTheory_empty_nat_aleph0 :
    isomorphismSpectrum (Language.empty.completeTheory ℕ) (ℵ₀ : Cardinal.{0}) = 1 :=
  isomorphismSpectrum_eq_one_iff.mpr
    ⟨Cardinal.empty_theory_categorical ℵ₀ (Language.empty.completeTheory ℕ),
      ⟨Theory.ModelType.of (Language.empty.completeTheory ℕ) ℕ, Cardinal.mk_nat⟩⟩

/-- `Language.empty.completeTheory ℕ` (`Nontrivial ℕ`, `Infinite ℕ`) is small. -/
theorem isSmall_completeTheory_empty_nat : (Language.empty.completeTheory ℕ).IsSmall := by
  refine isSmall_completeTheory_of_isomorphismSpectrum_aleph0_lt_continuum ?_
  rw [isomorphismSpectrum_completeTheory_empty_nat_aleph0]
  exact Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum
end EmptyNatWitness
end FirstOrder.Language

namespace FirstOrder.Language
open TauCeti
open PaperLib.FirstOrder.Language.Theory (isomorphismSpectrum)
/-- Countable symbol instance for `TauCeti.natPredicateLanguage`. -/
scoped instance instCountableSymbolsNatPredicateLanguage :
    Countable natPredicateLanguage.Symbols := by
  have _ : IsEmpty (Σ k, natPredicateLanguage.Functions k) := ⟨fun ⟨_, f⟩ ↦ Empty.elim f⟩
  exact @instCountableSum _ _ inferInstance inferInstance

/-- Canonical `natPredicateLanguage`-structure on `Set ℕ` where `pred i` holds at `S` iff `i ∈ S`.
-/
@[instance_reducible]
def natPredicateSetStructure : natPredicateLanguage.Structure (Set ℕ) where
  RelMap | .pred i => fun xs ↦ i ∈ xs 0

@[simp, grind =] theorem relMap_natPredicateSetStructure (i : ℕ) (xs : Fin 1 → Set ℕ) :
    @Structure.RelMap natPredicateLanguage (Set ℕ) natPredicateSetStructure 1
      (NatPredicateRel.pred i) xs ↔ i ∈ xs 0 := Iff.rfl

section NatPredicateSetWitness
attribute [local instance] natPredicateSetStructure
attribute [local instance] instCountableSymbolsNatPredicateLanguage
/-- The space of complete $1$-types of `Set ℕ` over `natPredicateLanguage` is uncountable. -/
theorem not_countable_completeType_natPredicate_set_nat :
    ¬ Countable ((natPredicateLanguage.completeTheory (Set ℕ)).CompleteType (Fin 1)) := by
  let T₀ := natPredicateLanguage.completeTheory (Set ℕ)
  have hinj : Function.Injective (fun S : Set ℕ ↦ T₀.typeOf (fun _ : Fin 1 ↦ S)) := by
    intro S₁ S₂ hEq; ext i
    let φi : natPredicateLanguage.Formula (Fin 1) :=
      BoundedFormula.rel (NatPredicateRel.pred i : natPredicateLanguage.Relations 1)
        (fun _ ↦ Term.var (Sum.inl 0))
    have hmem (S : Set ℕ) :
        Formula.equivSentence φi ∈ T₀.typeOf (fun _ : Fin 1 ↦ S) ↔ i ∈ S :=
      Theory.CompleteType.formula_mem_typeOf
    have h₁ := hmem S₁; have h₂ := hmem S₂
    rw [dsimp% hEq] at h₁; exact h₁.symm.trans h₂
  intro hcnt; have _ : Countable (Set ℕ) := hinj.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_injective (Function.surjInv hf)
    (Function.LeftInverse.injective (Function.rightInverse_surjInv hf))

/-- `natPredicateLanguage.completeTheory (Set ℕ)` is not small. -/
theorem not_isSmall_completeTheory_natPredicate_set_nat :
    ¬ (natPredicateLanguage.completeTheory (Set ℕ)).IsSmall :=
  fun h ↦ not_countable_completeType_natPredicate_set_nat (h 1)

/-- The space of complete $1$-types of `Set ℕ` over `natPredicateLanguage` has cardinality `𝔠`. -/
theorem card_completeType_natPredicate_set_nat :
    #((natPredicateLanguage.completeTheory (Set ℕ)).CompleteType (Fin 1)) = 𝔠 :=
  Theory.CompleteType.card_eq_continuum_of_not_countable
    not_countable_completeType_natPredicate_set_nat

/-- `natPredicateLanguage.completeTheory (Set ℕ)` satisfies `isomorphismSpectrum ℵ₀ = 𝔠`. -/
theorem isomorphismSpectrum_completeTheory_natPredicate_set_nat_aleph0 :
    isomorphismSpectrum (natPredicateLanguage.completeTheory (Set ℕ)) (ℵ₀ : Cardinal.{0}) = 𝔠 :=
  isomorphismSpectrum_completeTheory_aleph0_eq_continuum_of_not_isSmall
    not_isSmall_completeTheory_natPredicate_set_nat
end NatPredicateSetWitness
end FirstOrder.Language

namespace FirstOrder.Language
open PaperLib.FirstOrder.Language.Theory (isomorphismSpectrum)
/-- Non-vacuity witness: an infinite nontrivial structure over a countable relational signature
whose complete theory is small and $\aleph_0$-categorical (`I(T, \aleph_0) = 1`). -/
theorem exists_nontrivial_isSmall :
    ∃ (L : Language.{0, 0}) (_ : L.IsRelational) (_ : Countable L.Symbols)
      (M : Type) (_ : Nontrivial M) (_ : Infinite M) (_ : L.Structure M),
      (L.completeTheory M).IsSmall ∧
        isomorphismSpectrum (L.completeTheory M) (ℵ₀ : Cardinal.{0}) = 1 :=
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  ⟨Language.empty, inferInstance, inferInstance, ℕ, inferInstance, inferInstance, inferInstance,
    isSmall_completeTheory_empty_nat, isomorphismSpectrum_completeTheory_empty_nat_aleph0⟩

/-- Non-tautology witness: an infinite nontrivial structure over a countable relational signature
whose complete theory is not small and satisfies `I(T, \aleph_0) = 𝔠`. -/
theorem exists_nontrivial_not_isSmall :
    ∃ (L : Language.{0, 0}) (_ : L.IsRelational) (_ : Countable L.Symbols)
      (M : Type) (_ : Nontrivial M) (_ : Infinite M) (_ : L.Structure M),
      ¬ (L.completeTheory M).IsSmall ∧
        isomorphismSpectrum (L.completeTheory M) (ℵ₀ : Cardinal.{0}) = 𝔠 :=
  let _ : TauCeti.natPredicateLanguage.Structure (Set ℕ) := natPredicateSetStructure
  let _ : Countable TauCeti.natPredicateLanguage.Symbols :=
    instCountableSymbolsNatPredicateLanguage
  ⟨TauCeti.natPredicateLanguage, inferInstance, inferInstance, Set ℕ, inferInstance, inferInstance,
    inferInstance, not_isSmall_completeTheory_natPredicate_set_nat,
    isomorphismSpectrum_completeTheory_natPredicate_set_nat_aleph0⟩
end FirstOrder.Language
end BenchmarkWitnesses
