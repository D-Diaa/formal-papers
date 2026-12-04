module

public import PaperLib.Order.BooleanAlgebra.FreeAtomless
public import PaperLib.Order.BooleanAlgebra.StoneCategory
public import PaperLib.Order.BooleanAlgebra.TarskiDuality

/-!
# Canonical Extensions of Boolean Algebras and Free Complete Atomic Boolean Algebras

This module develops Jónsson–Tarski canonical extensions of Boolean algebras, proves existence via
the Stone power-set embedding and uniqueness up to a unique order isomorphism (and complete lattice
homomorphism), constructs the covariant canonical extension functor
`BoolAlg.{u} ⥤ CompAtBoolAlg.{u}`, and realizes free complete atomic Boolean algebras as canonical
extensions of free Boolean algebras:

1. **Canonical extension predicate, existence, and uniqueness**: Defines
   `BooleanAlgebra.IsCanonicalExtension` (injectivity, density, compactness), proves equivalence
   with `Set.range e` subset formulations (`BooleanAlgebra.canonicalDense_iff_range`,
   `BooleanAlgebra.canonicalCompact_iff_range`, `BooleanAlgebra.isCanonicalExtension_iff_range`),
   establishes existence via `StoneSpectrum.canonicalExtensionEmb`
   (`StoneSpectrum.isCanonicalExtension_canonicalExtensionEmb`), constructs the unique order
   isomorphism `BooleanAlgebra.IsCanonicalExtension.orderIsoStoneSpectrumSet` commuting with `e`
   (`BooleanAlgebra.IsCanonicalExtension.completeLatticeHom_eq_orderIsoStoneSpectrumSet`,
   `BooleanAlgebra.IsCanonicalExtension.orderIso_eq_orderIsoStoneSpectrumSet`,
   `BooleanAlgebra.IsCanonicalExtension.existsUnique_orderIso`), and deduces complete atomicity
   `BooleanAlgebra.IsCanonicalExtension.completeAtomicBooleanAlgebra`.
2. **Covariant canonical extension functor**: Constructs
   `BoolAlg.canonicalExtensionFunctor : BoolAlg.{u} ⥤ CompAtBoolAlg.{u}`, proves its strict
   factorization `BoolAlg.canonicalExtensionFunctor_eq_comp` through Stone and Tarski duality, and
   verifies naturality of `StoneSpectrum.canonicalExtensionEmb`
   (`BoolAlg.canonicalExtensionFunctor_map_canonicalExtensionEmb`).
3. **Free Boolean algebras and free complete atomic Boolean algebras**: Constructs `BoolAlg.free`
   and `BoolAlg.freeAdjunction`, proves `FreeBooleanAlgebra.stoneSpectrumEquiv`, establishes the
   universal lifting bijection `BooleanAlgebra.IsCanonicalExtension.freeCabaLiftEquiv` for any
   canonical extension of `FreeBooleanAlgebra X` into any `CompleteAtomicBooleanAlgebra`, defines
   `CompAtBoolAlg.free := BoolAlg.free ⋙ BoolAlg.canonicalExtensionFunctor` with
   `CompAtBoolAlg.freeAdjunction` and double-power-set isomorphism
   `CompAtBoolAlg.freeIsoDoublePowerset`, and exhibits surjectivity / non-surjectivity
   witnesses on `ULift Bool` and `ULift ℕ` under standard Lean axioms.

## Main declarations

- `BooleanAlgebra.IsCanonicalExtension`, `BooleanAlgebra.canonicalDense_iff_range`,
  `BooleanAlgebra.canonicalCompact_iff_range`, `BooleanAlgebra.isCanonicalExtension_iff_range`:
  canonical extension predicate and range-subset equivalences.
- `StoneSpectrum.canonicalExtensionEmb`, `StoneSpectrum.isCanonicalExtension_canonicalExtensionEmb`:
  Stone power-set canonical extension of any Boolean algebra.
- `BooleanAlgebra.IsCanonicalExtension.orderIsoStoneSpectrumSet`,
  `BooleanAlgebra.IsCanonicalExtension.completeLatticeHom_eq_orderIsoStoneSpectrumSet`,
  `BooleanAlgebra.IsCanonicalExtension.orderIso_eq_orderIsoStoneSpectrumSet`,
  `BooleanAlgebra.IsCanonicalExtension.existsUnique_orderIso`,
  `BooleanAlgebra.IsCanonicalExtension.completeAtomicBooleanAlgebra`: uniqueness of canonical
  extensions up to a unique order isomorphism and induced `CompleteAtomicBooleanAlgebra` structure.
- `BoolAlg.canonicalExtensionFunctor`, `BoolAlg.canonicalExtensionFunctor_eq_comp`,
  `BoolAlg.canonicalExtensionFunctor_map_canonicalExtensionEmb`: covariant canonical extension
  functor `BoolAlg ⥤ CompAtBoolAlg` and Stone–Tarski factorization.
- `BoolAlg.free`, `BoolAlg.freeAdjunction`, `FreeBooleanAlgebra.stoneSpectrumEquiv`,
  `BooleanAlgebra.IsCanonicalExtension.freeCabaLiftEquiv`,
  `BooleanAlgebra.IsCanonicalExtension.existsUnique_completeLatticeHom_of_free`,
  `Order.CompAtBoolAlg.free`, `Order.CompAtBoolAlg.freeAdjunction`,
  `Order.CompAtBoolAlg.freeIsoDoublePowerset`:
  free Boolean algebra and free complete atomic Boolean algebra adjunctions.
- `StoneSpectrum.not_surjective_canonicalExtensionEmb_free_nat`,
  `StoneSpectrum.surjective_canonicalExtensionEmb_free_bool`: infinite non-surjectivity and finite
  surjectivity witnesses under standard Lean axioms.
-/

@[expose] public section

open CategoryTheory Opposite Order

universe u

/-! ### Canonical extension predicate and range-subset equivalences -/

namespace BooleanAlgebra

section Defs

variable {A C : Type*} [BooleanAlgebra A] [CompleteBooleanAlgebra C]

/-- A bounded lattice homomorphism `e : A → C` from a Boolean algebra `A` into a complete Boolean
algebra `C` is a **canonical extension** of `A` if `e` is injective, dense (every element of `C`
is a join of meets of images under `e`), and compact (every inequality between an infimum and a
supremum of images under `e` holds over finite subsets). -/
structure IsCanonicalExtension (e : BoundedLatticeHom A C) : Prop where
  /-- Injectivity of the canonical embedding `e : A → C`. -/
  injective : Function.Injective e
  /-- Density: every element of `C` is a supremum of infima of subsets of `A` under `e`. -/
  dense : ∀ x : C, ∃ S : Set (Set A), x = ⨆ T ∈ S, ⨅ a ∈ T, e a
  /-- Compactness: every inequality `⨅ a ∈ S, e a ≤ ⨆ b ∈ T, e b` reduces to finite subsets. -/
  compact : ∀ S T : Set A, (⨅ a ∈ S, e a) ≤ (⨆ b ∈ T, e b) →
    ∃ (S₀ T₀ : Finset A), (↑S₀ : Set A) ⊆ S ∧ (↑T₀ : Set A) ⊆ T ∧
      (⨅ a ∈ S₀, e a) ≤ (⨆ b ∈ T₀, e b)

@[simp, grind =]
theorem isCanonicalExtension_iff {e : BoundedLatticeHom A C} :
    IsCanonicalExtension e ↔
      Function.Injective e ∧
        (∀ x : C, ∃ S : Set (Set A), x = ⨆ T ∈ S, ⨅ a ∈ T, e a) ∧
        (∀ S T : Set A, (⨅ a ∈ S, e a) ≤ (⨆ b ∈ T, e b) →
          ∃ (S₀ T₀ : Finset A), (↑S₀ : Set A) ⊆ S ∧ (↑T₀ : Set A) ⊆ T ∧
            (⨅ a ∈ S₀, e a) ≤ (⨆ b ∈ T₀, e b)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Equivalence between indexed subset density of `e : A → C` and `Set.range e` subset density. -/
theorem canonicalDense_iff_range (e : BoundedLatticeHom A C) :
    (∀ x : C, ∃ S : Set (Set A), x = ⨆ T ∈ S, ⨅ a ∈ T, e a) ↔
      (∀ x : C, ∃ M ⊆ {m : C | ∃ S ⊆ Set.range e, m = sInf S}, x = sSup M) := by
  refine ⟨fun hd x ↦ ?_, fun hd x ↦ ?_⟩
  · obtain ⟨S, rfl⟩ := hd x
    refine ⟨(fun T : Set A ↦ sInf (e '' T)) '' S, ?_, ?_⟩
    · rintro _ ⟨T, -, rfl⟩
      exact ⟨e '' T, Set.image_subset_range e T, rfl⟩
    · rw [sSup_image]
      exact iSup_congr fun T ↦ iSup_congr fun _ ↦ sInf_image.symm
  · obtain ⟨M, hM, rfl⟩ := hd x
    refine ⟨{T : Set A | (⨅ a ∈ T, e a) ∈ M}, le_antisymm ?_ ?_⟩
    · refine sSup_le fun m hm ↦ ?_
      obtain ⟨S', hS', rfl⟩ := hM hm
      have himg : e '' (e ⁻¹' S') = S' := Set.image_preimage_eq_of_subset hS'
      have hmem : (⨅ a ∈ e ⁻¹' S', e a) ∈ M := by
        rwa [← sInf_image, himg]
      calc
        sInf S' = ⨅ a ∈ e ⁻¹' S', e a := by rw [← sInf_image, himg]
        _ ≤ ⨆ T ∈ {T : Set A | (⨅ a ∈ T, e a) ∈ M}, ⨅ a ∈ T, e a :=
          le_biSup (fun T : Set A ↦ ⨅ a ∈ T, e a) hmem
    · exact iSup₂_le fun T hT ↦ le_sSup hT

/-- Equivalence between indexed subset compactness of `e : A → C` and `Set.range e` subset
compactness. -/
theorem canonicalCompact_iff_range (e : BoundedLatticeHom A C) :
    (∀ S T : Set A, (⨅ a ∈ S, e a) ≤ (⨆ b ∈ T, e b) →
      ∃ (S₀ T₀ : Finset A), (↑S₀ : Set A) ⊆ S ∧ (↑T₀ : Set A) ⊆ T ∧
        (⨅ a ∈ S₀, e a) ≤ (⨆ b ∈ T₀, e b)) ↔
    (∀ S' T' : Set C, S' ⊆ Set.range e → T' ⊆ Set.range e → sInf S' ≤ sSup T' →
      ∃ (S₀ T₀ : Finset C), (↑S₀ : Set C) ⊆ S' ∧ (↑T₀ : Set C) ⊆ T' ∧
        S₀.inf id ≤ T₀.sup id) := by
  classical
  refine ⟨fun hc S' T' hS' hT' hle ↦ ?_, fun hc S T hle ↦ ?_⟩
  · have himgS : e '' (e ⁻¹' S') = S' := Set.image_preimage_eq_of_subset hS'
    have himgT : e '' (e ⁻¹' T') = T' := Set.image_preimage_eq_of_subset hT'
    have hle' : (⨅ a ∈ e ⁻¹' S', e a) ≤ ⨆ b ∈ e ⁻¹' T', e b := by
      rwa [← sInf_image, himgS, ← sSup_image, himgT]
    obtain ⟨S₀, T₀, hS₀, hT₀, hfin⟩ := hc (e ⁻¹' S') (e ⁻¹' T') hle'
    refine ⟨S₀.image e, T₀.image e, ?_, ?_, ?_⟩
    · rw [Finset.coe_image, ← himgS]
      exact Set.image_mono hS₀
    · rw [Finset.coe_image, ← himgT]
      exact Set.image_mono hT₀
    · rw [Finset.inf_image, Finset.sup_image, Function.id_comp, Finset.inf_eq_iInf,
        Finset.sup_eq_iSup]
      exact hfin
  · have hle' : sInf (e '' S) ≤ sSup (e '' T) := by
      rwa [sInf_image, sSup_image]
    obtain ⟨S₀', T₀', hS₀', hT₀', hfin⟩ :=
      hc (e '' S) (e '' T) (Set.image_subset_range e S) (Set.image_subset_range e T) hle'
    choose fS hfS_mem hfS_eq using fun x : S₀' ↦ hS₀' x.2
    choose fT hfT_mem hfT_eq using fun y : T₀' ↦ hT₀' y.2
    refine ⟨S₀'.attach.image fS, T₀'.attach.image fT, ?_, ?_, ?_⟩
    · rintro a ha
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
      exact hfS_mem x
    · rintro b hb
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hb
      exact hfT_mem y
    · rw [← Finset.inf_eq_iInf, ← Finset.sup_eq_iSup, Finset.inf_image, Finset.sup_image]
      have h1 : S₀'.attach.inf (e ∘ fS) = S₀'.inf id := by
        refine (Finset.inf_congr rfl fun x _ ↦ hfS_eq x).trans ?_
        exact S₀'.inf_attach id
      have h2 : T₀'.attach.sup (e ∘ fT) = T₀'.sup id := by
        refine (Finset.sup_congr rfl fun y _ ↦ hfT_eq y).trans ?_
        exact T₀'.sup_attach id
      rwa [h1, h2]

/-- Combined characterization of `BooleanAlgebra.IsCanonicalExtension` via `Set.range e`. -/
theorem isCanonicalExtension_iff_range (e : BoundedLatticeHom A C) :
    IsCanonicalExtension e ↔
      Function.Injective e ∧
        (∀ x : C, ∃ M ⊆ {m : C | ∃ S ⊆ Set.range e, m = sInf S}, x = sSup M) ∧
        (∀ S' T' : Set C, S' ⊆ Set.range e → T' ⊆ Set.range e → sInf S' ≤ sSup T' →
          ∃ (S₀ T₀ : Finset C), (↑S₀ : Set C) ⊆ S' ∧ (↑T₀ : Set C) ⊆ T' ∧
            S₀.inf id ≤ T₀.sup id) := by
  rw [isCanonicalExtension_iff, canonicalDense_iff_range, canonicalCompact_iff_range]

end Defs

end BooleanAlgebra

/-! ### Existence via Stone power-set embedding and uniqueness up to unique `OrderIso` -/

namespace StoneSpectrum

/-- Canonical extension bounded lattice embedding `A → Set (StoneSpectrum A)` sending each element
`a : A` to its basic clopen set `(StoneSpectrum.basicClopen a : Set (StoneSpectrum A))`. -/
def canonicalExtensionEmb (A : Type*) [BooleanAlgebra A] :
    BoundedLatticeHom A (Set (StoneSpectrum A)) where
  toFun a := (basicClopen a : Set (StoneSpectrum A))
  map_sup' := basicSet_sup
  map_inf' := basicSet_inf
  map_top' := basicSet_top
  map_bot' := basicSet_bot

lemma canonicalExtensionEmb_def (A : Type*) [BooleanAlgebra A] (a : A) :
    canonicalExtensionEmb A a = (basicClopen a : Set (StoneSpectrum A)) := rfl

@[simp, grind =]
theorem canonicalExtensionEmb_apply (A : Type*) [BooleanAlgebra A] (a : A) :
    canonicalExtensionEmb A a = basicSet a := rfl

@[grind =]
theorem mem_canonicalExtensionEmb {A : Type*} [BooleanAlgebra A] {a : A} {U : StoneSpectrum A} :
    U ∈ canonicalExtensionEmb A a ↔ a ∈ U := Iff.rfl

/-- In `Set (StoneSpectrum A)`, the intersection of basic sets over all elements of an ultrafilter
`U` is the singleton `{U}`. -/
theorem biInter_canonicalExtensionEmb_ultrafilter {A : Type*} [BooleanAlgebra A]
    (U : StoneSpectrum A) :
    (⋂ a ∈ (U : Set A), canonicalExtensionEmb A a) = {U} := by
  ext V
  simp only [Set.mem_iInter, mem_canonicalExtensionEmb, SetLike.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun h ↦ StoneSpectrum.ext ?_, fun h a ha ↦ h ▸ ha⟩
  exact (Order.PFilter.eq_of_le_of_isPrime U.isPrime V.isPrime.isProper fun a ha ↦ h a ha).symm

/-- **Existence of canonical extensions**: for every Boolean algebra `A`, the Stone power-set
embedding `StoneSpectrum.canonicalExtensionEmb A : A → Set (StoneSpectrum A)` is a canonical
extension of `A`. -/
theorem isCanonicalExtension_canonicalExtensionEmb (A : Type*) [BooleanAlgebra A] :
    BooleanAlgebra.IsCanonicalExtension (canonicalExtensionEmb A) where
  injective := basicSet_injective
  dense X := by
    refine ⟨(fun U : StoneSpectrum A ↦ (U : Set A)) '' X, ?_⟩
    ext V
    simp only [Set.iSup_eq_iUnion, Set.iInf_eq_iInter, Set.mem_iUnion, exists_prop]
    refine ⟨fun hVX ↦ ⟨(V : Set A), ⟨V, hVX, rfl⟩, ?_⟩, ?_⟩
    · rw [biInter_canonicalExtensionEmb_ultrafilter]
      exact Set.mem_singleton V
    · rintro ⟨_, ⟨U, hUX, rfl⟩, hV⟩
      rw [biInter_canonicalExtensionEmb_ultrafilter, Set.mem_singleton_iff] at hV
      exact hV ▸ hUX
  compact S T hle := by
    classical
    let cover : S ⊕ T → Set (StoneSpectrum A) :=
      Sum.elim (fun a ↦ basicSet a.1ᶜ) (fun b ↦ basicSet b.1)
    have hopen : ∀ i : S ⊕ T, IsOpen (cover i) := by
      rintro (a | b) <;> exact isOpen_basicSet _
    have huniv : (Set.univ : Set (StoneSpectrum A)) ⊆ ⋃ i : S ⊕ T, cover i := by
      intro U _
      by_cases hUS : ∀ a ∈ S, a ∈ U
      · have hUT : U ∈ ⨆ b ∈ T, canonicalExtensionEmb A b :=
          hle (Set.mem_iInter₂.mpr hUS)
        simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, mem_canonicalExtensionEmb] at hUT
        obtain ⟨b, hbT, hbU⟩ := hUT
        exact Set.mem_iUnion.mpr ⟨Sum.inr ⟨b, hbT⟩, hbU⟩
      · push Not at hUS
        obtain ⟨a, haS, haU⟩ := hUS
        exact Set.mem_iUnion.mpr ⟨Sum.inl ⟨a, haS⟩, U.compl_mem_iff.mpr haU⟩
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover cover hopen huniv
    let S₀ : Finset A := F.biUnion fun
      | Sum.inl a => {a.1}
      | Sum.inr _ => ∅
    let T₀ : Finset A := F.biUnion fun
      | Sum.inl _ => ∅
      | Sum.inr b => {b.1}
    refine ⟨S₀, T₀, ?_, ?_, fun U hU ↦ ?_⟩
    · intro a ha
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
      cases i with
      | inl x => exact (Finset.mem_singleton.mp hi) ▸ x.2
      | inr _ => exact False.elim (Finset.notMem_empty a hi)
    · intro b hb
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hb
      cases i with
      | inl _ => exact False.elim (Finset.notMem_empty b hi)
      | inr y => exact (Finset.mem_singleton.mp hi) ▸ y.2
    · obtain ⟨i, hiF, hiU⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ U))
      cases i with
      | inl x =>
        have hxS₀ : x.1 ∈ S₀ :=
          Finset.mem_biUnion.mpr ⟨Sum.inl x, hiF, Finset.mem_singleton_self x.1⟩
        have hxU : x.1 ∈ U := Set.mem_iInter₂.mp hU x.1 hxS₀
        exact False.elim ((U.compl_mem_iff.mp hiU) hxU)
      | inr y =>
        have hyT₀ : y.1 ∈ T₀ :=
          Finset.mem_biUnion.mpr ⟨Sum.inr y, hiF, Finset.mem_singleton_self y.1⟩
        exact Set.mem_iUnion₂.mpr ⟨y.1, hyT₀, hiU⟩

end StoneSpectrum

namespace BooleanAlgebra.IsCanonicalExtension

section Uniqueness

variable {A C : Type*} [BooleanAlgebra A] [CompleteBooleanAlgebra C]
  {e : BoundedLatticeHom A C}

/-- Order-embedding property of an injective bounded lattice homomorphism. -/
theorem map_le_map_iff (he : IsCanonicalExtension e) {a b : A} :
    e a ≤ e b ↔ a ≤ b := by
  rw [← inf_eq_left, ← map_inf, he.injective.eq_iff, inf_eq_left]

private lemma finset_inf_mem_ultrafilter (U : StoneSpectrum A) {S₀ : Finset A}
    (hS₀ : (↑S₀ : Set A) ⊆ (U : Set A)) : S₀.inf id ∈ U := by
  classical
  induction S₀ using Finset.induction_on with
  | empty => exact U.top_mem
  | insert a s _ ih =>
    rw [Finset.inf_insert, U.inf_mem_iff]
    exact ⟨hS₀ (Finset.mem_insert_self a s),
      ih fun x hx ↦ hS₀ (Finset.mem_insert_of_mem hx)⟩

/-- Ultrafilter meet `p_U = ⨅ a ∈ U, e a` in a canonical extension `(C, e)`. -/
def ultrafilterAtom (_ : IsCanonicalExtension e) (U : StoneSpectrum A) : C :=
  ⨅ a ∈ (U : Set A), e a

lemma ultrafilterAtom_def (he : IsCanonicalExtension e) (U : StoneSpectrum A) :
    he.ultrafilterAtom U = ⨅ a ∈ (U : Set A), e a := rfl

/-- Fundamental compactness separation: `⨅ x ∈ U, e x ≤ e a` holds iff `a ∈ U`. -/
@[simp, grind =]
theorem ultrafilterAtom_le_iff (he : IsCanonicalExtension e) {U : StoneSpectrum A} {a : A} :
    he.ultrafilterAtom U ≤ e a ↔ a ∈ U := by
  refine ⟨fun h ↦ ?_, fun ha ↦ biInf_le _ ha⟩
  rw [ultrafilterAtom_def] at h
  have hle : (⨅ x ∈ (U : Set A), e x) ≤ ⨆ y ∈ ({a} : Set A), e y := by
    simpa only [iSup_singleton] using h
  obtain ⟨S₀, T₀, hS₀, hT₀, hfin⟩ := he.compact (U : Set A) {a} hle
  rw [← Finset.inf_eq_iInf, ← Finset.sup_eq_iSup,
    ← show e (S₀.inf id) = S₀.inf e from map_finset_inf e S₀ id,
    ← show e (T₀.sup id) = T₀.sup e from map_finset_sup e T₀ id,
    he.map_le_map_iff] at hfin
  have hT₀_le : T₀.sup id ≤ a :=
    Finset.sup_le fun y hy ↦ (Set.mem_singleton_iff.mp (hT₀ hy)).le
  exact U.mem_of_le (hfin.trans hT₀_le) (finset_inf_mem_ultrafilter U hS₀)

/-- Every ultrafilter meet `he.ultrafilterAtom U` is non-bottom. -/
theorem ultrafilterAtom_ne_bot (he : IsCanonicalExtension e) (U : StoneSpectrum A) :
    he.ultrafilterAtom U ≠ ⊥ := by
  intro hbot
  have hle : he.ultrafilterAtom U ≤ e ⊥ := by simp [hbot]
  exact U.bot_notMem ((he.ultrafilterAtom_le_iff).mp hle)

/-- Distinct ultrafilters induce disjoint meets in `C`. -/
theorem disjoint_ultrafilterAtom_of_ne (he : IsCanonicalExtension e) {U V : StoneSpectrum A}
    (hUV : U ≠ V) : Disjoint (he.ultrafilterAtom U) (he.ultrafilterAtom V) := by
  have hnotle : ¬ (U.toPFilter ≤ V.toPFilter) := fun hle ↦
    hUV <| StoneSpectrum.ext <|
      Order.PFilter.eq_of_le_of_isPrime U.isPrime V.isPrime.isProper hle
  have hex : ∃ a : A, a ∈ U ∧ a ∉ V := by
    by_contra hall
    push Not at hall
    exact hnotle fun a ha ↦ hall a ha
  obtain ⟨a, haU, haV⟩ := hex
  rw [disjoint_iff]
  refine le_bot_iff.mp ?_
  calc
    he.ultrafilterAtom U ⊓ he.ultrafilterAtom V ≤ e a ⊓ e aᶜ :=
      inf_le_inf (biInf_le _ haU) (biInf_le _ (V.compl_mem_iff.mpr haV))
    _ = e (a ⊓ aᶜ) := (map_inf e a aᶜ).symm
    _ = ⊥ := by simp

/-- Every filter meet `⨅ a ∈ T, e a` equals the join of `he.ultrafilterAtom U` over ultrafilters
`U` containing `T`. -/
theorem biInf_eq_biSup_ultrafilterAtom (he : IsCanonicalExtension e) (T : Set A) :
    (⨅ a ∈ T, e a) = ⨆ U ∈ {U : StoneSpectrum A | T ⊆ (U : Set A)}, he.ultrafilterAtom U := by
  let rhs : C := ⨆ U ∈ {U : StoneSpectrum A | T ⊆ (U : Set A)}, he.ultrafilterAtom U
  refine le_antisymm ?_ (iSup₂_le fun U hTU ↦ le_iInf₂ fun a haT ↦ biInf_le _ (hTU haT))
  change (⨅ a ∈ T, e a) ≤ rhs
  rw [← sdiff_eq_bot_iff, sdiff_eq]
  obtain ⟨S, hS⟩ := he.dense rhsᶜ
  rw [hS, inf_iSup₂_eq]
  refine iSup_eq_bot.mpr fun M ↦ iSup_eq_bot.mpr fun hMS ↦ ?_
  have hM_le : (⨅ b ∈ M, e b) ≤ rhsᶜ := hS ▸ le_biSup (fun K ↦ ⨅ b ∈ K, e b) hMS
  have hempty : (⨅ a ∈ T ∪ M, StoneSpectrum.canonicalExtensionEmb A a) ≤
      ⨆ b ∈ (∅ : Set A), StoneSpectrum.canonicalExtensionEmb A b := by
    intro U hU
    simp only [Set.iInf_eq_iInter, Set.mem_iInter, StoneSpectrum.mem_canonicalExtensionEmb] at hU
    have hTU : T ⊆ (U : Set A) := fun a ha ↦ hU a (Or.inl ha)
    have hMU : M ⊆ (U : Set A) := fun b hb ↦ hU b (Or.inr hb)
    have hp_rhs : he.ultrafilterAtom U ≤ rhs := le_biSup he.ultrafilterAtom hTU
    have hp_le_M : he.ultrafilterAtom U ≤ ⨅ b ∈ M, e b :=
      le_iInf₂ fun b hb ↦ biInf_le _ (hMU hb)
    have hp_compl : he.ultrafilterAtom U ≤ rhsᶜ := hp_le_M.trans hM_le
    exact False.elim (he.ultrafilterAtom_ne_bot U
      (le_bot_iff.mp ((le_inf hp_rhs hp_compl).trans inf_compl_eq_bot.le)))
  obtain ⟨F₀, G₀, hF₀, hG₀, hFG⟩ :=
    (StoneSpectrum.isCanonicalExtension_canonicalExtensionEmb A).compact (T ∪ M) ∅ hempty
  have hG₀_empty : G₀ = ∅ := Finset.subset_empty.mp (by simpa using hG₀)
  subst hG₀_empty
  have hF₀_bot : F₀.inf id = ⊥ := by
    apply StoneSpectrum.basicSet_injective
    rw [← StoneSpectrum.canonicalExtensionEmb_apply,
      ← StoneSpectrum.canonicalExtensionEmb_apply A ⊥, map_bot,
      show StoneSpectrum.canonicalExtensionEmb A (F₀.inf id) =
        F₀.inf (StoneSpectrum.canonicalExtensionEmb A) from map_finset_inf _ F₀ id,
      Finset.inf_eq_iInf]
    exact le_bot_iff.mp (by simpa using hFG)
  refine le_bot_iff.mp ?_
  calc
    (⨅ a ∈ T, e a) ⊓ (⨅ b ∈ M, e b) ≤ ⨅ x ∈ F₀, e x :=
      le_iInf₂ fun x hx ↦ (hF₀ hx).elim
        (fun hxT ↦ inf_le_left.trans (biInf_le _ hxT))
        (fun hxM ↦ inf_le_right.trans (biInf_le _ hxM))
    _ = e (F₀.inf id) := by
      rw [← Finset.inf_eq_iInf, show e (F₀.inf id) = F₀.inf e from map_finset_inf e F₀ id]
    _ = ⊥ := by rw [hF₀_bot, map_bot]

/-- An ultrafilter meet `he.ultrafilterAtom U` lies below `⨆ V ∈ X, he.ultrafilterAtom V` if and
only if `U ∈ X`. -/
theorem ultrafilterAtom_le_biSup_iff (he : IsCanonicalExtension e) {U : StoneSpectrum A}
    {X : Set (StoneSpectrum A)} :
    he.ultrafilterAtom U ≤ (⨆ V ∈ X, he.ultrafilterAtom V) ↔ U ∈ X := by
  refine ⟨fun h ↦ ?_, fun hU ↦ le_biSup he.ultrafilterAtom hU⟩
  by_contra hUX
  have hbot : he.ultrafilterAtom U ≤ ⊥ := by
    calc
      he.ultrafilterAtom U = he.ultrafilterAtom U ⊓ he.ultrafilterAtom U := (inf_idem _).symm
      _ ≤ he.ultrafilterAtom U ⊓ (⨆ V ∈ X, he.ultrafilterAtom V) := inf_le_inf_left _ h
      _ = ⨆ V ∈ X, he.ultrafilterAtom U ⊓ he.ultrafilterAtom V := inf_iSup₂_eq _
      _ ≤ ⊥ := iSup₂_le fun V hVX ↦
        (he.disjoint_ultrafilterAtom_of_ne (fun hUV : U = V ↦ hUX (hUV.symm ▸ hVX))).le_bot
  exact he.ultrafilterAtom_ne_bot U (le_bot_iff.mp hbot)

/-- **Canonical extension isomorphism**: for any canonical extension `e : A → C`, the map
`X ↦ ⨆ U ∈ X, ⨅ a ∈ U, e a` (with inverse `x ↦ {U | (⨅ a ∈ U, e a) ≤ x}`) is an order isomorphism
`Set (StoneSpectrum A) ≃o C`. -/
def orderIsoStoneSpectrumSet (he : IsCanonicalExtension e) :
    Set (StoneSpectrum A) ≃o C where
  toFun X := ⨆ U ∈ X, ⨅ a ∈ (U : Set A), e a
  invFun x := {U : StoneSpectrum A | (⨅ a ∈ (U : Set A), e a) ≤ x}
  left_inv X := Set.ext fun U ↦ he.ultrafilterAtom_le_biSup_iff
  right_inv x := by
    obtain ⟨S, rfl⟩ := he.dense x
    have hrepr : (⨆ T ∈ S, ⨅ a ∈ T, e a) =
        ⨆ U ∈ (⋃ T ∈ S, {U : StoneSpectrum A | T ⊆ (U : Set A)}), he.ultrafilterAtom U := by
      refine le_antisymm
        (iSup₂_le fun T hTS ↦ (he.biInf_eq_biSup_ultrafilterAtom T).trans_le
          (biSup_mono fun U hTU ↦ Set.mem_biUnion hTS hTU))
        (iSup₂_le fun U hU ↦ ?_)
      obtain ⟨T, hTS, hTU⟩ := Set.mem_iUnion₂.mp hU
      have hp_le_T : he.ultrafilterAtom U ≤ ⨅ a ∈ T, e a :=
        le_iInf₂ fun a ha ↦ biInf_le _ (hTU ha)
      exact hp_le_T.trans (le_biSup (fun K ↦ ⨅ a ∈ K, e a) hTS)
    rw [hrepr]
    exact congrArg (fun X : Set (StoneSpectrum A) ↦ ⨆ U ∈ X, he.ultrafilterAtom U)
      (Set.ext fun U ↦ he.ultrafilterAtom_le_biSup_iff)
  map_rel_iff' {X Y} := ⟨fun h U hUX ↦
    he.ultrafilterAtom_le_biSup_iff.mp ((le_biSup he.ultrafilterAtom hUX).trans h),
    fun h ↦ biSup_mono h⟩

@[simp, grind =]
theorem orderIsoStoneSpectrumSet_apply (he : IsCanonicalExtension e)
    (X : Set (StoneSpectrum A)) :
    he.orderIsoStoneSpectrumSet X = ⨆ U ∈ X, ⨅ a ∈ (U : Set A), e a := rfl

@[simp, grind =]
theorem mem_orderIsoStoneSpectrumSet_symm (he : IsCanonicalExtension e) (x : C)
    (U : StoneSpectrum A) :
    U ∈ he.orderIsoStoneSpectrumSet.symm x ↔ (⨅ a ∈ (U : Set A), e a) ≤ x := Iff.rfl

/-- `he.orderIsoStoneSpectrumSet` commutes with the canonical embeddings of `A`. -/
@[grind =]
theorem orderIsoStoneSpectrumSet_canonicalExtensionEmb (he : IsCanonicalExtension e) (a : A) :
    he.orderIsoStoneSpectrumSet (StoneSpectrum.canonicalExtensionEmb A a) = e a := by
  have h := he.biInf_eq_biSup_ultrafilterAtom {a}
  simp only [iInf_singleton, Set.singleton_subset_iff, SetLike.mem_coe] at h
  exact h.symm

@[simp, grind =]
theorem orderIsoStoneSpectrumSet_symm_map (he : IsCanonicalExtension e) (a : A) :
    he.orderIsoStoneSpectrumSet.symm (e a) = StoneSpectrum.canonicalExtensionEmb A a :=
  he.orderIsoStoneSpectrumSet.symm_apply_eq.mpr
    (he.orderIsoStoneSpectrumSet_canonicalExtensionEmb a).symm

/-- Uniqueness of complete lattice homomorphisms `Set (StoneSpectrum A) → C` commuting with the
canonical embeddings. -/
theorem completeLatticeHom_eq_orderIsoStoneSpectrumSet (he : IsCanonicalExtension e)
    (ψ : CompleteLatticeHom (Set (StoneSpectrum A)) C)
    (hψ : ∀ a : A, ψ (StoneSpectrum.canonicalExtensionEmb A a) = e a) :
    ⇑ψ = ⇑he.orderIsoStoneSpectrumSet := by
  funext X
  have hX : X = ⋃ U ∈ X, ⋂ a ∈ (U : Set A), StoneSpectrum.canonicalExtensionEmb A a := by
    ext V
    simp only [StoneSpectrum.biInter_canonicalExtensionEmb_ultrafilter, Set.mem_iUnion,
      Set.mem_singleton_iff, exists_prop, exists_eq_right']
  conv_lhs => rw [hX]
  change ψ (⨆ U ∈ X, ⨅ a ∈ (U : Set A), StoneSpectrum.canonicalExtensionEmb A a) = _
  simp_rw [map_iSup, map_iInf, hψ]
  rfl

/-- Uniqueness of order isomorphisms `Set (StoneSpectrum A) ≃o C` commuting with the canonical
embeddings. -/
theorem orderIso_eq_orderIsoStoneSpectrumSet (he : IsCanonicalExtension e)
    (ψ : Set (StoneSpectrum A) ≃o C)
    (hψ : ∀ a : A, ψ (StoneSpectrum.canonicalExtensionEmb A a) = e a) :
    ψ = he.orderIsoStoneSpectrumSet := by
  ext X
  exact congrFun
    (he.completeLatticeHom_eq_orderIsoStoneSpectrumSet
      (ψ : CompleteLatticeHom (Set (StoneSpectrum A)) C) hψ) X

/-- **Uniqueness of canonical extensions up to a unique order isomorphism**: between any two
canonical extensions `(C₁, e₁)` and `(C₂, e₂)` of `A`, there exists a unique order isomorphism
`φ : C₁ ≃o C₂` satisfying `∀ a, φ (e₁ a) = e₂ a`. -/
theorem existsUnique_orderIso {C₁ C₂ : Type*} [CompleteBooleanAlgebra C₁]
    [CompleteBooleanAlgebra C₂] {e₁ : BoundedLatticeHom A C₁} {e₂ : BoundedLatticeHom A C₂}
    (he₁ : IsCanonicalExtension e₁) (he₂ : IsCanonicalExtension e₂) :
    ∃! φ : C₁ ≃o C₂, ∀ a : A, φ (e₁ a) = e₂ a := by
  refine ⟨he₁.orderIsoStoneSpectrumSet.symm.trans he₂.orderIsoStoneSpectrumSet, fun a ↦ ?_,
    fun φ hφ ↦ ?_⟩
  · rw [OrderIso.trans_apply, he₁.orderIsoStoneSpectrumSet_symm_map,
      he₂.orderIsoStoneSpectrumSet_canonicalExtensionEmb]
  · have heq : he₁.orderIsoStoneSpectrumSet.trans φ = he₂.orderIsoStoneSpectrumSet :=
      he₂.orderIso_eq_orderIsoStoneSpectrumSet (he₁.orderIsoStoneSpectrumSet.trans φ) fun a ↦ by
        rw [OrderIso.trans_apply, he₁.orderIsoStoneSpectrumSet_canonicalExtensionEmb, hφ]
    ext x
    have hx := DFunLike.congr_fun heq (he₁.orderIsoStoneSpectrumSet.symm x)
    simpa [OrderIso.trans_apply] using hx

/-- Every canonical extension `(C, e)` of a Boolean algebra `A` is a `CompleteAtomicBooleanAlgebra`
whose underlying `CompleteBooleanAlgebra` coincides definitionally with the ambient instance. -/
@[instance_reducible]
def completeAtomicBooleanAlgebra (he : IsCanonicalExtension e) :
    CompleteAtomicBooleanAlgebra C :=
  { ‹CompleteBooleanAlgebra C› with
    iInf_iSup_eq :=
      (he.orderIsoStoneSpectrumSet.symm.injective.completelyDistribLatticeMinimalAxioms
        CompletelyDistribLattice.MinimalAxioms.of _
        (fun s ↦ (map_sSup he.orderIsoStoneSpectrumSet.symm s).trans sSup_image)
        (fun s ↦ (map_sInf he.orderIsoStoneSpectrumSet.symm s).trans sInf_image)).iInf_iSup_eq }

end Uniqueness

end BooleanAlgebra.IsCanonicalExtension

/-! ### Covariant canonical extension functor `BoolAlg.{u} ⥤ CompAtBoolAlg.{u}` -/

namespace BoolAlg

/-- Covariant canonical extension functor `BoolAlg.{u} ⥤ CompAtBoolAlg.{u}` sending `A` to
`CompAtBoolAlg.of (Set (StoneSpectrum A))` and `f : A ⟶ B` to preimage along
`StoneSpectrum.comap f.hom`. -/
def canonicalExtensionFunctor : BoolAlg.{u} ⥤ CompAtBoolAlg.{u} where
  obj A := CompAtBoolAlg.of (Set (StoneSpectrum A))
  map f := CompAtBoolAlg.ofHom (CompleteLatticeHom.setPreimage (StoneSpectrum.comap f.hom))
  map_id A := by
    ext S U
    simp
  map_comp f g := by
    ext S U
    simp

@[simp, grind =]
lemma canonicalExtensionFunctor_obj (A : BoolAlg.{u}) :
    canonicalExtensionFunctor.obj A = CompAtBoolAlg.of (Set (StoneSpectrum A)) := rfl

@[simp, grind =]
lemma canonicalExtensionFunctor_map {A B : BoolAlg.{u}} (f : A ⟶ B) :
    canonicalExtensionFunctor.map f =
      CompAtBoolAlg.ofHom (CompleteLatticeHom.setPreimage (StoneSpectrum.comap f.hom)) := rfl

/-- Strict factorization of `BoolAlg.canonicalExtensionFunctor` as the composite of Stone duality
`BoolAlg.stoneSpecFunctor.rightOp`, `(forget Profinite).op`, and Tarski's power-set functor
`CompAtBoolAlg.powersetFunctor`. -/
theorem canonicalExtensionFunctor_eq_comp :
    canonicalExtensionFunctor.{u} =
      BoolAlg.stoneSpecFunctor.{u}.rightOp ⋙
        (forget Profinite.{u}).op ⋙ CompAtBoolAlg.powersetFunctor.{u} := rfl

/-- Naturality of `StoneSpectrum.canonicalExtensionEmb` with respect to
`BoolAlg.canonicalExtensionFunctor`. -/
@[grind =]
theorem canonicalExtensionFunctor_map_canonicalExtensionEmb {A B : BoolAlg.{u}} (f : A ⟶ B)
    (a : A) :
    canonicalExtensionFunctor.map f (StoneSpectrum.canonicalExtensionEmb A a) =
      StoneSpectrum.canonicalExtensionEmb B (f a) :=
  StoneSpectrum.preimage_basicSet_comap f.hom a

/-! ### Free `BoolAlg` and free `CompAtBoolAlg` via canonical extensions -/

/-- Free Boolean algebra functor `Type u ⥤ BoolAlg.{u}` sending `X` to
`BoolAlg.of (FreeBooleanAlgebra X)` and `u` to `BoolAlg.ofHom (FreeBooleanAlgebra.map u)`. -/
def free : Type u ⥤ BoolAlg.{u} where
  obj X := BoolAlg.of (FreeBooleanAlgebra X)
  map u := BoolAlg.ofHom (FreeBooleanAlgebra.map u)
  map_id X := by
    change BoolAlg.ofHom (FreeBooleanAlgebra.map id) = 𝟙 (BoolAlg.of (FreeBooleanAlgebra X))
    rw [FreeBooleanAlgebra.map_id]
    rfl
  map_comp u v := by
    change BoolAlg.ofHom (FreeBooleanAlgebra.map (v ∘ u)) =
      BoolAlg.ofHom (FreeBooleanAlgebra.map u) ≫ BoolAlg.ofHom (FreeBooleanAlgebra.map v)
    rw [FreeBooleanAlgebra.map_comp]
    rfl

@[simp, grind =]
lemma free_obj (X : Type u) :
    free.obj X = BoolAlg.of (FreeBooleanAlgebra X) := rfl

@[simp, grind =]
lemma free_map {X Y : Type u} (u : X ⟶ Y) :
    free.map u = BoolAlg.ofHom (FreeBooleanAlgebra.map u) := rfl

/-- Free–forgetful adjunction `BoolAlg.free.{u} ⊣ forget BoolAlg.{u}`. -/
def freeAdjunction : BoolAlg.free.{u} ⊣ forget BoolAlg.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X B ↦
        { toFun := fun f ↦ ↾(FreeBooleanAlgebra.lift.symm f.hom)
          invFun := fun g ↦ BoolAlg.ofHom (FreeBooleanAlgebra.lift g)
          left_inv := fun f ↦ by
            ext a
            exact DFunLike.congr_fun (FreeBooleanAlgebra.lift.apply_symm_apply f.hom) a
          right_inv := fun g ↦ by
            apply ConcreteCategory.hom_ext
            intro x
            exact congrFun (FreeBooleanAlgebra.lift.symm_apply_apply g) x }
      homEquiv_naturality_left_symm := fun {X' X B} u g ↦ by
        apply BoolAlg.hom_ext
        apply FreeBooleanAlgebra.hom_ext
        intro x'
        change FreeBooleanAlgebra.lift (u ≫ g) (FreeBooleanAlgebra.of x') =
          FreeBooleanAlgebra.lift g (FreeBooleanAlgebra.map u (FreeBooleanAlgebra.of x'))
        rw [FreeBooleanAlgebra.map_of, FreeBooleanAlgebra.lift_of, FreeBooleanAlgebra.lift_of]
        rfl
      homEquiv_naturality_right := fun {X B B'} f h ↦ by
        apply ConcreteCategory.hom_ext
        intro x
        rfl }

@[grind =]
lemma freeAdjunction_homEquiv_apply {X : Type u} {B : BoolAlg.{u}} (f : free.obj X ⟶ B) (x : X) :
    freeAdjunction.homEquiv X B f x = f (FreeBooleanAlgebra.of x) := by
  simp only [freeAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

@[grind =]
lemma freeAdjunction_homEquiv_symm_apply {X : Type u} {B : BoolAlg.{u}}
    (g : X ⟶ (forget BoolAlg).obj B) :
    (freeAdjunction.homEquiv X B).symm g = BoolAlg.ofHom (FreeBooleanAlgebra.lift g) := by
  simp only [freeAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

end BoolAlg

namespace FreeBooleanAlgebra

/-- Explicit bijection between the Stone spectrum of `FreeBooleanAlgebra X` and truth assignments
`X → Bool`, sending `U` to `fun x ↦ decide (FreeBooleanAlgebra.of x ∈ U)`. -/
noncomputable def stoneSpectrumEquiv (X : Type*) :
    StoneSpectrum (FreeBooleanAlgebra X) ≃ (X → Bool) :=
  ((StoneSpectrum.equivSubtype (FreeBooleanAlgebra X)).trans
    (BooleanAlgebra.primePFilterEquivBoolHom (FreeBooleanAlgebra X))).trans
    FreeBooleanAlgebra.lift.symm

@[simp, grind =]
theorem stoneSpectrumEquiv_apply_eq_true_iff {X : Type*}
    (U : StoneSpectrum (FreeBooleanAlgebra X)) (x : X) :
    stoneSpectrumEquiv X U x = true ↔ FreeBooleanAlgebra.of x ∈ U := by
  change @decide (FreeBooleanAlgebra.of x ∈ U.toPFilter)
      (Classical.propDecidable _) = true ↔ FreeBooleanAlgebra.of x ∈ U
  exact @decide_eq_true_iff (FreeBooleanAlgebra.of x ∈ U.toPFilter) (Classical.propDecidable _)

@[simp, grind =]
theorem mem_stoneSpectrumEquiv_symm_iff {X : Type*} (σ : X → Bool) (a : FreeBooleanAlgebra X) :
    a ∈ (stoneSpectrumEquiv X).symm σ ↔ FreeBooleanAlgebra.eval σ a = true := by
  change a ∈ ((BooleanAlgebra.primePFilterEquivBoolHom (FreeBooleanAlgebra X)).symm
      (FreeBooleanAlgebra.lift σ)).1 ↔ _
  rw [BooleanAlgebra.mem_primePFilterEquivBoolHom_symm_apply, FreeBooleanAlgebra.lift_bool_apply]

end FreeBooleanAlgebra

namespace BooleanAlgebra.IsCanonicalExtension

section FreeCaba

variable {X C B : Type*} [CompleteBooleanAlgebra C] [CompleteAtomicBooleanAlgebra B]
  {e : BoundedLatticeHom (FreeBooleanAlgebra X) C}

/-- Uniqueness of complete lattice homomorphisms out of a canonical extension `(C, e)` of
`FreeBooleanAlgebra X`: two homomorphisms agreeing on `e (FreeBooleanAlgebra.of x)` for all `x` are
equal. -/
theorem completeLatticeHom_ext_of_free {D : Type*} [CompleteBooleanAlgebra D]
    (he : IsCanonicalExtension e) {g₁ g₂ : CompleteLatticeHom C D}
    (h : ∀ x : X, g₁ (e (FreeBooleanAlgebra.of x)) = g₂ (e (FreeBooleanAlgebra.of x))) :
    g₁ = g₂ := by
  have heq_free : g₁.toBoundedLatticeHom.comp e = g₂.toBoundedLatticeHom.comp e :=
    FreeBooleanAlgebra.hom_ext h
  ext c
  obtain ⟨S, rfl⟩ := he.dense c
  simp_rw [map_iSup, map_iInf]
  exact iSup_congr fun T ↦ iSup_congr fun _ ↦ iInf_congr fun a ↦ iInf_congr fun _ ↦
    DFunLike.congr_fun heq_free a

/-- **Universal property of canonical extensions of free Boolean algebras**: for any canonical
extension `e : FreeBooleanAlgebra X → C` and any complete atomic Boolean algebra `B`, functions
`X → B` correspond bijectively to `CompleteLatticeHom C B` via restriction along
`x ↦ e (FreeBooleanAlgebra.of x)`. -/
noncomputable def freeCabaLiftEquiv (he : IsCanonicalExtension e) :
    (X → B) ≃ CompleteLatticeHom C B where
  toFun g :=
    let h : {b : B // IsAtom b} → StoneSpectrum (FreeBooleanAlgebra X) :=
      fun y ↦ (FreeBooleanAlgebra.stoneSpectrumEquiv X).symm fun x ↦
        @decide (y.1 ≤ g x) (Classical.propDecidable (y.1 ≤ g x))
    (((CompleteAtomicBooleanAlgebra.toSetOfIsAtom (α := B)).symm :
        CompleteLatticeHom (Set {b : B // IsAtom b}) B).comp
      (CompleteLatticeHom.setPreimage h)).comp
      (he.orderIsoStoneSpectrumSet.symm :
        CompleteLatticeHom C (Set (StoneSpectrum (FreeBooleanAlgebra X))))
  invFun g' x := g' (e (FreeBooleanAlgebra.of x))
  left_inv g := funext fun x ↦ by
    apply (CompleteAtomicBooleanAlgebra.toSetOfIsAtom (α := B)).injective
    let h : {b : B // IsAtom b} → StoneSpectrum (FreeBooleanAlgebra X) :=
      fun y ↦ (FreeBooleanAlgebra.stoneSpectrumEquiv X).symm fun x' ↦
        @decide (y.1 ≤ g x') (Classical.propDecidable (y.1 ≤ g x'))
    change CompleteAtomicBooleanAlgebra.toSetOfIsAtom
        ((CompleteAtomicBooleanAlgebra.toSetOfIsAtom (α := B)).symm
          (h ⁻¹' (he.orderIsoStoneSpectrumSet.symm (e (FreeBooleanAlgebra.of x))))) =
      CompleteAtomicBooleanAlgebra.toSetOfIsAtom (g x)
    rw [he.orderIsoStoneSpectrumSet_symm_map, OrderIso.apply_symm_apply]
    ext y
    change FreeBooleanAlgebra.of x ∈ h y ↔ y.1 ≤ g x
    rw [FreeBooleanAlgebra.mem_stoneSpectrumEquiv_symm_iff, FreeBooleanAlgebra.eval_of]
    exact @decide_eq_true_iff (y.1 ≤ g x) (Classical.propDecidable (y.1 ≤ g x))
  right_inv g' := by
    apply he.completeLatticeHom_ext_of_free
    intro x
    apply (CompleteAtomicBooleanAlgebra.toSetOfIsAtom (α := B)).injective
    let h : {b : B // IsAtom b} → StoneSpectrum (FreeBooleanAlgebra X) :=
      fun y ↦ (FreeBooleanAlgebra.stoneSpectrumEquiv X).symm fun x' ↦
        @decide (y.1 ≤ g' (e (FreeBooleanAlgebra.of x'))) (Classical.propDecidable _)
    change CompleteAtomicBooleanAlgebra.toSetOfIsAtom
        ((CompleteAtomicBooleanAlgebra.toSetOfIsAtom (α := B)).symm
          (h ⁻¹' (he.orderIsoStoneSpectrumSet.symm (e (FreeBooleanAlgebra.of x))))) =
      CompleteAtomicBooleanAlgebra.toSetOfIsAtom (g' (e (FreeBooleanAlgebra.of x)))
    rw [he.orderIsoStoneSpectrumSet_symm_map, OrderIso.apply_symm_apply]
    ext y
    change FreeBooleanAlgebra.of x ∈ h y ↔ y.1 ≤ g' (e (FreeBooleanAlgebra.of x))
    rw [FreeBooleanAlgebra.mem_stoneSpectrumEquiv_symm_iff, FreeBooleanAlgebra.eval_of]
    exact @decide_eq_true_iff (y.1 ≤ g' (e (FreeBooleanAlgebra.of x)))
      (Classical.propDecidable _)

@[simp, grind =]
theorem freeCabaLiftEquiv_apply_of (he : IsCanonicalExtension e) (g : X → B) (x : X) :
    he.freeCabaLiftEquiv g (e (FreeBooleanAlgebra.of x)) = g x :=
  congrFun (he.freeCabaLiftEquiv.symm_apply_apply g) x

@[simp, grind =]
theorem freeCabaLiftEquiv_symm_apply (he : IsCanonicalExtension e)
    (g' : CompleteLatticeHom C B) (x : X) :
    he.freeCabaLiftEquiv.symm g' x = g' (e (FreeBooleanAlgebra.of x)) := rfl

/-- Existence and uniqueness form of the universal property of `(C, e)` over `FreeBooleanAlgebra X`
into any `CompleteAtomicBooleanAlgebra B`. -/
theorem existsUnique_completeLatticeHom_of_free (he : IsCanonicalExtension e) (g : X → B) :
    ∃! g' : CompleteLatticeHom C B, ∀ x : X, g' (e (FreeBooleanAlgebra.of x)) = g x :=
  ⟨he.freeCabaLiftEquiv g, he.freeCabaLiftEquiv_apply_of g, fun _ hg' ↦
    he.freeCabaLiftEquiv.symm.injective
      (funext fun x ↦ (hg' x).trans (he.freeCabaLiftEquiv_apply_of g x).symm)⟩

end FreeCaba

end BooleanAlgebra.IsCanonicalExtension

namespace Order.CompAtBoolAlg

/-- Free complete atomic Boolean algebra functor `Type u ⥤ CompAtBoolAlg.{u}`, realized as the
canonical extension of the free Boolean algebra functor
`BoolAlg.free.{u} ⋙ BoolAlg.canonicalExtensionFunctor.{u}`. -/
def free : Type u ⥤ CompAtBoolAlg.{u} :=
  BoolAlg.free.{u} ⋙ BoolAlg.canonicalExtensionFunctor.{u}

@[simp, grind =]
lemma free_obj (X : Type u) :
    free.obj X = CompAtBoolAlg.of (Set (StoneSpectrum (FreeBooleanAlgebra X))) := rfl

@[simp, grind =]
lemma free_map {X Y : Type u} (u : X ⟶ Y) :
    free.map u = CompAtBoolAlg.ofHom
      (CompleteLatticeHom.setPreimage (StoneSpectrum.comap (FreeBooleanAlgebra.map u))) := rfl

/-- Free–forgetful adjunction `CompAtBoolAlg.free.{u} ⊣ forget CompAtBoolAlg.{u}`. -/
noncomputable def freeAdjunction : CompAtBoolAlg.free.{u} ⊣ forget CompAtBoolAlg.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X B ↦
        { toFun := fun f ↦ ↾(fun x : X ↦
            f (StoneSpectrum.canonicalExtensionEmb (FreeBooleanAlgebra X)
              (FreeBooleanAlgebra.of x)))
          invFun := fun g ↦ CompAtBoolAlg.ofHom
            ((StoneSpectrum.isCanonicalExtension_canonicalExtensionEmb
              (FreeBooleanAlgebra X)).freeCabaLiftEquiv g)
          left_inv := fun f ↦ CompAtBoolAlg.hom_ext <|
            (StoneSpectrum.isCanonicalExtension_canonicalExtensionEmb
              (FreeBooleanAlgebra X)).freeCabaLiftEquiv.apply_symm_apply f.hom
          right_inv := fun g ↦ by
            apply ConcreteCategory.hom_ext
            intro x
            exact (StoneSpectrum.isCanonicalExtension_canonicalExtensionEmb
              (FreeBooleanAlgebra X)).freeCabaLiftEquiv_apply_of g x }
      homEquiv_naturality_left_symm := fun {X' X B} u g ↦ by
        apply CompAtBoolAlg.hom_ext
        apply (StoneSpectrum.isCanonicalExtension_canonicalExtensionEmb
          (FreeBooleanAlgebra X')).completeLatticeHom_ext_of_free
        intro x'
        change ((StoneSpectrum.isCanonicalExtension_canonicalExtensionEmb
            (FreeBooleanAlgebra X')).freeCabaLiftEquiv (u ≫ g))
            (StoneSpectrum.canonicalExtensionEmb (FreeBooleanAlgebra X')
              (FreeBooleanAlgebra.of x')) =
          ((StoneSpectrum.isCanonicalExtension_canonicalExtensionEmb
            (FreeBooleanAlgebra X)).freeCabaLiftEquiv g)
            (StoneSpectrum.canonicalExtensionEmb (FreeBooleanAlgebra X)
              (FreeBooleanAlgebra.map u (FreeBooleanAlgebra.of x')))
        rw [BooleanAlgebra.IsCanonicalExtension.freeCabaLiftEquiv_apply_of,
          FreeBooleanAlgebra.map_of,
          BooleanAlgebra.IsCanonicalExtension.freeCabaLiftEquiv_apply_of]
        rfl
      homEquiv_naturality_right := fun {X B B'} f h ↦ by
        apply ConcreteCategory.hom_ext
        intro x
        rfl }

@[grind =]
lemma freeAdjunction_homEquiv_apply {X : Type u} {B : CompAtBoolAlg.{u}}
    (f : free.obj X ⟶ B) (x : X) :
    freeAdjunction.homEquiv X B f x =
      f (StoneSpectrum.canonicalExtensionEmb (FreeBooleanAlgebra X) (FreeBooleanAlgebra.of x)) := by
  simp only [freeAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- Bijection between truth assignments `X → Bool` and subsets `Set X` sending `σ` to
`{x : X | σ x = true}`. -/
noncomputable def boolFunEquivSet (X : Type*) : (X → Bool) ≃ Set X where
  toFun σ := {x : X | σ x = true}
  invFun S x := @decide (x ∈ S) (Classical.propDecidable (x ∈ S))
  left_inv σ := funext fun x ↦ Bool.eq_iff_iff.mpr <| by
    change @decide (σ x = true) (Classical.propDecidable _) = true ↔ σ x = true
    exact @decide_eq_true_iff (σ x = true) (Classical.propDecidable _)
  right_inv S := Set.ext fun x ↦ by
    change @decide (x ∈ S) (Classical.propDecidable _) = true ↔ x ∈ S
    exact @decide_eq_true_iff (x ∈ S) (Classical.propDecidable _)

@[simp, grind =]
lemma mem_boolFunEquivSet_apply {X : Type*} (σ : X → Bool) (x : X) :
    x ∈ boolFunEquivSet X σ ↔ σ x = true := Iff.rfl

/-- Explicit isomorphism in `CompAtBoolAlg` between the free complete atomic Boolean algebra
`CompAtBoolAlg.free.obj X` and the double power-set `CompAtBoolAlg.of (Set (Set X))`. -/
noncomputable def freeIsoDoublePowerset (X : Type u) :
    CompAtBoolAlg.free.obj X ≅ CompAtBoolAlg.of (Set (Set X)) :=
  CompAtBoolAlg.Iso.mk
    (((FreeBooleanAlgebra.stoneSpectrumEquiv X).trans (boolFunEquivSet X)).toOrderIsoSet)

@[grind =]
theorem freeIsoDoublePowerset_hom_of (X : Type u) (x : X) :
    (freeIsoDoublePowerset X).hom
      (StoneSpectrum.canonicalExtensionEmb (FreeBooleanAlgebra X) (FreeBooleanAlgebra.of x)) =
      {S : Set X | x ∈ S} := by
  ext S
  change S ∈ ((FreeBooleanAlgebra.stoneSpectrumEquiv X).trans (boolFunEquivSet X)) ''
      StoneSpectrum.canonicalExtensionEmb (FreeBooleanAlgebra X) (FreeBooleanAlgebra.of x) ↔
    x ∈ S
  rw [Equiv.image_eq_preimage_symm]
  change FreeBooleanAlgebra.of x ∈
      (FreeBooleanAlgebra.stoneSpectrumEquiv X).symm ((boolFunEquivSet X).symm S) ↔ x ∈ S
  rw [FreeBooleanAlgebra.mem_stoneSpectrumEquiv_symm_iff, FreeBooleanAlgebra.eval_of]
  exact @decide_eq_true_iff (x ∈ S) (Classical.propDecidable (x ∈ S))

end Order.CompAtBoolAlg

/-! ### Concrete infinite non-surjectivity and finite surjectivity witnesses -/

namespace StoneSpectrum

/-- Concrete infinite witness on `FreeBooleanAlgebra (ULift.{u} ℕ)`: the Stone canonical extension
embedding is a canonical extension, yet is strictly non-surjective because `FreeBooleanAlgebra`
over an infinite set is atomless whereas `Set (StoneSpectrum _)` possesses singleton atoms. -/
theorem not_surjective_canonicalExtensionEmb_free_nat :
    BooleanAlgebra.IsCanonicalExtension
        (canonicalExtensionEmb (FreeBooleanAlgebra (ULift.{u} ℕ))) ∧
      ¬ Function.Surjective (canonicalExtensionEmb (FreeBooleanAlgebra (ULift.{u} ℕ))) := by
  refine ⟨isCanonicalExtension_canonicalExtensionEmb _, fun hsurj ↦ ?_⟩
  let U₀ : StoneSpectrum (FreeBooleanAlgebra (ULift.{u} ℕ)) :=
    (FreeBooleanAlgebra.stoneSpectrumEquiv (ULift.{u} ℕ)).symm (fun _ ↦ false)
  obtain ⟨a, ha⟩ := hsurj {U₀}
  have ha_ne_bot : a ≠ ⊥ := by
    intro hbot
    rw [hbot, map_bot] at ha
    have hmem : U₀ ∈ (⊥ : Set (StoneSpectrum (FreeBooleanAlgebra (ULift.{u} ℕ)))) :=
      ha.symm ▸ Set.mem_singleton U₀
    exact Set.notMem_empty U₀ hmem
  obtain ⟨b, hb_pos, hba⟩ :=
    BooleanAlgebra.IsAtomless.exists_lt_lt a (bot_lt_iff_ne_bot.mpr ha_ne_bot)
  have hsub : canonicalExtensionEmb _ b ⊆ {U₀} :=
    ha ▸ OrderHomClass.mono (canonicalExtensionEmb _) hba.le
  rcases Set.subset_singleton_iff_eq.mp hsub with hb_empty | hb_eq
  · exact hb_pos.ne' <| basicSet_injective <| by
      rw [← canonicalExtensionEmb_apply, hb_empty, ← canonicalExtensionEmb_apply, map_bot]
      rfl
  · exact hba.ne <| basicSet_injective <| by
      rw [← canonicalExtensionEmb_apply, hb_eq, ← ha, canonicalExtensionEmb_apply]

/-- Concrete finite contrast witness on `FreeBooleanAlgebra (ULift.{u} Bool)`: the Stone canonical
extension embedding is a canonical extension and is surjective. -/
theorem surjective_canonicalExtensionEmb_free_bool :
    BooleanAlgebra.IsCanonicalExtension
        (canonicalExtensionEmb (FreeBooleanAlgebra (ULift.{u} Bool))) ∧
      Function.Surjective (canonicalExtensionEmb (FreeBooleanAlgebra (ULift.{u} Bool))) := by
  refine ⟨isCanonicalExtension_canonicalExtensionEmb _, fun S ↦ ?_⟩
  have hfin : Finite (StoneSpectrum (FreeBooleanAlgebra (ULift.{u} Bool))) :=
    Finite.of_equiv (ULift.{u} Bool → Bool)
      (FreeBooleanAlgebra.stoneSpectrumEquiv (ULift.{u} Bool)).symm
  have hclopen : IsClopen S :=
    ⟨(Set.toFinite S).isClosed, isClosed_compl_iff.mp (Set.toFinite Sᶜ).isClosed⟩
  obtain ⟨a, ha⟩ := basicClopen_surjective ⟨S, hclopen⟩
  exact ⟨a, congrArg (SetLike.coe : TopologicalSpace.Clopens _ → Set _) ha⟩

end StoneSpectrum
