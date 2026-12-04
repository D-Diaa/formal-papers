module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Countable-Cocountable $\sigma$-Algebras, Singleton Generation, and Countable Separation

This module defines the countable-cocountable measurable space $\bm{\Sigma}_{\mathrm{cc}}(\Omega)$
(`MeasurableSpace.countableCocountable`) on an arbitrary type $\Omega$, in which a subset
$M \subseteq \Omega$ is measurable if and only if either $M$ or its complement $\Omega \setminus M$
is countable, and develops its universal, functorial, topological, and cardinal properties:
- Basic measurability and non-measurability characterizations in $\bm{\Sigma}_{\mathrm{cc}}(\Omega)$
  for countable sets, cocountable sets, finite sets, singletons, point separation, and ranges (and
  complements of ranges) of maps indexed by countable sorts.
- The universal order characterization `countableCocountable Ω ≤ m ↔ MeasurableSingletonClass Ω`,
  equality with `MeasurableSpace.generateFrom (Set.range singleton)`, coarse comparison
  `countableCocountable X ≤ borel X` on $T_1$ topological spaces, measurability of maps with
  countable fibers (and in particular injective maps), and induced measurable equivalences
  `MeasurableSpace.countableCocountableMeasurableEquiv`.
- The four-way equivalence (`List.TFAE`) between countability of $\Omega$, discrete collapse
  `countableCocountable Ω = ⊤`, countable generation of $\bm{\Sigma}_{\mathrm{cc}}(\Omega)$, and
  countable separation of $\bm{\Sigma}_{\mathrm{cc}}(\Omega)$, together with existence of
  non-measurable subsets on uncountable types and domain-authentic nontrivial separation witnesses
  on $\mathbb{N}$ and Cantor space $\mathbb{N} \to \mathrm{Bool}$.

## Main declarations

- `MeasurableSpace.countableCocountable`, `MeasurableSpace.countableCocountable_def`,
  `MeasurableSpace.measurableSet_countableCocountable_iff`: the countable-cocountable
  $\sigma$-algebra on $\Omega$ and its defining measurability equivalence.
- `MeasurableSpace.measurableSet_countableCocountable_of_countable`,
  `MeasurableSpace.measurableSet_countableCocountable_of_countable_compl`,
  `MeasurableSpace.measurableSet_countableCocountable_of_finite`,
  `MeasurableSpace.not_measurableSet_countableCocountable_iff`,
  `MeasurableSpace.measurableSingletonClass_countableCocountable`,
  `MeasurableSpace.separatesPoints_countableCocountable`,
  `MeasurableSpace.measurableSet_countableCocountable_range`,
  `MeasurableSpace.measurableSet_countableCocountable_compl_range`: elementary measurability,
  singleton measurability, point separation, and countable-range measurability criteria.
- `MeasurableSpace.countableCocountable_le_iff_measurableSingletonClass`,
  `MeasurableSpace.countableCocountable_le_of_measurableSingletonClass`,
  `MeasurableSpace.countableCocountable_eq_generateFrom_singleton`,
  `MeasurableSpace.countableCocountable_le_borel`: universal property among singleton-measurable
  spaces, singleton generation, and Borel comparison on $T_1$ spaces.
- `MeasurableSpace.measurable_countableCocountable_of_countable_fiber`,
  `MeasurableSpace.measurable_countableCocountable_of_injective`,
  `MeasurableSpace.countableCocountableMeasurableEquiv`,
  `MeasurableSpace.countableCocountableMeasurableEquiv_def`,
  `MeasurableSpace.countableCocountableMeasurableEquiv_apply`,
  `MeasurableSpace.countableCocountableMeasurableEquiv_symm_apply`,
  `MeasurableSpace.countableCocountableMeasurableEquiv_refl`,
  `MeasurableSpace.countableCocountableMeasurableEquiv_trans`: countable-fiber functoriality and
  induced measurable equivalences.
- `MeasurableSpace.countableCocountable_eq_top`,
  `MeasurableSpace.countableCocountable_eq_top_iff`,
  `MeasurableSpace.countablyGenerated_countableCocountable_iff`,
  `MeasurableSpace.countablySeparated_countableCocountable_iff`,
  `MeasurableSpace.countableCocountable_countable_tfae`,
  `MeasurableSpace.exists_not_measurableSet_countableCocountable`: discrete collapse, countable
  generation, countable separation equivalence, and uncountable non-measurability.
- `MeasurableSpace.countableCocountable_nat_eq_top`,
  `MeasurableSpace.countablyGenerated_countableCocountable_nat`,
  `MeasurableSpace.countablySeparated_countableCocountable_nat`,
  `MeasurableSpace.not_measurableSet_countableCocountable_eval_zero_nat_bool`,
  `MeasurableSpace.countableCocountable_nat_bool_ne_top`,
  `MeasurableSpace.not_countablyGenerated_countableCocountable_nat_bool`,
  `MeasurableSpace.not_countablySeparated_countableCocountable_nat_bool`,
  `MeasurableSpace.countableCocountable_nat_bool_lt_borel`: concrete nontrivial positive and
  negative witnesses on $\mathbb{N}$ and $\mathbb{N} \to \mathrm{Bool}$.
-/

@[expose] public section

open Set Cardinal
open scoped MeasureTheory

namespace MeasurableSpace

section Basic

variable {Ω : Type*}

/-- The countable-cocountable measurable space $\bm{\Sigma}_{\mathrm{cc}}(\Omega)$ on a type
$\Omega$, in which a subset $M \subseteq \Omega$ is measurable if and only if $M$ is countable or
its complement $\Omega \setminus M$ is countable. -/
@[instance_reducible]
def countableCocountable (Ω : Type*) : MeasurableSpace Ω where
  MeasurableSet' M := M.Countable ∨ Mᶜ.Countable
  measurableSet_empty := Or.inl countable_empty
  measurableSet_compl M hM := by
    rcases hM with hM | hMc
    · exact Or.inr (by simpa using hM)
    · exact Or.inl hMc
  measurableSet_iUnion f hf := by
    by_cases h : ∀ i, (f i).Countable
    · exact Or.inl (countable_iUnion h)
    · push Not at h
      rcases h with ⟨i, hi⟩
      have hic : (f i)ᶜ.Countable := (hf i).resolve_left hi
      exact Or.inr (hic.mono (compl_subset_compl.mpr (subset_iUnion f i)))

/-- Explicit predicate equation for `MeasurableSpace.countableCocountable`: its underlying
measurable-set predicate maps $M \subseteq \Omega$ to `M.Countable ∨ Mᶜ.Countable`. -/
theorem countableCocountable_def (Ω : Type*) :
    (countableCocountable Ω).MeasurableSet' = fun M : Set Ω ↦ M.Countable ∨ Mᶜ.Countable :=
  rfl

/-- A subset $M \subseteq \Omega$ is measurable in `MeasurableSpace.countableCocountable Ω` if and
only if $M$ is countable or $M^c$ is countable. -/
@[simp, grind =]
theorem measurableSet_countableCocountable_iff {M : Set Ω} :
    MeasurableSet[countableCocountable Ω] M ↔ M.Countable ∨ Mᶜ.Countable :=
  Iff.rfl

/-- Every countable subset of $\Omega$ is measurable in
`MeasurableSpace.countableCocountable Ω`. -/
theorem measurableSet_countableCocountable_of_countable {M : Set Ω} (hM : M.Countable) :
    MeasurableSet[countableCocountable Ω] M :=
  Or.inl hM

/-- Every cocountable subset of $\Omega$ is measurable in
`MeasurableSpace.countableCocountable Ω`. -/
theorem measurableSet_countableCocountable_of_countable_compl {M : Set Ω} (hMc : Mᶜ.Countable) :
    MeasurableSet[countableCocountable Ω] M :=
  Or.inr hMc

/-- Every finite subset of $\Omega$ is measurable in
`MeasurableSpace.countableCocountable Ω`. -/
theorem measurableSet_countableCocountable_of_finite {M : Set Ω} (hM : M.Finite) :
    MeasurableSet[countableCocountable Ω] M :=
  measurableSet_countableCocountable_of_countable hM.countable

/-- A subset $M \subseteq \Omega$ fails to be measurable in
`MeasurableSpace.countableCocountable Ω` if and only if neither $M$ nor $M^c$ is countable. -/
theorem not_measurableSet_countableCocountable_iff {M : Set Ω} :
    ¬ MeasurableSet[countableCocountable Ω] M ↔ ¬ M.Countable ∧ ¬ Mᶜ.Countable := by
  rw [measurableSet_countableCocountable_iff, not_or]

/-- Every singleton subset of $\Omega$ is measurable in
`MeasurableSpace.countableCocountable Ω`. -/
theorem measurableSingletonClass_countableCocountable (Ω : Type*) :
    @MeasurableSingletonClass Ω (countableCocountable Ω) := by
  let : MeasurableSpace Ω := countableCocountable Ω
  exact ⟨fun x ↦ Or.inl (countable_singleton x)⟩

/-- The countable-cocountable $\sigma$-algebra on $\Omega$ separates points. -/
theorem separatesPoints_countableCocountable (Ω : Type*) :
    @SeparatesPoints Ω (countableCocountable Ω) := by
  let : MeasurableSpace Ω := countableCocountable Ω
  have : MeasurableSingletonClass Ω := measurableSingletonClass_countableCocountable Ω
  infer_instance

/-- For any countable sort $\iota$ and map $f : \iota \to \Omega$, the range `Set.range f` is
measurable in `MeasurableSpace.countableCocountable Ω`. -/
theorem measurableSet_countableCocountable_range {ι : Sort*} [Countable ι] (f : ι → Ω) :
    MeasurableSet[countableCocountable Ω] (range f) :=
  Or.inl (countable_range f)

/-- For any countable sort $\iota$ and map $f : \iota \to \Omega$, the complement `(Set.range f)ᶜ`
is measurable in `MeasurableSpace.countableCocountable Ω`. -/
theorem measurableSet_countableCocountable_compl_range {ι : Sort*} [Countable ι] (f : ι → Ω) :
    MeasurableSet[countableCocountable Ω] (range f)ᶜ :=
  measurableSet_countableCocountable_of_countable_compl (by simpa using countable_range f)

end Basic

section UniversalAndFunctorial

variable {Ω Ω' Ω'' : Type*}

/-- A measurable space $m$ on $\Omega$ contains `MeasurableSpace.countableCocountable Ω` if and only
if every singleton in $\Omega$ is $m$-measurable. -/
@[simp]
theorem countableCocountable_le_iff_measurableSingletonClass {m : MeasurableSpace Ω} :
    countableCocountable Ω ≤ m ↔ @MeasurableSingletonClass Ω m := by
  refine ⟨fun h ↦ ⟨fun x ↦ h _ (Or.inl (countable_singleton x))⟩, fun h M hM ↦ ?_⟩
  rcases hM with hM | hMc
  · exact hM.measurableSet
  · exact MeasurableSet.of_compl hMc.measurableSet

/-- The countable-cocountable $\sigma$-algebra on $\Omega$ is coarser than every measurable space on
$\Omega$ in which singletons are measurable. -/
theorem countableCocountable_le_of_measurableSingletonClass [m : MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] :
    countableCocountable Ω ≤ m :=
  countableCocountable_le_iff_measurableSingletonClass.mpr inferInstance

/-- The countable-cocountable $\sigma$-algebra on $\Omega$ coincides with the $\sigma$-algebra
generated by all singleton subsets of $\Omega$. -/
theorem countableCocountable_eq_generateFrom_singleton (Ω : Type*) :
    countableCocountable Ω = generateFrom (range (singleton : Ω → Set Ω)) := by
  refine le_antisymm ?_ ?_
  · rw [countableCocountable_le_iff_measurableSingletonClass]
    let : MeasurableSpace Ω := generateFrom (range (singleton : Ω → Set Ω))
    exact ⟨fun x ↦ measurableSet_generateFrom ⟨x, rfl⟩⟩
  · refine generateFrom_le ?_
    rintro _ ⟨x, rfl⟩
    exact Or.inl (countable_singleton x)

/-- On any $T_1$ topological space $X$, the countable-cocountable $\sigma$-algebra is coarser than
the Borel $\sigma$-algebra `borel X`. -/
theorem countableCocountable_le_borel (X : Type*) [TopologicalSpace X] [T1Space X] :
    countableCocountable X ≤ borel X := by
  rw [countableCocountable_le_iff_measurableSingletonClass]
  borelize X
  infer_instance

/-- Any map $f : \Omega \to \Omega'$ whose point fibers $f^{-1}(\{y\})$ are all countable is
measurable from `MeasurableSpace.countableCocountable Ω` to
`MeasurableSpace.countableCocountable Ω'`. -/
theorem measurable_countableCocountable_of_countable_fiber {f : Ω → Ω'}
    (hf : ∀ y : Ω', (f ⁻¹' {y}).Countable) :
    @Measurable Ω Ω' (countableCocountable Ω) (countableCocountable Ω') f := by
  intro s hs
  rcases hs with hs | hsc
  · refine Or.inl ?_
    have hpre : f ⁻¹' s = ⋃ y ∈ s, f ⁻¹' {y} := by
      ext x
      simp
    rw [hpre]
    exact hs.biUnion fun y _ ↦ hf y
  · refine Or.inr ?_
    have hpre : (f ⁻¹' s)ᶜ = ⋃ y ∈ sᶜ, f ⁻¹' {y} := by
      ext x
      simp
    rw [hpre]
    exact hsc.biUnion fun y _ ↦ hf y

/-- Every injective map $f : \Omega \to \Omega'$ is measurable between countable-cocountable
measurable spaces. -/
theorem measurable_countableCocountable_of_injective {f : Ω → Ω'} (hf : Function.Injective f) :
    @Measurable Ω Ω' (countableCocountable Ω) (countableCocountable Ω') f :=
  measurable_countableCocountable_of_countable_fiber fun y ↦
    (countable_singleton y).preimage hf

/-- Every bijection $e : \Omega \simeq \Omega'$ induces a canonical measurable equivalence between
`MeasurableSpace.countableCocountable Ω` and `MeasurableSpace.countableCocountable Ω'`. -/
def countableCocountableMeasurableEquiv (e : Ω ≃ Ω') :
    @MeasurableEquiv Ω Ω' (countableCocountable Ω) (countableCocountable Ω') :=
  @MeasurableEquiv.mk Ω Ω' (countableCocountable Ω) (countableCocountable Ω') e
    (measurable_countableCocountable_of_injective e.injective)
    (measurable_countableCocountable_of_injective e.symm.injective)

/-- Explicit constructor equation for `MeasurableSpace.countableCocountableMeasurableEquiv`. -/
theorem countableCocountableMeasurableEquiv_def (e : Ω ≃ Ω') :
    countableCocountableMeasurableEquiv e =
      @MeasurableEquiv.mk Ω Ω' (countableCocountable Ω) (countableCocountable Ω') e
        (measurable_countableCocountable_of_injective e.injective)
        (measurable_countableCocountable_of_injective e.symm.injective) :=
  rfl

/-- Applying `MeasurableSpace.countableCocountableMeasurableEquiv e` evaluates the underlying
equivalence `e`. -/
@[simp, grind =]
theorem countableCocountableMeasurableEquiv_apply (e : Ω ≃ Ω') (x : Ω) :
    @DFunLike.coe (@MeasurableEquiv Ω Ω' (countableCocountable Ω) (countableCocountable Ω'))
      Ω (fun _ ↦ Ω')
      (@EquivLike.toFunLike _ _ _ (@MeasurableEquiv.instEquivLike Ω Ω'
        (countableCocountable Ω) (countableCocountable Ω')))
      (countableCocountableMeasurableEquiv e) x = e x :=
  rfl

/-- Applying the inverse of `MeasurableSpace.countableCocountableMeasurableEquiv e` evaluates
`e.symm`. -/
@[simp, grind =]
theorem countableCocountableMeasurableEquiv_symm_apply (e : Ω ≃ Ω') (y : Ω') :
    @DFunLike.coe (@MeasurableEquiv Ω' Ω (countableCocountable Ω') (countableCocountable Ω))
      Ω' (fun _ ↦ Ω)
      (@EquivLike.toFunLike _ _ _ (@MeasurableEquiv.instEquivLike Ω' Ω
        (countableCocountable Ω') (countableCocountable Ω)))
      (@MeasurableEquiv.symm Ω Ω' (countableCocountable Ω) (countableCocountable Ω')
        (countableCocountableMeasurableEquiv e)) y = e.symm y :=
  rfl

/-- `MeasurableSpace.countableCocountableMeasurableEquiv` sends `Equiv.refl Ω` to the identity
measurable equivalence. -/
@[simp]
theorem countableCocountableMeasurableEquiv_refl (Ω : Type*) :
    countableCocountableMeasurableEquiv (Equiv.refl Ω) =
      @MeasurableEquiv.refl Ω (countableCocountable Ω) :=
  rfl

/-- `MeasurableSpace.countableCocountableMeasurableEquiv` respects composition of equivalences. -/
@[simp]
theorem countableCocountableMeasurableEquiv_trans (e₁ : Ω ≃ Ω') (e₂ : Ω' ≃ Ω'') :
    countableCocountableMeasurableEquiv (e₁.trans e₂) =
      @MeasurableEquiv.trans Ω Ω' Ω'' (countableCocountable Ω) (countableCocountable Ω')
        (countableCocountable Ω'') (countableCocountableMeasurableEquiv e₁)
        (countableCocountableMeasurableEquiv e₂) :=
  rfl

end UniversalAndFunctorial

section CountabilityTFAE

variable {Ω : Type*}

/-- Every uncountable type $\Omega$ admits a subset $M \subseteq \Omega$ such that neither $M$ nor
its complement $M^c$ is countable, constructed by splitting $\Omega$ via `#(Ω × Bool) = #Ω`. -/
private theorem exists_not_countable_and_not_countable_compl (hnc : ¬ Countable Ω) :
    ∃ M : Set Ω, ¬ M.Countable ∧ ¬ Mᶜ.Countable := by
  have : Infinite Ω := by
    rw [← not_finite_iff_infinite]
    exact fun hf ↦ hnc hf.to_countable
  have hcard : #(Ω × Bool) = #Ω := by
    rw [mk_prod, lift_uzero, mk_bool, Cardinal.lift_ofNat,
      mul_eq_left (aleph0_le_mk Ω) (ofNat_le_aleph0.trans (aleph0_le_mk Ω)) two_ne_zero]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let f : Ω → Ω := fun x ↦ e (x, true)
  let g : Ω → Ω := fun x ↦ e (x, false)
  have hf : Function.Injective f := fun _ _ hxy ↦ congrArg Prod.fst (e.injective hxy)
  have hg : Function.Injective g := fun _ _ hxy ↦ congrArg Prod.fst (e.injective hxy)
  refine ⟨range f, ?_, ?_⟩
  · intro hc
    have := hc.to_subtype
    exact hnc ((Equiv.ofInjective f hf).countable_iff.mpr inferInstance)
  · intro hc
    have hsub : range g ⊆ (range f)ᶜ := by
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact Bool.false_ne_true (congrArg Prod.snd (e.injective hy.symm))
    have := (hc.mono hsub).to_subtype
    exact hnc ((Equiv.ofInjective g hg).countable_iff.mpr inferInstance)

/-- On a countable type $\Omega$, the countable-cocountable $\sigma$-algebra coincides with the
discrete measurable space `⊤`. -/
@[simp]
theorem countableCocountable_eq_top [Countable Ω] :
    countableCocountable Ω = ⊤ :=
  top_unique fun M _ ↦ Or.inl (to_countable M)

/-- The countable-cocountable $\sigma$-algebra on $\Omega$ equals the discrete measurable space `⊤`
if and only if $\Omega$ is countable. -/
theorem countableCocountable_eq_top_iff :
    countableCocountable Ω = ⊤ ↔ Countable Ω := by
  refine ⟨fun h ↦ ?_, fun _ ↦ countableCocountable_eq_top⟩
  by_contra hnc
  obtain ⟨M, hM, hMc⟩ := exists_not_countable_and_not_countable_compl hnc
  have hmeas : MeasurableSet[countableCocountable Ω] M := by
    rw [h]
    exact measurableSet_top
  exact (measurableSet_countableCocountable_iff.mp hmeas).elim hM hMc

/-- The countable-cocountable measurable space on $\Omega$ is countably separated if and only if
$\Omega$ is countable. -/
theorem countablySeparated_countableCocountable_iff :
    @CountablySeparated Ω (countableCocountable Ω) ↔ Countable Ω := by
  let : MeasurableSpace Ω := countableCocountable Ω
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨S, hSc, hSm, hS⟩ := exists_countable_separating Ω MeasurableSet univ
    classical
    let A : Set Ω := (⋃ (s ∈ S) (_ : s.Countable), s) ∪ (⋃ (s ∈ S) (_ : ¬ s.Countable), sᶜ)
    have hAc : A.Countable := by
      refine Countable.union ?_ ?_
      · exact hSc.biUnion fun s _ ↦ countable_iUnion fun hc ↦ hc
      · refine hSc.biUnion fun s hs ↦ countable_iUnion fun hnc ↦ ?_
        exact (measurableSet_countableCocountable_iff.mp (hSm s hs)).resolve_left hnc
    have hsub : Aᶜ.Subsingleton := by
      intro x hx y hy
      refine hS x (mem_univ x) y (mem_univ y) fun s hs ↦ ?_
      by_cases hsc : s.Countable
      · have hxs : x ∉ s := fun hmem ↦ hx (Or.inl (mem_biUnion hs (mem_iUnion.mpr ⟨hsc, hmem⟩)))
        have hys : y ∉ s := fun hmem ↦ hy (Or.inl (mem_biUnion hs (mem_iUnion.mpr ⟨hsc, hmem⟩)))
        exact iff_of_false hxs hys
      · have hxs : x ∈ s := by
          by_contra hxns
          exact hx (Or.inr (mem_biUnion hs (mem_iUnion.mpr ⟨hsc, hxns⟩)))
        have hys : y ∈ s := by
          by_contra hyns
          exact hy (Or.inr (mem_biUnion hs (mem_iUnion.mpr ⟨hsc, hyns⟩)))
        exact iff_of_true hxs hys
    have huniv : (univ : Set Ω).Countable := by
      rw [← union_compl_self A]
      exact hAc.union hsub.countable
    exact countable_univ_iff.mp huniv
  · have : SeparatesPoints Ω := separatesPoints_countableCocountable Ω
    infer_instance

/-- The countable-cocountable measurable space on $\Omega$ is countably generated if and only if
$\Omega$ is countable. -/
theorem countablyGenerated_countableCocountable_iff :
    @CountablyGenerated Ω (countableCocountable Ω) ↔ Countable Ω := by
  let : MeasurableSpace Ω := countableCocountable Ω
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  have : SeparatesPoints Ω := separatesPoints_countableCocountable Ω
  exact countablySeparated_countableCocountable_iff.mp inferInstance

/-- Four-way equivalence (`List.TFAE`) for `MeasurableSpace.countableCocountable Ω`: countability
of $\Omega$, equality with the discrete $\sigma$-algebra `⊤`, countable generation, and countable
separation are all equivalent. -/
theorem countableCocountable_countable_tfae (Ω : Type*) :
    List.TFAE [Countable Ω, countableCocountable Ω = ⊤,
      @CountablyGenerated Ω (countableCocountable Ω),
      @CountablySeparated Ω (countableCocountable Ω)] := by
  tfae_have 1 ↔ 2 := countableCocountable_eq_top_iff.symm
  tfae_have 3 ↔ 1 := countablyGenerated_countableCocountable_iff
  tfae_have 4 ↔ 1 := countablySeparated_countableCocountable_iff
  tfae_finish

/-- On any uncountable type $\Omega$, there exists a subset $M \subseteq \Omega$ that is not
measurable with respect to `MeasurableSpace.countableCocountable Ω`. -/
theorem exists_not_measurableSet_countableCocountable [Uncountable Ω] :
    ∃ M : Set Ω, ¬ MeasurableSet[countableCocountable Ω] M := by
  obtain ⟨M, hM, hMc⟩ := exists_not_countable_and_not_countable_compl (not_countable (α := Ω))
  exact ⟨M, fun hm ↦ (measurableSet_countableCocountable_iff.mp hm).elim hM hMc⟩

end CountabilityTFAE

section Witnesses

/-- Cantor's theorem shows that Cantor space `ℕ → Bool` is uncountable. -/
private local instance instUncountableNatBool : Uncountable (ℕ → Bool) := by
  rw [← aleph0_lt_mk_iff, mk_arrow, mk_bool, mk_nat, lift_id, lift_id]
  exact cantor ℵ₀

/-- Positive nontrivial witness on $\mathbb{N}$: the countable-cocountable $\sigma$-algebra on
$\mathbb{N}$ coincides with the discrete $\sigma$-algebra `⊤`. -/
theorem countableCocountable_nat_eq_top :
    countableCocountable ℕ = ⊤ :=
  countableCocountable_eq_top

/-- Positive nontrivial witness on $\mathbb{N}$: `MeasurableSpace.countableCocountable ℕ` is
countably generated. -/
theorem countablyGenerated_countableCocountable_nat :
    @CountablyGenerated ℕ (countableCocountable ℕ) :=
  countablyGenerated_countableCocountable_iff.mpr inferInstance

/-- Positive nontrivial witness on $\mathbb{N}$: `MeasurableSpace.countableCocountable ℕ` is
countably separated. -/
theorem countablySeparated_countableCocountable_nat :
    @CountablySeparated ℕ (countableCocountable ℕ) :=
  countablySeparated_countableCocountable_iff.mpr inferInstance

/-- Explicit non-measurable cylinder witness on Cantor space `ℕ → Bool`: the coordinate cylinder
`{x : ℕ → Bool | x 0 = true}` is not measurable in
`MeasurableSpace.countableCocountable (ℕ → Bool)` because both it and its complement are in
bijection with `ℕ → Bool`. -/
theorem not_measurableSet_countableCocountable_eval_zero_nat_bool :
    ¬ MeasurableSet[countableCocountable (ℕ → Bool)] {x : ℕ → Bool | x 0 = true} := by
  rw [not_measurableSet_countableCocountable_iff]
  let consBool : Bool → (ℕ → Bool) → (ℕ → Bool) :=
    fun b x n ↦ match n with | 0 => b | k + 1 => x k
  have hcons : ∀ b : Bool, Function.Injective (consBool b) :=
    fun b _ _ h ↦ funext fun k ↦ congr_fun h (k + 1)
  refine ⟨fun hc ↦ ?_, fun hcc ↦ ?_⟩
  · have hsub : range (consBool true) ⊆ {x : ℕ → Bool | x 0 = true} := by
      rintro _ ⟨x, rfl⟩
      rfl
    have := (hc.mono hsub).to_subtype
    exact not_countable (α := ℕ → Bool)
      ((Equiv.ofInjective (consBool true) (hcons true)).countable_iff.mpr inferInstance)
  · have hsub : range (consBool false) ⊆ {x : ℕ → Bool | x 0 = true}ᶜ := by
      rintro _ ⟨x, rfl⟩ (h0 : consBool false x 0 = true)
      exact Bool.false_ne_true h0
    have := (hcc.mono hsub).to_subtype
    exact not_countable (α := ℕ → Bool)
      ((Equiv.ofInjective (consBool false) (hcons false)).countable_iff.mpr inferInstance)

/-- Negative nontrivial witness on `ℕ → Bool`: `MeasurableSpace.countableCocountable (ℕ → Bool)` is
strictly coarser than the discrete $\sigma$-algebra `⊤`. -/
theorem countableCocountable_nat_bool_ne_top :
    countableCocountable (ℕ → Bool) ≠ ⊤ :=
  countableCocountable_eq_top_iff.not.mpr not_countable

/-- Negative nontrivial witness on `ℕ → Bool`: `MeasurableSpace.countableCocountable (ℕ → Bool)` is
not countably generated. -/
theorem not_countablyGenerated_countableCocountable_nat_bool :
    ¬ @CountablyGenerated (ℕ → Bool) (countableCocountable (ℕ → Bool)) :=
  countablyGenerated_countableCocountable_iff.not.mpr not_countable

/-- Negative nontrivial witness on `ℕ → Bool`: `MeasurableSpace.countableCocountable (ℕ → Bool)` is
not countably separated. -/
theorem not_countablySeparated_countableCocountable_nat_bool :
    ¬ @CountablySeparated (ℕ → Bool) (countableCocountable (ℕ → Bool)) :=
  countablySeparated_countableCocountable_iff.not.mpr not_countable

/-- Strict topological separation witness on Cantor space `ℕ → Bool`:
`MeasurableSpace.countableCocountable (ℕ → Bool)` is strictly coarser than `borel (ℕ → Bool)`. -/
theorem countableCocountable_nat_bool_lt_borel :
    countableCocountable (ℕ → Bool) < borel (ℕ → Bool) := by
  refine lt_of_le_of_ne (countableCocountable_le_borel (ℕ → Bool)) fun heq ↦ ?_
  have hopen : IsOpen {x : ℕ → Bool | x 0 = true} := by
    change IsOpen ((fun x : ℕ → Bool ↦ x 0) ⁻¹' {true})
    exact (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply 0)
  have hborel : MeasurableSet[borel (ℕ → Bool)] {x : ℕ → Bool | x 0 = true} :=
    measurableSet_generateFrom hopen
  exact not_measurableSet_countableCocountable_eval_zero_nat_bool (heq ▸ hborel)

end Witnesses

end MeasurableSpace
