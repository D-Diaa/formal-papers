/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.RegularCategory.ConcreteCategory.Epireflective
public import PaperLib.Order.Filter.Character.Defs
public import PaperLib.SetTheory.FineStructureDeterminacy.LargeCardinals
public import PaperLib.Topology.UniformSpace.AdherenceDuality
public import PaperLib.Topology.UniformSpace.KentCat

/-!
# Filter Classes, Relational Pushforwards, Filter Adherence, and Epireflectivity

Relational filter pushforwards (`Filter.relMap`), filter classes (`FilterConvergence.FilterClass`),
relational subfunctors (`FilterConvergence.IsRelSubfunctor`), $F_0$-composable classes
(`FilterConvergence.IsF0Composable`), filter adherence (`FilterConvergence.filterAdherence`),
$\mathbb{D}$-adherence-determined convergence spaces (`FilterConvergence.IsAdherenceDetermined`),
and the adherence modification (`FilterConvergence.adherenceMod`). For every $F_0$-composable
class $\mathbb{D}$, `FilterConvergence.adherenceMod` gives an idempotent Kent reflector making
`CategoryTheory.KentCat.fixAdherence` epireflective in `CategoryTheory.KentCat`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Filter.relMap`: relational filter pushforward along `R : X → Y → Prop`.
- `FilterConvergence.FilterClass`, `FilterConvergence.IsRelSubfunctor`,
  `FilterConvergence.IsF0Composable`: filter classes across universe `u`, relational subfunctors,
  and $F_0$-composable filter classes.
- `FilterConvergence.principalFilters`, `FilterConvergence.countablyBasedFilters`,
  `FilterConvergence.cardBasedFilters`, `FilterConvergence.kappaCompleteFilters`,
  `FilterConvergence.properFilters`, `FilterConvergence.ultrafilters`,
  `FilterConvergence.sequentialFilters`: standard classes of proper filters.
- `FilterConvergence.filterAdherence`, `FilterConvergence.IsAdherenceDetermined`,
  `FilterConvergence.adherenceMod`, `FilterConvergence.adherenceKent`: filter adherence,
  $\mathbb{D}$-adherence determination, and adherence modifications.
- `CategoryTheory.KentCat.fixAdherence`, `CategoryTheory.KentCat.adherenceReflectorObj`,
  `CategoryTheory.KentCat.adherenceReflectorUnit`,
  `CategoryTheory.KentCat.reflectiveFixAdherence`: epireflective subcategory of
  $\mathbb{D}$-adherence-determined Kent spaces and its reflector.

## Main results

- `Filter.relMap_graph_eq_map`, `Filter.relMap_preimage_eq_comap`, `Filter.relMap_comp`,
  `Filter.neBot_relMap_iff`, `Filter.isCountablyGenerated_iff_exists_countable_isBaseFor`:
  basic calculus of relational filter pushforwards and countable filter bases.
- `FilterConvergence.isF0Composable_principalFilters`,
  `FilterConvergence.isF0Composable_cardBasedFilters_aleph`,
  `FilterConvergence.isF0Composable_countablyBasedFilters`,
  `FilterConvergence.isF0Composable_kappaCompleteFilters`,
  `FilterConvergence.isF0Composable_properFilters`: $F_0$-composability of standard filter
  classes, alongside non-examples `FilterConvergence.not_isF0Composable_ultrafilters`,
  `FilterConvergence.not_isF0Composable_sequentialFilters`, and
  `FilterConvergence.not_isRelSubfunctor_properFilters`.
- `FilterConvergence.isKentSpace_adherenceMod`, `FilterConvergence.IsContinuous.adherenceMod`,
  `FilterConvergence.adherenceMod_idem`,
  `FilterConvergence.isAdherenceDetermined_iff_adherenceMod_eq`,
  `FilterConvergence.adherenceMod_minimal`,
  `FilterConvergence.isAdherenceDetermined_principalFilters_iff_isPretopologicalSpace`,
  `FilterConvergence.isAdherenceDetermined_ultrafilters_iff_isChoquetSpace`,
  `FilterConvergence.isAdherenceDetermined_properFilters_iff_isChoquetSpace`:
  universal properties of the adherence modification and identifications with pretopological and
  Choquet modifications.
- `CategoryTheory.KentCat.isEpireflective_fixAdherence`: epireflectivity of `fixAdherence D` in
  `CategoryTheory.KentCat` for every $F_0$-composable filter class `D`, together with separating
  witnesses on `sierpinskiObj`, `twoRayObj`, `principalChoquetObj`, and `countableAdherenceObj`.

## References

- S. Dolecki and F. Mynard, *Convergence Foundations of Topology*, World Scientific, 2013,
  doi:10.1142/9012.
- R. Beattie and H.-P. Butzmann, *Convergence Structures and Applications to Functional Analysis*,
  Springer, 2002, doi:10.1007/978-94-015-9942-9.

## Tags

filter class, relational pushforward, filter adherence, adherence modification, Kent space,
epireflective subcategory
-/

public section

section RelationalFilterMap
namespace Filter
open Cardinal
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}

/-- Relational filter pushforward `Filter.relMap R F` along `R : X → Y → Prop`. -/
def relMap (R : X → Y → Prop) (F : Filter X) : Filter Y where
  sets := { B : Set Y | ∃ A ∈ F, ∀ x ∈ A, ∀ y, R x y → y ∈ B }
  univ_sets := ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ ↦ Set.mem_univ _⟩
  sets_of_superset := fun ⟨A, hAF, hA⟩ hsub ↦ ⟨A, hAF, fun x hx y hR ↦ hsub (hA x hx y hR)⟩
  inter_sets := fun ⟨A₁, h₁, hB₁⟩ ⟨A₂, h₂, hB₂⟩ ↦ ⟨A₁ ∩ A₂, Filter.inter_mem h₁ h₂,
    fun x ⟨hx₁, hx₂⟩ y hR ↦ ⟨hB₁ x hx₁ y hR, hB₂ x hx₂ y hR⟩⟩

/-- Definitional unfolding of `(Filter.relMap R F).sets`. -/
lemma relMap_def (R : X → Y → Prop) (F : Filter X) :
    (relMap R F).sets = { B : Set Y | ∃ A ∈ F, ∀ x ∈ A, ∀ y, R x y → y ∈ B } := by rfl

/-- Membership characterization for `Filter.relMap R F`. -/
@[simp, grind =] lemma mem_relMap_iff {R : X → Y → Prop} {F : Filter X} {B : Set Y} :
    B ∈ relMap R F ↔ ∃ A ∈ F, ∀ x ∈ A, ∀ y, R x y → y ∈ B := Iff.rfl

/-- Relational pushforward along equality fixes every filter. -/
@[simp] lemma relMap_id (F : Filter X) : relMap (· = ·) F = F := by
  ext A; exact ⟨fun ⟨B, hBF, hB⟩ ↦ Filter.mem_of_superset hBF fun x hx ↦ hB x hx x rfl,
    fun hA ↦ ⟨A, hA, fun _ hx _ hxy ↦ hxy ▸ hx⟩⟩

/-- Relational pushforward along the graph of `f : X → Y` equals `Filter.map f F`. -/
lemma relMap_graph_eq_map (f : X → Y) (F : Filter X) :
    relMap (fun x y ↦ f x = y) F = Filter.map f F := by
  ext B; exact ⟨fun ⟨A, hAF, hA⟩ ↦ Filter.mem_map.mpr (Filter.mem_of_superset hAF fun x hx ↦
      hA x hx (f x) rfl), fun hB ↦ ⟨f ⁻¹' B, Filter.mem_map.mp hB, fun _ hx _ hxy ↦ hxy ▸ hx⟩⟩

/-- Relational pushforward along the reversed graph of `f : Y → X` equals `Filter.comap f F`. -/
lemma relMap_preimage_eq_comap (f : Y → X) (F : Filter X) :
    relMap (fun x y ↦ f y = x) F = Filter.comap f F := by
  ext B; exact ⟨fun ⟨A, hAF, hA⟩ ↦ Filter.mem_comap.mpr ⟨A, hAF, fun y hy ↦ hA (f y) hy y rfl⟩,
    fun hB ↦ let ⟨A, hAF, hsub⟩ := Filter.mem_comap.mp hB
      ⟨A, hAF, fun _ hx y hxy ↦ hsub (show f y ∈ A from hxy.symm ▸ hx)⟩⟩

/-- Relational pushforward respects relation composition. -/
lemma relMap_comp (S : Y → Z → Prop) (R : X → Y → Prop) (F : Filter X) :
    relMap S (relMap R F) = relMap (fun x z ↦ ∃ y, R x y ∧ S y z) F := by
  ext C; exact ⟨fun ⟨_, ⟨A, hAF, hA⟩, hB⟩ ↦
      ⟨A, hAF, fun x hx z ⟨y, hR, hS⟩ ↦ hB y (hA x hx y hR) z hS⟩,
    fun ⟨A, hAF, hA⟩ ↦ ⟨{ y | ∃ x ∈ A, R x y }, ⟨A, hAF, fun x hx y hR ↦ ⟨x, hx, hR⟩⟩,
      fun _ ⟨x, hx, hR⟩ z hS ↦ hA x hx z ⟨_, hR, hS⟩⟩⟩

/-- Relational pushforward of a principal filter `𝓟 A` is the principal relational image. -/
@[simp] lemma relMap_principal (R : X → Y → Prop) (A : Set X) :
    relMap R (𝓟 A) = 𝓟 { y : Y | ∃ x ∈ A, R x y } := by
  ext B; simp only [mem_relMap_iff, Filter.mem_principal]
  exact ⟨fun ⟨_, hA', hB⟩ _ ⟨x, hx, hR⟩ ↦ hB x (hA' hx) _ hR,
    fun hsub ↦ ⟨A, Set.Subset.rfl, fun x hx y hR ↦ hsub ⟨x, hx, hR⟩⟩⟩

/-- Relational pushforward of `pure x` is the principal filter on `{y | R x y}`. -/
@[simp] lemma relMap_pure (R : X → Y → Prop) (x : X) :
    relMap R (pure x) = 𝓟 { y : Y | R x y } := by
  rw [← Filter.principal_singleton, relMap_principal]
  simp only [Set.mem_singleton_iff, exists_eq_left]

/-- Monotonicity of `Filter.relMap R` in the filter argument. -/
lemma relMap_mono (R : X → Y → Prop) {F₁ F₂ : Filter X} (hF : F₁ ≤ F₂) :
    relMap R F₁ ≤ relMap R F₂ := fun _ ⟨A, hA, hB⟩ ↦ ⟨A, hF hA, hB⟩

/-- Monotonicity of `Filter.relMap` in the relation argument. -/
lemma relMap_mono_rel {R₁ R₂ : X → Y → Prop} (hR : ∀ x y, R₁ x y → R₂ x y) (F : Filter X) :
    relMap R₁ F ≤ relMap R₂ F := fun _ ⟨A, hA, hB⟩ ↦ ⟨A, hA, fun x hx y hy ↦ hB x hx y (hR x y hy)⟩

/-- `(relMap R F).NeBot` iff every `A ∈ F` meets `{x | ∃ y, R x y}`. -/
lemma neBot_relMap_iff {R : X → Y → Prop} {F : Filter X} :
    (relMap R F).NeBot ↔ ∀ A ∈ F, ∃ x ∈ A, ∃ y : Y, R x y := by
  rw [Filter.neBot_iff, Ne, ← Filter.empty_mem_iff_bot, mem_relMap_iff]
  simp only [Set.mem_empty_iff_false, imp_false]; push Not; exact forall₂_congr fun _ _ ↦ by simp

/-- Relational images preserve filter bases under inclusion. -/
lemma IsBaseFor.relMap_image {R : X → Y → Prop} {F : Filter X} {ℬ : Set (Set X)}
    (hℬ : PaperLib.Filter.IsBaseFor F ℬ) :
    PaperLib.Filter.IsBaseFor (relMap R F) ((fun A ↦ { y : Y | ∃ x ∈ A, R x y }) '' ℬ) :=
  ⟨fun _ ⟨A, hA, h⟩ ↦ h ▸ ⟨A, hℬ.1 hA, fun x hx _ hR ↦ ⟨x, hx, hR⟩⟩, fun _ ⟨A₀, hA₀, hs⟩ ↦
    let ⟨A, hA, hAA₀⟩ := hℬ.2 A₀ hA₀
    ⟨{ y : Y | ∃ x ∈ A, R x y }, ⟨A, hA, rfl⟩, fun _ ⟨x, hx, hR⟩ ↦ hs x (hAA₀ hx) _ hR⟩⟩

/-- Pairwise intersections of bases for `F` and `G` form a base for `F ⊓ G`. -/
lemma IsBaseFor.inf {F G : Filter X} {ℬ₁ ℬ₂ : Set (Set X)}
    (h₁ : PaperLib.Filter.IsBaseFor F ℬ₁) (h₂ : PaperLib.Filter.IsBaseFor G ℬ₂) :
    PaperLib.Filter.IsBaseFor (F ⊓ G) ((fun p : ℬ₁ × ℬ₂ ↦ p.1.1 ∩ p.2.1) '' Set.univ) :=
  ⟨fun _ ⟨⟨⟨A, hA⟩, ⟨B, hB⟩⟩, _, h⟩ ↦ h ▸ Filter.inter_mem_inf (h₁.1 hA) (h₂.1 hB), fun _ hS ↦ by
    rcases Filter.mem_inf_iff.mp hS with ⟨T₁, hT₁, T₂, hT₂, rfl⟩
    rcases h₁.2 T₁ hT₁ with ⟨A, hA, hAT₁⟩; rcases h₂.2 T₂ hT₂ with ⟨B, hB, hBT₂⟩
    exact ⟨A ∩ B, ⟨⟨⟨A, hA⟩, ⟨B, hB⟩⟩, trivial, rfl⟩, Set.inter_subset_inter hAT₁ hBT₂⟩⟩

/-- Relational pushforwards preserve `μ`-completeness of filters. -/
lemma IsKappaComplete.relMap {μ : Cardinal.{u}} {X Y : Type u} {F : Filter X}
    (hF : F.IsKappaComplete μ) (R : X → Y → Prop) : (relMap R F).IsKappaComplete μ := by
  intro _ hι _ hg; choose A hAF hAg using hg
  exact ⟨⋂ i, A i, hF hι A hAF, fun x hx y hR ↦
    Set.mem_iInter.mpr fun i ↦ hAg i x (Set.mem_iInter.mp hx i) y hR⟩

/-- Binary infima preserve `μ`-completeness of filters. -/
lemma IsKappaComplete.inf {μ : Cardinal.{u}} {X : Type u} {D₁ D₂ : Filter X}
    (h₁ : D₁.IsKappaComplete μ) (h₂ : D₂.IsKappaComplete μ) : (D₁ ⊓ D₂).IsKappaComplete μ := by
  intro ι hι f hf
  have hex : ∀ i : ι, ∃ A ∈ D₁, ∃ B ∈ D₂, A ∩ B ⊆ f i := fun i ↦
    let ⟨A, hA, B, hB, hAB⟩ := Filter.mem_inf_iff.mp (hf i); ⟨A, hA, B, hB, hAB.symm.subset⟩
  choose A hA B hB hsub using hex
  exact Filter.mem_of_superset (Filter.inter_mem_inf (h₁ hι A hA) (h₂ hι B hB)) fun _ ⟨hxA, hxB⟩ ↦
    Set.mem_iInter.mpr fun i ↦ hsub i ⟨Set.mem_iInter.mp hxA i, Set.mem_iInter.mp hxB i⟩

/-- A filter is countably generated iff it admits a countable base under inclusion. -/
theorem isCountablyGenerated_iff_exists_countable_isBaseFor {F : Filter X} :
    F.IsCountablyGenerated ↔ ∃ ℬ : Set (Set X), PaperLib.Filter.IsBaseFor F ℬ ∧ ℬ.Countable := by
  refine ⟨fun h ↦ ?_, fun ⟨ℬ, hℬ, hcount⟩ ↦
    ⟨ℬ, hcount, (PaperLib.Filter.IsBaseFor.filter_generate_eq hℬ).symm⟩⟩
  have : F.IsCountablyGenerated := h; rcases Filter.exists_antitone_basis F with ⟨x, hx⟩
  exact ⟨Set.range x, ⟨fun _ ⟨n, hn⟩ ↦ hn ▸ hx.mem n, fun A hA ↦
    let ⟨n, hn⟩ := hx.mem_iff.mp hA; ⟨x n, ⟨n, rfl⟩, hn⟩⟩, Set.countable_range x⟩

end Filter
end RelationalFilterMap

section FilterClassesAndComposability
namespace FilterConvergence
open Filter Cardinal
universe u

/-- A class of filters across all types in universe `u`. -/
abbrev FilterClass : Type (u + 1) := ∀ (X : Type u), Set (Filter X)

/-- A filter class `D` is a *relational subfunctor* if closed under all `Filter.relMap`. -/
def IsRelSubfunctor (D : FilterClass.{u}) : Prop :=
  ∀ {X Y : Type u} (R : X → Y → Prop) {F : Filter X}, F ∈ D X → Filter.relMap R F ∈ D Y

/-- Characterization of `FilterConvergence.IsRelSubfunctor`. -/
@[simp, grind =] lemma isRelSubfunctor_iff {D : FilterClass.{u}} : IsRelSubfunctor D ↔
    ∀ {X Y : Type u} (R : X → Y → Prop) {F : Filter X}, F ∈ D X → Filter.relMap R F ∈ D Y := Iff.rfl

/-- A filter class `D` is *$F_0$-composable* if all members are proper, it contains all nonempty
principal filters, and is closed under proper relational pushforwards and proper binary infima. -/
def IsF0Composable (D : FilterClass.{u}) : Prop :=
  (∀ {X : Type u} {F : Filter X}, F ∈ D X → F.NeBot) ∧
    (∀ {X : Type u} {A : Set X}, A.Nonempty → 𝓟 A ∈ D X) ∧
    (∀ {X Y : Type u} (R : X → Y → Prop) {F : Filter X},
      F ∈ D X → (Filter.relMap R F).NeBot → Filter.relMap R F ∈ D Y) ∧
    (∀ {X : Type u} {D₁ D₂ : Filter X},
      D₁ ∈ D X → D₂ ∈ D X → (D₁ ⊓ D₂).NeBot → D₁ ⊓ D₂ ∈ D X)

/-- Unfolding characterization of `FilterConvergence.IsF0Composable`. -/
@[simp, grind =] lemma isF0Composable_iff {D : FilterClass.{u}} : IsF0Composable D ↔
    (∀ {X : Type u} {F : Filter X}, F ∈ D X → F.NeBot) ∧ (∀ {X : Type u} {A : Set X},
      A.Nonempty → 𝓟 A ∈ D X) ∧ (∀ {X Y : Type u} (R : X → Y → Prop) {F : Filter X}, F ∈ D X →
      (Filter.relMap R F).NeBot → Filter.relMap R F ∈ D Y) ∧ (∀ {X : Type u} {D₁ D₂ : Filter X},
      D₁ ∈ D X → D₂ ∈ D X → (D₁ ⊓ D₂).NeBot → D₁ ⊓ D₂ ∈ D X) := Iff.rfl

/-- Every filter in an $F_0$-composable class is proper. -/
lemma IsF0Composable.neBot {D : FilterClass.{u}} (hD : IsF0Composable D) {X : Type u}
    {F : Filter X} (hF : F ∈ D X) : F.NeBot := hD.1 hF

/-- Every nonempty principal filter belongs to an $F_0$-composable class. -/
lemma IsF0Composable.principal_mem {D : FilterClass.{u}} (hD : IsF0Composable D) {X : Type u}
    {A : Set X} (hA : A.Nonempty) : 𝓟 A ∈ D X := hD.2.1 hA

/-- Every pure ultrafilter belongs to an $F_0$-composable class. -/
lemma IsF0Composable.pure_mem {D : FilterClass.{u}} (hD : IsF0Composable D) {X : Type u}
    (x : X) : pure x ∈ D X := Filter.principal_singleton x ▸ hD.principal_mem ⟨x, rfl⟩

/-- Proper relational pushforwards preserve membership in an $F_0$-composable class. -/
lemma IsF0Composable.relMap_mem {D : FilterClass.{u}} (hD : IsF0Composable D) {X Y : Type u}
    (R : X → Y → Prop) {F : Filter X} (hF : F ∈ D X) (hne : (Filter.relMap R F).NeBot) :
    Filter.relMap R F ∈ D Y := hD.2.2.1 R hF hne

/-- Forward map images preserve membership in an $F_0$-composable class. -/
lemma IsF0Composable.map_mem {D : FilterClass.{u}} (hD : IsF0Composable D) {X Y : Type u}
    (f : X → Y) {F : Filter X} (hF : F ∈ D X) : Filter.map f F ∈ D Y :=
  (Filter.relMap_graph_eq_map f F).symm ▸ have : F.NeBot := hD.neBot hF
  hD.relMap_mem _ hF (by rw [Filter.relMap_graph_eq_map]; exact Filter.map_neBot)

/-- Proper filter preimages preserve membership in an $F_0$-composable class. -/
lemma IsF0Composable.comap_mem {D : FilterClass.{u}} (hD : IsF0Composable D) {X Y : Type u}
    (f : Y → X) {F : Filter X} (hF : F ∈ D X) (hne : (Filter.comap f F).NeBot) :
    Filter.comap f F ∈ D Y := (Filter.relMap_preimage_eq_comap f F).symm ▸
  hD.relMap_mem _ hF (by rwa [Filter.relMap_preimage_eq_comap])

/-- Proper binary infima preserve membership in an $F_0$-composable class. -/
lemma IsF0Composable.inf_mem {D : FilterClass.{u}} (hD : IsF0Composable D) {X : Type u}
    {D₁ D₂ : Filter X} (h₁ : D₁ ∈ D X) (h₂ : D₂ ∈ D X) (hne : (D₁ ⊓ D₂).NeBot) :
    D₁ ⊓ D₂ ∈ D X := hD.2.2.2 h₁ h₂ hne

/-- The class of proper principal filters. -/
def principalFilters : FilterClass.{u} := fun X ↦ { F : Filter X | F.NeBot ∧ ∃ A, F = 𝓟 A }

/-- Definitional unfolding of `FilterConvergence.principalFilters`. -/
lemma principalFilters_def (X : Type u) :
    principalFilters X = { F : Filter X | F.NeBot ∧ ∃ A, F = 𝓟 A } := by rfl

/-- Membership characterization for `FilterConvergence.principalFilters`. -/
@[simp, grind =] lemma mem_principalFilters_iff {X : Type u} {F : Filter X} :
    F ∈ principalFilters X ↔ F.NeBot ∧ ∃ A, F = 𝓟 A := Iff.rfl

/-- Characterization of proper principal filters via `Filter.ker`. -/
lemma mem_principalFilters_iff_eq_principal_ker {X : Type u} {F : Filter X} :
    F ∈ principalFilters X ↔ F.NeBot ∧ F = 𝓟 F.ker :=
  ⟨fun ⟨hne, A, hA⟩ ↦ ⟨hne, by rw [hA, Filter.ker_principal]⟩, fun ⟨hne, hk⟩ ↦ ⟨hne, F.ker, hk⟩⟩

/-- The class of proper countably generated filters. -/
def countablyBasedFilters : FilterClass.{u} :=
  fun X ↦ { F : Filter X | F.NeBot ∧ F.IsCountablyGenerated }

/-- Definitional unfolding of `FilterConvergence.countablyBasedFilters`. -/
lemma countablyBasedFilters_def (X : Type u) :
    countablyBasedFilters X = { F : Filter X | F.NeBot ∧ F.IsCountablyGenerated } := by rfl

/-- Membership characterization for `FilterConvergence.countablyBasedFilters`. -/
@[simp, grind =] lemma mem_countablyBasedFilters_iff {X : Type u} {F : Filter X} :
    F ∈ countablyBasedFilters X ↔ F.NeBot ∧ F.IsCountablyGenerated := Iff.rfl

/-- Countably generated proper filters characterized by countable bases under inclusion. -/
lemma mem_countablyBasedFilters_iff_exists_countable_isBaseFor {X : Type u} {F : Filter X} :
    F ∈ countablyBasedFilters X ↔
      F.NeBot ∧ ∃ ℬ : Set (Set X), PaperLib.Filter.IsBaseFor F ℬ ∧ ℬ.Countable := by
  rw [mem_countablyBasedFilters_iff, Filter.isCountablyGenerated_iff_exists_countable_isBaseFor]

/-- Countably generated proper filters characterized by countable antitone bases. -/
lemma mem_countablyBasedFilters_iff_exists_antitone_basis {X : Type u} {F : Filter X} :
    F ∈ countablyBasedFilters X ↔ F.NeBot ∧ ∃ x : ℕ → Set X, F.HasAntitoneBasis x := by
  rw [mem_countablyBasedFilters_iff, Filter.isCountablyGenerated_iff_exists_antitone_basis]

/-- The class of proper filters admitting a base under inclusion of cardinality `< κ`. -/
def cardBasedFilters (κ : Cardinal.{u}) : FilterClass.{u} :=
  fun X ↦ { F : Filter X | F.NeBot ∧ ∃ ℬ : Set (Set X), PaperLib.Filter.IsBaseFor F ℬ ∧ #ℬ < κ }

/-- Definitional unfolding of `FilterConvergence.cardBasedFilters`. -/
lemma cardBasedFilters_def (κ : Cardinal.{u}) (X : Type u) : cardBasedFilters κ X =
    { F : Filter X | F.NeBot ∧ ∃ ℬ : Set (Set X), PaperLib.Filter.IsBaseFor F ℬ ∧ #ℬ < κ } :=
  by rfl

/-- Membership characterization for `FilterConvergence.cardBasedFilters`. -/
@[simp, grind =] lemma mem_cardBasedFilters_iff {κ : Cardinal.{u}} {X : Type u} {F : Filter X} :
    F ∈ cardBasedFilters κ X ↔
      F.NeBot ∧ ∃ ℬ : Set (Set X), PaperLib.Filter.IsBaseFor F ℬ ∧ #ℬ < κ := Iff.rfl

/-- Identification of proper principal filters with `cardBasedFilters ℵ₀`. -/
lemma principalFilters_eq_cardBasedFilters_aleph0 :
    principalFilters.{u} = cardBasedFilters.{u} Cardinal.aleph0 := by
  funext X; ext F; simp only [mem_principalFilters_iff, mem_cardBasedFilters_iff,
    Cardinal.lt_aleph0_iff_set_finite]
  refine and_congr_right fun _ ↦ ⟨fun ⟨A, hA⟩ ↦ ⟨{A}, ⟨fun _ hS ↦ (Set.mem_singleton_iff.mp hS) ▸
      hA ▸ Filter.mem_principal_self A, fun S hS ↦ ⟨A, rfl, Filter.mem_principal.mp (hA ▸ hS)⟩⟩,
      Set.finite_singleton A⟩, fun ⟨ℬ, hℬ, hfin⟩ ↦ ⟨⋂₀ ℬ, le_antisymm ?_ fun S hS ↦
      let ⟨B, hBℬ, hBS⟩ := hℬ.2 S hS
      Filter.mem_principal.mpr ((Set.sInter_subset_of_mem hBℬ).trans hBS)⟩⟩
  rw [Filter.le_principal_iff, Set.sInter_eq_biInter]
  exact (Filter.biInter_mem hfin).mpr fun B hB ↦ hℬ.1 hB

/-- Identification of countably generated proper filters with `cardBasedFilters ℵ₁`. -/
lemma countablyBasedFilters_eq_cardBasedFilters_aleph_one :
    countablyBasedFilters.{u} = cardBasedFilters.{u} (Cardinal.aleph 1) := by
  funext X; ext F; rw [mem_countablyBasedFilters_iff_exists_countable_isBaseFor,
    mem_cardBasedFilters_iff]; simp only [Cardinal.lt_aleph_one_iff,
    Set.countable_iff_exists_injective]
  refine and_congr_right fun _ ↦ exists_congr fun ℬ ↦ and_congr_right fun _ ↦ ⟨fun ⟨f, hf⟩ ↦ ?_,
    fun hle ↦ ?_⟩
  · simpa only [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0] using
      Cardinal.mk_le_of_injective (f := fun x : ↥ℬ ↦ ULift.up.{u} (f x))
        fun _ _ h ↦ hf (congrArg ULift.down h)
  · obtain ⟨g, hg⟩ := (Cardinal.le_def ↥ℬ (ULift.{u} ℕ)).mp
      (by simpa only [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0] using hle)
    exact ⟨fun x ↦ (g x).down, fun _ _ h ↦ hg (congrArg ULift.up h)⟩

/-- The class of proper `μ`-complete filters (`Filter.IsKappaComplete μ`). -/
def kappaCompleteFilters (μ : Cardinal.{u}) : FilterClass.{u} :=
  fun X ↦ { F : Filter X | F.NeBot ∧ F.IsKappaComplete μ }

/-- Definitional unfolding of `FilterConvergence.kappaCompleteFilters`. -/
lemma kappaCompleteFilters_def (μ : Cardinal.{u}) (X : Type u) :
    kappaCompleteFilters μ X = { F : Filter X | F.NeBot ∧ F.IsKappaComplete μ } := by rfl

/-- Membership characterization for `FilterConvergence.kappaCompleteFilters`. -/
@[simp, grind =] lemma mem_kappaCompleteFilters_iff {μ : Cardinal.{u}} {X : Type u}
    {F : Filter X} : F ∈ kappaCompleteFilters μ X ↔ F.NeBot ∧ F.IsKappaComplete μ := Iff.rfl

/-- The class of all proper filters. -/
def properFilters : FilterClass.{u} := fun X ↦ { F : Filter X | F.NeBot }

/-- Definitional unfolding of `FilterConvergence.properFilters`. -/
lemma properFilters_def (X : Type u) : properFilters X = { F : Filter X | F.NeBot } := by rfl

/-- Membership characterization for `FilterConvergence.properFilters`. -/
@[simp, grind =] lemma mem_properFilters_iff {X : Type u} {F : Filter X} :
    F ∈ properFilters X ↔ F.NeBot := Iff.rfl

/-- The class of ultrafilters viewed as proper filters. -/
def ultrafilters : FilterClass.{u} :=
  fun X ↦ { F : Filter X | ∃ U : Ultrafilter X, (U : Filter X) = F }

/-- Definitional unfolding of `FilterConvergence.ultrafilters`. -/
lemma ultrafilters_def (X : Type u) :
    ultrafilters X = { F : Filter X | ∃ U : Ultrafilter X, (U : Filter X) = F } := by rfl

/-- Membership characterization for `FilterConvergence.ultrafilters`. -/
@[simp, grind =] lemma mem_ultrafilters_iff {X : Type u} {F : Filter X} :
    F ∈ ultrafilters X ↔ ∃ U : Ultrafilter X, (U : Filter X) = F := Iff.rfl

/-- The class of sequential (elementary sequence) filters `Filter.map s Filter.atTop`. -/
def sequentialFilters : FilterClass.{u} :=
  fun X ↦ { F : Filter X | ∃ s : ℕ → X, F = Filter.map s Filter.atTop }

/-- Definitional unfolding of `FilterConvergence.sequentialFilters`. -/
lemma sequentialFilters_def (X : Type u) :
    sequentialFilters X = { F : Filter X | ∃ s : ℕ → X, F = Filter.map s Filter.atTop } := by rfl

/-- Membership characterization for `FilterConvergence.sequentialFilters`. -/
@[simp, grind =] lemma mem_sequentialFilters_iff {X : Type u} {F : Filter X} :
    F ∈ sequentialFilters X ↔ ∃ s : ℕ → X, F = Filter.map s Filter.atTop := Iff.rfl

/-- Every sequential filter is proper and countably generated. -/
lemma sequentialFilters_le_countablyBasedFilters :
    sequentialFilters.{u} ≤ countablyBasedFilters.{u} :=
  fun _ _ ⟨_, hF⟩ ↦ hF ▸ ⟨Filter.map_neBot, inferInstance⟩

/-- `FilterConvergence.principalFilters` is $F_0$-composable. -/
theorem isF0Composable_principalFilters : IsF0Composable principalFilters.{u} :=
  ⟨fun {_ _} h ↦ h.1, fun {_ _} hA ↦ ⟨Filter.principal_neBot_iff.mpr hA, _, rfl⟩,
    fun {_ _} R {_} ⟨_, A, hFA⟩ hne ↦ ⟨hne, { y | ∃ x ∈ A, R x y },
      by rw [hFA, Filter.relMap_principal]⟩,
    fun {_ _ _} ⟨_, A₁, h₁⟩ ⟨_, A₂, h₂⟩ hne ↦ ⟨hne, A₁ ∩ A₂,
      by rw [h₁, h₂, Filter.inf_principal]⟩⟩

/-- For any cardinal `κ ≥ ℵ₀`, `FilterConvergence.cardBasedFilters κ` is $F_0$-composable. -/
theorem isF0Composable_cardBasedFilters_of_aleph0_le {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) : IsF0Composable (cardBasedFilters.{u} κ) := by
  refine ⟨fun h ↦ h.1, fun {X} {A} hA ↦ ⟨Filter.principal_neBot_iff.mpr hA, {A}, ?_, ?_⟩,
    fun {_ _} R {_} ⟨_, ℬ, hℬ, hc⟩ hne ↦
      ⟨hne, _, Filter.IsBaseFor.relMap_image hℬ, Cardinal.mk_image_le.trans_lt hc⟩,
    fun {_ _ _} ⟨_, ℬ₁, h₁, hc₁⟩ ⟨_, ℬ₂, h₂, hc₂⟩ hne ↦
      ⟨hne, _, Filter.IsBaseFor.inf h₁ h₂, ?_⟩⟩
  · exact ⟨fun S hS ↦ (Set.mem_singleton_iff.mp hS) ▸ Filter.mem_principal_self A,
      fun S hS ↦ ⟨A, Set.mem_singleton A, Filter.mem_principal.mp hS⟩⟩
  · exact (Cardinal.mk_singleton A).symm ▸ (Cardinal.one_lt_aleph0.trans_le hκ)
  · refine Cardinal.mk_image_le.trans_lt ?_
    simp only [Cardinal.mk_univ, Cardinal.mk_prod, Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt hκ hc₁ hc₂

/-- For every ordinal `k`, `cardBasedFilters (Cardinal.aleph k)` is $F_0$-composable. -/
theorem isF0Composable_cardBasedFilters_aleph (k : Ordinal.{u}) :
    IsF0Composable (cardBasedFilters.{u} (Cardinal.aleph k)) :=
  isF0Composable_cardBasedFilters_of_aleph0_le (Cardinal.aleph0_le_aleph k)

/-- `FilterConvergence.countablyBasedFilters` is $F_0$-composable. -/
theorem isF0Composable_countablyBasedFilters : IsF0Composable countablyBasedFilters.{u} := by
  rw [countablyBasedFilters_eq_cardBasedFilters_aleph_one]
  exact isF0Composable_cardBasedFilters_aleph 1

/-- For every cardinal `μ`, `FilterConvergence.kappaCompleteFilters μ` is $F_0$-composable. -/
theorem isF0Composable_kappaCompleteFilters (μ : Cardinal.{u}) :
    IsF0Composable (kappaCompleteFilters.{u} μ) :=
  ⟨fun {_ _} h ↦ h.1, fun {_ _} hA ↦ ⟨Filter.principal_neBot_iff.mpr hA, fun _ _ hf ↦
      Filter.mem_principal.mpr (Set.subset_iInter fun i ↦ Filter.mem_principal.mp (hf i))⟩,
    fun {_ _} R {_} ⟨_, hcomp⟩ hne ↦ ⟨hne, hcomp.relMap R⟩,
    fun {_ _ _} ⟨_, h₁⟩ ⟨_, h₂⟩ hne ↦ ⟨hne, h₁.inf h₂⟩⟩

/-- `FilterConvergence.properFilters` is $F_0$-composable. -/
theorem isF0Composable_properFilters : IsF0Composable properFilters.{u} :=
  ⟨fun {_ _} h ↦ h, fun {_ _} hA ↦ Filter.principal_neBot_iff.mpr hA,
    fun {_ _} _ {_} _ hne ↦ hne, fun {_ _ _} _ _ hne ↦ hne⟩

/-- `FilterConvergence.ultrafilters` is not $F_0$-composable. -/
theorem not_isF0Composable_ultrafilters : ¬ IsF0Composable ultrafilters.{u} := by
  intro h; rcases h.principal_mem (Set.univ_nonempty : (Set.univ : Set (ULift.{u} Bool)).Nonempty)
    with ⟨U, hU⟩
  rw [Filter.principal_univ] at hU
  have hmem := U.mem_or_compl_mem ({ULift.up true} : Set (ULift.{u} Bool))
  rw [← Ultrafilter.mem_coe, ← Ultrafilter.mem_coe, hU, Filter.mem_top, Filter.mem_top] at hmem
  rcases hmem with ht | htc
  · exact Bool.noConfusion (congrArg ULift.down
      (Set.mem_singleton_iff.mp (ht ▸ Set.mem_univ (ULift.up false))))
  · exact (Set.eq_univ_iff_forall.mp htc (ULift.up true)) rfl

/-- `FilterConvergence.sequentialFilters` is not $F_0$-composable. -/
theorem not_isF0Composable_sequentialFilters : ¬ IsF0Composable sequentialFilters.{u} := by
  intro h; rcases h.principal_mem
    (Set.univ_nonempty : (Set.univ : Set (Set (ULift.{u} ℕ))).Nonempty) with ⟨s, hs⟩
  have hrange : Set.range s = Set.univ := by
    rw [← Filter.mem_top, ← Filter.principal_univ, hs]; exact Filter.range_mem_map
  obtain ⟨n, hn⟩ := Set.eq_univ_iff_forall.mp hrange { n | n ∉ s n.down }
  have hmem : ULift.up n ∈ { n | n ∉ s n.down } ↔ ULift.up n ∉ s n := Iff.rfl
  rw [hn] at hmem; exact iff_not_self hmem

/-- `FilterConvergence.properFilters` is not a relational subfunctor. -/
theorem not_isRelSubfunctor_properFilters : ¬ IsRelSubfunctor properFilters.{u} := by
  intro h; have hbot := h (fun (_ _ : PUnit.{u + 1}) ↦ False) (Filter.pure_neBot (a := PUnit.unit))
  rw [Filter.relMap_pure] at hbot
  simp only [Set.ofPred_false, Filter.principal_empty, mem_properFilters_iff] at hbot
  exact hbot.ne rfl

end FilterConvergence
end FilterClassesAndComposability

section FilterAdherenceAndModification
namespace FilterConvergence
open Filter
universe u
variable {X Y : Type u}

/-- Filter adherence `filterAdherence L H`: `{x | ∃ G, G.NeBot ∧ G ≤ H ∧ x ∈ L G}`. -/
def filterAdherence (L : Filter X → Set X) (H : Filter X) : Set X :=
  { x : X | ∃ G : Filter X, G.NeBot ∧ G ≤ H ∧ x ∈ L G }

/-- Definitional unfolding of `FilterConvergence.filterAdherence`. -/
lemma filterAdherence_def (L : Filter X → Set X) (H : Filter X) :
    filterAdherence L H = { x : X | ∃ G : Filter X, G.NeBot ∧ G ≤ H ∧ x ∈ L G } := by rfl

/-- Membership characterization for `FilterConvergence.filterAdherence`. -/
@[simp, grind =] lemma mem_filterAdherence_iff {L : Filter X → Set X} {H : Filter X} {x : X} :
    x ∈ filterAdherence L H ↔ ∃ G : Filter X, G.NeBot ∧ G ≤ H ∧ x ∈ L G := Iff.rfl

/-- Filter adherence in a preconvergence characterized by meshing filters. -/
lemma mem_filterAdherence_iff_mesh {L : Filter X → Set X} (hL : IsPreconvergence L)
    {H : Filter X} {x : X} : x ∈ filterAdherence L H ↔ ∃ F : Filter X, (F ⊓ H).NeBot ∧ x ∈ L F :=
  ⟨fun ⟨G, _, hGH, hxG⟩ ↦ ⟨G, by rwa [inf_of_le_left hGH], hxG⟩,
    fun ⟨F, hne, hxF⟩ ↦ ⟨F ⊓ H, hne, inf_le_right, hL inf_le_left hxF⟩⟩

/-- Filter adherence in a preconvergence characterized by finer ultrafilters. -/
lemma mem_filterAdherence_iff_ultrafilter {L : Filter X → Set X} (hL : IsPreconvergence L)
    {H : Filter X} {x : X} :
    x ∈ filterAdherence L H ↔ ∃ U : Ultrafilter X, (U : Filter X) ≤ H ∧ x ∈ L U :=
  ⟨fun ⟨G, _, hGH, hxG⟩ ↦
      ⟨Ultrafilter.of G, (Ultrafilter.of_le G).trans hGH, hL (Ultrafilter.of_le G) hxG⟩,
    fun ⟨U, hUH, hxU⟩ ↦ ⟨U, U.neBot, hUH, hxU⟩⟩

/-- Filter adherence of a principal filter `𝓟 A` agrees with set adherence `adherence L A`. -/
lemma filterAdherence_principal_eq_adherence {L : Filter X → Set X} (hL : IsPreconvergence L)
    (A : Set X) : filterAdherence L (𝓟 A) = adherence L A := by
  ext x; rw [mem_filterAdherence_iff_mesh hL, mem_adherence_iff]
  simp only [Filter.mem_grill_iff_inf_principal_neBot]

/-- Monotonicity of `FilterConvergence.filterAdherence` in the filter argument. -/
lemma filterAdherence_mono {L : Filter X → Set X} {H₁ H₂ : Filter X} (hH : H₁ ≤ H₂) :
    filterAdherence L H₁ ⊆ filterAdherence L H₂ :=
  fun _ ⟨G, hGne, hGH, hx⟩ ↦ ⟨G, hGne, hGH.trans hH, hx⟩

/-- Monotonicity of `FilterConvergence.filterAdherence` in the limit operator. -/
lemma filterAdherence_mono_limit {L₁ L₂ : Filter X → Set X} (hfin : IsFiner L₁ L₂)
    (H : Filter X) : filterAdherence L₁ H ⊆ filterAdherence L₂ H :=
  fun _ ⟨G, hGne, hGH, hx⟩ ↦ ⟨G, hGne, hGH, hfin G hx⟩

/-- `L` is *`D`-adherence-determined* if whenever every `H ∈ D X` meshing with `F` has
`x ∈ filterAdherence L H`, one has `x ∈ L F`. -/
def IsAdherenceDetermined (D : FilterClass.{u}) {X : Type u} (L : Filter X → Set X) : Prop :=
  ∀ (F : Filter X) (x : X), (∀ H ∈ D X, (H ⊓ F).NeBot → x ∈ filterAdherence L H) → x ∈ L F

/-- Unfolding characterization of `FilterConvergence.IsAdherenceDetermined`. -/
@[simp, grind =] lemma isAdherenceDetermined_iff {D : FilterClass.{u}} {X : Type u}
    {L : Filter X → Set X} : IsAdherenceDetermined D L ↔ ∀ (F : Filter X) (x : X),
      (∀ H ∈ D X, (H ⊓ F).NeBot → x ∈ filterAdherence L H) → x ∈ L F := Iff.rfl

/-- Adherence modification `adherenceMod D L` (`A_D L`) of a filter limit operator `L`. -/
def adherenceMod (D : FilterClass.{u}) {X : Type u} (L : Filter X → Set X) : Filter X → Set X :=
  fun F ↦ { x : X | ∀ H ∈ D X, (H ⊓ F).NeBot → x ∈ filterAdherence L H }

/-- Definitional unfolding of `FilterConvergence.adherenceMod`. -/
lemma adherenceMod_def (D : FilterClass.{u}) {X : Type u} (L : Filter X → Set X) (F : Filter X) :
    adherenceMod D L F =
      { x : X | ∀ H ∈ D X, (H ⊓ F).NeBot → x ∈ filterAdherence L H } := by rfl

/-- Membership characterization for `FilterConvergence.adherenceMod`. -/
@[simp, grind =] lemma mem_adherenceMod_iff {D : FilterClass.{u}} {X : Type u}
    {L : Filter X → Set X} {F : Filter X} {x : X} :
    x ∈ adherenceMod D L F ↔ ∀ H ∈ D X, (H ⊓ F).NeBot → x ∈ filterAdherence L H := Iff.rfl

/-- `adherenceMod D L` is always a preconvergence. -/
lemma isPreconvergence_adherenceMod (D : FilterClass.{u}) (L : Filter X → Set X) :
    IsPreconvergence (adherenceMod D L) :=
  fun _ _ hF _ hx H hH hne ↦ hx H hH (hne.mono (inf_le_inf_left H hF))

/-- Whenever `L` is centered, `FilterConvergence.adherenceMod D L` is a Kent space. -/
theorem isKentSpace_adherenceMod (D : FilterClass.{u}) {L : Filter X → Set X}
    (hL : IsCentered L) : IsKentSpace (adherenceMod D L) :=
  ⟨isPreconvergence_adherenceMod D L, fun x H _ hne ↦ ⟨pure x, Filter.pure_neBot, fun S hS ↦ by
    have := hne; obtain ⟨_, hyS, hyx⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem_inf hS (Filter.mem_pure.mpr (Set.mem_singleton x)))
    exact Set.mem_singleton_iff.mp hyx ▸ hyS, hL x⟩⟩

/-- For a preconvergence `L`, `L` is finer than `adherenceMod D L`. -/
lemma isFiner_adherenceMod (D : FilterClass.{u}) {L : Filter X → Set X} (hL : IsPreconvergence L) :
    IsFiner L (adherenceMod D L) :=
  fun _ _ hx H _ hne ↦ ⟨H ⊓ _, hne, inf_le_left, hL inf_le_right hx⟩

/-- Continuity preservation of `adherenceMod D` under closure under proper `Filter.comap`. -/
lemma IsContinuous.adherenceMod_of_comap {D : FilterClass.{u}}
    (hD : ∀ ⦃A B : Type u⦄ (f : A → B) ⦃K : Filter B⦄,
      K ∈ D B → (Filter.comap f K).NeBot → Filter.comap f K ∈ D A)
    {L_X : Filter X → Set X} {L_Y : Filter Y → Set Y} {f : X → Y}
    (hf : IsContinuous L_X L_Y f) : IsContinuous (adherenceMod D L_X) (adherenceMod D L_Y) f := by
  intro F x hx K hK hne
  have hc : (Filter.comap f K ⊓ F).NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
    rw [← Filter.empty_mem_iff_bot, Filter.mem_inf_iff] at hbot
    rcases hbot with ⟨A, hA, B, hB, hAB⟩; rcases Filter.mem_comap.mp hA with ⟨T, hTK, hTA⟩
    obtain ⟨_, hyT, z, hzB, rfl⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem_inf hTK (Filter.image_mem_map (m := f) hB))
    exact (hAB ▸ ⟨hTA hyT, hzB⟩ : z ∈ (∅ : Set X))
  rcases hx _ (hD f hK (hc.mono inf_le_left)) hc with ⟨G, _, hGK, hxG⟩
  exact ⟨Filter.map f G, Filter.map_neBot, Filter.map_le_iff_le_comap.mpr hGK, hf hxG⟩

/-- For any $F_0$-composable filter class `D`, `adherenceMod D` preserves continuity. -/
theorem IsContinuous.adherenceMod {D : FilterClass.{u}} (hD : IsF0Composable D)
    {L_X : Filter X → Set X} {L_Y : Filter Y → Set Y} {f : X → Y}
    (hf : IsContinuous L_X L_Y f) : IsContinuous (adherenceMod D L_X) (adherenceMod D L_Y) f :=
  hf.adherenceMod_of_comap (fun _ _ f _ hK hne ↦ hD.comap_mem f hK hne)

/-- Idempotence of `FilterConvergence.adherenceMod D`. -/
@[simp, grind =] theorem adherenceMod_idem (D : FilterClass.{u}) (L : Filter X → Set X) :
    adherenceMod D (adherenceMod D L) = adherenceMod D L := by
  ext F x; refine ⟨fun hx H hH hne ↦ ?_,
    fun hx ↦ isFiner_adherenceMod D (isPreconvergence_adherenceMod D L) F hx⟩
  rcases hx H hH hne with ⟨G, _, hGH, hxG⟩; exact hxG H hH (by rwa [inf_of_le_right hGH])

/-- Every `adherenceMod D L` is `D`-adherence-determined. -/
theorem isAdherenceDetermined_adherenceMod (D : FilterClass.{u}) (L : Filter X → Set X) :
    IsAdherenceDetermined D (adherenceMod D L) := fun F x hx ↦ by
  change x ∈ adherenceMod D (adherenceMod D L) F at hx; rwa [adherenceMod_idem] at hx

/-- A preconvergence `L` is `D`-adherence-determined iff `adherenceMod D L = L`. -/
theorem isAdherenceDetermined_iff_adherenceMod_eq {D : FilterClass.{u}} {L : Filter X → Set X}
    (hL : IsPreconvergence L) : IsAdherenceDetermined D L ↔ adherenceMod D L = L :=
  ⟨fun h ↦ funext fun F ↦ Set.Subset.antisymm (h F) (isFiner_adherenceMod D hL F),
    fun h _ _ hx ↦ h ▸ hx⟩

/-- Universal minimality of `adherenceMod D L` among `D`-adherence-determined limits `≥ L`. -/
theorem adherenceMod_minimal {D : FilterClass.{u}} {L L' : Filter X → Set X}
    (hL' : IsAdherenceDetermined D L') (hfin : IsFiner L L') : IsFiner (adherenceMod D L) L' :=
  fun F _ hx ↦ hL' F _ fun H hH hne ↦ filterAdherence_mono_limit hfin H (hx H hH hne)

/-- `adherenceMod principalFilters L` coincides with `adherenceLimit (adherence L)`. -/
lemma adherenceMod_principalFilters_eq_adherenceLimit {L : Filter X → Set X}
    (hL : IsPreconvergence L) : adherenceMod principalFilters L = adherenceLimit (adherence L) := by
  ext F x; simp only [mem_adherenceMod_iff, mem_principalFilters_iff, mem_adherenceLimit_iff,
    Filter.mem_grill_iff_inf_principal_neBot]
  refine ⟨fun h A hAF ↦ ?_, fun h H ⟨_, A, hA⟩ hne ↦ ?_⟩
  · rw [← filterAdherence_principal_eq_adherence hL A]
    exact h (𝓟 A) ⟨Filter.neBot_of_le (inf_le_right : F ⊓ 𝓟 A ≤ 𝓟 A), A, rfl⟩ (by rwa [inf_comm])
  · subst hA; rw [filterAdherence_principal_eq_adherence hL A]; exact h A (by rwa [inf_comm])

/-- For a Kent space `L`, `adherenceMod principalFilters L = pretopologicalModification L`. -/
theorem adherenceMod_principalFilters_eq_pretopologicalModification {L : Filter X → Set X}
    (hL : IsKentSpace L) : adherenceMod principalFilters L = pretopologicalModification L := by
  rw [adherenceMod_principalFilters_eq_adherenceLimit hL.1]
  refine funext fun F ↦ Set.Subset.antisymm ?_ (pretopologicalModification_minimal
    (isPretopologicalSpace_adherenceLimit (isCechClosureOp_adherence hL))
    (adherenceMod_principalFilters_eq_adherenceLimit hL.1 ▸
      isFiner_adherenceMod principalFilters hL.1) F)
  rw [← adherenceLimit_adherence (isPretopologicalSpace_pretopologicalModification hL.2)]
  intro x hx S hS
  have hsub := filterAdherence_mono_limit (isFiner_pretopologicalModification L) (𝓟 S)
  rw [filterAdherence_principal_eq_adherence hL.1 S, filterAdherence_principal_eq_adherence
    (isPretopologicalSpace_pretopologicalModification hL.2).1.1 S] at hsub
  exact hsub (hx S hS)

/-- A Kent convergence space is `principalFilters`-adherence-determined iff pretopological. -/
theorem isAdherenceDetermined_principalFilters_iff_isPretopologicalSpace {L : Filter X → Set X}
    (hL : IsKentSpace L) : IsAdherenceDetermined principalFilters L ↔ IsPretopologicalSpace L := by
  rw [isAdherenceDetermined_iff_adherenceMod_eq hL.1,
    adherenceMod_principalFilters_eq_pretopologicalModification hL]
  exact ⟨fun h ↦ h ▸ isPretopologicalSpace_pretopologicalModification hL.2, fun h ↦ funext fun F ↦
    Set.Subset.antisymm (pretopologicalModification_minimal h (IsFiner.refl L) F)
      (isFiner_pretopologicalModification L F)⟩

/-- For every `L`, `adherenceMod ultrafilters L` equals `choquetModification L`. -/
theorem adherenceMod_ultrafilters_eq_choquetModification (L : Filter X → Set X) :
    adherenceMod ultrafilters L = choquetModification L := by
  ext F x; simp only [mem_adherenceMod_iff, mem_ultrafilters_iff, mem_choquetModification_iff]
  refine ⟨fun h U hUF ↦ ?_, fun h H ⟨U, hU⟩ hne ↦ ?_⟩
  · have : (U : Filter X).NeBot := U.neBot
    rcases h (U : Filter X) ⟨U, rfl⟩ (by rwa [inf_of_le_left hUF]) with ⟨G, hGne, hGU, hxG⟩
    have : G.NeBot := hGne; exact (Ultrafilter.unique U hGU) ▸ hxG
  · subst hU; exact ⟨U, U.neBot, le_rfl, h U fun s hs ↦ by_contra fun hns ↦ hne.ne
      (Filter.empty_mem_iff_bot.mp
        (Set.compl_inter_self s ▸ Filter.inter_mem_inf (U.compl_mem_iff_notMem.mpr hns) hs))⟩

/-- A Kent convergence space is `ultrafilters`-adherence-determined iff Choquet. -/
theorem isAdherenceDetermined_ultrafilters_iff_isChoquetSpace {L : Filter X → Set X}
    (hL : IsKentSpace L) : IsAdherenceDetermined ultrafilters L ↔ IsChoquetSpace L := by
  rw [isAdherenceDetermined_iff_adherenceMod_eq hL.1,
    adherenceMod_ultrafilters_eq_choquetModification]
  exact ⟨fun h ↦ h ▸ isChoquetSpace_choquetModification hL.2, fun h ↦ funext fun F ↦
    Set.Subset.antisymm (choquetModification_minimal h (IsFiner.refl L) F)
      (isFiner_choquetModification hL.1 F)⟩

/-- For every `L`, `adherenceMod properFilters L` equals `choquetModification L`. -/
theorem adherenceMod_properFilters_eq_choquetModification (L : Filter X → Set X) :
    adherenceMod properFilters L = choquetModification L := by
  rw [← adherenceMod_ultrafilters_eq_choquetModification]
  refine funext fun F ↦ Set.Subset.antisymm (fun x hx H ⟨U, hU⟩ hne ↦ hU ▸ hx U U.neBot
    (hU ▸ hne)) fun x hx H _ hne ↦ ?_
  let U : Ultrafilter X := Ultrafilter.of (H ⊓ F)
  exact ⟨U, U.neBot, (Ultrafilter.of_le (H ⊓ F)).trans inf_le_left,
    (adherenceMod_ultrafilters_eq_choquetModification L ▸ hx) U
      ((Ultrafilter.of_le (H ⊓ F)).trans inf_le_right)⟩

/-- A Kent convergence space is `properFilters`-adherence-determined iff Choquet. -/
theorem isAdherenceDetermined_properFilters_iff_isChoquetSpace {L : Filter X → Set X}
    (hL : IsKentSpace L) : IsAdherenceDetermined properFilters L ↔ IsChoquetSpace L := by
  rw [isAdherenceDetermined_iff_adherenceMod_eq hL.1,
    adherenceMod_properFilters_eq_choquetModification,
    ← adherenceMod_ultrafilters_eq_choquetModification,
    ← isAdherenceDetermined_iff_adherenceMod_eq hL.1,
    isAdherenceDetermined_ultrafilters_iff_isChoquetSpace hL]

/-- Bundled `KentConvergence` adherence modification of `ξ` with respect to `D`. -/
def adherenceKent (D : FilterClass.{u}) {X : Type u} (ξ : KentConvergence X) :
    KentConvergence X where
  limit := adherenceMod D ξ.limit; isKent := isKentSpace_adherenceMod D ξ.isKent.2

/-- Definitional unfolding of `FilterConvergence.adherenceKent`. -/
lemma adherenceKent_def (D : FilterClass.{u}) {X : Type u} (ξ : KentConvergence X) :
    adherenceKent D ξ = ⟨adherenceMod D ξ.limit, isKentSpace_adherenceMod D ξ.isKent.2⟩ := by rfl

/-- Limit operator of `adherenceKent D ξ`. -/
@[simp, grind =] lemma adherenceKent_limit (D : FilterClass.{u}) {X : Type u}
    (ξ : KentConvergence X) : (adherenceKent D ξ).limit = adherenceMod D ξ.limit := by rfl

/-- Membership characterization for `(adherenceKent D ξ).limit F`. -/
@[grind =] lemma mem_adherenceKent_limit_iff {D : FilterClass.{u}} {X : Type u}
    {ξ : KentConvergence X} {F : Filter X} {x : X} : x ∈ (adherenceKent D ξ).limit F ↔
      ∀ H ∈ D X, (H ⊓ F).NeBot → x ∈ filterAdherence ξ.limit H := by rfl

/-- `adherenceKent D ξ` coarsens `ξ` in `KentConvergence X`. -/
lemma le_adherenceKent (D : FilterClass.{u}) {X : Type u} (ξ : KentConvergence X) :
    ξ ≤ adherenceKent D ξ := by
  rw [KentConvergence.le_iff, adherenceKent_limit]; exact isFiner_adherenceMod D ξ.isKent.1

/-- Idempotence of `FilterConvergence.adherenceKent D`. -/
@[simp, grind =] theorem adherenceKent_idem (D : FilterClass.{u}) {X : Type u}
    (ξ : KentConvergence X) : adherenceKent D (adherenceKent D ξ) = adherenceKent D ξ :=
  KentConvergence.ext fun _ ↦ by rw [adherenceKent_limit, adherenceKent_limit, adherenceMod_idem]

/-- Minimality of `adherenceKent D ξ` among `D`-adherence-determined Kent limits `≥ ξ`. -/
theorem adherenceKent_minimal {D : FilterClass.{u}} {X : Type u} {ξ τ : KentConvergence X}
    (hτ : IsAdherenceDetermined D τ.limit) (hle : ξ ≤ τ) : adherenceKent D ξ ≤ τ := by
  rw [KentConvergence.le_iff, adherenceKent_limit]; exact adherenceMod_minimal hτ hle

end FilterConvergence
end FilterAdherenceAndModification

section KentCatEpireflective
namespace CategoryTheory.KentCat
open Filter FilterConvergence
universe u

/-- Object property selecting `D`-adherence-determined objects in `CategoryTheory.KentCat`. -/
def fixAdherence (D : FilterClass.{u}) : ObjectProperty KentCat.{u} :=
  fun X ↦ IsAdherenceDetermined D X.str.limit

/-- Definitional unfolding of `CategoryTheory.KentCat.fixAdherence`. -/
lemma fixAdherence_def (D : FilterClass.{u}) :
    fixAdherence D = fun X : KentCat.{u} ↦ IsAdherenceDetermined D X.str.limit := by rfl

/-- Membership characterization for `CategoryTheory.KentCat.fixAdherence`. -/
@[simp, grind =] lemma fixAdherence_apply (D : FilterClass.{u}) (X : KentCat.{u}) :
    fixAdherence D X ↔ IsAdherenceDetermined D X.str.limit := Iff.rfl

private lemma iso_hom_inv {A B : KentCat.{u}} (e : A ≅ B) (z : B) :
    e.hom.toFun (e.inv.toFun z) = z := by
  have h := congrArg (fun k : B ⟶ B ↦ k z) e.inv_hom_id
  rw [coe_comp, coe_id, Function.comp_apply, id_eq] at h; exact h

private lemma iso_map_filter {A B : KentCat.{u}} (e : A ≅ B) (F : Filter B) :
    Filter.map e.hom.toFun (Filter.map e.inv.toFun F) = F := by
  rw [Filter.map_map]; exact (Filter.map_congr (Filter.Eventually.of_forall (iso_hom_inv e))).trans
    Filter.map_id

/-- For any $F_0$-composable filter class `D`, `fixAdherence D` is closed under isomorphisms. -/
theorem isClosedUnderIsomorphisms_fixAdherence (D : FilterClass.{u}) (hD : IsF0Composable D) :
    (fixAdherence D).IsClosedUnderIsomorphisms := by
  refine ⟨fun {A B} e hA F y hy ↦ ?_⟩
  have hmapB := iso_map_filter e F
  have hyA : e.inv.toFun y ∈ A.str.limit (Filter.map e.inv.toFun F) := by
    refine hA (Filter.map e.inv.toFun F) (e.inv.toFun y) fun H hH hne ↦ ?_
    have hle : Filter.map e.hom.toFun (H ⊓ Filter.map e.inv.toFun F) ≤
        Filter.map e.hom.toFun H ⊓ F := Filter.map_inf_le.trans (inf_le_inf_left _ hmapB.le)
    rcases hy (Filter.map e.hom.toFun H) (hD.map_mem e.hom.toFun hH) (Filter.map_neBot.mono hle)
      with ⟨G, _, hGH, hyG⟩
    exact ⟨Filter.map e.inv.toFun G, Filter.map_neBot,
      (Filter.map_mono hGH).trans_eq (iso_map_filter e.symm H), e.inv.isContinuous_toFun hyG⟩
  have hres := e.hom.isContinuous_toFun hyA; rwa [hmapB, iso_hom_inv e y] at hres

/-- Reflection object `adherenceReflectorObj D B₀` equipping `B₀` with `adherenceKent D B₀.str`. -/
@[expose] def adherenceReflectorObj (D : FilterClass.{u}) (B₀ : KentCat.{u}) : KentCat.{u} :=
  KentCat.of B₀ (adherenceKent D B₀.str)

/-- Definitional unfolding of `CategoryTheory.KentCat.adherenceReflectorObj`. -/
lemma adherenceReflectorObj_def (D : FilterClass.{u}) (B₀ : KentCat.{u}) :
    adherenceReflectorObj D B₀ = KentCat.of B₀ (adherenceKent D B₀.str) := by rfl

/-- Convergence structure on `adherenceReflectorObj D B₀`. -/
@[simp, grind =] lemma adherenceReflectorObj_str (D : FilterClass.{u}) (B₀ : KentCat.{u}) :
    (adherenceReflectorObj D B₀).str = adherenceKent D B₀.str := by rfl

/-- Canonical reflection unit `B₀ ⟶ adherenceReflectorObj D B₀` with underlying map `id`. -/
def adherenceReflectorUnit (D : FilterClass.{u}) (B₀ : KentCat.{u}) :
    B₀ ⟶ adherenceReflectorObj D B₀ :=
  ⟨id, isFiner_iff_isContinuous_id.mp (by
    rw [adherenceReflectorObj_str, adherenceKent_limit]
    exact isFiner_adherenceMod D B₀.str.isKent.1)⟩

/-- Definitional unfolding of `CategoryTheory.KentCat.adherenceReflectorUnit`. -/
lemma adherenceReflectorUnit_def (D : FilterClass.{u}) (B₀ : KentCat.{u}) :
    adherenceReflectorUnit D B₀ = ⟨id, isFiner_iff_isContinuous_id.mp (by
      rw [adherenceReflectorObj_str, adherenceKent_limit]
      exact isFiner_adherenceMod D B₀.str.isKent.1)⟩ := by rfl

/-- Pointwise evaluation of `CategoryTheory.KentCat.adherenceReflectorUnit`. -/
@[simp, grind =] lemma adherenceReflectorUnit_apply (D : FilterClass.{u}) (B₀ : KentCat.{u})
    (x : B₀) : adherenceReflectorUnit D B₀ x = x := by rfl

/-- Epireflectivity of `fixAdherence D` in `CategoryTheory.KentCat` for every $F_0$-composable
filter class `D`. -/
theorem isEpireflective_fixAdherence (D : FilterClass.{u}) (hD : IsF0Composable D) :
    PaperLib.CategoryTheory.ObjectProperty.IsEpireflective (fixAdherence D) := by
  rw [PaperLib.CategoryTheory.ObjectProperty.isEpireflective_iff]
  refine ⟨isClosedUnderIsomorphisms_fixAdherence D hD, fun B₀ ↦ ?_⟩
  refine ⟨adherenceReflectorObj D B₀, isAdherenceDetermined_adherenceMod D B₀.str.limit,
    adherenceReflectorUnit D B₀,
    (epi_iff_surjective (adherenceReflectorUnit D B₀)).mpr Function.surjective_id,
    fun A' hA' f ↦ ?_⟩
  have hf : IsContinuous (adherenceReflectorObj D B₀).str.limit A'.str.limit f.toFun := by
    rw [adherenceReflectorObj_str, adherenceKent_limit]
    have hcont := f.isContinuous_toFun.adherenceMod hD
    rwa [(isAdherenceDetermined_iff_adherenceMod_eq A'.str.isKent.1).mp hA'] at hcont
  exact ⟨⟨f.toFun, hf⟩, hom_ext fun _ ↦ rfl, fun g hg ↦ hom_ext fun x ↦ congrArg (· x) hg⟩

/-- Reflective adjunction for `fixAdherence D` when `D` is $F_0$-composable. -/
@[instance_reducible]
noncomputable def reflectiveFixAdherence (D : FilterClass.{u}) (hD : IsF0Composable D) :
    Reflective (fixAdherence D).ι :=
  (isEpireflective_fixAdherence D hD).reflective

end CategoryTheory.KentCat
end KentCatEpireflective

section Witnesses
namespace FilterConvergence
open Filter
universe u

/-- Centered convergence on `ULift.{u} ℕ` converging to `x` at `pure x` and to `0` at every
principal ultrafilter. -/
def countableRayBaseLimit : Filter (ULift.{u} ℕ) → Set (ULift.{u} ℕ) :=
  fun F ↦ { x | F ≤ pure x ∨ (x = ULift.up 0 ∧ ∃ n : ℕ, F ≤ pure (ULift.up n)) }

/-- Definitional unfolding of `FilterConvergence.countableRayBaseLimit`. -/
lemma countableRayBaseLimit_def : countableRayBaseLimit.{u} =
    fun F ↦ { x | F ≤ pure x ∨ (x = ULift.up 0 ∧ ∃ n : ℕ, F ≤ pure (ULift.up n)) } := by rfl

/-- Membership characterization for `FilterConvergence.countableRayBaseLimit`. -/
@[simp, grind =] lemma mem_countableRayBaseLimit_iff {F : Filter (ULift.{u} ℕ)}
    {x : ULift.{u} ℕ} : x ∈ countableRayBaseLimit F ↔
      F ≤ pure x ∨ (x = ULift.up 0 ∧ ∃ n : ℕ, F ≤ pure (ULift.up n)) := Iff.rfl

/-- `FilterConvergence.countableRayBaseLimit` is a Kent convergence space. -/
lemma isKentSpace_countableRayBaseLimit : IsKentSpace countableRayBaseLimit.{u} :=
  ⟨fun _ _ h _ hx ↦ hx.elim (fun h1 ↦ Or.inl (h.trans h1))
      fun ⟨hx0, n, hn⟩ ↦ Or.inr ⟨hx0, n, h.trans hn⟩, fun _ ↦ Or.inl le_rfl⟩

/-- `countablyBasedFilters`-adherence modification of `countableRayBaseLimit` on `ULift.{u} ℕ`. -/
def countableAdherenceLimit : Filter (ULift.{u} ℕ) → Set (ULift.{u} ℕ) :=
  adherenceMod countablyBasedFilters.{u} countableRayBaseLimit.{u}

/-- Definitional unfolding of `FilterConvergence.countableAdherenceLimit`. -/
lemma countableAdherenceLimit_def : countableAdherenceLimit.{u} =
    adherenceMod countablyBasedFilters.{u} countableRayBaseLimit.{u} := by rfl

/-- `FilterConvergence.countableAdherenceLimit` is a Kent convergence space. -/
lemma isKentSpace_countableAdherenceLimit : IsKentSpace countableAdherenceLimit.{u} :=
  isKentSpace_adherenceMod countablyBasedFilters.{u} isKentSpace_countableRayBaseLimit.2

/-- `countableAdherenceLimit` is `countablyBasedFilters`-adherence-determined. -/
theorem isAdherenceDetermined_countablyBasedFilters_countableAdherenceLimit :
    IsAdherenceDetermined countablyBasedFilters.{u} countableAdherenceLimit.{u} :=
  isAdherenceDetermined_adherenceMod countablyBasedFilters.{u} countableRayBaseLimit.{u}

/-- `countableAdherenceLimit` is not `principalFilters`-adherence-determined. -/
theorem not_isAdherenceDetermined_principalFilters_countableAdherenceLimit :
    ¬ IsAdherenceDetermined principalFilters.{u} countableAdherenceLimit.{u} := by
  rw [isAdherenceDetermined_principalFilters_iff_isPretopologicalSpace
    isKentSpace_countableAdherenceLimit]; intro hpre
  -- Step 1: Collect the family of pure ultrafilters whose supremum is `⊤` and test pretopology.
  let Φ : Set (Filter (ULift.{u} ℕ)) := Set.range (fun n : ℕ ↦ pure (ULift.up n))
  have hmem : ULift.up 0 ∈ ⋂ F ∈ Φ, countableAdherenceLimit.{u} F := Set.mem_iInter₂.mpr
    fun F ⟨n, hn⟩ ↦ isFiner_adherenceMod countablyBasedFilters.{u}
      isKentSpace_countableRayBaseLimit.1 F (hn ▸ Or.inr ⟨rfl, n, le_rfl⟩)
  have hsup : sSup Φ = (⊤ : Filter (ULift.{u} ℕ)) := top_unique fun s hs ↦ Filter.mem_top.mpr
    (Set.eq_univ_iff_forall.mpr fun x ↦ Filter.mem_pure.mp
      (Filter.mem_sSup.mp hs (pure (ULift.up x.down)) ⟨x.down, rfl⟩))
  -- Step 2: Show that `Filter.cofinite` is proper and countably generated.
  have hcof : (Filter.cofinite : Filter (ULift.{u} ℕ)).IsCountablyGenerated :=
    ⟨_, Set.countable_range fun n : ℕ ↦ ({ULift.up n}ᶜ : Set (ULift.{u} ℕ)),
      le_antisymm (Filter.le_generate_iff.mpr fun _ ⟨_, hn⟩ ↦
        hn ▸ Filter.mem_cofinite.mpr (by simp only [compl_compl, Set.finite_singleton]))
        fun s hs ↦ Filter.mem_of_superset ((Filter.biInter_mem (Filter.mem_cofinite.mp hs)).mpr
          fun x _ ↦ Filter.mem_generate_of_mem ⟨x.down, rfl⟩) fun y hy ↦ by_contra fun hys ↦
            (Set.mem_iInter₂.mp hy y hys) rfl⟩
  -- Step 3: Derive a contradiction by testing `Filter.cofinite` in `countableAdherenceLimit ⊤`.
  rcases (hsup ▸ hpre.2 Φ hmem) Filter.cofinite ⟨Filter.cofinite_neBot, hcof⟩
      (by rw [inf_top_eq]; exact Filter.cofinite_neBot) with ⟨G, hGne, hGcof, hGlim⟩
  have hnp (n : ℕ) (hGn : G ≤ pure (ULift.up n)) : False := hGne.ne (Filter.empty_mem_iff_bot.mp
    (Set.inter_compl_self _ ▸ Filter.inter_mem (hGn (Filter.mem_pure.mpr (Set.mem_singleton _)))
      (hGcof (Filter.mem_cofinite.mpr (by simp only [compl_compl, Set.finite_singleton])))))
  rw [mem_countableRayBaseLimit_iff] at hGlim
  rcases hGlim with h0 | ⟨_, n, hn⟩ <;> [exact hnp 0 h0; exact hnp n hn]

/-- `adherenceMod principalFilters twoRayLimit` strictly coarsens `twoRayLimit`. -/
theorem adherenceMod_principalFilters_twoRayLimit_ne :
    adherenceMod principalFilters.{0} twoRayLimit ≠ twoRayLimit := fun h ↦ by
  have hadh := (isAdherenceDetermined_iff_adherenceMod_eq isKentSpace_twoRayLimit.1).mpr h
  rw [isAdherenceDetermined_principalFilters_iff_isPretopologicalSpace isKentSpace_twoRayLimit]
    at hadh
  exact not_isLimitSpace_twoRayLimit hadh.isLimitSpace

end FilterConvergence

namespace CategoryTheory.KentCat
open FilterConvergence
universe u

/-- `CategoryTheory.KentCat.sierpinskiObj` lies in `fixAdherence principalFilters`. -/
theorem sierpinskiObj_mem_fixAdherence_principalFilters :
    fixAdherence principalFilters.{0} sierpinskiObj := by
  rw [fixAdherence_apply, isAdherenceDetermined_principalFilters_iff_isPretopologicalSpace
    sierpinskiObj.str.isKent]
  refine ⟨sierpinskiObj.str.isKent, fun Φ (b : Bool) hb ↦ ?_⟩
  change b ∈ sierpinskiKent.limit (sSup Φ); rw [mem_sierpinskiKent_limit_iff]
  cases b
  · exact Or.inl rfl
  · exact Or.inr (Filter.mem_sSup.mpr fun F hF ↦ (mem_sierpinskiKent_limit_iff.mp
      (Set.mem_iInter₂.mp hb F hF)).elim (fun h ↦ Bool.noConfusion h) id)

private lemma twoRayKent_limit_eq : twoRayKent.limit = twoRayLimit :=
  funext fun _ ↦ Set.ext fun _ ↦ mem_twoRayKent_limit_iff

/-- `CategoryTheory.KentCat.twoRayObj` does not lie in `fixAdherence principalFilters`. -/
theorem twoRayObj_notMem_fixAdherence_principalFilters :
    ¬ fixAdherence principalFilters.{0} twoRayObj := fun h ↦
  adherenceMod_principalFilters_twoRayLimit_ne ((isAdherenceDetermined_iff_adherenceMod_eq
    isKentSpace_twoRayLimit.1).mp (twoRayKent_limit_eq ▸ h))

/-- `CategoryTheory.KentCat.twoRayObj` does not lie in `fixAdherence ultrafilters`. -/
theorem twoRayObj_notMem_fixAdherence_ultrafilters :
    ¬ fixAdherence ultrafilters.{0} twoRayObj := by
  change ¬ IsAdherenceDetermined ultrafilters.{0} twoRayKent.limit
  rw [twoRayKent_limit_eq, isAdherenceDetermined_ultrafilters_iff_isChoquetSpace
    isKentSpace_twoRayLimit]
  exact fun h ↦ not_isLimitSpace_twoRayLimit h.isLimitSpace

/-- `CategoryTheory.KentCat.twoRayObj` does not lie in `fixAdherence properFilters`. -/
theorem twoRayObj_notMem_fixAdherence_properFilters :
    ¬ fixAdherence properFilters.{0} twoRayObj := by
  change ¬ IsAdherenceDetermined properFilters.{0} twoRayKent.limit
  rw [twoRayKent_limit_eq, isAdherenceDetermined_properFilters_iff_isChoquetSpace
    isKentSpace_twoRayLimit]
  exact fun h ↦ not_isLimitSpace_twoRayLimit h.isLimitSpace

/-- `principalChoquetLimit` on `ℕ` as an object of `CategoryTheory.KentCat`. -/
@[expose] def principalChoquetObj : KentCat.{0} :=
  KentCat.of ℕ ⟨principalChoquetLimit, isChoquetSpace_principalChoquetLimit.1⟩

/-- `CategoryTheory.KentCat.principalChoquetObj` lies in `fixAdherence ultrafilters`. -/
theorem principalChoquetObj_mem_fixAdherence_ultrafilters :
    fixAdherence ultrafilters.{0} principalChoquetObj :=
  (isAdherenceDetermined_ultrafilters_iff_isChoquetSpace
    isChoquetSpace_principalChoquetLimit.1).mpr isChoquetSpace_principalChoquetLimit

/-- `CategoryTheory.KentCat.principalChoquetObj` lies in `fixAdherence properFilters`. -/
theorem principalChoquetObj_mem_fixAdherence_properFilters :
    fixAdherence properFilters.{0} principalChoquetObj :=
  (isAdherenceDetermined_properFilters_iff_isChoquetSpace
    isChoquetSpace_principalChoquetLimit.1).mpr isChoquetSpace_principalChoquetLimit

/-- `CategoryTheory.KentCat.principalChoquetObj` is not in `fixAdherence principalFilters`. -/
theorem principalChoquetObj_notMem_fixAdherence_principalFilters :
    ¬ fixAdherence principalFilters.{0} principalChoquetObj := by
  change ¬ IsAdherenceDetermined principalFilters.{0} principalChoquetLimit
  rw [isAdherenceDetermined_principalFilters_iff_isPretopologicalSpace
    isChoquetSpace_principalChoquetLimit.1]
  exact not_isPretopologicalSpace_principalChoquetLimit

/-- `countableAdherenceLimit` on `ULift.{u} ℕ` as an object of `CategoryTheory.KentCat`. -/
@[expose] def countableAdherenceObj : KentCat.{u} :=
  KentCat.of (ULift.{u} ℕ) ⟨countableAdherenceLimit.{u}, isKentSpace_countableAdherenceLimit⟩

/-- `CategoryTheory.KentCat.countableAdherenceObj` lies in `fixAdherence countablyBasedFilters`. -/
theorem countableAdherenceObj_mem_fixAdherence_countablyBasedFilters :
    fixAdherence countablyBasedFilters.{u} countableAdherenceObj.{u} :=
  isAdherenceDetermined_countablyBasedFilters_countableAdherenceLimit

/-- `CategoryTheory.KentCat.countableAdherenceObj` is not in `fixAdherence principalFilters`. -/
theorem countableAdherenceObj_notMem_fixAdherence_principalFilters :
    ¬ fixAdherence principalFilters.{u} countableAdherenceObj.{u} :=
  not_isAdherenceDetermined_principalFilters_countableAdherenceLimit

end CategoryTheory.KentCat
end Witnesses
