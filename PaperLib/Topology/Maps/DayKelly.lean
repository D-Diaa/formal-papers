module

public import PaperLib.CategoryTheory.RegularCategory.EffectiveEpi.CanonicalTopology
public import PaperLib.Topology.Constructions.SubspaceCollapse
public import PaperLib.Topology.Maps.Biquotient

import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.EffectiveEpi.Coproduct
import Mathlib.Topology.Category.TopCat.EffectiveEpi
import Mathlib.Topology.WithTopology

/-!
# Day--Kelly Universal Quotient Maps, Subspace Collapses, and the Canonical Basis on `TopCat`

This module formalizes Day--Kelly's characterization of universal effective epimorphisms in
`TopCat`, bi-quotient criteria for `SubspaceCollapse A`, explicit sieve colimits and the canonical
Grothendieck pretopology on `TopCat`, and weakly terminal open/finite-closed colimit criteria:

1. **Filter test spaces**: `TopologicalSpace.filterTestSpace`,
   `TopologicalSpace.continuous_filterTestSpace_id`, and
   `TopologicalSpace.not_isOpen_singleton_filterTestSpace`.
2. **Day--Kelly characterization of universal quotient maps**:
   `TopCat.universalEffectiveEpi_iff_isBiquotientMap` and
   `Topology.isBiquotientMap_iff_forall_pullback_isQuotientMap`.
3. **Subspace collapses `SubspaceCollapse A`**: `SubspaceCollapse.isBiquotientMap_mk_iff`,
   compact/Hausdorff/closed-frontier corollaries, and
   `SubspaceCollapse.isBiquotientMap_mk_iff_isCompact_frontier` on regular spaces.
4. **Sieve colimits and canonical basis on `TopCat.{u}`**: `TopCat.sieveColimit`,
   `TopCat.sigmaPullbackIsoPullbackSigma`, `TopCat.ofArrows_effectiveEpimorphic_iff_sigmaDesc`,
   `TopCat.ofArrows_universallyEffectiveEpimorphic_iff_sigmaDesc`,
   `TopCat.sieve_effectiveEpimorphic_iff_exists_sigma`,
   `TopCat.mem_canonicalTopology_iff_exists_sigma`, `TopCat.canonicalBasis`, and
   `TopCat.canonicalBasis_toGrothendieck_eq_canonicalTopology`.
5. **Weakly terminal sets, open/closed criteria, and concrete `ℝ` witnesses**:
   `CategoryTheory.IsWeaklyTerminalSet`, `TopCat.isOpenMap_of_isColimit_weaklyTerminal`,
   `TopCat.isClosedMap_of_isColimit_finite_weaklyTerminal`, sieve sufficiency criteria, and
   concrete collapse witnesses on `ℝ`.

## Main declarations

- `TopologicalSpace.filterTestSpace`, `TopologicalSpace.filterTestSpace_def`,
  `TopologicalSpace.isOpen_filterTestSpace_iff`, `TopologicalSpace.continuous_filterTestSpace_id`,
  `TopologicalSpace.not_isOpen_singleton_filterTestSpace`.
- `Topology.isBiquotientMap_iff_forall_pullback_isQuotientMap`,
  `TopCat.universalEffectiveEpi_iff_isBiquotientMap`.
- `SubspaceCollapse.isBiquotientMap_mk_iff`,
  `SubspaceCollapse.isBiquotientMap_mk_of_isClosed_isCompact_frontier`,
  `SubspaceCollapse.isBiquotientMap_mk_of_t2_isCompact`,
  `SubspaceCollapse.isBiquotientMap_mk_iff_isCompact_frontier`,
  `SubspaceCollapse.isBiquotientMap_collapse_Ici_zero_real`,
  `SubspaceCollapse.not_isBiquotientMap_collapse_range_intCast_real`.
- `TopCat.sieveColimit`, `TopCat.sieveColimit_def`, `TopCat.sieveColimitLegFun`,
  `TopCat.sieveColimitLegFun_def`, `TopCat.sieveColimitLegFun_coe`,
  `TopCat.sieveColimitInclusion`, `TopCat.sieveColimitInclusion_apply`,
  `TopCat.sieveColimitInclusion_injective`, `TopCat.sieveColimitCocone`,
  `TopCat.sieveColimitCocone_pt`, `TopCat.sieveColimitIsColimit`,
  `TopCat.sieveColimit_isOpen_iff`, `TopCat.sieveColimit_effectiveEpimorphic_iff`,
  `TopCat.UniversalQuotient.instHasColimitSieveDiagram`, `TopCat.mono_colimitDesc_sieveArrows`,
  `TopCat.sigmaPullbackIsoPullbackSigma`, `TopCat.sigmaPullbackIsoPullbackSigma_hom_fst`,
  `TopCat.sigmaPullbackIsoPullbackSigma_hom_snd`,
  `TopCat.ofArrows_effectiveEpimorphic_iff_sigmaDesc`,
  `TopCat.ofArrows_universallyEffectiveEpimorphic_iff_sigmaDesc`,
  `TopCat.sieve_effectiveEpimorphic_iff_exists_sigma`,
  `TopCat.mem_canonicalTopology_iff_exists_sigma`, `TopCat.ofArrows_effectiveEpimorphic_iff`,
  `TopCat.ofArrows_mem_canonicalTopology_iff`, `TopCat.singleton_mem_canonicalTopology_iff`,
  `TopCat.canonicalBasis`, `TopCat.canonicalBasis_def`, `TopCat.mem_canonicalBasis_iff`,
  `TopCat.canonicalBasis_toGrothendieck_eq_canonicalTopology`.
- `CategoryTheory.IsWeaklyTerminalSet`, `CategoryTheory.isWeaklyTerminalSet_def`,
  `CategoryTheory.isWeaklyTerminalSet_iff`, `TopCat.isOpenMap_of_isColimit_weaklyTerminal`,
  `TopCat.isClosedMap_of_isColimit_finite_weaklyTerminal`,
  `TopCat.sieve_effectiveEpimorphic_of_isOpenMap`,
  `TopCat.sieve_effectiveEpimorphic_of_finite_isClosedMap`.
-/

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Filter Set Topology TopologicalSpace
open PaperLib.CategoryTheory (UniversalEffectiveEpi UniversalEffectiveEpiFamily
  universalEffectiveEpi_iff_forall_pullback_fst instUniversalEffectiveEpiFamilyTransitive)

/-! ### 1. Filter test space -/

section FilterTestSpace

/-- For a point `x : Y` and an ultrafilter `𝒢 : Ultrafilter Y`, `filterTestSpace x 𝒢` is the
topology on `Y` in which a subset `U ⊆ Y` is open iff `x ∉ U` or `U ∈ 𝒢`. -/
@[instance_reducible]
def TopologicalSpace.filterTestSpace {Y : Type*} (x : Y) (𝒢 : Ultrafilter Y) :
    TopologicalSpace Y where
  IsOpen U := x ∉ U ∨ U ∈ 𝒢
  isOpen_univ := Or.inr 𝒢.univ_mem
  isOpen_inter s t hs ht := by
    by_cases hxs : x ∈ s
    · by_cases hxt : x ∈ t
      · exact Or.inr (inter_mem (hs.resolve_left fun h ↦ h hxs)
          (ht.resolve_left fun h ↦ h hxt))
      · exact Or.inl fun h ↦ hxt h.2
    · exact Or.inl fun h ↦ hxs h.1
  isOpen_sUnion S hS := by
    by_cases hx : x ∈ ⋃₀ S
    · rcases mem_sUnion.mp hx with ⟨U, hUS, hxU⟩
      exact Or.inr (mem_of_superset ((hS U hUS).resolve_left fun h ↦ h hxU)
        (subset_sUnion_of_mem hUS))
    · exact Or.inl hx

/-- Definitional characterization of open sets in `TopologicalSpace.filterTestSpace`. -/
lemma TopologicalSpace.filterTestSpace_def {Y : Type*} (x : Y) (𝒢 : Ultrafilter Y) :
    ∀ U : Set Y, IsOpen[TopologicalSpace.filterTestSpace x 𝒢] U ↔ x ∉ U ∨ U ∈ 𝒢 :=
  fun _ ↦ Iff.rfl

/-- A set `U` is open in `TopologicalSpace.filterTestSpace x 𝒢` iff `x ∉ U` or `U ∈ 𝒢`. -/
@[simp]
lemma TopologicalSpace.isOpen_filterTestSpace_iff {Y : Type*} (x : Y) (𝒢 : Ultrafilter Y)
    {U : Set Y} :
    IsOpen[TopologicalSpace.filterTestSpace x 𝒢] U ↔ x ∉ U ∨ U ∈ 𝒢 :=
  Iff.rfl

/-- When `↑𝒢 ≤ 𝓝 x`, the identity map from `(Y, filterTestSpace x 𝒢)` to `Y` is continuous. -/
theorem TopologicalSpace.continuous_filterTestSpace_id {Y : Type*} [tY : TopologicalSpace Y]
    {x : Y} {𝒢 : Ultrafilter Y} (h𝒢 : ↑𝒢 ≤ 𝓝 x) :
    Continuous[TopologicalSpace.filterTestSpace x 𝒢, tY] id :=
  continuous_def.mpr fun U hU ↦ by
    by_cases hx : x ∈ U
    · exact Or.inr (h𝒢 (hU.mem_nhds hx))
    · exact Or.inl hx

/-- If `{x}ᶜ ∈ 𝒢`, then `{x}` is not open in `TopologicalSpace.filterTestSpace x 𝒢`. -/
theorem TopologicalSpace.not_isOpen_singleton_filterTestSpace {Y : Type*} {x : Y}
    {𝒢 : Ultrafilter Y} (hx : {x}ᶜ ∈ 𝒢) :
    ¬ IsOpen[TopologicalSpace.filterTestSpace x 𝒢] {x} := by
  rintro (h | h)
  · exact h (mem_singleton x)
  · exact 𝒢.compl_notMem h hx

private lemma continuous_ofTopology_filterTestSpace {Y : Type*} [TopologicalSpace Y]
    {x : Y} {𝒢 : Ultrafilter Y} (h𝒢 : ↑𝒢 ≤ 𝓝 x) :
    Continuous (WithTopology.ofTopology :
      WithTopology Y (TopologicalSpace.filterTestSpace x 𝒢) → Y) :=
  continuous_def.mpr fun U hU ↦ by
    rw [WithTopology.isOpen_iff]
    by_cases hx : x ∈ U
    · exact Or.inr (h𝒢 (hU.mem_nhds hx))
    · exact Or.inl hx

private lemma not_isOpen_singleton_withTopology_filterTestSpace {Y : Type*} {x : Y}
    {𝒢 : Ultrafilter Y} (hx : {x}ᶜ ∈ 𝒢) :
    ¬ IsOpen ({WithTopology.toTopology (TopologicalSpace.filterTestSpace x 𝒢) x} :
      Set (WithTopology Y (TopologicalSpace.filterTestSpace x 𝒢))) := by
  intro ho
  rw [WithTopology.isOpen_iff] at ho
  have hpre : WithTopology.toTopology (TopologicalSpace.filterTestSpace x 𝒢) ⁻¹'
      {WithTopology.toTopology (TopologicalSpace.filterTestSpace x 𝒢) x} = {x} := by
    ext z; simp
  exact not_isOpen_singleton_filterTestSpace hx (hpre ▸ ho)

private lemma isOpen_union_singleton_withTopology_filterTestSpace {Y : Type*} {x : Y}
    {𝒢 : Ultrafilter Y} {A : Set Y} (hA : A ∈ 𝒢) :
    IsOpen ({WithTopology.toTopology (TopologicalSpace.filterTestSpace x 𝒢) x} ∪
      WithTopology.toTopology (TopologicalSpace.filterTestSpace x 𝒢) '' A :
        Set (WithTopology Y (TopologicalSpace.filterTestSpace x 𝒢))) := by
  rw [WithTopology.isOpen_iff]
  exact Or.inr (mem_of_superset hA fun u hu ↦ Or.inr ⟨u, hu, rfl⟩)

end FilterTestSpace

/-! ### 2. Day--Kelly characterization of universal quotient maps -/

section DayKelly

private lemma isQuotientMap_pullbackFst_of_isBiquotientMap
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} (hf : IsBiquotientMap f) {g : Z → Y} (hg : Continuous g) :
    Topology.IsQuotientMap (fun p : {p : Z × X // g p.1 = f p.2} ↦ p.1.1) := by
  let Γ : Set (Z × Y) := Set.range fun z : Z ↦ (z, g z)
  have hpre_eq : Prod.map id f ⁻¹' Γ = {p : Z × X | g p.1 = f p.2} := by
    ext ⟨z, x⟩; simp [Γ, eq_comm]
  let e₂ : Γ ≃ₜ Z :=
    { toFun := fun q ↦ q.1.1
      invFun := fun z ↦ ⟨(z, g z), ⟨z, rfl⟩⟩
      left_inv := by rintro ⟨⟨z, y⟩, ⟨z', hz'⟩⟩; cases hz'; rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_fst.comp continuous_subtype_val
      continuous_invFun := (continuous_id.prodMk hg).subtype_mk _ }
  exact e₂.isQuotientMap.comp
    (((IsBiquotientMap.id.prodMap hf).restrictPreimage Γ).isQuotientMap.comp
      (Homeomorph.setCongr hpre_eq.symm).isQuotientMap)

/-- **Day--Kelly unbundled theorem**: a continuous map `f : X → Y` is a bi-quotient map if and
only if for every topological space `Z` (in the same universe) and continuous map `g : Z → Y`, the
pullback projection `{p : Z × X // g p.1 = f p.2} → Z` is a topological quotient map. -/
theorem Topology.isBiquotientMap_iff_forall_pullback_isQuotientMap
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) :
    IsBiquotientMap f ↔
      ∀ {Z : Type u} [TopologicalSpace Z] {g : Z → Y}, Continuous g →
        Topology.IsQuotientMap (fun p : {p : Z × X // g p.1 = f p.2} ↦ p.1.1) := by
  refine ⟨fun hbi _ _ _ hg ↦ isQuotientMap_pullbackFst_of_isBiquotientMap hbi hg, fun hq ↦ ?_⟩
  have hsurj : Function.Surjective f := fun y ↦ by
    obtain ⟨⟨⟨y', x⟩, hxy⟩, hy⟩ := (hq (Z := Y) (g := id) continuous_id).surjective y
    exact ⟨x, hxy.symm.trans hy⟩
  rw [isBiquotientMap_iff_ultrafilter]
  refine ⟨hf, fun y 𝒢 h𝒢 ↦ ?_⟩
  by_cases hy𝒢 : {y}ᶜ ∈ 𝒢
  · let Z := WithTopology Y (TopologicalSpace.filterTestSpace y 𝒢)
    let κ : Z → Y := WithTopology.ofTopology
    have hqZ := hq (Z := Z) (continuous_ofTopology_filterTestSpace h𝒢)
    let y₀ : Z := WithTopology.toTopology (TopologicalSpace.filterTestSpace y 𝒢) y
    have hnotOpenP :
        ¬ IsOpen ((fun p : {p : Z × X // κ p.1 = f p.2} ↦ p.1.1) ⁻¹' ({y₀} : Set Z)) :=
      fun hpre ↦ not_isOpen_singleton_withTopology_filterTestSpace hy𝒢 (hqZ.isOpen_preimage.mp hpre)
    by_contra! hnot
    apply hnotOpenP
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨⟨z, x⟩, hzx⟩ hz
    have hzy : z = y₀ := hz
    subst hzy
    obtain ⟨U, hU_nhds, hU_nmem⟩ := hnot x hzx.symm
    obtain ⟨W, hWU, hW_open, hxW⟩ := mem_nhds_iff.mp hU_nhds
    have hWc : (f '' W)ᶜ ∈ 𝒢 :=
      𝒢.compl_mem_iff_notMem.mpr fun h ↦ hU_nmem (mem_of_superset h (image_mono hWU))
    let O : Set Z := {y₀} ∪ WithTopology.toTopology (TopologicalSpace.filterTestSpace y 𝒢) ''
      (f '' W)ᶜ
    refine ⟨Subtype.val ⁻¹' (O ×ˢ W), fun p hp ↦ ?_,
      ((isOpen_union_singleton_withTopology_filterTestSpace hWc).prod hW_open).preimage
        continuous_subtype_val, ⟨Or.inl rfl, hxW⟩⟩
    rcases hp.1 with hp1 | ⟨u, hu, hup⟩
    · exact hp1
    · have hku : κ p.1.1 = u := by simpa [κ] using (congrArg WithTopology.ofTopology hup).symm
      exact False.elim (hu (by rw [← hku, p.2]; exact ⟨p.1.2, hp.2, rfl⟩))
  · obtain ⟨x, hx⟩ := hsurj y
    refine ⟨x, hx, fun W hW ↦ mem_of_superset
      (by simpa using (𝒢.mem_or_compl_mem {y}).resolve_right hy𝒢)
      (singleton_subset_iff.mpr ⟨x, mem_of_mem_nhds hW, hx⟩)⟩

/-- **Day--Kelly characterization of universal quotient maps in `TopCat`**: a morphism
`f : X ⟶ Y` in `TopCat.{u}` is a universal effective epimorphism if and only if its underlying
continuous map is a bi-quotient map. -/
theorem TopCat.universalEffectiveEpi_iff_isBiquotientMap {X Y : TopCat.{u}} (f : X ⟶ Y) :
    UniversalEffectiveEpi f ↔ IsBiquotientMap f := by
  rw [universalEffectiveEpi_iff_forall_pullback_fst]
  have hfst : ∀ {Z : TopCat.{u}} (g : Z ⟶ Y),
      EffectiveEpi (pullback.fst g f) ↔
        Topology.IsQuotientMap (fun p : {p : Z × X // g p.1 = f p.2} ↦ p.1.1) := by
    intro Z g
    rw [TopCat.effectiveEpi_iff_isQuotientMap]
    let e := TopCat.homeoOfIso (TopCat.pullbackIsoProdSubtype g f)
    have heq : ⇑(pullback.fst g f) =
        (fun p : {p : Z × X // g p.1 = f p.2} ↦ p.1.1) ∘ ⇑e := by
      ext x
      exact congrArg (fun k : pullback g f ⟶ Z ↦ k x)
        (TopCat.pullbackIsoProdSubtype_hom_fst g f).symm
    rw [heq]
    exact ⟨fun h ↦ e.isQuotientMap.of_comp_isQuotientMap h, fun h ↦ h.comp e.isQuotientMap⟩
  simp_rw [hfst]
  rw [isBiquotientMap_iff_forall_pullback_isQuotientMap f.hom.continuous]
  exact ⟨fun h Z _ g hg ↦ h (TopCat.ofHom ⟨g, hg⟩), fun h Z g ↦ h g.hom.continuous⟩

end DayKelly

/-! ### 3. Subspace collapses `SubspaceCollapse A` and bi-quotient criteria -/

namespace SubspaceCollapse

open PaperLib (SubspaceCollapse)
open PaperLib.SubspaceCollapse

private lemma preimage_image_mk_subset {X : Type*} (A U : Set X) :
    mk A ⁻¹' (mk A '' U) ⊆ A ∪ U := by
  rintro x ⟨y, hyU, hyx⟩
  rcases mk_eq_mk_iff.mp hyx with rfl | ⟨_, hxA⟩
  · exact Or.inr hyU
  · exact Or.inl hxA

private lemma finset_isOpen_union_of_isBiquotientMap {X : Type*} [TopologicalSpace X] (A : Set X)
    (hbi : IsBiquotientMap (mk A)) (hA : ¬ IsOpen A) {ι : Type*} (G : ι → Set X)
    (hG : ∀ i, IsOpen (G i)) (hcov : frontier A ∩ A ⊆ ⋃ i, G i) :
    ∃ F : Finset ι, IsOpen (A ∪ ⋃ i ∈ F, G i) := by
  have hAne : A.Nonempty := nonempty_iff_ne_empty.mpr fun h ↦ hA (by rw [h]; exact isOpen_empty)
  obtain ⟨a₀, ha₀⟩ := hAne
  let q := mk A a₀
  let 𝒰 : Set (Set X) := insert (interior A) (Set.range G)
  have h𝒰_open : ∀ U ∈ 𝒰, IsOpen U := by
    rintro U (rfl | ⟨i, rfl⟩)
    · exact isOpen_interior
    · exact hG i
  have h𝒰_cov : mk A ⁻¹' {q} ⊆ ⋃₀ 𝒰 := fun x hx ↦ by
    have hxA : x ∈ A := by rcases mk_eq_mk_iff.mp hx with rfl | ⟨hxA, _⟩ <;> assumption
    by_cases hxint : x ∈ interior A
    · exact mem_sUnion.mpr ⟨interior A, mem_insert _ _, hxint⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ⟨⟨subset_closure hxA, hxint⟩, hxA⟩)
      exact mem_sUnion.mpr ⟨G i, mem_insert_of_mem _ (mem_range_self i), hi⟩
  obtain ⟨ℱ, hℱ𝒰, hℱ_nhds⟩ := hbi.2 q 𝒰 h𝒰_open h𝒰_cov
  obtain ⟨V, hV_sub, hV_open, hqV⟩ := mem_nhds_iff.mp hℱ_nhds
  classical
  let ℱ' : Finset (Set X) := ℱ.filter (· ∈ Set.range G)
  choose φ hφ using fun S (hS : S ∈ ℱ') ↦ by simpa [ℱ'] using (Finset.mem_filter.mp hS).2
  let F : Finset ι := ℱ'.attach.image fun S ↦ φ S.1 S.2
  have hsub1 : A ⊆ mk A ⁻¹' V := fun a ha ↦ by
    rw [mem_preimage, show mk A a = q from mk_eq_mk_iff.mpr (Or.inr ⟨ha, ha₀⟩)]
    exact hqV
  have hsub2 : mk A ⁻¹' V ⊆ A ∪ ⋃ i ∈ F, G i := fun x hx ↦ by
    obtain ⟨U, hUℱ, hxim⟩ := mem_iUnion₂.mp (hV_sub hx)
    rcases preimage_image_mk_subset A U hxim with hxA | hxU
    · exact Or.inl hxA
    · rcases hℱ𝒰 hUℱ with rfl | ⟨i, rfl⟩
      · exact Or.inl (interior_subset hxU)
      · have hmem : G i ∈ ℱ' := Finset.mem_filter.mpr ⟨hUℱ, mem_range_self i⟩
        refine Or.inr (mem_iUnion₂.mpr ⟨φ (G i) hmem,
          Finset.mem_image_of_mem _ (Finset.mem_attach ℱ' ⟨G i, hmem⟩), ?_⟩)
        simpa [hφ (G i) hmem] using hxU
  have heq : A ∪ ⋃ i ∈ F, G i = (mk A ⁻¹' V) ∪ ⋃ i ∈ F, G i :=
    le_antisymm (union_subset (hsub1.trans subset_union_left) subset_union_right)
      (union_subset hsub2 subset_union_right)
  exact ⟨F, heq ▸ (hV_open.preimage (continuous_mk A)).union (isOpen_biUnion fun i _ ↦ hG i)⟩

/-- **Subspace-collapse bi-quotient criterion**: `SubspaceCollapse.mk A : X → SubspaceCollapse A`
is a bi-quotient (equivalently, universal quotient) map if and only if:
(a) whenever `A` is not open, every open cover of `frontier A ∩ A` has a finite subfamily whose
union with `A` is open; and
(b) whenever `A` is not closed, for every open `U` meeting `closure A \ A`, `U ∪ A` is open. -/
theorem isBiquotientMap_mk_iff {X : Type u} [TopologicalSpace X] (A : Set X) :
    IsBiquotientMap (mk A) ↔
      (¬ IsOpen A → ∀ {ι : Type u} (G : ι → Set X), (∀ i, IsOpen (G i)) →
        frontier A ∩ A ⊆ ⋃ i, G i → ∃ F : Finset ι, IsOpen (A ∪ ⋃ i ∈ F, G i)) ∧
      (¬ IsClosed A → ∀ U : Set X, IsOpen U → (U ∩ (closure A \ A)).Nonempty →
        IsOpen (U ∪ A)) := by
  refine ⟨fun hbi ↦ ⟨fun hA _ G hG hcov ↦ finset_isOpen_union_of_isBiquotientMap A hbi hA G hG hcov,
      fun _ U hU ⟨x, hxU, hxcl, hxnA⟩ ↦ ?_⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  · have hfib : mk A ⁻¹' {mk A x} ⊆ U := fun z hz ↦ by
      rcases mk_eq_mk_iff.mp hz with rfl | ⟨_, hxA⟩
      · exact hxU
      · exact False.elim (hxnA hxA)
    obtain ⟨W, hW_sub, hW_open, hxW⟩ :=
      mem_nhds_iff.mp (hbi.isHereditarilyQuotientMap.2.2 (mk A x) U hU hfib)
    obtain ⟨a, haW, haA⟩ :=
      mem_closure_iff.mp hxcl (mk A ⁻¹' W) (hW_open.preimage (continuous_mk A)) hxW
    have hA_sub : A ⊆ mk A ⁻¹' W := fun a' ha' ↦ by
      rw [mem_preimage, show mk A a' = mk A a from mk_eq_mk_iff.mpr (Or.inr ⟨ha', haA⟩)]
      exact haW
    have hW_sub' : mk A ⁻¹' W ⊆ U ∪ A := fun z hz ↦
      (preimage_image_mk_subset A U (hW_sub hz)).elim Or.inr Or.inl
    have heq : U ∪ A = U ∪ mk A ⁻¹' W :=
      le_antisymm (union_subset subset_union_left (hA_sub.trans subset_union_right))
        (union_subset subset_union_left hW_sub')
    exact heq ▸ hU.union (hW_open.preimage (continuous_mk A))
  · refine (isBiquotientMap_iff _).mpr ⟨continuous_mk A, fun q 𝒰 h𝒰_open hcov ↦ ?_⟩
    obtain ⟨x, rfl⟩ := mk_surjective A q
    by_cases hxA : x ∈ A
    · have hA_cov : A ⊆ ⋃₀ 𝒰 := fun a ha ↦ hcov (mk_eq_mk_iff.mpr (Or.inr ⟨ha, hxA⟩))
      by_cases hA_open : IsOpen A
      · obtain ⟨U, hU𝒰, hxU⟩ := mem_sUnion.mp (hcov rfl)
        classical
        refine ⟨{U}, by simpa using hU𝒰, ?_⟩
        have hpre : mk A ⁻¹' {mk A x} = A := by
          ext z; simp only [mem_preimage, mem_singleton_iff, mk_eq_mk_iff]
          exact ⟨fun h ↦ h.elim (fun e ↦ e ▸ hxA) And.left, fun hz ↦ Or.inr ⟨hz, hxA⟩⟩
        have hq_open : IsOpen ({mk A x} : Set (SubspaceCollapse A)) := by
          rw [← (isQuotientMap_mk A).isOpen_preimage, hpre]; exact hA_open
        exact mem_of_superset (hq_open.mem_nhds rfl) (singleton_subset_iff.mpr (by
          simp only [mem_iUnion, Finset.mem_singleton, exists_prop, exists_eq_left]
          exact ⟨x, hxU, rfl⟩))
      · have hfr_ne : (frontier A ∩ A).Nonempty := by
          by_contra hfr
          exact hA_open (interior_eq_iff_isOpen.mp (interior_subset.antisymm fun a ha ↦
            (mem_interior_iff_notMem_frontier ha).mpr fun hafr ↦ hfr ⟨a, hafr, ha⟩))
        obtain ⟨a₁, _, ha₁A⟩ := hfr_ne
        obtain ⟨U₀, hU₀𝒰, ha₁U₀⟩ := mem_sUnion.mp (hA_cov ha₁A)
        obtain ⟨F, hF_open⟩ := ha hA_open (ι := ↥𝒰) Subtype.val (fun i ↦ h𝒰_open i.1 i.2)
          (fun a ha ↦ by
            obtain ⟨U, hU𝒰, haU⟩ := mem_sUnion.mp (hA_cov ha.2)
            exact mem_iUnion.mpr ⟨⟨U, hU𝒰⟩, haU⟩)
        classical
        let F' : Finset ↥𝒰 := insert ⟨U₀, hU₀𝒰⟩ F
        let ℱ : Finset (Set X) := F'.image Subtype.val
        refine ⟨ℱ, fun U hU ↦ by
          obtain ⟨⟨U, hU𝒰⟩, _, rfl⟩ := Finset.mem_image.mp hU; exact hU𝒰, ?_⟩
        have hpre_eq : mk A ⁻¹' (⋃ U ∈ ℱ, mk A '' U) = A ∪ ⋃ i ∈ F', i.1 := by
          ext z
          constructor
          · intro hz
            obtain ⟨U, hUℱ, y, hyU, hyz⟩ := mem_iUnion₂.mp hz
            obtain ⟨i, hiF', rfl⟩ := Finset.mem_image.mp hUℱ
            rcases mk_eq_mk_iff.mp hyz with hyz | ⟨_, hzA⟩
            · exact Or.inr (mem_iUnion₂.mpr ⟨i, hiF', hyz ▸ hyU⟩)
            · exact Or.inl hzA
          · rintro (hzA | hzF')
            · exact mem_iUnion₂.mpr ⟨U₀,
                Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _), a₁, ha₁U₀,
                mk_eq_mk_iff.mpr (Or.inr ⟨ha₁A, hzA⟩)⟩
            · obtain ⟨i, hiF', hzi⟩ := mem_iUnion₂.mp hzF'
              exact mem_iUnion₂.mpr ⟨i.1, Finset.mem_image_of_mem _ hiF', z, hzi, rfl⟩
        have hunion : A ∪ ⋃ i ∈ F', i.1 = (A ∪ ⋃ i ∈ F, i.1) ∪ U₀ := by
          ext z; simp only [F', Finset.mem_insert, mem_union, mem_iUnion]
          refine ⟨?_, ?_⟩
          · rintro (hzA | ⟨i, rfl | hiF, hzi⟩)
            · exact Or.inl (Or.inl hzA)
            · exact Or.inr hzi
            · exact Or.inl (Or.inr ⟨i, hiF, hzi⟩)
          · rintro ((hzA | ⟨i, hiF, hzi⟩) | hzU)
            · exact Or.inl hzA
            · exact Or.inr ⟨i, Or.inr hiF, hzi⟩
            · exact Or.inr ⟨⟨U₀, hU₀𝒰⟩, Or.inl rfl, hzU⟩
        have hopen_img : IsOpen (⋃ U ∈ ℱ, mk A '' U) := by
          rw [← (isQuotientMap_mk A).isOpen_preimage, hpre_eq, hunion]
          exact hF_open.union (h𝒰_open U₀ hU₀𝒰)
        exact hopen_img.mem_nhds (mem_iUnion₂.mpr ⟨U₀,
          Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _), a₁, ha₁U₀,
          mk_eq_mk_iff.mpr (Or.inr ⟨ha₁A, hxA⟩)⟩)
    · obtain ⟨U, hU𝒰, hxU⟩ := mem_sUnion.mp (hcov rfl)
      classical
      refine ⟨{U}, by simpa using hU𝒰, ?_⟩
      by_cases hxcl : x ∈ closure A
      · have hnotcl : ¬ IsClosed A := fun hc ↦ hxA (hc.closure_subset hxcl)
        have hUA_open : IsOpen (U ∪ A) :=
          hb hnotcl U (h𝒰_open U hU𝒰) ⟨x, hxU, hxcl, hxA⟩
        obtain ⟨a, haU, haA⟩ := mem_closure_iff.mp hxcl U (h𝒰_open U hU𝒰) hxU
        have hopen_img : IsOpen (mk A '' U) := by
          rw [← (isQuotientMap_mk A).isOpen_preimage,
            preimage_mk_image_mk_of_nonempty ⟨a, haU, haA⟩]
          exact hUA_open
        simpa using hopen_img.mem_nhds ⟨x, hxU, rfl⟩
      · let V : Set X := U ∩ (closure A)ᶜ
        have hpre_V : mk A ⁻¹' (mk A '' V) = V := by
          ext z; refine ⟨fun ⟨v, hvV, hvz⟩ ↦ ?_, fun hzV ↦ ⟨z, hzV, rfl⟩⟩
          rcases mk_eq_mk_iff.mp hvz with rfl | ⟨hvA, _⟩
          · exact hvV
          · exact False.elim (hvV.2 (subset_closure hvA))
        have hopen_img : IsOpen (mk A '' V) := by
          rw [← (isQuotientMap_mk A).isOpen_preimage, hpre_V]
          exact (h𝒰_open U hU𝒰).inter isClosed_closure.isOpen_compl
        exact mem_of_superset (hopen_img.mem_nhds ⟨x, ⟨hxU, hxcl⟩, rfl⟩)
          (by simpa using image_mono (inter_subset_left : V ⊆ U))

/-- If `A` is closed and `frontier A` is compact, then `SubspaceCollapse.mk A` is a bi-quotient
map. -/
theorem isBiquotientMap_mk_of_isClosed_isCompact_frontier {X : Type u} [TopologicalSpace X]
    {A : Set X} (hA_closed : IsClosed A) (hfr_comp : IsCompact (frontier A)) :
    IsBiquotientMap (mk A) := by
  rw [isBiquotientMap_mk_iff]
  refine ⟨fun _ _ G hG hcov ↦ ?_, fun hnot _ _ _ ↦ absurd hA_closed hnot⟩
  obtain ⟨F, hF⟩ := hfr_comp.elim_finite_subcover G hG
    ((subset_inter Subset.rfl hA_closed.frontier_subset).trans hcov)
  have heq : A ∪ ⋃ i ∈ F, G i = interior A ∪ ⋃ i ∈ F, G i := by
    apply le_antisymm
    · rintro x (hxA | hxF)
      · by_cases hxint : x ∈ interior A
        · exact Or.inl hxint
        · exact Or.inr (hF ⟨subset_closure hxA, hxint⟩)
      · exact Or.inr hxF
    · exact union_subset (interior_subset.trans subset_union_left) subset_union_right
  exact ⟨F, heq ▸ isOpen_interior.union (isOpen_biUnion fun i _ ↦ hG i)⟩

/-- If `X` is Hausdorff and `A : Set X` is compact, then `SubspaceCollapse.mk A` is a bi-quotient
map. -/
theorem isBiquotientMap_mk_of_t2_isCompact {X : Type u} [TopologicalSpace X] [T2Space X]
    {A : Set X} (hA : IsCompact A) :
    IsBiquotientMap (mk A) :=
  isBiquotientMap_mk_of_isClosed_isCompact_frontier hA.isClosed
    (hA.of_isClosed_subset isClosed_frontier hA.isClosed.frontier_subset)

/-- On a regular space `X`, for a closed subset `A : Set X`, `SubspaceCollapse.mk A` is a
bi-quotient map if and only if `frontier A` is compact. -/
theorem isBiquotientMap_mk_iff_isCompact_frontier {X : Type u} [TopologicalSpace X]
    [RegularSpace X] {A : Set X} (hA_closed : IsClosed A) :
    IsBiquotientMap (mk A) ↔ IsCompact (frontier A) := by
  refine ⟨fun hbi ↦ ?_, fun hfr ↦ isBiquotientMap_mk_of_isClosed_isCompact_frontier hA_closed hfr⟩
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro 𝒰 h𝒰
  obtain ⟨a₀, ha₀⟩ := (𝒰.nonempty_of_mem h𝒰).mono hA_closed.frontier_subset
  let ℳ : Filter X :=
    { sets := {S : Set X | {x ∈ frontier A | S ∈ 𝓝 x ⊓ 𝓟 Aᶜ} ∈ 𝒰}
      univ_sets := by simpa [univ_mem] using h𝒰
      sets_of_superset hs hsub := mem_of_superset hs fun x hx ↦
        ⟨hx.1, mem_of_superset hx.2 hsub⟩
      inter_sets hs ht := mem_of_superset (inter_mem hs ht) fun x hx ↦
        ⟨hx.1.1, inter_mem hx.1.2 hx.2.2⟩ }
  have hℳ_neBot : ℳ.NeBot := neBot_iff.mpr fun hbot ↦ by
    have hempty : ∅ ∈ ℳ := hbot ▸ empty_mem_iff_bot.mpr rfl
    have hsub : {x ∈ frontier A | (∅ : Set X) ∈ 𝓝 x ⊓ 𝓟 Aᶜ} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hxfr hmem
      have hxfr' := hxfr
      rw [frontier_eq_closure_inter_closure] at hxfr'
      exact mem_closure_iff_nhds_ne_bot.mp hxfr'.2 (empty_mem_iff_bot.mp hmem)
    change {x ∈ frontier A | (∅ : Set X) ∈ 𝓝 x ⊓ 𝓟 Aᶜ} ∈ 𝒰 at hempty
    rw [hsub] at hempty
    exact 𝒰.empty_notMem hempty
  obtain ⟨𝒢, h𝒢ℳ⟩ := Ultrafilter.exists_le ℳ
  have hAc_ℳ : Aᶜ ∈ ℳ := show {x ∈ frontier A | Aᶜ ∈ 𝓝 x ⊓ 𝓟 Aᶜ} ∈ 𝒰 from
    mem_of_superset h𝒰 fun x hx ↦ ⟨hx, mem_inf_of_right (mem_principal_self Aᶜ)⟩
  have hAc_𝒢 : Aᶜ ∈ 𝒢 := h𝒢ℳ hAc_ℳ
  have hq_nhds : ↑(𝒢.map (mk A)) ≤ 𝓝 (mk A a₀) := by
    intro W hW
    obtain ⟨O, hOW, hO_open, ha₀O⟩ := mem_nhds_iff.mp hW
    have hpre_open : IsOpen (mk A ⁻¹' O) := hO_open.preimage (continuous_mk A)
    have hA_pre : A ⊆ mk A ⁻¹' O := fun a ha ↦ by
      rw [mem_preimage, show mk A a = mk A a₀ from mk_eq_mk_iff.mpr (Or.inr ⟨ha, ha₀⟩)]
      exact ha₀O
    have hpre_ℳ : mk A ⁻¹' O ∈ ℳ := show {x ∈ frontier A | mk A ⁻¹' O ∈ 𝓝 x ⊓ 𝓟 Aᶜ} ∈ 𝒰 from
      mem_of_superset h𝒰 fun x hxfr ↦
        ⟨hxfr, mem_inf_of_left (hpre_open.mem_nhds (hA_pre (hA_closed.frontier_subset hxfr)))⟩
    exact mem_of_superset (h𝒢ℳ hpre_ℳ) (preimage_mono hOW)
  obtain ⟨y, hy_fib, hy_lift⟩ :=
    ((isBiquotientMap_iff_ultrafilter (mk A)).mp hbi).2 (mk A a₀) (𝒢.map (mk A)) hq_nhds
  have hyA : y ∈ A := by rcases mk_eq_mk_iff.mp hy_fib with rfl | ⟨hyA, _⟩ <;> assumption
  have h𝒢_nhds : ↑𝒢 ≤ 𝓝 y := fun V hV ↦
    mem_of_superset (inter_mem (hy_lift V hV) hAc_𝒢) fun z hz ↦
      (preimage_image_mk_subset A V hz.1).elim (fun hzA ↦ False.elim (hz.2 hzA)) id
  have hyfr : y ∈ frontier A := by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure hyA, mem_closure_iff_nhds.mpr fun V hV ↦
      𝒢.nonempty_of_mem (inter_mem (h𝒢_nhds hV) hAc_𝒢)⟩
  refine ⟨y, hyfr, fun W hW ↦ ?_⟩
  obtain ⟨T, hT_nhds, hT_closed, hTW⟩ := exists_mem_nhds_isClosed_subset hW
  have hTc_nmem : Tᶜ ∉ ℳ := fun h ↦ 𝒢.compl_notMem (h𝒢_nhds hT_nhds) (h𝒢ℳ h)
  have hBc : ({x ∈ frontier A | Tᶜ ∈ 𝓝 x ⊓ 𝓟 Aᶜ})ᶜ ∈ 𝒰 := 𝒰.compl_mem_iff_notMem.mpr hTc_nmem
  refine mem_of_superset (inter_mem h𝒰 hBc) fun x ⟨hxfr, hxBc⟩ ↦ ?_
  have hx_not : x ∉ Tᶜ := fun hxTc ↦
    hxBc ⟨hxfr, mem_inf_of_left (hT_closed.isOpen_compl.mem_nhds hxTc)⟩
  exact hTW (notMem_compl_iff.mp hx_not)

end SubspaceCollapse

/-! ### 4. Sieve colimits and canonical basis in `TopCat` -/

section SieveColimits

namespace TopCat

/-- Underlying joint-image subtype of the sieve colimit `TopCat.sieveColimit S`. -/
abbrev sieveColimitCarrier {X : TopCat.{u}} (S : Sieve X) : Type u :=
  {x : X // ∃ (Y : TopCat.{u}) (f : Y ⟶ X), S f ∧ ∃ y : Y, f y = x}

/-- Corestriction map from the domain of an arrow `d : S.arrows.category` into
`TopCat.sieveColimitCarrier S`. -/
def sieveColimitLegFun {X : TopCat.{u}} (S : Sieve X) (d : S.arrows.category) :
    d.obj.left → sieveColimitCarrier S :=
  fun y ↦ ⟨d.obj.hom y, ⟨d.obj.left, d.obj.hom, d.property, y, rfl⟩⟩

/-- Definitional characterization of `TopCat.sieveColimitLegFun`. -/
lemma sieveColimitLegFun_def {X : TopCat.{u}} (S : Sieve X) (d : S.arrows.category) :
    sieveColimitLegFun S d = fun y ↦ ⟨d.obj.hom y, ⟨d.obj.left, d.obj.hom, d.property, y, rfl⟩⟩ :=
  rfl

/-- Coercion to `X` of `TopCat.sieveColimitLegFun S d y` is `d.obj.hom y`. -/
@[simp, grind =]
lemma sieveColimitLegFun_coe {X : TopCat.{u}} (S : Sieve X) (d : S.arrows.category)
    (y : d.obj.left) :
    (sieveColimitLegFun S d y : X) = d.obj.hom y :=
  rfl

/-- Coinduced topology on `TopCat.sieveColimitCarrier S`. -/
local instance instTopologicalSpaceSieveColimitCarrierDayKelly {X : TopCat.{u}}
    (S : Sieve X) :
    TopologicalSpace (sieveColimitCarrier S) :=
  ⨆ d : S.arrows.category, TopologicalSpace.coinduced (sieveColimitLegFun S d) d.obj.left.str

/-- Explicit sieve colimit object in `TopCat.{u}` realized on the joint image of arrows in `S`
equipped with the topology coinduced by all corestrictions of arrows in `S`. -/
def sieveColimit {X : TopCat.{u}} (S : Sieve X) : TopCat.{u} :=
  TopCat.of (sieveColimitCarrier S)

/-- Definitional characterization of `TopCat.sieveColimit`. -/
lemma sieveColimit_def {X : TopCat.{u}} (S : Sieve X) :
    sieveColimit S = TopCat.of (sieveColimitCarrier S) :=
  rfl

/-- Canonical inclusion `TopCat.sieveColimit S ⟶ X`. -/
def sieveColimitInclusion {X : TopCat.{u}} (S : Sieve X) : sieveColimit S ⟶ X :=
  @ofHom (sieveColimitCarrier S) X _ _ ⟨Subtype.val, by
    change Continuous[(⨆ d : S.arrows.category,
      TopologicalSpace.coinduced (sieveColimitLegFun S d) d.obj.left.str), X.str] Subtype.val
    rw [continuous_iff_le_induced, iSup_le_iff]
    intro d
    rw [coinduced_le_iff_le_induced, induced_compose]
    exact continuous_iff_le_induced.mp d.obj.hom.hom.continuous⟩

/-- Evaluation of `TopCat.sieveColimitInclusion S` unwraps `Subtype.val`. -/
@[simp, grind =]
lemma sieveColimitInclusion_apply {X : TopCat.{u}} (S : Sieve X) (x : sieveColimitCarrier S) :
    (sieveColimitInclusion S) x = x.1 :=
  rfl

/-- Explicit colimit cocone over `S.arrows.diagram` with vertex `TopCat.sieveColimit S`. -/
def sieveColimitCocone {X : TopCat.{u}} (S : Sieve X) : Cocone S.arrows.diagram where
  pt := sieveColimit S
  ι :=
    { app := fun d ↦ @ofHom d.obj.left (sieveColimitCarrier S) _ _
        ⟨sieveColimitLegFun S d, continuous_iff_coinduced_le.mpr
          (le_iSup (fun d' : S.arrows.category ↦
            TopologicalSpace.coinduced (sieveColimitLegFun S d') d'.obj.left.str) d)⟩
      naturality := fun {d₁ d₂} u ↦ by
        dsimp; ext y; apply Subtype.ext
        exact congrArg (fun k : d₁.obj.left ⟶ X ↦ k y) (Over.w u.hom) }

/-- The vertex of `TopCat.sieveColimitCocone S` is `TopCat.sieveColimit S`. -/
@[simp]
lemma sieveColimitCocone_pt {X : TopCat.{u}} (S : Sieve X) :
    (sieveColimitCocone S).pt = sieveColimit S :=
  rfl

/-- Constant maps into the joint image of a sieve `S` belong to `S`. -/
theorem sieveColimit_const_mem {X : TopCat.{u}} (S : Sieve X) {x : X}
    (hx : ∃ (Y : TopCat.{u}) (f : Y ⟶ X), S f ∧ ∃ y : Y, f y = x) :
    S (TopCat.const (Y := X) (X := TopCat.of PUnit.{u + 1}) x) := by
  obtain ⟨Y, f, hf, y, rfl⟩ := hx
  have heq : (TopCat.const (Y := Y) (X := TopCat.of PUnit.{u + 1}) y) ≫ f =
      TopCat.const (f y) := by ext; rfl
  exact heq ▸ S.downward_closed hf _

/-- Cocone legs at any point of an arrow in `S` factor through the corresponding constant arrow. -/
theorem sieveColimit_const_fac {X : TopCat.{u}} (S : Sieve X) (s : Cocone S.arrows.diagram)
    (d : S.arrows.category) (y : d.obj.left) :
    s.ι.app ⟨Over.mk (TopCat.const (d.obj.hom y)),
      sieveColimit_const_mem S (sieveColimitLegFun S d y).2⟩ PUnit.unit = s.ι.app d y := by
  let d₀ : S.arrows.category :=
    ⟨Over.mk (TopCat.const (d.obj.hom y)), sieveColimit_const_mem S (sieveColimitLegFun S d y).2⟩
  let u : d₀ ⟶ d := ObjectProperty.homMk (Over.homMk (TopCat.const y) (by ext; rfl))
  have hw := congrArg (fun k : d₀.obj.left ⟶ s.pt ↦ k PUnit.unit) (s.w u)
  exact hw.symm

/-- `TopCat.sieveColimitCocone S` is a colimit cocone over `S.arrows.diagram`. -/
def sieveColimitIsColimit {X : TopCat.{u}} (S : Sieve X) : IsColimit (sieveColimitCocone S) where
  desc s :=
    let f : sieveColimitCarrier S → s.pt := fun x ↦
      s.ι.app ⟨Over.mk (TopCat.const x.1), sieveColimit_const_mem S x.2⟩ PUnit.unit
    have hfac : ∀ d : S.arrows.category, f ∘ sieveColimitLegFun S d = ⇑(s.ι.app d) := fun d ↦
      funext fun y ↦ sieveColimit_const_fac S s d y
    have hcont : Continuous f := by
      change Continuous[(⨆ d : S.arrows.category,
        TopologicalSpace.coinduced (sieveColimitLegFun S d) d.obj.left.str), s.pt.str] f
      rw [continuous_iff_le_induced, iSup_le_iff]
      intro d
      rw [coinduced_le_iff_le_induced, induced_compose, hfac d]
      exact continuous_iff_le_induced.mp (s.ι.app d).hom.continuous
    @ofHom (sieveColimitCarrier S) s.pt _ _ ⟨f, hcont⟩
  fac s d := by ext y; exact sieveColimit_const_fac S s d y
  uniq s m hm := by
    ext x
    let x' : sieveColimitCarrier S := x
    let d₀ : S.arrows.category := ⟨Over.mk (TopCat.const x'.1), sieveColimit_const_mem S x'.2⟩
    have h0 : (sieveColimitCocone S).ι.app d₀ PUnit.unit = x := Subtype.ext rfl
    calc
      m x = m ((sieveColimitCocone S).ι.app d₀ PUnit.unit) := congrArg m h0.symm
      _ = s.ι.app d₀ PUnit.unit := by rw [← comp_app, hm d₀]

namespace UniversalQuotient

/-- `TopCat.{u}` admits a colimit for every sieve diagram `S.arrows.diagram`. -/
scoped instance instHasColimitSieveDiagram {X : TopCat.{u}} (S : Sieve X) :
    HasColimit S.arrows.diagram :=
  ⟨⟨⟨sieveColimitCocone S, sieveColimitIsColimit S⟩⟩⟩

end UniversalQuotient

open scoped UniversalQuotient

/-- The canonical comparison morphism `colimit.desc S.arrows.diagram S.arrows.cocone` from the
sieve colimit to `X` is a monomorphism in `TopCat.{u}`. -/
theorem mono_colimitDesc_sieveArrows {X : TopCat.{u}} (S : Sieve X) :
    Mono (colimit.desc S.arrows.diagram S.arrows.cocone) := by
  let e : colimit S.arrows.diagram ≅ sieveColimit S :=
    colimit.isoColimitCocone ⟨sieveColimitCocone S, sieveColimitIsColimit S⟩
  have hcomp : colimit.desc S.arrows.diagram S.arrows.cocone =
      e.hom ≫ sieveColimitInclusion S := by
    apply colimit.hom_ext
    intro d
    rw [colimit.ι_desc]
    ext y
    have hi : colimit.ι S.arrows.diagram d ≫ e.hom = (sieveColimitCocone S).ι.app d :=
      colimit.isoColimitCocone_ι_hom ⟨sieveColimitCocone S, sieveColimitIsColimit S⟩ d
    have hiy := congrArg (fun k : S.arrows.diagram.obj d ⟶ sieveColimit S ↦ k y) hi
    change d.obj.hom y = (sieveColimitInclusion S) ((colimit.ι S.arrows.diagram d ≫ e.hom) y)
    rw [hiy]
    rfl
  have : Mono (sieveColimitInclusion S) :=
    (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  rw [hcomp]
  exact mono_comp e.hom (sieveColimitInclusion S)

/-- `TopCat.sieveColimitInclusion S` is injective. -/
theorem sieveColimitInclusion_injective {X : TopCat.{u}} (S : Sieve X) :
    Function.Injective (sieveColimitInclusion S) :=
  Subtype.val_injective

/-- Open sets in `TopCat.sieveColimit S` are precisely sets whose preimage under every
cocone leg `(sieveColimitCocone S).ι.app d` is open. -/
theorem sieveColimit_isOpen_iff {X : TopCat.{u}} (S : Sieve X) (U : Set (sieveColimit S)) :
    IsOpen U ↔ ∀ (Y : TopCat.{u}) (f : Y ⟶ X) (hf : S f),
      IsOpen ((sieveColimitCocone S).ι.app ⟨Over.mk f, hf⟩ ⁻¹' U) :=
  (TopCat.isOpen_iff_of_isColimit (sieveColimitCocone S) (sieveColimitIsColimit S) U).trans
    ⟨fun h _ f hf ↦ h ⟨Over.mk f, hf⟩, fun h d ↦ h d.obj.left d.obj.hom d.property⟩

/-- A sieve `S` on `X : TopCat.{u}` is effective epimorphic iff `TopCat.sieveColimitInclusion S`
is an isomorphism. -/
theorem sieveColimit_effectiveEpimorphic_iff {X : TopCat.{u}} (S : Sieve X) :
    S.EffectiveEpimorphic ↔ IsIso (sieveColimitInclusion S) := by
  have hfac : (sieveColimitIsColimit S).desc S.arrows.cocone = sieveColimitInclusion S :=
    ((sieveColimitIsColimit S).uniq S.arrows.cocone (sieveColimitInclusion S)
      fun d ↦ by ext y; rfl).symm
  refine ⟨fun ⟨hc⟩ ↦ ?_, fun hiso ↦ ?_⟩
  · let e : sieveColimit S ≅ S.arrows.cocone.pt :=
      (sieveColimitIsColimit S).coconePointUniqueUpToIso hc
    have heq : e.hom = sieveColimitInclusion S := by
      rw [← hfac]
      exact (sieveColimitIsColimit S).uniq S.arrows.cocone e.hom fun d ↦
        (sieveColimitIsColimit S).comp_coconePointUniqueUpToIso_hom hc d
    exact heq ▸ inferInstanceAs (IsIso e.hom)
  · have hiso_desc : IsIso ((sieveColimitIsColimit S).desc S.arrows.cocone) := by
      rw [hfac]; exact hiso
    exact ⟨IsColimit.ofIsoColimit (sieveColimitIsColimit S)
      (Cocone.ext (asIso ((sieveColimitIsColimit S).desc S.arrows.cocone))
        fun d ↦ (sieveColimitIsColimit S).fac S.arrows.cocone d)⟩

private lemma sieve_effectiveEpimorphic_mono {X : TopCat.{u}} {S₁ S₂ : Sieve X} (hle : S₁ ≤ S₂)
    (h₁ : S₁.EffectiveEpimorphic) : S₂.EffectiveEpimorphic := by
  rw [sieveColimit_effectiveEpimorphic_iff] at h₁ ⊢
  let e : sieveColimit S₁ ≃ₜ X := TopCat.homeoOfIso (asIso (sieveColimitInclusion S₁))
  have hinj₂ : Function.Injective (sieveColimitInclusion S₂) := Subtype.val_injective
  have hbij : Function.Bijective (sieveColimitInclusion S₂) := by
    refine ⟨hinj₂, fun x ↦ ?_⟩
    obtain ⟨y, hy⟩ := e.surjective x
    obtain ⟨Y, f, hf, z, hz⟩ := (y : sieveColimitCarrier S₁).2
    exact ⟨⟨x, ⟨Y, f, hle _ hf, z, hz.trans hy⟩⟩, rfl⟩
  refine isIso_of_bijective_of_isOpenMap _ hbij fun U hU ↦ ?_
  rw [sieveColimit_isOpen_iff] at hU
  have hpre : IsOpen (sieveColimitInclusion S₁ ⁻¹' (sieveColimitInclusion S₂ '' U)) := by
    rw [sieveColimit_isOpen_iff]
    intro Y f hf
    have heq : (sieveColimitCocone S₁).ι.app ⟨Over.mk f, hf⟩ ⁻¹'
        (sieveColimitInclusion S₁ ⁻¹' (sieveColimitInclusion S₂ '' U)) =
        (sieveColimitCocone S₂).ι.app ⟨Over.mk f, hle _ hf⟩ ⁻¹' U := by
      ext y; constructor
      · rintro ⟨w, hwU, hwy⟩
        have h0 : sieveColimitInclusion S₁ ((sieveColimitCocone S₁).ι.app ⟨Over.mk f, hf⟩ y) =
            f y := rfl
        have h1 : sieveColimitInclusion S₂ w = f y := hwy.trans h0
        have h2 : sieveColimitInclusion S₂
            ((sieveColimitCocone S₂).ι.app ⟨Over.mk f, hle _ hf⟩ y) = f y := rfl
        have hw_eq : w = (sieveColimitCocone S₂).ι.app ⟨Over.mk f, hle _ hf⟩ y :=
          hinj₂ (h1.trans h2.symm)
        exact show (sieveColimitCocone S₂).ι.app ⟨Over.mk f, hle _ hf⟩ y ∈ U from hw_eq ▸ hwU
      · intro hy; exact ⟨_, hy, rfl⟩
    exact heq ▸ hU Y f (hle _ hf)
  have himg : sieveColimitInclusion S₂ '' U =
      e '' (sieveColimitInclusion S₁ ⁻¹' (sieveColimitInclusion S₂ '' U)) := by
    ext x; constructor
    · rintro ⟨w, hwU, rfl⟩
      obtain ⟨y, hy⟩ := e.surjective (sieveColimitInclusion S₂ w)
      exact ⟨y, ⟨w, hwU, hy.symm⟩, hy⟩
    · rintro ⟨y, ⟨w, hwU, hwy⟩, rfl⟩; exact ⟨w, hwU, hwy⟩
  exact himg ▸ e.isOpenMap _ hpre

end TopCat

/-! ### 4B. Distributivity of `Type u`-coproducts and pullbacks in `TopCat.{u}` -/

section SigmaDistributivity

/-- Distributivity isomorphism `∐ (fun i ↦ pullback g (f i)) ≅ pullback g (Sigma.desc f)` in
`TopCat.{u}`. -/
noncomputable def TopCat.sigmaPullbackIsoPullbackSigma {B B' : TopCat.{u}} {ι : Type u}
    (g : B' ⟶ B) (A : ι → TopCat.{u}) (f : ∀ i, A i ⟶ B) :
    (∐ fun i ↦ pullback g (f i)) ≅ pullback g (Sigma.desc f) := by
  let eSigma := TopCat.sigmaIsoSigma (fun i ↦ pullback g (f i))
  let eP (i : ι) := TopCat.homeoOfIso (TopCat.pullbackIsoProdSubtype g (f i))
  let h₁ : (Σ i, ↥(pullback g (f i))) ≃ₜ Σ i, {p : B' × A i // g p.1 = f i p.2} :=
    { toEquiv := Equiv.sigmaCongrRight fun i ↦ (eP i).toEquiv
      continuous_toFun := continuous_sigma fun i ↦ continuous_sigmaMk.comp (eP i).continuous
      continuous_invFun := continuous_sigma fun i ↦ continuous_sigmaMk.comp (eP i).symm.continuous }
  let eq₂ : (Σ i, {p : B' × A i // g p.1 = f i p.2}) ≃
      {p : Σ i, B' × A i // g p.2.1 = f p.1 p.2.2} :=
    { toFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      invFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let h₂ : (Σ i, {p : B' × A i // g p.1 = f i p.2}) ≃ₜ
      {p : Σ i, B' × A i // g p.2.1 = f p.1 p.2.2} :=
    Equiv.toHomeomorphOfContinuousOpen eq₂
      (continuous_sigma fun i ↦ by
        change Continuous (fun a : {p : B' × A i // g p.1 = f i p.2} ↦
          (⟨⟨i, a.1⟩, a.2⟩ : {p : Σ j, B' × A j // g p.2.1 = f p.1 p.2.2}))
        exact ((@continuous_sigmaMk ι (fun j ↦ B' × A j) _ i).comp
          continuous_subtype_val).subtype_mk _)
      (isOpenMap_sigma.mpr fun i U hU ↦ by
        obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU
        have himg : (fun a : {x : B' × A i // g x.1 = f i x.2} ↦ eq₂ ⟨i, a⟩) ''
            (Subtype.val ⁻¹' V) = Subtype.val ⁻¹' (Sigma.mk i '' V) := by
          ext ⟨⟨j, y⟩, hy⟩; simp only [eq₂, mem_image, mem_preimage, Subtype.exists]
          refine ⟨?_, ?_⟩
          · rintro ⟨x, _, hxV, heq⟩; cases heq; exact ⟨x, hxV, rfl⟩
          · rintro ⟨x, hxV, heq⟩; cases heq; exact ⟨x, hy, hxV, rfl⟩
        change IsOpen ((fun a : {x : B' × A i // g x.1 = f i x.2} ↦ eq₂ ⟨i, a⟩) ''
          (Subtype.val ⁻¹' V))
        rw [himg]
        have hσ : IsOpenMap (@Sigma.mk ι (fun j ↦ B' × A j) i) := isOpenMap_sigmaMk
        exact (hσ _ hV_open).preimage continuous_subtype_val)
  let eProd : B' × (Σ i, A i) ≃ₜ Σ i, B' × A i :=
    (Homeomorph.prodComm B' (Σ i, A i)).trans
      (Homeomorph.sigmaProdDistrib.trans
        { toEquiv := Equiv.sigmaCongrRight fun _ ↦ (Homeomorph.prodComm _ B').toEquiv
          continuous_toFun := continuous_sigma fun _ ↦
            continuous_sigmaMk.comp (continuous_snd.prodMk continuous_fst)
          continuous_invFun := continuous_sigma fun _ ↦
            continuous_sigmaMk.comp (continuous_snd.prodMk continuous_fst) })
  let h₃ : {p : Σ i, B' × A i // g p.2.1 = f p.1 p.2.2} ≃ₜ
      {p : B' × (Σ i, A i) // g p.1 = f p.2.1 p.2.2} :=
    { toEquiv :=
        { toFun := fun p ↦ ⟨eProd.symm p.1, p.2⟩
          invFun := fun q ↦ ⟨eProd q.1, q.2⟩
          left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨(_, ⟨_, _⟩), _⟩ ↦ rfl }
      continuous_toFun := (eProd.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (eProd.continuous.comp continuous_subtype_val).subtype_mk _ }
  let eA := TopCat.homeoOfIso (TopCat.sigmaIsoSigma A)
  let eProdA : B' × ↥(∐ A) ≃ₜ B' × (Σ i, A i) := Homeomorph.prodCongr (Homeomorph.refl B') eA
  let h₄ : {p : B' × (Σ i, A i) // g p.1 = f p.2.1 p.2.2} ≃ₜ
      {p : B' × ↥(∐ A) // g p.1 = Sigma.desc f p.2} :=
    { toEquiv :=
        { toFun := fun ⟨p, hp⟩ ↦ ⟨eProdA.symm p, by
            have hinv : Sigma.desc f ((TopCat.sigmaIsoSigma A).inv p.2) = f p.2.1 p.2.2 := by
              rw [TopCat.sigmaIsoSigma_inv_apply, ← TopCat.comp_app, colimit.ι_desc]; rfl
            exact hp.trans hinv.symm⟩
          invFun := fun ⟨q, hq⟩ ↦ ⟨eProdA q, by
            have hq' : (TopCat.sigmaIsoSigma A).inv (eA q.2) = q.2 :=
              (TopCat.sigmaIsoSigma A).hom_inv_id_apply q.2
            have hhom : Sigma.desc f q.2 = f ((eA q.2).1) ((eA q.2).2) := by
              conv_lhs => rw [← hq']
              rw [TopCat.sigmaIsoSigma_inv_apply, ← TopCat.comp_app, colimit.ι_desc]; rfl
            exact hq.trans hhom⟩
          left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (eProdA.apply_symm_apply _)
          right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (eProdA.symm_apply_apply _) }
      continuous_toFun := (eProdA.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (eProdA.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact eSigma ≪≫ TopCat.isoOfHomeo (h₁.trans (h₂.trans (h₃.trans h₄))) ≪≫
    (TopCat.pullbackIsoProdSubtype g (Sigma.desc f)).symm

/-- Compatibility of `TopCat.sigmaPullbackIsoPullbackSigma` with the first pullback projection. -/
@[reassoc (attr := simp)]
theorem TopCat.sigmaPullbackIsoPullbackSigma_hom_fst {B B' : TopCat.{u}} {ι : Type u}
    (g : B' ⟶ B) (A : ι → TopCat.{u}) (f : ∀ i, A i ⟶ B) :
    (TopCat.sigmaPullbackIsoPullbackSigma g A f).hom ≫ pullback.fst g (Sigma.desc f) =
      Sigma.desc (fun i ↦ pullback.fst g (f i)) := by
  apply Sigma.hom_ext
  intro i
  ext x
  simp [TopCat.sigmaPullbackIsoPullbackSigma]
  rfl

/-- Compatibility of `TopCat.sigmaPullbackIsoPullbackSigma` with the second pullback projection. -/
@[reassoc (attr := simp)]
theorem TopCat.sigmaPullbackIsoPullbackSigma_hom_snd {B B' : TopCat.{u}} {ι : Type u}
    (g : B' ⟶ B) (A : ι → TopCat.{u}) (f : ∀ i, A i ⟶ B) :
    (TopCat.sigmaPullbackIsoPullbackSigma g A f).hom ≫ pullback.snd g (Sigma.desc f) =
      Sigma.desc (fun i ↦ pullback.snd g (f i) ≫ Sigma.ι A i) := by
  apply Sigma.hom_ext
  intro i
  ext x
  simp [TopCat.sigmaPullbackIsoPullbackSigma]
  rfl

/-- In `TopCat.{u}`, `Sieve.ofArrows A f` is effective epimorphic iff `Sigma.desc f` is an
effective epimorphism. -/
theorem TopCat.ofArrows_effectiveEpimorphic_iff_sigmaDesc
    {X : TopCat.{u}} {ι : Type u} (A : ι → TopCat.{u}) (f : ∀ i, A i ⟶ X) :
    (Sieve.ofArrows A f).EffectiveEpimorphic ↔ EffectiveEpi (Sigma.desc f) := by
  rw [← Presieve.EffectiveEpimorphic, Sieve.effectiveEpimorphic_family]
  refine ⟨fun _ ↦ inferInstance, fun hdesc ↦ ?_⟩
  have hepi : ∀ {Z : TopCat.{u}} (g : Z ⟶ ∐ A),
      Epi (Sigma.desc (fun a ↦ pullback.fst g (Sigma.ι A a))) := fun {Z} g ↦ by
    have heq : Sigma.desc (fun a ↦ pullback.fst g (Sigma.ι A a)) =
        (TopCat.sigmaPullbackIsoPullbackSigma g A (Sigma.ι A)).hom ≫
          pullback.fst g (Sigma.desc (Sigma.ι A)) :=
      (TopCat.sigmaPullbackIsoPullbackSigma_hom_fst g A (Sigma.ι A)).symm
    have hiso_desc : IsIso (Sigma.desc (Sigma.ι A)) := by
      rw [show Sigma.desc (Sigma.ι A) = 𝟙 (∐ A) by ext; simp]; infer_instance
    have _ : IsIso (pullback.fst g (Sigma.desc (Sigma.ι A))) := inferInstance
    rw [heq]; infer_instance
  exact ⟨⟨@effectiveEpiFamilyStructOfEffectiveEpiDesc TopCat.{u} _ X ι A f _ hdesc _ _ hepi⟩⟩

/-- In `TopCat.{u}`, `Sieve.ofArrows A f` is universally effective epimorphic iff `Sigma.desc f`
is a universal effective epimorphism. -/
theorem TopCat.ofArrows_universallyEffectiveEpimorphic_iff_sigmaDesc
    {X : TopCat.{u}} {ι : Type u} (A : ι → TopCat.{u}) (f : ∀ i, A i ⟶ X) :
    PaperLib.CategoryTheory.Sieve.UniversallyEffectiveEpimorphic (Sieve.ofArrows A f) ↔
      UniversalEffectiveEpi (Sigma.desc f) := by
  rw [PaperLib.CategoryTheory.Sieve.universallyEffectiveEpimorphic_iff,
    universalEffectiveEpi_iff_forall_pullback_fst]
  refine forall_congr' fun Z ↦ forall_congr' fun g ↦ ?_
  rw [PaperLib.CategoryTheory.Sieve.pullback_ofArrows,
    TopCat.ofArrows_effectiveEpimorphic_iff_sigmaDesc,
    ← TopCat.sigmaPullbackIsoPullbackSigma_hom_fst g A f]
  exact ⟨fun h ↦ effectiveEpi_of_effectiveEpi_epi_comp _
      (TopCat.sigmaPullbackIsoPullbackSigma g A f).hom,
    fun _ ↦ inferInstance⟩

end SigmaDistributivity

/-! ### 4C. Sieve characterizations and canonical pretopology in `TopCat.{u}` -/

section TopCatCanonicalBasis

namespace TopCat

/-- A sieve `S` on `X : TopCat.{u}` is effective epimorphic iff `S` contains a `Type u`-indexed
family `(f_i : A_i ⟶ X)` whose coproduct map `Sigma.desc f` is a topological quotient map. -/
theorem sieve_effectiveEpimorphic_iff_exists_sigma {X : TopCat.{u}} (S : Sieve X) :
    S.EffectiveEpimorphic ↔
      ∃ (ι : Type u) (A : ι → TopCat.{u}) (f : ∀ i, A i ⟶ X),
        (∀ i, S (f i)) ∧ Topology.IsQuotientMap (Sigma.desc f) := by
  refine ⟨fun hS ↦ ?_, fun ⟨ι, A, f, hfS, hq⟩ ↦ ?_⟩
  · have hiso : IsIso (sieveColimitInclusion S) :=
      (sieveColimit_effectiveEpimorphic_iff S).mp hS
    let e : sieveColimit S ≃ₜ X := TopCat.homeoOfIso (asIso (sieveColimitInclusion S))
    have hsurj : ∀ x : X, ∃ (Y : TopCat.{u}) (f : Y ⟶ X), S f ∧ ∃ y : Y, f y = x := fun x ↦ by
      obtain ⟨Y, f, hf, y, hy⟩ := Subtype.prop ((e.symm x : sieveColimitCarrier S))
      exact ⟨Y, f, hf, y, hy.trans (e.apply_symm_apply x)⟩
    choose Yx fx hfx yx hyx using hsurj
    have hnonopen : ∀ V : {V : Set X // ¬ IsOpen V},
        ∃ (Y : TopCat.{u}) (f : Y ⟶ X), S f ∧ ¬ IsOpen (f ⁻¹' V.1) := fun ⟨V, hV⟩ ↦ by
      have hnot : ¬ IsOpen (sieveColimitInclusion S ⁻¹' V) :=
        fun hpre ↦ hV (e.isQuotientMap.isOpen_preimage.mp hpre)
      rw [sieveColimit_isOpen_iff] at hnot
      push Not at hnot
      obtain ⟨Y, f, hf, hnf⟩ := hnot
      exact ⟨Y, f, hf, hnf⟩
    choose YV fV hfV hnfV using hnonopen
    let ι : Type u := X ⊕ {V : Set X // ¬ IsOpen V}
    let A : ι → TopCat.{u} := fun i ↦ Sum.casesOn i Yx YV
    let f : ∀ i, A i ⟶ X := fun i ↦ Sum.casesOn i fx fV
    refine ⟨ι, A, f, fun i ↦ by cases i with | inl x => exact hfx x | inr V => exact hfV V,
      (isQuotientMap_iff _).mpr ⟨⟨?_⟩, fun x ↦ ?_⟩⟩
    · ext V
      refine ⟨fun hV ↦ hV.preimage (Sigma.desc f).hom.continuous, fun hpre ↦ ?_⟩
      by_contra hnot
      have hi : (f (Sum.inr ⟨V, hnot⟩)) ⁻¹' V =
          (Sigma.ι A (Sum.inr ⟨V, hnot⟩)) ⁻¹' (Sigma.desc f ⁻¹' V) := by
        ext z; simp
      exact hnfV ⟨V, hnot⟩
        (hi ▸ hpre.preimage (Sigma.ι A (Sum.inr ⟨V, hnot⟩)).hom.continuous)
    · refine ⟨Sigma.ι A (Sum.inl x) (yx x), ?_⟩
      change (Sigma.ι A (Sum.inl x) ≫ Sigma.desc f) (yx x) = x
      rw [colimit.ι_desc]
      exact hyx x
  · have hof : (Sieve.ofArrows A f).EffectiveEpimorphic :=
      (TopCat.ofArrows_effectiveEpimorphic_iff_sigmaDesc A f).mpr
        ((TopCat.effectiveEpi_iff_isQuotientMap _).mpr hq)
    refine sieve_effectiveEpimorphic_mono ?_ hof
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact hfS i

/-- A sieve `S` on `X : TopCat.{u}` belongs to `Sheaf.canonicalTopology TopCat.{u} X` iff `S`
contains a `Type u`-indexed family `(f_i : A_i ⟶ X)` whose coproduct map `Sigma.desc f` is a
bi-quotient (universal quotient) map. -/
theorem mem_canonicalTopology_iff_exists_sigma {X : TopCat.{u}} (S : Sieve X) :
    S ∈ Sheaf.canonicalTopology TopCat.{u} X ↔
      ∃ (ι : Type u) (A : ι → TopCat.{u}) (f : ∀ i, A i ⟶ X),
        (∀ i, S (f i)) ∧ IsBiquotientMap (Sigma.desc f) := by
  rw [PaperLib.CategoryTheory.Sheaf.mem_canonicalTopology_iff_universallyEffectiveEpimorphic]
  refine ⟨fun hS ↦ ?_, fun ⟨ι, A, f, hfS, hbi⟩ ↦ ?_⟩
  · have hiso : IsIso (sieveColimitInclusion S) :=
      (sieveColimit_effectiveEpimorphic_iff S).mp hS.effectiveEpimorphic
    let e := TopCat.homeoOfIso (asIso (sieveColimitInclusion S))
    have hsurj : ∀ x : X, ∃ (Y : TopCat.{u}) (f : Y ⟶ X), S f ∧ ∃ y : Y, f y = x := fun x ↦ by
      obtain ⟨Y, f, hf, y, hy⟩ := Subtype.prop ((e.symm x : sieveColimitCarrier S))
      exact ⟨Y, f, hf, y, hy.trans (e.apply_symm_apply x)⟩
    choose Yx fx hfx yx hyx using hsurj
    have hultra : ∀ p : {p : X × Ultrafilter X // ↑p.2 ≤ 𝓝 p.1},
        ∃ (Y : TopCat.{u}) (f : Y ⟶ X) (_ : S f) (y : Y),
          f y = p.1.1 ∧ ∀ W ∈ 𝓝 y, f '' W ∈ p.1.2 := fun ⟨⟨x, 𝒢⟩, h𝒢⟩ ↦ by
      by_cases hx𝒢 : {x}ᶜ ∈ 𝒢
      · let Z : TopCat.{u} := TopCat.of (WithTopology X (TopologicalSpace.filterTestSpace x 𝒢))
        let κ : Z ⟶ X := @ofHom _ X _ X.str
          ⟨WithTopology.ofTopology, continuous_ofTopology_filterTestSpace h𝒢⟩
        have hisoκ : IsIso (sieveColimitInclusion (S.pullback κ)) :=
          (sieveColimit_effectiveEpimorphic_iff (S.pullback κ)).mp (hS κ)
        let x₀ : Z := WithTopology.toTopology (TopologicalSpace.filterTestSpace x 𝒢) x
        have hnotOpenC : ¬ IsOpen (sieveColimitInclusion (S.pullback κ) ⁻¹' ({x₀} : Set Z)) :=
          fun ho ↦ not_isOpen_singleton_withTopology_filterTestSpace hx𝒢
            ((TopCat.homeoOfIso (asIso (sieveColimitInclusion
              (S.pullback κ)))).isQuotientMap.isOpen_preimage.mp ho)
        rw [sieveColimit_isOpen_iff] at hnotOpenC
        push Not at hnotOpenC
        obtain ⟨V, g, hg, hng⟩ := hnotOpenC
        by_contra! hnone
        apply hng
        rw [isOpen_iff_forall_mem_open]
        intro v hv
        have hv_eq : g v = x₀ := hv
        have hv_comp : (g ≫ κ) v = x := by
          simpa [κ, x₀] using congrArg WithTopology.ofTopology hv_eq
        obtain ⟨U, hU_nhds, hU_nmem⟩ := hnone V (g ≫ κ) hg v hv_comp
        obtain ⟨W, hWU, hW_open, hvW⟩ := mem_nhds_iff.mp hU_nhds
        have hWc : ((g ≫ κ) '' W)ᶜ ∈ 𝒢 :=
          𝒢.compl_mem_iff_notMem.mpr fun hmem ↦ hU_nmem (mem_of_superset hmem (image_mono hWU))
        let O : Set Z := {x₀} ∪
          WithTopology.toTopology (TopologicalSpace.filterTestSpace x 𝒢) '' ((g ≫ κ) '' W)ᶜ
        refine ⟨W ∩ g ⁻¹' O, fun w ⟨hwW, hwO⟩ ↦ ?_,
          hW_open.inter ((isOpen_union_singleton_withTopology_filterTestSpace hWc).preimage
            g.hom.continuous), ⟨hvW, by simp [O, hv_eq]⟩⟩
        rcases hwO with hw1 | ⟨u, hu, hup⟩
        · exact hw1
        · have hku : (g ≫ κ) w = u := by
            simpa [κ] using (congrArg WithTopology.ofTopology hup).symm
          exact False.elim (hu (hku ▸ ⟨w, hwW, rfl⟩))
      · refine ⟨Yx x, fx x, hfx x, yx x, hyx x, fun W hW ↦ mem_of_superset
          (by simpa using (𝒢.mem_or_compl_mem {x}).resolve_right hx𝒢)
          (singleton_subset_iff.mpr ⟨yx x, mem_of_mem_nhds hW, hyx x⟩)⟩
    choose Yu fu hfu yu hyu_eq hyu_lift using hultra
    let ι : Type u := X ⊕ {p : X × Ultrafilter X // ↑p.2 ≤ 𝓝 p.1}
    let A : ι → TopCat.{u} := fun i ↦ Sum.casesOn i Yx Yu
    let f : ∀ i, A i ⟶ X := fun i ↦ Sum.casesOn i fx fu
    refine ⟨ι, A, f, fun i ↦ by cases i with | inl x => exact hfx x | inr p => exact hfu p, ?_⟩
    rw [isBiquotientMap_iff_ultrafilter]
    refine ⟨(Sigma.desc f).hom.continuous, fun x 𝒢 h𝒢 ↦ ?_⟩
    let i : ι := Sum.inr ⟨(x, 𝒢), h𝒢⟩
    refine ⟨Sigma.ι A i (yu ⟨(x, 𝒢), h𝒢⟩), ?_, fun U hU ↦ ?_⟩
    · change (Sigma.ι A i ≫ Sigma.desc f) (yu ⟨(x, 𝒢), h𝒢⟩) = x
      rw [colimit.ι_desc]
      exact hyu_eq ⟨(x, 𝒢), h𝒢⟩
    · refine mem_of_superset
        (hyu_lift ⟨(x, 𝒢), h𝒢⟩ _ ((Sigma.ι A i).hom.continuous.continuousAt hU)) ?_
      rintro z ⟨w, hw, rfl⟩
      refine ⟨Sigma.ι A i w, hw, ?_⟩
      change (Sigma.ι A i ≫ Sigma.desc f) w = fu ⟨(x, 𝒢), h𝒢⟩ w
      rw [colimit.ι_desc]
      rfl
  · have hof : PaperLib.CategoryTheory.Sieve.UniversallyEffectiveEpimorphic (Sieve.ofArrows A f) :=
      (TopCat.ofArrows_universallyEffectiveEpimorphic_iff_sigmaDesc A f).mpr
        ((TopCat.universalEffectiveEpi_iff_isBiquotientMap (Sigma.desc f)).mpr hbi)
    refine PaperLib.CategoryTheory.Sieve.UniversallyEffectiveEpimorphic.mono ?_ hof
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact hfS i

/-- `Sieve.ofArrows A f` in `TopCat.{u}` is effective epimorphic iff `Sigma.desc f` is a
topological quotient map. -/
theorem ofArrows_effectiveEpimorphic_iff {X : TopCat.{u}} {ι : Type u}
    (A : ι → TopCat.{u}) (f : ∀ i, A i ⟶ X) :
    (Sieve.ofArrows A f).EffectiveEpimorphic ↔ Topology.IsQuotientMap (Sigma.desc f) :=
  (TopCat.ofArrows_effectiveEpimorphic_iff_sigmaDesc A f).trans
    (TopCat.effectiveEpi_iff_isQuotientMap (Sigma.desc f))

/-- `Sieve.ofArrows A f` in `TopCat.{u}` belongs to `Sheaf.canonicalTopology TopCat.{u} X` iff
`Sigma.desc f` is a bi-quotient map. -/
theorem ofArrows_mem_canonicalTopology_iff {X : TopCat.{u}} {ι : Type u}
    (A : ι → TopCat.{u}) (f : ∀ i, A i ⟶ X) :
    Sieve.ofArrows A f ∈ Sheaf.canonicalTopology TopCat.{u} X ↔
      IsBiquotientMap (Sigma.desc f) := by
  rw [PaperLib.CategoryTheory.Sheaf.mem_canonicalTopology_iff_universallyEffectiveEpimorphic,
    TopCat.ofArrows_universallyEffectiveEpimorphic_iff_sigmaDesc,
    TopCat.universalEffectiveEpi_iff_isBiquotientMap]

/-- A principal sieve `Sieve.generate (Presieve.singleton f)` in `TopCat.{u}` belongs to
`Sheaf.canonicalTopology TopCat.{u} Y` iff `f` is a bi-quotient map. -/
theorem singleton_mem_canonicalTopology_iff {X Y : TopCat.{u}} (f : X ⟶ Y) :
    Sieve.generate (Presieve.singleton f) ∈ Sheaf.canonicalTopology TopCat.{u} Y ↔
      IsBiquotientMap f :=
  (PaperLib.CategoryTheory.Sheaf.singleton_mem_canonicalTopology_iff f).trans
    (TopCat.universalEffectiveEpi_iff_isBiquotientMap f)

/-- The canonical Grothendieck pretopology on `TopCat.{u}` consisting of `Type u`-indexed
families `(f_i : A_i ⟶ X)` whose coproduct map `Sigma.desc f` is a bi-quotient map. -/
def canonicalBasis : Pretopology TopCat.{u} where
  coverings X := {R | ∃ (ι : Type u) (A : ι → TopCat.{u}) (f : ∀ i, A i ⟶ X),
    R = Presieve.ofArrows A f ∧ IsBiquotientMap (Sigma.desc f)}
  has_isos X Y f hf := by
    refine ⟨PUnit.{u + 1}, fun _ ↦ Y, fun _ ↦ f, (Presieve.ofArrows_pUnit (f := f)).symm, ?_⟩
    rw [← TopCat.universalEffectiveEpi_iff_isBiquotientMap,
      ← TopCat.ofArrows_universallyEffectiveEpimorphic_iff_sigmaDesc]
    have htop : Sieve.ofArrows (fun _ : PUnit.{u + 1} ↦ Y) (fun _ ↦ f) = ⊤ := by
      rw [← Sieve.generate_of_singleton_isSplitEpi f, ← Presieve.ofArrows_pUnit.{u} (f := f)]
    exact htop ▸ PaperLib.CategoryTheory.Sieve.UniversallyEffectiveEpimorphic.top X
  pullbacks X Y g R hR := by
    obtain ⟨ι, A, f, rfl, hbi⟩ := hR
    refine ⟨ι, fun i ↦ pullback (f i) g, fun i ↦ pullback.snd (f i) g,
      (Presieve.ofArrows_pullback (f := g) A f).symm, ?_⟩
    have huniv : UniversalEffectiveEpi (Sigma.desc f) :=
      (TopCat.universalEffectiveEpi_iff_isBiquotientMap _).mpr hbi
    have hsieve : PaperLib.CategoryTheory.Sieve.UniversallyEffectiveEpimorphic
        (Sieve.ofArrows A f) :=
      (TopCat.ofArrows_universallyEffectiveEpimorphic_iff_sigmaDesc A f).mpr huniv
    have hpb : PaperLib.CategoryTheory.Sieve.UniversallyEffectiveEpimorphic
        ((Sieve.ofArrows A f).pullback g) :=
      PaperLib.CategoryTheory.Sieve.UniversallyEffectiveEpimorphic.pullback hsieve g
    have hpb_eq : (Sieve.ofArrows A f).pullback g =
        Sieve.ofArrows (fun i ↦ pullback (f i) g) (fun i ↦ pullback.snd (f i) g) := by
      rw [← Sieve.pullbackArrows_comm, ← Presieve.ofArrows_pullback (f := g) A f]
    rw [hpb_eq, TopCat.ofArrows_universallyEffectiveEpimorphic_iff_sigmaDesc,
      TopCat.universalEffectiveEpi_iff_isBiquotientMap] at hpb
    exact hpb
  transitive X S Ti hS hTi := by
    obtain ⟨ι, A, f, rfl, hbi⟩ := hS
    choose κ B g hTi_eq hbi_g using fun i : ι ↦ hTi (f i) (Presieve.ofArrows.mk i)
    have hbind : (Presieve.ofArrows A f).bind Ti =
        Presieve.ofArrows (fun p : Σ i, κ i ↦ B p.1 p.2) (fun p ↦ g p.1 p.2 ≫ f p.1) := by
      funext Z; ext h
      refine ⟨?_, ?_⟩
      · rintro ⟨W, u, v, ⟨i⟩, hu, rfl⟩
        rw [hTi_eq i] at hu
        obtain ⟨j⟩ := hu
        exact Presieve.ofArrows.mk (⟨i, j⟩ : Σ i, κ i)
      · rintro ⟨⟨i, j⟩⟩
        exact Presieve.bind_comp _ (Presieve.ofArrows.mk i)
          (hTi_eq i ▸ Presieve.ofArrows.mk j)
    rw [hbind]
    refine ⟨Σ i, κ i, fun p ↦ B p.1 p.2, fun p ↦ g p.1 p.2 ≫ f p.1, rfl, ?_⟩
    have hf_fam : UniversalEffectiveEpiFamily A f :=
      (PaperLib.CategoryTheory.Presieve.universallyEffectiveEpimorphic_ofArrows_iff A f).mp
        ((TopCat.ofArrows_universallyEffectiveEpimorphic_iff_sigmaDesc A f).mpr
          ((TopCat.universalEffectiveEpi_iff_isBiquotientMap _).mpr hbi))
    have hg_fam : ∀ i, UniversalEffectiveEpiFamily (B i) (g i) := fun i ↦
      (PaperLib.CategoryTheory.Presieve.universallyEffectiveEpimorphic_ofArrows_iff
          (B i) (g i)).mp
        ((TopCat.ofArrows_universallyEffectiveEpimorphic_iff_sigmaDesc (B i) (g i)).mpr
          ((TopCat.universalEffectiveEpi_iff_isBiquotientMap _).mpr (hbi_g i)))
    have hcomp_fam : UniversalEffectiveEpiFamily (fun p : Σ i, κ i ↦ B p.1 p.2)
        (fun p ↦ g p.1 p.2 ≫ f p.1) :=
      instUniversalEffectiveEpiFamilyTransitive f g
    rw [← TopCat.universalEffectiveEpi_iff_isBiquotientMap,
      ← TopCat.ofArrows_universallyEffectiveEpimorphic_iff_sigmaDesc,
      ← PaperLib.CategoryTheory.Presieve.universallyEffectiveEpimorphic_iff,
      PaperLib.CategoryTheory.Presieve.universallyEffectiveEpimorphic_ofArrows_iff]
    exact hcomp_fam

/-- Definitional formula for `TopCat.canonicalBasis`. -/
lemma canonicalBasis_def (X : TopCat.{u}) :
    canonicalBasis X = {R | ∃ (ι : Type u) (A : ι → TopCat.{u}) (f : ∀ i, A i ⟶ X),
      R = Presieve.ofArrows A f ∧ IsBiquotientMap (Sigma.desc f)} :=
  rfl

/-- Membership characterization for `TopCat.canonicalBasis`. -/
@[simp, grind =]
lemma mem_canonicalBasis_iff {X : TopCat.{u}} (R : Presieve X) :
    R ∈ canonicalBasis X ↔ ∃ (ι : Type u) (A : ι → TopCat.{u}) (f : ∀ i, A i ⟶ X),
      R = Presieve.ofArrows A f ∧ IsBiquotientMap (Sigma.desc f) :=
  Iff.rfl

/-- `TopCat.canonicalBasis` generates `Sheaf.canonicalTopology TopCat.{u}`. -/
theorem canonicalBasis_toGrothendieck_eq_canonicalTopology :
    canonicalBasis.toGrothendieck = Sheaf.canonicalTopology TopCat.{u} := by
  ext X S
  rw [Pretopology.mem_toGrothendieck, mem_canonicalTopology_iff_exists_sigma]
  simp_rw [mem_canonicalBasis_iff]
  constructor
  · rintro ⟨R, ⟨ι, A, f, rfl, hbi⟩, hle⟩
    exact ⟨ι, A, f, fun i ↦ hle _ _ ⟨i⟩, hbi⟩
  · rintro ⟨ι, A, f, hf, hbi⟩
    exact ⟨Presieve.ofArrows A f, ⟨ι, A, f, rfl, hbi⟩, Presieve.ofArrows_le_iff.mpr hf⟩

end TopCat

end TopCatCanonicalBasis

/-! ### 5. Weakly terminal sets, open/finite-closed criteria, and concrete `ℝ` witnesses -/

section WeaklyTerminalAndWitnesses

namespace CategoryTheory

/-- A subset `s : Set D` of objects of a category `D` is *weakly terminal* if every object `d : D`
admits at least one morphism `d ⟶ a` to some `a ∈ s`. -/
def IsWeaklyTerminalSet {D : Type*} [Category* D] (s : Set D) : Prop :=
  ∀ d : D, ∃ a ∈ s, Nonempty (d ⟶ a)

/-- Definitional formula for `CategoryTheory.IsWeaklyTerminalSet`. -/
lemma isWeaklyTerminalSet_def {D : Type*} [Category* D] (s : Set D) :
    IsWeaklyTerminalSet s = ∀ d : D, ∃ a ∈ s, Nonempty (d ⟶ a) :=
  rfl

/-- `s : Set D` is weakly terminal iff every object in `D` maps to some object in `s`. -/
@[simp, grind =]
theorem isWeaklyTerminalSet_iff {D : Type*} [Category* D] (s : Set D) :
    IsWeaklyTerminalSet s ↔ ∀ d : D, ∃ a ∈ s, Nonempty (d ⟶ a) :=
  Iff.rfl

end CategoryTheory

namespace TopCat

private lemma colimit_jointly_surjective {D : Type*} [Category* D] {F : D ⥤ TopCat.{u}}
    (c : Cocone F) (hc : IsColimit c) (z : c.pt) :
    ∃ (d : D) (y : F.obj d), c.ι.app d y = z := by
  by_contra! hnone
  let U : Set c.pt := (⋃ d : D, Set.range (c.ι.app d))ᶜ
  have hU_open : IsOpen U := by
    rw [isOpen_iff_of_isColimit c hc]
    intro d
    have hpre : c.ι.app d ⁻¹' U = ∅ := by
      ext y; simp only [mem_preimage, mem_empty_iff_false, iff_false, U, mem_compl_iff, not_not]
      exact mem_iUnion.mpr ⟨d, y, rfl⟩
    exact hpre ▸ isOpen_empty
  have hUc_open : IsOpen Uᶜ := by
    rw [isOpen_iff_of_isColimit c hc]
    intro d
    have hpre : c.ι.app d ⁻¹' Uᶜ = Set.univ := by
      ext y
      simp only [Functor.const_obj_obj, preimage_compl, mem_compl_iff, mem_preimage, mem_univ,
        iff_true, U, not_not, mem_iUnion, mem_range]
      exact ⟨d, y, rfl⟩
    exact hpre ▸ isOpen_univ
  classical
  let P : TopCat.{u} := TopCat.of (ULift.{u} Bool)
  let u₁ : c.pt ⟶ P := TopCat.const (ULift.up true)
  let f₂ : c.pt → P := fun w ↦ if w ∈ U then ULift.up false else ULift.up true
  have hf₂_cont : Continuous f₂ := continuous_def.mpr fun V _ ↦ by
    have hcases : f₂ ⁻¹' V = ∅ ∨ f₂ ⁻¹' V = U ∨ f₂ ⁻¹' V = Uᶜ ∨ f₂ ⁻¹' V = Set.univ := by
      by_cases hf : ULift.up false ∈ V <;> by_cases ht : ULift.up true ∈ V
      · right; right; right; ext w; simp [f₂]; split_ifs <;> simp [hf, ht]
      · right; left; ext w; simp [f₂]; split_ifs with hw <;> simp [hf, ht, hw]
      · right; right; left; ext w; simp [f₂]; split_ifs with hw <;> simp [hf, ht, hw]
      · left; ext w; simp [f₂]; split_ifs <;> simp [hf, ht]
    rcases hcases with h | h | h | h <;> rw [h]
    exacts [isOpen_empty, hU_open, hUc_open, isOpen_univ]
  let u₂ : c.pt ⟶ P := ofHom ⟨f₂, hf₂_cont⟩
  have heq : u₁ = u₂ := hc.hom_ext fun d ↦ by
    ext y
    have hyU : c.ι.app d y ∉ U := fun h ↦ h (mem_iUnion.mpr ⟨d, y, rfl⟩)
    simp [u₁, u₂, f₂, hyU]
  have hzU : z ∈ U := by
    simp only [U, mem_compl_iff, mem_iUnion, mem_range, not_exists]
    exact hnone
  have hval := congrArg (fun k : c.pt ⟶ P ↦ (k z).down) heq
  simp [u₁, u₂, f₂, hzU] at hval

private lemma image_colimitDesc_eq_biUnion {D : Type*} [Category* D] {F : D ⥤ TopCat.{u}}
    (c : Cocone F) (hc : IsColimit c) (s : Cocone F) {𝔄 : Set D}
    (h𝔄 : IsWeaklyTerminalSet 𝔄) (B : Set c.pt) :
    hc.desc s '' B = ⋃ a ∈ 𝔄, s.ι.app a '' (c.ι.app a ⁻¹' B) := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hzB, rfl⟩
    obtain ⟨d, y, rfl⟩ := colimit_jointly_surjective c hc z
    obtain ⟨a, ha𝔄, ⟨u⟩⟩ := h𝔄 d
    refine mem_iUnion₂.mpr ⟨a, ha𝔄, F.map u y, ?_, ?_⟩
    · have hc_w : c.ι.app a (F.map u y) = c.ι.app d y :=
        congrArg (fun k : F.obj d ⟶ c.pt ↦ k y) (c.w u)
      simpa only [mem_preimage, hc_w] using hzB
    · have hs_w : s.ι.app a (F.map u y) = s.ι.app d y :=
        congrArg (fun k : F.obj d ⟶ s.pt ↦ k y) (s.w u)
      rw [hs_w, ← TopCat.comp_app, hc.fac s d]
  · rintro hx
    obtain ⟨a, _, y, hyB, rfl⟩ := mem_iUnion₂.mp hx
    exact ⟨c.ι.app a y, hyB, by rw [← TopCat.comp_app, hc.fac s a]⟩

/-- If `c` is a colimit cocone of `F : D ⥤ TopCat.{u}`, `𝔄 ⊆ D` is weakly terminal, and every
leg `s.ι.app a` (`a ∈ 𝔄`) of a cocone `s` is an open map, then `hc.desc s` is an open map. -/
theorem isOpenMap_of_isColimit_weaklyTerminal {D : Type*} [Category* D] {F : D ⥤ TopCat.{u}}
    (c : Cocone F) (hc : IsColimit c) (s : Cocone F) {𝔄 : Set D}
    (h𝔄 : IsWeaklyTerminalSet 𝔄) (hopen : ∀ a ∈ 𝔄, IsOpenMap (s.ι.app a)) :
    IsOpenMap (hc.desc s) := fun B hB ↦ by
  rw [image_colimitDesc_eq_biUnion c hc s h𝔄 B]
  exact isOpen_biUnion fun a ha ↦ hopen a ha _ (hB.preimage (c.ι.app a).hom.continuous)

/-- If `c` is a colimit cocone of `F : D ⥤ TopCat.{u}`, `𝔄 ⊆ D` is a finite weakly terminal set,
and every leg `s.ι.app a` (`a ∈ 𝔄`) of a cocone `s` is a closed map, then `hc.desc s` is a closed
map. -/
theorem isClosedMap_of_isColimit_finite_weaklyTerminal {D : Type*} [Category* D]
    {F : D ⥤ TopCat.{u}} (c : Cocone F) (hc : IsColimit c) (s : Cocone F) {𝔄 : Set D}
    (h𝔄_fin : 𝔄.Finite) (h𝔄 : IsWeaklyTerminalSet 𝔄)
    (hclosed : ∀ a ∈ 𝔄, IsClosedMap (s.ι.app a)) :
    IsClosedMap (hc.desc s) := fun B hB ↦ by
  rw [image_colimitDesc_eq_biUnion c hc s h𝔄 B]
  exact h𝔄_fin.isClosed_biUnion fun a ha ↦ hclosed a ha _ (hB.preimage (c.ι.app a).hom.continuous)

private lemma isWeaklyTerminalSet_ofArrows {X : TopCat.{u}} {ι : Type*} (A : ι → TopCat.{u})
    (f : ∀ i, A i ⟶ X) :
    IsWeaklyTerminalSet (Set.range fun i : ι ↦
      (⟨Over.mk (f i), Sieve.ofArrows_mk A f i⟩ : (Sieve.ofArrows A f).arrows.category)) := by
  intro d
  obtain ⟨i, h, heq⟩ := Sieve.ofArrows.exists d.property
  exact ⟨⟨Over.mk (f i), Sieve.ofArrows_mk A f i⟩, mem_range_self i,
    ⟨ObjectProperty.homMk (Over.homMk h heq.symm)⟩⟩

private lemma sieveColimitInclusion_bijective {X : TopCat.{u}} {ι : Type*} (A : ι → TopCat.{u})
    (f : ∀ i, A i ⟶ X) (hsurj : ∀ x : X, ∃ i y, f i y = x) :
    Function.Bijective (sieveColimitInclusion (Sieve.ofArrows A f)) := by
  refine ⟨Subtype.val_injective, fun x ↦ ?_⟩
  obtain ⟨i, y, hy⟩ := hsurj x
  exact ⟨⟨x, ⟨A i, f i, Sieve.ofArrows_mk A f i, y, hy⟩⟩, rfl⟩

/-- If `(f_i : A_i ⟶ X)` are jointly surjective open maps in `TopCat.{u}`, then
`Sieve.ofArrows A f` is effective epimorphic. -/
theorem sieve_effectiveEpimorphic_of_isOpenMap {X : TopCat.{u}} {ι : Type*} (A : ι → TopCat.{u})
    (f : ∀ i, A i ⟶ X) (hsurj : ∀ x : X, ∃ i y, f i y = x)
    (hopen : ∀ i, IsOpenMap (f i)) :
    (Sieve.ofArrows A f).EffectiveEpimorphic := by
  let S := Sieve.ofArrows A f
  let hc := sieveColimitIsColimit S
  have hfac : (sieveColimitInclusion S : (sieveColimitCocone S).pt ⟶ S.arrows.cocone.pt) =
      hc.desc S.arrows.cocone :=
    hc.uniq S.arrows.cocone (sieveColimitInclusion S) fun d ↦ by ext y; rfl
  have hdesc_open : IsOpenMap (sieveColimitInclusion S) :=
    hfac ▸ isOpenMap_of_isColimit_weaklyTerminal (sieveColimitCocone S) hc S.arrows.cocone
      (isWeaklyTerminalSet_ofArrows A f) fun a ⟨i, hi⟩ ↦ hi ▸ hopen i
  exact (sieveColimit_effectiveEpimorphic_iff S).mpr
    (isIso_of_bijective_of_isOpenMap _ (sieveColimitInclusion_bijective A f hsurj) hdesc_open)

/-- If `(f_i : A_i ⟶ X)` is a finite jointly surjective family of closed maps in `TopCat.{u}`,
then `Sieve.ofArrows A f` is effective epimorphic. -/
theorem sieve_effectiveEpimorphic_of_finite_isClosedMap {X : TopCat.{u}} {ι : Type*} [Finite ι]
    (A : ι → TopCat.{u}) (f : ∀ i, A i ⟶ X) (hsurj : ∀ x : X, ∃ i y, f i y = x)
    (hclosed : ∀ i, IsClosedMap (f i)) :
    (Sieve.ofArrows A f).EffectiveEpimorphic := by
  let S := Sieve.ofArrows A f
  let hc := sieveColimitIsColimit S
  have hfac : (sieveColimitInclusion S : (sieveColimitCocone S).pt ⟶ S.arrows.cocone.pt) =
      hc.desc S.arrows.cocone :=
    hc.uniq S.arrows.cocone (sieveColimitInclusion S) fun d ↦ by ext y; rfl
  have hdesc_closed : IsClosedMap (sieveColimitInclusion S) :=
    hfac ▸ isClosedMap_of_isColimit_finite_weaklyTerminal (sieveColimitCocone S) hc S.arrows.cocone
      (Set.finite_range _) (isWeaklyTerminalSet_ofArrows A f) fun a ⟨i, hi⟩ ↦ hi ▸ hclosed i
  exact (sieveColimit_effectiveEpimorphic_iff S).mpr
    (isIso_of_bijective_of_isClosedMap _ (sieveColimitInclusion_bijective A f hsurj) hdesc_closed)

end TopCat

/-- Concrete positive collapse witness on `ℝ`: collapsing `Set.Ici 0` yields a bi-quotient
(universal quotient) map `ℝ → ℝ / [0, ∞)`. -/
theorem SubspaceCollapse.isBiquotientMap_collapse_Ici_zero_real :
    IsBiquotientMap (PaperLib.SubspaceCollapse.mk (Set.Ici (0 : ℝ))) := by
  refine SubspaceCollapse.isBiquotientMap_mk_of_isClosed_isCompact_frontier
    isClosed_Ici ?_
  rw [frontier_Ici]
  exact isCompact_singleton

/-- Concrete negative collapse witness on `ℝ`: collapsing `PaperLib.SubspaceCollapse.intRange`
yields a quotient map `ℝ → ℝ / ℤ` that is not a bi-quotient (universal quotient) map. -/
theorem SubspaceCollapse.not_isBiquotientMap_collapse_range_intCast_real :
    ¬ IsBiquotientMap (PaperLib.SubspaceCollapse.mk PaperLib.SubspaceCollapse.intRange) := by
  rw [SubspaceCollapse.isBiquotientMap_mk_iff_isCompact_frontier
    PaperLib.SubspaceCollapse.isClosed_intRange]
  have hint : interior PaperLib.SubspaceCollapse.intRange = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨l, u, ⟨hlx, hxu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (isOpen_interior.mem_nhds hx)
    let δ : ℝ := min ((u - x) / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_le_u : δ ≤ (u - x) / 2 := min_le_left _ _
    have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
    obtain ⟨n₁, hn₁⟩ := PaperLib.SubspaceCollapse.mem_intRange_iff.mp <| interior_subset
      (hlu (show x + δ ∈ Ioo l u from ⟨by linarith, by linarith⟩))
    obtain ⟨n₂, hn₂⟩ := PaperLib.SubspaceCollapse.mem_intRange_iff.mp <| interior_subset
      (hlu (show x + δ / 2 ∈ Ioo l u from ⟨by linarith, by linarith⟩))
    have hlt : n₂ < n₁ := by exact_mod_cast (by linarith [hn₁, hn₂] : (n₂ : ℝ) < n₁)
    have hge1_int : (1 : ℤ) ≤ n₁ - n₂ := by omega
    have hge1 : (1 : ℝ) ≤ (n₁ : ℝ) - n₂ := by exact_mod_cast hge1_int
    linarith [hn₁, hn₂]
  have hfr :
      frontier PaperLib.SubspaceCollapse.intRange = PaperLib.SubspaceCollapse.intRange := by
    rw [frontier, PaperLib.SubspaceCollapse.isClosed_intRange.closure_eq, hint, sdiff_empty]
  rw [hfr]
  intro hcomp
  obtain ⟨M, hM⟩ := hcomp.bddAbove
  obtain ⟨k, hk⟩ := exists_int_gt M
  exact absurd (hM (PaperLib.SubspaceCollapse.mem_intRange_iff.mpr ⟨k, rfl⟩)) (not_le_of_gt hk)

end WeaklyTerminalAndWitnesses
