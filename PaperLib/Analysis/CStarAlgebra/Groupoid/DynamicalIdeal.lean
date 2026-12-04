module

public import PaperLib.Analysis.CStarAlgebra.Groupoid.Restriction
public import PaperLib.Analysis.CStarAlgebra.FullHereditary
public import PaperLib.Topology.ContinuousMap.Ideals.Basic

import Mathlib.Topology.UrysohnsLemma

/-!
# Extension-by-Zero Homomorphisms for Open Invariant Subgroupoids

This module develops extension-by-zero ⋆-homomorphisms from open invariant subgroupoid restrictions
into the ambient convolution, full, and reduced groupoid C⋆-algebras of a locally compact Hausdorff
étale topological groupoid $G = \mathrm{Quiver.Total}\ C$, proved under standard Lean axioms:

* **Object-space zero extensions**: for an open subset $U \subseteq C$,
  `CStarAlgebra.InvRestriction.objHomeomorphSubtype`,
  `CStarAlgebra.InvRestriction.extendZeroCcObjHom`, and the isometric `C₀`-embedding
  `CStarAlgebra.InvRestriction.extendZeroObjHom` whose image is
  `ZeroAtInftyContinuousMap.idealOfSet ℂ U`.
* **Convolution-level zero extension**: for an open invariant subset $U \subseteq C$,
  `CStarAlgebra.GroupoidConvolution.openInvConvHom`, proved injective with range equal to functions
  compactly supported in `Set.range (InvRestriction.inclArrow U)`
  (`CStarAlgebra.GroupoidConvolution.range_openInvConvHom`) and compatible with `diagConvHom`.
* **Full and reduced C⋆-algebra embeddings**: `CStarAlgebra.GroupoidFullCStar.openInvFullHom` and
  the isometric embedding `CStarAlgebra.GroupoidReducedCStar.openInvReducedHom`
  (`CStarAlgebra.GroupoidReducedCStar.isometry_openInvReducedHom`), intertwining `fullToReduced`,
  Renault's coefficient map `jMap`, `conditionalExpectation`, and the diagonal embeddings.

## Main declarations

* `CStarAlgebra.InvRestriction.objHomeomorphSubtype`,
  `CStarAlgebra.InvRestriction.extendZeroCcObjHom`,
  `CStarAlgebra.InvRestriction.extendZeroObjHom`.
* `CStarAlgebra.GroupoidConvolution.openInvConvHom`,
  `CStarAlgebra.GroupoidConvolution.range_openInvConvHom`.
* `CStarAlgebra.GroupoidFullCStar.openInvFullHom`,
  `CStarAlgebra.GroupoidFullCStar.openInvFullHom_diagFullHom`.
* `CStarAlgebra.GroupoidReducedCStar.openInvReducedHom`,
  `CStarAlgebra.GroupoidReducedCStar.isometry_openInvReducedHom`,
  `CStarAlgebra.GroupoidReducedCStar.fullToReduced_openInvFullHom`,
  `CStarAlgebra.GroupoidReducedCStar.jMap_openInvReducedHom_inclArrow`,
  `CStarAlgebra.GroupoidReducedCStar.conditionalExpectation_openInvReducedHom`,
  `CStarAlgebra.GroupoidReducedCStar.openInvReducedHom_diagReducedHom`,
  `CStarAlgebra.GroupoidReducedCStar.discreteBool_openInvReducedHom_witness`.
-/

public section

open CategoryTheory Filter Set Topology
open scoped CompactlySupported ZeroAtInfty ComplexOrder InnerProductSpace

open TauCeti TopologicalGroupoid

namespace CStarAlgebra

/-! ### Open-embedding extension by zero for `C_c` and object-space bridges -/

section ZeroExtensionHelpers

private noncomputable def extendZeroCc {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {ι : X → Y} (hι : IsOpenEmbedding ι) (f : C_c(X, ℂ)) : C_c(Y, ℂ) :=
  let g : Y → ℂ := Function.extend ι (⇑f) 0
  let K : Set Y := ι '' tsupport (f : X → ℂ)
  have hK : IsCompact K := f.hasCompactSupport.image hι.continuous
  have hg_supp : ∀ y ∉ K, g y = 0 := fun y hyK ↦ by
    by_cases hy : y ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hy
      change Function.extend ι (⇑f) 0 (ι x) = 0
      rw [hι.injective.extend_apply]
      exact Function.notMem_support.mp fun hs ↦ hyK ⟨x, subset_tsupport _ hs, rfl⟩
    · exact Function.extend_apply' (⇑f) (0 : Y → ℂ) y hy
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ Set.range ι
    · have hcontOn : ContinuousOn g (Set.range ι) := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine ((map_continuous f).comp hι.toHomeomorph.symm.continuous).congr fun z ↦ ?_
        change f (hι.toHomeomorph.symm z) = Function.extend ι (⇑f) 0 z.1
        have hz : ι (hι.toHomeomorph.symm z) = z.1 :=
          congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply z)
        rw [← hz, hι.injective.extend_apply]
      exact hcontOn.continuousAt (hι.isOpen_range.mem_nhds hy)
    · have hyK : y ∉ K := fun ⟨x, _, hx⟩ ↦ hy ⟨x, hx⟩
      refine (continuousAt_const : ContinuousAt (fun _ : Y ↦ (0 : ℂ)) y).congr
        (Filter.EventuallyEq.symm ?_)
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hyK] with z hz
      exact hg_supp z hz
  ⟨⟨g, hg_cont⟩, hK.of_isClosed_subset isClosed_closure
    (closure_minimal (fun y hy ↦ by by_contra hyK; exact hy (hg_supp y hyK)) hK.isClosed)⟩

private theorem extendZeroCc_apply_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {ι : X → Y} (hι : IsOpenEmbedding ι) (f : C_c(X, ℂ)) (x : X) :
    extendZeroCc hι f (ι x) = f x :=
  hι.injective.extend_apply (⇑f) 0 x

private theorem extendZeroCc_apply_of_notMem {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {ι : X → Y} (hι : IsOpenEmbedding ι) (f : C_c(X, ℂ))
    {y : Y} (hy : y ∉ Set.range ι) :
    extendZeroCc hι f y = 0 :=
  Function.extend_apply' (⇑f) (0 : Y → ℂ) y hy

private theorem tsupport_extendZeroCc_subset_image {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {ι : X → Y} (hι : IsOpenEmbedding ι) (f : C_c(X, ℂ)) :
    tsupport (extendZeroCc hι f : Y → ℂ) ⊆ ι '' tsupport (f : X → ℂ) := by
  have hK : IsCompact (ι '' tsupport (f : X → ℂ)) := f.hasCompactSupport.image hι.continuous
  refine closure_minimal (fun y hy ↦ ?_) hK.isClosed
  by_cases hyr : y ∈ Set.range ι
  · obtain ⟨x, rfl⟩ := hyr
    rw [Function.mem_support, extendZeroCc_apply_image] at hy
    exact ⟨x, subset_tsupport _ hy, rfl⟩
  · exact absurd (extendZeroCc_apply_of_notMem hι f hyr) hy

private noncomputable def restrictCcOfTsupportSubset {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {ι : X → Y} (hι : IsOpenEmbedding ι) (g : C_c(Y, ℂ))
    (hg : tsupport (g : Y → ℂ) ⊆ Set.range ι) : C_c(X, ℂ) :=
  let K₀ : Set X := ι ⁻¹' tsupport (g : Y → ℂ)
  have hK₀_closed : IsClosed K₀ := (isClosed_tsupport g).preimage hι.continuous
  have hK₀_compact : IsCompact K₀ := by
    rw [hι.isInducing.isCompact_iff, Set.image_preimage_eq_of_subset hg]
    exact g.hasCompactSupport
  ⟨⟨fun x ↦ g (ι x), (map_continuous g).comp hι.continuous⟩,
    hK₀_compact.of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx ↦ subset_tsupport _ hx) hK₀_closed)⟩

private theorem extendZeroCc_restrictCcOfTsupportSubset {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {ι : X → Y} (hι : IsOpenEmbedding ι) (g : C_c(Y, ℂ))
    (hg : tsupport (g : Y → ℂ) ⊆ Set.range ι) :
    extendZeroCc hι (restrictCcOfTsupportSubset hι g hg) = g := by
  ext y
  by_cases hy : y ∈ Set.range ι
  · obtain ⟨x, rfl⟩ := hy
    exact extendZeroCc_apply_image hι _ x
  · rw [extendZeroCc_apply_of_notMem hι _ hy]
    exact (Function.notMem_support.mp fun hs ↦ hy (hg (subset_tsupport _ hs))).symm

end ZeroExtensionHelpers

namespace InvRestriction

section ObjBridges

/-- Canonical homeomorphism between `InvRestriction C U` and the topological subspace `U : Set C`.
-/
def objHomeomorphSubtype {C : Type*} [Category C] [TopologicalSpace C] (U : Set C) :
    InvRestriction C U ≃ₜ U where
  toFun x := ⟨x.obj, x.property⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  continuous_toFun := TauCeti.isEmbedding_obj_fullSubcategory.continuous.subtype_mk _
  continuous_invFun :=
    TauCeti.isEmbedding_obj_fullSubcategory.continuous_iff.mpr continuous_subtype_val

@[simp, grind =] theorem coe_objHomeomorphSubtype_apply {C : Type*} [Category C]
    [TopologicalSpace C] (U : Set C) (x : InvRestriction C U) :
    (objHomeomorphSubtype U x : C) = x.obj := by rfl

@[simp, grind =] theorem objHomeomorphSubtype_symm_obj {C : Type*} [Category C]
    [TopologicalSpace C] (U : Set C) (x : U) :
    ((objHomeomorphSubtype U).symm x).obj = x.1 := by rfl

/-- Extension by zero of compactly supported functions
`C_c(InvRestriction C U, ℂ) →⋆ₙₐ[ℂ] C_c(C, ℂ)` for an open subset `U : Set C` in a Hausdorff
object space. -/
noncomputable def extendZeroCcObjHom {C : Type*} [Category C] [TopologicalSpace C] [T2Space C]
    {U : Set C} (hUo : IsOpen U) :
    C_c(InvRestriction C U, ℂ) →⋆ₙₐ[ℂ] C_c(C, ℂ) where
  toFun h := extendZeroCc (isOpenEmbedding_inclObj hUo) h
  map_smul' c h := by
    ext y
    by_cases hy : y ∈ Set.range (inclObj U)
    · obtain ⟨x, rfl⟩ := hy
      change extendZeroCc (isOpenEmbedding_inclObj hUo) (c • h) (inclObj U x) =
        c * extendZeroCc (isOpenEmbedding_inclObj hUo) h (inclObj U x)
      rw [extendZeroCc_apply_image, extendZeroCc_apply_image]
      rfl
    · simp [extendZeroCc_apply_of_notMem _ _ hy]
  map_zero' := by
    ext y
    by_cases hy : y ∈ Set.range (inclObj U)
    · obtain ⟨x, rfl⟩ := hy
      change extendZeroCc (isOpenEmbedding_inclObj hUo) 0 (inclObj U x) = 0
      rw [extendZeroCc_apply_image]
      rfl
    · simp [extendZeroCc_apply_of_notMem _ _ hy]
  map_add' h₁ h₂ := by
    ext y
    by_cases hy : y ∈ Set.range (inclObj U)
    · obtain ⟨x, rfl⟩ := hy
      change extendZeroCc (isOpenEmbedding_inclObj hUo) (h₁ + h₂) (inclObj U x) =
        extendZeroCc (isOpenEmbedding_inclObj hUo) h₁ (inclObj U x) +
          extendZeroCc (isOpenEmbedding_inclObj hUo) h₂ (inclObj U x)
      rw [extendZeroCc_apply_image, extendZeroCc_apply_image, extendZeroCc_apply_image]
      rfl
    · simp [extendZeroCc_apply_of_notMem _ _ hy]
  map_mul' h₁ h₂ := by
    ext y
    by_cases hy : y ∈ Set.range (inclObj U)
    · obtain ⟨x, rfl⟩ := hy
      change extendZeroCc (isOpenEmbedding_inclObj hUo) (h₁ * h₂) (inclObj U x) =
        extendZeroCc (isOpenEmbedding_inclObj hUo) h₁ (inclObj U x) *
          extendZeroCc (isOpenEmbedding_inclObj hUo) h₂ (inclObj U x)
      rw [extendZeroCc_apply_image, extendZeroCc_apply_image, extendZeroCc_apply_image]
      rfl
    · simp [extendZeroCc_apply_of_notMem _ _ hy]
  map_star' h := by
    ext y
    by_cases hy : y ∈ Set.range (inclObj U)
    · obtain ⟨x, rfl⟩ := hy
      change extendZeroCc (isOpenEmbedding_inclObj hUo) (star h) (inclObj U x) =
        star (extendZeroCc (isOpenEmbedding_inclObj hUo) h (inclObj U x))
      rw [extendZeroCc_apply_image, extendZeroCc_apply_image]
      rfl
    · simp [extendZeroCc_apply_of_notMem _ _ hy]

@[simp, grind =] theorem extendZeroCcObjHom_apply_obj {C : Type*} [Category C]
    [TopologicalSpace C] [T2Space C] {U : Set C} (hUo : IsOpen U)
    (h : C_c(InvRestriction C U, ℂ)) (x : InvRestriction C U) :
    extendZeroCcObjHom hUo h x.obj = h x :=
  extendZeroCc_apply_image (isOpenEmbedding_inclObj hUo) h x

theorem extendZeroCcObjHom_apply_of_notMem {C : Type*} [Category C] [TopologicalSpace C]
    [T2Space C] {U : Set C} (hUo : IsOpen U) (h : C_c(InvRestriction C U, ℂ)) {y : C}
    (hy : y ∉ U) :
    extendZeroCcObjHom hUo h y = 0 :=
  extendZeroCc_apply_of_notMem (isOpenEmbedding_inclObj hUo) h fun ⟨x, hx⟩ ↦
    hy (hx ▸ x.property)

/-- Extension by zero of vanishing-at-infinity functions
`C₀(InvRestriction C U, ℂ) →⋆ₙₐ[ℂ] C₀(C, ℂ)` for an open subset `U : Set C`. -/
noncomputable def extendZeroObjHom {C : Type*} [Category C] [TopologicalSpace C] [T2Space C]
    {U : Set C} (hUo : IsOpen U) :
    C₀(InvRestriction C U, ℂ) →⋆ₙₐ[ℂ] C₀(C, ℂ) :=
  (ZeroAtInftyContinuousMap.extendZeroNonUnitalStarAlgHom ℂ ℂ hUo).comp
    (ZeroAtInftyContinuousMap.compNonUnitalStarAlgHom ℂ ℂ
      (objHomeomorphSubtype U).symm.isProperMap.toCocompactMap)

/-- Definitional formula for `InvRestriction.extendZeroObjHom`. -/
theorem extendZeroObjHom_def {C : Type*} [Category C] [TopologicalSpace C] [T2Space C] {U : Set C}
    (hUo : IsOpen U) :
    extendZeroObjHom hUo =
      (ZeroAtInftyContinuousMap.extendZeroNonUnitalStarAlgHom ℂ ℂ hUo).comp
        (ZeroAtInftyContinuousMap.compNonUnitalStarAlgHom ℂ ℂ
          (objHomeomorphSubtype U).symm.isProperMap.toCocompactMap) := by rfl

@[simp, grind =] theorem extendZeroObjHom_apply_obj {C : Type*} [Category C] [TopologicalSpace C]
    [T2Space C] {U : Set C} (hUo : IsOpen U) (h : C₀(InvRestriction C U, ℂ))
    (x : InvRestriction C U) :
    extendZeroObjHom hUo h x.obj = h x := by
  change ZeroAtInftyContinuousMap.extendZero hUo _ (x.obj : C) = h x
  rw [ZeroAtInftyContinuousMap.extendZero_apply_of_mem hUo _ x.property]
  change h ((objHomeomorphSubtype U).symm ⟨x.obj, x.property⟩) = h x
  congr 1

theorem extendZeroObjHom_apply_of_notMem {C : Type*} [Category C] [TopologicalSpace C] [T2Space C]
    {U : Set C} (hUo : IsOpen U) (h : C₀(InvRestriction C U, ℂ)) {y : C} (hy : y ∉ U) :
    extendZeroObjHom hUo h y = 0 :=
  ZeroAtInftyContinuousMap.extendZero_apply_of_notMem hUo _ hy

@[simp] theorem norm_extendZeroObjHom {C : Type*} [Category C] [TopologicalSpace C] [T2Space C]
    {U : Set C} (hUo : IsOpen U) (h : C₀(InvRestriction C U, ℂ)) :
    ‖extendZeroObjHom hUo h‖ = ‖h‖ := by
  change ‖ZeroAtInftyContinuousMap.extendZero hUo
    (h.comp (objHomeomorphSubtype U).symm.isProperMap.toCocompactMap)‖ = ‖h‖
  rw [ZeroAtInftyContinuousMap.norm_extendZero,
    ZeroAtInftyContinuousMap.norm_comp_of_surjective h]
  intro x
  exact ⟨objHomeomorphSubtype U x, (objHomeomorphSubtype U).symm_apply_apply x⟩

/-- `InvRestriction.extendZeroObjHom` is an isometry. -/
theorem isometry_extendZeroObjHom {C : Type*} [Category C] [TopologicalSpace C] [T2Space C]
    {U : Set C} (hUo : IsOpen U) :
    Isometry (extendZeroObjHom hUo) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_extendZeroObjHom hUo)

/-- `InvRestriction.extendZeroObjHom` is injective. -/
theorem extendZeroObjHom_injective {C : Type*} [Category C] [TopologicalSpace C] [T2Space C]
    {U : Set C} (hUo : IsOpen U) :
    Function.Injective (extendZeroObjHom hUo) :=
  (isometry_extendZeroObjHom hUo).injective

/-- Compatibility of `extendZeroObjHom` and `extendZeroCcObjHom` with `toZeroAtInfty`. -/
theorem extendZeroObjHom_toZeroAtInfty {C : Type*} [Category C] [TopologicalSpace C] [T2Space C]
    {U : Set C} (hUo : IsOpen U) (h : C_c(InvRestriction C U, ℂ)) :
    extendZeroObjHom hUo h.toZeroAtInfty = (extendZeroCcObjHom hUo h).toZeroAtInfty := by
  ext y
  by_cases hy : y ∈ U
  · let x : InvRestriction C U := ⟨y, hy⟩
    change extendZeroObjHom hUo h.toZeroAtInfty x.obj = extendZeroCcObjHom hUo h x.obj
    rw [extendZeroObjHom_apply_obj, extendZeroCcObjHom_apply_obj]
    rfl
  · rw [extendZeroObjHom_apply_of_notMem hUo _ hy,
      CompactlySupportedContinuousMap.toZeroAtInfty_apply,
      extendZeroCcObjHom_apply_of_notMem hUo _ hy]

/-- The range of `extendZeroObjHom hUo` equals the closed ideal `idealOfSet ℂ U ⊆ C₀(C, ℂ)` of
functions vanishing outside `U`. -/
theorem range_extendZeroObjHom {C : Type*} [Category C] [TopologicalSpace C] [T2Space C]
    {U : Set C} (hUo : IsOpen U) :
    Set.range (extendZeroObjHom hUo) =
      (ZeroAtInftyContinuousMap.idealOfSet ℂ U : Set C₀(C, ℂ)) := by
  ext g
  simp only [Set.mem_range, SetLike.mem_coe, ZeroAtInftyContinuousMap.mem_idealOfSet,
    Set.mem_compl_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨h, rfl⟩ y hy
    exact extendZeroObjHom_apply_of_notMem hUo h hy
  · intro hg
    have hg_range : g ∈ Set.range (ZeroAtInftyContinuousMap.extendZero (E := ℂ) hUo) := by
      rw [ZeroAtInftyContinuousMap.range_extendZero hUo]
      exact hg
    obtain ⟨gU, rfl⟩ := hg_range
    refine ⟨gU.comp (objHomeomorphSubtype U).isProperMap.toCocompactMap, ?_⟩
    ext y
    by_cases hy : y ∈ U
    · let x : InvRestriction C U := ⟨y, hy⟩
      change extendZeroObjHom hUo _ x.obj = ZeroAtInftyContinuousMap.extendZero hUo gU x.obj
      rw [extendZeroObjHom_apply_obj, ZeroAtInftyContinuousMap.extendZero_apply_of_mem hUo gU hy]
      rfl
    · rw [extendZeroObjHom_apply_of_notMem hUo _ hy,
        ZeroAtInftyContinuousMap.extendZero_apply_of_notMem hUo gU hy]

end ObjBridges

end InvRestriction

/-! ### Extension-by-zero ⋆-homomorphisms on `GroupoidConvolution`, `C*(G)`, and `C*_r(G)` -/

namespace GroupoidConvolution

section OpenInvConv

variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
  [LocallyCompactSpace (Quiver.Total C)]

/-- Extension by zero `GroupoidConvolution (InvRestriction C U) →⋆ₙₐ[ℂ] GroupoidConvolution C`
for an open invariant subset `U : Set C`. -/
noncomputable def openInvConvHom {U : Set C} (hUo : IsOpen U) (hUi : IsInvariant U) :
    let _ := isEtaleGroupoid_fullSubcategory_of_isOpen hUo
    let _ := locallyCompactSpace_total_fullSubcategory_of_isOpen hUo
    GroupoidConvolution (InvRestriction C U) →⋆ₙₐ[ℂ] GroupoidConvolution C := by
  let _ := isEtaleGroupoid_fullSubcategory_of_isOpen hUo
  let _ := locallyCompactSpace_total_fullSubcategory_of_isOpen hUo
  let hEmb := InvRestriction.isOpenEmbedding_inclArrow hUo
  exact
    { toFun := fun f ↦ ofCompactlySupported (extendZeroCc hEmb f.toCompactlySupported)
      map_smul' := fun c f ↦ ext fun γ ↦ by
        by_cases hγ : γ ∈ Set.range (InvRestriction.inclArrow U)
        · obtain ⟨a, rfl⟩ := hγ
          change extendZeroCc hEmb (c • f).toCompactlySupported (InvRestriction.inclArrow U a) =
            c * extendZeroCc hEmb f.toCompactlySupported (InvRestriction.inclArrow U a)
          rw [extendZeroCc_apply_image, extendZeroCc_apply_image]
          rfl
        · change extendZeroCc hEmb (c • f).toCompactlySupported γ =
            c * extendZeroCc hEmb f.toCompactlySupported γ
          rw [extendZeroCc_apply_of_notMem hEmb _ hγ, extendZeroCc_apply_of_notMem hEmb _ hγ,
            mul_zero]
      map_zero' := ext fun γ ↦ by
        by_cases hγ : γ ∈ Set.range (InvRestriction.inclArrow U)
        · obtain ⟨a, rfl⟩ := hγ
          change extendZeroCc hEmb (0 : GroupoidConvolution _).toCompactlySupported
            (InvRestriction.inclArrow U a) = 0
          rw [extendZeroCc_apply_image]
          rfl
        · exact extendZeroCc_apply_of_notMem hEmb _ hγ
      map_add' := fun f g ↦ ext fun γ ↦ by
        by_cases hγ : γ ∈ Set.range (InvRestriction.inclArrow U)
        · obtain ⟨a, rfl⟩ := hγ
          change extendZeroCc hEmb (f + g).toCompactlySupported (InvRestriction.inclArrow U a) =
            extendZeroCc hEmb f.toCompactlySupported (InvRestriction.inclArrow U a) +
              extendZeroCc hEmb g.toCompactlySupported (InvRestriction.inclArrow U a)
          rw [extendZeroCc_apply_image, extendZeroCc_apply_image, extendZeroCc_apply_image]
          rfl
        · change extendZeroCc hEmb (f + g).toCompactlySupported γ =
            extendZeroCc hEmb f.toCompactlySupported γ +
              extendZeroCc hEmb g.toCompactlySupported γ
          rw [extendZeroCc_apply_of_notMem hEmb _ hγ, extendZeroCc_apply_of_notMem hEmb _ hγ,
            extendZeroCc_apply_of_notMem hEmb _ hγ, add_zero]
      map_mul' := fun f g ↦ ext fun γ ↦ by
        by_cases hγ : γ ∈ Set.range (InvRestriction.inclArrow U)
        · obtain ⟨c, rfl⟩ := hγ
          change extendZeroCc hEmb (f * g).toCompactlySupported (InvRestriction.inclArrow U c) =
            (ofCompactlySupported (extendZeroCc hEmb f.toCompactlySupported) *
              ofCompactlySupported (extendZeroCc hEmb g.toCompactlySupported))
              (InvRestriction.inclArrow U c)
          rw [extendZeroCc_apply_image, toCompactlySupported_apply, mul_apply, mul_apply]
          let eqv : {a : Quiver.Total (InvRestriction C U) // a.right = c.right} ≃
              {α : Quiver.Total C // α.right = (InvRestriction.inclArrow U c).right} :=
            { toFun := fun a ↦ ⟨InvRestriction.inclArrow U a.1, congrArg (·.obj) a.2⟩
              invFun := fun α ↦
                have hαr : α.1.right ∈ U := α.2.symm ▸ c.right.property
                have hαl : α.1.left ∈ U := (hUi.left_mem_iff α.1).mpr hαr
                ⟨⟨⟨α.1.left, hαl⟩, ⟨α.1.right, hαr⟩, ObjectProperty.homMk α.1.hom⟩,
                  ObjectProperty.FullSubcategory.ext α.2⟩
              left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩, _⟩, _⟩ ↦ Subtype.ext rfl
              right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ Subtype.ext rfl }
          rw [← finsum_comp_equiv eqv]
          refine finsum_congr fun a ↦ ?_
          change f a.1 * g (c.comp ⟨a.1.right, a.1.left, inv a.1.hom⟩ a.2.symm) =
            extendZeroCc hEmb f.toCompactlySupported (InvRestriction.inclArrow U a.1) *
              extendZeroCc hEmb g.toCompactlySupported
                ((InvRestriction.inclArrow U c).comp
                  ⟨(InvRestriction.inclArrow U a.1).right, (InvRestriction.inclArrow U a.1).left,
                    inv (InvRestriction.inclArrow U a.1).hom⟩ _)
          rw [extendZeroCc_apply_image]
          congr 1
          have hcomp :
              (InvRestriction.inclArrow U c).comp
                ⟨(InvRestriction.inclArrow U a.1).right, (InvRestriction.inclArrow U a.1).left,
                  inv (InvRestriction.inclArrow U a.1).hom⟩ (congrArg (·.obj) a.2.symm) =
                InvRestriction.inclArrow U
                  (c.comp ⟨a.1.right, a.1.left, inv a.1.hom⟩ a.2.symm) := by
            rw [InvRestriction.inclArrow_comp]
            exact Quiver.Total.comp_congr rfl (InvRestriction.inclArrow_inv U a.1).symm _ _
          rw [hcomp, extendZeroCc_apply_image]
          rfl
        · change extendZeroCc hEmb (f * g).toCompactlySupported γ =
            (ofCompactlySupported (extendZeroCc hEmb f.toCompactlySupported) *
              ofCompactlySupported (extendZeroCc hEmb g.toCompactlySupported)) γ
          rw [extendZeroCc_apply_of_notMem hEmb _ hγ, mul_apply]
          symm
          refine finsum_eq_zero_of_forall_eq_zero fun α ↦ ?_
          have hα : α.1 ∉ Set.range (InvRestriction.inclArrow U) := by
            rw [InvRestriction.range_inclArrow_eq_preimage_right hUi] at hγ ⊢
            simp only [Set.mem_preimage] at hγ ⊢
            exact fun hmem ↦ hγ (α.2 ▸ hmem)
          change extendZeroCc hEmb f.toCompactlySupported α.1 * _ = 0
          rw [extendZeroCc_apply_of_notMem hEmb _ hα, zero_mul]
      map_star' := fun f ↦ ext fun γ ↦ by
        by_cases hγ : γ ∈ Set.range (InvRestriction.inclArrow U)
        · obtain ⟨a, rfl⟩ := hγ
          change extendZeroCc hEmb (star f).toCompactlySupported (InvRestriction.inclArrow U a) =
            (star (ofCompactlySupported (extendZeroCc hEmb f.toCompactlySupported)))
              (InvRestriction.inclArrow U a)
          rw [extendZeroCc_apply_image, star_apply, toCompactlySupported_apply, star_apply,
            ← InvRestriction.inclArrow_inv U a]
          change star (f ⟨a.right, a.left, inv a.hom⟩) =
            star (extendZeroCc hEmb f.toCompactlySupported
              (InvRestriction.inclArrow U ⟨a.right, a.left, inv a.hom⟩))
          rw [extendZeroCc_apply_image]
          rfl
        · change extendZeroCc hEmb (star f).toCompactlySupported γ =
            (star (ofCompactlySupported (extendZeroCc hEmb f.toCompactlySupported))) γ
          rw [extendZeroCc_apply_of_notMem hEmb _ hγ, star_apply]
          have hγinv : (⟨γ.right, γ.left, inv γ.hom⟩ : Quiver.Total C) ∉
              Set.range (InvRestriction.inclArrow U) := by
            rw [InvRestriction.range_inclArrow_eq_preimage_left hUi] at hγ
            rw [InvRestriction.range_inclArrow_eq_preimage_right hUi]
            exact hγ
          change 0 = star (extendZeroCc hEmb f.toCompactlySupported ⟨γ.right, γ.left, inv γ.hom⟩)
          rw [extendZeroCc_apply_of_notMem hEmb _ hγinv, star_zero] }

@[simp, grind =] theorem openInvConvHom_apply_inclArrow {U : Set C} (hUo : IsOpen U)
    (hUi : IsInvariant U) (f : GroupoidConvolution (InvRestriction C U))
    (a : Quiver.Total (InvRestriction C U)) :
    openInvConvHom hUo hUi f (InvRestriction.inclArrow U a) = f a :=
  extendZeroCc_apply_image (InvRestriction.isOpenEmbedding_inclArrow hUo) f.toCompactlySupported a

theorem openInvConvHom_apply_of_notMem_range {U : Set C} (hUo : IsOpen U) (hUi : IsInvariant U)
    (f : GroupoidConvolution (InvRestriction C U)) {γ : Quiver.Total C}
    (hγ : γ ∉ Set.range (InvRestriction.inclArrow U)) :
    openInvConvHom hUo hUi f γ = 0 :=
  extendZeroCc_apply_of_notMem (InvRestriction.isOpenEmbedding_inclArrow hUo)
    f.toCompactlySupported hγ

@[simp] theorem openInvConvHom_apply_of_left_notMem {U : Set C} (hUo : IsOpen U)
    (hUi : IsInvariant U) (f : GroupoidConvolution (InvRestriction C U)) {γ : Quiver.Total C}
    (hγ : γ.left ∉ U) :
    openInvConvHom hUo hUi f γ = 0 := by
  refine openInvConvHom_apply_of_notMem_range hUo hUi f ?_
  rw [InvRestriction.range_inclArrow_eq_preimage_left hUi]
  exact hγ

theorem openInvConvHom_apply_of_right_notMem {U : Set C} (hUo : IsOpen U) (hUi : IsInvariant U)
    (f : GroupoidConvolution (InvRestriction C U)) {γ : Quiver.Total C} (hγ : γ.right ∉ U) :
    openInvConvHom hUo hUi f γ = 0 :=
  openInvConvHom_apply_of_left_notMem hUo hUi f fun hl ↦ hγ ((hUi.left_mem_iff γ).mp hl)

/-- `openInvConvHom` is injective. -/
theorem openInvConvHom_injective {U : Set C} (hUo : IsOpen U) (hUi : IsInvariant U) :
    Function.Injective (openInvConvHom hUo hUi) := by
  intro f g hfg
  ext a
  have h := DFunLike.congr_fun hfg (InvRestriction.inclArrow U a)
  simpa only [openInvConvHom_apply_inclArrow] using h

/-- The topological support of `openInvConvHom hUo hUi f` is contained in `G|_U`. -/
theorem tsupport_openInvConvHom_subset {U : Set C} (hUo : IsOpen U) (hUi : IsInvariant U)
    (f : GroupoidConvolution (InvRestriction C U)) :
    tsupport (openInvConvHom hUo hUi f : Quiver.Total C → ℂ) ⊆
      Set.range (InvRestriction.inclArrow U) :=
  (tsupport_extendZeroCc_subset_image (InvRestriction.isOpenEmbedding_inclArrow hUo)
    f.toCompactlySupported).trans (Set.image_subset_range _ _)

/-- Exact range characterization of `openInvConvHom`: a compactly supported continuous function on
`G` lies in `Set.range (openInvConvHom hUo hUi)` if and only if its topological support is
contained in `Set.range (InvRestriction.inclArrow U)`. -/
theorem range_openInvConvHom {U : Set C} (hUo : IsOpen U) (hUi : IsInvariant U) :
    Set.range (openInvConvHom hUo hUi) =
      {f : GroupoidConvolution C |
        tsupport (f : Quiver.Total C → ℂ) ⊆ Set.range (InvRestriction.inclArrow U)} := by
  ext g
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨f, rfl⟩
    exact tsupport_openInvConvHom_subset hUo hUi f
  · intro hg
    let hEmb := InvRestriction.isOpenEmbedding_inclArrow hUo
    refine ⟨ofCompactlySupported (restrictCcOfTsupportSubset hEmb g.toCompactlySupported hg), ?_⟩
    ext γ
    have h := DFunLike.congr_fun
      (extendZeroCc_restrictCcOfTsupportSubset hEmb g.toCompactlySupported hg) γ
    exact h

/-- Compatibility of `openInvConvHom` with the diagonal convolution embeddings `diagConvHom`. -/
theorem openInvConvHom_diagConvHom {U : Set C} (hUo : IsOpen U) (hUi : IsInvariant U)
    {_ : IsEtaleGroupoid (InvRestriction C U)}
    {_ : LocallyCompactSpace (Quiver.Total (InvRestriction C U))}
    {_ : T2Space C} (h : C_c(InvRestriction C U, ℂ)) :
    openInvConvHom hUo hUi (diagConvHom (InvRestriction C U) h) =
      diagConvHom C (InvRestriction.extendZeroCcObjHom hUo h) := by
  let _ := isEtaleGroupoid_fullSubcategory_of_isOpen hUo
  let _ := locallyCompactSpace_total_fullSubcategory_of_isOpen hUo
  let _ := t2Space_of_isTopologicalGroupoid (C := C)
  ext γ
  by_cases hγ : γ ∈ Set.range (InvRestriction.inclArrow U)
  · obtain ⟨a, rfl⟩ := hγ
    rw [openInvConvHom_apply_inclArrow]
    by_cases ha : a ∈ unitSet (InvRestriction C U)
    · rw [unitSet_def] at ha
      obtain ⟨x, rfl⟩ := ha
      rw [diagConvHom_apply_unit, InvRestriction.inclArrow_unit, diagConvHom_apply_unit,
        InvRestriction.extendZeroCcObjHom_apply_obj]
    · have hγu : InvRestriction.inclArrow U a ∉ unitSet C := by
        intro hmem
        rw [unitSet_def] at hmem
        obtain ⟨y, hy⟩ := hmem
        apply ha
        rw [unitSet_def]
        refine ⟨⟨y, by
          have hl : (InvRestriction.inclArrow U a).left = y := by rw [← hy]
          exact hl ▸ a.left.property⟩, ?_⟩
        apply InvRestriction.inclArrow_injective U
        exact hy
      rw [diagConvHom_apply_of_notMem_unitSet _ ha, diagConvHom_apply_of_notMem_unitSet _ hγu]
  · rw [openInvConvHom_apply_of_notMem_range hUo hUi _ hγ]
    by_cases hγu : γ ∈ unitSet C
    · rw [unitSet_def] at hγu
      obtain ⟨y, rfl⟩ := hγu
      have hyU : y ∉ U := by
        intro hyU
        exact hγ ⟨⟨⟨y, hyU⟩, ⟨y, hyU⟩, 𝟙 _⟩, rfl⟩
      rw [diagConvHom_apply_unit, InvRestriction.extendZeroCcObjHom_apply_of_notMem hUo h hyU]
    · rw [diagConvHom_apply_of_notMem_unitSet _ hγu]

end OpenInvConv

end GroupoidConvolution

namespace GroupoidFullCStar

section OpenInvFull

variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
  [LocallyCompactSpace (Quiver.Total C)]

/-- Canonical ⋆-homomorphism `OpenInvFullCStar hUo →⋆ₙₐ[ℂ] GroupoidFullCStar C` lifted from
`openInvConvHom hUo hUi`. -/
noncomputable def openInvFullHom {U : Set C} (hUo : IsOpen U) (hUi : IsInvariant U) :
    OpenInvFullCStar hUo →⋆ₙₐ[ℂ] GroupoidFullCStar C :=
  let _ := isEtaleGroupoid_fullSubcategory_of_isOpen hUo
  let _ := locallyCompactSpace_total_fullSubcategory_of_isOpen hUo
  fullCStarLiftEquiv.symm ((toFullCStar C).comp (GroupoidConvolution.openInvConvHom hUo hUi))

/-- Definitional formula for `GroupoidFullCStar.openInvFullHom`. -/
theorem openInvFullHom_def {U : Set C} (hUo : IsOpen U) (hUi : IsInvariant U) :
    openInvFullHom hUo hUi =
      let _ := isEtaleGroupoid_fullSubcategory_of_isOpen hUo
      let _ := locallyCompactSpace_total_fullSubcategory_of_isOpen hUo
      fullCStarLiftEquiv.symm
        ((toFullCStar C).comp (GroupoidConvolution.openInvConvHom hUo hUi)) := by rfl

@[simp, grind =] theorem openInvFullHom_toFullCStar {U : Set C} (hUo : IsOpen U)
    (hUi : IsInvariant U)
    {_ : IsEtaleGroupoid (InvRestriction C U)}
    {_ : LocallyCompactSpace (Quiver.Total (InvRestriction C U))}
    (f : GroupoidConvolution (InvRestriction C U)) :
    openInvFullHom hUo hUi (toFullCStar (InvRestriction C U) f) =
      toFullCStar C (GroupoidConvolution.openInvConvHom hUo hUi f) := by
  let _ := isEtaleGroupoid_fullSubcategory_of_isOpen hUo
  let _ := locallyCompactSpace_total_fullSubcategory_of_isOpen hUo
  exact fullCStarLiftEquiv_symm_apply
    ((toFullCStar C).comp (GroupoidConvolution.openInvConvHom hUo hUi)) f

/-- Compatibility of `openInvFullHom` with `diagFullHom` and `InvRestriction.extendZeroObjHom`. -/
theorem openInvFullHom_diagFullHom {U : Set C} (hUo : IsOpen U) (hUi : IsInvariant U)
    {_ : IsEtaleGroupoid (InvRestriction C U)}
    {_ : LocallyCompactSpace (Quiver.Total (InvRestriction C U))}
    {_ : T2Space C} (h : C₀(InvRestriction C U, ℂ)) :
    openInvFullHom hUo hUi (diagFullHom (InvRestriction C U) h) =
      diagFullHom C (InvRestriction.extendZeroObjHom hUo h) := by
  let _ := isEtaleGroupoid_fullSubcategory_of_isOpen hUo
  let _ := locallyCompactSpace_total_fullSubcategory_of_isOpen hUo
  let _ := t2Space_of_isTopologicalGroupoid (C := C)
  have := t2Space_of_isTopologicalGroupoid (C := InvRestriction C U)
  have := locallyCompactSpace_of_isEtaleGroupoid (C := InvRestriction C U)
  have hc1 : Continuous fun x : C₀(InvRestriction C U, ℂ) ↦
      openInvFullHom hUo hUi (diagFullHom (InvRestriction C U) x) :=
    (StarAlgebra.continuous_starHom (openInvFullHom hUo hUi)).comp continuous_diagFullHom
  have hc2 : Continuous fun x : C₀(InvRestriction C U, ℂ) ↦
      diagFullHom C (InvRestriction.extendZeroObjHom hUo x) :=
    continuous_diagFullHom.comp (InvRestriction.isometry_extendZeroObjHom hUo).continuous
  refine (CompactlySupportedContinuousMap.denseRange_toZeroAtInfty
      (X := InvRestriction C U) (E := ℂ)).induction_on h (isClosed_eq hc1 hc2) fun g ↦ ?_
  change openInvFullHom hUo hUi (diagFullHom (InvRestriction C U) g.toZeroAtInfty) =
    diagFullHom C (InvRestriction.extendZeroObjHom hUo g.toZeroAtInfty)
  rw [diagFullHom_toZeroAtInfty, openInvFullHom_toFullCStar,
    GroupoidConvolution.openInvConvHom_diagConvHom hUo hUi g,
    InvRestriction.extendZeroObjHom_toZeroAtInfty hUo g, diagFullHom_toZeroAtInfty]

end OpenInvFull

end GroupoidFullCStar

namespace GroupoidReducedCStar

section OpenInvReduced

variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
  [LocallyCompactSpace (Quiver.Total C)]

private def openInvFiberEquiv {U : Set C} (hUi : IsInvariant U) (x : InvRestriction C U) :
    SourceFiber (InvRestriction C U) x ≃ SourceFiber C x.obj where
  toFun α := ⟨InvRestriction.inclArrow U α.1, congrArg (·.obj) α.2⟩
  invFun β :=
    have hβl : β.1.left ∈ U := β.2.symm ▸ x.property
    have hβr : β.1.right ∈ U := hUi β.1 hβl
    ⟨⟨⟨β.1.left, hβl⟩, ⟨β.1.right, hβr⟩, ObjectProperty.homMk β.1.hom⟩,
      ObjectProperty.FullSubcategory.ext β.2⟩
  left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩, _⟩, _⟩ ↦ Subtype.ext rfl
  right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ Subtype.ext rfl

private noncomputable def openInvFiberL2Equiv {U : Set C} (hUi : IsInvariant U)
    (x : InvRestriction C U) :
    SourceFiberL2 (InvRestriction C U) x ≃ₗᵢ[ℂ] SourceFiberL2 C x.obj where
  toFun ξ := ⟨fun β ↦ ξ ((openInvFiberEquiv hUi x).symm β), by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    exact memℓp_gen ((lp.memℓp ξ).summable h2 |>.comp_injective
      (openInvFiberEquiv hUi x).symm.injective)⟩
  invFun η := ⟨fun α ↦ η (openInvFiberEquiv hUi x α), by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    exact memℓp_gen ((lp.memℓp η).summable h2 |>.comp_injective
      (openInvFiberEquiv hUi x).injective)⟩
  left_inv ξ := by ext α; simp
  right_inv η := by ext β; simp
  map_add' _ _ := by ext β; rfl
  map_smul' _ _ := by ext β; rfl
  norm_map' ξ := by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    let η : SourceFiberL2 C x.obj :=
      ⟨fun β ↦ ξ ((openInvFiberEquiv hUi x).symm β),
        memℓp_gen ((lp.memℓp ξ).summable h2 |>.comp_injective
          (openInvFiberEquiv hUi x).symm.injective)⟩
    change ‖η‖ = ‖ξ‖
    rw [lp.norm_eq_tsum_rpow h2 η, lp.norm_eq_tsum_rpow h2 ξ]
    congr 1
    exact Equiv.tsum_eq (openInvFiberEquiv hUi x).symm
      (fun α ↦ ‖ξ α‖ ^ (2 : ENNReal).toReal)

private theorem norm_leftRegularRep_openInvConvHom_obj {U : Set C} (hUo : IsOpen U)
    (hUi : IsInvariant U) (x : InvRestriction C U)
    (f : GroupoidConvolution (InvRestriction C U)) :
    let _ := isEtaleGroupoid_fullSubcategory_of_isOpen hUo
    let _ := locallyCompactSpace_total_fullSubcategory_of_isOpen hUo
    ‖leftRegularRep x.obj (GroupoidConvolution.openInvConvHom hUo hUi f)‖ =
      ‖leftRegularRep x f‖ := by
  let _ := isEtaleGroupoid_fullSubcategory_of_isOpen hUo
  let _ := locallyCompactSpace_total_fullSubcategory_of_isOpen hUo
  let V := openInvFiberL2Equiv hUi x
  have hconj : leftRegularRep x.obj (GroupoidConvolution.openInvConvHom hUo hUi f) =
      V.conjStarAlgEquiv (leftRegularRep x f) := by
    refine clm_ext_basisVec fun β ↦ ?_
    obtain ⟨α, rfl⟩ := (openInvFiberEquiv hUi x).surjective β
    have hVα : V (basisVec α) = basisVec (openInvFiberEquiv hUi x α) := by
      ext γ
      obtain ⟨δ, rfl⟩ := (openInvFiberEquiv hUi x).surjective γ
      change basisVec α ((openInvFiberEquiv hUi x).symm (openInvFiberEquiv hUi x δ)) =
        basisVec (openInvFiberEquiv hUi x α) (openInvFiberEquiv hUi x δ)
      rw [(openInvFiberEquiv hUi x).symm_apply_apply, basisVec_apply, basisVec_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (congrArg (openInvFiberEquiv hUi x) h1) h2
      · exact absurd ((openInvFiberEquiv hUi x).injective h2) h1
      · rfl
    have hinter : V (leftRegularRep x f (basisVec α)) =
        leftRegularRep x.obj (GroupoidConvolution.openInvConvHom hUo hUi f)
          (basisVec (openInvFiberEquiv hUi x α)) := by
      ext γ
      obtain ⟨δ, rfl⟩ := (openInvFiberEquiv hUi x).surjective γ
      change leftRegularRep x f (basisVec α)
          ((openInvFiberEquiv hUi x).symm (openInvFiberEquiv hUi x δ)) =
        leftRegularRep x.obj (GroupoidConvolution.openInvConvHom hUo hUi f)
          (basisVec (openInvFiberEquiv hUi x α)) (openInvFiberEquiv hUi x δ)
      rw [(openInvFiberEquiv hUi x).symm_apply_apply, leftRegularRep_basisVec_apply,
        leftRegularRep_basisVec_apply]
      have hcomp :
          (⟨(openInvFiberEquiv hUi x α).1.right, (openInvFiberEquiv hUi x α).1.left,
              inv (openInvFiberEquiv hUi x α).1.hom⟩ : Quiver.Total C).comp
            (openInvFiberEquiv hUi x δ).1 (by
              dsimp only [openInvFiberEquiv]
              exact congrArg (·.obj) (α.2.trans δ.2.symm)) =
          InvRestriction.inclArrow U
            ((⟨α.1.right, α.1.left, inv α.1.hom⟩ : Quiver.Total (InvRestriction C U)).comp
              δ.1 (α.2.trans δ.2.symm)) := by
        dsimp only [openInvFiberEquiv]
        rw [InvRestriction.inclArrow_comp]
        exact Quiver.Total.comp_congr (InvRestriction.inclArrow_inv U α.1).symm rfl _ _
      rw [hcomp, GroupoidConvolution.openInvConvHom_apply_inclArrow]
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    change leftRegularRep x.obj (GroupoidConvolution.openInvConvHom hUo hUi f)
        (basisVec (openInvFiberEquiv hUi x α)) =
      V (leftRegularRep x f (V.symm (basisVec (openInvFiberEquiv hUi x α))))
    rw [← hVα, V.symm_apply_apply, hVα, hinter]
  rw [hconj]
  simpa [dist_zero_right] using
    (StarAlgEquiv.isometry V.conjStarAlgEquiv).dist_eq (leftRegularRep x f) 0

private theorem leftRegularRep_openInvConvHom_of_notMem {U : Set C} (hUo : IsOpen U)
    (hUi : IsInvariant U) {y : C} (hy : y ∉ U)
    (f : GroupoidConvolution (InvRestriction C U)) :
    leftRegularRep y (GroupoidConvolution.openInvConvHom hUo hUi f) = 0 := by
  refine clm_ext_basisVec fun γ ↦ ?_
  ext α
  rw [zero_apply, lp.coeFn_zero, Pi.zero_apply, leftRegularRep_basisVec_apply]
  refine GroupoidConvolution.openInvConvHom_apply_of_left_notMem hUo hUi f ?_
  rw [Quiver.Total.comp_left]
  exact fun hr ↦ hy (γ.2 ▸ (hUi.left_mem_iff γ.1).mpr hr)

private theorem reducedSeminorm_openInvConvHom {U : Set C} (hUo : IsOpen U) (hUi : IsInvariant U)
    (f : GroupoidConvolution (InvRestriction C U)) :
    let _ := isEtaleGroupoid_fullSubcategory_of_isOpen hUo
    let _ := locallyCompactSpace_total_fullSubcategory_of_isOpen hUo
    reducedSeminorm C (GroupoidConvolution.openInvConvHom hUo hUi f) =
      reducedSeminorm (InvRestriction C U) f := by
  let _ := isEtaleGroupoid_fullSubcategory_of_isOpen hUo
  let _ := locallyCompactSpace_total_fullSubcategory_of_isOpen hUo
  refine le_antisymm ?_ ?_
  · rw [reducedSeminorm_apply]
    refine Real.iSup_le (fun y ↦ ?_) (apply_nonneg (reducedSeminorm (InvRestriction C U)) f)
    by_cases hy : y ∈ U
    · let x : InvRestriction C U := ⟨y, hy⟩
      change ‖leftRegularRep x.obj (GroupoidConvolution.openInvConvHom hUo hUi f)‖ ≤ _
      rw [norm_leftRegularRep_openInvConvHom_obj hUo hUi x f]
      exact norm_leftRegularRep_le_reducedSeminorm x f
    · rw [leftRegularRep_openInvConvHom_of_notMem hUo hUi hy f, norm_zero]
      exact apply_nonneg (reducedSeminorm (InvRestriction C U)) f
  · rw [reducedSeminorm_apply]
    refine Real.iSup_le (fun x ↦ ?_)
      (apply_nonneg (reducedSeminorm C) (GroupoidConvolution.openInvConvHom hUo hUi f))
    rw [← norm_leftRegularRep_openInvConvHom_obj hUo hUi x f]
    exact norm_leftRegularRep_le_reducedSeminorm x.obj
      (GroupoidConvolution.openInvConvHom hUo hUi f)

/-- Canonical isometric ⋆-homomorphism `OpenInvReducedCStar hUo →⋆ₙₐ[ℂ] GroupoidReducedCStar C`
lifted from `openInvConvHom hUo hUi`. -/
noncomputable def openInvReducedHom {U : Set C} (hUo : IsOpen U) (hUi : IsInvariant U) :
    OpenInvReducedCStar hUo →⋆ₙₐ[ℂ] GroupoidReducedCStar C :=
  let _ := isEtaleGroupoid_fullSubcategory_of_isOpen hUo
  let _ := locallyCompactSpace_total_fullSubcategory_of_isOpen hUo
  (reducedSeminorm (InvRestriction C U)).liftNonUnital
    ((toReducedCStar C).comp (GroupoidConvolution.openInvConvHom hUo hUi))
    fun f ↦ by
      change ‖toReducedCStar C (GroupoidConvolution.openInvConvHom hUo hUi f)‖ ≤
        reducedSeminorm (InvRestriction C U) f
      rw [norm_toReducedCStar, reducedSeminorm_openInvConvHom hUo hUi f]

/-- Definitional formula for `GroupoidReducedCStar.openInvReducedHom`. -/
theorem openInvReducedHom_def {U : Set C} (hUo : IsOpen U) (hUi : IsInvariant U) :
    openInvReducedHom hUo hUi =
      let _ := isEtaleGroupoid_fullSubcategory_of_isOpen hUo
      let _ := locallyCompactSpace_total_fullSubcategory_of_isOpen hUo
      (reducedSeminorm (InvRestriction C U)).liftNonUnital
        ((toReducedCStar C).comp (GroupoidConvolution.openInvConvHom hUo hUi))
        (fun f ↦ by
          change ‖toReducedCStar C (GroupoidConvolution.openInvConvHom hUo hUi f)‖ ≤
            reducedSeminorm (InvRestriction C U) f
          rw [norm_toReducedCStar, reducedSeminorm_openInvConvHom hUo hUi f]) := by rfl

@[simp, grind =] theorem openInvReducedHom_toReducedCStar {U : Set C} (hUo : IsOpen U)
    (hUi : IsInvariant U)
    {_ : IsEtaleGroupoid (InvRestriction C U)}
    {_ : LocallyCompactSpace (Quiver.Total (InvRestriction C U))}
    (f : GroupoidConvolution (InvRestriction C U)) :
    openInvReducedHom hUo hUi (toReducedCStar (InvRestriction C U) f) =
      toReducedCStar C (GroupoidConvolution.openInvConvHom hUo hUi f) := by
  let _ := isEtaleGroupoid_fullSubcategory_of_isOpen hUo
  let _ := locallyCompactSpace_total_fullSubcategory_of_isOpen hUo
  change (reducedSeminorm (InvRestriction C U)).liftNonUnital _ _
    (toReducedCStar (InvRestriction C U) f) = _
  rw [toReducedCStar_def (C := InvRestriction C U), CStarSeminorm.liftNonUnital_toCompletion]
  rfl

@[simp] theorem norm_openInvReducedHom {U : Set C} (hUo : IsOpen U) (hUi : IsInvariant U)
    (a : OpenInvReducedCStar hUo) :
    ‖openInvReducedHom hUo hUi a‖ = ‖a‖ := by
  let _ := isEtaleGroupoid_fullSubcategory_of_isOpen hUo
  let _ := locallyCompactSpace_total_fullSubcategory_of_isOpen hUo
  refine (denseRange_toReducedCStar (C := InvRestriction C U)).induction_on a
    (isClosed_eq ((StarAlgebra.continuous_starHom (openInvReducedHom hUo hUi)).norm)
      continuous_norm) fun f ↦ ?_
  rw [openInvReducedHom_toReducedCStar, norm_toReducedCStar, norm_toReducedCStar,
    reducedSeminorm_openInvConvHom hUo hUi f]

/-- `openInvReducedHom` is an isometry. -/
theorem isometry_openInvReducedHom {U : Set C} (hUo : IsOpen U) (hUi : IsInvariant U) :
    Isometry (openInvReducedHom hUo hUi) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_openInvReducedHom hUo hUi)

/-- `openInvReducedHom` is injective. -/
theorem openInvReducedHom_injective {U : Set C} (hUo : IsOpen U) (hUi : IsInvariant U) :
    Function.Injective (openInvReducedHom hUo hUi) :=
  (isometry_openInvReducedHom hUo hUi).injective

/-- Intertwining of `fullToReduced` with `openInvFullHom` and `openInvReducedHom`. -/
theorem fullToReduced_openInvFullHom {U : Set C} (hUo : IsOpen U) (hUi : IsInvariant U)
    {_ : IsEtaleGroupoid (InvRestriction C U)}
    {_ : LocallyCompactSpace (Quiver.Total (InvRestriction C U))}
    (a : OpenInvFullCStar hUo) :
    fullToReduced C (GroupoidFullCStar.openInvFullHom hUo hUi a) =
      openInvReducedHom hUo hUi (fullToReduced (InvRestriction C U) a) := by
  let _ := isEtaleGroupoid_fullSubcategory_of_isOpen hUo
  let _ := locallyCompactSpace_total_fullSubcategory_of_isOpen hUo
  have h : (fullToReduced C).comp (GroupoidFullCStar.openInvFullHom hUo hUi) =
      (openInvReducedHom hUo hUi).comp (fullToReduced (InvRestriction C U)) :=
    GroupoidFullCStar.hom_ext (NonUnitalStarAlgHom.ext fun f ↦ by
      change fullToReduced C
          (GroupoidFullCStar.openInvFullHom hUo hUi
            (GroupoidFullCStar.toFullCStar (InvRestriction C U) f)) =
        openInvReducedHom hUo hUi
          (fullToReduced (InvRestriction C U)
            (GroupoidFullCStar.toFullCStar (InvRestriction C U) f))
      rw [GroupoidFullCStar.openInvFullHom_toFullCStar, fullToReduced_toFullCStar,
        fullToReduced_toFullCStar, openInvReducedHom_toReducedCStar])
  exact DFunLike.congr_fun h a

/-- Evaluation of Renault's coefficient map `jMap C` on `openInvReducedHom hUo hUi a` at an arrow
in `G|_U`. -/
@[simp] theorem jMap_openInvReducedHom_inclArrow {U : Set C} (hUo : IsOpen U) (hUi : IsInvariant U)
    {_ : IsEtaleGroupoid (InvRestriction C U)}
    {_ : LocallyCompactSpace (Quiver.Total (InvRestriction C U))}
    (a : OpenInvReducedCStar hUo) (b : Quiver.Total (InvRestriction C U)) :
    jMap C (openInvReducedHom hUo hUi a) (InvRestriction.inclArrow U b) =
      jMap (InvRestriction C U) a b := by
  let _ := isEtaleGroupoid_fullSubcategory_of_isOpen hUo
  let _ := locallyCompactSpace_total_fullSubcategory_of_isOpen hUo
  have hc1 : Continuous fun x : OpenInvReducedCStar hUo ↦
      jMap C (openInvReducedHom hUo hUi x) (InvRestriction.inclArrow U b) := by
    have hev : Continuous fun g : C₀(Quiver.Total C, ℂ) ↦ g (InvRestriction.inclArrow U b) :=
      Metric.continuous_iff.mpr fun g ε hε ↦ ⟨ε, hε, fun g' hg' ↦ by
        rw [dist_eq_norm] at hg' ⊢
        exact ((g' - g).toBCF.norm_coe_le_norm _).trans_lt hg'⟩
    exact hev.comp ((jMap C).continuous.comp (isometry_openInvReducedHom hUo hUi).continuous)
  have hc2 : Continuous fun x : OpenInvReducedCStar hUo ↦ jMap (InvRestriction C U) x b := by
    have hev : Continuous fun g : C₀(Quiver.Total (InvRestriction C U), ℂ) ↦ g b :=
      Metric.continuous_iff.mpr fun g ε hε ↦ ⟨ε, hε, fun g' hg' ↦ by
        rw [dist_eq_norm] at hg' ⊢
        exact ((g' - g).toBCF.norm_coe_le_norm _).trans_lt hg'⟩
    exact hev.comp (jMap (InvRestriction C U)).continuous
  exact (denseRange_toReducedCStar (C := InvRestriction C U)).induction_on a
    (isClosed_eq hc1 hc2) fun f ↦ by
      rw [openInvReducedHom_toReducedCStar, jMap_toReducedCStar, jMap_toReducedCStar,
        GroupoidConvolution.toZeroAtInfty_apply, GroupoidConvolution.toZeroAtInfty_apply,
        GroupoidConvolution.openInvConvHom_apply_inclArrow]

/-- Vanishing of `jMap C (openInvReducedHom hUo hUi a)` outside `G|_U`. -/
@[simp] theorem jMap_openInvReducedHom_of_left_notMem {U : Set C} (hUo : IsOpen U)
    (hUi : IsInvariant U) (a : OpenInvReducedCStar hUo) {γ : Quiver.Total C}
    (hγ : γ.left ∉ U) :
    jMap C (openInvReducedHom hUo hUi a) γ = 0 := by
  let _ := isEtaleGroupoid_fullSubcategory_of_isOpen hUo
  let _ := locallyCompactSpace_total_fullSubcategory_of_isOpen hUo
  have hc : Continuous fun x : OpenInvReducedCStar hUo ↦
      jMap C (openInvReducedHom hUo hUi x) γ := by
    have hev : Continuous fun g : C₀(Quiver.Total C, ℂ) ↦ g γ :=
      Metric.continuous_iff.mpr fun g ε hε ↦ ⟨ε, hε, fun g' hg' ↦ by
        rw [dist_eq_norm] at hg' ⊢
        exact ((g' - g).toBCF.norm_coe_le_norm _).trans_lt hg'⟩
    exact hev.comp ((jMap C).continuous.comp (isometry_openInvReducedHom hUo hUi).continuous)
  exact (denseRange_toReducedCStar (C := InvRestriction C U)).induction_on a
    (isClosed_eq hc continuous_const) fun f ↦ by
      rw [openInvReducedHom_toReducedCStar, jMap_toReducedCStar,
        GroupoidConvolution.toZeroAtInfty_apply,
        GroupoidConvolution.openInvConvHom_apply_of_left_notMem hUo hUi f hγ]

theorem jMap_openInvReducedHom_of_right_notMem {U : Set C} (hUo : IsOpen U)
    (hUi : IsInvariant U) (a : OpenInvReducedCStar hUo) {γ : Quiver.Total C}
    (hγ : γ.right ∉ U) :
    jMap C (openInvReducedHom hUo hUi a) γ = 0 :=
  jMap_openInvReducedHom_of_left_notMem hUo hUi a fun hl ↦ hγ ((hUi.left_mem_iff γ).mp hl)

/-- Compatibility of `conditionalExpectation` with `openInvReducedHom` and
`InvRestriction.extendZeroObjHom`. -/
theorem conditionalExpectation_openInvReducedHom {U : Set C} (hUo : IsOpen U)
    (hUi : IsInvariant U)
    {_ : IsEtaleGroupoid (InvRestriction C U)}
    {_ : LocallyCompactSpace (Quiver.Total (InvRestriction C U))}
    {_ : T2Space C} (a : OpenInvReducedCStar hUo) :
    conditionalExpectation C (openInvReducedHom hUo hUi a) =
      InvRestriction.extendZeroObjHom hUo (conditionalExpectation (InvRestriction C U) a) := by
  let _ := isEtaleGroupoid_fullSubcategory_of_isOpen hUo
  let _ := locallyCompactSpace_total_fullSubcategory_of_isOpen hUo
  let _ := t2Space_of_isTopologicalGroupoid (C := C)
  ext y
  by_cases hy : y ∈ U
  · let x : InvRestriction C U := ⟨y, hy⟩
    change conditionalExpectation C (openInvReducedHom hUo hUi a) x.obj =
      InvRestriction.extendZeroObjHom hUo (conditionalExpectation (InvRestriction C U) a) x.obj
    rw [InvRestriction.extendZeroObjHom_apply_obj, conditionalExpectation_eq_jMap_unit,
      conditionalExpectation_eq_jMap_unit, ← InvRestriction.inclArrow_unit U x,
      jMap_openInvReducedHom_inclArrow]
  · rw [InvRestriction.extendZeroObjHom_apply_of_notMem hUo _ hy,
      conditionalExpectation_eq_jMap_unit, jMap_openInvReducedHom_of_left_notMem hUo hUi a hy]

/-- Compatibility of `openInvReducedHom` with `diagReducedHom` and
`InvRestriction.extendZeroObjHom`. -/
theorem openInvReducedHom_diagReducedHom {U : Set C} (hUo : IsOpen U) (hUi : IsInvariant U)
    {_ : IsEtaleGroupoid (InvRestriction C U)}
    {_ : LocallyCompactSpace (Quiver.Total (InvRestriction C U))}
    {_ : T2Space C} (h : C₀(InvRestriction C U, ℂ)) :
    openInvReducedHom hUo hUi (diagReducedHom (InvRestriction C U) h) =
      diagReducedHom C (InvRestriction.extendZeroObjHom hUo h) := by
  let _ := isEtaleGroupoid_fullSubcategory_of_isOpen hUo
  let _ := locallyCompactSpace_total_fullSubcategory_of_isOpen hUo
  let _ := t2Space_of_isTopologicalGroupoid (C := C)
  rw [← fullToReduced_diagFullHom, ← fullToReduced_openInvFullHom,
    GroupoidFullCStar.openInvFullHom_diagFullHom hUo hUi h, fullToReduced_diagFullHom]

end OpenInvReduced

section Witness

/-- Concrete non-vacuity witness on `Discrete Bool` for `U = {Discrete.mk true}`: `U` is open and
invariant, and `openInvReducedHom` embeds a norm-`1` element of `OpenInvReducedCStar` into
`GroupoidReducedCStar (Discrete Bool)` vanishing at `false`. -/
theorem discreteBool_openInvReducedHom_witness :
    let _ := (UnitGroupoid.arrowHomeomorph Bool).isEmbedding.t2Space
    let _ := (UnitGroupoid.arrowHomeomorph Bool).symm.compactSpace
    let U : Set (Discrete Bool) := {Discrete.mk true}
    ∃ (hUo : IsOpen U) (hUi : IsInvariant U) (a : OpenInvReducedCStar hUo),
      ‖openInvReducedHom hUo hUi a‖ = 1 ∧
        conditionalExpectation (Discrete Bool) (openInvReducedHom hUo hUi a)
          (Discrete.mk false) = 0 := by
  let _ := (UnitGroupoid.arrowHomeomorph Bool).isEmbedding.t2Space
  let _ := (UnitGroupoid.arrowHomeomorph Bool).symm.compactSpace
  have hd : DiscreteTopology (Discrete Bool) :=
    (UnitGroupoid.objectHomeomorph Bool).isEmbedding.discreteTopology
  have hUo : IsOpen ({Discrete.mk true} : Set (Discrete Bool)) := isOpen_discrete _
  have hUi : IsInvariant ({Discrete.mk true} : Set (Discrete Bool)) := fun ⟨⟨_⟩, ⟨_⟩, m⟩ ha ↦ by
    obtain rfl := Discrete.eq_of_hom m; exact ha
  let _ := isEtaleGroupoid_fullSubcategory_of_isOpen hUo
  let _ := locallyCompactSpace_total_fullSubcategory_of_isOpen hUo
  let h1 : C_c(InvRestriction (Discrete Bool) {Discrete.mk true}, ℂ) :=
    ⟨⟨fun _ ↦ 1, continuous_const⟩, by
      have : Finite (InvRestriction (Discrete Bool) {Discrete.mk true}) :=
        Finite.of_injective _ (InvRestriction.inclObj_injective _)
      exact HasCompactSupport.of_compactSpace _⟩
  refine ⟨hUo, hUi, diagReducedHom _ h1.toZeroAtInfty, ?_, ?_⟩
  · rw [norm_openInvReducedHom, norm_diagReducedHom]
    refine le_antisymm (ZeroAtInftyContinuousMap.norm_le zero_le_one |>.mpr fun x ↦ by simp [h1])
      ?_
    simpa [h1] using h1.toZeroAtInfty.norm_coe_le_norm ⟨Discrete.mk true, rfl⟩
  · rw [conditionalExpectation_eq_jMap_unit,
      jMap_openInvReducedHom_of_left_notMem hUo hUi _ (by simp)]

end Witness

end GroupoidReducedCStar

end CStarAlgebra
