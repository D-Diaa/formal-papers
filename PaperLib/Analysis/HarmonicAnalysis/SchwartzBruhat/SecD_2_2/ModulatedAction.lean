module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

/-!
# Modulated LCA Groups and Continuous Linear Group Actions

This module introduces modulated commutative topological groups (`SchwartzBruhat.ModulatedGroup`),
their unit subgroups, splittings along continuous homomorphic sections, character extensions,
module-preserving automorphisms, and continuous linear group actions
(`SchwartzBruhat.ContLinAction`) together with strong continuity and uniform continuity on subsets.

## Main declarations

* `SchwartzBruhat.ModulatedGroup`: a commutative topological group `G` equipped with a proper
  continuous homomorphism `moduleHom : G →ₜ* ℝ≥0ˣ`.
* `SchwartzBruhat.ModulatedGroup.unitSubgroup`,
  `SchwartzBruhat.ModulatedGroup.isClosed_unitSubgroup`,
  `SchwartzBruhat.ModulatedGroup.isCompact_unitSubgroup`,
  `SchwartzBruhat.ModulatedGroup.instCompactSpaceUnitSubgroup`,
  `SchwartzBruhat.ModulatedGroup.moduleRange`, `SchwartzBruhat.ModulatedGroup.isClosed_moduleRange`,
  `SchwartzBruhat.ModulatedGroup.IsRPosModulated`,
  `SchwartzBruhat.ModulatedGroup.moduleHomRange`: unit subgroup, compactness, module range, and
  surjectivity onto `ℝ≥0ˣ`.
* `SchwartzBruhat.ModulatedGroup.splitEquiv`, `SchwartzBruhat.ModulatedGroup.extendChar`,
  `SchwartzBruhat.ModulatedGroup.splitEquivRange`, `SchwartzBruhat.ModulatedGroup.extendCharRange`:
  topological group splittings along continuous homomorphic sections and corresponding extensions
  of unitary characters of the unit subgroup.
* `SchwartzBruhat.ModulatedGroup.autRestrictUnit`, `SchwartzBruhat.ModulatedGroup.autPushChar`:
  restriction of module-preserving automorphisms to the unit subgroup and pushforward of characters.
* `SchwartzBruhat.ModulatedGroup.ofPosReal`, `SchwartzBruhat.ModulatedGroup.ofProdCompact`,
  `SchwartzBruhat.ModulatedGroup.ofIdeleClassGroup`: concrete modulated groups including `ℝ≥0ˣ`,
  products `K × ℝ≥0ˣ` with compact `K`, and idele class groups of number fields.
* `SchwartzBruhat.ContLinAction`: a group action by continuous `ℂ`-linear endomorphisms on a
  topological `ℂ`-vector space, with `actEquiv`, `IsStronglyContinuous`, `IsUniformlyContinuousOn`,
  filter-convergence and seminorm characterizations (`isUniformlyContinuousOn_iff_tendsto`,
  `isUniformlyContinuousOn_iff_withSeminorms`,
  `IsUniformlyContinuousOn.exists_continuous_seminorm_bound`), uncurried continuity bridges
  (`isStronglyContinuous_of_continuous_uncurry`,
  `isUniformlyContinuousOn_of_continuous_of_isCompact`,
  `continuous_uncurry_of_isUniformlyContinuousOn_compact`), and operations (`restrict`, `twist`,
  `compMulEquiv`).

## Source correspondence

* Modulated locally compact abelian groups, unit subgroups, splittings, and uniformly continuous
  linear group actions on locally convex spaces.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace SchwartzBruhat

/-! ### Section 1: Modulated LCA groups -/

/-- A modulated commutative topological group is a commutative topological group `G` equipped with
a proper continuous group homomorphism `moduleHom : G →ₜ* ℝ≥0ˣ`. -/
structure ModulatedGroup (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] where
  /-- The continuous module homomorphism `|·|_G : G → ℝ≥0ˣ`. -/
  moduleHom : G →ₜ* ℝ≥0ˣ
  /-- Properness of the module homomorphism. -/
  isProperMap_moduleHom : IsProperMap moduleHom

namespace ModulatedGroup

section Basic

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The unit subgroup `G^1 = ker(|·|_G)` of a modulated group. -/
def unitSubgroup (M : ModulatedGroup G) : Subgroup G :=
  M.moduleHom.toMonoidHom.ker

@[simp]
theorem mem_unitSubgroup_iff (M : ModulatedGroup G) {g : G} :
    g ∈ M.unitSubgroup ↔ M.moduleHom g = 1 :=
  MonoidHom.mem_ker

/-- The unit subgroup `G^1` is closed in `G`. -/
theorem isClosed_unitSubgroup (M : ModulatedGroup G) :
    IsClosed (M.unitSubgroup : Set G) :=
  isClosed_singleton.preimage M.moduleHom.continuous

/-- The unit subgroup `G^1` is compact as a subset of `G`. -/
theorem isCompact_unitSubgroup (M : ModulatedGroup G) :
    IsCompact (M.unitSubgroup : Set G) :=
  M.isProperMap_moduleHom.isCompact_preimage isCompact_singleton

/-- The unit subgroup `G^1` is a compact topological space. -/
instance instCompactSpaceUnitSubgroup (M : ModulatedGroup G) :
    CompactSpace M.unitSubgroup :=
  isCompact_iff_compactSpace.mp M.isCompact_unitSubgroup

/-- The module range `|G|_G ≤ ℝ≥0ˣ` of a modulated group. -/
def moduleRange (M : ModulatedGroup G) : Subgroup ℝ≥0ˣ :=
  M.moduleHom.toMonoidHom.range

/-- The module range `|G|_G` is a closed subgroup of `ℝ≥0ˣ`. -/
theorem isClosed_moduleRange (M : ModulatedGroup G) :
    IsClosed (M.moduleRange : Set ℝ≥0ˣ) :=
  M.isProperMap_moduleHom.isClosedMap.isClosed_range

/-- A modulated group `M` is `ℝ_{>0}`-modulated if its module homomorphism `G → ℝ≥0ˣ` is
surjective. -/
def IsRPosModulated (M : ModulatedGroup G) : Prop :=
  Function.Surjective M.moduleHom

/-- Definitional unfolding of `ModulatedGroup.IsRPosModulated`. -/
theorem isRPosModulated_def (M : ModulatedGroup G) :
    M.IsRPosModulated ↔ Function.Surjective M.moduleHom :=
  Iff.rfl

@[simp]
theorem isRPosModulated_iff (M : ModulatedGroup G) :
    M.IsRPosModulated ↔ Function.Surjective M.moduleHom :=
  Iff.rfl

/-- Corestriction of `M.moduleHom` to its range `M.moduleRange`. -/
def moduleHomRange (M : ModulatedGroup G) : G →ₜ* M.moduleRange where
  toMonoidHom := M.moduleHom.toMonoidHom.rangeRestrict
  continuous_toFun := M.moduleHom.continuous.subtype_mk fun g ↦ ⟨g, rfl⟩

@[simp]
theorem coe_moduleHomRange_apply (M : ModulatedGroup G) (g : G) :
    (M.moduleHomRange g : ℝ≥0ˣ) = M.moduleHom g :=
  rfl

/-- The corestriction `M.moduleHomRange : G →ₜ* M.moduleRange` is surjective. -/
theorem moduleHomRange_surjective (M : ModulatedGroup G) :
    Function.Surjective M.moduleHomRange := fun ⟨_, g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩

/-! #### Splitting along a continuous homomorphic section to `ℝ≥0ˣ` -/

/-- A modulated group admitting a continuous homomorphic section `ℝ≥0ˣ →ₜ* G` is
`ℝ_{>0}`-modulated. -/
theorem isRPosModulated_of_section (M : ModulatedGroup G) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHom) : M.IsRPosModulated :=
  hτ.surjective

/-- The topological group splitting `G ≃ₜ* G^1 × ℝ≥0ˣ` induced by a continuous homomorphic section
`τ : ℝ≥0ˣ →ₜ* G` of `M.moduleHom`. -/
def splitEquiv (M : ModulatedGroup G) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHom) : G ≃ₜ* M.unitSubgroup × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse M.moduleHom τ hτ fun _ ↦ M.mem_unitSubgroup_iff

@[simp]
theorem coe_splitEquiv_fst (M : ModulatedGroup G) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHom) (g : G) :
    ((M.splitEquiv τ hτ g).1 : G) = g * (τ (M.moduleHom g))⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst M.moduleHom τ hτ
    (fun _ ↦ M.mem_unitSubgroup_iff) g

@[simp]
theorem splitEquiv_snd (M : ModulatedGroup G) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHom) (g : G) :
    (M.splitEquiv τ hτ g).2 = M.moduleHom g :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd M.moduleHom τ hτ
    (fun _ ↦ M.mem_unitSubgroup_iff) g

@[simp]
theorem splitEquiv_symm_apply (M : ModulatedGroup G) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHom) (p : M.unitSubgroup × ℝ≥0ˣ) :
    (M.splitEquiv τ hτ).symm p = (p.1 : G) * τ p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply M.moduleHom τ hτ
    (fun _ ↦ M.mem_unitSubgroup_iff) p

/-- Extension of a unitary character `ω` of `G^1` to `G` along the splitting determined by a
continuous homomorphic section `τ : ℝ≥0ˣ →ₜ* G`, trivial on the image of `τ`. -/
noncomputable def extendChar (M : ModulatedGroup G) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHom) (ω : PontryaginDual M.unitSubgroup) :
    PontryaginDual G :=
  PontryaginDual.map
    ((ContinuousMonoidHom.fst M.unitSubgroup ℝ≥0ˣ).comp
      (ContinuousMonoidHom.toContinuousMonoidHom (M.splitEquiv τ hτ))) ω

@[simp]
theorem extendChar_apply (M : ModulatedGroup G) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHom) (ω : PontryaginDual M.unitSubgroup) (g : G) :
    M.extendChar τ hτ ω g = ω (M.splitEquiv τ hτ g).1 :=
  rfl

theorem extendChar_apply_unitSubgroup (M : ModulatedGroup G) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHom) (ω : PontryaginDual M.unitSubgroup)
    (g₁ : M.unitSubgroup) :
    M.extendChar τ hτ ω g₁ = ω g₁ := by
  rw [extendChar_apply]
  congr 1
  apply Subtype.ext
  rw [coe_splitEquiv_fst, M.mem_unitSubgroup_iff.mp g₁.2, map_one, inv_one, mul_one]

theorem extendChar_apply_section (M : ModulatedGroup G) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHom) (ω : PontryaginDual M.unitSubgroup) (γ : ℝ≥0ˣ) :
    M.extendChar τ hτ ω (τ γ) = 1 := by
  rw [extendChar_apply]
  have h1 : (M.splitEquiv τ hτ (τ γ)).1 = 1 := by
    apply Subtype.ext
    rw [coe_splitEquiv_fst, hτ γ, mul_inv_cancel, Subgroup.coe_one]
  rw [h1, map_one]

theorem extendChar_apply_mul_section (M : ModulatedGroup G) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHom) (ω : PontryaginDual M.unitSubgroup)
    (g₁ : M.unitSubgroup) (γ : ℝ≥0ˣ) :
    M.extendChar τ hτ ω ((g₁ : G) * τ γ) = ω g₁ := by
  rw [map_mul, extendChar_apply_unitSubgroup, extendChar_apply_section, mul_one]

/-! #### Splitting along a continuous homomorphic section to `M.moduleRange` -/

/-- The topological group splitting `G ≃ₜ* G^1 × |G|_G` induced by a continuous homomorphic
section `τ : |G|_G →ₜ* G` of `M.moduleHomRange`. -/
def splitEquivRange (M : ModulatedGroup G) (τ : M.moduleRange →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHomRange) : G ≃ₜ* M.unitSubgroup × M.moduleRange :=
  ContinuousMulEquiv.kerProdOfRightInverse M.moduleHomRange τ hτ fun g ↦ by
    rw [M.mem_unitSubgroup_iff, Subtype.ext_iff, coe_moduleHomRange_apply, Subgroup.coe_one]

@[simp]
theorem coe_splitEquivRange_fst (M : ModulatedGroup G) (τ : M.moduleRange →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHomRange) (g : G) :
    ((M.splitEquivRange τ hτ g).1 : G) = g * (τ (M.moduleHomRange g))⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst M.moduleHomRange τ hτ _ g

@[simp]
theorem splitEquivRange_snd (M : ModulatedGroup G) (τ : M.moduleRange →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHomRange) (g : G) :
    (M.splitEquivRange τ hτ g).2 = M.moduleHomRange g :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd M.moduleHomRange τ hτ _ g

@[simp]
theorem splitEquivRange_symm_apply (M : ModulatedGroup G) (τ : M.moduleRange →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHomRange) (p : M.unitSubgroup × M.moduleRange) :
    (M.splitEquivRange τ hτ).symm p = (p.1 : G) * τ p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply M.moduleHomRange τ hτ _ p

/-- Extension of a unitary character `ω` of `G^1` to `G` along the splitting determined by a
continuous homomorphic section `τ : |G|_G →ₜ* G`, trivial on the image of `τ`. -/
noncomputable def extendCharRange (M : ModulatedGroup G) (τ : M.moduleRange →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHomRange) (ω : PontryaginDual M.unitSubgroup) :
    PontryaginDual G :=
  PontryaginDual.map
    ((ContinuousMonoidHom.fst M.unitSubgroup M.moduleRange).comp
      (ContinuousMonoidHom.toContinuousMonoidHom (M.splitEquivRange τ hτ))) ω

@[simp]
theorem extendCharRange_apply (M : ModulatedGroup G) (τ : M.moduleRange →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHomRange) (ω : PontryaginDual M.unitSubgroup) (g : G) :
    M.extendCharRange τ hτ ω g = ω (M.splitEquivRange τ hτ g).1 :=
  rfl

theorem extendCharRange_apply_unitSubgroup (M : ModulatedGroup G) (τ : M.moduleRange →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHomRange) (ω : PontryaginDual M.unitSubgroup)
    (g₁ : M.unitSubgroup) :
    M.extendCharRange τ hτ ω g₁ = ω g₁ := by
  rw [extendCharRange_apply]
  congr 1
  apply Subtype.ext
  have h1 : M.moduleHomRange g₁ = 1 :=
    Subtype.ext (M.mem_unitSubgroup_iff.mp g₁.2)
  rw [coe_splitEquivRange_fst, h1, map_one, inv_one, mul_one]

theorem extendCharRange_apply_section (M : ModulatedGroup G) (τ : M.moduleRange →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHomRange) (ω : PontryaginDual M.unitSubgroup)
    (γ : M.moduleRange) :
    M.extendCharRange τ hτ ω (τ γ) = 1 := by
  rw [extendCharRange_apply]
  have h1 : (M.splitEquivRange τ hτ (τ γ)).1 = 1 := by
    apply Subtype.ext
    rw [coe_splitEquivRange_fst, hτ γ, mul_inv_cancel, Subgroup.coe_one]
  rw [h1, map_one]

theorem extendCharRange_apply_mul_section (M : ModulatedGroup G) (τ : M.moduleRange →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHomRange) (ω : PontryaginDual M.unitSubgroup)
    (g₁ : M.unitSubgroup) (γ : M.moduleRange) :
    M.extendCharRange τ hτ ω ((g₁ : G) * τ γ) = ω g₁ := by
  rw [map_mul, extendCharRange_apply_unitSubgroup, extendCharRange_apply_section, mul_one]

/-! #### Module-preserving automorphisms -/

/-- Restriction of a module-preserving topological group automorphism `α : G ≃ₜ* G` to the unit
subgroup `G^1`. -/
def autRestrictUnit (M : ModulatedGroup G) (α : G ≃ₜ* G)
    (hα : ∀ g, M.moduleHom (α g) = M.moduleHom g) :
    M.unitSubgroup ≃ₜ* M.unitSubgroup where
  toFun g := ⟨α g.1, (M.mem_unitSubgroup_iff).mpr ((hα g.1).trans (M.mem_unitSubgroup_iff.mp g.2))⟩
  invFun g := ⟨α.symm g.1, (M.mem_unitSubgroup_iff).mpr (by
    rw [← hα (α.symm g.1), α.apply_symm_apply]
    exact M.mem_unitSubgroup_iff.mp g.2)⟩
  left_inv g := Subtype.ext (α.symm_apply_apply g.1)
  right_inv g := Subtype.ext (α.apply_symm_apply g.1)
  map_mul' g h := Subtype.ext (map_mul α g.1 h.1)
  continuous_toFun := by
    have hcont : Continuous (fun g : M.unitSubgroup ↦ α g.1) :=
      α.continuous.comp continuous_subtype_val
    exact hcont.subtype_mk _
  continuous_invFun := by
    have hcont : Continuous (fun g : M.unitSubgroup ↦ α.symm g.1) :=
      α.symm.continuous.comp continuous_subtype_val
    exact hcont.subtype_mk _

@[simp]
theorem coe_autRestrictUnit_apply (M : ModulatedGroup G) (α : G ≃ₜ* G)
    (hα : ∀ g, M.moduleHom (α g) = M.moduleHom g) (g : M.unitSubgroup) :
    ((M.autRestrictUnit α hα g : M.unitSubgroup) : G) = α g.1 :=
  rfl

@[simp]
theorem coe_autRestrictUnit_symm_apply (M : ModulatedGroup G) (α : G ≃ₜ* G)
    (hα : ∀ g, M.moduleHom (α g) = M.moduleHom g) (g : M.unitSubgroup) :
    (((M.autRestrictUnit α hα).symm g : M.unitSubgroup) : G) = α.symm g.1 :=
  rfl

/-- Pushforward `α_* ω := ω ∘ α⁻¹` of a unitary character `ω` of `G^1` along a module-preserving
automorphism `α : G ≃ₜ* G`. -/
noncomputable def autPushChar (M : ModulatedGroup G) (α : G ≃ₜ* G)
    (hα : ∀ g, M.moduleHom (α g) = M.moduleHom g) (ω : PontryaginDual M.unitSubgroup) :
    PontryaginDual M.unitSubgroup :=
  PontryaginDual.map
    (ContinuousMonoidHom.toContinuousMonoidHom (M.autRestrictUnit α hα).symm) ω

@[simp]
theorem autPushChar_apply (M : ModulatedGroup G) (α : G ≃ₜ* G)
    (hα : ∀ g, M.moduleHom (α g) = M.moduleHom g) (ω : PontryaginDual M.unitSubgroup)
    (g : M.unitSubgroup) :
    M.autPushChar α hα ω g = ω ((M.autRestrictUnit α hα).symm g) :=
  rfl

end Basic

/-! #### Concrete instances of `ModulatedGroup` -/

/-- The positive multiplicative reals `ℝ≥0ˣ` as a modulated group via the identity homomorphism. -/
def ofPosReal : ModulatedGroup ℝ≥0ˣ where
  moduleHom := ContinuousMonoidHom.id ℝ≥0ˣ
  isProperMap_moduleHom := isProperMap_id

/-- `ℝ≥0ˣ` with the identity module is `ℝ_{>0}`-modulated. -/
theorem isRPosModulated_ofPosReal : ofPosReal.IsRPosModulated :=
  Function.surjective_id

/-- The product `K × ℝ≥0ˣ` of a compact commutative topological group `K` with `ℝ≥0ˣ` is a
modulated group via projection onto the second factor. -/
def ofProdCompact (K : Type*) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] : ModulatedGroup (K × ℝ≥0ˣ) where
  moduleHom := ContinuousMonoidHom.snd K ℝ≥0ˣ
  isProperMap_moduleHom := isProperMap_snd_of_compactSpace

/-- The product modulated group `K × ℝ≥0ˣ` is `ℝ_{>0}`-modulated. -/
theorem isRPosModulated_ofProdCompact (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] : (ofProdCompact K).IsRPosModulated :=
  fun γ ↦ ⟨(1, γ), rfl⟩

/-- The canonical continuous homomorphic section `γ ↦ (1, γ)` of `ofProdCompact K`. -/
def ofProdCompactSection (K : Type*) [CommGroup K] [TopologicalSpace K] :
    ℝ≥0ˣ →ₜ* K × ℝ≥0ˣ :=
  ContinuousMonoidHom.inr K ℝ≥0ˣ

/-- `ofProdCompactSection K` is right inverse to the module homomorphism of `ofProdCompact K`. -/
theorem ofProdCompactSection_rightInverse (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] :
    Function.RightInverse (ofProdCompactSection K) (ofProdCompact K).moduleHom :=
  fun _ ↦ rfl

/-- The idele class group `C_K` of a number field `K` is a modulated group with module
homomorphism `TauCeti.GlobalNumberFields.ideleClassNorm`. -/
noncomputable def ofIdeleClassGroup (K : Type*) [Field K] [NumberField K] :
    ModulatedGroup (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K) where
  moduleHom :=
    ⟨TauCeti.GlobalNumberFields.ideleClassNorm,
      TauCeti.GlobalNumberFields.continuous_ideleClassNorm⟩
  isProperMap_moduleHom := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K))
    have hcomp :
        (fun c ↦ TauCeti.GlobalNumberFields.ideleClassNorm (K := K) c) =
          Prod.snd ∘ (TauCeti.GlobalNumberFields.normOneProdEquiv (K := K) w).toHomeomorph :=
      funext fun c ↦ (TauCeti.GlobalNumberFields.normOneProdEquiv_snd w c).symm
    change IsProperMap (fun c ↦ TauCeti.GlobalNumberFields.ideleClassNorm (K := K) c)
    rw [hcomp]
    exact isProperMap_snd_of_compactSpace.comp
      (TauCeti.GlobalNumberFields.normOneProdEquiv (K := K) w).toHomeomorph.isProperMap

/-- The idele class group `C_K` of a number field `K` is `ℝ_{>0}`-modulated. -/
theorem isRPosModulated_ofIdeleClassGroup (K : Type*) [Field K] [NumberField K] :
    (ofIdeleClassGroup K).IsRPosModulated :=
  TauCeti.GlobalNumberFields.ideleClassNorm_surjective (K := K)

end ModulatedGroup

/-! ### Section 2: Continuous linear group actions & uniform continuity on subsets -/

/-- A group action of `G` on a topological `ℂ`-vector space `E` by continuous `ℂ`-linear
endomorphisms, given by a monoid homomorphism `G →* (E →L[ℂ] E)`. -/
structure ContLinAction (G E : Type*) [Group G] [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] where
  /-- The underlying monoid homomorphism from `G` into continuous `ℂ`-linear endomorphisms. -/
  toMonoidHom : G →* (E →L[ℂ] E)

namespace ContLinAction

section Basic

variable {G E : Type*} [Group G] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- Coerce a continuous linear group action to a family `G → (E →L[ℂ] E)` of continuous linear
operators. -/
instance instCoeFun : CoeFun (ContLinAction G E) (fun _ ↦ G → (E →L[ℂ] E)) where
  coe ρ := ρ.toMonoidHom

theorem act_one (ρ : ContLinAction G E) (x : E) : ρ 1 x = x :=
  DFunLike.congr_fun (map_one ρ.toMonoidHom) x

theorem act_mul (ρ : ContLinAction G E) (g h : G) (x : E) : ρ (g * h) x = ρ g (ρ h x) :=
  DFunLike.congr_fun (map_mul ρ.toMonoidHom g h) x

@[simp]
theorem act_inv_act (ρ : ContLinAction G E) (g : G) (x : E) : ρ g⁻¹ (ρ g x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

@[simp]
theorem act_act_inv (ρ : ContLinAction G E) (g : G) (x : E) : ρ g (ρ g⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

/-- The continuous `ℂ`-linear automorphism of `E` given by the action of `g : G`, with inverse
`ρ g⁻¹`. -/
def actEquiv (ρ : ContLinAction G E) (g : G) : E ≃L[ℂ] E where
  toLinearEquiv :=
    { toLinearMap := (ρ g).toLinearMap
      invFun := ρ g⁻¹
      left_inv := ρ.act_inv_act g
      right_inv := ρ.act_act_inv g }
  continuous_toFun := (ρ g).continuous
  continuous_invFun := (ρ g⁻¹).continuous

@[simp]
theorem actEquiv_apply (ρ : ContLinAction G E) (g : G) (x : E) :
    ρ.actEquiv g x = ρ g x :=
  rfl

@[simp]
theorem actEquiv_symm_apply (ρ : ContLinAction G E) (g : G) (x : E) :
    (ρ.actEquiv g).symm x = ρ g⁻¹ x :=
  rfl

@[simp]
theorem actEquiv_symm (ρ : ContLinAction G E) (g : G) :
    (ρ.actEquiv g).symm = ρ.actEquiv g⁻¹ := by
  ext x
  rfl

/-- A continuous linear action `ρ` of a topological group `G` on `E` is strongly continuous if
every orbit map `g ↦ ρ g x` is continuous. -/
def IsStronglyContinuous [TopologicalSpace G] (ρ : ContLinAction G E) : Prop :=
  ∀ x : E, Continuous (fun g ↦ ρ g x)

/-- Definitional unfolding of `ContLinAction.IsStronglyContinuous`. -/
theorem isStronglyContinuous_def [TopologicalSpace G] (ρ : ContLinAction G E) :
    ρ.IsStronglyContinuous ↔ ∀ x : E, Continuous (fun g ↦ ρ g x) :=
  Iff.rfl

@[simp]
theorem isStronglyContinuous_iff [TopologicalSpace G] (ρ : ContLinAction G E) :
    ρ.IsStronglyContinuous ↔ ∀ x : E, Continuous (fun g ↦ ρ g x) :=
  Iff.rfl

/-- A continuous linear action `ρ` is uniformly continuous (equicontinuous) on a subset `S ⊆ G` if
for every neighborhood `U` of `0` in `E`, there is a neighborhood `V` of `0` in `E` such that
`ρ σ x ∈ U` for all `σ ∈ S` and `x ∈ V`. -/
def IsUniformlyContinuousOn (ρ : ContLinAction G E) (S : Set G) : Prop :=
  ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ σ ∈ S, ∀ x ∈ V, ρ σ x ∈ U

/-- Definitional unfolding of `ContLinAction.IsUniformlyContinuousOn`. -/
theorem isUniformlyContinuousOn_def (ρ : ContLinAction G E) (S : Set G) :
    ρ.IsUniformlyContinuousOn S ↔
      ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ σ ∈ S, ∀ x ∈ V, ρ σ x ∈ U :=
  Iff.rfl

@[simp]
theorem isUniformlyContinuousOn_iff (ρ : ContLinAction G E) (S : Set G) :
    ρ.IsUniformlyContinuousOn S ↔
      ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ σ ∈ S, ∀ x ∈ V, ρ σ x ∈ U :=
  Iff.rfl

/-- Uniform continuity of `ρ` on `S` implies uniform filter convergence of `ρ σ (f i)` to `ρ σ x`
for any net/filter `f` converging to `x` in any universe. -/
theorem IsUniformlyContinuousOn.tendsto_uniform [IsTopologicalAddGroup E]
    {ρ : ContLinAction G E} {S : Set G} (hρ : ρ.IsUniformlyContinuousOn S)
    {ι : Type*} (l : Filter ι) (f : ι → E) (x : E) (hf : Tendsto f l (𝓝 x))
    (U : Set E) (hU : U ∈ 𝓝 (0 : E)) :
    ∀ᶠ i in l, ∀ σ ∈ S, ρ σ (f i) - ρ σ x ∈ U := by
  obtain ⟨V, hV, hVsub⟩ := hρ U hU
  have hsub : Tendsto (fun i ↦ f i - x) l (𝓝 0) := by
    simpa only [sub_self] using hf.sub (tendsto_const_nhds (x := x))
  filter_upwards [hsub hV] with i hi σ hσ
  rw [← map_sub]
  exact hVsub σ hσ (f i - x) hi

/-- Equivalence of uniform continuity on `S` with uniform convergence along filters converging to
any point `x ∈ E`. -/
theorem isUniformlyContinuousOn_iff_tendsto [IsTopologicalAddGroup E]
    (ρ : ContLinAction G E) (S : Set G) :
    ρ.IsUniformlyContinuousOn S ↔
      ∀ (l : Filter E) (x : E), l ≤ 𝓝 x → ∀ U ∈ 𝓝 (0 : E),
        ∀ᶠ y in l, ∀ σ ∈ S, ρ σ y - ρ σ x ∈ U := by
  constructor
  · intro hρ l x hl U hU
    exact hρ.tendsto_uniform l id x hl U hU
  · intro h U hU
    have hev := h (𝓝 (0 : E)) 0 le_rfl U hU
    refine ⟨{y : E | ∀ σ ∈ S, ρ σ y ∈ U}, ?_, fun σ hσ y hy ↦ hy σ hσ⟩
    filter_upwards [hev] with y hy σ hσ
    simpa only [map_zero, sub_zero] using hy σ hσ

/-- A jointly continuous linear group action is strongly continuous. -/
theorem isStronglyContinuous_of_continuous_uncurry [TopologicalSpace G] (ρ : ContLinAction G E)
    (hcont : Continuous (fun p : G × E ↦ ρ p.1 p.2)) : ρ.IsStronglyContinuous :=
  fun x ↦ hcont.comp (continuous_id.prodMk (continuous_const (y := x)))

/-- A jointly continuous linear group action is uniformly continuous on every compact subset
`K ⊆ G`. -/
theorem isUniformlyContinuousOn_of_continuous_of_isCompact [TopologicalSpace G]
    (ρ : ContLinAction G E) (hcont : Continuous (fun p : G × E ↦ ρ p.1 p.2))
    {K : Set G} (hK : IsCompact K) : ρ.IsUniformlyContinuousOn K := by
  intro U hU
  obtain ⟨U₀, hU₀_sub, hU₀_open, h0U₀⟩ := mem_nhds_iff.mp hU
  have hpre : IsOpen ((fun p : G × E ↦ ρ p.1 p.2) ⁻¹' U₀) := hU₀_open.preimage hcont
  have hslice : K ×ˢ ({(0 : E)} : Set E) ⊆ (fun p : G × E ↦ ρ p.1 p.2) ⁻¹' U₀ := by
    rintro ⟨g, y⟩ ⟨_, hy⟩
    rw [Set.mem_singleton_iff] at hy
    rw [Set.mem_preimage, hy, map_zero]
    exact h0U₀
  obtain ⟨T, W, -, hWopen, hKT, h0W, hTW⟩ :=
    generalized_tube_lemma hK isCompact_singleton hpre hslice
  exact ⟨W, hWopen.mem_nhds (h0W rfl),
    fun σ hσ x hx ↦ hU₀_sub (hTW (Set.mk_mem_prod (hKT hσ) hx))⟩

/-- On a locally compact group `G`, a strongly continuous action on a topological additive group
that is uniformly continuous on every compact set is jointly continuous `G × E → E`. -/
theorem continuous_uncurry_of_isUniformlyContinuousOn_compact [TopologicalSpace G]
    [LocallyCompactSpace G] [IsTopologicalAddGroup E] (ρ : ContLinAction G E)
    (hstrong : ρ.IsStronglyContinuous)
    (huc : ∀ K : Set G, IsCompact K → ρ.IsUniformlyContinuousOn K) :
    Continuous (fun p : G × E ↦ ρ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨g₀, x₀⟩
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  intro U hU
  obtain ⟨W, hW, hWW⟩ := exists_nhds_zero_half hU
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds g₀
  obtain ⟨V, hV, hVsub⟩ := huc K hK_comp W hW
  have hg_diff : ∀ᶠ g in 𝓝 g₀, ρ g x₀ - ρ g₀ x₀ ∈ W := by
    have ht : Tendsto (fun g ↦ ρ g x₀ - ρ g₀ x₀) (𝓝 g₀) (𝓝 0) := by
      simpa only [sub_self] using ((hstrong x₀).tendsto g₀).sub (tendsto_const_nhds (x := ρ g₀ x₀))
    exact ht hW
  have hx_diff : ∀ᶠ x in 𝓝 x₀, x - x₀ ∈ V :=
    ((continuous_sub_right x₀).tendsto' x₀ 0 (sub_self x₀)) hV
  rw [Filter.mem_map, nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod (Filter.inter_mem hK_nhds hg_diff) hx_diff] with p hp
  rcases p with ⟨g, x⟩
  rcases hp with ⟨⟨hgK, hgW⟩, hxV⟩
  have hrew : ρ g x - ρ g₀ x₀ = ρ g (x - x₀) + (ρ g x₀ - ρ g₀ x₀) := by
    rw [map_sub]; abel
  rw [Set.mem_preimage, hrew]
  exact hWW _ (hVsub g hgK (x - x₀) hxV) _ hgW

end Basic

/-! #### Seminorm characterizations -/

section Seminorms

variable {G E : Type*} [Group G] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- When the topology of `E` is generated by a family of `𝕜`-seminorms `p` (for a nontrivially
normed field `𝕜` acting compatibly with `ℂ`), `ρ` is uniformly continuous on `S` if and only if
each seminorm `p i ∘ ρ σ` is uniformly bounded by `C * (s.sup p)` for a finite set `s` and
constant `C : ℝ≥0` independent of `σ ∈ S`. -/
theorem isUniformlyContinuousOn_iff_withSeminorms {𝕜 ι : Type*} [NontriviallyNormedField 𝕜]
    [SMul 𝕜 ℂ] [Module 𝕜 E] [IsScalarTower 𝕜 ℂ E] {p : SeminormFamily 𝕜 E ι}
    (hp : WithSeminorms p) (ρ : ContLinAction G E) (S : Set G) :
    ρ.IsUniformlyContinuousOn S ↔
      ∀ i : ι, ∃ (s : Finset ι) (C : ℝ≥0), ∀ σ ∈ S, ∀ x : E,
        p i (ρ σ x) ≤ C * (s.sup p) x := by
  have hadd : IsTopologicalAddGroup E := hp.isTopologicalAddGroup
  constructor
  · intro hρ i
    have hU : (p i).ball 0 1 ∈ 𝓝 (0 : E) :=
      hp.mem_nhds_iff 0 _ |>.mpr ⟨{i}, 1, one_pos, by simp⟩
    obtain ⟨V, hV, hVsub⟩ := hρ _ hU
    obtain ⟨s, r, hr, hsr⟩ := (hp.mem_nhds_iff 0 V).mp hV
    obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
    have hCpos : 0 < ‖c‖ / r := div_pos (zero_lt_one.trans hc) hr
    refine ⟨s, ⟨‖c‖ / r, hCpos.le⟩, fun σ hσ x ↦ ?_⟩
    have hle : ∀ y ∈ (s.sup p).ball 0 r, p i (ρ σ y) < 1 := fun y hy ↦ by
      have hmem := hVsub σ hσ y (hsr hy)
      rwa [Seminorm.mem_ball_zero] at hmem
    have hlin : ∀ (a : 𝕜) (y : E), ρ σ (a • y) = a • ρ σ y := fun a y ↦ by
      rw [← smul_one_smul ℂ a y, map_smul, smul_one_smul]
    let fσ : E →ₗ[𝕜] E :=
      { toFun := ρ σ
        map_add' := map_add (ρ σ)
        map_smul' := hlin }
    let q : Seminorm 𝕜 E := (p i).comp fσ
    change q x ≤ (‖c‖ / r) * (s.sup p) x
    by_cases hx : (s.sup p) x = 0
    · rw [hx, mul_zero]
      by_contra hpos
      push Not at hpos
      obtain ⟨k, hk⟩ := NormedField.exists_lt_norm 𝕜 (1 / q x)
      have hkx : (s.sup p) (k • x) < r := by
        rw [map_smul_eq_mul, hx, mul_zero]
        exact hr
      have hlt : q (k • x) < 1 := hle (k • x) (by rwa [Seminorm.mem_ball_zero])
      rw [map_smul_eq_mul] at hlt
      have h1 : 1 < ‖k‖ * q x := (div_lt_iff₀ hpos).mp hk
      linarith
    · refine (s.sup p).bound_of_shell q hr hc (fun y hle_y hlt ↦ ?_) hx
      have hlt1 : q y < 1 := hle y (by rwa [Seminorm.mem_ball_zero])
      have hc0 : ‖c‖ ≠ 0 := (zero_lt_one.trans hc).ne'
      calc q y ≤ 1 := hlt1.le
        _ = (‖c‖ / r) * (r / ‖c‖) := by field_simp
        _ ≤ (‖c‖ / r) * (s.sup p) y := mul_le_mul_of_nonneg_left hle_y hCpos.le
  · intro h U hU
    obtain ⟨s, r, hr, hsr⟩ := (hp.mem_nhds_iff 0 U).mp hU
    choose t C hC using h
    classical
    let F : Finset ι := s.biUnion t
    let M : ℝ≥0 := s.sup C + 1
    have hMpos : (0 : ℝ) < (M : ℝ) := by
      have : (0 : ℝ≥0) < M := by simp [M]
      exact_mod_cast this
    refine ⟨(F.sup p).ball 0 (r / M),
      (hp.mem_nhds_iff 0 _).mpr ⟨F, r / M, div_pos hr hMpos, Subset.rfl⟩,
      fun σ hσ x hx ↦ hsr ?_⟩
    rw [Seminorm.mem_ball_zero] at hx ⊢
    refine Seminorm.finset_sup_apply_lt hr fun i hi ↦ ?_
    have hCi : (C i : ℝ) ≤ (M : ℝ) := by
      have hle : C i ≤ M := (Finset.le_sup hi).trans le_self_add
      exact_mod_cast hle
    have hti : (t i).sup p x ≤ F.sup p x := by
      have hsub : t i ⊆ F := Finset.subset_biUnion_of_mem t hi
      exact Seminorm.le_def.mp (Finset.sup_mono hsub) x
    calc p i (ρ σ x)
        ≤ (C i : ℝ) * (t i).sup p x := hC i σ hσ x
      _ ≤ (M : ℝ) * F.sup p x :=
        mul_le_mul hCi hti (apply_nonneg _ _) hMpos.le
      _ < (M : ℝ) * (r / M) := mul_lt_mul_of_pos_left hx hMpos
      _ = r := mul_div_cancel₀ r hMpos.ne'

/-- In a real locally convex topological vector space `E`, uniform continuity of `ρ` on `S` yields
for every continuous `ℝ`-seminorm `p` a continuous `ℝ`-seminorm `q` uniformly dominating
`p ∘ ρ σ` across all `σ ∈ S`. -/
theorem IsUniformlyContinuousOn.exists_continuous_seminorm_bound [IsTopologicalAddGroup E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {ρ : ContLinAction G E} {S : Set G} (hρ : ρ.IsUniformlyContinuousOn S)
    (p : Seminorm ℝ E) (hp : Continuous p) :
    ∃ q : Seminorm ℝ E, Continuous q ∧ ∀ σ ∈ S, ∀ x : E, p (ρ σ x) ≤ q x := by
  have hw : WithSeminorms (gaugeSeminormFamily ℝ E) := with_gaugeSeminormFamily
  obtain ⟨s, C, -, hbound⟩ := Seminorm.bound_of_continuous hw p hp
  have hsem := (isUniformlyContinuousOn_iff_withSeminorms hw ρ S).mp hρ
  choose t D hD using hsem
  classical
  let F : Finset (AbsConvexOpenSets ℝ E) := s.biUnion t
  let Dmax : ℝ≥0 := s.sup D
  let K : ℝ≥0 := C * Dmax
  refine ⟨K • F.sup (gaugeSeminormFamily ℝ E),
    (Seminorm.continuous_finsetSup fun j _ ↦ hw.continuous_seminorm j).const_smul K,
    fun σ hσ x ↦ ?_⟩
  have h1 : p (ρ σ x) ≤ (C : ℝ) * (s.sup (gaugeSeminormFamily ℝ E)) (ρ σ x) := hbound (ρ σ x)
  have h2 : (s.sup (gaugeSeminormFamily ℝ E)) (ρ σ x) ≤
      (Dmax : ℝ) * (F.sup (gaugeSeminormFamily ℝ E)) x := by
    refine Seminorm.finset_sup_apply_le (mul_nonneg (NNReal.coe_nonneg Dmax) (apply_nonneg _ _))
      fun i hi ↦ ?_
    have hDi : (D i : ℝ) ≤ (Dmax : ℝ) := by
      have hle : D i ≤ Dmax := Finset.le_sup (f := D) hi
      exact_mod_cast hle
    have hti : (t i).sup (gaugeSeminormFamily ℝ E) x ≤ F.sup (gaugeSeminormFamily ℝ E) x :=
      Seminorm.le_def.mp (Finset.sup_mono (Finset.subset_biUnion_of_mem t hi)) x
    calc gaugeSeminormFamily ℝ E i (ρ σ x)
        ≤ (D i : ℝ) * (t i).sup (gaugeSeminormFamily ℝ E) x := hD i σ hσ x
      _ ≤ (Dmax : ℝ) * F.sup (gaugeSeminormFamily ℝ E) x :=
        mul_le_mul hDi hti (apply_nonneg _ _) (NNReal.coe_nonneg Dmax)
  calc p (ρ σ x)
      ≤ (C : ℝ) * (s.sup (gaugeSeminormFamily ℝ E)) (ρ σ x) := h1
    _ ≤ (C : ℝ) * ((Dmax : ℝ) * F.sup (gaugeSeminormFamily ℝ E) x) :=
      mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg C)
    _ = (K • F.sup (gaugeSeminormFamily ℝ E)) x := by
      rw [FunLike.coe_smul, Pi.smul_apply, NNReal.smul_def, smul_eq_mul, NNReal.coe_mul,
        mul_assoc]

end Seminorms

/-! #### Operations on `ContLinAction` -/

section Operations

variable {G E : Type*} [Group G] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- Restriction of a continuous linear action `ρ` of `G` to a subgroup `H ≤ G`. -/
def restrict (ρ : ContLinAction G E) (H : Subgroup G) : ContLinAction H E where
  toMonoidHom := ρ.toMonoidHom.comp H.subtype

@[simp]
theorem restrict_apply (ρ : ContLinAction G E) (H : Subgroup G) (h : H) (x : E) :
    ρ.restrict H h x = ρ h x :=
  rfl

/-- Restriction of a strongly continuous linear action to a subgroup is strongly continuous. -/
theorem IsStronglyContinuous.restrict [TopologicalSpace G] {ρ : ContLinAction G E}
    (hρ : ρ.IsStronglyContinuous) (H : Subgroup G) :
    (ρ.restrict H).IsStronglyContinuous :=
  fun x ↦ (hρ x).comp continuous_subtype_val

/-- Restriction preserves uniform continuity on subsets whose image lies in `S`. -/
theorem IsUniformlyContinuousOn.restrict {ρ : ContLinAction G E} {S : Set G}
    (hρ : ρ.IsUniformlyContinuousOn S) (H : Subgroup G) {T : Set H}
    (hT : Subtype.val '' T ⊆ S) :
    (ρ.restrict H).IsUniformlyContinuousOn T := by
  intro U hU
  obtain ⟨V, hV, hVsub⟩ := hρ U hU
  exact ⟨V, hV, fun h hh x hx ↦ hVsub h (hT ⟨h, hh, rfl⟩) x hx⟩

/-- If `ρ` is uniformly continuous on the subgroup `H` inside `G`, then `ρ.restrict H` is
uniformly continuous on `Set.univ`. -/
theorem restrict_isUniformlyContinuousOn_univ {ρ : ContLinAction G E} {H : Subgroup G}
    (hρ : ρ.IsUniformlyContinuousOn (H : Set G)) :
    (ρ.restrict H).IsUniformlyContinuousOn Set.univ :=
  hρ.restrict H fun _ ⟨h, _, heq⟩ ↦ heq ▸ h.2

/-- Twist of a continuous linear action `ρ` by a unitary character `ω : PontryaginDual G`,
sending `g` to `(ω g : ℂ) • ρ g`. -/
noncomputable def twist [TopologicalSpace G] [ContinuousConstSMul ℂ E] (ρ : ContLinAction G E)
    (ω : PontryaginDual G) : ContLinAction G E where
  toMonoidHom :=
    { toFun := fun g ↦ (ω g : ℂ) • ρ g
      map_one' := by
        ext x
        simp
      map_mul' := fun g h ↦ by
        ext x
        change (ω (g * h) : ℂ) • ρ (g * h) x = (ω g : ℂ) • ρ g ((ω h : ℂ) • ρ h x)
        rw [map_mul, Circle.coe_mul, mul_smul, act_mul, map_smul] }

@[simp]
theorem twist_apply [TopologicalSpace G] [ContinuousConstSMul ℂ E] (ρ : ContLinAction G E)
    (ω : PontryaginDual G) (g : G) (x : E) :
    ρ.twist ω g x = (ω g : ℂ) • ρ g x :=
  rfl

/-- Twisting a strongly continuous linear action by a unitary character preserves strong
continuity. -/
theorem IsStronglyContinuous.twist [TopologicalSpace G] [ContinuousSMul ℂ E]
    {ρ : ContLinAction G E} (hρ : ρ.IsStronglyContinuous) (ω : PontryaginDual G) :
    (ρ.twist ω).IsStronglyContinuous :=
  fun x ↦ (continuous_subtype_val.comp (map_continuous ω)).smul (hρ x)

/-- Twisting a uniformly continuous action on `S` by a unitary character preserves uniform
continuity on `S`. -/
theorem IsUniformlyContinuousOn.twist [TopologicalSpace G] [ContinuousSMul ℂ E]
    {ρ : ContLinAction G E} {S : Set G} (hρ : ρ.IsUniformlyContinuousOn S)
    (ω : PontryaginDual G) :
    (ρ.twist ω).IsUniformlyContinuousOn S := by
  intro U hU
  have hsmul : Continuous (fun p : Circle × E ↦ (p.1 : ℂ) • p.2) :=
    (continuous_subtype_val.comp continuous_fst).smul continuous_snd
  obtain ⟨U₀, hU₀_sub, hU₀_open, h0U₀⟩ := mem_nhds_iff.mp hU
  have hpre : IsOpen ((fun p : Circle × E ↦ (p.1 : ℂ) • p.2) ⁻¹' U₀) :=
    hU₀_open.preimage hsmul
  have hslice : (Set.univ : Set Circle) ×ˢ ({(0 : E)} : Set E) ⊆
      (fun p : Circle × E ↦ (p.1 : ℂ) • p.2) ⁻¹' U₀ := by
    rintro ⟨c, y⟩ ⟨-, hy⟩
    rw [Set.mem_singleton_iff] at hy
    rw [Set.mem_preimage, hy, smul_zero]
    exact h0U₀
  obtain ⟨T, W, -, hWopen, hT, h0W, hTW⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hpre hslice
  have hW : W ∈ 𝓝 (0 : E) := hWopen.mem_nhds (h0W rfl)
  obtain ⟨V, hV, hVsub⟩ := hρ W hW
  refine ⟨V, hV, fun σ hσ x hx ↦ ?_⟩
  have hmem : (ω σ, ρ σ x) ∈ T ×ˢ W := ⟨hT (Set.mem_univ (ω σ)), hVsub σ hσ x hx⟩
  exact hU₀_sub (hTW hmem)

/-- Pullback of a continuous linear action `ρ` along a topological group automorphism
`α : G ≃ₜ* G`, sending `g` to `ρ (α g)`. -/
def compMulEquiv [TopologicalSpace G] (ρ : ContLinAction G E) (α : G ≃ₜ* G) :
    ContLinAction G E where
  toMonoidHom := ρ.toMonoidHom.comp α.toMulEquiv.toMonoidHom

@[simp]
theorem compMulEquiv_apply [TopologicalSpace G] (ρ : ContLinAction G E) (α : G ≃ₜ* G)
    (g : G) (x : E) :
    ρ.compMulEquiv α g x = ρ (α g) x :=
  rfl

/-- Pullback along a topological group automorphism preserves strong continuity. -/
theorem IsStronglyContinuous.compMulEquiv [TopologicalSpace G] {ρ : ContLinAction G E}
    (hρ : ρ.IsStronglyContinuous) (α : G ≃ₜ* G) :
    (ρ.compMulEquiv α).IsStronglyContinuous :=
  fun x ↦ (hρ x).comp α.continuous

/-- Pullback along a topological group automorphism preserves uniform continuity on preimages. -/
theorem IsUniformlyContinuousOn.compMulEquiv [TopologicalSpace G] {ρ : ContLinAction G E}
    {S : Set G} (hρ : ρ.IsUniformlyContinuousOn S) (α : G ≃ₜ* G) :
    (ρ.compMulEquiv α).IsUniformlyContinuousOn (α ⁻¹' S) := by
  intro U hU
  obtain ⟨V, hV, hVsub⟩ := hρ U hU
  exact ⟨V, hV, fun σ hσ x hx ↦ hVsub (α σ) hσ x hx⟩

end Operations

end ContLinAction

end SchwartzBruhat
