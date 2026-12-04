module

public import PaperLib.LowDimTopology.Heegaard.Splitting
public import PaperLib.Topology.SurfaceMappingClass.Defs
public import Mathlib.GroupTheory.SemidirectProduct

import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-!
# Goeritz and Extended Goeritz Groups of Heegaard Splittings

This module defines the Goeritz homeomorphism subgroup, extended Goeritz homeomorphism subgroup,
isotopy-to-identity subgroups, topological Goeritz group, and extended Goeritz group of an
arbitrary Heegaard splitting `s : TauCeti.HeegaardSplitting M`, together with their surface
restriction homomorphisms, outer fundamental-group representations, parity exact sequence,
semidirect product splittings along a handlebody-exchanging involution, and non-vacuity on the
genus-one Clifford splitting of the three-sphere.

## Main definitions

* `TauCeti.HeegaardSplitting.goeritzHomeoSubgroup`: self-homeomorphisms of `M` preserving both
  handlebodies `s.left` and `s.right` setwise.
* `TauCeti.HeegaardSplitting.extGoeritzHomeoSubgroup`: self-homeomorphisms of `M` either preserving
  both handlebodies or exchanging `s.left` and `s.right`.
* `TauCeti.HeegaardSplitting.extGoeritzParityHom`: the index-two parity homomorphism from
  `s.extGoeritzHomeoSubgroup` to `Multiplicative (ZMod 2)` when `s.left ≠ s.right`.
* `TauCeti.HeegaardSplitting.goeritzIsotopySubgroup`: elements of `s.goeritzHomeoSubgroup`
  isotopic to the identity through ambient isotopies preserving `s.left` and `s.right` at all
  times.
* `TauCeti.HeegaardSplitting.extGoeritzIsotopySubgroup`: elements of `s.extGoeritzHomeoSubgroup`
  isotopic to the identity through ambient isotopies preserving `s.surface` at all times.
* `TauCeti.HeegaardSplitting.GoeritzGroup`, `TauCeti.HeegaardSplitting.ExtGoeritzGroup`: the
  topological Goeritz and extended Goeritz groups as isotopy quotients.
* `TauCeti.HeegaardSplitting.goeritzToExtGoeritz`,
  `TauCeti.HeegaardSplitting.goeritzToMappingClassGroup`,
  `TauCeti.HeegaardSplitting.extGoeritzToMappingClassGroup`,
  `TauCeti.HeegaardSplitting.goeritzToOutFundamentalGroup`,
  `TauCeti.HeegaardSplitting.extGoeritzToOutFundamentalGroup`,
  `TauCeti.HeegaardSplitting.goeritzToSurfaceOutFundamentalGroup`,
  `TauCeti.HeegaardSplitting.extGoeritzToSurfaceOutFundamentalGroup`: canonical inclusion,
  Heegaard surface mapping-class restrictions, and outer fundamental-group actions.
* `TauCeti.HeegaardSplitting.extGoeritzHomeoSubgroupMulEquivSemidirect`,
  `TauCeti.HeegaardSplitting.extGoeritzGroupMulEquivSemidirect`: explicit semidirect product
  decompositions induced by a handlebody-swapping involution.
* `TauCeti.HeegaardSplitting.cliffordSwapHomeomorph`,
  `TauCeti.HeegaardSplitting.instNontrivialExtGoeritzGroupClifford`: explicit handlebody-swapping
  involution on `TauCeti.cliffordHeegaardSplitting` witnessing nontriviality of its extended
  Goeritz group.

## Main results

* `TauCeti.HeegaardSplitting.normal_goeritzHomeoSubgroup_comap` and
  `TauCeti.HeegaardSplitting.index_goeritzHomeoSubgroup_comap_le_two`: normality and index bound
  `≤ 2` of the Goeritz homeomorphism group inside the extended Goeritz homeomorphism group.
* `TauCeti.HeegaardSplitting.mem_goeritzIsotopySubgroup_iff_coe_mem_extGoeritzIsotopySubgroup`
  and `TauCeti.HeegaardSplitting.injective_goeritzToExtGoeritz`: every surface-preserving ambient
  isotopy preserves each handlebody at every time, yielding unconditional injectivity of
  `s.goeritzToExtGoeritz`.
* `TauCeti.HeegaardSplitting.extGoeritzGroupQuotientRangeMulEquiv`: exact index-two quotient
  `s.ExtGoeritzGroup ⧸ s.goeritzToExtGoeritz.range ≃* Multiplicative (ZMod 2)` whenever a
  handlebody-swapping homeomorphism exists.
-/

noncomputable section

public section

open Set Topology
open scoped unitInterval

namespace TauCeti.HeegaardSplitting

variable {M : Type*} [TopologicalSpace M] (s : HeegaardSplitting M)

private lemma homeo_mul_image (f g : M ≃ₜ M) (A : Set M) :
    (f * g) '' A = f '' (g '' A) := by
  ext y
  simp [Homeomorph.mul_apply]

private lemma homeomorph_trans_image {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : X ≃ₜ Y) (g : Y ≃ₜ Z) (A : Set X) :
    (f.trans g) '' A = g '' (f '' A) := by
  ext z
  simp [Homeomorph.trans_apply]

private lemma homeomorph_symm_image_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) (A : Set X) :
    f.symm '' (f '' A) = A := by
  ext x
  simp

private lemma homeo_inv_image_of_image_eq {f : M ≃ₜ M} {A B : Set M} (h : f '' A = B) :
    (f⁻¹ : M ≃ₜ M) '' B = A := by
  change f.symm '' B = A
  rw [← h, homeomorph_symm_image_image]

private lemma finalHomeomorph_eq_homeomorph_one (Φ : TauCeti.AmbientIsotopy M) :
    Φ.finalHomeomorph = Φ.homeomorph 1 := by
  ext y
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
    TauCeti.AmbientIsotopy.homeomorph_apply]

/-! ### 1. Goeritz and Extended Goeritz Homeomorphism Subgroups -/

/-- The Goeritz homeomorphism subgroup of a Heegaard splitting `s`, consisting of all
self-homeomorphisms of `M` preserving both handlebodies `s.left` and `s.right` setwise. -/
def goeritzHomeoSubgroup : Subgroup (M ≃ₜ M) where
  carrier := {f : M ≃ₜ M | f '' s.left = s.left ∧ f '' s.right = s.right}
  one_mem' := ⟨Set.image_id s.left, Set.image_id s.right⟩
  mul_mem' := by
    rintro f g ⟨hfl, hfr⟩ ⟨hgl, hgr⟩
    exact ⟨by rw [homeo_mul_image, hgl, hfl], by rw [homeo_mul_image, hgr, hfr]⟩
  inv_mem' := by
    rintro f ⟨hfl, hfr⟩
    exact ⟨homeo_inv_image_of_image_eq hfl, homeo_inv_image_of_image_eq hfr⟩

/-- Definitional unfolding of the carrier of `goeritzHomeoSubgroup`. -/
theorem goeritzHomeoSubgroup_def :
    (s.goeritzHomeoSubgroup : Set (M ≃ₜ M)) =
      {f : M ≃ₜ M | f '' s.left = s.left ∧ f '' s.right = s.right} := by rfl

/-- Membership criterion for `goeritzHomeoSubgroup`. -/
@[simp, grind =]
theorem mem_goeritzHomeoSubgroup_iff {f : M ≃ₜ M} :
    f ∈ s.goeritzHomeoSubgroup ↔ f '' s.left = s.left ∧ f '' s.right = s.right := Iff.rfl

/-- Every element of `s.goeritzHomeoSubgroup` maps `s.surface` onto `s.surface`. -/
theorem mapsTo_surface_of_mem_goeritzHomeoSubgroup {f : M ≃ₜ M}
    (hf : f ∈ s.goeritzHomeoSubgroup) : f '' s.surface = s.surface := by
  rw [s.surface_def, Set.image_inter f.injective, hf.1, hf.2]

/-- Reversing the order of the two handlebodies leaves `goeritzHomeoSubgroup` unchanged. -/
theorem goeritzHomeoSubgroup_symm : s.symm.goeritzHomeoSubgroup = s.goeritzHomeoSubgroup := by
  ext f
  simp only [mem_goeritzHomeoSubgroup_iff, symm_left, symm_right, and_comm]

/-- The extended Goeritz homeomorphism subgroup of a Heegaard splitting `s`, consisting of all
self-homeomorphisms of `M` that either preserve both handlebodies or exchange them. -/
def extGoeritzHomeoSubgroup : Subgroup (M ≃ₜ M) where
  carrier := {f : M ≃ₜ M |
    (f '' s.left = s.left ∧ f '' s.right = s.right) ∨
      (f '' s.left = s.right ∧ f '' s.right = s.left)}
  one_mem' := Or.inl ⟨Set.image_id s.left, Set.image_id s.right⟩
  mul_mem' := by
    rintro f g (⟨hfl, hfr⟩ | ⟨hfl, hfr⟩) (⟨hgl, hgr⟩ | ⟨hgl, hgr⟩)
    · exact Or.inl ⟨by rw [homeo_mul_image, hgl, hfl], by rw [homeo_mul_image, hgr, hfr]⟩
    · exact Or.inr ⟨by rw [homeo_mul_image, hgl, hfr], by rw [homeo_mul_image, hgr, hfl]⟩
    · exact Or.inr ⟨by rw [homeo_mul_image, hgl, hfl], by rw [homeo_mul_image, hgr, hfr]⟩
    · exact Or.inl ⟨by rw [homeo_mul_image, hgl, hfr], by rw [homeo_mul_image, hgr, hfl]⟩
  inv_mem' := by
    rintro f (⟨hfl, hfr⟩ | ⟨hfl, hfr⟩)
    · exact Or.inl ⟨homeo_inv_image_of_image_eq hfl, homeo_inv_image_of_image_eq hfr⟩
    · exact Or.inr ⟨homeo_inv_image_of_image_eq hfr, homeo_inv_image_of_image_eq hfl⟩

/-- Definitional unfolding of the carrier of `extGoeritzHomeoSubgroup`. -/
theorem extGoeritzHomeoSubgroup_def :
    (s.extGoeritzHomeoSubgroup : Set (M ≃ₜ M)) =
      {f : M ≃ₜ M | (f '' s.left = s.left ∧ f '' s.right = s.right) ∨
        (f '' s.left = s.right ∧ f '' s.right = s.left)} := by rfl

/-- Membership criterion for `extGoeritzHomeoSubgroup`. -/
@[simp, grind =]
theorem mem_extGoeritzHomeoSubgroup_iff {f : M ≃ₜ M} :
    f ∈ s.extGoeritzHomeoSubgroup ↔
      (f '' s.left = s.left ∧ f '' s.right = s.right) ∨
        (f '' s.left = s.right ∧ f '' s.right = s.left) := Iff.rfl

/-- `s.goeritzHomeoSubgroup` is a subgroup of `s.extGoeritzHomeoSubgroup`. -/
theorem goeritzHomeoSubgroup_le_extGoeritzHomeoSubgroup :
    s.goeritzHomeoSubgroup ≤ s.extGoeritzHomeoSubgroup :=
  fun _ hf ↦ Or.inl hf

/-- Every element of `s.extGoeritzHomeoSubgroup` maps `s.surface` onto `s.surface`. -/
theorem mapsTo_surface_of_mem_extGoeritzHomeoSubgroup {f : M ≃ₜ M}
    (hf : f ∈ s.extGoeritzHomeoSubgroup) : f '' s.surface = s.surface := by
  rcases hf with ⟨hfl, hfr⟩ | ⟨hfl, hfr⟩
  · rw [s.surface_def, Set.image_inter f.injective, hfl, hfr]
  · rw [s.surface_def, Set.image_inter f.injective, hfl, hfr, Set.inter_comm]

/-- Reversing the order of the two handlebodies leaves `extGoeritzHomeoSubgroup` unchanged. -/
theorem extGoeritzHomeoSubgroup_symm :
    s.symm.extGoeritzHomeoSubgroup = s.extGoeritzHomeoSubgroup := by
  ext f
  simp only [mem_extGoeritzHomeoSubgroup_iff, symm_left, symm_right]
  tauto

private lemma conj_slice_preserves_handles {g : M ≃ₜ M}
    (hg : g ∈ s.extGoeritzHomeoSubgroup) {h : M ≃ₜ M}
    (hh : h '' s.left = s.left ∧ h '' s.right = s.right) :
    (g * h * g⁻¹) '' s.left = s.left ∧ (g * h * g⁻¹) '' s.right = s.right := by
  rcases hg with ⟨hgl, hgr⟩ | ⟨hgl, hgr⟩
  · have hginvl : (g⁻¹ : M ≃ₜ M) '' s.left = s.left := homeo_inv_image_of_image_eq hgl
    have hginvr : (g⁻¹ : M ≃ₜ M) '' s.right = s.right := homeo_inv_image_of_image_eq hgr
    exact ⟨by rw [homeo_mul_image, homeo_mul_image, hginvl, hh.1, hgl],
      by rw [homeo_mul_image, homeo_mul_image, hginvr, hh.2, hgr]⟩
  · have hginvl : (g⁻¹ : M ≃ₜ M) '' s.left = s.right := homeo_inv_image_of_image_eq hgr
    have hginvr : (g⁻¹ : M ≃ₜ M) '' s.right = s.left := homeo_inv_image_of_image_eq hgl
    exact ⟨by rw [homeo_mul_image, homeo_mul_image, hginvl, hh.2, hgr],
      by rw [homeo_mul_image, homeo_mul_image, hginvr, hh.1, hgl]⟩

/-- `s.goeritzHomeoSubgroup` is a normal subgroup of `s.extGoeritzHomeoSubgroup`. -/
instance normal_goeritzHomeoSubgroup_comap :
    (s.goeritzHomeoSubgroup.comap s.extGoeritzHomeoSubgroup.subtype).Normal where
  conj_mem := by
    rintro f hf g
    change (g.1 * f.1 * g.1⁻¹) ∈ s.goeritzHomeoSubgroup
    exact conj_slice_preserves_handles s g.2 hf

/-- The handlebody-exchange parity homomorphism from `s.extGoeritzHomeoSubgroup` to
`Multiplicative (ZMod 2)`, sending handlebody-preserving homeomorphisms to `1` and
handlebody-exchanging homeomorphisms to `Multiplicative.ofAdd 1` whenever `s.left ≠ s.right`. -/
def extGoeritzParityHom (hne : s.left ≠ s.right) :
    s.extGoeritzHomeoSubgroup →* Multiplicative (ZMod 2) where
  toFun f :=
    if (f : M ≃ₜ M) '' s.left = s.left then 1 else Multiplicative.ofAdd (1 : ZMod 2)
  map_one' := by
    split_ifs with h
    · rfl
    · exact absurd (Set.image_id s.left) h
  map_mul' f g := by
    classical
    rcases f.2 with ⟨hfl, hfr⟩ | ⟨hfl, hfr⟩ <;>
      rcases g.2 with ⟨hgl, hgr⟩ | ⟨hgl, hgr⟩
    · have hfg : ((f * g : s.extGoeritzHomeoSubgroup) : M ≃ₜ M) '' s.left = s.left := by
        rw [Subgroup.coe_mul, homeo_mul_image, hgl, hfl]
      simp only [hfl, hgl, hfg, ↓reduceIte, mul_one]
    · have hgl_ne : ¬((g : M ≃ₜ M) '' s.left = s.left) := fun h ↦ hne (h.symm.trans hgl)
      have hfg : ((f * g : s.extGoeritzHomeoSubgroup) : M ≃ₜ M) '' s.left = s.right := by
        rw [Subgroup.coe_mul, homeo_mul_image, hgl, hfr]
      have hfg_ne : ¬(((f * g : s.extGoeritzHomeoSubgroup) : M ≃ₜ M) '' s.left = s.left) :=
        fun h ↦ hne (h.symm.trans hfg)
      simp only [hfl, hgl_ne, hfg_ne, ↓reduceIte, one_mul]
    · have hfl_ne : ¬((f : M ≃ₜ M) '' s.left = s.left) := fun h ↦ hne (h.symm.trans hfl)
      have hfg : ((f * g : s.extGoeritzHomeoSubgroup) : M ≃ₜ M) '' s.left = s.right := by
        rw [Subgroup.coe_mul, homeo_mul_image, hgl, hfl]
      have hfg_ne : ¬(((f * g : s.extGoeritzHomeoSubgroup) : M ≃ₜ M) '' s.left = s.left) :=
        fun h ↦ hne (h.symm.trans hfg)
      simp only [hfl_ne, hgl, hfg_ne, ↓reduceIte, mul_one]
    · have hfl_ne : ¬((f : M ≃ₜ M) '' s.left = s.left) := fun h ↦ hne (h.symm.trans hfl)
      have hgl_ne : ¬((g : M ≃ₜ M) '' s.left = s.left) := fun h ↦ hne (h.symm.trans hgl)
      have hfg : ((f * g : s.extGoeritzHomeoSubgroup) : M ≃ₜ M) '' s.left = s.left := by
        rw [Subgroup.coe_mul, homeo_mul_image, hgl, hfr]
      have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
        rw [← ofAdd_add]
        decide
      simp only [hfl_ne, hgl_ne, hfg, ↓reduceIte, h1]

/-- Definitional unfolding of `extGoeritzParityHom`. -/
theorem extGoeritzParityHom_def (hne : s.left ≠ s.right) (f : s.extGoeritzHomeoSubgroup) :
    s.extGoeritzParityHom hne f =
      if (f : M ≃ₜ M) '' s.left = s.left then 1 else Multiplicative.ofAdd (1 : ZMod 2) := by
  rfl

/-- Evaluation of `extGoeritzParityHom` on a handlebody-preserving homeomorphism. -/
@[simp]
theorem extGoeritzParityHom_apply_of_mem_goeritz (hne : s.left ≠ s.right)
    (f : s.extGoeritzHomeoSubgroup) (hf : (f : M ≃ₜ M) ∈ s.goeritzHomeoSubgroup) :
    s.extGoeritzParityHom hne f = 1 := by
  simp [extGoeritzParityHom_def, hf.1]

/-- Evaluation of `extGoeritzParityHom` on a handlebody-swapping homeomorphism. -/
@[simp]
theorem extGoeritzParityHom_apply_of_swap (hne : s.left ≠ s.right)
    (f : s.extGoeritzHomeoSubgroup) (hswap : (f : M ≃ₜ M) '' s.left = s.right) :
    s.extGoeritzParityHom hne f = Multiplicative.ofAdd (1 : ZMod 2) := by
  simp [extGoeritzParityHom_def, hswap, hne.symm]

/-- The kernel of `extGoeritzParityHom` is the Goeritz homeomorphism subgroup inside
`s.extGoeritzHomeoSubgroup`. -/
theorem ker_extGoeritzParityHom (hne : s.left ≠ s.right) :
    (s.extGoeritzParityHom hne).ker =
      s.goeritzHomeoSubgroup.comap s.extGoeritzHomeoSubgroup.subtype := by
  ext f
  rw [MonoidHom.mem_ker, Subgroup.mem_comap, Subgroup.coe_subtype,
    mem_goeritzHomeoSubgroup_iff, extGoeritzParityHom_def]
  split_ifs with hfl
  · refine ⟨fun _ ↦ ⟨hfl, ?_⟩, fun _ ↦ rfl⟩
    rcases f.2 with ⟨_, hfr⟩ | ⟨hswap, _⟩
    · exact hfr
    · exact False.elim (hne (hfl.symm.trans hswap))
  · refine ⟨fun h ↦ False.elim ?_, fun hf ↦ False.elim (hfl hf.1)⟩
    exact absurd (congrArg Multiplicative.toAdd h) (by decide)

/-- The Goeritz homeomorphism subgroup has index at most `2` inside `s.extGoeritzHomeoSubgroup`. -/
theorem index_goeritzHomeoSubgroup_comap_le_two :
    (s.goeritzHomeoSubgroup.comap s.extGoeritzHomeoSubgroup.subtype).index ≤ 2 := by
  by_cases hne : s.left ≠ s.right
  · rw [← s.ker_extGoeritzParityHom hne]
    calc (s.extGoeritzParityHom hne).ker.index
        = Nat.card (s.extGoeritzParityHom hne).range := Subgroup.index_ker _
      _ ≤ Nat.card (Multiplicative (ZMod 2)) := Finite.card_subtype_le _
      _ = 2 := by simp
  · push Not at hne
    have htop : s.goeritzHomeoSubgroup.comap s.extGoeritzHomeoSubgroup.subtype = ⊤ := by
      ext f
      simp only [Subgroup.mem_comap, Subgroup.coe_subtype, mem_goeritzHomeoSubgroup_iff,
        Subgroup.mem_top, iff_true]
      rcases f.2 with hf | hf
      · exact hf
      · exact ⟨by simpa [hne] using hf.1, by simpa [hne] using hf.2⟩
    simp [htop]

/-! ### 2. Isotopy Subgroups and Topological Goeritz Groups -/

/-- The isotopy-to-identity subgroup of `s.goeritzHomeoSubgroup`, consisting of Goeritz
homeomorphisms reachable from the identity through an ambient isotopy `Φ` whose time slices
`Φ.homeomorph t` preserve `s.left` and `s.right` for every `t : I`. -/
def goeritzIsotopySubgroup : Subgroup s.goeritzHomeoSubgroup where
  carrier := {f : s.goeritzHomeoSubgroup |
    ∃ Φ : TauCeti.AmbientIsotopy M,
      Φ.finalHomeomorph = f ∧
        ∀ t : I, Φ.homeomorph t '' s.left = s.left ∧ Φ.homeomorph t '' s.right = s.right}
  one_mem' := ⟨TauCeti.AmbientIsotopy.refl M, TauCeti.AmbientIsotopy.finalHomeomorph_refl,
    fun t ↦ by simp⟩
  mul_mem' := by
    rintro f g ⟨Φ, hΦ, hΦs⟩ ⟨Ψ, hΨ, hΨs⟩
    refine ⟨Ψ.trans Φ, ?_, fun t ↦ ?_⟩
    · rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans, hΦ, hΨ]
      rfl
    · rw [TauCeti.AmbientIsotopy.homeomorph_trans, homeomorph_trans_image,
        (hΨs t).1, (hΦs t).1, homeomorph_trans_image, (hΨs t).2, (hΦs t).2]
      exact ⟨rfl, rfl⟩
  inv_mem' := by
    rintro f ⟨Φ, hΦ, hΦs⟩
    refine ⟨Φ.symm, ?_, fun t ↦ ?_⟩
    · rw [TauCeti.AmbientIsotopy.finalHomeomorph_symm, hΦ]
      rfl
    · rw [TauCeti.AmbientIsotopy.homeomorph_symm]
      exact ⟨by rw [← (hΦs t).1, homeomorph_symm_image_image, (hΦs t).1],
        by rw [← (hΦs t).2, homeomorph_symm_image_image, (hΦs t).2]⟩

/-- Definitional unfolding of `goeritzIsotopySubgroup`. -/
theorem goeritzIsotopySubgroup_def :
    (s.goeritzIsotopySubgroup : Set s.goeritzHomeoSubgroup) =
      {f : s.goeritzHomeoSubgroup |
        ∃ Φ : TauCeti.AmbientIsotopy M,
          Φ.finalHomeomorph = f ∧
            ∀ t : I, Φ.homeomorph t '' s.left = s.left ∧ Φ.homeomorph t '' s.right = s.right} :=
  by rfl

/-- Membership criterion for `goeritzIsotopySubgroup`. -/
@[simp]
theorem mem_goeritzIsotopySubgroup_iff {f : s.goeritzHomeoSubgroup} :
    f ∈ s.goeritzIsotopySubgroup ↔
      ∃ Φ : TauCeti.AmbientIsotopy M,
        Φ.finalHomeomorph = f ∧
          ∀ t : I, Φ.homeomorph t '' s.left = s.left ∧ Φ.homeomorph t '' s.right = s.right :=
  Iff.rfl

/-- The isotopy-to-identity subgroup of `s.extGoeritzHomeoSubgroup`, consisting of extended Goeritz
homeomorphisms reachable from the identity through an ambient isotopy `Φ` whose time slices
preserve `s.surface` for every `t : I`. -/
def extGoeritzIsotopySubgroup : Subgroup s.extGoeritzHomeoSubgroup where
  carrier := {f : s.extGoeritzHomeoSubgroup |
    ∃ Φ : TauCeti.AmbientIsotopy M,
      Φ.finalHomeomorph = f ∧ ∀ t : I, Φ.homeomorph t '' s.surface = s.surface}
  one_mem' := ⟨TauCeti.AmbientIsotopy.refl M, TauCeti.AmbientIsotopy.finalHomeomorph_refl,
    fun t ↦ by simp⟩
  mul_mem' := by
    rintro f g ⟨Φ, hΦ, hΦs⟩ ⟨Ψ, hΨ, hΨs⟩
    refine ⟨Ψ.trans Φ, ?_, fun t ↦ ?_⟩
    · rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans, hΦ, hΨ]
      rfl
    · rw [TauCeti.AmbientIsotopy.homeomorph_trans, homeomorph_trans_image, hΨs t, hΦs t]
  inv_mem' := by
    rintro f ⟨Φ, hΦ, hΦs⟩
    refine ⟨Φ.symm, ?_, fun t ↦ ?_⟩
    · rw [TauCeti.AmbientIsotopy.finalHomeomorph_symm, hΦ]
      rfl
    · rw [TauCeti.AmbientIsotopy.homeomorph_symm, ← hΦs t, homeomorph_symm_image_image, hΦs t]

/-- Definitional unfolding of `extGoeritzIsotopySubgroup`. -/
theorem extGoeritzIsotopySubgroup_def :
    (s.extGoeritzIsotopySubgroup : Set s.extGoeritzHomeoSubgroup) =
      {f : s.extGoeritzHomeoSubgroup |
        ∃ Φ : TauCeti.AmbientIsotopy M,
          Φ.finalHomeomorph = f ∧ ∀ t : I, Φ.homeomorph t '' s.surface = s.surface} :=
  by rfl

/-- Membership criterion for `extGoeritzIsotopySubgroup`. -/
@[simp]
theorem mem_extGoeritzIsotopySubgroup_iff {f : s.extGoeritzHomeoSubgroup} :
    f ∈ s.extGoeritzIsotopySubgroup ↔
      ∃ Φ : TauCeti.AmbientIsotopy M,
        Φ.finalHomeomorph = f ∧ ∀ t : I, Φ.homeomorph t '' s.surface = s.surface :=
  Iff.rfl

/-- `s.goeritzIsotopySubgroup` is a normal subgroup of `s.goeritzHomeoSubgroup`. -/
instance normal_goeritzIsotopySubgroup : s.goeritzIsotopySubgroup.Normal where
  conj_mem := by
    rintro f ⟨Φ, hΦ, hΦs⟩ g
    refine ⟨Φ.conj g.1, ?_, fun t ↦ ?_⟩
    · rw [TauCeti.AmbientIsotopy.finalHomeomorph_conj, hΦ]
      rfl
    · rw [TauCeti.AmbientIsotopy.homeomorph_conj]
      exact conj_slice_preserves_handles s (s.goeritzHomeoSubgroup_le_extGoeritzHomeoSubgroup g.2)
        (hΦs t)

/-- `s.extGoeritzIsotopySubgroup` is a normal subgroup of `s.extGoeritzHomeoSubgroup`. -/
instance normal_extGoeritzIsotopySubgroup : s.extGoeritzIsotopySubgroup.Normal where
  conj_mem := by
    rintro f ⟨Φ, hΦ, hΦs⟩ g
    refine ⟨Φ.conj g.1, ?_, fun t ↦ ?_⟩
    · rw [TauCeti.AmbientIsotopy.finalHomeomorph_conj, hΦ]
      rfl
    · rw [TauCeti.AmbientIsotopy.homeomorph_conj]
      have hgs := s.mapsTo_surface_of_mem_extGoeritzHomeoSubgroup g.2
      have hginvs : (g.1⁻¹ : M ≃ₜ M) '' s.surface = s.surface := homeo_inv_image_of_image_eq hgs
      rw [homeo_mul_image, homeo_mul_image, hginvs, hΦs t, hgs]

private lemma interior_left_union_surface : interior s.left ∪ s.surface = s.left := by
  rw [← s.left_diff_surface_eq_interior_left, Set.sdiff_union_self,
    Set.union_eq_left.2 (s.surface_def ▸ Set.inter_subset_left)]

private lemma interior_right_union_surface : interior s.right ∪ s.surface = s.right := by
  rw [← s.right_diff_surface_eq_interior_right, Set.sdiff_union_self,
    Set.union_eq_left.2 (s.surface_def ▸ Set.inter_subset_right)]

private lemma interior_left_union_interior_right :
    interior s.left ∪ interior s.right = s.surfaceᶜ := by
  rw [s.interior_left_eq_compl_right, s.interior_right_eq_compl_left, ← Set.compl_inter,
    Set.inter_comm, ← s.surface_def]

private lemma image_interior_left_subset_of_surface_isotopy
    {Φ : TauCeti.AmbientIsotopy M} (hΦs : ∀ t : I, Φ.homeomorph t '' s.surface = s.surface)
    (t : I) : Φ.homeomorph t '' interior s.left ⊆ interior s.left := by
  rintro _ ⟨x, hx, rfl⟩
  let γ : I → M := fun τ ↦ Φ.toContinuousMap (τ, x)
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_sub : Set.range γ ⊆ interior s.left ∪ interior s.right := by
    rintro _ ⟨τ, rfl⟩
    rw [interior_left_union_interior_right s, Set.mem_compl_iff]
    intro hmem
    rw [← hΦs τ] at hmem
    rcases hmem with ⟨y, hy, hyx⟩
    have hyx' : (Φ.homeomorph τ) y = (Φ.homeomorph τ) x :=
      hyx.trans (TauCeti.AmbientIsotopy.homeomorph_apply Φ τ x).symm
    have hxy : x = y := ((Φ.homeomorph τ).injective hyx').symm
    have hnot : x ∉ s.surface := by
      rw [← s.left_diff_surface_eq_interior_left] at hx
      exact hx.2
    exact hnot (hxy ▸ hy)
  have hconn : IsConnected (Set.range γ) := isConnected_range hγ_cont
  have hsub_left : Set.range γ ⊆ interior s.left :=
    hconn.isPreconnected.subset_left_of_subset_union isOpen_interior isOpen_interior
      s.disjoint_interior_left_interior_right hγ_sub
      ⟨x, ⟨(0 : I), by simp [γ]⟩, hx⟩
  rw [TauCeti.AmbientIsotopy.homeomorph_apply]
  exact hsub_left ⟨t, rfl⟩

private lemma preserves_handles_of_surface_isotopy
    {Φ : TauCeti.AmbientIsotopy M} (hΦs : ∀ t : I, Φ.homeomorph t '' s.surface = s.surface)
    (t : I) : Φ.homeomorph t '' s.left = s.left ∧ Φ.homeomorph t '' s.right = s.right := by
  have hΦsymm : ∀ τ : I, Φ.symm.homeomorph τ '' s.surface = s.surface := by
    intro τ
    rw [TauCeti.AmbientIsotopy.homeomorph_symm, ← hΦs τ, homeomorph_symm_image_image, hΦs τ]
  have hint_left : Φ.homeomorph t '' interior s.left = interior s.left := by
    refine Set.Subset.antisymm (image_interior_left_subset_of_surface_isotopy s hΦs t) ?_
    have hback := image_interior_left_subset_of_surface_isotopy s hΦsymm t
    rw [TauCeti.AmbientIsotopy.homeomorph_symm] at hback
    intro x hx
    exact ⟨(Φ.homeomorph t).symm x, hback ⟨x, hx, rfl⟩, (Φ.homeomorph t).apply_symm_apply x⟩
  have hint_right : Φ.homeomorph t '' interior s.right = interior s.right := by
    have hsym := image_interior_left_subset_of_surface_isotopy s.symm
      (fun τ ↦ by rw [s.surface_symm]; exact hΦs τ) t
    rw [s.symm_left] at hsym
    have hsym_back := image_interior_left_subset_of_surface_isotopy s.symm
      (fun τ ↦ by
        rw [s.surface_symm, TauCeti.AmbientIsotopy.homeomorph_symm, ← hΦs τ,
          homeomorph_symm_image_image, hΦs τ]) t
    rw [s.symm_left, TauCeti.AmbientIsotopy.homeomorph_symm] at hsym_back
    refine Set.Subset.antisymm hsym ?_
    intro x hx
    exact ⟨(Φ.homeomorph t).symm x, hsym_back ⟨x, hx, rfl⟩, (Φ.homeomorph t).apply_symm_apply x⟩
  refine ⟨?_, ?_⟩
  · rw [← interior_left_union_surface s, Set.image_union, hint_left, hΦs t]
  · rw [← interior_right_union_surface s, Set.image_union, hint_right, hΦs t]

/-- Every element of `s.extGoeritzIsotopySubgroup` preserves both handlebodies `s.left` and
`s.right` setwise. -/
theorem mem_goeritzHomeoSubgroup_of_mem_extGoeritzIsotopySubgroup
    {f : s.extGoeritzHomeoSubgroup} (hf : f ∈ s.extGoeritzIsotopySubgroup) :
    (f : M ≃ₜ M) ∈ s.goeritzHomeoSubgroup := by
  obtain ⟨Φ, hΦ, hΦs⟩ := hf
  have h1 := preserves_handles_of_surface_isotopy s hΦs 1
  rw [← finalHomeomorph_eq_homeomorph_one Φ, hΦ] at h1
  exact h1

/-- No element of `s.extGoeritzHomeoSubgroup` that exchanges `s.left` and `s.right` can be
isotopic to the identity through `s.surface`-preserving homeomorphisms when `s.left ≠ s.right`. -/
theorem not_mem_extGoeritzIsotopySubgroup_of_swap (hne : s.left ≠ s.right)
    {f : s.extGoeritzHomeoSubgroup} (hswap : (f : M ≃ₜ M) '' s.left = s.right) :
    f ∉ s.extGoeritzIsotopySubgroup := by
  intro hf
  have hpres := s.mem_goeritzHomeoSubgroup_of_mem_extGoeritzIsotopySubgroup hf
  exact hne (hpres.1.symm.trans hswap)

/-- A Goeritz homeomorphism belongs to `s.goeritzIsotopySubgroup` if and only if its image in
`s.extGoeritzHomeoSubgroup` belongs to `s.extGoeritzIsotopySubgroup`. -/
theorem mem_goeritzIsotopySubgroup_iff_coe_mem_extGoeritzIsotopySubgroup
    (f : s.goeritzHomeoSubgroup) :
    f ∈ s.goeritzIsotopySubgroup ↔
      (Subgroup.inclusion s.goeritzHomeoSubgroup_le_extGoeritzHomeoSubgroup f) ∈
        s.extGoeritzIsotopySubgroup := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Φ, hΦ, hΦs⟩
    exact ⟨Φ, hΦ, fun t ↦ by
      rw [s.surface_def, Set.image_inter (Φ.homeomorph t).injective, (hΦs t).1, (hΦs t).2]⟩
  · rintro ⟨Φ, hΦ, hΦs⟩
    exact ⟨Φ, hΦ, preserves_handles_of_surface_isotopy s hΦs⟩

/-- The topological Goeritz group of a Heegaard splitting `s`, defined as the quotient of
`s.goeritzHomeoSubgroup` by `s.goeritzIsotopySubgroup`. -/
abbrev GoeritzGroup : Type _ :=
  s.goeritzHomeoSubgroup ⧸ s.goeritzIsotopySubgroup

/-- The topological extended Goeritz group of a Heegaard splitting `s`, defined as the quotient of
`s.extGoeritzHomeoSubgroup` by `s.extGoeritzIsotopySubgroup`. -/
abbrev ExtGoeritzGroup : Type _ :=
  s.extGoeritzHomeoSubgroup ⧸ s.extGoeritzIsotopySubgroup

/-- Canonical group homomorphism from `s.GoeritzGroup` to `s.ExtGoeritzGroup`. -/
def goeritzToExtGoeritz : s.GoeritzGroup →* s.ExtGoeritzGroup :=
  QuotientGroup.map s.goeritzIsotopySubgroup s.extGoeritzIsotopySubgroup
    (Subgroup.inclusion s.goeritzHomeoSubgroup_le_extGoeritzHomeoSubgroup)
    (fun f hf ↦ (s.mem_goeritzIsotopySubgroup_iff_coe_mem_extGoeritzIsotopySubgroup f).1 hf)

/-- Definitional unfolding of `goeritzToExtGoeritz`. -/
theorem goeritzToExtGoeritz_def :
    s.goeritzToExtGoeritz =
      QuotientGroup.map s.goeritzIsotopySubgroup s.extGoeritzIsotopySubgroup
        (Subgroup.inclusion s.goeritzHomeoSubgroup_le_extGoeritzHomeoSubgroup)
        (fun f hf ↦ (s.mem_goeritzIsotopySubgroup_iff_coe_mem_extGoeritzIsotopySubgroup f).1 hf) :=
  by rfl

/-- Evaluation of `goeritzToExtGoeritz` on a quotient class. -/
@[simp]
theorem goeritzToExtGoeritz_mk (f : s.goeritzHomeoSubgroup) :
    s.goeritzToExtGoeritz (QuotientGroup.mk f) =
      QuotientGroup.mk
        (Subgroup.inclusion s.goeritzHomeoSubgroup_le_extGoeritzHomeoSubgroup f) := by rfl

/-- The canonical homomorphism `s.goeritzToExtGoeritz : s.GoeritzGroup →* s.ExtGoeritzGroup` is
injective. -/
theorem injective_goeritzToExtGoeritz : Function.Injective s.goeritzToExtGoeritz := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
  rw [MonoidHom.mem_ker, goeritzToExtGoeritz_mk, QuotientGroup.eq_one_iff,
    ← s.mem_goeritzIsotopySubgroup_iff_coe_mem_extGoeritzIsotopySubgroup] at hx
  rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
  exact hx

/-! ### 3. Restriction to the Heegaard Surface and Outer Fundamental-Group Actions -/

private lemma mem_of_image_eq {f : M ≃ₜ M} {A : Set M} (hf : f '' A = A)
    {x : M} (hx : x ∈ A) : f x ∈ A := by
  rw [← hf]
  exact Set.mem_image_of_mem f hx

private lemma symm_mem_of_image_eq {f : M ≃ₜ M} {A : Set M} (hf : f '' A = A)
    {y : M} (hy : y ∈ A) : f.symm y ∈ A := by
  rw [← hf] at hy
  rcases hy with ⟨z, hz, rfl⟩
  rw [f.symm_apply_apply]
  exact hz

private lemma toContinuousMap_mem_of_image_eq (Φ : TauCeti.AmbientIsotopy M) (t : I) {A : Set M}
    (hΦs : Φ.homeomorph t '' A = A) {x : M} (hx : x ∈ A) :
    Φ.toContinuousMap (t, x) ∈ A := by
  rw [← TauCeti.AmbientIsotopy.homeomorph_apply]
  exact mem_of_image_eq hΦs hx

/-- Restriction of a homeomorphism preserving `s.surface` to a self-homeomorphism of `s.surface`. -/
def restrictSurfaceHomeo (f : M ≃ₜ M) (hf : f '' s.surface = s.surface) :
    s.surface ≃ₜ s.surface where
  toFun x := ⟨f x.1, mem_of_image_eq hf x.2⟩
  invFun y := ⟨f.symm y.1, symm_mem_of_image_eq hf y.2⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.1)
  right_inv y := Subtype.ext (f.apply_symm_apply y.1)
  continuous_toFun := Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (f.symm.continuous.comp continuous_subtype_val) _

/-- Evaluation of `restrictSurfaceHomeo` on a point of `s.surface`. -/
@[simp]
theorem coe_restrictSurfaceHomeo_apply (f : M ≃ₜ M) (hf : f '' s.surface = s.surface)
    (x : s.surface) :
    (s.restrictSurfaceHomeo f hf x : M) = f x.1 := by rfl

/-- Restriction of an `s.surface`-preserving ambient isotopy of `M` to an ambient isotopy of
`s.surface`. -/
def restrictSurfaceAmbientIsotopy
    {Φ : TauCeti.AmbientIsotopy M} (hΦs : ∀ t : I, Φ.homeomorph t '' s.surface = s.surface) :
    TauCeti.AmbientIsotopy s.surface where
  toContinuousMap :=
    ⟨fun p : I × s.surface ↦
      ⟨Φ.toContinuousMap (p.1, p.2.1), toContinuousMap_mem_of_image_eq Φ p.1 (hΦs p.1) p.2.2⟩,
      Continuous.subtype_mk
        (Φ.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
        _⟩
  isHomeomorph_total' := by
    have hΦsymm : ∀ t : I, Φ.symm.homeomorph t '' s.surface = s.surface := fun t ↦ by
      rw [TauCeti.AmbientIsotopy.homeomorph_symm, ← hΦs t, homeomorph_symm_image_image, hΦs t]
    let e : (I × s.surface) ≃ₜ (I × s.surface) :=
      { toFun := fun p ↦
          (p.1, ⟨Φ.toContinuousMap (p.1, p.2.1),
            toContinuousMap_mem_of_image_eq Φ p.1 (hΦs p.1) p.2.2⟩)
        invFun := fun p ↦
          (p.1, ⟨Φ.symm.toContinuousMap (p.1, p.2.1),
            toContinuousMap_mem_of_image_eq Φ.symm p.1 (hΦsymm p.1) p.2.2⟩)
        left_inv := fun p ↦ Prod.ext rfl (Subtype.ext (Φ.symm_apply_apply_slice p.1 p.2.1))
        right_inv := fun p ↦ Prod.ext rfl (Subtype.ext (Φ.apply_symm_apply_slice p.1 p.2.1))
        continuous_toFun :=
          Continuous.prodMk continuous_fst
            (Continuous.subtype_mk
              (Φ.continuous.comp
                (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _)
        continuous_invFun :=
          Continuous.prodMk continuous_fst
            (Continuous.subtype_mk
              (Φ.symm.continuous.comp
                (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _) }
    exact e.isHomeomorph
  map_zero_left' y := Subtype.ext (Φ.map_zero_left y.1)

/-- Restriction homomorphism from `s.extGoeritzHomeoSubgroup` to `s.surface ≃ₜ s.surface`. -/
def restrictSurfaceHomeoHom : s.extGoeritzHomeoSubgroup →* (s.surface ≃ₜ s.surface) where
  toFun f := s.restrictSurfaceHomeo f.1 (s.mapsTo_surface_of_mem_extGoeritzHomeoSubgroup f.2)
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- Definitional unfolding of `restrictSurfaceHomeoHom`. -/
theorem restrictSurfaceHomeoHom_def (f : s.extGoeritzHomeoSubgroup) :
    s.restrictSurfaceHomeoHom f =
      s.restrictSurfaceHomeo f.1 (s.mapsTo_surface_of_mem_extGoeritzHomeoSubgroup f.2) := by rfl

/-- Restriction homomorphism from the extended Goeritz group `s.ExtGoeritzGroup` to the extended
mapping class group `Homeomorph.MappingClassGroup s.surface` of the Heegaard surface. -/
def extGoeritzToMappingClassGroup :
    s.ExtGoeritzGroup →* Homeomorph.MappingClassGroup s.surface :=
  QuotientGroup.lift s.extGoeritzIsotopySubgroup
    ((Homeomorph.MappingClassGroup.mk).comp s.restrictSurfaceHomeoHom)
    (by
      rintro f ⟨Φ, hΦ, hΦs⟩
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Homeomorph.MappingClassGroup.mk_eq_one_iff]
      refine ⟨s.restrictSurfaceAmbientIsotopy hΦs, ?_⟩
      ext y
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
      change Φ.toContinuousMap (1, y.1) = (f : M ≃ₜ M) y.1
      rw [← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΦ])

/-- Definitional unfolding of `extGoeritzToMappingClassGroup`. -/
theorem extGoeritzToMappingClassGroup_def :
    s.extGoeritzToMappingClassGroup =
      QuotientGroup.lift s.extGoeritzIsotopySubgroup
        ((Homeomorph.MappingClassGroup.mk).comp s.restrictSurfaceHomeoHom)
        (by
          rintro f ⟨Φ, hΦ, hΦs⟩
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Homeomorph.MappingClassGroup.mk_eq_one_iff]
          refine ⟨s.restrictSurfaceAmbientIsotopy hΦs, ?_⟩
          ext y
          rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
          change Φ.toContinuousMap (1, y.1) = (f : M ≃ₜ M) y.1
          rw [← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply,
            hΦ]) := by rfl

/-- Evaluation of `extGoeritzToMappingClassGroup` on a quotient class. -/
@[simp]
theorem extGoeritzToMappingClassGroup_mk (f : s.extGoeritzHomeoSubgroup) :
    s.extGoeritzToMappingClassGroup (QuotientGroup.mk f) =
      Homeomorph.MappingClassGroup.mk (s.restrictSurfaceHomeoHom f) := by rfl

/-- Restriction homomorphism from the Goeritz group `s.GoeritzGroup` to the extended mapping
class group `Homeomorph.MappingClassGroup s.surface` of the Heegaard surface. -/
def goeritzToMappingClassGroup :
    s.GoeritzGroup →* Homeomorph.MappingClassGroup s.surface :=
  s.extGoeritzToMappingClassGroup.comp s.goeritzToExtGoeritz

/-- Definitional unfolding of `goeritzToMappingClassGroup`. -/
theorem goeritzToMappingClassGroup_def :
    s.goeritzToMappingClassGroup = s.extGoeritzToMappingClassGroup.comp s.goeritzToExtGoeritz :=
  by rfl

/-- Evaluation of `goeritzToMappingClassGroup` on a quotient class. -/
@[simp]
theorem goeritzToMappingClassGroup_mk (f : s.goeritzHomeoSubgroup) :
    s.goeritzToMappingClassGroup (QuotientGroup.mk f) =
      Homeomorph.MappingClassGroup.mk
        (s.restrictSurfaceHomeoHom
          (Subgroup.inclusion s.goeritzHomeoSubgroup_le_extGoeritzHomeoSubgroup f)) := by rfl

/-- Outer fundamental-group action of `s.ExtGoeritzGroup` on `FundamentalGroup s.surface x₀`. -/
def extGoeritzToSurfaceOutFundamentalGroup (x₀ : s.surface) [PathConnectedSpace s.surface] :
    s.ExtGoeritzGroup →* MulAut.OutAut (FundamentalGroup s.surface x₀) :=
  (Homeomorph.MappingClassGroup.toOutFundamentalGroup x₀).comp s.extGoeritzToMappingClassGroup

/-- Definitional unfolding of `extGoeritzToSurfaceOutFundamentalGroup`. -/
theorem extGoeritzToSurfaceOutFundamentalGroup_def (x₀ : s.surface) [PathConnectedSpace s.surface] :
    s.extGoeritzToSurfaceOutFundamentalGroup x₀ =
      (Homeomorph.MappingClassGroup.toOutFundamentalGroup x₀).comp
        s.extGoeritzToMappingClassGroup := by rfl

/-- Outer fundamental-group action of `s.GoeritzGroup` on `FundamentalGroup s.surface x₀`. -/
def goeritzToSurfaceOutFundamentalGroup (x₀ : s.surface) [PathConnectedSpace s.surface] :
    s.GoeritzGroup →* MulAut.OutAut (FundamentalGroup s.surface x₀) :=
  (Homeomorph.MappingClassGroup.toOutFundamentalGroup x₀).comp s.goeritzToMappingClassGroup

/-- Definitional unfolding of `goeritzToSurfaceOutFundamentalGroup`. -/
theorem goeritzToSurfaceOutFundamentalGroup_def (x₀ : s.surface) [PathConnectedSpace s.surface] :
    s.goeritzToSurfaceOutFundamentalGroup x₀ =
      (Homeomorph.MappingClassGroup.toOutFundamentalGroup x₀).comp
        s.goeritzToMappingClassGroup := by rfl

/-- Outer fundamental-group action of `s.ExtGoeritzGroup` on `FundamentalGroup M x₀`. -/
def extGoeritzToOutFundamentalGroup (x₀ : M) [PathConnectedSpace M] :
    s.ExtGoeritzGroup →* MulAut.OutAut (FundamentalGroup M x₀) :=
  QuotientGroup.lift s.extGoeritzIsotopySubgroup
    ((Homeomorph.toOutFundamentalGroupHom x₀).comp s.extGoeritzHomeoSubgroup.subtype)
    (by
      rintro f ⟨Φ, hΦ, _⟩
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype]
      exact Homeomorph.isotopyIdentitySubgroup_le_ker_toOutFundamentalGroupHom x₀
        ((Homeomorph.mem_isotopyIdentitySubgroup_iff).mpr ⟨Φ, hΦ⟩))

/-- Definitional unfolding of `extGoeritzToOutFundamentalGroup`. -/
theorem extGoeritzToOutFundamentalGroup_def (x₀ : M) [PathConnectedSpace M] :
    s.extGoeritzToOutFundamentalGroup x₀ =
      QuotientGroup.lift s.extGoeritzIsotopySubgroup
        ((Homeomorph.toOutFundamentalGroupHom x₀).comp s.extGoeritzHomeoSubgroup.subtype)
        (by
          rintro f ⟨Φ, hΦ, _⟩
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype]
          exact Homeomorph.isotopyIdentitySubgroup_le_ker_toOutFundamentalGroupHom x₀
            ((Homeomorph.mem_isotopyIdentitySubgroup_iff).mpr ⟨Φ, hΦ⟩)) := by rfl

/-- Evaluation of `extGoeritzToOutFundamentalGroup` on a quotient class. -/
@[simp]
theorem extGoeritzToOutFundamentalGroup_mk (x₀ : M) [PathConnectedSpace M]
    (f : s.extGoeritzHomeoSubgroup) :
    s.extGoeritzToOutFundamentalGroup x₀ (QuotientGroup.mk f) =
      Homeomorph.toOutFundamentalGroupHom x₀ (f : M ≃ₜ M) := by rfl

/-- Outer fundamental-group action of `s.GoeritzGroup` on `FundamentalGroup M x₀`. -/
def goeritzToOutFundamentalGroup (x₀ : M) [PathConnectedSpace M] :
    s.GoeritzGroup →* MulAut.OutAut (FundamentalGroup M x₀) :=
  (s.extGoeritzToOutFundamentalGroup x₀).comp s.goeritzToExtGoeritz

/-- Definitional unfolding of `goeritzToOutFundamentalGroup`. -/
theorem goeritzToOutFundamentalGroup_def (x₀ : M) [PathConnectedSpace M] :
    s.goeritzToOutFundamentalGroup x₀ =
      (s.extGoeritzToOutFundamentalGroup x₀).comp s.goeritzToExtGoeritz := by rfl

/-- Evaluation of `goeritzToOutFundamentalGroup` on a quotient class. -/
@[simp]
theorem goeritzToOutFundamentalGroup_mk (x₀ : M) [PathConnectedSpace M]
    (f : s.goeritzHomeoSubgroup) :
    s.goeritzToOutFundamentalGroup x₀ (QuotientGroup.mk f) =
      Homeomorph.toOutFundamentalGroupHom x₀ (f : M ≃ₜ M) := by rfl

/-! ### 4. Parity Exact Sequence and Semidirect Product Decompositions -/

/-- The handlebody-exchange parity homomorphism descended to `s.ExtGoeritzGroup` when
`s.left ≠ s.right`. -/
def extGoeritzGroupParityHom (hne : s.left ≠ s.right) :
    s.ExtGoeritzGroup →* Multiplicative (ZMod 2) :=
  QuotientGroup.lift s.extGoeritzIsotopySubgroup (s.extGoeritzParityHom hne)
    (fun f hf ↦ by
      rw [MonoidHom.mem_ker]
      exact s.extGoeritzParityHom_apply_of_mem_goeritz hne f
        (s.mem_goeritzHomeoSubgroup_of_mem_extGoeritzIsotopySubgroup hf))

/-- Definitional unfolding of `extGoeritzGroupParityHom`. -/
theorem extGoeritzGroupParityHom_def (hne : s.left ≠ s.right) :
    s.extGoeritzGroupParityHom hne =
      QuotientGroup.lift s.extGoeritzIsotopySubgroup (s.extGoeritzParityHom hne)
        (fun f hf ↦ by
          rw [MonoidHom.mem_ker]
          exact s.extGoeritzParityHom_apply_of_mem_goeritz hne f
            (s.mem_goeritzHomeoSubgroup_of_mem_extGoeritzIsotopySubgroup hf)) := by rfl

/-- Evaluation of `extGoeritzGroupParityHom` on a quotient class. -/
@[simp]
theorem extGoeritzGroupParityHom_mk (hne : s.left ≠ s.right) (f : s.extGoeritzHomeoSubgroup) :
    s.extGoeritzGroupParityHom hne (QuotientGroup.mk f) = s.extGoeritzParityHom hne f := by rfl

/-- The image of `s.goeritzToExtGoeritz` equals the kernel of `s.extGoeritzGroupParityHom hne`. -/
theorem range_goeritzToExtGoeritz_eq_ker_extGoeritzGroupParityHom (hne : s.left ≠ s.right) :
    s.goeritzToExtGoeritz.range = (s.extGoeritzGroupParityHom hne).ker := by
  ext x
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
  rw [MonoidHom.mem_range, MonoidHom.mem_ker, extGoeritzGroupParityHom_mk,
    ← MonoidHom.mem_ker, s.ker_extGoeritzParityHom hne, Subgroup.mem_comap, Subgroup.coe_subtype]
  refine ⟨?_, fun hf ↦ ⟨QuotientGroup.mk ⟨(f : M ≃ₜ M), hf⟩, ?_⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    rw [goeritzToExtGoeritz_mk, QuotientGroup.eq] at hy
    have hmul : ((g⁻¹ : s.goeritzHomeoSubgroup) : M ≃ₜ M) * (f : M ≃ₜ M) ∈
        s.goeritzHomeoSubgroup :=
      s.mem_goeritzHomeoSubgroup_of_mem_extGoeritzIsotopySubgroup hy
    have hfin := s.goeritzHomeoSubgroup.mul_mem g.2 hmul
    simpa [mul_assoc] using hfin
  · rw [goeritzToExtGoeritz_mk]
    rfl

/-- `s.goeritzToExtGoeritz.range` is normal in `s.ExtGoeritzGroup` whenever `s.left ≠ s.right`. -/
theorem normal_range_goeritzToExtGoeritz (hne : s.left ≠ s.right) :
    s.goeritzToExtGoeritz.range.Normal := by
  rw [s.range_goeritzToExtGoeritz_eq_ker_extGoeritzGroupParityHom hne]
  exact (s.extGoeritzGroupParityHom hne).normal_ker

/-- When `s.left ≠ s.right` and there exists a self-homeomorphism in `s.extGoeritzHomeoSubgroup`
exchanging `s.left` and `s.right`, the quotient `s.ExtGoeritzGroup ⧸ s.goeritzToExtGoeritz.range`
is canonically isomorphic to `Multiplicative (ZMod 2)`. -/
def extGoeritzGroupQuotientRangeMulEquiv (hne : s.left ≠ s.right)
    (hex : ∃ ε : s.extGoeritzHomeoSubgroup, (ε : M ≃ₜ M) '' s.left = s.right) :
    have : s.goeritzToExtGoeritz.range.Normal := s.normal_range_goeritzToExtGoeritz hne
    (s.ExtGoeritzGroup ⧸ s.goeritzToExtGoeritz.range) ≃* Multiplicative (ZMod 2) := by
  have : s.goeritzToExtGoeritz.range.Normal := s.normal_range_goeritzToExtGoeritz hne
  exact (QuotientGroup.quotientMulEquivOfEq
      (s.range_goeritzToExtGoeritz_eq_ker_extGoeritzGroupParityHom hne)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (s.extGoeritzGroupParityHom hne) (by
      intro z
      obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective z
      fin_cases a
      · exact ⟨1, map_one _⟩
      · obtain ⟨ε, hε⟩ := hex
        exact ⟨QuotientGroup.mk ε, s.extGoeritzParityHom_apply_of_swap hne ε hε⟩))

/-- Conjugation automorphism of `s.goeritzHomeoSubgroup` induced by
`ε : s.extGoeritzHomeoSubgroup`. -/
def conjByEpsHomeo (ε : s.extGoeritzHomeoSubgroup) :
    MulAut s.goeritzHomeoSubgroup where
  toFun g := ⟨ε.1 * g.1 * ε.1⁻¹, conj_slice_preserves_handles s ε.2 g.2⟩
  invFun g := ⟨ε.1⁻¹ * g.1 * ε.1, by
    simpa [inv_inv] using
      conj_slice_preserves_handles s (s.extGoeritzHomeoSubgroup.inv_mem ε.2) g.2⟩
  left_inv g := Subtype.ext <| by simp [mul_assoc]
  right_inv g := Subtype.ext <| by simp [mul_assoc]
  map_mul' g₁ g₂ := Subtype.ext <| by simp [mul_assoc]

/-- Definitional unfolding of `conjByEpsHomeo`. -/
theorem conjByEpsHomeo_apply (ε : s.extGoeritzHomeoSubgroup) (g : s.goeritzHomeoSubgroup) :
    (s.conjByEpsHomeo ε g : M ≃ₜ M) = ε.1 * g.1 * ε.1⁻¹ := by rfl

private lemma conjByEpsHomeo_involutive (ε : s.extGoeritzHomeoSubgroup) (hinv : ε * ε = 1)
    (g : s.goeritzHomeoSubgroup) :
    s.conjByEpsHomeo ε (s.conjByEpsHomeo ε g) = g := by
  have heps : ε.1 * ε.1 = 1 := congrArg Subtype.val hinv
  have heps_inv : ε.1⁻¹ = ε.1 := inv_eq_of_mul_eq_one_right heps
  apply Subtype.ext
  rw [conjByEpsHomeo_apply, conjByEpsHomeo_apply, heps_inv, mul_assoc, mul_assoc, heps,
    mul_one, ← mul_assoc, heps, one_mul]

/-- Conjugation action of `Multiplicative (ZMod 2)` on `s.goeritzHomeoSubgroup` induced by an
involution `ε : s.extGoeritzHomeoSubgroup`. -/
def zmod2ActionHomeo (ε : s.extGoeritzHomeoSubgroup) (hinv : ε * ε = 1) :
    Multiplicative (ZMod 2) →* MulAut s.goeritzHomeoSubgroup where
  toFun z := if Multiplicative.toAdd z = 0 then MulEquiv.refl _ else s.conjByEpsHomeo ε
  map_one' := by
    simp only [toAdd_one, ↓reduceIte]
    rfl
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective y
    rw [← ofAdd_add]
    simp only [toAdd_ofAdd]
    fin_cases a <;> fin_cases b
    · change (if (0 + 0 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsHomeo ε) =
        (if (0 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsHomeo ε) *
          (if (0 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsHomeo ε)
      simp only [add_zero, ↓reduceIte]
      rfl
    · change (if (0 + 1 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsHomeo ε) =
        (if (0 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsHomeo ε) *
          (if (1 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsHomeo ε)
      simp only [zero_add, one_ne_zero, ↓reduceIte]
      ext
      rfl
    · change (if (1 + 0 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsHomeo ε) =
        (if (1 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsHomeo ε) *
          (if (0 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsHomeo ε)
      simp only [add_zero, one_ne_zero, ↓reduceIte]
      ext
      rfl
    · change (if (1 + 1 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsHomeo ε) =
        (if (1 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsHomeo ε) *
          (if (1 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsHomeo ε)
      have hab : (1 + 1 : ZMod 2) = 0 := by decide
      simp only [hab, ↓reduceIte, one_ne_zero]
      apply MulEquiv.ext
      intro g
      exact (conjByEpsHomeo_involutive s ε hinv g).symm

/-- Definitional unfolding of `zmod2ActionHomeo`. -/
theorem zmod2ActionHomeo_def (ε : s.extGoeritzHomeoSubgroup) (hinv : ε * ε = 1)
    (z : Multiplicative (ZMod 2)) :
    s.zmod2ActionHomeo ε hinv z =
      if Multiplicative.toAdd z = 0 then MulEquiv.refl _ else s.conjByEpsHomeo ε := by rfl

private lemma map_conjByEpsHomeo_isotopy (ε : s.extGoeritzHomeoSubgroup) :
    s.goeritzIsotopySubgroup.map (s.conjByEpsHomeo ε).toMonoidHom = s.goeritzIsotopySubgroup := by
  ext g
  rw [Subgroup.mem_map]
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨f, ⟨Φ, hΦ, hΦs⟩, rfl⟩
    refine ⟨Φ.conj ε.1, ?_, fun t ↦ ?_⟩
    · rw [TauCeti.AmbientIsotopy.finalHomeomorph_conj, hΦ]
      rfl
    · rw [TauCeti.AmbientIsotopy.homeomorph_conj]
      exact conj_slice_preserves_handles s ε.2 (hΦs t)
  · obtain ⟨Φ, hΦ, hΦs⟩ := hg
    refine ⟨(s.conjByEpsHomeo ε).symm g, ⟨Φ.conj ε.1⁻¹, ?_, fun t ↦ ?_⟩,
      (s.conjByEpsHomeo ε).apply_symm_apply g⟩
    · rw [TauCeti.AmbientIsotopy.finalHomeomorph_conj, hΦ, inv_inv]
      rfl
    · rw [TauCeti.AmbientIsotopy.homeomorph_conj]
      exact conj_slice_preserves_handles s (s.extGoeritzHomeoSubgroup.inv_mem ε.2) (hΦs t)

/-- Conjugation automorphism of `s.GoeritzGroup` induced by `ε : s.extGoeritzHomeoSubgroup`. -/
def conjByEpsGroup (ε : s.extGoeritzHomeoSubgroup) : MulAut s.GoeritzGroup :=
  QuotientGroup.congr s.goeritzIsotopySubgroup s.goeritzIsotopySubgroup
    (s.conjByEpsHomeo ε) (map_conjByEpsHomeo_isotopy s ε)

/-- Evaluation of `conjByEpsGroup` on a quotient class. -/
@[simp]
theorem conjByEpsGroup_mk (ε : s.extGoeritzHomeoSubgroup) (g : s.goeritzHomeoSubgroup) :
    s.conjByEpsGroup ε (QuotientGroup.mk g) = QuotientGroup.mk (s.conjByEpsHomeo ε g) := by rfl

/-- Conjugation action of `Multiplicative (ZMod 2)` on `s.GoeritzGroup` induced by an involution
`ε : s.extGoeritzHomeoSubgroup`. -/
def zmod2ActionGoeritzGroup (ε : s.extGoeritzHomeoSubgroup) (hinv : ε * ε = 1) :
    Multiplicative (ZMod 2) →* MulAut s.GoeritzGroup where
  toFun z := if Multiplicative.toAdd z = 0 then MulEquiv.refl _ else s.conjByEpsGroup ε
  map_one' := by
    simp only [toAdd_one, ↓reduceIte]
    rfl
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective y
    rw [← ofAdd_add]
    simp only [toAdd_ofAdd]
    fin_cases a <;> fin_cases b
    · change (if (0 + 0 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsGroup ε) =
        (if (0 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsGroup ε) *
          (if (0 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsGroup ε)
      simp only [add_zero, ↓reduceIte]
      rfl
    · change (if (0 + 1 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsGroup ε) =
        (if (0 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsGroup ε) *
          (if (1 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsGroup ε)
      simp only [zero_add, one_ne_zero, ↓reduceIte]
      ext
      rfl
    · change (if (1 + 0 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsGroup ε) =
        (if (1 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsGroup ε) *
          (if (0 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsGroup ε)
      simp only [add_zero, one_ne_zero, ↓reduceIte]
      ext
      rfl
    · change (if (1 + 1 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsGroup ε) =
        (if (1 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsGroup ε) *
          (if (1 : ZMod 2) = 0 then MulEquiv.refl _ else s.conjByEpsGroup ε)
      have hab : (1 + 1 : ZMod 2) = 0 := by decide
      simp only [hab, ↓reduceIte, one_ne_zero]
      apply MulEquiv.ext
      intro u
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
      change QuotientGroup.mk g =
        s.conjByEpsGroup ε (s.conjByEpsGroup ε (QuotientGroup.mk g))
      rw [conjByEpsGroup_mk, conjByEpsGroup_mk, conjByEpsHomeo_involutive s ε hinv g]

/-- Definitional unfolding of `zmod2ActionGoeritzGroup`. -/
theorem zmod2ActionGoeritzGroup_def (ε : s.extGoeritzHomeoSubgroup) (hinv : ε * ε = 1)
    (z : Multiplicative (ZMod 2)) :
    s.zmod2ActionGoeritzGroup ε hinv z =
      if Multiplicative.toAdd z = 0 then MulEquiv.refl _ else s.conjByEpsGroup ε := by rfl

/-- Splitting homomorphism `Multiplicative (ZMod 2) →* s.extGoeritzHomeoSubgroup` induced by an
involution `ε : s.extGoeritzHomeoSubgroup`. -/
def zmod2SectionHomeo (ε : s.extGoeritzHomeoSubgroup) (hinv : ε * ε = 1) :
    Multiplicative (ZMod 2) →* s.extGoeritzHomeoSubgroup where
  toFun z := if Multiplicative.toAdd z = 0 then 1 else ε
  map_one' := by simp
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective y
    rw [← ofAdd_add]
    simp only [toAdd_ofAdd]
    fin_cases a <;> fin_cases b
    · change (if (0 + 0 : ZMod 2) = 0 then (1 : s.extGoeritzHomeoSubgroup) else ε) =
        (if (0 : ZMod 2) = 0 then 1 else ε) * (if (0 : ZMod 2) = 0 then 1 else ε)
      simp only [add_zero, ↓reduceIte, mul_one]
    · change (if (0 + 1 : ZMod 2) = 0 then (1 : s.extGoeritzHomeoSubgroup) else ε) =
        (if (0 : ZMod 2) = 0 then 1 else ε) * (if (1 : ZMod 2) = 0 then 1 else ε)
      simp only [zero_add, one_ne_zero, ↓reduceIte, one_mul]
    · change (if (1 + 0 : ZMod 2) = 0 then (1 : s.extGoeritzHomeoSubgroup) else ε) =
        (if (1 : ZMod 2) = 0 then 1 else ε) * (if (0 : ZMod 2) = 0 then 1 else ε)
      simp only [add_zero, one_ne_zero, ↓reduceIte, mul_one]
    · change (if (1 + 1 : ZMod 2) = 0 then (1 : s.extGoeritzHomeoSubgroup) else ε) =
        (if (1 : ZMod 2) = 0 then 1 else ε) * (if (1 : ZMod 2) = 0 then 1 else ε)
      have hab : (1 + 1 : ZMod 2) = 0 := by decide
      simp only [hab, ↓reduceIte, one_ne_zero, hinv]

/-- Definitional unfolding of `zmod2SectionHomeo`. -/
theorem zmod2SectionHomeo_def (ε : s.extGoeritzHomeoSubgroup) (hinv : ε * ε = 1)
    (z : Multiplicative (ZMod 2)) :
    s.zmod2SectionHomeo ε hinv z = if Multiplicative.toAdd z = 0 then 1 else ε := by rfl

/-- Explicit semidirect product decomposition
`s.extGoeritzHomeoSubgroup ≃* s.goeritzHomeoSubgroup ⋊[...] Multiplicative (ZMod 2)`
induced by a handlebody-swapping involution `ε`. -/
def extGoeritzHomeoSubgroupMulEquivSemidirect (hne : s.left ≠ s.right)
    (ε : s.extGoeritzHomeoSubgroup) (hswap : (ε : M ≃ₜ M) '' s.left = s.right)
    (hinv : ε * ε = 1) :
    s.extGoeritzHomeoSubgroup ≃*
      (s.goeritzHomeoSubgroup ⋊[s.zmod2ActionHomeo ε hinv] Multiplicative (ZMod 2)) :=
  (MulEquiv.ofBijective
    (SemidirectProduct.lift
      (Subgroup.inclusion s.goeritzHomeoSubgroup_le_extGoeritzHomeoSubgroup)
      (s.zmod2SectionHomeo ε hinv)
      (fun z ↦ by
        obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective z
        fin_cases a
        · apply MonoidHom.ext
          intro g
          apply Subtype.ext
          change ((s.zmod2ActionHomeo ε hinv (Multiplicative.ofAdd 0) g : s.goeritzHomeoSubgroup) :
            M ≃ₜ M) =
            ((s.zmod2SectionHomeo ε hinv (Multiplicative.ofAdd 0) : M ≃ₜ M) *
              (g : M ≃ₜ M) *
              (s.zmod2SectionHomeo ε hinv (Multiplicative.ofAdd 0) : M ≃ₜ M)⁻¹)
          simp only [zmod2ActionHomeo_def, zmod2SectionHomeo_def, toAdd_ofAdd, ↓reduceIte,
            MulEquiv.refl_apply, OneMemClass.coe_one, one_mul, inv_one, mul_one]
        · apply MonoidHom.ext
          intro g
          apply Subtype.ext
          change ((s.zmod2ActionHomeo ε hinv (Multiplicative.ofAdd 1) g : s.goeritzHomeoSubgroup) :
            M ≃ₜ M) =
            ((s.zmod2SectionHomeo ε hinv (Multiplicative.ofAdd 1) : M ≃ₜ M) *
              (g : M ≃ₜ M) *
              (s.zmod2SectionHomeo ε hinv (Multiplicative.ofAdd 1) : M ≃ₜ M)⁻¹)
          simp only [zmod2ActionHomeo_def, zmod2SectionHomeo_def, toAdd_ofAdd, one_ne_zero,
            ↓reduceIte, conjByEpsHomeo_apply]))
    ⟨by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro x hx
      rw [MonoidHom.mem_ker] at hx
      change Subgroup.inclusion s.goeritzHomeoSubgroup_le_extGoeritzHomeoSubgroup x.left *
        s.zmod2SectionHomeo ε hinv x.right = 1 at hx
      have hp := congrArg (s.extGoeritzParityHom hne) hx
      rw [map_mul, map_one,
        s.extGoeritzParityHom_apply_of_mem_goeritz hne _ x.left.2, one_mul] at hp
      have hx2 : x.right = 1 := by
        obtain ⟨a, ha⟩ := Multiplicative.ofAdd.surjective x.right
        rw [← ha] at hp ⊢
        fin_cases a
        · rfl
        · change s.extGoeritzParityHom hne (s.zmod2SectionHomeo ε hinv (Multiplicative.ofAdd 1)) = 1
            at hp
          simp only [zmod2SectionHomeo_def, toAdd_ofAdd, one_ne_zero, ↓reduceIte,
            s.extGoeritzParityHom_apply_of_swap hne ε hswap] at hp
          exact absurd (congrArg Multiplicative.toAdd hp) (by decide)
      have hx1 : x.left = 1 := by
        rw [hx2, map_one, mul_one] at hx
        exact Subgroup.inclusion_injective _ hx
      rw [Subgroup.mem_bot]
      exact SemidirectProduct.ext hx1 hx2,
    by
      intro y
      by_cases hy : s.extGoeritzParityHom hne y = 1
      · have hymem : (y : M ≃ₜ M) ∈ s.goeritzHomeoSubgroup := by
          have hker : y ∈ (s.extGoeritzParityHom hne).ker := hy
          rwa [s.ker_extGoeritzParityHom hne, Subgroup.mem_comap, Subgroup.coe_subtype] at hker
        refine ⟨SemidirectProduct.inl ⟨y.1, hymem⟩, ?_⟩
        simp only [SemidirectProduct.lift_inl]
        exact Subtype.ext rfl
      · have hpy : s.extGoeritzParityHom hne y = Multiplicative.ofAdd (1 : ZMod 2) := by
          obtain ⟨a, ha⟩ := Multiplicative.ofAdd.surjective (s.extGoeritzParityHom hne y)
          fin_cases a
          · exact False.elim (hy ha.symm)
          · exact ha.symm
        have hy_eps_ker : y * ε⁻¹ ∈ (s.extGoeritzParityHom hne).ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hpy,
            s.extGoeritzParityHom_apply_of_swap hne ε hswap, mul_inv_cancel]
        rw [s.ker_extGoeritzParityHom hne, Subgroup.mem_comap, Subgroup.coe_subtype] at hy_eps_ker
        refine ⟨⟨⟨(y * ε⁻¹).1, hy_eps_ker⟩, Multiplicative.ofAdd (1 : ZMod 2)⟩, ?_⟩
        change Subgroup.inclusion s.goeritzHomeoSubgroup_le_extGoeritzHomeoSubgroup
          ⟨(y * ε⁻¹).1, hy_eps_ker⟩ *
            s.zmod2SectionHomeo ε hinv (Multiplicative.ofAdd (1 : ZMod 2)) = y
        have hsec : s.zmod2SectionHomeo ε hinv (Multiplicative.ofAdd (1 : ZMod 2)) = ε := by
          simp [zmod2SectionHomeo_def]
        rw [hsec]
        exact inv_mul_cancel_right y ε⟩).symm

/-- Explicit semidirect product decomposition
`s.ExtGoeritzGroup ≃* s.GoeritzGroup ⋊[...] Multiplicative (ZMod 2)`
induced by a handlebody-swapping involution `ε`. -/
def extGoeritzGroupMulEquivSemidirect (hne : s.left ≠ s.right)
    (ε : s.extGoeritzHomeoSubgroup) (hswap : (ε : M ≃ₜ M) '' s.left = s.right)
    (hinv : ε * ε = 1) :
    s.ExtGoeritzGroup ≃*
      (s.GoeritzGroup ⋊[s.zmod2ActionGoeritzGroup ε hinv] Multiplicative (ZMod 2)) :=
  (MulEquiv.ofBijective
    (SemidirectProduct.lift
      s.goeritzToExtGoeritz
      ((QuotientGroup.mk' s.extGoeritzIsotopySubgroup).comp (s.zmod2SectionHomeo ε hinv))
      (fun z ↦ by
        obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective z
        fin_cases a
        · apply MonoidHom.ext
          intro u
          change s.goeritzToExtGoeritz
              (s.zmod2ActionGoeritzGroup ε hinv (Multiplicative.ofAdd 0) u) =
            QuotientGroup.mk' s.extGoeritzIsotopySubgroup
              (s.zmod2SectionHomeo ε hinv (Multiplicative.ofAdd 0)) *
              s.goeritzToExtGoeritz u *
              (QuotientGroup.mk' s.extGoeritzIsotopySubgroup
                (s.zmod2SectionHomeo ε hinv (Multiplicative.ofAdd 0)))⁻¹
          simp only [zmod2ActionGoeritzGroup_def, zmod2SectionHomeo_def, toAdd_ofAdd, ↓reduceIte,
            MulEquiv.refl_apply, map_one, one_mul, inv_one, mul_one]
        · apply MonoidHom.ext
          intro u
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
          change s.goeritzToExtGoeritz
              (s.zmod2ActionGoeritzGroup ε hinv (Multiplicative.ofAdd 1) (QuotientGroup.mk g)) =
            QuotientGroup.mk' s.extGoeritzIsotopySubgroup
              (s.zmod2SectionHomeo ε hinv (Multiplicative.ofAdd 1)) *
              s.goeritzToExtGoeritz (QuotientGroup.mk g) *
              (QuotientGroup.mk' s.extGoeritzIsotopySubgroup
                (s.zmod2SectionHomeo ε hinv (Multiplicative.ofAdd 1)))⁻¹
          simp only [zmod2ActionGoeritzGroup_def, zmod2SectionHomeo_def, toAdd_ofAdd, one_ne_zero,
            ↓reduceIte, conjByEpsGroup_mk, goeritzToExtGoeritz_mk]
          have heq :
              Subgroup.inclusion s.goeritzHomeoSubgroup_le_extGoeritzHomeoSubgroup
                (s.conjByEpsHomeo ε g) =
              ε * Subgroup.inclusion s.goeritzHomeoSubgroup_le_extGoeritzHomeoSubgroup g * ε⁻¹ := by
            ext
            simp [conjByEpsHomeo_apply, mul_assoc]
          exact congrArg (QuotientGroup.mk' s.extGoeritzIsotopySubgroup) heq))
    ⟨by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro x hx
      rw [MonoidHom.mem_ker] at hx
      change s.goeritzToExtGoeritz x.left *
        QuotientGroup.mk' s.extGoeritzIsotopySubgroup (s.zmod2SectionHomeo ε hinv x.right) = 1
        at hx
      have hp := congrArg (s.extGoeritzGroupParityHom hne) hx
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective x.left
      rw [← hg, goeritzToExtGoeritz_mk, map_mul, map_one,
        extGoeritzGroupParityHom_mk,
        s.extGoeritzParityHom_apply_of_mem_goeritz hne _ g.2, one_mul] at hp
      have hx2 : x.right = 1 := by
        obtain ⟨a, ha⟩ := Multiplicative.ofAdd.surjective x.right
        rw [← ha] at hp ⊢
        fin_cases a
        · rfl
        · change s.extGoeritzParityHom hne (s.zmod2SectionHomeo ε hinv (Multiplicative.ofAdd 1)) = 1
            at hp
          simp only [zmod2SectionHomeo_def, toAdd_ofAdd, one_ne_zero, ↓reduceIte,
            s.extGoeritzParityHom_apply_of_swap hne ε hswap] at hp
          exact absurd (congrArg Multiplicative.toAdd hp) (by decide)
      have hx1 : x.left = 1 := by
        rw [hx2, map_one, map_one, mul_one] at hx
        exact s.injective_goeritzToExtGoeritz (hx.trans (map_one _).symm)
      rw [Subgroup.mem_bot]
      exact SemidirectProduct.ext hx1 hx2,
    by
      intro y
      by_cases hy : s.extGoeritzGroupParityHom hne y = 1
      · have hymem : y ∈ s.goeritzToExtGoeritz.range := by
          rw [s.range_goeritzToExtGoeritz_eq_ker_extGoeritzGroupParityHom hne]
          exact hy
        obtain ⟨u, rfl⟩ := hymem
        refine ⟨SemidirectProduct.inl u, ?_⟩
        simp
      · have hpy : s.extGoeritzGroupParityHom hne y = Multiplicative.ofAdd (1 : ZMod 2) := by
          obtain ⟨a, ha⟩ := Multiplicative.ofAdd.surjective (s.extGoeritzGroupParityHom hne y)
          fin_cases a
          · exact False.elim (hy ha.symm)
          · exact ha.symm
        let εbar : s.ExtGoeritzGroup := QuotientGroup.mk ε
        have hy_eps : y * εbar⁻¹ ∈ s.goeritzToExtGoeritz.range := by
          rw [s.range_goeritzToExtGoeritz_eq_ker_extGoeritzGroupParityHom hne,
            MonoidHom.mem_ker, map_mul, map_inv, hpy]
          simp [εbar, s.extGoeritzParityHom_apply_of_swap hne ε hswap]
        obtain ⟨u, hu⟩ := hy_eps
        refine ⟨⟨u, Multiplicative.ofAdd (1 : ZMod 2)⟩, ?_⟩
        change s.goeritzToExtGoeritz u *
          QuotientGroup.mk' s.extGoeritzIsotopySubgroup
            (s.zmod2SectionHomeo ε hinv (Multiplicative.ofAdd (1 : ZMod 2))) = y
        have hsec : s.zmod2SectionHomeo ε hinv (Multiplicative.ofAdd (1 : ZMod 2)) = ε := by
          simp [zmod2SectionHomeo_def]
        rw [hsec, hu]
        exact inv_mul_cancel_right y εbar⟩).symm

/-! ### 5. Non-Vacuity Witness on the Clifford Splitting of the Three-Sphere -/

/-- The coordinate-exchange involution on the unit three-sphere of `WithLp 2 (ℂ × ℂ)` that
exchanges the two solid tori of `TauCeti.cliffordHeegaardSplitting`. -/
def cliffordSwapHomeomorph :
    Metric.sphere (0 : WithLp 2 (ℂ × ℂ)) 1 ≃ₜ Metric.sphere (0 : WithLp 2 (ℂ × ℂ)) 1 :=
  (IsometryEquiv.withLpProdComm 2 ℂ ℂ).toHomeomorph.subtype fun x ↦ by
    simp only [mem_sphere_zero_iff_norm, IsometryEquiv.coe_toHomeomorph,
      (IsometryEquiv.withLpProdComm 2 ℂ ℂ).isometry.norm_map_of_map_zero (by simp)]

/-- Definitional unfolding of `cliffordSwapHomeomorph`. -/
theorem cliffordSwapHomeomorph_def :
    cliffordSwapHomeomorph =
      (IsometryEquiv.withLpProdComm 2 ℂ ℂ).toHomeomorph.subtype fun x ↦ by
        simp only [mem_sphere_zero_iff_norm, IsometryEquiv.coe_toHomeomorph,
          (IsometryEquiv.withLpProdComm 2 ℂ ℂ).isometry.norm_map_of_map_zero (by simp)] :=
  by rfl

/-- Coordinate action of `cliffordSwapHomeomorph` on `WithLp 2 (ℂ × ℂ)`. -/
@[simp]
theorem coe_cliffordSwapHomeomorph_apply
    (x : Metric.sphere (0 : WithLp 2 (ℂ × ℂ)) 1) :
    (cliffordSwapHomeomorph x : WithLp 2 (ℂ × ℂ)) =
      WithLp.toLp 2 ((x : WithLp 2 (ℂ × ℂ)).snd, (x : WithLp 2 (ℂ × ℂ)).fst) := by rfl

/-- `cliffordSwapHomeomorph` is an involution:
`cliffordSwapHomeomorph * cliffordSwapHomeomorph = 1`. -/
theorem cliffordSwapHomeomorph_mul_self :
    cliffordSwapHomeomorph * cliffordSwapHomeomorph = 1 := by
  ext x
  rfl

/-- `cliffordSwapHomeomorph` maps `TauCeti.cliffordHeegaardSplitting.left` onto
`TauCeti.cliffordHeegaardSplitting.right`. -/
theorem cliffordSwapHomeomorph_image_left :
    cliffordSwapHomeomorph '' TauCeti.cliffordHeegaardSplitting.left =
      TauCeti.cliffordHeegaardSplitting.right := by
  ext x
  simp only [Set.mem_image, cliffordHeegaardSplitting_left, cliffordHeegaardSplitting_right,
    Set.mem_ofPred_eq]
  refine ⟨?_, fun hx ↦ ⟨cliffordSwapHomeomorph x, by simpa using hx, ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · ext
    rfl

/-- `cliffordSwapHomeomorph` maps `TauCeti.cliffordHeegaardSplitting.right` onto
`TauCeti.cliffordHeegaardSplitting.left`. -/
theorem cliffordSwapHomeomorph_image_right :
    cliffordSwapHomeomorph '' TauCeti.cliffordHeegaardSplitting.right =
      TauCeti.cliffordHeegaardSplitting.left := by
  ext x
  simp only [Set.mem_image, cliffordHeegaardSplitting_left, cliffordHeegaardSplitting_right,
    Set.mem_ofPred_eq]
  refine ⟨?_, fun hx ↦ ⟨cliffordSwapHomeomorph x, by simpa using hx, ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · ext
    rfl

/-- The two solid tori of `TauCeti.cliffordHeegaardSplitting` are distinct subsets of `S³`. -/
theorem cliffordLeft_ne_right :
    TauCeti.cliffordHeegaardSplitting.left ≠ TauCeti.cliffordHeegaardSplitting.right := by
  intro heq
  let p₀ : Metric.sphere (0 : WithLp 2 (ℂ × ℂ)) 1 :=
    ⟨WithLp.toLp 2 ((0 : ℂ), (1 : ℂ)), by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖WithLp.toLp 2 ((0 : ℂ), (1 : ℂ))‖ ^ 2 = 1 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : ℂ), (1 : ℂ)))]⟩
  have hp₀L : p₀ ∈ TauCeti.cliffordHeegaardSplitting.left := by
    simp [cliffordHeegaardSplitting_left, p₀]
  rw [heq, cliffordHeegaardSplitting_right, Set.mem_ofPred_eq] at hp₀L
  simp [p₀] at hp₀L
  linarith

/-- `cliffordSwapHomeomorph` bundled as an element of
`TauCeti.cliffordHeegaardSplitting.extGoeritzHomeoSubgroup`. -/
def cliffordSwap : TauCeti.cliffordHeegaardSplitting.extGoeritzHomeoSubgroup :=
  ⟨cliffordSwapHomeomorph,
    TauCeti.cliffordHeegaardSplitting.mem_extGoeritzHomeoSubgroup_iff.mpr
      (Or.inr ⟨cliffordSwapHomeomorph_image_left, cliffordSwapHomeomorph_image_right⟩)⟩

/-- Definitional unfolding of `cliffordSwap`. -/
theorem cliffordSwap_def :
    cliffordSwap =
      ⟨cliffordSwapHomeomorph,
        TauCeti.cliffordHeegaardSplitting.mem_extGoeritzHomeoSubgroup_iff.mpr
          (Or.inr ⟨cliffordSwapHomeomorph_image_left, cliffordSwapHomeomorph_image_right⟩)⟩ :=
  by rfl

/-- `cliffordSwap` is an involution in
`TauCeti.cliffordHeegaardSplitting.extGoeritzHomeoSubgroup`. -/
theorem cliffordSwap_mul_self : cliffordSwap * cliffordSwap = 1 :=
  Subtype.ext cliffordSwapHomeomorph_mul_self

/-- The extended Goeritz group of the genus-one Clifford splitting of the three-sphere is
nontrivial, witnessed by the handlebody-exchanging involution `cliffordSwap`. -/
instance instNontrivialExtGoeritzGroupClifford :
    Nontrivial TauCeti.cliffordHeegaardSplitting.ExtGoeritzGroup where
  exists_pair_ne := by
    refine ⟨QuotientGroup.mk cliffordSwap, 1, fun h ↦ ?_⟩
    have hp := congrArg
      (TauCeti.cliffordHeegaardSplitting.extGoeritzGroupParityHom cliffordLeft_ne_right) h
    rw [extGoeritzGroupParityHom_mk, map_one,
      TauCeti.cliffordHeegaardSplitting.extGoeritzParityHom_apply_of_swap
        cliffordLeft_ne_right cliffordSwap cliffordSwapHomeomorph_image_left] at hp
    exact absurd (congrArg Multiplicative.toAdd hp) (by decide)

end TauCeti.HeegaardSplitting
