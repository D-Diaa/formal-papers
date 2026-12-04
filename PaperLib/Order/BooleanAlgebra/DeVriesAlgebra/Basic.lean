module

public import PaperLib.Order.BooleanAlgebra.ContactAlgebra.Basic
public import PaperLib.Topology.Baire.RegularOpen
public import PaperLib.Topology.Sets.RegularClosed

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# De Vries Algebras, Contact Bridges, and Regular Open Models

This module develops **De Vries algebras** (compingent Boolean algebras, de Vries 1962), their
bidirectional correspondence with **Boolean contact algebras**, structure-preserving embeddings and
isomorphisms, and their canonical topological realization on the complete Boolean algebra
`TopologicalSpace.RegularOpen X` of regular open subsets of a $\kappa$-normal weakly regular
space.

## Main declarations

- `PaperLib.Order.DeVries.IsDeVriesRelation`, `PaperLib.Order.DeVries.isDeVriesRelation_def`,
  `PaperLib.Order.DeVries.isDeVriesRelation_iff`: axiomatization `(DV1)`–`(DV7)` of the well-inside
  relation $x \ll y$ on a Boolean algebra `B`, together with derived calculus (`bot_wellInside`,
  `wellInside_top`, `wellInside_trans`, `wellInside_mono_left`, `wellInside_mono_right`,
  `sup_wellInside`, `wellInside_inf_left_right`, `wellInside_sdiff`, `wellInside_compl_iff`) and
  transport along order isomorphisms (`PaperLib.Order.DeVries.isDeVriesRelation_of_orderIso`).
- `PaperLib.BooleanContactAlgebra.wellInsideOfContact`,
  `PaperLib.BooleanContactAlgebra.wellInsideOfContact_def`,
  `PaperLib.BooleanContactAlgebra.wellInsideOfContact_iff`,
  `PaperLib.Order.DeVries.contactOfWellInside`,
  `PaperLib.Order.DeVries.contactOfWellInside_def`,
  `PaperLib.Order.DeVries.contactOfWellInside_iff`,
  `PaperLib.BooleanContactAlgebra.isDeVriesRelation_wellInsideOfContact`,
  `PaperLib.Order.DeVries.isContactRelation_contactOfWellInside_of_axioms`,
  `PaperLib.Order.DeVries.instIsContactRelationContactOfWellInside`,
  `PaperLib.Order.DeVries.wellInsideOfContact_contactOfWellInside`,
  `PaperLib.Order.DeVries.contactOfWellInside_wellInsideOfContact`:
  duality between contact relations $x \mathbin{\mathsf{C}} y$ and well-inside relations
  $x \ll y \iff \neg(x \mathbin{\mathsf{C}} y^c)$.
- `PaperLib.Order.DeVries.DeVriesEmbedding`, `PaperLib.Order.DeVries.DeVriesEmbedding.IsDense`,
  `PaperLib.Order.DeVries.DeVriesIso`, `PaperLib.Order.DeVries.DeVriesIso.toContactIso`,
  `PaperLib.BooleanContactAlgebra.ContactIso.toDeVriesIso`:
  De Vries embeddings, dense De Vries embeddings, De Vries isomorphisms, and contact-isomorphism
  equivalences.
- `PaperLib.TopologicalSpace.IsKappaNormalSpace`,
  `PaperLib.TopologicalSpace.isKappaNormalSpace_iff`,
  `PaperLib.TopologicalSpace.isKappaNormalSpace_iff_regularOpen_interpolation`,
  `PaperLib.TopologicalSpace.instIsKappaNormalSpaceOfNormalSpace`:
  Ščepin's $\kappa$-normality (separation of disjoint regular closed sets by disjoint open sets),
  its regular-open interpolation characterization, and instantiation from `NormalSpace`.
- `PaperLib.TopologicalSpace.IsWeaklyRegularSpace`,
  `PaperLib.TopologicalSpace.isWeaklyRegularSpace_iff`,
  `PaperLib.TopologicalSpace.IsWeaklyRegularSpace.exists_regularOpen_closure_subset`,
  `PaperLib.TopologicalSpace.isWeaklyRegularSpace_iff_regularOpen`,
  `PaperLib.TopologicalSpace.instIsWeaklyRegularSpaceOfRegularSpace`:
  weak regularity, its regular-open characterization on semiregular spaces, and instantiation from
  `RegularSpace`.
- `PaperLib.TopologicalSpace.RegularOpen.wellInside`,
  `PaperLib.TopologicalSpace.RegularOpen.wellInside_iff`,
  `PaperLib.TopologicalSpace.RegularOpen.instIsDeVriesRelation`:
  the canonical well-inside relation $U \ll V \iff \overline{U} \subseteq V$ on `RegularOpen X`,
  forming a De Vries algebra whenever `X` is $\kappa$-normal and weakly regular.
- Positive and sharpness witnesses:
  `PaperLib.TopologicalSpace.RegularOpen.isDeVriesRelation_real`,
  `PaperLib.TopologicalSpace.RegularOpen.wellInside_Ioo_real`,
  `PaperLib.TopologicalSpace.threePointKappaTopology`,
  `PaperLib.TopologicalSpace.not_isWeaklyRegularSpace_prop_and_regularOpen_holds`.
-/

public section

namespace PaperLib.Order.DeVries

/-! ### Axioms and calculus of De Vries relations -/

section Axioms

/-- A binary relation `wellInside` ($x \ll y$) on a Boolean algebra `B` is a **De Vries relation**
(or **compingent relation**) if it satisfies the seven De Vries axioms:
- `(DV1)` `⊤ ≪ ⊤`;
- `(DV2)` `x ≪ y → x ≤ y`;
- `(DV3)` `x ≤ y → y ≪ z → z ≤ w → x ≪ w`;
- `(DV4)` `x ≪ y → x ≪ z → x ≪ y ⊓ z`;
- `(DV5)` `x ≪ y → yᶜ ≪ xᶜ`;
- `(DV6)` `x ≪ y → ∃ z, x ≪ z ∧ z ≪ y`;
- `(DV7)` `x ≠ ⊥ → ∃ y, y ≠ ⊥ ∧ y ≪ x`. -/
class IsDeVriesRelation {B : Type*} [BooleanAlgebra B] (wellInside : B → B → Prop) : Prop where
  /-- `(DV1)`: `⊤` is well-inside `⊤`. -/
  top_wellInside_top : wellInside ⊤ ⊤
  /-- `(DV2)`: `x ≪ y` implies `x ≤ y`. -/
  le_of_wellInside : ∀ ⦃x y : B⦄, wellInside x y → x ≤ y
  /-- `(DV3)`: `wellInside` is antitone on the left and monotone on the right. -/
  wellInside_of_le_of_wellInside_of_le :
    ∀ ⦃x y z w : B⦄, x ≤ y → wellInside y z → z ≤ w → wellInside x w
  /-- `(DV4)`: `wellInside` distributes over binary meets on the right. -/
  wellInside_inf : ∀ ⦃x y z : B⦄, wellInside x y → wellInside x z → wellInside x (y ⊓ z)
  /-- `(DV5)`: `wellInside` reverses arguments under Boolean complementation. -/
  wellInside_compl : ∀ ⦃x y : B⦄, wellInside x y → wellInside yᶜ xᶜ
  /-- `(DV6)`: dense interpolation for `wellInside`. -/
  exists_wellInside_between :
    ∀ ⦃x y : B⦄, wellInside x y → ∃ z : B, wellInside x z ∧ wellInside z y
  /-- `(DV7)`: every nonzero element dominates a nonzero element well-inside it. -/
  exists_ne_bot_wellInside : ∀ ⦃x : B⦄, x ≠ ⊥ → ∃ y : B, y ≠ ⊥ ∧ wellInside y x

/-- Definitional characterization of `PaperLib.Order.DeVries.IsDeVriesRelation`. -/
theorem isDeVriesRelation_def {B : Type*} [BooleanAlgebra B] (wellInside : B → B → Prop) :
    IsDeVriesRelation wellInside ↔
      wellInside ⊤ ⊤ ∧
      (∀ ⦃x y : B⦄, wellInside x y → x ≤ y) ∧
      (∀ ⦃x y z w : B⦄, x ≤ y → wellInside y z → z ≤ w → wellInside x w) ∧
      (∀ ⦃x y z : B⦄, wellInside x y → wellInside x z → wellInside x (y ⊓ z)) ∧
      (∀ ⦃x y : B⦄, wellInside x y → wellInside yᶜ xᶜ) ∧
      (∀ ⦃x y : B⦄, wellInside x y → ∃ z : B, wellInside x z ∧ wellInside z y) ∧
      (∀ ⦃x : B⦄, x ≠ ⊥ → ∃ y : B, y ≠ ⊥ ∧ wellInside y x) :=
  ⟨fun h ↦ ⟨h.top_wellInside_top, h.le_of_wellInside, h.wellInside_of_le_of_wellInside_of_le,
      h.wellInside_inf, h.wellInside_compl, h.exists_wellInside_between,
      h.exists_ne_bot_wellInside⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Explicit characterization of `PaperLib.Order.DeVries.IsDeVriesRelation` via `(DV1)`–`(DV7)`. -/
@[grind =]
theorem isDeVriesRelation_iff {B : Type*} [BooleanAlgebra B] (wellInside : B → B → Prop) :
    IsDeVriesRelation wellInside ↔
      wellInside ⊤ ⊤ ∧
      (∀ ⦃x y : B⦄, wellInside x y → x ≤ y) ∧
      (∀ ⦃x y z w : B⦄, x ≤ y → wellInside y z → z ≤ w → wellInside x w) ∧
      (∀ ⦃x y z : B⦄, wellInside x y → wellInside x z → wellInside x (y ⊓ z)) ∧
      (∀ ⦃x y : B⦄, wellInside x y → wellInside yᶜ xᶜ) ∧
      (∀ ⦃x y : B⦄, wellInside x y → ∃ z : B, wellInside x z ∧ wellInside z y) ∧
      (∀ ⦃x : B⦄, x ≠ ⊥ → ∃ y : B, y ≠ ⊥ ∧ wellInside y x) :=
  isDeVriesRelation_def wellInside

end Axioms

section Calculus

variable {B : Type*} [BooleanAlgebra B] {wellInside : B → B → Prop} [IsDeVriesRelation wellInside]

/-- `(DV1)`: `⊤` is well-inside `⊤`. -/
theorem top_wellInside_top : wellInside ⊤ ⊤ :=
  IsDeVriesRelation.top_wellInside_top

/-- `(DV2)`: if `x` is well-inside `y`, then `x ≤ y`. -/
theorem le_of_wellInside ⦃x y : B⦄ (h : wellInside x y) : x ≤ y :=
  IsDeVriesRelation.le_of_wellInside h

/-- `(DV3)`: mixed monotonicity `x ≤ y → y ≪ z → z ≤ w → x ≪ w`. -/
theorem wellInside_of_le_of_wellInside_of_le ⦃x y z w : B⦄
    (hxy : x ≤ y) (hyz : wellInside y z) (hzw : z ≤ w) : wellInside x w :=
  IsDeVriesRelation.wellInside_of_le_of_wellInside_of_le hxy hyz hzw

/-- `(DV4)`: right meet distributivity `x ≪ y → x ≪ z → x ≪ y ⊓ z`. -/
theorem wellInside_inf ⦃x y z : B⦄ (hxy : wellInside x y) (hxz : wellInside x z) :
    wellInside x (y ⊓ z) :=
  IsDeVriesRelation.wellInside_inf hxy hxz

/-- `(DV5)`: complement contraposition `x ≪ y → yᶜ ≪ xᶜ`. -/
theorem wellInside_compl ⦃x y : B⦄ (hxy : wellInside x y) : wellInside yᶜ xᶜ :=
  IsDeVriesRelation.wellInside_compl hxy

/-- `(DV6)`: dense interpolation `x ≪ y → ∃ z, x ≪ z ∧ z ≪ y`. -/
theorem exists_wellInside_between ⦃x y : B⦄ (hxy : wellInside x y) :
    ∃ z : B, wellInside x z ∧ wellInside z y :=
  IsDeVriesRelation.exists_wellInside_between hxy

/-- `(DV7)`: density of nonzero well-inside elements `x ≠ ⊥ → ∃ y, y ≠ ⊥ ∧ y ≪ x`. -/
theorem exists_ne_bot_wellInside ⦃x : B⦄ (hx : x ≠ ⊥) :
    ∃ y : B, y ≠ ⊥ ∧ wellInside y x :=
  IsDeVriesRelation.exists_ne_bot_wellInside hx

/-- Every element `x : B` is well-inside `⊤`. -/
theorem wellInside_top (x : B) : wellInside x ⊤ :=
  wellInside_of_le_of_wellInside_of_le le_top top_wellInside_top le_rfl

/-- `⊥` is well-inside every element `x : B`. -/
theorem bot_wellInside (x : B) : wellInside ⊥ x := by
  have h1 : wellInside xᶜ ⊤ :=
    wellInside_of_le_of_wellInside_of_le le_top top_wellInside_top le_rfl
  have h2 : wellInside (⊤ : B)ᶜ xᶜᶜ := wellInside_compl h1
  simpa only [compl_top, compl_compl] using h2

/-- Transitivity of `wellInside`: `x ≪ y → y ≪ z → x ≪ z`. -/
theorem wellInside_trans {x y z : B} (hxy : wellInside x y) (hyz : wellInside y z) :
    wellInside x z :=
  wellInside_of_le_of_wellInside_of_le (le_of_wellInside hxy) hyz le_rfl

/-- Left antitonicity of `wellInside`: `x ≤ y → y ≪ z → x ≪ z`. -/
theorem wellInside_mono_left {x y z : B} (hxy : x ≤ y) (hyz : wellInside y z) :
    wellInside x z :=
  wellInside_of_le_of_wellInside_of_le hxy hyz le_rfl

/-- Right monotonicity of `wellInside`: `x ≪ y → y ≤ z → x ≪ z`. -/
theorem wellInside_mono_right {x y z : B} (hxy : wellInside x y) (hyz : y ≤ z) :
    wellInside x z :=
  wellInside_of_le_of_wellInside_of_le le_rfl hxy hyz

/-- Complement contraposition equivalence: `x ≪ y ↔ yᶜ ≪ xᶜ`. -/
theorem wellInside_compl_iff {x y : B} : wellInside x y ↔ wellInside yᶜ xᶜ :=
  ⟨fun h ↦ wellInside_compl h, fun h ↦ by simpa only [compl_compl] using wellInside_compl h⟩

/-- Left join distributivity: `x ≪ z → y ≪ z → x ⊔ y ≪ z`. -/
theorem sup_wellInside {x y z : B} (hxz : wellInside x z) (hyz : wellInside y z) :
    wellInside (x ⊔ y) z := by
  have hinf : wellInside zᶜ (xᶜ ⊓ yᶜ) :=
    wellInside_inf (wellInside_compl hxz) (wellInside_compl hyz)
  rw [← compl_sup] at hinf
  exact wellInside_compl_iff.mpr hinf

/-- Meet compatibility in both arguments: `x ≪ u → y ≪ v → x ⊓ y ≪ u ⊓ v`. -/
theorem wellInside_inf_left_right {x y u v : B} (hxu : wellInside x u) (hyv : wellInside y v) :
    wellInside (x ⊓ y) (u ⊓ v) :=
  wellInside_inf (wellInside_mono_left inf_le_left hxu) (wellInside_mono_left inf_le_right hyv)

/-- Relative difference compatibility: `x ≪ u → v ≪ y → x \ y ≪ u \ v`. -/
theorem wellInside_sdiff {x y u v : B} (hxu : wellInside x u) (hvy : wellInside v y) :
    wellInside (x \ y) (u \ v) := by
  rw [sdiff_eq, sdiff_eq]
  exact wellInside_inf_left_right hxu (wellInside_compl hvy)

end Calculus

section OrderIsoTransport

/-- Transporting a De Vries relation along an order isomorphism `B₁ ≃o B₂` of Boolean algebras. -/
theorem isDeVriesRelation_of_orderIso {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    {wellInside : B₁ → B₁ → Prop} [IsDeVriesRelation wellInside] (e : B₁ ≃o B₂) :
    IsDeVriesRelation (fun x y : B₂ ↦ wellInside (e.symm x) (e.symm y)) where
  top_wellInside_top := by
    rw [map_top]
    exact top_wellInside_top (wellInside := wellInside)
  le_of_wellInside {x y} h := (map_le_map_iff e.symm).mp (le_of_wellInside h)
  wellInside_of_le_of_wellInside_of_le {x y z w} hxy hyz hzw :=
    wellInside_of_le_of_wellInside_of_le
      ((map_le_map_iff e.symm).mpr hxy) hyz ((map_le_map_iff e.symm).mpr hzw)
  wellInside_inf {x y z} hxy hxz := by
    rw [map_inf]
    exact wellInside_inf hxy hxz
  wellInside_compl {x y} hxy := by
    rw [map_compl', map_compl']
    exact wellInside_compl hxy
  exists_wellInside_between {x y} hxy := by
    obtain ⟨w, hxw, hwy⟩ := exists_wellInside_between hxy
    refine ⟨e w, ?_, ?_⟩ <;> simpa only [e.symm_apply_apply]
  exists_ne_bot_wellInside {x} hx := by
    have hsx : e.symm x ≠ ⊥ := fun h ↦
      hx (e.symm.injective (h.trans (map_bot e.symm).symm))
    obtain ⟨w, hw, hwx⟩ := exists_ne_bot_wellInside (wellInside := wellInside) hsx
    refine ⟨e w, fun h ↦ hw (e.injective (h.trans (map_bot e).symm)), ?_⟩
    simpa only [e.symm_apply_apply] using hwx

end OrderIsoTransport

end PaperLib.Order.DeVries

/-! ### Bridges between Boolean contact algebras and De Vries algebras -/

namespace PaperLib.BooleanContactAlgebra

section ContactToDeVries

/-- The well-inside relation `x ≪ y` induced by a binary relation `C` on a Boolean algebra `B`:
`x ≪ y ↔ ¬ C x yᶜ`. -/
@[expose] def wellInsideOfContact {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) (x y : B) :
    Prop :=
  ¬ C x yᶜ

/-- Definitional equality for `PaperLib.BooleanContactAlgebra.wellInsideOfContact`. -/
lemma wellInsideOfContact_def {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) (x y : B) :
    wellInsideOfContact C x y = (¬ C x yᶜ) := rfl

/-- Characterization of `wellInsideOfContact C x y` as `¬ C x yᶜ`. -/
@[simp, grind =]
lemma wellInsideOfContact_iff {B : Type*} [BooleanAlgebra B] {C : B → B → Prop} {x y : B} :
    wellInsideOfContact C x y ↔ ¬ C x yᶜ := Iff.rfl

variable {B : Type*} [BooleanAlgebra B] {C : B → B → Prop} [IsContactRelation C]

/-- `(DV1)` for `wellInsideOfContact C`: `⊤ ≪ ⊤`. -/
theorem top_wellInsideOfContact_top : wellInsideOfContact C ⊤ ⊤ := by
  rw [wellInsideOfContact_iff, compl_top]
  exact not_contact_bot_right ⊤

/-- `(DV2)` for `wellInsideOfContact C`: `x ≪ y → x ≤ y`. -/
theorem le_of_wellInsideOfContact ⦃x y : B⦄ (h : wellInsideOfContact C x y) : x ≤ y := by
  rw [wellInsideOfContact_iff] at h
  rw [← sdiff_eq_bot_iff, sdiff_eq]
  by_contra hne
  exact h (contact_of_inf_ne_bot hne)

/-- `(DV3)` for `wellInsideOfContact C`: `x ≤ y → y ≪ z → z ≤ w → x ≪ w`. -/
theorem wellInsideOfContact_mono ⦃x y z w : B⦄
    (hxy : x ≤ y) (hyz : wellInsideOfContact C y z) (hzw : z ≤ w) :
    wellInsideOfContact C x w := by
  rw [wellInsideOfContact_iff] at hyz ⊢
  exact fun hxw ↦ hyz (contact_mono hxw hxy (compl_le_compl hzw))

/-- `(DV4)` for `wellInsideOfContact C`: `x ≪ y → x ≪ z → x ≪ y ⊓ z`. -/
theorem wellInsideOfContact_inf ⦃x y z : B⦄
    (hxy : wellInsideOfContact C x y) (hxz : wellInsideOfContact C x z) :
    wellInsideOfContact C x (y ⊓ z) := by
  rw [wellInsideOfContact_iff] at hxy hxz ⊢
  rw [compl_inf, contact_sup_right_iff (C := C)]
  exact not_or.mpr ⟨hxy, hxz⟩

/-- `(DV5)` for `wellInsideOfContact C`: `x ≪ y → yᶜ ≪ xᶜ`. -/
theorem wellInsideOfContact_compl ⦃x y : B⦄ (hxy : wellInsideOfContact C x y) :
    wellInsideOfContact C yᶜ xᶜ := by
  rw [wellInsideOfContact_iff] at hxy ⊢
  rw [compl_compl]
  exact fun hyx ↦ hxy (contact_symm hyx)

/-- Whenever `[IsContactRelation C]` satisfies the interpolation axiom `(DV6)` and the density
axiom `(DV7)`, `wellInsideOfContact C` is a De Vries relation. -/
theorem isDeVriesRelation_wellInsideOfContact
    (h6 : ∀ ⦃x y : B⦄, wellInsideOfContact C x y →
      ∃ z : B, wellInsideOfContact C x z ∧ wellInsideOfContact C z y)
    (h7 : ∀ ⦃x : B⦄, x ≠ ⊥ → ∃ y : B, y ≠ ⊥ ∧ wellInsideOfContact C y x) :
    PaperLib.Order.DeVries.IsDeVriesRelation (wellInsideOfContact C) where
  top_wellInside_top := top_wellInsideOfContact_top
  le_of_wellInside := le_of_wellInsideOfContact
  wellInside_of_le_of_wellInside_of_le := wellInsideOfContact_mono
  wellInside_inf := wellInsideOfContact_inf
  wellInside_compl := wellInsideOfContact_compl
  exists_wellInside_between := h6
  exists_ne_bot_wellInside := h7

end ContactToDeVries

end PaperLib.BooleanContactAlgebra

namespace PaperLib.Order.DeVries

section DeVriesToContact

/-- The contact relation `C x y` induced by a binary relation `wellInside` on a Boolean algebra
`B`: `C x y ↔ ¬ wellInside x yᶜ`. -/
@[expose] def contactOfWellInside {B : Type*} [BooleanAlgebra B] (wellInside : B → B → Prop)
    (x y : B) : Prop :=
  ¬ wellInside x yᶜ

/-- Definitional equality for `PaperLib.Order.DeVries.contactOfWellInside`. -/
lemma contactOfWellInside_def {B : Type*} [BooleanAlgebra B]
    (wellInside : B → B → Prop) (x y : B) :
    contactOfWellInside wellInside x y = (¬ wellInside x yᶜ) := rfl

/-- Characterization of `contactOfWellInside wellInside x y` as `¬ wellInside x yᶜ`. -/
@[simp, grind =]
lemma contactOfWellInside_iff {B : Type*} [BooleanAlgebra B]
    {wellInside : B → B → Prop} {x y : B} :
    contactOfWellInside wellInside x y ↔ ¬ wellInside x yᶜ := Iff.rfl

/-- Any binary relation satisfying the first five De Vries axioms `(DV1)`–`(DV5)` induces a
Boolean contact relation via `contactOfWellInside`. -/
theorem isContactRelation_contactOfWellInside_of_axioms {B : Type*} [BooleanAlgebra B]
    {wellInside : B → B → Prop}
    (h1 : wellInside ⊤ ⊤)
    (h2 : ∀ ⦃x y : B⦄, wellInside x y → x ≤ y)
    (h3 : ∀ ⦃x y z w : B⦄, x ≤ y → wellInside y z → z ≤ w → wellInside x w)
    (h4 : ∀ ⦃x y z : B⦄, wellInside x y → wellInside x z → wellInside x (y ⊓ z))
    (h5 : ∀ ⦃x y : B⦄, wellInside x y → wellInside yᶜ xᶜ) :
    PaperLib.BooleanContactAlgebra.IsContactRelation (contactOfWellInside wellInside) where
  contact_bot_left x := by
    rw [contactOfWellInside_iff, not_not]
    have hxt : wellInside xᶜᶜ ⊤ := h3 le_top h1 le_rfl
    have hbx : wellInside (⊤ : B)ᶜ xᶜᶜᶜ := h5 hxt
    simpa only [compl_top, compl_compl] using hbx
  contact_self_of_ne_bot {x} hx := by
    rw [contactOfWellInside_iff]
    intro hxx
    apply hx
    rw [← le_bot_iff, ← inf_compl_self x]
    exact le_inf le_rfl (h2 hxx)
  contact_symm {x y} hxy := by
    rw [contactOfWellInside_iff] at hxy ⊢
    intro hyx
    exact hxy (by simpa only [compl_compl] using h5 hyx)
  contact_mono_right {x y z} hxy hyz := by
    rw [contactOfWellInside_iff] at hxy ⊢
    intro hxz
    exact hxy (h3 le_rfl hxz (compl_le_compl hyz))
  contact_sup_right {x y z} hxyz := by
    rw [contactOfWellInside_iff] at hxyz
    by_contra hnot
    rw [not_or, contactOfWellInside_iff, contactOfWellInside_iff, not_not, not_not] at hnot
    exact hxyz (by rw [compl_sup]; exact h4 hnot.1 hnot.2)

/-- Every De Vries relation on `B` induces a Boolean contact relation `contactOfWellInside`. -/
instance instIsContactRelationContactOfWellInside {B : Type*} [BooleanAlgebra B]
    {wellInside : B → B → Prop} [IsDeVriesRelation wellInside] :
    PaperLib.BooleanContactAlgebra.IsContactRelation (contactOfWellInside wellInside) :=
  isContactRelation_contactOfWellInside_of_axioms
    top_wellInside_top le_of_wellInside wellInside_of_le_of_wellInside_of_le
    wellInside_inf wellInside_compl

/-- Round-trip identity: `wellInsideOfContact (contactOfWellInside wellInside) = wellInside`. -/
@[simp, grind =]
theorem wellInsideOfContact_contactOfWellInside {B : Type*} [BooleanAlgebra B]
    (wellInside : B → B → Prop) :
    PaperLib.BooleanContactAlgebra.wellInsideOfContact (contactOfWellInside wellInside) =
      wellInside := by
  ext x y
  simp

/-- Round-trip identity: `contactOfWellInside (wellInsideOfContact C) = C`. -/
@[simp, grind =]
theorem contactOfWellInside_wellInsideOfContact {B : Type*} [BooleanAlgebra B]
    (C : B → B → Prop) :
    contactOfWellInside (PaperLib.BooleanContactAlgebra.wellInsideOfContact C) = C := by
  ext x y
  simp

end DeVriesToContact

/-! ### De Vries embeddings and isomorphisms -/

/-- A **De Vries embedding** between `(B₁, wellInside₁)` and `(B₂, wellInside₂)` is an order
embedding `B₁ ↪o B₂` preserving the Boolean operations `⊥, ⊤, ⊓, ⊔, (·)ᶜ` and preserving and
reflecting the well-inside relation. -/
@[ext]
structure DeVriesEmbedding {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    (wellInside₁ : B₁ → B₁ → Prop) (wellInside₂ : B₂ → B₂ → Prop) extends B₁ ↪o B₂ where
  /-- Preservation of `⊥`. -/
  map_bot' : toFun ⊥ = ⊥
  /-- Preservation of `⊤`. -/
  map_top' : toFun ⊤ = ⊤
  /-- Preservation of binary meets `⊓`. -/
  map_inf' : ∀ x y : B₁, toFun (x ⊓ y) = toFun x ⊓ toFun y
  /-- Preservation of binary joins `⊔`. -/
  map_sup' : ∀ x y : B₁, toFun (x ⊔ y) = toFun x ⊔ toFun y
  /-- Preservation of complements `(·)ᶜ`. -/
  map_compl' : ∀ x : B₁, toFun xᶜ = (toFun x)ᶜ
  /-- Preservation and reflection of the well-inside relation. -/
  map_wellInside_iff' : ∀ {x y : B₁}, wellInside₁ x y ↔ wellInside₂ (toFun x) (toFun y)

namespace DeVriesEmbedding

section Core

variable {B₁ B₂ B₃ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂] [BooleanAlgebra B₃]
  {wellInside₁ : B₁ → B₁ → Prop} {wellInside₂ : B₂ → B₂ → Prop}
  {wellInside₃ : B₃ → B₃ → Prop}

/-- `FunLike` instance for De Vries embeddings. -/
instance instFunLike : FunLike (DeVriesEmbedding wellInside₁ wellInside₂) B₁ B₂ where
  coe f := f.toRelEmbedding
  coe_injective f₁ f₂ h := by
    cases f₁
    cases f₂
    congr
    exact DFunLike.coe_injective h

/-- `OrderHomClass` instance for De Vries embeddings. -/
instance instOrderHomClass : OrderHomClass (DeVriesEmbedding wellInside₁ wellInside₂) B₁ B₂ where
  map_rel f _ _ h := f.toRelEmbedding.map_rel_iff.mpr h

/-- Underlying order embedding `B₁ ↪o B₂` of a De Vries embedding. -/
@[expose] def toOrderEmbedding (f : DeVriesEmbedding wellInside₁ wellInside₂) : B₁ ↪o B₂ :=
  f.toRelEmbedding

/-- Definitional equality for `DeVriesEmbedding.toOrderEmbedding`. -/
lemma toOrderEmbedding_def (f : DeVriesEmbedding wellInside₁ wellInside₂) :
    f.toOrderEmbedding = f.toRelEmbedding := rfl

/-- Coercion of `f.toRelEmbedding` agrees with `⇑f`. -/
@[simp, grind =]
lemma coe_toRelEmbedding (f : DeVriesEmbedding wellInside₁ wellInside₂) :
    ⇑f.toRelEmbedding = f := rfl

/-- Coercion of `f.toOrderEmbedding` agrees with `⇑f`. -/
@[simp, grind =]
lemma coe_toOrderEmbedding (f : DeVriesEmbedding wellInside₁ wellInside₂) :
    ⇑f.toOrderEmbedding = f := rfl

/-- Every De Vries embedding preserves `⊥`. -/
@[simp, grind =]
theorem map_bot (f : DeVriesEmbedding wellInside₁ wellInside₂) : f ⊥ = ⊥ :=
  f.map_bot'

/-- Every De Vries embedding preserves `⊤`. -/
@[simp, grind =]
theorem map_top (f : DeVriesEmbedding wellInside₁ wellInside₂) : f ⊤ = ⊤ :=
  f.map_top'

/-- Every De Vries embedding preserves binary meets `⊓`. -/
@[simp, grind =]
theorem map_inf (f : DeVriesEmbedding wellInside₁ wellInside₂) (x y : B₁) :
    f (x ⊓ y) = f x ⊓ f y :=
  f.map_inf' x y

/-- Every De Vries embedding preserves binary joins `⊔`. -/
@[simp, grind =]
theorem map_sup (f : DeVriesEmbedding wellInside₁ wellInside₂) (x y : B₁) :
    f (x ⊔ y) = f x ⊔ f y :=
  f.map_sup' x y

/-- Every De Vries embedding preserves complements `(·)ᶜ`. -/
@[simp, grind =]
theorem map_compl (f : DeVriesEmbedding wellInside₁ wellInside₂) (x : B₁) :
    f xᶜ = (f x)ᶜ :=
  f.map_compl' x

/-- Every De Vries embedding preserves relative differences `\`. -/
@[simp, grind =]
theorem map_sdiff (f : DeVriesEmbedding wellInside₁ wellInside₂) (x y : B₁) :
    f (x \ y) = f x \ f y := by
  rw [sdiff_eq, map_inf, map_compl, sdiff_eq]

/-- Every De Vries embedding preserves and reflects `wellInside`:
`wellInside₂ (f x) (f y) ↔ wellInside₁ x y`. -/
theorem map_wellInside_iff (f : DeVriesEmbedding wellInside₁ wellInside₂) (x y : B₁) :
    wellInside₂ (f x) (f y) ↔ wellInside₁ x y :=
  f.map_wellInside_iff'.symm

/-- Every De Vries embedding is injective. -/
theorem injective (f : DeVriesEmbedding wellInside₁ wellInside₂) : Function.Injective f :=
  f.toRelEmbedding.injective

/-- Every De Vries embedding preserves and reflects `≤`. -/
theorem map_le_map_iff (f : DeVriesEmbedding wellInside₁ wellInside₂) {x y : B₁} :
    f x ≤ f y ↔ x ≤ y :=
  f.toRelEmbedding.map_rel_iff

/-- Identity De Vries embedding on `(B₁, wellInside₁)`. -/
@[expose] def refl (wellInside : B₁ → B₁ → Prop) : DeVriesEmbedding wellInside wellInside where
  toRelEmbedding := RelEmbedding.refl (· ≤ ·)
  map_bot' := rfl
  map_top' := rfl
  map_inf' _ _ := rfl
  map_sup' _ _ := rfl
  map_compl' _ := rfl
  map_wellInside_iff' := Iff.rfl

/-- Applying `DeVriesEmbedding.refl` returns its argument unchanged. -/
@[simp, grind =]
theorem refl_apply (wellInside : B₁ → B₁ → Prop) (x : B₁) : refl wellInside x = x := rfl

/-- Composition of De Vries embeddings. -/
@[expose] def trans (f : DeVriesEmbedding wellInside₁ wellInside₂)
    (g : DeVriesEmbedding wellInside₂ wellInside₃) :
    DeVriesEmbedding wellInside₁ wellInside₃ where
  toRelEmbedding := f.toRelEmbedding.trans g.toRelEmbedding
  map_bot' := by
    change g (f ⊥) = ⊥
    rw [f.map_bot, g.map_bot]
  map_top' := by
    change g (f ⊤) = ⊤
    rw [f.map_top, g.map_top]
  map_inf' x y := by
    change g (f (x ⊓ y)) = g (f x) ⊓ g (f y)
    rw [f.map_inf, g.map_inf]
  map_sup' x y := by
    change g (f (x ⊔ y)) = g (f x) ⊔ g (f y)
    rw [f.map_sup, g.map_sup]
  map_compl' x := by
    change g (f xᶜ) = (g (f x))ᶜ
    rw [f.map_compl, g.map_compl]
  map_wellInside_iff' {x y} := by
    change wellInside₁ x y ↔ wellInside₃ (g (f x)) (g (f y))
    rw [g.map_wellInside_iff, f.map_wellInside_iff]

/-- Applying `(f.trans g) x` equals `g (f x)`. -/
@[simp, grind =]
theorem trans_apply (f : DeVriesEmbedding wellInside₁ wellInside₂)
    (g : DeVriesEmbedding wellInside₂ wellInside₃) (x : B₁) :
    (f.trans g) x = g (f x) := rfl

/-- A De Vries embedding `f : DeVriesEmbedding wellInside₁ wellInside₂` is **dense** if every
nonzero element `y ≠ ⊥` of `B₂` dominates `f x` for some nonzero element `x ≠ ⊥` of `B₁`. -/
@[expose] def IsDense (f : DeVriesEmbedding wellInside₁ wellInside₂) : Prop :=
  ∀ y : B₂, y ≠ ⊥ → ∃ x : B₁, x ≠ ⊥ ∧ f x ≤ y

/-- Definitional equality for `DeVriesEmbedding.IsDense`. -/
lemma isDense_def (f : DeVriesEmbedding wellInside₁ wellInside₂) :
    f.IsDense = (∀ y : B₂, y ≠ ⊥ → ∃ x : B₁, x ≠ ⊥ ∧ f x ≤ y) := rfl

/-- Characterization of `DeVriesEmbedding.IsDense`. -/
@[grind =]
theorem isDense_iff (f : DeVriesEmbedding wellInside₁ wellInside₂) :
    f.IsDense ↔ ∀ y : B₂, y ≠ ⊥ → ∃ x : B₁, x ≠ ⊥ ∧ f x ≤ y := Iff.rfl

/-- The identity De Vries embedding is dense. -/
theorem isDense_refl (wellInside : B₁ → B₁ → Prop) : (refl wellInside).IsDense :=
  fun y hy ↦ ⟨y, hy, le_rfl⟩

/-- Density is closed under composition of De Vries embeddings. -/
theorem IsDense.trans {f : DeVriesEmbedding wellInside₁ wellInside₂}
    {g : DeVriesEmbedding wellInside₂ wellInside₃} (hf : f.IsDense) (hg : g.IsDense) :
    (f.trans g).IsDense := by
  intro z hz
  obtain ⟨y, hy, hyz⟩ := hg z hz
  obtain ⟨x, hx, hxy⟩ := hf y hy
  exact ⟨x, hx, (OrderHomClass.mono g hxy).trans hyz⟩

end Core

end DeVriesEmbedding

/-- A **De Vries isomorphism** between `(B₁, wellInside₁)` and `(B₂, wellInside₂)` is an order
isomorphism `B₁ ≃o B₂` between Boolean algebras that preserves and reflects `wellInside`. -/
@[ext]
structure DeVriesIso {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    (wellInside₁ : B₁ → B₁ → Prop) (wellInside₂ : B₂ → B₂ → Prop) extends B₁ ≃o B₂ where
  /-- Preservation and reflection of `wellInside`. -/
  map_wellInside_iff' : ∀ {x y : B₁}, wellInside₁ x y ↔ wellInside₂ (toFun x) (toFun y)

namespace DeVriesIso

section Core

variable {B₁ B₂ B₃ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂] [BooleanAlgebra B₃]
  {wellInside₁ : B₁ → B₁ → Prop} {wellInside₂ : B₂ → B₂ → Prop}
  {wellInside₃ : B₃ → B₃ → Prop}

/-- `EquivLike` instance for De Vries isomorphisms. -/
instance instEquivLike : EquivLike (DeVriesIso wellInside₁ wellInside₂) B₁ B₂ where
  coe e := e.toRelIso
  inv e := e.toRelIso.symm
  left_inv e := e.toRelIso.left_inv
  right_inv e := e.toRelIso.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁
    cases e₂
    congr
    exact DFunLike.coe_injective h₁

/-- `OrderIsoClass` instance for De Vries isomorphisms. -/
instance instOrderIsoClass : OrderIsoClass (DeVriesIso wellInside₁ wellInside₂) B₁ B₂ where
  map_le_map_iff e := e.toRelIso.map_rel_iff

/-- Underlying order isomorphism `B₁ ≃o B₂` of a De Vries isomorphism. -/
@[expose] def toOrderIso (e : DeVriesIso wellInside₁ wellInside₂) : B₁ ≃o B₂ :=
  e.toRelIso

/-- Definitional equality for `DeVriesIso.toOrderIso`. -/
lemma toOrderIso_def (e : DeVriesIso wellInside₁ wellInside₂) :
    e.toOrderIso = e.toRelIso := rfl

/-- Coercion of `e.toRelIso` agrees with `⇑e`. -/
@[simp, grind =]
lemma coe_toRelIso (e : DeVriesIso wellInside₁ wellInside₂) : ⇑e.toRelIso = e := rfl

/-- Coercion of `e.toOrderIso` agrees with `⇑e`. -/
@[simp, grind =]
lemma coe_toOrderIso (e : DeVriesIso wellInside₁ wellInside₂) : ⇑e.toOrderIso = e := rfl

/-- Every De Vries isomorphism preserves `⊥`. -/
@[grind =]
theorem map_bot (e : DeVriesIso wellInside₁ wellInside₂) : e ⊥ = ⊥ :=
  BotHomClass.map_bot e

/-- Every De Vries isomorphism preserves `⊤`. -/
@[grind =]
theorem map_top (e : DeVriesIso wellInside₁ wellInside₂) : e ⊤ = ⊤ :=
  TopHomClass.map_top e

/-- Every De Vries isomorphism preserves binary joins `⊔`. -/
@[grind =]
theorem map_sup (e : DeVriesIso wellInside₁ wellInside₂) (x y : B₁) : e (x ⊔ y) = e x ⊔ e y :=
  SupHomClass.map_sup e x y

/-- Every De Vries isomorphism preserves binary meets `⊓`. -/
@[grind =]
theorem map_inf (e : DeVriesIso wellInside₁ wellInside₂) (x y : B₁) : e (x ⊓ y) = e x ⊓ e y :=
  InfHomClass.map_inf e x y

/-- Every De Vries isomorphism preserves complements `(·)ᶜ`. -/
@[grind =]
theorem map_compl (e : DeVriesIso wellInside₁ wellInside₂) (x : B₁) : e xᶜ = (e x)ᶜ :=
  map_compl' e x

/-- Every De Vries isomorphism preserves and reflects `wellInside`:
`wellInside₂ (e x) (e y) ↔ wellInside₁ x y`. -/
theorem map_wellInside_iff (e : DeVriesIso wellInside₁ wellInside₂) (x y : B₁) :
    wellInside₂ (e x) (e y) ↔ wellInside₁ x y :=
  e.map_wellInside_iff'.symm

/-- View a De Vries isomorphism as a De Vries embedding. -/
@[expose] def toDeVriesEmbedding (e : DeVriesIso wellInside₁ wellInside₂) :
    DeVriesEmbedding wellInside₁ wellInside₂ where
  toRelEmbedding := e.toRelIso.toRelEmbedding
  map_bot' := e.map_bot
  map_top' := e.map_top
  map_inf' := e.map_inf
  map_sup' := e.map_sup
  map_compl' := e.map_compl
  map_wellInside_iff' := e.map_wellInside_iff'

/-- Coercion of `e.toDeVriesEmbedding` agrees with `⇑e`. -/
@[simp, grind =]
lemma coe_toDeVriesEmbedding (e : DeVriesIso wellInside₁ wellInside₂) :
    ⇑e.toDeVriesEmbedding = e := rfl

/-- Identity De Vries isomorphism on `(B₁, wellInside)`. -/
@[expose] def refl (wellInside : B₁ → B₁ → Prop) : DeVriesIso wellInside wellInside :=
  ⟨OrderIso.refl B₁, Iff.rfl⟩

/-- Applying `DeVriesIso.refl` returns its argument unchanged. -/
@[simp, grind =]
theorem refl_apply (wellInside : B₁ → B₁ → Prop) (x : B₁) : refl wellInside x = x := rfl

/-- Inverse of a De Vries isomorphism. -/
@[expose] def symm (e : DeVriesIso wellInside₁ wellInside₂) :
    DeVriesIso wellInside₂ wellInside₁ where
  toRelIso := e.toRelIso.symm
  map_wellInside_iff' {y₁ y₂} := by
    have h₁ : e (e.toRelIso.symm y₁) = y₁ := e.toRelIso.apply_symm_apply y₁
    have h₂ : e (e.toRelIso.symm y₂) = y₂ := e.toRelIso.apply_symm_apply y₂
    calc wellInside₂ y₁ y₂
        ↔ wellInside₂ (e (e.toRelIso.symm y₁)) (e (e.toRelIso.symm y₂)) := by rw [h₁, h₂]
      _ ↔ wellInside₁ (e.toRelIso.symm y₁) (e.toRelIso.symm y₂) :=
          e.map_wellInside_iff (e.toRelIso.symm y₁) (e.toRelIso.symm y₂)

/-- Left inverse law `e.symm (e x) = x`. -/
@[simp, grind =]
theorem symm_apply_apply (e : DeVriesIso wellInside₁ wellInside₂) (x : B₁) :
    e.symm (e x) = x :=
  e.toRelIso.symm_apply_apply x

/-- Right inverse law `e (e.symm y) = y`. -/
@[simp, grind =]
theorem apply_symm_apply (e : DeVriesIso wellInside₁ wellInside₂) (y : B₂) :
    e (e.symm y) = y :=
  e.toRelIso.apply_symm_apply y

/-- Involution law `e.symm.symm = e`. -/
@[simp, grind =]
theorem symm_symm (e : DeVriesIso wellInside₁ wellInside₂) : e.symm.symm = e := rfl

/-- Every De Vries isomorphism induces a dense De Vries embedding. -/
theorem toDeVriesEmbedding_isDense (e : DeVriesIso wellInside₁ wellInside₂) :
    e.toDeVriesEmbedding.IsDense := by
  intro y hy
  refine ⟨e.symm y, fun h ↦ hy (e.symm.injective (h.trans e.symm.map_bot.symm)), ?_⟩
  simp

/-- Composition of De Vries isomorphisms. -/
@[expose] def trans (e₁ : DeVriesIso wellInside₁ wellInside₂)
    (e₂ : DeVriesIso wellInside₂ wellInside₃) : DeVriesIso wellInside₁ wellInside₃ where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_wellInside_iff' {x y} := by
    change wellInside₁ x y ↔ wellInside₃ (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [e₂.map_wellInside_iff, e₁.map_wellInside_iff]

/-- Applying `(e₁.trans e₂) x` equals `e₂ (e₁ x)`. -/
@[simp, grind =]
theorem trans_apply (e₁ : DeVriesIso wellInside₁ wellInside₂)
    (e₂ : DeVriesIso wellInside₂ wellInside₃) (x : B₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- A De Vries isomorphism preserves and reflects `IsDeVriesRelation`. -/
theorem isDeVriesRelation_iff (e : DeVriesIso wellInside₁ wellInside₂) :
    IsDeVriesRelation wellInside₂ ↔ IsDeVriesRelation wellInside₁ := by
  constructor
  · intro h₂
    have h₁ := isDeVriesRelation_of_orderIso (wellInside := wellInside₂) e.symm.toOrderIso
    have heq : (fun x y : B₁ ↦ wellInside₂ (e.symm.toOrderIso.symm x)
        (e.symm.toOrderIso.symm y)) = wellInside₁ := by
      ext x y
      exact e.map_wellInside_iff x y
    rwa [heq] at h₁
  · intro h₁
    have h₂ := isDeVriesRelation_of_orderIso (wellInside := wellInside₁) e.toOrderIso
    have heq : (fun x y : B₂ ↦ wellInside₁ (e.toOrderIso.symm x)
        (e.toOrderIso.symm y)) = wellInside₂ := by
      ext x y
      change wellInside₁ (e.symm x) (e.symm y) ↔ wellInside₂ x y
      exact e.symm.map_wellInside_iff x y
    rwa [heq] at h₂

/-- A De Vries isomorphism induces a contact isomorphism between the associated contact
relations `contactOfWellInside`. -/
@[expose] def toContactIso (e : DeVriesIso wellInside₁ wellInside₂) :
    PaperLib.BooleanContactAlgebra.ContactIso
      (contactOfWellInside wellInside₁) (contactOfWellInside wellInside₂) where
  toRelIso := e.toRelIso
  map_contact_iff' {x y} := by
    change ¬ wellInside₂ (e x) (e y)ᶜ ↔ ¬ wellInside₁ x yᶜ
    rw [← e.map_compl, e.map_wellInside_iff]

end Core

end DeVriesIso

end PaperLib.Order.DeVries

namespace PaperLib.BooleanContactAlgebra

/-- A contact isomorphism induces a De Vries isomorphism between the associated well-inside
relations `wellInsideOfContact`. -/
@[expose] def ContactIso.toDeVriesIso {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    {C₁ : B₁ → B₁ → Prop} {C₂ : B₂ → B₂ → Prop}
    (e : PaperLib.BooleanContactAlgebra.ContactIso C₁ C₂) :
    PaperLib.Order.DeVries.DeVriesIso (wellInsideOfContact C₁) (wellInsideOfContact C₂) where
  toRelIso := e.toRelIso
  map_wellInside_iff' {x y} := by
    change ¬ C₁ x yᶜ ↔ ¬ C₂ (e x) (e y)ᶜ
    rw [← e.map_compl, e.map_contact_iff]

end PaperLib.BooleanContactAlgebra

/-! ### Topological `RegularOpen X` De Vries algebras, $\kappa$-normality, and weak regularity -/

namespace PaperLib.TopologicalSpace

open _root_.TopologicalSpace Set
open scoped Topology

section KappaNormal

/-- A topological space `X` is **$\kappa$-normal** (Ščepin, 1972) if any two disjoint regular
closed subsets of `X` can be separated by disjoint open sets. -/
class IsKappaNormalSpace (X : Type*) [_root_.TopologicalSpace X] : Prop where
  /-- Any two disjoint regular closed subsets admit disjoint open neighborhoods. -/
  disjoint_regularClosed_sep :
    ∀ ⦃F₁ F₂ : Set X⦄, IsRegularClosed F₁ → IsRegularClosed F₂ → Disjoint F₁ F₂ →
      ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ F₁ ⊆ U ∧ F₂ ⊆ V ∧ Disjoint U V

/-- Definitional unfolding of `PaperLib.TopologicalSpace.IsKappaNormalSpace`. -/
lemma isKappaNormalSpace_def (X : Type*) [_root_.TopologicalSpace X] :
    IsKappaNormalSpace X ↔
      ∀ ⦃F₁ F₂ : Set X⦄, IsRegularClosed F₁ → IsRegularClosed F₂ → Disjoint F₁ F₂ →
        ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ F₁ ⊆ U ∧ F₂ ⊆ V ∧ Disjoint U V :=
  ⟨fun h ↦ h.disjoint_regularClosed_sep, fun h ↦ ⟨h⟩⟩

/-- Characterization of `PaperLib.TopologicalSpace.IsKappaNormalSpace`. -/
@[grind =]
theorem isKappaNormalSpace_iff (X : Type*) [_root_.TopologicalSpace X] :
    IsKappaNormalSpace X ↔
      ∀ ⦃F₁ F₂ : Set X⦄, IsRegularClosed F₁ → IsRegularClosed F₂ → Disjoint F₁ F₂ →
        ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ F₁ ⊆ U ∧ F₂ ⊆ V ∧ Disjoint U V :=
  isKappaNormalSpace_def X

private lemma isRegularClosed_compl_of_isRegularOpen {X : Type*} [_root_.TopologicalSpace X]
    {s : Set X} (hs : IsRegularOpen s) : IsRegularClosed sᶜ := by
  rw [isRegularClosed_iff, interior_compl, closure_compl, hs.interior_closure]

private lemma isRegularOpen_compl_of_isRegularClosed {X : Type*} [_root_.TopologicalSpace X]
    {s : Set X} (hs : IsRegularClosed s) : IsRegularOpen sᶜ := by
  rw [isRegularOpen_iff, closure_compl, interior_compl, isRegularClosed_iff.mp hs]

/-- A topological space `X` is $\kappa$-normal if and only if the well-inside relation
$\overline{U} \subseteq V$ on `RegularOpen X` satisfies dense interpolation `(DV6)`. -/
theorem isKappaNormalSpace_iff_regularOpen_interpolation {X : Type*} [_root_.TopologicalSpace X] :
    IsKappaNormalSpace X ↔
      ∀ U V : RegularOpen X, closure (U : Set X) ⊆ V →
        ∃ M : RegularOpen X, closure (U : Set X) ⊆ M ∧ closure (M : Set X) ⊆ V := by
  rw [isKappaNormalSpace_iff]
  constructor
  · intro hkn U V hUV
    have hF₁ : IsRegularClosed (closure (U : Set X)) :=
      isRegularClosed_closure_of_isOpen U.isOpen
    have hF₂ : IsRegularClosed (V : Set X)ᶜ :=
      isRegularClosed_compl_of_isRegularOpen V.isRegularOpen
    have hdisj : Disjoint (closure (U : Set X)) (V : Set X)ᶜ :=
      Set.disjoint_compl_right_iff_subset.mpr hUV
    obtain ⟨W₁, W₂, hW₁, hW₂, hUW₁, hVW₂, hWdisj⟩ := hkn hF₁ hF₂ hdisj
    refine ⟨RegularOpen.ofSet W₁, ?_, ?_⟩
    · rw [RegularOpen.coe_ofSet]
      exact hUW₁.trans hW₁.subset_interior_closure
    · rw [RegularOpen.coe_ofSet]
      have hclM : closure (interior (closure W₁)) ⊆ closure W₁ :=
        (closure_mono interior_subset).trans closure_closure.subset
      have hclW₁ : closure W₁ ⊆ W₂ᶜ := (hWdisj.closure_left hW₂).subset_compl_right
      exact hclM.trans (hclW₁.trans (compl_subset_comm.mp hVW₂))
  · intro hinterp F₁ F₂ hF₁ hF₂ hdisj
    have hUo : IsRegularOpen (interior F₁) := by
      rw [isRegularOpen_iff, isRegularClosed_iff.mp hF₁]
    let U : RegularOpen X := ⟨interior F₁, hUo⟩
    let V : RegularOpen X := ⟨F₂ᶜ, isRegularOpen_compl_of_isRegularClosed hF₂⟩
    have hUV : closure (U : Set X) ⊆ V := by
      change closure (interior F₁) ⊆ F₂ᶜ
      rw [isRegularClosed_iff.mp hF₁]
      exact hdisj.subset_compl_right
    obtain ⟨M, hUM, hMV⟩ := hinterp U V hUV
    refine ⟨(M : Set X), (closure (M : Set X))ᶜ, M.isOpen, isClosed_closure.isOpen_compl,
      ?_, ?_, disjoint_compl_right.mono_left subset_closure⟩
    · have hUM' : closure (interior F₁) ⊆ (M : Set X) := hUM
      rwa [isRegularClosed_iff.mp hF₁] at hUM'
    · have hMV' : closure (M : Set X) ⊆ F₂ᶜ := hMV
      exact subset_compl_comm.mp hMV'

/-- Every normal topological space is $\kappa$-normal. -/
instance instIsKappaNormalSpaceOfNormalSpace {X : Type*} [_root_.TopologicalSpace X]
    [NormalSpace X] : IsKappaNormalSpace X where
  disjoint_regularClosed_sep _ _ hF₁ hF₂ hdisj :=
    normal_separation hF₁.isClosed hF₂.isClosed hdisj

end KappaNormal

section WeaklyRegular

/-- A topological space `X` is **weakly regular** if every nonempty open subset of `X` contains
the closure of some nonempty open subset of `X`. -/
class IsWeaklyRegularSpace (X : Type*) [_root_.TopologicalSpace X] : Prop where
  /-- Every nonempty open set contains the closure of a nonempty open set. -/
  exists_nonempty_closure_subset :
    ∀ ⦃V : Set X⦄, IsOpen V → V.Nonempty →
      ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ closure U ⊆ V

/-- Definitional unfolding of `PaperLib.TopologicalSpace.IsWeaklyRegularSpace`. -/
lemma isWeaklyRegularSpace_def (X : Type*) [_root_.TopologicalSpace X] :
    IsWeaklyRegularSpace X ↔
      ∀ ⦃V : Set X⦄, IsOpen V → V.Nonempty →
        ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ closure U ⊆ V :=
  ⟨fun h ↦ h.exists_nonempty_closure_subset, fun h ↦ ⟨h⟩⟩

/-- Characterization of `PaperLib.TopologicalSpace.IsWeaklyRegularSpace`. -/
@[grind =]
theorem isWeaklyRegularSpace_iff (X : Type*) [_root_.TopologicalSpace X] :
    IsWeaklyRegularSpace X ↔
      ∀ ⦃V : Set X⦄, IsOpen V → V.Nonempty →
        ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ closure U ⊆ V :=
  isWeaklyRegularSpace_def X

private lemma regularOpen_coe_eq_empty {X : Type*} [_root_.TopologicalSpace X] {U : RegularOpen X} :
    (U : Set X) = ∅ ↔ U = ⊥ :=
  SetLike.coe_injective.eq_iff' rfl

private lemma regularOpen_coe_nonempty {X : Type*} [_root_.TopologicalSpace X] {U : RegularOpen X} :
    (U : Set X).Nonempty ↔ U ≠ ⊥ :=
  nonempty_iff_ne_empty.trans regularOpen_coe_eq_empty.not

/-- In any weakly regular space, every nonzero regular open set dominates a nonzero regular open
set whose closure is contained in it. -/
theorem IsWeaklyRegularSpace.exists_regularOpen_closure_subset
    {X : Type*} [_root_.TopologicalSpace X] [IsWeaklyRegularSpace X]
    (V : RegularOpen X) (hV : V ≠ ⊥) :
    ∃ U : RegularOpen X, U ≠ ⊥ ∧ closure (U : Set X) ⊆ V := by
  obtain ⟨W, hWo, hWne, hWcl⟩ :=
    IsWeaklyRegularSpace.exists_nonempty_closure_subset
      V.isOpen (regularOpen_coe_nonempty.mpr hV)
  refine ⟨RegularOpen.ofSet W, ?_, ?_⟩
  · rw [← regularOpen_coe_nonempty, RegularOpen.coe_ofSet]
    exact hWne.mono hWo.subset_interior_closure
  · rw [RegularOpen.coe_ofSet]
    exact ((closure_mono interior_subset).trans closure_closure.subset).trans hWcl

/-- On any semiregular space `X`, `X` is weakly regular if and only if every nonzero element of
`RegularOpen X` dominates a nonzero element whose closure is contained in it. -/
theorem isWeaklyRegularSpace_iff_regularOpen {X : Type*} [_root_.TopologicalSpace X]
    [IsSemiregularSpace X] :
    IsWeaklyRegularSpace X ↔
      ∀ V : RegularOpen X, V ≠ ⊥ → ∃ U : RegularOpen X, U ≠ ⊥ ∧ closure (U : Set X) ⊆ V := by
  refine ⟨fun _ V hV ↦ IsWeaklyRegularSpace.exists_regularOpen_closure_subset V hV, fun hreg ↦ ?_⟩
  rw [isWeaklyRegularSpace_iff]
  intro V hVo ⟨x, hxV⟩
  obtain ⟨W₀, hW₀, hxW₀, hW₀V⟩ :=
    isSemiregularSpace_iff_exists_isRegularOpen.mp ‹_› x V (hVo.mem_nhds hxV)
  let W : RegularOpen X := ⟨W₀, hW₀⟩
  have hWne : W ≠ ⊥ := regularOpen_coe_nonempty.mp ⟨x, hxW₀⟩
  obtain ⟨U, hUne, hUcl⟩ := hreg W hWne
  exact ⟨(U : Set X), U.isOpen, regularOpen_coe_nonempty.mpr hUne, hUcl.trans hW₀V⟩

/-- Every regular topological space is weakly regular. -/
instance instIsWeaklyRegularSpaceOfRegularSpace
    {X : Type*} [_root_.TopologicalSpace X] [RegularSpace X] :
    IsWeaklyRegularSpace X where
  exists_nonempty_closure_subset V hVo hVne := by
    obtain ⟨x, hxV⟩ := hVne
    obtain ⟨F, hF_nhds, hF_closed, hFV⟩ := exists_mem_nhds_isClosed_subset (hVo.mem_nhds hxV)
    exact ⟨interior F, isOpen_interior, ⟨x, mem_interior_iff_mem_nhds.mpr hF_nhds⟩,
      (closure_minimal interior_subset hF_closed).trans hFV⟩

end WeaklyRegular

namespace RegularOpen

open _root_.TopologicalSpace.RegularOpen

section WellInside

variable {X : Type*} [_root_.TopologicalSpace X]

/-- The canonical **well-inside** relation on `RegularOpen X`:
$U \ll V \iff \overline{U} \subseteq V$. -/
@[expose] def wellInside (U V : _root_.TopologicalSpace.RegularOpen X) : Prop :=
  closure (U : Set X) ⊆ V

/-- Definitional equality for `PaperLib.TopologicalSpace.RegularOpen.wellInside`. -/
lemma wellInside_def (U V : _root_.TopologicalSpace.RegularOpen X) :
    wellInside U V = (closure (U : Set X) ⊆ V) := rfl

/-- Characterization of `RegularOpen.wellInside U V` as `closure (U : Set X) ⊆ V`. -/
@[simp, grind =]
lemma wellInside_iff {U V : _root_.TopologicalSpace.RegularOpen X} :
    wellInside U V ↔ closure (U : Set X) ⊆ V := Iff.rfl

/-- `(DV1)` for `RegularOpen.wellInside`: `⊤ ≪ ⊤`. -/
theorem top_wellInside_top : wellInside (⊤ : _root_.TopologicalSpace.RegularOpen X) ⊤ := by
  rw [wellInside_iff, coe_top, closure_univ]

/-- `(DV2)` for `RegularOpen.wellInside`: `U ≪ V → U ≤ V`. -/
theorem le_of_wellInside ⦃U V : _root_.TopologicalSpace.RegularOpen X⦄ (h : wellInside U V) :
    U ≤ V :=
  subset_closure.trans (wellInside_iff.mp h)

/-- `(DV3)` for `RegularOpen.wellInside`: `U₁ ≤ U₂ → U₂ ≪ V₁ → V₁ ≤ V₂ → U₁ ≪ V₂`. -/
theorem wellInside_of_le_of_wellInside_of_le
    ⦃U₁ U₂ V₁ V₂ : _root_.TopologicalSpace.RegularOpen X⦄
    (hU : U₁ ≤ U₂) (hUV : wellInside U₂ V₁) (hV : V₁ ≤ V₂) : wellInside U₁ V₂ :=
  (closure_mono hU).trans ((wellInside_iff.mp hUV).trans hV)

/-- `(DV4)` for `RegularOpen.wellInside`: `U ≪ V → U ≪ W → U ≪ V ⊓ W`. -/
theorem wellInside_inf ⦃U V W : _root_.TopologicalSpace.RegularOpen X⦄
    (hUV : wellInside U V) (hUW : wellInside U W) :
    wellInside U (V ⊓ W) := by
  rw [wellInside_iff, coe_inf]
  exact Set.subset_inter (wellInside_iff.mp hUV) (wellInside_iff.mp hUW)

/-- `(DV5)` for `RegularOpen.wellInside`: `U ≪ V → Vᶜ ≪ Uᶜ`. -/
theorem wellInside_compl ⦃U V : _root_.TopologicalSpace.RegularOpen X⦄ (hUV : wellInside U V) :
    wellInside Vᶜ Uᶜ := by
  rw [wellInside_iff, coe_compl, coe_compl, closure_compl, V.interior_closure_coe]
  exact compl_subset_compl.mpr (wellInside_iff.mp hUV)

/-- `(DV6)` for `RegularOpen.wellInside` on any $\kappa$-normal space. -/
theorem exists_wellInside_between [IsKappaNormalSpace X]
    ⦃U V : _root_.TopologicalSpace.RegularOpen X⦄ (hUV : wellInside U V) :
    ∃ M : _root_.TopologicalSpace.RegularOpen X, wellInside U M ∧ wellInside M V :=
  isKappaNormalSpace_iff_regularOpen_interpolation.mp ‹_› U V hUV

/-- `(DV7)` for `RegularOpen.wellInside` on any weakly regular space. -/
theorem exists_ne_bot_wellInside [IsWeaklyRegularSpace X]
    ⦃V : _root_.TopologicalSpace.RegularOpen X⦄ (hV : V ≠ ⊥) :
    ∃ U : _root_.TopologicalSpace.RegularOpen X, U ≠ ⊥ ∧ wellInside U V :=
  IsWeaklyRegularSpace.exists_regularOpen_closure_subset V hV

/-- On any $\kappa$-normal, weakly regular space `X`, `RegularOpen.wellInside` makes
`RegularOpen X` a De Vries algebra. -/
instance instIsDeVriesRelation [IsKappaNormalSpace X] [IsWeaklyRegularSpace X] :
    PaperLib.Order.DeVries.IsDeVriesRelation (wellInside (X := X)) where
  top_wellInside_top := top_wellInside_top (X := X)
  le_of_wellInside := le_of_wellInside
  wellInside_of_le_of_wellInside_of_le := wellInside_of_le_of_wellInside_of_le
  wellInside_inf := wellInside_inf
  wellInside_compl := wellInside_compl
  exists_wellInside_between := exists_wellInside_between
  exists_ne_bot_wellInside := exists_ne_bot_wellInside

/-- The contact relation induced by `RegularOpen.wellInside` coincides with closure intersection:
`contactOfWellInside RegularOpen.wellInside U V` holds iff
`(closure (U : Set X) ∩ closure (V : Set X)).Nonempty`. -/
theorem contactOfWellInside_wellInside_iff {U V : _root_.TopologicalSpace.RegularOpen X} :
    PaperLib.Order.DeVries.contactOfWellInside (wellInside (X := X)) U V ↔
      (closure (U : Set X) ∩ closure (V : Set X)).Nonempty := by
  rw [PaperLib.Order.DeVries.contactOfWellInside_iff, wellInside_iff, coe_compl,
    Set.subset_compl_iff_disjoint_right, Set.not_disjoint_iff_nonempty_inter]

end WellInside

end RegularOpen

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- Positive witness on `ℝ`: `RegularOpen ℝ` equipped with `RegularOpen.wellInside` is a De Vries
algebra. -/
theorem RegularOpen.isDeVriesRelation_real :
    PaperLib.Order.DeVries.IsDeVriesRelation (RegularOpen.wellInside (X := ℝ)) :=
  inferInstance

/-- Positive witness on `ℝ`: $(0, 1) \ll (-1, 2)$ in `RegularOpen ℝ`. -/
theorem RegularOpen.wellInside_Ioo_real :
    RegularOpen.wellInside
      (_root_.TopologicalSpace.RegularOpen.Ioo (zero_lt_one : (0 : ℝ) < 1))
      (_root_.TopologicalSpace.RegularOpen.Ioo (by norm_num : (-1 : ℝ) < 2)) := by
  rw [RegularOpen.wellInside_iff, _root_.TopologicalSpace.RegularOpen.coe_Ioo,
    _root_.TopologicalSpace.RegularOpen.coe_Ioo, closure_Ioo zero_lt_one.ne]
  exact Set.Icc_subset_Ioo (by norm_num) (by norm_num)

/-- The three-point topology on `Fin 3` generated by `{{0}, {1}, {0, 1}}`. -/
@[expose, instance_reducible]
def threePointKappaTopology : _root_.TopologicalSpace (Fin 3) :=
  _root_.TopologicalSpace.generateFrom {({0} : Set (Fin 3)), {1}, {0, 1}}

private lemma isOpen_threePointKappaTopology_iff (s : Set (Fin 3)) :
    @IsOpen (Fin 3) threePointKappaTopology s ↔ ((2 : Fin 3) ∈ s → s = Set.univ) := by
  constructor
  · intro hs
    induction hs with
    | basic u hu =>
      rcases hu with rfl | rfl | h01
      · intro h2; exact absurd h2 (by decide)
      · intro h2; exact absurd h2 (by decide)
      · rw [Set.mem_singleton_iff] at h01
        subst h01
        intro h2
        exact absurd h2 (by decide)
    | univ => intro _; rfl
    | inter u v _ _ ihu ihv =>
      intro h2
      rw [ihu h2.1, ihv h2.2, Set.univ_inter]
    | sUnion F _ ihF =>
      intro h2
      rcases Set.mem_sUnion.mp h2 with ⟨u, huF, h2u⟩
      exact Set.eq_univ_of_univ_subset (ihF u huF h2u ▸ Set.subset_sUnion_of_mem huF)
  · intro hs
    by_cases h2 : (2 : Fin 3) ∈ s
    · rw [hs h2]
      exact @isOpen_univ (Fin 3) threePointKappaTopology
    · have hunion : s = ⋃ x ∈ s, ({x} : Set (Fin 3)) := (Set.biUnion_of_singleton s).symm
      rw [hunion]
      refine @isOpen_biUnion (Fin 3) (Fin 3) threePointKappaTopology _ _ fun x hx ↦ ?_
      fin_cases x
      · exact _root_.TopologicalSpace.GenerateOpen.basic {0} (by simp)
      · exact _root_.TopologicalSpace.GenerateOpen.basic {1} (by simp)
      · exact absurd hx h2

private lemma two_mem_closure_of_isOpen_of_nonempty {U : Set (Fin 3)}
    (hUne : U.Nonempty) :
    (2 : Fin 3) ∈ @closure (Fin 3) threePointKappaTopology U := by
  rw [@mem_closure_iff (Fin 3) threePointKappaTopology]
  intro O hOo h2O
  rw [(isOpen_threePointKappaTopology_iff O).mp hOo h2O, Set.univ_inter]
  exact hUne

private theorem not_isDeVriesRelation_regularOpen_of_witness
    {X : Type*} [_root_.TopologicalSpace X]
    (h : ∃ V : _root_.TopologicalSpace.RegularOpen X,
      V ≠ ⊥ ∧ ∀ U : _root_.TopologicalSpace.RegularOpen X, U ≠ ⊥ → ¬ closure (U : Set X) ⊆ V) :
    ¬ PaperLib.Order.DeVries.IsDeVriesRelation (RegularOpen.wellInside (X := X)) := by
  rintro hdv
  obtain ⟨V, hVne, hV⟩ := h
  obtain ⟨U, hUne, hUV⟩ := @PaperLib.Order.DeVries.IsDeVriesRelation.exists_ne_bot_wellInside
    (_root_.TopologicalSpace.RegularOpen X) _ (RegularOpen.wellInside (X := X)) hdv V hVne
  exact hV U hUne hUV

/-- Sharpness witness on `Fin 3` equipped with `TopologicalSpace.generateFrom {{0}, {1}, {0, 1}}`:
the space is $\kappa$-normal (`IsKappaNormalSpace`), yet fails weak regularity
(`¬ IsWeaklyRegularSpace`) and fails `(DV7)`, so `RegularOpen.wellInside` is not a De Vries
relation. -/
private theorem threePointKappaTopology_witnesses :
    @IsKappaNormalSpace (Fin 3) threePointKappaTopology ∧
      ¬ @IsWeaklyRegularSpace (Fin 3) threePointKappaTopology ∧
      ¬ @PaperLib.Order.DeVries.IsDeVriesRelation
        (@_root_.TopologicalSpace.RegularOpen (Fin 3) threePointKappaTopology)
        (@CompleteBooleanAlgebra.toBooleanAlgebra _
          (@_root_.TopologicalSpace.RegularOpen.instCompleteBooleanAlgebra (Fin 3)
            threePointKappaTopology))
        (@RegularOpen.wellInside (Fin 3) threePointKappaTopology) := by
  let τ : _root_.TopologicalSpace (Fin 3) := threePointKappaTopology
  have htwo_rc : ∀ F : Set (Fin 3),
      @IsRegularClosed (Fin 3) τ F → F.Nonempty → (2 : Fin 3) ∈ F := by
    intro F hF hFne
    by_cases hint : (@interior (Fin 3) τ F).Nonempty
    · have h2 := two_mem_closure_of_isOpen_of_nonempty hint
      rwa [(@isRegularClosed_iff (Fin 3) τ F).mp hF] at h2
    · rw [Set.not_nonempty_iff_eq_empty] at hint
      have hFempty : F = ∅ := by
        rw [← (@isRegularClosed_iff (Fin 3) τ F).mp hF, hint, @closure_empty (Fin 3) τ]
      exact absurd (hFempty ▸ hFne) Set.not_nonempty_empty
  have hkappa : @IsKappaNormalSpace (Fin 3) τ := by
    refine ⟨fun F₁ F₂ hF₁ hF₂ hdisj ↦ ?_⟩
    by_cases h1 : F₁.Nonempty
    · by_cases h2 : F₂.Nonempty
      · exact absurd (Set.disjoint_left.mp hdisj (htwo_rc F₁ hF₁ h1) (htwo_rc F₂ hF₂ h2)) id
      · rw [Set.not_nonempty_iff_eq_empty] at h2
        subst h2
        exact ⟨Set.univ, ∅, @isOpen_univ _ τ, @isOpen_empty _ τ, Set.subset_univ _,
          Set.Subset.rfl, Set.disjoint_empty _⟩
    · rw [Set.not_nonempty_iff_eq_empty] at h1
      subst h1
      exact ⟨∅, Set.univ, @isOpen_empty _ τ, @isOpen_univ _ τ, Set.Subset.rfl,
        Set.subset_univ _, Set.empty_disjoint _⟩
  have h0_open : @IsOpen (Fin 3) τ ({0} : Set (Fin 3)) :=
    _root_.TopologicalSpace.GenerateOpen.basic {0} (by simp)
  have h1_open : @IsOpen (Fin 3) τ ({1} : Set (Fin 3)) :=
    _root_.TopologicalSpace.GenerateOpen.basic {1} (by simp)
  have hnot_wr : ¬ @IsWeaklyRegularSpace (Fin 3) τ := by
    intro hwr
    obtain ⟨U, _, hUne, hUcl⟩ :=
      @IsWeaklyRegularSpace.exists_nonempty_closure_subset (Fin 3) τ hwr {0} h0_open ⟨0, rfl⟩
    have h2mem : (2 : Fin 3) ∈ ({0} : Set (Fin 3)) :=
      hUcl (two_mem_closure_of_isOpen_of_nonempty hUne)
    exact absurd h2mem (by decide)
  have h1_not_cl0 : (1 : Fin 3) ∉ @closure (Fin 3) τ ({0} : Set (Fin 3)) := by
    rw [@mem_closure_iff (Fin 3) τ]
    push Not
    exact ⟨{1}, h1_open, rfl,
      Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr (by decide))⟩
  have h0_reg : @IsRegularOpen (Fin 3) τ ({0} : Set (Fin 3)) := by
    rw [@isRegularOpen_iff (Fin 3) τ]
    refine Set.Subset.antisymm (fun x hx ↦ ?_)
      (@IsOpen.subset_interior_closure (Fin 3) τ {0} h0_open)
    fin_cases x
    · exact rfl
    · exact absurd (@interior_subset (Fin 3) τ _ 1 hx) h1_not_cl0
    · have huniv : @interior (Fin 3) τ (@closure (Fin 3) τ {0}) = Set.univ :=
        (isOpen_threePointKappaTopology_iff _).mp (@isOpen_interior (Fin 3) τ _) hx
      have h1int : (1 : Fin 3) ∈ @interior (Fin 3) τ (@closure (Fin 3) τ {0}) := by
        rw [huniv]
        trivial
      exact absurd (@interior_subset (Fin 3) τ _ 1 h1int) h1_not_cl0
  have hnot_dv : ¬ @PaperLib.Order.DeVries.IsDeVriesRelation
      (@_root_.TopologicalSpace.RegularOpen (Fin 3) τ)
      (@CompleteBooleanAlgebra.toBooleanAlgebra _
        (@_root_.TopologicalSpace.RegularOpen.instCompleteBooleanAlgebra (Fin 3) τ))
      (@RegularOpen.wellInside (Fin 3) τ) := by
    refine @not_isDeVriesRelation_regularOpen_of_witness (Fin 3) τ ⟨⟨{0}, h0_reg⟩, ?_, ?_⟩
    · intro hbot
      have h0mem :
          (0 : Fin 3) ∈ ((⟨{0}, h0_reg⟩ : @_root_.TopologicalSpace.RegularOpen (Fin 3) τ) :
            Set (Fin 3)) := rfl
      rw [hbot] at h0mem
      exact h0mem
    · intro U hUne hUV
      have hUne_set : (U : Set (Fin 3)).Nonempty :=
        (@regularOpen_coe_nonempty (Fin 3) τ U).mpr hUne
      have h2mem : (2 : Fin 3) ∈ ({0} : Set (Fin 3)) :=
        hUV (two_mem_closure_of_isOpen_of_nonempty hUne_set)
      exact absurd h2mem (by decide)
  exact ⟨hkappa, hnot_wr, hnot_dv⟩

/-- Sharpness witness on Sierpiński space (`Prop`): the regular-open density condition holds
because `⊤` is the unique nonzero regular open set, whereas `IsWeaklyRegularSpace Prop` fails
because `{True}` is nonempty and open with dense closure `Set.univ`. -/
theorem not_isWeaklyRegularSpace_prop_and_regularOpen_holds :
    ¬ IsWeaklyRegularSpace Prop ∧
      ∀ V : _root_.TopologicalSpace.RegularOpen Prop, V ≠ ⊥ →
        ∃ U : _root_.TopologicalSpace.RegularOpen Prop, U ≠ ⊥ ∧ closure (U : Set Prop) ⊆ V := by
  have hcl_true : ∀ U : Set Prop, IsOpen U → U.Nonempty → closure U = Set.univ := by
    intro U hUo ⟨q, hqU⟩
    have hTrueU : True ∈ U := by
      by_cases hq : q
      · exact eq_true hq ▸ hqU
      · have hU_nhds : U ∈ 𝓝 False := hUo.mem_nhds (eq_false hq ▸ hqU)
        rw [nhds_false, Filter.mem_top] at hU_nhds
        exact hU_nhds.symm ▸ trivial
    ext p
    simp only [Set.mem_univ, iff_true]
    by_cases hp : p
    · exact subset_closure (eq_true hp ▸ hTrueU)
    · rw [mem_closure_iff_nhds]
      intro O hO
      rw [eq_false hp, nhds_false, Filter.mem_top] at hO
      exact ⟨True, hO.symm ▸ trivial, hTrueU⟩
  refine ⟨fun hwr ↦ ?_, fun V hV ↦ ?_⟩
  · obtain ⟨U, hUo, hUne, hUcl⟩ :=
      hwr.exists_nonempty_closure_subset isOpen_singleton_true ⟨True, rfl⟩
    rw [hcl_true U hUo hUne] at hUcl
    have hF : False ∈ ({True} : Set Prop) := hUcl trivial
    simp at hF
  · have hVeq : (V : Set Prop) = Set.univ := by
      rw [← V.interior_closure_coe,
        hcl_true (V : Set Prop) V.isOpen (regularOpen_coe_nonempty.mpr hV), interior_univ]
    refine ⟨⊤, top_ne_bot, ?_⟩
    rw [hVeq]
    exact Set.subset_univ _

end Witnesses

end PaperLib.TopologicalSpace
