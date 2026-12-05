module

public import PaperLib.Geometry.Manifold.VBGroupoid.Basic
public import Mathlib.CategoryTheory.Equivalence

/-!
# VB-Groupoid Morphisms, Pullbacks, Natural Transformations, and VB-Morita Maps
Core-cohomology representations and normal-bundle quotient isomorphisms for VB-groupoids,
VB-groupoid morphisms and pullbacks, linear natural transformations with induced chain homotopies
on two-term core complexes, and VB-Morita morphisms (including Morita invariance of injective
core-anchors and the canonical quotient to the trivial-core action VB-groupoid).
-/

@[expose] public section

open CategoryTheory

universe u₁ v₁ u₂ v₂ u₃ v₃

namespace VBGroupoid

private theorem bijective_of_equiv_comp {α β γ : Type*} {e : β ≃ γ} {f : α → β}
    (h : Function.Bijective (e ∘ f)) : Function.Bijective f :=
  ⟨Function.Injective.of_comp h.1, fun y ↦ by
    obtain ⟨a, ha⟩ := h.2 (e y); exact ⟨a, e.injective ha⟩⟩

/-- Induced linear equivalence `A ⧸ P ≃ₗ[R] B ⧸ Q` from a surjective linear map `f : A →ₗ[R] B`
satisfying `Q.comap f = P`. -/
noncomputable def quotEquivOfComapEq {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (P : Submodule R A) (Q : Submodule R B)
    (hcomap : Q.comap f = P) (hsurj : Function.Surjective f) : (A ⧸ P) ≃ₗ[R] (B ⧸ Q) :=
  LinearEquiv.ofBijective (Submodule.mapQ P Q f hcomap.ge)
    ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun q hq ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      simp only [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_bot] at hq ⊢; rw [← hcomap]; exact hq),
     fun q ↦ by
      obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨v, rfl⟩ := hsurj e; exact ⟨Submodule.Quotient.mk v, rfl⟩⟩

/-! ### Core-cohomology representations and normal-bundle quotient isomorphisms -/

section CoreCohomology

variable {R : Type*} [CommRing R] {M : Type u₁} [Groupoid.{v₁} M]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module R (E x)]
  {V : ∀ {x y : M}, (x ⟶ y) → Type*} [∀ {x y} (g : x ⟶ y), AddCommGroup (V g)]
  [∀ {x y} (g : x ⟶ y), Module R (V g)] (VBG : VBGroupoid R M E V)
/-- Every element of `ker (coreAnchor x)` has vanishing target at `𝟙 x`. -/
@[simp] theorem coe_kerCoreAnchor_tgt {x : M} (c : LinearMap.ker (VBG.coreAnchor x)) :
    VBG.tgt (𝟙 x) c.1.1 = 0 := c.2

/-- Right linear equivalence `ker (coreAnchor y) ≃ₗ[R] ker (src g) ⊓ ker (tgt g)`. -/
def kerCoreAnchorEquivKerSrcInfKerTgtRight {x y : M} (g : x ⟶ y) :
    LinearMap.ker (VBG.coreAnchor y) ≃ₗ[R]
      (LinearMap.ker (VBG.src g) ⊓ LinearMap.ker (VBG.tgt g) : Submodule R (V g)) where
  toFun c := ⟨VBG.rCoreTrans g c.1, ⟨VBG.src_rCoreTrans g c.1, by simp⟩⟩
  map_add' c₁ c₂ := by ext; exact (VBG.rCoreTrans g).map_add c₁.1 c₂.1
  map_smul' r c := by ext; exact (VBG.rCoreTrans g).map_smul r c.1
  invFun v := ⟨(VBG.coreEquivKerSrc g).symm ⟨v.1, v.2.1⟩, by
    rw [LinearMap.mem_ker, ← VBG.tgt_rCoreTrans g,
      show VBG.rCoreTrans g ((VBG.coreEquivKerSrc g).symm ⟨v.1, v.2.1⟩) = v.1 from
        congrArg Subtype.val ((VBG.coreEquivKerSrc g).apply_symm_apply ⟨v.1, v.2.1⟩)]
    exact v.2.2⟩
  left_inv c := Subtype.ext ((VBG.coreEquivKerSrc g).symm_apply_apply c.1)
  right_inv v := Subtype.ext (show VBG.rCoreTrans g ((VBG.coreEquivKerSrc g).symm ⟨v.1, v.2.1⟩) =
    v.1 from congrArg Subtype.val ((VBG.coreEquivKerSrc g).apply_symm_apply ⟨v.1, v.2.1⟩))

@[simp] theorem kerCoreAnchorEquivKerSrcInfKerTgtRight_apply {x y : M} (g : x ⟶ y)
    (c : LinearMap.ker (VBG.coreAnchor y)) :
    (VBG.kerCoreAnchorEquivKerSrcInfKerTgtRight g c : V g) = VBG.rCoreTrans g c.1 := rfl

/-- Left linear equivalence `ker (coreAnchor x) ≃ₗ[R] ker (src g) ⊓ ker (tgt g)`. -/
def kerCoreAnchorEquivKerSrcInfKerTgtLeft {x y : M} (g : x ⟶ y) :
    LinearMap.ker (VBG.coreAnchor x) ≃ₗ[R]
      (LinearMap.ker (VBG.src g) ⊓ LinearMap.ker (VBG.tgt g) : Submodule R (V g)) where
  toFun c := ⟨VBG.lCoreTrans g c.1, ⟨by simp, VBG.tgt_lCoreTrans g c.1⟩⟩
  map_add' c₁ c₂ := by ext; exact (VBG.lCoreTrans g).map_add c₁.1 c₂.1
  map_smul' r c := by ext; exact (VBG.lCoreTrans g).map_smul r c.1
  invFun v := ⟨(VBG.coreEquivKerTgt g).symm ⟨v.1, v.2.2⟩, neg_eq_zero.mp (by
    rw [← VBG.src_lCoreTrans g,
      show VBG.lCoreTrans g ((VBG.coreEquivKerTgt g).symm ⟨v.1, v.2.2⟩) = v.1 from
        congrArg Subtype.val ((VBG.coreEquivKerTgt g).apply_symm_apply ⟨v.1, v.2.2⟩)]
    exact v.2.1)⟩
  left_inv c := Subtype.ext ((VBG.coreEquivKerTgt g).symm_apply_apply c.1)
  right_inv v := Subtype.ext (show VBG.lCoreTrans g ((VBG.coreEquivKerTgt g).symm ⟨v.1, v.2.2⟩) =
    v.1 from congrArg Subtype.val ((VBG.coreEquivKerTgt g).apply_symm_apply ⟨v.1, v.2.2⟩))

@[simp] theorem kerCoreAnchorEquivKerSrcInfKerTgtLeft_apply {x y : M} (g : x ⟶ y)
    (c : LinearMap.ker (VBG.coreAnchor x)) :
    (VBG.kerCoreAnchorEquivKerSrcInfKerTgtLeft g c : V g) = VBG.lCoreTrans g c.1 := rfl

/-- Canonical groupoid representation on the kernel bundle `ker (coreAnchor x)`. -/
def kerRep {x y : M} (g : x ⟶ y) :
    LinearMap.ker (VBG.coreAnchor x) ≃ₗ[R] LinearMap.ker (VBG.coreAnchor y) :=
  (VBG.kerCoreAnchorEquivKerSrcInfKerTgtLeft g).trans
    (VBG.kerCoreAnchorEquivKerSrcInfKerTgtRight g).symm

/-- Defining characterization of `kerRep g`: `rCoreTrans g (kerRep g c) = lCoreTrans g c`. -/
theorem rCoreTrans_kerRep {x y : M} (g : x ⟶ y) (c : LinearMap.ker (VBG.coreAnchor x)) :
    VBG.rCoreTrans g (VBG.kerRep g c).1 = VBG.lCoreTrans g c.1 :=
  congrArg Subtype.val ((VBG.kerCoreAnchorEquivKerSrcInfKerTgtRight g).apply_symm_apply
    (VBG.kerCoreAnchorEquivKerSrcInfKerTgtLeft g c))

/-- For `c ∈ ker (coreAnchor x)`, left core translation simplifies to `c ≫ 0_g`. -/
theorem lCoreTrans_of_mem_ker_coreAnchor {x y : M} (g : x ⟶ y)
    (c : LinearMap.ker (VBG.coreAnchor x)) :
    VBG.lCoreTrans g c.1 =
      fiberCast R (Category.id_comp g) (VBG.comp c.1.1 (0 : V g) (by simp)) := by
  rw [lCoreTrans_def]
  have hinv : VBG.inv (𝟙 x) c.1.1 = fiberCast R (by simp) (-c.1.1) := by
    have hi := VBG.inv_core c.1
    rw [coreAnchor_apply, VBG.coe_kerCoreAnchor_tgt c, map_zero, zero_sub] at hi
    exact (fiberCast_eq_iff R (by simp) _ _).mp hi
  rw [VBG.comp_congr hinv rfl, VBG.comp_fiberCast_left, fiberCast_fiberCast,
    VBG.comp_congr rfl (neg_zero (G := V g)).symm, VBG.comp_neg, map_neg, neg_neg]

/-- `kerRep` acts as the identity on identity arrows. -/
@[simp] theorem kerRep_id (x : M) :
    VBG.kerRep (𝟙 x) = LinearEquiv.refl R (LinearMap.ker (VBG.coreAnchor x)) := by
  ext c; have h := VBG.rCoreTrans_kerRep (𝟙 x) c
  rw [VBG.rCoreTrans_id, VBG.lCoreTrans_id, coreAnchor_apply, VBG.coe_kerCoreAnchor_tgt c,
    map_zero, sub_zero] at h; exact h

/-- `kerRep` is functorial under arrow composition. -/
theorem kerRep_comp {x y z : M} (g : x ⟶ y) (h : y ⟶ z)
    (c : LinearMap.ker (VBG.coreAnchor x)) :
    VBG.kerRep (g ≫ h) c = VBG.kerRep h (VBG.kerRep g c) := by
  apply (VBG.kerCoreAnchorEquivKerSrcInfKerTgtRight (g ≫ h)).injective
  ext; simp only [kerCoreAnchorEquivKerSrcInfKerTgtRight_apply, VBG.rCoreTrans_kerRep]
  set c₁ := VBG.kerRep g c; set c₂ := VBG.kerRep h c₁
  have h1 : VBG.rCoreTrans (g ≫ h) c₂.1 = VBG.comp (0 : V g) (VBG.rCoreTrans h c₂.1) (by simp) := by
    rw [rCoreTrans_def, VBG.comp_congr rfl (rCoreTrans_def VBG h c₂.1), VBG.comp_fiberCast_right,
      ← VBG.comp_assoc (by simp) (by simp), VBG.comp_congr (VBG.comp_zero g h) rfl,
      fiberCast_fiberCast]
  have h2 : VBG.comp (0 : V g) (VBG.lCoreTrans h c₁.1) (by simp) =
      VBG.comp (VBG.rCoreTrans g c₁.1) (0 : V h) (by simp) := by
    rw [VBG.comp_congr rfl (VBG.lCoreTrans_of_mem_ker_coreAnchor h c₁),
      VBG.comp_congr (rCoreTrans_def VBG g c₁.1) rfl, VBG.comp_fiberCast_right,
      VBG.comp_fiberCast_left, ← VBG.comp_assoc (by simp) (by simp), fiberCast_fiberCast]
  have h3 : VBG.comp (VBG.lCoreTrans g c.1) (0 : V h) (by simp) =
      VBG.lCoreTrans (g ≫ h) c.1 := by
    rw [VBG.comp_congr (VBG.lCoreTrans_of_mem_ker_coreAnchor g c) rfl, VBG.comp_fiberCast_left,
      VBG.lCoreTrans_of_mem_ker_coreAnchor (g ≫ h) c]
    have ha := VBG.comp_assoc (u := c.1.1) (v := (0 : V g)) (t := (0 : V h)) (by simp) (by simp)
    rw [VBG.comp_congr rfl (VBG.comp_zero g h)] at ha
    rw [(fiberCast_eq_iff R (Category.assoc (𝟙 x) g h) _ _).mp ha, fiberCast_fiberCast]
  rw [← h3, VBG.comp_congr (VBG.rCoreTrans_kerRep g c).symm rfl (by simp), ← h2,
    VBG.comp_congr rfl (VBG.rCoreTrans_kerRep h c₁).symm (by simp), ← h1]

/-- The core-anchor map is fiberwise injective if and only if `ker (src g) ⊓ ker (tgt g) = ⊥`
for every arrow `g`. -/
theorem coreAnchor_injective_iff_ker_src_inf_ker_tgt_eq_bot :
    (∀ x : M, Function.Injective (VBG.coreAnchor x)) ↔
      ∀ {x y : M} (g : x ⟶ y), LinearMap.ker (VBG.src g) ⊓ LinearMap.ker (VBG.tgt g) = ⊥ := by
  refine ⟨fun hinj x y g ↦ eq_bot_iff.mpr fun v hv ↦ ?_, fun hbot x ↦ ?_⟩
  · set c := (VBG.kerCoreAnchorEquivKerSrcInfKerTgtRight g).symm ⟨v, hv⟩
    have hc0 : c = 0 := Subtype.ext (hinj y (by rw [Submodule.coe_zero, map_zero]; exact c.2))
    have hv0 := (VBG.kerCoreAnchorEquivKerSrcInfKerTgtRight g).apply_symm_apply ⟨v, hv⟩
    change VBG.kerCoreAnchorEquivKerSrcInfKerTgtRight g c = ⟨v, hv⟩ at hv0
    rw [hc0, map_zero] at hv0; exact (congrArg Subtype.val hv0).symm
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro c hc
    have hmem : c.1 ∈ LinearMap.ker (VBG.src (𝟙 x)) ⊓ LinearMap.ker (VBG.tgt (𝟙 x)) := ⟨c.2, hc⟩
    rw [hbot (𝟙 x), Submodule.mem_bot] at hmem; exact Subtype.ext hmem

/-- Image of `ker (src g)` under `tgt g` equals `range (coreAnchor y)`. -/
theorem map_ker_src_tgt {x y : M} (g : x ⟶ y) :
    (LinearMap.ker (VBG.src g)).map (VBG.tgt g) = LinearMap.range (VBG.coreAnchor y) := by
  ext e; refine ⟨?_, fun ⟨c, hc⟩ ↦ ⟨VBG.rCoreTrans g c, VBG.src_rCoreTrans g c, by simpa using hc⟩⟩
  rintro ⟨v, hv, rfl⟩; refine ⟨(VBG.coreEquivKerSrc g).symm ⟨v, hv⟩, ?_⟩
  rw [← VBG.tgt_rCoreTrans g,
    show VBG.rCoreTrans g ((VBG.coreEquivKerSrc g).symm ⟨v, hv⟩) = v from
      congrArg Subtype.val ((VBG.coreEquivKerSrc g).apply_symm_apply ⟨v, hv⟩)]

/-- Image of `ker (tgt g)` under `src g` equals `range (coreAnchor x)`. -/
theorem map_ker_tgt_src {x y : M} (g : x ⟶ y) :
    (LinearMap.ker (VBG.tgt g)).map (VBG.src g) = LinearMap.range (VBG.coreAnchor x) := by
  ext e; refine ⟨?_, fun ⟨c, hc⟩ ↦ ⟨-VBG.lCoreTrans g c, by simp, by simpa using hc⟩⟩
  rintro ⟨v, hv, rfl⟩; refine ⟨-(VBG.coreEquivKerTgt g).symm ⟨v, hv⟩, ?_⟩
  rw [map_neg, ← VBG.src_lCoreTrans g,
    show VBG.lCoreTrans g ((VBG.coreEquivKerTgt g).symm ⟨v, hv⟩) = v from
      congrArg Subtype.val ((VBG.coreEquivKerTgt g).apply_symm_apply ⟨v, hv⟩)]

/-- Preimage of `range (coreAnchor x)` under `src g` equals `ker (src g) ⊔ ker (tgt g)`. -/
theorem comap_range_coreAnchor_src {x y : M} (g : x ⟶ y) :
    (LinearMap.range (VBG.coreAnchor x)).comap (VBG.src g) =
      LinearMap.ker (VBG.src g) ⊔ LinearMap.ker (VBG.tgt g) := by
  ext v; simp only [Submodule.mem_comap, ← VBG.map_ker_tgt_src g, Submodule.mem_map,
    Submodule.mem_sup, LinearMap.mem_ker]
  exact ⟨fun ⟨v₂, hv₂, hs⟩ ↦ ⟨v - v₂, by simp [hs], v₂, hv₂, sub_add_cancel v v₂⟩,
    fun ⟨_, hv₁, v₂, hv₂, hv⟩ ↦ ⟨v₂, hv₂, by rw [← hv]; simp [hv₁]⟩⟩

/-- Preimage of `range (coreAnchor y)` under `tgt g` equals `ker (src g) ⊔ ker (tgt g)`. -/
theorem comap_range_coreAnchor_tgt {x y : M} (g : x ⟶ y) :
    (LinearMap.range (VBG.coreAnchor y)).comap (VBG.tgt g) =
      LinearMap.ker (VBG.src g) ⊔ LinearMap.ker (VBG.tgt g) := by
  ext v; simp only [Submodule.mem_comap, ← VBG.map_ker_src_tgt g, Submodule.mem_map,
    Submodule.mem_sup, LinearMap.mem_ker]
  exact ⟨fun ⟨v₁, hv₁, ht⟩ ↦ ⟨v₁, hv₁, v - v₁, by simp [ht], add_sub_cancel v₁ v⟩,
    fun ⟨v₁, hv₁, _, hv₂, hv⟩ ↦ ⟨v₁, hv₁, by rw [← hv]; simp [hv₂]⟩⟩

/-- Fiberwise linear isomorphism `V g / (ker s̃_g ⊔ ker t̃_g) ≃ₗ[R] E x / range ∂_x` induced by
`src g`. -/
noncomputable def quotKerSrcSupKerTgtEquivSrc {x y : M} (g : x ⟶ y) :
    (V g ⧸ (LinearMap.ker (VBG.src g) ⊔ LinearMap.ker (VBG.tgt g))) ≃ₗ[R]
      (E x ⧸ LinearMap.range (VBG.coreAnchor x)) :=
  quotEquivOfComapEq (VBG.src g) _ _ (VBG.comap_range_coreAnchor_src g) (VBG.src_surjective g)

@[simp] theorem quotKerSrcSupKerTgtEquivSrc_mk {x y : M} (g : x ⟶ y) (v : V g) :
    VBG.quotKerSrcSupKerTgtEquivSrc g (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (VBG.src g v) := rfl

/-- Fiberwise linear isomorphism `V g / (ker s̃_g ⊔ ker t̃_g) ≃ₗ[R] E y / range ∂_y` induced by
`tgt g`. -/
noncomputable def quotKerSrcSupKerTgtEquivTgt {x y : M} (g : x ⟶ y) :
    (V g ⧸ (LinearMap.ker (VBG.src g) ⊔ LinearMap.ker (VBG.tgt g))) ≃ₗ[R]
      (E y ⧸ LinearMap.range (VBG.coreAnchor y)) :=
  quotEquivOfComapEq (VBG.tgt g) _ _ (VBG.comap_range_coreAnchor_tgt g) (VBG.tgt_surjective g)

@[simp] theorem quotKerSrcSupKerTgtEquivTgt_mk {x y : M} (g : x ⟶ y) (v : V g) :
    VBG.quotKerSrcSupKerTgtEquivTgt g (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (VBG.tgt g v) := rfl

/-- Canonical groupoid representation on the cokernel bundle `E x / range ∂_x`, induced by
`tgt g ∘ (src g)⁻¹` on normal-bundle quotients. -/
noncomputable def sideRep {x y : M} (g : x ⟶ y) :
    (E x ⧸ LinearMap.range (VBG.coreAnchor x)) ≃ₗ[R]
      (E y ⧸ LinearMap.range (VBG.coreAnchor y)) :=
  (VBG.quotKerSrcSupKerTgtEquivSrc g).symm.trans (VBG.quotKerSrcSupKerTgtEquivTgt g)

/-- On any arrow vector `v ∈ V g`, `sideRep g` maps `[src g v]` to `[tgt g v]`. -/
@[simp] theorem sideRep_mk_src {x y : M} (g : x ⟶ y) (v : V g) :
    VBG.sideRep g (Submodule.Quotient.mk (VBG.src g v)) = Submodule.Quotient.mk (VBG.tgt g v) := by
  change VBG.quotKerSrcSupKerTgtEquivTgt g ((VBG.quotKerSrcSupKerTgtEquivSrc g).symm
    (VBG.quotKerSrcSupKerTgtEquivSrc g (Submodule.Quotient.mk v))) = _
  rw [(VBG.quotKerSrcSupKerTgtEquivSrc g).symm_apply_apply]; rfl

/-- `sideRep` acts as the identity on identity arrows. -/
@[simp] theorem sideRep_id (x : M) :
    VBG.sideRep (𝟙 x) = LinearEquiv.refl R (E x ⧸ LinearMap.range (VBG.coreAnchor x)) := by
  ext q; obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simpa using VBG.sideRep_mk_src (𝟙 x) (VBG.unit x e)

/-- `sideRep` is functorial under arrow composition. -/
theorem sideRep_comp {x y z : M} (g : x ⟶ y) (h : y ⟶ z)
    (q : E x ⧸ LinearMap.range (VBG.coreAnchor x)) :
    VBG.sideRep (g ≫ h) q = VBG.sideRep h (VBG.sideRep g q) := by
  obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨v, rfl⟩ := VBG.src_surjective g e; obtain ⟨w, hw⟩ := VBG.src_surjective h (VBG.tgt g v)
  have hc := VBG.sideRep_mk_src (g ≫ h) (VBG.comp v w hw.symm)
  simp only [VBG.src_comp, VBG.tgt_comp] at hc
  rw [hc, VBG.sideRep_mk_src g v, ← hw, VBG.sideRep_mk_src h w]

end CoreCohomology

/-! ### VB-groupoid morphisms, pullbacks, natural transformations, and VB-Morita maps -/

section Morphisms

variable {R : Type*} [CommRing R]
  {M₁ : Type u₁} [Groupoid.{v₁} M₁] {M₂ : Type u₂} [Groupoid.{v₂} M₂]
  {E₁ : M₁ → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module R (E₁ x)]
  {V₁ : ∀ {x y : M₁}, (x ⟶ y) → Type*}
  [∀ {x y} (g : x ⟶ y), AddCommGroup (V₁ g)] [∀ {x y} (g : x ⟶ y), Module R (V₁ g)]
  {E₂ : M₂ → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module R (E₂ x)]
  {V₂ : ∀ {x y : M₂}, (x ⟶ y) → Type*}
  [∀ {x y} (g : x ⟶ y), AddCommGroup (V₂ g)] [∀ {x y} (g : x ⟶ y), Module R (V₂ g)]
/-- A morphism of VB-groupoids `Φ : VBG₁ → VBG₂` covering a functor `toFunctor : M₁ ⥤ M₂`,
consisting of fiberwise `R`-linear maps on base and arrow bundles commuting with `src`, `tgt`,
`unit`, and `comp`. -/
structure Hom (VBG₁ : VBGroupoid R M₁ E₁ V₁) (VBG₂ : VBGroupoid R M₂ E₂ V₂) where
  /-- The underlying functor between base groupoids. -/
  toFunctor : M₁ ⥤ M₂
  /-- Fiberwise `R`-linear map on base bundles. -/
  baseMap : ∀ x : M₁, E₁ x →ₗ[R] E₂ (toFunctor.obj x)
  /-- Fiberwise `R`-linear map on arrow bundles. -/
  arrowMap : ∀ {x y : M₁} (g : x ⟶ y), V₁ g →ₗ[R] V₂ (toFunctor.map g)
  /-- Compatibility with source maps. -/
  map_src : ∀ {x y : M₁} (g : x ⟶ y) (v : V₁ g),
    VBG₂.src (toFunctor.map g) (arrowMap g v) = baseMap x (VBG₁.src g v)
  /-- Compatibility with target maps. -/
  map_tgt : ∀ {x y : M₁} (g : x ⟶ y) (v : V₁ g),
    VBG₂.tgt (toFunctor.map g) (arrowMap g v) = baseMap y (VBG₁.tgt g v)
  /-- Compatibility with unit maps. -/
  map_unit : ∀ (x : M₁) (e : E₁ x),
    fiberCast R (toFunctor.map_id x) (arrowMap (𝟙 x) (VBG₁.unit x e)) =
      VBG₂.unit (toFunctor.obj x) (baseMap x e)
  /-- Compatibility with composition. -/
  map_comp : ∀ {x y z : M₁} {g : x ⟶ y} {h : y ⟶ z} {v : V₁ g} {w : V₁ h}
    (hvw : VBG₁.tgt g v = VBG₁.src h w),
    fiberCast R (toFunctor.map_comp g h) (arrowMap (g ≫ h) (VBG₁.comp v w hvw)) =
      VBG₂.comp (arrowMap g v) (arrowMap h w) (by rw [map_tgt, map_src, hvw])

namespace Hom

variable {VBG₁ : VBGroupoid R M₁ E₁ V₁} {VBG₂ : VBGroupoid R M₂ E₂ V₂}
/-- Arrow maps commute with dependent-fiber transport `fiberCast`. -/
theorem arrowMap_fiberCast (Φ : VBG₁.Hom VBG₂) {x y : M₁} {g₁ g₂ : x ⟶ y} (h : g₁ = g₂)
    (v : V₁ g₁) :
    Φ.arrowMap g₂ (fiberCast R h v) =
      fiberCast R (congrArg Φ.toFunctor.map h) (Φ.arrowMap g₁ v) := by subst h; rfl

/-- Compatibility with inversion (derived from uniqueness of inverses). -/
@[simp] theorem map_inv (Φ : VBG₁.Hom VBG₂) {x y : M₁} (g : x ⟶ y) (v : V₁ g) :
    fiberCast R (by simp) (Φ.arrowMap (Groupoid.inv g) (VBG₁.inv g v)) =
      VBG₂.inv (Φ.toFunctor.map g) (Φ.arrowMap g v) := by
  apply VBG₂.eq_inv_of_comp_eq_unit_right (v := Φ.arrowMap g v)
    (hvw := by simp [Φ.map_tgt, Φ.map_src])
  rw [VBG₂.comp_fiberCast_right, fiberCast_fiberCast, ← Φ.map_comp (by simp),
    fiberCast_fiberCast, Φ.map_src]
  have hr := congrArg (Φ.arrowMap (𝟙 x)) (VBG₁.comp_inv_right v)
  rw [Φ.arrowMap_fiberCast] at hr; rw [← Φ.map_unit x (VBG₁.src g v), ← hr, fiberCast_fiberCast]

/-- The identity VB-groupoid morphism. -/
def id (VBG : VBGroupoid R M₁ E₁ V₁) : VBG.Hom VBG where
  toFunctor := 𝟭 M₁; baseMap _ := LinearMap.id; arrowMap _ := LinearMap.id
  map_src _ _ := rfl; map_tgt _ _ := rfl; map_unit _ _ := rfl; map_comp _ := rfl

@[simp] theorem id_toFunctor : (Hom.id VBG₁).toFunctor = 𝟭 M₁ := rfl

@[simp] theorem id_baseMap (x : M₁) : (Hom.id VBG₁).baseMap x = LinearMap.id := rfl

@[simp] theorem id_arrowMap {x y : M₁} (g : x ⟶ y) :
    (Hom.id VBG₁).arrowMap g = LinearMap.id := rfl

/-- Induced `R`-linear map on core fibers `core x →ₗ[R] core (Φ.toFunctor.obj x)`. -/
def coreMap (Φ : VBG₁.Hom VBG₂) (x : M₁) : VBG₁.core x →ₗ[R] VBG₂.core (Φ.toFunctor.obj x) where
  toFun c := ⟨fiberCast R (Φ.toFunctor.map_id x) (Φ.arrowMap (𝟙 x) c.1), by simp [Φ.map_src]⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem coreMap_apply (Φ : VBG₁.Hom VBG₂) (x : M₁) (c : VBG₁.core x) :
    (Φ.coreMap x c : V₂ (𝟙 (Φ.toFunctor.obj x))) =
      fiberCast R (Φ.toFunctor.map_id x) (Φ.arrowMap (𝟙 x) c.1) := rfl

/-- The core map intertwines the core-anchor maps: `∂₂ ∘ Φ_core = Φ_base ∘ ∂₁`. -/
theorem coreAnchor_coreMap (Φ : VBG₁.Hom VBG₂) (x : M₁) (c : VBG₁.core x) :
    VBG₂.coreAnchor (Φ.toFunctor.obj x) (Φ.coreMap x c) = Φ.baseMap x (VBG₁.coreAnchor x c) := by
  simp [coreAnchor_apply, Φ.map_tgt]

/-- Compatibility of `arrowMap` with right core translation. -/
@[simp] theorem map_rCoreTrans (Φ : VBG₁.Hom VBG₂) {x y : M₁} (g : x ⟶ y) (c : VBG₁.core y) :
    Φ.arrowMap g (VBG₁.rCoreTrans g c) = VBG₂.rCoreTrans (Φ.toFunctor.map g) (Φ.coreMap y c) := by
  rw [rCoreTrans_def, rCoreTrans_def, Φ.arrowMap_fiberCast]
  have hmc := (Φ.map_comp (g := g) (h := 𝟙 y) (v := (0 : V₁ g)) (w := c.1) (by simp)).trans
    (VBG₂.comp_congr (map_zero (Φ.arrowMap g)) rfl (by simp [Φ.map_src]))
  rw [(fiberCast_eq_iff R (Φ.toFunctor.map_comp g (𝟙 y)) _ _).mp hmc, fiberCast_fiberCast,
    VBG₂.comp_congr rfl (Hom.coreMap_apply Φ y c), VBG₂.comp_fiberCast_right, fiberCast_fiberCast]

/-- Compatibility of `arrowMap` with left core translation. -/
@[simp] theorem map_lCoreTrans (Φ : VBG₁.Hom VBG₂) {x y : M₁} (g : x ⟶ y) (c : VBG₁.core x) :
    Φ.arrowMap g (VBG₁.lCoreTrans g c) = VBG₂.lCoreTrans (Φ.toFunctor.map g) (Φ.coreMap x c) := by
  rw [lCoreTrans_def, lCoreTrans_def, map_neg, Φ.arrowMap_fiberCast]; congr 1
  have hmc := (Φ.map_comp (g := Groupoid.inv (𝟙 x)) (h := g) (v := VBG₁.inv (𝟙 x) c.1)
    (w := (0 : V₁ g)) (by simp)).trans
    (VBG₂.comp_congr rfl (map_zero (Φ.arrowMap g)) (by simp [Φ.map_tgt]))
  rw [(fiberCast_eq_iff R (Φ.toFunctor.map_comp (Groupoid.inv (𝟙 x)) g) _ _).mp hmc,
    fiberCast_fiberCast]
  have hi : Φ.arrowMap (Groupoid.inv (𝟙 x)) (VBG₁.inv (𝟙 x) c.1) =
      fiberCast R (by simp) (VBG₂.inv (𝟙 (Φ.toFunctor.obj x)) (Φ.coreMap x c).1) := by
    rw [(fiberCast_eq_iff R (by simp) _ _).mp (Φ.map_inv (𝟙 x) c.1), coreMap_apply,
      VBG₂.inv_fiberCast, fiberCast_fiberCast]
  rw [VBG₂.comp_congr hi rfl, VBG₂.comp_fiberCast_left, fiberCast_fiberCast]

/-- Induced `R`-linear map on `ker ∂`: `ker (∂₁ x) →ₗ[R] ker (∂₂ (F x))`. -/
def kerCoreAnchorMap (Φ : VBG₁.Hom VBG₂) (x : M₁) :
    LinearMap.ker (VBG₁.coreAnchor x) →ₗ[R]
      LinearMap.ker (VBG₂.coreAnchor (Φ.toFunctor.obj x)) where
  toFun c := ⟨Φ.coreMap x c.1, by
    rw [LinearMap.mem_ker, Φ.coreAnchor_coreMap, LinearMap.mem_ker.mp c.2, map_zero]⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem kerCoreAnchorMap_apply (Φ : VBG₁.Hom VBG₂) (x : M₁)
    (c : LinearMap.ker (VBG₁.coreAnchor x)) : (Φ.kerCoreAnchorMap x c).1 = Φ.coreMap x c.1 := rfl

/-- Induced `R`-linear map on `coker ∂`: `E₁ x / range ∂₁ →ₗ[R] E₂ (F x) / range ∂₂`. -/
def cokerCoreAnchorMap (Φ : VBG₁.Hom VBG₂) (x : M₁) :
    (E₁ x ⧸ LinearMap.range (VBG₁.coreAnchor x)) →ₗ[R]
      (E₂ (Φ.toFunctor.obj x) ⧸ LinearMap.range (VBG₂.coreAnchor (Φ.toFunctor.obj x))) :=
  Submodule.mapQ _ _ (Φ.baseMap x)
    (by rintro _ ⟨c, rfl⟩; exact ⟨Φ.coreMap x c, Φ.coreAnchor_coreMap x c⟩)

@[simp] theorem cokerCoreAnchorMap_mk (Φ : VBG₁.Hom VBG₂) (x : M₁) (e : E₁ x) :
    Φ.cokerCoreAnchorMap x (Submodule.Quotient.mk e) = Submodule.Quotient.mk (Φ.baseMap x e) := rfl

/-- `cokerCoreAnchorMap` intertwines the canonical side representations `sideRep`. -/
theorem cokerCoreAnchorMap_sideRep (Φ : VBG₁.Hom VBG₂) {x y : M₁} (g : x ⟶ y)
    (q : E₁ x ⧸ LinearMap.range (VBG₁.coreAnchor x)) :
    Φ.cokerCoreAnchorMap y (VBG₁.sideRep g q) =
      VBG₂.sideRep (Φ.toFunctor.map g) (Φ.cokerCoreAnchorMap x q) := by
  obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨v, rfl⟩ := VBG₁.src_surjective g e
  rw [VBG₁.sideRep_mk_src, cokerCoreAnchorMap_mk, cokerCoreAnchorMap_mk,
    ← Φ.map_src g v, ← Φ.map_tgt g v, VBG₂.sideRep_mk_src]

/-- Induced `R`-linear map on normal arrow quotients `V₁ g / (ker s̃₁ ⊔ ker t̃₁) →ₗ[R]
V₂ (F g) / (ker s̃₂ ⊔ ker t̃₂)`. -/
def quotArrowMap (Φ : VBG₁.Hom VBG₂) {x y : M₁} (g : x ⟶ y) :
    (V₁ g ⧸ (LinearMap.ker (VBG₁.src g) ⊔ LinearMap.ker (VBG₁.tgt g))) →ₗ[R]
      (V₂ (Φ.toFunctor.map g) ⧸ (LinearMap.ker (VBG₂.src (Φ.toFunctor.map g)) ⊔
        LinearMap.ker (VBG₂.tgt (Φ.toFunctor.map g)))) :=
  Submodule.mapQ _ _ (Φ.arrowMap g) (sup_le
    (fun v hv ↦ Submodule.mem_sup_left
      (by rw [LinearMap.mem_ker, Φ.map_src, LinearMap.mem_ker.mp hv, map_zero]))
    (fun v hv ↦ Submodule.mem_sup_right
      (by rw [LinearMap.mem_ker, Φ.map_tgt, LinearMap.mem_ker.mp hv, map_zero])))

@[simp] theorem quotArrowMap_mk (Φ : VBG₁.Hom VBG₂) {x y : M₁} (g : x ⟶ y) (v : V₁ g) :
    Φ.quotArrowMap g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (Φ.arrowMap g v) := rfl

/-- Commutative square intertwining `quotArrowMap` with `cokerCoreAnchorMap` via `src`. -/
theorem quotKerSrcSupKerTgtEquivSrc_quotArrowMap (Φ : VBG₁.Hom VBG₂) {x y : M₁} (g : x ⟶ y)
    (q : V₁ g ⧸ (LinearMap.ker (VBG₁.src g) ⊔ LinearMap.ker (VBG₁.tgt g))) :
    VBG₂.quotKerSrcSupKerTgtEquivSrc (Φ.toFunctor.map g) (Φ.quotArrowMap g q) =
      Φ.cokerCoreAnchorMap x (VBG₁.quotKerSrcSupKerTgtEquivSrc g q) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q; simp [Φ.map_src]

section Comp

variable {M₃ : Type u₃} [Groupoid.{v₃} M₃]
  {E₃ : M₃ → Type*} [∀ x, AddCommGroup (E₃ x)] [∀ x, Module R (E₃ x)]
  {V₃ : ∀ {x y : M₃}, (x ⟶ y) → Type*}
  [∀ {x y} (g : x ⟶ y), AddCommGroup (V₃ g)] [∀ {x y} (g : x ⟶ y), Module R (V₃ g)]
  {VBG₃ : VBGroupoid R M₃ E₃ V₃}

/-- Composition of VB-groupoid morphisms `Ψ.comp Φ : VBG₁ → VBG₃`. -/
def comp (Ψ : VBG₂.Hom VBG₃) (Φ : VBG₁.Hom VBG₂) : VBG₁.Hom VBG₃ where
  toFunctor := Φ.toFunctor ⋙ Ψ.toFunctor
  baseMap x := (Ψ.baseMap (Φ.toFunctor.obj x)).comp (Φ.baseMap x)
  arrowMap g := (Ψ.arrowMap (Φ.toFunctor.map g)).comp (Φ.arrowMap g)
  map_src g v := by simp [Ψ.map_src, Φ.map_src]
  map_tgt g v := by simp [Ψ.map_tgt, Φ.map_tgt]
  map_unit x e := by
    dsimp only [LinearMap.comp_apply, Functor.comp_obj]
    have h1 := congrArg (Ψ.arrowMap (𝟙 (Φ.toFunctor.obj x))) (Φ.map_unit x e)
    rw [Ψ.arrowMap_fiberCast] at h1; rw [← Ψ.map_unit, ← h1, fiberCast_fiberCast]
  map_comp {x y z} {g h} {v w} hvw := by
    dsimp only [LinearMap.comp_apply, Functor.comp_map]
    have h1 := congrArg (Ψ.arrowMap (Φ.toFunctor.map g ≫ Φ.toFunctor.map h)) (Φ.map_comp hvw)
    rw [Ψ.arrowMap_fiberCast] at h1
    rw [← Ψ.map_comp (by rw [Φ.map_tgt, Φ.map_src, hvw]), ← h1, fiberCast_fiberCast]

@[simp] theorem comp_toFunctor (Ψ : VBG₂.Hom VBG₃) (Φ : VBG₁.Hom VBG₂) :
    (Ψ.comp Φ).toFunctor = Φ.toFunctor ⋙ Ψ.toFunctor := rfl

/-- Base-map evaluation of a composite morphism. -/
theorem comp_baseMap (Ψ : VBG₂.Hom VBG₃) (Φ : VBG₁.Hom VBG₂) (x : M₁) (e : E₁ x) :
    (Ψ.comp Φ).baseMap x e = Ψ.baseMap (Φ.toFunctor.obj x) (Φ.baseMap x e) := rfl

/-- Arrow-map evaluation of a composite morphism. -/
theorem comp_arrowMap (Ψ : VBG₂.Hom VBG₃) (Φ : VBG₁.Hom VBG₂) {x y : M₁}
    (g : x ⟶ y) (v : V₁ g) :
    (Ψ.comp Φ).arrowMap g v = Ψ.arrowMap (Φ.toFunctor.map g) (Φ.arrowMap g v) := rfl

/-- Core-map evaluation of a composite morphism. -/
theorem comp_coreMap (Ψ : VBG₂.Hom VBG₃) (Φ : VBG₁.Hom VBG₂) (x : M₁) (c : VBG₁.core x) :
    (Ψ.comp Φ).coreMap x c = Ψ.coreMap (Φ.toFunctor.obj x) (Φ.coreMap x c) := by
  ext; simp only [coreMap_apply, comp_arrowMap, Ψ.arrowMap_fiberCast, fiberCast_fiberCast]; rfl

/-- Kernel core-anchor map of a composite morphism. -/
theorem comp_kerCoreAnchorMap (Ψ : VBG₂.Hom VBG₃) (Φ : VBG₁.Hom VBG₂) (x : M₁)
    (c : LinearMap.ker (VBG₁.coreAnchor x)) :
    (Ψ.comp Φ).kerCoreAnchorMap x c =
      Ψ.kerCoreAnchorMap (Φ.toFunctor.obj x) (Φ.kerCoreAnchorMap x c) :=
  Subtype.ext (comp_coreMap Ψ Φ x c.1)

/-- Cokernel core-anchor map of a composite morphism. -/
theorem comp_cokerCoreAnchorMap (Ψ : VBG₂.Hom VBG₃) (Φ : VBG₁.Hom VBG₂) (x : M₁)
    (q : E₁ x ⧸ LinearMap.range (VBG₁.coreAnchor x)) :
    (Ψ.comp Φ).cokerCoreAnchorMap x q =
      Ψ.cokerCoreAnchorMap (Φ.toFunctor.obj x) (Φ.cokerCoreAnchorMap x q) := by
  obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl

end Comp

end Hom

/-! ### Pullback VB-groupoid and pullback factorization -/

/-- Fiber transport on a pullback arrow family agrees with transport along the mapped equality. -/
theorem fiberCast_pullback (F : M₁ ⥤ M₂) {x y : M₁} {g₁ g₂ : x ⟶ y} (h : g₁ = g₂)
    (v : V₂ (F.map g₁)) :
    fiberCast R (V := fun {a b} (k : a ⟶ b) ↦ V₂ (F.map k)) h v =
      fiberCast R (congrArg F.map h) v := by subst h; rfl

/-- The pullback VB-groupoid `F* VBG₂` along a functor `F : M₁ ⥤ M₂`. -/
def pullback (VBG₂ : VBGroupoid R M₂ E₂ V₂) (F : M₁ ⥤ M₂) :
    VBGroupoid R M₁ (fun x ↦ E₂ (F.obj x)) (fun g ↦ V₂ (F.map g)) where
  src g := VBG₂.src (F.map g); tgt g := VBG₂.tgt (F.map g)
  src_surjective g := VBG₂.src_surjective (F.map g)
  unit x := (fiberCast R (F.map_id x).symm).toLinearMap.comp (VBG₂.unit (F.obj x))
  inv g := (fiberCast R (by simp)).toLinearMap.comp (VBG₂.inv (F.map g))
  comp {x y z} {g h} v w hvw := fiberCast R (F.map_comp g h).symm (VBG₂.comp v w hvw)
  comp_add h₁ h₂ := by rw [VBG₂.comp_add h₁ h₂, map_add]
  comp_smul r hvw := by rw [VBG₂.comp_smul r hvw, map_smul]
  src_unit _ _ := by simp
  tgt_unit _ _ := by simp
  src_comp _ := by simp
  tgt_comp _ := by simp
  comp_unit_left v := by
    rw [fiberCast_pullback, fiberCast_fiberCast]; dsimp only [LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]; rw [VBG₂.comp_fiberCast_left, fiberCast_fiberCast]
    exact VBG₂.comp_unit_left v
  comp_unit_right v := by
    rw [fiberCast_pullback, fiberCast_fiberCast]; dsimp only [LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]; rw [VBG₂.comp_fiberCast_right, fiberCast_fiberCast]
    exact VBG₂.comp_unit_right v
  comp_assoc huv hvt := by
    rw [fiberCast_pullback, fiberCast_fiberCast, VBG₂.comp_fiberCast_left,
      VBG₂.comp_fiberCast_right, fiberCast_fiberCast, ← VBG₂.comp_assoc huv hvt,
      fiberCast_fiberCast, fiberCast_fiberCast]
  src_inv _ _ := by simp
  tgt_inv _ _ := by simp
  comp_inv_right {x _ _} v := by
    rw [fiberCast_pullback, fiberCast_fiberCast]; dsimp only [LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]; rw [VBG₂.comp_fiberCast_right, fiberCast_fiberCast]
    exact (fiberCast_eq_iff R (F.map_id x) _ _).mp
      (by rw [fiberCast_fiberCast]; exact VBG₂.comp_inv_right v)
  comp_inv_left {_ y _} v := by
    rw [fiberCast_pullback, fiberCast_fiberCast]; dsimp only [LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]; rw [VBG₂.comp_fiberCast_left, fiberCast_fiberCast]
    exact (fiberCast_eq_iff R (F.map_id y) _ _).mp
      (by rw [fiberCast_fiberCast]; exact VBG₂.comp_inv_left v)

/-- The canonical VB-groupoid morphism `F* VBG₂ → VBG₂` covering `F`. -/
def pullbackHom (VBG₂ : VBGroupoid R M₂ E₂ V₂) (F : M₁ ⥤ M₂) :
    (VBG₂.pullback F).Hom VBG₂ where
  toFunctor := F; baseMap _ := LinearMap.id; arrowMap _ := LinearMap.id
  map_src _ _ := rfl; map_tgt _ _ := rfl
  map_unit _ _ := by simp [pullback]
  map_comp _ := by simp [pullback]

@[simp] theorem pullbackHom_toFunctor (VBG₂ : VBGroupoid R M₂ E₂ V₂) (F : M₁ ⥤ M₂) :
    (VBG₂.pullbackHom F).toFunctor = F := rfl

@[simp] theorem pullbackHom_baseMap (VBG₂ : VBGroupoid R M₂ E₂ V₂) (F : M₁ ⥤ M₂) (x : M₁) :
    (VBG₂.pullbackHom F).baseMap x = LinearMap.id := rfl

@[simp] theorem pullbackHom_arrowMap (VBG₂ : VBGroupoid R M₂ E₂ V₂) (F : M₁ ⥤ M₂)
    {x y : M₁} (g : x ⟶ y) : (VBG₂.pullbackHom F).arrowMap g = LinearMap.id := rfl

/-- Canonical linear equivalence `(F* VBG₂).core x ≃ₗ[R] VBG₂.core (F.obj x)`. -/
def pullbackCoreEquiv (VBG₂ : VBGroupoid R M₂ E₂ V₂) (F : M₁ ⥤ M₂) (x : M₁) :
    (VBG₂.pullback F).core x ≃ₗ[R] VBG₂.core (F.obj x) where
  toFun c := (VBG₂.pullbackHom F).coreMap x c
  map_add' c₁ c₂ := ((VBG₂.pullbackHom F).coreMap x).map_add c₁ c₂
  map_smul' r c := ((VBG₂.pullbackHom F).coreMap x).map_smul r c
  invFun c := ⟨fiberCast R (F.map_id x).symm c.1, by simp [pullback]⟩
  left_inv c := by
    ext; change fiberCast R (F.map_id x).symm (fiberCast R (F.map_id x) c.1) = _; simp
  right_inv c := by
    ext; change fiberCast R (F.map_id x) (fiberCast R (F.map_id x).symm c.1) = _; simp

@[simp] theorem pullbackCoreEquiv_apply (VBG₂ : VBGroupoid R M₂ E₂ V₂) (F : M₁ ⥤ M₂) (x : M₁)
    (c : (VBG₂.pullback F).core x) :
    (VBG₂.pullbackCoreEquiv F x c : V₂ (𝟙 (F.obj x))) = fiberCast R (F.map_id x) c.1 := rfl

/-- `pullbackCoreEquiv` intertwines the core-anchor maps. -/
theorem pullbackCoreEquiv_coreAnchor (VBG₂ : VBGroupoid R M₂ E₂ V₂) (F : M₁ ⥤ M₂)
    (x : M₁) (c : (VBG₂.pullback F).core x) :
    VBG₂.coreAnchor (F.obj x) (VBG₂.pullbackCoreEquiv F x c) =
      (VBG₂.pullback F).coreAnchor x c := (VBG₂.pullbackHom F).coreAnchor_coreMap x c

/-- Canonical linear equivalence on `ker ∂` for a pullback VB-groupoid. -/
def pullbackKerCoreAnchorEquiv (VBG₂ : VBGroupoid R M₂ E₂ V₂) (F : M₁ ⥤ M₂) (x : M₁) :
    LinearMap.ker ((VBG₂.pullback F).coreAnchor x) ≃ₗ[R]
      LinearMap.ker (VBG₂.coreAnchor (F.obj x)) where
  toFun c := ⟨VBG₂.pullbackCoreEquiv F x c.1, by
    rw [LinearMap.mem_ker, VBG₂.pullbackCoreEquiv_coreAnchor]; exact c.2⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun c := ⟨(VBG₂.pullbackCoreEquiv F x).symm c.1, by
    rw [LinearMap.mem_ker, ← VBG₂.pullbackCoreEquiv_coreAnchor F x,
      LinearEquiv.apply_symm_apply]; exact c.2⟩
  left_inv c := Subtype.ext ((VBG₂.pullbackCoreEquiv F x).symm_apply_apply c.1)
  right_inv c := Subtype.ext ((VBG₂.pullbackCoreEquiv F x).apply_symm_apply c.1)

/-- The image of the core-anchor of `F* VBG₂` at `x` equals that of `VBG₂` at `F x`. -/
theorem range_pullback_coreAnchor (VBG₂ : VBGroupoid R M₂ E₂ V₂) (F : M₁ ⥤ M₂) (x : M₁) :
    LinearMap.range ((VBG₂.pullback F).coreAnchor x) =
      LinearMap.range (VBG₂.coreAnchor (F.obj x)) := by
  ext e
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨VBG₂.pullbackCoreEquiv F x c, by rw [pullbackCoreEquiv_coreAnchor, hc]⟩,
    fun ⟨c, hc⟩ ↦ ⟨(VBG₂.pullbackCoreEquiv F x).symm c, ?_⟩⟩
  rw [← VBG₂.pullbackCoreEquiv_coreAnchor F x, LinearEquiv.apply_symm_apply, hc]

/-- Base-preserving pullback factor `Φ.toPullback : VBG₁ → (Φ.toFunctor)* VBG₂` covering `𝟭 M₁`. -/
def Hom.toPullback {VBG₁ : VBGroupoid R M₁ E₁ V₁} {VBG₂ : VBGroupoid R M₂ E₂ V₂}
    (Φ : VBG₁.Hom VBG₂) : VBG₁.Hom (VBG₂.pullback Φ.toFunctor) where
  toFunctor := 𝟭 M₁; baseMap := Φ.baseMap; arrowMap := Φ.arrowMap
  map_src := Φ.map_src; map_tgt := Φ.map_tgt
  map_unit x e := by
    simp only [Functor.id_obj, Functor.id_map, fiberCast_rfl, LinearEquiv.refl_apply, pullback,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    exact (fiberCast_eq_iff R (Φ.toFunctor.map_id x) _ _).mp (Φ.map_unit x e)
  map_comp hvw := by
    simp only [Functor.id_map, fiberCast_rfl, LinearEquiv.refl_apply, pullback]
    exact (fiberCast_eq_iff R (Φ.toFunctor.map_comp _ _) _ _).mp (Φ.map_comp hvw)

@[simp] theorem Hom.toPullback_toFunctor {VBG₁ : VBGroupoid R M₁ E₁ V₁}
    {VBG₂ : VBGroupoid R M₂ E₂ V₂} (Φ : VBG₁.Hom VBG₂) : Φ.toPullback.toFunctor = 𝟭 M₁ := rfl

/-- Pullback factorization `Φ = pullbackHom ∘ toPullback` on morphisms. -/
theorem Hom.pullbackHom_comp_toPullback {VBG₁ : VBGroupoid R M₁ E₁ V₁}
    {VBG₂ : VBGroupoid R M₂ E₂ V₂} (Φ : VBG₁.Hom VBG₂) :
    (VBG₂.pullbackHom Φ.toFunctor).comp Φ.toPullback = Φ := by cases Φ; rfl

/-! ### VB-natural transformations and induced core-complex chain homotopies -/

/-- A linear (VB) natural transformation `α : Φ ⇒ Ψ` between VB-groupoid morphisms covering a
natural isomorphism `toNatIso : Φ.toFunctor ≅ Ψ.toFunctor`. -/
structure NatTrans {VBG₁ : VBGroupoid R M₁ E₁ V₁} {VBG₂ : VBGroupoid R M₂ E₂ V₂}
    (Φ Ψ : VBG₁.Hom VBG₂) where
  /-- The underlying natural isomorphism between base functors. -/
  toNatIso : Φ.toFunctor ≅ Ψ.toFunctor
  /-- Fiberwise `R`-linear component `E₁ x →ₗ[R] V₂ (α_x)`. -/
  hom : ∀ x : M₁, E₁ x →ₗ[R] V₂ (toNatIso.hom.app x)
  /-- Source compatibility: `s̃(α_x e) = Φ(e)`. -/
  src_hom : ∀ (x : M₁) (e : E₁ x), VBG₂.src (toNatIso.hom.app x) (hom x e) = Φ.baseMap x e
  /-- Target compatibility: `t̃(α_x e) = Ψ(e)`. -/
  tgt_hom : ∀ (x : M₁) (e : E₁ x), VBG₂.tgt (toNatIso.hom.app x) (hom x e) = Ψ.baseMap x e
  /-- Naturality equation: `Φ(v) ≫ α_y(t̃(v)) = α_x(s̃(v)) ≫ Ψ(v)`. -/
  naturality : ∀ {x y : M₁} (g : x ⟶ y) (v : V₁ g),
    fiberCast R (toNatIso.hom.naturality g)
      (VBG₂.comp (Φ.arrowMap g v) (hom y (VBG₁.tgt g v)) (by rw [Φ.map_tgt, src_hom])) =
      VBG₂.comp (hom x (VBG₁.src g v)) (Ψ.arrowMap g v) (by rw [tgt_hom, Ψ.map_src])

namespace NatTrans

variable {VBG₁ : VBGroupoid R M₁ E₁ V₁} {VBG₂ : VBGroupoid R M₂ E₂ V₂}
/-- Any VB-natural transformation `α : Φ ⇒ Ψ` intertwines the induced maps on `coker ∂` via the
canonical side representation `sideRep`. -/
theorem sideRep_cokerCoreAnchorMap {Φ Ψ : VBG₁.Hom VBG₂} (α : NatTrans Φ Ψ) (x : M₁)
    (q : E₁ x ⧸ LinearMap.range (VBG₁.coreAnchor x)) :
    VBG₂.sideRep (α.toNatIso.hom.app x) (Φ.cokerCoreAnchorMap x q) = Ψ.cokerCoreAnchorMap x q := by
  obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Hom.cokerCoreAnchorMap_mk, Hom.cokerCoreAnchorMap_mk, ← α.src_hom x e, ← α.tgt_hom x e,
    VBG₂.sideRep_mk_src]

/-- Any VB-natural transformation `α : Φ ⇒ Ψ` intertwines the induced maps on `ker ∂` via the
canonical kernel representation `kerRep`. -/
theorem kerRep_kerCoreAnchorMap {Φ Ψ : VBG₁.Hom VBG₂} (α : NatTrans Φ Ψ) (x : M₁)
    (c : LinearMap.ker (VBG₁.coreAnchor x)) :
    VBG₂.kerRep (α.toNatIso.hom.app x) (Φ.kerCoreAnchorMap x c) = Ψ.kerCoreAnchorMap x c := by
  apply (VBG₂.kerCoreAnchorEquivKerSrcInfKerTgtRight (α.toNatIso.hom.app x)).injective
  ext; simp only [kerCoreAnchorEquivKerSrcInfKerTgtRight_apply, VBG₂.rCoreTrans_kerRep]
  have hsrc : VBG₁.src (𝟙 x) c.1.1 = 0 := c.1.2
  have htgt : VBG₁.tgt (𝟙 x) c.1.1 = 0 := c.2
  rw [VBG₂.lCoreTrans_of_mem_ker_coreAnchor (α.toNatIso.hom.app x) (Φ.kerCoreAnchorMap x c),
    rCoreTrans_def]
  have hL : VBG₂.comp (Φ.kerCoreAnchorMap x c).1.1 (0 : V₂ (α.toNatIso.hom.app x))
      (by simp [Φ.map_tgt, htgt]) = fiberCast R (by simp) (VBG₂.comp (Φ.arrowMap (𝟙 x) c.1.1)
        (α.hom x (VBG₁.tgt (𝟙 x) c.1.1)) (by rw [Φ.map_tgt, α.src_hom])) := by
    rw [VBG₂.comp_congr (show (Φ.kerCoreAnchorMap x c).1.1 =
        fiberCast R (Φ.toFunctor.map_id x) (Φ.arrowMap (𝟙 x) c.1.1) from rfl)
      (show (0 : V₂ _) = α.hom x (VBG₁.tgt (𝟙 x) c.1.1) by simp [htgt])
      (by simp [Φ.map_tgt, htgt]), VBG₂.comp_fiberCast_left]
  have hR : VBG₂.comp (0 : V₂ (α.toNatIso.hom.app x)) (Ψ.kerCoreAnchorMap x c).1.1
      (by simp [Ψ.map_src, hsrc]) = fiberCast R (by simp) (VBG₂.comp
        (α.hom x (VBG₁.src (𝟙 x) c.1.1)) (Ψ.arrowMap (𝟙 x) c.1.1) (by rw [α.tgt_hom, Ψ.map_src])) :=
    by rw [VBG₂.comp_congr (show (0 : V₂ _) = α.hom x (VBG₁.src (𝟙 x) c.1.1) by simp [hsrc])
        (show (Ψ.kerCoreAnchorMap x c).1.1 =
          fiberCast R (Ψ.toFunctor.map_id x) (Ψ.arrowMap (𝟙 x) c.1.1) from rfl)
        (by simp [Ψ.map_src, hsrc]), VBG₂.comp_fiberCast_right]
  rw [hL, hR, fiberCast_fiberCast, fiberCast_fiberCast, ← α.naturality (𝟙 x) c.1.1,
    fiberCast_fiberCast]

/-- Transport of base-bundle fibers along an equality of objects `x₁ = x₂`. -/
def baseCast {x₁ x₂ : M₂} (h : x₁ = x₂) : E₂ x₁ ≃ₗ[R] E₂ x₂ := by
  subst h; exact LinearEquiv.refl R (E₂ x₁)

/-- Transport of arrow-bundle fibers along equalities of endpoints and arrows. -/
def arrowCast {x₁ x₂ y₁ y₂ : M₂} (hx : x₁ = x₂) (hy : y₁ = y₂) {g₁ : x₁ ⟶ y₁} {g₂ : x₂ ⟶ y₂}
    (hg : eqToHom hx.symm ≫ g₁ ≫ eqToHom hy = g₂) : V₂ g₁ ≃ₗ[R] V₂ g₂ := by
  subst hx; subst hy; simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg
  exact fiberCast R hg

/-- Transport of core fibers along an equality of objects `x₁ = x₂`. -/
def coreCast (VBG₂ : VBGroupoid R M₂ E₂ V₂) {x₁ x₂ : M₂} (h : x₁ = x₂) :
    VBG₂.core x₁ ≃ₗ[R] VBG₂.core x₂ := by subst h; exact LinearEquiv.refl R (VBG₂.core x₁)

/-- Chain homotopy `H_x : E₁ x →ₗ[R] VBG₂.core (Φ.toFunctor.obj x)` induced by a VB-natural
transformation covering the identity natural transformation on equal base functors. -/
def coreHomotopy {Φ Ψ : VBG₁.Hom VBG₂} (α : NatTrans Φ Ψ) (hF : Φ.toFunctor = Ψ.toFunctor)
    (hα : α.toNatIso = eqToIso hF) (x : M₁) :
    E₁ x →ₗ[R] VBG₂.core (Φ.toFunctor.obj x) where
  toFun e :=
    ⟨arrowCast (R := R) (V₂ := V₂) rfl (congrArg (fun F ↦ F.obj x) hF).symm
        (by rw [hα]; simp) (α.hom x e) -
      VBG₂.unit (Φ.toFunctor.obj x) (Φ.baseMap x e), by
      cases Φ; cases Ψ; dsimp only at hF; subst hF; simp [arrowCast, α.src_hom]⟩
  map_add' _ _ := by ext; simp [sub_add_sub_comm]
  map_smul' _ _ := by ext; simp [smul_sub]

/-- First chain-homotopy identity: `∂₂(H_x(e)) = Ψ(e) - Φ(e)`. -/
theorem coreAnchor_coreHomotopy {Φ Ψ : VBG₁.Hom VBG₂} (α : NatTrans Φ Ψ)
    (hF : Φ.toFunctor = Ψ.toFunctor) (hα : α.toNatIso = eqToIso hF) (x : M₁) (e : E₁ x) :
    VBG₂.coreAnchor (Φ.toFunctor.obj x) (α.coreHomotopy hF hα x e) =
      baseCast (R := R) (E₂ := E₂) (congrArg (fun F ↦ F.obj x) hF).symm (Ψ.baseMap x e) -
        Φ.baseMap x e := by
  cases Φ; cases Ψ; dsimp only at hF; subst hF
  simp [coreHomotopy, arrowCast, baseCast, α.tgt_hom]

/-- Second chain-homotopy identity: `H_x(∂₁(c)) = Ψ_core(c) - Φ_core(c)`. -/
theorem coreHomotopy_coreAnchor {Φ Ψ : VBG₁.Hom VBG₂} (α : NatTrans Φ Ψ)
    (hF : Φ.toFunctor = Ψ.toFunctor) (hα : α.toNatIso = eqToIso hF) (x : M₁)
    (c : VBG₁.core x) :
    α.coreHomotopy hF hα x (VBG₁.coreAnchor x c) =
      coreCast VBG₂ (congrArg (fun F ↦ F.obj x) hF).symm (Ψ.coreMap x c) - Φ.coreMap x c := by
  cases Φ; cases Ψ; dsimp only at hF; subst hF
  rename_i F b₁ a₁ ms₁ mt₁ mu₁ mc₁ b₂ a₂ ms₂ mt₂ mu₂ mc₂
  have happ : α.toNatIso.hom.app x = 𝟙 (F.obj x) := by rw [hα]; simp
  ext; dsimp only [coreHomotopy, arrowCast, coreCast, LinearEquiv.refl_apply, Submodule.coe_sub,
    LinearMap.coe_mk, AddHom.coe_mk, Hom.coreMap_apply]
  set c₁ := fiberCast R (F.map_id x) (a₁ (𝟙 x) c.1)
  set c₂ := fiberCast R (F.map_id x) (a₂ (𝟙 x) c.1)
  set ah := fiberCast R happ (α.hom x (VBG₁.coreAnchor x c))
  set Hc := ah - VBG₂.unit (F.obj x) (b₁ x (VBG₁.coreAnchor x c))
  have hc₁_tgt : VBG₂.tgt (𝟙 (F.obj x)) c₁ = b₁ x (VBG₁.coreAnchor x c) := by
    simp [c₁, mt₁, coreAnchor_apply]
  have hc₂_src : VBG₂.src (𝟙 (F.obj x)) c₂ = 0 := by simp [c₂, ms₂]
  have hHc_src : VBG₂.src (𝟙 (F.obj x)) Hc = 0 := by simp [Hc, ah, α.src_hom]
  have hR : fiberCast R (by rw [happ]; simp)
      (VBG₂.comp (α.hom x (VBG₁.src (𝟙 x) c.1)) (a₂ (𝟙 x) c.1) (by rw [α.tgt_hom, ms₂])) = c₂ := by
    have hEq := VBG₂.comp_congr (by simp : α.hom x (VBG₁.src (𝟙 x) c.1) = fiberCast R happ.symm 0)
      ((fiberCast_eq_iff R (F.map_id x) (a₂ (𝟙 x) c.1) c₂).mp rfl) (by rw [α.tgt_hom, ms₂])
    rw [VBG₂.comp_fiberCast_left, VBG₂.comp_fiberCast_right, fiberCast_fiberCast] at hEq
    rw [hEq, fiberCast_fiberCast]; simpa [hc₂_src] using VBG₂.comp_unit_left c₂
  have hL : fiberCast R (by rw [happ]; simp)
      (VBG₂.comp (a₁ (𝟙 x) c.1) (α.hom x (VBG₁.tgt (𝟙 x) c.1))
        (by rw [mt₁, α.src_hom])) = c₁ + Hc := by
    have hEq := VBG₂.comp_congr
      ((fiberCast_eq_iff R (F.map_id x) (a₁ (𝟙 x) c.1) c₁).mp rfl)
      ((fiberCast_eq_iff R happ (α.hom x (VBG₁.tgt (𝟙 x) c.1)) ah).mp rfl) (by rw [mt₁, α.src_hom])
    rw [VBG₂.comp_fiberCast_left, VBG₂.comp_fiberCast_right, fiberCast_fiberCast] at hEq
    rw [hEq, fiberCast_fiberCast, VBG₂.comp_congr (add_zero c₁).symm
      (show ah = VBG₂.unit (F.obj x) (VBG₂.tgt (𝟙 (F.obj x)) c₁) + Hc by simp [Hc, hc₁_tgt])
      (by simp [hc₁_tgt, ah, α.src_hom]), VBG₂.comp_add (by simp) (by simp [hHc_src]), map_add,
      VBG₂.comp_unit_right]
    congr 1; simpa [hHc_src] using VBG₂.comp_unit_left Hc
  have hnat := congrArg (fiberCast R (by rw [happ]; simp :
    α.toNatIso.hom.app x ≫ F.map (𝟙 x) = 𝟙 (F.obj x))) (α.naturality (𝟙 x) c.1)
  rw [fiberCast_fiberCast, hL, hR] at hnat; exact eq_sub_of_add_eq' hnat

end NatTrans

/-! ### VB-Morita morphisms, injective core-anchor invariance, and quotient action VB-groupoid -/

/-- A VB-groupoid morphism `Φ : VBG₁ → VBG₂` is a VB-Morita map if its underlying functor is an
equivalence of groupoids and it induces pointwise quasi-isomorphisms on the two-term core
complexes (bijections on `ker ∂` and `coker ∂`). -/
structure Hom.IsMorita {VBG₁ : VBGroupoid R M₁ E₁ V₁} {VBG₂ : VBGroupoid R M₂ E₂ V₂}
    (Φ : VBG₁.Hom VBG₂) : Prop where
  /-- The underlying base functor is an equivalence of groupoids. -/
  isEquivalence : Φ.toFunctor.IsEquivalence
  /-- Fiberwise bijection on `ker (coreAnchor)`. -/
  bijective_kerCoreAnchorMap : ∀ x : M₁, Function.Bijective (Φ.kerCoreAnchorMap x)
  /-- Fiberwise bijection on `coker (coreAnchor)`. -/
  bijective_cokerCoreAnchorMap : ∀ x : M₁, Function.Bijective (Φ.cokerCoreAnchorMap x)

namespace Hom.IsMorita

variable {VBG₁ : VBGroupoid R M₁ E₁ V₁} {VBG₂ : VBGroupoid R M₂ E₂ V₂}
/-- The identity morphism is VB-Morita. -/
theorem id (VBG : VBGroupoid R M₁ E₁ V₁) : (Hom.id VBG).IsMorita where
  isEquivalence := show (𝟭 M₁).IsEquivalence from inferInstance
  bijective_kerCoreAnchorMap _ := Function.bijective_id
  bijective_cokerCoreAnchorMap x :=
    ⟨fun q₁ q₂ h ↦ by
      obtain ⟨e₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨e₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂; exact h,
     fun q ↦ by
      obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact ⟨Submodule.Quotient.mk e, rfl⟩⟩

/-- Composition of VB-Morita morphisms is VB-Morita. -/
theorem comp {M₃ : Type u₃} [Groupoid.{v₃} M₃]
    {E₃ : M₃ → Type*} [∀ x, AddCommGroup (E₃ x)] [∀ x, Module R (E₃ x)]
    {V₃ : ∀ {x y : M₃}, (x ⟶ y) → Type*}
    [∀ {x y} (g : x ⟶ y), AddCommGroup (V₃ g)] [∀ {x y} (g : x ⟶ y), Module R (V₃ g)]
    {VBG₃ : VBGroupoid R M₃ E₃ V₃} {Φ : VBG₁.Hom VBG₂} {Ψ : VBG₂.Hom VBG₃}
    (hΨ : Ψ.IsMorita) (hΦ : Φ.IsMorita) : (Ψ.comp Φ).IsMorita where
  isEquivalence := by
    rw [Hom.comp_toFunctor]
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ Φ.toFunctor Ψ.toFunctor
      hΦ.isEquivalence hΨ.isEquivalence
  bijective_kerCoreAnchorMap x := by
    rw [show ((Ψ.comp Φ).kerCoreAnchorMap x : _ → _) =
      (Ψ.kerCoreAnchorMap (Φ.toFunctor.obj x)) ∘ (Φ.kerCoreAnchorMap x) from
      funext (Hom.comp_kerCoreAnchorMap Ψ Φ x)]
    exact (hΨ.bijective_kerCoreAnchorMap _).comp (hΦ.bijective_kerCoreAnchorMap x)
  bijective_cokerCoreAnchorMap x := by
    rw [show ((Ψ.comp Φ).cokerCoreAnchorMap x : _ → _) =
      (Ψ.cokerCoreAnchorMap (Φ.toFunctor.obj x)) ∘ (Φ.cokerCoreAnchorMap x) from
      funext (Hom.comp_cokerCoreAnchorMap Ψ Φ x)]
    exact (hΨ.bijective_cokerCoreAnchorMap _).comp (hΦ.bijective_cokerCoreAnchorMap x)

/-- The pullback factor `Φ.toPullback` covering `𝟭 M₁` is VB-Morita whenever `Φ` is VB-Morita. -/
theorem toPullback_isMorita {Φ : VBG₁.Hom VBG₂} (hΦ : Φ.IsMorita) : Φ.toPullback.IsMorita where
  isEquivalence := show (𝟭 M₁).IsEquivalence from inferInstance
  bijective_kerCoreAnchorMap x :=
    bijective_of_equiv_comp (e := (VBG₂.pullbackKerCoreAnchorEquiv Φ.toFunctor x).toEquiv)
      (by convert hΦ.bijective_kerCoreAnchorMap x using 1; funext c; ext
          change fiberCast R (Φ.toFunctor.map_id x) (fiberCast R rfl (Φ.arrowMap (𝟙 x) c.1.1)) =
            fiberCast R (Φ.toFunctor.map_id x) (Φ.arrowMap (𝟙 x) c.1.1); simp)
  bijective_cokerCoreAnchorMap x :=
    bijective_of_equiv_comp
      (e := (Submodule.quotEquivOfEq _ _ (VBG₂.range_pullback_coreAnchor Φ.toFunctor x)).toEquiv)
      (by convert hΦ.bijective_cokerCoreAnchorMap x using 1; funext q
          obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl)

/-- Morita invariance of injective core-anchor: for a VB-Morita map `Φ : VBG₁ → VBG₂`, the
core-anchor of `VBG₁` is fiberwise injective if and only if that of `VBG₂` is. -/
theorem coreAnchor_injective_iff {Φ : VBG₁.Hom VBG₂} (hΦ : Φ.IsMorita) :
    (∀ x : M₁, Function.Injective (VBG₁.coreAnchor x)) ↔
      (∀ y : M₂, Function.Injective (VBG₂.coreAnchor y)) := by
  refine ⟨fun h₁ y ↦ ?_, fun h₂ x ↦ ?_⟩
  · obtain ⟨x, ⟨iso⟩⟩ := hΦ.isEquivalence.essSurj.mem_essImage y
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro c hc
    have hker1 : ∀ a : LinearMap.ker (VBG₁.coreAnchor x), a = 0 :=
      fun a ↦ Subtype.ext (h₁ x (by rw [Submodule.coe_zero, map_zero]; exact a.2))
    set c₀ := (VBG₂.kerRep iso.hom).symm ⟨c, hc⟩
    obtain ⟨a, ha⟩ := (hΦ.bijective_kerCoreAnchorMap x).2 c₀
    have hc₀ : c₀ = 0 := by rw [← ha, hker1 a, map_zero]
    have hceq : (⟨c, hc⟩ : LinearMap.ker (VBG₂.coreAnchor y)) = 0 := by
      have h := (VBG₂.kerRep iso.hom).apply_symm_apply ⟨c, hc⟩
      change VBG₂.kerRep iso.hom c₀ = ⟨c, hc⟩ at h; rw [hc₀, map_zero] at h; exact h.symm
    exact congrArg Subtype.val hceq
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro c hc
    have h0 : Φ.kerCoreAnchorMap x ⟨c, hc⟩ = Φ.kerCoreAnchorMap x 0 := by
      rw [map_zero]; apply Subtype.ext; exact h₂ (Φ.toFunctor.obj x)
        (by rw [Submodule.coe_zero, map_zero]; exact (Φ.kerCoreAnchorMap x ⟨c, hc⟩).2)
    exact congrArg Subtype.val ((hΦ.bijective_kerCoreAnchorMap x).1 h0)

/-- For a VB-Morita map `Φ`, `Φ_base(e) ∈ range ∂₂` if and only if `e ∈ range ∂₁`. -/
theorem mem_range_coreAnchor_iff {Φ : VBG₁.Hom VBG₂} (hΦ : Φ.IsMorita) (x : M₁) (e : E₁ x) :
    Φ.baseMap x e ∈ LinearMap.range (VBG₂.coreAnchor (Φ.toFunctor.obj x)) ↔
      e ∈ LinearMap.range (VBG₁.coreAnchor x) := by
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.Quotient.mk_eq_zero,
    ← Φ.cokerCoreAnchorMap_mk x e]
  exact ⟨fun h ↦ (hΦ.bijective_cokerCoreAnchorMap x).1 (by rw [map_zero]; exact h),
    fun h ↦ by rw [h, map_zero]⟩

/-- For a VB-Morita map `Φ`, `ker (Φ.baseMap x) ≤ range (VBG₁.coreAnchor x)`. -/
theorem ker_baseMap_le_range_coreAnchor {Φ : VBG₁.Hom VBG₂} (hΦ : Φ.IsMorita) (x : M₁) :
    LinearMap.ker (Φ.baseMap x) ≤ LinearMap.range (VBG₁.coreAnchor x) := fun e he ↦
  (hΦ.mem_range_coreAnchor_iff x e).mp (by simp [LinearMap.mem_ker.mp he])

/-- For a VB-Morita map `Φ`, `ker (Φ.arrowMap g) ≤ ker (src g) ⊔ ker (tgt g)`. -/
theorem ker_arrowMap_le_ker_src_sup_ker_tgt {Φ : VBG₁.Hom VBG₂} (hΦ : Φ.IsMorita) {x y : M₁}
    (g : x ⟶ y) :
    LinearMap.ker (Φ.arrowMap g) ≤ LinearMap.ker (VBG₁.src g) ⊔ LinearMap.ker (VBG₁.tgt g) := by
  intro v hv; rw [← VBG₁.comap_range_coreAnchor_src g, Submodule.mem_comap]
  exact hΦ.ker_baseMap_le_range_coreAnchor x
    (by rw [LinearMap.mem_ker, ← Φ.map_src g v, LinearMap.mem_ker.mp hv, map_zero])

/-- A VB-Morita map induces a fiberwise linear bijection on normal arrow quotients `N₁ → N₂`. -/
theorem bijective_quotArrowMap {Φ : VBG₁.Hom VBG₂} (hΦ : Φ.IsMorita) {x y : M₁} (g : x ⟶ y) :
    Function.Bijective (Φ.quotArrowMap g) :=
  bijective_of_equiv_comp (e := (VBG₂.quotKerSrcSupKerTgtEquivSrc (Φ.toFunctor.map g)).toEquiv)
    (by convert (hΦ.bijective_cokerCoreAnchorMap x).comp
          (VBG₁.quotKerSrcSupKerTgtEquivSrc g).bijective using 1
        exact funext (Φ.quotKerSrcSupKerTgtEquivSrc_quotArrowMap g))

/-- If `Φ` has injective base map at `x` and `VBG₁.coreAnchor x` is injective, then `Φ.coreMap x`
is injective. -/
theorem coreMap_injective_of_baseMap_injective (Φ : VBG₁.Hom VBG₂) (x : M₁)
    (hca : Function.Injective (VBG₁.coreAnchor x)) (hbase : Function.Injective (Φ.baseMap x)) :
    Function.Injective (Φ.coreMap x) := fun c₁ c₂ h ↦
  hca (hbase (by rw [← Φ.coreAnchor_coreMap x c₁, ← Φ.coreAnchor_coreMap x c₂, h]))

end Hom.IsMorita

/-- The pullback projection `pullbackHom VBG₂ F` is VB-Morita whenever `F` is an equivalence. -/
theorem pullbackHom_isMorita (VBG₂ : VBGroupoid R M₂ E₂ V₂) (F : M₁ ⥤ M₂) [F.IsEquivalence] :
    (VBG₂.pullbackHom F).IsMorita where
  isEquivalence := show F.IsEquivalence from inferInstance
  bijective_kerCoreAnchorMap x := (VBG₂.pullbackKerCoreAnchorEquiv F x).bijective
  bijective_cokerCoreAnchorMap x :=
    (Submodule.quotEquivOfEq _ _ (VBG₂.range_pullback_coreAnchor F x)).bijective

/-- The trivial-core action VB-groupoid `G ⋉ (E / range ∂)` associated with the canonical side
representation `VBG.sideRep`. -/
noncomputable def quotientAction (VBG : VBGroupoid R M₁ E₁ V₁) :
    VBGroupoid R M₁ (fun x ↦ E₁ x ⧸ LinearMap.range (VBG.coreAnchor x))
      (fun {x _} _ ↦ E₁ x ⧸ LinearMap.range (VBG.coreAnchor x)) :=
  VBGroupoid.action VBG.sideRep VBG.sideRep_id VBG.sideRep_comp

/-- Canonical quotient VB-groupoid morphism `VBG → quotientAction VBG` covering `𝟭 M₁`. -/
noncomputable def toQuotientAction (VBG : VBGroupoid R M₁ E₁ V₁) :
    VBG.Hom VBG.quotientAction where
  toFunctor := 𝟭 M₁
  baseMap x := (LinearMap.range (VBG.coreAnchor x)).mkQ
  arrowMap g := ((LinearMap.range (VBG.coreAnchor _)).mkQ).comp (VBG.src g)
  map_src _ _ := rfl
  map_tgt g v := by
    change VBG.sideRep g (Submodule.Quotient.mk (VBG.src g v)) = Submodule.Quotient.mk (VBG.tgt g v)
    exact VBG.sideRep_mk_src g v
  map_unit x e := by
    change Submodule.Quotient.mk (VBG.src (𝟙 x) (VBG.unit x e)) = Submodule.Quotient.mk e
    rw [VBG.src_unit]
  map_comp hvw := by
    change Submodule.Quotient.mk (VBG.src (_ ≫ _) (VBG.comp _ _ hvw)) =
      Submodule.Quotient.mk (VBG.src _ _)
    rw [VBG.src_comp]

/-- The core-anchor of `quotientAction VBG` has trivial image. -/
theorem range_quotientAction_coreAnchor (VBG : VBGroupoid R M₁ E₁ V₁) (x : M₁) :
    LinearMap.range (VBG.quotientAction.coreAnchor x) = ⊥ := by
  rw [eq_bot_iff]; rintro _ ⟨c, rfl⟩
  have hc0 : c.1 = 0 := c.2
  change VBG.sideRep (𝟙 x) c.1 ∈ (⊥ : Submodule R _)
  rw [hc0, map_zero]; exact Submodule.zero_mem _

/-- Any VB-groupoid with injective core-anchor admits the canonical VB-Morita morphism
`toQuotientAction` to its trivial-core action VB-groupoid `G ⋉ (E / range ∂)`. -/
theorem toQuotientAction_isMorita (VBG : VBGroupoid R M₁ E₁ V₁)
    (hca : ∀ x : M₁, Function.Injective (VBG.coreAnchor x)) :
    VBG.toQuotientAction.IsMorita where
  isEquivalence := show (𝟭 M₁).IsEquivalence from inferInstance
  bijective_kerCoreAnchorMap x :=
    ⟨fun c₁ c₂ _ ↦ Subtype.ext (hca x (c₁.2.trans c₂.2.symm)),
     fun c ↦ ⟨0, by
      have h0 : VBG.toQuotientAction.kerCoreAnchorMap x 0 = 0 := map_zero _
      rw [h0]; apply Subtype.ext; apply Subtype.ext; exact (show c.1.1 = 0 from c.1.2).symm⟩⟩
  bijective_cokerCoreAnchorMap x :=
    ⟨fun q₁ q₂ h ↦ by
      obtain ⟨e₁, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range (VBG.coreAnchor x)) q₁
      obtain ⟨e₂, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range (VBG.coreAnchor x)) q₂
      have h0 : Submodule.Quotient.mk (p := LinearMap.range (VBG.quotientAction.coreAnchor x))
          (Submodule.Quotient.mk (p := LinearMap.range (VBG.coreAnchor x)) e₁) =
          Submodule.Quotient.mk (Submodule.Quotient.mk e₂) := h
      rw [Submodule.Quotient.eq, VBG.range_quotientAction_coreAnchor x, Submodule.mem_bot,
        sub_eq_zero] at h0; exact h0,
     fun q ↦ Quotient.inductionOn' q fun q' ↦ Quotient.inductionOn' q' fun e ↦
      ⟨Submodule.Quotient.mk e, Hom.cokerCoreAnchorMap_mk VBG.toQuotientAction x e⟩⟩

end Morphisms

end VBGroupoid
