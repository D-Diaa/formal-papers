module

public import PaperLib.CategoryTheory.Extriangulated.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Exact.YonedaExt.BaerSum

import PaperLib.CategoryTheory.Abelian.CotorsionPair

/-!
# Exact Categories as Extriangulated Categories

Bridge from Quillen exact categories (`TauCeti.ExactStructure C`) and abelian categories
(`ExtriangulatedStructure.abelian C`) to `CategoryTheory.Extriangulated.ExtriangulatedStructure`.

## Main declarations

- `TauCeti.ExactStructure.toExtriangulatedStructure`: constructs an
  `ExtriangulatedStructure.{max u v} C` from any `TauCeti.ExactStructure C`, with extension
  groups `E.Ext1 Z X` equipped with the Baer sum, functorial pushout/pullback, and realization
  by conflations `X ⟶ Y ⟶ Z`.
- `TauCeti.ExactStructure.toExtriangulatedStructure_EObj`,
  `toExtriangulatedStructure_pushout`, `toExtriangulatedStructure_pullback`,
  `toExtriangulatedStructure_isETriangle_iff`,
  `toExtriangulatedStructure_exists_isETriangle_iff`,
  `toExtriangulatedStructure_exists_isETriangle_shortComplex_iff`: `@[simp]` and equivalence
  characterizations of `E.toExtriangulatedStructure`.
- `CategoryTheory.Extriangulated.ExtriangulatedStructure.abelian`: the canonical extriangulated
  structure on an abelian category `C`, via `TauCeti.ExactStructure.abelian C`, with `@[simp]`
  characterizations of `IsETriangle` in terms of `ShortComplex.ShortExact`.
- `CategoryTheory.Extriangulated.nontrivial_EObj_abelian_intMod`,
  `exists_isETriangle_ne_zero_abelian_intMod`, `exists_isETriangle_zero_abelian_intMod`:
  `[Nontrivial]` witnesses on `ModuleCat.{0} ℤ` exhibiting both a non-split `E`-triangle
  (`0 → ℤ → ℤ → ℤ/2ℤ → 0`, `δ ≠ 0`) and a split `E`-triangle (`δ = 0`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Extriangulated

universe v u

namespace TauCeti.ExactStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

private theorem ext1_biprod_eq_sum (E : ExactStructure C) {A D A' D' : C}
    (ξ : E.Ext1 D A) (ξ' : E.Ext1 D' A') :
    ξ.biprod ξ' =
      (ξ.pushout biprod.inl).pullback biprod.fst +
        (ξ'.pushout biprod.inr).pullback biprod.snd := by
  calc ξ.biprod ξ'
      = (ξ.biprod ξ').pushout (𝟙 (A ⊞ A')) := (Ext1.pushout_id _).symm
    _ = (ξ.biprod ξ').pushout (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by
          rw [biprod.total]
    _ = ((ξ.biprod ξ').pushout biprod.fst).pushout biprod.inl +
          ((ξ.biprod ξ').pushout biprod.snd).pushout biprod.inr := by
          rw [Ext1.pushout_add, Ext1.pushout_pushout, Ext1.pushout_pushout]
    _ = (ξ.pushout biprod.inl).pullback biprod.fst +
          (ξ'.pushout biprod.inr).pullback biprod.snd := by
          rw [Ext1.biprod_pushout_fst, Ext1.biprod_pushout_snd,
            ← Ext1.pushout_pullback, ← Ext1.pushout_pullback]

/-- Every Quillen exact structure `E` on an additive category `C` induces a Nakaoka–Palu
extriangulated structure `E.toExtriangulatedStructure` whose extension groups are `E.Ext1 Z X`
with Baer sum, functorial cobase/base change, and `E`-triangles given by `E`-conflations. -/
noncomputable def toExtriangulatedStructure (E : ExactStructure C) :
    ExtriangulatedStructure.{max u v} C where
  EObj Z X := E.Ext1 Z X
  instAddCommGroupEObj _ _ := inferInstance
  pushout a :=
    { toFun := fun ξ ↦ ξ.pushout a
      map_zero' := Ext1.zero_pushout a
      map_add' := fun ξ₁ ξ₂ ↦ Ext1.add_pushout ξ₁ ξ₂ a }
  pushout_id := Ext1.pushout_id
  pushout_comp a b ξ := (Ext1.pushout_pushout ξ a b).symm
  pushout_add a b ξ := Ext1.pushout_add ξ a b
  pullback c :=
    { toFun := fun ξ ↦ ξ.pullback c
      map_zero' := Ext1.zero_pullback c
      map_add' := fun ξ₁ ξ₂ ↦ Ext1.add_pullback ξ₁ ξ₂ c }
  pullback_id := Ext1.pullback_id
  pullback_comp c' c ξ := (Ext1.pullback_pullback ξ c c').symm
  pullback_add c d ξ := Ext1.pullback_add ξ c d
  pushout_pullback a c ξ := (Ext1.pushout_pullback ξ a c).symm
  IsETriangle {A B D} x y δ :=
    ∃ (h : x ≫ y = 0) (hc : E.Conflation (ShortComplex.mk x y h)),
      Ext1.mk ⟨B, x, y, h, hc⟩ = δ
  exists_etriangle δ := by
    obtain ⟨e, rfl⟩ := Ext1.mk_surjective δ
    exact ⟨e.obj, e.f, e.g, e.zero, e.conflation, rfl⟩
  seqEquiv_of_isETriangle := by
    rintro A B B' D x y x' y' δ ⟨h₁, hc₁, rfl⟩ ⟨h₂, hc₂, hmk⟩
    exact (Extension.rel_iff _ _).mp ((Ext1.mk_eq_mk_iff _ _).mp hmk.symm)
  isETriangle_of_seqEquiv := by
    rintro A B B' D x y x' y' δ ⟨b, hx, hy⟩ ⟨h, hc, rfl⟩
    have h' : x' ≫ y' = 0 := by rw [← hx, Category.assoc, hy, h]
    let iso : ShortComplex.mk x y h ≅ ShortComplex.mk x' y' h' :=
      ShortComplex.isoMk (Iso.refl _) b (Iso.refl _) (by simpa using hx.symm) (by simpa using hy)
    have hc' : E.Conflation (ShortComplex.mk x' y' h') := E.conflation_of_iso iso hc
    refine ⟨h', hc', (Ext1.mk_eq_mk_iff _ _).mpr ?_⟩
    exact ((Extension.rel_iff _ _).mpr ⟨b, hx, hy⟩).symm
  realization_mor := by
    rintro A B D A' B' D' x y δ x' y' δ' a c ⟨h₁, hc₁, rfl⟩ ⟨h₂, hc₂, rfl⟩ heq
    let e₁ : E.Extension D A := ⟨B, x, y, h₁, hc₁⟩
    let e₂ : E.Extension D' A' := ⟨B', x', y', h₂, hc₂⟩
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk] at heq
    rw [Ext1.pushout_mk, Ext1.pullback_mk, Ext1.mk_eq_mk_iff, Extension.rel_def] at heq
    obtain ⟨φ, hφ₁, hφ₂⟩ := heq
    refine ⟨e₁.pushoutInl a ≫ φ ≫ e₂.pullbackFst c, ?_, ?_⟩
    · calc x ≫ e₁.pushoutInl a ≫ φ ≫ e₂.pullbackFst c
          = (e₁.f ≫ e₁.pushoutInl a) ≫ φ ≫ e₂.pullbackFst c := by simp only [Category.assoc, e₁]
        _ = a ≫ (e₁.pushout a).f ≫ φ ≫ e₂.pullbackFst c := by
              rw [Extension.f_pushoutInl, Category.assoc]
        _ = a ≫ (e₂.pullback c).f ≫ e₂.pullbackFst c := by rw [reassoc_of% hφ₁]
        _ = a ≫ x' := by rw [Extension.pullback_f_pullbackFst]
    · calc (e₁.pushoutInl a ≫ φ ≫ e₂.pullbackFst c) ≫ y'
          = e₁.pushoutInl a ≫ φ ≫ (e₂.pullbackFst c ≫ e₂.g) := by simp only [Category.assoc, e₂]
        _ = e₁.pushoutInl a ≫ (φ ≫ (e₂.pullback c).g) ≫ c := by
              rw [Extension.pullbackFst_g, Category.assoc]
        _ = e₁.pushoutInl a ≫ (e₁.pushout a).g ≫ c := by rw [hφ₂]
        _ = y ≫ c := by rw [Extension.pushoutInl_pushout_g_assoc]
  isETriangle_zero A D := ⟨biprod.inl_snd, E.conflation_biprodShortComplex A D, rfl⟩
  isETriangle_biprod := by
    rintro A B D A' B' D' x y δ x' y' δ' ⟨h₁, hc₁, rfl⟩ ⟨h₂, hc₂, rfl⟩
    let e₁ : E.Extension D A := ⟨B, x, y, h₁, hc₁⟩
    let e₂ : E.Extension D' A' := ⟨B', x', y', h₂, hc₂⟩
    refine ⟨(e₁.biprod e₂).zero, (e₁.biprod e₂).conflation, ?_⟩
    change Ext1.mk (e₁.biprod e₂) = _
    rw [← Ext1.biprod_mk]
    exact ext1_biprod_eq_sum E (Ext1.mk e₁) (Ext1.mk e₂)
  et3 := by
    rintro A B D A' B' D' x y δ x' y' δ' a b ⟨h₁, hc₁, rfl⟩ ⟨h₂, hc₂, rfl⟩ hcomm
    let e₁ : E.Extension D A := ⟨B, x, y, h₁, hc₁⟩
    let e₂ : E.Extension D' A' := ⟨B', x', y', h₂, hc₂⟩
    let u : (e₁.pushout a).obj ⟶ B' := (e₁.isPushout a).desc b e₂.f hcomm
    have hu1 : (e₁.pushout a).f ≫ u = e₂.f := (e₁.isPushout a).inr_desc b e₂.f hcomm
    have hu2 : e₁.pushoutInl a ≫ u = b := (e₁.isPushout a).inl_desc b e₂.f hcomm
    have huk : (e₁.pushout a).f ≫ u ≫ e₂.g = 0 := by rw [reassoc_of% hu1, e₂.zero]
    let c : D ⟶ D' := (e₁.pushout a).isKernelCokernelPair.desc (u ≫ e₂.g) huk
    have hc_eq : (e₁.pushout a).g ≫ c = u ≫ e₂.g :=
      (e₁.pushout a).isKernelCokernelPair.g_desc (u ≫ e₂.g) huk
    refine ⟨c, ?_, ?_⟩
    · calc b ≫ y' = e₁.pushoutInl a ≫ u ≫ e₂.g := by rw [← hu2, Category.assoc]
        _ = e₁.pushoutInl a ≫ (e₁.pushout a).g ≫ c := by rw [hc_eq]
        _ = y ≫ c := by rw [Extension.pushoutInl_pushout_g_assoc]
    · have hmk := Ext1.pushout_mk_eq_pullback_mk (e := e₁.pushout a) (e' := e₂)
        (a := 𝟙 A') (c := c) u (by simpa using hu1) hc_eq.symm
      simpa using hmk
  et3op := by
    rintro A B D A' B' D' x y δ x' y' δ' b c ⟨h₁, hc₁, rfl⟩ ⟨h₂, hc₂, rfl⟩ hcomm
    let e₁ : E.Extension D A := ⟨B, x, y, h₁, hc₁⟩
    let e₂ : E.Extension D' A' := ⟨B', x', y', h₂, hc₂⟩
    let u : B ⟶ (e₂.pullback c).obj := (e₂.isPullback c).lift b e₁.g hcomm
    have hu1 : u ≫ e₂.pullbackFst c = b := (e₂.isPullback c).lift_fst b e₁.g hcomm
    have hu2 : u ≫ (e₂.pullback c).g = e₁.g := (e₂.isPullback c).lift_snd b e₁.g hcomm
    have huk : (e₁.f ≫ u) ≫ (e₂.pullback c).g = 0 := by rw [Category.assoc, hu2, e₁.zero]
    let a : A ⟶ A' := (e₂.pullback c).isKernelCokernelPair.lift (e₁.f ≫ u) huk
    have ha_eq : a ≫ (e₂.pullback c).f = e₁.f ≫ u :=
      (e₂.pullback c).isKernelCokernelPair.lift_f (e₁.f ≫ u) huk
    refine ⟨a, ?_, ?_⟩
    · calc x ≫ b = (e₁.f ≫ u) ≫ e₂.pullbackFst c := by rw [← hu1, Category.assoc]
        _ = a ≫ (e₂.pullback c).f ≫ e₂.pullbackFst c := by rw [← ha_eq, Category.assoc]
        _ = a ≫ x' := by rw [Extension.pullback_f_pullbackFst]
    · have hmk := Ext1.pushout_mk_eq_pullback_mk (e := e₁) (e' := e₂.pullback c)
        (a := a) (c := 𝟙 D) u ha_eq.symm (by simpa using hu2)
      simpa using hmk
  et4 := by
    rintro A B D C' F f f' δ g g' δ' ⟨h₁, hc₁, rfl⟩ ⟨h₂, hc₂, rfl⟩
    let e₁ : E.Extension D A := ⟨B, f, f', h₁, hc₁⟩
    let e₂ : E.Extension F B := ⟨C', g, g', h₂, hc₂⟩
    obtain ⟨Q, c, α, β, hc, hβ, hQ₁, hQ₂, hjc, hcβ⟩ := E.exists_conflation_comp hc₁ hc₂
    let eComp : E.Extension Q A := ⟨C', f ≫ g, c, hc, hQ₁⟩
    let eQuot : E.Extension F D := ⟨Q, α, β, hβ, hQ₂⟩
    refine ⟨Q, c, α, β, Ext1.mk eComp, ⟨hc, hQ₁, rfl⟩, ⟨hβ, hQ₂, ?_⟩, hjc.symm, hcβ, ?_, ?_⟩
    · have hmk := Ext1.pushout_mk_eq_pullback_mk (e := e₂) (e' := eQuot)
        (a := f') (c := 𝟙 F) c hjc (by simpa [e₂, eQuot] using hcβ)
      simpa using hmk.symm
    · have hmk := Ext1.pushout_mk_eq_pullback_mk (e := e₁) (e' := eComp)
        (a := 𝟙 A) (c := α) g (by simp [e₁, eComp]) hjc
      simpa using hmk.symm
    · exact Ext1.pushout_mk_eq_pullback_mk (e := eComp) (e' := e₂)
        (a := f) (c := β) (𝟙 C') (by simp [eComp, e₂]) (by simp [eComp, e₂, hcβ])
  et4op := by
    rintro D B C' F A f' f δ g' g δ' ⟨h₁, hc₁, rfl⟩ ⟨h₂, hc₂, rfl⟩
    let e₁ : E.Extension C' D := ⟨B, f', f, h₁, hc₁⟩
    let e₂ : E.Extension B F := ⟨A, g', g, h₂, hc₂⟩
    obtain ⟨Q, c, α, β, hc, hβ, hQ₁, hQ₂, hcq, hβc⟩ := E.exists_conflation_comp' hc₁ hc₂
    let eComp : E.Extension C' Q := ⟨A, c, g ≫ f, hc, hQ₁⟩
    let eSub : E.Extension D F := ⟨Q, β, α, hβ, hQ₂⟩
    refine ⟨Q, c, α, β, Ext1.mk eComp, ⟨hc, hQ₁, rfl⟩, ⟨hβ, hQ₂, ?_⟩, hcq.symm, hβc, ?_, ?_⟩
    · have hmk := Ext1.pushout_mk_eq_pullback_mk (e := eSub) (e' := e₂)
        (a := 𝟙 F) (c := f') c (by simpa [eSub, e₂] using hβc) hcq
      simpa using hmk
    · have hmk := Ext1.pushout_mk_eq_pullback_mk (e := eComp) (e' := e₁)
        (a := α) (c := 𝟙 C') g hcq (by simp [eComp, e₁])
      simpa using hmk
    · have hmk := Ext1.pushout_mk_eq_pullback_mk (e := e₂) (e' := eComp)
        (a := β) (c := f) (𝟙 A) (by simp [e₂, eComp, hβc]) (by simp [e₂, eComp])
      simpa using hmk.symm

lemma toExtriangulatedStructure_EObj (E : ExactStructure C) (Z X : C) :
    (E.toExtriangulatedStructure).EObj Z X = E.Ext1 Z X := rfl

@[simp]
lemma toExtriangulatedStructure_pushout (E : ExactStructure C) {Z X X' : C} (a : X ⟶ X')
    (ξ : E.Ext1 Z X) :
    (E.toExtriangulatedStructure).pushout a ξ = ξ.pushout a := rfl

@[simp]
lemma toExtriangulatedStructure_pullback (E : ExactStructure C) {Z' Z X : C} (c : Z' ⟶ Z)
    (ξ : E.Ext1 Z X) :
    (E.toExtriangulatedStructure).pullback c ξ = ξ.pullback c := rfl

lemma toExtriangulatedStructure_isETriangle_iff (E : ExactStructure C) {A B D : C}
    (x : A ⟶ B) (y : B ⟶ D) (δ : E.Ext1 D A) :
    (E.toExtriangulatedStructure).IsETriangle x y δ ↔
      ∃ (h : x ≫ y = 0) (hc : E.Conflation (ShortComplex.mk x y h)),
        Ext1.mk ⟨B, x, y, h, hc⟩ = δ := Iff.rfl

@[simp]
theorem toExtriangulatedStructure_isETriangle_mk (E : ExactStructure C) {A D : C}
    (e : E.Extension D A) :
    (E.toExtriangulatedStructure).IsETriangle e.f e.g (Ext1.mk e) :=
  ⟨e.zero, e.conflation, rfl⟩

@[simp]
theorem toExtriangulatedStructure_exists_isETriangle_iff (E : ExactStructure C) {A B D : C}
    (x : A ⟶ B) (y : B ⟶ D) :
    (∃ δ, (E.toExtriangulatedStructure).IsETriangle x y δ) ↔
      ∃ h : x ≫ y = 0, E.Conflation (ShortComplex.mk x y h) :=
  ⟨fun ⟨_, h, hc, _⟩ ↦ ⟨h, hc⟩,
    fun ⟨h, hc⟩ ↦ ⟨Ext1.mk ⟨B, x, y, h, hc⟩, h, hc, rfl⟩⟩

/-- A short complex `S` underlies an `E`-triangle of `E.toExtriangulatedStructure` iff `S` is a
conflation of `E`. -/
theorem toExtriangulatedStructure_exists_isETriangle_shortComplex_iff (E : ExactStructure C)
    (S : ShortComplex C) :
    (∃ δ, (E.toExtriangulatedStructure).IsETriangle S.f S.g δ) ↔ E.Conflation S := by
  rw [toExtriangulatedStructure_exists_isETriangle_iff]
  exact ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨S.zero, hc⟩⟩

end TauCeti.ExactStructure

namespace CategoryTheory.Extriangulated

/-- The canonical extriangulated structure on an abelian category `C`, induced by
`TauCeti.ExactStructure.abelian C`. -/
noncomputable def ExtriangulatedStructure.abelian (C : Type u) [Category.{v} C] [Abelian C] :
    ExtriangulatedStructure.{max u v} C :=
  (TauCeti.ExactStructure.abelian C).toExtriangulatedStructure

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

lemma ExtriangulatedStructure.abelian_def :
    ExtriangulatedStructure.abelian C =
      (TauCeti.ExactStructure.abelian C).toExtriangulatedStructure := rfl

lemma ExtriangulatedStructure.abelian_EObj (Z X : C) :
    (ExtriangulatedStructure.abelian C).EObj Z X =
      (TauCeti.ExactStructure.abelian C).Ext1 Z X := rfl

@[simp]
lemma ExtriangulatedStructure.abelian_pushout {Z X X' : C} (a : X ⟶ X')
    (ξ : (TauCeti.ExactStructure.abelian C).Ext1 Z X) :
    (ExtriangulatedStructure.abelian C).pushout a ξ = ξ.pushout a := rfl

@[simp]
lemma ExtriangulatedStructure.abelian_pullback {Z' Z X : C} (c : Z' ⟶ Z)
    (ξ : (TauCeti.ExactStructure.abelian C).Ext1 Z X) :
    (ExtriangulatedStructure.abelian C).pullback c ξ = ξ.pullback c := rfl

lemma ExtriangulatedStructure.abelian_isETriangle_iff {A B D : C}
    (x : A ⟶ B) (y : B ⟶ D) (δ : (TauCeti.ExactStructure.abelian C).Ext1 D A) :
    (ExtriangulatedStructure.abelian C).IsETriangle x y δ ↔
      ∃ (h : x ≫ y = 0) (hs : (ShortComplex.mk x y h).ShortExact),
        TauCeti.ExactStructure.Ext1.mk ⟨B, x, y, h,
          (TauCeti.ExactStructure.abelian_conflation _).mpr hs⟩ = δ :=
  ⟨fun ⟨h, hc, heq⟩ ↦ ⟨h, (TauCeti.ExactStructure.abelian_conflation _).mp hc, heq⟩,
    fun ⟨h, hs, heq⟩ ↦ ⟨h, (TauCeti.ExactStructure.abelian_conflation _).mpr hs, heq⟩⟩

@[simp]
theorem ExtriangulatedStructure.abelian_exists_isETriangle_iff {A B D : C}
    (x : A ⟶ B) (y : B ⟶ D) :
    (∃ δ, (ExtriangulatedStructure.abelian C).IsETriangle x y δ) ↔
      ∃ h : x ≫ y = 0, (ShortComplex.mk x y h).ShortExact := by
  rw [ExtriangulatedStructure.abelian_def,
    TauCeti.ExactStructure.toExtriangulatedStructure_exists_isETriangle_iff]
  simp only [TauCeti.ExactStructure.abelian_conflation]

/-- A short complex `S` underlies an `E`-triangle of `ExtriangulatedStructure.abelian C` iff
`S.ShortExact`. -/
theorem ExtriangulatedStructure.abelian_exists_isETriangle_shortComplex_iff
    (S : ShortComplex C) :
    (∃ δ, (ExtriangulatedStructure.abelian C).IsETriangle S.f S.g δ) ↔ S.ShortExact := by
  rw [ExtriangulatedStructure.abelian_def,
    TauCeti.ExactStructure.toExtriangulatedStructure_exists_isETriangle_shortComplex_iff,
    TauCeti.ExactStructure.abelian_conflation]

end Abelian

section Witnesses

private theorem mulTwoShortExact :
    (ShortComplex.mk CategoryTheory.Abelian.mulTwoIntHom
      (cokernel.π CategoryTheory.Abelian.mulTwoIntHom)
      (cokernel.condition CategoryTheory.Abelian.mulTwoIntHom)).ShortExact :=
  have := CategoryTheory.Abelian.instMonoMulTwoIntHom
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance

/-- In `ModuleCat.{0} ℤ`, `EObj (ℤ/2ℤ) ℤ` for the canonical abelian extriangulated structure
is nontrivial. -/
theorem nontrivial_EObj_abelian_intMod :
    Nontrivial ((ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).EObj
      (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ ℤ)) := by
  let S₀ := ShortComplex.mk CategoryTheory.Abelian.mulTwoIntHom
    (cokernel.π CategoryTheory.Abelian.mulTwoIntHom)
    (cokernel.condition CategoryTheory.Abelian.mulTwoIntHom)
  let δ₀ : (ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).EObj
      CategoryTheory.Abelian.modTwoIntCoker CategoryTheory.Abelian.intMod :=
    TauCeti.ExactStructure.Ext1.mk ⟨CategoryTheory.Abelian.intMod,
      S₀.f, S₀.g, S₀.zero, (TauCeti.ExactStructure.abelian_conflation _).mpr mulTwoShortExact⟩
  have htri : (ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).IsETriangle S₀.f S₀.g δ₀ :=
    ⟨S₀.zero, (TauCeti.ExactStructure.abelian_conflation _).mpr mulTwoShortExact, rfl⟩
  have hne : δ₀ ≠ 0 := by
    intro hz
    exact CategoryTheory.Abelian.not_isSplitMono_mulTwoIntHom
      ((htri.eq_zero_iff_isSplitMono).mp hz)
  let e := CategoryTheory.Abelian.modTwoIntCokerIsoZMod
  let δ₁ := (ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).pullback e.inv δ₀
  refine ⟨⟨δ₁, 0, fun h ↦ hne ?_⟩⟩
  calc δ₀ = (ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).pullback (𝟙 _) δ₀ :=
        ((ExtriangulatedStructure.abelian _).pullback_id δ₀).symm
    _ = (ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).pullback (e.hom ≫ e.inv) δ₀ := by
        rw [e.hom_inv_id]
    _ = (ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).pullback e.hom δ₁ := by
        rw [(ExtriangulatedStructure.abelian _).pullback_comp]
    _ = 0 := by rw [h, map_zero]

/-- Positive non-split witness on `ModuleCat.{0} ℤ`: the multiplication-by-`2` sequence
`0 → ℤ → ℤ → ℤ/2ℤ → 0` is a non-split `E`-triangle (`δ ≠ 0`) with nontrivial objects. -/
theorem exists_isETriangle_ne_zero_abelian_intMod :
    ∃ (A B D : ModuleCat.{0} ℤ) (x : A ⟶ B) (y : B ⟶ D)
      (δ : (ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).EObj D A),
      (ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).IsETriangle x y δ ∧
        δ ≠ 0 ∧ Nontrivial A ∧ Nontrivial B ∧ Nontrivial D := by
  let A : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let D : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)
  have : Nontrivial ((ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).EObj D A) :=
    nontrivial_EObj_abelian_intMod
  obtain ⟨δ', hδ'⟩ := exists_ne (0 : (ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).EObj D A)
  obtain ⟨B, x, y, htri⟩ :=
    (ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).exists_etriangle δ'
  have hB : Nontrivial B := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have hBz : IsZero B := (ModuleCat.isZero_iff_subsingleton (M := B)).mpr hnot
    have hmono : Mono x := by
      rcases htri with ⟨_, hc, _⟩
      exact ((TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).isKernelCokernelPair _ hc).mono_f
    have hAz : IsZero A := hBz.of_mono x
    have hsub : Subsingleton A := (ModuleCat.isZero_iff_subsingleton (M := A)).mp hAz
    exact not_subsingleton ℤ hsub
  exact ⟨A, B, D, x, y, δ', htri, hδ', inferInstance, hB, inferInstance⟩

/-- Positive split witness on `ModuleCat.{0} ℤ`: `ℤ → ℤ ⊞ ℤ → ℤ` is a split `E`-triangle
(`δ = 0`) with nontrivial objects. -/
theorem exists_isETriangle_zero_abelian_intMod :
    ∃ (A B D : ModuleCat.{0} ℤ) (x : A ⟶ B) (y : B ⟶ D),
      (ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).IsETriangle x y 0 ∧
        Nontrivial A ∧ Nontrivial B ∧ Nontrivial D := by
  let A : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let B : ModuleCat.{0} ℤ := A ⊞ A
  let inl : A ⟶ B := biprod.inl
  let fst : B ⟶ A := biprod.fst
  have hB : Nontrivial B := by
    refine ⟨⟨inl.hom (1 : ℤ), 0, fun h ↦ ?_⟩⟩
    have h1 := congrArg fst.hom h
    have h2 : (inl ≫ fst).hom (1 : ℤ) = 0 := by simpa using h1
    have h3 : (inl ≫ fst) = 𝟙 A := biprod.inl_fst
    rw [h3] at h2
    simp only [ModuleCat.hom_id, LinearMap.id_coe, id_eq] at h2
    exact one_ne_zero h2
  exact ⟨A, B, A, inl, biprod.snd,
    (ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).isETriangle_zero A A,
    inferInstance, hB, inferInstance⟩

end Witnesses

end CategoryTheory.Extriangulated
