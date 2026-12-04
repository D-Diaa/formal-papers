module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import TauCeti.CategoryTheory.Triangulated.VerdierLocalization

import Mathlib.Algebra.Homology.SingleHomology

/-!
# Retract Closure, Functor-Acyclic Kernels, and Distinguished Triangle Functors

Let `C` and `D` be categories, with `C` and `D` pretriangulated where triangulated structures are
invoked. This module establishes the foundational structural properties of distinguished triangles,
functor-acyclic object kernels (`CategoryTheory.Functor.kernel`), and diagram-valued distinguished
triangle functors:

1. **Rickard–Neeman retract closure** (`CategoryTheory.Pretriangulated.distinguished_of_retract`):
   in any pretriangulated category `C`, every retract in `Triangle C` of a distinguished triangle is
   distinguished.
2. **Functor-acyclic kernels, thick closure, Verdier localizers, and conservativity**
   (`CategoryTheory.Functor.kernel`): for any functor `F : C ⥤ D`, Mathlib's `F.kernel`
   (`ObjectProperty.inverseImage IsZero F`) consists of the objects sent by `F` to zero objects.
   Building on Mathlib and `TauCeti`'s isomorphism, retract, and triangulated closure instances on
   `F.kernel`, we establish zero-containment without `HasZeroObject D`
   (`CategoryTheory.Functor.instContainsZeroKernel`), shift stability of `IsZero` and `F.kernel`
   (`CategoryTheory.instIsStableUnderShiftIsZero`, `CategoryTheory.Functor.kernel_shift_iff`),
   binary and finite biproduct characterizations (`CategoryTheory.Functor.kernel_biprod_iff`,
   `CategoryTheory.Functor.kernel_biproduct_iff`), `2`-out-of-`3` closure on distinguished triangles
   (`CategoryTheory.Functor.kernel_ext₁`, `CategoryTheory.Functor.kernel_ext₂`,
   `CategoryTheory.Functor.kernel_ext₃`), single-vertex vanishing criteria
   (`CategoryTheory.Functor.kernel_obj₃_iff_isIso_map_mor₁`,
   `CategoryTheory.Functor.kernel_obj₁_iff_isIso_map_mor₂`,
   `CategoryTheory.Functor.kernel_obj₂_iff_isIso_map_mor₃`), Verdier localizer characterization
   (`CategoryTheory.Functor.trW_kernel_iff`, `CategoryTheory.Functor.trW_kernel_eq`), and
   conservativity (`CategoryTheory.Functor.reflectsIsomorphisms_iff_forall_isZero_of_kernel`,
   `CategoryTheory.Functor.reflectsIsomorphisms_iff_kernel_eq_isZero`).
3. **Distinguished triangle functors and single-term concentration**
   (`CategoryTheory.Functor.IsDistinguishedTriangle`): a functor `T : J ⥤ Triangle C` is a
   distinguished triangle functor if every object `j : J` maps to a distinguished triangle in `C`.
   We establish closure under natural isomorphism, precomposition, rotation, inverse rotation,
   triangle shifts, and triangulated postcomposition (including fully faithful reflection
   `CategoryTheory.Functor.isDistinguishedTriangle_mapTriangle_iff`), instantiate contractible and
   `t`-structure truncation triangle functors, and construct vertex-concentration natural
   isomorphisms `T ⋙ Triangle.π₂ ≅ T ⋙ Triangle.π₃` and
   `T ⋙ Triangle.π₁ ≅ T ⋙ Triangle.π₂` when an outer vertex vanishes objectwise.
4. **Homotopy-category witnesses**: we characterize when a single-degree complex in
   `HomotopyCategory A (ComplexShape.up ℤ)` is zero
   (`HomotopyCategory.isZero_singleFunctor_obj_iff`), and on the nontrivial homotopy category
   `HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)` we exhibit genuine positive and
   negative witnesses for `CategoryTheory.Pretriangulated.distinguished_of_retract`,
   `CategoryTheory.Functor.kernel`, and `CategoryTheory.Functor.IsDistinguishedTriangle`.

## Main declarations

- `CategoryTheory.Pretriangulated.distinguished_of_retract`: Rickard–Neeman closure of
  distinguished triangles under retracts in `Triangle C`.
- `CategoryTheory.instIsStableUnderShiftIsZero`, `CategoryTheory.Functor.instContainsZeroKernel`,
  `CategoryTheory.Functor.kernel_def`, `CategoryTheory.Functor.mem_kernel_iff`,
  `CategoryTheory.Functor.kernel_of_isZero`, `CategoryTheory.Functor.kernel_zero`,
  `CategoryTheory.Functor.kernel_eq_of_natIso`,
  `CategoryTheory.Functor.kernel_of_full_of_faithful_iff`,
  `CategoryTheory.Functor.kernel_comp_iff_of_full_of_faithful`,
  `CategoryTheory.Functor.kernel_biprod_iff`, `CategoryTheory.Functor.kernel_biproduct_iff`,
  `CategoryTheory.Functor.kernel_shift_iff`: shift, zero, biproduct, and membership API for
  `Functor.kernel`.
- `CategoryTheory.Functor.kernel_ext₁`, `CategoryTheory.Functor.kernel_ext₂`,
  `CategoryTheory.Functor.kernel_ext₃`,
  `CategoryTheory.Functor.kernel_obj₃_iff_isIso_map_mor₁`,
  `CategoryTheory.Functor.kernel_obj₁_iff_isIso_map_mor₂`,
  `CategoryTheory.Functor.kernel_obj₂_iff_isIso_map_mor₃`,
  `CategoryTheory.Functor.trW_kernel_iff`, `CategoryTheory.Functor.trW_kernel_eq`,
  `CategoryTheory.Functor.reflectsIsomorphisms_iff_forall_isZero_of_kernel`,
  `CategoryTheory.Functor.reflectsIsomorphisms_iff_kernel_eq_isZero`: `2`-out-of-`3` closure,
  Verdier localizer characterization, and conservativity equivalence for `F.kernel`.
- `CategoryTheory.Functor.IsDistinguishedTriangle`,
  `CategoryTheory.Functor.isDistinguishedTriangle_iff`,
  `CategoryTheory.Functor.obj_distinguished`,
  `CategoryTheory.Pretriangulated.Triangle.obj₂IsoObj₃OfIsZero₁`,
  `CategoryTheory.Pretriangulated.Triangle.obj₂IsoObj₃OfIsZero₁_def`,
  `CategoryTheory.Pretriangulated.Triangle.obj₁IsoObj₂OfIsZero₃`,
  `CategoryTheory.Pretriangulated.Triangle.obj₁IsoObj₂OfIsZero₃_def`,
  `CategoryTheory.Functor.compPi₂IsoCompPi₃OfIsZero₁`,
  `CategoryTheory.Functor.compPi₂IsoCompPi₃OfIsZero₁_def`,
  `CategoryTheory.Functor.compPi₁IsoCompPi₂OfIsZero₃`,
  `CategoryTheory.Functor.compPi₁IsoCompPi₂OfIsZero₃_def`: distinguished triangle functor
  mixin, permanence instances, and single-term concentration isomorphisms.
- `HomotopyCategory.isZero_singleFunctor_obj_iff`,
  `CategoryTheory.Functor.nontrivial_homotopyCategory_moduleCat`,
  `CategoryTheory.Functor.nontrivial_homotopyCategory_moduleCat_int`,
  `CategoryTheory.Functor.exists_proper_retract_distinguished_homotopyCategory_int`,
  `CategoryTheory.Functor.kernel_homologyFunctor_singleFunctor_of_ne`,
  `CategoryTheory.Functor.not_kernel_homologyFunctor_singleFunctor_self`,
  `CategoryTheory.Functor.exists_kernel_homotopyCategory_int`,
  `CategoryTheory.Functor.exists_not_kernel_homotopyCategory_int`,
  `CategoryTheory.Functor.exists_isDistinguishedTriangle_homotopyCategory_int`,
  `CategoryTheory.Functor.exists_not_isDistinguishedTriangle_homotopyCategory_int`:
  single-complex zero characterization and nontrivial positive and negative homotopy-category
  witnesses over `ℤ`.
-/

@[expose] public section

section RickardNeemanRetract

namespace CategoryTheory.Pretriangulated

open CategoryTheory.Category CategoryTheory.Limits

/-- **Rickard–Neeman retract closure of distinguished triangles**: in any pretriangulated category
`C`, if `T` is a retract of `T'` in `Triangle C` and `T'` is distinguished, then `T` is
distinguished. -/
theorem distinguished_of_retract {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {T T' : Triangle C} (r : Retract T T') (hT' : T' ∈ distTriang C) :
    T ∈ distTriang C := by
  obtain ⟨Z₀, g₀, h₀, hT₀⟩ := distinguished_cocone_triangle T.mor₁
  let T₀ : Triangle C := Triangle.mk T.mor₁ g₀ h₀
  change T₀ ∈ distTriang C at hT₀
  let φ : T₀ ⟶ T' :=
    completeDistinguishedTriangleMorphism T₀ T' hT₀ hT' r.i.hom₁ r.i.hom₂ r.i.comm₁
  let ψ : T' ⟶ T₀ :=
    completeDistinguishedTriangleMorphism T' T₀ hT' hT₀ r.r.hom₁ r.r.hom₂ r.r.comm₁
  let α : T₀ ⟶ T := φ ≫ r.r
  let β : T ⟶ T₀ := r.i ≫ ψ
  have hrr₁ : r.i.hom₁ ≫ r.r.hom₁ = 𝟙 T.obj₁ :=
    congrArg TriangleMorphism.hom₁ r.retract
  have hrr₂ : r.i.hom₂ ≫ r.r.hom₂ = 𝟙 T.obj₂ :=
    congrArg TriangleMorphism.hom₂ r.retract
  have hrr₃ : r.i.hom₃ ≫ r.r.hom₃ = 𝟙 T.obj₃ :=
    congrArg TriangleMorphism.hom₃ r.retract
  have hα₁ : α.hom₁ = 𝟙 T.obj₁ := by dsimp [α, φ]; exact hrr₁
  have hα₂ : α.hom₂ = 𝟙 T.obj₂ := by dsimp [α, φ]; exact hrr₂
  have hβ₁ : β.hom₁ = 𝟙 T.obj₁ := by dsimp [β, ψ]; exact hrr₁
  have hβ₂ : β.hom₂ = 𝟙 T.obj₂ := by dsimp [β, ψ]; exact hrr₂
  have hαβ₁ : (α ≫ β).hom₁ = 𝟙 T₀.obj₁ := by
    change α.hom₁ ≫ β.hom₁ = 𝟙 T.obj₁
    rw [hα₁, hβ₁]
    exact id_comp (𝟙 T.obj₁)
  have hαβ₂ : (α ≫ β).hom₂ = 𝟙 T₀.obj₂ := by
    change α.hom₂ ≫ β.hom₂ = 𝟙 T.obj₂
    rw [hα₂, hβ₂]
    exact id_comp (𝟙 T.obj₂)
  have hIso₁ : IsIso (α ≫ β).hom₁ := by rw [hαβ₁]; infer_instance
  have hIso₂ : IsIso (α ≫ β).hom₂ := by rw [hαβ₂]; infer_instance
  have hIsoU : IsIso (α ≫ β).hom₃ :=
    isIso₃_of_isIso₁₂ (α ≫ β) hT₀ hT₀ hIso₁ hIso₂
  let u : Z₀ ⟶ Z₀ := (α ≫ β).hom₃
  have huEq : u = α.hom₃ ≫ β.hom₃ := rfl
  let γ₃ : T.obj₃ ⟶ Z₀ := β.hom₃ ≫ inv u
  let p : T.obj₃ ⟶ T.obj₃ := γ₃ ≫ α.hom₃
  let q : T.obj₃ ⟶ T.obj₃ := 𝟙 T.obj₃ - p
  have hαγ : α.hom₃ ≫ γ₃ = 𝟙 Z₀ := by
    change α.hom₃ ≫ β.hom₃ ≫ inv u = 𝟙 Z₀
    rw [← assoc, ← huEq]
    exact IsIso.hom_inv_id u
  have hpIdem : p ≫ p = p := by
    change (γ₃ ≫ α.hom₃) ≫ γ₃ ≫ α.hom₃ = γ₃ ≫ α.hom₃
    rw [assoc, ← assoc α.hom₃ γ₃ α.hom₃, hαγ,
      ← assoc γ₃ (𝟙 Z₀) α.hom₃, comp_id]
  have hqIdem : q ≫ q = q := by
    change (𝟙 T.obj₃ - p) ≫ (𝟙 T.obj₃ - p) = 𝟙 T.obj₃ - p
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, id_comp, id_comp,
      comp_id, hpIdem, sub_self, sub_zero]
  have hg₀α : g₀ ≫ α.hom₃ = T.mor₂ := by
    have hc := α.comm₂
    dsimp [T₀] at hc
    rw [hα₂, id_comp] at hc
    exact hc
  have hgβ : T.mor₂ ≫ β.hom₃ = g₀ := by
    have hc := β.comm₂
    dsimp [T₀] at hc
    rw [hβ₂, id_comp] at hc
    exact hc
  have hg₀u : g₀ ≫ u = g₀ := by rw [huEq, ← assoc, hg₀α, hgβ]
  have hg₀Inv : g₀ ≫ inv u = g₀ := by
    rw [← cancel_mono u, assoc, IsIso.inv_hom_id, comp_id, hg₀u]
  have hgq : T.mor₂ ≫ q = 0 := by
    dsimp [q, p, γ₃]
    rw [Preadditive.comp_sub, comp_id, ← assoc, ← assoc, hgβ, hg₀Inv, hg₀α, sub_self]
  have hαh : α.hom₃ ≫ T.mor₃ = h₀ := by
    have hc := α.comm₃
    dsimp [T₀] at hc
    rw [hα₁, Functor.map_id, comp_id] at hc
    exact hc.symm
  have hβh₀ : β.hom₃ ≫ h₀ = T.mor₃ := by
    have hc := β.comm₃
    dsimp [T₀] at hc
    rw [hβ₁, Functor.map_id, comp_id] at hc
    exact hc.symm
  have huh₀ : u ≫ h₀ = h₀ := by rw [huEq, assoc, hβh₀, hαh]
  have hInvh₀ : inv u ≫ h₀ = h₀ := by
    rw [← cancel_epi u, ← assoc, IsIso.hom_inv_id, id_comp, huh₀]
  have hqh : q ≫ T.mor₃ = 0 := by
    dsimp [q, p, γ₃]
    rw [Preadditive.sub_comp, id_comp, assoc, hαh, assoc, hInvh₀, hβh₀, sub_self]
  have hqi₃ : (q ≫ r.i.hom₃) ≫ T'.mor₃ = 0 := by
    rw [assoc, ← r.i.comm₃, ← assoc, hqh, Limits.zero_comp]
  obtain ⟨m, hm⟩ := T'.coyoneda_exact₃ hT' (q ≫ r.i.hom₃) hqi₃
  have hqFac : q = (m ≫ r.r.hom₂) ≫ T.mor₂ := by
    rw [← comp_id q, ← hrr₃, ← assoc, hm, assoc, r.r.comm₂, assoc]
  have hqZero : q = 0 := by
    rw [← hqIdem]
    nth_rw 1 [hqFac]
    rw [assoc, hgq, Limits.comp_zero]
  have hpId : γ₃ ≫ α.hom₃ = 𝟙 T.obj₃ := (sub_eq_zero.mp hqZero).symm
  have hIsoα₁ : IsIso α.hom₁ := ⟨⟨𝟙 T.obj₁, by dsimp [T₀]; rw [hα₁, id_comp],
    by dsimp [T₀]; rw [hα₁, id_comp]⟩⟩
  have hIsoα₂ : IsIso α.hom₂ := ⟨⟨𝟙 T.obj₂, by dsimp [T₀]; rw [hα₂, id_comp],
    by dsimp [T₀]; rw [hα₂, id_comp]⟩⟩
  have hIsoα₃ : IsIso α.hom₃ := ⟨⟨γ₃, hαγ, hpId⟩⟩
  have hIsoα : IsIso α := Triangle.isIso_of_isIsos α hIsoα₁ hIsoα₂ hIsoα₃
  exact isomorphic_distinguished T₀ hT₀ T (asIso α).symm

end CategoryTheory.Pretriangulated

end RickardNeemanRetract

section FunctorKernel

namespace CategoryTheory

open Limits ZeroObject

/-- If `D` carries shifts by an additive monoid `A` and every shift functor on `D` preserves zero
morphisms, then the zero-object property `IsZero` on `D` is stable under shifts by `A` (and hence
`F.kernel` is stable under shifts by `A` for any shift-commuting functor `F : C ⥤ D`). -/
instance instIsStableUnderShiftIsZero {D A : Type*} [Category* D] [AddMonoid A]
    [HasShift D A] [HasZeroMorphisms D] [∀ a : A, (shiftFunctor D a).PreservesZeroMorphisms] :
    ObjectProperty.IsStableUnderShift (IsZero (C := D)) A where
  isStableUnderShiftBy a := ⟨fun _ hX ↦ (shiftFunctor D a).map_isZero hX⟩

namespace Functor

section Basic

variable {C D : Type*} [Category* C] [Category* D]

/-- Definitional characterization of `CategoryTheory.Functor.kernel` as the object-property
inverse image of `IsZero`. -/
lemma kernel_def (F : C ⥤ D) :
    F.kernel = ObjectProperty.inverseImage IsZero F :=
  rfl

/-- An object `X : C` belongs to `F.kernel` if and only if `F.obj X` is a zero object in `D`. -/
@[grind =]
lemma mem_kernel_iff (F : C ⥤ D) (X : C) :
    F.kernel X ↔ IsZero (F.obj X) :=
  Iff.rfl

/-- When `C` has zero morphisms and a zero object and `F : C ⥤ D` preserves zero morphisms,
`F.kernel` contains a zero object (without requiring `HasZeroObject D`). -/
instance instContainsZeroKernel [HasZeroMorphisms C] [HasZeroObject C]
    [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    F.kernel.ContainsZero where
  exists_zero := ⟨0, isZero_zero C, F.map_isZero (isZero_zero C)⟩

/-- Any zero object of `C` lies in `F.kernel` when `F : C ⥤ D` preserves zero morphisms. -/
lemma kernel_of_isZero [HasZeroMorphisms C] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] {X : C} (hX : IsZero X) :
    F.kernel X :=
  F.map_isZero hX

/-- The chosen zero object `0 : C` lies in `F.kernel` when `F : C ⥤ D` preserves zero
morphisms. -/
lemma kernel_zero [HasZeroMorphisms C] [HasZeroObject C] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    F.kernel (0 : C) :=
  F.kernel_of_isZero (isZero_zero C)

/-- Naturally isomorphic functors `F ≅ F'` have identical object kernels
`F.kernel = F'.kernel`. -/
theorem kernel_eq_of_natIso {F F' : C ⥤ D} (α : F ≅ F') :
    F.kernel = F'.kernel := by
  ext X
  exact ⟨fun hX ↦ hX.of_iso (α.symm.app X), fun hX ↦ hX.of_iso (α.app X)⟩

/-- For a fully faithful functor `F : C ⥤ D` into a category with zero morphisms, `F.kernel X`
holds if and only if `X` is a zero object in `C`. -/
theorem kernel_of_full_of_faithful_iff [HasZeroMorphisms D]
    (F : C ⥤ D) [F.Full] [F.Faithful] (X : C) :
    F.kernel X ↔ IsZero X := by
  refine ⟨fun hX ↦ IsZero.of_full_of_faithful_of_isZero F X hX, fun hX ↦ ?_⟩
  rw [mem_kernel_iff, IsZero.iff_id_eq_zero]
  obtain ⟨u, hu⟩ := F.map_surjective (0 : F.obj X ⟶ F.obj X)
  rw [← F.map_id, hX.eq_of_src (𝟙 X) u, hu]

/-- Postcomposing `F : C ⥤ D` with a fully faithful functor `G : D ⥤ E` into a category with
zero morphisms leaves `F.kernel` unchanged. -/
theorem kernel_comp_iff_of_full_of_faithful {E : Type*} [Category* E] [HasZeroMorphisms E]
    (F : C ⥤ D) (G : D ⥤ E) [G.Full] [G.Faithful] (X : C) :
    (F ⋙ G).kernel X ↔ F.kernel X :=
  G.kernel_of_full_of_faithful_iff (F.obj X)

/-- For an additive functor `F : C ⥤ D` between preadditive categories, a binary biproduct
`X ⊞ Y` lies in `F.kernel` if and only if both summands `X` and `Y` lie in `F.kernel`. -/
@[grind =]
theorem kernel_biprod_iff [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (X Y : C) [HasBinaryBiproduct X Y] :
    F.kernel (X ⊞ Y) ↔ F.kernel X ∧ F.kernel Y := by
  refine ⟨fun h ↦ ⟨ObjectProperty.IsStableUnderRetracts.of_biprod_left F.kernel h,
    ObjectProperty.IsStableUnderRetracts.of_biprod_right F.kernel h⟩, fun ⟨hX, hY⟩ ↦ ?_⟩
  rw [mem_kernel_iff, IsZero.iff_id_eq_zero]
  have hid : 𝟙 (F.obj (X ⊞ Y)) =
      F.map biprod.fst ≫ F.map biprod.inl + F.map biprod.snd ≫ F.map biprod.inr := by
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  rw [hid, hX.eq_of_tgt (F.map biprod.fst) 0, hY.eq_of_tgt (F.map biprod.snd) 0,
    zero_comp, zero_comp, add_zero]

/-- For an additive functor `F : C ⥤ D` between preadditive categories and a finite indexed family
`f : J → C` admitting a biproduct, `⨁ f` lies in `F.kernel` if and only if every summand `f j`
lies in `F.kernel`. -/
theorem kernel_biproduct_iff [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {J : Type*} [Finite J] (f : J → C) [HasBiproduct f] :
    F.kernel (⨁ f) ↔ ∀ j, F.kernel (f j) := by
  refine ⟨fun h j ↦ ObjectProperty.IsStableUnderRetracts.of_biproduct F.kernel f h j,
    fun h ↦ ?_⟩
  cases nonempty_fintype J
  rw [mem_kernel_iff, IsZero.iff_id_eq_zero, ← F.map_id,
    ← IsBilimit.total (biproduct.isBilimit f), Functor.map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by
    dsimp
    rw [F.map_comp, (h j).eq_of_tgt (F.map (biproduct.π f j)) 0, zero_comp]

/-- If `C` and `D` carry shifts by an additive group `G`, every shift functor on `D` preserves
zero morphisms, and `F : C ⥤ D` commutes with shifts by `G`, then `X⟦g⟧` lies in `F.kernel` if
and only if `X` lies in `F.kernel`. -/
@[grind =]
theorem kernel_shift_iff {G : Type*} [AddGroup G] [HasShift C G] [HasShift D G]
    [HasZeroMorphisms D] [∀ g : G, (shiftFunctor D g).PreservesZeroMorphisms]
    (F : C ⥤ D) [F.CommShift G] (X : C) (g : G) :
    F.kernel (X⟦g⟧) ↔ F.kernel X :=
  F.kernel.prop_shift_iff_of_isStableUnderShift X g

end Basic

section Pretriangulated

open Pretriangulated

variable {C D : Type*} [Category* C] [Category* D]
  [HasZeroObject C] [HasZeroObject D]
  [Preadditive C] [Preadditive D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- First `2`-out-of-`3` closure rule on `F.kernel`: in a distinguished triangle `T` in `C`, if
`T.obj₂` and `T.obj₃` lie in `F.kernel`, then `T.obj₁` lies in `F.kernel`. -/
theorem kernel_ext₁ (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {T : Triangle C} (hT : T ∈ distTriang C)
    (h₂ : F.kernel T.obj₂) (h₃ : F.kernel T.obj₃) :
    F.kernel T.obj₁ :=
  F.kernel.ext_of_isTriangulatedClosed₁ T hT h₂ h₃

/-- Second `2`-out-of-`3` closure rule on `F.kernel`: in a distinguished triangle `T` in `C`, if
`T.obj₁` and `T.obj₃` lie in `F.kernel`, then `T.obj₂` lies in `F.kernel`. -/
theorem kernel_ext₂ (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : F.kernel T.obj₁) (h₃ : F.kernel T.obj₃) :
    F.kernel T.obj₂ :=
  F.kernel.ext_of_isTriangulatedClosed₂ T hT h₁ h₃

/-- Third `2`-out-of-`3` closure rule on `F.kernel`: in a distinguished triangle `T` in `C`, if
`T.obj₁` and `T.obj₂` lie in `F.kernel`, then `T.obj₃` lies in `F.kernel`. -/
theorem kernel_ext₃ (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : F.kernel T.obj₁) (h₂ : F.kernel T.obj₂) :
    F.kernel T.obj₃ :=
  F.kernel.ext_of_isTriangulatedClosed₃ T hT h₁ h₂

/-- In a distinguished triangle `T` in `C`, the third vertex lies in `F.kernel` if and only if
`F.map T.mor₁` is an isomorphism in `D`. -/
theorem kernel_obj₃_iff_isIso_map_mor₁ (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {T : Triangle C} (hT : T ∈ distTriang C) :
    F.kernel T.obj₃ ↔ IsIso (F.map T.mor₁) :=
  Triangle.isZero₃_iff_isIso₁ (F.mapTriangle.obj T) (F.map_distinguished T hT)

/-- In a distinguished triangle `T` in `C`, the first vertex lies in `F.kernel` if and only if
`F.map T.mor₂` is an isomorphism in `D`. -/
theorem kernel_obj₁_iff_isIso_map_mor₂ (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {T : Triangle C} (hT : T ∈ distTriang C) :
    F.kernel T.obj₁ ↔ IsIso (F.map T.mor₂) :=
  Triangle.isZero₁_iff_isIso₂ (F.mapTriangle.obj T) (F.map_distinguished T hT)

/-- In a distinguished triangle `T` in `C`, the second vertex lies in `F.kernel` if and only if
`F.map T.mor₃` is an isomorphism in `D`. -/
theorem kernel_obj₂_iff_isIso_map_mor₃ (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {T : Triangle C} (hT : T ∈ distTriang C) :
    F.kernel T.obj₂ ↔ IsIso (F.map T.mor₃) := by
  have hiff := Triangle.isZero₂_iff_isIso₃ (F.mapTriangle.obj T) (F.map_distinguished T hT)
  dsimp [Functor.mapTriangle] at hiff
  rw [mem_kernel_iff, hiff]
  refine ⟨fun h ↦ ?_, fun h ↦ IsIso.comp_isIso⟩
  have hcomp : IsIso ((F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
      (F.commShiftIso (1 : ℤ)).inv.app T.obj₁) :=
    IsIso.comp_isIso
  simpa using hcomp

/-- **Verdier localizer cone characterization**: for a shift-commuting triangulated functor
`F : C ⥤ D`, a morphism `f : X ⟶ Y` belongs to `F.kernel.trW` if and only if `F.map f` is an
isomorphism in `D`. -/
@[simp, grind =]
theorem trW_kernel_iff (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {X Y : C} (f : X ⟶ Y) :
    F.kernel.trW f ↔ IsIso (F.map f) := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  exact (F.kernel.trW_iff_of_distinguished _ hT).trans
    (F.kernel_obj₃_iff_isIso_map_mor₁ hT)

/-- **Verdier localizer identity**: the Verdier morphism class `F.kernel.trW` equals the inverse
image `(MorphismProperty.isomorphisms D).inverseImage F` of the isomorphisms of `D`. -/
theorem trW_kernel_eq (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] :
    F.kernel.trW = (MorphismProperty.isomorphisms D).inverseImage F := by
  ext X Y f
  exact F.trW_kernel_iff f

/-- **Conservativity criterion for triangulated functors**: a shift-commuting triangulated functor
`F : C ⥤ D` between pretriangulated categories reflects isomorphisms if and only if every object
in `F.kernel` is a zero object in `C`. -/
theorem reflectsIsomorphisms_iff_forall_isZero_of_kernel
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] :
    F.ReflectsIsomorphisms ↔ ∀ X : C, F.kernel X → IsZero X := by
  refine ⟨fun hRefl X hX ↦ ?_, fun hKer ↦ ⟨fun {X Y} f hf ↦ ?_⟩⟩
  · have hMapIso : IsIso (F.map (0 : X ⟶ 0)) := by
      refine ⟨⟨0, hX.eq_of_src _ _, ?_⟩⟩
      exact (F.map_isZero (isZero_zero C)).eq_of_src _ _
    have hZeroIso : IsIso (0 : X ⟶ 0) := isIso_of_reflects_iso (0 : X ⟶ 0) F
    exact (isZero_zero C).of_iso (asIso (0 : X ⟶ 0))
  · obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
    have hZ : F.kernel Z :=
      (F.kernel_obj₃_iff_isIso_map_mor₁ (T := Triangle.mk f g h) hT).mpr hf
    exact (Triangle.isZero₃_iff_isIso₁ (Triangle.mk f g h) hT).mp (hKer Z hZ)

/-- Equality-form conservativity criterion: a shift-commuting triangulated functor `F : C ⥤ D`
reflects isomorphisms if and only if `F.kernel = IsZero`. -/
theorem reflectsIsomorphisms_iff_kernel_eq_isZero
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] :
    F.ReflectsIsomorphisms ↔ F.kernel = IsZero := by
  rw [F.reflectsIsomorphisms_iff_forall_isZero_of_kernel]
  refine ⟨fun h ↦ ?_, fun h X hX ↦ h ▸ hX⟩
  ext X
  exact ⟨h X, fun hX ↦ F.kernel_of_isZero hX⟩

end Pretriangulated

end Functor

end CategoryTheory

end FunctorKernel

section DistinguishedTriangleFunctor

namespace CategoryTheory

open Limits Pretriangulated Triangulated ZeroObject

namespace Pretriangulated

namespace Triangle

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-- Given a distinguished triangle `T` in `C` whose first vertex `T.obj₁` is zero,
`T.obj₂IsoObj₃OfIsZero₁` is the canonical isomorphism `T.obj₂ ≅ T.obj₃` with forward
morphism `T.mor₂`. -/
noncomputable def obj₂IsoObj₃OfIsZero₁ {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : IsZero T.obj₁) :
    T.obj₂ ≅ T.obj₃ :=
  @asIso _ _ _ _ T.mor₂ ((T.isZero₁_iff_isIso₂ hT).mp h₁)

/-- Definitional unfolding of `Triangle.obj₂IsoObj₃OfIsZero₁`. -/
lemma obj₂IsoObj₃OfIsZero₁_def {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : IsZero T.obj₁) :
    T.obj₂IsoObj₃OfIsZero₁ hT h₁ =
      @asIso _ _ _ _ T.mor₂ ((T.isZero₁_iff_isIso₂ hT).mp h₁) :=
  rfl

/-- The forward morphism of `Triangle.obj₂IsoObj₃OfIsZero₁` is `T.mor₂`. -/
@[simp, grind =]
lemma obj₂IsoObj₃OfIsZero₁_hom {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : IsZero T.obj₁) :
    (T.obj₂IsoObj₃OfIsZero₁ hT h₁).hom = T.mor₂ :=
  rfl

/-- Composing `T.mor₂` with the inverse of `Triangle.obj₂IsoObj₃OfIsZero₁` gives `𝟙 T.obj₂`. -/
@[reassoc (attr := simp), grind =]
lemma mor₂_comp_obj₂IsoObj₃OfIsZero₁_inv {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : IsZero T.obj₁) :
    T.mor₂ ≫ (T.obj₂IsoObj₃OfIsZero₁ hT h₁).inv = 𝟙 T.obj₂ :=
  (T.obj₂IsoObj₃OfIsZero₁ hT h₁).hom_inv_id

/-- Composing the inverse of `Triangle.obj₂IsoObj₃OfIsZero₁` with `T.mor₂` gives `𝟙 T.obj₃`. -/
@[reassoc (attr := simp), grind =]
lemma obj₂IsoObj₃OfIsZero₁_inv_comp_mor₂ {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : IsZero T.obj₁) :
    (T.obj₂IsoObj₃OfIsZero₁ hT h₁).inv ≫ T.mor₂ = 𝟙 T.obj₃ :=
  (T.obj₂IsoObj₃OfIsZero₁ hT h₁).inv_hom_id

/-- Given a distinguished triangle `T` in `C` whose third vertex `T.obj₃` is zero,
`T.obj₁IsoObj₂OfIsZero₃` is the canonical isomorphism `T.obj₁ ≅ T.obj₂` with forward
morphism `T.mor₁`. -/
noncomputable def obj₁IsoObj₂OfIsZero₃ {T : Triangle C} (hT : T ∈ distTriang C)
    (h₃ : IsZero T.obj₃) :
    T.obj₁ ≅ T.obj₂ :=
  @asIso _ _ _ _ T.mor₁ ((T.isZero₃_iff_isIso₁ hT).mp h₃)

/-- Definitional unfolding of `Triangle.obj₁IsoObj₂OfIsZero₃`. -/
lemma obj₁IsoObj₂OfIsZero₃_def {T : Triangle C} (hT : T ∈ distTriang C)
    (h₃ : IsZero T.obj₃) :
    T.obj₁IsoObj₂OfIsZero₃ hT h₃ =
      @asIso _ _ _ _ T.mor₁ ((T.isZero₃_iff_isIso₁ hT).mp h₃) :=
  rfl

/-- The forward morphism of `Triangle.obj₁IsoObj₂OfIsZero₃` is `T.mor₁`. -/
@[simp, grind =]
lemma obj₁IsoObj₂OfIsZero₃_hom {T : Triangle C} (hT : T ∈ distTriang C)
    (h₃ : IsZero T.obj₃) :
    (T.obj₁IsoObj₂OfIsZero₃ hT h₃).hom = T.mor₁ :=
  rfl

/-- Composing `T.mor₁` with the inverse of `Triangle.obj₁IsoObj₂OfIsZero₃` gives `𝟙 T.obj₁`. -/
@[reassoc (attr := simp), grind =]
lemma mor₁_comp_obj₁IsoObj₂OfIsZero₃_inv {T : Triangle C} (hT : T ∈ distTriang C)
    (h₃ : IsZero T.obj₃) :
    T.mor₁ ≫ (T.obj₁IsoObj₂OfIsZero₃ hT h₃).inv = 𝟙 T.obj₁ :=
  (T.obj₁IsoObj₂OfIsZero₃ hT h₃).hom_inv_id

/-- Composing the inverse of `Triangle.obj₁IsoObj₂OfIsZero₃` with `T.mor₁` gives `𝟙 T.obj₂`. -/
@[reassoc (attr := simp), grind =]
lemma obj₁IsoObj₂OfIsZero₃_inv_comp_mor₁ {T : Triangle C} (hT : T ∈ distTriang C)
    (h₃ : IsZero T.obj₃) :
    (T.obj₁IsoObj₂OfIsZero₃ hT h₃).inv ≫ T.mor₁ = 𝟙 T.obj₂ :=
  (T.obj₁IsoObj₂OfIsZero₃ hT h₃).inv_hom_id

end Triangle

end Pretriangulated

namespace Functor

variable {I J C D : Type*} [Category* I] [Category* J] [Category* C]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A functor `T : J ⥤ Triangle C` into the category of triangles of a pretriangulated
category `C` is a distinguished triangle functor if `T.obj j` is distinguished in `C` for every
`j : J`. -/
class IsDistinguishedTriangle (T : J ⥤ Triangle C) : Prop where
  /-- Every object `j : J` maps to a distinguished triangle `T.obj j ∈ distTriang C`. -/
  obj_distinguished : ∀ j : J, T.obj j ∈ distTriang C

/-- A functor `T : J ⥤ Triangle C` satisfies `Functor.IsDistinguishedTriangle` if and only if
`T.obj j` is distinguished in `C` for every `j : J`. -/
@[simp, grind =]
lemma isDistinguishedTriangle_iff (T : J ⥤ Triangle C) :
    T.IsDistinguishedTriangle ↔ ∀ j : J, T.obj j ∈ distTriang C :=
  ⟨fun h ↦ h.obj_distinguished, fun h ↦ ⟨h⟩⟩

/-- For a distinguished triangle functor `T : J ⥤ Triangle C`, every evaluated triangle `T.obj j`
is distinguished in `C`. -/
lemma obj_distinguished (T : J ⥤ Triangle C) [T.IsDistinguishedTriangle] (j : J) :
    T.obj j ∈ distTriang C :=
  IsDistinguishedTriangle.obj_distinguished j

/-- Transport of `Functor.IsDistinguishedTriangle` across a natural isomorphism `T₁ ≅ T₂`. -/
lemma IsDistinguishedTriangle.of_iso {T₁ T₂ : J ⥤ Triangle C}
    (e : T₁ ≅ T₂) [h₁ : T₁.IsDistinguishedTriangle] :
    T₂.IsDistinguishedTriangle where
  obj_distinguished j :=
    Pretriangulated.isomorphic_distinguished (T₁.obj j) (h₁.obj_distinguished j)
      (T₂.obj j) (e.symm.app j)

/-- Natural isomorphism invariance of `Functor.IsDistinguishedTriangle`. -/
theorem isDistinguishedTriangle_iff_of_iso {T₁ T₂ : J ⥤ Triangle C} (e : T₁ ≅ T₂) :
    T₁.IsDistinguishedTriangle ↔ T₂.IsDistinguishedTriangle :=
  ⟨fun _ ↦ IsDistinguishedTriangle.of_iso e, fun _ ↦ IsDistinguishedTriangle.of_iso e.symm⟩

/-- Precomposition with any functor `G : I ⥤ J` preserves `Functor.IsDistinguishedTriangle`. -/
instance instIsDistinguishedTriangleCompLeft (G : I ⥤ J) (T : J ⥤ Triangle C)
    [hT : T.IsDistinguishedTriangle] :
    (G ⋙ T).IsDistinguishedTriangle where
  obj_distinguished i := hT.obj_distinguished (G.obj i)

/-- Postcomposition with forward triangle rotation `Pretriangulated.rotate C` preserves
`Functor.IsDistinguishedTriangle`. -/
instance instIsDistinguishedTriangleRotate (T : J ⥤ Triangle C) [hT : T.IsDistinguishedTriangle] :
    (T ⋙ Pretriangulated.rotate C).IsDistinguishedTriangle where
  obj_distinguished j := Pretriangulated.rot_of_distTriang (T.obj j) (hT.obj_distinguished j)

/-- Postcomposition with inverse triangle rotation `Pretriangulated.invRotate C` preserves
`Functor.IsDistinguishedTriangle`. -/
instance instIsDistinguishedTriangleInvRotate
    (T : J ⥤ Triangle C) [hT : T.IsDistinguishedTriangle] :
    (T ⋙ Pretriangulated.invRotate C).IsDistinguishedTriangle where
  obj_distinguished j := Pretriangulated.inv_rot_of_distTriang (T.obj j) (hT.obj_distinguished j)

/-- Postcomposition with `Triangle.shiftFunctor C n` preserves `Functor.IsDistinguishedTriangle`. -/
instance instIsDistinguishedTriangleShift
    (T : J ⥤ Triangle C) [hT : T.IsDistinguishedTriangle] (n : ℤ) :
    (T ⋙ Triangle.shiftFunctor C n).IsDistinguishedTriangle where
  obj_distinguished j := Triangle.shift_distinguished (T.obj j) (hT.obj_distinguished j) n

/-- Postcomposition with `CategoryTheory.shiftFunctor (Triangle C) n` preserves
`Functor.IsDistinguishedTriangle`. -/
instance instIsDistinguishedTriangleShiftFunctor
    (T : J ⥤ Triangle C) [hT : T.IsDistinguishedTriangle] (n : ℤ) :
    (T ⋙ CategoryTheory.shiftFunctor (Triangle C) n).IsDistinguishedTriangle where
  obj_distinguished j := Triangle.shift_distinguished (T.obj j) (hT.obj_distinguished j) n

/-- Postcomposition with `F.mapTriangle` for a shift-commuting triangulated functor `F : C ⥤ D`
preserves `Functor.IsDistinguishedTriangle`. -/
instance instIsDistinguishedTriangleMapTriangle
    [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (T : J ⥤ Triangle C) [hT : T.IsDistinguishedTriangle]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] :
    (T ⋙ F.mapTriangle).IsDistinguishedTriangle where
  obj_distinguished j := F.map_distinguished (T.obj j) (hT.obj_distinguished j)

/-- A fully faithful shift-commuting triangulated functor `F : C ⥤ D` preserves and reflects
`Functor.IsDistinguishedTriangle` under postcomposition with `F.mapTriangle`. -/
theorem isDistinguishedTriangle_mapTriangle_iff
    [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (T : J ⥤ Triangle C) (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [F.Full] [F.Faithful] :
    (T ⋙ F.mapTriangle).IsDistinguishedTriangle ↔ T.IsDistinguishedTriangle := by
  simp only [isDistinguishedTriangle_iff, comp_obj, F.map_distinguished_iff]

/-- On any pretriangulated category `C`, `contractibleTriangleFunctor C` is a distinguished
triangle functor. -/
instance instIsDistinguishedTriangleContractible :
    (contractibleTriangleFunctor C).IsDistinguishedTriangle where
  obj_distinguished X := Pretriangulated.contractible_distinguished X

/-- For any `t`-structure `t` on `C` and `n : ℤ`, `t.triangleLTGE n` is a distinguished triangle
functor. -/
instance instIsDistinguishedTriangleTStructureLTGE (t : TStructure C) (n : ℤ) :
    (t.triangleLTGE n).IsDistinguishedTriangle where
  obj_distinguished X := t.triangleLTGE_distinguished n X

/-- For any `t`-structure `t` on `C` and `n : ℤ`, `t.triangleLEGT n` is a distinguished triangle
functor. -/
instance instIsDistinguishedTriangleTStructureLEGT (t : TStructure C) (n : ℤ) :
    (t.triangleLEGT n).IsDistinguishedTriangle where
  obj_distinguished X := t.triangleLEGT_distinguished n X

/-- For a distinguished triangle functor `T : J ⥤ Triangle C`, the whiskered natural
transformation `whiskerLeft T Triangle.π₂Toπ₃ : T ⋙ Triangle.π₂ ⟶ T ⋙ Triangle.π₃`
is an isomorphism if and only if the first vertex `(T.obj j).obj₁` is zero for every `j : J`. -/
theorem isIso_whiskerLeft_π₂Toπ₃_iff
    (T : J ⥤ Triangle C) [T.IsDistinguishedTriangle] :
    IsIso (whiskerLeft T Triangle.π₂Toπ₃) ↔ ∀ j : J, IsZero (T.obj j).obj₁ := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact forall_congr' fun j ↦ ((T.obj j).isZero₁_iff_isIso₂ (T.obj_distinguished j)).symm

/-- **Single-term concentration (first vertex zero)**: if `T : J ⥤ Triangle C` is a distinguished
triangle functor and `(T.obj j).obj₁` is zero for every `j : J`, then the whiskered natural
transformation `whiskerLeft T Triangle.π₂Toπ₃ : T ⋙ Triangle.π₂ ⟶ T ⋙ Triangle.π₃`
is an isomorphism. -/
theorem isIso_whiskerLeft_π₂Toπ₃_of_isZero₁
    (T : J ⥤ Triangle C) [T.IsDistinguishedTriangle]
    (h₁ : ∀ j : J, IsZero (T.obj j).obj₁) :
    IsIso (whiskerLeft T Triangle.π₂Toπ₃) :=
  (T.isIso_whiskerLeft_π₂Toπ₃_iff).mpr h₁

/-- Bundled natural isomorphism `T ⋙ Triangle.π₂ ≅ T ⋙ Triangle.π₃` induced by
`Triangle.π₂Toπ₃` when `T : J ⥤ Triangle C` is a distinguished triangle functor whose first
vertex vanishes at every object of `J`. -/
noncomputable def compPi₂IsoCompPi₃OfIsZero₁
    (T : J ⥤ Triangle C) [T.IsDistinguishedTriangle]
    (h₁ : ∀ j : J, IsZero (T.obj j).obj₁) :
    T ⋙ Triangle.π₂ ≅ T ⋙ Triangle.π₃ :=
  @asIso _ _ _ _ (whiskerLeft T Triangle.π₂Toπ₃)
    (T.isIso_whiskerLeft_π₂Toπ₃_of_isZero₁ h₁)

/-- Definitional unfolding of `Functor.compPi₂IsoCompPi₃OfIsZero₁`. -/
lemma compPi₂IsoCompPi₃OfIsZero₁_def
    (T : J ⥤ Triangle C) [T.IsDistinguishedTriangle]
    (h₁ : ∀ j : J, IsZero (T.obj j).obj₁) :
    T.compPi₂IsoCompPi₃OfIsZero₁ h₁ =
      @asIso _ _ _ _ (whiskerLeft T Triangle.π₂Toπ₃)
        (T.isIso_whiskerLeft_π₂Toπ₃_of_isZero₁ h₁) :=
  rfl

/-- The forward natural transformation of `Functor.compPi₂IsoCompPi₃OfIsZero₁` is
`whiskerLeft T Triangle.π₂Toπ₃`. -/
@[simp, grind =]
lemma compPi₂IsoCompPi₃OfIsZero₁_hom
    (T : J ⥤ Triangle C) [T.IsDistinguishedTriangle]
    (h₁ : ∀ j : J, IsZero (T.obj j).obj₁) :
    (T.compPi₂IsoCompPi₃OfIsZero₁ h₁).hom = whiskerLeft T Triangle.π₂Toπ₃ :=
  rfl

/-- Forward component of `Functor.compPi₂IsoCompPi₃OfIsZero₁` at `j : J`. -/
@[grind =]
lemma compPi₂IsoCompPi₃OfIsZero₁_hom_app
    (T : J ⥤ Triangle C) [T.IsDistinguishedTriangle]
    (h₁ : ∀ j : J, IsZero (T.obj j).obj₁) (j : J) :
    (T.compPi₂IsoCompPi₃OfIsZero₁ h₁).hom.app j = (T.obj j).mor₂ :=
  rfl

/-- The inverse component of `Functor.compPi₂IsoCompPi₃OfIsZero₁` at `j : J` equals the inverse
of `(T.obj j).obj₂IsoObj₃OfIsZero₁`. -/
@[simp, grind =]
lemma compPi₂IsoCompPi₃OfIsZero₁_inv_app
    (T : J ⥤ Triangle C) [T.IsDistinguishedTriangle]
    (h₁ : ∀ j : J, IsZero (T.obj j).obj₁) (j : J) :
    (T.compPi₂IsoCompPi₃OfIsZero₁ h₁).inv.app j =
      ((T.obj j).obj₂IsoObj₃OfIsZero₁ (T.obj_distinguished j) (h₁ j)).inv := by
  let φ : (T.obj j).obj₃ ⟶ (T.obj j).obj₂ :=
    (T.compPi₂IsoCompPi₃OfIsZero₁ h₁).inv.app j
  change φ = ((T.obj j).obj₂IsoObj₃OfIsZero₁ (T.obj_distinguished j) (h₁ j)).inv
  have hIso : IsIso (T.obj j).mor₂ :=
    ((T.obj j).isZero₁_iff_isIso₂ (T.obj_distinguished j)).mp (h₁ j)
  have hcomp : (T.obj j).mor₂ ≫ φ = 𝟙 (T.obj j).obj₂ :=
    congr_app (T.compPi₂IsoCompPi₃OfIsZero₁ h₁).hom_inv_id j
  rw [← cancel_epi (T.obj j).mor₂, hcomp,
    Triangle.mor₂_comp_obj₂IsoObj₃OfIsZero₁_inv (T.obj_distinguished j) (h₁ j)]

/-- For a distinguished triangle functor `T : J ⥤ Triangle C`, the whiskered natural
transformation `whiskerLeft T Triangle.π₁Toπ₂ : T ⋙ Triangle.π₁ ⟶ T ⋙ Triangle.π₂`
is an isomorphism if and only if the third vertex `(T.obj j).obj₃` is zero for every `j : J`. -/
theorem isIso_whiskerLeft_π₁Toπ₂_iff
    (T : J ⥤ Triangle C) [T.IsDistinguishedTriangle] :
    IsIso (whiskerLeft T Triangle.π₁Toπ₂) ↔ ∀ j : J, IsZero (T.obj j).obj₃ := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact forall_congr' fun j ↦ ((T.obj j).isZero₃_iff_isIso₁ (T.obj_distinguished j)).symm

/-- **Single-term concentration (third vertex zero)**: if `T : J ⥤ Triangle C` is a distinguished
triangle functor and `(T.obj j).obj₃` is zero for every `j : J`, then the whiskered natural
transformation `whiskerLeft T Triangle.π₁Toπ₂ : T ⋙ Triangle.π₁ ⟶ T ⋙ Triangle.π₂`
is an isomorphism. -/
theorem isIso_whiskerLeft_π₁Toπ₂_of_isZero₃
    (T : J ⥤ Triangle C) [T.IsDistinguishedTriangle]
    (h₃ : ∀ j : J, IsZero (T.obj j).obj₃) :
    IsIso (whiskerLeft T Triangle.π₁Toπ₂) :=
  (T.isIso_whiskerLeft_π₁Toπ₂_iff).mpr h₃

/-- Bundled natural isomorphism `T ⋙ Triangle.π₁ ≅ T ⋙ Triangle.π₂` induced by
`Triangle.π₁Toπ₂` when `T : J ⥤ Triangle C` is a distinguished triangle functor whose third
vertex vanishes at every object of `J`. -/
noncomputable def compPi₁IsoCompPi₂OfIsZero₃
    (T : J ⥤ Triangle C) [T.IsDistinguishedTriangle]
    (h₃ : ∀ j : J, IsZero (T.obj j).obj₃) :
    T ⋙ Triangle.π₁ ≅ T ⋙ Triangle.π₂ :=
  @asIso _ _ _ _ (whiskerLeft T Triangle.π₁Toπ₂)
    (T.isIso_whiskerLeft_π₁Toπ₂_of_isZero₃ h₃)

/-- Definitional unfolding of `Functor.compPi₁IsoCompPi₂OfIsZero₃`. -/
lemma compPi₁IsoCompPi₂OfIsZero₃_def
    (T : J ⥤ Triangle C) [T.IsDistinguishedTriangle]
    (h₃ : ∀ j : J, IsZero (T.obj j).obj₃) :
    T.compPi₁IsoCompPi₂OfIsZero₃ h₃ =
      @asIso _ _ _ _ (whiskerLeft T Triangle.π₁Toπ₂)
        (T.isIso_whiskerLeft_π₁Toπ₂_of_isZero₃ h₃) :=
  rfl

/-- The forward natural transformation of `Functor.compPi₁IsoCompPi₂OfIsZero₃` is
`whiskerLeft T Triangle.π₁Toπ₂`. -/
@[simp, grind =]
lemma compPi₁IsoCompPi₂OfIsZero₃_hom
    (T : J ⥤ Triangle C) [T.IsDistinguishedTriangle]
    (h₃ : ∀ j : J, IsZero (T.obj j).obj₃) :
    (T.compPi₁IsoCompPi₂OfIsZero₃ h₃).hom = whiskerLeft T Triangle.π₁Toπ₂ :=
  rfl

/-- Forward component of `Functor.compPi₁IsoCompPi₂OfIsZero₃` at `j : J`. -/
@[grind =]
lemma compPi₁IsoCompPi₂OfIsZero₃_hom_app
    (T : J ⥤ Triangle C) [T.IsDistinguishedTriangle]
    (h₃ : ∀ j : J, IsZero (T.obj j).obj₃) (j : J) :
    (T.compPi₁IsoCompPi₂OfIsZero₃ h₃).hom.app j = (T.obj j).mor₁ :=
  rfl

/-- The inverse component of `Functor.compPi₁IsoCompPi₂OfIsZero₃` at `j : J` equals the inverse
of `(T.obj j).obj₁IsoObj₂OfIsZero₃`. -/
@[simp, grind =]
lemma compPi₁IsoCompPi₂OfIsZero₃_inv_app
    (T : J ⥤ Triangle C) [T.IsDistinguishedTriangle]
    (h₃ : ∀ j : J, IsZero (T.obj j).obj₃) (j : J) :
    (T.compPi₁IsoCompPi₂OfIsZero₃ h₃).inv.app j =
      ((T.obj j).obj₁IsoObj₂OfIsZero₃ (T.obj_distinguished j) (h₃ j)).inv := by
  let φ : (T.obj j).obj₂ ⟶ (T.obj j).obj₁ :=
    (T.compPi₁IsoCompPi₂OfIsZero₃ h₃).inv.app j
  change φ = ((T.obj j).obj₁IsoObj₂OfIsZero₃ (T.obj_distinguished j) (h₃ j)).inv
  have hIso : IsIso (T.obj j).mor₁ :=
    ((T.obj j).isZero₃_iff_isIso₁ (T.obj_distinguished j)).mp (h₃ j)
  have hcomp : (T.obj j).mor₁ ≫ φ = 𝟙 (T.obj j).obj₁ :=
    congr_app (T.compPi₁IsoCompPi₂OfIsZero₃ h₃).hom_inv_id j
  rw [← cancel_epi (T.obj j).mor₁, hcomp,
    Triangle.mor₁_comp_obj₁IsoObj₂OfIsZero₃_inv (T.obj_distinguished j) (h₃ j)]

end Functor

end CategoryTheory

end DistinguishedTriangleFunctor

section HomotopyCategoryWitnesses

namespace HomotopyCategory

open CategoryTheory CategoryTheory.Limits

/-- For any preadditive category `A` with a zero object and any `n : ℤ`, the single-degree complex
`(HomotopyCategory.singleFunctor A n).obj X` is zero in `HomotopyCategory A (ComplexShape.up ℤ)`
if and only if `X` is zero in `A`. -/
@[simp, grind =]
theorem isZero_singleFunctor_obj_iff {A : Type*} [Category* A]
    [Preadditive A] [HasZeroObject A] (n : ℤ) (X : A) :
    IsZero ((singleFunctor A n).obj X) ↔ IsZero X := by
  refine ⟨fun h0 ↦ ?_, (singleFunctor A n).map_isZero⟩
  rw [← quotient_obj_singleFunctors_obj, isZero_quotient_obj_iff] at h0
  obtain ⟨H⟩ := h0
  have hcomm := H.comm n
  simp only [HomologicalComplex.id_f, dNext, AddMonoidHom.mk'_apply,
    CochainComplex.singleFunctor_obj_d, zero_comp, prevD, comp_zero, add_zero,
    HomologicalComplex.zero_f_apply] at hcomm
  exact ((IsZero.iff_id_eq_zero _).mpr hcomm).of_iso
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n X).symm

end HomotopyCategory

namespace CategoryTheory.Functor

open Limits Pretriangulated ZeroObject

universe u

/-- Over any nontrivial ring `R`, the homotopy category
`HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ)` is nontrivial. -/
theorem nontrivial_homotopyCategory_moduleCat (R : Type u) [Ring R] [Nontrivial R] :
    Nontrivial (HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ)) :=
  ⟨(HomotopyCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R), 0, fun hEq ↦
    not_subsingleton R <| ModuleCat.isZero_of_iff_subsingleton.mp <|
      (HomotopyCategory.isZero_singleFunctor_obj_iff 0 _).mp (hEq ▸ isZero_zero _)⟩

attribute [instance] nontrivial_homotopyCategory_moduleCat

/-- The homotopy category `HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)` of
`ℤ`-module cochain complexes is nontrivial. -/
theorem nontrivial_homotopyCategory_moduleCat_int :
    Nontrivial (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) :=
  nontrivial_homotopyCategory_moduleCat ℤ

/-- Non-vacuous proper retract witness for `Pretriangulated.distinguished_of_retract` on
`HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)`: there exist a triangle `T` with
non-zero first vertex, a distinguished triangle `T'`, and a proper (non-isomorphism) retract
`r : Retract T T'` such that `T` is distinguished. -/
theorem exists_proper_retract_distinguished_homotopyCategory_int :
    have : Nontrivial (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) :=
      nontrivial_homotopyCategory_moduleCat_int
    ∃ (T T' : Triangle (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)))
      (r : Retract T T'),
      ¬ IsZero T.obj₁ ∧ ¬ IsIso r.i ∧
        T' ∈ distTriang (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) ∧
        T ∈ distTriang (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) := by
  let H := HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)
  let X : H := (HomotopyCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)
  have hX : ¬ IsZero X := fun h ↦
    not_subsingleton ℤ <| ModuleCat.isZero_of_iff_subsingleton.mp <|
      (HomotopyCategory.isZero_singleFunctor_obj_iff 0 _).mp h
  let rObj : Retract X (X ⊞ X) :=
    { i := biprod.inl
      r := biprod.fst
      retract := biprod.inl_fst }
  let rTri : Retract ((contractibleTriangleFunctor H).obj X)
      ((contractibleTriangleFunctor H).obj (X ⊞ X)) :=
    rObj.map (contractibleTriangleFunctor H)
  have hT' : (contractibleTriangleFunctor H).obj (X ⊞ X) ∈ distTriang H :=
    contractible_distinguished (X ⊞ X)
  refine ⟨_, _, rTri, hX, fun hIso ↦ hX ?_, hT', distinguished_of_retract rTri hT'⟩
  have hInlIso : IsIso (biprod.inl : X ⟶ X ⊞ X) :=
    inferInstanceAs (IsIso (Triangle.π₁.map rTri.i))
  have hSndZero : (biprod.snd : X ⊞ X ⟶ X) = 0 := by
    rw [← cancel_epi (biprod.inl : X ⟶ X ⊞ X), biprod.inl_snd, comp_zero]
  have hIdZero : (𝟙 X : X ⟶ X) = 0 := by
    rw [← (biprod.inr_snd : (biprod.inr : X ⟶ X ⊞ X) ≫ biprod.snd = 𝟙 X),
      hSndZero, comp_zero]
  exact (IsZero.iff_id_eq_zero X).mpr hIdZero

/-- In `HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ)`, the degree-`j` single complex of
any `R`-module `M` lies in the kernel of the degree-`i` homology functor whenever `i ≠ j`. -/
theorem kernel_homologyFunctor_singleFunctor_of_ne (R : Type u) [Ring R]
    (M : ModuleCat.{u} R) {i j : ℤ} (hij : i ≠ j) :
    (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i).kernel
      ((HomotopyCategory.singleFunctor (ModuleCat.{u} R) j).obj M) := by
  rw [mem_kernel_iff, ← HomotopyCategory.quotient_obj_singleFunctors_obj]
  have hiso :=
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (ComplexShape.up ℤ) i).app
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) j).obj M)
  exact (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) j M i hij).of_iso hiso

/-- Over any nontrivial ring `R`, the degree-`n` single complex of `R` does not lie in the kernel
of the degree-`n` homology functor on `HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ)`. -/
theorem not_kernel_homologyFunctor_singleFunctor_self (R : Type u) [Ring R]
    [Nontrivial R] (n : ℤ) :
    ¬ (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) n).kernel
      ((HomotopyCategory.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)) := by
  intro h
  rw [mem_kernel_iff, ← HomotopyCategory.quotient_obj_singleFunctors_obj] at h
  have hiso :=
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (ComplexShape.up ℤ) n).app
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R))
  have hCo : IsZero
      ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) n).obj
        ((CochainComplex.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R))) :=
    h.of_iso hiso.symm
  exact not_subsingleton R <| ModuleCat.isZero_of_iff_subsingleton.mp <|
    hCo.of_iso
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n (ModuleCat.of R R)).symm

/-- Non-vacuous positive witness on `HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)`:
there exists a non-zero object in the kernel of the degree-`0` homology functor. -/
theorem exists_kernel_homotopyCategory_int :
    have : Nontrivial (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) :=
      nontrivial_homotopyCategory_moduleCat_int
    ∃ X : HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ),
      ¬ IsZero X ∧
        (HomotopyCategory.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).kernel X :=
  ⟨(HomotopyCategory.singleFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ),
    fun h ↦ not_subsingleton ℤ <| ModuleCat.isZero_of_iff_subsingleton.mp <|
      (HomotopyCategory.isZero_singleFunctor_obj_iff 1 _).mp h,
    kernel_homologyFunctor_singleFunctor_of_ne ℤ (ModuleCat.of ℤ ℤ)
      (i := 0) (j := 1) (by decide)⟩

/-- Non-tautological negative witness on
`HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)`: there exists an object outside the
kernel of the degree-`0` homology functor. -/
theorem exists_not_kernel_homotopyCategory_int :
    have : Nontrivial (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) :=
      nontrivial_homotopyCategory_moduleCat_int
    ∃ X : HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ),
      ¬ (HomotopyCategory.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).kernel X :=
  ⟨(HomotopyCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ),
    not_kernel_homologyFunctor_singleFunctor_self ℤ 0⟩

/-- Positive witness for `Functor.IsDistinguishedTriangle` on the nontrivial category
`HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)` whose evaluated triangle at a non-zero
object has a non-zero vertex. -/
theorem exists_isDistinguishedTriangle_homotopyCategory_int :
    have : Nontrivial (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) :=
      nontrivial_homotopyCategory_moduleCat_int
    ∃ (T : HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) ⥤
        Triangle (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)))
      (X : HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)),
      ¬ IsZero (T.obj X).obj₁ ∧ T.IsDistinguishedTriangle :=
  ⟨contractibleTriangleFunctor (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)),
    (HomotopyCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ),
    fun h ↦ not_subsingleton ℤ <| ModuleCat.isZero_of_iff_subsingleton.mp <|
      (HomotopyCategory.isZero_singleFunctor_obj_iff 0 _).mp h, inferInstance⟩

/-- Negative witness for `Functor.IsDistinguishedTriangle` on the nontrivial category
`HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)`. -/
theorem exists_not_isDistinguishedTriangle_homotopyCategory_int :
    have : Nontrivial (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) :=
      nontrivial_homotopyCategory_moduleCat_int
    ∃ T : HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) ⥤
        Triangle (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)),
      ¬ T.IsDistinguishedTriangle := by
  let H := HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)
  let Z : H ⥤ H := (Functor.const H).obj 0
  refine ⟨Triangle.functorMk (0 : 𝟭 H ⟶ Z) (0 : Z ⟶ Z)
      (0 : Z ⟶ 𝟭 H ⋙ shiftFunctor H (1 : ℤ)),
    fun hT ↦ not_subsingleton ℤ <| (ModuleCat.isZero_of_iff_subsingleton (R := ℤ)).mp <|
      (HomotopyCategory.isZero_singleFunctor_obj_iff 0 (ModuleCat.of ℤ ℤ)).mp ?_⟩
  exact Triangle.isZero₁_of_isZero₂₃ _
    (hT.obj_distinguished
      ((HomotopyCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)))
    (isZero_zero H) (isZero_zero H)

end CategoryTheory.Functor

end HomotopyCategoryWitnesses
