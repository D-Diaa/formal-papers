module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ClearingBlowup
public import TauCeti.AlgebraicGeometry.Blowup.Product
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant

import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Finiteness.Ideal
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Blowup Domination over Open Subschemes (Deligne's Nagata Step)

This module proves the local blowup-domination theorem needed for Noetherian Nagata
compactification (Deligne's proof):

1. **Open-immersion criterion for blowup lifts** (`isOpenImmersion_blowupLift_of_comap_eq`):
   if `L ≤ K` are ideal sheaves on `P` whose pullbacks agree on an open `V₂ ⊆ Bl_L(P)`, then the
   canonical blowup lift `V₂ ⟶ Bl_K(P)` is an open immersion.
2. **Power-supremum modification** (`exists_pow_sup_openImmersion`): on a locally Noetherian
   scheme `P`, if `V(L · 𝒪_{Bl_L(P)}) ∩ V₂ ⊆ V(J · 𝒪_{Bl_L(P)})` on a quasi-compact open
   `V₂ ⊆ Bl_L(P)`, then for sufficiently large `N`, `V₂ ⟶ Bl_{L ⊔ J^N}(P)` is an open immersion.
3. **Open-subscheme blowup domination** (`exists_blowup_domination_open`): given proper integral
   `Spec R₀`-schemes `P₁, P₀` (`R₀` Noetherian), a proper dominant `Spec R₀`-morphism
   `g₁ : P₀ ⟶ P₁` restricting to an isomorphism over a nonempty open `U₁₂ ≤ U₁`, and an open
   `W₂ ⊆ P₀` with `W₂ ⊓ g₁⁻¹(U₁) = g₁⁻¹(U₁₂)`, there exist a `U₁`-admissible blowup
   `q : Bl_K(P₁) ⟶ P₁`, an open `Ω₁ ⊆ Bl_K(P₁)` containing `q⁻¹(U₁₂)`, and a proper morphism
   `h₁ : Ω₁ ⟶ W₂` compatible with `g₁`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData TauCeti.AlgebraicGeometry reesAlgebra

universe u

namespace AlgebraicGeometry

private lemma isAffineOpen_val {P : Scheme.{u}} (U : P.affineOpens) : IsAffineOpen U.1 := U.2

private lemma genericPoint_mem_of_nonempty {X : Scheme.{u}} [IrreducibleSpace X]
    (U : X.Opens) [Nonempty U] : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)

private lemma isDominant_of_isOpenImmersion_of_nonempty {X Y : Scheme.{u}}
    [IrreducibleSpace Y] [Nonempty X] (f : X ⟶ Y) [IsOpenImmersion f] : IsDominant f := by
  refine ⟨?_⟩
  have hne : (Set.range f).Nonempty := ⟨f (Classical.arbitrary X), ⟨_, rfl⟩⟩
  exact f.isOpenEmbedding.isOpen_range.dense hne

/-! ### Part 1: Function-field isomorphisms and uniqueness of lifts -/

section FunctionFieldUniqueness

private lemma comp_apply_eq {X Y Z : Scheme.{u}} {f₁ : X ⟶ Y} {f₂ : Y ⟶ Z} {g : X ⟶ Z}
    (h : f₁ ≫ f₂ = g) (x : X) : f₂ (f₁ x) = g x := by
  rw [← Scheme.Hom.comp_apply, h]

private lemma comp_apply_eq_comp {X Y₁ Y₂ Z : Scheme.{u}}
    {f₁ : X ⟶ Y₁} {f₂ : Y₁ ⟶ Z} {g₁ : X ⟶ Y₂} {g₂ : Y₂ ⟶ Z}
    (h : f₁ ≫ f₂ = g₁ ≫ g₂) (x : X) : f₂ (f₁ x) = g₂ (g₁ x) := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h]

private lemma ι_appLE_eq_topIso_inv {X : Scheme.{u}} (W : X.Opens) :
    W.ι.appLE W ⊤ (Scheme.Opens.ι_preimage_self W).symm.le = W.topIso.inv := by
  rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
  rfl

/-- Any dominant open immersion of integral schemes induces an isomorphism on function fields. -/
lemma isIso_functionFieldMap_of_isOpenImmersion {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsOpenImmersion f] [IsDominant f] :
    IsIso f.functionFieldMap := by
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  have _ : Nonempty V := ⟨⟨genericPoint X, hxV⟩⟩
  let W : Y.Opens := f ''ᵁ V
  have _ : Nonempty W := ⟨⟨f (genericPoint X), ⟨genericPoint X, hxV, rfl⟩⟩⟩
  have hle : V ≤ f ⁻¹ᵁ W := fun x hx ↦ ⟨x, hx, rfl⟩
  have hrange : Set.range (V.ι ≫ f) = Set.range W.ι := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
      Scheme.Opens.range_ι]
    rfl
  let e : V.toScheme ≅ W.toScheme := IsOpenImmersion.isoOfRangeEq (V.ι ≫ f) W.ι hrange
  have he : e.hom ≫ W.ι = V.ι ≫ f := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have happ_eq : f.appLE W V hle = W.topIso.inv ≫ e.hom.appTop ≫ V.topIso.hom := by
    have h1 : W.ι.appLE W ⊤ (Scheme.Opens.ι_preimage_self W).symm.le ≫ e.hom.appTop =
        f.appLE W V hle ≫ V.ι.appLE V ⊤ (Scheme.Opens.ι_preimage_self V).symm.le := by
      have he_top : (⊤ : V.toScheme.Opens) ≤ e.hom ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
      have htop_e : e.hom.appLE ⊤ ⊤ he_top = e.hom.appTop := by
        dsimp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
        erw [CategoryTheory.Functor.map_id]
        exact Category.comp_id _
      have hcongr : ∀ (g₁ g₂ : V.toScheme ⟶ Y) (hg : g₁ = g₂) (h₁ : ⊤ ≤ g₁ ⁻¹ᵁ W)
          (h₂ : ⊤ ≤ g₂ ⁻¹ᵁ W), g₁.appLE W ⊤ h₁ = g₂.appLE W ⊤ h₂ := by
        rintro _ _ rfl _ _; rfl
      rw [← htop_e, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      exact hcongr _ _ he _ _
    rw [ι_appLE_eq_topIso_inv W, ι_appLE_eq_topIso_inv V] at h1
    rw [← Category.assoc, h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have _ : IsIso e.hom.appTop :=
    ⟨⟨e.inv.appTop,
      by rw [← Scheme.Hom.comp_appTop, e.inv_hom_id, Scheme.Hom.id_appTop],
      by rw [← Scheme.Hom.comp_appTop, e.hom_inv_id, Scheme.Hom.id_appTop]⟩⟩
  have _ : IsIso (f.appLE W V hle) := by rw [happ_eq]; infer_instance
  have hgerm : f.appLE W V hle ≫ X.germToFunctionField V =
      Y.germToFunctionField W ≫ f.functionFieldMap := by
    rw [Scheme.Hom.appLE, Category.assoc]
    have hres : X.presheaf.map (homOfLE hle).op ≫ X.germToFunctionField V =
        X.germToFunctionField (f ⁻¹ᵁ W) := by
      simp [Scheme.germToFunctionField]
    rw [hres, Scheme.Hom.germToFunctionField_functionFieldMap]
  have hfrac : IsFractionRing Γ(X, V) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X V hV
  have hbij : Function.Bijective f.functionFieldMap.hom := by
    refine ⟨f.functionFieldMap.hom.injective, fun z ↦ ?_⟩
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors Γ(X, V)) z
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    obtain ⟨a', ha'⟩ := (ConcreteCategory.bijective_of_isIso (f.appLE W V hle)).2 a
    obtain ⟨b', hb'⟩ := (ConcreteCategory.bijective_of_isIso (f.appLE W V hle)).2 b
    refine ⟨Y.germToFunctionField W a' / Y.germToFunctionField W b', ?_⟩
    have hfa : f.functionFieldMap (Y.germToFunctionField W a') = X.germToFunctionField V a := by
      have h := ConcreteCategory.congr_hom hgerm a'
      simpa only [ConcreteCategory.comp_apply, ha'] using h.symm
    have hfb : f.functionFieldMap (Y.germToFunctionField W b') = X.germToFunctionField V b := by
      have h := ConcreteCategory.congr_hom hgerm b'
      simpa only [ConcreteCategory.comp_apply, hb'] using h.symm
    have hgb0 : X.germToFunctionField V b ≠ 0 := by
      intro h0
      exact hb0 (X.germToFunctionField_injective V (by rw [h0, map_zero]))
    rw [map_div₀, hfa, hfb, div_eq_iff hgb0]
    exact hab.symm
  exact (ConcreteCategory.isIso_iff_bijective f.functionFieldMap).mpr hbij

/-- Any isomorphism of integral schemes induces an isomorphism on function fields. -/
lemma isIso_functionFieldMap_of_isIso {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsIso f] [IsDominant f] :
    IsIso f.functionFieldMap :=
  isIso_functionFieldMap_of_isOpenImmersion f

/-- A dominant morphism `g₁ : P₀ ⟶ P₁` of integral schemes that restricts to an isomorphism over a
nonempty open `U₁₂ ⊆ P₁` induces an isomorphism on function fields. -/
lemma isIso_functionFieldMap_of_isIso_restrict {P₀ P₁ : Scheme.{u}}
    [IsIntegral P₀] [IsIntegral P₁] (g₁ : P₀ ⟶ P₁) [IsDominant g₁]
    (U₁₂ : P₁.Opens) [Nonempty U₁₂] [IsIso (g₁ ∣_ U₁₂)] :
    IsIso g₁.functionFieldMap := by
  have _ : Nonempty (g₁ ⁻¹ᵁ U₁₂) := Scheme.Hom.nonempty_preimage_of_isDominant g₁ U₁₂
  have _ : IsIntegral U₁₂.toScheme := isIntegral_of_isOpenImmersion U₁₂.ι
  have _ : IsIntegral (g₁ ⁻¹ᵁ U₁₂).toScheme := isIntegral_of_isOpenImmersion (g₁ ⁻¹ᵁ U₁₂).ι
  have _ : IsDominant U₁₂.ι :=
    isDominant_of_isOpenImmersion_of_nonempty U₁₂.ι
  have _ : IsDominant (g₁ ⁻¹ᵁ U₁₂).ι :=
    isDominant_of_isOpenImmersion_of_nonempty (g₁ ⁻¹ᵁ U₁₂).ι
  have _ : IsDominant (g₁ ∣_ U₁₂) := inferInstance
  have hcomp : (g₁ ∣_ U₁₂) ≫ U₁₂.ι = (g₁ ⁻¹ᵁ U₁₂).ι ≫ g₁ := morphismRestrict_ι g₁ U₁₂
  have hff : U₁₂.ι.functionFieldMap ≫ (g₁ ∣_ U₁₂).functionFieldMap =
      g₁.functionFieldMap ≫ (g₁ ⁻¹ᵁ U₁₂).ι.functionFieldMap := by
    rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp,
      Scheme.Hom.eq_functionFieldMap_iff, Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk, hcomp]
  have _ : IsIso U₁₂.ι.functionFieldMap := isIso_functionFieldMap_of_isOpenImmersion U₁₂.ι
  have _ : IsIso (g₁ ⁻¹ᵁ U₁₂).ι.functionFieldMap :=
    isIso_functionFieldMap_of_isOpenImmersion (g₁ ⁻¹ᵁ U₁₂).ι
  have _ : IsIso (g₁ ∣_ U₁₂).functionFieldMap := isIso_functionFieldMap_of_isIso (g₁ ∣_ U₁₂)
  have _ : IsIso (g₁.functionFieldMap ≫ (g₁ ⁻¹ᵁ U₁₂).ι.functionFieldMap) := by
    rw [← hff]
    infer_instance
  exact IsIso.of_isIso_comp_right g₁.functionFieldMap (g₁ ⁻¹ᵁ U₁₂).ι.functionFieldMap

/-- Two dominant `S`-morphisms `u₁, u₂ : T ⟶ P₀` from a reduced irreducible scheme into an
integral `S`-scheme separated over `S` coincide whenever their compositions with a birational
morphism `g₁ : P₀ ⟶ P₁` (restricting to an isomorphism over a nonempty open `U₁₂`) coincide. -/
lemma eq_of_comp_eq_of_isIso_restrict {S T P₀ P₁ : Scheme.{u}}
    [IsIntegral T] [IsIntegral P₀] [IsIntegral P₁]
    (f₀ : P₀ ⟶ S) [IsSeparated f₀]
    (g₁ : P₀ ⟶ P₁) [IsDominant g₁] (U₁₂ : P₁.Opens) [Nonempty U₁₂] [IsIso (g₁ ∣_ U₁₂)]
    {u₁ u₂ : T ⟶ P₀} [IsDominant u₁] [IsDominant u₂]
    (h12 : u₁ ≫ g₁ = u₂ ≫ g₁) (hS : u₁ ≫ f₀ = u₂ ≫ f₀) : u₁ = u₂ := by
  let _ : Scheme.Over P₀ S := ⟨f₀⟩
  let _ : Scheme.Over T S := ⟨u₁ ≫ f₀⟩
  have _ : IsSeparated (P₀ ↘ S) := ‹IsSeparated f₀›
  have _ : u₁.IsOver S := ⟨rfl⟩
  have _ : u₂.IsOver S := ⟨hS.symm⟩
  have _ : IsIso g₁.functionFieldMap := isIso_functionFieldMap_of_isIso_restrict g₁ U₁₂
  refine Scheme.Hom.ext_of_functionFieldMap_eq S ?_
  apply (cancel_epi g₁.functionFieldMap).mp
  rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp,
    Scheme.Hom.eq_functionFieldMap_iff, Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk, h12]

end FunctionFieldUniqueness

/-! ### Part 2: Open-immersion criterion for blowup lifts (Piece A1) -/

section BlowupLiftOpenImmersion

private noncomputable def affineBlowupChart {P : Scheme.{u}} {L K : P.IdealSheafData}
    (hLK : L ≤ K) (U : P.affineOpens) {a : Γ(P, U.1)} (haL : a ∈ L.ideal U) :
    Spec (.of ((K.ideal U).affineBlowup a (Localization.Away a))) ⟶ K.blowup :=
  affineBlowupι (Localization.Away a) (hLK U haL) ≫ K.blowupChart (isAffineOpen_val U)

private instance isOpenImmersion_affineBlowupChart {P : Scheme.{u}} {L K : P.IdealSheafData}
    (hLK : L ≤ K) (U : P.affineOpens) {a : Γ(P, U.1)} (haL : a ∈ L.ideal U) :
    IsOpenImmersion (affineBlowupChart hLK U haL) := by
  unfold affineBlowupChart
  infer_instance

private noncomputable def unionOfAffineBlowupCharts {P : Scheme.{u}} {L K : P.IdealSheafData}
    (hLK : L ≤ K) : K.blowup.Opens :=
  ⨆ p : Σ U : P.affineOpens, ↥(L.ideal U), (affineBlowupChart hLK p.1 p.2.2).opensRange

/-- On the affine blowup chart `D₊(a)` of `Bl_K(P)` with `a ∈ L(U) ≤ K(U)`, the pullback of `L`
is effective Cartier (generated by the regular element `a`). -/
private lemma isEffectiveCartier_comap_affineBlowupChart {P : Scheme.{u}}
    {L K : P.IdealSheafData} (hLK : L ≤ K) (U : P.affineOpens) {a : Γ(P, U.1)}
    (haL : a ∈ L.ideal U) :
    (L.comap (affineBlowupChart hLK U haL ≫ K.blowupToBase)).IsEffectiveCartier := by
  set R := (K.ideal U).affineBlowup a (Localization.Away a)
  set φ : Γ(P, U.1) ⟶ CommRingCat.of R := CommRingCat.ofHom (algebraMap Γ(P, U.1) R)
  have hcomp : affineBlowupChart hLK U haL ≫ K.blowupToBase =
      Spec.map φ ≫ (isAffineOpen_val U).fromSpec := by
    unfold affineBlowupChart
    rw [Category.assoc, K.blowupChart_blowupToBase (isAffineOpen_val U), toSpecCoeff_reesAlgebra,
      Category.assoc, affineBlowupι_toSpecZero_assoc]
  rw [hcomp, comap_comp, comap_fromSpec_eq_ofIdealTop, comap_ofIdealTop_map_ΓSpecIso_inv]
  have hmap : (L.ideal U).map φ.hom = Ideal.span {φ.hom a} := by
    apply le_antisymm
    · exact (Ideal.map_mono (hLK U)).trans
        (Ideal.map_algebraMap_affineBlowup (S := Localization.Away a) (hLK U haL)).le
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_map_of_mem φ.hom haL
  rw [hmap, Ideal.map_span, Set.image_singleton]
  have hreg : IsSMulRegular R (φ.hom a) :=
    (Ideal.isRegular_algebraMap_affineBlowup (I := K.ideal U) (a := a)
      (S := Localization.Away a)).1.isSMulRegular
  exact Scheme.Hom.isEffectiveCartier_ofIdealTop_span_appTop (𝟙 (Spec (.of R)))
    (Scheme.isSMulRegular_ΓSpecIso_inv hreg)

/-- For `L ≤ K` and an open `V₂ ⊆ Bl_L(P)` on which `K` and `L` have the same pullback, the
canonical lift `ι₂ : V₂ ⟶ Bl_K(P)` factors through the union `W_L` of charts indexed by elements
of `L`. -/
private lemma range_blowupLift_subset_iSup_charts {P : Scheme.{u}}
    {L K : P.IdealSheafData} (hLK : L ≤ K) (V₂ : L.blowup.Opens)
    (heq : K.comap (V₂.ι ≫ L.blowupToBase) = L.comap (V₂.ι ≫ L.blowupToBase))
    (hCart : (K.comap (V₂.ι ≫ L.blowupToBase)).IsEffectiveCartier) :
    Set.range (K.blowupLift (V₂.ι ≫ L.blowupToBase) hCart) ⊆
      (unionOfAffineBlowupCharts hLK : Set K.blowup) := by
  let ι₂ := K.blowupLift (V₂.ι ≫ L.blowupToBase) hCart
  rintro _ ⟨x, rfl⟩
  obtain ⟨U₀, hU₀, hxU₀, -⟩ := exists_isAffineOpen_mem_and_subset
    (show (V₂.ι ≫ L.blowupToBase) x ∈ (⊤ : P.Opens) from trivial)
  let U : P.affineOpens := ⟨U₀, hU₀⟩
  let f : V₂.toScheme ⟶ P := V₂.ι ≫ L.blowupToBase
  let W₀ : V₂.toScheme.Opens := f ⁻¹ᵁ U.1
  have hxW₀ : x ∈ W₀ := hxU₀
  let fU : W₀.toScheme ⟶ Spec Γ(P, U.1) := (f ∣_ U.1) ≫ hU₀.isoSpec.hom
  have hfU : fU ≫ hU₀.fromSpec = W₀.ι ≫ f := by
    dsimp only [fU]
    rw [Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec, morphismRestrict_ι]
  have hLCart_W₀ : ((ofIdealTop ((L.ideal U).map
      (Scheme.ΓSpecIso Γ(P, U.1)).inv.hom)).comap fU).IsEffectiveCartier := by
    rw [← comap_fromSpec_eq_ofIdealTop L hU₀, ← comap_comp, hfU, comap_comp]
    exact (heq ▸ hCart).comap W₀.ι
  obtain ⟨T, hxT, g, hg_reg, hTg⟩ := (isEffectiveCartier_iff _).mp hLCart_W₀ ⟨x, hxW₀⟩
  rw [ideal_comap_ofIdealTop_map_ΓSpecIso_inv] at hTg
  set ψ := (Scheme.ΓSpecIso Γ(P, U.1)).inv ≫ fU.appLE ⊤ T le_top
  have hcover := _root_.AlgebraicGeometry.iSup_basicOpen_of_span_eq_top T.1 _
    (Ideal.span_setOf_mul_eq_eq_top hg_reg hTg)
  obtain ⟨c, ⟨a, haL, hca⟩, hxc⟩ :
      ∃ c ∈ {c | ∃ a ∈ L.ideal U, c * g = ψ a},
        (⟨x, hxW₀⟩ : W₀.toScheme) ∈ W₀.toScheme.basicOpen c := by
    have hx : (⟨x, hxW₀⟩ : W₀.toScheme) ∈
        ⨆ c ∈ {c | ∃ a ∈ L.ideal U, c * g = ψ a}, W₀.toScheme.basicOpen c := by
      rw [hcover]; exact hxT
    obtain ⟨c, hc⟩ := Opens.mem_iSup.mp hx
    obtain ⟨hcmem, hxc⟩ := Opens.mem_iSup.mp hc
    exact ⟨c, hcmem, hxc⟩
  let T' : W₀.toScheme.Opens := W₀.toScheme.basicOpen c
  have hT'aff : IsAffineOpen T' := T.2.basicOpen c
  let T'A : W₀.toScheme.affineOpens := ⟨T', hT'aff⟩
  have hT'T : T' ≤ T.1 := W₀.toScheme.basicOpen_le c
  set ρ := W₀.toScheme.presheaf.map (homOfLE hT'T).op
  have hψT' : ψ ≫ ρ = (Scheme.ΓSpecIso Γ(P, U.1)).inv ≫ fU.appLE ⊤ T' le_top := by
    rw [Category.assoc]
    exact congrArg _ (fU.appLE_map _ _)
  have hunit : IsUnit (ρ c) := W₀.toScheme.toRingedSpace.isUnit_res_basicOpen c
  have ha' : (ψ ≫ ρ) a = ρ c * ρ g := by rw [CommRingCat.comp_apply, ← hca, map_mul]
  have hreg_a : IsSMulRegular Γ(W₀.toScheme, T') ((ψ ≫ ρ) a) := by
    rw [ha']
    exact (hunit.isSMulRegular _).mul (T.2.isSMulRegular_map hT'T hg_reg)
  have hKeqL_T' : (K.ideal U).map (ψ ≫ ρ).hom = (L.ideal U).map (ψ ≫ ρ).hom := by
    have hKL_W₀ : K.comap (W₀.ι ≫ f) = L.comap (W₀.ι ≫ f) := by
      rw [comap_comp K W₀.ι f, comap_comp L W₀.ι f, heq]
    have hK_W₀ : (K.comap (W₀.ι ≫ f)).ideal T'A = (L.comap (W₀.ι ≫ f)).ideal T'A :=
      congrArg (fun I : W₀.toScheme.IdealSheafData ↦ I.ideal T'A) hKL_W₀
    rw [← hfU, comap_comp K fU hU₀.fromSpec, comap_comp L fU hU₀.fromSpec,
      comap_fromSpec_eq_ofIdealTop K hU₀, comap_fromSpec_eq_ofIdealTop L hU₀,
      ideal_comap_ofIdealTop_map_ΓSpecIso_inv, ideal_comap_ofIdealTop_map_ΓSpecIso_inv] at hK_W₀
    simpa only [hψT'] using hK_W₀
  have hspan_K : (K.ideal U).map (ψ ≫ ρ).hom ≤ Ideal.span {(ψ ≫ ρ) a} := by
    rw [hKeqL_T', CommRingCat.hom_comp, ← Ideal.map_map, hTg, Ideal.map_span,
      Set.image_singleton, ha', Ideal.span_singleton_le_span_singleton]
    exact hunit.mul_left_dvd.mpr dvd_rfl
  let _ : Algebra Γ(P, U.1) Γ(W₀.toScheme, T') := (ψ ≫ ρ).hom.toAlgebra
  let φ_lift := Ideal.affineBlowupLift (K.ideal U) a (Localization.Away a)
    hspan_K hreg_a.isLeftRegular
  let hloc : T'.toScheme ⟶ Spec (.of ((K.ideal U).affineBlowup a (Localization.Away a))) :=
    hT'aff.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ_lift.toRingHom)
  have hloc_base : hloc ≫ affineBlowupChart hLK U haL ≫ K.blowupToBase = T'.ι ≫ W₀.ι ≫ f := by
    have hring : CommRingCat.ofHom (algebraMap Γ(P, U.1) _) ≫
        CommRingCat.ofHom φ_lift.toRingHom = ψ ≫ ρ := by
      ext r
      exact φ_lift.commutes r
    have hSpec : Spec.map (CommRingCat.ofHom φ_lift.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(P, U.1)
          ((K.ideal U).affineBlowup a (Localization.Away a)))) =
        Spec.map (ψ ≫ ρ) := by
      rw [← Spec.map_comp, hring]
    have hstep1 : hloc ≫ affineBlowupChart hLK U haL ≫ K.blowupToBase =
        hT'aff.isoSpec.hom ≫ Spec.map (ψ ≫ ρ) ≫ hU₀.fromSpec := by
      dsimp only [hloc]
      unfold affineBlowupChart
      rw [Category.assoc, Category.assoc, K.blowupChart_blowupToBase (isAffineOpen_val U),
        toSpecCoeff_reesAlgebra, Category.assoc, affineBlowupι_toSpecZero_assoc]
      exact congrArg (hT'aff.isoSpec.hom ≫ ·)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ hU₀.fromSpec) hSpec))
    have hstep2 : Spec.map (ψ ≫ ρ) ≫ hU₀.fromSpec = hT'aff.fromSpec ≫ W₀.ι ≫ f := by
      rw [hψT', ← hT'aff.fromSpec_comp_eq_SpecMap fU, Category.assoc, hfU]
    have hstep3 : hT'aff.isoSpec.hom ≫ hT'aff.fromSpec ≫ W₀.ι ≫ f = T'.ι ≫ W₀.ι ≫ f := by
      rw [← hT'aff.isoSpec_inv_ι_assoc, Iso.hom_inv_id_assoc]
    exact hstep1.trans ((congrArg (hT'aff.isoSpec.hom ≫ ·) hstep2).trans hstep3)
  have hloc_eq : hloc ≫ affineBlowupChart hLK U haL = T'.ι ≫ W₀.ι ≫ ι₂ := by
    refine K.blowup_hom_ext ?_ ?_
    · rw [Category.assoc, hloc_base, Category.assoc, Category.assoc,
        K.blowupLift_blowupToBase (V₂.ι ≫ L.blowupToBase) hCart]
    · rw [Category.assoc, hloc_base, comap_comp, comap_comp]
      exact (hCart.comap W₀.ι).comap T'.ι
  have hx_eq : ι₂ x = affineBlowupChart hLK U haL (hloc ⟨⟨x, hxW₀⟩, hxc⟩) := by
    have h1 := comp_apply_eq_comp hloc_eq ⟨⟨x, hxW₀⟩, hxc⟩
    have h2 : (W₀.ι ≫ ι₂) (T'.ι ⟨⟨x, hxW₀⟩, hxc⟩) = ι₂ x := by
      rw [Scheme.Hom.comp_apply]
      rfl
    exact h2.symm.trans h1.symm
  rw [hx_eq]
  exact Opens.mem_iSup.mpr ⟨⟨U, ⟨a, haL⟩⟩, ⟨hloc ⟨⟨x, hxW₀⟩, hxc⟩, rfl⟩⟩

/-- **Open-immersion criterion for blowup lifts (Piece A1)**: if `L ≤ K` are ideal sheaves on `P`
and `V₂ ⊆ Bl_L(P)` is an open on which `K` and `L` have the same pullback, then the canonical
blowup lift `V₂ ⟶ Bl_K(P)` is an open immersion. -/
theorem isOpenImmersion_blowupLift_of_comap_eq {P : Scheme.{u}}
    {L K : P.IdealSheafData} (hLK : L ≤ K) (V₂ : L.blowup.Opens)
    (heq : K.comap (V₂.ι ≫ L.blowupToBase) = L.comap (V₂.ι ≫ L.blowupToBase))
    (hCart : (K.comap (V₂.ι ≫ L.blowupToBase)).IsEffectiveCartier) :
    IsOpenImmersion (K.blowupLift (V₂.ι ≫ L.blowupToBase) hCart) := by
  let W_L : K.blowup.Opens := unionOfAffineBlowupCharts hLK
  have hLCart : (L.comap (W_L.ι ≫ K.blowupToBase)).IsEffectiveCartier := by
    refine isEffectiveCartier_of_forall_exists_isOpenImmersion _ fun x ↦ ?_
    obtain ⟨p, hx⟩ := Opens.mem_iSup.mp x.2
    have hle : Set.range (affineBlowupChart hLK p.1 p.2.2) ⊆ (W_L : Set K.blowup) := by
      rw [← Scheme.Hom.coe_opensRange]
      exact (le_iSup (fun q : Σ U : P.affineOpens, ↥(L.ideal U) ↦
        (affineBlowupChart hLK q.1 q.2.2).opensRange) p :
        (affineBlowupChart hLK p.1 p.2.2).opensRange ≤ W_L)
    let c' := IsOpenImmersion.lift W_L.ι (affineBlowupChart hLK p.1 p.2.2)
      (by simpa [Scheme.Opens.range_ι] using hle)
    have hc' : c' ≫ W_L.ι = affineBlowupChart hLK p.1 p.2.2 := IsOpenImmersion.lift_fac _ _ _
    have _ : IsOpenImmersion (c' ≫ W_L.ι) := hc'.symm ▸ inferInstance
    have _ : IsOpenImmersion c' := IsOpenImmersion.of_comp c' W_L.ι
    refine ⟨_, c', inferInstance, ?_, ?_⟩
    · obtain ⟨y, hy⟩ := hx
      refine ⟨y, Subtype.ext ?_⟩
      exact (comp_apply_eq hc' y).trans hy
    · rw [← comap_comp, ← Category.assoc, hc']
      exact isEffectiveCartier_comap_affineBlowupChart hLK p.1 p.2.2
  let r : W_L.toScheme ⟶ L.blowup := L.blowupLift (W_L.ι ≫ K.blowupToBase) hLCart
  have hr_base : r ≫ L.blowupToBase = W_L.ι ≫ K.blowupToBase :=
    L.blowupLift_blowupToBase _ hLCart
  let ι₂ := K.blowupLift (V₂.ι ≫ L.blowupToBase) hCart
  have hrange : Set.range ι₂ ⊆ Set.range W_L.ι := by
    rw [Scheme.Opens.range_ι]
    exact range_blowupLift_subset_iSup_charts hLK V₂ heq hCart
  let ι₂' : V₂.toScheme ⟶ W_L.toScheme := IsOpenImmersion.lift W_L.ι ι₂ hrange
  have hι₂' : ι₂' ≫ W_L.ι = ι₂ := IsOpenImmersion.lift_fac _ _ _
  have hι₂'r : ι₂' ≫ r = V₂.ι := by
    refine L.blowup_hom_ext ?_ ?_
    · rw [Category.assoc, hr_base, ← Category.assoc, hι₂',
        K.blowupLift_blowupToBase (V₂.ι ≫ L.blowupToBase) hCart]
    · rw [Category.assoc, hr_base, ← Category.assoc, hι₂',
        K.blowupLift_blowupToBase (V₂.ι ≫ L.blowupToBase) hCart, ← heq]
      exact hCart
  let W₂ : W_L.toScheme.Opens := r ⁻¹ᵁ V₂
  have hrange' : Set.range ι₂' ⊆ Set.range W₂.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    change r (ι₂' y) ∈ V₂
    have hpt := comp_apply_eq hι₂'r y
    exact hpt.symm ▸ y.2
  let j₁ : V₂.toScheme ⟶ W₂.toScheme := IsOpenImmersion.lift W₂.ι ι₂' hrange'
  have hj₁ : j₁ ≫ W₂.ι = ι₂' := IsOpenImmersion.lift_fac _ _ _
  let r₂ : W₂.toScheme ⟶ V₂.toScheme := r ∣_ V₂
  have hj₁r₂ : j₁ ≫ r₂ = 𝟙 V₂.toScheme := by
    apply (cancel_mono V₂.ι).mp
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hj₁, hι₂'r, Category.id_comp]
  have hr₂j₁ : r₂ ≫ j₁ = 𝟙 W₂.toScheme := by
    apply (cancel_mono (W₂.ι ≫ W_L.ι)).mp
    rw [Category.id_comp, Category.assoc, ← Category.assoc j₁, hj₁, hι₂']
    refine K.blowup_hom_ext ?_ ?_
    · dsimp only [r₂]
      rw [Category.assoc, K.blowupLift_blowupToBase, ← Category.assoc, morphismRestrict_ι,
        Category.assoc, hr_base, Category.assoc]
    · dsimp only [r₂]
      rw [Category.assoc, K.blowupLift_blowupToBase, ← Category.assoc, morphismRestrict_ι,
        Category.assoc, hr_base, comap_comp, comap_comp]
      exact (K.isEffectiveCartier_comap_blowupToBase.comap W_L.ι).comap W₂.ι
  have _ : IsIso j₁ := ⟨⟨r₂, hj₁r₂, hr₂j₁⟩⟩
  have hfac : ι₂ = j₁ ≫ W₂.ι ≫ W_L.ι := by rw [← Category.assoc, hj₁, hι₂']
  change IsOpenImmersion ι₂
  rw [hfac]
  infer_instance

end BlowupLiftOpenImmersion

/-! ### Part 3: Power-supremum modification (Piece A2) -/

section PowerSupModification

/-- **Power-supremum modification (Piece A2)**: on a locally Noetherian scheme `P`, if
`L, J` are ideal sheaves and `V₂ ⊆ Bl_L(P)` is a quasi-compact open such that
`V(L · 𝒪_{Bl_L(P)}) ∩ V₂ ⊆ V(J · 𝒪_{Bl_L(P)})`, then there exists `N : ℕ` such that
`(L ⊔ J ^ N).comap (V₂.ι ≫ L.blowupToBase) = L.comap (V₂.ι ≫ L.blowupToBase)` and hence the
canonical blowup lift `V₂ ⟶ Bl_{L ⊔ J ^ N}(P)` is an open immersion. -/
theorem exists_pow_sup_openImmersion {P : Scheme.{u}} [IsLocallyNoetherian P]
    (L J : P.IdealSheafData) (V₂ : L.blowup.Opens) [CompactSpace V₂.toScheme]
    (hsupp : ((L.comap L.blowupToBase).support : Set L.blowup) ∩ (V₂ : Set L.blowup) ⊆
      ((J.comap L.blowupToBase).support : Set L.blowup)) :
    ∃ N : ℕ,
      let K := L ⊔ J ^ N
      ∃ (_heq : K.comap (V₂.ι ≫ L.blowupToBase) = L.comap (V₂.ι ≫ L.blowupToBase))
        (hCart : (K.comap (V₂.ι ≫ L.blowupToBase)).IsEffectiveCartier),
        IsOpenImmersion (K.blowupLift (V₂.ι ≫ L.blowupToBase) hCart) := by
  classical
  have _ : IsProper L.blowupToBase := inferInstance
  have _ : IsLocallyNoetherian L.blowup :=
    LocallyOfFiniteType.isLocallyNoetherian L.blowupToBase
  have _ : IsLocallyNoetherian V₂.toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian V₂.ι
  let f : V₂.toScheme ⟶ P := V₂.ι ≫ L.blowupToBase
  have hsupp_V₂ : ((L.comap f).support : Set V₂.toScheme) ⊆
      ((J.comap f).support : Set V₂.toScheme) := by
    intro x hx
    have hxL : V₂.ι x ∈ ((L.comap L.blowupToBase).support : Set L.blowup) := by
      have h := hx
      rw [comap_comp, support_comap] at h
      exact h
    have hxJ : V₂.ι x ∈ ((J.comap L.blowupToBase).support : Set L.blowup) :=
      hsupp ⟨hxL, x.2⟩
    rw [comap_comp, support_comap]
    exact hxJ
  have hcov : (⋃ W : V₂.toScheme.affineOpens, (W.1 : Set V₂.toScheme)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨W, hW, hxW, -⟩ :=
      exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : V₂.toScheme.Opens) from trivial)
    exact ⟨⟨W, hW⟩, hxW⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun W : V₂.toScheme.affineOpens ↦ (W.1 : Set V₂.toScheme))
    (fun W ↦ W.1.isOpen) hcov.ge
  have hex : ∀ W : V₂.toScheme.affineOpens,
      ∃ n : ℕ, ((J.comap f).ideal W) ^ n ≤ (L.comap f).ideal W := by
    intro W
    have hzero : PrimeSpectrum.zeroLocus (((L.comap f).ideal W : Set Γ(V₂.toScheme, W.1))) ⊆
        PrimeSpectrum.zeroLocus (((J.comap f).ideal W : Set Γ(V₂.toScheme, W.1))) := by
      rw [← (L.comap f).fromSpec_preimage_support (isAffineOpen_val W),
        ← (J.comap f).fromSpec_preimage_support (isAffineOpen_val W)]
      exact Set.preimage_mono hsupp_V₂
    have hrad : (J.comap f).ideal W ≤ ((L.comap f).ideal W).radical :=
      (PrimeSpectrum.zeroLocus_subset_zeroLocus_iff _ _).mp hzero
    have _ : IsNoetherianRing Γ(V₂.toScheme, W.1) :=
      IsLocallyNoetherian.component_noetherian W
    exact Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  choose n hn using hex
  let N : ℕ := F.sup n
  let K : P.IdealSheafData := L ⊔ J ^ N
  have heq : K.comap f = L.comap f := by
    let 𝒰 := V₂.toScheme.openCoverOfIsOpenCover (fun W : F ↦ W.1.1) (IsOpenCover.mk <| by
      rw [eq_top_iff]
      intro x _
      obtain ⟨W, hWF, hxW⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
      exact Opens.mem_iSup.mpr ⟨⟨W, hWF⟩, hxW⟩)
    refine ext_of_comap_openCover 𝒰 fun W ↦ ?_
    change (K.comap f).comap W.1.1.ι = (L.comap f).comap W.1.1.ι
    rw [comap_ι_eq_ofIdealTop, comap_ι_eq_ofIdealTop]
    congr 1
    have hle : ((J.comap f) ^ N).ideal W.1 ≤ (L.comap f).ideal W.1 := by
      rw [ideal_pow, Pi.pow_apply]
      exact (Ideal.pow_le_pow_right (Finset.le_sup W.2)).trans (hn W.1)
    have hsup : (K.comap f).ideal W.1 = (L.comap f).ideal W.1 := by
      dsimp only [K]
      rw [comap_sup, comap_pow, ideal_sup, Pi.sup_apply]
      exact sup_eq_left.mpr hle
    rw [hsup]
  have hCart : (K.comap f).IsEffectiveCartier := by
    rw [heq]
    dsimp only [f]
    rw [comap_comp]
    exact L.isEffectiveCartier_comap_blowupToBase.comap V₂.ι
  exact ⟨N, heq, hCart, isOpenImmersion_blowupLift_of_comap_eq le_sup_left V₂ heq hCart⟩

end PowerSupModification

/-! ### Part 4: Finite products of admissible ideal sheaves -/

section FiniteProductBlowup

/-- On an integral scheme, the product of two nonzero ideal sheaves is nonzero. -/
private lemma mul_ne_bot_of_isIntegral {P : Scheme.{u}} [IsIntegral P]
    {I J : P.IdealSheafData} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : I * J ≠ ⊥ := by
  intro hbot
  obtain ⟨U, hU⟩ : ∃ U : P.affineOpens, I.ideal U ≠ ⊥ := by
    by_contra hall
    push Not at hall
    apply hI
    ext U : 2
    exact hall U
  have hUne : Nonempty U.1 := by
    by_contra hempty
    apply hU
    have hbotU : U.1 = ⊥ := by
      ext x
      exact ⟨fun hx ↦ hempty ⟨⟨x, hx⟩⟩, False.elim⟩
    have _ : Subsingleton Γ(P, U.1) := by rw [hbotU]; infer_instance
    exact Subsingleton.elim _ _
  have hJU : J.ideal U ≠ ⊥ := by
    intro hJUbot
    apply hJ
    ext V : 2
    by_cases hVne : Nonempty V.1
    · have hUV : Nonempty (U.1 ⊓ V.1 : P.Opens) :=
        ⟨⟨genericPoint P, genericPoint_mem_of_nonempty U.1, genericPoint_mem_of_nonempty V.1⟩⟩
      obtain ⟨W₀, hW₀, hxW₀, hW₀le⟩ :=
        exists_isAffineOpen_mem_and_subset (Classical.arbitrary (U.1 ⊓ V.1 : P.Opens)).2
      let W : P.affineOpens := ⟨W₀, hW₀⟩
      have hWne : Nonempty W.1 := ⟨⟨_, hxW₀⟩⟩
      have hWU : W ≤ U := fun x hx ↦ (hW₀le hx).1
      have hWV : W ≤ V := fun x hx ↦ (hW₀le hx).2
      have hJW : J.ideal W = ⊥ := by
        rw [← J.map_ideal hWU, hJUbot, Ideal.map_bot]
      change J.ideal V = ⊥
      rw [eq_bot_iff]
      intro a ha
      have hmap : P.presheaf.map (homOfLE hWV).op a ∈ J.ideal W := by
        rw [← J.map_ideal hWV]
        exact Ideal.mem_map_of_mem _ ha
      rw [hJW, Ideal.mem_bot] at hmap
      apply P.germToFunctionField_injective V.1
      rw [map_zero]
      have hres : P.germToFunctionField W.1 (P.presheaf.map (homOfLE hWV).op a) =
          P.germToFunctionField V.1 a := by
        have h := P.presheaf.germ_res (homOfLE hWV) (genericPoint P)
          (genericPoint_mem_of_nonempty W.1)
        exact ConcreteCategory.congr_hom h a
      rw [← hres, hmap, map_zero]
    · have hbotV : V.1 = ⊥ := by
        ext x
        exact ⟨fun hx ↦ hVne ⟨⟨x, hx⟩⟩, False.elim⟩
      have _ : Subsingleton Γ(P, V.1) := by rw [hbotV]; infer_instance
      exact Subsingleton.elim _ _
  have hmul : (I * J).ideal U = ⊥ := by rw [hbot]; rfl
  rw [ideal_mul, Pi.mul_apply] at hmul
  have _ : IsDomain Γ(P, U.1) := inferInstance
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  obtain ⟨b, hbJ, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJU
  have hab : a * b = 0 := by
    rw [← Ideal.mem_bot, ← hmul]
    exact Ideal.mul_mem_mul haI hbJ
  exact (mul_ne_zero ha0 hb0) hab

/-- Support of a product of two ideal sheaves is the union of their supports. -/
private lemma disjoint_support_mul {P : Scheme.{u}} {U : P.Opens} {I J : P.IdealSheafData}
    (hI : Disjoint (U : Set P) (I.support : Set P))
    (hJ : Disjoint (U : Set P) (J.support : Set P)) :
    Disjoint (U : Set P) ((I * J).support : Set P) := by
  refine Set.disjoint_left.mpr fun x hxU hxIJ ↦ ?_
  rw [support_mul, Closeds.coe_sup] at hxIJ
  rcases hxIJ with hxI | hxJ
  · exact Set.disjoint_left.mp hI hxU hxI
  · exact Set.disjoint_left.mp hJ hxU hxJ

/-- Finite common domination of a finite family of `U₁`-admissible blowups on a locally Noetherian
integral scheme `P`. -/
private lemma exists_common_admissible_blowup {P : Scheme.{u}} [IsIntegral P]
    [IsLocallyNoetherian P] {ι : Type*} (s : Finset ι) (U₁ : P.Opens)
    (K : ι → P.IdealSheafData)
    (hne : ∀ i ∈ s, K i ≠ ⊥)
    (hdisj : ∀ i ∈ s, Disjoint (U₁ : Set P) ((K i).support : Set P)) :
    ∃ (Kall : P.IdealSheafData),
      Kall ≠ ⊥ ∧
      Disjoint (U₁ : Set P) (Kall.support : Set P) ∧
      IsProper Kall.blowupToBase ∧
      ∀ i ∈ s, ∃ p : Kall.blowup ⟶ (K i).blowup,
        IsProper p ∧ p ≫ (K i).blowupToBase = Kall.blowupToBase := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⊤, ?_, ?_, inferInstance, fun i hi ↦ (Finset.notMem_empty i hi).elim⟩
    · intro hbot
      obtain ⟨x⟩ := (inferInstance : Nonempty P)
      obtain ⟨U₀, hU₀, hxU₀, -⟩ :=
        exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : P.Opens) from trivial)
      have _ : Nonempty U₀ := ⟨⟨x, hxU₀⟩⟩
      have _ : IsDomain Γ(P, U₀) := inferInstance
      have h10 : (1 : Γ(P, U₀)) = 0 := by
        have h := congrArg (fun I : P.IdealSheafData ↦ I.ideal ⟨U₀, hU₀⟩) hbot
        have hmem : (1 : Γ(P, U₀)) ∈ (⊤ : P.IdealSheafData).ideal ⟨U₀, hU₀⟩ := trivial
        rw [h] at hmem
        exact Ideal.mem_bot.mp hmem
      exact one_ne_zero h10
    · simp
  | @insert a t ha ih =>
    obtain ⟨Kt, hKt_ne, hKt_disj, _, hKt_map⟩ := ih
      (fun i hi ↦ hne i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hdisj i (Finset.mem_insert_of_mem hi))
    let Kall := K a * Kt
    have _ : IsProper Kall.blowupToBase := inferInstance
    refine ⟨Kall, mul_ne_bot_of_isIntegral (hne a (Finset.mem_insert_self a t)) hKt_ne,
      disjoint_support_mul (hdisj a (Finset.mem_insert_self a t)) hKt_disj, inferInstance, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact ⟨(K i).blowupMulFst Kt, inferInstance, (K i).blowupMulFst_blowupToBase Kt⟩
    · obtain ⟨p, hp_prop, hp_base⟩ := hKt_map i hit
      refine ⟨(K a).blowupMulSnd Kt ≫ p, inferInstance, ?_⟩
      rw [Category.assoc, hp_base, (K a).blowupMulSnd_blowupToBase Kt]

end FiniteProductBlowup

/-! ### Part 5: Open-subscheme blowup domination (Piece B-open) -/

section OpenSubschemeDomination

/-- For an affine open `A` of an integral scheme `P₀`, `Spec.map (P₀.germToFunctionField A) ≫
hA.fromSpec` equals `P₀.fromSpecStalk (genericPoint P₀)`. -/
private lemma specMap_germToFunctionField_fromSpec {P₀ : Scheme.{u}} [IsIntegral P₀]
    (A : P₀.affineOpens) [Nonempty A.1] :
    Spec.map (P₀.germToFunctionField A.1) ≫ (isAffineOpen_val A).fromSpec =
      P₀.fromSpecStalk (genericPoint P₀) :=
  (isAffineOpen_val A).fromSpecStalk_eq_fromSpecStalk (genericPoint_mem_of_nonempty A.1)

/-- For a morphism `f₀ : P₀ ⟶ Spec R₀` and an affine open `A ⊆ P₀`, `hA.fromSpec ≫ f₀` equals
`Spec.map ((ΓSpecIso R₀).inv ≫ f₀.appLE ⊤ A le_top)`. -/
private lemma fromSpec_comp_toSpec {R₀ : Type u} [CommRing R₀] {P₀ : Scheme.{u}}
    (f₀ : P₀ ⟶ Spec (.of R₀)) (A : P₀.affineOpens) :
    (isAffineOpen_val A).fromSpec ≫ f₀ =
      Spec.map ((Scheme.ΓSpecIso (.of R₀)).inv ≫ f₀.appLE ⊤ A.1 le_top) := by
  have h := (isAffineOpen_val A).fromSpec_comp_eq_SpecMap f₀
  simpa only [Scheme.Hom.appTop] using h

/-- For any morphism `f : X ⟶ Spec R` from an irreducible scheme, composing with
`X.fromSpecStalk (genericPoint X)` equals `Spec.map` of `(ΓSpecIso R).inv ≫ f.appTop ≫ germ`. -/
private lemma fromSpecStalk_comp_toSpec {X : Scheme.{u}} [IrreducibleSpace X]
    {R : CommRingCat.{u}} (f : X ⟶ Spec R) :
    X.fromSpecStalk (genericPoint X) ≫ f =
      Spec.map ((Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ X.germToFunctionField ⊤) := by
  have h1 : f = X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ f.appTop) := by
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality f, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv R, Category.comp_id]
  conv_lhs => rw [h1]
  rw [← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp]
  rfl

/-- Compatibility between `W.topIso.hom`, `germToFunctionField`, and `W.ι.functionFieldMap`. -/
private lemma topIso_hom_germToFunctionField_functionFieldMap {X : Scheme.{u}}
    [IsIntegral X] (W : X.Opens) [Nonempty W] [IsIntegral W.toScheme] [IsDominant W.ι] :
    W.topIso.hom ≫ X.germToFunctionField W ≫ W.ι.functionFieldMap =
      W.toScheme.germToFunctionField ⊤ := by
  have htop : (⊤ : W.toScheme.Opens) ≤ W.ι ⁻¹ᵁ W := (Scheme.Opens.ι_preimage_self W).symm.le
  have happ : W.ι.appLE W ⊤ htop = W.topIso.inv := ι_appLE_eq_topIso_inv W
  have h1 : W.ι.appLE W ⊤ htop ≫ W.toScheme.germToFunctionField ⊤ =
      X.germToFunctionField W ≫ W.ι.functionFieldMap := by
    have hres : W.toScheme.presheaf.map (homOfLE htop).op ≫
        W.toScheme.germToFunctionField ⊤ =
        W.toScheme.germToFunctionField (W.ι ⁻¹ᵁ W) :=
      W.toScheme.presheaf.germ_res (homOfLE htop) (genericPoint W.toScheme) trivial
    calc W.ι.appLE W ⊤ htop ≫ W.toScheme.germToFunctionField ⊤
        = W.ι.app W ≫ W.toScheme.presheaf.map (homOfLE htop).op ≫
            W.toScheme.germToFunctionField ⊤ := by
          dsimp only [Scheme.Hom.appLE]; rw [Category.assoc]
      _ = W.ι.app W ≫ W.toScheme.germToFunctionField (W.ι ⁻¹ᵁ W) := by rw [hres]
      _ = X.germToFunctionField W ≫ W.ι.functionFieldMap :=
          (Scheme.Hom.germToFunctionField_functionFieldMap W.ι W).symm
  rw [happ] at h1
  rw [← h1, Iso.hom_inv_id_assoc]

/-- Restricting a birational morphism `g₁ : P₀ ⟶ P₁` (iso over nonempty `U₁₂`) to the image `W`
of `A ∩ g₁⁻¹(U₁₂)` produces a compatible morphism `gW : W ⟶ Spec Γ(P₀, A)`. -/
private lemma exists_compatible_toSpec_on_open {P₀ P₁ : Scheme.{u}}
    [IsIntegral P₀] [IsIntegral P₁]
    (g₁ : P₀ ⟶ P₁) [IsDominant g₁] (U₁₂ : P₁.Opens) [Nonempty U₁₂] [IsIso (g₁ ∣_ U₁₂)]
    (A : P₀.affineOpens) [Nonempty A.1] :
    let e : (g₁ ⁻¹ᵁ U₁₂).toScheme ≅ U₁₂.toScheme := asIso (g₁ ∣_ U₁₂)
    let W₀ : U₁₂.toScheme.Opens := (e.inv ≫ (g₁ ⁻¹ᵁ U₁₂).ι) ⁻¹ᵁ A.1
    let W : P₁.Opens := U₁₂.ι ''ᵁ W₀
    have _ : IsIso g₁.functionFieldMap := isIso_functionFieldMap_of_isIso_restrict g₁ U₁₂
    ∃ (_hWne : Nonempty W),
    W ≤ U₁₂ ∧
    (∀ y : P₀, y ∈ A.1 → y ∈ g₁ ⁻¹ᵁ U₁₂ → g₁ y ∈ W) ∧
    ∃ (gW : W.toScheme ⟶ Spec Γ(P₀, A.1)),
      gW ≫ (isAffineOpen_val A).fromSpec ≫ g₁ = W.ι ∧
      (Scheme.ΓSpecIso Γ(P₀, A.1)).inv ≫ gW.appTop ≫ W.topIso.hom ≫
        P₁.germToFunctionField W =
        P₀.germToFunctionField A.1 ≫ inv g₁.functionFieldMap := by
  intro e W₀ W
  have _ : Nonempty (g₁ ⁻¹ᵁ U₁₂) := Scheme.Hom.nonempty_preimage_of_isDominant g₁ U₁₂
  have _ : IsIso g₁.functionFieldMap := isIso_functionFieldMap_of_isIso_restrict g₁ U₁₂
  have hmem : ∀ y : P₀, y ∈ A.1 → y ∈ g₁ ⁻¹ᵁ U₁₂ → g₁ y ∈ W := by
    intro y hyA hyU
    have hy0 : e.hom ⟨y, hyU⟩ ∈ W₀ := by
      change ((e.inv ≫ (g₁ ⁻¹ᵁ U₁₂).ι) (e.hom ⟨y, hyU⟩)) ∈ A.1
      have hpt : e.inv (e.hom ⟨y, hyU⟩) = ⟨y, hyU⟩ := comp_apply_eq e.hom_inv_id ⟨y, hyU⟩
      rw [Scheme.Hom.comp_apply, hpt]
      exact hyA
    refine ⟨e.hom ⟨y, hyU⟩, hy0, ?_⟩
    exact comp_apply_eq_comp (morphismRestrict_ι g₁ U₁₂) ⟨y, hyU⟩
  have hWne : Nonempty W := by
    have hA_gen : genericPoint P₀ ∈ A.1 := genericPoint_mem_of_nonempty A.1
    have hU_gen : genericPoint P₀ ∈ g₁ ⁻¹ᵁ U₁₂ := genericPoint_mem_of_nonempty (g₁ ⁻¹ᵁ U₁₂)
    exact ⟨⟨g₁ (genericPoint P₀), hmem (genericPoint P₀) hA_gen hU_gen⟩⟩
  have hWle : W ≤ U₁₂ := by
    rintro x ⟨z, _, rfl⟩
    exact z.2
  have hrange_eq : Set.range (W₀.ι ≫ U₁₂.ι) = Set.range W.ι := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
      Scheme.Opens.range_ι]
    rfl
  let eW : W.toScheme ≅ W₀.toScheme :=
    (IsOpenImmersion.isoOfRangeEq (W₀.ι ≫ U₁₂.ι) W.ι hrange_eq).symm
  have heW : eW.hom ≫ W₀.ι ≫ U₁₂.ι = W.ι :=
    IsOpenImmersion.isoOfRangeEq_inv_fac (W₀.ι ≫ U₁₂.ι) W.ι hrange_eq
  have hrangeA : Set.range (eW.hom ≫ W₀.ι ≫ e.inv ≫ (g₁ ⁻¹ᵁ U₁₂).ι) ⊆
      Set.range (isAffineOpen_val A).fromSpec := by
    rw [(isAffineOpen_val A).range_fromSpec]
    rintro _ ⟨w, rfl⟩
    exact (eW.hom w).2
  let gW : W.toScheme ⟶ Spec Γ(P₀, A.1) :=
    IsOpenImmersion.lift (isAffineOpen_val A).fromSpec
      (eW.hom ≫ W₀.ι ≫ e.inv ≫ (g₁ ⁻¹ᵁ U₁₂).ι) hrangeA
  have hgW_from : gW ≫ (isAffineOpen_val A).fromSpec =
      eW.hom ≫ W₀.ι ≫ e.inv ≫ (g₁ ⁻¹ᵁ U₁₂).ι :=
    IsOpenImmersion.lift_fac _ _ _
  have hgW_g₁ : gW ≫ (isAffineOpen_val A).fromSpec ≫ g₁ = W.ι := by
    rw [← Category.assoc, hgW_from, Category.assoc, Category.assoc, Category.assoc,
      ← morphismRestrict_ι g₁ U₁₂]
    change eW.hom ≫ W₀.ι ≫ e.inv ≫ e.hom ≫ U₁₂.ι = W.ι
    rw [Iso.inv_hom_id_assoc, heW]
  have _ : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  have _ : IsDominant W.ι := isDominant_of_isOpenImmersion_of_nonempty W.ι
  have _ : IsIso W.ι.functionFieldMap := isIso_functionFieldMap_of_isOpenImmersion W.ι
  let hcomp : W.toScheme ⟶ P₀ := gW ≫ (isAffineOpen_val A).fromSpec
  have _ : IsOpenImmersion hcomp := by
    change IsOpenImmersion (gW ≫ (isAffineOpen_val A).fromSpec)
    rw [hgW_from]
    infer_instance
  have _ : IsDominant hcomp := isDominant_of_isOpenImmersion_of_nonempty hcomp
  have hhcomp_ff : hcomp.functionFieldMap = inv g₁.functionFieldMap ≫ W.ι.functionFieldMap := by
    rw [IsIso.eq_inv_comp, ← Scheme.Hom.functionFieldMap_comp, Scheme.Hom.eq_functionFieldMap_iff,
      Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk, Category.assoc]
    exact congrArg (W.toScheme.fromSpecStalk (genericPoint W.toScheme) ≫ ·) hgW_g₁
  have h_eq : (Scheme.ΓSpecIso Γ(P₀, A.1)).inv ≫ gW.appTop ≫ W.topIso.hom ≫
      P₁.germToFunctionField W = P₀.germToFunctionField A.1 ≫ inv g₁.functionFieldMap := by
    apply (cancel_mono W.ι.functionFieldMap).mp
    apply Spec.map_injective
    apply (cancel_mono (isAffineOpen_val A).fromSpec).mp
    calc Spec.map (((Scheme.ΓSpecIso Γ(P₀, A.1)).inv ≫ gW.appTop ≫ W.topIso.hom ≫
            P₁.germToFunctionField W) ≫ W.ι.functionFieldMap) ≫
            (isAffineOpen_val A).fromSpec
        = Spec.map ((Scheme.ΓSpecIso Γ(P₀, A.1)).inv ≫ gW.appTop ≫
            W.toScheme.germToFunctionField ⊤) ≫ (isAffineOpen_val A).fromSpec := by
          simp only [Category.assoc, topIso_hom_germToFunctionField_functionFieldMap]
      _ = W.toScheme.fromSpecStalk (genericPoint W.toScheme) ≫ hcomp := by
          rw [← fromSpecStalk_comp_toSpec, Category.assoc]
      _ = Spec.map hcomp.functionFieldMap ≫ P₀.fromSpecStalk (genericPoint P₀) :=
          (Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk hcomp).symm
      _ = Spec.map ((P₀.germToFunctionField A.1 ≫ inv g₁.functionFieldMap) ≫
            W.ι.functionFieldMap) ≫ (isAffineOpen_val A).fromSpec := by
          rw [← specMap_germToFunctionField_fromSpec A, ← Spec.map_comp_assoc,
            hhcomp_ff, Category.assoc]
  exact ⟨hWne, hWle, hmem, gW, hgW_g₁, h_eq⟩

/-- Single affine chart domination: for a nonempty affine open `A ≤ W₂ ⊆ P₀`, produces a
`U₁`-admissible ideal sheaf `K_A` on `P₁`, a nonempty open `Ω_A ⊆ Bl_{K_A}(P₁)`, and a proper
morphism `h_A : Ω_A ⟶ A` compatible with `g₁` and covering the preimage of `W`. -/
private lemma exists_single_chart_domination {R₀ : Type u} [CommRing R₀] [IsNoetherianRing R₀]
    {P₁ P₀ : Scheme.{u}} [IsIntegral P₁] [IsIntegral P₀]
    (f₁ : P₁ ⟶ Spec (.of R₀)) [IsProper f₁]
    (f₀ : P₀ ⟶ Spec (.of R₀)) [IsProper f₀]
    (g₁ : P₀ ⟶ P₁) [IsDominant g₁] (hg₁ : g₁ ≫ f₁ = f₀)
    (U₁₂ U₁ : P₁.Opens) (hU₁₂ : U₁₂ ≤ U₁) [Nonempty U₁₂] [IsIso (g₁ ∣_ U₁₂)]
    (W₂ : P₀.Opens) (hW₂ : W₂ ⊓ g₁ ⁻¹ᵁ U₁ = g₁ ⁻¹ᵁ U₁₂)
    (A : P₀.affineOpens) [Nonempty A.1] (hAW₂ : A.1 ≤ W₂) :
    ∃ (K : P₁.IdealSheafData),
      K ≠ ⊥ ∧
      Disjoint (U₁ : Set P₁) (K.support : Set P₁) ∧
      IsProper K.blowupToBase ∧
      ∃ (Ω : K.blowup.Opens) (hA : Ω.toScheme ⟶ A.1.toScheme),
        Nonempty Ω ∧
        IsProper hA ∧
        hA ≫ A.1.ι ≫ g₁ = Ω.ι ≫ K.blowupToBase ∧
        (∀ z : K.blowup, ∀ y : P₀, y ∈ A.1 → y ∈ g₁ ⁻¹ᵁ U₁₂ →
          K.blowupToBase z = g₁ y → z ∈ Ω) := by
  have _ : IsLocallyNoetherian (Spec (.of R₀)) := inferInstance
  have _ : IsLocallyNoetherian P₁ := LocallyOfFiniteType.isLocallyNoetherian f₁
  have _ : IsLocallyNoetherian P₀ := LocallyOfFiniteType.isLocallyNoetherian f₀
  have _ : IsIso g₁.functionFieldMap := isIso_functionFieldMap_of_isIso_restrict g₁ U₁₂
  let algHom : CommRingCat.of R₀ ⟶ Γ(P₀, A.1) :=
    (Scheme.ΓSpecIso (.of R₀)).inv ≫ f₀.appLE ⊤ A.1 le_top
  let _ : Algebra R₀ Γ(P₀, A.1) := algHom.hom.toAlgebra
  have hft : Algebra.FiniteType R₀ Γ(P₀, A.1) := by
    let _ : Algebra Γ(Spec (.of R₀), ⊤) Γ(P₀, A.1) := (f₀.appLE ⊤ A.1 le_top).hom.toAlgebra
    have hft0 : Algebra.FiniteType Γ(Spec (.of R₀), ⊤) Γ(P₀, A.1) :=
      f₀.finiteType_appLE (isAffineOpen_top (Spec (.of R₀))) (isAffineOpen_val A) le_top
    obtain ⟨s, hs⟩ := hft0.out
    refine ⟨⟨s, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin Γ(Spec (.of R₀), ⊤) (s : Set Γ(P₀, A.1)) := by
      rw [hs]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin hy
    | algebraMap r =>
      have hr : algebraMap Γ(Spec (.of R₀), ⊤) Γ(P₀, A.1) r =
          algebraMap R₀ Γ(P₀, A.1) ((Scheme.ΓSpecIso (.of R₀)).hom r) := by
        change f₀.appLE ⊤ A.1 le_top r =
          ((Scheme.ΓSpecIso (.of R₀)).inv ≫ f₀.appLE ⊤ A.1 le_top)
            ((Scheme.ΓSpecIso (.of R₀)).hom r)
        rw [ConcreteCategory.comp_apply]
        have hinv : (Scheme.ΓSpecIso (.of R₀)).inv ((Scheme.ΓSpecIso (.of R₀)).hom r) = r := by
          simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using
            ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R₀)).hom_inv_id r
        rw [hinv]
      rw [hr]
      exact Subalgebra.algebraMap_mem _ _
    | add _ _ _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
    | mul _ _ _ _ hx hy => exact mul_mem (hx trivial) (hy trivial)
  let ψ : Γ(P₀, A.1) ⟶ P₁.functionField :=
    P₀.germToFunctionField A.1 ≫ inv g₁.functionFieldMap
  have hψ : CommRingCat.ofHom (algebraMap R₀ Γ(P₀, A.1)) ≫ ψ =
      (Scheme.ΓSpecIso (.of R₀)).inv ≫ f₁.appTop ≫ P₁.germToFunctionField ⊤ := by
    have h1 : f₀.appLE ⊤ A.1 le_top ≫ P₀.germToFunctionField A.1 =
        f₀.appTop ≫ P₀.germToFunctionField ⊤ := by
      have _ : Nonempty (f₀ ⁻¹ᵁ ⊤) := ⟨⟨Classical.arbitrary P₀, trivial⟩⟩
      have hle : A.1 ≤ f₀ ⁻¹ᵁ ⊤ := le_top
      have hres : P₀.presheaf.map (homOfLE hle).op ≫
          P₀.germToFunctionField A.1 = P₀.germToFunctionField (f₀ ⁻¹ᵁ ⊤) :=
        P₀.presheaf.germ_res (homOfLE hle) (genericPoint P₀) (genericPoint_mem_of_nonempty A.1)
      have hpre : f₀.app ⊤ ≫ P₀.germToFunctionField (f₀ ⁻¹ᵁ ⊤) =
          f₀.appTop ≫ P₀.germToFunctionField ⊤ := by
        simp [Scheme.Hom.appTop, Scheme.germToFunctionField]
      calc f₀.appLE ⊤ A.1 le_top ≫ P₀.germToFunctionField A.1
          = f₀.app ⊤ ≫ P₀.presheaf.map (homOfLE hle).op ≫
              P₀.germToFunctionField A.1 := by
            dsimp only [Scheme.Hom.appLE]; rw [Category.assoc]
        _ = f₀.app ⊤ ≫ P₀.germToFunctionField (f₀ ⁻¹ᵁ ⊤) := by rw [hres]
        _ = f₀.appTop ≫ P₀.germToFunctionField ⊤ := hpre
    have hg₁_top : g₁.appTop ≫ P₀.germToFunctionField ⊤ =
        P₁.germToFunctionField ⊤ ≫ g₁.functionFieldMap := by
      have _ : Nonempty (g₁ ⁻¹ᵁ ⊤) := ⟨⟨Classical.arbitrary P₀, trivial⟩⟩
      have h := (Scheme.Hom.germToFunctionField_functionFieldMap g₁ ⊤).symm
      rw [← h]
      simp [Scheme.Hom.appTop, Scheme.germToFunctionField]
    calc CommRingCat.ofHom (algebraMap R₀ Γ(P₀, A.1)) ≫ ψ
        = (Scheme.ΓSpecIso (.of R₀)).inv ≫
            (f₀.appLE ⊤ A.1 le_top ≫ P₀.germToFunctionField A.1) ≫
            inv g₁.functionFieldMap := by
          simp only [ψ, Category.assoc]; rfl
      _ = (Scheme.ΓSpecIso (.of R₀)).inv ≫
            (f₀.appTop ≫ P₀.germToFunctionField ⊤) ≫ inv g₁.functionFieldMap := by rw [h1]
      _ = (Scheme.ΓSpecIso (.of R₀)).inv ≫
            f₁.appTop ≫ (g₁.appTop ≫ P₀.germToFunctionField ⊤) ≫ inv g₁.functionFieldMap := by
          rw [← hg₁, Scheme.Hom.comp_appTop]
          simp only [Category.assoc]
      _ = (Scheme.ΓSpecIso (.of R₀)).inv ≫ f₁.appTop ≫ P₁.germToFunctionField ⊤ := by
          rw [hg₁_top, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  obtain ⟨L, hLne, Ω₀, hΩ₀ne, g₀, _, _, hg₀_prop, hg₀_over, hg₀_germ, hg₀_ext⟩ :=
    exists_clearingBlowup_proper_to_spec f₁ ψ hψ
  have _ : IsIntegral L.blowup := isIntegral_blowup hLne
  have _ : IsDominant L.blowupToBase := isDominant_blowupToBase hLne
  have _ : IsIntegral Ω₀.toScheme := isIntegral_of_isOpenImmersion Ω₀.ι
  have _ : IsDominant Ω₀.ι := isDominant_of_isOpenImmersion_of_nonempty Ω₀.ι
  have _ : IsProper L.blowupToBase := inferInstance
  let hP₀ : Ω₀.toScheme ⟶ P₀ := g₀ ≫ (isAffineOpen_val A).fromSpec
  have hhP₀_spec : Spec.map (inv g₁.functionFieldMap ≫ L.blowupToBase.functionFieldMap ≫
        Ω₀.ι.functionFieldMap) ≫ P₀.fromSpecStalk (genericPoint P₀) =
      Ω₀.toScheme.fromSpecStalk (genericPoint Ω₀.toScheme) ≫ hP₀ := by
    calc Spec.map (inv g₁.functionFieldMap ≫ L.blowupToBase.functionFieldMap ≫
            Ω₀.ι.functionFieldMap) ≫ P₀.fromSpecStalk (genericPoint P₀)
        = Spec.map ((P₀.germToFunctionField A.1 ≫ inv g₁.functionFieldMap) ≫
            L.blowupToBase.functionFieldMap ≫ Ω₀.ι.functionFieldMap) ≫
            (isAffineOpen_val A).fromSpec := by
          rw [← specMap_germToFunctionField_fromSpec A, ← Spec.map_comp_assoc, Category.assoc]
      _ = Spec.map ((Scheme.ΓSpecIso Γ(P₀, A.1)).inv ≫ g₀.appTop ≫
            Ω₀.toScheme.germToFunctionField ⊤) ≫ (isAffineOpen_val A).fromSpec := by
          have hg := hg₀_germ inferInstance inferInstance
          rw [← topIso_hom_germToFunctionField_functionFieldMap Ω₀]
          have hcomp : ((Scheme.ΓSpecIso Γ(P₀, A.1)).inv ≫ g₀.appTop ≫ Ω₀.topIso.hom ≫
              L.blowup.germToFunctionField Ω₀) ≫ Ω₀.ι.functionFieldMap =
              (ψ ≫ L.blowupToBase.functionFieldMap) ≫ Ω₀.ι.functionFieldMap := by rw [hg]
          have hcomp' : (P₀.germToFunctionField A.1 ≫ inv g₁.functionFieldMap) ≫
              L.blowupToBase.functionFieldMap ≫ Ω₀.ι.functionFieldMap =
              (Scheme.ΓSpecIso Γ(P₀, A.1)).inv ≫ g₀.appTop ≫ Ω₀.topIso.hom ≫
                L.blowup.germToFunctionField Ω₀ ≫ Ω₀.ι.functionFieldMap := by
            simpa only [ψ, Category.assoc] using hcomp.symm
          rw [hcomp']
      _ = Ω₀.toScheme.fromSpecStalk (genericPoint Ω₀.toScheme) ≫ hP₀ := by
          rw [← fromSpecStalk_comp_toSpec, Category.assoc]
  have hhP₀_dom : IsDominant hP₀ :=
    Scheme.Hom.isDominant_of_SpecMap_fromSpecStalk hP₀ _ hhP₀_spec
  have hhP₀_ff : hP₀.functionFieldMap =
      inv g₁.functionFieldMap ≫ L.blowupToBase.functionFieldMap ≫ Ω₀.ι.functionFieldMap := by
    rw [eq_comm, Scheme.Hom.eq_functionFieldMap_iff]
    exact hhP₀_spec
  have hhP₀_g₁ : hP₀ ≫ g₁ = Ω₀.ι ≫ L.blowupToBase := by
    let _ : Scheme.Over P₁ (Spec (.of R₀)) := ⟨f₁⟩
    let _ : Scheme.Over Ω₀.toScheme (Spec (.of R₀)) := ⟨Ω₀.ι ≫ L.blowupToBase ≫ f₁⟩
    have _ : IsSeparated (P₁ ↘ Spec (.of R₀)) := inferInstanceAs (IsSeparated f₁)
    have hhP₀_f₀ : hP₀ ≫ f₀ = Ω₀.ι ≫ L.blowupToBase ≫ f₁ := by
      dsimp only [hP₀]
      rw [Category.assoc, fromSpec_comp_toSpec f₀ A]
      exact hg₀_over
    have _ : (hP₀ ≫ g₁).IsOver (Spec (.of R₀)) :=
      ⟨by change (hP₀ ≫ g₁) ≫ f₁ = Ω₀.ι ≫ L.blowupToBase ≫ f₁; rw [Category.assoc, hg₁, hhP₀_f₀]⟩
    have _ : (Ω₀.ι ≫ L.blowupToBase).IsOver (Spec (.of R₀)) :=
      ⟨by change (Ω₀.ι ≫ L.blowupToBase) ≫ f₁ = Ω₀.ι ≫ L.blowupToBase ≫ f₁; rw [Category.assoc]⟩
    refine Scheme.Hom.ext_of_functionFieldMap_eq (Spec (.of R₀)) ?_
    rw [Scheme.Hom.functionFieldMap_comp, hhP₀_ff, IsIso.hom_inv_id_assoc,
      Scheme.Hom.functionFieldMap_comp]
  let e₁₂ : (g₁ ⁻¹ᵁ U₁₂).toScheme ≅ U₁₂.toScheme := asIso (g₁ ∣_ U₁₂)
  let W₀ : U₁₂.toScheme.Opens := (e₁₂.inv ≫ (g₁ ⁻¹ᵁ U₁₂).ι) ⁻¹ᵁ A.1
  let W : P₁.Opens := U₁₂.ι ''ᵁ W₀
  obtain ⟨hWne, hWle, hWmem, gW, _, hgW_germ⟩ :=
    exists_compatible_toSpec_on_open g₁ U₁₂ A
  obtain ⟨hW_disjL, hW_leΩ₀, _⟩ := hg₀_ext W gW hgW_germ
  let J₁ : P₁.IdealSheafData := vanishingIdeal U₁.compl
  have hJ₁_supp : (J₁.support : Set P₁) = (U₁ : Set P₁)ᶜ := by
    simp [J₁, coe_support_vanishingIdeal]
  have hsupp : ((L.comap L.blowupToBase).support : Set L.blowup) ∩ (Ω₀ : Set L.blowup) ⊆
      ((J₁.comap L.blowupToBase).support : Set L.blowup) := by
    rintro z ⟨hzL, hzΩ⟩
    rw [support_comap] at hzL ⊢
    change L.blowupToBase z ∈ (J₁.support : Set P₁)
    rw [hJ₁_supp]
    intro hzU₁
    let r : P₀ := hP₀ ⟨z, hzΩ⟩
    have hrA : r ∈ A.1 := by
      change r ∈ (A.1 : Set P₀)
      rw [← (isAffineOpen_val A).range_fromSpec]
      exact ⟨g₀ ⟨z, hzΩ⟩, rfl⟩
    have hg₁r : g₁ r = L.blowupToBase z := comp_apply_eq_comp hhP₀_g₁ ⟨z, hzΩ⟩
    have hrU₁ : r ∈ g₁ ⁻¹ᵁ U₁ := by
      change g₁ r ∈ U₁
      rw [hg₁r]
      exact hzU₁
    have hrU₁₂ : r ∈ g₁ ⁻¹ᵁ U₁₂ := by
      have hr_inf : r ∈ W₂ ⊓ g₁ ⁻¹ᵁ U₁ := ⟨hAW₂ hrA, hrU₁⟩
      rwa [hW₂] at hr_inf
    have hxW : L.blowupToBase z ∈ W := hg₁r ▸ hWmem r hrA hrU₁₂
    exact Set.disjoint_left.mp hW_disjL hxW hzL
  have _ : QuasiCompact L.blowupToBase := inferInstance
  have _ : QuasiCompact (L.blowupToBase ≫ f₁) := inferInstance
  have _ : CompactSpace L.blowup := by
    have hc := QuasiCompact.isCompact_preimage (f := L.blowupToBase ≫ f₁) Set.univ isOpen_univ
      isCompact_univ
    rw [Set.preimage_univ] at hc
    exact ⟨hc⟩
  have _ : IsLocallyNoetherian L.blowup :=
    LocallyOfFiniteType.isLocallyNoetherian L.blowupToBase
  have _ : IsNoetherian L.blowup := ⟨⟩
  have _ : NoetherianSpace L.blowup := inferInstance
  have _ : CompactSpace Ω₀.toScheme := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  obtain ⟨N, heq, hCart, hopen⟩ := exists_pow_sup_openImmersion L J₁ Ω₀ hsupp
  let K : P₁.IdealSheafData := L ⊔ J₁ ^ N
  have hKne : K ≠ ⊥ := fun hbot ↦ hLne (le_bot_iff.mp (le_sup_left.trans hbot.le))
  have hKdisj : Disjoint (U₁ : Set P₁) (K.support : Set P₁) := by
    refine Set.disjoint_left.mpr fun x hxU hxK ↦ ?_
    rw [support_sup] at hxK
    have hxJ : x ∈ ((J₁ ^ N).support : Set P₁) := hxK.2
    cases N with
    | zero =>
      rw [pow_zero, one_eq_top, support_top] at hxJ
      exact hxJ
    | succ n =>
      rw [support_pow J₁ (n + 1) (Nat.succ_ne_zero n), hJ₁_supp] at hxJ
      exact hxJ hxU
  let ι : Ω₀.toScheme ⟶ K.blowup := K.blowupLift (Ω₀.ι ≫ L.blowupToBase) hCart
  have _ : IsOpenImmersion ι := hopen
  let Ω : K.blowup.Opens := ι.opensRange
  have hΩne : Nonempty Ω := by
    obtain ⟨w⟩ := hΩ₀ne
    exact ⟨⟨ι w, ⟨w, rfl⟩⟩⟩
  let hA : Ω.toScheme ⟶ A.1.toScheme :=
    ι.isoOpensRange.inv ≫ g₀ ≫ (isAffineOpen_val A).isoSpec.inv
  have hhA_prop : IsProper hA := inferInstance
  have hhA_g₁ : hA ≫ A.1.ι ≫ g₁ = Ω.ι ≫ K.blowupToBase := by
    dsimp only [hA]
    rw [Category.assoc, Category.assoc, IsAffineOpen.isoSpec_inv_ι_assoc, ← Category.assoc g₀,
      hhP₀_g₁, ← K.blowupLift_blowupToBase (Ω₀.ι ≫ L.blowupToBase) hCart, ← Category.assoc]
    congr 1
    rw [Iso.inv_comp_eq, Scheme.Hom.isoOpensRange_hom_ι]
  have hcover_W : ∀ z : K.blowup, ∀ y : P₀, y ∈ A.1 → y ∈ g₁ ⁻¹ᵁ U₁₂ →
      K.blowupToBase z = g₁ y → z ∈ Ω := by
    intro z y hyA hyU₁₂ hzy
    have hxW : K.blowupToBase z ∈ W := hzy ▸ hWmem y hyA hyU₁₂
    have _ : IsIso (L.blowupToBase ∣_ W) :=
      L.isIso_blowupToBase_restrict_of_disjoint_support hW_disjL
    have hW_disjK : Disjoint (W : Set P₁) (K.support : Set P₁) :=
      hKdisj.mono_left (hWle.trans hU₁₂)
    have _ : IsIso (K.blowupToBase ∣_ W) :=
      K.isIso_blowupToBase_restrict_of_disjoint_support hW_disjK
    obtain ⟨wL, hwL⟩ := (L.blowupToBase ∣_ W).surjective ⟨K.blowupToBase z, hxW⟩
    have hwL_base : L.blowupToBase wL.1 = K.blowupToBase z := by
      have hpt := comp_apply_eq_comp (morphismRestrict_ι L.blowupToBase W) wL
      rw [hwL] at hpt
      exact hpt.symm
    have hwL_Ω₀ : wL.1 ∈ Ω₀ := hW_leΩ₀ wL.2
    let z' : K.blowup := ι ⟨wL.1, hwL_Ω₀⟩
    have hz'_base : K.blowupToBase z' = K.blowupToBase z :=
      (comp_apply_eq_comp (K.blowupLift_blowupToBase (Ω₀.ι ≫ L.blowupToBase) hCart)
        ⟨wL.1, hwL_Ω₀⟩).trans hwL_base
    have hz'_W : z' ∈ K.blowupToBase ⁻¹ᵁ W := by
      change K.blowupToBase z' ∈ W
      rw [hz'_base]
      exact hxW
    have h_eq_pre : (⟨z', hz'_W⟩ : (K.blowupToBase ⁻¹ᵁ W).toScheme) = ⟨z, hxW⟩ := by
      have hinj := (K.blowupToBase ∣_ W).isOpenEmbedding.injective
      apply hinj
      apply Subtype.ext
      have h1 := comp_apply_eq_comp (morphismRestrict_ι K.blowupToBase W) ⟨z', hz'_W⟩
      have h2 := comp_apply_eq_comp (morphismRestrict_ι K.blowupToBase W) ⟨z, hxW⟩
      exact h1.trans (hz'_base.trans h2.symm)
    have hzz' : z = z' := (congrArg Subtype.val h_eq_pre).symm
    rw [hzz']
    exact ⟨⟨wL.1, hwL_Ω₀⟩, rfl⟩
  exact ⟨K, hKne, hKdisj, inferInstance, Ω, hA, hΩne, hhA_prop, hhA_g₁, hcover_W⟩

/-- **Open-subscheme blowup domination (Deligne's Nagata Step, Piece B-open)**:
Given proper integral `Spec R₀`-schemes `P₁, P₀` (`R₀` Noetherian), a proper dominant
`Spec R₀`-morphism `g₁ : P₀ ⟶ P₁` restricting to an isomorphism over a nonempty open `U₁₂ ≤ U₁`,
and an open `W₂ ⊆ P₀` satisfying `W₂ ⊓ g₁⁻¹(U₁) = g₁⁻¹(U₁₂)`, there exist a `U₁`-admissible
ideal sheaf `K` on `P₁`, an open `Ω₁ ⊆ Bl_K(P₁)` containing `q⁻¹(U₁₂)`, and a proper morphism
`h₁ : Ω₁ ⟶ W₂` such that `h₁ ≫ W₂.ι ≫ g₁ = Ω₁.ι ≫ q`. -/
theorem exists_blowup_domination_open {R₀ : Type u} [CommRing R₀] [IsNoetherianRing R₀]
    {P₁ P₀ : Scheme.{u}} [IsIntegral P₁] [IsIntegral P₀]
    (f₁ : P₁ ⟶ Spec (.of R₀)) [IsProper f₁]
    (f₀ : P₀ ⟶ Spec (.of R₀)) [IsProper f₀]
    (g₁ : P₀ ⟶ P₁) [IsProper g₁] [IsDominant g₁] (hg₁ : g₁ ≫ f₁ = f₀)
    (U₁₂ U₁ : P₁.Opens) (hU₁₂ : U₁₂ ≤ U₁) [Nonempty U₁₂] [IsIso (g₁ ∣_ U₁₂)]
    (W₂ : P₀.Opens) (hW₂ : W₂ ⊓ g₁ ⁻¹ᵁ U₁ = g₁ ⁻¹ᵁ U₁₂) :
    ∃ (K : P₁.IdealSheafData),
      K ≠ ⊥ ∧
      Disjoint (U₁ : Set P₁) (K.support : Set P₁) ∧
      IsProper K.blowupToBase ∧
      IsIntegral K.blowup ∧
      ∃ (Ω₁ : K.blowup.Opens) (h₁ : Ω₁.toScheme ⟶ W₂.toScheme),
        Nonempty Ω₁ ∧
        K.blowupToBase ⁻¹ᵁ U₁₂ ≤ Ω₁ ∧
        IsProper h₁ ∧
        h₁ ≫ W₂.ι ≫ g₁ = Ω₁.ι ≫ K.blowupToBase := by
  classical
  have _ : IsLocallyNoetherian (Spec (.of R₀)) := inferInstance
  have _ : IsLocallyNoetherian P₁ := LocallyOfFiniteType.isLocallyNoetherian f₁
  have _ : IsLocallyNoetherian P₀ := LocallyOfFiniteType.isLocallyNoetherian f₀
  have _ : CompactSpace P₀ := by
    have hc := QuasiCompact.isCompact_preimage (f := f₀) Set.univ isOpen_univ isCompact_univ
    rw [Set.preimage_univ] at hc
    exact ⟨hc⟩
  have _ : IsNoetherian P₀ := ⟨⟩
  have _ : NoetherianSpace P₀ := inferInstance
  -- Step 1: Cover `W₂` by finitely many nonempty affine opens `A ∈ s`.
  let Idx := { A : P₀.affineOpens // Nonempty A.1 ∧ A.1 ≤ W₂ }
  have hcovW₂ : (W₂ : Set P₀) ⊆ ⋃ i : Idx, (i.1.1 : Set P₀) := by
    intro y hy
    obtain ⟨U, hU, hyU, hUW₂⟩ := exists_isAffineOpen_mem_and_subset hy
    exact Set.mem_iUnion.mpr ⟨⟨⟨U, hU⟩, ⟨⟨y, hyU⟩⟩, hUW₂⟩, hyU⟩
  obtain ⟨s, hs⟩ := (NoetherianSpace.isCompact (W₂ : Set P₀)).elim_finite_subcover
    (fun i : Idx ↦ (i.1.1 : Set P₀)) (fun i ↦ i.1.1.isOpen) hcovW₂
  -- Step 2: Apply single-chart domination to each `i : Idx`.
  have hsingle : ∀ i : Idx,
      ∃ (K : P₁.IdealSheafData),
        K ≠ ⊥ ∧
        Disjoint (U₁ : Set P₁) (K.support : Set P₁) ∧
        IsProper K.blowupToBase ∧
        ∃ (Ω : K.blowup.Opens) (hA : Ω.toScheme ⟶ i.1.1.toScheme),
          Nonempty Ω ∧
          IsProper hA ∧
          hA ≫ i.1.1.ι ≫ g₁ = Ω.ι ≫ K.blowupToBase ∧
          (∀ z : K.blowup, ∀ y : P₀, y ∈ i.1.1 → y ∈ g₁ ⁻¹ᵁ U₁₂ →
            K.blowupToBase z = g₁ y → z ∈ Ω) := fun i ↦
    have _ : Nonempty i.1.1 := i.2.1
    exists_single_chart_domination f₁ f₀ g₁ hg₁ U₁₂ U₁ hU₁₂ W₂ hW₂ i.1 i.2.2
  choose Ki hKi_ne hKi_disj hKi_prop Ωi hAi hΩi_ne hAi_prop hAi_g₁ hAi_cov using hsingle
  -- Step 3: Common admissible blowup `K` dominating all `Ki` for `i ∈ s`.
  obtain ⟨K, hKne, hKdisj, _, hKdom⟩ :=
    exists_common_admissible_blowup s U₁ Ki (fun i _ ↦ hKi_ne i) (fun i _ ↦ hKi_disj i)
  have _ : IsIntegral K.blowup := isIntegral_blowup hKne
  have _ : IsDominant K.blowupToBase := isDominant_blowupToBase hKne
  have _ : IsProper K.blowupToBase := inferInstance
  choose pi hpi_prop hpi_base using fun i : s ↦ hKdom i.1 i.2
  -- Step 4: Pull back open charts `Ω'_i := pi⁻¹(Ωi)` and glue `h''_i : Ω'_i ⟶ W₂`.
  let Ω' : s → K.blowup.Opens := fun i ↦ pi i ⁻¹ᵁ Ωi i.1
  let Ω₁ : K.blowup.Opens := ⨆ i : s, Ω' i
  let h' : ∀ i : s, (Ω' i).toScheme ⟶ i.1.1.1.toScheme :=
    fun i ↦ (pi i ∣_ Ωi i.1) ≫ hAi i.1
  have hh'_prop : ∀ i : s, IsProper (h' i) := fun i ↦ by
    have _ : IsProper (pi i) := hpi_prop i
    have _ : IsProper (hAi i.1) := hAi_prop i.1
    dsimp only [h']
    infer_instance
  have hh'_g₁ : ∀ i : s, h' i ≫ i.1.1.1.ι ≫ g₁ = (Ω' i).ι ≫ K.blowupToBase := fun i ↦ by
    dsimp only [h']
    rw [Category.assoc, hAi_g₁ i.1, morphismRestrict_ι_assoc, hpi_base i]
  let h'' : ∀ i : s, (Ω' i).toScheme ⟶ W₂.toScheme :=
    fun i ↦ h' i ≫ P₀.homOfLE i.1.2.2
  have hh''_g₁ : ∀ i : s, h'' i ≫ W₂.ι ≫ g₁ = (Ω' i).ι ≫ K.blowupToBase := fun i ↦ by
    dsimp only [h'']
    rw [Category.assoc, Scheme.homOfLE_ι_assoc, hh'_g₁ i]
  let Vcov : s → Ω₁.toScheme.Opens := fun i ↦ Ω₁.ι ⁻¹ᵁ Ω' i
  have hVcov_top : IsOpenCover Vcov := IsOpenCover.mk <| by
    rw [eq_top_iff]
    intro x _
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.2
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  let hVcov_iso : ∀ i : s, (Vcov i).toScheme ≅ (Ω' i).toScheme := fun i ↦
    IsOpenImmersion.isoOfRangeEq ((Vcov i).ι ≫ Ω₁.ι) (Ω' i).ι (by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
        Scheme.Opens.range_ι]
      change (Ω₁.ι '' (Ω₁.ι ⁻¹' (Ω' i : Set K.blowup))) = (Ω' i : Set K.blowup)
      rw [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
      exact Set.inter_eq_left.mpr (le_iSup Ω' i))
  have hVcov_iso_ι : ∀ i : s, (hVcov_iso i).hom ≫ (Ω' i).ι = (Vcov i).ι ≫ Ω₁.ι := fun i ↦
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let 𝒰 := Ω₁.toScheme.openCoverOfIsOpenCover Vcov hVcov_top
  let fglue : ∀ i : s, (𝒰.X i) ⟶ W₂.toScheme := fun i ↦ (hVcov_iso i).hom ≫ h'' i
  have hcompat : ∀ i j : s,
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ fglue i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ fglue j := by
    intro i j
    change pullback.fst (Vcov i).ι (Vcov j).ι ≫ (hVcov_iso i).hom ≫ h'' i =
      pullback.snd (Vcov i).ι (Vcov j).ι ≫ (hVcov_iso j).hom ≫ h'' j
    let T := pullback (Vcov i).ι (Vcov j).ι
    let pL : T ⟶ (Vcov i).toScheme := pullback.fst (Vcov i).ι (Vcov j).ι
    let pR : T ⟶ (Vcov j).toScheme := pullback.snd (Vcov i).ι (Vcov j).ι
    have _ : IsOpenImmersion pL := MorphismProperty.pullback_fst (Vcov i).ι (Vcov j).ι inferInstance
    have hopenT : IsOpenImmersion (pL ≫ (Vcov i).ι ≫ Ω₁.ι) := inferInstance
    by_cases hTne : Nonempty T
    · have _ : IsIntegral T := isIntegral_of_isOpenImmersion (pL ≫ (Vcov i).ι ≫ Ω₁.ι)
      have hdomT : IsDominant (pL ≫ (Vcov i).ι ≫ Ω₁.ι ≫ K.blowupToBase) := by
        have _ : IsDominant (pL ≫ (Vcov i).ι ≫ Ω₁.ι) :=
          isDominant_of_isOpenImmersion_of_nonempty _
        have hdom1 : IsDominant ((pL ≫ (Vcov i).ι ≫ Ω₁.ι) ≫ K.blowupToBase) := inferInstance
        rw [Category.assoc, Category.assoc] at hdom1
        exact hdom1
      have hLR_V : pL ≫ (Vcov i).ι = pR ≫ (Vcov j).ι :=
        pullback.condition (f := (Vcov i).ι) (g := (Vcov j).ι)
      have hL_g₁ : (pL ≫ ((hVcov_iso i).hom ≫ h'' i) ≫ W₂.ι) ≫ g₁ =
          pL ≫ (Vcov i).ι ≫ Ω₁.ι ≫ K.blowupToBase := by
        calc (pL ≫ ((hVcov_iso i).hom ≫ h'' i) ≫ W₂.ι) ≫ g₁
            = pL ≫ (hVcov_iso i).hom ≫ h'' i ≫ W₂.ι ≫ g₁ := by simp only [Category.assoc]
          _ = pL ≫ ((hVcov_iso i).hom ≫ (Ω' i).ι) ≫ K.blowupToBase := by
              rw [hh''_g₁ i, ← Category.assoc (hVcov_iso i).hom]
          _ = pL ≫ (Vcov i).ι ≫ Ω₁.ι ≫ K.blowupToBase := by
              rw [hVcov_iso_ι i, Category.assoc]
      have hR_g₁ : (pR ≫ ((hVcov_iso j).hom ≫ h'' j) ≫ W₂.ι) ≫ g₁ =
          pL ≫ (Vcov i).ι ≫ Ω₁.ι ≫ K.blowupToBase := by
        calc (pR ≫ ((hVcov_iso j).hom ≫ h'' j) ≫ W₂.ι) ≫ g₁
            = pR ≫ (hVcov_iso j).hom ≫ h'' j ≫ W₂.ι ≫ g₁ := by simp only [Category.assoc]
          _ = pR ≫ ((hVcov_iso j).hom ≫ (Ω' j).ι) ≫ K.blowupToBase := by
              rw [hh''_g₁ j, ← Category.assoc (hVcov_iso j).hom]
          _ = (pR ≫ (Vcov j).ι) ≫ Ω₁.ι ≫ K.blowupToBase := by
              rw [hVcov_iso_ι j]; simp only [Category.assoc]
          _ = pL ≫ (Vcov i).ι ≫ Ω₁.ι ≫ K.blowupToBase := by
              rw [← hLR_V, Category.assoc]
      have hdom_of_g₁ : ∀ q : T ⟶ P₀,
          q ≫ g₁ = pL ≫ (Vcov i).ι ≫ Ω₁.ι ≫ K.blowupToBase → IsDominant q := fun q hq ↦ by
        have hdom_comp : IsDominant (q ≫ g₁) := hq.symm ▸ hdomT
        have hgp : g₁ (q (genericPoint T)) = genericPoint P₁ := by
          have h := Scheme.Hom.genericPoint_eq_of_isDominant (q ≫ g₁)
          rw [Scheme.Hom.comp_apply] at h
          exact h
        have _ : Nonempty (g₁ ⁻¹ᵁ U₁₂) := Scheme.Hom.nonempty_preimage_of_isDominant g₁ U₁₂
        have hmemU : q (genericPoint T) ∈ g₁ ⁻¹ᵁ U₁₂ := by
          change g₁ (q (genericPoint T)) ∈ U₁₂
          rw [hgp]
          exact genericPoint_mem_of_nonempty U₁₂
        have hmemG : genericPoint P₀ ∈ g₁ ⁻¹ᵁ U₁₂ := genericPoint_mem_of_nonempty (g₁ ⁻¹ᵁ U₁₂)
        have heq_gp : q (genericPoint T) = genericPoint P₀ := by
          have h1 : (g₁ ∣_ U₁₂) ⟨_, hmemU⟩ = (g₁ ∣_ U₁₂) ⟨genericPoint P₀, hmemG⟩ := by
            apply Subtype.ext
            have ha := comp_apply_eq_comp (morphismRestrict_ι g₁ U₁₂) ⟨_, hmemU⟩
            have hb := comp_apply_eq_comp (morphismRestrict_ι g₁ U₁₂) ⟨genericPoint P₀, hmemG⟩
            exact ha.trans (hgp.trans (g₁.genericPoint_eq_of_isDominant.symm.trans hb.symm))
          have hinj := (g₁ ∣_ U₁₂).isOpenEmbedding.injective
          exact congrArg Subtype.val (hinj h1)
        exact isDominant_iff_genericPoint_eq.mpr heq_gp
      have hL' : (pL ≫ (hVcov_iso i).hom ≫ h'' i ≫ W₂.ι) ≫ g₁ =
          pL ≫ (Vcov i).ι ≫ Ω₁.ι ≫ K.blowupToBase := by
        simpa only [Category.assoc] using hL_g₁
      have hR' : (pR ≫ (hVcov_iso j).hom ≫ h'' j ≫ W₂.ι) ≫ g₁ =
          pL ≫ (Vcov i).ι ≫ Ω₁.ι ≫ K.blowupToBase := by
        simpa only [Category.assoc] using hR_g₁
      have _ : IsDominant (pL ≫ (hVcov_iso i).hom ≫ h'' i ≫ W₂.ι) := hdom_of_g₁ _ hL'
      have _ : IsDominant (pR ≫ (hVcov_iso j).hom ≫ h'' j ≫ W₂.ι) := hdom_of_g₁ _ hR'
      apply (cancel_mono W₂.ι).mp
      change (pL ≫ (hVcov_iso i).hom ≫ h'' i) ≫ W₂.ι = (pR ≫ (hVcov_iso j).hom ≫ h'' j) ≫ W₂.ι
      simp only [Category.assoc]
      refine eq_of_comp_eq_of_isIso_restrict f₀ g₁ U₁₂ (hL'.trans hR'.symm) ?_
      rw [← hg₁, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ f₁) (hL'.trans hR'.symm)
    · have _ : IsEmpty T := not_nonempty_iff.mp hTne
      exact isInitialOfIsEmpty.hom_ext _ _
  let h₁ : Ω₁.toScheme ⟶ W₂.toScheme := 𝒰.glueMorphisms fglue hcompat
  have hh₁_res : ∀ i : s, (Vcov i).ι ≫ h₁ = (hVcov_iso i).hom ≫ h'' i := fun i ↦
    𝒰.ι_glueMorphisms fglue hcompat i
  have hh₁_g₁ : h₁ ≫ W₂.ι ≫ g₁ = Ω₁.ι ≫ K.blowupToBase := by
    refine 𝒰.hom_ext _ _ fun i ↦ ?_
    change (Vcov i).ι ≫ h₁ ≫ W₂.ι ≫ g₁ = (Vcov i).ι ≫ Ω₁.ι ≫ K.blowupToBase
    rw [← Category.assoc, hh₁_res i, Category.assoc, hh''_g₁ i,
      ← Category.assoc (hVcov_iso i).hom, hVcov_iso_ι i, Category.assoc]
  -- Step 5: Verify `K.blowupToBase ⁻¹ᵁ U₁₂ ≤ Ω₁` (and hence `Nonempty Ω₁`).
  have hU₁₂_le : K.blowupToBase ⁻¹ᵁ U₁₂ ≤ Ω₁ := by
    intro z hz
    obtain ⟨⟨y, hyU₁₂⟩, hy⟩ := (g₁ ∣_ U₁₂).surjective ⟨K.blowupToBase z, hz⟩
    have hy_g₁ : g₁ y = K.blowupToBase z := by
      have hpt := comp_apply_eq_comp (morphismRestrict_ι g₁ U₁₂) ⟨y, hyU₁₂⟩
      rw [hy] at hpt
      exact hpt.symm
    have hyW₂ : y ∈ W₂ := by
      have h : y ∈ W₂ ⊓ g₁ ⁻¹ᵁ U₁ := hW₂.symm ▸ hyU₁₂
      exact h.1
    obtain ⟨i, his, hyA⟩ := Set.mem_iUnion₂.mp (hs hyW₂)
    refine Opens.mem_iSup.mpr ⟨⟨i, his⟩, ?_⟩
    change pi ⟨i, his⟩ z ∈ Ωi i
    refine hAi_cov i (pi ⟨i, his⟩ z) y hyA hyU₁₂ ?_
    exact (comp_apply_eq (hpi_base ⟨i, his⟩) z).trans hy_g₁.symm
  have hΩ₁_ne : Nonempty Ω₁ := by
    obtain ⟨⟨z, hz⟩⟩ := Scheme.Hom.nonempty_preimage_of_isDominant K.blowupToBase U₁₂
    exact ⟨⟨z, hU₁₂_le hz⟩⟩
  -- Step 6: Prove `IsProper h₁` Zariski-locally on the cover `{W₂⁻¹(A_i) | i ∈ s}` of `W₂`.
  have hh₁_sep : IsSeparated h₁ := by
    have _ : IsSeparated (h₁ ≫ W₂.ι ≫ g₁) := by
      rw [hh₁_g₁]
      infer_instance
    exact IsSeparated.of_comp h₁ (W₂.ι ≫ g₁)
  have hh₁_prop : IsProper h₁ := by
    let Wcov : s → W₂.toScheme.Opens := fun i ↦ W₂.ι ⁻¹ᵁ i.1.1.1
    have hWcov_top : ⨆ i : s, Wcov i = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨i, his, hyA⟩ := Set.mem_iUnion₂.mp (hs y.2)
      exact Opens.mem_iSup.mpr ⟨⟨i, his⟩, hyA⟩
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsProper) Wcov hWcov_top fun i ↦ ?_
    have hle_pre : Vcov i ≤ h₁ ⁻¹ᵁ Wcov i := by
      intro z hz
      change W₂.ι (h₁ z) ∈ i.1.1.1
      have hmor : (Vcov i).ι ≫ h₁ ≫ W₂.ι = (hVcov_iso i).hom ≫ h' i ≫ i.1.1.1.ι := by
        rw [← Category.assoc, hh₁_res i, Category.assoc]
        dsimp only [h'']
        rw [Category.assoc, Scheme.homOfLE_ι]
      have h3 : W₂.ι (h₁ z) = i.1.1.1.ι (h' i ((hVcov_iso i).hom ⟨z, hz⟩)) := by
        have hpt := comp_apply_eq_comp hmor ⟨z, hz⟩
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hpt
        exact hpt
      rw [h3]
      exact (h' i ((hVcov_iso i).hom ⟨z, hz⟩)).2
    let α : (Vcov i).toScheme ⟶ (h₁ ⁻¹ᵁ Wcov i).toScheme := Ω₁.toScheme.homOfLE hle_pre
    have _ : IsOpenImmersion α := inferInstance
    let eA : (Wcov i).toScheme ≅ i.1.1.1.toScheme :=
      IsOpenImmersion.isoOfRangeEq ((Wcov i).ι ≫ W₂.ι) i.1.1.1.ι (by
        rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
          Scheme.Opens.range_ι]
        change (W₂.ι '' (W₂.ι ⁻¹' (i.1.1.1 : Set P₀))) = (i.1.1.1 : Set P₀)
        rw [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
        exact Set.inter_eq_left.mpr i.1.2.2)
    have heA : eA.hom ≫ i.1.1.1.ι = (Wcov i).ι ≫ W₂.ι :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    have hcomp_eq : α ≫ (h₁ ∣_ Wcov i) ≫ eA.hom = (hVcov_iso i).hom ≫ h' i := by
      apply (cancel_mono i.1.1.1.ι).mp
      rw [Category.assoc, Category.assoc, heA, morphismRestrict_ι_assoc, ← Category.assoc α,
        Scheme.homOfLE_ι, ← Category.assoc, hh₁_res i, Category.assoc]
      dsimp only [h'']
      rw [Category.assoc, Scheme.homOfLE_ι, Category.assoc]
      dsimp only [h']
      simp only [Category.assoc]
    have hα_comp_prop : IsProper (α ≫ (h₁ ∣_ Wcov i)) := by
      have _ : IsProper (h' i) := hh'_prop i
      have h1 : α ≫ (h₁ ∣_ Wcov i) = ((hVcov_iso i).hom ≫ h' i) ≫ eA.inv := by
        rw [← hcomp_eq, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [h1]
      infer_instance
    have _ : IsSeparated (h₁ ∣_ Wcov i) := inferInstance
    have _ : IsProper α := IsProper.of_comp α (h₁ ∣_ Wcov i)
    -- `Vcov i` is nonempty because `A_i ∩ g₁⁻¹(U₁₂)` is nonempty!
    have hVcov_ne : Nonempty (Vcov i) := by
      have _ : Nonempty i.1.1.1 := i.1.2.1
      have _ : Nonempty (g₁ ⁻¹ᵁ U₁₂) := Scheme.Hom.nonempty_preimage_of_isDominant g₁ U₁₂
      have hyA : genericPoint P₀ ∈ i.1.1.1 := genericPoint_mem_of_nonempty i.1.1.1
      have hyU : genericPoint P₀ ∈ g₁ ⁻¹ᵁ U₁₂ := genericPoint_mem_of_nonempty (g₁ ⁻¹ᵁ U₁₂)
      have hgpU : K.blowupToBase (genericPoint K.blowup) ∈ U₁₂ := by
        rw [K.blowupToBase.genericPoint_eq_of_isDominant]
        exact genericPoint_mem_of_nonempty U₁₂
      have hgp_eq : K.blowupToBase (genericPoint K.blowup) = g₁ (genericPoint P₀) := by
        rw [K.blowupToBase.genericPoint_eq_of_isDominant, g₁.genericPoint_eq_of_isDominant]
      have hgp_Ω' : genericPoint K.blowup ∈ Ω' i := by
        change pi i (genericPoint K.blowup) ∈ Ωi i.1
        refine hAi_cov i.1 (pi i (genericPoint K.blowup)) (genericPoint P₀) hyA hyU ?_
        have hpt := congrArg (fun m ↦ m (genericPoint K.blowup)) (hpi_base i)
        simpa only [Scheme.Hom.comp_apply] using hpt.trans hgp_eq
      exact ⟨⟨⟨genericPoint K.blowup, Opens.mem_iSup.mpr ⟨i, hgp_Ω'⟩⟩, hgp_Ω'⟩⟩
    have _ : Nonempty (h₁ ⁻¹ᵁ Wcov i) := ⟨α (Classical.arbitrary (Vcov i))⟩
    have _ : IsIntegral Ω₁.toScheme := isIntegral_of_isOpenImmersion Ω₁.ι
    have _ : IsIntegral (h₁ ⁻¹ᵁ Wcov i).toScheme :=
      isIntegral_of_isOpenImmersion (h₁ ⁻¹ᵁ Wcov i).ι
    have hα_surj : Surjective α := by
      rw [surjective_iff]
      have hcl : IsClosed (Set.range α) := α.isClosedMap.isClosed_range
      have hop : IsOpen (Set.range α) := α.isOpenEmbedding.isOpen_range
      have hne : (Set.range α).Nonempty := ⟨α (Classical.arbitrary (Vcov i)), ⟨_, rfl⟩⟩
      have huniv : Set.range α = Set.univ :=
        IsClopen.eq_univ ⟨hcl, hop⟩ hne
      exact Set.range_eq_univ.mp huniv
    have _ : IsIso α := (isIso_iff_isOpenImmersion_and_surjective α).mpr ⟨inferInstance, hα_surj⟩
    have hres_eq : (h₁ ∣_ Wcov i) = inv α ≫ (α ≫ (h₁ ∣_ Wcov i)) := by
      rw [IsIso.inv_hom_id_assoc]
    rw [hres_eq]
    infer_instance
  exact ⟨K, hKne, hKdisj, inferInstance, inferInstance, Ω₁, h₁, hΩ₁_ne, hU₁₂_le, hh₁_prop,
    hh₁_g₁⟩

end OpenSubschemeDomination

end AlgebraicGeometry

end

