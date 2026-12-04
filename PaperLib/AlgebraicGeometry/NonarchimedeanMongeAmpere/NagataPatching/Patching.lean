/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Compactification.Basic

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.BlowupOpenImmersion
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.NagataPatching.BlowupGluing
import PaperLib.AlgebraicGeometry.Scheme.Compactification.NagataSeparation
import TauCeti.AlgebraicGeometry.Blowup.Extension
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Compactification.DenseReplacement.Basic
import TauCeti.AlgebraicGeometry.Compactification.ProjectiveClosure
import TauCeti.AlgebraicGeometry.Gluing.Pushout

/-!
# Nagata Compactification over Noetherian Affine Bases

This module proves Nagata's compactification theorem (Stacks 0F41) for separated morphisms
locally of finite type `f : X ⟶ S` from an integral compact scheme `X` to a locally Noetherian
affine scheme `S`:

* `exists_denseCompactification_of_sup_eq_top`: given two nonempty opens `V₁, V₂` covering `X`
  with dense compactifications `C₁` of `V₁.ι ≫ f` and `C₂` of `V₂.ι ≫ f`, constructs a dense
  compactification of `f` using the blowup-gluing machinery from `NagataPatching.BlowupGluing`.
* `exists_denseCompactification_of_isIntegral_of_isNoetherian`: by finite affine-cover induction
  from `TauCeti.nonempty_denseCompactification_of_isAffine`, constructs a dense compactification
  of `f`.

## Main declarations

- `AlgebraicGeometry.NonarchimedeanMongeAmpere.exists_denseCompactification_of_sup_eq_top`:
  two-open patching of dense compactifications.
- `exists_denseCompactification_of_isIntegral_of_isNoetherian` (in
  `AlgebraicGeometry.NonarchimedeanMongeAmpere`): Nagata compactification for integral compact
  separated locally-of-finite-type schemes over locally Noetherian affine bases.

## References

* The Stacks Project, Section 38.33, *Nagata compactification*, Tag 0F41.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry TauCeti
open PaperLib.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.NonarchimedeanMongeAmpere

/-! ### Two-open patching of dense compactifications -/

section TwoOpenPatching

/-- **Two-open Nagata patching**: if `f : X ⟶ S` is a separated morphism locally of finite type
from an integral compact scheme `X` to a locally Noetherian affine scheme `S`, and `V₁, V₂` are
nonempty opens covering `X` whose restrictions admit dense compactifications, then `f` admits a
dense compactification. -/
theorem exists_denseCompactification_of_sup_eq_top {X S : Scheme.{u}} [IsIntegral X]
    [CompactSpace X] [IsAffine S] [IsLocallyNoetherian S] (f : X ⟶ S) [IsSeparated f]
    [LocallyOfFiniteType f] (V₁ V₂ : X.Opens) (hV₁ : (V₁ : Set X).Nonempty)
    (hV₂ : (V₂ : Set X).Nonempty) (hcov : V₁ ⊔ V₂ = ⊤)
    (C₁ : DenseCompactification (V₁.ι ≫ f)) (C₂ : DenseCompactification (V₂.ι ≫ f)) :
    Nonempty (DenseCompactification f) := by
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have _ : IsNoetherian X := ⟨⟩
  have _ : NoetherianSpace X := inferInstance
  let V₁₂ : X.Opens := V₁ ⊓ V₂
  have hV₁₂_ne : (V₁₂ : Set X).Nonempty := by
    obtain ⟨x, -, hx1, hx2⟩ := PreirreducibleSpace.isPreirreducible_univ (X := X) V₁ V₂
      V₁.isOpen V₂.isOpen (by simpa using hV₁) (by simpa using hV₂)
    exact ⟨x, hx1, hx2⟩
  have _ : IsIntegral V₁.toScheme := isIntegral_opens_of_nonempty V₁ hV₁
  have _ : IsIntegral V₂.toScheme := isIntegral_opens_of_nonempty V₂ hV₂
  let X₁ := C₁.obj.Xbar
  let X₂ := C₂.obj.Xbar
  let U₁ : X₁.Opens := C₁.obj.j.opensRange
  let U₂ : X₂.Opens := C₂.obj.j.opensRange
  have hU₁_ne : (U₁ : Set X₁).Nonempty := by
    obtain ⟨x, hx⟩ := hV₁; exact ⟨C₁.obj.j ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩
  have hU₂_ne : (U₂ : Set X₂).Nonempty := by
    obtain ⟨x, hx⟩ := hV₂; exact ⟨C₂.obj.j ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩
  have _ : IsIntegral X₁ := isIntegral_of_isSchemeTheoreticallyDominant C₁.obj.j
  have _ : IsIntegral X₂ := isIntegral_of_isSchemeTheoreticallyDominant C₂.obj.j
  have _ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian C₁.obj.p
  have _ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian C₂.obj.p
  have _ : CompactSpace X₁ := compactSpace_of_quasiCompact C₁.obj.p
  have _ : CompactSpace X₂ := compactSpace_of_quasiCompact C₂.obj.p
  have _ : X₁.IsSeparated := isSeparated_of_isSeparated_hom C₁.obj.p
  have _ : X₂.IsSeparated := isSeparated_of_isSeparated_hom C₂.obj.p
  -- Step 1: Obtain separated refinement `Y'` with open cover `Y₁' ⊔ Y₂' = ⊤`.
  have _ : Nonempty V₁ := hV₁.to_subtype
  have _ : Nonempty V₂ := hV₂.to_subtype
  obtain ⟨Y', _, _, _, pY', _, jY', _, _, _, q₁', q₂', _, _, _, _,
    _, hq₁'_p, hq₂'_p, hjY'_q₁, hjY'_q₂, _, _, _, _,
    Y₁', Y₂', hY'cov, hq₁'_le, hq₂'_le, hY₂'_inf, hY₁'_inf,
    hopen1, hopen2⟩ :=
    exists_separated_common_domination f V₁ V₂ C₁ C₂
  have _ : Y'.IsSeparated := isSeparated_of_isSeparated_hom pY'
  have hjY'_ne : (jY'.opensRange : Set Y').Nonempty := by
    obtain ⟨x, hx⟩ := hV₁₂_ne; exact ⟨jY' ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩
  have hY₂'_ne : (Y₂' : Set Y').Nonempty :=
    hjY'_ne.mono (by rw [← hY₂'_inf]; exact inf_le_left)
  have hY₁'_ne : (Y₁' : Set Y').Nonempty :=
    hjY'_ne.mono (by rw [← hY₁'_inf]; exact inf_le_left)
  -- Step 2: Blow up `X₁` along `I₁` (disjoint from `U₁`) so `Y₂' ⟶ X₁` becomes an open immersion.
  have _ : IsIntegral Y₂'.toScheme := isIntegral_opens_of_nonempty Y₂' hY₂'_ne
  have _ : CompactSpace Y₂'.toScheme := compactSpace_opens_of_isLocallyNoetherian Y₂'
  have _ : Y₂'.toScheme.IsSeparated := isSeparated_of_isSeparated_hom (Y₂'.ι ≫ pY')
  have hpre1_ne : (((Y₂'.ι ≫ q₁') ⁻¹ᵁ U₁ : Y₂'.toScheme.Opens) : Set Y₂'.toScheme).Nonempty := by
    obtain ⟨v, hv⟩ := hV₁₂_ne
    let v₀ : V₁₂.toScheme := ⟨v, hv⟩
    have hmem : jY' v₀ ∈ Y₂' ⊓ q₁' ⁻¹ᵁ U₁ := hY₂'_inf.symm ▸ ⟨v₀, rfl⟩
    exact ⟨⟨jY' v₀, hmem.1⟩, hmem.2⟩
  obtain ⟨I₁, hI₁_disj, hI₁_open⟩ :=
    exists_blowup_isOpenImmersion_of_isOpenImmersion_restrict (Y₂'.ι ≫ q₁') U₁ hU₁_ne hpre1_ne
      hopen1
  have _ : IsProper I₁.blowupToBase := isProper_blowupToBase_of_isLocallyNoetherian I₁
  have _ : IsProper (I₁.comap q₁').blowupToBase :=
    isProper_blowupToBase_of_isLocallyNoetherian (I₁.comap q₁')
  let X₁' := I₁.blowup
  let Ymid := (I₁.comap q₁').blowup
  let b₁ : Ymid ⟶ Y' := (I₁.comap q₁').blowupToBase
  let r₁ : Ymid ⟶ X₁' := I₁.blowupMap q₁'
  let q₂m : Ymid ⟶ X₂ := b₁ ≫ q₂'
  let p₁' : X₁' ⟶ S := I₁.blowupToBase ≫ C₁.obj.p
  have hr₁_prop : IsProper r₁ := by
    have : IsProper (r₁ ≫ I₁.blowupToBase) := by
      rw [Scheme.IdealSheafData.blowupMap_blowupToBase]; infer_instance
    exact IsProper.of_comp r₁ I₁.blowupToBase
  have hI₁_q₁_disj : Disjoint ((q₁' ⁻¹ᵁ U₁ : Y'.Opens) : Set Y')
      ((I₁.comap q₁').support : Set Y') := by
    rw [Scheme.IdealSheafData.support_comap]
    exact Set.disjoint_left.mpr fun a ha1 ha2 ↦ Set.disjoint_left.mp hI₁_disj ha1 ha2
  have hjY'_disj_I₁ : Disjoint (jY'.opensRange : Set Y') ((I₁.comap q₁').support : Set Y') :=
    hI₁_q₁_disj.mono_left (by rw [← hY₂'_inf]; exact inf_le_right)
  have _ : IsIntegral X₁' :=
    isIntegral_blowup I₁ (hU₁_ne.mono (Set.disjoint_left.mp hI₁_disj))
  have _ : IsIntegral Ymid :=
    isIntegral_blowup (I₁.comap q₁') (hjY'_ne.mono (Set.disjoint_left.mp hjY'_disj_I₁))
  have _ : IsLocallyNoetherian X₁' := LocallyOfFiniteType.isLocallyNoetherian p₁'
  have _ : CompactSpace X₁' := compactSpace_of_quasiCompact p₁'
  have _ : X₁'.IsSeparated := isSeparated_of_isSeparated_hom p₁'
  have _ : IsLocallyNoetherian Ymid := LocallyOfFiniteType.isLocallyNoetherian b₁
  have _ : CompactSpace Ymid := compactSpace_of_quasiCompact b₁
  have _ : Ymid.IsSeparated := isSeparated_of_isSeparated_hom (b₁ ≫ pY')
  let Y₁m : Ymid.Opens := b₁ ⁻¹ᵁ Y₁'
  let Y₂m : Ymid.Opens := b₁ ⁻¹ᵁ Y₂'
  have hYm_cov : Y₁m ⊔ Y₂m = ⊤ := by
    rw [← Scheme.Hom.preimage_sup, hY'cov, Scheme.Hom.preimage_top]
  have _ : IsIso (b₁ ∣_ jY'.opensRange) :=
    (I₁.comap q₁').isIso_blowupToBase_restrict_of_disjoint_support hjY'_disj_I₁
  have hV₁₂m_ne : ((b₁ ⁻¹ᵁ jY'.opensRange : Ymid.Opens) : Set Ymid).Nonempty :=
    nonempty_preimage_of_isIso_restrict b₁ jY'.opensRange hjY'_ne
  have _ : IsOpenImmersion (I₁.blowupMap (Y₂'.ι ≫ q₁')) := hI₁_open
  have hY₂m_open : IsOpenImmersion (Y₂m.ι ≫ r₁) :=
    isOpenImmersion_preimage_ι_comp_blowupMap q₁' I₁ Y₂'
  have hY₂m_ne : (Y₂m : Set Ymid).Nonempty :=
    hV₁₂m_ne.mono (b₁.preimage_mono (by rw [← hY₂'_inf]; exact inf_le_left))
  let Ω₁ : X₁'.Opens := (Y₂m.ι ≫ r₁).opensRange
  have ⟨hr₁_preΩ₁, hr₁_isoΩ₁⟩ := preimage_opensRange_eq_and_isIso_restrict r₁ Y₂m hY₂m_ne
  let eΩ₁ : Y₂m.toScheme ≅ Ω₁.toScheme :=
    IsOpenImmersion.isoOfRangeEq (Y₂m.ι ≫ r₁) Ω₁.ι (by simp [Ω₁])
  -- Step 3: Blow up `X₂` along `I₂` (disjoint from `U₂`) so `Y₁m ⟶ X₂` becomes an open immersion.
  have hY₁m_ne : (Y₁m : Set Ymid).Nonempty :=
    hV₁₂m_ne.mono (b₁.preimage_mono (by rw [← hY₁'_inf]; exact inf_le_left))
  have _ : IsIntegral Y₁m.toScheme := isIntegral_opens_of_nonempty Y₁m hY₁m_ne
  have _ : CompactSpace Y₁m.toScheme := compactSpace_opens_of_isLocallyNoetherian Y₁m
  have _ : Y₁m.toScheme.IsSeparated := isSeparated_of_isSeparated_hom (Y₁m.ι ≫ b₁ ≫ pY')
  have hpre2_eq : Y₁m ⊓ q₂m ⁻¹ᵁ U₂ = b₁ ⁻¹ᵁ jY'.opensRange := by
    rw [show q₂m ⁻¹ᵁ U₂ = b₁ ⁻¹ᵁ (q₂' ⁻¹ᵁ U₂) from Scheme.Hom.comp_preimage _ _ _,
      ← Scheme.Hom.preimage_inf, hY₁'_inf]
  have hpre2_ne : (((Y₁m.ι ≫ q₂m) ⁻¹ᵁ U₂ : Y₁m.toScheme.Opens) : Set Y₁m.toScheme).Nonempty := by
    obtain ⟨z0, hz0⟩ := hV₁₂m_ne
    have hz_in : z0 ∈ Y₁m ⊓ q₂m ⁻¹ᵁ U₂ := hpre2_eq.symm ▸ hz0
    exact ⟨⟨z0, hz_in.1⟩, hz_in.2⟩
  have hopen2m : IsOpenImmersion ((Y₁m.ι ≫ q₂m) ∣_ U₂) :=
    isOpenImmersion_preimage_blowupToBase_restrict q₂' (I₁.comap q₁') Y₁' U₂
      (by rw [hY₁'_inf]; exact hjY'_disj_I₁) hopen2
  obtain ⟨I₂, hI₂_disj, hI₂_open⟩ :=
    exists_blowup_isOpenImmersion_of_isOpenImmersion_restrict (Y₁m.ι ≫ q₂m) U₂ hU₂_ne hpre2_ne
      hopen2m
  have _ : IsProper I₂.blowupToBase := isProper_blowupToBase_of_isLocallyNoetherian I₂
  let L : Ymid.IdealSheafData := I₂.comap q₂m
  have _ : IsProper L.blowupToBase := isProper_blowupToBase_of_isLocallyNoetherian L
  let X₂' := I₂.blowup
  let Y'' := L.blowup
  let b₂ : Y'' ⟶ Ymid := L.blowupToBase
  let r₂ : Y'' ⟶ X₂' := I₂.blowupMap q₂m
  let p₂' : X₂' ⟶ S := I₂.blowupToBase ≫ C₂.obj.p
  have hr₂_prop : IsProper r₂ := by
    have : IsProper (r₂ ≫ I₂.blowupToBase) := by
      rw [Scheme.IdealSheafData.blowupMap_blowupToBase]; infer_instance
    exact IsProper.of_comp r₂ I₂.blowupToBase
  have hL_disj_q₂ : Disjoint ((q₂m ⁻¹ᵁ U₂ : Ymid.Opens) : Set Ymid) (L.support : Set Ymid) := by
    rw [Scheme.IdealSheafData.support_comap]
    exact Set.disjoint_left.mpr fun a ha1 ha2 ↦ Set.disjoint_left.mp hI₂_disj ha1 ha2
  have hL_disj_V₁₂ : Disjoint ((b₁ ⁻¹ᵁ jY'.opensRange : Ymid.Opens) : Set Ymid)
      (L.support : Set Ymid) :=
    hL_disj_q₂.mono_left (by rw [← hpre2_eq]; exact inf_le_right)
  have _ : IsIntegral X₂' :=
    isIntegral_blowup I₂ (hU₂_ne.mono (Set.disjoint_left.mp hI₂_disj))
  have _ : IsIntegral Y'' :=
    isIntegral_blowup L (hV₁₂m_ne.mono (Set.disjoint_left.mp hL_disj_V₁₂))
  have _ : IsLocallyNoetherian X₂' := LocallyOfFiniteType.isLocallyNoetherian p₂'
  have _ : CompactSpace X₂' := compactSpace_of_quasiCompact p₂'
  have _ : IsLocallyNoetherian Y'' := LocallyOfFiniteType.isLocallyNoetherian b₂
  have _ : CompactSpace Y'' := compactSpace_of_quasiCompact b₂
  let Y₁'' : Y''.Opens := b₂ ⁻¹ᵁ Y₁m
  let Y₂'' : Y''.Opens := b₂ ⁻¹ᵁ Y₂m
  have hY''_cov : Y₁'' ⊔ Y₂'' = ⊤ := by
    rw [← Scheme.Hom.preimage_sup, hYm_cov, Scheme.Hom.preimage_top]
  have _ : IsIso (b₂ ∣_ (b₁ ⁻¹ᵁ jY'.opensRange)) :=
    L.isIso_blowupToBase_restrict_of_disjoint_support hL_disj_V₁₂
  have hV₁₂''_ne : ((b₂ ⁻¹ᵁ (b₁ ⁻¹ᵁ jY'.opensRange) : Y''.Opens) : Set Y'').Nonempty :=
    nonempty_preimage_of_isIso_restrict b₂ (b₁ ⁻¹ᵁ jY'.opensRange) hV₁₂m_ne
  have _ : IsOpenImmersion (I₂.blowupMap (Y₁m.ι ≫ q₂m)) := hI₂_open
  have hY₁''_open : IsOpenImmersion (Y₁''.ι ≫ r₂) :=
    isOpenImmersion_preimage_ι_comp_blowupMap q₂m I₂ Y₁m
  have hY₁''_ne : (Y₁'' : Set Y'').Nonempty :=
    hV₁₂''_ne.mono (b₂.preimage_mono (by rw [← hpre2_eq]; exact inf_le_left))
  let Ω₂ : X₂'.Opens := (Y₁''.ι ≫ r₂).opensRange
  have ⟨hr₂_preΩ₂, hr₂_isoΩ₂⟩ := preimage_opensRange_eq_and_isIso_restrict r₂ Y₁'' hY₁''_ne
  -- Step 4: Extend `L|_{Y₂m}` across `eΩ₁ : Y₂m ≅ Ω₁ ⊆ X₁'` to an ideal sheaf `M` on `X₁'`
  -- disjoint from `U₁' := I₁.blowupToBase ⁻¹ᵁ U₁`!
  let U₁' : X₁'.Opens := I₁.blowupToBase ⁻¹ᵁ U₁
  let L_Ω₁ : Ω₁.toScheme.IdealSheafData := (L.comap Y₂m.ι).comap eΩ₁.inv
  have hL_Ω₁_disj : Disjoint (Ω₁.ι ⁻¹' (U₁' : Set X₁')) (L_Ω₁.support : Set Ω₁.toScheme) := by
    rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
    refine Set.disjoint_left.mpr fun ω hωU₁ hωL ↦ ?_
    let y : Y₂m.toScheme := eΩ₁.inv ω
    have hy_r₁ : r₁ y.1 = Ω₁.ι ω := by
      have h := congrFun (congrArg (fun g : Y₂m.toScheme ⟶ X₁' ↦ (g : _ → _))
        (IsOpenImmersion.isoOfRangeEq_hom_fac (Y₂m.ι ≫ r₁) Ω₁.ι (by simp [Ω₁]))) y
      have hinv : eΩ₁.hom y = ω :=
        congrFun (congrArg (fun g : Ω₁.toScheme ⟶ Ω₁.toScheme ↦ (g : _ → _)) eΩ₁.inv_hom_id) ω
      exact h.symm.trans (congrArg (fun a ↦ Ω₁.ι a) hinv)
    have hy_q₁ : b₁ y.1 ∈ q₁' ⁻¹ᵁ U₁ := by
      change q₁' (b₁ y.1) ∈ U₁
      have hcomm : I₁.blowupToBase (r₁ y.1) = q₁' (b₁ y.1) := by
        rw [← Scheme.Hom.comp_apply, Scheme.IdealSheafData.blowupMap_blowupToBase,
          Scheme.Hom.comp_apply]
      rw [← hcomm, hy_r₁]
      exact hωU₁
    have hy_jY' : b₁ y.1 ∈ jY'.opensRange := hY₂'_inf ▸ ⟨y.2, hy_q₁⟩
    exact Set.disjoint_left.mp hL_disj_V₁₂ hy_jY' hωL
  obtain ⟨M, bM, hM_comap, hM_disj, hM_prop, hM_pb, hM_iso⟩ :=
    L_Ω₁.exists_blowup_extension Ω₁.ι U₁' hL_Ω₁_disj
  have _ : IsProper M.blowupToBase := hM_prop
  have _ : IsIso (M.blowupToBase ∣_ U₁') := hM_iso
  let X₁'' := M.blowup
  let p₁'' : X₁'' ⟶ S := M.blowupToBase ≫ p₁'
  have _ : IsIso (I₁.blowupToBase ∣_ U₁) :=
    I₁.isIso_blowupToBase_restrict_of_disjoint_support hI₁_disj
  have _ : IsIso (I₂.blowupToBase ∣_ U₂) :=
    I₂.isIso_blowupToBase_restrict_of_disjoint_support hI₂_disj
  have hU₁'_ne : (U₁' : Set X₁').Nonempty :=
    nonempty_preimage_of_isIso_restrict I₁.blowupToBase U₁ hU₁_ne
  have _ : IsIntegral X₁'' :=
    isIntegral_blowup M (hU₁'_ne.mono (Set.disjoint_left.mp hM_disj))
  have _ : IsLocallyNoetherian X₁'' := LocallyOfFiniteType.isLocallyNoetherian p₁''
  have _ : CompactSpace X₁'' := compactSpace_of_quasiCompact p₁''
  -- Step 5: Blow up `N := M.comap (b₂ ≫ r₁)` on `Y''` and identify it with `X₁''` over `Ω₁''`.
  let N : Y''.IdealSheafData := M.comap (b₂ ≫ r₁)
  have _ : IsProper N.blowupToBase := isProper_blowupToBase_of_isLocallyNoetherian N
  let Y''' := N.blowup
  let b₃ : Y''' ⟶ Y'' := N.blowupToBase
  let s₁ : Y''' ⟶ X₁'' := M.blowupMap (b₂ ≫ r₁)
  let s₂ : Y''' ⟶ X₂' := b₃ ≫ r₂
  have hs₁_prop : IsProper s₁ := by
    have : IsProper (s₁ ≫ M.blowupToBase) := by
      rw [Scheme.IdealSheafData.blowupMap_blowupToBase]; infer_instance
    exact IsProper.of_comp s₁ M.blowupToBase
  have hs₂_prop : IsProper s₂ := inferInstance
  let Ω₁'' : X₁''.Opens := M.blowupToBase ⁻¹ᵁ Ω₁
  obtain ⟨hb₃_iso_Y₂'', hs₁_preΩ₁'', hs₁_isoΩ₁''⟩ :=
    isIso_extendedBlowup_restrict r₁ Y₂m hr₁_preΩ₁ L M hM_comap
  -- Step 6: Define the open pieces `X₁s ⊆ X₁''` and `X₂s ⊆ X₂'` and the overlap `W := Y₁'' ⊓ Y₂''`.
  let X₁s_base : X₁'.Opens :=
    ⟨(r₁ '' ((Y₁m : Set Ymid)ᶜ))ᶜ, (r₁.isClosedMap _ Y₁m.isOpen.isClosed_compl).isOpen_compl⟩
  let X₁s : X₁''.Opens := M.blowupToBase ⁻¹ᵁ X₁s_base
  let X₂s : X₂'.Opens :=
    ⟨(r₂ '' ((Y₂'' : Set Y'')ᶜ))ᶜ, (r₂.isClosedMap _ Y₂''.isOpen.isClosed_compl).isOpen_compl⟩
  have hs₁_preX₁s : s₁ ⁻¹ᵁ X₁s = b₃ ⁻¹ᵁ Y₁'' := by
    dsimp only [X₁s]
    rw [← Scheme.Hom.comp_preimage, Scheme.IdealSheafData.blowupMap_blowupToBase,
      Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
      preimage_compl_image_compl_eq r₁ r₁.isClosedMap hYm_cov hr₁_preΩ₁]
  have hs₂_preX₂s : s₂ ⁻¹ᵁ X₂s = b₃ ⁻¹ᵁ Y₂'' := by
    dsimp only [s₂]
    rw [Scheme.Hom.comp_preimage,
      preimage_compl_image_compl_eq r₂ r₂.isClosedMap ((sup_comm Y₂'' Y₁'').trans hY''_cov)
        hr₂_preΩ₂]
  -- Build open immersions `i₁ : W ⟶ X₁s` and `i₂ : W ⟶ X₂s` on `W := Y₁'' ⊓ Y₂''`.
  let W : Y''.Opens := Y₁'' ⊓ Y₂''
  have hW_le_Y₂'' : W ≤ Y₂'' := inf_le_right
  have hW_le_Y₁'' : W ≤ Y₁'' := inf_le_left
  have hb₃_iso_W : IsIso (b₃ ∣_ W) := isIso_restrict_of_le b₃ hW_le_Y₂''
  let jW1_amb : W.toScheme ⟶ X₁'' := inv (b₃ ∣_ W) ≫ (b₃ ⁻¹ᵁ W).ι ≫ s₁
  have hjW1_open : IsOpenImmersion jW1_amb := by
    have hfac : (b₃ ⁻¹ᵁ W).ι ≫ s₁ =
        Y'''.homOfLE (by rw [hs₁_preΩ₁'']; exact b₃.preimage_mono hW_le_Y₂'') ≫
          (s₁ ∣_ Ω₁'') ≫ Ω₁''.ι := by
      rw [morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
    dsimp only [jW1_amb]
    rw [hfac]
    infer_instance
  have hjW1_range : Set.range jW1_amb ⊆ Set.range X₁s.ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hmem : (b₃ ⁻¹ᵁ W).ι (inv (b₃ ∣_ W) w) ∈ s₁ ⁻¹ᵁ X₁s := by
      rw [hs₁_preX₁s]
      exact (b₃.preimage_mono hW_le_Y₁'') (inv (b₃ ∣_ W) w).2
    exact hmem
  let i₁ : W.toScheme ⟶ X₁s.toScheme := IsOpenImmersion.lift X₁s.ι jW1_amb hjW1_range
  have hi₁_open : IsOpenImmersion i₁ := by
    have _ : IsOpenImmersion (i₁ ≫ X₁s.ι) := by
      rw [IsOpenImmersion.lift_fac]; exact hjW1_open
    exact IsOpenImmersion.of_comp i₁ X₁s.ι
  have hjW2_open : IsOpenImmersion (W.ι ≫ r₂) := by
    rw [show W.ι ≫ r₂ = Y''.homOfLE hW_le_Y₁'' ≫ Y₁''.ι ≫ r₂ by simp]
    exact @IsOpenImmersion.comp _ _ _ _ _ inferInstance hY₁''_open
  have hjW2_range : Set.range (W.ι ≫ r₂) ⊆ Set.range X₂s.ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    obtain ⟨z, hz⟩ := (b₃ ∣_ W).surjective w
    have hzb : b₃ ((b₃ ⁻¹ᵁ W).ι z) = W.ι w := by
      have h := congrArg (fun a ↦ W.ι a) hz
      rwa [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply] at h
    have hmem : (b₃ ⁻¹ᵁ W).ι z ∈ s₂ ⁻¹ᵁ X₂s := by
      rw [hs₂_preX₂s]
      exact (b₃.preimage_mono hW_le_Y₂'') z.2
    change r₂ (W.ι w) ∈ X₂s
    rw [← hzb]
    exact hmem
  let i₂ : W.toScheme ⟶ X₂s.toScheme := IsOpenImmersion.lift X₂s.ι (W.ι ≫ r₂) hjW2_range
  have hi₂_open : IsOpenImmersion i₂ := by
    have _ : IsOpenImmersion (i₂ ≫ X₂s.ι) := by
      rw [IsOpenImmersion.lift_fac]; exact hjW2_open
    exact IsOpenImmersion.of_comp i₂ X₂s.ι
  have hs₁₂_p : s₁ ≫ p₁'' = s₂ ≫ p₂' := by
    dsimp only [p₁'', p₁', p₂', s₁, s₂]
    rw [Scheme.IdealSheafData.blowupMap_blowupToBase_assoc, Category.assoc, Category.assoc,
      Scheme.IdealSheafData.blowupMap_blowupToBase_assoc,
      Scheme.IdealSheafData.blowupMap_blowupToBase_assoc, hq₁'_p]
    dsimp only [q₂m]
    rw [Category.assoc, hq₂'_p]
  have hi₁_compat : (b₃ ∣_ W) ≫ i₁ ≫ X₁s.ι = (b₃ ⁻¹ᵁ W).ι ≫ s₁ := by
    rw [IsOpenImmersion.lift_fac]
    dsimp only [jW1_amb]
    rw [IsIso.hom_inv_id_assoc]
  have hi₂_compat : (b₃ ∣_ W) ≫ i₂ ≫ X₂s.ι = (b₃ ⁻¹ᵁ W).ι ≫ s₂ := by
    rw [IsOpenImmersion.lift_fac]
    dsimp only [s₂]
    rw [morphismRestrict_ι_assoc]
  have hi₁₂_p : i₁ ≫ (X₁s.ι ≫ p₁'') = i₂ ≫ (X₂s.ι ≫ p₂') := by
    rw [IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac_assoc]
    dsimp only [jW1_amb]
    rw [Category.assoc, Category.assoc, hs₁₂_p]
    dsimp only [s₂]
    rw [Category.assoc, ← Category.assoc (b₃ ⁻¹ᵁ W).ι, ← morphismRestrict_ι,
      ← Category.assoc, IsIso.inv_hom_id_assoc, Category.assoc]
  -- Step 7: Glue `Z := pushout i₁ i₂` and deduce `IsProper pZ` from the dominating cover `Y'''`.
  have _ := hi₁_open
  have _ := hi₂_open
  let Z : Scheme.{u} := pushout i₁ i₂
  let pZ : Z ⟶ S := pushout.desc (X₁s.ι ≫ p₁'') (X₂s.ι ≫ p₂') hi₁₂_p
  have hW_ne : (W : Set Y'').Nonempty :=
    hV₁₂''_ne.mono (le_inf
      (b₂.preimage_mono (by rw [← hpre2_eq]; exact inf_le_left))
      (b₂.preimage_mono (b₁.preimage_mono (by rw [← hY₂'_inf]; exact inf_le_left))))
  have _ : Surjective s₁ :=
    surjective_of_isProper_of_isIntegral s₁ Ω₁''
      (by
        obtain ⟨w, hw⟩ := hW_ne
        let w₀ : W.toScheme := ⟨w, hw⟩
        exact ⟨jW1_amb w₀, by
          have h1 : (b₃ ⁻¹ᵁ W).ι (inv (b₃ ∣_ W) w₀) ∈ s₁ ⁻¹ᵁ Ω₁'' := by
            rw [hs₁_preΩ₁'']; exact (b₃.preimage_mono hW_le_Y₂'') (inv (b₃ ∣_ W) w₀).2
          exact h1⟩)
      (by
        intro x hx
        obtain ⟨y, hy⟩ := (s₁ ∣_ Ω₁'').surjective ⟨x, hx⟩
        refine ⟨(s₁ ⁻¹ᵁ Ω₁'').ι y, ?_⟩
        have h := congrArg (fun a ↦ Ω₁''.ι a) hy
        rwa [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply] at h)
  have _ : Surjective s₂ :=
    surjective_of_isProper_of_isIntegral s₂ (W.ι ≫ r₂).opensRange
      (by obtain ⟨w, hw⟩ := hW_ne; exact ⟨(W.ι ≫ r₂) ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩⟩)
      (by
        rintro _ ⟨w, rfl⟩
        obtain ⟨z, hz⟩ := (b₃ ∣_ W).surjective w
        refine ⟨(b₃ ⁻¹ᵁ W).ι z, ?_⟩
        have h := congrArg (fun a ↦ (W.ι ≫ r₂) a) hz
        have hcomp : (b₃ ∣_ W) ≫ W.ι ≫ r₂ = (b₃ ⁻¹ᵁ W).ι ≫ s₂ := by
          dsimp only [s₂]; rw [morphismRestrict_ι_assoc]
        exact (congrFun (congrArg (fun g : _ ⟶ X₂' ↦ (g : _ → _)) hcomp) z).symm.trans h)
  have _ : IsProper pZ :=
    isProper_pushout_desc_of_dominating_cover p₁'' p₂' X₁s X₂s Y₁'' Y₂'' hY''_cov b₃ s₁ s₂
      hs₁₂_p hs₁_preX₁s hs₂_preX₂s i₁ i₂ hi₁_compat hi₂_compat hi₁₂_p
  -- Step 8: Embed `X = V₁ ∪ V₂` into `Z` as an open subscheme over `S`!
  let eV₁ : V₁.toScheme ≅ U₁.toScheme :=
    IsOpenImmersion.isoOfRangeEq C₁.obj.j U₁.ι (by simp [U₁])
  let eV₂ : V₂.toScheme ≅ U₂.toScheme :=
    IsOpenImmersion.isoOfRangeEq C₂.obj.j U₂.ι (by simp [U₂])
  let j₁_amb : V₁.toScheme ⟶ X₁'' :=
    eV₁.hom ≫ inv (I₁.blowupToBase ∣_ U₁) ≫ inv (M.blowupToBase ∣_ U₁') ≫
      (M.blowupToBase ⁻¹ᵁ U₁').ι
  have hj₁_base : j₁_amb ≫ M.blowupToBase ≫ I₁.blowupToBase = C₁.obj.j := by
    dsimp only [j₁_amb]
    rw [Category.assoc, Category.assoc, Category.assoc, ← morphismRestrict_ι_assoc,
      IsIso.inv_hom_id_assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
    exact IsOpenImmersion.isoOfRangeEq_hom_fac C₁.obj.j U₁.ι (by simp [U₁])
  have hj₁_range : Set.range j₁_amb ⊆ Set.range X₁s.ι := by
    rintro _ ⟨v₁, rfl⟩
    rw [Scheme.Opens.range_ι]
    rintro ⟨z, hznot, hzr⟩
    have hz_in : b₁ z ∈ q₁' ⁻¹ᵁ U₁ := by
      change q₁' (b₁ z) ∈ U₁
      have h1 : I₁.blowupToBase (r₁ z) = q₁' (b₁ z) := by
        rw [← Scheme.Hom.comp_apply, Scheme.IdealSheafData.blowupMap_blowupToBase,
          Scheme.Hom.comp_apply]
      have h2 : I₁.blowupToBase (M.blowupToBase (j₁_amb v₁)) = C₁.obj.j v₁ :=
        congrFun (congrArg (fun g : V₁.toScheme ⟶ X₁ ↦ (g : _ → _)) hj₁_base) v₁
      rw [← h1, hzr, h2]
      exact ⟨v₁, rfl⟩
    exact hznot (hq₁'_le hz_in)
  let j₁s : V₁.toScheme ⟶ X₁s.toScheme := IsOpenImmersion.lift X₁s.ι j₁_amb hj₁_range
  have _ : IsOpenImmersion j₁s := by
    have _ : IsOpenImmersion (j₁s ≫ X₁s.ι) := by rw [IsOpenImmersion.lift_fac]; infer_instance
    exact IsOpenImmersion.of_comp j₁s X₁s.ι
  let U₂' : X₂'.Opens := I₂.blowupToBase ⁻¹ᵁ U₂
  let j₂_amb : V₂.toScheme ⟶ X₂' := eV₂.hom ≫ inv (I₂.blowupToBase ∣_ U₂) ≫ U₂'.ι
  have hj₂_base : j₂_amb ≫ I₂.blowupToBase = C₂.obj.j := by
    dsimp only [j₂_amb, U₂']
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
    exact IsOpenImmersion.isoOfRangeEq_hom_fac C₂.obj.j U₂.ι (by simp [U₂])
  have hj₂_range : Set.range j₂_amb ⊆ Set.range X₂s.ι := by
    rintro _ ⟨v₂, rfl⟩
    rw [Scheme.Opens.range_ι]
    rintro ⟨z, hznot, hzr⟩
    have hz_in : b₁ (b₂ z) ∈ q₂' ⁻¹ᵁ U₂ := by
      change q₂' (b₁ (b₂ z)) ∈ U₂
      have h1 : I₂.blowupToBase (r₂ z) = q₂' (b₁ (b₂ z)) := by
        rw [← Scheme.Hom.comp_apply, Scheme.IdealSheafData.blowupMap_blowupToBase,
          Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      rw [← h1, hzr, ← Scheme.Hom.comp_apply, hj₂_base]
      exact ⟨v₂, rfl⟩
    exact hznot (hq₂'_le hz_in)
  let j₂s : V₂.toScheme ⟶ X₂s.toScheme := IsOpenImmersion.lift X₂s.ι j₂_amb hj₂_range
  have _ : IsOpenImmersion j₂s := by
    have _ : IsOpenImmersion (j₂s ≫ X₂s.ι) := by rw [IsOpenImmersion.lift_fac]; infer_instance
    exact IsOpenImmersion.of_comp j₂s X₂s.ι
  -- Lift `V₁₂ ⟶ Y'` all the way to `jW : V₁₂ ⟶ W`!
  let jY_to_r : V₁₂.toScheme ⟶ jY'.opensRange.toScheme :=
    (IsOpenImmersion.isoOfRangeEq jY' jY'.opensRange.ι (by simp)).hom
  let jW_amb : V₁₂.toScheme ⟶ Y'' :=
    jY_to_r ≫ inv (b₁ ∣_ jY'.opensRange) ≫ inv (b₂ ∣_ (b₁ ⁻¹ᵁ jY'.opensRange)) ≫
      (b₂ ⁻¹ᵁ (b₁ ⁻¹ᵁ jY'.opensRange)).ι
  have hjW_b : jW_amb ≫ b₂ ≫ b₁ = jY' := by
    dsimp only [jW_amb, jY_to_r]
    rw [Category.assoc, Category.assoc, Category.assoc, ← morphismRestrict_ι_assoc,
      IsIso.inv_hom_id_assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
    exact IsOpenImmersion.isoOfRangeEq_hom_fac jY' jY'.opensRange.ι (by simp)
  have hjW_range : Set.range jW_amb ⊆ Set.range W.ι := by
    rintro _ ⟨v, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hmem : b₁ (b₂ (jW_amb v)) ∈ jY'.opensRange := by
      have h2 : b₁ (b₂ (jW_amb v)) = jY' v :=
        congrFun (congrArg (fun g : V₁₂.toScheme ⟶ Y' ↦ (g : _ → _)) hjW_b) v
      rw [h2]
      exact ⟨v, rfl⟩
    exact ⟨(by rw [← hY₁'_inf]; exact inf_le_left : jY'.opensRange ≤ Y₁') hmem,
      (by rw [← hY₂'_inf]; exact inf_le_left : jY'.opensRange ≤ Y₂') hmem⟩
  let jW : V₁₂.toScheme ⟶ W.toScheme := IsOpenImmersion.lift W.ι jW_amb hjW_range
  -- Verify `jW ≫ i₁ = homOfLE inf_le_left ≫ j₁s` and `jW ≫ i₂ = homOfLE inf_le_right ≫ j₂s`!
  have hjW_i₁ : jW ≫ i₁ = X.homOfLE inf_le_left ≫ j₁s := by
    rw [← cancel_mono X₁s.ι, Category.assoc, IsOpenImmersion.lift_fac, Category.assoc,
      IsOpenImmersion.lift_fac]
    have hbase : jW ≫ jW1_amb ≫ M.blowupToBase ≫ I₁.blowupToBase =
        X.homOfLE inf_le_left ≫ C₁.obj.j := by
      dsimp only [jW1_amb]
      rw [Category.assoc, Category.assoc,
        Scheme.IdealSheafData.blowupMap_blowupToBase_assoc, Category.assoc,
        Scheme.IdealSheafData.blowupMap_blowupToBase, ← Category.assoc,
        ← morphismRestrict_ι_assoc, Category.assoc, IsIso.inv_hom_id_assoc, ← Category.assoc,
        IsOpenImmersion.lift_fac]
      change jW_amb ≫ b₂ ≫ b₁ ≫ q₁' = X.homOfLE inf_le_left ≫ C₁.obj.j
      rw [← Category.assoc, ← Category.assoc, Category.assoc jW_amb, hjW_b, hjY'_q₁]
    have hmid : (jW ≫ jW1_amb) ≫ M.blowupToBase =
        (X.homOfLE (inf_le_left : V₁₂ ≤ V₁) ≫ j₁_amb) ≫ M.blowupToBase := by
      refine eq_of_comp_eq_of_isIso_restrict I₁.blowupToBase U₁ ?_ ?_
      · rw [Category.assoc, Category.assoc, hbase, Category.assoc, Category.assoc, hj₁_base]
      · rintro _ ⟨v, rfl⟩
        change (((jW ≫ jW1_amb) ≫ M.blowupToBase) ≫ I₁.blowupToBase) v ∈ U₁
        rw [Category.assoc, Category.assoc, hbase]
        exact ⟨X.homOfLE inf_le_left v, rfl⟩
    refine eq_of_comp_eq_of_isIso_restrict M.blowupToBase U₁' hmid ?_
    rintro _ ⟨v, rfl⟩
    change I₁.blowupToBase (((jW ≫ jW1_amb) ≫ M.blowupToBase) v) ∈ U₁
    rw [← Scheme.Hom.comp_apply, Category.assoc, Category.assoc, hbase]
    exact ⟨X.homOfLE inf_le_left v, rfl⟩
  have hjW_i₂ : jW ≫ i₂ = X.homOfLE inf_le_right ≫ j₂s := by
    rw [← cancel_mono X₂s.ι, Category.assoc, IsOpenImmersion.lift_fac, Category.assoc,
      IsOpenImmersion.lift_fac]
    have hbase : jW ≫ W.ι ≫ r₂ ≫ I₂.blowupToBase = X.homOfLE inf_le_right ≫ C₂.obj.j := by
      rw [Scheme.IdealSheafData.blowupMap_blowupToBase, IsOpenImmersion.lift_fac_assoc]
      change jW_amb ≫ b₂ ≫ b₁ ≫ q₂' = X.homOfLE inf_le_right ≫ C₂.obj.j
      rw [← Category.assoc, ← Category.assoc, Category.assoc jW_amb, hjW_b, hjY'_q₂]
    refine eq_of_comp_eq_of_isIso_restrict I₂.blowupToBase U₂ ?_ ?_
    · rw [Category.assoc, Category.assoc, hbase, Category.assoc, hj₂_base]
    · rintro _ ⟨v, rfl⟩
      change ((jW ≫ W.ι ≫ r₂) ≫ I₂.blowupToBase) v ∈ U₂
      rw [Category.assoc, Category.assoc, hbase]
      exact ⟨X.homOfLE inf_le_right v, rfl⟩
  let α₁ : V₁.toScheme ⟶ Z := j₁s ≫ pushout.inl i₁ i₂
  let α₂ : V₂.toScheme ⟶ Z := j₂s ≫ pushout.inr i₁ i₂
  have hα_comm : X.homOfLE (inf_le_left : V₁₂ ≤ V₁) ≫ α₁ =
      X.homOfLE (inf_le_right : V₁₂ ≤ V₂) ≫ α₂ := by
    dsimp only [α₁, α₂]
    rw [← Category.assoc, ← hjW_i₁, ← Category.assoc, ← hjW_i₂, Category.assoc, Category.assoc,
      pushout.condition]
  have hα_pb : IsPullback (X.homOfLE (inf_le_left : V₁₂ ≤ V₁))
      (X.homOfLE (inf_le_right : V₁₂ ≤ V₂)) α₁ α₂ := by
    refine IsOpenImmersion.isPullback _ _ _ _ hα_comm.symm ?_
    refine le_antisymm ?_ ?_
    · rintro v₂ ⟨v₁, hv⟩
      have hpush : pushout.inl i₁ i₂ (j₁s v₁) = pushout.inr i₁ i₂ (j₂s v₂) := hv
      obtain ⟨w, hw1, hw2⟩ := (Scheme.pushout_inl_eq_inr_iff i₁ i₂ (j₁s v₁) (j₂s v₂)).mp hpush
      have hw_q₁ : q₁' (b₁ (b₂ w.1)) ∈ U₁ := by
        have h1 : I₁.blowupToBase (M.blowupToBase (X₁s.ι (i₁ w))) = q₁' (b₁ (b₂ w.1)) := by
          have hL : X₁s.ι (i₁ w) = jW1_amb w :=
            congrFun (congrArg (fun g : W.toScheme ⟶ X₁'' ↦ (g : _ → _))
              (IsOpenImmersion.lift_fac X₁s.ι jW1_amb hjW1_range)) w
          rw [hL]
          have hcomp : jW1_amb ≫ M.blowupToBase ≫ I₁.blowupToBase = W.ι ≫ b₂ ≫ b₁ ≫ q₁' := by
            dsimp only [jW1_amb]
            rw [Category.assoc, Category.assoc,
              Scheme.IdealSheafData.blowupMap_blowupToBase_assoc,
              Category.assoc, Scheme.IdealSheafData.blowupMap_blowupToBase,
              ← morphismRestrict_ι_assoc, IsIso.inv_hom_id_assoc]
          exact congrFun (congrArg (fun g : W.toScheme ⟶ X₁ ↦ (g : _ → _)) hcomp) w
        rw [← h1, hw1]
        have h2 : I₁.blowupToBase (M.blowupToBase (X₁s.ι (j₁s v₁))) = C₁.obj.j v₁ := by
          have hcomp : j₁s ≫ X₁s.ι ≫ M.blowupToBase ≫ I₁.blowupToBase = C₁.obj.j := by
            rw [IsOpenImmersion.lift_fac_assoc, hj₁_base]
          exact congrFun (congrArg (fun g : V₁.toScheme ⟶ X₁ ↦ (g : _ → _)) hcomp) v₁
        rw [h2]
        exact ⟨v₁, rfl⟩
      have hw_q₂ : q₂' (b₁ (b₂ w.1)) = C₂.obj.j v₂ := by
        have h1 : I₂.blowupToBase (X₂s.ι (i₂ w)) = q₂' (b₁ (b₂ w.1)) := by
          have hcomp : i₂ ≫ X₂s.ι ≫ I₂.blowupToBase = W.ι ≫ b₂ ≫ b₁ ≫ q₂' := by
            rw [IsOpenImmersion.lift_fac_assoc, Category.assoc,
              Scheme.IdealSheafData.blowupMap_blowupToBase]
          exact congrFun (congrArg (fun g : W.toScheme ⟶ X₂ ↦ (g : _ → _)) hcomp) w
        rw [← h1, hw2]
        have hcomp : j₂s ≫ X₂s.ι ≫ I₂.blowupToBase = C₂.obj.j := by
          rw [IsOpenImmersion.lift_fac_assoc, hj₂_base]
        exact congrFun (congrArg (fun g : V₂.toScheme ⟶ X₂ ↦ (g : _ → _)) hcomp) v₂
      have hw_jY' : b₁ (b₂ w.1) ∈ jY'.opensRange := by
        rw [← hY₂'_inf]
        exact ⟨w.2.2, hw_q₁⟩
      obtain ⟨v₁₂, hv₁₂⟩ := hw_jY'
      refine ⟨v₁₂, ?_⟩
      apply C₂.obj.j.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, ← hjY'_q₂, Scheme.Hom.comp_apply, hv₁₂, hw_q₂]
    · rintro _ ⟨v₁₂, rfl⟩
      refine ⟨X.homOfLE (inf_le_left : V₁₂ ≤ V₁) v₁₂, ?_⟩
      exact congrFun (congrArg (fun g : V₁₂.toScheme ⟶ Z ↦ (g : _ → _)) hα_comm) v₁₂
  have _ : IsIso (Scheme.pushoutOpensDesc V₁ V₂) := Scheme.isIso_pushoutOpensDesc V₁ V₂ hcov
  have _ : IsOpenImmersion (pushout.desc α₁ α₂ hα_comm) :=
    Scheme.isOpenImmersion_pushout_desc _ _ α₁ α₂ hα_pb
  let jZ : X ⟶ Z := inv (Scheme.pushoutOpensDesc V₁ V₂) ≫ pushout.desc α₁ α₂ hα_comm
  have hjZ_pZ : jZ ≫ pZ = f := by
    rw [← cancel_epi (Scheme.pushoutOpensDesc V₁ V₂)]
    apply pushout.hom_ext
    · dsimp only [jZ]
      rw [Category.assoc, IsIso.hom_inv_id_assoc, pushout.inl_desc_assoc,
        Scheme.inl_pushoutOpensDesc_assoc]
      dsimp only [α₁, pZ, p₁'', p₁']
      rw [Category.assoc, pushout.inl_desc, IsOpenImmersion.lift_fac_assoc,
        ← Category.assoc, ← Category.assoc, Category.assoc j₁_amb, hj₁_base]
      exact C₁.obj.obj.ι_π
    · dsimp only [jZ]
      rw [Category.assoc, IsIso.hom_inv_id_assoc, pushout.inr_desc_assoc,
        Scheme.inr_pushoutOpensDesc_assoc]
      dsimp only [α₂, pZ, p₂']
      rw [Category.assoc, pushout.inr_desc, IsOpenImmersion.lift_fac_assoc,
        ← Category.assoc, hj₂_base]
      exact C₂.obj.obj.ι_π
  exact ⟨Compactification.denseReplacement (Compactification.ofHom jZ pZ hjZ_pZ)⟩

end TwoOpenPatching

/-! ### Nagata compactification over Noetherian affine bases -/

section NagataNoetherian

/-- **Nagata compactification over a locally Noetherian affine base** (Stacks 0F41): every
separated morphism locally of finite type `f : X ⟶ S` from an integral compact scheme `X` to a
locally Noetherian affine scheme `S` admits a dense compactification. -/
theorem exists_denseCompactification_of_isIntegral_of_isNoetherian {X S : Scheme.{u}}
    [IsIntegral X] [CompactSpace X] [IsAffine S] [IsLocallyNoetherian S]
    (f : X ⟶ S) [IsSeparated f] [LocallyOfFiniteType f] :
    Nonempty (DenseCompactification f) := by
  classical
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have _ : IsNoetherian X := ⟨⟩
  have _ : NoetherianSpace X := inferInstance
  -- Cover `X` by finitely many nonempty affine opens `Vx x`.
  have hcov_all : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := fun x ↦ by
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Opens.mem_top x)
    exact ⟨U, hU, hxU⟩
  choose Vx hVx hmemx using hcov_all
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ (Vx x : Set X)) (fun x ↦ (Vx x).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hmemx x⟩)
  -- By induction on nonempty `s : Finset X`, `⨆ x ∈ s, Vx x` admits a dense compactification.
  have hind : ∀ s : Finset X, s.Nonempty →
      Nonempty (DenseCompactification ((⨆ x ∈ s, Vx x).ι ≫ f)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rintro ⟨x, hx⟩; exact (Finset.notMem_empty x hx).elim
    | @insert a s ha ih =>
      intro _
      by_cases hs : s.Nonempty
      · obtain ⟨Cs⟩ := ih hs
        let Va : X.Opens := Vx a
        let Vs : X.Opens := ⨆ x ∈ s, Vx x
        let V : X.Opens := ⨆ x ∈ insert a s, Vx x
        have hV_eq : V = Va ⊔ Vs := by
          ext y; simp [V, Va, Vs]
        have hV_ne : (V : Set X).Nonempty := ⟨a, hV_eq ▸ Or.inl (hmemx a)⟩
        have _ : IsIntegral V.toScheme := isIntegral_opens_of_nonempty V hV_ne
        have _ : CompactSpace V.toScheme := compactSpace_opens_of_isLocallyNoetherian V
        let W₁ : V.toScheme.Opens := V.ι ⁻¹ᵁ Va
        let W₂ : V.toScheme.Opens := V.ι ⁻¹ᵁ Vs
        have hW₁_ne : (W₁ : Set V.toScheme).Nonempty :=
          ⟨⟨a, hV_eq ▸ Or.inl (hmemx a)⟩, hmemx a⟩
        have hW₂_ne : (W₂ : Set V.toScheme).Nonempty := by
          obtain ⟨b, hb⟩ := hs
          have hb_Vs : b ∈ Vs := Opens.mem_iSup.mpr ⟨b, Opens.mem_iSup.mpr ⟨hb, hmemx b⟩⟩
          exact ⟨⟨b, hV_eq ▸ Or.inr hb_Vs⟩, hb_Vs⟩
        have hWcov : W₁ ⊔ W₂ = ⊤ := by
          ext z
          refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
          have hz : z.1 ∈ Va ⊔ Vs := hV_eq ▸ z.2
          exact hz
        -- Transport affine compactification of `Va` to `W₁` and `Cs` to `W₂`.
        have _ : IsAffine Va.toScheme := hVx a
        obtain ⟨Ca⟩ := TauCeti.nonempty_denseCompactification_of_isAffine (Va.ι ≫ f)
        let e₁ : W₁.toScheme ≅ Va.toScheme :=
          IsOpenImmersion.isoOfRangeEq (W₁.ι ≫ V.ι) Va.ι (by
            ext y
            constructor
            · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨⟨x.1, hx⟩, rfl⟩
            · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨⟨⟨x, hV_eq ▸ Or.inl hx⟩, hx⟩, rfl⟩)
        let e₂ : W₂.toScheme ≅ Vs.toScheme :=
          IsOpenImmersion.isoOfRangeEq (W₂.ι ≫ V.ι) Vs.ι (by
            ext y
            constructor
            · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨⟨x.1, hx⟩, rfl⟩
            · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨⟨⟨x, hV_eq ▸ Or.inr hx⟩, hx⟩, rfl⟩)
        let C₁ : DenseCompactification (W₁.ι ≫ V.ι ≫ f) :=
          ⟨Compactification.ofHom (e₁.hom ≫ Ca.obj.j) Ca.obj.p (by
            rw [Category.assoc, Ca.obj.obj.ι_π, ← Category.assoc,
              IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc]),
            by
              rw [denseCompactificationProperty_iff]
              change IsSchemeTheoreticallyDominant (e₁.hom ≫ Ca.obj.j)
              infer_instance⟩
        let C₂ : DenseCompactification (W₂.ι ≫ V.ι ≫ f) :=
          ⟨Compactification.ofHom (e₂.hom ≫ Cs.obj.j) Cs.obj.p (by
            rw [Category.assoc, Cs.obj.obj.ι_π, ← Category.assoc,
              IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc]),
            by
              rw [denseCompactificationProperty_iff]
              change IsSchemeTheoreticallyDominant (e₂.hom ≫ Cs.obj.j)
              infer_instance⟩
        exact exists_denseCompactification_of_sup_eq_top (V.ι ≫ f) W₁ W₂ hW₁_ne hW₂_ne hWcov C₁ C₂
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        have hsing : (⨆ x ∈ ({a} : Finset X), Vx x) = Vx a := by ext y; simp
        have _ : IsAffine (Vx a).toScheme := hVx a
        obtain ⟨Ca⟩ := TauCeti.nonempty_denseCompactification_of_isAffine ((Vx a).ι ≫ f)
        let eSing : (⨆ x ∈ ({a} : Finset X), Vx x).toScheme ≅ (Vx a).toScheme := X.isoOfEq hsing
        let Csing : DenseCompactification ((⨆ x ∈ ({a} : Finset X), Vx x).ι ≫ f) :=
          ⟨Compactification.ofHom (eSing.hom ≫ Ca.obj.j) Ca.obj.p (by
            rw [Category.assoc, Ca.obj.obj.ι_π, Scheme.isoOfEq_hom_ι_assoc]),
            by
              rw [denseCompactificationProperty_iff]
              change IsSchemeTheoreticallyDominant (eSing.hom ≫ Ca.obj.j)
              infer_instance⟩
        exact ⟨Csing⟩
  have ht_ne : t.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨a, ha, -⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact ⟨a, ha⟩
  obtain ⟨Ct⟩ := hind t ht_ne
  have htop : (⨆ x ∈ t, Vx x) = ⊤ := by
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨a, Opens.mem_iSup.mpr ⟨ha, hxa⟩⟩
  let eTop : X ≅ (⨆ x ∈ t, Vx x).toScheme := (Scheme.topIso X).symm ≪≫ (X.isoOfEq htop).symm
  refine ⟨⟨Compactification.ofHom (eTop.hom ≫ Ct.obj.j) Ct.obj.p ?_, ?_⟩⟩
  · rw [Category.assoc, Ct.obj.obj.ι_π]
    dsimp only [eTop, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, Scheme.isoOfEq_inv_ι_assoc, ← Scheme.topIso_hom, Iso.inv_hom_id_assoc]
  · rw [denseCompactificationProperty_iff]
    change IsSchemeTheoreticallyDominant (eTop.hom ≫ Ct.obj.j)
    infer_instance

end NagataNoetherian

end AlgebraicGeometry.NonarchimedeanMongeAmpere
