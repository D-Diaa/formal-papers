/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.Compactification.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic

import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import PaperLib.AlgebraicGeometry.Compactification.Boundary
import PaperLib.AlgebraicGeometry.Compactification.BoundaryBlowup
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Blowup.Separation
import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty
import TauCeti.AlgebraicGeometry.Compactification.Refinement

/-!
# Boundary Separation for Gluing Two Dense Compactifications

This module develops properness, dominance, blowup-restriction, and fiber-product open-subscheme
utilities together with Step 1 of Deligne's and Lütkebohmert's proofs of Noetherian Nagata
compactification (Stacks Project Tag 0F41): given two nonempty opens `U₁, U₂ ⊆ X` of an integral
separated locally-of-finite-type `S`-scheme `X` over a compact locally Noetherian base `S`
equipped with schematically dense compactifications `C₁` of `U₁ ⟶ S` and `C₂` of `U₂ ⟶ S`, we
construct an integral compact locally Noetherian proper `S`-scheme `P₀'` dominating `C₁` and `C₂`
together with an open cover `W₁ ⊔ W₂ = ⊤` separating the two partial interiors and turning the
cross-restrictions `(W₂.ι ≫ g₁) ∣_ U₁` and `(W₁.ι ≫ g₂) ∣_ U₂` into open immersions.

## Main definitions

* `PaperLib.AlgebraicGeometry.pullbackOpensIso`: canonical isomorphism identifying the fiber
  product `pullback (U₁.ι ≫ p₁) (U₂.ι ≫ p₂)` of two open subschemes with the intersection
  `pullback.fst p₁ p₂ ⁻¹ᵁ U₁ ⊓ pullback.snd p₁ p₂ ⁻¹ᵁ U₂` inside `pullback p₁ p₂`.

## Main results

* `PaperLib.AlgebraicGeometry.isProper_of_comp_surjective`,
  `PaperLib.AlgebraicGeometry.isProper_blowupToBase_of_isLocallyNoetherian`,
  `PaperLib.AlgebraicGeometry.isIso_blowupToBase_restrict_of_isEffectiveCartier_comap`,
  `PaperLib.AlgebraicGeometry.isSeparated_of_isSeparated_hom`,
  `PaperLib.AlgebraicGeometry.compactSpace_of_quasiCompact`,
  `PaperLib.AlgebraicGeometry.compactSpace_opens_of_isLocallyNoetherian`,
  `PaperLib.AlgebraicGeometry.noetherianSpace_of_isLocallyNoetherian_compact`,
  `PaperLib.AlgebraicGeometry.surjective_of_isProper_of_isDominant`,
  `PaperLib.AlgebraicGeometry.surjective_of_isProper_of_isIntegral`:
  properness, compactness, Noetherianness, and blowup-restriction utilities.
* `PaperLib.AlgebraicGeometry.preimage_opensRange_eq_and_isIso_restrict`,
  `PaperLib.AlgebraicGeometry.isIso_morphismRestrict_of_section`,
  `PaperLib.AlgebraicGeometry.preimage_le_range_of_proper_section`,
  `PaperLib.AlgebraicGeometry.isClosedImmersion_lift_inf`:
  section-based restriction isomorphisms and diagonal closed immersions for separated morphisms.
* `PaperLib.AlgebraicGeometry.exists_separated_common_domination`: boundary separation of two
  dense compactifications on nonempty opens `U₁, U₂ ⊆ X` over a compact locally Noetherian base.

## References

* M. Nagata, *Imbedding of an abstract variety in a complete variety*, J. Math. Kyoto Univ. 2
  (1962), 1–10. DOI: 10.1215/kjm/1250524969.
* M. Nagata, *A generalization of the imbedding problem of an abstract variety in a complete
  variety*, J. Math. Kyoto Univ. 3 (1963), 89–102. DOI: 10.1215/kjm/1250524859.
* W. Lütkebohmert, *On compactification of schemes*, Manuscripta Math. 80 (1993), 95–111.
  DOI: 10.1007/BF03026540.
* B. Conrad, M. Lieblich, and M. Olsson, *Nagata compactification for algebraic spaces*,
  J. Inst. Math. Jussieu 11 (2012), 747–814. DOI: 10.1017/S1474748011000223.
* The Stacks Project, Section 38.33, *Nagata compactification*, Tag 0F41.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData TauCeti

universe u

namespace PaperLib.AlgebraicGeometry

/-! ### Private Helpers -/

private lemma comp_apply_eq {X Y Z : Scheme.{u}} {f₁ : X ⟶ Y} {f₂ : Y ⟶ Z} {g : X ⟶ Z}
    (h : f₁ ≫ f₂ = g) (x : X) : f₂ (f₁ x) = g x := by
  rw [← Scheme.Hom.comp_apply, h]

private lemma comp_apply_eq_comp {X Y₁ Y₂ Z : Scheme.{u}}
    {f₁ : X ⟶ Y₁} {f₂ : Y₁ ⟶ Z} {g₁ : X ⟶ Y₂} {g₂ : Y₂ ⟶ Z}
    (h : f₁ ≫ f₂ = g₁ ≫ g₂) (x : X) : f₂ (f₁ x) = g₂ (g₁ x) := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h]

private lemma isIntegral_of_dominant {W X : Scheme.{u}} (ι : W ⟶ X)
    [IsSchemeTheoreticallyDominant ι] [QuasiCompact ι] [IsIntegral W] : IsIntegral X := by
  have hirr : IrreducibleSpace X :=
    { toPreirreducibleSpace := ⟨by
        have hd : DenseRange ι := IsDominant.denseRange (f := ι)
        rw [← hd.closure_range, ← Set.image_univ]
        exact (PreirreducibleSpace.isPreirreducible_univ.image _ ι.continuous.continuousOn).closure⟩
      toNonempty := Nonempty.map ι inferInstance }
  have hred : IsReduced X := IsSchemeTheoreticallyDominant.isReduced ι
  exact isIntegral_of_irreducibleSpace_of_isReduced X

private lemma isOpenImmersion_restrict_of_inf_eq_opensRange
    {U₁₂ P₀' X₁ : Scheme.{u}} {g : P₀' ⟶ X₁} {j₀' : U₁₂ ⟶ P₀'} [IsOpenImmersion j₀']
    {W : P₀'.Opens} {U : X₁.Opens}
    (hinf : W ⊓ g ⁻¹ᵁ U = j₀'.opensRange)
    (hcomp : IsOpenImmersion (j₀' ≫ g)) :
    IsOpenImmersion ((W.ι ≫ g) ∣_ U) := by
  have hj_sub : j₀'.opensRange ≤ W := by rw [← hinf]; exact inf_le_left
  let jW : U₁₂ ⟶ W.toScheme :=
    IsOpenImmersion.lift W.ι j₀' (by rw [Scheme.Opens.range_ι]; exact hj_sub)
  have hjW : jW ≫ W.ι = j₀' := IsOpenImmersion.lift_fac _ _ _
  have hrange : Set.range jW ⊆ Set.range ((W.ι ≫ g) ⁻¹ᵁ U).ι := by
    rintro _ ⟨u, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hmem : j₀' u ∈ W ⊓ g ⁻¹ᵁ U := hinf.symm ▸ ⟨u, rfl⟩
    change (W.ι ≫ g) (jW u) ∈ U
    rw [← Scheme.Hom.comp_apply, ← Category.assoc, hjW, Scheme.Hom.comp_apply]
    exact hmem.2
  let α : U₁₂ ⟶ ((W.ι ≫ g) ⁻¹ᵁ U).toScheme :=
    IsOpenImmersion.lift ((W.ι ≫ g) ⁻¹ᵁ U).ι jW hrange
  have hα_ι : α ≫ ((W.ι ≫ g) ⁻¹ᵁ U).ι ≫ W.ι = j₀' := by
    rw [← Category.assoc, IsOpenImmersion.lift_fac, hjW]
  have _ : IsOpenImmersion α := by
    have _ : IsOpenImmersion (α ≫ ((W.ι ≫ g) ⁻¹ᵁ U).ι ≫ W.ι) := hα_ι.symm ▸ inferInstance
    exact IsOpenImmersion.of_comp α (((W.ι ≫ g) ⁻¹ᵁ U).ι ≫ W.ι)
  have hα_surj : Surjective α := ⟨fun x ↦ by
    obtain ⟨u, hu⟩ : W.ι x.1 ∈ j₀'.opensRange := hinf ▸ ⟨x.1.2, x.2⟩
    refine ⟨u, (((W.ι ≫ g) ⁻¹ᵁ U).ι ≫ W.ι).isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hα_ι]
    exact hu⟩
  have _ : IsIso α := (isIso_iff_isOpenImmersion_and_surjective α).mpr ⟨inferInstance, hα_surj⟩
  have hcomp_eq : (α ≫ ((W.ι ≫ g) ∣_ U)) ≫ U.ι = j₀' ≫ g := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, ← Category.assoc,
      Category.assoc α, hα_ι]
  have hres_open : IsOpenImmersion (α ≫ ((W.ι ≫ g) ∣_ U)) := by
    have _ : IsOpenImmersion ((α ≫ ((W.ι ≫ g) ∣_ U)) ≫ U.ι) := hcomp_eq.symm ▸ hcomp
    exact IsOpenImmersion.of_comp _ U.ι
  rw [show (W.ι ≫ g) ∣_ U = inv α ≫ (α ≫ ((W.ι ≫ g) ∣_ U)) by rw [IsIso.inv_hom_id_assoc]]
  exact @IsOpenImmersion.comp _ _ _ _ _ inferInstance hres_open

/-! ### Section 1: Topological, Properness, Dominance, and Blowup Utilities -/

section Preliminaries

/-- The generic point of an irreducible scheme belongs to every nonempty open subscheme. -/
theorem genericPoint_mem_of_nonempty {X : Scheme.{u}} [IrreducibleSpace X]
    (U : X.Opens) [Nonempty U] : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)

/-- Two nonempty open subschemes of an irreducible scheme have nonempty intersection. -/
theorem nonempty_inf_of_irreducible {X : Scheme.{u}} [IrreducibleSpace X]
    (U₁ U₂ : X.Opens) [Nonempty U₁] [Nonempty U₂] : Nonempty (U₁ ⊓ U₂ : X.Opens) :=
  ⟨⟨genericPoint X, genericPoint_mem_of_nonempty U₁, genericPoint_mem_of_nonempty U₂⟩⟩

/-- Any open immersion from a nonempty scheme into an irreducible scheme is dominant. -/
theorem isDominant_of_isOpenImmersion_of_nonempty {X Y : Scheme.{u}}
    [IrreducibleSpace Y] [Nonempty X] (f : X ⟶ Y) [IsOpenImmersion f] : IsDominant f := by
  refine ⟨?_⟩
  exact f.isOpenEmbedding.isOpen_range.dense ⟨f (Classical.arbitrary X), ⟨_, rfl⟩⟩

/-- If `f ≫ g` is dominant, then `g` is dominant. -/
theorem isDominant_of_comp_left {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsDominant (f ≫ g)] : IsDominant g :=
  ⟨(f ≫ g).denseRange.mono (by rintro _ ⟨x, rfl⟩; exact ⟨f x, rfl⟩)⟩

/-- Any open immersion from a nonempty scheme into an integral scheme is scheme-theoretically
dominant. -/
theorem isSchemeTheoreticallyDominant_of_isOpenImmersion_of_isIntegral {X Y : Scheme.{u}}
    [IsIntegral Y] [Nonempty X] (f : X ⟶ Y) [IsOpenImmersion f] :
    IsSchemeTheoreticallyDominant f := by
  have _ : IsDominant f := isDominant_of_isOpenImmersion_of_nonempty f
  exact IsSchemeTheoreticallyDominant.of_isDominant f

/-- If `f` is surjective, `f ≫ g` is proper, and `g` is separated and locally of finite type,
then `g` is proper. -/
theorem isProper_of_comp_surjective {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Surjective f] [IsProper (f ≫ g)] [IsSeparated g] [LocallyOfFiniteType g] : IsProper g :=
  have _ : UniversallyClosed g := UniversallyClosed.of_comp_surjective f g
  ⟨⟩

/-- On a locally Noetherian scheme, the blowup along any ideal sheaf is proper. -/
theorem isProper_blowupToBase_of_isLocallyNoetherian {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) : IsProper I.blowupToBase :=
  I.isProper_blowupToBase fun U ↦ by
    have _ := IsLocallyNoetherian.component_noetherian U
    exact IsNoetherian.noetherian _

/-- If `I` restricts to an effective Cartier divisor on an open `U`, then `I.blowupToBase ∣_ U`
is an isomorphism. -/
theorem isIso_blowupToBase_restrict_of_isEffectiveCartier_comap {X : Scheme.{u}}
    (I : X.IdealSheafData) (U : X.Opens) (hU : (I.comap U.ι).IsEffectiveCartier) :
    IsIso (I.blowupToBase ∣_ U) := by
  have _ : IsIso (I.comap U.ι).blowupToBase :=
    (I.comap U.ι).isIso_blowupToBase_iff.mpr hU
  have hrange : (I.blowupMap U.ι).opensRange = I.blowupToBase ⁻¹ᵁ U := by
    rw [Scheme.IdealSheafData.opensRange_blowupMap, Scheme.Opens.opensRange_ι]
  let e : (I.comap U.ι).blowup ≅ (I.blowupToBase ⁻¹ᵁ U).toScheme :=
    IsOpenImmersion.isoOfRangeEq (I.blowupMap U.ι) (I.blowupToBase ⁻¹ᵁ U).ι
      (by rw [← Scheme.Hom.coe_opensRange, hrange, Scheme.Opens.range_ι])
  have hfac : e.hom ≫ (I.blowupToBase ∣_ U) = (I.comap U.ι).blowupToBase := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι,
      IsOpenImmersion.isoOfRangeEq_hom_fac_assoc, Scheme.IdealSheafData.blowupMap_blowupToBase]
  have hres : I.blowupToBase ∣_ U = e.inv ≫ (I.comap U.ι).blowupToBase := by
    rw [← hfac, Iso.inv_hom_id_assoc]
  rw [hres]
  infer_instance

/-- A separated scheme over a separated scheme is absolutely separated. -/
theorem isSeparated_of_isSeparated_hom {X S : Scheme.{u}} [S.IsSeparated] (f : X ⟶ S)
    [IsSeparated f] : X.IsSeparated :=
  ⟨by
    rw [show terminal.from X = f ≫ terminal.from S from terminal.hom_ext _ _]
    infer_instance⟩

/-- A scheme admitting a quasi-compact morphism to a compact scheme is compact. -/
theorem compactSpace_of_quasiCompact {X S : Scheme.{u}} [CompactSpace S] (f : X ⟶ S)
    [QuasiCompact f] : CompactSpace X := by
  rw [← isCompact_univ_iff]
  have h := QuasiCompact.isCompact_preimage (f := f) Set.univ isOpen_univ isCompact_univ
  simpa using h

/-- A compact locally Noetherian scheme has a Noetherian underlying topological space. -/
theorem noetherianSpace_of_isLocallyNoetherian_compact {X : Scheme.{u}}
    [IsLocallyNoetherian X] [CompactSpace X] : NoetherianSpace X := by
  have _ : IsNoetherian X := ⟨⟩
  infer_instance

/-- An open subscheme of a compact locally Noetherian scheme is compact. -/
theorem compactSpace_opens_of_isLocallyNoetherian {X : Scheme.{u}} [IsLocallyNoetherian X]
    [CompactSpace X] (U : X.Opens) : CompactSpace U.toScheme := by
  have _ : NoetherianSpace X := noetherianSpace_of_isLocallyNoetherian_compact
  have _ : NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  exact NoetherianSpace.compactSpace U.toScheme

/-- A proper dominant morphism of schemes is surjective on underlying points. -/
theorem surjective_of_isProper_of_isDominant {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsProper f] [IsDominant f] : Function.Surjective f := by
  rw [← Set.range_eq_univ]
  exact Set.univ_subset_iff.mp
    (f.denseRange.closure_eq ▸ f.isClosedMap.isClosed_range.closure_subset_iff.mpr subset_rfl)

/-- A proper morphism into an integral scheme whose range contains a nonempty open is surjective. -/
theorem surjective_of_isProper_of_isIntegral {X Y : Scheme.{u}} [IsIntegral Y]
    (f : X ⟶ Y) [IsProper f] (U : Y.Opens) (hUne : (U : Set Y).Nonempty)
    (hsub : (U : Set Y) ⊆ Set.range f) : Surjective f := by
  have hdense : DenseRange f :=
    dense_iff_inter_open.mpr fun V hV hVne ↦ by
      obtain ⟨y, -, hyU, hyV⟩ := PreirreducibleSpace.isPreirreducible_univ (X := Y) U V
        U.isOpen hV (by simpa using hUne) (by simpa using hVne)
      exact ⟨y, hyV, hsub hyU⟩
  have _ : IsDominant f := ⟨hdense⟩
  exact Surjective.of_universallyClosed_of_isDominant f

end Preliminaries

/-! ### Section 2: Open-Subscheme Pullbacks, Sections, and Diagonal Closed Immersions -/

section PullbackAndSections

/-- Isomorphism between the fiber product of two open subschemes over `S` and the corresponding
intersection of preimages in the ambient fiber product. -/
def pullbackOpensIso {X₁ X₂ S : Scheme.{u}} (p₁ : X₁ ⟶ S) (p₂ : X₂ ⟶ S)
    (U₁ : X₁.Opens) (U₂ : X₂.Opens) :
    pullback (U₁.ι ≫ p₁) (U₂.ι ≫ p₂) ≅
      (pullback.fst p₁ p₂ ⁻¹ᵁ U₁ ⊓ pullback.snd p₁ p₂ ⁻¹ᵁ U₂).toScheme := by
  let Q : (pullback p₁ p₂).Opens := pullback.fst p₁ p₂ ⁻¹ᵁ U₁ ⊓ pullback.snd p₁ p₂ ⁻¹ᵁ U₂
  let α : pullback (U₁.ι ≫ p₁) (U₂.ι ≫ p₂) ⟶ pullback p₁ p₂ :=
    pullback.map (U₁.ι ≫ p₁) (U₂.ι ≫ p₂) p₁ p₂ U₁.ι U₂.ι (𝟙 S) (by simp) (by simp)
  have hα_fst : α ≫ pullback.fst p₁ p₂ = pullback.fst (U₁.ι ≫ p₁) (U₂.ι ≫ p₂) ≫ U₁.ι :=
    pullback.lift_fst _ _ _
  have hα_snd : α ≫ pullback.snd p₁ p₂ = pullback.snd (U₁.ι ≫ p₁) (U₂.ι ≫ p₂) ≫ U₂.ι :=
    pullback.lift_snd _ _ _
  have hα_range : Set.range α ⊆ Set.range Q.ι := by
    rintro _ ⟨q, rfl⟩
    rw [Scheme.Opens.range_ι]
    refine ⟨?_, ?_⟩
    · change pullback.fst p₁ p₂ (α q) ∈ U₁
      rw [← Scheme.Hom.comp_apply, hα_fst, Scheme.Hom.comp_apply]
      exact (pullback.fst (U₁.ι ≫ p₁) (U₂.ι ≫ p₂) q).2
    · change pullback.snd p₁ p₂ (α q) ∈ U₂
      rw [← Scheme.Hom.comp_apply, hα_snd, Scheme.Hom.comp_apply]
      exact (pullback.snd (U₁.ι ≫ p₁) (U₂.ι ≫ p₂) q).2
  let toQ : pullback (U₁.ι ≫ p₁) (U₂.ι ≫ p₂) ⟶ Q.toScheme :=
    IsOpenImmersion.lift Q.ι α hα_range
  have hQ1 : Set.range (Q.ι ≫ pullback.fst p₁ p₂) ⊆ Set.range U₁.ι := by
    rintro _ ⟨q, rfl⟩; rw [Scheme.Opens.range_ι]; exact q.2.1
  have hQ2 : Set.range (Q.ι ≫ pullback.snd p₁ p₂) ⊆ Set.range U₂.ι := by
    rintro _ ⟨q, rfl⟩; rw [Scheme.Opens.range_ι]; exact q.2.2
  let q1 : Q.toScheme ⟶ U₁.toScheme := IsOpenImmersion.lift U₁.ι (Q.ι ≫ pullback.fst p₁ p₂) hQ1
  let q2 : Q.toScheme ⟶ U₂.toScheme := IsOpenImmersion.lift U₂.ι (Q.ι ≫ pullback.snd p₁ p₂) hQ2
  have hq12 : q1 ≫ U₁.ι ≫ p₁ = q2 ≫ U₂.ι ≫ p₂ := by
    rw [← Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc, IsOpenImmersion.lift_fac,
      Category.assoc, Category.assoc, pullback.condition]
  let fromQ : Q.toScheme ⟶ pullback (U₁.ι ≫ p₁) (U₂.ι ≫ p₂) := pullback.lift q1 q2 hq12
  refine ⟨toQ, fromQ, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [← cancel_mono U₁.ι, Category.id_comp, Category.assoc, Category.assoc]
      simp only [fromQ, pullback.lift_fst_assoc, q1, IsOpenImmersion.lift_fac, toQ,
        IsOpenImmersion.lift_fac_assoc, hα_fst]
    · rw [← cancel_mono U₂.ι, Category.id_comp, Category.assoc, Category.assoc]
      simp only [fromQ, pullback.lift_snd_assoc, q2, IsOpenImmersion.lift_fac, toQ,
        IsOpenImmersion.lift_fac_assoc, hα_snd]
  · rw [← cancel_mono Q.ι, Category.id_comp, Category.assoc, IsOpenImmersion.lift_fac]
    apply pullback.hom_ext
    · rw [Category.assoc, hα_fst]
      simp only [fromQ, pullback.lift_fst_assoc, q1, IsOpenImmersion.lift_fac]
    · rw [Category.assoc, hα_snd]
      simp only [fromQ, pullback.lift_snd_assoc, q2, IsOpenImmersion.lift_fac]

/-- Composing `(pullbackOpensIso p₁ p₂ U₁ U₂).hom` with the open immersion into `pullback p₁ p₂`
recovers the canonical morphism `pullback.map` induced by `U₁.ι` and `U₂.ι`. -/
@[reassoc (attr := simp)]
theorem pullbackOpensIso_hom_ι {X₁ X₂ S : Scheme.{u}} (p₁ : X₁ ⟶ S) (p₂ : X₂ ⟶ S)
    (U₁ : X₁.Opens) (U₂ : X₂.Opens) :
    (pullbackOpensIso p₁ p₂ U₁ U₂).hom ≫
        (pullback.fst p₁ p₂ ⁻¹ᵁ U₁ ⊓ pullback.snd p₁ p₂ ⁻¹ᵁ U₂).ι =
      pullback.map (U₁.ι ≫ p₁) (U₂.ι ≫ p₂) p₁ p₂ U₁.ι U₂.ι (𝟙 S) (by simp) (by simp) :=
  IsOpenImmersion.lift_fac _ _ _

/-- If `X` is integral, `r : X ⟶ Y` is separated, and `U : X.Opens` is nonempty with `U.ι ≫ r` an
open immersion, then letting `Ω := (U.ι ≫ r).opensRange`, we have `r ⁻¹ᵁ Ω = U` and `r ∣_ Ω` is
an isomorphism. -/
theorem preimage_opensRange_eq_and_isIso_restrict {X Y : Scheme.{u}} [IsIntegral X]
    (r : X ⟶ Y) [IsSeparated r] (U : X.Opens) (hUne : (U : Set X).Nonempty)
    [IsOpenImmersion (U.ι ≫ r)] :
    r ⁻¹ᵁ (U.ι ≫ r).opensRange = U ∧ IsIso (r ∣_ (U.ι ≫ r).opensRange) := by
  let Ω : Y.Opens := (U.ι ≫ r).opensRange
  have hUle : U ≤ r ⁻¹ᵁ Ω := fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩
  have _ : Nonempty (r ⁻¹ᵁ Ω) := (hUne.mono hUle).to_subtype
  have _ : IsIntegral (r ⁻¹ᵁ Ω).toScheme := isIntegral_of_isOpenImmersion (r ⁻¹ᵁ Ω).ι
  let e : U.toScheme ≅ Ω.toScheme :=
    IsOpenImmersion.isoOfRangeEq (U.ι ≫ r) Ω.ι (by simp [Ω])
  let s : Ω.toScheme ⟶ (r ⁻¹ᵁ Ω).toScheme := e.inv ≫ X.homOfLE hUle
  have hsr : s ≫ (r ∣_ Ω) = 𝟙 Ω.toScheme := by
    rw [← cancel_mono Ω.ι, Category.id_comp, Category.assoc, morphismRestrict_ι]
    dsimp only [s]
    rw [Category.assoc, Scheme.homOfLE_ι_assoc,
      ← IsOpenImmersion.isoOfRangeEq_hom_fac (U.ι ≫ r) Ω.ι (by simp [Ω]), Iso.inv_hom_id_assoc]
  have _ : IsSeparated (r ∣_ Ω) :=
    IsZariskiLocalAtTarget.restrict (P := @IsSeparated) inferInstance Ω
  have _ : IsClosedImmersion (s ≫ (r ∣_ Ω)) := by rw [hsr]; infer_instance
  have _ : IsClosedImmersion s := IsClosedImmersion.of_comp s (r ∣_ Ω)
  have _ : Nonempty Ω := by
    obtain ⟨x, hx⟩ := hUne
    exact ⟨e.hom ⟨x, hx⟩⟩
  have _ : IsSchemeTheoreticallyDominant s :=
    isSchemeTheoreticallyDominant_of_isOpenImmersion_of_isIntegral s
  have _ : IsIso s := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr s.ker_eq_bot
  have hiso_r : IsIso (r ∣_ Ω) := by
    have hr_eq : r ∣_ Ω = inv s := by
      rw [← IsIso.eq_inv_comp] at hsr
      exact hsr.trans (Category.comp_id _)
    rw [hr_eq]
    infer_instance
  have hpre : r ⁻¹ᵁ Ω = U := by
    refine le_antisymm ?_ hUle
    intro x hx
    let x₀ : (r ⁻¹ᵁ Ω).toScheme := ⟨x, hx⟩
    obtain ⟨ω, hω⟩ := s.surjective x₀
    have h1 : (r ⁻¹ᵁ Ω).ι (s ω) = (r ⁻¹ᵁ Ω).ι x₀ := congrArg (fun z ↦ (r ⁻¹ᵁ Ω).ι z) hω
    have h2 : (r ⁻¹ᵁ Ω).ι (s ω) = U.ι (e.inv ω) := by
      have hcomp : s ≫ (r ⁻¹ᵁ Ω).ι = e.inv ≫ U.ι := by
        dsimp only [s]; rw [Category.assoc, Scheme.homOfLE_ι]
      exact comp_apply_eq_comp hcomp ω
    have hx' : x = U.ι (e.inv ω) := h1.symm.trans h2
    rw [hx']
    exact (e.inv ω).2
  exact ⟨hpre, hiso_r⟩

/-- Restriction of a separated morphism `g : X ⟶ Y` (from an integral scheme `X`) to an open
subscheme `V` of the target is an isomorphism when it admits a section `s : V ⟶ X` agreeing with
a nonempty open `jW : W ⟶ X` over `V`. -/
theorem isIso_morphismRestrict_of_section {X Y : Scheme.{u}}
    [IsIntegral X] (g : X ⟶ Y) [IsSeparated g] (V : Y.Opens) [Nonempty (g ⁻¹ᵁ V)]
    (s : V.toScheme ⟶ X) (hsg : s ≫ g = V.ι)
    {W : Scheme.{u}} [Nonempty W] (jW : W ⟶ X) [IsOpenImmersion jW]
    (hjW_V : Set.range (jW ≫ g) ⊆ Set.range V.ι)
    (hjW_s : IsOpenImmersion.lift V.ι (jW ≫ g) hjW_V ≫ s = jW) :
    IsIso (g ∣_ V) := by
  have hrange : Set.range s ⊆ Set.range (g ⁻¹ᵁ V).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨v, rfl⟩
    change g (s v) ∈ V
    rw [comp_apply_eq hsg v]
    exact v.2
  let s' : V.toScheme ⟶ (g ⁻¹ᵁ V).toScheme := IsOpenImmersion.lift (g ⁻¹ᵁ V).ι s hrange
  have hs' : s' ≫ (g ⁻¹ᵁ V).ι = s := IsOpenImmersion.lift_fac _ _ _
  have h1 : s' ≫ (g ∣_ V) = 𝟙 V.toScheme := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hs', hsg, Category.id_comp]
  have hjW_pre : Set.range jW ⊆ Set.range (g ⁻¹ᵁ V).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    have hmem : (jW ≫ g) w ∈ Set.range V.ι := hjW_V ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι] at hmem
    exact hmem
  let jW' : W ⟶ (g ⁻¹ᵁ V).toScheme := IsOpenImmersion.lift (g ⁻¹ᵁ V).ι jW hjW_pre
  have hjW' : jW' ≫ (g ⁻¹ᵁ V).ι = jW := IsOpenImmersion.lift_fac _ _ _
  have _ : IsOpenImmersion (jW' ≫ (g ⁻¹ᵁ V).ι) := hjW'.symm ▸ inferInstance
  have _ : IsOpenImmersion jW' := IsOpenImmersion.of_comp jW' (g ⁻¹ᵁ V).ι
  have _ : IsIntegral (g ⁻¹ᵁ V).toScheme := isIntegral_of_isOpenImmersion (g ⁻¹ᵁ V).ι
  have _ : IsSchemeTheoreticallyDominant jW' :=
    isSchemeTheoreticallyDominant_of_isOpenImmersion_of_isIntegral jW'
  have hfac : jW' ≫ (g ∣_ V) = IsOpenImmersion.lift V.ι (jW ≫ g) hjW_V := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hjW', IsOpenImmersion.lift_fac]
  have h2 : (g ∣_ V) ≫ s' = 𝟙 (g ⁻¹ᵁ V).toScheme := by
    refine ext_of_isSchemeTheoreticallyDominant jW' (g ∣_ V) ?_ ?_
    · rw [Category.assoc, h1, Category.comp_id, Category.id_comp]
    · apply (cancel_mono (g ⁻¹ᵁ V).ι).mp
      rw [Category.comp_id, Category.assoc, Category.assoc, hs', ← Category.assoc jW', hfac,
        hjW_s, hjW']
  exact ⟨⟨s', h2, h1⟩⟩

/-- If `a : R ⟶ P` is separated from an integral scheme `R`, `s : Ω ⟶ R` satisfies
`s ≫ a = h ≫ W.ι` with `h : Ω ⟶ W` proper, and a nonempty open `jU : U ⟶ R` factors through `s`,
then `a ⁻¹ᵁ W ⊆ Set.range s`. -/
theorem preimage_le_range_of_proper_section {R P : Scheme.{u}} [IsIntegral R]
    (a : R ⟶ P) [IsSeparated a] (W : P.Opens) {Ω : Scheme.{u}}
    (s : Ω ⟶ R) (h : Ω ⟶ W.toScheme) [IsProper h] (hsa : s ≫ a = h ≫ W.ι)
    {U : Scheme.{u}} [Nonempty U] (jU : U ⟶ R) [IsOpenImmersion jU]
    (hjU_range : Set.range jU ⊆ Set.range s) :
    (a ⁻¹ᵁ W : Set R) ⊆ Set.range s := by
  have hsr : Set.range s ⊆ Set.range (a ⁻¹ᵁ W).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    change a (s w) ∈ W
    rw [comp_apply_eq_comp hsa w]
    exact (h w).2
  let t : Ω ⟶ (a ⁻¹ᵁ W).toScheme := IsOpenImmersion.lift (a ⁻¹ᵁ W).ι s hsr
  have ht : t ≫ (a ⁻¹ᵁ W).ι = s := IsOpenImmersion.lift_fac _ _ _
  have hta : t ≫ (a ∣_ W) = h := by
    apply (cancel_mono W.ι).mp
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, ht, hsa]
  have _ : IsProper (t ≫ (a ∣_ W)) := hta.symm ▸ inferInstance
  have _ : IsProper t := IsProper.of_comp t (a ∣_ W)
  have hclosed : IsClosed (Set.range t) := t.isClosedMap.isClosed_range
  have hjU_pre : Set.range jU ⊆ Set.range (a ⁻¹ᵁ W).ι := hjU_range.trans hsr
  let jU' : U ⟶ (a ⁻¹ᵁ W).toScheme := IsOpenImmersion.lift (a ⁻¹ᵁ W).ι jU hjU_pre
  have hjU' : jU' ≫ (a ⁻¹ᵁ W).ι = jU := IsOpenImmersion.lift_fac _ _ _
  have _ : IsOpenImmersion (jU' ≫ (a ⁻¹ᵁ W).ι) := hjU'.symm ▸ inferInstance
  have _ : IsOpenImmersion jU' := IsOpenImmersion.of_comp jU' (a ⁻¹ᵁ W).ι
  have _ : Nonempty (a ⁻¹ᵁ W) := ⟨jU' (Classical.arbitrary U)⟩
  have _ : IsIntegral (a ⁻¹ᵁ W).toScheme := isIntegral_of_isOpenImmersion (a ⁻¹ᵁ W).ι
  have _ : IsDominant jU' := isDominant_of_isOpenImmersion_of_nonempty jU'
  have hsub : Set.range jU' ⊆ Set.range t := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨w, hw⟩ := hjU_range ⟨u, rfl⟩
    refine ⟨w, Subtype.ext ?_⟩
    exact (comp_apply_eq ht w).trans (hw.trans (comp_apply_eq hjU' u).symm)
  have hsurj : Set.range t = Set.univ :=
    Set.univ_subset_iff.mp (jU'.denseRange.closure_eq ▸ hclosed.closure_subset_iff.mpr hsub)
  intro r hr
  obtain ⟨w, hw⟩ := Set.eq_univ_iff_forall.mp hsurj ⟨r, hr⟩
  exact ⟨w, (comp_apply_eq ht w).symm.trans (congrArg Subtype.val hw)⟩

/-- For two opens `U₁, U₂` of a separated `S`-scheme `X`, the diagonal embedding
`U₁ ⊓ U₂ ⟶ U₁ ×_S U₂` is a closed immersion. -/
theorem isClosedImmersion_lift_inf {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    (U₁ U₂ : X.Opens) :
    IsClosedImmersion (pullback.lift (X.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
      (X.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂))
      (by simp [← Category.assoc]) :
      (U₁ ⊓ U₂ : X.Opens).toScheme ⟶ pullback (U₁.ι ≫ f) (U₂.ι ≫ f)) := by
  let U₁₂ : X.Opens := U₁ ⊓ U₂
  let i₁ : U₁₂.toScheme ⟶ U₁.toScheme := X.homOfLE inf_le_left
  let i₂ : U₁₂.toScheme ⟶ U₂.toScheme := X.homOfLE inf_le_right
  let δ : U₁₂.toScheme ⟶ pullback (U₁.ι ≫ f) (U₂.ι ≫ f) :=
    pullback.lift i₁ i₂ (by simp [i₁, i₂])
  let μ : pullback (U₁.ι ≫ f) (U₂.ι ≫ f) ⟶ pullback f f :=
    pullback.map (U₁.ι ≫ f) (U₂.ι ≫ f) f f U₁.ι U₂.ι (𝟙 S)
      (by rw [Category.comp_id]) (by rw [Category.comp_id])
  have hsq : U₁₂.ι ≫ pullback.diagonal f = δ ≫ μ := by
    apply pullback.hom_ext
    · simp [δ, μ, i₁]
    · simp [δ, μ, i₂]
  have hpb : IsPullback U₁₂.ι δ (pullback.diagonal f) μ := by
    refine IsPullback.of_isLimit (c := PullbackCone.mk U₁₂.ι δ hsq)
      (PullbackCone.IsLimit.mk hsq (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_)
        (fun s m hm₁ _ ↦ ?_))
    · have hs1 : s.snd ≫ pullback.fst (U₁.ι ≫ f) (U₂.ι ≫ f) ≫ U₁.ι = s.fst := by
        have h := congrArg (· ≫ pullback.fst f f) s.condition
        simpa [μ, Category.assoc] using h.symm
      have hs2 : s.snd ≫ pullback.snd (U₁.ι ≫ f) (U₂.ι ≫ f) ≫ U₂.ι = s.fst := by
        have h := congrArg (· ≫ pullback.snd f f) s.condition
        simpa [μ, Category.assoc] using h.symm
      have hrange : Set.range s.fst ⊆ Set.range U₁₂.ι := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨t, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [← comp_apply_eq hs1 t]
          exact (pullback.fst (U₁.ι ≫ f) (U₂.ι ≫ f) (s.snd t)).2
        · rw [← comp_apply_eq hs2 t]
          exact (pullback.snd (U₁.ι ≫ f) (U₂.ι ≫ f) (s.snd t)).2
      exact IsOpenImmersion.lift U₁₂.ι s.fst hrange
    · exact IsOpenImmersion.lift_fac _ _ _
    · apply pullback.hom_ext
      · apply (cancel_mono U₁.ι).mp
        simp only [δ, i₁, Category.assoc, pullback.lift_fst_assoc, Scheme.homOfLE_ι,
          IsOpenImmersion.lift_fac]
        have h := congrArg (· ≫ pullback.fst f f) s.condition
        simpa [μ, Category.assoc] using h
      · apply (cancel_mono U₂.ι).mp
        simp only [δ, i₂, Category.assoc, pullback.lift_snd_assoc, Scheme.homOfLE_ι,
          IsOpenImmersion.lift_fac]
        have h := congrArg (· ≫ pullback.snd f f) s.condition
        simpa [μ, Category.assoc] using h
    · apply (cancel_mono U₁₂.ι).mp
      exact hm₁.trans (IsOpenImmersion.lift_fac _ _ _).symm
  exact MorphismProperty.of_isPullback hpb (inferInstance : IsClosedImmersion (pullback.diagonal f))

end PullbackAndSections

/-! ### Section 3: Boundary Separation of Two Dense Compactifications -/

section SeparatedCommonDomination

/-- **Boundary separation for gluing two dense compactifications** (Deligne's proof of Noetherian
Nagata compactification, Stacks Tag 0F41): given two nonempty opens `U₁, U₂ ⊆ X` of an integral
separated locally-of-finite-type `S`-scheme `X` over a compact locally Noetherian base `S` equipped
with dense compactifications `C₁` of `U₁.ι ≫ f` and `C₂` of `U₂.ι ≫ f`, produces an integral
compact locally Noetherian proper `S`-scheme `P₀'` dominating `C₁` and `C₂` via proper dominant
`S`-morphisms `g₁, g₂`, a boundary-supported interior `j₀' : (U₁ ⊓ U₂).toScheme ⟶ P₀'`, and an
open cover `W₁ ⊔ W₂ = ⊤` separating the two partial interiors and making the cross-restrictions
`(W₂.ι ≫ g₁) ∣_ C₁.obj.j.opensRange` and `(W₁.ι ≫ g₂) ∣_ C₂.obj.j.opensRange` open immersions. -/
theorem exists_separated_common_domination {X S : Scheme.{u}} [IsIntegral X]
    [CompactSpace S] [IsLocallyNoetherian S] (f : X ⟶ S) [IsSeparated f]
    [LocallyOfFiniteType f] (U₁ U₂ : X.Opens) [Nonempty U₁] [Nonempty U₂]
    (C₁ : DenseCompactification (U₁.ι ≫ f)) (C₂ : DenseCompactification (U₂.ι ≫ f)) :
    let U₁₂ : X.Opens := U₁ ⊓ U₂
    let i₁ : U₁₂.toScheme ⟶ U₁.toScheme := X.homOfLE inf_le_left
    let i₂ : U₁₂.toScheme ⟶ U₂.toScheme := X.homOfLE inf_le_right
    ∃ (P₀' : Scheme.{u}) (_ : IsIntegral P₀') (_ : CompactSpace P₀')
      (_ : IsLocallyNoetherian P₀') (p₀' : P₀' ⟶ S) (_ : IsProper p₀')
      (j₀' : U₁₂.toScheme ⟶ P₀') (_ : IsOpenImmersion j₀') (_ : QuasiCompact j₀')
      (_ : IsSchemeTheoreticallyDominant j₀')
      (g₁ : P₀' ⟶ C₁.obj.Xbar) (g₂ : P₀' ⟶ C₂.obj.Xbar)
      (_ : IsProper g₁) (_ : IsProper g₂) (_ : IsDominant g₁) (_ : IsDominant g₂),
      j₀' ≫ p₀' = U₁₂.ι ≫ f ∧
      g₁ ≫ C₁.obj.p = p₀' ∧ g₂ ≫ C₂.obj.p = p₀' ∧
      j₀' ≫ g₁ = i₁ ≫ C₁.obj.j ∧ j₀' ≫ g₂ = i₂ ≫ C₂.obj.j ∧
      g₁ ⁻¹ᵁ (i₁ ≫ C₁.obj.j).opensRange = j₀'.opensRange ∧
      g₂ ⁻¹ᵁ (i₂ ≫ C₂.obj.j).opensRange = j₀'.opensRange ∧
      IsIso (g₁ ∣_ (i₁ ≫ C₁.obj.j).opensRange) ∧
      IsIso (g₂ ∣_ (i₂ ≫ C₂.obj.j).opensRange) ∧
      ∃ (W₁ W₂ : P₀'.Opens),
        W₁ ⊔ W₂ = ⊤ ∧
        g₁ ⁻¹ᵁ C₁.obj.j.opensRange ≤ W₁ ∧
        g₂ ⁻¹ᵁ C₂.obj.j.opensRange ≤ W₂ ∧
        W₂ ⊓ g₁ ⁻¹ᵁ C₁.obj.j.opensRange = j₀'.opensRange ∧
        W₁ ⊓ g₂ ⁻¹ᵁ C₂.obj.j.opensRange = j₀'.opensRange ∧
        IsOpenImmersion ((W₂.ι ≫ g₁) ∣_ C₁.obj.j.opensRange) ∧
        IsOpenImmersion ((W₁.ι ≫ g₂) ∣_ C₂.obj.j.opensRange) := by
  intro U₁₂ i₁ i₂
  have _ : Nonempty U₁₂ := nonempty_inf_of_irreducible U₁ U₂
  have _ : IsIntegral U₁.toScheme := isIntegral_of_isOpenImmersion U₁.ι
  have _ : IsIntegral U₂.toScheme := isIntegral_of_isOpenImmersion U₂.ι
  have _ : IsIntegral U₁₂.toScheme := isIntegral_of_isOpenImmersion U₁₂.ι
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have _ : IsLocallyNoetherian C₁.obj.Xbar := LocallyOfFiniteType.isLocallyNoetherian C₁.obj.p
  have _ : IsLocallyNoetherian C₂.obj.Xbar := LocallyOfFiniteType.isLocallyNoetherian C₂.obj.p
  have _ : CompactSpace C₁.obj.Xbar := compactSpace_of_quasiCompact C₁.obj.p
  have _ : CompactSpace U₁.toScheme := compactSpace_of_quasiCompact C₁.obj.j
  have _ : IsLocallyNoetherian U₁.toScheme := LocallyOfFiniteType.isLocallyNoetherian U₁.ι
  have _ : NoetherianSpace U₁.toScheme := noetherianSpace_of_isLocallyNoetherian_compact
  have _ : IsLocallyNoetherian U₁₂.toScheme := LocallyOfFiniteType.isLocallyNoetherian U₁₂.ι
  have _ : CompactSpace U₁₂.toScheme := by
    have hcomp : IsCompact (Set.range i₁) := NoetherianSpace.isCompact _
    have hhomeo := i₁.isOpenEmbedding.isInducing.isCompact_iff (s := Set.univ)
    rw [Set.image_univ] at hhomeo
    exact ⟨hhomeo.mpr hcomp⟩
  have _ : NoetherianSpace U₁₂.toScheme := noetherianSpace_of_isLocallyNoetherian_compact
  -- Common refinement `P₀` of the restrictions of `C₁, C₂` to `U₁₂`.
  let C₁' : Compactification (U₁₂.ι ≫ f) :=
    Compactification.ofHom (i₁ ≫ C₁.obj.j) C₁.obj.p
      (by rw [Category.assoc, C₁.obj.obj.ι_π, Scheme.homOfLE_ι_assoc])
  let C₂' : Compactification (U₁₂.ι ≫ f) :=
    Compactification.ofHom (i₂ ≫ C₂.obj.j) C₂.obj.p
      (by rw [Category.assoc, C₂.obj.obj.ι_π, Scheme.homOfLE_ι_assoc])
  let C₀ := Compactification.commonRefinement C₁' C₂'
  let P₀ := C₀.obj.Xbar
  let j₀ : U₁₂.toScheme ⟶ P₀ := C₀.obj.j
  let p₀ : P₀ ⟶ S := C₀.obj.p
  let π₁ : P₀ ⟶ C₁.obj.Xbar := (Compactification.commonRefinementFst C₁' C₂').hom.h
  let π₂ : P₀ ⟶ C₂.obj.Xbar := (Compactification.commonRefinementSnd C₁' C₂').hom.h
  have _ : IsIntegral P₀ := isIntegral_of_dominant j₀
  have _ : IsLocallyNoetherian P₀ := LocallyOfFiniteType.isLocallyNoetherian p₀
  have _ : CompactSpace P₀ := compactSpace_of_quasiCompact p₀
  have _ : IsProper π₁ :=
    Compactification.Hom.proper (Compactification.commonRefinementFst C₁' C₂')
  have _ : IsProper π₂ :=
    Compactification.Hom.proper (Compactification.commonRefinementSnd C₁' C₂')
  have hπ₁_pre : π₁ ⁻¹ᵁ (i₁ ≫ C₁.obj.j).opensRange = j₀.opensRange :=
    Compactification.preimage_opensRange_j_eq (Compactification.commonRefinementFst C₁' C₂')
  have hπ₂_pre : π₂ ⁻¹ᵁ (i₂ ≫ C₂.obj.j).opensRange = j₀.opensRange :=
    Compactification.preimage_opensRange_j_eq (Compactification.commonRefinementSnd C₁' C₂')
  have hπ₁_iso : IsIso (π₁ ∣_ (i₁ ≫ C₁.obj.j).opensRange) :=
    Compactification.isIso_hom_h_restrict_opensRange_j
      (Compactification.commonRefinementFst C₁' C₂')
  have hπ₂_iso : IsIso (π₂ ∣_ (i₂ ≫ C₂.obj.j).opensRange) :=
    Compactification.isIso_hom_h_restrict_opensRange_j
      (Compactification.commonRefinementSnd C₁' C₂')
  let V₁ : P₀.Opens := π₁ ⁻¹ᵁ C₁.obj.j.opensRange
  let V₂ : P₀.Opens := π₂ ⁻¹ᵁ C₂.obj.j.opensRange
  -- Separatedness of `f` forces `V₁ ⊓ V₂ = j₀.opensRange`.
  have hV₁₂ : V₁ ⊓ V₂ = j₀.opensRange := by
    apply le_antisymm
    · intro z ⟨hz1, hz2⟩
      let δ : U₁₂.toScheme ⟶ pullback (U₁.ι ≫ f) (U₂.ι ≫ f) :=
        pullback.lift i₁ i₂ (by simp [i₁, i₂])
      have _ : IsClosedImmersion δ := isClosedImmersion_lift_inf f U₁ U₂
      let e₁ : U₁.toScheme ≅ C₁.obj.j.opensRange.toScheme :=
        IsOpenImmersion.isoOfRangeEq C₁.obj.j C₁.obj.j.opensRange.ι (by simp)
      let e₂ : U₂.toScheme ≅ C₂.obj.j.opensRange.toScheme :=
        IsOpenImmersion.isoOfRangeEq C₂.obj.j C₂.obj.j.opensRange.ι (by simp)
      let O : (pullback C₁'.p C₂'.p).Opens :=
        pullback.fst C₁'.p C₂'.p ⁻¹ᵁ C₁.obj.j.opensRange ⊓
          pullback.snd C₁'.p C₂'.p ⁻¹ᵁ C₂.obj.j.opensRange
      let eU : pullback (U₁.ι ≫ f) (U₂.ι ≫ f) ≅
          pullback (C₁.obj.j.opensRange.ι ≫ C₁'.p) (C₂.obj.j.opensRange.ι ≫ C₂'.p) :=
        asIso (pullback.map (U₁.ι ≫ f) (U₂.ι ≫ f)
          (C₁.obj.j.opensRange.ι ≫ C₁'.p) (C₂.obj.j.opensRange.ι ≫ C₂'.p)
          e₁.hom e₂.hom (𝟙 S)
          (by
            rw [Category.comp_id, ← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
            exact C₁.obj.obj.ι_π.symm)
          (by
            rw [Category.comp_id, ← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
            exact C₂.obj.obj.ι_π.symm))
      let eO : pullback (U₁.ι ≫ f) (U₂.ι ≫ f) ≅ O.toScheme :=
        eU ≪≫ pullbackOpensIso C₁'.p C₂'.p C₁.obj.j.opensRange C₂.obj.j.opensRange
      let tO : U₁₂.toScheme ⟶ O.toScheme := δ ≫ eO.hom
      have htO_ι : tO ≫ O.ι = C₁'.toPullback C₂' := by
        dsimp only [tO, eO, Iso.trans_hom, eU, asIso_hom]
        rw [Category.assoc, Category.assoc, pullbackOpensIso_hom_ι]
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
            ← Category.assoc, pullback.lift_fst_assoc, Category.assoc,
            IsOpenImmersion.isoOfRangeEq_hom_fac]
          exact (Compactification.toPullback_fst C₁' C₂').symm
        · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
            ← Category.assoc, pullback.lift_snd_assoc, Category.assoc,
            IsOpenImmersion.isoOfRangeEq_hom_fac]
          exact (Compactification.toPullback_snd C₁' C₂').symm
      have _ : IsClosedImmersion tO := inferInstance
      let ι₀ : P₀ ⟶ pullback C₁'.p C₂'.p := (C₁'.toPullback C₂').imageι
      have hι₀_fst : ι₀ ≫ pullback.fst C₁'.p C₂'.p = π₁ :=
        (Compactification.commonRefinementFst_hom_h C₁' C₂').symm
      have hι₀_snd : ι₀ ≫ pullback.snd C₁'.p C₂'.p = π₂ :=
        (Compactification.commonRefinementSnd_hom_h C₁' C₂').symm
      have hzO : ι₀ z ∈ O := by
        refine ⟨?_, ?_⟩
        · change pullback.fst C₁'.p C₂'.p (ι₀ z) ∈ C₁.obj.j.opensRange
          rw [comp_apply_eq hι₀_fst z]
          exact hz1
        · change pullback.snd C₁'.p C₂'.p (ι₀ z) ∈ C₂.obj.j.opensRange
          rw [comp_apply_eq hι₀_snd z]
          exact hz2
      have hcl : ι₀ z ∈ closure (Set.range (C₁'.toPullback C₂')) := by
        have hrange_eq : Set.range (C₁'.toPullback C₂') = ι₀ '' Set.range j₀ := by
          ext y
          constructor
          · rintro ⟨u, rfl⟩
            exact ⟨j₀ u, ⟨u, rfl⟩, comp_apply_eq (C₁'.toPullback C₂').toImage_imageι u⟩
          · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
            exact ⟨u, (comp_apply_eq (C₁'.toPullback C₂').toImage_imageι u).symm⟩
        rw [hrange_eq]
        exact image_closure_subset_closure_image ι₀.continuous ⟨z, j₀.denseRange z, rfl⟩
      have hpre_t : O.ι ⁻¹' Set.range (C₁'.toPullback C₂') = Set.range tO := by
        ext w
        constructor
        · rintro ⟨u, hu⟩
          exact ⟨u, O.ι.isOpenEmbedding.injective ((comp_apply_eq htO_ι u).trans hu)⟩
        · rintro ⟨u, rfl⟩
          exact ⟨u, (comp_apply_eq htO_ι u).symm⟩
      have hw_cl : (⟨ι₀ z, hzO⟩ : O.toScheme) ∈ Set.range tO := by
        have hopen := O.ι.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage
          (show (⟨ι₀ z, hzO⟩ : O.toScheme) ∈ O.ι ⁻¹' closure (Set.range (C₁'.toPullback C₂')) from
            hcl)
        rw [hpre_t, tO.isClosedEmbedding.isClosed_range.closure_eq] at hopen
        exact hopen
      obtain ⟨u, hu⟩ := hw_cl
      have heq : ι₀ z = ι₀ (j₀ u) := by
        have h1 : ι₀ (j₀ u) = (C₁'.toPullback C₂') u :=
          comp_apply_eq (C₁'.toPullback C₂').toImage_imageι u
        have h2 : (C₁'.toPullback C₂') u = ι₀ z :=
          (comp_apply_eq htO_ι u).symm.trans (congrArg Subtype.val hu)
        exact h2.symm.trans h1.symm
      exact ⟨u, (ι₀.isClosedEmbedding.injective heq).symm⟩
    · intro z ⟨u, hu⟩
      subst hu
      refine ⟨⟨i₁ u, ?_⟩, ⟨i₂ u, ?_⟩⟩
      · exact (comp_apply_eq_comp
          (Compactification.commonRefinementFst C₁' C₂').hom.ι_h u).symm
      · exact (comp_apply_eq_comp
          (Compactification.commonRefinementSnd C₁' C₂').hom.ι_h u).symm
  -- Apply `exists_blowup_separating` on `V := V₁ ⊔ V₂`.
  let V : P₀.Opens := V₁ ⊔ V₂
  let Z₁ : Closeds V.toScheme := (V.ι ⁻¹ᵁ V₂).compl
  let Z₂ : Closeds V.toScheme := (V.ι ⁻¹ᵁ V₁).compl
  have hZdisj : Disjoint Z₁ Z₂ := by
    rw [disjoint_iff]
    apply Closeds.ext
    rw [Closeds.coe_inf, Closeds.coe_bot, Set.eq_empty_iff_forall_notMem]
    rintro v ⟨h1, h2⟩
    rcases v.2 with hx1 | hx2
    · exact h2 hx1
    · exact h1 hx2
  obtain ⟨I_sep, hI_prop, hI_disjV, _, hI_sep⟩ := V.exists_blowup_separating Z₁ Z₂ hZdisj
  have hj₀_le_V : j₀.opensRange ≤ V := le_trans (hV₁₂ ▸ inf_le_left) le_sup_left
  have hj₀_sub_V : (j₀.opensRange : Set P₀) ⊆ (V : Set P₀) := hj₀_le_V
  have hI_bdry : C₀.obj.IsBoundarySupported I_sep := by
    rw [Compactification.isBoundarySupported_iff_disjoint, ← Scheme.Hom.coe_opensRange]
    exact hI_disjV.mono_left hj₀_sub_V
  let P₀' : Scheme.{u} := I_sep.blowup
  let b : P₀' ⟶ P₀ := I_sep.blowupToBase
  have _ : IsProper b := hI_prop
  let j₀' : U₁₂.toScheme ⟶ P₀' := C₀.obj.blowupAtBoundaryJ I_sep hI_bdry
  let p₀' : P₀' ⟶ S := b ≫ p₀
  let g₁ : P₀' ⟶ C₁.obj.Xbar := b ≫ π₁
  let g₂ : P₀' ⟶ C₂.obj.Xbar := b ≫ π₂
  have _ : IsIntegral P₀' := isIntegral_of_dominant j₀'
  have _ : CompactSpace P₀' := compactSpace_of_quasiCompact b
  have _ : IsLocallyNoetherian P₀' := LocallyOfFiniteType.isLocallyNoetherian b
  have hj₀'_b : j₀' ≫ b = j₀ := C₀.obj.blowupAtBoundaryJ_blowupToBase I_sep hI_bdry
  have hj₀'_range : j₀'.opensRange = b ⁻¹ᵁ j₀.opensRange :=
    C₀.obj.opensRange_blowupAtBoundaryJ I_sep hI_bdry
  have hg₁_pre : g₁ ⁻¹ᵁ (i₁ ≫ C₁.obj.j).opensRange = j₀'.opensRange := by
    rw [Scheme.Hom.comp_preimage, hπ₁_pre, hj₀'_range]
  have hg₂_pre : g₂ ⁻¹ᵁ (i₂ ≫ C₂.obj.j).opensRange = j₀'.opensRange := by
    rw [Scheme.Hom.comp_preimage, hπ₂_pre, hj₀'_range]
  have hb_iso_j₀ : IsIso (b ∣_ j₀.opensRange) :=
    I_sep.isIso_blowupToBase_restrict_of_disjoint_support (hI_disjV.mono_left hj₀_sub_V)
  have hg₁_iso : IsIso (g₁ ∣_ (i₁ ≫ C₁.obj.j).opensRange) := by
    rw [morphismRestrict_comp b π₁ (i₁ ≫ C₁.obj.j).opensRange]
    have h1 : IsIso (b ∣_ (π₁ ⁻¹ᵁ (i₁ ≫ C₁.obj.j).opensRange)) := by
      rw [hπ₁_pre]; exact hb_iso_j₀
    exact (@asIso _ _ _ _ _ h1 ≪≫ @asIso _ _ _ _ _ hπ₁_iso).isIso_hom
  have hg₂_iso : IsIso (g₂ ∣_ (i₂ ≫ C₂.obj.j).opensRange) := by
    rw [morphismRestrict_comp b π₂ (i₂ ≫ C₂.obj.j).opensRange]
    have h2 : IsIso (b ∣_ (π₂ ⁻¹ᵁ (i₂ ≫ C₂.obj.j).opensRange)) := by
      rw [hπ₂_pre]; exact hb_iso_j₀
    exact (@asIso _ _ _ _ _ h2 ≪≫ @asIso _ _ _ _ _ hπ₂_iso).isIso_hom
  let W₁ : P₀'.Opens := (Closeds.closure (b ⁻¹' (V.ι '' (Z₂ : Set V.toScheme)))).compl
  let W₂ : P₀'.Opens := (Closeds.closure (b ⁻¹' (V.ι '' (Z₁ : Set V.toScheme)))).compl
  have hW₁₂_top : W₁ ⊔ W₂ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_contra h
    rw [Opens.mem_sup, not_or] at h
    exact Set.disjoint_left.mp hI_sep (Classical.not_not.mp h.2) (Classical.not_not.mp h.1)
  have hg₁_le_W₁ : g₁ ⁻¹ᵁ C₁.obj.j.opensRange ≤ W₁ := by
    intro x hx
    change x ∉ closure (b ⁻¹' (V.ι '' (Z₂ : Set V.toScheme)))
    have hdisj : Disjoint (b ⁻¹ᵁ V₁ : Set P₀') (b ⁻¹' (V.ι '' (Z₂ : Set V.toScheme))) := by
      refine Set.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
      rcases hy2 with ⟨⟨z, hzV⟩, hzZ₂, hzy⟩
      exact hzZ₂ (by change V.ι ⟨z, hzV⟩ ∈ V₁; rw [hzy]; exact hy1)
    exact Set.disjoint_left.mp (hdisj.closure_right (b ⁻¹ᵁ V₁).isOpen) hx
  have hg₂_le_W₂ : g₂ ⁻¹ᵁ C₂.obj.j.opensRange ≤ W₂ := by
    intro x hx
    change x ∉ closure (b ⁻¹' (V.ι '' (Z₁ : Set V.toScheme)))
    have hdisj : Disjoint (b ⁻¹ᵁ V₂ : Set P₀') (b ⁻¹' (V.ι '' (Z₁ : Set V.toScheme))) := by
      refine Set.disjoint_left.mpr fun y hy2 hy1 ↦ ?_
      rcases hy1 with ⟨⟨z, hzV⟩, hzZ₁, hzy⟩
      exact hzZ₁ (by change V.ι ⟨z, hzV⟩ ∈ V₂; rw [hzy]; exact hy2)
    exact Set.disjoint_left.mp (hdisj.closure_right (b ⁻¹ᵁ V₂).isOpen) hx
  have hW₂_eq : W₂ ⊓ g₁ ⁻¹ᵁ C₁.obj.j.opensRange = j₀'.opensRange := by
    rw [hj₀'_range, ← hV₁₂]
    apply le_antisymm
    · intro x ⟨hxW₂, hxg₁⟩
      have hnotZ₁ : b x ∉ V.ι '' (Z₁ : Set V.toScheme) := fun h ↦ hxW₂ (subset_closure h)
      have hbxV₂ : b x ∈ V₂ := by
        by_contra hnotV₂
        exact hnotZ₁ ⟨⟨b x, Or.inl hxg₁⟩, hnotV₂, rfl⟩
      exact ⟨hxg₁, hbxV₂⟩
    · intro x ⟨hx1, hx2⟩
      exact ⟨hg₂_le_W₂ hx2, hx1⟩
  have hW₁_eq : W₁ ⊓ g₂ ⁻¹ᵁ C₂.obj.j.opensRange = j₀'.opensRange := by
    rw [hj₀'_range, ← hV₁₂]
    apply le_antisymm
    · intro x ⟨hxW₁, hxg₂⟩
      have hnotZ₂ : b x ∉ V.ι '' (Z₂ : Set V.toScheme) := fun h ↦ hxW₁ (subset_closure h)
      have hbxV₁ : b x ∈ V₁ := by
        by_contra hnotV₁
        exact hnotZ₂ ⟨⟨b x, Or.inr hxg₂⟩, hnotV₁, rfl⟩
      exact ⟨hbxV₁, hxg₂⟩
    · intro x ⟨hx1, hx2⟩
      exact ⟨hg₁_le_W₁ hx1, hx2⟩
  have hj₀'_g₁ : j₀' ≫ g₁ = i₁ ≫ C₁.obj.j := by
    rw [← Category.assoc, hj₀'_b]
    exact (Compactification.commonRefinementFst C₁' C₂').hom.ι_h
  have hj₀'_g₂ : j₀' ≫ g₂ = i₂ ≫ C₂.obj.j := by
    rw [← Category.assoc, hj₀'_b]
    exact (Compactification.commonRefinementSnd C₁' C₂').hom.ι_h
  have hopen1 : IsOpenImmersion ((W₂.ι ≫ g₁) ∣_ C₁.obj.j.opensRange) :=
    isOpenImmersion_restrict_of_inf_eq_opensRange hW₂_eq (by rw [hj₀'_g₁]; infer_instance)
  have hopen2 : IsOpenImmersion ((W₁.ι ≫ g₂) ∣_ C₂.obj.j.opensRange) :=
    isOpenImmersion_restrict_of_inf_eq_opensRange hW₁_eq (by rw [hj₀'_g₂]; infer_instance)
  have _ : IsDominant g₁ := by
    have _ : IsDominant (j₀' ≫ g₁) := by
      rw [hj₀'_g₁]
      have _ : IsIntegral C₁.obj.Xbar := isIntegral_of_dominant C₁.obj.j
      exact isDominant_of_isOpenImmersion_of_nonempty (i₁ ≫ C₁.obj.j)
    exact isDominant_of_comp_left j₀' g₁
  have _ : IsDominant g₂ := by
    have _ : IsDominant (j₀' ≫ g₂) := by
      rw [hj₀'_g₂]
      have _ : IsIntegral C₂.obj.Xbar := isIntegral_of_dominant C₂.obj.j
      exact isDominant_of_isOpenImmersion_of_nonempty (i₂ ≫ C₂.obj.j)
    exact isDominant_of_comp_left j₀' g₂
  refine ⟨P₀', inferInstance, inferInstance, inferInstance, p₀', inferInstance,
    j₀', inferInstance, inferInstance, inferInstance,
    g₁, g₂, inferInstance, inferInstance, inferInstance, inferInstance,
    by rw [← Category.assoc, hj₀'_b, C₀.obj.obj.ι_π],
    by rw [Category.assoc, (Compactification.commonRefinementFst C₁' C₂').hom.h_π],
    by rw [Category.assoc, (Compactification.commonRefinementSnd C₁' C₂').hom.h_π],
    hj₀'_g₁, hj₀'_g₂, hg₁_pre, hg₂_pre, hg₁_iso, hg₂_iso,
    W₁, W₂, hW₁₂_top, hg₁_le_W₁, hg₂_le_W₂, hW₂_eq, hW₁_eq, hopen1, hopen2⟩

end SeparatedCommonDomination

end PaperLib.AlgebraicGeometry

end
