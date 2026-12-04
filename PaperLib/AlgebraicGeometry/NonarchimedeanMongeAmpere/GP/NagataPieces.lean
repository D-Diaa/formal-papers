module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.NagataDomination
public import TauCeti.AlgebraicGeometry.Compactification.DenseReplacement.Basic

import PaperLib.AlgebraicGeometry.Compactification.Boundary
import PaperLib.AlgebraicGeometry.Compactification.BoundaryBlowup
import PaperLib.AlgebraicGeometry.Scheme.Compactification.NagataSeparation
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Blowup.Extension
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Compactification.Refinement

/-!
# Two-Stage Blowup Domination for Nagata Gluing

This module provides Steps 2 and 3 of Deligne's proof of Noetherian Nagata compactification:
from the blowup separation of `NagataSeparation`, it constructs the proper integral models
`Q₁`, `J₁.blowup`, `Q₂`, `R'` and open charts `E₁ ⊆ J₁.blowup`, `O₂ ⊆ Q₂` glued along
`A₁ ⊓ A₂ ⊆ R'` together with the ideal sheaf `J₁` whose pullback blowup dominates both.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData TauCeti PaperLib.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

private lemma comp_apply_eq {X Y Z : Scheme.{u}} {f₁ : X ⟶ Y} {f₂ : Y ⟶ Z} {g : X ⟶ Z}
    (h : f₁ ≫ f₂ = g) (x : X) : f₂ (f₁ x) = g x := by
  rw [← Scheme.Hom.comp_apply, h]

private lemma comp_apply_eq_comp {X Y₁ Y₂ Z : Scheme.{u}}
    {f₁ : X ⟶ Y₁} {f₂ : Y₁ ⟶ Z} {g₁ : X ⟶ Y₂} {g₂ : Y₂ ⟶ Z}
    (h : f₁ ≫ f₂ = g₁ ≫ g₂) (x : X) : f₂ (f₁ x) = g₂ (g₁ x) := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h]

/-! ### Part 2: Two-stage blowup domination and gluing package -/

section TwoStageDomination

/-- Steps 2 & 3 of gluing two dense compactifications: produces proper integral `Spec R₀`-schemes
`Q₁`, `J₁.blowup`, `Q₂`, `R'` with `J₁.blowup` extending `U₁`, `Q₂` extending `U₂`, and open gluing
charts `E₁ ⊆ J₁.blowup`, `O₂ ⊆ Q₂` glued along an open `A₁ ⊓ A₂ ⊆ R'`, together with the ideal sheaf
`J₁` whose pullback blowup `R'' = Bl_{J₁.comap aR'}(R')` dominates both `J₁.blowup` and `Q₂`. -/
theorem exists_gluing_pieces {R₀ : Type u} [CommRing R₀] [IsNoetherianRing R₀]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of R₀)) [IsSeparated f]
    [LocallyOfFiniteType f] (U₁ U₂ : X.Opens) [Nonempty U₁] [Nonempty U₂]
    (C₁ : DenseCompactification (U₁.ι ≫ f)) (C₂ : DenseCompactification (U₂.ι ≫ f)) :
    let U₁₂ : X.Opens := U₁ ⊓ U₂
    let i₁ : U₁₂.toScheme ⟶ U₁.toScheme := X.homOfLE inf_le_left
    let i₂ : U₁₂.toScheme ⟶ U₂.toScheme := X.homOfLE inf_le_right
    ∃ (Q₁ Q₂ R' : Scheme.{u}) (J₁ : Q₁.IdealSheafData)
      (_ : IsIntegral J₁.blowup) (_ : IsIntegral Q₂) (_ : IsIntegral R')
      (pQ₁ : Q₁ ⟶ Spec (.of R₀)) (pQ₂ : Q₂ ⟶ Spec (.of R₀)) (pR' : R' ⟶ Spec (.of R₀))
      (_ : IsProper J₁.blowupToBase) (_ : IsProper pQ₁) (_ : IsProper pQ₂) (_ : IsProper pR')
      (aR' : R' ⟶ Q₁) (b₂ : R' ⟶ Q₂) (_ : IsProper b₂) (_ : IsDominant b₂) (_ : IsDominant aR')
      (E₁ : J₁.blowup.Opens) (O₂ : Q₂.Opens) (A₁ A₂ : R'.Opens)
      (_ : Nonempty A₂)
      (u₁ : (A₁ ⊓ A₂ : R'.Opens).toScheme ⟶ E₁.toScheme)
      (u₂ : (A₁ ⊓ A₂ : R'.Opens).toScheme ⟶ O₂.toScheme)
      (_ : IsOpenImmersion u₁) (_ : IsOpenImmersion u₂)
      (j₁'' : U₁.toScheme ⟶ E₁.toScheme) (j₂'' : U₂.toScheme ⟶ O₂.toScheme)
      (_ : IsOpenImmersion j₁'') (_ : IsOpenImmersion j₂'')
      (jB : U₁₂.toScheme ⟶ (A₁ ⊓ A₂ : R'.Opens).toScheme) (_ : IsOpenImmersion jB)
      (ψ₁ : A₂.toScheme ⟶ J₁.blowup) (_ : IsOpenImmersion ψ₁),
      A₁ ⊔ A₂ = ⊤ ∧
      (O₂ : Set Q₂) = (b₂ '' (A₂ : Set R')ᶜ)ᶜ ∧
      (∀ z : R', z ∈ A₁ ↔ aR' z ∈ J₁.blowupToBase '' (E₁ : Set J₁.blowup)) ∧
      (∀ x : J₁.blowup, x ∈ E₁ ↔ J₁.blowupToBase x ∈ J₁.blowupToBase '' (E₁ : Set J₁.blowup)) ∧
      (J₁.comap (A₂.ι ≫ aR')).IsEffectiveCartier ∧
      ψ₁ ≫ J₁.blowupToBase = A₂.ι ≫ aR' ∧
      (R'.homOfLE (inf_le_right : A₁ ⊓ A₂ ≤ A₂)) ≫ ψ₁ = u₁ ≫ E₁.ι ∧
      u₁ ≫ E₁.ι ≫ J₁.blowupToBase ≫ pQ₁ = u₂ ≫ O₂.ι ≫ pQ₂ ∧
      u₂ ≫ O₂.ι = (A₁ ⊓ A₂ : R'.Opens).ι ≫ b₂ ∧
      aR' ≫ pQ₁ = pR' ∧
      b₂ ≫ pQ₂ = pR' ∧
      (∀ z : R', z ∈ A₂ → b₂ z ∈ O₂) ∧
      j₁'' ≫ E₁.ι ≫ J₁.blowupToBase ≫ pQ₁ = U₁.ι ≫ f ∧
      j₂'' ≫ O₂.ι ≫ pQ₂ = U₂.ι ≫ f ∧
      i₁ ≫ j₁'' = jB ≫ u₁ ∧
      i₂ ≫ j₂'' = jB ≫ u₂ ∧
      j₁'' ⁻¹ᵁ u₁.opensRange = i₁.opensRange ∧
      j₂'' ⁻¹ᵁ u₂.opensRange = i₂.opensRange := by
  intro U₁₂ i₁ i₂
  obtain ⟨P₀', _, _, _, p₀', _, j₀', _, _, _, g₁, g₂, _, _, _, _,
    hj₀'_p, hg₁_p, hg₂_p, hj₀'_g₁, hj₀'_g₂, hg₁_pre, hg₂_pre, hg₁_iso, hg₂_iso,
    W₁, W₂, hW₁₂_top, hg₁_le_W₁, hg₂_le_W₂, hW₂_eq_j, hW₁_eq_j, _, _⟩ :=
    exists_separated_common_domination f U₁ U₂ C₁ C₂
  have hW₂_eq : W₂ ⊓ g₁ ⁻¹ᵁ C₁.obj.j.opensRange = g₁ ⁻¹ᵁ (i₁ ≫ C₁.obj.j).opensRange :=
    hW₂_eq_j.trans hg₁_pre.symm
  have hW₁_eq : W₁ ⊓ g₂ ⁻¹ᵁ C₂.obj.j.opensRange = g₂ ⁻¹ᵁ (i₂ ≫ C₂.obj.j).opensRange :=
    hW₁_eq_j.trans hg₂_pre.symm
  have _ : Nonempty U₁₂ := nonempty_inf_of_irreducible U₁ U₂
  have _ : IsIntegral U₁.toScheme := isIntegral_of_isOpenImmersion U₁.ι
  have _ : IsIntegral U₂.toScheme := isIntegral_of_isOpenImmersion U₂.ι
  have _ : IsIntegral U₁₂.toScheme := isIntegral_of_isOpenImmersion U₁₂.ι
  have _ : IsIntegral C₁.obj.Xbar := isIntegral_of_isSchemeTheoreticallyDominant C₁.obj.j
  have _ : IsIntegral C₂.obj.Xbar := isIntegral_of_isSchemeTheoreticallyDominant C₂.obj.j
  have _ : IsLocallyNoetherian (Spec (.of R₀)) := inferInstance
  have _ : IsLocallyNoetherian C₁.obj.Xbar := LocallyOfFiniteType.isLocallyNoetherian C₁.obj.p
  have _ : IsLocallyNoetherian C₂.obj.Xbar := LocallyOfFiniteType.isLocallyNoetherian C₂.obj.p
  have _ : IsLocallyNoetherian P₀' := LocallyOfFiniteType.isLocallyNoetherian p₀'
  have _ : Nonempty (i₁ ≫ C₁.obj.j).opensRange :=
    ⟨⟨(i₁ ≫ C₁.obj.j) (Classical.arbitrary _), ⟨_, rfl⟩⟩⟩
  have _ : Nonempty (i₂ ≫ C₂.obj.j).opensRange :=
    ⟨⟨(i₂ ≫ C₂.obj.j) (Classical.arbitrary _), ⟨_, rfl⟩⟩⟩
  have hi₁j₁_le : (i₁ ≫ C₁.obj.j).opensRange ≤ C₁.obj.j.opensRange := by
    rintro _ ⟨u, rfl⟩; exact ⟨i₁ u, rfl⟩
  have hi₂j₂_le : (i₂ ≫ C₂.obj.j).opensRange ≤ C₂.obj.j.opensRange := by
    rintro _ ⟨u, rfl⟩; exact ⟨i₂ u, rfl⟩
  -- Step 2a: First open-subscheme blowup domination on `P₁ := C₁.obj.Xbar`.
  obtain ⟨K₁, _, hK₁_disj, hK₁_prop, hK₁_int, Ω₁, h₁, _, hU₁₂_le_Ω₁, h₁_prop, hh₁_g₁⟩ :=
    exists_blowup_domination_open C₁.obj.p p₀' g₁ hg₁_p (i₁ ≫ C₁.obj.j).opensRange
      C₁.obj.j.opensRange hi₁j₁_le W₂ hW₂_eq
  let Q₁ := K₁.blowup
  let q₁ : Q₁ ⟶ C₁.obj.Xbar := K₁.blowupToBase
  let pQ₁ : Q₁ ⟶ Spec (.of R₀) := q₁ ≫ C₁.obj.p
  have hK₁_bdry : C₁.obj.IsBoundarySupported K₁ := by
    rw [Compactification.isBoundarySupported_iff_disjoint, ← Scheme.Hom.coe_opensRange]
    exact hK₁_disj
  let j₁' : U₁.toScheme ⟶ Q₁ := C₁.obj.blowupAtBoundaryJ K₁ hK₁_bdry
  have hj₁'_q₁ : j₁' ≫ q₁ = C₁.obj.j := C₁.obj.blowupAtBoundaryJ_blowupToBase K₁ hK₁_bdry
  have hj₁'_range : j₁'.opensRange = q₁ ⁻¹ᵁ C₁.obj.j.opensRange :=
    C₁.obj.opensRange_blowupAtBoundaryJ K₁ hK₁_bdry
  have _ : IsLocallyNoetherian Q₁ := LocallyOfFiniteType.isLocallyNoetherian pQ₁
  have _ : CompactSpace C₁.obj.Xbar := compactSpace_of_quasiCompact C₁.obj.p
  have _ : CompactSpace U₁.toScheme := compactSpace_of_quasiCompact C₁.obj.j
  have _ : IsLocallyNoetherian U₁.toScheme := LocallyOfFiniteType.isLocallyNoetherian (U₁.ι ≫ f)
  have _ : NoetherianSpace U₁.toScheme := noetherianSpace_of_isLocallyNoetherian_compact
  have _ : IsLocallyNoetherian U₁₂.toScheme := LocallyOfFiniteType.isLocallyNoetherian (U₁₂.ι ≫ f)
  have _ : CompactSpace U₁₂.toScheme := by
    have hcomp : IsCompact (Set.range i₁) := NoetherianSpace.isCompact _
    have hhomeo := i₁.isOpenEmbedding.isInducing.isCompact_iff (s := Set.univ)
    rw [Set.image_univ] at hhomeo
    exact ⟨hhomeo.mpr hcomp⟩
  have _ : NoetherianSpace U₁₂.toScheme := noetherianSpace_of_isLocallyNoetherian_compact
  -- Step 2b: Common refinement `R` of `Q₁` and `P₀'` over `U₁₂`.
  let C_Q₁ : Compactification (U₁₂.ι ≫ f) :=
    Compactification.ofHom (i₁ ≫ j₁') pQ₁
      (by rw [Category.assoc, ← Category.assoc j₁', hj₁'_q₁, C₁.obj.obj.ι_π,
        Scheme.homOfLE_ι_assoc])
  let C_P₀' : Compactification (U₁₂.ι ≫ f) :=
    Compactification.ofHom j₀' p₀' hj₀'_p
  let C_R := Compactification.commonRefinement C_Q₁ C_P₀'
  let R := C_R.obj.Xbar
  let j_R : U₁₂.toScheme ⟶ R := C_R.obj.j
  let p_R : R ⟶ Spec (.of R₀) := C_R.obj.p
  let a₁ : R ⟶ Q₁ := (Compactification.commonRefinementFst C_Q₁ C_P₀').hom.h
  let a₂ : R ⟶ P₀' := (Compactification.commonRefinementSnd C_Q₁ C_P₀').hom.h
  have _ : IsIntegral R := isIntegral_of_isSchemeTheoreticallyDominant j_R
  have _ : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian p_R
  have _ : IsProper a₁ :=
    Compactification.Hom.proper (Compactification.commonRefinementFst C_Q₁ C_P₀')
  have _ : IsProper a₂ :=
    Compactification.Hom.proper (Compactification.commonRefinementSnd C_Q₁ C_P₀')
  have ha₁_p : a₁ ≫ pQ₁ = p_R := (Compactification.commonRefinementFst C_Q₁ C_P₀').hom.h_π
  have ha₂_p : a₂ ≫ p₀' = p_R := (Compactification.commonRefinementSnd C_Q₁ C_P₀').hom.h_π
  have hjR_a₁ : j_R ≫ a₁ = i₁ ≫ j₁' := (Compactification.commonRefinementFst C_Q₁ C_P₀').hom.ι_h
  have hjR_a₂ : j_R ≫ a₂ = j₀' := (Compactification.commonRefinementSnd C_Q₁ C_P₀').hom.ι_h
  have ha₁q₁_eq : a₁ ≫ q₁ = a₂ ≫ g₁ := by
    refine ext_of_isSchemeTheoreticallyDominant j_R C₁.obj.p ?_ ?_
    · rw [Category.assoc, Category.assoc, hg₁_p, ha₂_p]
      exact ha₁_p
    · rw [← Category.assoc, hjR_a₁, Category.assoc, hj₁'_q₁, ← hj₀'_g₁, ← hjR_a₂, Category.assoc]
  -- Lift `⟨Ω₁.ι, h₁ ≫ W₂.ι⟩` to `s₁ : Ω₁ ⟶ R`.
  have hΩ₁_p : h₁ ≫ W₂.ι ≫ p₀' = Ω₁.ι ≫ pQ₁ := by
    rw [← hg₁_p, ← Category.assoc W₂.ι, ← Category.assoc h₁, hh₁_g₁, Category.assoc]
  have hU₁₂_le_Ω₁' : Set.range (i₁ ≫ j₁') ⊆ Set.range Ω₁.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨u, rfl⟩
    refine hU₁₂_le_Ω₁ ?_
    change q₁ ((i₁ ≫ j₁') u) ∈ (i₁ ≫ C₁.obj.j).opensRange
    rw [← Scheme.Hom.comp_apply, Category.assoc, hj₁'_q₁]
    exact ⟨u, rfl⟩
  let jΩ₁ : U₁₂.toScheme ⟶ Ω₁.toScheme := IsOpenImmersion.lift Ω₁.ι (i₁ ≫ j₁') hU₁₂_le_Ω₁'
  have hjΩ₁ : jΩ₁ ≫ Ω₁.ι = i₁ ≫ j₁' := IsOpenImmersion.lift_fac _ _ _
  have _ : IsOpenImmersion (jΩ₁ ≫ Ω₁.ι) := hjΩ₁.symm ▸ inferInstance
  have _ : IsOpenImmersion jΩ₁ := IsOpenImmersion.of_comp jΩ₁ Ω₁.ι
  have _ : IsIntegral Ω₁.toScheme := isIntegral_of_isOpenImmersion Ω₁.ι
  have _ : IsSchemeTheoreticallyDominant jΩ₁ :=
    isSchemeTheoreticallyDominant_of_isOpenImmersion_of_isIntegral jΩ₁
  have _ : Nonempty j₀'.opensRange := ⟨⟨j₀' (Classical.arbitrary U₁₂), ⟨_, rfl⟩⟩⟩
  have hjΩ₁_h₁ : jΩ₁ ≫ h₁ ≫ W₂.ι = j₀' := by
    have hcomp_g₁ : (jΩ₁ ≫ h₁ ≫ W₂.ι) ≫ g₁ = j₀' ≫ g₁ := by
      rw [Category.assoc, Category.assoc, hh₁_g₁, ← Category.assoc, hjΩ₁, Category.assoc, hj₁'_q₁,
        hj₀'_g₁]
    have _ : IsDominant (jΩ₁ ≫ h₁ ≫ W₂.ι) := by
      have _ : IsDominant ((jΩ₁ ≫ h₁ ≫ W₂.ι) ≫ g₁) := by
        rw [hcomp_g₁, hj₀'_g₁]
        exact isDominant_of_isOpenImmersion_of_nonempty (i₁ ≫ C₁.obj.j)
      have hgp := Scheme.Hom.genericPoint_eq_of_isDominant ((jΩ₁ ≫ h₁ ≫ W₂.ι) ≫ g₁)
      rw [Scheme.Hom.comp_apply] at hgp
      have hmem1 : (jΩ₁ ≫ h₁ ≫ W₂.ι) (genericPoint U₁₂.toScheme) ∈
          g₁ ⁻¹ᵁ (i₁ ≫ C₁.obj.j).opensRange := by
        change g₁ _ ∈ (i₁ ≫ C₁.obj.j).opensRange
        rw [hgp]
        exact genericPoint_mem_of_nonempty _
      have hmem2 : genericPoint P₀' ∈ g₁ ⁻¹ᵁ (i₁ ≫ C₁.obj.j).opensRange := by
        rw [hg₁_pre]
        exact genericPoint_mem_of_nonempty _
      have heq : (jΩ₁ ≫ h₁ ≫ W₂.ι) (genericPoint U₁₂.toScheme) = genericPoint P₀' := by
        have h1 : (g₁ ∣_ (i₁ ≫ C₁.obj.j).opensRange) ⟨_, hmem1⟩ =
            (g₁ ∣_ (i₁ ≫ C₁.obj.j).opensRange) ⟨genericPoint P₀', hmem2⟩ := by
          apply Subtype.ext
          have ha := comp_apply_eq_comp (morphismRestrict_ι g₁ (i₁ ≫ C₁.obj.j).opensRange)
            ⟨_, hmem1⟩
          have hb := comp_apply_eq_comp (morphismRestrict_ι g₁ (i₁ ≫ C₁.obj.j).opensRange)
            ⟨_, hmem2⟩
          exact ha.trans (hgp.trans (g₁.genericPoint_eq_of_isDominant.symm.trans hb.symm))
        exact congrArg Subtype.val
          ((g₁ ∣_ (i₁ ≫ C₁.obj.j).opensRange).isOpenEmbedding.injective h1)
      exact isDominant_iff_genericPoint_eq.mpr heq
    have _ : IsDominant j₀' := isDominant_of_isOpenImmersion_of_nonempty j₀'
    exact eq_of_comp_eq_of_isIso_restrict p₀' g₁ (i₁ ≫ C₁.obj.j).opensRange hcomp_g₁
      (by rw [← hg₁_p]; simpa only [Category.assoc] using congrArg (· ≫ C₁.obj.p) hcomp_g₁)
  have hΩ₁_p' : Ω₁.ι ≫ C_Q₁.p = (h₁ ≫ W₂.ι) ≫ C_P₀'.p := hΩ₁_p.symm
  let pair₁ : Ω₁.toScheme ⟶ pullback C_Q₁.p C_P₀'.p :=
    pullback.lift Ω₁.ι (h₁ ≫ W₂.ι) hΩ₁_p'
  have hjΩ₁_pair₁ : jΩ₁ ≫ pair₁ = C_Q₁.toPullback C_P₀' := by
    apply pullback.hom_ext
    · dsimp only [pair₁]
      rw [Category.assoc, pullback.lift_fst, Compactification.toPullback_fst, hjΩ₁]
    · dsimp only [pair₁]
      rw [Category.assoc, pullback.lift_snd, Compactification.toPullback_snd, hjΩ₁_h₁]
  have hker₁ : (C_Q₁.toPullback C_P₀').imageι.ker ≤ pair₁.ker := by
    rw [Scheme.Hom.imageι, Scheme.IdealSheafData.ker_subschemeι,
      ← jΩ₁.ker_comp_of_isSchemeTheoreticallyDominant pair₁, hjΩ₁_pair₁]
  let s₁ : Ω₁.toScheme ⟶ R := IsClosedImmersion.lift (C_Q₁.toPullback C_P₀').imageι pair₁ hker₁
  have hs₁_a₁ : s₁ ≫ a₁ = Ω₁.ι := by
    dsimp only [a₁, s₁]
    rw [Compactification.commonRefinementFst_hom_h, ← Category.assoc, IsClosedImmersion.lift_fac]
    dsimp only [pair₁]
    exact pullback.lift_fst _ _ _
  have hs₁_a₂ : s₁ ≫ a₂ = h₁ ≫ W₂.ι := by
    dsimp only [a₂, s₁]
    rw [Compactification.commonRefinementSnd_hom_h, ← Category.assoc, IsClosedImmersion.lift_fac]
    dsimp only [pair₁]
    exact pullback.lift_snd _ _ _
  have hjΩ₁_s₁ : jΩ₁ ≫ s₁ = j_R := by
    apply (cancel_mono (C_Q₁.toPullback C_P₀').imageι).mp
    rw [Category.assoc, IsClosedImmersion.lift_fac, hjΩ₁_pair₁]
    exact (C_Q₁.toPullback C_P₀').toImage_imageι.symm
  have _ : Nonempty (a₁ ⁻¹ᵁ Ω₁) := by
    refine ⟨⟨j_R (Classical.arbitrary U₁₂), ?_⟩⟩
    change a₁ (j_R _) ∈ Ω₁
    rw [comp_apply_eq hjR_a₁]
    have h := hU₁₂_le_Ω₁' ⟨Classical.arbitrary U₁₂, rfl⟩
    rwa [Scheme.Opens.range_ι] at h
  have ha₁_iso : IsIso (a₁ ∣_ Ω₁) := by
    have hrange : Set.range (j_R ≫ a₁) ⊆ Set.range Ω₁.ι := by rw [hjR_a₁]; exact hU₁₂_le_Ω₁'
    refine isIso_morphismRestrict_of_section a₁ Ω₁ s₁ hs₁_a₁ j_R hrange ?_
    have hlift : IsOpenImmersion.lift Ω₁.ι (j_R ≫ a₁) hrange = jΩ₁ := by
      apply (cancel_mono Ω₁.ι).mp
      rw [IsOpenImmersion.lift_fac, hjR_a₁, hjΩ₁]
    rw [hlift, hjΩ₁_s₁]
  have ha₁_eq_a₂ : a₁ ⁻¹ᵁ Ω₁ = a₂ ⁻¹ᵁ W₂ := by
    apply le_antisymm
    · intro r hr
      let e := asIso (a₁ ∣_ Ω₁)
      have hsr : s₁ (e.hom ⟨r, hr⟩) = r := by
        have hs1_fac : e.inv ≫ (a₁ ⁻¹ᵁ Ω₁).ι = s₁ := by
          have hsec : IsOpenImmersion.lift (a₁ ⁻¹ᵁ Ω₁).ι s₁ (by
              rw [Scheme.Opens.range_ι]; rintro _ ⟨w, rfl⟩
              change a₁ (s₁ w) ∈ Ω₁; rw [comp_apply_eq hs₁_a₁ w]; exact w.2) = e.inv := by
            apply (cancel_mono e.hom).mp
            rw [Iso.inv_hom_id]
            apply (cancel_mono Ω₁.ι).mp
            rw [Category.id_comp, Category.assoc]
            dsimp only [e, asIso]
            rw [morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc, hs₁_a₁]
          rw [← hsec, IsOpenImmersion.lift_fac]
        have hcomp : e.hom ≫ s₁ = (a₁ ⁻¹ᵁ Ω₁).ι := by
          rw [← hs1_fac, Iso.hom_inv_id_assoc]
        exact comp_apply_eq hcomp ⟨r, hr⟩
      change a₂ r ∈ W₂
      rw [← hsr, comp_apply_eq_comp hs₁_a₂]
      exact (h₁ (e.hom ⟨r, hr⟩)).2
    · intro r hr
      have hr_s : r ∈ Set.range s₁ :=
        preimage_le_range_of_proper_section a₂ W₂ s₁ h₁ hs₁_a₂ j_R
          (by rw [← hjΩ₁_s₁]; rintro _ ⟨u, rfl⟩; exact ⟨jΩ₁ u, rfl⟩) hr
      obtain ⟨w, rfl⟩ := hr_s
      change a₁ (s₁ w) ∈ Ω₁
      rw [comp_apply_eq hs₁_a₁ w]
      exact w.2
  -- Step 2c: Define `Q₁₀ := (a₁ '' (a₂ ⁻¹ᵁ W₁)ᶜ)ᶜ`, `W₁' := a₁ ⁻¹ᵁ Q₁₀`, `W₂' := a₁ ⁻¹ᵁ Ω₁`.
  let Q₁₀ : Q₁.Opens :=
    ⟨(a₁ '' (a₂ ⁻¹ᵁ W₁ : Set R)ᶜ)ᶜ,
      (a₁.isClosedMap _ (a₂ ⁻¹ᵁ W₁).isOpen.isClosed_compl).isOpen_compl⟩
  have hq₁_le_Q₁₀ : q₁ ⁻¹ᵁ C₁.obj.j.opensRange ≤ Q₁₀ := by
    intro x hx ⟨r, hr_notW₁, hrx⟩
    apply hr_notW₁
    apply hg₁_le_W₁
    change g₁ (a₂ r) ∈ C₁.obj.j.opensRange
    rw [comp_apply_eq_comp ha₁q₁_eq.symm r, hrx]
    exact hx
  have hQ₁₀_sup : Q₁₀ ⊔ Ω₁ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x ∈ Q₁₀
    · exact Or.inl hx
    · obtain ⟨r, hr_notW₁, rfl⟩ := Classical.not_not.mp hx
      have hrW₂ : a₂ r ∈ W₂ := by
        have h := SetLike.ext_iff.mp hW₁₂_top (a₂ r)
        rcases h.mpr trivial with h1 | h2
        · exact (hr_notW₁ h1).elim
        · exact h2
      have hrΩ₁ : r ∈ a₁ ⁻¹ᵁ Ω₁ := ha₁_eq_a₂ ▸ hrW₂
      exact Or.inr hrΩ₁
  let W₁' : R.Opens := a₁ ⁻¹ᵁ Q₁₀
  let W₂' : R.Opens := a₁ ⁻¹ᵁ Ω₁
  have hW₁'_le_W₁ : W₁' ≤ a₂ ⁻¹ᵁ W₁ := by
    intro r hr
    by_contra hnot
    exact hr ⟨r, hnot, rfl⟩
  have hW₁'₂'_top : W₁' ⊔ W₂' = ⊤ := by
    rw [eq_top_iff]
    intro r _
    exact (SetLike.ext_iff.mp hQ₁₀_sup (a₁ r)).mpr trivial
  let g₂' : R ⟶ C₂.obj.Xbar := a₂ ≫ g₂
  have _ : IsProper g₂' := inferInstance
  have _ : IsDominant g₂' := by
    have _ : IsDominant (j_R ≫ g₂') := by
      rw [← Category.assoc, hjR_a₂, hj₀'_g₂]
      exact isDominant_of_isOpenImmersion_of_nonempty (i₂ ≫ C₂.obj.j)
    exact isDominant_of_comp_left j_R g₂'
  have hg₂'_p : g₂' ≫ C₂.obj.p = p_R := by rw [Category.assoc, hg₂_p, ha₂_p]
  have ha₂_pre_j₀ : a₂ ⁻¹ᵁ j₀'.opensRange = j_R.opensRange :=
    Compactification.preimage_opensRange_j_eq (Compactification.commonRefinementSnd C_Q₁ C_P₀')
  have hg₂'_pre : g₂' ⁻¹ᵁ (i₂ ≫ C₂.obj.j).opensRange = j_R.opensRange := by
    rw [Scheme.Hom.comp_preimage, hg₂_pre, ha₂_pre_j₀]
  have ha₂_iso_j₀ : IsIso (a₂ ∣_ j₀'.opensRange) :=
    Compactification.isIso_hom_h_restrict_opensRange_j
      (Compactification.commonRefinementSnd C_Q₁ C_P₀')
  have hg₂'_iso : IsIso (g₂' ∣_ (i₂ ≫ C₂.obj.j).opensRange) := by
    rw [morphismRestrict_comp a₂ g₂ (i₂ ≫ C₂.obj.j).opensRange]
    have h1 : IsIso (a₂ ∣_ (g₂ ⁻¹ᵁ (i₂ ≫ C₂.obj.j).opensRange)) := by
      rw [hg₂_pre]; exact ha₂_iso_j₀
    exact (@asIso _ _ _ _ _ h1 ≪≫ @asIso _ _ _ _ _ hg₂_iso).isIso_hom
  have hW₁'_eq : W₁' ⊓ g₂' ⁻¹ᵁ C₂.obj.j.opensRange = g₂' ⁻¹ᵁ (i₂ ≫ C₂.obj.j).opensRange := by
    apply le_antisymm
    · rintro r ⟨hr1, hr2⟩
      have h : a₂ r ∈ W₁ ⊓ g₂ ⁻¹ᵁ C₂.obj.j.opensRange := ⟨hW₁'_le_W₁ hr1, hr2⟩
      rw [hW₁_eq] at h
      exact h
    · intro r hr
      refine ⟨?_, ?_⟩
      · rw [hg₂'_pre] at hr
        obtain ⟨u, rfl⟩ := hr
        apply hq₁_le_Q₁₀
        change q₁ (a₁ (j_R u)) ∈ C₁.obj.j.opensRange
        rw [comp_apply_eq hjR_a₁, ← Scheme.Hom.comp_apply, Category.assoc, hj₁'_q₁]
        exact ⟨i₁ u, rfl⟩
      · exact hi₂j₂_le hr
  -- Step 3a: Second open-subscheme blowup domination on `P₂ := C₂.obj.Xbar`.
  obtain ⟨K₂, _, hK₂_disj, hK₂_prop, hK₂_int, Ω₂, h₂, _, hU₁₂_le_Ω₂, h₂_prop, hh₂_g₂'⟩ :=
    exists_blowup_domination_open C₂.obj.p p_R g₂' hg₂'_p (i₂ ≫ C₂.obj.j).opensRange
      C₂.obj.j.opensRange hi₂j₂_le W₁' hW₁'_eq
  let Q₂ := K₂.blowup
  let q₂ : Q₂ ⟶ C₂.obj.Xbar := K₂.blowupToBase
  let pQ₂ : Q₂ ⟶ Spec (.of R₀) := q₂ ≫ C₂.obj.p
  have hK₂_bdry : C₂.obj.IsBoundarySupported K₂ := by
    rw [Compactification.isBoundarySupported_iff_disjoint, ← Scheme.Hom.coe_opensRange]
    exact hK₂_disj
  let j₂' : U₂.toScheme ⟶ Q₂ := C₂.obj.blowupAtBoundaryJ K₂ hK₂_bdry
  have hj₂'_q₂ : j₂' ≫ q₂ = C₂.obj.j := C₂.obj.blowupAtBoundaryJ_blowupToBase K₂ hK₂_bdry
  have hj₂'_range : j₂'.opensRange = q₂ ⁻¹ᵁ C₂.obj.j.opensRange :=
    C₂.obj.opensRange_blowupAtBoundaryJ K₂ hK₂_bdry
  -- Step 3b: Blowup `R' := Bl_{K₂.comap g₂'}(R)`.
  let I_R : R.IdealSheafData := K₂.comap g₂'
  have hIR_disj : Disjoint (g₂' ⁻¹ᵁ C₂.obj.j.opensRange : Set R) (I_R.support : Set R) := by
    rw [support_comap]
    exact hK₂_disj.preimage g₂'
  have hjR_le_g₂' : (j_R.opensRange : Set R) ⊆ (g₂' ⁻¹ᵁ C₂.obj.j.opensRange : Set R) := by
    intro r hr
    rw [← hg₂'_pre] at hr
    exact hi₂j₂_le hr
  have hIR_bdry : C_R.obj.IsBoundarySupported I_R := by
    rw [Compactification.isBoundarySupported_iff_disjoint, ← Scheme.Hom.coe_opensRange]
    exact hIR_disj.mono_left hjR_le_g₂'
  have hIR_ne : I_R ≠ ⊥ := by
    intro hbot
    have hsupp : (I_R.support : Set R) = Set.univ := by rw [hbot]; simp
    have hdisj := hIR_disj.mono_left hjR_le_g₂'
    rw [hsupp] at hdisj
    exact Set.disjoint_left.mp hdisj ⟨Classical.arbitrary U₁₂, rfl⟩ trivial
  have hIR_prop : IsProper I_R.blowupToBase :=
    I_R.isProper_blowupToBase fun V ↦ (IsLocallyNoetherian.component_noetherian V).noetherian _
  let R' := I_R.blowup
  let b₁ : R' ⟶ R := I_R.blowupToBase
  let b₂ : R' ⟶ Q₂ := K₂.blowupMap g₂'
  let pR' : R' ⟶ Spec (.of R₀) := b₁ ≫ p_R
  have _ : IsIntegral R' := isIntegral_blowup hIR_ne
  have hb₂_q₂ : b₂ ≫ q₂ = b₁ ≫ g₂' := K₂.blowupMap_blowupToBase g₂'
  have hb₂_p : b₂ ≫ pQ₂ = pR' := by
    dsimp only [pQ₂, pR']
    rw [← Category.assoc, hb₂_q₂, Category.assoc, hg₂'_p]
  have _ : IsProper (b₂ ≫ pQ₂) := hb₂_p.symm ▸ inferInstance
  have _ : IsProper b₂ := IsProper.of_comp b₂ pQ₂
  let j_R' : U₁₂.toScheme ⟶ R' := C_R.obj.blowupAtBoundaryJ I_R hIR_bdry
  have hjR'_b₁ : j_R' ≫ b₁ = j_R := C_R.obj.blowupAtBoundaryJ_blowupToBase I_R hIR_bdry
  have hjR'_b₂ : j_R' ≫ b₂ = i₂ ≫ j₂' := by
    have hbase : (j_R' ≫ b₂) ≫ K₂.blowupToBase = (i₂ ≫ j₂') ≫ K₂.blowupToBase := by
      change (j_R' ≫ b₂) ≫ q₂ = (i₂ ≫ j₂') ≫ q₂
      rw [Category.assoc, hb₂_q₂, ← Category.assoc, hjR'_b₁, Category.assoc, hj₂'_q₂,
        ← Category.assoc j_R, hjR_a₂, hj₀'_g₂]
    refine K₂.blowup_hom_ext hbase ?_
    rw [hbase, Category.assoc, hj₂'_q₂]
    have hdisj : Disjoint (Set.range (i₂ ≫ C₂.obj.j)) (K₂.support : Set C₂.obj.Xbar) := by
      rw [← Scheme.Hom.coe_opensRange]
      exact hK₂_disj.mono_left hi₂j₂_le
    have htop : K₂.comap (i₂ ≫ C₂.obj.j) = ⊤ := by
      rw [← support_eq_bot_iff, support_comap, ← Closeds.coe_eq_empty, Closeds.coe_preimage,
        Set.preimage_eq_empty_iff]
      exact hdisj.symm
    rw [htop]
    exact isEffectiveCartier_top _
  have _ : IsDominant b₂ := by
    have _ : IsDominant (j_R' ≫ b₂) := by
      rw [hjR'_b₂]
      exact isDominant_of_isOpenImmersion_of_nonempty (i₂ ≫ j₂')
    exact isDominant_of_comp_left j_R' b₂
  -- Lift `h₂ ≫ W₁'.ι` to `s₂ : Ω₂ ⟶ R'` and deduce `IsIso (b₂ ∣_ Ω₂)` and `b₂ ⁻¹ᵁ Ω₂ = b₁ ⁻¹ᵁ W₁'`.
  have hCart_h₂ : (I_R.comap (h₂ ≫ W₁'.ι)).IsEffectiveCartier := by
    dsimp only [I_R]
    rw [← comap_comp, Category.assoc, hh₂_g₂', comap_comp]
    exact K₂.isEffectiveCartier_comap_blowupToBase.comap Ω₂.ι
  let s₂ : Ω₂.toScheme ⟶ R' := I_R.blowupLift (h₂ ≫ W₁'.ι) hCart_h₂
  have hs₂_b₁ : s₂ ≫ b₁ = h₂ ≫ W₁'.ι := I_R.blowupLift_blowupToBase _ _
  have hs₂_b₂ : s₂ ≫ b₂ = Ω₂.ι := by
    have hbase : (s₂ ≫ b₂) ≫ K₂.blowupToBase = Ω₂.ι ≫ K₂.blowupToBase := by
      change (s₂ ≫ b₂) ≫ q₂ = Ω₂.ι ≫ q₂
      rw [Category.assoc, hb₂_q₂, ← Category.assoc, hs₂_b₁, Category.assoc, hh₂_g₂']
    refine K₂.blowup_hom_ext hbase ?_
    rw [hbase, comap_comp]
    exact K₂.isEffectiveCartier_comap_blowupToBase.comap Ω₂.ι
  have hU₁₂_le_Ω₂' : Set.range (i₂ ≫ j₂') ⊆ Set.range Ω₂.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨u, rfl⟩
    refine hU₁₂_le_Ω₂ ?_
    change q₂ ((i₂ ≫ j₂') u) ∈ (i₂ ≫ C₂.obj.j).opensRange
    rw [← Scheme.Hom.comp_apply, Category.assoc, hj₂'_q₂]
    exact ⟨u, rfl⟩
  let jΩ₂ : U₁₂.toScheme ⟶ Ω₂.toScheme := IsOpenImmersion.lift Ω₂.ι (i₂ ≫ j₂') hU₁₂_le_Ω₂'
  have hjΩ₂ : jΩ₂ ≫ Ω₂.ι = i₂ ≫ j₂' := IsOpenImmersion.lift_fac _ _ _
  have _ : Nonempty j_R.opensRange := ⟨⟨j_R (Classical.arbitrary U₁₂), ⟨_, rfl⟩⟩⟩
  have hjΩ₂_h₂ : jΩ₂ ≫ h₂ ≫ W₁'.ι = j_R := by
    have hcomp_g₂' : (jΩ₂ ≫ h₂ ≫ W₁'.ι) ≫ g₂' = j_R ≫ g₂' := by
      rw [Category.assoc, Category.assoc, hh₂_g₂', ← Category.assoc, hjΩ₂, Category.assoc,
        hj₂'_q₂, ← Category.assoc, hjR_a₂, hj₀'_g₂]
    have _ : IsDominant (jΩ₂ ≫ h₂ ≫ W₁'.ι) := by
      have _ : IsDominant ((jΩ₂ ≫ h₂ ≫ W₁'.ι) ≫ g₂') := by
        rw [hcomp_g₂', ← Category.assoc, hjR_a₂, hj₀'_g₂]
        exact isDominant_of_isOpenImmersion_of_nonempty (i₂ ≫ C₂.obj.j)
      have hgp := Scheme.Hom.genericPoint_eq_of_isDominant ((jΩ₂ ≫ h₂ ≫ W₁'.ι) ≫ g₂')
      rw [Scheme.Hom.comp_apply] at hgp
      have hmem1 : (jΩ₂ ≫ h₂ ≫ W₁'.ι) (genericPoint U₁₂.toScheme) ∈
          g₂' ⁻¹ᵁ (i₂ ≫ C₂.obj.j).opensRange := by
        change g₂' ((jΩ₂ ≫ h₂ ≫ W₁'.ι) (genericPoint U₁₂.toScheme)) ∈ (i₂ ≫ C₂.obj.j).opensRange
        rw [hgp]
        exact genericPoint_mem_of_nonempty _
      have hmem2 : genericPoint R ∈ g₂' ⁻¹ᵁ (i₂ ≫ C₂.obj.j).opensRange := by
        rw [hg₂'_pre]
        exact genericPoint_mem_of_nonempty _
      have heq : (jΩ₂ ≫ h₂ ≫ W₁'.ι) (genericPoint U₁₂.toScheme) = genericPoint R := by
        have h1 : (g₂' ∣_ (i₂ ≫ C₂.obj.j).opensRange) ⟨_, hmem1⟩ =
            (g₂' ∣_ (i₂ ≫ C₂.obj.j).opensRange) ⟨genericPoint R, hmem2⟩ := by
          apply Subtype.ext
          have ha := comp_apply_eq_comp (morphismRestrict_ι g₂' (i₂ ≫ C₂.obj.j).opensRange)
            ⟨_, hmem1⟩
          have hb := comp_apply_eq_comp (morphismRestrict_ι g₂' (i₂ ≫ C₂.obj.j).opensRange)
            ⟨_, hmem2⟩
          exact ha.trans (hgp.trans (g₂'.genericPoint_eq_of_isDominant.symm.trans hb.symm))
        exact congrArg Subtype.val
          ((g₂' ∣_ (i₂ ≫ C₂.obj.j).opensRange).isOpenEmbedding.injective h1)
      exact isDominant_iff_genericPoint_eq.mpr heq
    have _ : IsDominant j_R := isDominant_of_isOpenImmersion_of_nonempty j_R
    exact eq_of_comp_eq_of_isIso_restrict p_R g₂' (i₂ ≫ C₂.obj.j).opensRange hcomp_g₂'
      (by rw [← hg₂'_p]; simpa only [Category.assoc] using congrArg (· ≫ C₂.obj.p) hcomp_g₂')
  have hjΩ₂_s₂ : jΩ₂ ≫ s₂ = j_R' := by
    refine I_R.blowup_hom_ext ?_ ?_
    · rw [Category.assoc, hs₂_b₁, hjR'_b₁, hjΩ₂_h₂]
    · rw [Category.assoc, hs₂_b₁, hjΩ₂_h₂]
      have hdisj : Disjoint (Set.range j_R) (I_R.support : Set R) :=
        C_R.obj.isBoundarySupported_iff_disjoint.mp hIR_bdry
      have htop : I_R.comap j_R = ⊤ := by
        rw [← support_eq_bot_iff, support_comap, ← Closeds.coe_eq_empty, Closeds.coe_preimage,
          Set.preimage_eq_empty_iff]
        exact hdisj.symm
      rw [htop]
      exact isEffectiveCartier_top _
  have _ : Nonempty (b₂ ⁻¹ᵁ Ω₂) := by
    refine ⟨⟨j_R' (Classical.arbitrary U₁₂), ?_⟩⟩
    change b₂ (j_R' _) ∈ Ω₂
    rw [comp_apply_eq hjR'_b₂]
    have h := hU₁₂_le_Ω₂' ⟨Classical.arbitrary U₁₂, rfl⟩
    rwa [Scheme.Opens.range_ι] at h
  have hb₂_iso : IsIso (b₂ ∣_ Ω₂) := by
    have hrange : Set.range (j_R' ≫ b₂) ⊆ Set.range Ω₂.ι := by rw [hjR'_b₂]; exact hU₁₂_le_Ω₂'
    refine isIso_morphismRestrict_of_section b₂ Ω₂ s₂ hs₂_b₂ j_R' hrange ?_
    have hlift : IsOpenImmersion.lift Ω₂.ι (j_R' ≫ b₂) hrange = jΩ₂ := by
      apply (cancel_mono Ω₂.ι).mp
      rw [IsOpenImmersion.lift_fac, hjR'_b₂, hjΩ₂]
    rw [hlift, hjΩ₂_s₂]
  have hb₂_eq_b₁ : b₂ ⁻¹ᵁ Ω₂ = b₁ ⁻¹ᵁ W₁' := by
    apply le_antisymm
    · intro r' hr'
      let e := asIso (b₂ ∣_ Ω₂)
      have hsr : s₂ (e.hom ⟨r', hr'⟩) = r' := by
        have hs2_fac : e.inv ≫ (b₂ ⁻¹ᵁ Ω₂).ι = s₂ := by
          have hsec : IsOpenImmersion.lift (b₂ ⁻¹ᵁ Ω₂).ι s₂ (by
              rw [Scheme.Opens.range_ι]; rintro _ ⟨w, rfl⟩
              change b₂ (s₂ w) ∈ Ω₂; rw [comp_apply_eq hs₂_b₂ w]; exact w.2) = e.inv := by
            apply (cancel_mono e.hom).mp
            rw [Iso.inv_hom_id]
            apply (cancel_mono Ω₂.ι).mp
            rw [Category.id_comp, Category.assoc]
            dsimp only [e, asIso]
            rw [morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc, hs₂_b₂]
          rw [← hsec, IsOpenImmersion.lift_fac]
        have hcomp : e.hom ≫ s₂ = (b₂ ⁻¹ᵁ Ω₂).ι := by
          rw [← hs2_fac, Iso.hom_inv_id_assoc]
        exact comp_apply_eq hcomp ⟨r', hr'⟩
      change b₁ r' ∈ W₁'
      rw [← hsr, comp_apply_eq_comp hs₂_b₁]
      exact (h₂ (e.hom ⟨r', hr'⟩)).2
    · intro r' hr'
      have hr'_s : r' ∈ Set.range s₂ :=
        preimage_le_range_of_proper_section b₁ W₁' s₂ h₂ hs₂_b₁ j_R'
          (by rw [← hjΩ₂_s₂]; rintro _ ⟨u, rfl⟩; exact ⟨jΩ₂ u, rfl⟩) hr'
      obtain ⟨w, rfl⟩ := hr'_s
      change b₂ (s₂ w) ∈ Ω₂
      rw [comp_apply_eq hs₂_b₂ w]
      exact w.2
  -- Step 3c: Transport `I_R|_{W₂'}` to `Ω₁` and extend to `J₁` on `Q₁`.
  let e₁ : W₂'.toScheme ≅ Ω₁.toScheme := asIso (a₁ ∣_ Ω₁)
  have he₁_hom : e₁.hom ≫ Ω₁.ι = W₂'.ι ≫ a₁ := morphismRestrict_ι a₁ Ω₁
  have he₁_inv : e₁.inv ≫ W₂'.ι ≫ a₁ = Ω₁.ι := by
    rw [← he₁_hom, Iso.inv_hom_id_assoc]
  let I_Ω₁ : Ω₁.toScheme.IdealSheafData := (I_R.comap W₂'.ι).comap e₁.inv
  have hIΩ₁_disj : Disjoint (Ω₁.ι ⁻¹' (q₁ ⁻¹ᵁ C₁.obj.j.opensRange : Set Q₁))
      (I_Ω₁.support : Set Ω₁.toScheme) := by
    refine Set.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
    let r : R := W₂'.ι (e₁.inv w)
    have hr_a₁ : a₁ r = Ω₁.ι w := comp_apply_eq he₁_inv w
    have hr_W₂ : a₂ r ∈ W₂ := (SetLike.ext_iff.mp ha₁_eq_a₂ r).mp (e₁.inv w).2
    have hr_g₁ : g₁ (a₂ r) ∈ C₁.obj.j.opensRange := by
      rw [comp_apply_eq_comp ha₁q₁_eq.symm r, hr_a₁]
      exact hw1
    have hr_inf : a₂ r ∈ W₂ ⊓ g₁ ⁻¹ᵁ C₁.obj.j.opensRange := ⟨hr_W₂, hr_g₁⟩
    rw [hW₂_eq, hg₁_pre, ← hg₂_pre] at hr_inf
    have hr_g₂' : g₂' r ∈ C₂.obj.j.opensRange := hi₂j₂_le hr_inf
    have hr_supp : r ∈ I_R.support := by
      have h := SetLike.ext_iff.mp (I_R.support_comap (e₁.inv ≫ W₂'.ι)) w
      rw [comap_comp] at h
      exact h.mp hw2
    exact Set.disjoint_left.mp hIR_disj hr_g₂' hr_supp
  obtain ⟨J₁, _, hJ₁_comap, hJ₁_disj, hJ₁_prop, _, _⟩ :=
    I_Ω₁.exists_blowup_extension Ω₁.ι (q₁ ⁻¹ᵁ C₁.obj.j.opensRange) hIΩ₁_disj
  have hJ₁_ne : J₁ ≠ ⊥ := by
    intro hbot
    have hsupp : (J₁.support : Set Q₁) = Set.univ := by rw [hbot]; simp
    rw [hsupp] at hJ₁_disj
    have hne : (q₁ ⁻¹ᵁ C₁.obj.j.opensRange : Set Q₁).Nonempty := by
      rw [← hj₁'_range]; exact ⟨j₁' (Classical.arbitrary U₁), ⟨_, rfl⟩⟩
    exact Set.disjoint_left.mp hJ₁_disj hne.some_mem trivial
  let Q₁' := J₁.blowup
  let q₁' : Q₁' ⟶ Q₁ := J₁.blowupToBase
  have _ : IsIntegral Q₁' := isIntegral_blowup hJ₁_ne
  let A₁ : R'.Opens := b₁ ⁻¹ᵁ W₁'
  let A₂ : R'.Opens := b₁ ⁻¹ᵁ W₂'
  have hA₁₂_top : A₁ ⊔ A₂ = ⊤ := by
    rw [eq_top_iff]
    intro r' _
    exact (SetLike.ext_iff.mp hW₁'₂'_top (b₁ r')).mpr trivial
  let aR' : R' ⟶ Q₁ := b₁ ≫ a₁
  have haR'_p : aR' ≫ pQ₁ = pR' := by
    dsimp only [aR', pR']
    rw [Category.assoc, ha₁_p]
  have _ : IsDominant aR' := by
    have _ : IsDominant (j_R' ≫ aR') := by
      rw [← Category.assoc, hjR'_b₁, hjR_a₁]
      exact isDominant_of_isOpenImmersion_of_nonempty (i₁ ≫ j₁')
    exact isDominant_of_comp_left j_R' aR'
  -- Effective Cartier property of `J₁.comap (A₂.ι ≫ aR')` and direct lift `ψ₁ : A₂ ⟶ Q₁'`.
  have hA₂_fac : A₂.ι ≫ aR' = (b₁ ∣_ W₂') ≫ e₁.hom ≫ Ω₁.ι := by
    dsimp only [aR']
    rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc, he₁_hom]
  have hCart_A₂ : (J₁.comap (A₂.ι ≫ aR')).IsEffectiveCartier := by
    rw [hA₂_fac, ← Category.assoc, comap_comp, hJ₁_comap]
    dsimp only [I_Ω₁]
    rw [← comap_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id, ← comap_comp,
      morphismRestrict_ι, comap_comp]
    exact I_R.isEffectiveCartier_comap_blowupToBase.comap A₂.ι
  let ψ₁ : A₂.toScheme ⟶ Q₁' := J₁.blowupLift (A₂.ι ≫ aR') hCart_A₂
  have hψ₁_q₁' : ψ₁ ≫ q₁' = A₂.ι ≫ aR' := J₁.blowupLift_blowupToBase _ _
  -- Construct inverse on `Ω₁' := q₁' ⁻¹ᵁ Ω₁` to show `ψ₁` is an open immersion onto `Ω₁'`.
  let Ω₁' : Q₁'.Opens := q₁' ⁻¹ᵁ Ω₁
  have hψ₁_range : Set.range ψ₁ ⊆ Set.range Ω₁'.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨r', rfl⟩
    change q₁' (ψ₁ r') ∈ Ω₁
    rw [comp_apply_eq hψ₁_q₁' r']
    exact r'.2
  let ψ₁' : A₂.toScheme ⟶ Ω₁'.toScheme := IsOpenImmersion.lift Ω₁'.ι ψ₁ hψ₁_range
  have hψ₁' : ψ₁' ≫ Ω₁'.ι = ψ₁ := IsOpenImmersion.lift_fac _ _ _
  have hCart_Ω₁' : (I_R.comap ((q₁' ∣_ Ω₁) ≫ e₁.inv ≫ W₂'.ι)).IsEffectiveCartier := by
    rw [← Category.assoc, comap_comp, comap_comp]
    change (I_Ω₁.comap (q₁' ∣_ Ω₁)).IsEffectiveCartier
    rw [← hJ₁_comap, ← comap_comp, morphismRestrict_ι, comap_comp]
    exact J₁.isEffectiveCartier_comap_blowupToBase.comap Ω₁'.ι
  let φ₁ : Ω₁'.toScheme ⟶ R' := I_R.blowupLift ((q₁' ∣_ Ω₁) ≫ e₁.inv ≫ W₂'.ι) hCart_Ω₁'
  have hφ₁_b₁ : φ₁ ≫ b₁ = (q₁' ∣_ Ω₁) ≫ e₁.inv ≫ W₂'.ι := I_R.blowupLift_blowupToBase _ _
  have hφ₁_range : Set.range φ₁ ⊆ Set.range A₂.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change b₁ (φ₁ x) ∈ W₂'
    rw [comp_apply_eq hφ₁_b₁ x]
    exact (e₁.inv ((q₁' ∣_ Ω₁) x)).2
  let φ₁' : Ω₁'.toScheme ⟶ A₂.toScheme := IsOpenImmersion.lift A₂.ι φ₁ hφ₁_range
  have hφ₁' : φ₁' ≫ A₂.ι = φ₁ := IsOpenImmersion.lift_fac _ _ _
  have hψφ : ψ₁' ≫ φ₁' = 𝟙 A₂.toScheme := by
    apply (cancel_mono A₂.ι).mp
    rw [Category.id_comp, Category.assoc, hφ₁']
    have h1 : ψ₁' ≫ (q₁' ∣_ Ω₁) = (b₁ ∣_ W₂') ≫ e₁.hom := by
      apply (cancel_mono Ω₁.ι).mp
      rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hψ₁', hψ₁_q₁', hA₂_fac,
        Category.assoc]
    have hbase : (ψ₁' ≫ φ₁) ≫ I_R.blowupToBase = A₂.ι ≫ I_R.blowupToBase := by
      change (ψ₁' ≫ φ₁) ≫ b₁ = A₂.ι ≫ b₁
      rw [Category.assoc, hφ₁_b₁, ← Category.assoc, h1, Category.assoc, Iso.hom_inv_id_assoc,
        morphismRestrict_ι]
    refine I_R.blowup_hom_ext hbase ?_
    rw [hbase, comap_comp]
    exact I_R.isEffectiveCartier_comap_blowupToBase.comap A₂.ι
  have hφψ : φ₁' ≫ ψ₁' = 𝟙 Ω₁'.toScheme := by
    apply (cancel_mono Ω₁'.ι).mp
    rw [Category.id_comp, Category.assoc, hψ₁']
    have hbase : (φ₁' ≫ ψ₁) ≫ J₁.blowupToBase = Ω₁'.ι ≫ J₁.blowupToBase := by
      change (φ₁' ≫ ψ₁) ≫ q₁' = Ω₁'.ι ≫ q₁'
      rw [Category.assoc, hψ₁_q₁', ← Category.assoc, hφ₁']
      dsimp only [aR']
      rw [← Category.assoc, hφ₁_b₁, Category.assoc, Category.assoc, he₁_inv, morphismRestrict_ι]
    refine J₁.blowup_hom_ext hbase ?_
    rw [hbase, comap_comp]
    exact J₁.isEffectiveCartier_comap_blowupToBase.comap Ω₁'.ι
  have _ : IsIso ψ₁' := ⟨⟨φ₁', hψφ, hφψ⟩⟩
  have _ : IsOpenImmersion ψ₁ := by rw [← hψ₁']; infer_instance
  -- Step 3d: Define gluing charts `E₁ := q₁' ⁻¹ᵁ Q₁₀` and `O₂ := (b₂ '' A₂ᶜ)ᶜ`.
  let E₁ : Q₁'.Opens := q₁' ⁻¹ᵁ Q₁₀
  let O₂ : Q₂.Opens :=
    ⟨(b₂ '' (A₂ : Set R')ᶜ)ᶜ, (b₂.isClosedMap _ A₂.isOpen.isClosed_compl).isOpen_compl⟩
  let B : R'.Opens := A₁ ⊓ A₂
  let ι_BA₁ : B.toScheme ⟶ A₁.toScheme := R'.homOfLE inf_le_left
  let ι_BA₂ : B.toScheme ⟶ A₂.toScheme := R'.homOfLE inf_le_right
  have hu₁_range : Set.range (ι_BA₂ ≫ ψ₁) ⊆ Set.range E₁.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨r', rfl⟩
    change q₁' (ψ₁ (ι_BA₂ r')) ∈ Q₁₀
    rw [comp_apply_eq hψ₁_q₁' (ι_BA₂ r'), ← Scheme.Hom.comp_apply, ← Category.assoc,
      Scheme.homOfLE_ι]
    exact r'.2.1
  let u₁ : B.toScheme ⟶ E₁.toScheme := IsOpenImmersion.lift E₁.ι (ι_BA₂ ≫ ψ₁) hu₁_range
  have hu₁ : u₁ ≫ E₁.ι = ι_BA₂ ≫ ψ₁ := IsOpenImmersion.lift_fac _ _ _
  have _ : IsOpenImmersion (u₁ ≫ E₁.ι) := hu₁.symm ▸ inferInstance
  have _ : IsOpenImmersion u₁ := IsOpenImmersion.of_comp u₁ E₁.ι
  have hb₂_in_O₂ : ∀ z : R', z ∈ A₂ → b₂ z ∈ O₂ := by
    intro z hzA₂
    rintro ⟨z', hz'notA₂, hz'eq⟩
    have hz'A₁ : z' ∈ A₁ := by
      have h := SetLike.ext_iff.mp hA₁₂_top z'
      rcases h.mpr trivial with h1 | h2
      · exact h1
      · exact (hz'notA₂ h2).elim
    have hz'Ω₂ : b₂ z' ∈ Ω₂ := (SetLike.ext_iff.mp hb₂_eq_b₁ z').mpr hz'A₁
    have hzΩ₂ : b₂ z ∈ Ω₂ := hz'eq ▸ hz'Ω₂
    have h1 : (b₂ ∣_ Ω₂) ⟨z', hz'Ω₂⟩ = (b₂ ∣_ Ω₂) ⟨z, hzΩ₂⟩ := by
      apply Subtype.ext
      have ha := comp_apply_eq_comp (morphismRestrict_ι b₂ Ω₂) ⟨z', hz'Ω₂⟩
      have hb := comp_apply_eq_comp (morphismRestrict_ι b₂ Ω₂) ⟨z, hzΩ₂⟩
      exact ha.trans (hz'eq.trans hb.symm)
    have hzz' : z' = z := congrArg Subtype.val ((b₂ ∣_ Ω₂).isOpenEmbedding.injective h1)
    exact hz'notA₂ (hzz'.symm ▸ hzA₂)
  have hu₂_range : Set.range (B.ι ≫ b₂) ⊆ Set.range O₂.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨r', rfl⟩
    exact hb₂_in_O₂ r'.1 r'.2.2
  let u₂ : B.toScheme ⟶ O₂.toScheme := IsOpenImmersion.lift O₂.ι (B.ι ≫ b₂) hu₂_range
  have hu₂ : u₂ ≫ O₂.ι = B.ι ≫ b₂ := IsOpenImmersion.lift_fac _ _ _
  have _ : IsOpenImmersion (B.ι ≫ b₂) := by
    have hfac : B.ι ≫ b₂ =
        ι_BA₁ ≫ (R'.isoOfEq hb₂_eq_b₁.symm).hom ≫ (b₂ ∣_ Ω₂) ≫ Ω₂.ι := by
      rw [morphismRestrict_ι, ← Category.assoc (R'.isoOfEq _).hom, Scheme.isoOfEq_hom_ι,
        ← Category.assoc, Scheme.homOfLE_ι]
    rw [hfac]
    infer_instance
  have _ : IsOpenImmersion (u₂ ≫ O₂.ι) := hu₂.symm ▸ inferInstance
  have _ : IsOpenImmersion u₂ := IsOpenImmersion.of_comp u₂ O₂.ι
  -- Construct `j₁'' : U₁ ⟶ E₁`, `j₂'' : U₂ ⟶ O₂`, `jB : U₁₂ ⟶ B`.
  let C_Q₁_full : Compactification (U₁.ι ≫ f) :=
    Compactification.ofHom j₁' pQ₁ (by rw [← Category.assoc, hj₁'_q₁, C₁.obj.obj.ι_π])
  have hq₁'_j₁_bdry : C_Q₁_full.IsBoundarySupported J₁ := by
    rw [Compactification.isBoundarySupported_iff_disjoint, ← Scheme.Hom.coe_opensRange, hj₁'_range]
    exact hJ₁_disj
  let j₁_Q₁' : U₁.toScheme ⟶ Q₁' := C_Q₁_full.blowupAtBoundaryJ J₁ hq₁'_j₁_bdry
  have hj₁_Q₁'_q₁' : j₁_Q₁' ≫ q₁' = j₁' :=
    C_Q₁_full.blowupAtBoundaryJ_blowupToBase J₁ hq₁'_j₁_bdry
  have hj₁''_range : Set.range j₁_Q₁' ⊆ Set.range E₁.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change q₁' (j₁_Q₁' x) ∈ Q₁₀
    rw [comp_apply_eq hj₁_Q₁'_q₁' x]
    apply hq₁_le_Q₁₀
    rw [← hj₁'_range]
    exact ⟨x, rfl⟩
  let j₁'' : U₁.toScheme ⟶ E₁.toScheme := IsOpenImmersion.lift E₁.ι j₁_Q₁' hj₁''_range
  have hj₁'' : j₁'' ≫ E₁.ι = j₁_Q₁' := IsOpenImmersion.lift_fac _ _ _
  have _ : IsOpenImmersion (j₁'' ≫ E₁.ι) := hj₁''.symm ▸ inferInstance
  have _ : IsOpenImmersion j₁'' := IsOpenImmersion.of_comp j₁'' E₁.ι
  have hj₂''_range : Set.range j₂' ⊆ Set.range O₂.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩ ⟨r', hr'notA₂, hr'eq⟩
    have hr'A₁ : r' ∈ A₁ := by
      have h := SetLike.ext_iff.mp hA₁₂_top r'
      rcases h.mpr trivial with h1 | h2
      · exact h1
      · exact (hr'notA₂ h2).elim
    have hbr' : b₁ r' ∈ W₁' ⊓ g₂' ⁻¹ᵁ C₂.obj.j.opensRange := by
      refine ⟨hr'A₁, ?_⟩
      change g₂' (b₁ r') ∈ C₂.obj.j.opensRange
      rw [← comp_apply_eq_comp hb₂_q₂ r', hr'eq, comp_apply_eq hj₂'_q₂ x]
      exact ⟨x, rfl⟩
    rw [hW₁'_eq, hg₂'_pre] at hbr'
    obtain ⟨u, hu⟩ := hbr'
    apply hr'notA₂
    change b₁ r' ∈ W₂'
    rw [← hu]
    change a₁ (j_R u) ∈ Ω₁
    rw [comp_apply_eq hjR_a₁ u]
    have h := hU₁₂_le_Ω₁' ⟨u, rfl⟩
    rwa [Scheme.Opens.range_ι] at h
  let j₂'' : U₂.toScheme ⟶ O₂.toScheme := IsOpenImmersion.lift O₂.ι j₂' hj₂''_range
  have hj₂'' : j₂'' ≫ O₂.ι = j₂' := IsOpenImmersion.lift_fac _ _ _
  have _ : IsOpenImmersion (j₂'' ≫ O₂.ι) := hj₂''.symm ▸ inferInstance
  have _ : IsOpenImmersion j₂'' := IsOpenImmersion.of_comp j₂'' O₂.ι
  have hjB_range : Set.range j_R' ⊆ Set.range B.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨u, rfl⟩
    refine ⟨?_, ?_⟩
    · change b₁ (j_R' u) ∈ W₁'
      rw [comp_apply_eq hjR'_b₁ u]
      apply hq₁_le_Q₁₀
      change q₁ (a₁ (j_R u)) ∈ C₁.obj.j.opensRange
      rw [comp_apply_eq hjR_a₁ u, ← Scheme.Hom.comp_apply, Category.assoc, hj₁'_q₁]
      exact ⟨i₁ u, rfl⟩
    · change b₁ (j_R' u) ∈ W₂'
      rw [comp_apply_eq hjR'_b₁ u]
      change a₁ (j_R u) ∈ Ω₁
      rw [comp_apply_eq hjR_a₁ u]
      have h := hU₁₂_le_Ω₁' ⟨u, rfl⟩
      rwa [Scheme.Opens.range_ι] at h
  let jB : U₁₂.toScheme ⟶ B.toScheme := IsOpenImmersion.lift B.ι j_R' hjB_range
  have hjB : jB ≫ B.ι = j_R' := IsOpenImmersion.lift_fac _ _ _
  have _ : IsOpenImmersion (jB ≫ B.ι) := hjB.symm ▸ inferInstance
  have _ : IsOpenImmersion jB := IsOpenImmersion.of_comp jB B.ι
  have _ : Nonempty A₂ := ⟨⟨(jB (Classical.arbitrary U₁₂)).1, (jB (Classical.arbitrary U₁₂)).2.2⟩⟩
  -- Compatibility equations and preimages.
  have hi₁_j₁'' : i₁ ≫ j₁'' = jB ≫ u₁ := by
    apply (cancel_mono E₁.ι).mp
    rw [Category.assoc, hj₁'', Category.assoc, hu₁]
    refine J₁.blowup_hom_ext ?_ ?_
    · rw [Category.assoc, hj₁_Q₁'_q₁', Category.assoc, Category.assoc, hψ₁_q₁',
        ← Category.assoc ι_BA₂, Scheme.homOfLE_ι, ← Category.assoc jB, hjB, ← Category.assoc,
        hjR'_b₁, hjR_a₁]
    · rw [Category.assoc, hj₁_Q₁'_q₁', comap_comp]
      have hdisj : Disjoint (Set.range (i₁ ≫ j₁')) (J₁.support : Set Q₁) := by
        refine hJ₁_disj.mono_left ?_
        rintro _ ⟨u, rfl⟩
        change q₁ ((i₁ ≫ j₁') u) ∈ C₁.obj.j.opensRange
        rw [← Scheme.Hom.comp_apply, Category.assoc, hj₁'_q₁]
        exact ⟨i₁ u, rfl⟩
      have htop : J₁.comap (i₁ ≫ j₁') = ⊤ := by
        rw [← support_eq_bot_iff, support_comap, ← Closeds.coe_eq_empty, Closeds.coe_preimage,
          Set.preimage_eq_empty_iff]
        exact hdisj.symm
      rw [← comap_comp, htop]
      exact isEffectiveCartier_top _
  have hi₂_j₂'' : i₂ ≫ j₂'' = jB ≫ u₂ := by
    apply (cancel_mono O₂.ι).mp
    rw [Category.assoc, hj₂'', Category.assoc, hu₂, ← Category.assoc, hjB, hjR'_b₂]
  have hj₁''_pre : j₁'' ⁻¹ᵁ u₁.opensRange = i₁.opensRange := by
    apply le_antisymm
    · rintro x ⟨r', hr'⟩
      have h1 : q₁' (E₁.ι (j₁'' x)) = aR' r'.1 := by
        have ha : E₁.ι (j₁'' x) = E₁.ι (u₁ r') := congrArg E₁.ι hr'.symm
        have hb : q₁' (E₁.ι (u₁ r')) = aR' r'.1 := by
          rw [comp_apply_eq hu₁ r', ← Scheme.Hom.comp_apply, Category.assoc, hψ₁_q₁',
            ← Category.assoc, Scheme.homOfLE_ι]
          rfl
        exact (congrArg q₁' ha).trans hb
      have h2 : j₁' x = a₁ (b₁ r'.1) := by
        have ha : q₁' (E₁.ι (j₁'' x)) = j₁' x := by
          rw [comp_apply_eq hj₁'' x, comp_apply_eq hj₁_Q₁'_q₁' x]
        exact ha.symm.trans h1
      have hr'W₂ : a₂ (b₁ r'.1) ∈ W₂ := (SetLike.ext_iff.mp ha₁_eq_a₂ (b₁ r'.1)).mp r'.2.2
      have hr'g₁ : g₁ (a₂ (b₁ r'.1)) ∈ C₁.obj.j.opensRange := by
        rw [comp_apply_eq_comp ha₁q₁_eq.symm (b₁ r'.1), ← h2, comp_apply_eq hj₁'_q₁ x]
        exact ⟨x, rfl⟩
      have hinf : a₂ (b₁ r'.1) ∈ W₂ ⊓ g₁ ⁻¹ᵁ C₁.obj.j.opensRange := ⟨hr'W₂, hr'g₁⟩
      rw [hW₂_eq] at hinf
      obtain ⟨u, hu⟩ := hinf
      have hj₁x : C₁.obj.j x = (i₁ ≫ C₁.obj.j) u := by
        rw [← comp_apply_eq hj₁'_q₁ x, h2, comp_apply_eq_comp ha₁q₁_eq (b₁ r'.1)]
        exact hu.symm
      exact ⟨u, C₁.obj.j.isOpenEmbedding.injective hj₁x.symm⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨jB u, (comp_apply_eq_comp hi₁_j₁'' u).symm⟩
  have hj₂''_pre : j₂'' ⁻¹ᵁ u₂.opensRange = i₂.opensRange := by
    apply le_antisymm
    · rintro x ⟨r', hr'⟩
      have h1 : j₂' x = b₂ r'.1 := by
        have ha : O₂.ι (j₂'' x) = O₂.ι (u₂ r') := congrArg O₂.ι hr'.symm
        rw [comp_apply_eq hj₂'' x, comp_apply_eq hu₂ r'] at ha
        exact ha
      have hbr' : b₁ r'.1 ∈ W₁' ⊓ g₂' ⁻¹ᵁ C₂.obj.j.opensRange := by
        refine ⟨r'.2.1, ?_⟩
        change g₂' (b₁ r'.1) ∈ C₂.obj.j.opensRange
        rw [← comp_apply_eq_comp hb₂_q₂ r'.1, ← h1, comp_apply_eq hj₂'_q₂ x]
        exact ⟨x, rfl⟩
      rw [hW₁'_eq] at hbr'
      obtain ⟨u, hu⟩ := hbr'
      have hj₂x : C₂.obj.j x = (i₂ ≫ C₂.obj.j) u := by
        rw [← comp_apply_eq hj₂'_q₂ x, h1, comp_apply_eq_comp hb₂_q₂ r'.1]
        exact hu.symm
      exact ⟨u, C₂.obj.j.isOpenEmbedding.injective hj₂x.symm⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨jB u, (comp_apply_eq_comp hi₂_j₂'' u).symm⟩
  have hQ₁₀_iff : ∀ x : Q₁', x ∈ E₁ ↔ q₁' x ∈ q₁' '' (E₁ : Set Q₁') := by
    intro x
    constructor
    · exact fun hx ↦ ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      change q₁' x ∈ Q₁₀
      rw [← hyx]
      exact hy
  have hA₁_iff : ∀ z : R', z ∈ A₁ ↔ aR' z ∈ q₁' '' (E₁ : Set Q₁') := by
    intro z
    constructor
    · intro hz
      have hsurj : Function.Surjective q₁' := by
        have _ : IsDominant q₁' := by
          have _ : IsDominant (j₁_Q₁' ≫ q₁') := by
            rw [hj₁_Q₁'_q₁']; exact isDominant_of_isOpenImmersion_of_nonempty j₁'
          exact isDominant_of_comp_left j₁_Q₁' q₁'
        exact surjective_of_isProper_of_isDominant q₁'
      obtain ⟨x, hx⟩ := hsurj (aR' z)
      refine ⟨x, ?_, hx⟩
      change q₁' x ∈ Q₁₀
      rw [hx]
      exact hz
    · rintro ⟨x, hx, hxz⟩
      change aR' z ∈ Q₁₀
      rw [← hxz]
      exact hx
  have hu_p : u₁ ≫ E₁.ι ≫ q₁' ≫ pQ₁ = u₂ ≫ O₂.ι ≫ pQ₂ := by
    rw [← Category.assoc u₁, hu₁, Category.assoc, ← Category.assoc ψ₁, hψ₁_q₁',
      ← Category.assoc, ← Category.assoc]
    dsimp only [ι_BA₂]
    rw [Scheme.homOfLE_ι_assoc, ← Category.assoc u₂, hu₂]
    simp only [Category.assoc]
    rw [hb₂_p, haR'_p]
  have hj₁''_p : j₁'' ≫ E₁.ι ≫ q₁' ≫ pQ₁ = U₁.ι ≫ f := by
    rw [← Category.assoc j₁'', hj₁'', ← Category.assoc j₁_Q₁', hj₁_Q₁'_q₁']
    dsimp only [pQ₁]
    rw [← Category.assoc j₁', hj₁'_q₁, C₁.obj.obj.ι_π]
  have hj₂''_p : j₂'' ≫ O₂.ι ≫ pQ₂ = U₂.ι ≫ f := by
    rw [← Category.assoc j₂'', hj₂'']
    dsimp only [pQ₂]
    rw [← Category.assoc j₂', hj₂'_q₂, C₂.obj.obj.ι_π]
  exact ⟨Q₁, Q₂, R', J₁, inferInstance, inferInstance, inferInstance,
    pQ₁, pQ₂, pR', hJ₁_prop, inferInstance, inferInstance, inferInstance,
    aR', b₂, inferInstance, inferInstance, inferInstance,
    E₁, O₂, A₁, A₂, inferInstance, u₁, u₂, inferInstance, inferInstance,
    j₁'', j₂'', inferInstance, inferInstance, jB, inferInstance, ψ₁, inferInstance,
    hA₁₂_top, rfl, hA₁_iff, hQ₁₀_iff, hCart_A₂, hψ₁_q₁', hu₁.symm, hu_p, hu₂,
    haR'_p, hb₂_p, hb₂_in_O₂, hj₁''_p, hj₂''_p, hi₁_j₁'', hi₂_j₂'', hj₁''_pre, hj₂''_pre⟩

end TwoStageDomination

end AlgebraicGeometry
