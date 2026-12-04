/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.RelativeProj.TwistPicard.ProjectiveBundle
public import PaperLib.AlgebraicGeometry.RelativeProj.TwistingSheaf.Basic

import PaperLib.AlgebraicGeometry.RelativeProj.DegreeZero.Emptiness
import PaperLib.AlgebraicGeometry.RelativeProj.TwistPicard.Cocycle
import PaperLib.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pullback

/-!
# Picard Shift Formulas for Twisted Relative `Proj` and Projective Bundles

Building on `PaperLib.AlgebraicGeometry.RelativeProj.TwistPicard.ProjectiveBundle` and
`PaperLib.AlgebraicGeometry.RelativeProj.TwistPicard.Cocycle`, this module establishes the
Picard shift formulas for twisting a degree-one generated graded quasi-coherent algebra or a
quasi-coherent module by an invertible sheaf $\mathcal{L}$, proved unconditionally under standard
Lean axioms:

* $[\mathcal{O}_{\mathrm{Proj}_X(\mathcal{A}_{(\mathcal{L})})}(n)] =
  \tau_{\mathcal{A}, \mathcal{L}}^*[\mathcal{O}_{\mathrm{Proj}_X(\mathcal{A})}(n)] \cdot
  (p_{\mathcal{A}_{(\mathcal{L})}}^*[\mathcal{L}])^n$,
* $[\mathcal{O}_{\mathbb{P}_X(\mathcal{E} \otimes \mathcal{L})}(n)] =
  \tau_{\mathcal{E}, \mathcal{L}}^*[\mathcal{O}_{\mathbb{P}_X(\mathcal{E})}(n)] \cdot
  (\pi_{\mathcal{E} \otimes \mathcal{L}}^*[\mathcal{L}])^n$,

and exhibits a nontrivial Picard shift witness over $X = \mathbb{P}^1_{\mathbb{Q}}$ with
$\mathcal{E} = \mathcal{O}_X$ and $\mathcal{L} = \mathcal{O}_{\mathbb{P}^1_{\mathbb{Q}}}(1)$.

## Main results

* `PaperLib.AlgebraicGeometry.relativeProjTwistingClass_twist`: Picard shift formula in
  $\mathrm{Pic}(\mathrm{Proj}_X(\mathcal{A}_{(\mathcal{L})}))$ for a graded quasicoherent algebra
  $\mathcal{A}$ generated in degree one.
* `PaperLib.AlgebraicGeometry.projectiveBundleTwistingClass_tensor_invertible`: Picard shift formula
  in $\mathrm{Pic}(\mathbb{P}_X(\mathcal{E} \otimes \mathcal{L}))$ for a quasicoherent module
  $\mathcal{E}$ and an invertible sheaf $\mathcal{L}$.
* `PaperLib.AlgebraicGeometry.projectiveBundleTwistIso_picardShift_ne_one_projectiveLine_rat`:
  nontrivial Picard shift witness over $\mathbb{P}^1_{\mathbb{Q}}$ with
  $\mathcal{E} = \mathcal{O}_X$ and $\mathcal{L} = \mathcal{O}_{\mathbb{P}^1_{\mathbb{Q}}}(1)$.

## References

* [R. Hartshorne, *Algebraic Geometry*][har77] (1977), Graduate Texts in Mathematics 52, Ch. II,
  Section 7, ISBN 0-387-90244-9, MR463157.

## Tags

relative proj, projective bundle, twisting sheaf, invertible sheaf, picard group
-/

public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory Limits Opposite
open _root_.DirectSum TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

namespace PaperLib.AlgebraicGeometry

variable {X : Scheme.{u}}

/-! ### Private presheaf and overlap-cocycle helpers -/

private abbrev TrivializingAffineChart (L : InvertibleSheaf X) : Type u :=
  {p : Σ U : X.AffineZariskiSite, Γ(L.obj, U.toOpens) // L.obj.nonvanishingLocus p.2 = p.1.toOpens}

private lemma presheaf_map_comp_apply {Y : Scheme.{u}} (M : Y.Modules)
    {U V W : Y.Opens} (f : W ⟶ V) (g : V ⟶ U) (h : W ⟶ U) (x : Γ(M, U)) :
    M.presheaf.map f.op (M.presheaf.map g.op x) = M.presheaf.map h.op x := by
  rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]; rfl

private lemma nonvanishingLocus_map_of_le {Y : Scheme.{u}} (M : Y.Modules)
    [SheafOfModules.isInvertible Y M] {U V : Y.Opens} (h : V ≤ U) {s : Γ(M, U)}
    (hs : M.nonvanishingLocus s = U) :
    M.nonvanishingLocus (M.presheaf.map (homOfLE h).op s) = V := by
  rw [Scheme.Modules.nonvanishingLocus_map, hs]
  exact inf_eq_left.mpr h

private lemma nonvanishingLocus_pullbackSectionsLE_of_le {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    (M : InvertibleSheaf Z) {U : Z.Opens} {V : Y.Opens} (hV : V ≤ f ⁻¹ᵁ U) {s : Γ(M.obj, U)}
    (hs : M.obj.nonvanishingLocus s = U) :
    ((InvertibleSheaf.pullback f).obj M).obj.nonvanishingLocus
        (f.pullbackSectionsLE M.obj U V hV s) = V := by
  have : SheafOfModules.isInvertible Z M.obj := M.property
  have : SheafOfModules.isInvertible Y ((Scheme.Modules.pullback f).obj M.obj) :=
    ((InvertibleSheaf.pullback f).obj M).property
  change ((Scheme.Modules.pullback f).obj M.obj).nonvanishingLocus _ = V
  rw [Scheme.Modules.nonvanishingLocus_pullbackSectionsLE, hs]
  exact inf_eq_left.mpr hV

private lemma map_smul_of_map_eq {Y : Scheme.{u}} (M : Y.Modules)
    {U₁ U₂ V₁ V₂ O O' : Y.Opens} (hV₁ : V₁ ≤ U₁) (hV₂ : V₂ ≤ U₂)
    (hOV₁ : O ≤ V₁) (hOV₂ : O ≤ V₂) (hO'O : O' ≤ O)
    (hO'U₁ : O' ≤ U₁) (hO'U₂ : O' ≤ U₂)
    (t₁ : Γ(M, U₁)) (t₂ : Γ(M, U₂)) (r : Γ(Y, O))
    (h : M.presheaf.map (homOfLE hOV₂).op (M.presheaf.map (homOfLE hV₂).op t₂) =
      r • M.presheaf.map (homOfLE hOV₁).op (M.presheaf.map (homOfLE hV₁).op t₁)) :
    M.presheaf.map (homOfLE hO'U₂).op t₂ =
      Y.presheaf.map (homOfLE hO'O).op r • M.presheaf.map (homOfLE hO'U₁).op t₁ := by
  have h' := congrArg (M.presheaf.map (homOfLE hO'O).op) h
  rw [Scheme.Modules.map_smul,
    presheaf_map_comp_apply M (homOfLE hO'O) (homOfLE hOV₂) (homOfLE (hO'O.trans hOV₂)),
    presheaf_map_comp_apply M (homOfLE (hO'O.trans hOV₂)) (homOfLE hV₂) (homOfLE hO'U₂),
    presheaf_map_comp_apply M (homOfLE hO'O) (homOfLE hOV₁) (homOfLE (hO'O.trans hOV₁)),
    presheaf_map_comp_apply M (homOfLE (hO'O.trans hOV₁)) (homOfLE hV₁) (homOfLE hO'U₁)] at h'
  exact h'

private lemma smul_map_of_map_eq {Y : Scheme.{u}} (M : Y.Modules)
    {U₁ U₂ V₁ V₂ O : Y.Opens} (hV₁ : V₁ ≤ U₁) (hV₂ : V₂ ≤ U₂)
    (hOV₁ : O ≤ V₁) (hOV₂ : O ≤ V₂) (t₁ : Γ(M, U₁)) (t₂ : Γ(M, U₂)) (r : Γ(Y, O))
    (h : r • M.presheaf.map (homOfLE hOV₁).op (M.presheaf.map (homOfLE hV₁).op t₁) =
      M.presheaf.map (homOfLE hOV₂).op (M.presheaf.map (homOfLE hV₂).op t₂)) :
    r • M.presheaf.map (homOfLE (hOV₁.trans hV₁)).op t₁ =
      M.presheaf.map (homOfLE (hOV₂.trans hV₂)).op t₂ := by
  rw [presheaf_map_comp_apply M (homOfLE hOV₁) (homOfLE hV₁) (homOfLE (hOV₁.trans hV₁)),
    presheaf_map_comp_apply M (homOfLE hOV₂) (homOfLE hV₂) (homOfLE (hOV₂.trans hV₂))] at h
  exact h

private lemma twist_cocycle_eq_mul_on_overlap (A : GradedQuasicoherentAlgebra X)
    (hA : A.obj.IsGeneratedInDegreeOne) (L : InvertibleSheaf X)
    (U₁ U₂ : X.AffineZariskiSite)
    (e₁ : Γ(L.obj, U₁.toOpens)) (he₁ : L.obj.nonvanishingLocus e₁ = U₁.toOpens)
    (e₂ : Γ(L.obj, U₂.toOpens)) (he₂ : L.obj.nonvanishingLocus e₂ = U₂.toOpens)
    (a₁ : Γ(A.obj.X 1, U₁.toOpens)) (a₂ : Γ(A.obj.X 1, U₂.toOpens))
    (V₁ V₂ : A.obj.relativeProj.Opens)
    (hV₁ : V₁ ≤ A.obj.relativeProjToBase ⁻¹ᵁ U₁.toOpens)
    (hV₂ : V₂ ≤ A.obj.relativeProjToBase ⁻¹ᵁ U₂.toOpens)
    (W₁ W₂ : (A.twist L).obj.relativeProj.Opens)
    (hW₁_eq : W₁ = (A.twist L).obj.relativeProjCover.f U₁ ''ᵁ
      Proj.basicOpen ((A.twist L).obj.gradedSectionsGrading U₁.toOpens)
        (DirectSum.of _ 1 (twistSectionsComponentLinearMap A L U₁.toOpens e₁ 1 a₁)))
    (hW₁_p : W₁ ≤ (A.twist L).obj.relativeProjToBase ⁻¹ᵁ U₁.toOpens)
    (hW₂_p : W₂ ≤ (A.twist L).obj.relativeProjToBase ⁻¹ᵁ U₂.toOpens)
    (hW₁_τ : W₁ ≤ (relativeProjTwistIso A L).hom ⁻¹ᵁ V₁)
    (hW₂_τ : W₂ ≤ (relativeProjTwistIso A L).hom ⁻¹ᵁ V₂)
    (M_A : InvertibleSheaf A.obj.relativeProj)
    (hMA : M_A.obj = A.obj.relativeProjTwistingSheaf 1)
    (sA₁ : Γ(M_A.obj, V₁)) (sA₂ : Γ(M_A.obj, V₂))
    (hsA₁ : M_A.obj.nonvanishingLocus sA₁ = V₁) (hsA₂ : M_A.obj.nonvanishingLocus sA₂ = V₂)
    (hsA₁_eq : hMA ▸ sA₁ = (A.obj.relativeProjTwistingSheaf 1).presheaf.map (homOfLE hV₁).op
      ((A.obj.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U₁.toOpens a₁))
    (hsA₂_eq : hMA ▸ sA₂ = (A.obj.relativeProjTwistingSheaf 1).presheaf.map (homOfLE hV₂).op
      ((A.obj.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U₂.toOpens a₂))
    (u₁ u₂ u₃ : Γ((A.twist L).obj.relativeProj, W₁ ⊓ W₂))
    (hu₁ : ((Scheme.Modules.pullback (relativeProjTwistIso A L).hom).obj M_A.obj).presheaf.map
        (homOfLE inf_le_right).op
        ((relativeProjTwistIso A L).hom.pullbackSectionsLE M_A.obj V₂ W₂ hW₂_τ sA₂) =
      u₁ • ((Scheme.Modules.pullback (relativeProjTwistIso A L).hom).obj M_A.obj).presheaf.map
        (homOfLE inf_le_left).op
        ((relativeProjTwistIso A L).hom.pullbackSectionsLE M_A.obj V₁ W₁ hW₁_τ sA₁))
    (hu₂ : ((Scheme.Modules.pullback (A.twist L).obj.relativeProjToBase).obj L.obj).presheaf.map
        (homOfLE inf_le_right).op
        ((A.twist L).obj.relativeProjToBase.pullbackSectionsLE L.obj U₂.toOpens W₂ hW₂_p e₂) =
      u₂ • ((Scheme.Modules.pullback (A.twist L).obj.relativeProjToBase).obj L.obj).presheaf.map
        (homOfLE inf_le_left).op
        ((A.twist L).obj.relativeProjToBase.pullbackSectionsLE L.obj U₁.toOpens W₁ hW₁_p e₁))
    (hu₃ : ((A.twist L).obj.relativeProjTwistingSheaf 1).presheaf.map (homOfLE inf_le_right).op
        (((A.twist L).obj.relativeProjTwistingSheaf 1).presheaf.map (homOfLE hW₂_p).op
          (((A.twist L).obj.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U₂.toOpens
            (twistSectionsComponentLinearMap A L U₂.toOpens e₂ 1 a₂))) =
      u₃ • ((A.twist L).obj.relativeProjTwistingSheaf 1).presheaf.map (homOfLE inf_le_left).op
        (((A.twist L).obj.relativeProjTwistingSheaf 1).presheaf.map (homOfLE hW₁_p).op
          (((A.twist L).obj.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U₁.toOpens
            (twistSectionsComponentLinearMap A L U₁.toOpens e₁ 1 a₁)))) :
    u₃ = u₁ * u₂ := by
  let hAL := (isGeneratedInDegreeOne_twist_iff A L).mpr hA
  let P := (A.twist L).obj.relativeProj
  let Q := A.obj.relativeProj
  let τ : P ⟶ Q := (relativeProjTwistIso A L).hom
  let p : P ⟶ X := (A.twist L).obj.relativeProjToBase
  let O : P.Opens := W₁ ⊓ W₂
  -- Step 1: Cover `O = W₁ ⊓ W₂` by preimages of affine opens `U ≤ U₁ ⊓ U₂`.
  have hO_le_p : O ≤ p ⁻¹ᵁ (U₁.toOpens ⊓ U₂.toOpens) :=
    le_inf (inf_le_left.trans hW₁_p) (inf_le_right.trans hW₂_p)
  let AffRef : Type u := { U : X.AffineZariskiSite // U.toOpens ≤ U₁.toOpens ⊓ U₂.toOpens }
  have hcov_O : O ≤ ⨆ r : AffRef, O ⊓ p ⁻¹ᵁ r.1.toOpens := fun x hx ↦ by
    have hpx : p.base x ∈ U₁.toOpens ⊓ U₂.toOpens := hO_le_p hx
    obtain ⟨_, ⟨U, hU, rfl⟩, hpxU, hUsub⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hpx (U₁.toOpens ⊓ U₂.toOpens).isOpen
    exact Opens.mem_iSup.mpr ⟨⟨⟨U, hU⟩, hUsub⟩, ⟨hx, hpxU⟩⟩
  refine P.sheaf.eq_of_locally_eq' (fun r : AffRef ↦ O ⊓ p ⁻¹ᵁ r.1.toOpens) O
    (fun _ ↦ homOfLE inf_le_left) hcov_O _ _ fun ⟨U, hUsub⟩ ↦ ?_
  let O' : P.Opens := O ⊓ p ⁻¹ᵁ U.toOpens
  have hO'_le_O : O' ≤ O := inf_le_left
  have hO'_le_pU : O' ≤ p ⁻¹ᵁ U.toOpens := inf_le_right
  have hU₁ : U.toOpens ≤ U₁.toOpens := hUsub.trans inf_le_left
  have hU₂ : U.toOpens ≤ U₂.toOpens := hUsub.trans inf_le_right
  -- Step 2: Identify restrictions of `u₂` and `u₁` on `O'` via downstairs and `Q`-overlap units.
  have he₁' : L.obj.nonvanishingLocus (L.obj.presheaf.map (homOfLE hU₁).op e₁) = U.toOpens :=
    nonvanishingLocus_map_of_le L.obj hU₁ he₁
  obtain ⟨v, hv, -⟩ := existsUnique_units_smul_eq_of_nonvanishingLocus_eq L
    (e' := L.obj.presheaf.map (homOfLE hU₂).op e₂) he₁'
    (nonvanishingLocus_map_of_le L.obj hU₂ he₂)
  have hg₂_eq := cocycle_pullbackSectionsLE_eq_appLE p L hW₁_p hW₂_p hO'_le_O hO'_le_pU
    hU₁ hU₂ e₁ e₂ he₁ u₂ hu₂ (v : Γ(X, U.toOpens)) hv
  obtain ⟨w₁, hw₁, -⟩ := existsUnique_units_smul_eq_of_nonvanishingLocus_eq M_A
    (U := V₁ ⊓ V₂)
    (e := M_A.obj.presheaf.map (homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁)).op sA₁)
    (e' := M_A.obj.presheaf.map (homOfLE (inf_le_right : V₁ ⊓ V₂ ≤ V₂)).op sA₂)
    (nonvanishingLocus_map_of_le M_A.obj inf_le_left hsA₁)
    (nonvanishingLocus_map_of_le M_A.obj inf_le_right hsA₂)
  have hO'_le_τV : O' ≤ τ ⁻¹ᵁ (V₁ ⊓ V₂) :=
    hO'_le_O.trans (le_inf (inf_le_left.trans hW₁_τ) (inf_le_right.trans hW₂_τ))
  have hg₁_eq := cocycle_pullbackSectionsLE_eq_appLE τ M_A hW₁_τ hW₂_τ hO'_le_O hO'_le_τV
    inf_le_left inf_le_right sA₁ sA₂ hsA₁ u₁ hu₁ (w₁ : Γ(Q, V₁ ⊓ V₂)) hw₁
  -- Step 3: Transport `w₁` and `v` across the chartwise twist hom and cancel on `O'`.
  have hw₁' : (w₁ : Γ(Q, V₁ ⊓ V₂)) • (A.obj.relativeProjTwistingSheaf 1).presheaf.map
      (homOfLE ((inf_le_left : V₁ ⊓ V₂ ≤ V₁).trans hV₁)).op
      ((A.obj.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U₁.toOpens a₁) =
    (A.obj.relativeProjTwistingSheaf 1).presheaf.map
      (homOfLE ((inf_le_right : V₁ ⊓ V₂ ≤ V₂).trans hV₂)).op
      ((A.obj.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U₂.toOpens a₂) := by
    cases M_A with | mk M_A_obj hM_A_inv =>
    dsimp only at hMA hsA₁_eq hsA₂_eq hw₁
    subst hMA; subst hsA₁_eq; subst hsA₂_eq
    exact smul_map_of_map_eq (A.obj.relativeProjTwistingSheaf 1) hV₁ hV₂
      (inf_le_left : V₁ ⊓ V₂ ≤ V₁) (inf_le_right : V₁ ⊓ V₂ ≤ V₂) _ _ _ hw₁
  have hu₃' := map_smul_of_map_eq ((A.twist L).obj.relativeProjTwistingSheaf 1) hW₁_p hW₂_p
    (inf_le_left : O ≤ W₁) (inf_le_right : O ≤ W₂) hO'_le_O
    (hO'_le_pU.trans (Set.preimage_mono hU₁)) (hO'_le_pU.trans (Set.preimage_mono hU₂))
    _ _ u₃ hu₃
  obtain ⟨hb₁, hb₂⟩ := twist_sections_degOne_eq A L U₁ U₂ U hU₁ hU₂ e₁ e₂ a₁ a₂ v hv
  have hcomm : (Proj.map (twistSectionsGradedHom A L U.toOpens
        (L.obj.presheaf.map (homOfLE hU₁).op e₁))
        (irrelevant_le_map_twistSectionsGradedHom A L _ he₁') :
        Proj ((A.twist L).obj.gradedSectionsGrading U.toOpens) ⟶
          Proj (A.obj.gradedSectionsGrading U.toOpens)) ≫
        colimit.ι A.obj.relativeProjGluingData.functor U =
      colimit.ι (A.twist L).obj.relativeProjGluingData.functor U ≫ τ := by
    have h := (relativeProjCover_f_relativeProjTwistIso_hom A L U _ he₁').symm
    rwa [projTwistSectionsIso_hom] at h
  have hM₃_eq := section_smul_eq_of_chart_gradedHom A.obj (A.twist L).obj τ
    (relativeProjTwistIso_hom_relativeProjToBase A L) U₁ U₂ U hU₁ hU₂ a₁ a₂
    (twistSectionsComponentLinearMap A L U₁.toOpens e₁ 1 a₁)
    (twistSectionsComponentLinearMap A L U₂.toOpens e₂ 1 a₂)
    (twistSectionsGradedHom A L U.toOpens (L.obj.presheaf.map (homOfLE hU₁).op e₁))
    (irrelevant_le_map_twistSectionsGradedHom A L _ he₁') hcomm O' hO'_le_pU (V₁ ⊓ V₂)
    (inf_le_left.trans hV₁) (inf_le_right.trans hV₂) hO'_le_τV (w₁ : Γ(Q, V₁ ⊓ V₂)) hw₁'
    (v : Γ(X, U.toOpens)) hb₁ hb₂
  have hmul : P.presheaf.map (homOfLE hO'_le_O).op (u₁ * u₂) =
      τ.appLE (V₁ ⊓ V₂) O' hO'_le_τV (w₁ : Γ(Q, V₁ ⊓ V₂)) *
        p.appLE U.toOpens O' hO'_le_pU (v : Γ(X, U.toOpens)) := by
    rw [map_mul (P.presheaf.map (homOfLE hO'_le_O).op).hom, hg₁_eq, hg₂_eq]
  exact (eq_of_smul_res_relativeProjToTwistingSheaf (A.twist L).obj hAL U₁
    (twistSectionsComponentLinearMap A L U₁.toOpens e₁ 1 a₁) O'
    (hO'_le_pU.trans (Set.preimage_mono hU₁)) (hW₁_eq ▸ hO'_le_O.trans inf_le_left)
    (hu₃'.symm.trans hM₃_eq.symm)).trans hmul.symm

private lemma relativeProjTwistingClass_twist_one (A : GradedQuasicoherentAlgebra X)
    (hA : A.obj.IsGeneratedInDegreeOne) (L : InvertibleSheaf X) :
    (A.twist L).obj.relativeProjTwistingClass ((isGeneratedInDegreeOne_twist_iff A L).mpr hA) 1 =
      LineBundleClass.pullback (relativeProjTwistIso A L).hom
        (A.obj.relativeProjTwistingClass hA 1) *
        LineBundleClass.pullback (A.twist L).obj.relativeProjToBase (LineBundleClass.mk L) := by
  let hAL := (isGeneratedInDegreeOne_twist_iff A L).mpr hA
  let P := (A.twist L).obj.relativeProj
  let Q := A.obj.relativeProj
  let τ : P ⟶ Q := (relativeProjTwistIso A L).hom
  let p : P ⟶ X := (A.twist L).obj.relativeProjToBase
  let q : Q ⟶ X := A.obj.relativeProjToBase
  let M₃ : InvertibleSheaf P :=
    ⟨(A.twist L).obj.relativeProjTwistingSheaf 1,
      (A.twist L).obj.isInvertible_relativeProjTwistingSheaf hAL 1⟩
  let M_A : InvertibleSheaf Q :=
    ⟨A.obj.relativeProjTwistingSheaf 1, A.obj.isInvertible_relativeProjTwistingSheaf hA 1⟩
  have : SheafOfModules.isInvertible P M₃.obj := M₃.property
  have : SheafOfModules.isInvertible Q M_A.obj := M_A.property
  let M₁ : InvertibleSheaf P := (InvertibleSheaf.pullback τ).obj M_A
  let M₂ : InvertibleSheaf P := (InvertibleSheaf.pullback p).obj L
  -- Step 1: Build the joint trivializing open cover `W k` of `P` from `(U, e, a)`.
  let Idx : Type u := Σ c : TrivializingAffineChart L, Γ(A.obj.X 1, c.1.1.toOpens)
  let bSec (k : Idx) : Γ((A.twist L).obj.X 1, k.1.1.1.toOpens) :=
    twistSectionsComponentLinearMap A L k.1.1.1.toOpens k.1.1.2 1 k.2
  let V (k : Idx) : Q.Opens :=
    A.obj.relativeProjCover.f k.1.1.1 ''ᵁ
      Proj.basicOpen (A.obj.gradedSectionsGrading k.1.1.1.toOpens) (DirectSum.of _ 1 k.2)
  let W (k : Idx) : P.Opens :=
    (A.twist L).obj.relativeProjCover.f k.1.1.1 ''ᵁ
      Proj.basicOpen ((A.twist L).obj.gradedSectionsGrading k.1.1.1.toOpens)
        (DirectSum.of _ 1 (bSec k))
  have hW_le_p (k : Idx) : W k ≤ p ⁻¹ᵁ k.1.1.1.toOpens :=
    ((A.twist L).obj.relativeProjToBase_preimage k.1.1.1).symm ▸ Scheme.Hom.image_le_opensRange _ _
  have hV_le_q (k : Idx) : V k ≤ q ⁻¹ᵁ k.1.1.1.toOpens :=
    (A.obj.relativeProjToBase_preimage k.1.1.1).symm ▸ Scheme.Hom.image_le_opensRange _ _
  have hpre_basic (U : X.AffineZariskiSite) (e : Γ(L.obj, U.toOpens))
      (he : L.obj.nonvanishingLocus e = U.toOpens) (a : Γ(A.obj.X 1, U.toOpens)) :
      (projTwistSectionsIso A L e he).hom ⁻¹ᵁ
          Proj.basicOpen (A.obj.gradedSectionsGrading U.toOpens) (DirectSum.of _ 1 a) =
        Proj.basicOpen ((A.twist L).obj.gradedSectionsGrading U.toOpens)
          (DirectSum.of _ 1 (twistSectionsComponentLinearMap A L U.toOpens e 1 a)) := by
    rw [projTwistSectionsIso_hom, Proj.map_preimage_basicOpen,
      twistSectionsGradedHom_apply, twistSectionsAlgHom_of]
  have hW_le_τV (k : Idx) : W k ≤ τ ⁻¹ᵁ V k := by
    rintro _ ⟨y, hy, rfl⟩
    change τ.base (((A.twist L).obj.relativeProjCover.f k.1.1.1).base y) ∈ V k
    have hpt : τ.base (((A.twist L).obj.relativeProjCover.f k.1.1.1).base y) =
        (A.obj.relativeProjCover.f k.1.1.1).base
          ((projTwistSectionsIso A L k.1.1.2 k.1.2).hom.base y) :=
      congrArg (fun f : Proj ((A.twist L).obj.gradedSectionsGrading k.1.1.1.toOpens) ⟶ Q ↦ f.base y)
        (relativeProjCover_f_relativeProjTwistIso_hom A L k.1.1.1 k.1.1.2 k.1.2)
    rw [hpt]
    refine ⟨(projTwistSectionsIso A L k.1.1.2 k.1.2).hom.base y, ?_, rfl⟩
    exact ((hpre_basic k.1.1.1 k.1.1.2 k.1.2 k.2).symm ▸ hy :
      y ∈ (projTwistSectionsIso A L k.1.1.2 k.1.2).hom ⁻¹ᵁ
        Proj.basicOpen (A.obj.gradedSectionsGrading k.1.1.1.toOpens) (DirectSum.of _ 1 k.2))
  have hW_cov : IsOpenCover W := IsOpenCover.mk <| top_unique fun x _ ↦ by
    obtain ⟨U, e, he, hxU, -⟩ := exists_affine_nonvanishing_mem L (Opens.mem_top (p.base x))
    obtain ⟨y, rfl⟩ : x ∈ ((A.twist L).obj.relativeProjCover.f U).opensRange :=
      ((A.twist L).obj.relativeProjToBase_preimage U).symm ▸ hxU
    have htop := Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top (A.obj.gradedSectionsGrading U.toOpens)
      (CommMon.isGeneratedInDegreeOne_iff.mp hA U.toOpens U.2)
    obtain ⟨⟨f, hf⟩, hfz⟩ := Opens.mem_iSup.mp
      (htop.ge (Set.mem_univ ((projTwistSectionsIso A L e he).hom.base y)))
    obtain ⟨a, rfl⟩ := DirectSum.mem_summand.mp hf
    exact Opens.mem_iSup.mpr ⟨⟨⟨⟨U, e⟩, he⟩, a⟩, ⟨y, (hpre_basic U e he a) ▸ hfz, rfl⟩⟩
  -- Step 2: Construct nowhere-vanishing local basis sections for `M₃`, `M₁`, and `M₂` on `W k`.
  let sA (k : Idx) : Γ(M_A.obj, V k) :=
    (A.obj.relativeProjTwistingSheaf 1).presheaf.map (homOfLE (hV_le_q k)).op
      ((A.obj.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app k.1.1.1.toOpens k.2)
  have hsA (k : Idx) : M_A.obj.nonvanishingLocus (sA k) = V k :=
    nonvanishingLocus_res_relativeProjToTwistingSheaf A.obj hA k.1.1.1 k.2
  let s₃ (k : Idx) : Γ(M₃.obj, W k) :=
    ((A.twist L).obj.relativeProjTwistingSheaf 1).presheaf.map (homOfLE (hW_le_p k)).op
      (((A.twist L).obj.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app k.1.1.1.toOpens
        (bSec k))
  have hs₃ (k : Idx) : M₃.obj.nonvanishingLocus (s₃ k) = W k :=
    nonvanishingLocus_res_relativeProjToTwistingSheaf (A.twist L).obj hAL k.1.1.1 (bSec k)
  let s₁ (k : Idx) : Γ(M₁.obj, W k) := τ.pullbackSectionsLE M_A.obj (V k) (W k) (hW_le_τV k) (sA k)
  have hs₁ (k : Idx) : M₁.obj.nonvanishingLocus (s₁ k) = W k :=
    nonvanishingLocus_pullbackSectionsLE_of_le τ M_A (hW_le_τV k) (hsA k)
  let s₂ (k : Idx) : Γ(M₂.obj, W k) :=
    p.pullbackSectionsLE L.obj k.1.1.1.toOpens (W k) (hW_le_p k) k.1.1.2
  have hs₂ (k : Idx) : M₂.obj.nonvanishingLocus (s₂ k) = W k :=
    nonvanishingLocus_pullbackSectionsLE_of_le p L (hW_le_p k) k.1.2
  -- Step 3: Extract unit 1-cocycles and compare `g₃ = g₁ * g₂`.
  obtain ⟨g₁, hg₁⟩ := exists_unitOneCocycle_of_localBasis W M₁ s₁ hs₁
  obtain ⟨g₂, hg₂⟩ := exists_unitOneCocycle_of_localBasis W M₂ s₂ hs₂
  obtain ⟨g₃, hg₃⟩ := exists_unitOneCocycle_of_localBasis W M₃ s₃ hs₃
  have hg_eq : g₃ = g₁ * g₂ := Subtype.ext <| funext₂ fun k₁ k₂ ↦ Units.ext <|
    twist_cocycle_eq_mul_on_overlap A hA L k₁.1.1.1 k₂.1.1.1 k₁.1.1.2 k₁.1.2 k₂.1.1.2 k₂.1.2
      k₁.2 k₂.2 (V k₁) (V k₂) (hV_le_q k₁) (hV_le_q k₂) (W k₁) (W k₂) rfl
      (hW_le_p k₁) (hW_le_p k₂) (hW_le_τV k₁) (hW_le_τV k₂) M_A rfl
      (sA k₁) (sA k₂) (hsA k₁) (hsA k₂) rfl rfl
      (g₁.1 k₁ k₂) (g₂.1 k₁ k₂) (g₃.1 k₁ k₂) (hg₁ k₁ k₂) (hg₂ k₁ k₂) (hg₃ k₁ k₂)
  rw [(A.twist L).obj.relativeProjTwistingClass_one hAL,
    (A.twist L).obj.relativeProjTwistingInvertibleSheaf_def hAL 1,
    lineBundleClass_eq_gluedInvertibleSheaf W hW_cov M₃ s₃ hs₃ g₃ hg₃, hg_eq,
    (LineBundleClass.mk_eq_mk_iff.mpr ⟨gluedInvertibleSheafTensorIso W hW_cov g₁ g₂⟩).symm,
    LineBundleClass.mk_tensorProduct,
    ← lineBundleClass_eq_gluedInvertibleSheaf W hW_cov M₁ s₁ hs₁ g₁ hg₁,
    ← lineBundleClass_eq_gluedInvertibleSheaf W hW_cov M₂ s₂ hs₂ g₂ hg₂,
    A.obj.relativeProjTwistingClass_one hA, A.obj.relativeProjTwistingInvertibleSheaf_def hA 1,
    LineBundleClass.pullback_mk, LineBundleClass.pullback_mk]

/-! ### Picard shift formulas and nontrivial witness -/

/-- **Picard shift formula for twisted relative `Proj`.** Whenever $\mathcal{A}$ is generated in
degree one, for every integer $n \in \mathbb{Z}$ one has in
$\mathrm{Pic}(\mathrm{Proj}_X(\mathcal{A}_{(\mathcal{L})}))$:
$[\mathcal{O}_{\mathrm{Proj}_X(\mathcal{A}_{(\mathcal{L})})}(n)] =
\tau_{\mathcal{A}, \mathcal{L}}^*[\mathcal{O}_{\mathrm{Proj}_X(\mathcal{A})}(n)] \cdot
(p_{\mathcal{A}_{(\mathcal{L})}}^*[\mathcal{L}])^n.$ -/
theorem relativeProjTwistingClass_twist (A : GradedQuasicoherentAlgebra X)
    (hA : A.obj.IsGeneratedInDegreeOne) (L : InvertibleSheaf X) (n : ℤ) :
    (A.twist L).obj.relativeProjTwistingClass ((isGeneratedInDegreeOne_twist_iff A L).mpr hA) n =
      LineBundleClass.pullback (relativeProjTwistIso A L).hom
        (A.obj.relativeProjTwistingClass hA n) *
        (LineBundleClass.pullback (A.twist L).obj.relativeProjToBase
          (LineBundleClass.mk L)) ^ n := by
  rw [CommMon.relativeProjTwistingClass_eq_zpow _ _ n,
    A.obj.relativeProjTwistingClass_eq_zpow hA n,
    relativeProjTwistingClass_twist_one A hA L, mul_zpow]
  congr 1
  rw [← LineBundleClass.pullbackHom_apply, ← LineBundleClass.pullbackHom_apply, map_zpow]

/-- **Picard shift formula for twisted projective bundles.** For every quasicoherent
$\mathcal{O}_X$-module $\mathcal{E}$, invertible sheaf $\mathcal{L}$, and integer
$n \in \mathbb{Z}$, one has in $\mathrm{Pic}(\mathbb{P}_X(\mathcal{E} \otimes \mathcal{L}))$:
$[\mathcal{O}_{\mathbb{P}_X(\mathcal{E} \otimes \mathcal{L})}(n)] =
\tau_{\mathcal{E}, \mathcal{L}}^*[\mathcal{O}_{\mathbb{P}_X(\mathcal{E})}(n)] \cdot
(\pi_{\mathcal{E} \otimes \mathcal{L}}^*[\mathcal{L}])^n.$ -/
theorem projectiveBundleTwistingClass_tensor_invertible {X : Scheme.{u}}
    (E : QuasicoherentSheaf X) (L : InvertibleSheaf X) (n : ℤ) :
    X.projectiveBundleTwistingClass (E ⊗ L.toQuasicoherent) n =
      LineBundleClass.pullback (projectiveBundleTwistIso E L).hom
        (X.projectiveBundleTwistingClass E n) *
        (LineBundleClass.pullback (X.projectiveBundleToBase (E ⊗ L.toQuasicoherent))
          (LineBundleClass.mk L)) ^ n := by
  let A := (gradedSymmetricAlgebra X).obj E
  let hA : A.obj.IsGeneratedInDegreeOne := X.isGeneratedInDegreeOne_gradedSymmetricAlgebra E
  let hAL : (A.twist L).obj.IsGeneratedInDegreeOne :=
    (isGeneratedInDegreeOne_twist_iff A L).mpr hA
  let hEL : ((gradedSymmetricAlgebra X).obj (E ⊗ L.toQuasicoherent)).obj.IsGeneratedInDegreeOne :=
    X.isGeneratedInDegreeOne_gradedSymmetricAlgebra (E ⊗ L.toQuasicoherent)
  let e : (gradedSymmetricAlgebra X).obj (E ⊗ L.toQuasicoherent) ≅ A.twist L :=
    gradedSymmetricAlgebraTwistIso E L
  let φ := (relativeProjIsoOfIso e.symm).hom
  have hEL_eq : X.projectiveBundleTwistingClass (E ⊗ L.toQuasicoherent) n =
      ((gradedSymmetricAlgebra X).obj (E ⊗ L.toQuasicoherent)).obj.relativeProjTwistingClass
        hEL n := by
    rw [X.projectiveBundleTwistingClass_def, CommMon.relativeProjTwistingClass_def]; rfl
  have hE_eq : X.projectiveBundleTwistingClass E n = A.obj.relativeProjTwistingClass hA n := by
    rw [X.projectiveBundleTwistingClass_def, CommMon.relativeProjTwistingClass_def]; rfl
  have hφ_pull : LineBundleClass.pullback φ ((A.twist L).obj.relativeProjTwistingClass hAL n) =
      ((gradedSymmetricAlgebra X).obj (E ⊗ L.toQuasicoherent)).obj.relativeProjTwistingClass
        hEL n := by
    rw [show φ = CommMon.relativeProjMap e.symm.hom.hom
        (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso (objIsoOfIso e.symm).hom U) from
      relativeProjIsoOfIso_hom e.symm]
    exact CommMon.pullback_relativeProjMap_relativeProjTwistingClass _ _ hAL hEL n
  rw [hEL_eq, hE_eq, ← hφ_pull, relativeProjTwistingClass_twist A hA L n,
    ← LineBundleClass.pullbackHom_apply, map_mul, map_zpow, LineBundleClass.pullbackHom_apply,
    LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
    relativeProjIsoOfIso_hom_relativeProjToBase e.symm, projectiveBundleTwistIso_def]
  rfl

/-- **Nontrivial Picard shift witness over $\mathbb{P}^1_{\mathbb{Q}}$.** For
$X = \mathbb{P}^1_{\mathbb{Q}}$, $\mathcal{E} = \mathcal{O}_X$, and
$\mathcal{L} = \mathcal{O}_{\mathbb{P}^1_{\mathbb{Q}}}(1)$, the canonical twist isomorphism
$\tau_{\mathcal{E}, \mathcal{L}} : \mathbb{P}_X(\mathcal{E} \otimes \mathcal{L}) \cong
\mathbb{P}_X(\mathcal{E})$ commutes with the structure morphisms to $X$, while the Picard shift
factor $\pi_{\mathcal{E} \otimes \mathcal{L}}^*[\mathcal{L}]$ is nontrivial in
$\mathrm{Pic}(\mathbb{P}_X(\mathcal{E} \otimes \mathcal{L}))$. -/
theorem projectiveBundleTwistIso_picardShift_ne_one_projectiveLine_rat :
    let X : Scheme.{0} := projectiveLine ℚ
    let E : QuasicoherentSheaf X := 𝟙_ (QuasicoherentSheaf X)
    let L : InvertibleSheaf X :=
      ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1,
        inferInstance⟩
    (projectiveBundleTwistIso E L).hom ≫ X.projectiveBundleToBase E =
        X.projectiveBundleToBase (E ⊗ L.toQuasicoherent) ∧
      LineBundleClass.pullback (X.projectiveBundleToBase (E ⊗ L.toQuasicoherent))
        (LineBundleClass.mk L) ≠ 1 := by
  intro X E L
  refine ⟨projectiveBundleTwistIso_hom_toBase E L, fun h1 ↦ ?_⟩
  have hIsoE : IsIso (X.projectiveBundleToBase E) :=
    isIso_relativeProjToBase_gradedSymmetricAlgebra_unit X
  have hIsoEL : IsIso (X.projectiveBundleToBase (E ⊗ L.toQuasicoherent)) := by
    rw [← projectiveBundleTwistIso_hom_toBase E L]
    infer_instance
  have hL1 : LineBundleClass.mk L = 1 := by
    have h := congrArg
      (LineBundleClass.pullback (inv (X.projectiveBundleToBase (E ⊗ L.toQuasicoherent)))) h1
    rw [LineBundleClass.pullback_comp, IsIso.inv_hom_id, LineBundleClass.pullback_id,
      LineBundleClass.pullback_one] at h
    exact h
  have hdeg := congrArg (LineBundleClass.eulerDegree ℚ) hL1
  rw [LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_one,
    projectiveLine.eulerDegree_twistingSheaf ℚ 1] at hdeg
  exact one_ne_zero hdeg

end PaperLib.AlgebraicGeometry
