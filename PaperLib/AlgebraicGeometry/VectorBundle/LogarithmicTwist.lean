module

public import PaperLib.AlgebraicGeometry.Differential.Logarithmic
public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence

import PaperLib.AlgebraicGeometry.ModuliCurveK3.BundleExactness
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Closed
import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Gluing, Open-Locus Isomorphisms, and Twisted Inclusions of Logarithmic Cotangent Sheaves

Sheaf-of-modules and logarithmic-differential tools over a field `K` under standard Lean axioms:
two-open-cover gluing in `X.Modules`, the open-locus isomorphism `Ω¹_{X/K} ⟶ Ω¹_X(log D)` away
from `D.support`, the duality pairing between `Ω¹_X(log D)` and `𝒯_X(-log D)`, and the twisted
logarithmic cotangent inclusion `Ω¹_X(log (D * E)) ⊗ 𝒪_X(-E) ⟶ Ω¹_X(log D)` for an effective
Cartier divisor `E`.

## Main definitions

* `PaperLib.AlgebraicGeometry.glueHomOfTwoCover`
* `PaperLib.AlgebraicGeometry.cotangentToLogCotangentSectionsEquivOfDisjoint`
* `PaperLib.AlgebraicGeometry.logCotangentPairApp`
* `PaperLib.AlgebraicGeometry.idealSheafMulLogTangent`
* `PaperLib.AlgebraicGeometry.divisorLineBundleDualIsoIdealSheaf`
* `PaperLib.AlgebraicGeometry.logCotangentTwistInclusion`
* `PaperLib.AlgebraicGeometry.logCotangentDualEquiv`
* `PaperLib.AlgebraicGeometry.twistTensorEquivOfSpan`

## Main results

* `PaperLib.AlgebraicGeometry.glueHomOfTwoCover_app_of_le_left`
* `PaperLib.AlgebraicGeometry.glueHomOfTwoCover_app_of_le_right`
* `PaperLib.AlgebraicGeometry.disjoint_support_of_ideal_eq_top`
* `PaperLib.AlgebraicGeometry.isIso_cotangentToLogCotangent_app_of_disjoint`
* `PaperLib.AlgebraicGeometry.cotangentToLogCotangentSectionsEquivOfDisjoint_apply`
* `PaperLib.AlgebraicGeometry.cotangentToLogCotangentSectionsEquivOfDisjoint_symm_apply`
* `PaperLib.AlgebraicGeometry.logCotangentPairApp_cotangentToLogCotangent`
* `PaperLib.AlgebraicGeometry.idealSheafMulLogTangent_app_tmul`
* `PaperLib.AlgebraicGeometry.isIso_ihomComparison_sectionsFunctor_unit`
* `PaperLib.AlgebraicGeometry.logCotangentDualEquiv_apply`
* `PaperLib.AlgebraicGeometry.logCotangentPairApp_twistInclusion_span`
* `PaperLib.AlgebraicGeometry.isIso_sectionsFunctor_logCotangentTwistInclusion_of_disjoint`

## References

* P. Deligne, *Équations différentielles à points singuliers réguliers*, LNM 163, Springer, 1970.
* H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Ch. II, §§5, 8.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open Opposite TopologicalSpace TauCeti.AlgebraicGeometry TauCeti.SmoothPair

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Two-Open-Cover Gluing for Morphisms in `X.Modules` -/

section TwoOpenGluing

variable {X : Scheme.{u}} {M N : X.Modules} {U V : X.Opens}
  (hcov : U ⊔ V = ⊤)
  (appU : ∀ (W : X.Opens), W ≤ U → (Γ(M, W) →ₗ[Γ(X, W)] Γ(N, W)))
  (appV : ∀ (W : X.Opens), W ≤ V → (Γ(M, W) →ₗ[Γ(X, W)] Γ(N, W)))
  (hnatU : ∀ {W₁ W₂ : X.Opens} (i : W₁ ⟶ W₂) (h₂ : W₂ ≤ U) (s : Γ(M, W₂)),
    N.presheaf.map i.op (appU W₂ h₂ s) = appU W₁ (i.le.trans h₂) (M.presheaf.map i.op s))
  (hnatV : ∀ {W₁ W₂ : X.Opens} (i : W₁ ⟶ W₂) (h₂ : W₂ ≤ V) (s : Γ(M, W₂)),
    N.presheaf.map i.op (appV W₂ h₂ s) = appV W₁ (i.le.trans h₂) (M.presheaf.map i.op s))
  (hUV : ∀ (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V) (s : Γ(M, W)), appU W hU s = appV W hV s)

include hcov hnatU hnatV hUV in
private lemma twoCover_existsUnique (W : X.Opens) (s : Γ(M, W)) :
    ∃! t : Γ(N, W), N.presheaf.map (homOfLE inf_le_left : W ⊓ U ⟶ W).op t =
        appU (W ⊓ U) inf_le_right (M.presheaf.map (homOfLE inf_le_left).op s) ∧
      N.presheaf.map (homOfLE inf_le_left : W ⊓ V ⟶ W).op t =
        appV (W ⊓ V) inf_le_right (M.presheaf.map (homOfLE inf_le_left).op s) := by
  let NS : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨N.presheaf, N.isSheaf⟩
  let O : Bool → X.Opens := fun b ↦ match b with | true => W ⊓ U | false => W ⊓ V
  have hle : W ≤ iSup O := fun x hxW ↦
    (hcov ▸ Opens.mem_top x : x ∈ U ⊔ V).elim (fun h ↦ Opens.mem_iSup.mpr ⟨true, hxW, h⟩)
      (fun h ↦ Opens.mem_iSup.mpr ⟨false, hxW, h⟩)
  let fO : ∀ b : Bool, O b ⟶ W := fun b ↦ by cases b <;> exact homOfLE inf_le_left
  let sf : ∀ b : Bool, Γ(N, O b) := fun b ↦ match b with
    | true => appU (W ⊓ U) inf_le_right (M.presheaf.map (homOfLE inf_le_left).op s)
    | false => appV (W ⊓ V) inf_le_right (M.presheaf.map (homOfLE inf_le_left).op s)
  have hcpt : TopCat.Presheaf.IsCompatible N.presheaf O sf := by
    intro b₁ b₂; cases b₁ <;> cases b₂ <;> dsimp only [O, sf]
    · rw [show (W ⊓ V).infLELeft _ = (W ⊓ V).infLERight _ from Subsingleton.elim _ _]
    · rw [hnatV _ inf_le_right, hnatU _ inf_le_right, ← Functor.map_comp_apply,
        ← Functor.map_comp_apply, ← op_comp, ← op_comp,
        show (W ⊓ V).infLELeft (W ⊓ U) ≫ homOfLE inf_le_left =
          (W ⊓ V).infLERight (W ⊓ U) ≫ homOfLE inf_le_left from Subsingleton.elim _ _]
      exact (hUV _ (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right) _).symm
    · rw [hnatU _ inf_le_right, hnatV _ inf_le_right, ← Functor.map_comp_apply,
        ← Functor.map_comp_apply, ← op_comp, ← op_comp,
        show (W ⊓ U).infLELeft (W ⊓ V) ≫ homOfLE inf_le_left =
          (W ⊓ U).infLERight (W ⊓ V) ≫ homOfLE inf_le_left from Subsingleton.elim _ _]
      exact hUV _ (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right) _
    · rw [show (W ⊓ U).infLELeft _ = (W ⊓ U).infLERight _ from Subsingleton.elim _ _]
  obtain ⟨t, ht, huniq⟩ := NS.existsUnique_gluing' O W fO hle sf hcpt
  exact ⟨t, ⟨ht true, ht false⟩, fun y hy ↦ huniq y fun b ↦ by cases b; exacts [hy.2, hy.1]⟩

private noncomputable def twoCoverSection (W : X.Opens) (s : Γ(M, W)) : Γ(N, W) :=
  (twoCover_existsUnique hcov appU appV hnatU hnatV hUV W s).choose

private lemma twoCoverSection_res_left {W W' : X.Opens} (i : W' ⟶ W) (hW'U : W' ≤ U)
    (s : Γ(M, W)) :
    N.presheaf.map i.op (twoCoverSection hcov appU appV hnatU hnatV hUV W s) =
      appU W' hW'U (M.presheaf.map i.op s) := by
  dsimp only [twoCoverSection]
  have hspec := (twoCover_existsUnique hcov appU appV hnatU hnatV hUV W s).choose_spec.1.1
  rw [show i = (homOfLE (le_inf i.le hW'U) : W' ⟶ W ⊓ U) ≫ homOfLE inf_le_left from
    Subsingleton.elim _ _, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hspec,
    hnatU _ inf_le_right]

private lemma twoCoverSection_res_right {W W' : X.Opens} (i : W' ⟶ W) (hW'V : W' ≤ V)
    (s : Γ(M, W)) :
    N.presheaf.map i.op (twoCoverSection hcov appU appV hnatU hnatV hUV W s) =
      appV W' hW'V (M.presheaf.map i.op s) := by
  dsimp only [twoCoverSection]
  have hspec := (twoCover_existsUnique hcov appU appV hnatU hnatV hUV W s).choose_spec.1.2
  rw [show i = (homOfLE (le_inf i.le hW'V) : W' ⟶ W ⊓ V) ≫ homOfLE inf_le_left from
    Subsingleton.elim _ _, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hspec,
    hnatV _ inf_le_right]

include hcov in
private lemma twoCover_ext {W : X.Opens} {t₁ t₂ : Γ(N, W)}
    (hL : N.presheaf.map (homOfLE inf_le_left : W ⊓ U ⟶ W).op t₁ =
      N.presheaf.map (homOfLE inf_le_left : W ⊓ U ⟶ W).op t₂)
    (hR : N.presheaf.map (homOfLE inf_le_left : W ⊓ V ⟶ W).op t₁ =
      N.presheaf.map (homOfLE inf_le_left : W ⊓ V ⟶ W).op t₂) : t₁ = t₂ :=
  N.isSheaf.section_ext fun x hxW ↦
    (hcov ▸ Opens.mem_top x : x ∈ U ⊔ V).elim (fun h ↦ ⟨W ⊓ U, inf_le_left, ⟨hxW, h⟩, hL⟩)
      (fun h ↦ ⟨W ⊓ V, inf_le_left, ⟨hxW, h⟩, hR⟩)

private lemma twoCoverSection_add (W : X.Opens) (s₁ s₂ : Γ(M, W)) :
    twoCoverSection hcov appU appV hnatU hnatV hUV W (s₁ + s₂) =
      twoCoverSection hcov appU appV hnatU hnatV hUV W s₁ +
        twoCoverSection hcov appU appV hnatU hnatV hUV W s₂ :=
  twoCover_ext hcov
    (by rw [map_add, twoCoverSection_res_left hcov appU appV hnatU hnatV hUV _ inf_le_right,
      twoCoverSection_res_left hcov appU appV hnatU hnatV hUV _ inf_le_right,
      twoCoverSection_res_left hcov appU appV hnatU hnatV hUV _ inf_le_right, map_add, map_add])
    (by rw [map_add, twoCoverSection_res_right hcov appU appV hnatU hnatV hUV _ inf_le_right,
      twoCoverSection_res_right hcov appU appV hnatU hnatV hUV _ inf_le_right,
      twoCoverSection_res_right hcov appU appV hnatU hnatV hUV _ inf_le_right, map_add, map_add])

private lemma twoCoverSection_smul (W : X.Opens) (r : Γ(X, W)) (s : Γ(M, W)) :
    twoCoverSection hcov appU appV hnatU hnatV hUV W (r • s) =
      r • twoCoverSection hcov appU appV hnatU hnatV hUV W s :=
  twoCover_ext hcov
    (by rw [Scheme.Modules.map_smul N _ r,
      twoCoverSection_res_left hcov appU appV hnatU hnatV hUV _ inf_le_right,
      twoCoverSection_res_left hcov appU appV hnatU hnatV hUV _ inf_le_right,
      Scheme.Modules.map_smul M _ r, map_smul])
    (by rw [Scheme.Modules.map_smul N _ r,
      twoCoverSection_res_right hcov appU appV hnatU hnatV hUV _ inf_le_right,
      twoCoverSection_res_right hcov appU appV hnatU hnatV hUV _ inf_le_right,
      Scheme.Modules.map_smul M _ r, map_smul])

private lemma twoCoverSection_naturality {W₁ W₂ : X.Opens} (j : W₁ ⟶ W₂) (s : Γ(M, W₂)) :
    N.presheaf.map j.op (twoCoverSection hcov appU appV hnatU hnatV hUV W₂ s) =
      twoCoverSection hcov appU appV hnatU hnatV hUV W₁ (M.presheaf.map j.op s) :=
  twoCover_ext hcov
    (by rw [← Functor.map_comp_apply, ← op_comp,
      twoCoverSection_res_left hcov appU appV hnatU hnatV hUV (_ ≫ j) inf_le_right,
      twoCoverSection_res_left hcov appU appV hnatU hnatV hUV _ inf_le_right,
      ← Functor.map_comp_apply, ← op_comp])
    (by rw [← Functor.map_comp_apply, ← op_comp,
      twoCoverSection_res_right hcov appU appV hnatU hnatV hUV (_ ≫ j) inf_le_right,
      twoCoverSection_res_right hcov appU appV hnatU hnatV hUV _ inf_le_right,
      ← Functor.map_comp_apply, ← op_comp])

/-- Glue a morphism `M ⟶ N` in `X.Modules` from natural families of linear maps defined on all opens
contained in `U` and in `V`, agreeing on `U ⊓ V`, where `U ⊔ V = ⊤`. -/
noncomputable def glueHomOfTwoCover : M ⟶ N :=
  SheafOfModules.Hom.mk
    { app := fun W ↦
        @ModuleCat.ofHom (X.ringCatSheaf.obj.obj W) _ (M.val.obj W) (N.val.obj W) _ _ _ _
          { toFun := twoCoverSection hcov appU appV hnatU hnatV hUV W.unop
            map_add' := twoCoverSection_add hcov appU appV hnatU hnatV hUV W.unop
            map_smul' := twoCoverSection_smul hcov appU appV hnatU hnatV hUV W.unop }
      naturality := fun {W₁ W₂} i ↦ by
        ext s; exact (twoCoverSection_naturality hcov appU appV hnatU hnatV hUV i.unop s).symm }

/-- On any open `W ≤ U`, `glueHomOfTwoCover` evaluates to `appU W hU`. -/
@[simp]
theorem glueHomOfTwoCover_app_of_le_left {W : X.Opens} (hU : W ≤ U) (s : Γ(M, W)) :
    Scheme.Modules.Hom.app (glueHomOfTwoCover hcov appU appV hnatU hnatV hUV) W s =
      appU W hU s := by
  have h1 := twoCoverSection_res_left hcov appU appV hnatU hnatV hUV (𝟙 W) hU s
  rw [show N.presheaf.map (𝟙 W).op (twoCoverSection hcov appU appV hnatU hnatV hUV W s) =
      twoCoverSection hcov appU appV hnatU hnatV hUV W s by rw [op_id, N.presheaf.map_id]; rfl,
    show M.presheaf.map (𝟙 W).op s = s by rw [op_id, M.presheaf.map_id]; rfl] at h1; exact h1

/-- On any open `W ≤ V`, `glueHomOfTwoCover` evaluates to `appV W hV`. -/
@[simp]
theorem glueHomOfTwoCover_app_of_le_right {W : X.Opens} (hV : W ≤ V) (s : Γ(M, W)) :
    Scheme.Modules.Hom.app (glueHomOfTwoCover hcov appU appV hnatU hnatV hUV) W s =
      appV W hV s := by
  have h1 := twoCoverSection_res_right hcov appU appV hnatU hnatV hUV (𝟙 W) hV s
  rw [show N.presheaf.map (𝟙 W).op (twoCoverSection hcov appU appV hnatU hnatV hUV W s) =
      twoCoverSection hcov appU appV hnatU hnatV hUV W s by rw [op_id, N.presheaf.map_id]; rfl,
    show M.presheaf.map (𝟙 W).op s = s by rw [op_id, M.presheaf.map_id]; rfl] at h1; exact h1

end TwoOpenGluing

/-! ### 2. Open-Locus Isomorphism of `cotangentToLogCotangent` Away from `D` -/

section OpenLocusLogCotangent

/-- An affine open `W` on which `D.ideal W = ⊤` is disjoint from `D.support`. -/
theorem disjoint_support_of_ideal_eq_top {X : Scheme.{u}} {D : X.IdealSheafData}
    {W : X.affineOpens} (hDW : D.ideal W = ⊤) : Disjoint (W.1 : Set X) (D.support : Set X) := by
  rw [Set.disjoint_left]; intro x hxW hxD
  have hz := (Scheme.IdealSheafData.mem_support_iff.mp hxD) W
  rw [Scheme.mem_zeroLocus_iff] at hz
  exact hz 1 (hDW ▸ Submodule.mem_top) (by rwa [Scheme.basicOpen_one])

private lemma sections_eq_top_of_disjoint_support {X : Scheme.{u}} (D : X.IdealSheafData)
    {W : X.Opens} (hW : Disjoint (W : Set X) (D.support : Set X)) : D.sections W = ⊤ := by
  rw [Ideal.eq_top_iff_one]; refine D.mem_sections_of_forall_exists fun x hxW ↦ ?_
  have hxnot : x ∉ D.support := Set.disjoint_left.mp hW hxW
  rw [Scheme.IdealSheafData.mem_support_iff] at hxnot; push Not at hxnot
  obtain ⟨U, hxU_not⟩ := hxnot; rw [Scheme.mem_zeroLocus_iff] at hxU_not; push Not at hxU_not
  obtain ⟨f, hfD, hxf⟩ := hxU_not; let Wf : X.affineOpens := X.affineBasicOpen f
  refine ⟨W ⊓ Wf.1, homOfLE inf_le_left, ⟨hxW, hxf⟩, ?_⟩; rw [map_one]
  let : Algebra Γ(X, U) Γ(X, X.basicOpen f) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.toAlgebra
  have : IsLocalization.Away f Γ(X, X.basicOpen f) := U.2.isLocalization_basicOpen f
  have htop : D.ideal Wf = ⊤ := by
    rw [← D.map_ideal_basicOpen U f]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hfD)
      (IsLocalization.Away.algebraMap_isUnit f)
  simpa only [map_one] using D.map_mem_sections (homOfLE inf_le_right : W ⊓ Wf.1 ⟶ Wf.1)
    (show (1 : Γ(X, Wf.1)) ∈ D.sections Wf.1 by rw [D.sections_eq_ideal Wf, htop]; trivial)

private lemma isIso_logTangentι_over_of_disjoint {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {D : X.IdealSheafData} {W : X.Opens}
    (hW : Disjoint (W : Set X) (D.support : Set X)) : IsIso ((logTangentι K X D).over W) := by
  let T : X.Modules := (ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules)
  let N := logTangentSubmodule K X D; let S : X.Modules := N.toSheafOfModules
  rw [show (logTangentι K X D).over W = (eqToIso (logTangentSheaf_def K X D)).hom.over W ≫
      N.ι.over W by rw [logTangentι_def]; exact (SheafOfModules.overFunctor _ W).map_comp _ _]
  have heq : IsIso ((eqToIso (logTangentSheaf_def K X D)).hom.over W) :=
    ((SheafOfModules.overFunctor X.ringCatSheaf W).mapIso
      (eqToIso (logTangentSheaf_def K X D))).isIso_hom
  have hN : IsIso (N.ι.over W) := by
    refine ⟨⟨SheafOfModules.Hom.mk
      { app := fun V ↦ @ModuleCat.ofHom ((X.ringCatSheaf.over W).obj.obj V) _ ((T.over W).val.obj V)
          ((S.over W).val.obj V) _ _ _ _
          { toFun := fun δ ↦ ⟨δ, (mem_logTangentSubmodule_iff K X D V.unop.left δ).mpr
              fun V' i _ _ ↦ by
                have hV' : Disjoint (V' : Set X) (D.support : Set X) :=
                  hW.mono_left ((i.le.trans V.unop.hom.le) : (V' : Set X) ⊆ (W : Set X))
                rw [sections_eq_top_of_disjoint_support D hV']; trivial⟩
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        naturality := fun {_ _} _ ↦ by ext δ; rfl },
      SheafOfModules.Hom.ext (PresheafOfModules.hom_ext fun _ ↦ by ext δ; exact Subtype.ext rfl),
      SheafOfModules.Hom.ext (PresheafOfModules.hom_ext fun _ ↦ by ext δ; rfl)⟩⟩
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ heq hN

/-- Over any open `W` disjoint from `D.support`, `cotangentToLogCotangent K X D` induces an
isomorphism on sections `Γ(Ω¹_{X/K}, W) ⟶ Γ(Ω¹_X(log D), W)`. -/
theorem isIso_cotangentToLogCotangent_app_of_disjoint (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {D : X.IdealSheafData} {W : X.Opens}
    (hW : Disjoint (W : Set X) (D.support : Set X)) :
    IsIso ((Scheme.Modules.sectionsFunctor W).map (cotangentToLogCotangent K X D)) := by
  rw [cotangentToLogCotangent_def, Functor.map_comp, Functor.map_comp]
  have : IsIso (TauCeti.doubleDualMap (X.relativeDifferentials K)) :=
    isIso_doubleDualMap_relativeDifferentials K X
  have hddW : IsIso ((Scheme.Modules.sectionsFunctor W).map
      (TauCeti.doubleDualMap (X.relativeDifferentials K))) := inferInstance
  have heqW : IsIso ((Scheme.Modules.sectionsFunctor W).map
      (eqToIso (logCotangentSheaf_def K X D).symm).hom) := inferInstance
  have hpreW : IsIso ((Scheme.Modules.sectionsFunctor W).map
      ((MonoidalClosed.pre (logTangentι K X D)).app (𝟙_ X.Modules))) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    let T : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) :=
      (ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules)
    let M : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := logTangentSheaf K X D
    let ι : M ⟶ T := logTangentι K X D
    have hι : IsIso (ι.over W) := isIso_logTangentι_over_of_disjoint hW
    let eM := SheafOfModules.ihomObjEquiv (R := X.sheaf) M (𝟙_ X.Modules) W
    let eT := SheafOfModules.ihomObjEquiv (R := X.sheaf) T (𝟙_ X.Modules) W
    have hcomm := SheafOfModules.ihomObjEquiv_pre_app_app (R := X.sheaf) T (𝟙_ X.Modules) ι W
    refine ⟨fun s₁ s₂ hs ↦ eT.injective ((cancel_epi (ι.over W)).mp ?_), fun t ↦
      ⟨eT.symm (inv (ι.over W) ≫ eM t), eM.injective ?_⟩⟩
    · have h1 := congrArg eM hs
      change eM ((((MonoidalClosed.pre ι).app (𝟙_ X.Modules)).val.app (.op W)).hom s₁) =
        eM ((((MonoidalClosed.pre ι).app (𝟙_ X.Modules)).val.app (.op W)).hom s₂) at h1
      rwa [hcomm s₁, hcomm s₂] at h1
    · change eM ((((MonoidalClosed.pre ι).app (𝟙_ X.Modules)).val.app (.op W)).hom
        (eT.symm (inv (ι.over W) ≫ eM t))) = eM t
      rw [hcomm, eT.apply_symm_apply, IsIso.hom_inv_id_assoc]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hddW (@IsIso.comp_isIso _ _ _ _ _ _ _ hpreW heqW)

/-- On an open `W` disjoint from `D.support`, `cotangentToLogCotangent K X D` induces a
`Γ(X, W)`-linear equivalence `Γ(Ω¹_{X/K}, W) ≃ₗ[Γ(X, W)] Γ(Ω¹_X(log D), W)`. -/
noncomputable def cotangentToLogCotangentSectionsEquivOfDisjoint (K : Type u) [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))]
    {D : X.IdealSheafData} {W : X.Opens} (hW : Disjoint (W : Set X) (D.support : Set X)) :
    Γ(X.relativeDifferentials K, W) ≃ₗ[Γ(X, W)] Γ(logCotangentSheaf K X D, W) :=
  let _ : IsIso ((Scheme.Modules.sectionsFunctor W).map (cotangentToLogCotangent K X D)) :=
    isIso_cotangentToLogCotangent_app_of_disjoint K hW
  (asIso ((Scheme.Modules.sectionsFunctor W).map (cotangentToLogCotangent K X D))).toLinearEquiv

/-- The forward map of `cotangentToLogCotangentSectionsEquivOfDisjoint` is
`Scheme.Modules.Hom.app (cotangentToLogCotangent K X D) W`. -/
@[simp]
theorem cotangentToLogCotangentSectionsEquivOfDisjoint_apply (K : Type u) [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))]
    {D : X.IdealSheafData} {W : X.Opens} (hW : Disjoint (W : Set X) (D.support : Set X))
    (ω : Γ(X.relativeDifferentials K, W)) :
    cotangentToLogCotangentSectionsEquivOfDisjoint K hW ω =
      Scheme.Modules.Hom.app (cotangentToLogCotangent K X D) W ω := by
  dsimp only [cotangentToLogCotangentSectionsEquivOfDisjoint]; rfl

/-- The inverse map of `cotangentToLogCotangentSectionsEquivOfDisjoint` is the categorical
inverse of `(Scheme.Modules.sectionsFunctor W).map (cotangentToLogCotangent K X D)`. -/
@[simp]
theorem cotangentToLogCotangentSectionsEquivOfDisjoint_symm_apply (K : Type u) [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))]
    {D : X.IdealSheafData} {W : X.Opens} (hW : Disjoint (W : Set X) (D.support : Set X))
    [IsIso ((Scheme.Modules.sectionsFunctor W).map (cotangentToLogCotangent K X D))]
    (β : Γ(logCotangentSheaf K X D, W)) :
    (cotangentToLogCotangentSectionsEquivOfDisjoint K hW).symm β =
      (inv ((Scheme.Modules.sectionsFunctor W).map (cotangentToLogCotangent K X D))).hom β := by
  apply (cotangentToLogCotangentSectionsEquivOfDisjoint K hW).injective
  rw [LinearEquiv.apply_symm_apply]
  let f := (Scheme.Modules.sectionsFunctor W).map (cotangentToLogCotangent K X D)
  let β' : (Scheme.Modules.sectionsFunctor W).obj (logCotangentSheaf K X D) := β
  change β' = f.hom ((inv f).hom β')
  exact (congrArg (fun g ↦ ModuleCat.Hom.hom g β') (IsIso.inv_hom_id f)).symm

end OpenLocusLogCotangent

/-! ### 3. Global Twisted Logarithmic Cotangent Inclusion -/

section TwistedLogCotangentInclusion

private lemma hom_app_comp {X : Scheme.{u}} {M N P : X.Modules} (f : M ⟶ N) (g : N ⟶ P)
    (U : X.Opens) (s : Γ(M, U)) :
    Scheme.Modules.Hom.app (f ≫ g) U s =
      Scheme.Modules.Hom.app g U (Scheme.Modules.Hom.app f U s) := by
  rw [Scheme.Modules.Hom.app_apply, Scheme.Modules.Hom.app_apply, Scheme.Modules.Hom.app_apply]
  exact Scheme.Modules.Hom.comp_val_app_apply f g U s

private lemma sectionsFunctor_μ_eq_forget {X : Scheme.{u}} (V : X.Opens) (M N : X.Modules) :
    Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) M N =
      (Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget X.ringCatSheaf) M N).app (op V) := by
  let F : X.Modules ⥤ PresheafOfModulesOfCommRing.{u} X.presheaf :=
    _root_.SheafOfModules.forget X.ringCatSheaf
  let _ : F.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal X.sheaf
  change Functor.LaxMonoidal.μ (F ⋙ TauCeti.PresheafOfModulesOfCommRing.evaluation (op V)) M N = _
  erw [Functor.LaxMonoidal.comp_μ, TauCeti.PresheafOfModulesOfCommRing.evaluation_μ,
    Category.id_comp]; rfl

private noncomputable def ihomPairApp {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (ω : Γ((ihom M).obj (𝟙_ X.Modules), V)) (m : Γ(M, V)) : Γ(X, V) :=
  ((((Functor.ihomComparison (Scheme.Modules.sectionsFunctor V) M).app (𝟙_ X.Modules)).hom
    ω).hom m : Γ(X, V))

private lemma ihomPairApp_eq_ev {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (ω : Γ((ihom M).obj (𝟙_ X.Modules), V)) (m : Γ(M, V)) :
    ihomPairApp M V ω m = ((ihom.ev M).app (𝟙_ X.Modules)).app V
      ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) M
        ((ihom M).obj (𝟙_ X.Modules))).hom (m ⊗ₜ[Γ(X, V)] ω)) := by
  have h0 := ConcreteCategory.congr_hom
    (Functor.ihomComparison_ev (Scheme.Modules.sectionsFunctor V) M (𝟙_ X.Modules))
    (m ⊗ₜ[Γ(X, V)] ω)
  simp only [ModuleCat.hom_comp, ModuleCat.ihom_ev_app, ModuleCat.hom_ofHom] at h0; exact h0

private lemma ihomPairApp_res {X : Scheme.{u}} (M : X.Modules) {V W : X.Opens}
    (i : W ⟶ V) (ω : Γ((ihom M).obj (𝟙_ X.Modules), V)) (m : Γ(M, V)) :
    ihomPairApp M W (((ihom M).obj (𝟙_ X.Modules)).presheaf.map i.op ω) (M.presheaf.map i.op m) =
      X.presheaf.map i.op (ihomPairApp M V ω m) := by
  let F : X.Modules ⥤ PresheafOfModulesOfCommRing.{u} X.presheaf :=
    _root_.SheafOfModules.forget X.ringCatSheaf
  let _ : F.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal X.sheaf
  let φ : F.obj M ⊗ F.obj ((ihom M).obj (𝟙_ X.Modules)) ⟶ F.obj (𝟙_ X.Modules) :=
    Functor.LaxMonoidal.μ F M _ ≫ F.map ((ihom.ev M).app (𝟙_ X.Modules))
  rw [show ihomPairApp M V ω m = φ.app (op V) (m ⊗ₜ[Γ(X, V)] ω) by
      rw [ihomPairApp_eq_ev, sectionsFunctor_μ_eq_forget]; rfl,
    show ihomPairApp M W (((ihom M).obj (𝟙_ X.Modules)).presheaf.map i.op ω)
        (M.presheaf.map i.op m) = φ.app (op W) (((PresheafOfModulesOfCommRing.Monoidal.tensorObj
        (F.obj M) (F.obj ((ihom M).obj (𝟙_ X.Modules)))).map i.op) (m ⊗ₜ[Γ(X, V)] ω)) by
      rw [ihomPairApp_eq_ev, sectionsFunctor_μ_eq_forget]
      erw [PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul]; rfl]
  exact PresheafOfModulesOfCommRing.naturality_apply φ i.op (m ⊗ₜ[Γ(X, V)] ω)

private lemma ihomPairApp_smul_left {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (r : Γ(X, V)) (ω : Γ((ihom M).obj (𝟙_ X.Modules), V)) (m : Γ(M, V)) :
    ihomPairApp M V (r • ω) m = r * ihomPairApp M V ω m := by
  change ((((Functor.ihomComparison (Scheme.Modules.sectionsFunctor V) M).app
    (𝟙_ X.Modules)).hom (r • ω)).hom m) = _
  erw [map_smul, ModuleCat.hom_smul, LinearMap.smul_apply]; rfl

/-- The canonical pairing `Γ(Ω¹_X(log D), V) → Γ(𝒯_X(-log D), V) → Γ(X, V)` induced by
the monoidal closed comparison map for `Scheme.Modules.sectionsFunctor V`. -/
noncomputable def logCotangentPairApp {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (D : X.IdealSheafData) (V : X.Opens)
    (ω : Γ(logCotangentSheaf K X D, V)) (m : Γ(logTangentSheaf K X D, V)) : Γ(X, V) :=
  ihomPairApp (logTangentSheaf K X D) V
    (Scheme.Modules.Hom.app (eqToIso (logCotangentSheaf_def K X D)).hom V ω) m

/-- Pairing the image of a relative differential `α : Γ(Ω¹_{X/K}, W)` under
`cotangentToLogCotangent K X D` with a logarithmic derivation `δ : Γ(𝒯_X(-log D), W)` agrees
with evaluating `logTangentι K X D` applied to `δ` on `α`. -/
theorem logCotangentPairApp_cotangentToLogCotangent (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (D : X.IdealSheafData) (W : X.Opens)
    (α : Γ(X.relativeDifferentials K, W)) (δ : Γ(logTangentSheaf K X D, W)) :
    logCotangentPairApp D W (Scheme.Modules.Hom.app (cotangentToLogCotangent K X D) W α) δ =
      ((((Functor.ihomComparison (Scheme.Modules.sectionsFunctor W)
        (X.relativeDifferentials K)).app (𝟙_ X.Modules)).hom
        (Scheme.Modules.Hom.app (logTangentι K X D) W δ)).hom α) := by
  let F := Scheme.Modules.sectionsFunctor W; let Ω := X.relativeDifferentials K
  let T := (ihom Ω).obj (𝟙_ X.Modules)
  have hcmp : Scheme.Modules.Hom.app (eqToIso (logCotangentSheaf_def K X D)).hom W
      (Scheme.Modules.Hom.app (cotangentToLogCotangent K X D) W α) =
      Scheme.Modules.Hom.app ((MonoidalClosed.pre (logTangentι K X D)).app (𝟙_ X.Modules)) W
        ((TauCeti.doubleDualMap Ω).app W α) := by
    rw [← hom_app_comp, show cotangentToLogCotangent K X D ≫
        (eqToIso (logCotangentSheaf_def K X D)).hom =
        TauCeti.doubleDualMap Ω ≫ (MonoidalClosed.pre (logTangentι K X D)).app (𝟙_ X.Modules) by
      rw [cotangentToLogCotangent_def, Category.assoc, Category.assoc, eqToIso.hom, eqToIso.hom,
        eqToHom_trans, eqToHom_refl, Category.comp_id], hom_app_comp]
  dsimp only [logCotangentPairApp]; rw [hcmp]
  have hpre : ihomPairApp (logTangentSheaf K X D) W
      (Scheme.Modules.Hom.app ((MonoidalClosed.pre (logTangentι K X D)).app (𝟙_ X.Modules)) W
        ((TauCeti.doubleDualMap Ω).app W α)) δ =
      ihomPairApp T W ((TauCeti.doubleDualMap Ω).app W α)
        (Scheme.Modules.Hom.app (logTangentι K X D) W δ) := by
    have hc := congrArg (fun S ↦ S.app (𝟙_ X.Modules))
      (Functor.ihomComparison_whiskerLeft (F := F) (logTangentι K X D))
    change ((F.ihomComparison T).app (𝟙_ X.Modules) ≫
        (MonoidalClosed.pre (F.map (logTangentι K X D))).app (F.obj (𝟙_ X.Modules))) =
      (F.map ((MonoidalClosed.pre (logTangentι K X D)).app (𝟙_ X.Modules)) ≫
        (F.ihomComparison (logTangentSheaf K X D)).app (𝟙_ X.Modules)) at hc
    exact (congrArg (fun l : _ ⟶ _ ↦ (l.hom ((TauCeti.doubleDualMap Ω).app W α)).hom δ) hc).symm
  change _ = ihomPairApp (X.relativeDifferentials K) W
    (Scheme.Modules.Hom.app (logTangentι K X D) W δ) α
  rw [hpre, ihomPairApp_eq_ev, ihomPairApp_eq_ev]
  let δ' : F.obj T := Scheme.Modules.Hom.app (logTangentι K X D) W δ; let α' : F.obj Ω := α
  have hmor : (𝟙 (F.obj T) ⊗ₘ F.map (TauCeti.doubleDualMap Ω)) ≫
      Functor.LaxMonoidal.μ F T ((ihom T).obj (𝟙_ X.Modules)) ≫
      F.map ((ihom.ev T).app (𝟙_ X.Modules)) =
      (β_ (F.obj T) (F.obj Ω)).hom ≫ Functor.LaxMonoidal.μ F Ω T ≫
      F.map ((ihom.ev Ω).app (𝟙_ X.Modules)) := by
    rw [← F.map_id, Functor.LaxMonoidal.μ_natural_assoc, MonoidalCategory.id_tensorHom,
      ← F.map_comp, TauCeti.whiskerLeft_doubleDualMap_comp_ev, F.map_comp,
      ← Category.assoc, Functor.LaxBraided.braided (F := F) T Ω, Category.assoc]
  have h0 := congrArg (fun f ↦ ModuleCat.Hom.hom f (δ' ⊗ₜ[Γ(X, W)] α')) hmor
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    CategoryTheory.id_apply, ModuleCat.MonoidalCategory.braiding_hom_apply] at h0
  exact h0

private noncomputable def sheafιApp {X : Scheme.{u}} (E : X.IdealSheafData) (U : X.Opens) :
    Γ(E.sheaf, U) →ₗ[Γ(X, U)] Γ(X, U) := (E.sheafι.val.app (op U)).hom

private lemma smul_mem_logTangentSubmodule_mul {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (D E : X.IdealSheafData) {U : X.Opens}
    (a : Γ(X, U)) (ha : a ∈ E.sections U)
    (δ : Γ((ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules), U))
    (hδ : δ ∈ (logTangentSubmodule K X D).toSubmodule.obj (op U)) :
    a • δ ∈ (logTangentSubmodule K X (D * E)).toSubmodule.obj (op U) := by
  let T : X.Modules := (ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules)
  have hδ' := (mem_logTangentSubmodule_iff K X D U δ).mp hδ
  refine (mem_logTangentSubmodule_iff K X (D * E) U (a • δ)).mpr fun V i f hf ↦
    (D * E).mem_sections_of_forall_exists fun x hxV ↦ ?_
  obtain ⟨_, ⟨W₀, hW₀, rfl⟩, hxW, hWV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
  let Waff : X.affineOpens := ⟨W₀, hW₀⟩; let k : Waff.1 ⟶ V := homOfLE hWV; let ki := k ≫ i
  refine ⟨Waff.1, k, hxW, ?_⟩
  have hres : T.presheaf.map k.op (T.presheaf.map i.op (a • δ)) =
      X.presheaf.map ki.op a • T.presheaf.map ki.op δ := by
    rw [← Functor.map_comp_apply, ← op_comp]; exact Scheme.Modules.map_smul T ki a δ
  have hev : X.presheaf.map k.op (ihomPairApp (X.relativeDifferentials K) V
      (T.presheaf.map i.op (a • δ)) ((X.universalDerivation K).d f)) =
      X.presheaf.map ki.op a * ihomPairApp (X.relativeDifferentials K) Waff.1
        (T.presheaf.map ki.op δ) ((X.universalDerivation K).d (X.presheaf.map k.op f)) :=
    (ihomPairApp_res (X.relativeDifferentials K) k _ _).symm.trans
      ((congrArg₂ (ihomPairApp (X.relativeDifferentials K) Waff.1) hres
        ((X.universalDerivation K).d_map k.op f).symm).trans
        (ihomPairApp_smul_left (X.relativeDifferentials K) Waff.1 _ _ _))
  change X.presheaf.map k.op (ihomPairApp (X.relativeDifferentials K) V
    (T.presheaf.map i.op (a • δ)) ((X.universalDerivation K).d f)) ∈ (D * E).sections Waff.1
  rw [hev, (D * E).sections_eq_ideal Waff, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  have hfW : X.presheaf.map k.op f ∈ D.ideal Waff * E.ideal Waff := by
    have h1 := (D * E).map_mem_sections k hf
    rwa [(D * E).sections_eq_ideal Waff, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply] at h1
  have haW : X.presheaf.map ki.op a ∈ E.ideal Waff :=
    E.sections_eq_ideal Waff ▸ E.map_mem_sections ki ha
  let φW : Γ(X.relativeDifferentials K, Waff.1) →ₗ[Γ(X, Waff.1)] Γ(X, Waff.1) :=
    (((Functor.ihomComparison (Scheme.Modules.sectionsFunctor Waff.1)
      (X.relativeDifferentials K)).app (𝟙_ X.Modules)).hom (T.presheaf.map ki.op δ)).hom
  change X.presheaf.map ki.op a * φW ((X.universalDerivation K).d (X.presheaf.map k.op f)) ∈ _
  refine Submodule.mul_induction_on hfW (fun d hd e he ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [(X.universalDerivation K).d_mul, show φW (d • (X.universalDerivation K).d e +
        e • (X.universalDerivation K).d d) = d * φW ((X.universalDerivation K).d e) +
        e * φW ((X.universalDerivation K).d d) by
      refine (φW.map_add _ _).trans ?_
      erw [LinearMap.map_smul, LinearMap.map_smul]; rw [smul_eq_mul, smul_eq_mul], mul_add]
    have hd_p : φW ((X.universalDerivation K).d d) ∈ D.ideal Waff :=
      D.sections_eq_ideal Waff ▸ hδ' Waff.1 ki d (by rwa [D.sections_eq_ideal Waff])
    refine Ideal.add_mem _ ?_ ?_
    · rw [show X.presheaf.map ki.op a * (d * φW ((X.universalDerivation K).d e)) =
          d * X.presheaf.map ki.op a * φW ((X.universalDerivation K).d e) by ring]
      exact (D.ideal Waff * E.ideal Waff).mul_mem_right _ (Submodule.mul_mem_mul hd haW)
    · rw [show X.presheaf.map ki.op a * (e * φW ((X.universalDerivation K).d d)) =
          X.presheaf.map ki.op a * (φW ((X.universalDerivation K).d d) * e) by ring]
      exact (D.ideal Waff * E.ideal Waff).mul_mem_left _ (Submodule.mul_mem_mul hd_p he)
  · rw [map_add]; erw [φW.map_add]; rw [mul_add]; exact Ideal.add_mem _ hx hy

private lemma logTangentι_app_mem {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (D : X.IdealSheafData) (U : X.Opens)
    (δ : Γ(logTangentSheaf K X D, U)) :
    Scheme.Modules.Hom.app (logTangentι K X D) U δ ∈
      (logTangentSubmodule K X D).toSubmodule.obj (op U) := by
  rw [congrArg (fun f ↦ Scheme.Modules.Hom.app f U δ) (logTangentι_def K X D)]
  exact ((eqToIso (logTangentSheaf_def K X D)).hom.app U δ).2

private noncomputable def idealSheafMulLogTangentLin (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] (D E : X.IdealSheafData) (U : X.Opens) :
    TensorProduct Γ(X, U) Γ(E.sheaf, U) Γ(logTangentSheaf K X D, U) →ₗ[Γ(X, U)]
      (logTangentSubmodule K X (D * E)).toSubmodule.obj (op U) :=
  TensorProduct.lift
    { toFun := fun e ↦
        { toFun := fun δ ↦
            ⟨sheafιApp E U e • (Scheme.Modules.Hom.app (logTangentι K X D) U δ),
              smul_mem_logTangentSubmodule_mul D E (sheafιApp E U e) (E.sheafι_app_mem U e) _
                (logTangentι_app_mem D U δ)⟩
          map_add' := fun δ₁ δ₂ ↦ Subtype.ext (by
            change sheafιApp E U e • (Scheme.Modules.Hom.app (logTangentι K X D) U (δ₁ + δ₂)) = _
            rw [map_add, smul_add]; rfl)
          map_smul' := fun r δ ↦ Subtype.ext (by
            change sheafιApp E U e • (Scheme.Modules.Hom.app (logTangentι K X D) U (r • δ)) = _
            rw [Scheme.Modules.Hom.app_smul, smul_comm]; rfl) }
      map_add' := fun e₁ e₂ ↦ LinearMap.ext fun δ ↦ Subtype.ext (by
        let v : Γ((ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules), U) :=
          Scheme.Modules.Hom.app (logTangentι K X D) U δ
        change sheafιApp E U (e₁ + e₂) • v = sheafιApp E U e₁ • v + sheafιApp E U e₂ • v
        rw [map_add, add_smul])
      map_smul' := fun r e ↦ LinearMap.ext fun δ ↦ Subtype.ext (by
        let v : Γ((ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules), U) :=
          Scheme.Modules.Hom.app (logTangentι K X D) U δ
        change sheafιApp E U (r • e) • v = r • (sheafιApp E U e • v)
        rw [map_smul, smul_eq_mul, mul_smul]) }

private noncomputable def idealSheafMulLogTangentPresheafHom (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] (D E : X.IdealSheafData) :
    (E.sheaf.val ⊗ (logTangentSheaf K X D).val) ⟶
      ((logTangentSubmodule K X (D * E)).toSheafOfModules).val where
  app U := ModuleCat.ofHom (idealSheafMulLogTangentLin K X D E U.unop)
  naturality {U V} i := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro t
    induction t using TensorProduct.inductionOn with
    | tmul e δ =>
      apply Subtype.ext
      let T : X.Modules := (ihom (X.relativeDifferentials K)).obj (𝟙_ X.Modules)
      let e' : Γ(E.sheaf, U.unop) := e; let δ' : Γ(logTangentSheaf K X D, U.unop) := δ
      change sheafιApp E V.unop (E.sheaf.presheaf.map i.unop.op e') •
        (Scheme.Modules.Hom.app (logTangentι K X D) V.unop
          ((logTangentSheaf K X D).presheaf.map i.unop.op δ')) =
        T.presheaf.map i.unop.op
          (sheafιApp E U.unop e' • (Scheme.Modules.Hom.app (logTangentι K X D) U.unop δ'))
      rw [Scheme.Modules.map_smul T i.unop,
        show sheafιApp E V.unop (E.sheaf.presheaf.map i.unop.op e') =
          X.presheaf.map i.unop.op (sheafιApp E U.unop e') from
          PresheafOfModules.naturality_apply E.sheafι.val i e',
        show Scheme.Modules.Hom.app (logTangentι K X D) V.unop
          ((logTangentSheaf K X D).presheaf.map i.unop.op δ') =
          T.presheaf.map i.unop.op (Scheme.Modules.Hom.app (logTangentι K X D) U.unop δ') from
          PresheafOfModules.naturality_apply (logTangentι K X D).val i δ']
    | add t₁ t₂ h₁ h₂ => erw [map_add, map_add]; rw [h₁, h₂]

/-- The multiplication action morphism
`E.sheaf ⊗ 𝒯_X(-log D) ⟶ 𝒯_X(-log (D * E))` sending `e ⊗ δ ↦ e • δ`. -/
noncomputable def idealSheafMulLogTangent (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (D E : X.IdealSheafData) :
    E.sheaf ⊗ logTangentSheaf K X D ⟶ logTangentSheaf K X (D * E) :=
  (E.sheaf.tensorUnderlyingIso (logTangentSheaf K X D)).hom ≫
    ((TauCeti.SheafOfModules.sheafificationForgetAdjunction X.sheaf).homEquiv _
      ((logTangentSubmodule K X (D * E)).toSheafOfModules)).symm
      (idealSheafMulLogTangentPresheafHom K X D E) ≫
    (eqToIso (logTangentSheaf_def K X (D * E))).inv

/-- On any open `W`, `idealSheafMulLogTangent` applied to `μ (e ⊗ₜ δ)` acts as scalar
multiplication by `E.sheafι.app W e` after composing with `logTangentι K X (D * E)`. -/
theorem idealSheafMulLogTangent_app_tmul (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (D E : X.IdealSheafData) (W : X.Opens)
    (e : Γ(E.sheaf, W)) (δ : Γ(logTangentSheaf K X D, W)) :
    Scheme.Modules.Hom.app (logTangentι K X (D * E)) W
        (Scheme.Modules.Hom.app (idealSheafMulLogTangent K X D E) W
          ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W)
            E.sheaf (logTangentSheaf K X D)).hom (e ⊗ₜ[Γ(X, W)] δ))) =
      (show Γ(X, W) from Scheme.Modules.Hom.app E.sheafι W e) •
        (Scheme.Modules.Hom.app (logTangentι K X D) W δ) := by
  let F : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) ⥤
      PresheafOfModulesOfCommRing.{u} X.presheaf :=
    _root_.SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)
  let _ : F.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal X.sheaf
  let adj := TauCeti.SheafOfModules.sheafificationForgetAdjunction X.sheaf
  let E' : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := E.sheaf
  let TD' : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := logTangentSheaf K X D
  let TDE' : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) :=
    logTangentSheaf K X (D * E)
  let S : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) :=
    (logTangentSubmodule K X (D * E)).toSheafOfModules
  let eDef : TDE' ≅ S := eqToIso (logTangentSheaf_def K X (D * E))
  let ψ : E'.val ⊗ TD'.val ⟶ F.obj S := idealSheafMulLogTangentPresheafHom K X D E
  let f₀ : E' ⊗ TD' ⟶ S := (E'.tensorUnderlyingIso TD').hom ≫ (adj.homEquiv _ S).symm ψ
  let m : E' ⊗ TD' ⟶ TDE' := idealSheafMulLogTangent K X D E
  have hcomp : Functor.LaxMonoidal.μ F E' TD' ≫ F.map (m ≫ eDef.hom) = ψ := by
    rw [show m ≫ eDef.hom = f₀ by
      change (f₀ ≫ eDef.inv) ≫ eDef.hom = f₀; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]]
    dsimp only [f₀]; rw [TauCeti.SheafOfModules.forget_μ X.sheaf E' TD']
    change (adj.unit.app (E'.val ⊗ TD'.val) ≫ F.map (E'.tensorUnderlyingIso TD').inv) ≫
      F.map ((E'.tensorUnderlyingIso TD').hom ≫ (adj.homEquiv (E'.val ⊗ TD'.val) S).symm ψ) = ψ
    rw [Category.assoc, ← F.map_comp, Iso.inv_hom_id_assoc]
    exact (adj.homEquiv_unit _ _ ((adj.homEquiv (E'.val ⊗ TD'.val) S).symm ψ)).symm.trans
      (Equiv.apply_symm_apply _ ψ)
  rw [show (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) E.sheaf
        (logTangentSheaf K X D)).hom (e ⊗ₜ[Γ(X, W)] δ) =
        ((Functor.LaxMonoidal.μ F E' TD').app (op W)).hom (e ⊗ₜ[Γ(X, W)] δ) by
      rw [sectionsFunctor_μ_eq_forget]; rfl,
    congrArg (fun f ↦ Scheme.Modules.Hom.app f W
      (Scheme.Modules.Hom.app (idealSheafMulLogTangent K X D E) W
        (((Functor.LaxMonoidal.μ F E' TD').app (op W)).hom (e ⊗ₜ[Γ(X, W)] δ))))
      (logTangentι_def K X (D * E))]
  exact congrArg ((logTangentSubmodule K X (D * E)).ι.val.app (op W)).hom
    (congrArg (fun f ↦ (f.app (op W)).hom (e ⊗ₜ[Γ(X, W)] δ)) hcomp)

/-- For an effective Cartier divisor `E`, the dual of its divisor line bundle
`𝒪_X(-E) = hE.divisorLineBundle.dual.obj` is canonically isomorphic to `E.sheaf`. -/
noncomputable def divisorLineBundleDualIsoIdealSheaf {X : Scheme.{u}} {E : X.IdealSheafData}
    (hE : E.IsEffectiveCartier) : hE.divisorLineBundle.dual.obj ≅ E.sheaf := by
  have heq : (hE.divisorLineBundle.dual.obj : X.Modules) =
      (ihom ((ihom E.sheaf).obj (𝟙_ X.Modules))).obj (𝟙_ X.Modules) := by
    rw [InvertibleSheaf.dual_obj_eq_ihom, hE.divisorLineBundle_obj_eq_ihom]
  let F := (InvertibleSheaf.toFiniteLocallyFree X).obj hE.toInvertibleSheaf
  have hFobj : F.obj = E.sheaf := hE.toInvertibleSheaf_obj
  let _ : ExactPairing ((ihom E.sheaf).obj (𝟙_ X.Modules)) E.sheaf := by
    have h0 := FiniteLocallyFreeSheaf.exactPairingDualObj F
    rw [FiniteLocallyFreeSheaf.dual_obj, hFobj] at h0; exact h0
  have : IsIso (TauCeti.doubleDualMap E.sheaf) :=
    TauCeti.isIso_doubleDualMap_of_exactPairing ((ihom E.sheaf).obj (𝟙_ X.Modules))
  exact eqToIso heq ≪≫ (asIso (TauCeti.doubleDualMap E.sheaf)).symm

private noncomputable def logCotangentTwistEval (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (D E : X.IdealSheafData) :
    logTangentSheaf K X D ⊗ (logCotangentSheaf K X (D * E) ⊗ E.sheaf) ⟶ 𝟙_ X.Modules :=
  (logTangentSheaf K X D ◁ (β_ (logCotangentSheaf K X (D * E)) E.sheaf).hom) ≫
    (α_ (logTangentSheaf K X D) E.sheaf (logCotangentSheaf K X (D * E))).inv ≫
    ((β_ (logTangentSheaf K X D) E.sheaf).hom ▷ logCotangentSheaf K X (D * E)) ≫
    (idealSheafMulLogTangent K X D E ⊗ₘ (eqToIso (logCotangentSheaf_def K X (D * E))).hom) ≫
    (ihom.ev (logTangentSheaf K X (D * E))).app (𝟙_ X.Modules)

/-- The canonical twisted logarithmic cotangent inclusion
`Ω¹_X(log (D * E)) ⊗ 𝒪_X(-E) ⟶ Ω¹_X(log D)` for an effective Cartier divisor `E`. -/
noncomputable def logCotangentTwistInclusion (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {D E : X.IdealSheafData} (hE : E.IsEffectiveCartier) :
    logCotangentSheaf K X (D * E) ⊗ hE.divisorLineBundle.dual.obj ⟶ logCotangentSheaf K X D :=
  (logCotangentSheaf K X (D * E) ◁ (divisorLineBundleDualIsoIdealSheaf hE).hom) ≫
    MonoidalClosed.curry (logCotangentTwistEval K D E) ≫
    (eqToIso (logCotangentSheaf_def K X D)).inv

private lemma logCotangentPairApp_twistInclusion (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {D E : X.IdealSheafData} (hE : E.IsEffectiveCartier)
    (W : X.Opens) (ω : Γ(logCotangentSheaf K X (D * E), W))
    (s : Γ(hE.divisorLineBundle.dual.obj, W)) (δ : Γ(logTangentSheaf K X D, W)) :
    logCotangentPairApp D W
        (Scheme.Modules.Hom.app (logCotangentTwistInclusion K (D := D) hE) W
          ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W)
            (logCotangentSheaf K X (D * E)) hE.divisorLineBundle.dual.obj).hom
            (ω ⊗ₜ[Γ(X, W)] s))) δ =
      logCotangentPairApp (D * E) W ω
        (Scheme.Modules.Hom.app (idealSheafMulLogTangent K X D E) W
          ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W)
            E.sheaf (logTangentSheaf K X D)).hom
            (Scheme.Modules.Hom.app (divisorLineBundleDualIsoIdealSheaf hE).hom W s ⊗ₜ[Γ(X, W)]
              δ))) := by
  let F := Scheme.Modules.sectionsFunctor W
  let TD := logTangentSheaf K X D; let TDE := logTangentSheaf K X (D * E)
  let ΩDE := logCotangentSheaf K X (D * E); let L := hE.divisorLineBundle.dual.obj
  let ω' : F.obj ΩDE := ω; let s' : F.obj L := s; let δ' : F.obj TD := δ
  have hmor : logCotangentTwistInclusion K (D := D) hE ≫
        (eqToIso (logCotangentSheaf_def K X D)).hom =
      (ΩDE ◁ (divisorLineBundleDualIsoIdealSheaf hE).hom) ≫
        MonoidalClosed.curry (logCotangentTwistEval K D E) := by
    rw [logCotangentTwistInclusion, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hass : (F.obj TD ◁ Functor.LaxMonoidal.μ F E.sheaf ΩDE) ≫
      Functor.LaxMonoidal.μ F TD (E.sheaf ⊗ ΩDE) ≫ F.map (α_ TD E.sheaf ΩDE).inv =
      (α_ (F.obj TD) (F.obj E.sheaf) (F.obj ΩDE)).inv ≫
        (Functor.LaxMonoidal.μ F TD E.sheaf ▷ F.obj ΩDE) ≫
        Functor.LaxMonoidal.μ F (TD ⊗ E.sheaf) ΩDE := by
    rw [Iso.eq_inv_comp]
    have h := congrArg (· ≫ F.map (α_ TD E.sheaf ΩDE).inv)
      (Functor.LaxMonoidal.associativity F TD E.sheaf ΩDE)
    simp only [Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id] at h
    exact h.symm
  have heval_eq :
      (F.obj TD ◁ (Functor.LaxMonoidal.μ F ΩDE L ≫
        F.map (logCotangentTwistInclusion K (D := D) hE ≫
          (eqToIso (logCotangentSheaf_def K X D)).hom))) ≫
      Functor.LaxMonoidal.μ F TD ((ihom TD).obj (𝟙_ X.Modules)) ≫
      F.map ((ihom.ev TD).app (𝟙_ X.Modules)) =
      (F.obj TD ◁ (F.obj ΩDE ◁ F.map (divisorLineBundleDualIsoIdealSheaf hE).hom)) ≫
      (F.obj TD ◁ (β_ (F.obj ΩDE) (F.obj E.sheaf)).hom) ≫
      (α_ (F.obj TD) (F.obj E.sheaf) (F.obj ΩDE)).inv ≫
      ((β_ (F.obj TD) (F.obj E.sheaf)).hom ▷ F.obj ΩDE) ≫
      ((Functor.LaxMonoidal.μ F E.sheaf TD ≫ F.map (idealSheafMulLogTangent K X D E)) ⊗ₘ
        F.map (eqToIso (logCotangentSheaf_def K X (D * E))).hom) ≫
      Functor.LaxMonoidal.μ F TDE ((ihom TDE).obj (𝟙_ X.Modules)) ≫
      F.map ((ihom.ev TDE).app (𝟙_ X.Modules)) := by
    rw [hmor, F.map_comp, ← Functor.LaxMonoidal.μ_natural_right_assoc,
      MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp, ← MonoidalClosed.uncurry_eq,
      MonoidalClosed.uncurry_curry]
    dsimp only [logCotangentTwistEval]; simp only [F.map_comp]; congr 1
    rw [← Functor.LaxMonoidal.μ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Functor.LaxBraided.braided (F := F) ΩDE E.sheaf, MonoidalCategory.whiskerLeft_comp_assoc]
    congr 1
    rw [reassoc_of% hass, ← Functor.LaxMonoidal.μ_natural_left_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc, Functor.LaxBraided.braided (F := F) TD E.sheaf,
      MonoidalCategory.comp_whiskerRight_assoc]
    congr 1; congr 1
    rw [← Functor.LaxMonoidal.μ_natural_assoc, ← MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp]
  have hpt := congrArg (fun f ↦ ModuleCat.Hom.hom f (δ' ⊗ₜ[Γ(X, W)] (ω' ⊗ₜ[Γ(X, W)] s'))) heval_eq
  rw [F.map_comp] at hpt; simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hpt
  dsimp only [logCotangentPairApp]; rw [ihomPairApp_eq_ev, ihomPairApp_eq_ev]; exact hpt

/-- On an affine open `U`, the monoidal closed comparison map
`Γ(E^*, U) ⟶ Hom_{Γ(X, U)}(Γ(E, U), Γ(X, U))` is an isomorphism for every finite locally free
sheaf `E`. -/
lemma isIso_ihomComparison_sectionsFunctor_unit {X : Scheme.{u}}
    (E : FiniteLocallyFreeSheaf X) {U : X.Opens} (hU : IsAffineOpen U) :
    IsIso (((Functor.ihomComparison (Scheme.Modules.sectionsFunctor U) E.obj).app
      (𝟙_ X.Modules))) := by
  let P : ObjectProperty X.Modules := _root_.SheafOfModules.isQuasicoherent X.ringCatSheaf
  let _ : P.IsMonoidal := Scheme.Modules.isMonoidal_isQuasicoherent X
  let ι : P.FullSubcategory ⥤ X.Modules := P.ι
  let F : X.Modules ⥤ ModuleCat Γ(X, U) := Scheme.Modules.sectionsFunctor U
  let F_qc : P.FullSubcategory ⥤ ModuleCat Γ(X, U) := ι ⋙ F
  let _ : ι.LaxMonoidal :=
    { ε := 𝟙 _, μ := fun _ _ ↦ 𝟙 _, μ_natural_left := fun _ _ ↦ rfl,
      μ_natural_right := fun _ _ ↦ rfl,
      associativity := fun _ _ _ ↦ by
        dsimp; rw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
          Category.id_comp, Category.id_comp, Category.id_comp]; erw [Category.comp_id]; rfl
      left_unitality := fun _ ↦ by
        dsimp; rw [MonoidalCategory.id_whiskerRight, Category.id_comp]; rfl
      right_unitality := fun _ ↦ by
        dsimp; rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]; rfl }
  let _ : F_qc.LaxMonoidal := Functor.LaxMonoidal.comp ι F
  have : IsIso (Functor.LaxMonoidal.ε F) := by
    rw [Scheme.Modules.sectionsFunctor_ε]; exact IsIso.id _
  have : IsIso (Functor.LaxMonoidal.ε F_qc) := by
    change IsIso (Functor.LaxMonoidal.ε (ι ⋙ F)); rw [Functor.LaxMonoidal.comp_ε]; infer_instance
  have (A B : P.FullSubcategory) : IsIso (Functor.LaxMonoidal.μ F_qc A B) := by
    have : A.obj.IsQuasicoherent := A.2; have : B.obj.IsQuasicoherent := B.2
    have : IsIso (Functor.LaxMonoidal.μ F A.obj B.obj) := isIso_sectionsFunctor_μ hU A.obj B.obj
    change IsIso (Functor.LaxMonoidal.μ F A.obj B.obj ≫ F.map (𝟙 _))
    rw [F.map_id, Category.comp_id]; infer_instance
  let _ : F_qc.Monoidal := Functor.Monoidal.ofLaxMonoidal F_qc
  let D_qc : P.FullSubcategory :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent X).obj
      (FiniteLocallyFreeSheaf.dual E)
  let Y_qc : P.FullSubcategory :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent X).obj E
  let _ : ExactPairing D_qc.obj Y_qc.obj := FiniteLocallyFreeSheaf.exactPairingDualObj E
  let _ : ExactPairing D_qc Y_qc := ObjectProperty.exactPairingFullSubcategory D_qc Y_qc
  let _ : ExactPairing (F_qc.obj D_qc) (F_qc.obj Y_qc) := F_qc.mapExactPairing D_qc Y_qc
  have hev : ε_ (F_qc.obj D_qc) (F_qc.obj Y_qc) = Functor.LaxMonoidal.μ F Y_qc.obj D_qc.obj ≫
        F.map ((ihom.ev Y_qc.obj).app (𝟙_ X.Modules)) ≫ inv (Functor.LaxMonoidal.ε F) := by
    rw [F_qc.mapExactPairing_evaluation D_qc Y_qc]
    have hε : ι.map (ε_ D_qc Y_qc) = (ihom.ev Y_qc.obj).app (𝟙_ X.Modules) :=
      (ObjectProperty.exactPairingFullSubcategory_evaluation_hom D_qc Y_qc).trans
        ((show (ε_ (FiniteLocallyFreeSheaf.dual E) E).hom = ε_ D_qc.obj Y_qc.obj by
            rw [ObjectProperty.exactPairingFullSubcategory_evaluation_hom]; rfl).symm.trans
          (FiniteLocallyFreeSheaf.evaluation_leftDual_hom E))
    have hη : inv (Functor.LaxMonoidal.ε F_qc) = inv (Functor.LaxMonoidal.ε F) :=
      IsIso.inv_eq_of_hom_inv_id (by
        change Functor.LaxMonoidal.ε (ι ⋙ F) ≫ inv (Functor.LaxMonoidal.ε F) = 𝟙 _
        rw [Functor.LaxMonoidal.comp_ε, show Functor.LaxMonoidal.ε ι = 𝟙 _ from rfl,
          F.map_id, Category.comp_id, IsIso.hom_inv_id])
    change Functor.LaxMonoidal.μ F_qc Y_qc D_qc ≫ F_qc.map (ε_ D_qc Y_qc) ≫
        inv (Functor.LaxMonoidal.ε F_qc) = _
    rw [Functor.LaxMonoidal.comp_μ, show Functor.LaxMonoidal.μ ι Y_qc D_qc = 𝟙 _ from rfl,
      F.map_id, Category.comp_id]
    change Functor.LaxMonoidal.μ F Y_qc.obj D_qc.obj ≫
        F.map (ι.map (ε_ D_qc Y_qc)) ≫ inv (Functor.LaxMonoidal.ε F_qc) = _
    rw [hε, hη]
  have hcomp : (F.ihomComparison Y_qc.obj).app (𝟙_ X.Modules) ≫
      (ihom (F_qc.obj Y_qc)).map (inv (Functor.LaxMonoidal.ε F)) =
      (TauCeti.ihomUnitIso (F_qc.obj D_qc) (F_qc.obj Y_qc)).inv := by
    apply MonoidalClosed.uncurry_injective
    rw [TauCeti.ihomUnitIso_inv, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq,
      MonoidalCategory.whiskerLeft_comp_assoc, ihom.ev_naturality]
    change F.obj Y_qc.obj ◁ (F.ihomComparison Y_qc.obj).app (𝟙_ X.Modules) ≫
      (ihom.ev (F.obj Y_qc.obj)).app (F.obj (𝟙_ X.Modules)) ≫ inv (Functor.LaxMonoidal.ε F) = _
    rw [Functor.ihomComparison_ev_assoc]; exact hev.symm
  let _ : IsIso (((Scheme.Modules.sectionsFunctor U).ihomComparison E.obj).app (𝟙_ X.Modules) ≫
      (ihom (F.obj E.obj)).map (inv (Functor.LaxMonoidal.ε F))) := hcomp ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ ((ihom (F.obj E.obj)).map (inv (Functor.LaxMonoidal.ε F)))

/-- Over an affine open `W` of a `K`-scheme with a normal crossings divisor `D`,
sections of `Ω¹_X(log D)` identify `Γ(X, W)`-linearly with the dual module
`Γ(𝒯_X(-log D), W) →ₗ[Γ(X, W)] Γ(X, W)`. -/
noncomputable def logCotangentDualEquiv (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {D : X.IdealSheafData}
    (hD : D.IsNormalCrossings K) (W : X.affineOpens) :
    Γ(logCotangentSheaf K X D, W.1) ≃ₗ[Γ(X, W.1)]
      (Γ(logTangentSheaf K X D, W.1) →ₗ[Γ(X, W.1)] Γ(X, W.1)) :=
  let F := Scheme.Modules.sectionsFunctor W.1; let TD := logTangentSheaf K X D
  let _ : IsIso (((Functor.ihomComparison F TD).app (𝟙_ X.Modules))) := by
    have h1 := isIso_ihomComparison_sectionsFunctor_unit
      (FiniteLocallyFreeSheaf.logTangent K hD) W.2
    rw [FiniteLocallyFreeSheaf.logTangent_obj] at h1; exact h1
  ((Scheme.Modules.sectionsLinearEquiv (eqToIso (logCotangentSheaf_def K X D)) W.1).trans
    (asIso (((Functor.ihomComparison F TD).app (𝟙_ X.Modules)))).toLinearEquiv).trans
    { toFun := fun f ↦ f.hom, invFun := fun f ↦ ModuleCat.ofHom f,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Evaluating `logCotangentDualEquiv K hD W α` at `δ` equals `logCotangentPairApp D W.1 α δ`. -/
@[simp]
theorem logCotangentDualEquiv_apply (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {D : X.IdealSheafData}
    (hD : D.IsNormalCrossings K) (W : X.affineOpens) (α : Γ(logCotangentSheaf K X D, W.1))
    (δ : Γ(logTangentSheaf K X D, W.1)) :
    logCotangentDualEquiv K hD W α δ = logCotangentPairApp D W.1 α δ := by
  change ((((Functor.ihomComparison (Scheme.Modules.sectionsFunctor W.1)
    (logTangentSheaf K X D)).app (𝟙_ X.Modules)).hom
    (Scheme.Modules.sectionsLinearEquiv (eqToIso (logCotangentSheaf_def K X D)) W.1 α)).hom δ) = _
  rw [Scheme.Modules.sectionsLinearEquiv_apply]; rfl

/-- On an affine open `W` where an effective Cartier divisor `E` is generated by a non-zero-divisor
`u`, twisting a quasicoherent module `M` by `𝒪_X(-E)` induces a `Γ(X, W)`-linear equivalence
`Γ(M, W) ≃ₗ[Γ(X, W)] Γ(M ⊗ 𝒪_X(-E), W)`. -/
noncomputable def twistTensorEquivOfSpan {X : Scheme.{u}} (M : X.Modules)
    [M.IsQuasicoherent] {E : X.IdealSheafData} (hE : E.IsEffectiveCartier) (W : X.affineOpens)
    {u : Γ(X, W.1)} (hspan : E.ideal W = Ideal.span {u}) (hu : u ∈ nonZeroDivisors Γ(X, W.1)) :
    Γ(M, W.1) ≃ₗ[Γ(X, W.1)] Γ(M ⊗ hE.divisorLineBundle.dual.obj, W.1) := by
  let R := Γ(X, W.1); let F := Scheme.Modules.sectionsFunctor W.1
  let L := hE.divisorLineBundle.dual.obj
  have : L.IsQuasicoherent :=
    ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent X).obj
      ((InvertibleSheaf.toFiniteLocallyFree X).obj hE.divisorLineBundle.dual)).2
  have _ : IsIso (Functor.LaxMonoidal.μ F M L) := isIso_sectionsFunctor_μ W.2 M L
  have huE : u ∈ E.sections W.1 := by
    rw [E.sections_eq_ideal W, hspan]; exact Ideal.mem_span_singleton_self u
  let eu : Γ(E.sheaf, W.1) := E.sectionMk u huE
  let su : Γ(L, W.1) := Scheme.Modules.Hom.app (divisorLineBundleDualIsoIdealSheaf hE).inv W.1 eu
  have heu_app : sheafιApp E W.1 eu = u := E.sheafι_app_sectionMk u huE
  have hsu_app : Scheme.Modules.Hom.app (divisorLineBundleDualIsoIdealSheaf hE).hom W.1 su =
      eu := by dsimp only [su]; rw [← hom_app_comp, Iso.inv_hom_id]; rfl
  let φL : R →ₗ[R] Γ(L, W.1) :=
    { toFun := fun r ↦ r • su, map_add' := fun r₁ r₂ ↦ add_smul r₁ r₂ su,
      map_smul' := fun r₁ r₂ ↦ by simp [mul_smul] }
  have hφL_bij : Function.Bijective φL := by
    refine ⟨fun r₁ r₂ hr ↦ ?_, fun s ↦ ?_⟩
    · have h1 := congrArg (fun s ↦ sheafιApp E W.1
        (Scheme.Modules.Hom.app (divisorLineBundleDualIsoIdealSheaf hE).hom W.1 s)) hr
      change sheafιApp E W.1
          (Scheme.Modules.Hom.app (divisorLineBundleDualIsoIdealSheaf hE).hom W.1 (r₁ • su)) =
        sheafιApp E W.1
          (Scheme.Modules.Hom.app (divisorLineBundleDualIsoIdealSheaf hE).hom W.1 (r₂ • su)) at h1
      rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, hsu_app, map_smul, map_smul,
        heu_app, smul_eq_mul, smul_eq_mul] at h1
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hu).2 (r₁ - r₂) (by linear_combination h1))
    · let e := Scheme.Modules.Hom.app (divisorLineBundleDualIsoIdealSheaf hE).hom W.1 s
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (show sheafιApp E W.1 e ∈ Ideal.span {u} by
        rw [← hspan, ← E.sections_eq_ideal W]; exact E.sheafι_app_mem W.1 e)
      refine ⟨r, ?_⟩
      have he : e = r • eu := E.sheafι_app_injective W.1 (by
        change sheafιApp E W.1 e = sheafιApp E W.1 (r • eu)
        rw [map_smul, heu_app, smul_eq_mul, mul_comm]; exact hr)
      have hs : s = Scheme.Modules.Hom.app (divisorLineBundleDualIsoIdealSheaf hE).inv W.1 e := by
        rw [← hom_app_comp, Iso.hom_inv_id]; rfl
      change r • su = s; rw [hs, he, Scheme.Modules.Hom.app_smul]
  exact ((TensorProduct.rid R Γ(M, W.1)).symm.trans
    (TensorProduct.congr (LinearEquiv.refl R Γ(M, W.1))
      (LinearEquiv.ofBijective φL hφL_bij))).trans
    (asIso (Functor.LaxMonoidal.μ F M L)).toLinearEquiv

/-- On an affine open `W` where `E` is generated by a non-zero-divisor `u`, pairing the image of
`twistTensorEquivOfSpan _ hE W hspan hu ω` under `logCotangentTwistInclusion K hE` with `δ`
equals pairing `ω` with `u • δ` in `Ω¹_X(log (D * E))`. -/
theorem logCotangentPairApp_twistInclusion_span (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {D E : X.IdealSheafData} (hDE : (D * E).IsNormalCrossings K)
    (hE : E.IsEffectiveCartier) (W : X.affineOpens) {u : Γ(X, W.1)}
    (hspan : E.ideal W = Ideal.span {u}) (hu : u ∈ nonZeroDivisors Γ(X, W.1))
    (huE : u ∈ E.sections W.1)
    (ω : Γ(logCotangentSheaf K X (D * E), W.1)) (δ : Γ(logTangentSheaf K X D, W.1)) :
    have : (logCotangentSheaf K X (D * E)).IsQuasicoherent :=
      isQuasicoherent_logCotangentSheaf K hDE
    logCotangentPairApp D W.1
        (Scheme.Modules.Hom.app (logCotangentTwistInclusion K (D := D) hE) W.1
          (twistTensorEquivOfSpan (logCotangentSheaf K X (D * E)) hE W hspan hu ω)) δ =
      logCotangentPairApp (D * E) W.1 ω
        (Scheme.Modules.Hom.app (idealSheafMulLogTangent K X D E) W.1
          ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W.1)
            E.sheaf (logTangentSheaf K X D)).hom (E.sectionMk u huE ⊗ₜ[Γ(X, W.1)] δ))) := by
  intro _
  let F := Scheme.Modules.sectionsFunctor W.1; let ΩDE := logCotangentSheaf K X (D * E)
  let ω' : F.obj ΩDE := ω
  let su : F.obj hE.divisorLineBundle.dual.obj :=
    Scheme.Modules.Hom.app (divisorLineBundleDualIsoIdealSheaf hE).inv W.1 (E.sectionMk u huE)
  have htw : twistTensorEquivOfSpan ΩDE hE W hspan hu ω =
      (Functor.LaxMonoidal.μ F ΩDE hE.divisorLineBundle.dual.obj).hom (ω' ⊗ₜ[Γ(X, W.1)] su) := by
    dsimp only [twistTensorEquivOfSpan]
    change (Functor.LaxMonoidal.μ F ΩDE hE.divisorLineBundle.dual.obj).hom
      (ω' ⊗ₜ[Γ(X, W.1)] ((1 : Γ(X, W.1)) • su)) = _
    rw [one_smul]
  rw [htw, logCotangentPairApp_twistInclusion]
  have hs : Scheme.Modules.Hom.app (divisorLineBundleDualIsoIdealSheaf hE).hom W.1 su =
      E.sectionMk u huE := by
    dsimp only [su]; rw [← hom_app_comp, Iso.inv_hom_id]; rfl
  change logCotangentPairApp (D * E) W.1 ω
    (Scheme.Modules.Hom.app (idealSheafMulLogTangent K X D E) W.1
      ((Functor.LaxMonoidal.μ F E.sheaf (logTangentSheaf K X D)).hom
        (Scheme.Modules.Hom.app (divisorLineBundleDualIsoIdealSheaf hE).hom W.1 su ⊗ₜ[Γ(X, W.1)]
          δ))) = _
  rw [hs]

/-- On an affine open `W` disjoint from `E.support`, `logCotangentTwistInclusion K hE` induces an
isomorphism on sections whenever `D` and `D * E` have normal crossings over `K`. -/
theorem isIso_sectionsFunctor_logCotangentTwistInclusion_of_disjoint (K : Type u) [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))]
    {D E : X.IdealSheafData} (hD : D.IsNormalCrossings K) (hDE : (D * E).IsNormalCrossings K)
    (hE : E.IsEffectiveCartier) {W : X.affineOpens}
    (hW : Disjoint (W.1 : Set X) (E.support : Set X)) :
    IsIso ((Scheme.Modules.sectionsFunctor W.1).map
      (logCotangentTwistInclusion K (D := D) hE)) := by
  let R := Γ(X, W.1); let F := Scheme.Modules.sectionsFunctor W.1
  let TD := logTangentSheaf K X D; let TDE := logTangentSheaf K X (D * E)
  let ΩDE := logCotangentSheaf K X (D * E)
  have : ΩDE.IsQuasicoherent := isQuasicoherent_logCotangentSheaf K hDE
  have hEtop : E.sections W.1 = ⊤ := sections_eq_top_of_disjoint_support E hW
  have hspan : E.ideal W = Ideal.span {(1 : R)} := by
    rw [← E.sections_eq_ideal W, hEtop, Ideal.span_singleton_one]
  have h1E : (1 : R) ∈ E.sections W.1 := hEtop ▸ Submodule.mem_top
  let e1 : Γ(E.sheaf, W.1) := E.sectionMk 1 h1E; let e1' : F.obj E.sheaf := e1
  let eTens := twistTensorEquivOfSpan ΩDE hE W hspan (Submonoid.one_mem _)
  let φT : Γ(TD, W.1) →ₗ[R] Γ(TDE, W.1) :=
    { toFun := fun δ ↦ (F.map (idealSheafMulLogTangent K X D E)).hom
        ((Functor.LaxMonoidal.μ F E.sheaf TD).hom (e1' ⊗ₜ[R] (δ : F.obj TD)))
      map_add' := fun δ₁ δ₂ ↦ by
        let δ₁' : F.obj TD := δ₁; let δ₂' : F.obj TD := δ₂
        change (F.map (idealSheafMulLogTangent K X D E)).hom
          ((Functor.LaxMonoidal.μ F E.sheaf TD).hom (e1' ⊗ₜ[R] (δ₁' + δ₂'))) = _
        rw [TensorProduct.tmul_add, map_add, map_add]; rfl
      map_smul' := fun r δ ↦ by
        let δ' : F.obj TD := δ
        change (F.map (idealSheafMulLogTangent K X D E)).hom
          ((Functor.LaxMonoidal.μ F E.sheaf TD).hom (e1' ⊗ₜ[R] (r • δ'))) = _
        rw [TensorProduct.tmul_smul, map_smul, map_smul]; rfl }
  have hφT_bij : Function.Bijective φT := by
    let : Algebra K R := ((X.baseRingToStructurePresheaf K).app (op W.1)).hom.toAlgebra
    have hideal : (D * E).ideal W = D.ideal W := by
      rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ← E.sections_eq_ideal W, hEtop,
        Ideal.mul_top]
    have hφT_ι : ∀ δ : Γ(TD, W.1), Scheme.Modules.Hom.app (logTangentι K X (D * E)) W.1 (φT δ) =
        Scheme.Modules.Hom.app (logTangentι K X D) W.1 δ := fun δ ↦ by
      dsimp only [φT]
      change Scheme.Modules.Hom.app (logTangentι K X (D * E)) W.1
        (Scheme.Modules.Hom.app (idealSheafMulLogTangent K X D E) W.1
          ((Functor.LaxMonoidal.μ F E.sheaf TD).hom (e1 ⊗ₜ[R] δ))) = _
      rw [idealSheafMulLogTangent_app_tmul]; change sheafιApp E W.1 e1 • _ = _
      rw [show sheafιApp E W.1 e1 = (1 : R) from E.sheafι_app_sectionMk 1 h1E, one_smul]
    refine ⟨fun δ₁ δ₂ hδ ↦ (logTangentSectionsEquiv K W).injective (Subtype.ext ?_), fun η ↦ ?_⟩
    · rw [logTangentSectionsEquiv_apply, logTangentSectionsEquiv_apply, ← hφT_ι δ₁, ← hφT_ι δ₂, hδ]
    · refine ⟨(logTangentSectionsEquiv K W).symm ⟨(logTangentSectionsEquiv K W η).1,
        hideal ▸ (logTangentSectionsEquiv K W η).2⟩, (logTangentSectionsEquiv K W).injective
        (Subtype.ext ?_)⟩
      rw [logTangentSectionsEquiv_apply, hφT_ι, ← logTangentSectionsEquiv_apply,
        LinearEquiv.apply_symm_apply]
  let eT : Γ(TD, W.1) ≃ₗ[R] Γ(TDE, W.1) := LinearEquiv.ofBijective φT hφT_bij
  let eΩD := logCotangentDualEquiv K hD W; let eΩDE := logCotangentDualEquiv K hDE W
  let eDual : (Γ(TDE, W.1) →ₗ[R] R) ≃ₗ[R] (Γ(TD, W.1) →ₗ[R] R) :=
    LinearEquiv.arrowCongr eT.symm (LinearEquiv.refl R R)
  have hfull : ∀ x : Γ(ΩDE ⊗ hE.divisorLineBundle.dual.obj, W.1),
      ((F.map (logCotangentTwistInclusion K (D := D) hE)).hom x) =
        eΩD.symm (eDual (eΩDE (eTens.symm x))) := fun x ↦ by
    apply eΩD.injective; rw [eΩD.apply_symm_apply]; ext δ; let ω := eTens.symm x
    rw [show eΩD ((F.map (logCotangentTwistInclusion K (D := D) hE)).hom x) δ =
        logCotangentPairApp D W.1
          (Scheme.Modules.Hom.app (logCotangentTwistInclusion K (D := D) hE) W.1 (eTens ω)) δ by
        rw [eTens.apply_symm_apply x]; exact logCotangentDualEquiv_apply K hD W _ δ,
      logCotangentPairApp_twistInclusion_span K hDE hE W hspan (Submonoid.one_mem _) h1E,
      ← logCotangentDualEquiv_apply K hDE W]
    change eΩDE ω (eT δ) = (LinearEquiv.arrowCongr eT.symm (LinearEquiv.refl R R) (eΩDE ω)) δ
    rw [LinearEquiv.arrowCongr_apply]; simp
  rw [ConcreteCategory.isIso_iff_bijective]
  have hbij := eΩD.symm.bijective.comp (eDual.bijective.comp
    (eΩDE.bijective.comp eTens.symm.bijective))
  exact ⟨fun x y h ↦ hbij.1 ((hfull x).symm.trans (h.trans (hfull y))),
    fun y ↦ let ⟨x, hx⟩ := hbij.2 y; ⟨x, (hfull x).trans hx⟩⟩

end TwistedLogCotangentInclusion

end PaperLib.AlgebraicGeometry
