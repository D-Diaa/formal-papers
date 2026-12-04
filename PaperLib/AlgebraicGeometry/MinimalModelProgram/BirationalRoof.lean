module

public import PaperLib.AlgebraicGeometry.MinimalModelProgram.LogPair.Models
public import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity

import PaperLib.AlgebraicGeometry.CartierDivisor.LinearSystem
import PaperLib.AlgebraicGeometry.Compactification.Boundary
import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Basic
import PaperLib.AlgebraicGeometry.Normalization.Nagata
import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
import PaperLib.AlgebraicGeometry.WeilDivisor.RegularPicard
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.AlgebraicGeometry.Compactification.Refinement
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.RingTheory.OrderOfVanishing

/-!
# Codimension-One Zariski Regularity, Big Pushforwards, and Common Modifications

Under standard Lean axioms, this module develops the birational roof and divisor-pushforward
foundations required to pass between log minimal models and log canonical models:

1. **Zariski's Main Theorem in codimension one (`mem_maxIsoOpen_of_coheight_eq_one`)**: for any
   modification $f \colon Y \to Z$ from an integral scheme $Y$ onto a normal Noetherian integral
   scheme $Z$, every codimension-one point $z \in Z^{(1)}$ lies in $f.\mathrm{maxIsoOpen}$. Hence
   $f$ induces a birational contraction $f.\mathrm{toRationalMap} \colon Y \dashrightarrow Z$
   sending each $z \in Z^{(1)}$ to its unique preimage outside $\mathrm{Exc}(f)$, where dominant
   $\mathbb{R}$-Cartier pullbacks evaluate strictly to $D(z)$.
2. **Contraction composition and pushforward of bigness**: birational contractions and their
   $\mathbb{R}$-Weil divisor pushforwards compose functorially (`isBirationalContraction_comp`,
   `birationalPushforward_comp`), and pushing forward a big $\mathbb{R}$-Weil divisor onto a normal
   projective variety over $k$ preserves bigness (`birationalPushforward_isBigWeilDivisor`,
   `birationalPushforward_isRBig`).
3. **Common modifications over a normal base (`exists_common_modification_over`)**: any two
   $k$-modifications $f_1 \colon W_1 \to Z$ and $f_2 \colon W_2 \to Z$ between normal Noetherian
   integral varieties over $k$ admit a common normal Noetherian integral $k$-modification
   $g_1 \colon W' \to W_1$, $g_2 \colon W' \to W_2$ with $g_1 \circ f_1 = g_2 \circ f_2$.

## Main declarations

- `AlgebraicGeometry.mem_maxIsoOpen_of_coheight_eq_one`,
  `AlgebraicGeometry.isBirationalContraction_toRationalMap_of_isModification`,
  `AlgebraicGeometry.codimOneMap_toRationalMap_of_isModification`,
  `AlgebraicGeometry.pullbackRCartier_apply_of_notMem_exceptionalLocus`,
  `AlgebraicGeometry.pullbackRCartier_codimOneMap_of_isModification`,
  `AlgebraicGeometry.pullbackRCartier_nonneg`,
  `AlgebraicGeometry.pullbackRCartier_le_iff_of_isModification`.
- `AlgebraicGeometry.isBirationalContraction_comp`,
  `AlgebraicGeometry.codimOneMap_comp`,
  `AlgebraicGeometry.birationalPushforward_comp`,
  `AlgebraicGeometry.birationalPushforward_isRLinearEquiv`,
  `AlgebraicGeometry.birationalPushforward_isBigWeilDivisor`,
  `AlgebraicGeometry.birationalPushforward_isRBig`.
- `AlgebraicGeometry.exists_common_modification_over`.
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

noncomputable section

/-! ### Part 1: Zariski's Main Theorem in Codimension One and Modification Contractions -/

section CodimensionOneMaxIsoOpen

private lemma isLocalHom_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    IsLocalHom e.toRingHom :=
  ⟨fun a ha ↦ by convert ha.map e.symm.toRingHom.toMonoidHom; exact (e.symm_apply_apply a).symm⟩

private lemma existsUnique_preimage_codimOne_of_isModification {Y Z : Scheme.{u}} [IsIntegral Y]
    [IsIntegral Z] [IsNormalScheme Z] [IsLocallyNoetherian Z] (f : Y ⟶ Z) [IsModification f]
    (z : CodimensionOnePoint Z) : ∃! y : Y, f y = z.1 := by
  let R := Z.presheaf.stalk z.1
  have hreg : IsRegularLocalRing R :=
    Scheme.mem_regularLocus.mp (CodimensionOnePoint.mem_regularLocus_of_isNormalScheme z)
  have : Ring.KrullDimLE 1 R := by
    rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, z.2]
    exact le_rfl
  have : ValuationRing R :=
    TauCeti.IsRegularLocalRing.valuationRing_of_ringKrullDim_le_one
      (Ring.krullDimLE_iff.mp inferInstance)
  let V := ValuationRing.valuationSubring R Z.functionField
  let eV : R ≃+* V := ValuationRing.equivValuationSubring R Z.functionField
  let vToK : CommRingCat.of V ⟶ Z.functionField :=
    CommRingCat.ofHom (algebraMap V Z.functionField)
  let i₁ : Spec Z.functionField ⟶ Y :=
    Spec.map (inv f.functionFieldMap) ≫ Y.fromSpecStalk (genericPoint Y)
  let i₂ : Spec (.of V) ⟶ Z :=
    Spec.map (CommRingCat.ofHom eV.toRingHom) ≫ Z.fromSpecStalk z.1
  have hsq : CommSq i₁ (Spec.map vToK) f i₂ := by
    refine ⟨?_⟩
    dsimp only [i₁, i₂]
    rw [Category.assoc, ← f.SpecMap_functionFieldMap_fromSpecStalk, ← Spec.map_comp_assoc,
      IsIso.hom_inv_id, Spec.map_id, Category.id_comp, ← Spec.map_comp_assoc]
    have hhom : CommRingCat.ofHom eV.toRingHom ≫ vToK =
        Z.presheaf.stalkSpecializes ((genericPoint_spec Z).specializes (Set.mem_univ z.1)) := by
      ext r
      exact ValuationRing.coe_equivValuationSubring R Z.functionField r
    rw [hhom, Z.SpecMap_stalkSpecializes_fromSpecStalk
      ((genericPoint_spec Z).specializes (Set.mem_univ z.1))]
  let sq : ValuativeCommSq f :=
    { R := V, K := Z.functionField, i₁ := i₁, i₂ := i₂, commSq := hsq }
  obtain ⟨⟨l₀, hl₀_top, hl₀_bot⟩⟩ :=
    (UniversallyClosed.eq_valuativeCriterion.le _ _ f inferInstance).1 sq
  dsimp only [sq] at hl₀_top hl₀_bot
  let y₀ : Y := l₀ (IsLocalRing.closedPoint V)
  have hy₀ : f y₀ = z.1 := by
    change (l₀ ≫ f) (IsLocalRing.closedPoint V) = z.1
    rw [hl₀_bot]
    dsimp only [i₂]
    have : IsLocalHom (CommRingCat.ofHom eV.toRingHom).hom := isLocalHom_of_ringEquiv eV
    change Z.fromSpecStalk z.1
      (Spec.map (CommRingCat.ofHom eV.toRingHom) (IsLocalRing.closedPoint V)) = z.1
    rw [Spec_closedPoint (f := CommRingCat.ofHom eV.toRingHom), Scheme.fromSpecStalk_closedPoint]
  refine ⟨y₀, hy₀, fun y hy ↦ ?_⟩
  let S := Y.presheaf.stalk y
  let locA : LocalSubring Y.functionField := LocalSubring.range (algebraMap S Y.functionField)
  obtain ⟨W, hAW, hAW_loc⟩ := LocalSubring.exists_le_valuationSubring locA
  let eSA : S ≃+* locA.toSubring :=
    RingEquiv.ofBijective (algebraMap S Y.functionField).rangeRestrict
      ⟨fun _ _ h ↦ IsFractionRing.injective S Y.functionField (congrArg Subtype.val h),
        (algebraMap S Y.functionField).rangeRestrict_surjective⟩
  have heSA_loc : IsLocalHom eSA.toRingHom := isLocalHom_of_ringEquiv eSA
  let ψSW : S →+* W := (Subring.inclusion hAW).comp eSA.toRingHom
  have hψSW_loc : IsLocalHom ψSW := @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ hAW_loc heSA_loc
  let eK : Z.functionField ≃+* Y.functionField := IsBirational.functionFieldRingEquiv f
  let V' : ValuationSubring Z.functionField := W.comap eK.toRingHom
  let eVW : V' ≃+* W :=
    { toFun v := ⟨eK v.1, v.2⟩
      invFun w := ⟨eK.symm w.1, by simp [V', ValuationSubring.mem_comap, w.2]⟩
      left_inv v := Subtype.ext (eK.symm_apply_apply v.1)
      right_inv w := Subtype.ext (eK.apply_symm_apply w.1)
      map_mul' a b := Subtype.ext (eK.map_mul a.1 b.1)
      map_add' a b := Subtype.ext (eK.map_add a.1 b.1) }
  have heVW_loc : IsLocalHom eVW.symm.toRingHom := isLocalHom_of_ringEquiv eVW.symm
  let φS' : S →+* V' := eVW.symm.toRingHom.comp ψSW
  have hφS'_loc : IsLocalHom φS' := @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ heVW_loc hψSW_loc
  let gRS_hom : R ⟶ S := Z.presheaf.stalkSpecializes (specializes_of_eq hy) ≫ f.stalkMap y
  have : IsIso (Z.presheaf.stalkSpecializes (specializes_of_eq hy)) :=
    ⟨⟨Z.presheaf.stalkSpecializes (specializes_of_eq hy.symm),
      (TopCat.Presheaf.stalkSpecializes_comp Z.presheaf _ _).trans
        (TopCat.Presheaf.stalkSpecializes_refl Z.presheaf _),
      (TopCat.Presheaf.stalkSpecializes_comp Z.presheaf _ _).trans
        (TopCat.Presheaf.stalkSpecializes_refl Z.presheaf _)⟩⟩
  have : IsLocalHom (Z.presheaf.stalkSpecializes (specializes_of_eq hy)).hom :=
    isLocalHom_of_isIso (Z.presheaf.stalkSpecializes (specializes_of_eq hy))
  have : IsLocalHom (f.stalkMap y).hom := inferInstance
  have hgRS_loc : IsLocalHom gRS_hom.hom := inferInstance
  have hst : ∀ r : R, algebraMap S Y.functionField (gRS_hom r) =
      eK (algebraMap R Z.functionField r) := fun r ↦ by
    symm
    have halg : algebraMap R Z.functionField r =
        algebraMap (Z.presheaf.stalk (f y)) Z.functionField
          (Z.presheaf.stalkSpecializes (specializes_of_eq hy) r) := by
      have hc := TopCat.Presheaf.stalkSpecializes_comp Z.presheaf
        ((genericPoint_spec Z).specializes (Set.mem_univ (f y))) (specializes_of_eq hy)
      exact congr($hc r).symm
    rw [IsBirational.functionFieldRingEquiv_apply, halg, f.functionFieldMap_algebraMap_stalk y]
    rfl
  have hVV'_le : V.toLocalSubring.toSubring ≤ V'.toLocalSubring.toSubring := by
    intro x hx
    obtain ⟨r, rfl⟩ : ∃ r : R, (eV r : Z.functionField) = x :=
      ⟨eV.symm ⟨x, hx⟩, congrArg Subtype.val (eV.apply_symm_apply ⟨x, hx⟩)⟩
    change eK (eV r : Z.functionField) ∈ W.toSubring
    rw [ValuationRing.coe_equivValuationSubring R Z.functionField r, ← hst r]
    exact (ψSW (gRS_hom r)).2
  have hVV'_loc : V.toLocalSubring ≤ V'.toLocalSubring := by
    refine ⟨hVV'_le, ?_⟩
    have hinc : Subring.inclusion hVV'_le = (φS'.comp gRS_hom.hom).comp eV.symm.toRingHom := by
      ext v
      change (v : Z.functionField) =
        eK.symm (algebraMap S Y.functionField (gRS_hom (eV.symm ⟨v.1, v.2⟩)))
      rw [hst, eK.symm_apply_apply,
        ValuationRing.algebraMap_equivValuationSubring_symm_apply R Z.functionField ⟨v.1, v.2⟩]
    have h1 : IsLocalHom (φS'.comp gRS_hom.hom) :=
      @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ hφS'_loc hgRS_loc
    exact hinc ▸ @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ h1 (isLocalHom_of_ringEquiv eV.symm)
  have hV_eq : V = V' :=
    ValuationSubring.toLocalSubring_injective (V.isMax_toLocalSubring.eq_of_le hVV'_loc)
  let eV'V : V' ≃+* V := RingEquiv.subringCongr (congrArg ValuationSubring.toSubring hV_eq.symm)
  let φS : S →+* V := eV'V.toRingHom.comp φS'
  have hφS_local : IsLocalHom φS :=
    @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ (isLocalHom_of_ringEquiv eV'V) hφS'_loc
  let l_y : Spec (.of V) ⟶ Y := Spec.map (CommRingCat.ofHom φS) ≫ Y.fromSpecStalk y
  have hl_y_top : Spec.map vToK ≫ l_y = i₁ := by
    dsimp only [l_y, i₁]
    rw [← Spec.map_comp_assoc]
    have hhom : CommRingCat.ofHom φS ≫ vToK =
        Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes (Set.mem_univ y)) ≫
          inv f.functionFieldMap := by
      ext s
      apply (ConcreteCategory.bijective_of_isIso f.functionFieldMap).1
      change f.functionFieldMap (eK.symm (algebraMap S Y.functionField s)) =
        (Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes (Set.mem_univ y)) ≫
          inv f.functionFieldMap ≫ f.functionFieldMap) s
      rw [IsIso.inv_hom_id, Category.comp_id,
        IsBirational.functionFieldMap_functionFieldRingEquiv_symm_apply f]
      rfl
    rw [hhom, Spec.map_comp_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have hl_y_bot : l_y ≫ f = i₂ := by
    dsimp only [l_y, i₂]
    rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.map_comp_assoc,
      ← Z.SpecMap_stalkSpecializes_fromSpecStalk (specializes_of_eq hy), ← Spec.map_comp_assoc]
    have hhom : gRS_hom ≫ CommRingCat.ofHom φS = CommRingCat.ofHom eV.toRingHom := by
      ext r
      change eK.symm (algebraMap S Y.functionField (gRS_hom r)) = (eV r : Z.functionField)
      rw [hst, eK.symm_apply_apply, ValuationRing.coe_equivValuationSubring R Z.functionField r]
    exact congrArg (fun h ↦ Spec.map h ≫ Z.fromSpecStalk z.1)
      ((Category.assoc _ _ _).symm.trans hhom)
  have huniq : Subsingleton sq.commSq.LiftStruct := IsSeparated.valuativeCriterion (f := f) sq
  have hl_eq : l_y = l₀ := congrArg CommSq.LiftStruct.l <|
    @Subsingleton.elim _ huniq
      { l := l_y, fac_left := hl_y_top, fac_right := hl_y_bot }
      { l := l₀, fac_left := hl₀_top, fac_right := hl₀_bot }
  have hy_eval : l_y (IsLocalRing.closedPoint V) = y := by
    dsimp only [l_y]
    have : IsLocalHom (CommRingCat.ofHom φS).hom := hφS_local
    change Y.fromSpecStalk y (Spec.map (CommRingCat.ofHom φS) (IsLocalRing.closedPoint V)) = y
    rw [Spec_closedPoint (f := CommRingCat.ofHom φS), Scheme.fromSpecStalk_closedPoint]
  exact hy_eval.symm.trans
    (congrArg (fun g : Spec (.of V) ⟶ Y ↦ g (IsLocalRing.closedPoint V)) hl_eq)

/-- **Zariski's Main Theorem in Codimension One**: for any modification $f \colon Y \to Z$ from an
integral scheme $Y$ onto a normal Noetherian integral scheme $Z$, every codimension-one point
$z \in Z^{(1)}$ lies in the maximal isomorphism open $f.\mathrm{maxIsoOpen}$. -/
theorem mem_maxIsoOpen_of_coheight_eq_one {Y Z : Scheme.{u}} [IsIntegral Y] [IsIntegral Z]
    [IsNormalScheme Z] [IsNoetherian Z] (f : Y ⟶ Z) [IsModification f]
    (z : CodimensionOnePoint Z) : (z : Z) ∈ f.maxIsoOpen := by
  obtain ⟨y₀, hy₀, hy₀_uniq⟩ := existsUnique_preimage_codimOne_of_isModification f z
  obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hzV₀, -⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z.1) isOpen_univ
  obtain ⟨_, ⟨W, hW, rfl⟩, hy₀W, hWV₀⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open
      (show y₀ ∈ f ⁻¹ᵁ V₀ from by change f y₀ ∈ V₀; rwa [hy₀]) (f ⁻¹ᵁ V₀).isOpen
  let U₀ : Z.Opens :=
    V₀ ⊓ ⟨(f '' (W : Set Y)ᶜ)ᶜ, (f.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩
  obtain ⟨s, hsU₀, hzs⟩ := hV₀.exists_basicOpen_le (V := U₀)
    ⟨z.1, ⟨hzV₀, fun ⟨y, hyW, hfy⟩ ↦ hyW (hy₀_uniq y hfy ▸ hy₀W)⟩⟩ hzV₀
  let U : Z.Opens := Z.basicOpen s
  have hpreU : f ⁻¹ᵁ U = Y.basicOpen (f.appLE V₀ W hWV₀ s) := by
    rw [Scheme.basicOpen_appLE f W V₀ hWV₀ s,
      inf_eq_right.mpr fun y hy ↦ by_contra fun hyW ↦ (hsU₀ hy).2 ⟨y, hyW, rfl⟩]
  have hiso_U : IsIso (f ∣_ U) := by
    have : IsAffine U.toScheme := hV₀.basicOpen s
    have : IsAffine (f ⁻¹ᵁ U).toScheme := hpreU ▸ hW.basicOpen (f.appLE V₀ W hWV₀ s)
    have : IsIso (f ∣_ U).appTop := by
      rw [morphismRestrict_appTop]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (IsModification.isIso_app f _)
        (Functor.map_isIso Y.presheaf (eqToIso (image_morphismRestrict_preimage f U ⊤)).op.hom)
    have : IsIso ((f ∣_ U) ≫ U.toScheme.toSpecΓ) := by
      rw [Scheme.toSpecΓ_naturality]; infer_instance
    exact IsIso.of_isIso_comp_right (f ∣_ U) U.toScheme.toSpecΓ
  exact (f.le_maxIsoOpen_iff.mpr hiso_U) hzs

private lemma isIso_stalkSpecializes_of_eq {X : Scheme.{u}} {x y : X} (h : x = y) :
    IsIso (X.presheaf.stalkSpecializes (specializes_of_eq h)) :=
  ⟨⟨X.presheaf.stalkSpecializes (specializes_of_eq h.symm),
    (TopCat.Presheaf.stalkSpecializes_comp ..).trans (TopCat.Presheaf.stalkSpecializes_refl ..),
    (TopCat.Presheaf.stalkSpecializes_comp ..).trans (TopCat.Presheaf.stalkSpecializes_refl ..)⟩⟩

private lemma isIso_stalkMap_of_notMem_exceptionalLocus {Y Z : Scheme.{u}} (f : Y ⟶ Z) {y : Y}
    (hy : y ∉ f.exceptionalLocus) : IsIso (f.stalkMap y) := by
  have hyU : y ∈ f ⁻¹ᵁ f.maxIsoOpen := not_not.mp ((f.mem_exceptionalLocus_iff).not.mp hy)
  exact ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
    (morphismRestrictStalkMap f f.maxIsoOpen ⟨y, hyU⟩)).mp
    ((MorphismProperty.isomorphisms.iff _).mpr
      (((isIso_iff_isIso_stalkMap (f ∣_ f.maxIsoOpen)).mp inferInstance).2 ⟨y, hyU⟩))

private lemma coheight_apply_of_notMem_exceptionalLocus {Y Z : Scheme.{u}} (f : Y ⟶ Z) {y : Y}
    (hy : y ∉ f.exceptionalLocus) : Order.coheight (f y) = Order.coheight y := by
  let yU : (f ⁻¹ᵁ f.maxIsoOpen).toScheme :=
    ⟨y, not_not.mp ((f.mem_exceptionalLocus_iff).not.mp hy)⟩
  rw [show f y = f.maxIsoOpen.ι ((f ∣_ f.maxIsoOpen) yU) from by
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]; rfl,
    coheight_eq_of_isOpenImmersion f.maxIsoOpen.ι, coheight_eq_of_isOpenImmersion (f ∣_ _),
    ← coheight_eq_of_isOpenImmersion (f ⁻¹ᵁ f.maxIsoOpen).ι (x := yU)]
  rfl

private lemma valuationSubring_comap_of_isIso_stalkMap {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsNormalScheme Y] [IsLocallyNoetherian Y]
    [IsIntegral Z] [IsNormalScheme Z] [IsLocallyNoetherian Z]
    (f : Y ⟶ Z) [IsBirational f] (y : CodimensionOnePoint Y) (z : CodimensionOnePoint Z)
    (hyz : f y.1 = z.1) [IsIso (f.stalkMap y.1)] :
    y.valuationSubring.comap (IsBirational.functionFieldRingEquiv f).toRingHom =
      z.valuationSubring := by
  ext q
  change (∃ s : Y.presheaf.stalk y.1,
      algebraMap (Y.presheaf.stalk y.1) Y.functionField s = f.functionFieldMap q) ↔
    ∃ t : Z.presheaf.stalk z.1, algebraMap (Z.presheaf.stalk z.1) Z.functionField t = q
  let σ := Z.presheaf.stalkSpecializes (specializes_of_eq hyz)
  have : IsIso σ := isIso_stalkSpecializes_of_eq hyz
  let eS : Z.presheaf.stalk z.1 ≅ Y.presheaf.stalk y.1 := asIso σ ≪≫ asIso (f.stalkMap y.1)
  have hcomm : ∀ t : Z.presheaf.stalk z.1,
      algebraMap (Y.presheaf.stalk y.1) Y.functionField (eS.hom t) =
        f.functionFieldMap (algebraMap (Z.presheaf.stalk z.1) Z.functionField t) := fun t ↦ by
    change algebraMap (Y.presheaf.stalk y.1) Y.functionField (f.stalkMap y.1 (σ t)) = _
    rw [← f.functionFieldMap_algebraMap_stalk y.1 (σ t)]
    have hc := TopCat.Presheaf.stalkSpecializes_comp Z.presheaf
      ((genericPoint_spec Z).specializes (Set.mem_univ (f y.1))) (specializes_of_eq hyz)
    exact congrArg f.functionFieldMap.hom congr($hc t)
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨eS.inv s, (IsBirational.functionFieldRingEquiv f).injective ?_⟩,
    fun ⟨t, ht⟩ ↦ ⟨eS.hom t, (hcomm t).trans (congrArg f.functionFieldMap.hom ht)⟩⟩
  change f.functionFieldMap (algebraMap (Z.presheaf.stalk z.1) Z.functionField (eS.inv s)) =
    f.functionFieldMap q
  rw [← hcomm, Iso.inv_hom_id_apply, hs]

private lemma functionFieldRingEquiv_of_toRationalMap_eq {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] {e : X.PartialIso Y} {φ : X ⤏ Y} [φ.IsBirational]
    (he : e.toRationalMap = φ) :
    Scheme.RationalMap.functionFieldRingEquiv φ =
      (have : Nonempty e.source := e.dense_source.nonempty.to_subtype
       have : Nonempty e.target := e.dense_target.nonempty.to_subtype
       ((IsBirational.functionFieldRingEquiv e.target.ι).trans
         (IsBirational.functionFieldRingEquiv e.iso.hom)).trans
         (IsBirational.functionFieldRingEquiv e.source.ι).symm) := by
  let e₀ := φ.partialIso
  have : Nonempty e.source := e.dense_source.nonempty.to_subtype
  have : Nonempty e.target := e.dense_target.nonempty.to_subtype
  have : Nonempty e₀.source := e₀.dense_source.nonempty.to_subtype
  have : Nonempty e₀.target := e₀.dense_target.nonempty.to_subtype
  obtain ⟨W, hW, hW₁, hW₂, hcomm⟩ :=
    Scheme.PartialMap.toRationalMap_eq_iff.mp (he.trans φ.toRationalMap_partialIso.symm)
  have : Nonempty W := hW.nonempty.to_subtype
  have hle₁ : W ≤ e.source := hW₁
  have hle₂ : W ≤ e₀.source := hW₂
  have : IsDominant W.ι := Opens.isDominant_ι hW
  have : IsDominant (X.homOfLE hle₁) :=
    ⟨(X.homOfLE hle₁).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsDominant (X.homOfLE hle₂) :=
    ⟨(X.homOfLE hle₂).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have hW_eq : X.homOfLE hle₁ ≫ e.iso.hom ≫ e.target.ι =
      X.homOfLE hle₂ ≫ e₀.iso.hom ≫ e₀.target.ι := by
    simpa [Scheme.PartialMap.restrict, Scheme.PartialIso.toPartialMap, Category.assoc] using hcomm
  ext a
  apply (IsBirational.functionFieldRingEquiv W.ι).injective
  have hff : ∀ {g₁ g₂ : W.toScheme ⟶ X} [IsDominant g₁] [IsDominant g₂] (b : X.functionField),
      g₁ = g₂ → g₁.functionFieldMap b = g₂.functionFieldMap b := by rintro _ _ _ _ _ rfl; rfl
  have hffY : ∀ {g₁ g₂ : W.toScheme ⟶ Y} [IsDominant g₁] [IsDominant g₂],
      g₁ = g₂ → g₁.functionFieldMap a = g₂.functionFieldMap a := by rintro _ _ _ _ rfl; rfl
  have hside : ∀ (d : X.PartialIso Y) [Nonempty d.source] [Nonempty d.target] (hle : W ≤ d.source)
      [IsDominant (X.homOfLE hle)],
      W.ι.functionFieldMap (((IsBirational.functionFieldRingEquiv d.target.ι).trans
        (IsBirational.functionFieldRingEquiv d.iso.hom)).trans
        (IsBirational.functionFieldRingEquiv d.source.ι).symm a) =
      (X.homOfLE hle ≫ d.iso.hom ≫ d.target.ι).functionFieldMap a := by
    intro d _ _ hle _
    rw [hff _ (X.homOfLE_ι hle).symm, Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply]
    change (X.homOfLE hle).functionFieldMap (d.source.ι.functionFieldMap
      ((IsBirational.functionFieldRingEquiv d.source.ι).symm
        (d.iso.hom.functionFieldMap (d.target.ι.functionFieldMap a)))) = _
    rw [IsBirational.functionFieldMap_functionFieldRingEquiv_symm_apply d.source.ι,
      Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp]
    rfl
  exact (hside e₀ hle₂).trans ((hffY hW_eq.symm).trans (hside e hle₁).symm)

private lemma functionFieldRingEquiv_toRationalMap {Y Z : Scheme.{u}} [IsIntegral Y] [IsIntegral Z]
    (f : Y ⟶ Z) [IsBirational f] :
    Scheme.RationalMap.functionFieldRingEquiv f.toRationalMap =
      IsBirational.functionFieldRingEquiv f := by
  let e := IsBirational.partialIso f
  have : Nonempty e.source := e.dense_source.nonempty.to_subtype
  have : Nonempty e.target := e.dense_target.nonempty.to_subtype
  rw [functionFieldRingEquiv_of_toRationalMap_eq (IsBirational.toRationalMap_partialIso f)]
  have hover : e.iso.hom ≫ e.target.ι = e.source.ι ≫ f := by
    simpa [Scheme.PartialIso.IsOver] using IsBirational.partialIso_isOver f
  have hff : ∀ {g₁ g₂ : e.source.toScheme ⟶ Z} [IsDominant g₁] [IsDominant g₂]
      (a : Z.functionField), g₁ = g₂ → g₁.functionFieldMap a = g₂.functionFieldMap a := by
    rintro _ _ _ _ _ rfl; rfl
  ext a
  apply (IsBirational.functionFieldRingEquiv e.source.ι).injective
  change (IsBirational.functionFieldRingEquiv e.source.ι)
      ((IsBirational.functionFieldRingEquiv e.source.ι).symm
        ((IsBirational.functionFieldRingEquiv e.iso.hom)
          ((IsBirational.functionFieldRingEquiv e.target.ι) a))) =
    (IsBirational.functionFieldRingEquiv e.source.ι) (IsBirational.functionFieldRingEquiv f a)
  rw [RingEquiv.apply_symm_apply]
  change e.iso.hom.functionFieldMap (e.target.ι.functionFieldMap a) =
    e.source.ι.functionFieldMap (f.functionFieldMap a)
  rw [show e.iso.hom.functionFieldMap (e.target.ι.functionFieldMap a) =
        (e.iso.hom ≫ e.target.ι).functionFieldMap a by
      rw [Scheme.Hom.functionFieldMap_comp]; rfl,
    show e.source.ι.functionFieldMap (f.functionFieldMap a) =
        (e.source.ι ≫ f).functionFieldMap a by
      rw [Scheme.Hom.functionFieldMap_comp]; rfl]
  exact hff a hover

private lemma exists_codimOne_preimage_notMem_exceptionalLocus {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
    (f : Y ⟶ Z) [IsModification f] (z : CodimensionOnePoint Z) :
    ∃ y : CodimensionOnePoint Y, (y : Y) ∉ f.exceptionalLocus ∧ f (y : Y) = (z : Z) := by
  have hz : (z : Z) ∈ f.maxIsoOpen := mem_maxIsoOpen_of_coheight_eq_one f z
  let u_y : (f ⁻¹ᵁ f.maxIsoOpen).toScheme := inv (f ∣_ f.maxIsoOpen) ⟨z.1, hz⟩
  have hfy : f u_y.1 = z.1 := by
    have h := congrArg (fun g : (f.maxIsoOpen).toScheme ⟶ Z ↦ g ⟨z.1, hz⟩)
      (by rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp] :
        inv (f ∣_ f.maxIsoOpen) ≫ (f ∣_ f.maxIsoOpen) ≫ f.maxIsoOpen.ι = f.maxIsoOpen.ι)
    rwa [morphismRestrict_ι] at h
  have hy_notExc : u_y.1 ∉ f.exceptionalLocus := by
    rw [Scheme.Hom.mem_exceptionalLocus_iff, hfy, not_not]; exact hz
  have hy_coh : Order.coheight u_y.1 = 1 :=
    (coheight_apply_of_notMem_exceptionalLocus f hy_notExc).symm.trans (hfy.symm ▸ z.2)
  exact ⟨⟨u_y.1, hy_coh⟩, hy_notExc, hfy⟩

/-- Every modification $f \colon Y \to Z$ between normal Noetherian integral schemes induces a
birational contraction $f.\mathrm{toRationalMap} \colon Y \dashrightarrow Z$. -/
theorem isBirationalContraction_toRationalMap_of_isModification {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
    (f : Y ⟶ Z) [IsModification f] :
    Scheme.RationalMap.IsBirationalContraction f.toRationalMap := fun z ↦ by
  obtain ⟨y₀, hy_notExc, hfy⟩ := exists_codimOne_preimage_notMem_exceptionalLocus f z
  have : IsIso (f.stalkMap y₀.1) := isIso_stalkMap_of_notMem_exceptionalLocus f hy_notExc
  refine ⟨y₀, ?_⟩
  rw [functionFieldRingEquiv_toRationalMap]
  exact valuationSubring_comap_of_isIso_stalkMap f y₀ z hfy

/-- On a separated source $Y$, the codimension-one map of a modification $f \colon Y \to Z$ lands
outside $\mathrm{Exc}(f)$ and satisfies $f(\mathrm{codimOneMap}(z)) = z$. -/
theorem codimOneMap_toRationalMap_of_isModification {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] [Y.IsSeparated]
    [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
    (f : Y ⟶ Z) [IsModification f] (z : CodimensionOnePoint Z) :
    (((isBirationalContraction_toRationalMap_of_isModification f).codimOneMap z :
        CodimensionOnePoint Y) : Y) ∉ f.exceptionalLocus ∧
      f ((isBirationalContraction_toRationalMap_of_isModification f).codimOneMap z : Y) =
        (z : Z) := by
  obtain ⟨y₀, hy_notExc, hfy⟩ := exists_codimOne_preimage_notMem_exceptionalLocus f z
  have : IsIso (f.stalkMap y₀.1) := isIso_stalkMap_of_notMem_exceptionalLocus f hy_notExc
  have hspec := (isBirationalContraction_toRationalMap_of_isModification f).codimOneMap_spec z
  rw [functionFieldRingEquiv_toRationalMap] at hspec
  have hspec₀ := valuationSubring_comap_of_isIso_stalkMap f y₀ z hfy
  have heq : (isBirationalContraction_toRationalMap_of_isModification f).codimOneMap z = y₀ := by
    refine CodimensionOnePoint.valuationSubring_injective ?_
    ext q
    have hq := congrArg (fun V : ValuationSubring Z.functionField ↦
      (IsBirational.functionFieldRingEquiv f).symm q ∈ V) (hspec.trans hspec₀.symm)
    simpa only [ValuationSubring.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.apply_symm_apply] using hq.to_iff
  rw [heq]
  exact ⟨hy_notExc, hfy⟩

private lemma ord_functionFieldMap_of_notMem_exceptionalLocus {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsNoetherian Y] [IsIntegral Z] [IsNoetherian Z]
    (f : Y ⟶ Z) [IsBirational f] (g : Z.functionField) {y : Y} (hy : y ∉ f.exceptionalLocus) :
    Y.ord (f.functionFieldMap g) y = Z.ord g (f y) := by
  let W : Z.Opens := f.maxIsoOpen
  let W' : Y.Opens := f ⁻¹ᵁ W
  have hfyW : f y ∈ W := not_not.mp ((f.mem_exceptionalLocus_iff).not.mp hy)
  have : Nonempty W := ⟨⟨f y, hfyW⟩⟩
  have : Nonempty W' := ⟨⟨y, hfyW⟩⟩
  have : IsDominant W.ι := ⟨W.ι.isOpenEmbedding.isOpen_range.dense ⟨f y, ⟨⟨f y, hfyW⟩, rfl⟩⟩⟩
  have : IsDominant W'.ι := ⟨W'.ι.isOpenEmbedding.isOpen_range.dense ⟨y, ⟨⟨y, hfyW⟩, rfl⟩⟩⟩
  let fW : W'.toScheme ⟶ W.toScheme := f ∣_ W
  have := f.isIso_morphismRestrict_maxIsoOpen
  let y' : W'.toScheme := ⟨y, hfyW⟩
  have hsq : fW ≫ W.ι = W'.ι ≫ f := morphismRestrict_ι f W
  have hpt : W.ι (fW y') = f y := by change (fW ≫ W.ι) y' = f y; rw [hsq]; rfl
  have hcongr : ∀ {f₁ f₂ : W'.toScheme ⟶ Z} [IsDominant f₁] [IsDominant f₂],
      f₁ = f₂ → f₁.functionFieldMap g = f₂.functionFieldMap g := by rintro _ _ _ _ rfl; rfl
  have h2 : W'.ι.functionFieldMap (f.functionFieldMap g) =
      fW.functionFieldMap (W.ι.functionFieldMap g) := by
    have ha : (W'.ι ≫ f).functionFieldMap g = W'.ι.functionFieldMap (f.functionFieldMap g) := by
      rw [Scheme.Hom.functionFieldMap_comp]; rfl
    have hb : (fW ≫ W.ι).functionFieldMap g = fW.functionFieldMap (W.ι.functionFieldMap g) := by
      rw [Scheme.Hom.functionFieldMap_comp]; rfl
    rw [← ha, ← hb]; exact hcongr hsq.symm
  have hy_eq : W'.ι y' = y := rfl
  rw [← hy_eq, ← Scheme.ord_functionFieldMap W'.ι (f.functionFieldMap g) y', h2,
    Scheme.ord_functionFieldMap fW (W.ι.functionFieldMap g) y',
    Scheme.ord_functionFieldMap W.ι g (fW y'), hpt, hy_eq]

private lemma pullback_cartier_apply_of_notMem_exceptionalLocus {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsNoetherian Y] [IsIntegral Z] [IsNoetherian Z]
    (f : Y ⟶ Z) [IsBirational f] (C : Scheme.CartierDivisor Z) {y : CodimensionOnePoint Y}
    (hy : (y : Y) ∉ f.exceptionalLocus) {z : CodimensionOnePoint Z} (hfy : f (y : Y) = (z : Z)) :
    (Scheme.CartierDivisor.pullback f C).toWeilDivisor y = C.toWeilDivisor z := by
  obtain ⟨g, hg⟩ := C.exists_isLocalEquationAt (f y.1)
  obtain ⟨U, hyU, hU⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp hg
  obtain ⟨V, hyV, hV⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp (hg.pullback f)
  have : Nonempty U := ⟨⟨f y.1, hyU⟩⟩
  have : Nonempty V := ⟨⟨y.1, hyV⟩⟩
  change WeilDivisor.coeff _ y = WeilDivisor.coeff _ z
  rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ y hyV _ hV,
    Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ z (hfy ▸ hyU) _ hU, ← hfy]
  exact ord_functionFieldMap_of_notMem_exceptionalLocus f (g : Z.functionField) hy

/-- Outside $f.\mathrm{exceptionalLocus}$ of a birational morphism $f \colon Y \to Z$, dominant
pullback of an $\mathbb{R}$-Cartier divisor $D$ evaluates to $D(z)$ whenever $f(y) = z$. -/
theorem pullbackRCartier_apply_of_notMem_exceptionalLocus {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsNoetherian Y] [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
    (f : Y ⟶ Z) [IsBirational f] {D : SchemeRealWeilDivisor Z}
    (hD : SchemeRealWeilDivisor.IsRCartier D) {y : CodimensionOnePoint Y}
    (hy : (y : Y) ∉ f.exceptionalLocus) {z : CodimensionOnePoint Z} (hfy : f (y : Y) = (z : Z)) :
    SchemeRealWeilDivisor.pullbackRCartier f D hD y = D z := by
  obtain ⟨C, hC⟩ := hD
  rw [SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq f ⟨C, hC⟩ hC, ← hC]
  clear hC
  induction C using TensorProduct.inductionOn with
  | tmul r C₀ =>
    rw [Scheme.RealCartierDivisor.pullback_tmul,
      Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul,
      Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, Finsupp.coe_smul, Finsupp.coe_smul,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, WeilDivisor.toRealWeilDivisor_apply,
      WeilDivisor.toRealWeilDivisor_apply,
      pullback_cartier_apply_of_notMem_exceptionalLocus f C₀ hy hfy]
  | add C₁ C₂ h₁ h₂ => simp only [map_add, Finsupp.coe_add, Pi.add_apply, h₁, h₂]

/-- Evaluating `pullbackRCartier f D hD` at the strict transform of $z \in Z^{(1)}$ along a
modification $f \colon Y \to Z$ recovers $D(z)$. -/
theorem pullbackRCartier_codimOneMap_of_isModification {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] [Y.IsSeparated]
    [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
    (f : Y ⟶ Z) [IsModification f] {D : SchemeRealWeilDivisor Z}
    (hD : SchemeRealWeilDivisor.IsRCartier D) (z : CodimensionOnePoint Z) :
    SchemeRealWeilDivisor.pullbackRCartier f D hD
        ((isBirationalContraction_toRationalMap_of_isModification f).codimOneMap z) = D z := by
  obtain ⟨hy, hfy⟩ := codimOneMap_toRationalMap_of_isModification f z
  exact pullbackRCartier_apply_of_notMem_exceptionalLocus f hD hy hfy

private lemma exists_fin_sum_tmul {Z : Scheme.{u}} [IsIntegral Z]
    (C : Scheme.RealCartierDivisor Z) :
    ∃ (n : ℕ) (r : Fin n → ℝ) (E : Fin n → Scheme.CartierDivisor Z),
      C = ∑ i, r i ⊗ₜ[ℤ] E i := by
  induction C using TensorProduct.inductionOn with
  | tmul a e => exact ⟨1, fun _ ↦ a, fun _ ↦ e, by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨n₁, r₁, E₁, rfl⟩ := h₁
    obtain ⟨n₂, r₂, E₂, rfl⟩ := h₂
    exact ⟨n₁ + n₂, Fin.addCases r₁ r₂, Fin.addCases E₁ E₂, by
      rw [Fin.sum_univ_add]; simp only [Fin.addCases_left, Fin.addCases_right]⟩

private lemma cartierDivisor_isEffective_toWeilDivisor_nonneg {Y : Scheme.{u}} [IsIntegral Y]
    [IsNoetherian Y] {C : Scheme.CartierDivisor Y} (hC : C.IsEffective) :
    0 ≤ C.toWeilDivisor := fun y ↦ by
  obtain ⟨g, hg, c, hc⟩ := Scheme.CartierDivisor.isEffective_iff_exists.mp hC y.1
  obtain ⟨U, hyU, hU⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp hg
  have : Nonempty U := ⟨⟨y.1, hyU⟩⟩
  change (0 : ℤ) ≤ WeilDivisor.coeff C.toWeilDivisor y
  rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord C y hyU g hU, ← hc]
  exact Scheme.ord_algebraMap_stalk_nonneg y.2 specializes_rfl c

private lemma rat_cone_implies_real_cone {n : ℕ} {ι : Type*} (S : Finset ι)
    (a : ι → Fin n → ℤ) (b : Fin n → ℤ)
    (hq : ∀ q : Fin n → ℚ, (∀ x ∈ S, 0 ≤ ∑ i, q i * (a x i : ℚ)) → 0 ≤ ∑ i, q i * (b i : ℚ))
    {r : Fin n → ℝ} (hr : ∀ x ∈ S, 0 ≤ ∑ i, r i * (a x i : ℝ)) :
    0 ≤ ∑ i, r i * (b i : ℝ) := by
  classical
  let W : Submodule ℚ ℝ := Submodule.span ℚ (Set.range r)
  have : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ (Set.finite_range r)
  let d := Module.finrank ℚ W
  let B : Module.Basis (Fin d) ℚ W := Module.finBasis ℚ W
  let c : Fin n → Fin d → ℚ := fun i l ↦ B.repr ⟨r i, Submodule.subset_span ⟨i, rfl⟩⟩ l
  let t₀ : Fin d → ℝ := fun l ↦ (B l : ℝ)
  have hr_eq : ∀ i, r i = ∑ l, (c i l : ℝ) * t₀ l := fun i ↦ by
    have h := congrArg Subtype.val (B.sum_repr ⟨r i, Submodule.subset_span ⟨i, rfl⟩⟩)
    rw [Submodule.coe_sum] at h
    simpa [Submodule.coe_smul, Rat.smul_def, c, t₀] using h.symm
  have hzero : ∀ x ∈ S, ∑ i, r i * (a x i : ℝ) = 0 → ∀ l, ∑ i, c i l * (a x i : ℚ) = 0 :=
    fun x _ hx0 l ↦ Fintype.linearIndependent_iff.mp B.linearIndependent
      (fun l' ↦ ∑ i, c i l' * (a x i : ℚ)) (Subtype.ext <| by
        simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero, Rat.smul_def]
        have h1 : ∑ l', (↑(∑ i, c i l' * (a x i : ℚ)) : ℝ) * (B l' : ℝ) =
            ∑ i, (∑ l', (c i l' : ℝ) * t₀ l') * (a x i : ℝ) := by
          simp_rw [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l' _ ↦ by simp [t₀]; ring
        rw [h1]; simpa only [← hr_eq] using hx0) l
  by_contra hneg; push Not at hneg
  let Spos := S.filter fun x ↦ 0 < ∑ i, r i * (a x i : ℝ)
  let fb : (Fin d → ℝ) → ℝ := fun t ↦ ∑ i, (∑ l, (c i l : ℝ) * t l) * (b i : ℝ)
  let fa : ι → (Fin d → ℝ) → ℝ := fun x t ↦ ∑ i, (∑ l, (c i l : ℝ) * t l) * (a x i : ℝ)
  let U : Set (Fin d → ℝ) := { t | fb t < 0 } ∩ ⋂ x ∈ Spos, { t | 0 < fa x t }
  have hU_open : IsOpen U := (isOpen_lt (by fun_prop) continuous_const).inter
    (Spos.finite_toSet.isOpen_biInter fun x _ ↦ isOpen_lt continuous_const (by fun_prop))
  have ht₀U : t₀ ∈ U := ⟨by change fb t₀ < 0; simpa [fb, ← hr_eq] using hneg, by
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact fun x hx ↦ by simpa [fa, ← hr_eq] using (Finset.mem_filter.mp hx).2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open t₀ ht₀U
  have hq_ex : ∀ l : Fin d, ∃ q : ℚ, |(q : ℝ) - t₀ l| < ε := fun l ↦ by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (sub_lt_self (t₀ l) hε)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose qt hqt_dist using hq_ex
  have hqtU : (fun l ↦ (qt l : ℝ)) ∈ U := hball (Metric.mem_ball.mpr <|
    (dist_pi_lt_iff hε).mpr fun l ↦ by rw [Real.dist_eq]; exact hqt_dist l)
  let q : Fin n → ℚ := fun i ↦ ∑ l, c i l * qt l
  have hq_nonneg : ∀ x ∈ S, 0 ≤ ∑ i, q i * (a x i : ℚ) := fun x hx ↦ by
    rcases (hr x hx).eq_or_lt with hx0 | hxpos
    · suffices ∑ i, q i * (a x i : ℚ) = 0 from this.ge
      rw [show ∑ i, (∑ l, c i l * qt l) * (a x i : ℚ) = ∑ l, (∑ i, c i l * (a x i : ℚ)) * qt l by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [hzero x hx hx0.symm l, zero_mul]
    · have hgt : 0 < fa x (fun l ↦ (qt l : ℝ)) :=
        Set.mem_iInter₂.mp hqtU.2 x (Finset.mem_filter.mpr ⟨hx, hxpos⟩)
      exact_mod_cast ((show ((∑ i, q i * (a x i : ℚ) : ℚ) : ℝ) = fa x (fun l ↦ (qt l : ℝ)) by
        simp [q, fa]) ▸ hgt).le
  have hqb : (0 : ℝ) ≤ fb (fun l ↦ (qt l : ℝ)) := by
    rw [show fb (fun l ↦ (qt l : ℝ)) = ((∑ i, q i * (b i : ℚ) : ℚ) : ℝ) by simp [q, fb]]
    exact_mod_cast hq q hq_nonneg
  linarith [show fb (fun l ↦ (qt l : ℝ)) < 0 from hqtU.1]

/-- Dominant pullback of an effective $\mathbb{R}$-Cartier divisor on a normal Noetherian integral
scheme is effective. -/
theorem pullbackRCartier_nonneg {Y Z : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z] (f : Y ⟶ Z) [IsDominant f]
    {D : SchemeRealWeilDivisor Z} (hD : SchemeRealWeilDivisor.IsRCartier D) (hD0 : 0 ≤ D) :
    0 ≤ SchemeRealWeilDivisor.pullbackRCartier f D hD := by
  classical
  obtain ⟨C, hC⟩ := hD
  obtain ⟨n, r, E, rfl⟩ := exists_fin_sum_tmul C
  rw [SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq f ⟨_, hC⟩ hC]
  intro y
  let S : Finset (CodimensionOnePoint Z) :=
    Finset.univ.biUnion fun i ↦ (E i).toWeilDivisor.support
  let a : CodimensionOnePoint Z → Fin n → ℤ := fun z i ↦ (E i).toWeilDivisor z
  let b : Fin n → ℤ := fun i ↦ (Scheme.CartierDivisor.pullback f (E i)).toWeilDivisor y
  have hD_eval : ∀ z, D z = ∑ i, r i * (a z i : ℝ) := fun z ↦ by
    rw [← hC, map_sum, Finset.sum_apply']
    simp [Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul,
      WeilDivisor.toRealWeilDivisor_apply, a]
  rw [map_sum, map_sum, Finset.sum_apply']
  simp only [Scheme.RealCartierDivisor.pullback_tmul,
    Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, WeilDivisor.toRealWeilDivisor_apply]
  refine rat_cone_implies_real_cone S a b (fun q hqS ↦ ?_) (fun z _ ↦ hD_eval z ▸ hD0 z)
  let N : ℕ := ∏ i : Fin n, (q i).den
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ (q i).pos)
  let zc : Fin n → ℤ := fun i ↦ (q i).num * (N / (q i).den : ℕ)
  have hsum_eq : ∀ v : Fin n → ℤ, (N : ℚ) * ∑ i, q i * (v i : ℚ) = ((∑ i, zc i * v i : ℤ) : ℚ) :=
    fun v ↦ by
      push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdiv : ((N / (q i).den : ℕ) : ℚ) = (N : ℚ) / ((q i).den : ℚ) := by
        rw [eq_div_iff (Nat.cast_ne_zero.mpr (q i).den_nz)]
        exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      have hz : (zc i : ℚ) = (N : ℚ) * q i := by
        simp only [zc, Int.cast_mul, Int.cast_natCast, hdiv]
        rw [mul_div_assoc', mul_comm ((q i).num : ℚ), mul_div_assoc, Rat.num_div_den]
      rw [hz]; ring
  let C_int : Scheme.CartierDivisor Z := ∑ i, zc i • E i
  have hC_int_nonneg : 0 ≤ C_int.toWeilDivisor := fun z ↦ by
    have hval : C_int.toWeilDivisor z = ∑ i, zc i * a z i := by
      rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_sum, Finset.sum_apply']
      simp [map_zsmul, Scheme.CartierDivisor.toWeilDivisorHom_apply, a]
    rw [hval]; suffices (0 : ℚ) ≤ ((∑ i, zc i * a z i : ℤ) : ℚ) by exact_mod_cast this
    rw [← hsum_eq (a z)]; refine mul_nonneg hN_pos.le ?_
    by_cases hzS : z ∈ S
    · exact hqS z hzS
    · exact le_of_eq <| (Finset.sum_eq_zero fun i _ ↦ by
        have h0 : a z i = 0 := Finsupp.notMem_support_iff.mp fun hm ↦
          hzS (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hm⟩)
        simp [h0]).symm
  have hpb_eff : (Scheme.CartierDivisor.pullback f C_int).IsEffective :=
    (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme C_int).mpr
      hC_int_nonneg |>.pullback f
  have hpb_nonneg : (0 : ℤ) ≤ ∑ i, zc i * b i := by
    have hval : (Scheme.CartierDivisor.pullback f C_int).toWeilDivisor y = ∑ i, zc i * b i := by
      rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_sum, map_sum, Finset.sum_apply']
      simp [map_zsmul, Scheme.CartierDivisor.toWeilDivisorHom_apply, b]
    exact hval ▸ cartierDivisor_isEffective_toWeilDivisor_nonneg hpb_eff y
  exact nonneg_of_mul_nonneg_right (by rw [hsum_eq b]; exact_mod_cast hpb_nonneg) hN_pos

/-- Along a modification $f \colon Y \to Z$ onto a normal Noetherian integral scheme $Z$,
dominant $\mathbb{R}$-Cartier pullback reflects and preserves divisor inequalities. -/
theorem pullbackRCartier_le_iff_of_isModification {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsNoetherian Y] [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
    (f : Y ⟶ Z) [IsModification f] {D₁ D₂ : SchemeRealWeilDivisor Z}
    (h₁ : SchemeRealWeilDivisor.IsRCartier D₁) (h₂ : SchemeRealWeilDivisor.IsRCartier D₂) :
    SchemeRealWeilDivisor.pullbackRCartier f D₁ h₁ ≤
      SchemeRealWeilDivisor.pullbackRCartier f D₂ h₂ ↔ D₁ ≤ D₂ := by
  refine ⟨fun hle z ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨y, hy_notExc, hfy⟩ := exists_codimOne_preimage_notMem_exceptionalLocus f z
    rw [← pullbackRCartier_apply_of_notMem_exceptionalLocus f h₁ hy_notExc (y := y) hfy,
      ← pullbackRCartier_apply_of_notMem_exceptionalLocus f h₂ hy_notExc (y := y) hfy]
    exact hle y
  · have hsub : 0 ≤ D₂ - D₁ := sub_nonneg.mpr hle
    have hpb := pullbackRCartier_nonneg f (h₂.add h₁.neg) (by simpa [sub_eq_add_neg] using hsub)
    have hneg : SchemeRealWeilDivisor.pullbackRCartier f (-D₁) h₁.neg =
        -SchemeRealWeilDivisor.pullbackRCartier f D₁ h₁ := by
      simpa using SchemeRealWeilDivisor.pullbackRCartier_smul f (-1 : ℝ) h₁
    rw [SchemeRealWeilDivisor.pullbackRCartier_add f h₂ h₁.neg, hneg, ← sub_eq_add_neg] at hpb
    exact sub_nonneg.mp hpb

end CodimensionOneMaxIsoOpen

/-! ### Part 2: Birational Contraction Composition and Pushforward of Bigness -/

section ContractionCompositionAndBigPushforward

private lemma functionFieldRingEquiv_rationalMap_comp {X Y Z : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    (φ : X ⤏ Y) [φ.IsBirational] (ψ : Y ⤏ Z) [ψ.IsBirational] :
    Scheme.RationalMap.functionFieldRingEquiv (φ.comp ψ) =
      (Scheme.RationalMap.functionFieldRingEquiv ψ).trans
        (Scheme.RationalMap.functionFieldRingEquiv φ) := by
  let e₁ := φ.partialIso
  let e₂ := ψ.partialIso
  have hd : Dense ((e₁.target ⊓ e₂.source : Y.Opens) : Set Y) :=
    e₁.dense_target.inter_of_isOpen_right e₂.dense_source e₂.source.2
  let e₁' := e₁.restrictTarget (e₁.target ⊓ e₂.source) hd inf_le_left
  let e₂' := e₂.restrictSource (e₁.target ⊓ e₂.source) hd inf_le_right
  have he : e₁'.target = e₂'.source :=
    (e₁.restrictTarget_target _ hd inf_le_left).trans
      (e₂.restrictSource_source _ hd inf_le_right).symm
  have he₁' : e₁'.toRationalMap = φ :=
    (e₁.toRationalMap_restrictTarget _ hd inf_le_left).trans φ.toRationalMap_partialIso
  have he₂' : e₂'.toRationalMap = ψ :=
    (e₂.toRationalMap_restrictSource _ hd inf_le_right).trans ψ.toRationalMap_partialIso
  have hcomp : (e₁'.trans' e₂' he).toRationalMap = φ.comp ψ := by
    change (e₁.trans e₂).toRationalMap = φ.comp ψ
    rw [Scheme.PartialIso.toRationalMap_trans]
    exact Scheme.RationalMap.comp_congr φ.toRationalMap_partialIso ψ.toRationalMap_partialIso
  have : Nonempty e₁'.source := e₁'.dense_source.nonempty.to_subtype
  have : Nonempty e₁'.target := e₁'.dense_target.nonempty.to_subtype
  have : Nonempty e₂'.source := e₂'.dense_source.nonempty.to_subtype
  have : Nonempty e₂'.target := e₂'.dense_target.nonempty.to_subtype
  rw [functionFieldRingEquiv_of_toRationalMap_eq hcomp,
    functionFieldRingEquiv_of_toRationalMap_eq he₁',
    functionFieldRingEquiv_of_toRationalMap_eq he₂']
  ext a
  change (IsBirational.functionFieldRingEquiv e₁'.source.ι).symm
    ((e₁'.iso ≪≫ Y.isoOfEq he ≪≫ e₂'.iso).hom.functionFieldMap (e₂'.target.ι.functionFieldMap a)) =
    (IsBirational.functionFieldRingEquiv e₁'.source.ι).symm
      (e₁'.iso.hom.functionFieldMap (e₁'.target.ι.functionFieldMap
        ((IsBirational.functionFieldRingEquiv e₂'.source.ι).symm
          (e₂'.iso.hom.functionFieldMap (e₂'.target.ι.functionFieldMap a)))))
  congr 1
  have hiso_ι : (Y.isoOfEq he).hom ≫ e₂'.source.ι = e₁'.target.ι := Y.isoOfEq_hom_ι he
  have hff : ∀ {g₁ g₂ : e₁'.target.toScheme ⟶ Y} [IsDominant g₁] [IsDominant g₂]
      (b : Y.functionField), g₁ = g₂ → g₁.functionFieldMap b = g₂.functionFieldMap b := by
    rintro _ _ _ _ _ rfl; rfl
  have hmid : (Y.isoOfEq he).hom.functionFieldMap
      (e₂'.iso.hom.functionFieldMap (e₂'.target.ι.functionFieldMap a)) =
      e₁'.target.ι.functionFieldMap ((IsBirational.functionFieldRingEquiv e₂'.source.ι).symm
        (e₂'.iso.hom.functionFieldMap (e₂'.target.ι.functionFieldMap a))) := by
    rw [← hff _ hiso_ι, Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply,
      IsBirational.functionFieldMap_functionFieldRingEquiv_symm_apply e₂'.source.ι]
  change (e₁'.iso.hom ≫ (Y.isoOfEq he).hom ≫ e₂'.iso.hom).functionFieldMap
      (e₂'.target.ι.functionFieldMap a) = _
  rw [Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply,
    CommRingCat.comp_apply, hmid]

/-- Birational contractions are closed under composition of rational maps. -/
theorem isBirationalContraction_comp {X Y Z : Scheme.{u}}
    [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
    [IsIntegral Y] [IsNormalScheme Y] [IsLocallyNoetherian Y]
    [IsIntegral Z] [IsNormalScheme Z] [IsLocallyNoetherian Z]
    {φ : X ⤏ Y} [φ.IsBirational] (hφ : Scheme.RationalMap.IsBirationalContraction φ)
    {ψ : Y ⤏ Z} [ψ.IsBirational] (hψ : Scheme.RationalMap.IsBirationalContraction ψ) :
    Scheme.RationalMap.IsBirationalContraction (φ.comp ψ) := fun z ↦ by
  refine ⟨hφ.codimOneMap (hψ.codimOneMap z), ?_⟩
  rw [functionFieldRingEquiv_rationalMap_comp]
  ext q
  change (Scheme.RationalMap.functionFieldRingEquiv φ)
    ((Scheme.RationalMap.functionFieldRingEquiv ψ) q) ∈
      (hφ.codimOneMap (hψ.codimOneMap z)).valuationSubring ↔ q ∈ z.valuationSubring
  have h1 := congrArg (fun V : ValuationSubring Y.functionField ↦
    (Scheme.RationalMap.functionFieldRingEquiv ψ) q ∈ V) (hφ.codimOneMap_spec (hψ.codimOneMap z))
  have h2 := congrArg (fun V : ValuationSubring Z.functionField ↦ q ∈ V) (hψ.codimOneMap_spec z)
  exact h1.to_iff.trans h2.to_iff

/-- Functoriality of `codimOneMap` along a composite birational contraction. -/
theorem codimOneMap_comp {X Y Z : Scheme.{u}}
    [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X] [X.IsSeparated]
    [IsIntegral Y] [IsNormalScheme Y] [IsLocallyNoetherian Y]
    [IsIntegral Z] [IsNormalScheme Z] [IsLocallyNoetherian Z]
    {φ : X ⤏ Y} [φ.IsBirational] (hφ : Scheme.RationalMap.IsBirationalContraction φ)
    {ψ : Y ⤏ Z} [ψ.IsBirational] (hψ : Scheme.RationalMap.IsBirationalContraction ψ)
    (z : CodimensionOnePoint Z) :
    (isBirationalContraction_comp hφ hψ).codimOneMap z =
      hφ.codimOneMap (hψ.codimOneMap z) := by
  refine CodimensionOnePoint.valuationSubring_injective ?_
  have hspec := (isBirationalContraction_comp hφ hψ).codimOneMap_spec z
  rw [functionFieldRingEquiv_rationalMap_comp] at hspec
  ext q
  let e := (Scheme.RationalMap.functionFieldRingEquiv ψ).trans
    (Scheme.RationalMap.functionFieldRingEquiv φ)
  have h1 := congrArg (fun V : ValuationSubring Z.functionField ↦ e.symm q ∈ V) hspec
  have h2 := congrArg (fun V : ValuationSubring Y.functionField ↦
    (Scheme.RationalMap.functionFieldRingEquiv φ).symm q ∈ V)
    (hφ.codimOneMap_spec (hψ.codimOneMap z))
  have h3 := congrArg (fun V : ValuationSubring Z.functionField ↦ e.symm q ∈ V)
    (hψ.codimOneMap_spec z)
  have hlhs : q ∈ ((isBirationalContraction_comp hφ hψ).codimOneMap z).valuationSubring ↔
      e.symm q ∈ z.valuationSubring := by
    simpa [ValuationSubring.mem_comap, e] using h1.to_iff
  have h2' : q ∈ (hφ.codimOneMap (hψ.codimOneMap z)).valuationSubring ↔
      (Scheme.RationalMap.functionFieldRingEquiv φ).symm q ∈
        (hψ.codimOneMap z).valuationSubring := by
    simpa [ValuationSubring.mem_comap] using h2.to_iff
  have hrhs : q ∈ (hφ.codimOneMap (hψ.codimOneMap z)).valuationSubring ↔
      e.symm q ∈ z.valuationSubring :=
    h2'.trans (by simpa [ValuationSubring.mem_comap, e] using h3.to_iff)
  exact hlhs.trans hrhs.symm

/-- Functoriality of `birationalPushforward` along composite birational contractions. -/
theorem birationalPushforward_comp {X Y Z : Scheme.{u}}
    [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X] [X.IsSeparated]
    [IsIntegral Y] [IsNormalScheme Y] [IsLocallyNoetherian Y] [Y.IsSeparated]
    [IsIntegral Z] [IsNormalScheme Z] [IsLocallyNoetherian Z] [Z.IsSeparated]
    {φ : X ⤏ Y} [φ.IsBirational] (hφ : Scheme.RationalMap.IsBirationalContraction φ)
    {ψ : Y ⤏ Z} [ψ.IsBirational] (hψ : Scheme.RationalMap.IsBirationalContraction ψ)
    (D : SchemeRealWeilDivisor X) :
    SchemeRealWeilDivisor.birationalPushforward (φ.comp ψ)
        (isBirationalContraction_comp hφ hψ) D =
      SchemeRealWeilDivisor.birationalPushforward ψ hψ
        (SchemeRealWeilDivisor.birationalPushforward φ hφ D) := by
  ext z
  simp only [SchemeRealWeilDivisor.birationalPushforward_apply]
  rw [codimOneMap_comp]

private lemma ord_eq_of_valuationSubring_comap_ringEquiv {X Y : Scheme.{u}}
    [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
    [IsIntegral Y] [IsNormalScheme Y] [IsLocallyNoetherian Y]
    (e : Y.functionField ≃+* X.functionField)
    (x : CodimensionOnePoint X) (y : CodimensionOnePoint Y)
    (hval : x.valuationSubring.comap e.toRingHom = y.valuationSubring)
    (a : X.functionField) :
    X.ord a x.1 = Y.ord (e.symm a) y.1 := by
  rw [Scheme.ord_eq_ordHom_of_coheight_eq_one x.2, Scheme.ord_eq_ordHom_of_coheight_eq_one y.2]
  congr 2
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x.1) := krullDimLE_of_coheight_le x.2.le
  have : Ring.KrullDimLE 1 (Y.presheaf.stalk y.1) := krullDimLE_of_coheight_le y.2.le
  have : IsDiscreteValuationRing (X.presheaf.stalk x.1) :=
    CodimensionOnePoint.isDiscreteValuationRing_stalk_of_isNormalScheme x
  have : IsDiscreteValuationRing (Y.presheaf.stalk y.1) :=
    CodimensionOnePoint.isDiscreteValuationRing_stalk_of_isNormalScheme y
  have hmem : ∀ z : X.functionField,
      z ∈ x.valuationSubring ↔ e.symm z ∈ y.valuationSubring := fun z ↦ by
    have hz := congrArg (fun V : ValuationSubring Y.functionField ↦ e.symm z ∈ V) hval
    simpa [ValuationSubring.mem_comap] using hz.to_iff
  let eSub : ValuationRing.valuationSubring (X.presheaf.stalk x.1) X.functionField ≃+*
      ValuationRing.valuationSubring (Y.presheaf.stalk y.1) Y.functionField :=
    { toFun v := ⟨e.symm v.1, (hmem v.1).mp v.2⟩
      invFun w := ⟨e w.1, (hmem (e w.1)).mpr (by
        rw [e.symm_apply_apply]; exact w.2)⟩
      left_inv v := Subtype.ext (e.apply_symm_apply v.1)
      right_inv w := Subtype.ext (e.symm_apply_apply w.1)
      map_mul' u v := Subtype.ext (e.symm.map_mul u.1 v.1)
      map_add' u v := Subtype.ext (e.symm.map_add u.1 v.1) }
  let σ : X.presheaf.stalk x.1 ≃+* Y.presheaf.stalk y.1 :=
    ((ValuationRing.equivValuationSubring (X.presheaf.stalk x.1) X.functionField).trans
      eSub).trans
      (ValuationRing.equivValuationSubring (Y.presheaf.stalk y.1) Y.functionField).symm
  have hcompat : ∀ s : X.presheaf.stalk x.1,
      e.symm (algebraMap (X.presheaf.stalk x.1) X.functionField s) =
        algebraMap (Y.presheaf.stalk y.1) Y.functionField (σ s) := fun s ↦ by
    change e.symm (algebraMap (X.presheaf.stalk x.1) X.functionField s) =
      algebraMap (Y.presheaf.stalk y.1) Y.functionField
        ((ValuationRing.equivValuationSubring (Y.presheaf.stalk y.1) Y.functionField).symm
          (eSub (ValuationRing.equivValuationSubring (X.presheaf.stalk x.1) X.functionField s)))
    rw [ValuationRing.algebraMap_equivValuationSubring_symm_apply]
    rfl
  exact (TauCeti.Ring.ordFrac_map_of_ringEquiv σ e.symm.toRingHom hcompat a).symm

/-- `birationalPushforward` preserves $\mathbb{R}$-linear equivalence of $\mathbb{R}$-Weil
divisors. -/
theorem birationalPushforward_isRLinearEquiv {X Y : Scheme.{u}}
    [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] [Y.IsSeparated]
    {φ : X ⤏ Y} [φ.IsBirational] (hφ : Scheme.RationalMap.IsBirationalContraction φ)
    {D₁ D₂ : SchemeRealWeilDivisor X} (h : SchemeRealWeilDivisor.IsRLinearEquiv D₁ D₂) :
    SchemeRealWeilDivisor.IsRLinearEquiv
      (SchemeRealWeilDivisor.birationalPushforward φ hφ D₁)
      (SchemeRealWeilDivisor.birationalPushforward φ hφ D₂) := by
  rw [SchemeRealWeilDivisor.isRLinearEquiv_iff, ← map_sub]
  refine Submodule.span_induction
    (p := fun z _ ↦ SchemeRealWeilDivisor.birationalPushforward φ hφ z ∈
      SchemeRealWeilDivisor.principalSpan)
    ?_ (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun r _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hx) h
  rintro _ ⟨g, rfl⟩
  let u : X.functionFieldˣ := Additive.toMul g
  let u_Y : Y.functionFieldˣ :=
    Units.map (Scheme.RationalMap.functionFieldRingEquiv φ).symm.toRingHom.toMonoidHom u
  refine Submodule.subset_span ⟨Additive.ofMul u_Y, ?_⟩
  ext y
  rw [SchemeRealWeilDivisor.birationalPushforward_apply, WeilDivisor.toRealWeilDivisor_apply,
    WeilDivisor.toRealWeilDivisor_apply]
  congr 1
  change WeilDivisor.coeff ((WeilDivisor.OrderSystem.ofScheme Y).principalDivisor _) y =
    WeilDivisor.coeff ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) (hφ.codimOneMap y)
  rw [WeilDivisor.OrderSystem.coeff_principalDivisor,
    WeilDivisor.OrderSystem.coeff_principalDivisor,
    WeilDivisor.OrderSystem.ofScheme_ord, WeilDivisor.OrderSystem.ofScheme_ord,
    SchemeWeilDivisor.orderAt_apply, SchemeWeilDivisor.orderAt_apply]
  exact (ord_eq_of_valuationSubring_comap_ringEquiv
    (Scheme.RationalMap.functionFieldRingEquiv φ) (hφ.codimOneMap y) y
    (hφ.codimOneMap_spec y) (u : X.functionField)).symm

private lemma coeff_toWeilDivisor_eq_zero_of_mem_trivialOpen {X : Scheme.{u}}
    [IsIntegral X] [IsNoetherian X] (E : Scheme.CartierDivisor X) {x : CodimensionOnePoint X}
    (hx : (x : X) ∈ E.trivialOpen) : E.toWeilDivisor x = 0 := by
  have : Nonempty E.trivialOpen := ⟨⟨x.1, hx⟩⟩
  have h0 : Scheme.rationalUnitClass X E.trivialOpen (Additive.ofMul 1) = E |_ E.trivialOpen := by
    rw [ofMul_one, map_zero, E.restrict_trivialOpen]
  change WeilDivisor.coeff E.toWeilDivisor x = 0
  rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord E x hx 1 h0, Units.val_one, Scheme.ord_one]
  rfl

private lemma one_le_coeff_toWeilDivisor_of_notMem_trivialOpen {X : Scheme.{u}}
    [IsIntegral X] [IsNormalScheme X] [IsNoetherian X] {E : Scheme.CartierDivisor X}
    (hE : E.IsEffective) {x : CodimensionOnePoint X} (hx : (x : X) ∉ E.trivialOpen) :
    1 ≤ E.toWeilDivisor x := by
  have hnonneg : 0 ≤ E.toWeilDivisor x :=
    (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme E).mp hE x
  suffices E.toWeilDivisor x ≠ 0 by omega
  intro h0
  apply hx
  obtain ⟨f, hf⟩ := E.exists_isLocalEquationAt x.1
  obtain ⟨V, hxV, hV⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp hf
  have : Nonempty V := ⟨⟨x.1, hxV⟩⟩
  have hord : X.ord (f : X.functionField) x.1 = 0 := by
    rw [← Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord E x hxV f hV]; exact h0
  have : IsDiscreteValuationRing (X.presheaf.stalk x.1) :=
    CodimensionOnePoint.isDiscreteValuationRing_stalk_of_isNormalScheme x
  obtain ⟨a, ha⟩ := Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg (x := x.1) hord.ge
  obtain ⟨b, hb⟩ := Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg (x := x.1)
    (f := ((f⁻¹ : X.functionFieldˣ) : X.functionField)) (by
      rw [Units.val_inv_eq_inv_val, Scheme.ord_inv, hord, neg_zero])
  have hab : a * b = 1 := IsFractionRing.injective (X.presheaf.stalk x.1) X.functionField
    (by rw [map_mul, ha, hb, map_one, Units.mul_inv])
  obtain ⟨W₁, hxW₁, s₁, hs₁⟩ := X.presheaf.exists_germ_eq (x := x.1) a
  obtain ⟨W₂, hxW₂, s₂, hs₂⟩ := X.presheaf.exists_germ_eq (x := x.1) b
  let W : X.Opens := V ⊓ (W₁ ⊓ W₂)
  have hxW : x.1 ∈ W := ⟨hxV, hxW₁, hxW₂⟩
  have : Nonempty W := ⟨⟨x.1, hxW⟩⟩
  let r₁ : Γ(X, W) := X.presheaf.map (homOfLE (inf_le_right.trans inf_le_left)).op s₁
  let r₂ : Γ(X, W) := X.presheaf.map (homOfLE (inf_le_right.trans inf_le_right)).op s₂
  have hr₁ : X.germToFunctionField W r₁ = (f : X.functionField) := by
    rw [← X.algebraMap_germ_eq_germToFunctionField hxW r₁, TopCat.Presheaf.germ_res_apply, hs₁, ha]
  have hr₂ : X.germToFunctionField W r₂ = ((f⁻¹ : X.functionFieldˣ) : X.functionField) := by
    rw [← X.algebraMap_germ_eq_germToFunctionField hxW r₂, TopCat.Presheaf.germ_res_apply, hs₂, hb]
  have hr12 : r₁ * r₂ = 1 := X.germToFunctionField_injective W
    (by rw [map_mul, hr₁, hr₂, map_one, Units.mul_inv])
  let u : Γ(X, W)ˣ := Units.mkOfMulEqOne r₁ r₂ hr12
  have huf : Units.map (X.germToFunctionField W).hom u = f := Units.ext hr₁
  have hEW : E |_ W = 0 := by
    rw [← Scheme.CartierDivisor.rationalUnitClass_eq_of_le (W := W) inf_le_left hV, ← huf,
      Scheme.rationalUnitClass_germToFunctionField_eq_zero]
  exact Scheme.CartierDivisor.le_trivialOpen_iff.mpr hEW hxW

private lemma exists_isAmple_cartierDivisor_of_isProjectiveOver (k : Type u) [Field k]
    (Y : Scheme.{u}) [Y.Over (Spec (.of k))] [IsIntegral Y] [Y.IsProjectiveOver k] :
    ∃ H : Scheme.CartierDivisor Y, H.toLineBundleClass.IsAmple := by
  obtain ⟨M, _, _, _, i, hi, _⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := k) (X := Y)
  have htw : (LineBundleClass.mk
      ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M) (1 : ℤ),
        inferInstance⟩).IsAmple :=
    TauCeti.SymmetricAlgebra.isAmple_twistingSheaf (R := k) (M := M) Nat.one_pos
  have hpb := htw.pullback_of_isClosedImmersion i
  obtain ⟨H, hH⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective (X := Y)
    (LineBundleClass.pullback i _)
  exact ⟨H, hH.symm ▸ hpb⟩

private lemma toLineBundleClass_nsmul {X : Scheme.{u}} [IsIntegral X]
    (m : ℕ) (C : Scheme.CartierDivisor X) :
    (m • C).toLineBundleClass = C.toLineBundleClass ^ m := by
  induction m with
  | zero => rw [zero_smul, pow_zero, Scheme.CartierDivisor.toLineBundleClass_zero]
  | succ k ih => rw [succ_nsmul, pow_succ, Scheme.CartierDivisor.toLineBundleClass_add, ih]

private lemma exists_isEffective_divOfSection_trivialOpen_le {X : Scheme.{u}}
    [IsIntegral X] [IsNoetherian X] {C : Scheme.CartierDivisor X}
    (hC : C.toLineBundleClass.IsAmple) {U : X.Opens} (hU : Dense (U : Set X)) :
    ∃ (m : ℕ) (_ : 0 < m) (C' : Scheme.CartierDivisor X),
      C'.IsEffective ∧ C'.toLineBundleClass.IsAmple ∧ C'.trivialOpen ≤ U ∧
        (C'.trivialOpen : Set X).Nonempty ∧
        SchemeRealWeilDivisor.IsRLinearEquiv
          (WeilDivisor.toRealWeilDivisor C'.toWeilDivisor)
          ((m : ℝ) • WeilDivisor.toRealWeilDivisor C.toWeilDivisor) := by
  obtain ⟨x₀, hx₀U⟩ := hU.nonempty
  obtain ⟨m, hm, L, hL, s, hxs, hle, _⟩ := hC.exists_mem_nonvanishingLocus_le hx₀U
  have hmC : (m • C).toLineBundleClass = LineBundleClass.mk L :=
    (toLineBundleClass_nsmul m C).trans hL.symm
  obtain ⟨e⟩ := Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff.mp hmC
  let t : Γ((m • C).sheaf, ⊤) := e.inv.app ⊤ s
  have hnv : (m • C).sheaf.nonvanishingLocus t = L.obj.nonvanishingLocus s :=
    Scheme.Modules.nonvanishingLocus_hom_app e.symm s
  have ht : t ≠ 0 := fun h0 ↦ by
    have : x₀ ∈ (⊥ : X.Opens) := by
      rwa [← Scheme.Modules.nonvanishingLocus_zero (M := (m • C).sheaf) ⊤, ← h0, hnv]
    exact this
  let C' : Scheme.CartierDivisor X := (m • C).divOfSection ht
  refine ⟨m, hm, C', (m • C).isEffective_divOfSection ht, ?_, ?_, ?_, ?_⟩
  · rw [(m • C).toLineBundleClass_divOfSection ht, toLineBundleClass_nsmul]
    exact hC.pow hm
  · rw [(m • C).trivialOpen_divOfSection ht, hnv]
    exact hle
  · refine ⟨x₀, ?_⟩
    change x₀ ∈ C'.trivialOpen
    rwa [(m • C).trivialOpen_divOfSection ht, hnv]
  · rw [SchemeRealWeilDivisor.isRLinearEquiv_iff]
    have hdiv : C'.toWeilDivisor = m • C.toWeilDivisor +
        (WeilDivisor.OrderSystem.ofScheme X).principalDivisor
          (Additive.ofMul ((m • C).sectionRationalUnit ht)) := by
      dsimp only [C']
      rw [Scheme.CartierDivisor.divOfSection_def, ← Scheme.CartierDivisor.toWeilDivisorHom_apply,
        map_add, map_nsmul, Scheme.CartierDivisor.toWeilDivisorHom_apply,
        Scheme.CartierDivisor.toWeilDivisorHom_apply,
        ← toMul_ofMul ((m • C).sectionRationalUnit ht),
        Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor]
      rfl
    have hsub : WeilDivisor.toRealWeilDivisor C'.toWeilDivisor -
        (m : ℝ) • WeilDivisor.toRealWeilDivisor C.toWeilDivisor =
        WeilDivisor.toRealWeilDivisor ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor
          (Additive.ofMul ((m • C).sectionRationalUnit ht))) := by
      rw [hdiv, map_add, map_nsmul, Nat.cast_smul_eq_nsmul, add_sub_cancel_left]
    rw [hsub]
    exact Submodule.subset_span ⟨_, rfl⟩

private lemma dense_of_isOpen_nonempty {Z : Scheme.{u}} [IrreducibleSpace Z] {U : Z.Opens}
    (hne : (U : Set Z).Nonempty) : Dense (U : Set Z) := fun z ↦
  mem_closure_iff.mpr fun V hVo hzV ↦ by
    obtain ⟨w, hw⟩ := hne
    obtain ⟨p, -, hpV, hpU⟩ := PreirreducibleSpace.isPreirreducible_univ (X := Z) V U hVo U.2
      ⟨z, trivial, hzV⟩ ⟨w, trivial, hw⟩
    exact ⟨p, hpV, hpU⟩

private lemma valuationSubring_partialIso_image {X Y : Scheme.{u}}
    [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
    [IsIntegral Y] [IsNormalScheme Y] [IsLocallyNoetherian Y]
    (φ : X ⤏ Y) [φ.IsBirational] (x : CodimensionOnePoint X)
    (hx : x.1 ∈ φ.partialIso.source) :
    CodimensionOnePoint.valuationSubring (X := Y)
        ⟨φ.partialIso.target.ι (φ.partialIso.iso.hom ⟨x.1, hx⟩),
          (coheight_eq_of_isOpenImmersion φ.partialIso.target.ι).trans
            ((coheight_eq_of_isOpenImmersion φ.partialIso.iso.hom).trans
              ((coheight_eq_of_isOpenImmersion φ.partialIso.source.ι).symm.trans x.2))⟩ =
      x.valuationSubring.comap (Scheme.RationalMap.functionFieldRingEquiv φ).toRingHom := by
  let e := φ.partialIso
  have : Nonempty e.source := ⟨⟨x.1, hx⟩⟩
  let p_src : e.source.toScheme := ⟨x.1, hx⟩
  let q : e.target.toScheme := e.iso.hom p_src
  have : Nonempty e.target := ⟨q⟩
  have : IsIntegral e.source.toScheme := isIntegral_of_isOpenImmersion e.source.ι
  have hp_coh : Order.coheight p_src = 1 :=
    (coheight_eq_of_isOpenImmersion e.source.ι).symm.trans x.2
  let pPt : CodimensionOnePoint e.source.toScheme := ⟨p_src, hp_coh⟩
  have hy' : Order.coheight (e.target.ι q) = 1 :=
    (coheight_eq_of_isOpenImmersion e.target.ι).trans
      ((coheight_eq_of_isOpenImmersion e.iso.hom).trans hp_coh)
  let y' : CodimensionOnePoint Y := ⟨e.target.ι q, hy'⟩
  let g : e.source.toScheme ⟶ Y := e.iso.hom ≫ e.target.ι
  have : IsDominant e.source.ι := Opens.isDominant_ι e.dense_source
  have : IsBirational e.source.ι := inferInstance
  have hg_dom : IsDominant g := ⟨by
    change Dense (Set.range (e.iso.hom ≫ e.target.ι))
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, e.iso.hom.surjective.range_comp,
      Scheme.Opens.range_ι]
    exact e.dense_target⟩
  have : IsBirational g := inferInstance
  have h1 := valuationSubring_comap_of_isIso_stalkMap e.source.ι pPt x rfl
  have h2 := valuationSubring_comap_of_isIso_stalkMap g pPt y' rfl
  ext a
  change a ∈ y'.valuationSubring ↔
    (Scheme.RationalMap.functionFieldRingEquiv φ) a ∈ x.valuationSubring
  have hφ_def : (Scheme.RationalMap.functionFieldRingEquiv φ) a =
      (IsBirational.functionFieldRingEquiv e.source.ι).symm (g.functionFieldMap a) := by
    dsimp only [g]
    rw [Scheme.Hom.functionFieldMap_comp]
    rfl
  have ha2 := congrArg (fun V : ValuationSubring Y.functionField ↦ a ∈ V) h2.symm
  have ha1 := congrArg (fun V : ValuationSubring X.functionField ↦
    (IsBirational.functionFieldRingEquiv e.source.ι).symm (g.functionFieldMap a) ∈ V) h1
  have ha2' : a ∈ y'.valuationSubring ↔ g.functionFieldMap a ∈ pPt.valuationSubring := by
    simpa [ValuationSubring.mem_comap] using ha2.to_iff
  refine ha2'.trans ?_
  simpa [ValuationSubring.mem_comap, hφ_def] using ha1.to_iff

private lemma birationalPushforward_isBigWeilDivisor_of_isAmple {k : Type u} [Field k]
    {X Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] [Y.IsSeparated] [Y.IsProjectiveOver k]
    {φ : X ⤏ Y} [φ.IsBirational] (hφ : Scheme.RationalMap.IsBirationalContraction φ)
    {C : Scheme.CartierDivisor X} (hC : C.toLineBundleClass.IsAmple) :
    SchemeRealWeilDivisor.IsBigWeilDivisor
      (SchemeRealWeilDivisor.birationalPushforward φ hφ
        (WeilDivisor.toRealWeilDivisor C.toWeilDivisor)) := by
  let e := φ.partialIso
  obtain ⟨H, hH⟩ := exists_isAmple_cartierDivisor_of_isProjectiveOver k Y
  obtain ⟨_, _, H', hH'_eff, hH'_amp, _, hH'_ne, _⟩ :=
    exists_isEffective_divOfSection_trivialOpen_le hH e.dense_target
  let W_tgt : e.target.toScheme.Opens := e.target.ι ⁻¹ᵁ H'.trivialOpen
  let W_src : e.source.toScheme.Opens := e.iso.hom ⁻¹ᵁ W_tgt
  let W_X : X.Opens := e.source.ι ''ᵁ W_src
  have hH'_dense : Dense (H'.trivialOpen : Set Y) := dense_of_isOpen_nonempty hH'_ne
  have hW_tgt_dense : Dense (W_tgt : Set e.target.toScheme) :=
    hH'_dense.preimage e.target.ι.isOpenEmbedding.isOpenMap
  have hW_src_dense : Dense (W_src : Set e.source.toScheme) :=
    hW_tgt_dense.preimage e.iso.hom.isOpenEmbedding.isOpenMap
  have hW_X_dense : Dense (W_X : Set X) := by
    have : Nonempty e.source := e.dense_source.nonempty.to_subtype
    obtain ⟨p, hp⟩ := hW_src_dense.nonempty
    exact dense_of_isOpen_nonempty ⟨e.source.ι p, ⟨p, hp, rfl⟩⟩
  obtain ⟨m₂, hm₂, C', hC'_eff, _, hC'_le, _, hC'_lin⟩ :=
    exists_isEffective_divOfSection_trivialOpen_le hC hW_X_dense
  let M : ℕ := 1 + Finset.sup H'.toWeilDivisor.support (fun y ↦ (H'.toWeilDivisor y).natAbs)
  have hM_nat_pos : 0 < M := Nat.add_pos_left Nat.one_pos _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_nat_pos
  have hdom : WeilDivisor.toRealWeilDivisor H'.toWeilDivisor ≤
      (M : ℝ) • SchemeRealWeilDivisor.birationalPushforward φ hφ
        (WeilDivisor.toRealWeilDivisor C'.toWeilDivisor) := fun y ↦ by
    rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      SchemeRealWeilDivisor.birationalPushforward_apply,
      WeilDivisor.toRealWeilDivisor_apply, WeilDivisor.toRealWeilDivisor_apply]
    by_cases hy : (y : Y) ∈ H'.trivialOpen
    · rw [coeff_toWeilDivisor_eq_zero_of_mem_trivialOpen H' hy, Int.cast_zero]
      have h0 := (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme C').mp
        hC'_eff (hφ.codimOneMap y)
      have h0R : (0 : ℝ) ≤ (C'.toWeilDivisor (hφ.codimOneMap y) : ℝ) := by exact_mod_cast h0
      exact mul_nonneg hM_pos.le h0R
    · have hx_not : ((hφ.codimOneMap y : CodimensionOnePoint X) : X) ∉ C'.trivialOpen := by
        intro hx_mem
        have hxW : ((hφ.codimOneMap y : CodimensionOnePoint X) : X) ∈ W_X := hC'_le hx_mem
        obtain ⟨p, hp, hp_eq⟩ := hxW
        have hx_src : ((hφ.codimOneMap y : CodimensionOnePoint X) : X) ∈ e.source :=
          hp_eq ▸ p.2
        have hp_sub : (⟨(hφ.codimOneMap y).1, hx_src⟩ : e.source.toScheme) = p :=
          Subtype.ext hp_eq.symm
        let q : e.target.toScheme := e.iso.hom ⟨(hφ.codimOneMap y).1, hx_src⟩
        have hy' : Order.coheight (e.target.ι q) = 1 :=
          (coheight_eq_of_isOpenImmersion e.target.ι).trans
            ((coheight_eq_of_isOpenImmersion e.iso.hom).trans
              ((coheight_eq_of_isOpenImmersion e.source.ι).symm.trans (hφ.codimOneMap y).2))
        let y' : CodimensionOnePoint Y := ⟨e.target.ι q, hy'⟩
        have hval : y'.valuationSubring = y.valuationSubring :=
          (valuationSubring_partialIso_image φ (hφ.codimOneMap y) hx_src).trans
            (hφ.codimOneMap_spec y)
        have hy_eq : y' = y := CodimensionOnePoint.valuationSubring_injective hval
        have hq_mem : e.target.ι q ∈ H'.trivialOpen := by
          have hpW : (⟨(hφ.codimOneMap y).1, hx_src⟩ : e.source.toScheme) ∈ W_src := hp_sub ▸ hp
          exact hpW
        exact hy (congrArg Subtype.val hy_eq ▸ hq_mem)
      have h1 : (1 : ℝ) ≤ (C'.toWeilDivisor (hφ.codimOneMap y) : ℝ) := by
        exact_mod_cast one_le_coeff_toWeilDivisor_of_notMem_trivialOpen hC'_eff hx_not
      have hle_M : (H'.toWeilDivisor y : ℝ) ≤ (M : ℝ) := by
        by_cases hys : y ∈ H'.toWeilDivisor.support
        · have hsup : (H'.toWeilDivisor y).natAbs ≤
              Finset.sup H'.toWeilDivisor.support (fun z ↦ (H'.toWeilDivisor z).natAbs) :=
            Finset.le_sup (f := fun z ↦ (H'.toWeilDivisor z).natAbs) hys
          have hint : H'.toWeilDivisor y ≤ (M : ℤ) := by
            have := Int.le_natAbs (a := H'.toWeilDivisor y)
            omega
          exact_mod_cast hint
        · rw [Finsupp.notMem_support_iff.mp hys, Int.cast_zero]
          exact hM_pos.le
      exact hle_M.trans (le_mul_of_one_le_right hM_pos.le h1)
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
  let c : ℝ := ((M : ℝ) * (m₂ : ℝ))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (mul_pos hM_pos hm₂_pos)
  let A_Y : SchemeRealWeilDivisor Y := c • WeilDivisor.toRealWeilDivisor H'.toWeilDivisor
  have hA_Y : SchemeRealWeilDivisor.IsRAmple A_Y :=
    (SchemeRealWeilDivisor.isRAmple_of_isAmple hH'_amp).smul hc_pos
  let P_C' := SchemeRealWeilDivisor.birationalPushforward φ hφ
    (WeilDivisor.toRealWeilDivisor C'.toWeilDivisor)
  let E_Y : SchemeRealWeilDivisor Y := (m₂ : ℝ)⁻¹ • P_C' - A_Y
  have hE_Y : 0 ≤ E_Y := by
    intro y
    change 0 ≤ (m₂ : ℝ)⁻¹ * P_C' y - ((M : ℝ) * (m₂ : ℝ))⁻¹ *
      (WeilDivisor.toRealWeilDivisor H'.toWeilDivisor y)
    have hd := hdom y
    rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hd
    have hmul : ((M : ℝ) * (m₂ : ℝ))⁻¹ * (WeilDivisor.toRealWeilDivisor H'.toWeilDivisor y) ≤
        ((M : ℝ) * (m₂ : ℝ))⁻¹ * ((M : ℝ) * P_C' y) :=
      mul_le_mul_of_nonneg_left hd hc_pos.le
    have hcancel : ((M : ℝ) * (m₂ : ℝ))⁻¹ * ((M : ℝ) * P_C' y) = (m₂ : ℝ)⁻¹ * P_C' y := by
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hM_pos.ne']
    linarith
  have hlin_push : SchemeRealWeilDivisor.IsRLinearEquiv
      (SchemeRealWeilDivisor.birationalPushforward φ hφ
        (WeilDivisor.toRealWeilDivisor C.toWeilDivisor))
      ((m₂ : ℝ)⁻¹ • P_C') := by
    have h1 := (birationalPushforward_isRLinearEquiv hφ hC'_lin).symm.smul (m₂ : ℝ)⁻¹
    rw [← map_smul, inv_smul_smul₀ hm₂_pos.ne'] at h1
    exact h1
  exact ⟨A_Y, E_Y, hA_Y, hE_Y, hlin_push.trans (by rw [add_sub_cancel]; exact .refl _)⟩

/-- Pushing forward a big $\mathbb{R}$-Weil divisor along a birational contraction onto a normal
projective variety over $k$ yields a big $\mathbb{R}$-Weil divisor. -/
theorem birationalPushforward_isBigWeilDivisor {k : Type u} [Field k]
    {X Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] [Y.IsSeparated] [Y.IsProjectiveOver k]
    {φ : X ⤏ Y} [φ.IsBirational] (hφ : Scheme.RationalMap.IsBirationalContraction φ)
    {D : SchemeRealWeilDivisor X} (hD : SchemeRealWeilDivisor.IsBigWeilDivisor D) :
    SchemeRealWeilDivisor.IsBigWeilDivisor
      (SchemeRealWeilDivisor.birationalPushforward φ hφ D) := by
  obtain ⟨A, E, ⟨n, hn, c, C, hc, hC, hlinA⟩, hE, hlinD⟩ := hD
  have hlin_tot : SchemeRealWeilDivisor.IsRLinearEquiv
      (SchemeRealWeilDivisor.birationalPushforward φ hφ D)
      (∑ i, c i • SchemeRealWeilDivisor.birationalPushforward φ hφ
        (WeilDivisor.toRealWeilDivisor (C i).toWeilDivisor) +
        SchemeRealWeilDivisor.birationalPushforward φ hφ E) := by
    have h1 := birationalPushforward_isRLinearEquiv hφ (hlinD.trans (hlinA.add (.refl E)))
    simpa [map_add, map_sum, map_smul] using h1
  refine hlin_tot.isBigWeilDivisor_iff.mpr ?_
  have hsum_big : ∀ (m : ℕ) (hm : 0 < m) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
      (B : Fin m → SchemeRealWeilDivisor Y)
      (hB : ∀ i, SchemeRealWeilDivisor.IsBigWeilDivisor (B i)),
      SchemeRealWeilDivisor.IsBigWeilDivisor (∑ i, w i • B i) := by
    intro m
    induction m with
    | zero => intro hm; exact (Nat.not_lt_zero 0 hm).elim
    | succ k' ih =>
      intro _ w hw B hB
      cases k' with
      | zero =>
        rw [Fin.sum_univ_one]
        exact (hB 0).smul (hw 0)
      | succ k'' =>
        rw [Fin.sum_univ_castSucc]
        refine (ih (Nat.succ_pos k'') (fun i ↦ w i.castSucc) (fun i ↦ hw i.castSucc)
          (fun i ↦ B i.castSucc) (fun i ↦ hB i.castSucc)).add ?_
        exact (hB (Fin.last _)).smul (hw (Fin.last _))
  obtain ⟨A_sum, E_sum, hA_sum, hE_sum, hlin_sum⟩ :=
    hsum_big n hn c hc _
      (fun i ↦ birationalPushforward_isBigWeilDivisor_of_isAmple (k := k) hφ (hC i))
  have hPE : 0 ≤ SchemeRealWeilDivisor.birationalPushforward φ hφ E := fun y ↦ hE (hφ.codimOneMap y)
  refine ⟨A_sum, E_sum + SchemeRealWeilDivisor.birationalPushforward φ hφ E, hA_sum,
    add_nonneg hE_sum hPE, ?_⟩
  rw [← add_assoc]
  exact hlin_sum.add (.refl _)

/-- Pushing forward an $\mathbb{R}$-big divisor along a birational contraction onto a normal
projective variety over $k$ yields an $\mathbb{R}$-big divisor whenever the pushforward is
$\mathbb{R}$-Cartier. -/
theorem birationalPushforward_isRBig {k : Type u} [Field k]
    {X Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] [Y.IsSeparated] [Y.IsProjectiveOver k]
    {φ : X ⤏ Y} [φ.IsBirational] (hφ : Scheme.RationalMap.IsBirationalContraction φ)
    {D : SchemeRealWeilDivisor X} (hD : SchemeRealWeilDivisor.IsRBig D)
    (hRC : SchemeRealWeilDivisor.IsRCartier
      (SchemeRealWeilDivisor.birationalPushforward φ hφ D)) :
    SchemeRealWeilDivisor.IsRBig
      (SchemeRealWeilDivisor.birationalPushforward φ hφ D) :=
  ⟨hRC, birationalPushforward_isBigWeilDivisor (k := k) hφ hD.2⟩

end ContractionCompositionAndBigPushforward

/-! ### Part 3: Common Modifications Over a Normal Base -/

section CommonModification

/-- Any two $k$-modifications $f_1 \colon W_1 \to Z$ and $f_2 \colon W_2 \to Z$ from integral
$k$-schemes onto a normal Noetherian integral $k$-scheme $Z$ (with $W_1$ Noetherian and locally of
finite type over $k$) admit a common normal Noetherian integral $k$-modification
$g_1 \colon W' \to W_1$, $g_2 \colon W' \to W_2$ with $g_1 \circ f_1 = g_2 \circ f_2$. -/
theorem exists_common_modification_over (k : Type u) [Field k]
    {Z W₁ W₂ : Scheme.{u}} [Scheme.Over Z (Spec (.of k))] [Scheme.Over W₁ (Spec (.of k))]
    [Scheme.Over W₂ (Spec (.of k))]
    [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
    [IsIntegral W₁] [IsNoetherian W₁] [LocallyOfFiniteType (W₁ ↘ Spec (.of k))]
    [IsIntegral W₂]
    (f₁ : W₁ ⟶ Z) [Scheme.Hom.IsOver f₁ (Spec (.of k))] [IsModification f₁]
    (f₂ : W₂ ⟶ Z) [Scheme.Hom.IsOver f₂ (Spec (.of k))] [IsModification f₂] :
    ∃ (W' : Scheme.{u}) (_ : W'.Over (Spec (.of k))) (_ : IsIntegral W')
      (_ : IsNormalScheme W') (_ : IsNoetherian W') (_ : LocallyOfFiniteType (W' ↘ Spec (.of k)))
      (g₁ : W' ⟶ W₁) (_ : g₁.IsOver (Spec (.of k))) (_ : IsModification g₁)
      (g₂ : W' ⟶ W₂) (_ : g₂.IsOver (Spec (.of k))) (_ : IsModification g₂),
      g₁ ≫ f₁ = g₂ ≫ f₂ := by
  let U : Z.Opens := f₁.maxIsoOpen ⊓ f₂.maxIsoOpen
  have hd₁ : Dense (f₁.maxIsoOpen : Set Z) := (inferInstance : IsBirational f₁).dense_maxIsoOpen
  have hd₂ : Dense (f₂.maxIsoOpen : Set Z) := (inferInstance : IsBirational f₂).dense_maxIsoOpen
  have hdU : Dense (U : Set Z) := hd₁.inter_of_isOpen_left hd₂ f₁.maxIsoOpen.2
  have : Nonempty U := hdU.nonempty.to_subtype
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have hiso₁ : IsIso (f₁ ∣_ U) := Scheme.Hom.le_maxIsoOpen_iff.mp inf_le_left
  have hiso₂ : IsIso (f₂ ∣_ U) := Scheme.Hom.le_maxIsoOpen_iff.mp inf_le_right
  let j₁ : U.toScheme ⟶ W₁ := inv (f₁ ∣_ U) ≫ (f₁ ⁻¹ᵁ U).ι
  let j₂ : U.toScheme ⟶ W₂ := inv (f₂ ∣_ U) ≫ (f₂ ⁻¹ᵁ U).ι
  have hj₁_fac : j₁ ≫ f₁ = U.ι := by
    dsimp only [j₁]; rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  have hj₂_fac : j₂ ≫ f₂ = U.ι := by
    dsimp only [j₂]; rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  have hqcU : ∀ {T : Scheme.{u}} (g : U.toScheme ⟶ T), QuasiCompact g := fun g ↦
    ⟨fun _ hVo _ ↦ U.ι.isOpenEmbedding.isInducing.isCompact_iff.mpr
      (NoetherianSpace.isCompact (U.ι '' (g ⁻¹' _)))⟩
  have hqc₁ : QuasiCompact j₁ := hqcU j₁
  have hqc₂ : QuasiCompact j₂ := hqcU j₂
  have hdom₁ : IsDominant j₁ := by
    refine ⟨?_⟩
    change Dense (Set.range j₁)
    have hr : Set.range j₁ = ((f₁ ⁻¹ᵁ U : W₁.Opens) : Set W₁) := by
      rw [← Scheme.Opens.range_ι]
      exact (inv (f₁ ∣_ U)).surjective.range_comp (f₁ ⁻¹ᵁ U).ι
    rw [hr]
    exact (inferInstance : IsBirational f₁).dense_preimage hdU
  have hdom₂ : IsDominant j₂ := by
    refine ⟨?_⟩
    change Dense (Set.range j₂)
    have hr : Set.range j₂ = ((f₂ ⁻¹ᵁ U : W₂.Opens) : Set W₂) := by
      rw [← Scheme.Opens.range_ι]
      exact (inv (f₂ ∣_ U)).surjective.range_comp (f₂ ⁻¹ᵁ U).ι
    rw [hr]
    exact (inferInstance : IsBirational f₂).dense_preimage hdU
  let C₁ : TauCeti.Compactification U.ι := TauCeti.Compactification.ofHom j₁ f₁ hj₁_fac
  let C₂ : TauCeti.Compactification U.ι := TauCeti.Compactification.ofHom j₂ f₂ hj₂_fac
  have : IsDominant C₁.j := hdom₁
  have : IsDominant C₂.j := hdom₂
  let R := TauCeti.Compactification.commonRefinement C₁ C₂
  let W₀ : Scheme.{u} := R.obj.Xbar
  have hR_std : IsSchemeTheoreticallyDominant R.obj.j :=
    (TauCeti.denseCompactificationProperty_iff U.ι R.obj).mp R.property
  have : IsDominant R.obj.j := inferInstance
  have : IsIntegral W₀ := by
    dsimp only [W₀]
    rw [TauCeti.Compactification.commonRefinement_Xbar]
    refine (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨?_, inferInstance⟩
    refine { isPreirreducible_univ := ?_,
             toNonempty := ⟨(C₁.toPullback C₂).toImage (Classical.arbitrary U.toScheme)⟩ }
    have hcl := ((PreirreducibleSpace.isPreirreducible_univ (X := U.toScheme)).image
      (C₁.toPullback C₂).toImage
      (C₁.toPullback C₂).toImage.continuous.continuousOn).closure
    rwa [Set.image_univ, (C₁.toPullback C₂).toImage.denseRange.closure_eq] at hcl
  let p₁ : W₀ ⟶ W₁ := (TauCeti.Compactification.commonRefinementFst C₁ C₂).hom.h
  let p₂ : W₀ ⟶ W₂ := (TauCeti.Compactification.commonRefinementSnd C₁ C₂).hom.h
  have hp₁_mod : IsModification p₁ :=
    TauCeti.Compactification.isModification_hom_h
      (TauCeti.Compactification.commonRefinementFst C₁ C₂)
  have hp₂_mod : IsModification p₂ :=
    TauCeti.Compactification.isModification_hom_h
      (TauCeti.Compactification.commonRefinementSnd C₁ C₂)
  have hp_comm : p₁ ≫ f₁ = p₂ ≫ f₂ :=
    ((TauCeti.Compactification.commonRefinementFst C₁ C₂).hom.h_π).trans
      ((TauCeti.Compactification.commonRefinementSnd C₁ C₂).hom.h_π).symm
  let _ : W₀.Over (Spec (.of k)) := ⟨p₁ ≫ (W₁ ↘ Spec (.of k))⟩
  have hW₀_lft : LocallyOfFiniteType (W₀ ↘ Spec (.of k)) := by
    change LocallyOfFiniteType (p₁ ≫ (W₁ ↘ Spec (.of k))); infer_instance
  have hW₀_nag : IsNagataScheme W₀ :=
    IsNagataScheme.of_locallyOfFiniteType_field (W₀ ↘ Spec (.of k))
  let W' : Scheme.{u} := W₀.normalization
  let ν : W' ⟶ W₀ := W₀.fromNormalization
  have hν_mod : IsModification ν := inferInstance
  let g₁ : W' ⟶ W₁ := ν ≫ p₁
  let g₂ : W' ⟶ W₂ := ν ≫ p₂
  have hg₁_mod : IsModification g₁ := IsBirational.isModification g₁
  have hg₂_mod : IsModification g₂ := IsBirational.isModification g₂
  have hW'_noeth : IsNoetherian W' := isNoetherian_of_finiteType g₁
  let _ : W'.Over (Spec (.of k)) := ⟨g₁ ≫ (W₁ ↘ Spec (.of k))⟩
  have hW'_lft : LocallyOfFiniteType (W' ↘ Spec (.of k)) := by
    change LocallyOfFiniteType (g₁ ≫ (W₁ ↘ Spec (.of k))); infer_instance
  have hg₁_over : g₁.IsOver (Spec (.of k)) := ⟨rfl⟩
  have hg₂_over : g₂.IsOver (Spec (.of k)) := ⟨by
    change (ν ≫ p₂) ≫ (W₂ ↘ Spec (.of k)) = (ν ≫ p₁) ≫ (W₁ ↘ Spec (.of k))
    rw [← CategoryTheory.comp_over f₂ (Spec (.of k)),
      ← CategoryTheory.comp_over f₁ (Spec (.of k)),
      Category.assoc, Category.assoc, ← Category.assoc p₂ f₂, ← Category.assoc p₁ f₁, hp_comm]⟩
  exact ⟨W', inferInstance, inferInstance, inferInstance, hW'_noeth, hW'_lft,
    g₁, hg₁_over, hg₁_mod, g₂, hg₂_over, hg₂_mod,
    by dsimp only [g₁, g₂]; rw [Category.assoc, hp_comm, Category.assoc]⟩

end CommonModification

end

end AlgebraicGeometry

