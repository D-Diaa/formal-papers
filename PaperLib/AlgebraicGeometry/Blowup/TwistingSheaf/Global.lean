module

public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf

import PaperLib.AlgebraicGeometry.Blowup.TwistingSheaf.Affine
import PaperLib.AlgebraicGeometry.Morphisms.Projective
import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.TensorProduct

/-!
# Global Blowup: Exceptional Ideal Sheaf, Twisting Sheaf `𝒪(1)`, and Picard Identities

Let `X` be an arbitrary scheme and `I : X.IdealSheafData` a quasi-coherent ideal sheaf on `X`,
with blowup `I.blowup = Proj_X(⨁ₙ Iⁿ) ⟶ X` and exceptional Cartier divisor
`E = V(I.comap I.blowupToBase)`. Across the affine open cover of `X`, the chart degree-`-1` shift
maps `I.reesSectionsShiftDown hU` glue directly by the sheaf condition on `𝒪_{Bl_I X}` into a
global monomorphism `I.blowupTwistingOneToUnit : 𝒪_{Bl_I X}(1) ⟶ 𝒪_{Bl_I X}` whose image ideal
sheaf is `I.comap I.blowupToBase`, yielding the canonical isomorphism
`I.exceptionalSheafIsoTwistingOne : (I.comap I.blowupToBase).sheaf ≅ 𝒪_{Bl_I X}(1)`.

Because `I.reesAlgebra.obj` is generated in degree one (`I.isGeneratedInDegreeOne_reesAlgebra`),
every twist `𝒪_{Bl_I X}(n)` is invertible and satisfies `[𝒪(1)] = [𝒪(-E)]`, `[𝒪(E)] = [𝒪(-1)]`,
and `[𝒪(n)] = [𝒪(E)] ^ (-n)` in `Pic(Bl_I X)` for all `n ∈ ℤ`. No Noetherian or finite-type
hypotheses are assumed anywhere.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.blowupTwistingOneToUnit`,
  `AlgebraicGeometry.Scheme.IdealSheafData.imageIdealSheaf_blowupTwistingOneToUnit`, and
  `AlgebraicGeometry.Scheme.IdealSheafData.exceptionalSheafIsoTwistingOne`: global monomorphism
  `𝒪_{Bl_I X}(1) ⟶ 𝒪_{Bl_I X}` and canonical isomorphism
  `(I.comap I.blowupToBase).sheaf ≅ I.reesAlgebra.obj.relativeProjTwistingSheaf 1`.
* `AlgebraicGeometry.Scheme.IdealSheafData.blowupTwistingInvertibleSheaf`,
  `AlgebraicGeometry.Scheme.IdealSheafData.lineBundleClass_blowupTwistingOne`,
  `AlgebraicGeometry.Scheme.IdealSheafData.lineBundleClass_blowupTwisting_eq_zpow_ideal`,
  `AlgebraicGeometry.Scheme.IdealSheafData.lineBundleClass_blowupDivisorLineBundle`, and
  `AlgebraicGeometry.Scheme.IdealSheafData.lineBundleClass_blowupTwisting_eq_zpow_divisor`:
  invertibility and Picard-group identities on `Bl_I X`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace DirectSum Polynomial
open AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

section GlobalBlowup

variable {X : Scheme.{u}} (I : X.IdealSheafData)

private def reesSectionsGradedHom {U : X.Opens} (hU : IsAffineOpen U) :
    I.reesAlgebra.obj.gradedSectionsGrading U →+*ᵍ reesAlgebra.grade (I.ideal ⟨U, hU⟩) where
  __ := (I.reesAlgebraSectionsEquiv hU).toRingHom
  map_mem hx := (I.reesAlgebraSectionsEquiv_mem_grade_iff hU).mpr hx

private def reesSectionsGradedHomInv {U : X.Opens} (hU : IsAffineOpen U) :
    reesAlgebra.grade (I.ideal ⟨U, hU⟩) →+*ᵍ I.reesAlgebra.obj.gradedSectionsGrading U where
  __ := (I.reesAlgebraSectionsEquiv hU).symm.toRingHom
  map_mem {_ x} hx := (I.reesAlgebraSectionsEquiv_mem_grade_iff hU).mp <| by
    convert hx using 1; exact (I.reesAlgebraSectionsEquiv hU).apply_symm_apply x

private def reesSectionsShiftDown {U : X.Opens} (hU : IsAffineOpen U) :
    (⨁ n, Γ(I.reesAlgebra.obj.X n, U)) →+ (⨁ n, Γ(I.reesAlgebra.obj.X n, U)) :=
  (I.reesAlgebraSectionsEquiv hU).symm.toRingEquiv.toAddMonoidHom.comp
    ((reesShiftDown Γ(X, U) (I.ideal ⟨U, hU⟩)).comp
      (I.reesAlgebraSectionsEquiv hU).toRingEquiv.toAddMonoidHom)

private lemma isShiftDown_reesSectionsShiftDown {U : X.Opens} (hU : IsAffineOpen U) :
    IsShiftDown (I.reesAlgebra.obj.gradedSectionsGrading U) (I.reesSectionsShiftDown hU) :=
  (isShiftDown_reesShiftDown Γ(X, U) (I.ideal ⟨U, hU⟩)).equiv
    (I.reesAlgebraSectionsEquiv hU).symm.toRingEquiv fun {n a} ↦ by
      have h := I.reesAlgebraSectionsEquiv_mem_grade_iff hU (n := n)
        (x := (I.reesAlgebraSectionsEquiv hU).symm a)
      simpa using h.symm

private lemma reesAlgebraSectionsEquiv_restrictGradedSections {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (f : V ⟶ U)
    (x : ⨁ n, Γ(I.reesAlgebra.obj.X n, U)) :
    ((I.reesAlgebraSectionsEquiv hV (I.reesAlgebra.obj.restrictGradedSections f x) :
        _root_.reesAlgebra (I.ideal ⟨V, hV⟩)) : Γ(X, V)[X]) =
      ((I.reesAlgebraSectionsEquiv hU x : _root_.reesAlgebra (I.ideal ⟨U, hU⟩)) : Γ(X, U)[X]).map
        (X.presheaf.map f.op).hom := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n s =>
    rw [CommMon.restrictGradedSections_of, coe_reesAlgebraSectionsEquiv_of,
      coe_reesAlgebraSectionsEquiv_of]
    refine (congrArg (Polynomial.monomial n) ?_).trans (Polynomial.map_monomial _).symm
    have hnat1 := ((I ^ n).sheafι.mapPresheaf).naturality_apply f.op
      ((eqToHom (congrFun I.reesAlgebra_obj_X n)).app U s)
    have hnat2 := ((eqToHom (congrFun I.reesAlgebra_obj_X n)).mapPresheaf).naturality_apply f.op s
    exact (congrArg ((I ^ n).sheafι.app V) hnat2).trans hnat1
  | add _ _ hx hy =>
    simp only [map_add, Subalgebra.coe_add, Polynomial.map_add, hx, hy]

private lemma reesSectionsShiftDown_restrictGradedSections {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (f : V ⟶ U)
    (x : ⨁ n, Γ(I.reesAlgebra.obj.X n, U)) :
    I.reesAlgebra.obj.restrictGradedSections f (I.reesSectionsShiftDown hU x) =
      I.reesSectionsShiftDown hV (I.reesAlgebra.obj.restrictGradedSections f x) := by
  apply (I.reesAlgebraSectionsEquiv hV).injective
  apply Subtype.ext
  have h1 :=
    I.reesAlgebraSectionsEquiv_restrictGradedSections hU hV f (I.reesSectionsShiftDown hU x)
  have h2 := I.reesAlgebraSectionsEquiv_restrictGradedSections hU hV f x
  have hcoe {W : X.Opens} (hW : IsAffineOpen W) (y : ⨁ n, Γ(I.reesAlgebra.obj.X n, W)) :
      ((I.reesAlgebraSectionsEquiv hW (I.reesSectionsShiftDown hW y) :
        _root_.reesAlgebra (I.ideal ⟨W, hW⟩)) : Γ(X, W)[X]) =
        ((I.reesAlgebraSectionsEquiv hW y :
          _root_.reesAlgebra (I.ideal ⟨W, hW⟩)) : Γ(X, W)[X]).divX := by
    change ((I.reesAlgebraSectionsEquiv hW ((I.reesAlgebraSectionsEquiv hW).symm
      (reesShiftDown Γ(X, W) (I.ideal ⟨W, hW⟩) (I.reesAlgebraSectionsEquiv hW y))) :
        _root_.reesAlgebra (I.ideal ⟨W, hW⟩)) : Γ(X, W)[X]) = _
    rw [(I.reesAlgebraSectionsEquiv hW).apply_symm_apply, coe_reesShiftDown]
  rw [h1, hcoe hU x, hcoe hV _, h2]
  ext n; simp [Polynomial.coeff_divX, Polynomial.coeff_map]

private lemma reesSectionsShiftDown_compat {U V : X.AffineZariskiSite} (i : U ⟶ V)
    (a : ⨁ n, Γ(I.reesAlgebra.obj.X n, V.toOpens)) :
    I.reesAlgebra.obj.restrictGradedSectionsGradedHom
        ((Scheme.AffineZariskiSite.toOpensFunctor X).map i) (I.reesSectionsShiftDown V.2 a) =
      I.reesSectionsShiftDown U.2
        (I.reesAlgebra.obj.restrictGradedSectionsGradedHom
          ((Scheme.AffineZariskiSite.toOpensFunctor X).map i) a) := by
  let f : U.toOpens ⟶ V.toOpens := (Scheme.AffineZariskiSite.toOpensFunctor X).map i
  exact (I.reesAlgebra.obj.restrictGradedSectionsGradedHom_apply f _).trans
    ((I.reesSectionsShiftDown_restrictGradedSections V.2 U.2 f a).trans
      (congrArg (I.reesSectionsShiftDown U.2)
        (I.reesAlgebra.obj.restrictGradedSectionsGradedHom_apply f a).symm))

private lemma presheaf_map_eqToHom_comp_app {Y Z T : Scheme.{u}} {f : Y ⟶ Z} {g : Z ⟶ T}
    {h : Y ⟶ T} (heq : f ≫ g = h) (W : T.Opens) (x : Γ(T, W)) :
    Y.presheaf.map (eqToHom (show h ⁻¹ᵁ W = f ⁻¹ᵁ g ⁻¹ᵁ W by rw [← heq]; rfl)).op
        (f.app (g ⁻¹ᵁ W) (g.app W x)) =
      h.app W x := by
  subst heq
  exact (ConcreteCategory.congr_hom (Y.presheaf.map_id _) _).trans
    (ConcreteCategory.congr_hom (Scheme.Hom.comp_app f g W).symm x)

private lemma presheaf_map_eqToHom_cancel {Y : Scheme.{u}} {U V : Y.Opens} (h : U = V)
    (g : Γ(Y, V)) :
    Y.presheaf.map (eqToHom h.symm).op (Y.presheaf.map (eqToHom h).op g) = g := by
  subst h; simp

section GluedToUnit

variable {J : Type u} [SmallCategory J] [Quiver.IsThin J]
  (F : J ⥤ Scheme.{u})
  [∀ {i j : J} (f : i ⟶ j), IsOpenImmersion (F.map f)]
  [(F ⋙ Scheme.forget).IsLocallyDirected]
  (D : TauCeti.ModulesGlueData F)

private structure GluedUnitHoms where
  φ : ∀ j : J, D.obj j ⟶ SheafOfModules.unit (F.obj j).ringCatSheaf
  hφ : ∀ {i j : J} (f : i ⟶ j) (U : (F.obj j).Opens) (s : Γ(D.obj j, U)),
    (F.map f).app U ((φ j).app U s) = (φ i).app (F.map f ⁻¹ᵁ U) ((D.map f).app U s)
  hcov : ∀ x : ↥(colimit F), ∃ j : J, x ∈ (colimit.ι F j).opensRange

private def evalUnit {Y : Scheme.{u}} {M : Y.Modules}
    (ψ : M ⟶ SheafOfModules.unit Y.ringCatSheaf) (U : Y.Opens) (s : Γ(M, U)) : Γ(Y, U) :=
  ψ.app U s

private lemma evalUnit_res {Y : Scheme.{u}} {M : Y.Modules}
    (ψ : M ⟶ SheafOfModules.unit Y.ringCatSheaf) {U V : Y.Opens} (i : V ⟶ U) (s : Γ(M, U)) :
    Y.presheaf.map i.op (evalUnit ψ U s) = evalUnit ψ V (M.presheaf.map i.op s) :=
  (NatTrans.naturality_apply ψ.mapPresheaf i.op s).symm

private lemma evalUnit_smul {Y : Scheme.{u}} {M : Y.Modules}
    (ψ : M ⟶ SheafOfModules.unit Y.ringCatSheaf) (U : Y.Opens) (r : Γ(Y, U)) (s : Γ(M, U)) :
    evalUnit ψ U (r • s) = r * evalUnit ψ U s :=
  (Scheme.Modules.Hom.app_smul ψ r s).trans (smul_eq_mul r _)

private lemma bijective_ι_app {W : (colimit F).Opens} (j : J)
    (hW : W ≤ (colimit.ι F j).opensRange) :
    Function.Bijective ((colimit.ι F j).app W) := by
  have := (colimit.ι F j).isIso_app W hW
  exact ConcreteCategory.bijective_of_isIso ((colimit.ι F j).app W)

private lemma ι_app_res {W W' : (colimit F).Opens} (j : J) (i : W' ⟶ W) (g : Γ(colimit F, W)) :
    (colimit.ι F j).app W' ((colimit F).presheaf.map i.op g) =
      (F.obj j).presheaf.map ((Opens.map (colimit.ι F j).base).map i).op
        ((colimit.ι F j).app W g) :=
  (ConcreteCategory.comp_apply _ _ g).symm.trans <|
    (ConcreteCategory.congr_hom ((colimit.ι F j).naturality i.op) g).trans
      (ConcreteCategory.comp_apply _ _ g)

private lemma cover_inf_le (G : GluedUnitHoms F D) (W : (colimit F).Opens) :
    W ≤ ⨆ j : J, W ⊓ (colimit.ι F j).opensRange := by
  intro x hx
  obtain ⟨j, hj⟩ := G.hcov x
  exact Opens.mem_iSup.mpr ⟨j, hx, hj⟩

private lemma eq_of_ι_app_eq (G : GluedUnitHoms F D) {W : (colimit F).Opens}
    {g₁ g₂ : Γ(colimit F, W)} (h : ∀ j : J, (colimit.ι F j).app W g₁ = (colimit.ι F j).app W g₂) :
    g₁ = g₂ := by
  refine (colimit F).sheaf.eq_of_locally_eq'
    (fun j : J ↦ W ⊓ (colimit.ι F j).opensRange) W (fun _ ↦ homOfLE inf_le_left)
    (cover_inf_le F D G W) g₁ g₂ fun j ↦ ?_
  apply (bijective_ι_app F j inf_le_right).1
  exact (ι_app_res F j (homOfLE inf_le_left) g₁).trans
    ((congrArg _ (h j)).trans (ι_app_res F j (homOfLE inf_le_left) g₂).symm)

private def chartSecOfUnit (G : GluedUnitHoms F D) (W : (colimit F).Opens) (j : J)
    (s : Γ(D.glued, W)) : Γ(colimit F, W ⊓ (colimit.ι F j).opensRange) :=
  (Equiv.ofBijective _ (bijective_ι_app F j inf_le_right)).symm
    (evalUnit (G.φ j) (colimit.ι F j ⁻¹ᵁ (W ⊓ (colimit.ι F j).opensRange))
      ((D.π j).app (W ⊓ (colimit.ι F j).opensRange)
        (D.glued.presheaf.map (homOfLE inf_le_left).op s)))

private lemma ι_app_chartSecOfUnit (G : GluedUnitHoms F D) (W : (colimit F).Opens) (j : J)
    (s : Γ(D.glued, W)) :
    (colimit.ι F j).app _ (chartSecOfUnit F D G W j s) =
      evalUnit (G.φ j) _ ((D.π j).app _ (D.glued.presheaf.map (homOfLE inf_le_left).op s)) :=
  (Equiv.ofBijective _ (bijective_ι_app F j inf_le_right)).apply_symm_apply _

private lemma chartSecOfUnit_res_app (G : GluedUnitHoms F D) {W : (colimit F).Opens} (j : J)
    (s : Γ(D.glued, W)) {W' : (colimit F).Opens} (hj : W' ≤ W ⊓ (colimit.ι F j).opensRange) :
    (colimit.ι F j).app W' ((colimit F).presheaf.map (homOfLE hj).op
        (chartSecOfUnit F D G W j s)) =
      evalUnit (G.φ j) (colimit.ι F j ⁻¹ᵁ W')
        ((D.π j).app W' (D.glued.presheaf.map (homOfLE (hj.trans inf_le_left)).op s)) := by
  refine (ι_app_res F j (homOfLE hj) _).trans <|
    (congrArg _ (ι_app_chartSecOfUnit F D G W j s)).trans <|
      (evalUnit_res (G.φ j) _ _).trans <| congrArg (evalUnit (G.φ j) _) <|
        (NatTrans.naturality_apply (D.π j).mapPresheaf (homOfLE hj).op _).symm.trans <|
          congrArg ((D.π j).app W') ?_
  exact (ConcreteCategory.comp_apply _ _ s).symm.trans
    (ConcreteCategory.congr_hom (D.glued.presheaf.map_comp _ _).symm s)

private lemma chartSecOfUnit_transition_eq (G : GluedUnitHoms F D) {W : (colimit F).Opens}
    {i j : J} (f : i ⟶ j) (s : Γ(D.glued, W)) {W' : (colimit F).Opens}
    (hi : W' ≤ W ⊓ (colimit.ι F i).opensRange) (hj : W' ≤ W ⊓ (colimit.ι F j).opensRange) :
    (colimit F).presheaf.map (homOfLE hi).op (chartSecOfUnit F D G W i s) =
      (colimit F).presheaf.map (homOfLE hj).op (chartSecOfUnit F D G W j s) := by
  apply (bijective_ι_app F i (hi.trans inf_le_right)).1
  set s' : Γ(D.glued, W') := D.glued.presheaf.map (homOfLE (hi.trans inf_le_left)).op s
  have heq : colimit.ι F i ⁻¹ᵁ W' = F.map f ⁻¹ᵁ colimit.ι F j ⁻¹ᵁ W' := by
    rw [← colimit.w F f]; rfl
  refine (chartSecOfUnit_res_app F D G i s hi).trans ?_
  have h1 : evalUnit (G.φ i) (colimit.ι F i ⁻¹ᵁ W') ((D.π i).app W' s') =
      (F.obj i).presheaf.map (eqToHom heq).op
        (evalUnit (G.φ i) (F.map f ⁻¹ᵁ colimit.ι F j ⁻¹ᵁ W')
          ((D.map f).app (colimit.ι F j ⁻¹ᵁ W') ((D.π j).app W' s'))) :=
    (congrArg (evalUnit (G.φ i) _)
      ((D.transition_app_π_app f W' s').symm.trans (D.transition_app_apply f W' _))).trans
      (evalUnit_res (G.φ i) (eqToHom heq) _).symm
  have h2 : evalUnit (G.φ i) (F.map f ⁻¹ᵁ colimit.ι F j ⁻¹ᵁ W')
        ((D.map f).app (colimit.ι F j ⁻¹ᵁ W') ((D.π j).app W' s')) =
      (F.map f).app (colimit.ι F j ⁻¹ᵁ W')
        ((colimit.ι F j).app W' ((colimit F).presheaf.map (homOfLE hj).op
          (chartSecOfUnit F D G W j s))) :=
    (G.hφ f (colimit.ι F j ⁻¹ᵁ W') ((D.π j).app W' s')).symm.trans <|
      congrArg ((F.map f).app (colimit.ι F j ⁻¹ᵁ W')) (chartSecOfUnit_res_app F D G j s hj).symm
  exact h1.trans <| (congrArg ((F.obj i).presheaf.map (eqToHom heq).op) h2).trans <|
    presheaf_map_eqToHom_comp_app (colimit.w F f) W' _

private lemma chartSecOfUnit_compatible (G : GluedUnitHoms F D) (W : (colimit F).Opens)
    (s : Γ(D.glued, W)) :
    TopCat.Presheaf.IsCompatible (colimit F).presheaf
      (fun j : J ↦ W ⊓ (colimit.ι F j).opensRange) (fun j ↦ chartSecOfUnit F D G W j s) := by
  intro i j
  let O : (colimit F).Opens := (W ⊓ (colimit.ι F i).opensRange) ⊓ (W ⊓ (colimit.ι F j).opensRange)
  have hO_le : O ≤ (colimit.ι F i).opensRange := inf_le_left.trans inf_le_right
  have hcov : O ≤ ⨆ k : Σ k : J, (k ⟶ j) × (k ⟶ i), O ⊓ (colimit.ι F k.1).opensRange := by
    intro x hx
    obtain ⟨y, hy⟩ := (inf_le_right.trans inf_le_right : O ≤ (colimit.ι F j).opensRange) hx
    have hy' : y ∈ colimit.ι F j ⁻¹ᵁ O := by change (colimit.ι F j) y ∈ O; rwa [hy]
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp
      (Scheme.IsLocallyDirected.preimage_le_iSup_preimage_inf_opensRange F hO_le hy')
    refine Opens.mem_iSup.mpr ⟨k, ?_⟩
    have hk' : (colimit.ι F j) y ∈ O ⊓ (colimit.ι F k.1).opensRange := hk
    rwa [hy] at hk'
  refine (colimit F).sheaf.eq_of_locally_eq'
    (fun k : Σ k : J, (k ⟶ j) × (k ⟶ i) ↦ O ⊓ (colimit.ι F k.1).opensRange)
    O (fun _ ↦ homOfLE inf_le_left) hcov _ _ fun ⟨k, fj, fi⟩ ↦ ?_
  have hk_i : O ⊓ (colimit.ι F k).opensRange ≤ W ⊓ (colimit.ι F i).opensRange :=
    inf_le_left.trans inf_le_left
  have hk_j : O ⊓ (colimit.ι F k).opensRange ≤ W ⊓ (colimit.ι F j).opensRange :=
    inf_le_left.trans inf_le_right
  have hk_k : O ⊓ (colimit.ι F k).opensRange ≤ W ⊓ (colimit.ι F k).opensRange :=
    le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left)) inf_le_right
  have hc1 : (colimit F).presheaf.map (homOfLE inf_le_left).op
        ((colimit F).presheaf.map (Opens.infLELeft _ _).op (chartSecOfUnit F D G W i s)) =
      (colimit F).presheaf.map (homOfLE hk_i).op (chartSecOfUnit F D G W i s) :=
    (ConcreteCategory.comp_apply _ _ _).symm.trans
      (ConcreteCategory.congr_hom ((colimit F).presheaf.map_comp _ _).symm _)
  have hc2 : (colimit F).presheaf.map (homOfLE inf_le_left).op
        ((colimit F).presheaf.map (Opens.infLERight _ _).op (chartSecOfUnit F D G W j s)) =
      (colimit F).presheaf.map (homOfLE hk_j).op (chartSecOfUnit F D G W j s) :=
    (ConcreteCategory.comp_apply _ _ _).symm.trans
      (ConcreteCategory.congr_hom ((colimit F).presheaf.map_comp _ _).symm _)
  exact hc1.trans <| (chartSecOfUnit_transition_eq F D G fi s hk_k hk_i).symm.trans <|
    (chartSecOfUnit_transition_eq F D G fj s hk_k hk_j).trans hc2.symm

private def gluedUnitSec (G : GluedUnitHoms F D) (W : (colimit F).Opens) (s : Γ(D.glued, W)) :
    Γ(colimit F, W) :=
  ((colimit F).sheaf.existsUnique_gluing'
    (fun j : J ↦ W ⊓ (colimit.ι F j).opensRange) W (fun _ ↦ homOfLE inf_le_left)
    (cover_inf_le F D G W) (fun j ↦ chartSecOfUnit F D G W j s)
    (chartSecOfUnit_compatible F D G W s)).choose

private lemma res_gluedUnitSec (G : GluedUnitHoms F D) (W : (colimit F).Opens) (j : J)
    (s : Γ(D.glued, W)) :
    (colimit F).presheaf.map (homOfLE inf_le_left).op (gluedUnitSec F D G W s) =
      chartSecOfUnit F D G W j s :=
  ((colimit F).sheaf.existsUnique_gluing'
    (fun j : J ↦ W ⊓ (colimit.ι F j).opensRange) W (fun _ ↦ homOfLE inf_le_left)
    (cover_inf_le F D G W) (fun j ↦ chartSecOfUnit F D G W j s)
    (chartSecOfUnit_compatible F D G W s)).choose_spec.1 j

private lemma ι_app_gluedUnitSec (G : GluedUnitHoms F D) (W : (colimit F).Opens) (j : J)
    (s : Γ(D.glued, W)) :
    (colimit.ι F j).app W (gluedUnitSec F D G W s) =
      evalUnit (G.φ j) (colimit.ι F j ⁻¹ᵁ W) ((D.π j).app W s) := by
  have hpre : colimit.ι F j ⁻¹ᵁ (W ⊓ (colimit.ι F j).opensRange) = colimit.ι F j ⁻¹ᵁ W := by
    ext y; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, y, rfl⟩⟩
  have heq : (F.obj j).presheaf.map (eqToHom hpre).op
        ((colimit.ι F j).app W (gluedUnitSec F D G W s)) =
      (F.obj j).presheaf.map (eqToHom hpre).op
        (evalUnit (G.φ j) (colimit.ι F j ⁻¹ᵁ W) ((D.π j).app W s)) :=
    (ι_app_res F j (homOfLE inf_le_left) _).symm.trans <|
      (congrArg ((colimit.ι F j).app _) (res_gluedUnitSec F D G W j s)).trans <|
        (ι_app_chartSecOfUnit F D G W j s).trans <|
          (congrArg (evalUnit (G.φ j) _)
              (NatTrans.naturality_apply (D.π j).mapPresheaf (homOfLE inf_le_left).op s)).trans
            (evalUnit_res (G.φ j) (eqToHom hpre) _).symm
  exact (presheaf_map_eqToHom_cancel hpre _).symm.trans <|
    (congrArg _ heq).trans (presheaf_map_eqToHom_cancel hpre _)

private lemma gluedUnitSec_res (G : GluedUnitHoms F D) {W₁ W₂ : (colimit F).Opens}
    (i : W₂ ⟶ W₁) (s : Γ(D.glued, W₁)) :
    gluedUnitSec F D G W₂ (D.glued.presheaf.map i.op s) =
      (colimit F).presheaf.map i.op (gluedUnitSec F D G W₁ s) :=
  eq_of_ι_app_eq F D G fun j ↦
    (ι_app_gluedUnitSec F D G W₂ j (D.glued.presheaf.map i.op s)).trans <|
      (congrArg (evalUnit (G.φ j) (colimit.ι F j ⁻¹ᵁ W₂))
          (NatTrans.naturality_apply (D.π j).mapPresheaf i.op s)).trans <|
        (evalUnit_res (G.φ j) ((Opens.map (colimit.ι F j).base).map i)
            ((D.π j).app W₁ s)).symm.trans <|
          (congrArg ((F.obj j).presheaf.map ((Opens.map (colimit.ι F j).base).map i).op)
              (ι_app_gluedUnitSec F D G W₁ j s).symm).trans
            (ι_app_res F j i (gluedUnitSec F D G W₁ s)).symm

private def gluedToUnit (G : GluedUnitHoms F D) :
    D.glued ⟶ SheafOfModules.unit (colimit F).ringCatSheaf :=
  ⟨PresheafOfModules.homMk
    { app W := AddCommGrpCat.ofHom
        { toFun := gluedUnitSec F D G W.unop
          map_zero' := eq_of_ι_app_eq F D G fun j ↦
            (ι_app_gluedUnitSec F D G W.unop j 0).trans <|
              (congrArg (evalUnit (G.φ j) _) (map_zero ((D.π j).app W.unop).hom)).trans <|
                (map_zero ((G.φ j).app _).hom).trans
                  (map_zero ((colimit.ι F j).app W.unop).hom).symm
          map_add' s₁ s₂ := eq_of_ι_app_eq F D G fun j ↦
            (ι_app_gluedUnitSec F D G W.unop j (s₁ + s₂)).trans <|
              (congrArg (evalUnit (G.φ j) _) (map_add ((D.π j).app W.unop).hom s₁ s₂)).trans <|
                (map_add ((G.φ j).app _).hom _ _).trans <|
                  (congrArg₂ (· + ·)
                    (ι_app_gluedUnitSec F D G W.unop j s₁).symm
                    (ι_app_gluedUnitSec F D G W.unop j s₂).symm).trans
                    (map_add ((colimit.ι F j).app W.unop).hom _ _).symm }
      naturality {W₁ W₂} i := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun s ↦
        gluedUnitSec_res F D G i.unop s }
    fun W r s ↦ eq_of_ι_app_eq F D G fun j ↦ by
      let r' : Γ(colimit F, W.unop) := r
      let s' : Γ(D.glued, W.unop) := s
      change (colimit.ι F j).app W.unop (gluedUnitSec F D G W.unop (r' • s')) =
        (colimit.ι F j).app W.unop (r' * gluedUnitSec F D G W.unop s')
      exact (ι_app_gluedUnitSec F D G W.unop j (r' • s')).trans <|
        (congrArg (evalUnit (G.φ j) _) (Scheme.Modules.Hom.app_smul (D.π j) r' s')).trans <|
          (evalUnit_smul (G.φ j) _ _ _).trans <|
            (congrArg ((colimit.ι F j).app W.unop r' * ·)
              (ι_app_gluedUnitSec F D G W.unop j s').symm).trans
              (map_mul ((colimit.ι F j).app W.unop).hom r' _).symm⟩

private lemma mono_gluedToUnit (G : GluedUnitHoms F D)
    (hinj : ∀ (j : J) (U : (F.obj j).Opens), Function.Injective ((G.φ j).app U)) :
    Mono (gluedToUnit F D G) := by
  refine (SheafOfModules.forget (colimit F).ringCatSheaf).mono_of_mono_map <|
    PresheafOfModules.mono_of_injective fun W s₁ s₂ hEq ↦ D.π_ext fun j ↦
      hinj j (colimit.ι F j ⁻¹ᵁ W.unop) <|
        (ι_app_gluedUnitSec F D G W.unop j s₁).symm.trans <|
          (congrArg ((colimit.ι F j).app W.unop) hEq).trans (ι_app_gluedUnitSec F D G W.unop j s₂)

private lemma restrict_gluedToUnit (G : GluedUnitHoms F D) (j : J) :
    (Scheme.Modules.restrictFunctor (colimit.ι F j)).map (gluedToUnit F D G) ≫
        (Scheme.Modules.restrictUnitIso (colimit.ι F j)).hom =
      D.restrictGluedHom j ≫ G.φ j := by
  refine Scheme.Modules.hom_ext _ _ fun W ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  have hL : Scheme.Modules.Hom.app
        ((Scheme.Modules.restrictFunctor (colimit.ι F j)).map (gluedToUnit F D G) ≫
          (Scheme.Modules.restrictUnitIso (colimit.ι F j)).hom) W s =
      (F.obj j).presheaf.map (eqToHom ((colimit.ι F j).preimage_image_eq W).symm).op
        (evalUnit (G.φ j) (colimit.ι F j ⁻¹ᵁ (colimit.ι F j ''ᵁ W))
          ((D.π j).app (colimit.ι F j ''ᵁ W) s)) := by
    change ((colimit.ι F j).appIso W).hom (gluedUnitSec F D G (colimit.ι F j ''ᵁ W) s) = _
    exact (ConcreteCategory.congr_hom (Scheme.Hom.appIso_hom (colimit.ι F j) W) _).trans <|
      (ConcreteCategory.comp_apply _ _ _).trans <|
        congrArg _ (ι_app_gluedUnitSec F D G (colimit.ι F j ''ᵁ W) j s)
  have hR : Scheme.Modules.Hom.app (D.restrictGluedHom j ≫ G.φ j) W s =
      evalUnit (G.φ j) W
        ((D.obj j).presheaf.map (eqToHom ((colimit.ι F j).preimage_image_eq W).symm).op
          ((D.π j).app (colimit.ι F j ''ᵁ W) s)) :=
    congrArg (evalUnit (G.φ j) W) (D.restrictGluedHom_app_apply j W s)
  exact hL.trans ((evalUnit_res (G.φ j) _ _).trans hR.symm)

private lemma comap_imageIdealSheaf_gluedToUnit (G : GluedUnitHoms F D) (j : J)
    [D.glued.IsQuasicoherent] [(D.obj j).IsQuasicoherent] [IsIso (D.restrictGluedHom j)] :
    (gluedToUnit F D G).imageIdealSheaf.comap (colimit.ι F j) = (G.φ j).imageIdealSheaf := by
  have hq1 : (D.glued.restrict (colimit.ι F j)).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor (colimit.ι F j) _
  exact (comap_imageIdealSheaf_of_isOpenImmersion (colimit.ι F j) (gluedToUnit F D G)).trans <|
    (congrArg (fun ψ ↦ ψ.imageIdealSheaf) (restrict_gluedToUnit F D G j)).trans
      (@Scheme.Modules.Hom.imageIdealSheaf_comp_of_isIso _ _ _ hq1 inferInstance _ inferInstance _)

end GluedToUnit

private def reesGluedUnitHoms :
    GluedUnitHoms I.reesAlgebra.obj.relativeProjGluingData.functor
      (I.reesAlgebra.obj.relativeProjTwistingSheafGlueData 1) where
  φ U := (I.isShiftDown_reesSectionsShiftDown U.2).twistingOneToUnit
  hφ i W s := (I.isShiftDown_reesSectionsShiftDown _).map_app_twistingOneToUnit
    (I.isShiftDown_reesSectionsShiftDown _) _ _ (I.reesSectionsShiftDown_compat i) W s
  hcov x := by
    obtain ⟨U, y, hy⟩ := I.reesAlgebra.obj.relativeProjCover.exists_eq x
    exact ⟨U, y, hy⟩

/-- The canonical global `𝒪_{Bl_I X}`-module monomorphism `𝒪_{Bl_I X}(1) ⟶ 𝒪_{Bl_I X}` obtained
by gluing the Rees-algebra shift maps over the affine opens of `X`. -/
def blowupTwistingOneToUnit :
    I.reesAlgebra.obj.relativeProjTwistingSheaf 1 ⟶ SheafOfModules.unit I.blowup.ringCatSheaf :=
  gluedToUnit I.reesAlgebra.obj.relativeProjGluingData.functor
    (I.reesAlgebra.obj.relativeProjTwistingSheafGlueData 1) I.reesGluedUnitHoms

/-- `blowupTwistingOneToUnit` is a monomorphism of `𝒪_{Bl_I X}`-modules. -/
instance mono_blowupTwistingOneToUnit : Mono I.blowupTwistingOneToUnit :=
  mono_gluedToUnit I.reesAlgebra.obj.relativeProjGluingData.functor
    (I.reesAlgebra.obj.relativeProjTwistingSheafGlueData 1) I.reesGluedUnitHoms
    fun U W ↦ (I.isShiftDown_reesSectionsShiftDown U.2).twistingOneToUnit_app_injective W

private lemma reesSectionsGradedHom_irrelevant {U : X.Opens} (hU : IsAffineOpen U) :
    HomogeneousIdeal.irrelevant (reesAlgebra.grade (I.ideal ⟨U, hU⟩)) ≤
      (HomogeneousIdeal.irrelevant (I.reesAlgebra.obj.gradedSectionsGrading U)).map
        (I.reesSectionsGradedHom hU) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective (I.reesSectionsGradedHom hU)
    (I.reesAlgebraSectionsEquiv hU).surjective

private def reesChartIso {U : X.Opens} (hU : IsAffineOpen U) :
    Proj (reesAlgebra.grade (I.ideal ⟨U, hU⟩)) ≅
      Proj (I.reesAlgebra.obj.gradedSectionsGrading U) :=
  Proj.mapIso (I.reesSectionsGradedHom hU) (I.reesSectionsGradedHomInv hU)
    (I.reesAlgebraSectionsEquiv hU).apply_symm_apply
    (I.reesAlgebraSectionsEquiv hU).symm_apply_apply

private lemma reesSectionsGradedHom_algebraMap {U : X.Opens} (hU : IsAffineOpen U) (r : Γ(X, U)) :
    (I.reesSectionsGradedHom hU).gradedZeroRingHom
        (algebraMap Γ(X, U) (I.reesAlgebra.obj.gradedSectionsGrading U 0) r) =
      algebraMap Γ(X, U) (reesAlgebra.grade (I.ideal ⟨U, hU⟩) 0) r :=
  Subtype.ext <| by
    rw [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
      SetLike.GradeZero.coe_algebraMap]
    exact (I.reesAlgebraSectionsEquiv hU).commutes r

private lemma imageIdealSheaf_blowupTwistingOneToUnit_chart_step1 (U : X.AffineZariskiSite) :
    I.blowupTwistingOneToUnit.imageIdealSheaf.comap (I.reesAlgebra.obj.relativeProjCover.f U) =
      (I.isShiftDown_reesSectionsShiftDown U.2).twistingOneToUnit.imageIdealSheaf := by
  have hq : (I.reesAlgebra.obj.relativeProjTwistingSheaf 1).IsQuasicoherent :=
    I.reesAlgebra.obj.isQuasicoherent_relativeProjTwistingSheaf 1
  have hqU : (Proj.twistingSheaf
      (I.reesAlgebra.obj.gradedSectionsGrading U.toOpens) 1).IsQuasicoherent :=
    Proj.isQuasicoherent_twistingSheaf _ 1
  have hiso : IsIso ((I.reesAlgebra.obj.relativeProjTwistingSheafGlueData 1).restrictGluedHom U) :=
    (I.reesAlgebra.obj.restrictRelativeProjTwistingSheafIso_hom 1 U) ▸
      Iso.isIso_hom (I.reesAlgebra.obj.restrictRelativeProjTwistingSheafIso 1 U)
  exact @comap_imageIdealSheaf_gluedToUnit _ _ _
    I.reesAlgebra.obj.relativeProjGluingData.functor _ _
    (I.reesAlgebra.obj.relativeProjTwistingSheafGlueData 1) I.reesGluedUnitHoms U hq hqU hiso

private lemma comap_reesSectionsShiftDown_imageIdealSheaf {U : X.Opens} (hU : IsAffineOpen U) :
    ((I.isShiftDown_reesSectionsShiftDown hU).twistingOneToUnit.imageIdealSheaf).comap
        (Proj.map (I.reesSectionsGradedHom hU) (I.reesSectionsGradedHom_irrelevant hU)) =
      affineBlowupExceptionalIdeal (X.presheaf.obj (op U)) (I.ideal ⟨U, hU⟩) := by
  have heU : (I.reesChartIso hU).hom =
      Proj.map (I.reesSectionsGradedHom hU) (I.reesSectionsGradedHom_irrelevant hU) :=
    Proj.mapIso_hom _ _ _ _
  have : IsIso (Proj.map (I.reesSectionsGradedHom hU) (I.reesSectionsGradedHom_irrelevant hU)) :=
    heU ▸ Iso.isIso_hom (I.reesChartIso hU)
  rw [← imageIdealSheaf_affineBlowupTwistingOneToUnit, affineBlowupTwistingOneToUnit_def]
  refine comap_twistingOneToUnit_imageIdealSheaf _ (I.isShiftDown_reesSectionsShiftDown hU)
    (isShiftDown_reesShiftDown (X.presheaf.obj (op U)) (I.ideal ⟨U, hU⟩))
    (I.reesSectionsGradedHom hU) (I.reesSectionsGradedHom_irrelevant hU) (fun a ↦ ?_)
    (Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top _
      (CommMon.isGeneratedInDegreeOne_iff.mp I.isGeneratedInDegreeOne_reesAlgebra U hU))
  exact (I.reesAlgebraSectionsEquiv hU).apply_symm_apply _

private lemma comap_blowupToBase_reesChart (U : X.AffineZariskiSite) :
    ((I.comap I.blowupToBase).comap (I.reesAlgebra.obj.relativeProjCover.f U)).comap
        (Proj.map (I.reesSectionsGradedHom U.2) (I.reesSectionsGradedHom_irrelevant U.2)) =
      affineBlowupExceptionalIdeal (X.presheaf.obj (op U.toOpens)) (I.ideal ⟨U.toOpens, U.2⟩) := by
  have hcomp :
      Proj.map (I.reesSectionsGradedHom U.2) (I.reesSectionsGradedHom_irrelevant U.2) ≫
          I.reesAlgebra.obj.relativeProjCover.f U ≫ I.blowupToBase =
        Proj.toSpecCoeff (reesAlgebra.grade (I.ideal ⟨U.toOpens, U.2⟩)) ≫ U.2.fromSpec :=
    (congrArg (Proj.map (I.reesSectionsGradedHom U.2) (I.reesSectionsGradedHom_irrelevant U.2) ≫ ·)
        (I.reesAlgebra.obj.relativeProjCover_f_relativeProjToBase U)).trans <|
      (Category.assoc _ _ _).symm.trans <|
        congrArg (· ≫ U.2.fromSpec)
          (Proj.map_toSpecCoeff _ (I.reesSectionsGradedHom U.2)
            (I.reesSectionsGradedHom_irrelevant U.2) (I.reesSectionsGradedHom_algebraMap U.2))
  refine (congrArg (·.comap (Proj.map (I.reesSectionsGradedHom U.2)
      (I.reesSectionsGradedHom_irrelevant U.2)))
      (Scheme.IdealSheafData.comap_comp I
        (I.reesAlgebra.obj.relativeProjCover.f U) I.blowupToBase).symm).trans ?_
  refine (Scheme.IdealSheafData.comap_comp I
      (Proj.map (I.reesSectionsGradedHom U.2) (I.reesSectionsGradedHom_irrelevant U.2))
      (I.reesAlgebra.obj.relativeProjCover.f U ≫ I.blowupToBase)).symm.trans ?_
  rw [hcomp, Scheme.IdealSheafData.comap_comp, I.comap_fromSpec_eq_ofIdealTop U.2,
    toSpecCoeff_reesAlgebra, affineBlowupExceptionalIdeal_def]
  rfl

private lemma imageIdealSheaf_blowupTwistingOneToUnit_chart (U : X.AffineZariskiSite) :
    I.blowupTwistingOneToUnit.imageIdealSheaf.comap (I.reesAlgebra.obj.relativeProjCover.f U) =
      (I.comap I.blowupToBase).comap (I.reesAlgebra.obj.relativeProjCover.f U) := by
  rw [I.imageIdealSheaf_blowupTwistingOneToUnit_chart_step1 U]
  have h := (I.comap_reesSectionsShiftDown_imageIdealSheaf U.2).trans
    (I.comap_blowupToBase_reesChart U).symm
  have heU : (I.reesChartIso U.2).hom =
      Proj.map (I.reesSectionsGradedHom U.2) (I.reesSectionsGradedHom_irrelevant U.2) :=
    Proj.mapIso_hom _ _ _ _
  have hcancel (K : (Proj (I.reesAlgebra.obj.gradedSectionsGrading U.toOpens)).IdealSheafData) :
      (K.comap (I.reesChartIso U.2).hom).comap (I.reesChartIso U.2).inv = K := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  rw [← heU] at h
  exact (hcancel _).symm.trans
    ((congrArg (fun K ↦ K.comap (I.reesChartIso U.2).inv) h).trans (hcancel _))

/-- The image ideal sheaf of `blowupTwistingOneToUnit` is the exceptional ideal sheaf
`I.comap I.blowupToBase`. -/
@[simp, grind =]
theorem imageIdealSheaf_blowupTwistingOneToUnit :
    I.blowupTwistingOneToUnit.imageIdealSheaf = I.comap I.blowupToBase :=
  Scheme.IdealSheafData.ext_of_comap_openCover I.reesAlgebra.obj.relativeProjCover
    fun U ↦ I.imageIdealSheaf_blowupTwistingOneToUnit_chart U

/-- **Exceptional ideal sheaf and relative Serre twisting sheaf isomorphism.** For any scheme `X`
and quasi-coherent ideal sheaf `I : X.IdealSheafData`, there is a canonical `𝒪_{Bl_I X}`-module
isomorphism `(I.comap I.blowupToBase).sheaf ≅ I.reesAlgebra.obj.relativeProjTwistingSheaf 1`. -/
@[expose]
def exceptionalSheafIsoTwistingOne :
    (I.comap I.blowupToBase).sheaf ≅ I.reesAlgebra.obj.relativeProjTwistingSheaf 1 :=
  eqToIso (congrArg Scheme.IdealSheafData.sheaf I.imageIdealSheaf_blowupTwistingOneToUnit.symm) ≪≫
    I.blowupTwistingOneToUnit.imageIdealSheafIso.symm

/-- Definitional unfolding of `exceptionalSheafIsoTwistingOne`. -/
theorem exceptionalSheafIsoTwistingOne_def :
    I.exceptionalSheafIsoTwistingOne =
      eqToIso (congrArg Scheme.IdealSheafData.sheaf
          I.imageIdealSheaf_blowupTwistingOneToUnit.symm) ≪≫
        I.blowupTwistingOneToUnit.imageIdealSheafIso.symm :=
  rfl

/-- Composing `I.exceptionalSheafIsoTwistingOne.inv` with the exceptional ideal inclusion recovers
`I.blowupTwistingOneToUnit`. -/
@[simp]
theorem exceptionalSheafIsoTwistingOne_inv_sheafι :
    I.exceptionalSheafIsoTwistingOne.inv ≫ (I.comap I.blowupToBase).sheafι =
      I.blowupTwistingOneToUnit :=
  eqToIso_inv_sheafι I.blowupTwistingOneToUnit I.imageIdealSheaf_blowupTwistingOneToUnit

/-- Composing `I.exceptionalSheafIsoTwistingOne.hom` with `I.blowupTwistingOneToUnit` recovers the
canonical ideal inclusion `(I.comap I.blowupToBase).sheafι`. -/
@[simp]
theorem exceptionalSheafIsoTwistingOne_hom_blowupTwistingOneToUnit :
    I.exceptionalSheafIsoTwistingOne.hom ≫ I.blowupTwistingOneToUnit =
      (I.comap I.blowupToBase).sheafι :=
  eqToIso_hom_comp I.blowupTwistingOneToUnit I.imageIdealSheaf_blowupTwistingOneToUnit

/-- The exceptional ideal sheaf `(I.comap I.blowupToBase).sheaf` on `Bl_I X` is invertible. -/
instance instIsInvertibleComapBlowupToBaseSheaf :
    TauCeti.SheafOfModules.IsInvertible
      (R := I.blowup.ringCatSheaf) (I.comap I.blowupToBase).sheaf :=
  I.isEffectiveCartier_comap_blowupToBase.isInvertible_sheaf

/-- Every relative Serre twisting sheaf `𝒪_{Bl_I X}(n)` on `Bl_I X` is invertible. -/
instance instIsInvertibleBlowupTwistingSheaf (n : ℤ) :
    TauCeti.SheafOfModules.IsInvertible
      (R := I.blowup.ringCatSheaf) (I.reesAlgebra.obj.relativeProjTwistingSheaf n) :=
  I.reesAlgebra.obj.isInvertible_relativeProjTwistingSheaf I.isGeneratedInDegreeOne_reesAlgebra n

/-- The relative Serre twisting sheaf `𝒪_{Bl_I X}(n)` packaged as an invertible sheaf on
`Bl_I X`. -/
@[expose]
def blowupTwistingInvertibleSheaf (n : ℤ) : InvertibleSheaf I.blowup :=
  ⟨I.reesAlgebra.obj.relativeProjTwistingSheaf n, I.instIsInvertibleBlowupTwistingSheaf n⟩

/-- Definitional unfolding of `blowupTwistingInvertibleSheaf`. -/
theorem blowupTwistingInvertibleSheaf_def (n : ℤ) :
    I.blowupTwistingInvertibleSheaf n =
      ⟨I.reesAlgebra.obj.relativeProjTwistingSheaf n, I.instIsInvertibleBlowupTwistingSheaf n⟩ :=
  rfl

/-- The underlying module of `I.blowupTwistingInvertibleSheaf n` is `𝒪_{Bl_I X}(n)`. -/
@[simp, grind =]
theorem blowupTwistingInvertibleSheaf_obj (n : ℤ) :
    (I.blowupTwistingInvertibleSheaf n).obj = I.reesAlgebra.obj.relativeProjTwistingSheaf n :=
  rfl

/-- In `Pic(Bl_I X)`, `[𝒪_{Bl_I X}(1)] = [𝒪_{Bl_I X}(-E)]`. -/
@[simp, grind =]
theorem lineBundleClass_blowupTwistingOne :
    LineBundleClass.mk (I.blowupTwistingInvertibleSheaf 1) =
      LineBundleClass.mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf := by
  rw [LineBundleClass.mk_eq_mk_iff, blowupTwistingInvertibleSheaf_obj,
    IsEffectiveCartier.toInvertibleSheaf_obj]
  exact ⟨I.exceptionalSheafIsoTwistingOne.symm⟩

/-- In `Pic(Bl_I X)`, `[𝒪_{Bl_I X}(n)] = [𝒪_{Bl_I X}(-E)] ^ n` for every `n : ℤ`. -/
theorem lineBundleClass_blowupTwisting_eq_zpow_ideal (n : ℤ) :
    LineBundleClass.mk (I.blowupTwistingInvertibleSheaf n) =
      LineBundleClass.mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf ^ n := by
  have hz := I.reesAlgebra.obj.lineBundleClass_relativeProjTwistingSheaf_eq_zpow
    I.isGeneratedInDegreeOne_reesAlgebra n
  exact hz.trans (congrArg (· ^ n) I.lineBundleClass_blowupTwistingOne)

/-- In `Pic(Bl_I X)`, `[𝒪_{Bl_I X}(E)] = [𝒪_{Bl_I X}(-1)]`. -/
theorem lineBundleClass_blowupDivisorLineBundle :
    LineBundleClass.mk I.isEffectiveCartier_comap_blowupToBase.divisorLineBundle =
      LineBundleClass.mk (I.blowupTwistingInvertibleSheaf (-1)) := by
  rw [IsEffectiveCartier.mk_divisorLineBundle,
    I.lineBundleClass_blowupTwisting_eq_zpow_ideal (-1), zpow_neg_one]

/-- In `Pic(Bl_I X)`, `[𝒪_{Bl_I X}(n)] = [𝒪_{Bl_I X}(E)] ^ (-n)` for every `n : ℤ`. -/
theorem lineBundleClass_blowupTwisting_eq_zpow_divisor (n : ℤ) :
    LineBundleClass.mk (I.blowupTwistingInvertibleSheaf n) =
      LineBundleClass.mk I.isEffectiveCartier_comap_blowupToBase.divisorLineBundle ^ (-n) := by
  rw [IsEffectiveCartier.mk_divisorLineBundle, inv_zpow', neg_neg]
  exact I.lineBundleClass_blowupTwisting_eq_zpow_ideal n

end GlobalBlowup

end AlgebraicGeometry.Scheme.IdealSheafData

end
