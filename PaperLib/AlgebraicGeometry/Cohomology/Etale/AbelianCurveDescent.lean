/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.AbelianCurveCover

import Mathlib.FieldTheory.PrimitiveElement
import PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison.KummerPicardTorsion
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.Birational.AlgHom
import TauCeti.AlgebraicGeometry.Birational.RationalMap
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
import TauCeti.AlgebraicGeometry.Geometrically.FunctionField
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.SeparablyGenerated

/-!
# Base-Change Towers and Finite-Field Descent of Generating Curve Covers

This module provides the base-change and finite-field descent infrastructure for abelian varieties
over finite fields under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Base-change tower projections**: defines `bcProj A L : A_L ⟶ A` and
  `bcTowerProj A L Ω : A_Ω ⟶ A_L` together with their pullback squares (`isPullback_bcProj`,
  `isPullback_bcTowerProj`).
* **Geometric curve function fields**: identifies
  `(C'.functionField ⊗[k₁] Ω) ≃ₐ[Ω] C'_Ω.functionField`
  for any smooth proper geometrically integral curve `C'` over a finite field `k₁` and any
  algebraically closed algebraic extension `Ω / k₁` (`tensorToBaseChangeFunctionField`).
* **Finite-field curve descent**: descends any finite generating smooth curve family on `A_Ω`
  (`k` finite, `Ω = AlgebraicClosure k`, `1 ≤ A.dim`) to a common finite intermediate field
  `k' / k`, preserving injectivity of `V_ℓ(PrimitiveLineBundle A_Ω) → ∏ᵢ V_ℓ(Pic⁰(Dᵢ,Ω))`
  (`exists_finiteExtension_generating_smooth_curve_family`).

## References
* A. Weil, *Variétés abéliennes et courbes algébriques*, Hermann, Paris (1948).
* S. Lang, *Abelian Varieties*, Interscience, New York (1959), Ch. VII.
* D. Mumford, *Abelian Varieties*, Oxford Univ. Press (1970), §19.
* J. S. Milne, *Abelian Varieties*, *Arithmetic Geometry*, Springer (1986), Ch. V, §19.
-/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Polynomial Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety PaperLib
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison
open scoped BigOperators TensorProduct IntermediateField nonZeroDivisors

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale
universe u
section FiniteFieldDescent
private def bcOverIso {K : Type u} [Field K] (A : AbelianVariety K) (L : Type u)
    [Field L] [Algebra K L] : (A.baseChange L).toOver ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj A.toOver :=
  eqToIso (baseChange_toOver A L)
/-- Canonical base-change projection `(A.baseChange L).toScheme ⟶ A.toScheme`. -/
def bcProj {K : Type u} [Field K] (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    (A.baseChange L).toScheme ⟶ A.toScheme :=
  (bcOverIso A L).hom.left ≫
    pullback.fst A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L)))
/-- Commutativity of `bcProj A L` with the structure morphisms to `Spec K` and `Spec L`. -/
@[reassoc (attr := simp)]
theorem bcProj_comp_toOver {K : Type u} [Field K] (A : AbelianVariety K) (L : Type u)
    [Field L] [Algebra K L] : bcProj A L ≫ A.toOver.hom =
      (A.baseChange L).toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
  dsimp only [bcProj]; rw [Category.assoc, pullback.condition]
  have hw : (bcOverIso A L).hom.left ≫ pullback.snd A.toOver.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) = (A.baseChange L).toOver.hom :=
    (bcOverIso A L).hom.w
  rw [reassoc_of% hw]
/-- The base-change projection `bcProj A L` fits into a canonical pullback square. -/
theorem isPullback_bcProj {K : Type u} [Field K] (A : AbelianVariety K) (L : Type u)
    [Field L] [Algebra K L] : IsPullback (bcProj A L) (A.baseChange L).toOver.hom A.toOver.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  refine (IsPullback.of_hasPullback A.toOver.hom
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))).of_iso
    ((Over.forget _).mapIso (bcOverIso A L).symm) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ (by simp) (by simp)
  · dsimp only [bcProj, Functor.mapIso_hom, Over.forget_map, Iso.symm_hom, Iso.refl_hom]
    have hinv : (bcOverIso A L).inv.left ≫ (bcOverIso A L).hom.left = 𝟙 _ :=
      congrArg Over.Hom.left (bcOverIso A L).inv_hom_id
    rw [← Category.assoc, hinv]; simp
  · dsimp only [Functor.mapIso_hom, Over.forget_map, Iso.symm_hom, Iso.refl_hom]
    have hw : (bcOverIso A L).inv.left ≫ (A.baseChange L).toOver.hom =
        pullback.snd A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
      (bcOverIso A L).inv.w
    rw [Category.comp_id, hw]
/-- Naturality of `bcProj A L` with respect to abelian-variety endomorphisms. -/
theorem hom_baseChange_comp_bcProj {K L : Type u} [Field K] [Field L] [Algebra K L]
    (A : AbelianVariety K) (f : A ⟶ A) :
    Hom.toSchemeHom (Hom.baseChange f L) ≫ bcProj A L = bcProj A L ≫ Hom.toSchemeHom f := by
  have hinv : (eqToHom (baseChange_toOver A L).symm).left ≫ (bcOverIso A L).hom.left = 𝟙 _ :=
    congrArg Over.Hom.left (bcOverIso A L).inv_hom_id
  rw [Hom.toSchemeHom_baseChange, bcProj, Over.comp_left, Over.comp_left, Category.assoc,
    Category.assoc, reassoc_of% hinv, Category.assoc]
  exact congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)
/-- Canonical tower projection `(A.baseChange Ω).toScheme ⟶ (A.baseChange L).toScheme`. -/
def bcTowerProj {K : Type u} [Field K] (A : AbelianVariety K) (L Ω : Type u)
    [Field L] [Field Ω] [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] :
    (A.baseChange Ω).toScheme ⟶ (A.baseChange L).toScheme :=
  pullback.lift (bcProj A Ω)
    ((A.baseChange Ω).toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap L Ω)))
    (by rw [bcProj_comp_toOver, Category.assoc, ← Spec.map_comp]
        congr 2; ext x; exact IsScalarTower.algebraMap_apply K L Ω x) ≫
    (bcOverIso A L).inv.left

/-- Compatibility of `bcTowerProj A L Ω` with `bcProj A L` and `bcProj A Ω`. -/
@[reassoc (attr := simp)]
theorem bcTowerProj_comp_proj {K : Type u} [Field K] (A : AbelianVariety K) (L Ω : Type u)
    [Field L] [Field Ω] [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] :
    bcTowerProj A L Ω ≫ bcProj A L = bcProj A Ω := by
  have hinv : (bcOverIso A L).inv.left ≫ (bcOverIso A L).hom.left = 𝟙 _ :=
    congrArg Over.Hom.left (bcOverIso A L).inv_hom_id
  change (pullback.lift _ _ _ ≫ (bcOverIso A L).inv.left) ≫
    ((bcOverIso A L).hom.left ≫ pullback.fst _ _) = _
  rw [Category.assoc, reassoc_of% hinv, pullback.lift_fst]

/-- Commutativity of `bcTowerProj A L Ω` with the structure morphisms to `Spec L` and `Spec Ω`. -/
@[reassoc (attr := simp)]
theorem bcTowerProj_comp_toOver {K : Type u} [Field K] (A : AbelianVariety K) (L Ω : Type u)
    [Field L] [Field Ω] [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] :
    bcTowerProj A L Ω ≫ (A.baseChange L).toOver.hom =
      (A.baseChange Ω).toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap L Ω)) := by
  dsimp only [bcTowerProj]; rw [Category.assoc, (bcOverIso A L).inv.w]
  exact pullback.lift_snd _ _ _

/-- The tower projection `bcTowerProj A L Ω` fits into a canonical pullback square. -/
theorem isPullback_bcTowerProj {K : Type u} [Field K] (A : AbelianVariety K) (L Ω : Type u)
    [Field L] [Field Ω] [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] :
    IsPullback (bcTowerProj A L Ω) (A.baseChange Ω).toOver.hom
      (A.baseChange L).toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap L Ω))) := by
  have hbig : IsPullback (bcTowerProj A L Ω ≫ bcProj A L) (A.baseChange Ω).toOver.hom
      A.toOver.hom
      (Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
    rw [bcTowerProj_comp_proj, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom (algebraMap K L) ≫ CommRingCat.ofHom (algebraMap L Ω) =
        CommRingCat.ofHom (algebraMap K Ω) := by
      ext x; exact (IsScalarTower.algebraMap_apply K L Ω x).symm
    rw [hcomp]; exact isPullback_bcProj A Ω
  exact hbig.of_right (bcTowerProj_comp_toOver A L Ω) (isPullback_bcProj A L)
private def bcTowerLift {K L Ω : Type u} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    (A : AbelianVariety K) {X : Scheme.{u}} [X.Over (Spec (.of L))]
    (g : X ⟶ (A.baseChange L).toScheme) (hg : g.IsOver (Spec (.of L))) :
    pullback (X ↘ Spec (.of L)) (Spec.map (CommRingCat.ofHom (algebraMap L Ω))) ⟶
      (A.baseChange Ω).toScheme :=
  (isPullback_bcTowerProj A L Ω).lift (pullback.fst _ _ ≫ g) (pullback.snd _ _) <| by
    rw [Category.assoc]
    exact (congrArg (pullback.fst _ _ ≫ ·) hg.comp_over).trans pullback.condition
private lemma connectedSpace_of_ringEquiv_field {L : Type u} [Field L] {Z : Scheme.{u}}
    (e : L ≃+* Γ(Z, ⊤)) : ConnectedSpace Z := by
  have hne : Nonempty Z := by
    by_contra h; rw [not_nonempty_iff] at h
    have _ : Subsingleton Γ(Z, ⊤) := (show (⊤ : Z.Opens) = ⊥ by ext x; exact (h.false x).elim) ▸
      inferInstance
    exact zero_ne_one (e.injective (Subsingleton.elim _ _))
  refine { toPreconnectedSpace := ⟨fun U V hU hV hUV hUne hVne ↦ ?_⟩, toNonempty := hne }
  by_contra hdisj; rw [Set.not_nonempty_iff_eq_empty, Set.univ_inter] at hdisj
  rw [Set.univ_inter] at hUne hVne
  let U' : Z.Opens := ⟨U, hU⟩; let V' : Z.Opens := ⟨V, hV⟩
  let cov : Bool → Z.Opens := fun b ↦ if b then U' else V'
  let sf : ∀ b : Bool, Γ(Z, cov b) := fun b ↦ match b with | true => 1 | false => 0
  have hUV_bot : U' ⊓ V' = ⊥ := by
    ext z; exact ⟨fun hz ↦ by change z ∈ U ∩ V at hz; rwa [hdisj] at hz, False.elim⟩
  have hcompat : TopCat.Presheaf.IsCompatible Z.sheaf.1 cov sf := fun i j ↦ by
    cases i <;> cases j <;> try rfl
    · have _ : Subsingleton (Z.sheaf.obj.obj (op (cov false ⊓ cov true))) := by
        change Subsingleton Γ(Z, V' ⊓ U'); rw [inf_comm, hUV_bot]; infer_instance
      exact Subsingleton.elim _ _
    · have _ : Subsingleton (Z.sheaf.obj.obj (op (cov true ⊓ cov false))) := by
        change Subsingleton Γ(Z, U' ⊓ V'); rw [hUV_bot]; infer_instance
      exact Subsingleton.elim _ _
  obtain ⟨s, hs_spec, hs_uniq⟩ := Z.sheaf.existsUnique_gluing' cov ⊤ (fun _ ↦ homOfLE le_top)
    (fun z _ ↦ (hUV (Set.mem_univ z)).elim (fun h ↦ Opens.mem_iSup.mpr ⟨true, h⟩)
      (fun h ↦ Opens.mem_iSup.mpr ⟨false, h⟩)) sf hcompat
  let s' : Γ(Z, ⊤) := s
  have hs_t : (Z.presheaf.map (homOfLE le_top : U' ⟶ ⊤).op).hom s' = 1 := hs_spec true
  have hs_f : (Z.presheaf.map (homOfLE le_top : V' ⟶ ⊤).op).hom s' = 0 := hs_spec false
  have hs_idem : s' * s' = s' := hs_uniq (s' * s') fun b ↦ by
    cases b <;> [ (change (Z.presheaf.map (homOfLE le_top : V' ⟶ ⊤).op).hom (s' * s') = 0
                   rw [map_mul, hs_f, mul_zero]);
                  (change (Z.presheaf.map (homOfLE le_top : U' ⟶ ⊤).op).hom (s' * s') = 1
                   rw [map_mul, hs_t, mul_one]) ]
  have hs_ne0 : s' ≠ 0 := fun h0 ↦ let ⟨u, hu⟩ := hUne
    one_ne_zero <| by
      have h1 : (1 : Γ(Z, U')) = 0 := by rw [← hs_t, h0, map_zero]
      have hg := congrArg (fun a ↦ (Z.presheaf.germ U' u hu).hom a) h1
      rwa [map_one, map_zero] at hg
  have hs_ne1 : s' ≠ 1 := fun h1 ↦ let ⟨v, hv⟩ := hVne
    zero_ne_one <| by
      have h0 : (0 : Γ(Z, V')) = 1 := by rw [← hs_f, h1, map_one]
      have hg := congrArg (fun a ↦ (Z.presheaf.germ V' v hv).hom a) h0
      rwa [map_zero, map_one] at hg
  rcases mul_eq_zero.mp (show e.symm s' * (e.symm s' - 1) = 0 by
      rw [mul_sub, mul_one, ← map_mul, hs_idem, sub_self]) with h0 | h1
  · exact hs_ne0 (e.symm.injective (h0.trans (map_zero e.symm).symm))
  · exact hs_ne1 (e.symm.injective ((sub_eq_zero.mp h1).trans (map_one e.symm).symm))
private lemma geometricallyConnected_of_appTop_bijective {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] (hbij : Function.Bijective f.appTop) :
    GeometricallyConnected f := by
  constructor; intro L _ y Z fst snd H
  have _ : Flat y := by
    have hy : y = Spec.map (Scheme.Spec.preimage y).unop := (Scheme.Spec.map_preimage y).symm
    rw [hy, Flat.SpecMap_iff]
    let _ : Algebra k L := (Scheme.Spec.preimage y).unop.hom.toAlgebra
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have _ : CompactSpace Y := compactSpace_of_universallyClosed f
  have _ : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated f
  have hpush : IsPushout f.appTop y.appTop fst.appTop snd.appTop := by
    have h := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H (US := ⊤) (UT := ⊤) (UX := ⊤)
      (UY := ⊤) (by simp) (by simp) (by simp) (isAffineOpen_top _) (isAffineOpen_top _)
      isCompact_univ isQuasiSeparated_univ
    have happ {A B : Scheme.{u}} (i : A ⟶ B) : i.appLE ⊤ ⊤ (by simp) = i.appTop := i.appLE_eq_app
    simpa only [happ] using (isIso_pushoutSection_iff _ _ _ _).mp h
  have _ : IsIso f.appTop := (ConcreteCategory.isIso_iff_bijective f.appTop).mpr hbij
  have _ : IsIso snd.appTop := hpush.isIso_inr_of_isIso
  exact connectedSpace_of_ringEquiv_field ((Scheme.ΓSpecIso (.of L)).symm.commRingCatIsoToRingEquiv
    |>.trans (asIso snd.appTop).commRingCatIsoToRingEquiv)
private lemma exists_poly_div_of_mem_adjoin_simple {K E : Type*} [Field K] [Field E] [Algebra K E]
    (x : E) {z : E} (hz : z ∈ K⟮x⟯) :
    ∃ p q : Polynomial K, Polynomial.aeval x q ≠ 0 ∧
      z = Polynomial.aeval x p / Polynomial.aeval x q := by
  classical
  let S : IntermediateField K E :=
    { carrier := {w | ∃ p q : Polynomial K, Polynomial.aeval x q ≠ 0 ∧
        w = Polynomial.aeval x p / Polynomial.aeval x q},
      mul_mem' := fun ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩ ↦ ⟨p₁ * p₂, q₁ * q₂,
        by rw [map_mul]; exact mul_ne_zero hq₁ hq₂,
        by rw [h₁, h₂, map_mul, map_mul, div_mul_div_comm]⟩,
      one_mem' := ⟨1, 1, by simp, by simp⟩,
      add_mem' := fun ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩ ↦ ⟨p₁ * q₂ + q₁ * p₂, q₁ * q₂,
        by rw [map_mul]; exact mul_ne_zero hq₁ hq₂,
        by rw [h₁, h₂, map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq₁ hq₂]⟩,
      zero_mem' := ⟨0, 1, by simp, by simp⟩,
      inv_mem' := fun _ ⟨p, q, hq, h⟩ ↦ if hp : Polynomial.aeval x p = 0 then
        ⟨0, 1, by simp, by rw [h, hp, zero_div, inv_zero, map_zero, map_one, zero_div]⟩
        else ⟨q, p, hp, by rw [h, inv_div]⟩,
      algebraMap_mem' := fun c ↦ ⟨Polynomial.C c, 1, by simp, by simp⟩ }
  exact (IntermediateField.adjoin_le_iff.mpr fun t ht ↦ by
    rw [Set.mem_singleton_iff.mp ht]; exact ⟨Polynomial.X, 1, by simp, by simp⟩ : K⟮x⟯ ≤ S) hz
private lemma exists_finset_mem_adjoin_simple {K E : Type*} [Field K] [Field E] [Algebra K E]
    (x : E) {z : E} (hz : z ∈ K⟮x⟯) :
    ∃ T : Finset K, ∀ (k₀ : Subfield K), (T : Set K) ⊆ k₀ →
      z ∈ Subfield.closure (algebraMap K E '' (k₀ : Set K) ∪ {x}) := by
  classical
  obtain ⟨p, q, _, rfl⟩ := exists_poly_div_of_mem_adjoin_simple x hz
  let T : Finset K := p.support.image p.coeff ∪ q.support.image q.coeff
  refine ⟨T, fun k₀ hT ↦ ?_⟩
  let S := Subfield.closure (algebraMap K E '' (k₀ : Set K) ∪ {x})
  have hmem (r : Polynomial K) (hr : r.support.image r.coeff ⊆ T) : Polynomial.aeval x r ∈ S := by
    rw [Polynomial.aeval_eq_sum_range]; refine Subfield.sum_mem S fun n _ ↦ ?_
    by_cases h0 : r.coeff n = 0
    · rw [h0, zero_smul]; exact S.zero_mem
    · rw [Algebra.smul_def]
      exact Subfield.mul_mem S (Subfield.subset_closure (Or.inl ⟨r.coeff n,
        hT (Finset.mem_coe.mpr (hr (Finset.mem_image_of_mem _
          (Polynomial.mem_support_iff.mpr h0)))), rfl⟩))
        (Subfield.pow_mem S (Subfield.subset_closure (Or.inr rfl)) n)
  exact Subfield.div_mem S (hmem p Finset.subset_union_left) (hmem q Finset.subset_union_right)
private lemma appLE_germToFunctionField_ff {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] (U : Y.Opens) [Nonempty U] (V : X.Opens) [Nonempty V]
    (h : V ≤ f ⁻¹ᵁ U) (s : Γ(Y, U)) :
    f.functionFieldMap (Y.germToFunctionField U s) = X.germToFunctionField V (f.appLE U V h s) := by
  have h1 := congrArg (fun g : Γ(Y, U) ⟶ X.functionField ↦ g s)
    (f.germToFunctionField_functionFieldMap U)
  exact (h1 : _).trans (congrArg (fun g : Γ(X, f ⁻¹ᵁ U) ⟶ X.functionField ↦ g (f.app U s))
    (X.presheaf.germ_res (homOfLE h) (genericPoint X) _)).symm
private lemma functionFieldMap_congr {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {f g : X ⟶ Y} [IsDominant f] [IsDominant g] (h : f = g) :
    f.functionFieldMap = g.functionFieldMap := by subst h; rfl
private lemma isField_tensor_algClosure (k₁ Ω : Type u) [Field k₁] [Finite k₁] [Field Ω]
    [IsAlgClosed Ω] [Algebra k₁ Ω] [Algebra.IsAlgebraic k₁ Ω]
    {F : Type u} [Field F] [Algebra k₁ F] (hF : IsFunctionField k₁ F)
    (hex : IsIntegrallyClosedIn k₁ F) : IsField (F ⊗[k₁] Ω) := by
  have _ : IsAlgClosure k₁ Ω := ⟨inferInstance, inferInstance⟩
  let eT := Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[k₁] F)
    (IsAlgClosure.equiv k₁ (AlgebraicClosure k₁) Ω)
  let j := RingEquiv.ofBijective (algebraMap (F ⊗[k₁] AlgebraicClosure k₁)
    (GeomFunctionField k₁ F hF hex)) (algebraMap_tensor_geomFunctionField_bijective hF hex)
  exact (j.symm.trans eT.toRingEquiv).symm.toMulEquiv.isField
    (Field.toIsField (GeomFunctionField k₁ F hF hex))

/-- Base-change function-field identification `(C'.functionField ⊗[k₁] Ω) ≃ₐ[Ω] C'_Ω.functionField`
for any smooth proper geometrically integral curve `C' / k₁` (`k₁` finite) and algebraically closed
algebraic extension `Ω / k₁`. -/
def tensorToBaseChangeFunctionField (k₁ Ω : Type u) [Field k₁] [Finite k₁]
    [Field Ω] [IsAlgClosed Ω] [Algebra k₁ Ω] [Algebra.IsAlgebraic k₁ Ω]
    (C' : Scheme.{u}) [C'.Over (Spec (.of k₁))] [IsProper (C' ↘ Spec (.of k₁))]
    [SmoothOfRelativeDimension 1 (C' ↘ Spec (.of k₁))]
    [GeometricallyIntegral (C' ↘ Spec (.of k₁))] :
    let s₁ := Spec.map (CommRingCat.ofHom (algebraMap k₁ Ω))
    let C'Ω : Scheme.{u} := pullback (C' ↘ Spec (.of k₁)) s₁
    let _ : C'Ω.Over (Spec (.of Ω)) := ⟨pullback.snd _ _⟩
    let _ : IsIntegral C' := GeometricallyIntegral.isIntegral_of_subsingleton (C' ↘ Spec (.of k₁))
    let _ : IsIntegral C'Ω :=
      pullback_of_geometrically GeometricallyIntegral.geometrically_isIntegral Ω s₁
    let _ := Algebra.TensorProduct.rightAlgebra (R := k₁) (A := C'.functionField) (B := Ω)
    (C'.functionField ⊗[k₁] Ω) ≃ₐ[Ω] C'Ω.functionField := by
  intro s₁ C'Ω _ _ _ _
  have _ : Smooth (C' ↘ Spec (.of k₁)) := SmoothOfRelativeDimension.smooth 1 (C' ↘ Spec (.of k₁))
  have _ : C'.IsCurveOver k₁ := Scheme.IsCurveOver.of_smooth k₁ C'
  have hF : IsFunctionField k₁ C'.functionField := Scheme.IsCurveOver.isFunctionField (k := k₁)
  have hex : IsIntegrallyClosedIn k₁ C'.functionField :=
    isIntegrallyClosedIn_functionField_of_geometricallyIntegral
  let _ : Field (C'.functionField ⊗[k₁] Ω) := (isField_tensor_algClosure k₁ Ω hF hex).toField
  have _ : Surjective s₁ := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint Ω, Subsingleton.elim _ _⟩⟩
  have _ : IsDominant (pullback.fst (C' ↘ Spec (.of k₁)) s₁) :=
    ⟨(MorphismProperty.of_isPullback (P := @Surjective)
      (IsPullback.of_hasPullback _ _).flip inferInstance).surj.denseRange⟩
  let _ : Algebra k₁ C'Ω.functionField :=
    ((algebraMap Ω C'Ω.functionField).comp (algebraMap k₁ Ω)).toAlgebra
  have _ : IsScalarTower k₁ Ω C'Ω.functionField := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let φ_fst : C'.functionField →ₐ[k₁] C'Ω.functionField :=
    { (pullback.fst (C' ↘ Spec (.of k₁)) s₁).functionFieldMap.hom with
      commutes' := fun c ↦ by
        have hcond : pullback.fst (C' ↘ Spec (.of k₁)) s₁ ≫ (C' ↘ Spec (.of k₁)) =
            (C'Ω ↘ Spec (.of Ω)) ≫ s₁ := pullback.condition
        have hff := Scheme.Hom.functionFieldMap_comp (pullback.fst (C' ↘ Spec (.of k₁)) s₁)
          (C' ↘ Spec (.of k₁))
        have hff2 := Scheme.Hom.functionFieldMap_comp (C'Ω ↘ Spec (.of Ω)) s₁
        have hc : (C' ↘ Spec (.of k₁)).functionFieldMap.hom
            ((Spec (.of k₁)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of k₁)).inv c)) =
            algebraMap k₁ C'.functionField c := by
          rw [appLE_germToFunctionField_ff (C' ↘ Spec (.of k₁)) ⊤ ⊤ le_top,
            Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
            Scheme.baseRingToFunctionField_eq_comp_appLE k₁ C' ⊤]; rfl
        have hs_app : s₁.appLE ⊤ ⊤ le_top ((Scheme.ΓSpecIso (.of k₁)).inv c) =
            (Scheme.ΓSpecIso (.of Ω)).inv (algebraMap k₁ Ω c) :=
          (congrArg (fun g : CommRingCat.of k₁ ⟶ _ ↦ g c)
            (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k₁ Ω)))).symm
        have hc2 : (C'Ω ↘ Spec (.of Ω)).functionFieldMap.hom (s₁.functionFieldMap.hom
            ((Spec (.of k₁)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of k₁)).inv c))) =
            algebraMap Ω C'Ω.functionField (algebraMap k₁ Ω c) := by
          rw [appLE_germToFunctionField_ff s₁ ⊤ ⊤ le_top, hs_app,
            appLE_germToFunctionField_ff (C'Ω ↘ Spec (.of Ω)) ⊤ ⊤ le_top,
            Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
            Scheme.baseRingToFunctionField_eq_comp_appLE Ω C'Ω ⊤]; rfl
        change (pullback.fst (C' ↘ Spec (.of k₁)) s₁).functionFieldMap.hom
          (algebraMap k₁ C'.functionField c) = algebraMap Ω C'Ω.functionField (algebraMap k₁ Ω c)
        rw [← hc, ← CommRingCat.comp_apply, ← hff, functionFieldMap_congr hcond, hff2,
          CommRingCat.comp_apply, hc2] }
  let φ_T : (C'.functionField ⊗[k₁] Ω) →ₐ[Ω] C'Ω.functionField :=
    { (Algebra.TensorProduct.lift φ_fst (IsScalarTower.toAlgHom k₁ Ω C'Ω.functionField)
        (fun _ _ ↦ Commute.all _ _)).toRingHom with
      commutes' := fun c ↦ by
        change Algebra.TensorProduct.lift _ _ _ ((1 : C'.functionField) ⊗ₜ[k₁] c) = _
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl }
  have hφ_surj : Function.Surjective φ_T := by
    obtain ⟨U, hU, hU_ne, _, _, _, hw⟩ := exists_affineOpen_isFractionRing (k := k₁) (X := C')
    let R := Γ(C', U) ⊗[k₁] Ω
    let ι : Spec (.of R) ⟶ C'Ω :=
      tensorProductChart (IsPullback.of_hasPullback (C' ↘ Spec (.of k₁)) s₁)
        (iA := hU.fromSpec) (iB := 𝟙 (Spec (.of Ω))) (iC := 𝟙 (Spec (.of k₁)))
        (by simpa using hw.symm) (by simp [s₁])
    have _ : IsOpenImmersion ι := inferInstance
    let incL : Spec (.of R) ⟶ Spec (.of Γ(C', U)) := Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom (R := k₁) (A := Γ(C', U)) (B := Ω)))
    have hι_fst : ι ≫ pullback.fst (C' ↘ Spec (.of k₁)) s₁ = incL ≫ hU.fromSpec :=
      tensorProductChart_fst _ _ _
    have hι_snd : ι ≫ (C'Ω ↘ Spec (.of Ω)) = Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := k₁) (A := Γ(C', U)) (B := Ω)).toRingHom) := by
      change ι ≫ pullback.snd (C' ↘ Spec (.of k₁)) s₁ = _; simp [ι]
    have _ : IsDomain R := (affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion ι)
    let V : C'Ω.Opens := ι ''ᵁ ⊤
    have hV : IsAffineOpen V := (isAffineOpen_top _).image_of_isOpenImmersion ι
    have _ : Nonempty V := ⟨⟨ι (Classical.arbitrary _), ⟨_, trivial, rfl⟩⟩⟩
    have _ := functionField_isFractionRing_of_isAffineOpen C'Ω V hV
    let θ := ((ι.appIso ⊤) ≪≫ Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
    have hι_θ (r : R) : ι.functionFieldMap (C'Ω.germToFunctionField V (θ r)) =
        (Spec (.of R)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R)).inv r) := by
      have hsub : ⊤ ≤ ι ⁻¹ᵁ V := (Scheme.Hom.preimage_image_eq ι ⊤).ge
      rw [appLE_germToFunctionField_ff ι V ⊤ hsub, ← Scheme.Hom.appIso_hom' ι ⊤]
      congr 1; change (ι.appIso ⊤).hom ((ι.appIso ⊤).inv ((Scheme.ΓSpecIso (.of R)).inv r)) = _
      rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
    have _ : IsDominant incL := by
      have _ : IsDominant (incL ≫ hU.fromSpec) := hι_fst ▸ inferInstance
      rw [isDominant_iff_genericPoint_eq]
      exact hU.fromSpec.isOpenEmbedding.injective <|
        (incL ≫ hU.fromSpec).genericPoint_eq_of_isDominant.trans
          hU.fromSpec.genericPoint_eq_of_isDominant.symm
    have hι_inl (a : Γ(C', U)) : C'Ω.germToFunctionField V (θ (a ⊗ₜ[k₁] 1)) =
        φ_fst (C'.germToFunctionField U a) := by
      apply ι.functionFieldMap.hom.injective; rw [hι_θ]
      have hcomp1 : ι.functionFieldMap ((pullback.fst (C' ↘ Spec (.of k₁)) s₁).functionFieldMap
            (C'.germToFunctionField U a)) =
          (ι ≫ pullback.fst (C' ↘ Spec (.of k₁)) s₁).functionFieldMap
            (C'.germToFunctionField U a) :=
        (congrArg (fun g : C'.functionField ⟶ _ ↦ g (C'.germToFunctionField U a))
          (Scheme.Hom.functionFieldMap_comp ι (pullback.fst (C' ↘ Spec (.of k₁)) s₁))).symm
      change _ = ι.functionFieldMap ((pullback.fst (C' ↘ Spec (.of k₁)) s₁).functionFieldMap
        (C'.germToFunctionField U a))
      rw [hcomp1, functionFieldMap_congr hι_fst, Scheme.Hom.functionFieldMap_comp,
        CommRingCat.comp_apply]
      have hsub : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U := fun x _ ↦
        show hU.fromSpec x ∈ (U : Set C') by rw [← hU.range_fromSpec]; exact ⟨x, rfl⟩
      have hfrom : hU.fromSpec.functionFieldMap (C'.germToFunctionField U a) =
          (Spec (.of Γ(C', U))).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of Γ(C', U))).inv a) := by
        rw [appLE_germToFunctionField_ff hU.fromSpec U ⊤ hsub]; congr 1
        have h1 : hU.fromSpec.appLE U ⊤ hsub = (Scheme.ΓSpecIso Γ(C', U)).inv := by
          rw [Scheme.Hom.appLE, hU.fromSpec_app_of_le U le_rfl]
          simp only [Category.assoc, ← Functor.map_comp, ← op_comp, homOfLE_comp]
          have htop : (Spec Γ(C', U)).presheaf.map
              (homOfLE (le_rfl : (⊤ : (Spec Γ(C', U)).Opens) ≤ ⊤)).op = 𝟙 _ :=
            (Spec Γ(C', U)).presheaf.map_id (Opposite.op ⊤)
          have hUid : C'.presheaf.map (homOfLE (le_rfl : U ≤ U)).op = 𝟙 _ :=
            C'.presheaf.map_id (Opposite.op U)
          rw [htop, hUid, Category.comp_id, Category.id_comp]
        exact congrArg (fun g : Γ(C', U) ⟶ _ ↦ g a) h1
      rw [hfrom, appLE_germToFunctionField_ff incL ⊤ ⊤ le_top]; congr 1
      exact congrArg (fun g : CommRingCat.of Γ(C', U) ⟶ _ ↦ g a) (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := k₁) (B := Ω))))
    have hι_inr (c : Ω) : C'Ω.germToFunctionField V (θ ((1 : Γ(C', U)) ⊗ₜ[k₁] c)) =
        algebraMap Ω C'Ω.functionField c := by
      apply ι.functionFieldMap.hom.injective; rw [hι_θ]
      have hbase : algebraMap Ω C'Ω.functionField c = (C'Ω ↘ Spec (.of Ω)).functionFieldMap
          ((Spec (.of Ω)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of Ω)).inv c)) := by
        rw [appLE_germToFunctionField_ff (C'Ω ↘ Spec (.of Ω)) ⊤ ⊤ le_top,
          Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
          Scheme.baseRingToFunctionField_eq_comp_appLE Ω C'Ω ⊤]; rfl
      have hcomp2 : ι.functionFieldMap ((C'Ω ↘ Spec (.of Ω)).functionFieldMap
            ((Spec (.of Ω)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of Ω)).inv c))) =
          (ι ≫ (C'Ω ↘ Spec (.of Ω))).functionFieldMap
            ((Spec (.of Ω)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of Ω)).inv c)) :=
        (congrArg (fun g : (Spec (.of Ω)).functionField ⟶ _ ↦ g _)
          (Scheme.Hom.functionFieldMap_comp ι (C'Ω ↘ Spec (.of Ω)))).symm
      rw [hbase]; change _ = ι.functionFieldMap ((C'Ω ↘ Spec (.of Ω)).functionFieldMap _)
      rw [hcomp2, functionFieldMap_congr hι_snd, appLE_germToFunctionField_ff _ ⊤ ⊤ le_top]; congr 1
      exact congrArg (fun g : CommRingCat.of Ω ⟶ _ ↦ g c) (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := k₁) (A := Γ(C', U)) (B := Ω)).toRingHom))
    have hV_mem (x : Γ(C'Ω, V)) : C'Ω.germToFunctionField V x ∈ φ_T.fieldRange := by
      obtain ⟨r, rfl⟩ := θ.surjective x
      induction r using TensorProduct.inductionOn with
      | tmul a c =>
        rw [show a ⊗ₜ[k₁] c = (a ⊗ₜ[k₁] (1 : Ω)) * ((1 : Γ(C', U)) ⊗ₜ[k₁] c) by simp,
          map_mul, map_mul, hι_inl a, hι_inr c]
        exact φ_T.fieldRange.mul_mem ⟨C'.germToFunctionField U a ⊗ₜ[k₁] 1, by simp [φ_T]⟩
          ⟨(1 : C'.functionField) ⊗ₜ[k₁] c, φ_T.commutes c⟩
      | add _ _ h₁ h₂ => rw [map_add, map_add]; exact φ_T.fieldRange.add_mem h₁ h₂
    intro z; obtain ⟨⟨a, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors Γ(C'Ω, V)) z
    have hd_ne : C'Ω.germToFunctionField V d.1 ≠ 0 := fun h0 ↦ (nonZeroDivisors.ne_zero d.2)
      ((IsFractionRing.injective Γ(C'Ω, V) C'Ω.functionField) (h0.trans (map_zero _).symm))
    rw [eq_div_of_mul_eq hd_ne hd]; exact φ_T.fieldRange.div_mem (hV_mem a) (hV_mem d.1)
  exact AlgEquiv.ofBijective φ_T ⟨φ_T.toRingHom.injective, hφ_surj⟩

/-- Value of `tensorToBaseChangeFunctionField` on pure tensors `z ⊗ₜ 1`. -/
@[simp] theorem tensorToBaseChangeFunctionField_tmul_one (k₁ Ω : Type u) [Field k₁] [Finite k₁]
    [Field Ω] [IsAlgClosed Ω] [Algebra k₁ Ω] [Algebra.IsAlgebraic k₁ Ω]
    (C' : Scheme.{u}) [C'.Over (Spec (.of k₁))] [IsProper (C' ↘ Spec (.of k₁))]
    [SmoothOfRelativeDimension 1 (C' ↘ Spec (.of k₁))]
    [GeometricallyIntegral (C' ↘ Spec (.of k₁))] :
    let s₁ := Spec.map (CommRingCat.ofHom (algebraMap k₁ Ω))
    let _ : IsIntegral C' := GeometricallyIntegral.isIntegral_of_subsingleton (C' ↘ Spec (.of k₁))
    let _ : IsIntegral (pullback (C' ↘ Spec (.of k₁)) s₁) :=
      pullback_of_geometrically GeometricallyIntegral.geometrically_isIntegral Ω s₁
    have _ : Surjective s₁ := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint Ω, Subsingleton.elim _ _⟩⟩
    have _ : IsDominant (pullback.fst (C' ↘ Spec (.of k₁)) s₁) :=
      ⟨(MorphismProperty.of_isPullback (P := @Surjective)
        (IsPullback.of_hasPullback _ _).flip inferInstance).surj.denseRange⟩
    ∀ z : C'.functionField, tensorToBaseChangeFunctionField k₁ Ω C' (z ⊗ₜ[k₁] (1 : Ω)) =
        (pullback.fst (C' ↘ Spec (.of k₁)) s₁).functionFieldMap z := by
  intro s₁ _ _ _ _ z
  let C'Ω := pullback (C' ↘ Spec (.of k₁)) s₁; let _ : C'Ω.Over (Spec (.of Ω)) := ⟨pullback.snd _ _⟩
  let _ : Algebra k₁ C'Ω.functionField :=
    ((algebraMap Ω C'Ω.functionField).comp (algebraMap k₁ Ω)).toAlgebra
  have _ : IsScalarTower k₁ Ω C'Ω.functionField := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  simp [tensorToBaseChangeFunctionField]; rfl
private lemma finiteDimensional_adjoin_pair {K E : Type*} [Field K] [Field E] [Algebra K E]
    (x y : E) (hy : IsAlgebraic (K⟮x⟯ : IntermediateField K E) y) :
    let F := (IntermediateField.adjoin K {x, y} : IntermediateField K E)
    let x₀ : F := ⟨x, IntermediateField.subset_adjoin K _ (Or.inl rfl)⟩
    FiniteDimensional (K⟮x₀⟯ : IntermediateField K F) F := by
  intro F x₀; let y₀ : F := ⟨y, IntermediateField.subset_adjoin K _ (Or.inr rfl)⟩
  let φ : (K⟮x₀⟯ : IntermediateField K F) →ₐ[K] (K⟮x⟯ : IntermediateField K E) :=
    { toFun := fun z ↦ ⟨z.1.1, by
        have hle : ((K⟮x₀⟯ : IntermediateField K F).toSubfield).map F.val.toRingHom ≤
            (K⟮x⟯ : IntermediateField K E).toSubfield := by
          rw [Subfield.map_le_iff_le_comap, IntermediateField.adjoin_toSubfield,
            Subfield.closure_le]
          rintro w (⟨c, rfl⟩ | rfl)
          · exact (K⟮x⟯ : IntermediateField K E).algebraMap_mem c
          · exact IntermediateField.subset_adjoin K _ rfl
        exact hle ⟨z.1, z.2, rfl⟩⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      commutes' := fun _ ↦ rfl }
  let e : (K⟮x₀⟯ : IntermediateField K F) ≃ₐ[K] (K⟮x⟯ : IntermediateField K E) :=
    AlgEquiv.ofBijective φ
      ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext
        (congrArg (fun w : (K⟮x⟯ : IntermediateField K E) ↦ w.1) h)), fun z ↦ by
        have hle : (K⟮x⟯ : IntermediateField K E).toSubfield ≤
            ((K⟮x₀⟯ : IntermediateField K F).toSubfield).map F.val.toRingHom := by
          rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
          rintro w (⟨c, rfl⟩ | rfl)
          · exact ⟨algebraMap K F c, (K⟮x₀⟯ : IntermediateField K F).algebraMap_mem c, rfl⟩
          · exact ⟨x₀, IntermediateField.subset_adjoin K _ rfl, rfl⟩
        obtain ⟨u, hu, heq⟩ := hle z.2; exact ⟨⟨u, hu⟩, Subtype.ext heq⟩⟩
  have hy₀_alg : IsAlgebraic (K⟮x₀⟯ : IntermediateField K F) y₀ := by
    obtain ⟨p, hp0, hpeval⟩ := hy
    refine ⟨p.map e.symm.toRingHom, fun h0 ↦ hp0 ((Polynomial.map_injective _ e.symm.injective)
      (h0.trans (Polynomial.map_zero _).symm)), F.val.injective ?_⟩
    rw [map_zero]; refine Eq.trans ?_ hpeval
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
    change F.val.toRingHom (Polynomial.eval₂ ((algebraMap _ F).comp e.symm.toRingHom) y₀ p) = _
    rw [Polynomial.hom_eval₂ p _ F.val.toRingHom y₀]
    congr 1; ext z; change (e.symm z).1.1 = z.1; exact congrArg Subtype.val (e.apply_symm_apply z)
  have hgen : (IntermediateField.adjoin (K⟮x₀⟯ : IntermediateField K F) {y₀} :
      IntermediateField (K⟮x₀⟯ : IntermediateField K F) F) = ⊤ := by
    rw [eq_top_iff]; intro z _
    have hle : F.toSubfield ≤ (IntermediateField.adjoin (K⟮x₀⟯ : IntermediateField K F) {y₀} :
        IntermediateField _ F).toSubfield.map F.val.toRingHom := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro w (⟨c, rfl⟩ | rfl | rfl)
      · exact ⟨algebraMap K F c, IntermediateField.algebraMap_mem _ (algebraMap K _ c), rfl⟩
      · exact ⟨x₀, IntermediateField.algebraMap_mem _
          (⟨x₀, IntermediateField.subset_adjoin K _ rfl⟩ : (K⟮x₀⟯ : IntermediateField K F)), rfl⟩
      · exact ⟨y₀, IntermediateField.subset_adjoin _ _ rfl, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hle z.2; exact (F.val.injective hwz) ▸ hw
  have _ := IntermediateField.adjoin.finiteDimensional hy₀_alg.isIntegral
  exact Module.Finite.equiv ((LinearEquiv.ofEq _ _
    (congrArg (fun L : IntermediateField (K⟮x₀⟯ : IntermediateField K F) F ↦
      L.toSubalgebra.toSubmodule) hgen)).trans Submodule.topEquiv)
private lemma isIntegrallyClosedIn_subfield_comap {Ω E : Type*} [Field Ω] [Field E] [Algebra Ω E]
    (hex : IsIntegrallyClosedIn Ω E) (F₀ : Subfield E) (k₁ : Subfield Ω)
    (hk₁ : ∀ c : Ω, c ∈ k₁ ↔ algebraMap Ω E c ∈ F₀)
    [Algebra k₁ F₀] (halg : ∀ c : k₁, (algebraMap k₁ F₀ c : E) = algebraMap Ω E c.1) :
    IsIntegrallyClosedIn k₁ F₀ :=
  { algebraMap_injective := fun a b h ↦ Subtype.ext <| (algebraMap Ω E).injective <| by
      rw [← halg a, ← halg b, h]
    isIntegral_iff := fun {z} ↦
      ⟨fun ⟨p, hp_mon, hp_ev⟩ ↦ by
        have hzΩ : _root_.IsIntegral Ω z.1 := ⟨p.map k₁.subtype, hp_mon.map _, by
          rw [Polynomial.eval₂_map,
            show (algebraMap Ω E).comp k₁.subtype = F₀.subtype.comp (algebraMap k₁ F₀) from
              RingHom.ext fun c ↦ (halg c).symm]
          exact (Polynomial.hom_eval₂ p (algebraMap k₁ F₀) F₀.subtype z).symm.trans
            ((congrArg F₀.subtype hp_ev).trans (map_zero F₀.subtype))⟩
        obtain ⟨c, hc⟩ := hex.isIntegral_iff.mp hzΩ
        exact ⟨⟨c, (hk₁ c).mpr (hc ▸ z.2)⟩, Subtype.ext ((halg _).trans hc)⟩,
       fun ⟨c, hc⟩ ↦ hc ▸ isIntegral_algebraMap⟩ }
@[instance_reducible]
private def subAlgebraOfMem {Ω E : Type*} [Field Ω] [Field E] [Algebra Ω E]
    (k₁ : Subfield Ω) (F₀ : Subfield E) (h : ∀ c : k₁, algebraMap Ω E c.1 ∈ F₀) : Algebra k₁ F₀ :=
  { smul := fun c z ↦ ⟨algebraMap Ω E c.1 * z.1, F₀.mul_mem (h c) z.2⟩,
    algebraMap :=
      { toFun := fun c ↦ ⟨algebraMap Ω E c.1, h c⟩, map_one' := Subtype.ext (map_one _),
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _), map_zero' := Subtype.ext (map_zero _),
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) },
    commutes' := fun _ _ ↦ mul_comm _ _, smul_def' := fun _ _ ↦ rfl }
private def restrictToSubfield {R E : Type*} [CommRing R] [Field E] (F₀ : Subfield E)
    (ψ : R →+* E) (h : ∀ a, ψ a ∈ F₀) : R →+* F₀ :=
  { toFun := fun a ↦ ⟨ψ a, h a⟩, map_one' := Subtype.ext (map_one ψ),
    map_mul' := fun _ _ ↦ Subtype.ext (map_mul ψ _ _), map_zero' := Subtype.ext (map_zero ψ),
    map_add' := fun _ _ ↦ Subtype.ext (map_add ψ _ _) }
private lemma exists_descended_functionField {k R E : Type u} [Field k]
    [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [Field E] [Algebra (AlgebraicClosure k) E]
    (hE : IsFunctionField (AlgebraicClosure k) E)
    (hexE : IsIntegrallyClosedIn (AlgebraicClosure k) E)
    (ψ : R →+* E)
    (hψ_k : ∀ c : k, ψ (algebraMap k R c) = algebraMap (AlgebraicClosure k) E (algebraMap k _ c)) :
    let Ω := AlgebraicClosure k
    ∃ (k₁ : IntermediateField k Ω) (_ : FiniteDimensional k k₁)
      (F₀ : Subfield E) (x y : E) (hk₁_mem : ∀ c : k₁, algebraMap Ω E c.1 ∈ F₀),
      (∀ c : Ω, algebraMap Ω E c ∈ F₀ → c ∈ k₁) ∧
      x ∈ F₀ ∧ y ∈ F₀ ∧ Transcendental Ω x ∧ Ω⟮x⟯⟮y⟯ = ⊤ ∧ (∀ a : R, ψ a ∈ F₀) ∧
      let _ : Algebra k₁ F₀ := subAlgebraOfMem k₁.toSubfield F₀ hk₁_mem
      IsFunctionField k₁ F₀ ∧ IsIntegrallyClosedIn k₁ F₀ := by
  classical
  intro Ω; have _ : PerfectField Ω := inferInstance
  obtain ⟨x, hx_tr, _⟩ := hE.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  have _ : FiniteDimensional Ω⟮x⟯ E := hE.finiteDimensional_adjoin hx_tr
  obtain ⟨y, hy_prim⟩ := Field.exists_primitive_element Ω⟮x⟯ E
  let P : Polynomial Ω⟮x⟯ := minpoly Ω⟮x⟯ y
  have hy_int : _root_.IsIntegral Ω⟮x⟯ y := Algebra.IsIntegral.isIntegral y
  choose TP hTP using fun n ↦ exists_finset_mem_adjoin_simple x (P.coeff n).2
  let T_P : Finset Ω := P.support.biUnion TP; obtain ⟨S_R, hS_R⟩ := ‹Algebra.FiniteType k R›.out
  choose r_R hr_R using fun a : R ↦ by
    have hmem : ψ a ∈ (Ω⟮x⟯⟮y⟯ : IntermediateField Ω⟮x⟯ E).toSubalgebra := by rw [hy_prim]; trivial
    rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hy_int.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hmem
  choose TR hTR using fun (a : R) n ↦ exists_finset_mem_adjoin_simple x ((r_R a).coeff n).2
  let T : Finset Ω := T_P ∪ S_R.biUnion fun a ↦ (r_R a).support.biUnion (TR a)
  let k₀ : IntermediateField k Ω := IntermediateField.adjoin k (T : Set Ω)
  have _ : FiniteDimensional k k₀ :=
    IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z
  let _ : Algebra k₀ E :=
    { smul := (· • ·), algebraMap := (algebraMap Ω E).comp k₀.val.toRingHom,
      commutes' := fun _ _ ↦ mul_comm _ _, smul_def' := fun c z ↦ Algebra.smul_def c.1 z }
  have _ : IsScalarTower k₀ Ω E := ⟨fun c a z ↦ mul_smul c.1 a z⟩
  let F₀_if : IntermediateField k₀ E := IntermediateField.adjoin k₀ {x, y}
  let F₀ : Subfield E := F₀_if.toSubfield
  have hx_mem : x ∈ F₀ := IntermediateField.subset_adjoin k₀ _ (Or.inl rfl)
  have hy_mem : y ∈ F₀ := IntermediateField.subset_adjoin k₀ _ (Or.inr rfl)
  let x₀ : F₀_if := ⟨x, hx_mem⟩
  have hkx_F₀ : Subfield.closure (algebraMap Ω E '' (k₀.toSubfield : Set Ω) ∪ {x}) ≤ F₀ := by
    rw [Subfield.closure_le]
    rintro z (⟨c, hc, rfl⟩ | rfl); exacts [F₀_if.algebraMap_mem ⟨c, hc⟩, hx_mem]
  have hx₀_tr : Transcendental k₀ x₀ := fun ⟨p, hp0, hpeval⟩ ↦ hx_tr
    ⟨p.map (algebraMap k₀ Ω), fun h0 ↦ hp0 ((Polynomial.map_injective _
      (algebraMap k₀ Ω).injective) (h0.trans (Polynomial.map_zero _).symm)), by
      rw [Polynomial.aeval_map_algebraMap]
      exact (Polynomial.aeval_algHom_apply F₀_if.val x₀ p).trans
        ((congrArg F₀_if.val hpeval).trans (map_zero _))⟩
  have hy_k₀ : IsAlgebraic (k₀⟮x⟯ : IntermediateField k₀ E) y := by
    have hkx_E : Subfield.closure (algebraMap Ω E '' (k₀.toSubfield : Set Ω) ∪ {x}) ≤
        (k₀⟮x⟯ : IntermediateField k₀ E).toSubfield := by
      rw [Subfield.closure_le]
      rintro z (⟨c, hc, rfl⟩ | rfl)
      exacts [(k₀⟮x⟯ : IntermediateField k₀ E).algebraMap_mem ⟨c, hc⟩,
        IntermediateField.subset_adjoin k₀ _ rfl]
    have hcoeff_mem (n : ℕ) :
        ∃ c : (k₀⟮x⟯ : IntermediateField k₀ E), (c : E) = (P.coeff n : E) := by
      by_cases h0 : P.coeff n = 0
      · exact ⟨0, by simp [h0]⟩
      · exact ⟨⟨_, hkx_E (hTP n k₀.toSubfield fun c hc ↦ IntermediateField.subset_adjoin k _
          (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨n, Polynomial.mem_support_iff.mpr h0, Finset.mem_coe.mp hc⟩))))⟩, rfl⟩
    choose cP hcP using hcoeff_mem
    let P₀ : Polynomial (k₀⟮x⟯ : IntermediateField k₀ E) :=
      ∑ n ∈ P.support, Polynomial.monomial n (cP n)
    refine ⟨P₀, fun h0 ↦ ?_, ?_⟩
    · have hPm : P.Monic := minpoly.monic hy_int
      have hcd : P₀.coeff P.natDegree = 0 := by rw [h0, Polynomial.coeff_zero]
      rw [show P₀.coeff P.natDegree = ∑ n ∈ P.support, (Polynomial.monomial n (cP n)).coeff
          P.natDegree from map_sum (Polynomial.lcoeff _ P.natDegree) _ _,
        Finset.sum_eq_single P.natDegree (fun _ _ hne ↦ Polynomial.coeff_monomial_of_ne _ hne.symm)
          (fun hnot ↦ absurd (Polynomial.mem_support_iff.mpr (by
            rw [← Polynomial.leadingCoeff, hPm.leadingCoeff]; exact one_ne_zero)) hnot),
        Polynomial.coeff_monomial_same] at hcd
      have h1 := congrArg Subtype.val hcd
      rw [ZeroMemClass.coe_zero, hcP, ← Polynomial.leadingCoeff, hPm.leadingCoeff] at h1
      exact one_ne_zero h1
    · have hev : Polynomial.aeval y P₀ = Polynomial.aeval y P := by
        dsimp only [P₀]; rw [map_sum]; conv_rhs => rw [P.as_sum_support, map_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by
          rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
          change (cP n : E) * y ^ n = (P.coeff n : E) * y ^ n; rw [hcP n]
      exact hev.trans (minpoly.aeval Ω⟮x⟯ y)
  have _ : FiniteDimensional k₀⟮x₀⟯ F₀_if := finiteDimensional_adjoin_pair (K := k₀) x y hy_k₀
  have hF₀_k₀ : IsFunctionField k₀ F₀_if := IsFunctionField.of_finiteDimensional_adjoin hx₀_tr
  let k₁ : IntermediateField k Ω := { F₀.comap (algebraMap Ω E) with
    algebraMap_mem' := fun c ↦ F₀_if.algebraMap_mem (algebraMap k k₀ c) }
  let _ : Algebra k₀ k₁ := (IntermediateField.inclusion
    (fun c hc ↦ F₀_if.algebraMap_mem ⟨c, hc⟩ : k₀ ≤ k₁)).toRingHom.toAlgebra
  let _ : IsScalarTower k k₀ k₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : IsScalarTower k₀ k₁ Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra k₁ F₀ := subAlgebraOfMem k₁.toSubfield F₀ (fun c ↦ c.2)
  let _ : Algebra k₀ F₀ := show Algebra k₀ F₀_if from inferInstance
  let _ : IsScalarTower k₀ k₁ F₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ := Algebra.IsAlgebraic.of_injective k₁.val k₁.val.injective
  have _ : Algebra.IsAlgebraic k₀ k₁ := Algebra.IsAlgebraic.tower_top (K := k) k₀
  have hF₀_k₁ : IsFunctionField k₁ F₀ := hF₀_k₀.of_isAlgebraic
  have _ := hF₀_k₀.finiteDimensional_base hF₀_k₁; have _ := FiniteDimensional.trans k k₀ k₁
  have hψ_mem : ∀ a : R, ψ a ∈ F₀ := fun a ↦
    Algebra.adjoin_induction (p := fun a _ ↦ ψ a ∈ F₀)
      (fun s hs ↦ by
        change ψ s ∈ F₀_if; rw [← hr_R s]
        change Polynomial.aeval y (r_R s) ∈ F₀_if; rw [Polynomial.aeval_eq_sum_range]
        refine F₀_if.sum_mem fun n _ ↦ ?_
        by_cases h0 : (r_R s).coeff n = 0
        · rw [h0, zero_smul]; exact F₀_if.zero_mem
        · rw [Algebra.smul_def]; refine F₀_if.mul_mem ?_ (pow_mem hy_mem n)
          exact hkx_F₀ (hTR s n k₀.toSubfield fun c hc ↦ IntermediateField.subset_adjoin k _
            (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨s, hs, Finset.mem_biUnion.mpr ⟨n, Polynomial.mem_support_iff.mpr h0,
                Finset.mem_coe.mp hc⟩⟩)))))
      (fun c ↦ by rw [hψ_k c]; exact F₀_if.algebraMap_mem (algebraMap k k₀ c))
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact F₀.add_mem h₁ h₂)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_mul]; exact F₀.mul_mem h₁ h₂) (hS_R.symm ▸ Algebra.mem_top)
  exact ⟨k₁, inferInstance, F₀, x, y, fun c ↦ c.2, fun _ hc ↦ hc, hx_mem, hy_mem, hx_tr,
    hy_prim, hψ_mem, hF₀_k₁, isIntegrallyClosedIn_subfield_comap hexE F₀ k₁.toSubfield
      (fun _ ↦ Iff.rfl) (fun _ ↦ rfl)⟩
private def tensorRightLift {k₁ Ω F' E : Type u} [Field k₁] [Field Ω] [Field F'] [Field E]
    [Algebra k₁ Ω] [Algebra k₁ F'] [Algebra Ω E] (f : F' →+* E)
    (hf : ∀ c : k₁, f (algebraMap k₁ F' c) = algebraMap Ω E (algebraMap k₁ Ω c)) :
    let _ := Algebra.TensorProduct.rightAlgebra (R := k₁) (A := F') (B := Ω)
    (F' ⊗[k₁] Ω) →ₐ[Ω] E := by
  intro _; let _ : Algebra k₁ E := ((algebraMap Ω E).comp (algebraMap k₁ Ω)).toAlgebra
  have _ : IsScalarTower k₁ Ω E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact { (Algebra.TensorProduct.lift ({ toRingHom := f, commutes' := hf } : F' →ₐ[k₁] E)
      (IsScalarTower.toAlgHom k₁ Ω E) (fun _ _ ↦ Commute.all _ _)).toRingHom with
    commutes' := fun c ↦ by
      change Algebra.TensorProduct.lift _ _ _ ((1 : F') ⊗ₜ[k₁] c) = algebraMap Ω E c
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl }
private lemma tensorRightLift_tmul_one {k₁ Ω F' E : Type u} [Field k₁] [Field Ω] [Field F']
    [Field E] [Algebra k₁ Ω] [Algebra k₁ F'] [Algebra Ω E] (f : F' →+* E)
    (hf : ∀ c : k₁, f (algebraMap k₁ F' c) = algebraMap Ω E (algebraMap k₁ Ω c)) (z : F') :
    tensorRightLift f hf (z ⊗ₜ[k₁] (1 : Ω)) = f z := by
  dsimp only [tensorRightLift]
  let _ : Algebra k₁ E := ((algebraMap Ω E).comp (algebraMap k₁ Ω)).toAlgebra
  have _ : IsScalarTower k₁ Ω E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  change Algebra.TensorProduct.lift ({ toRingHom := f, commutes' := hf } : F' →ₐ[k₁] E)
    (IsScalarTower.toAlgHom k₁ Ω E) (fun _ _ ↦ Commute.all _ _) (z ⊗ₜ[k₁] (1 : Ω)) = f z
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
private lemma ext_of_fromSpecStalk_genericPoint {S X Y : Scheme.{u}} [Scheme.Over X S]
    [Scheme.Over Y S] [IsIntegral X] [IsSeparated (Y ↘ S)] {f g : X ⟶ Y} [Scheme.Hom.IsOver f S]
    [Scheme.Hom.IsOver g S]
    (h : X.fromSpecStalk (genericPoint X) ≫ f = X.fromSpecStalk (genericPoint X) ≫ g) : f = g :=
  AlgebraicGeometry.ext_of_isDominant_of_isSeparated' S (X.fromSpecStalk (genericPoint X)) h
private lemma descend_curve_comm {k k₁ : Type u} [Field k] [Field k₁]
    [Algebra k k₁] [Algebra k₁ (AlgebraicClosure k)] [IsScalarTower k k₁ (AlgebraicClosure k)]
    (A : AbelianVariety k) (C C' : Scheme.{u})
    [C.Over (Spec (.of (AlgebraicClosure k)))] [IsIntegral C]
    [C'.Over (Spec (.of k₁))] [IsIntegral C'] [GeometricallyIntegral (C' ↘ Spec (.of k₁))]
    (U : A.toScheme.Opens) (hU : IsAffineOpen U)
    (f : C ⟶ (A.baseChange (AlgebraicClosure k)).toScheme)
    (hf : f.IsOver (Spec (.of (AlgebraicClosure k))))
    (hξU : (f ≫ bcProj A (AlgebraicClosure k)) (genericPoint C) ∈ U)
    (ψ₀ : Γ(A.toScheme, U) →+* C'.functionField)
    (f' : C' ⟶ (A.baseChange k₁).toScheme) (hf' : f'.IsOver (Spec (.of k₁)))
    (hf'_gen : C'.fromSpecStalk (genericPoint C') ≫ f' ≫ bcProj A k₁ =
      Spec.map (CommRingCat.ofHom ψ₀) ≫ hU.fromSpec)
    (e : pullback (C' ↘ Spec (.of k₁))
      (Spec.map (CommRingCat.ofHom (algebraMap k₁ (AlgebraicClosure k)))) ≅ C)
    (he_over : e.hom ≫ (C ↘ Spec (.of (AlgebraicClosure k))) = pullback.snd _ _)
    (he_ff : let Ω := AlgebraicClosure k; let s₁ := Spec.map (CommRingCat.ofHom (algebraMap k₁ Ω))
      let C'Ω := pullback (C' ↘ Spec (.of k₁)) s₁
      let _ : IsIntegral C'Ω :=
        pullback_of_geometrically GeometricallyIntegral.geometrically_isIntegral Ω s₁
      have _ : Surjective s₁ := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint Ω, Subsingleton.elim _ _⟩⟩
      have _ : IsDominant (pullback.fst (C' ↘ Spec (.of k₁)) s₁) :=
        ⟨(MorphismProperty.of_isPullback (P := @Surjective)
          (IsPullback.of_hasPullback _ _).flip inferInstance).surj.denseRange⟩
      let V : C.Opens := (f ≫ bcProj A Ω) ⁻¹ᵁ U; have _ : Nonempty V := ⟨⟨genericPoint C, hξU⟩⟩
      ∀ a : Γ(A.toScheme, U), (pullback.fst (C' ↘ Spec (.of k₁)) s₁).functionFieldMap (ψ₀ a) =
        e.hom.functionFieldMap (C.germToFunctionField V ((f ≫ bcProj A Ω).app U a))) :
    e.hom ≫ f = bcTowerLift A f' hf' := by
  let Ω := AlgebraicClosure k; let s₁ := Spec.map (CommRingCat.ofHom (algebraMap k₁ Ω))
  let C'Ω := pullback (C' ↘ Spec (.of k₁)) s₁; let _ : C'Ω.Over (Spec (.of Ω)) := ⟨pullback.snd _ _⟩
  have _ : IsIntegral C'Ω :=
    pullback_of_geometrically GeometricallyIntegral.geometrically_isIntegral Ω s₁
  have _ : Surjective s₁ := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint Ω, Subsingleton.elim _ _⟩⟩
  have _ : IsDominant (pullback.fst (C' ↘ Spec (.of k₁)) s₁) :=
    ⟨(MorphismProperty.of_isPullback (P := @Surjective)
      (IsPullback.of_hasPullback _ _).flip inferInstance).surj.denseRange⟩
  let gA : C ⟶ A.toScheme := f ≫ bcProj A Ω; let V : C.Opens := gA ⁻¹ᵁ U
  have _ : Nonempty V := ⟨⟨genericPoint C, hξU⟩⟩
  let ψ_U : Γ(A.toScheme, U) →+* C.functionField := (gA.app U ≫ C.germToFunctionField V).hom
  let f'Ω : C'Ω ⟶ (A.baseChange Ω).toScheme := bcTowerLift A f' hf'
  have _ : IsSeparated ((A.baseChange Ω).toScheme ↘ Spec (.of Ω)) :=
    (A.baseChange Ω).isProper.toIsSeparated
  have _ : (e.hom ≫ f).IsOver (Spec (.of Ω)) :=
    ⟨by rw [Category.assoc, hf.comp_over]; exact he_over⟩
  have _ : f'Ω.IsOver (Spec (.of Ω)) := ⟨(isPullback_bcTowerProj A k₁ Ω).lift_snd _ _ _⟩
  refine ext_of_fromSpecStalk_genericPoint (S := Spec (.of Ω)) ?_
  apply (isPullback_bcProj A Ω).hom_ext
  · have hC_gA : C.fromSpecStalk (genericPoint C) ≫ gA =
        Spec.map (CommRingCat.ofHom ψ_U) ≫ hU.fromSpec := by
      rw [← Scheme.SpecMap_stalkMap_fromSpecStalk gA (x := genericPoint C),
        ← hU.fromSpecStalk_eq_fromSpecStalk hξU, IsAffineOpen.fromSpecStalk,
        ← Category.assoc, ← Spec.map_comp]
      congr 2; exact gA.germ_stalkMap U (genericPoint C) hξU
    have hL : (C'Ω.fromSpecStalk (genericPoint C'Ω) ≫ e.hom ≫ f) ≫ bcProj A Ω =
        Spec.map (CommRingCat.ofHom ψ_U ≫ e.hom.functionFieldMap) ≫ hU.fromSpec := by
      rw [← Category.assoc (C'Ω.fromSpecStalk _) e.hom f,
        ← Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk e.hom, Category.assoc, Category.assoc,
        show f ≫ bcProj A Ω = gA from rfl, hC_gA, ← Category.assoc, ← Spec.map_comp]
    have hR : (C'Ω.fromSpecStalk (genericPoint C'Ω) ≫ f'Ω) ≫ bcProj A Ω =
        Spec.map (CommRingCat.ofHom ψ₀ ≫ (pullback.fst (C' ↘ Spec (.of k₁)) s₁).functionFieldMap) ≫
          hU.fromSpec := by
      rw [Category.assoc, ← bcTowerProj_comp_proj A k₁ Ω, ← Category.assoc f'Ω]
      have hfl : f'Ω ≫ bcTowerProj A k₁ Ω = pullback.fst _ _ ≫ f' :=
        (isPullback_bcTowerProj A k₁ Ω).lift_fst _ _ _
      rw [hfl, Category.assoc, ← Category.assoc (C'Ω.fromSpecStalk _),
        ← Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk (pullback.fst (C' ↘ Spec (.of k₁)) s₁),
        Category.assoc, ← Category.assoc (C'.fromSpecStalk _), Category.assoc (C'.fromSpecStalk _),
        hf'_gen, ← Category.assoc, ← Spec.map_comp]
    rw [hL, hR]; congr 2; apply CommRingCat.hom_ext; ext a; exact (he_ff a).symm
  · change (C'Ω.fromSpecStalk (genericPoint C'Ω) ≫ e.hom ≫ f) ≫ (A.baseChange Ω).toOver.hom =
      (C'Ω.fromSpecStalk (genericPoint C'Ω) ≫ f'Ω) ≫ (A.baseChange Ω).toOver.hom
    rw [Category.assoc, Category.assoc]
    exact congrArg (C'Ω.fromSpecStalk (genericPoint C'Ω) ≫ ·)
      ((‹(e.hom ≫ f).IsOver (Spec (.of Ω))›.comp_over).trans
        (‹f'Ω.IsOver (Spec (.of Ω))›.comp_over).symm)
private lemma functionFieldMap_isoOfFunctionFieldAlgEquiv {Ω : Type u} [Field Ω]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of Ω))] [Scheme.Over Y (Spec (.of Ω))]
    [IsIntegral X] [IsIntegral Y] [IsProper (X ↘ Spec (.of Ω))] [IsProper (Y ↘ Spec (.of Ω))]
    (hX : ∀ p : X, ValuationRing (X.presheaf.stalk p))
    (hY : ∀ p : Y, ValuationRing (Y.presheaf.stalk p))
    (eFF : Y.functionField ≃ₐ[Ω] X.functionField) (z : Y.functionField) :
    (Scheme.isoOfFunctionFieldAlgEquiv (k := Ω) hX hY eFF).hom.functionFieldMap z = eFF z := by
  have h1 := congrArg (fun m : Y.functionField ⟶ X.functionField ↦ m z)
    (functionFieldMap_congr (Scheme.isoOfFunctionFieldAlgEquiv_hom (k := Ω) hX hY eFF))
  exact h1.trans (congrArg (fun m : Y.functionField ⟶ X.functionField ↦ m z)
    (Scheme.functionFieldMap_homOfFunctionFieldAlgHom (k := Ω) hX eFF.toAlgHom))
private lemma build_descended_curve_iso {k k₁ : Type u} [Field k] [Field k₁] [Finite k₁]
    [Algebra k k₁] [Algebra k₁ (AlgebraicClosure k)] [IsScalarTower k k₁ (AlgebraicClosure k)]
    (A : AbelianVariety k) (C C' : Scheme.{u})
    [C.Over (Spec (.of (AlgebraicClosure k)))] [IsIntegral C]
    [IsProper (C ↘ Spec (.of (AlgebraicClosure k)))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of (AlgebraicClosure k)))]
    [C'.Over (Spec (.of k₁))] [IsIntegral C'] [IsProper (C' ↘ Spec (.of k₁))]
    [SmoothOfRelativeDimension 1 (C' ↘ Spec (.of k₁))]
    [GeometricallyIntegral (C' ↘ Spec (.of k₁))]
    (U : A.toScheme.Opens) (hU : IsAffineOpen U)
    (f : C ⟶ (A.baseChange (AlgebraicClosure k)).toScheme)
    (hf : f.IsOver (Spec (.of (AlgebraicClosure k))))
    (hξU : (f ≫ bcProj A (AlgebraicClosure k)) (genericPoint C) ∈ U)
    (F₀ : Subfield C.functionField) [Algebra k₁ F₀]
    (hF₀_alg : ∀ c : k₁, (algebraMap k₁ F₀ c : C.functionField) =
      algebraMap (AlgebraicClosure k) C.functionField (algebraMap k₁ _ c))
    (x y : C.functionField) (hx_mem : x ∈ F₀) (hy_mem : y ∈ F₀)
    (hx_tr : Transcendental (AlgebraicClosure k) x)
    (hy_prim : (IntermediateField.adjoin (IntermediateField.adjoin (AlgebraicClosure k) {x}) {y} :
      IntermediateField _ C.functionField) = ⊤)
    (eC' : C'.functionField ≃ₐ[k₁] F₀)
    (hψ_mem : let V : C.Opens := (f ≫ bcProj A (AlgebraicClosure k)) ⁻¹ᵁ U
      have _ : Nonempty V := ⟨⟨genericPoint C, hξU⟩⟩
      ∀ a : Γ(A.toScheme, U),
        C.germToFunctionField V ((f ≫ bcProj A (AlgebraicClosure k)).app U a) ∈ F₀)
    (f' : C' ⟶ (A.baseChange k₁).toScheme) (hf' : f'.IsOver (Spec (.of k₁)))
    (hf'_gen : let V : C.Opens := (f ≫ bcProj A (AlgebraicClosure k)) ⁻¹ᵁ U
      have _ : Nonempty V := ⟨⟨genericPoint C, hξU⟩⟩
      let ψ_U : Γ(A.toScheme, U) →+* C.functionField :=
        ((f ≫ bcProj A (AlgebraicClosure k)).app U ≫ C.germToFunctionField V).hom
      let ψ₀ : Γ(A.toScheme, U) →+* C'.functionField :=
        eC'.symm.toRingHom.comp (restrictToSubfield F₀ ψ_U hψ_mem)
      C'.fromSpecStalk (genericPoint C') ≫ f' ≫ bcProj A k₁ =
        Spec.map (CommRingCat.ofHom ψ₀) ≫ hU.fromSpec) :
    let Ω := AlgebraicClosure k; let s₁ := Spec.map (CommRingCat.ofHom (algebraMap k₁ Ω))
    let C'Ω : Scheme.{u} := pullback (C' ↘ Spec (.of k₁)) s₁
    let _ : C'Ω.Over (Spec (.of Ω)) := ⟨pullback.snd _ _⟩
    let f'Ω : C'Ω ⟶ (A.baseChange Ω).toScheme := bcTowerLift A f' hf'
    ∃ e : C'Ω ≅ C, e.hom.IsOver (Spec (.of Ω)) ∧ e.hom ≫ f = f'Ω := by
  intro Ω s₁ C'Ω _ f'Ω
  have _ : IsIntegral C'Ω :=
    pullback_of_geometrically GeometricallyIntegral.geometrically_isIntegral Ω s₁
  have hpbC' := IsPullback.of_hasPullback (C' ↘ Spec (.of k₁)) s₁
  have _ : IsProper (C'Ω ↘ Spec (.of Ω)) := MorphismProperty.of_isPullback hpbC' inferInstance
  have _ : SmoothOfRelativeDimension 1 (C'Ω ↘ Spec (.of Ω)) :=
    MorphismProperty.of_isPullback hpbC' inferInstance
  have _ : GeometricallyIntegral (C'Ω ↘ Spec (.of Ω)) :=
    MorphismProperty.of_isPullback hpbC' inferInstance
  have _ := SmoothOfRelativeDimension.smooth 1 (C'Ω ↘ Spec (.of Ω))
  have _ := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of Ω))
  have _ := SmoothOfRelativeDimension.smooth 1 (C' ↘ Spec (.of k₁))
  have _ := Scheme.IsCurveOver.of_smooth Ω C; have _ := Scheme.IsCurveOver.of_smooth k₁ C'
  have _ := Scheme.IsCurveOver.of_smooth Ω C'Ω
  have hFC := Scheme.IsCurveOver.isFunctionField (k := Ω) (X := C)
  have hFC' := Scheme.IsCurveOver.isFunctionField (k := k₁) (X := C')
  have hC'_ex : IsIntegrallyClosedIn k₁ C'.functionField :=
    isIntegrallyClosedIn_functionField_of_geometricallyIntegral
  have hval (X : Scheme.{u}) [X.Over (Spec (.of Ω))] [IsIntegral X] [Smooth (X ↘ Spec (.of Ω))]
      (hX : IsFunctionField Ω X.functionField) (p : X) : ValuationRing (X.presheaf.stalk p) :=
    have _ := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of Ω))
    have _ := isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of Ω)) p
    IsRegularLocalRing.valuationRing_of_ringKrullDim_le_one <|
      (ringKrullDim_stalk_eq_coheight p).trans_le <| (coheight_le_topologicalKrullDim p).trans
        ((isFunctionField_functionField_iff Ω (X := X)).mp hX).le
  have hC'_val := hval C'Ω (Scheme.IsCurveOver.isFunctionField (k := Ω)); have hC_val := hval C hFC
  let _ := Algebra.TensorProduct.rightAlgebra (R := k₁) (A := C'.functionField) (B := Ω)
  have _ : Algebra.IsAlgebraic k₁ Ω := Algebra.IsAlgebraic.tower_top (K := k) k₁
  let _ : Field (C'.functionField ⊗[k₁] Ω) := (isField_tensor_algClosure k₁ Ω hFC' hC'_ex).toField
  let fF₀ : C'.functionField →+* C.functionField := F₀.subtype.comp eC'.toRingHom
  have hfF₀ (c : k₁) : fF₀ (algebraMap k₁ C'.functionField c) =
      algebraMap Ω C.functionField (algebraMap k₁ Ω c) := by
    change (eC' (algebraMap k₁ C'.functionField c)).1 = _; rw [eC'.commutes, hF₀_alg]
  let μ : (C'.functionField ⊗[k₁] Ω) →ₐ[Ω] C.functionField := tensorRightLift fF₀ hfF₀
  have hμ_surj : Function.Surjective μ := by
    have _ : FiniteDimensional Ω⟮x⟯ C.functionField := hFC.finiteDimensional_adjoin hx_tr
    have hy_int : _root_.IsIntegral Ω⟮x⟯ y := Algebra.IsIntegral.isIntegral y
    let x₀ : F₀ := ⟨x, hx_mem⟩; let y₀ : F₀ := ⟨y, hy_mem⟩
    have hx_m : x ∈ μ.fieldRange := ⟨eC'.symm x₀ ⊗ₜ[k₁] 1,
      (tensorRightLift_tmul_one fF₀ hfF₀ _).trans (congrArg Subtype.val (eC'.apply_symm_apply x₀))⟩
    have hy_m : y ∈ μ.fieldRange := ⟨eC'.symm y₀ ⊗ₜ[k₁] 1,
      (tensorRightLift_tmul_one fF₀ hfF₀ _).trans (congrArg Subtype.val (eC'.apply_symm_apply y₀))⟩
    intro z; have hz_mem : z ∈ (Ω⟮x⟯⟮y⟯ : IntermediateField Ω⟮x⟯ C.functionField).toSubalgebra := by
      rw [hy_prim]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hy_int.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hz_mem
    obtain ⟨r, rfl⟩ := hz_mem; change Polynomial.aeval y r ∈ μ.fieldRange
    rw [Polynomial.aeval_eq_sum_range]; refine μ.fieldRange.sum_mem fun n _ ↦ ?_
    rw [Algebra.smul_def]; refine μ.fieldRange.mul_mem ?_ (pow_mem hy_m n)
    obtain ⟨p, q, _, heq⟩ := exists_poly_div_of_mem_adjoin_simple x (r.coeff n).2
    change (r.coeff n : C.functionField) ∈ μ.fieldRange; rw [heq]
    have hpoly (t : Polynomial Ω) : Polynomial.aeval x t ∈ μ.fieldRange := by
      rw [Polynomial.aeval_eq_sum_range]
      exact μ.fieldRange.sum_mem fun m _ ↦ by
        rw [Algebra.smul_def]
        exact μ.fieldRange.mul_mem (μ.fieldRange.algebraMap_mem _) (pow_mem hx_m m)
    exact μ.fieldRange.div_mem (hpoly p) (hpoly q)
  let eμ := AlgEquiv.ofBijective μ ⟨μ.toRingHom.injective, hμ_surj⟩
  let eT := tensorToBaseChangeFunctionField k₁ Ω C'
  let eFF : C.functionField ≃ₐ[Ω] C'Ω.functionField := eμ.symm.trans eT
  let e : C'Ω ≅ C := Scheme.isoOfFunctionFieldAlgEquiv (k := Ω) hC'_val hC_val eFF
  have he_over : e.hom.IsOver (Spec (.of Ω)) := inferInstance
  let V : C.Opens := (f ≫ bcProj A Ω) ⁻¹ᵁ U; have _ : Nonempty V := ⟨⟨genericPoint C, hξU⟩⟩
  let ψ_U : Γ(A.toScheme, U) →+* C.functionField :=
    ((f ≫ bcProj A Ω).app U ≫ C.germToFunctionField V).hom
  let ψ₀ : Γ(A.toScheme, U) →+* C'.functionField :=
    eC'.symm.toRingHom.comp (restrictToSubfield F₀ ψ_U hψ_mem)
  refine ⟨e, he_over, descend_curve_comm (k₁ := k₁) A C C' U hU f hf hξU ψ₀ f' hf' hf'_gen e
    he_over.comp_over fun a ↦ ?_⟩
  have hsymm : eμ.symm (ψ_U a) = ψ₀ a ⊗ₜ[k₁] 1 := eμ.injective <| by
    rw [eμ.apply_symm_apply]
    exact ((tensorRightLift_tmul_one fF₀ hfF₀ (ψ₀ a)).trans
      (congrArg Subtype.val (eC'.apply_symm_apply ⟨ψ_U a, hψ_mem a⟩))).symm
  exact ((tensorToBaseChangeFunctionField_tmul_one k₁ Ω C' (ψ₀ a)).symm.trans
    (congrArg eT hsymm.symm)).trans
    (functionFieldMap_isoOfFunctionFieldAlgEquiv hC'_val hC_val eFF (ψ_U a)).symm
private lemma exists_finiteExtension_descend_curve {k : Type u} [Field k] [Finite k]
    (A : AbelianVariety k) (C : Scheme.{u}) [C.Over (Spec (.of (AlgebraicClosure k)))]
    [IsProper (C ↘ Spec (.of (AlgebraicClosure k)))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of (AlgebraicClosure k)))]
    [GeometricallyIntegral (C ↘ Spec (.of (AlgebraicClosure k)))]
    (f : C ⟶ (A.baseChange (AlgebraicClosure k)).toScheme)
    (hf : f.IsOver (Spec (.of (AlgebraicClosure k)))) :
    let Ω := AlgebraicClosure k
    ∃ (k₁ : IntermediateField k Ω) (_ : FiniteDimensional k k₁)
      (C' : Scheme.{u}) (_ : C'.Over (Spec (.of k₁))) (_ : IsProper (C' ↘ Spec (.of k₁)))
      (_ : SmoothOfRelativeDimension 1 (C' ↘ Spec (.of k₁)))
      (_ : GeometricallyIntegral (C' ↘ Spec (.of k₁)))
      (f' : C' ⟶ (A.baseChange k₁).toScheme) (hf' : f'.IsOver (Spec (.of k₁))),
      let s₁ := Spec.map (CommRingCat.ofHom (algebraMap k₁ Ω))
      let C'Ω : Scheme.{u} := pullback (C' ↘ Spec (.of k₁)) s₁
      let _ : C'Ω.Over (Spec (.of Ω)) := ⟨pullback.snd _ _⟩
      let f'Ω : C'Ω ⟶ (A.baseChange Ω).toScheme := bcTowerLift A f' hf'
      ∃ e : C'Ω ≅ C, e.hom.IsOver (Spec (.of Ω)) ∧ e.hom ≫ f = f'Ω := by
  classical
  intro Ω
  have _ : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of Ω))
  have _ := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of Ω))
  have _ := Scheme.IsCurveOver.of_smooth Ω C
  have hFC : IsFunctionField Ω C.functionField := Scheme.IsCurveOver.isFunctionField (k := Ω)
  have hexC : IsIntegrallyClosedIn Ω C.functionField :=
    isIntegrallyClosedIn_functionField_of_geometricallyIntegral
  let gA : C ⟶ A.toScheme := f ≫ bcProj A Ω
  let U := (A.toScheme.affineCover.f (A.toScheme.affineCover.idx (gA (genericPoint C)))).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  have hξU : gA (genericPoint C) ∈ U := A.toScheme.affineCover.covers _
  let V : C.Opens := gA ⁻¹ᵁ U; have _ : Nonempty V := ⟨⟨genericPoint C, hξU⟩⟩
  let _ : Algebra k Γ(A.toScheme, U) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ A.toOver.hom.appLE ⊤ U le_top).hom.toAlgebra
  have _ : Algebra.FiniteType k Γ(A.toScheme, U) :=
    A.toOver.hom.finiteType_ΓSpecIso_inv_comp_appLE hU
  let ψ_U : Γ(A.toScheme, U) →+* C.functionField := (gA.app U ≫ C.germToFunctionField V).hom
  have hψ_k (c : k) : ψ_U (algebraMap k Γ(A.toScheme, U) c) =
      algebraMap Ω C.functionField (algebraMap k Ω c) := by
    have hcomp : gA ≫ A.toOver.hom =
        (C ↘ Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
      dsimp only [gA]; rw [Category.assoc, bcProj_comp_toOver, ← Category.assoc]
      exact congrArg (· ≫ _) hf.comp_over
    have hUeq : gA.appLE U V le_rfl = gA.app U := by
      rw [Scheme.Hom.appLE, show (homOfLE (le_rfl : V ≤ V)).op = 𝟙 (op V) from rfl,
        C.presheaf.map_id, Category.comp_id]
    have h1 := congrArg (fun m : Γ(Spec (.of k), ⊤) ⟶ Γ(C, V) ↦
      C.germToFunctionField V (m ((Scheme.ΓSpecIso (.of k)).inv c)))
      (Scheme.Hom.appLE_comp_appLE gA A.toOver.hom ⊤ U V le_top le_rfl)
    simp only [CommRingCat.comp_apply] at h1
    change C.germToFunctionField V (gA.app U
      (A.toOver.hom.appLE ⊤ U le_top ((Scheme.ΓSpecIso (.of k)).inv c))) = _
    rw [← hUeq, h1]
    have hstep : ∀ (h : C ⟶ Spec (.of k)) (hh : V ≤ h ⁻¹ᵁ ⊤),
        h = (C ↘ Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k Ω)) →
        C.germToFunctionField V (h.appLE ⊤ V hh ((Scheme.ΓSpecIso (.of k)).inv c)) =
          algebraMap Ω C.functionField (algebraMap k Ω c) := by
      rintro _ hh rfl
      rw [← Scheme.Hom.appLE_comp_appLE (C ↘ Spec (.of Ω)) _ ⊤ ⊤ V le_top hh]
      simp only [CommRingCat.comp_apply]
      have hs : (Spec.map (CommRingCat.ofHom (algebraMap k Ω))).appLE ⊤ ⊤ le_top
          ((Scheme.ΓSpecIso (.of k)).inv c) = (Scheme.ΓSpecIso (.of Ω)).inv (algebraMap k Ω c) :=
        (congrArg (fun m : CommRingCat.of k ⟶ _ ↦ m c)
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k Ω)))).symm
      rw [hs, Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
        Scheme.baseRingToFunctionField_eq_comp_appLE Ω C V]; rfl
    exact hstep (gA ≫ A.toOver.hom) le_top hcomp
  obtain ⟨k₁, _, F₀, x, y, hk₁_mem, _, hx_mem, hy_mem, hx_tr, hy_prim, hψ_mem, hF₀_k₁, hex₁⟩ :=
    exists_descended_functionField hFC hexC ψ_U hψ_k
  have _ : Finite k₁ := Module.finite_of_finite k
  let _ : Algebra k₁ F₀ := subAlgebraOfMem k₁.toSubfield F₀ hk₁_mem; let x₀ : F₀ := ⟨x, hx_mem⟩
  have hx₀_tr₁ : Transcendental k₁ x₀ := fun ⟨p, hp0, hpeval⟩ ↦ hx_tr
    ⟨p.map (algebraMap k₁ Ω), fun h0 ↦ hp0 ((Polynomial.map_injective _
      (algebraMap k₁ Ω).injective) (h0.trans (Polynomial.map_zero _).symm)), by
      have h1 := congrArg (fun w : F₀ ↦ w.1) hpeval; rw [ZeroMemClass.coe_zero] at h1
      have h2 : Polynomial.aeval x (p.map (algebraMap k₁ Ω)) = (Polynomial.aeval x₀ p).1 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def,
          show (algebraMap Ω C.functionField).comp (algebraMap k₁ Ω) =
            F₀.subtype.comp (algebraMap k₁ F₀) by ext; rfl]
        exact (Polynomial.hom_eval₂ p (algebraMap k₁ F₀) F₀.subtype x₀).symm
      rw [h2, h1]⟩
  let C' : Scheme.{u} := twoChartModel (k := k₁) (F := F₀) hF₀_k₁ hx₀_tr₁.ne_zero
  have _ : IsProper (C' ↘ Spec (.of k₁)) := twoChartModel.isProper
  have _ : SmoothOfRelativeDimension 1 (C' ↘ Spec (.of k₁)) :=
    twoChartModel.smoothOfRelativeDimension_one_of_perfectField hx₀_tr₁
  have _ := SmoothOfRelativeDimension.smooth 1 (C' ↘ Spec (.of k₁))
  have _ : IsIntegral C' := inferInstance
  have hC'_bij : Function.Bijective (C' ↘ Spec (.of k₁)).appTop := by
    have h1 := C'.baseRingToGlobalSections_bijective_of_isIntegrallyClosedIn k₁
      (twoChartModel.isIntegrallyClosedIn_functionField hx₀_tr₁ hex₁)
    rw [show Scheme.Modules.baseRingToGlobalSections k₁ C' =
        (C' ↘ Spec (.of k₁)).appTop.hom.comp (Scheme.ΓSpecIso (.of k₁)).inv.hom from
      RingHom.ext fun c ↦ Scheme.Modules.baseRingToGlobalSections_apply k₁ C' c] at h1
    exact (Function.Bijective.of_comp_iff _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k₁)).inv)).mp h1
  have _ := geometricallyConnected_of_appTop_bijective (C' ↘ Spec (.of k₁)) hC'_bij
  have _ : GeometricallyIntegral (C' ↘ Spec (.of k₁)) := Smooth.geometricallyIntegral _
  let eC' : C'.functionField ≃ₐ[k₁] F₀ := twoChartModel.functionFieldEquiv hx₀_tr₁
  let ψ₀ := eC'.symm.toRingHom.comp (restrictToSubfield F₀ ψ_U hψ_mem)
  let φ_A : Spec C'.functionField ⟶ A.toScheme := Spec.map (CommRingCat.ofHom ψ₀) ≫ hU.fromSpec
  let φ_k₁ : Spec C'.functionField ⟶ Spec (.of k₁) :=
    C'.fromSpecStalk (genericPoint C') ≫ (C' ↘ Spec (.of k₁))
  have hφ_sq : φ_A ≫ A.toOver.hom = φ_k₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap k k₁)) := by
    have haux : ∀ (C'' : Scheme.{u}) [C''.Over (Spec (.of k₁))] [IsIntegral C'']
        (e : C''.functionField ≃ₐ[k₁] F₀),
        (Spec.map (CommRingCat.ofHom (e.symm.toRingHom.comp (restrictToSubfield F₀ ψ_U hψ_mem))) ≫
          hU.fromSpec) ≫ A.toOver.hom =
          (C''.fromSpecStalk (genericPoint C'') ≫ (C'' ↘ Spec (.of k₁))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap k k₁)) := by
      intro C'' _ _ e
      rw [Category.assoc, hU.fromSpec_comp_eq_SpecMap,
        Scheme.fromSpecStalk_genericPoint_comp_over k₁ C'', ← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; ext c
      change e.symm ⟨ψ_U (algebraMap k Γ(A.toScheme, U) c), _⟩ =
        algebraMap k₁ C''.functionField (algebraMap k k₁ c)
      rw [← e.symm.commutes (algebraMap k k₁ c)]; congr 1; apply Subtype.ext; exact hψ_k c
    exact haux C' eC'
  let φ := (isPullback_bcProj A k₁).lift φ_A φ_k₁ hφ_sq
  have hφ_over : φ ≫ (A.baseChange k₁).toOver.hom = φ_k₁ := (isPullback_bcProj A k₁).lift_snd _ _ _
  have _ : IsProper ((A.baseChange k₁).toScheme ↘ Spec (.of k₁)) := (A.baseChange k₁).isProper
  let f' := Scheme.homOfFunctionField (S := Spec (.of k₁))
    twoChartModel.valuationRing_stalk φ hφ_over
  have hf'_over : f'.IsOver (Spec (.of k₁)) := Scheme.isOver_homOfFunctionField ..
  have hf'_gen : C'.fromSpecStalk (genericPoint C') ≫ f' ≫ bcProj A k₁ =
      Spec.map (CommRingCat.ofHom ψ₀) ≫ hU.fromSpec :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ bcProj A k₁)
      (Scheme.fromSpecStalk_homOfFunctionField (S := Spec (.of k₁))
        twoChartModel.valuationRing_stalk φ hφ_over)).trans
      ((isPullback_bcProj A k₁).lift_fst _ _ _))
  obtain ⟨e, he_over, he_f⟩ := build_descended_curve_iso (k₁ := k₁) A C C' U hU f hf hξU F₀
    (fun _ ↦ rfl) x y hx_mem hy_mem hx_tr hy_prim eC' hψ_mem f' hf'_over hf'_gen
  exact ⟨k₁, inferInstance, C', inferInstance, inferInstance, inferInstance, inferInstance,
    f', hf'_over, e, he_over, he_f⟩
private lemma finiteDimensional_iSup_fin {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
    {r : ℕ} (L : Fin r → IntermediateField k Ω) (hL : ∀ i, FiniteDimensional k (L i)) :
    FiniteDimensional k (⨆ i, L i : IntermediateField k Ω) := by
  induction r with
  | zero =>
    rw [show (⨆ i : Fin 0, L i : IntermediateField k Ω) = ⊥ from
      eq_bot_iff.mpr (iSup_le fun i ↦ i.elim0)]; infer_instance
  | succ n ih =>
    have hsup : (⨆ i : Fin (n + 1), L i : IntermediateField k Ω) = L 0 ⊔ ⨆ j : Fin n, L j.succ :=
      le_antisymm (iSup_le fun i ↦ Fin.cases le_sup_left
        (fun j ↦ le_trans (le_iSup (fun m : Fin n ↦ L m.succ) j) le_sup_right) i)
        (sup_le (le_iSup L 0) (iSup_le fun j ↦ le_iSup L j.succ))
    rw [hsup]; have _ := hL 0; have _ := ih (fun j ↦ L j.succ) (fun j ↦ hL j.succ)
    exact IntermediateField.finiteDimensional_sup (L 0) (⨆ j : Fin n, L j.succ)


end FiniteFieldDescent

end PaperLib.AlgebraicGeometry.Cohomology.Etale
