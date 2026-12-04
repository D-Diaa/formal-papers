/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure.IgusaKroneckerBridge

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.Ring
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.GaussDivisorReduction
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularInfinityChart
import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Extension.Equiv
import TauCeti.NumberTheory.LocalField.Unramified.Existence

/-!
# Affine Chart Specialization, Diamond Reduction, and Mod-`ℓ` Hecke Charpoly

For level `L ≥ 4` (or `L ≥ 5`) and good primes `ℓ ∤ L`, this module proves under standard Lean
axioms:

1. **Affine chart places and diamond compatibility** (`localAffinePointToPlace`,
   `redPlace_localAffinePoint_compat`, `localAffinePointToPlace_ord_nonneg_and_pos_iff`,
   `localAffinePointToPlace_eq_iff`, `placeEvalCoordHom`, `placeEval_localAffinePoint`,
   `exists_localRingAt_algHom_of_redPlace_mem_affineChart`, `exists_finset_compl_affineChart`,
   `redPlace_diamondAut_of_mem_affineChart`, `redPicZero_diamondAut`).
2. **Mod-`ℓ` Hecke characteristic polynomial congruence** (`finite_nonMem_integers`,
   `charPolyHecke_tateLinComb_mod_ell`): for `L ≥ 5`, `ℓ ∤ L`, and `c_a, c_b : ℤ`, the
   characteristic polynomial of `y1RatHeckeComap₂ (c_a • a + c_b • b)` reduces modulo `ℓ` to
   `(X - g^ℓ)(X^ℓ - ⟨ℓ⟩ g)` with `ℓ`-integral denominators.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publ. Math. Soc.
  Japan **11**, Princeton Univ. Press (1971), Ch. 7 (MR314766).
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Math. Studies
  **108**, Princeton Univ. Press (1985), Ch. 3, 4, 8, 10 (MR772569).
-/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory IsLocalRing Limits NumberField
open PaperLib.GaloisRepresentation.ModularNewform
open AlgebraicPicardDescent CastelnuovoCorrespondence ConstantExtensionPlaces
  CorrSpanFunctoriality EichlerShimuraCongruence GaussDivisorReduction HeckeCorrRepresentation
  ModularCurveCover ModularCurveModel ModularCurvePicard ModularCurveReduction ModularCurveSpan
  ModularDivisorDescent ModularDivisorReduction ModularFiberIntegrality ModularInertiaTriviality
  ModularInfinityChart ModularInfinitySmooth ModularJLine ModularPicardReduction ModularProperModel
  ModularRigidifier RationalBaseModel RationalHeckeBase RationalHeckeModel SpanDivisorAction
  TateFieldPoints
open TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve
open scoped AlgebraicGeometry IntermediateField Matrix NumberField Polynomial TensorProduct
open scoped PaperLib.GaloisRepresentation.ModularNewform.ModularDivisorReduction ValuativeRel

namespace PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure

/-! ### 1. Affine Chart Specialization and Diamond Compatibility -/

section AffineChartAndDiamond

private lemma x1FiberAffine_sec_over (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S]
    (ψ : Y1CoordRing S L →ₐ[S] S) :
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ x1FiberAffineChart L ℓ h4 hℓL S ≫
      (X1Fiber L ℓ h4 hℓL S ↘ Spec (.of S)) = 𝟙 (Spec (.of S)) := by
  rw [x1FiberAffineChart_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    show ψ.toRingHom.comp (algebraMap S (Y1CoordRing S L)) = RingHom.id S from
      RingHom.ext ψ.commutes, CommRingCat.ofHom_id, Spec.map_id]

/-- Place on `Y₁(L)_K` associated to an affine `K`-point `φ : Y1CoordRing K L →ₐ[K] K`. -/
@[expose] def localAffinePointToPlace (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime]
    (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] (K : Type) [Field K] [IsAlgClosed K]
    [Algebra (ZLocAt ℓ) K] [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsDomain (Y1CoordRing K L)]
    (φ : Y1CoordRing K L →ₐ[K] K) : Place K (ModularCurveReduction.Y1FunctionField K L) :=
  sectionEquivY1Place L ℓ h4 hℓL K ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
    x1FiberAffineChart L ℓ h4 hℓL K, by rw [Category.assoc]; exact x1FiberAffine_sec_over ..⟩

/-- Compatibility of `redPlace` with specialization of a `LocalRingAt Q`-point of `Y₁(L)`. -/
theorem redPlace_localAffinePoint_compat (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] [Q.IsMaximal]
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (φ : Y1CoordRing (LocalRingAt Q) L →ₐ[LocalRingAt Q] LocalRingAt Q)
    (φK : Y1CoordRing (AlgebraicClosure ℚ) L →ₐ[AlgebraicClosure ℚ] AlgebraicClosure ℚ)
    (hφK : ∀ a, localRingAtToAlgClosure Q (φ a) =
      φK (y1CoordRingMap (localRingAtToAlgClosure Q) L h4 a))
    (φk : Y1CoordRing (ResidueFieldAt Q) L →ₐ[ResidueFieldAt Q] ResidueFieldAt Q)
    (hφk : ∀ a, localRingAtToResidueFieldAt Q (φ a) =
      φk (y1CoordRingMap (localRingAtToResidueFieldAt Q) L h4 a)) :
    redPlace L ℓ h4 hℓL Q (localAffinePointToPlace L ℓ h4 hℓL (AlgebraicClosure ℚ) φK) =
      localAffinePointToPlace L ℓ h4 hℓL (ResidueFieldAt Q) φk := by
  have instCharP : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
  let W := LocalRingAt Q; let Ω := AlgebraicClosure ℚ; let kQ := ResidueFieldAt Q
  let t : Spec (.of W) ⟶ X1Fiber L ℓ h4 hℓL W :=
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x1FiberAffineChart L ℓ h4 hℓL W
  have ht : t ≫ (X1Fiber L ℓ h4 hℓL W ↘ Spec (.of W)) = 𝟙 _ := by
    rw [Category.assoc]; exact x1FiberAffine_sec_over L ℓ h4 hℓL W φ
  have hbc (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] [Algebra W S]
      [IsScalarTower (ZLocAt ℓ) W S] (φS : Y1CoordRing S L →ₐ[S] S)
      (hφS : ∀ a, algebraMap W S (φ a) = φS (y1CoordRingMap (algebraMap W S) L h4 a)) :
      (⟨sectionBaseChange L ℓ h4 hℓL W S t ht, sectionBaseChange_over ..⟩ :
          {s : Spec (.of S) ⟶ X1Fiber L ℓ h4 hℓL S //
            s ≫ (X1Fiber L ℓ h4 hℓL S ↘ Spec (.of S)) = 𝟙 _}) =
        ⟨Spec.map (CommRingCat.ofHom φS.toRingHom) ≫ x1FiberAffineChart L ℓ h4 hℓL S,
          by rw [Category.assoc]; exact x1FiberAffine_sec_over ..⟩ := by
    apply Subtype.ext; refine (isPullback_x1Fiber L ℓ h4 hℓL S).hom_ext ?_ ?_
    · conv_lhs => rw [← x1FiberBaseChange_comp_fst L ℓ h4 hℓL W S]
      rw [← Category.assoc, sectionBaseChange_comp_baseChange, Category.assoc, Category.assoc,
        ← (isPullback_x1FiberAffineChart L ℓ h4 hℓL W).w, Category.assoc,
        ← (isPullback_x1FiberAffineChart L ℓ h4 hℓL S).w, ← Category.assoc, ← Category.assoc,
        ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2; apply CommRingCat.hom_ext; ext a
      change algebraMap W S (φ (y1CoordRingMap (algebraMap (ZLocAt ℓ) W) L h4 a)) =
        φS (y1CoordRingMap (algebraMap (ZLocAt ℓ) S) L h4 a)
      rw [hφS, ← RingHom.comp_apply, ← y1CoordRingMap_comp,
        IsScalarTower.algebraMap_eq (ZLocAt ℓ) W S]
    · rw [sectionBaseChange_over, Category.assoc]
      exact (x1FiberAffine_sec_over L ℓ h4 hℓL S φS).symm
  have hspec := redPlace_of_localSection L ℓ h4 hℓL Q t ht
  rw [hbc Ω φK hφK, hbc kQ φk hφk] at hspec; exact hspec

private lemma localAffinePoint_stalk_toPlace (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] (K : Type) [Field K] [IsAlgClosed K]
    [Algebra (ZLocAt ℓ) K] [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsDomain (Y1CoordRing K L)]
    (φ : Y1CoordRing K L →ₐ[K] K) :
    let XK := X1Fiber L ℓ h4 hℓL K; let j := x1FiberAffineChart L ℓ h4 hℓL K
    let v := localAffinePointToPlace L ℓ h4 hℓL K φ
    let x : CodimensionOnePoint XK := (codimOneEquivY1Place L ℓ h4 hℓL K).symm v
    ((x : XK) = (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j) (closedPoint K) ∧
      (x : XK) ∈ j ''ᵁ ⊤) ∧
      ∃ _ : IsDiscreteValuationRing (XK.presheaf.stalk (x : XK)),
        v = (XK.toPlace (k := K) (x : XK)).map
          (x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL K) := by
  let XK := X1Fiber L ℓ h4 hℓL K; let j := x1FiberAffineChart L ℓ h4 hℓL K
  let v := localAffinePointToPlace L ℓ h4 hℓL K φ
  let x : CodimensionOnePoint XK := (codimOneEquivY1Place L ℓ h4 hℓL K).symm v
  have hx_eq : (x : XK) = (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j) (closedPoint K) := by
    dsimp only [x, v, localAffinePointToPlace]
    rw [sectionEquivY1Place_apply, Equiv.symm_apply_apply, coe_sectionEquivCodimOne_apply]
  have instSep : XK.IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from (XK ↘ Spec (.of K))]; infer_instance⟩
  have hex : ValuativeCriterion.Existence (XK ↘ Spec (.of K)) :=
    (UniversallyClosed.eq_valuativeCriterion ▸
      (inferInstance : UniversallyClosed (XK ↘ Spec (.of K)))).1
  have _ := isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL K
  refine ⟨⟨hx_eq, hx_eq ▸ ⟨_, trivial, rfl⟩⟩,
    isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL K x, ?_⟩
  have h1 := ((codimOneEquivY1Place L ℓ h4 hℓL K).apply_symm_apply v).symm.trans
    (codimOneEquivY1Place_apply L ℓ h4 hℓL K hex x)
  rwa [Place.mapEquiv_apply, CodimensionOnePoint.equivPlace_apply] at h1

/-- Every affine `K`-point maps via `localAffinePointToPlace` into the affine chart `Y₁(L)_K`. -/
theorem localAffinePointToPlace_mem_affineChart (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] (K : Type) [Field K] [IsAlgClosed K]
    [Algebra (ZLocAt ℓ) K] [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsDomain (Y1CoordRing K L)]
    (φ : Y1CoordRing K L →ₐ[K] K) :
    ((codimOneEquivY1Place L ℓ h4 hℓL K).symm (localAffinePointToPlace L ℓ h4 hℓL K φ) :
      X1Fiber L ℓ h4 hℓL K) ∈ (x1FiberAffineChart L ℓ h4 hℓL K).opensRange := by
  obtain ⟨y, _, hy⟩ := (localAffinePoint_stalk_toPlace L ℓ h4 hℓL K φ).1.2
  exact ⟨y, hy⟩

/-- Valuation characterization of `localAffinePointToPlace`: regular functions have valuation
`≤ 1` and strictly `< 1` iff they vanish at `φ`. -/
theorem localAffinePointToPlace_ord_nonneg_and_pos_iff (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime]
    (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] (K : Type) [Field K] [IsAlgClosed K]
    [Algebra (ZLocAt ℓ) K] [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsDomain (Y1CoordRing K L)]
    (φ : Y1CoordRing K L →ₐ[K] K) (a : Y1CoordRing K L) :
    (localAffinePointToPlace L ℓ h4 hℓL K φ).valuation
        (algebraMap (Y1CoordRing K L) (ModularCurveReduction.Y1FunctionField K L) a) ≤ 1 ∧
      ((localAffinePointToPlace L ℓ h4 hℓL K φ).valuation
          (algebraMap (Y1CoordRing K L) (ModularCurveReduction.Y1FunctionField K L) a) < 1 ↔
        φ a = 0) := by
  let XK := X1Fiber L ℓ h4 hℓL K; let j := x1FiberAffineChart L ℓ h4 hℓL K; let U := j ''ᵁ ⊤
  let A := Y1CoordRing K L; let F := ModularCurveReduction.Y1FunctionField K L
  let v := localAffinePointToPlace L ℓ h4 hℓL K φ; let θ := x1FiberAffineSectionsEquiv L ℓ h4 hℓL K
  let x : CodimensionOnePoint XK := (codimOneEquivY1Place L ℓ h4 hℓL K).symm v
  obtain ⟨⟨hx_eq, hxU⟩, instDVR, hv_eq⟩ := localAffinePoint_stalk_toPlace L ℓ h4 hℓL K φ
  let s : Γ(XK, U) := θ.symm a
  have hgerm : x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL K (XK.germToFunctionField U s) =
      algebraMap A F a := by rw [x1FiberFunctionFieldEquivExplicit_germ, RingEquiv.apply_symm_apply]
  let g := XK.presheaf.germ U (x : XK) hxU s
  have hval_stalk : v.valuation (algebraMap A F a) =
      (XK.toPlace (k := K) (x : XK)).valuation (algebraMap _ XK.functionField g) := by
    dsimp only [v]
    rw [← hgerm, hv_eq, Place.valuation_map, AlgEquiv.symm_apply_apply,
      XK.algebraMap_germ_eq_germToFunctionField hxU]
  have hmem_int := XK.algebraMap_stalk_mem_toPlace_integers (k := K) (x : XK) g
  refine ⟨by rw [hval_stalk]; exact (XK.toPlace (k := K) (x : XK)).mem_integers_iff.mp hmem_int, ?_⟩
  rw [hval_stalk]
  have hlt_iff : (XK.toPlace (k := K) (x : XK)).valuation (algebraMap _ XK.functionField g) < 1 ↔
      ¬ IsUnit g := by
    rw [show (¬ IsUnit g) ↔ g ∈ maximalIdeal _ from (mem_maximalIdeal _).symm,
      ← (XK.toPlace (k := K) (x : XK)).mem_maximalIdeal_iff_valuation_lt_one (f := ⟨_, hmem_int⟩),
      show (⟨algebraMap _ XK.functionField g, hmem_int⟩ : (XK.toPlace (k := K) (x : XK)).integers) =
        XK.stalkToPlaceIntegersAlgEquiv (k := K) (x : XK) g from
          Subtype.ext (XK.coe_stalkToPlaceIntegersAlgEquiv (k := K) (x : XK) g).symm]
    exact ⟨fun hm hu ↦ hm (hu.map _), fun hm hu ↦ hm <| by
      simpa using hu.map (XK.stalkToPlaceIntegersAlgEquiv (k := K) (x : XK)).symm.toRingHom⟩
  rw [hlt_iff, ← XK.mem_basicOpen s (x : XK) hxU]
  have hmem_basic : (x : XK) ∈ XK.basicOpen s ↔ φ a ≠ 0 := by
    let x0 : Spec (.of K) := closedPoint K; let φSpec := Spec.map (CommRingCat.ofHom φ.toRingHom)
    rw [hx_eq]
    change (φSpec ≫ j) x0 ∈ XK.basicOpen s ↔ φ a ≠ 0
    rw [Scheme.Hom.comp_apply, ← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen,
      ← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen]
    have hpre : j ⁻¹ᵁ U = ⊤ := Scheme.Hom.preimage_image_eq j ⊤
    have happ : (j.app U).hom s = ((Spec (.of A)).presheaf.map (eqToHom hpre).op).hom
        ((Scheme.ΓSpecIso (.of A)).inv.hom a) := by
      have h1 := congrArg (Scheme.ΓSpecIso (.of A)).inv.hom
        ((x1FiberAffineSectionsEquiv_apply L ℓ h4 hℓL K s).symm.trans
          (RingEquiv.apply_symm_apply θ a))
      rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Category.assoc, Iso.hom_inv_id,
        Category.comp_id] at h1
      rw [← h1, show j.app U = (j.appIso ⊤).hom ≫ (Spec (.of A)).presheaf.map (eqToHom hpre).op by
        rw [Scheme.Hom.appIso_hom, Category.assoc, ← CategoryTheory.Functor.map_comp, ← op_comp,
          eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id, Category.comp_id]]; rfl
    have hmap : (φSpec.app (j ⁻¹ᵁ U)).hom ((j.app U).hom s) =
        ((Spec (.of K)).presheaf.map (homOfLE le_top).op).hom
          ((Scheme.ΓSpecIso (.of K)).inv.hom (φ a)) := by
      rw [happ]
      have hn := congrArg (fun f : Γ(Spec (.of A), ⊤) ⟶ Γ(Spec (.of K), φSpec ⁻¹ᵁ j ⁻¹ᵁ U) ↦
        f.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a)) (φSpec.naturality (eqToHom hpre).op)
      have hnat := congrArg (fun f : CommRingCat.of A ⟶ _ ↦ f.hom a)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom)).symm
      exact hn.symm.trans <| congrArg ((Spec (.of K)).presheaf.map (homOfLE le_top).op).hom hnat
    rw [hmap, Scheme.basicOpen_res, show (x0 ∈ (φSpec ⁻¹ᵁ j ⁻¹ᵁ U) ⊓
        (Spec (.of K)).basicOpen ((Scheme.ΓSpecIso (.of K)).inv.hom (φ a))) ↔
        x0 ∈ (Spec (.of K)).basicOpen ((Scheme.ΓSpecIso (.of K)).inv.hom (φ a)) from
          ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [hpre]; trivial, h⟩⟩]
    exact ⟨fun hm h0 ↦ by rw [h0, map_zero, Scheme.basicOpen_zero] at hm; exact hm, fun hne ↦ by
      rw [Scheme.mem_basicOpen (Spec (.of K)) ((Scheme.ΓSpecIso (.of K)).inv.hom (φ a)) x0 trivial]
      exact ((isUnit_iff_ne_zero.mpr hne).map (Scheme.ΓSpecIso (.of K)).inv.hom).map _⟩
  exact hmem_basic.not.trans not_not

/-- Uniqueness criterion identifying a place `v` with `localAffinePointToPlace φ`. -/
theorem localAffinePointToPlace_eq_iff (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] (K : Type) [Field K] [IsAlgClosed K]
    [Algebra (ZLocAt ℓ) K] [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsDomain (Y1CoordRing K L)]
    (φ : Y1CoordRing K L →ₐ[K] K) (v : Place K (ModularCurveReduction.Y1FunctionField K L)) :
    v = localAffinePointToPlace L ℓ h4 hℓL K φ ↔
      ∀ a : Y1CoordRing K L,
        v.valuation (algebraMap (Y1CoordRing K L) _ a) ≤ 1 ∧
        (v.valuation (algebraMap (Y1CoordRing K L) _ a) < 1 ↔ φ a = 0) := by
  refine ⟨fun h a ↦ h ▸ localAffinePointToPlace_ord_nonneg_and_pos_iff L ℓ h4 hℓL K φ a,
    fun hv ↦ ?_⟩
  let XK := X1Fiber L ℓ h4 hℓL K; let j := x1FiberAffineChart L ℓ h4 hℓL K; let U := j ''ᵁ ⊤
  let A := Y1CoordRing K L; let F := ModularCurveReduction.Y1FunctionField K L
  let w := localAffinePointToPlace L ℓ h4 hℓL K φ; let θ := x1FiberAffineSectionsEquiv L ℓ h4 hℓL K
  let x : CodimensionOnePoint XK := (codimOneEquivY1Place L ℓ h4 hℓL K).symm w
  obtain ⟨⟨_, hxU⟩, instDVR, hw_eq⟩ := localAffinePoint_stalk_toPlace L ℓ h4 hℓL K φ
  have hU : IsAffineOpen U := (isAffineOpen_top _).image_of_isOpenImmersion j
  let instAlgU : Algebra Γ(XK, U) (XK.presheaf.stalk (x : XK)) :=
    (XK.presheaf.germ U (x : XK) hxU).hom.toAlgebra
  have instLoc : IsLocalization.AtPrime (XK.presheaf.stalk (x : XK))
      (hU.primeIdealOf ⟨(x : XK), hxU⟩).asIdeal := hU.isLocalization_stalk ⟨(x : XK), hxU⟩
  refine (Place.eq_of_integers_le (P := w) (Q := v) fun z hz ↦ ?_).symm
  dsimp only [w] at hz
  rw [hw_eq, Place.mem_integers_map_iff,
    XK.mem_toPlace_integers_iff_exists_stalk (k := K) (x : XK)] at hz
  obtain ⟨g, hg⟩ := hz
  obtain ⟨⟨s_a, s_s⟩, hgs⟩ :=
    IsLocalization.surj (hU.primeIdealOf ⟨(x : XK), hxU⟩).asIdeal.primeCompl g
  have hprod_ff : z * algebraMap A F (θ s_s.1) = algebraMap A F (θ s_a) := by
    have h1 := congrArg (algebraMap (XK.presheaf.stalk (x : XK)) XK.functionField) hgs
    simp only [map_mul] at h1
    change algebraMap _ XK.functionField g * algebraMap _ XK.functionField
        (XK.presheaf.germ U (x : XK) hxU s_s.1) =
      algebraMap _ XK.functionField (XK.presheaf.germ U (x : XK) hxU s_a) at h1
    rw [XK.algebraMap_germ_eq_germToFunctionField hxU,
      XK.algebraMap_germ_eq_germToFunctionField hxU, hg] at h1
    have h2 := congrArg (x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL K) h1
    rwa [map_mul, AlgEquiv.apply_symm_apply, x1FiberFunctionFieldEquivExplicit_germ,
      x1FiberFunctionFieldEquivExplicit_germ] at h2
  have hφs_ne : φ (θ s_s.1) ≠ 0 := fun h0 ↦ by
    have hlt : w.valuation (algebraMap A F (θ s_s.1)) < 1 :=
      (localAffinePointToPlace_ord_nonneg_and_pos_iff L ℓ h4 hℓL K φ (θ s_s.1)).2.mpr h0
    dsimp only [w] at hlt
    rw [← x1FiberFunctionFieldEquivExplicit_germ L ℓ h4 hℓL K s_s.1, hw_eq, Place.valuation_map,
      AlgEquiv.symm_apply_apply, ← XK.algebraMap_germ_eq_germToFunctionField hxU] at hlt
    let gs := XK.presheaf.germ U (x : XK) hxU s_s.1
    have hmem_int := XK.algebraMap_stalk_mem_toPlace_integers (k := K) (x : XK) gs
    have hm := (XK.toPlace (k := K) (x : XK)).mem_maximalIdeal_iff_valuation_lt_one
      (f := ⟨_, hmem_int⟩) |>.mpr hlt
    rw [show (⟨algebraMap _ XK.functionField gs, hmem_int⟩ :
        (XK.toPlace (k := K) (x : XK)).integers) =
        XK.stalkToPlaceIntegersAlgEquiv (k := K) (x : XK) gs from
          Subtype.ext (XK.coe_stalkToPlaceIntegersAlgEquiv (k := K) (x : XK) gs).symm] at hm
    exact hm (((XK.mem_basicOpen s_s.1 (x : XK) hxU).mp
      ((hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨(x : XK), hxU⟩ s_s.1).mpr s_s.2)).map _)
  have hvs_eq : v.valuation (algebraMap A F (θ s_s.1)) = 1 :=
    le_antisymm (hv (θ s_s.1)).1 (not_lt.mp (mt (hv (θ s_s.1)).2.mp hφs_ne))
  refine v.mem_integers_iff.mpr ?_
  have hmul := congrArg v.valuation hprod_ff
  rw [map_mul, hvs_eq, _root_.mul_one] at hmul; exact hmul.le.trans (hv (θ s_a)).1

/-- Induced `K`-algebra evaluation homomorphism `Y1CoordRing K L →ₐ[K] K` at a place `P` where
every coordinate function is integral. -/
def placeEvalCoordHom (L : ℕ) [NeZero L] (K : Type) [Field K] [IsAlgClosed K]
    [IsDomain (Y1CoordRing K L)]
    (hFK : IsFunctionField K (ModularCurveReduction.Y1FunctionField K L))
    (P : Place K (ModularCurveReduction.Y1FunctionField K L))
    (hmem : ∀ x : Y1CoordRing K L, algebraMap (Y1CoordRing K L) _ x ∈ P.integers) :
    Y1CoordRing K L →ₐ[K] K where
  toFun x := placeEval hFK P ⟨algebraMap (Y1CoordRing K L) _ x, hmem x⟩
  map_one' := (congrArg (placeEval hFK P) (Subtype.ext (map_one _) :
    (⟨algebraMap _ _ 1, hmem 1⟩ : P.integers) = 1)).trans (placeEval hFK P).map_one
  map_mul' x y := (congrArg (placeEval hFK P) (Subtype.ext (map_mul _ x y) :
    (⟨algebraMap _ _ (x * y), hmem (x * y)⟩ : P.integers) = ⟨_, hmem x⟩ * ⟨_, hmem y⟩)).trans
    ((placeEval hFK P).map_mul _ _)
  map_zero' := (congrArg (placeEval hFK P) (Subtype.ext (map_zero _) :
    (⟨algebraMap _ _ 0, hmem 0⟩ : P.integers) = 0)).trans (placeEval hFK P).map_zero
  map_add' x y := (congrArg (placeEval hFK P) (Subtype.ext (map_add _ x y) :
    (⟨algebraMap _ _ (x + y), hmem (x + y)⟩ : P.integers) = ⟨_, hmem x⟩ + ⟨_, hmem y⟩)).trans
    ((placeEval hFK P).map_add _ _)
  commutes' c := (congrArg (placeEval hFK P) (Subtype.ext
    (IsScalarTower.algebraMap_apply K (Y1CoordRing K L) _ c).symm :
    (⟨algebraMap _ _ (algebraMap K _ c), hmem _⟩ : P.integers) =
      algebraMap K P.integers c)).trans ((placeEval hFK P).commutes c)

@[simp]
theorem placeEvalCoordHom_apply (L : ℕ) [NeZero L] (K : Type) [Field K] [IsAlgClosed K]
    [IsDomain (Y1CoordRing K L)]
    (hFK : IsFunctionField K (ModularCurveReduction.Y1FunctionField K L))
    (P : Place K (ModularCurveReduction.Y1FunctionField K L))
    (hmem : ∀ x : Y1CoordRing K L, algebraMap (Y1CoordRing K L) _ x ∈ P.integers)
    (x : Y1CoordRing K L) :
    placeEvalCoordHom L K hFK P hmem x =
      placeEval hFK P ⟨algebraMap (Y1CoordRing K L) _ x, hmem x⟩ := by rfl

/-- Evaluation of regular functions at `localAffinePointToPlace φ` recovers `φ`. -/
theorem placeEval_localAffinePoint {L ℓ : ℕ} [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] (K : Type) [Field K] [IsAlgClosed K]
    [Algebra (ZLocAt ℓ) K] [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsDomain (Y1CoordRing K L)]
    (hFK : IsFunctionField K (ModularCurveReduction.Y1FunctionField K L))
    (φ : Y1CoordRing K L →ₐ[K] K) (a : Y1CoordRing K L) :
    ∃ ha : algebraMap (Y1CoordRing K L) _ a ∈
        (localAffinePointToPlace L ℓ h4 hℓL K φ).integers,
      placeEval hFK (localAffinePointToPlace L ℓ h4 hℓL K φ)
        ⟨algebraMap (Y1CoordRing K L) _ a, ha⟩ = φ a := by
  let P := localAffinePointToPlace L ℓ h4 hℓL K φ
  have ha : algebraMap (Y1CoordRing K L) _ a ∈ P.integers :=
    P.mem_integers_iff.mpr (localAffinePointToPlace_ord_nonneg_and_pos_iff L ℓ h4 hℓL K φ a).1
  refine ⟨ha, ?_⟩
  have hlt : P.valuation ((⟨algebraMap _ _ a, ha⟩ - algebraMap K P.integers (φ a) : P.integers) :
      ModularCurveReduction.Y1FunctionField K L) < 1 := by
    rw [show ((⟨algebraMap _ _ a, ha⟩ - algebraMap K P.integers (φ a) : P.integers) :
        ModularCurveReduction.Y1FunctionField K L) =
        algebraMap (Y1CoordRing K L) _ (a - algebraMap K _ (φ a)) by
      rw [map_sub, ← IsScalarTower.algebraMap_apply K (Y1CoordRing K L)]; rfl]
    exact (localAffinePointToPlace_ord_nonneg_and_pos_iff L ℓ h4 hℓL K φ _).2.mpr (by
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self])
  have h0 := (placeEval_eq_zero_iff hFK P
      (⟨algebraMap _ _ a, ha⟩ - algebraMap K P.integers (φ a))).mpr
    (P.mem_maximalIdeal_iff_valuation_lt_one.mpr hlt)
  rw [map_sub, AlgHom.commutes] at h0; exact sub_eq_zero.mp h0

private def baseChangeY1AlgHom {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R))
    (φ : Y1CoordRing R L →ₐ[R] R) : Y1CoordRing S L →ₐ[S] S :=
  let liftR := Algebra.TensorProduct.lift (AlgHom.id R S) ((Algebra.ofId R S).comp φ)
    fun _ _ ↦ Commute.all _ _
  ({ toRingHom := liftR.toRingHom
     commutes' := fun s ↦ by change liftR (s ⊗ₜ[R] 1) = s; simp [liftR] } :
      S ⊗[R] Y1CoordRing R L →ₐ[S] S).comp
    (y1CoordRingBaseChangeEquiv R S L h4 hLR).symm.toAlgHom

private theorem baseChangeY1AlgHom_map {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) (φ : Y1CoordRing R L →ₐ[R] R)
    (a : Y1CoordRing R L) :
    baseChangeY1AlgHom L h4 hLR φ (y1CoordRingMap (algebraMap R S) L h4 a) =
      algebraMap R S (φ a) := by
  have h1 : y1CoordRingMap (algebraMap R S) L h4 a =
      y1CoordRingBaseChangeEquiv R S L h4 hLR (1 ⊗ₜ[R] a) := by
    rw [y1CoordRingBaseChangeEquiv_tmul, map_one, _root_.one_mul]
  rw [h1]
  change Algebra.TensorProduct.lift (AlgHom.id R S) ((Algebra.ofId R S).comp φ)
    (fun _ _ ↦ Commute.all _ _) ((y1CoordRingBaseChangeEquiv R S L h4 hLR).symm
      (y1CoordRingBaseChangeEquiv R S L h4 hLR _)) = _
  rw [AlgEquiv.symm_apply_apply]; simp

/-- Lifting an affine-chart place of `Y₁(L)_{ℚ̄}` to a `LocalRingAt Q`-valued point of `Y₁(L)`. -/
theorem exists_localRingAt_algHom_of_redPlace_mem_affineChart
    (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)] (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] [Q.IsMaximal]
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (v : Place (AlgebraicClosure ℚ) (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (hv : ((codimOneEquivY1Place L ℓ h4 hℓL (ResidueFieldAt Q)).symm
      (redPlace L ℓ h4 hℓL Q v) : X1Fiber L ℓ h4 hℓL (ResidueFieldAt Q)) ∈
      (x1FiberAffineChart L ℓ h4 hℓL (ResidueFieldAt Q)).opensRange) :
    ∃ (φ : Y1CoordRing (LocalRingAt Q) L →ₐ[LocalRingAt Q] LocalRingAt Q)
      (φK : Y1CoordRing (AlgebraicClosure ℚ) L →ₐ[AlgebraicClosure ℚ] AlgebraicClosure ℚ)
      (φk : Y1CoordRing (ResidueFieldAt Q) L →ₐ[ResidueFieldAt Q] ResidueFieldAt Q),
      (∀ a : Y1CoordRing (LocalRingAt Q) L,
        localRingAtToAlgClosure Q (φ a) =
          φK (y1CoordRingMap (localRingAtToAlgClosure Q) L h4 a)) ∧
      (∀ a : Y1CoordRing (LocalRingAt Q) L,
        localRingAtToResidueFieldAt Q (φ a) =
          φk (y1CoordRingMap (localRingAtToResidueFieldAt Q) L h4 a)) ∧
      localAffinePointToPlace L ℓ h4 hℓL (AlgebraicClosure ℚ) φK = v ∧
      localAffinePointToPlace L ℓ h4 hℓL (ResidueFieldAt Q) φk = redPlace L ℓ h4 hℓL Q v := by
  let W := LocalRingAt Q; let Ω := AlgebraicClosure ℚ; let kQ := ResidueFieldAt Q
  let t := placeToLocalSection L ℓ h4 hℓL Q v
  let sK := sectionBaseChange L ℓ h4 hℓL W Ω t.1 t.2
  let sk := sectionBaseChange L ℓ h4 hℓL W kQ t.1 t.2
  have hsk_pt : sk (closedPoint kQ) ∈ (x1FiberAffineChart L ℓ h4 hℓL kQ).opensRange := by
    have hred_eq : redPlace L ℓ h4 hℓL Q v =
        sectionEquivY1Place L ℓ h4 hℓL kQ ⟨sk, sectionBaseChange_over ..⟩ := by
      have h0 := redPlace_of_localSection L ℓ h4 hℓL Q t.1 t.2
      rw [show (⟨sK, sectionBaseChange_over ..⟩ : _) =
          (sectionEquivY1Place L ℓ h4 hℓL Ω).symm v from
            Subtype.ext (placeToLocalSection_generic L ℓ h4 hℓL Q v), Equiv.apply_symm_apply] at h0
      exact h0
    rwa [← show ((codimOneEquivY1Place L ℓ h4 hℓL kQ).symm (redPlace L ℓ h4 hℓL Q v) :
        X1Fiber L ℓ h4 hℓL kQ) = sk (closedPoint kQ) by
      rw [hred_eq, sectionEquivY1Place_apply, Equiv.symm_apply_apply,
        coe_sectionEquivCodimOne_apply]]
  have hchart_bc (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] [Algebra W S]
      [IsScalarTower (ZLocAt ℓ) W S] :
      x1FiberAffineChart L ℓ h4 hℓL S ≫ x1FiberBaseChange L ℓ h4 hℓL W S =
        Spec.map (CommRingCat.ofHom (y1CoordRingMap (algebraMap W S) L h4)) ≫
          x1FiberAffineChart L ℓ h4 hℓL W := by
    refine (isPullback_x1Fiber L ℓ h4 hℓL W).hom_ext ?_ ?_
    · rw [Category.assoc, x1FiberBaseChange_comp_fst,
        ← (isPullback_x1FiberAffineChart L ℓ h4 hℓL S).w, Category.assoc,
        ← (isPullback_x1FiberAffineChart L ℓ h4 hℓL W).w, ← Spec.map_comp_assoc,
        ← CommRingCat.ofHom_comp, ← y1CoordRingMap_comp, IsScalarTower.algebraMap_eq (ZLocAt ℓ) W S]
    · rw [Category.assoc, x1FiberBaseChange_comp_over, ← Category.assoc, x1FiberAffineChart_over,
        Category.assoc, x1FiberAffineChart_over, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 1; apply CommRingCat.hom_ext; ext c
      exact (y1CoordRingMap_algebraMap (algebraMap W S) L h4 c).symm
  have hclosed_map :
      Spec.map (CommRingCat.ofHom (localRingAtToResidueFieldAt Q)) (closedPoint kQ) =
        closedPoint W := by
    apply PrimeSpectrum.ext; ext x
    change localRingAtToResidueFieldAt Q x ∈ maximalIdeal kQ ↔ x ∈ maximalIdeal W
    rw [maximalIdeal_eq_bot, Ideal.mem_bot, ← localRingAtResidueEquiv_residue Q x,
      map_eq_zero_iff _ (RingEquiv.injective _), residue_eq_zero_iff]
  have ht_closed : t.1 (closedPoint W) ∈ (x1FiberAffineChart L ℓ h4 hℓL W).opensRange := by
    rcases hsk_pt with ⟨y, hy⟩
    have h1 : x1FiberBaseChange L ℓ h4 hℓL W kQ (sk (closedPoint kQ)) = t.1 (closedPoint W) := by
      have hcomp := congrArg (fun g : Spec (.of kQ) ⟶ X1Fiber L ℓ h4 hℓL W ↦ g (closedPoint kQ))
        (sectionBaseChange_comp_baseChange L ℓ h4 hℓL W kQ t.1 t.2)
      change x1FiberBaseChange L ℓ h4 hℓL W kQ (sk (closedPoint kQ)) =
        t.1 (Spec.map (CommRingCat.ofHom (localRingAtToResidueFieldAt Q)) (closedPoint kQ)) at hcomp
      rwa [hclosed_map] at hcomp
    rw [← h1, ← hy]
    have hcomp := congrArg (fun g : Spec (.of (Y1CoordRing kQ L)) ⟶ X1Fiber L ℓ h4 hℓL W ↦ g y)
      (hchart_bc kQ)
    change x1FiberBaseChange L ℓ h4 hℓL W kQ (x1FiberAffineChart L ℓ h4 hℓL kQ y) =
      x1FiberAffineChart L ℓ h4 hℓL W (Spec.map (CommRingCat.ofHom
        (y1CoordRingMap (localRingAtToResidueFieldAt Q) L h4)) y) at hcomp
    rw [hcomp]; exact ⟨_, rfl⟩
  have hrange : Set.range t.1 ⊆ Set.range (x1FiberAffineChart L ℓ h4 hℓL W) := by
    rintro _ ⟨p, rfl⟩
    exact ((specializes_closedPoint p).map t.1.continuous).mem_open
      (x1FiberAffineChart L ℓ h4 hℓL W).opensRange.isOpen ht_closed
  let t_aff := IsOpenImmersion.lift (x1FiberAffineChart L ℓ h4 hℓL W) t.1 hrange
  have ht_aff := IsOpenImmersion.lift_fac (x1FiberAffineChart L ℓ h4 hℓL W) t.1 hrange
  let φ_hom : Y1CoordRing W L →+* W := (Spec.preimage t_aff).hom
  have hφ_spec : Spec.map (CommRingCat.ofHom φ_hom) = t_aff := Spec.map_preimage t_aff
  have hφ_comp : φ_hom.comp (algebraMap W (Y1CoordRing W L)) = RingHom.id W :=
    congrArg CommRingCat.Hom.hom <| Spec.map_injective (by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, hφ_spec, CommRingCat.ofHom_id, Spec.map_id,
        ← x1FiberAffineChart_over L ℓ h4 hℓL W, ← Category.assoc, ht_aff, t.2] :
      Spec.map (CommRingCat.ofHom (φ_hom.comp (algebraMap W (Y1CoordRing W L)))) =
        Spec.map (CommRingCat.ofHom (RingHom.id W)))
  let φ : Y1CoordRing W L →ₐ[W] W := { toRingHom := φ_hom, commutes' := RingHom.congr_fun hφ_comp }
  have hLW : IsUnit (L : W) := by
    simpa only [map_natCast] using
      (isUnit_natCast_zLocAt L ℓ hℓL).map (zLocAtToLocalRingAt (ℓ := ℓ) Q)
  let φK := baseChangeY1AlgHom (S := Ω) L h4 hLW φ
  let φk := baseChangeY1AlgHom (S := kQ) L h4 hLW φ
  have hφK (a) := (baseChangeY1AlgHom_map (R := W) (S := Ω) L h4 hLW φ a).symm
  have hφk (a) := (baseChangeY1AlgHom_map (R := W) (S := kQ) L h4 hLW φ a).symm
  have hsK_eq :
      Spec.map (CommRingCat.ofHom φK.toRingHom) ≫ x1FiberAffineChart L ℓ h4 hℓL Ω = sK := by
    refine (isPullback_x1FiberBaseChange L ℓ h4 hℓL W Ω).hom_ext ?_ ?_
    · rw [Category.assoc, hchart_bc Ω, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
        sectionBaseChange_comp_baseChange, ← ht_aff]
      change _ = Spec.map _ ≫ t_aff ≫ x1FiberAffineChart L ℓ h4 hℓL W
      rw [← hφ_spec, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
      congr 2; apply CommRingCat.hom_ext; ext a; exact (hφK a).symm
    · rw [Category.assoc]; exact (x1FiberAffine_sec_over L ℓ h4 hℓL Ω φK).trans
        (sectionBaseChange_over L ℓ h4 hℓL W Ω t.1 t.2).symm
  have hv_eq : localAffinePointToPlace L ℓ h4 hℓL Ω φK = v := by
    change sectionEquivY1Place L ℓ h4 hℓL Ω _ = v
    rw [show (⟨Spec.map (CommRingCat.ofHom φK.toRingHom) ≫ x1FiberAffineChart L ℓ h4 hℓL Ω,
        by rw [hsK_eq]; exact sectionBaseChange_over ..⟩ : _) =
        (sectionEquivY1Place L ℓ h4 hℓL Ω).symm v from
          Subtype.ext (hsK_eq.trans (placeToLocalSection_generic L ℓ h4 hℓL Q v)),
      Equiv.apply_symm_apply]
  exact ⟨φ, φK, φk, hφK, hφk, hv_eq,
    hv_eq ▸ (redPlace_localAffinePoint_compat L ℓ h4 hℓL Q φ φK hφK φk hφk).symm⟩

/-- Finiteness of the complement of the affine modular chart `Y₁(L)_K ↪ X₁(L)_K`. -/
theorem exists_finset_compl_affineChart (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] (K : Type) [Field K] [IsAlgClosed K]
    [Algebra (ZLocAt ℓ) K] [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsDomain (Y1CoordRing K L)]
    (hFK : IsFunctionField K (ModularCurveReduction.Y1FunctionField K L)) (hLK : IsUnit (L : K)) :
    ∃ B : Finset (Place K (ModularCurveReduction.Y1FunctionField K L)),
      ∀ w : Place K (ModularCurveReduction.Y1FunctionField K L), w ∉ B →
        ((codimOneEquivY1Place L ℓ h4 hℓL K).symm w : X1Fiber L ℓ h4 hℓL K) ∈
          (x1FiberAffineChart L ℓ h4 hℓL K).opensRange := by
  classical
  let A := Y1CoordRing K L; let F := ModularCurveReduction.Y1FunctionField K L
  let ι : A →+* F := algebraMap A F
  have instSm : Algebra.Smooth K A := smooth_y1CoordRing_of_isUnit K L h4 hLK
  obtain ⟨G, hG⟩ := (inferInstance : Algebra.FiniteType K A).out
  refine ⟨G.biUnion fun g ↦ if h0 : g = 0 then ∅ else (Divisor.principal hFK (Units.mk0 (ι g)
    ((IsFractionRing.injective A F |>.ne_iff' (map_zero _)).mpr h0))).support, fun w hw ↦ ?_⟩
  have hmem : ∀ a : A, ι a ∈ w.integers := fun a ↦
    Algebra.adjoin_induction
      (fun g hg ↦ by
        by_cases h0 : g = 0
        · subst h0; rw [map_zero]; exact w.integers.zero_mem
        · rw [Place.mem_integers_iff_ord_nonneg]
          have hord0 : w.ord (ι g) = 0 := by
            by_contra hne
            have hm : w ∈ (Divisor.principal hFK (Units.mk0 (ι g)
                ((IsFractionRing.injective A F |>.ne_iff' (map_zero _)).mpr h0))).support := by
              rw [Finsupp.mem_support_iff]; change WeilDivisor.coeff (Divisor.principal hFK _) w ≠ 0
              rw [Divisor.coeff_principal]; exact hne
            exact hw (Finset.mem_biUnion.mpr ⟨g, hg, by simp [h0, hm]⟩)
          omega)
      (fun c ↦ by rw [← IsScalarTower.algebraMap_apply K A F]; exact w.algebraMap_mem_integers c)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb) (hG.symm ▸ Algebra.mem_top : a ∈ _)
  let φ := placeEvalCoordHom L K hFK w hmem
  rw [(localAffinePointToPlace_eq_iff L ℓ h4 hℓL K φ w).mpr fun a ↦ ⟨w.mem_integers_iff.mp (hmem a),
    (w.mem_maximalIdeal_iff_valuation_lt_one (f := ⟨ι a, hmem a⟩)).symm.trans
      (placeEval_eq_zero_iff hFK w ⟨ι a, hmem a⟩).symm⟩]
  dsimp only [localAffinePointToPlace]
  rw [sectionEquivY1Place_apply, Equiv.symm_apply_apply, coe_sectionEquivCodimOne_apply]
  exact ⟨_, rfl⟩

/-- Valuation evaluation of `placeEquivOfAlgEquiv`. -/
theorem placeEquivOfAlgEquiv_valuation {k F₁ F₂ : Type*} [Field k] [Field F₁] [Field F₂]
    [Algebra k F₁] [Algebra k F₂] (e : F₁ ≃ₐ[k] F₂) (P : Place k F₁) (x : F₂) :
    (placeEquivOfAlgEquiv e P).valuation x = P.valuation (e.symm x) :=
  Place.valuation_equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv (fun _ ↦ by simp) P x

/-- Divisor-class action of `degreeZeroClassGroupEquivOfAlgEquiv` over any function field. -/
theorem degreeZeroClassGroupEquivOfAlgEquiv_divisorClass_algClosed {k F : Type*} [Field k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (e : F ≃ₐ[k] F) (D : Divisor k F)
    (hD : Divisor.degree D = 0) :
    (degreeZeroClassGroupEquivOfAlgEquiv hF hF e
        ⟨(Place.orderSystem hF).divisorClass D, by
          rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD⟩).1 =
      (Place.orderSystem hF).divisorClass (Finsupp.domCongr (placeEquivOfAlgEquiv e) D) := by
  refine (Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply (RingEquiv.refl k)
    e.toRingEquiv (fun c ↦ e.commutes c) hF hF
    ⟨(Place.orderSystem hF).divisorClass D, by
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD⟩).trans <|
    (Divisor.classGroupEquivOfRingEquiv_divisorClass (RingEquiv.refl k)
      e.toRingEquiv (fun c ↦ e.commutes c) hF hF D).trans ?_
  rw [show Place.equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv (fun c ↦ e.commutes c) =
      placeEquivOfAlgEquiv e from Equiv.ext fun P ↦ Place.ext <| Valuation.ext fun x ↦
    (Place.valuation_equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv (fun c ↦ e.commutes c)
      P x).trans (placeEquivOfAlgEquiv_valuation e P x).symm]

/-- Direct-`k_Q` diamond compatibility on affine-chart places. -/
theorem redPlace_diamondAut_of_mem_affineChart (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime]
    (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [Q.IsMaximal] [CharP (ResidueFieldAt Q) ℓ]
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (u : (ZMod L)ˣ)
    (v : Place (AlgebraicClosure ℚ) (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (hv : ((codimOneEquivY1Place L ℓ h4 hℓL (ResidueFieldAt Q)).symm
      (redPlace L ℓ h4 hℓL Q v) : X1Fiber L ℓ h4 hℓL (ResidueFieldAt Q)) ∈
      (x1FiberAffineChart L ℓ h4 hℓL (ResidueFieldAt Q)).opensRange) :
    redPlace L ℓ h4 hℓL Q
        (placeEquivOfAlgEquiv (localDiamondFuncAut (AlgebraicClosure ℚ) L h4 u) v) =
      placeEquivOfAlgEquiv (localDiamondFuncAut (ResidueFieldAt Q) L h4 u)
        (redPlace L ℓ h4 hℓL Q v) := by
  let instInt := isIntegral_x1Fiber_of_charP (ResidueFieldAt Q) h4 hℓL rfl
  obtain ⟨φ, φK, φk, hφK, hφk, hveq, hweq⟩ :=
    exists_localRingAt_algHom_of_redPlace_mem_affineChart L ℓ h4 hℓL Q v hv
  let dInv (R : Type) [CommRing R] : Y1CoordRing R L →ₐ[R] Y1CoordRing R L :=
    (localDiamondCoordAut R L h4 u⁻¹).toAlgHom
  have hpt (K : Type) [Field K] [IsAlgClosed K] [Algebra (ZLocAt ℓ) K]
      [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsDomain (Y1CoordRing K L)]
      (ψ : Y1CoordRing K L →ₐ[K] K) :
      placeEquivOfAlgEquiv (localDiamondFuncAut K L h4 u)
          (localAffinePointToPlace L ℓ h4 hℓL K ψ) =
        localAffinePointToPlace L ℓ h4 hℓL K (ψ.comp (dInv K)) :=
    (localAffinePointToPlace_eq_iff L ℓ h4 hℓL K (ψ.comp (dInv K)) _).mpr fun a ↦ by
      rw [placeEquivOfAlgEquiv_valuation,
        show (localDiamondFuncAut K L h4 u).symm (algebraMap _ _ a) = algebraMap _ _ (dInv K a) by
          change (localDiamondFuncAut K L h4 u)⁻¹ (algebraMap _ _ a) = _
          rw [← localDiamondFuncAut_inv]; exact localDiamondFuncAut_algebraMap K L h4 u⁻¹ a]
      exact localAffinePointToPlace_ord_nonneg_and_pos_iff L ℓ h4 hℓL K ψ _
  rw [← hweq, ← hveq, hpt (AlgebraicClosure ℚ) φK, hpt (ResidueFieldAt Q) φk]
  exact redPlace_localAffinePoint_compat L ℓ h4 hℓL Q (φ.comp (dInv (LocalRingAt Q)))
    (φK.comp (dInv (AlgebraicClosure ℚ)))
    (fun a ↦ by
      change localRingAtToAlgClosure Q (φ (dInv _ a)) = φK (dInv _ _)
      rw [hφK]; exact congrArg φK (localDiamondCoordAut_y1CoordRingMap ..))
    (φk.comp (dInv (ResidueFieldAt Q)))
    (fun a ↦ by
      change localRingAtToResidueFieldAt Q (φ (dInv _ a)) = φk (dInv _ _)
      rw [hφk]; exact congrArg φk (localDiamondCoordAut_y1CoordRingMap ..))

/-- Agreement of two `AddMonoidHom`s out of `WeilDivisor α` on `D` from agreement on `D.support`.
-/
lemma addMonoidHom_eq_on_support {α G : Type*} [AddCommGroup G]
    (f g : WeilDivisor α →+ G) (D : WeilDivisor α)
    (h : ∀ v ∈ D.support, f (WeilDivisor.ofPoint v) = g (WeilDivisor.ofPoint v)) : f D = g D := by
  classical
  have hD : D = ∑ v ∈ D.support, D v • WeilDivisor.ofPoint v := by
    conv_lhs => rw [← Finsupp.sum_single D, Finsupp.sum]
    exact Finset.sum_congr rfl fun v _ ↦ WeilDivisor.single_eq_zsmul_ofPoint v (D v)
  rw [hD, map_sum, map_sum]
  exact Finset.sum_congr rfl fun v hv ↦ by rw [map_zsmul, map_zsmul, h v hv]

/-- Functoriality criterion commuting `degreeZeroClassGroupEquivOfAlgEquiv` with a reduction map
on `Pic⁰`. -/
theorem picZero_comm_algEquiv_of_divisor_comm {k₁ k₂ F₁ F₂ : Type*}
    [Field k₁] [Field k₂] [Field F₁] [Field F₂]
    [Algebra k₁ F₁] [Algebra k₂ F₂] (hF₁ : IsFunctionField k₁ F₁) (hF₂ : IsFunctionField k₂ F₂)
    (redD : Divisor k₁ F₁ →+ Divisor k₂ F₂)
    (redC : (Place.orderSystem hF₁).ClassGroup →+ (Place.orderSystem hF₂).ClassGroup)
    (redP : (Divisor.degreeClass hF₁).ker →+ (Divisor.degreeClass hF₂).ker)
    (hredP : ∀ y, (redP y).1 = redC y.1)
    (hredC : ∀ E, redC ((Place.orderSystem hF₁).divisorClass E) =
      (Place.orderSystem hF₂).divisorClass (redD E))
    (hdeg : ∀ E, Divisor.degree (redD E) = Divisor.degree E)
    (d₁ : F₁ ≃ₐ[k₁] F₁) (d₂ : F₂ ≃ₐ[k₂] F₂)
    (x : (Divisor.degreeClass hF₁).ker) (D : Divisor k₁ F₁)
    (hD : (Place.orderSystem hF₁).divisorClass D = x.1)
    (hdiv : redD (Finsupp.domCongr (placeEquivOfAlgEquiv d₁) D) =
      Finsupp.domCongr (placeEquivOfAlgEquiv d₂) (redD D)) :
    redP (degreeZeroClassGroupEquivOfAlgEquiv hF₁ hF₁ d₁ x) =
      degreeZeroClassGroupEquivOfAlgEquiv hF₂ hF₂ d₂ (redP x) := by
  have hdegD : Divisor.degree D = 0 := by
    simpa [AddMonoidHom.mem_ker, ← hD, Divisor.degreeClass_divisorClass] using x.2
  have hdegRed : Divisor.degree (redD D) = 0 := (hdeg D).trans hdegD
  have hx_eq : x = ⟨(Place.orderSystem hF₁).divisorClass D, by
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hdegD⟩ :=
    Subtype.ext hD.symm
  have hredx : redP x = ⟨(Place.orderSystem hF₂).divisorClass (redD D), by
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hdegRed⟩ :=
    Subtype.ext ((hredP x).trans ((congrArg redC hD.symm).trans (hredC D)))
  apply Subtype.ext
  rw [hredP, hredx, hx_eq,
    degreeZeroClassGroupEquivOfAlgEquiv_divisorClass_algClosed hF₁ d₁ D hdegD, hredC, hdiv,
    degreeZeroClassGroupEquivOfAlgEquiv_divisorClass_algClosed hF₂ d₂ (redD D) hdegRed]

/-- **Good-reduction diamond compatibility directly on `Pic⁰(Y₁(L)_{k_Q})`**: for every prime
`ℓ ∤ L`, prime `Q ∣ (ℓ)` in `𝓞 ℚ̄`, and `u : (ZMod L)ˣ`, `redPicZero Q` intertwines
`localDiamondFuncAut ℚ̄ u` with `localDiamondFuncAut k_Q u`. -/
theorem redPicZero_diamondAut (L ℓ : ℕ) [NeZero L] [hℓ : Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [Q.IsMaximal] [CharP (ResidueFieldAt Q) ℓ]
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (hFΩ : IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (hFk : IsFunctionField (ResidueFieldAt Q)
      (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L))
    (u : (ZMod L)ˣ) (x : (Divisor.degreeClass hFΩ).ker) :
    redPicZero L ℓ h4 hℓL Q hFΩ hFk
        (degreeZeroClassGroupEquivOfAlgEquiv hFΩ hFΩ
          (localDiamondFuncAut (AlgebraicClosure ℚ) L h4 u) x) =
      degreeZeroClassGroupEquivOfAlgEquiv hFk hFk
        (localDiamondFuncAut (ResidueFieldAt Q) L h4 u)
        (redPicZero L ℓ h4 hℓL Q hFΩ hFk x) := by
  refine (@exists_finset_compl_affineChart L ℓ _ _ h4 hℓL _ (ResidueFieldAt Q) _ _ _
      (ModularDivisorReduction.instIsIntegralX1FiberResidueFieldAt L ℓ h4 hℓL Q) _ hFk
      (isUnit_natCast_of_charP (ResidueFieldAt Q) hℓL)).elim fun B hB ↦
    ((Place.orderSystem hFΩ).divisorClass_surjective x.1).elim fun D₀ hD₀ ↦
      (exists_divisor_avoiding_redPlace L ℓ h4 hℓL Q hFΩ B D₀ (by
        have h0 := x.2
        rwa [AddMonoidHom.mem_ker, ← hD₀, Divisor.degreeClass_divisorClass] at h0)).elim
        fun D ⟨hDcl, hDav⟩ ↦ ?_
  let dΩ := localDiamondFuncAut (AlgebraicClosure ℚ) L h4 u
  let dk := localDiamondFuncAut (ResidueFieldAt Q) L h4 u
  exact picZero_comm_algEquiv_of_divisor_comm hFΩ hFk (redDivisor L ℓ h4 hℓL Q)
    (redClassGroup L ℓ h4 hℓL Q hFΩ hFk) (redPicZero L ℓ h4 hℓL Q hFΩ hFk)
    (coe_redPicZero_apply L ℓ h4 hℓL Q hFΩ hFk) (redClassGroup_divisorClass L ℓ h4 hℓL Q hFΩ hFk)
    (degree_redDivisor L ℓ h4 hℓL Q) dΩ dk x D (hDcl.trans hD₀) <| addMonoidHom_eq_on_support
      ((redDivisor L ℓ h4 hℓL Q).comp (Finsupp.domCongr (placeEquivOfAlgEquiv dΩ)).toAddMonoidHom)
      ((Finsupp.domCongr (placeEquivOfAlgEquiv dk)).toAddMonoidHom.comp (redDivisor L ℓ h4 hℓL Q))
      D fun v hv ↦
        (congrArg (redDivisor L ℓ h4 hℓL Q) (WeilDivisor.domCongr_ofPoint _ v)).trans <|
          (redDivisor_ofPoint L ℓ h4 hℓL Q _).trans <|
            (congrArg WeilDivisor.ofPoint
              (redPlace_diamondAut_of_mem_affineChart L ℓ h4 hℓL Q u v (hB _ (hDav v hv)))).trans <|
              (WeilDivisor.domCongr_ofPoint _ _).symm.trans <|
                congrArg (Finsupp.domCongr (placeEquivOfAlgEquiv dk))
                  (redDivisor_ofPoint L ℓ h4 hℓL Q v).symm

end AffineChartAndDiamond

/-! ### 2. Mod-`ℓ` Characteristic Polynomials of the Hecke Correspondence -/

section ModEllCharpoly

private theorem charpoly_mulLeft_map_eq_prod_algHom {F E Ω : Type*} [Field F] [Field E] [Field Ω]
    [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] [IsAlgClosed Ω]
    (P_K : F →+* Ω) [Algebra F Ω] (hAlg : algebraMap F Ω = P_K)
    [instF : Fintype (E →ₐ[F] Ω)] (z : E) :
    (LinearMap.mulLeft F z).charpoly.map P_K =
      ∏ σ : E →ₐ[F] Ω, (Polynomial.X - Polynomial.C (σ z)) := by
  classical
  let d := Module.finrank F E; let b := Module.finBasis F E
  let M : Matrix (Fin d) (Fin d) F := LinearMap.toMatrix b b (LinearMap.mulLeft F z)
  have hcard : Fintype.card (E →ₐ[F] Ω) = d := by convert AlgHom.card F E Ω
  let eIdx := (Fintype.equivFinOfCardEq hcard).symm
  let A : Matrix (Fin d) (Fin d) Ω := Matrix.of fun i j ↦ eIdx i (b j)
  have hA_unit : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
    obtain ⟨v, hv_ne, hv_mem⟩ :=
      (Matrix.exists_mulVec_eq_zero_iff (M := Aᵀ)).mpr (by rw [Matrix.det_transpose]; exact hdet)
    have hsum_zero : ∑ σ : E →ₐ[F] Ω, v (eIdx.symm σ) • (σ.toLinearMap : E →ₗ[F] Ω) = 0 := by
      refine b.ext fun j ↦ ?_
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
        LinearMap.zero_apply]
      have hvj := congrFun hv_mem j; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hvj
      rw [← hvj]; exact (Equiv.sum_comp eIdx _).symm.trans <|
        Finset.sum_congr rfl fun i _ ↦ by simp [A, Matrix.transpose_apply, smul_eq_mul, mul_comm]
    exact hv_ne (funext fun i ↦ by
      simpa using Fintype.linearIndependent_iff.mp (linearIndependent_algHom_toLinearMap F E Ω)
        (fun σ ↦ v (eIdx.symm σ)) hsum_zero (eIdx i))
  let D : Matrix (Fin d) (Fin d) Ω := Matrix.diagonal fun i ↦ eIdx i z
  have hconj : A * M.map P_K = D * A := by
    ext i j; rw [Matrix.mul_apply, Matrix.diagonal_mul]
    simp only [Matrix.map_apply, Matrix.of_apply, A]
    have hmul : z * b j = ∑ k : Fin d, M k j • b k := by
      simpa only [M, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply] using
        (b.sum_repr (z * b j)).symm
    have hσ := congrArg (eIdx i) hmul; rw [map_mul, map_sum] at hσ; rw [hσ]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [AlgHom.map_smul_of_tower, Algebra.smul_def, hAlg, mul_comm]
  obtain ⟨uA, huA⟩ := hA_unit
  have hMeq : M.map P_K = uA⁻¹.val * D * uA.val := by
    have h1 := congrArg (uA⁻¹.val * ·) hconj
    simpa only [← Matrix.mul_assoc, ← huA, Units.inv_mul, Matrix.one_mul] using h1
  rw [← LinearMap.charpoly_toMatrix (f := LinearMap.mulLeft F z) b,
    show M.charpoly.map P_K = (M.map P_K).charpoly from
      (Matrix.charpoly_map (M := M) (f := P_K)).symm,
    hMeq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
    Matrix.charpoly_diagonal]
  exact Equiv.prod_comp eIdx (fun σ ↦ Polynomial.X - Polynomial.C (σ z))

private theorem charpoly_mulLeft_map_eq_minpoly_pow {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] (z : E) :
    (LinearMap.mulLeft F z).charpoly.map (algebraMap F (AlgebraicClosure F)) =
      ((minpoly F z).map (algebraMap F (AlgebraicClosure F))) ^
        (Module.finrank F E / (minpoly F z).natDegree) := by
  classical
  let Ω := AlgebraicClosure F; let P_K := algebraMap F Ω; let Kz := F⟮z⟯
  have hKz_deg : Module.finrank F Kz = (minpoly F z).natDegree :=
    IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral z)
  have hdiv : Module.finrank Kz E = Module.finrank F E / (minpoly F z).natDegree := by
    rw [← Module.finrank_mul_finrank F Kz E, hKz_deg,
      Nat.mul_div_cancel_left _ (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral z))]
  let _ := Fintype.ofFinite (E →ₐ[F] Ω); let _ := Fintype.ofFinite (Kz →ₐ[F] Ω)
  rw [charpoly_mulLeft_map_eq_prod_algHom P_K rfl z]
  let res : (E →ₐ[F] Ω) → (Kz →ₐ[F] Ω) := fun σ ↦ σ.comp (IsScalarTower.toAlgHom F Kz E)
  have hfib (τ : Kz →ₐ[F] Ω) :
      (Finset.univ.filter fun σ : E →ₐ[F] Ω ↦ res σ = τ).card = Module.finrank Kz E := by
    let _ : Algebra Kz Ω := τ.toRingHom.toAlgebra
    have _ : IsScalarTower F Kz Ω := IsScalarTower.of_algebraMap_eq fun r ↦ (τ.commutes r).symm
    let _ := Fintype.ofFinite (E →ₐ[Kz] Ω)
    let eFib : (E →ₐ[Kz] Ω) ≃ {σ : E →ₐ[F] Ω // σ ∈ Finset.univ.filter fun σ ↦ res σ = τ} :=
      { toFun := fun φ ↦ ⟨φ.restrictScalars F, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, AlgHom.ext fun x ↦ φ.commutes x⟩⟩
        invFun := fun ⟨σ, hσ⟩ ↦
          { σ with commutes' := fun x ↦ AlgHom.congr_fun (Finset.mem_filter.mp hσ).2 x }
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe, ← Fintype.card_congr eFib]; convert AlgHom.card Kz E Ω
  let zK : Kz := ⟨z, IntermediateField.mem_adjoin_simple_self F z⟩
  have hpart : (∏ σ : E →ₐ[F] Ω, (Polynomial.X - Polynomial.C (σ z))) =
      (∏ τ : Kz →ₐ[F] Ω, (Polynomial.X - Polynomial.C (τ zK))) ^ Module.finrank Kz E := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := res) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    have hconst : ∏ σ ∈ Finset.univ.filter (fun σ : E →ₐ[F] Ω ↦ res σ = τ),
        (Polynomial.X - Polynomial.C (σ z)) =
        ∏ _σ ∈ Finset.univ.filter (fun σ : E →ₐ[F] Ω ↦ res σ = τ),
          (Polynomial.X - Polynomial.C (τ zK)) :=
      Finset.prod_congr rfl fun σ hσ ↦ by
        rw [show σ z = τ zK from AlgHom.congr_fun (Finset.mem_filter.mp hσ).2 zK]
    rw [hconst, Finset.prod_const, hfib τ]
  rw [hpart, hdiv]; congr 1
  have hmin_zK : minpoly F zK = minpoly F z :=
    (minpoly.algHom_eq (IsScalarTower.toAlgHom F Kz E) (algebraMap Kz E).injective zK).symm
  have hchar_Kz : (LinearMap.mulLeft F zK).charpoly = minpoly F z := by
    have hdeg : (LinearMap.mulLeft F zK).charpoly.natDegree = (minpoly F zK).natDegree := by
      rw [← LinearMap.charpoly_toMatrix (f := LinearMap.mulLeft F zK) (Module.finBasis F Kz),
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hKz_deg, hmin_zK]
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (Algebra.IsIntegral.isIntegral zK)) (LinearMap.charpoly_monic _)
      (minpoly.dvd F zK (Algebra.aeval_self_charpoly_lmul zK)) hdeg.le).trans hmin_zK
  exact (hchar_Kz ▸ charpoly_mulLeft_map_eq_prod_algHom (E := Kz) P_K rfl zK).symm

private theorem charpoly_roots_to_localInt {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F₀ E₀ H K_loc : Type} [Field F₀] [Field E₀] [Field H] [Field K_loc] [ValuativeRel K_loc]
    [TopologicalSpace K_loc] [IsNonarchimedeanLocalField K_loc]
    [Algebra F₀ E₀] [Algebra F₀ H] [FiniteDimensional F₀ E₀] [FiniteDimensional F₀ H] [CharZero F₀]
    (P_F : F₀ →+* K_loc) (Γv : Type) [LinearOrderedCommGroupWithZero Γv]
    (v : Valuation (AlgebraicClosure K_loc) Γv)
    (hv : (v.comap (algebraMap K_loc (AlgebraicClosure K_loc))).IsEquiv
      (ValuativeRel.valuation K_loc))
    [CharP (ResidueField v.valuationSubring) ℓ] (x_E : E₀) (x_H : H)
    (hfin : Module.finrank F₀ E₀ = Module.finrank F₀ H) (hmin : minpoly F₀ x_E = minpoly F₀ x_H)
    (c₁ c₂ : 𝓀[K_loc])
    (hRoots :
      let _ : Algebra F₀ (AlgebraicClosure K_loc) :=
        ((algebraMap K_loc (AlgebraicClosure K_loc)).comp P_F).toAlgebra
      have _ := isLocalHom_localIntInc v hv
      let ι_res : 𝓀[K_loc] →+* ResidueField v.valuationSubring :=
        ResidueField.map (localIntInc v hv)
      ∃ σ₀ : H →ₐ[F₀] AlgebraicClosure K_loc, Nat.card (H →ₐ[F₀] AlgebraicClosure K_loc) = ℓ + 1 ∧
        ∀ σ : H →ₐ[F₀] AlgebraicClosure K_loc, ∃ rO : v.valuationSubring,
          (rO : AlgebraicClosure K_loc) = σ x_H ∧
          (σ = σ₀ → residue v.valuationSubring rO = ι_res c₁) ∧
          (σ ≠ σ₀ → residue v.valuationSubring rO ^ ℓ = ι_res c₂)) :
    let χ : F₀[X] := (LinearMap.mulLeft F₀ x_E).charpoly
    let ig : 𝓀[K_loc][X] := (Polynomial.X - Polynomial.C c₁) * (Polynomial.X ^ ℓ - Polynomial.C c₂)
    ∀ k : ℕ, ∃ cO : 𝒪[K_loc],
      (cO : K_loc) = P_F (χ.coeff k) ∧ residue 𝒪[K_loc] cO = ig.coeff k := by
  classical
  intro χ ig k; let Ω := AlgebraicClosure K_loc
  let _ : Algebra F₀ Ω := ((algebraMap K_loc Ω).comp P_F).toAlgebra
  have _ := isLocalHom_localIntInc v hv
  let ι_res : 𝓀[K_loc] →+* ResidueField v.valuationSubring := ResidueField.map (localIntInc v hv)
  obtain ⟨σ₀, hcard_hom, hroot_int⟩ := hRoots
  have hchar_eq : χ = (LinearMap.mulLeft F₀ x_H).charpoly :=
    Polynomial.map_injective (algebraMap F₀ (AlgebraicClosure F₀))
      (algebraMap F₀ (AlgebraicClosure F₀)).injective <| by
        rw [charpoly_mulLeft_map_eq_minpoly_pow x_E, charpoly_mulLeft_map_eq_minpoly_pow x_H,
          hfin, hmin]
  have hmap_prod : χ.map (algebraMap F₀ Ω) =
      ∏ σ : H →ₐ[F₀] Ω, (Polynomial.X - Polynomial.C (σ x_H)) := by
    rw [hchar_eq]; exact charpoly_mulLeft_map_eq_prod_algHom (algebraMap F₀ Ω) rfl x_H
  let rO (σ : H →ₐ[F₀] Ω) : v.valuationSubring := (hroot_int σ).choose
  let Qv : Polynomial v.valuationSubring := ∏ σ : H →ₐ[F₀] Ω, (Polynomial.X - Polynomial.C (rO σ))
  have hQv_map : Qv.map (algebraMap v.valuationSubring Ω) = χ.map (algebraMap F₀ Ω) := by
    rw [hmap_prod]; simp only [Qv, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C]
    exact Finset.prod_congr rfl fun σ _ ↦
      congrArg (fun r ↦ Polynomial.X - Polynomial.C r) (hroot_int σ).choose_spec.1
  have hQv_res : Qv.map (residue v.valuationSubring) = ig.map ι_res := by
    simp only [Qv, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ σ₀),
      (hroot_int σ₀).choose_spec.2.1 rfl]
    have hcard_er : (Finset.univ.erase σ₀).card = ℓ := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ σ₀), Finset.card_univ,
        ← Nat.card_eq_fintype_card, hcard_hom]; omega
    obtain ⟨σ₁, hσ₁⟩ := Finset.card_pos.mp (hcard_er.symm ▸ hℓ.out.pos)
    have hfeq (σ) (hσ : σ ∈ Finset.univ.erase σ₀) :
        residue v.valuationSubring (rO σ) = residue v.valuationSubring (rO σ₁) :=
      sub_eq_zero.mp (eq_zero_of_pow_eq_zero (by
        rw [sub_pow_char, (hroot_int σ).choose_spec.2.2 (Finset.ne_of_mem_erase hσ),
          (hroot_int σ₁).choose_spec.2.2 (Finset.ne_of_mem_erase hσ₁), sub_self]))
    rw [Finset.prod_congr rfl fun σ hσ ↦ congrArg (fun r ↦ Polynomial.X - Polynomial.C r)
      (hfeq σ hσ), Finset.prod_const, hcard_er, sub_pow_char, ← map_pow,
      (hroot_int σ₁).choose_spec.2.2 (Finset.ne_of_mem_erase hσ₁)]
    simp only [ig, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_pow]; rfl
  have hcoeff_Ω : algebraMap K_loc Ω (P_F (χ.coeff k)) = (Qv.coeff k : Ω) := by
    have h1 := congrArg (fun p : Polynomial Ω ↦ p.coeff k) hQv_map.symm
    change algebraMap F₀ Ω (χ.coeff k) = algebraMap v.valuationSubring Ω (Qv.coeff k)
    simpa only [Polynomial.coeff_map] using h1
  have hmem_O : P_F (χ.coeff k) ∈ 𝒪[K_loc] := (Valuation.mem_integer_iff _ _).mpr <|
    hv.le_one_iff_le_one.mp ((v.mem_valuationSubring_iff _).mp (hcoeff_Ω.symm ▸ (Qv.coeff k).2))
  refine ⟨⟨P_F (χ.coeff k), hmem_O⟩, rfl, ι_res.injective ?_⟩
  have hres_eq : ι_res (residue 𝒪[K_loc] ⟨P_F (χ.coeff k), hmem_O⟩) =
      residue v.valuationSubring (Qv.coeff k) := by
    rw [show Qv.coeff k = localIntInc v hv ⟨P_F (χ.coeff k), hmem_O⟩ from
      Subtype.ext (hcoeff_Ω.symm.trans (coe_localIntInc v hv ⟨P_F (χ.coeff k), hmem_O⟩).symm)]
    exact (RingHom.congr_fun (ResidueField.map_comp_residue (localIntInc v hv)) _).symm
  rw [hres_eq]; simpa only [Polynomial.coeff_map] using
    congrArg (fun p : Polynomial (ResidueField v.valuationSubring) ↦ p.coeff k) hQv_res

/-- Finiteness of the pole locus of a function on a function field. -/
theorem finite_nonMem_integers {K E : Type*} [Field K] [Field E]
    [Algebra K E] (hFE : IsFunctionField K E) (x : E) :
    {P : Place K E | x ∉ P.integers}.Finite := by
  by_cases hx0 : x = 0
  · subst hx0; exact Set.finite_empty.subset fun P hP ↦ absurd (zero_mem P.integers) hP
  · refine (Divisor.principal hFE (Units.mk0 x hx0)).support.finite_toSet.subset fun P hP ↦ ?_
    rw [Finset.mem_coe, Divisor.mem_support_principal_iff hFE]
    intro h0; rw [Units.val_mk0] at h0
    exact hP ((Place.mem_integers_iff_ord_nonneg P).mpr (by rw [h0]))

private theorem exists_ordinary_finiteField_spec (L ℓ : ℕ) [NeZero L] [hℓ : Fact ℓ.Prime]
    (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    (h_avoid : Y1CoordRing (ZMod ℓ) L) (hh0 : h_avoid ≠ 0) :
    ∃ (K_loc : Type) (_ : Field K_loc) (_ : ValuativeRel K_loc) (_ : TopologicalSpace K_loc)
      (_ : IsNonarchimedeanLocalField K_loc) (_ : Algebra ℚ_[ℓ] K_loc)
      (_ : ValuativeExtension ℚ_[ℓ] K_loc) (_ : CharZero K_loc)
      (_ : CharP 𝓀[K_loc] ℓ) (_ : Algebra (ZMod ℓ) 𝓀[K_loc]),
      Irreducible (ℓ : 𝒪[K_loc]) ∧
      ∃ ψ_k : Y1CoordRing (ZMod ℓ) L →ₐ[ZMod ℓ] 𝓀[K_loc],
        ψ_k h_avoid ≠ 0 ∧ ψ_k (y1JInvariant (ZMod ℓ) L) ≠ 0 ∧
        ψ_k (y1JInvariant (ZMod ℓ) L) ≠ 1728 ∧
        (WeierstrassCurve.tateNormalForm (ψ_k (y1CoordA (ZMod ℓ) L h4))
          (ψ_k (y1CoordB (ZMod ℓ) L h4))).IsOrdinary ℓ := by
  classical
  have hL_zmod : IsUnit (L : ZMod ℓ) := isUnit_natCast_of_charP (ZMod ℓ) hℓL
  let k_bar := AlgebraicClosure (ZMod ℓ)
  have _ : CharP k_bar ℓ := charP_of_injective_algebraMap (algebraMap (ZMod ℓ) k_bar).injective ℓ
  have hL_bar : IsUnit (L : k_bar) := isUnit_natCast_of_charP k_bar hℓL
  have _ : IsDomain (Y1CoordRing k_bar L) := isDomain_y1CoordRing_of_charP k_bar h4 hℓL
  let A_F := Y1CoordRing (ZMod ℓ) L; let A_bar := Y1CoordRing k_bar L
  let E_bar := ModularCurveReduction.Y1FunctionField k_bar L
  have hFF : IsFunctionField k_bar E_bar := isFunctionField_y1FunctionField_of_charP k_bar h4 hℓL
  have _ : Algebra.Smooth k_bar A_bar := smooth_y1CoordRing_of_isUnit k_bar L h4 hL_bar
  obtain ⟨S_gen, hS_gen⟩ := (inferInstance : Algebra.FiniteType k_bar A_bar).out
  let _ : Algebra (ZMod ℓ) A_bar :=
    ((algebraMap k_bar A_bar).comp (algebraMap (ZMod ℓ) k_bar)).toAlgebra
  have _ : IsScalarTower (ZMod ℓ) k_bar A_bar := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let incA : A_F →ₐ[ZMod ℓ] A_bar :=
    { y1CoordRingMap (algebraMap (ZMod ℓ) k_bar) L h4 with
      commutes' := fun c ↦ by
        change y1CoordRingMap (algebraMap (ZMod ℓ) k_bar) L h4 (algebraMap (ZMod ℓ) A_F c) = _
        rw [← ZMod.natCast_zmod_val c, map_natCast, map_natCast, map_natCast] }
  have hincA_inj : Function.Injective incA :=
    injective_y1CoordRingMap_of_field (ZMod ℓ) k_bar L h4 hL_zmod
  let j_bar : E_bar := algebraMap A_bar E_bar (y1JInvariant k_bar L)
  have hj_nc : ∀ c : k_bar, j_bar ≠ algebraMap k_bar E_bar c := fun c hc ↦
    ModularJLine.transcendental_y1JInvariant k_bar L h4 hL_bar
      ⟨Polynomial.X - Polynomial.C c, Polynomial.X_sub_C_ne_zero c, by
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, ← hc, sub_self]⟩
  have hgen_ev : ∀ᶠ P : Place k_bar E_bar in Filter.cofinite,
      ∀ g ∈ S_gen, algebraMap A_bar E_bar g ∈ P.integers := by
    rw [Filter.eventually_cofinite]
    exact (S_gen.finite_toSet.biUnion fun g _ ↦
      finite_nonMem_integers hFF (algebraMap A_bar E_bar g)).subset fun P hP ↦ by
        simp only [Set.mem_ofPred_eq, not_forall] at hP
        obtain ⟨g, hgS, hgnot⟩ := hP; exact Set.mem_biUnion hgS hgnot
  let d_avoid : A_bar := incA h_avoid * y1JInvariant k_bar L * (y1JInvariant k_bar L - 1728)
  have hd_ne : d_avoid ≠ 0 :=
    mul_ne_zero (mul_ne_zero (fun h0 ↦ hh0 (hincA_inj (h0.trans (map_zero incA).symm)))
      fun h0 ↦ hj_nc 0 (by simp [j_bar, h0]))
      fun h0 ↦ hj_nc 1728 (by simp [j_bar, sub_eq_zero.mp h0, map_ofNat])
  have hd_E_ne : algebraMap A_bar E_bar d_avoid ≠ 0 :=
    fun h0 ↦ hd_ne (IsFractionRing.injective A_bar E_bar (h0.trans (map_zero _).symm))
  have instInf : Infinite (Place k_bar E_bar) := Place.infinite hFF
  obtain ⟨P, hP⟩ := (Filter.eventually_cofinite.mp
    ((cofinite_ordinary_places_of_nonconstant_jInvariant (ℓ := ℓ) hFF j_bar hj_nc).and
      (hgen_ev.and (Filter.eventually_cofinite.mpr
        (finite_nonMem_integers hFF (algebraMap A_bar E_bar d_avoid)⁻¹))))).exists_notMem
  rw [Set.mem_ofPred_eq, not_not] at hP; obtain ⟨hP_ord, hP_gen, hP_dinv⟩ := hP
  have hP_int (x : A_bar) : algebraMap A_bar E_bar x ∈ P.integers :=
    Algebra.adjoin_induction (fun g hg ↦ hP_gen g hg)
      (fun c ↦ by
        rw [← IsScalarTower.algebraMap_apply k_bar A_bar E_bar]
        exact P.algebraMap_mem_integers c)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb)
      (hS_gen.symm ▸ Algebra.mem_top : x ∈ _)
  let evP := placeEvalCoordHom L k_bar hFF P hP_int
  have hevP_d : evP d_avoid ≠ 0 := fun h0 ↦ by
    have hmul :
        evP d_avoid * placeEval hFF P ⟨(algebraMap A_bar E_bar d_avoid)⁻¹, hP_dinv⟩ = 1 := by
      rw [placeEvalCoordHom_apply, ← map_mul,
        show (⟨algebraMap A_bar E_bar d_avoid, hP_int d_avoid⟩ * ⟨_, hP_dinv⟩ : P.integers) = 1 from
          Subtype.ext (mul_inv_cancel₀ hd_E_ne), map_one]
    rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  let φ : A_F →ₐ[ZMod ℓ] k_bar := (evP.restrictScalars (ZMod ℓ)).comp incA
  have _ : Algebra.Smooth (ZMod ℓ) A_F := smooth_y1CoordRing_of_isUnit (ZMod ℓ) L h4 hL_zmod
  obtain ⟨S_F, hS_F⟩ := (inferInstance : Algebra.FiniteType (ZMod ℓ) A_F).out
  let M : IntermediateField (ZMod ℓ) k_bar :=
    IntermediateField.adjoin (ZMod ℓ) ((S_F.image φ : Finset k_bar) : Set k_bar)
  have _ : Finite ((S_F.image φ : Finset k_bar) : Set k_bar) := Set.toFinite _
  have _ : FiniteDimensional (ZMod ℓ) M :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      Algebra.IsIntegral.isIntegral (R := ZMod ℓ) x
  have hφ_mem (x : A_F) : φ x ∈ M := Algebra.adjoin_induction
    (fun g hg ↦ IntermediateField.subset_adjoin (ZMod ℓ) _
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hg)))
    (fun c ↦ by rw [AlgHom.commutes]; exact M.algebraMap_mem c)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact M.add_mem ha hb)
    (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact M.mul_mem ha hb)
    (hS_F.symm ▸ Algebra.mem_top : x ∈ _)
  let φ_M : A_F →ₐ[ZMod ℓ] M :=
    { toFun := fun x ↦ ⟨φ x, hφ_mem x⟩, map_one' := Subtype.ext (map_one φ),
      map_mul' := fun x y ↦ Subtype.ext (map_mul φ x y), map_zero' := Subtype.ext (map_zero φ),
      map_add' := fun x y ↦ Subtype.ext (map_add φ x y),
      commutes' := fun c ↦ Subtype.ext (φ.commutes c) }
  have _ : Finite M := Module.finite_of_finite (ZMod ℓ)
  let f : ℕ := Module.finrank (ZMod ℓ) M
  let K_loc := TauCeti.unramifiedExtension ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) f
  let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) K_loc
  let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) K_loc
  have _ :=
    TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) K_loc
  have _ := TauCeti.finiteIntermediateField_valuativeExtension ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) K_loc
  have _ : TauCeti.IsUnramified ℚ_[ℓ] K_loc := TauCeti.isUnramified_unramifiedExtension
  have hcard_K : Nat.card 𝓀[K_loc] = ℓ ^ f := by
    rw [TauCeti.natCard_residueField ℚ_[ℓ] K_loc, TauCeti.IsUnramified.inertiaDegree_eq_finrank,
      TauCeti.finrank_unramifiedExtension (Module.finrank_pos (R := ZMod ℓ) (M := M)).ne',
      Padic.natCard_residueField]
  have hcard_M : Nat.card M = ℓ ^ f := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod ℓ), Nat.card_zmod]
  let ePadic := ((ResidueField.mapEquiv (Padic.integerRingEquiv ℓ)).trans
    PadicInt.residueField).symm
  have _ : CharP 𝓀[ℚ_[ℓ]] ℓ := charP_of_injective_ringHom (f := ePadic.toRingHom) ePadic.injective ℓ
  have hchar_K : CharP 𝓀[K_loc] ℓ :=
    charP_of_injective_ringHom (ResidueField.map (algebraMap 𝒪[ℚ_[ℓ]] 𝒪[K_loc])).injective ℓ
  have _ : CharZero K_loc :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] K_loc).injective
  have hℓ_unram : Irreducible (ℓ : 𝒪[K_loc]) := by
    simpa only [map_natCast] using TauCeti.IsUnramified.irreducible_algebraMap
      (K := ℚ_[ℓ]) (L := K_loc) (TauCeti.Padic.irreducible_natCast_self ℓ)
  let hAlg_K : Algebra (ZMod ℓ) 𝓀[K_loc] := (ZMod.castHom (dvd_refl ℓ) 𝓀[K_loc]).toAlgebra
  let eMK : M ≃ₐ[ZMod ℓ] 𝓀[K_loc] := (GaloisField.algEquivGaloisField ℓ f hcard_M).trans
    (GaloisField.algEquivGaloisField ℓ f hcard_K).symm
  let ψ_k : A_F →ₐ[ZMod ℓ] 𝓀[K_loc] := eMK.toAlgHom.comp φ_M
  have hev_eq {x : A_F} {n : ℕ} (h : ψ_k x = n) : evP (incA x) = n :=
    (congrArg Subtype.val (eMK.injective (h.trans (map_natCast eMK n).symm))).trans (by simp)
  refine ⟨K_loc, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hchar_K, hAlg_K, hℓ_unram, ψ_k, ?_, ?_, ?_, ?_⟩
  · intro h0; exact hevP_d (by
      have h1 : evP (incA h_avoid) = 0 := by
        simpa only [Nat.cast_zero] using hev_eq (n := 0) (by simpa only [Nat.cast_zero] using h0)
      dsimp only [d_avoid]; rw [map_mul, map_mul, h1, zero_mul, zero_mul])
  · intro h0; exact hevP_d (by
      have h2 : evP (y1JInvariant k_bar L) = 0 := by
        rw [← y1CoordRingMap_y1JInvariant (algebraMap (ZMod ℓ) k_bar) L h4]
        exact (hev_eq (n := 0) (by simpa only [Nat.cast_zero] using h0)).trans Nat.cast_zero
      dsimp only [d_avoid]; rw [map_mul, map_mul, h2, mul_zero, zero_mul])
  · intro h1728; exact hevP_d (by
      have h2 : evP (y1JInvariant k_bar L) = 1728 := by
        rw [← y1CoordRingMap_y1JInvariant (algebraMap (ZMod ℓ) k_bar) L h4]
        exact (hev_eq (n := 1728) (by simpa only [Nat.cast_ofNat] using h1728)).trans Nat.cast_ofNat
      dsimp only [d_avoid]; rw [map_mul, map_sub, map_ofNat, h2, sub_self, mul_zero])
  · have hW_ord_bar : (WeierstrassCurve.tateNormalForm (φ (y1CoordA (ZMod ℓ) L h4))
        (φ (y1CoordB (ZMod ℓ) L h4))).IsOrdinary ℓ := by
      let Wφ := WeierstrassCurve.tateNormalForm (φ (y1CoordA (ZMod ℓ) L h4))
        (φ (y1CoordB (ZMod ℓ) L h4))
      have _ : Wφ.IsElliptic := ⟨by
        have hΔ := (isUnit_tateNormalForm_y1Coord_Δ (ZMod ℓ) L h4).map φ.toRingHom
        rwa [← WeierstrassCurve.map_Δ, WeierstrassCurve.map_tateNormalForm] at hΔ⟩
      refine hP_ord.2 Wφ ?_
      have _ : (WeierstrassCurve.tateNormalForm (y1CoordA (ZMod ℓ) L h4)
          (y1CoordB (ZMod ℓ) L h4)).IsElliptic := ⟨isUnit_tateNormalForm_y1Coord_Δ (ZMod ℓ) L h4⟩
      have hj_map : φ (y1JInvariant (ZMod ℓ) L) = Wφ.j := by
        have h1 := (WeierstrassCurve.map_j (W := WeierstrassCurve.tateNormalForm
          (y1CoordA (ZMod ℓ) L h4) (y1CoordB (ZMod ℓ) L h4)) φ.toRingHom).symm
        rw [← y1JInvariant_eq_tateNormalForm_j (ZMod ℓ) L h4] at h1
        exact h1.trans ((show ∀ (U₁ U₂ : WeierstrassCurve k_bar) [U₁.IsElliptic] [U₂.IsElliptic],
          U₁ = U₂ → U₁.j = U₂.j from by rintro _ _ _ _ rfl; rfl) _ Wφ
            (WeierstrassCurve.map_tateNormalForm ..))
      rw [← hj_map]
      change placeEval hFF P ⟨algebraMap A_bar E_bar (incA (y1JInvariant (ZMod ℓ) L)), _⟩ =
        placeEval hFF P ⟨j_bar, hP_ord.1⟩
      congr 1; exact Subtype.ext (congrArg (algebraMap A_bar E_bar)
        (y1CoordRingMap_y1JInvariant (algebraMap (ZMod ℓ) k_bar) L h4))
    have _ : CharP M ℓ := charP_of_injective_algebraMap (algebraMap (ZMod ℓ) M).injective ℓ
    let W₀ := WeierstrassCurve.tateNormalForm (φ_M (y1CoordA (ZMod ℓ) L h4))
      (φ_M (y1CoordB (ZMod ℓ) L h4))
    have _ : W₀.IsElliptic := ⟨by
      have hΔ := (isUnit_tateNormalForm_y1Coord_Δ (ZMod ℓ) L h4).map φ_M.toRingHom
      rwa [← WeierstrassCurve.map_Δ, WeierstrassCurve.map_tateNormalForm] at hΔ⟩
    let _ : Algebra M k_bar := M.val.toRingHom.toAlgebra
    let _ : Algebra M 𝓀[K_loc] := eMK.toAlgHom.toRingHom.toAlgebra
    have hbc_eq (K : Type) [Field K] [Algebra M K] (g : M →+* K) (hg : algebraMap M K = g) :
        W₀.baseChange K = WeierstrassCurve.tateNormalForm (g (φ_M (y1CoordA (ZMod ℓ) L h4)))
          (g (φ_M (y1CoordB (ZMod ℓ) L h4))) := by
      rw [WeierstrassCurve.baseChange, hg, WeierstrassCurve.map_tateNormalForm]
    change (WeierstrassCurve.tateNormalForm (eMK.toRingHom (φ_M _))
      (eMK.toRingHom (φ_M _))).IsOrdinary ℓ
    rw [← hbc_eq 𝓀[K_loc] eMK.toRingHom rfl, WeierstrassCurve.isOrdinary_baseChange_iff]
    exact (WeierstrassCurve.isOrdinary_baseChange_iff (W := W₀) (p := ℓ) k_bar).mp
      ((hbc_eq k_bar M.val.toRingHom rfl).symm ▸ hW_ord_bar)

private theorem y1CoordRingMap_zLocAtToZMod_ker (L ℓ : ℕ) [NeZero L] [hℓ : Fact ℓ.Prime]
    (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) :
    RingHom.ker (y1CoordRingMap (zLocAtToZMod ℓ) L h4) =
      Ideal.span {(ℓ : Y1CoordRing (ZLocAt ℓ) L)} := by
  have hLZ := isUnit_natCast_zLocAt L ℓ hℓL
  have hcomp : y1CoordRingMap (zLocAtToZMod ℓ) L h4 =
      (y1CoordRingMap (residueFieldZLocAtEquivZMod ℓ).toRingHom L h4).comp
        (y1CoordRingMap (residue (ZLocAt ℓ)) L h4) := by
    rw [← y1CoordRingMap_comp]; congr 1; exact zLocAt_ringHom_eq _ _
  have hbij :
      Function.Injective (y1CoordRingMap (residueFieldZLocAtEquivZMod ℓ).toRingHom L h4) :=
    Function.LeftInverse.injective
      (g := y1CoordRingMap (residueFieldZLocAtEquivZMod ℓ).symm.toRingHom L h4) fun x ↦ by
        change ((y1CoordRingMap _ L h4).comp (y1CoordRingMap _ L h4)) x = x
        rw [← y1CoordRingMap_comp, RingEquiv.symm_toRingHom_comp_toRingHom, y1CoordRingMap_id]; rfl
  have hmax : maximalIdeal (ZLocAt ℓ) = Ideal.span {(ℓ : ZLocAt ℓ)} := by
    have hmap := IsLocalization.AtPrime.map_eq_maximalIdeal (intPrimeIdeal ℓ) (ZLocAt ℓ)
    have hpi : intPrimeIdeal ℓ = Ideal.span {(ℓ : ℤ)} := Ideal.ext fun n ↦ by
      rw [mem_intPrimeIdeal_iff, Ideal.mem_span_singleton]
    rw [← hmap, congrArg (Ideal.map (algebraMap ℤ (ZLocAt ℓ))) hpi, Ideal.map_span,
      Set.image_singleton]; simp
  ext x
  rw [RingHom.mem_ker, hcomp, RingHom.comp_apply,
    ← map_zero (y1CoordRingMap (residueFieldZLocAtEquivZMod ℓ).toRingHom L h4), hbij.eq_iff]
  change (y1CoordRingMap (Ideal.Quotient.mk (maximalIdeal (ZLocAt ℓ))) L h4) x = 0 ↔ _
  rw [← y1CoordRingQuotientEquiv_mk (ZLocAt ℓ) (maximalIdeal (ZLocAt ℓ)) L h4 hLZ x,
    ← map_zero (y1CoordRingQuotientEquiv _ _ L h4 hLZ),
    (y1CoordRingQuotientEquiv _ _ L h4 hLZ).injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem,
    hmax, Ideal.map_span, Set.image_singleton, map_natCast]

/-- **Mod-`ℓ` characteristic polynomial congruence for the Hecke correspondence**: for every
`L ≥ 5`, prime `ℓ ∤ L`, and `c_a, c_b : ℤ`, the degree-`ℓ + 1` characteristic polynomial of
`y1RatHeckeComap₂ (c_a • a + c_b • b)` over `Y1RatFunctionField L` reduces modulo `ℓ` to
`(X - g^ℓ)(X^ℓ - ⟨ℓ⟩ g)` with `ℓ`-integral denominators. -/
theorem charPolyHecke_tateLinComb_mod_ell (L ℓ : ℕ) [NeZero L] [NeZero ℓ]
    [hℓ : Fact ℓ.Prime] (hL : 5 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1RatCoordRing L)] [IsDomain (Y1EllRatCoordRing hL hℓ.out.two_le)]
    [IsDomain (Y1CoordRing (ZMod ℓ) L)] (c_a c_b : ℤ) :
    have h4 : 4 ≤ L := by omega
    have hcop : Nat.Coprime ℓ L := hℓ.out.coprime_iff_not_dvd.mpr hℓL
    let u_ℓ : (ZMod L)ˣ := ZMod.unitOfCoprime ℓ hcop
    let A_Z := Y1CoordRing (ZLocAt ℓ) L; let A_F := Y1CoordRing (ZMod ℓ) L
    let F₀ := Y1RatFunctionField L; let E₀ := Y1EllRatFunctionField hL hℓ.out.two_le
    let redA : A_Z →+* A_F := y1CoordRingMap (zLocAtToZMod ℓ) L h4
    let ιZ : A_Z →+* F₀ :=
      (algebraMap (Y1RatCoordRing L) F₀).comp (y1CoordRingMap (algebraMap (ZLocAt ℓ) ℚ) L h4)
    let instAlg : Algebra F₀ E₀ := (y1RatHeckeComap₁ hL hℓ.out hcop).toAlgebra
    let _ := finiteDimensional_y1EllRat_over_rat hL hℓ.out hcop
    let g_Q : F₀ :=
      algebraMap (Y1RatCoordRing L) F₀ (c_a • y1RatUniversalA L + c_b • y1RatUniversalB L)
    let g_F : A_F := c_a • y1CoordA (ZMod ℓ) L h4 + c_b • y1CoordB (ZMod ℓ) L h4
    let χ : F₀[X] := (LinearMap.mulLeft F₀ (y1RatHeckeComap₂ hL hℓ.out hcop g_Q)).charpoly
    let igusa : A_F[X] := (Polynomial.X - Polynomial.C (g_F ^ ℓ)) *
      (Polynomial.X ^ ℓ - Polynomial.C (localDiamondCoordAut (ZMod ℓ) L h4 u_ℓ g_F))
    Module.finrank F₀ E₀ = ℓ + 1 ∧
    ∀ k : ℕ, ∃ num den : A_Z,
      redA den ≠ 0 ∧ χ.coeff k * ιZ den = ιZ num ∧ redA num = igusa.coeff k * redA den := by
  classical
  intro h4 hcop u_ℓ A_Z A_F F₀ E₀ redA ιZ instAlg instFD g_Q g_F χ igusa
  have hLZ := isUnit_natCast_zLocAt L ℓ hℓL
  have _ : IsDomain A_Z :=
    (y1CoordRingMap_fractionRing_injective (R := ZLocAt ℓ) (K := ℚ) h4 hLZ).isDomain
  have _ : CharZero (Y1RatCoordRing L) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (Y1RatCoordRing L)).injective
  have _ : CharZero F₀ := charZero_of_injective_algebraMap (algebraMap ℚ F₀).injective
  have _ : Algebra.Smooth (ZLocAt ℓ) A_Z := smooth_y1CoordRing_of_isUnit (ZLocAt ℓ) L h4 hLZ
  have _ : IsNoetherianRing A_Z := Algebra.FiniteType.isNoetherianRing (ZLocAt ℓ) A_Z
  have hker := y1CoordRingMap_zLocAtToZMod_ker L ℓ h4 hℓL
  have hπ0 : (ℓ : A_Z) ≠ 0 := fun h0 ↦ (Nat.cast_ne_zero (R := F₀).mpr hℓ.out.ne_zero)
    (by simpa only [map_natCast, map_zero] using congrArg ιZ h0)
  have hπtop : Ideal.span ({(ℓ : A_Z)} : Set A_Z) ≠ ⊤ := fun htop ↦
    one_ne_zero (by simpa only [map_one] using
      (RingHom.mem_ker (f := redA)).mp ((hker.trans htop).symm ▸ Submodule.mem_top : (1 : A_Z) ∈ _))
  have hsep := gauss_separated_of_isNoetherianRing hπ0 hπtop
  have hιZ_inj : Function.Injective ιZ :=
    (IsFractionRing.injective (Y1RatCoordRing L) F₀).comp
      (y1CoordRingMap_fractionRing_injective (R := ZLocAt ℓ) (K := ℚ) h4 hLZ)
  have hspec_pt (h_av : A_F) (hh0 : h_av ≠ 0) :
      ∃ (K_loc : Type) (_ : Field K_loc) (_ : ValuativeRel K_loc) (_ : TopologicalSpace K_loc)
        (_ : IsNonarchimedeanLocalField K_loc) (_ : CharZero K_loc) (_ : CharP 𝓀[K_loc] ℓ)
        (_ : Algebra (ZMod ℓ) 𝓀[K_loc]) (ψ_k : A_F →ₐ[ZMod ℓ] 𝓀[K_loc])
        (P_O : A_Z →+* 𝒪[K_loc]) (P_K : F₀ →+* K_loc),
        ψ_k h_av ≠ 0 ∧ (∀ x, residue 𝒪[K_loc] (P_O x) = ψ_k (redA x)) ∧
        (∀ x, P_K (ιZ x) = algebraMap 𝒪[K_loc] K_loc (P_O x)) ∧ Module.finrank F₀ E₀ = ℓ + 1 ∧
        ∀ k, ∃ cO : 𝒪[K_loc], (cO : K_loc) = P_K (χ.coeff k) ∧
          residue 𝒪[K_loc] cO = ψ_k (igusa.coeff k) := by
    obtain ⟨K_loc, _, _, _, _, _, _, _, hchar, hAlg, hunram, ψ_k, hav, hj0, hj1728, hord⟩ :=
      exists_ordinary_finiteField_spec L ℓ h4 hℓL h_av hh0
    obtain ⟨P_O, P_K, H, _, _, _, aH, bH, Γv, _, v, hv, hchar_res, hPO_res, hPK_ιZ, hfinrank_E,
      hfr, hmin, σ₀, hcard_hom, hroots⟩ :=
      ordinary_lift_hecke_roots_spec L ℓ hL hℓL K_loc hunram ψ_k hj0 hj1728 hord
    let _ := hchar_res; have _ := isLocalHom_localIntInc v hv
    let ι_res : 𝓀[K_loc] →+* ResidueField v.valuationSubring := ResidueField.map (localIntInc v hv)
    let f0 : A_F →+* ResidueField v.valuationSubring := ι_res.comp ψ_k.toRingHom
    have hfg0 : f0 (g_F ^ ℓ) =
        (c_a • f0 (y1CoordA (ZMod ℓ) L h4) + c_b • f0 (y1CoordB (ZMod ℓ) L h4)) ^ ℓ :=
      (map_pow f0 g_F ℓ).trans (congrArg (· ^ ℓ)
        ((map_add f0 _ _).trans (congrArg₂ (· + ·) (map_zsmul f0 c_a _) (map_zsmul f0 c_b _))))
    have hfgD : f0 (localDiamondCoordAut (ZMod ℓ) L h4 u_ℓ g_F) =
        c_a • f0 (localDiamondCoordAut (ZMod ℓ) L h4 u_ℓ (y1CoordA (ZMod ℓ) L h4)) +
          c_b • f0 (localDiamondCoordAut (ZMod ℓ) L h4 u_ℓ (y1CoordB (ZMod ℓ) L h4)) :=
      (congrArg f0 (localDiamondCoordAut_zsmul_add (ZMod ℓ) L h4 u_ℓ c_a c_b _ _)).trans
        ((map_add f0 _ _).trans (congrArg₂ (· + ·) (map_zsmul f0 c_a _) (map_zsmul f0 c_b _)))
    have hmain := charpoly_roots_to_localInt P_K Γv v hv
      (y1RatHeckeComap₂ hL hℓ.out hcop g_Q) (c_a • aH + c_b • bH) hfr (hmin c_a c_b)
      (ψ_k (g_F ^ ℓ)) (ψ_k (localDiamondCoordAut (ZMod ℓ) L h4 u_ℓ g_F)) <| by
        have hzp (z : ℤ) : (z : ResidueField v.valuationSubring) ^ ℓ = z := by
          let _ : Algebra (ZMod ℓ) (ResidueField v.valuationSubring) :=
            (ZMod.castHom (dvd_refl ℓ) _).toAlgebra
          simpa only [map_pow, map_intCast] using
            congrArg (algebraMap (ZMod ℓ) (ResidueField v.valuationSubring))
              (ZMod.pow_card (z : ZMod ℓ))
        have hlinpow (x y : ResidueField v.valuationSubring) :
            (c_a • x + c_b • y) ^ ℓ = c_a • (x ^ ℓ) + c_b • (y ^ ℓ) := by
          rw [add_pow_char, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, mul_pow,
            mul_pow, hzp, hzp]
        refine ⟨σ₀, hcard_hom, fun σ ↦ ?_⟩
        obtain ⟨aO, bO, hK, h0, hne⟩ := hroots σ
        refine ⟨c_a • aO + c_b • bO, ?_, fun hσ ↦ ?_, fun hσ ↦ ?_⟩
        · rcases Prod.mk.inj hK with ⟨ha, hb⟩
          change algebraMap v.valuationSubring _ (c_a • aO + c_b • bO) = _
          rw [map_add, map_zsmul, map_zsmul]
          change c_a • (aO : AlgebraicClosure K_loc) + c_b • (bO : AlgebraicClosure K_loc) = _
          rw [ha, hb, map_add, map_zsmul, map_zsmul]
        · rcases Prod.mk.inj (h0 hσ) with ⟨ha, hb⟩
          rw [map_add, map_zsmul, map_zsmul, ha, hb, ← hlinpow]; exact hfg0.symm
        · rcases Prod.mk.inj (hne hσ) with ⟨ha, hb⟩
          rw [map_add, map_zsmul, map_zsmul, hlinpow, ha, hb]; exact hfgD.symm
    have hig_map : igusa.map ψ_k.toRingHom = (Polynomial.X - Polynomial.C (ψ_k (g_F ^ ℓ))) *
        (Polynomial.X ^ ℓ - Polynomial.C (ψ_k (localDiamondCoordAut (ZMod ℓ) L h4 u_ℓ g_F))) := by
      simp only [igusa, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    refine ⟨K_loc, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      hchar, hAlg, ψ_k, P_O, P_K, hav, hPO_res, hPK_ιZ, hfinrank_E, fun k ↦ ?_⟩
    obtain ⟨cO, hcO, hres⟩ := hmain k
    exact ⟨cO, hcO, by rw [hres, ← hig_map, Polynomial.coeff_map]; rfl⟩
  have hfinrank : Module.finrank F₀ E₀ = ℓ + 1 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr, _⟩ := hspec_pt 1 one_ne_zero; exact hfr
  refine ⟨hfinrank, fun k ↦ ?_⟩
  obtain ⟨⟨aQ, ⟨bQ, hbQ⟩⟩, habQ⟩ :=
    IsLocalization.surj (nonZeroDivisors (Y1RatCoordRing L)) (χ.coeff k)
  let eBC := y1CoordRingBaseChangeEquiv (ZLocAt ℓ) ℚ L h4 hLZ
  obtain ⟨n₁, hn₁, a₁, ha₁⟩ := exists_nat_smul_eq_one_tmul (ℓ := ℓ) (eBC.symm aQ)
  obtain ⟨n₂, hn₂, b₁, hb₁⟩ := exists_nat_smul_eq_one_tmul (ℓ := ℓ) (eBC.symm bQ)
  have hclear (n : ℕ) (xQ : Y1RatCoordRing L) (x₁ : A_Z)
      (hx : n • eBC.symm xQ = (1 : ℚ) ⊗ₜ[ZLocAt ℓ] x₁) :
      (n : Y1RatCoordRing L) * xQ = y1CoordRingMap (algebraMap (ZLocAt ℓ) ℚ) L h4 x₁ := by
    have h1 := congrArg eBC hx
    rwa [map_nsmul, eBC.apply_symm_apply, y1CoordRingBaseChangeEquiv_tmul, map_one, _root_.one_mul,
      nsmul_eq_mul] at h1
  have ha₁' := hclear n₁ aQ a₁ ha₁; have hb₁' := hclear n₂ bQ b₁ hb₁
  let a₀ : A_Z := (n₂ : A_Z) * a₁; let b₀ : A_Z := (n₁ : A_Z) * b₁
  have hb₀0 : b₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (y1CoordRingMap (algebraMap (ZLocAt ℓ) ℚ) L h4) h0
    rw [map_mul, map_natCast, map_zero, ← hb₁'] at h1
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn₁)
      (mul_ne_zero (Nat.cast_ne_zero.mpr hn₂) (nonZeroDivisors.ne_zero hbQ)) h1
  have hχ_frac : χ.coeff k * ιZ b₀ = ιZ a₀ := by
    have hmulZ (n : ℕ) (xQ : Y1RatCoordRing L) (x₁ : A_Z)
        (hx : (n : Y1RatCoordRing L) * xQ = y1CoordRingMap (algebraMap (ZLocAt ℓ) ℚ) L h4 x₁)
        (m : ℕ) :
        ιZ ((m : A_Z) * x₁) = (m : F₀) * (n : F₀) * algebraMap (Y1RatCoordRing L) F₀ xQ := by
      dsimp only [ιZ]; rw [RingHom.comp_apply, map_mul, map_natCast, ← hx, map_mul, map_mul,
        map_natCast, map_natCast, mul_assoc]
    rw [hmulZ n₂ bQ b₁ hb₁' n₁, hmulZ n₁ aQ a₁ ha₁' n₂, mul_comm (n₂ : F₀) (n₁ : F₀), ← mul_assoc,
      mul_comm (χ.coeff k) ((n₁ : F₀) * (n₂ : F₀)), mul_assoc, habQ]
  obtain ⟨den, hden_not, hb₀_fac⟩ := exists_gauss_factor hsep hb₀0
  set m_b := gaussValNat hsep b₀ hb₀0
  have hden_red : redA den ≠ 0 := fun h0 ↦ hden_not (hker ▸ h0)
  by_cases ha₀0 : a₀ = 0
  · have hχ0 : χ.coeff k = 0 := by
      rw [ha₀0, map_zero] at hχ_frac
      exact (mul_eq_zero.mp hχ_frac).resolve_right fun h0 ↦
        hb₀0 (hιZ_inj (h0.trans (map_zero ιZ).symm))
    have hig0 : igusa.coeff k = 0 := by
      by_contra hne
      obtain ⟨_, _, _, _, _, _, _, _, ψ_k, _, _, hav, _, _, _, hch⟩ := hspec_pt (igusa.coeff k) hne
      obtain ⟨cO, hcO, hres⟩ := hch k; rw [hχ0, map_zero] at hcO
      rw [show cO = 0 from Subtype.ext hcO, map_zero] at hres; exact hav hres.symm
    exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by simp [hχ0], by simp [hig0]⟩
  · obtain ⟨u_a, hua_not, ha₀_fac⟩ := exists_gauss_factor hsep ha₀0
    set m_a := gaussValNat hsep a₀ ha₀0
    have hua_red : redA u_a ≠ 0 := fun h0 ↦ hua_not (hker ▸ h0)
    have hℓ_ne : ιZ (ℓ : A_Z) ≠ 0 := by
      rw [map_natCast]; exact Nat.cast_ne_zero.mpr hℓ.out.ne_zero
    have hmb_le : m_b ≤ m_a := by
      by_contra hlt
      have hfac_eq : χ.coeff k * ιZ ((ℓ : A_Z) ^ (m_b - m_a) * den) = ιZ u_a := by
        apply mul_left_cancel₀ (pow_ne_zero m_a hℓ_ne)
        calc (ιZ (ℓ : A_Z)) ^ m_a * (χ.coeff k * ιZ ((ℓ : A_Z) ^ (m_b - m_a) * den))
            = χ.coeff k * ((ιZ (ℓ : A_Z)) ^ (m_a + (m_b - m_a)) * ιZ den) := by
              rw [pow_add, map_mul, map_pow]; ring
          _ = χ.coeff k * ιZ b₀ := by
              rw [show m_a + (m_b - m_a) = m_b by omega, hb₀_fac, map_mul, map_pow]
          _ = ιZ a₀ := hχ_frac
          _ = (ιZ (ℓ : A_Z)) ^ m_a * ιZ u_a := by rw [ha₀_fac, map_mul, map_pow]
      obtain ⟨K_loc, _, _, _, _, _, _, _, ψ_k, P_O, P_K, hav, hres, hcomp, _, hch⟩ :=
        hspec_pt (redA u_a) hua_red
      obtain ⟨cO, hcO, _⟩ := hch k
      have h1 := congrArg P_K hfac_eq; rw [map_mul, ← hcO, hcomp, hcomp] at h1
      have h3 := congrArg (residue 𝒪[K_loc])
        (Subtype.ext h1 : cO * P_O ((ℓ : A_Z) ^ (m_b - m_a) * den) = P_O u_a)
      rw [map_mul, map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast, hres, hres,
        CharP.cast_eq_zero 𝓀[K_loc] ℓ, zero_pow (by omega), zero_mul, mul_zero] at h3
      exact hav h3.symm
    let num : A_Z := (ℓ : A_Z) ^ (m_a - m_b) * u_a
    have hnum_eq : χ.coeff k * ιZ den = ιZ num := by
      apply mul_left_cancel₀ (pow_ne_zero m_b hℓ_ne)
      calc (ιZ (ℓ : A_Z)) ^ m_b * (χ.coeff k * ιZ den)
          = χ.coeff k * ιZ b₀ := by rw [hb₀_fac, map_mul, map_pow]; ring
        _ = ιZ a₀ := hχ_frac
        _ = (ιZ (ℓ : A_Z)) ^ m_b * ιZ num := by
          dsimp only [num]
          rw [ha₀_fac, map_mul, map_pow, map_mul, map_pow, ← mul_assoc, ← pow_add,
            show m_b + (m_a - m_b) = m_a by omega]
    refine ⟨num, den, hden_red, hnum_eq, ?_⟩
    by_contra hdiff_ne
    obtain ⟨K_loc, _, _, _, _, _, _, _, ψ_k, P_O, P_K, hav, hres, hcomp, _, hch⟩ :=
      hspec_pt (redA num - igusa.coeff k * redA den) (sub_ne_zero.mpr hdiff_ne)
    obtain ⟨cO, hcO, hres_cO⟩ := hch k
    have h1 := congrArg P_K hnum_eq; rw [map_mul, ← hcO, hcomp, hcomp] at h1
    have h3 := congrArg (residue 𝒪[K_loc]) (Subtype.ext h1 : cO * P_O den = P_O num)
    rw [map_mul, hres_cO, hres, hres] at h3
    exact hav (by
      rw [map_sub, map_mul ψ_k (igusa.coeff k) (redA den)]; exact sub_eq_zero.mpr h3.symm)

end ModEllCharpoly

end PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure
