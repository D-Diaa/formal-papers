/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import PaperLib.AlgebraicGeometry.AbelianVariety.LineBundle.CubeIdentity
public import PaperLib.AlgebraicGeometry.AbelianVariety.Torsion
public import PaperLib.AlgebraicGeometry.Variety.GeometricallyIntegral
public import PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison.KummerPicardTorsion
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic.Ring
import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.CurvePencil
import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.ProjSpaceSlice
import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.ProjectiveModel
import PaperLib.AlgebraicGeometry.CartierDivisor.OrderSupport
import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup
import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PicZero

/-!
# Generating Smooth Curve Covers and Rational `Pic⁰` Tate-Module Injectivity

This module builds finite smooth generating curve covers on abelian varieties over algebraically
closed fields and proves rational `Pic⁰` Tate-module injectivity under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), without dual abelian varieties or Néron models:

* **Primitive Picard subgroup & iterated curve sums**: defines `PrimitiveLineBundle A`, iterated
  fiber products `iterProd`, and group-law sums `iterSumOver`, proving the additive pullback
  formula `pullback_iterSumOver_of_isPrimitive`.
* **Function-field norm kernel bound**: proves that any dominant morphism from a proper pointed
  integral scheme to `A` has finite-exponent kernel on torsion line bundles
  (`pow_eq_one_of_pullback_eq_one_of_dominant`, `exists_pow_eq_one_of_surjective_iterSumOver`).
* **Generating curve covers & `V_ℓ(Pic⁰(A))` injection**: constructs a finite generating family of
  pointed smooth proper geometrically integral curves on every abelian variety `A / K` of dimension
  `dim A ≥ 1` (`exists_generating_smooth_curve_family`) and deduces injectivity of the restriction
  map `V_ℓ(PrimitiveLineBundle A) →ₗ[ℚ_[ℓ]] ∏ᵢ V_ℓ(Pic⁰(Cᵢ))`
  (`primitivePicRationalTateToCurves_injective`,
  `exists_smooth_curve_family_injective_rationalTate`).

## References
* A. Weil, *Variétés abéliennes et courbes algébriques*, Hermann, Paris (1948).
* S. Lang, *Abelian Varieties*, Interscience, New York (1959), Chs. III–IV.
* D. Mumford, *Abelian Varieties*, Oxford Univ. Press (1970), §6.
* J. S. Milne, *Abelian Varieties*, *Arithmetic Geometry*, Springer (1986), Ch. V, §15.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Polynomial
open AlgebraicGeometry TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.AbelianVariety PaperLib
open PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison
open scoped BigOperators TensorProduct IntermediateField nonZeroDivisors
open scoped CategoryTheory.MonObj AbelianVariety.Hom

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

universe u

/-! ### Section 1: Generating Smooth Curve Covers and `V_ℓ(Pic⁰(A))` Injection -/

section CurveCovers

private abbrev finCons {α : Type*} (a : α) {n : ℕ} (v : Fin n → α) : Fin (n + 1) → α
  | ⟨0, _⟩ => a | ⟨k + 1, hk⟩ => v ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private abbrev finConsDep {n : ℕ} {P : Fin (n + 1) → Sort*}
    (a : P 0) (v : ∀ k : Fin n, P k.succ) : ∀ i : Fin (n + 1), P i
  | ⟨0, _⟩ => a | ⟨k + 1, hk⟩ => v ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private lemma isOver_comp {K : Type u} [Field K] {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] [Scheme.Over Z (Spec (.of K))]
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f.IsOver (Spec (.of K))) (hg : g.IsOver (Spec (.of K))) :
    (f ≫ g).IsOver (Spec (.of K)) := ⟨by rw [Category.assoc, hg.comp_over, hf.comp_over]⟩

private def toOverHom {K : Type u} [Field K] {W : Scheme.{u}} [W.Over (Spec (.of K))]
    (A : AbelianVariety K) (f : W ⟶ A.toScheme) (hf : f.IsOver (Spec (.of K))) :
    Over.mk (W ↘ Spec (.of K)) ⟶ A.toOver := Over.homMk f hf.comp_over

private lemma specSelf_eq_id (K : Type u) [Field K] :
    Spec (.of K) ↘ Spec (.of K) = 𝟙 (Spec (.of K)) := by rw [specOverSpec_over]; simp

private lemma one_toOver_left {K : Type u} [Field K] {W : Scheme.{u}} [W.Over (Spec (.of K))]
    (A : AbelianVariety K) :
    ((1 : Over.mk (W ↘ Spec (.of K)) ⟶ A.toOver)).left = (W ↘ Spec (.of K)) ≫ A.zeroSection := by
  rw [CategoryTheory.Hom.one_def, Over.comp_left, Over.toUnit_left]; rfl

/-- The **primitive Picard subgroup** `Pic^τ₀(A) ⊆ Pic(A)` of an abelian variety `A`. -/
@[expose] def primitiveLineBundleSubgroup {K : Type u} [Field K] (A : AbelianVariety K) :
    Subgroup (LineBundleClass A.toScheme) where
  carrier := {L | IsPrimitiveLineBundle A L}
  mul_mem' h₁ h₂ := h₁.mul h₂
  one_mem' := isPrimitiveLineBundle_one A
  inv_mem' h := h.inv

@[simp] theorem mem_primitiveLineBundleSubgroup_iff {K : Type u} [Field K] {A : AbelianVariety K}
    {L : LineBundleClass A.toScheme} :
    L ∈ primitiveLineBundleSubgroup A ↔ IsPrimitiveLineBundle A L := Iff.rfl

/-- Additive group of primitive line-bundle classes on an abelian variety `A`. -/
abbrev PrimitiveLineBundle {K : Type u} [Field K] (A : AbelianVariety K) :=
  Additive ↥(primitiveLineBundleSubgroup A)

/-- Functorial pullback `PrimitiveLineBundle B →+ PrimitiveLineBundle A` along `f : A ⟶ B`. -/
@[expose] def primitiveLineBundlePullbackHom {K : Type u} [Field K] {A B : AbelianVariety K}
    (f : A ⟶ B) : PrimitiveLineBundle B →+ PrimitiveLineBundle A where
  toFun L := Additive.ofMul
    ⟨LineBundleClass.pullback (Hom.toSchemeHom f) L.toMul.1, L.toMul.2.pullback f⟩
  map_zero' := Additive.toMul.injective (Subtype.ext (LineBundleClass.pullback_one _))
  map_add' _ _ := Additive.toMul.injective (Subtype.ext (LineBundleClass.pullback_mul _ _ _))

@[simp] theorem coe_primitiveLineBundlePullbackHom_apply {K : Type u} [Field K]
    {A B : AbelianVariety K} (f : A ⟶ B) (L : PrimitiveLineBundle B) :
    ((primitiveLineBundlePullbackHom f L).toMul : LineBundleClass A.toScheme) =
      LineBundleClass.pullback (Hom.toSchemeHom f) L.toMul.1 := rfl

/-- Dependent pair carrying `iterProd K r Z` together with its `Spec K`-scheme structure. -/
@[expose] def iterProdPair (K : Type u) [Field K] :
    (r : ℕ) → (Z : Fin r → Scheme.{u}) → [∀ i, (Z i).Over (Spec (.of K))] →
      Σ P : Scheme.{u}, P.Over (Spec (.of K))
  | 0, _, _ => ⟨Spec (.of K), inferInstance⟩
  | r + 1, Z, _ => let Q := iterProdPair K r (fun i ↦ Z i.succ); let _ := Q.2
    ⟨(Z 0).prodOverField K Q.1, inferInstance⟩

/-- Iterated fiber product `Z₀ ×_K ⋯ ×_K Z_{r-1}` over `Spec K`. -/
abbrev iterProd (K : Type u) [Field K] (r : ℕ) (Z : Fin r → Scheme.{u})
    [∀ i, (Z i).Over (Spec (.of K))] : Scheme.{u} := (iterProdPair K r Z).1

/-- Canonical `Spec K`-scheme structure on `iterProd K r Z`. -/
instance instOverIterProd {K : Type u} [Field K] (r : ℕ) (Z : Fin r → Scheme.{u})
    [∀ i, (Z i).Over (Spec (.of K))] : (iterProd K r Z).Over (Spec (.of K)) :=
  (iterProdPair K r Z).2

/-- Canonical `i`-th coordinate projection `iterProd K r Z ⟶ Z i`. -/
@[expose] def iterProdProj (K : Type u) [Field K] : (r : ℕ) →
    (Z : Fin r → Scheme.{u}) → [∀ i, (Z i).Over (Spec (.of K))] →
      (i : Fin r) → iterProd K r Z ⟶ Z i
  | 0, _, _, i => i.elim0
  | r + 1, Z, _, i => Fin.cases ((Z 0).prodOverFieldFst K (iterProd K r (fun k ↦ Z k.succ)))
      (fun j ↦ (Z 0).prodOverFieldSnd K (iterProd K r (fun k ↦ Z k.succ)) ≫
        iterProdProj K r (fun k ↦ Z k.succ) j) i

private def iterProdTailProj (K : Type u) [Field K] {r : ℕ} (Z : Fin (r + 1) → Scheme.{u})
    [∀ i, (Z i).Over (Spec (.of K))] : iterProd K (r + 1) Z ⟶ iterProd K r (fun k ↦ Z k.succ) :=
  (Z 0).prodOverFieldSnd K (iterProd K r (fun k ↦ Z k.succ))

private lemma iterProdTailProj_isOver (K : Type u) [Field K] {r : ℕ}
    (Z : Fin (r + 1) → Scheme.{u}) [∀ i, (Z i).Over (Spec (.of K))] :
    (iterProdTailProj K Z).IsOver (Spec (.of K)) := ⟨pullback.condition.symm⟩

instance instIsOverIterProdProj {K : Type u} [Field K] : ∀ {r : ℕ} (Z : Fin r → Scheme.{u})
    [∀ i, (Z i).Over (Spec (.of K))] (i : Fin r), (iterProdProj K r Z i).IsOver (Spec (.of K))
  | 0, _, _, i => i.elim0
  | r + 1, Z, _, i => ⟨by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact rfl
    · have _ := instIsOverIterProdProj (K := K) (fun k : Fin r ↦ Z k.succ) j
      change (iterProdTailProj K Z ≫ iterProdProj K r (fun k : Fin r ↦ Z k.succ) j) ≫ _ = _
      rw [Category.assoc, HomIsOver.comp_over, (iterProdTailProj_isOver K Z).comp_over]⟩

private def iterProdSuccLift (K : Type u) [Field K] {W : Scheme.{u}} [W.Over (Spec (.of K))]
    {r : ℕ} (Z : Fin (r + 1) → Scheme.{u}) [∀ i, (Z i).Over (Spec (.of K))]
    (q₀ : W ⟶ Z 0) (q₁ : W ⟶ iterProd K r (fun i ↦ Z i.succ))
    (hq₀ : q₀.IsOver (Spec (.of K))) (hq₁ : q₁.IsOver (Spec (.of K))) :
    Over.mk (W ↘ Spec (.of K)) ⟶ Over.mk (iterProd K (r + 1) Z ↘ Spec (.of K)) :=
  Over.homMk (pullback.lift q₀ q₁ (hq₀.comp_over.trans hq₁.comp_over.symm)) (by
    change pullback.lift q₀ q₁ _ ≫ (pullback.fst _ _ ≫ (Z 0 ↘ Spec (.of K))) = _
    rw [← Category.assoc, pullback.lift_fst, hq₀.comp_over]; rfl)

private def iterProdLiftAux (K : Type u) [Field K] {W : Scheme.{u}} [W.Over (Spec (.of K))] :
    (r : ℕ) → (Z : Fin r → Scheme.{u}) → [∀ i, (Z i).Over (Spec (.of K))] →
      (g : ∀ i, W ⟶ Z i) → (hg : ∀ i, (g i).IsOver (Spec (.of K))) →
      Over.mk (W ↘ Spec (.of K)) ⟶ Over.mk (iterProd K r Z ↘ Spec (.of K))
  | 0, Z, _, _, _ => Over.homMk (U := Over.mk (W ↘ Spec (.of K)))
      (V := Over.mk (iterProd K 0 Z ↘ Spec (.of K))) (W ↘ Spec (.of K) : W ⟶ iterProd K 0 Z) (by
        change (W ↘ Spec (.of K)) ≫ (Spec (.of K) ↘ Spec (.of K)) = _
        rw [specSelf_eq_id, Category.comp_id]; rfl)
  | r + 1, Z, _, g, hg =>
    let gl := iterProdLiftAux K r (fun k ↦ Z k.succ) (fun k ↦ g k.succ) (fun k ↦ hg k.succ)
    iterProdSuccLift K Z (g 0) gl.left (hg 0) ⟨gl.w⟩

/-- Universal morphism `W ⟶ iterProd K r Z` induced by `K`-morphisms `g i : W ⟶ Z i`. -/
def iterProdLift (K : Type u) [Field K] {W : Scheme.{u}} [W.Over (Spec (.of K))]
    {r : ℕ} (Z : Fin r → Scheme.{u}) [∀ i, (Z i).Over (Spec (.of K))] (g : ∀ i, W ⟶ Z i)
    (hg : ∀ i, (g i).IsOver (Spec (.of K))) : W ⟶ iterProd K r Z :=
  (iterProdLiftAux K r Z g hg).left

@[reassoc (attr := simp)] theorem iterProdLift_proj {K : Type u} [Field K] {W : Scheme.{u}}
    [W.Over (Spec (.of K))] : ∀ {r : ℕ} (Z : Fin r → Scheme.{u}) [∀ i, (Z i).Over (Spec (.of K))]
      (g : ∀ i, W ⟶ Z i) (hg : ∀ i, (g i).IsOver (Spec (.of K))) (i : Fin r),
      iterProdLift K Z g hg ≫ iterProdProj K r Z i = g i
  | 0, _, _, _, _, i => i.elim0
  | r + 1, Z, _, g, hg, i => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact pullback.lift_fst _ _ _
    · change iterProdLift K Z g hg ≫ iterProdTailProj K Z ≫
        iterProdProj K r (fun k ↦ Z k.succ) j = g j.succ
      rw [← Category.assoc, show iterProdLift K Z g hg ≫ iterProdTailProj K Z =
        iterProdLift K (fun k : Fin r ↦ Z k.succ) (fun k ↦ g k.succ) (fun k ↦ hg k.succ) from
        pullback.lift_snd _ _ _]
      exact iterProdLift_proj (fun k ↦ Z k.succ) (fun k ↦ g k.succ) (fun k ↦ hg k.succ) j

/-- The iterated fiber product of proper `K`-schemes is proper over `Spec K`. -/
theorem isProper_iterProd (K : Type u) [Field K] : ∀ {r : ℕ} (Z : Fin r → Scheme.{u})
    [∀ i, (Z i).Over (Spec (.of K))], (∀ i, IsProper (Z i ↘ Spec (.of K))) →
    IsProper (iterProd K r Z ↘ Spec (.of K))
  | 0, _, _, _ => by change IsProper (Spec (.of K) ↘ Spec (.of K)); infer_instance
  | r + 1, Z, _, hp => by
    have _ := isProper_iterProd K (fun i : Fin r ↦ Z i.succ) (fun i ↦ hp i.succ); have _ := hp 0
    have _ : IsProper ((Z 0).prodOverFieldFst K (iterProd K r (fun i : Fin r ↦ Z i.succ))) :=
      MorphismProperty.of_isPullback ((Z 0).isPullback_prodOverField K _).flip inferInstance
    change IsProper (((Z 0).prodOverFieldFst K _) ≫ (Z 0 ↘ Spec (.of K)))
    exact MorphismProperty.comp_mem @IsProper _ _ inferInstance inferInstance

private lemma isGI_iterProd (K : Type u) [Field K] : ∀ {r : ℕ} (Z : Fin r → Scheme.{u})
    [∀ i, (Z i).Over (Spec (.of K))], (∀ i, (Z i).IsGeometricallyIntegralVarietyOver K) →
    (iterProd K r Z).IsGeometricallyIntegralVarietyOver K
  | 0, _, _, _ => Scheme.instIsGeometricallyIntegralVarietyOverSpecSelf K
  | r + 1, Z, _, hgi =>
    let _ := isGI_iterProd K (fun i : Fin r ↦ Z i.succ) (fun i ↦ hgi i.succ)
    let _ := hgi 0; Scheme.instIsGeometricallyIntegralVarietyOverProdOverField K (Z 0) _

private def iterSumOverHom {K : Type u} [Field K] (A : AbelianVariety K) :
    (r : ℕ) → {Z : Fin r → Scheme.{u}} → [∀ i, (Z i).Over (Spec (.of K))] →
      (f : ∀ i, Z i ⟶ A.toScheme) → (hf : ∀ i, (f i).IsOver (Spec (.of K))) →
      Over.mk (iterProd K r Z ↘ Spec (.of K)) ⟶ A.toOver
  | 0, Z, _, _, _ => Over.homMk ((iterProd K 0 Z ↘ Spec (.of K)) ≫ A.zeroSection)
      (by rw [Category.assoc, A.zeroSection_comp_toOver_hom]; rfl)
  | r + 1, Z, _, f, hf =>
    let f₁ := Over.homMk (U := Over.mk (iterProd K (r + 1) Z ↘ Spec (.of K))) (V := A.toOver)
      (iterProdProj K (r + 1) Z 0 ≫ f 0) (by
        change (iterProdProj K (r + 1) Z 0 ≫ f 0) ≫ (A.toScheme ↘ Spec (.of K)) = _
        rw [Category.assoc, (hf 0).comp_over]; exact (instIsOverIterProdProj Z 0).comp_over)
    let tail : Over.mk (iterProd K (r + 1) Z ↘ Spec (.of K)) ⟶
        Over.mk (iterProd K r (fun i : Fin r ↦ Z i.succ) ↘ Spec (.of K)) :=
      Over.homMk (iterProdTailProj K Z) (iterProdTailProj_isOver K Z).comp_over
    f₁ * (tail ≫ iterSumOverHom A r (fun i : Fin r ↦ f i.succ) (fun i ↦ hf i.succ))

/-- Iterated group-law sum morphism `iterProd K r Z ⟶ A.toScheme` induced by `f i : Z i ⟶ A`. -/
def iterSumOver {K : Type u} [Field K] (A : AbelianVariety K) {r : ℕ}
    {Z : Fin r → Scheme.{u}} [∀ i, (Z i).Over (Spec (.of K))] (f : ∀ i, Z i ⟶ A.toScheme)
    (hf : ∀ i, (f i).IsOver (Spec (.of K))) : iterProd K r Z ⟶ A.toScheme :=
  (iterSumOverHom A r f hf).left

/-- `iterSumOver A f hf` is a morphism of `Spec K`-schemes. -/
theorem iterSumOver_isOver {K : Type u} [Field K] (A : AbelianVariety K) {r : ℕ}
    {Z : Fin r → Scheme.{u}} [∀ i, (Z i).Over (Spec (.of K))] (f : ∀ i, Z i ⟶ A.toScheme)
    (hf : ∀ i, (f i).IsOver (Spec (.of K))) : (iterSumOver A f hf).IsOver (Spec (.of K)) :=
  ⟨(iterSumOverHom A r f hf).w⟩

/-- On an empty family (`r = 0`), `iterSumOver` factors through the zero section of `A`. -/
theorem iterSumOver_zero {K : Type u} [Field K] (A : AbelianVariety K)
    {Z : Fin 0 → Scheme.{u}} [∀ i, (Z i).Over (Spec (.of K))] (f : ∀ i, Z i ⟶ A.toScheme)
    (hf : ∀ i, (f i).IsOver (Spec (.of K))) :
    iterSumOver A f hf = (iterProd K 0 Z ↘ Spec (.of K)) ≫ A.zeroSection := by
  dsimp only [iterSumOver, iterSumOverHom]; rfl

/-- Recursive group-law decomposition of `iterSumOver` on a nonempty family `Fin (r + 1)`. -/
theorem iterSumOver_succ_over {K : Type u} [Field K] (A : AbelianVariety K) {r : ℕ}
    {Z : Fin (r + 1) → Scheme.{u}} [∀ i, (Z i).Over (Spec (.of K))] (f : ∀ i, Z i ⟶ A.toScheme)
    (hf : ∀ i, (f i).IsOver (Spec (.of K))) :
    Over.homMk (iterSumOver A f hf) (iterSumOver_isOver A f hf).comp_over =
      (Over.homMk (U := Over.mk (iterProd K (r + 1) Z ↘ Spec (.of K))) (V := A.toOver)
        (iterProdProj K (r + 1) Z 0 ≫ f 0) (by
          change (iterProdProj K (r + 1) Z 0 ≫ f 0) ≫ (A.toScheme ↘ Spec (.of K)) = _
          rw [Category.assoc, (hf 0).comp_over]; exact (instIsOverIterProdProj Z 0).comp_over)) *
      (Over.homMk (U := Over.mk (iterProd K (r + 1) Z ↘ Spec (.of K))) (V := A.toOver)
        ((Z 0).prodOverFieldSnd K (iterProd K r (fun i ↦ Z i.succ)) ≫
          iterSumOver A (fun i : Fin r ↦ f i.succ) (fun i ↦ hf i.succ)) (by
          change ((Z 0).prodOverFieldSnd K _ ≫ _) ≫ (A.toScheme ↘ Spec (.of K)) = _
          rw [Category.assoc, (iterSumOver_isOver A _ _).comp_over]
          exact (iterProdTailProj_isOver K Z).comp_over)) := by
  dsimp only [iterSumOver, iterSumOverHom]; rfl

private lemma isPullback_prod_abelian {K : Type u} [Field K] (A B : AbelianVariety K) :
    IsPullback (Hom.toSchemeHom (AbelianVariety.prod.fst A B))
      (Hom.toSchemeHom (AbelianVariety.prod.snd A B)) A.toOver.hom B.toOver.hom := by
  have h1 : Hom.toSchemeHom (AbelianVariety.prod.fst A B) =
      (eqToIso (prod_toScheme A B)).hom ≫ pullback.fst A.toOver.hom B.toOver.hom := by
    simp [Hom.toSchemeHom, Over.fst_left]
  have h2 : Hom.toSchemeHom (AbelianVariety.prod.snd A B) =
      (eqToIso (prod_toScheme A B)).hom ≫ pullback.snd A.toOver.hom B.toOver.hom := by
    simp [Hom.toSchemeHom, Over.snd_left]
  rw [h1, h2]
  exact (IsPullback.of_hasPullback A.toOver.hom B.toOver.hom).of_iso (eqToIso
    (prod_toScheme A B)).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

private lemma pullback_mul_over_of_isPrimitive {K : Type u} [Field K] {A : AbelianVariety K}
    {W : Scheme.{u}} [W.Over (Spec (.of K))] (u v : Over.mk (W ↘ Spec (.of K)) ⟶ A.toOver)
    {L : LineBundleClass A.toScheme} (hL : IsPrimitiveLineBundle A L) :
    LineBundleClass.pullback (u * v).left L =
      LineBundleClass.pullback u.left L * LineBundleClass.pullback v.left L := by
  have hpb := isPullback_prod_abelian A A
  let g := hpb.lift u.left v.left (u.w.trans v.w.symm)
  have hg1 := hpb.lift_fst u.left v.left (u.w.trans v.w.symm)
  have hg2 := hpb.lift_snd u.left v.left (u.w.trans v.w.symm)
  let gO : Over.mk (W ↘ Spec (.of K)) ⟶ (A.prod A).toOver := Over.homMk g (by
    rw [← (Hom.toOverHom (AbelianVariety.prod.fst A A)).w, ← Category.assoc, hg1]; exact u.w)
  have hcomp : gO ≫ Hom.toOverHom (mulHom A) = u * v := by
    rw [mulHom_def, Hom.toOverHom_mul, MonObj.comp_mul]
    congr 1 <;> apply Over.OverMorphism.ext <;> [exact hg1; exact hg2]
  rw [← congrArg Over.Hom.left hcomp,
    show (gO ≫ Hom.toOverHom (mulHom A)).left = g ≫ Hom.toSchemeHom (mulHom A) from rfl,
    ← LineBundleClass.pullback_comp, isPrimitiveLineBundle_iff.mp hL, LineBundleClass.pullback_mul,
    LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, hg1, hg2]

/-- On `iterProd K r Z`, any primitive class `L` pulls back along `iterSumOver f` as the product
of coordinate pullbacks. -/
theorem pullback_iterSumOver_of_isPrimitive {K : Type u} [Field K] {A : AbelianVariety K} :
    ∀ {r : ℕ} {Z : Fin r → Scheme.{u}} [∀ i, (Z i).Over (Spec (.of K))]
      (f : ∀ i, Z i ⟶ A.toScheme) (hf : ∀ i, (f i).IsOver (Spec (.of K)))
      {L : LineBundleClass A.toScheme}, IsPrimitiveLineBundle A L →
      LineBundleClass.pullback (iterSumOver A f hf) L =
        ∏ i : Fin r, LineBundleClass.pullback (iterProdProj K r Z i ≫ f i) L
  | 0, _, _, _, _, L, _ => by
    rw [Fin.prod_univ_zero]; dsimp only [iterSumOver, iterSumOverHom]
    exact pullback_comp_zeroSection _ A L
  | r + 1, Z, _, f, hf, L, hL => by
    rw [Fin.prod_univ_succ]; dsimp only [iterSumOver, iterSumOverHom]
    rw [pullback_mul_over_of_isPrimitive _ _ hL]; congr 1
    change LineBundleClass.pullback
      (iterProdTailProj K Z ≫ iterSumOver A (fun i : Fin r ↦ f i.succ) (fun i ↦ hf i.succ)) L = _
    rw [← LineBundleClass.pullback_comp (iterProdTailProj K Z),
      pullback_iterSumOver_of_isPrimitive (fun i : Fin r ↦ f i.succ) (fun i ↦ hf i.succ) hL,
      ← LineBundleClass.pullbackHom_apply, map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp, ← Category.assoc]; rfl

private lemma iterSumOver_comp_point_over {K : Type u} [Field K] {A : AbelianVariety K} :
    ∀ {r : ℕ} {Z : Fin r → Scheme.{u}} [∀ i, (Z i).Over (Spec (.of K))]
      (f : ∀ i, Z i ⟶ A.toScheme) (hf : ∀ i, (f i).IsOver (Spec (.of K))) {W : Scheme.{u}}
      [W.Over (Spec (.of K))] (x : ∀ i, W ⟶ Z i) (hx : ∀ i, (x i).IsOver (Spec (.of K))),
      iterProdLiftAux K r Z x hx ≫ iterSumOverHom A r f hf =
        ∏ i : Fin r, toOverHom A (x i ≫ f i) (isOver_comp (hx i) (hf i))
  | 0, Z, _, _, _, W, _, x, hx => Over.OverMorphism.ext <| by
    rw [Fin.prod_univ_zero, one_toOver_left]; dsimp [iterSumOverHom]
    change (iterProdLiftAux K 0 Z x hx).left ≫ ((iterProd K 0 Z ↘ Spec (.of K)) ≫ A.zeroSection) = _
    rw [← Category.assoc]
    exact congrArg (· ≫ A.zeroSection) (iterProdLiftAux K 0 Z x hx).w
  | r + 1, Z, _, f, hf, W, _, x, hx => by
    rw [Fin.prod_univ_succ]; dsimp only [iterSumOverHom]; rw [MonObj.comp_mul]; congr 1
    · exact Over.OverMorphism.ext (by
        change iterProdLift K Z x hx ≫ iterProdProj K (r + 1) Z 0 ≫ f 0 = x 0 ≫ f 0
        rw [iterProdLift_proj_assoc])
    · have ht : iterProdLiftAux K (r + 1) Z x hx ≫
          Over.homMk (U := Over.mk (iterProd K (r + 1) Z ↘ Spec (.of K)))
            (V := Over.mk (iterProd K r (fun i ↦ Z i.succ) ↘ Spec (.of K)))
            (iterProdTailProj K Z) (iterProdTailProj_isOver K Z).comp_over =
          iterProdLiftAux K r (fun i ↦ Z i.succ) (fun i ↦ x i.succ) (fun i ↦ hx i.succ) :=
        Over.OverMorphism.ext (pullback.lift_snd _ _ _)
      rw [← Category.assoc, ht]
      exact iterSumOver_comp_point_over (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
        (fun i ↦ x i.succ) (fun i ↦ hx i.succ)

private lemma exists_poly_div_of_mem_adjoin_simple {K E : Type*} [Field K] [Field E] [Algebra K E]
    (x : E) {z : E} (hz : z ∈ K⟮x⟯) :
    ∃ p q : Polynomial K, Polynomial.aeval x q ≠ 0 ∧
      z = Polynomial.aeval x p / Polynomial.aeval x q := by
  let S : Subfield E :=
    { carrier := {w | ∃ p q : Polynomial K, Polynomial.aeval x q ≠ 0 ∧
        w = Polynomial.aeval x p / Polynomial.aeval x q}
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        exact ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, by
          rw [map_mul, map_mul, div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        exact ⟨p₁ * q₂ + q₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, by
          rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq₁ hq₂]⟩
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      neg_mem' := by rintro _ ⟨p, q, hq, rfl⟩; exact ⟨-p, q, hq, by rw [map_neg, neg_div]⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩; by_cases hp : Polynomial.aeval x p = 0
        · exact ⟨0, 1, by simp, by rw [hp, zero_div, inv_zero, map_zero, map_one, zero_div]⟩
        · exact ⟨q, p, hp, inv_div _ _⟩ }
  let S_if : IntermediateField K E :=
    { S with algebraMap_mem' := fun c ↦ ⟨Polynomial.C c, 1, by simp, by simp⟩ }
  have hsub : K⟮x⟯ ≤ S_if := IntermediateField.adjoin_le_iff.mpr fun t ht ↦ by
    rw [Set.mem_singleton_iff.mp ht]; exact ⟨Polynomial.X, 1, by simp, by simp⟩
  exact hsub hz

private lemma mem_base_of_pow_eq_transcendental {E M : Type*} [Field E] [Field M] [Algebra E M]
    {t : M} (ht : Transcendental E t) {x : M} (hx : x ∈ E⟮t⟯) {a : E} {n : ℕ} (hn : 1 ≤ n)
    (hxn : x ^ n = algebraMap E M a) : ∃ y : E, x = algebraMap E M y := by
  classical
  have hinj : Function.Injective (Polynomial.aeval (R := E) t) :=
    (injective_iff_map_eq_zero _).mpr fun p hp ↦ (transcendental_iff.mp ht) p hp
  by_cases ha : a = 0
  · subst ha; rw [map_zero] at hxn; exact ⟨0, by rw [map_zero]; exact eq_zero_of_pow_eq_zero hxn⟩
  obtain ⟨p₀, q₀, hq₀_ev, hrel₀⟩ := exists_poly_div_of_mem_adjoin_simple t hx
  have hq₀ : q₀ ≠ 0 := fun h0 ↦ hq₀_ev (by rw [h0, map_zero])
  let g := EuclideanDomain.gcd p₀ q₀
  have hg_ne : g ≠ 0 := fun hg0 ↦ hq₀ (EuclideanDomain.gcd_eq_zero_iff.mp hg0).2
  obtain ⟨p, hp⟩ := EuclideanDomain.gcd_dvd_left p₀ q₀
  obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right p₀ q₀
  have hbez : EuclideanDomain.gcdA p₀ q₀ * p + EuclideanDomain.gcdB p₀ q₀ * q = 1 :=
    mul_left_cancel₀ hg_ne <| by
      calc g * (EuclideanDomain.gcdA p₀ q₀ * p + EuclideanDomain.gcdB p₀ q₀ * q)
          = (g * p) * EuclideanDomain.gcdA p₀ q₀ + (g * q) * EuclideanDomain.gcdB p₀ q₀ := by ring
        _ = p₀ * EuclideanDomain.gcdA p₀ q₀ + q₀ * EuclideanDomain.gcdB p₀ q₀ := by rw [← hp, ← hq]
        _ = g * 1 := by rw [mul_one, ← EuclideanDomain.gcd_eq_gcd_ab p₀ q₀]
  have hrel : x * Polynomial.aeval t q = Polynomial.aeval t p := by
    have hg0 : Polynomial.aeval t g ≠ 0 := fun h0 ↦ hg_ne (hinj (h0.trans (map_zero _).symm))
    apply mul_right_cancel₀ hg0
    calc x * Polynomial.aeval t q * Polynomial.aeval t g
        = x * Polynomial.aeval t (g * q) := by rw [map_mul]; ring
      _ = Polynomial.aeval t (g * p) := by rw [← hq, hrel₀, div_mul_cancel₀ _ hq₀_ev, ← hp]
      _ = Polynomial.aeval t p * Polynomial.aeval t g := by rw [map_mul]; ring
  have hpn : p ^ n = Polynomial.C a * q ^ n := hinj <| by
    rw [map_pow, ← hrel, mul_pow, hxn, map_mul, Polynomial.aeval_C, map_pow]
  have hqu : IsUnit q := by
    have hcop : IsCoprime (p ^ n) q :=
      IsCoprime.pow_left ⟨EuclideanDomain.gcdA p₀ q₀, EuclideanDomain.gcdB p₀ q₀, hbez⟩
    have hq_dvd : q ∣ p ^ n := dvd_trans ⟨q ^ (n - 1), by rw [← pow_succ', Nat.sub_add_cancel hn]⟩
      ⟨Polynomial.C a, by rw [hpn, mul_comm]⟩
    obtain ⟨u, v, huv⟩ := hcop; obtain ⟨w, hw⟩ := hq_dvd
    exact isUnit_of_dvd_one ⟨u * w + v, by rw [← huv, hw]; ring⟩
  obtain ⟨b, hb, rfl⟩ := Polynomial.isUnit_iff.mp hqu
  have hp_deg : p.natDegree = 0 := by
    have h0 := congrArg Polynomial.natDegree hpn
    rw [Polynomial.natDegree_pow, ← map_pow, ← map_mul, Polynomial.natDegree_C] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by omega)
  have hpc : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp_deg
  rw [hpc, Polynomial.aeval_C, Polynomial.aeval_C] at hrel
  exact ⟨p.coeff 0 / b, by
    rw [map_div₀, ← hrel, mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).mpr hb.ne_zero)]⟩

private lemma exists_pow_exponent_field_tower {F₀ M : Type*} [Field F₀] [Field M] [Algebra F₀ M]
    (S : Finset M) : ∀ (E : IntermediateField F₀ M),
      IntermediateField.adjoin E (S : Set M) = ⊤ →
      ∃ d : ℕ, 0 < d ∧ ∀ (a : E) (x : M) {n : ℕ}, 1 ≤ n → x ^ n = (a : M) →
        ∃ y : E, y ^ n = a ^ d := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro E hE; refine ⟨1, Nat.one_pos, fun a x {n} _ hxn ↦ ?_⟩
    have hxE : x ∈ IntermediateField.adjoin E (∅ : Set M) := by rw [← Finset.coe_empty, hE]; trivial
    rw [IntermediateField.adjoin_empty] at hxE
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hxE
    exact ⟨c, Subtype.ext (by simpa [← hc] using hxn)⟩
  | insert u S' _ ih =>
    intro E hE
    let E' : IntermediateField F₀ M := IntermediateField.adjoin F₀ (insert u (E : Set M))
    have hEE' : E ≤ E' :=
      fun z hz ↦ IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem u hz)
    let _ : Algebra E E' := (Subalgebra.inclusion hEE').toAlgebra
    have _ : IsScalarTower E E' M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hE'top : IntermediateField.adjoin E' (S' : Set M) = ⊤ := by
      rw [eq_top_iff]; intro z _
      have hz : z ∈ IntermediateField.adjoin E (insert u (S' : Set M)) := by
        rw [← Finset.coe_insert, hE]; trivial
      have hle : (IntermediateField.adjoin E (insert u (S' : Set M))).toSubfield ≤
          (IntermediateField.adjoin E' (S' : Set M)).toSubfield := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro w (⟨e, he⟩ | hw)
        · rw [← he]; exact (IntermediateField.adjoin E' (S' : Set M)).algebraMap_mem ⟨e.1, hEE' e.2⟩
        · rcases hw with hwu | hw'
          · rw [Set.mem_singleton_iff.mp (show w ∈ ({u} : Set M) from hwu)]
            exact (IntermediateField.adjoin E' (S' : Set M)).algebraMap_mem
              ⟨u, IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩
          · exact IntermediateField.subset_adjoin _ _ hw'
      exact hle hz
    obtain ⟨d', hd'0, ihE'⟩ := ih E' hE'top
    have hEt_eq : ∀ z ∈ E', z ∈ (E⟮u⟯ : IntermediateField E M) := by
      have hle : E'.toSubfield ≤ (E⟮u⟯ : IntermediateField E M).toSubfield := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro w (⟨c, hc⟩ | hw)
        · rw [← hc]; exact (E⟮u⟯ : IntermediateField E M).algebraMap_mem (algebraMap F₀ E c)
        · rcases hw with hwu | hw'
          · rw [Set.mem_singleton_iff.mp (show w ∈ ({u} : Set M) from hwu)]
            exact IntermediateField.subset_adjoin E {u} rfl
          · exact (E⟮u⟯ : IntermediateField E M).algebraMap_mem ⟨w, hw'⟩
      exact fun z hz ↦ hle hz
    by_cases halg : IsAlgebraic E u
    · have _ : FiniteDimensional E (E⟮u⟯ : IntermediateField E M) :=
        IntermediateField.adjoin.finiteDimensional halg.isIntegral
      have _ : FiniteDimensional E E' := Module.Finite.of_injective
        ({ toFun := fun z : E' ↦ (⟨z.1, hEt_eq z.1 z.2⟩ : (E⟮u⟯ : IntermediateField E M))
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : E' →ₗ[E] _)
        fun _ _ h ↦ Subtype.ext (congrArg (fun z : (E⟮u⟯ : IntermediateField E M) ↦ z.1) h)
      have _ : Module.Free E E' := Module.Free.of_divisionRing E E'
      refine ⟨d' * Module.finrank E E', mul_pos hd'0 Module.finrank_pos, fun a x {n} hn hxn ↦ ?_⟩
      obtain ⟨y, hy⟩ := ihE' (algebraMap E E' a) x hn hxn
      refine ⟨Algebra.norm E y, ?_⟩
      rw [← map_pow, hy, ← map_pow, Algebra.norm_algebraMap, ← pow_mul]
    · refine ⟨d', hd'0, fun a x {n} hn hxn ↦ ?_⟩
      obtain ⟨y, hy⟩ := ihE' (algebraMap E E' a) x hn hxn
      have hyn : (y : M) ^ n = algebraMap E M (a ^ d') := by
        simpa [show ((algebraMap E E' a : E') : M) = a from rfl] using congrArg Subtype.val hy
      obtain ⟨z, hz⟩ := mem_base_of_pow_eq_transcendental (E := E) (M := M) halg
        (hEt_eq y.1 y.2) hn hyn
      exact ⟨z, (algebraMap E M).injective (by rw [map_pow, ← hz, hyn])⟩

/-- **Function-field norm kernel bound (arbitrary dimension).** If `ψ : P ⟶ A.toScheme` is any
dominant morphism from a proper integral scheme over algebraically closed `K` carrying a `K`-point
`p₀`, there exists `d > 0` killing every torsion line bundle `L ∈ Pic(A)` with `ψ^* L = 1`. -/
theorem pow_eq_one_of_pullback_eq_one_of_dominant {K : Type u} [Field K] [IsAlgClosed K]
    (A : AbelianVariety K) {P : Scheme.{u}} [P.Over (Spec (.of K))] [IsIntegral P]
    [IsProper (P ↘ Spec (.of K))] (p₀ : Spec (.of K) ⟶ P)
    (hp₀ : p₀ ≫ (P ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) (ψ : P ⟶ A.toScheme)
    [ψ.IsOver (Spec (.of K))] [IsDominant ψ] :
    ∃ d : ℕ, 0 < d ∧ ∀ (L : LineBundleClass A.toScheme) {n : ℕ}, 1 ≤ n → L ^ n = 1 →
      LineBundleClass.pullback ψ L = 1 → L ^ d = 1 := by
  have _ : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have _ : LocallyOfFiniteType (A.toScheme ↘ Spec (.of K)) := inferInstance
  have _ : LocallyOfFiniteType (P ↘ Spec (.of K)) := inferInstance
  have _ : IsIntegral A.toScheme := A.isIntegral
  have _ : AlgebraicGeometry.IsNoetherian A.toScheme :=
    have : CompactSpace A.toScheme := compactSpace_of_universallyClosed A.toOver.hom; ⟨⟩
  have _ : IsRegular A.toScheme := ⟨isRegularLocalRing_stalk_of_smooth A.toOver.hom⟩
  let F₀ := ψ.functionFieldMap.hom.fieldRange
  obtain ⟨S, hS⟩ := (essFiniteType_functionField K (X := P)).cond
  have hStop : IntermediateField.adjoin (⊥ : IntermediateField F₀ P.functionField)
      (S : Set P.functionField) = ⊤ := by
    rw [eq_top_iff]; intro z _
    let L₀ := (IntermediateField.adjoin (⊥ : IntermediateField F₀ P.functionField)
      (S : Set P.functionField)).toSubfield
    have hle : ∀ y ∈ Algebra.adjoin K (S : Set P.functionField), y ∈ L₀ := fun y hy ↦
      Algebra.adjoin_induction (fun _ hx ↦ IntermediateField.subset_adjoin _ _ hx)
        (fun c ↦ by
          rw [← ψ.functionFieldMap_algebraMap K c]
          exact (IntermediateField.adjoin (⊥ : IntermediateField F₀ P.functionField)
            (S : Set P.functionField)).algebraMap_mem ⟨_, ⟨⟨_, ⟨_, rfl⟩⟩, rfl⟩⟩)
        (fun _ _ _ _ h₁ h₂ ↦ L₀.add_mem h₁ h₂) (fun _ _ _ _ h₁ h₂ ↦ L₀.mul_mem h₁ h₂) hy
    have _ := hS
    obtain ⟨⟨r, u⟩, hu⟩ := IsLocalization.surj ((IsUnit.submonoid P.functionField).comap
      (algebraMap (Algebra.adjoin K (S : Set P.functionField)) P.functionField)) z
    have hu0 : (u.1 : P.functionField) ≠ 0 := (u.2 : IsUnit (u.1 : P.functionField)).ne_zero
    rw [show z = (r : P.functionField) / (u.1 : P.functionField) from eq_div_of_mul_eq hu0 hu]
    exact L₀.div_mem (hle r.1 r.2) (hle u.1.1 u.1.2)
  obtain ⟨d, hd_pos, hpow_exp⟩ := exists_pow_exponent_field_tower (F₀ := F₀) S ⊥ hStop
  refine ⟨d, hd_pos, fun L n hn hLn hψL ↦ ?_⟩; have hn0 : n ≠ 0 := by omega
  obtain ⟨D, hDL⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective L; subst hDL
  obtain ⟨f, hf⟩ := Scheme.CartierDivisor.divisorClass_eq_zero_iff.mp (by
    apply (Scheme.CartierDivisor.classGroupAddEquivLineBundleClass A.toScheme).injective
    rw [map_nsmul, map_nsmul, Scheme.CartierDivisor.classGroupAddEquivLineBundleClass_divisorClass,
      ← ofMul_pow, hLn]; simp : Scheme.CartierDivisor.divisorClass (n • D) = 0)
  obtain ⟨g, hg⟩ := Scheme.CartierDivisor.divisorClass_eq_zero_iff.mp (by
    apply (Scheme.CartierDivisor.classGroupAddEquivLineBundleClass P).injective
    rw [map_zero, Scheme.CartierDivisor.classGroupAddEquivLineBundleClass_divisorClass,
      ← Scheme.CartierDivisor.toLineBundleClass_pullback ψ D, hψL, ofMul_one] :
    Scheme.CartierDivisor.divisorClass (Scheme.CartierDivisor.pullback ψ D) = 0)
  have hprin_pow {Y : Scheme.{u}} [IsIntegral Y] (x : Y.functionFieldˣ) (k : ℕ) :
      Scheme.principalCartierDivisor Y (x ^ k) = k • Scheme.principalCartierDivisor Y x := by
    simpa [← ofMul_pow] using map_nsmul
      (Scheme.principalCartierDivisorAddHom Y) k (Additive.ofMul x)
  obtain ⟨u, hu⟩ := (Scheme.principalCartierDivisor_eq_zero_iff _).mp (by
    rw [Scheme.principalCartierDivisor_mul, Scheme.principalCartierDivisor_inv, hprin_pow g n,
      ← Scheme.CartierDivisor.pullback_principalCartierDivisor, hf, map_nsmul, ← hg,
      add_neg_cancel] : Scheme.principalCartierDivisor P
      (Units.map ψ.functionFieldMap.hom.toMonoidHom f * (g ^ n)⁻¹) = 0)
  let eKΓ : K ≃+* Γ(P, ⊤) := (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.trans
    (RingEquiv.ofBijective _ (TauCeti.AlgebraicGeometry.appTop_bijective_of_section hp₀))
  obtain ⟨c₀, hc₀⟩ := eKΓ.surjective u; obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c₀ hn
  have hr_ne : r ≠ 0 := fun hr0 ↦ u.ne_zero (by subst hr0; rw [zero_pow hn0, map_zero] at hc₀
                                                exact hc₀.symm)
  let w : Γ(P, ⊤)ˣ := Units.map eKΓ.toMonoidHom (Units.mk0 r hr_ne)
  let g' : P.functionFieldˣ := Scheme.regularUnitToFunctionField P ⊤ w * g
  have hfn_eq : Units.map ψ.functionFieldMap.hom.toMonoidHom f = g' ^ n := Units.ext <| by
    have hu_eq : (Scheme.regularUnitToFunctionField P ⊤ u : P.functionField) =
        ψ.functionFieldMap.hom f / (g : P.functionField) ^ n := by rw [hu]; simp [div_eq_mul_inv]
    have hw_pow : w ^ n = u := Units.ext (by change (eKΓ r) ^ n = u; rw [← map_pow, hc₀])
    have hw' : ((Scheme.regularUnitToFunctionField P ⊤ w : P.functionFieldˣ) : P.functionField) ^ n
        = (Scheme.regularUnitToFunctionField P ⊤ u : P.functionField) := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, hw_pow]
    simpa [g', mul_pow] using (by rw [hw', hu_eq, div_mul_cancel₀ _ (pow_ne_zero n g.ne_zero)] :
      (ψ.functionFieldMap.hom f : P.functionField) =
        (Scheme.regularUnitToFunctionField P ⊤ w : P.functionField) ^ n * (g : P.functionField) ^ n)
  let eF : A.toScheme.functionField ≃+* F₀ := ψ.functionFieldMap.hom.rangeRestrictFieldEquiv
  let a₀ : (⊥ : IntermediateField F₀ P.functionField) :=
    algebraMap F₀ _ (eF (f : A.toScheme.functionField))
  obtain ⟨y₀, hy₀⟩ := hpow_exp a₀ (g' : P.functionField) hn (congrArg Units.val hfn_eq).symm
  obtain ⟨yF, hyF⟩ := IntermediateField.mem_bot.mp y₀.2
  have hyF_eq : yF ^ n = (eF (f : A.toScheme.functionField)) ^ d :=
    (algebraMap F₀ P.functionField).injective <| by
      have h1 := congrArg Subtype.val hy₀; simpa [a₀, ← hyF] using h1
  have hyF_ne : yF ≠ 0 := fun h0 ↦ pow_ne_zero d ((map_ne_zero_iff eF eF.injective).mpr f.ne_zero)
    (by rwa [h0, zero_pow hn0, eq_comm] at hyF_eq)
  let N : A.toScheme.functionFieldˣ := Units.mk0 (eF.symm yF)
    ((map_ne_zero_iff eF.symm eF.symm.injective).mpr hyF_ne)
  have hfd_eq : f ^ d = N ^ n := Units.ext <| eF.injective <| by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, map_pow,
      eF.apply_symm_apply, hyF_eq]
  have hweil_d : Scheme.CartierDivisor.toWeilDivisorHom (d • D) =
      Scheme.CartierDivisor.toWeilDivisorHom (Scheme.principalCartierDivisor A.toScheme N) := by
    have hweq : n • Scheme.CartierDivisor.toWeilDivisorHom (d • D) = n •
        Scheme.CartierDivisor.toWeilDivisorHom (Scheme.principalCartierDivisor A.toScheme N) := by
      rw [← map_nsmul, ← map_nsmul, ← mul_nsmul, mul_comm d n, mul_nsmul, ← hf, ← hprin_pow f d,
        hfd_eq, hprin_pow N n]
    exact Finsupp.ext fun z ↦ Int.eq_of_mul_eq_mul_left (Int.natCast_ne_zero.mpr hn0)
      (by simpa [Finsupp.smul_apply, nsmul_eq_mul] using congrArg (· z) hweq)
  have hL_d := congrArg (Scheme.CartierDivisor.classGroupAddEquivLineBundleClass A.toScheme)
    (by rw [Scheme.CartierDivisor.toWeilDivisorHom_injective hweil_d,
      Scheme.CartierDivisor.divisorClass_principalCartierDivisor] :
      Scheme.CartierDivisor.divisorClass (d • D) = 0)
  rw [map_nsmul, map_nsmul, map_zero,
    Scheme.CartierDivisor.classGroupAddEquivLineBundleClass_divisorClass, ← ofMul_pow] at hL_d
  exact Additive.ofMul.injective (by simpa using hL_d)

/-- Any geometrically integral morphism of schemes is geometrically connected. -/
theorem geometricallyConnected_of_geometricallyIntegral {X Y : Scheme.{u}} (f : X ⟶ Y)
    [GeometricallyIntegral f] : GeometricallyConnected f :=
  ⟨fun _ _ y _ fst snd h ↦
    have : IsIntegral _ := GeometricallyIntegral.geometrically_isIntegral (f := f) y fst snd h
    inferInstance⟩

/-- `ℤ_[ℓ]`-linear restriction `T_ℓ(PrimitiveLineBundle A) →ₗ[ℤ_[ℓ]] T_ℓ(Pic⁰(C))`. -/
@[expose] def primitivePicTateToCurveTate {K : Type u} [Field K]
    (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] (C : Scheme.{u}) [C.Over (Spec (.of K))]
    [IsProper (C ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
    [GeometricallyIntegral (C ↘ Spec (.of K))] (φ : C ⟶ A.toScheme) :
    TateModule ℓ (PrimitiveLineBundle A) →ₗ[ℤ_[ℓ]]
      TateModule ℓ (LineBundleClass.picZeroOfHom (C ↘ Spec (.of K))) :=
  have _ := geometricallyConnected_of_geometricallyIntegral (C ↘ Spec (.of K))
  (picTateModuleEquivPicZeroTateModule (L := K) C ℓ).toLinearMap.comp
    (TateModule.mapLinearMap ((LineBundleClass.pullbackHom φ).toAdditive.comp
      (primitiveLineBundleSubgroup A).subtype.toAdditive))


/-- Evaluation formula for `primitivePicTateToCurveTate`. -/
theorem primitivePicTateToCurveTate_apply {K : Type u} [Field K]
    (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] (C : Scheme.{u}) [C.Over (Spec (.of K))]
    [IsProper (C ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
    [GeometricallyIntegral (C ↘ Spec (.of K))] (φ : C ⟶ A.toScheme)
    (t : TateModule ℓ (PrimitiveLineBundle A)) :
    have _ := geometricallyConnected_of_geometricallyIntegral (C ↘ Spec (.of K))
    primitivePicTateToCurveTate A ℓ C φ t =
      picTateModuleEquivPicZeroTateModule (L := K) C ℓ
        (TateModule.mapLinearMap ((LineBundleClass.pullbackHom φ).toAdditive.comp
          (primitiveLineBundleSubgroup A).subtype.toAdditive) t) := rfl


private lemma giVariety_of_curve {K : Type u} [Field K] (C : Scheme.{u}) [C.Over (Spec (.of K))]
    [IsProper (C ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
    [GeometricallyIntegral (C ↘ Spec (.of K))] : C.IsGeometricallyIntegralVarietyOver K :=
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of K))
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of K))
  have : C.IsVarietyOver K := ⟨inferInstance⟩; ⟨⟩

/-- The iterated group-law sum morphism from proper `K`-schemes is proper. -/
theorem iterSumOver_isProper {K : Type u} [Field K] (A : AbelianVariety K) {r : ℕ}
    (C : Fin r → Scheme.{u}) [∀ i, (C i).Over (Spec (.of K))]
    (hp : ∀ i, IsProper (C i ↘ Spec (.of K))) (f : ∀ i, C i ⟶ A.toScheme)
    (hf : ∀ i, (f i).IsOver (Spec (.of K))) : IsProper (iterSumOver A f hf) := by
  have _ := isProper_iterProd K C hp; have _ : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have _ : IsProper (iterSumOver A f hf ≫ (A.toScheme ↘ Spec (.of K))) := by
    rw [(iterSumOver_isOver A f hf).comp_over]; infer_instance
  exact IsProper.of_comp _ (A.toScheme ↘ Spec (.of K))

private lemma range_iterSumOver_tail_subset {K : Type u} [Field K] {A : AbelianVariety K} {m : ℕ}
    (Z : Fin (m + 1) → Scheme.{u}) [∀ i, (Z i).Over (Spec (.of K))] (f : ∀ i, Z i ⟶ A.toScheme)
    (hf : ∀ i, (f i).IsOver (Spec (.of K))) (c₀ : Spec (.of K) ⟶ Z 0)
    (hc₀_over : c₀ ≫ (Z 0 ↘ Spec (.of K)) = 𝟙 _) (hc₀_f : c₀ ≫ f 0 = A.zeroSection) :
    Set.range (iterSumOver A (fun i : Fin m ↦ f i.succ) (fun i ↦ hf i.succ)) ⊆
      Set.range (iterSumOver A f hf) := by
  let P := iterProd K m (fun i : Fin m ↦ Z i.succ); let q₀ : P ⟶ Z 0 := (P ↘ Spec (.of K)) ≫ c₀
  have hq₀ : q₀.IsOver (Spec (.of K)) := ⟨by rw [Category.assoc, hc₀_over, Category.comp_id]⟩
  have h1o : Scheme.Hom.IsOver (𝟙 P) (Spec (.of K)) := ⟨Category.id_comp _⟩
  let jO := iterProdSuccLift K Z q₀ (𝟙 P) hq₀ h1o
  let j : P ⟶ iterProd K (m + 1) Z := jO.left
  have hj : j.IsOver (Spec (.of K)) := ⟨jO.w⟩
  have hcomp : j ≫ iterSumOver A f hf =
      iterSumOver A (fun i : Fin m ↦ f i.succ) (fun i ↦ hf i.succ) := by
    have hO : Over.homMk (U := Over.mk (P ↘ Spec (.of K)))
        (V := Over.mk (iterProd K (m + 1) Z ↘ Spec (.of K))) j hj.comp_over ≫
        iterSumOverHom A (m + 1) f hf =
        toOverHom A (j ≫ iterProdProj K (m + 1) Z 0 ≫ f 0)
          (isOver_comp hj (isOver_comp (instIsOverIterProdProj Z 0) (hf 0))) *
        (Over.homMk (U := Over.mk (P ↘ Spec (.of K)))
          (V := Over.mk (iterProd K m (fun i ↦ Z i.succ) ↘ Spec (.of K)))
          (j ≫ iterProdTailProj K Z)
          (isOver_comp hj (iterProdTailProj_isOver K Z)).comp_over ≫
          iterSumOverHom A m (fun i ↦ f i.succ) (fun i ↦ hf i.succ)) := by
      dsimp only [iterSumOverHom]; rw [MonObj.comp_mul]; rfl
    have h1 : toOverHom A (j ≫ iterProdProj K (m + 1) Z 0 ≫ f 0)
        (isOver_comp hj (isOver_comp (instIsOverIterProdProj Z 0) (hf 0))) = 1 :=
      Over.OverMorphism.ext <| by
        change (j ≫ iterProdProj K (m + 1) Z 0) ≫ f 0 = _
        rw [show j ≫ iterProdProj K (m + 1) Z 0 = q₀ from pullback.lift_fst _ _ _,
          show q₀ ≫ f 0 = (P ↘ Spec (.of K)) ≫ A.zeroSection by rw [Category.assoc, hc₀_f],
          one_toOver_left]
    rw [h1, one_mul] at hO
    have hO' := congrArg Over.Hom.left hO
    change j ≫ iterSumOver A f hf =
      (j ≫ iterProdTailProj K Z) ≫ iterSumOver A (fun i ↦ f i.succ) (fun i ↦ hf i.succ) at hO'
    exact hO'.trans (by rw [show j ≫ iterProdTailProj K Z = 𝟙 P from pullback.lift_snd _ _ _,
      Category.id_comp])
  rintro y ⟨p, rfl⟩; exact ⟨j p, by rw [← Scheme.Hom.comp_apply, hcomp]⟩

private def rangeClosed {K : Type u} [Field K] (A : AbelianVariety K) {P : Scheme.{u}}
    (Φ : P ⟶ A.toScheme) [IsProper Φ] : Closeds A.toScheme :=
  ⟨Set.range Φ, Φ.isClosedMap.isClosed_range⟩

private lemma isIntegral_rangeClosed {K : Type u} [Field K] (A : AbelianVariety K) {P : Scheme.{u}}
    [IsIntegral P] (Φ : P ⟶ A.toScheme) [IsProper Φ] :
    IsIntegral (Scheme.IdealSheafData.vanishingIdeal (rangeClosed A Φ)).subscheme :=
  Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal <| by
    have huniv : IsIrreducible (Set.univ : Set P) :=
      ⟨Set.univ_nonempty, PreirreducibleSpace.isPreirreducible_univ⟩
    simpa [rangeClosed, Set.image_univ] using huniv.image Φ Φ.continuous.continuousOn

private def rangeDim {K : Type u} [Field K] (A : AbelianVariety K) {P : Scheme.{u}} [IsIntegral P]
    (Φ : P ⟶ A.toScheme) [IsProper Φ] : ℕ :=
  have _ := isIntegral_rangeClosed A Φ
  (Scheme.IdealSheafData.vanishingIdeal (rangeClosed A Φ)).subscheme.varietyDim K

private lemma rangeDim_lt_abelian {K : Type u} [Field K] (A : AbelianVariety K) {P : Scheme.{u}}
    [IsIntegral P] (Φ : P ⟶ A.toScheme) [IsProper Φ] (hns : ¬ Function.Surjective Φ) :
    rangeDim A Φ < A.toScheme.varietyDim K := by
  have _ : IsIntegral A.toScheme := A.isIntegral
  have _ : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have _ : LocallyOfFiniteType (A.toScheme ↘ Spec (.of K)) := inferInstance
  have _ := isIntegral_rangeClosed A Φ
  let I := Scheme.IdealSheafData.vanishingIdeal (rangeClosed A Φ)
  let _ : I.subscheme.Over (Spec (.of K)) := ⟨I.subschemeι ≫ (A.toScheme ↘ Spec (.of K))⟩
  have _ : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  refine Scheme.varietyDim_lt_of_isClosedImmersion K I.subschemeι fun hsu ↦ hns ?_
  rw [I.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal] at hsu
  exact Set.range_eq_univ.mp hsu

private lemma rangeDim_lt_of_not_subset {K : Type u} [Field K] (A : AbelianVariety K)
    {P Q : Scheme.{u}} [IsIntegral P] [IsIntegral Q] (Φ : P ⟶ A.toScheme) (Ψ : Q ⟶ A.toScheme)
    [IsProper Φ] [IsProper Ψ] (hsub : Set.range Φ ⊆ Set.range Ψ)
    (hnotsub : ¬ Set.range Ψ ⊆ Set.range Φ) : rangeDim A Φ < rangeDim A Ψ := by
  have _ : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have _ : LocallyOfFiniteType (A.toScheme ↘ Spec (.of K)) := inferInstance
  let I := Scheme.IdealSheafData.vanishingIdeal (rangeClosed A Φ)
  let J := Scheme.IdealSheafData.vanishingIdeal (rangeClosed A Ψ)
  have _ := isIntegral_rangeClosed A Φ; have _ := isIntegral_rangeClosed A Ψ
  let _ : I.subscheme.Over (Spec (.of K)) := ⟨I.subschemeι ≫ (A.toScheme ↘ Spec (.of K))⟩
  let _ : J.subscheme.Over (Spec (.of K)) := ⟨J.subschemeι ≫ (A.toScheme ↘ Spec (.of K))⟩
  have _ : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have _ : J.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have _ : LocallyOfFiniteType (J.subscheme ↘ Spec (.of K)) := by
    change LocallyOfFiniteType (J.subschemeι ≫ (A.toScheme ↘ Spec (.of K))); infer_instance
  let j_IJ := IsClosedImmersion.lift J.subschemeι I.subschemeι (J.ker_subschemeι.trans_le
    (Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset _ (by
      rw [I.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]; exact hsub)))
  have hfac : j_IJ ≫ J.subschemeι = I.subschemeι := IsClosedImmersion.lift_fac _ _ _
  have _ : IsClosedImmersion j_IJ := have : IsClosedImmersion (j_IJ ≫ J.subschemeι) :=
    hfac ▸ inferInstance; IsClosedImmersion.of_comp_isClosedImmersion j_IJ J.subschemeι
  have _ : j_IJ.IsOver (Spec (.of K)) := ⟨by
    change j_IJ ≫ J.subschemeι ≫ (A.toScheme ↘ Spec (.of K)) = _; rw [← Category.assoc, hfac]; rfl⟩
  refine Scheme.varietyDim_lt_of_isClosedImmersion K j_IJ fun hsurj ↦ hnotsub ?_
  rintro y ⟨q, rfl⟩; obtain ⟨z, hz⟩ : Ψ q ∈ Set.range J.subschemeι := by
    rw [J.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]; exact ⟨q, rfl⟩
  obtain ⟨w, hw⟩ : z ∈ Set.range j_IJ := hsurj.symm ▸ Set.mem_univ z
  have hwI : I.subschemeι w ∈ Set.range Φ := by
    have : I.subschemeι w ∈ Set.range I.subschemeι := ⟨w, rfl⟩
    rwa [I.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal] at this
  rwa [← hz, ← hw, ← Scheme.Hom.comp_apply, hfac]

/-- **Finite-exponent kernel theorem for generating curve covers.** If a finite family of pointed
smooth proper geometrically integral curves `fᵢ : Cᵢ ⟶ A` over algebraically closed `K` has
surjective sum `iterSumOver A f hf`, some `d > 0` kills every torsion primitive bundle on `A`
that vanishes on every `Cᵢ`. -/
theorem exists_pow_eq_one_of_surjective_iterSumOver {K : Type u} [Field K] [IsAlgClosed K]
    (A : AbelianVariety K) {r : ℕ} (C : Fin r → Scheme.{u}) [∀ i, (C i).Over (Spec (.of K))]
    (hp : ∀ i, IsProper (C i ↘ Spec (.of K)))
    (hsm1 : ∀ i, SmoothOfRelativeDimension 1 (C i ↘ Spec (.of K)))
    (hgi : ∀ i, GeometricallyIntegral (C i ↘ Spec (.of K))) (f : ∀ i, C i ⟶ A.toScheme)
    (hf : ∀ i, (f i).IsOver (Spec (.of K))) (c₀ : ∀ i, Spec (.of K) ⟶ C i)
    (hc₀_over : ∀ i, c₀ i ≫ (C i ↘ Spec (.of K)) = 𝟙 _)
    (hsurj : Function.Surjective (iterSumOver A f hf)) :
    ∃ d : ℕ, 0 < d ∧ ∀ (L : LineBundleClass A.toScheme), IsPrimitiveLineBundle A L →
      ∀ {n : ℕ}, 1 ≤ n → L ^ n = 1 → (∀ i, LineBundleClass.pullback (f i) L = 1) → L ^ d = 1 := by
  have _ := (isGI_iterProd K C fun i ↦
    have _ := hp i; have _ := hsm1 i; have _ := hgi i; giVariety_of_curve (C i)).toIsIntegral
  have _ := isProper_iterProd K C hp; have _ : IsDominant (iterSumOver A f hf) := ⟨hsurj.denseRange⟩
  have _ : (iterSumOver A f hf).IsOver (Spec (.of K)) := ⟨(iterSumOverHom A r f hf).w⟩
  have hco : ∀ i : Fin r, (c₀ i).IsOver (Spec (.of K)) :=
    fun i ↦ ⟨(hc₀_over i).trans (specSelf_eq_id K).symm⟩
  obtain ⟨d, hd_pos, hker⟩ := pow_eq_one_of_pullback_eq_one_of_dominant A (iterProdLift K C c₀ hco)
    ((iterProdLiftAux K r C c₀ hco).w.trans (specSelf_eq_id K)) (iterSumOver A f hf)
  refine ⟨d, hd_pos, fun L hL n hn hLn hfL ↦ hker L hn hLn ?_⟩
  rw [pullback_iterSumOver_of_isPrimitive f hf hL]
  exact Finset.prod_eq_one fun i _ ↦ by
    rw [← LineBundleClass.pullback_comp, hfL i, LineBundleClass.pullback_one]

/-- The `ℓ`-adic Tate module `T_ℓ(G)` of any abelian group `G` is torsion-free over `ℕ+`. -/
theorem tateModule_eq_zero_of_nsmul_eq_zero {ℓ : ℕ} [hp : Fact ℓ.Prime] {G : Type*}
    [AddCommGroup G] : ∀ (d : ℕ), 0 < d → ∀ (x : TateModule ℓ G), d • x = 0 → x = 0 := by
  intro d hd; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro x hdx; by_cases hdvd : ℓ ∣ d
    · obtain ⟨k, rfl⟩ := hdvd; have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
      exact ih k (lt_mul_of_one_lt_left hk0 hp.out.one_lt) hk0 x
        (TateModule.eq_zero_of_pow_nsmul_eq_zero
          (by rwa [pow_one, ← mul_nsmul, mul_comm k ℓ] : (ℓ ^ 1) • (k • x) = 0))
    · refine TateModule.ext fun n ↦ Subtype.ext ?_
      have hcop := ((hp.out.coprime_iff_not_dvd.mpr hdvd).symm).pow_right n
      have hbez : (d : ℤ) * Nat.gcdA d (ℓ ^ n) + (ℓ ^ n : ℕ) * Nat.gcdB d (ℓ ^ n) = 1 := by
        simpa [hcop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab d (ℓ ^ n)).symm
      have hd_z : (d : ℤ) • (TateModule.proj n x : G) = 0 := by
        simpa [natCast_zsmul] using
          congrArg (fun z : TateModule ℓ G ↦ (TateModule.proj n z : G)) hdx
      have hl_z : ((ℓ ^ n : ℕ) : ℤ) • (TateModule.proj n x : G) = 0 := by
        rw [natCast_zsmul]; exact congrArg Subtype.val (AddSubgroup.torsionBy.nsmul _)
      calc (TateModule.proj n x : G)
          = ((d : ℤ) * Nat.gcdA d (ℓ ^ n) + (ℓ ^ n : ℕ) * Nat.gcdB d (ℓ ^ n)) •
              (TateModule.proj n x : G) := by rw [hbez, one_zsmul]
        _ = Nat.gcdA d (ℓ ^ n) • ((d : ℤ) • (TateModule.proj n x : G)) +
              Nat.gcdB d (ℓ ^ n) • (((ℓ ^ n : ℕ) : ℤ) • (TateModule.proj n x : G)) := by
                rw [add_zsmul, mul_comm (d : ℤ), mul_comm ((ℓ ^ n : ℕ) : ℤ), mul_zsmul, mul_zsmul]
        _ = (TateModule.proj n (0 : TateModule ℓ G) : G) := by
            rw [hd_z, hl_z, smul_zero, smul_zero, add_zero, map_zero, AddSubgroup.coe_zero]


/-- **Existence of finite smooth generating curve covers (`dim A ≥ 1`).** For every abelian variety
`A / K` (`dim A ≥ 1`, `K` algebraically closed), there exists a finite family of pointed smooth
proper geometrically integral curves `(Cᵢ, fᵢ, c₀ᵢ)` whose sum `iterSumOver A f hf` is
surjective. -/
theorem exists_generating_smooth_curve_family {K : Type u} [Field K] [IsAlgClosed K]
    (A : AbelianVariety K) (hg : 1 ≤ A.toScheme.varietyDim K) :
    ∃ (r : ℕ) (C : Fin r → Scheme.{u}) (_ : ∀ i, (C i).Over (Spec (.of K)))
      (_ : ∀ i, IsProper (C i ↘ Spec (.of K)))
      (_ : ∀ i, SmoothOfRelativeDimension 1 (C i ↘ Spec (.of K)))
      (_ : ∀ i, GeometricallyIntegral (C i ↘ Spec (.of K))) (f : ∀ i, C i ⟶ A.toScheme)
      (hf : ∀ i, (f i).IsOver (Spec (.of K))) (c₀ : ∀ i, Spec (.of K) ⟶ C i),
      (∀ i, c₀ i ≫ (C i ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) ∧
      (∀ i, c₀ i ≫ f i = A.zeroSection) ∧ Function.Surjective (iterSumOver A f hf) := by
  have _ : IsIntegral A.toScheme := A.isIntegral
  have _ : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have _ : LocallyOfFiniteType (A.toScheme ↘ Spec (.of K)) := inferInstance
  rcases eq_or_lt_of_le hg with hg1 | hg2
  · have _ : Smooth (A.toScheme ↘ Spec (.of K)) := A.smooth
    have hsm1 : SmoothOfRelativeDimension 1 (A.toScheme ↘ Spec (.of K)) :=
      TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq
        (A.toScheme ↘ Spec (.of K)) (n := 1)
        (by rw [A.toScheme.topologicalKrullDim_eq_varietyDim K, ← hg1])
    let f : ∀ i : Fin 1, (fun _ : Fin 1 ↦ A.toScheme) i ⟶ A.toScheme := fun _ ↦ 𝟙 A.toScheme
    have hf : ∀ i : Fin 1, (f i).IsOver (Spec (.of K)) := fun _ ↦ inferInstance
    refine ⟨1, fun _ ↦ A.toScheme, fun _ ↦ inferInstance, fun _ ↦ A.isProper, fun _ ↦ hsm1,
      fun _ ↦ A.geometricallyIntegral, f, hf, fun _ ↦ A.zeroSection,
      fun _ ↦ A.zeroSection_comp_toOver_hom, fun _ ↦ Category.comp_id _, ?_⟩
    have _ := isProper_iterProd K (fun _ : Fin 1 ↦ A.toScheme) (fun _ ↦ A.isProper)
    have _ := iterSumOver_isProper A (fun _ : Fin 1 ↦ A.toScheme) (fun _ ↦ A.isProper) f hf
    have _ : LocallyOfFiniteType (iterSumOver A f hf ≫ (A.toScheme ↘ Spec (.of K))) := by
      rw [(iterSumOver_isOver A f hf).comp_over]; infer_instance
    rw [Scheme.Hom.surjective_iff_forall_rationalPoint (iterSumOver A f hf)
      (A.toScheme ↘ Spec (.of K))]
    intro p hp
    have hpo : ∀ _ : Fin 1, p.IsOver (Spec (.of K)) := fun _ ↦ ⟨hp.trans (specSelf_eq_id K).symm⟩
    refine ⟨iterProdLift K (fun _ ↦ A.toScheme) (fun _ ↦ p) hpo, ?_⟩
    have hcomp := congrArg Over.Hom.left (iterSumOver_comp_point_over (A := A) f hf (fun _ ↦ p) hpo)
    change iterProdLift K (fun _ ↦ A.toScheme) (fun _ ↦ p) hpo ≫ iterSumOver A f hf = _ at hcomp
    rw [Fin.prod_univ_one] at hcomp; dsimp only [toOverHom] at hcomp; simpa [f] using hcomp
  · obtain ⟨X, _, φ, W, x₀, _, _, _, _, _, hφ_over, h0_W, _, hx₀_φ, hx₀_over, hx₀_reg, hdim_X⟩ :=
      exists_normal_projective_model_centered A
    have _ : AlgebraicGeometry.IsNoetherian X :=
      have : CompactSpace X := compactSpace_of_universallyClosed (X ↘ Spec (.of K)); ⟨⟩
    obtain ⟨N, i_X, _, _, hx₀_emb⟩ := exists_centered_projSpace_embedding x₀ hx₀_over
    have _ : LocallyOfFiniteType (X ↘ Spec (.of K)) := inferInstance
    have hdim_nat : A.toScheme.varietyDim K = Module.finrank K A.TangentSpace := by
      have h1 : (A.toScheme.varietyDim K : WithBot ℕ∞) = A.dim := by
        rw [← A.toScheme.topologicalKrullDim_eq_varietyDim K, A.dim_def]
      rw [← A.finrank_tangentSpace_eq_dim] at h1; exact_mod_cast h1
    obtain ⟨B, _, _, _, _, _, 𝒞, _, _, _, p, hp_over, hp_prop, hp_sm, _, σ, f, hf_over, _, _,
        U_X, hUX_ne, s_X, _, hσ_f, _, hsX_f, hfib⟩ :=
      exists_smooth_curve_pencil (show 2 ≤ Module.finrank K A.TangentSpace by omega)
        i_X x₀ hx₀_over hx₀_emb hx₀_reg hdim_X
    have _ := hφ_over; have _ := hf_over; have _ := hp_over
    let U_X' : X.Opens := U_X ⊓ (φ ⁻¹ᵁ W)
    have hUX'_ne : Nonempty U_X' := by
      obtain ⟨u, -, huU, huW⟩ := PreirreducibleSpace.isPreirreducible_univ
        (U_X : Set X) (φ ⁻¹ᵁ W : Set X) U_X.isOpen (φ ⁻¹ᵁ W).isOpen
        (by rw [Set.univ_inter]; exact ⟨_, (Classical.choice hUX_ne).2⟩)
        (by rw [Set.univ_inter]; refine ⟨x₀ (IsLocalRing.closedPoint K), ?_⟩
            change (x₀ ≫ φ) (IsLocalRing.closedPoint K) ∈ W
            rw [hx₀_φ, ← A.zeroPoint_def]; exact h0_W)
      exact ⟨⟨u, huU, huW⟩⟩
    let j_UX' : (U_X' : Scheme.{u}) ⟶ A.toScheme := U_X'.ι ≫ φ
    have _ : IsOpenImmersion j_UX' := by
      rw [show j_UX' = X.homOfLE (inf_le_right : U_X' ≤ φ ⁻¹ᵁ W) ≫ (φ ∣_ W) ≫ W.ι by
        dsimp only [j_UX']; rw [morphismRestrict_ι, Scheme.homOfLE_ι_assoc]]; infer_instance
    let U_A := j_UX'.opensRange
    have hUA_ne : Nonempty U_A := ⟨⟨j_UX' (Classical.choice hUX'_ne), ⟨_, rfl⟩⟩⟩
    let s_A : (U_A : Scheme.{u}) ⟶ 𝒞 :=
      (IsOpenImmersion.isoOfRangeEq j_UX' U_A.ι (by simp [U_A])).inv ≫
        X.homOfLE (inf_le_left : U_X' ≤ U_X) ≫ s_X
    have hsA_comp : s_A ≫ (f ≫ φ) = U_A.ι := by
      dsimp only [s_A]; rw [Category.assoc, Category.assoc, ← Category.assoc s_X, hsX_f,
        Scheme.homOfLE_ι_assoc]
      exact IsOpenImmersion.isoOfRangeEq_inv_fac j_UX' U_A.ι (by simp [U_A])
    have hstep : ∀ k ≤ A.toScheme.varietyDim K,
        ∃ (r : ℕ) (C : Fin r → Scheme.{u}) (_ : ∀ i, (C i).Over (Spec (.of K)))
          (hp : ∀ i, IsProper (C i ↘ Spec (.of K)))
          (hsm1 : ∀ i, SmoothOfRelativeDimension 1 (C i ↘ Spec (.of K)))
          (hgi : ∀ i, GeometricallyIntegral (C i ↘ Spec (.of K)))
          (fc : ∀ i, C i ⟶ A.toScheme) (hfc : ∀ i, (fc i).IsOver (Spec (.of K)))
          (c₀ : ∀ i, Spec (.of K) ⟶ C i), (∀ i, c₀ i ≫ (C i ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) ∧
          (∀ i, c₀ i ≫ fc i = A.zeroSection) ∧ (Function.Surjective (iterSumOver A fc hfc) ∨
            have _ := (isGI_iterProd K C fun i ↦
              have _ := hp i; have _ := hsm1 i; have _ := hgi i
              giVariety_of_curve (C i)).toIsIntegral
            have _ := iterSumOver_isProper A C hp fc hfc
            k ≤ rangeDim A (iterSumOver A fc hfc)) := by
      intro k hk; induction k with
      | zero => exact ⟨0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
          fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
          fun i ↦ i.elim0, Or.inr (Nat.zero_le _)⟩
      | succ m ih =>
        obtain ⟨r, C, hC_over, hC_prop, hC_sm1, hC_gi, fc, hfc_over, c₀, hc₀_over, hc₀_f,
          hsurj_m | hdim_m⟩ := ih (Nat.le_of_succ_le hk)
        · exact ⟨r, C, hC_over, hC_prop, hC_sm1, hC_gi, fc, hfc_over, c₀, hc₀_over, hc₀_f,
            Or.inl hsurj_m⟩
        · by_cases hsurj : Function.Surjective (iterSumOver A fc hfc_over)
          · exact ⟨r, C, hC_over, hC_prop, hC_sm1, hC_gi, fc, hfc_over, c₀, hc₀_over, hc₀_f,
              Or.inl hsurj⟩
          · let Φ := iterSumOver A fc hfc_over
            have _ := iterSumOver_isProper A C hC_prop fc hfc_over
            let V : A.toScheme.Opens :=
              U_A ⊓ ⟨(Set.range Φ)ᶜ, Φ.isClosedMap.isClosed_range.isOpen_compl⟩
            have hV_ne : Nonempty V := by
              obtain ⟨v, -, hvU, hvC⟩ := PreirreducibleSpace.isPreirreducible_univ
                (U_A : Set A.toScheme) (Set.range Φ)ᶜ U_A.isOpen
                Φ.isClosedMap.isClosed_range.isOpen_compl
                (by simpa using ⟨_, (Classical.choice hUA_ne).2⟩)
                (by simpa using Set.nonempty_compl.mpr (Set.range_eq_univ.not.mpr hsurj))
              exact ⟨⟨v, hvU, hvC⟩⟩
            obtain ⟨a, ha_over, ha_mem⟩ := IsLocallyClosed.exists_rationalPoint_mem
              V.isOpen.isLocallyClosed A.toOver.hom ⟨_, (Classical.choice hV_ne).2⟩
            let a_U : Spec (.of K) ⟶ U_A := IsOpenImmersion.lift U_A.ι a (by
              rintro _ ⟨z, rfl⟩; rw [Subsingleton.elim z (IsLocalRing.closedPoint K),
                Scheme.Opens.range_ι]; exact ha_mem.1)
            have haU_fac : a_U ≫ U_A.ι = a := IsOpenImmersion.lift_fac _ _ _
            let b : Spec (.of K) ⟶ B := a_U ≫ s_A ≫ p
            have hb : b ≫ (B ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
              dsimp only [b]; simp only [Category.assoc, HomIsOver.comp_over]
              have h𝒞A : (𝒞 ↘ Spec (.of K)) = f ≫ φ ≫ (A.toScheme ↘ Spec (.of K)) := by
                rw [HomIsOver.comp_over, HomIsOver.comp_over]
              rw [h𝒞A, ← Category.assoc f φ _, ← Category.assoc s_A, hsA_comp,
                ← Category.assoc a_U U_A.ι, haU_fac]; exact ha_over
            obtain ⟨C₀, hC₀_over, ι_b, c₀₀, hpb, hc₀₀_over, hc₀₀_ι, hC₀_curve, -, hC₀_gi⟩ :=
              hfib b hb
            have hC₀_prop : IsProper (C₀ ↘ Spec (.of K)) :=
              MorphismProperty.of_isPullback hpb hp_prop
            have hC₀_sm := MorphismProperty.of_isPullback hpb hp_sm
            have hC₀_sm1 :=
              TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq
                (C₀ ↘ Spec (.of K)) hC₀_curve.topologicalKrullDim_eq_one
            let f₀ : C₀ ⟶ A.toScheme := ι_b ≫ f ≫ φ
            have hf₀_over : f₀.IsOver (Spec (.of K)) := ⟨by
              dsimp only [f₀]; rw [Category.assoc, Category.assoc, HomIsOver.comp_over,
                HomIsOver.comp_over, ← HomIsOver.comp_over (f := p) (S := Spec (.of K)),
                ← Category.assoc ι_b p, hpb.w, Category.assoc, hb, Category.comp_id]⟩
            have hc₀₀_f : c₀₀ ≫ f₀ = A.zeroSection := by
              dsimp only [f₀]; simp only [← Category.assoc, hc₀₀_ι]
              rw [Category.assoc b σ f, hσ_f, ← Category.assoc b, hb, Category.id_comp, hx₀_φ]
            let C' := finCons C₀ C; let fc' : ∀ i, C' i ⟶ A.toScheme := finConsDep f₀ fc
            let hC'_over : ∀ i, (C' i).Over (Spec (.of K)) := finConsDep hC₀_over hC_over
            let hC'_prop : ∀ i, IsProper (C' i ↘ Spec (.of K)) := finConsDep hC₀_prop hC_prop
            let hC'_sm1 : ∀ i, SmoothOfRelativeDimension 1 (C' i ↘ Spec (.of K)) :=
              finConsDep hC₀_sm1 hC_sm1
            let hC'_gi : ∀ i, GeometricallyIntegral (C' i ↘ Spec (.of K)) :=
              finConsDep hC₀_gi hC_gi
            let hfc'_over : ∀ i, (fc' i).IsOver (Spec (.of K)) := finConsDep hf₀_over hfc_over
            refine ⟨r + 1, C', hC'_over, hC'_prop, hC'_sm1, hC'_gi, fc', hfc'_over,
              finConsDep c₀₀ c₀, finConsDep hc₀₀_over hc₀_over, finConsDep hc₀₀_f hc₀_f, Or.inr ?_⟩
            let q₀ := hpb.lift (a_U ≫ s_A) (𝟙 (Spec (.of K))) (by dsimp [b]; simp [Category.assoc])
            have hq₀_over : q₀.IsOver (Spec (.of K)) := ⟨by rw [hpb.lift_snd, specSelf_eq_id]⟩
            have hq₀_f : q₀ ≫ f₀ = a := by
              dsimp only [f₀]
              rw [← Category.assoc, hpb.lift_fst, Category.assoc, hsA_comp, haU_fac]
            let x' : ∀ i, Spec (.of K) ⟶ C' i := finConsDep q₀ c₀
            let hx'_over : ∀ i, (x' i).IsOver (Spec (.of K)) :=
              finConsDep hq₀_over fun i ↦ ⟨(hc₀_over i).trans (specSelf_eq_id K).symm⟩
            let pt := iterProdLift K C' x' hx'_over
            have hpt_a : pt ≫ iterSumOver A fc' hfc'_over = a := by
              have hcomp := congrArg Over.Hom.left
                (iterSumOver_comp_point_over (A := A) fc' hfc'_over x' hx'_over)
              change pt ≫ iterSumOver A fc' hfc'_over = _ at hcomp; rw [hcomp, Fin.prod_univ_succ]
              have htail : (∏ i : Fin r, toOverHom A (x' i.succ ≫ fc' i.succ)
                  (isOver_comp (hx'_over i.succ) (hfc'_over i.succ))) = 1 :=
                Finset.prod_eq_one fun i _ ↦ Over.OverMorphism.ext <| by
                  change c₀ i ≫ fc i = _
                  rw [hc₀_f i, one_toOver_left, specSelf_eq_id, Category.id_comp]
              rw [htail, mul_one]; exact hq₀_f
            have _ := (isGI_iterProd K C fun i ↦
              have _ := hC_prop i; have _ := hC_sm1 i; have _ := hC_gi i
              giVariety_of_curve (C i)).toIsIntegral
            have _ := (isGI_iterProd K C' fun i ↦
              have _ := hC'_prop i; have _ := hC'_sm1 i; have _ := hC'_gi i
              giVariety_of_curve (C' i)).toIsIntegral
            have _ := iterSumOver_isProper A C' hC'_prop fc' hfc'_over
            exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hdim_m (rangeDim_lt_of_not_subset A
              (iterSumOver A fc hfc_over) (iterSumOver A fc' hfc'_over)
              (range_iterSumOver_tail_subset C' fc' hfc'_over c₀₀ hc₀₀_over hc₀₀_f)
              (fun h ↦ ha_mem.2 (h ⟨pt (IsLocalRing.closedPoint K), by
                change (pt ≫ iterSumOver A fc' hfc'_over) (IsLocalRing.closedPoint K) = _
                rw [hpt_a]⟩))))
    obtain ⟨r, C, hC_over, hC_prop, hC_sm1, hC_gi, fc, hfc_over, c₀, hc₀_over, hc₀_f,
      hsurj_g | hdim_g⟩ := hstep _ le_rfl
    · exact ⟨r, C, hC_over, hC_prop, hC_sm1, hC_gi, fc, hfc_over, c₀, hc₀_over, hc₀_f, hsurj_g⟩
    · refine ⟨r, C, hC_over, hC_prop, hC_sm1, hC_gi, fc, hfc_over, c₀, hc₀_over, hc₀_f, ?_⟩
      have _ := (isGI_iterProd K C fun i ↦
        have _ := hC_prop i; have _ := hC_sm1 i; have _ := hC_gi i
        giVariety_of_curve (C i)).toIsIntegral
      have _ := iterSumOver_isProper A C hC_prop fc hfc_over; by_contra hns
      exact absurd (Nat.lt_of_le_of_lt hdim_g (rangeDim_lt_abelian A _ hns)) (lt_irrefl _)


end CurveCovers

end PaperLib.AlgebraicGeometry.Cohomology.Etale
