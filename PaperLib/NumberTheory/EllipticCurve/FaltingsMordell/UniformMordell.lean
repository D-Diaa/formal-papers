/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.Torsion.DivisionSubgroup
public import PaperLib.AlgebraicGeometry.AbelianVariety.AbelianSubvariety
public import PaperLib.NumberTheory.FaltingsMordell.CurveFiniteness
public import TauCeti.AlgebraicGeometry.AbelianVariety.Albanese

import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed

/-!
# Albanese Point-Pullback Sets, Curve Base Change, and Uniform Mordell–Lang Sharpness

This module develops the Albanese point-pullback set and curve-to-abelian-variety base-change
infrastructure on canonical `TauCeti` and `PaperLib` carriers, and proves unconditional base-case
cardinality bounds together with the genus-`1` sharpness counterexample for uniform Mordell–Lang
bounds on curves.

All results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.EllipticCurve.albanesePreimagePoints`: the set of `Ω`-rational sections
  of `X / Spec Ω` whose image under `a : X ⟶ J.toOver` lies in a subgroup `Γ ≤ J(Ω)`.
* `PaperLib.NumberTheory.EllipticCurve.albanesePreimagePointsIdEquiv`: canonical bijection between
  `albanesePreimagePoints (𝟙 J.toOver) Γ` and `Γ`.
* `PaperLib.NumberTheory.EllipticCurve.overPointEquivRationalPoint`: canonical equivalence between
  sections `𝟙_ (Over (Spec K)) ⟶ Over.mk (C ↘ Spec K)` and `K`-rational points
  `(C ↘ Spec K).RationalPoint K`.
* `PaperLib.NumberTheory.EllipticCurve.baseChangeCurveOverMorphism`: base change of a morphism
  `a : Over.mk (C ↘ Spec K) ⟶ J.toOver` along a field extension `K → Ω` to a morphism
  `C ×_K Ω ⟶ (J.baseChange Ω).toOver`.

## Main results

* `PaperLib.NumberTheory.EllipticCurve.mem_albanesePreimagePoints_iff`,
  `PaperLib.NumberTheory.EllipticCurve.albanesePreimagePoints_mono`,
  `PaperLib.NumberTheory.EllipticCurve.albanesePreimagePoints_map_injective`,
  `PaperLib.NumberTheory.EllipticCurve.finite_albanesePreimagePoints_of_finite`,
  `PaperLib.NumberTheory.EllipticCurve.subsingleton_albanesePreimagePoints_bot`:
  basic membership, monotonicity, injectivity, finiteness, and trivial-subgroup subsingleton
  properties of `albanesePreimagePoints`.
* `PaperLib.NumberTheory.EllipticCurve.baseChangeCurveOverMorphism_comp_eqToHom_left_fst`,
  `PaperLib.NumberTheory.EllipticCurve.isClosedImmersion_baseChangeCurveOverMorphism_left`,
  `overPointEquivRationalPoint_symm_rationalPointPullbackEmbed_comp`:
  projection compatibility, preservation of closed immersions, and rational-point pullback
  compatibility under base change.
* `PaperLib.NumberTheory.EllipticCurve.uniform_mordellLang_base_case_bot`,
  `PaperLib.NumberTheory.EllipticCurve.uniform_mordellLang_base_case_trivial_abelianVariety`,
  `PaperLib.NumberTheory.EllipticCurve.uniform_mordellLang_base_case_empty_curve`:
  unconditional base cases of uniform Mordell–Lang bounds for `Γ = ⊥`, trivial abelian varieties,
  and curves with empty rational-point locus.
* `PaperLib.NumberTheory.EllipticCurve.not_uniform_mordellLang_genus_one`:
  sharpness counterexample showing that finiteness and uniform bounds on `albanesePreimagePoints`
  fail at genus `g = 1`, witnessed by `y² = x³ - x` over `AlgebraicClosure ℚ`.

## References

* [M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*][hindrysilverman00]
  (2000), Graduate Texts in Mathematics 201, Springer-Verlag, New York, ISBN 0-387-98981-1.
* S. Lang, *Fundamentals of Diophantine Geometry* (1983), Springer-Verlag, New York,
  DOI `10.1007/978-1-4757-1810-2`.
* J. H. Silverman, *The Arithmetic of Elliptic Curves* (2nd ed., 2009), Graduate Texts in
  Mathematics 106, Springer, New York, DOI `10.1007/978-0-387-09494-6`.
* G. Faltings, *Diophantine approximation on abelian varieties*, Ann. of Math. (2) 133 (1991),
  549–576, DOI `10.2307/2944319`.
* M. Raynaud, *Courbes sur une variété abélienne et points de torsion*, Invent. Math. 71 (1983),
  207–233, DOI `10.1007/BF01393342`.

## Tags

Albanese morphism, abelian variety, Mordell–Lang, elliptic curve torsion, base change
-/

public section

open PaperLib.AddCommGroup PaperLib.AddSubgroup

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open PaperLib.AlgebraicGeometry.AbelianVariety
open scoped TensorProduct

namespace PaperLib.NumberTheory.EllipticCurve

universe u

noncomputable section

/-! ### 1. Albanese point-pullback set and base-change helpers -/

section AlbanesePreimagePoints

variable {Ω : Type u} [Field Ω] {X : Over (Spec (.of Ω))} {J : AbelianVariety Ω}

/-- The set of `Ω`-rational points of `X` whose image under `a : X ⟶ J.toOver` lies in
`Γ ≤ J(Ω)`. -/
def albanesePreimagePoints (a : X ⟶ J.toOver) (Γ : AddSubgroup (RationalPoints J)) :
    Set (𝟙_ (Over (Spec (.of Ω))) ⟶ X) :=
  {P | PointGroup.ofPoint (P ≫ a) ∈ Γ}

/-- Membership characterization for `albanesePreimagePoints`. -/
@[simp, grind =]
theorem mem_albanesePreimagePoints_iff {a : X ⟶ J.toOver} {Γ : AddSubgroup (RationalPoints J)}
    {P : 𝟙_ (Over (Spec (.of Ω))) ⟶ X} :
    P ∈ albanesePreimagePoints a Γ ↔ PointGroup.ofPoint (P ≫ a) ∈ Γ := Iff.rfl

/-- `albanesePreimagePoints a Γ` is monotone in the subgroup `Γ`. -/
theorem albanesePreimagePoints_mono (a : X ⟶ J.toOver)
    {Γ₁ Γ₂ : AddSubgroup (RationalPoints J)} (h : Γ₁ ≤ Γ₂) :
    albanesePreimagePoints a Γ₁ ⊆ albanesePreimagePoints a Γ₂ :=
  fun _ hP ↦ h (mem_albanesePreimagePoints_iff.mp hP)

/-- When `a.left : X.left ⟶ J.toScheme` is a closed immersion, sending `P` in
`albanesePreimagePoints a Γ` to `PointGroup.ofPoint (P ≫ a)` in `Γ` is injective. -/
theorem albanesePreimagePoints_map_injective (a : X ⟶ J.toOver) [IsClosedImmersion a.left]
    (Γ : AddSubgroup (RationalPoints J)) :
    Function.Injective (fun P : albanesePreimagePoints a Γ ↦
      (⟨PointGroup.ofPoint (P.1 ≫ a), mem_albanesePreimagePoints_iff.mp P.2⟩ : Γ)) := by
  intro P Q hPQ
  apply Subtype.ext; apply Over.OverMorphism.ext
  have h : P.1 ≫ a = Q.1 ≫ a := by
    simpa only [PointGroup.toPoint_ofPoint] using
      congrArg (fun x : Γ ↦ PointGroup.toPoint x.1) hPQ
  exact (cancel_mono a.left).mp (congrArg Over.Hom.left h)

/-- If `a.left` is a closed immersion and `Γ` is finite, `albanesePreimagePoints a Γ` is
finite. -/
theorem finite_albanesePreimagePoints_of_finite (a : X ⟶ J.toOver) [IsClosedImmersion a.left]
    {Γ : AddSubgroup (RationalPoints J)} [Finite Γ] : (albanesePreimagePoints a Γ).Finite :=
  Set.finite_coe_iff.mp (Finite.of_injective _ (albanesePreimagePoints_map_injective a Γ))

/-- If `a.left` is a closed immersion, `albanesePreimagePoints a ⊥` is a subsingleton. -/
theorem subsingleton_albanesePreimagePoints_bot (a : X ⟶ J.toOver) [IsClosedImmersion a.left] :
    Subsingleton (albanesePreimagePoints a (⊥ : AddSubgroup (RationalPoints J))) :=
  Function.Injective.subsingleton (albanesePreimagePoints_map_injective a ⊥)

/-- For `𝟙 J.toOver`, `albanesePreimagePoints (𝟙 J.toOver) Γ` is in bijection with `Γ`. -/
def albanesePreimagePointsIdEquiv (J : AbelianVariety Ω) (Γ : AddSubgroup (RationalPoints J)) :
    albanesePreimagePoints (𝟙 J.toOver) Γ ≃ Γ where
  toFun P :=
    ⟨PointGroup.ofPoint P.1, by
      have hP := mem_albanesePreimagePoints_iff.mp P.2; rwa [Category.comp_id] at hP⟩
  invFun x :=
    ⟨PointGroup.toPoint x.1, by
      rw [mem_albanesePreimagePoints_iff, Category.comp_id, PointGroup.ofPoint_toPoint]
      exact x.2⟩
  left_inv P := Subtype.ext (PointGroup.toPoint_ofPoint P.1)
  right_inv x := Subtype.ext (PointGroup.ofPoint_toPoint x.1)

/-- Evaluation formula for `albanesePreimagePointsIdEquiv`. -/
@[simp, grind =]
theorem albanesePreimagePointsIdEquiv_apply (J : AbelianVariety Ω)
    (Γ : AddSubgroup (RationalPoints J)) (P : albanesePreimagePoints (𝟙 J.toOver) Γ) :
    (albanesePreimagePointsIdEquiv J Γ P : (RationalPoints J)) = PointGroup.ofPoint P.1 := by rfl

/-- Inverse evaluation formula for `albanesePreimagePointsIdEquiv`. -/
@[simp, grind =]
theorem albanesePreimagePointsIdEquiv_symm_apply (J : AbelianVariety Ω)
    (Γ : AddSubgroup (RationalPoints J)) (x : Γ) :
    ((albanesePreimagePointsIdEquiv J Γ).symm x : 𝟙_ (Over (Spec (.of Ω))) ⟶ J.toOver) =
      PointGroup.toPoint x.1 := by rfl

end AlbanesePreimagePoints

section OverPointEquiv

private lemma specMap_algebraMap_self_eq_id {K : Type u} [CommRing K] :
    Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) := by
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

/-- Canonical equivalence between sections `𝟙_ (Over (Spec K)) ⟶ Over.mk (C ↘ Spec K)` and
`K`-rational points `(C ↘ Spec K).RationalPoint K`. -/
def overPointEquivRationalPoint {K : Type u} [Field K] (C : Scheme.{u}) [C.Over (Spec (.of K))] :
    (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (C ↘ Spec (.of K))) ≃
      (C ↘ Spec (.of K)).RationalPoint K where
  toFun P := .mk P.left (by
    have hw : P.left ≫ (C ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
      simpa only [Over.tensorUnit_hom, Over.mk_hom] using P.w
    rw [hw, specMap_algebraMap_self_eq_id])
  invFun P := Over.homMk P.hom (by
    rw [Over.tensorUnit_hom]; exact P.comp_eq.trans specMap_algebraMap_self_eq_id)
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv _ := Scheme.Hom.RationalPoint.ext rfl

/-- Unfolding formula for the underlying scheme morphism of `overPointEquivRationalPoint`. -/
@[simp, grind =]
theorem overPointEquivRationalPoint_apply_hom {K : Type u} [Field K] (C : Scheme.{u})
    [C.Over (Spec (.of K))] (P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (C ↘ Spec (.of K))) :
    (overPointEquivRationalPoint C P).hom = P.left := by rfl

/-- Unfolding formula for the left component of `(overPointEquivRationalPoint C).symm`. -/
@[simp, grind =]
theorem overPointEquivRationalPoint_symm_apply_left {K : Type u} [Field K] (C : Scheme.{u})
    [C.Over (Spec (.of K))] (P : (C ↘ Spec (.of K)).RationalPoint K) :
    ((overPointEquivRationalPoint C).symm P).left = P.hom := by rfl

end OverPointEquiv

section BaseChangeHelpers

variable {K : Type u} [Field K] (Ω : Type u) [Field Ω] [Algebra K Ω]

private lemma toUnit_map_tensorUnit_left :
    (toUnit ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj
      (𝟙_ (Over (Spec (.of Ω)))))).left = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
  rw [Over.toUnit_left, Over.map_obj_hom]
  change 𝟙 (Spec (.of Ω)) ≫ _ = _
  exact Category.id_comp _

private def baseChangeCurvePullbackHom {C : Scheme.{u}} [C.Over (Spec (.of K))]
    {J : AbelianVariety K} (a : Over.mk (C ↘ Spec (.of K)) ⟶ J.toOver) :
    Over.mk ((pullback (C ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))) ↘
      Spec (.of Ω)) ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj J.toOver :=
  let s := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  Over.homMk
    (pullback.lift (pullback.fst (C ↘ Spec (.of K)) s ≫ a.left)
      (pullback.snd (C ↘ Spec (.of K)) s)
      (by rw [Category.assoc, a.w]; exact pullback.condition))
    (by
      change pullback.lift _ _ _ ≫ pullback.snd J.toOver.hom s =
        (pullback (C ↘ Spec (.of K)) s) ↘ Spec (.of Ω)
      rw [pullback.lift_snd, Scheme.canonicallyOverPullback_over])

/-- Base change of `a : Over.mk (C ↘ Spec K) ⟶ J.toOver` along `Algebra K Ω` to a morphism from
the canonical fiber product `C ×_K Ω` to `(J.baseChange Ω).toOver` over `Spec Ω`. -/
def baseChangeCurveOverMorphism {C : Scheme.{u}} [C.Over (Spec (.of K))]
    {J : AbelianVariety K} (a : Over.mk (C ↘ Spec (.of K)) ⟶ J.toOver) :
    Over.mk ((pullback (C ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))) ↘
      Spec (.of Ω)) ⟶ (J.baseChange Ω).toOver :=
  baseChangeCurvePullbackHom Ω a ≫ eqToHom (baseChange_toOver J Ω).symm

/-- Transporting `baseChangeCurveOverMorphism Ω a` along `baseChange_toOver` and projecting onto
`J.toScheme` recovers `pullback.fst ≫ a.left`. -/
@[reassoc]
theorem baseChangeCurveOverMorphism_comp_eqToHom_left_fst {C : Scheme.{u}}
    [C.Over (Spec (.of K))] {J : AbelianVariety K} (a : Over.mk (C ↘ Spec (.of K)) ⟶ J.toOver) :
    (baseChangeCurveOverMorphism Ω a ≫ eqToHom (baseChange_toOver J Ω)).left ≫
        pullback.fst J.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) =
      pullback.fst (C ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ≫
        a.left := by
  rw [baseChangeCurveOverMorphism, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]
  exact pullback.lift_fst _ _ _

/-- Base change preserves closed immersions for `baseChangeCurveOverMorphism`. -/
theorem isClosedImmersion_baseChangeCurveOverMorphism_left {C : Scheme.{u}}
    [C.Over (Spec (.of K))] {J : AbelianVariety K} (a : Over.mk (C ↘ Spec (.of K)) ⟶ J.toOver)
    [IsClosedImmersion a.left] :
    IsClosedImmersion (baseChangeCurveOverMorphism Ω a).left := by
  let s := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  have hbot := IsPullback.of_hasPullback J.toOver.hom s
  have hcomp_fst : (baseChangeCurvePullbackHom Ω a).left ≫ pullback.fst J.toOver.hom s =
      pullback.fst (C ↘ Spec (.of K)) s ≫ a.left := pullback.lift_fst _ _ _
  have hcomp_snd : (baseChangeCurvePullbackHom Ω a).left ≫ pullback.snd J.toOver.hom s =
      pullback.snd (C ↘ Spec (.of K)) s := pullback.lift_snd _ _ _
  have houter : IsPullback ((baseChangeCurvePullbackHom Ω a).left ≫ pullback.snd J.toOver.hom s)
      (pullback.fst (C ↘ Spec (.of K)) s) s (a.left ≫ J.toOver.hom) := by
    rw [hcomp_snd, a.w]; exact (IsPullback.of_hasPullback (C ↘ Spec (.of K)) s).flip
  have hpb := IsPullback.of_right houter hcomp_fst hbot.flip
  have : IsClosedImmersion (baseChangeCurvePullbackHom Ω a).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hpb.flip inferInstance
  have : IsIso (eqToHom (baseChange_toOver J Ω).symm).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (eqToHom (baseChange_toOver J Ω).symm)))
  change IsClosedImmersion
    ((baseChangeCurvePullbackHom Ω a).left ≫ (eqToHom (baseChange_toOver J Ω).symm).left)
  infer_instance

/-- Compatibility of `overPointEquivRationalPoint`, `rationalPointPullbackEmbed`,
`baseChangeCurveOverMorphism`, and `baseChangeRationalPointsMap`. -/
theorem overPointEquivRationalPoint_symm_rationalPointPullbackEmbed_comp
    {C : Scheme.{u}} [C.Over (Spec (.of K))] {J : AbelianVariety K}
    (a : Over.mk (C ↘ Spec (.of K)) ⟶ J.toOver) (P : (C ↘ Spec (.of K)).RationalPoint K) :
    (overPointEquivRationalPoint
        (pullback (C ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))))).symm
        (rationalPointPullbackEmbed K Ω C P) ≫ baseChangeCurveOverMorphism Ω a =
      PointGroup.toPoint (baseChangeRationalPointsMap Ω J
        (PointGroup.ofPoint ((overPointEquivRationalPoint C).symm P ≫ a))) := by
  apply (baseChangePointMulEquiv J Ω (𝟙_ (Over (Spec (.of Ω))))).injective
  apply Over.OverMorphism.ext
  rw [baseChangePointMulEquiv_apply_left, baseChangePointMulEquiv_baseChangeRationalPointsMap,
    PointGroup.toPoint_ofPoint, Category.assoc]
  simp only [Over.comp_left, toUnit_map_tensorUnit_left,
    overPointEquivRationalPoint_symm_apply_left]
  rw [Category.assoc, ← Over.comp_left, baseChangeCurveOverMorphism_comp_eqToHom_left_fst,
    ← Category.assoc, rationalPointPullbackEmbed_hom_fst, Category.assoc]

end BaseChangeHelpers

/-! ### 2. Base-case bounds and genus-`1` sharpness counterexample -/

section BaseCasesAndSharpness

private lemma natCard_le_one_of_subsingleton {α : Type*} [Subsingleton α] :
    Nat.card α ≤ 1 := by
  by_cases h : Nonempty α
  · have : Unique α := uniqueOfSubsingleton h.some; simp
  · rw [not_nonempty_iff] at h; simp

private lemma mem_torsion_map {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    {x : A} (hx : x ∈ AddCommGroup.torsion A) : f x ∈ AddCommGroup.torsion B := by
  obtain ⟨n, hn, hnx⟩ :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mp ((AddCommGroup.mem_torsion _).mp hx)
  exact (AddCommGroup.mem_torsion _).mpr
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, by rw [← map_nsmul, hnx, map_zero]⟩)

/-- **Base case 1 (`Γ = ⊥`)**: for any closed immersion `a : X ⟶ J.toOver` and `c > 1`,
`albanesePreimagePoints a ⊥` is finite of size at most `1 ≤ c ^ (1 + ratRank ⊥)`. -/
theorem uniform_mordellLang_base_case_bot {Ω : Type u} [Field Ω] {X : Over (Spec (.of Ω))}
    {J : AbelianVariety Ω} (a : X ⟶ J.toOver) [IsClosedImmersion a.left] {c : ℝ} (hc : 1 < c) :
    (albanesePreimagePoints a (⊥ : AddSubgroup (RationalPoints J))).Finite ∧
      (Nat.card (albanesePreimagePoints a (⊥ : AddSubgroup (RationalPoints J))) : ℝ) ≤
        c ^ (1 + AddCommGroup.ratRank (⊥ : AddSubgroup (RationalPoints J))) := by
  have : Subsingleton (albanesePreimagePoints a (⊥ : AddSubgroup (RationalPoints J))) :=
    subsingleton_albanesePreimagePoints_bot a
  refine ⟨Set.finite_coe_iff.mp inferInstance, ?_⟩
  rw [AddCommGroup.ratRank_subsingleton, add_zero, pow_one]
  exact (Nat.cast_le.mpr natCard_le_one_of_subsingleton).trans (by simpa using hc.le)

/-- **Base case 2 (trivial abelian variety)**: for `J = trivial Ω`, any closed immersion
`a : X ⟶ (trivial Ω).toOver`, any subgroup `Γ`, and `c > 1`, `albanesePreimagePoints a Γ` is
finite of cardinality at most `1 ≤ c ^ (1 + ratRank Γ)`. -/
theorem uniform_mordellLang_base_case_trivial_abelianVariety {Ω : Type u} [Field Ω]
    {X : Over (Spec (.of Ω))} (a : X ⟶ (trivial Ω).toOver) [IsClosedImmersion a.left]
    (Γ : AddSubgroup (RationalPoints (trivial Ω))) {c : ℝ} (hc : 1 < c) :
    (albanesePreimagePoints a Γ).Finite ∧
      (Nat.card (albanesePreimagePoints a Γ) : ℝ) ≤ c ^ (1 + AddCommGroup.ratRank Γ) := by
  have : Subsingleton (RationalPoints (trivial Ω)) :=
    subsingleton_rationalPoints_of_dim_eq_zero (dim_trivial Ω)
  have : Subsingleton Γ := inferInstance
  have : Subsingleton (albanesePreimagePoints a Γ) :=
    Function.Injective.subsingleton (albanesePreimagePoints_map_injective a Γ)
  refine ⟨Set.finite_coe_iff.mp inferInstance, ?_⟩
  exact (Nat.cast_le.mpr natCard_le_one_of_subsingleton).trans (by simpa using hc.le)

/-- **Base case 3 (empty rational-point locus)**: for any scheme `C / K` with no `K`-rational
points, `(C ↘ Spec K).RationalPoint K` is finite with `Nat.card = 0 ≤ c ^ (1 + r)` for every
`c > 1` and `r : ℕ`. -/
theorem uniform_mordellLang_base_case_empty_curve {K : Type u} [Field K]
    (C : Scheme.{u}) [C.Over (Spec (.of K))]
    [IsEmpty ((C ↘ Spec (.of K)).RationalPoint K)] {c : ℝ} (hc : 1 < c) (r : ℕ) :
    Finite ((C ↘ Spec (.of K)).RationalPoint K) ∧
      (Nat.card ((C ↘ Spec (.of K)).RationalPoint K) : ℝ) ≤ c ^ (1 + r) := by
  refine ⟨inferInstance, ?_⟩
  simp only [Nat.card_of_isEmpty, Nat.cast_zero]
  exact pow_nonneg (zero_le_one.trans hc.le) (1 + r)

/-- **Sharpness at genus `g = 1`**: uniform finiteness bounds for `albanesePreimagePoints` over
finite-rational-rank subgroups fail at genus `g = 1`, witnessed by the base change of
`y² = x³ - x` over `ℚ` to `AlgebraicClosure ℚ` with its identity Albanese closed immersion and
torsion subgroup (`# E[N](Ω) = N²`). -/
theorem not_uniform_mordellLang_genus_one :
    ¬ ∃ c : ℝ, 1 < c ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (C : Scheme.{0})
        [C.Over (Spec (.of Ω))] [IsProper (C ↘ Spec (.of Ω))]
        [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))]
        [GeometricallyIntegral (C ↘ Spec (.of Ω))], C.genus Ω = 1 →
        ∀ (x₀ : 𝟙_ (Over (Spec (.of Ω))) ⟶ Over.mk (C ↘ Spec (.of Ω)))
          (J : AbelianVariety Ω) (a : Over.mk (C ↘ Spec (.of Ω)) ⟶ J.toOver),
          AbelianVariety.IsAlbanese x₀ a → IsClosedImmersion a.left →
          ∀ (Γ : AddSubgroup (RationalPoints J)), PaperLib.AddCommGroup.HasFiniteRatRank Γ →
            (albanesePreimagePoints a Γ).Finite ∧
              (Nat.card (albanesePreimagePoints a Γ) : ℝ) ≤
                c ^ (1 + AddCommGroup.ratRank Γ) := by
  classical
  rintro ⟨c, -, hUML⟩
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  have hΔ : W.Δ ≠ 0 := by
    norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have : W.IsElliptic := ⟨Ne.isUnit hΔ⟩
  let Ω := AlgebraicClosure ℚ
  let s := Spec.map (CommRingCat.ofHom (algebraMap ℚ Ω))
  let E : AbelianVariety Ω := W.toAbelianVariety.baseChange Ω
  let : E.toScheme.Over (Spec (.of Ω)) := ⟨E.toOver.hom⟩
  have : IsProper (E.toScheme ↘ Spec (.of Ω)) := E.isProper
  have : GeometricallyIntegral (E.toScheme ↘ Spec (.of Ω)) := E.geometricallyIntegral
  have hWover : W.toAbelianVariety.toOver = Over.mk (W.projModel ↘ Spec (.of ℚ)) := by
    rw [W.toAbelianVariety_toOver, W.over_projModel]
  let eE := eqToIso (baseChange_toOver W.toAbelianVariety Ω)
  let eW := eqToIso hWover
  let eWleft : W.toAbelianVariety.toScheme ≅ W.projModel := (Over.forget _).mapIso eW
  have hpb : IsPullback
      (eE.hom.left ≫ pullback.fst W.toAbelianVariety.toOver.hom s ≫ eWleft.hom)
      (E.toScheme ↘ Spec (.of Ω)) (W.projModel ↘ Spec (.of ℚ)) s :=
    IsPullback.of_iso (IsPullback.of_hasPullback W.toAbelianVariety.toOver.hom s)
      ((Over.forget _).mapIso eE).symm eWleft (Iso.refl _) (Iso.refl _)
      (by simp) (by rw [Iso.refl_hom, Category.comp_id]; exact eE.inv.w.symm)
      (by rw [Iso.refl_hom, Category.comp_id]; exact eW.hom.w.symm) (by simp)
  have : SmoothOfRelativeDimension 1 (E.toScheme ↘ Spec (.of Ω)) :=
    smoothOfRelativeDimension_one_of_isPullback_specMap hpb
  have hgenus : E.toScheme.genus Ω = 1 :=
    (genus_eq_of_isPullback_specMap hpb).trans (genus_projModel_eq_one W)
  have hci : IsClosedImmersion (Over.Hom.left (𝟙 E.toOver)) := by
    rw [Over.id_left]; infer_instance
  let Γ : AddSubgroup (RationalPoints E) := AddCommGroup.torsion (RationalPoints E)
  have hfinSet : (albanesePreimagePoints (𝟙 E.toOver) Γ).Finite :=
    (hUML Ω E.toScheme hgenus η[E.toOver] E (𝟙 E.toOver) (isAlbanese_id E) hci Γ
      (AddSubgroup.hasFiniteRatRank_torsion (RationalPoints E))).1
  have : Finite (albanesePreimagePoints (𝟙 E.toOver) Γ) := Set.finite_coe_iff.mpr hfinSet
  have : Finite (AddCommGroup.torsion (RationalPoints E)) :=
    Finite.of_equiv _ (albanesePreimagePointsIdEquiv E Γ)
  let W' : WeierstrassCurve Ω := W.map (algebraMap ℚ Ω)
  let e : (RationalPoints E) ≃+ W'.toAffine.Point :=
    (RationalPoints.ofIso (W.toAbelianVarietyBaseChangeIso Ω)).symm.trans
      (toAbelianVarietyRationalPointsAddEquiv W')
  have : Finite (AddCommGroup.torsion W'.toAffine.Point) :=
    Finite.of_surjective
      (fun x : AddCommGroup.torsion (RationalPoints E) ↦
        (⟨e x.1, mem_torsion_map e.toAddMonoidHom x.2⟩ :
          AddCommGroup.torsion W'.toAffine.Point))
      (fun y ↦ ⟨⟨e.symm y.1, mem_torsion_map e.symm.toAddMonoidHom y.2⟩,
        Subtype.ext (e.apply_symm_apply y.1)⟩)
  let N : ℕ := Nat.card (AddCommGroup.torsion W'.toAffine.Point) + 1
  have hNpos : 0 < N := Nat.succ_pos _
  have hNchar : ((N : ℤ) : Ω) ≠ 0 := by
    rw [Int.cast_natCast]; exact Nat.cast_ne_zero.mpr hNpos.ne'
  have hinj : Function.Injective
      (fun x : AddSubgroup.torsionBy W'.toAffine.Point (N : ℤ) ↦
        (⟨x.1, by
          rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
          refine ⟨N, hNpos, ?_⟩
          have hx : (N : ℤ) • x.1 = 0 := x.2; rwa [natCast_zsmul] at hx⟩ :
          AddCommGroup.torsion W'.toAffine.Point)) :=
    fun _ _ h ↦ Subtype.ext
      (congrArg (Subtype.val : AddCommGroup.torsion W'.toAffine.Point → _) h)
  have hle := Nat.card_le_card_of_injective _ hinj
  rw [W'.natCard_torsionBy hNchar, Int.natAbs_natCast] at hle
  have hsq : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  omega

/-- Non-degenerate witness on the elliptic curve `y² = x³ - x` over `ℚ` base-changed to
`AlgebraicClosure ℚ`: its identity Albanese closed immersion has `albanesePreimagePoints _ ⊥`
nonempty (containing the identity section), finite, and of cardinality at most `1 < 2`. -/
example :
    ∃ (E : AbelianVariety (AlgebraicClosure ℚ)),
      E.dim = 1 ∧
      IsAlbanese η[E.toOver] (𝟙 E.toOver) ∧
      IsClosedImmersion (Over.Hom.left (𝟙 E.toOver)) ∧
      (albanesePreimagePoints (𝟙 E.toOver) (⊥ : AddSubgroup (RationalPoints E))).Nonempty ∧
      (albanesePreimagePoints (𝟙 E.toOver) (⊥ : AddSubgroup (RationalPoints E))).Finite ∧
      (Nat.card (albanesePreimagePoints (𝟙 E.toOver)
        (⊥ : AddSubgroup (RationalPoints E))) : ℝ) ≤
          (2 : ℝ) ^ (1 + AddCommGroup.ratRank (⊥ : AddSubgroup (RationalPoints E))) := by
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  have hΔ : W.Δ ≠ 0 := by
    norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have : W.IsElliptic := ⟨Ne.isUnit hΔ⟩
  let E : AbelianVariety (AlgebraicClosure ℚ) := W.toAbelianVariety.baseChange (AlgebraicClosure ℚ)
  have hci : IsClosedImmersion (Over.Hom.left (𝟙 E.toOver)) := by
    rw [Over.id_left]; infer_instance
  have hdim : E.dim = 1 := by
    rw [dim_baseChange, WeierstrassCurve.dim_toAbelianVariety]
  have hbase := uniform_mordellLang_base_case_bot (𝟙 E.toOver) (c := 2) (by norm_num)
  refine ⟨E, hdim, isAlbanese_id E, hci, ⟨PointGroup.toPoint (0 : (RationalPoints E)), ?_⟩,
    hbase.1, hbase.2⟩
  rw [mem_albanesePreimagePoints_iff, Category.comp_id, PointGroup.ofPoint_toPoint]
  exact AddSubgroup.zero_mem _

end BaseCasesAndSharpness

end

end PaperLib.NumberTheory.EllipticCurve
