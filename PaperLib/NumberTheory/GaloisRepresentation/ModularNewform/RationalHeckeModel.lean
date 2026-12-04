/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveDescent
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalHeckeBase

import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveVelu
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalCuspPlace

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveAffine
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveComparison
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveLevel
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalBaseModel
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalHeckeBase
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalVeluBase
import all TauCeti.AlgebraicGeometry.ModularCurve.YOne

/-!
# Rational Second Hecke Degeneracy `π₂^*` and Complex Base-Change Compatibility

For $L \ge 5$ and prime $\ell \nmid L$, this module constructs the second rational Hecke
degeneracy embedding
`y1RatHeckeComap₂ : Y1RatFunctionField L →ₐ[ℚ] Y1EllRatFunctionField hL hℓ.two_le`
classifying $(E, P, C) \mapsto (E / C, P + C)$ via Vélu's isogeny over
`FractionRing (Y1SimRatCoordRing L ℓ)` and $(\mathbb{Z}/\ell\mathbb{Z})^\times$-invariant
descent, proves exact complex base-change compatibility of both `y1RatHeckeComap₁` and
`y1RatHeckeComap₂` with `ModularCurveHecke.heckeComap₁` and `ModularCurveHecke.heckeComap₂`
under `ModularCurveDescent.complexBaseChangeAlgHom`, and establishes finite-dimensionality of
the corresponding function-field extensions.

All results are proved under standard Lean axioms.

## References

* J. Vélu, *Isogénies entre courbes elliptiques*, C. R. Acad. Sci. Paris Sér. A-B **273**
  (1971), A238–A241.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Princeton Univ. Press, 1985.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton Univ.
  Press, 1971, Ch. 6–7.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonObj MonoidalCategory Opposite WeierstrassCurve
open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveAffine
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveComparison
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveDescent
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveIsogeny
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveLevel
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveQuotient
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveSpan
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveVelu
open PaperLib.GaloisRepresentation.ModularNewform.RationalBaseModel
open PaperLib.GaloisRepresentation.ModularNewform.RationalCuspPlace
open PaperLib.GaloisRepresentation.ModularNewform.RationalHeckeBase
open PaperLib.GaloisRepresentation.ModularNewform.RationalVeluBase
open scoped IntermediateField TensorProduct

namespace PaperLib.GaloisRepresentation.ModularNewform.RationalHeckeModel

/-! ### Section 1: Rational Vélu Quotient and Construction of `y1RatHeckeComap₂` -/

section RationalHeckeTwo

private def yOneSimRatCoordToMeromorphicX1Upper1 {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] :
    let _ : CharZero (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) :=
      charZero_of_injective_algebraMap (algebraMap ℂ _).injective
    Y1SimRatCoordRing L ℓ →ₐ[ℚ] RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) :=
  let _ : CharZero (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) :=
    charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  let _ : IsScalarTower ℚ ℂ (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ by simp
  let _ : Algebra ℚ (Y1SimCoordRing L ℓ) :=
    RingHom.toAlgebra ((algebraMap ℂ (Y1SimCoordRing L ℓ)).comp (algebraMap ℚ ℂ))
  let _ : IsScalarTower ℚ ℂ (Y1SimCoordRing L ℓ) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  ((yOneSimCoordToMeromorphicX1Upper1 hL hℓ).restrictScalars ℚ).comp
    (((y1SimRatBaseChangeCoordEquiv (by omega)).toAlgHom.restrictScalars ℚ).comp
      (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ) (B := Y1SimRatCoordRing L ℓ)))

private theorem yOneSimRatCoordToMeromorphicX1Upper1_apply {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] (x : Y1SimRatCoordRing L ℓ) :
    let _ : CharZero (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) :=
      charZero_of_injective_algebraMap (algebraMap ℂ _).injective
    yOneSimRatCoordToMeromorphicX1Upper1 hL hℓ x =
      yOneSimCoordToMeromorphicX1Upper1 hL hℓ
        (y1SimRatBaseChangeCoordEquiv (by omega) ((1 : ℂ) ⊗ₜ[ℚ] x)) :=
  rfl

private theorem yOneSimRatCoordToMeromorphicX1Upper1_injective {L ℓ : ℕ} (hL : 5 ≤ L)
    (hℓ : Nat.Prime ℓ) [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : CharZero (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) :=
      charZero_of_injective_algebraMap (algebraMap ℂ _).injective
    Function.Injective (yOneSimRatCoordToMeromorphicX1Upper1 (L := L) (ℓ := ℓ) hL hℓ.two_le) := by
  intro _ a b hab
  have h1 : y1SimRatBaseChangeCoordEquiv (by omega) ((1 : ℂ) ⊗ₜ[ℚ] a) =
      y1SimRatBaseChangeCoordEquiv (by omega) ((1 : ℂ) ⊗ₜ[ℚ] b) :=
    yOneSimCoordToMeromorphicX1Upper1_injective hL hℓ hcop hab
  have h2 : ((1 : ℂ) ⊗ₜ[ℚ] a : ℂ ⊗[ℚ] Y1SimRatCoordRing L ℓ) = (1 : ℂ) ⊗ₜ[ℚ] b :=
    (y1SimRatBaseChangeCoordEquiv (by omega)).injective h1
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
    (LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap ℚ ℂ)))
  have hf1 : f 1 = 1 := by simpa using LinearMap.congr_fun hf 1
  let proj : ℂ ⊗[ℚ] Y1SimRatCoordRing L ℓ →ₗ[ℚ] Y1SimRatCoordRing L ℓ :=
    TensorProduct.lift ((LinearMap.lsmul ℚ (Y1SimRatCoordRing L ℓ)).comp f)
  simpa [proj, hf1] using congrArg proj h2

private lemma charZeroX1Upper1 (L ℓ : ℕ) :
    CharZero (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) :=
  charZero_of_injective_algebraMap (algebraMap ℂ _).injective

private lemma scalarTowerQX1Upper1 (L ℓ : ℕ) :
    let _ := charZeroX1Upper1 L ℓ
    IsScalarTower ℚ ℂ (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) :=
  let _ := charZeroX1Upper1 L ℓ
  IsScalarTower.of_algebraMap_eq fun q ↦ by simp

private def yOneSimRatFuncToMeromorphicX1Upper1 {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1SimRatCoordRing L ℓ) := isDomain_y1SimRatCoordRing hL hℓ hcop
    let _ := charZeroX1Upper1 L ℓ
    FractionRing (Y1SimRatCoordRing L ℓ) →ₐ[ℚ]
      RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) :=
  let _ : IsDomain (Y1SimRatCoordRing L ℓ) := isDomain_y1SimRatCoordRing hL hℓ hcop
  let _ := charZeroX1Upper1 L ℓ
  IsFractionRing.liftAlgHom (g := yOneSimRatCoordToMeromorphicX1Upper1 hL hℓ.two_le)
    (yOneSimRatCoordToMeromorphicX1Upper1_injective hL hℓ hcop)

private theorem yOneSimRatFuncToMeromorphicX1Upper1_algebraMap {L ℓ : ℕ} (hL : 5 ≤ L)
    (hℓ : Nat.Prime ℓ) [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L)
    (x : Y1SimRatCoordRing L ℓ) :
    let _ : IsDomain (Y1SimRatCoordRing L ℓ) := isDomain_y1SimRatCoordRing hL hℓ hcop
    let _ := charZeroX1Upper1 L ℓ
    yOneSimRatFuncToMeromorphicX1Upper1 hL hℓ hcop
        (algebraMap (Y1SimRatCoordRing L ℓ) (FractionRing (Y1SimRatCoordRing L ℓ)) x) =
      yOneSimRatCoordToMeromorphicX1Upper1 hL hℓ.two_le x := by
  let _ : IsDomain (Y1SimRatCoordRing L ℓ) := isDomain_y1SimRatCoordRing hL hℓ hcop
  let _ := charZeroX1Upper1 L ℓ
  rw [yOneSimRatFuncToMeromorphicX1Upper1, IsFractionRing.liftAlgHom_apply,
    IsFractionRing.lift_algebraMap]; rfl

private lemma equation_of_map_eq {R K₁ K₂ : Type*} [CommRing R] [Field K₁] [Field K₂]
    [Algebra R K₁] [Algebra R K₂]
    (f : K₁ →ₐ[R] K₂) {W₁ : WeierstrassCurve K₁} {W₂ : WeierstrassCurve K₂}
    (hW : W₁.map f.toRingHom = W₂) {x y : K₁} (h : W₁.toAffine.Equation x y) :
    W₂.toAffine.Equation (f x) (f y) := by
  subst hW
  exact (W₁.toAffine.map_equation f.toRingHom.injective x y).mpr h

private lemma tateNormalFormCoeffs_veluCurve_congr {K : Type*} [Field K] [DecidableEq K]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂)
    {Q₁ : W₁.toAffine.Point} {Q₂ : W₂.toAffine.Point}
    (hQ : Equiv.cast (congrArg (fun E : WeierstrassCurve K ↦ E.toAffine.Point) h) Q₁ = Q₂)
    {x₁ y₁ : K} (hx : x₁ = 0) (hy : y₁ = 0)
    (hns1 : W₁.toAffine.Nonsingular x₁ y₁) (hns2 : W₂.toAffine.Nonsingular 0 0)
    (Φ₁ : AddSubgroup (W₁.toAffine⁄K).toAffine.Point) {inst₁ : Fintype Φ₁}
    (Φ₂ : AddSubgroup (W₂.toAffine⁄K).toAffine.Point) {inst₂ : Fintype Φ₂}
    (hΦ : Φ₁ = AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W₁.toAffine Q₁))
    (hΦ2 : Φ₂ = AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W₂.toAffine Q₂))
    {hn1 : Affine.Point.equivBaseChangeSelf W₁.toAffine (.some x₁ y₁ hns1) ∉ Φ₁}
    (hn2 : Affine.Point.equivBaseChangeSelf W₂.toAffine (.some 0 0 hns2) ∉ Φ₂) :
    PointedWeierstrassCurve.tateNormalFormCoeffs
      ⟨Affine.veluCurve W₁.toAffine Φ₁,
        .some (veluImageX W₁.toAffine Φ₁ (.some x₁ y₁ hns1))
          (veluImageY W₁.toAffine Φ₁ (.some x₁ y₁ hns1))
          (nonsingular_veluImage W₁.toAffine Φ₁ hns1 hn1)⟩ =
    PointedWeierstrassCurve.tateNormalFormCoeffs
      ⟨Affine.veluCurve W₂.toAffine Φ₂,
        .some (veluImageX W₂.toAffine Φ₂ (.some 0 0 hns2))
          (veluImageY W₂.toAffine Φ₂ (.some 0 0 hns2))
          (nonsingular_veluImage W₂.toAffine Φ₂ hns2 hn2)⟩ := by
  subst h; subst hQ; subst hx; subst hy; subst hΦ; subst hΦ2
  have : inst₁ = inst₂ := Subsingleton.elim _ _
  subst this; rfl

private lemma simRat_tateNormalForm_map {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1SimRatCoordRing L ℓ) := isDomain_y1SimRatCoordRing hL hℓ hcop
    let _ := charZeroX1Upper1 L ℓ
    let K_simQ := FractionRing (Y1SimRatCoordRing L ℓ)
    (tateNormalForm
      (algebraMap (Y1SimRatCoordRing L ℓ) K_simQ (yOneSimRatForgetCoord L ℓ (y1RatUniversalA L)))
      (algebraMap (Y1SimRatCoordRing L ℓ) K_simQ
        (yOneSimRatForgetCoord L ℓ (y1RatUniversalB L)))).map
        (yOneSimRatFuncToMeromorphicX1Upper1 hL hℓ hcop).toRingHom =
      tateCurveUpper1 L ℓ := by
  intro _ _ K_simQ
  let φ₁F_Q := yOneSimRatFuncToMeromorphicX1Upper1 hL hℓ hcop
  have hφ₁F_alg := yOneSimRatFuncToMeromorphicX1Upper1_algebraMap hL hℓ hcop
  have hA : φ₁F_Q (algebraMap (Y1SimRatCoordRing L ℓ) K_simQ
      (yOneSimRatForgetCoord L ℓ (y1RatUniversalA L))) = comapUpper1ToX1 L ℓ (tateA L) := by
    rw [hφ₁F_alg, yOneSimRatCoordToMeromorphicX1Upper1_apply,
      y1SimRatBaseChangeCoordEquiv_forgetCoord, y1RatBaseChangeCoordEquiv_universalA,
      yOneSimCoordToMeromorphicX1Upper1_forgetCoord,
      ModularCurveAffine.y1CoordRingToMeromorphicX1_universalA]
  have hB : φ₁F_Q (algebraMap (Y1SimRatCoordRing L ℓ) K_simQ
      (yOneSimRatForgetCoord L ℓ (y1RatUniversalB L))) = comapUpper1ToX1 L ℓ (tateB L) := by
    rw [hφ₁F_alg, yOneSimRatCoordToMeromorphicX1Upper1_apply,
      y1SimRatBaseChangeCoordEquiv_forgetCoord, y1RatBaseChangeCoordEquiv_universalB,
      yOneSimCoordToMeromorphicX1Upper1_forgetCoord,
      ModularCurveAffine.y1CoordRingToMeromorphicX1_universalB]
  rw [map_tateNormalForm]
  change tateNormalForm (φ₁F_Q _) (φ₁F_Q _) = tateCurveUpper1 L ℓ
  rw [hA, hB, tateCurveUpper1_eq]

private lemma simRat_base_eq {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1SimRatCoordRing L ℓ) := isDomain_y1SimRatCoordRing hL hℓ hcop
    let _ := charZeroX1Upper1 L ℓ
    let K_simQ := FractionRing (Y1SimRatCoordRing L ℓ)
    let ι_sim : Y1SimRatCoordRing L ℓ →ₐ[ℚ] K_simQ :=
      IsScalarTower.toAlgHom ℚ (Y1SimRatCoordRing L ℓ) K_simQ
    Spec.map (CommRingCat.ofHom (yOneSimRatFuncToMeromorphicX1Upper1 hL hℓ hcop).toRingHom) ≫
        specOfAlgHomQ ι_sim =
      (tateCurveUpper1ToYOneSim hL hℓ.two_le).base ≫
        (yOneSimBaseChangeHom (ℓ := ℓ) (by omega)).base := by
  intro _ _ K_simQ ι_sim
  let _ := scalarTowerQX1Upper1 L ℓ
  let φ₁F_Q := yOneSimRatFuncToMeromorphicX1Upper1 hL hℓ hcop
  have hφ₁F_alg := yOneSimRatFuncToMeromorphicX1Upper1_algebraMap hL hℓ hcop
  let g_sim : Spec (.of K_simQ) ⟶ (yOneSimRat L ℓ).base := specOfAlgHomQ ι_sim
  let fR : Spec (.of (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ))) ⟶ (yOneSimRat L ℓ).base :=
    (tateCurveUpper1ToYOneSim hL hℓ.two_le).base ≫ (yOneSimBaseChangeHom (ℓ := ℓ) (by omega)).base
  have hfR_str : fR ≫ (yOneSimRat L ℓ).structureMap =
      Spec.map (CommRingCat.ofHom
        (algebraMap ℚ (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)))) := by
    dsimp only [fR]
    rw [Category.assoc, (yOneSimBaseChangeHom (ℓ := ℓ) (by omega)).base_structureMap]
    change (tateCurveUpper1ToYOneSim hL hℓ.two_le).base ≫
        (yOneSim L ℓ).structureMap ≫ specCtoQ = _
    rw [← Category.assoc, (tateCurveUpper1ToYOneSim hL hℓ.two_le).base_structureMap]
    change Spec.map (CommRingCat.ofHom (algebraMap ℂ _)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ)) = _
    rw [← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro q
    exact (IsScalarTower.algebraMap_apply ℚ ℂ _ q).symm
  change Spec.map (CommRingCat.ofHom φ₁F_Q.toRingHom) ≫ g_sim = fR
  rw [← specOfAlgHomQ_algHomOfSpecQ (y1SimRatCoordRing_algebraMap_eq L ℓ) fR hfR_str]
  have halg1 : algHomOfSpecQ (y1SimRatCoordRing_algebraMap_eq L ℓ)
      (Spec.map (CommRingCat.ofHom φ₁F_Q.toRingHom) ≫ g_sim)
      (by dsimp only [g_sim]
          rw [Category.assoc, specOfAlgHomQ_comp (y1SimRatCoordRing_algebraMap_eq L ℓ) ι_sim,
            ← Spec.map_comp]
          congr 1; exact CommRingCat.hom_ext (RingHom.ext fun q ↦ φ₁F_Q.commutes q)) =
      yOneSimRatCoordToMeromorphicX1Upper1 hL hℓ.two_le := by
    rw [algHomOfSpecQ_comp_specMap (y1SimRatCoordRing_algebraMap_eq L ℓ) g_sim
      (specOfAlgHomQ_comp (y1SimRatCoordRing_algebraMap_eq L ℓ) ι_sim) φ₁F_Q,
      algHomOfSpecQ_specOfAlgHomQ]
    exact AlgHom.ext fun y ↦ hφ₁F_alg y
  have halg2 : algHomOfSpecQ (y1SimRatCoordRing_algebraMap_eq L ℓ) fR hfR_str =
      yOneSimRatCoordToMeromorphicX1Upper1 hL hℓ.two_le := by
    refine AlgHom.ext fun x ↦ ?_
    have hC := congrArg (fun ρ : Y1SimCoordRing L ℓ →ₐ[ℂ] _ ↦
        ρ (y1SimRatBaseChangeCoordEquiv (by omega) ((1 : ℂ) ⊗ₜ[ℚ] x)))
      (yOneSimCoordToMeromorphicX1Upper1_eq hL hℓ.two_le)
    rw [y1SimRatBaseChangeCoordEquiv_tmul, map_one, _root_.one_mul] at hC
    rw [yOneSimRatCoordToMeromorphicX1Upper1_apply, y1SimRatBaseChangeCoordEquiv_tmul,
      map_one, _root_.one_mul, hC]
    change (Scheme.ΓSpecIso (.of _)).hom (fR.appTop x) = _
    dsimp only [fR]
    rw [Scheme.Hom.comp_appTop]
    rfl
  rw [halg2, ← halg1, specOfAlgHomQ_algHomOfSpecQ]

private def tateCurveUpper1ToYOneSimRat {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] :
    let _ : CharZero (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) :=
      charZero_of_injective_algebraMap (algebraMap ℂ _).injective
    let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 (by omega)
    ellObjOfWeierstrassQ (tateCurveUpper1 L ℓ) ⟶ yOneSimRat L ℓ :=
  let _ : CharZero (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) :=
    charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  let _ : IsScalarTower ℚ ℂ (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ by simp
  let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 (by omega)
  have hstr : (forgetBaseEllObj specCtoQ (ellObjOfWeierstrass (tateCurveUpper1 L ℓ))).structureMap =
      (ellObjOfWeierstrassQ (tateCurveUpper1 L ℓ)).structureMap := by
    change Spec.map (CommRingCat.ofHom (algebraMap ℂ _)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ _))
    rw [← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro q
    exact (IsScalarTower.algebraMap_apply ℚ ℂ _ q).symm
  let jIso : ellObjOfWeierstrassQ (tateCurveUpper1 L ℓ) ⟶
      forgetBaseEllObj specCtoQ (ellObjOfWeierstrass (tateCurveUpper1 L ℓ)) :=
    { base := 𝟙 _
      base_structureMap := by rw [Category.id_comp, hstr]
      total := 𝟙 _
      isPullback := IsPullback.of_id_fst
      zero_total := by simp }
  jIso ≫ forgetBaseEllHom specCtoQ (tateCurveUpper1ToYOneSim hL hℓ) ≫
    yOneSimBaseChangeHom (ℓ := ℓ) (by omega)

private lemma tateCurveUpper1ToYOneSimRat_base {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] :
    let _ : CharZero (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) :=
      charZero_of_injective_algebraMap (algebraMap ℂ _).injective
    (tateCurveUpper1ToYOneSimRat hL hℓ).base =
      (tateCurveUpper1ToYOneSim hL hℓ).base ≫ (yOneSimBaseChangeHom (ℓ := ℓ) (by omega)).base := by
  intro _
  change 𝟙 _ ≫ (tateCurveUpper1ToYOneSim hL hℓ).base ≫
    (yOneSimBaseChangeHom (ℓ := ℓ) (by omega)).base = _
  rw [Category.id_comp]

private lemma tateCurveUpper1ToYOneSimRat_spec {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] :
    let _ : CharZero (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) :=
      charZero_of_injective_algebraMap (algebraMap ℂ _).injective
    let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 (by omega)
    EllipticCurveGeom.pointsPullback (tateCurveUpper1ToYOneSimRat hL hℓ).isPullback
        (tateCurveUpper1ToYOneSimRat hL hℓ).zero_total (yOneSimRatUniversalQ L ℓ) =
      affineSection (tateCurveUpper1 L ℓ) (nonsingular_xQFunc_yQFunc (by omega) hℓ).1 ∧
    EllipticCurveGeom.pointsPullback
        ((tateCurveUpper1ToYOneSimRat hL hℓ ≫ yOneSimRatForget L ℓ) ≫
          EllObj.yOneι specQ L).isPullback
        ((tateCurveUpper1ToYOneSimRat hL hℓ ≫ yOneSimRatForget L ℓ) ≫
          EllObj.yOneι specQ L).zero_total (EllObj.universalTatePoint specQ) =
      affineSection (tateCurveUpper1 L ℓ)
        (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega)).1 := by
  intro _ _
  have hstr : (forgetBaseEllObj specCtoQ (ellObjOfWeierstrass (tateCurveUpper1 L ℓ))).structureMap =
      (ellObjOfWeierstrassQ (tateCurveUpper1 L ℓ)).structureMap := by
    change Spec.map (CommRingCat.ofHom (algebraMap ℂ _)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ _))
    rw [← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro q
    have _ : IsScalarTower ℚ ℂ (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) :=
      IsScalarTower.of_algebraMap_eq fun r ↦ by simp
    exact (IsScalarTower.algebraMap_apply ℚ ℂ _ q).symm
  let jIso : ellObjOfWeierstrassQ (tateCurveUpper1 L ℓ) ⟶
      forgetBaseEllObj specCtoQ (ellObjOfWeierstrass (tateCurveUpper1 L ℓ)) :=
    { base := 𝟙 _
      base_structureMap := by rw [Category.id_comp, hstr]
      total := 𝟙 _
      isPullback := IsPullback.of_id_fst
      zero_total := by simp }
  have hdef : tateCurveUpper1ToYOneSimRat hL hℓ =
      jIso ≫ forgetBaseEllHom specCtoQ (tateCurveUpper1ToYOneSim hL hℓ) ≫
        yOneSimBaseChangeHom (ℓ := ℓ) (by omega) := rfl
  have hpb_j : ∀ (P : 𝟙_ (Over (ellObjOfWeierstrassQ (tateCurveUpper1 L ℓ)).base) ⟶
      Over.mk (ellObjOfWeierstrassQ (tateCurveUpper1 L ℓ)).curve.structureMap),
      EllipticCurveGeom.pointsPullback jIso.isPullback jIso.zero_total P = P := fun P ↦ by
    symm; rw [EllipticCurveGeom.eq_pointsPullback_iff]; simp [jIso]
  constructor
  · have hpbQ : EllipticCurveGeom.pointsPullback
          (forgetBaseEllHom specCtoQ (tateCurveUpper1ToYOneSim hL hℓ)).isPullback
          (forgetBaseEllHom specCtoQ (tateCurveUpper1ToYOneSim hL hℓ)).zero_total
          (yOneSimUniversalQ L ℓ) =
        affineSection (tateCurveUpper1 L ℓ) (nonsingular_xQFunc_yQFunc (by omega) hℓ).1 :=
      (tateCurveUpper1ToYOneSim_spec hL hℓ).1
    refine (pointsPullback_comp_ellObjQ jIso _ _).trans ?_
    refine (congrArg _ (pointsPullback_comp_ellObjQ _ _ _)).trans ?_
    refine (congrArg (fun p ↦ EllipticCurveGeom.pointsPullback jIso.isPullback jIso.zero_total
      (EllipticCurveGeom.pointsPullback _ _ p))
      (yOneSimBaseChangeHom_spec (ℓ := ℓ) (by omega)).1).trans ?_
    exact (congrArg _ hpbQ).trans (hpb_j _)
  · have hcongr : ∀ {f₁ f₂ : ellObjOfWeierstrassQ (tateCurveUpper1 L ℓ) ⟶
          EllObj.universalTate specQ} (_ : f₁ = f₂),
        EllipticCurveGeom.pointsPullback f₁.isPullback f₁.zero_total
            (EllObj.universalTatePoint specQ) =
          EllipticCurveGeom.pointsPullback f₂.isPullback f₂.zero_total
            (EllObj.universalTatePoint specQ) := by rintro _ _ rfl; rfl
    have hassoc : (tateCurveUpper1ToYOneSimRat hL hℓ ≫ yOneSimRatForget L ℓ) ≫
          EllObj.yOneι specQ L =
        jIso ≫ forgetBaseEllHom specCtoQ (tateCurveUpper1ToYOneSim hL hℓ) ≫
          (yOneSimBaseChangeHom (ℓ := ℓ) (by omega) ≫ yOneSimRatForget L ℓ ≫
            EllObj.yOneι specQ L) := by
      rw [hdef]; simp only [Category.assoc]
    have hpb1 : EllipticCurveGeom.pointsPullback
          (forgetBaseEllHom specCtoQ (tateCurveUpper1ToYOneSim hL hℓ)).isPullback
          (forgetBaseEllHom specCtoQ (tateCurveUpper1ToYOneSim hL hℓ)).zero_total
          (yOneSimUniversalP L ℓ) =
        affineSection (tateCurveUpper1 L ℓ)
          (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega)).1 := by
      change EllipticCurveGeom.pointsPullback (tateCurveUpper1ToYOneSim hL hℓ).isPullback
          (tateCurveUpper1ToYOneSim hL hℓ).zero_total (yOneSimUniversalP L ℓ) = _
      rw [← pointsPullback_yOneSimForget_yOneι (by omega), ← pointsPullback_comp_ellObj]
      exact (tateCurveUpper1ToYOneSim_spec hL hℓ).2
    refine (hcongr hassoc).trans ?_
    refine (pointsPullback_comp_ellObjQ jIso _ _).trans ?_
    refine (congrArg _ (pointsPullback_comp_ellObjQ _ _ _)).trans ?_
    refine (congrArg (fun p ↦ EllipticCurveGeom.pointsPullback jIso.isPullback jIso.zero_total
      (EllipticCurveGeom.pointsPullback _ _ p))
      (yOneSimBaseChangeHom_spec (ℓ := ℓ) (by omega)).2).trans ?_
    exact (congrArg _ hpb1).trans (hpb_j _)

private theorem exists_simRat_Q_point {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1SimRatCoordRing L ℓ) := isDomain_y1SimRatCoordRing hL hℓ hcop
    let _ := charZeroX1Upper1 L ℓ
    let K_simQ := FractionRing (Y1SimRatCoordRing L ℓ)
    ∀ [DecidableEq K_simQ],
    let W_simQ : WeierstrassCurve K_simQ := tateNormalForm
      (algebraMap (Y1SimRatCoordRing L ℓ) K_simQ (yOneSimRatForgetCoord L ℓ (y1RatUniversalA L)))
      (algebraMap (Y1SimRatCoordRing L ℓ) K_simQ (yOneSimRatForgetCoord L ℓ (y1RatUniversalB L)))
    ∃ (xQs yQs : K_simQ) (hnsQs : W_simQ.toAffine.Nonsingular xQs yQs),
      addOrderOf (Affine.Point.some xQs yQs hnsQs : W_simQ.toAffine.Point) = ℓ ∧
      yOneSimRatFuncToMeromorphicX1Upper1 hL hℓ hcop xQs =
        xQFunc (L := L) (ℓ := ℓ) (by omega) hℓ.two_le ∧
      yOneSimRatFuncToMeromorphicX1Upper1 hL hℓ hcop yQs =
        yQFunc (L := L) (ℓ := ℓ) (by omega) hℓ.two_le := by
  intro _ _ K_simQ _ W_simQ
  let _ := scalarTowerQX1Upper1 L ℓ
  let φ₁F_Q := yOneSimRatFuncToMeromorphicX1Upper1 hL hℓ hcop
  let a_sim : K_simQ :=
    algebraMap (Y1SimRatCoordRing L ℓ) K_simQ (yOneSimRatForgetCoord L ℓ (y1RatUniversalA L))
  let b_sim : K_simQ :=
    algebraMap (Y1SimRatCoordRing L ℓ) K_simQ (yOneSimRatForgetCoord L ℓ (y1RatUniversalB L))
  have hW_map : W_simQ.map φ₁F_Q.toRingHom = tateCurveUpper1 L ℓ :=
    simRat_tateNormalForm_map hL hℓ hcop
  have hW_sim_ell : W_simQ.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]; intro h0
    have h1 : (tateCurveUpper1 L ℓ).Δ = 0 := by rw [← hW_map, map_Δ, h0, map_zero]
    exact (isElliptic_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega)).isUnit.ne_zero h1
  let ι_sim : Y1SimRatCoordRing L ℓ →ₐ[ℚ] K_simQ :=
    IsScalarTower.toAlgHom ℚ (Y1SimRatCoordRing L ℓ) K_simQ
  let g_sim : Spec (.of K_simQ) ⟶ (yOneSimRat L ℓ).base := specOfAlgHomQ ι_sim
  let ι₁ : Y1RatCoordRing L →ₐ[ℚ] K_simQ := ι_sim.comp (yOneSimRatForgetCoord L ℓ)
  have hg₁ : g_sim ≫ (yOneSimRatForget L ℓ).base = specOfAlgHomQ ι₁ :=
    specOfAlgHomQ_comp_yOneSimRatForget ι_sim
  let φ_sim : ULift.{0} UniversalTate.Ring →+* K_simQ :=
    ι₁.toRingHom.comp (((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
      ((EllObj.yOneι specQ L).base ≫ prod.snd).appTop).hom)
  have hsim_tate : specOfAlgHomQ ι₁ ≫ (EllObj.yOneι specQ L).base ≫ prod.snd =
      Spec.map (CommRingCat.ofHom φ_sim) :=
    RationalBaseModel.specOfAlgHomQ_comp_yOneι_snd ι₁
  have hWsim_map : UniversalTate.curveULift.{0}.map φ_sim = W_simQ :=
    RationalBaseModel.map_universalTate_curveULift_yOneQ ι₁
  let k_sim_yOne : ellObjOfWeierstrassQ W_simQ ⟶ EllObj.yOne specQ L := by
    have htot : (RationalVeluBase.toUniversalTateOfTateQ hW_sim_ell).base =
        specOfAlgHomQ ι₁ ≫ (EllObj.yOneι specQ L).base := by
      apply prod.hom_ext
      · rw [Category.assoc, ← EllObj.yOne_structureMap,
          specOfAlgHomQ_comp (y1RatCoordRing_algebraMap_eq L) ι₁]
        exact (RationalVeluBase.toUniversalTateOfTateQ hW_sim_ell).base_structureMap
      · rw [RationalVeluBase.toUniversalTateOfTateQ_base_snd, Category.assoc, hsim_tate]
        congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro x
        have hlift := UniversalTate.eq_lift hW_sim_ell.isUnit (f := φ_sim.comp
          (ULift.ringEquiv.symm : UniversalTate.Ring ≃+* ULift.{0} UniversalTate.Ring).toRingHom)
          (by rw [← map_map, ← UniversalTate.curveULift_eq, hWsim_map])
        exact congrArg (fun ρ : UniversalTate.Ring →+* K_simQ ↦ ρ x.down) hlift.symm
    exact EllObj.Hom.lift (EllObj.yOneι specQ L)
      (RationalVeluBase.toUniversalTateOfTateQ hW_sim_ell) (specOfAlgHomQ ι₁) htot.symm
  let k_simQ : ellObjOfWeierstrassQ W_simQ ⟶ yOneSimRat L ℓ :=
    EllObj.Hom.lift (yOneSimRatForget L ℓ) k_sim_yOne g_sim (by
      rw [EllObj.Hom.lift_base]; exact hg₁)
  let Q_sim : W_simQ.toAffine.Point :=
    (W_simQ.toEllipticCurveGeomPointsMulEquiv
      (EllipticCurveGeom.pointsPullback k_simQ.isPullback k_simQ.zero_total
        (yOneSimRatUniversalQ L ℓ))).toAdd
  have hordQ_sim : addOrderOf Q_sim = ℓ := by
    have hnaive := (isOfNaiveExactOrder_yOneSimRatUniversalQ L ℓ).pointsPullback
      k_simQ.isPullback k_simQ.zero_total
    rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq,
      ← orderOf_injective W_simQ.toEllipticCurveGeomPointsMulEquiv.toMonoidHom
        W_simQ.toEllipticCurveGeomPointsMulEquiv.injective] at hnaive
    rw [show W_simQ.toEllipticCurveGeomPointsMulEquiv.toMonoidHom _ = .ofAdd Q_sim from rfl,
      orderOf_ofAdd_eq_addOrderOf] at hnaive
    exact hnaive
  let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 (by omega)
  let tateQ : ellObjOfWeierstrassQ (tateCurveUpper1 L ℓ) ⟶ yOneSimRat L ℓ :=
    tateCurveUpper1ToYOneSimRat hL hℓ.two_le
  have hcomp_sim : ellObjOfWeierstrassEqQ hW_map ≫ ellObjMapOfAlgHomQ W_simQ φ₁F_Q ≫ k_simQ =
      tateQ := by
    have hbase_eq : (ellObjOfWeierstrassEqQ hW_map ≫ ellObjMapOfAlgHomQ W_simQ φ₁F_Q ≫ k_simQ).base
        = tateQ.base := by
      have h1 : (ellObjOfWeierstrassEqQ hW_map ≫ ellObjMapOfAlgHomQ W_simQ φ₁F_Q ≫ k_simQ).base =
          Spec.map (CommRingCat.ofHom φ₁F_Q.toRingHom) ≫ g_sim := by
        rw [EllObj.comp_base, EllObj.comp_base]
        change 𝟙 _ ≫ Spec.map (CommRingCat.ofHom φ₁F_Q.toRingHom) ≫ k_simQ.base = _
        rw [Category.id_comp]
        dsimp only [k_simQ]
        rw [EllObj.Hom.lift_base]
      rw [h1, tateCurveUpper1ToYOneSimRat_base]
      exact simRat_base_eq hL hℓ hcop
    refine EllObj.hom_ext_of_comp (yOneSimRatForget L ℓ) ?_ hbase_eq
    refine (EllObj.existsUnique_hom_yOne (B := specQ) (N := L)
      (X := ellObjOfWeierstrassQ (tateCurveUpper1 L ℓ)) (by omega)
      (tateCurveUpper1_isOfNaiveExactOrder_P (by omega))).unique ?_
      (tateCurveUpper1ToYOneSimRat_spec hL hℓ.two_le).2
    have hcongr : ∀ {f₁ f₂ : ellObjOfWeierstrassQ (tateCurveUpper1 L ℓ) ⟶
          EllObj.universalTate specQ} (_ : f₁ = f₂),
        EllipticCurveGeom.pointsPullback f₁.isPullback f₁.zero_total
            (EllObj.universalTatePoint specQ) =
          EllipticCurveGeom.pointsPullback f₂.isPullback f₂.zero_total
            (EllObj.universalTatePoint specQ) := by rintro _ _ rfl; rfl
    have hpb_k_sim : EllipticCurveGeom.pointsPullback
          (k_simQ ≫ yOneSimRatForget L ℓ ≫ EllObj.yOneι specQ L).isPullback
          (k_simQ ≫ yOneSimRatForget L ℓ ≫ EllObj.yOneι specQ L).zero_total
          (EllObj.universalTatePoint specQ) =
        affineSection W_simQ (equation_tateNormalForm_zero a_sim b_sim) := by
      have hcongrK : ∀ {f₁ f₂ : ellObjOfWeierstrassQ W_simQ ⟶ EllObj.universalTate specQ}
          (_ : f₁ = f₂),
          EllipticCurveGeom.pointsPullback f₁.isPullback f₁.zero_total
              (EllObj.universalTatePoint specQ) =
            EllipticCurveGeom.pointsPullback f₂.isPullback f₂.zero_total
              (EllObj.universalTatePoint specQ) := by rintro _ _ rfl; rfl
      rw [hcongrK (show k_simQ ≫ yOneSimRatForget L ℓ ≫ EllObj.yOneι specQ L =
          RationalVeluBase.toUniversalTateOfTateQ hW_sim_ell by
          rw [← Category.assoc, EllObj.Hom.lift_comp, EllObj.Hom.lift_comp]),
        RationalVeluBase.pointsPullback_toUniversalTateOfTateQ]
    refine (hcongr (show ((ellObjOfWeierstrassEqQ hW_map ≫
            ellObjMapOfAlgHomQ W_simQ φ₁F_Q ≫ k_simQ) ≫ yOneSimRatForget L ℓ) ≫
          EllObj.yOneι specQ L =
        ellObjOfWeierstrassEqQ hW_map ≫ ellObjMapOfAlgHomQ W_simQ φ₁F_Q ≫
          (k_simQ ≫ yOneSimRatForget L ℓ ≫ EllObj.yOneι specQ L) by
          rw [Category.assoc, Category.assoc, Category.assoc])).trans ?_
    exact pointsPullback_comp_map_eq_affineSectionQ W_simQ φ₁F_Q hW_map
      (k_simQ ≫ yOneSimRatForget L ℓ ≫ EllObj.yOneι specQ L) (EllObj.universalTatePoint specQ)
      (map_zero φ₁F_Q) (map_zero φ₁F_Q) (equation_tateNormalForm_zero a_sim b_sim)
      (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega)).1 hpb_k_sim
  have hQ_sim_ne0 : Q_sim ≠ 0 := by
    intro h0; rw [h0, addOrderOf_zero] at hordQ_sim; have := hℓ.two_le; omega
  obtain ⟨xQs, yQs, hnsQs, hQs_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero hQ_sim_ne0
  have hQ_sim_map : φ₁F_Q xQs = xQFunc (L := L) (ℓ := ℓ) (by omega) hℓ.two_le ∧
      φ₁F_Q yQs = yQFunc (L := L) (ℓ := ℓ) (by omega) hℓ.two_le := by
    have hsec_sim : EllipticCurveGeom.pointsPullback k_simQ.isPullback k_simQ.zero_total
        (yOneSimRatUniversalQ L ℓ) = affineSection W_simQ hnsQs.1 :=
      W_simQ.toEllipticCurveGeomPointsMulEquiv.injective (Multiplicative.toAdd.injective (by
        rw [toAdd_toEllipticCurveGeomPointsMulEquiv_affineSection]; exact hQs_eq))
    have hpb := congrArg (fun k : ellObjOfWeierstrassQ (tateCurveUpper1 L ℓ) ⟶ yOneSimRat L ℓ ↦
      EllipticCurveGeom.pointsPullback k.isPullback k.zero_total (yOneSimRatUniversalQ L ℓ))
      hcomp_sim
    have hEq_mapped : (tateCurveUpper1 L ℓ).toAffine.Equation (φ₁F_Q xQs) (φ₁F_Q yQs) :=
      equation_of_map_eq φ₁F_Q hW_map hnsQs.1
    rw [pointsPullback_comp_map_eq_affineSectionQ W_simQ φ₁F_Q hW_map k_simQ
        (yOneSimRatUniversalQ L ℓ) rfl rfl hnsQs.1 hEq_mapped hsec_sim,
      (tateCurveUpper1ToYOneSimRat_spec hL hℓ.two_le).1] at hpb
    have hleft := congrArg Over.Hom.left hpb
    rw [affineSection_left, affineSection_left, cancel_mono] at hleft
    exact (projModelAffinePoint_inj _).mp hleft
  exact ⟨xQs, yQs, hnsQs, hQs_eq ▸ hordQ_sim, hQ_sim_map.1, hQ_sim_map.2⟩

private theorem descent_y1SimRat_to_y1EllRat {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1SimRatCoordRing L ℓ) := isDomain_y1SimRatCoordRing hL hℓ hcop
    let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
    let _ : IsDomain (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le) :=
      isDomain_complex_tensorProduct_y1EllRat hL hℓ hcop
    let _ := charZeroX1Upper1 L ℓ
    ∀ (z₀ : FractionRing (Y1SimRatCoordRing L ℓ))
      (y : RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)),
      yOneSimRatFuncToMeromorphicX1Upper1 hL hℓ hcop z₀ = comapUpper1ToUpper0 L ℓ y →
      ∃ b : Y1EllRatFunctionField hL hℓ.two_le,
        y1EllRatComplexEquiv hL hℓ hcop
          (algebraMap (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le)
            (FractionRing (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le)) ((1 : ℂ) ⊗ₜ[ℚ] b)) = y := by
  intro _ _ _ _ z₀ y hzy
  let _ := scalarTowerQX1Upper1 L ℓ
  let φ₁F_Q := yOneSimRatFuncToMeromorphicX1Upper1 hL hℓ hcop
  let K_simQ := FractionRing (Y1SimRatCoordRing L ℓ)
  let _ : IsDomain (Y1EllRatCoordSubalg hL hℓ.two_le) :=
    (y1EllRatCoordRingEquivSubalg hL hℓ.two_le).symm.injective.isDomain _
  have hφ₁F_alg := yOneSimRatFuncToMeromorphicX1Upper1_algebraMap hL hℓ hcop
  have hmaps_incl : nonZeroDivisors (Y1EllRatCoordSubalg hL hℓ.two_le) ≤
      Submonoid.comap (Y1EllRatCoordSubalg hL hℓ.two_le).val.toRingHom
        (nonZeroDivisors (Y1SimRatCoordRing L ℓ)) :=
    fun x hx ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      nonZeroDivisors.ne_zero hx (Subtype.ext (by simpa using h0))
  have hmaps_val : nonZeroDivisors (Y1EllRatCoordRing hL hℓ.two_le) ≤
      Submonoid.comap (y1EllRatCoordRingVal hL hℓ.two_le).toRingHom
        (nonZeroDivisors (Y1SimRatCoordRing L ℓ)) :=
    fun x hx ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      nonZeroDivisors.ne_zero hx
        (y1EllRatCoordRingVal_injective hL hℓ.two_le (h0.trans (map_zero _).symm))
  obtain ⟨bSub, hbSub⟩ :=
    exists_eq_fractionRing_fixedPoints_rat (yOneSimRatDeckAction hL hℓ.two_le)
    (Y1EllRatCoordSubalg hL hℓ.two_le)
    (fun x ↦ by simp only [mem_Y1EllRatCoordSubalg, yOneSimRatDeckAction_apply]) (a := z₀) (by
      intro c
      apply φ₁F_Q.toRingHom.injective
      have hmaps_c : nonZeroDivisors (Y1SimRatCoordRing L ℓ) ≤
          Submonoid.comap (yOneSimRatDeckAction hL hℓ.two_le c).toRingHom
            (nonZeroDivisors (Y1SimRatCoordRing L ℓ)) :=
        fun _ hr ↦ mem_nonZeroDivisors_of_ne_zero
          ((map_ne_zero_iff _ (yOneSimRatDeckAction hL hℓ.two_le c).injective).mpr
            (nonZeroDivisors.ne_zero hr))
      have heq_map : ∀ w : K_simQ,
          φ₁F_Q (IsLocalization.map (M := nonZeroDivisors (Y1SimRatCoordRing L ℓ))
            (T := nonZeroDivisors (Y1SimRatCoordRing L ℓ)) K_simQ
            (yOneSimRatDeckAction hL hℓ.two_le c).toRingHom hmaps_c w) =
            upper1DeckAut hcop c (φ₁F_Q w) := by
        have hring : φ₁F_Q.toRingHom.comp
              (IsLocalization.map (M := nonZeroDivisors (Y1SimRatCoordRing L ℓ))
              (T := nonZeroDivisors (Y1SimRatCoordRing L ℓ)) K_simQ
              (yOneSimRatDeckAction hL hℓ.two_le c).toRingHom hmaps_c) =
            (upper1DeckAut hcop c).toAlgHom.toRingHom.comp φ₁F_Q.toRingHom := by
          apply IsLocalization.ringHom_ext (nonZeroDivisors (Y1SimRatCoordRing L ℓ))
          refine RingHom.ext fun r ↦ ?_
          change φ₁F_Q (IsLocalization.map _ _ hmaps_c (algebraMap _ _ r)) =
            upper1DeckAut hcop c (φ₁F_Q (algebraMap _ _ r))
          rw [IsLocalization.map_eq, hφ₁F_alg, hφ₁F_alg,
            yOneSimRatCoordToMeromorphicX1Upper1_apply,
            yOneSimRatCoordToMeromorphicX1Upper1_apply]
          have hact : ((yOneSimRatDeckAction hL hℓ.two_le c).toRingHom) r =
              yOneSimRatDeckAut hL hℓ.two_le c r := by
            rw [yOneSimRatDeckAction_apply]; rfl
          rw [hact, y1SimRatBaseChangeCoordEquiv_deckAut,
            yOneSimCoordToMeromorphicX1Upper1_deckAut]
        exact fun w ↦ congrArg (fun ρ : K_simQ →+* _ ↦ ρ w) hring
      change φ₁F_Q _ = φ₁F_Q _
      rw [heq_map, hzy, upper1DeckAut_comapUpper1ToUpper0 hcop c y])
  let eFrac : FractionRing (Y1EllRatCoordSubalg hL hℓ.two_le) ≃+*
      Y1EllRatFunctionField hL hℓ.two_le :=
    IsFractionRing.ringEquivOfRingEquiv
      (y1EllRatCoordRingEquivSubalg hL hℓ.two_le).symm.toRingEquiv
  have hmap_eq : IsLocalization.map (M := nonZeroDivisors (Y1EllRatCoordRing hL hℓ.two_le))
      (T := nonZeroDivisors (Y1SimRatCoordRing L ℓ)) K_simQ
      (y1EllRatCoordRingVal hL hℓ.two_le).toRingHom hmaps_val (eFrac bSub) = z₀ := by
    rw [← hbSub]
    have hcomp_eq : (IsLocalization.map (M := nonZeroDivisors (Y1EllRatCoordRing hL hℓ.two_le))
          (T := nonZeroDivisors (Y1SimRatCoordRing L ℓ)) K_simQ
          (y1EllRatCoordRingVal hL hℓ.two_le).toRingHom hmaps_val).comp eFrac.toRingHom =
        IsLocalization.map (M := nonZeroDivisors (Y1EllRatCoordSubalg hL hℓ.two_le))
          (T := nonZeroDivisors (Y1SimRatCoordRing L ℓ)) K_simQ
          (Y1EllRatCoordSubalg hL hℓ.two_le).val.toRingHom hmaps_incl := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (Y1EllRatCoordSubalg hL hℓ.two_le))
      refine RingHom.ext fun r ↦ ?_
      simp only [RingHom.comp_apply]
      have he : eFrac.toRingHom (algebraMap (Y1EllRatCoordSubalg hL hℓ.two_le) _ r) =
          algebraMap (Y1EllRatCoordRing hL hℓ.two_le) (Y1EllRatFunctionField hL hℓ.two_le)
            ((y1EllRatCoordRingEquivSubalg hL hℓ.two_le).symm r) :=
        IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r
      rw [he, IsLocalization.map_eq, IsLocalization.map_eq]
      congr 1
    exact congrArg (fun ρ : FractionRing (Y1EllRatCoordSubalg hL hℓ.two_le) →+* K_simQ ↦ ρ bSub)
      hcomp_eq
  have _ : CharZero (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
    charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have _ : IsScalarTower ℚ ℂ (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ by simp
  have hcomp_incl (w : Y1EllRatFunctionField hL hℓ.two_le) :
      comapUpper1ToUpper0 L ℓ (y1EllRatComplexEquiv hL hℓ hcop
          (algebraMap (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le)
            (FractionRing (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le)) ((1 : ℂ) ⊗ₜ[ℚ] w))) =
        φ₁F_Q (IsLocalization.map (M := nonZeroDivisors (Y1EllRatCoordRing hL hℓ.two_le))
          (T := nonZeroDivisors (Y1SimRatCoordRing L ℓ)) K_simQ
          (y1EllRatCoordRingVal hL hℓ.two_le).toRingHom hmaps_val w) := by
    let lhs : Y1EllRatFunctionField hL hℓ.two_le →+*
        RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) :=
      (comapUpper1ToUpper0 L ℓ).toRingHom.comp
        ((y1EllRatComplexEquiv hL hℓ hcop).toAlgHom.toRingHom.comp
          ((algebraMap (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le)
            (FractionRing (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le))).comp
            (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ)
              (B := Y1EllRatFunctionField hL hℓ.two_le)).toRingHom))
    let rhs : Y1EllRatFunctionField hL hℓ.two_le →+*
        RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) :=
      φ₁F_Q.toRingHom.comp (IsLocalization.map
        (M := nonZeroDivisors (Y1EllRatCoordRing hL hℓ.two_le))
        (T := nonZeroDivisors (Y1SimRatCoordRing L ℓ)) K_simQ
        (y1EllRatCoordRingVal hL hℓ.two_le).toRingHom hmaps_val)
    have hring : lhs = rhs := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (Y1EllRatCoordRing hL hℓ.two_le))
      refine RingHom.ext fun r ↦ ?_
      change comapUpper1ToUpper0 L ℓ (y1EllRatComplexEquiv hL hℓ hcop
          (algebraMap (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le)
            (FractionRing (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le))
            ((1 : ℂ) ⊗ₜ[ℚ] algebraMap (Y1EllRatCoordRing hL hℓ.two_le)
              (Y1EllRatFunctionField hL hℓ.two_le) r))) =
        φ₁F_Q (IsLocalization.map _ _ hmaps_val (algebraMap _ _ r))
      rw [y1EllRatComplexEquiv_algebraMap_tmul,
        comapUpper1ToUpper0_y1EllCoordRingToMeromorphicX1Upper0,
        y1EllRatBaseChangeCoordEquiv_tmul, IsLocalization.map_eq, hφ₁F_alg]; rfl
    exact congrArg (fun ρ : Y1EllRatFunctionField hL hℓ.two_le →+* _ ↦ ρ w) hring
  refine ⟨eFrac bSub, comapUpper1ToUpper0_injective L ℓ ?_⟩
  rw [hcomp_incl, hmap_eq, hzy]

private theorem exists_veluQuotient_in_Y1EllRatFunctionField {L ℓ : ℕ} (hL : 5 ≤ L)
    (hℓ : Nat.Prime ℓ) [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
    let _ : IsDomain (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le) :=
      isDomain_complex_tensorProduct_y1EllRat hL hℓ hcop
    ∃ a₀ b₀ : Y1EllRatFunctionField hL hℓ.two_le,
      y1EllRatComplexEquiv hL hℓ hcop
          (algebraMap (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le)
            (FractionRing (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le)) ((1 : ℂ) ⊗ₜ[ℚ] a₀)) =
        heckeComap₂ hcop (tateA L) ∧
      y1EllRatComplexEquiv hL hℓ hcop
          (algebraMap (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le)
            (FractionRing (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le)) ((1 : ℂ) ⊗ₜ[ℚ] b₀)) =
        heckeComap₂ hcop (tateB L) := by
  classical
  intro _ _
  let _ : IsDomain (Y1SimRatCoordRing L ℓ) := isDomain_y1SimRatCoordRing hL hℓ hcop
  let _ := charZeroX1Upper1 L ℓ
  let _ := scalarTowerQX1Upper1 L ℓ
  let K_simQ := FractionRing (Y1SimRatCoordRing L ℓ)
  let φ₁F_Q := yOneSimRatFuncToMeromorphicX1Upper1 hL hℓ hcop
  let a_sim : K_simQ :=
    algebraMap (Y1SimRatCoordRing L ℓ) K_simQ (yOneSimRatForgetCoord L ℓ (y1RatUniversalA L))
  let b_sim : K_simQ :=
    algebraMap (Y1SimRatCoordRing L ℓ) K_simQ (yOneSimRatForgetCoord L ℓ (y1RatUniversalB L))
  let W_simQ : WeierstrassCurve K_simQ := tateNormalForm a_sim b_sim
  have hW_map : W_simQ.map φ₁F_Q.toRingHom = tateCurveUpper1 L ℓ :=
    simRat_tateNormalForm_map hL hℓ hcop
  have hW_sim_ell : W_simQ.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]; intro h0
    have h1 : (tateCurveUpper1 L ℓ).Δ = 0 := by rw [← hW_map, map_Δ, h0, map_zero]
    exact (isElliptic_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega)).isUnit.ne_zero h1
  have hb_sim : b_sim ≠ 0 := (isUnit_of_isUnit_tateNormalForm_Δ hW_sim_ell.isUnit).ne_zero
  obtain ⟨xQs, yQs, hnsQs, hordQ_sim, hxQs_map, hyQs_map⟩ := exists_simRat_Q_point hL hℓ hcop
  let Q_sim : W_simQ.toAffine.Point := .some xQs yQs hnsQs
  let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 (by omega)
  have hnot_sim (r : ℕ) (hr0 : 0 < r) (hrL : r < L) :
      Affine.Point.equivBaseChangeSelf W_simQ.toAffine
        (r • (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero a_sim hb_sim) :
          W_simQ.toAffine.Point)) ∉
        AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W_simQ.toAffine Q_sim) := by
    rintro ⟨m, hm⟩
    dsimp only at hm
    apply nsmul_meromorphicPointP_notMem_upper1Kernel hL hℓ.two_le hcop hr0 hrL
    rw [upper1KernelSubgroup_eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨m, ?_⟩
    have h1 : m • Q_sim = r • (Affine.Point.some 0 0
        (nonsingular_tateNormalForm_zero a_sim hb_sim) : W_simQ.toAffine.Point) :=
      (Affine.Point.equivBaseChangeSelf W_simQ.toAffine).injective (by rw [map_zsmul]; exact hm)
    have h2 := congrArg (RationalVeluBase.mapAlongHom φ₁F_Q.toRingHom W_simQ) h1
    rw [map_zsmul, map_nsmul] at h2
    have htr : ∀ {W₁ W₂ : WeierstrassCurve (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ))}
        [W₁.IsElliptic] [W₂.IsElliptic] (_h : W₁ = W₂)
        {x₁ y₁ x₂ y₂ : RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)}
        (h1 : W₁.toAffine.Nonsingular x₁ y₁) (h2 : W₂.toAffine.Nonsingular x₂ y₂)
        (_hx : x₁ = x₂) (_hy : y₁ = y₂)
        {p1 : W₁.toAffine.Nonsingular 0 0} {p2 : W₂.toAffine.Nonsingular 0 0},
        m • (Affine.Point.some x₁ y₁ h1 : W₁.toAffine.Point) =
          r • (Affine.Point.some 0 0 p1 : W₁.toAffine.Point) →
        m • Affine.Point.equivBaseChangeSelf W₂.toAffine (.some x₂ y₂ h2) =
          Affine.Point.equivBaseChangeSelf W₂.toAffine (r • .some 0 0 p2) := by
      rintro _ _ _ _ rfl _ _ _ _ _ _ rfl rfl _ _ heq; rw [← map_zsmul, heq]
    have hns0_map : (W_simQ.map φ₁F_Q.toRingHom).toAffine.Nonsingular 0 0 := by
      have h := (W_simQ.toAffine.map_nonsingular φ₁F_Q.toRingHom.injective 0 0).mpr
        (nonsingular_tateNormalForm_zero a_sim hb_sim)
      rwa [map_zero] at h
    have hbase' : m • (Affine.Point.some (φ₁F_Q xQs) (φ₁F_Q yQs)
          ((W_simQ.toAffine.map_nonsingular φ₁F_Q.toRingHom.injective xQs yQs).mpr hnsQs) :
            (W_simQ.map φ₁F_Q.toRingHom).toAffine.Point) =
        r • (Affine.Point.some 0 0 hns0_map : (W_simQ.map φ₁F_Q.toRingHom).toAffine.Point) := by
      have hq : RationalVeluBase.mapAlongHom φ₁F_Q.toRingHom W_simQ Q_sim =
          .some (φ₁F_Q xQs) (φ₁F_Q yQs)
            ((W_simQ.toAffine.map_nonsingular φ₁F_Q.toRingHom.injective xQs yQs).mpr hnsQs) :=
        Affine.Point.mapAlong_some φ₁F_Q.toRingHom φ₁F_Q.toRingHom.injective hnsQs
      have hp : RationalVeluBase.mapAlongHom φ₁F_Q.toRingHom W_simQ
          (.some 0 0 (nonsingular_tateNormalForm_zero a_sim hb_sim)) = .some 0 0 hns0_map := by
        rw [show RationalVeluBase.mapAlongHom φ₁F_Q.toRingHom W_simQ
            (.some 0 0 (nonsingular_tateNormalForm_zero a_sim hb_sim)) =
          .some (φ₁F_Q.toRingHom 0) (φ₁F_Q.toRingHom 0) _ from
            Affine.Point.mapAlong_some φ₁F_Q.toRingHom φ₁F_Q.toRingHom.injective _]
        simp [map_zero]
      rw [hq, hp] at h2; exact h2
    rw [meromorphicPointP_eq, meromorphicPointQ_eq]
    exact htr hW_map _ (nonsingular_xQFunc_yQFunc (by omega) hℓ.two_le) hxQs_map hyQs_map
      (p2 := nonsingular_zero_tateCurveUpper1 (by omega)) hbase'
  have hvelu_map := RationalVeluBase.veluCurve_tateNormalFormCoeffs_map φ₁F_Q.toRingHom W_simQ
    (nonsingular_tateNormalForm_zero a_sim hb_sim) Q_sim hℓ.two_le hordQ_sim
    (by simpa using hnot_sim 1 (by omega) (by omega))
    (hnot_sim 2 (by omega) (by omega)) (hnot_sim 3 (by omega) (by omega))
  let Φ_sim : AddSubgroup (W_simQ.toAffine⁄K_simQ).toAffine.Point :=
    AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W_simQ.toAffine Q_sim)
  have hfinΦ_sim : Finite Φ_sim :=
    RationalVeluBase.finite_zmultiples_of_addOrderOf hℓ.two_le
      (by rw [AddEquiv.addOrderOf_eq]; exact hordQ_sim)
  let _ : Fintype Φ_sim := Fintype.ofFinite Φ_sim
  let a_Q : K_simQ := (PointedWeierstrassCurve.tateNormalFormCoeffs
    ⟨Affine.veluCurve W_simQ.toAffine Φ_sim,
      .some (veluImageX W_simQ.toAffine Φ_sim
          (.some 0 0 (nonsingular_tateNormalForm_zero a_sim hb_sim)))
        (veluImageY W_simQ.toAffine Φ_sim
          (.some 0 0 (nonsingular_tateNormalForm_zero a_sim hb_sim)))
        (nonsingular_veluImage W_simQ.toAffine Φ_sim
          (nonsingular_tateNormalForm_zero a_sim hb_sim)
          (by simpa using hnot_sim 1 (by omega) (by omega)))⟩).1
  let b_Q : K_simQ := (PointedWeierstrassCurve.tateNormalFormCoeffs
    ⟨Affine.veluCurve W_simQ.toAffine Φ_sim,
      .some (veluImageX W_simQ.toAffine Φ_sim
          (.some 0 0 (nonsingular_tateNormalForm_zero a_sim hb_sim)))
        (veluImageY W_simQ.toAffine Φ_sim
          (.some 0 0 (nonsingular_tateNormalForm_zero a_sim hb_sim)))
        (nonsingular_veluImage W_simQ.toAffine Φ_sim
          (nonsingular_tateNormalForm_zero a_sim hb_sim)
          (by simpa using hnot_sim 1 (by omega) (by omega)))⟩).2
  have hAB_upper1 : φ₁F_Q a_Q = comapUpper1ToUpper0 L ℓ (heckeComap₂ hcop (tateA L)) ∧
      φ₁F_Q b_Q = comapUpper1ToUpper0 L ℓ (heckeComap₂ hcop (tateB L)) := by
    have hcoeff1 := tateNormalFormCoeffs_veluQuotient_upper1 hL hℓ hcop
    let Q_E : (W_simQ.map φ₁F_Q.toRingHom).toAffine.Point :=
      RationalVeluBase.mapAlongHom φ₁F_Q.toRingHom W_simQ Q_sim
    have hQeq_cast : Equiv.cast (congrArg (fun E : WeierstrassCurve _ ↦ E.toAffine.Point) hW_map)
        Q_E = meromorphicPointQ (L := L) (ℓ := ℓ) (by omega) hℓ.two_le := by
      have htrQ : ∀ {K : Type} [Field K] {W₁ W₂ : WeierstrassCurve K}
          (h : W₁ = W₂) {x₁ y₁ x₂ y₂ : K}
          (h1 : W₁.toAffine.Nonsingular x₁ y₁) (h2 : W₂.toAffine.Nonsingular x₂ y₂),
          x₁ = x₂ → y₁ = y₂ →
          Equiv.cast (congrArg (fun E : WeierstrassCurve K ↦ E.toAffine.Point) h)
            (.some x₁ y₁ h1) = .some x₂ y₂ h2 := by rintro _ _ _ _ rfl _ _ _ _ _ _ rfl rfl; rfl
      have hq : Q_E = .some (φ₁F_Q xQs) (φ₁F_Q yQs)
          ((W_simQ.toAffine.map_nonsingular φ₁F_Q.toRingHom.injective xQs yQs).mpr hnsQs) :=
        Affine.Point.mapAlong_some φ₁F_Q.toRingHom φ₁F_Q.toRingHom.injective hnsQs
      rw [hq, meromorphicPointQ_eq]
      exact htrQ hW_map _
        (nonsingular_xQFunc_yQFunc (L := L) (ℓ := ℓ) (by omega) hℓ.two_le) hxQs_map hyQs_map
    have hn2_E : Affine.Point.equivBaseChangeSelf (tateCurveUpper1 L ℓ).toAffine
        (.some 0 0 (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega))) ∉
        upper1KernelSubgroup (L := L) (ℓ := ℓ) (by omega) hℓ.two_le := by
      simpa [meromorphicPointP_eq] using
        nsmul_meromorphicPointP_notMem_upper1Kernel hL hℓ.two_le hcop (r := 1) (by omega) (by omega)
    have hn1_E : Affine.Point.equivBaseChangeSelf (W_simQ.map φ₁F_Q.toRingHom).toAffine
        (.some (φ₁F_Q.toRingHom 0) (φ₁F_Q.toRingHom 0)
          ((W_simQ.toAffine.map_nonsingular φ₁F_Q.toRingHom.injective 0 0).mpr
            (nonsingular_tateNormalForm_zero a_sim hb_sim))) ∉
        AddSubgroup.zmultiples
          (Affine.Point.equivBaseChangeSelf (W_simQ.map φ₁F_Q.toRingHom).toAffine Q_E) := by
      simpa only [one_nsmul] using RationalVeluBase.notMem_zmultiples_mapAlong φ₁F_Q.toRingHom
        W_simQ Q_sim (nonsingular_tateNormalForm_zero a_sim hb_sim) 1
        (by simpa using hnot_sim 1 (by omega) (by omega))
    refine ⟨?_, ?_⟩
    · refine hvelu_map.1.trans ((congrArg Prod.fst ?_).trans (congrArg Prod.fst hcoeff1))
      exact tateNormalFormCoeffs_veluCurve_congr hW_map hQeq_cast (map_zero φ₁F_Q.toRingHom)
        (map_zero φ₁F_Q.toRingHom) _ (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega))
        _ (upper1KernelSubgroup (L := L) (ℓ := ℓ) (by omega) hℓ.two_le)
        rfl (upper1KernelSubgroup_eq (L := L) (ℓ := ℓ) (by omega) hℓ.two_le) (hn1 := hn1_E) hn2_E
    · refine hvelu_map.2.trans ((congrArg Prod.snd ?_).trans (congrArg Prod.snd hcoeff1))
      exact tateNormalFormCoeffs_veluCurve_congr hW_map hQeq_cast (map_zero φ₁F_Q.toRingHom)
        (map_zero φ₁F_Q.toRingHom) _ (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega))
        _ (upper1KernelSubgroup (L := L) (ℓ := ℓ) (by omega) hℓ.two_le)
        rfl (upper1KernelSubgroup_eq (L := L) (ℓ := ℓ) (by omega) hℓ.two_le) (hn1 := hn1_E) hn2_E
  -- Descend `a_Q` and `b_Q` from `K_simQ` to `Y1EllRatFunctionField hL hℓ.two_le`
  obtain ⟨a₀, ha₀⟩ :=
    descent_y1SimRat_to_y1EllRat hL hℓ hcop a_Q (heckeComap₂ hcop (tateA L)) hAB_upper1.1
  obtain ⟨b₀, hb₀⟩ :=
    descent_y1SimRat_to_y1EllRat hL hℓ hcop b_Q (heckeComap₂ hcop (tateB L)) hAB_upper1.2
  exact ⟨a₀, b₀, ha₀, hb₀⟩

private lemma isOfNaiveExactOrder_zero_of_map_eq {E₀ F₁ F₂ : Type} [Field E₀] [Field F₁] [Field F₂]
    [DecidableEq F₁]
    {a₀ b₀ : E₀} {a₁ b₁ : F₁} {L : ℕ} (hL : 0 < L)
    (embE : E₀ →+* F₂) (ι₁ : F₁ →+* F₂)
    (hW₀_ell : (tateNormalForm a₀ b₀).IsElliptic)
    (hW_map : (tateNormalForm a₀ b₀).map embE = (tateNormalForm a₁ b₁).map ι₁)
    (hb₁ : b₁ ≠ 0)
    (hord₁ : addOrderOf (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero a₁ hb₁) :
      (tateNormalForm a₁ b₁).toAffine.Point) = L) :
    (tateNormalForm a₀ b₀).toEllipticCurveGeom.IsOfNaiveExactOrder
      (affineSection (tateNormalForm a₀ b₀) (equation_tateNormalForm_zero a₀ b₀)) L := by
  classical
  let W₀ := tateNormalForm a₀ b₀
  let W₁ := tateNormalForm a₁ b₁
  have hb₀ : b₀ ≠ 0 := (isUnit_of_isUnit_tateNormalForm_Δ hW₀_ell.isUnit).ne_zero
  have hord_P0 : addOrderOf (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero a₀ hb₀) :
      W₀.toAffine.Point) = L := by
    refine (addOrderOf_eq_iff hL).mpr ⟨?_, fun m hmL hm0 h0 ↦ ?_⟩
    · rw [← natCast_zsmul, ← WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero,
        ← WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero W₀
          (nonsingular_tateNormalForm_zero a₀ hb₀)]
      apply embE.injective
      have h := Polynomial.eval_map_apply (f := embE) (x := (0 : E₀)) (p := W₀.ΨSq (L : ℤ))
      rw [← WeierstrassCurve.map_ΨSq, hW_map, map_zero] at h
      rw [map_zero, ← h, WeierstrassCurve.map_ΨSq, ← map_zero ι₁, Polynomial.eval_map_apply]
      have hL0 : (W₁.ΨSq (L : ℤ)).eval 0 = 0 := by
        rw [WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero W₁
          (nonsingular_tateNormalForm_zero a₁ hb₁),
          WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero, natCast_zsmul]
        simpa [hord₁] using addOrderOf_nsmul_eq_zero
          (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero a₁ hb₁) : W₁.toAffine.Point)
      rw [hL0, map_zero]
    · rw [← natCast_zsmul, ← WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero,
        ← WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero W₀
          (nonsingular_tateNormalForm_zero a₀ hb₀)] at h0
      have hm1 : (W₁.ΨSq (m : ℤ)).eval 0 = 0 := by
        apply ι₁.injective
        have h := Polynomial.eval_map_apply (f := ι₁) (x := (0 : F₁)) (p := W₁.ΨSq (m : ℤ))
        rw [map_zero, ← h, ← WeierstrassCurve.map_ΨSq, ← hW_map, WeierstrassCurve.map_ΨSq,
          map_zero, ← map_zero embE, Polynomial.eval_map_apply, h0, map_zero]
      rw [WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero W₁
        (nonsingular_tateNormalForm_zero a₁ hb₁),
        WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero, natCast_zsmul] at hm1
      exact nsmul_ne_zero_of_lt_addOrderOf hm0.ne' (by rw [hord₁]; exact hmL) hm1
  rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq,
    ← orderOf_injective W₀.toEllipticCurveGeomPointsMulEquiv.toMonoidHom
      W₀.toEllipticCurveGeomPointsMulEquiv.injective]
  have he := toAdd_toEllipticCurveGeomPointsMulEquiv_affineSection W₀
    (nonsingular_tateNormalForm_zero a₀ hb₀)
  rw [show W₀.toEllipticCurveGeomPointsMulEquiv.toMonoidHom _ = .ofAdd _ from
    Multiplicative.toAdd.injective he, orderOf_ofAdd_eq_addOrderOf]
  exact hord_P0

private theorem exists_y1RatHeckeComap₂_coord {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    let _ : IsDomain (ℂ ⊗[ℚ] Y1RatFunctionField L) := isDomain_complex_tensorProduct_y1Rat hL
    let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
    let _ : IsDomain (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le) :=
      isDomain_complex_tensorProduct_y1EllRat hL hℓ hcop
    ∃ g₂ : Y1RatCoordRing L →ₐ[ℚ] Y1EllRatFunctionField hL hℓ.two_le,
      Function.Injective g₂ ∧
      ∀ a : Y1RatCoordRing L,
        y1EllRatComplexEquiv hL hℓ hcop
            (algebraMap (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le)
              (FractionRing (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le)) ((1 : ℂ) ⊗ₜ[ℚ] g₂ a)) =
          heckeComap₂ hcop (y1RatComplexEquiv hL
            (algebraMap (ℂ ⊗[ℚ] Y1RatFunctionField L)
              (FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L))
              ((1 : ℂ) ⊗ₜ[ℚ] algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L) a))) := by
  classical
  intro _ _ _ _
  let E₀ := Y1EllRatFunctionField hL hℓ.two_le
  have _ : CharZero (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
    charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have _ : IsScalarTower ℚ ℂ (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ by simp
  have _ : CharZero (RiemannSurface.MeromorphicFunction (X1 L)) :=
    charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have _ : IsScalarTower ℚ ℂ (RiemannSurface.MeromorphicFunction (X1 L)) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ by simp
  let embE : E₀ →ₐ[ℚ] RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) :=
    ((y1EllRatComplexEquiv hL hℓ hcop).toAlgHom.restrictScalars ℚ).comp
      ((IsScalarTower.toAlgHom ℚ (ℂ ⊗[ℚ] E₀) (FractionRing (ℂ ⊗[ℚ] E₀))).comp
        (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ) (B := E₀)))
  have hembE (z : E₀) : embE z = y1EllRatComplexEquiv hL hℓ hcop
      (algebraMap (ℂ ⊗[ℚ] E₀) (FractionRing (ℂ ⊗[ℚ] E₀)) ((1 : ℂ) ⊗ₜ[ℚ] z)) := rfl
  obtain ⟨a₀, b₀, hAB₀⟩ := exists_veluQuotient_in_Y1EllRatFunctionField hL hℓ hcop
  let W₀ : WeierstrassCurve E₀ := tateNormalForm a₀ b₀
  have hW₀_map : W₀.map embE.toRingHom = (tateCurveX1 L).map (heckeComap₂ hcop).toRingHom := by
    dsimp only [W₀]
    rw [tateCurveX1_eq, map_tateNormalForm, map_tateNormalForm]
    congr 1
    · exact hAB₀.1
    · exact hAB₀.2
  have hW₀_ell : W₀.IsElliptic := by
    let _ : (tateCurveX1 L).IsElliptic := isElliptic_tateCurveX1 (by omega)
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]; intro h0
    have h1 : ((tateCurveX1 L).map (heckeComap₂ hcop).toRingHom).Δ = 0 := by
      rw [← hW₀_map, map_Δ, h0, map_zero]
    have hEll : ((tateCurveX1 L).map (heckeComap₂ hcop).toRingHom).IsElliptic := inferInstance
    exact hEll.isUnit.ne_zero h1
  have hord₀ : W₀.toEllipticCurveGeom.IsOfNaiveExactOrder
      (affineSection W₀ (equation_tateNormalForm_zero a₀ b₀)) L := by
    have hW₁_ell : (tateNormalForm (tateA L) (tateB L)).IsElliptic := by
      rw [← tateCurveX1_eq]; exact isElliptic_tateCurveX1 (by omega)
    have hb₁ : tateB L ≠ 0 := (isUnit_of_isUnit_tateNormalForm_Δ hW₁_ell.isUnit).ne_zero
    have hW_map' : (tateNormalForm a₀ b₀).map embE.toRingHom =
        (tateNormalForm (tateA L) (tateB L)).map (heckeComap₂ hcop).toRingHom := by
      rw [← tateCurveX1_eq]; exact hW₀_map
    have hord₁ : addOrderOf (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero (tateA L) hb₁) :
        (tateNormalForm (tateA L) (tateB L)).toAffine.Point) = L := by
      have h := addOrderOf_zero_tateCurveX1 (L := L) (by omega)
      have htr : ∀ {W₁ W₂ : WeierstrassCurve (RiemannSurface.MeromorphicFunction (X1 L))}
          (_heq : W₁ = W₂) (h1 : W₁.toAffine.Nonsingular 0 0) (h2 : W₂.toAffine.Nonsingular 0 0),
          addOrderOf (Affine.Point.some 0 0 h1 : W₁.toAffine.Point) =
            addOrderOf (Affine.Point.some 0 0 h2 : W₂.toAffine.Point) := by
        rintro _ _ rfl _ _; rfl
      exact (htr (tateCurveX1_eq L).symm _ _).trans h
    exact isOfNaiveExactOrder_zero_of_map_eq (by omega) embE.toRingHom (heckeComap₂ hcop).toRingHom
      hW₀_ell hW_map' hb₁ hord₁
  obtain ⟨k₀, hk₀, -⟩ := EllObj.existsUnique_hom_yOne (B := specQ) (N := L)
    (X := ellObjOfWeierstrassQ W₀) (by omega) hord₀
  let g₂ : Y1RatCoordRing L →ₐ[ℚ] E₀ :=
    algHomOfSpecQ (y1RatCoordRing_algebraMap_eq L) k₀.base k₀.base_structureMap
  have hg₂_AB : g₂ (y1RatUniversalA L) = a₀ ∧ g₂ (y1RatUniversalB L) = b₀ :=
    algHomOfSpecQ_yOne_tate_universalA_B (by omega) hW₀_ell hord₀ k₀ hk₀
  let embF : Y1RatCoordRing L →ₐ[ℚ] RiemannSurface.MeromorphicFunction (X1 L) :=
    ((y1RatComplexEquiv hL).toAlgHom.restrictScalars ℚ).comp
      ((IsScalarTower.toAlgHom ℚ (ℂ ⊗[ℚ] Y1RatFunctionField L)
        (FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L))).comp
        ((Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ) (B := Y1RatFunctionField L)).comp
          (IsScalarTower.toAlgHom ℚ (Y1RatCoordRing L) (Y1RatFunctionField L))))
  have hembF (x : Y1RatCoordRing L) : embF x = y1RatComplexEquiv hL
      (algebraMap (ℂ ⊗[ℚ] Y1RatFunctionField L) (FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L))
        ((1 : ℂ) ⊗ₜ[ℚ] algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L) x)) := rfl
  have hg₂_comp : embE.comp g₂ = ((heckeComap₂ hcop).restrictScalars ℚ).comp embF := by
    apply y1RatCoordRing_algHom_ext
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, hg₂_AB.1, hembE, hembF,
        y1RatComplexEquiv_algebraMap_tmul, y1RatBaseChangeCoordEquiv_universalA,
        ModularCurveAffine.y1CoordRingToMeromorphicX1_universalA]
      exact hAB₀.1
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, hg₂_AB.2, hembE, hembF,
        y1RatComplexEquiv_algebraMap_tmul, y1RatBaseChangeCoordEquiv_universalB,
        ModularCurveAffine.y1CoordRingToMeromorphicX1_universalB]
      exact hAB₀.2
  have hg₂_inj : Function.Injective g₂ := by
    intro x y hxy
    have h1 := congrArg embE hxy
    have hx := congrArg (fun ρ : Y1RatCoordRing L →ₐ[ℚ] _ ↦ ρ x) hg₂_comp
    have hy := congrArg (fun ρ : Y1RatCoordRing L →ₐ[ℚ] _ ↦ ρ y) hg₂_comp
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at hx hy
    rw [hx, hy] at h1
    have h2 : embF x = embF y := (heckeComap₂ hcop).injective h1
    rw [hembF, hembF, y1RatComplexEquiv_algebraMap_tmul, y1RatComplexEquiv_algebraMap_tmul] at h2
    have h4 : ((1 : ℂ) ⊗ₜ[ℚ] x : ℂ ⊗[ℚ] Y1RatCoordRing L) = (1 : ℂ) ⊗ₜ[ℚ] y :=
      (y1RatBaseChangeCoordEquiv (by omega)).injective
        (ModularCurveAffine.y1CoordRingToMeromorphicX1_injective hL h2)
    obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
      (LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap ℚ ℂ)))
    have hf1 : f 1 = 1 := by simpa using LinearMap.congr_fun hf 1
    let proj : ℂ ⊗[ℚ] Y1RatCoordRing L →ₗ[ℚ] Y1RatCoordRing L :=
      TensorProduct.lift ((LinearMap.lsmul ℚ (Y1RatCoordRing L)).comp f)
    simpa [proj, hf1] using congrArg proj h4
  refine ⟨g₂, hg₂_inj, fun a ↦ ?_⟩
  have h := congrArg (fun ρ : Y1RatCoordRing L →ₐ[ℚ] _ ↦ ρ a) hg₂_comp
  simpa only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, hembE, hembF] using h

/-- The second rational Hecke degeneracy embedding
`Y1RatFunctionField L →ₐ[ℚ] Y1EllRatFunctionField hL hℓ.two_le` classifying
`(E, P, C) ↦ (E / C, P + C)`. -/
def y1RatHeckeComap₂ {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ) [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
    Y1RatFunctionField L →ₐ[ℚ] Y1EllRatFunctionField hL hℓ.two_le :=
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
  IsFractionRing.liftAlgHom (g := (exists_y1RatHeckeComap₂_coord hL hℓ hcop).choose)
    (exists_y1RatHeckeComap₂_coord hL hℓ hcop).choose_spec.1

theorem y1EllRatComplexEquiv_heckeComap₂_tmul {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) (c : ℂ) (x : Y1RatFunctionField L) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    let _ : IsDomain (ℂ ⊗[ℚ] Y1RatFunctionField L) := isDomain_complex_tensorProduct_y1Rat hL
    let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
    let _ : IsDomain (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le) :=
      isDomain_complex_tensorProduct_y1EllRat hL hℓ hcop
    y1EllRatComplexEquiv hL hℓ hcop
        (algebraMap (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le)
          (FractionRing (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le))
          (c ⊗ₜ[ℚ] y1RatHeckeComap₂ hL hℓ hcop x)) =
      heckeComap₂ hcop (y1RatComplexEquiv hL
        (algebraMap (ℂ ⊗[ℚ] Y1RatFunctionField L)
          (FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L)) (c ⊗ₜ[ℚ] x))) := by
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ : IsDomain (ℂ ⊗[ℚ] Y1RatFunctionField L) := isDomain_complex_tensorProduct_y1Rat hL
  let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
  let _ : IsDomain (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le) :=
    isDomain_complex_tensorProduct_y1EllRat hL hℓ hcop
  have _ : CharZero (RiemannSurface.MeromorphicFunction (X1 L)) :=
    charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have _ : IsScalarTower ℚ ℂ (RiemannSurface.MeromorphicFunction (X1 L)) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ by simp
  have _ : CharZero (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
    charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have _ : IsScalarTower ℚ ℂ (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ by simp
  have h1 : ∀ y : Y1RatFunctionField L,
      y1EllRatComplexEquiv hL hℓ hcop
          (algebraMap (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le)
            (FractionRing (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le))
            ((1 : ℂ) ⊗ₜ[ℚ] y1RatHeckeComap₂ hL hℓ hcop y)) =
        heckeComap₂ hcop (y1RatComplexEquiv hL
          (algebraMap (ℂ ⊗[ℚ] Y1RatFunctionField L)
            (FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L)) ((1 : ℂ) ⊗ₜ[ℚ] y))) := by
    let lhs : Y1RatFunctionField L →ₐ[ℚ] RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) :=
      ((y1EllRatComplexEquiv hL hℓ hcop).toAlgHom.restrictScalars ℚ).comp
        (((IsScalarTower.toAlgHom ℚ (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le)
          (FractionRing (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le))).comp
          (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ)
            (B := Y1EllRatFunctionField hL hℓ.two_le))).comp
          (y1RatHeckeComap₂ hL hℓ hcop))
    let rhs : Y1RatFunctionField L →ₐ[ℚ] RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) :=
      ((heckeComap₂ hcop).restrictScalars ℚ).comp
        (((y1RatComplexEquiv hL).toAlgHom.restrictScalars ℚ).comp
          ((IsScalarTower.toAlgHom ℚ (ℂ ⊗[ℚ] Y1RatFunctionField L)
            (FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L))).comp
            (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ) (B := Y1RatFunctionField L))))
    have heq : lhs = rhs := by
      apply IsLocalization.algHom_ext (nonZeroDivisors (Y1RatCoordRing L))
      refine AlgHom.ext fun a ↦ ?_
      change y1EllRatComplexEquiv hL hℓ hcop
          (algebraMap (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le)
            (FractionRing (ℂ ⊗[ℚ] Y1EllRatFunctionField hL hℓ.two_le))
            ((1 : ℂ) ⊗ₜ[ℚ] y1RatHeckeComap₂ hL hℓ hcop
              (algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L) a))) =
        heckeComap₂ hcop (y1RatComplexEquiv hL
          (algebraMap (ℂ ⊗[ℚ] Y1RatFunctionField L)
            (FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L))
            ((1 : ℂ) ⊗ₜ[ℚ] algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L) a)))
      have hlift : y1RatHeckeComap₂ hL hℓ hcop
            (algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L) a) =
          (exists_y1RatHeckeComap₂_coord hL hℓ hcop).choose a :=
        IsFractionRing.lift_algebraMap (K := Y1RatFunctionField L)
          (g := (exists_y1RatHeckeComap₂_coord hL hℓ hcop).choose.toRingHom)
          (exists_y1RatHeckeComap₂_coord hL hℓ hcop).choose_spec.1 a
      rw [hlift]
      exact (exists_y1RatHeckeComap₂_coord hL hℓ hcop).choose_spec.2 a
    exact fun y ↦ congrArg (fun ρ : Y1RatFunctionField L →ₐ[ℚ] _ ↦ ρ y) heq
  have hsplit (F : Type) [Field F] [Algebra ℚ F] [IsDomain (ℂ ⊗[ℚ] F)] (y : F) :
      algebraMap (ℂ ⊗[ℚ] F) (FractionRing (ℂ ⊗[ℚ] F)) (c ⊗ₜ[ℚ] y) =
        algebraMap ℂ (FractionRing (ℂ ⊗[ℚ] F)) c *
          algebraMap (ℂ ⊗[ℚ] F) (FractionRing (ℂ ⊗[ℚ] F)) ((1 : ℂ) ⊗ₜ[ℚ] y) := by
    rw [IsScalarTower.algebraMap_apply ℂ (ℂ ⊗[ℚ] F) (FractionRing (ℂ ⊗[ℚ] F)), ← map_mul]
    congr 1
    change c ⊗ₜ[ℚ] y = (c ⊗ₜ[ℚ] (1 : F)) * ((1 : ℂ) ⊗ₜ[ℚ] y)
    rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
  rw [hsplit (Y1EllRatFunctionField hL hℓ.two_le), hsplit (Y1RatFunctionField L),
    map_mul, map_mul, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, AlgHom.commutes, h1 x]

end RationalHeckeTwo

/-! ### Section 4: Complex Base-Change Intertwining and Finite-Dimensionality -/

section ComplexBaseChangeCompatibility

/-- Generic criterion for intertwining `ModularCurveDescent.complexBaseChangeAlgHom` with a
$\mathbb{C}$-algebra homomorphism along complex comparison isomorphisms. -/
theorem complexBaseChangeAlgHom_intertwine {F₀ E₀ F E : Type} [Field F₀] [Field E₀]
    [Field F] [Field E] [Algebra ℚ F₀] [Algebra ℚ E₀] [Algebra ℂ F] [Algebra ℂ E]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
    (hE₀ : IsFunctionField ℚ E₀) (hexE₀ : IsIntegrallyClosedIn ℚ E₀)
    (eF : let _ := isDomain_complex_tensorProduct hF₀ hex₀; FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] F)
    (eE : let _ := isDomain_complex_tensorProduct hE₀ hexE₀; FractionRing (ℂ ⊗[ℚ] E₀) ≃ₐ[ℂ] E)
    (ι₀ : F₀ →ₐ[ℚ] E₀) (ιC : F →ₐ[ℂ] E)
    (htensor : let _ := isDomain_complex_tensorProduct hF₀ hex₀
      let _ := isDomain_complex_tensorProduct hE₀ hexE₀
      ∀ (c : ℂ) (x : F₀),
        eE (algebraMap (ℂ ⊗[ℚ] E₀) (FractionRing (ℂ ⊗[ℚ] E₀)) (c ⊗ₜ[ℚ] ι₀ x)) =
          ιC (eF (algebraMap (ℂ ⊗[ℚ] F₀) (FractionRing (ℂ ⊗[ℚ] F₀)) (c ⊗ₜ[ℚ] x)))) :
    let _ := isDomain_complex_tensorProduct hF₀ hex₀
    let _ := isDomain_complex_tensorProduct hE₀ hexE₀
    ∀ z : FractionRing (ℂ ⊗[ℚ] F₀),
      eE (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι₀ z) = ιC (eF z) := by
  let _ := isDomain_complex_tensorProduct hF₀ hex₀
  let _ := isDomain_complex_tensorProduct hE₀ hexE₀
  have heq : eE.toAlgHom.comp (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι₀) =
      ιC.comp eF.toAlgHom := by
    apply IsLocalization.algHom_ext (nonZeroDivisors (ℂ ⊗[ℚ] F₀))
    refine AlgHom.ext fun t ↦ ?_
    induction t using TensorProduct.inductionOn with
    | tmul c x =>
      change eE (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι₀
          (algebraMap (ℂ ⊗[ℚ] F₀) (FractionRing (ℂ ⊗[ℚ] F₀)) (c ⊗ₜ[ℚ] x))) =
        ιC (eF (algebraMap (ℂ ⊗[ℚ] F₀) (FractionRing (ℂ ⊗[ℚ] F₀)) (c ⊗ₜ[ℚ] x)))
      rw [complexBaseChangeAlgHom_algebraMap_tensor, htensor]
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  exact fun z ↦ congrArg (fun ρ : FractionRing (ℂ ⊗[ℚ] F₀) →ₐ[ℂ] E ↦ ρ z) heq

/-- **Complex base-change intertwining for `y1RatHeckeComap₁`**: under `y1RatComplexEquiv` and
`y1EllRatComplexEquiv`, `complexBaseChangeAlgHom` of `y1RatHeckeComap₁` equals `heckeComap₁`. -/
theorem y1EllRatComplexEquiv_complexBaseChangeAlgHom_heckeComap₁
    {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ) [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
    let _ := isDomain_complex_tensorProduct (isFunctionField_y1RatFunctionField hL)
      (isIntegrallyClosedIn_y1RatFunctionField hL)
    let _ := isDomain_complex_tensorProduct (isFunctionField_y1EllRatFunctionField hL hℓ hcop)
      (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop)
    ∀ z : FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L),
      y1EllRatComplexEquiv hL hℓ hcop
          (complexBaseChangeAlgHom (isFunctionField_y1RatFunctionField hL)
            (isIntegrallyClosedIn_y1RatFunctionField hL)
            (isFunctionField_y1EllRatFunctionField hL hℓ hcop)
            (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop)
            (y1RatHeckeComap₁ hL hℓ hcop) z) =
        heckeComap₁ L ℓ (y1RatComplexEquiv hL z) := by
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
  exact complexBaseChangeAlgHom_intertwine (isFunctionField_y1RatFunctionField hL)
    (isIntegrallyClosedIn_y1RatFunctionField hL)
    (isFunctionField_y1EllRatFunctionField hL hℓ hcop)
    (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop)
    (y1RatComplexEquiv hL) (y1EllRatComplexEquiv hL hℓ hcop)
    (y1RatHeckeComap₁ hL hℓ hcop) (heckeComap₁ L ℓ)
    (fun c x ↦ y1EllRatComplexEquiv_heckeComap₁_tmul hL hℓ hcop c x)

/-- **Complex base-change intertwining for `y1RatHeckeComap₂`**: under `y1RatComplexEquiv` and
`y1EllRatComplexEquiv`, `complexBaseChangeAlgHom` of `y1RatHeckeComap₂` equals `heckeComap₂`. -/
theorem y1EllRatComplexEquiv_complexBaseChangeAlgHom_heckeComap₂
    {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ) [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
    let _ := isDomain_complex_tensorProduct (isFunctionField_y1RatFunctionField hL)
      (isIntegrallyClosedIn_y1RatFunctionField hL)
    let _ := isDomain_complex_tensorProduct (isFunctionField_y1EllRatFunctionField hL hℓ hcop)
      (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop)
    ∀ z : FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L),
      y1EllRatComplexEquiv hL hℓ hcop
          (complexBaseChangeAlgHom (isFunctionField_y1RatFunctionField hL)
            (isIntegrallyClosedIn_y1RatFunctionField hL)
            (isFunctionField_y1EllRatFunctionField hL hℓ hcop)
            (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop)
            (y1RatHeckeComap₂ hL hℓ hcop) z) =
        heckeComap₂ hcop (y1RatComplexEquiv hL z) := by
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
  exact complexBaseChangeAlgHom_intertwine (isFunctionField_y1RatFunctionField hL)
    (isIntegrallyClosedIn_y1RatFunctionField hL)
    (isFunctionField_y1EllRatFunctionField hL hℓ hcop)
    (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop)
    (y1RatComplexEquiv hL) (y1EllRatComplexEquiv hL hℓ hcop)
    (y1RatHeckeComap₂ hL hℓ hcop) (heckeComap₂ hcop)
    (fun c x ↦ y1EllRatComplexEquiv_heckeComap₂_tmul hL hℓ hcop c x)

/-- `Y1EllRatFunctionField hL hℓ.two_le` is finite-dimensional over
`(y1RatHeckeComap₁ hL hℓ hcop).fieldRange`. -/
theorem finiteDimensional_y1RatHeckeComap₁ {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
    FiniteDimensional (y1RatHeckeComap₁ hL hℓ hcop).fieldRange
      (Y1EllRatFunctionField hL hℓ.two_le) :=
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
  finiteDimensional_fieldRange_of_isFunctionField (isFunctionField_y1RatFunctionField hL)
    (isFunctionField_y1EllRatFunctionField hL hℓ hcop) (y1RatHeckeComap₁ hL hℓ hcop)

/-- `Y1EllRatFunctionField hL hℓ.two_le` is finite-dimensional over
`(y1RatHeckeComap₂ hL hℓ hcop).fieldRange`. -/
theorem finiteDimensional_y1RatHeckeComap₂ {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
    FiniteDimensional (y1RatHeckeComap₂ hL hℓ hcop).fieldRange
      (Y1EllRatFunctionField hL hℓ.two_le) :=
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
  finiteDimensional_fieldRange_of_isFunctionField (isFunctionField_y1RatFunctionField hL)
    (isFunctionField_y1EllRatFunctionField hL hℓ hcop) (y1RatHeckeComap₂ hL hℓ hcop)

/-- `ℳ(X1Upper0 L ℓ)` is finite-dimensional over `(heckeComap₁ L ℓ).fieldRange`. -/
theorem finiteDimensional_heckeComap₁ {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L) :
    FiniteDimensional (heckeComap₁ L ℓ).fieldRange
      (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
  finiteDimensional_fieldRange_of_isFunctionField (isFunctionField_X1 hL)
    (isFunctionField_X1Upper0 hL hcop) (heckeComap₁ L ℓ)

/-- `ℳ(X1Upper0 L ℓ)` is finite-dimensional over `(heckeComap₂ hcop).fieldRange`. -/
theorem finiteDimensional_heckeComap₂ {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L) :
    FiniteDimensional (heckeComap₂ (L := L) (ℓ := ℓ) hcop).fieldRange
      (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
  finiteDimensional_fieldRange_of_isFunctionField (isFunctionField_X1 hL)
    (isFunctionField_X1Upper0 hL hcop) (heckeComap₂ hcop)

end ComplexBaseChangeCompatibility

end PaperLib.GaloisRepresentation.ModularNewform.RationalHeckeModel
