/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta.KatoThetaNorm
public import PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta.KummerChernClass

import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.MulBy
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass

/-!
# Modular-Tower Degeneracy Embeddings and Siegel-Unit Pullbacks on `Y₁(L)`

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module builds the
unconditional algebraic moduli foundation for the modular function-field tower
$K(Y_1(M)) \hookrightarrow K(Y_1(N))$ ($M \mid N$, $4 \le M$) required by Kato's Siegel-unit
norm relations (*Astérisque* **295**, 2004, Proposition 2.4 and §3):

1. **Function-Field Degeneracy Embedding, Injectivity, and Finiteness**:
   defines `y1SiegelUnitField` and the exposed degeneracy morphism `y1TowerDegeneracyHom`, proves
   base-change naturality, complex uniformization compatibility, injectivity, function-field
   extension `y1FunctionFieldDegeneracyHom : Y1FunctionField K M →ₐ[K] Y1FunctionField K N`,
   and finiteness `finiteDimensional_y1FunctionField_degeneracy`.
2. **Geometric Moduli Classification of Modular-Tower Embeddings**:
   defines the universal pointed curve `(y1CurveOver, y1PointOver)` over any
   `Y1FunctionField K M`-algebra `Ω`, constructs `y1DegeneracyEmbeddingsEquiv` classifying
   `Y1FunctionField K M`-embeddings of `Y1FunctionField K N` into `Ω` as exact order-`N` lifts
   of `y1PointOver`, and proves `y1DegeneracyEmbeddingsEquiv_eval_siegelUnit` and
   `y1SiegelUnitField_eval_algClosure` expressing embedded Siegel units via `katoTheta`.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MilnorKTheory Polynomial
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Isogeny WeierstrassCurve
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
open scoped BigOperators IntermediateField WeierstrassCurve

namespace PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta

universe u

/-! ### 1. Function-Field Siegel Units, Degeneracy Injectivity, and Finiteness -/

section DegeneracyTower

/-- **Function-Field Universal Algebraic Siegel Unit** in `(Y1FunctionField K L)ˣ`. -/
@[expose] def y1SiegelUnitField {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (c : ℕ) (hc : Nat.Coprime c (6 * L)) (a : ℤ) (ha : ¬((L : ℤ) ∣ a)) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    (Y1FunctionField K L)ˣ :=
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  Units.map (algebraMap (Y1CoordRing K L) (Y1FunctionField K L) :
      Y1CoordRing K L →* Y1FunctionField K L)
    (y1SiegelUnit K L h4 (isUnit_natCast_of_ringHom_complex φ L) c hc a ha)

/-- Definitional unfolding of `y1SiegelUnitField`. -/
theorem y1SiegelUnitField_def {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (c : ℕ) (hc : Nat.Coprime c (6 * L)) (a : ℤ) (ha : ¬((L : ℤ) ∣ a)) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    y1SiegelUnitField φ L h4 c hc a ha =
      Units.map (algebraMap (Y1CoordRing K L) (Y1FunctionField K L) :
          Y1CoordRing K L →* Y1FunctionField K L)
        (y1SiegelUnit K L h4 (isUnit_natCast_of_ringHom_complex φ L) c hc a ha) := rfl

/-- Unfolding `beilinsonKatoZetaField` as the Steinberg symbol of two `y1SiegelUnitField`s. -/
theorem beilinsonKatoZetaField_eq_symbol₂_y1SiegelUnitField {K : Type} [Field K] (φ : K →+* ℂ)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (c d : ℕ) (hc : Nat.Coprime c (6 * L))
    (hd : Nat.Coprime d (6 * L)) (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    beilinsonKatoZetaField φ L h4 c d hc hd a b ha hb =
      symbol₂ (y1SiegelUnitField φ L h4 c hc a ha) (y1SiegelUnitField φ L h4 d hd b hb) := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  simp only [beilinsonKatoZetaField_def, beilinsonKatoZeta_def, MilnorKGroup.map_symbol₂,
    y1SiegelUnitField]

/-- Exposed modular-tower degeneracy homomorphism `π^* : Y1CoordRing R M →ₐ[R] Y1CoordRing R N`
induced by `EllObj.yOneDegeneracy` for `M ∣ N`, `4 ≤ M`. -/
@[expose] def y1TowerDegeneracyHom (R : Type u) [CommRing R] {M N : ℕ} [NeZero M] [NeZero N]
    (h4 : 4 ≤ M) (hMN : M ∣ N) : Y1CoordRing R M →ₐ[R] Y1CoordRing R N where
  toRingHom := ((EllObj.yOneDegeneracy (Spec (.of R)) h4 hMN).base.appTop).hom
  commutes' r := by
    change ((EllObj.yOneDegeneracy (Spec (.of R)) h4 hMN).base.appTop)
        ((EllObj.yOne (Spec (.of R)) M).structureMap.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) =
      (EllObj.yOne (Spec (.of R)) N).structureMap.appTop ((Scheme.ΓSpecIso (.of R)).inv r)
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      (EllObj.yOneDegeneracy (Spec (.of R)) h4 hMN).base_structureMap]

open MonObj in
/-- Base-change naturality of `y1TowerDegeneracyHom` along `φ : R →+* S`. -/
theorem y1CoordRingMap_y1TowerDegeneracyHom {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {M N : ℕ} [NeZero M] [NeZero N] (h4M : 4 ≤ M) (hMN : M ∣ N) (x : Y1CoordRing R M) :
    let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
    y1CoordRingMap φ N h4N (y1TowerDegeneracyHom R h4M hMN x) =
      y1TowerDegeneracyHom S h4M hMN (y1CoordRingMap φ M h4M x) := by
  let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
  let b : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom φ)
  let dR := EllObj.yOneDegeneracy (Spec (.of R)) h4M hMN
  let dS := EllObj.yOneDegeneracy (Spec (.of S)) h4M hMN
  let dSp : pushBaseObj b (EllObj.yOne (Spec (.of S)) N) ⟶
      pushBaseObj b (EllObj.yOne (Spec (.of S)) M) :=
    EllObj.Hom.mk dS.base (by rw [← Category.assoc, dS.base_structureMap]) dS.total dS.isPullback
      dS.zero_total
  have hcomm : dSp ≫ yOnePushHom b M h4M = yOnePushHom b N h4N ≫ dR := by
    refine hom_yOne_Unique h4M ?_
    have hL : EllipticCurveGeom.pointsPullback (dSp ≫ yOnePushHom b M h4M).isPullback
        (dSp ≫ yOnePushHom b M h4M).zero_total (EllObj.yOnePoint (B := Spec (.of R)) (N := M)) =
        (EllObj.yOnePoint (B := Spec (.of S)) (N := N)) ^ (N / M) := by
      symm; rw [EllipticCurveGeom.eq_pointsPullback_iff, EllObj.comp_total, EllObj.comp_base]
      have h1 := EllipticCurveGeom.pointsPullback_left_comp dS.isPullback dS.zero_total
        (EllObj.yOnePoint (B := Spec (.of S)) (N := M))
      rw [EllObj.pointsPullback_yOneDegeneracy] at h1
      have h2 := EllipticCurveGeom.pointsPullback_left_comp (yOnePushHom b M h4M).isPullback
        (yOnePushHom b M h4M).zero_total (EllObj.yOnePoint (B := Spec (.of R)) (N := M))
      rw [pointsPullback_yOnePushHom] at h2
      change ((EllObj.yOnePoint (B := Spec (.of S)) (N := N)) ^ (N / M)).left ≫
          dS.total ≫ (yOnePushHom b M h4M).total =
        (dS.base ≫ (yOnePushHom b M h4M).base) ≫
          (EllObj.yOnePoint (B := Spec (.of R)) (N := M)).left
      rw [reassoc_of% h1, h2, Category.assoc]
    have hR : EllipticCurveGeom.pointsPullback (yOnePushHom b N h4N ≫ dR).isPullback
        (yOnePushHom b N h4N ≫ dR).zero_total (EllObj.yOnePoint (B := Spec (.of R)) (N := M)) =
        (EllObj.yOnePoint (B := Spec (.of S)) (N := N)) ^ (N / M) := by
      symm; rw [EllipticCurveGeom.eq_pointsPullback_iff, EllObj.comp_total, EllObj.comp_base]
      have h1 := EllipticCurveGeom.pointsPullback_left_comp dR.isPullback dR.zero_total
        (EllObj.yOnePoint (B := Spec (.of R)) (N := M))
      rw [EllObj.pointsPullback_yOneDegeneracy] at h1
      have h2 := EllipticCurveGeom.pointsPullback_left_comp (yOnePushHom b N h4N).isPullback
        (yOnePushHom b N h4N).zero_total ((EllObj.yOnePoint (B := Spec (.of R)) (N := N)) ^ (N / M))
      rw [map_pow, pointsPullback_yOnePushHom] at h2
      rw [reassoc_of% h2, h1, Category.assoc]
    exact hL.trans hR.symm
  have hbase : dS.base ≫ yOneBaseMap b M h4M = yOneBaseMap b N h4N ≫ dR.base := by
    have h := congrArg EllObj.Hom.base hcomm
    rwa [EllObj.comp_base, EllObj.comp_base, yOnePushHom_base, yOnePushHom_base] at h
  dsimp only; rw [y1CoordRingMap_apply, y1CoordRingMap_apply]
  change ((yOneBaseMap b N h4N).appTop.hom) ((dR.base.appTop.hom) x) =
    (dS.base.appTop.hom) (((yOneBaseMap b M h4M).appTop.hom) x)
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, ← hbase,
    Scheme.Hom.comp_appTop]; rfl

private lemma projModelOver_eqToHom' {R : Type u} [CommRing R] {W₁ W₂ : WeierstrassCurve R}
    (h : W₁ = W₂) :
    eqToHom (congrArg WeierstrassCurve.projModel h) ≫ W₂.projModelOver = W₁.projModelOver := by
  subst h; simp
private lemma projModelZero_eqToHom' {R : Type u} [CommRing R] {W₁ W₂ : WeierstrassCurve R}
    (h : W₁ = W₂) :
    W₁.projModelZero ≫ eqToHom (congrArg WeierstrassCurve.projModel h) = W₂.projModelZero := by
  subst h; simp
private lemma projModelAffinePoint_eqToHom' {R : Type u} [CommRing R] {W₁ W₂ : WeierstrassCurve R}
    (h : W₁ = W₂) {x y : R} (heq : W₁.toAffine.Equation x y) :
    W₁.projModelAffinePoint heq ≫ eqToHom (congrArg WeierstrassCurve.projModel h) =
      W₂.projModelAffinePoint (h ▸ heq) := by subst h; simp
private lemma tateNormalForm_congr {F : Type*} [Field F] {a₁ a₂ b₁ b₂ : F} (hb₁ : b₁ ≠ 0)
    (hb₂ : b₂ ≠ 0) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    PointedWeierstrassCurve.tateNormalForm a₁ hb₁ =
      PointedWeierstrassCurve.tateNormalForm a₂ hb₂ := by subst ha hb; rfl
private lemma castPoint_of_pointed_eq {F : Type*} [Field F] {X Y : PointedWeierstrassCurve F}
    (h : X = Y) :
    cast (congrArg (fun V : WeierstrassCurve F ↦ V.toAffine.Point)
      (congrArg PointedWeierstrassCurve.curve h)) X.point = Y.point := by subst h; rfl
private lemma castPoint_some {F : Type*} [Field F] {E₁ E₂ : WeierstrassCurve F} (h : E₁ = E₂)
    {x y : F} (h₁ : E₁.toAffine.Nonsingular x y) (h₂ : E₂.toAffine.Nonsingular x y) :
    cast (congrArg (fun V : WeierstrassCurve F ↦ V.toAffine.Point) h)
      (Affine.Point.some x y h₁) = Affine.Point.some x y h₂ := by subst h; rfl
private lemma castPoint_nsmul {F : Type*} [Field F] [DecidableEq F] {E₁ E₂ : WeierstrassCurve F}
    (h : E₁ = E₂) (k : ℕ) (Q : E₁.toAffine.Point) :
    cast (congrArg (fun V : WeierstrassCurve F ↦ V.toAffine.Point) h) (k • Q) =
      k • cast (congrArg (fun V : WeierstrassCurve F ↦ V.toAffine.Point) h) Q := by subst h; rfl
private lemma castPoint_zsmul {F : Type*} [Field F] [DecidableEq F] {E₁ E₂ : WeierstrassCurve F}
    (h : E₁ = E₂) (k : ℤ) (Q : E₁.toAffine.Point) :
    cast (congrArg (fun V : WeierstrassCurve F ↦ V.toAffine.Point) h) (k • Q) =
      k • cast (congrArg (fun V : WeierstrassCurve F ↦ V.toAffine.Point) h) Q := by subst h; rfl
private lemma castPoint_addOrderOf {F : Type*} [Field F] [DecidableEq F]
    {E₁ E₂ : WeierstrassCurve F} (h : E₁ = E₂) (Q : E₁.toAffine.Point) :
    addOrderOf (cast (congrArg (fun V : WeierstrassCurve F ↦ V.toAffine.Point) h) Q) =
      addOrderOf Q := by subst h; rfl
private lemma katoTheta_congr_curve' {F : Type*} [Field F] {E₁ E₂ : WeierstrassCurve F}
    (h : E₁ = E₂) (c : ℕ) (x y : F) (hΔ₁ : IsUnit E₁.Δ) (hΔ₂ : IsUnit E₂.Δ)
    (h1 : IsUnit ((E₁.ψ c).evalEval x y)) (h2 : IsUnit ((E₂.ψ c).evalEval x y)) :
    katoTheta E₁ c x y hΔ₁ h1 = katoTheta E₂ c x y hΔ₂ h2 := by subst h; rfl

private theorem addOrderOf_tateNormalForm_zero' {F : Type u} [Field F] [DecidableEq F]
    {a b : F} (hb : b ≠ 0) {N : ℕ}
    (h : (a, b) ∈ PointedWeierstrassCurve.tateNormalFormExactOrder F N) :
    addOrderOf (Affine.Point.some (W' := (WeierstrassCurve.tateNormalForm a b).toAffine) 0 0
      (WeierstrassCurve.nonsingular_tateNormalForm_zero a hb)) = N := by
  rw [PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff] at h
  have h2 := ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp h.2).2
  rwa [PointedWeierstrassCurve.tateNormalForm_def] at h2

private lemma addOrderOf_div_nsmul {G : Type*} [AddCommGroup G] {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M ∣ N) {P : G} (hord : addOrderOf P = N) : addOrderOf ((N / M) • P) = M := by
  have hd0 : N / M ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
    (Nat.pos_of_ne_zero (NeZero.ne M))).ne'
  rw [addOrderOf_nsmul' P hd0, hord, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hMN),
    Nat.div_div_self hMN (NeZero.ne N)]

/-- Pointwise evaluation of `y1SiegelUnit` at a `F`-point `ψ` equals `katoTheta` at `a • (0, 0)`. -/
theorem eval_y1SiegelUnit_eq_katoTheta {F : Type} [Field F] [DecidableEq F]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLF : IsUnit (L : F)) (ψ : Y1CoordRing F L →ₐ[F] F)
    (c : ℕ) (hc : Nat.Coprime c (6 * L)) (a : ℤ) (ha : ¬((L : ℤ) ∣ a)) :
    let W := WeierstrassCurve.tateNormalForm (ψ (y1CoordA F L h4)) (ψ (y1CoordB F L h4))
    let hb : ψ (y1CoordB F L h4) ≠ 0 := ((isUnit_y1CoordB F L h4).map ψ).ne_zero
    let hns0 : W.toAffine.Nonsingular 0 0 := WeierstrassCurve.nonsingular_tateNormalForm_zero _ hb
    ∀ (xa ya : F) (hnsa : W.toAffine.Nonsingular xa ya),
      a • Affine.Point.some (W' := W.toAffine) 0 0 hns0 = Affine.Point.some xa ya hnsa →
      ∀ (hΔ : IsUnit W.Δ) (hψc : IsUnit ((W.ψ c).evalEval xa ya)),
        ψ (y1SiegelUnit F L h4 hLF c hc a ha : Y1CoordRing F L) =
          (katoTheta W c xa ya hΔ hψc : F) := by
  intro W hb hns0 xa ya hnsa haP hΔ hψc
  have hW : (y1UniversalCurve F L h4).map ψ.toRingHom = W := by
    rw [y1UniversalCurve_def, WeierstrassCurve.map_tateNormalForm]; rfl
  have hmap_ψ : ∀ k : ℤ, ψ (((y1UniversalCurve F L h4).ψ k).evalEval 0 0) = (W.ψ k).evalEval 0 0 :=
    fun k ↦ by have hm := evalEval_ψ_map (y1UniversalCurve F L h4) ψ.toRingHom 0 0 k
               rw [hW, map_zero] at hm; exact hm.symm
  have hψca_ne : (W.ψ ((c : ℤ) * a)).evalEval 0 0 ≠ 0 := by
    have hu := (isUnit_y1UniversalCurve_evalEval_ψ F L h4 hLF ((c : ℤ) * a)
      (not_dvd_mul_of_coprime hc ha)).map ψ.toRingHom
    change IsUnit (ψ (((y1UniversalCurve F L h4).ψ ((c : ℤ) * a)).evalEval 0 0)) at hu
    rw [hmap_ψ] at hu; exact hu.ne_zero
  have hmap_Δ : ψ (y1UniversalCurve F L h4).Δ = W.Δ := by rw [← hW, WeierstrassCurve.map_Δ]; rfl
  have hLHS : ψ (y1SiegelUnit F L h4 hLF c hc a ha : Y1CoordRing F L) *
      (W.ψ ((c : ℤ) * a)).evalEval 0 0 =
      (-1 : F) ^ ((c - 1) / 2) * W.Δ ^ ((c ^ 2 - 1) / 12) * ((W.ψ a).evalEval 0 0) ^ (c ^ 2) := by
    rw [← hmap_ψ ((c : ℤ) * a), ← map_mul]
    have hmul_u : (y1SiegelUnit F L h4 hLF c hc a ha : Y1CoordRing F L) *
        (((y1UniversalCurve F L h4).ψ ((c : ℤ) * a)).evalEval 0 0) =
        (-1 : Y1CoordRing F L) ^ ((c - 1) / 2) * (y1UniversalCurve F L h4).Δ ^ ((c ^ 2 - 1) / 12) *
          (((y1UniversalCurve F L h4).ψ a).evalEval 0 0) ^ (c ^ 2) := by
      rw [y1SiegelUnit_def]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, coe_katoThetaSignUnit, IsUnit.unit_spec]
      rw [mul_assoc, mul_assoc, show (((isUnit_y1UniversalCurve_evalEval_ψ F L h4 hLF ((c : ℤ) * a)
          (not_dvd_mul_of_coprime hc ha)).unit⁻¹ : (Y1CoordRing F L)ˣ) : Y1CoordRing F L) *
          (((y1UniversalCurve F L h4).ψ ((c : ℤ) * a)).evalEval 0 0) = 1 from by simp, mul_one,
        ← y1UniversalCurve_def]
    rw [hmul_u, map_mul, map_mul, map_pow, map_pow, map_pow, map_neg, map_one, hmap_Δ, hmap_ψ a]
  have hRHS : (katoTheta W c xa ya hΔ hψc : F) * (W.ψ ((c : ℤ) * a)).evalEval 0 0 =
      (-1 : F) ^ ((c - 1) / 2) * W.Δ ^ ((c ^ 2 - 1) / 12) * ((W.ψ a).evalEval 0 0) ^ (c ^ 2) := by
    rw [evalEval_ψ_mul_point W hns0 hnsa (c : ℤ) a haP, Int.natAbs_natCast, ← mul_assoc,
      coe_katoTheta_mul_evalEval_ψ]
  exact mul_right_cancel₀ hψca_ne (hLHS.trans hRHS.symm)

/-- Variable-change invariance of `katoTheta` along an isomorphism of pointed elliptic curves. -/
theorem katoTheta_eq_of_pointed_smul {F : Type} [Field F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic] (C : VariableChange F)
    {x₁ y₁ x₂ y₂ : F} (hns₁ : W₁.toAffine.Nonsingular x₁ y₁) (hns₂ : W₂.toAffine.Nonsingular x₂ y₂)
    (hC : C • (⟨W₁, .some x₁ y₁ hns₁⟩ : PointedWeierstrassCurve F) = ⟨W₂, .some x₂ y₂ hns₂⟩)
    {c : ℕ} (hc : Nat.Coprime c 6)
    (hψ₁ : IsUnit ((W₁.ψ c).evalEval x₁ y₁)) (hψ₂ : IsUnit ((W₂.ψ c).evalEval x₂ y₂)) :
    katoTheta W₂ c x₂ y₂ W₂.isUnit_Δ hψ₂ = katoTheta W₁ c x₁ y₁ W₁.isUnit_Δ hψ₁ := by
  obtain ⟨hW, hx, hy⟩ := (PointedWeierstrassCurve.smul_mk_some_eq_mk_some_iff C hns₁ hns₂).mp hC
  rw [katoTheta_congr_curve' hW.symm c x₂ y₂ W₂.isUnit_Δ (hW ▸ W₂.isUnit_Δ) hψ₂ (hW ▸ hψ₂),
    katoTheta_variableChange W₁ C hc x₂ y₂ W₁.isUnit_Δ (hW ▸ W₂.isUnit_Δ) (hx ▸ hy ▸ hψ₁)]
  subst hx hy; rfl

open scoped MonoidalCategory in
open MonObj in
private theorem eval_y1TowerDegeneracyHom_eq_tateCoeffs {F : Type} [Field F] [DecidableEq F]
    {M N : ℕ} [NeZero M] [NeZero N] (h4M : 4 ≤ M) (hMN : M ∣ N) (hNF : IsUnit (N : F))
    (ψ : Y1CoordRing F N →ₐ[F] F) :
    let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
    let W := WeierstrassCurve.tateNormalForm (ψ (y1CoordA F N h4N)) (ψ (y1CoordB F N h4N))
    let hb : ψ (y1CoordB F N h4N) ≠ 0 := ((isUnit_y1CoordB F N h4N).map ψ).ne_zero
    let P : W.toAffine.Point := .some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero _ hb)
    (ψ (y1TowerDegeneracyHom F h4M hMN (y1CoordA F M h4M)),
        ψ (y1TowerDegeneracyHom F h4M hMN (y1CoordB F M h4M))) =
      (⟨W, (N / M) • P⟩ : PointedWeierstrassCurve F).tateNormalFormCoeffs := by
  intro h4N W hb P; set d := N / M
  have hex := eval_y1Coord_mem_tateNormalFormExactOrder F N h4N hNF ψ
  have hord : addOrderOf P = N := addOrderOf_tateNormalForm_zero' hb hex
  have hEll : W.IsElliptic := by
    rw [PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff] at hex
    have h1 := ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hex.2).1
    rwa [PointedWeierstrassCurve.tateNormalForm_curve] at h1
  have hordP : addOrderOf (d • P) = M := addOrderOf_div_nsmul hMN hord
  have hX_d : (⟨W, d • P⟩ : PointedWeierstrassCurve F) ∈ PointedWeierstrassCurve.exactOrder F M :=
    (PointedWeierstrassCurve.mem_exactOrder_iff _).mpr ⟨hEll, hordP⟩
  obtain ⟨hb', C₁, hC₁⟩ := PointedWeierstrassCurve.exists_smul_eq_tateNormalForm ⟨W, d • P⟩
    (nsmul_ne_zero_of_lt_addOrderOf two_ne_zero (by rw [hordP]; omega))
    (nsmul_ne_zero_of_lt_addOrderOf three_ne_zero (by rw [hordP]; omega))
  set a' := (⟨W, d • P⟩ : PointedWeierstrassCurve F).tateNormalFormCoeffs.1
  set b' := (⟨W, d • P⟩ : PointedWeierstrassCurve F).tateNormalFormCoeffs.2
  set W₁ := WeierstrassCurve.tateNormalForm a' b'
  have hns0 : W.toAffine.Nonsingular 0 0 := WeierstrassCurve.nonsingular_tateNormalForm_zero _ hb
  have hns1 : W₁.toAffine.Nonsingular 0 0 := WeierstrassCurve.nonsingular_tateNormalForm_zero a' hb'
  have hC₁_def : C₁ • (⟨W, d • P⟩ : PointedWeierstrassCurve F) = ⟨W₁, .some 0 0 hns1⟩ := by
    rwa [PointedWeierstrassCurve.tateNormalForm_def] at hC₁
  have hC₁_curve : C₁ • W = W₁ := congrArg PointedWeierstrassCurve.curve hC₁_def
  have _ : W₁.IsElliptic := hC₁_curve ▸ inferInstance
  have hord₁ : addOrderOf (PointedWeierstrassCurve.tateNormalForm a' hb').point = M :=
    ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp
      (PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff.mp
        (PointedWeierstrassCurve.tateNormalFormCoeffs_mem_tateNormalFormExactOrder h4M hX_d)).2).2
  have hord₀ : addOrderOf (PointedWeierstrassCurve.tateNormalForm (ψ (y1CoordA F N h4N)) hb).point =
      N := by rwa [PointedWeierstrassCurve.tateNormalForm_def]
  obtain ⟨k₀, hk₀_pb, hk₀A, hk₀B⟩ :=
    exists_hom_yOne_and_eval_of_tateNormalFormExactOrder F N h4N hb hord₀
  obtain ⟨k₁, hk₁_pb, hk₁A, hk₁B⟩ :=
    exists_hom_yOne_and_eval_of_tateNormalFormExactOrder F M h4M hb' hord₁
  have hψ_eq : ((Scheme.ΓSpecIso (.of F)).hom.hom).comp (k₀.base.appTop).hom = ψ.toRingHom := by
    let ψ' : Y1CoordRing F N →ₐ[F] F :=
      { toRingHom := ((Scheme.ΓSpecIso (.of F)).hom.hom).comp (k₀.base.appTop).hom
        commutes' c := by
          have hid := congrArg (fun g : CommRingCat.of F ⟶ _ ↦ g.hom c)
            (Scheme.ΓSpecIso (.of F)).inv_hom_id
          change ((Scheme.ΓSpecIso (.of F)).hom.hom)
            ((k₀.base.appTop).hom (((EllObj.yOne (Spec (.of F)) N).structureMap.appTop).hom
              ((Scheme.ΓSpecIso (.of F)).inv.hom c))) = c
          rw [← CommRingCat.comp_apply _ k₀.base.appTop, ← Scheme.Hom.comp_appTop,
            k₀.base_structureMap, Scheme.Hom.id_appTop, CommRingCat.id_apply]
          exact hid }
    exact congrArg AlgHom.toRingHom (y1CoordRing_algHom_ext N h4N hNF (f := ψ') (g := ψ) hk₀A hk₀B)
  have hPd_ne : d • P ≠ 0 := by intro h0; rw [h0, addOrderOf_zero] at hordP; omega
  obtain ⟨xd, yd, hnsd, hPd_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero hPd_ne
  have hC₁_rt : C₁.r = xd ∧ C₁.t = yd := by
    have h2 := (PointedWeierstrassCurve.smul_mk_some_eq_mk_some_iff C₁ hnsd hns1).mp
      (hPd_eq ▸ hC₁_def)
    exact ⟨by simpa using h2.2.1, by simpa using h2.2.2⟩
  let f := EllObj.yOneDegeneracy (Spec (.of F)) h4M hMN
  let isoProj : W₁.projModel ≅ W.projModel :=
    eqToIso (congrArg WeierstrassCurve.projModel hC₁_curve.symm) ≪≫ W.projModelVariableChangeIso C₁
  let isoGeom : W₁.toEllipticCurveGeom.carrier ≅ W.toEllipticCurveGeom.carrier :=
    W₁.toEllipticCurveGeomIso ≪≫ isoProj ≪≫ W.toEllipticCurveGeomIso.symm
  have hiso_str : isoGeom.hom ≫ W.toEllipticCurveGeom.structureMap =
      W₁.toEllipticCurveGeom.structureMap := by
    dsimp only [isoGeom, isoProj]
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc]
    have h1 : W.toEllipticCurveGeomIso.inv ≫ W.toEllipticCurveGeom.structureMap = W.projModelOver :=
      by rw [← W.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]
    rw [h1, WeierstrassCurve.projModelVariableChangeIso_hom_projModelOver,
      projModelOver_eqToHom' hC₁_curve.symm,
      WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver]
  have hiso_zero : W₁.toEllipticCurveGeom.zero ≫ isoGeom.hom = W.toEllipticCurveGeom.zero := by
    dsimp only [isoGeom, isoProj]
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc]
    rw [← Category.assoc, WeierstrassCurve.zero_toEllipticCurveGeomIso_hom, ← Category.assoc,
      projModelZero_eqToHom' hC₁_curve.symm, ← Category.assoc,
      WeierstrassCurve.projModelZero_projModelVariableChangeIso_hom,
      ← WeierstrassCurve.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  let eEll : ({ base := Spec (.of F), structureMap := 𝟙 _, curve := W₁.toEllipticCurveGeom } :
      EllObj (Spec (.of F))) ⟶
      { base := Spec (.of F), structureMap := 𝟙 _, curve := W.toEllipticCurveGeom } :=
    { base := 𝟙 _, base_structureMap := Category.id_comp _, total := isoGeom.hom
      isPullback := IsPullback.of_horiz_isIso ⟨by rw [hiso_str, Category.comp_id]⟩
      zero_total := by rw [Category.id_comp]; exact hiso_zero }
  let pt0 : 𝟙_ (Over (Spec (.of F))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap :=
    Over.homMk (W.projModelAffinePoint hns0.1 ≫ W.toEllipticCurveGeomIso.inv) (by
      change W.projModelAffinePoint hns0.1 ≫ W.toEllipticCurveGeomIso.inv ≫
          W.toEllipticCurveGeom.structureMap = 𝟙 _
      rw [show W.toEllipticCurveGeomIso.inv ≫ W.toEllipticCurveGeom.structureMap = W.projModelOver
          by rw [← W.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc],
        WeierstrassCurve.projModelAffinePoint_projModelOver])
  have hpow_l : (pt0 ^ d).left = W.projModelAffinePoint hnsd.1 ≫ W.toEllipticCurveGeomIso.inv := by
    rw [← zpow_natCast, ← EllipticCurveGeom.comp_mulBy, Over.comp_left]
    change (W.projModelAffinePoint hns0.1 ≫ W.toEllipticCurveGeomIso.inv) ≫
        (W.toEllipticCurveGeom.mulBy (d : ℤ)).left = _
    have hmi : W.toEllipticCurveGeomIso.inv ≫ (W.toEllipticCurveGeom.mulBy (d : ℤ)).left =
        W.projModelMulBy (d : ℤ) ≫ W.toEllipticCurveGeomIso.inv := by
      rw [WeierstrassCurve.projModelMulBy_eq W (d : ℤ), Category.assoc, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    rw [Category.assoc, hmi, ← Category.assoc]
    have hmp := WeierstrassCurve.projModelPoint_projModelMulBy_of_zsmul_some W (RingHom.id F)
      (h := hns0) (n := (d : ℤ)) (h' := hnsd)
      ((natCast_zsmul (Affine.Point.some (W' := W.toAffine) 0 0 hns0) d).trans hPd_eq)
    rw [show W.projModelAffinePoint hns0.1 ≫ W.projModelMulBy (d : ℤ) =
        W.projModelAffinePoint hnsd.1 by simpa [WeierstrassCurve.projModelAffinePoint_def]
          using hmp]
  have hbase_eq : k₀.base ≫ f.base = k₁.base := by
    have heq : eEll ≫ (k₀ ≫ f) = k₁ := by
      refine hom_yOne_Unique h4M ?_
      rw [hk₁_pb, EllipticCurveGeom.pointsPullback_comp (k₀ ≫ f).isPullback (k₀ ≫ f).zero_total
        eEll.isPullback eEll.zero_total, EllipticCurveGeom.pointsPullback_comp f.isPullback
        f.zero_total k₀.isPullback k₀.zero_total, EllObj.pointsPullback_yOneDegeneracy, map_pow,
        hk₀_pb]
      symm; rw [EllipticCurveGeom.eq_pointsPullback_iff]; simp only [Over.homMk_left, eEll]
      rw [hpow_l]; dsimp only [isoGeom, isoProj]
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc]
      rw [Iso.inv_hom_id_assoc, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ W.toEllipticCurveGeomIso.inv) ?_
      rw [projModelAffinePoint_eqToHom' hC₁_curve.symm,
        WeierstrassCurve.projModelAffinePoint_projModelVariableChangeIso_hom,
        WeierstrassCurve.projModelAffinePoint_inj]; simp [hC₁_rt.1, hC₁_rt.2]
    simpa only [EllObj.comp_base, eEll, Category.id_comp] using congrArg EllObj.Hom.base heq
  have hcomp : ∀ x : Y1CoordRing F M,
      ψ (y1TowerDegeneracyHom F h4M hMN x) =
        ((Scheme.ΓSpecIso (.of F)).hom.hom).comp (k₁.base.appTop).hom x := fun x ↦ by
    change ψ.toRingHom ((f.base.appTop).hom x) = _; rw [← hψ_eq]
    change ((Scheme.ΓSpecIso (.of F)).hom.hom) ((k₀.base.appTop).hom ((f.base.appTop).hom x)) = _
    rw [← CommRingCat.comp_apply _ k₀.base.appTop, ← Scheme.Hom.comp_appTop, hbase_eq]; rfl
  exact Prod.ext ((hcomp (y1CoordA F M h4M)).trans hk₁A) ((hcomp (y1CoordB F M h4M)).trans hk₁B)

/-- **Complex Compatibility of `y1TowerDegeneracyHom`**: evaluating along `y1ComplexPoint N z`
recovers `y1ComplexPoint M z`. -/
theorem y1ComplexPoint_y1TowerDegeneracyHom {M N : ℕ} [NeZero M] [NeZero N]
    (h4M : 4 ≤ M) (hMN : M ∣ N) (z : UpperHalfPlane) (x : Y1CoordRing ℂ M) :
    let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
    y1ComplexPoint N h4N z (y1TowerDegeneracyHom ℂ h4M hMN x) = y1ComplexPoint M h4M z x := by
  classical
  intro h4N
  have hMℂ : IsUnit (M : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne M))
  have hNℂ : IsUnit (N : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N))
  set ψN := y1ComplexPoint N h4N z
  have hcoeff := eval_y1TowerDegeneracyHom_eq_tateCoeffs h4M hMN hNℂ ψN
  have hX_N : z.pointedWeierstrassCurve N ∈ PointedWeierstrassCurve.exactOrder ℂ N :=
    UpperHalfPlane.pointedWeierstrassCurve_mem_exactOrder z
  obtain ⟨hb, C, hC⟩ := PointedWeierstrassCurve.exists_smul_eq_tateNormalForm
    (z.pointedWeierstrassCurve N)
    (nsmul_ne_zero_of_lt_addOrderOf two_ne_zero
      (by rw [((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hX_N).2]; omega))
    (nsmul_ne_zero_of_lt_addOrderOf three_ne_zero
      (by rw [((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hX_N).2]; omega))
  have hC' : C • (⟨z.periodPair.weierstrassCurve,
        z.periodPair.weierstrassPoint (1 / (N : ℂ))⟩ : PointedWeierstrassCurve ℂ) =
      ⟨WeierstrassCurve.tateNormalForm (ψN (y1CoordA ℂ N h4N)) (ψN (y1CoordB ℂ N h4N)),
        .some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero _
          ((isUnit_y1CoordB ℂ N h4N).map ψN).ne_zero)⟩ := by
    have h1 := hC.trans (tateNormalForm_congr hb ((isUnit_y1CoordB ℂ N h4N).map ψN).ne_zero
      (y1ComplexPoint_y1CoordA N h4N z).symm (y1ComplexPoint_y1CoordB N h4N z).symm)
    rwa [PointedWeierstrassCurve.tateNormalForm_def,
      UpperHalfPlane.pointedWeierstrassCurve_def] at h1
  have hdiv_pt : (N / M) • z.periodPair.weierstrassPoint (1 / (N : ℂ)) =
      z.periodPair.weierstrassPoint (1 / (M : ℂ)) := by
    rw [PeriodPair.nsmul_weierstrassPoint]; congr 1
    have hMNc : ((N / M : ℕ) : ℂ) * (M : ℂ) = (N : ℂ) := by exact_mod_cast Nat.div_mul_cancel hMN
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    field_simp [hM0, hN0]; linear_combination hMNc
  have hC_mul : C • (z.pointedWeierstrassCurve M) =
      ⟨WeierstrassCurve.tateNormalForm (ψN (y1CoordA ℂ N h4N)) (ψN (y1CoordB ℂ N h4N)),
        (N / M) • .some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero _
          ((isUnit_y1CoordB ℂ N h4N).map ψN).ne_zero)⟩ := by
    rw [UpperHalfPlane.pointedWeierstrassCurve_def]
    have hcurve : C • z.periodPair.weierstrassCurve =
        WeierstrassCurve.tateNormalForm (ψN (y1CoordA ℂ N h4N)) (ψN (y1CoordB ℂ N h4N)) :=
      congrArg PointedWeierstrassCurve.curve hC'
    have hpt : cast (congrArg (fun V : WeierstrassCurve ℂ ↦ V.toAffine.Point) hcurve)
        ((Affine.Point.equivVariableChange _ C).symm (z.periodPair.weierstrassPoint (1 / (N : ℂ))))
        = .some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero _
          ((isUnit_y1CoordB ℂ N h4N).map ψN).ne_zero) := by
      simpa [PointedWeierstrassCurve.smul_point] using castPoint_of_pointed_eq hC'
    apply PointedWeierstrassCurve.ext_cast hcurve
    rw [PointedWeierstrassCurve.smul_point, ← hdiv_pt,
      ← Affine.Point.coe_addEquivVariableChange_symm, map_nsmul,
      Affine.Point.coe_addEquivVariableChange_symm, castPoint_nsmul hcurve, hpt]
  have hpair : (ψN (y1TowerDegeneracyHom ℂ h4M hMN (y1CoordA ℂ M h4M)),
      ψN (y1TowerDegeneracyHom ℂ h4M hMN (y1CoordB ℂ M h4M))) =
      (y1ComplexPoint M h4M z (y1CoordA ℂ M h4M), y1ComplexPoint M h4M z (y1CoordB ℂ M h4M)) := by
    rw [hcoeff, ← hC_mul, PointedWeierstrassCurve.tateNormalFormCoeffs_smul,
      y1ComplexPoint_y1CoordA, y1ComplexPoint_y1CoordB]
  exact AlgHom.congr_fun (y1CoordRing_algHom_ext M h4M hMℂ
    (f := ψN.comp (y1TowerDegeneracyHom ℂ h4M hMN)) (g := y1ComplexPoint M h4M z)
    (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)) x

/-- Injectivity of `y1CoordRingMap φ L h4` for any field embedding `φ : K →+* ℂ`. -/
theorem y1CoordRingMap_injective_of_ringHom_complex {K : Type} [Field K] (φ : K →+* ℂ)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) : Function.Injective (y1CoordRingMap φ L h4) := by
  let _ : Algebra K ℂ := φ.toAlgebra
  let e := y1CoordRingBaseChangeEquiv K ℂ L h4 (isUnit_natCast_of_ringHom_complex φ L)
  have hcomp : y1CoordRingMap φ L h4 =
      e.toRingHom.comp (Algebra.TensorProduct.includeRight (R := K) (A := ℂ)
        (B := Y1CoordRing K L)).toRingHom := by
    ext x; change y1CoordRingMap φ L h4 x = e (1 ⊗ₜ[K] x)
    rw [y1CoordRingBaseChangeEquiv_tmul, map_one, one_mul]; rfl
  rw [hcomp]
  exact e.injective.comp (Algebra.TensorProduct.includeRight_injective (R := K) (A := ℂ)
    (B := Y1CoordRing K L) φ.injective)

/-- **Injectivity of `y1TowerDegeneracyHom`** over any field `K` embedding into `ℂ`. -/
theorem y1TowerDegeneracyHom_injective {K : Type} [Field K] (φ : K →+* ℂ) {M N : ℕ}
    [NeZero M] [NeZero N] (h4M : 4 ≤ M) (hMN : M ∣ N) :
    Function.Injective (y1TowerDegeneracyHom K h4M hMN) := by
  have hℂ : Function.Injective (y1TowerDegeneracyHom ℂ h4M hMN) :=
    (injective_iff_map_eq_zero _).mpr fun x hx ↦
      eq_zero_of_forall_y1ComplexPoint_eq_zero h4M fun z ↦ by
        rw [← y1ComplexPoint_y1TowerDegeneracyHom h4M hMN z x, hx, map_zero]
  intro x y hxy
  apply y1CoordRingMap_injective_of_ringHom_complex φ M h4M
  apply hℂ
  rw [← y1CoordRingMap_y1TowerDegeneracyHom φ h4M hMN,
    ← y1CoordRingMap_y1TowerDegeneracyHom φ h4M hMN, hxy]

/-- **Modular Function-Field Degeneracy Embedding**
`π^* : Y1FunctionField K M →ₐ[K] Y1FunctionField K N` for `M ∣ N`, `4 ≤ M`. -/
@[expose] def y1FunctionFieldDegeneracyHom {K : Type} [Field K] (φ : K →+* ℂ) {M N : ℕ}
    [NeZero M] [NeZero N] (h4M : 4 ≤ M) (hMN : M ∣ N) :
    let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
    let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
    let _ : IsDomain (Y1CoordRing K N) := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
    Y1FunctionField K M →ₐ[K] Y1FunctionField K N :=
  let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
  let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
  let _ : IsDomain (Y1CoordRing K N) := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
  let g : Y1CoordRing K M →+* Y1FunctionField K N :=
    (algebraMap (Y1CoordRing K N) (Y1FunctionField K N)).comp
      (y1TowerDegeneracyHom K h4M hMN).toRingHom
  have hg : Function.Injective g :=
    (IsFractionRing.injective (Y1CoordRing K N) (Y1FunctionField K N)).comp
      (y1TowerDegeneracyHom_injective φ h4M hMN)
  { toRingHom := IsFractionRing.lift hg
    commutes' r := by
      change IsFractionRing.lift hg
          (algebraMap (Y1CoordRing K M) (Y1FunctionField K M) (algebraMap K (Y1CoordRing K M) r)) =
        algebraMap (Y1CoordRing K N) (Y1FunctionField K N) (algebraMap K (Y1CoordRing K N) r)
      rw [IsFractionRing.lift_algebraMap]; change algebraMap (Y1CoordRing K N) _
        (y1TowerDegeneracyHom K h4M hMN (algebraMap K _ r)) = _
      rw [(y1TowerDegeneracyHom K h4M hMN).commutes] }

/-- Compatibility of `y1FunctionFieldDegeneracyHom` with `y1TowerDegeneracyHom`. -/
@[simp]
theorem y1FunctionFieldDegeneracyHom_algebraMap {K : Type} [Field K] (φ : K →+* ℂ) {M N : ℕ}
    [NeZero M] [NeZero N] (h4M : 4 ≤ M) (hMN : M ∣ N) (x : Y1CoordRing K M) :
    let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
    let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
    let _ : IsDomain (Y1CoordRing K N) := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
    y1FunctionFieldDegeneracyHom φ h4M hMN
        (algebraMap (Y1CoordRing K M) (Y1FunctionField K M) x) =
      algebraMap (Y1CoordRing K N) (Y1FunctionField K N)
        (y1TowerDegeneracyHom K h4M hMN x) := by
  let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
  let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
  let _ : IsDomain (Y1CoordRing K N) := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
  dsimp only
  let g : Y1CoordRing K M →+* Y1FunctionField K N :=
    (algebraMap (Y1CoordRing K N) (Y1FunctionField K N)).comp
      (y1TowerDegeneracyHom K h4M hMN).toRingHom
  exact IsFractionRing.lift_algebraMap
    ((IsFractionRing.injective (Y1CoordRing K N) (Y1FunctionField K N)).comp
      (y1TowerDegeneracyHom_injective φ h4M hMN) : Function.Injective g) x

private def liftY1PointToField {K F : Type} [Field K] [Field F] [Algebra K F] (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (hLK : IsUnit (L : K)) (ψ : Y1CoordRing K L →ₐ[K] F) :
    Y1CoordRing F L →ₐ[F] F :=
  (Algebra.TensorProduct.lift (AlgHom.id F F) ψ fun _ _ ↦ Commute.all _ _).comp
    (y1CoordRingBaseChangeEquiv K F L h4 hLK).symm.toAlgHom

private lemma liftY1PointToField_y1CoordRingMap {K F : Type} [Field K] [Field F] [Algebra K F]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLK : IsUnit (L : K)) (ψ : Y1CoordRing K L →ₐ[K] F)
    (x : Y1CoordRing K L) :
    liftY1PointToField L h4 hLK ψ (y1CoordRingMap (algebraMap K F) L h4 x) = ψ x := by
  have htm : y1CoordRingBaseChangeEquiv K F L h4 hLK (1 ⊗ₜ[K] x) =
      y1CoordRingMap (algebraMap K F) L h4 x := by
    rw [y1CoordRingBaseChangeEquiv_tmul, map_one, one_mul]
  rw [← htm]
  change (Algebra.TensorProduct.lift (AlgHom.id F F) ψ fun _ _ ↦ Commute.all _ _)
    ((y1CoordRingBaseChangeEquiv K F L h4 hLK).symm
      (y1CoordRingBaseChangeEquiv K F L h4 hLK (1 ⊗ₜ[K] x))) = ψ x
  rw [AlgEquiv.symm_apply_apply, Algebra.TensorProduct.lift_tmul]; simp

private lemma isIntegral_weierstrass_y {F E : Type*} [Field F] [Field E] [Algebra F E]
    (W : WeierstrassCurve F) {x y : E} (hx : IsIntegral F x)
    (heq : (W.map (algebraMap F E)).toAffine.Equation x y) : IsIntegral F y := by
  let α := IntermediateField.AdjoinSimple.gen F x
  have hp : IsIntegral F⟮x⟯ y := by
    refine ⟨X ^ 2 + Polynomial.C (algebraMap F F⟮x⟯ W.a₁ * α + algebraMap F F⟮x⟯ W.a₃) * X -
        Polynomial.C (α ^ 3 + algebraMap F F⟮x⟯ W.a₂ * α ^ 2 + algebraMap F F⟮x⟯ W.a₄ * α +
          algebraMap F F⟮x⟯ W.a₆), ?_, ?_⟩
    · have hdeg1 : (Polynomial.C (algebraMap F F⟮x⟯ W.a₁ * α + algebraMap F F⟮x⟯ W.a₃) *
          X : F⟮x⟯[X]).degree < (2 : WithBot ℕ) :=
        (Polynomial.degree_C_mul_X_le _).trans_lt (by simp)
      have hm : (X ^ 2 + Polynomial.C (algebraMap F F⟮x⟯ W.a₁ * α + algebraMap F F⟮x⟯ W.a₃) *
          X : F⟮x⟯[X]).Monic := Polynomial.monic_X_pow_add hdeg1
      have hdeg2 : (Polynomial.C (α ^ 3 + algebraMap F F⟮x⟯ W.a₂ * α ^ 2 +
          algebraMap F F⟮x⟯ W.a₄ * α + algebraMap F F⟮x⟯ W.a₆) : F⟮x⟯[X]).degree <
          (X ^ 2 + Polynomial.C (algebraMap F F⟮x⟯ W.a₁ * α + algebraMap F F⟮x⟯ W.a₃) *
            X : F⟮x⟯[X]).degree := by
        rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow])]
        exact Polynomial.degree_C_le.trans_lt (by simp)
      exact hm.sub_of_left hdeg2
    · have he := ((W.map (algebraMap F E)).toAffine.equation_iff x y).mp heq
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
      simp only [map_add, map_mul, map_pow, IntermediateField.algebraMap_apply, α,
        IntermediateField.AdjoinSimple.coe_gen]
      change y ^ 2 + ((W.map (algebraMap F E)).a₁ * x + (W.map (algebraMap F E)).a₃) * y -
          (x ^ 3 + (W.map (algebraMap F E)).a₂ * x ^ 2 + (W.map (algebraMap F E)).a₄ * x +
            (W.map (algebraMap F E)).a₆) = 0
      linear_combination he
  have _ : FiniteDimensional F F⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  have _ : Algebra.IsIntegral F F⟮x⟯ := Algebra.IsIntegral.of_finite F F⟮x⟯
  exact isIntegral_trans (R := F) (A := F⟮x⟯) y hp

private lemma mem_intermediateField_tateCoeffs {F E : Type*} [Field F] [Field E] [Algebra F E]
    (W : WeierstrassCurve F) {x y : E} (hns : (W.map (algebraMap F E)).toAffine.Nonsingular x y)
    (L : IntermediateField F E) (hx : x ∈ L) (hy : y ∈ L) :
    (⟨W.map (algebraMap F E), .some x y hns⟩ : PointedWeierstrassCurve E).tateNormalFormCoeffs.1
        ∈ L ∧
    (⟨W.map (algebraMap F E), .some x y hns⟩ : PointedWeierstrassCurve E).tateNormalFormCoeffs.2
        ∈ L := by
  have h2 : (2 : E) ∈ L := by simp
  have h3 : (3 : E) ∈ L := by simp
  have hψ₂ : (W.map (algebraMap F E)).ψ₂.evalEval x y ∈ L := by
    simp only [WeierstrassCurve.ψ₂, Affine.evalEval_polynomialY, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₃]
    exact add_mem (add_mem (mul_mem h2 hy) (mul_mem (L.algebraMap_mem _) hx)) (L.algebraMap_mem _)
  have hΨ₃ : (W.map (algebraMap F E)).Ψ₃.eval x ∈ L := by
    rw [WeierstrassCurve.eval_Ψ₃]; simp only [WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
      WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈]
    exact add_mem (add_mem (add_mem (add_mem (mul_mem h3 (pow_mem hx 4))
      (mul_mem (L.algebraMap_mem _) (pow_mem hx 3)))
      (mul_mem (mul_mem h3 (L.algebraMap_mem _)) (pow_mem hx 2)))
      (mul_mem (mul_mem h3 (L.algebraMap_mem _)) hx)) (L.algebraMap_mem _)
  refine ⟨?_, by rw [PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some]
                 exact mul_mem (pow_mem hΨ₃ 3) (pow_mem (inv_mem hψ₂) 8)⟩
  rw [PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some]
  simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄]
  exact mul_mem (mul_mem hΨ₃ (pow_mem (inv_mem hψ₂) 3)) (add_mem (L.algebraMap_mem _)
    (mul_mem h2 (mul_mem (add_mem (sub_mem (add_mem (L.algebraMap_mem _)
      (mul_mem (mul_mem h2 hx) (L.algebraMap_mem _)))
      (mul_mem hy (L.algebraMap_mem _))) (mul_mem h3 (pow_mem hx 2))) (inv_mem hψ₂))))

private lemma exists_preimage_y1CoordRing {K E : Type} [Field K] [Field E] (φ : K →+* ℂ)
    {N : ℕ} [NeZero N] (h4N : 4 ≤ N) :
    let _ : IsDomain (Y1CoordRing K N) := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
    ∀ (ιKE : K →+* E) (ιE : E →+* Y1FunctionField K N),
      ιE.comp ιKE = algebraMap K (Y1FunctionField K N) →
      ∀ (a' b' : E),
        ιE a' = algebraMap (Y1CoordRing K N) (Y1FunctionField K N) (y1CoordA K N h4N) →
        ιE b' = algebraMap (Y1CoordRing K N) (Y1FunctionField K N) (y1CoordB K N h4N) →
        ∀ w : Y1CoordRing K N,
          ∃ e : E, ιE e = algebraMap (Y1CoordRing K N) (Y1FunctionField K N) w := by
  classical
  let _ : IsDomain (Y1CoordRing K N) := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
  set FN := Y1FunctionField K N
  dsimp only; intro ιKE ιE hcomp a' b' ha' hb'
  have hNK : IsUnit (N : K) := isUnit_natCast_of_ringHom_complex φ N
  have hNF : IsUnit (N : FN) := by simpa using hNK.map (algebraMap K FN)
  set ιN : Y1CoordRing K N →ₐ[K] FN := IsScalarTower.toAlgHom K (Y1CoordRing K N) FN
  set ψN : Y1CoordRing FN N →ₐ[FN] FN := liftY1PointToField N h4N hNK ιN
  have hψN_A : ψN (y1CoordA FN N h4N) = ιN (y1CoordA K N h4N) := by
    rw [← y1CoordRingMap_y1CoordA (algebraMap K FN) N h4N, liftY1PointToField_y1CoordRingMap]
  have hψN_B : ψN (y1CoordB FN N h4N) = ιN (y1CoordB K N h4N) := by
    rw [← y1CoordRingMap_y1CoordB (algebraMap K FN) N h4N, liftY1PointToField_y1CoordRingMap]
  have hbN : ψN (y1CoordB FN N h4N) ≠ 0 := ((isUnit_y1CoordB FN N h4N).map ψN).ne_zero
  have hordN := addOrderOf_tateNormalForm_zero' hbN
    (eval_y1Coord_mem_tateNormalFormExactOrder FN N h4N hNF ψN)
  have hb'0 : b' ≠ 0 := fun h0 ↦ hbN (hψN_B.trans (hb'.symm.trans (by rw [h0, map_zero])))
  have hW_map : (WeierstrassCurve.tateNormalForm a' b').map ιE =
      WeierstrassCurve.tateNormalForm (ψN (y1CoordA FN N h4N)) (ψN (y1CoordB FN N h4N)) := by
    rw [WeierstrassCurve.map_tateNormalForm, hψN_A, hψN_B]; exact congrArg₂ _ ha' hb'
  have hEll' : (WeierstrassCurve.tateNormalForm a' b').IsElliptic := ⟨isUnit_iff_ne_zero.mpr
    fun h0 ↦ (by
      have h1 := (isUnit_tateNormalForm_y1Coord_Δ FN N h4N).map ψN.toRingHom
      rw [← WeierstrassCurve.map_Δ, WeierstrassCurve.map_tateNormalForm] at h1
      exact h1.ne_zero (by
        have h2 := congrArg WeierstrassCurve.Δ hW_map
        rw [WeierstrassCurve.map_Δ, h0, map_zero] at h2; exact h2.symm))⟩
  have hord' : addOrderOf (Affine.Point.some
      (W' := (WeierstrassCurve.tateNormalForm a' b').toAffine) 0 0
      (WeierstrassCurve.nonsingular_tateNormalForm_zero a' hb'0)) = N := by
    let fpt : (WeierstrassCurve.tateNormalForm a' b').toAffine.Point →+
        ((WeierstrassCurve.tateNormalForm a' b').map ιE).toAffine.Point :=
      AddMonoidHom.mk' (Affine.Point.mapAlong ιE ιE.injective)
        (Affine.Point.mapAlong_add ιE ιE.injective)
    have hm := addOrderOf_injective fpt (Affine.Point.mapAlong_injective ιE ιE.injective)
      (.some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero a' hb'0))
    rw [← hm, ← castPoint_addOrderOf hW_map]
    have hpt : cast (congrArg (fun V : WeierstrassCurve FN ↦ V.toAffine.Point) hW_map)
        (fpt (.some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero a' hb'0))) =
        .some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero _ hbN) := by
      change cast _ ((Affine.Point.some 0 0 _).mapAlong ιE ιE.injective) = _
      rw [Affine.Point.mapAlong_some]; simp only [map_zero]; exact castPoint_some hW_map _ _
    rw [hpt, hordN]
  have hexE : (a', b') ∈ PointedWeierstrassCurve.tateNormalFormExactOrder E N := by
    rw [PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff]
    refine ⟨hb'0, (PointedWeierstrassCurve.mem_exactOrder_iff _).mpr ?_⟩
    rw [PointedWeierstrassCurve.tateNormalForm_def]; exact ⟨hEll', hord'⟩
  obtain ⟨ψE, ⟨hψEA, hψEB⟩, -⟩ := existsUnique_y1CoordRing_algHom_of_tateNormalFormExactOrder E N
    h4N (by simpa using hNK.map ιKE) hexE
  let g : Y1CoordRing K N →ₐ[K] FN :=
    { toRingHom := ιE.comp (ψE.toRingHom.comp (y1CoordRingMap ιKE N h4N))
      commutes' r := by
        change ιE (ψE (y1CoordRingMap ιKE N h4N (algebraMap K _ r))) = algebraMap K FN r
        rw [y1CoordRingMap_algebraMap, ψE.commutes]; exact RingHom.congr_fun hcomp r }
  have hg_eq : g = ιN := y1CoordRing_algHom_ext N h4N hNK
    (by change ιE (ψE (y1CoordRingMap ιKE N h4N (y1CoordA K N h4N))) = _
        rw [y1CoordRingMap_y1CoordA, hψEA]; exact ha')
    (by change ιE (ψE (y1CoordRingMap ιKE N h4N (y1CoordB K N h4N))) = _
        rw [y1CoordRingMap_y1CoordB, hψEB]; exact hb')
  intro w; exact ⟨ψE (y1CoordRingMap ιKE N h4N w), AlgHom.congr_fun hg_eq w⟩

private lemma finiteDimensional_y1FunctionField_of_torsion_point {K : Type} [Field K]
    (φ : K →+* ℂ) {M N : ℕ} [NeZero M] [NeZero N] (h4M : 4 ≤ M) (hMN : M ∣ N) :
    let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
    let _ := (y1FunctionFieldDegeneracyHom φ h4M hMN).toRingHom.toAlgebra
    let FM := Y1FunctionField K M
    let FN := Y1FunctionField K N
    let WM₀ : WeierstrassCurve FM :=
      (y1UniversalCurve K M h4M).map (algebraMap (Y1CoordRing K M) FM)
    let WM : WeierstrassCurve FN := WM₀.map (algebraMap FM FN)
    ∀ (xR yR : FN) (hnsR : WM.toAffine.Nonsingular xR yR),
      (WM.ΨSq (N : ℤ)).eval xR = 0 →
      (algebraMap (Y1CoordRing K N) FN (y1CoordA K N h4N),
          algebraMap (Y1CoordRing K N) FN (y1CoordB K N h4N)) =
        (⟨WM, .some xR yR hnsR⟩ : PointedWeierstrassCurve FN).tateNormalFormCoeffs →
      FiniteDimensional FM FN := by
  intro h4N _ _ _ FM FN WM₀ WM xR yR hnsR hΨ hAB_R
  have hxR_alg : IsAlgebraic FM xR := by
    have hNZ : ((N : ℤ) : FM) ≠ 0 := by
      have := (isUnit_natCast_y1FunctionField φ M h4M N).ne_zero; exact_mod_cast this
    refine ⟨WM₀.ΨSq (N : ℤ), fun h0 ↦ pow_ne_zero 2 hNZ ?_, ?_⟩
    · have hc := WM₀.coeff_ΨSq (N : ℤ); rw [h0, Polynomial.coeff_zero] at hc; exact hc.symm
    · rw [← Polynomial.eval_map_algebraMap, ← WeierstrassCurve.map_ΨSq]; exact hΨ
  have hyR_int : IsIntegral FM yR := isIntegral_weierstrass_y WM₀ hxR_alg.isIntegral hnsR.1
  let F' : IntermediateField FM FN := IntermediateField.adjoin FM ({xR, yR} : Set FN)
  have _ : FiniteDimensional FM F' := IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
    rcases hz with rfl | rfl
    · exact hxR_alg.isIntegral
    · exact hyR_int
  have hmemAB := mem_intermediateField_tateCoeffs WM₀ hnsR F'
    (IntermediateField.subset_adjoin FM _ (Set.mem_insert xR {yR}))
    (IntermediateField.subset_adjoin FM _ (Set.mem_insert_of_mem xR rfl))
  obtain ⟨hAB_A, hAB_B⟩ := Prod.mk.inj hAB_R
  have htop : F' = ⊤ := by
    rw [eq_top_iff]; intro z _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Y1CoordRing K N) z
    have hpre := exists_preimage_y1CoordRing φ h4N
      ((algebraMap FM F').comp (algebraMap K FM)) F'.val.toRingHom
      (RingHom.ext fun r ↦ (y1FunctionFieldDegeneracyHom φ h4M hMN).commutes r)
      ⟨algebraMap (Y1CoordRing K N) FN (y1CoordA K N h4N), hAB_A.symm ▸ hmemAB.1⟩
      ⟨algebraMap (Y1CoordRing K N) FN (y1CoordB K N h4N), hAB_B.symm ▸ hmemAB.2⟩ rfl rfl
    obtain ⟨ea, hea⟩ := hpre a; obtain ⟨eb, heb⟩ := hpre b
    exact div_mem (hea ▸ ea.2) (heb ▸ eb.2)
  exact Module.Finite.equiv (IntermediateField.topEquiv.symm.trans
    (IntermediateField.equivOfEq htop.symm)).toLinearEquiv.symm

/-- **Finiteness of the Modular Function-Field Tower Extension**
`[Y1FunctionField K N : Y1FunctionField K M] < ∞` (`M ∣ N`, `4 ≤ M`). -/
theorem finiteDimensional_y1FunctionField_degeneracy {K : Type} [Field K] (φ : K →+* ℂ) {M N : ℕ}
    [NeZero M] [NeZero N] (h4M : 4 ≤ M) (hMN : M ∣ N) :
    let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
    let _ := (y1FunctionFieldDegeneracyHom φ h4M hMN).toRingHom.toAlgebra
    FiniteDimensional (Y1FunctionField K M) (Y1FunctionField K N) := by
  classical
  intro h4N _ _ _
  let FM := Y1FunctionField K M; let FN := Y1FunctionField K N
  have hNK : IsUnit (N : K) := isUnit_natCast_of_ringHom_complex φ N
  have hNF : IsUnit (N : FN) := by simpa using hNK.map (algebraMap K FN)
  let ιN : Y1CoordRing K N →ₐ[K] FN := IsScalarTower.toAlgHom K (Y1CoordRing K N) FN
  let ψN : Y1CoordRing FN N →ₐ[FN] FN := liftY1PointToField N h4N hNK ιN
  have hψN_A : ψN (y1CoordA FN N h4N) = ιN (y1CoordA K N h4N) := by
    rw [← y1CoordRingMap_y1CoordA (algebraMap K FN) N h4N, liftY1PointToField_y1CoordRingMap]
  have hψN_B : ψN (y1CoordB FN N h4N) = ιN (y1CoordB K N h4N) := by
    rw [← y1CoordRingMap_y1CoordB (algebraMap K FN) N h4N, liftY1PointToField_y1CoordRingMap]
  have hψN_deg : ∀ x : Y1CoordRing K M,
      ψN (y1TowerDegeneracyHom FN h4M hMN (y1CoordRingMap (algebraMap K FN) M h4M x)) =
        algebraMap FM FN (algebraMap (Y1CoordRing K M) FM x) := fun x ↦ by
    rw [← y1CoordRingMap_y1TowerDegeneracyHom (algebraMap K FN) h4M hMN,
      liftY1PointToField_y1CoordRingMap]
    exact (y1FunctionFieldDegeneracyHom_algebraMap φ h4M hMN x).symm
  have hψN_degA : ψN (y1TowerDegeneracyHom FN h4M hMN (y1CoordA FN M h4M)) =
      algebraMap FM FN (algebraMap (Y1CoordRing K M) FM (y1CoordA K M h4M)) := by
    simpa only [y1CoordRingMap_y1CoordA] using hψN_deg (y1CoordA K M h4M)
  have hψN_degB : ψN (y1TowerDegeneracyHom FN h4M hMN (y1CoordB FN M h4M)) =
      algebraMap FM FN (algebraMap (Y1CoordRing K M) FM (y1CoordB K M h4M)) := by
    simpa only [y1CoordRingMap_y1CoordB] using hψN_deg (y1CoordB K M h4M)
  have hcoeff := eval_y1TowerDegeneracyHom_eq_tateCoeffs h4M hMN hNF ψN
  let WN := WeierstrassCurve.tateNormalForm (ψN (y1CoordA FN N h4N)) (ψN (y1CoordB FN N h4N))
  have hbN : ψN (y1CoordB FN N h4N) ≠ 0 := ((isUnit_y1CoordB FN N h4N).map ψN).ne_zero
  let PN : WN.toAffine.Point := .some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero _ hbN)
  have hexN := eval_y1Coord_mem_tateNormalFormExactOrder FN N h4N hNF ψN
  have hordN : addOrderOf PN = N := addOrderOf_tateNormalForm_zero' hbN hexN
  have hordQ : addOrderOf ((N / M) • PN) = M := addOrderOf_div_nsmul hMN hordN
  obtain ⟨_, C, hC⟩ := PointedWeierstrassCurve.exists_smul_eq_tateNormalForm ⟨WN, (N / M) • PN⟩
    (nsmul_ne_zero_of_lt_addOrderOf two_ne_zero (by rw [hordQ]; omega))
    (nsmul_ne_zero_of_lt_addOrderOf three_ne_zero (by rw [hordQ]; omega))
  let WM₀ : WeierstrassCurve FM := (y1UniversalCurve K M h4M).map (algebraMap (Y1CoordRing K M) FM)
  let WM : WeierstrassCurve FN := WM₀.map (algebraMap FM FN)
  have hC_curve : C • WN = WM := by
    have h1 := congrArg PointedWeierstrassCurve.curve hC
    rw [PointedWeierstrassCurve.smul_curve, PointedWeierstrassCurve.tateNormalForm_curve,
      ← congrArg Prod.fst hcoeff, ← congrArg Prod.snd hcoeff, hψN_degA, hψN_degB] at h1
    exact h1.trans (by simp [WM, WM₀, y1UniversalCurve_def, WeierstrassCurve.map_tateNormalForm])
  let R : WM.toAffine.Point :=
    cast (congrArg (fun V : WeierstrassCurve FN ↦ V.toAffine.Point) hC_curve)
      ((Affine.Point.equivVariableChange WN C).symm PN)
  have hR_ord : addOrderOf R = N := by
    rw [castPoint_addOrderOf hC_curve, ← Affine.Point.coe_addEquivVariableChange_symm,
      ← AddEquiv.coe_toAddMonoidHom,
      addOrderOf_injective _ (Affine.Point.addEquivVariableChange WN C).symm.injective, hordN]
  have hR_ne : R ≠ 0 := by intro h0; rw [h0, addOrderOf_zero] at hR_ord; omega
  obtain ⟨xR, yR, hnsR, hR_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero hR_ne
  have hAB_R : (algebraMap (Y1CoordRing K N) FN (y1CoordA K N h4N),
      algebraMap (Y1CoordRing K N) FN (y1CoordB K N h4N)) =
      (⟨WM, .some xR yR hnsR⟩ : PointedWeierstrassCurve FN).tateNormalFormCoeffs := by
    rw [← hR_eq, show algebraMap (Y1CoordRing K N) FN (y1CoordA K N h4N) = ιN _ from rfl,
      show algebraMap (Y1CoordRing K N) FN (y1CoordB K N h4N) = ιN _ from rfl, ← hψN_A, ← hψN_B,
      ← PointedWeierstrassCurve.tateNormalFormCoeffs_tateNormalForm (ψN (y1CoordA FN N h4N)) hbN,
      ← PointedWeierstrassCurve.tateNormalFormCoeffs_smul C]
    congr 1; rw [PointedWeierstrassCurve.tateNormalForm_def]
    apply PointedWeierstrassCurve.ext_cast hC_curve; rfl
  exact finiteDimensional_y1FunctionField_of_torsion_point φ h4M hMN xR yR hnsR
    ((eval_ΨSq_eq_zero_iff_zsmul_eq_zero WM hnsR (N : ℤ)).mpr
      (zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mpr (by
        rw [← hR_eq, natCast_zsmul]
        exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq hR_ord))))
    hAB_R

end DegeneracyTower

/-! ### 2. Geometric Moduli Classification of Modular-Tower Embeddings -/

section EmbeddingsModuli

/-- Characteristic zero of `Y1FunctionField K L` when `K` embeds into `ℂ`. -/
theorem charZero_y1FunctionField {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    CharZero (Y1FunctionField K L) := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  refine ⟨fun a b h ↦ ?_⟩
  have hK : (a : K) = (b : K) := (algebraMap K (Y1FunctionField K L)).injective (by simpa using h)
  exact Nat.cast_injective (by simpa using congrArg φ hK : (a : ℂ) = (b : ℂ))

private theorem existsUnique_lift_y1CoordHom {K Ω : Type} [Field K] [Field Ω] (φ : K →+* ℂ)
    {M N : ℕ} [NeZero M] [NeZero N] (h4M : 4 ≤ M) (hMN : M ∣ N)
    [Algebra (let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
      Y1FunctionField K M) Ω]
    (ψ : Y1CoordRing K N →+* Ω)
    (hψM : ∀ y : Y1CoordRing K M,
      let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
      ψ (y1TowerDegeneracyHom K h4M hMN y) =
        algebraMap (Y1FunctionField K M) Ω (algebraMap (Y1CoordRing K M) (Y1FunctionField K M) y)) :
    let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
    let _ := (y1FunctionFieldDegeneracyHom φ h4M hMN).toRingHom.toAlgebra
    ∃! σ : Y1FunctionField K N →ₐ[Y1FunctionField K M] Ω,
      ∀ x : Y1CoordRing K N, σ (algebraMap (Y1CoordRing K N) (Y1FunctionField K N) x) = ψ x := by
  classical
  let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
  set FN := Y1FunctionField K N; set FM := Y1FunctionField K M
  let _ := (y1FunctionFieldDegeneracyHom φ h4M hMN).toRingHom.toAlgebra
  have _ : FiniteDimensional FM FN := finiteDimensional_y1FunctionField_degeneracy φ h4M hMN
  have hψ_inj : Function.Injective ψ := (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
    by_contra hx0
    set x' : FN := algebraMap (Y1CoordRing K N) FN x
    have hx'0 : x' ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ FN)).mpr hx0
    set p := minpoly FM x'
    have hp_irr : Irreducible p :=
      minpoly.irreducible ((Algebra.IsIntegral.of_finite FM FN).isIntegral x')
    have hp0_ne : p.coeff 0 ≠ 0 := fun h0 ↦ by
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
      rcases hp_irr.isUnit_or_isUnit hq with hu | hu
      · exact Polynomial.not_isUnit_X hu
      · have hev : x' * Polynomial.aeval x' q = 0 := by
          simpa [map_mul, Polynomial.aeval_X] using
            (congrArg (Polynomial.aeval x') hq).symm.trans (minpoly.aeval FM x')
        have hq0 : Polynomial.aeval x' q = 0 := (mul_eq_zero.mp hev).resolve_left hx'0
        obtain ⟨c, hcU, hc⟩ := Polynomial.isUnit_iff.mp hu
        rw [← hc] at hq0; simp [hcU.ne_zero] at hq0
    obtain ⟨⟨d, hd⟩, hmult⟩ := IsLocalization.exist_integer_multiples
      (nonZeroDivisors (Y1CoordRing K M)) (Finset.image p.coeff (Finset.range (p.natDegree + 1))) id
    have hc_ex : ∀ k ∈ Finset.range (p.natDegree + 1),
        ∃ c : Y1CoordRing K M, algebraMap (Y1CoordRing K M) FM c =
          algebraMap (Y1CoordRing K M) FM d * p.coeff k := fun k hk ↦ by
      obtain ⟨c, hc⟩ := hmult (p.coeff k) (Finset.mem_image_of_mem _ hk)
      exact ⟨c, by simpa [Algebra.smul_def] using hc⟩
    choose c hc using hc_ex
    have hrel_FN : algebraMap (Y1CoordRing K N) FN
        (∑ k ∈ (Finset.range (p.natDegree + 1)).attach,
          y1TowerDegeneracyHom K h4M hMN (c k.1 k.2) * x ^ k.1) = 0 := by
      rw [map_sum]
      have hsum : ∑ k ∈ (Finset.range (p.natDegree + 1)).attach,
          algebraMap (Y1CoordRing K N) FN
            (y1TowerDegeneracyHom K h4M hMN (c k.1 k.2) * x ^ k.1) =
          algebraMap FM FN (algebraMap (Y1CoordRing K M) FM d) * Polynomial.aeval x' p := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum,
          ← Finset.sum_attach (Finset.range (p.natDegree + 1))
            (fun k ↦ algebraMap FM FN (algebraMap (Y1CoordRing K M) FM d) *
              (algebraMap FM FN (p.coeff k) * x' ^ k))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul, map_pow, ← y1FunctionFieldDegeneracyHom_algebraMap φ h4M hMN]
        change algebraMap FM FN (algebraMap (Y1CoordRing K M) FM (c k.1 k.2)) * x' ^ k.1 = _
        rw [hc k.1 k.2, map_mul, mul_assoc]
      rw [hsum, minpoly.aeval, mul_zero]
    have hrel := IsFractionRing.injective (Y1CoordRing K N) FN (hrel_FN.trans (map_zero _).symm)
    have h0mem : 0 ∈ Finset.range (p.natDegree + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have hψ0 := congrArg ψ hrel
    rw [map_zero, map_sum, Finset.sum_eq_single ⟨0, h0mem⟩] at hψ0
    · rw [pow_zero, mul_one, hψM] at hψ0
      have hc0 : c 0 h0mem = 0 := (IsFractionRing.injective (Y1CoordRing K M) FM)
        (((algebraMap FM Ω).injective (hψ0.trans (map_zero _).symm)).trans (map_zero _).symm)
      have hmul0 := hc 0 h0mem; rw [hc0, map_zero] at hmul0
      have hd0 : algebraMap (Y1CoordRing K M) FM d ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ FM)).mpr (nonZeroDivisors.ne_zero hd)
      exact mul_ne_zero hd0 hp0_ne hmul0.symm
    · intro k _ hk0
      have hk : k.1 ≠ 0 := fun h ↦ hk0 (Subtype.ext h)
      rw [map_mul, map_pow, hx, zero_pow hk, mul_zero]
    · intro h0; exact absurd (Finset.mem_attach _ ⟨0, h0mem⟩) h0
  let σR : FN →+* Ω := IsFractionRing.lift hψ_inj
  have hσM : ∀ z : FM, σR (algebraMap FM FN z) = algebraMap FM Ω z := fun z ↦ by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Y1CoordRing K M) z
    rw [map_div₀, map_div₀, map_div₀]
    have hs : ∀ y : Y1CoordRing K M,
        σR (algebraMap FM FN (algebraMap (Y1CoordRing K M) FM y)) =
          algebraMap FM Ω (algebraMap (Y1CoordRing K M) FM y) := fun y ↦ by
      change σR (y1FunctionFieldDegeneracyHom φ h4M hMN (algebraMap _ FM y)) = _
      rw [y1FunctionFieldDegeneracyHom_algebraMap, IsFractionRing.lift_algebraMap, hψM]
    rw [hs a, hs b]
  refine ⟨{ toRingHom := σR, commutes' := hσM }, fun x ↦ IsFractionRing.lift_algebraMap hψ_inj x,
    fun σ' hσ' ↦ AlgHom.ext fun z ↦ ?_⟩
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Y1CoordRing K N) z
  rw [map_div₀, map_div₀, hσ' a, hσ' b]
  exact congrArg₂ (· / ·) (IsFractionRing.lift_algebraMap hψ_inj a).symm
    (IsFractionRing.lift_algebraMap hψ_inj b).symm

/-- Universal elliptic curve over a `Y1FunctionField K M`-algebra `Ω`. -/
@[expose] def y1CurveOver {K Ω : Type} [Field K] [Field Ω] (φ : K →+* ℂ) (M : ℕ) [NeZero M]
    (h4M : 4 ≤ M)
    [Algebra (let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
      Y1FunctionField K M) Ω] : WeierstrassCurve Ω :=
  let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
  (y1UniversalCurve K M h4M).map
    ((algebraMap (Y1FunctionField K M) Ω).comp (algebraMap (Y1CoordRing K M) (Y1FunctionField K M)))

/-- Tate normal form identification of `y1CurveOver`. -/
theorem y1CurveOver_eq_tateNormalForm {K Ω : Type} [Field K] [Field Ω] (φ : K →+* ℂ)
    (M : ℕ) [NeZero M] (h4M : 4 ≤ M)
    [Algebra (let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
      Y1FunctionField K M) Ω] :
    let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
    let ιM := (algebraMap (Y1FunctionField K M) Ω).comp
      (algebraMap (Y1CoordRing K M) (Y1FunctionField K M))
    y1CurveOver φ M h4M (Ω := Ω) =
      WeierstrassCurve.tateNormalForm (ιM (y1CoordA K M h4M)) (ιM (y1CoordB K M h4M)) := by
  let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
  rw [y1CurveOver, y1UniversalCurve_def, WeierstrassCurve.map_tateNormalForm]

/-- Ellipticity of `y1CurveOver`. -/
theorem isElliptic_y1CurveOver {K Ω : Type} [Field K] [Field Ω] (φ : K →+* ℂ) (M : ℕ)
    [NeZero M] (h4M : 4 ≤ M)
    [Algebra (let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
      Y1FunctionField K M) Ω] : (y1CurveOver φ M h4M (Ω := Ω)).IsElliptic :=
  let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
  ⟨by rw [y1CurveOver, WeierstrassCurve.map_Δ]; exact (isUnit_y1UniversalCurve_Δ K M h4M).map _⟩

/-- Universal order-`M` point `(0, 0)` on `y1CurveOver`. -/
@[expose] def y1PointOver {K Ω : Type} [Field K] [Field Ω] (φ : K →+* ℂ) (M : ℕ) [NeZero M]
    (h4M : 4 ≤ M)
    [Algebra (let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
      Y1FunctionField K M) Ω] : (y1CurveOver φ M h4M (Ω := Ω)).toAffine.Point :=
  let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
  let ιM := (algebraMap (Y1FunctionField K M) Ω).comp
    (algebraMap (Y1CoordRing K M) (Y1FunctionField K M))
  .some 0 0 ((y1CurveOver_eq_tateNormalForm φ M h4M (Ω := Ω)).symm ▸
    WeierstrassCurve.nonsingular_tateNormalForm_zero _ (((isUnit_y1CoordB K M h4M).map ιM).ne_zero))

private theorem y1PointOver_pointed_eq {K Ω : Type} [Field K] [Field Ω] (φ : K →+* ℂ) (M : ℕ)
    [NeZero M] (h4M : 4 ≤ M)
    [Algebra (let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
      Y1FunctionField K M) Ω] :
    (⟨y1CurveOver φ M h4M (Ω := Ω), y1PointOver φ M h4M⟩ : PointedWeierstrassCurve Ω) =
      PointedWeierstrassCurve.tateNormalForm
        (((algebraMap (Y1FunctionField K M) Ω).comp
          (algebraMap (Y1CoordRing K M) (Y1FunctionField K M))) (y1CoordA K M h4M))
        (((isUnit_y1CoordB K M h4M).map ((algebraMap (Y1FunctionField K M) Ω).comp
          (algebraMap (Y1CoordRing K M) (Y1FunctionField K M)))).ne_zero) := by
  let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
  rw [PointedWeierstrassCurve.tateNormalForm_def]
  have hW := y1CurveOver_eq_tateNormalForm φ M h4M (Ω := Ω)
  exact PointedWeierstrassCurve.ext_cast hW (castPoint_some hW _ _)

/-- Exact order of `y1PointOver` equals `M`. -/
theorem y1PointOver_addOrderOf {K Ω : Type} [Field K] [Field Ω] [DecidableEq Ω]
    (φ : K →+* ℂ) (M : ℕ) [NeZero M] (h4M : 4 ≤ M)
    [Algebra (let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
      Y1FunctionField K M) Ω] :
    addOrderOf (y1PointOver φ M h4M (Ω := Ω)) = M := by
  let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
  set FM := Y1FunctionField K M
  let _ : Algebra K Ω := ((algebraMap FM Ω).comp (algebraMap K FM)).toAlgebra
  let ιM : Y1CoordRing K M →ₐ[K] Ω :=
    { toRingHom := (algebraMap FM Ω).comp (algebraMap (Y1CoordRing K M) FM), commutes' _ := rfl }
  have hMK : IsUnit (M : K) := isUnit_natCast_of_ringHom_complex φ M
  have hMΩ : IsUnit (M : Ω) := by simpa using hMK.map (algebraMap K Ω)
  let ψM := liftY1PointToField M h4M hMK ιM
  have hex := eval_y1Coord_mem_tateNormalFormExactOrder Ω M h4M hMΩ ψM
  rw [show ψM (y1CoordA Ω M h4M) = ιM (y1CoordA K M h4M) by
      rw [← y1CoordRingMap_y1CoordA (algebraMap K Ω) M h4M, liftY1PointToField_y1CoordRingMap],
    show ψM (y1CoordB Ω M h4M) = ιM (y1CoordB K M h4M) by
      rw [← y1CoordRingMap_y1CoordB (algebraMap K Ω) M h4M, liftY1PointToField_y1CoordRingMap]]
    at hex
  have hW := y1CurveOver_eq_tateNormalForm φ M h4M (Ω := Ω)
  have hord := addOrderOf_tateNormalForm_zero'
    (((isUnit_y1CoordB K M h4M).map ιM.toRingHom).ne_zero) hex
  rw [← castPoint_addOrderOf hW.symm] at hord; rwa [castPoint_some hW.symm _ _] at hord

private theorem y1PointOver_tateCoeffs {K Ω : Type} [Field K] [Field Ω] (φ : K →+* ℂ) (M : ℕ)
    [NeZero M] (h4M : 4 ≤ M)
    [Algebra (let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
      Y1FunctionField K M) Ω] :
    let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
    let ιM := (algebraMap (Y1FunctionField K M) Ω).comp
      (algebraMap (Y1CoordRing K M) (Y1FunctionField K M))
    (⟨y1CurveOver φ M h4M (Ω := Ω), y1PointOver φ M h4M⟩ :
      PointedWeierstrassCurve Ω).tateNormalFormCoeffs =
      (ιM (y1CoordA K M h4M), ιM (y1CoordB K M h4M)) := by
  let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
  dsimp only
  rw [y1PointOver_pointed_eq φ M h4M, PointedWeierstrassCurve.tateNormalFormCoeffs_tateNormalForm]

private theorem emb_exists_torsion_lift {K Ω : Type} [Field K] [Field Ω] [DecidableEq Ω]
    (φ : K →+* ℂ) {M N : ℕ} [NeZero M] [NeZero N] (h4M : 4 ≤ M) (hMN : M ∣ N)
    [Algebra (let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
      Y1FunctionField K M) Ω] :
    let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
    let _ := (y1FunctionFieldDegeneracyHom φ h4M hMN).toRingHom.toAlgebra
    ∀ σ : Y1FunctionField K N →ₐ[Y1FunctionField K M] Ω,
      ∃ (R : (y1CurveOver φ M h4M (Ω := Ω)).toAffine.Point),
        ((N / M : ℕ) : ℤ) • R = y1PointOver φ M h4M ∧ addOrderOf R = N ∧
        (⟨y1CurveOver φ M h4M (Ω := Ω), R⟩ : PointedWeierstrassCurve Ω).tateNormalFormCoeffs =
          (σ (algebraMap (Y1CoordRing K N) (Y1FunctionField K N) (y1CoordA K N h4N)),
           σ (algebraMap (Y1CoordRing K N) (Y1FunctionField K N) (y1CoordB K N h4N))) ∧
        (∀ (c : ℕ) (hc : Nat.Coprime c (6 * N)) (a : ℤ) (ha : ¬((N : ℤ) ∣ a))
            (xa ya : Ω) (hnsa : (y1CurveOver φ M h4M (Ω := Ω)).toAffine.Nonsingular xa ya),
          a • R = .some xa ya hnsa →
          ∀ (hψc : IsUnit (((y1CurveOver φ M h4M (Ω := Ω)).ψ c).evalEval xa ya)),
            σ (y1SiegelUnitField φ N h4N c hc a ha : Y1FunctionField K N) =
              (katoTheta (y1CurveOver φ M h4M (Ω := Ω)) c xa ya
                (isElliptic_y1CurveOver φ M h4M).isUnit hψc : Ω)) := by
  have h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
  let _ := (y1FunctionFieldDegeneracyHom φ h4M hMN).toRingHom.toAlgebra
  set FM := Y1FunctionField K M; set FN := Y1FunctionField K N
  dsimp only; intro σ
  let _ : Algebra K Ω := ((algebraMap FM Ω).comp (algebraMap K FM)).toAlgebra
  have hNK : IsUnit (N : K) := isUnit_natCast_of_ringHom_complex φ N
  have hNΩ : IsUnit (N : Ω) := by simpa using hNK.map (algebraMap K Ω)
  let ψK : Y1CoordRing K N →ₐ[K] Ω :=
    { toRingHom := σ.toRingHom.comp (algebraMap (Y1CoordRing K N) FN)
      commutes' r := by
        change σ (algebraMap (Y1CoordRing K N) FN (algebraMap K _ r)) =
          algebraMap FM Ω (algebraMap K FM r)
        rw [← IsScalarTower.algebraMap_apply K (Y1CoordRing K N) FN,
          show algebraMap K FN r = algebraMap FM FN (algebraMap K FM r) from
            ((y1FunctionFieldDegeneracyHom φ h4M hMN).commutes r).symm, σ.commutes] }
  let ψΩ : Y1CoordRing Ω N →ₐ[Ω] Ω := liftY1PointToField N h4N hNK ψK
  set Wσ := WeierstrassCurve.tateNormalForm (ψΩ (y1CoordA Ω N h4N)) (ψΩ (y1CoordB Ω N h4N))
  have hbσ : ψΩ (y1CoordB Ω N h4N) ≠ 0 := ((isUnit_y1CoordB Ω N h4N).map ψΩ).ne_zero
  have hnsσ : Wσ.toAffine.Nonsingular 0 0 := WeierstrassCurve.nonsingular_tateNormalForm_zero _ hbσ
  set Pσ : Wσ.toAffine.Point := .some 0 0 hnsσ
  have hordσ : addOrderOf Pσ = N := addOrderOf_tateNormalForm_zero' hbσ
    (eval_y1Coord_mem_tateNormalFormExactOrder Ω N h4N hNΩ ψΩ)
  have hordQ : addOrderOf ((N / M) • Pσ) = M := addOrderOf_div_nsmul hMN hordσ
  have hcoeff := eval_y1TowerDegeneracyHom_eq_tateCoeffs h4M hMN hNΩ ψΩ
  set ιM := (algebraMap FM Ω).comp (algebraMap (Y1CoordRing K M) FM)
  have hdeg : ∀ x : Y1CoordRing K M,
      ψΩ (y1TowerDegeneracyHom Ω h4M hMN (y1CoordRingMap (algebraMap K Ω) M h4M x)) = ιM x :=
    fun x ↦ by
      rw [← y1CoordRingMap_y1TowerDegeneracyHom (algebraMap K Ω) h4M hMN,
        liftY1PointToField_y1CoordRingMap]
      change σ (algebraMap (Y1CoordRing K N) FN (y1TowerDegeneracyHom K h4M hMN x)) = _
      rw [← y1FunctionFieldDegeneracyHom_algebraMap φ h4M hMN]; exact σ.commutes _
  have hdegA : ψΩ (y1TowerDegeneracyHom Ω h4M hMN (y1CoordA Ω M h4M)) = ιM (y1CoordA K M h4M) := by
    simpa only [y1CoordRingMap_y1CoordA] using hdeg (y1CoordA K M h4M)
  have hdegB : ψΩ (y1TowerDegeneracyHom Ω h4M hMN (y1CoordB Ω M h4M)) = ιM (y1CoordB K M h4M) := by
    simpa only [y1CoordRingMap_y1CoordB] using hdeg (y1CoordB K M h4M)
  obtain ⟨hbC, C, hC⟩ := PointedWeierstrassCurve.exists_smul_eq_tateNormalForm ⟨Wσ, (N / M) • Pσ⟩
    (nsmul_ne_zero_of_lt_addOrderOf two_ne_zero (by rw [hordQ]; omega))
    (nsmul_ne_zero_of_lt_addOrderOf three_ne_zero (by rw [hordQ]; omega))
  have hbM : ιM (y1CoordB K M h4M) ≠ 0 := ((isUnit_y1CoordB K M h4M).map ιM).ne_zero
  have hC_M : C • (⟨Wσ, (N / M) • Pσ⟩ : PointedWeierstrassCurve Ω) =
      ⟨y1CurveOver φ M h4M (Ω := Ω), y1PointOver φ M h4M⟩ :=
    hC.trans ((tateNormalForm_congr hbC hbM ((congrArg Prod.fst hcoeff).symm.trans hdegA)
      ((congrArg Prod.snd hcoeff).symm.trans hdegB)).trans (y1PointOver_pointed_eq φ M h4M).symm)
  have hC_curve : C • Wσ = y1CurveOver φ M h4M (Ω := Ω) :=
    congrArg PointedWeierstrassCurve.curve hC_M
  let R : (y1CurveOver φ M h4M (Ω := Ω)).toAffine.Point :=
    cast (congrArg (fun V : WeierstrassCurve Ω ↦ V.toAffine.Point) hC_curve)
      ((Affine.Point.equivVariableChange Wσ C).symm Pσ)
  have hA : ψΩ (y1CoordA Ω N h4N) = σ (algebraMap (Y1CoordRing K N) FN (y1CoordA K N h4N)) := by
    rw [← y1CoordRingMap_y1CoordA (algebraMap K Ω) N h4N, liftY1PointToField_y1CoordRingMap]; rfl
  have hB : ψΩ (y1CoordB Ω N h4N) = σ (algebraMap (Y1CoordRing K N) FN (y1CoordB K N h4N)) := by
    rw [← y1CoordRingMap_y1CoordB (algebraMap K Ω) N h4N, liftY1PointToField_y1CoordRingMap]; rfl
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · rw [natCast_zsmul, ← castPoint_nsmul hC_curve, ← Affine.Point.coe_addEquivVariableChange_symm,
      ← map_nsmul, Affine.Point.coe_addEquivVariableChange_symm]
    simpa [PointedWeierstrassCurve.smul_point] using castPoint_of_pointed_eq hC_M
  · rw [castPoint_addOrderOf hC_curve, ← Affine.Point.coe_addEquivVariableChange_symm,
      ← AddEquiv.coe_toAddMonoidHom,
      addOrderOf_injective _ (Affine.Point.addEquivVariableChange Wσ C).symm.injective, hordσ]
  · have hCR : C • PointedWeierstrassCurve.tateNormalForm (ψΩ (y1CoordA Ω N h4N)) hbσ =
        ⟨y1CurveOver φ M h4M (Ω := Ω), R⟩ := by
      rw [PointedWeierstrassCurve.tateNormalForm_def]
      exact PointedWeierstrassCurve.ext_cast hC_curve rfl
    rw [← hCR, PointedWeierstrassCurve.tateNormalFormCoeffs_smul,
      PointedWeierstrassCurve.tateNormalFormCoeffs_tateNormalForm, hA, hB]
  · intro c hc a ha xa ya hnsa haR hψc
    have hWσ_ell : Wσ.IsElliptic := ⟨by
      have h1 := (isUnit_tateNormalForm_y1Coord_Δ Ω N h4N).map ψΩ.toRingHom
      rwa [← WeierstrassCurve.map_Δ, WeierstrassCurve.map_tateNormalForm] at h1⟩
    have _ : (y1CurveOver φ M h4M (Ω := Ω)).IsElliptic := isElliptic_y1CurveOver φ M h4M
    obtain ⟨xaσ, yaσ, hnsaσ, haPσ⟩ := Affine.Point.exists_eq_some_of_ne_zero (by
      intro h0; exact ha (hordσ ▸ addOrderOf_dvd_iff_zsmul_eq_zero.mpr h0) : a • Pσ ≠ 0)
    have hCa : C • (⟨Wσ, .some xaσ yaσ hnsaσ⟩ : PointedWeierstrassCurve Ω) =
        ⟨y1CurveOver φ M h4M (Ω := Ω), .some xa ya hnsa⟩ := by
      apply PointedWeierstrassCurve.ext_cast hC_curve
      rw [PointedWeierstrassCurve.smul_point, ← haPσ,
        ← Affine.Point.coe_addEquivVariableChange_symm, map_zsmul,
        Affine.Point.coe_addEquivVariableChange_symm, castPoint_zsmul hC_curve, haR]
    have hψσ : IsUnit ((Wσ.ψ c).evalEval xaσ yaσ) := by
      refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
      have hc0 : (c : ℤ) • Affine.Point.some xaσ yaσ hnsaσ = 0 :=
        zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mp
          (zsmul_eq_zero_of_evalEval_ψ_eq_zero Wσ hnsaσ c h0)
      rw [← haPσ, ← mul_zsmul] at hc0
      exact not_dvd_mul_of_coprime hc ha (hordσ ▸ addOrderOf_dvd_iff_zsmul_eq_zero.mpr hc0)
    have hσu : σ (y1SiegelUnitField φ N h4N c hc a ha : FN) =
        ψΩ (y1SiegelUnit Ω N h4N hNΩ c hc a ha : Y1CoordRing Ω N) := by
      change ψK (y1SiegelUnit K N h4N hNK c hc a ha : Y1CoordRing K N) = _
      rw [← liftY1PointToField_y1CoordRingMap N h4N hNK ψK]
      have hm := congrArg Units.val (y1SiegelUnit_map (algebraMap K Ω) N h4N hNK c hc a ha)
      exact congrArg ψΩ (by simpa only [Units.coe_map, MonoidHom.coe_ofClass] using hm)
    rw [hσu, eval_y1SiegelUnit_eq_katoTheta N h4N hNΩ ψΩ c hc a ha xaσ yaσ hnsaσ haPσ
      Wσ.isUnit_Δ hψσ]
    exact congrArg Units.val (katoTheta_eq_of_pointed_smul C hnsaσ hnsa hCa
      (hc.coprime_dvd_right (dvd_mul_right 6 N)) hψσ hψc).symm

private theorem torsion_lift_exists_emb {K Ω : Type} [Field K] [Field Ω] [DecidableEq Ω]
    (φ : K →+* ℂ) {M N : ℕ} [NeZero M] [NeZero N] (h4M : 4 ≤ M) (hMN : M ∣ N)
    [Algebra (let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
      Y1FunctionField K M) Ω]
    (R : (y1CurveOver φ M h4M (Ω := Ω)).toAffine.Point)
    (hRM : ((N / M : ℕ) : ℤ) • R = y1PointOver φ M h4M) (hRord : addOrderOf R = N) :
    let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
    let _ := (y1FunctionFieldDegeneracyHom φ h4M hMN).toRingHom.toAlgebra
    ∃! σ : Y1FunctionField K N →ₐ[Y1FunctionField K M] Ω,
      (σ (algebraMap (Y1CoordRing K N) (Y1FunctionField K N) (y1CoordA K N h4N)),
       σ (algebraMap (Y1CoordRing K N) (Y1FunctionField K N) (y1CoordB K N h4N))) =
        (⟨y1CurveOver φ M h4M (Ω := Ω), R⟩ : PointedWeierstrassCurve Ω).tateNormalFormCoeffs := by
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
  have h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
  let _ := (y1FunctionFieldDegeneracyHom φ h4M hMN).toRingHom.toAlgebra
  set FM := Y1FunctionField K M; set FN := Y1FunctionField K N
  let _ : Algebra K Ω := ((algebraMap FM Ω).comp (algebraMap K FM)).toAlgebra
  have hNK : IsUnit (N : K) := isUnit_natCast_of_ringHom_complex φ N
  have hMK : IsUnit (M : K) := isUnit_natCast_of_ringHom_complex φ M
  have hNΩ : IsUnit (N : Ω) := by simpa using hNK.map (algebraMap K Ω)
  have hMΩ : IsUnit (M : Ω) := by simpa using hMK.map (algebraMap K Ω)
  let WM := y1CurveOver φ M h4M (Ω := Ω)
  have hXR : (⟨WM, R⟩ : PointedWeierstrassCurve Ω) ∈ PointedWeierstrassCurve.exactOrder Ω N :=
    (PointedWeierstrassCurve.mem_exactOrder_iff _).mpr ⟨isElliptic_y1CurveOver φ M h4M, hRord⟩
  obtain ⟨ψΩ, ⟨hψΩA, hψΩB⟩, -⟩ :=
    existsUnique_y1CoordRing_algHom_of_tateNormalFormExactOrder Ω N h4N hNΩ
      (PointedWeierstrassCurve.tateNormalFormCoeffs_mem_tateNormalFormExactOrder h4N hXR)
  let ψK : Y1CoordRing K N →+* Ω := ψΩ.toRingHom.comp (y1CoordRingMap (algebraMap K Ω) N h4N)
  have hψM : ∀ y : Y1CoordRing K M,
      ψK (y1TowerDegeneracyHom K h4M hMN y) =
        algebraMap FM Ω (algebraMap (Y1CoordRing K M) FM y) := by
    have hcoeff := eval_y1TowerDegeneracyHom_eq_tateCoeffs h4M hMN hNΩ ψΩ
    obtain ⟨hbR, C, hC⟩ := PointedWeierstrassCurve.exists_smul_eq_tateNormalForm ⟨WM, R⟩
      (nsmul_ne_zero_of_lt_addOrderOf two_ne_zero (by rw [hRord]; omega))
      (nsmul_ne_zero_of_lt_addOrderOf three_ne_zero (by rw [hRord]; omega))
    have hbψ : ψΩ (y1CoordB Ω N h4N) ≠ 0 := ((isUnit_y1CoordB Ω N h4N).map ψΩ).ne_zero
    have hC' : C • (⟨WM, R⟩ : PointedWeierstrassCurve Ω) =
        ⟨WeierstrassCurve.tateNormalForm (ψΩ (y1CoordA Ω N h4N)) (ψΩ (y1CoordB Ω N h4N)),
          .some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero _ hbψ)⟩ := by
      have h1 := hC.trans (tateNormalForm_congr hbR hbψ hψΩA.symm hψΩB.symm)
      rwa [PointedWeierstrassCurve.tateNormalForm_def] at h1
    have hcurve : C • WM = WeierstrassCurve.tateNormalForm (ψΩ (y1CoordA Ω N h4N))
        (ψΩ (y1CoordB Ω N h4N)) := congrArg PointedWeierstrassCurve.curve hC'
    have hC_mul : C • (⟨WM, y1PointOver φ M h4M⟩ : PointedWeierstrassCurve Ω) =
        ⟨WeierstrassCurve.tateNormalForm (ψΩ (y1CoordA Ω N h4N)) (ψΩ (y1CoordB Ω N h4N)),
          (N / M) • .some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero _ hbψ)⟩ := by
      apply PointedWeierstrassCurve.ext_cast hcurve
      rw [PointedWeierstrassCurve.smul_point, ← hRM, natCast_zsmul,
        ← Affine.Point.coe_addEquivVariableChange_symm, map_nsmul,
        Affine.Point.coe_addEquivVariableChange_symm, castPoint_nsmul hcurve]
      congr 1; simpa [PointedWeierstrassCurve.smul_point] using castPoint_of_pointed_eq hC'
    set ιM := (algebraMap FM Ω).comp (algebraMap (Y1CoordRing K M) FM)
    have hpair : (ψΩ (y1TowerDegeneracyHom Ω h4M hMN (y1CoordA Ω M h4M)),
        ψΩ (y1TowerDegeneracyHom Ω h4M hMN (y1CoordB Ω M h4M))) =
        (ιM (y1CoordA K M h4M), ιM (y1CoordB K M h4M)) := by
      rw [hcoeff, ← hC_mul, PointedWeierstrassCurve.tateNormalFormCoeffs_smul,
        y1PointOver_tateCoeffs φ M h4M]
    let ιM_K : Y1CoordRing K M →ₐ[K] Ω := { toRingHom := ιM, commutes' _ := rfl }
    have heq_Ω := y1CoordRing_algHom_ext M h4M hMΩ
      (f := ψΩ.comp (y1TowerDegeneracyHom Ω h4M hMN)) (g := liftY1PointToField M h4M hMK ιM_K)
      (by rw [AlgHom.comp_apply, (Prod.mk.inj hpair).1,
            ← y1CoordRingMap_y1CoordA (algebraMap K Ω) M h4M,
            liftY1PointToField_y1CoordRingMap]; rfl)
      (by rw [AlgHom.comp_apply, (Prod.mk.inj hpair).2,
            ← y1CoordRingMap_y1CoordB (algebraMap K Ω) M h4M,
            liftY1PointToField_y1CoordRingMap]; rfl)
    intro y
    have h1 := AlgHom.congr_fun heq_Ω (y1CoordRingMap (algebraMap K Ω) M h4M y)
    rwa [AlgHom.comp_apply, ← y1CoordRingMap_y1TowerDegeneracyHom (algebraMap K Ω) h4M hMN,
      liftY1PointToField_y1CoordRingMap] at h1
  obtain ⟨σ, hσ, hσ_uniq⟩ := existsUnique_lift_y1CoordHom φ h4M hMN ψK hψM
  refine ⟨σ, ?_, fun σ' hσ' ↦ hσ_uniq σ' fun x ↦ ?_⟩
  · dsimp only; rw [hσ, hσ]
    exact Prod.ext
      (by simpa only [ψK, RingHom.comp_apply, y1CoordRingMap_y1CoordA, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe] using hψΩA)
      (by simpa only [ψK, RingHom.comp_apply, y1CoordRingMap_y1CoordB, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe] using hψΩB)
  · let ψ' : Y1CoordRing K N →ₐ[K] Ω :=
      { toRingHom := σ'.toRingHom.comp (algebraMap (Y1CoordRing K N) FN)
        commutes' r := by
          change σ' (algebraMap (Y1CoordRing K N) FN (algebraMap K _ r)) =
            algebraMap FM Ω (algebraMap K FM r)
          rw [← IsScalarTower.algebraMap_apply K (Y1CoordRing K N) FN,
            show algebraMap K FN r = algebraMap FM FN (algebraMap K FM r) from
              ((y1FunctionFieldDegeneracyHom φ h4M hMN).commutes r).symm, σ'.commutes] }
    have hΩ := y1CoordRing_algHom_ext N h4N hNΩ (f := liftY1PointToField N h4N hNK ψ') (g := ψΩ)
      (by conv_lhs =>
            rw [← y1CoordRingMap_y1CoordA (algebraMap K Ω) N h4N, liftY1PointToField_y1CoordRingMap]
          exact (congrArg Prod.fst hσ').trans hψΩA.symm)
      (by conv_lhs =>
            rw [← y1CoordRingMap_y1CoordB (algebraMap K Ω) N h4N, liftY1PointToField_y1CoordRingMap]
          exact (congrArg Prod.snd hσ').trans hψΩB.symm)
    have hx := AlgHom.congr_fun hΩ (y1CoordRingMap (algebraMap K Ω) N h4N x)
    rwa [liftY1PointToField_y1CoordRingMap] at hx

/-- **Geometric Moduli Classification of Modular-Tower Embeddings**: for `M ∣ N` (`4 ≤ M`),
`Y1FunctionField K M`-embeddings `Y1FunctionField K N →ₐ[Y1FunctionField K M] Ω` are in canonical
bijection with exact order-`N` points `R` on `y1CurveOver φ M h4M` satisfying
`(N / M) • R = y1PointOver φ M h4M`. -/
def y1DegeneracyEmbeddingsEquiv {K Ω : Type} [Field K] [Field Ω] [DecidableEq Ω]
    (φ : K →+* ℂ) {M N : ℕ} [NeZero M] [NeZero N] (h4M : 4 ≤ M) (hMN : M ∣ N)
    [Algebra (let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
      Y1FunctionField K M) Ω] :
    let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
    let _ := (y1FunctionFieldDegeneracyHom φ h4M hMN).toRingHom.toAlgebra
    (Y1FunctionField K N →ₐ[Y1FunctionField K M] Ω) ≃
      {R : (y1CurveOver φ M h4M (Ω := Ω)).toAffine.Point //
        ((N / M : ℕ) : ℤ) • R = y1PointOver φ M h4M ∧ addOrderOf R = N} := by
  let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
  let _ := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
  let _ := (y1FunctionFieldDegeneracyHom φ h4M hMN).toRingHom.toAlgebra
  refine
    { toFun := fun σ ↦
        ⟨(emb_exists_torsion_lift φ h4M hMN σ).choose,
         (emb_exists_torsion_lift φ h4M hMN σ).choose_spec.1,
         (emb_exists_torsion_lift φ h4M hMN σ).choose_spec.2.1⟩
      invFun := fun R ↦ (torsion_lift_exists_emb φ h4M hMN R.1 R.2.1 R.2.2).choose
      left_inv := fun σ ↦ by
        have hspec := (emb_exists_torsion_lift φ h4M hMN σ).choose_spec
        exact ((torsion_lift_exists_emb φ h4M hMN _ hspec.1 hspec.2.1).choose_spec.2 σ
          hspec.2.2.1.symm).symm
      right_inv := fun ⟨R, hRM, hRord⟩ ↦ Subtype.ext ?_ }
  set σ := (torsion_lift_exists_emb φ h4M hMN R hRM hRord).choose
  set R' := (emb_exists_torsion_lift φ h4M hMN σ).choose
  have hspec := (emb_exists_torsion_lift φ h4M hMN σ).choose_spec
  have hAB : (⟨y1CurveOver φ M h4M (Ω := Ω), R'⟩ : PointedWeierstrassCurve Ω).tateNormalFormCoeffs =
      (⟨y1CurveOver φ M h4M (Ω := Ω), R⟩ : PointedWeierstrassCurve Ω).tateNormalFormCoeffs :=
    hspec.2.2.1.trans (torsion_lift_exists_emb φ h4M hMN R hRM hRord).choose_spec.1
  obtain ⟨hb1, C₁, hC₁⟩ := PointedWeierstrassCurve.exists_smul_eq_tateNormalForm
    ⟨y1CurveOver φ M h4M (Ω := Ω), R'⟩
    (nsmul_ne_zero_of_lt_addOrderOf two_ne_zero (by rw [hspec.2.1]; omega))
    (nsmul_ne_zero_of_lt_addOrderOf three_ne_zero (by rw [hspec.2.1]; omega))
  obtain ⟨hb2, C₂, hC₂⟩ := PointedWeierstrassCurve.exists_smul_eq_tateNormalForm
    ⟨y1CurveOver φ M h4M (Ω := Ω), R⟩
    (nsmul_ne_zero_of_lt_addOrderOf two_ne_zero (by rw [hRord]; omega))
    (nsmul_ne_zero_of_lt_addOrderOf three_ne_zero (by rw [hRord]; omega))
  set D := C₂⁻¹ * C₁
  have hD : D • (⟨y1CurveOver φ M h4M (Ω := Ω), R'⟩ : PointedWeierstrassCurve Ω) =
      ⟨y1CurveOver φ M h4M (Ω := Ω), R⟩ := by
    rw [mul_smul, hC₁, tateNormalForm_congr hb1 hb2 (congrArg Prod.fst hAB) (congrArg Prod.snd hAB),
      ← hC₂, inv_smul_smul]
  have hDc : D • y1CurveOver φ M h4M (Ω := Ω) = y1CurveOver φ M h4M (Ω := Ω) :=
    congrArg PointedWeierstrassCurve.curve hD
  have hD_PM : D • (⟨y1CurveOver φ M h4M (Ω := Ω), y1PointOver φ M h4M⟩ :
      PointedWeierstrassCurve Ω) = ⟨y1CurveOver φ M h4M (Ω := Ω), y1PointOver φ M h4M⟩ := by
    apply PointedWeierstrassCurve.ext_cast hDc
    have hR'M : ((N / M : ℕ) : ℤ) • R' = y1PointOver φ M h4M := hspec.1
    have hpt : cast (congrArg (fun V : WeierstrassCurve Ω ↦ V.toAffine.Point) hDc)
        ((Affine.Point.equivVariableChange (y1CurveOver φ M h4M (Ω := Ω)) D).symm R') = R :=
      castPoint_of_pointed_eq hD
    rw [PointedWeierstrassCurve.smul_point]
    conv_lhs => rw [← hR'M, natCast_zsmul, ← Affine.Point.coe_addEquivVariableChange_symm,
      map_nsmul, Affine.Point.coe_addEquivVariableChange_symm, castPoint_nsmul hDc, hpt,
      ← natCast_zsmul, hRM]
  rw [y1PointOver_pointed_eq φ M h4M, PointedWeierstrassCurve.smul_tateNormalForm_eq_iff] at hD_PM
  rw [hD_PM.1, one_smul] at hD; exact castPoint_of_pointed_eq hD

/-- **Tate-Coefficient Characterization of `y1DegeneracyEmbeddingsEquiv`**: the lift
`R = y1DegeneracyEmbeddingsEquiv ... σ` has Tate normal form coefficients
`(σ (y1CoordA K N h4N), σ (y1CoordB K N h4N))` on `y1CurveOver φ M h4M`. -/
theorem y1DegeneracyEmbeddingsEquiv_tateCoeffs {K Ω : Type} [Field K] [Field Ω] [DecidableEq Ω]
    (φ : K →+* ℂ) {M N : ℕ} [NeZero M] [NeZero N] (h4M : 4 ≤ M) (hMN : M ∣ N)
    [Algebra (let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
      Y1FunctionField K M) Ω] :
    let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
    let _ := (y1FunctionFieldDegeneracyHom φ h4M hMN).toRingHom.toAlgebra
    ∀ σ : Y1FunctionField K N →ₐ[Y1FunctionField K M] Ω,
      (⟨y1CurveOver φ M h4M (Ω := Ω), (y1DegeneracyEmbeddingsEquiv φ h4M hMN (Ω := Ω) σ).1⟩ :
        PointedWeierstrassCurve Ω).tateNormalFormCoeffs =
        (σ (algebraMap (Y1CoordRing K N) (Y1FunctionField K N) (y1CoordA K N h4N)),
         σ (algebraMap (Y1CoordRing K N) (Y1FunctionField K N) (y1CoordB K N h4N))) :=
  fun σ ↦ (emb_exists_torsion_lift φ h4M hMN (Ω := Ω) σ).choose_spec.2.2.1

/-- **Inverse Tate-Coefficient Characterization of `y1DegeneracyEmbeddingsEquiv`**: for an exact
order-`N` lift `R` of `y1PointOver`, the inverse embedding
`σ = (y1DegeneracyEmbeddingsEquiv ...).symm R` sends `(y1CoordA, y1CoordB)` to
`tateNormalFormCoeffs` of `(y1CurveOver, R)`. -/
theorem y1DegeneracyEmbeddingsEquiv_symm_tateCoeffs {K Ω : Type} [Field K] [Field Ω]
    [DecidableEq Ω] (φ : K →+* ℂ) {M N : ℕ} [NeZero M] [NeZero N] (h4M : 4 ≤ M) (hMN : M ∣ N)
    [Algebra (let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
      Y1FunctionField K M) Ω] :
    let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
    let _ := (y1FunctionFieldDegeneracyHom φ h4M hMN).toRingHom.toAlgebra
    ∀ R : {R : (y1CurveOver φ M h4M (Ω := Ω)).toAffine.Point //
        ((N / M : ℕ) : ℤ) • R = y1PointOver φ M h4M ∧ addOrderOf R = N},
      let σ := (y1DegeneracyEmbeddingsEquiv φ h4M hMN (Ω := Ω)).symm R
      (σ (algebraMap (Y1CoordRing K N) (Y1FunctionField K N) (y1CoordA K N h4N)),
       σ (algebraMap (Y1CoordRing K N) (Y1FunctionField K N) (y1CoordB K N h4N))) =
        (⟨y1CurveOver φ M h4M (Ω := Ω), R.1⟩ : PointedWeierstrassCurve Ω).tateNormalFormCoeffs :=
  fun R ↦ (torsion_lift_exists_emb φ h4M hMN R.1 R.2.1 R.2.2).choose_spec.1

/-- **Unique Tate-Coefficient Characterization of `y1DegeneracyEmbeddingsEquiv`**: an embedding `σ`
corresponds to `R` iff `(σ A_N, σ B_N)` equals `tateNormalFormCoeffs` of `(y1CurveOver, R)`. -/
theorem y1DegeneracyEmbeddingsEquiv_eq_iff {K Ω : Type} [Field K] [Field Ω] [DecidableEq Ω]
    (φ : K →+* ℂ) {M N : ℕ} [NeZero M] [NeZero N] (h4M : 4 ≤ M) (hMN : M ∣ N)
    [Algebra (let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
      Y1FunctionField K M) Ω] :
    let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
    let _ := (y1FunctionFieldDegeneracyHom φ h4M hMN).toRingHom.toAlgebra
    ∀ (σ : Y1FunctionField K N →ₐ[Y1FunctionField K M] Ω)
      (R : {R : (y1CurveOver φ M h4M (Ω := Ω)).toAffine.Point //
        ((N / M : ℕ) : ℤ) • R = y1PointOver φ M h4M ∧ addOrderOf R = N}),
      y1DegeneracyEmbeddingsEquiv φ h4M hMN (Ω := Ω) σ = R ↔
        (σ (algebraMap (Y1CoordRing K N) (Y1FunctionField K N) (y1CoordA K N h4N)),
         σ (algebraMap (Y1CoordRing K N) (Y1FunctionField K N) (y1CoordB K N h4N))) =
          (⟨y1CurveOver φ M h4M (Ω := Ω), R.1⟩ :
            PointedWeierstrassCurve Ω).tateNormalFormCoeffs := by
  intro h4N _ _ _ σ R
  refine ⟨fun h ↦ h ▸ (y1DegeneracyEmbeddingsEquiv_tateCoeffs φ h4M hMN σ).symm, fun h ↦ ?_⟩
  exact (Equiv.eq_symm_apply _).mp
    ((torsion_lift_exists_emb φ h4M hMN R.1 R.2.1 R.2.2).choose_spec.2 σ h)

/-- **Siegel-Unit Evaluation Under a Modular-Tower Embedding**: if `σ : K(Y₁(N)) →ₐ[K(Y₁(M))] Ω`
corresponds to torsion lift `R = y1DegeneracyEmbeddingsEquiv ... σ`, then `σ({}_c g_{N, a})`
equals `katoTheta` on `y1CurveOver φ M h4M` at `a • R`. -/
theorem y1DegeneracyEmbeddingsEquiv_eval_siegelUnit {K Ω : Type} [Field K] [Field Ω]
    [DecidableEq Ω] (φ : K →+* ℂ) {M N : ℕ} [NeZero M] [NeZero N] (h4M : 4 ≤ M) (hMN : M ∣ N)
    [Algebra (let _ : IsDomain (Y1CoordRing K M) := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
      Y1FunctionField K M) Ω] :
    let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ M h4M
    let _ := isDomain_y1CoordRing_of_ringHom_complex φ N h4N
    let _ := (y1FunctionFieldDegeneracyHom φ h4M hMN).toRingHom.toAlgebra
    ∀ (σ : Y1FunctionField K N →ₐ[Y1FunctionField K M] Ω) (c : ℕ) (hc : Nat.Coprime c (6 * N))
      (a : ℤ) (ha : ¬((N : ℤ) ∣ a)) (xa ya : Ω)
      (hnsa : (y1CurveOver φ M h4M (Ω := Ω)).toAffine.Nonsingular xa ya),
      a • (y1DegeneracyEmbeddingsEquiv φ h4M hMN (Ω := Ω) σ).1 = .some xa ya hnsa →
      ∀ (hψc : IsUnit (((y1CurveOver φ M h4M (Ω := Ω)).ψ c).evalEval xa ya)),
        σ (y1SiegelUnitField φ N h4N c hc a ha : Y1FunctionField K N) =
          (katoTheta (y1CurveOver φ M h4M (Ω := Ω)) c xa ya
            (isElliptic_y1CurveOver φ M h4M).isUnit hψc : Ω) :=
  fun σ c hc a ha xa ya hnsa haR hψc ↦
    (emb_exists_torsion_lift φ h4M hMN (Ω := Ω) σ).choose_spec.2.2.2 c hc a ha xa ya hnsa haR hψc

/-- Evaluating `algebraMap (Y1FunctionField K L) Ω (y1SiegelUnitField ...)` as `katoTheta` on
`y1CurveOver φ L h4L` at `k • y1PointOver φ L h4L`. -/
theorem y1SiegelUnitField_eval_algClosure {K Ω : Type} [Field K] [Field Ω] [DecidableEq Ω]
    (φ : K →+* ℂ) (L : ℕ) [NeZero L] (h4L : 4 ≤ L)
    [Algebra (let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
      Y1FunctionField K L) Ω]
    (c : ℕ) (hcL : Nat.Coprime c (6 * L)) (k : ℤ) (hk : ¬((L : ℤ) ∣ k)) (xk yk : Ω)
    (hnsk : (y1CurveOver φ L h4L (Ω := Ω)).toAffine.Nonsingular xk yk)
    (hkP : k • y1PointOver φ L h4L (Ω := Ω) = .some xk yk hnsk)
    (hψk : IsUnit (((y1CurveOver φ L h4L (Ω := Ω)).ψ (c : ℕ)).evalEval xk yk)) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
    algebraMap (Y1FunctionField K L) Ω (y1SiegelUnitField φ L h4L c hcL k hk : Y1FunctionField K L)
      = (katoTheta (y1CurveOver φ L h4L (Ω := Ω)) c xk yk
          (isElliptic_y1CurveOver φ L h4L).isUnit hψk : Ω) := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4L
  set FL := Y1FunctionField K L; set W := y1CurveOver φ L h4L (Ω := Ω)
  have _ : W.IsElliptic := isElliptic_y1CurveOver φ L h4L
  let _ : Algebra K Ω := ((algebraMap FL Ω).comp (algebraMap K FL)).toAlgebra
  have hLK := isUnit_natCast_of_ringHom_complex φ L
  have hLΩ : IsUnit (L : Ω) := by simpa using hLK.map (algebraMap K Ω)
  let ιL : Y1CoordRing K L →ₐ[K] Ω :=
    { toRingHom := (algebraMap FL Ω).comp (algebraMap (Y1CoordRing K L) FL), commutes' _ := rfl }
  let ψL := liftY1PointToField L h4L hLK ιL
  have hW : W =
      WeierstrassCurve.tateNormalForm (ψL (y1CoordA Ω L h4L)) (ψL (y1CoordB Ω L h4L)) := by
    rw [show ψL (y1CoordA Ω L h4L) = ιL (y1CoordA K L h4L) by
        rw [← y1CoordRingMap_y1CoordA (algebraMap K Ω) L h4L, liftY1PointToField_y1CoordRingMap],
      show ψL (y1CoordB Ω L h4L) = ιL (y1CoordB K L h4L) by
        rw [← y1CoordRingMap_y1CoordB (algebraMap K Ω) L h4L, liftY1PointToField_y1CoordRingMap]]
    exact y1CurveOver_eq_tateNormalForm φ L h4L (Ω := Ω)
  have hσu : algebraMap FL Ω (y1SiegelUnitField φ L h4L c hcL k hk : FL) =
      ψL (y1SiegelUnit Ω L h4L hLΩ c hcL k hk : Y1CoordRing Ω L) := by
    change ιL (y1SiegelUnit K L h4L hLK c hcL k hk : Y1CoordRing K L) = _
    rw [← liftY1PointToField_y1CoordRingMap L h4L hLK ιL]
    have hm := congrArg Units.val (y1SiegelUnit_map (algebraMap K Ω) L h4L hLK c hcL k hk)
    exact congrArg ψL (by simpa only [Units.coe_map, MonoidHom.coe_ofClass] using hm)
  rw [hσu]
  have hpt : k • Affine.Point.some (W' := (WeierstrassCurve.tateNormalForm
      (ψL (y1CoordA Ω L h4L)) (ψL (y1CoordB Ω L h4L))).toAffine) 0 0
      (WeierstrassCurve.nonsingular_tateNormalForm_zero _
        ((isUnit_y1CoordB Ω L h4L).map ψL).ne_zero) = Affine.Point.some xk yk (hW ▸ hnsk) := by
    have hc := castPoint_zsmul hW k (y1PointOver φ L h4L (Ω := Ω))
    rw [hkP, castPoint_some hW hnsk (hW ▸ hnsk)] at hc; dsimp only [y1PointOver] at hc
    rw [castPoint_some hW _ (WeierstrassCurve.nonsingular_tateNormalForm_zero _
      ((isUnit_y1CoordB Ω L h4L).map ψL).ne_zero)] at hc; exact hc.symm
  rw [eval_y1SiegelUnit_eq_katoTheta L h4L hLΩ ψL c hcL k hk xk yk (hW ▸ hnsk) hpt
    (hW ▸ W.isUnit_Δ) (hW ▸ hψk)]
  exact congrArg Units.val (katoTheta_congr_curve' hW.symm c xk yk _ _ _ _)

end EmbeddingsModuli

end PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta

end
