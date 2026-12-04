/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.SpecialEuclidean.BasicExt
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic

import TauCeti.Geometry.Lie.Exponential.Classification

/-!
# Adjoint and Coadjoint Representations of $SE(3)$ and $\mathfrak{se}(3)$

This module develops, under standard Lean axioms, the explicit coordinate formulas for the group
and infinitesimal adjoint and coadjoint representations of the special Euclidean group $SE(3)$ and
its Lie algebra $\mathfrak{se}(3)$, proves their compatibility with matrix conjugation in
$GL_4(\mathbb{R})$ and with the abstract Lie-group representations on $SE(3)$, establishes the
infinitesimal coadjoint derivative along one-parameter subgroups, and provides explicit
non-commutativity witnesses.

## Main definitions

- `SpecialEuclidean.SE3.ad`: the Lie-group adjoint action $\mathrm{Ad}_{(R, p)}(\omega, v) =
  (R\omega, p \times (R\omega) + R v)$ as a real Lie-algebra homomorphism `se3Alg →ₗ⁅ℝ⁆ se3Alg`.
- `SpecialEuclidean.se3Alg.ad`: the infinitesimal adjoint action `se3Alg.ad ξ = LieAlgebra.ad ℝ
  se3Alg ξ`.
- `SpecialEuclidean.se3Alg.coadDual`: the algebraic dual coadjoint action on `Module.Dual ℝ se3Alg`.
- `SpecialEuclidean.se3Alg.coad`: the infinitesimal coadjoint action
  $\mathrm{ad}^*_{(\omega, v)}(m, f) = (\omega \times m + v \times f, \omega \times f)$ in
  Euclidean dual coordinates `se3Alg`.
- `SpecialEuclidean.se3Alg.coadPos`: the positive Euclidean transpose
  `se3Alg.coadPos ξ = -se3Alg.coad ξ`.
- `SpecialEuclidean.SE3.coadjoint`: the group coadjoint action
  $\mathrm{Ad}^*_{(R, p)}(m, f) = (R m + p \times (R f), R f)$ in Euclidean dual coordinates
  `se3Alg`.

## Main results

- `SpecialEuclidean.SE3.ad_one`, `SpecialEuclidean.SE3.ad_mul`, `SpecialEuclidean.SE3.ad_inv_apply`,
  and `SpecialEuclidean.SE3.Ad_apply`: group homomorphism laws, inverse formula, and agreement with
  the abstract Lie-group adjoint representation `TauCeti.Lie.Ad` under `lieEquivSe3Alg`.
- `SpecialEuclidean.se3Alg.inner_coad_left`, `SpecialEuclidean.se3Alg.dualEquiv_coadDual`,
  `SpecialEuclidean.se3Alg.coad_eq_neg_adjoint`, `SpecialEuclidean.se3Alg.inner_coadPos_left`, and
  `SpecialEuclidean.se3Alg.coadPos_eq_adjoint`: Euclidean duality and Hilbert-space adjoint
  identifications for `se3Alg.coad` and `se3Alg.coadPos`.
- `SpecialEuclidean.SE3.inner_coadjoint_left`, `SpecialEuclidean.SE3.coadjoint_one`,
  `SpecialEuclidean.SE3.coadjoint_mul`, `SpecialEuclidean.SE3.coadjoint_apply`, and
  `SpecialEuclidean.SE3.hasDerivAt_coadjoint_zero`: Euclidean pairing transpose law, group laws,
  compatibility with `TauCeti.Lie.coadjointRepresentation`, and derivative along one-parameter
  subgroups at `t = 0`.
- `SpecialEuclidean.SE3.noncomm_witness`, `SpecialEuclidean.SE3.ad_noncomm_witness`, and
  `SpecialEuclidean.se3Alg.bracket_noncomm_witness`: explicit non-commutativity witnesses for
  $SE(3)$, `SE3.ad`, and $\mathfrak{se}(3)$.

## References

- J. M. Selig, *Geometric Fundamentals of Robotics*, 2nd ed., Monographs in Computer Science,
  Springer, New York, 2005, `doi:10.1007/b138859`.
- G. S. Chirikjian, *Stochastic Models, Information Theory, and Lie Groups, Volume 1*, Applied and
  Numerical Harmonic Analysis, Birkhäuser, Boston, 2009, `doi:10.1007/978-0-8176-4803-9`.
- F. C. Park, *Distance Metrics on the Rigid-Body Motions with Applications to Mechanism Design*,
  J. Mech. Des. **117** (1995), no. 1, 48–54, `doi:10.1115/1.2826116`.
- V. Sonneville, A. Cardona, and O. Brüls, *Geometrically exact beam finite element formulated on
  the special Euclidean group*, Comput. Methods Appl. Mech. Engrg. **268** (2014), 451–474,
  `doi:10.1016/j.cma.2013.10.008`.

## Tags

special Euclidean group, SE(3), se(3), adjoint representation, coadjoint representation, Lie group
-/

public section

open Matrix Manifold NormedSpace TauCeti TauCeti.Lie
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SpecialEuclidean

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### 1. Group and Infinitesimal Adjoint Actions -/

section Adjoint

/-- The algebraic adjoint action `SE3.ad g ξ = (R w, p ⨯₃ (R w) + R v)` of `g = (R, p) ∈ SE3`
on `ξ = (w, v) ∈ se3Alg`. -/
@[expose] def SE3.ad (g : SE3) : se3Alg →ₗ⁅ℝ⁆ se3Alg where
  toFun ξ := ⟨g.rot.1 *ᵥ ξ.rot, g.trans ⨯₃ (g.rot.1 *ᵥ ξ.rot) + g.rot.1 *ᵥ ξ.trans⟩
  map_add' ξ η := by
    ext i <;> simp only [Matrix.mulVec_add, se3Alg.add_rot, se3Alg.add_trans, Pi.add_apply]
    · fin_cases i <;> simp [cross_apply] <;> ring
  map_smul' c ξ := by
    ext i <;> simp only [Matrix.mulVec_smul, se3Alg.smul_rot, se3Alg.smul_trans,
      RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    · fin_cases i <;> simp [cross_apply] <;> ring
  map_lie' {ξ η} := by
    have hR := Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup g.rot.2
    ext i
    · simp [hR]
    · simp only [se3Alg.bracket_rot, se3Alg.bracket_trans, Matrix.mulVec_sub]
      have hl1 := leibniz_cross g.trans (g.rot.1 *ᵥ ξ.rot) (g.rot.1 *ᵥ η.rot)
      have ha1 : (g.trans ⨯₃ (g.rot.1 *ᵥ ξ.rot)) ⨯₃ (g.rot.1 *ᵥ η.rot) =
          -((g.rot.1 *ᵥ η.rot) ⨯₃ (g.trans ⨯₃ (g.rot.1 *ᵥ ξ.rot))) :=
        (cross_anticomm _ _).symm
      have hvec : g.trans ⨯₃ ((g.rot.1 *ᵥ ξ.rot) ⨯₃ (g.rot.1 *ᵥ η.rot)) =
          (g.rot.1 *ᵥ ξ.rot) ⨯₃ (g.trans ⨯₃ (g.rot.1 *ᵥ η.rot)) -
            (g.rot.1 *ᵥ η.rot) ⨯₃ (g.trans ⨯₃ (g.rot.1 *ᵥ ξ.rot)) := by
        rw [hl1, ha1]; abel
      simp only [Pi.add_apply, Pi.sub_apply, map_add, hR]
      rw [← hR ξ.rot η.rot]
      have hveci := congrFun hvec i
      simp only [Pi.sub_apply] at hveci
      linarith

/-- Explicit coordinate formula for `SE3.ad g ξ`. -/
theorem SE3.ad_apply_eq (g : SE3) (ξ : se3Alg) :
    SE3.ad g ξ = ⟨g.rot.1 *ᵥ ξ.rot, g.trans ⨯₃ (g.rot.1 *ᵥ ξ.rot) + g.rot.1 *ᵥ ξ.trans⟩ := rfl

@[simp, grind =]
theorem SE3.ad_rot (g : SE3) (ξ : se3Alg) : (SE3.ad g ξ).rot = g.rot.1 *ᵥ ξ.rot := rfl

@[simp, grind =]
theorem SE3.ad_trans (g : SE3) (ξ : se3Alg) :
    (SE3.ad g ξ).trans = g.trans ⨯₃ (g.rot.1 *ᵥ ξ.rot) + g.rot.1 *ᵥ ξ.trans := rfl

@[simp]
theorem SE3.ad_one : SE3.ad (1 : SE3) = LieHom.id := by ext ξ <;> simp

@[simp]
theorem SE3.ad_mul (g h : SE3) (ξ : se3Alg) :
    SE3.ad (g * h) ξ = SE3.ad g (SE3.ad h ξ) := by
  have hR := Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup g.rot.2
  ext i
  · simp [SE3.mul_rot, Matrix.mulVec_mulVec]
  · simp only [SE3.ad_trans, SE3.ad_rot, SE3.mul_rot, SE3.mul_trans, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, map_add, LinearMap.add_apply, ← hR]
    have hmul_eq : ((g.rot * h.rot : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) = g.rot.1 * h.rot.1 := rfl
    rw [hmul_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [Pi.add_apply]; ring

/-- Explicit formula for the inverse adjoint action `SE3.ad g⁻¹`. -/
theorem SE3.ad_inv_apply (g : SE3) (ξ : se3Alg) :
    SE3.ad g⁻¹ ξ =
      ⟨g.rot.1ᵀ *ᵥ ξ.rot, g.rot.1ᵀ *ᵥ (ξ.trans - g.trans ⨯₃ ξ.rot)⟩ := by
  have hRT : (g.rot⁻¹).1 = g.rot.1ᵀ := rfl
  have hR := Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup (g.rot⁻¹).2
  ext i
  · simp [SE3.inv_rot, hRT]
  · simp only [SE3.ad_trans, SE3.inv_rot, SE3.inv_trans, hRT, Matrix.mulVec_sub]
    have hmul : (g.rot.1ᵀ *ᵥ g.trans) ⨯₃ (g.rot.1ᵀ *ᵥ ξ.rot) = g.rot.1ᵀ *ᵥ (g.trans ⨯₃ ξ.rot) := by
      simpa [hRT] using hR g.trans ξ.rot
    rw [map_neg, LinearMap.neg_apply, hmul]
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring

private theorem se3Matrix_mul_toMat_topLeft
    (R : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) (ξ : se3Alg) (i' j' : Fin 3) :
    (se3Matrix R p * ξ.toMat) i'.castSucc j'.castSucc = (R * hat3 ξ.rot) i' j' := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, show (Fin.last 3 : Fin 4) = 3 from rfl,
    se3Alg.toMat_three, mul_zero, add_zero, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [se3Matrix_castSucc_castSucc, se3Alg.toMat_castSucc_castSucc]

private theorem se3Matrix_mul_toMat_topRight
    (R : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) (ξ : se3Alg) (i' : Fin 3) :
    (se3Matrix R p * ξ.toMat) i'.castSucc (Fin.last 3) = (R *ᵥ ξ.trans) i' := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, show (Fin.last 3 : Fin 4) = 3 from rfl,
    se3Alg.toMat_three, mul_zero, add_zero]
  change ∑ k : Fin 3, _ = ∑ k : Fin 3, R i' k * ξ.trans k
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [se3Matrix_castSucc_castSucc, se3Alg.toMat_castSucc_three]

private theorem se3_toMat_conj (g : SE3) (ξ : se3Alg) :
    (g.toGL : Matrix (Fin 4) (Fin 4) ℝ) * ξ.toMat *
      (g.toGL⁻¹ : Matrix (Fin 4) (Fin 4) ℝ) =
      (SE3.ad g ξ).toMat := by
  have hgm : (g.toGL : Matrix (Fin 4) (Fin 4) ℝ) = se3Matrix g.rot.1 g.trans := by
    simpa only [SE3.coe_toGL_mk] using congrArg
      (fun x : SE3 ↦ (x.toGL : Matrix (Fin 4) (Fin 4) ℝ)) (SE3.mk_rot_trans g).symm
  have hginv : (g.toGL⁻¹ : Matrix (Fin 4) (Fin 4) ℝ) =
      se3Matrix g.rot.1ᵀ (-(g.rot.1ᵀ *ᵥ g.trans)) := by
    have hinv_eq : (SE3.mk g.rot g.trans)⁻¹ = SE3.mk g.rot⁻¹ (-(g.rot.1ᵀ *ᵥ g.trans)) :=
      SE3.toSubgroup_injective (Subtype.ext (se3Unit_inv g.rot g.trans))
    have h1 := congrArg (fun x : SE3 ↦ (x.toGL : Matrix (Fin 4) (Fin 4) ℝ))
      (congrArg Inv.inv (SE3.mk_rot_trans g).symm)
    rw [SE3.toGL_inv, Matrix.coe_units_inv, hinv_eq, SE3.coe_toGL_mk] at h1
    exact h1
  have hRRT : g.rot.1 * g.rot.1ᵀ = 1 := g.rot.2.1.2
  have hconj_hat : g.rot.1 * hat3 ξ.rot * g.rot.1ᵀ = hat3 (g.rot.1 *ᵥ ξ.rot) := by
    refine Matrix.toLin'.injective (LinearMap.ext fun w ↦ ?_)
    simp only [Matrix.toLin'_apply]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hat3_mulVec, hat3_mulVec,
      ← Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup g.rot.2, Matrix.mulVec_mulVec,
      hRRT, Matrix.one_mulVec]
  rw [hginv, hgm]
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
  · have hlast : se3Matrix g.rot.1ᵀ (-(g.rot.1ᵀ *ᵥ g.trans)) (Fin.last 3) (Fin.last 3) = 1 :=
      se3Matrix_three_three _ _
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hlast, mul_one, se3Matrix_mul_toMat_topRight]
    have htop : (∑ x : Fin 3, (se3Matrix g.rot.1 g.trans * ξ.toMat) i'.castSucc x.castSucc *
        se3Matrix g.rot.1ᵀ (-(g.rot.1ᵀ *ᵥ g.trans)) x.castSucc (Fin.last 3)) =
        -((g.rot.1 * hat3 ξ.rot * g.rot.1ᵀ) *ᵥ g.trans) i' := by
      have hterm : (∑ x : Fin 3, (se3Matrix g.rot.1 g.trans * ξ.toMat) i'.castSucc x.castSucc *
          se3Matrix g.rot.1ᵀ (-(g.rot.1ᵀ *ᵥ g.trans)) x.castSucc (Fin.last 3)) =
          ∑ x : Fin 3, (g.rot.1 * hat3 ξ.rot) i' x * (-(g.rot.1ᵀ *ᵥ g.trans) x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [se3Matrix_mul_toMat_topLeft, show (Fin.last 3 : Fin 4) = 3 from rfl,
          se3Matrix_castSucc_three]; rfl
      rw [hterm]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
        mul_neg, Finset.sum_neg_distrib, Matrix.transpose_apply]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      change ∑ k : Fin 3, g.rot.1 i' k * hat3 ξ.rot k y * (g.rot.1 x y * g.trans x) =
        ∑ k : Fin 3, g.rot.1 i' k * hat3 ξ.rot k y * g.rot.1 x y * g.trans x
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [htop, hconj_hat, hat3_mulVec, ← cross_anticomm g.trans (g.rot.1 *ᵥ ξ.rot), Pi.neg_apply,
      neg_neg]
    change (g.trans ⨯₃ (g.rot.1 *ᵥ ξ.rot)) i' + (g.rot.1 *ᵥ ξ.trans) i' =
      (SE3.ad g ξ).toMat i'.castSucc 3
    simp [SE3.ad_trans]
  · have hlast : se3Matrix g.rot.1ᵀ (-(g.rot.1ᵀ *ᵥ g.trans)) (Fin.last 3) j'.castSucc = 0 :=
      se3Matrix_three_castSucc _ _ _
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hlast, mul_zero, add_zero]
    have hblk : (∑ x : Fin 3, (se3Matrix g.rot.1 g.trans * ξ.toMat) i'.castSucc x.castSucc *
        se3Matrix g.rot.1ᵀ (-(g.rot.1ᵀ *ᵥ g.trans)) x.castSucc j'.castSucc) =
        (g.rot.1 * hat3 ξ.rot * g.rot.1ᵀ) i' j' := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [se3Matrix_mul_toMat_topLeft, se3Matrix_castSucc_castSucc]
    rw [hblk, hconj_hat]
    exact (se3Alg.toMat_castSucc_castSucc (SE3.ad g ξ) i' j').symm

section MatrixExpConj

open scoped Matrix.Norms.Operator

private theorem se3_coe_toGL_oneParam (Z : LeftInvariantDerivation 𝓘(ℝ, se3LieModel) SE3)
    (t : Multiplicative ℝ) :
    ((oneParameterSubgroup Z t).toGL : Matrix (Fin 4) (Fin 4) ℝ) =
      NormedSpace.exp (Multiplicative.toAdd t • (lieEquivSe3Alg Z).toMat) := by
  have hc := SE3.coe_toGL_lieExp_smul Z (Multiplicative.toAdd t)
  rwa [← oneParameterSubgroup_apply (I := 𝓘(ℝ, se3LieModel)), ofAdd_toAdd] at hc

private theorem se3_Ad_oneParam (g : SE3) (ξ : se3Alg) :
    let X : LeftInvariantDerivation 𝓘(ℝ, se3LieModel) SE3 := lieEquivSe3Alg.symm ξ
    let Y : LeftInvariantDerivation 𝓘(ℝ, se3LieModel) SE3 := lieEquivSe3Alg.symm (SE3.ad g ξ)
    oneParameterSubgroup (Ad (I := 𝓘(ℝ, se3LieModel)) g X) = oneParameterSubgroup Y := by
  intro X Y
  ext t : 1
  have h1 : (oneParameterSubgroup (Ad (I := 𝓘(ℝ, se3LieModel)) g X) t).toGL =
      g.toGL * (oneParameterSubgroup X t).toGL * g.toGL⁻¹ := by
    have hconj : oneParameterSubgroup (Ad (I := 𝓘(ℝ, se3LieModel)) g X) t =
        g * oneParameterSubgroup X t * g⁻¹ := by
      have ht1 : oneParameterSubgroup (Ad (I := 𝓘(ℝ, se3LieModel)) g X) t =
          lieExp (I := 𝓘(ℝ, se3LieModel))
            (Multiplicative.toAdd t • Ad (I := 𝓘(ℝ, se3LieModel)) g X) := by
        simpa [ofAdd_toAdd] using
          oneParameterSubgroup_apply (I := 𝓘(ℝ, se3LieModel))
            (Ad (I := 𝓘(ℝ, se3LieModel)) g X) (Multiplicative.toAdd t)
      have ht2 : oneParameterSubgroup X t =
          lieExp (I := 𝓘(ℝ, se3LieModel)) (Multiplicative.toAdd t • X) := by
        simpa [ofAdd_toAdd] using
          oneParameterSubgroup_apply (I := 𝓘(ℝ, se3LieModel)) X (Multiplicative.toAdd t)
      rw [ht1, ht2, ← map_smul, conj_lieExp]
    rw [hconj]; rfl
  have h2 : ((oneParameterSubgroup X t).toGL : Matrix (Fin 4) (Fin 4) ℝ) =
      NormedSpace.exp (Multiplicative.toAdd t • ξ.toMat) := by
    rw [se3_coe_toGL_oneParam, show lieEquivSe3Alg X = ξ from lieEquivSe3Alg.apply_symm_apply ξ]
  have h3 : ((oneParameterSubgroup Y t).toGL : Matrix (Fin 4) (Fin 4) ℝ) =
      NormedSpace.exp (Multiplicative.toAdd t • (SE3.ad g ξ).toMat) := by
    rw [se3_coe_toGL_oneParam,
      show lieEquivSe3Alg Y = SE3.ad g ξ from lieEquivSe3Alg.apply_symm_apply (SE3.ad g ξ)]
  apply SE3.toGL_injective; apply Units.ext
  have hmat1 : ((oneParameterSubgroup (Ad (I := 𝓘(ℝ, se3LieModel)) g X) t).toGL :
      Matrix (Fin 4) (Fin 4) ℝ) =
      (g.toGL : Matrix (Fin 4) (Fin 4) ℝ) *
        NormedSpace.exp (Multiplicative.toAdd t • ξ.toMat) *
        (g.toGL⁻¹ : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [h1]; simp [Units.val_mul, h2]
  have hconj_exp :
      (g.toGL : Matrix (Fin 4) (Fin 4) ℝ) *
        NormedSpace.exp (Multiplicative.toAdd t • ξ.toMat) *
        (g.toGL⁻¹ : Matrix (Fin 4) (Fin 4) ℝ) =
      NormedSpace.exp (Multiplicative.toAdd t • (SE3.ad g ξ).toMat) := by
    rw [← Matrix.coe_units_inv g.toGL,
      ← Matrix.exp_units_conj g.toGL (Multiplicative.toAdd t • ξ.toMat),
      Matrix.coe_units_inv, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, se3_toMat_conj]
  exact hmat1.trans (hconj_exp.trans h3.symm)

end MatrixExpConj

/-- Under `lieEquivSe3Alg`, the abstract Lie-group adjoint action `TauCeti.Lie.Ad g` on `SE3`
coincides with `SE3.ad g`. -/
@[simp, grind =]
theorem SE3.Ad_apply (g : SE3) (ξ : se3Alg) :
    lieEquivSe3Alg (Ad (I := 𝓘(ℝ, se3LieModel)) g (lieEquivSe3Alg.symm ξ)) = SE3.ad g ξ := by
  let X : LeftInvariantDerivation 𝓘(ℝ, se3LieModel) SE3 := lieEquivSe3Alg.symm ξ
  let Y : LeftInvariantDerivation 𝓘(ℝ, se3LieModel) SE3 := lieEquivSe3Alg.symm (SE3.ad g ξ)
  suffices h : Ad (I := 𝓘(ℝ, se3LieModel)) g X = Y by rw [h, lieEquivSe3Alg.apply_symm_apply]
  exact oneParameterSubgroup_injective (I := 𝓘(ℝ, se3LieModel)) (G := SE3)
    (se3_Ad_oneParam g ξ)

/-- Infinitesimal adjoint action `se3Alg.ad ξ η = ⁅ξ, η⁆`. -/
@[expose] def se3Alg.ad (ξ : se3Alg) : se3Alg →ₗ[ℝ] se3Alg := LieAlgebra.ad ℝ se3Alg ξ

/-- Definitional unfolding of `se3Alg.ad`. -/
theorem se3Alg.ad_def (ξ : se3Alg) : se3Alg.ad ξ = LieAlgebra.ad ℝ se3Alg ξ := rfl

@[simp, grind =]
theorem se3Alg.ad_apply (ξ η : se3Alg) : se3Alg.ad ξ η = ⁅ξ, η⁆ := rfl

end Adjoint

/-! ### 2. Group and Infinitesimal Coadjoint Actions -/

section Coadjoint

/-- Coadjoint action on `Module.Dual ℝ se3Alg`: `(coadDual ξ α) η = -α ⁅ξ, η⁆ = ⁅ξ, α⁆ η`. -/
@[expose] def se3Alg.coadDual (ξ : se3Alg) : Module.Dual ℝ se3Alg →ₗ[ℝ] Module.Dual ℝ se3Alg :=
  LieModule.toEnd ℝ se3Alg (Module.Dual ℝ se3Alg) ξ

/-- Definitional unfolding of `se3Alg.coadDual`. -/
theorem se3Alg.coadDual_def (ξ : se3Alg) :
    se3Alg.coadDual ξ = LieModule.toEnd ℝ se3Alg (Module.Dual ℝ se3Alg) ξ := rfl

@[simp, grind =]
theorem se3Alg.coadDual_apply (ξ : se3Alg) (α : Module.Dual ℝ se3Alg) (η : se3Alg) :
    se3Alg.coadDual ξ α η = -α ⁅ξ, η⁆ := rfl

/-- Infinitesimal coadjoint action `se3Alg.coad (w, v) (m, f) = (w ⨯₃ m + v ⨯₃ f, w ⨯₃ f)` in
Euclidean dual coordinates `se3Alg`. -/
@[expose] def se3Alg.coad (ξ : se3Alg) : se3Alg →ₗ[ℝ] se3Alg where
  toFun α := ⟨ξ.rot ⨯₃ α.rot + ξ.trans ⨯₃ α.trans, ξ.rot ⨯₃ α.trans⟩
  map_add' α β := by ext i <;> fin_cases i <;> simp [cross_apply] <;> ring
  map_smul' c α := by ext i <;> fin_cases i <;> simp [cross_apply] <;> ring

/-- Explicit coordinate formula for `se3Alg.coad ξ α`. -/
theorem se3Alg.coad_apply_eq (ξ α : se3Alg) :
    se3Alg.coad ξ α = ⟨ξ.rot ⨯₃ α.rot + ξ.trans ⨯₃ α.trans, ξ.rot ⨯₃ α.trans⟩ := rfl

@[simp, grind =]
theorem se3Alg.coad_rot (ξ α : se3Alg) :
    (se3Alg.coad ξ α).rot = ξ.rot ⨯₃ α.rot + ξ.trans ⨯₃ α.trans := rfl

@[simp, grind =]
theorem se3Alg.coad_trans (ξ α : se3Alg) : (se3Alg.coad ξ α).trans = ξ.rot ⨯₃ α.trans := rfl

/-- Pairing `se3Alg.coad ξ α` with `η` equals `-⟪α, ⁅ξ, η⁆⟫`. -/
theorem se3Alg.inner_coad_left (ξ α η : se3Alg) :
    @inner ℝ se3Alg _ (se3Alg.coad ξ α) η = -@inner ℝ se3Alg _ α ⁅ξ, η⁆ := by
  simp only [se3Alg.inner_apply, se3Alg.coad_rot, se3Alg.coad_trans, se3Alg.bracket_rot,
    se3Alg.bracket_trans, add_dotProduct, dotProduct_sub, cross_apply, vec3_dotProduct]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Compatibility of `se3Alg.coad` with `se3Alg.dualEquiv` and `se3Alg.coadDual`. -/
theorem se3Alg.dualEquiv_coadDual (ξ : se3Alg) (α : Module.Dual ℝ se3Alg) :
    se3Alg.dualEquiv (se3Alg.coadDual ξ α) = se3Alg.coad ξ (se3Alg.dualEquiv α) := by
  apply se3Alg.dualEquiv.symm.injective; ext η
  rw [se3Alg.dualEquiv.symm_apply_apply, se3Alg.coadDual_apply,
    se3Alg.apply_eq_dualEquiv_dot α ⁅ξ, η⁆, se3Alg.dualEquiv_symm_apply]
  simpa [se3Alg.inner_apply] using (se3Alg.inner_coad_left ξ (se3Alg.dualEquiv α) η).symm

/-- `se3Alg.coad ξ` is the negative Hilbert-space adjoint of `LieAlgebra.ad ℝ se3Alg ξ`. -/
theorem se3Alg.coad_eq_neg_adjoint (ξ : se3Alg) :
    se3Alg.coad ξ = -LinearMap.adjoint (LieAlgebra.ad ℝ se3Alg ξ) := by
  refine LinearMap.ext fun α ↦ ext_inner_right ℝ fun η ↦ ?_
  change @inner ℝ se3Alg _ (se3Alg.coad ξ α) η =
    @inner ℝ se3Alg _ (-(LinearMap.adjoint (LieAlgebra.ad ℝ se3Alg ξ) α)) η
  rw [inner_neg_left, LinearMap.adjoint_inner_left, LieAlgebra.ad_apply, se3Alg.inner_coad_left]

/-- Positive Euclidean transpose `se3Alg.coadPos ξ = -se3Alg.coad ξ` of `se3Alg.ad ξ`, satisfying
`⟪se3Alg.coadPos ξ α, η⟫ = ⟪α, ⁅ξ, η⁆⟫`. -/
@[expose] def se3Alg.coadPos (ξ : se3Alg) : se3Alg →ₗ[ℝ] se3Alg := -se3Alg.coad ξ

/-- Definitional unfolding of `se3Alg.coadPos`. -/
theorem se3Alg.coadPos_def (ξ : se3Alg) : se3Alg.coadPos ξ = -se3Alg.coad ξ := rfl

@[simp, grind =]
theorem se3Alg.coadPos_rot (ξ α : se3Alg) :
    (se3Alg.coadPos ξ α).rot = -(ξ.rot ⨯₃ α.rot + ξ.trans ⨯₃ α.trans) := rfl

@[simp, grind =]
theorem se3Alg.coadPos_trans (ξ α : se3Alg) :
    (se3Alg.coadPos ξ α).trans = -(ξ.rot ⨯₃ α.trans) := rfl

/-- Pairing `se3Alg.coadPos ξ α` with `η` equals `⟪α, ⁅ξ, η⁆⟫`. -/
theorem se3Alg.inner_coadPos_left (ξ α η : se3Alg) :
    @inner ℝ se3Alg _ (se3Alg.coadPos ξ α) η = @inner ℝ se3Alg _ α ⁅ξ, η⁆ := by
  change @inner ℝ se3Alg _ (-se3Alg.coad ξ α) η = @inner ℝ se3Alg _ α ⁅ξ, η⁆
  rw [@inner_neg_left ℝ se3Alg _ _ _ _ _, se3Alg.inner_coad_left, neg_neg]

/-- `se3Alg.coadPos ξ` equals the Hilbert-space adjoint of `LieAlgebra.ad ℝ se3Alg ξ`. -/
theorem se3Alg.coadPos_eq_adjoint (ξ : se3Alg) :
    se3Alg.coadPos ξ = LinearMap.adjoint (LieAlgebra.ad ℝ se3Alg ξ) := by
  rw [se3Alg.coadPos_def, se3Alg.coad_eq_neg_adjoint, neg_neg]

/-- The group coadjoint action `SE3.coadjoint g (m, f) = (R m + p ⨯₃ (R f), R f)` of
`g = (R, p) ∈ SE3` on `(m, f) ∈ se3Alg` (identified with `se3Alg*` via the Euclidean pairing). -/
@[expose] def SE3.coadjoint (g : SE3) : se3Alg →ₗ[ℝ] se3Alg where
  toFun α := ⟨g.rot.1 *ᵥ α.rot + g.trans ⨯₃ (g.rot.1 *ᵥ α.trans), g.rot.1 *ᵥ α.trans⟩
  map_add' α β := by
    ext i <;> simp only [Matrix.mulVec_add, se3Alg.add_rot, se3Alg.add_trans, Pi.add_apply]
    · fin_cases i <;> simp [cross_apply] <;> ring
  map_smul' c α := by
    ext i <;> simp only [Matrix.mulVec_smul, se3Alg.smul_rot, se3Alg.smul_trans,
      RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    · fin_cases i <;> simp [cross_apply] <;> ring

/-- Explicit coordinate formula for `SE3.coadjoint g α`. -/
theorem SE3.coadjoint_apply_eq (g : SE3) (α : se3Alg) :
    SE3.coadjoint g α =
      ⟨g.rot.1 *ᵥ α.rot + g.trans ⨯₃ (g.rot.1 *ᵥ α.trans), g.rot.1 *ᵥ α.trans⟩ := rfl

@[simp, grind =]
theorem SE3.coadjoint_rot (g : SE3) (α : se3Alg) :
    (SE3.coadjoint g α).rot = g.rot.1 *ᵥ α.rot + g.trans ⨯₃ (g.rot.1 *ᵥ α.trans) := rfl

@[simp, grind =]
theorem SE3.coadjoint_trans (g : SE3) (α : se3Alg) :
    (SE3.coadjoint g α).trans = g.rot.1 *ᵥ α.trans := rfl

/-- `SE3.coadjoint g` is the dual transpose of `SE3.ad g⁻¹` under the Euclidean pairing:
`⟪SE3.coadjoint g α, η⟫ = ⟪α, SE3.ad g⁻¹ η⟫`. -/
theorem SE3.inner_coadjoint_left (g : SE3) (α η : se3Alg) :
    @inner ℝ se3Alg _ (SE3.coadjoint g α) η = @inner ℝ se3Alg _ α (SE3.ad g⁻¹ η) := by
  have hmul_tr (u v : Fin 3 → ℝ) : (g.rot.1 *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (g.rot.1ᵀ *ᵥ v) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  simp only [se3Alg.inner_apply, SE3.coadjoint_rot, SE3.coadjoint_trans, SE3.ad_inv_apply,
    add_dotProduct, Matrix.mulVec_sub]
  rw [hmul_tr α.rot η.rot, hmul_tr α.trans η.trans]
  have h3 : (g.trans ⨯₃ (g.rot.1 *ᵥ α.trans)) ⬝ᵥ η.rot =
      -(α.trans ⬝ᵥ (g.rot.1ᵀ *ᵥ (g.trans ⨯₃ η.rot))) := by
    have hperm : (g.trans ⨯₃ (g.rot.1 *ᵥ α.trans)) ⬝ᵥ η.rot =
        (g.rot.1 *ᵥ α.trans) ⬝ᵥ (η.rot ⨯₃ g.trans) := by
      simp only [cross_apply, vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    rw [hperm, hmul_tr α.trans (η.rot ⨯₃ g.trans), ← cross_anticomm g.trans η.rot,
      Matrix.mulVec_neg, dotProduct_neg]
  rw [h3, dotProduct_sub]; ring

@[simp]
theorem SE3.coadjoint_one : SE3.coadjoint (1 : SE3) = LinearMap.id := by ext α <;> simp

@[simp]
theorem SE3.coadjoint_mul (g h : SE3) (α : se3Alg) :
    SE3.coadjoint (g * h) α = SE3.coadjoint g (SE3.coadjoint h α) := by
  refine ext_inner_right ℝ fun η ↦ ?_
  rw [SE3.inner_coadjoint_left, SE3.inner_coadjoint_left, SE3.inner_coadjoint_left,
    _root_.mul_inv_rev, SE3.ad_mul]

/-- The Lie-group coadjoint representation on `SE3` (transported to `se3Alg` via `lieEquivSe3Alg`
and the Euclidean pairing) equals `SE3.coadjoint g`. -/
theorem SE3.coadjoint_apply (g : SE3) (α : se3Alg) (η : se3Alg) :
    coadjointRepresentation ℝ 𝓘(ℝ, se3LieModel) SE3 g
      ((se3Alg.dualEquiv.symm α).comp
        (lieEquivSe3Alg.toLinearEquiv.toLinearMap.comp
          (leftInvariantDerivationLieEquivGroupLieAlgebra
            (I := 𝓘(ℝ, se3LieModel)) (G := SE3)
            BoundarylessManifold.isInteriorPoint).symm.toLinearEquiv.toLinearMap))
      (leftInvariantDerivationLieEquivGroupLieAlgebra
        (I := 𝓘(ℝ, se3LieModel)) (G := SE3) BoundarylessManifold.isInteriorPoint
        (lieEquivSe3Alg.symm η)) =
      @inner ℝ se3Alg _ (SE3.coadjoint g α) η := by
  let eG := leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := 𝓘(ℝ, se3LieModel)) (G := SE3) BoundarylessManifold.isInteriorPoint
  rw [coadjointRepresentation_apply, ← tangentAd_apply,
    ← leftInvariantDerivationLieEquivGroupLieAlgebra_Ad]
  change (se3Alg.dualEquiv.symm α)
      (lieEquivSe3Alg (eG.symm (eG (Ad (I := 𝓘(ℝ, se3LieModel)) g⁻¹ (lieEquivSe3Alg.symm η))))) =
    @inner ℝ se3Alg _ (SE3.coadjoint g α) η
  rw [eG.symm_apply_apply, SE3.Ad_apply g⁻¹ η, se3Alg.dualEquiv_symm_apply, ← se3Alg.inner_apply,
    SE3.inner_coadjoint_left]

/-- Differentiating the group coadjoint action `t ↦ SE3.coadjoint (lieExp (t • X)) α` at `t = 0`
gives `se3Alg.coad ξ α` (the infinitesimal coadjoint action). -/
theorem SE3.hasDerivAt_coadjoint_zero (ξ α : se3Alg) :
    let X : LeftInvariantDerivation 𝓘(ℝ, se3LieModel) SE3 := lieEquivSe3Alg.symm ξ
    HasDerivAt (fun t : ℝ ↦ SE3.coadjoint (lieExp (I := 𝓘(ℝ, se3LieModel)) (t • X)) α)
      (se3Alg.coad ξ α) 0 := by
  intro X
  let eG := leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := 𝓘(ℝ, se3LieModel)) (G := SE3) BoundarylessManifold.isInteriorPoint
  let φ : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, se3LieModel) SE3) :=
    (se3Alg.dualEquiv.symm α).comp
      (lieEquivSe3Alg.toLinearEquiv.toLinearMap.comp eG.symm.toLinearEquiv.toLinearMap)
  have he : ∀ η : se3Alg,
      (fun t : ℝ ↦ @inner ℝ se3Alg _
        (SE3.coadjoint (lieExp (I := 𝓘(ℝ, se3LieModel)) (t • X)) α) η) =
      fun t : ℝ ↦
        coadjointRepresentation ℝ 𝓘(ℝ, se3LieModel) SE3
          (lieExp (I := 𝓘(ℝ, se3LieModel)) (t • X)) φ (eG (lieEquivSe3Alg.symm η)) := by
    intro η; funext t; exact (SE3.coadjoint_apply _ α η).symm
  have hcomp (η : se3Alg) :
      HasDerivAt (fun t : ℝ ↦ @inner ℝ se3Alg _
        (SE3.coadjoint (lieExp (I := 𝓘(ℝ, se3LieModel)) (t • X)) α) η)
        (@inner ℝ se3Alg _ (se3Alg.coad ξ α) η) 0 := by
    rw [he η]
    let f : SE3 → ℝ := fun g ↦
      coadjointRepresentation ℝ 𝓘(ℝ, se3LieModel) SE3 g φ (eG (lieEquivSe3Alg.symm η))
    have hfmd : HasMFDerivAt 𝓘(ℝ, se3LieModel) 𝓘(ℝ) f 1 (mfderiv 𝓘(ℝ, se3LieModel) 𝓘(ℝ) f 1) :=
      ((contMDiff_coadjointRepresentation_apply (I := 𝓘(ℝ, se3LieModel)) (G := SE3) φ
        (eG (lieEquivSe3Alg.symm η))).mdifferentiableAt (by simp)).hasMFDerivAt
    have hchain := hfmd.hasDerivAt_comp_mulInvariantExp_smul_zero (eG X)
    have hfeq : (fun t : ℝ ↦ f (mulInvariantExp (I := 𝓘(ℝ, se3LieModel)) (G := SE3) (t • eG X))) =
        fun t : ℝ ↦ f (lieExp (I := 𝓘(ℝ, se3LieModel)) (t • X)) := by
      funext t; congr 1
      rw [lieExp_eq_mulInvariantExp, map_smul, leftInvariantDerivationLieEquivGroupLieAlgebra_apply]
    rw [hfeq] at hchain
    refine hchain.congr_deriv ?_
    change mvfderiv 𝓘(ℝ, se3LieModel) f 1 (eG X) = _
    rw [mvfderiv_coadjointRepresentation_apply_one]
    have hbr : φ ⁅eG (lieEquivSe3Alg.symm η), eG X⁆ = -@inner ℝ se3Alg _ α ⁅ξ, η⁆ := by
      have heG_map : ⁅eG (lieEquivSe3Alg.symm η), eG X⁆ = eG ⁅lieEquivSe3Alg.symm η, X⁆ :=
        (eG.map_lie _ _).symm
      rw [heG_map]
      change (se3Alg.dualEquiv.symm α)
          (lieEquivSe3Alg (eG.symm (eG ⁅lieEquivSe3Alg.symm η, X⁆))) = -@inner ℝ se3Alg _ α ⁅ξ, η⁆
      rw [eG.symm_apply_apply, lieEquivSe3Alg.map_lie, lieEquivSe3Alg.apply_symm_apply]
      simp only [X, lieEquivSe3Alg.apply_symm_apply, se3Alg.dualEquiv_symm_apply,
        ← se3Alg.inner_apply, ← lie_skew η ξ, map_neg]
    rw [hbr, se3Alg.inner_coad_left]
  let b := stdOrthonormalBasis ℝ se3Alg
  have hsum : (fun t : ℝ ↦ SE3.coadjoint (lieExp (I := 𝓘(ℝ, se3LieModel)) (t • X)) α) =
      fun t : ℝ ↦ ∑ i, @inner ℝ se3Alg _ (b i)
        (SE3.coadjoint (lieExp (I := 𝓘(ℝ, se3LieModel)) (t • X)) α) • b i := by
    funext t; exact (b.sum_repr' _).symm
  have hsumDeriv : (se3Alg.coad ξ α) =
      ∑ i, @inner ℝ se3Alg _ (b i) (se3Alg.coad ξ α) • b i := (b.sum_repr' _).symm
  rw [hsum, hsumDeriv]
  exact HasDerivAt.fun_sum fun i _ ↦
    ((hcomp (b i)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
      real_inner_comm _ _) |>.congr_deriv (real_inner_comm _ _)).smul_const (b i)

end Coadjoint

/-! ### 3. Non-Commutativity Witnesses -/

section Noncommutativity

/-- Witness that `SE3` is non-abelian: `g₁ * g₂ ≠ g₂ * g₁` for a $90^\circ$ rotation about the
$z$-axis and unit $x$-translation. -/
theorem SE3.noncomm_witness : ∃ g₁ g₂ : SE3, g₁ * g₂ ≠ g₂ * g₁ := by
  let Rz : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]]
  have hRz : Rz ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨?_, by simp [Rz, Matrix.det_fin_three]⟩
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rz, Matrix.mul_apply, Fin.sum_univ_three]
  let g₁ : SE3 := SE3.mk ⟨Rz, hRz⟩ 0
  let g₂ : SE3 := SE3.mk 1 ![1, 0, 0]
  refine ⟨g₁, g₂, fun h ↦ ?_⟩
  have ht := congrArg (fun g : SE3 ↦ g.trans 1) h; simp [g₁, g₂, Rz] at ht

/-- Witness that `SE3.ad` is non-trivial and mixes rotation and translation. -/
theorem SE3.ad_noncomm_witness : ∃ (g : SE3) (ξ : se3Alg), SE3.ad g ξ ≠ ξ := by
  refine ⟨SE3.mk 1 ![1, 0, 0], ⟨![0, 0, 1], 0⟩, fun h ↦ ?_⟩
  have ht := congrArg (fun η : se3Alg ↦ η.trans 1) h; simp [cross_apply] at ht

/-- Witness that `se3Alg` is non-abelian: `⁅ξ, η⁆ ≠ 0`. -/
theorem se3Alg.bracket_noncomm_witness : ∃ ξ η : se3Alg, ⁅ξ, η⁆ ≠ 0 := by
  refine ⟨⟨![0, 0, 1], 0⟩, ⟨0, ![1, 0, 0]⟩, fun h ↦ ?_⟩
  have ht := congrArg (fun ζ : se3Alg ↦ ζ.trans 1) h; simp [cross_apply] at ht

end Noncommutativity

end SpecialEuclidean
