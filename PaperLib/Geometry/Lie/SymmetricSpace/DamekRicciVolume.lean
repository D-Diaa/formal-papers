/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.SymmetricSpace.DamekRicciGeodesic
public import Mathlib.MeasureTheory.Function.Jacobian

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Harmonic Haar Density in the Ball Model and Geodesic Ball Volume on Damek–Ricci Spaces

This module computes the exact Jacobian determinant of the inverse Cayley transform on any
finite-dimensional Damek–Ricci space `PaperLib.SymmetricSpace.DamekRicciHalfSpace`, derives the
purely radial harmonic Haar density `2 ^ (dim V + dim Z + 1) * (1 - ‖w‖₂²) ^ (-(Q + 1))` on the
open Euclidean unit ball, and establishes exact half-ball measure symmetry on the downward geodesic
region together with sharp two-sided exponential volume asymptotics `λ(B_R(p)) ≍ exp(Q * R)` for
Riemannian geodesic balls of radius `R > 1`, all under standard Lean axioms.

## Main results

* `PaperLib.SymmetricSpace.DamekRicciHalfSpace.differentiableAt_cayleyTransformInv`,
  `PaperLib.SymmetricSpace.DamekRicciHalfSpace.abs_det_fderiv_cayleyTransformInv`: differentiability
  and exact Jacobian determinant magnitude of `toProd B ∘ cayleyTransformInv B` on the open unit
  ball.
* `PaperLib.SymmetricSpace.DamekRicciHalfSpace.haarMeasure_eq_setLIntegral_cayleyTransform`,
  `PaperLib.SymmetricSpace.DamekRicciHalfSpace.haarMeasure_eq_map_cayleyTransformInv`: purely radial
  ball-model integral and pushforward formulas for the Damek–Ricci Haar measure.
* `PaperLib.SymmetricSpace.DamekRicciHalfSpace.haarMeasure_riemannianBall`,
  `PaperLib.SymmetricSpace.DamekRicciHalfSpace.haarMeasure_riemannianBall_inter_downwardRegion`,
  `PaperLib.SymmetricSpace.DamekRicciHalfSpace.exists_haarMeasure_riemannianBall_asymp`:
  left-invariance of geodesic ball volume, exact half-ball symmetry on `downwardRegion B`, and sharp
  two-sided exponential volume asymptotics `c * exp(Q * R) ≤ λ(B_R(p)) ≤ C * exp(Q * R)` for
  `R > 1`.

## References

* E. Damek and F. Ricci, "Harmonic analysis on solvable extensions of H-type groups", *J. Geom.
  Anal.* **2** (1992), 213–248 (DOI: `10.1007/bf02921294`).
* J. Berndt, F. Tricerri, and L. Vanhecke, *Generalized Heisenberg Groups and Damek-Ricci Harmonic
  Spaces*, Lecture Notes in Mathematics 1598, Springer, 1995 (DOI: `10.1007/bfb0076902`).
* S. Helgason, *Groups and Geometric Analysis*, Mathematical Surveys and Monographs 83, American
  Mathematical Society, 2000 (DOI: `10.1090/surv/083`).
-/

public section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal InnerProductSpace NNReal TauCeti

namespace PaperLib.SymmetricSpace

namespace DamekRicciHalfSpace

/-! ### 1. Unitriangular Shear, Involution, and Block Schur Determinants -/

section LinearDeterminantHelpers

private lemma det_shear_upper {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁]
    [AddCommGroup M₂] [Module ℝ M₂] (S : M₂ →ₗ[ℝ] M₁) :
    (LinearMap.prod (LinearMap.fst ℝ M₁ M₂ + S.comp (LinearMap.snd ℝ M₁ M₂))
      (LinearMap.snd ℝ M₁ M₂)).det = 1 := by
  let U : (M₂ →ₗ[ℝ] M₁) → (M₁ × M₂) →ₗ[ℝ] (M₁ × M₂) := fun A ↦
    LinearMap.prod (LinearMap.fst ℝ M₁ M₂ + A.comp (LinearMap.snd ℝ M₁ M₂))
      (LinearMap.snd ℝ M₁ M₂)
  have hinv : U S ∘ₗ U (-S) = LinearMap.id := by
    apply LinearMap.ext; rintro ⟨x, y⟩
    exact Prod.ext (by simp [U]) rfl
  have hne : (U S).det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg LinearMap.det hinv
    rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at h1
    exact zero_ne_one h1
  let e : (M₁ × M₂) ≃ₗ[ℝ] (M₁ × M₂) :=
    { toFun := fun p ↦ ((2 : ℝ) • p.1, p.2)
      invFun := fun p ↦ ((2⁻¹ : ℝ) • p.1, p.2)
      map_add' := fun p q ↦ Prod.ext (smul_add 2 p.1 q.1) rfl
      map_smul' := fun c p ↦ Prod.ext (smul_comm 2 c p.1) rfl
      left_inv := fun p ↦ Prod.ext
        (by dsimp only; rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]) rfl
      right_inv := fun p ↦ Prod.ext
        (by dsimp only; rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]) rfl }
  have hconj : (e : (M₁ × M₂) →ₗ[ℝ] (M₁ × M₂)) ∘ₗ U S ∘ₗ
      (e.symm : (M₁ × M₂) →ₗ[ℝ] (M₁ × M₂)) = U S ∘ₗ U S := by
    apply LinearMap.ext; rintro ⟨x, y⟩
    refine Prod.ext ?_ rfl
    change (2 : ℝ) • ((2⁻¹ : ℝ) • x + S y) = x + S y + S y
    rw [smul_add, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, two_smul, add_assoc]
  have hsq : (U S).det * (U S).det = (U S).det := by
    rw [← LinearMap.det_comp, ← hconj, LinearMap.det_conj]
  exact mul_left_cancel₀ hne (hsq.trans (_root_.mul_one (U S).det).symm)

private lemma det_shear_lower {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁]
    [AddCommGroup M₂] [Module ℝ M₂] (T : M₁ →ₗ[ℝ] M₂) :
    (LinearMap.prod (LinearMap.fst ℝ M₁ M₂)
      (T.comp (LinearMap.fst ℝ M₁ M₂) + LinearMap.snd ℝ M₁ M₂)).det = 1 := by
  let L : (M₁ × M₂) →ₗ[ℝ] (M₁ × M₂) :=
    LinearMap.prod (LinearMap.fst ℝ M₁ M₂)
      (T.comp (LinearMap.fst ℝ M₁ M₂) + LinearMap.snd ℝ M₁ M₂)
  let U : (M₂ × M₁) →ₗ[ℝ] (M₂ × M₁) :=
    LinearMap.prod (LinearMap.fst ℝ M₂ M₁ + T.comp (LinearMap.snd ℝ M₂ M₁))
      (LinearMap.snd ℝ M₂ M₁)
  let sw : (M₁ × M₂) ≃ₗ[ℝ] (M₂ × M₁) := LinearEquiv.prodComm ℝ M₁ M₂
  have hconj : (sw.symm : (M₂ × M₁) →ₗ[ℝ] (M₁ × M₂)) ∘ₗ U ∘ₗ
      (sw.symm.symm : (M₁ × M₂) →ₗ[ℝ] (M₂ × M₁)) = L := by
    apply LinearMap.ext; rintro ⟨x, y⟩
    exact Prod.ext rfl (add_comm y (T x))
  change L.det = 1
  rw [← hconj, LinearMap.det_conj U sw.symm]
  exact det_shear_upper T

private lemma det_block_schur {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁]
    [FiniteDimensional ℝ M₁] [AddCommGroup M₂] [Module ℝ M₂] [FiniteDimensional ℝ M₂]
    (L_V L_V_inv : M₁ →ₗ[ℝ] M₁) (hL₁ : L_V ∘ₗ L_V_inv = LinearMap.id)
    (hL₂ : L_V_inv ∘ₗ L_V = LinearMap.id)
    (M : M₂ →ₗ[ℝ] M₁) (N : M₁ →ₗ[ℝ] M₂) (P : M₂ →ₗ[ℝ] M₂) :
    (LinearMap.prod
      (L_V.comp (LinearMap.fst ℝ M₁ M₂) + M.comp (LinearMap.snd ℝ M₁ M₂))
      (N.comp (LinearMap.fst ℝ M₁ M₂) + P.comp (LinearMap.snd ℝ M₁ M₂))).det =
      L_V.det * (P - N ∘ₗ L_V_inv ∘ₗ M).det := by
  let K : M₂ →ₗ[ℝ] M₂ := P - N ∘ₗ L_V_inv ∘ₗ M
  let S_low : (M₁ × M₂) →ₗ[ℝ] (M₁ × M₂) :=
    LinearMap.prod (LinearMap.fst ℝ M₁ M₂)
      ((N ∘ₗ L_V_inv).comp (LinearMap.fst ℝ M₁ M₂) + LinearMap.snd ℝ M₁ M₂)
  let D_blk : (M₁ × M₂) →ₗ[ℝ] (M₁ × M₂) := LinearMap.prodMap L_V K
  let S_upp : (M₁ × M₂) →ₗ[ℝ] (M₁ × M₂) :=
    LinearMap.prod
      (LinearMap.fst ℝ M₁ M₂ + (L_V_inv ∘ₗ M).comp (LinearMap.snd ℝ M₁ M₂))
      (LinearMap.snd ℝ M₁ M₂)
  have hLv₁ : ∀ y : M₁, L_V (L_V_inv y) = y := fun y ↦ DFunLike.congr_fun hL₁ y
  have hLv₂ : ∀ x : M₁, L_V_inv (L_V x) = x := fun x ↦ DFunLike.congr_fun hL₂ x
  have hfac : LinearMap.prod
      (L_V.comp (LinearMap.fst ℝ M₁ M₂) + M.comp (LinearMap.snd ℝ M₁ M₂))
      (N.comp (LinearMap.fst ℝ M₁ M₂) + P.comp (LinearMap.snd ℝ M₁ M₂)) =
      S_low ∘ₗ D_blk ∘ₗ S_upp := by
    apply LinearMap.ext; rintro ⟨x, y⟩
    refine Prod.ext ?_ ?_
    · change L_V x + M y = L_V (x + L_V_inv (M y))
      rw [map_add, hLv₁]
    · change N x + P y = N (L_V_inv (L_V (x + L_V_inv (M y)))) + (P y - N (L_V_inv (M y)))
      rw [hLv₂, map_add]; abel
  rw [hfac, LinearMap.det_comp, LinearMap.det_comp, det_shear_lower, det_shear_upper,
    LinearMap.det_prodMap, _root_.one_mul, _root_.mul_one]

private lemma abs_det_of_comp_self_eq_id {M : Type*} [AddCommGroup M] [Module ℝ M]
    {R : M →ₗ[ℝ] M} (hR : R ∘ₗ R = LinearMap.id) : |R.det| = 1 := by
  have h1 := congrArg LinearMap.det hR
  rw [LinearMap.det_comp, LinearMap.det_id] at h1
  exact (sq_eq_sq₀ (abs_nonneg R.det) zero_le_one).mp (by rw [sq_abs, sq, h1]; norm_num)

private lemma abs_det_clifford_rot {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {B : V →L[ℝ] V →L[ℝ] Z} (hB : DamekRicci.IsHTypeBracket B) {a : ℝ} (z : Z)
    (hχ : 0 < a ^ 2 + ‖z‖ ^ 2) :
    |(((2 / (a ^ 2 + ‖z‖ ^ 2)) •
        (a • (LinearMap.id : V →ₗ[ℝ] V) + (hB.adjoint z).toLinearMap))).det| =
      (2 : ℝ) ^ Module.finrank ℝ V /
        (a ^ 2 + ‖z‖ ^ 2) ^ ((Module.finrank ℝ V : ℝ) / 2) := by
  let χ : ℝ := a ^ 2 + ‖z‖ ^ 2
  let s : ℝ := √χ
  have hs : 0 < s := Real.sqrt_pos.mpr hχ
  have hs2 : s * s = χ := Real.mul_self_sqrt hχ.le
  let J : V →ₗ[ℝ] V := (hB.adjoint z).toLinearMap
  let T : V →ₗ[ℝ] V := s⁻¹ • (a • LinearMap.id + J)
  let S : V →ₗ[ℝ] V := s⁻¹ • (a • LinearMap.id - J)
  have hST : S = LinearMap.adjoint T := by
    refine (LinearMap.eq_adjoint_iff S T).mpr fun x y ↦ ?_
    change ⟪s⁻¹ • (a • x - hB.adjoint z x), y⟫_ℝ = ⟪x, s⁻¹ • (a • y + hB.adjoint z y)⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hB.inner_adjoint_right]
    ring
  have hcomp : S ∘ₗ T = LinearMap.id := by
    ext x
    change s⁻¹ • (a • (s⁻¹ • (a • x + hB.adjoint z x)) -
      hB.adjoint z (s⁻¹ • (a • x + hB.adjoint z x))) = x
    rw [smul_comm a s⁻¹, map_smul, ← smul_sub, smul_smul, smul_add, map_add, map_smul,
      hB.adjoint_adjoint, neg_smul, sub_eq_add_neg, neg_add_rev, neg_neg]
    have hvec : a • a • x + a • hB.adjoint z x + (‖z‖ ^ 2 • x + -(a • hB.adjoint z x)) =
        χ • x := by
      rw [smul_smul, ← sq, add_comm (‖z‖ ^ 2 • x), ← add_assoc, add_assoc (a ^ 2 • x),
        add_neg_cancel, add_zero, ← add_smul]
    rw [hvec, smul_smul, show s⁻¹ * s⁻¹ * χ = 1 by rw [← hs2]; field_simp [hs.ne'], one_smul]
  have hTdet : |T.det| = 1 := by
    have hdet := congrArg LinearMap.det hcomp
    rw [LinearMap.det_comp, hST, LinearMap.det_adjoint, star_trivial, LinearMap.det_id] at hdet
    exact (sq_eq_sq₀ (abs_nonneg T.det) zero_le_one).mp (by rw [sq_abs, sq, hdet]; norm_num)
  have hLV : (2 / χ) • (a • (LinearMap.id : V →ₗ[ℝ] V) + J) = (2 / s) • T := by
    dsimp [T]; rw [smul_smul]; congr 1; rw [← hs2]; field_simp [hs.ne']
  have hspow : s ^ Module.finrank ℝ V = χ ^ ((Module.finrank ℝ V : ℝ) / 2) := by
    change √χ ^ Module.finrank ℝ V = χ ^ ((Module.finrank ℝ V : ℝ) / 2)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hχ.le]
    congr 1; ring
  change |((2 / χ) • (a • (LinearMap.id : V →ₗ[ℝ] V) + J)).det| =
    (2 : ℝ) ^ Module.finrank ℝ V / χ ^ ((Module.finrank ℝ V : ℝ) / 2)
  rw [hLV, LinearMap.det_smul, abs_mul, hTdet, _root_.mul_one,
    abs_of_pos (pow_pos (div_pos two_pos hs) _), div_pow, hspow]

end LinearDeterminantHelpers

/-! ### 2. Fréchet Derivative and Jacobian Determinant of `cayleyTransformInv` -/

section CayleyInvJacobian

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

omit [InnerProductSpace ℝ V] [InnerProductSpace ℝ Z] in
private lemma chi_pos_of_unitBall {w : (V × Z) × ℝ}
    (hw : ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < 1) :
    0 < (1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2 := by
  have : w.2 ^ 2 < 1 := by nlinarith [sq_nonneg ‖w.1.1‖, sq_nonneg ‖w.1.2‖]
  have h1mt : 0 < 1 - w.2 := by nlinarith
  positivity

omit [InnerProductSpace ℝ V] [InnerProductSpace ℝ Z] in
private lemma isOpen_cayleyUnitBall :
    IsOpen {w : (V × Z) × ℝ | ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < 1} := by
  have hcont : Continuous (fun w : (V × Z) × ℝ ↦ ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2) :=
    ((((continuous_fst.comp continuous_fst).norm.pow 2).add
      ((continuous_snd.comp continuous_fst).norm.pow 2)).add (continuous_snd.pow 2))
  exact isOpen_Iio.preimage hcont

private noncomputable def cayleyInvFDeriv (B : V →L[ℝ] V →L[ℝ] Z)
    [hB : DamekRicci.IsHTypeBracket B]
    (w : (V × Z) × ℝ) : ((V × Z) × ℝ) →L[ℝ] ((V × Z) × ℝ) :=
  let X : V := w.1.1
  let Z₀ : Z := w.1.2
  let t : ℝ := w.2
  let χ : ℝ := (1 - t) ^ 2 + ‖Z₀‖ ^ 2
  let r2 : ℝ := ‖X‖ ^ 2 + ‖Z₀‖ ^ 2 + t ^ 2
  let pX : ((V × Z) × ℝ) →L[ℝ] V :=
    (ContinuousLinearMap.fst ℝ V Z).comp (ContinuousLinearMap.fst ℝ (V × Z) ℝ)
  let pZ : ((V × Z) × ℝ) →L[ℝ] Z :=
    (ContinuousLinearMap.snd ℝ V Z).comp (ContinuousLinearMap.fst ℝ (V × Z) ℝ)
  let pt : ((V × Z) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (V × Z) ℝ
  let dχ : ((V × Z) × ℝ) →L[ℝ] ℝ :=
    (2 : ℝ) • (innerSL ℝ Z₀).comp pZ - (2 * (1 - t)) • pt
  let dr2 : ((V × Z) × ℝ) →L[ℝ] ℝ :=
    (2 : ℝ) • ((innerSL ℝ X).comp pX + (innerSL ℝ Z₀).comp pZ + t • pt)
  let dv : ((V × Z) × ℝ) →L[ℝ] V :=
    (2 * (1 - t) / χ) • pX + (2 / χ) • ((hB.adjoint Z₀).comp pX + hB.adjointCLM.flip X ∘L pZ) +
      ((-2 / χ) • pt - (2 * (1 - t) / χ ^ 2) • dχ).smulRight X -
      ((2 / χ ^ 2) • dχ).smulRight (hB.adjoint Z₀ X)
  let dz : ((V × Z) × ℝ) →L[ℝ] Z :=
    (2 / χ) • pZ - ((2 / χ ^ 2) • dχ).smulRight Z₀
  let du : ((V × Z) × ℝ) →L[ℝ] ℝ :=
    -(1 - r2)⁻¹ • dr2 - χ⁻¹ • dχ
  (dv.prod dz).prod du

private lemma hasFDerivAt_cayleyTransformInv (B : V →L[ℝ] V →L[ℝ] Z)
    [hB : DamekRicci.IsHTypeBracket B] {w : (V × Z) × ℝ}
    (hw : ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < 1) :
    HasFDerivAt (toProd B ∘ cayleyTransformInv B) (cayleyInvFDeriv B w) w := by
  let pX : ((V × Z) × ℝ) →L[ℝ] V :=
    (ContinuousLinearMap.fst ℝ V Z).comp (ContinuousLinearMap.fst ℝ (V × Z) ℝ)
  let pZ : ((V × Z) × ℝ) →L[ℝ] Z :=
    (ContinuousLinearMap.snd ℝ V Z).comp (ContinuousLinearMap.fst ℝ (V × Z) ℝ)
  let pt : ((V × Z) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (V × Z) ℝ
  have hpX : HasFDerivAt (fun q : (V × Z) × ℝ ↦ q.1.1) pX w := pX.hasFDerivAt
  have hpZ : HasFDerivAt (fun q : (V × Z) × ℝ ↦ q.1.2) pZ w := pZ.hasFDerivAt
  have hpt : HasFDerivAt (fun q : (V × Z) × ℝ ↦ q.2) pt w := pt.hasFDerivAt
  let χ : ℝ := (1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2
  have hχ_pos : 0 < χ := chi_pos_of_unitBall hw
  let r2 : ℝ := ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2
  have h1mr2 : 0 < 1 - r2 := sub_pos.mpr hw
  let dχ : ((V × Z) × ℝ) →L[ℝ] ℝ :=
    (2 : ℝ) • (innerSL ℝ w.1.2).comp pZ - (2 * (1 - w.2)) • pt
  have h1mt : HasFDerivAt (fun q : (V × Z) × ℝ ↦ 1 - q.2) (-pt) w := hpt.const_sub 1
  have h1mt_sq : HasFDerivAt (fun q : (V × Z) × ℝ ↦ (1 - q.2) ^ 2)
      (-(2 * (1 - w.2)) • pt) w :=
    (h1mt.pow 2).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ by simp [pt])
  have hdχ : HasFDerivAt (fun q : (V × Z) × ℝ ↦ (1 - q.2) ^ 2 + ‖q.1.2‖ ^ 2) dχ w :=
    (h1mt_sq.add hpZ.norm_sq).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ by
      simp [dχ, pt, pZ]; ring)
  let dr2 : ((V × Z) × ℝ) →L[ℝ] ℝ :=
    (2 : ℝ) • ((innerSL ℝ w.1.1).comp pX + (innerSL ℝ w.1.2).comp pZ + w.2 • pt)
  have ht_sq : HasFDerivAt (fun q : (V × Z) × ℝ ↦ q.2 ^ 2) ((2 * w.2) • pt) w :=
    (hpt.pow 2).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ by simp [pt])
  have hnum : HasFDerivAt (fun q : (V × Z) × ℝ ↦ 1 - (‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2 + q.2 ^ 2))
      (-dr2) w :=
    (((hpX.norm_sq.add hpZ.norm_sq).add ht_sq).const_sub 1).congr_fderiv
      (ContinuousLinearMap.ext fun δ ↦ by simp [dr2, pX, pZ, pt]; ring)
  have hadj : HasFDerivAt (fun q : (V × Z) × ℝ ↦ hB.adjoint q.1.2 q.1.1)
      ((hB.adjoint w.1.2).comp pX + hB.adjointCLM.flip w.1.1 ∘L pZ) w := by
    have hc : HasFDerivAt (fun q : (V × Z) × ℝ ↦ hB.adjointCLM q.1.2)
        (hB.adjointCLM.comp pZ) w := hB.adjointCLM.hasFDerivAt.comp w hpZ
    have hclm := hc.clm_apply hpX
    simp_rw [DamekRicci.IsHTypeBracket.adjointCLM_apply] at hclm
    exact hclm.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hc2 : HasFDerivAt (fun q : (V × Z) × ℝ ↦ 2 / ((1 - q.2) ^ 2 + ‖q.1.2‖ ^ 2))
      (-((2 / χ ^ 2) • dχ)) w := by
    have hrew : (fun q : (V × Z) × ℝ ↦ 2 / ((1 - q.2) ^ 2 + ‖q.1.2‖ ^ 2)) =
        fun q ↦ 2 * ((1 - q.2) ^ 2 + ‖q.1.2‖ ^ 2)⁻¹ := by funext q; rw [div_eq_mul_inv]
    rw [hrew]
    refine (((hasFDerivAt_inv hχ_pos.ne').comp w hdχ).const_mul 2).congr_fderiv
      (ContinuousLinearMap.ext fun δ ↦ ?_)
    change 2 * (dχ δ * -(χ ^ 2)⁻¹) = -(2 / χ ^ 2 * dχ δ)
    ring
  have hc1 : HasFDerivAt (fun q : (V × Z) × ℝ ↦ 2 * (1 - q.2) / ((1 - q.2) ^ 2 + ‖q.1.2‖ ^ 2))
      ((-2 / χ) • pt - (2 * (1 - w.2) / χ ^ 2) • dχ) w := by
    have hrew : (fun q : (V × Z) × ℝ ↦ 2 * (1 - q.2) / ((1 - q.2) ^ 2 + ‖q.1.2‖ ^ 2)) =
        fun q ↦ (1 - q.2) * (2 / ((1 - q.2) ^ 2 + ‖q.1.2‖ ^ 2)) := by funext q; ring
    rw [hrew]
    refine (h1mt.mul hc2).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
    have hχ_def : (1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2 = χ := rfl
    simp only [hχ_def, add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]
    ring
  have hdv : HasFDerivAt (fun q : (V × Z) × ℝ ↦ (cayleyTransformInv B q).v)
      ((2 * (1 - w.2) / χ) • pX +
        (2 / χ) • ((hB.adjoint w.1.2).comp pX + hB.adjointCLM.flip w.1.1 ∘L pZ) +
        ((-2 / χ) • pt - (2 * (1 - w.2) / χ ^ 2) • dχ).smulRight w.1.1 -
        ((2 / χ ^ 2) • dχ).smulRight (hB.adjoint w.1.2 w.1.1)) w := by
    simp_rw [v_cayleyTransformInv]
    refine ((hc1.smul hpX).add (hc2.smul hadj)).congr_fderiv
      (ContinuousLinearMap.ext fun δ ↦ ?_)
    have hχ_def : (1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2 = χ := rfl
    simp only [hχ_def, add_apply, sub_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
      neg_smul]
    abel
  have hdz : HasFDerivAt (fun q : (V × Z) × ℝ ↦ (cayleyTransformInv B q).z)
      ((2 / χ) • pZ - ((2 / χ ^ 2) • dχ).smulRight w.1.2) w := by
    simp_rw [z_cayleyTransformInv]
    refine (hc2.smul hpZ).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
    change (2 / χ) • pZ δ + (-(2 / χ ^ 2 * dχ δ)) • w.1.2 =
      (2 / χ) • pZ δ - (2 / χ ^ 2 * dχ δ) • w.1.2
    rw [neg_smul, sub_eq_add_neg]
  have hdu : HasFDerivAt (fun q : (V × Z) × ℝ ↦ (cayleyTransformInv B q).logHeight)
      (-(1 - r2)⁻¹ • dr2 - χ⁻¹ • dχ) w := by
    simp_rw [logHeight_cayleyTransformInv]
    have hev : (fun q : (V × Z) × ℝ ↦
        Real.log ((1 - (‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2 + q.2 ^ 2)) /
          ((1 - q.2) ^ 2 + ‖q.1.2‖ ^ 2))) =ᶠ[𝓝 w]
        fun q ↦ Real.log (1 - (‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2 + q.2 ^ 2)) -
          Real.log ((1 - q.2) ^ 2 + ‖q.1.2‖ ^ 2) := by
      filter_upwards [isOpen_cayleyUnitBall.mem_nhds hw] with q hq
      exact Real.log_div (sub_pos.mpr hq).ne' (chi_pos_of_unitBall hq).ne'
    refine (((hnum.log h1mr2.ne').sub (hdχ.log hχ_pos.ne')).congr_of_eventuallyEq hev).congr_fderiv
      (ContinuousLinearMap.ext fun δ ↦ ?_)
    have hr2_def : ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 = r2 := rfl
    have hχ_def : (1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2 = χ := rfl
    simp only [hr2_def, hχ_def, sub_apply, neg_apply, smul_apply, smul_eq_mul]
    ring
  have hcomp : toProd B ∘ cayleyTransformInv B =
      fun q ↦ (((cayleyTransformInv B q).v, (cayleyTransformInv B q).z),
        (cayleyTransformInv B q).logHeight) := rfl
  rw [hcomp]
  exact ((hdv.prodMk hdz).prodMk hdu).congr_fderiv (by rfl)

/-- On the open Euclidean unit ball, `toProd B ∘ cayleyTransformInv B` is differentiable over `ℝ`.
-/
theorem differentiableAt_cayleyTransformInv (B : V →L[ℝ] V →L[ℝ] Z)
    [DamekRicci.IsHTypeBracket B] {w : (V × Z) × ℝ}
    (hw : ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < 1) :
    DifferentiableAt ℝ (toProd B ∘ cayleyTransformInv B) w :=
  (hasFDerivAt_cayleyTransformInv B hw).differentiableAt

/-- Exact Jacobian determinant magnitude of `toProd B ∘ cayleyTransformInv B` on the open Euclidean
unit ball:
`|(fderiv ℝ (toProd B ∘ cayleyTransformInv B) w).det| = 2^(dim V + dim Z + 1) / (χ^Q * (1 - ‖w‖₂²))`
where `χ = (1 - w.2)^2 + ‖w.1.2‖^2` and `Q = homogDim V Z`. -/
theorem abs_det_fderiv_cayleyTransformInv [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
    (B : V →L[ℝ] V →L[ℝ] Z) [hB : DamekRicci.IsHTypeBracket B] {w : (V × Z) × ℝ}
    (hw : ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < 1) :
    |(fderiv ℝ (toProd B ∘ cayleyTransformInv B) w).det| =
      (2 : ℝ) ^ (Module.finrank ℝ V + Module.finrank ℝ Z + 1) /
        (((1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2) ^ homogDim V Z *
          (1 - (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2))) := by
  rw [(hasFDerivAt_cayleyTransformInv B hw).fderiv]
  let X : V := w.1.1
  let Z₀ : Z := w.1.2
  let t : ℝ := w.2
  let χ : ℝ := (1 - t) ^ 2 + ‖Z₀‖ ^ 2
  have hχ : 0 < χ := chi_pos_of_unitBall hw
  let r2 : ℝ := ‖X‖ ^ 2 + ‖Z₀‖ ^ 2 + t ^ 2
  have h1mr2 : 0 < 1 - r2 := sub_pos.mpr hw
  let J : V →ₗ[ℝ] V := (hB.adjoint Z₀).toLinearMap
  let L_V : V →ₗ[ℝ] V := (2 / χ) • ((1 - t) • LinearMap.id + J)
  let L_V_inv : V →ₗ[ℝ] V := (2⁻¹ : ℝ) • ((1 - t) • LinearMap.id - J)
  have hL₁ : L_V ∘ₗ L_V_inv = LinearMap.id := by
    ext x
    change (2 / χ) • ((1 - t) • ((2⁻¹ : ℝ) • ((1 - t) • x - hB.adjoint Z₀ x)) +
      hB.adjoint Z₀ ((2⁻¹ : ℝ) • ((1 - t) • x - hB.adjoint Z₀ x))) = x
    rw [smul_comm (1 - t) (2⁻¹ : ℝ), map_smul, ← smul_add, smul_smul, smul_sub, map_sub,
      map_smul, hB.adjoint_adjoint, neg_smul, sub_neg_eq_add]
    have hvec : (1 - t) • (1 - t) • x - (1 - t) • hB.adjoint Z₀ x +
        ((1 - t) • hB.adjoint Z₀ x + ‖Z₀‖ ^ 2 • x) = χ • x := by
      rw [smul_smul, ← sq, show χ • x = (1 - t) ^ 2 • x + ‖Z₀‖ ^ 2 • x from add_smul _ _ x]
      abel
    rw [hvec, smul_smul, show 2 / χ * 2⁻¹ * χ = 1 by field_simp [hχ.ne'], one_smul]
  have hL₂ : L_V_inv ∘ₗ L_V = LinearMap.id := by
    ext x
    change (2⁻¹ : ℝ) • ((1 - t) • ((2 / χ) • ((1 - t) • x + hB.adjoint Z₀ x)) -
      hB.adjoint Z₀ ((2 / χ) • ((1 - t) • x + hB.adjoint Z₀ x))) = x
    rw [smul_comm (1 - t) (2 / χ), map_smul, ← smul_sub, smul_smul, smul_add, map_add,
      map_smul, hB.adjoint_adjoint, neg_smul, sub_eq_add_neg, neg_add_rev, neg_neg]
    have hvec : (1 - t) • (1 - t) • x + (1 - t) • hB.adjoint Z₀ x +
        (‖Z₀‖ ^ 2 • x + -((1 - t) • hB.adjoint Z₀ x)) = χ • x := by
      rw [smul_smul, ← sq, add_comm (‖Z₀‖ ^ 2 • x), ← add_assoc,
        add_assoc ((1 - t) ^ 2 • x), add_neg_cancel, add_zero, ← add_smul]
    rw [hvec, smul_smul, show 2⁻¹ * (2 / χ) * χ = 1 by field_simp [hχ.ne'], one_smul]
  let sLin : (Z × ℝ) →ₗ[ℝ] ℝ :=
    (innerSL ℝ Z₀).toLinearMap.comp (LinearMap.fst ℝ Z ℝ) -
      (1 - t) • LinearMap.snd ℝ Z ℝ
  let M : (Z × ℝ) →ₗ[ℝ] V :=
    ((-2 / χ) • LinearMap.snd ℝ Z ℝ - (4 * (1 - t) / χ ^ 2) • sLin).smulRight X -
      ((4 / χ ^ 2) • sLin).smulRight (hB.adjoint Z₀ X) +
      (2 / χ) • (hB.adjointCLM.flip X).toLinearMap.comp (LinearMap.fst ℝ Z ℝ)
  let N : V →ₗ[ℝ] (Z × ℝ) :=
    LinearMap.prod 0 (-(2 / (1 - r2)) • (innerSL ℝ X).toLinearMap)
  let P : (Z × ℝ) →ₗ[ℝ] (Z × ℝ) :=
    LinearMap.prod
      ((2 / χ) • LinearMap.fst ℝ Z ℝ - ((4 / χ ^ 2) • sLin).smulRight Z₀)
      (-(2 / (1 - r2)) • ((innerSL ℝ Z₀).toLinearMap.comp (LinearMap.fst ℝ Z ℝ) +
          t • LinearMap.snd ℝ Z ℝ) - (2 / χ) • sLin)
  let eAssoc : ((V × Z) × ℝ) ≃ₗ[ℝ] V × (Z × ℝ) := LinearEquiv.prodAssoc ℝ V Z ℝ
  have hconj : (eAssoc : ((V × Z) × ℝ) →ₗ[ℝ] V × (Z × ℝ)) ∘ₗ
      (cayleyInvFDeriv B w).toLinearMap ∘ₗ
      (eAssoc.symm : V × (Z × ℝ) →ₗ[ℝ] (V × Z) × ℝ) =
      LinearMap.prod
        (L_V.comp (LinearMap.fst ℝ V (Z × ℝ)) + M.comp (LinearMap.snd ℝ V (Z × ℝ)))
        (N.comp (LinearMap.fst ℝ V (Z × ℝ)) + P.comp (LinearMap.snd ℝ V (Z × ℝ))) := by
    apply LinearMap.ext; rintro ⟨δX, δZ, δt⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (2 * (1 - t) / χ) • δX +
          (2 / χ) • (hB.adjoint Z₀ δX + hB.adjointCLM δZ X) +
          (-2 / χ * δt - 2 * (1 - t) / χ ^ 2 * (2 * ⟪Z₀, δZ⟫_ℝ - 2 * (1 - t) * δt)) • X -
          (2 / χ ^ 2 * (2 * ⟪Z₀, δZ⟫_ℝ - 2 * (1 - t) * δt)) • hB.adjoint Z₀ X =
        (2 / χ) • ((1 - t) • δX + hB.adjoint Z₀ δX) +
          (((-2 / χ * δt - 4 * (1 - t) / χ ^ 2 * (⟪Z₀, δZ⟫_ℝ - (1 - t) * δt)) • X -
            (4 / χ ^ 2 * (⟪Z₀, δZ⟫_ℝ - (1 - t) * δt)) • hB.adjoint Z₀ X) +
            (2 / χ) • hB.adjointCLM δZ X)
      rw [smul_add, smul_add, smul_smul]
      have hc1 : 2 * (1 - t) / χ = 2 / χ * (1 - t) := by ring
      have hcX : -2 / χ * δt - 2 * (1 - t) / χ ^ 2 * (2 * ⟪Z₀, δZ⟫_ℝ - 2 * (1 - t) * δt) =
          -2 / χ * δt - 4 * (1 - t) / χ ^ 2 * (⟪Z₀, δZ⟫_ℝ - (1 - t) * δt) := by ring
      have hcJX : 2 / χ ^ 2 * (2 * ⟪Z₀, δZ⟫_ℝ - 2 * (1 - t) * δt) =
          4 / χ ^ 2 * (⟪Z₀, δZ⟫_ℝ - (1 - t) * δt) := by ring
      rw [hc1, hcX, hcJX]; abel
    · change (2 / χ) • δZ - (2 / χ ^ 2 * (2 * ⟪Z₀, δZ⟫_ℝ - 2 * (1 - t) * δt)) • Z₀ =
        0 + ((2 / χ) • δZ - (4 / χ ^ 2 * (⟪Z₀, δZ⟫_ℝ - (1 - t) * δt)) • Z₀)
      rw [zero_add]; congr 2; ring
    · change -(1 - r2)⁻¹ * (2 * (⟪X, δX⟫_ℝ + ⟪Z₀, δZ⟫_ℝ + t * δt)) -
          χ⁻¹ * (2 * ⟪Z₀, δZ⟫_ℝ - 2 * (1 - t) * δt) =
        -(2 / (1 - r2)) * ⟪X, δX⟫_ℝ +
          (-(2 / (1 - r2)) * (⟪Z₀, δZ⟫_ℝ + t * δt) -
            2 / χ * (⟪Z₀, δZ⟫_ℝ - (1 - t) * δt))
      ring
  have hinner_LM : ∀ ξ : Z × ℝ, ⟪X, L_V_inv (M ξ)⟫_ℝ = -(‖X‖ ^ 2 * sLin ξ) / χ := by
    rintro ⟨δZ, δt⟩
    have hadj_inv : ∀ y : V,
        ⟪X, L_V_inv y⟫_ℝ = (2⁻¹ : ℝ) * ⟪(1 - t) • X + hB.adjoint Z₀ X, y⟫_ℝ :=
      fun y ↦ by
        change ⟪X, (2⁻¹ : ℝ) • ((1 - t) • y - hB.adjoint Z₀ y)⟫_ℝ = _
        rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
          hB.inner_adjoint_right, inner_add_left, real_inner_smul_left]; ring
    rw [hadj_inv]
    let α : ℝ := -2 / χ * δt - 4 * (1 - t) / χ ^ 2 * sLin (δZ, δt)
    let β : ℝ := -(4 / χ ^ 2 * sLin (δZ, δt))
    have hM_eq : M (δZ, δt) = α • X + β • hB.adjoint Z₀ X + (2 / χ) • hB.adjoint δZ X := by
      change (α • X - (4 / χ ^ 2 * sLin (δZ, δt)) • hB.adjoint Z₀ X) +
          (2 / χ) • hB.adjointCLM δZ X =
        α • X + β • hB.adjoint Z₀ X + (2 / χ) • hB.adjoint δZ X
      dsimp only [β]
      rw [DamekRicci.IsHTypeBracket.adjointCLM_apply, neg_smul, sub_eq_add_neg]
    have horth : ∀ z : Z, ⟪X, hB.adjoint z X⟫_ℝ = 0 := fun z ↦
      (real_inner_comm (hB.adjoint z X) X).trans (hB.inner_adjoint_self z X)
    rw [hM_eq, inner_add_right, inner_add_right, inner_add_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hB.inner_adjoint_self, horth Z₀,
      horth δZ, hB.inner_adjoint_adjoint, real_inner_self_eq_norm_sq, hB.inner_adjoint_polar]
    have hs_def : sLin (δZ, δt) = ⟪Z₀, δZ⟫_ℝ - (1 - t) * δt := rfl
    have hχ_def : (1 - t) ^ 2 + ‖Z₀‖ ^ 2 = χ := rfl
    dsimp only [α, β]
    field_simp [hχ.ne']
    rw [hs_def, ← hχ_def]; ring
  let R_η : (Z × ℝ) →ₗ[ℝ] (Z × ℝ) :=
    LinearMap.id - ((2 / χ) • sLin).smulRight (Z₀, -(1 - t))
  let Λ : (Z × ℝ) →ₗ[ℝ] (Z × ℝ) :=
    LinearMap.prodMap ((2 / χ) • LinearMap.id) (-(2 / (1 - r2)) • LinearMap.id)
  have hK_eq : P - N ∘ₗ L_V_inv ∘ₗ M = Λ ∘ₗ R_η := by
    apply LinearMap.ext; rintro ⟨δZ, δt⟩
    refine Prod.ext ?_ ?_
    · change ((2 / χ) • δZ - (4 / χ ^ 2 * sLin (δZ, δt)) • Z₀) - 0 =
        (2 / χ) • (δZ - (2 / χ * sLin (δZ, δt)) • Z₀)
      rw [sub_zero, smul_sub, smul_smul]; congr 2; field_simp [hχ.ne']; ring
    · have hN2 : (N (L_V_inv (M (δZ, δt)))).2 =
          -(2 / (1 - r2)) * (-(‖X‖ ^ 2 * sLin (δZ, δt)) / χ) := by
        change -(2 / (1 - r2)) * ⟪X, L_V_inv (M (δZ, δt))⟫_ℝ = _
        rw [hinner_LM]
      change (P (δZ, δt)).2 - (N (L_V_inv (M (δZ, δt)))).2 = (Λ (R_η (δZ, δt))).2
      rw [hN2]
      change (-(2 / (1 - r2)) * (⟪Z₀, δZ⟫_ℝ + t * δt) - 2 / χ * sLin (δZ, δt)) -
          -(2 / (1 - r2)) * (-(‖X‖ ^ 2 * sLin (δZ, δt)) / χ) =
        -(2 / (1 - r2)) * (δt - 2 / χ * sLin (δZ, δt) * -(1 - t))
      have hs_def : sLin (δZ, δt) = ⟪Z₀, δZ⟫_ℝ - (1 - t) * δt := rfl
      have hr2_def : ‖X‖ ^ 2 + ‖Z₀‖ ^ 2 + t ^ 2 = r2 := rfl
      have hχ_def : (1 - t) ^ 2 + ‖Z₀‖ ^ 2 = χ := rfl
      field_simp [hχ.ne', h1mr2.ne']
      rw [hs_def, ← hr2_def, ← hχ_def]; ring
  have hR_inv : R_η ∘ₗ R_η = LinearMap.id := by
    have hs_η : sLin (Z₀, -(1 - t)) = χ := by
      change ⟪Z₀, Z₀⟫_ℝ - (1 - t) * -(1 - t) = (1 - t) ^ 2 + ‖Z₀‖ ^ 2
      rw [real_inner_self_eq_norm_sq]; ring
    apply LinearMap.ext; intro ξ
    have h1 : ∀ u : Z × ℝ, R_η u = u - (2 / χ * sLin u) • (Z₀, -(1 - t)) := fun _ ↦ rfl
    have h2 : sLin (R_η ξ) = -sLin ξ := by
      rw [h1 ξ, map_sub, map_smul, hs_η, smul_eq_mul]; field_simp [hχ.ne']; ring
    change R_η (R_η ξ) = ξ
    rw [h1 (R_η ξ), h2, h1 ξ, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hdet_eq : (cayleyInvFDeriv B w).det = L_V.det * (Λ.det * R_η.det) := by
    change LinearMap.det (cayleyInvFDeriv B w).toLinearMap = _
    rw [← LinearMap.det_conj (cayleyInvFDeriv B w).toLinearMap eAssoc, hconj,
      det_block_schur L_V L_V_inv hL₁ hL₂ M N P, hK_eq, LinearMap.det_comp]
  have hLV_abs : |L_V.det| =
      (2 : ℝ) ^ Module.finrank ℝ V / χ ^ ((Module.finrank ℝ V : ℝ) / 2) :=
    abs_det_clifford_rot hB Z₀ hχ
  have hΛ_abs : |Λ.det| = (2 / χ) ^ Module.finrank ℝ Z * (2 / (1 - r2)) := by
    dsimp [Λ]
    rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_id,
      LinearMap.det_id, Module.finrank_self, pow_one, _root_.mul_one, _root_.mul_one, abs_mul,
      abs_of_pos (pow_pos (div_pos two_pos hχ) _), abs_neg, abs_of_pos (div_pos two_pos h1mr2)]
  have hR_abs : |R_η.det| = 1 := abs_det_of_comp_self_eq_id hR_inv
  rw [hdet_eq, abs_mul, abs_mul, hLV_abs, hΛ_abs, hR_abs, _root_.mul_one, div_pow,
    ← Real.rpow_natCast χ (Module.finrank ℝ Z)]
  have hχ_pow1 : 0 < χ ^ ((Module.finrank ℝ V : ℝ) / 2) := Real.rpow_pos_of_pos hχ _
  have hχ_pow2 : 0 < χ ^ (Module.finrank ℝ Z : ℝ) := Real.rpow_pos_of_pos hχ _
  have hχ_comb : χ ^ ((Module.finrank ℝ V : ℝ) / 2) * χ ^ (Module.finrank ℝ Z : ℝ) =
      χ ^ homogDim V Z := by rw [← Real.rpow_add hχ, ← homogDim_def]
  change (2 : ℝ) ^ Module.finrank ℝ V / χ ^ ((Module.finrank ℝ V : ℝ) / 2) *
      ((2 : ℝ) ^ Module.finrank ℝ Z / χ ^ (Module.finrank ℝ Z : ℝ) * (2 / (1 - r2))) =
    (2 : ℝ) ^ (Module.finrank ℝ V + Module.finrank ℝ Z + 1) / (χ ^ homogDim V Z * (1 - r2))
  rw [pow_add, pow_add, pow_one, ← hχ_comb]
  field_simp [hχ_pow1.ne', hχ_pow2.ne', h1mr2.ne']

end CayleyInvJacobian

/-! ### 3. Purely Radial Haar Density on the Open Unit Ball -/

section RadialHaarDensity

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]

private lemma isAddHaarMeasure_volume_prod :
    (volume : Measure ((V × Z) × ℝ)).IsAddHaarMeasure := by
  let E₁ := WithLp 2 (V × Z)
  let E₂ := WithLp 2 (E₁ × ℝ)
  let eLin : E₂ ≃ₗ[ℝ] (V × Z) × ℝ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ ℝ).toLinearEquiv.trans
      ((WithLp.prodContinuousLinearEquiv 2 ℝ V Z).toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ))
  have hmp : MeasurePreserving eLin volume volume :=
    ((WithLp.volume_preserving_ofLp V Z).prod (MeasurePreserving.id (volume : Measure ℝ))).comp
      (WithLp.volume_preserving_ofLp E₁ ℝ)
  exact hmp.map_eq ▸ Measure.MapLinearEquiv.isAddHaarMeasure (volume : Measure E₂) eLin

omit [FiniteDimensional ℝ V] in
private lemma measurableSet_of_isOpen {B : V →L[ℝ] V →L[ℝ] Z}
    {O : Set (DamekRicciHalfSpace V Z (fun x y ↦ B x y))} (hO : IsOpen O) :
    MeasurableSet O := by
  have hcont_symm : Continuous (toProd B).symm := continuous_id
  have hmeas_to : Measurable (toProd B) := measurable_id
  have hO' : IsOpen ((toProd B).symm ⁻¹' O) := hO.preimage hcont_symm
  have hpre : O = toProd B ⁻¹' ((toProd B).symm ⁻¹' O) := by
    ext p; simp
  rw [hpre]
  exact hmeas_to hO'.measurableSet

omit [FiniteDimensional ℝ V] in
private lemma measurableSet_image_cayleyTransform (B : V →L[ℝ] V →L[ℝ] Z)
    [DamekRicci.IsHTypeBracket B] {E : Set (DamekRicciHalfSpace V Z (fun x y ↦ B x y))}
    (hE : MeasurableSet E) : MeasurableSet (cayleyTransform B '' E) := by
  let eHomeo : DamekRicciHalfSpace V Z (fun x y ↦ B x y) ≃ₜ
      {w : (V × Z) × ℝ | ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < 1} :=
    { toFun := fun p ↦ ⟨cayleyTransform B p, cayleyTransform_mem_unitBall B p⟩
      invFun := fun w ↦ cayleyTransformInv B w.1
      left_inv := cayleyTransformInv_cayleyTransform B
      right_inv := fun w ↦ Subtype.ext (cayleyTransform_cayleyTransformInv B w.2)
      continuous_toFun := (continuous_cayleyTransform B).subtype_mk _
      continuous_invFun := (continuousOn_cayleyTransformInv B).comp_continuous
        continuous_subtype_val fun w ↦ w.2 }
  let eProd : DamekRicciHalfSpace V Z (fun x y ↦ B x y) ≃ₜ (V × Z) × ℝ :=
    { toEquiv := toProd B, continuous_toFun := continuous_id, continuous_invFun := continuous_id }
  let eMeas : DamekRicciHalfSpace V Z (fun x y ↦ B x y) ≃ᵐ (V × Z) × ℝ :=
    { toEquiv := toProd B, measurable_toFun := measurable_id, measurable_invFun := measurable_id }
  let Φ : (V × Z) × ℝ → (V × Z) × ℝ := Subtype.val ∘ eHomeo ∘ eProd.symm
  have hopen : IsOpenEmbedding Φ :=
    isOpen_cayleyUnitBall.isOpenEmbedding_subtypeVal.comp
      (eHomeo.isOpenEmbedding.comp eProd.symm.isOpenEmbedding)
  have hE' : MeasurableSet (eMeas '' E) := eMeas.measurableEmbedding.measurableSet_image.mpr hE
  have himg : Φ '' (eMeas '' E) = cayleyTransform B '' E := by
    ext w; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨p, hp, ?_⟩
      change cayleyTransform B ((toProd B).symm (toProd B p)) = cayleyTransform B p
      rw [(toProd B).symm_apply_apply]
    · rintro ⟨p, hp, rfl⟩
      refine ⟨toProd B p, ⟨p, hp, rfl⟩, ?_⟩
      change cayleyTransform B ((toProd B).symm (toProd B p)) = cayleyTransform B p
      rw [(toProd B).symm_apply_apply]
  rw [← himg]
  exact hopen.measurableEmbedding.measurableSet_image.mpr hE'

private lemma measurable_cayleyTransformInv (B : V →L[ℝ] V →L[ℝ] Z)
    [hB : DamekRicci.IsHTypeBracket B] : Measurable (cayleyTransformInv B) := by
  have hX : Measurable (fun w : (V × Z) × ℝ ↦ w.1.1) := measurable_fst.comp measurable_fst
  have hZ : Measurable (fun w : (V × Z) × ℝ ↦ w.1.2) := measurable_snd.comp measurable_fst
  have ht : Measurable (fun w : (V × Z) × ℝ ↦ w.2) := measurable_snd
  have hχ : Measurable (fun w : (V × Z) × ℝ ↦ (1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2) :=
    ((measurable_const.sub ht).pow_const 2).add (hZ.norm.pow_const 2)
  have hr : Measurable (fun w : (V × Z) × ℝ ↦ 1 - (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2)) :=
    measurable_const.sub (((hX.norm.pow_const 2).add (hZ.norm.pow_const 2)).add (ht.pow_const 2))
  have hadj : Measurable (fun w : (V × Z) × ℝ ↦ hB.adjoint w.1.2 w.1.1) := by
    simp_rw [← DamekRicci.IsHTypeBracket.adjointCLM_apply]
    exact ((hB.adjointCLM.continuous.comp (continuous_snd.comp continuous_fst)).clm_apply
      (continuous_fst.comp continuous_fst)).measurable
  have hprod : Measurable (toProd B ∘ cayleyTransformInv B) := by
    have hcomp : toProd B ∘ cayleyTransformInv B =
        fun w ↦ (((cayleyTransformInv B w).v, (cayleyTransformInv B w).z),
          (cayleyTransformInv B w).logHeight) := rfl
    rw [hcomp]
    simp_rw [v_cayleyTransformInv, z_cayleyTransformInv, logHeight_cayleyTransformInv]
    exact (((((measurable_const.mul (measurable_const.sub ht)).div hχ).smul hX).add
      ((measurable_const.div hχ).smul hadj)).prodMk
      ((measurable_const.div hχ).smul hZ)).prodMk (Real.measurable_log.comp (hr.div hχ))
  have hsymm : Measurable (toProd B).symm := measurable_id
  have heq : cayleyTransformInv B = (toProd B).symm ∘ (toProd B ∘ cayleyTransformInv B) := by
    funext w; exact ((toProd B).symm_apply_apply _).symm
  rw [heq]
  exact hsymm.comp hprod

/-- **Purely radial Haar integral formula in the Cayley ball model**: for every measurable set
`E ⊆ DamekRicciHalfSpace V Z (fun x y ↦ B x y)`, the Damek–Ricci Haar measure equals the Lebesgue
integral of `2 ^ (dim V + dim Z + 1) * (1 - ‖w‖₂²) ^ (-(homogDim V Z + 1))` over `C(E)`. -/
theorem haarMeasure_eq_setLIntegral_cayleyTransform (B : V →L[ℝ] V →L[ℝ] Z)
    [DamekRicci.IsHTypeBracket B] {E : Set (DamekRicciHalfSpace V Z (fun x y ↦ B x y))}
    (hE : MeasurableSet E) :
    haarMeasure (volume : Measure V) (volume : Measure Z) E =
      ∫⁻ w in cayleyTransform B '' E,
        ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ V + Module.finrank ℝ Z + 1) *
          (1 - (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2)) ^ (-(homogDim V Z + 1))) ∂volume := by
  have _ : (volume : Measure ((V × Z) × ℝ)).IsAddHaarMeasure := isAddHaarMeasure_volume_prod
  let Q : ℝ := homogDim V Z
  let d₀ : ℕ := Module.finrank ℝ V + Module.finrank ℝ Z + 1
  let w₀ : (V × Z) × ℝ → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (Real.exp (-Q * q.2))
  let s : Set ((V × Z) × ℝ) := cayleyTransform B '' E
  have hs : MeasurableSet s := measurableSet_image_cayleyTransform B hE
  let Ψ : (V × Z) × ℝ → (V × Z) × ℝ := toProd B ∘ cayleyTransformInv B
  have hsub : ∀ w ∈ s, ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < 1 := by
    rintro _ ⟨p, _, rfl⟩; exact cayleyTransform_mem_unitBall B p
  have hf' : ∀ w ∈ s, HasFDerivWithinAt Ψ (fderiv ℝ Ψ w) s w := fun w hw ↦
    (differentiableAt_cayleyTransformInv B (hsub w hw)).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn Ψ s := fun w₁ hw₁ w₂ hw₂ hΨ ↦ by
    have hinv : cayleyTransformInv B w₁ = cayleyTransformInv B w₂ := (toProd B).injective hΨ
    rw [← cayleyTransform_cayleyTransformInv B (hsub w₁ hw₁), hinv,
      cayleyTransform_cayleyTransformInv B (hsub w₂ hw₂)]
  have himg : Ψ '' s = (toProd B).symm ⁻¹' E := by
    ext q; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      change (toProd B).symm (toProd B (cayleyTransformInv B (cayleyTransform B p))) ∈ E
      rwa [cayleyTransformInv_cayleyTransform, (toProd B).symm_apply_apply]
    · intro hq
      refine ⟨cayleyTransform B ((toProd B).symm q), ⟨(toProd B).symm q, hq, rfl⟩, ?_⟩
      change toProd B (cayleyTransformInv B (cayleyTransform B ((toProd B).symm q))) = q
      rw [cayleyTransformInv_cayleyTransform, (toProd B).apply_symm_apply]
  have hsymm : Measurable (toProd B).symm := measurable_id
  have hpre_meas : MeasurableSet ((toProd B).symm ⁻¹' E) := hsymm hE
  rw [haarMeasure_def, Measure.map_apply hsymm hE]
  change ((volume : Measure ((V × Z) × ℝ)).withDensity w₀) ((toProd B).symm ⁻¹' E) = _
  rw [withDensity_apply w₀ hpre_meas, ← himg,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hf' hinj w₀]
  refine setLIntegral_congr_fun hs fun w hw ↦ ?_
  have hw_lt : ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < 1 := hsub w hw
  let χ : ℝ := (1 - w.2) ^ 2 + ‖w.1.2‖ ^ 2
  have hχ : 0 < χ := chi_pos_of_unitBall hw_lt
  let a : ℝ := 1 - (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2)
  have ha : 0 < a := sub_pos.mpr hw_lt
  have hdet : |(fderiv ℝ Ψ w).det| = (2 : ℝ) ^ d₀ / (χ ^ Q * a) :=
    abs_det_fderiv_cayleyTransformInv B hw_lt
  have hw₀_val : Real.exp (-Q * (Ψ w).2) = χ ^ Q / a ^ Q := by
    have hpsi2 : (Ψ w).2 = Real.log (a / χ) := logHeight_cayleyTransformInv B w
    rw [hpsi2, show -Q * Real.log (a / χ) = Real.log (a / χ) * (-Q) by ring,
      ← Real.rpow_def_of_pos (div_pos ha hχ), Real.rpow_neg (div_pos ha hχ).le,
      ← Real.inv_rpow (div_pos ha hχ).le, inv_div, Real.div_rpow hχ.le ha.le]
  rw [hdet, show w₀ (Ψ w) = ENNReal.ofReal (Real.exp (-Q * (Ψ w).2)) from rfl, hw₀_val,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hχQ : 0 < χ ^ Q := Real.rpow_pos_of_pos hχ Q
  have haQ : 0 < a ^ Q := Real.rpow_pos_of_pos ha Q
  have haQ1 : a * a ^ Q = a ^ (Q + 1) := by
    rw [mul_comm, ← Real.rpow_add_one ha.ne' Q]
  calc (2 : ℝ) ^ d₀ / (χ ^ Q * a) * (χ ^ Q / a ^ Q)
      = (2 : ℝ) ^ d₀ / (a * a ^ Q) := by field_simp [hχQ.ne', ha.ne', haQ.ne']
    _ = (2 : ℝ) ^ d₀ / a ^ (Q + 1) := by rw [haQ1]
    _ = (2 : ℝ) ^ d₀ * a ^ (-(Q + 1)) := by
          rw [div_eq_mul_inv, Real.rpow_neg ha.le]

/-- **Pushforward Haar representation under `cayleyTransformInv`**: `haarMeasure volume volume` is
the pushforward under `cayleyTransformInv B` of Lebesgue measure restricted to the open unit ball
with radial density `2 ^ (dim V + dim Z + 1) * (1 - ‖w‖₂²) ^ (-(homogDim V Z + 1))`. -/
theorem haarMeasure_eq_map_cayleyTransformInv (B : V →L[ℝ] V →L[ℝ] Z)
    [DamekRicci.IsHTypeBracket B] :
    haarMeasure (volume : Measure V) (volume : Measure Z) =
      Measure.map (cayleyTransformInv B)
        (((volume : Measure ((V × Z) × ℝ)).restrict
            {w | ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < 1}).withDensity
          fun w ↦ ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ V + Module.finrank ℝ Z + 1) *
            (1 - (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2)) ^ (-(homogDim V Z + 1)))) := by
  let U : Set ((V × Z) × ℝ) := {w | ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < 1}
  let ψ : (V × Z) × ℝ → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ V + Module.finrank ℝ Z + 1) *
      (1 - (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2)) ^ (-(homogDim V Z + 1)))
  have hmeas_inv : Measurable (cayleyTransformInv B) := measurable_cayleyTransformInv B
  ext E hE
  rw [haarMeasure_eq_setLIntegral_cayleyTransform B hE, Measure.map_apply hmeas_inv hE,
    withDensity_apply ψ (hmeas_inv hE), Measure.restrict_restrict (hmeas_inv hE)]
  have hset : cayleyTransformInv B ⁻¹' E ∩ U = cayleyTransform B '' E := by
    ext w; constructor
    · rintro ⟨hwE, hwU⟩
      exact ⟨cayleyTransformInv B w, hwE, cayleyTransform_cayleyTransformInv B hwU⟩
    · rintro ⟨p, hpE, rfl⟩
      refine ⟨?_, cayleyTransform_mem_unitBall B p⟩
      change cayleyTransformInv B (cayleyTransform B p) ∈ E
      rwa [cayleyTransformInv_cayleyTransform]
  rw [hset]

end RadialHaarDensity

/-! ### 4. Half-Ball Symmetry and Sharp Exponential Asymptotics of Geodesic Balls -/

section BallVolumeAndAsymptotics

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]

/-- Left-invariance of geodesic ball volume: every open Riemannian ball `riemannianBall B p R` has
the same Damek–Ricci Haar measure as `riemannianBall B 1 R`. -/
theorem haarMeasure_riemannianBall (B : V →L[ℝ] V →L[ℝ] Z)
    (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) (R : ℝ) :
    haarMeasure (volume : Measure V) (volume : Measure Z) (riemannianBall B p R) =
      haarMeasure (volume : Measure V) (volume : Measure Z) (riemannianBall B 1 R) := by
  have hmp := measurePreserving_mul_left_haarMeasure (B := B) p
  have hmeas : MeasurableSet (riemannianBall B p R) :=
    measurableSet_of_isOpen (isOpen_riemannianBall B p R)
  have hpre : (fun q ↦ p * q) ⁻¹' riemannianBall B p R = riemannianBall B 1 R := by
    have hp1 : p * 1 = p := by apply DamekRicciHalfSpace.ext <;> simp
    ext q
    rw [mem_preimage, mem_riemannianBall_iff, mem_riemannianBall_iff]
    have hd : riemannianDist B (p * q) p = riemannianDist B q 1 := by
      nth_rw 2 [← hp1]; exact riemannianDist_mul_left B p q 1
    rw [hd]
  rw [← hmp.measure_preimage hmeas.nullMeasurableSet, hpre]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] in
private lemma image_cayleyTransform_riemannianBall_one (B : V →L[ℝ] V →L[ℝ] Z)
    [DamekRicci.IsHTypeBracket B] {R : ℝ} (hR : 0 < R) :
    cayleyTransform B '' riemannianBall B 1 R =
      {w : (V × Z) × ℝ | ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < Real.tanh (R / 2) ^ 2} := by
  ext w; constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_riemannianBall_iff, riemannianDist_comm] at hp
    exact (riemannianDist_one_lt_iff_cayleyTransform B p hR).mp hp
  · intro hw
    have hlt1 : ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < 1 :=
      lt_trans hw (Real.tanh_sq_lt_one (R / 2))
    refine ⟨cayleyTransformInv B w, ?_, cayleyTransform_cayleyTransformInv B hlt1⟩
    rw [mem_riemannianBall_iff, riemannianDist_comm,
      riemannianDist_one_lt_iff_cayleyTransform B _ hR,
      cayleyTransform_cayleyTransformInv B hlt1]
    exact hw

/-- **Half-ball symmetry on the downward geodesic region**: for every radius `R > 0`, the downward
geodesic sector `riemannianBall B 1 R ∩ downwardRegion B` has exact Haar measure `(1 / 2)` of the
full geodesic ball `riemannianBall B 1 R`. -/
theorem haarMeasure_riemannianBall_inter_downwardRegion (B : V →L[ℝ] V →L[ℝ] Z)
    [DamekRicci.IsHTypeBracket B] {R : ℝ} (hR : 0 < R) :
    haarMeasure (volume : Measure V) (volume : Measure Z)
        (riemannianBall B 1 R ∩ downwardRegion B) =
      (1 / 2 : ℝ≥0∞) *
        haarMeasure (volume : Measure V) (volume : Measure Z) (riemannianBall B 1 R) := by
  let ρ2 : ℝ := Real.tanh (R / 2) ^ 2
  let ψ : (V × Z) × ℝ → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ V + Module.finrank ℝ Z + 1) *
      (1 - (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2)) ^ (-(homogDim V Z + 1)))
  have hψ_meas : Measurable ψ := by
    have hX : Measurable (fun w : (V × Z) × ℝ ↦ w.1.1) := measurable_fst.comp measurable_fst
    have hZ : Measurable (fun w : (V × Z) × ℝ ↦ w.1.2) := measurable_snd.comp measurable_fst
    have ht : Measurable (fun w : (V × Z) × ℝ ↦ w.2) := measurable_snd
    have hr : Measurable (fun w : (V × Z) × ℝ ↦ 1 - (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2)) :=
      measurable_const.sub (((hX.norm.pow_const 2).add (hZ.norm.pow_const 2)).add (ht.pow_const 2))
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul (hr.pow_const _))
  have hB_meas : MeasurableSet (riemannianBall B 1 R) :=
    measurableSet_of_isOpen (isOpen_riemannianBall B 1 R)
  have hBD_meas : MeasurableSet (riemannianBall B 1 R ∩ downwardRegion B) :=
    measurableSet_of_isOpen ((isOpen_riemannianBall B 1 R).inter (isOpen_downwardRegion B))
  let S_all : Set ((V × Z) × ℝ) := {w | ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < ρ2}
  let S_neg : Set ((V × Z) × ℝ) := {w | ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < ρ2 ∧ w.2 < 0}
  let S_zero : Set ((V × Z) × ℝ) := {w | ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < ρ2 ∧ w.2 = 0}
  let S_pos : Set ((V × Z) × ℝ) := {w | ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < ρ2 ∧ 0 < w.2}
  have himg_BD : cayleyTransform B '' (riemannianBall B 1 R ∩ downwardRegion B) = S_neg := by
    ext w; constructor
    · rintro ⟨p, ⟨hpB, hpD⟩, rfl⟩
      rw [mem_riemannianBall_iff, riemannianDist_comm] at hpB
      exact ⟨(riemannianDist_one_lt_iff_cayleyTransform B p hR).mp hpB,
        (mem_downwardRegion_iff_cayleyTransform B).mp hpD⟩
    · rintro ⟨hw_norm, hw_neg⟩
      have hlt1 : ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < 1 :=
        lt_trans hw_norm (Real.tanh_sq_lt_one (R / 2))
      refine ⟨cayleyTransformInv B w, ⟨?_, ?_⟩, cayleyTransform_cayleyTransformInv B hlt1⟩
      · rw [mem_riemannianBall_iff, riemannianDist_comm,
          riemannianDist_one_lt_iff_cayleyTransform B _ hR,
          cayleyTransform_cayleyTransformInv B hlt1]
        exact hw_norm
      · rw [mem_downwardRegion_iff_cayleyTransform, cayleyTransform_cayleyTransformInv B hlt1]
        exact hw_neg
  have hcont_norm : Continuous (fun w : (V × Z) × ℝ ↦ ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2) :=
    ((((continuous_fst.comp continuous_fst).norm.pow 2).add
      ((continuous_snd.comp continuous_fst).norm.pow 2)).add (continuous_snd.pow 2))
  have hS_all_meas : MeasurableSet S_all := (isOpen_Iio.preimage hcont_norm).measurableSet
  have hS_neg_meas : MeasurableSet S_neg :=
    hS_all_meas.inter (isOpen_Iio.preimage continuous_snd).measurableSet
  have hS_pos_meas : MeasurableSet S_pos :=
    hS_all_meas.inter (isOpen_Ioi.preimage continuous_snd).measurableSet
  have hS_zero_meas : MeasurableSet S_zero :=
    hS_all_meas.inter (isClosed_singleton.preimage continuous_snd).measurableSet
  have hzero_vol : (volume : Measure ((V × Z) × ℝ)) S_zero = 0 := by
    have hsub : S_zero ⊆ (univ : Set (V × Z)) ×ˢ ({0} : Set ℝ) := fun w hw ↦ ⟨trivial, hw.2⟩
    refine measure_mono_null hsub ?_
    change ((volume : Measure (V × Z)).prod (volume : Measure ℝ)) (univ ×ˢ ({0} : Set ℝ)) = 0
    rw [Measure.prod_prod, measure_singleton, mul_zero]
  have hzero_int : ∫⁻ w in S_zero, ψ w ∂volume = 0 := by
    rw [Measure.restrict_eq_zero.mpr hzero_vol, lintegral_zero_measure]
  let ι : (V × Z) × ℝ → (V × Z) × ℝ := Prod.map id Neg.neg
  have hι_mp : MeasurePreserving ι volume volume :=
    (MeasurePreserving.id (volume : Measure (V × Z))).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hι_pre : ι ⁻¹' S_pos = S_neg := by
    ext ⟨vz, t⟩
    simp only [ι, S_pos, S_neg, mem_preimage, Set.mem_ofPred_eq, Prod.map_fst, Prod.map_snd,
      id_eq, neg_sq, Left.neg_pos_iff]
  have hι_ψ : ∀ w : (V × Z) × ℝ, ψ (ι w) = ψ w := fun ⟨vz, t⟩ ↦ by
    simp only [ψ, ι, Prod.map_fst, Prod.map_snd, id_eq, neg_sq]
  have hpos_eq_neg : (∫⁻ w in S_pos, ψ w ∂volume) = ∫⁻ w in S_neg, ψ w ∂volume := by
    conv_lhs => rw [← hι_mp.map_eq]
    rw [setLIntegral_map hS_pos_meas hψ_meas hι_mp.measurable, hι_pre]
    exact setLIntegral_congr_fun hS_neg_meas fun w _ ↦ hι_ψ w
  have hunion : S_all = (S_neg ∪ S_zero) ∪ S_pos := by
    ext w; simp only [S_all, S_neg, S_zero, S_pos, mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hw
      rcases lt_trichotomy w.2 0 with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨hw, hlt⟩)
      · exact Or.inl (Or.inr ⟨hw, heq⟩)
      · exact Or.inr ⟨hw, hgt⟩
    · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw
  have hdisj₁ : Disjoint S_neg S_zero :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.ne h2.2
  have hdisj₂ : Disjoint (S_neg ∪ S_zero) S_pos := by
    refine Set.disjoint_left.mpr ?_
    rintro w (h1 | h2) h3
    · linarith [h1.2, h3.2]
    · linarith [h2.2, h3.2]
  have hall_eq_two : (∫⁻ w in S_all, ψ w ∂volume) = 2 * ∫⁻ w in S_neg, ψ w ∂volume := by
    rw [hunion, lintegral_union hS_pos_meas hdisj₂, lintegral_union hS_zero_meas hdisj₁,
      hzero_int, add_zero, hpos_eq_neg, two_mul]
  rw [haarMeasure_eq_setLIntegral_cayleyTransform B hBD_meas,
    haarMeasure_eq_setLIntegral_cayleyTransform B hB_meas,
    himg_BD, image_cayleyTransform_riemannianBall_one B hR]
  change (∫⁻ w in S_neg, ψ w ∂volume) = (1 / 2 : ℝ≥0∞) * ∫⁻ w in S_all, ψ w ∂volume
  rw [hall_eq_two, ← mul_assoc, one_div,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), _root_.one_mul]

private lemma setLIntegral_biUnion_finset_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} (I : Finset ι) (A : ι → Set α) (f : α → ℝ≥0∞) :
    (∫⁻ x in ⋃ i ∈ I, A i, f x ∂μ) ≤ ∑ i ∈ I, ∫⁻ x in A i, f x ∂μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i₀ J hi₀ ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi₀]
    exact (lintegral_union_le f (A i₀) (⋃ i ∈ J, A i)).trans (add_le_add le_rfl ih)

private lemma cosh_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp x := by
  rw [Real.cosh_eq]
  have hle : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma half_exp_le_cosh (x : ℝ) : Real.exp x / 2 ≤ Real.cosh x := by
  rw [Real.cosh_eq]; linarith [Real.exp_pos (-x)]

private lemma sub_mul_pow_le_pow_sub_pow {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    (b - a) * a ^ n ≤ b ^ (n + 1) - a ^ (n + 1) := by
  have hb : 0 ≤ b := ha.trans hab
  have hpow : a ^ n ≤ b ^ n := pow_le_pow_left₀ ha hab n
  have hprod : 0 ≤ b * (b ^ n - a ^ n) := mul_nonneg hb (sub_nonneg.mpr hpow)
  have hid : b ^ (n + 1) - a ^ (n + 1) - (b - a) * a ^ n = b * (b ^ n - a ^ n) := by ring
  linarith

private lemma euclidean_radial_ball_lower {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {n₀ : ℕ} (hfin : Module.finrank ℝ E = n₀ + 1) {Q : ℝ} (hQ : 0 ≤ Q)
    {R : ℝ} (hR1 : 1 < R) :
    let d₀ : ℕ := n₀ + 1
    let ω : ℝ := ((volume : Measure E) (Metric.ball (0 : E) 1)).toReal
    let c : ℝ := (2 : ℝ) ^ d₀ * (4 * Real.exp (1 / 2)) ^ (-(Q + 1)) *
      (ω * Real.tanh (1 / 4) ^ n₀ * Real.sinh (1 / 4))
    ENNReal.ofReal (c * Real.exp (Q * R)) ≤
      ∫⁻ u in Metric.ball (0 : E) (Real.tanh (R / 2)),
        ENNReal.ofReal ((2 : ℝ) ^ d₀ * (1 - ‖u‖ ^ 2) ^ (-(Q + 1))) ∂volume := by
  intro d₀ ω c
  have hU₁_pos : 0 < (volume : Measure E) (Metric.ball (0 : E) 1) :=
    Metric.measure_ball_pos volume (0 : E) zero_lt_one
  have hU₁_top : (volume : Measure E) (Metric.ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hω_pos : 0 < ω := ENNReal.toReal_pos hU₁_pos.ne' hU₁_top
  have hvol_ball : ∀ {r : ℝ}, 0 ≤ r →
      (volume : Measure E) (Metric.ball (0 : E) r) = ENNReal.ofReal (r ^ d₀ * ω) := fun {r} hr ↦ by
    rw [Measure.addHaar_ball volume (0 : E) hr, hfin, ← ENNReal.ofReal_toReal hU₁_top,
      ← ENNReal.ofReal_mul (pow_nonneg hr d₀)]
  let φ : E → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((2 : ℝ) ^ d₀ * (1 - ‖u‖ ^ 2) ^ (-(Q + 1)))
  have htanh14 : 0 < Real.tanh (1 / 4 : ℝ) := by
    simpa using Real.tanh_strictMono (by positivity : (0 : ℝ) < 1 / 4)
  have hsinh14 : 0 < Real.sinh (1 / 4 : ℝ) :=
    Real.sinh_pos_iff.mpr (by positivity : (0 : ℝ) < 1 / 4)
  let x : ℝ := R / 2
  let y : ℝ := (R - 1 / 2) / 2
  let ρ : ℝ := Real.tanh x
  let ρ₀ : ℝ := Real.tanh y
  have hy_gt : (1 / 4 : ℝ) < y := by dsimp [y]; linarith
  have hy_lt_x : y < x := by dsimp [x, y]; linarith
  have hρ₀_gt : Real.tanh (1 / 4 : ℝ) < ρ₀ := Real.tanh_strictMono hy_gt
  have hρ₀_pos : 0 < ρ₀ := lt_trans htanh14 hρ₀_gt
  have hρ₀_lt_ρ : ρ₀ < ρ := Real.tanh_strictMono hy_lt_x
  have hρ_pos : 0 < ρ := lt_trans hρ₀_pos hρ₀_lt_ρ
  let A : Set E := Metric.ball (0 : E) ρ \ Metric.ball (0 : E) ρ₀
  have hA_meas : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have hφ_lower : ∀ u ∈ A,
      ENNReal.ofReal ((2 : ℝ) ^ d₀ * (4 * Real.exp (1 / 2)) ^ (-(Q + 1)) *
        Real.exp ((Q + 1) * R)) ≤ φ u := by
    intro u ⟨hu_in, hu_out⟩
    rw [mem_ball_zero_iff] at hu_in hu_out
    push Not at hu_out
    have hu_lt1 : ‖u‖ ^ 2 < 1 :=
      lt_trans ((sq_lt_sq₀ (norm_nonneg u) hρ_pos.le).mpr hu_in) (Real.tanh_sq_lt_one x)
    have h1mu_pos : 0 < 1 - ‖u‖ ^ 2 := sub_pos.mpr hu_lt1
    have h1mu_le : 1 - ‖u‖ ^ 2 ≤ 4 * Real.exp (1 / 2) * Real.exp (-R) := by
      have hsq : ρ₀ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ hρ₀_pos.le hu_out 2
      have h1mρ₀ : 1 - ρ₀ ^ 2 = 1 / Real.cosh y ^ 2 := Real.one_sub_tanh_sq y
      have hchy_sq : (Real.exp y / 2) ^ 2 ≤ Real.cosh y ^ 2 :=
        pow_le_pow_left₀ (by positivity) (half_exp_le_cosh y) 2
      have hexpy2 : (Real.exp y / 2) ^ 2 = Real.exp (R - 1 / 2) / 4 := by
        rw [div_pow, ← Real.exp_nat_mul]; dsimp [y]; ring_nf
      have hrec : 1 / Real.cosh y ^ 2 ≤ 4 / Real.exp (R - 1 / 2) := by
        rw [show (4 : ℝ) / Real.exp (R - 1 / 2) = 1 / (Real.exp (R - 1 / 2) / 4) by field_simp,
          ← hexpy2]
        exact one_div_le_one_div_of_le (by positivity) hchy_sq
      have hexp_split : 4 / Real.exp (R - 1 / 2) = 4 * Real.exp (1 / 2) * Real.exp (-R) := by
        rw [div_eq_mul_inv, ← Real.exp_neg, show -(R - 1 / 2) = 1 / 2 + -R by ring,
          Real.exp_add, mul_assoc]
      linarith
    have hrpow_le : (1 - ‖u‖ ^ 2) ^ (Q + 1) ≤
        (4 * Real.exp (1 / 2) * Real.exp (-R)) ^ (Q + 1) :=
      Real.rpow_le_rpow h1mu_pos.le h1mu_le (by positivity)
    have hrpow_neg : (4 * Real.exp (1 / 2) * Real.exp (-R)) ^ (-(Q + 1)) ≤
        (1 - ‖u‖ ^ 2) ^ (-(Q + 1)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg h1mu_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos h1mu_pos _) hrpow_le
    have hexp_rpow : (4 * Real.exp (1 / 2) * Real.exp (-R)) ^ (-(Q + 1)) =
        (4 * Real.exp (1 / 2)) ^ (-(Q + 1)) * Real.exp ((Q + 1) * R) := by
      rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul]
      congr 2; ring
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc ((2 : ℝ) ^ d₀), ← hexp_rpow]
    exact mul_le_mul_of_nonneg_left hrpow_neg (by positivity)
  have hvol_A : ENNReal.ofReal (ω * Real.tanh (1 / 4) ^ n₀ * Real.sinh (1 / 4) *
      Real.exp (-R)) ≤ (volume : Measure E) A := by
    have hdiff : (volume : Measure E) A = ENNReal.ofReal ((ρ ^ d₀ - ρ₀ ^ d₀) * ω) := by
      rw [measure_sdiff (Metric.ball_subset_ball hρ₀_lt_ρ.le) measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne, hvol_ball hρ_pos.le, hvol_ball hρ₀_pos.le,
        ← ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg hρ₀_pos.le d₀) hω_pos.le), sub_mul]
    rw [hdiff]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgap : Real.sinh (1 / 4) * Real.exp (-R) ≤ ρ - ρ₀ := by
      have hchx_pos : 0 < Real.cosh x := Real.cosh_pos x
      have hchy_pos : 0 < Real.cosh y := Real.cosh_pos y
      have hsub_tanh : ρ - ρ₀ = Real.sinh (1 / 4) / (Real.cosh x * Real.cosh y) := by
        dsimp [ρ, ρ₀]
        rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
          div_sub_div _ _ hchx_pos.ne' hchy_pos.ne', ← Real.sinh_sub,
          show x - y = 1 / 4 by dsimp [x, y]; ring]
      have hch_prod : Real.cosh x * Real.cosh y ≤ Real.exp R := by
        have hx_le := cosh_le_exp_of_nonneg (by dsimp [x]; linarith : 0 ≤ x)
        have hy_le := cosh_le_exp_of_nonneg (by linarith : 0 ≤ y)
        calc Real.cosh x * Real.cosh y
            ≤ Real.exp x * Real.exp y :=
              mul_le_mul hx_le hy_le hchy_pos.le (Real.exp_nonneg x)
          _ = Real.exp (x + y) := (Real.exp_add x y).symm
          _ ≤ Real.exp R := Real.exp_le_exp.mpr (by dsimp [x, y]; linarith)
      rw [hsub_tanh, div_eq_mul_inv, Real.exp_neg]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hchx_pos hchy_pos) hch_prod) hsinh14.le
    have hpow_n₀ : Real.tanh (1 / 4) ^ n₀ ≤ ρ₀ ^ n₀ :=
      pow_le_pow_left₀ htanh14.le hρ₀_gt.le n₀
    have hd₀_gap : (ρ - ρ₀) * ρ₀ ^ n₀ ≤ ρ ^ d₀ - ρ₀ ^ d₀ :=
      sub_mul_pow_le_pow_sub_pow hρ₀_pos.le hρ₀_lt_ρ.le n₀
    have hcomb : Real.tanh (1 / 4) ^ n₀ * (Real.sinh (1 / 4) * Real.exp (-R)) ≤
        ρ ^ d₀ - ρ₀ ^ d₀ := by
      calc Real.tanh (1 / 4) ^ n₀ * (Real.sinh (1 / 4) * Real.exp (-R))
          ≤ ρ₀ ^ n₀ * (ρ - ρ₀) :=
            mul_le_mul hpow_n₀ hgap (by positivity) (pow_nonneg hρ₀_pos.le n₀)
        _ = (ρ - ρ₀) * ρ₀ ^ n₀ := mul_comm _ _
        _ ≤ ρ ^ d₀ - ρ₀ ^ d₀ := hd₀_gap
    calc ω * Real.tanh (1 / 4) ^ n₀ * Real.sinh (1 / 4) * Real.exp (-R)
        = (Real.tanh (1 / 4) ^ n₀ * (Real.sinh (1 / 4) * Real.exp (-R))) * ω := by ring
      _ ≤ (ρ ^ d₀ - ρ₀ ^ d₀) * ω := mul_le_mul_of_nonneg_right hcomb hω_pos.le
  have hprod_clean : c * Real.exp (Q * R) =
      ((2 : ℝ) ^ d₀ * (4 * Real.exp (1 / 2)) ^ (-(Q + 1)) * Real.exp ((Q + 1) * R)) *
        (ω * Real.tanh (1 / 4) ^ n₀ * Real.sinh (1 / 4) * Real.exp (-R)) := by
    have hexp : Real.exp (Q * R) = Real.exp ((Q + 1) * R) * Real.exp (-R) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp [c]; rw [hexp]; ring
  rw [hprod_clean, ENNReal.ofReal_mul (by positivity)]
  calc ENNReal.ofReal ((2 : ℝ) ^ d₀ * (4 * Real.exp (1 / 2)) ^ (-(Q + 1)) *
          Real.exp ((Q + 1) * R)) *
        ENNReal.ofReal (ω * Real.tanh (1 / 4) ^ n₀ * Real.sinh (1 / 4) * Real.exp (-R))
      ≤ ENNReal.ofReal ((2 : ℝ) ^ d₀ * (4 * Real.exp (1 / 2)) ^ (-(Q + 1)) *
          Real.exp ((Q + 1) * R)) * (volume : Measure E) A := by gcongr
    _ = ∫⁻ _ in A, ENNReal.ofReal ((2 : ℝ) ^ d₀ * (4 * Real.exp (1 / 2)) ^ (-(Q + 1)) *
          Real.exp ((Q + 1) * R)) ∂volume := (setLIntegral_const A _).symm
    _ ≤ ∫⁻ u in A, φ u ∂volume := setLIntegral_mono' hA_meas hφ_lower
    _ ≤ ∫⁻ u in Metric.ball (0 : E) ρ, φ u ∂volume :=
        lintegral_mono' (Measure.restrict_mono Set.sdiff_subset le_rfl) le_rfl

private lemma euclidean_radial_ball_upper {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {d₀ : ℕ} (hfin : Module.finrank ℝ E = d₀) {Q : ℝ} (hQ_pos : 0 < Q)
    {R : ℝ} (hR1 : 1 < R) :
    let ω : ℝ := ((volume : Measure E) (Metric.ball (0 : E) 1)).toReal
    let C₀ : ℝ := (2 : ℝ) ^ d₀ * ω * (d₀ : ℝ) * Real.exp (2 * Q + 1) / (Real.exp Q - 1)
    (∫⁻ u in Metric.ball (0 : E) (Real.tanh (R / 2)),
        ENNReal.ofReal ((2 : ℝ) ^ d₀ * (1 - ‖u‖ ^ 2) ^ (-(Q + 1))) ∂volume) ≤
      ENNReal.ofReal (C₀ * Real.exp (Q * R)) := by
  intro ω C₀
  have hU₁_pos : 0 < (volume : Measure E) (Metric.ball (0 : E) 1) :=
    Metric.measure_ball_pos volume (0 : E) zero_lt_one
  have hU₁_top : (volume : Measure E) (Metric.ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hω_pos : 0 < ω := ENNReal.toReal_pos hU₁_pos.ne' hU₁_top
  have hvol_ball : ∀ {r : ℝ}, 0 ≤ r →
      (volume : Measure E) (Metric.ball (0 : E) r) = ENNReal.ofReal (r ^ d₀ * ω) := fun {r} hr ↦ by
    rw [Measure.addHaar_ball volume (0 : E) hr, hfin, ← ENNReal.ofReal_toReal hU₁_top,
      ← ENNReal.ofReal_mul (pow_nonneg hr d₀)]
  have hexpQ_gt : 1 < Real.exp Q := Real.one_lt_exp_iff.mpr hQ_pos
  have hR0 : 0 < R := by linarith
  let φ : E → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((2 : ℝ) ^ d₀ * (1 - ‖u‖ ^ 2) ^ (-(Q + 1)))
  let ρ : ℝ := Real.tanh (R / 2)
  let K : ℕ := ⌊R⌋₊ + 1
  have hR_lt_K : R < (K : ℝ) := by dsimp [K]; exact_mod_cast Nat.lt_floor_add_one R
  have hK_le : (K : ℝ) ≤ R + 1 := by
    dsimp [K]; push_cast; linarith [Nat.floor_le hR0.le]
  let shell : ℕ → Set E := fun k ↦
    {u : E | Real.exp (-((k : ℝ) + 1)) < 1 - ‖u‖ ^ 2 ∧ 1 - ‖u‖ ^ 2 ≤ Real.exp (-(k : ℝ))}
  have hcover : Metric.ball (0 : E) ρ ⊆ ⋃ k ∈ Finset.range K, shell k := by
    intro u hu
    rw [mem_ball_zero_iff] at hu
    have hρ_pos : 0 < ρ := by simpa [ρ] using Real.tanh_strictMono (half_pos hR0)
    have hu2_lt : ‖u‖ ^ 2 < ρ ^ 2 := (sq_lt_sq₀ (norm_nonneg u) hρ_pos.le).mpr hu
    have h1mρ : 1 - ρ ^ 2 = 1 / Real.cosh (R / 2) ^ 2 := Real.one_sub_tanh_sq (R / 2)
    have hch_sq : Real.cosh (R / 2) ^ 2 ≤ Real.exp R := by
      have hle := pow_le_pow_left₀ (Real.cosh_pos _).le
        (cosh_le_exp_of_nonneg (half_pos hR0).le) 2
      rwa [← Real.exp_nat_mul, show (2 : ℕ) * (R / 2) = R by push_cast; ring] at hle
    have hexpK_lt : Real.exp (-(K : ℝ)) < 1 - ‖u‖ ^ 2 := by
      have h1 : Real.exp (-R) ≤ 1 / Real.cosh (R / 2) ^ 2 := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (pow_pos (Real.cosh_pos _) 2) hch_sq
      have h2 : Real.exp (-(K : ℝ)) < Real.exp (-R) := Real.exp_lt_exp.mpr (by linarith)
      linarith
    have h1mu_pos : 0 < 1 - ‖u‖ ^ 2 := lt_trans (Real.exp_pos _) hexpK_lt
    have h1mu_le1 : 1 - ‖u‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖u‖]
    let s : ℝ := -Real.log (1 - ‖u‖ ^ 2)
    have hs_nonneg : 0 ≤ s := by
      dsimp [s]; linarith [Real.log_nonpos h1mu_pos.le h1mu_le1]
    have hs_lt_K : s < (K : ℝ) := by
      have hlog := Real.log_lt_log (Real.exp_pos _) hexpK_lt
      rw [Real.log_exp] at hlog
      dsimp [s]; linarith
    let k : ℕ := ⌊s⌋₊
    have hk_lt : k < K := (Nat.floor_lt hs_nonneg).mpr hs_lt_K
    refine Set.mem_biUnion (Finset.mem_range.mpr hk_lt) ⟨?_, ?_⟩
    · have hslt : s < (k : ℝ) + 1 := Nat.lt_floor_add_one s
      have hexps : Real.exp (-s) = 1 - ‖u‖ ^ 2 := by
        dsimp [s]; rw [neg_neg, Real.exp_log h1mu_pos]
      rw [← hexps]; exact Real.exp_lt_exp.mpr (by linarith)
    · have hsge : (k : ℝ) ≤ s := Nat.floor_le hs_nonneg
      have hexps : Real.exp (-s) = 1 - ‖u‖ ^ 2 := by
        dsimp [s]; rw [neg_neg, Real.exp_log h1mu_pos]
      rw [← hexps]; exact Real.exp_le_exp.mpr (by linarith)
  have hshell_bound : ∀ k : ℕ,
      (∫⁻ u in shell k, φ u ∂volume) ≤
        ENNReal.ofReal ((2 : ℝ) ^ d₀ * ω * (d₀ : ℝ) * Real.exp (Q + 1) *
          (Real.exp Q) ^ k) := by
    intro k
    have hshell_meas : MeasurableSet (shell k) := by
      have hcont : Continuous (fun u : E ↦ 1 - ‖u‖ ^ 2) :=
        continuous_const.sub (continuous_norm.pow 2)
      exact measurableSet_Ioc.preimage hcont.measurable
    have hφ_le : ∀ u ∈ shell k,
        φ u ≤ ENNReal.ofReal ((2 : ℝ) ^ d₀ * Real.exp ((Q + 1) * ((k : ℝ) + 1))) := by
      intro u hu
      have hexp_pos : 0 < Real.exp (-((k : ℝ) + 1)) := Real.exp_pos _
      have h1mu_pos : 0 < 1 - ‖u‖ ^ 2 := lt_trans hexp_pos hu.1
      have hrpow_ge : Real.exp (-((k : ℝ) + 1)) ^ (Q + 1) ≤ (1 - ‖u‖ ^ 2) ^ (Q + 1) :=
        Real.rpow_le_rpow hexp_pos.le hu.1.le (by positivity)
      have hrpow_neg : (1 - ‖u‖ ^ 2) ^ (-(Q + 1)) ≤
          Real.exp (-((k : ℝ) + 1)) ^ (-(Q + 1)) := by
        rw [Real.rpow_neg h1mu_pos.le, Real.rpow_neg hexp_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hexp_pos _) hrpow_ge
      have hexp_rpow : Real.exp (-((k : ℝ) + 1)) ^ (-(Q + 1)) =
          Real.exp ((Q + 1) * ((k : ℝ) + 1)) := by
        rw [← Real.exp_mul]; congr 1; ring
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← hexp_rpow]
      exact mul_le_mul_of_nonneg_left hrpow_neg (by positivity)
    let rk : ℝ := √(1 - Real.exp (-(k : ℝ)))
    have hexpk_le1 : Real.exp (-(k : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg k))
    have hrk_nonneg : 0 ≤ rk := Real.sqrt_nonneg _
    have hrk_lt1 : rk < 1 :=
      (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow]; linarith [Real.exp_pos (-(k : ℝ))])
    have hshell_sub : shell k ⊆ Metric.ball (0 : E) 1 \ Metric.ball (0 : E) rk := by
      intro u ⟨hu1, hu2⟩
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff]
        have hsq : ‖u‖ ^ 2 < 1 ^ 2 := by linarith [Real.exp_pos (-((k : ℝ) + 1))]
        exact (sq_lt_sq₀ (norm_nonneg u) zero_le_one).mp hsq
      · rw [mem_ball_zero_iff]; push Not
        have hrk2 : rk ^ 2 ≤ ‖u‖ ^ 2 := by
          rw [Real.sq_sqrt (sub_nonneg.mpr hexpk_le1)]; linarith
        exact (sq_le_sq₀ hrk_nonneg (norm_nonneg u)).mp hrk2
    have hvol_shell : (volume : Measure E) (shell k) ≤
        ENNReal.ofReal ((d₀ : ℝ) * Real.exp (-(k : ℝ)) * ω) := by
      have hdiff : (volume : Measure E) (Metric.ball (0 : E) 1 \ Metric.ball (0 : E) rk) =
          ENNReal.ofReal ((1 - rk ^ d₀) * ω) := by
        rw [measure_sdiff (Metric.ball_subset_ball hrk_lt1.le)
          measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
          hvol_ball zero_le_one, hvol_ball hrk_nonneg, one_pow,
          ← ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg hrk_nonneg d₀) hω_pos.le), sub_mul]
      refine (measure_mono hshell_sub).trans (hdiff.trans_le (ENNReal.ofReal_le_ofReal ?_))
      have hrk2_le_rk : rk ^ 2 ≤ rk := by nlinarith [hrk_nonneg, hrk_lt1]
      have hpow_le : (1 - Real.exp (-(k : ℝ))) ^ d₀ ≤ rk ^ d₀ := by
        rw [← Real.sq_sqrt (sub_nonneg.mpr hexpk_le1)]
        exact pow_le_pow_left₀ (sq_nonneg rk) hrk2_le_rk d₀
      have hbern : 1 + (d₀ : ℝ) * (-Real.exp (-(k : ℝ))) ≤
          (1 + (-Real.exp (-(k : ℝ)))) ^ d₀ :=
        one_add_mul_le_pow (by linarith [hexpk_le1]) d₀
      have h1mrk : 1 - rk ^ d₀ ≤ (d₀ : ℝ) * Real.exp (-(k : ℝ)) := by
        rw [← sub_eq_add_neg] at hbern; linarith
      exact mul_le_mul_of_nonneg_right h1mrk hω_pos.le
    calc (∫⁻ u in shell k, φ u ∂volume)
        ≤ ∫⁻ _ in shell k,
            ENNReal.ofReal ((2 : ℝ) ^ d₀ * Real.exp ((Q + 1) * ((k : ℝ) + 1))) ∂volume :=
          setLIntegral_mono' hshell_meas hφ_le
      _ = ENNReal.ofReal ((2 : ℝ) ^ d₀ * Real.exp ((Q + 1) * ((k : ℝ) + 1))) *
            (volume : Measure E) (shell k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ d₀ * Real.exp ((Q + 1) * ((k : ℝ) + 1))) *
            ENNReal.ofReal ((d₀ : ℝ) * Real.exp (-(k : ℝ)) * ω) := by gcongr
      _ = ENNReal.ofReal ((2 : ℝ) ^ d₀ * ω * (d₀ : ℝ) * Real.exp (Q + 1) *
            (Real.exp Q) ^ k) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hexp_k : Real.exp ((Q + 1) * ((k : ℝ) + 1)) * Real.exp (-(k : ℝ)) =
              Real.exp (Q + 1) * (Real.exp Q) ^ k := by
            rw [← Real.exp_add, ← Real.exp_nat_mul,
              show (Q + 1) * ((k : ℝ) + 1) + -(k : ℝ) = (Q + 1) + (k : ℝ) * Q by ring,
              Real.exp_add]
          calc (2 : ℝ) ^ d₀ * Real.exp ((Q + 1) * ((k : ℝ) + 1)) *
                  ((d₀ : ℝ) * Real.exp (-(k : ℝ)) * ω)
              = (2 : ℝ) ^ d₀ * ω * (d₀ : ℝ) *
                  (Real.exp ((Q + 1) * ((k : ℝ) + 1)) * Real.exp (-(k : ℝ))) := by ring
            _ = (2 : ℝ) ^ d₀ * ω * (d₀ : ℝ) * Real.exp (Q + 1) * (Real.exp Q) ^ k := by
                rw [hexp_k]; ring
  calc (∫⁻ u in Metric.ball (0 : E) ρ, φ u ∂volume)
      ≤ ∫⁻ u in ⋃ k ∈ Finset.range K, shell k, φ u ∂volume :=
        lintegral_mono' (Measure.restrict_mono hcover le_rfl) le_rfl
    _ ≤ ∑ k ∈ Finset.range K, ∫⁻ u in shell k, φ u ∂volume :=
        setLIntegral_biUnion_finset_le volume (Finset.range K) shell φ
    _ ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal ((2 : ℝ) ^ d₀ * ω * (d₀ : ℝ) *
          Real.exp (Q + 1) * (Real.exp Q) ^ k) :=
        Finset.sum_le_sum fun k _ ↦ hshell_bound k
    _ = ENNReal.ofReal (∑ k ∈ Finset.range K, (2 : ℝ) ^ d₀ * ω * (d₀ : ℝ) *
          Real.exp (Q + 1) * (Real.exp Q) ^ k) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
    _ ≤ ENNReal.ofReal (C₀ * Real.exp (Q * R)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum]
        have hgeom_eq : ∑ k ∈ Finset.range K, (Real.exp Q) ^ k =
            ((Real.exp Q) ^ K - 1) / (Real.exp Q - 1) :=
          geom_sum_eq hexpQ_gt.ne' K
        have hgeom_le : ∑ k ∈ Finset.range K, (Real.exp Q) ^ k ≤
            Real.exp (Q * (R + 1)) / (Real.exp Q - 1) := by
          rw [hgeom_eq]
          refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hexpQ_gt).le
          have h1 : (Real.exp Q) ^ K - 1 ≤ (Real.exp Q) ^ K := by linarith
          have h2 : (Real.exp Q) ^ K ≤ Real.exp (Q * (R + 1)) := by
            rw [← Real.exp_nat_mul]
            exact Real.exp_le_exp.mpr (by nlinarith [hQ_pos, hK_le])
          exact h1.trans h2
        have hexp_R1 : Real.exp (Q + 1) * Real.exp (Q * (R + 1)) =
            Real.exp (2 * Q + 1) * Real.exp (Q * R) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc (2 : ℝ) ^ d₀ * ω * (d₀ : ℝ) * Real.exp (Q + 1) *
                ∑ k ∈ Finset.range K, (Real.exp Q) ^ k
            ≤ (2 : ℝ) ^ d₀ * ω * (d₀ : ℝ) * Real.exp (Q + 1) *
                (Real.exp (Q * (R + 1)) / (Real.exp Q - 1)) :=
              mul_le_mul_of_nonneg_left hgeom_le (by positivity)
          _ = (2 : ℝ) ^ d₀ * ω * (d₀ : ℝ) *
                (Real.exp (Q + 1) * Real.exp (Q * (R + 1))) / (Real.exp Q - 1) := by ring
          _ = C₀ * Real.exp (Q * R) := by rw [hexp_R1]; dsimp [C₀]; ring

/-- **Sharp two-sided exponential volume asymptotics of Riemannian geodesic balls**: on any
finite-dimensional Damek–Ricci space with nontrivial H-type group `V × Z`, there exist constants
`0 < c ≤ C` depending only on `(V, Z, B)` such that
`c * exp(homogDim V Z * R) ≤ λ(riemannianBall B p R) ≤ C * exp(homogDim V Z * R)`
for every center `p` and every radius `R > 1`. -/
theorem exists_haarMeasure_riemannianBall_asymp [Nontrivial (V × Z)]
    (B : V →L[ℝ] V →L[ℝ] Z) [DamekRicci.IsHTypeBracket B] :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ (p : DamekRicciHalfSpace V Z (fun x y ↦ B x y)) {R : ℝ}, 1 < R →
        ENNReal.ofReal (c * Real.exp (homogDim V Z * R)) ≤
          haarMeasure (volume : Measure V) (volume : Measure Z) (riemannianBall B p R) ∧
        haarMeasure (volume : Measure V) (volume : Measure Z) (riemannianBall B p R) ≤
          ENNReal.ofReal (C * Real.exp (homogDim V Z * R)) := by
  let E₁ := WithLp 2 (V × Z)
  let E₂ := WithLp 2 (E₁ × ℝ)
  have _ : Nontrivial E₂ :=
    ⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (0, 1), fun h ↦
      zero_ne_one (congrArg (fun u : E₂ ↦ u.snd) h)⟩
  let fLp : E₂ → (V × Z) × ℝ := Prod.map (@WithLp.ofLp 2 (V × Z)) id ∘ (@WithLp.ofLp 2 (E₁ × ℝ))
  have hfLp_mp : MeasurePreserving fLp volume volume :=
    ((WithLp.volume_preserving_ofLp V Z).prod (MeasurePreserving.id (volume : Measure ℝ))).comp
      (WithLp.volume_preserving_ofLp E₁ ℝ)
  have hnorm_fLp : ∀ u : E₂, ‖(fLp u).1.1‖ ^ 2 + ‖(fLp u).1.2‖ ^ 2 + (fLp u).2 ^ 2 = ‖u‖ ^ 2 :=
    fun u ↦ by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
      rfl
  let n₀ : ℕ := Module.finrank ℝ V + Module.finrank ℝ Z
  let d₀ : ℕ := n₀ + 1
  have hfin_E₂ : Module.finrank ℝ E₂ = n₀ + 1 := by
    let l₁ : E₁ ≃ₗ[ℝ] V × Z := (WithLp.prodContinuousLinearEquiv 2 ℝ V Z).toLinearEquiv
    let l₂ : E₂ ≃ₗ[ℝ] E₁ × ℝ := (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ ℝ).toLinearEquiv
    rw [l₂.finrank_eq, Module.finrank_prod, l₁.finrank_eq, Module.finrank_prod,
      Module.finrank_self]
  let Q : ℝ := homogDim V Z
  have hQ_pos : 0 < Q := homogDim_pos V Z
  have hexpQ_gt : 1 < Real.exp Q := Real.one_lt_exp_iff.mpr hQ_pos
  have hU₁_pos : 0 < (volume : Measure E₂) (Metric.ball (0 : E₂) 1) :=
    Metric.measure_ball_pos volume (0 : E₂) zero_lt_one
  have hU₁_top : (volume : Measure E₂) (Metric.ball (0 : E₂) 1) ≠ ⊤ := measure_ball_lt_top.ne
  let ω : ℝ := ((volume : Measure E₂) (Metric.ball (0 : E₂) 1)).toReal
  have hω_pos : 0 < ω := ENNReal.toReal_pos hU₁_pos.ne' hU₁_top
  let φ : E₂ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((2 : ℝ) ^ d₀ * (1 - ‖u‖ ^ 2) ^ (-(Q + 1)))
  have hball_int : ∀ {R : ℝ}, 0 < R →
      haarMeasure (volume : Measure V) (volume : Measure Z) (riemannianBall B 1 R) =
        ∫⁻ u in Metric.ball (0 : E₂) (Real.tanh (R / 2)), φ u ∂volume := by
    intro R hR
    let ψ : (V × Z) × ℝ → ℝ≥0∞ := fun w ↦
      ENNReal.ofReal ((2 : ℝ) ^ d₀ *
        (1 - (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2)) ^ (-(Q + 1)))
    have hψ_meas : Measurable ψ := by
      have hX : Measurable (fun w : (V × Z) × ℝ ↦ w.1.1) := measurable_fst.comp measurable_fst
      have hZ : Measurable (fun w : (V × Z) × ℝ ↦ w.1.2) := measurable_snd.comp measurable_fst
      have ht : Measurable (fun w : (V × Z) × ℝ ↦ w.2) := measurable_snd
      have hr : Measurable (fun w : (V × Z) × ℝ ↦ 1 - (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2)) :=
        measurable_const.sub
          (((hX.norm.pow_const 2).add (hZ.norm.pow_const 2)).add (ht.pow_const 2))
      exact ENNReal.measurable_ofReal.comp (measurable_const.mul (hr.pow_const _))
    let S_ρ : Set ((V × Z) × ℝ) :=
      {w | ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2 < Real.tanh (R / 2) ^ 2}
    have hcont_norm : Continuous (fun w : (V × Z) × ℝ ↦ ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2) :=
      ((((continuous_fst.comp continuous_fst).norm.pow 2).add
        ((continuous_snd.comp continuous_fst).norm.pow 2)).add (continuous_snd.pow 2))
    have hS_meas : MeasurableSet S_ρ := (isOpen_Iio.preimage hcont_norm).measurableSet
    have hρ_pos : 0 < Real.tanh (R / 2) := by simpa using Real.tanh_strictMono (half_pos hR)
    have hpre_ball : fLp ⁻¹' S_ρ = Metric.ball (0 : E₂) (Real.tanh (R / 2)) := by
      ext u
      rw [mem_preimage, Set.mem_ofPred_eq, hnorm_fLp, mem_ball_zero_iff,
        sq_lt_sq₀ (norm_nonneg u) hρ_pos.le]
    rw [haarMeasure_eq_setLIntegral_cayleyTransform B
      (measurableSet_of_isOpen (isOpen_riemannianBall B 1 R)),
      image_cayleyTransform_riemannianBall_one B hR]
    change (∫⁻ w in S_ρ, ψ w ∂volume) = _
    conv_lhs => rw [← hfLp_mp.map_eq]
    rw [setLIntegral_map hS_meas hψ_meas hfLp_mp.measurable, hpre_ball]
    refine setLIntegral_congr_fun measurableSet_ball fun u _ ↦ ?_
    simp only [ψ, φ, hnorm_fLp]
  let c : ℝ :=
    (2 : ℝ) ^ d₀ * (4 * Real.exp (1 / 2)) ^ (-(Q + 1)) *
      (ω * Real.tanh (1 / 4) ^ n₀ * Real.sinh (1 / 4))
  let C₀ : ℝ :=
    (2 : ℝ) ^ d₀ * ω * (d₀ : ℝ) * Real.exp (2 * Q + 1) / (Real.exp Q - 1)
  have htanh14 : 0 < Real.tanh (1 / 4 : ℝ) := by
    simpa using Real.tanh_strictMono (by positivity : (0 : ℝ) < 1 / 4)
  have hsinh14 : 0 < Real.sinh (1 / 4 : ℝ) :=
    Real.sinh_pos_iff.mpr (by positivity : (0 : ℝ) < 1 / 4)
  have hc_pos : 0 < c := by
    dsimp [c]
    have h4e : 0 < 4 * Real.exp (1 / 2 : ℝ) := by positivity
    exact mul_pos (mul_pos (pow_pos two_pos d₀) (Real.rpow_pos_of_pos h4e _))
      (mul_pos (mul_pos hω_pos (pow_pos htanh14 n₀)) hsinh14)
  have : 0 < C₀ := by
    dsimp [C₀]
    have hd₀_pos : (0 : ℝ) < d₀ := by exact_mod_cast Nat.succ_pos n₀
    exact div_pos (mul_pos (mul_pos (mul_pos (pow_pos two_pos d₀) hω_pos) hd₀_pos)
      (Real.exp_pos _)) (sub_pos.mpr hexpQ_gt)
  have hc_le_C₀ : c ≤ C₀ := by
    have h2 : (1 : ℝ) < 2 := one_lt_two
    have hineq : ENNReal.ofReal (c * Real.exp (Q * 2)) ≤
        ENNReal.ofReal (C₀ * Real.exp (Q * 2)) :=
      (euclidean_radial_ball_lower (E := E₂) hfin_E₂ hQ_pos.le h2).trans
        (euclidean_radial_ball_upper (E := E₂) hfin_E₂ hQ_pos h2)
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hineq
    exact le_of_mul_le_mul_right hreal (Real.exp_pos (Q * 2))
  refine ⟨c, C₀, hc_pos, hc_le_C₀, fun p {R} hR1 ↦ ?_⟩
  rw [haarMeasure_riemannianBall B p R, hball_int (by linarith : 0 < R)]
  exact ⟨euclidean_radial_ball_lower (E := E₂) hfin_E₂ hQ_pos.le hR1,
    euclidean_radial_ball_upper (E := E₂) hfin_E₂ hQ_pos hR1⟩

end BallVolumeAndAsymptotics

end DamekRicciHalfSpace

end PaperLib.SymmetricSpace
