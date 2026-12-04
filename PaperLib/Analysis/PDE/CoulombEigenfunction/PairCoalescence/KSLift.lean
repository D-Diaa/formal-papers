/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.KustaanheimoStiefel
public import PaperLib.Analysis.PDE.CoulombEigenfunction.PairCoalescence.HardyCaccioppoli

import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lifted 4D Kustaanheimo–Stiefel Map, Coarea, $S^1$-Averaging, and Descent

This module provides the $\mathbb{R}^4 \times \mathbb{R}^d$ coordinate split, the lifted
Kustaanheimo–Stiefel map `ksLift (z, y) = (KS(z), y)`, the $S^1$ fiber rotation `ksLiftRot`,
the explicit KS Jacobian adjoint `ksAdjoint`, the Lebesgue/Bochner coarea identities
`lintegral_comp_ksLift` / `integral_comp_ksLift`, $S^1$-averaging `ksAvg` of smooth test
functions, and smooth descent `ksDescend` away from $\{z = 0\}$.

## Main declarations

* `split4dEquiv`, `proj4`, `projY4`, `pair4d`, `zBasis4`, `tangBasis4`: isometric
  $\mathbb{R}^4 \times \mathbb{R}^d$ coordinate split.
* `ksLift`, `ksLiftRot`, `ksAdjoint`, `gradient_comp_ksLift`: 4D KS lift, fiber symmetry,
  and explicit Jacobian adjoint.
* `lintegral_comp_ksLift`, `quasiMeasurePreserving_ksLift`, `integral_comp_ksLift`: coarea
  formulas relating $\mathbb{R}^{4+d}$ and $\mathbb{R}^{3+d}$ with weight
  $1 / \|\mathrm{proj}_3 x\|$.
* `ksAvg`, `ksDescend`: smooth $S^1$-averaging and chartwise smooth descent on $\mathbb{R}^{3+d}$.
-/

@[expose] public section

noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

/-! ### $\mathbb{R}^4 \times \mathbb{R}^d$ Lift, Coarea, and KS Jacobian Adjoint -/

section KSLift

/-- Linear isometric equivalence splitting `EuclideanSpace ℝ (Fin (4 + d))` into
`WithLp 2 (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d))`. -/
def split4dEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin (4 + d)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d)) where
  toFun p := WithLp.toLp 2
    (WithLp.toLp 2 fun i : Fin 4 ↦ p (Fin.castAdd d i),
      WithLp.toLp 2 fun m : Fin d ↦ p (Fin.natAdd 4 m))
  invFun q := WithLp.toLp 2 fun i : Fin (4 + d) ↦
    Fin.addCases (fun a : Fin 4 ↦ (WithLp.ofLp q).1 a) (fun b : Fin d ↦ (WithLp.ofLp q).2 b) i
  map_add' _ _ := WithLp.ofLp_injective _ (Prod.ext rfl rfl)
  map_smul' _ _ := WithLp.ofLp_injective _ (Prod.ext rfl rfl)
  left_inv p := by
    ext i
    induction i using Fin.addCases with
    | left a => simp
    | right b => simp
  right_inv q := by
    refine WithLp.ofLp_injective _ (Prod.ext ?_ ?_)
    · ext a; simp
    · ext b; simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
    rfl

/-- First four coordinates $z \in \mathbb{R}^4$ of $p \in \mathbb{R}^{4+d}$. -/
def proj4 {d : ℕ} (p : EuclideanSpace ℝ (Fin (4 + d))) : EuclideanSpace ℝ (Fin 4) :=
  (WithLp.ofLp (split4dEquiv d p)).1

/-- Last $d$ tangential coordinates $y \in \mathbb{R}^d$ of $p \in \mathbb{R}^{4+d}$. -/
def projY4 {d : ℕ} (p : EuclideanSpace ℝ (Fin (4 + d))) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.ofLp (split4dEquiv d p)).2

/-- Inverse pairing $(z, y) \mapsto p \in \mathbb{R}^{4+d}$. -/
def pair4d {d : ℕ} (z : EuclideanSpace ℝ (Fin 4)) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (4 + d)) :=
  (split4dEquiv d).symm (WithLp.toLp 2 (z, y))

/-- The $a$-th KS coordinate basis vector in $\mathbb{R}^{4+d}$. -/
def zBasis4 {d : ℕ} (a : Fin 4) : EuclideanSpace ℝ (Fin (4 + d)) :=
  EuclideanSpace.basisFun (Fin (4 + d)) ℝ (Fin.castAdd d a)

/-- The $m$-th tangential unit basis vector in $\mathbb{R}^{4+d}$. -/
def tangBasis4 {d : ℕ} (m : Fin d) : EuclideanSpace ℝ (Fin (4 + d)) :=
  EuclideanSpace.basisFun (Fin (4 + d)) ℝ (Fin.natAdd 4 m)

@[simp] lemma proj4_apply {d : ℕ} (p : EuclideanSpace ℝ (Fin (4 + d))) (a : Fin 4) :
    proj4 p a = p (Fin.castAdd d a) := rfl

@[simp] lemma projY4_apply {d : ℕ} (p : EuclideanSpace ℝ (Fin (4 + d))) (m : Fin d) :
    projY4 p m = p (Fin.natAdd 4 m) := rfl

@[simp] lemma proj4_pair4d {d : ℕ} (z : EuclideanSpace ℝ (Fin 4))
    (y : EuclideanSpace ℝ (Fin d)) : proj4 (pair4d z y) = z := by
  ext a
  simp [proj4, pair4d, split4dEquiv]

@[simp] lemma projY4_pair4d {d : ℕ} (z : EuclideanSpace ℝ (Fin 4))
    (y : EuclideanSpace ℝ (Fin d)) : projY4 (pair4d z y) = y := by
  ext m
  simp [projY4, pair4d, split4dEquiv]

@[simp] lemma pair4d_proj4_projY4 {d : ℕ} (p : EuclideanSpace ℝ (Fin (4 + d))) :
    pair4d (proj4 p) (projY4 p) = p :=
  (split4dEquiv d).symm_apply_apply p

@[simp] lemma proj4_zBasis4 {d : ℕ} (a : Fin 4) :
    proj4 (zBasis4 (d := d) a) = EuclideanSpace.basisFun (Fin 4) ℝ a := by
  ext b; simp [zBasis4, EuclideanSpace.basisFun_apply]

@[simp] lemma projY4_zBasis4 {d : ℕ} (a : Fin 4) :
    projY4 (zBasis4 (d := d) a) = 0 := by
  ext m
  have hne : Fin.natAdd 4 m ≠ Fin.castAdd d a := fun h ↦ by
    have hv := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    omega
  simp [zBasis4, EuclideanSpace.basisFun_apply, hne]

@[simp] lemma proj4_tangBasis4 {d : ℕ} (m : Fin d) :
    proj4 (tangBasis4 (d := d) m) = 0 := by
  ext a
  have hne : Fin.castAdd d a ≠ Fin.natAdd 4 m := fun h ↦ by
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  simp [tangBasis4, EuclideanSpace.basisFun_apply, hne]

@[simp] lemma projY4_tangBasis4 {d : ℕ} (m : Fin d) :
    projY4 (tangBasis4 (d := d) m) = EuclideanSpace.basisFun (Fin d) ℝ m := by
  ext k; simp [tangBasis4, EuclideanSpace.basisFun_apply]

lemma norm_sq_split4d {d : ℕ} (p : EuclideanSpace ℝ (Fin (4 + d))) :
    ‖p‖ ^ 2 = ‖proj4 p‖ ^ 2 + ‖projY4 p‖ ^ 2 := by
  rw [← (split4dEquiv d).norm_map p, WithLp.prod_norm_sq_eq_of_L2]; rfl

lemma norm_proj4_le {d : ℕ} (p : EuclideanSpace ℝ (Fin (4 + d))) :
    ‖proj4 p‖ ≤ ‖p‖ := by
  nlinarith [norm_sq_split4d p, sq_nonneg ‖projY4 p‖, norm_nonneg (proj4 p), norm_nonneg p]

lemma norm_projY4_le {d : ℕ} (p : EuclideanSpace ℝ (Fin (4 + d))) :
    ‖projY4 p‖ ≤ ‖p‖ := by
  nlinarith [norm_sq_split4d p, sq_nonneg ‖proj4 p‖, norm_nonneg (projY4 p), norm_nonneg p]

lemma pair4d_add_pair4d {d : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin 4))
    (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    pair4d z₁ y₁ + pair4d z₂ y₂ = pair4d (z₁ + z₂) (y₁ + y₂) := by
  simp only [pair4d, ← map_add]; rfl

lemma pair3d_add_pair3d {d : ℕ} (r₁ r₂ : EuclideanSpace ℝ (Fin 3))
    (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    pair3d r₁ y₁ + pair3d r₂ y₂ = pair3d (r₁ + r₂) (y₁ + y₂) := by
  rw [← pair3d_proj (pair3d r₁ y₁ + pair3d r₂ y₂)]
  have h1 : proj3 (pair3d r₁ y₁ + pair3d r₂ y₂) = r₁ + r₂ := by
    ext i
    rw [proj3_apply, PiLp.add_apply, PiLp.add_apply, ← proj3_apply, ← proj3_apply,
      proj3_pair3d, proj3_pair3d]
  have h2 : projY (pair3d r₁ y₁ + pair3d r₂ y₂) = y₁ + y₂ := by
    ext m
    rw [projY_apply, PiLp.add_apply, PiLp.add_apply, ← projY_apply, ← projY_apply,
      projY_pair3d, projY_pair3d]
  rw [h1, h2]

/-- Continuous linear map projecting onto the first 4 coordinates. -/
def proj4CLM (d : ℕ) : EuclideanSpace ℝ (Fin (4 + d)) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin d))).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin d))).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (split4dEquiv d).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] lemma proj4CLM_apply {d : ℕ} (p : EuclideanSpace ℝ (Fin (4 + d))) :
    proj4CLM d p = proj4 p := rfl

/-- Continuous linear map projecting onto the last `d` coordinates from `ℝ^(4+d)`. -/
def projY4CLM (d : ℕ) : EuclideanSpace ℝ (Fin (4 + d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin d))).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin d))).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (split4dEquiv d).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] lemma projY4CLM_apply {d : ℕ} (p : EuclideanSpace ℝ (Fin (4 + d))) :
    projY4CLM d p = projY4 p := rfl

/-- Continuous linear map pairing `(z, y) ∈ ℝ⁴ × ℝᵈ` into `ℝ^(4+d)`. -/
def pair4dCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin (4 + d)) :=
  (split4dEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] lemma pair4dCLM_apply {d : ℕ}
    (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d)) :
    pair4dCLM d q = pair4d q.1 q.2 := rfl

/-- Continuous linear map projecting onto the last `d` coordinates from `ℝ^(3+d)`. -/
def projYCLM (d : ℕ) : EuclideanSpace ℝ (Fin (3 + d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin d))).comp
    (split3dProdCLE d).toContinuousLinearMap

@[simp] lemma projYCLM_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin (3 + d))) :
    projYCLM d x = projY x := by simp [projYCLM]

/-- Continuous linear map pairing `(r, y) ∈ ℝ³ × ℝᵈ` into `ℝ^(3+d)`. -/
def pair3dCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin (3 + d)) :=
  (split3dProdCLE d).symm.toContinuousLinearMap

@[simp] lemma pair3dCLM_apply {d : ℕ}
    (q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin d)) :
    pair3dCLM d q = pair3d q.1 q.2 := by simp [pair3dCLM]

/-- The lifted Kustaanheimo–Stiefel map `ℝ⁴⁺ᵈ → ℝ³⁺ᵈ`,
given by `(z, y) ↦ (KS(z), y)`. -/
def ksLift {d : ℕ} (p : EuclideanSpace ℝ (Fin (4 + d))) :
    EuclideanSpace ℝ (Fin (3 + d)) :=
  pair3d (ksMap (proj4 p)) (projY4 p)

@[simp] lemma proj3_ksLift {d : ℕ} (p : EuclideanSpace ℝ (Fin (4 + d))) :
    proj3 (ksLift p) = ksMap (proj4 p) := proj3_pair3d _ _

@[simp] lemma projY_ksLift {d : ℕ} (p : EuclideanSpace ℝ (Fin (4 + d))) :
    projY (ksLift p) = projY4 p := projY_pair3d _ _

@[simp] lemma ksLift_pair4d {d : ℕ} (z : EuclideanSpace ℝ (Fin 4))
    (y : EuclideanSpace ℝ (Fin d)) : ksLift (pair4d z y) = pair3d (ksMap z) y := by
  simp [ksLift]

lemma analyticOnNhd_ksLift (d : ℕ) :
    AnalyticOnNhd ℝ (ksLift (d := d)) Set.univ := fun p _ ↦ by
  have h1 : AnalyticAt ℝ (fun q ↦ ksMap (proj4CLM d q)) p :=
    (analyticOnNhd_ksMap (proj4 p) (mem_univ _)).comp ((proj4CLM d).analyticAt p)
  have h2 : AnalyticAt ℝ (projY4CLM d) p := (projY4CLM d).analyticAt p
  exact (((pair3dCLM d).analyticAt (ksMap (proj4 p), projY4 p)).comp_of_eq
    (h1.prod h2) (by simp)).congr (Eventually.of_forall fun q ↦ by simp [ksLift])

lemma contDiff_ksLift (d : ℕ) : ContDiff ℝ ∞ (ksLift (d := d)) :=
  contDiff_iff_contDiffAt.mpr fun p ↦ (analyticOnNhd_ksLift d p (mem_univ p)).contDiffAt

/-- The lifted $S^1$ fiber rotation on `ℝ⁴⁺ᵈ`: `(z, y) ↦ (ksRot θ z, y)`. -/
def ksLiftRot {d : ℕ} (θ : ℝ) :
    EuclideanSpace ℝ (Fin (4 + d)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (4 + d)) :=
  let rotProd :
      WithLp 2 (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun q ↦ WithLp.toLp 2 (ksRot θ (WithLp.ofLp q).1, (WithLp.ofLp q).2)
      invFun := fun q ↦ WithLp.toLp 2 ((ksRot θ).symm (WithLp.ofLp q).1, (WithLp.ofLp q).2)
      map_add' _ _ := WithLp.ofLp_injective _ (Prod.ext (map_add _ _ _) rfl)
      map_smul' _ _ := WithLp.ofLp_injective _ (Prod.ext (map_smul _ _ _) rfl)
      left_inv q := WithLp.ofLp_injective _ (Prod.ext ((ksRot θ).left_inv _) rfl)
      right_inv q := WithLp.ofLp_injective _ (Prod.ext ((ksRot θ).right_inv _) rfl)
      norm_map' q := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2]
        change ‖ksRot θ (WithLp.ofLp q).1‖ ^ 2 + ‖(WithLp.ofLp q).2‖ ^ 2 =
          ‖(WithLp.ofLp q).1‖ ^ 2 + ‖(WithLp.ofLp q).2‖ ^ 2
        rw [norm_ksRot] }
  (split4dEquiv d).trans (rotProd.trans (split4dEquiv d).symm)

@[simp] lemma proj4_ksLiftRot {d : ℕ} (θ : ℝ) (p : EuclideanSpace ℝ (Fin (4 + d))) :
    proj4 (ksLiftRot θ p) = ksRot θ (proj4 p) := by
  change (WithLp.ofLp (split4dEquiv d (ksLiftRot θ p))).1 = _
  simp [ksLiftRot, proj4]

@[simp] lemma projY4_ksLiftRot {d : ℕ} (θ : ℝ) (p : EuclideanSpace ℝ (Fin (4 + d))) :
    projY4 (ksLiftRot θ p) = projY4 p := by
  change (WithLp.ofLp (split4dEquiv d (ksLiftRot θ p))).2 = _
  simp [ksLiftRot, projY4]

@[simp] lemma ksLiftRot_pair4d {d : ℕ} (θ : ℝ) (z : EuclideanSpace ℝ (Fin 4))
    (y : EuclideanSpace ℝ (Fin d)) :
    ksLiftRot θ (pair4d z y) = pair4d (ksRot θ z) y := by
  rw [← pair4d_proj4_projY4 (ksLiftRot θ (pair4d z y)), proj4_ksLiftRot, projY4_ksLiftRot,
    proj4_pair4d, projY4_pair4d]

@[simp] lemma ksLift_ksLiftRot {d : ℕ} (θ : ℝ) (p : EuclideanSpace ℝ (Fin (4 + d))) :
    ksLift (ksLiftRot θ p) = ksLift p := by
  simp [ksLift]

@[simp] lemma ksLiftRot_zero {d : ℕ} (p : EuclideanSpace ℝ (Fin (4 + d))) :
    ksLiftRot 0 p = p := by
  rw [← pair4d_proj4_projY4 (ksLiftRot 0 p), proj4_ksLiftRot, projY4_ksLiftRot, ksRot_zero,
    pair4d_proj4_projY4]

lemma ksLiftRot_add {d : ℕ} (θ₁ θ₂ : ℝ) (p : EuclideanSpace ℝ (Fin (4 + d))) :
    ksLiftRot (θ₁ + θ₂) p = ksLiftRot θ₁ (ksLiftRot θ₂ p) := by
  rw [← pair4d_proj4_projY4 (ksLiftRot (θ₁ + θ₂) p), proj4_ksLiftRot, projY4_ksLiftRot,
    ksRot_add, ← proj4_ksLiftRot θ₂ p, ← projY4_ksLiftRot θ₂ p, ← ksLiftRot_pair4d,
    pair4d_proj4_projY4]

@[simp] lemma ksLiftRot_symm_eq {d : ℕ} (θ : ℝ) :
    (ksLiftRot (d := d) θ).symm = ksLiftRot (-θ) :=
  LinearIsometryEquiv.ext fun p ↦ by
    rw [LinearIsometryEquiv.symm_apply_eq, ← ksLiftRot_add, add_neg_cancel, ksLiftRot_zero]

lemma ksLiftRot_periodic {d : ℕ} (θ : ℝ) (p : EuclideanSpace ℝ (Fin (4 + d))) :
    ksLiftRot (θ + 2 * Real.pi) p = ksLiftRot θ p := by
  rw [← pair4d_proj4_projY4 (ksLiftRot (θ + 2 * Real.pi) p), proj4_ksLiftRot, projY4_ksLiftRot]
  have h4 : ksRot (θ + 2 * Real.pi) (proj4 p) = ksRot θ (proj4 p) := by
    ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  rw [h4, ← proj4_ksLiftRot θ p, ← projY4_ksLiftRot θ p, pair4d_proj4_projY4]

@[simp] lemma ksLiftRot_tangBasis4 {d : ℕ} (θ : ℝ) (m : Fin d) :
    ksLiftRot θ (tangBasis4 (d := d) m) = tangBasis4 m := by
  rw [← pair4d_proj4_projY4 (ksLiftRot θ (tangBasis4 m)), proj4_ksLiftRot, projY4_ksLiftRot,
    proj4_tangBasis4, map_zero, ← proj4_tangBasis4 m, pair4d_proj4_projY4]

lemma contDiff_ksLiftRot_prod {d : ℕ} :
    ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin (4 + d)) × ℝ ↦ ksLiftRot q.2 q.1) := by
  have hc : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin (4 + d)) × ℝ ↦
      WithLp.toLp 2 (ksRot q.2 (proj4 q.1), projY4 q.1)) := by
    have h4 : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin (4 + d)) × ℝ ↦ ksRot q.2 (proj4 q.1)) := by
      have h_pi : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin (4 + d)) × ℝ ↦
          fun i : Fin 4 ↦ ksRot q.2 (proj4 q.1) i) := by
        rw [contDiff_pi]; intro i
        have hp : ∀ a : Fin 4,
            ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin (4 + d)) × ℝ ↦ proj4 q.1 a) :=
          fun a ↦ (((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff (n := ∞)).comp
            ((proj4CLM d).contDiff (n := ∞))).comp contDiff_fst
        have hcos : ContDiff ℝ ∞
            (fun q : EuclideanSpace ℝ (Fin (4 + d)) × ℝ ↦ Real.cos q.2) :=
          Real.contDiff_cos.comp contDiff_snd
        have hsin : ContDiff ℝ ∞
            (fun q : EuclideanSpace ℝ (Fin (4 + d)) × ℝ ↦ Real.sin q.2) :=
          Real.contDiff_sin.comp contDiff_snd
        fin_cases i
        · convert (hcos.mul (hp 0)).sub (hsin.mul (hp 1)) using 1
          funext q; change (ksRot q.2 (proj4 q.1)) 0 = _; rw [ksRot_apply_zero]
        · convert (hsin.mul (hp 0)).add (hcos.mul (hp 1)) using 1
          funext q; change (ksRot q.2 (proj4 q.1)) 1 = _; rw [ksRot_apply_one]
        · convert (hcos.mul (hp 2)).sub (hsin.mul (hp 3)) using 1
          funext q; change (ksRot q.2 (proj4 q.1)) 2 = _; rw [ksRot_apply_two]
        · convert (hsin.mul (hp 2)).add (hcos.mul (hp 3)) using 1
          funext q; change (ksRot q.2 (proj4 q.1)) 3 = _; rw [ksRot_apply_three]
      exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff (n := ∞)).comp h_pi
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin d))).symm.contDiff (n := ∞)).comp
      (h4.prodMk (((projY4CLM d).contDiff (n := ∞)).comp contDiff_fst))
  have heq : (fun q : EuclideanSpace ℝ (Fin (4 + d)) × ℝ ↦
      (split4dEquiv d).symm (WithLp.toLp 2 (ksRot q.2 (proj4 q.1), projY4 q.1))) =
      fun q ↦ ksLiftRot q.2 q.1 := funext fun q ↦ by
    rw [← pair4d_proj4_projY4 (ksLiftRot q.2 q.1), proj4_ksLiftRot, projY4_ksLiftRot]; rfl
  rw [← heq]
  exact ((split4dEquiv d).symm.contDiff (n := ∞)).comp hc

private lemma continuous_ksRot_prod :
    Continuous (fun q : EuclideanSpace ℝ (Fin 4) × ℝ ↦ ksRot q.2 q.1) := by
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  have hp : ∀ a : Fin 4, Continuous (fun q : EuclideanSpace ℝ (Fin 4) × ℝ ↦ q.1 a) :=
    fun a ↦ (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp continuous_fst
  have hcos : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × ℝ ↦ Real.cos q.2) :=
    Real.continuous_cos.comp continuous_snd
  have hsin : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × ℝ ↦ Real.sin q.2) :=
    Real.continuous_sin.comp continuous_snd
  fin_cases i
  · convert (hcos.mul (hp 0)).sub (hsin.mul (hp 1)) using 1
    funext q; change (ksRot q.2 q.1) 0 = _; rw [ksRot_apply_zero]; rfl
  · convert (hsin.mul (hp 0)).add (hcos.mul (hp 1)) using 1
    funext q; change (ksRot q.2 q.1) 1 = _; rw [ksRot_apply_one]; rfl
  · convert (hcos.mul (hp 2)).sub (hsin.mul (hp 3)) using 1
    funext q; change (ksRot q.2 q.1) 2 = _; rw [ksRot_apply_two]; rfl
  · convert (hsin.mul (hp 2)).add (hcos.mul (hp 3)) using 1
    funext q; change (ksRot q.2 q.1) 3 = _; rw [ksRot_apply_three]; rfl

/-- Explicit gradient rows of the 4D KS map `ksMap`. -/
def ksGradRow (a : Fin 3) (z : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  match a with
  | 0 => (2 : ℝ) • WithLp.toLp 2 ![z 2, z 3, z 0, z 1]
  | 1 => (2 : ℝ) • WithLp.toLp 2 ![-z 3, z 2, z 1, -z 0]
  | 2 => (2 : ℝ) • WithLp.toLp 2 ![z 0, z 1, -z 2, -z 3]

lemma continuous_ksGradRow (a : Fin 3) : Continuous (ksGradRow a) := by
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases a <;> fin_cases i <;> fun_prop

private lemma norm_sq_euc4' (z : EuclideanSpace ℝ (Fin 4)) :
    ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp only [Real.norm_eq_abs, sq_abs]

lemma inner_ksGradRow_self_eq (a b : Fin 3) (z : EuclideanSpace ℝ (Fin 4)) :
    ⟪ksGradRow a z, ksGradRow b z⟫_ℝ = if a = b then 4 * ‖z‖ ^ 2 else 0 := by
  rw [norm_sq_euc4', EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;> simp [ksGradRow] <;> ring

lemma ksFDeriv_apply_eq_inner (z h : EuclideanSpace ℝ (Fin 4)) (a : Fin 3) :
    ksFDeriv z h a = ⟪ksGradRow a z, h⟫_ℝ := by
  let p : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    fun i ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) i
  have hp : ∀ i : Fin 4, HasFDerivAt (fun x ↦ x i) (p i) z := fun i ↦ (p i).hasFDerivAt
  have hks_comp : HasFDerivAt (fun x ↦ ksMap x a)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) a).comp (ksFDeriv z)) z :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) a).hasFDerivAt.comp z (hasFDerivAt_ksMap z)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  fin_cases a
  · have hd0 : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin 4) ↦ 2 * (x 0 * x 2 + x 1 * x 3))
        ((2 : ℝ) • ((z 0 • p 2 + z 2 • p 0) + (z 1 • p 3 + z 3 • p 1))) z :=
      ((((hp 0).mul (hp 2)).add ((hp 1).mul (hp 3))).const_mul (2 : ℝ)).congr_fderiv
        (by ext v; simp [p])
    have hd : HasFDerivAt (fun x ↦ ksMap x 0)
        ((2 : ℝ) • ((z 0 • p 2 + z 2 • p 0) + (z 1 • p 3 + z 3 • p 1))) z :=
      hd0.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [ksMap_apply_zero])
    have heq := congrArg
      (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ ↦ L h) (hks_comp.unique hd)
    simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, smul_apply, add_apply,
      smul_eq_mul, p] at heq
    dsimp only at heq ⊢
    rw [heq]; simp [ksGradRow]; ring
  · have hd1 : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin 4) ↦ 2 * (x 1 * x 2 - x 0 * x 3))
        ((2 : ℝ) • ((z 1 • p 2 + z 2 • p 1) - (z 0 • p 3 + z 3 • p 0))) z :=
      ((((hp 1).mul (hp 2)).sub ((hp 0).mul (hp 3))).const_mul (2 : ℝ)).congr_fderiv
        (by ext v; simp [p])
    have hd : HasFDerivAt (fun x ↦ ksMap x 1)
        ((2 : ℝ) • ((z 1 • p 2 + z 2 • p 1) - (z 0 • p 3 + z 3 • p 0))) z :=
      hd1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [ksMap_apply_one])
    have heq := congrArg
      (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ ↦ L h) (hks_comp.unique hd)
    simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, smul_apply, sub_apply,
      add_apply, smul_eq_mul, p] at heq
    dsimp only at heq ⊢
    rw [heq]; simp [ksGradRow]; ring
  · have hd2 : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2)
        (((2 * z 0) • p 0 + (2 * z 1) • p 1) - (2 * z 2) • p 2 - (2 * z 3) • p 3) z :=
      (((((hp 0).pow 2).add ((hp 1).pow 2)).sub ((hp 2).pow 2)).sub
        ((hp 3).pow 2)).congr_fderiv (by ext v; simp [p])
    have hd : HasFDerivAt (fun x ↦ ksMap x 2)
        (((2 * z 0) • p 0 + (2 * z 1) • p 1) - (2 * z 2) • p 2 - (2 * z 3) • p 3) z :=
      hd2.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [ksMap_apply_two])
    have heq := congrArg
      (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ ↦ L h) (hks_comp.unique hd)
    simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, sub_apply, add_apply,
      smul_apply, smul_eq_mul, p] at heq
    dsimp only at heq ⊢
    rw [heq]; simp [ksGradRow]; ring

/-- Explicit adjoint of `ksFDeriv z`: `(ksFDeriv z)† u = ∑ a, u a • ksGradRow a z`. -/
def ksAdjoint (z : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) :=
  ∑ a : Fin 3, u a • ksGradRow a z

lemma ksAdjoint_def (z : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 3)) :
    ksAdjoint z u = ∑ a : Fin 3, u a • ksGradRow a z := rfl

lemma ksAdjoint_sub (z : EuclideanSpace ℝ (Fin 4)) (u v : EuclideanSpace ℝ (Fin 3)) :
    ksAdjoint z (u - v) = ksAdjoint z u - ksAdjoint z v := by
  simp only [ksAdjoint, PiLp.sub_apply, sub_smul, Finset.sum_sub_distrib]

lemma inner_ksAdjoint_left (z : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 3))
    (h : EuclideanSpace ℝ (Fin 4)) :
    ⟪ksAdjoint z u, h⟫_ℝ = ⟪u, ksFDeriv z h⟫_ℝ := by
  rw [ksAdjoint, sum_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [inner_smul_left, ksFDeriv_apply_eq_inner]; simp [mul_comm]

lemma inner_ksAdjoint_ksAdjoint (z : EuclideanSpace ℝ (Fin 4))
    (u w : EuclideanSpace ℝ (Fin 3)) :
    ⟪ksAdjoint z u, ksAdjoint z w⟫_ℝ = (4 * ‖z‖ ^ 2) * ⟪u, w⟫_ℝ := by
  simp only [ksAdjoint, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    inner_ksGradRow_self_eq, RCLike.conj_to_real]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by simp; ring

lemma norm_ksAdjoint (z : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 3)) :
    ‖ksAdjoint z u‖ = 2 * ‖z‖ * ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← real_inner_self_eq_norm_sq,
    inner_ksAdjoint_ksAdjoint, real_inner_self_eq_norm_sq]
  ring

lemma ksRot_ksAdjoint (θ : ℝ) (z : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 3)) :
    ksRot θ (ksAdjoint z u) = ksAdjoint (ksRot θ z) u := by
  apply ext_inner_right ℝ; intro h
  have h1 : ksFDeriv (ksRot θ z) h = ksFDeriv z ((ksRot θ).symm h) := by
    have hcomp : ksMap ∘ ksRot θ = ksMap := funext (ksMap_ksRot θ)
    have hfd1 :=
      (hasFDerivAt_ksMap (ksRot θ z)).comp z (ksRot θ).toContinuousLinearEquiv.hasFDerivAt
    have hfd2 := hasFDerivAt_ksMap z
    have heq := hfd1.unique (by simpa [hcomp] using hfd2)
    have h_app := congrArg
      (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦
        L ((ksRot θ).symm h)) heq
    simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.apply_symm_apply] at h_app
    exact h_app
  conv_lhs => rhs; rw [← (ksRot θ).apply_symm_apply h]
  rw [(ksRot θ).inner_map_map _ ((ksRot θ).symm h), inner_ksAdjoint_left,
    inner_ksAdjoint_left, h1]

private lemma inner_pair3d_right {d : ℕ} (x : EuclideanSpace ℝ (Fin (3 + d)))
    (r : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, pair3d r y⟫_ℝ = ⟪proj3 x, r⟫_ℝ + ⟪projY x, y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_add,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hr : (pair3d r y).ofLp (Fin.castAdd d i) = r.ofLp i := by
      rw [← proj3_apply, proj3_pair3d]
    have hx : x.ofLp (Fin.castAdd d i) = (proj3 x).ofLp i := (proj3_apply x i).symm
    change (pair3d r y).ofLp (Fin.castAdd d i) * star (x.ofLp (Fin.castAdd d i)) =
      r.ofLp i * star ((proj3 x).ofLp i)
    rw [hr, hx]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hy : (pair3d r y).ofLp (Fin.natAdd 3 m) = y.ofLp m := by
      rw [← projY_apply, projY_pair3d]
    have hx : x.ofLp (Fin.natAdd 3 m) = (projY x).ofLp m := (projY_apply x m).symm
    change (pair3d r y).ofLp (Fin.natAdd 3 m) * star (x.ofLp (Fin.natAdd 3 m)) =
      y.ofLp m * star ((projY x).ofLp m)
    rw [hy, hx]

lemma inner_eq_proj3_add_projY {d : ℕ} (x y : EuclideanSpace ℝ (Fin (3 + d))) :
    ⟪x, y⟫_ℝ = ⟪proj3 x, proj3 y⟫_ℝ + ⟪projY x, projY y⟫_ℝ := by
  conv_lhs => rw [← pair3d_proj y]
  exact inner_pair3d_right x (proj3 y) (projY y)

lemma inner_pair4d_left {d : ℕ} (z : EuclideanSpace ℝ (Fin 4))
    (y : EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin (4 + d))) :
    ⟪pair4d z y, h⟫_ℝ = ⟪z, proj4 h⟫_ℝ + ⟪y, projY4 h⟫_ℝ := by
  rw [← (split4dEquiv d).inner_map_map]
  have h1 : split4dEquiv d (pair4d z y) = WithLp.toLp 2 (z, y) :=
    (split4dEquiv d).apply_symm_apply _
  have h2 : split4dEquiv d h = WithLp.toLp 2 (proj4 h, projY4 h) := rfl
  rw [h1, h2, WithLp.prod_inner_apply]

lemma inner_pair4d_right {d : ℕ} (h : EuclideanSpace ℝ (Fin (4 + d)))
    (z : EuclideanSpace ℝ (Fin 4)) (y : EuclideanSpace ℝ (Fin d)) :
    ⟪h, pair4d z y⟫_ℝ = ⟪proj4 h, z⟫_ℝ + ⟪projY4 h, y⟫_ℝ := by
  rw [real_inner_comm, inner_pair4d_left, real_inner_comm (proj4 h), real_inner_comm (projY4 h)]

private def split3dIsoLocal (d : ℕ) :
    EuclideanSpace ℝ (Fin (3 + d)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin d)) where
  toFun x := WithLp.toLp 2 (proj3 x, projY x)
  invFun q := pair3d (WithLp.ofLp q).1 (WithLp.ofLp q).2
  map_add' x₁ x₂ := by
    refine WithLp.ofLp_injective _ (Prod.ext ?_ ?_) <;> ext i <;> simp
  map_smul' c x := by
    refine WithLp.ofLp_injective _ (Prod.ext ?_ ?_) <;> ext i <;> simp
  left_inv x := pair3d_proj x
  right_inv q := WithLp.ofLp_injective _ (Prod.ext (proj3_pair3d _ _) (projY_pair3d _ _))
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    exact (norm_sq_eq_proj3_add_projY x).symm

lemma fderiv_ksLift_apply {d : ℕ} (p h : EuclideanSpace ℝ (Fin (4 + d))) :
    fderiv ℝ ksLift p h = pair3d (ksFDeriv (proj4 p) (proj4 h)) (projY4 h) := by
  have hfd1 : HasFDerivAt (fun q ↦ ksMap (proj4CLM d q))
      ((ksFDeriv (proj4 p)).comp (proj4CLM d)) p :=
    (hasFDerivAt_ksMap (proj4 p)).comp p (proj4CLM d).hasFDerivAt
  have hfd2 := (projY4CLM d).hasFDerivAt (x := p)
  have hfd := ((pair3dCLM d).hasFDerivAt (x := (ksMap (proj4 p), projY4 p))).comp p
    (hfd1.prodMk hfd2)
  have hks_eq : (pair3dCLM d ∘ fun q ↦ (ksMap (proj4CLM d q), projY4CLM d q)) =
      (ksLift (d := d)) := funext fun q ↦ by
    simp [pair3dCLM_apply, proj4CLM_apply, projY4CLM_apply, ksLift]
  rw [hks_eq] at hfd
  rw [hfd.fderiv]
  simp [pair3dCLM_apply, proj4CLM_apply, projY4CLM_apply]

lemma gradient_comp_ksLift {d : ℕ} {φ : EuclideanSpace ℝ (Fin (3 + d)) → ℝ}
    {p : EuclideanSpace ℝ (Fin (4 + d))} (hφ : DifferentiableAt ℝ φ (ksLift p)) :
    ∇ (fun q ↦ φ (ksLift q)) p =
      pair4d (ksAdjoint (proj4 p) (proj3 (∇ φ (ksLift p)))) (projY (∇ φ (ksLift p))) := by
  apply ext_inner_right ℝ; intro h
  have hks : HasFDerivAt (ksLift (d := d)) (fderiv ℝ (ksLift (d := d)) p) p :=
    ((contDiff_ksLift d).differentiable (by simp) p).hasFDerivAt
  have hfd : HasFDerivAt (fun q ↦ φ (ksLift q))
      (fderiv ℝ φ (ksLift p) ∘L fderiv ℝ (ksLift (d := d)) p) p :=
    hφ.hasFDerivAt.comp p hks
  rw [inner_gradient_left, hfd.fderiv, ContinuousLinearMap.comp_apply, fderiv_ksLift_apply,
    ← inner_gradient_left, inner_pair3d_right, inner_pair4d_left, inner_ksAdjoint_left]

lemma lintegral_comp_ksLift {d : ℕ} {f : EuclideanSpace ℝ (Fin (3 + d)) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ p : EuclideanSpace ℝ (Fin (4 + d)), f (ksLift p) =
      ENNReal.ofReal (Real.pi / 4) *
        ∫⁻ x : EuclideanSpace ℝ (Fin (3 + d)), f x / ENNReal.ofReal ‖proj3 x‖ := by
  let e4 : EuclideanSpace ℝ (Fin (4 + d)) ≃ᵐ
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d) :=
    (split4dEquiv d).toHomeomorph.toMeasurableEquiv.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin d))).toHomeomorph.toMeasurableEquiv
  let e3 : EuclideanSpace ℝ (Fin (3 + d)) ≃ᵐ
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin d) :=
    (split3dIsoLocal d).toHomeomorph.toMeasurableEquiv.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin d))).toHomeomorph.toMeasurableEquiv
  have hm4 : MeasurePreserving e4 volume volume :=
    (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin d))).comp (split4dEquiv d).measurePreserving
  have hm3 : MeasurePreserving e3 volume volume :=
    (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin d))).comp (split3dIsoLocal d).measurePreserving
  have he4_symm : ∀ z y, e4.symm (z, y) = pair4d z y := fun _ _ ↦ rfl
  have he3_symm : ∀ r y, e3.symm (r, y) = pair3d r y := fun _ _ ↦ rfl
  have hm_prod4 : Measurable (fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d) ↦
      f (pair3d (ksMap q.1) q.2)) := by
    simpa only [Function.comp_def, pair3dCLM_apply] using
      hf.comp ((pair3dCLM d).continuous.measurable.comp
        ((contDiff_ksMap.continuous.measurable.comp measurable_fst).prodMk measurable_snd))
  have hl : ∫⁻ p, f (ksLift p) =
      ∫⁻ y : EuclideanSpace ℝ (Fin d), ∫⁻ z : EuclideanSpace ℝ (Fin 4),
        f (pair3d (ksMap z) y) := by
    rw [← hm4.symm.lintegral_comp_emb e4.symm.measurableEmbedding]
    have hcomp : (fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d) ↦
        f (ksLift (e4.symm q))) = fun q ↦ f (pair3d (ksMap q.1) q.2) :=
      funext fun ⟨z, y⟩ ↦ by simp [he4_symm]
    rw [hcomp]
    change (∫⁻ q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d),
        f (pair3d (ksMap q.1) q.2) ∂(volume.prod volume)) = _
    exact lintegral_prod_symm _ hm_prod4.aemeasurable
  have hm_prod3 : Measurable (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin d) ↦
      f (pair3d q.1 q.2) / ENNReal.ofReal ‖q.1‖) := by
    have hm1 : Measurable (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin d) ↦
        f (pair3d q.1 q.2)) := by
      simpa only [Function.comp_def, pair3dCLM_apply] using
        hf.comp ((pair3dCLM d).continuous.measurable.comp
          (measurable_fst.prodMk measurable_snd))
    exact hm1.div (ENNReal.continuous_ofReal.comp continuous_fst.norm).measurable
  have hr : ∫⁻ x, f x / ENNReal.ofReal ‖proj3 x‖ =
      ∫⁻ y : EuclideanSpace ℝ (Fin d), ∫⁻ r : EuclideanSpace ℝ (Fin 3),
        f (pair3d r y) / ENNReal.ofReal ‖r‖ := by
    rw [← hm3.symm.lintegral_comp_emb e3.symm.measurableEmbedding]
    have hcomp : (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin d) ↦
        f (e3.symm q) / ENNReal.ofReal ‖proj3 (e3.symm q)‖) =
        fun q ↦ f (pair3d q.1 q.2) / ENNReal.ofReal ‖q.1‖ :=
      funext fun ⟨r, y⟩ ↦ by simp [he3_symm]
    rw [hcomp]
    change (∫⁻ q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin d),
        f (pair3d q.1 q.2) / ENNReal.ofReal ‖q.1‖ ∂(volume.prod volume)) = _
    exact lintegral_prod_symm _ hm_prod3.aemeasurable
  rw [hl, hr, ← lintegral_const_mul _ (Measurable.lintegral_prod_left' hm_prod3)]
  refine lintegral_congr fun y ↦ ?_
  have hm_y : Measurable (fun r : EuclideanSpace ℝ (Fin 3) ↦ f (pair3d r y)) := by
    simpa only [Function.comp_def, id_eq, pair3dCLM_apply] using
      hf.comp ((pair3dCLM d).continuous.measurable.comp (measurable_id.prodMk measurable_const))
  exact lintegral_comp_ksMap hm_y

lemma quasiMeasurePreserving_ksLift (d : ℕ) :
    QuasiMeasurePreserving (ksLift (d := d)) volume volume := by
  refine ⟨(contDiff_ksLift d).continuous.aemeasurable, ?_⟩
  rw [Measure.AbsolutelyContinuous]
  intro s h0
  obtain ⟨t, hst, ht_meas, ht0⟩ := exists_measurable_superset_of_null h0
  have hind : ∫⁻ p, t.indicator 1 (ksLift p) =
      ENNReal.ofReal (Real.pi / 4) *
        ∫⁻ x, t.indicator 1 x / ENNReal.ofReal ‖proj3 x‖ :=
    lintegral_comp_ksLift (measurable_one.indicator ht_meas)
  have hpre : ∫⁻ p, t.indicator 1 (ksLift p) = volume (ksLift ⁻¹' t) := by
    rw [show (fun p ↦ t.indicator 1 (ksLift p)) = (ksLift ⁻¹' t).indicator 1 from
      funext fun p ↦ by by_cases hp : ksLift p ∈ t <;> simp [hp],
      lintegral_indicator_one ((contDiff_ksLift d).continuous.measurable ht_meas)]
  have hzero : ∫⁻ x, t.indicator 1 x / ENNReal.ofReal ‖proj3 x‖ = 0 := by
    have hc : Continuous
        (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦ ENNReal.ofReal ‖proj3 x‖) :=
      (ENNReal.continuous_ofReal.comp (proj3CLM d).continuous.norm).congr (fun x ↦ by simp)
    refine (lintegral_eq_zero_iff'
      ((measurable_one.indicator ht_meas).aemeasurable.div hc.aemeasurable)).mpr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp ht0] with x hx
    simp [Set.indicator_of_notMem hx]
  have hmt0 : volume (ksLift ⁻¹' t) = 0 := by rw [← hpre, hind, hzero, mul_zero]
  have hm : (Measure.map ksLift volume) t = 0 := by
    rw [Measure.map_apply (contDiff_ksLift d).continuous.measurable ht_meas]
    exact hmt0
  exact measure_mono_null hst hm

lemma ae_restrict_comp_ksLift {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (3 + d)))}
    {f g : EuclideanSpace ℝ (Fin (3 + d)) → ℝ} (hU : MeasurableSet U)
    (hfg : f =ᵐ[volume.restrict U] g) :
    (fun p ↦ f (ksLift p)) =ᵐ[volume.restrict (ksLift ⁻¹' U)] fun p ↦ g (ksLift p) :=
  (ae_restrict_iff' ((contDiff_ksLift d).continuous.measurable hU)).mpr
    ((quasiMeasurePreserving_ksLift d).ae ((ae_restrict_iff' hU).mp hfg))

lemma lintegral_comp_ksLift_aemeasurable {d : ℕ}
    {f : EuclideanSpace ℝ (Fin (3 + d)) → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ p : EuclideanSpace ℝ (Fin (4 + d)), f (ksLift p) =
      ENNReal.ofReal (Real.pi / 4) *
        ∫⁻ x : EuclideanSpace ℝ (Fin (3 + d)), f x / ENNReal.ofReal ‖proj3 x‖ := by
  have hmk : f =ᵐ[volume] hf.mk f := hf.ae_eq_mk
  have hl : ∫⁻ p, f (ksLift p) = ∫⁻ p, hf.mk f (ksLift p) :=
    lintegral_congr_ae ((quasiMeasurePreserving_ksLift d).ae hmk)
  have hr : (∫⁻ x, f x / ENNReal.ofReal ‖proj3 x‖) =
      ∫⁻ x, hf.mk f x / ENNReal.ofReal ‖proj3 x‖ :=
    lintegral_congr_ae (hmk.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hl, hr]
  exact lintegral_comp_ksLift hf.measurable_mk

lemma integral_comp_ksLift {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : EuclideanSpace ℝ (Fin (3 + d)) → E}
    (hf : Integrable (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦ ‖proj3 x‖⁻¹ • f x)
      volume) :
    ∫ p : EuclideanSpace ℝ (Fin (4 + d)), f (ksLift p) =
      (Real.pi / 4 : ℝ) •
        ∫ x : EuclideanSpace ℝ (Fin (3 + d)), ‖proj3 x‖⁻¹ • f x := by
  let e4 : EuclideanSpace ℝ (Fin (4 + d)) ≃ᵐ
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d) :=
    (split4dEquiv d).toHomeomorph.toMeasurableEquiv.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin d))).toHomeomorph.toMeasurableEquiv
  let e3 : EuclideanSpace ℝ (Fin (3 + d)) ≃ᵐ
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin d) :=
    (split3dIsoLocal d).toHomeomorph.toMeasurableEquiv.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin d))).toHomeomorph.toMeasurableEquiv
  have hm4 : MeasurePreserving e4 volume volume :=
    (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin d))).comp (split4dEquiv d).measurePreserving
  have hm3 : MeasurePreserving e3 volume volume :=
    (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin d))).comp (split3dIsoLocal d).measurePreserving
  have he4_symm : ∀ z y, e4.symm (z, y) = pair4d z y := fun _ _ ↦ rfl
  have he3_symm : ∀ r y, e3.symm (r, y) = pair3d r y := fun _ _ ↦ rfl
  have hf_ae_nz : ∀ᵐ x : EuclideanSpace ℝ (Fin (3 + d)) ∂volume, proj3 x ≠ 0 := by
    rw [ae_iff]; simpa using volume_proj3_eq_zero d
  have hf_aestr : AEStronglyMeasurable f volume := by
    have hmul : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦
          ‖proj3 x‖ • (‖proj3 x‖⁻¹ • f x))
        volume := by
      have hnorm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦ ‖proj3 x‖)
          volume := by
        simpa [proj3CLM_apply] using ((proj3CLM d).continuous.norm).aestronglyMeasurable
      exact hnorm.smul hf.aestronglyMeasurable
    refine hmul.congr (hf_ae_nz.mono fun x hx ↦ ?_)
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  have hf_lift_aestr : AEStronglyMeasurable (fun p ↦ f (ksLift p)) volume :=
    hf_aestr.comp_quasiMeasurePreserving (quasiMeasurePreserving_ksLift d)
  have hf_prod3 : Integrable (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin d) ↦
      ‖q.1‖⁻¹ • f (pair3d q.1 q.2)) (volume.prod volume) := by
    have h := (hm3.symm.integrable_comp_emb e3.symm.measurableEmbedding).mpr hf
    exact h.congr (ae_of_all _ fun ⟨r, y⟩ ↦ by simp [he3_symm])
  have hf_prod4 : Integrable (fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d) ↦
      f (pair3d (ksMap q.1) q.2)) (volume.prod volume) := by
    refine ⟨?_, ?_⟩
    · have hm := (hm4.symm.aestronglyMeasurable_comp_iff e4.symm.measurableEmbedding).mpr
        hf_lift_aestr
      exact hm.congr (ae_of_all _ fun ⟨z, y⟩ ↦ by simp [he4_symm])
    · rw [hasFiniteIntegral_iff_eNorm]
      have hl : ∫⁻ q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d),
            ‖f (pair3d (ksMap q.1) q.2)‖ₑ ∂(volume.prod volume) =
          ∫⁻ p : EuclideanSpace ℝ (Fin (4 + d)), ‖f (ksLift p)‖ₑ := by
        rw [← hm4.symm.lintegral_comp_emb e4.symm.measurableEmbedding]
        exact lintegral_congr fun ⟨z, y⟩ ↦ by simp [he4_symm]
      rw [hl, lintegral_comp_ksLift_aemeasurable hf_aestr.eNorm]
      have hfin : (∫⁻ x : EuclideanSpace ℝ (Fin (3 + d)),
            ‖f x‖ₑ / ENNReal.ofReal ‖proj3 x‖) < ⊤ := by
        have heq : (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦
              ‖f x‖ₑ / ENNReal.ofReal ‖proj3 x‖) =ᵐ[volume]
            fun x ↦ ‖‖proj3 x‖⁻¹ • f x‖ₑ := by
          filter_upwards [hf_ae_nz] with x hx
          have hp : 0 < ‖proj3 x‖ := norm_pos_iff.mpr hx
          rw [eNorm_smul, Real.eNorm_of_nonneg (inv_nonneg.mpr hp.le),
            ENNReal.ofReal_inv_of_pos hp, div_eq_mul_inv, mul_comm]
        rw [lintegral_congr_ae heq]
        exact hf.2
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  have hlhs : ∫ p : EuclideanSpace ℝ (Fin (4 + d)), f (ksLift p) =
      ∫ y : EuclideanSpace ℝ (Fin d), ∫ z : EuclideanSpace ℝ (Fin 4),
        f (pair3d (ksMap z) y) := by
    rw [← hm4.symm.integral_comp' (f := e4.symm) (g := fun p ↦ f (ksLift p))]
    have hcomp : (fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d) ↦
        f (ksLift (e4.symm q))) = fun q ↦ f (pair3d (ksMap q.1) q.2) :=
      funext fun ⟨z, y⟩ ↦ by simp [he4_symm]
    rw [hcomp]
    exact integral_prod_symm (fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d) ↦
      f (pair3d (ksMap q.1) q.2)) hf_prod4
  have hrhs : ∫ x : EuclideanSpace ℝ (Fin (3 + d)), ‖proj3 x‖⁻¹ • f x =
      ∫ y : EuclideanSpace ℝ (Fin d), ∫ r : EuclideanSpace ℝ (Fin 3),
        ‖r‖⁻¹ • f (pair3d r y) := by
    rw [← hm3.symm.integral_comp' (f := e3.symm) (g := fun x ↦ ‖proj3 x‖⁻¹ • f x)]
    have hcomp : (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin d) ↦
        ‖proj3 (e3.symm q)‖⁻¹ • f (e3.symm q)) =
        fun q ↦ ‖q.1‖⁻¹ • f (pair3d q.1 q.2) :=
      funext fun ⟨r, y⟩ ↦ by simp [he3_symm]
    rw [hcomp]
    exact integral_prod_symm (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin d) ↦
      ‖q.1‖⁻¹ • f (pair3d q.1 q.2)) hf_prod3
  rw [hlhs, hrhs, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [hf_prod3.prod_left_ae] with y hy
  exact integral_comp_ksMap hy

end KSLift

/-! ### $S^1$-Averaging and Smooth Descent of Test Functions -/

section KSAvgDescend

/-- The $S^1$ fiber average of a test function $\Psi$ on $\mathbb{R}^{4+d}$. -/
def ksAvg {d : ℕ} (Ψ : EuclideanSpace ℝ (Fin (4 + d)) → ℝ)
    (p : EuclideanSpace ℝ (Fin (4 + d))) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Ψ (ksLiftRot θ p)

lemma ksAvg_def {d : ℕ} (Ψ : EuclideanSpace ℝ (Fin (4 + d)) → ℝ)
    (p : EuclideanSpace ℝ (Fin (4 + d))) :
    ksAvg Ψ p = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Ψ (ksLiftRot θ p) := rfl

lemma ksAvg_ksLiftRot {d : ℕ} {Ψ : EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (φ : ℝ) (p : EuclideanSpace ℝ (Fin (4 + d))) :
    ksAvg Ψ (ksLiftRot φ p) = ksAvg Ψ p := by
  simp only [ksAvg]
  congr 1
  have hper : Function.Periodic (fun θ : ℝ ↦ Ψ (ksLiftRot θ p)) (2 * Real.pi) :=
    fun θ ↦ by simp only [ksLiftRot_periodic]
  have heq : (fun θ : ℝ ↦ Ψ (ksLiftRot θ (ksLiftRot φ p))) =
      fun θ : ℝ ↦ Ψ (ksLiftRot (θ + φ) p) := funext fun θ ↦ by rw [ksLiftRot_add]
  rw [heq, intervalIntegral.integral_comp_add_right (fun θ ↦ Ψ (ksLiftRot θ p)) φ]
  simpa [add_comm] using Function.Periodic.intervalIntegral_add_eq hper φ (0 : ℝ)

lemma contDiff_ksAvg {d : ℕ} {Ψ : EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) : ContDiff ℝ ∞ (ksAvg Ψ) := by
  have hF : ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin (4 + d)) × ℝ ↦ Ψ (ksLiftRot q.2 q.1)) :=
    hΨ.comp contDiff_ksLiftRot_prod
  have hint : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Ψ (ksLiftRot θ p)) :=
    hF.parametric_intervalIntegral (μ := volume) (a := 0) (b := 2 * Real.pi)
  exact contDiff_const.mul hint

lemma tsupport_ksAvg_subset_ball {d : ℕ} {Ψ : EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hΨc : HasCompactSupport Ψ) {p₀ : EuclideanSpace ℝ (Fin (4 + d))} (hp₀ : proj4 p₀ = 0)
    {δ : ℝ} (hsub : tsupport Ψ ⊆ ball p₀ δ) :
    HasCompactSupport (ksAvg Ψ) ∧ tsupport (ksAvg Ψ) ⊆ ball p₀ δ := by
  have hfix : ∀ θ : ℝ, ksLiftRot θ p₀ = p₀ := fun θ ↦ by
    rw [← pair4d_proj4_projY4 (ksLiftRot θ p₀), proj4_ksLiftRot, projY4_ksLiftRot, hp₀,
      map_zero, ← hp₀, pair4d_proj4_projY4]
  by_cases hne : (tsupport Ψ).Nonempty
  · obtain ⟨q, hq, hmax⟩ := hΨc.isCompact.exists_isMaxOn hne
      (continuous_id.dist continuous_const).continuousOn
    have hq_lt : dist q p₀ < δ := hsub hq
    have hball : tsupport Ψ ⊆ closedBall p₀ (dist q p₀) := fun p hp ↦ hmax hp
    have havg0 : ∀ p ∉ closedBall p₀ (dist q p₀), ksAvg Ψ p = 0 := fun p hp ↦ by
      have h0 : ∀ θ : ℝ, Ψ (ksLiftRot θ p) = 0 := fun θ ↦ by
        apply image_eq_zero_of_notMem_tsupport
        intro hm
        have hd := hball hm
        rw [mem_closedBall] at hd hp
        apply hp
        conv_lhs at hd => rw [dist_eq_norm, ← hfix θ, ← map_sub, (ksLiftRot θ).norm_map,
          ← dist_eq_norm]
        exact hd
      simp [ksAvg, h0]
    have hts : tsupport (ksAvg Ψ) ⊆ closedBall p₀ (dist q p₀) :=
      closure_minimal (fun p hp ↦ by by_contra hm; exact hp (havg0 p hm)) isClosed_closedBall
    exact ⟨HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p₀ _)
      (subset_tsupport _ |>.trans hts), hts.trans (closedBall_subset_ball hq_lt)⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    have h0 : ksAvg Ψ = 0 := funext fun p ↦ by
      have hp0 : ∀ θ, Ψ (ksLiftRot θ p) = 0 := fun θ ↦
        image_eq_zero_of_notMem_tsupport (by rw [hne]; exact notMem_empty _)
      simp [ksAvg, hp0]
    rw [h0]; exact ⟨HasCompactSupport.zero, by simp⟩

lemma fderiv_ksAvg_apply {d : ℕ} {Ψ : EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (p h : EuclideanSpace ℝ (Fin (4 + d))) :
    fderiv ℝ (ksAvg Ψ) p h =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ Ψ (ksLiftRot θ p) (ksLiftRot θ h) := by
  let F : EuclideanSpace ℝ (Fin (4 + d)) → ℝ → ℝ := fun q θ ↦ Ψ (ksLiftRot θ q)
  have hF_all : ContDiff ℝ ∞ (Function.uncurry F) := hΨ.comp contDiff_ksLiftRot_prod
  have hF : ContDiffOn ℝ 1 (Function.uncurry F) (Set.univ ×ˢ Set.uIcc 0 (2 * Real.pi)) :=
    hF_all.contDiffOn.of_le (by simp)
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (x₀ := p) (u := Set.univ) Filter.univ_mem hF
  have hfd_mul := hfd.const_mul (2 * Real.pi)⁻¹
  change HasFDerivAt (ksAvg Ψ) _ p at hfd_mul
  have hint_deriv : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ (fun x ↦ F x t) p) volume
      0 (2 * Real.pi) := by
    have heq : (fun t : ℝ ↦ fderiv ℝ (fun x ↦ F x t) p) =
        fun t ↦ (fderiv ℝ (Function.uncurry F) (p, t)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (4 + d))) ℝ) :=
      funext fun t ↦ by
        have hfdF : HasFDerivAt (Function.uncurry F)
            (fderiv ℝ (Function.uncurry F) (p, t)) (p, t) :=
          (hF_all.differentiable (by simp) (p, t)).hasFDerivAt
        have hpair : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (4 + d)) ↦ (x, t))
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (4 + d))) ℝ) p :=
          (hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const (𝕜 := ℝ) t p)
        exact (hfdF.comp p hpair).fderiv
    rw [heq]
    have hpt : Continuous (fun t : ℝ ↦ (p, t)) := continuous_const.prodMk continuous_id
    have hcont_fd : Continuous (fun t : ℝ ↦ fderiv ℝ (Function.uncurry F) (p, t)) :=
      (hF_all.continuous_fderiv (by simp)).comp hpt
    exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (4 + d)))
      (EuclideanSpace ℝ (Fin (4 + d)) × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (4 + d))) ℝ)
      |>.continuous.comp hcont_fd).intervalIntegrable 0 (2 * Real.pi)
  rw [hfd_mul.fderiv, smul_apply, smul_eq_mul,
    ContinuousLinearMap.intervalIntegral_apply hint_deriv h]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ (ksLiftRot θ p)) (ksLiftRot θ p) :=
    (hΨ.differentiable (by simp) _).hasFDerivAt
  have hR : HasFDerivAt (fun q ↦ ksLiftRot (d := d) θ q)
      (ksLiftRot θ).toContinuousLinearEquiv.toContinuousLinearMap p :=
    (ksLiftRot θ).toContinuousLinearEquiv.hasFDerivAt
  have hcomp : HasFDerivAt (fun x ↦ F x θ)
      ((fderiv ℝ Ψ (ksLiftRot θ p)).comp
        (ksLiftRot θ).toContinuousLinearEquiv.toContinuousLinearMap) p := hΨd.comp p hR
  rw [hcomp.fderiv]; rfl

lemma lineDeriv_ksAvg_tangBasis4 {d : ℕ} {Ψ : EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (p : EuclideanSpace ℝ (Fin (4 + d))) (m : Fin d) :
    lineDeriv ℝ (ksAvg Ψ) p (tangBasis4 m) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        lineDeriv ℝ Ψ (ksLiftRot θ p) (tangBasis4 m) := by
  have h1 : lineDeriv ℝ (ksAvg Ψ) p (tangBasis4 m) = fderiv ℝ (ksAvg Ψ) p (tangBasis4 m) :=
    (((contDiff_ksAvg hΨ).differentiable (by simp) p).hasFDerivAt.hasLineDerivAt
      (tangBasis4 m)).lineDeriv
  rw [h1, fderiv_ksAvg_apply hΨ p (tangBasis4 m)]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [ksLiftRot_tangBasis4]
  exact (((hΨ.differentiable (by simp) _).hasFDerivAt.hasLineDerivAt
    (tangBasis4 m)).lineDeriv).symm

lemma proj4_gradient_ksAvg {d : ℕ} {Ψ : EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (p : EuclideanSpace ℝ (Fin (4 + d))) :
    proj4 (∇ (ksAvg Ψ) p) = (2 * Real.pi)⁻¹ •
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ksRot (-θ) (proj4 (∇ Ψ (ksLiftRot θ p))) := by
  apply ext_inner_right ℝ; intro z
  have hL : ⟪proj4 (∇ (ksAvg Ψ) p), z⟫_ℝ = fderiv ℝ (ksAvg Ψ) p (pair4d z 0) := by
    rw [← inner_gradient_left, ← (split4dEquiv d).inner_map_map]
    have hsplit : ∀ q : EuclideanSpace ℝ (Fin (4 + d)),
        split4dEquiv d q = WithLp.toLp 2 (proj4 q, projY4 q) := fun _ ↦ rfl
    rw [hsplit, hsplit, proj4_pair4d, projY4_pair4d, WithLp.prod_inner_apply, inner_zero_right,
      add_zero]
  have hint_z : IntervalIntegrable
      (fun θ ↦ ksRot (-θ) (proj4 (∇ Ψ (ksLiftRot θ p)))) volume 0 (2 * Real.pi) := by
    have hgrad : Continuous (∇ Ψ) := hΨ.continuous_gradient (by simp)
    have hpt : Continuous fun θ : ℝ ↦ (p, θ) := continuous_const.prodMk continuous_id
    have h1 : Continuous fun θ : ℝ ↦ proj4 (∇ Ψ (ksLiftRot θ p)) :=
      (proj4CLM d).continuous.comp (hgrad.comp (contDiff_ksLiftRot_prod.continuous.comp hpt))
    exact (continuous_ksRot_prod.comp (h1.prodMk continuous_neg)).intervalIntegrable
      0 (2 * Real.pi)
  have hR : ⟪(2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ksRot (-θ) (proj4 (∇ Ψ (ksLiftRot θ p))), z⟫_ℝ =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        fderiv ℝ Ψ (ksLiftRot θ p) (ksLiftRot θ (pair4d z 0)) := by
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm]
    simp_rw [← innerSL_apply_apply ℝ z]
    rw [← (innerSL ℝ z).intervalIntegral_comp_comm hint_z]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [innerSL_apply_apply]
    rw [real_inner_comm, ← (ksRot θ).inner_map_map, ← ksRot_add, add_neg_cancel, ksRot_zero,
      real_inner_comm, ← inner_gradient_left]
    rw [← (split4dEquiv d).inner_map_map]
    have hsplit : ∀ q : EuclideanSpace ℝ (Fin (4 + d)),
        split4dEquiv d q = WithLp.toLp 2 (proj4 q, projY4 q) := fun _ ↦ rfl
    rw [hsplit, hsplit, ksLiftRot_pair4d, proj4_pair4d, projY4_pair4d, WithLp.prod_inner_apply,
      inner_zero_right, add_zero, WithLp.ofLp_toLp, WithLp.ofLp_toLp, real_inner_comm]
  rw [hL, hR, fderiv_ksAvg_apply hΨ p (pair4d z 0)]

lemma setIntegral_inner_proj4_gradient_ksAvg {d : ℕ}
    {p₀ : EuclideanSpace ℝ (Fin (4 + d))} (hp₀ : proj4 p₀ = 0) {δ : ℝ}
    {F : EuclideanSpace ℝ (Fin (4 + d)) → EuclideanSpace ℝ (Fin 4)}
    (hF_mem : MemLp F 2 (volume.restrict (ball p₀ δ)))
    (hF_rot : ∀ θ p, F (ksLiftRot θ p) = ksRot θ (F p))
    {Ψ : EuclideanSpace ℝ (Fin (4 + d)) → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨc : HasCompactSupport Ψ) :
    ∫ p in ball p₀ δ, ⟪F p, proj4 (∇ (ksAvg Ψ) p)⟫_ℝ =
      ∫ p in ball p₀ δ, ⟪F p, proj4 (∇ Ψ p)⟫_ℝ := by
  have hfix : ∀ θ : ℝ, ksLiftRot θ p₀ = p₀ := fun θ ↦ by
    rw [← pair4d_proj4_projY4 (ksLiftRot θ p₀), proj4_ksLiftRot, projY4_ksLiftRot, hp₀,
      map_zero, ← hp₀, pair4d_proj4_projY4]
  have hball_mp : ∀ θ : ℝ, MeasurePreserving (ksLiftRot θ)
      (volume.restrict (ball p₀ δ)) (volume.restrict (ball p₀ δ)) := fun θ ↦ by
    have hpre : ksLiftRot θ ⁻¹' ball p₀ δ = ball p₀ δ := by
      ext p
      simp only [mem_preimage, mem_ball, dist_eq_norm]
      conv_lhs => rw [← hfix θ, ← map_sub, (ksLiftRot θ).norm_map]
    have hmp := (ksLiftRot θ).measurePreserving.restrict_preimage
      (s := ball p₀ δ) measurableSet_ball
    rwa [hpre] at hmp
  have hgradΨ_c : Continuous (∇ Ψ) := hΨ.continuous_gradient (by simp)
  obtain ⟨KΨ, hKΨ⟩ :=
    ((proj4CLM d).continuous.comp hgradΨ_c).bounded_above_of_compact_support
      (hΨc.gradient.comp_left (map_zero (proj4CLM d)))
  let μB : Measure (EuclideanSpace ℝ (Fin (4 + d))) := volume.restrict (ball p₀ δ)
  let μΘ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have hμB_fin : IsFiniteMeasure μB := ⟨by
    simp only [μB, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hμΘ_fin : IsFiniteMeasure μΘ := ⟨by
    simp only [μΘ, Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let g : EuclideanSpace ℝ (Fin (4 + d)) × ℝ → EuclideanSpace ℝ (Fin 4) :=
    fun q ↦ ksRot (-q.2) (proj4 (∇ Ψ (ksLiftRot q.2 q.1)))
  have hg_cont : Continuous g := by
    have h1 : Continuous fun q : EuclideanSpace ℝ (Fin (4 + d)) × ℝ ↦
        proj4 (∇ Ψ (ksLiftRot q.2 q.1)) :=
      (proj4CLM d).continuous.comp (hgradΨ_c.comp contDiff_ksLiftRot_prod.continuous)
    exact continuous_ksRot_prod.comp (h1.prodMk continuous_snd.neg)
  have hg_bd : ∀ q, ‖g q‖ ≤ KΨ := fun q ↦ by
    dsimp only [g]; rw [norm_ksRot]; exact hKΨ _
  have hF_int : Integrable (fun p ↦ ‖F p‖ * KΨ) μB :=
    ((hF_mem.integrable one_le_two).norm).mul_const KΨ
  have hI_prod : Integrable (fun q : EuclideanSpace ℝ (Fin (4 + d)) × ℝ ↦
      ⟪F q.1, g q⟫_ℝ) (μB.prod μΘ) := by
    refine ⟨(hF_mem.aestronglyMeasurable.comp_fst (ν := μΘ)).inner
      hg_cont.aestronglyMeasurable, ?_⟩
    have hdom : Integrable (fun q : EuclideanSpace ℝ (Fin (4 + d)) × ℝ ↦
        (‖F q.1‖ * KΨ) * (1 : ℝ)) (μB.prod μΘ) :=
      hF_int.mul_prod (integrable_const (1 : ℝ))
    exact hdom.2.mono' (ae_of_all _ fun q ↦ by
      rw [Real.norm_eq_abs, mul_one]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hg_bd q) (norm_nonneg _)))
  have hlhs_eq : (∫ p in ball p₀ δ, ⟪F p, proj4 (∇ (ksAvg Ψ) p)⟫_ℝ) =
      (2 * Real.pi)⁻¹ * ∫ p : EuclideanSpace ℝ (Fin (4 + d)),
        ∫ θ : ℝ, ⟪F p, g (p, θ)⟫_ℝ ∂μΘ ∂μB := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [proj4_gradient_ksAvg hΨ p, inner_smul_right]
    congr 1
    have hpt : Continuous (fun θ : ℝ ↦ (p, θ)) := continuous_const.prodMk continuous_id
    have hint_p : IntervalIntegrable (fun θ ↦ g (p, θ)) volume 0 (2 * Real.pi) :=
      (hg_cont.comp hpt).intervalIntegrable 0 (2 * Real.pi)
    change ⟪F p, ∫ θ in (0 : ℝ)..(2 * Real.pi), g (p, θ)⟫_ℝ = _
    simp_rw [← innerSL_apply_apply ℝ (F p)]
    rw [← (innerSL ℝ (F p)).intervalIntegral_comp_comm hint_p,
      intervalIntegral.integral_of_le (by positivity)]
  rw [hlhs_eq, integral_integral_swap hI_prod]
  have hinner_eq : ∀ θ : ℝ,
      ∫ p : EuclideanSpace ℝ (Fin (4 + d)), ⟪F p, g (p, θ)⟫_ℝ ∂μB =
        ∫ q in ball p₀ δ, ⟪F q, proj4 (∇ Ψ q)⟫_ℝ := fun θ ↦ by
    have heq : (fun p ↦ ⟪F p, g (p, θ)⟫_ℝ) =
        fun p ↦ ⟪F (ksLiftRot θ p), proj4 (∇ Ψ (ksLiftRot θ p))⟫_ℝ :=
      funext fun p ↦ by
        dsimp only [g]
        rw [hF_rot θ p,
          ← (ksRot θ).inner_map_map (F p) (ksRot (-θ) (proj4 (∇ Ψ (ksLiftRot θ p)))),
          ← ksRot_add, add_neg_cancel, ksRot_zero]
    rw [heq]
    exact (hball_mp θ).integral_comp' (f := (ksLiftRot θ).toHomeomorph.toMeasurableEquiv)
      (g := fun q ↦ ⟪F q, proj4 (∇ Ψ q)⟫_ℝ)
  simp_rw [hinner_eq, integral_const, Measure.real_def, μΘ, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi),
    smul_eq_mul]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  field_simp [h2pi]

/-- Smooth local section of `ksMap` on $\{r \in \mathbb{R}^3 \mid 0 < \|r\| + r_2\}$. -/
def ksSecPos (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  let a := Real.sqrt ((‖r‖ + r 2) / 2)
  WithLp.toLp 2 ![a, 0, r 0 / (2 * a), -r 1 / (2 * a)]

/-- Smooth local section of `ksMap` on $\{r \in \mathbb{R}^3 \mid 0 < \|r\| - r_2\}$. -/
def ksSecNeg (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  let b := Real.sqrt ((‖r‖ - r 2) / 2)
  WithLp.toLp 2 ![r 0 / (2 * b), r 1 / (2 * b), b, 0]

lemma ksMap_ksSecPos {r : EuclideanSpace ℝ (Fin 3)} (hpos : 0 < ‖r‖ + r 2) :
    ksMap (ksSecPos r) = r := by
  let a := Real.sqrt ((‖r‖ + r 2) / 2)
  have ha : 0 < a := Real.sqrt_pos.mpr (half_pos hpos)
  have ha2 : a ^ 2 = (‖r‖ + r 2) / 2 := Real.sq_sqrt (by positivity)
  have ha4 : 4 * a ^ 4 = (‖r‖ + r 2) ^ 2 := by nlinarith [ha2]
  have hr2 : r 0 ^ 2 + r 1 ^ 2 = ‖r‖ ^ 2 - r 2 ^ 2 := by
    have hsq := EuclideanSpace.norm_sq_eq r
    rw [Fin.sum_univ_three] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    linarith
  ext i; fin_cases i <;> dsimp
  · rw [ksMap_apply_zero]
    dsimp only [ksSecPos]
    change 2 * (a * (r 0 / (2 * a)) + 0 * (-r 1 / (2 * a))) = r 0
    field_simp [ha.ne']; ring
  · rw [ksMap_apply_one]
    dsimp only [ksSecPos]
    change 2 * (0 * (r 0 / (2 * a)) - a * (-r 1 / (2 * a))) = r 1
    field_simp [ha.ne']; ring
  · rw [ksMap_apply_two]
    dsimp only [ksSecPos]
    change a ^ 2 + 0 ^ 2 - (r 0 / (2 * a)) ^ 2 - (-r 1 / (2 * a)) ^ 2 = r 2
    field_simp [ha.ne']; nlinarith [ha2, ha4, hr2]

lemma ksMap_ksSecNeg {r : EuclideanSpace ℝ (Fin 3)} (hneg : 0 < ‖r‖ - r 2) :
    ksMap (ksSecNeg r) = r := by
  let b := Real.sqrt ((‖r‖ - r 2) / 2)
  have hb : 0 < b := Real.sqrt_pos.mpr (half_pos hneg)
  have hb2 : b ^ 2 = (‖r‖ - r 2) / 2 := Real.sq_sqrt (by positivity)
  have hb4 : 4 * b ^ 4 = (‖r‖ - r 2) ^ 2 := by nlinarith [hb2]
  have hr2 : r 0 ^ 2 + r 1 ^ 2 = ‖r‖ ^ 2 - r 2 ^ 2 := by
    have hsq := EuclideanSpace.norm_sq_eq r
    rw [Fin.sum_univ_three] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    linarith
  ext i; fin_cases i <;> dsimp
  · rw [ksMap_apply_zero]
    dsimp only [ksSecNeg]
    change 2 * (r 0 / (2 * b) * b + r 1 / (2 * b) * 0) = r 0
    field_simp [hb.ne']; ring
  · rw [ksMap_apply_one]
    dsimp only [ksSecNeg]
    change 2 * (r 1 / (2 * b) * b - r 0 / (2 * b) * 0) = r 1
    field_simp [hb.ne']; ring
  · rw [ksMap_apply_two]
    dsimp only [ksSecNeg]
    change (r 0 / (2 * b)) ^ 2 + (r 1 / (2 * b)) ^ 2 - b ^ 2 - 0 ^ 2 = r 2
    field_simp [hb.ne']; nlinarith [hb2, hb4, hr2]

lemma contDiffAt_ksSecPos {r : EuclideanSpace ℝ (Fin 3)} (hpos : 0 < ‖r‖ + r 2) :
    ContDiffAt ℝ ∞ ksSecPos r := by
  have hr_ne : r ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  have hnorm_cd : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖) r :=
    contDiffAt_norm ℝ hr_ne
  have ha_pos : 0 < (‖r‖ + r 2) / 2 := half_pos hpos
  have hr2_cd : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) r :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff (n := ∞)).contDiffAt
  have ha_cd : ContDiffAt ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt ((‖x‖ + x 2) / 2)) r :=
    ((hnorm_cd.add hr2_cd).div_const 2).sqrt ha_pos.ne'
  have ha_ne : Real.sqrt ((‖r‖ + r 2) / 2) ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
  have hr0_cd : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) r :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff (n := ∞)).contDiffAt
  have hr1_cd : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) r :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff (n := ∞)).contDiffAt
  have hpi : ContDiffAt ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ fun i : Fin 4 ↦ ksSecPos x i) r := by
    rw [contDiffAt_pi]; intro i; fin_cases i
    · exact ha_cd
    · exact contDiffAt_const
    · exact hr0_cd.div (contDiffAt_const.mul ha_cd) (mul_ne_zero two_ne_zero ha_ne)
    · exact hr1_cd.neg.div (contDiffAt_const.mul ha_cd) (mul_ne_zero two_ne_zero ha_ne)
  exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff (n := ∞)).contDiffAt.comp r hpi

lemma contDiffAt_ksSecNeg {r : EuclideanSpace ℝ (Fin 3)} (hneg : 0 < ‖r‖ - r 2) :
    ContDiffAt ℝ ∞ ksSecNeg r := by
  have hr_ne : r ≠ 0 := fun h0 ↦ by simp [h0] at hneg
  have hnorm_cd : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖) r :=
    contDiffAt_norm ℝ hr_ne
  have hb_pos : 0 < (‖r‖ - r 2) / 2 := half_pos hneg
  have hr2_cd : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) r :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff (n := ∞)).contDiffAt
  have hb_cd : ContDiffAt ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt ((‖x‖ - x 2) / 2)) r :=
    ((hnorm_cd.sub hr2_cd).div_const 2).sqrt hb_pos.ne'
  have hb_ne : Real.sqrt ((‖r‖ - r 2) / 2) ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
  have hr0_cd : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) r :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff (n := ∞)).contDiffAt
  have hr1_cd : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) r :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff (n := ∞)).contDiffAt
  have hpi : ContDiffAt ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ fun i : Fin 4 ↦ ksSecNeg x i) r := by
    rw [contDiffAt_pi]; intro i; fin_cases i
    · exact hr0_cd.div (contDiffAt_const.mul hb_cd) (mul_ne_zero two_ne_zero hb_ne)
    · exact hr1_cd.div (contDiffAt_const.mul hb_cd) (mul_ne_zero two_ne_zero hb_ne)
    · exact hb_cd
    · exact contDiffAt_const
  exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff (n := ∞)).contDiffAt.comp r hpi

/-- Chartwise descent of an $S^1$-invariant function vanishing near $z = 0$. -/
def ksDescend {d : ℕ} (F : EuclideanSpace ℝ (Fin (4 + d)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (3 + d))) : ℝ :=
  if 0 < ‖proj3 x‖ + proj3 x 2 then F (pair4d (ksSecPos (proj3 x)) (projY x))
  else if 0 < ‖proj3 x‖ - proj3 x 2 then F (pair4d (ksSecNeg (proj3 x)) (projY x))
  else 0

@[simp] lemma ksDescend_of_proj3_eq_zero {d : ℕ} (F : EuclideanSpace ℝ (Fin (4 + d)) → ℝ)
    {x : EuclideanSpace ℝ (Fin (3 + d))} (hx : proj3 x = 0) : ksDescend F x = 0 := by
  simp [ksDescend, hx]

lemma ksDescend_ksLift {d : ℕ} {F : EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hrot : ∀ θ p, F (ksLiftRot θ p) = F p) (hzero : ∀ p, proj4 p = 0 → F p = 0)
    (p : EuclideanSpace ℝ (Fin (4 + d))) : ksDescend F (ksLift p) = F p := by
  by_cases hp : proj4 p = 0
  · simp [ksDescend, hp, hzero p hp]
  · have hr : 0 < ‖proj3 (ksLift p)‖ := by simp [norm_pos_iff, hp]
    by_cases hpos : 0 < ‖proj3 (ksLift p)‖ + proj3 (ksLift p) 2
    · simp only [ksDescend, hpos, ↓reduceIte]
      have hks : ksMap (ksSecPos (proj3 (ksLift p))) = ksMap (proj4 p) := by
        rw [ksMap_ksSecPos hpos, proj3_ksLift]
      obtain ⟨θ, hθ⟩ := (ksMap_eq_iff_exists_ksRot _ _).mp hks
      rw [← hrot θ, ksLiftRot_pair4d, hθ, projY_ksLift, pair4d_proj4_projY4]
    · have hneg : 0 < ‖proj3 (ksLift p)‖ - proj3 (ksLift p) 2 := by linarith
      simp only [ksDescend, hpos, ↓reduceIte, hneg]
      have hks : ksMap (ksSecNeg (proj3 (ksLift p))) = ksMap (proj4 p) := by
        rw [ksMap_ksSecNeg hneg, proj3_ksLift]
      obtain ⟨θ, hθ⟩ := (ksMap_eq_iff_exists_ksRot _ _).mp hks
      rw [← hrot θ, ksLiftRot_pair4d, hθ, projY_ksLift, pair4d_proj4_projY4]

lemma contDiff_ksDescend {d : ℕ} {F : EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hF : ContDiff ℝ ∞ F) (hrot : ∀ θ p, F (ksLiftRot θ p) = F p)
    {ε : ℝ} (hε : 0 < ε) (hzero : ∀ p, ‖proj4 p‖ < ε → F p = 0) :
    ContDiff ℝ ∞ (ksDescend F) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases h0 : ‖proj3 x‖ < ε ^ 2
  · have hev : ksDescend F =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin (3 + d)) | ‖proj3 y‖ < ε ^ 2} := by
        simpa [proj3CLM_apply] using isOpen_lt ((proj3CLM d).continuous.norm) continuous_const
      filter_upwards [hopen.mem_nhds h0] with y hy
      dsimp only [ksDescend]
      split_ifs with hpos hneg
      · apply hzero; simp only [proj4_pair4d]
        have hsq : ‖ksSecPos (proj3 y)‖ ^ 2 < ε ^ 2 := by
          rw [← norm_ksMap, ksMap_ksSecPos hpos]; exact hy
        nlinarith [norm_nonneg (ksSecPos (proj3 y)), hε]
      · apply hzero; simp only [proj4_pair4d]
        have hsq : ‖ksSecNeg (proj3 y)‖ ^ 2 < ε ^ 2 := by
          rw [← norm_ksMap, ksMap_ksSecNeg hneg]; exact hy
        nlinarith [norm_nonneg (ksSecNeg (proj3 y)), hε]
      · rfl
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hpos_ne : proj3 x ≠ 0 := fun hx0 ↦ h0 (by simp [hx0, sq_pos_of_pos hε])
    have hr_pos : 0 < ‖proj3 x‖ := norm_pos_iff.mpr hpos_ne
    have hp3 : ContDiffAt ℝ ∞ (proj3 (d := d)) x :=
      (((proj3CLM d).contDiff (n := ∞)).contDiffAt (x := x)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (proj3CLM_apply y).symm)
    have hpY : ContDiffAt ℝ ∞ (projY (d := d)) x :=
      (((projYCLM d).contDiff (n := ∞)).contDiffAt (x := x)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (projYCLM_apply y).symm)
    by_cases hpos : 0 < ‖proj3 x‖ + proj3 x 2
    · have hcont : Continuous fun y : EuclideanSpace ℝ (Fin (3 + d)) ↦
          ‖proj3 y‖ + proj3 y 2 :=
        (((proj3CLM d).continuous.norm).add
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).continuous.comp
            (proj3CLM d).continuous)).congr (fun y ↦ by simp)
      have hopen : IsOpen
          {y : EuclideanSpace ℝ (Fin (3 + d)) | 0 < ‖proj3 y‖ + proj3 y 2} :=
        isOpen_lt continuous_const hcont
      have hev : ksDescend F =ᶠ[𝓝 x] fun y ↦ F (pair4d (ksSecPos (proj3 y)) (projY y)) :=
        Filter.eventually_of_mem (hopen.mem_nhds hpos) fun y hy ↦ by
          dsimp only [ksDescend]; exact ite_eq_left_iff.mpr fun h ↦ absurd hy h
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have h_pair : (fun y : EuclideanSpace ℝ (Fin (3 + d)) ↦
            F (pair4d (ksSecPos (proj3 y)) (projY y))) =
          fun y ↦ F (pair4dCLM d (ksSecPos (proj3 y), projY y)) := funext fun y ↦ rfl
      rw [h_pair]
      exact (hF.contDiffAt).comp x ((((pair4dCLM d).contDiff (n := ∞)).contDiffAt).comp _
        (((contDiffAt_ksSecPos hpos).comp x hp3).prodMk hpY))
    · have hneg : 0 < ‖proj3 x‖ - proj3 x 2 := by linarith
      have hcont : Continuous fun y : EuclideanSpace ℝ (Fin (3 + d)) ↦
          ‖proj3 y‖ - proj3 y 2 :=
        (((proj3CLM d).continuous.norm).sub
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).continuous.comp
            (proj3CLM d).continuous)).congr (fun y ↦ by simp)
      have hopen : IsOpen
          {y : EuclideanSpace ℝ (Fin (3 + d)) | 0 < ‖proj3 y‖ - proj3 y 2} :=
        isOpen_lt continuous_const hcont
      have hev : ksDescend F =ᶠ[𝓝 x] fun y ↦ F (pair4d (ksSecNeg (proj3 y)) (projY y)) := by
        filter_upwards [hopen.mem_nhds hneg] with y hy
        dsimp only [ksDescend]
        split_ifs with hp
        · obtain ⟨θ, hθ⟩ := (ksMap_eq_iff_exists_ksRot _ _).mp
            ((ksMap_ksSecPos hp).trans (ksMap_ksSecNeg hy).symm)
          rw [← hθ, ← ksLiftRot_pair4d, hrot]
        · rfl
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have h_pair : (fun y : EuclideanSpace ℝ (Fin (3 + d)) ↦
            F (pair4d (ksSecNeg (proj3 y)) (projY y))) =
          fun y ↦ F (pair4dCLM d (ksSecNeg (proj3 y), projY y)) := funext fun y ↦ rfl
      rw [h_pair]
      exact (hF.contDiffAt).comp x ((((pair4dCLM d).contDiff (n := ∞)).contDiffAt).comp _
        (((contDiffAt_ksSecNeg hneg).comp x hp3).prodMk hpY))

lemma tsupport_ksDescend_subset {d : ℕ} {F : EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hFc : HasCompactSupport F) (hrot : ∀ θ p, F (ksLiftRot θ p) = F p)
    (hzero : ∀ p, proj4 p = 0 → F p = 0)
    {U : Set (EuclideanSpace ℝ (Fin (3 + d)))} (hsub : ksLift '' tsupport F ⊆ U) :
    HasCompactSupport (ksDescend F) ∧ tsupport (ksDescend F) ⊆ U := by
  have hK : IsCompact (ksLift '' tsupport F) :=
    hFc.isCompact.image (contDiff_ksLift d).continuous
  have hsupp : Function.support (ksDescend F) ⊆ ksLift '' tsupport F := by
    intro x hx
    rw [Function.mem_support] at hx
    by_cases hx0 : proj3 x = 0
    · exfalso; apply hx; simp [ksDescend, hx0]
    · obtain ⟨z, hz⟩ := ksMap_surjective (proj3 x)
      let p := pair4d z (projY x)
      have hp : ksLift p = x := by simp [p, hz, pair3d_proj]
      rw [← hp, ksDescend_ksLift hrot hzero] at hx
      exact ⟨p, subset_tsupport F hx, hp⟩
  have hts : tsupport (ksDescend F) ⊆ ksLift '' tsupport F :=
    closure_minimal hsupp hK.isClosed
  exact ⟨HasCompactSupport.of_support_subset_isCompact hK hsupp, hts.trans hsub⟩

end KSAvgDescend

end CoulombEigenfunction
