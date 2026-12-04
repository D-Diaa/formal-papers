/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.HardyEigenfunction
public import PaperLib.Analysis.PDE.EllipticAnalytic.ConcentricH2
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Multiplication

/-!
# 3D-Singular Hardy Inequality and Scale-Invariant Caccioppoli Estimate

This module provides the isometric $\mathbb{R}^3 \times \mathbb{R}^d$ coordinate split on
`EuclideanSpace ℝ (Fin (3 + d))`, the 3D Hardy inequality in the first three coordinates, and a
scale-invariant concentric-ball $H^1$ Caccioppoli estimate for weak solutions of
$$-\Delta v + \left(\frac{c}{\|\mathrm{proj}_3 x\|} + W(x)\right) v = f.$$

These estimates underpin tangential Gevrey-1 regularity in
`PaperLib.Analysis.PDE.CoulombEigenfunction.PairCoalescence.TangentialAnalytic`.

## Main declarations

* `split3dEquiv`, `proj3`, `projY`, `pair3d`, `tangBasis`: isometric $\mathbb{R}^3 \times
  \mathbb{R}^d$ decomposition of `EuclideanSpace ℝ (Fin (3 + d))`.
* `hardy_ineq_euc3d`, `memLp_inv_norm_proj3_mul_w1p`: 3D Hardy inequality on
  $W^{1,2}(\mathbb{R}^{3+d})$ and local $L^2$ integrability of $v / \|\mathrm{proj}_3 x\|$.
* `exists_caccioppoli_coulomb_euc3d`: scale-invariant concentric-ball $H^1$ Caccioppoli inequality
  with singular potential $c / \|\mathrm{proj}_3 x\| + W$ and $L^2$ forcing $f$.
-/

public section

noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE
  TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Isometric $\mathbb{R}^3 \times \mathbb{R}^d$ Decomposition and 3D Hardy Inequality -/

section Split3d

/-- Linear isometric equivalence splitting `EuclideanSpace ℝ (Fin (3 + d))` into
`WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin d))`. -/
def split3dEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin (3 + d)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin d)) where
  toFun x := WithLp.toLp 2
    (WithLp.toLp 2 fun i : Fin 3 ↦ x (Fin.castAdd d i),
      WithLp.toLp 2 fun m : Fin d ↦ x (Fin.natAdd 3 m))
  invFun p := WithLp.toLp 2 fun i : Fin (3 + d) ↦
    Fin.addCases (fun a : Fin 3 ↦ (WithLp.ofLp p).1 a) (fun b : Fin d ↦ (WithLp.ofLp p).2 b) i
  map_add' _ _ := WithLp.ofLp_injective _ (Prod.ext rfl rfl)
  map_smul' _ _ := WithLp.ofLp_injective _ (Prod.ext rfl rfl)
  left_inv x := by
    ext i
    induction i using Fin.addCases with
    | left a => simp
    | right b => simp
  right_inv p := by
    refine WithLp.ofLp_injective _ (Prod.ext ?_ ?_)
    · ext a; simp
    · ext b; simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
    rfl

/-- First three coordinates $r \in \mathbb{R}^3$ of $x \in \mathbb{R}^{3+d}$. -/
def proj3 {d : ℕ} (x : EuclideanSpace ℝ (Fin (3 + d))) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.ofLp (split3dEquiv d x)).1

/-- Last $d$ tangential coordinates $y \in \mathbb{R}^d$ of $x \in \mathbb{R}^{3+d}$. -/
def projY {d : ℕ} (x : EuclideanSpace ℝ (Fin (3 + d))) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.ofLp (split3dEquiv d x)).2

/-- Inverse pairing $(r, y) \mapsto x \in \mathbb{R}^{3+d}$. -/
def pair3d {d : ℕ} (r : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (3 + d)) :=
  (split3dEquiv d).symm (WithLp.toLp 2 (r, y))

/-- The $m$-th tangential unit basis vector in `EuclideanSpace ℝ (Fin (3 + d))`. -/
def tangBasis {d : ℕ} (m : Fin d) : EuclideanSpace ℝ (Fin (3 + d)) :=
  EuclideanSpace.basisFun (Fin (3 + d)) ℝ (Fin.natAdd 3 m)

theorem tangBasis_def {d : ℕ} (m : Fin d) :
    tangBasis m = EuclideanSpace.basisFun (Fin (3 + d)) ℝ (Fin.natAdd 3 m) := by
  rw [tangBasis]

@[simp] theorem tangBasis_apply {d : ℕ} (m : Fin d) (i : Fin (3 + d)) :
    tangBasis m i = if i = Fin.natAdd 3 m then 1 else 0 := by
  rw [tangBasis_def, EuclideanSpace.basisFun_apply]
  simp

@[simp] theorem proj3_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin (3 + d))) (i : Fin 3) :
    proj3 x i = x (Fin.castAdd d i) := by rw [proj3, split3dEquiv]; rfl

@[simp] theorem projY_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin (3 + d))) (m : Fin d) :
    projY x m = x (Fin.natAdd 3 m) := by rw [projY, split3dEquiv]; rfl

@[simp] theorem proj3_pair3d {d : ℕ} (r : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin d)) :
    proj3 (pair3d r y) = r := by
  rw [proj3, pair3d, LinearIsometryEquiv.apply_symm_apply]

@[simp] theorem projY_pair3d {d : ℕ} (r : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin d)) :
    projY (pair3d r y) = y := by
  rw [projY, pair3d, LinearIsometryEquiv.apply_symm_apply]

@[simp] theorem pair3d_proj {d : ℕ} (x : EuclideanSpace ℝ (Fin (3 + d))) :
    pair3d (proj3 x) (projY x) = x := by
  exact (split3dEquiv d).symm_apply_apply x

theorem norm_pair3d_sq {d : ℕ} (r : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin d)) :
    ‖pair3d r y‖ ^ 2 = ‖r‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [pair3d, LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]; rfl

theorem norm_sq_eq_proj3_add_projY {d : ℕ} (x : EuclideanSpace ℝ (Fin (3 + d))) :
    ‖x‖ ^ 2 = ‖proj3 x‖ ^ 2 + ‖projY x‖ ^ 2 := by
  conv_lhs => rw [← pair3d_proj x]
  exact norm_pair3d_sq (proj3 x) (projY x)

theorem norm_proj3_le {d : ℕ} (x : EuclideanSpace ℝ (Fin (3 + d))) : ‖proj3 x‖ ≤ ‖x‖ := by
  nlinarith [norm_sq_eq_proj3_add_projY x, norm_nonneg (proj3 x), norm_nonneg x,
    sq_nonneg ‖projY x‖]

theorem norm_projY_le {d : ℕ} (x : EuclideanSpace ℝ (Fin (3 + d))) : ‖projY x‖ ≤ ‖x‖ := by
  nlinarith [norm_sq_eq_proj3_add_projY x, norm_nonneg (projY x), norm_nonneg x,
    sq_nonneg ‖proj3 x‖]

/-- Continuous linear map version of `proj3`. -/
def proj3CLM (d : ℕ) : EuclideanSpace ℝ (Fin (3 + d)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin d))).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap.comp
      (split3dEquiv d).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] theorem proj3CLM_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin (3 + d))) :
    proj3CLM d x = proj3 x := by rw [proj3CLM, proj3]; rfl

/-- Continuous linear equivalence between `ℝ^{3+d}` and `ℝ³ × ℝ^d`. -/
def split3dProdCLE (d : ℕ) :
    EuclideanSpace ℝ (Fin (3 + d)) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin d) :=
  (split3dEquiv d).toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin d)))

@[simp] theorem split3dProdCLE_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin (3 + d))) :
    split3dProdCLE d x = (proj3 x, projY x) := by rw [split3dProdCLE, proj3, projY]; rfl

@[simp] theorem split3dProdCLE_symm_apply {d : ℕ}
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin d)) :
    (split3dProdCLE d).symm p = pair3d p.1 p.2 := by rw [split3dProdCLE, pair3d]; rfl

theorem proj3_add_smul_tangBasis {d : ℕ} (x : EuclideanSpace ℝ (Fin (3 + d))) (t : ℝ) (m : Fin d) :
    proj3 (x + t • tangBasis m) = proj3 x := by
  ext i
  simp only [proj3_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    tangBasis, EuclideanSpace.basisFun_apply]
  have hne : Fin.castAdd d i ≠ Fin.natAdd 3 m := Fin.ne_of_val_ne (by simp; omega)
  simp [hne]

theorem measurePreserving_split3dEquiv (d : ℕ) :
    MeasurePreserving (split3dEquiv d) volume volume :=
  (split3dEquiv d).measurePreserving

theorem measurePreserving_split3dProdCLE (d : ℕ) :
    MeasurePreserving (split3dProdCLE d) volume (volume.prod volume) :=
  (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin d))).comp
    (measurePreserving_split3dEquiv d)

theorem volume_proj3_eq_zero (d : ℕ) :
    volume {x : EuclideanSpace ℝ (Fin (3 + d)) | proj3 x = 0} = 0 := by
  let L : EuclideanSpace ℝ (Fin (3 + d)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (proj3CLM d).toLinearMap
  have hne : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hmem : pair3d (EuclideanSpace.single 0 1) (0 : EuclideanSpace ℝ (Fin d)) ∈
        LinearMap.ker L := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    have h1 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = (0 : ℝ) := by
      have := congrFun (congrArg WithLp.ofLp hmem) 0
      simp [L, proj3CLM_apply] at this
    simp at h1
  have hset : {x : EuclideanSpace ℝ (Fin (3 + d)) | proj3 x = 0} = (LinearMap.ker L : Set _) := by
    ext x; simp [L]
  rw [hset]
  exact MeasureTheory.Measure.addHaar_submodule
    (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) (LinearMap.ker L) hne

theorem locallyIntegrable_inv_norm_proj3_sq (d : ℕ) :
    LocallyIntegrable
      (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦ (1 : ℝ) / ‖proj3 x‖ ^ 2) volume := by
  have h3 : LocallyIntegrable (fun r : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ) / ‖r‖ ^ 2) volume := by
    simpa using locallyIntegrable_inv_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 3))
  have hprod : LocallyIntegrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) / ‖p.1‖ ^ 2)
      (volume.prod volume) := by
    intro p
    obtain ⟨U, hU, hInt⟩ := h3 p.1
    have hmem : U ×ˢ ball p.2 1 ∈ 𝓝 p := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod hU (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    refine ⟨U ×ˢ ball p.2 1, hmem, ?_⟩
    rw [IntegrableOn, ← Measure.prod_restrict]
    have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
        (volume.restrict (ball p.2 1)) := by
      have : IsFiniteMeasure (volume.restrict (ball p.2 1)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      exact integrable_const (1 : ℝ)
    simpa using hInt.mul_prod h1
  let e := split3dProdCLE d
  have he_mp : MeasurePreserving e volume (volume.prod volume) := measurePreserving_split3dProdCLE d
  intro x
  obtain ⟨U, hU, hInt⟩ := hprod (e x)
  refine ⟨e ⁻¹' U, e.continuous.continuousAt.preimage_mem_nhds hU, ?_⟩
  exact (he_mp.integrableOn_comp_preimage e.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr
    hInt

private lemma hardy_ineq_euc3d_smooth {d : ℕ} {φ : EuclideanSpace ℝ (Fin (3 + d)) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x ↦ (φ x) ^ 2 / ‖proj3 x‖ ^ 2) volume ∧
      ∫ x, (φ x) ^ 2 / ‖proj3 x‖ ^ 2 ≤ 4 * ∫ x, ‖∇ φ x‖ ^ 2 := by
  have hφsq_cs : HasCompactSupport (fun x ↦ (φ x) ^ 2) :=
    hφc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)
  have hint : Integrable (fun x ↦ (φ x) ^ 2 / ‖proj3 x‖ ^ 2) volume := by
    have h := (locallyIntegrable_inv_norm_proj3_sq d).integrable_smul_left_of_hasCompactSupport
      (show Continuous (fun x ↦ (φ x) ^ 2) from hφ.continuous.pow 2) hφsq_cs
    exact h.congr (ae_of_all _ fun _ ↦ by simp [div_eq_mul_inv])
  refine ⟨hint, ?_⟩
  let e := (split3dProdCLE d).toHomeomorph.toMeasurableEquiv
  have he_mp : MeasurePreserving e volume (volume.prod volume) := measurePreserving_split3dProdCLE d
  have he_symm_mp : MeasurePreserving e.symm (volume.prod volume) volume := he_mp.symm
  have hint_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin d) ↦
        (φ (pair3d p.1 p.2)) ^ 2 / ‖p.1‖ ^ 2) (volume.prod volume) := by
    have h1 := (he_symm_mp.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
    exact h1.congr (ae_of_all _ fun p ↦ by simp [e])
  have hgrad_int : Integrable (fun x ↦ ‖∇ φ x‖ ^ 2) volume :=
    Continuous.integrable_of_hasCompactSupport (f := fun x ↦ ‖∇ φ x‖ ^ 2)
      ((hφ.continuous_gradient one_ne_zero).norm.pow 2)
      (hφc.gradient.comp_left (g := fun v ↦ ‖v‖ ^ 2) (by simp))
  have hgrad_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin d) ↦
        ‖∇ φ (pair3d p.1 p.2)‖ ^ 2) (volume.prod volume) :=
    (he_symm_mp.integrable_comp_emb e.symm.measurableEmbedding).mpr hgrad_int
  have hL : ∫ x, (φ x) ^ 2 / ‖proj3 x‖ ^ 2 =
      ∫ y : EuclideanSpace ℝ (Fin d), ∫ r : EuclideanSpace ℝ (Fin 3),
        (φ (pair3d r y)) ^ 2 / ‖r‖ ^ 2 := by
    rw [← he_symm_mp.integral_comp' (f := e.symm)]
    exact (integral_congr_ae (ae_of_all _ fun p ↦ by simp [e])).trans
      (integral_prod_symm _ hint_prod)
  have hR : ∫ x, ‖∇ φ x‖ ^ 2 =
      ∫ y : EuclideanSpace ℝ (Fin d), ∫ r : EuclideanSpace ℝ (Fin 3),
        ‖∇ φ (pair3d r y)‖ ^ 2 := by
    rw [← he_symm_mp.integral_comp' (f := e.symm)]
    exact (integral_congr_ae (ae_of_all _ fun p ↦ by simp [e])).trans
      (integral_prod_symm _ hgrad_prod)
  rw [hL, hR, ← integral_const_mul]
  refine integral_mono hint_prod.integral_prod_right
    (hgrad_prod.integral_prod_right.const_mul 4) fun y ↦ ?_
  let ins : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin (3 + d)) :=
    (split3dProdCLE d).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin d)))
  have hins_apply : ∀ r, ins r = pair3d r 0 := fun _ ↦ rfl
  have hins_norm : ‖ins‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by
    rw [hins_apply, one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_pair3d_sq]; simp
  have hpair_eq : ∀ r, pair3d r y = ins r + pair3d 0 y := fun r ↦ by
    rw [hins_apply]
    change (split3dProdCLE d).symm (r, y) = (split3dProdCLE d).symm (r, 0) +
      (split3dProdCLE d).symm (0, y)
    rw [← map_add]; congr 1; ext <;> simp
  have hslice_cd : ContDiff ℝ 1 (fun r ↦ φ (pair3d r y)) := by
    have : (fun r ↦ φ (pair3d r y)) = fun r ↦ φ (ins r + pair3d 0 y) :=
      funext fun r ↦ by rw [hpair_eq]
    rw [this]
    exact hφ.comp (ins.contDiff.add contDiff_const)
  have hslice_cs : HasCompactSupport (fun r ↦ φ (pair3d r y)) := by
    obtain ⟨R, hR⟩ := hφc.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (3 + d)))
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (max R 0)) ?_
    intro r hr
    rw [mem_closedBall_zero_iff]
    have hmem : pair3d r y ∈ tsupport φ := subset_tsupport φ hr
    have hle : ‖pair3d r y‖ ≤ R := by simpa using hR hmem
    have hrle : ‖r‖ ≤ ‖pair3d r y‖ := by simpa using norm_proj3_le (pair3d r y)
    exact hrle.trans (hle.trans (le_max_left R 0))
  have h3d := hardy_ineq_three hslice_cd hslice_cs
  simp only [Real.norm_eq_abs, sq_abs] at h3d
  have hpt : ∀ r, ‖fderiv ℝ (fun r' ↦ φ (pair3d r' y)) r‖ ^ 2 ≤ ‖∇ φ (pair3d r y)‖ ^ 2 := fun r ↦ by
    have hfd : HasFDerivAt (fun r' ↦ φ (pair3d r' y))
        ((fderiv ℝ φ (pair3d r y)).comp ins) r := by
      have heq : (fun r' ↦ φ (pair3d r' y)) = fun r' ↦ φ (ins r' + pair3d 0 y) :=
        funext fun r' ↦ by rw [hpair_eq]
      rw [heq]
      have h1 : HasFDerivAt φ (fderiv ℝ φ (pair3d r y)) (ins r + pair3d 0 y) := by
        rw [← hpair_eq r]
        exact ((hφ.differentiable one_ne_zero) (pair3d r y)).hasFDerivAt
      exact h1.comp r (ins.hasFDerivAt.add_const (pair3d 0 y))
    rw [hfd.fderiv]
    have h1 : ‖(fderiv ℝ φ (pair3d r y)).comp ins‖ ≤ ‖∇ φ (pair3d r y)‖ := by
      calc ‖(fderiv ℝ φ (pair3d r y)).comp ins‖
          ≤ ‖fderiv ℝ φ (pair3d r y)‖ * ‖ins‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ φ (pair3d r y)‖ * 1 := mul_le_mul_of_nonneg_left hins_norm (norm_nonneg _)
        _ = ‖∇ φ (pair3d r y)‖ := by
            rw [mul_one, _root_.gradient, LinearIsometryEquiv.norm_map]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hfd_int : Integrable (fun r ↦ ‖fderiv ℝ (fun r' ↦ φ (pair3d r' y)) r‖ ^ 2) volume :=
    Continuous.integrable_of_hasCompactSupport
      (f := fun r ↦ ‖fderiv ℝ (fun r' ↦ φ (pair3d r' y)) r‖ ^ 2)
      ((hslice_cd.continuous_fderiv one_ne_zero).norm.pow 2)
      ((hslice_cs.fderiv ℝ).comp_left (g := fun L ↦ ‖L‖ ^ 2) (by simp))
  have hgrad_slice_int : Integrable (fun r ↦ ‖∇ φ (pair3d r y)‖ ^ 2) volume := by
    have hcont : Continuous (fun r ↦ ‖∇ φ (pair3d r y)‖ ^ 2) :=
      ((hφ.continuous_gradient one_ne_zero).comp
        (by
          have : (fun r ↦ pair3d r y) = fun r ↦ ins r + pair3d 0 y := funext hpair_eq
          rw [this]; exact ins.continuous.add continuous_const)).norm.pow 2
    refine hcont.integrable_of_hasCompactSupport ?_
    obtain ⟨R, hR⟩ := hφc.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (3 + d)))
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (max R 0)) ?_
    intro r hr
    rw [mem_closedBall_zero_iff]
    have hmem : pair3d r y ∈ tsupport φ := by
      by_contra hnot
      have h0 : ∇ φ (pair3d r y) = 0 := by
        rw [_root_.gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero]
      simp [h0] at hr
    have hle : ‖pair3d r y‖ ≤ R := by simpa using hR hmem
    have hrle : ‖r‖ ≤ ‖pair3d r y‖ := by simpa using norm_proj3_le (pair3d r y)
    exact hrle.trans (hle.trans (le_max_left R 0))
  exact h3d.trans (mul_le_mul_of_nonneg_left (integral_mono hfd_int hgrad_slice_int hpt)
    (by norm_num))

/-- **Three-dimensional Hardy inequality on $W^{1,2}(\mathbb{R}^{3+d})$:**
$\int u(x)^2 / \|\mathrm{proj}_3(x)\|^2 \, dx \le 4 \int \|\nabla u(x)\|^2 \, dx$. -/
theorem hardy_ineq_euc3d {d : ℕ}
    (u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) ⊤ 2) :
    Integrable (fun x ↦ (W1p.value u x) ^ 2 / ‖proj3 x‖ ^ 2) volume ∧
      ∫ x, (W1p.value u x) ^ 2 / ‖proj3 x‖ ^ 2 ≤ 4 * ∫ x, ‖W1p.gradient u x‖ ^ 2 := by
  have hd := W1p.denseRange_ofTestFunctionₗ_top
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin (3 + d))))) (p := 2) (by simp)
  obtain ⟨φ, hφ⟩ := mem_closure_iff_seq_limit.mp (hd u)
  have hφ_lim : ∃ ψ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (3 + d)))), ℝ),
      Tendsto (fun n ↦ W1p.ofTestFunctionₗ volume ⊤ 2 (ψ n)) atTop (𝓝 u) := by
    have : ∀ n, φ n ∈ range (W1p.ofTestFunctionₗ
        (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) ⊤ 2) := fun n ↦ hφ.1 n
    choose ψ hψ using this
    exact ⟨ψ, by simp_rw [hψ]; exact hφ.2⟩
  rcases hφ_lim with ⟨ψ, hψ⟩
  have hval := (W1p.tendsto_iff_value_gradient.mp hψ).1
  have hgrad := (W1p.tendsto_iff_value_gradient.mp hψ).2
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hval).exists_seq_tendsto_ae
  have hns_univ : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))),
      Tendsto (fun k ↦ W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 (ψ (ns k))) x)
        atTop (𝓝 (W1p.value u x)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hns_ae
  have hψ_ae : ∀ k, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))),
      W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 (ψ (ns k))) x = ψ (ns k) x :=
    fun k ↦ W1p.value_ofTestFunctionₗ_top_ae (p := 2) (ψ (ns k))
  let w : EuclideanSpace ℝ (Fin (3 + d)) → ℝ := fun x ↦ 1 / ‖proj3 x‖ ^ 2
  have hw_meas : Measurable w := by
    change Measurable (fun x ↦ (1 : ℝ) / ‖proj3CLM d x‖ ^ 2); fun_prop
  have hw_nn : ∀ x, 0 ≤ w x := fun _ ↦ by positivity
  have hae_lim : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))),
      Tendsto (fun k ↦ (ψ (ns k) x) ^ 2 * w x) atTop (𝓝 ((W1p.value u x) ^ 2 * w x)) := by
    filter_upwards [hns_univ, ae_all_iff.mpr hψ_ae] with x hx hval_eq
    exact ((hx.congr fun k ↦ hval_eq k).pow 2).mul tendsto_const_nhds
  let F : ℕ → EuclideanSpace ℝ (Fin (3 + d)) → ℝ≥0∞ :=
    fun k x ↦ ENNReal.ofReal ((ψ (ns k) x) ^ 2 * w x)
  have hF_meas : ∀ k, AEMeasurable (F k) volume := fun k ↦
    (((ψ (ns k)).continuous.pow 2).measurable.mul hw_meas).ennreal_ofReal.aemeasurable
  have hl_le : ∫⁻ x, ENNReal.ofReal ((W1p.value u x) ^ 2 * w x) ≤
      liminf (fun k ↦ ∫⁻ x, F k x) atTop :=
    (lintegral_mono_ae <| hae_lim.mono fun x hx ↦
      le_of_eq (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq.symm).trans
      (lintegral_liminf_le' (u := atTop) hF_meas)
  have hgrad_lim : Tendsto (fun k ↦ 4 * ∫ x, ‖∇ (ψ (ns k) : _ → ℝ) x‖ ^ 2) atTop
      (𝓝 (4 * ∫ x, ‖W1p.gradient u x‖ ^ 2)) := by
    have hg_norm : Tendsto (fun k ↦
        ‖W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 (ψ (ns k)))‖ ^ 2)
        atTop (𝓝 (‖W1p.gradient u‖ ^ 2)) :=
      ((continuous_norm.tendsto _).comp (hgrad.comp hns_mono.tendsto_atTop)).pow 2
    simp_rw [W1p.norm_gradient_ofTestFunctionₗ_top_sq] at hg_norm
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq] at hg_norm
    simp only [Opens.coe_top, Measure.restrict_univ] at hg_norm
    have hnorm_eq : ∀ k, ∫ x, ‖fderiv ℝ (ψ (ns k) : _ → ℝ) x‖ ^ 2 =
        ∫ x, ‖∇ (ψ (ns k) : _ → ℝ) x‖ ^ 2 := fun k ↦
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [← TauCeti.norm_gradient_eq_norm_fderiv])
    simp_rw [hnorm_eq] at hg_norm
    exact hg_norm.const_mul 4
  have hF_bound : ∀ k, ∫⁻ x, F k x ≤
      ENNReal.ofReal (4 * ∫ x, ‖∇ (ψ (ns k) : _ → ℝ) x‖ ^ 2) := fun k ↦ by
    obtain ⟨hint_k, hle_k⟩ := hardy_ineq_euc3d_smooth ((ψ (ns k)).contDiff.of_le (by simp))
      (ψ (ns k)).hasCompactSupport
    have hint_k' : Integrable (fun x ↦ (ψ (ns k) x) ^ 2 * w x) volume := by
      simpa only [w, mul_one_div] using hint_k
    have hle_k' : ∫ x, (ψ (ns k) x) ^ 2 * w x ≤ 4 * ∫ x, ‖∇ (ψ (ns k) : _ → ℝ) x‖ ^ 2 := by
      simpa only [w, mul_one_div] using hle_k
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k'
      (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (hw_nn x))]
    exact ENNReal.ofReal_le_ofReal hle_k'
  have hfinal_enn : ∫⁻ x, ENNReal.ofReal ((W1p.value u x) ^ 2 * w x) ≤
      ENNReal.ofReal (4 * ∫ x, ‖W1p.gradient u x‖ ^ 2) :=
    hl_le.trans ((liminf_le_liminf (Eventually.of_forall hF_bound)).trans_eq
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hgrad_lim).liminf_eq)
  have hf_nn : ∀ x, 0 ≤ (W1p.value u x) ^ 2 * w x := fun x ↦ mul_nonneg (sq_nonneg _) (hw_nn x)
  have hint_u : Integrable (fun x ↦ (W1p.value u x) ^ 2 * w x) volume := by
    refine ⟨(((W1p.memLp_value u).aestronglyMeasurable).pow 2).mul
      hw_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn)]
    exact lt_of_le_of_lt hfinal_enn ENNReal.ofReal_lt_top
  have hle_u : ∫ x, (W1p.value u x) ^ 2 * w x ≤ 4 * ∫ x, ‖W1p.gradient u x‖ ^ 2 := by
    have hgrad_nn : 0 ≤ 4 * ∫ x, ‖W1p.gradient u x‖ ^ 2 :=
      mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_u (ae_of_all _ hf_nn)] at hfinal_enn
    exact (ENNReal.ofReal_le_ofReal_iff hgrad_nn).mp hfinal_enn
  simpa only [w, mul_one_div] using And.intro hint_u hle_u

/-- Local $L^2$ integrability of `u / ‖proj3 x‖` on any relatively compact open subset `V ⋐ Ω`
for `u ∈ W^{1,2}(Ω)`. -/
theorem memLp_inv_norm_proj3_mul_w1p {d : ℕ}
    {Omega V : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    (hV_cp : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin (3 + d))))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ (Fin (3 + d)))) ⊆ Omega)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Omega 2) :
    MemLp (fun x ↦ W1p.value u x / ‖proj3 x‖) 2 (volume.restrict (V : Set _)) := by
  obtain ⟨w, hw_val, -⟩ := W1p.exists_top_value_gradient_ae_eq_on_of_isCompact (by simp) u hV_cp hVΩ
  have hh := (hardy_ineq_euc3d w).1
  have hmeas : AEStronglyMeasurable (fun x ↦ W1p.value w x / ‖proj3 x‖) volume := by
    have hinv : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦ ‖proj3 x‖⁻¹)
        volume := by
      have hm : Measurable (fun x : EuclideanSpace ℝ (Fin (3 + d)) ↦ ‖proj3CLM d x‖⁻¹) := by
        fun_prop
      exact hm.aestronglyMeasurable
    exact ((W1p.memLp_value w).aestronglyMeasurable.mul hinv).congr
      (ae_of_all _ fun _ ↦ (div_eq_mul_inv _ _).symm)
  have hw_lp : MemLp (fun x ↦ W1p.value w x / ‖proj3 x‖) 2 volume := by
    rw [memLp_two_iff_integrable_sq hmeas]
    exact hh.congr (ae_of_all _ fun x ↦ by dsimp only; rw [div_pow])
  refine (hw_lp.restrict (V : Set _)).ae_eq ?_
  filter_upwards [ae_restrict_of_ae hw_val, ae_restrict_mem V.isOpen.measurableSet] with x hx hxV
  rw [hx (subset_closure hxV)]

end Split3d

/-! ### Scale-Invariant Concentric-Ball $H^1$ Caccioppoli Estimate -/

section Caccioppoli

private lemma caccioppoli_rhs_pointwise {c M_W ρ χv vx fx wx nr : ℝ}
    (hρ : 0 < ρ) (hχ0 : 0 ≤ χv) (hχ1 : χv ≤ 1) (hW : |wx| ≤ max M_W 0) :
    (fx - (c / nr + wx) * vx) * (χv ^ 2 * vx) ≤
      (1 / 32 : ℝ) * (χv ^ 2 * vx ^ 2 / nr ^ 2) +
        (8 * c ^ 2 + max M_W 0 + (2 * ρ ^ 2)⁻¹) * vx ^ 2 +
        (ρ ^ 2 / 2) * fx ^ 2 := by
  have hχ2_le1 : χv ^ 2 ≤ 1 := by nlinarith
  have hχ2_nn : 0 ≤ χv ^ 2 := sq_nonneg _
  have hχ4_le1 : χv ^ 2 * χv ^ 2 ≤ 1 := by nlinarith
  have hf_term : fx * (χv ^ 2 * vx) ≤ (ρ ^ 2 / 2) * fx ^ 2 + (2 * ρ ^ 2)⁻¹ * vx ^ 2 := by
    have hρ2 : (2 * ρ ^ 2)⁻¹ = (ρ⁻¹) ^ 2 / 2 := by field_simp [hρ.ne']
    rw [hρ2]
    have h1 : 0 ≤ (ρ * fx - ρ⁻¹ * (χv ^ 2 * vx)) ^ 2 := sq_nonneg _
    have hρinv : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ.ne'
    have h3 : fx * (χv ^ 2 * vx) ≤ (ρ ^ 2 / 2) * fx ^ 2 + ((ρ⁻¹) ^ 2 / 2) * (χv ^ 2 * vx) ^ 2 := by
      have hexp : (ρ * fx - ρ⁻¹ * (χv ^ 2 * vx)) ^ 2 =
          ρ ^ 2 * fx ^ 2 - 2 * (ρ * ρ⁻¹) * (fx * (χv ^ 2 * vx)) +
            (ρ⁻¹) ^ 2 * (χv ^ 2 * vx) ^ 2 := by ring
      rw [hρinv] at hexp
      linarith
    have h4 : (χv ^ 2 * vx) ^ 2 ≤ vx ^ 2 := by
      have : (χv ^ 2 * vx) ^ 2 = (χv ^ 2 * χv ^ 2) * vx ^ 2 := by ring
      rw [this]
      exact mul_le_of_le_one_left (sq_nonneg _) hχ4_le1
    have hpos : 0 ≤ (ρ⁻¹) ^ 2 / 2 := by positivity
    nlinarith
  have hW_term : -(wx * vx * (χv ^ 2 * vx)) ≤ max M_W 0 * vx ^ 2 := by
    have h1 : -wx ≤ max M_W 0 := (neg_le_abs _).trans hW
    have h2 : 0 ≤ χv ^ 2 * vx ^ 2 := by positivity
    have h3 : χv ^ 2 * vx ^ 2 ≤ vx ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hχ2_le1
    have h4 : -(wx * vx * (χv ^ 2 * vx)) = (-wx) * (χv ^ 2 * vx ^ 2) := by ring
    have hM0 : 0 ≤ max M_W 0 := le_max_right _ _
    rw [h4]
    exact (mul_le_mul_of_nonneg_right h1 h2).trans (mul_le_mul_of_nonneg_left h3 hM0)
  have hc_term : -(c / nr * vx * (χv ^ 2 * vx)) ≤
      (1 / 32 : ℝ) * (χv ^ 2 * vx ^ 2 / nr ^ 2) + 8 * c ^ 2 * vx ^ 2 := by
    by_cases hr0 : nr = 0
    · simp only [hr0, div_zero, zero_mul, neg_zero, zero_pow two_ne_zero, mul_zero, zero_add]
      positivity
    · have hsq : 0 ≤ (χv * vx / (4 * √2 * nr) + 2 * √2 * c * (χv * vx)) ^ 2 := sq_nonneg _
      have hs2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hexp : (χv * vx / (4 * √2 * nr) + 2 * √2 * c * (χv * vx)) ^ 2 =
          (1 / 32 : ℝ) * (χv ^ 2 * vx ^ 2 / nr ^ 2) +
            c / nr * vx * (χv ^ 2 * vx) + 8 * c ^ 2 * (χv ^ 2 * vx ^ 2) := by
        have hs2_ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        field_simp [hr0, hs2_ne]
        rw [hs2]; ring
      have hχv : χv ^ 2 * vx ^ 2 ≤ vx ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hχ2_le1
      have h8c : 0 ≤ 8 * c ^ 2 := by positivity
      nlinarith
  have hsplit : (fx - (c / nr + wx) * vx) * (χv ^ 2 * vx) =
      fx * (χv ^ 2 * vx) - c / nr * vx * (χv ^ 2 * vx) - wx * vx * (χv ^ 2 * vx) := by ring
  linarith

private lemma energyFormH1_restrictL_ofTestFunctionₗ {d : ℕ}
    {Omega B : Opens (EuclideanSpace ℝ (Fin (3 + d)))} (hBΩ : B ≤ Omega)
    (v : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Omega 2) (φ : 𝓓(B, ℝ)) :
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin (3 + d)) (Fin (3 + d)) ℝ)) 0 0
        (W1p.restrictL hBΩ v) (W1p.ofTestFunctionₗ volume B 2 φ) =
      ∫ x in B, ⟪W1p.gradient v x, ∇ (φ : _ → ℝ) x⟫_ℝ := by
  rw [energyFormH1_zero_zero_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_restrictL_ae hBΩ v,
    gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hvx hφx
  rw [W1p.gradient_ofTestFunctionₗ, hφx, hvx, matrixBilinearForm_one_apply]
  simpa only [star_trivial] using (EuclideanSpace.inner_eq_star_dotProduct (𝕜 := ℝ)
    (W1p.gradient v x) (∇ (φ : _ → ℝ) x)).symm

private lemma setIntegral_mul_testFunction_extend {d : ℕ}
    {Omega B : Opens (EuclideanSpace ℝ (Fin (3 + d)))} (hBΩ : B ≤ Omega)
    (φ : 𝓓(B, ℝ)) (h : EuclideanSpace ℝ (Fin (3 + d)) → ℝ) :
    let φΩ : 𝓓(Omega, ℝ) :=
      ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans (SetLike.coe_subset_coe.mpr hBΩ)⟩
    ∫ x in Omega, h x * φΩ x = ∫ x in B, h x * φ x := by
  intro φΩ
  rw [← integral_indicator Omega.isOpen.measurableSet, ← integral_indicator B.isOpen.measurableSet]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hxB : x ∈ (B : Set _)
  · simp [indicator_of_mem hxB, indicator_of_mem (hBΩ hxB), φΩ]
  · have hxφ : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxB (φ.tsupport_subset hm)
    by_cases hxO : x ∈ (Omega : Set _)
    · simp [indicator_of_mem hxO, indicator_of_notMem hxB, φΩ, hxφ]
    · simp [indicator_of_notMem hxO, indicator_of_notMem hxB]

private lemma setIntegral_inner_grad_testFunction_extend {d : ℕ}
    {Omega B : Opens (EuclideanSpace ℝ (Fin (3 + d)))} (hBΩ : B ≤ Omega)
    (g : EuclideanSpace ℝ (Fin (3 + d)) → EuclideanSpace ℝ (Fin (3 + d))) (φ : 𝓓(B, ℝ)) :
    let φΩ : 𝓓(Omega, ℝ) :=
      ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans (SetLike.coe_subset_coe.mpr hBΩ)⟩
    ∫ x in Omega, ⟪g x, ∇ (φΩ : _ → ℝ) x⟫_ℝ = ∫ x in B, ⟪g x, ∇ (φ : _ → ℝ) x⟫_ℝ := by
  intro φΩ
  rw [← integral_indicator Omega.isOpen.measurableSet, ← integral_indicator B.isOpen.measurableSet]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hxB : x ∈ (B : Set _)
  · rw [indicator_of_mem hxB, indicator_of_mem (hBΩ hxB)]; rfl
  · have hxφ : x ∉ tsupport (φ : _ → ℝ) := fun hm ↦ hxB (φ.tsupport_subset hm)
    have h0 : ∇ (φΩ : _ → ℝ) x = 0 := by
      change ∇ (φ : _ → ℝ) x = 0
      rw [_root_.gradient, fderiv_of_notMem_tsupport ℝ hxφ, map_zero]
    by_cases hxO : x ∈ (Omega : Set _)
    · rw [indicator_of_mem hxO, indicator_of_notMem hxB, h0, inner_zero_right]
    · rw [indicator_of_notMem hxO, indicator_of_notMem hxB]

/-- Restrict a weak solution of `-Δ v + (c / ‖proj3 x‖ + W) v = f` on `Omega` to a relatively
compact open subset `B ⋐ Omega`, upgrading the test space from `𝓓(Omega, ℝ)` to `W^{1,2}_0(B)`. -/
theorem energyFormH1_restrict_coulomb_w1p0 {d : ℕ} {c M_W : ℝ}
    {Omega B : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    (hBΩ : B ≤ Omega) (hcpB : IsCompact (closure (B : Set (EuclideanSpace ℝ (Fin (3 + d))))))
    (hclB : closure (B : Set (EuclideanSpace ℝ (Fin (3 + d)))) ⊆ Omega)
    {W f : EuclideanSpace ℝ (Fin (3 + d)) → ℝ}
    (hW_cont : ContinuousOn W (B : Set _)) (hW_bdd : ∀ x ∈ (B : Set _), |W x| ≤ M_W)
    (hf_lp : MemLp f 2 (volume.restrict (B : Set _)))
    {v : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Omega 2}
    (hv : ∀ φ : 𝓓(Omega, ℝ),
      (∫ x in Omega, ⟪W1p.gradient v x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
        (∫ x in Omega, (c / ‖proj3 x‖ + W x) * W1p.value v x * φ x) =
        ∫ x in Omega, f x * φ x) :
    MemLp (fun x ↦ f x - (c / ‖proj3 x‖ + W x) * W1p.value v x) 2 (volume.restrict (B : Set _)) ∧
      ∀ w : W1p0 volume B 2,
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin (3 + d)) (Fin (3 + d)) ℝ)) 0 0
            (W1p.restrictL hBΩ v) (w : W1p volume B 2) =
          ∫ x in B, (f x - (c / ‖proj3 x‖ + W x) * W1p.value v x) *
            W1p.value (w : W1p volume B 2) x := by
  let g : EuclideanSpace ℝ (Fin (3 + d)) → ℝ :=
    fun x ↦ f x - (c / ‖proj3 x‖ + W x) * W1p.value v x
  have hv_hardy : MemLp (fun x ↦ W1p.value v x / ‖proj3 x‖) 2 (volume.restrict (B : Set _)) :=
    memLp_inv_norm_proj3_mul_w1p hcpB hclB v
  have hv_lp : MemLp (W1p.value v : _ → ℝ) 2 (volume.restrict (B : Set _)) :=
    (Lp.memLp (W1p.value v)).mono_measure
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hBΩ) le_rfl)
  have hW_mem : MemLp (fun x ↦ W x * W1p.value v x) 2 (volume.restrict (B : Set _)) := by
    refine hv_lp.of_le_mul (c := max M_W 0)
      ((hW_cont.aestronglyMeasurable B.isOpen.measurableSet).mul hv_lp.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem B.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hW_bdd x hx).trans (le_max_left _ _)) (abs_nonneg _)
  have hg_mem : MemLp g 2 (volume.restrict (B : Set _)) := by
    refine (hf_lp.sub ((hv_hardy.const_mul c).add hW_mem)).ae_eq (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.sub_apply, Pi.add_apply, g]; ring
  have hvB_test : ∀ φ : 𝓓(B, ℝ),
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin (3 + d)) (Fin (3 + d)) ℝ)) 0 0
          (W1p.restrictL hBΩ v) (W1p.ofTestFunctionₗ volume B 2 φ) =
        ∫ x in B, g x * φ x := fun φ ↦ by
    let φΩ : 𝓓(Omega, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport,
      φ.tsupport_subset.trans (SetLike.coe_subset_coe.mpr hBΩ)⟩
    have hgrad_eq := energyFormH1_restrictL_ofTestFunctionₗ hBΩ v φ
    have hEq := hv φΩ
    rw [setIntegral_inner_grad_testFunction_extend hBΩ (W1p.gradient v) φ,
      setIntegral_mul_testFunction_extend hBΩ φ (fun x ↦ (c / ‖proj3 x‖ + W x) * W1p.value v x),
      setIntegral_mul_testFunction_extend hBΩ φ f] at hEq
    have hφ_lp : MemLp (φ : _ → ℝ) 2 (volume.restrict (B : Set _)) :=
      (φ.contDiff.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport).restrict _
    have hI1 : Integrable (fun x ↦ f x * φ x) (volume.restrict (B : Set _)) :=
      hf_lp.integrable_mul hφ_lp
    have hI2 : Integrable (fun x ↦ (c / ‖proj3 x‖ + W x) * W1p.value v x * φ x)
        (volume.restrict (B : Set _)) := by
      have hcw : MemLp (fun x ↦ (c / ‖proj3 x‖ + W x) * W1p.value v x) 2
          (volume.restrict (B : Set _)) :=
        ((hv_hardy.const_mul c).add hW_mem).ae_eq (ae_of_all _ fun _ ↦ by
          dsimp only [Pi.add_apply]; ring)
      exact hcw.integrable_mul hφ_lp
    have hsub_int : ∫ x in B, g x * φ x =
        (∫ x in B, f x * φ x) - ∫ x in B, (c / ‖proj3 x‖ + W x) * W1p.value v x * φ x := by
      rw [← integral_sub hI1 hI2]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [g, Pi.sub_apply]; ring)
    rw [hgrad_eq, hsub_int, ← hEq]; ring
  have hfinB : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (3 + d))))) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hcpB.measure_lt_top⟩
  refine ⟨hg_mem, fun w ↦ ?_⟩
  have h := forall_energyFormH1_restrictL_eq_setIntegral (le_refl B)
    (memLp_const _) hvB_test hg_mem w
  rwa [W1p.restrictL_self] at h

private lemma caccioppoli_cutoff_energy_hardy {d : ℕ}
    {Omega B : Opens (EuclideanSpace ℝ (Fin (3 + d)))} (hBΩ : B ≤ Omega)
    {v : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Omega 2}
    {g χ : EuclideanSpace ℝ (Fin (3 + d)) → ℝ} {K : ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχ_grad : ∀ x, ‖∇ χ x‖ ≤ K) (hχ_cs : HasCompactSupport χ)
    (hχ_in_B : tsupport χ ⊆ (B : Set _))
    (hg_mem : MemLp g 2 (volume.restrict (B : Set _)))
    (hvB_w1p0 : ∀ w : W1p0 volume B 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin (3 + d)) (Fin (3 + d)) ℝ)) 0 0
          (W1p.restrictL hBΩ v) (w : W1p volume B 2) =
        ∫ x in B, g x * W1p.value (w : W1p volume B 2) x) :
    Integrable (fun x ↦ (χ x) ^ 2 * ‖W1p.gradient v x‖ ^ 2) (volume.restrict (B : Set _)) ∧
      Integrable (fun x ↦ ‖∇ χ x‖ ^ 2 * (W1p.value v x) ^ 2) (volume.restrict (B : Set _)) ∧
      Integrable (fun x ↦ (χ x) ^ 2 * (W1p.value v x) ^ 2 / ‖proj3 x‖ ^ 2)
        (volume.restrict (B : Set _)) ∧
      Integrable (fun x ↦ g x * ((χ x) ^ 2 * W1p.value v x)) (volume.restrict (B : Set _)) ∧
      (3 / 4 : ℝ) * (∫ x in B, (χ x) ^ 2 * ‖W1p.gradient v x‖ ^ 2) ≤
        (∫ x in B, g x * ((χ x) ^ 2 * W1p.value v x)) +
          4 * ∫ x in B, ‖∇ χ x‖ ^ 2 * (W1p.value v x) ^ 2 ∧
      ∫ x in B, (χ x) ^ 2 * (W1p.value v x) ^ 2 / ‖proj3 x‖ ^ 2 ≤
        8 * (∫ x in B, (χ x) ^ 2 * ‖W1p.gradient v x‖ ^ 2) +
          8 * ∫ x in B, ‖∇ χ x‖ ^ 2 * (W1p.value v x) ^ 2 := by
  have hχ_bdd : ∀ x, |χ x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (hχ_01 x).1]; exact (hχ_01 x).2
  let Mχ : ℝ := max 1 K
  have hMχ : 0 ≤ Mχ := le_trans zero_le_one (le_max_left _ _)
  have hχ_M : ∀ x ∈ (B : Set _), |χ x| ≤ Mχ := fun x _ ↦ (hχ_bdd x).trans (le_max_left _ _)
  have hχ_gM : ∀ x ∈ (B : Set _), ‖∇ χ x‖ ≤ Mχ := fun x _ ↦
    (hχ_grad x).trans (le_max_right _ _)
  have hχ2_cd : ContDiff ℝ ∞ (fun x ↦ (χ x) ^ 2) := hχ_cd.pow 2
  have hχ2_grad : ∀ x, ∇ (fun y ↦ (χ y) ^ 2) x = (2 * χ x) • ∇ χ x := fun x ↦ by
    have hfd : HasFDerivAt (fun y ↦ (χ y) ^ 2) ((2 * χ x) • fderiv ℝ χ x) x := by
      simpa [pow_one, mul_comm] using
        ((hχ_cd.differentiable (by simp) x).hasFDerivAt).pow 2
    rw [_root_.gradient, _root_.gradient, hfd.fderiv, map_smul]
  have hχ2_M : ∀ x ∈ (B : Set _), |(χ x) ^ 2| ≤ 2 * Mχ := fun x _ ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    have h1 : (χ x) ^ 2 ≤ 1 := by nlinarith [hχ_01 x]
    linarith [le_max_left (1 : ℝ) K]
  have hχ2_gM : ∀ x ∈ (B : Set _), ‖∇ (fun y ↦ (χ y) ^ 2) x‖ ≤ 2 * Mχ := fun x _ ↦ by
    rw [hχ2_grad, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hχ_01 x).1])]
    have h1 : 2 * χ x ≤ 2 := by linarith [(hχ_01 x).2]
    have h2 : ‖∇ χ x‖ ≤ Mχ := (hχ_grad x).trans (le_max_right _ _)
    nlinarith [norm_nonneg (∇ χ x)]
  have hχ2_cs : HasCompactSupport (fun x ↦ (χ x) ^ 2) :=
    hχ_cs.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)
  have hχ2_in_B : tsupport (fun x ↦ (χ x) ^ 2) ⊆ (B : Set _) :=
    (tsupport_comp_subset (g := fun t : ℝ ↦ t ^ 2) (by simp) χ).trans hχ_in_B
  let vB := W1p.restrictL hBΩ v
  have h2Mχ : 0 ≤ 2 * Mχ := by positivity
  let w2val := W1p.contDiffSMul (fun x ↦ (χ x) ^ 2) hχ2_cd h2Mχ hχ2_M hχ2_gM vB
  have hw2_mem : w2val ∈ w1p0Submodule volume B 2 :=
    W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (by simp) hχ2_cd h2Mχ
      hχ2_M hχ2_gM hχ2_cs hχ2_in_B vB
  have hmain : energyFormH1 (fun _ ↦ (1 : Matrix (Fin (3 + d)) (Fin (3 + d)) ℝ)) 0 0 vB w2val =
      ∫ x in B, g x * W1p.value w2val x := hvB_w1p0 ⟨w2val, hw2_mem⟩
  have hw1_mem : W1p.contDiffSMul χ hχ_cd hMχ hχ_M hχ_gM vB ∈ w1p0Submodule volume B 2 :=
    W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (by simp) hχ_cd hMχ hχ_M hχ_gM
      hχ_cs hχ_in_B vB
  let w1_top : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) ⊤ 2 :=
    (W1p0.extendByZeroL le_top ⟨_, hw1_mem⟩).1
  have hw1_val_ae := W1p.value_extendByZeroL_contDiffSMul_ae le_top hχ_cd hMχ hχ_M hχ_gM vB hw1_mem
  have hw1_grad_ae :=
    W1p.gradient_extendByZeroL_contDiffSMul_ae le_top hχ_cd hMχ hχ_M hχ_gM vB hw1_mem
  simp only [Opens.coe_top, Measure.restrict_univ] at hw1_val_ae hw1_grad_ae
  have hv_lpB : MemLp (W1p.value v : _ → ℝ) 2 (volume.restrict (B : Set _)) :=
    (Lp.memLp (W1p.value v)).mono_measure
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hBΩ) le_rfl)
  have hgv_lpB : MemLp (W1p.gradient v : _ → EuclideanSpace ℝ (Fin (3 + d))) 2
      (volume.restrict (B : Set _)) :=
    (Lp.memLp (W1p.gradient v)).mono_measure
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hBΩ) le_rfl)
  have hI_v2 : Integrable (fun x ↦ (W1p.value v x) ^ 2) (volume.restrict (B : Set _)) :=
    hv_lpB.integrable_sq
  have hI_gv2 : Integrable (fun x ↦ ‖W1p.gradient v x‖ ^ 2) (volume.restrict (B : Set _)) :=
    hgv_lpB.norm.integrable_sq
  have hI_χ2gv2 : Integrable (fun x ↦ (χ x) ^ 2 * ‖W1p.gradient v x‖ ^ 2)
      (volume.restrict (B : Set _)) :=
    hI_gv2.mono' (((hχ_cd.continuous.pow 2).aestronglyMeasurable).mul
      (hgv_lpB.aestronglyMeasurable.norm.pow 2)) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hχ_01 x]))
  have hI_gχv2 : Integrable (fun x ↦ ‖∇ χ x‖ ^ 2 * (W1p.value v x) ^ 2)
      (volume.restrict (B : Set _)) :=
    (hI_v2.const_mul (K ^ 2)).mono'
      ((((hχ_cd.continuous_gradient (by simp)).norm.pow 2).aestronglyMeasurable).mul
        (hv_lpB.aestronglyMeasurable.pow 2)) (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hχ_grad x) 2) (sq_nonneg _))
  have hI_cross : Integrable (fun x ↦ 2 * χ x * W1p.value v x * ⟪W1p.gradient v x, ∇ χ x⟫_ℝ)
      (volume.restrict (B : Set _)) := by
    refine (hI_χ2gv2.add (hI_gχv2.const_mul 4)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (((((continuous_const.mul hχ_cd.continuous).aestronglyMeasurable).mul
        hv_lpB.aestronglyMeasurable).mul
        (hgv_lpB.aestronglyMeasurable.inner
          (hχ_cd.continuous_gradient (by simp)).aestronglyMeasurable)))
    · dsimp only [Pi.add_apply]
      have hχnn : 0 ≤ χ x := (hχ_01 x).1
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
        abs_of_nonneg hχnn]
      have hcs := abs_real_inner_le_norm (W1p.gradient v x) (∇ χ x)
      have h1 : 2 * χ x * |W1p.value v x| * |⟪W1p.gradient v x, ∇ χ x⟫_ℝ| ≤
          2 * (χ x * ‖W1p.gradient v x‖) * (|W1p.value v x| * ‖∇ χ x‖) := by
        have hpos : 0 ≤ 2 * χ x * |W1p.value v x| := by positivity
        linarith [mul_le_mul_of_nonneg_left hcs hpos]
      have h2 : 2 * (χ x * ‖W1p.gradient v x‖) * (|W1p.value v x| * ‖∇ χ x‖) ≤
          (χ x * ‖W1p.gradient v x‖) ^ 2 + (|W1p.value v x| * ‖∇ χ x‖) ^ 2 := by
        nlinarith [sq_nonneg (χ x * ‖W1p.gradient v x‖ - |W1p.value v x| * ‖∇ χ x‖)]
      have h3 : (|W1p.value v x| * ‖∇ χ x‖) ^ 2 = ‖∇ χ x‖ ^ 2 * (W1p.value v x) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      have h4 : (χ x * ‖W1p.gradient v x‖) ^ 2 = (χ x) ^ 2 * ‖W1p.gradient v x‖ ^ 2 := by ring
      nlinarith [sq_nonneg (‖∇ χ x‖ * W1p.value v x)]
  have hLHS : energyFormH1 (fun _ ↦ (1 : Matrix (Fin (3 + d)) (Fin (3 + d)) ℝ)) 0 0 vB w2val =
      (∫ x in B, (χ x) ^ 2 * ‖W1p.gradient v x‖ ^ 2) +
        ∫ x in B, 2 * χ x * W1p.value v x * ⟪W1p.gradient v x, ∇ χ x⟫_ℝ := by
    rw [← integral_add hI_χ2gv2 hI_cross, energyFormH1_zero_zero_eq_setIntegral]
    refine integral_congr_ae ?_
    have hgw2_ae := W1p.gradient_contDiffSMul_ae hχ2_cd h2Mχ hχ2_M hχ2_gM vB
    filter_upwards [W1p.gradient_restrictL_ae hBΩ v, W1p.value_restrictL_ae hBΩ v, hgw2_ae]
      with x hgv hvx hgw2
    change matrixBilinearForm 1 (W1p.gradient w2val x) (W1p.gradient vB x) = _
    rw [hgw2, hgv, hvx, hχ2_grad, matrixBilinearForm_one_apply]
    have hdot : (((χ x ^ 2 • W1p.gradient v x + W1p.value v x • (2 * χ x) • ∇ χ x)).ofLp) ⬝ᵥ
        (W1p.gradient v x).ofLp =
        ⟪W1p.gradient v x, χ x ^ 2 • W1p.gradient v x +
          W1p.value v x • (2 * χ x) • ∇ χ x⟫_ℝ := by
      simpa using (EuclideanSpace.inner_eq_star_dotProduct (𝕜 := ℝ)
        (W1p.gradient v x)
        (χ x ^ 2 • W1p.gradient v x + W1p.value v x • (2 * χ x) • ∇ χ x)).symm
    rw [hdot, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  have hI_hardy_B : Integrable (fun x ↦ (χ x) ^ 2 * (W1p.value v x) ^ 2 / ‖proj3 x‖ ^ 2)
      (volume.restrict (B : Set _)) := by
    have h1 := ((hardy_ineq_euc3d w1_top).1).restrict (s := (B : Set _))
    refine h1.congr ?_
    filter_upwards [ae_restrict_of_ae hw1_val_ae, W1p.value_restrictL_ae hBΩ v,
      ae_restrict_mem B.isOpen.measurableSet] with x hx1 hx2 hxB
    rw [hx1, indicator_of_mem hxB, hx2, mul_pow]
  have hHardy_B : ∫ x in B, (χ x) ^ 2 * (W1p.value v x) ^ 2 / ‖proj3 x‖ ^ 2 ≤
      8 * (∫ x in B, (χ x) ^ 2 * ‖W1p.gradient v x‖ ^ 2) +
        8 * ∫ x in B, ‖∇ χ x‖ ^ 2 * (W1p.value v x) ^ 2 := by
    have hh := (hardy_ineq_euc3d w1_top).2
    have hL_eq : ∫ x, (W1p.value w1_top x) ^ 2 / ‖proj3 x‖ ^ 2 =
        ∫ x in B, (χ x) ^ 2 * (W1p.value v x) ^ 2 / ‖proj3 x‖ ^ 2 := by
      rw [← integral_indicator B.isOpen.measurableSet]
      refine integral_congr_ae ?_
      filter_upwards [hw1_val_ae,
        (ae_restrict_iff' B.isOpen.measurableSet).mp (W1p.value_restrictL_ae hBΩ v)] with x hx1 hx2
      rw [hx1]
      by_cases hxB : x ∈ (B : Set _)
      · rw [indicator_of_mem hxB, indicator_of_mem hxB, hx2 hxB, mul_pow]
      · rw [indicator_of_notMem hxB, indicator_of_notMem hxB]; simp
    have hR_le : ∫ x, ‖W1p.gradient w1_top x‖ ^ 2 ≤
        2 * (∫ x in B, (χ x) ^ 2 * ‖W1p.gradient v x‖ ^ 2) +
          2 * ∫ x in B, ‖∇ χ x‖ ^ 2 * (W1p.value v x) ^ 2 := by
      have hR_eq : ∫ x, ‖W1p.gradient w1_top x‖ ^ 2 =
          ∫ x in B, ‖χ x • W1p.gradient v x + W1p.value v x • ∇ χ x‖ ^ 2 := by
        rw [← integral_indicator B.isOpen.measurableSet]
        refine integral_congr_ae ?_
        filter_upwards [hw1_grad_ae,
          (ae_restrict_iff' B.isOpen.measurableSet).mp (W1p.value_restrictL_ae hBΩ v),
          (ae_restrict_iff' B.isOpen.measurableSet).mp (W1p.gradient_restrictL_ae hBΩ v)]
          with x hx1 hx2 hx3
        rw [hx1]
        by_cases hxB : x ∈ (B : Set _)
        · rw [indicator_of_mem hxB, indicator_of_mem hxB, hx2 hxB, hx3 hxB]
        · rw [indicator_of_notMem hxB, indicator_of_notMem hxB]; simp
      rw [hR_eq, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hI_χ2gv2.const_mul 2) (hI_gχv2.const_mul 2)]
      have hInt_sum : Integrable
          (fun x ↦ ‖χ x • W1p.gradient v x + W1p.value v x • ∇ χ x‖ ^ 2)
          (volume.restrict (B : Set _)) := by
        have h1 : Integrable (fun x ↦ ‖W1p.gradient w1_top x‖ ^ 2)
            (volume.restrict (B : Set _)) := by
          simpa [Opens.coe_top, Measure.restrict_univ] using
            ((Lp.memLp (W1p.gradient w1_top)).norm.integrable_sq).restrict (s := (B : Set _))
        refine h1.congr ?_
        filter_upwards [ae_restrict_of_ae hw1_grad_ae, W1p.value_restrictL_ae hBΩ v,
          W1p.gradient_restrictL_ae hBΩ v, ae_restrict_mem B.isOpen.measurableSet]
          with x hx1 hx2 hx3 hxB
        rw [hx1, indicator_of_mem hxB, hx2, hx3]
      refine integral_mono hInt_sum ((hI_χ2gv2.const_mul 2).add (hI_gχv2.const_mul 2)) fun x ↦ ?_
      have htri := norm_add_le (χ x • W1p.gradient v x) (W1p.value v x • ∇ χ x)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at htri
      have hsq : ‖χ x • W1p.gradient v x + W1p.value v x • ∇ χ x‖ ^ 2 ≤
          (|χ x| * ‖W1p.gradient v x‖ + |W1p.value v x| * ‖∇ χ x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hab : (|χ x| * ‖W1p.gradient v x‖ + |W1p.value v x| * ‖∇ χ x‖) ^ 2 ≤
          2 * ((χ x) ^ 2 * ‖W1p.gradient v x‖ ^ 2) + 2 * (‖∇ χ x‖ ^ 2 * (W1p.value v x) ^ 2) := by
        nlinarith [sq_nonneg (|χ x| * ‖W1p.gradient v x‖ - |W1p.value v x| * ‖∇ χ x‖),
          sq_abs (χ x), sq_abs (W1p.value v x)]
      exact hsq.trans hab
    linarith [hL_eq, hh, hR_le]
  have hRHS_eq : ∫ x in B, g x * W1p.value w2val x =
      ∫ x in B, g x * ((χ x) ^ 2 * W1p.value v x) := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_contDiffSMul_ae hχ2_cd h2Mχ hχ2_M hχ2_gM vB,
      W1p.value_restrictL_ae hBΩ v] with x h1 h2
    rw [h1, h2, smul_eq_mul]
  have hI_RHS : Integrable (fun x ↦ g x * ((χ x) ^ 2 * W1p.value v x))
      (volume.restrict (B : Set _)) := by
    have hw2_lp : MemLp (fun x ↦ (χ x) ^ 2 * W1p.value v x) 2 (volume.restrict (B : Set _)) :=
      hv_lpB.of_le_mul (c := 1)
        (((hχ_cd.continuous.pow 2).aestronglyMeasurable).mul hv_lpB.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, one_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [hχ_01 x]))
    exact hg_mem.integrable_mul hw2_lp
  have hcross_le : -(∫ x in B, 2 * χ x * W1p.value v x * ⟪W1p.gradient v x, ∇ χ x⟫_ℝ) ≤
      (1 / 4 : ℝ) * (∫ x in B, (χ x) ^ 2 * ‖W1p.gradient v x‖ ^ 2) +
        4 * ∫ x in B, ‖∇ χ x‖ ^ 2 * (W1p.value v x) ^ 2 := by
    rw [← integral_neg, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hI_χ2gv2.const_mul _) (hI_gχv2.const_mul _)]
    refine integral_mono hI_cross.neg ((hI_χ2gv2.const_mul _).add (hI_gχv2.const_mul _)) fun x ↦ ?_
    have hcs : -(2 * χ x * W1p.value v x * ⟪W1p.gradient v x, ∇ χ x⟫_ℝ) ≤
        2 * (|χ x| * ‖W1p.gradient v x‖) * (|W1p.value v x| * ‖∇ χ x‖) := by
      have h1 := neg_le_abs (2 * χ x * W1p.value v x * ⟪W1p.gradient v x, ∇ χ x⟫_ℝ)
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num)] at h1
      have h2 := abs_real_inner_le_norm (W1p.gradient v x) (∇ χ x)
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * |χ x| * |W1p.value v x|)]
    have hyoung : 2 * (|χ x| * ‖W1p.gradient v x‖) * (|W1p.value v x| * ‖∇ χ x‖) ≤
        (1 / 4 : ℝ) * ((χ x) ^ 2 * ‖W1p.gradient v x‖ ^ 2) +
          4 * (‖∇ χ x‖ ^ 2 * (W1p.value v x) ^ 2) := by
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * (|χ x| * ‖W1p.gradient v x‖) -
        2 * (|W1p.value v x| * ‖∇ χ x‖)), sq_abs (χ x), sq_abs (W1p.value v x)]
    exact hcs.trans hyoung
  exact ⟨hI_χ2gv2, hI_gχv2, hI_hardy_B, hI_RHS, by linarith, hHardy_B⟩

/-- **Scale-invariant concentric-ball $H^1$ Caccioppoli inequality with a 3D Coulomb singularity.**
Let $v \in H^1(\Omega)$ satisfy
$\int_\Omega \langle \nabla v, \nabla \varphi \rangle +
\int_\Omega (c / \|\mathrm{proj}_3 x\| + W(x)) v \varphi = \int_\Omega f \varphi$
for every $\varphi \in \mathcal{D}(\Omega, \mathbb{R})$, where $|W| \le M_W$ on
`closedBall x₀ (R + ρ) ⊆ Ω` and $f \in L^2(\Omega)$. For $0 < R$ and $0 < \rho \le 1$,
$$\int_{B(x_0, R)} \|\nabla v\|^2 \le
C \left(\rho^{-2} \int_{B(x_0, R + \rho)} v^2 + \rho^2 \int_{B(x_0, R + \rho)} f^2\right)$$
with a constant $C \ge 0$ depending only on `d`, `c`, and `M_W`. -/
theorem exists_caccioppoli_coulomb_euc3d (d : ℕ) (c M_W : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
        {W f : EuclideanSpace ℝ (Fin (3 + d)) → ℝ}
        {x₀ : EuclideanSpace ℝ (Fin (3 + d))} {R ρ : ℝ},
        0 < R → 0 < ρ → ρ ≤ 1 →
        closedBall x₀ (R + ρ) ⊆ Omega →
        ContinuousOn W (closedBall x₀ (R + ρ)) →
        (∀ x ∈ closedBall x₀ (R + ρ), |W x| ≤ M_W) →
        MemLp f 2 (volume.restrict (ball x₀ (R + ρ))) →
        ∀ {v : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Omega 2},
          (∀ φ : 𝓓(Omega, ℝ),
            (∫ x in Omega, ⟪W1p.gradient v x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
              (∫ x in Omega, (c / ‖proj3 x‖ + W x) * W1p.value v x * φ x) =
              ∫ x in Omega, f x * φ x) →
          ∫ x in ball x₀ R, ‖W1p.gradient v x‖ ^ 2 ≤
            C * (ρ⁻¹ ^ 2 * (∫ x in ball x₀ (R + ρ), (W1p.value v x) ^ 2) +
              ρ ^ 2 * ∫ x in ball x₀ (R + ρ), (f x) ^ 2) := by
  obtain ⟨c_cut, hc_cut0, hcut⟩ :=
    exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin (3 + d)))
  let G : ℝ := 2 * c_cut
  let C : ℝ := max (9 * G ^ 2 + 16 * c ^ 2 + 2 * max M_W 0 + 1) 1
  refine ⟨C, by positivity, fun {Omega W f x₀ R ρ} hR hρ hρ1 hsub hW_cont hW_bdd hf_lp {v} hv ↦ ?_⟩
  let B : Opens (EuclideanSpace ℝ (Fin (3 + d))) := ⟨ball x₀ (R + ρ), isOpen_ball⟩
  have hBΩ : B ≤ Omega := fun x hx ↦ hsub (ball_subset_closedBall hx)
  have hclB : closure (B : Set (EuclideanSpace ℝ (Fin (3 + d)))) ⊆ Omega :=
    closure_ball_subset_closedBall.trans hsub
  have hcpB : IsCompact (closure (B : Set (EuclideanSpace ℝ (Fin (3 + d))))) :=
    (isCompact_closedBall x₀ (R + ρ)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  obtain ⟨χ, hχ_cd, hχ_rng, hχ_one, hχ_ts, hχ_grad, -⟩ :=
    hcut x₀ hR.le (show R < R + ρ / 2 by linarith)
  have hχ_01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x ↦ hχ_rng (mem_range_self x)
  have hχ_grad_le : ∀ x, ‖∇ χ x‖ ≤ G / ρ := fun x ↦
    (hχ_grad x).trans_eq (by rw [show R + ρ / 2 - R = ρ / 2 by ring]; simp only [G]; ring)
  have hχ_in_B : tsupport χ ⊆ (B : Set _) := hχ_ts.trans (closedBall_subset_ball (by linarith))
  have hχ_cs : HasCompactSupport χ :=
    (isCompact_closedBall x₀ _).of_isClosed_subset (isClosed_tsupport χ) hχ_ts
  obtain ⟨hg_mem, hvB_w1p0⟩ := energyFormH1_restrict_coulomb_w1p0 hBΩ hcpB hclB
    (hW_cont.mono ball_subset_closedBall) (fun x hx ↦ hW_bdd x (ball_subset_closedBall hx)) hf_lp hv
  obtain ⟨hI_χ2gv2, hI_gχv2, hI_hardy_B, hI_RHS, hEnergy, hHardy_B⟩ :=
    caccioppoli_cutoff_energy_hardy hBΩ hχ_cd hχ_01 hχ_grad_le hχ_cs hχ_in_B hg_mem hvB_w1p0
  have hv_lpB : MemLp (W1p.value v : _ → ℝ) 2 (volume.restrict (B : Set _)) :=
    (Lp.memLp (W1p.value v)).mono_measure
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hBΩ) le_rfl)
  have hI_v2 : Integrable (fun x ↦ (W1p.value v x) ^ 2) (volume.restrict (B : Set _)) :=
    hv_lpB.integrable_sq
  have hI_f2 : Integrable (fun x ↦ (f x) ^ 2) (volume.restrict (B : Set _)) := hf_lp.integrable_sq
  have hRHS_le : ∫ x in B, (f x - (c / ‖proj3 x‖ + W x) * W1p.value v x) *
        ((χ x) ^ 2 * W1p.value v x) ≤
      (1 / 32 : ℝ) * (∫ x in B, (χ x) ^ 2 * (W1p.value v x) ^ 2 / ‖proj3 x‖ ^ 2) +
        (8 * c ^ 2 + max M_W 0 + (2 * ρ ^ 2)⁻¹) * (∫ x in B, (W1p.value v x) ^ 2) +
        (ρ ^ 2 / 2) * ∫ x in B, (f x) ^ 2 := by
    have hI1 : Integrable
        (fun x ↦ (1 / 32 : ℝ) * ((χ x) ^ 2 * (W1p.value v x) ^ 2 / ‖proj3 x‖ ^ 2))
        (volume.restrict (B : Set _)) := hI_hardy_B.const_mul _
    have hI2 : Integrable
        (fun x ↦ (8 * c ^ 2 + max M_W 0 + (2 * ρ ^ 2)⁻¹) * (W1p.value v x) ^ 2)
        (volume.restrict (B : Set _)) := hI_v2.const_mul _
    have hI3 : Integrable (fun x ↦ (ρ ^ 2 / 2) * (f x) ^ 2) (volume.restrict (B : Set _)) :=
      hI_f2.const_mul _
    have hI12 : Integrable (fun x ↦
        (1 / 32 : ℝ) * ((χ x) ^ 2 * (W1p.value v x) ^ 2 / ‖proj3 x‖ ^ 2) +
          (8 * c ^ 2 + max M_W 0 + (2 * ρ ^ 2)⁻¹) * (W1p.value v x) ^ 2)
        (volume.restrict (B : Set _)) := hI1.add hI2
    have hdom_int : Integrable (fun x ↦
        (1 / 32 : ℝ) * ((χ x) ^ 2 * (W1p.value v x) ^ 2 / ‖proj3 x‖ ^ 2) +
          (8 * c ^ 2 + max M_W 0 + (2 * ρ ^ 2)⁻¹) * (W1p.value v x) ^ 2 +
          (ρ ^ 2 / 2) * (f x) ^ 2) (volume.restrict (B : Set _)) := hI12.add hI3
    have hpt : ∀ᵐ x ∂(volume.restrict (B : Set _)),
        (f x - (c / ‖proj3 x‖ + W x) * W1p.value v x) * ((χ x) ^ 2 * W1p.value v x) ≤
          (1 / 32 : ℝ) * ((χ x) ^ 2 * (W1p.value v x) ^ 2 / ‖proj3 x‖ ^ 2) +
            (8 * c ^ 2 + max M_W 0 + (2 * ρ ^ 2)⁻¹) * (W1p.value v x) ^ 2 +
            (ρ ^ 2 / 2) * (f x) ^ 2 := by
      filter_upwards [ae_restrict_mem B.isOpen.measurableSet] with x hxB
      exact caccioppoli_rhs_pointwise hρ (hχ_01 x).1 (hχ_01 x).2
        ((hW_bdd x (ball_subset_closedBall hxB)).trans (le_max_left _ _))
    refine (integral_mono_ae hI_RHS hdom_int hpt).trans_eq ?_
    rw [integral_add hI12 hI3, integral_add hI1 hI2,
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hgχ_le : ∫ x in B, ‖∇ χ x‖ ^ 2 * (W1p.value v x) ^ 2 ≤
      G ^ 2 * ρ⁻¹ ^ 2 * ∫ x in B, (W1p.value v x) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono hI_gχv2 (hI_v2.const_mul _) fun x ↦ ?_
    have h1 : ‖∇ χ x‖ ^ 2 ≤ G ^ 2 * ρ⁻¹ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hχ_grad_le x) 2).trans_eq (by rw [div_eq_mul_inv, mul_pow])
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hball_le : ∫ x in ball x₀ R, ‖W1p.gradient v x‖ ^ 2 ≤
      ∫ x in B, (χ x) ^ 2 * ‖W1p.gradient v x‖ ^ 2 := by
    have hsubR : ball x₀ R ⊆ (B : Set _) := ball_subset_ball (by linarith)
    have h1 : ∫ x in ball x₀ R, ‖W1p.gradient v x‖ ^ 2 =
        ∫ x in ball x₀ R, (χ x) ^ 2 * ‖W1p.gradient v x‖ ^ 2 :=
      setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
        rw [hχ_one (ball_subset_closedBall hx)]; simp
    rw [h1]
    exact setIntegral_mono_set hI_χ2gv2 (ae_of_all _ fun _ ↦ by positivity)
      (Eventually.of_forall hsubR)
  have h1_le_inv : (1 : ℝ) ≤ ρ⁻¹ ^ 2 := by
    have h1 : (1 : ℝ) ≤ ρ⁻¹ := (one_le_inv₀ hρ).mpr hρ1
    nlinarith
  have h2ρ_inv : (2 * ρ ^ 2)⁻¹ = (1 / 2 : ℝ) * ρ⁻¹ ^ 2 := by field_simp [hρ.ne']
  rw [h2ρ_inv] at hRHS_le
  have hv2_nn : 0 ≤ ∫ x in B, (W1p.value v x) ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have hf2_nn : 0 ≤ ∫ x in B, (f x) ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have hcomb : (1 / 2 : ℝ) * (∫ x in B, (χ x) ^ 2 * ‖W1p.gradient v x‖ ^ 2) ≤
      ((17 / 4 : ℝ) * G ^ 2 * ρ⁻¹ ^ 2 + 8 * c ^ 2 + max M_W 0 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2) *
        (∫ x in B, (W1p.value v x) ^ 2) +
        (ρ ^ 2 / 2) * ∫ x in B, (f x) ^ 2 := by
    have hlin : (17 / 4 : ℝ) * (G ^ 2 * ρ⁻¹ ^ 2 * ∫ x in B, (W1p.value v x) ^ 2) +
        (8 * c ^ 2 + max M_W 0 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2) * ∫ x in B, (W1p.value v x) ^ 2 =
        ((17 / 4 : ℝ) * G ^ 2 * ρ⁻¹ ^ 2 + 8 * c ^ 2 + max M_W 0 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2) *
          ∫ x in B, (W1p.value v x) ^ 2 := by ring
    linarith [hEnergy, hRHS_le, hHardy_B, hgχ_le, hlin]
  have hC1 : (17 / 2 : ℝ) * G ^ 2 + 16 * c ^ 2 + 2 * max M_W 0 + 1 ≤ C := by
    have : 0 ≤ G ^ 2 := sq_nonneg G
    have : 9 * G ^ 2 + 16 * c ^ 2 + 2 * max M_W 0 + 1 ≤ C := le_max_left _ _
    linarith
  have hC2 : (1 : ℝ) ≤ C := le_max_right _ _
  have hcoef : (17 / 2 : ℝ) * G ^ 2 * ρ⁻¹ ^ 2 + 16 * c ^ 2 + 2 * max M_W 0 + ρ⁻¹ ^ 2 ≤
      C * ρ⁻¹ ^ 2 := by
    have h16 : 16 * c ^ 2 + 2 * max M_W 0 ≤ (16 * c ^ 2 + 2 * max M_W 0) * ρ⁻¹ ^ 2 := by
      nlinarith [sq_nonneg c, le_max_right M_W 0]
    nlinarith [show 0 ≤ ρ⁻¹ ^ 2 by positivity]
  have hterm1 := mul_le_mul_of_nonneg_right hcoef hv2_nn
  have hterm2 := mul_le_mul_of_nonneg_right hC2 (mul_nonneg (sq_nonneg ρ) hf2_nn)
  change ∫ x in ball x₀ R, ‖W1p.gradient v x‖ ^ 2 ≤
    C * (ρ⁻¹ ^ 2 * (∫ x in B, (W1p.value v x) ^ 2) + ρ ^ 2 * ∫ x in B, (f x) ^ 2)
  have hscale : 2 * (((17 / 4 : ℝ) * G ^ 2 * ρ⁻¹ ^ 2 + 8 * c ^ 2 + max M_W 0 +
        (1 / 2 : ℝ) * ρ⁻¹ ^ 2) * ∫ x in B, (W1p.value v x) ^ 2) =
      ((17 / 2 : ℝ) * G ^ 2 * ρ⁻¹ ^ 2 + 16 * c ^ 2 + 2 * max M_W 0 + ρ⁻¹ ^ 2) *
        ∫ x in B, (W1p.value v x) ^ 2 := by ring
  have hrhs_eq : C * (ρ⁻¹ ^ 2 * (∫ x in B, (W1p.value v x) ^ 2) + ρ ^ 2 * ∫ x in B, (f x) ^ 2) =
      C * ρ⁻¹ ^ 2 * (∫ x in B, (W1p.value v x) ^ 2) + C * (ρ ^ 2 * ∫ x in B, (f x) ^ 2) := by ring
  linarith [hball_le, hcomb, hscale, hterm1, hterm2, hrhs_eq]

end Caccioppoli

end CoulombEigenfunction
