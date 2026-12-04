/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FullyNonlinear.ViscosityABP
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.InnerProductSpace.SquaredDistance
import TauCeti.Analysis.PDE.Regularity.KrylovSafonov.MeasureEstimate
import TauCeti.Basic.ENNReal.Real
import TauCeti.MeasureTheory.Integral.CalderonZygmund.KrylovSafonov
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Euclidean

/-!
# Viscosity Krylov–Safonov Estimates and Interior Hölder Regularity for `S(λ, Λ, 0)`

Krylov–Safonov regularity theory for viscosity solutions of homogeneous Pucci extremal equations
in `S(λ, Λ, 0)` on finite-dimensional Euclidean spaces `EuclideanSpace ℝ ι`:

1. **Basic viscosity Krylov–Safonov measure estimate** (Caffarelli–Cabré, Lemma 4.5): combining
   the radial Krylov–Safonov barrier, quadratic inf-convolution regularization, the semiconvex
   viscosity Aleksandrov–Bakelman–Pucci measure estimate, and monotone measure continuity as the
   inf-convolution parameter tends to `0⁺`.
2. **Dyadic power decay and concentric-ball weak `L^ε` estimate** (Caffarelli–Cabré, Lemma 4.6):
   iterating the basic measure estimate via the Krylov–Safonov dyadic covering lemma and
   transferring from dyadic cubes to Euclidean balls by translation invariance.
3. **Oscillation reduction and interior Hölder regularity** (Caffarelli–Cabré, Proposition 4.10):
   geometric decay of oscillation for continuous viscosity solutions of `S(λ, Λ, 0)` yielding
   universal interior `C^{α₀}` regularity on `B(c, R / 2)`.
4. **Non-vacuity and sharpness witnesses** on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `FullyNonlinearElliptic.exists_viscosity_measure_estimate`: basic viscosity Krylov–Safonov
  measure estimate for nonnegative homogeneous Pucci supersolutions.
* `FullyNonlinearElliptic.exists_viscosity_dyadic_power_decay`: dyadic weak `L^ε` power decay
  for nonnegative homogeneous Pucci supersolutions.
* `FullyNonlinearElliptic.exists_viscosity_ball_weak_lepsilon`: concentric-ball weak `L^ε`
  estimate for nonnegative homogeneous Pucci supersolutions.
* `FullyNonlinearElliptic.exists_viscosity_oscillation_reduction`: universal one-step oscillation
  reduction for continuous viscosity solutions in `S(λ, Λ, 0)`.
* `FullyNonlinearElliptic.exists_viscosity_pucci_holder`: interior `C^{α₀}` Hölder regularity
  for bounded continuous viscosity solutions in `S(λ, Λ, 0)`.
* `FullyNonlinearElliptic.witness_viscosity_pucci_holder_linear_fin2`,
  `FullyNonlinearElliptic.witness_viscosity_pucci_holder_sharp_fin2`: `Fin 2` non-vacuity and
  sharpness witnesses.
-/

public section

noncomputable section

namespace FullyNonlinearElliptic

open Filter InnerProductSpace Matrix MeasureTheory Metric Set Topology
open scoped ENNReal Gradient MatrixOrder RealInnerProductSpace

/-! ### Section 1: Barrier Calculus and the Viscosity Krylov–Safonov Measure Estimate -/

section MeasureEstimate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
private lemma trace_mul_eq_sum_mul_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (M : Matrix ι ι ℝ) : (A * M).trace = ∑ i, ∑ j, A i j * M i j := by
  calc (A * M).trace = ∑ i, ∑ j, A i j * M j i := by simp [Matrix.trace, Matrix.mul_apply]
    _ = ∑ j, ∑ i, A i j * M j i := Finset.sum_comm
    _ = ∑ j, ∑ i, A j i * M j i :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hA.apply j i]

omit [Nonempty ι] in
private lemma trace_le_card_mul_of_mem_pucciAdmissibleSet {lam Lam : ℝ} {A : Matrix ι ι ℝ}
    (hA : A ∈ TauCeti.PDE.pucciAdmissibleSet ι lam Lam) :
    A.trace ≤ (Fintype.card ι : ℝ) * Lam := by
  obtain ⟨_, hq⟩ := TauCeti.PDE.mem_pucciAdmissibleSet_iff_toQuadraticForm'.mp hA
  have hdiag : ∀ i : ι, A i i ≤ Lam := fun i ↦ by
    have h := (hq (EuclideanSpace.single i (1 : ℝ))).2
    have hnorm : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ ι)‖ = 1 := by simp
    have hquad : A.toQuadraticForm' (EuclideanSpace.single i (1 : ℝ)) = A i i := by
      rw [Matrix.toQuadraticForm'_apply]
      simp [EuclideanSpace.single]
    rw [hnorm, one_pow, mul_one, hquad] at h
    exact h
  calc A.trace = ∑ i : ι, A i i := rfl
    _ ≤ ∑ _i : ι, Lam := Finset.sum_le_sum fun i _ ↦ hdiag i
    _ = (Fintype.card ι : ℝ) * Lam := by simp

/-- Pucci minimal operator lower bounds on the radial Krylov–Safonov barrier
`g(y) = ((R^2)⁻¹ * ‖y - c‖² + θ²)^(-n κ)`: nonnegative outside `B(c, θ R)` and bounded below
everywhere by `-K_g`. -/
private lemma neg_indicator_le_pucciMin_barrier {lam Lam κ R θ A : ℝ}
    {c : EuclideanSpace ℝ ι} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hLam : Lam ≤ κ * lam)
    (hκ : 0 < κ) (hR : 0 < R) (hθ : 0 < θ) (hA : 0 ≤ A) (y : EuclideanSpace ℝ ι) :
    -(ball c (θ * R)).indicator (fun _ ↦ A * (2 * (R ^ 2)⁻¹ * (Fintype.card ι * κ) *
        (θ ^ 2) ^ (-(Fintype.card ι * κ) - 1) * (Fintype.card ι * κ * lam))) y ≤
      TauCeti.PDE.pucciMin lam Lam (TauCeti.PDE.ellipticHessianMatrix
        (fun z : EuclideanSpace ℝ ι ↦
          A * ((R ^ 2)⁻¹ * ‖z - c‖ ^ 2 + θ ^ 2) ^ (-(Fintype.card ι * κ)) -
            A * (1 ^ 2 + θ ^ 2) ^ (-(Fintype.card ι * κ))) y) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set β : ℝ := n * κ
  set g : EuclideanSpace ℝ ι → ℝ := fun z ↦ ((R ^ 2)⁻¹ * ‖z - c‖ ^ 2 + θ ^ 2) ^ (-β)
  have hhess : TauCeti.PDE.ellipticHessianMatrix
      (fun z ↦ A * g z - A * (1 ^ 2 + θ ^ 2) ^ (-β)) y =
      A • TauCeti.PDE.ellipticHessianMatrix g y := by
    have hfun : (fun z ↦ A * g z - A * (1 ^ 2 + θ ^ 2) ^ (-β)) =
        (fun z ↦ (A • g) z + (-A * (1 ^ 2 + θ ^ 2) ^ (-β))) := by
      ext z; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hfun, TauCeti.PDE.ellipticHessianMatrix_add_const,
      TauCeti.PDE.ellipticHessianMatrix_smul]
  rw [hhess, TauCeti.PDE.pucciMin_smul_of_nonneg hlamLam hA]
  obtain ⟨B, hBmem, hBtr⟩ := TauCeti.PDE.exists_mem_pucciAdmissibleSet_trace_eq_pucciMin
    hlamLam (TauCeti.PDE.ellipticHessianMatrix g y)
  obtain ⟨hBsymm, hBq⟩ := TauCeti.PDE.mem_pucciAdmissibleSet_iff_toQuadraticForm'.mp hBmem
  have hBsum : TauCeti.PDE.pucciMin lam Lam (TauCeti.PDE.ellipticHessianMatrix g y) =
      ∑ i, ∑ j, B i j * fderiv ℝ (fderiv ℝ g) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [← hBtr, trace_mul_eq_sum_mul_of_isSymm hBsymm]
    simp only [TauCeti.PDE.ellipticHessianMatrix_apply]
  rw [hBsum]
  have htr : B.trace ≤ n * κ * lam := by
    calc B.trace ≤ n * Lam := trace_le_card_mul_of_mem_pucciAdmissibleSet hBmem
      _ ≤ n * (κ * lam) := mul_le_mul_of_nonneg_left hLam hn.le
      _ = n * κ * lam := by ring
  by_cases hyθ : y ∈ ball c (θ * R)
  · rw [indicator_of_mem hyθ, ← mul_neg]
    refine mul_le_mul_of_nonneg_left
      (TauCeti.PDE.neg_mul_le_sum_mul_fderiv_fderiv_rpow_mul_norm_sq_sub_add
        (by positivity) (by positivity) (by positivity)
        (fun ξ ↦ (mul_nonneg hlam.le (sq_nonneg _)).trans (hBq ξ).1) htr (by positivity)) hA
  · rw [indicator_of_notMem hyθ, neg_zero]
    refine mul_nonneg hA
      (TauCeti.PDE.sum_mul_fderiv_fderiv_rpow_mul_norm_sq_sub_add_nonneg
        (by positivity) (by positivity) (by positivity) hlam.le
        (fun ξ ↦ (hBq ξ).1) (by nlinarith) ?_)
    have hd : θ * R ≤ ‖y - c‖ := by simpa [mem_ball, dist_eq_norm] using hyθ
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul hd hd (by positivity) (norm_nonneg _)]

omit [DecidableEq ι] [Nonempty ι] in
/-- Global semiconvexity of the scaled radial barrier `A * (σ ‖y - c‖² + ε)^(-β)`: adding
`(C_g / 2) * ‖y‖²` with `C_g = 2 A σ β ε^(-β - 1)` produces a convex function on `E`. -/
private lemma convexOn_univ_barrier_add_sq {σ ε β A : ℝ} {c : EuclideanSpace ℝ ι}
    (hσ : 0 ≤ σ) (hε : 0 < ε) (hβ : 0 ≤ β) (hA : 0 ≤ A) :
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ ι ↦
      A * (σ * ‖y - c‖ ^ 2 + ε) ^ (-β) +
        (A * (2 * σ * β * ε ^ (-β - 1)) / 2) * ‖y‖ ^ 2) := by
  let E := EuclideanSpace ℝ ι
  set Cg : ℝ := A * (2 * σ * β * ε ^ (-β - 1))
  set g : E → ℝ := fun y ↦ (σ * ‖y - c‖ ^ 2 + ε) ^ (-β)
  set F : E → ℝ := fun y ↦ A * g y + (Cg / 2) * ‖y‖ ^ 2
  have hg2 : ContDiff ℝ 2 g := contDiff_iff_contDiffAt.mpr fun x ↦
    TauCeti.contDiffAt_rpow_mul_norm_sq_sub_add hσ hε β
  have hsq2 : ContDiff ℝ 2 (fun y : E ↦ ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  have hF2 : ContDiff ℝ 2 F := (contDiff_const.mul hg2).add (contDiff_const.mul hsq2)
  have hF_diff : ∀ x : E, DifferentiableAt ℝ F x := fun x ↦ hF2.differentiable (by norm_num) x
  have hDf_diff : ∀ x : E, DifferentiableAt ℝ (fderiv ℝ F) x := fun x ↦
    (hF2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  set L : StrongDual ℝ E →L[ℝ] E :=
    (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgrad_eq : ∇ F = L ∘ fderiv ℝ F := by ext x; rfl
  have hH : ∀ x : E, HasFDerivAt (∇ F) (L.comp (fderiv ℝ (fderiv ℝ F) x)) x := fun x ↦ by
    rw [hgrad_eq]
    exact L.hasFDerivAt.comp x (hDf_diff x).hasFDerivAt
  have hF_eq : F = (A • g) + ((Cg / 2) • fun y : E ↦ ‖y‖ ^ 2) := by
    ext y; simp [F]
  have hDf_eq : fderiv ℝ F =
      (A • fderiv ℝ g) + ((Cg / 2) • fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2)) := by
    ext x v
    have h1 : DifferentiableAt ℝ (A • g) x := (hg2.differentiable (by norm_num) x).const_smul A
    have h2 : DifferentiableAt ℝ ((Cg / 2) • fun y : E ↦ ‖y‖ ^ 2) x :=
      (hsq2.differentiable (by norm_num) x).const_smul (Cg / 2)
    rw [hF_eq, fderiv_add h1 h2, fderiv_const_smul (hg2.differentiable (by norm_num) x),
      fderiv_const_smul (hsq2.differentiable (by norm_num) x)]
    rfl
  refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
    (fun x _ ↦ hF_diff x) (fun x _ ↦ hH x) fun x _ v ↦ ?_
  have hinner : ⟪(L.comp (fderiv ℝ (fderiv ℝ F) x)) v, v⟫_ℝ = fderiv ℝ (fderiv ℝ F) x v v := by
    simp only [ContinuousLinearMap.comp_apply, L, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, ← toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [hinner]
  have hgD_diff : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hsqD_diff : DifferentiableAt ℝ (fderiv ℝ fun y : E ↦ ‖y‖ ^ 2) x :=
    (hsq2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hD2 : fderiv ℝ (fderiv ℝ F) x v v =
      A * fderiv ℝ (fderiv ℝ g) x v v +
        (Cg / 2) * fderiv ℝ (fderiv ℝ fun y : E ↦ ‖y‖ ^ 2) x v v := by
    rw [hDf_eq, fderiv_add (hgD_diff.const_smul A) (hsqD_diff.const_smul (Cg / 2)),
      fderiv_const_smul hgD_diff, fderiv_const_smul hsqD_diff]
    simp only [add_apply, smul_apply, smul_eq_mul]
  rw [hD2, TauCeti.fderiv_fderiv_rpow_mul_norm_sq_sub_add_apply hσ hε β v v,
    TauCeti.fderiv_fderiv_norm_sq_apply x v v]
  set s : ℝ := σ * ‖x - c‖ ^ 2 + ε
  have hs : ε ≤ s := le_add_of_nonneg_left (by positivity)
  have hmono : s ^ (-β - 1) ≤ ε ^ (-β - 1) :=
    Real.rpow_le_rpow_of_nonpos hε hs (by linarith)
  have ht1 : 0 ≤ A * (4 * σ ^ 2 * β * (β + 1) * s ^ (-β - 2) *
      (⟪x - c, v⟫_ℝ * ⟪x - c, v⟫_ℝ)) := by
    have hsq0 : 0 ≤ ⟪x - c, v⟫_ℝ * ⟪x - c, v⟫_ℝ := mul_self_nonneg _
    have hs0 : 0 < s := hε.trans_le hs
    positivity
  have hv0 : 0 ≤ ⟪v, v⟫_ℝ := real_inner_self_nonneg
  have hcoef : A * (2 * σ * β * s ^ (-β - 1)) ≤ Cg := by
    dsimp only [Cg]
    gcongr
  have ht2 : 0 ≤ (Cg - A * (2 * σ * β * s ^ (-β - 1))) * ⟪v, v⟫_ℝ :=
    mul_nonneg (sub_nonneg.mpr hcoef) hv0
  linarith

omit [Nonempty ι] in
/-- Monotonicity of `pucciSubOp` viscosity subsolutions in the forcing function: decreasing `g`
preserves viscosity subsolutions of `pucciSubOp lam Lam g`. -/
private lemma isEllipticViscositySubsolutionOn_pucciSubOp_mono_rhs
    {Ω : Set (EuclideanSpace ℝ ι)} {lam Lam : ℝ} {g₁ g₂ u : EuclideanSpace ℝ ι → ℝ}
    (hg : ∀ x ∈ Ω, g₁ x ≤ g₂ x)
    (hu : TauCeti.PDE.IsEllipticViscositySubsolutionOn Ω (pucciSubOp lam Lam g₂) u) :
    TauCeti.PDE.IsEllipticViscositySubsolutionOn Ω (pucciSubOp lam Lam g₁) u := by
  rw [TauCeti.PDE.isEllipticViscositySubsolutionOn_iff] at hu ⊢
  intro y₀ hy₀ φ hφ htouch
  have h := hu hy₀ hφ htouch
  rw [pucciSubOp_apply] at h ⊢
  linarith [hg y₀ hy₀]

/-- Fixed-parameter inf-convolution measure step behind `exists_viscosity_measure_estimate`. -/
private lemma measure_estimate_infConv_step {κ θ τ' A lam Lam R M_u ε : ℝ}
    {c x₀ : EuclideanSpace ℝ ι} {u : EuclideanSpace ℝ ι → ℝ}
    (hκ : 0 < κ) (hθ : 0 < θ) (hτ'1 : τ' < 1) (hA : 0 < A)
    (hAG : A * ((τ' ^ 2 + θ ^ 2) ^ (-(Fintype.card ι * κ)) -
      (1 ^ 2 + θ ^ 2) ^ (-(Fintype.card ι * κ))) = 2)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hLam : Lam ≤ κ * lam)
    (hR : 0 < R) (hε : 0 < ε) (hRk : 0 < R - Real.sqrt (4 * ε * M_u))
    (hu_cont : ContinuousOn u (closedBall c R)) (hu_nn : ∀ x ∈ closedBall c R, 0 ≤ u x)
    (hMu : ∀ z ∈ closedBall c R, |u z| ≤ M_u)
    (hu_sup : TauCeti.PDE.IsEllipticViscositySupersolutionOn (ball c R)
      (pucciSuperOp lam Lam 0) u)
    (hx₀_τ' : x₀ ∈ ball c (τ' * (R - Real.sqrt (4 * ε * M_u)))) (hux₀ : u x₀ ≤ 1) :
    let N := Fintype.card ι
    let β := (N : ℝ) * κ
    let K₁ := 2 * A * β * κ * (θ ^ 2) ^ (-β - 1)
    let μ := 1 / (4 ^ N * K₁ ^ N * θ ^ N)
    ENNReal.ofReal μ * volume (ball c (θ * (R - Real.sqrt (4 * ε * M_u)))) ≤
      volume ({x | TauCeti.PDE.infConvOn (closedBall c R) u ε x ≤ A * (θ ^ 2) ^ (-β)} ∩
        (ball c (θ * R) ∩ ball c R)) := by
  set N : ℕ := Fintype.card ι
  set n : ℝ := (N : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set β : ℝ := n * κ
  have hβ : 0 < β := by positivity
  set K₁ : ℝ := 2 * A * β * κ * (θ ^ 2) ^ (-β - 1)
  have hK₁ : 0 < K₁ := by positivity
  set μ : ℝ := 1 / (4 ^ N * K₁ ^ N * θ ^ N)
  set Rk : ℝ := R - Real.sqrt (4 * ε * M_u)
  have hRk_le : Rk ≤ R := sub_le_self R (Real.sqrt_nonneg _)
  have hcb_ne : (closedBall c R).Nonempty := ⟨c, mem_closedBall_self hR.le⟩
  set uk : EuclideanSpace ℝ ι → ℝ := TauCeti.PDE.infConvOn (closedBall c R) u ε
  set gk : EuclideanSpace ℝ ι → ℝ := fun y ↦ ((Rk ^ 2)⁻¹ * ‖y - c‖ ^ 2 + θ ^ 2) ^ (-β)
  set ψk : EuclideanSpace ℝ ι → ℝ := fun y ↦ A * gk y - A * (1 ^ 2 + θ ^ 2) ^ (-β)
  set vk : EuclideanSpace ℝ ι → ℝ := fun y ↦ ψk y - uk y
  set Cgk : ℝ := A * (2 * (Rk ^ 2)⁻¹ * β * (θ ^ 2) ^ (-β - 1))
  set Ck : ℝ := Cgk + 1 / ε
  set Kgk : ℝ := A * (2 * (Rk ^ 2)⁻¹ * β * (θ ^ 2) ^ (-β - 1) * (n * κ * lam))
  set hk : EuclideanSpace ℝ ι → ℝ := (ball c (θ * Rk)).indicator (fun _ ↦ Kgk)
  have hgk_c2 : ContDiff ℝ 2 gk := contDiff_iff_contDiffAt.mpr fun y ↦
    TauCeti.contDiffAt_rpow_mul_norm_sq_sub_add (by positivity) (by positivity) β
  have hψk_c2 : ContDiff ℝ 2 ψk := (contDiff_const.mul hgk_c2).sub contDiff_const
  have huk_nn : ∀ z, 0 ≤ uk z := fun z ↦ TauCeti.PDE.le_infConvOn_of_bdd hcb_ne hε hu_nn z
  have hvk_bdry : ∀ z ∈ sphere c Rk, vk z ≤ 0 := fun z hz ↦ by
    have hnorm : ‖z - c‖ = Rk := mem_sphere_iff_norm.mp hz
    have hgz : gk z = (1 ^ 2 + θ ^ 2) ^ (-β) := by
      simp only [gk, hnorm, one_pow, inv_mul_cancel₀ (pow_ne_zero 2 hRk.ne')]
    simp only [vk, ψk, hgz, sub_self, zero_sub, Left.neg_nonpos_iff]
    exact huk_nn z
  have hvk_conv : ConvexOn ℝ (closedBall c Rk) (fun x ↦ vk x + (Ck / 2) * ‖x‖ ^ 2) := by
    have h1 : ConvexOn ℝ Set.univ (fun y ↦ A * gk y + (Cgk / 2) * ‖y‖ ^ 2) :=
      convexOn_univ_barrier_add_sq (by positivity) (by positivity) hβ.le hA.le
    have h2 : ConvexOn ℝ Set.univ (fun y ↦ -(uk y - ‖y‖ ^ 2 / (2 * ε))) :=
      (TauCeti.PDE.concaveOn_infConvOn_sub_sq hcb_ne hε hu_nn).neg
    have h3 : ConvexOn ℝ Set.univ (fun _ : EuclideanSpace ℝ ι ↦ -A * (1 ^ 2 + θ ^ 2) ^ (-β)) :=
      convexOn_const _ convex_univ
    have hsum : ConvexOn ℝ Set.univ (fun y ↦ vk y + (Ck / 2) * ‖y‖ ^ 2) := by
      convert (h1.add h2).add h3 using 1
      ext y
      simp only [Pi.add_apply, vk, ψk, Ck]
      field_simp [hε.ne']
      ring
    exact hsum.subset (subset_univ _) (convex_closedBall c Rk)
  have huk_sup : TauCeti.PDE.IsEllipticViscositySupersolutionOn (ball c Rk)
      (pucciSuperOp lam Lam 0) uk :=
    isEllipticViscositySupersolutionOn_infConvOn hR hε hu_cont hMu hu_sup
  have hvk_sub_ball : TauCeti.PDE.IsEllipticViscositySubsolutionOn (ball c Rk)
      (pucciSubOp lam Lam (fun x ↦ -hk x)) vk :=
    isEllipticViscositySubsolutionOn_pucciSubOp_mono_rhs
      (fun x _ ↦ neg_indicator_le_pucciMin_barrier hlam hlamLam hLam hκ hRk hθ hA.le x)
      (isEllipticViscositySubsolutionOn_sub_of_c2_and_supersol isOpen_ball hlamLam
        hψk_c2.contDiffOn huk_sup)
  have huk_cont : Continuous uk :=
    TauCeti.PDE.continuous_infConvOn hcb_ne isBounded_closedBall hε hu_nn
  have hΩk_open : IsOpen {x ∈ ball c Rk | 0 < vk x} :=
    isOpen_ball.inter (isOpen_Ioi.preimage (hψk_c2.continuous.sub huk_cont))
  have hvk_sub : TauCeti.PDE.IsEllipticViscositySubsolutionOn {x ∈ ball c Rk | 0 < vk x}
      (pucciSubOp lam Lam (fun x ↦ -hk x)) vk :=
    hvk_sub_ball.mono hΩk_open fun _ hx ↦ hx.1
  have hx₀_Rk : x₀ ∈ ball c Rk := ball_subset_ball (by nlinarith) hx₀_τ'
  have hgk_x₀ : (τ' ^ 2 + θ ^ 2) ^ (-β) ≤ gk x₀ := by
    have hd : ‖x₀ - c‖ / Rk ≤ τ' := (div_le_iff₀ hRk).mpr (mem_ball_iff_norm.mp hx₀_τ').le
    have hge : gk x₀ = ((‖x₀ - c‖ / Rk) ^ 2 + θ ^ 2) ^ (-β) := by
      simp only [gk, div_pow, inv_mul_eq_div]
    rw [hge]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
  have huk_x₀ : uk x₀ ≤ 1 :=
    (TauCeti.PDE.infConvOn_le hε hu_nn
      (ball_subset_closedBall (ball_subset_ball hRk_le hx₀_Rk))).trans hux₀
  have hvk_x₀ : 1 ≤ vk x₀ := by
    dsimp only [vk, ψk]
    nlinarith [mul_le_mul_of_nonneg_left hgk_x₀ hA.le]
  have habp := volume_ball_le_setLIntegral_semiconvex_pucciSub hlam hlamLam hRk (by positivity)
    hvk_bdry hvk_conv (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) _) hvk_sub
    hx₀_Rk (zero_lt_one.trans_le hvk_x₀)
  have hrad : 1 / (4 * Rk) ≤ vk x₀ / (4 * Rk) :=
    div_le_div_of_nonneg_right hvk_x₀ (by positivity)
  have hK_div : Kgk / (n * lam) = K₁ * (Rk ^ 2)⁻¹ := by
    dsimp only [Kgk, K₁, β, n]
    field_simp [hn.ne', hlam.ne', hRk.ne']
  have hint_eq : ∀ x,
      ENNReal.ofReal ((hk x / (n * lam)) ^ N) =
        (ball c (θ * Rk)).indicator (fun _ ↦ ENNReal.ofReal ((K₁ * (Rk ^ 2)⁻¹) ^ N)) x :=
    fun x ↦ by
      by_cases hx : x ∈ ball c (θ * Rk)
      · simp [hk, hx, hK_div]
      · simp [hk, hx, Fintype.card_ne_zero, N]
  set S : Set (EuclideanSpace ℝ ι) :=
    {x | uk x ≤ A * (θ ^ 2) ^ (-β)} ∩ (ball c (θ * R) ∩ ball c R)
  have hrhs_le : ∫⁻ x in {x ∈ ball c Rk | 0 < vk x}, ENNReal.ofReal ((hk x / (n * lam)) ^ N) ≤
      ENNReal.ofReal ((K₁ * (Rk ^ 2)⁻¹) ^ N) * volume S := by
    have hcongr : ∫⁻ x in {x ∈ ball c Rk | 0 < vk x}, ENNReal.ofReal ((hk x / (n * lam)) ^ N) =
        ENNReal.ofReal ((K₁ * (Rk ^ 2)⁻¹) ^ N) *
          volume (ball c (θ * Rk) ∩ {x ∈ ball c Rk | 0 < vk x}) := by
      simp_rw [hint_eq]
      rw [lintegral_indicator_const measurableSet_ball, Measure.restrict_apply measurableSet_ball]
    rw [hcongr]
    refine mul_le_mul_right (measure_mono ?_) _
    rintro x ⟨hxθ, hxRk, hxpos⟩
    have hgk_le : gk x ≤ (θ ^ 2) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_left (by positivity))
        (by linarith)
    have huk_le : uk x ≤ A * (θ ^ 2) ^ (-β) := by
      dsimp only [vk, ψk] at hxpos
      have h1 : A * gk x ≤ A * (θ ^ 2) ^ (-β) := mul_le_mul_of_nonneg_left hgk_le hA.le
      have h2 : 0 < A * (1 ^ 2 + θ ^ 2) ^ (-β) := by positivity
      linarith
    exact ⟨huk_le, ball_subset_ball (by nlinarith) hxθ, ball_subset_ball hRk_le hxRk⟩
  have hvol_comb : ENNReal.ofReal ((K₁ * (Rk ^ 2)⁻¹) ^ N) *
      (ENNReal.ofReal μ * volume (ball c (θ * Rk))) ≤
      ENNReal.ofReal ((K₁ * (Rk ^ 2)⁻¹) ^ N) * volume S := by
    have hlhs_eq : ENNReal.ofReal ((K₁ * (Rk ^ 2)⁻¹) ^ N) *
        (ENNReal.ofReal μ * volume (ball c (θ * Rk))) =
        volume (ball (0 : EuclideanSpace ℝ ι) (1 / (4 * Rk))) := by
      rw [Measure.addHaar_ball_of_pos volume c (mul_pos hθ hRk), finrank_euclideanSpace,
        ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      conv_rhs =>
        rw [Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ ι)
          (show (0 : ℝ) < 1 / (4 * Rk) by positivity), finrank_euclideanSpace]
      congr 2
      dsimp only [μ, N]
      simp only [one_div, mul_pow, inv_pow, ← pow_mul]
      field_simp [hK₁.ne', hθ.ne', hRk.ne']
      rw [← pow_mul, mul_comm]
    rw [hlhs_eq]
    exact (measure_mono (ball_subset_ball hrad)).trans (habp.trans hrhs_le)
  have hpos_fac : ENNReal.ofReal ((K₁ * (Rk ^ 2)⁻¹) ^ N) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  exact (ENNReal.mul_le_mul_iff_right hpos_fac ENNReal.ofReal_ne_top).mp hvol_comb

/-- **Basic viscosity Krylov–Safonov measure estimate** (Caffarelli–Cabré, Lemma 4.5):
for `κ > 0`, `θ > 0`, and `0 < τ < 1`, there exist universal constants `M > 0` and `μ > 0`
(depending only on `ι, κ, θ, τ`) such that every continuous nonnegative viscosity supersolution
`u` of `pucciSuperOp lam Lam 0` on `B(c, R)` with `0 < lam ≤ Lam ≤ κ * lam` that satisfies
`u x ≤ 1` at some `x ∈ B(c, τ R)` obeys `μ * vol(B(c, θ R)) ≤ vol({u < M} ∩ B(c, θ R))`. -/
theorem exists_viscosity_measure_estimate
    {κ θ τ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hτ₀ : 0 < τ) (hτ : τ < 1) :
    ∃ M μ : ℝ, 0 < M ∧ 0 < μ ∧
      ∀ ⦃lam Lam R : ℝ⦄ ⦃c : EuclideanSpace ℝ ι⦄ ⦃u : EuclideanSpace ℝ ι → ℝ⦄,
        0 < R → 0 < lam → lam ≤ Lam → Lam ≤ κ * lam →
        ContinuousOn u (Metric.closedBall c R) →
        (∀ x ∈ Metric.closedBall c R, 0 ≤ u x) →
        TauCeti.PDE.IsEllipticViscositySupersolutionOn (Metric.ball c R)
          (pucciSuperOp lam Lam 0) u →
        (∃ x ∈ Metric.ball c (τ * R), u x ≤ 1) →
        ENNReal.ofReal μ * MeasureTheory.volume (Metric.ball c (θ * R)) ≤
          MeasureTheory.volume ({x | u x < M} ∩ Metric.ball c (θ * R)) := by
  set N : ℕ := Fintype.card ι
  set n : ℝ := (N : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set β : ℝ := n * κ
  have hβ : 0 < β := by positivity
  set τ' : ℝ := (τ + 1) / 2
  have hττ' : τ < τ' := by dsimp [τ']; linarith
  have hτ'1 : τ' < 1 := by dsimp [τ']; linarith
  have hτ'0 : 0 < τ' := hτ₀.trans hττ'
  have hG : (1 ^ 2 + θ ^ 2) ^ (-β) < (τ' ^ 2 + θ ^ 2) ^ (-β) :=
    Real.rpow_lt_rpow_of_neg (by positivity) (by nlinarith) (by linarith)
  set A : ℝ := 2 / ((τ' ^ 2 + θ ^ 2) ^ (-β) - (1 ^ 2 + θ ^ 2) ^ (-β))
  have hA : 0 < A := div_pos two_pos (sub_pos.mpr hG)
  have hAG : A * ((τ' ^ 2 + θ ^ 2) ^ (-β) - (1 ^ 2 + θ ^ 2) ^ (-β)) = 2 :=
    div_mul_cancel₀ 2 (sub_pos.mpr hG).ne'
  set M₀ : ℝ := A * (θ ^ 2) ^ (-β)
  have hM₀ : 0 < M₀ := by positivity
  set K₁ : ℝ := 2 * A * β * κ * (θ ^ 2) ^ (-β - 1)
  have hK₁ : 0 < K₁ := by positivity
  set μ : ℝ := 1 / (4 ^ N * K₁ ^ N * θ ^ N)
  have hμ : 0 < μ := by positivity
  refine ⟨M₀ + 1, μ, by linarith, hμ, ?_⟩
  intro lam Lam R c u hR hlam hlamLam hLam hu_cont hu_nn hu_sup ⟨x₀, hx₀, hux₀⟩
  have hcb_ne : (closedBall c R).Nonempty := ⟨c, mem_closedBall_self hR.le⟩
  obtain ⟨zmax, _, hzmax⟩ := (isCompact_closedBall c R).exists_isMaxOn hcb_ne hu_cont
  set M_u : ℝ := max (u zmax) 1
  have hMu_pos : 0 < M_u := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMu : ∀ z ∈ closedBall c R, |u z| ≤ M_u := fun z hz ↦ by
    rw [abs_of_nonneg (hu_nn z hz)]
    exact (hzmax hz).trans (le_max_left _ _)
  set δR : ℝ := (1 - τ / τ') * R
  have hτdiv : τ / τ' < 1 := (div_lt_one hτ'0).mpr hττ'
  have hδR_pos : 0 < δR := mul_pos (sub_pos.mpr hτdiv) hR
  set ε₀ : ℝ := δR ^ 2 / (8 * M_u)
  have hε₀ : 0 < ε₀ := by positivity
  set ε : ℕ → ℝ := fun k ↦ ε₀ / ((k : ℝ) + 1)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ div_pos hε₀ (by positivity)
  have hε_anti : Antitone ε := fun i j hij ↦
    div_le_div_of_nonneg_left hε₀.le (by positivity) (by gcongr)
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hε_nhdsGT : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_tendsto
      (Eventually.of_forall hε_pos)
  set Rseq : ℕ → ℝ := fun k ↦ R - Real.sqrt (4 * ε k * M_u)
  have hRseq_gt : ∀ k : ℕ, (τ / τ') * R < Rseq k := fun k ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hεk_le : ε k ≤ ε₀ := div_le_self hε₀.le hk1
    have hsq : 4 * ε k * M_u < δR ^ 2 := by
      have h1 : 4 * ε₀ * M_u = δR ^ 2 / 2 := by dsimp [ε₀]; field_simp [hMu_pos.ne']; ring
      nlinarith [sq_pos_of_pos hδR_pos]
    have hlt : Real.sqrt (4 * ε k * M_u) < δR := by
      calc Real.sqrt (4 * ε k * M_u) < Real.sqrt (δR ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
        _ = δR := Real.sqrt_sq hδR_pos.le
    dsimp only [Rseq, δR] at *; linarith
  have hRseq_pos : ∀ k : ℕ, 0 < Rseq k := fun k ↦ lt_trans (by positivity) (hRseq_gt k)
  set uk : ℕ → EuclideanSpace ℝ ι → ℝ := fun k ↦ TauCeti.PDE.infConvOn (closedBall c R) u (ε k)
  set S : ℕ → Set (EuclideanSpace ℝ ι) :=
    fun k ↦ {x | uk k x ≤ M₀} ∩ (ball c (θ * R) ∩ ball c R)
  have hstep (k : ℕ) : ENNReal.ofReal μ * volume (ball c (θ * Rseq k)) ≤ volume (S k) := by
    have hx₀_τ' : x₀ ∈ ball c (τ' * Rseq k) := by
      rw [mem_ball] at hx₀ ⊢
      have hmul : τ' * ((τ / τ') * R) < τ' * Rseq k := mul_lt_mul_of_pos_left (hRseq_gt k) hτ'0
      have heq : τ' * ((τ / τ') * R) = τ * R := by field_simp [hτ'0.ne']
      linarith
    exact measure_estimate_infConv_step hκ hθ hτ'1 hA hAG hlam hlamLam hLam hR (hε_pos k)
      (hRseq_pos k) hu_cont hu_nn hMu hu_sup hx₀_τ' hux₀
  have hS_meas : ∀ k : ℕ, MeasurableSet (S k) := fun k ↦
    (isClosed_Iic.preimage (TauCeti.PDE.continuous_infConvOn hcb_ne isBounded_closedBall
      (hε_pos k) hu_nn)).measurableSet.inter (isOpen_ball.inter isOpen_ball).measurableSet
  have hS_anti : Antitone S := fun i j hij x hx ↦
    ⟨(infConvOn_antitone_eps hcb_ne (hε_pos j) (hε_anti hij) hu_nn x).trans hx.1, hx.2⟩
  have hS_fin : volume (S 0) ≠ ⊤ :=
    ((measure_mono (inter_subset_right.trans inter_subset_right)).trans_lt
      measure_ball_lt_top).ne
  have hlim_rhs : Tendsto (fun k ↦ volume (S k)) atTop (𝓝 (volume (⋂ k, S k))) :=
    tendsto_measure_iInter_atTop (fun k ↦ (hS_meas k).nullMeasurableSet) hS_anti ⟨0, hS_fin⟩
  have hRseq_lim : Tendsto Rseq atTop (𝓝 R) := by
    have hcont : Continuous (fun t : ℝ ↦ R - Real.sqrt (4 * t * M_u)) := by fun_prop
    have hlim := (hcont.tendsto 0).comp hε_tendsto
    simpa only [Function.comp_def, mul_zero, zero_mul, Real.sqrt_zero, sub_zero] using hlim
  have hlim_lhs : Tendsto (fun k ↦ ENNReal.ofReal μ * volume (ball c (θ * Rseq k))) atTop
      (𝓝 (ENNReal.ofReal μ * volume (ball c (θ * R)))) := by
    have hvol_eq : ∀ k : ℕ,
        ENNReal.ofReal μ * volume (ball c (θ * Rseq k)) =
          ENNReal.ofReal (μ * (θ * Rseq k) ^ N) * volume (ball (0 : EuclideanSpace ℝ ι) 1) :=
      fun k ↦ by
        rw [Measure.addHaar_ball_of_pos volume c (mul_pos hθ (hRseq_pos k)),
          finrank_euclideanSpace, ← mul_assoc, ← ENNReal.ofReal_mul hμ.le]
    have hvol_R : ENNReal.ofReal μ * volume (ball c (θ * R)) =
        ENNReal.ofReal (μ * (θ * R) ^ N) * volume (ball (0 : EuclideanSpace ℝ ι) 1) := by
      rw [Measure.addHaar_ball_of_pos volume c (mul_pos hθ hR), finrank_euclideanSpace,
        ← mul_assoc, ← ENNReal.ofReal_mul hμ.le]
    simp_rw [hvol_eq]
    rw [hvol_R]
    have hcont : Continuous (fun r : ℝ ↦ ENNReal.ofReal (μ * (θ * r) ^ N)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    exact ENNReal.Tendsto.mul_const ((hcont.tendsto R).comp hRseq_lim)
      (Or.inr measure_ball_lt_top.ne)
  have hinter_le : ENNReal.ofReal μ * volume (ball c (θ * R)) ≤ volume (⋂ k, S k) :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hstep)
  refine hinter_le.trans (measure_mono fun x hx ↦ ?_)
  have hx0 : x ∈ S 0 := mem_iInter.mp hx 0
  have hx_cb : x ∈ closedBall c R := ball_subset_closedBall hx0.2.2
  have hconv : Tendsto (fun k ↦ uk k x) atTop (𝓝 (u x)) :=
    (TauCeti.PDE.tendsto_infConvOn hMu hx_cb (hu_cont x hx_cb)).comp hε_nhdsGT
  have hux : u x ≤ M₀ :=
    le_of_tendsto hconv (Eventually.of_forall fun k ↦ (mem_iInter.mp hx k).1)
  exact ⟨lt_of_le_of_lt hux (lt_add_one M₀), hx0.2.1⟩

end MeasureEstimate

/-! ### Section 2: Dyadic Power Decay and Concentric-Ball Weak `L^ε` Estimate -/

section WeakLEpsilon

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- One-step measure decay on a dyadic cube for homogeneous Pucci viscosity supersolutions. -/
private theorem exists_viscosity_dyadic_measure_step {κ : ℝ} (hκ : 0 < κ) :
    ∃ M δ : ℝ, 1 < M ∧ 0 < δ ∧ δ < 1 ∧
      ∀ ⦃lam Lam s R₀ : ℝ⦄ ⦃k : ℤ⦄ ⦃m : ι → ℤ⦄ ⦃c₀ : EuclideanSpace ℝ ι⦄
        ⦃u : EuclideanSpace ℝ ι → ℝ⦄, 0 < lam → lam ≤ Lam → Lam ≤ κ * lam → 0 < s →
        4 * 2 ^ k * √(Fintype.card ι) +
          dist (WithLp.toLp 2 fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k : EuclideanSpace ℝ ι) c₀ ≤ R₀ →
        ContinuousOn u (closedBall c₀ R₀) →
        (∀ x ∈ closedBall c₀ R₀, 0 ≤ u x) →
        TauCeti.PDE.IsEllipticViscositySupersolutionOn (ball c₀ R₀) (pucciSuperOp lam Lam 0) u →
        (∃ x ∈ ball (WithLp.toLp 2 fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k : EuclideanSpace ℝ ι)
          (2 * 2 ^ k * √(Fintype.card ι)), u x ≤ s) →
        volume ({y | M * s ≤ u (WithLp.toLp 2 y)} ∩ TauCeti.dyadicCube k m) ≤
          ENNReal.ofReal δ * volume (TauCeti.dyadicCube k m) := by
  set n := Fintype.card ι
  have hn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  obtain ⟨M, μ, hM, hμ, H⟩ := exists_viscosity_measure_estimate (ι := ι) hκ
    (θ := (8 * √(n : ℝ))⁻¹) (by positivity) (τ := 1 / 2) (by norm_num) (by norm_num)
  set ω₁ := (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal
  have hω₁ : 0 < ω₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  set ω := μ * ω₁ / 2 ^ n
  have hω : 0 < ω := by positivity
  refine ⟨max M 2, (1 + ω)⁻¹, lt_max_of_lt_right one_lt_two, by positivity,
    inv_lt_one_of_one_lt₀ (by linarith), ?_⟩
  intro lam Lam s R₀ k m c₀ u hlam hlamLam hLam hs hR₀ hcont hnn hsup ⟨x₀, hx₀, hux₀⟩
  set c : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k
  set R := 4 * 2 ^ k * √(n : ℝ)
  have hR : 0 < R := by positivity
  have hball : ball c R ⊆ ball c₀ R₀ := ball_subset_ball' hR₀
  have hcball : closedBall c R ⊆ closedBall c₀ R₀ := closedBall_subset_closedBall' hR₀
  have hθR : (8 * √(n : ℝ))⁻¹ * R = 2 ^ k / 2 := by dsimp [R]; field_simp; ring
  have hτR : 1 / 2 * R = 2 * 2 ^ k * √(n : ℝ) := by dsimp [R]; ring
  have hsup_s : TauCeti.PDE.IsEllipticViscositySupersolutionOn (ball c R)
      (pucciSuperOp lam Lam 0) (fun x ↦ s⁻¹ * u x) := by
    have h1 := isEllipticViscositySupersolutionOn_pucciSuperOp_smul hlamLam (inv_pos.mpr hs)
      (hsup.mono isOpen_ball hball)
    have h0 : (fun x : EuclideanSpace ℝ ι ↦ s⁻¹ * (0 : EuclideanSpace ℝ ι → ℝ) x) = 0 := by
      ext x; simp
    rwa [h0] at h1
  have key := H (u := fun x ↦ s⁻¹ * u x) hR hlam hlamLam hLam
    (continuousOn_const.mul (hcont.mono hcball))
    (fun x hx ↦ mul_nonneg (inv_nonneg.mpr hs.le) (hnn x (hcball hx))) hsup_s
    ⟨x₀, by rwa [hτR], by rw [inv_mul_le_iff₀ hs]; linarith⟩
  rw [hθR] at key
  set Y := ball c (2 ^ k / 2) ∩ (fun x ↦ s⁻¹ * u x) ⁻¹' Iio M
  have hYo : IsOpen Y := by
    refine ContinuousOn.isOpen_inter_preimage (f := fun x ↦ s⁻¹ * u x) ?_ isOpen_ball isOpen_Iio
    refine continuousOn_const.mul (hcont.mono (ball_subset_closedBall.trans
      ((closedBall_subset_closedBall ?_).trans hcball)))
    have hn1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos)
    dsimp [R]; nlinarith [zpow_pos (two_pos : (0 : ℝ) < 2) k]
  have hY : ENNReal.ofReal (ω * (2 ^ k) ^ n) ≤ volume (WithLp.toLp 2 ⁻¹' Y) := by
    rw [(PiLp.volume_preserving_toLp ι).measure_preimage hYo.measurableSet.nullMeasurableSet]
    refine le_of_eq_of_le ?_ ((le_of_eq (by rw [inter_comm]; rfl)).trans' key)
    rw [Measure.addHaar_ball_of_pos _ _ (by positivity), finrank_euclideanSpace,
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ ι))
        (r := 1)).ne, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hμ.le]
    congr 1
    simp only [ω, ω₁, n, div_pow]
    field_simp
  set X := {y | max M 2 * s ≤ u (WithLp.toLp 2 y)} ∩ TauCeti.dyadicCube k m
  have hXY : volume X + volume (WithLp.toLp 2 ⁻¹' Y) ≤ volume (TauCeti.dyadicCube k m) := by
    rw [← measure_union _ (hYo.measurableSet.preimage (PiLp.continuous_toLp 2 _).measurable)]
    · refine measure_mono (union_subset inter_subset_right fun y hy ↦ ?_)
      exact TauCeti.toLp_preimage_ball_subset_dyadicCube k m hy.1
    · refine disjoint_left.2 fun y hyX hyY ↦ ?_
      have h1 : s⁻¹ * u (WithLp.toLp 2 y) < M := hyY.2
      have h2 : max M 2 * s ≤ u (WithLp.toLp 2 y) := hyX.1
      rw [inv_mul_lt_iff₀ hs] at h1
      nlinarith [mul_le_mul_of_nonneg_right (le_max_left M 2) hs.le]
  rw [TauCeti.volume_dyadicCube] at hXY ⊢
  exact TauCeti.le_ofReal_inv_add_mul_of_add_le (by positivity) hω.le hY hXY

/-- Geometric superlevel-set decay on a dyadic cube for homogeneous Pucci supersolutions. -/
private theorem exists_viscosity_dyadic_geometric_decay {κ : ℝ} (hκ : 0 < κ) :
    ∃ M δ : ℝ, 1 < M ∧ 0 < δ ∧ δ < 1 ∧
      ∀ ⦃lam Lam R : ℝ⦄ ⦃k : ℤ⦄ ⦃m : ι → ℤ⦄ ⦃c : EuclideanSpace ℝ ι⦄
        ⦃u : EuclideanSpace ℝ ι → ℝ⦄,
        c = WithLp.toLp 2 (fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k) →
        4 * 2 ^ k * √(Fintype.card ι) ≤ R →
        0 < lam → lam ≤ Lam → Lam ≤ κ * lam →
        ContinuousOn u (closedBall c R) →
        (∀ x ∈ closedBall c R, 0 ≤ u x) →
        TauCeti.PDE.IsEllipticViscositySupersolutionOn (ball c R) (pucciSuperOp lam Lam 0) u →
        (∃ x ∈ ball c (2 * 2 ^ k * √(Fintype.card ι)), u x ≤ 1) →
        ∀ j : ℕ, volume ({x | M ^ (j + 1) ≤ u x} ∩ WithLp.ofLp ⁻¹' TauCeti.dyadicCube k m) ≤
          ENNReal.ofReal (δ ^ (j + 1)) *
            volume (WithLp.ofLp ⁻¹' TauCeti.dyadicCube k m : Set (EuclideanSpace ℝ ι)) := by
  obtain ⟨M, δ, hM, hδ0, hδ1, H⟩ := exists_viscosity_dyadic_measure_step (ι := ι) hκ
  refine ⟨M, δ, hM, hδ0, hδ1, ?_⟩
  intro lam Lam R k₀ m₀ c u hc hR hlam hlamLam hLam hcont hnn hsup hx j
  subst hc
  set Q₀ := TauCeti.dyadicCube k₀ m₀
  have hQ₀ : Q₀ ⊆ WithLp.toLp 2 ⁻¹' closedBall (WithLp.toLp 2 fun i ↦
      ((m₀ i : ℝ) + 2⁻¹) * 2 ^ k₀) R := fun y hy ↦ by
    have h := TauCeti.dist_toLp_lt_of_mem_dyadicCube hy (TauCeti.centre_mem_dyadicCube k₀ m₀)
    rw [mem_preimage, mem_closedBall]
    nlinarith [zpow_pos (two_pos : (0 : ℝ) < 2) k₀, Real.sqrt_nonneg (Fintype.card ι)]
  set A : ℕ → Set (ι → ℝ) := fun j ↦ {y | M ^ (j + 1) ≤ u (WithLp.toLp 2 y)} ∩ Q₀
  have hA : ∀ j, MeasurableSet (A j) := fun j ↦
    TauCeti.measurableSet_setOf_le_inter_dyadicCube isClosed_closedBall hcont hQ₀ _
  have hanti : Antitone A := fun i j hij ↦ inter_subset_inter_left _ fun y hy ↦
    (pow_le_pow_right₀ hM.le (by omega)).trans hy
  have hA0 : volume (A 0) ≤ ENNReal.ofReal δ * volume Q₀ := by
    have h := H (s := 1) hlam hlamLam hLam one_pos (by rw [dist_self, add_zero]; exact hR)
      hcont hnn hsup hx
    simpa [A] using h
  have hB : ∀ (j : ℕ) (k : ℤ) (m m' : ι → ℤ), k < k₀ → TauCeti.dyadicCube k m ⊆ Q₀ →
      TauCeti.dyadicCube k m ⊆ TauCeti.dyadicCube (k + 1) m' →
      ENNReal.ofReal δ * volume (TauCeti.dyadicCube k m) <
        volume (A (j + 1) ∩ TauCeti.dyadicCube k m) →
      TauCeti.dyadicCube (k + 1) m' ⊆ A j := by
    intro j k m m' hk hQ hQP hlt
    have hPQ₀ : TauCeti.dyadicCube (k + 1) m' ⊆ Q₀ :=
      (TauCeti.dyadicCube_subset_or_disjoint (by omega : k + 1 ≤ k₀) m' m₀).resolve_right
        (not_disjoint_iff_nonempty_inter.2
          ((TauCeti.dyadicCube_nonempty k m).mono (subset_inter hQP hQ)))
    by_contra hP
    obtain ⟨y, hyP, hyA⟩ := not_subset.1 hP
    have huy : u (WithLp.toLp 2 y) ≤ M ^ (j + 1) := (not_le.1 fun h ↦ hyA ⟨h, hPQ₀ hyP⟩).le
    have hw := TauCeti.centre_mem_dyadicCube k m
    have h2k : (2 : ℝ) ^ (k + 1) ≤ 2 ^ k₀ := zpow_le_zpow_right₀ one_le_two (by omega)
    have hn := Real.sqrt_nonneg (Fintype.card ι)
    have h₀ :=
      TauCeti.dist_toLp_lt_of_mem_dyadicCube (hQ hw) (TauCeti.centre_mem_dyadicCube k₀ m₀)
    have h₁ := TauCeti.dist_toLp_lt_of_mem_dyadicCube hyP (hQP hw)
    rw [zpow_add_one₀ two_ne_zero] at h2k h₁
    have hdist : 4 * 2 ^ k * √(Fintype.card ι) + dist (WithLp.toLp 2 fun i ↦
        ((m i : ℝ) + 2⁻¹) * 2 ^ k : EuclideanSpace ℝ ι) (WithLp.toLp 2 fun i ↦
          ((m₀ i : ℝ) + 2⁻¹) * 2 ^ k₀) ≤ 4 * 2 ^ k₀ * √(Fintype.card ι) := by
      nlinarith [mul_le_mul_of_nonneg_right h2k hn,
        mul_nonneg (zpow_pos (two_pos : (0 : ℝ) < 2) k₀).le hn]
    have hy : dist (WithLp.toLp 2 y : EuclideanSpace ℝ ι)
        (WithLp.toLp 2 fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k) < 2 * 2 ^ k * √(Fintype.card ι) := by
      nlinarith [mul_le_mul_of_nonneg_right h2k hn]
    have hstep := H (s := M ^ (j + 1)) hlam hlamLam hLam (by positivity)
      (hdist.trans hR) hcont hnn hsup ⟨_, hy, huy⟩
    refine (hlt.trans_le ((measure_mono ?_).trans hstep)).false
    rintro x ⟨⟨hx, -⟩, hxQ⟩
    exact ⟨by rwa [← pow_succ'], hxQ⟩
  have hdecay := TauCeti.volume_le_pow_mul_volume_dyadicCube
    (fun j ↦ (hA j).nullMeasurableSet) hanti (ENNReal.ofReal_lt_one.2 hδ1)
    inter_subset_right hA0 hB j
  have hpre : {x | M ^ (j + 1) ≤ u x} ∩ WithLp.ofLp ⁻¹' Q₀ = WithLp.ofLp ⁻¹' A j := by
    ext x; simp [A]
  rw [hpre, (PiLp.volume_preserving_ofLp ι).measure_preimage (hA j).nullMeasurableSet,
    (PiLp.volume_preserving_ofLp ι).measure_preimage
      (TauCeti.measurableSet_dyadicCube k₀ m₀).nullMeasurableSet, ENNReal.ofReal_pow hδ0.le]
  exact hdecay

/-- **Dyadic power decay (weak `L^ε` estimate)** for homogeneous Pucci viscosity supersolutions
(Caffarelli–Cabré, Lemma 4.6): for `κ > 0`, there exist `C > 0` and `ε > 0` depending only on
`ι` and `κ` such that every continuous nonnegative `pucciSuperOp lam Lam 0` viscosity
supersolution `u` on `B(c, R)` around the centre `c` of a dyadic cube `Q₀` of side `2^k` with
`R ≥ 4 · 2^k √n` and `inf_{B(c, 2 · 2^k √n)} u ≤ 1` satisfies
`vol({u ≥ t} ∩ Q₀) ≤ C t^(-ε) vol(Q₀)` for all `t > 0`. -/
theorem exists_viscosity_dyadic_power_decay {κ : ℝ} (hκ : 0 < κ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ ⦃lam Lam R : ℝ⦄ ⦃k : ℤ⦄ ⦃m : ι → ℤ⦄ ⦃c : EuclideanSpace ℝ ι⦄
        ⦃u : EuclideanSpace ℝ ι → ℝ⦄,
        c = WithLp.toLp 2 (fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k) →
        4 * 2 ^ k * √(Fintype.card ι) ≤ R →
        0 < lam → lam ≤ Lam → Lam ≤ κ * lam →
        ContinuousOn u (Metric.closedBall c R) →
        (∀ x ∈ Metric.closedBall c R, 0 ≤ u x) →
        TauCeti.PDE.IsEllipticViscositySupersolutionOn (Metric.ball c R)
          (pucciSuperOp lam Lam 0) u →
        (∃ x ∈ Metric.ball c (2 * 2 ^ k * √(Fintype.card ι)), u x ≤ 1) →
        ∀ ⦃t : ℝ⦄, 0 < t →
          MeasureTheory.volume ({x | t ≤ u x} ∩ WithLp.ofLp ⁻¹' TauCeti.dyadicCube k m) ≤
            ENNReal.ofReal (C * t ^ (-ε)) *
              MeasureTheory.volume
                (WithLp.ofLp ⁻¹' TauCeti.dyadicCube k m : Set (EuclideanSpace ℝ ι)) := by
  obtain ⟨M, δ, hM, hδ0, hδ1, H⟩ := exists_viscosity_dyadic_geometric_decay (ι := ι) hκ
  have hlog : Real.logb M δ < 0 := Real.logb_neg hM hδ0 hδ1
  have hMδ : M ^ Real.logb M δ = δ := Real.rpow_logb (by linarith) hM.ne' hδ0
  refine ⟨δ⁻¹, -Real.logb M δ, inv_pos.2 hδ0, neg_pos.2 hlog, ?_⟩
  intro lam Lam R k m c u hc hR hlam hlamLam hLam hcont hnn hsup hx t ht
  set N := ⌊Real.logb M t⌋₊
  have htN : t ≤ M ^ (N + 1) := by
    have h := Nat.lt_floor_add_one (Real.logb M t)
    rw [Real.logb_lt_iff_lt_rpow hM ht] at h
    exact_mod_cast h.le
  have hδN : δ ^ N ≤ δ⁻¹ * t ^ (-(-Real.logb M δ)) := by
    rw [neg_neg]
    calc δ ^ N = δ⁻¹ * (M ^ Real.logb M δ) ^ (N + 1) := by
          rw [hMδ, pow_succ']; field_simp
      _ ≤ δ⁻¹ * t ^ Real.logb M δ := by
          rw [Real.rpow_pow_comm (by linarith)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht htN hlog.le)
            (inv_pos.2 hδ0).le
  have hvol : volume ({x | t ≤ u x} ∩ WithLp.ofLp ⁻¹' TauCeti.dyadicCube k m) ≤
      ENNReal.ofReal (δ ^ N) *
        volume (WithLp.ofLp ⁻¹' TauCeti.dyadicCube k m : Set (EuclideanSpace ℝ ι)) := by
    cases hN : N with
    | zero =>
      rw [pow_zero, ENNReal.ofReal_one, one_mul]
      exact measure_mono inter_subset_right
    | succ j =>
      have hMt : M ^ (j + 1) ≤ t := by
        have hN0 : 0 < N := by rw [hN]; exact j.succ_pos
        have h : (N : ℝ) ≤ Real.logb M t :=
          Nat.floor_le (zero_le_one.trans (Nat.floor_pos.1 hN0))
        rw [Real.le_logb_iff_rpow_le hM ht, hN] at h
        exact_mod_cast h
      exact (measure_mono (inter_subset_inter_left _ (ofPred_subset_ofPred.2 fun _ hx ↦
        hMt.trans hx))).trans (H hc hR hlam hlamLam hLam hcont hnn hsup hx j)
  exact hvol.trans (by gcongr)

omit [Nonempty ι] in
/-- Translation invariance of `pucciSuperOp lam Lam 0` viscosity supersolutions. -/
private lemma isEllipticViscositySupersolutionOn_pucciSuperOp_comp_add_right
    {Ω Ω' : Set (EuclideanSpace ℝ ι)} (hΩ' : IsOpen Ω') {lam Lam : ℝ}
    {h : EuclideanSpace ℝ ι} {u : EuclideanSpace ℝ ι → ℝ}
    (hmap : ∀ y ∈ Ω', y + h ∈ Ω)
    (hu : TauCeti.PDE.IsEllipticViscositySupersolutionOn Ω (pucciSuperOp lam Lam 0) u) :
    TauCeti.PDE.IsEllipticViscositySupersolutionOn Ω' (pucciSuperOp lam Lam 0)
      (fun y ↦ u (y + h)) := by
  rw [TauCeti.PDE.isEllipticViscositySupersolutionOn_iff] at hu ⊢
  intro y₀ hy₀ φ hφ htouch
  obtain ⟨heq, δ₁, hδ₁, hle⟩ := TauCeti.PDE.touchesFromBelow_iff.mp htouch
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.isOpen_iff.mp hΩ' y₀ hy₀
  set ψ : EuclideanSpace ℝ ι → ℝ := fun z ↦ φ (z + (-h))
  have hshift : (y₀ + h) + (-h) = y₀ := by abel
  have hψ : ContDiffAt ℝ 2 ψ (y₀ + h) := by
    have hφ' : ContDiffAt ℝ 2 φ ((y₀ + h) + (-h)) := by rwa [hshift]
    exact hφ'.comp (y₀ + h) (contDiffAt_id.add contDiffAt_const)
  have htouch' : TauCeti.PDE.TouchesFromBelow Ω u ψ (y₀ + h) := by
    rw [TauCeti.PDE.touchesFromBelow_iff]
    refine ⟨by simp only [ψ, hshift, heq], min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z _ hz ↦ ?_⟩
    have hdiff : (z + (-h)) - y₀ = z - (y₀ + h) := by abel
    have hmem : z + (-h) ∈ Ω' := hball (by
      rw [mem_ball, dist_eq_norm, hdiff]
      exact lt_of_lt_of_le hz (min_le_right _ _))
    have h1 := hle hmem (by rw [hdiff]; exact lt_of_lt_of_le hz (min_le_left _ _))
    have hcancel : (z + (-h)) + h = z := by abel
    simpa only [ψ, hcancel] using h1
  have hhess : TauCeti.PDE.ellipticHessianMatrix ψ (y₀ + h) =
      TauCeti.PDE.ellipticHessianMatrix φ y₀ := by
    ext i j
    have h1 : fderiv ℝ ψ = fun z ↦ fderiv ℝ φ (z + (-h)) :=
      funext fun z ↦ fderiv_comp_add_right (-h)
    simp only [TauCeti.PDE.ellipticHessianMatrix_apply, h1, fderiv_comp_add_right, hshift]
  simpa only [pucciSuperOp_apply, Pi.zero_apply, hhess] using hu (hmap y₀ hy₀) hψ htouch'

/-- **Concentric-ball weak `L^ε` estimate** for homogeneous Pucci viscosity supersolutions:
for `κ > 0`, there exist `C > 0` and `ε > 0` depending only on `ι` and `κ` such that every
continuous nonnegative `pucciSuperOp lam Lam 0` viscosity supersolution `u` on
`B(c, 16 √n r)` with `0 < lam ≤ Lam ≤ κ * lam` and `inf_{B(c, r)} u ≤ s` (`s > 0`) obeys
`vol({u ≥ t s} ∩ B(c, r)) ≤ C t^(-ε) vol(B(c, r))` for all `t > 0`. -/
theorem exists_viscosity_ball_weak_lepsilon {κ : ℝ} (hκ : 0 < κ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ ⦃lam Lam r : ℝ⦄ ⦃c : EuclideanSpace ℝ ι⦄ ⦃u : EuclideanSpace ℝ ι → ℝ⦄,
        0 < lam → lam ≤ Lam → Lam ≤ κ * lam → 0 < r →
        ContinuousOn u (Metric.closedBall c (16 * √(Fintype.card ι : ℝ) * r)) →
        (∀ x ∈ Metric.closedBall c (16 * √(Fintype.card ι : ℝ) * r), 0 ≤ u x) →
        TauCeti.PDE.IsEllipticViscositySupersolutionOn
          (Metric.ball c (16 * √(Fintype.card ι : ℝ) * r)) (pucciSuperOp lam Lam 0) u →
        ∀ ⦃s : ℝ⦄, 0 < s → (∃ x ∈ Metric.ball c r, u x ≤ s) → ∀ ⦃t : ℝ⦄, 0 < t →
          MeasureTheory.volume ({x | t * s ≤ u x} ∩ Metric.ball c r) ≤
            ENNReal.ofReal (C * t ^ (-ε)) * MeasureTheory.volume (Metric.ball c r) := by
  let d := Fintype.card ι
  have hd_pos : 0 < d := Fintype.card_pos
  obtain ⟨C₀, ε, hC₀, hε, hKS⟩ := exists_viscosity_dyadic_power_decay (ι := ι) hκ
  set ω₁ : ℝ := (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal
  have hω₁_pos : 0 < ω₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨C₀ * ((4 : ℝ) ^ d / ω₁), ε, by positivity, hε, ?_⟩
  intro lam Lam r x₀ u hlam hlamLam hLam hr hcont hnn hsup s hs ⟨x₁, hx₁, hux₁⟩ t ht
  set k : ℤ := ⌈Real.logb 2 (2 * r)⌉
  have h2r : 0 < 2 * r := by linarith
  have hk_lo : 2 * r ≤ (2 : ℝ) ^ k := by
    have h := Real.rpow_le_rpow_of_exponent_le one_le_two (Int.le_ceil (Real.logb 2 (2 * r)))
    rwa [Real.rpow_logb two_pos (by norm_num) h2r, Real.rpow_intCast] at h
  have hk_hi : (2 : ℝ) ^ k < 4 * r := by
    have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (Int.ceil_lt_add_one (Real.logb 2 (2 * r)))
    rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_logb two_pos (by norm_num) h2r,
      Real.rpow_intCast] at h
    linarith
  set m₀ : ι → ℤ := fun _ ↦ 0
  set c : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ ((m₀ i : ℝ) + 2⁻¹) * (2 : ℝ) ^ k
  set R : ℝ := 4 * (2 : ℝ) ^ k * √(d : ℝ)
  set h : EuclideanSpace ℝ ι := x₀ - c
  have hR_le : R ≤ 16 * √(d : ℝ) * r := by dsimp [R]; nlinarith [Real.sqrt_nonneg d]
  have hdist (y : EuclideanSpace ℝ ι) : dist (y + h) x₀ = dist y c := by
    simp only [h, dist_eq_norm]; congr 1; abel
  have hmap : ∀ y ∈ ball c R, y + h ∈ ball x₀ (16 * √(d : ℝ) * r) := fun y hy ↦ by
    rw [mem_ball, hdist]; exact (mem_ball.mp hy).trans_le hR_le
  have hmap_cb : ∀ y ∈ closedBall c R, y + h ∈ closedBall x₀ (16 * √(d : ℝ) * r) := fun y hy ↦ by
    rw [mem_closedBall, hdist]; exact (mem_closedBall.mp hy).trans hR_le
  set u' : EuclideanSpace ℝ ι → ℝ := fun y ↦ s⁻¹ * u (y + h)
  have hsup' : TauCeti.PDE.IsEllipticViscositySupersolutionOn (ball c R)
      (pucciSuperOp lam Lam 0) u' := by
    have htr :=
      isEllipticViscositySupersolutionOn_pucciSuperOp_comp_add_right isOpen_ball hmap hsup
    have hsc := isEllipticViscositySupersolutionOn_pucciSuperOp_smul hlamLam (inv_pos.mpr hs) htr
    have h0 : (fun x : EuclideanSpace ℝ ι ↦ s⁻¹ * (0 : EuclideanSpace ℝ ι → ℝ) x) = 0 := by
      ext x; simp
    rwa [h0] at hsc
  have hy₁ : ∃ y ∈ ball c (2 * (2 : ℝ) ^ k * √(d : ℝ)), u' y ≤ 1 := by
    refine ⟨x₁ - h, ?_, by simp only [u', sub_add_cancel]; rwa [inv_mul_le_iff₀ hs, mul_one]⟩
    rw [mem_ball, show dist (x₁ - h) c = dist x₁ x₀ by simp only [h, dist_eq_norm]; congr 1; abel]
    exact (mem_ball.mp hx₁).trans_le
      (by nlinarith [Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hd_pos)])
  have hdec := hKS (lam := lam) (Lam := Lam) (R := R) (k := k) (m := m₀) (c := c) (u := u')
    rfl le_rfl hlam hlamLam hLam
    (continuousOn_const.mul
      (hcont.comp (continuous_id.add continuous_const).continuousOn hmap_cb))
    (fun y hy ↦ mul_nonneg (inv_nonneg.mpr hs.le) (hnn _ (hmap_cb y hy))) hsup' hy₁ ht
  have hvol_eq : volume ({x | t * s ≤ u x} ∩ ball x₀ r) = volume ({y | t ≤ u' y} ∩ ball c r) := by
    rw [show {y | t ≤ u' y} ∩ ball c r = (fun y ↦ y + h) ⁻¹' ({x | t * s ≤ u x} ∩ ball x₀ r) by
      ext y
      simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_ball, u', hdist]
      rw [le_inv_mul_iff₀ hs, mul_comm s t], measure_preimage_add_right volume h]
  have hcube_le : volume (WithLp.ofLp ⁻¹' TauCeti.dyadicCube k m₀ : Set (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal ((4 : ℝ) ^ d / ω₁) * volume (ball x₀ r) := by
    rw [(PiLp.volume_preserving_ofLp ι).measure_preimage
        (TauCeti.measurableSet_dyadicCube k m₀).nullMeasurableSet, TauCeti.volume_dyadicCube,
      Measure.addHaar_ball volume x₀ hr.le, ← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
      finrank_euclideanSpace, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      calc ((2 : ℝ) ^ k) ^ d ≤ (4 * r) ^ d := pow_le_pow_left₀ (zpow_pos two_pos k).le hk_hi.le d
        _ = (4 : ℝ) ^ d / ω₁ * (r ^ d * ω₁) := by rw [mul_pow]; field_simp [hω₁_pos.ne'])
  rw [hvol_eq]
  have hsub_cube : ball c r ⊆ WithLp.ofLp ⁻¹' TauCeti.dyadicCube k m₀ := fun y hy ↦
    TauCeti.toLp_preimage_ball_subset_dyadicCube k m₀ (ball_subset_ball (by linarith) hy)
  exact ((measure_mono (inter_subset_inter_right _ hsub_cube)).trans hdec).trans
    ((mul_le_mul_right hcube_le _).trans_eq (by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring))

end WeakLEpsilon

/-! ### Section 3: Oscillation Reduction and Interior Hölder Regularity for `S(λ, Λ, 0)` -/

section HolderRegularity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **One-step oscillation reduction** for continuous viscosity solutions in `S(λ, Λ, 0)`
(Caffarelli–Cabré, Proposition 4.10): for `κ > 0`, there exists `γ ∈ (0, 1)` depending only on
`ι` and `κ` such that every continuous `u` on `B(c, R)` with `m ≤ u ≤ M` solving both
`pucciSuperOp lam Lam 0` (supersolution) and `pucciSubOp lam Lam 0` (subsolution) with
`0 < lam ≤ Lam ≤ κ * lam` satisfies `m' ≤ u ≤ M'` on `B(c, R / (32 √n))` for some
`m ≤ m'`, `M' ≤ M` with `M' - m' ≤ (1 - γ) * (M - m)`. -/
theorem exists_viscosity_oscillation_reduction {κ : ℝ} (hκ : 0 < κ) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      ∀ ⦃lam Lam R m M : ℝ⦄ ⦃c : EuclideanSpace ℝ ι⦄ ⦃u : EuclideanSpace ℝ ι → ℝ⦄,
        0 < lam → lam ≤ Lam → Lam ≤ κ * lam → 0 < R → m ≤ M →
        ContinuousOn u (Metric.ball c R) →
        (∀ x ∈ Metric.ball c R, m ≤ u x ∧ u x ≤ M) →
        TauCeti.PDE.IsEllipticViscositySupersolutionOn (Metric.ball c R)
          (pucciSuperOp lam Lam 0) u →
        TauCeti.PDE.IsEllipticViscositySubsolutionOn (Metric.ball c R)
          (pucciSubOp lam Lam 0) u →
        ∃ m' M' : ℝ, m ≤ m' ∧ M' ≤ M ∧ M' - m' ≤ (1 - γ) * (M - m) ∧
          ∀ x ∈ Metric.ball c (R / (32 * √(Fintype.card ι : ℝ))), m' ≤ u x ∧ u x ≤ M' := by
  set n := Fintype.card ι
  have hn1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  have hns : 0 < √(n : ℝ) := by positivity
  obtain ⟨C, ε, hC, hε, hweak⟩ := exists_viscosity_ball_weak_lepsilon (ι := ι) hκ
  set s₀ : ℝ := min (1 / 2) ((1 / (4 * C)) ^ ε⁻¹)
  have hs₀_pos : 0 < s₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hs₀_le : s₀ ≤ 1 / 2 := min_le_left _ _
  have hCs₀ : C * s₀ ^ ε < 1 / 2 := by
    have hpow : s₀ ^ ε ≤ 1 / (4 * C) := by
      calc s₀ ^ ε ≤ ((1 / (4 * C)) ^ ε⁻¹) ^ ε :=
            Real.rpow_le_rpow hs₀_pos.le (min_le_right _ _) hε.le
        _ = 1 / (4 * C) := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hε.ne', Real.rpow_one]
    have h1 : C * s₀ ^ ε ≤ C * (1 / (4 * C)) := mul_le_mul_of_nonneg_left hpow hC.le
    have h2 : C * (1 / (4 * C)) = 1 / 4 := by field_simp [hC.ne']
    linarith
  set γ : ℝ := s₀ / 2
  have hγ0 : 0 < γ := by positivity
  refine ⟨γ, hγ0, by dsimp [γ]; linarith, ?_⟩
  intro lam Lam R m M c u hlam hlamLam hLam hR hmM hcont hbounds hsup hsub
  set r : ℝ := R / (32 * √(n : ℝ))
  have hr : 0 < r := by positivity
  have hr_le : r ≤ R := div_le_self hR.le (by nlinarith)
  rcases eq_or_lt_of_le hmM with rfl | hlt
  · exact ⟨m, m, le_rfl, le_rfl, by simp, fun x hx ↦ hbounds x (ball_subset_ball hr_le hx)⟩
  set ω : ℝ := (M - m) / 2
  have hω : 0 < ω := by dsimp [ω]; linarith
  have hrad_eq : 16 * √(n : ℝ) * r = R / 2 := by
    dsimp [r]; field_simp [hns.ne']; ring
  have hcb_sub : closedBall c (16 * √(n : ℝ) * r) ⊆ ball c R := by
    rw [hrad_eq]
    exact closedBall_subset_ball (by linarith)
  have hball_sub : ball c (16 * √(n : ℝ) * r) ⊆ ball c R := ball_subset_closedBall.trans hcb_sub
  set w₁ : EuclideanSpace ℝ ι → ℝ := fun x ↦ ω⁻¹ * (u x - m)
  set w₂ : EuclideanSpace ℝ ι → ℝ := fun x ↦ ω⁻¹ * (M - u x)
  have hw_lower : ∀ (w : EuclideanSpace ℝ ι → ℝ),
      ContinuousOn w (closedBall c (16 * √(n : ℝ) * r)) →
      (∀ x ∈ closedBall c (16 * √(n : ℝ) * r), 0 ≤ w x) →
      TauCeti.PDE.IsEllipticViscositySupersolutionOn (ball c (16 * √(n : ℝ) * r))
        (pucciSuperOp lam Lam 0) w →
      ENNReal.ofReal (1 / 2) * volume (ball c r) ≤ volume ({x | 1 ≤ w x} ∩ ball c r) →
      ∀ x ∈ ball c r, s₀ ≤ w x := fun w hw_c hw_nn hw_sup hvol_ge x hx ↦ by
    by_contra hnot
    push Not at hnot
    have hdec := hweak hlam hlamLam hLam hr hw_c hw_nn hw_sup hs₀_pos ⟨x, hx, hnot.le⟩
      (inv_pos.mpr hs₀_pos)
    have hmul1 : s₀⁻¹ * s₀ = 1 := inv_mul_cancel₀ hs₀_pos.ne'
    have hrpow : (s₀⁻¹) ^ (-ε) = s₀ ^ ε := by
      rw [Real.inv_rpow hs₀_pos.le, Real.rpow_neg hs₀_pos.le, inv_inv]
    rw [hmul1, hrpow] at hdec
    have hle := hvol_ge.trans hdec
    have hvol_ne0 : volume (ball c r) ≠ 0 := (measure_ball_pos volume c hr).ne'
    have hcmp := (ENNReal.mul_le_mul_iff_left hvol_ne0 measure_ball_lt_top.ne).mp hle
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcmp
    linarith
  have hw1_c : ContinuousOn w₁ (closedBall c (16 * √(n : ℝ) * r)) :=
    continuousOn_const.mul ((hcont.mono hcb_sub).sub continuousOn_const)
  have hw2_c : ContinuousOn w₂ (closedBall c (16 * √(n : ℝ) * r)) :=
    continuousOn_const.mul (continuousOn_const.sub (hcont.mono hcb_sub))
  have hw1_nn : ∀ x ∈ closedBall c (16 * √(n : ℝ) * r), 0 ≤ w₁ x := fun x hx ↦
    mul_nonneg (inv_nonneg.mpr hω.le) (sub_nonneg.mpr (hbounds x (hcb_sub hx)).1)
  have hw2_nn : ∀ x ∈ closedBall c (16 * √(n : ℝ) * r), 0 ≤ w₂ x := fun x hx ↦
    mul_nonneg (inv_nonneg.mpr hω.le) (sub_nonneg.mpr (hbounds x (hcb_sub hx)).2)
  have hw1_sup : TauCeti.PDE.IsEllipticViscositySupersolutionOn (ball c (16 * √(n : ℝ) * r))
      (pucciSuperOp lam Lam 0) w₁ := by
    have h1 := isEllipticViscositySupersolutionOn_pucciSuperOp_sub_const m
      (hsup.mono isOpen_ball hball_sub)
    have h2 := isEllipticViscositySupersolutionOn_pucciSuperOp_smul hlamLam (inv_pos.mpr hω) h1
    have h0 : (fun x : EuclideanSpace ℝ ι ↦ ω⁻¹ * (0 : EuclideanSpace ℝ ι → ℝ) x) = 0 := by
      ext x; simp
    rwa [h0] at h2
  have hw2_sup : TauCeti.PDE.IsEllipticViscositySupersolutionOn (ball c (16 * √(n : ℝ) * r))
      (pucciSuperOp lam Lam 0) w₂ := by
    have hneg : TauCeti.PDE.IsEllipticViscositySupersolutionOn (ball c (16 * √(n : ℝ) * r))
        (pucciSuperOp lam Lam 0) (-u) := by
      have h1 := (isEllipticViscositySupersolutionOn_pucciSuperOp_neg_iff hlamLam).mpr
        (hsub.mono isOpen_ball hball_sub)
      rwa [neg_zero] at h1
    have hadd := isEllipticViscositySupersolutionOn_pucciSuperOp_add_const M hneg
    have hsc := isEllipticViscositySupersolutionOn_pucciSuperOp_smul hlamLam (inv_pos.mpr hω) hadd
    have h0 : (fun x : EuclideanSpace ℝ ι ↦ ω⁻¹ * (0 : EuclideanSpace ℝ ι → ℝ) x) = 0 := by
      ext x; simp
    have hfn : (fun x ↦ ω⁻¹ * ((-u) x + M)) = w₂ := by
      ext x; simp only [w₂, Pi.neg_apply]; ring
    rwa [h0, hfn] at hsc
  have hcov : ball c r ⊆ ({x | 1 ≤ w₁ x} ∩ ball c r) ∪ ({x | 1 ≤ w₂ x} ∩ ball c r) :=
    fun x hx ↦ by
      have hsum : w₁ x + w₂ x = 2 := by
        dsimp only [w₁, w₂, ω]; field_simp [show M - m ≠ 0 by linarith]; ring
      rcases le_or_gt 1 (w₁ x) with h1 | h1
      · exact Or.inl ⟨h1, hx⟩
      · have h2 : 1 ≤ w₂ x := by linarith
        exact Or.inr ⟨h2, hx⟩
  have hsum_vol : volume (ball c r) ≤
      volume ({x | 1 ≤ w₁ x} ∩ ball c r) + volume ({x | 1 ≤ w₂ x} ∩ ball c r) :=
    (measure_mono hcov).trans (measure_union_le _ _)
  have hsplit : ENNReal.ofReal (1 / 2) * volume (ball c r) ≤ volume ({x | 1 ≤ w₁ x} ∩ ball c r) ∨
      ENNReal.ofReal (1 / 2) * volume (ball c r) ≤ volume ({x | 1 ≤ w₂ x} ∩ ball c r) := by
    by_contra hboth
    push Not at hboth
    have hlt_sum := ENNReal.add_lt_add hboth.1 hboth.2
    have hhalf : ENNReal.ofReal (1 / 2) * volume (ball c r) +
        ENNReal.ofReal (1 / 2) * volume (ball c r) = volume (ball c r) := by
      rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [hhalf] at hlt_sum
    exact not_lt_of_ge hsum_vol hlt_sum
  rcases hsplit with h1 | h2
  · have hge := hw_lower w₁ hw1_c hw1_nn hw1_sup h1
    refine ⟨m + γ * (M - m), M, by nlinarith [hγ0, hlt], le_rfl, le_of_eq (by ring),
      fun x hx ↦ ?_⟩
    have hx1 := hge x hx
    dsimp only [w₁] at hx1
    rw [le_inv_mul_iff₀ hω] at hx1
    exact ⟨by dsimp [γ, ω] at hx1 ⊢; linarith, (hbounds x (ball_subset_ball hr_le hx)).2⟩
  · have hge := hw_lower w₂ hw2_c hw2_nn hw2_sup h2
    refine ⟨m, M - γ * (M - m), le_rfl, by nlinarith [hγ0, hlt], le_of_eq (by ring),
      fun x hx ↦ ?_⟩
    have hx2 := hge x hx
    dsimp only [w₂] at hx2
    rw [le_inv_mul_iff₀ hω] at hx2
    exact ⟨(hbounds x (ball_subset_ball hr_le hx)).1, by dsimp [γ, ω] at hx2 ⊢; linarith⟩

/-- **Interior Hölder regularity for `S(λ, Λ, 0)`** (Caffarelli–Cabré, Proposition 4.10):
for `0 < lam ≤ Lam`, there exist universal constants `α₀ ∈ (0, 1)` and `C₀ > 0` depending only on
`ι, lam, Lam` such that every bounded continuous viscosity solution `u` in `S(λ, Λ, 0)` on
`B(c, R)` (`|u| ≤ M` on `B(c, R)`) satisfies
`|u x - u y| ≤ C₀ * M * (‖x - y‖ / R) ^ α₀` for all `x, y ∈ B(c, R / 2)`. -/
theorem exists_viscosity_pucci_holder
    {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ α₀ C₀ : ℝ, 0 < α₀ ∧ α₀ < 1 ∧ 0 < C₀ ∧
      ∀ ⦃c : EuclideanSpace ℝ ι⦄ ⦃R M : ℝ⦄ ⦃u : EuclideanSpace ℝ ι → ℝ⦄,
        0 < R → 0 ≤ M →
        ContinuousOn u (Metric.ball c R) →
        (∀ x ∈ Metric.ball c R, |u x| ≤ M) →
        TauCeti.PDE.IsEllipticViscositySupersolutionOn (Metric.ball c R)
          (pucciSuperOp lam Lam 0) u →
        TauCeti.PDE.IsEllipticViscositySubsolutionOn (Metric.ball c R)
          (pucciSubOp lam Lam 0) u →
        ∀ x ∈ Metric.ball c (R / 2), ∀ y ∈ Metric.ball c (R / 2),
          |u x - u y| ≤ C₀ * M * (‖x - y‖ / R) ^ α₀ := by
  set n := Fintype.card ι
  have hn1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  have hns : 0 < √(n : ℝ) := by positivity
  set κ : ℝ := Lam / lam
  have hκ : 0 < κ := div_pos (hlam.trans_le hlamLam) hlam
  have hLam : Lam ≤ κ * lam := by dsimp [κ]; rw [div_mul_cancel₀ _ hlam.ne']
  obtain ⟨γ, hγ0, hγ1, hosc⟩ := exists_viscosity_oscillation_reduction (ι := ι) hκ
  set θ : ℝ := (32 * √(n : ℝ))⁻¹
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have hlogθ : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  have hlogγ : Real.log (1 - γ) < 0 := Real.log_neg (by linarith) (by linarith)
  set α₀ : ℝ := min (1 / 2) (Real.log (1 - γ) / Real.log θ)
  have hα0 : 0 < α₀ := lt_min (by norm_num) (div_pos_of_neg_of_neg hlogγ hlogθ)
  have hα1 : α₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1γ_le : 1 - γ ≤ θ ^ α₀ := by
    have hmul : Real.log (1 - γ) ≤ Real.log θ * α₀ := by
      have hle : α₀ ≤ Real.log (1 - γ) / Real.log θ := min_le_right _ _
      have := mul_le_mul_of_nonpos_left hle hlogθ.le
      rwa [mul_div_cancel₀ _ hlogθ.ne] at this
    rw [Real.rpow_def_of_pos hθ0]
    calc 1 - γ = Real.exp (Real.log (1 - γ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (Real.log θ * α₀) := Real.exp_le_exp.mpr hmul
  set C₀ : ℝ := 2 * (2 * θ⁻¹) ^ α₀
  refine ⟨α₀, C₀, hα0, hα1, by positivity, ?_⟩
  intro c R M u hR hM hcont hbdd hsup hsub x hx y hy
  have hball_x : ball x (R / 2) ⊆ ball c R := fun z hz ↦ by
    rw [mem_ball] at hx hz ⊢
    linarith [dist_triangle z x c]
  have hiter : ∀ k : ℕ, ∃ m_k M_k : ℝ, m_k ≤ M_k ∧ M_k - m_k ≤ (1 - γ) ^ k * (2 * M) ∧
      ∀ z ∈ ball x ((R / 2) * θ ^ k), m_k ≤ u z ∧ u z ≤ M_k := by
    intro k
    induction k with
    | zero =>
      refine ⟨-M, M, by linarith, by simp; linarith, fun z hz ↦ ?_⟩
      rw [pow_zero, mul_one] at hz
      exact abs_le.mp (hbdd z (hball_x hz))
    | succ k ih =>
      obtain ⟨mk, Mk, hle, hdiff, hbk⟩ := ih
      have hsub_k : ball x ((R / 2) * θ ^ k) ⊆ ball c R :=
        (ball_subset_ball (mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ hθ0.le hθ1.le))).trans hball_x
      obtain ⟨m', M', _, _, hosc', hb'⟩ := hosc hlam hlamLam hLam (by positivity) hle
        (hcont.mono hsub_k) hbk (hsup.mono isOpen_ball hsub_k) (hsub.mono isOpen_ball hsub_k)
      have hrad : (R / 2) * θ ^ k / (32 * √(n : ℝ)) = (R / 2) * θ ^ (k + 1) := by
        rw [pow_succ, div_eq_mul_inv]; dsimp [θ]; ring
      rw [hrad] at hb'
      have hx_in : x ∈ ball x ((R / 2) * θ ^ (k + 1)) := mem_ball_self (by positivity)
      have hmM' : m' ≤ M' := (hb' x hx_in).1.trans (hb' x hx_in).2
      refine ⟨m', M', hmM', ?_, hb'⟩
      calc M' - m' ≤ (1 - γ) * (Mk - mk) := hosc'
        _ ≤ (1 - γ) * ((1 - γ) ^ k * (2 * M)) :=
            mul_le_mul_of_nonneg_left hdiff (by linarith)
        _ = (1 - γ) ^ (k + 1) * (2 * M) := by rw [pow_succ']; ring
  by_cases hxy : x = y
  · subst hxy
    simp [Real.zero_rpow hα0.ne']
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  by_cases hclose : ‖x - y‖ < R / 2
  · set rxy : ℝ := ‖x - y‖ / (R / 2)
    have hrxy0 : 0 < rxy := div_pos hnorm_pos (by positivity)
    have hrxy1 : rxy < 1 := (div_lt_one (by positivity)).mpr hclose
    have hlogr : Real.log rxy < 0 := Real.log_neg hrxy0 hrxy1
    set q : ℝ := Real.log rxy / Real.log θ
    have hq_pos : 0 < q := div_pos_of_neg_of_neg hlogr hlogθ
    set m : ℕ := ⌈q⌉₊
    have hm_pos : 0 < m := Nat.ceil_pos.mpr hq_pos
    set k : ℕ := m - 1
    have hmk : k + 1 = m := Nat.sub_add_cancel hm_pos
    have hk_lt_q : (k : ℝ) < q := Nat.lt_ceil.mp (by omega)
    have hq_le_k1 : q ≤ (k + 1 : ℝ) := by
      rw [show (k + 1 : ℝ) = (m : ℝ) by exact_mod_cast hmk]
      exact Nat.le_ceil q
    have hrxy_lt : rxy < θ ^ k := by
      have hmul : Real.log rxy < (k : ℝ) * Real.log θ := by
        have := mul_lt_mul_of_neg_right hk_lt_q hlogθ
        rwa [div_mul_cancel₀ _ hlogθ.ne] at this
      calc rxy = Real.exp (Real.log rxy) := (Real.exp_log hrxy0).symm
        _ < Real.exp ((k : ℝ) * Real.log θ) := Real.exp_lt_exp.mpr hmul
        _ = θ ^ k := by rw [mul_comm, ← Real.rpow_def_of_pos hθ0, Real.rpow_natCast]
    have hθk1_le : θ ^ (k + 1) ≤ rxy := by
      have hmul : ((k + 1 : ℕ) : ℝ) * Real.log θ ≤ Real.log rxy := by
        have h1 : q ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hq_le_k1
        have := mul_le_mul_of_nonpos_right h1 hlogθ.le
        rwa [div_mul_cancel₀ _ hlogθ.ne] at this
      calc θ ^ (k + 1) = Real.exp (((k + 1 : ℕ) : ℝ) * Real.log θ) := by
            rw [mul_comm, ← Real.rpow_def_of_pos hθ0, Real.rpow_natCast]
        _ ≤ Real.exp (Real.log rxy) := Real.exp_le_exp.mpr hmul
        _ = rxy := Real.exp_log hrxy0
    obtain ⟨mk, Mk, _, hdiff, hbk⟩ := hiter k
    have hx_in : x ∈ ball x ((R / 2) * θ ^ k) := mem_ball_self (by positivity)
    have hy_in : y ∈ ball x ((R / 2) * θ ^ k) := by
      rw [mem_ball, dist_comm, dist_eq_norm]
      have h := (div_lt_iff₀ (show (0 : ℝ) < R / 2 by positivity)).mp hrxy_lt
      linarith
    have habs : |u x - u y| ≤ Mk - mk := abs_sub_le_iff.mpr
      ⟨by linarith [(hbk x hx_in).2, (hbk y hy_in).1],
       by linarith [(hbk y hy_in).2, (hbk x hx_in).1]⟩
    have hpow_le : (1 - γ) ^ k ≤ (2 * θ⁻¹) ^ α₀ * (‖x - y‖ / R) ^ α₀ := by
      calc (1 - γ) ^ k ≤ (θ ^ α₀) ^ k := pow_le_pow_left₀ (by linarith) h1γ_le k
        _ = (θ ^ k) ^ α₀ := by
            rw [← Real.rpow_natCast (θ ^ α₀) k, ← Real.rpow_mul hθ0.le, mul_comm,
              Real.rpow_mul hθ0.le, Real.rpow_natCast]
        _ = (θ⁻¹ * θ ^ (k + 1)) ^ α₀ := by
            congr 1; rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hθ0.ne', one_mul]
        _ ≤ (θ⁻¹ * rxy) ^ α₀ :=
            Real.rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_left hθk1_le (inv_nonneg.mpr hθ0.le)) hα0.le
        _ = ((2 * θ⁻¹) * (‖x - y‖ / R)) ^ α₀ := by
            congr 1; dsimp [rxy]; field_simp [hR.ne']
        _ = (2 * θ⁻¹) ^ α₀ * (‖x - y‖ / R) ^ α₀ :=
            Real.mul_rpow (by positivity) (by positivity)
    calc |u x - u y| ≤ Mk - mk := habs
      _ ≤ (1 - γ) ^ k * (2 * M) := hdiff
      _ ≤ ((2 * θ⁻¹) ^ α₀ * (‖x - y‖ / R) ^ α₀) * (2 * M) :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = C₀ * M * (‖x - y‖ / R) ^ α₀ := by dsimp [C₀]; ring
  · push Not at hclose
    have hxR : x ∈ ball c R := ball_subset_ball (by linarith) hx
    have hyR : y ∈ ball c R := ball_subset_ball (by linarith) hy
    have habs : |u x - u y| ≤ 2 * M := by
      have h1 := abs_le.mp (hbdd x hxR)
      have h2 := abs_le.mp (hbdd y hyR)
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hratio : 1 / 2 ≤ ‖x - y‖ / R := (le_div_iff₀ hR).mpr (by linarith)
    have h1_le : (1 : ℝ) ≤ (2 * θ⁻¹) ^ α₀ * (‖x - y‖ / R) ^ α₀ := by
      have hθinv : 1 ≤ θ⁻¹ := one_le_inv₀ hθ0 |>.mpr hθ1.le
      calc (1 : ℝ) = (2 * (1 / 2)) ^ α₀ := by norm_num
        _ ≤ (2 * θ⁻¹ * (‖x - y‖ / R)) ^ α₀ :=
            Real.rpow_le_rpow (by norm_num) (by nlinarith) hα0.le
        _ = (2 * θ⁻¹) ^ α₀ * (‖x - y‖ / R) ^ α₀ :=
            Real.mul_rpow (by positivity) (by positivity)
    calc |u x - u y| ≤ 2 * M := habs
      _ = 2 * M * 1 := (mul_one _).symm
      _ ≤ 2 * M * ((2 * θ⁻¹) ^ α₀ * (‖x - y‖ / R) ^ α₀) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = C₀ * M * (‖x - y‖ / R) ^ α₀ := by dsimp [C₀]; ring

end HolderRegularity

/-! ### Section 4: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma pucciSuperOp_mono_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam Lam : ℝ} (hlam : 0 ≤ lam) (hlamLam : lam ≤ Lam) (g : EuclideanSpace ℝ ι → ℝ)
    (y : EuclideanSpace ℝ ι) (r : ℝ) (p : EuclideanSpace ℝ ι)
    {M N : Matrix ι ι ℝ} (hM : M.IsSymm) (hN : N.IsSymm) (hle : M ≤ N) :
    pucciSuperOp lam Lam g y r p N ≤ pucciSuperOp lam Lam g y r p M := by
  simp only [pucciSuperOp_apply]
  have hmono := TauCeti.PDE.pucciMin_mono_of_le hlam hlamLam (M := M) (N := N)
    (by rwa [TauCeti.PDE.coefficientSymmetricPart_eq_self_of_isSymm hM,
      TauCeti.PDE.coefficientSymmetricPart_eq_self_of_isSymm hN])
  linarith

private lemma pucciSubOp_mono_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam Lam : ℝ} (hlam : 0 ≤ lam) (hlamLam : lam ≤ Lam) (g : EuclideanSpace ℝ ι → ℝ)
    (y : EuclideanSpace ℝ ι) (r : ℝ) (p : EuclideanSpace ℝ ι)
    {M N : Matrix ι ι ℝ} (hM : M.IsSymm) (hN : N.IsSymm) (hle : M ≤ N) :
    pucciSubOp lam Lam g y r p N ≤ pucciSubOp lam Lam g y r p M := by
  simp only [pucciSubOp_apply]
  have hmono := TauCeti.PDE.pucciMax_mono_of_le hlam hlamLam (M := M) (N := N)
    (by rwa [TauCeti.PDE.coefficientSymmetricPart_eq_self_of_isSymm hM,
      TauCeti.PDE.coefficientSymmetricPart_eq_self_of_isSymm hN])
  linarith

/-- **Positive non-vacuity witness**: on `EuclideanSpace ℝ (Fin 2)`, the coordinate linear
function `u(x) = x 0` satisfies every hypothesis of `exists_viscosity_pucci_holder` on
`ball 0 1` with `λ = 1`, `Λ = 2`, and `M = 1`, yielding an explicit interior Hölder bound on
`ball 0 (1 / 2)`. -/
theorem witness_viscosity_pucci_holder_linear_fin2 :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    ContinuousOn u (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |u x| ≤ 1) ∧
    TauCeti.PDE.IsEllipticViscositySupersolutionOn
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (pucciSuperOp 1 2 0) u ∧
    TauCeti.PDE.IsEllipticViscositySubsolutionOn
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (pucciSubOp 1 2 0) u ∧
    ∃ α₀ C₀ : ℝ, 0 < α₀ ∧ α₀ < 1 ∧ 0 < C₀ ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
          |u x - u y| ≤ C₀ * 1 * (‖x - y‖ / 1) ^ α₀ := by
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  set u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
  have hu_eq : u = L := rfl
  have hu_c2 : ContDiff ℝ 2 u := hu_eq ▸ L.contDiff
  have hu_cont : ContinuousOn u (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    hu_c2.continuous.continuousOn
  have hu_bdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |u x| ≤ 1 := fun x hx ↦ by
    have hx1 : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
    exact (PiLp.norm_apply_le x (0 : Fin 2)).trans hx1.le
  have hhess : ∀ y : EuclideanSpace ℝ (Fin 2), TauCeti.PDE.ellipticHessianMatrix u y = 0 :=
    fun y ↦ by
      have hf : fderiv ℝ u = fun _ ↦ L := funext fun _ ↦ hu_eq ▸ L.fderiv
      ext i j
      simp [TauCeti.PDE.ellipticHessianMatrix_apply, hf]
  have hsup : TauCeti.PDE.IsEllipticViscositySupersolutionOn
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (pucciSuperOp 1 2 0) u := by
    rw [TauCeti.PDE.isEllipticViscositySupersolutionOn_iff_classical isOpen_ball
      (fun y _ r p _ _ hM hN hle ↦ pucciSuperOp_mono_matrix zero_le_one (by norm_num) 0 y r p
        hM hN hle)
      (fun y _ ↦ hu_c2.contDiffAt)]
    intro y _
    simp [pucciSuperOp_apply, hhess y]
  have hsub : TauCeti.PDE.IsEllipticViscositySubsolutionOn
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (pucciSubOp 1 2 0) u := by
    rw [TauCeti.PDE.isEllipticViscositySubsolutionOn_iff_classical isOpen_ball
      (fun y _ r p _ _ hM hN hle ↦ pucciSubOp_mono_matrix zero_le_one (by norm_num) 0 y r p
        hM hN hle)
      (fun y _ ↦ hu_c2.contDiffAt)]
    intro y _
    simp [pucciSubOp_apply, hhess y]
  obtain ⟨α₀, C₀, hα0, hα1, hC0, hhold⟩ :=
    exists_viscosity_pucci_holder (ι := Fin 2) zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)
  exact ⟨hu_cont, hu_bdd, hsup, hsub, α₀, C₀, hα0, hα1, hC0,
    hhold zero_lt_one zero_le_one hu_cont hu_bdd hsup hsub⟩

/-- **Sharpness witness**: on `EuclideanSpace ℝ (Fin 2)`, the Heaviside step function
`u(x) = if 0 ≤ x 0 then 1 else 0` is bounded (`|u| ≤ 1`) and is a viscosity supersolution of
`pucciSuperOp 1 2 0` on `ball 0 1`, yet fails continuity on `ball 0 1` and fails every interior
Hölder bound `|u x - u y| ≤ C₀ * (‖x - y‖ / 1) ^ α₀` (`α₀ > 0`, `C₀ > 0`) on `ball 0 (1 / 2)`.
Thus continuity and the subsolution hypothesis in `exists_viscosity_pucci_holder` cannot be
omitted. -/
theorem witness_viscosity_pucci_holder_sharp_fin2 :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if 0 ≤ x 0 then 1 else 0
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |u x| ≤ 1) ∧
    TauCeti.PDE.IsEllipticViscositySupersolutionOn
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (pucciSuperOp 1 2 0) u ∧
    ¬ ContinuousOn u (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    ∀ α₀ C₀ : ℝ, 0 < α₀ → 0 < C₀ →
      ¬ ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
          ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
            |u x - u y| ≤ C₀ * 1 * (‖x - y‖ / 1) ^ α₀ := by
  set u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if 0 ≤ x 0 then 1 else 0
  have hubdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |u x| ≤ 1 := fun x _ ↦ by
    dsimp [u]; split_ifs <;> norm_num
  have hconst_sup : ∀ c₀ : ℝ, TauCeti.PDE.IsEllipticViscositySupersolutionOn
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (pucciSuperOp 1 2 0) (fun _ ↦ c₀) := fun c₀ ↦ by
    rw [TauCeti.PDE.isEllipticViscositySupersolutionOn_iff_classical isOpen_ball
      (fun y _ r p _ _ hM hN hle ↦ pucciSuperOp_mono_matrix zero_le_one (by norm_num) 0 y r p
        hM hN hle)
      (fun _ _ ↦ contDiffAt_const)]
    intro y _
    simp [pucciSuperOp_apply]
  have hsup : TauCeti.PDE.IsEllipticViscositySupersolutionOn
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (pucciSuperOp 1 2 0) u := by
    rw [TauCeti.PDE.isEllipticViscositySupersolutionOn_iff]
    intro y₀ hy₀ φ hφ htouch
    obtain ⟨heq, δ, hδ, hle⟩ := TauCeti.PDE.touchesFromBelow_iff.mp htouch
    rcases lt_trichotomy (y₀ 0) 0 with hlt | hzero | hgt
    · have hu0 : u y₀ = 0 := by simp [u, not_le.mpr hlt]
      have htouch0 : TauCeti.PDE.TouchesFromBelow (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
          (fun _ ↦ (0 : ℝ)) φ y₀ := by
        rw [TauCeti.PDE.touchesFromBelow_iff]
        refine ⟨by linarith, min δ (-y₀ 0), lt_min hδ (neg_pos.mpr hlt), fun y hy hnorm ↦ ?_⟩
        have hy_lt : y 0 < 0 := by
          have h1 : |y 0 - y₀ 0| ≤ ‖y - y₀‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - y₀) (0 : Fin 2)
          have h2 : ‖y - y₀‖ < -y₀ 0 := lt_of_lt_of_le hnorm (min_le_right _ _)
          linarith [(abs_le.mp h1).2]
        have huy : u y = 0 := by simp [u, not_le.mpr hy_lt]
        linarith [hle hy (lt_of_lt_of_le hnorm (min_le_left _ _))]
      have h0 := (TauCeti.PDE.isEllipticViscositySupersolutionOn_iff.mp (hconst_sup 0))
        hy₀ hφ htouch0
      simpa only [pucciSuperOp_apply] using h0
    · exfalso
      have hu1 : u y₀ = 1 := by simp [u, hzero.ge]
      set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
      have hray : Tendsto (fun t : ℝ ↦ y₀ - t • e₀) (𝓝[>] 0) (𝓝 y₀) := by
        have hcont : Continuous (fun t : ℝ ↦ y₀ - t • e₀) := by fun_prop
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hlim : Tendsto (fun t : ℝ ↦ φ (y₀ - t • e₀)) (𝓝[>] 0) (𝓝 (φ y₀)) :=
        hφ.continuousAt.tendsto.comp hray
      have hy0_norm : ‖y₀‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy₀
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, φ (y₀ - t • e₀) ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (sub_pos.mpr hy0_norm))] with t ht
        have hmem : y₀ - t • e₀ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
          rw [mem_ball, dist_zero_right]
          have h1 : ‖y₀ - t • e₀‖ ≤ ‖y₀‖ + ‖t • e₀‖ := norm_sub_le _ _
          have h2 : ‖t • e₀‖ = t := by
            rw [norm_smul, Real.norm_of_nonneg ht.1.le, he₀_norm, mul_one]
          linarith [lt_of_lt_of_le ht.2 (min_le_right _ _)]
        have hdist : ‖(y₀ - t • e₀) - y₀‖ < δ := by
          rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1.le,
            he₀_norm, mul_one]
          exact lt_of_lt_of_le ht.2 (min_le_left _ _)
        have hcoord : (y₀ - t • e₀) 0 < 0 := by
          simp [e₀, hzero, ht.1]
        have hu0 : u (y₀ - t • e₀) = 0 := by
          dsimp only [u]
          split_ifs with h
          · exact absurd h (not_le.mpr hcoord)
          · rfl
        linarith [hle hmem hdist]
      have hle0 : φ y₀ ≤ 0 := le_of_tendsto hlim hev
      linarith
    · have hu1 : u y₀ = 1 := by simp [u, hgt.le]
      have htouch1 : TauCeti.PDE.TouchesFromBelow (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
          (fun _ ↦ (1 : ℝ)) φ y₀ := by
        rw [TauCeti.PDE.touchesFromBelow_iff]
        refine ⟨by linarith, min δ (y₀ 0), lt_min hδ hgt, fun y hy hnorm ↦ ?_⟩
        have hy_gt : 0 < y 0 := by
          have h1 : |y 0 - y₀ 0| ≤ ‖y - y₀‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - y₀) (0 : Fin 2)
          have h2 : ‖y - y₀‖ < y₀ 0 := lt_of_lt_of_le hnorm (min_le_right _ _)
          linarith [(abs_le.mp h1).1]
        have huy : u y = 1 := by simp [u, hy_gt.le]
        linarith [hle hy (lt_of_lt_of_le hnorm (min_le_left _ _))]
      have h1 := (TauCeti.PDE.isEllipticViscositySupersolutionOn_iff.mp (hconst_sup 1))
        hy₀ hφ htouch1
      simpa only [pucciSuperOp_apply] using h1
  have hnot_holder : ∀ α₀ C₀ : ℝ, 0 < α₀ → 0 < C₀ →
      ¬ ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
          ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
            |u x - u y| ≤ C₀ * 1 * (‖x - y‖ / 1) ^ α₀ := fun α₀ C₀ hα0 hC0 hhold ↦ by
    set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    set δ : ℝ := min (1 / 4) ((1 / (2 * C₀)) ^ α₀⁻¹)
    have hδ0 : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    have hδ_lt : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set y : EuclideanSpace ℝ (Fin 2) := (-δ) • e₀
    have hx_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ball 0 (1 / 2) := by simp
    have hy_mem : y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ0]
      simpa [e₀] using hδ_lt
    have hstep := hhold 0 hx_mem y hy_mem
    have hu0 : u 0 = 1 := by simp [u]
    have huy : u y = 0 := by simp [u, y, e₀, hδ0]
    have hnorm_y : ‖(0 : EuclideanSpace ℝ (Fin 2)) - y‖ = δ := by
      rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ0]
      simp [e₀]
    rw [hu0, huy, hnorm_y, sub_zero, abs_one, mul_one, div_one] at hstep
    have hpow : δ ^ α₀ ≤ 1 / (2 * C₀) := by
      calc δ ^ α₀ ≤ ((1 / (2 * C₀)) ^ α₀⁻¹) ^ α₀ :=
            Real.rpow_le_rpow hδ0.le (min_le_right _ _) hα0.le
        _ = 1 / (2 * C₀) := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα0.ne', Real.rpow_one]
    have hCδ : C₀ * δ ^ α₀ ≤ 1 / 2 := by
      calc C₀ * δ ^ α₀ ≤ C₀ * (1 / (2 * C₀)) := mul_le_mul_of_nonneg_left hpow hC0.le
        _ = 1 / 2 := by field_simp [hC0.ne']
    linarith
  have hnot_cont : ¬ ContinuousOn u (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun hcont ↦ by
    have h0 : ContinuousAt u (0 : EuclideanSpace ℝ (Fin 2)) :=
      hcont.continuousAt (isOpen_ball.mem_nhds (by simp))
    set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hray : Tendsto (fun t : ℝ ↦ (-t) • e₀) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ (-t) • e₀) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun t : ℝ ↦ u ((-t) • e₀)) (𝓝[>] 0) (𝓝 (u 0)) :=
      h0.tendsto.comp hray
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, u ((-t) • e₀) = 0 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [u, e₀, ht]
    have hu0_eq : u 0 = 0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
      (hev.mono fun _ ht ↦ ht.symm))
    have hu0_one : u 0 = 1 := by simp [u]
    linarith
  exact ⟨hubdd, hsup, hnot_cont, hnot_holder⟩

end Witnesses

end FullyNonlinearElliptic
