/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FullyNonlinear.ConvexOperator
public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.EllipticLiouville
public import PaperLib.Analysis.PDE.FullyNonlinear.ViscosityABP

import PaperLib.Analysis.PDE.FullyNonlinear.SpectralTrace
import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Pucci
import PaperLib.Analysis.ParabolicViscosity.EllipticSums
import PaperLib.Analysis.ParabolicViscosity.Semijet
import PaperLib.Analysis.ParabolicViscosity.SemijetCalculus
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.SquaredDistance
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Translation Increments and Pucci Comparison for Autonomous Elliptic Viscosity Solutions

Homogeneous Pucci comparison and finite-difference Pucci viscosity inequalities for continuous
viscosity solutions of autonomous uniformly elliptic equations `F(D²u) = 0` on balls in
`EuclideanSpace ℝ ι` (Caffarelli–Cabré, Chapter 5, Theorem 5.3):

1. Homogeneous solutions of `F(D²u) = 0` with `F(0) = 0` belong to `S(λ, Λ, 0)`.
2. Translation increments `v(x) = u(x + h) - u(x)` solve the Pucci extremal viscosity inequalities
   `ℳ⁺_{λ,Λ}(D²v) ≥ 0` and `ℳ⁻_{λ,Λ}(D²v) ≤ 0` on `B(c, R - ‖h‖)` via the Crandall–Ishii theorem
   on sums and semijet closure calculus.

## Main declarations

* `FullyNonlinearElliptic.isEllipticViscositySubsolutionOn_pucci_of_homog`,
  `FullyNonlinearElliptic.isEllipticViscositySupersolutionOn_pucci_of_homog`: homogeneous
  comparison with Pucci extremal operators.
* `FullyNonlinearElliptic.isEllipticViscositySubsolutionOn_translate_sub`,
  `FullyNonlinearElliptic.isEllipticViscositySupersolutionOn_translate_sub`: finite-difference
  Pucci viscosity inequalities via the Crandall–Ishii theorem on sums.
-/

public section

noncomputable section

namespace FullyNonlinearElliptic

open Filter InnerProductSpace Matrix Metric Set Topology
open scoped Gradient MatrixOrder RealInnerProductSpace

/-! ### Section 1: Homogeneous Pucci Comparison and Translation Increments -/

section TranslationIncrements

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any viscosity subsolution of `F(D²u) = 0` with `F` uniformly elliptic and `F(0) = 0` is a
viscosity subsolution of `ℳ⁺_{λ,Λ}(D²u) ≥ 0`. -/
theorem isEllipticViscositySubsolutionOn_pucci_of_homog
    {Ω : Set (EuclideanSpace ℝ ι)} {lam Lam : ℝ} {F : Matrix ι ι ℝ → ℝ}
    {u : EuclideanSpace ℝ ι → ℝ}
    (hF : PaperLib.FullyNonlinearElliptic.IsUniformlyElliptic lam Lam F) (hF0 : F 0 = 0)
    (hu : TauCeti.PDE.IsEllipticViscositySubsolutionOn Ω (fun _ _ _ M ↦ -F M) u) :
    TauCeti.PDE.IsEllipticViscositySubsolutionOn Ω (pucciSubOp lam Lam 0) u := by
  rw [TauCeti.PDE.isEllipticViscositySubsolutionOn_iff] at hu ⊢
  intro y₀ hy₀ φ hφ ht
  have hM := hu hy₀ hφ ht
  have hup := hF.upper_bound (TauCeti.PDE.ellipticHessianMatrix_isSymm hφ) Matrix.isSymm_zero
  simp only [sub_zero, hF0, pucciSubOp_apply, Pi.zero_apply, zero_sub] at hup ⊢; linarith

/-- Any viscosity supersolution of `F(D²u) = 0` with `F` uniformly elliptic and `F(0) = 0` is a
viscosity supersolution of `ℳ⁻_{λ,Λ}(D²u) ≤ 0`. -/
theorem isEllipticViscositySupersolutionOn_pucci_of_homog
    {Ω : Set (EuclideanSpace ℝ ι)} {lam Lam : ℝ} {F : Matrix ι ι ℝ → ℝ}
    {u : EuclideanSpace ℝ ι → ℝ}
    (hF : PaperLib.FullyNonlinearElliptic.IsUniformlyElliptic lam Lam F) (hF0 : F 0 = 0)
    (hu : TauCeti.PDE.IsEllipticViscositySupersolutionOn Ω (fun _ _ _ M ↦ -F M) u) :
    TauCeti.PDE.IsEllipticViscositySupersolutionOn Ω (pucciSuperOp lam Lam 0) u := by
  rw [TauCeti.PDE.isEllipticViscositySupersolutionOn_iff] at hu ⊢
  intro y₀ hy₀ φ hφ ht
  have hM := hu hy₀ hφ ht
  have hlo := hF.lower_bound (TauCeti.PDE.ellipticHessianMatrix_isSymm hφ) Matrix.isSymm_zero
  simp only [sub_zero, hF0, pucciSuperOp_apply, Pi.zero_apply, zero_sub] at hlo ⊢; linarith

private lemma isEllipticViscositySubsolutionOn_neg_iff_reflect
    {Ω : Set (EuclideanSpace ℝ ι)} {F : Matrix ι ι ℝ → ℝ} {u : EuclideanSpace ℝ ι → ℝ} :
    TauCeti.PDE.IsEllipticViscositySubsolutionOn Ω (fun _ _ _ M ↦ -(-F (-M))) (-u) ↔
      TauCeti.PDE.IsEllipticViscositySupersolutionOn Ω (fun _ _ _ M ↦ -F M) u := by
  rw [TauCeti.PDE.isEllipticViscositySubsolutionOn_iff,
    TauCeti.PDE.isEllipticViscositySupersolutionOn_iff]
  refine ⟨fun hsub y₀ hy₀ φ hφ ht ↦ ?_, fun hsup y₀ hy₀ φ hφ ht ↦ ?_⟩
  · have h := hsub hy₀ (φ := -φ) hφ.neg (TauCeti.PDE.touchesFromAbove_neg_iff.mpr ht)
    rw [TauCeti.PDE.ellipticHessianMatrix_neg, neg_neg, neg_neg] at h; linarith
  · have h := hsup hy₀ (φ := -φ) hφ.neg (TauCeti.PDE.touchesFromAbove_neg_iff.mp
      (by simpa only [neg_neg] using ht : TauCeti.PDE.TouchesFromAbove Ω (-u) (-(-φ)) y₀))
    rw [TauCeti.PDE.ellipticHessianMatrix_neg] at h; linarith

private lemma contDiff_quad_and_hessian
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hT : T.IsSymmetric)
    (a : ℝ) (p x₀ : EuclideanSpace ℝ ι) :
    ContDiff ℝ 2 (fun y ↦ a + ⟪p, y - x₀⟫_ℝ + ⟪T (y - x₀), y - x₀⟫_ℝ / 2) ∧
      ∀ y, TauCeti.PDE.ellipticHessianMatrix
          (fun z ↦ a + ⟪p, z - x₀⟫_ℝ + ⟪T (z - x₀), z - x₀⟫_ℝ / 2) y =
        Matrix.of fun i j ↦ (T (EuclideanSpace.single j 1)).ofLp i := by
  set φ : EuclideanSpace ℝ ι → ℝ := fun y ↦ a + ⟪p, y - x₀⟫_ℝ + ⟪T (y - x₀), y - x₀⟫_ℝ / 2
  have hc2 : ContDiff ℝ 2 φ :=
    (contDiff_const.add (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const))).add
      (((T.contDiff.comp (contDiff_id.sub contDiff_const)).inner ℝ
        (contDiff_id.sub contDiff_const)).div_const 2)
  have hfderiv : ∀ y, fderiv ℝ φ y =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (p + T (y - x₀)) := fun y ↦ by
    have hsub : HasFDerivAt (fun z ↦ z - x₀) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) y :=
      (hasFDerivAt_id y).sub_const x₀
    have hlin : HasFDerivAt (fun z ↦ ⟪p, z - x₀⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) p) y :=
      ((innerSL ℝ p).hasFDerivAt.comp y hsub).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [InnerProductSpace.toDual_apply_apply])
    have hquad : HasFDerivAt (fun z ↦ ⟪T (z - x₀), z - x₀⟫_ℝ / 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (T (y - x₀))) y := by
      have h2 := ((T.hasFDerivAt.comp y hsub).inner ℝ hsub).const_mul (1 / 2 : ℝ)
      rw [show (fun z ↦ (1 / 2 : ℝ) * ⟪(⇑T ∘ fun z ↦ z - x₀) z, z - x₀⟫_ℝ) =
          fun z ↦ ⟪T (z - x₀), z - x₀⟫_ℝ / 2 from funext fun z ↦ by dsimp; ring] at h2
      refine h2.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, InnerProductSpace.toDual_apply_apply, Function.comp_apply]
      have hTv : ⟪T v, y - x₀⟫_ℝ = ⟪T (y - x₀), v⟫_ℝ :=
        (hT v (y - x₀)).trans (real_inner_comm _ _)
      rw [hTv]; ring
    exact (((hasFDerivAt_const a y).add hlin).add hquad).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [InnerProductSpace.toDual_apply_apply]) |>.fderiv
  refine ⟨hc2, fun y ↦ ?_⟩
  have h2 : HasFDerivAt (fderiv ℝ φ) ((innerSL ℝ (E := EuclideanSpace ℝ ι)).comp T) y := by
    rw [show fderiv ℝ φ = (fun _ ↦ innerSL ℝ (p - T x₀)) +
        ⇑((innerSL ℝ (E := EuclideanSpace ℝ ι)).comp T) from by
      ext z v; rw [hfderiv z]
      simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, map_sub]; ring]
    simpa only [zero_add] using (hasFDerivAt_const (innerSL ℝ (p - T x₀)) y).add
      (((innerSL ℝ (E := EuclideanSpace ℝ ι)).comp T).hasFDerivAt (x := y))
  ext i j
  rw [TauCeti.PDE.ellipticHessianMatrix_apply, h2.fderiv, Matrix.of_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  have hsym : ⟪T (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
      ⟪EuclideanSpace.single i 1, T (EuclideanSpace.single j 1)⟫_ℝ :=
    hT (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [hsym]
  simpa using EuclideanSpace.inner_single_left i (1 : ℝ) (T (EuclideanSpace.single j 1))

private lemma tendsto_two_mul_inv : Tendsto (fun m : ℕ ↦ 2 * ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, one_mul, mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma nonneg_of_mem_ellipticSuperjetClosure_subsol
    {Ω : Set (EuclideanSpace ℝ ι)} {lam Lam : ℝ} {F : Matrix ι ι ℝ → ℝ}
    {u : EuclideanSpace ℝ ι → ℝ}
    (hF : PaperLib.FullyNonlinearElliptic.IsUniformlyElliptic lam Lam F)
    (hsub : TauCeti.PDE.IsEllipticViscositySubsolutionOn Ω (fun _ _ _ M ↦ -F M) u)
    {z₀ p : EuclideanSpace ℝ ι} {M : Matrix ι ι ℝ}
    (hmem : (p, M) ∈ TauCeti.PDE.ellipticSuperjetClosure Ω u z₀) : 0 ≤ F M := by
  obtain ⟨hMsymm, xSeq, pSeq, MSeq, hxΩ, hjet, _, _, _, hMlim⟩ :=
    TauCeti.PDE.mem_ellipticSuperjetClosure_iff.mp hmem
  have hstep : ∀ n : ℕ, ∀ η : ℝ, 0 < η → 0 ≤ F (MSeq n + (2 * η) • (1 : Matrix ι ι ℝ)) :=
    fun n η hη ↦ by
    obtain ⟨δ, hδ, hle⟩ := TauCeti.PDE.exists_quad_ge_of_mem_ellipticSuperjet (hjet n) hη
    set A := MSeq n + (2 * η) • (1 : Matrix ι ι ℝ)
    have hA : A.IsSymm :=
      (TauCeti.PDE.isSymm_of_mem_ellipticSuperjet (hjet n)).add (Matrix.isSymm_one.smul _)
    set T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
    have hT : T.IsSymmetric := fun a b ↦ by
      change ⟪T a, b⟫_ℝ = ⟪a, T b⟫_ℝ
      rw [real_inner_comm, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
        Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hA.eq, dotProduct_comm]
    set Q := fun x ↦ u (xSeq n) + ⟪pSeq n, x - xSeq n⟫_ℝ + ⟪T (x - xSeq n), x - xSeq n⟫_ℝ / 2
    obtain ⟨hQ_cd, hQ_hess⟩ := contDiff_quad_and_hessian T hT (u (xSeq n)) (pSeq n) (xSeq n)
    have htouch : TauCeti.PDE.TouchesFromAbove Ω u Q (xSeq n) :=
      TauCeti.PDE.touchesFromAbove_iff.mpr ⟨by simp [Q], δ, hδ, fun x hx hxd ↦ by
        have h1 := hle x hx hxd
        have hq : (1 / 2 : ℝ) * ((x - xSeq n).ofLp ⬝ᵥ (A *ᵥ (x - xSeq n).ofLp)) =
            ⟪T (x - xSeq n), x - xSeq n⟫_ℝ / 2 := by
          rw [real_inner_comm, Matrix.inner_toEuclideanCLM]; ring
        dsimp only [Q]; linarith⟩
    have hvisc := (TauCeti.PDE.isEllipticViscositySubsolutionOn_iff.mp hsub)
      (hxΩ n) hQ_cd.contDiffAt htouch
    rw [show TauCeti.PDE.ellipticHessianMatrix Q (xSeq n) = A from by
      rw [hQ_hess (xSeq n)]; ext i j
      rw [Matrix.of_apply, Matrix.toEuclideanCLM_apply_apply]
      simp [EuclideanSpace.single, PiLp.single_apply]] at hvisc
    linarith
  have hFseq : ∀ n : ℕ, 0 ≤ F (MSeq n) := fun n ↦ by
    have hMn := TauCeti.PDE.isSymm_of_mem_ellipticSuperjet (hjet n)
    have harg : Tendsto (fun m : ℕ ↦ MSeq n + (2 * ((m : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ))
        atTop (𝓝 (MSeq n)) := by
      simpa only [zero_smul, add_zero] using (tendsto_const_nhds (x := MSeq n)).add
        (tendsto_two_mul_inv.smul (tendsto_const_nhds (x := (1 : Matrix ι ι ℝ))))
    exact ge_of_tendsto ((hF.continuousOn_symm.continuousWithinAt hMn).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg
        (Eventually.of_forall fun _ ↦ hMn.add (Matrix.isSymm_one.smul _))))
      (Eventually.of_forall fun m ↦ hstep n _ (by positivity))
  exact ge_of_tendsto ((hF.continuousOn_symm.continuousWithinAt hMsymm).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hMlim
      (Eventually.of_forall fun n ↦ TauCeti.PDE.isSymm_of_mem_ellipticSuperjet (hjet n))))
    (Eventually.of_forall hFseq)

omit [DecidableEq ι] in
private lemma mem_ellipticSuperjetClosure_translate_to_ball
    {c h x₀ x_ε : EuclideanSpace ℝ ι} {R r₀ : ℝ}
    (hsub : ∀ z ∈ Metric.ball x₀ r₀, z + h ∈ Metric.ball c R)
    {w : EuclideanSpace ℝ ι → ℝ} {p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    (hjet : (p, X) ∈ TauCeti.PDE.ellipticSuperjetClosure
      (Metric.ball x₀ r₀) (fun z ↦ w (z + h)) x_ε) :
    (p, X) ∈ TauCeti.PDE.ellipticSuperjetClosure (Metric.ball c R) w (x_ε + h) := by
  obtain ⟨hX, ySeq, pSeq, XSeq, hyball, hyjet, hy, hwy, hp, hXlim⟩ :=
    TauCeti.PDE.mem_ellipticSuperjetClosure_iff.mp hjet
  refine TauCeti.PDE.mem_ellipticSuperjetClosure_iff.mpr
    ⟨hX, fun n ↦ ySeq n + h, pSeq, XSeq, fun n ↦ hsub _ (hyball n), fun n ↦ ?_,
      hy.add tendsto_const_nhds, hwy, hp, hXlim⟩
  obtain ⟨hXn, hest⟩ := TauCeti.PDE.mem_ellipticSuperjet_iff.mp (hyjet n)
  refine TauCeti.PDE.mem_ellipticSuperjet_iff.mpr ⟨hXn, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hle⟩ := hest ε hε
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_ball (ySeq n) (hyball n)
  refine ⟨min δ ρ, lt_min hδ hρ, fun x _ hxdist ↦ ?_⟩
  have hsub_eq : (x - h) - ySeq n = x - (ySeq n + h) := by abel
  have hx_shift : x - h ∈ Metric.ball x₀ r₀ := hball <| by
    rw [mem_ball, dist_eq_norm, hsub_eq]; exact hxdist.trans_le (min_le_right _ _)
  simpa only [sub_add_cancel, hsub_eq] using
    hle (x - h) hx_shift (by rw [hsub_eq]; exact hxdist.trans_le (min_le_left _ _))

omit [DecidableEq ι] in
private def unpackDiffCLM (k : Fin 2) :
    EuclideanSpace ℝ (Σ _ : Fin 2, ι) →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ TauCeti.PDE.sigmaUnpack z k
      map_add' := fun z w ↦ TauCeti.PDE.sigmaUnpack_add z w k
      map_smul' := fun c z ↦ TauCeti.PDE.sigmaUnpack_smul c z k }

omit [DecidableEq ι] in
private lemma contDiff_penalty (ε : ℝ) :
    ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Σ _ : Fin 2, ι) ↦
      (2 * ε)⁻¹ * ‖TauCeti.PDE.sigmaUnpack z 0 - TauCeti.PDE.sigmaUnpack z 1‖ ^ 2) := by
  set T := unpackDiffCLM (ι := ι) 0 - unpackDiffCLM 1
  rw [show (fun z : EuclideanSpace ℝ (Σ _ : Fin 2, ι) ↦
      (2 * ε)⁻¹ * ‖TauCeti.PDE.sigmaUnpack z 0 - TauCeti.PDE.sigmaUnpack z 1‖ ^ 2) =
      fun z ↦ (2 * ε)⁻¹ * ⟪T z, T z⟫_ℝ from
    funext fun z ↦ by rw [real_inner_self_eq_norm_sq]; rfl]
  exact contDiff_const.mul (T.contDiff.inner ℝ T.contDiff)

private lemma difference_hessian_nonpos_of_crandallIshii_penalty
    {ε : ℝ} (z₀ : EuclideanSpace ℝ (Σ _ : Fin 2, ι))
    {X : Fin 2 → Matrix ι ι ℝ} (hX0 : (X 0).IsSymm) (hX1 : (X 1).IsSymm)
    (hU : Matrix.blockDiagonal' X ≤
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (TauCeti.hessianOperator
        (fun z : EuclideanSpace ℝ (Σ _ : Fin 2, ι) ↦
          (2 * ε)⁻¹ * ‖TauCeti.PDE.sigmaUnpack z 0 - TauCeti.PDE.sigmaUnpack z 1‖ ^ 2) z₀) +
      ε • ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (TauCeti.hessianOperator
        (fun z : EuclideanSpace ℝ (Σ _ : Fin 2, ι) ↦
          (2 * ε)⁻¹ * ‖TauCeti.PDE.sigmaUnpack z 0 - TauCeti.PDE.sigmaUnpack z 1‖ ^ 2) z₀)) ^ 2) :
    X 0 + X 1 ≤ 0 := by
  set φ_pen : EuclideanSpace ℝ (Σ _ : Fin 2, ι) → ℝ := fun z ↦
    (2 * ε)⁻¹ * ‖TauCeti.PDE.sigmaUnpack z 0 - TauCeti.PDE.sigmaUnpack z 1‖ ^ 2
  set A := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (TauCeti.hessianOperator φ_pen z₀)
  have hφ_cd : ContDiff ℝ 2 φ_pen := contDiff_penalty ε
  have hdiag_ker : ∀ ξ : EuclideanSpace ℝ ι,
      A *ᵥ (TauCeti.PDE.sigmaPack (fun _ : Fin 2 ↦ ξ)).ofLp = 0 := fun ξ ↦ by
    set d := TauCeti.PDE.sigmaPack (fun _ : Fin 2 ↦ ξ)
    have hshift : ∀ (z : EuclideanSpace ℝ (Σ _ : Fin 2, ι)) (t : ℝ),
        φ_pen (z + t • d) = φ_pen z := fun z t ↦ by
      simp only [φ_pen, TauCeti.PDE.sigmaUnpack_add, TauCeti.PDE.sigmaUnpack_smul, d,
        TauCeti.PDE.sigmaUnpack_sigmaPack, add_sub_add_right_eq_sub]
    have hfderiv_d : ∀ z, fderiv ℝ φ_pen z d = 0 := fun z ↦ by
      have hfd : HasFDerivAt φ_pen (fderiv ℝ φ_pen z) (z + (0 : ℝ) • d) := by
        simpa only [zero_smul, add_zero] using
          ((hφ_cd.contDiffAt (x := z)).differentiableAt two_ne_zero).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ ↦ z + t • d) d (0 : ℝ) := by
        simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z
      exact (hfd.comp_hasDerivAt 0 hline).unique (by
        simpa only [Function.comp_def, hshift z] using hasDerivAt_const (0 : ℝ) (φ_pen z))
    have hhess_d : TauCeti.hessianOperator φ_pen z₀ d = 0 := by
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [TauCeti.inner_hessianOperator_left, inner_zero_left,
        (hφ_cd.contDiffAt (x := z₀)).isSymmSndFDerivAt (by norm_num) d w]
      have hd1 : HasFDerivAt (fun z ↦ fderiv ℝ φ_pen z d)
          (0 : EuclideanSpace ℝ (Σ _ : Fin 2, ι) →L[ℝ] ℝ) z₀ := by
        simpa only [hfderiv_d] using hasFDerivAt_const (0 : ℝ) z₀
      have hd2 := (ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp z₀
        (((hφ_cd.contDiffAt (x := z₀)).fderiv_right (m := 1) le_rfl).differentiableAt
          one_ne_zero).hasFDerivAt
      simpa only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.apply_apply, zero_apply] using congrArg (· w) (hd2.unique hd1)
    have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) A d = 0 := by
      rw [show Matrix.toEuclideanCLM (𝕜 := ℝ) A = TauCeti.hessianOperator φ_pen z₀ from
        (Matrix.toEuclideanCLM (n := Σ _ : Fin 2, ι) (𝕜 := ℝ)).apply_symm_apply _]; exact hhess_d
    ext p
    have hp := congrArg (fun u : EuclideanSpace ℝ (Σ _ : Fin 2, ι) ↦ u p) hclm
    rw [Matrix.toEuclideanCLM_apply_apply] at hp
    simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, WithLp.ofLp_zero] using hp
  rw [Matrix.le_iff, zero_sub]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (hX0.add hX1).neg) fun u ↦ ?_
  set v := (TauCeti.PDE.sigmaPack (fun _ : Fin 2 ↦ (WithLp.toLp 2 u : EuclideanSpace ℝ ι))).ofLp
  have hpsd := (Matrix.le_iff.mp hU).dotProduct_mulVec_nonneg v
  have hAv_tot : (A + ε • A ^ 2) *ᵥ v = 0 := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, sq, ← Matrix.mulVec_mulVec,
      hdiag_ker (WithLp.toLp 2 u), Matrix.mulVec_zero, smul_zero, add_zero]
  have hblock : v ⬝ᵥ (Matrix.blockDiagonal' X *ᵥ v) = u ⬝ᵥ ((X 0 + X 1) *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sigma, Fin.sum_univ_two,
      Matrix.blockDiagonal'_apply, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [v, TauCeti.PDE.sigmaPack_apply]; ring
  simp only [star_trivial, Matrix.sub_mulVec, hAv_tot, zero_sub, dotProduct_neg, hblock] at hpsd
  simpa only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] using hpsd

omit [DecidableEq ι] in
private lemma penalization_maximizer_tendsto
    {x₀ : EuclideanSpace ℝ ι} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {u ψ : EuclideanSpace ℝ ι → ℝ} {h : EuclideanSpace ℝ ι}
    (hu_shift : ContinuousOn (fun x ↦ u (x + h)) (closedBall x₀ r₀))
    (hu_y : ContinuousOn u (closedBall x₀ r₀)) (hψ_cont : ContinuousOn ψ (closedBall x₀ r₀))
    (hstrict : ∀ x ∈ closedBall x₀ r₀, x ≠ x₀ → u (x + h) - u x < ψ x)
    (heq₀ : u (x₀ + h) - u x₀ = ψ x₀) :
    ∃ (xSeq ySeq : ℕ → EuclideanSpace ℝ ι),
      (∀ n : ℕ, IsMaxOn
        (fun z : EuclideanSpace ℝ (Σ _ : Fin 2, ι) ↦
          (u (TauCeti.PDE.sigmaUnpack z 0 + h) - ψ (TauCeti.PDE.sigmaUnpack z 0)) +
          (-u (TauCeti.PDE.sigmaUnpack z 1)) - (2 * ((n : ℝ) + 1)⁻¹)⁻¹ *
            ‖TauCeti.PDE.sigmaUnpack z 0 - TauCeti.PDE.sigmaUnpack z 1‖ ^ 2)
        {z | ∀ i : Fin 2, TauCeti.PDE.sigmaUnpack z i ∈ closedBall x₀ r₀}
        (TauCeti.PDE.sigmaPack (fun i : Fin 2 ↦ if i = 0 then xSeq n else ySeq n))) ∧
      Tendsto xSeq atTop (𝓝 x₀) ∧ Tendsto ySeq atTop (𝓝 x₀) := by
  set K : Set (EuclideanSpace ℝ (Σ _ : Fin 2, ι)) :=
    {z | ∀ i : Fin 2, TauCeti.PDE.sigmaUnpack z i ∈ closedBall x₀ r₀}
  have hcb := isCompact_closedBall x₀ r₀
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded
    (by rw [show K = ⋂ i : Fin 2, (unpackDiffCLM i) ⁻¹' closedBall x₀ r₀ by
          ext z; simp [K, unpackDiffCLM]]
        exact isClosed_iInter fun i ↦ isClosed_closedBall.preimage (unpackDiffCLM i).continuous)
    (isBounded_iff_forall_norm_le.mpr
      ⟨Real.sqrt (2 * (‖x₀‖ + r₀) ^ 2), fun z hz ↦ Real.le_sqrt_of_sq_le <| by
        rw [← TauCeti.PDE.sigmaPack_sigmaUnpack z, TauCeti.PDE.norm_sq_sigmaPack,
          Fin.sum_univ_two]
        have hb : ∀ i : Fin 2, ‖TauCeti.PDE.sigmaUnpack z i‖ ≤ ‖x₀‖ + r₀ := fun i ↦ by
          have hi : ‖TauCeti.PDE.sigmaUnpack z i - x₀‖ ≤ r₀ := by
            simpa [mem_closedBall, dist_eq_norm] using hz i
          calc ‖TauCeti.PDE.sigmaUnpack z i‖ = ‖(TauCeti.PDE.sigmaUnpack z i - x₀) + x₀‖ := by
                abel_nf
            _ ≤ ‖TauCeti.PDE.sigmaUnpack z i - x₀‖ + ‖x₀‖ := norm_add_le _ _
            _ ≤ ‖x₀‖ + r₀ := by linarith
        nlinarith [hb 0, hb 1, norm_nonneg (TauCeti.PDE.sigmaUnpack z 0),
          norm_nonneg (TauCeti.PDE.sigmaUnpack z 1)]⟩)
  set z₀ := TauCeti.PDE.sigmaPack (fun _ : Fin 2 ↦ x₀)
  have hz₀K : z₀ ∈ K := fun _ ↦ by simp [z₀, mem_closedBall_self hr₀.le]
  set G : EuclideanSpace ℝ (Σ _ : Fin 2, ι) → ℝ := fun z ↦
    (u (TauCeti.PDE.sigmaUnpack z 0 + h) - ψ (TauCeti.PDE.sigmaUnpack z 0)) +
    (-u (TauCeti.PDE.sigmaUnpack z 1))
  have hG_cont : ContinuousOn G K :=
    ((hu_shift.sub hψ_cont).comp (unpackDiffCLM 0).continuous.continuousOn
      fun _ (hz : _ ∈ K) ↦ hz 0).add
      ((hu_y.neg.comp (unpackDiffCLM 1).continuous.continuousOn) fun _ (hz : _ ∈ K) ↦ hz 1)
  have hGz₀ : G z₀ = 0 := by simp only [G, z₀, TauCeti.PDE.sigmaUnpack_sigmaPack]; linarith
  choose zSeq hzK hzMax using fun n : ℕ ↦ hK_comp.exists_isMaxOn ⟨z₀, hz₀K⟩
    (hG_cont.sub (contDiff_penalty (((n : ℝ) + 1)⁻¹)).continuous.continuousOn)
  set xSeq : ℕ → EuclideanSpace ℝ ι := fun n ↦ TauCeti.PDE.sigmaUnpack (zSeq n) 0
  set ySeq : ℕ → EuclideanSpace ℝ ι := fun n ↦ TauCeti.PDE.sigmaUnpack (zSeq n) 1
  obtain ⟨M_G, hM_G⟩ := hK_comp.bddAbove_image hG_cont
  have h_ineq : ∀ n : ℕ, ((n : ℝ) + 1) / 2 * ‖xSeq n - ySeq n‖ ^ 2 ≤ G (zSeq n) := fun n ↦ by
    have h1 : G z₀ - (2 * ((n : ℝ) + 1)⁻¹)⁻¹ *
        ‖TauCeti.PDE.sigmaUnpack z₀ 0 - TauCeti.PDE.sigmaUnpack z₀ 1‖ ^ 2 ≤
        G (zSeq n) - (2 * ((n : ℝ) + 1)⁻¹)⁻¹ * ‖xSeq n - ySeq n‖ ^ 2 := hzMax n hz₀K
    have hz₀_diff : TauCeti.PDE.sigmaUnpack z₀ 0 - TauCeti.PDE.sigmaUnpack z₀ 1 = 0 := by simp [z₀]
    have hcoeff : (2 * ((n : ℝ) + 1)⁻¹)⁻¹ = ((n : ℝ) + 1) / 2 := by field_simp
    rw [hGz₀, hz₀_diff, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero, hcoeff] at h1
    linarith
  have hdiff_lim : Tendsto (fun n ↦ xSeq n - ySeq n) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (show Tendsto (fun n : ℕ ↦ Real.sqrt (2 * max M_G 0 / ((n : ℝ) + 1))) atTop (𝓝 0) by
        have hmul : Tendsto (fun n : ℕ ↦ 2 * max M_G 0 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
          simpa only [mul_zero] using
            (tendsto_const_nhds (x := 2 * max M_G 0)).mul
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa only [Function.comp_def, mul_one_div, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp hmul)
    rw [sub_zero]
    have hGn : G (zSeq n) ≤ max M_G 0 := (hM_G ⟨zSeq n, hzK n, rfl⟩).trans (le_max_left _ _)
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀ (by positivity)).mpr (by linarith [h_ineq n]))
  have hx_tend : Tendsto xSeq atTop (𝓝 x₀) := by
    by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨η, hη, hsub_bad⟩ := hnot; choose m hm_ge hm_dist using hsub_bad
    obtain ⟨x_bar, hx_bar_cb, φ, hφ_mono, hx_φ⟩ := hcb.tendsto_subseq fun k ↦ (hzK (m k)) 0
    have hy_φ : Tendsto (fun k ↦ ySeq (m (φ k))) atTop (𝓝 x_bar) := by
      have hsub_d := hdiff_lim.comp
        ((tendsto_atTop_mono hm_ge tendsto_id).comp hφ_mono.tendsto_atTop)
      have hxy : Tendsto (fun k ↦ xSeq (m (φ k)) - (xSeq (m (φ k)) - ySeq (m (φ k))))
          atTop (𝓝 (x_bar - 0)) := hx_φ.sub hsub_d
      simpa only [sub_zero, sub_sub_cancel] using hxy
    have hz_φ : Tendsto (fun k ↦ zSeq (m (φ k))) atTop
        (𝓝 (TauCeti.PDE.sigmaPack (fun _ : Fin 2 ↦ x_bar))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm_eq : ∀ k, ‖zSeq (m (φ k)) - TauCeti.PDE.sigmaPack (fun _ : Fin 2 ↦ x_bar)‖ =
          Real.sqrt (‖xSeq (m (φ k)) - x_bar‖ ^ 2 + ‖ySeq (m (φ k)) - x_bar‖ ^ 2) := fun k ↦ by
        rw [← Real.sqrt_sq (norm_nonneg _)]; congr 1
        conv_lhs => rw [← TauCeti.PDE.sigmaPack_sigmaUnpack (zSeq (m (φ k))),
          ← TauCeti.PDE.sigmaPack_sub, TauCeti.PDE.norm_sq_sigmaPack, Fin.sum_univ_two]
        rfl
      simp_rw [hnorm_eq]
      have h12 := ((tendsto_iff_norm_sub_tendsto_zero.mp hx_φ).pow 2).add
        ((tendsto_iff_norm_sub_tendsto_zero.mp hy_φ).pow 2)
      rw [zero_pow two_ne_zero, add_zero] at h12
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h12
    have hG_nonneg : 0 ≤ G (TauCeti.PDE.sigmaPack (fun _ : Fin 2 ↦ x_bar)) :=
      ge_of_tendsto ((hG_cont.continuousWithinAt (fun _ ↦ by simp [hx_bar_cb])).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_φ
          (Eventually.of_forall fun k ↦ hzK (m (φ k)))))
        (Eventually.of_forall fun k ↦ (by positivity : (0 : ℝ) ≤ ((m (φ k) : ℝ) + 1) / 2 *
          ‖xSeq (m (φ k)) - ySeq (m (φ k))‖ ^ 2).trans (h_ineq (m (φ k))))
    have hx_ne : x_bar ≠ x₀ := by
      rintro rfl
      have hge := ge_of_tendsto (hx_φ.dist tendsto_const_nhds)
        (Eventually.of_forall fun k ↦ hm_dist (φ k))
      rw [dist_self] at hge; linarith
    have hstrict_bar := hstrict x_bar hx_bar_cb hx_ne
    simp only [G, TauCeti.PDE.sigmaUnpack_sigmaPack] at hG_nonneg; linarith
  exact ⟨xSeq, ySeq, fun n ↦ by
    rw [show TauCeti.PDE.sigmaPack (fun i : Fin 2 ↦ if i = 0 then xSeq n else ySeq n) = zSeq n
      from by ext ⟨i, j⟩; fin_cases i <;> simp [xSeq, ySeq]]
    exact hzMax n, hx_tend,
    by rw [show ySeq = fun n ↦ xSeq n - (xSeq n - ySeq n) from funext fun _ ↦ by abel]
       simpa only [sub_zero] using hx_tend.sub hdiff_lim⟩

private lemma crandallIshii_step_pucciMax
    {lam Lam R r₂ ε : ℝ} {c h x₀ x_n y_n : EuclideanSpace ℝ ι}
    {F : Matrix ι ι ℝ → ℝ} {u ψ : EuclideanSpace ℝ ι → ℝ}
    (hF : PaperLib.FullyNonlinearElliptic.IsUniformlyElliptic lam Lam F) (hε : 0 < ε)
    (hu_sub : TauCeti.PDE.IsEllipticViscositySubsolutionOn (ball c R) (fun _ _ _ M ↦ -F M) u)
    (hu_sup : TauCeti.PDE.IsEllipticViscositySupersolutionOn (ball c R) (fun _ _ _ M ↦ -F M) u)
    (hball_sub : ball x₀ r₂ ⊆ ball c R) (hshift_sub : ∀ z ∈ ball x₀ r₂, z + h ∈ ball c R)
    (hu_shift_cont : ContinuousOn (fun x ↦ u (x + h)) (ball x₀ r₂))
    (hu_y_cont : ContinuousOn u (ball x₀ r₂)) (hψ_cont : ContinuousOn ψ (ball x₀ r₂))
    (hψ_at : ContDiffAt ℝ 2 ψ x_n) (hxn : x_n ∈ ball x₀ r₂) (hyn : y_n ∈ ball x₀ r₂)
    (hmax : IsMaxOn
      (fun z : EuclideanSpace ℝ (Σ _ : Fin 2, ι) ↦
        (u (TauCeti.PDE.sigmaUnpack z 0 + h) - ψ (TauCeti.PDE.sigmaUnpack z 0)) +
        (-u (TauCeti.PDE.sigmaUnpack z 1)) -
        (2 * ε)⁻¹ * ‖TauCeti.PDE.sigmaUnpack z 0 - TauCeti.PDE.sigmaUnpack z 1‖ ^ 2)
      {z | ∀ i : Fin 2, TauCeti.PDE.sigmaUnpack z i ∈ ball x₀ r₂}
      (TauCeti.PDE.sigmaPack (fun i : Fin 2 ↦ if i = 0 then x_n else y_n))) :
    0 ≤ TauCeti.PDE.pucciMax lam Lam (TauCeti.PDE.ellipticHessianMatrix ψ x_n) := by
  let uPair : Fin 2 → EuclideanSpace ℝ ι → ℝ :=
    fun i ↦ if i = 0 then fun x ↦ u (x + h) - ψ x else fun y ↦ -u y
  let xPair : Fin 2 → EuclideanSpace ℝ ι := fun i ↦ if i = 0 then x_n else y_n
  let ΩPair : Fin 2 → Set (EuclideanSpace ℝ ι) := fun _ ↦ ball x₀ r₂
  set φ_pen : EuclideanSpace ℝ (Σ _ : Fin 2, ι) → ℝ := fun z ↦
    (2 * ε)⁻¹ * ‖TauCeti.PDE.sigmaUnpack z 0 - TauCeti.PDE.sigmaUnpack z 1‖ ^ 2
  have hloc_max : IsLocalMaxOn
      (fun z ↦ (∑ i : Fin 2, uPair i (TauCeti.PDE.sigmaUnpack z i)) - φ_pen z)
      {z | ∀ i : Fin 2, TauCeti.PDE.sigmaUnpack z i ∈ ΩPair i}
      (TauCeti.PDE.sigmaPack xPair) := by
    rw [show (fun z : EuclideanSpace ℝ (Σ _ : Fin 2, ι) ↦
        (∑ i : Fin 2, uPair i (TauCeti.PDE.sigmaUnpack z i)) - φ_pen z) =
        fun z ↦ (u (TauCeti.PDE.sigmaUnpack z 0 + h) - ψ (TauCeti.PDE.sigmaUnpack z 0)) +
          (-u (TauCeti.PDE.sigmaUnpack z 1)) - φ_pen z from
      funext fun z ↦ by simp [Fin.sum_univ_two, uPair]]
    exact hmax.isLocalMaxOn
  obtain ⟨X, hX_jet, _, hX_hi⟩ :=
    @TauCeti.PDE.crandallIshii_elliptic_of_isLocalMax_sub _ _ _ _ _ _ ΩPair uPair xPair ε φ_pen
      (fun _ ↦ isOpen_ball.locallyCompactSpace) (fun i ↦ by fin_cases i <;> assumption)
      (fun i ↦ by fin_cases i
                  · exact (hu_shift_cont.sub hψ_cont).upperSemicontinuousOn
                  · exact hu_y_cont.neg.upperSemicontinuousOn)
      (contDiff_penalty ε).contDiffAt hloc_max hε
  have hX0 := TauCeti.PDE.isSymm_of_mem_ellipticSuperjetClosure (hX_jet 0)
  have hX1 := TauCeti.PDE.isSymm_of_mem_ellipticSuperjetClosure (hX_jet 1)
  have hsum_le0 : X 0 + X 1 ≤ 0 := difference_hessian_nonpos_of_crandallIshii_penalty
    (TauCeti.PDE.sigmaPack xPair) hX0 hX1 hX_hi
  have hjet_u_x :
      (TauCeti.PDE.sigmaUnpack (∇ φ_pen (TauCeti.PDE.sigmaPack xPair)) 0 + ∇ ψ x_n,
        X 0 + TauCeti.PDE.ellipticHessianMatrix ψ x_n) ∈
      TauCeti.PDE.ellipticSuperjetClosure (ball c R) u (x_n + h) := by
    rw [TauCeti.PDE.ellipticHessianMatrix_eq_spatialHessianMatrix (fun _ ↦ ψ) 0 x_n]
    have h0 := (TauCeti.PDE.mem_ellipticSuperjetClosure_add_iff hψ_at).mp (hX_jet 0)
    rw [show (fun x ↦ uPair 0 x + ψ x) = fun z ↦ u (z + h) from funext fun x ↦ by simp [uPair]]
      at h0
    exact mem_ellipticSuperjetClosure_translate_to_ball hshift_sub h0
  have hF_ge0 := nonneg_of_mem_ellipticSuperjetClosure_subsol hF hu_sub hjet_u_x
  have hjet_u_y :
      (TauCeti.PDE.sigmaUnpack (∇ φ_pen (TauCeti.PDE.sigmaPack xPair)) 1, X 1) ∈
      TauCeti.PDE.ellipticSuperjetClosure (ball c R) (-u) y_n := by
    obtain ⟨h1s, yS, pS, XS, hyB, hyj, hyL, huy, hpL, hXL⟩ :=
      TauCeti.PDE.mem_ellipticSuperjetClosure_iff.mp (hX_jet 1)
    refine TauCeti.PDE.mem_ellipticSuperjetClosure_iff.mpr
      ⟨h1s, yS, pS, XS, fun n ↦ hball_sub (hyB n), fun n ↦ ?_, hyL, huy, hpL, hXL⟩
    obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp isOpen_ball (yS n) (hyB n)
    have hEq : ΩPair 1 ∩ ball (yS n) r = ball c R ∩ ball (yS n) r := by
      ext z; exact ⟨fun ⟨_, hb⟩ ↦ ⟨hball_sub (hbr hb), hb⟩, fun ⟨_, hb⟩ ↦ ⟨hbr hb, hb⟩⟩
    simpa only [uPair, one_ne_zero, ↓reduceIte] using
      (TauCeti.PDE.ellipticSuperjet_congr_nhds hr hEq) ▸ (hyj n)
  have hF_neg_ge0 := nonneg_of_mem_ellipticSuperjetClosure_subsol hF.neg_neg
    (isEllipticViscositySubsolutionOn_neg_iff_reflect.mpr hu_sup) hjet_u_y
  have hF_le0 : F (-X 1) ≤ 0 := by linarith
  have hF_diff := hF.upper_bound
    (hX0.add (TauCeti.PDE.ellipticHessianMatrix_isSymm hψ_at)) hX1.neg
  rw [show (X 0 + TauCeti.PDE.ellipticHessianMatrix ψ x_n) - (-X 1) =
      (X 0 + X 1) + TauCeti.PDE.ellipticHessianMatrix ψ x_n by abel] at hF_diff
  have hsub_add := TauCeti.PDE.pucciMax_add_le hF.le
    (X 0 + X 1) (TauCeti.PDE.ellipticHessianMatrix ψ x_n)
  have hnonpos_X : TauCeti.PDE.pucciMax lam Lam (X 0 + X 1) ≤ 0 := by
    have hcs : TauCeti.PDE.coefficientSymmetricPart (X 0 + X 1) ≤ 0 := by
      rwa [TauCeti.PDE.coefficientSymmetricPart_eq_self_of_isSymm (hX0.add hX1)]
    have h12 := TauCeti.PDE.pucciMax_le_mul_trace_and_nonpos_of_nonpos hF.pos.le hF.le hcs
    exact h12.1.trans h12.2
  linarith

/-- **Translation differences solve Pucci subsolution inequalities** (Caffarelli–Cabré, Thm 5.3):
if `F` is `(λ, Λ)`-uniformly elliptic and `u` is a continuous viscosity solution of `-F(D²u) = 0`
on `B(c, R)`, then `v(x) := u(x + h) - u(x)` is a viscosity subsolution of `pucciSubOp lam Lam 0`
(`ℳ⁺_{λ,Λ}(D²v) ≥ 0`) on `B(c, R - ‖h‖)`. -/
theorem isEllipticViscositySubsolutionOn_translate_sub
    {lam Lam R : ℝ} {c : EuclideanSpace ℝ ι} {F : Matrix ι ι ℝ → ℝ}
    {u : EuclideanSpace ℝ ι → ℝ}
    (hF : PaperLib.FullyNonlinearElliptic.IsUniformlyElliptic lam Lam F)
    (h : EuclideanSpace ℝ ι) (hu_cont : ContinuousOn u (Metric.ball c R))
    (hu_sol : TauCeti.PDE.IsEllipticViscositySolutionOn (Metric.ball c R)
      (fun _ _ _ M ↦ -F M) u) :
    TauCeti.PDE.IsEllipticViscositySubsolutionOn (Metric.ball c (R - ‖h‖))
      (pucciSubOp lam Lam 0) (fun x ↦ u (x + h) - u x) := by
  obtain ⟨hu_sub, hu_sup⟩ := TauCeti.PDE.isEllipticViscositySolutionOn_iff.mp hu_sol
  rw [TauCeti.PDE.isEllipticViscositySubsolutionOn_iff]; intro x₀ hx₀ φ hφ htouch
  obtain ⟨heq₀, δ_t, hδ_t, hle_t⟩ := TauCeti.PDE.touchesFromAbove_iff.mp htouch
  set r₀ : ℝ := min (δ_t / 2) ((R - ‖h‖ - dist x₀ c) / 2)
  have hr₀ : 0 < r₀ := lt_min (half_pos hδ_t) (half_pos (sub_pos.mpr (mem_ball.mp hx₀)))
  have hcb_sub : closedBall x₀ r₀ ⊆ ball c (R - ‖h‖) := fun z hz ↦ by
    rw [mem_closedBall] at hz; rw [mem_ball]
    linarith [dist_triangle z x₀ c, (min_le_right _ _ : r₀ ≤ (R - ‖h‖ - dist x₀ c) / 2)]
  have hcb_ballR : closedBall x₀ r₀ ⊆ ball c R :=
    fun z hz ↦ ball_subset_ball (by linarith [norm_nonneg h]) (hcb_sub hz)
  have hcb_shift_ballR : ∀ z ∈ closedBall x₀ r₀, z + h ∈ ball c R := fun z hz ↦ by
    have hz1 : dist z c < R - ‖h‖ := mem_ball.mp (hcb_sub hz)
    rw [mem_ball, dist_eq_norm, show z + h - c = (z - c) + h by abel]
    have htri := norm_add_le (z - c) h; rw [← dist_eq_norm] at htri; linarith
  have hpucci_delta : ∀ δ : ℝ, 0 < δ → 0 ≤ TauCeti.PDE.pucciMax lam Lam
      (TauCeti.PDE.ellipticHessianMatrix φ x₀ + (2 * δ) • (1 : Matrix ι ι ℝ)) := fun δ hδ ↦ by
    set q_δ : EuclideanSpace ℝ ι → ℝ := fun x ↦ δ * ‖x - x₀‖ ^ 2
    have hq_eq : q_δ = fun x ↦ 0 + ⟪(0 : EuclideanSpace ℝ ι), x - x₀⟫_ℝ +
        ⟪((2 * δ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) (x - x₀), x - x₀⟫_ℝ / 2 := by
      ext x; simp [q_δ, real_inner_smul_left]; ring
    obtain ⟨hq_cd, hq_hess⟩ := contDiff_quad_and_hessian
      ((2 * δ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))
      (fun a b ↦ by simp [real_inner_smul_left, real_inner_smul_right]) 0 0 x₀
    rw [← hq_eq] at hq_cd hq_hess
    have hq_hess_val : ∀ y, TauCeti.PDE.ellipticHessianMatrix q_δ y =
        (2 * δ) • (1 : Matrix ι ι ℝ) := fun y ↦ by
      rw [hq_hess y]; ext i j; simp [EuclideanSpace.single, PiLp.single_apply, Matrix.one_apply]
    set ψ : EuclideanSpace ℝ ι → ℝ := fun x ↦ φ x + q_δ x
    have hψ_at : ContDiffAt ℝ 2 ψ x₀ := hφ.add hq_cd.contDiffAt
    obtain ⟨r₁, hr₁, hψ_c2_ball⟩ := Metric.eventually_nhds_iff.mp (hψ_at.eventually (by norm_num))
    set r₂ : ℝ := min r₀ (r₁ / 2)
    have hr₂ : 0 < r₂ := lt_min hr₀ (half_pos hr₁)
    have hcb₂_sub : closedBall x₀ r₂ ⊆ closedBall x₀ r₀ :=
      closedBall_subset_closedBall (min_le_left _ _)
    have hψ_c2_on : ∀ z ∈ closedBall x₀ r₂, ContDiffAt ℝ 2 ψ z := fun z hz ↦
      hψ_c2_ball (by linarith [(mem_closedBall.mp hz).trans (min_le_right _ _)])
    have hψ_cont : ContinuousOn ψ (closedBall x₀ r₂) :=
      fun z hz ↦ (hψ_c2_on z hz).continuousAt.continuousWithinAt
    have hu_shift_cont : ContinuousOn (fun x ↦ u (x + h)) (closedBall x₀ r₂) :=
      (hu_cont.comp (continuous_id.add continuous_const).continuousOn)
        fun z hz ↦ hcb_shift_ballR z (hcb₂_sub hz)
    have hu_y_cont : ContinuousOn u (closedBall x₀ r₂) := hu_cont.mono (hcb₂_sub.trans hcb_ballR)
    have hstrict : ∀ x ∈ closedBall x₀ r₂, x ≠ x₀ → u (x + h) - u x < ψ x := fun x hx hne ↦ by
      have hx_r₀ : x ∈ closedBall x₀ r₀ := hcb₂_sub hx
      have hx_lt : ‖x - x₀‖ < δ_t := by
        have h1 : ‖x - x₀‖ ≤ r₀ := by simpa [mem_closedBall, dist_eq_norm] using hx_r₀
        linarith [(min_le_left _ _ : r₀ ≤ δ_t / 2)]
      have hle_φ := hle_t (hcb_sub hx_r₀) hx_lt
      have hpos_q : 0 < q_δ x :=
        mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
      dsimp only [ψ]; linarith
    obtain ⟨xSeq, ySeq, hxy_max, hx_lim, hy_lim⟩ := penalization_maximizer_tendsto hr₂
      hu_shift_cont hu_y_cont hψ_cont hstrict (by simp [ψ, q_δ, heq₀])
    have hstep_n : ∀ᶠ n : ℕ in atTop,
        0 ≤ TauCeti.PDE.pucciMax lam Lam (TauCeti.PDE.ellipticHessianMatrix ψ (xSeq n)) := by
      filter_upwards [(hx_lim.eventually (isOpen_ball.mem_nhds (mem_ball_self hr₂))).and
        (hy_lim.eventually (isOpen_ball.mem_nhds (mem_ball_self hr₂)))] with n ⟨hxn, hyn⟩
      exact crandallIshii_step_pucciMax hF (by positivity) hu_sub hu_sup
        (ball_subset_closedBall.trans (hcb₂_sub.trans hcb_ballR))
        (fun z hz ↦ hcb_shift_ballR z (hcb₂_sub (ball_subset_closedBall hz)))
        (hu_shift_cont.mono ball_subset_closedBall) (hu_y_cont.mono ball_subset_closedBall)
        (hψ_cont.mono ball_subset_closedBall) (hψ_c2_on (xSeq n) (ball_subset_closedBall hxn))
        hxn hyn (fun z hz ↦ hxy_max n (fun i ↦ ball_subset_closedBall (hz i)))
    have hhess_lim : Tendsto (fun n ↦ TauCeti.PDE.ellipticHessianMatrix ψ (xSeq n))
        atTop (𝓝 (TauCeti.PDE.ellipticHessianMatrix ψ x₀)) := by
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      have h1 := ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ)
        (EuclideanSpace.single i (1 : ℝ))).continuous.tendsto _).comp
        (((hψ_at.fderiv_right (m := 1) le_rfl).continuousAt_fderiv one_ne_zero).tendsto.comp
          hx_lim)
      simpa only [Function.comp_def, TauCeti.PDE.ellipticHessianMatrix_apply,
        ContinuousLinearMap.apply_apply] using
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.tendsto
          _).comp h1
    have hge0 := ge_of_tendsto
      (((PaperLib.FullyNonlinearElliptic.continuous_pucciMax lam Lam).tendsto _).comp hhess_lim)
      hstep_n
    rw [show TauCeti.PDE.ellipticHessianMatrix ψ x₀ =
        TauCeti.PDE.ellipticHessianMatrix φ x₀ + (2 * δ) • (1 : Matrix ι ι ℝ) from by
      change TauCeti.PDE.ellipticHessianMatrix (φ + q_δ) x₀ = _
      rw [TauCeti.PDE.ellipticHessianMatrix_add hφ hq_cd.contDiffAt, hq_hess_val x₀]] at hge0
    exact hge0
  have harg : Tendsto (fun m : ℕ ↦ TauCeti.PDE.ellipticHessianMatrix φ x₀ +
      (2 * ((m : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ))
      atTop (𝓝 (TauCeti.PDE.ellipticHessianMatrix φ x₀)) := by
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := TauCeti.PDE.ellipticHessianMatrix φ x₀)).add
        (tendsto_two_mul_inv.smul (tendsto_const_nhds (x := (1 : Matrix ι ι ℝ))))
  have hge := ge_of_tendsto
    (((PaperLib.FullyNonlinearElliptic.continuous_pucciMax lam Lam).tendsto _).comp harg)
    (Eventually.of_forall fun m ↦ hpucci_delta _ (by positivity))
  simp only [pucciSubOp_apply, Pi.zero_apply, zero_sub]; linarith

/-- **Translation differences solve Pucci supersolution inequalities** (Caffarelli–Cabré,
Thm 5.3): if `F` is `(λ, Λ)`-uniformly elliptic and `u` is a continuous viscosity solution of
`-F(D²u) = 0` on `B(c, R)`, then `v(x) := u(x + h) - u(x)` is a viscosity supersolution of
`pucciSuperOp lam Lam 0` (`ℳ⁻_{λ,Λ}(D²v) ≤ 0`) on `B(c, R - ‖h‖)`. -/
theorem isEllipticViscositySupersolutionOn_translate_sub
    {lam Lam R : ℝ} {c : EuclideanSpace ℝ ι} {F : Matrix ι ι ℝ → ℝ}
    {u : EuclideanSpace ℝ ι → ℝ}
    (hF : PaperLib.FullyNonlinearElliptic.IsUniformlyElliptic lam Lam F)
    (h : EuclideanSpace ℝ ι) (hu_cont : ContinuousOn u (Metric.ball c R))
    (hu_sol : TauCeti.PDE.IsEllipticViscositySolutionOn (Metric.ball c R)
      (fun _ _ _ M ↦ -F M) u) :
    TauCeti.PDE.IsEllipticViscositySupersolutionOn (Metric.ball c (R - ‖h‖))
      (pucciSuperOp lam Lam 0) (fun x ↦ u (x + h) - u x) := by
  obtain ⟨hu_sub, hu_sup⟩ := TauCeti.PDE.isEllipticViscositySolutionOn_iff.mp hu_sol
  have hneg_sol : TauCeti.PDE.IsEllipticViscositySolutionOn (Metric.ball c R)
      (fun _ _ _ M ↦ -(-F (-M))) (-u) :=
    TauCeti.PDE.isEllipticViscositySolutionOn_iff.mpr
      ⟨isEllipticViscositySubsolutionOn_neg_iff_reflect.mpr hu_sup,
        (isEllipticViscositySubsolutionOn_neg_iff_reflect
          (Ω := Metric.ball c R) (F := fun M ↦ -F (-M)) (u := -u)).mp
            (by simpa only [neg_neg] using hu_sub)⟩
  have hsub_neg :=
    isEllipticViscositySubsolutionOn_translate_sub hF.neg_neg h hu_cont.neg hneg_sol
  rw [show (fun x ↦ (-u) (x + h) - (-u) x) = -(fun x ↦ u (x + h) - u x) from
    funext fun x ↦ by simp only [Pi.neg_apply]; ring, ← neg_zero] at hsub_neg
  exact (isEllipticViscositySubsolutionOn_pucciSubOp_neg_iff hF.le).mp hsub_neg

end TranslationIncrements

end FullyNonlinearElliptic
