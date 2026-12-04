/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.LagrangianPhase.Basic

import PaperLib.Analysis.PDE.LagrangianPhase.CriticalConcavity
import PaperLib.Analysis.PDE.LagrangianPhase.Regularity
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Dirichlet Problem and Interior Regularity for the Lagrangian Phase Equation

Classical Dirichlet solution predicate, uniqueness, planar zero-phase interior Hessian bound,
scale-invariant interior $C^{2,\gamma}$ regularity estimates, explicit ball solvers, and sharpness
obstructions for the inhomogeneous Lagrangian phase equation
`lagrangianPhase (coordHessianMatrix u x) = ψ x` on `EuclideanSpace ℝ (Fin n)`:

1. **Classical Dirichlet solutions and uniqueness**: `IsLagrangianPhaseDirichletSolution` (`_def`,
   `_iff`) for `C²(Ω) ∩ C⁰(closure Ω)` solutions and bounded-domain uniqueness
   `lagrangianPhase_dirichletSolution_unique`.
2. **Planar zero-phase interior Hessian bound**: `norm_hessianMatrix_zero_le_two_mul_of_zeroPhase`,
   proving `‖coordHessianMatrix u 0‖ ≤ 2 * L` for `C²` solutions of `F(D²u) = 0` on the planar
   unit disk with `‖∇ u‖ ≤ L` via holomorphicity of `u_{x₀} - i u_{x₁}` and Cauchy's estimate.
3. **Scale-invariant critical and supercritical interior $C^{2,\gamma}$ estimates**:
   `critical_c2Holder_dim_one`, `critical_c2Holder_of_three_le` (`n = m + 3 ≥ 3`), and
   `critical_c2Holder_of_supercritical` (`n = m + 2 ≥ 2`), together with the harmonic cubic
   sharpness witness `not_critical_c2Holder_without_hessianBound`.
4. **Explicit ball solvers and punctured-disk obstruction**:
   `existsUnique_dirichletSolution_dim_one_ball` via double interval integration,
   `existsUnique_dirichletSolution_ball_constantPhase_quadratic` for constant phases in `n ≥ 2`,
   and the planar punctured-disk convexity obstruction
   `not_exists_dirichletSolution_puncturedBall_fin_two`.

## Main declarations (`PaperLib.Analysis.PDE.LagrangianPhase`)

- `IsLagrangianPhaseDirichletSolution`, `isLagrangianPhaseDirichletSolution_def`,
  `isLagrangianPhaseDirichletSolution_iff`, `lagrangianPhase_dirichletSolution_unique`
- `norm_hessianMatrix_zero_le_two_mul_of_zeroPhase`
- `critical_c2Holder_dim_one`, `critical_c2Holder_of_three_le`,
  `critical_c2Holder_of_supercritical`, `not_critical_c2Holder_without_hessianBound`
- `existsUnique_dirichletSolution_dim_one_ball`,
  `existsUnique_dirichletSolution_ball_constantPhase_quadratic`,
  `not_exists_dirichletSolution_puncturedBall_fin_two`

## References

- R. Harvey and H. B. Lawson, Jr., *Calibrated geometries*, Acta Math. **148** (1982), 47–157,
  `doi:10.1007/bf02392726`.
- L. Caffarelli, L. Nirenberg, and J. Spruck, *The Dirichlet problem for nonlinear second order
  elliptic equations, III: Functions of the eigenvalues of the Hessian*, Acta Math. **155** (1985),
  261–301, `doi:10.1007/bf02392544`.
- Y. Yuan, *A Bernstein problem for special Lagrangian equations*, Invent. Math. **150** (2002),
  117–125, `doi:10.1007/s00222-002-0232-0`.
- Y. Yuan, *Global solutions to special Lagrangian equations*, Proc. Amer. Math. Soc. **134**
  (2006), 1355–1358, `doi:10.1090/s0002-9939-05-08081-0`.
- M. Warren and Y. Yuan, *Hessian estimates for the sigma-2 equation in dimension 3*, Comm. Pure
  Appl. Math. **62** (2009), 305–321, `doi:10.1002/cpa.20250`.
- D. Wang and Y. Yuan, *Hessian estimates for special Lagrangian equations with critical and
  supercritical phases in general dimensions*, Amer. J. Math. **136** (2014), 481–499,
  `doi:10.1353/ajm.2014.0009`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.LagrangianPhase

open PaperLib.PDE
open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace
open scoped _root_.ContDiff Gradient Matrix Matrix.Norms.Elementwise
open scoped NNReal RealInnerProductSpace Topology

/-! ### 1. Classical Dirichlet Solution Interface and Quadratic Helpers -/

section DirichletSolution

/-- A function `u : EuclideanSpace ℝ (Fin n) → ℝ` is a classical `C²(Ω) ∩ C⁰(closure Ω)` solution
of the Lagrangian phase Dirichlet problem `lagrangianPhase (coordHessianMatrix u x) = ψ x` in `Ω`
with boundary data `u = φ` on `frontier Ω`. -/
@[expose] def IsLagrangianPhaseDirichletSolution {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (ψ φ u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧ ContinuousOn u (closure Ω) ∧
    (∀ x ∈ Ω, lagrangianPhase (coordHessianMatrix u x) = ψ x) ∧
    (∀ x ∈ frontier Ω, u x = φ x)

/-- Definitional equality for `IsLagrangianPhaseDirichletSolution`. -/
theorem isLagrangianPhaseDirichletSolution_def {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (ψ φ u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLagrangianPhaseDirichletSolution Ω ψ φ u =
      (ContDiffOn ℝ 2 u Ω ∧ ContinuousOn u (closure Ω) ∧
        (∀ x ∈ Ω, lagrangianPhase (coordHessianMatrix u x) = ψ x) ∧
        (∀ x ∈ frontier Ω, u x = φ x)) := rfl

@[grind =]
theorem isLagrangianPhaseDirichletSolution_iff {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (ψ φ u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLagrangianPhaseDirichletSolution Ω ψ φ u ↔
      ContDiffOn ℝ 2 u Ω ∧ ContinuousOn u (closure Ω) ∧
        (∀ x ∈ Ω, lagrangianPhase (coordHessianMatrix u x) = ψ x) ∧
        (∀ x ∈ frontier Ω, u x = φ x) := Iff.rfl

/-- Uniqueness of classical Dirichlet solutions to the inhomogeneous Lagrangian phase equation on
any bounded open domain `Ω ⊆ EuclideanSpace ℝ (Fin n)` with `0 < n`. -/
theorem lagrangianPhase_dirichletSolution_unique {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {ψ φ u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsLagrangianPhaseDirichletSolution Ω ψ φ u)
    (hv : IsLagrangianPhaseDirichletSolution Ω ψ φ v) :
    ∀ x ∈ closure Ω, u x = v x := by
  rw [isLagrangianPhaseDirichletSolution_iff] at hu hv
  exact lagrangianPhase_dirichlet_unique hn hΩ_open hΩ_bdd
    hu.1 hv.1 hu.2.1 hv.2.1
    hu.2.2.1 hv.2.2.1 (fun x hx ↦ (hu.2.2.2 x hx).trans (hv.2.2.2 x hx).symm)

private lemma contDiff_quadAffine {n : ℕ} (c R a : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * c * (‖y‖ ^ 2 - R ^ 2) + ⟪b, y⟫_ℝ + a) :=
  ((contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)).add
    (innerSL ℝ b).contDiff).add contDiff_const

private lemma partialDeriv_quadAffine {n : ℕ} (c R a : ℝ) (b : EuclideanSpace ℝ (Fin n))
    (j : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    partialDeriv j (fun z : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * c * (‖z‖ ^ 2 - R ^ 2) + ⟪b, z⟫_ℝ + a) y = c * y j + b j := by
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2 - R ^ 2)
      ((2 : ℝ) • innerSL ℝ y) y := by
    have hinner : (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2 - R ^ 2) =
        fun z ↦ ⟪z, z⟫_ℝ - R ^ 2 := funext fun z ↦ by rw [real_inner_self_eq_norm_sq]
    rw [hinner]
    refine (((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).congr_fderiv ?_).sub_const (R ^ 2)
    ext v; simp [real_inner_comm, two_smul]
  have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * c * (‖z‖ ^ 2 - R ^ 2) + ⟪b, z⟫_ℝ + a)
      (((1 / 2 : ℝ) * c) • ((2 : ℝ) • innerSL ℝ y) + innerSL ℝ b) y :=
    ((hsq.const_mul ((1 / 2 : ℝ) * c)).add (innerSL ℝ b).hasFDerivAt).add_const a
  rw [partialDeriv_apply, hfd.fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    one_mul, conj_trivial, smul_eq_mul]
  ring

private lemma hessianMatrix_quadAffine {n : ℕ} (c R a : ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    coordHessianMatrix (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * c * (‖y‖ ^ 2 - R ^ 2) + ⟪b, y⟫_ℝ + a) x =
      c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ c * y j + b j)
      (c • EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.const_mul c).add_const (b j)
  rw [coordHessianMatrix_apply,
    partialDeriv_congr_nhds i (Eventually.of_forall (partialDeriv_quadAffine c R a b j)),
    partialDeriv_apply, hfd.fderiv, smul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    smul_eq_mul]
  change c * Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) j = c * if i = j then 1 else 0
  by_cases hij : i = j <;> simp [hij]

end DirichletSolution

/-! ### 2. Planar Zero-Phase Interior Hessian Bound -/

section PlanarZeroPhaseHessian

private def eucOfComplex : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.re, z.im]
  invFun x := ⟨x 0, x 1⟩
  left_inv z := Complex.ext (by simp) (by simp)
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' r z := by ext i; fin_cases i <;> simp
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq]

private lemma trace_eq_zero_of_lagrangianPhase_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsHermitian) (hphase : lagrangianPhase M = 0) : M.trace = 0 := by
  rw [lagrangianPhase_eq_sum_eigenvalues hM, Fin.sum_univ_two] at hphase
  have harctan : Real.arctan (hM.eigenvalues 0) = Real.arctan (-hM.eigenvalues 1) := by
    rw [Real.arctan_neg]; linarith
  rw [hM.trace_eq_sum_eigenvalues, Fin.sum_univ_two, Real.arctan_injective harctan]; simp

/-- Planar zero-phase interior Hessian estimate on the unit disk: every `C²` solution `u` of
`lagrangianPhase (coordHessianMatrix u x) = 0` on `ball (0 : EuclideanSpace ℝ (Fin 2)) 1` with
gradient bound `‖∇ u x‖ ≤ L` (`0 ≤ L`) satisfies `‖coordHessianMatrix u 0‖ ≤ 2 * L`. -/
theorem norm_hessianMatrix_zero_le_two_mul_of_zeroPhase
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hu : ContDiffOn ℝ 2 u (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hgrad : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖∇ u x‖ ≤ L)
    (hzero : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      lagrangianPhase (coordHessianMatrix u x) = 0) : ‖coordHessianMatrix u 0‖ ≤ 2 * L := by
  have he1 : eucOfComplex 1 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [eucOfComplex]
  have heI : eucOfComplex Complex.I = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [eucOfComplex]
  let f : ℂ → ℂ := fun z ↦ Complex.ofReal (partialDeriv 0 u (eucOfComplex z)) -
    Complex.I * Complex.ofReal (partialDeriv 1 u (eucOfComplex z))
  have hf_diff : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ f z ∧
      deriv f z = (coordHessianMatrix u (eucOfComplex z) 0 0 : ℂ) -
        Complex.I * (coordHessianMatrix u (eucOfComplex z) 0 1 : ℂ) := fun z hz ↦ by
    have hz_euc : eucOfComplex z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simpa [mem_ball, dist_zero_right, eucOfComplex.norm_map] using hz
    have hu_at := hu.contDiffAt (isOpen_ball.mem_nhds hz_euc)
    have h0_at :=
      (ContDiffAt.partialDeriv hu_at (m := 1) (by norm_num) 0).differentiableAt one_ne_zero
    have h1_at :=
      (ContDiffAt.partialDeriv hu_at (m := 1) (by norm_num) 1).differentiableAt one_ne_zero
    let Df : ℂ →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp ((fderiv ℝ (partialDeriv 0 u) (eucOfComplex z)).comp
        eucOfComplex.toContinuousLinearMap) -
      Complex.I • Complex.ofRealCLM.comp ((fderiv ℝ (partialDeriv 1 u) (eucOfComplex z)).comp
        eucOfComplex.toContinuousLinearMap)
    have hfd : HasFDerivAt f Df z := by
      have hf0 := Complex.ofRealCLM.hasFDerivAt.comp z
        (h0_at.hasFDerivAt.comp z eucOfComplex.toContinuousLinearMap.hasFDerivAt)
      have hf1 := (Complex.ofRealCLM.hasFDerivAt.comp z
        (h1_at.hasFDerivAt.comp z eucOfComplex.toContinuousLinearMap.hasFDerivAt)).const_smul
        Complex.I
      convert hf0.sub hf1 using 1; ext w; simp [f, smul_eq_mul]
    have h10 : coordHessianMatrix u (eucOfComplex z) 1 0 =
        coordHessianMatrix u (eucOfComplex z) 0 1 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) (isSymm_hessianMatrix hu_at)
    have htr := trace_eq_zero_of_lagrangianPhase_fin_two
      (hessianMatrix_isHermitian hu_at) (hzero _ hz_euc)
    have h11 : coordHessianMatrix u (eucOfComplex z) 1 1 =
        -coordHessianMatrix u (eucOfComplex z) 0 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at htr; linarith
    have hL1 : fderiv ℝ f z 1 = (coordHessianMatrix u (eucOfComplex z) 0 0 : ℂ) -
        Complex.I * (coordHessianMatrix u (eucOfComplex z) 0 1 : ℂ) := by
      rw [hfd.fderiv]; simp [Df, he1, partialDeriv_apply, coordHessianMatrix_apply, smul_eq_mul]
    have hLI : fderiv ℝ f z Complex.I = Complex.I • fderiv ℝ f z 1 := by
      have hD0 : (fderiv ℝ (partialDeriv 0 u) (eucOfComplex z)) (eucOfComplex Complex.I) =
          coordHessianMatrix u (eucOfComplex z) 0 1 := by
        rw [heI, ← partialDeriv_apply, ← coordHessianMatrix_apply, h10]
      have hD1 : (fderiv ℝ (partialDeriv 1 u) (eucOfComplex z)) (eucOfComplex Complex.I) =
          -coordHessianMatrix u (eucOfComplex z) 0 0 := by
        rw [heI, ← partialDeriv_apply, ← coordHessianMatrix_apply, h11]
      rw [hL1, hfd.fderiv]
      change Complex.ofReal ((fderiv ℝ (partialDeriv 0 u) (eucOfComplex z))
          (eucOfComplex Complex.I)) -
        Complex.I * Complex.ofReal ((fderiv ℝ (partialDeriv 1 u) (eucOfComplex z))
          (eucOfComplex Complex.I)) = _
      rw [hD0, hD1, Complex.ofReal_neg, smul_eq_mul]; ring_nf; simp [Complex.I_sq]
    refine ⟨differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hfd.differentiableAt, hLI⟩, ?_⟩
    rw [(complexOfReal_hasDerivAt hfd.differentiableAt hLI).deriv]; simp [hL1]
  have hdiff_on : DifferentiableOn ℂ f (closedBall (0 : ℂ) (1 / 2)) := fun z hz ↦
    (hf_diff z (by
      rw [mem_ball, dist_zero_right]; rw [mem_closedBall, dist_zero_right] at hz; linarith)
    ).1.differentiableWithinAt
  have hsphere : ∀ z ∈ sphere (0 : ℂ) (1 / 2), ‖f z‖ ≤ L := fun z hz ↦ by
    have hz_euc : eucOfComplex z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_ball, dist_zero_right, eucOfComplex.norm_map]
      rw [mem_sphere, dist_zero_right] at hz; linarith
    have hfz_norm : ‖f z‖ = ‖∇ u (eucOfComplex z)‖ := by
      rw [Complex.norm_def, Complex.normSq_apply, ← spatialGrad_eq_gradient,
        EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [f, Real.norm_eq_abs, sq]
    rw [hfz_norm]; exact hgrad _ hz_euc
  have hbound : ‖deriv f 0‖ ≤ 2 * L := by
    linarith [Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 1 / 2) (C := L)
      (by norm_num) (hdiff_on.mono closure_ball_subset_closedBall).diffContOnCl hsphere]
  have hderiv0 : deriv f 0 = (coordHessianMatrix u 0 0 0 : ℂ) -
      Complex.I * (coordHessianMatrix u 0 0 1 : ℂ) := by
    simpa [map_zero] using (hf_diff 0 (mem_ball_self zero_lt_one)).2
  have hu0 : ContDiffAt ℝ 2 u 0 := hu.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have h10_0 : coordHessianMatrix u 0 1 0 = coordHessianMatrix u 0 0 1 := by
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) (isSymm_hessianMatrix hu0)
  have htr0 := trace_eq_zero_of_lagrangianPhase_fin_two
    (hessianMatrix_isHermitian hu0) (hzero 0 (mem_ball_self zero_lt_one))
  have h11_0 : coordHessianMatrix u 0 1 1 = -coordHessianMatrix u 0 0 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at htr0; linarith
  have h00_le : |coordHessianMatrix u 0 0 0| ≤ 2 * L :=
    (show coordHessianMatrix u 0 0 0 = (deriv f 0).re by simp [hderiv0]) ▸
      (Complex.abs_re_le_norm (deriv f 0)).trans hbound
  have h01_le : |coordHessianMatrix u 0 0 1| ≤ 2 * L := by
    rw [show coordHessianMatrix u 0 0 1 = -(deriv f 0).im by simp [hderiv0], abs_neg]
    exact (Complex.abs_im_le_norm (deriv f 0)).trans hbound
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j; fin_cases i <;> fin_cases j <;> rw [Real.norm_eq_abs]
  · exact h00_le
  · exact h01_le
  · change |coordHessianMatrix u 0 1 0| ≤ 2 * L; rw [h10_0]; exact h01_le
  · change |coordHessianMatrix u 0 1 1| ≤ 2 * L; rw [h11_0, abs_neg]; exact h00_le

end PlanarZeroPhaseHessian

/-! ### 3. Scale-Invariant Critical and Supercritical Interior $C^{2,\gamma}$ Estimates -/

section CriticalInteriorC2Holder

private lemma norm_fderiv_eq_norm_gradient {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖fderiv ℝ f x‖ = ‖∇ f x‖ := by
  rw [← toDual_gradient, LinearIsometryEquiv.norm_map]

/-- Unconditional one-dimensional interior $C^{2,1/2}$ estimate for classical solutions of
`lagrangianPhase (coordHessianMatrix u x) = ψ x` on `ball x₀ r ⊆ EuclideanSpace ℝ (Fin 1)`, via
`u'' = tan ∘ ψ` and the mean value inequality on `closedBall x₀ (r / 2)`. -/
theorem critical_c2Holder_dim_one {M₂ Mψ₁ : ℝ} (hM₂ : 0 ≤ M₂) (hMψ₁ : 0 ≤ Mψ₁) :
    ∃ (γ C_EK : ℝ), 0 < γ ∧ γ < 1 ∧ 0 < C_EK ∧
      ∀ ⦃x₀ : EuclideanSpace ℝ (Fin 1)⦄ ⦃r : ℝ⦄ ⦃u ψ : EuclideanSpace ℝ (Fin 1) → ℝ⦄,
        0 < r → ContDiffOn ℝ 2 u (ball x₀ r) →
        (∀ x ∈ ball x₀ r, ‖coordHessianMatrix u x‖ ≤ M₂) → ContDiffOn ℝ 1 ψ (ball x₀ r) →
        (∀ x ∈ ball x₀ r, r * ‖∇ ψ x‖ ≤ Mψ₁) →
        (∀ x ∈ ball x₀ r, lagrangianPhase (coordHessianMatrix u x) = ψ x) →
        ∀ x ∈ closedBall x₀ (r / 2), ∀ y ∈ closedBall x₀ (r / 2),
          ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤ C_EK * (‖x - y‖ / r) ^ γ := by
  refine ⟨1 / 2, (1 + M₂ ^ 2) * (Mψ₁ + 1), by norm_num, by norm_num, by positivity, ?_⟩
  intro x₀ r u ψ hr hu hM₂_u hψ hMψ₁_ψ hpde x hx y hy
  have hsub : closedBall x₀ (r / 2) ⊆ ball x₀ r := closedBall_subset_ball (half_lt_self hr)
  have harc : ∀ z ∈ ball x₀ r, Real.arctan (coordHessianMatrix u z 0 0) = ψ z := fun z hz ↦ by
    have hdiag : coordHessianMatrix u z = Matrix.diagonal (fun _ ↦ coordHessianMatrix u z 0 0) := by
      ext i j; fin_cases i; fin_cases j; simp
    have h := hpde z hz; rwa [hdiag, lagrangianPhase_diagonal, Fin.sum_univ_one] at h
  have htan_eq : ∀ z ∈ ball x₀ r, coordHessianMatrix u z 0 0 = Real.tan (ψ z) := fun z hz ↦ by
    rw [← harc z hz, Real.tan_arctan]
  have hcos_pos : ∀ z ∈ ball x₀ r, 0 < Real.cos (ψ z) := fun z hz ↦ by
    rw [← harc z hz]
    exact Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have hfd_tan : ∀ z ∈ closedBall x₀ (r / 2), HasFDerivAt (fun w ↦ Real.tan (ψ w))
      ((1 / Real.cos (ψ z) ^ 2) • fderiv ℝ ψ z) z := fun z hz ↦
    ((Real.hasDerivAt_tan (hcos_pos z (hsub hz)).ne').hasFDerivAt.comp z
      ((hψ.contDiffAt (isOpen_ball.mem_nhds (hsub hz))).differentiableAt one_ne_zero).hasFDerivAt)
      |>.congr_fderiv (by ext v; simp [smul_eq_mul, mul_comm])
  have htan_lip : ‖Real.tan (ψ x) - Real.tan (ψ y)‖ ≤ ((1 + M₂ ^ 2) * (Mψ₁ / r)) * ‖x - y‖ := by
    refine (convex_closedBall x₀ (r / 2)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hfd_tan z hz).differentiableAt) (fun z hz ↦ ?_) hy hx
    rw [(hfd_tan z hz).fderiv, norm_smul, Real.norm_of_nonneg (by positivity),
      norm_fderiv_eq_norm_gradient]
    have hsec : 1 / Real.cos (ψ z) ^ 2 = 1 + (coordHessianMatrix u z 0 0) ^ 2 := by
      have hc : Real.cos (ψ z) ≠ 0 := (hcos_pos z (hsub hz)).ne'
      rw [htan_eq z (hsub hz), Real.tan_eq_sin_div_cos, div_pow]
      field_simp [hc]; linarith [Real.sin_sq_add_cos_sq (ψ z)]
    have hhess_le : |coordHessianMatrix u z 0 0| ≤ M₂ :=
      (Real.norm_eq_abs _ ▸ Matrix.norm_apply_le_norm (coordHessianMatrix u z) :
        |coordHessianMatrix u z 0 0| ≤ ‖coordHessianMatrix u z‖).trans (hM₂_u z (hsub hz))
    have hsec_le : 1 / Real.cos (ψ z) ^ 2 ≤ 1 + M₂ ^ 2 := by
      rw [hsec]
      nlinarith [sq_abs (coordHessianMatrix u z 0 0), abs_nonneg (coordHessianMatrix u z 0 0)]
    exact mul_le_mul hsec_le
      ((le_div_iff₀ hr).mpr (by linarith [hMψ₁_ψ z (hsub hz)])) (norm_nonneg _) (by positivity)
  have hnorm_eq : ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
      ‖Real.tan (ψ x) - Real.tan (ψ y)‖ := by
    rw [← TauCeti.norm_fderiv_fderiv_sub]
    have hbilin : ∀ v w : EuclideanSpace ℝ (Fin 1),
        (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) v w =
          (v 0 * w 0) * (Real.tan (ψ x) - Real.tan (ψ y)) := fun v w ↦ by
      let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
      have hv : v = v 0 • e0 := by ext i; rw [Subsingleton.elim i 0]; simp [e0]
      have hw : w = w 0 • e0 := by ext i; rw [Subsingleton.elim i 0]; simp [e0]
      conv_lhs => rw [hv, hw]
      simp only [sub_apply, map_smul, smul_apply, smul_eq_mul]
      rw [← bilinToMatrix_apply, bilinToMatrix_fderiv_fderiv_eq_hessianMatrix
          (hu.contDiffAt (isOpen_ball.mem_nhds (hsub hx))),
        ← bilinToMatrix_apply, bilinToMatrix_fderiv_fderiv_eq_hessianMatrix
          (hu.contDiffAt (isOpen_ball.mem_nhds (hsub hy))),
        htan_eq x (hsub hx), htan_eq y (hsub hy)]; ring
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have h1 : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z 0‖ = ‖z‖ := fun z ↦ by
      rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rw [hbilin v w, norm_mul, norm_mul, h1 v, h1 w]; linarith
  have hxy_le : ‖x - y‖ / r ≤ 1 := by
    rw [div_le_one hr]
    linarith [show ‖x - y‖ ≤ ‖x - x₀‖ + ‖y - x₀‖ by
        simpa [dist_eq_norm, norm_sub_rev] using dist_triangle x x₀ y,
      show ‖x - x₀‖ ≤ r / 2 by simpa [mem_closedBall, dist_eq_norm] using hx,
      show ‖y - x₀‖ ≤ r / 2 by simpa [mem_closedBall, dist_eq_norm] using hy]
  have hratio_le : ‖x - y‖ / r ≤ (‖x - y‖ / r) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hsq_le : (‖x - y‖ / r) ^ 2 ≤ ‖x - y‖ / r := by
      rw [sq]
      exact mul_le_of_le_one_left (by positivity) hxy_le
    calc ‖x - y‖ / r = Real.sqrt ((‖x - y‖ / r) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (‖x - y‖ / r) := Real.sqrt_le_sqrt hsq_le
  calc ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖
      ≤ ((1 + M₂ ^ 2) * (Mψ₁ / r)) * ‖x - y‖ := hnorm_eq.trans htan_lip
    _ = (1 + M₂ ^ 2) * Mψ₁ * (‖x - y‖ / r) := by ring
    _ ≤ (1 + M₂ ^ 2) * (Mψ₁ + 1) * (‖x - y‖ / r) ^ (1 / 2 : ℝ) :=
        mul_le_mul (by nlinarith [sq_nonneg M₂]) hratio_le (by positivity) (by positivity)

private lemma c2Holder_closedBall_half_of_local_evansKrylov (d : ℕ) {P : ℝ → Prop}
    {M₂ Mψ₁ Mψ₂ γ C₀ : ℝ} (hM₂ : 0 ≤ M₂) (hMψ₁ : 0 ≤ Mψ₁) (hMψ₂ : 0 ≤ Mψ₂)
    (hγ0 : 0 < γ) (hC₀ : 0 < C₀)
    (hEK : ∀ ⦃x₀ : EuclideanSpace ℝ (Fin (d + 1))⦄ ⦃r Mψ₁' Mψ₂' : ℝ⦄
      ⦃u ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ⦄,
      0 < r → 0 ≤ Mψ₁' → 0 ≤ Mψ₂' →
      ContDiffOn ℝ 4 u (ball x₀ r) →
      ContinuousOn (fderiv ℝ (fderiv ℝ u)) (closedBall x₀ r) →
      (∀ x ∈ closedBall x₀ r, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ((d + 1 : ℝ) ^ 2) * M₂) →
      ContDiffOn ℝ 2 ψ (ball x₀ r) →
      (∀ x ∈ ball x₀ r, P (ψ x)) →
      (∀ x ∈ ball x₀ r, ‖fderiv ℝ ψ x‖ ≤ Mψ₁') →
      (∀ x ∈ ball x₀ r, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ Mψ₂') →
      (∀ x ∈ ball x₀ r, lagrangianPhase (coordHessianMatrix u x) = ψ x) →
      ∀ x ∈ closedBall x₀ (r / 2), ∀ y ∈ closedBall x₀ (r / 2),
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          C₀ * (((d + 1 : ℝ) ^ 2) * M₂ + r * Mψ₁' + (r * Mψ₁') ^ 2 + r ^ 2 * Mψ₂') *
            (‖x - y‖ / r) ^ γ) :
    ∃ C_EK : ℝ, 0 < C_EK ∧
      ∀ ⦃x₀ : EuclideanSpace ℝ (Fin (d + 1))⦄ ⦃r : ℝ⦄
        ⦃u ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ⦄,
        0 < r → ContDiffOn ℝ 4 u (ball x₀ r) →
        (∀ x ∈ ball x₀ r, ‖coordHessianMatrix u x‖ ≤ M₂) → ContDiffOn ℝ 2 ψ (ball x₀ r) →
        (∀ x ∈ ball x₀ r, P (ψ x)) →
        (∀ x ∈ ball x₀ r, r * ‖∇ ψ x‖ ≤ Mψ₁) →
        (∀ x ∈ ball x₀ r, r ^ 2 * ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ Mψ₂) →
        (∀ x ∈ ball x₀ r, lagrangianPhase (coordHessianMatrix u x) = ψ x) →
        ∀ x ∈ closedBall x₀ (r / 2), ∀ y ∈ closedBall x₀ (r / 2),
          ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤ C_EK * (‖x - y‖ / r) ^ γ := by
  set M₂' : ℝ := ((d + 1 : ℝ) ^ 2) * M₂
  set C₁ : ℝ := C₀ * (M₂' + Mψ₁ + Mψ₁ ^ 2 + Mψ₂) * (4 : ℝ) ^ γ
  set C_EK : ℝ := max C₁ (2 * M₂' * (8 : ℝ) ^ γ) + 1
  refine ⟨C_EK, by positivity, ?_⟩
  intro x₀ r u ψ hr hu hM₂_u hψ hψ_P hMψ₁_ψ hMψ₂_ψ hpde x hx y hy
  have hD2_bd : ∀ z ∈ ball x₀ r, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ M₂' := fun z hz ↦
    (norm_fderiv_fderiv_le_card_sq_mul_hessianMatrix (n := d)
      ((hu.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hz))).trans
      (mul_le_mul_of_nonneg_left (hM₂_u z hz) (by positivity))
  rw [← TauCeti.norm_fderiv_fderiv_sub]
  by_cases hxy : ‖x - y‖ ≤ r / 8
  · have hcl_sub : closedBall x (r / 4) ⊆ ball x₀ r := fun z hz ↦ by
      rw [mem_ball]; linarith [dist_triangle z x x₀, mem_closedBall.mp hx, mem_closedBall.mp hz]
    have hball_sub : ball x (r / 4) ⊆ ball x₀ r := ball_subset_closedBall.trans hcl_sub
    have hD2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ u)) (closedBall x (r / 4)) :=
      ((hu.fderiv_of_isOpen isOpen_ball (m := 2) (by norm_num)).continuousOn_fderiv_of_isOpen
        isOpen_ball (by norm_num)).mono hcl_sub
    have hloc := hEK (x₀ := x) (r := r / 4) (Mψ₁' := Mψ₁ / r) (Mψ₂' := Mψ₂ / r ^ 2)
      (by positivity) (by positivity) (by positivity)
      (hu.mono hball_sub) hD2_cont (fun z hz ↦ hD2_bd z (hcl_sub hz)) (hψ.mono hball_sub)
      (fun z hz ↦ hψ_P z (hball_sub hz))
      (fun z hz ↦ by
        rw [norm_fderiv_eq_norm_gradient]
        exact (le_div_iff₀ hr).mpr (by linarith [hMψ₁_ψ z (hball_sub hz)]))
      (fun z hz ↦ by
        rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
          LinearIsometryEquiv.norm_map]
        exact (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by linarith [hMψ₂_ψ z (hball_sub hz)]))
      (fun z hz ↦ hpde z (hball_sub hz)) x (mem_closedBall_self (by positivity))
      y (by rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; linarith)
    have hfac : M₂' + r / 4 * (Mψ₁ / r) + (r / 4 * (Mψ₁ / r)) ^ 2 + (r / 4) ^ 2 * (Mψ₂ / r ^ 2) ≤
        M₂' + Mψ₁ + Mψ₁ ^ 2 + Mψ₂ := by
      rw [show r / 4 * (Mψ₁ / r) = Mψ₁ / 4 by field_simp [hr.ne'],
        show (r / 4) ^ 2 * (Mψ₂ / r ^ 2) = Mψ₂ / 16 by field_simp [hr.ne']; ring]
      nlinarith [sq_nonneg Mψ₁]
    have hrpow : (‖x - y‖ / (r / 4)) ^ γ = (4 : ℝ) ^ γ * (‖x - y‖ / r) ^ γ := by
      rw [show ‖x - y‖ / (r / 4) = 4 * (‖x - y‖ / r) by field_simp [hr.ne'],
        Real.mul_rpow (by norm_num) (by positivity)]
    calc ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖
        ≤ C₀ * (M₂' + Mψ₁ + Mψ₁ ^ 2 + Mψ₂) * ((4 : ℝ) ^ γ * (‖x - y‖ / r) ^ γ) := by
          refine hloc.trans ?_
          rw [hrpow]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hC₀.le) (by positivity)
      _ = C₁ * (‖x - y‖ / r) ^ γ := by dsimp only [C₁]; ring
      _ ≤ C_EK * (‖x - y‖ / r) ^ γ :=
          mul_le_mul_of_nonneg_right
            (by dsimp only [C_EK]; linarith [le_max_left C₁ (2 * M₂' * (8 : ℝ) ^ γ)])
            (by positivity)
  · push Not at hxy
    have hsub : closedBall x₀ (r / 2) ⊆ ball x₀ r := closedBall_subset_ball (half_lt_self hr)
    have hnorm_sub : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ 2 * M₂' :=
      (norm_sub_le (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ u) y)).trans
        (by linarith [hD2_bd x (hsub hx), hD2_bd y (hsub hy)])
    have hpow_ge : (1 : ℝ) ≤ (8 : ℝ) ^ γ * (‖x - y‖ / r) ^ γ := by
      have h1 : (1 / 8 : ℝ) ^ γ ≤ (‖x - y‖ / r) ^ γ :=
        Real.rpow_le_rpow (by norm_num) ((le_div_iff₀ hr).mpr (by linarith)) hγ0.le
      have hmul : (8 : ℝ) ^ γ * (1 / 8 : ℝ) ^ γ = 1 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8) γ]
    calc ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖
        ≤ 2 * M₂' * ((8 : ℝ) ^ γ * (‖x - y‖ / r) ^ γ) := by
          refine (show ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ 2 * M₂' * 1 by
            linarith).trans ?_
          exact mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      _ = (2 * M₂' * (8 : ℝ) ^ γ) * (‖x - y‖ / r) ^ γ := by ring
      _ ≤ C_EK * (‖x - y‖ / r) ^ γ :=
          mul_le_mul_of_nonneg_right
            (by dsimp only [C_EK]; linarith [le_max_right C₁ (2 * M₂' * (8 : ℝ) ^ γ)])
            (by positivity)

/-- Critical-phase (`δ = 0`) interior $C^{2,\gamma}$ regularity in all dimensions
`n = m + 3 ≥ 3`: for every uniform Hessian bound `M₂` and scale-invariant `C²` phase bounds
`(Mψ₁, Mψ₂)`, there exist universal constants `γ ∈ (0, 1)` and `C_EK > 0` yielding the
scale-invariant $C^{2,\gamma}$ bound on `closedBall x₀ (r / 2)`. -/
theorem critical_c2Holder_of_three_le (m : ℕ) {M₂ Mψ₁ Mψ₂ : ℝ}
    (hM₂ : 0 ≤ M₂) (hMψ₁ : 0 ≤ Mψ₁) (hMψ₂ : 0 ≤ Mψ₂) :
    ∃ (γ C_EK : ℝ), 0 < γ ∧ γ < 1 ∧ 0 < C_EK ∧
      ∀ ⦃x₀ : EuclideanSpace ℝ (Fin (m + 3))⦄ ⦃r : ℝ⦄
        ⦃u ψ : EuclideanSpace ℝ (Fin (m + 3)) → ℝ⦄,
        0 < r → ContDiffOn ℝ 4 u (ball x₀ r) →
        (∀ x ∈ ball x₀ r, ‖coordHessianMatrix u x‖ ≤ M₂) → ContDiffOn ℝ 2 ψ (ball x₀ r) →
        (∀ x ∈ ball x₀ r, (((m + 3 : ℕ) : ℝ) - 2) * (Real.pi / 2) ≤ ψ x) →
        (∀ x ∈ ball x₀ r, r * ‖∇ ψ x‖ ≤ Mψ₁) →
        (∀ x ∈ ball x₀ r, r ^ 2 * ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ Mψ₂) →
        (∀ x ∈ ball x₀ r, lagrangianPhase (coordHessianMatrix u x) = ψ x) →
        ∀ x ∈ closedBall x₀ (r / 2), ∀ y ∈ closedBall x₀ (r / 2),
          ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤ C_EK * (‖x - y‖ / r) ^ γ := by
  obtain ⟨γ, C₀, hγ0, hγ1, hC₀, hEK⟩ :=
    exists_critical_lagrangianPhase_evansKrylov_holder_of_three_le m
      (M₂ := (((m + 2 : ℕ) + 1 : ℝ) ^ 2) * M₂) (by positivity)
  obtain ⟨C_EK, hC_EK, hbd⟩ := c2Holder_closedBall_half_of_local_evansKrylov (m + 2)
    (P := fun t ↦ (((m + 3 : ℕ) : ℝ) - 2) * (Real.pi / 2) ≤ t)
    hM₂ hMψ₁ hMψ₂ hγ0 hC₀
    (fun _ _ _ _ _ _ hr' h1' h2' hu' hcont' hD2' hψ' hP' hd1' hd2' hpde' ↦
      hEK hr' h1' h2' hu' hcont' hD2' hψ'
        (fun z hz ↦ by have h := hP' z hz; push_cast at h; linarith) hd1' hd2' hpde')
  exact ⟨γ, C_EK, hγ0, hγ1, hC_EK, hbd⟩

/-- Supercritical interior $C^{2,\gamma}$ regularity in all dimensions `n = m + 2 ≥ 2`: for every
uniform Hessian bound `M₂`, scale-invariant `C²` phase bounds `(Mψ₁, Mψ₂)`, and strict
supercritical margin `0 < δ ≤ π / 2`, there exist universal constants `γ ∈ (0, 1)` and `C_EK > 0`
yielding the scale-invariant $C^{2,\gamma}$ bound on `closedBall x₀ (r / 2)`. -/
theorem critical_c2Holder_of_supercritical (m : ℕ) {M₂ Mψ₁ Mψ₂ δ : ℝ}
    (hM₂ : 0 ≤ M₂) (hMψ₁ : 0 ≤ Mψ₁) (hMψ₂ : 0 ≤ Mψ₂)
    (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.pi / 2) :
    ∃ (γ C_EK : ℝ), 0 < γ ∧ γ < 1 ∧ 0 < C_EK ∧
      ∀ ⦃x₀ : EuclideanSpace ℝ (Fin (m + 2))⦄ ⦃r : ℝ⦄
        ⦃u ψ : EuclideanSpace ℝ (Fin (m + 2)) → ℝ⦄,
        0 < r → ContDiffOn ℝ 4 u (ball x₀ r) →
        (∀ x ∈ ball x₀ r, ‖coordHessianMatrix u x‖ ≤ M₂) → ContDiffOn ℝ 2 ψ (ball x₀ r) →
        (∀ x ∈ ball x₀ r, (((m + 2 : ℕ) : ℝ) - 2) * (Real.pi / 2) + δ ≤ ψ x) →
        (∀ x ∈ ball x₀ r, r * ‖∇ ψ x‖ ≤ Mψ₁) →
        (∀ x ∈ ball x₀ r, r ^ 2 * ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ Mψ₂) →
        (∀ x ∈ ball x₀ r, lagrangianPhase (coordHessianMatrix u x) = ψ x) →
        ∀ x ∈ closedBall x₀ (r / 2), ∀ y ∈ closedBall x₀ (r / 2),
          ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤ C_EK * (‖x - y‖ / r) ^ γ := by
  obtain ⟨γ, C₀, hγ0, hγ1, hC₀, hEK⟩ :=
    exists_supercritical_lagrangianPhase_evansKrylov_holder m
      (M₂ := (((m + 1 : ℕ) + 1 : ℝ) ^ 2) * M₂) (δ := δ / 2)
      (by positivity) (half_pos hδ0) (by linarith)
  obtain ⟨C_EK, hC_EK, hbd⟩ := c2Holder_closedBall_half_of_local_evansKrylov (m + 1)
    (P := fun t ↦ (((m + 2 : ℕ) : ℝ) - 2) * (Real.pi / 2) + δ ≤ t)
    hM₂ hMψ₁ hMψ₂ hγ0 hC₀
    (fun _ _ _ _ _ _ hr' h1' h2' hu' hcont' hD2' hψ' hP' hd1' hd2' hpde' ↦
      hEK hr' h1' h2' hu' hcont' hD2' hψ'
        (fun z hz ↦ by have h := hP' z hz; push_cast at h; linarith) hd1' hd2' hpde')
  exact ⟨γ, C_EK, hγ0, hγ1, hC_EK, hbd⟩

private lemma lagrangianPhase_eq_zero_of_trace_zero_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsHermitian) (htr : M.trace = 0) : lagrangianPhase M = 0 := by
  rw [hM.trace_eq_sum_eigenvalues, Fin.sum_univ_two] at htr
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  rw [lagrangianPhase_eq_sum_eigenvalues hM, Fin.sum_univ_two,
    show hM.eigenvalues 1 = -hM.eigenvalues 0 by linarith, Real.arctan_neg, add_neg_cancel]

/-- Sharpness witness for interior $C^{2,\gamma}$ regularity: the uniform Hessian bound
`‖coordHessianMatrix u x‖ ≤ M₂` cannot be dropped, even for smooth planar minimal-Lagrangian
(`ψ ≡ 0`) solutions on `ball 0 1`, as witnessed by the harmonic cubic family
`u_A(x) = A (x₀³ - 3 x₀ x₁²)`. -/
theorem not_critical_c2Holder_without_hessianBound :
    ¬ ∃ (γ C_EK : ℝ), 0 < γ ∧ γ < 1 ∧ 0 < C_EK ∧
      ∀ (u : EuclideanSpace ℝ (Fin 2) → ℝ),
        ContDiffOn ℝ 4 u (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          lagrangianPhase (coordHessianMatrix u x) = 0) →
        ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
          ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
            ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
              C_EK * (‖x - y‖ / 1) ^ γ := by
  rintro ⟨γ, C_EK, hγ0, _, hC_EK, hbd⟩
  set A : ℝ := C_EK + 1
  have _hA_pos : 0 < A := by linarith
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp0 : ∀ v : EuclideanSpace ℝ (Fin 2), p0 v = v 0 := fun _ ↦ rfl
  have hp1 : ∀ v : EuclideanSpace ℝ (Fin 2), p1 v = v 1 := fun _ ↦ rfl
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ A * ((x 0) ^ 3 - 3 * x 0 * (x 1) ^ 2)
  have hu_cd : ContDiff ℝ ⊤ u :=
    contDiff_const.mul ((p0.contDiff.pow 3).sub ((contDiff_const.mul p0.contDiff).mul
      (p1.contDiff.pow 2)))
  have hu_fderiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ u x = A • ((3 * (x 0) ^ 2 - 3 * (x 1) ^ 2) • p0 + (-6 * x 0 * x 1) • p1) :=
    fun x ↦ by
      have hfd : HasFDerivAt u _ x :=
        (((p0.hasFDerivAt (x := x)).pow 3).sub
          (((p0.hasFDerivAt (x := x)).const_mul 3).mul
            ((p1.hasFDerivAt (x := x)).pow 2))).const_mul A
      rw [hfd.fderiv]; ext v
      simp only [smul_apply, sub_apply, add_apply, hp0, hp1, Nat.reduceSub, nsmul_eq_mul,
        Nat.cast_ofNat, smul_eq_mul]
      ring
  have hpd0 : ∀ x, partialDeriv 0 u x = A * (3 * (x 0) ^ 2 - 3 * (x 1) ^ 2) := fun x ↦ by
    rw [partialDeriv_apply, hu_fderiv x]
    simp only [smul_apply, add_apply, hp0, hp1, smul_eq_mul]; simp
  have hpd1 : ∀ x, partialDeriv 1 u x = A * (-6 * x 0 * x 1) := fun x ↦ by
    rw [partialDeriv_apply, hu_fderiv x]
    simp only [smul_apply, add_apply, hp0, hp1, smul_eq_mul]; simp
  have h00 : ∀ x, coordHessianMatrix u x 0 0 = 6 * A * x 0 := fun x ↦ by
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        A * (3 * (y 0) ^ 2 - 3 * (y 1) ^ 2)) _ x :=
      ((((p0.hasFDerivAt (x := x)).pow 2).const_mul 3).sub
        (((p1.hasFDerivAt (x := x)).pow 2).const_mul 3)).const_mul A
    rw [coordHessianMatrix_apply, partialDeriv_congr_nhds 0 (Eventually.of_forall hpd0),
      partialDeriv_apply, hfd.fderiv]
    simp only [smul_apply, sub_apply, hp0, hp1, Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat,
      smul_eq_mul]
    rw [show (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 by simp,
      show (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 by simp]
    ring
  have h11 : ∀ x, coordHessianMatrix u x 1 1 = -6 * A * x 0 := fun x ↦ by
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ A * (-6 * y 0 * y 1)) _ x :=
      ((p0.hasFDerivAt.const_mul (-6)).mul p1.hasFDerivAt).const_mul A
    rw [coordHessianMatrix_apply, partialDeriv_congr_nhds 1 (Eventually.of_forall hpd1),
      partialDeriv_apply, hfd.fderiv]
    simp only [smul_apply, add_apply, hp0, hp1, smul_eq_mul]
    rw [show (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 by simp,
      show (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 by simp]; ring
  have hpde : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      lagrangianPhase (coordHessianMatrix u x) = 0 := fun x _ ↦
    lagrangianPhase_eq_zero_of_trace_zero_fin_two
      (hessianMatrix_isHermitian (hu_cd.contDiffAt.of_le le_top))
      (by simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, h00 x, h11 x]; ring)
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let x₁ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e0
  have hstep := hbd u (hu_cd.contDiffOn.of_le le_top) hpde x₁
    (by rw [mem_closedBall, dist_zero_right]; simp [x₁, e0, norm_smul, PiLp.norm_single]) 0
    (mem_closedBall_self (by norm_num))
  have hlow : 3 * A ≤ ‖iteratedFDeriv ℝ 2 u x₁ - iteratedFDeriv ℝ 2 u 0‖ := by
    rw [← TauCeti.norm_fderiv_fderiv_sub]
    have heval : (fderiv ℝ (fderiv ℝ u) x₁ - fderiv ℝ (fderiv ℝ u) 0) e0 e0 = 3 * A := by
      simp only [sub_apply]
      rw [← bilinToMatrix_apply, bilinToMatrix_fderiv_fderiv_eq_hessianMatrix
          (hu_cd.contDiffAt.of_le le_top),
        ← bilinToMatrix_apply, bilinToMatrix_fderiv_fderiv_eq_hessianMatrix
          (hu_cd.contDiffAt.of_le le_top), h00 x₁, h00 0]
      simp [x₁, e0]; ring
    have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
    calc 3 * A = ‖(fderiv ℝ (fderiv ℝ u) x₁ - fderiv ℝ (fderiv ℝ u) 0) e0 e0‖ := by
          rw [heval, Real.norm_of_nonneg (by positivity)]
      _ ≤ (‖fderiv ℝ (fderiv ℝ u) x₁ - fderiv ℝ (fderiv ℝ u) 0‖ * ‖e0‖) * ‖e0‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ = ‖fderiv ℝ (fderiv ℝ u) x₁ - fderiv ℝ (fderiv ℝ u) 0‖ := by rw [he0]; ring
  have hrpow_le : (‖x₁ - 0‖ / 1) ^ γ ≤ 1 := by
    rw [show ‖x₁ - 0‖ / 1 = 1 / 2 by simp [x₁, e0, norm_smul, PiLp.norm_single]]
    exact Real.rpow_le_one (by norm_num) (by norm_num) hγ0.le
  nlinarith

end CriticalInteriorC2Holder

/-! ### 4. Explicit Ball Solvers and Punctured-Disk Convexity Obstruction -/

section DirichletSolversAndObstructions

private lemma hessianMatrix_congr_nhds {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (huv : u =ᶠ[𝓝 x] v) :
    coordHessianMatrix u x = coordHessianMatrix v x := by
  ext i j
  rcases _root_.eventually_nhds_iff.mp huv with ⟨U, hU_eq, hU_open, hxU⟩
  have hpd : partialDeriv j u =ᶠ[𝓝 x] partialDeriv j v := by
    filter_upwards [hU_open.mem_nhds hxU] with y hy
    exact partialDeriv_congr_nhds j (Filter.eventually_of_mem (hU_open.mem_nhds hy) hU_eq)
  rw [coordHessianMatrix_apply, coordHessianMatrix_apply, partialDeriv_congr_nhds i hpd]

private lemma contDiffOn_primitive_Ioo {a b : ℝ} {k : ℕ} {f v : ℝ → ℝ}
    (hf_cd : ContDiffOn ℝ k f (Ioo a b)) (hv_deriv : ∀ t ∈ Ioo a b, HasDerivAt v (f t) t) :
    ContDiffOn ℝ (k + 1 : ℕ) v (Ioo a b) := by
  refine isOpen_Ioo.contDiffOn_iff.mpr fun t ht ↦ ?_
  push_cast; rw [contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun s ↦ f s • ContinuousLinearMap.id ℝ ℝ,
    ⟨Ioo a b, isOpen_Ioo.mem_nhds ht, fun s hs ↦
      (hv_deriv s hs).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun x ↦ by simp [smul_eq_mul, mul_comm])⟩,
    (hf_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)).smul contDiffAt_const⟩

private lemma hessianMatrix_dim_one_eq_deriv_deriv {u₁ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hu₁ : ContDiffAt ℝ 2 u₁ (x 0)) :
    coordHessianMatrix (fun y : EuclideanSpace ℝ (Fin 1) ↦ u₁ (y 0)) x =
      Matrix.diagonal (fun _ ↦ deriv (deriv u₁) (x 0)) := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hpd : ∀ y : EuclideanSpace ℝ (Fin 1), ContDiffAt ℝ 2 u₁ (y 0) →
      partialDeriv 0 (fun z : EuclideanSpace ℝ (Fin 1) ↦ u₁ (z 0)) y = deriv u₁ (y 0) :=
    fun y hy ↦ by
      have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ u₁ (z 0))
          ((deriv u₁ (y 0)) • p) y := by
        refine ((hy.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt.comp y
          (p.hasFDerivAt (x := y))).congr_fderiv ?_
        ext v; simp [p, smul_eq_mul, mul_comm]
      rw [partialDeriv_apply, hfd.fderiv, smul_apply, smul_eq_mul]; simp [p]
  have hev_pd : partialDeriv 0 (fun z : EuclideanSpace ℝ (Fin 1) ↦ u₁ (z 0)) =ᶠ[𝓝 x]
      fun y ↦ deriv u₁ (y 0) := by
    filter_upwards [(p.continuous.continuousAt (x := x)).eventually (hu₁.eventually (by simp))]
      with y hy; exact hpd y hy
  have hd_deriv : DifferentiableAt ℝ (deriv u₁) (x 0) :=
    ((hu₁.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hfd2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ deriv u₁ (y 0))
      ((deriv (deriv u₁) (x 0)) • p) x := by
    refine (hd_deriv.hasDerivAt.hasFDerivAt.comp x (p.hasFDerivAt (x := x))).congr_fderiv ?_
    ext v; simp [p, smul_eq_mul, mul_comm]
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, coordHessianMatrix_apply,
    partialDeriv_congr_nhds 0 hev_pd, partialDeriv_apply, hfd2.fderiv, smul_apply, smul_eq_mul]
  simp [p]

/-- Constructive one-dimensional Dirichlet solver: on `ball (0 : EuclideanSpace ℝ (Fin 1)) R`
(`0 < R`), for any `φ` and any `ψ ∈ C²(closedBall 0 R)` taking values in `(-π / 2, π / 2)`,
there exists a unique `C⁴(ball 0 R) ∩ C⁰(closedBall 0 R)` Dirichlet solution `u` vanishing
outside `closedBall 0 R`, constructed by double interval integration of `tan ∘ ψ` plus an affine
boundary correction. -/
theorem existsUnique_dirichletSolution_dim_one_ball {R : ℝ} (hR : 0 < R)
    {φ ψ : EuclideanSpace ℝ (Fin 1) → ℝ} (hψ_c2 : ContDiffOn ℝ 2 ψ (closedBall 0 R))
    (hψ_range : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) R,
      -(Real.pi / 2) < ψ x ∧ ψ x < Real.pi / 2) :
    ∃ u : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsLagrangianPhaseDirichletSolution (ball 0 R) ψ φ u ∧ ContDiffOn ℝ 4 u (ball 0 R) ∧
        (∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 1)) R, u x = 0) ∧
        (∀ v : EuclideanSpace ℝ (Fin 1) → ℝ,
          IsLagrangianPhaseDirichletSolution (ball 0 R) ψ φ v →
          ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) R, v x = u x) ∧
        (∀ v : EuclideanSpace ℝ (Fin 1) → ℝ,
          (∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 1)) R, v x = 0) →
          IsLagrangianPhaseDirichletSolution (ball 0 R) ψ φ v → v = u) := by
  classical
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hp_norm : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ = |x 0| := fun x ↦ by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  have hpe : ∀ x : EuclideanSpace ℝ (Fin 1), e (x 0) = x := fun x ↦ by
    ext i; rw [Subsingleton.elim i 0]; simp [e]
  have he_maps : MapsTo e (Icc (-R) R) (closedBall 0 R) := fun t ht ↦ by
    rw [mem_closedBall, dist_zero_right,
      show ‖e t‖ = |t| by simp [e, norm_smul, PiLp.norm_single]]
    exact abs_le.mpr ht
  have hp_maps_cl : MapsTo p (closedBall 0 R) (Icc (-R) R) := fun x hx ↦ by
    rw [mem_closedBall, dist_zero_right, hp_norm] at hx; exact abs_le.mp hx
  have hp_maps_ball : MapsTo p (ball 0 R) (Ioo (-R) R) := fun x hx ↦ by
    rw [mem_ball, dist_zero_right, hp_norm] at hx; exact abs_lt.mp hx
  let ψ₁ : ℝ → ℝ := fun t ↦ ψ (e t)
  have hψ₁_c2 : ContDiffOn ℝ 2 ψ₁ (Icc (-R) R) := hψ_c2.comp e.contDiff.contDiffOn he_maps
  let g : ℝ → ℝ := fun t ↦ Real.tan (ψ₁ t)
  have hg_c2 : ContDiffOn ℝ 2 g (Icc (-R) R) := by
    rw [show g = fun t ↦ Real.sin (ψ₁ t) / Real.cos (ψ₁ t) from
      funext fun t ↦ Real.tan_eq_sin_div_cos (ψ₁ t)]
    exact (Real.contDiff_sin.contDiffOn.comp hψ₁_c2 (mapsTo_univ _ _)).div
      (Real.contDiff_cos.contDiffOn.comp hψ₁_c2 (mapsTo_univ _ _))
      fun t ht ↦ (Real.cos_pos_of_mem_Ioo (hψ_range (e t) (he_maps ht))).ne'
  have hprim : ∀ f : ℝ → ℝ, ContinuousOn f (Icc (-R) R) →
      ContinuousOn (fun s ↦ ∫ τ in (-R)..s, f τ) (Icc (-R) R) ∧
      (∀ s ∈ Ioo (-R) R, HasDerivAt (fun t ↦ ∫ τ in (-R)..t, f τ) (f s) s) := fun f hf ↦ by
    refine ⟨?_, fun s hs ↦ intervalIntegral.integral_hasDerivAt_right
      ((hf.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
      ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hf.continuousAt (Icc_mem_nhds hs.1 hs.2))⟩
    rw [← uIcc_of_le (by linarith : -R ≤ R)]
    exact intervalIntegral.continuousOn_primitive_interval
      (by rw [uIcc_of_le (by linarith : -R ≤ R)]; exact hf.integrableOn_Icc)
  let v : ℝ → ℝ := fun s ↦ ∫ τ in (-R)..s, g τ
  obtain ⟨hv_cont, hv_deriv⟩ := hprim g hg_c2.continuousOn
  let U₀ : ℝ → ℝ := fun t ↦ ∫ s in (-R)..t, v s
  obtain ⟨hU₀_cont, hU₀_deriv⟩ := hprim v hv_cont
  let aff : ℝ → ℝ := fun t ↦
    ((φ (e (-R)) - U₀ (-R)) * (R - t) + (φ (e R) - U₀ R) * (t + R)) / (2 * R)
  have haff_cd : ContDiff ℝ ⊤ aff :=
    ((contDiff_const.mul (contDiff_const.sub contDiff_id)).add
      (contDiff_const.mul (contDiff_id.add contDiff_const))).div_const (2 * R)
  let u₁ : ℝ → ℝ := fun t ↦ U₀ t + aff t
  have hu₁_c4 : ContDiffOn ℝ 4 u₁ (Ioo (-R) R) :=
    (contDiffOn_primitive_Ioo
      (contDiffOn_primitive_Ioo (hg_c2.mono Ioo_subset_Icc_self) hv_deriv) hU₀_deriv).add
      (haff_cd.of_le le_top).contDiffOn
  have hu₁_d2 : ∀ t ∈ Ioo (-R) R, deriv (deriv u₁) t = g t := fun t ht ↦ by
    have haff_d1 : ∀ s : ℝ, HasDerivAt aff
        (((φ (e R) - U₀ R) - (φ (e (-R)) - U₀ (-R))) / (2 * R)) s := fun s ↦
      ((((hasDerivAt_const s R).sub (hasDerivAt_id s)).const_mul (φ (e (-R)) - U₀ (-R))).add
        (((hasDerivAt_id s).add_const R).const_mul (φ (e R) - U₀ R))).div_const (2 * R)
        |>.congr_deriv (by ring)
    have hdu₁ : deriv u₁ =ᶠ[𝓝 t] fun s ↦
        v s + ((φ (e R) - U₀ R) - (φ (e (-R)) - U₀ (-R))) / (2 * R) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact ((hU₀_deriv s hs).add (haff_d1 s)).deriv
    rw [hdu₁.deriv_eq]; exact ((hv_deriv t ht).add_const _).deriv
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x ∈ closedBall 0 R then u₁ (x 0) else 0
  have hu_c4 : ContDiffOn ℝ 4 u (ball 0 R) :=
    (hu₁_c4.comp (p.contDiff.of_le le_top).contDiffOn hp_maps_ball).congr
      fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd (ball_subset_closedBall hx) h
  have hu_cont : ContinuousOn u (closure (ball 0 R)) := by
    rw [closure_ball 0 hR.ne']
    exact ((hU₀_cont.add haff_cd.continuous.continuousOn).comp p.continuous.continuousOn
      hp_maps_cl).congr fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have hu_pde : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) R,
      lagrangianPhase (coordHessianMatrix u x) = ψ x := fun x hx ↦ by
    have hx_Ioo : x 0 ∈ Ioo (-R) R := hp_maps_ball hx
    have hnhds : u =ᶠ[𝓝 x] fun y ↦ u₁ (y 0) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (ball_subset_closedBall hy) h
    rw [hessianMatrix_congr_nhds hnhds,
      hessianMatrix_dim_one_eq_deriv_deriv
        ((hu₁_c4.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hx_Ioo)),
      lagrangianPhase_diagonal, Fin.sum_univ_one, hu₁_d2 (x 0) hx_Ioo]
    dsimp only [g, ψ₁]; rw [hpe x]
    exact Real.arctan_tan (hψ_range x (ball_subset_closedBall hx)).1
      (hψ_range x (ball_subset_closedBall hx)).2
  have hu_bdry : ∀ x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 1)) R), u x = φ x := fun x hx ↦ by
    rw [frontier_ball 0 hR.ne', mem_sphere, dist_zero_right, hp_norm] at hx
    rw [show u x = u₁ (x 0) from ite_eq_left_iff.mpr fun h ↦ absurd
      (by rw [mem_closedBall, dist_zero_right, hp_norm, hx]) h]
    have h2R : 2 * R ≠ 0 := by positivity
    rcases abs_eq hR.le |>.mp hx with hpos | hneg
    · rw [hpos, ← hpe x, hpos]; dsimp only [u₁, aff]; field_simp [h2R]; ring
    · rw [hneg, ← hpe x, hneg]; dsimp only [u₁, aff]; field_simp [h2R]; ring
  have hu_sol : IsLagrangianPhaseDirichletSolution (ball 0 R) ψ φ u :=
    ⟨hu_c4.of_le (by norm_num), hu_cont, hu_pde, hu_bdry⟩
  have hu_zero : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 1)) R, u x = 0 := fun x hx ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have huniq : ∀ v : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsLagrangianPhaseDirichletSolution (ball 0 R) ψ φ v →
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) R, v x = u x := fun v hv x hx ↦ by
    rw [← closure_ball (0 : EuclideanSpace ℝ (Fin 1)) hR.ne'] at hx
    exact lagrangianPhase_dirichletSolution_unique (by norm_num) isOpen_ball isBounded_ball
      hv hu_sol x hx
  refine ⟨u, hu_sol, hu_c4, hu_zero, huniq, fun v hv_zero hv ↦ funext fun x ↦ ?_⟩
  by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) R
  · exact huniq v hv x hx
  · rw [hv_zero x hx, hu_zero x hx]

/-- Explicit constant-phase quadratic ball solver (`2 ≤ n`, `0 < R`): for every constant phase
`c ∈ [(n - 2) * (π / 2), n * (π / 2))`, `b : EuclideanSpace ℝ (Fin n)`, and `a : ℝ`, the quadratic
function `u(x) = ½ tan(c / n)(‖x‖² - R²) + ⟪b, x⟫_ℝ + a` is smooth and is the unique classical
Dirichlet solution on `ball 0 R` for constant phase `ψ ≡ c` and affine boundary data
`φ(x) = ⟪b, x⟫_ℝ + a`. -/
theorem existsUnique_dirichletSolution_ball_constantPhase_quadratic {n : ℕ} (hn : 2 ≤ n)
    {R c : ℝ} (hR : 0 < R)
    (hc : c ∈ Set.Ico (((n : ℝ) - 2) * (Real.pi / 2)) ((n : ℝ) * (Real.pi / 2)))
    (b : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := ball 0 R
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ c
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪b, x⟫_ℝ + a
    let u : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * Real.tan (c / n) * (‖x‖ ^ 2 - R ^ 2) + ⟪b, x⟫_ℝ + a
    ContDiff ℝ ∞ u ∧ IsLagrangianPhaseDirichletSolution Ω ψ φ u ∧
      ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        IsLagrangianPhaseDirichletSolution Ω ψ φ v → ∀ x ∈ closure Ω, v x = u x := by
  intro Ω ψ φ u
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc_nn : 0 ≤ c := (mul_nonneg (by linarith) (by positivity)).trans hc.1
  have harctan_tan : Real.arctan (Real.tan (c / n)) = c / n :=
    Real.arctan_tan (by linarith [div_nonneg hc_nn hn_real_pos.le, Real.pi_pos])
      ((div_lt_iff₀ hn_real_pos).mpr (by linarith [hc.2]))
  have hu_cd : ContDiff ℝ ∞ u := (contDiff_quadAffine (Real.tan (c / n)) R a b).of_le le_top
  have hu_pde : ∀ x ∈ Ω, lagrangianPhase (coordHessianMatrix u x) = ψ x := fun x _ ↦ by
    rw [hessianMatrix_quadAffine (Real.tan (c / n)) R a b x, lagrangianPhase_smul_one, harctan_tan]
    dsimp only [ψ]; field_simp [hn_real_pos.ne']
  have hu_bdry : ∀ x ∈ frontier Ω, u x = φ x := fun x hx ↦ by
    rw [frontier_ball 0 hR.ne', mem_sphere, dist_zero_right] at hx
    dsimp only [u, φ]; rw [hx, sub_self, mul_zero, zero_add]
  have hu_sol : IsLagrangianPhaseDirichletSolution Ω ψ φ u :=
    ⟨(hu_cd.of_le (by norm_num)).contDiffOn, hu_cd.continuous.continuousOn, hu_pde, hu_bdry⟩
  exact ⟨hu_cd, hu_sol, fun v hv x hx ↦
    lagrangianPhase_dirichletSolution_unique hn_pos isOpen_ball isBounded_ball hv hu_sol x hx⟩

private lemma entry_zero_zero_pos_of_lagrangianPhase_eq_pi_div_two
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian)
    (hphase : lagrangianPhase M = Real.pi / 2) : 0 < M 0 0 := by
  rw [lagrangianPhase_eq_sum_eigenvalues hM, Fin.sum_univ_two] at hphase
  refine (hM.posDef_iff_eigenvalues_pos.mpr fun i ↦ ?_).diag_pos
  fin_cases i
  · exact Real.arctan_strictMono.lt_iff_lt.mp
      (by simpa using (by linarith [Real.arctan_lt_pi_div_two (hM.eigenvalues 1)] :
        0 < Real.arctan (hM.eigenvalues 0)))
  · exact Real.arctan_strictMono.lt_iff_lt.mp
      (by simpa using (by linarith [Real.arctan_lt_pi_div_two (hM.eigenvalues 0)] :
        0 < Real.arctan (hM.eigenvalues 1)))

/-- Punctured-disk convexity obstruction in `ℝ²`: on the punctured unit disk
`ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0}`, the strictly supercritical constant-phase
Dirichlet problem with phase `ψ ≡ π / 2` and smooth boundary data `φ(x) = -‖x‖²` admits no
classical solution. -/
theorem not_exists_dirichletSolution_puncturedBall_fin_two :
    ¬ ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsLagrangianPhaseDirichletSolution ((ball (0 : EuclideanSpace ℝ (Fin 2)) 1) \ {0})
        (fun _ ↦ Real.pi / 2) (fun x ↦ -‖x‖ ^ 2) u := by
  rintro ⟨u, hu_sol⟩
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1 \ {0}
  have hΩ_open : IsOpen Ω := isOpen_ball.sdiff isClosed_singleton
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hcl : closure Ω = closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    refine Subset.antisymm (closure_minimal (sdiff_subset.trans ball_subset_closedBall)
      isClosed_closedBall) ?_
    rw [← closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
    by_cases hx0 : x = 0
    · subst hx0; rw [Metric.mem_closure_iff]; intro ε hε
      set δ : ℝ := min (ε / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      refine ⟨δ • e0, ⟨?_, fun h0 ↦ ?_⟩, ?_⟩
      · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hδ_pos.le,
          PiLp.norm_single, norm_one, mul_one]
        exact (min_le_right _ _).trans_lt (by norm_num)
      · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [e0] at hc; linarith
      · rw [dist_zero_left, norm_smul, Real.norm_of_nonneg hδ_pos.le,
          PiLp.norm_single, norm_one, mul_one]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · exact subset_closure ⟨hx, hx0⟩
  have hfr : frontier Ω = closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ Ω := by
    rw [frontier, hcl, hΩ_open.interior_eq]
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -‖x‖ ^ 2
  rw [isLagrangianPhaseDirichletSolution_iff, hcl] at hu_sol
  rcases hu_sol with ⟨hu_c2, hu_cont, hu_pde, hu_bdry⟩
  have hu0 : u 0 = 0 := by
    simpa [φ] using hu_bdry 0
      (by rw [hfr]; exact ⟨mem_closedBall_self zero_le_one, fun h ↦ h.2 rfl⟩)
  have hchord : ∀ ε : ℝ, 0 < ε → ε < 1 → u (ε • e1) ≤ -1 := fun ε hε0 hε1 ↦ by
    set L : ℝ := Real.sqrt (1 - ε ^ 2)
    have h1_sub : 0 < 1 - ε ^ 2 := by nlinarith
    have hL_pos : 0 < L := Real.sqrt_pos.mpr h1_sub
    have hL_sq : L ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt h1_sub.le
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • e0 + ε • e1
    have hγ_nsq : ∀ t : ℝ, ‖γ t‖ ^ 2 = t ^ 2 + ε ^ 2 := fun t ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [γ, e0, e1]
    have hγ_cl : MapsTo γ (Icc (-L) L) (closedBall 0 1) := fun t ht ↦ by
      rw [mem_closedBall, dist_zero_right]
      have hsq : ‖γ t‖ ^ 2 ≤ 1 ^ 2 := by rw [hγ_nsq t]; nlinarith [ht.1, ht.2]
      nlinarith [norm_nonneg (γ t)]
    have hγ_Ω : MapsTo γ (Ioo (-L) L) Ω := fun t ht ↦ ⟨by
      rw [mem_ball, dist_zero_right]
      have hsq : ‖γ t‖ ^ 2 < 1 ^ 2 := by rw [hγ_nsq t]; nlinarith [ht.1, ht.2]
      nlinarith [norm_nonneg (γ t)], fun h0 ↦ by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
      simp [γ, e0, e1] at hc; linarith⟩
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ e0 t := fun t ↦
      (((hasDerivAt_id t).smul_const e0).add_const (ε • e1)).congr_deriv (one_smul ℝ e0)
    let g : ℝ → ℝ := u ∘ γ
    have hg_d1 : ∀ t ∈ Ioo (-L) L, HasDerivAt g (partialDeriv 0 u (γ t)) t := fun t ht ↦ by
      rw [partialDeriv_apply]
      exact ((hu_c2.contDiffAt (hΩ_open.mem_nhds (hγ_Ω ht))).differentiableAt
        (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hg_d2 : ∀ t ∈ Ioo (-L) L, HasDerivAt (deriv g) (coordHessianMatrix u (γ t) 0 0) t :=
      fun t ht ↦ by
        have hpd_diff : DifferentiableAt ℝ (partialDeriv 0 u) (γ t) :=
          (ContDiffAt.partialDeriv (hu_c2.contDiffAt (hΩ_open.mem_nhds (hγ_Ω ht)))
            (m := 1) (by norm_num) 0).differentiableAt one_ne_zero
        have hev : deriv g =ᶠ[𝓝 t] fun s ↦ partialDeriv 0 u (γ s) := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact (hg_d1 s hs).deriv
        rw [coordHessianMatrix_apply, partialDeriv_apply]
        exact (hpd_diff.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).congr_of_eventuallyEq hev
    have hg_conv : ConvexOn ℝ (Icc (-L) L) g := by
      refine convexOn_of_deriv2_nonneg (convex_Icc (-L) L)
        (hu_cont.comp ((continuous_id.smul continuous_const).add continuous_const).continuousOn
          hγ_cl) ?_ ?_ ?_
      · rw [interior_Icc]; exact fun t ht ↦ (hg_d1 t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; exact fun t ht ↦ (hg_d2 t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro t ht
        change 0 ≤ deriv (deriv g) t; rw [(hg_d2 t ht).deriv]
        exact (entry_zero_zero_pos_of_lagrangianPhase_eq_pi_div_two
          (hessianMatrix_isHermitian
            (hu_c2.contDiffAt (hΩ_open.mem_nhds (hγ_Ω ht))))
          (hu_pde (γ t) (hγ_Ω ht))).le
    have hbdry_end : ∀ s : ℝ, s = -L ∨ s = L → g s = -1 := fun s hs ↦ by
      have hnsq : ‖γ s‖ ^ 2 = 1 := by
        rw [hγ_nsq s]; rcases hs with rfl | rfl <;> simp [hL_sq]
      have hn1 : ‖γ s‖ = 1 := by nlinarith [norm_nonneg (γ s)]
      have hmem : γ s ∈ frontier Ω := by
        rw [hfr]; refine ⟨by rw [mem_closedBall, dist_zero_right, hn1], fun h ↦ ?_⟩
        linarith [show ‖γ s‖ < 1 by simpa [mem_ball, dist_zero_right] using h.1]
      simpa [g, φ, hnsq] using hu_bdry (γ s) hmem
    have hmid := hg_conv.2 (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • (-L) + (1 / 2 : ℝ) • L = 0 by simp [smul_eq_mul],
      hbdry_end (-L) (Or.inl rfl), hbdry_end L (Or.inr rfl)] at hmid
    simp only [g, Function.comp_apply, γ, zero_smul, zero_add, smul_eq_mul] at hmid; linarith
  let seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (1 / ((k : ℝ) + 2)) • e1
  have hseq_tendsto : Tendsto seq atTop (𝓝[closedBall 0 1] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
    · have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have hc :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
          one_add_one_eq_two] using hc
      simpa [seq] using h0.smul_const e1
    · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        PiLp.norm_single, norm_one, mul_one]
      exact (div_le_one (by positivity)).mpr (by linarith)
  have hle : u 0 ≤ -1 :=
    le_of_tendsto ((hu_cont 0 (mem_closedBall_self zero_le_one)).tendsto.comp hseq_tendsto)
      (Eventually.of_forall fun k ↦ hchord (1 / ((k : ℝ) + 2)) (by positivity)
        ((div_lt_one (by positivity)).mpr (by linarith)))
  linarith

end DirichletSolversAndObstructions

end PaperLib.Analysis.PDE.LagrangianPhase
