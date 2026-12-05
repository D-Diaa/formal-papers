/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Classical
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Holder

import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeAlgebra
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Spectral Hessian Operators, Classical Ball Jet Spaces, and Viscosity Calculus

Core carriers, regularity predicates, and domain-agnostic calculus for fully nonlinear elliptic
PDEs governed by symmetric functions of Hessian eigenvalues on $\mathbb{R}^n$: Frobenius norms,
quadratic Taylor polynomials and blowup rescalings, autonomous matrix viscosity solutions and
Alexandrov evaluation, symmetric open convex spectral cones and lifted matrix operators, and
guarded $C^{1,1}$, $C^{3,1}$, and $C^{3,\alpha}$ jet spaces on closed balls and spheres.

## Main definitions

* `PaperLib.PDE.matFrobNorm`, `PaperLib.PDE.matQuadPoly`, `PaperLib.PDE.matQuadRescale`,
  `PaperLib.PDE.HasC2AlphaBound`, `PaperLib.PDE.IsSymmDegenerateEllipticOn`,
  `PaperLib.PDE.IsSymmDegenerateElliptic`, `PaperLib.PDE.IsUniformlyEllipticNearZero`,
  `PaperLib.PDE.IsMatrixViscositySubsolution`, `PaperLib.PDE.IsMatrixViscositySupersolution`,
  `PaperLib.PDE.IsMatrixViscositySolution`, `PaperLib.PDE.coneZeroExtend`,
  `PaperLib.PDE.HasSecondOrderTaylorAt`, `PaperLib.PDE.IsAlexandrovTwiceDiffAt`,
  `PaperLib.PDE.IsAlexandrovTwiceDiffAE`
* `PaperLib.PDE.isMatrixViscositySolution_of_contDiffOn`,
  `PaperLib.PDE.isMatrixViscositySolution_matQuadRescale`,
  `PaperLib.PDE.isMatrixViscositySolution_comp_iff`,
  `PaperLib.PDE.eq_zero_of_isMatrixViscositySolution_of_hasSecondOrderTaylorAt`,
  `PaperLib.PDE.exists_mem_ball_isAlexandrovTwiceDiffAt`
* `PaperLib.PDE.IsSymmetricOpenConvexCone`, `PaperLib.PDE.IsAdmissibleSpectralDomain`,
  `PaperLib.PDE.vecPartial`, `PaperLib.PDE.coneZeroExtendVec`,
  `PaperLib.PDE.IsConcaveHomogeneousSpectralOp`, `PaperLib.PDE.IsConcaveSpectralOp`,
  `PaperLib.PDE.spectralSymmPart`, `PaperLib.PDE.spectralMatrixCone`,
  `PaperLib.PDE.spectralMatrixOp`, `PaperLib.PDE.coneZeroExtend_spectralMatrixOp_eq`
* `PaperLib.PDE.IsC11OnClosedBall`, `PaperLib.PDE.IsC31OnClosedBall`,
  `PaperLib.PDE.IsC31OnSphere`, `PaperLib.PDE.IsC3AlphaOnClosedBall`,
  `PaperLib.PDE.uniqueDiffOn_closedBall_of_pos`,
  `PaperLib.PDE.isC11OnClosedBall_of_contDiffOn_two`,
  `PaperLib.PDE.isC31OnClosedBall_of_contDiffOn_four`, `PaperLib.PDE.IsC11OnClosedBall.rpow_pos`

## References

* L. Caffarelli, L. Nirenberg, and J. Spruck, *The Dirichlet problem for nonlinear second-order
  elliptic equations. III. Functions of the eigenvalues of the Hessian*, Acta Math. **155** (1985),
  261–301.
* O. Savin, *Small perturbation solutions for elliptic equations*, Comm. Partial Differential
  Equations **32** (2007), 557–578.
* N. S. Trudinger, *On the Dirichlet problem for Hessian equations*, Acta Math. **175** (1995),
  151–164.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Metric Set Topology Unitary
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal

namespace PaperLib.PDE

section
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-! ### 1. Matrix Frobenius Norm, Quadratic Polynomials, Rescalings, and $C^{2,\alpha}$ Bounds -/

/-- Frobenius norm $\|M\|_F = (\sum_{i,j} M_{ij}^2)^{1/2}$ of a real $n \times n$ matrix. -/
@[expose] def matFrobNorm (M : Mat) : ℝ := Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2)

theorem matFrobNorm_def (M : Mat) :
    matFrobNorm M = Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2) := rfl

/-- Identification and basic algebraic properties of `matFrobNorm`. -/
theorem matFrobNorm_eq_norm (M : Mat) : matFrobNorm M = ‖M‖ := by
  rw [matFrobNorm, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

private lemma matFrobNorm_sq (M : Mat) :
    matFrobNorm M ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma sum_sq_eq_trace_transpose_mul (M : Mat) :
    ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 = (Mᵀ * M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem matFrobNorm_nonneg (M : Mat) : 0 ≤ matFrobNorm M := Real.sqrt_nonneg _

@[simp, grind =] theorem matFrobNorm_zero : matFrobNorm (0 : Mat) = 0 := by simp [matFrobNorm]

@[simp, grind =] theorem matFrobNorm_neg (M : Mat) :
    matFrobNorm (-M) = matFrobNorm M := by simp [matFrobNorm]

theorem matFrobNorm_smul (c : ℝ) (M : Mat) :
    matFrobNorm (c • M) = |c| * matFrobNorm M := by simp [matFrobNorm_eq_norm, norm_smul]

theorem matFrobNorm_add_le (M N : Mat) : matFrobNorm (M + N) ≤ matFrobNorm M + matFrobNorm N := by
  simpa only [matFrobNorm_eq_norm] using norm_add_le M N

/-- Orthogonal conjugation invariance: $\|O^\top M O\|_F = \|M\|_F$ when $O^\top O = I_n$. -/
theorem matFrobNorm_conj_orthogonal {M O : Mat} (hO : Oᵀ * O = 1) :
    matFrobNorm (Oᵀ * M * O) = matFrobNorm M := by
  have hO' : O * Oᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hO
  rw [matFrobNorm, matFrobNorm, sum_sq_eq_trace_transpose_mul, sum_sq_eq_trace_transpose_mul]
  congr 1
  calc ((Oᵀ * M * O)ᵀ * (Oᵀ * M * O)).trace
      = ((Oᵀ * Mᵀ * M) * O).trace := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc O Oᵀ, hO']
    _ = ((O * Oᵀ) * Mᵀ * M).trace := by rw [Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
    _ = (Mᵀ * M).trace := by rw [hO', Matrix.one_mul]

/-- Entrywise and spectral identities for `matFrobNorm`. -/
theorem abs_entry_le_matFrobNorm (M : Mat) (i j : Fin n) : |M i j| ≤ matFrobNorm M := by
  simpa [matFrobNorm_eq_norm, Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm M i j

theorem matFrobNorm_le_of_entry_le {M : Mat} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i j, |M i j| ≤ C) :
    matFrobNorm M ≤ (n : ℝ) * C := by
  have hsum : ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 ≤ ((n : ℝ) * C) ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      simpa [sq_abs] using sq_le_sq.mpr ((h i j).trans_eq (abs_of_nonneg hC).symm)).trans_eq
      (by simp [mul_pow]; ring)
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg n) hC))

theorem matFrobNorm_sq_eq_sum_eigenvalues_sq {M : Mat} (hM : M.IsHermitian) :
    matFrobNorm M ^ 2 = ∑ i : Fin n, (hM.eigenvalues i) ^ 2 := by
  set U : Mat := (hM.eigenvectorUnitary : Mat)
  have hU : U * Uᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hspec : M = (Uᵀ)ᵀ * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    simpa [U, conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hM.spectral_theorem
  rw [(congrArg matFrobNorm hspec).trans (matFrobNorm_conj_orthogonal (O := Uᵀ)
    (by rwa [Matrix.transpose_transpose])), matFrobNorm_sq]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.sum_eq_single i] <;> simp (config := { contextual := true }) [eq_comm]

/-- Second-order quadratic polynomial centered at $x_0$:
$P_{c, p, M, x_0}(x) = c + \langle p, x - x_0 \rangle + \frac{1}{2}(x - x_0)^\top M (x - x_0)$. -/
@[expose] def matQuadPoly (c : ℝ) (p : E) (M : Mat) (x₀ x : E) : ℝ :=
  c + inner ℝ p (x - x₀) + (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, M i j * (x - x₀) i * (x - x₀) j

theorem matQuadPoly_def (c : ℝ) (p : E) (M : Mat) (x₀ x : E) : matQuadPoly c p M x₀ x =
    c + inner ℝ p (x - x₀) +
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, M i j * (x - x₀) i * (x - x₀) j := rfl

@[simp, grind =] theorem matQuadPoly_self (c : ℝ) (p : E) (M : Mat) (x₀ : E) :
    matQuadPoly c p M x₀ x₀ = c := by simp [matQuadPoly]

/-- Algebraic and differential identities for `matQuadPoly`. -/
theorem matQuadPoly_neg (c : ℝ) (p : E) (M : Mat) (x₀ x : E) :
    -matQuadPoly c p M x₀ x = matQuadPoly (-c) (-p) (-M) x₀ x := by
  simp only [matQuadPoly, inner_neg_left, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]; ring

theorem matQuadPoly_add_smul_one (c : ℝ) (p : E) (M : Mat) (ε : ℝ) (x₀ x : E) :
    matQuadPoly c p M x₀ x + (ε / 2) * ‖x - x₀‖ ^ 2 = matQuadPoly c p (M + ε • (1 : Mat)) x₀ x := by
  have hnorm : ∑ i : Fin n, ∑ j : Fin n, (ε • (1 : Mat)) i j * (x - x₀) i * (x - x₀) j =
      ε * ‖x - x₀‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i]
      · simp [Real.norm_eq_abs, sq, mul_assoc]
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  simp only [matQuadPoly, Matrix.add_apply, add_mul, Finset.sum_add_distrib, hnorm]; ring

private lemma matQuadPoly_add (c₁ c₂ : ℝ) (p₁ p₂ : E) (M₁ M₂ : Mat) (x₀ x : E) :
    matQuadPoly c₁ p₁ M₁ x₀ x + matQuadPoly c₂ p₂ M₂ x₀ x =
      matQuadPoly (c₁ + c₂) (p₁ + p₂) (M₁ + M₂) x₀ x := by
  simp only [matQuadPoly, inner_add_left, Matrix.add_apply, add_mul, Finset.sum_add_distrib]; ring

theorem matQuadPoly_recenter (c : ℝ) (p : E) {M : Mat} (hM : M.IsHermitian) (x₀ x₁ x : E) :
    matQuadPoly c p M x₀ x = matQuadPoly (matQuadPoly c p M x₀ x₁)
      (p + WithLp.toLp 2 (M *ᵥ (x₁ - x₀).ofLp)) M x₁ x := by
  have hsymm : ∀ i j, M j i = M i j := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM i) j
  set d := x - x₁; set a := x₁ - x₀
  have hlin : inner ℝ (WithLp.toLp 2 (M *ᵥ a.ofLp)) d =
      ∑ i : Fin n, ∑ j : Fin n, M i j * a j * d i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcross2 : ∑ i : Fin n, ∑ j : Fin n, M i j * a i * d j =
      ∑ i : Fin n, ∑ j : Fin n, M i j * a j * d i :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [hsymm i j])
  have hquad : ∑ i : Fin n, ∑ j : Fin n, M i j * (d + a) i * (d + a) j =
      (∑ i : Fin n, ∑ j : Fin n, M i j * d i * d j) +
      2 * (∑ i : Fin n, ∑ j : Fin n, M i j * a j * d i) +
      (∑ i : Fin n, ∑ j : Fin n, M i j * a i * a j) := by
    simp_rw [show ∀ i j, M i j * (d + a) i * (d + a) j = M i j * d i * d j +
      M i j * a j * d i + M i j * a i * d j + M i j * a i * a j from fun i j ↦ by
        simp only [PiLp.add_apply]; ring, Finset.sum_add_distrib]; linarith [hcross2]
  change matQuadPoly c p M x₀ x =
    matQuadPoly (matQuadPoly c p M x₀ x₁) (p + WithLp.toLp 2 (M *ᵥ a.ofLp)) M x₁ x
  unfold matQuadPoly
  rw [show x - x₀ = d + a by simp [d, a], show x₁ - x₀ = a from rfl, show x - x₁ = d from rfl,
    inner_add_right, inner_add_left, hlin, hquad]; ring

theorem contDiff_matQuadPoly (m : WithTop ℕ∞) (c : ℝ) (p : E) (M : Mat) (x₀ : E) :
    ContDiff ℝ m (matQuadPoly c p M x₀) := by
  have hcoord : ∀ i : Fin n, ContDiff ℝ m (fun x : E ↦ (x - x₀) i) := fun i ↦
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.comp (contDiff_id.sub contDiff_const)
  exact (contDiff_const.add ((innerSL ℝ p).contDiff.comp (contDiff_id.sub contDiff_const))).add
    (contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (contDiff_const.mul (hcoord i)).mul (hcoord j)))

theorem hessianMatrix_matQuadPoly (c : ℝ) (p : E) {M : Mat} (hM : M.IsHermitian) (x₀ x : E) :
    TauCeti.PDE.euclidHessian (matQuadPoly c p M x₀) x = M := by
  have hsymm : ∀ i j, M j i = M i j := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM i) j
  let pr : Fin n → (E →L[ℝ] ℝ) := fun k ↦ innerSL ℝ (EuclideanSpace.single k 1)
  have hpr : ∀ (k : Fin n) (v : E), pr k v = v k := fun k v ↦ by
    simp [pr, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hsingle : ∀ j k : Fin n, (EuclideanSpace.single j (1 : ℝ)).ofLp k =
      if k = j then 1 else 0 := fun j k ↦ by
    simp [EuclideanSpace.single, PiLp.single_apply, eq_comm]
  have hproj_df : ∀ (k : Fin n) (y : E), HasFDerivAt (fun z : E ↦ (z - x₀) k) (pr k) y :=
    fun k y ↦ by
      have h1 := (pr k).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)
      rw [ContinuousLinearMap.comp_id] at h1
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ (hpr k (z - x₀)).symm)
  have hfirst : ∀ y j, fderiv ℝ (matQuadPoly c p M x₀) y (EuclideanSpace.single j 1) =
      p j + ∑ k : Fin n, M k j * (y - x₀) k := fun y j ↦ by
    have hlin : HasFDerivAt (fun z ↦ c + inner ℝ p (z - x₀)) (innerSL ℝ p) y := by
      have h1 := ((innerSL ℝ p).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)).const_add c
      rw [ContinuousLinearMap.comp_id] at h1; exact h1
    have hterm : ∀ i l : Fin n, HasFDerivAt (fun z : E ↦ M i l * (z - x₀) i * (z - x₀) l)
        ((M i l * (y - x₀) l) • pr i + (M i l * (y - x₀) i) • pr l) y := fun i l ↦ by
      have h1 := ((hproj_df i y).const_mul (M i l)).mul (hproj_df l y)
      rwa [show (M i l * (y - x₀) i) • pr l + (y - x₀) l • (M i l • pr i) =
        (M i l * (y - x₀) l) • pr i + (M i l * (y - x₀) i) • pr l by
          ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring] at h1
    have htot := hlin.fun_add ((HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      HasFDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦ hterm i l).const_mul (1 / 2 : ℝ))
    change fderiv ℝ (fun z ↦ (c + inner ℝ p (z - x₀)) +
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ l : Fin n, M i l * (z - x₀) i * (z - x₀) l) y
      (EuclideanSpace.single j 1) = _
    rw [htot.fderiv]
    simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
      innerSL_apply_apply, EuclideanSpace.inner_single_right, hpr, hsingle, starRingEnd_apply,
      star_trivial, one_mul, Finset.sum_add_distrib]
    have ha : ∑ i : Fin n, ∑ l : Fin n, M i l * (y - x₀) l * (if i = j then 1 else 0) =
        ∑ l : Fin n, M l j * (y - x₀) l := by
      rw [Finset.sum_eq_single j]
      · exact Finset.sum_congr rfl fun l _ ↦ by simp [hsymm l j]
      · intro i _ hij; simp [hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hb : ∑ i : Fin n, ∑ l : Fin n, M i l * (y - x₀) i * (if l = j then 1 else 0) =
        ∑ i : Fin n, M i j * (y - x₀) i := Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single j] <;> simp (config := { contextual := true })
    rw [ha, hb]; ring
  ext i j
  rw [TauCeti.PDE.euclidHessian_apply, show (fun y ↦ fderiv ℝ (matQuadPoly c p M x₀) y
    (EuclideanSpace.single j 1)) = fun y ↦ p j + ∑ k : Fin n, M k j * (y - x₀) k from
      funext fun y ↦ hfirst y j, ((HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
        (hproj_df k x).const_mul (M k j)).const_add (p j)).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, hpr, hsingle]
  rw [Finset.sum_eq_single i] <;> simp (config := { contextual := true })

/-- Quadratic blowup rescaling $w(z) = r^{-2}(u(y + r z) - P_{c, p, M, y}(y + r z))$. -/
@[expose] def matQuadRescale (u : E → ℝ) (c : ℝ) (p : E) (M : Mat) (y : E) (r : ℝ) (z : E) : ℝ :=
  r⁻¹ ^ 2 * (u (y + r • z) - matQuadPoly c p M y (y + r • z))

theorem matQuadRescale_def (u : E → ℝ) (c : ℝ) (p : E) (M : Mat) (y : E) (r : ℝ) (z : E) :
    matQuadRescale u c p M y r z = r⁻¹ ^ 2 * (u (y + r • z) - matQuadPoly c p M y (y + r • z)) :=
  rfl

@[simp, grind =] theorem matQuadRescale_zero (u : E → ℝ) (c : ℝ) (p : E) (M : Mat) (y : E) (r : ℝ) :
    matQuadRescale u c p M y r 0 = r⁻¹ ^ 2 * (u y - c) := by simp [matQuadRescale]

/-- Continuity and Hessian scaling of `matQuadRescale`. -/
theorem continuousOn_matQuadRescale {u : E → ℝ} {Ω U : Set E} {y : E} {r : ℝ}
    (hu : ContinuousOn u Ω) (hmaps : ∀ z ∈ U, y + r • z ∈ Ω) (c : ℝ) (p : E) (M : Mat) :
    ContinuousOn (matQuadRescale u c p M y r) U := by
  have haff : Continuous fun z : E ↦ y + r • z := by fun_prop
  exact continuousOn_const.mul ((hu.comp haff.continuousOn hmaps).sub
    (((contDiff_matQuadPoly 0 c p M y).continuous.comp haff).continuousOn))

private lemma hessianMatrix_comp_affine {u : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (y : E) (r : ℝ) {z : E} (hz : y + r • z ∈ Ω) :
    TauCeti.PDE.euclidHessian (fun w ↦ u (y + r • w)) z =
      (r ^ 2) • TauCeti.PDE.euclidHessian u (y + r • z) := by
  have haff : Continuous fun w : E ↦ y + r • w := by fun_prop
  let Lr : E →L[ℝ] E := r • ContinuousLinearMap.id ℝ E
  have haff_df : ∀ w, HasFDerivAt (fun t : E ↦ y + r • t) Lr w :=
    fun w ↦ ((hasFDerivAt_id w).const_smul r).const_add y
  have hfderiv_ev : (fun w ↦ fderiv ℝ (fun t ↦ u (y + r • t)) w) =ᶠ[𝓝 z]
      fun w ↦ r • fderiv ℝ u (y + r • w) := by
    filter_upwards [haff.continuousAt.eventually (hΩ.mem_nhds hz)] with w hw
    have hc : HasFDerivAt (fun t ↦ u (y + r • t)) ((fderiv ℝ u (y + r • w)).comp Lr) w :=
      ((hu.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt.comp
        w (haff_df w)
    rw [hc.fderiv]; ext v; simp [Lr]
  ext i j
  have hev_j : (fun w ↦ fderiv ℝ (fun t ↦ u (y + r • t)) w (EuclideanSpace.single j 1)) =ᶠ[𝓝 z]
      fun w ↦ r * fderiv ℝ u (y + r • w) (EuclideanSpace.single j 1) :=
    hfderiv_ev.mono fun w hw ↦ by simp [hw]
  rw [TauCeti.PDE.euclidHessian_apply, Matrix.smul_apply, smul_eq_mul,
    TauCeti.PDE.euclidHessian_apply, hev_j.fderiv_eq]
  let g : E → ℝ := fun t ↦ fderiv ℝ u t (EuclideanSpace.single j 1)
  have hc2 : HasFDerivAt (fun w ↦ r * g (y + r • w)) (r • ((fderiv ℝ g (y + r • z)).comp Lr)) z :=
    ((((((hu.contDiffAt (hΩ.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).clm_apply (differentiableAt_const _)).hasFDerivAt.comp z
      (haff_df z)).const_mul r).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  change fderiv ℝ (fun w ↦ r * g (y + r • w)) z (EuclideanSpace.single i 1) =
    r ^ 2 * fderiv ℝ g (y + r • z) (EuclideanSpace.single i 1)
  rw [hc2.fderiv]
  simp only [Lr, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, map_smul]; ring

theorem hessianMatrix_matQuadRescale {u : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (c : ℝ) (p : E) {M : Mat} (hM : M.IsHermitian) (y : E)
    {r : ℝ} (hr : r ≠ 0) {z : E} (hz : y + r • z ∈ Ω) :
    TauCeti.PDE.euclidHessian (matQuadRescale u c p M y r) z =
      TauCeti.PDE.euclidHessian u (y + r • z) - M := by
  let U : Set E := (fun w ↦ y + r • w) ⁻¹' Ω
  have hUo : IsOpen U := hΩ.preimage (by fun_prop)
  have haff_cd : ContDiff ℝ 2 (fun w : E ↦ y + r • w) := by fun_prop
  have huU : ContDiffOn ℝ 2 (fun w ↦ u (y + r • w)) U := hu.comp haff_cd.contDiffOn fun _ hw ↦ hw
  have hq_cd : ContDiffOn ℝ 2 (fun w ↦ matQuadPoly c p M y (y + r • w)) U :=
    ((contDiff_matQuadPoly 2 c p M y).comp haff_cd).contDiffOn
  change TauCeti.PDE.euclidHessian
    (fun w ↦ r⁻¹ ^ 2 * (u (y + r • w) - matQuadPoly c p M y (y + r • w))) z = _
  rw [TauCeti.PDE.pv_hessian_const_mul hUo (huU.sub hq_cd) (r⁻¹ ^ 2) hz,
    TauCeti.PDE.euclidHessian_sub hUo hz huU hq_cd, hessianMatrix_comp_affine hΩ hu y r hz,
    hessianMatrix_comp_affine isOpen_univ (contDiff_matQuadPoly 2 c p M y).contDiffOn y r
      (Set.mem_univ _), hessianMatrix_matQuadPoly c p hM y (y + r • z),
    ← smul_sub, smul_smul, ← mul_pow, inv_mul_cancel₀ hr, one_pow, one_smul]

/-- Interior $C^{2,\alpha}$ bound of size $C$ on $\Omega$. -/
@[expose] def HasC2AlphaBound (α : ℝ) (Ω : Set E) (u : E → ℝ) (C : ℝ) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧
    (∀ x ∈ Ω, |u x| ≤ C ∧ ‖fderiv ℝ u x‖ ≤ C ∧ matFrobNorm (TauCeti.PDE.euclidHessian u x) ≤ C) ∧
    ∀ x ∈ Ω, ∀ y ∈ Ω,
      matFrobNorm (TauCeti.PDE.euclidHessian u x - TauCeti.PDE.euclidHessian u y) ≤ C * ‖x - y‖ ^ α

theorem hasC2AlphaBound_def (α : ℝ) (Ω : Set E) (u : E → ℝ) (C : ℝ) : HasC2AlphaBound α Ω u C =
    (ContDiffOn ℝ 2 u Ω ∧ (∀ x ∈ Ω, |u x| ≤ C ∧ ‖fderiv ℝ u x‖ ≤ C ∧
      matFrobNorm (TauCeti.PDE.euclidHessian u x) ≤ C) ∧ ∀ x ∈ Ω, ∀ y ∈ Ω,
        matFrobNorm (TauCeti.PDE.euclidHessian u x - TauCeti.PDE.euclidHessian u y) ≤
          C * ‖x - y‖ ^ α) := rfl

@[grind =] theorem hasC2AlphaBound_iff (α : ℝ) (Ω : Set E) (u : E → ℝ) (C : ℝ) :
    HasC2AlphaBound α Ω u C ↔ ContDiffOn ℝ 2 u Ω ∧ (∀ x ∈ Ω, |u x| ≤ C ∧ ‖fderiv ℝ u x‖ ≤ C ∧
      matFrobNorm (TauCeti.PDE.euclidHessian u x) ≤ C) ∧ ∀ x ∈ Ω, ∀ y ∈ Ω,
        matFrobNorm (TauCeti.PDE.euclidHessian u x - TauCeti.PDE.euclidHessian u y) ≤
          C * ‖x - y‖ ^ α := Iff.rfl

/-! ### 2. Ellipticity, Cone Zero-Extension, Viscosity Solutions, and Alexandrov Calculus -/

/-- Degenerate ellipticity of $F$ on $K$: $F(M) \le F(M + N)$ for $M \in K$ and $N \ge 0$. -/
@[expose] def IsSymmDegenerateEllipticOn (K : Set Mat) (F : Mat → ℝ) : Prop :=
  ∀ M ∈ K, ∀ N : Mat, N.PosSemidef → F M ≤ F (M + N)

theorem isSymmDegenerateEllipticOn_def (K : Set Mat) (F : Mat → ℝ) :
    IsSymmDegenerateEllipticOn K F = (∀ M ∈ K, ∀ N : Mat, N.PosSemidef → F M ≤ F (M + N)) := rfl

@[grind =] theorem isSymmDegenerateEllipticOn_iff (K : Set Mat) (F : Mat → ℝ) :
    IsSymmDegenerateEllipticOn K F ↔ ∀ M ∈ K, ∀ N : Mat, N.PosSemidef → F M ≤ F (M + N) := Iff.rfl

/-- Degenerate ellipticity of $F$ on all real symmetric $n \times n$ matrices. -/
@[expose] def IsSymmDegenerateElliptic (F : Mat → ℝ) : Prop :=
  IsSymmDegenerateEllipticOn {M | M.IsHermitian} F

theorem isSymmDegenerateElliptic_def (F : Mat → ℝ) :
    IsSymmDegenerateElliptic F = IsSymmDegenerateEllipticOn {M | M.IsHermitian} F := rfl

@[grind =] theorem isSymmDegenerateElliptic_iff (F : Mat → ℝ) : IsSymmDegenerateElliptic F ↔
    ∀ M : Mat, M.IsHermitian → ∀ N : Mat, N.PosSemidef → F M ≤ F (M + N) := Iff.rfl

/-- Uniform ellipticity of $F$ in a Frobenius neighborhood of $0$ among real symmetric matrices. -/
@[expose] def IsUniformlyEllipticNearZero (F : Mat → ℝ) : Prop :=
  ∃ ρ > 0, ∃ lam > 0, ∃ Lam > 0, ∀ M N : Mat, M.IsHermitian → matFrobNorm M ≤ ρ →
    N.PosSemidef → matFrobNorm N ≤ ρ →
      lam * N.trace ≤ F (M + N) - F M ∧ F (M + N) - F M ≤ Lam * N.trace

theorem isUniformlyEllipticNearZero_def (F : Mat → ℝ) : IsUniformlyEllipticNearZero F =
    (∃ ρ > 0, ∃ lam > 0, ∃ Lam > 0, ∀ M N : Mat, M.IsHermitian → matFrobNorm M ≤ ρ → N.PosSemidef →
      matFrobNorm N ≤ ρ → lam * N.trace ≤ F (M + N) - F M ∧ F (M + N) - F M ≤ Lam * N.trace) := rfl

@[grind =] theorem isUniformlyEllipticNearZero_iff (F : Mat → ℝ) :
    IsUniformlyEllipticNearZero F ↔ ∃ ρ > 0, ∃ lam > 0, ∃ Lam > 0, ∀ M N : Mat, M.IsHermitian →
      matFrobNorm M ≤ ρ → N.PosSemidef → matFrobNorm N ≤ ρ →
        lam * N.trace ≤ F (M + N) - F M ∧ F (M + N) - F M ≤ Lam * N.trace := Iff.rfl

/-- Viscosity subsolution of the autonomous Hessian equation $F(D^2 u) = 0$ on $\Omega$. -/
@[expose] def IsMatrixViscositySubsolution (F : Mat → ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∀ (p : E) (M : Mat),
    M.IsHermitian → (∀ᶠ x in 𝓝 x₀, u x ≤ matQuadPoly (u x₀) p M x₀ x) → 0 ≤ F M

theorem isMatrixViscositySubsolution_def (F : Mat → ℝ) (Ω : Set E) (u : E → ℝ) :
    IsMatrixViscositySubsolution F Ω u = (∀ x₀ ∈ Ω, ∀ (p : E) (M : Mat),
      M.IsHermitian → (∀ᶠ x in 𝓝 x₀, u x ≤ matQuadPoly (u x₀) p M x₀ x) → 0 ≤ F M) := rfl

@[grind =] theorem isMatrixViscositySubsolution_iff (F : Mat → ℝ) (Ω : Set E) (u : E → ℝ) :
    IsMatrixViscositySubsolution F Ω u ↔ ∀ x₀ ∈ Ω, ∀ (p : E) (M : Mat),
      M.IsHermitian → (∀ᶠ x in 𝓝 x₀, u x ≤ matQuadPoly (u x₀) p M x₀ x) → 0 ≤ F M := Iff.rfl

/-- Viscosity supersolution of the autonomous Hessian equation $F(D^2 u) = 0$ on $\Omega$. -/
@[expose] def IsMatrixViscositySupersolution (F : Mat → ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∀ (p : E) (M : Mat),
    M.IsHermitian → (∀ᶠ x in 𝓝 x₀, matQuadPoly (u x₀) p M x₀ x ≤ u x) → F M ≤ 0

theorem isMatrixViscositySupersolution_def (F : Mat → ℝ) (Ω : Set E) (u : E → ℝ) :
    IsMatrixViscositySupersolution F Ω u = (∀ x₀ ∈ Ω, ∀ (p : E) (M : Mat),
      M.IsHermitian → (∀ᶠ x in 𝓝 x₀, matQuadPoly (u x₀) p M x₀ x ≤ u x) → F M ≤ 0) := rfl

@[grind =] theorem isMatrixViscositySupersolution_iff (F : Mat → ℝ) (Ω : Set E) (u : E → ℝ) :
    IsMatrixViscositySupersolution F Ω u ↔ ∀ x₀ ∈ Ω, ∀ (p : E) (M : Mat),
      M.IsHermitian → (∀ᶠ x in 𝓝 x₀, matQuadPoly (u x₀) p M x₀ x ≤ u x) → F M ≤ 0 := Iff.rfl

/-- Viscosity solution of $F(D^2 u) = 0$ on $\Omega$. -/
@[expose] def IsMatrixViscositySolution (F : Mat → ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  IsMatrixViscositySubsolution F Ω u ∧ IsMatrixViscositySupersolution F Ω u

theorem isMatrixViscositySolution_def (F : Mat → ℝ) (Ω : Set E) (u : E → ℝ) :
    IsMatrixViscositySolution F Ω u =
      (IsMatrixViscositySubsolution F Ω u ∧ IsMatrixViscositySupersolution F Ω u) := rfl

@[simp, grind =] theorem isMatrixViscositySolution_iff (F : Mat → ℝ) (Ω : Set E) (u : E → ℝ) :
    IsMatrixViscositySolution F Ω u ↔
      IsMatrixViscositySubsolution F Ω u ∧ IsMatrixViscositySupersolution F Ω u := Iff.rfl

/-- Domain monotonicity and negation duality for viscosity solutions. -/
theorem IsMatrixViscositySubsolution.mono {F : Mat → ℝ} {Ω₁ Ω₂ : Set E} {u : E → ℝ}
    (h : IsMatrixViscositySubsolution F Ω₂ u) (hsub : Ω₁ ⊆ Ω₂) :
    IsMatrixViscositySubsolution F Ω₁ u := fun x₀ hx₀ ↦ h x₀ (hsub hx₀)

theorem IsMatrixViscositySupersolution.mono {F : Mat → ℝ} {Ω₁ Ω₂ : Set E} {u : E → ℝ}
    (h : IsMatrixViscositySupersolution F Ω₂ u) (hsub : Ω₁ ⊆ Ω₂) :
    IsMatrixViscositySupersolution F Ω₁ u := fun x₀ hx₀ ↦ h x₀ (hsub hx₀)

theorem IsMatrixViscositySolution.mono {F : Mat → ℝ} {Ω₁ Ω₂ : Set E} {u : E → ℝ}
    (h : IsMatrixViscositySolution F Ω₂ u) (hsub : Ω₁ ⊆ Ω₂) :
    IsMatrixViscositySolution F Ω₁ u := ⟨h.1.mono hsub, h.2.mono hsub⟩

theorem isMatrixViscositySubsolution_neg {F : Mat → ℝ} {Ω : Set E} {u : E → ℝ}
    (h : IsMatrixViscositySupersolution F Ω u) :
    IsMatrixViscositySubsolution (fun M ↦ -F (-M)) Ω (fun x ↦ -u x) :=
  fun x₀ hx₀ p M hM htouch ↦ neg_nonneg.mpr (h x₀ hx₀ (-p) (-M) hM.neg (htouch.mono fun x hx ↦ by
    have hneg := matQuadPoly_neg (-u x₀) p M x₀ x; rw [neg_neg] at hneg; linarith))

theorem isMatrixViscositySupersolution_neg {F : Mat → ℝ} {Ω : Set E} {u : E → ℝ}
    (h : IsMatrixViscositySubsolution F Ω u) :
    IsMatrixViscositySupersolution (fun M ↦ -F (-M)) Ω (fun x ↦ -u x) :=
  fun x₀ hx₀ p M hM htouch ↦ neg_nonpos.mpr (h x₀ hx₀ (-p) (-M) hM.neg (htouch.mono fun x hx ↦ by
    have hneg := matQuadPoly_neg (-u x₀) p M x₀ x; rw [neg_neg] at hneg; linarith))

/-- Zero-extension of a matrix operator $G$ outside an admissibility set $K$. -/
@[expose] def coneZeroExtend (K : Set Mat) (G : Mat → ℝ) (M : Mat) : ℝ :=
  @dite ℝ (M ∈ K) (Classical.propDecidable _) (fun _ ↦ G M) (fun _ ↦ 0)

theorem coneZeroExtend_def (K : Set Mat) (G : Mat → ℝ) (M : Mat) : coneZeroExtend K G M =
    @dite ℝ (M ∈ K) (Classical.propDecidable _) (fun _ ↦ G M) (fun _ ↦ 0) := rfl

@[simp, grind =] theorem coneZeroExtend_of_mem {K : Set Mat} {G : Mat → ℝ} {M : Mat} (hM : M ∈ K) :
    coneZeroExtend K G M = G M := dite_eq_left hM

@[simp, grind =] theorem coneZeroExtend_of_notMem {K : Set Mat} {G : Mat → ℝ} {M : Mat}
    (hM : M ∉ K) : coneZeroExtend K G M = 0 := dite_eq_right hM

/-- Degenerate ellipticity and relative continuity of `coneZeroExtend K G`. -/
theorem isSymmDegenerateElliptic_coneZeroExtend {K : Set Mat} {G : Mat → ℝ}
    (hK_mono : ∀ M ∈ K, ∀ N : Mat, N.PosSemidef → M + N ∈ K)
    (hG_nonneg : ∀ M ∈ K, 0 ≤ G M) (hG_ell : IsSymmDegenerateEllipticOn K G) :
    IsSymmDegenerateElliptic (coneZeroExtend K G) := fun M _ N hN ↦ by
  by_cases hM : M ∈ K
  · rw [coneZeroExtend_of_mem hM, coneZeroExtend_of_mem (hK_mono M hM N hN)]; exact hG_ell M hM N hN
  · rw [coneZeroExtend_of_notMem hM]; by_cases hMN : M + N ∈ K
    · rw [coneZeroExtend_of_mem hMN]; exact hG_nonneg (M + N) hMN
    · rw [coneZeroExtend_of_notMem hMN]

theorem continuousOn_hermitian_coneZeroExtend {K : Set Mat} {G : Mat → ℝ}
    (hK_sub : K ⊆ {M | M.IsHermitian}) (hK_open : ∀ M ∈ K, K ∈ 𝓝[{A : Mat | A.IsHermitian}] M)
    (hG_cont : ContinuousOn G (closure K ∩ {A | A.IsHermitian}))
    (hG_bdry : ∀ M ∈ closure K, M.IsHermitian → M ∉ K → G M = 0) :
    ContinuousOn (coneZeroExtend K G) {A | A.IsHermitian} := fun M hM ↦ by
  by_cases hMK : M ∈ K
  · exact ((hG_cont M ⟨subset_closure hMK, hM⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (hK_open M hMK) fun A hA ↦ ⟨subset_closure hA, hK_sub hA⟩)
      ).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hK_open M hMK) fun _ hA ↦ coneZeroExtend_of_mem hA)
      (coneZeroExtend_of_mem hMK)
  · by_cases hMcl : M ∈ closure K
    · rw [ContinuousWithinAt, coneZeroExtend_of_notMem hMK, Metric.tendsto_nhds]; intro ε hε
      have hGt := (Metric.tendsto_nhds.mp (hG_cont M ⟨hMcl, hM⟩)) ε hε
      rw [hG_bdry M hMcl hM hMK, eventually_nhdsWithin_iff] at hGt
      exact eventually_nhdsWithin_iff.mpr (hGt.mono fun A hA hAH ↦ by
        by_cases hAK : A ∈ K
        · rw [coneZeroExtend_of_mem hAK]; exact hA ⟨subset_closure hAK, hAH⟩
        · rw [coneZeroExtend_of_notMem hAK, dist_self]; exact hε)
    · exact continuousWithinAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (nhdsWithin_le_nhds
          (isClosed_closure.isOpen_compl.mem_nhds hMcl)) fun _ hA ↦
          coneZeroExtend_of_notMem fun hAK ↦ hA (subset_closure hAK))
        (coneZeroExtend_of_notMem hMK)

private lemma posSemidef_hessian_of_local_min {Ω : Set E} (hΩ : IsOpen Ω) {g : E → ℝ}
    (hg : ContDiffOn ℝ 2 g Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω) (hmin : ∀ᶠ x in 𝓝 x₀, g x₀ ≤ g x) :
    (TauCeti.PDE.euclidHessian g x₀).PosSemidef := by
  have hcg : ContDiffAt ℝ 2 g x₀ := hg.contDiffAt (hΩ.mem_nhds hx₀)
  have hpsd := TauCeti.PDE.posSemidef_neg_fderiv_fderiv hcg.neg
    (TauCeti.fderiv_fderiv_self_nonpos_of_isLocalMax
      (Filter.eventually_of_mem (hΩ.mem_nhds hx₀) fun y hy ↦
        (hg.neg.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hy))
      (hmin.mono fun _ hx ↦ neg_le_neg hx))
  refine (show Matrix.of (fun i j ↦ -fderiv ℝ (fderiv ℝ (-g)) x₀ (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)) = TauCeti.PDE.euclidHessian g x₀ from ?_) ▸ hpsd
  ext i j; rw [Matrix.of_apply, TauCeti.PDE.euclidHessian_apply,
    ((hcg.hasFDerivAt_fderiv le_rfl).clm_apply (hasFDerivAt_const _ x₀)).fderiv,
    show fderiv ℝ (-g) = -fderiv ℝ g from funext fun _ ↦ fderiv_neg, fderiv_neg]; simp

/-- Classical consistency, quadratic rescaling, and postcomposition invariance for viscosity
solutions. -/
theorem isMatrixViscositySolution_of_contDiffOn {F : Mat → ℝ} (hF : IsSymmDegenerateElliptic F)
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (heq : ∀ x ∈ Ω, F (TauCeti.PDE.euclidHessian u x) = 0) : IsMatrixViscositySolution F Ω u := by
  constructor <;> intro x₀ hx₀ p M hM htouch
  · have hpsd := posSemidef_hessian_of_local_min hΩ
      ((contDiff_matQuadPoly 2 (u x₀) p M x₀).contDiffOn.sub hu) hx₀
      (htouch.mono fun x hx ↦ by simp only [matQuadPoly_self, sub_self]; linarith)
    rw [TauCeti.PDE.euclidHessian_sub hΩ hx₀ (contDiff_matQuadPoly 2 (u x₀) p M x₀).contDiffOn hu,
      hessianMatrix_matQuadPoly (u x₀) p hM x₀ x₀] at hpsd
    have hstep := hF _ (TauCeti.PDE.pv_hessian_isHerm hΩ hu hx₀) _ hpsd
    rwa [heq x₀ hx₀, add_sub_cancel] at hstep
  · have hpsd := posSemidef_hessian_of_local_min hΩ
      (hu.sub (contDiff_matQuadPoly 2 (u x₀) p M x₀).contDiffOn) hx₀
      (htouch.mono fun x hx ↦ by simp only [matQuadPoly_self, sub_self]; linarith)
    rw [TauCeti.PDE.euclidHessian_sub hΩ hx₀ hu (contDiff_matQuadPoly 2 (u x₀) p M x₀).contDiffOn,
      hessianMatrix_matQuadPoly (u x₀) p hM x₀ x₀] at hpsd
    have hstep := hF M hM _ hpsd
    rwa [add_sub_cancel, heq x₀ hx₀] at hstep

private lemma matQuadPoly_rescale_pullback (c : ℝ) (q : E) (N : Mat) (y z₀ x : E)
    {r : ℝ} (hr : r ≠ 0) : r ^ 2 * matQuadPoly c q N z₀ (r⁻¹ • (x - y)) =
      matQuadPoly (r ^ 2 * c) (r • q) N (y + r • z₀) x := by
  have hdiff : r⁻¹ • (x - y) - z₀ = r⁻¹ • (x - (y + r • z₀)) := by
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hr]; ring
  have hlin : r ^ 2 * inner ℝ q (r⁻¹ • (x - (y + r • z₀))) =
      inner ℝ (r • q) (x - (y + r • z₀)) := by
    rw [inner_smul_right, inner_smul_left]; simp only [conj_trivial]; field_simp [hr]
  have hquad : r ^ 2 * ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      N i j * (r⁻¹ • (x - (y + r • z₀))) i * (r⁻¹ • (x - (y + r • z₀))) j) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        N i j * (x - (y + r • z₀)) i * (x - (y + r • z₀)) j := by
    rw [← mul_assoc, mul_comm (r ^ 2) (1 / 2 : ℝ), mul_assoc]; congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hr]
  unfold matQuadPoly; rw [hdiff, mul_add, mul_add, hlin, hquad]

private lemma isMatrixViscositySubsolution_matQuadRescale {F : Mat → ℝ} {Ω U : Set E} {u : E → ℝ}
    (hsub : IsMatrixViscositySubsolution F Ω u) (c : ℝ) (p : E) {M : Mat} (hM : M.IsHermitian)
    (y : E) {r : ℝ} (hr : r ≠ 0) (hmaps : ∀ z ∈ U, y + r • z ∈ Ω) :
    IsMatrixViscositySubsolution (fun N ↦ F (M + N)) U (matQuadRescale u c p M y r) := by
  intro z₀ hz₀ q N hN htouch; set x₀ := y + r • z₀
  have hc_at : ContinuousAt (fun x : E ↦ r⁻¹ • (x - y)) x₀ :=
    (by fun_prop : Continuous _).continuousAt
  let T := {z | matQuadRescale u c p M y r z ≤ matQuadPoly (matQuadRescale u c p M y r z₀) q N z₀ z}
  have hT_nhds : T ∈ 𝓝 (r⁻¹ • (x₀ - y)) := by
    rw [show r⁻¹ • (x₀ - y) = z₀ by simp [x₀, hr]]; exact htouch
  set p' := p + WithLp.toLp 2 (M *ᵥ (x₀ - y).ofLp) + r • q
  refine hsub x₀ (hmaps z₀ hz₀) p' (M + N) (hM.add hN)
    ((hc_at.eventually hT_nhds).mono fun x hx ↦ ?_)
  have hmul := mul_le_mul_of_nonneg_left (hx : matQuadRescale u c p M y r _ ≤ _) (sq_nonneg r)
  have hlhs : r ^ 2 * matQuadRescale u c p M y r (r⁻¹ • (x - y)) =
      u x - matQuadPoly c p M y x := by
    rw [matQuadRescale, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr, one_pow, one_mul,
      smul_inv_smul₀ hr, add_sub_cancel]
  have hc_eq : matQuadPoly c p M y x₀ + r ^ 2 * matQuadRescale u c p M y r z₀ = u x₀ := by
    rw [matQuadRescale, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr, one_pow, one_mul]; ring
  have hrhs : r ^ 2 * matQuadPoly (matQuadRescale u c p M y r z₀) q N z₀ (r⁻¹ • (x - y)) +
      matQuadPoly c p M y x = matQuadPoly (u x₀) p' (M + N) x₀ x := by
    rw [matQuadPoly_rescale_pullback _ _ _ _ _ _ hr, matQuadPoly_recenter c p hM y x₀ x,
      add_comm, matQuadPoly_add, hc_eq]
  linarith

theorem isMatrixViscositySolution_matQuadRescale {F : Mat → ℝ} {Ω U : Set E} {u : E → ℝ}
    (hsol : IsMatrixViscositySolution F Ω u) (c : ℝ) (p : E) {M : Mat} (hM : M.IsHermitian)
    (y : E) {r : ℝ} (hr : r ≠ 0) (hmaps : ∀ z ∈ U, y + r • z ∈ Ω) :
    IsMatrixViscositySolution (fun N ↦ F (M + N)) U (matQuadRescale u c p M y r) := by
  refine ⟨isMatrixViscositySubsolution_matQuadRescale hsol.1 c p hM y hr hmaps, ?_⟩
  have hsup := isMatrixViscositySupersolution_neg
    (isMatrixViscositySubsolution_matQuadRescale (isMatrixViscositySubsolution_neg hsol.2)
      (-c) (-p) hM.neg y hr hmaps)
  have hneg_eq : (fun z ↦ -matQuadRescale (fun x ↦ -u x) (-c) (-p) (-M) y r z) =
      matQuadRescale u c p M y r := by ext z; simp only [matQuadRescale, ← matQuadPoly_neg]; ring
  have hF_eq : (fun N ↦ -(-F (-(-M + -N)))) = fun N ↦ F (M + N) := by
    ext N; rw [neg_neg, neg_add_rev, neg_neg, neg_neg, add_comm]
  rwa [hneg_eq, hF_eq] at hsup

theorem isMatrixViscositySolution_comp_iff {F : Mat → ℝ} {Φ : ℝ → ℝ}
    (hΦ : ∀ M : Mat, M.IsHermitian → (0 ≤ Φ (F M) ↔ 0 ≤ F M) ∧ (Φ (F M) ≤ 0 ↔ F M ≤ 0))
    {Ω : Set E} {u : E → ℝ} :
    IsMatrixViscositySolution (fun M ↦ Φ (F M)) Ω u ↔ IsMatrixViscositySolution F Ω u :=
  ⟨fun ⟨hsub, hsup⟩ ↦ ⟨fun x₀ hx₀ p M hM ht ↦ (hΦ M hM).1.mp (hsub x₀ hx₀ p M hM ht),
      fun x₀ hx₀ p M hM ht ↦ (hΦ M hM).2.mp (hsup x₀ hx₀ p M hM ht)⟩,
   fun ⟨hsub, hsup⟩ ↦ ⟨fun x₀ hx₀ p M hM ht ↦ (hΦ M hM).1.mpr (hsub x₀ hx₀ p M hM ht),
      fun x₀ hx₀ p M hM ht ↦ (hΦ M hM).2.mpr (hsup x₀ hx₀ p M hM ht)⟩⟩

/-- Second-order Taylor expansion of $u$ at $y$ with gradient $p$ and symmetric Hessian $M$. -/
@[expose] def HasSecondOrderTaylorAt (u : E → ℝ) (y p : E) (M : Mat) : Prop :=
  M.IsHermitian ∧ (fun x ↦ u x - matQuadPoly (u y) p M y x) =o[𝓝 y] fun x ↦ ‖x - y‖ ^ 2

theorem hasSecondOrderTaylorAt_def (u : E → ℝ) (y p : E) (M : Mat) :
    HasSecondOrderTaylorAt u y p M =
      (M.IsHermitian ∧ (fun x ↦ u x - matQuadPoly (u y) p M y x) =o[𝓝 y] fun x ↦ ‖x - y‖ ^ 2) := rfl

@[simp, grind =] theorem hasSecondOrderTaylorAt_iff (u : E → ℝ) (y p : E) (M : Mat) :
    HasSecondOrderTaylorAt u y p M ↔
      M.IsHermitian ∧ (fun x ↦ u x - matQuadPoly (u y) p M y x) =o[𝓝 y] fun x ↦ ‖x - y‖ ^ 2 :=
  Iff.rfl

/-- Pointwise Alexandrov twice differentiability of $u$ at $y$. -/
@[expose] def IsAlexandrovTwiceDiffAt (u : E → ℝ) (y : E) : Prop :=
  ∃ p M, HasSecondOrderTaylorAt u y p M

theorem isAlexandrovTwiceDiffAt_def (u : E → ℝ) (y : E) :
    IsAlexandrovTwiceDiffAt u y = (∃ p M, HasSecondOrderTaylorAt u y p M) := rfl

@[grind =] theorem isAlexandrovTwiceDiffAt_iff (u : E → ℝ) (y : E) :
    IsAlexandrovTwiceDiffAt u y ↔ ∃ p M, HasSecondOrderTaylorAt u y p M := Iff.rfl

/-- Lebesgue-almost-everywhere Alexandrov twice differentiability of $u$ on $\Omega$. -/
@[expose] def IsAlexandrovTwiceDiffAE (Ω : Set E) (u : E → ℝ) : Prop :=
  ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), IsAlexandrovTwiceDiffAt u y

theorem isAlexandrovTwiceDiffAE_def (Ω : Set E) (u : E → ℝ) : IsAlexandrovTwiceDiffAE Ω u =
    (∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), IsAlexandrovTwiceDiffAt u y) := rfl

@[grind =] theorem isAlexandrovTwiceDiffAE_iff (Ω : Set E) (u : E → ℝ) :
    IsAlexandrovTwiceDiffAE Ω u ↔
      ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), IsAlexandrovTwiceDiffAt u y := Iff.rfl

theorem IsAlexandrovTwiceDiffAE.mono {Ω₁ Ω₂ : Set E} {u : E → ℝ}
    (h : IsAlexandrovTwiceDiffAE Ω₂ u) (hsub : Ω₁ ⊆ Ω₂) : IsAlexandrovTwiceDiffAE Ω₁ u :=
  MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono hsub le_rfl) h

private lemma isHermitian_smul_real (c : ℝ) {M : Mat} (hM : M.IsHermitian) :
    (c • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, conj_trivial, hM.eq]

private lemma tendsto_add_smul_one_nhdsWithin (M : Mat) (hM : M.IsHermitian) (s : ℝ) :
    Tendsto (fun ε : ℝ ↦ M + (s * ε) • (1 : Mat)) (𝓝[>] 0) (𝓝[{A : Mat | A.IsHermitian}] M) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Filter.Eventually.of_forall fun _ ↦ hM.add (isHermitian_smul_real _ Matrix.isHermitian_one))
  have hcont : Continuous fun ε : ℝ ↦ M + (s * ε) • (1 : Mat) := by fun_prop
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Pointwise evaluation at Taylor points and existence of Alexandrov points on open balls. -/
theorem eq_zero_of_isMatrixViscositySolution_of_hasSecondOrderTaylorAt
    {F : Mat → ℝ} (hF_cont : ContinuousOn F {A | A.IsHermitian}) {Ω : Set E} {u : E → ℝ}
    (hsol : IsMatrixViscositySolution F Ω u) {y p : E} {M : Mat} (hy : y ∈ Ω)
    (hT : HasSecondOrderTaylorAt u y p M) : F M = 0 :=
  le_antisymm (le_of_tendsto
    ((hF_cont M hT.1).tendsto.comp (tendsto_add_smul_one_nhdsWithin M hT.1 (-1)))
    (eventually_nhdsWithin_of_forall fun ε hε ↦ hsol.2 y hy p (M + (-1 * ε) • 1)
      (hT.1.add (isHermitian_smul_real _ Matrix.isHermitian_one))
      ((hT.2.bound (half_pos hε)).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, norm_pow, norm_norm] at hx
        rw [← matQuadPoly_add_smul_one]; linarith [(abs_le.mp hx).1])))
    (ge_of_tendsto ((hF_cont M hT.1).tendsto.comp (tendsto_add_smul_one_nhdsWithin M hT.1 1))
    (eventually_nhdsWithin_of_forall fun ε hε ↦ hsol.1 y hy p (M + (1 * ε) • 1)
      (hT.1.add (isHermitian_smul_real _ Matrix.isHermitian_one))
      ((hT.2.bound (half_pos hε)).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, norm_pow, norm_norm] at hx
        rw [one_mul, ← matQuadPoly_add_smul_one]; linarith [(abs_le.mp hx).2])))

theorem exists_mem_ball_isAlexandrovTwiceDiffAt {x₀ : E} {r : ℝ} (hr : 0 < r) {u : E → ℝ}
    (hae : IsAlexandrovTwiceDiffAE (Metric.ball x₀ r) u) :
    ∃ y ∈ Metric.ball x₀ r, IsAlexandrovTwiceDiffAt u y := by
  have hne : MeasureTheory.volume.restrict (Metric.ball x₀ r) ≠ 0 := fun h0 ↦ by
    have h1 : MeasureTheory.volume.restrict (Metric.ball x₀ r) Set.univ = 0 := by simp [h0]
    exact (measure_ball_pos volume x₀ hr).ne' (Measure.restrict_apply_univ _ ▸ h1)
  have : (ae (MeasureTheory.volume.restrict (Metric.ball x₀ r))).NeBot :=
    MeasureTheory.ae_neBot.mpr hne
  exact ((ae_restrict_mem measurableSet_ball).and hae).exists
/-! ### 3. Spectral Cone and Spectral Matrix Operator Carriers -/

/-- Symmetric open convex cone $\Gamma \subseteq \mathbb{R}^n$ with $0 \notin \Gamma$, closed
under positive scaling and coordinate permutations, containing $(0, \infty)^n$. -/
@[expose] def IsSymmetricOpenConvexCone (Γ : Set (Fin n → ℝ)) : Prop :=
  IsOpen Γ ∧ Convex ℝ Γ ∧ (0 : Fin n → ℝ) ∉ Γ ∧
    (∀ {t : ℝ}, 0 < t → ∀ {lam : Fin n → ℝ}, lam ∈ Γ → t • lam ∈ Γ) ∧
    (∀ (σ : Equiv.Perm (Fin n)) {lam : Fin n → ℝ}, lam ∈ Γ → (lam ∘ σ) ∈ Γ) ∧
    {lam : Fin n → ℝ | ∀ i : Fin n, 0 < lam i} ⊆ Γ

theorem isSymmetricOpenConvexCone_def (Γ : Set (Fin n → ℝ)) :
    IsSymmetricOpenConvexCone Γ = (IsOpen Γ ∧ Convex ℝ Γ ∧ (0 : Fin n → ℝ) ∉ Γ ∧
      (∀ {t : ℝ}, 0 < t → ∀ {lam : Fin n → ℝ}, lam ∈ Γ → t • lam ∈ Γ) ∧
      (∀ (σ : Equiv.Perm (Fin n)) {lam : Fin n → ℝ}, lam ∈ Γ → (lam ∘ σ) ∈ Γ) ∧
      {lam : Fin n → ℝ | ∀ i : Fin n, 0 < lam i} ⊆ Γ) := rfl

@[grind =] theorem isSymmetricOpenConvexCone_iff (Γ : Set (Fin n → ℝ)) :
    IsSymmetricOpenConvexCone Γ ↔ IsOpen Γ ∧ Convex ℝ Γ ∧ (0 : Fin n → ℝ) ∉ Γ ∧
      (∀ {t : ℝ}, 0 < t → ∀ {lam : Fin n → ℝ}, lam ∈ Γ → t • lam ∈ Γ) ∧
      (∀ (σ : Equiv.Perm (Fin n)) {lam : Fin n → ℝ}, lam ∈ Γ → (lam ∘ σ) ∈ Γ) ∧
      {lam : Fin n → ℝ | ∀ i : Fin n, 0 < lam i} ⊆ Γ := Iff.rfl

/-- Coordinate partial derivative $\partial f / \partial \lambda_i$ on $\mathbb{R}^n$. -/
@[expose] def vecPartial (f : (Fin n → ℝ) → ℝ) (lam : Fin n → ℝ) (i : Fin n) : ℝ :=
  fderiv ℝ f lam (Pi.single i 1)

theorem vecPartial_def (f : (Fin n → ℝ) → ℝ) (lam : Fin n → ℝ) (i : Fin n) :
    vecPartial f lam i = fderiv ℝ f lam (Pi.single i 1) := rfl

@[simp, grind =] theorem vecPartial_apply (f : (Fin n → ℝ) → ℝ) (lam : Fin n → ℝ) (i : Fin n) :
    vecPartial f lam i = fderiv ℝ f lam (Pi.single i 1) := rfl

/-- Zero-extension of a vector function $g : \mathbb{R}^n \to \mathbb{R}$ outside $\Gamma$. -/
@[expose] def coneZeroExtendVec (Γ : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ) (lam : Fin n → ℝ) : ℝ :=
  @dite ℝ (lam ∈ Γ) (Classical.propDecidable _) (fun _ ↦ g lam) (fun _ ↦ 0)

theorem coneZeroExtendVec_def (Γ : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ) (lam : Fin n → ℝ) :
    coneZeroExtendVec Γ g lam =
      @dite ℝ (lam ∈ Γ) (Classical.propDecidable _) (fun _ ↦ g lam) (fun _ ↦ 0) := rfl

@[simp, grind =] theorem coneZeroExtendVec_of_mem {Γ : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    {lam : Fin n → ℝ} (h : lam ∈ Γ) : coneZeroExtendVec Γ g lam = g lam := dite_eq_left h

@[simp, grind =] theorem coneZeroExtendVec_of_notMem {Γ : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    {lam : Fin n → ℝ} (h : lam ∉ Γ) : coneZeroExtendVec Γ g lam = 0 := dite_eq_right h

/-- Concave positively $1$-homogeneous spectral operator pair $(\Gamma, f)$ on $\mathbb{R}^n$. -/
@[expose] def IsConcaveHomogeneousSpectralOp (Γ : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) : Prop :=
  IsSymmetricOpenConvexCone Γ ∧ ContinuousOn f (closure Γ) ∧ ContDiffOn ℝ 2 f Γ ∧
    (∀ (σ : Equiv.Perm (Fin n)), ∀ lam ∈ closure Γ, f (lam ∘ σ) = f lam) ∧
    ((∀ lam ∈ Γ, 0 < f lam) ∧ (∀ lam ∈ frontier Γ, f lam = 0)) ∧
    (∀ lam ∈ Γ, ∀ i : Fin n, 0 < vecPartial f lam i) ∧ ConcaveOn ℝ Γ f ∧
    (∀ {t : ℝ}, 0 < t → ∀ lam ∈ Γ, f (t • lam) = t * f lam)

theorem isConcaveHomogeneousSpectralOp_def (Γ : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    IsConcaveHomogeneousSpectralOp Γ f =
      (IsSymmetricOpenConvexCone Γ ∧ ContinuousOn f (closure Γ) ∧ ContDiffOn ℝ 2 f Γ ∧
        (∀ (σ : Equiv.Perm (Fin n)), ∀ lam ∈ closure Γ, f (lam ∘ σ) = f lam) ∧
        ((∀ lam ∈ Γ, 0 < f lam) ∧ (∀ lam ∈ frontier Γ, f lam = 0)) ∧
        (∀ lam ∈ Γ, ∀ i : Fin n, 0 < vecPartial f lam i) ∧ ConcaveOn ℝ Γ f ∧
        (∀ {t : ℝ}, 0 < t → ∀ lam ∈ Γ, f (t • lam) = t * f lam)) := rfl

@[grind =] theorem isConcaveHomogeneousSpectralOp_iff (Γ : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) : IsConcaveHomogeneousSpectralOp Γ f ↔
      IsSymmetricOpenConvexCone Γ ∧ ContinuousOn f (closure Γ) ∧ ContDiffOn ℝ 2 f Γ ∧
        (∀ (σ : Equiv.Perm (Fin n)), ∀ lam ∈ closure Γ, f (lam ∘ σ) = f lam) ∧
        ((∀ lam ∈ Γ, 0 < f lam) ∧ (∀ lam ∈ frontier Γ, f lam = 0)) ∧
        (∀ lam ∈ Γ, ∀ i : Fin n, 0 < vecPartial f lam i) ∧ ConcaveOn ℝ Γ f ∧
        (∀ {t : ℝ}, 0 < t → ∀ lam ∈ Γ, f (t • lam) = t * f lam) := Iff.rfl

/-- Symmetric open convex admissible spectral domain $\Gamma \subseteq \mathbb{R}^n$ with
$\Gamma \neq \emptyset$, $0 \notin \Gamma$, closed under coordinate permutations and upward-closed
under the coordinatewise partial order. -/
@[expose] def IsAdmissibleSpectralDomain (Γ : Set (Fin n → ℝ)) : Prop :=
  IsOpen Γ ∧ Convex ℝ Γ ∧ Γ.Nonempty ∧ (0 : Fin n → ℝ) ∉ Γ ∧
    (∀ (σ : Equiv.Perm (Fin n)) {lam : Fin n → ℝ}, lam ∈ Γ → (lam ∘ σ) ∈ Γ) ∧
    (∀ {lam mu : Fin n → ℝ}, lam ∈ Γ → (∀ i : Fin n, lam i ≤ mu i) → mu ∈ Γ)

theorem isAdmissibleSpectralDomain_def (Γ : Set (Fin n → ℝ)) :
    IsAdmissibleSpectralDomain Γ = (IsOpen Γ ∧ Convex ℝ Γ ∧ Γ.Nonempty ∧ (0 : Fin n → ℝ) ∉ Γ ∧
      (∀ (σ : Equiv.Perm (Fin n)) {lam : Fin n → ℝ}, lam ∈ Γ → (lam ∘ σ) ∈ Γ) ∧
      (∀ {lam mu : Fin n → ℝ}, lam ∈ Γ → (∀ i : Fin n, lam i ≤ mu i) → mu ∈ Γ)) := rfl

@[grind =] theorem isAdmissibleSpectralDomain_iff (Γ : Set (Fin n → ℝ)) :
    IsAdmissibleSpectralDomain Γ ↔ IsOpen Γ ∧ Convex ℝ Γ ∧ Γ.Nonempty ∧ (0 : Fin n → ℝ) ∉ Γ ∧
      (∀ (σ : Equiv.Perm (Fin n)) {lam : Fin n → ℝ}, lam ∈ Γ → (lam ∘ σ) ∈ Γ) ∧
      (∀ {lam mu : Fin n → ℝ}, lam ∈ Γ → (∀ i : Fin n, lam i ≤ mu i) → mu ∈ Γ) := Iff.rfl

/-- General concave spectral operator pair $(\Gamma, f)$ on $\mathbb{R}^n$ with sublevel
trace-ellipticity (not requiring positive $1$-homogeneity or cone scaling). -/
@[expose] def IsConcaveSpectralOp (Γ : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) : Prop :=
  IsAdmissibleSpectralDomain Γ ∧ ContinuousOn f (closure Γ) ∧ ContDiffOn ℝ 2 f Γ ∧
    (∀ (σ : Equiv.Perm (Fin n)), ∀ lam ∈ closure Γ, f (lam ∘ σ) = f lam) ∧
    ((∀ lam ∈ Γ, 0 < f lam) ∧ (∀ lam ∈ frontier Γ, f lam = 0)) ∧
    (∀ lam ∈ Γ, ∀ i : Fin n, 0 < vecPartial f lam i) ∧ ConcaveOn ℝ Γ f ∧
    (∀ μ ∈ Γ, ∃ c₀ > 0, ∀ lam ∈ Γ, f lam ≤ f μ → c₀ ≤ ∑ i : Fin n, vecPartial f lam i)

theorem isConcaveSpectralOp_def (Γ : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    IsConcaveSpectralOp Γ f =
      (IsAdmissibleSpectralDomain Γ ∧ ContinuousOn f (closure Γ) ∧ ContDiffOn ℝ 2 f Γ ∧
        (∀ (σ : Equiv.Perm (Fin n)), ∀ lam ∈ closure Γ, f (lam ∘ σ) = f lam) ∧
        ((∀ lam ∈ Γ, 0 < f lam) ∧ (∀ lam ∈ frontier Γ, f lam = 0)) ∧
        (∀ lam ∈ Γ, ∀ i : Fin n, 0 < vecPartial f lam i) ∧ ConcaveOn ℝ Γ f ∧
        (∀ μ ∈ Γ, ∃ c₀ > 0, ∀ lam ∈ Γ, f lam ≤ f μ → c₀ ≤ ∑ i : Fin n, vecPartial f lam i)) := rfl

@[grind =] theorem isConcaveSpectralOp_iff (Γ : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    IsConcaveSpectralOp Γ f ↔
      IsAdmissibleSpectralDomain Γ ∧ ContinuousOn f (closure Γ) ∧ ContDiffOn ℝ 2 f Γ ∧
        (∀ (σ : Equiv.Perm (Fin n)), ∀ lam ∈ closure Γ, f (lam ∘ σ) = f lam) ∧
        ((∀ lam ∈ Γ, 0 < f lam) ∧ (∀ lam ∈ frontier Γ, f lam = 0)) ∧
        (∀ lam ∈ Γ, ∀ i : Fin n, 0 < vecPartial f lam i) ∧ ConcaveOn ℝ Γ f ∧
        (∀ μ ∈ Γ, ∃ c₀ > 0, ∀ lam ∈ Γ, f lam ≤ f μ → c₀ ≤ ∑ i : Fin n, vecPartial f lam i) :=
  Iff.rfl

/-- Symmetric part $\mathrm{symm}(M) = \frac{1}{2}(M + M^\top)$ of a real $n \times n$ matrix. -/
@[expose] def spectralSymmPart (M : Mat) : Mat := (1 / 2 : ℝ) • (M + Mᵀ)

theorem spectralSymmPart_def (M : Mat) : spectralSymmPart M = (1 / 2 : ℝ) • (M + Mᵀ) := rfl

@[simp, grind =] theorem spectralSymmPart_apply (M : Mat) (i j : Fin n) :
    spectralSymmPart M i j = (1 / 2 : ℝ) * (M i j + M j i) := by simp [spectralSymmPart_def]

theorem isHermitian_spectralSymmPart (M : Mat) : (spectralSymmPart M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j; simp [spectralSymmPart_apply, add_comm]

@[grind =] theorem spectralSymmPart_of_isHermitian {M : Mat} (hM : M.IsHermitian) :
    spectralSymmPart M = M := by
  have hsym : ∀ i j, M j i = M i j := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM i) j
  ext i j; simp [spectralSymmPart_apply, hsym i j]; ring

@[simp] theorem spectralSymmPart_of_isSymm {M : Mat} (hM : M.IsSymm) : spectralSymmPart M = M :=
  spectralSymmPart_of_isHermitian (Matrix.isHermitian_iff_isSymm.mpr hM)

@[grind =] theorem spectralSymmPart_zero : spectralSymmPart (0 : Mat) = 0 := by
  ext i j; simp [spectralSymmPart_apply]

@[simp, grind =] theorem spectralSymmPart_transpose (M : Mat) :
    spectralSymmPart Mᵀ = spectralSymmPart M := by ext i j; simp [spectralSymmPart_apply, add_comm]

@[simp, grind =] theorem spectralSymmPart_add (M N : Mat) :
    spectralSymmPart (M + N) = spectralSymmPart M + spectralSymmPart N := by
  ext i j; simp [spectralSymmPart_apply]; ring

@[simp, grind =] theorem spectralSymmPart_smul (a : ℝ) (M : Mat) :
    spectralSymmPart (a • M) = a • spectralSymmPart M := by
  ext i j; simp [spectralSymmPart_apply]; ring

/-- Spectral matrix cone $\mathcal{K}_\Gamma$. -/
@[expose] def spectralMatrixCone (Γ : Set (Fin n → ℝ)) : Set Mat :=
  {M | M.IsHermitian ∧ (isHermitian_spectralSymmPart M).eigenvalues ∈ Γ}

theorem spectralMatrixCone_def (Γ : Set (Fin n → ℝ)) : spectralMatrixCone Γ =
    {M | M.IsHermitian ∧ (isHermitian_spectralSymmPart M).eigenvalues ∈ Γ} := rfl

@[simp, grind =] theorem mem_spectralMatrixCone_iff {Γ : Set (Fin n → ℝ)} {M : Mat} :
    M ∈ spectralMatrixCone Γ ↔
      M.IsHermitian ∧ (isHermitian_spectralSymmPart M).eigenvalues ∈ Γ := Iff.rfl

private lemma spectralSymmPart_eigs_eq {M S : Mat} (hS : S.IsHermitian)
    (hMS : spectralSymmPart M = S) :
    (isHermitian_spectralSymmPart M).eigenvalues = hS.eigenvalues := by subst hMS; rfl

theorem mem_spectralMatrixCone_iff_eigenvalues {Γ : Set (Fin n → ℝ)} {M : Mat}
    (hM : M.IsHermitian) : M ∈ spectralMatrixCone Γ ↔ hM.eigenvalues ∈ Γ := by
  rw [mem_spectralMatrixCone_iff, spectralSymmPart_eigs_eq hM (spectralSymmPart_of_isHermitian hM)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hM, h⟩⟩

/-- Lifted spectral matrix operator $F_{\Gamma, f}(M) =
\widetilde{f}_\Gamma(\lambda(\mathrm{symm}(M)))$. -/
@[expose] def spectralMatrixOp (Γ : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) (M : Mat) : ℝ :=
  coneZeroExtendVec Γ f (isHermitian_spectralSymmPart M).eigenvalues

theorem spectralMatrixOp_def (Γ : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) (M : Mat) :
    spectralMatrixOp Γ f M =
      coneZeroExtendVec Γ f (isHermitian_spectralSymmPart M).eigenvalues := rfl

@[simp, grind =] theorem spectralMatrixOp_of_mem {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    {M : Mat} (hM : (isHermitian_spectralSymmPart M).eigenvalues ∈ Γ) :
    spectralMatrixOp Γ f M = f (isHermitian_spectralSymmPart M).eigenvalues :=
  coneZeroExtendVec_of_mem hM

@[simp, grind =] theorem spectralMatrixOp_of_notMem {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    {M : Mat} (hM : (isHermitian_spectralSymmPart M).eigenvalues ∉ Γ) :
    spectralMatrixOp Γ f M = 0 := coneZeroExtendVec_of_notMem hM

theorem spectralMatrixOp_eq_apply_eigenvalues {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    {M : Mat} (hM : M.IsHermitian) (hMΓ : M ∈ spectralMatrixCone Γ) :
    spectralMatrixOp Γ f M = f hM.eigenvalues := by
  rw [spectralMatrixOp_of_mem hMΓ.2,
    spectralSymmPart_eigs_eq hM (spectralSymmPart_of_isHermitian hM)]

@[simp, grind =] theorem spectralMatrixOp_spectralSymmPart (Γ : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) (M : Mat) :
    spectralMatrixOp Γ f (spectralSymmPart M) = spectralMatrixOp Γ f M := by
  rw [spectralMatrixOp_def, spectralMatrixOp_def, spectralSymmPart_eigs_eq
    (isHermitian_spectralSymmPart M)
    (spectralSymmPart_of_isHermitian (isHermitian_spectralSymmPart M))]

@[simp, grind =] theorem spectralMatrixOp_transpose (Γ : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) (M : Mat) : spectralMatrixOp Γ f Mᵀ = spectralMatrixOp Γ f M := by
  rw [← spectralMatrixOp_spectralSymmPart Γ f Mᵀ, spectralSymmPart_transpose,
    spectralMatrixOp_spectralSymmPart]

theorem coneZeroExtend_spectralMatrixOp_eq {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    {M : Mat} (hM : M.IsHermitian) :
    coneZeroExtend (spectralMatrixCone Γ) (spectralMatrixOp Γ f) M = spectralMatrixOp Γ f M := by
  by_cases hMK : M ∈ spectralMatrixCone Γ
  · exact coneZeroExtend_of_mem hMK
  · rw [coneZeroExtend_of_notMem hMK, spectralMatrixOp_of_notMem (fun h ↦ hMK ⟨hM, h⟩)]
/-! ### 4. Classical Ball Jet Spaces ($C^{1,1}$, $C^{3,1}$, $C^{3,\alpha}$) and Embeddings -/

/-- Classical $C^{1,1}(\overline{B_R(x_0)})$ regularity on closed balls. -/
@[expose] def IsC11OnClosedBall (x₀ : E) (R : ℝ) (ψ : E → ℝ) : Prop :=
  ContDiffOn ℝ 1 ψ (Metric.closedBall x₀ R) ∧ ∃ K : NNReal,
    LipschitzOnWith K (fderivWithin ℝ ψ (Metric.closedBall x₀ R)) (Metric.closedBall x₀ R)

theorem isC11OnClosedBall_def (x₀ : E) (R : ℝ) (ψ : E → ℝ) : IsC11OnClosedBall x₀ R ψ =
    (ContDiffOn ℝ 1 ψ (Metric.closedBall x₀ R) ∧ ∃ K : NNReal,
      LipschitzOnWith K (fderivWithin ℝ ψ (Metric.closedBall x₀ R)) (Metric.closedBall x₀ R)) := rfl

@[grind =] theorem isC11OnClosedBall_iff (x₀ : E) (R : ℝ) (ψ : E → ℝ) :
    IsC11OnClosedBall x₀ R ψ ↔ ContDiffOn ℝ 1 ψ (Metric.closedBall x₀ R) ∧ ∃ K : NNReal,
      LipschitzOnWith K (fderivWithin ℝ ψ (Metric.closedBall x₀ R)) (Metric.closedBall x₀ R) :=
  Iff.rfl

/-- Classical $C^{3,1}(\overline{B_R(x_0)})$ regularity on closed balls. -/
@[expose] def IsC31OnClosedBall (x₀ : E) (R : ℝ) (g : E → ℝ) : Prop :=
  ContDiffOn ℝ 3 g (Metric.closedBall x₀ R) ∧ ∃ K : NNReal,
    LipschitzOnWith K (iteratedFDerivWithin ℝ 3 g (Metric.closedBall x₀ R)) (Metric.closedBall x₀ R)

theorem isC31OnClosedBall_def (x₀ : E) (R : ℝ) (g : E → ℝ) : IsC31OnClosedBall x₀ R g =
    (ContDiffOn ℝ 3 g (Metric.closedBall x₀ R) ∧ ∃ K : NNReal, LipschitzOnWith K
      (iteratedFDerivWithin ℝ 3 g (Metric.closedBall x₀ R)) (Metric.closedBall x₀ R)) := rfl

@[grind =] theorem isC31OnClosedBall_iff (x₀ : E) (R : ℝ) (g : E → ℝ) :
    IsC31OnClosedBall x₀ R g ↔ ContDiffOn ℝ 3 g (Metric.closedBall x₀ R) ∧ ∃ K : NNReal,
      LipschitzOnWith K (iteratedFDerivWithin ℝ 3 g (Metric.closedBall x₀ R))
        (Metric.closedBall x₀ R) := Iff.rfl

/-- Boundary $C^{3,1}(\partial B_R(x_0))$ regularity via $C^{3,1}$ closed-ball extension. -/
@[expose] def IsC31OnSphere (x₀ : E) (R : ℝ) (φ : E → ℝ) : Prop :=
  ∃ g : E → ℝ, Set.EqOn g φ (Metric.sphere x₀ R) ∧ IsC31OnClosedBall x₀ R g

theorem isC31OnSphere_def (x₀ : E) (R : ℝ) (φ : E → ℝ) : IsC31OnSphere x₀ R φ =
    (∃ g : E → ℝ, Set.EqOn g φ (Metric.sphere x₀ R) ∧ IsC31OnClosedBall x₀ R g) := rfl

@[grind =] theorem isC31OnSphere_iff (x₀ : E) (R : ℝ) (φ : E → ℝ) : IsC31OnSphere x₀ R φ ↔
    ∃ g : E → ℝ, Set.EqOn g φ (Metric.sphere x₀ R) ∧ IsC31OnClosedBall x₀ R g := Iff.rfl

/-- Classical $C^{3,\alpha}(\overline{B_R(x_0)})$ regularity on closed balls. -/
@[expose] def IsC3AlphaOnClosedBall (α : NNReal) (x₀ : E) (R : ℝ) (v : E → ℝ) : Prop :=
  ContDiffOn ℝ 3 v (Metric.closedBall x₀ R) ∧ ∃ K : NNReal,
    HolderOnWith K α (iteratedFDerivWithin ℝ 3 v (Metric.closedBall x₀ R)) (Metric.closedBall x₀ R)

theorem isC3AlphaOnClosedBall_def (α : NNReal) (x₀ : E) (R : ℝ) (v : E → ℝ) :
    IsC3AlphaOnClosedBall α x₀ R v = (ContDiffOn ℝ 3 v (Metric.closedBall x₀ R) ∧ ∃ K : NNReal,
      HolderOnWith K α (iteratedFDerivWithin ℝ 3 v (Metric.closedBall x₀ R))
        (Metric.closedBall x₀ R)) := rfl

@[grind =] theorem isC3AlphaOnClosedBall_iff (α : NNReal) (x₀ : E) (R : ℝ) (v : E → ℝ) :
    IsC3AlphaOnClosedBall α x₀ R v ↔ ContDiffOn ℝ 3 v (Metric.closedBall x₀ R) ∧ ∃ K : NNReal,
      HolderOnWith K α (iteratedFDerivWithin ℝ 3 v (Metric.closedBall x₀ R))
        (Metric.closedBall x₀ R) := Iff.rfl

private lemma uniqueDiffOn_closedBall_any {x₀ : E} {R : ℝ} (hR : 0 < R) :
    UniqueDiffOn ℝ (Metric.closedBall x₀ R) :=
  uniqueDiffOn_convex (convex_closedBall x₀ R) ⟨x₀,
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self hR)⟩

/-- Unique differentiability, restriction, and embeddings for classical ball jet spaces. -/
theorem uniqueDiffOn_closedBall_of_pos (hn : 1 ≤ n) {x₀ : E} {R : ℝ} (hR : 0 < R) :
    UniqueDiffOn ℝ (Metric.closedBall x₀ R) := by
  have : Nontrivial E := ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
    simpa using congrArg (fun v : E ↦ v ⟨0, hn⟩) h⟩
  refine uniqueDiffOn_convex (convex_closedBall x₀ R) ?_
  rw [interior_closedBall']; exact ⟨x₀, Metric.mem_ball_self hR⟩

theorem IsC31OnClosedBall.isC31OnSphere {x₀ : E} {R : ℝ} {g : E → ℝ}
    (hg : IsC31OnClosedBall x₀ R g) : IsC31OnSphere x₀ R g := ⟨g, Set.eqOn_refl g _, hg⟩

theorem IsC3AlphaOnClosedBall.continuousOn {α : NNReal} {x₀ : E} {R : ℝ} {v : E → ℝ}
    (hv : IsC3AlphaOnClosedBall α x₀ R v) : ContinuousOn v (Metric.closedBall x₀ R) :=
  hv.1.continuousOn

theorem IsC3AlphaOnClosedBall.contDiffOn_ball {α : NNReal} {x₀ : E} {R : ℝ} {v : E → ℝ}
    (hv : IsC3AlphaOnClosedBall α x₀ R v) : ContDiffOn ℝ 3 v (Metric.ball x₀ R) :=
  hv.1.mono Metric.ball_subset_closedBall

theorem IsC31OnClosedBall.isC3AlphaOnClosedBall {α : NNReal} (hα : α ≤ 1) {x₀ : E} {R : ℝ}
    (hR : 0 < R) {g : E → ℝ} (hg : IsC31OnClosedBall x₀ R g) : IsC3AlphaOnClosedBall α x₀ R g := by
  obtain ⟨hcd, K, hlip⟩ := hg
  refine ⟨hcd, ((K : ℝ) * (2 * R) ^ (1 - (α : ℝ))).toNNReal, fun x hx y hy ↦ ?_⟩
  have hxy : ‖x - y‖ ≤ 2 * R := by
    have hx' : ‖x - x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hy' : ‖y - x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    linarith [show ‖x - y‖ ≤ ‖x - x₀‖ + ‖y - x₀‖ by
      simpa [dist_eq_norm, norm_sub_rev] using dist_triangle x x₀ y]
  have hrpow : ‖x - y‖ ≤ (2 * R) ^ (1 - (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) := by
    by_cases h0 : ‖x - y‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      calc ‖x - y‖ = ‖x - y‖ ^ (1 - (α : ℝ) + (α : ℝ)) := by simp [Real.rpow_one]
        _ = ‖x - y‖ ^ (1 - (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) := Real.rpow_add hpos _ _
        _ ≤ (2 * R) ^ (1 - (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hpos.le hxy (sub_nonneg.mpr (NNReal.coe_le_one.mpr hα)))
            (Real.rpow_nonneg hpos.le _)
  have hd : ‖iteratedFDerivWithin ℝ 3 g (Metric.closedBall x₀ R) x -
      iteratedFDerivWithin ℝ 3 g (Metric.closedBall x₀ R) y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using hlip.dist_le_mul x hx y hy
  have hstep : ‖iteratedFDerivWithin ℝ 3 g (Metric.closedBall x₀ R) x -
      iteratedFDerivWithin ℝ 3 g (Metric.closedBall x₀ R) y‖ ≤
      ((K : ℝ) * (2 * R) ^ (1 - (α : ℝ))) * ‖x - y‖ ^ (α : ℝ) :=
    hd.trans ((mul_le_mul_of_nonneg_left hrpow K.coe_nonneg).trans_eq (by ring))
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) α.coe_nonneg, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hstep

/-- Smoothness-to-Lipschitz embeddings $C^2(U) \subseteq C^{1,1}(\overline{B_R(x_0)})$ and
$C^4(U) \subseteq C^{3,1}(\overline{B_R(x_0)})$ ($R > 0$). -/
theorem isC11OnClosedBall_of_contDiffOn_two {x₀ : E} {R : ℝ} (hR : 0 < R) {U : Set E}
    (hU : IsOpen U) (hsub : Metric.closedBall x₀ R ⊆ U) {ψ : E → ℝ} (hψ : ContDiffOn ℝ 2 ψ U) :
    IsC11OnClosedBall x₀ R ψ := by
  have hUD : UniqueDiffOn ℝ (Metric.closedBall x₀ R) := uniqueDiffOn_closedBall_any hR
  refine ⟨(hψ.mono hsub).of_le (by norm_num), ?_⟩
  have hψ' : ContDiffOn ℝ 1 (fderiv ℝ ψ) U := hψ.fderiv_of_isOpen hU (by norm_num)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
    ((hψ'.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub)
  have heq : ∀ z ∈ Metric.closedBall x₀ R,
      fderivWithin ℝ ψ (Metric.closedBall x₀ R) z = fderiv ℝ ψ z := fun z hz ↦
    fderivWithin_eq_fderiv (hUD z hz)
      ((hψ.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by norm_num))
  refine ⟨(max M₀ 0).toNNReal, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [Real.coe_toNNReal _ (le_max_right M₀ 0), dist_eq_norm, dist_eq_norm, heq x hx, heq y hy]
  exact (convex_closedBall x₀ R).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hψ'.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt one_ne_zero)
    (fun z hz ↦ (hM₀ z hz).trans (le_max_left M₀ 0)) hy hx

theorem isC31OnClosedBall_of_contDiffOn_four {x₀ : E} {R : ℝ} (hR : 0 < R) {U : Set E}
    (hU : IsOpen U) (hsub : Metric.closedBall x₀ R ⊆ U) {φ : E → ℝ} (hφ : ContDiffOn ℝ 4 φ U) :
    IsC31OnClosedBall x₀ R φ := by
  have hUD : UniqueDiffOn ℝ (Metric.closedBall x₀ R) := uniqueDiffOn_closedBall_any hR
  refine ⟨(hφ.mono hsub).of_le (by norm_num), ?_⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
    (((hφ.continuousOn_iteratedFDerivWithin le_rfl hU.uniqueDiffOn).congr
      (fun z hz ↦ (iteratedFDerivWithin_of_isOpen 4 hU hz).symm)).mono hsub)
  have heq : ∀ z ∈ Metric.closedBall x₀ R,
      iteratedFDerivWithin ℝ 3 φ (Metric.closedBall x₀ R) z = iteratedFDeriv ℝ 3 φ z := fun z hz ↦
    iteratedFDerivWithin_eq_iteratedFDeriv hUD
      ((hφ.contDiffAt (hU.mem_nhds (hsub hz))).of_le (by norm_num)) hz
  refine ⟨(max M₀ 0).toNNReal, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [Real.coe_toNNReal _ (le_max_right M₀ 0), dist_eq_norm, dist_eq_norm, heq x hx, heq y hy]
  exact (convex_closedBall x₀ R).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hφ.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt_iteratedFDeriv
      (by norm_num))
    (fun z hz ↦ by rw [norm_fderiv_iteratedFDeriv]; exact (hM₀ z hz).trans (le_max_left M₀ 0)) hy hx

/-- Closure of $C^{1,1}(\overline{B_R(x_0)})$ ($R > 0$) under real powers $\psi^p$ when
$\psi > 0$ on $\overline{B_R(x_0)}$. -/
theorem IsC11OnClosedBall.rpow_pos {x₀ : E} {R : ℝ} (hR : 0 < R) {ψ : E → ℝ}
    (hψ : IsC11OnClosedBall x₀ R ψ) (hpos : ∀ x ∈ Metric.closedBall x₀ R, 0 < ψ x) (p : ℝ) :
    IsC11OnClosedBall x₀ R (fun x ↦ (ψ x) ^ p) := by
  set B : Set E := Metric.closedBall x₀ R
  have hUD : UniqueDiffOn ℝ B := uniqueDiffOn_closedBall_any hR
  obtain ⟨hψ_cd, K₁, hL_lip⟩ := hψ
  refine ⟨hψ_cd.rpow_const_of_ne fun x hx ↦ (hpos x hx).ne', ?_⟩
  have hdf : ∀ x ∈ B, fderivWithin ℝ (fun z ↦ (ψ z) ^ p) B x =
      (p * (ψ x) ^ (p - 1)) • fderivWithin ℝ ψ B x := fun x hx ↦
    (((hψ_cd.differentiableOn one_ne_zero x hx).hasFDerivWithinAt).rpow_const
      (Or.inl (hpos x hx).ne')).fderivWithin (hUD x hx)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hL_lip.continuousOn
  set M_L : ℝ := max M₀ 0; have hM_L_nn : 0 ≤ M_L := le_max_right M₀ 0
  have hL_bd : ∀ x ∈ B, ‖fderivWithin ℝ ψ B x‖ ≤ M_L :=
    fun x hx ↦ (hM₀ x hx).trans (le_max_left M₀ 0)
  have hψ_lip : ∀ x ∈ B, ∀ y ∈ B, |ψ x - ψ y| ≤ M_L * ‖x - y‖ := fun x hx y hy ↦ by
    simpa [Real.norm_eq_abs] using
      (convex_closedBall x₀ R).norm_image_sub_le_of_norm_fderivWithin_le
        (hψ_cd.differentiableOn one_ne_zero) hL_bd hy hx
  obtain ⟨x_lo, hx_lo, hmin⟩ := (isCompact_closedBall x₀ R).exists_isMinOn
    ⟨x₀, Metric.mem_closedBall_self hR.le⟩ hψ_cd.continuousOn
  obtain ⟨x_hi, _, hmax⟩ := (isCompact_closedBall x₀ R).exists_isMaxOn
    ⟨x₀, Metric.mem_closedBall_self hR.le⟩ hψ_cd.continuousOn
  set m_lo : ℝ := ψ x_lo; set m_hi : ℝ := ψ x_hi + 1
  have hm_lo_pos : 0 < m_lo := hpos x_lo hx_lo
  let I : Set ℝ := Set.Icc m_lo m_hi; let J : Set ℝ := Set.Ioo (m_lo / 2) (m_hi + 1)
  have hIJ : I ⊆ J := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hψ_mem_I : ∀ x ∈ B, ψ x ∈ I := fun x hx ↦
    ⟨isMinOn_iff.mp hmin x hx, (isMaxOn_iff.mp hmax x hx).trans (by dsimp [m_hi]; linarith)⟩
  let g : ℝ → ℝ := fun t ↦ p * t ^ (p - 1)
  have hg_cd : ContDiffOn ℝ 2 g J := contDiffOn_const.mul
    (contDiffOn_id.rpow_const_of_ne fun t ht ↦ ((half_pos hm_lo_pos).trans ht.1).ne')
  obtain ⟨A₀, hA₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cd.continuousOn.mono hIJ)
  set M_a : ℝ := max A₀ 0; have hM_a_nn : 0 ≤ M_a := le_max_right A₀ 0
  have ha_bd : ∀ x ∈ B, |g (ψ x)| ≤ M_a := fun x hx ↦ by
    rw [← Real.norm_eq_abs]; exact (hA₀ (ψ x) (hψ_mem_I x hx)).trans (le_max_left A₀ 0)
  obtain ⟨G₀, hG₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hg_cd.continuousOn_fderiv_of_isOpen isOpen_Ioo (by norm_num)).mono hIJ)
  set L_g : ℝ := max G₀ 0; have hL_g_nn : 0 ≤ L_g := le_max_right G₀ 0
  have hg_lip : ∀ s ∈ I, ∀ t ∈ I, |g s - g t| ≤ L_g * |s - t| := fun s hs t ht ↦ by
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact (convex_Icc m_lo m_hi).norm_image_sub_le_of_norm_fderiv_le
      (fun u hu ↦ (hg_cd.contDiffAt (isOpen_Ioo.mem_nhds (hIJ hu))).differentiableAt (by norm_num))
      (fun u hu ↦ (hG₀ u hu).trans (le_max_left G₀ 0)) ht hs
  set K_tot : ℝ := L_g * M_L * M_L + M_a * (K₁ : ℝ)
  have hK_tot_nn : 0 ≤ K_tot := by positivity
  refine ⟨K_tot.toNNReal, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [Real.coe_toNNReal K_tot hK_tot_nn, dist_eq_norm, dist_eq_norm, hdf x hx, hdf y hy]
  change ‖g (ψ x) • fderivWithin ℝ ψ B x - g (ψ y) • fderivWithin ℝ ψ B y‖ ≤ K_tot * ‖x - y‖
  have ha_diff : |g (ψ x) - g (ψ y)| ≤ L_g * M_L * ‖x - y‖ :=
    (hg_lip _ (hψ_mem_I x hx) _ (hψ_mem_I y hy)).trans
      ((mul_le_mul_of_nonneg_left (hψ_lip x hx y hy) hL_g_nn).trans_eq (by ring))
  have hL_diff : ‖fderivWithin ℝ ψ B x - fderivWithin ℝ ψ B y‖ ≤ (K₁ : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using hL_lip.dist_le_mul x hx y hy
  rw [show g (ψ x) • fderivWithin ℝ ψ B x - g (ψ y) • fderivWithin ℝ ψ B y =
    (g (ψ x) - g (ψ y)) • fderivWithin ℝ ψ B x +
      g (ψ y) • (fderivWithin ℝ ψ B x - fderivWithin ℝ ψ B y) by rw [sub_smul, smul_sub]; abel]
  exact ((norm_add_le _ _).trans_eq (by simp [norm_smul, Real.norm_eq_abs])).trans
    ((add_le_add (mul_le_mul ha_diff (hL_bd x hx) (norm_nonneg _) (by positivity))
      (mul_le_mul (ha_bd y hy) hL_diff (norm_nonneg _) hM_a_nn)).trans_eq (by dsimp [K_tot]; ring))
end
end PaperLib.PDE
