/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.HestenesStiefel
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Spectral

import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConditionBound

/-!
# Conjugate Gradient Energy Geometry, Hestenes–Stiefel Recurrence, and Convergence Rate

Symmetric positive definite (SPD) energy inner product and energy norm on `EuclideanSpace ℝ I`,
Krylov subspaces and the classical linear-system Hestenes–Stiefel Conjugate Gradient (CG)
recurrence for $A x = b$, residual orthogonality and $A$-conjugacy, Krylov polynomial energy
optimality, exact finite termination in at most $|\mathrm{spec}(A)| \le |I|$ steps, sharp
Chebyshev and exponential convergence bounds, and concrete finite-dimensional witnesses. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.NumericalAnalysis.LinearAlgebra.spdEnergyInner`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.spdEnergyNorm`: $A$-energy bilinear pairing and
  energy norm on `EuclideanSpace ℝ I`.
* `PaperLib.NumericalAnalysis.LinearAlgebra.krylovSubspace`: order-$k$ Krylov subspace
  $\mathcal{K}_k(A, r_0)$ on `EuclideanSpace ℝ I`.
* `PaperLib.NumericalAnalysis.LinearAlgebra.hsCGIterate`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.hsCGResidual`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.hsCGDir`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.hsCGAlpha`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.hsCGBeta`: Hestenes–Stiefel CG iterates, residuals,
  search directions, step lengths, and conjugation scalars.

## Main results

* `PaperLib.NumericalAnalysis.LinearAlgebra.spdEnergyInner_symm`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.spdEnergyInner_self_pos`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.abs_spdEnergyInner_le_mul_spdEnergyNorm_of_posSemidef`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.abs_spdEnergyInner_le_mul_spdEnergyNorm`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.spdEnergyNorm_add_sq_of_orthog`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.spdEnergyNorm_parallelogram`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.spdEnergyNorm_sandwich_of_eigenvalues_mem_Icc`:
  $A$-energy geometry and two-sided spectral equivalence with the Euclidean norm.
* `PaperLib.NumericalAnalysis.LinearAlgebra.hsCGIterate_succ`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.hsCGResidual_succ`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.hsCGDir_succ`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.hsCGDir_conjugate`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.hsCGResidual_orthogonal`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.span_hsCGDir_eq_krylovSubspace`: Hestenes–Stiefel
  recurrence laws, $A$-conjugacy, residual orthogonality, and Krylov span identification.
* `PaperLib.NumericalAnalysis.LinearAlgebra.hsCG_krylov_energy_isLeast`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.cg_finite_termination`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.cg_chebyshev_error_bound`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.cg_chebyshev_error_bound_condNum`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.cg_exponential_error_bound`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.cg_exponential_error_bound_condNum`: Krylov
  polynomial energy optimality, finite termination in $|\mathrm{spec}(A)| \le |I|$ steps, and
  Chebyshev/exponential convergence bounds.
* `PaperLib.NumericalAnalysis.LinearAlgebra.exists_cg_spectrum_termination_fin_three`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.exists_nondiag_spd_cg_orthogonality_fin_two`:
  concrete `Fin 3` and `Fin 2` non-vacuity and sharpness witnesses.

## References

* M. R. Hestenes and E. Stiefel, "Methods of conjugate gradients for solving linear systems",
  *J. Res. Nat. Bur. Standards* **49** (1952), no. 6, 409–436, Sections 2–6.
* A. Greenbaum, *Iterative Methods for Solving Linear Systems*, Frontiers in Applied Mathematics
  17, SIAM, Philadelphia, PA, 1997, Chapters 2–3, ISBN 978-0-89871-393-0.
* L. N. Trefethen and D. Bau III, *Numerical Linear Algebra*, SIAM, Philadelphia, PA, 1997,
  Lecture 38, ISBN 978-0-89871-361-9.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, Philadelphia, PA, 2003,
  Chapter 6, Sections 6.7 and 6.11, ISBN 978-0-89871-534-7.

## Tags

conjugate gradient, Hestenes–Stiefel, Krylov subspace, energy norm, Chebyshev rate
-/

public section

namespace PaperLib.NumericalAnalysis.LinearAlgebra

open scoped Matrix InnerProductSpace Polynomial

/-! ### 1. Energy inner product and energy norm geometry -/

section EnergyGeometry

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The $A$-energy bilinear pairing $\langle u, v \rangle_A = \langle u, A v \rangle$ on
$\ell^2(I, \mathbb{R})$. -/
noncomputable def spdEnergyInner (A : Matrix I I ℝ) (u v : EuclideanSpace ℝ I) : ℝ :=
  ⟪u, A.toEuclideanLin v⟫_ℝ

/-- The $A$-energy norm $\|v\|_A = \sqrt{\langle v, A v \rangle}$ on $\ell^2(I, \mathbb{R})$. -/
noncomputable def spdEnergyNorm (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) : ℝ :=
  A.energyNorm v

/-- Unfolding identity for `spdEnergyInner`. -/
theorem spdEnergyInner_def (A : Matrix I I ℝ) (u v : EuclideanSpace ℝ I) :
    spdEnergyInner A u v = ⟪u, A.toEuclideanLin v⟫_ℝ := by rfl

private lemma spdEnergyInner_eq_dotProduct (A : Matrix I I ℝ) (u v : EuclideanSpace ℝ I) :
    spdEnergyInner A u v = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [spdEnergyInner_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

/-- Left zero law for `spdEnergyInner`. -/
@[simp, grind =]
theorem spdEnergyInner_zero_left (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    spdEnergyInner A 0 v = 0 := by
  rw [spdEnergyInner_def, inner_zero_left]

/-- Right zero law for `spdEnergyInner`. -/
@[simp, grind =]
theorem spdEnergyInner_zero_right (A : Matrix I I ℝ) (u : EuclideanSpace ℝ I) :
    spdEnergyInner A u 0 = 0 := by
  rw [spdEnergyInner_def, map_zero, inner_zero_right]

/-- Left additivity of `spdEnergyInner`. -/
theorem spdEnergyInner_add_left (A : Matrix I I ℝ) (u₁ u₂ v : EuclideanSpace ℝ I) :
    spdEnergyInner A (u₁ + u₂) v = spdEnergyInner A u₁ v + spdEnergyInner A u₂ v := by
  rw [spdEnergyInner_def, inner_add_left, spdEnergyInner_def, spdEnergyInner_def]

/-- Right additivity of `spdEnergyInner`. -/
theorem spdEnergyInner_add_right (A : Matrix I I ℝ) (u v₁ v₂ : EuclideanSpace ℝ I) :
    spdEnergyInner A u (v₁ + v₂) = spdEnergyInner A u v₁ + spdEnergyInner A u v₂ := by
  rw [spdEnergyInner_def, map_add, inner_add_right, spdEnergyInner_def, spdEnergyInner_def]

/-- Left homogeneity of `spdEnergyInner`. -/
@[simp, grind =]
theorem spdEnergyInner_smul_left (A : Matrix I I ℝ) (c : ℝ) (u v : EuclideanSpace ℝ I) :
    spdEnergyInner A (c • u) v = c * spdEnergyInner A u v := by
  rw [spdEnergyInner_def, real_inner_smul_left, spdEnergyInner_def]

/-- Right homogeneity of `spdEnergyInner`. -/
@[simp, grind =]
theorem spdEnergyInner_smul_right (A : Matrix I I ℝ) (c : ℝ) (u v : EuclideanSpace ℝ I) :
    spdEnergyInner A u (c • v) = c * spdEnergyInner A u v := by
  rw [spdEnergyInner_def, map_smul, real_inner_smul_right, spdEnergyInner_def]

/-- Left negation law for `spdEnergyInner`. -/
@[simp, grind =]
theorem spdEnergyInner_neg_left (A : Matrix I I ℝ) (u v : EuclideanSpace ℝ I) :
    spdEnergyInner A (-u) v = -spdEnergyInner A u v := by
  rw [spdEnergyInner_def, inner_neg_left, spdEnergyInner_def]

/-- Right negation law for `spdEnergyInner`. -/
@[simp, grind =]
theorem spdEnergyInner_neg_right (A : Matrix I I ℝ) (u v : EuclideanSpace ℝ I) :
    spdEnergyInner A u (-v) = -spdEnergyInner A u v := by
  rw [spdEnergyInner_def, map_neg, inner_neg_right, spdEnergyInner_def]

/-- Symmetry of `spdEnergyInner` for real symmetric matrices $A^{\mathsf{T}} = A$. -/
theorem spdEnergyInner_symm {A : Matrix I I ℝ} (hA : A.IsSymm) (u v : EuclideanSpace ℝ I) :
    spdEnergyInner A u v = spdEnergyInner A v u := by
  rw [spdEnergyInner_eq_dotProduct, spdEnergyInner_eq_dotProduct, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]

/-- Nonnegativity of the quadratic form $\langle v, v \rangle_A \ge 0$ for $A \succeq 0$. -/
theorem spdEnergyInner_self_nonneg {A : Matrix I I ℝ} (hA : A.PosSemidef)
    (v : EuclideanSpace ℝ I) : 0 ≤ spdEnergyInner A v v := by
  rw [spdEnergyInner_eq_dotProduct]
  simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v.ofLp

/-- Strict positivity $\langle v, v \rangle_A > 0$ for $A \succ 0$ and $v \ne 0$. -/
theorem spdEnergyInner_self_pos {A : Matrix I I ℝ} (hA : A.PosDef) {v : EuclideanSpace ℝ I}
    (hv : v ≠ 0) : 0 < spdEnergyInner A v v := by
  rw [spdEnergyInner_eq_dotProduct]
  have hof : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective 2 (by simpa using h))
  simpa only [star_trivial] using hA.dotProduct_mulVec_pos hof

/-- Definiteness $\langle v, v \rangle_A = 0 \iff v = 0$ for $A \succ 0$. -/
theorem spdEnergyInner_self_eq_zero_iff {A : Matrix I I ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ I} : spdEnergyInner A v v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, spdEnergyInner_zero_left]⟩
  by_contra hv
  exact (spdEnergyInner_self_pos hA hv).ne' h

/-- Identification of `spdEnergyNorm` with `Matrix.energyNorm`. -/
theorem spdEnergyNorm_eq_energyNorm (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    spdEnergyNorm A v = A.energyNorm v := by rfl

/-- Square-root formula for `spdEnergyNorm`. -/
theorem spdEnergyNorm_def (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    spdEnergyNorm A v = Real.sqrt (spdEnergyInner A v v) := by
  rw [spdEnergyNorm_eq_energyNorm, Matrix.energyNorm_def, spdEnergyInner_def, RCLike.re_to_real]

/-- Squared energy-norm identity $\|v\|_A^2 = \langle v, v \rangle_A$ for $A \succeq 0$. -/
theorem spdEnergyNorm_sq {A : Matrix I I ℝ} (hA : A.PosSemidef) (v : EuclideanSpace ℝ I) :
    spdEnergyNorm A v ^ 2 = spdEnergyInner A v v := by
  rw [spdEnergyNorm_def, Real.sq_sqrt (spdEnergyInner_self_nonneg hA v)]

/-- Zero law for `spdEnergyNorm`. -/
@[simp, grind =]
theorem spdEnergyNorm_zero (A : Matrix I I ℝ) : spdEnergyNorm A 0 = 0 := by
  rw [spdEnergyNorm_eq_energyNorm]
  exact A.energyNorm_zero_right

/-- Nonnegativity of `spdEnergyNorm`. -/
theorem spdEnergyNorm_nonneg (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    0 ≤ spdEnergyNorm A v := by
  rw [spdEnergyNorm_eq_energyNorm]
  exact A.energyNorm_nonneg v

/-- Symmetry under negation for `spdEnergyNorm`. -/
@[simp, grind =]
theorem spdEnergyNorm_neg (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    spdEnergyNorm A (-v) = spdEnergyNorm A v := by
  rw [spdEnergyNorm_eq_energyNorm, spdEnergyNorm_eq_energyNorm]
  exact A.energyNorm_neg v

/-- Absolute homogeneity $\|c v\|_A = |c| \|v\|_A$. -/
@[simp, grind =]
theorem spdEnergyNorm_smul (A : Matrix I I ℝ) (c : ℝ) (v : EuclideanSpace ℝ I) :
    spdEnergyNorm A (c • v) = |c| * spdEnergyNorm A v := by
  rw [spdEnergyNorm_def, spdEnergyNorm_def, spdEnergyInner_smul_left, spdEnergyInner_smul_right,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Triangle inequality $\|u + v\|_A \le \|u\|_A + \|v\|_A$ for $A \succ 0$. -/
theorem spdEnergyNorm_add_le {A : Matrix I I ℝ} (hA : A.PosDef) (u v : EuclideanSpace ℝ I) :
    spdEnergyNorm A (u + v) ≤ spdEnergyNorm A u + spdEnergyNorm A v := by
  rw [spdEnergyNorm_eq_energyNorm, spdEnergyNorm_eq_energyNorm, spdEnergyNorm_eq_energyNorm]
  exact A.energyNorm_add_le hA u v

/-- Definiteness $\|v\|_A = 0 \iff v = 0$ for $A \succ 0$. -/
theorem spdEnergyNorm_eq_zero_iff {A : Matrix I I ℝ} (hA : A.PosDef) {v : EuclideanSpace ℝ I} :
    spdEnergyNorm A v = 0 ↔ v = 0 := by
  rw [spdEnergyNorm_eq_energyNorm]
  exact A.energyNorm_eq_zero_iff hA

/-- Cauchy–Schwarz inequality $|\langle u, v \rangle_A| \le \|u\|_A \|v\|_A$ for $A \succ 0$. -/
theorem abs_spdEnergyInner_le_mul_spdEnergyNorm {A : Matrix I I ℝ} (hA : A.PosDef)
    (u v : EuclideanSpace ℝ I) :
    |spdEnergyInner A u v| ≤ spdEnergyNorm A u * spdEnergyNorm A v := by
  have hsymm : A.IsSymm := hA.isHermitian.isSymm
  have hpsd := hA.posSemidef
  by_cases hv : v = 0
  · subst hv; simp
  -- Step 1: Nonnegativity of the quadratic polynomial t ↦ ‖u + t v‖_A^2.
  have hv_pos : 0 < spdEnergyInner A v v := spdEnergyInner_self_pos hA hv
  have hquad : ∀ t : ℝ, 0 ≤ spdEnergyInner A u u + 2 * t * spdEnergyInner A u v +
      t ^ 2 * spdEnergyInner A v v := fun t ↦ by
    have hnn := spdEnergyInner_self_nonneg hpsd (u + t • v)
    rw [spdEnergyInner_add_left, spdEnergyInner_add_right, spdEnergyInner_add_right,
      spdEnergyInner_smul_left, spdEnergyInner_smul_right, spdEnergyInner_smul_left,
      spdEnergyInner_smul_right, spdEnergyInner_symm hsymm v u] at hnn
    linarith
  -- Step 2: Evaluate at the minimizing scalar t = -⟨u, v⟩_A / ⟨v, v⟩_A to extract the discriminant.
  have hdisc := hquad (-spdEnergyInner A u v / spdEnergyInner A v v)
  have hsq : spdEnergyInner A u v ^ 2 ≤ spdEnergyInner A u u * spdEnergyInner A v v := by
    have hmul : 0 ≤ (spdEnergyInner A u u +
        2 * (-spdEnergyInner A u v / spdEnergyInner A v v) * spdEnergyInner A u v +
        (-spdEnergyInner A u v / spdEnergyInner A v v) ^ 2 * spdEnergyInner A v v) *
        spdEnergyInner A v v := mul_nonneg hdisc hv_pos.le
    have hsimp : (spdEnergyInner A u u +
        2 * (-spdEnergyInner A u v / spdEnergyInner A v v) * spdEnergyInner A u v +
        (-spdEnergyInner A u v / spdEnergyInner A v v) ^ 2 * spdEnergyInner A v v) *
        spdEnergyInner A v v =
        spdEnergyInner A u u * spdEnergyInner A v v - spdEnergyInner A u v ^ 2 := by
      field_simp [hv_pos.ne']
      ring
    linarith
  -- Step 3: Rewrite ⟨u, u⟩_A ⟨v, v⟩_A as (‖u‖_A ‖v‖_A)^2 and take square roots.
  have hprod : spdEnergyInner A u u * spdEnergyInner A v v =
      (spdEnergyNorm A u * spdEnergyNorm A v) ^ 2 := by
    rw [mul_pow, spdEnergyNorm_sq hpsd u, spdEnergyNorm_sq hpsd v]
  rw [hprod] at hsq
  exact abs_le_of_sq_le_sq hsq (mul_nonneg (spdEnergyNorm_nonneg A u) (spdEnergyNorm_nonneg A v))

/-- Pythagorean identity $\|u + v\|_A^2 = \|u\|_A^2 + \|v\|_A^2$ for $A$-conjugate vectors. -/
theorem spdEnergyNorm_add_sq_of_orthog {A : Matrix I I ℝ} (hA : A.PosSemidef)
    {u v : EuclideanSpace ℝ I} (huv : spdEnergyInner A u v = 0) :
    spdEnergyNorm A (u + v) ^ 2 = spdEnergyNorm A u ^ 2 + spdEnergyNorm A v ^ 2 := by
  rw [spdEnergyNorm_sq hA, spdEnergyNorm_sq hA, spdEnergyNorm_sq hA, spdEnergyInner_add_left,
    spdEnergyInner_add_right, spdEnergyInner_add_right, spdEnergyInner_symm hA.isHermitian.isSymm v,
    huv]
  ring

/-- Parallelogram law in the $A$-energy norm for $A \succeq 0$. -/
theorem spdEnergyNorm_parallelogram {A : Matrix I I ℝ} (hA : A.PosSemidef)
    (u v : EuclideanSpace ℝ I) :
    spdEnergyNorm A (u + v) ^ 2 + spdEnergyNorm A (u - v) ^ 2 =
      2 * (spdEnergyNorm A u ^ 2 + spdEnergyNorm A v ^ 2) := by
  have hsymm : A.IsSymm := hA.isHermitian.isSymm
  rw [spdEnergyNorm_sq hA, spdEnergyNorm_sq hA, spdEnergyNorm_sq hA, spdEnergyNorm_sq hA,
    sub_eq_add_neg, spdEnergyInner_add_left, spdEnergyInner_add_right, spdEnergyInner_add_right,
    spdEnergyInner_add_left, spdEnergyInner_add_right, spdEnergyInner_add_right,
    spdEnergyInner_neg_left, spdEnergyInner_neg_right, spdEnergyInner_neg_left,
    spdEnergyInner_neg_right, spdEnergyInner_symm hsymm v u]
  ring

/-- Lower spectral equivalence $\sqrt{\lambda_{\min}(A)}\,\|v\|_2 \le \|v\|_A$. -/
theorem sqrt_minEigenvalue_mul_norm_le_spdEnergyNorm [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.PosDef) (v : EuclideanSpace ℝ I) :
    Real.sqrt hA.isHermitian.minEigenvalue * ‖v‖ ≤ spdEnergyNorm A v := by
  rw [spdEnergyNorm_eq_energyNorm]
  exact hA.sqrt_minEigenvalue_mul_norm_le_energyNorm v

/-- Upper spectral equivalence $\|v\|_A \le \sqrt{\lambda_{\max}(A)}\,\|v\|_2$. -/
theorem spdEnergyNorm_le_sqrt_maxEigenvalue_mul_norm [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.PosDef) (v : EuclideanSpace ℝ I) :
    spdEnergyNorm A v ≤ Real.sqrt hA.isHermitian.maxEigenvalue * ‖v‖ := by
  rw [spdEnergyNorm_eq_energyNorm]
  exact hA.energyNorm_le_sqrt_maxEigenvalue_mul_norm v

/-- Two-sided energy-to-Euclidean norm sandwich from an eigenvalue enclosure
$\mathrm{spec}(A) \subseteq [\lambda_{\min}, \lambda_{\max}]$. -/
theorem spdEnergyNorm_sandwich_of_eigenvalues_mem_Icc {A : Matrix I I ℝ} (hA : A.PosDef)
    {lamMin lamMax : ℝ} (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    (heig : ∀ i : I, hA.isHermitian.eigenvalues i ∈ Set.Icc lamMin lamMax)
    (v : EuclideanSpace ℝ I) :
    Real.sqrt lamMin * ‖v‖ ≤ spdEnergyNorm A v ∧
      spdEnergyNorm A v ≤ Real.sqrt lamMax * ‖v‖ := by
  have hmax_nonneg : 0 ≤ lamMax := hmin.le.trans hle
  by_cases hI : Nonempty I
  · have : Nonempty I := hI
    have hlo : lamMin ≤ hA.isHermitian.minEigenvalue := by
      obtain ⟨i, hi⟩ := hA.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
      exact hi ▸ (heig i).1
    have hhi : hA.isHermitian.maxEigenvalue ≤ lamMax := by
      obtain ⟨i, hi⟩ := hA.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
      exact hi ▸ (heig i).2
    have hlo_sq : (Real.sqrt lamMin * ‖v‖) ^ 2 ≤ spdEnergyNorm A v ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hmin.le, spdEnergyNorm_eq_energyNorm]
      exact (mul_le_mul_of_nonneg_right hlo (sq_nonneg ‖v‖)).trans
        (hA.minEigenvalue_mul_norm_sq_le_energyNorm_sq v)
    have hhi_sq : spdEnergyNorm A v ^ 2 ≤ (Real.sqrt lamMax * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hmax_nonneg, spdEnergyNorm_eq_energyNorm]
      exact (hA.energyNorm_sq_le_maxEigenvalue_mul_norm_sq v).trans
        (mul_le_mul_of_nonneg_right hhi (sq_nonneg ‖v‖))
    exact ⟨le_of_sq_le_sq hlo_sq (spdEnergyNorm_nonneg A v),
      le_of_sq_le_sq hhi_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))⟩
  · have hv0 : v = 0 := by
      ext i
      exact (hI ⟨i⟩).elim
    subst hv0
    simp

end EnergyGeometry

/-! ### 2. Krylov subspaces and Hestenes–Stiefel recurrence -/

section KrylovAndHestenesStiefel

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The $k$-th Krylov subspace $\mathcal{K}_k(A, r_0) = \mathrm{span}\{r_0, A r_0, \dots,
A^{k-1} r_0\} \subseteq \ell^2(I, \mathbb{R})$. -/
noncomputable def krylovSubspace (A : Matrix I I ℝ) (r₀ : EuclideanSpace ℝ I) (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ I) :=
  Module.End.krylovSubspace A.toEuclideanLin r₀ k

/-- Unfolding identity for `krylovSubspace`. -/
theorem krylovSubspace_def (A : Matrix I I ℝ) (r₀ : EuclideanSpace ℝ I) (k : ℕ) :
    krylovSubspace A r₀ k = Module.End.krylovSubspace A.toEuclideanLin r₀ k := by rfl

/-- Zero-order Krylov subspace $\mathcal{K}_0(A, r_0) = \{0\}$. -/
@[simp, grind =]
theorem krylovSubspace_zero (A : Matrix I I ℝ) (r₀ : EuclideanSpace ℝ I) :
    krylovSubspace A r₀ 0 = ⊥ := by
  rw [krylovSubspace_def]
  exact Module.End.krylovSubspace_zero A.toEuclideanLin r₀

/-- Monotonicity of Krylov subspaces in the dimension index $k$. -/
@[gcongr]
theorem krylovSubspace_mono (A : Matrix I I ℝ) (r₀ : EuclideanSpace ℝ I) {k m : ℕ} (hkm : k ≤ m) :
    krylovSubspace A r₀ k ≤ krylovSubspace A r₀ m := by
  rw [krylovSubspace_def, krylovSubspace_def]
  exact Module.End.krylovSubspace_mono A.toEuclideanLin r₀ hkm

/-- Polynomial characterization of membership in $\mathcal{K}_k(A, r_0)$. -/
theorem mem_krylovSubspace_iff_exists_degreeLT {A : Matrix I I ℝ} {r₀ x : EuclideanSpace ℝ I}
    {k : ℕ} :
    x ∈ krylovSubspace A r₀ k ↔
      ∃ p ∈ Polynomial.degreeLT ℝ k, Polynomial.aeval A.toEuclideanLin p r₀ = x := by
  rw [krylovSubspace_def]
  exact Module.End.mem_krylovSubspace_iff_exists_degreeLT

/-- The $k$-th Hestenes–Stiefel Conjugate Gradient iterate $x_k$ for $A x = b$ from $x_0$. -/
noncomputable def hsCGIterate (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    EuclideanSpace ℝ I :=
  WithLp.toLp 2 (A.cgRun (-b.ofLp) x₀.ofLp k).y

/-- The $k$-th Hestenes–Stiefel Conjugate Gradient residual $r_k = b - A x_k$. -/
noncomputable def hsCGResidual (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    EuclideanSpace ℝ I :=
  b - A.toEuclideanLin (hsCGIterate A b x₀ k)

/-- The $k$-th Hestenes–Stiefel Conjugate Gradient search direction $p_k$. -/
noncomputable def hsCGDir (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    EuclideanSpace ℝ I :=
  WithLp.toLp 2 (A.cgRun (-b.ofLp) x₀.ofLp k).p

/-- The $k$-th Hestenes–Stiefel step length
$\alpha_k = \langle r_k, r_k \rangle / \langle p_k, p_k \rangle_A$. -/
noncomputable def hsCGAlpha (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) : ℝ :=
  ⟪hsCGResidual A b x₀ k, hsCGResidual A b x₀ k⟫_ℝ /
    spdEnergyInner A (hsCGDir A b x₀ k) (hsCGDir A b x₀ k)

/-- The $k$-th Hestenes–Stiefel conjugation parameter
$\beta_k = \langle r_{k+1}, r_{k+1} \rangle / \langle r_k, r_k \rangle$. -/
noncomputable def hsCGBeta (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) : ℝ :=
  ⟪hsCGResidual A b x₀ (k + 1), hsCGResidual A b x₀ (k + 1)⟫_ℝ /
    ⟪hsCGResidual A b x₀ k, hsCGResidual A b x₀ k⟫_ℝ

omit [DecidableEq I] in
/-- Unfolding identity for `hsCGIterate`. -/
theorem hsCGIterate_def (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    hsCGIterate A b x₀ k = WithLp.toLp 2 (A.cgRun (-b.ofLp) x₀.ofLp k).y := by rfl

/-- Unfolding identity for `hsCGResidual`. -/
theorem hsCGResidual_def (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    hsCGResidual A b x₀ k = b - A.toEuclideanLin (hsCGIterate A b x₀ k) := by rfl

omit [DecidableEq I] in
/-- Unfolding identity for `hsCGDir`. -/
theorem hsCGDir_def (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    hsCGDir A b x₀ k = WithLp.toLp 2 (A.cgRun (-b.ofLp) x₀.ofLp k).p := by rfl

/-- Unfolding identity for `hsCGAlpha`. -/
theorem hsCGAlpha_def (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    hsCGAlpha A b x₀ k =
      ⟪hsCGResidual A b x₀ k, hsCGResidual A b x₀ k⟫_ℝ /
        spdEnergyInner A (hsCGDir A b x₀ k) (hsCGDir A b x₀ k) := by rfl

/-- Unfolding identity for `hsCGBeta`. -/
theorem hsCGBeta_def (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    hsCGBeta A b x₀ k =
      ⟪hsCGResidual A b x₀ (k + 1), hsCGResidual A b x₀ (k + 1)⟫_ℝ /
        ⟪hsCGResidual A b x₀ k, hsCGResidual A b x₀ k⟫_ℝ := by rfl

private lemma cgRun_r_eq_neg_hsCGResidual (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    (A.cgRun (-b.ofLp) x₀.ofLp k).r = -(hsCGResidual A b x₀ k).ofLp := by
  rw [Matrix.cgRun_r_eq, hsCGResidual_def, hsCGIterate_def]
  ext i
  simp [Matrix.toEuclideanLin]
  ring

private lemma cgRun_cgAlpha_eq_hsCGAlpha (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    (A.cgRun (-b.ofLp) x₀.ofLp k).cgAlpha A = hsCGAlpha A b x₀ k := by
  rw [Matrix.PCGState.cgAlpha_def, hsCGAlpha_def, cgRun_r_eq_neg_hsCGResidual,
    neg_dotProduct, dotProduct_neg, neg_neg, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    spdEnergyInner_eq_dotProduct, hsCGDir_def]

private lemma cgBeta_eq_hsCGBeta (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    Matrix.cgBeta (A.cgRun (-b.ofLp) x₀.ofLp k).r (A.cgRun (-b.ofLp) x₀.ofLp (k + 1)).r =
      hsCGBeta A b x₀ k := by
  rw [Matrix.cgBeta_def, hsCGBeta_def, cgRun_r_eq_neg_hsCGResidual, cgRun_r_eq_neg_hsCGResidual,
    neg_dotProduct, dotProduct_neg, neg_neg, neg_dotProduct, dotProduct_neg, neg_neg,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial]

omit [DecidableEq I] in
/-- Initial iterate identity $x_0^{\mathrm{CG}} = x_0$. -/
@[simp, grind =]
theorem hsCGIterate_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    hsCGIterate A b x₀ 0 = x₀ := by
  rw [hsCGIterate_def, Matrix.cgRun_zero, Matrix.cgInit_def]

/-- Initial residual identity $r_0 = b - A x_0$. -/
@[simp, grind =]
theorem hsCGResidual_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    hsCGResidual A b x₀ 0 = b - A.toEuclideanLin x₀ := by
  rw [hsCGResidual_def, hsCGIterate_zero]

/-- Initial search direction identity $p_0 = r_0$. -/
@[grind =]
theorem hsCGDir_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    hsCGDir A b x₀ 0 = hsCGResidual A b x₀ 0 := by
  apply WithLp.ofLp_injective 2
  rw [hsCGDir_def, Matrix.cgRun_zero, Matrix.cgInit_def, hsCGResidual_zero]
  ext i
  simp [Matrix.toEuclideanLin]
  ring

/-- Hestenes–Stiefel iterate update $x_{k+1} = x_k + \alpha_k p_k$. -/
theorem hsCGIterate_succ (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    hsCGIterate A b x₀ (k + 1) =
      hsCGIterate A b x₀ k + hsCGAlpha A b x₀ k • hsCGDir A b x₀ k := by
  apply WithLp.ofLp_injective 2
  rw [hsCGIterate_def, hsCGIterate_def, hsCGDir_def, Matrix.cgRun_y_succ,
    cgRun_cgAlpha_eq_hsCGAlpha]
  rfl

/-- Hestenes–Stiefel residual update $r_{k+1} = r_k - \alpha_k A p_k$. -/
theorem hsCGResidual_succ (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    hsCGResidual A b x₀ (k + 1) =
      hsCGResidual A b x₀ k - hsCGAlpha A b x₀ k • A.toEuclideanLin (hsCGDir A b x₀ k) := by
  rw [hsCGResidual_def, hsCGIterate_succ, map_add, map_smul, hsCGResidual_def]
  abel

/-- Hestenes–Stiefel direction update $p_{k+1} = r_{k+1} + \beta_k p_k$. -/
theorem hsCGDir_succ (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    hsCGDir A b x₀ (k + 1) =
      hsCGResidual A b x₀ (k + 1) + hsCGBeta A b x₀ k • hsCGDir A b x₀ k := by
  apply WithLp.ofLp_injective 2
  rw [hsCGDir_def, hsCGDir_def, Matrix.cgRun_p_succ, cgBeta_eq_hsCGBeta,
    cgRun_r_eq_neg_hsCGResidual, neg_neg]
  rfl

/-- Pairwise $A$-conjugacy of Hestenes–Stiefel search directions:
$\langle p_i, p_j \rangle_A = 0$ for $i \ne j$. -/
theorem hsCGDir_conjugate {A : Matrix I I ℝ} (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ I)
    {i j : ℕ} (hij : i ≠ j) :
    spdEnergyInner A (hsCGDir A b x₀ i) (hsCGDir A b x₀ j) = 0 := by
  have hlt : ∀ m n : ℕ, m < n → spdEnergyInner A (hsCGDir A b x₀ m) (hsCGDir A b x₀ n) = 0 := by
    intro m n hmn
    rw [spdEnergyInner_eq_dotProduct, hsCGDir_def, hsCGDir_def]
    have h := (Matrix.pcgRun_orthog hA Matrix.PosDef.one (-b.ofLp) x₀.ofLp n).2.1 m n hmn le_rfl
    simpa only [Matrix.pcgRun_one] using h
  rcases lt_trichotomy i j with h | rfl | h
  · exact hlt i j h
  · exact absurd rfl hij
  · rw [spdEnergyInner_symm hA.isHermitian.isSymm]
    exact hlt j i h

/-- Pairwise Euclidean orthogonality of Hestenes–Stiefel residuals:
$\langle r_i, r_j \rangle = 0$ for $i \ne j$. -/
theorem hsCGResidual_orthogonal {A : Matrix I I ℝ} (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ I)
    {i j : ℕ} (hij : i ≠ j) :
    ⟪hsCGResidual A b x₀ i, hsCGResidual A b x₀ j⟫_ℝ = 0 := by
  have hlt : ∀ m n : ℕ, m < n → ⟪hsCGResidual A b x₀ m, hsCGResidual A b x₀ n⟫_ℝ = 0 := by
    intro m n hmn
    have h := (Matrix.pcgRun_orthog hA Matrix.PosDef.one (-b.ofLp) x₀.ofLp n).1 m n hmn le_rfl
    rw [Matrix.pcgRun_one, Matrix.pcgRun_one, Matrix.one_mulVec, cgRun_r_eq_neg_hsCGResidual,
      cgRun_r_eq_neg_hsCGResidual, neg_dotProduct, dotProduct_neg, neg_neg] at h
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    exact h
  rcases lt_trichotomy i j with h | rfl | h
  · exact hlt i j h
  · exact absurd rfl hij
  · rw [real_inner_comm]
    exact hlt j i h

/-- Span equality between the first $k$ Hestenes–Stiefel search directions and the $k$-th
Krylov subspace $\mathcal{K}_k(A, b - A x_0)$. -/
theorem span_hsCGDir_eq_krylovSubspace {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    Submodule.span ℝ ((fun j ↦ hsCGDir A b x₀ j) '' Set.Iio k) =
      krylovSubspace A (b - A.toEuclideanLin x₀) k := by
  let e : (I → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ I := (EuclideanSpace.equiv I ℝ).symm
  -- Step 1: Transport the coordinate-space span identity along `e : (I → ℝ) ≃ₗ[ℝ] ℓ²(I, ℝ)`.
  have hcg := Matrix.span_cgRun_p_eq_krylovSubspace hA (-b.ofLp) x₀.ofLp k
  have hmap := congrArg (Submodule.map e.toLinearMap) hcg
  have hlhs : Submodule.map e.toLinearMap
      (Submodule.span ℝ ((fun j ↦ (A.cgRun (-b.ofLp) x₀.ofLp j).p) '' Set.Iio k)) =
      Submodule.span ℝ ((fun j ↦ hsCGDir A b x₀ j) '' Set.Iio k) := by
    rw [Submodule.map_span, ← Set.image_comp]
    rfl
  -- Step 2: Intertwine Krylov powers of `A.mulVecLin` on `(A.cgInit (-b) x₀).r = -r₀` with `A`.
  have hr₀ : e (A.cgInit (-b.ofLp) x₀.ofLp).r = -(b - A.toEuclideanLin x₀) := by
    apply WithLp.ofLp_injective 2
    rw [Matrix.cgInit_def]
    ext i
    simp [e, Matrix.toEuclideanLin]
    ring
  have hpow : ∀ j : ℕ, e ((A.mulVecLin ^ j) (A.cgInit (-b.ofLp) x₀.ofLp).r) =
      -((A.toEuclideanLin ^ j) (b - A.toEuclideanLin x₀)) := by
    intro j
    induction j with
    | zero =>
      simpa only [pow_zero, Module.End.one_eq_id, LinearMap.id_apply] using hr₀
    | succ j ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      have hcomm : ∀ v : I → ℝ, e (A.mulVecLin v) = A.toEuclideanLin (e v) := fun v ↦ rfl
      rw [hcomm, ih, map_neg]
  -- Step 3: Negation preserves the Krylov span, identifying the RHS with `krylovSubspace`.
  have hrhs : Submodule.map e.toLinearMap
      (Module.End.krylovSubspace A.mulVecLin (A.cgInit (-b.ofLp) x₀.ofLp).r k) =
      krylovSubspace A (b - A.toEuclideanLin x₀) k := by
    rw [Module.End.krylovSubspace_def, krylovSubspace_def, Module.End.krylovSubspace_def,
      Submodule.map_span]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      change e ((A.mulVecLin ^ j) (A.cgInit (-b.ofLp) x₀.ofLp).r) ∈ _
      rw [hpow j]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rintro _ ⟨j, hj, rfl⟩
      have hmem : -((A.toEuclideanLin ^ j) (b - A.toEuclideanLin x₀)) ∈
          Submodule.span ℝ (e.toLinearMap ''
            ((fun j : ℕ ↦ (A.mulVecLin ^ j) (A.cgInit (-b.ofLp) x₀.ofLp).r) '' Set.Iio k)) := by
        rw [← hpow j]
        exact Submodule.subset_span ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      have hneg := Submodule.neg_mem _ hmem
      rwa [neg_neg] at hneg
  rw [← hlhs, hmap, hrhs]

end KrylovAndHestenesStiefel

/-! ### 3. Optimality, finite termination, and convergence rates -/

section OptimalityTerminationAndRate

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Exact identification of the Hestenes–Stiefel iterate `hsCGIterate` with the variational
Krylov iterate `Matrix.cgIterate` for $A \succ 0$. -/
theorem hsCGIterate_eq_cgIterate {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    hsCGIterate A b x₀ k = A.cgIterate b x₀ k := by
  rw [hsCGIterate_def, Matrix.toLp_cgRun_y_eq_cgIterate hA (-b.ofLp) x₀.ofLp k, neg_neg]

/-- Krylov subspace membership $x_k - x_0 \in \mathcal{K}_k(A, b - A x_0)$ for $A \succ 0$. -/
theorem hsCGIterate_sub_mem_krylovSubspace {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    hsCGIterate A b x₀ k - x₀ ∈ krylovSubspace A (b - A.toEuclideanLin x₀) k := by
  rw [hsCGIterate_eq_cgIterate hA, krylovSubspace_def]
  exact A.cgIterate_sub_mem_krylovSubspace hA b x₀ k

/-- **Krylov polynomial energy optimality** of Hestenes–Stiefel Conjugate Gradients:
$\|x_k - x_\star\|_A = \min_{p \in \mathcal{P}_k,\, p(0) = 1} \|p(A)(x_0 - x_\star)\|_A$. -/
theorem hsCG_krylov_energy_isLeast {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    IsLeast ((fun p : ℝ[X] ↦ spdEnergyNorm A ((Polynomial.aeval A.toEuclideanLin p)
      (x₀ - x_star))) '' Polynomial.residualPolySet ℝ k)
      (spdEnergyNorm A (hsCGIterate A b x₀ k - x_star)) := by
  intro x_star
  rw [hsCGIterate_eq_cgIterate hA]
  simpa only [spdEnergyNorm_eq_energyNorm] using A.isLeast_energyNorm_cgIterate_sub hA b x₀ k

/-- Infimum formulation of Krylov polynomial energy optimality for `hsCGIterate`. -/
theorem hsCG_krylov_energy_eq_sInf {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    spdEnergyNorm A (hsCGIterate A b x₀ k - x_star) =
      sInf ((fun p : ℝ[X] ↦ spdEnergyNorm A ((Polynomial.aeval A.toEuclideanLin p)
        (x₀ - x_star))) '' Polynomial.residualPolySet ℝ k) :=
  (hsCG_krylov_energy_isLeast hA b x₀ k).csInf_eq.symm

/-- The number of distinct eigenvalues of $A \succ 0$ is bounded by $|I|$. -/
theorem spectrumFinset_card_le_card {A : Matrix I I ℝ} (hA : A.PosDef) :
    hA.isHermitian.spectrumFinset.card ≤ Fintype.card I := by
  rw [hA.isHermitian.spectrumFinset_def]
  exact Finset.card_image_le.trans (by simp)

private lemma toEuclideanLin_inv_cancel {A : Matrix I I ℝ} (hA : IsUnit A)
    (v : EuclideanSpace ℝ I) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  apply WithLp.ofLp_injective 2
  change A *ᵥ (A⁻¹ *ᵥ v.ofLp) = v.ofLp
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]

/-- **Exact finite termination of Conjugate Gradients in at most $|\mathrm{spec}(A)| \le |I|$
steps**: constructing the annihilating residual polynomial
$p(t) = \prod_{\mu \in \mathrm{spec}(A)} (1 - \mu^{-1} t)$ of degree $|\mathrm{spec}(A)| \le k$
forces $x_k = A^{-1} b$ and $r_k = 0$. -/
theorem cg_finite_termination {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) :
    hA.isHermitian.spectrumFinset.card ≤ Fintype.card I ∧
      ∀ k : ℕ, hA.isHermitian.spectrumFinset.card ≤ k →
        hsCGIterate A b x₀ k = A⁻¹.toEuclideanLin b ∧ hsCGResidual A b x₀ k = 0 := by
  refine ⟨spectrumFinset_card_le_card hA, fun k hk ↦ ?_⟩
  -- Step 1: Build the annihilating residual polynomial `p` of degree `≤ k` with `p(0) = 1`.
  let S : Finset ℝ := hA.isHermitian.spectrumFinset
  let p : ℝ[X] := ∏ μ ∈ S, (1 - Polynomial.C μ⁻¹ * Polynomial.X)
  have hp_natDeg : p.natDegree ≤ S.card := by
    refine (Polynomial.natDegree_prod_le S _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ 1) fun μ _ ↦ ?_).trans (by simp)
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  have hp_deg : p.degree ≤ (k : ℕ) :=
    Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (hp_natDeg.trans hk))
  have hp_eval_zero : p.eval 0 = 1 := by
    simp only [p, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, sub_zero,
      Finset.prod_const_one]
  have hp_mem : p ∈ Polynomial.residualPolySet ℝ k :=
    Polynomial.mem_residualPolySet_iff.mpr ⟨Polynomial.mem_degreeLE.mpr hp_deg, hp_eval_zero⟩
  -- Step 2: Show `p` vanishes on every eigenvalue in `S`, so `p(A) (x₀ - x_star) = 0`.
  have hp_eval_spec : ∀ μ ∈ S, p.eval μ = 0 := by
    intro μ hμ
    obtain ⟨i, hi⟩ := (hA.isHermitian.mem_spectrumFinset_iff μ).mp hμ
    have hμ_ne : μ ≠ 0 := by
      rw [← hi]
      exact (hA.eigenvalues_pos i).ne'
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero hμ ?_
    simp [inv_mul_cancel₀ hμ_ne]
  let x_star : EuclideanSpace ℝ I := A⁻¹.toEuclideanLin b
  have hann : Polynomial.aeval A.toEuclideanLin p (x₀ - x_star) = 0 := by
    rw [hA.isHermitian.aeval_toEuclideanLin_eq_sum_eigenProjection]
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    rw [hp_eval_spec μ hμ, zero_smul]
  -- Step 3: Combine Krylov optimality with definiteness of `‖·‖_A` to conclude `x_k = x_star`.
  have hle : spdEnergyNorm A (hsCGIterate A b x₀ k - x_star) ≤ 0 := by
    have hmin := (hsCG_krylov_energy_isLeast hA b x₀ k).2 ⟨p, hp_mem, rfl⟩
    change spdEnergyNorm A (hsCGIterate A b x₀ k - x_star) ≤
      spdEnergyNorm A (Polynomial.aeval A.toEuclideanLin p (x₀ - x_star)) at hmin
    rwa [hann, spdEnergyNorm_zero] at hmin
  have hzero : spdEnergyNorm A (hsCGIterate A b x₀ k - x_star) = 0 :=
    le_antisymm hle (spdEnergyNorm_nonneg A _)
  have hx : hsCGIterate A b x₀ k = x_star :=
    sub_eq_zero.mp ((spdEnergyNorm_eq_zero_iff hA).mp hzero)
  refine ⟨hx, ?_⟩
  rw [hsCGResidual_def, hx, toEuclideanLin_inv_cancel hA.isUnit, sub_self]

/-- Finite termination of Hestenes–Stiefel Conjugate Gradients in at most $|I|$ steps. -/
theorem cg_finite_termination_of_card_le {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) {k : ℕ} (hk : Fintype.card I ≤ k) :
    hsCGIterate A b x₀ k = A⁻¹.toEuclideanLin b ∧ hsCGResidual A b x₀ k = 0 :=
  (cg_finite_termination hA b x₀).2 k ((spectrumFinset_card_le_card hA).trans hk)

/-- **Sharp Chebyshev convergence bound** for Hestenes–Stiefel Conjugate Gradients on an
eigenvalue enclosure $[\lambda_{\min}, \lambda_{\max}] \subset (0, \infty)$ with
$\kappa = \lambda_{\max} / \lambda_{\min}$. -/
theorem cg_chebyshev_error_bound {A : Matrix I I ℝ} (hA : A.PosDef) {lamMin lamMax : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    (heig : ∀ i : I, hA.isHermitian.eigenvalues i ∈ Set.Icc lamMin lamMax)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    let κ := lamMax / lamMin
    spdEnergyNorm A (hsCGIterate A b x₀ k - x_star) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * spdEnergyNorm A (x₀ - x_star) := by
  intro x_star κ
  rw [hsCGIterate_eq_cgIterate hA, spdEnergyNorm_eq_energyNorm, spdEnergyNorm_eq_energyNorm]
  exact A.energyNorm_cgIterate_sub_le_chebyshev hA hmin hle heig b x₀ k

/-- **Spectral condition-number Chebyshev convergence bound** for Hestenes–Stiefel Conjugate
Gradients with $\kappa = \kappa_2(A) = \lambda_{\max}(A) / \lambda_{\min}(A)$. -/
theorem cg_chebyshev_error_bound_condNum [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    spdEnergyNorm A (hsCGIterate A b x₀ k - x_star) ≤
      2 * ((Real.sqrt A.l2CondNumber - 1) / (Real.sqrt A.l2CondNumber + 1)) ^ k *
        spdEnergyNorm A (x₀ - x_star) := by
  intro x_star
  rw [hsCGIterate_eq_cgIterate hA, spdEnergyNorm_eq_energyNorm, spdEnergyNorm_eq_energyNorm]
  exact A.energyNorm_cgIterate_sub_le_l2CondNumber hA b x₀ k

private lemma cg_chebyshev_to_exponential {A : Matrix I I ℝ} {κ : ℝ} (hκ_ge : 1 ≤ κ)
    {x y : EuclideanSpace ℝ I} (k : ℕ)
    (hcheb : spdEnergyNorm A x ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * spdEnergyNorm A y) :
    spdEnergyNorm A x ≤ 2 * Real.exp (-2 * (k : ℝ) / Real.sqrt κ) * spdEnergyNorm A y := by
  have hsqrt : 1 ≤ Real.sqrt κ := by
    rw [Real.le_sqrt zero_le_one (zero_le_one.trans hκ_ge), one_pow]
    exact hκ_ge
  have hexp : ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k ≤
      Real.exp (-2 * (k : ℝ) / Real.sqrt κ) := by
    have h := Real.sub_one_div_add_one_pow_le_exp hsqrt k
    rwa [show -(2 * (k : ℝ)) = -2 * (k : ℝ) by ring] at h
  exact hcheb.trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp zero_le_two) (spdEnergyNorm_nonneg A y)

/-- **Exponential convergence bound** for Hestenes–Stiefel Conjugate Gradients on an eigenvalue
enclosure $[\lambda_{\min}, \lambda_{\max}] \subset (0, \infty)$ with
$\kappa = \lambda_{\max} / \lambda_{\min}$. -/
theorem cg_exponential_error_bound {A : Matrix I I ℝ} (hA : A.PosDef) {lamMin lamMax : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    (heig : ∀ i : I, hA.isHermitian.eigenvalues i ∈ Set.Icc lamMin lamMax)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    let κ := lamMax / lamMin
    spdEnergyNorm A (hsCGIterate A b x₀ k - x_star) ≤
      2 * Real.exp (-2 * (k : ℝ) / Real.sqrt κ) * spdEnergyNorm A (x₀ - x_star) :=
  cg_chebyshev_to_exponential ((one_le_div hmin).mpr hle) k
    (cg_chebyshev_error_bound hA hmin hle heig b x₀ k)

/-- **Spectral condition-number exponential convergence bound** for Hestenes–Stiefel Conjugate
Gradients with $\kappa = \kappa_2(A)$. -/
theorem cg_exponential_error_bound_condNum [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    spdEnergyNorm A (hsCGIterate A b x₀ k - x_star) ≤
      2 * Real.exp (-2 * (k : ℝ) / Real.sqrt A.l2CondNumber) *
        spdEnergyNorm A (x₀ - x_star) :=
  cg_chebyshev_to_exponential hA.one_le_l2CondNumber k
    (cg_chebyshev_error_bound_condNum hA b x₀ k)

end OptimalityTerminationAndRate

/-! ### 4. Concrete finite-dimensional non-vacuity and sharpness witnesses -/

section Witnesses

private lemma mem_spectrumFinset_of_eigenvector {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) {μ : ℝ} {u : EuclideanSpace ℝ I}
    (hu : u ≠ 0) (heig : A.toEuclideanLin u = μ • u) :
    μ ∈ hA.spectrumFinset := by
  by_contra hnot
  have hproj_zero : ∀ ν ∈ hA.spectrumFinset, hA.eigenProjection ν u = 0 := by
    intro ν hν
    have hne : μ ≠ ν := fun h ↦ hnot (h ▸ hν)
    have h1 : ⟪hA.eigenProjection ν u, A.toEuclideanLin u⟫_ℝ =
        μ * ⟪hA.eigenProjection ν u, u⟫_ℝ := by
      rw [heig, real_inner_smul_right]
    have h2 : ⟪hA.eigenProjection ν u, A.toEuclideanLin u⟫_ℝ =
        ν * ⟪hA.eigenProjection ν u, u⟫_ℝ := by
      have hsym : ⟪hA.eigenProjection ν u, A.toEuclideanLin u⟫_ℝ =
          ⟪A.toEuclideanLin (hA.eigenProjection ν u), u⟫_ℝ := by
        simpa only [spdEnergyInner_def, real_inner_comm] using
          spdEnergyInner_symm hA.isSymm (hA.eigenProjection ν u) u
      rw [hsym, hA.toEuclideanLin_eigenProjection, real_inner_smul_left]
    have hinner : ⟪hA.eigenProjection ν u, u⟫_ℝ = 0 := by
      have hmul : (μ - ν) * ⟪hA.eigenProjection ν u, u⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
    rw [hA.inner_eigenProjection_left, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
      norm_eq_zero] at hinner
    exact hinner
  have hu0 : u = 0 := by
    rw [← hA.sum_eigenProjection u]
    exact Finset.sum_eq_zero hproj_zero
  exact hu hu0

private lemma mem_spectrumFinset_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℝ) (hA : (Matrix.diagonal d).IsHermitian) (i : I) :
    d i ∈ hA.spectrumFinset := by
  refine mem_spectrumFinset_of_eigenvector hA (u := EuclideanSpace.single i (1 : ℝ)) ?_ ?_
  · intro h0
    have hi := congrFun (congrArg WithLp.ofLp h0) i
    simp [EuclideanSpace.single] at hi
  · apply WithLp.ofLp_injective 2
    ext j
    by_cases hij : j = i <;>
      simp [Matrix.toEuclideanLin, Matrix.mulVec_diagonal, EuclideanSpace.single, hij]

/-- Concrete $3 \times 3$ SPD witness $A = \mathrm{diag}(4, 1, 1)$ with repeated eigenvalue
($|\mathrm{spec}(A)| = 2 < 3$): Hestenes–Stiefel CG does not terminate at $k = 1$ yet attains the
exact solution at $k = 2 = |\mathrm{spec}(A)|$. -/
theorem exists_cg_spectrum_termination_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 3)) (hA : A.PosDef),
      A = Matrix.diagonal ![4, 1, 1] ∧
      hA.isHermitian.spectrumFinset.card = 2 ∧
      hsCGIterate A b 0 1 ≠ A⁻¹.toEuclideanLin b ∧
      hsCGIterate A b 0 2 = A⁻¹.toEuclideanLin b := by
  let d : Fin 3 → ℝ := ![4, 1, 1]
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
  have hA : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by
    fin_cases i <;> norm_num [d]
  -- Step 1: Identify `spectrumFinset` of `diag(4, 1, 1)` as `{4, 1}` of cardinality `2`.
  have hspec : hA.isHermitian.spectrumFinset = {4, 1} := by
    refine Finset.ext fun μ ↦ ⟨fun hμ ↦ ?_, fun hμ ↦ ?_⟩
    · obtain ⟨i, hi⟩ := (hA.isHermitian.mem_spectrumFinset_iff μ).mp hμ
      let v : EuclideanSpace ℝ (Fin 3) := hA.isHermitian.eigenvectorBasis i
      have hv_ne : v ≠ 0 := by
        intro h0
        have h1 : ‖v‖ = 1 := hA.isHermitian.eigenvectorBasis.orthonormal.1 i
        rw [h0, norm_zero] at h1
        norm_num at h1
      have hne_coord : ∃ j : Fin 3, v.ofLp j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv_ne (WithLp.ofLp_injective 2 (funext hall))
      obtain ⟨j, hj⟩ := hne_coord
      have hev : A *ᵥ v.ofLp = μ • v.ofLp := by
        rw [← hi]
        exact hA.isHermitian.mulVec_eigenvectorBasis i
      have hj_eq : d j * v.ofLp j = μ * v.ofLp j := by
        have h := congrFun hev j
        simpa [A, Matrix.mulVec_diagonal] using h
      have hμ_eq : μ = d j := mul_right_cancel₀ hj hj_eq.symm
      fin_cases j <;> simp [hμ_eq, d]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hμ
      rcases hμ with rfl | rfl
      · simpa [d] using mem_spectrumFinset_diagonal d hA.isHermitian 0
      · simpa [d] using mem_spectrumFinset_diagonal d hA.isHermitian 1
  have hcard : hA.isHermitian.spectrumFinset.card = 2 := by
    rw [hspec]
    norm_num
  -- Step 2: Termination at `k = 2` follows from `cg_finite_termination`.
  have hterm2 : hsCGIterate A b 0 2 = A⁻¹.toEuclideanLin b :=
    ((cg_finite_termination hA b 0).2 2 (by omega)).1
  -- Step 3: Direct computation at `k = 0` shows `r₁` has nonzero first coordinate.
  have hne1 : hsCGIterate A b 0 1 ≠ A⁻¹.toEuclideanLin b := by
    intro heq
    have hres1 : hsCGResidual A b 0 1 = 0 := by
      rw [hsCGResidual_def, heq, toEuclideanLin_inv_cancel hA.isUnit, sub_self]
    have hα0 : hsCGAlpha A b 0 0 = 2 / 5 := by
      rw [hsCGAlpha_def, hsCGDir_zero, hsCGResidual_zero, map_zero, sub_zero,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, spdEnergyInner_eq_dotProduct]
      simp [A, d, b, dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal]
      norm_num
    have hcoord := congrFun (congrArg WithLp.ofLp hres1) 0
    rw [hsCGResidual_succ, hsCGDir_zero, hsCGResidual_zero, map_zero, sub_zero, hα0] at hcoord
    simp [A, d, b, Matrix.toEuclideanLin, Matrix.mulVec_diagonal] at hcoord
    norm_num at hcoord
  exact ⟨A, b, hA, rfl, hcard, hne1, hterm2⟩

/-- Concrete non-diagonal $2 \times 2$ SPD witness $A = \bigl[\begin{smallmatrix} 2 & 1 \\
1 & 2 \end{smallmatrix}\bigr]$ with $b = (1, 0)^{\mathsf{T}}$ and $x_0 = 0$: nonzero $r_0, r_1$
are Euclidean-orthogonal, nonzero $p_0, p_1$ are $A$-conjugate, and CG terminates at $k = 2$. -/
theorem exists_nondiag_spd_cg_orthogonality_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      A.PosDef ∧
      A ≠ Matrix.diagonal (fun i ↦ A i i) ∧
      hsCGDir A b 0 0 ≠ 0 ∧
      hsCGDir A b 0 1 ≠ 0 ∧
      spdEnergyInner A (hsCGDir A b 0 0) (hsCGDir A b 0 1) = 0 ∧
      hsCGResidual A b 0 0 ≠ 0 ∧
      hsCGResidual A b 0 1 ≠ 0 ∧
      ⟪hsCGResidual A b 0 0, hsCGResidual A b 0 1⟫_ℝ = 0 ∧
      hsCGIterate A b 0 2 = A⁻¹.toEuclideanLin b ∧
      hsCGResidual A b 0 2 = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  -- Step 1: Verify positive definiteness and non-diagonality of `A`.
  have hA : A.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A], fun x hx ↦ by
    have hquad : star x ⬝ᵥ (A *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    rcases hne with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]⟩
  have hnondiag : A ≠ Matrix.diagonal (fun i ↦ A i i) := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [A] at h01
  -- Step 2: Evaluate `r₀`, `p₀`, `α₀`, `r₁`, `β₀`, `p₁` explicitly to show nonvanishing.
  have hr0_ne : hsCGResidual A b 0 0 ≠ 0 := by
    intro h0
    have hc := congrFun (congrArg WithLp.ofLp h0) 0
    simp [b] at hc
  have hp0_ne : hsCGDir A b 0 0 ≠ 0 := by
    rwa [hsCGDir_zero]
  have hα0 : hsCGAlpha A b 0 0 = 1 / 2 := by
    rw [hsCGAlpha_def, hsCGDir_zero, hsCGResidual_zero, map_zero, sub_zero,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, spdEnergyInner_eq_dotProduct]
    simp [A, b, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hr1_val : (hsCGResidual A b 0 1).ofLp 1 = -(1 / 2) := by
    rw [hsCGResidual_succ, hsCGDir_zero, hsCGResidual_zero, map_zero, sub_zero, hα0]
    simp [A, b, Matrix.toEuclideanLin]
  have hr1_ne : hsCGResidual A b 0 1 ≠ 0 := by
    intro h0
    have hc := congrFun (congrArg WithLp.ofLp h0) 1
    rw [hr1_val] at hc
    norm_num at hc
  have hβ0 : hsCGBeta A b 0 0 = 1 / 4 := by
    rw [hsCGBeta_def, hsCGResidual_succ, hsCGDir_zero, hsCGResidual_zero, map_zero, sub_zero, hα0,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial]
    simp [A, b, dotProduct, Matrix.toEuclideanLin, Fin.sum_univ_two]
    norm_num
  have hp1_ne : hsCGDir A b 0 1 ≠ 0 := by
    intro h0
    have hc := congrFun (congrArg WithLp.ofLp h0) 1
    rw [hsCGDir_succ, hβ0, hsCGDir_zero, hsCGResidual_zero, map_zero, sub_zero] at hc
    change (hsCGResidual A b 0 1).ofLp 1 + (1 / 4 : ℝ) * b.ofLp 1 = 0 at hc
    rw [hr1_val] at hc
    simp [b] at hc
  -- Step 3: Conclude conjugacy, orthogonality, and exact termination at `k = 2`.
  have hconj : spdEnergyInner A (hsCGDir A b 0 0) (hsCGDir A b 0 1) = 0 :=
    hsCGDir_conjugate hA b 0 Nat.zero_ne_one
  have horth : ⟪hsCGResidual A b 0 0, hsCGResidual A b 0 1⟫_ℝ = 0 :=
    hsCGResidual_orthogonal hA b 0 Nat.zero_ne_one
  have hterm : hsCGIterate A b 0 2 = A⁻¹.toEuclideanLin b ∧ hsCGResidual A b 0 2 = 0 :=
    cg_finite_termination_of_card_le hA b 0 (by simp)
  exact ⟨A, b, hA, hnondiag, hp0_ne, hp1_ne, hconj, hr0_ne, hr1_ne, horth, hterm.1, hterm.2⟩

end Witnesses

end PaperLib.NumericalAnalysis.LinearAlgebra
