/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.Analysis.Matrix.DetHyperbolaProjection

import PaperLib.Analysis.CalculusOfVariations.ShapeDerivative
import PaperLib.Analysis.EllipticBoundarySystems.KornElasticity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Isotropic Lam\'e and Newtonian Viscous Stress Algebra and $H^1_0$ Coercivity

This module develops the finite-dimensional tensor algebra and $H^1_0(\Omega; \mathbb{R}^d)$
variational coercivity theory for isotropic Lam\'e and Newtonian viscous stress tensors, proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Generalized isotropic Lam\'e viscous stress algebra**: defines
   `PaperLib.FluidMechanics.lameViscousStress`
   $\sigma_{\mu,\lambda}(A) = \mu(A + A^{\mathsf{T}}) + \lambda\,\mathrm{tr}(A)\,I_d$ for
   arbitrary shear and second-viscosity parameters $\mu, \lambda \in \mathbb{R}$, proves the exact
   Frobenius dissipation identity and trace-free orthogonal decomposition for $d \ge 1$, and
   establishes the thermodynamic characterization
   (`frobInner_lameViscousStress_symmPart_nonneg_iff`) for $d \ge 2$ that pointwise dissipation
   nonnegativity holds iff $\mu \ge 0$ and $2\mu + d\lambda \ge 0$.
2. **Dimension-canonical deviatoric and compressible viscous stress**: defines the trace-free
   deviatoric stress `PaperLib.FluidMechanics.deviatoricStress` ($\lambda = -2/d$) and full
   compressible viscous stress `PaperLib.FluidMechanics.compressibleViscousStress` with shear
   viscosity $\mu$ and bulk viscosity $\eta$, together with trace vanishing and dissipation bounds.
3. **Three-dimensional Stokes-calibrated specialization**: specializes to
   `PaperLib.FluidMechanics.newtonDeviatoricStress3D` ($\lambda = -2/3$) and
   `PaperLib.FluidMechanics.newtonViscousStress3D`, proving agreement with the dimension-canonical
   tensors at $d = 3$, pointwise dissipation nonnegativity for $d \in \{2, 3\}$, and the explicit
   $d = 4$ identity-matrix counterexample $-8/3 < 0$.
4. **Generalized $H^1_0$ energy identity and coercivity**: combines Korn's first identity on
   $H^1_0(\Omega; \mathbb{R}^d)$ with the vector Dirichlet Poincar\'e inequality and the weak
   Jacobian matrix `PaperLib.FluidMechanics.sobolevGradMatrix` to prove the exact integral energy
   identity and $H^1_0$ coercivity whenever $\mu > 0$ and $\mu + \lambda \ge 0$, with corollaries
   for the dimension-canonical deviatoric/compressible tensors ($d \ge 2$) and the 3D Stokes
   tensor (all $d$).

## Main definitions

* `PaperLib.FluidMechanics.lameViscousStress`: generalized isotropic Lam\'e viscous stress tensor.
* `PaperLib.FluidMechanics.deviatoricStress`: dimension-canonical trace-free deviatoric stress.
* `PaperLib.FluidMechanics.compressibleViscousStress`: compressible Newtonian viscous stress.
* `PaperLib.FluidMechanics.newtonDeviatoricStress3D`,
  `PaperLib.FluidMechanics.newtonViscousStress3D`: 3D Stokes-calibrated viscous stress tensors.
* `PaperLib.FluidMechanics.sobolevGradMatrix`: pointwise weak Jacobian matrix of $u \in H^1_0$.

## Main results

* `PaperLib.FluidMechanics.frobInner_lameViscousStress_symmPart_traceFree_eq`,
  `PaperLib.FluidMechanics.frobInner_lameViscousStress_symmPart_nonneg_iff`
* `PaperLib.FluidMechanics.trace_deviatoricStress`,
  `PaperLib.FluidMechanics.frobInner_deviatoricStress_symmPart_nonneg`,
  `PaperLib.FluidMechanics.frobInner_compressibleViscousStress_symmPart_nonneg`
* `PaperLib.FluidMechanics.frobInner_newtonDeviatoricStress3D_symmPart_nonneg`,
  `PaperLib.FluidMechanics.frobInner_newtonDeviatoricStress3D_symmPart_one_four_neg`
* `PaperLib.FluidMechanics.lameViscousEnergy_H10_eq`,
  `PaperLib.FluidMechanics.exists_lameViscousEnergy_coercive_H10`,
  `PaperLib.FluidMechanics.integral_frobInner_lameViscousStress_sobolevGradMatrix_eq`,
  `PaperLib.FluidMechanics.exists_integral_lameViscousStress_coercive_H10`
* `PaperLib.FluidMechanics.exists_integral_deviatoricStress_coercive_H10`,
  `PaperLib.FluidMechanics.exists_integral_compressibleViscousStress_coercive_H10`,
  `PaperLib.FluidMechanics.exists_integral_newtonDeviatoricStress3D_coercive_H10`

## References

* F. Boyer and P. Fabrie, *Mathematical Tools for the Study of the Incompressible Navier-Stokes
  Equations and Related Models*, Springer, 2013, DOI: `10.1007/978-1-4614-5975-0`.
* G. Duvaut and J.-L. Lions, *Inequalities in Mechanics and Physics*, Springer, 1976,
  DOI: `10.1007/978-3-642-66165-5`.
* E. Feireisl, *Dynamics of Viscous Compressible Fluids*, Oxford University Press, 2003,
  DOI: `10.1093/acprof:oso/9780198528388.001.0001`.
* K. O. Friedrichs, *On the boundary-value problems of the theory of elasticity and Korn's
  inequality*, Ann. of Math. (2) **48** (1947), 441–471, DOI: `10.2307/1969180`.
* A. Novotný and I. Straškraba, *Introduction to the Mathematical Theory of Compressible Flow*,
  Oxford University Press, 2004, DOI: `10.1093/oso/9780198530848.001.0001`.
-/

noncomputable section

namespace PaperLib.FluidMechanics

open Bornology MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal Matrix

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Section 1: Generalized Isotropic / Lam\'e Newtonian Viscous Stress Algebra -/

section LameStressAlgebra

variable {d : ℕ}

private theorem symmPart_one : Matrix.symmPart (1 : Matrix (Fin d) (Fin d) ℝ) = 1 :=
  Matrix.symmPart_eq_self_of_isSymm Matrix.isSymm_one

private theorem trace_symmPart (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (Matrix.symmPart A) = Matrix.trace A := by
  rw [Matrix.symmPart_def, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose, smul_eq_mul]
  ring

/-- The generalized isotropic Lam\'e viscous stress tensor
`σ_{μ,lam}(A) = μ • (A + Aᵀ) + lam • (tr A • 1)` on `Matrix (Fin d) (Fin d) ℝ`. -/
public def lameViscousStress (μ lam : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  μ • (A + Aᵀ) + lam • (Matrix.trace A • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional expansion of `PaperLib.FluidMechanics.lameViscousStress`. -/
public theorem lameViscousStress_def (μ lam : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    lameViscousStress μ lam A =
      μ • (A + Aᵀ) + lam • (Matrix.trace A • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rfl

/-- Entrywise evaluation of `PaperLib.FluidMechanics.lameViscousStress`. -/
@[simp, grind =]
public theorem lameViscousStress_apply (μ lam : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    lameViscousStress μ lam A i j =
      μ * (A i j + A j i) + lam * (Matrix.trace A * if i = j then (1 : ℝ) else 0) := by
  simp [lameViscousStress_def, Matrix.one_apply]
  ring

/-- Symmetry of `PaperLib.FluidMechanics.lameViscousStress` under transposition. -/
@[simp, grind =]
public theorem lameViscousStress_transpose (μ lam : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (lameViscousStress μ lam A)ᵀ = lameViscousStress μ lam A := by
  rw [lameViscousStress_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm Aᵀ A, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_one]

/-- Expresses `lameViscousStress μ lam A` in terms of `Matrix.symmPart A`. -/
public theorem lameViscousStress_eq_two_mul_symmPart_add (μ lam : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    lameViscousStress μ lam A =
      (2 * μ) • Matrix.symmPart A + lam • (Matrix.trace A • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [lameViscousStress_def, Matrix.symmPart_def, smul_smul (2 * μ) (1 / 2 : ℝ),
    show (2 * μ) * (1 / 2 : ℝ) = μ by ring]

/-- **Exact algebraic Lam\'e dissipation identity**:
`⟨σ_{μ,lam}(A), symmPart A⟩_F = 2 μ ‖symmPart A‖_F² + lam (tr A)²`. -/
public theorem frobInner_lameViscousStress_symmPart_eq (μ lam : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.frobInner (lameViscousStress μ lam A) (Matrix.symmPart A) =
      2 * μ * Matrix.frobInner (Matrix.symmPart A) (Matrix.symmPart A) +
        lam * (Matrix.trace A) ^ 2 := by
  rw [lameViscousStress_eq_two_mul_symmPart_add, Matrix.frobInner_add_left,
    Matrix.frobInner_smul_left, Matrix.frobInner_smul_left, Matrix.frobInner_smul_left,
    Matrix.frobInner_one_left, trace_symmPart]
  ring

/-- **Trace-free orthogonal decomposition of Lam\'e viscous dissipation (`0 < d`)**:
`⟨σ_{μ,lam}(A), symmPart A⟩_F = 2 μ ‖symmPart A - (tr A / d) I‖_F² + (2 μ / d + lam) (tr A)²`. -/
public theorem frobInner_lameViscousStress_symmPart_traceFree_eq (hd : 0 < d) (μ lam : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.frobInner (lameViscousStress μ lam A) (Matrix.symmPart A) =
      2 * μ * Matrix.frobInner (Matrix.symmPart A - ((1 / (d : ℝ)) * Matrix.trace A) • 1)
          (Matrix.symmPart A - ((1 / (d : ℝ)) * Matrix.trace A) • 1) +
        (2 * μ / (d : ℝ) + lam) * (Matrix.trace A) ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [frobInner_lameViscousStress_symmPart_eq]
  simp only [Matrix.frobInner_sub_left, Matrix.frobInner_sub_right, Matrix.frobInner_smul_left,
    Matrix.frobInner_smul_right, Matrix.frobInner_one_left, Matrix.frobInner_one_right,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, trace_symmPart, Matrix.trace_one,
    Fintype.card_fin]
  field_simp [hd0]
  ring

/-- **Dimension-general pointwise nonnegativity of Lam\'e viscous dissipation** for `0 < d`,
`0 ≤ μ`, and `0 ≤ 2 * μ + d * lam`. -/
public theorem frobInner_lameViscousStress_symmPart_nonneg (hd : 0 < d) {μ lam : ℝ} (hμ : 0 ≤ μ)
    (hbulk : 0 ≤ 2 * μ + (d : ℝ) * lam) (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ Matrix.frobInner (lameViscousStress μ lam A) (Matrix.symmPart A) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [frobInner_lameViscousStress_symmPart_traceFree_eq hd]
  have h1 : 0 ≤ 2 * μ * Matrix.frobInner
      (Matrix.symmPart A - ((1 / (d : ℝ)) * Matrix.trace A) • 1)
      (Matrix.symmPart A - ((1 / (d : ℝ)) * Matrix.trace A) • 1) :=
    mul_nonneg (by linarith) (Matrix.frobInner_self_nonneg _)
  have hcoeff : 0 ≤ 2 * μ / (d : ℝ) + lam := by
    have hdiv : 0 ≤ (2 * μ + (d : ℝ) * lam) / (d : ℝ) := div_nonneg hbulk (Nat.cast_nonneg d)
    have heq : 2 * μ / (d : ℝ) + lam = (2 * μ + (d : ℝ) * lam) / (d : ℝ) := by
      field_simp [hd0]
    rwa [heq]
  exact add_nonneg h1 (mul_nonneg hcoeff (sq_nonneg _))

/-- Exact evaluation of Lam\'e viscous dissipation on the identity matrix `1`:
`⟨σ_{μ,lam}(1), symmPart 1⟩_F = d * (2 * μ + d * lam)`. -/
public theorem frobInner_lameViscousStress_symmPart_one (μ lam : ℝ) :
    Matrix.frobInner (lameViscousStress μ lam (1 : Matrix (Fin d) (Fin d) ℝ))
      (Matrix.symmPart (1 : Matrix (Fin d) (Fin d) ℝ)) = (d : ℝ) * (2 * μ + (d : ℝ) * lam) := by
  rw [frobInner_lameViscousStress_symmPart_eq, symmPart_one, Matrix.frobInner_one_left,
    Matrix.trace_one, Fintype.card_fin]
  ring

/-- **Thermodynamic dissipation characterization for `2 ≤ d`**: pointwise nonnegativity of
`⟨σ_{μ,lam}(A), symmPart A⟩_F` for all `A` holds if and only if `0 ≤ μ` and
`0 ≤ 2 * μ + d * lam`. -/
public theorem frobInner_lameViscousStress_symmPart_nonneg_iff (hd : 2 ≤ d) (μ lam : ℝ) :
    (∀ A : Matrix (Fin d) (Fin d) ℝ,
      0 ≤ Matrix.frobInner (lameViscousStress μ lam A) (Matrix.symmPart A)) ↔
      0 ≤ μ ∧ 0 ≤ 2 * μ + (d : ℝ) * lam := by
  refine ⟨fun h ↦ ?_, fun ⟨hμ, hbulk⟩ A ↦ frobInner_lameViscousStress_symmPart_nonneg
    (by omega) hμ hbulk A⟩
  have hbulk : 0 ≤ 2 * μ + (d : ℝ) * lam := by
    have h1 := h (1 : Matrix (Fin d) (Fin d) ℝ)
    rw [frobInner_lameViscousStress_symmPart_one] at h1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    exact nonneg_of_mul_nonneg_right h1 hd_pos
  have hμ : 0 ≤ μ := by
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let dvec : Fin d → ℝ := fun i ↦ (if i = i0 then (1 : ℝ) else 0) - if i = i1 then 1 else 0
    let A0 : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal dvec
    have hsymm : Matrix.symmPart A0 = A0 :=
      Matrix.symmPart_eq_self_of_isSymm (Matrix.isSymm_diagonal dvec)
    have htr : Matrix.trace A0 = 0 := by
      rw [Matrix.trace_diagonal]
      simp [dvec]
    have hnorm : Matrix.frobInner A0 A0 = 2 := by
      rw [Matrix.frobInner_eq_sum]
      have hdiag : ∀ i : Fin d, (∑ j : Fin d, A0 i j * A0 i j) = dvec i * dvec i := fun i ↦ by
        simp only [A0, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hdiag]
      have hsq : ∀ i : Fin d,
          dvec i * dvec i = (if i = i0 then (1 : ℝ) else 0) + if i = i1 then 1 else 0 := fun i ↦ by
        by_cases h0 : i = i0 <;> by_cases h1 : i = i1
        · exact absurd (h0.symm.trans h1) hi01
        · simp [dvec, h0, hi01]
        · simp [dvec, h1, hi01.symm]
        · simp [dvec, h0, h1]
      simp_rw [hsq]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num
    have hA0 := h A0
    rw [frobInner_lameViscousStress_symmPart_eq, hsymm, hnorm, htr] at hA0
    linarith
  exact ⟨hμ, hbulk⟩

/-- The dimension-canonical trace-free deviatoric viscous stress tensor
`S_d(A) = A + Aᵀ - (2 / d) (tr A) I`. -/
public def deviatoricStress (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  lameViscousStress 1 (-(2 / (d : ℝ))) A

/-- Definitional expansion of `PaperLib.FluidMechanics.deviatoricStress`. -/
public theorem deviatoricStress_def (A : Matrix (Fin d) (Fin d) ℝ) :
    deviatoricStress A = lameViscousStress 1 (-(2 / (d : ℝ))) A := by rfl

/-- Entrywise evaluation of `PaperLib.FluidMechanics.deviatoricStress`. -/
@[simp, grind =]
public theorem deviatoricStress_apply (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    deviatoricStress A i j =
      A i j + A j i - (2 / (d : ℝ)) * (Matrix.trace A * if i = j then (1 : ℝ) else 0) := by
  rw [deviatoricStress_def, lameViscousStress_apply]
  ring

/-- Symmetry of `PaperLib.FluidMechanics.deviatoricStress` under transposition. -/
@[simp, grind =]
public theorem deviatoricStress_transpose (A : Matrix (Fin d) (Fin d) ℝ) :
    (deviatoricStress A)ᵀ = deviatoricStress A :=
  lameViscousStress_transpose 1 (-(2 / (d : ℝ))) A

/-- Expresses `deviatoricStress A` in terms of `Matrix.symmPart A`. -/
public theorem deviatoricStress_eq_two_smul_symmPart_sub (A : Matrix (Fin d) (Fin d) ℝ) :
    deviatoricStress A =
      (2 : ℝ) • Matrix.symmPart A -
        (2 / (d : ℝ)) • (Matrix.trace A • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [deviatoricStress_def, lameViscousStress_eq_two_mul_symmPart_add, mul_one, neg_smul,
    sub_eq_add_neg]

/-- For `0 < d`, `deviatoricStress A` is trace-free: `tr(S_d(A)) = 0`. -/
public theorem trace_deviatoricStress (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (deviatoricStress A) = 0 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [deviatoricStress_def, lameViscousStress_def, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin]
  simp only [smul_eq_mul]
  field_simp [hd0]
  ring

/-- **Exact trace-free dissipation identity for `deviatoricStress` (`0 < d`)**:
`⟨S_d(A), symmPart A⟩_F = 2 ‖symmPart A - (tr A / d) I‖_F²`. -/
public theorem frobInner_deviatoricStress_symmPart_eq (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.frobInner (deviatoricStress A) (Matrix.symmPart A) =
      2 * Matrix.frobInner (Matrix.symmPart A - ((1 / (d : ℝ)) * Matrix.trace A) • 1)
        (Matrix.symmPart A - ((1 / (d : ℝ)) * Matrix.trace A) • 1) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [deviatoricStress_def, frobInner_lameViscousStress_symmPart_traceFree_eq hd]
  have hzero : 2 * (1 : ℝ) / (d : ℝ) + -(2 / (d : ℝ)) = 0 := by
    field_simp [hd0]
    ring
  rw [hzero, zero_mul, add_zero, mul_one]

/-- **Pointwise nonnegativity of `deviatoricStress` dissipation (`0 < d`)**. -/
public theorem frobInner_deviatoricStress_symmPart_nonneg (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ Matrix.frobInner (deviatoricStress A) (Matrix.symmPart A) := by
  rw [frobInner_deviatoricStress_symmPart_eq hd]
  exact mul_nonneg zero_le_two (Matrix.frobInner_self_nonneg _)

/-- The dimension-canonical full compressible Newtonian viscous stress tensor
`τ_{μ,η}(A) = μ • S_d(A) + η • (tr A • 1)` with shear viscosity `μ` and bulk viscosity `η`. -/
public def compressibleViscousStress (μ η : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  μ • deviatoricStress A + η • (Matrix.trace A • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional expansion of `PaperLib.FluidMechanics.compressibleViscousStress`. -/
public theorem compressibleViscousStress_def (μ η : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    compressibleViscousStress μ η A =
      μ • deviatoricStress A + η • (Matrix.trace A • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rfl

/-- Entrywise evaluation of `PaperLib.FluidMechanics.compressibleViscousStress`. -/
@[simp, grind =]
public theorem compressibleViscousStress_apply (μ η : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) :
    compressibleViscousStress μ η A i j =
      μ * deviatoricStress A i j +
        η * (Matrix.trace A * if i = j then (1 : ℝ) else 0) := by
  simp [compressibleViscousStress_def, Matrix.one_apply]

/-- Symmetry of `PaperLib.FluidMechanics.compressibleViscousStress` under transposition. -/
@[simp, grind =]
public theorem compressibleViscousStress_transpose (μ η : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (compressibleViscousStress μ η A)ᵀ = compressibleViscousStress μ η A := by
  rw [compressibleViscousStress_def, Matrix.transpose_add, Matrix.transpose_smul,
    deviatoricStress_transpose, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_one]

/-- Expresses `compressibleViscousStress μ η A` as `lameViscousStress μ (η - 2 * μ / d) A`. -/
public theorem compressibleViscousStress_eq_lameViscousStress (μ η : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    compressibleViscousStress μ η A = lameViscousStress μ (η - 2 * μ / (d : ℝ)) A := by
  ext i j
  simp only [compressibleViscousStress_apply, deviatoricStress_apply, lameViscousStress_apply]
  ring

/-- **Exact algebraic dissipation identity for `compressibleViscousStress`**:
`⟨τ_{μ,η}(A), symmPart A⟩_F = μ ⟨S_d(A), symmPart A⟩_F + η (tr A)²`. -/
public theorem frobInner_compressibleViscousStress_symmPart_eq (μ η : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.frobInner (compressibleViscousStress μ η A) (Matrix.symmPart A) =
      μ * Matrix.frobInner (deviatoricStress A) (Matrix.symmPart A) +
        η * (Matrix.trace A) ^ 2 := by
  rw [compressibleViscousStress_def, Matrix.frobInner_add_left, Matrix.frobInner_smul_left,
    Matrix.frobInner_smul_left, Matrix.frobInner_smul_left, Matrix.frobInner_one_left,
    trace_symmPart]
  ring

/-- **Pointwise nonnegativity of `compressibleViscousStress` dissipation (`0 < d`)** for
nonnegative shear viscosity `μ ≥ 0` and bulk viscosity `η ≥ 0`. -/
public theorem frobInner_compressibleViscousStress_symmPart_nonneg (hd : 0 < d) {μ η : ℝ}
    (hμ : 0 ≤ μ) (hη : 0 ≤ η) (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ Matrix.frobInner (compressibleViscousStress μ η A) (Matrix.symmPart A) := by
  rw [frobInner_compressibleViscousStress_symmPart_eq]
  exact add_nonneg (mul_nonneg hμ (frobInner_deviatoricStress_symmPart_nonneg hd A))
    (mul_nonneg hη (sq_nonneg _))

/-- Adding a nonnegative bulk viscosity `η ≥ 0` never decreases the pointwise viscous dissipation
below the shear-deviatoric dissipation `μ ⟨S_d(A), symmPart A⟩_F`. -/
public theorem mul_frobInner_deviatoricStress_le_compressibleViscousStress {μ η : ℝ} (hη : 0 ≤ η)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    μ * Matrix.frobInner (deviatoricStress A) (Matrix.symmPart A) ≤
      Matrix.frobInner (compressibleViscousStress μ η A) (Matrix.symmPart A) := by
  rw [frobInner_compressibleViscousStress_symmPart_eq]
  linarith [mul_nonneg hη (sq_nonneg (Matrix.trace A))]

/-- The 3D Stokes-calibrated Newton deviatoric viscous stress tensor
`S^{(3)}(A) = A + Aᵀ - (2 / 3) (tr A) I`. -/
public def newtonDeviatoricStress3D (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  lameViscousStress 1 (-(2 / 3 : ℝ)) A

/-- Definitional expansion of `PaperLib.FluidMechanics.newtonDeviatoricStress3D`. -/
public theorem newtonDeviatoricStress3D_def (A : Matrix (Fin d) (Fin d) ℝ) :
    newtonDeviatoricStress3D A = lameViscousStress 1 (-(2 / 3 : ℝ)) A := by rfl

/-- Entrywise evaluation of `PaperLib.FluidMechanics.newtonDeviatoricStress3D`. -/
@[simp, grind =]
public theorem newtonDeviatoricStress3D_apply (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    newtonDeviatoricStress3D A i j =
      A i j + A j i - (2 / 3 : ℝ) * (Matrix.trace A * if i = j then (1 : ℝ) else 0) := by
  rw [newtonDeviatoricStress3D_def, lameViscousStress_apply]
  ring

/-- Symmetry of `PaperLib.FluidMechanics.newtonDeviatoricStress3D` under transposition. -/
@[simp, grind =]
public theorem newtonDeviatoricStress3D_transpose (A : Matrix (Fin d) (Fin d) ℝ) :
    (newtonDeviatoricStress3D A)ᵀ = newtonDeviatoricStress3D A :=
  lameViscousStress_transpose 1 (-(2 / 3 : ℝ)) A

/-- In dimension `d = 3`, `newtonDeviatoricStress3D` coincides with `deviatoricStress`. -/
public theorem newtonDeviatoricStress3D_eq_deviatoricStress (A : Matrix (Fin 3) (Fin 3) ℝ) :
    newtonDeviatoricStress3D A = deviatoricStress A := by
  rw [newtonDeviatoricStress3D_def, deviatoricStress_def]
  norm_num

/-- The 3D Stokes-calibrated compressible Newton viscous stress tensor
`τ^{(3)}_{μ,η}(A) = μ • S^{(3)}(A) + η • (tr A • 1)`. -/
public def newtonViscousStress3D (μ η : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  μ • newtonDeviatoricStress3D A + η • (Matrix.trace A • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional expansion of `PaperLib.FluidMechanics.newtonViscousStress3D`. -/
public theorem newtonViscousStress3D_def (μ η : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    newtonViscousStress3D μ η A =
      μ • newtonDeviatoricStress3D A + η • (Matrix.trace A • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rfl

/-- Entrywise evaluation of `PaperLib.FluidMechanics.newtonViscousStress3D`. -/
@[simp, grind =]
public theorem newtonViscousStress3D_apply (μ η : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) :
    newtonViscousStress3D μ η A i j =
      μ * newtonDeviatoricStress3D A i j +
        η * (Matrix.trace A * if i = j then (1 : ℝ) else 0) := by
  simp [newtonViscousStress3D_def, Matrix.one_apply]

/-- Symmetry of `PaperLib.FluidMechanics.newtonViscousStress3D` under transposition. -/
@[simp, grind =]
public theorem newtonViscousStress3D_transpose (μ η : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (newtonViscousStress3D μ η A)ᵀ = newtonViscousStress3D μ η A := by
  rw [newtonViscousStress3D_def, Matrix.transpose_add, Matrix.transpose_smul,
    newtonDeviatoricStress3D_transpose, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_one]

/-- Expresses `newtonViscousStress3D μ η A` as `lameViscousStress μ (η - 2 * μ / 3) A`. -/
public theorem newtonViscousStress3D_eq_lameViscousStress (μ η : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    newtonViscousStress3D μ η A = lameViscousStress μ (η - 2 * μ / 3) A := by
  ext i j
  simp only [newtonViscousStress3D_apply, newtonDeviatoricStress3D_apply, lameViscousStress_apply]
  ring

/-- In dimension `d = 3`, `newtonViscousStress3D` coincides with `compressibleViscousStress`. -/
public theorem newtonViscousStress3D_eq_compressibleViscousStress (μ η : ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    newtonViscousStress3D μ η A = compressibleViscousStress μ η A := by
  rw [newtonViscousStress3D_def, compressibleViscousStress_def,
    newtonDeviatoricStress3D_eq_deviatoricStress]

/-- **Exact algebraic 3D deviatoric dissipation identity**:
`⟨S^{(3)}(A), symmPart A⟩_F = 2 ‖symmPart A‖_F² - (2 / 3) (tr A)²`. -/
public theorem frobInner_newtonDeviatoricStress3D_symmPart_eq (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.frobInner (newtonDeviatoricStress3D A) (Matrix.symmPart A) =
      2 * Matrix.frobInner (Matrix.symmPart A) (Matrix.symmPart A) -
        (2 / 3 : ℝ) * (Matrix.trace A) ^ 2 := by
  rw [newtonDeviatoricStress3D_def, frobInner_lameViscousStress_symmPart_eq]
  ring

/-- **Trace-free orthogonal decomposition of 3D deviatoric dissipation (`0 < d`)**:
`⟨S^{(3)}(A), symmPart A⟩_F = 2 ‖symmPart A - (tr A / d) I‖_F² + (2 / d - 2 / 3) (tr A)²`. -/
public theorem frobInner_newtonDeviatoricStress3D_symmPart_traceFree_eq (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.frobInner (newtonDeviatoricStress3D A) (Matrix.symmPart A) =
      2 * Matrix.frobInner (Matrix.symmPart A - ((1 / (d : ℝ)) * Matrix.trace A) • 1)
          (Matrix.symmPart A - ((1 / (d : ℝ)) * Matrix.trace A) • 1) +
        (2 / (d : ℝ) - 2 / 3) * (Matrix.trace A) ^ 2 := by
  rw [newtonDeviatoricStress3D_def, frobInner_lameViscousStress_symmPart_traceFree_eq hd]
  ring

/-- **Exact algebraic 3D viscous dissipation identity**:
`⟨τ^{(3)}_{μ,η}(A), symmPart A⟩_F = μ ⟨S^{(3)}(A), symmPart A⟩_F + η (tr A)²`. -/
public theorem frobInner_newtonViscousStress3D_symmPart_eq (μ η : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.frobInner (newtonViscousStress3D μ η A) (Matrix.symmPart A) =
      μ * Matrix.frobInner (newtonDeviatoricStress3D A) (Matrix.symmPart A) +
        η * (Matrix.trace A) ^ 2 := by
  rw [newtonViscousStress3D_def, Matrix.frobInner_add_left, Matrix.frobInner_smul_left,
    Matrix.frobInner_smul_left, Matrix.frobInner_smul_left, Matrix.frobInner_one_left,
    trace_symmPart]
  ring

/-- **Pointwise nonnegativity of 3D-calibrated deviatoric dissipation in dimensions `d = 2, 3`**. -/
public theorem frobInner_newtonDeviatoricStress3D_symmPart_nonneg (hd : d = 2 ∨ d = 3)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ Matrix.frobInner (newtonDeviatoricStress3D A) (Matrix.symmPart A) := by
  rw [newtonDeviatoricStress3D_def]
  refine frobInner_lameViscousStress_symmPart_nonneg (by omega) zero_le_one ?_ A
  rcases hd with rfl | rfl <;> norm_num

/-- **Pointwise nonnegativity of 3D-calibrated viscous dissipation in dimensions `d = 2, 3`** for
nonnegative shear viscosity `μ ≥ 0` and bulk viscosity `η ≥ 0`. -/
public theorem frobInner_newtonViscousStress3D_symmPart_nonneg (hd : d = 2 ∨ d = 3)
    {μ η : ℝ} (hμ : 0 ≤ μ) (hη : 0 ≤ η) (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ Matrix.frobInner (newtonViscousStress3D μ η A) (Matrix.symmPart A) := by
  rw [frobInner_newtonViscousStress3D_symmPart_eq]
  exact add_nonneg (mul_nonneg hμ (frobInner_newtonDeviatoricStress3D_symmPart_nonneg hd A))
    (mul_nonneg hη (sq_nonneg _))

/-- Adding a nonnegative bulk viscosity `η ≥ 0` never decreases the 3D-calibrated viscous
dissipation below `μ ⟨S^{(3)}(A), symmPart A⟩_F`. -/
public theorem mul_frobInner_newtonDeviatoricStress3D_le_newtonViscousStress3D
    {μ η : ℝ} (hη : 0 ≤ η) (A : Matrix (Fin d) (Fin d) ℝ) :
    μ * Matrix.frobInner (newtonDeviatoricStress3D A) (Matrix.symmPart A) ≤
      Matrix.frobInner (newtonViscousStress3D μ η A) (Matrix.symmPart A) := by
  rw [frobInner_newtonViscousStress3D_symmPart_eq]
  linarith [mul_nonneg hη (sq_nonneg (Matrix.trace A))]

/-- **Sharpness counterexample at `d = 4`**: for the `4 × 4` identity matrix, the 3D-calibrated
Newton deviatoric dissipation equals `-8 / 3`. -/
public theorem frobInner_newtonDeviatoricStress3D_symmPart_one_four :
    Matrix.frobInner (newtonDeviatoricStress3D (1 : Matrix (Fin 4) (Fin 4) ℝ))
      (Matrix.symmPart (1 : Matrix (Fin 4) (Fin 4) ℝ)) = -(8 / 3 : ℝ) := by
  rw [newtonDeviatoricStress3D_def, frobInner_lameViscousStress_symmPart_one]
  norm_num

/-- **Strict negativity witness at `d = 4`**: pointwise nonnegativity of the 3D-calibrated
deviatoric dissipation fails in dimension `d = 4`. -/
public theorem frobInner_newtonDeviatoricStress3D_symmPart_one_four_neg :
    Matrix.frobInner (newtonDeviatoricStress3D (1 : Matrix (Fin 4) (Fin 4) ℝ))
      (Matrix.symmPart (1 : Matrix (Fin 4) (Fin 4) ℝ)) < 0 := by
  rw [frobInner_newtonDeviatoricStress3D_symmPart_one_four]
  norm_num

end LameStressAlgebra

/-! ### Section 2: Generalized `H¹₀` Viscous Energy Identity and Coercivity -/

section LameViscousH10

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private theorem coeFn_lp_finset_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, ((∑ i ∈ s, f i : Lp ℝ 2 μ) : α → ℝ) x = ∑ i ∈ s, (f i : α → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx; simpa using hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hs
    rw [Finset.sum_insert ha, hadd, Pi.add_apply, hs, Finset.sum_insert ha]

private theorem integral_lp_sq_eq_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) : ∫ x, (f x) ^ 2 ∂μ = ‖f‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq f]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])

private theorem integrable_lp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) : Integrable (fun x ↦ (f x) ^ 2) μ :=
  ((Lp.memLp f).norm.integrable_sq).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])

private theorem integral_sum_sq_sobolevSymmStrainL (v : SobolevH1Vec Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (∑ i : Fin d, ∑ j : Fin d, (sobolevSymmStrainL v i j x) ^ 2) =
      ‖sobolevSymmStrainL v‖ ^ 2 := by
  have hi (i : Fin d) :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (∑ j : Fin d, (sobolevSymmStrainL v i j x) ^ 2) =
        ‖sobolevSymmStrainL v i‖ ^ 2 := by
    rw [integral_finsetSum (f := fun j x ↦ (sobolevSymmStrainL v i j x) ^ 2) Finset.univ
        (fun j _ ↦ integrable_lp_sq (sobolevSymmStrainL v i j)), PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ ↦ integral_lp_sq_eq_norm_sq (sobolevSymmStrainL v i j)
  rw [integral_finsetSum (f := fun i x ↦ ∑ j : Fin d, (sobolevSymmStrainL v i j x) ^ 2) Finset.univ
      (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        integrable_lp_sq (sobolevSymmStrainL v i j)), PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ hi i

/-- **Generalized exact `H¹₀` Lam\'e viscous energy identity**: on any open set `Ω ⊆ ℝ^d`, for
all `μ, lam : ℝ` and every `u ∈ H¹₀(Ω; ℝ^d)`,
`2 μ ‖ε(u)‖² + lam ‖div u‖² = μ ‖∇u‖² + (μ + lam) ‖div u‖²`. -/
public theorem lameViscousEnergy_H10_eq (μ lam : ℝ) (u : SobolevH10Vec Ω) :
    2 * μ * ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 +
        lam * ‖sobolevDivL (sobolevH10VecInclL u)‖ ^ 2 =
      μ * ‖sobolevGradL (sobolevH10VecInclL u)‖ ^ 2 +
        (μ + lam) * ‖sobolevDivL (sobolevH10VecInclL u)‖ ^ 2 := by
  have hk := congrArg (μ * ·) (two_mul_norm_sobolevSymmStrainL_sq_eq_H10 u)
  linarith

/-- **Gradient control by generalized Lam\'e viscous energy on `H¹₀(Ω; ℝ^d)`**: whenever
`0 ≤ μ + lam`, every `u ∈ H¹₀(Ω; ℝ^d)` satisfies
`μ ‖∇u‖² ≤ 2 μ ‖ε(u)‖² + lam ‖div u‖²`. -/
public theorem mul_norm_sobolevGradL_sq_le_lameViscousEnergy_H10 {μ lam : ℝ} (hsum : 0 ≤ μ + lam)
    (u : SobolevH10Vec Ω) :
    μ * ‖sobolevGradL (sobolevH10VecInclL u)‖ ^ 2 ≤
      2 * μ * ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 +
        lam * ‖sobolevDivL (sobolevH10VecInclL u)‖ ^ 2 := by
  linarith [lameViscousEnergy_H10_eq μ lam u,
    mul_nonneg hsum (sq_nonneg ‖sobolevDivL (sobolevH10VecInclL u)‖)]

/-- **Full `H¹₀` coercivity of the generalized Lam\'e viscous energy**: on any bounded open set
`Ω ⊆ ℝ^d` with `0 < μ` and `0 ≤ μ + lam`, there exists `C > 0` such that
`C ‖u‖² ≤ 2 μ ‖ε(u)‖² + lam ‖div u‖²` for every `u ∈ H¹₀(Ω; ℝ^d)`. -/
public theorem exists_lameViscousEnergy_coercive_H10
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {μ lam : ℝ} (hμ : 0 < μ)
    (hsum : 0 ≤ μ + lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevH10Vec Ω,
      C * ‖u‖ ^ 2 ≤
        2 * μ * ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 +
          lam * ‖sobolevDivL (sobolevH10VecInclL u)‖ ^ 2 := by
  obtain ⟨C, hC, hP⟩ := poincare_sobolevH10Vec (Ω := Ω) hb
  refine ⟨μ * C, mul_pos hμ hC, fun u ↦ ?_⟩
  calc (μ * C) * ‖u‖ ^ 2 = μ * (C * ‖u‖ ^ 2) := by ring
    _ ≤ μ * ‖sobolevGradL (sobolevH10VecInclL u)‖ ^ 2 := mul_le_mul_of_nonneg_left (hP u) hμ.le
    _ ≤ 2 * μ * ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 +
          lam * ‖sobolevDivL (sobolevH10VecInclL u)‖ ^ 2 :=
        mul_norm_sobolevGradL_sq_le_lameViscousEnergy_H10 hsum u

/-- Pointwise weak Jacobian matrix `(∇u(x))_{ij} = ∂_j u_i(x)` of a vector field
`u ∈ H¹₀(Ω; ℝ^d)`. -/
public def sobolevGradMatrix (u : SobolevH10Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ w1pPartialDerivL j (sobolevH10VecInclL u i) x

/-- Definitional expansion of `PaperLib.FluidMechanics.sobolevGradMatrix`. -/
public theorem sobolevGradMatrix_def (u : SobolevH10Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    sobolevGradMatrix u x =
      Matrix.of fun i j ↦ w1pPartialDerivL j (sobolevH10VecInclL u i) x := by rfl

/-- Entrywise evaluation of `PaperLib.FluidMechanics.sobolevGradMatrix`. -/
@[simp, grind =]
public theorem sobolevGradMatrix_apply (u : SobolevH10Vec Ω) (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    sobolevGradMatrix u x i j = w1pPartialDerivL j (sobolevH10VecInclL u i) x := by rfl

/-- The weak Jacobian matrix of the zero vector field `0 ∈ H¹₀(Ω; ℝ^d)` vanishes a.e. on `Ω`. -/
public theorem sobolevGradMatrix_zero_ae :
    sobolevGradMatrix (0 : SobolevH10Vec Ω) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
  have hzero (i j : Fin d) :
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        w1pPartialDerivL j (sobolevH10VecInclL (0 : SobolevH10Vec Ω) i) x = 0 := by
    rw [map_zero, PiLp.zero_apply, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
      with x hx
    exact hx
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hzero i j] with x hx
  ext i j
  rw [sobolevGradMatrix_apply, hx i j, Pi.zero_apply, Matrix.zero_apply]

private theorem symmPart_gradMatrix_ae (v : SobolevH1Vec Ω) (i j : Fin d) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      Matrix.symmPart (Matrix.of fun a b ↦ w1pPartialDerivL b (v a) x) i j =
        sobolevSymmStrainL v i j x := by
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (w1pPartialDerivL j (v i) + w1pPartialDerivL i (v j)),
    Lp.coeFn_add (w1pPartialDerivL j (v i)) (w1pPartialDerivL i (v j))] with x h1 h2
  rw [sobolevSymmStrainL_apply, h1, Pi.smul_apply, h2, Pi.add_apply, smul_eq_mul]
  rfl

private theorem trace_gradMatrix_ae (v : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      Matrix.trace (Matrix.of fun a b ↦ w1pPartialDerivL b (v a) x) = sobolevDivL v x := by
  filter_upwards [coeFn_lp_finset_sum Finset.univ (fun i : Fin d ↦ w1pPartialDerivL i (v i))]
    with x hx
  rw [sobolevDivL_apply, hx]
  rfl

private theorem integrable_symmStrain_sum_sq (v : SobolevH1Vec Ω) :
    Integrable
      (fun x ↦ ∑ i : Fin d, ∑ j : Fin d, (sobolevSymmStrainL v i j x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  integrable_finsetSum (f := fun i x ↦ ∑ j : Fin d, (sobolevSymmStrainL v i j x) ^ 2)
    Finset.univ fun i _ ↦
      integrable_finsetSum (f := fun j x ↦ (sobolevSymmStrainL v i j x) ^ 2)
        Finset.univ fun j _ ↦ integrable_lp_sq (sobolevSymmStrainL v i j)

private theorem frobInner_symmPart_gradMatrix_sq_ae (v : SobolevH1Vec Ω) :
    (fun x ↦
      Matrix.frobInner (Matrix.symmPart (Matrix.of fun i j ↦ w1pPartialDerivL j (v i) x))
        (Matrix.symmPart (Matrix.of fun i j ↦ w1pPartialDerivL j (v i) x))) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
    fun x ↦ ∑ i : Fin d, ∑ j : Fin d, (sobolevSymmStrainL v i j x) ^ 2 := by
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      symmPart_gradMatrix_ae v i j] with x hx
  rw [Matrix.frobInner_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hx i j, sq]

private theorem integral_const_mul_add_const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c₁ c₂ : ℝ) {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (c₁ * f x + c₂ * g x) ∂μ = c₁ * (∫ x, f x ∂μ) + c₂ * (∫ x, g x ∂μ) := by
  rw [integral_add (hf.const_mul c₁) (hg.const_mul c₂), integral_const_mul, integral_const_mul]

private theorem integral_frobInner_lameViscousStress_gradMatrix_eq (μ lam : ℝ)
    (v : SobolevH1Vec Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Matrix.frobInner
          (lameViscousStress μ lam (Matrix.of fun i j ↦ w1pPartialDerivL j (v i) x))
          (Matrix.symmPart (Matrix.of fun i j ↦ w1pPartialDerivL j (v i) x)) =
      2 * μ * ‖sobolevSymmStrainL v‖ ^ 2 + lam * ‖sobolevDivL v‖ ^ 2 := by
  have hsymm_sq_ae := frobInner_symmPart_gradMatrix_sq_ae v
  have hdiv_sq_ae : (fun x ↦
        (Matrix.trace (Matrix.of fun i j ↦ w1pPartialDerivL j (v i) x)) ^ 2) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ (sobolevDivL v x) ^ 2 := by
    filter_upwards [trace_gradMatrix_ae v] with x hx; rw [hx]
  have hint_symm := integrable_symmStrain_sum_sq v
  have hint_div : Integrable (fun x ↦ (sobolevDivL v x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := integrable_lp_sq (sobolevDivL v)
  have h_ae : (fun x ↦
        Matrix.frobInner
          (lameViscousStress μ lam (Matrix.of fun i j ↦ w1pPartialDerivL j (v i) x))
          (Matrix.symmPart (Matrix.of fun i j ↦ w1pPartialDerivL j (v i) x))) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ 2 * μ * (∑ i : Fin d, ∑ j : Fin d, (sobolevSymmStrainL v i j x) ^ 2) +
        lam * (sobolevDivL v x) ^ 2 := by
    filter_upwards [hsymm_sq_ae, hdiv_sq_ae] with x h1 h2
    rw [frobInner_lameViscousStress_symmPart_eq, h1, h2]
  rw [integral_congr_ae h_ae, integral_const_mul_add_const_mul (2 * μ) lam hint_symm hint_div,
    integral_sum_sq_sobolevSymmStrainL v, integral_lp_sq_eq_norm_sq (sobolevDivL v)]

/-- **Generalized integral representation of Lam\'e viscous dissipation on `H¹₀(Ω; ℝ^d)`**:
`∫_Ω ⟨σ_{μ,lam}(∇u), symmPart(∇u)⟩_F = 2 μ ‖ε(u)‖² + lam ‖div u‖²`. -/
public theorem integral_frobInner_lameViscousStress_sobolevGradMatrix_eq (μ lam : ℝ)
    (u : SobolevH10Vec Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Matrix.frobInner (lameViscousStress μ lam (sobolevGradMatrix u x))
          (Matrix.symmPart (sobolevGradMatrix u x)) =
      2 * μ * ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 +
        lam * ‖sobolevDivL (sobolevH10VecInclL u)‖ ^ 2 := by
  simpa only [sobolevGradMatrix_def] using
    integral_frobInner_lameViscousStress_gradMatrix_eq μ lam (sobolevH10VecInclL u)

/-- **Generalized integral `H¹₀` coercivity of Lam\'e viscous dissipation**: on any bounded open
set `Ω ⊆ ℝ^d` with `0 < μ` and `0 ≤ μ + lam`, there exists `C > 0` such that
`C ‖u‖² ≤ ∫_Ω ⟨σ_{μ,lam}(∇u), symmPart(∇u)⟩_F` for every `u ∈ H¹₀(Ω; ℝ^d)`. -/
public theorem exists_integral_lameViscousStress_coercive_H10
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {μ lam : ℝ} (hμ : 0 < μ)
    (hsum : 0 ≤ μ + lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevH10Vec Ω,
      C * ‖u‖ ^ 2 ≤
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          Matrix.frobInner (lameViscousStress μ lam (sobolevGradMatrix u x))
            (Matrix.symmPart (sobolevGradMatrix u x)) := by
  obtain ⟨C, hC, hcoerc⟩ := exists_lameViscousEnergy_coercive_H10 (Ω := Ω) hb hμ hsum
  exact ⟨C, hC, fun u ↦ (hcoerc u).trans_eq
    (integral_frobInner_lameViscousStress_sobolevGradMatrix_eq μ lam u).symm⟩

/-! #### Dimension-canonical deviatoric and compressible corollaries (`2 ≤ d`) -/

/-- **Exact `H¹₀` dimension-canonical deviatoric energy identity**:
`2 ‖ε(u)‖² - (2 / d) ‖div u‖² = ‖∇u‖² + (1 - 2 / d) ‖div u‖²`. -/
public theorem deviatoricEnergy_H10_eq (u : SobolevH10Vec Ω) :
    2 * ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 -
        (2 / (d : ℝ)) * ‖sobolevDivL (sobolevH10VecInclL u)‖ ^ 2 =
      ‖sobolevGradL (sobolevH10VecInclL u)‖ ^ 2 +
        (1 - 2 / (d : ℝ)) * ‖sobolevDivL (sobolevH10VecInclL u)‖ ^ 2 := by
  have h := lameViscousEnergy_H10_eq 1 (-(2 / (d : ℝ))) u
  linarith

/-- **Gradient control by dimension-canonical deviatoric energy on `H¹₀(Ω; ℝ^d)` (`2 ≤ d`)**:
`‖∇u‖² ≤ 2 ‖ε(u)‖² - (2 / d) ‖div u‖²`. -/
public theorem norm_sobolevGradL_sq_le_deviatoricEnergy_H10 (hd : 2 ≤ d) (u : SobolevH10Vec Ω) :
    ‖sobolevGradL (sobolevH10VecInclL u)‖ ^ 2 ≤
      2 * ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 -
        (2 / (d : ℝ)) * ‖sobolevDivL (sobolevH10VecInclL u)‖ ^ 2 := by
  have hsum : 0 ≤ (1 : ℝ) + -(2 / (d : ℝ)) := by
    have hd_ge : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    rw [← sub_eq_add_neg, sub_nonneg]
    exact (div_le_one (by positivity)).mpr hd_ge
  have h := mul_norm_sobolevGradL_sq_le_lameViscousEnergy_H10 hsum u
  linarith

/-- **Exact integral representation of `deviatoricStress` dissipation on `H¹₀(Ω; ℝ^d)`**:
`∫_Ω ⟨S_d(∇u), symmPart(∇u)⟩_F = 2 ‖ε(u)‖² - (2 / d) ‖div u‖²`. -/
public theorem integral_frobInner_deviatoricStress_sobolevGradMatrix_eq (u : SobolevH10Vec Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Matrix.frobInner (deviatoricStress (sobolevGradMatrix u x))
          (Matrix.symmPart (sobolevGradMatrix u x)) =
      2 * ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 -
        (2 / (d : ℝ)) * ‖sobolevDivL (sobolevH10VecInclL u)‖ ^ 2 := by
  have h := integral_frobInner_lameViscousStress_sobolevGradMatrix_eq 1 (-(2 / (d : ℝ))) u
  simpa only [deviatoricStress_def, mul_one, neg_mul, ← sub_eq_add_neg] using h

/-- **Integral `H¹₀` coercivity of `deviatoricStress` (`2 ≤ d`)**: on any bounded open set
`Ω ⊆ ℝ^d` (`2 ≤ d`), there exists `C > 0` such that
`C ‖u‖² ≤ ∫_Ω ⟨S_d(∇u), symmPart(∇u)⟩_F` for every `u ∈ H¹₀(Ω; ℝ^d)`. -/
public theorem exists_integral_deviatoricStress_coercive_H10 (hd : 2 ≤ d)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevH10Vec Ω,
      C * ‖u‖ ^ 2 ≤
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          Matrix.frobInner (deviatoricStress (sobolevGradMatrix u x))
            (Matrix.symmPart (sobolevGradMatrix u x)) := by
  have hsum : 0 ≤ (1 : ℝ) + -(2 / (d : ℝ)) := by
    have hd_ge : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    rw [← sub_eq_add_neg, sub_nonneg]
    exact (div_le_one (by positivity)).mpr hd_ge
  simpa only [deviatoricStress_def] using
    exists_integral_lameViscousStress_coercive_H10 (Ω := Ω) hb zero_lt_one hsum

/-- **Exact integral representation of `compressibleViscousStress` dissipation on `H¹₀(Ω; ℝ^d)`**:
`∫_Ω ⟨τ_{μ,η}(∇u), symmPart(∇u)⟩_F = 2 μ ‖ε(u)‖² + (η - 2 μ / d) ‖div u‖²`. -/
public theorem integral_frobInner_compressibleViscousStress_sobolevGradMatrix_eq (μ η : ℝ)
    (u : SobolevH10Vec Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Matrix.frobInner (compressibleViscousStress μ η (sobolevGradMatrix u x))
          (Matrix.symmPart (sobolevGradMatrix u x)) =
      2 * μ * ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 +
        (η - 2 * μ / (d : ℝ)) * ‖sobolevDivL (sobolevH10VecInclL u)‖ ^ 2 := by
  simpa only [compressibleViscousStress_eq_lameViscousStress] using
    integral_frobInner_lameViscousStress_sobolevGradMatrix_eq μ (η - 2 * μ / (d : ℝ)) u

/-- **Integral `H¹₀` coercivity of `compressibleViscousStress` (`2 ≤ d`, `0 < μ`, `0 ≤ η`)**:
on any bounded open set `Ω ⊆ ℝ^d`, there exists `C > 0` such that
`C ‖u‖² ≤ ∫_Ω ⟨τ_{μ,η}(∇u), symmPart(∇u)⟩_F` for every `u ∈ H¹₀(Ω; ℝ^d)`. -/
public theorem exists_integral_compressibleViscousStress_coercive_H10 (hd : 2 ≤ d)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {μ η : ℝ} (hμ : 0 < μ) (hη : 0 ≤ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevH10Vec Ω,
      C * ‖u‖ ^ 2 ≤
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          Matrix.frobInner (compressibleViscousStress μ η (sobolevGradMatrix u x))
            (Matrix.symmPart (sobolevGradMatrix u x)) := by
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hdiv_le : 2 * μ / (d : ℝ) ≤ μ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsum : 0 ≤ μ + (η - 2 * μ / (d : ℝ)) := by linarith
  simpa only [compressibleViscousStress_eq_lameViscousStress] using
    exists_integral_lameViscousStress_coercive_H10 (Ω := Ω) hb hμ hsum

/-! #### Three-dimensional Stokes-calibrated specialization (arbitrary `d`) -/

/-- **Exact `H¹₀` 3D-calibrated deviatoric energy identity**: on any open set `Ω ⊆ ℝ^d` and
every `u ∈ H¹₀(Ω; ℝ^d)`, `2 ‖ε(u)‖² - (2 / 3) ‖div u‖² = ‖∇u‖² + (1 / 3) ‖div u‖²`. -/
public theorem newtonDeviatoricEnergy3D_H10_eq (u : SobolevH10Vec Ω) :
    2 * ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 -
        (2 / 3 : ℝ) * ‖sobolevDivL (sobolevH10VecInclL u)‖ ^ 2 =
      ‖sobolevGradL (sobolevH10VecInclL u)‖ ^ 2 +
        (1 / 3 : ℝ) * ‖sobolevDivL (sobolevH10VecInclL u)‖ ^ 2 := by
  have h := lameViscousEnergy_H10_eq 1 (-(2 / 3 : ℝ)) u
  linarith

/-- **Gradient control by 3D-calibrated deviatoric energy on `H¹₀(Ω; ℝ^d)`**: for every
`u ∈ H¹₀(Ω; ℝ^d)`, `‖∇u‖² ≤ 2 ‖ε(u)‖² - (2 / 3) ‖div u‖²`. -/
public theorem norm_sobolevGradL_sq_le_newtonDeviatoricEnergy3D_H10 (u : SobolevH10Vec Ω) :
    ‖sobolevGradL (sobolevH10VecInclL u)‖ ^ 2 ≤
      2 * ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 -
        (2 / 3 : ℝ) * ‖sobolevDivL (sobolevH10VecInclL u)‖ ^ 2 := by
  linarith [newtonDeviatoricEnergy3D_H10_eq u, sq_nonneg ‖sobolevDivL (sobolevH10VecInclL u)‖]

/-- **Full `H¹₀` coercivity of the 3D-calibrated deviatoric viscous energy**: on any bounded open
set `Ω ⊆ ℝ^d`, there exists `C > 0` such that
`C ‖u‖² ≤ 2 ‖ε(u)‖² - (2 / 3) ‖div u‖²` for every `u ∈ H¹₀(Ω; ℝ^d)`. -/
public theorem exists_newtonDeviatoricEnergy3D_coercive_H10
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevH10Vec Ω,
      C * ‖u‖ ^ 2 ≤
        2 * ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 -
          (2 / 3 : ℝ) * ‖sobolevDivL (sobolevH10VecInclL u)‖ ^ 2 := by
  simpa only [one_mul, mul_one, neg_mul, ← sub_eq_add_neg] using
    exists_lameViscousEnergy_coercive_H10 (Ω := Ω) hb zero_lt_one (lam := -(2 / 3 : ℝ))
      (by norm_num)

/-- **Exact integral representation of 3D-calibrated deviatoric dissipation on `H¹₀(Ω; ℝ^d)`**:
`∫_Ω ⟨S^{(3)}(∇u), symmPart(∇u)⟩_F = 2 ‖ε(u)‖² - (2 / 3) ‖div u‖²`. -/
public theorem integral_frobInner_newtonDeviatoricStress3D_sobolevGradMatrix_eq
    (u : SobolevH10Vec Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Matrix.frobInner (newtonDeviatoricStress3D (sobolevGradMatrix u x))
          (Matrix.symmPart (sobolevGradMatrix u x)) =
      2 * ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 -
        (2 / 3 : ℝ) * ‖sobolevDivL (sobolevH10VecInclL u)‖ ^ 2 := by
  have h := integral_frobInner_lameViscousStress_sobolevGradMatrix_eq 1 (-(2 / 3 : ℝ)) u
  simpa only [newtonDeviatoricStress3D_def, mul_one, neg_mul, ← sub_eq_add_neg] using h

/-- **Integral `H¹₀` coercivity of the 3D-calibrated deviatoric viscous dissipation**: on any
bounded open set `Ω ⊆ ℝ^d`, there exists `C > 0` such that
`C ‖u‖² ≤ ∫_Ω ⟨S^{(3)}(∇u), symmPart(∇u)⟩_F` for every `u ∈ H¹₀(Ω; ℝ^d)`. -/
public theorem exists_integral_newtonDeviatoricStress3D_coercive_H10
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevH10Vec Ω,
      C * ‖u‖ ^ 2 ≤
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          Matrix.frobInner (newtonDeviatoricStress3D (sobolevGradMatrix u x))
            (Matrix.symmPart (sobolevGradMatrix u x)) := by
  simpa only [newtonDeviatoricStress3D_def] using
    exists_integral_lameViscousStress_coercive_H10 (Ω := Ω) hb zero_lt_one
      (lam := -(2 / 3 : ℝ)) (by norm_num)

/-- **Integral `H¹₀` coercivity of the 3D-calibrated compressible viscous dissipation** for
`0 < μ` and `0 ≤ η`: on any bounded open set `Ω ⊆ ℝ^d`, there exists `C > 0` such that
`C ‖u‖² ≤ ∫_Ω ⟨τ^{(3)}_{μ,η}(∇u), symmPart(∇u)⟩_F` for every `u ∈ H¹₀(Ω; ℝ^d)`. -/
public theorem exists_integral_newtonViscousStress3D_coercive_H10
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {μ η : ℝ} (hμ : 0 < μ) (hη : 0 ≤ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevH10Vec Ω,
      C * ‖u‖ ^ 2 ≤
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          Matrix.frobInner (newtonViscousStress3D μ η (sobolevGradMatrix u x))
            (Matrix.symmPart (sobolevGradMatrix u x)) := by
  have hsum : 0 ≤ μ + (η - 2 * μ / 3) := by linarith
  simpa only [newtonViscousStress3D_eq_lameViscousStress] using
    exists_integral_lameViscousStress_coercive_H10 (Ω := Ω) hb hμ hsum

/- Non-vacuity and sharpness sanity check on the unit ball in ℝ³. -/
example :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevH10Vec (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 3))),
      C * ‖u‖ ^ 2 ≤
        ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1),
          Matrix.frobInner (compressibleViscousStress 2 1 (sobolevGradMatrix u x))
            (Matrix.symmPart (sobolevGradMatrix u x)) :=
  exists_integral_compressibleViscousStress_coercive_H10 (d := 3) (by omega)
    Metric.isBounded_ball (by norm_num) (by norm_num)

end LameViscousH10

end PaperLib.FluidMechanics

end
