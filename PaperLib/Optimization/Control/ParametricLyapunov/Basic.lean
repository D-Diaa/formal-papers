/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Optimization.Control.ParametricLyapunov.Spectral
public import PaperLib.Optimization.Control.ParametricLyapunov.SylvesterDiff

import PaperLib.Analysis.ODE.ParametricLinear
import PaperLib.Optimization.Control.Controllability.Gramian

/-!
# General Parametric Lyapunov Equations

This module develops the general theory of the continuous-time parametric algebraic Lyapunov
equation (PLE)
$$A^\top P + P A - P (B B^\top) P = -\gamma P$$
over `ℝ` on finite index types:

1. **Core definitions & basic API**: `PaperLib.Matrix.pleShiftedGramian`,
   `PaperLib.Matrix.pleSol`, `PaperLib.Matrix.pleTraceShift`, symmetry, positivity, and inverse
   identities.
2. **Existence, uniqueness & inverse Gramian representation**: equivalence with the shifted
   continuous Lyapunov equation, necessity and sufficiency of
   `-2 * PaperLib.Matrix.minRealPartEigenvalue A < γ`, and uniqueness via Lyapunov dissipation and
   observability.
3. **Smoothness, strict monotonicity, trace identities & similarity trace bound**: `C^∞` parameter
   dependence, exact derivative via `PaperLib.Matrix.pleDerivGramian`, strict Loewner monotonicity,
   trace identities, similarity trace inequality, and general derivative lower bound.
4. **Uniform derivative bound for identical real eigenvalues**: normalized derivative
   `PaperLib.Matrix.pleNormalizedDeriv`, parameterwise spectral ratio
   `PaperLib.Matrix.pleDeltaCGamma`, uniform supremum `PaperLib.Matrix.pleDeltaC`, finiteness via
   nilpotent Neumann bounds, `1 ≤ PaperLib.Matrix.pleDeltaC`, and uniform Loewner upper bound.
5. **Concrete `Fin 2` witnesses**: exact double-integrator solution `[[1, 1], [1, 2]]` at `γ = 1`
   and threshold non-existence witness at `γ = 0`.

## Main definitions

- `PaperLib.Matrix.pleShiftedGramian`: shifted-drift infinite-horizon controllability Gramian.
- `PaperLib.Matrix.pleSol`: canonical inverse-Gramian solution `(pleShiftedGramian A B γ)⁻¹`.
- `PaperLib.Matrix.pleTraceShift`: affine trace shift `2 * A.trace + (Fintype.card ι : ℝ) * γ`.
- `PaperLib.Matrix.pleDerivGramian`: derivative-Gramian matrix `U(γ)`.
- `PaperLib.Matrix.pleNormalizedDeriv`: symmetrically normalized PLE derivative
  `P(γ)^(-1/2) * P'(γ) * P(γ)^(-1/2)`.
- `PaperLib.Matrix.pleDeltaCGamma`: parameterwise spectral ratio `π(γ) * λ_max(E(γ))`.
- `PaperLib.Matrix.pleDeltaC`: uniform derivative bound constant `sSup (pleDeltaCGamma A B '' _)`.

## Main results

- `PaperLib.Matrix.pleShiftedGramian_def`, `PaperLib.Matrix.pleSol_def`,
  `PaperLib.Matrix.pleTraceShift_def`, `PaperLib.Matrix.pleTraceShift_pos`,
  `PaperLib.Matrix.isSymm_pleShiftedGramian`, `PaperLib.Matrix.isSymm_pleSol`,
  `PaperLib.Matrix.transpose_pleShiftedGramian`, `PaperLib.Matrix.transpose_pleSol`,
  `PaperLib.Matrix.posDef_pleShiftedGramian`, `PaperLib.Matrix.posDef_pleSol`,
  `PaperLib.Matrix.pleSol_mul_pleShiftedGramian`, `PaperLib.Matrix.pleShiftedGramian_mul_pleSol`.
- `PaperLib.Matrix.pleShiftedGramian_lyapunov_eq`, `PaperLib.Matrix.pleSol_eq`,
  `PaperLib.Matrix.pleSol_unique_of_posDef`, `PaperLib.Matrix.pleSol_eq_of_posDef`,
  `PaperLib.Matrix.existsUnique_posDef_ple_iff`.
- `PaperLib.Matrix.pleShiftedGramian_eq_sylvesterAddSolve`,
  `PaperLib.Matrix.contDiffAt_pleShiftedGramian`, `PaperLib.Matrix.contDiffAt_pleSol`,
  `PaperLib.Matrix.pleDerivGramian_def`, `PaperLib.Matrix.posDef_pleDerivGramian`,
  `PaperLib.Matrix.pleDerivGramian_lyapunov_eq`, `PaperLib.Matrix.hasDerivAt_pleShiftedGramian`,
  `PaperLib.Matrix.hasDerivAt_pleSol`, `PaperLib.Matrix.posDef_deriv_pleSol`,
  `PaperLib.Matrix.isSymm_deriv_pleSol`, `PaperLib.Matrix.continuousOn_deriv_pleSol`,
  `PaperLib.Matrix.posDef_pleSol_sub_pleSol_of_lt`,
  `PaperLib.Matrix.posDef_pleShiftedGramian_sub_of_lt`,
  `PaperLib.Matrix.trace_transpose_mul_pleSol_mul`,
  `PaperLib.Matrix.trace_transpose_mul_deriv_pleSol_mul`,
  `PaperLib.Matrix.trace_pleSol_mul_pleShiftedGramian`,
  `PaperLib.Matrix.pleSol_div_traceShift_le_deriv`.
- `PaperLib.Matrix.pleNormalizedDeriv_def`, `PaperLib.Matrix.pleNormalizedDeriv_eq_gramian`,
  `PaperLib.Matrix.posDef_pleNormalizedDeriv`, `PaperLib.Matrix.pleDeltaCGamma_def`,
  `PaperLib.Matrix.pleDeltaC_def`, `PaperLib.Matrix.bddAbove_pleDeltaCGamma`,
  `PaperLib.Matrix.one_le_pleDeltaC`, `PaperLib.Matrix.deriv_pleSol_le_of_forall_aeval_eq`.

## References

- Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2012, doi:10.1017/cbo9781139020411.
- Shankar Sastry, *Nonlinear Systems: Analysis, Stability, and Control*, Interdisciplinary Applied
  Mathematics, Springer, 1999, doi:10.1007/978-1-4757-3108-8.
- Nicholas J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008,
  doi:10.1137/1.9780898717778.
- Peter Benner, Jing-Rebecca Li, and Thilo Penzl, *Numerical solution of large-scale Lyapunov
  equations, Riccati equations, and linear-quadratic optimal control problems*, Numerical Linear
  Algebra with Applications 15 (2008), no. 9, 755--777, doi:10.1002/nla.622.
- W. Murray Wonham, *On a matrix Riccati equation of stochastic control*, SIAM Journal on Control
  6 (1968), no. 4, 681--697, doi:10.1137/0306044.
-/

public section

noncomputable section

open Filter Polynomial Set Topology
open scoped ContDiff Matrix MatrixOrder

section InvBridge

private lemma contDiffAt_inv_pi_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ∞ω} {M : Matrix ι ι ℝ} (hM : IsUnit M) :
    ContDiffAt ℝ m (fun x : ι → ι → ℝ ↦ fun i j ↦ (Matrix.of x)⁻¹ i j)
      (fun i j ↦ M i j) := by
  open scoped Matrix.Norms.Operator in
  let hOp : ContDiffAt ℝ m (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) M :=
    Matrix.contDiffAt_inv_of_isUnit hM
  open scoped Matrix.Norms.Operator in
  let e : (Matrix ι ι ℝ) ≃L[ℝ] (ι → ι → ℝ) := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun A i j ↦ A i j, invFun := Matrix.of,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact (e.contDiff.contDiffAt.comp M hOp).comp (fun i j ↦ M i j) e.symm.contDiff.contDiffAt

end InvBridge

open scoped _root_.Matrix.Norms.L2Operator
open _root_.Matrix

namespace PaperLib.Matrix

/-! ### 1. Core Definitions & Basic API -/

section CoreDefs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Shifted-drift infinite-horizon controllability Gramian
`infiniteControllabilityGramian (-(A + (γ / 2) • 1)) B`. -/
def pleShiftedGramian (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (γ : ℝ) : Matrix ι ι ℝ :=
  infiniteControllabilityGramian (-(A + (γ / 2) • (1 : Matrix ι ι ℝ))) B

/-- Definitional expansion of `PaperLib.Matrix.pleShiftedGramian`. -/
theorem pleShiftedGramian_def (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (γ : ℝ) :
    pleShiftedGramian A B γ =
      infiniteControllabilityGramian (-(A + (γ / 2) • (1 : Matrix ι ι ℝ))) B := by rfl

/-- Canonical inverse-Gramian candidate solution `(pleShiftedGramian A B γ)⁻¹` to the PLE. -/
def pleSol (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (γ : ℝ) : Matrix ι ι ℝ :=
  (pleShiftedGramian A B γ)⁻¹

/-- Definitional expansion of `PaperLib.Matrix.pleSol`. -/
theorem pleSol_def (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (γ : ℝ) :
    pleSol A B γ = (pleShiftedGramian A B γ)⁻¹ := by rfl

end CoreDefs

section TraceShift

variable {ι : Type*} [Fintype ι]

/-- Affine trace shift functional `2 * A.trace + (Fintype.card ι : ℝ) * γ`. -/
def pleTraceShift (A : Matrix ι ι ℝ) (γ : ℝ) : ℝ :=
  2 * A.trace + (Fintype.card ι : ℝ) * γ

/-- Definitional expansion of `PaperLib.Matrix.pleTraceShift`. -/
theorem pleTraceShift_def (A : Matrix ι ι ℝ) (γ : ℝ) :
    pleTraceShift A γ = 2 * A.trace + (Fintype.card ι : ℝ) * γ := by rfl

/-- Evaluation of `PaperLib.Matrix.pleTraceShift` on the zero matrix. -/
@[simp, grind =] theorem pleTraceShift_zero_left (γ : ℝ) :
    pleTraceShift (0 : Matrix ι ι ℝ) γ = (Fintype.card ι : ℝ) * γ := by simp [pleTraceShift_def]

/-- Evaluation of `PaperLib.Matrix.pleTraceShift` at `γ = 0`. -/
@[simp, grind =] theorem pleTraceShift_zero_right (A : Matrix ι ι ℝ) :
    pleTraceShift A 0 = 2 * A.trace := by simp [pleTraceShift_def]

/-- On a nonempty index type, `0 < pleTraceShift A γ` when `-2 * minRealPartEigenvalue A < γ`. -/
theorem pleTraceShift_pos [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ} {γ : ℝ}
    (hγ : -2 * minRealPartEigenvalue A < γ) : 0 < pleTraceShift A γ := by
  have htr := card_mul_minRealPartEigenvalue_le_trace A
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [pleTraceShift_def]; nlinarith

end TraceShift

section BasicProperties

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- With zero input matrix `B = 0`, `pleShiftedGramian A 0 γ = 0`. -/
@[simp, grind =] theorem pleShiftedGramian_zero_right (A : Matrix ι ι ℝ) (γ : ℝ) :
    pleShiftedGramian A (0 : Matrix ι κ ℝ) γ = 0 := by
  simp [pleShiftedGramian_def, infiniteControllabilityGramian_def]

/-- With zero input matrix `B = 0`, `pleSol A 0 γ = 0`. -/
@[simp, grind =] theorem pleSol_zero_right (A : Matrix ι ι ℝ) (γ : ℝ) :
    pleSol A (0 : Matrix ι κ ℝ) γ = 0 := by simp [pleSol_def]

/-- Transposing `PaperLib.Matrix.pleShiftedGramian` leaves it unchanged. -/
@[simp, grind =] theorem transpose_pleShiftedGramian (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (γ : ℝ) :
    (pleShiftedGramian A B γ)ᵀ = pleShiftedGramian A B γ := by
  rw [pleShiftedGramian_def, transpose_infiniteControllabilityGramian]

/-- `PaperLib.Matrix.pleShiftedGramian A B γ` is symmetric. -/
theorem isSymm_pleShiftedGramian (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (γ : ℝ) :
    (pleShiftedGramian A B γ).IsSymm := transpose_pleShiftedGramian A B γ

/-- Transposing `PaperLib.Matrix.pleSol` leaves it unchanged. -/
@[simp, grind =] theorem transpose_pleSol (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (γ : ℝ) :
    (pleSol A B γ)ᵀ = pleSol A B γ := by
  rw [pleSol_def, _root_.Matrix.transpose_nonsing_inv, transpose_pleShiftedGramian]

/-- `PaperLib.Matrix.pleSol A B γ` is symmetric. -/
theorem isSymm_pleSol (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (γ : ℝ) :
    (pleSol A B γ).IsSymm := transpose_pleSol A B γ

private lemma isControllable_neg_add_smul {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (hctrl : A.IsControllable B) (γ : ℝ) :
    (-(A + (γ / 2) • (1 : Matrix ι ι ℝ))).IsControllable B :=
  (isControllable_neg_matrix_iff _ B).mpr
    ((isControllable_add_smul_one_matrix_iff A B (γ / 2)).mpr hctrl)

variable [Nonempty ι]

private lemma isHurwitzStable_neg_add_smul {A : Matrix ι ι ℝ} {γ : ℝ}
    (hγ : -2 * minRealPartEigenvalue A < γ) :
    (-(A + (γ / 2) • (1 : Matrix ι ι ℝ))).IsHurwitzStable :=
  (isHurwitzStable_neg_add_smul_iff A γ).mpr hγ

/-- Under controllability and `-2 * minRealPartEigenvalue A < γ`, `pleShiftedGramian A B γ` is
positive definite. -/
theorem posDef_pleShiftedGramian {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {γ : ℝ}
    (hctrl : A.IsControllable B) (hγ : -2 * minRealPartEigenvalue A < γ) :
    (pleShiftedGramian A B γ).PosDef :=
  (isHurwitzStable_neg_add_smul hγ).posDef_infiniteControllabilityGramian
    (isControllable_neg_add_smul hctrl γ)

/-- Under controllability and `-2 * minRealPartEigenvalue A < γ`, `pleSol A B γ` is positive
definite. -/
theorem posDef_pleSol {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {γ : ℝ}
    (hctrl : A.IsControllable B) (hγ : -2 * minRealPartEigenvalue A < γ) :
    (pleSol A B γ).PosDef := (posDef_pleShiftedGramian hctrl hγ).inv

/-- Under controllability and `-2 * minRealPartEigenvalue A < γ`,
`pleSol A B γ * pleShiftedGramian A B γ = 1`. -/
theorem pleSol_mul_pleShiftedGramian {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {γ : ℝ}
    (hctrl : A.IsControllable B) (hγ : -2 * minRealPartEigenvalue A < γ) :
    pleSol A B γ * pleShiftedGramian A B γ = 1 :=
  _root_.Matrix.nonsing_inv_mul _
    ((_root_.Matrix.isUnit_iff_isUnit_det _).mp (posDef_pleShiftedGramian hctrl hγ).isUnit)

/-- Under controllability and `-2 * minRealPartEigenvalue A < γ`,
`pleShiftedGramian A B γ * pleSol A B γ = 1`. -/
theorem pleShiftedGramian_mul_pleSol {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {γ : ℝ}
    (hctrl : A.IsControllable B) (hγ : -2 * minRealPartEigenvalue A < γ) :
    pleShiftedGramian A B γ * pleSol A B γ = 1 :=
  _root_.Matrix.mul_nonsing_inv _
    ((_root_.Matrix.isUnit_iff_isUnit_det _).mp (posDef_pleShiftedGramian hctrl hγ).isUnit)

end BasicProperties

/-! ### 2. Existence, Uniqueness & Inverse Gramian Representation -/

section ExistenceUniqueness

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

private lemma ple_iff_inv_shifted_lyapunov {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {γ : ℝ}
    {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    Aᵀ * P + P * A - P * (B * Bᵀ) * P = -(γ • P) ↔
      (A + (γ / 2) • (1 : Matrix ι ι ℝ)) * P⁻¹ +
        P⁻¹ * (A + (γ / 2) • (1 : Matrix ι ι ℝ))ᵀ = B * Bᵀ := by
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hPW : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_det
  have hWP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_det
  have hexp : (A + (γ / 2) • (1 : Matrix ι ι ℝ)) * P⁻¹ +
      P⁻¹ * (A + (γ / 2) • (1 : Matrix ι ι ℝ))ᵀ = A * P⁻¹ + P⁻¹ * Aᵀ + γ • P⁻¹ := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    calc A * P⁻¹ + (γ / 2) • P⁻¹ + (P⁻¹ * Aᵀ + (γ / 2) • P⁻¹)
        = A * P⁻¹ + P⁻¹ * Aᵀ + ((γ / 2) • P⁻¹ + (γ / 2) • P⁻¹) := by abel
      _ = A * P⁻¹ + P⁻¹ * Aᵀ + γ • P⁻¹ := by rw [← add_smul, add_halves]
  rw [hexp]; constructor
  · intro hple
    have hmul := congrArg (fun M ↦ P⁻¹ * M * P⁻¹) hple
    have hL : P⁻¹ * (Aᵀ * P + P * A - P * (B * Bᵀ) * P) * P⁻¹ =
        P⁻¹ * Aᵀ + A * P⁻¹ - B * Bᵀ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        ← Matrix.mul_assoc, hWP, Matrix.one_mul]
      simp only [Matrix.mul_assoc, hPW, Matrix.mul_one]
    have hR : P⁻¹ * (-(γ • P)) * P⁻¹ = -(γ • P⁻¹) := by
      rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, hWP, Matrix.one_mul]
    rw [hL, hR] at hmul
    calc A * P⁻¹ + P⁻¹ * Aᵀ + γ • P⁻¹
        = (P⁻¹ * Aᵀ + A * P⁻¹ - B * Bᵀ) + B * Bᵀ + γ • P⁻¹ := by abel
      _ = -(γ • P⁻¹) + B * Bᵀ + γ • P⁻¹ := by rw [hmul]
      _ = B * Bᵀ := by abel
  · intro hlyap
    have hmul := congrArg (fun M ↦ P * M * P) hlyap
    have hL : P * (A * P⁻¹ + P⁻¹ * Aᵀ + γ • P⁻¹) * P = P * A + Aᵀ * P + γ • P := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Matrix.mul_assoc, hPW, Matrix.one_mul]
      simp only [Matrix.mul_assoc, hWP, Matrix.mul_one]
    rw [hL] at hmul
    exact eq_of_sub_eq_zero (by
      have h1 : Aᵀ * P + P * A - P * (B * Bᵀ) * P + γ • P = 0 := by rw [← hmul]; abel
      simpa [sub_neg_eq_add] using h1)

/-- For `-2 * minRealPartEigenvalue A < γ`, `pleShiftedGramian A B γ` solves
`(A + (γ / 2) • 1) * W + W * (A + (γ / 2) • 1)ᵀ = B * Bᵀ`. -/
theorem pleShiftedGramian_lyapunov_eq [Nonempty ι] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {γ : ℝ}
    (hγ : -2 * minRealPartEigenvalue A < γ) :
    (A + (γ / 2) • (1 : Matrix ι ι ℝ)) * pleShiftedGramian A B γ +
      pleShiftedGramian A B γ * (A + (γ / 2) • (1 : Matrix ι ι ℝ))ᵀ = B * Bᵀ := by
  have h := (isHurwitzStable_neg_add_smul hγ).mul_infiniteControllabilityGramian_add_mul_transpose B
  rw [← pleShiftedGramian_def] at h
  have hneg := congrArg Neg.neg h
  rwa [neg_neg, Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_add, neg_neg,
    neg_neg] at hneg

/-- For controllable `(A, B)` and `-2 * minRealPartEigenvalue A < γ`, `pleSol A B γ` solves
`Aᵀ * P + P * A - P * (B * Bᵀ) * P = -(γ • P)`. -/
theorem pleSol_eq [Nonempty ι] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {γ : ℝ}
    (hctrl : A.IsControllable B) (hγ : -2 * minRealPartEigenvalue A < γ) :
    Aᵀ * pleSol A B γ + pleSol A B γ * A - pleSol A B γ * (B * Bᵀ) * pleSol A B γ =
      -(γ • pleSol A B γ) := by
  have hW_inv : (pleSol A B γ)⁻¹ = pleShiftedGramian A B γ := by
    rw [pleSol_def]
    exact Matrix.nonsing_inv_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_pleShiftedGramian hctrl hγ).isUnit)
  exact (ple_iff_inv_shifted_lyapunov (posDef_pleSol hctrl hγ)).mpr
    (by rw [hW_inv]; exact pleShiftedGramian_lyapunov_eq hγ)

/-- **Uniqueness and spectral threshold necessity**: on a nonempty index type, if `(A, B)` is
controllable and `P.PosDef` solves `Aᵀ * P + P * A - P * (B * Bᵀ) * P = -(γ • P)`, then
`-2 * minRealPartEigenvalue A < γ` and `P = pleSol A B γ`. -/
theorem pleSol_unique_of_posDef [Nonempty ι] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {γ : ℝ}
    {P : Matrix ι ι ℝ} (hctrl : A.IsControllable B) (hP : P.PosDef)
    (hEq : Aᵀ * P + P * A - P * (B * Bᵀ) * P = -(γ • P)) :
    -2 * minRealPartEigenvalue A < γ ∧ P = pleSol A B γ := by
  have hlyap := (ple_iff_inv_shifted_lyapunov hP).mp hEq
  let F : Matrix ι ι ℝ := -(A + (γ / 2) • (1 : Matrix ι ι ℝ))
  have hF_obs : Fᵀ.IsObservable Bᵀ := by
    rw [isObservable_iff_isControllable_transpose, Matrix.transpose_transpose,
      Matrix.transpose_transpose]
    exact isControllable_neg_add_smul hctrl γ
  have hW_symm : P⁻¹ᵀ = P⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.inv.isHermitian.eq
  have hF_eq : F * P⁻¹ + P⁻¹ * Fᵀ = -(B * Bᵀ) := by
    dsimp only [F]; rw [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, ← neg_add, hlyap]
  have hdiss : ∀ v : ι → ℝ,
      v ⬝ᵥ P⁻¹ *ᵥ ((Fᵀ - (0 : Matrix ι κ ℝ) * Bᵀ) *ᵥ v) ≤
        -∑ s : κ, (1 / 2 : ℝ) * ((Bᵀ *ᵥ v) s) ^ 2 := fun v ↦ by
    have hM_eq : (Fᵀ)ᵀ * P⁻¹ + P⁻¹ * Fᵀ = -(B * Bᵀ) := by rwa [Matrix.transpose_transpose]
    have h2 : 2 * (v ⬝ᵥ P⁻¹ *ᵥ (Fᵀ *ᵥ v)) = v ⬝ᵥ (-(B * Bᵀ)) *ᵥ v := by
      have hsym : v ⬝ᵥ P⁻¹ *ᵥ (Fᵀ *ᵥ v) = (Fᵀ *ᵥ v) ⬝ᵥ (P⁻¹ *ᵥ v) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hW_symm, dotProduct_comm]
      calc 2 * (v ⬝ᵥ P⁻¹ *ᵥ (Fᵀ *ᵥ v))
          = (Fᵀ *ᵥ v) ⬝ᵥ (P⁻¹ *ᵥ v) + v ⬝ᵥ P⁻¹ *ᵥ (Fᵀ *ᵥ v) := by linarith
        _ = v ⬝ᵥ ((Fᵀ)ᵀ * P⁻¹ + P⁻¹ * Fᵀ) *ᵥ v := by
            rw [Matrix.add_mulVec, dotProduct_add]; congr 1
            · rw [← Matrix.vecMul_transpose Fᵀ v, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
            · rw [← Matrix.mulVec_mulVec]
        _ = v ⬝ᵥ (-(B * Bᵀ)) *ᵥ v := by rw [hM_eq]
    have hquad : v ⬝ᵥ (-(B * Bᵀ)) *ᵥ v = -∑ s : κ, ((Bᵀ *ᵥ v) s) ^ 2 := by
      rw [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose B v]; simp [dotProduct, sq]
    rw [Matrix.zero_mul, sub_zero, ← Finset.mul_sum]; linarith
  have hFT_stab : Fᵀ.IsHurwitzStable := by
    simpa only [Matrix.zero_mul, sub_zero] using
      isHurwitzStable_sub_mul_of_dissipation_of_isObservable hP.inv (fun _ ↦ by norm_num) hF_obs
        hdiss
  have hF_stab : F.IsHurwitzStable := by
    simpa [Matrix.transpose_transpose] using hFT_stab.transpose
  have hW_eq : P⁻¹ = pleShiftedGramian A B γ :=
    hF_stab.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hF_eq
  refine ⟨(isHurwitzStable_neg_add_smul_iff A γ).mp hF_stab, ?_⟩
  rw [pleSol_def, ← hW_eq]
  exact (Matrix.nonsing_inv_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit)).symm

/-- If `(A, B)` is controllable and `P.PosDef` solves
`Aᵀ * P + P * A - P * (B * Bᵀ) * P = -(γ • P)`, then `pleSol A B γ = P` (including empty `ι`).
-/
theorem pleSol_eq_of_posDef {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {γ : ℝ} {P : Matrix ι ι ℝ}
    (hctrl : A.IsControllable B) (hP : P.PosDef)
    (hEq : Aᵀ * P + P * A - P * (B * Bᵀ) * P = -(γ • P)) :
    pleSol A B γ = P := by
  by_cases hne : Nonempty ι
  · exact (pleSol_unique_of_posDef hctrl hP hEq).2.symm
  · have : IsEmpty ι := not_nonempty_iff.mp hne; exact Subsingleton.elim _ _

/-- **Existence and uniqueness criterion for the parametric Lyapunov equation**: on a nonempty
index type, for controllable `(A, B)`, there exists a unique positive-definite `P` solving
`Aᵀ * P + P * A - P * (B * Bᵀ) * P = -(γ • P)` iff `-2 * minRealPartEigenvalue A < γ`. -/
theorem existsUnique_posDef_ple_iff [Nonempty ι] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (hctrl : A.IsControllable B) (γ : ℝ) :
    (∃! P : Matrix ι ι ℝ, P.PosDef ∧ Aᵀ * P + P * A - P * (B * Bᵀ) * P = -(γ • P)) ↔
      -2 * minRealPartEigenvalue A < γ :=
  ⟨fun ⟨_, ⟨hP, hEq⟩, _⟩ ↦ (pleSol_unique_of_posDef hctrl hP hEq).1,
   fun hγ ↦ ⟨pleSol A B γ, ⟨posDef_pleSol hctrl hγ, pleSol_eq hctrl hγ⟩,
     fun _ ⟨hP, hEq⟩ ↦ (pleSol_unique_of_posDef hctrl hP hEq).2⟩⟩

end ExistenceUniqueness

/-! ### 3. Smoothness, Strict Monotonicity, Trace Identities, and Similarity Trace Bound -/

section SmoothMonoTrace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- For `-2 * minRealPartEigenvalue A < γ`, `pleShiftedGramian A B γ` equals
`sylvesterAddSolve (-(A + (γ / 2) • 1)) (-(A + (γ / 2) • 1)) (-(B * Bᵀ))`. -/
theorem pleShiftedGramian_eq_sylvesterAddSolve [Nonempty ι] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    {γ : ℝ} (hγ : -2 * minRealPartEigenvalue A < γ) :
    pleShiftedGramian A B γ =
      sylvesterAddSolve (-(A + (γ / 2) • (1 : Matrix ι ι ℝ)))
        (-(A + (γ / 2) • (1 : Matrix ι ι ℝ))) (-(B * Bᵀ)) := by
  symm
  refine sylvesterAddSolve_eq_of_eq_of_isUnit
    (IsHurwitzStable.isUnit_sylvesterAddLinearMap (isHurwitzStable_neg_add_smul hγ)) ?_
  rw [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, ← neg_add,
    pleShiftedGramian_lyapunov_eq hγ]

private lemma contDiffAt_neg_add_half_smul (A : Matrix ι ι ℝ) (γ : ℝ) :
    ContDiffAt ℝ ⊤ (fun s : ℝ ↦ -(A + (s / 2) • (1 : Matrix ι ι ℝ))) γ :=
  (contDiffAt_const.add ((contDiffAt_id.div_const 2).smul contDiffAt_const)).neg

/-- On a nonempty index type, `γ ↦ pleShiftedGramian A B γ` is `C^∞` at every
`γ > -2 * minRealPartEigenvalue A`. -/
theorem contDiffAt_pleShiftedGramian [Nonempty ι] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) {γ : ℝ}
    (hγ : -2 * minRealPartEigenvalue A < γ) :
    ContDiffAt ℝ ⊤ (pleShiftedGramian A B) γ := by
  have hsylv := contDiffAt_sylvesterAddSolve_comp (contDiffAt_neg_add_half_smul A γ)
    (contDiffAt_neg_add_half_smul A γ) (contDiffAt_const (c := -(B * Bᵀ)))
    (IsHurwitzStable.isUnit_sylvesterAddLinearMap (isHurwitzStable_neg_add_smul hγ))
  exact hsylv.congr_of_eventuallyEq <| by
    filter_upwards [isOpen_Ioi.mem_nhds hγ] with s hs
    exact pleShiftedGramian_eq_sylvesterAddSolve A B hs

private lemma contDiffAt_inv_l2Op_of_isUnit {m : ℕ∞ω} {M : Matrix ι ι ℝ} (hM : IsUnit M) :
    ContDiffAt ℝ m (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) M := by
  let e : (Matrix ι ι ℝ) ≃L[ℝ] (ι → ι → ℝ) := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun A i j ↦ A i j, invFun := Matrix.of,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact (e.symm.contDiff.contDiffAt.comp (e M) (contDiffAt_inv_pi_of_isUnit hM)).comp M
    e.contDiff.contDiffAt

/-- On a nonempty index type, for controllable `(A, B)` and `-2 * minRealPartEigenvalue A < γ`,
`γ ↦ pleSol A B γ` is `C^∞` at `γ`. -/
theorem contDiffAt_pleSol [Nonempty ι] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (hctrl : A.IsControllable B) {γ : ℝ} (hγ : -2 * minRealPartEigenvalue A < γ) :
    ContDiffAt ℝ ⊤ (pleSol A B) γ :=
  (contDiffAt_inv_l2Op_of_isUnit (posDef_pleShiftedGramian hctrl hγ).isUnit).comp γ
    (contDiffAt_pleShiftedGramian A B hγ)

/-- Derivative-Gramian matrix `U(γ)` solving
`(A + (γ / 2) • 1) * U(γ) + U(γ) * (A + (γ / 2) • 1)ᵀ = pleShiftedGramian A B γ`. -/
def pleDerivGramian (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (γ : ℝ) : Matrix ι ι ℝ :=
  sylvesterAddSolve (A + (γ / 2) • (1 : Matrix ι ι ℝ))
    (A + (γ / 2) • (1 : Matrix ι ι ℝ)) (pleShiftedGramian A B γ)

/-- Definitional expansion of `PaperLib.Matrix.pleDerivGramian`. -/
theorem pleDerivGramian_def (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (γ : ℝ) :
    pleDerivGramian A B γ =
      sylvesterAddSolve (A + (γ / 2) • (1 : Matrix ι ι ℝ))
        (A + (γ / 2) • (1 : Matrix ι ι ℝ)) (pleShiftedGramian A B γ) := by rfl

/-- With zero input matrix `B = 0`, `pleDerivGramian A 0 γ = 0`. -/
@[simp, grind =] theorem pleDerivGramian_zero_right (A : Matrix ι ι ℝ) (γ : ℝ) :
    pleDerivGramian A (0 : Matrix ι κ ℝ) γ = 0 := by simp [pleDerivGramian_def]

/-- Transposing `PaperLib.Matrix.pleDerivGramian` leaves it unchanged. -/
@[simp, grind =] theorem transpose_pleDerivGramian (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (γ : ℝ) :
    (pleDerivGramian A B γ)ᵀ = pleDerivGramian A B γ := by
  rw [pleDerivGramian_def]
  set L : Matrix ι ι ℝ := A + (γ / 2) • (1 : Matrix ι ι ℝ)
  by_cases hL : IsUnit (sylvesterAddLinearMap L L)
  · refine (sylvesterAddSolve_eq_of_eq_of_isUnit hL ?_).symm
    have hT := congrArg Matrix.transpose (mul_sylvesterAddSolve_add_of_isUnit hL
      (pleShiftedGramian A B γ))
    rwa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, transpose_pleShiftedGramian, add_comm] at hT
  · rw [sylvesterAddSolve_def, Ring.inverse_non_unit _ hL, LinearMap.zero_apply,
      Matrix.transpose_zero]

/-- `PaperLib.Matrix.pleDerivGramian A B γ` is symmetric. -/
theorem isSymm_pleDerivGramian (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (γ : ℝ) :
    (pleDerivGramian A B γ).IsSymm := transpose_pleDerivGramian A B γ

/-- For `-2 * minRealPartEigenvalue A < γ`, `pleDerivGramian A B γ` satisfies
`(A + (γ / 2) • 1) * U(γ) + U(γ) * (A + (γ / 2) • 1)ᵀ = pleShiftedGramian A B γ`. -/
theorem pleDerivGramian_lyapunov_eq [Nonempty ι] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) {γ : ℝ}
    (hγ : -2 * minRealPartEigenvalue A < γ) :
    (A + (γ / 2) • (1 : Matrix ι ι ℝ)) * pleDerivGramian A B γ +
      pleDerivGramian A B γ * (A + (γ / 2) • (1 : Matrix ι ι ℝ))ᵀ =
      pleShiftedGramian A B γ :=
  mul_sylvesterAddSolve_add_of_isUnit
    (IsHurwitzStable.isUnit_sylvesterAddLinearMap_neg (isHurwitzStable_neg_add_smul hγ))
    (pleShiftedGramian A B γ)

/-- Under controllability and `-2 * minRealPartEigenvalue A < γ`, `pleDerivGramian A B γ` is
positive definite. -/
theorem posDef_pleDerivGramian [Nonempty ι] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (hctrl : A.IsControllable B) {γ : ℝ} (hγ : -2 * minRealPartEigenvalue A < γ) :
    (pleDerivGramian A B γ).PosDef := by
  let F : Matrix ι ι ℝ := -(A + (γ / 2) • (1 : Matrix ι ι ℝ))
  have hF := isHurwitzStable_neg_add_smul hγ
  have hW_pd := posDef_pleShiftedGramian hctrl hγ
  let B₀ : Matrix ι ι ℝ := posSemidefRpow (1 / 2 : ℝ) (pleShiftedGramian A B γ)
  have hB₀_sq : B₀ * B₀ᵀ = pleShiftedGramian A B γ := by
    rw [(isSymm_posSemidefRpow (1 / 2 : ℝ) _).eq,
      posSemidefRpow_mul_posSemidefRpow hW_pd.posSemidef, add_halves,
      posSemidefRpow_one hW_pd.isHermitian]
  have hU_eq : pleDerivGramian A B γ = infiniteControllabilityGramian F B₀ := by
    rw [pleDerivGramian_def]
    refine sylvesterAddSolve_eq_of_eq_of_isUnit
      (IsHurwitzStable.isUnit_sylvesterAddLinearMap_neg hF) ?_
    have hneg := congrArg Neg.neg (hF.mul_infiniteControllabilityGramian_add_mul_transpose B₀)
    rwa [hB₀_sq, neg_neg, Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_add, neg_neg,
      neg_neg] at hneg
  have hF_ctrl : F.IsControllable B₀ := by
    rw [isControllable_iff, reachableSubmodule_def, eq_top_iff]; intro v _
    obtain ⟨w, hw⟩ := (mulVec_surjective_iff_isUnit.mpr
      (posSemidefRpow_posDef hW_pd (1 / 2 : ℝ)).isUnit) v
    exact Submodule.mem_iSup_of_mem 0 (by rw [pow_zero, Matrix.one_mul]; exact ⟨w, hw⟩)
  rw [hU_eq]; exact hF.posDef_infiniteControllabilityGramian hF_ctrl

/-- Exact derivative of `pleShiftedGramian A B`:
`HasDerivAt (pleShiftedGramian A B) (-pleDerivGramian A B γ) γ`. -/
theorem hasDerivAt_pleShiftedGramian [Nonempty ι] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) {γ : ℝ}
    (hγ : -2 * minRealPartEigenvalue A < γ) :
    HasDerivAt (pleShiftedGramian A B) (-pleDerivGramian A B γ) γ := by
  let L : ℝ → Matrix ι ι ℝ := fun s ↦ -(A + (s / 2) • (1 : Matrix ι ι ℝ))
  let L' : Matrix ι ι ℝ := -((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))
  have hL : HasDerivAt L L' γ :=
    ((((hasDerivAt_id γ).div_const 2).smul_const (1 : Matrix ι ι ℝ)).const_add A).neg
  have hsylv := hasDerivAt_sylvesterAddSolve_comp hL hL (hasDerivAt_const γ (-(B * Bᵀ)))
    (IsHurwitzStable.isUnit_sylvesterAddLinearMap (isHurwitzStable_neg_add_smul hγ))
  have hev : (fun s : ℝ ↦ sylvesterAddSolve (L s) (L s) (-(B * Bᵀ))) =ᶠ[𝓝 γ]
      pleShiftedGramian A B := by
    filter_upwards [isOpen_Ioi.mem_nhds hγ] with s hs
    exact (pleShiftedGramian_eq_sylvesterAddSolve A B hs).symm
  refine (hsylv.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hrhs : (0 : Matrix ι ι ℝ) - (L' * sylvesterAddSolve (L γ) (L γ) (-(B * Bᵀ)) +
      sylvesterAddSolve (L γ) (L γ) (-(B * Bᵀ)) * L'ᵀ) = pleShiftedGramian A B γ := by
    rw [(pleShiftedGramian_eq_sylvesterAddSolve A B hγ).symm]
    simp only [L', Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, zero_sub]
    rw [← neg_add, neg_neg, ← add_smul, add_halves, one_smul]
  rw [hrhs]
  refine sylvesterAddSolve_eq_of_eq_of_isUnit
    (IsHurwitzStable.isUnit_sylvesterAddLinearMap (isHurwitzStable_neg_add_smul hγ)) ?_
  dsimp only [L]
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.transpose_neg, Matrix.mul_neg,
    Matrix.neg_mul, neg_neg]
  exact pleDerivGramian_lyapunov_eq A B hγ

/-- Exact derivative of `pleSol A B`:
`HasDerivAt (pleSol A B) (pleSol A B γ * pleDerivGramian A B γ * pleSol A B γ) γ`. -/
theorem hasDerivAt_pleSol [Nonempty ι] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (hctrl : A.IsControllable B) {γ : ℝ} (hγ : -2 * minRealPartEigenvalue A < γ) :
    HasDerivAt (pleSol A B) (pleSol A B γ * pleDerivGramian A B γ * pleSol A B γ) γ := by
  obtain ⟨u, hu⟩ := (posDef_pleShiftedGramian hctrl hγ).isUnit
  have hinv := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq γ
    (hasDerivAt_pleShiftedGramian A B hγ) hu
  change HasDerivAt (fun s : ℝ ↦ Ring.inverse (pleShiftedGramian A B s)) _ γ at hinv
  have hfun : (fun s : ℝ ↦ Ring.inverse (pleShiftedGramian A B s)) = pleSol A B :=
    funext fun s ↦ (Matrix.nonsing_inv_eq_ringInverse _).symm
  rw [hfun] at hinv
  refine hinv.congr_deriv ?_
  have hu_inv : (↑u⁻¹ : Matrix ι ι ℝ) = pleSol A B γ := by
    rw [pleSol_def, Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, hu_inv,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg]

/-- For controllable `(A, B)` and `-2 * minRealPartEigenvalue A < γ`, `deriv (pleSol A B) γ` is
positive definite. -/
theorem posDef_deriv_pleSol [Nonempty ι] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (hctrl : A.IsControllable B) {γ : ℝ} (hγ : -2 * minRealPartEigenvalue A < γ) :
    (deriv (pleSol A B) γ).PosDef := by
  rw [(hasDerivAt_pleSol hctrl hγ).deriv]
  have hP_symm : (pleSol A B γ)ᴴ = pleSol A B γ := by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hP_inj : Function.Injective (pleSol A B γ).vecMul :=
    Matrix.vecMul_injective_iff_isUnit.mpr (posDef_pleSol hctrl hγ).isUnit
  nth_rw 2 [← hP_symm]; exact (posDef_pleDerivGramian hctrl hγ).mul_mul_conjTranspose_same hP_inj

/-- Transposing `deriv (pleSol A B) γ` leaves it unchanged (unconditionally for all `γ`). -/
@[simp, grind =] theorem transpose_deriv_pleSol (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (γ : ℝ) :
    (deriv (pleSol A B) γ)ᵀ = deriv (pleSol A B) γ := by
  by_cases hd : DifferentiableAt ℝ (pleSol A B) γ
  · let T : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
      (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toLinearMap.toContinuousLinearMap
    have hcomp : T ∘ pleSol A B = pleSol A B := by
      ext s i j; exact congrFun (congrFun (transpose_pleSol A B s) i) j
    have hT := (T.hasFDerivAt.comp_hasDerivAt γ hd.hasDerivAt).deriv
    rw [hcomp] at hT; exact hT.symm
  · rw [deriv_zero_of_not_differentiableAt hd, Matrix.transpose_zero]

/-- `deriv (pleSol A B) γ` is symmetric (unconditionally for all `γ`). -/
theorem isSymm_deriv_pleSol (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (γ : ℝ) :
    (deriv (pleSol A B) γ).IsSymm := transpose_deriv_pleSol A B γ

/-- On a nonempty index type, for controllable `(A, B)`, `deriv (pleSol A B)` is continuous on
`Set.Ioi (-2 * minRealPartEigenvalue A)`. -/
theorem continuousOn_deriv_pleSol [Nonempty ι] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (hctrl : A.IsControllable B) :
    ContinuousOn (deriv (pleSol A B)) (Set.Ioi (-2 * minRealPartEigenvalue A)) := by
  have hcd : ContDiffOn ℝ 1 (pleSol A B) (Set.Ioi (-2 * minRealPartEigenvalue A)) :=
    fun γ hγ ↦ ((contDiffAt_pleSol hctrl hγ).of_le le_top).contDiffWithinAt
  exact (hcd.deriv_of_isOpen isOpen_Ioi (by simp : (0 : ℕ∞ω) + 1 ≤ 1)).continuousOn

omit [Fintype ι] [DecidableEq ι] in
private lemma posDef_sub_of_hasDerivAt_pos [Finite ι] {f f' : ℝ → Matrix ι ι ℝ} {γ₁ γ₂ : ℝ}
    (h12 : γ₁ < γ₂) (hSymm : (f γ₂ - f γ₁).IsSymm)
    (hf : ∀ s ∈ Set.Icc γ₁ γ₂, HasDerivAt f (f' s) s)
    (hpos : ∀ s ∈ Set.Ioo γ₁ γ₂, (f' s).PosDef) : (f γ₂ - f γ₁).PosDef := by
  have := Fintype.ofFinite ι; classical
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hSymm) fun v hv ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
  let Q : Matrix ι ι ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ v ⬝ᵥ (M *ᵥ v)
      map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
      cont := continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const) }
  have hdiff : ∀ s ∈ Set.Icc γ₁ γ₂, HasDerivAt (Q ∘ f) (Q (f' s)) s := fun s hs ↦
    Q.hasFDerivAt.comp_hasDerivAt s (hf s hs)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (Q ∘ f) (fun s ↦ Q (f' s)) h12
    (fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hdiff s ⟨hs.1.le, hs.2.le⟩)
  have hξ_pos := (hpos ξ hξ).dotProduct_mulVec_pos hv
  rw [star_trivial] at hξ_pos
  exact (div_pos_iff_of_pos_right (sub_pos.mpr h12)).mp (hslope ▸ hξ_pos)

/-- Strict Loewner monotonicity of `pleSol A B`: for `-2 * minRealPartEigenvalue A < γ₁ < γ₂`,
`pleSol A B γ₂ - pleSol A B γ₁` is positive definite. -/
theorem posDef_pleSol_sub_pleSol_of_lt [Nonempty ι] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (hctrl : A.IsControllable B) {γ₁ γ₂ : ℝ} (hγ₁ : -2 * minRealPartEigenvalue A < γ₁)
    (h12 : γ₁ < γ₂) :
    (pleSol A B γ₂ - pleSol A B γ₁).PosDef :=
  posDef_sub_of_hasDerivAt_pos h12 ((isSymm_pleSol A B γ₂).sub (isSymm_pleSol A B γ₁))
    (fun s hs ↦ hasDerivAt_pleSol hctrl (hγ₁.trans_le hs.1)) fun s hs ↦ by
      rw [← (hasDerivAt_pleSol hctrl (hγ₁.trans hs.1)).deriv]
      exact posDef_deriv_pleSol hctrl (hγ₁.trans hs.1)

/-- Strict Loewner monotonicity of `pleShiftedGramian A B`: for
`-2 * minRealPartEigenvalue A < γ₁ < γ₂`, `pleShiftedGramian A B γ₁ - pleShiftedGramian A B γ₂`
is positive definite. -/
theorem posDef_pleShiftedGramian_sub_of_lt [Nonempty ι] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (hctrl : A.IsControllable B) {γ₁ γ₂ : ℝ} (hγ₁ : -2 * minRealPartEigenvalue A < γ₁)
    (h12 : γ₁ < γ₂) :
    (pleShiftedGramian A B γ₁ - pleShiftedGramian A B γ₂).PosDef := by
  have hneg : (-(pleShiftedGramian A B γ₂) - -(pleShiftedGramian A B γ₁)).PosDef :=
    posDef_sub_of_hasDerivAt_pos h12
      ((isSymm_pleShiftedGramian A B γ₂).neg.sub (isSymm_pleShiftedGramian A B γ₁).neg)
      (fun s hs ↦ by
        simpa using (hasDerivAt_pleShiftedGramian A B (hγ₁.trans_le hs.1)).neg)
      (fun s hs ↦ posDef_pleDerivGramian hctrl (hγ₁.trans hs.1))
  simpa [sub_neg_eq_add, neg_add_eq_sub] using hneg

/-- **First PLE trace identity**: `(Bᵀ * pleSol A B γ * B).trace = pleTraceShift A γ`. -/
theorem trace_transpose_mul_pleSol_mul [Nonempty ι] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (hctrl : A.IsControllable B) {γ : ℝ} (hγ : -2 * minRealPartEigenvalue A < γ) :
    (Bᵀ * pleSol A B γ * B).trace = pleTraceShift A γ := by
  let P := pleSol A B γ; let W := pleShiftedGramian A B γ
  have htr := congrArg (fun M ↦ (P * M).trace) (pleShiftedGramian_lyapunov_eq (B := B) hγ)
  have hL1 : (P * ((A + (γ / 2) • (1 : Matrix ι ι ℝ)) * W)).trace =
      (A + (γ / 2) • (1 : Matrix ι ι ℝ)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, pleShiftedGramian_mul_pleSol hctrl hγ,
      Matrix.one_mul]
  have hL2 : (P * (W * (A + (γ / 2) • (1 : Matrix ι ι ℝ))ᵀ)).trace =
      (A + (γ / 2) • (1 : Matrix ι ι ℝ)).trace := by
    rw [← Matrix.mul_assoc, pleSol_mul_pleShiftedGramian hctrl hγ, Matrix.one_mul,
      Matrix.trace_transpose]
  have hL3 : (A + (γ / 2) • (1 : Matrix ι ι ℝ)).trace =
      A.trace + (Fintype.card ι : ℝ) * (γ / 2) := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm]
  have hR : (P * (B * Bᵀ)).trace = (Bᵀ * P * B).trace := by
    rw [Matrix.trace_mul_comm P (B * Bᵀ), Matrix.mul_assoc, Matrix.trace_mul_comm B]
  rw [Matrix.mul_add, Matrix.trace_add, hL1, hL2, hL3, hR] at htr
  rw [pleTraceShift_def]; linarith

/-- **Second PLE trace identity**: `(Bᵀ * deriv (pleSol A B) γ * B).trace = Fintype.card ι`. -/
theorem trace_transpose_mul_deriv_pleSol_mul [Nonempty ι] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (hctrl : A.IsControllable B) {γ : ℝ} (hγ : -2 * minRealPartEigenvalue A < γ) :
    (Bᵀ * deriv (pleSol A B) γ * B).trace = (Fintype.card ι : ℝ) := by
  let L : Matrix ι ι ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ (Bᵀ * M * B).trace
      map_add' := fun M N ↦ by rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c M ↦ by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
          RingHom.id_apply]
      cont := by simp only [Matrix.trace, Matrix.diag]; fun_prop }
  have h1 : HasDerivAt (fun s : ℝ ↦ (Bᵀ * pleSol A B s * B).trace)
      (Bᵀ * deriv (pleSol A B) γ * B).trace γ := by
    have hd := L.hasFDerivAt.comp_hasDerivAt γ (hasDerivAt_pleSol hctrl hγ)
    rwa [← (hasDerivAt_pleSol hctrl hγ).deriv] at hd
  have h2 : HasDerivAt (fun s : ℝ ↦ pleTraceShift A s) (Fintype.card ι : ℝ) γ := by
    simpa [pleTraceShift_def] using
      ((hasDerivAt_id γ).const_mul (Fintype.card ι : ℝ)).const_add (2 * A.trace)
  have hev : (fun s : ℝ ↦ (Bᵀ * pleSol A B s * B).trace) =ᶠ[𝓝 γ] pleTraceShift A := by
    filter_upwards [isOpen_Ioi.mem_nhds hγ] with s hs
    exact trace_transpose_mul_pleSol_mul hctrl hs
  exact (h1.congr_of_eventuallyEq hev.symm).unique h2

private lemma posSemidefRpow_half_mul_neg_half {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    posSemidefRpow (1 / 2 : ℝ) M * posSemidefRpow (-1 / 2 : ℝ) M = 1 := by
  rw [posSemidefRpow_mul_posSemidefRpow hM.posSemidef, show (1 / 2 : ℝ) + -1 / 2 = 0 by norm_num,
    posSemidefRpow_zero_of_posDef hM]

private lemma posSemidefRpow_neg_half_mul_half {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    posSemidefRpow (-1 / 2 : ℝ) M * posSemidefRpow (1 / 2 : ℝ) M = 1 := by
  rw [posSemidefRpow_mul_posSemidefRpow hM.posSemidef, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
    posSemidefRpow_zero_of_posDef hM]

private lemma posSemidefRpow_half_sq {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    posSemidefRpow (1 / 2 : ℝ) M * posSemidefRpow (1 / 2 : ℝ) M = M := by
  rw [posSemidefRpow_mul_posSemidefRpow hM.posSemidef, add_halves,
    posSemidefRpow_one hM.isHermitian]

private lemma posSemidefRpow_neg_half_sq {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    posSemidefRpow (-1 / 2 : ℝ) M * posSemidefRpow (-1 / 2 : ℝ) M = M⁻¹ := by
  rw [posSemidefRpow_mul_posSemidefRpow hM.posSemidef,
    show (-1 / 2 : ℝ) + -1 / 2 = -1 by norm_num, posSemidefRpow_eq_rpow_of_posDef hM,
    ← CFC.inverse_eq_rpow_neg_one hM.isStrictlyPositive, Matrix.nonsing_inv_eq_ringInverse]

private lemma posSemidefRpow_one_mul_neg_half {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    M * posSemidefRpow (-1 / 2 : ℝ) M = posSemidefRpow (1 / 2 : ℝ) M := by
  conv_lhs => lhs; rw [← posSemidefRpow_one hM.isHermitian]
  rw [posSemidefRpow_mul_posSemidefRpow hM.posSemidef, show (1 : ℝ) + -1 / 2 = 1 / 2 by norm_num]

private lemma posSemidefRpow_neg_half_mul_one {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    posSemidefRpow (-1 / 2 : ℝ) M * M = posSemidefRpow (1 / 2 : ℝ) M := by
  conv_lhs => rhs; rw [← posSemidefRpow_one hM.isHermitian]
  rw [posSemidefRpow_mul_posSemidefRpow hM.posSemidef, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]

private lemma trace_ple_sim_mul_transpose [Nonempty ι] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (hctrl : A.IsControllable B) {γ : ℝ} (hγ : -2 * minRealPartEigenvalue A < γ) :
    ((posSemidefRpow (1 / 2 : ℝ) (pleSol A B γ) * A *
        posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ)) *
      (posSemidefRpow (1 / 2 : ℝ) (pleSol A B γ) * A *
        posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ))ᵀ).trace =
      (pleSol A B γ * A * pleShiftedGramian A B γ * Aᵀ).trace := by
  have hP := posDef_pleSol hctrl hγ
  have hPnh_sq : posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ) *
      posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ) = pleShiftedGramian A B γ := by
    rw [posSemidefRpow_neg_half_sq hP, pleSol_def]
    exact Matrix.nonsing_inv_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_pleShiftedGramian hctrl hγ).isUnit)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_posSemidefRpow _ _).eq,
    (isSymm_posSemidefRpow _ _).eq]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (posSemidefRpow (1 / 2 : ℝ) (pleSol A B γ))]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc A, hPnh_sq, Matrix.mul_assoc _ (posSemidefRpow (1 / 2 : ℝ) (pleSol A B γ)),
    posSemidefRpow_half_sq hP, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **Similarity trace bound**: for controllable `(A, B)` and `-2 * minRealPartEigenvalue A < γ`,
`(pleSol A B γ * A * pleShiftedGramian A B γ * Aᵀ).trace ≤
  ((Fintype.card ι - 1 : ℝ) / (2 * Fintype.card ι)) * (pleTraceShift A γ) ^ 2 +
    (2 / (Fintype.card ι : ℝ)) * A.trace ^ 2 - (A ^ 2).trace`. -/
theorem trace_pleSol_mul_pleShiftedGramian [Nonempty ι] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (hctrl : A.IsControllable B) {γ : ℝ} (hγ : -2 * minRealPartEigenvalue A < γ) :
    (pleSol A B γ * A * pleShiftedGramian A B γ * Aᵀ).trace ≤
      ((Fintype.card ι - 1 : ℝ) / (2 * Fintype.card ι)) * (pleTraceShift A γ) ^ 2 +
        (2 / (Fintype.card ι : ℝ)) * A.trace ^ 2 - (A ^ 2).trace := by
  have hP := posDef_pleSol hctrl hγ
  let Ph := posSemidefRpow (1 / 2 : ℝ) (pleSol A B γ)
  let Pnh := posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ)
  have hPh_symm : Phᵀ = Ph := isSymm_posSemidefRpow _ _
  have hPnh_symm : Pnhᵀ = Pnh := isSymm_posSemidefRpow _ _
  have hPh_nh := posSemidefRpow_half_mul_neg_half hP
  have hPnh_h := posSemidefRpow_neg_half_mul_half hP
  let A₁ := Ph * A * Pnh; let M := Ph * (B * Bᵀ) * Ph
  have hM_psd : M.PosSemidef := by
    have hBB : (B * Bᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose B
    exact PosSemidef.congr_isSymm hBB hPh_symm
  have hA₁_symm_eq : A₁ + A₁ᵀ = M - γ • (1 : Matrix ι ι ℝ) := by
    have hcongr := congrArg (fun X ↦ Pnh * X * Pnh) (pleSol_eq hctrl hγ)
    have hA₁T : A₁ᵀ = Pnh * Aᵀ * Ph := by
      simp only [A₁, Matrix.transpose_mul, hPh_symm, hPnh_symm, Matrix.mul_assoc]
    have hL : Pnh * (Aᵀ * pleSol A B γ + pleSol A B γ * A -
        pleSol A B γ * (B * Bᵀ) * pleSol A B γ) * Pnh = A₁ᵀ + A₁ - M := by
      calc Pnh * (Aᵀ * pleSol A B γ + pleSol A B γ * A -
            pleSol A B γ * (B * Bᵀ) * pleSol A B γ) * Pnh
          = Pnh * Aᵀ * (pleSol A B γ * Pnh) + (Pnh * pleSol A B γ) * A * Pnh -
              (Pnh * pleSol A B γ) * (B * Bᵀ) * (pleSol A B γ * Pnh) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
              Matrix.mul_assoc]
        _ = Pnh * Aᵀ * Ph + Ph * A * Pnh - Ph * (B * Bᵀ) * Ph := by
            rw [posSemidefRpow_one_mul_neg_half hP, posSemidefRpow_neg_half_mul_one hP]
        _ = A₁ᵀ + A₁ - M := by rw [← hA₁T]
    have hR : Pnh * (-(γ • pleSol A B γ)) * Pnh = -(γ • (1 : Matrix ι ι ℝ)) := by
      rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
        posSemidefRpow_neg_half_mul_one hP, hPh_nh]
    rw [hL, hR] at hcongr
    calc A₁ + A₁ᵀ = A₁ᵀ + A₁ - M + M := by abel
      _ = -(γ • (1 : Matrix ι ι ℝ)) + M := by rw [hcongr]
      _ = M - γ • (1 : Matrix ι ι ℝ) := by abel
  have htr_symm : ((A₁ + A₁ᵀ) ^ 2).trace =
      2 * (pleSol A B γ * A * pleShiftedGramian A B γ * Aᵀ).trace + 2 * (A ^ 2).trace := by
    have hexp : (A₁ + A₁ᵀ) ^ 2 = A₁ ^ 2 + A₁ * A₁ᵀ + A₁ᵀ * A₁ + (A₁ᵀ) ^ 2 := by
      simp only [sq, Matrix.add_mul, Matrix.mul_add]; abel
    have hA2 : (A₁ ^ 2).trace = (A ^ 2).trace := by
      have hsq1 : A₁ ^ 2 = Ph * (A * A) * Pnh := by
        calc A₁ ^ 2 = Ph * A * (Pnh * Ph) * A * Pnh := by simp only [sq, A₁, Matrix.mul_assoc]
          _ = Ph * (A * A) * Pnh := by rw [hPnh_h, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hsq1, Matrix.trace_mul_cycle, hPnh_h, Matrix.one_mul, sq]
    rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm A₁ᵀ,
      ← Matrix.transpose_pow, Matrix.trace_transpose, trace_ple_sim_mul_transpose hctrl hγ, hA2]
    ring
  let π := pleTraceShift A γ
  have hM_tr : M.trace = π := by
    calc M.trace = ((B * Bᵀ) * (Ph * Ph)).trace := by
          dsimp only [M]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
          exact Matrix.trace_mul_comm _ _
      _ = (Bᵀ * pleSol A B γ * B).trace := by
          rw [posSemidefRpow_half_sq hP, Matrix.mul_assoc, Matrix.trace_mul_comm B]
      _ = π := trace_transpose_mul_pleSol_mul hctrl hγ
  have hM_sq_le := trace_mul_self_le_sq_trace_of_posSemidef hM_psd
  rw [hM_tr] at hM_sq_le
  have hrhs_tr : ((M - γ • (1 : Matrix ι ι ℝ)) ^ 2).trace =
      (M * M).trace - 2 * γ * π + (Fintype.card ι : ℝ) * γ ^ 2 := by
    have hexp : (M - γ • (1 : Matrix ι ι ℝ)) ^ 2 =
        M * M - (2 * γ) • M + (γ ^ 2) • (1 : Matrix ι ι ℝ) := by
      ext i j; simp [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_apply]; ring
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, smul_eq_mul, smul_eq_mul, hM_tr]; ring
  let trT := (pleSol A B γ * A * pleShiftedGramian A B γ * Aᵀ).trace
  have hcomb : 2 * trT + 2 * (A ^ 2).trace ≤
      π ^ 2 - 2 * γ * π + (Fintype.card ι : ℝ) * γ ^ 2 := by
    change 2 * (pleSol A B γ * A * pleShiftedGramian A B γ * Aᵀ).trace + 2 * (A ^ 2).trace ≤ _
    rw [← htr_symm, hA₁_symm_eq, hrhs_tr]; linarith
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hγ_eq : γ = (π - 2 * A.trace) / (Fintype.card ι : ℝ) := by
    dsimp only [π]; rw [pleTraceShift_def]; field_simp [hn]; ring
  rw [hγ_eq] at hcomb
  have hident : (π ^ 2 - 2 * ((π - 2 * A.trace) / (Fintype.card ι : ℝ)) * π +
      (Fintype.card ι : ℝ) * ((π - 2 * A.trace) / (Fintype.card ι : ℝ)) ^ 2) / 2 =
      ((Fintype.card ι - 1 : ℝ) / (2 * Fintype.card ι)) * π ^ 2 +
        (2 / (Fintype.card ι : ℝ)) * A.trace ^ 2 := by
    field_simp [hn]; ring
  change trT ≤ _; linarith

end SmoothMonoTrace

/-! ### 4. Uniform Derivative Bound for Identical Real Eigenvalues -/

section UniformDerivativeBound

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Symmetrically normalized PLE derivative `P(γ)^(-1/2) * P'(γ) * P(γ)^(-1/2)`. -/
def pleNormalizedDeriv (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (γ : ℝ) : Matrix ι ι ℝ :=
  posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ) * deriv (pleSol A B) γ *
    posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ)

/-- Definitional expansion of `PaperLib.Matrix.pleNormalizedDeriv`. -/
theorem pleNormalizedDeriv_def (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (γ : ℝ) :
    pleNormalizedDeriv A B γ =
      posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ) * deriv (pleSol A B) γ *
        posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ) := by rfl

/-- With zero input matrix `B = 0`, `pleNormalizedDeriv A 0 γ = 0`. -/
@[simp, grind =] theorem pleNormalizedDeriv_zero_right (A : Matrix ι ι ℝ) (γ : ℝ) :
    pleNormalizedDeriv A (0 : Matrix ι κ ℝ) γ = 0 := by
  have hfun : pleSol A (0 : Matrix ι κ ℝ) = fun _ ↦ 0 := funext (pleSol_zero_right A)
  rw [pleNormalizedDeriv_def, hfun, deriv_const]; simp

/-- Transposing `PaperLib.Matrix.pleNormalizedDeriv` leaves it unchanged (unconditionally for all
`γ`). -/
@[simp, grind =] theorem transpose_pleNormalizedDeriv (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (γ : ℝ) : (pleNormalizedDeriv A B γ)ᵀ = pleNormalizedDeriv A B γ := by
  rw [pleNormalizedDeriv_def, Matrix.transpose_mul, Matrix.transpose_mul,
    (isSymm_posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ)).eq, transpose_deriv_pleSol,
    Matrix.mul_assoc]

/-- `PaperLib.Matrix.pleNormalizedDeriv A B γ` is symmetric (unconditionally for all `γ`). -/
theorem isSymm_pleNormalizedDeriv (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (γ : ℝ) :
    (pleNormalizedDeriv A B γ).IsSymm := transpose_pleNormalizedDeriv A B γ

/-- `PaperLib.Matrix.pleNormalizedDeriv A B γ` is Hermitian (unconditionally for all `γ`). -/
theorem isHermitian_pleNormalizedDeriv (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (γ : ℝ) :
    (pleNormalizedDeriv A B γ).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_pleNormalizedDeriv A B γ)

private lemma conj_pow_eq_zero_of_pow_eq_zero {Ph Pnh M : Matrix ι ι ℝ} (hinv : Pnh * Ph = 1)
    {k : ℕ} (hk : 0 < k) (hM : M ^ k = 0) : (Ph * M * Pnh) ^ k = 0 := by
  have hgen : ∀ m : ℕ, 0 < m → (Ph * M * Pnh) ^ m = Ph * M ^ m * Pnh := fun m hm ↦ by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, ih (Nat.succ_pos r)]
      calc Ph * M ^ (r + 1) * Pnh * (Ph * M * Pnh)
          = Ph * M ^ (r + 1) * (Pnh * Ph) * M * Pnh := by simp only [Matrix.mul_assoc]
        _ = Ph * (M ^ (r + 1) * M) * Pnh := by
            rw [hinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Ph * M ^ (r + 1 + 1) * Pnh := by rw [← pow_succ]
  rw [hgen k hk, hM, Matrix.mul_zero, Matrix.zero_mul]

variable [Nonempty ι]

private lemma posSemidefRpow_neg_half_pleShiftedGramian {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (hctrl : A.IsControllable B) {γ : ℝ} (hγ : -2 * minRealPartEigenvalue A < γ) :
    posSemidefRpow (-1 / 2 : ℝ) (pleShiftedGramian A B γ) =
      posSemidefRpow (1 / 2 : ℝ) (pleSol A B γ) := by
  let W := pleShiftedGramian A B γ; let P := pleSol A B γ
  have hW := posDef_pleShiftedGramian hctrl hγ; have hP := posDef_pleSol hctrl hγ
  have hR_eq := (CFC.sqrt_eq_iff P (posSemidefRpow (-1 / 2 : ℝ) W) hP.posSemidef.nonneg
    (posSemidefRpow_posDef hW (-1 / 2 : ℝ)).posSemidef.nonneg).mpr (posSemidefRpow_neg_half_sq hW)
  have hQ_eq := (CFC.sqrt_eq_iff P (posSemidefRpow (1 / 2 : ℝ) P) hP.posSemidef.nonneg
    (posSemidefRpow_posDef hP (1 / 2 : ℝ)).posSemidef.nonneg).mpr (posSemidefRpow_half_sq hP)
  exact hR_eq.symm.trans hQ_eq

/-- On a nonempty index type, for controllable `(A, B)` and `-2 * minRealPartEigenvalue A < γ`,
`pleNormalizedDeriv A B γ` equals
`posSemidefRpow (-1 / 2 : ℝ) (pleShiftedGramian A B γ) * pleDerivGramian A B γ *
  posSemidefRpow (-1 / 2 : ℝ) (pleShiftedGramian A B γ)`. -/
theorem pleNormalizedDeriv_eq_gramian {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (hctrl : A.IsControllable B) {γ : ℝ} (hγ : -2 * minRealPartEigenvalue A < γ) :
    pleNormalizedDeriv A B γ =
      posSemidefRpow (-1 / 2 : ℝ) (pleShiftedGramian A B γ) * pleDerivGramian A B γ *
        posSemidefRpow (-1 / 2 : ℝ) (pleShiftedGramian A B γ) := by
  have hP := posDef_pleSol hctrl hγ
  rw [pleNormalizedDeriv_def, (hasDerivAt_pleSol hctrl hγ).deriv,
    posSemidefRpow_neg_half_pleShiftedGramian hctrl hγ]
  calc posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ) *
        (pleSol A B γ * pleDerivGramian A B γ * pleSol A B γ) *
        posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ)
      = (posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ) * pleSol A B γ) * pleDerivGramian A B γ *
          (pleSol A B γ * posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ)) := by
        simp only [Matrix.mul_assoc]
    _ = posSemidefRpow (1 / 2 : ℝ) (pleSol A B γ) * pleDerivGramian A B γ *
          posSemidefRpow (1 / 2 : ℝ) (pleSol A B γ) := by
        rw [posSemidefRpow_neg_half_mul_one hP, posSemidefRpow_one_mul_neg_half hP]

/-- On a nonempty index type, for controllable `(A, B)` and `-2 * minRealPartEigenvalue A < γ`,
`pleNormalizedDeriv A B γ` is positive definite. -/
theorem posDef_pleNormalizedDeriv {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (hctrl : A.IsControllable B) {γ : ℝ} (hγ : -2 * minRealPartEigenvalue A < γ) :
    (pleNormalizedDeriv A B γ).PosDef := by
  let Pnh := posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ)
  have hPnh_symm : Pnhᴴ = Pnh := by
    show Pnhᴴ = Pnh; rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_posSemidefRpow _ _
  have hPnh_inj : Function.Injective Pnh.vecMul := Matrix.vecMul_injective_iff_isUnit.mpr
    (posSemidefRpow_posDef (posDef_pleSol hctrl hγ) (-1 / 2 : ℝ)).isUnit
  rw [pleNormalizedDeriv_def]; change (Pnh * deriv (pleSol A B) γ * Pnh).PosDef
  nth_rw 2 [← hPnh_symm]; exact (posDef_deriv_pleSol hctrl hγ).mul_mul_conjTranspose_same hPnh_inj

private lemma pleSol_normalized_deriv_lyapunov {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (hctrl : A.IsControllable B) {γ : ℝ} (hγ : -2 * minRealPartEigenvalue A < γ) :
    let Ph := posSemidefRpow (1 / 2 : ℝ) (pleSol A B γ)
    let Pnh := posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ)
    let A₁ := Ph * A * Pnh
    (-A₁ - (γ / 2) • (1 : Matrix ι ι ℝ)) * pleNormalizedDeriv A B γ +
      pleNormalizedDeriv A B γ * (-A₁ - (γ / 2) • (1 : Matrix ι ι ℝ))ᵀ = -1 := by
  intro Ph Pnh A₁
  have hP := posDef_pleSol hctrl hγ
  have hPh_nh := posSemidefRpow_half_mul_neg_half hP
  have hPnh_h := posSemidefRpow_neg_half_mul_half hP
  have hE_eq : pleNormalizedDeriv A B γ = Ph * pleDerivGramian A B γ * Ph := by
    rw [pleNormalizedDeriv_eq_gramian hctrl hγ, posSemidefRpow_neg_half_pleShiftedGramian hctrl hγ]
  have hcongr := congrArg (fun X ↦ -(Ph * X * Ph)) (pleDerivGramian_lyapunov_eq A B hγ)
  have hA₁_shift : -A₁ - (γ / 2) • (1 : Matrix ι ι ℝ) =
      -(Ph * (A + (γ / 2) • (1 : Matrix ι ι ℝ)) * Pnh) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hPh_nh, neg_add, sub_eq_add_neg]
  have hA₁T_shift : (-A₁ - (γ / 2) • (1 : Matrix ι ι ℝ))ᵀ =
      -(Pnh * (A + (γ / 2) • (1 : Matrix ι ι ℝ))ᵀ * Ph) := by
    rw [hA₁_shift, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
      (isSymm_posSemidefRpow (1 / 2 : ℝ) (pleSol A B γ)).eq,
      (isSymm_posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ)).eq, Matrix.mul_assoc]
  have hL : -(Ph * ((A + (γ / 2) • (1 : Matrix ι ι ℝ)) * pleDerivGramian A B γ +
      pleDerivGramian A B γ * (A + (γ / 2) • (1 : Matrix ι ι ℝ))ᵀ) * Ph) =
      (-A₁ - (γ / 2) • (1 : Matrix ι ι ℝ)) * pleNormalizedDeriv A B γ +
        pleNormalizedDeriv A B γ * (-A₁ - (γ / 2) • (1 : Matrix ι ι ℝ))ᵀ := by
    rw [hA₁T_shift, hA₁_shift, hE_eq, Matrix.mul_add Ph, Matrix.add_mul _ _ Ph]
    have h1 : Ph * ((A + (γ / 2) • 1) * pleDerivGramian A B γ) * Ph =
        (Ph * (A + (γ / 2) • 1) * Pnh) * (Ph * pleDerivGramian A B γ * Ph) := by
      calc Ph * ((A + (γ / 2) • 1) * pleDerivGramian A B γ) * Ph
          = Ph * (A + (γ / 2) • 1) * (Pnh * Ph) * pleDerivGramian A B γ * Ph := by
            rw [hPnh_h]; simp only [Matrix.mul_assoc, Matrix.mul_one]
        _ = (Ph * (A + (γ / 2) • 1) * Pnh) * (Ph * pleDerivGramian A B γ * Ph) := by
            simp only [Matrix.mul_assoc]
    have h2 : Ph * (pleDerivGramian A B γ * (A + (γ / 2) • 1)ᵀ) * Ph =
        (Ph * pleDerivGramian A B γ * Ph) * (Pnh * (A + (γ / 2) • 1)ᵀ * Ph) := by
      calc Ph * (pleDerivGramian A B γ * (A + (γ / 2) • 1)ᵀ) * Ph
          = Ph * pleDerivGramian A B γ * (Ph * Pnh) * (A + (γ / 2) • 1)ᵀ * Ph := by
            rw [hPh_nh]; simp only [Matrix.mul_assoc, Matrix.mul_one]
        _ = (Ph * pleDerivGramian A B γ * Ph) * (Pnh * (A + (γ / 2) • 1)ᵀ * Ph) := by
            simp only [Matrix.mul_assoc]
    rw [h1, h2, neg_add, Matrix.neg_mul, Matrix.mul_neg]
  have hR : -(Ph * pleShiftedGramian A B γ * Ph) = -1 := by
    have hPnh_sq : Pnh * Pnh = pleShiftedGramian A B γ := by
      rw [posSemidefRpow_neg_half_sq hP, pleSol_def]
      exact Matrix.nonsing_inv_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_pleShiftedGramian hctrl hγ).isUnit)
    rw [← hPnh_sq]
    calc -(Ph * (Pnh * Pnh) * Ph) = -((Ph * Pnh) * (Pnh * Ph)) := by simp only [Matrix.mul_assoc]
      _ = -1 := by rw [hPh_nh, hPnh_h, Matrix.mul_one]
  rwa [hL, hR] at hcongr

/-- **General PLE derivative lower bound**: on a nonempty index type, for controllable `(A, B)` and
`-2 * minRealPartEigenvalue A < γ`, `(1 / pleTraceShift A γ) • pleSol A B γ ≤ deriv (pleSol A B) γ`.
-/
theorem pleSol_div_traceShift_le_deriv {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (hctrl : A.IsControllable B) {γ : ℝ} (hγ : -2 * minRealPartEigenvalue A < γ) :
    (1 / pleTraceShift A γ) • pleSol A B γ ≤ deriv (pleSol A B) γ := by
  let Ph := posSemidefRpow (1 / 2 : ℝ) (pleSol A B γ)
  let Pnh := posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ)
  let E := pleNormalizedDeriv A B γ; let π := pleTraceShift A γ
  have hP := posDef_pleSol hctrl hγ; have hπ : 0 < π := pleTraceShift_pos hγ
  have hE_pd := posDef_pleNormalizedDeriv hctrl hγ
  have hE_det : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det E).mp hE_pd.isUnit
  have hE_tr : E⁻¹.trace = π := by
    let A₁ := Ph * A * Pnh
    have hmul := congrArg (fun X ↦ (X * E⁻¹).trace) (pleSol_normalized_deriv_lyapunov hctrl hγ)
    have hA₁_tr : A₁.trace = A.trace := by
      dsimp only [A₁]
      rw [Matrix.trace_mul_cycle, posSemidefRpow_neg_half_mul_half hP, Matrix.one_mul]
    have hT1 : ((-A₁ - (γ / 2) • (1 : Matrix ι ι ℝ)) * E * E⁻¹).trace =
        -A.trace - (Fintype.card ι : ℝ) * (γ / 2) := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv E hE_det, Matrix.mul_one, Matrix.trace_sub,
        Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
        mul_comm (Fintype.card ι : ℝ), hA₁_tr]
    have hT2 : (E * (-A₁ - (γ / 2) • (1 : Matrix ι ι ℝ))ᵀ * E⁻¹).trace =
        -A.trace - (Fintype.card ι : ℝ) * (γ / 2) := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul E hE_det,
        Matrix.one_mul, Matrix.trace_transpose, Matrix.trace_sub, Matrix.trace_neg,
        Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm (Fintype.card ι : ℝ), hA₁_tr]
    rw [Matrix.add_mul, Matrix.trace_add, hT1, hT2, Matrix.neg_mul, Matrix.one_mul,
      Matrix.trace_neg] at hmul
    dsimp only [π]; rw [pleTraceShift_def]; linarith
  have hEinv_le : E⁻¹ ≤ π • (1 : Matrix ι ι ℝ) := by
    rw [← hE_tr]; exact PosSemidef.le_trace_smul_one_of_real hE_pd.inv.posSemidef
  have hcongr_E := loewner_congr_isSymm hEinv_le (isSymm_posSemidefRpow (1 / 2 : ℝ) E)
  have hE_lhs : posSemidefRpow (1 / 2 : ℝ) E * E⁻¹ * posSemidefRpow (1 / 2 : ℝ) E = 1 := by
    rw [← posSemidefRpow_neg_half_sq hE_pd, ← Matrix.mul_assoc,
      posSemidefRpow_half_mul_neg_half hE_pd, Matrix.one_mul,
      posSemidefRpow_neg_half_mul_half hE_pd]
  have hE_rhs : posSemidefRpow (1 / 2 : ℝ) E * (π • (1 : Matrix ι ι ℝ)) *
      posSemidefRpow (1 / 2 : ℝ) E = π • E := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, posSemidefRpow_half_sq hE_pd]
  rw [hE_lhs, hE_rhs] at hcongr_E
  have h1_le_E : (1 / π) • (1 : Matrix ι ι ℝ) ≤ E := by
    rw [Matrix.le_iff]
    simpa [smul_sub, smul_smul, inv_mul_cancel₀ hπ.ne', one_smul] using
      (Matrix.le_iff.mp hcongr_E).smul (inv_nonneg.mpr hπ.le)
  have hcongr_P := loewner_congr_isSymm h1_le_E (isSymm_posSemidefRpow (1 / 2 : ℝ) (pleSol A B γ))
  have hP_lhs : Ph * ((1 / π) • (1 : Matrix ι ι ℝ)) * Ph = (1 / π) • pleSol A B γ := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, posSemidefRpow_half_sq hP]
  have hP_rhs : Ph * E * Ph = deriv (pleSol A B) γ := by
    dsimp only [E, Ph]; rw [pleNormalizedDeriv_def]
    calc Ph * (Pnh * deriv (pleSol A B) γ * Pnh) * Ph
        = (Ph * Pnh) * deriv (pleSol A B) γ * (Pnh * Ph) := by simp only [Matrix.mul_assoc]
      _ = deriv (pleSol A B) γ := by
        rw [posSemidefRpow_half_mul_neg_half hP, posSemidefRpow_neg_half_mul_half hP,
          Matrix.one_mul, Matrix.mul_one]
  rwa [hP_lhs, hP_rhs] at hcongr_P

/-- Parameterwise spectral ratio `pleTraceShift A γ * λ_max(pleNormalizedDeriv A B γ)`. -/
def pleDeltaCGamma (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (γ : ℝ) : ℝ :=
  pleTraceShift A γ * (isHermitian_pleNormalizedDeriv A B γ).maxEigenvalue

/-- Definitional expansion of `PaperLib.Matrix.pleDeltaCGamma`. -/
theorem pleDeltaCGamma_def (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (γ : ℝ) :
    pleDeltaCGamma A B γ =
      pleTraceShift A γ * (isHermitian_pleNormalizedDeriv A B γ).maxEigenvalue := by rfl

/-- With zero input matrix `B = 0`, `pleDeltaCGamma A 0 γ = 0`. -/
@[simp, grind =] theorem pleDeltaCGamma_zero_right (A : Matrix ι ι ℝ) (γ : ℝ) :
    pleDeltaCGamma A (0 : Matrix ι κ ℝ) γ = 0 := by
  rw [pleDeltaCGamma_def]
  have hH := isHermitian_pleNormalizedDeriv A (0 : Matrix ι κ ℝ) γ
  obtain ⟨i, hi⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
  have hz := congrFun (hH.eigenvalues_eq_zero_iff.mpr (pleNormalizedDeriv_zero_right A γ)) i
  rw [← hi, hz]; simp

/-- Uniform derivative bound constant
`sSup (pleDeltaCGamma A B '' Set.Ioi (-2 * minRealPartEigenvalue A))`. -/
def pleDeltaC (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) : ℝ :=
  sSup (pleDeltaCGamma A B '' Set.Ioi (-2 * minRealPartEigenvalue A))

/-- Definitional expansion of `PaperLib.Matrix.pleDeltaC`. -/
theorem pleDeltaC_def (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) :
    pleDeltaC A B = sSup (pleDeltaCGamma A B '' Set.Ioi (-2 * minRealPartEigenvalue A)) := by rfl

/-- With zero input matrix `B = 0`, `pleDeltaC A 0 = 0`. -/
@[simp, grind =] theorem pleDeltaC_zero_right (A : Matrix ι ι ℝ) :
    pleDeltaC A (0 : Matrix ι κ ℝ) = 0 := by
  rw [pleDeltaC_def]
  have himg : pleDeltaCGamma A (0 : Matrix ι κ ℝ) '' Set.Ioi (-2 * minRealPartEigenvalue A) =
      {(0 : ℝ)} := Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨-2 * minRealPartEigenvalue A + 1, lt_add_one _,
        pleDeltaCGamma_zero_right (κ := κ) A (-2 * minRealPartEigenvalue A + 1)⟩,
      fun _ ⟨γ, _, h⟩ ↦ h ▸ pleDeltaCGamma_zero_right (κ := κ) A γ⟩
  rw [himg, csSup_singleton]

omit [Fintype κ] [Nonempty ι] in
private lemma exists_eigvec_of_aeval_charpoly {A : Matrix ι ι ℝ} {z : ℂ}
    (hz : Polynomial.aeval z A.charpoly = 0) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ (A.map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
  rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff] at hz
  obtain ⟨v, hv, hmv⟩ := hz; refine ⟨v, hv, ?_⟩
  ext i; have hi := congrFun hmv i
  simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.sub_apply,
    Pi.zero_apply, sub_eq_zero] at hi
  simpa using hi.symm

private lemma single_real_eig_nilpotent_and_traces {A : Matrix ι ι ℝ} {lam : ℝ}
    (hlam : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = (lam : ℂ)) :
    (A - lam • (1 : Matrix ι ι ℝ)) ^ Fintype.card ι = 0 ∧
      A.trace = (Fintype.card ι : ℝ) * lam ∧
      (A ^ 2).trace = (Fintype.card ι : ℝ) * lam ^ 2 := by
  obtain ⟨lam', hnil⟩ := exists_real_eigenvalue_pow_card_eq_zero ⟨lam, hlam⟩
  have hlam_eq : lam' = lam := by
    obtain ⟨z, hz, _⟩ := exists_aeval_charpoly_re_eq_minRealPartEigenvalue A
    obtain ⟨v, hv, hAv⟩ := exists_eigvec_of_aeval_charpoly hz
    rw [hlam z hz] at hAv
    have hB : ((A - lam' • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ)) *ᵥ v =
        ((lam - lam' : ℝ) : ℂ) • v := by
      have hmap : (A - lam' • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ) =
          A.map (algebraMap ℝ ℂ) - (lam' : ℂ) • (1 : Matrix ι ι ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hmap, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv,
        Complex.ofReal_sub, sub_smul]
    have hpow : ∀ k : ℕ, (((A - lam' • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ)) ^ k) *ᵥ v =
        (((lam - lam' : ℝ) : ℂ) ^ k) • v := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hB, smul_smul,
          mul_comm, pow_succ']
    have h0 := hpow (Fintype.card ι)
    have hmap_nil : ((A - lam' • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ)) ^ Fintype.card ι = 0 :=
      (map_pow (algebraMap ℝ ℂ).mapMatrix _ _).symm.trans (by simp [RingHom.mapMatrix_apply, hnil])
    rw [hmap_nil, Matrix.zero_mulVec] at h0
    have hsub0 : (lam - lam' : ℝ) = 0 := by
      exact_mod_cast eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h0.symm).resolve_right hv)
    linarith
  obtain rfl := hlam_eq
  have htr1 : A.trace = (Fintype.card ι : ℝ) * lam' := by
    have hsub0 : ∀ z : ℂ, Polynomial.aeval z (A - lam' • (1 : Matrix ι ι ℝ)).charpoly = 0 →
        z = 0 := fun z hz ↦ by
      obtain ⟨v, hv, hmv⟩ := exists_eigvec_of_aeval_charpoly hz
      have hmap : (A - lam' • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ) =
          A.map (algebraMap ℝ ℂ) - (lam' : ℂ) • (1 : Matrix ι ι ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hmap, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add,
        ← add_smul] at hmv
      have haevA : Polynomial.aeval (z + (lam' : ℂ)) A.charpoly = 0 := by
        rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly,
          ← Matrix.exists_mulVec_eq_zero_iff]
        refine ⟨v, hv, ?_⟩; ext i; have hi := congrFun hmv i
        simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.sub_apply,
          Pi.zero_apply, sub_eq_zero, Pi.smul_apply, smul_eq_mul] at hi ⊢; exact hi.symm
      exact add_eq_right.mp (hlam _ haevA)
    have ht := trace_eq_zero_of_forall_aeval_eq_zero hsub0
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, sub_eq_zero] at ht
    linarith
  have hsq := sq_trace_eq_card_mul_trace_sq ⟨lam', hlam⟩; rw [htr1] at hsq
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact ⟨hnil, htr1, mul_left_cancel₀ hn (by linear_combination -hsq)⟩

private lemma pleDeltaCGamma_le_of_forall_aeval_eq {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (hlam : ∃ lam : ℝ, ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = (lam : ℂ))
    (hctrl : A.IsControllable B) {γ : ℝ} (hγ : -2 * minRealPartEigenvalue A < γ) :
    pleDeltaCGamma A B γ ≤
      (Fintype.card ι : ℝ) * ∑ k ∈ Finset.range (2 * Fintype.card ι - 1),
        (Real.sqrt (2 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) ^ k := by
  obtain ⟨lam, hlam'⟩ := hlam
  have hmin : minRealPartEigenvalue A = lam := minRealPartEigenvalue_eq_of_forall_aeval_eq hlam'
  obtain ⟨hnil, htr1, htr2⟩ := single_real_eig_nilpotent_and_traces hlam'
  let n : ℕ := Fintype.card ι; have hn_pos : 0 < n := Fintype.card_pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  let π : ℝ := pleTraceShift A γ; have hπ : 0 < π := pleTraceShift_pos hγ
  have hπ_eq : π = (n : ℝ) * (γ + 2 * lam) := by
    dsimp only [π, n]; rw [pleTraceShift_def, htr1]; ring
  have hP := posDef_pleSol hctrl hγ
  let Ph := posSemidefRpow (1 / 2 : ℝ) (pleSol A B γ)
  let Pnh := posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ)
  have hPh_nh := posSemidefRpow_half_mul_neg_half hP
  have hPnh_h := posSemidefRpow_neg_half_mul_half hP
  let A₁ : Matrix ι ι ℝ := Ph * A * Pnh
  let Nγ : Matrix ι ι ℝ := -(1 / π) • (A₁ - lam • (1 : Matrix ι ι ℝ))
  let Xγ : Matrix ι ι ℝ := π • pleNormalizedDeriv A B γ
  have hN_nil : Nγ ^ n = 0 := by
    dsimp only [Nγ]; rw [smul_pow]
    have hdiff : A₁ - lam • (1 : Matrix ι ι ℝ) = Ph * (A - lam • (1 : Matrix ι ι ℝ)) * Pnh := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPh_nh]
    rw [hdiff, conj_pow_eq_zero_of_pow_eq_zero hPnh_h hn_pos hnil, smul_zero]
  have hX_lyap : (-(1 / (2 * (n : ℝ))) • (1 : Matrix ι ι ℝ) + Nγ) * Xγ +
      Xγ * (-(1 / (2 * (n : ℝ))) • (1 : Matrix ι ι ℝ) + Nγ)ᵀ = -1 := by
    have hcoeff : -(1 / (2 * (n : ℝ))) • (1 : Matrix ι ι ℝ) + Nγ =
        (1 / π) • (-A₁ - (γ / 2) • (1 : Matrix ι ι ℝ)) := by
      have hlam_eq : -(1 / (2 * (n : ℝ))) + (1 / π) * lam = (1 / π) * (-(γ / 2)) := by
        rw [hπ_eq]; field_simp [hn_ne, show γ + 2 * lam ≠ 0 by linarith [hmin]]; ring
      dsimp only [Nγ]; ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, mul_one]; linear_combination hlam_eq
      · simp only [hij, ↓reduceIte, mul_zero, sub_zero, zero_add]; ring
    rw [hcoeff]; dsimp only [Xγ]
    simp only [Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, smul_smul]
    rw [mul_one_div_cancel hπ.ne', one_div_mul_cancel hπ.ne', one_smul, one_smul]
    exact pleSol_normalized_deriv_lyapunov hctrl hγ
  have hnorm_X := l2_opNorm_le_sum_of_sylvesterAdd_neg_inv_two_mul_add hn_pos hN_nil hX_lyap
  have hN_sq : ‖Nγ‖ ^ 2 ≤ ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
    have hN_tr : (Nγ * Nγᵀ).trace =
        (1 / π ^ 2) * ((A₁ - lam • (1 : Matrix ι ι ℝ)) *
          (A₁ - lam • (1 : Matrix ι ι ℝ))ᵀ).trace := by
      dsimp only [Nγ]; rw [Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, smul_smul,
        Matrix.trace_smul, smul_eq_mul]; ring_nf
    have hA₁_tr : A₁.trace = (n : ℝ) * lam := by
      dsimp only [A₁]; rw [Matrix.trace_mul_cycle, hPnh_h, Matrix.one_mul, htr1]
    have hsim := trace_pleSol_mul_pleShiftedGramian hctrl hγ; rw [htr1, htr2] at hsim
    have hdiff_tr : ((A₁ - lam • (1 : Matrix ι ι ℝ)) * (A₁ - lam • (1 : Matrix ι ι ℝ))ᵀ).trace =
        (A₁ * A₁ᵀ).trace - 2 * lam * ((n : ℝ) * lam) + (n : ℝ) * lam ^ 2 := by
      have hexp : (A₁ - lam • (1 : Matrix ι ι ℝ)) * (A₁ - lam • (1 : Matrix ι ι ℝ))ᵀ =
          A₁ * A₁ᵀ - lam • A₁ - lam • A₁ᵀ + (lam ^ 2) • (1 : Matrix ι ι ℝ) := by
        simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, smul_sub, smul_smul]; rw [← sq]; abel
      rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, hA₁_tr, Matrix.trace_transpose, hA₁_tr]; ring
    have hbound_num :
        ((A₁ - lam • (1 : Matrix ι ι ℝ)) * (A₁ - lam • (1 : Matrix ι ι ℝ))ᵀ).trace ≤
          (((n : ℝ) - 1) / (2 * (n : ℝ))) * π ^ 2 := by
      rw [hdiff_tr, trace_ple_sim_mul_transpose hctrl hγ]
      have hcancel : (2 / (n : ℝ)) * ((n : ℝ) * lam) ^ 2 - (n : ℝ) * lam ^ 2 -
          2 * lam * ((n : ℝ) * lam) + (n : ℝ) * lam ^ 2 = 0 := by field_simp [hn_ne]; ring
      dsimp only [π, n] at hsim ⊢; linarith [hsim, hcancel]
    calc ‖Nγ‖ ^ 2 ≤ (Nγ * Nγᵀ).trace := l2_opNorm_sq_le_trace_mul_transpose Nγ
      _ = (1 / π ^ 2) * ((A₁ - lam • (1 : Matrix ι ι ℝ)) *
            (A₁ - lam • (1 : Matrix ι ι ℝ))ᵀ).trace := hN_tr
      _ ≤ (1 / π ^ 2) * ((((n : ℝ) - 1) / (2 * (n : ℝ))) * π ^ 2) :=
          mul_le_mul_of_nonneg_left hbound_num (by positivity)
      _ = ((n : ℝ) - 1) / (2 * (n : ℝ)) := by field_simp [hπ.ne']
  have h2nN : 2 * (n : ℝ) * ‖Nγ‖ ≤ Real.sqrt (2 * (n : ℝ) * ((n : ℝ) - 1)) := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (2 * (n : ℝ) * ‖Nγ‖) ^ 2 = 4 * (n : ℝ) ^ 2 * ‖Nγ‖ ^ 2 := by ring
      _ ≤ 4 * (n : ℝ) ^ 2 * (((n : ℝ) - 1) / (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hN_sq (by positivity)
      _ = 2 * (n : ℝ) * ((n : ℝ) - 1) := by field_simp [hn_ne]; ring
  have hX_norm_eq : ‖Xγ‖ = pleDeltaCGamma A B γ := by
    have hE_norm : ‖pleNormalizedDeriv A B γ‖ =
        (isHermitian_pleNormalizedDeriv A B γ).maxEigenvalue :=
      (posDef_pleNormalizedDeriv hctrl hγ).posSemidef.l2_opNorm_eq_maxEigenvalue
    rw [pleDeltaCGamma_def, ← hE_norm, show Xγ = π • pleNormalizedDeriv A B γ from rfl,
      norm_smul, Real.norm_of_nonneg hπ.le]
  rw [← hX_norm_eq]
  exact hnorm_X.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (by positivity) h2nN k) (Nat.cast_nonneg n))

/-- Under identical real eigenvalues and controllability, `pleDeltaCGamma A B` is bounded above
on `Set.Ioi (-2 * minRealPartEigenvalue A)`. -/
theorem bddAbove_pleDeltaCGamma {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (hlam : ∃ lam : ℝ, ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = (lam : ℂ))
    (hctrl : A.IsControllable B) :
    BddAbove (pleDeltaCGamma A B '' Set.Ioi (-2 * minRealPartEigenvalue A)) :=
  ⟨(Fintype.card ι : ℝ) * ∑ k ∈ Finset.range (2 * Fintype.card ι - 1),
      (Real.sqrt (2 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) ^ k,
    fun _ ⟨_, hγ, heq⟩ ↦ heq ▸ pleDeltaCGamma_le_of_forall_aeval_eq hlam hctrl hγ⟩

/-- Under identical real eigenvalues and controllability, `1 ≤ pleDeltaC A B`. -/
theorem one_le_pleDeltaC {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (hlam : ∃ lam : ℝ, ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = (lam : ℂ))
    (hctrl : A.IsControllable B) : 1 ≤ pleDeltaC A B := by
  let γ : ℝ := -2 * minRealPartEigenvalue A + 1
  have hγ : γ ∈ Set.Ioi (-2 * minRealPartEigenvalue A) := by simp [γ]
  let Pnh := posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ)
  have hP := posDef_pleSol hctrl hγ; have hπ := pleTraceShift_pos hγ
  have hcongr := loewner_congr_isSymm (pleSol_div_traceShift_le_deriv hctrl hγ)
    (isSymm_posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ))
  have hL : Pnh * ((1 / pleTraceShift A γ) • pleSol A B γ) * Pnh =
      (1 / pleTraceShift A γ) • (1 : Matrix ι ι ℝ) := by
    dsimp only [Pnh]; rw [Matrix.mul_smul, Matrix.smul_mul, posSemidefRpow_neg_half_mul_one hP,
      posSemidefRpow_half_mul_neg_half hP]
  rw [hL] at hcongr; obtain ⟨i₀⟩ := ‹Nonempty ι›; let e₀ : ι → ℝ := Pi.single i₀ 1
  have he₀_dot : e₀ ⬝ᵥ e₀ = 1 := by simp [e₀, dotProduct, Pi.single_apply]
  have h1_le : 1 / pleTraceShift A γ ≤ e₀ ⬝ᵥ (pleNormalizedDeriv A B γ *ᵥ e₀) := by
    have hnn := (Matrix.le_iff.mp hcongr).dotProduct_mulVec_nonneg e₀
    change 0 ≤ star e₀ ⬝ᵥ
      ((pleNormalizedDeriv A B γ - (1 / pleTraceShift A γ) • (1 : Matrix ι ι ℝ)) *ᵥ e₀) at hnn
    simpa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, Matrix.one_mulVec, he₀_dot] using hnn
  have h2_le := (isHermitian_pleNormalizedDeriv A B γ).dotProduct_le_maxEigenvalue_mul e₀
  rw [he₀_dot, mul_one] at h2_le
  have h1_le_γ : 1 ≤ pleDeltaCGamma A B γ := by
    rw [pleDeltaCGamma_def]
    calc 1 = pleTraceShift A γ * (1 / pleTraceShift A γ) := by field_simp [hπ.ne']
      _ ≤ pleTraceShift A γ * (isHermitian_pleNormalizedDeriv A B γ).maxEigenvalue :=
          mul_le_mul_of_nonneg_left (h1_le.trans h2_le) hπ.le
  exact h1_le_γ.trans (le_csSup (bddAbove_pleDeltaCGamma hlam hctrl) (Set.mem_image_of_mem _ hγ))

/-- **Uniform derivative upper bound for identical real eigenvalues**: for every
`γ > -2 * minRealPartEigenvalue A`,
`deriv (pleSol A B) γ ≤ (pleDeltaC A B / pleTraceShift A γ) • pleSol A B γ`. -/
theorem deriv_pleSol_le_of_forall_aeval_eq {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (hlam : ∃ lam : ℝ, ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = (lam : ℂ))
    (hctrl : A.IsControllable B) {γ : ℝ} (hγ : -2 * minRealPartEigenvalue A < γ) :
    deriv (pleSol A B) γ ≤ (pleDeltaC A B / pleTraceShift A γ) • pleSol A B γ := by
  let Ph := posSemidefRpow (1 / 2 : ℝ) (pleSol A B γ)
  let Pnh := posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ)
  have hP := posDef_pleSol hctrl hγ; have hπ := pleTraceShift_pos hγ
  have hmax_le : (isHermitian_pleNormalizedDeriv A B γ).maxEigenvalue ≤
      pleDeltaC A B / pleTraceShift A γ := by
    rw [le_div_iff₀ hπ, mul_comm]
    exact le_csSup (bddAbove_pleDeltaCGamma hlam hctrl) (Set.mem_image_of_mem _ hγ)
  have hE_le : pleNormalizedDeriv A B γ ≤
      (pleDeltaC A B / pleTraceShift A γ) • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr ((isSymm_one.smul _).sub
      (isSymm_pleNormalizedDeriv A B γ)), fun x ↦ ?_⟩
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, Matrix.one_mulVec, sub_nonneg]
    exact ((isHermitian_pleNormalizedDeriv A B γ).dotProduct_le_maxEigenvalue_mul x).trans
      (mul_le_mul_of_nonneg_right hmax_le (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
  have hcongr := loewner_congr_isSymm hE_le (isSymm_posSemidefRpow (1 / 2 : ℝ) (pleSol A B γ))
  have hL : Ph * pleNormalizedDeriv A B γ * Ph = deriv (pleSol A B) γ := by
    dsimp only [Ph]; rw [pleNormalizedDeriv_def]
    calc Ph * (Pnh * deriv (pleSol A B) γ * Pnh) * Ph
        = (Ph * Pnh) * deriv (pleSol A B) γ * (Pnh * Ph) := by simp only [Matrix.mul_assoc]
      _ = deriv (pleSol A B) γ := by
        rw [posSemidefRpow_half_mul_neg_half hP, posSemidefRpow_neg_half_mul_half hP,
          Matrix.one_mul, Matrix.mul_one]
  have hR : Ph * ((pleDeltaC A B / pleTraceShift A γ) • (1 : Matrix ι ι ℝ)) * Ph =
      (pleDeltaC A B / pleTraceShift A γ) • pleSol A B γ := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, posSemidefRpow_half_sq hP]
  rwa [hL, hR] at hcongr

end UniformDerivativeBound

/-! ### 5. Concrete `Fin 2` Witnesses -/

section Witnesses

private lemma doubleIntegrator_controllable :
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0).IsControllable
      (Matrix.of fun i (_ : Fin 1) ↦ if i = 1 then (1 : ℝ) else 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  rw [isControllable_iff_posDef_controllabilityGramian_card, Fintype.card_fin]
  have hgram : controllabilityGramian A B 2 = 1 := by
    rw [controllabilityGramian_succ, controllabilityGramian_succ, controllabilityGramian_zero,
      zero_add]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply]
  rw [hgram]; exact PosDef.one

private lemma doubleIntegrator_aeval_eq_zero :
    ∀ z : ℂ, Polynomial.aeval z
      (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0).charpoly = 0 →
      z = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hA2 : A ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, sq, Matrix.mul_apply]
  intro z hz; obtain ⟨v, hv, hAv⟩ := exists_eigvec_of_aeval_charpoly hz
  have hAv' : (A.map (algebraMap ℝ ℂ)) *ᵥ v = z • v := hAv
  have hA2C : (A.map (algebraMap ℝ ℂ)) ^ 2 = 0 :=
    (map_pow (algebraMap ℝ ℂ).mapMatrix _ _).symm.trans (by simp [RingHom.mapMatrix_apply, hA2])
  have hzv : (z ^ 2) • v = 0 := by
    calc (z ^ 2) • v = z • (z • v) := by rw [sq, smul_smul]
      _ = z • ((A.map (algebraMap ℝ ℂ)) *ᵥ v) := by rw [hAv']
      _ = (A.map (algebraMap ℝ ℂ)) *ᵥ (z • v) := (Matrix.mulVec_smul _ _ _).symm
      _ = (A.map (algebraMap ℝ ℂ)) *ᵥ ((A.map (algebraMap ℝ ℂ)) *ᵥ v) := by rw [hAv']
      _ = ((A.map (algebraMap ℝ ℂ)) ^ 2) *ᵥ v := by rw [sq, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hA2C, Matrix.zero_mulVec]
  exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hzv).resolve_right hv)

private theorem ple_fin_two_doubleIntegrator_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let P : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else 1
    Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) ∧ A.IsControllable B ∧
      minRealPartEigenvalue A = 0 ∧ P.PosDef ∧ pleSol A B 1 = P ∧
      (Bᵀ * pleSol A B 1 * B).trace = pleTraceShift A 1 ∧ pleTraceShift A 1 = 2 ∧
      1 ≤ pleDeltaC A B ∧
      deriv (pleSol A B) 1 ≤ (pleDeltaC A B / pleTraceShift A 1) • P := by
  intro A B P
  have hnt : Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (α := ℝ) (by simpa using congr_fun₂ h (0 : Fin 2) (0 : Fin 2))⟩⟩
  have hctrl := doubleIntegrator_controllable
  have hlam : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = ((0 : ℝ) : ℂ) := by
    simpa using doubleIntegrator_aeval_eq_zero
  have hmin : minRealPartEigenvalue A = 0 :=
    minRealPartEigenvalue_eq_zero_of_forall_aeval_eq_zero doubleIntegrator_aeval_eq_zero
  have hPsymm : P.IsHermitian := by
    rw [isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  have hP : P.PosDef := by
    rw [hPsymm.posDef_fin_two_iff_trace_pos_and_det_pos]
    exact ⟨by simp [P, Matrix.trace]; norm_num, by simp [P, Matrix.det_fin_two]⟩
  have hple : Aᵀ * P + P * A - P * (B * Bᵀ) * P = -((1 : ℝ) • P) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, P, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> norm_num
  have hsol : pleSol A B 1 = P := pleSol_eq_of_posDef hctrl hP hple
  have hγ : -2 * minRealPartEigenvalue A < (1 : ℝ) := by rw [hmin]; norm_num
  have hpi : pleTraceShift A 1 = 2 := by simp [pleTraceShift_def, A, Matrix.trace]
  refine ⟨hnt, hctrl, hmin, hP, hsol, trace_transpose_mul_pleSol_mul hctrl hγ, hpi,
    one_le_pleDeltaC ⟨0, hlam⟩ hctrl, ?_⟩
  rw [← hsol]; exact deriv_pleSol_le_of_forall_aeval_eq ⟨0, hlam⟩ hctrl hγ

private theorem ple_fin_two_threshold_sharpness_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    A.IsControllable B ∧ minRealPartEigenvalue A = 0 ∧ ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      P.PosDef ∧ Aᵀ * P + P * A - P * (B * Bᵀ) * P = -((0 : ℝ) • P) := by
  intro A B
  refine ⟨doubleIntegrator_controllable,
    minRealPartEigenvalue_eq_zero_of_forall_aeval_eq_zero doubleIntegrator_aeval_eq_zero, ?_⟩
  rintro ⟨P, hP, hEq⟩
  have hlt := (pleSol_unique_of_posDef doubleIntegrator_controllable hP hEq).1
  rw [minRealPartEigenvalue_eq_zero_of_forall_aeval_eq_zero doubleIntegrator_aeval_eq_zero] at hlt
  linarith

end Witnesses

end PaperLib.Matrix
