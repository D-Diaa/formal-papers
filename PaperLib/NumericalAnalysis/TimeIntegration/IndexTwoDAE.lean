/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.RadauRungeKutta
public import Mathlib.Analysis.Matrix.Normed

/-!
# Runge–Kutta Discretization of Index-2 Hessenberg Differential-Algebraic Equations

This module develops the discrete theory of implicit Runge–Kutta methods applied to semi-explicit
index-2 Hessenberg differential-algebraic equations (DAEs) on `Fin nx → ℝ` and `Fin nz → ℝ`,
following Hairer–Lubich–Roche (1989, Chapter 4, Theorems 4.2 and 4.4). It establishes the exact
algebraic equivalence between the stage-derivative and eliminated stage formulations for invertible
Butcher tableaus, proves the local perturbation theorem exhibiting $\mathcal{O}(\delta + \theta)$
differential sensitivity and $\mathcal{O}(h^{-1})(\delta + \theta)$ algebraic sensitivity, analyzes
the complementary oblique normal and tangent projections together with one-step contraction
stability when $R(\infty) = 0$, and provides a concrete Backward Euler test problem demonstrating
joint non-vacuity and sharpness of the $h^{-1}$ algebraic blowup. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `ButcherTableau.IsIndexTwoDAESolution`: continuous semi-explicit index-2 Hessenberg DAE solution
  $x'(t) = f(t, x(t), z(t))$, $g(x(t)) = 0$ on $I \subseteq \mathbb{R}$.
* `ButcherTableau.invWeightNorm`: $\ell^1$-norm $\sum_j |b^{-}_j|$ of the inverse weights
  $b^{-} = b^{\top} A^{-1}$.
* `ButcherTableau.IsDAEStageDerivSolution`, `ButcherTableau.IsDAEStageSolution`,
  `ButcherTableau.IsPerturbedDAEStageSolution`: stage-derivative, eliminated, and perturbed
  Runge–Kutta stage systems for index-2 Hessenberg DAEs.
* `ButcherTableau.daeDiffStepUpdate`, `ButcherTableau.daeDiffStepUpdateFromDeriv`,
  `ButcherTableau.daeAlgStepUpdate`: differential and algebraic Runge–Kutta step updates.
* `ButcherTableau.daeNormalProj`, `ButcherTableau.daeTangentProj`: complementary oblique normal
  projection $P = K(JK)^{-1}J$ and tangent projection $Q = I - P$.
* `ButcherTableau.testIndexTwoF`, `ButcherTableau.testIndexTwoG`, `ButcherTableau.testIndexTwoJ`,
  `ButcherTableau.testIndexTwoK`: canonical 2D/1D Hessenberg index-2 test problem and its Jacobians.

## Main results

* `ButcherTableau.daeAlgStepUpdate_eq_add_sum_sub`, `ButcherTableau.daeAlgStage_eq_iff_stageDeriv`,
  `ButcherTableau.daeAlgStepUpdate_eq_fromDeriv`,
  `ButcherTableau.isDAEStageDerivSolution_iff_isDAEStageSolution`,
  `ButcherTableau.daeDiffStepUpdate_eq_fromDeriv`,
  `ButcherTableau.daeDiffStepUpdate_eq_sum_invWeights`: algebraic elimination of stage derivatives
  and $b^{-}$-representation of the differential and algebraic step updates.
* `ButcherTableau.norm_daeStage_sub_le_of_pair`, `ButcherTableau.norm_daeStage_sub_le`,
  `ButcherTableau.norm_daeDiffStep_sub_le`, `ButcherTableau.norm_daeAlgStep_sub_le`:
  Hairer–Lubich–Roche Theorem 4.2 stagewise and main-step perturbation bounds.
* `ButcherTableau.daeNormalProj_add_daeTangentProj`, `ButcherTableau.daeNormalProj_mul_self`,
  `ButcherTableau.daeTangentProj_mul_self`, `ButcherTableau.mul_daeTangentProj_eq_zero`,
  `ButcherTableau.daeNormalProj_mul_eq_self`, `ButcherTableau.daeTangentProj_mul_eq_zero`,
  `ButcherTableau.daeNormalProj_mul_daeTangentProj`: algebraic identities for the oblique normal
  and tangent projections.
* `ButcherTableau.norm_daeDiffStep_sub_le_one_add`: Hairer–Lubich–Roche Theorem 4.4 one-step
  oblique-projection contraction bound $(1 + \Lambda h)\|\delta\|$ when $R(\infty) = 0$.
* `ButcherTableau.backwardEuler_indexTwoDAE_alg_blowup_sharp`,
  `ButcherTableau.backwardEuler_indexTwoDAE_nonvacuous`: sharp $h^{-1}$ algebraic sensitivity
  amplification and joint non-vacuity witness for 1-stage Backward Euler.

## References

* E. Hairer, Ch. Lubich, and M. Roche, *The Numerical Solution of Differential-Algebraic Systems
  by Runge–Kutta Methods*, Lecture Notes in Mathematics **1409**, Springer-Verlag, Berlin, 1989,
  `doi:10.1007/BFb0093947`.
* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, 2nd ed., Springer-Verlag, Berlin, 1996,
  `doi:10.1007/978-3-642-05221-7`.
* P. Kunkel and V. Mehrmann, *Differential-Algebraic Equations: Analysis and Numerical Solution*,
  European Mathematical Society, Zürich, 2006, `doi:10.4171/017`.
-/

public section

open scoped Matrix Matrix.Norms.Operator

namespace ButcherTableau

/-! ### Matrix-Vector Stage Helper Identities -/

section Helpers

private lemma stage_mulVec_inv_mul {s m : ℕ} {A : Matrix (Fin s) (Fin s) ℝ}
    (hA : IsUnit A.det) (u v : Fin s → (Fin m → ℝ)) (c : ℝ)
    (h : ∀ j : Fin s, u j = c • ∑ k : Fin s, A j k • v k) (i : Fin s) :
    ∑ j : Fin s, A⁻¹ i j • u j = c • v i := by
  ext r
  have hjr : ∀ j : Fin s, u j r = c * ∑ k : Fin s, A j k * v k r := fun j ↦ by
    simpa [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] using congrFun (h j) r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ j : Fin s, A⁻¹ i j * u j r
        = ∑ j : Fin s, A⁻¹ i j * (c * ∑ k : Fin s, A j k * v k r) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hjr j]
    _ = c * ∑ j : Fin s, ∑ k : Fin s, (A⁻¹ i j * A j k) * v k r := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = c * ∑ k : Fin s, (∑ j : Fin s, A⁻¹ i j * A j k) * v k r := by
            congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul ..).symm
    _ = c * ∑ k : Fin s, (1 : Matrix (Fin s) (Fin s) ℝ) i k * v k r := by
            congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
              rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul A hA]
    _ = c * v i r := by simp [Matrix.one_apply]

private lemma stage_mulVec_mul_inv {s m : ℕ} {A : Matrix (Fin s) (Fin s) ℝ}
    (hA : IsUnit A.det) (u : Fin s → (Fin m → ℝ)) (i : Fin s) :
    ∑ k : Fin s, A i k • (∑ j : Fin s, A⁻¹ k j • u j) = u i := by
  ext r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ k : Fin s, A i k * ∑ j : Fin s, A⁻¹ k j * u j r
        = ∑ k : Fin s, ∑ j : Fin s, (A i k * A⁻¹ k j) * u j r :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : Fin s, (∑ k : Fin s, A i k * A⁻¹ k j) * u j r := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm
    _ = ∑ j : Fin s, (1 : Matrix (Fin s) (Fin s) ℝ) i j * u j r :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv A hA]
    _ = u i r := by simp [Matrix.one_apply]

private lemma invWeights_smul_sum {s m : ℕ} (T : ButcherTableau s) (v : Fin s → (Fin m → ℝ)) :
    ∑ j : Fin s, T.invWeights j • v j =
      ∑ i : Fin s, T.weights i • ∑ j : Fin s, T.matrix⁻¹ i j • v j := by
  ext r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, invWeights_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma norm_sum_matrix_smul_le {s m : ℕ} (M : Matrix (Fin s) (Fin s) ℝ)
    (v : Fin s → (Fin m → ℝ)) (i : Fin s) :
    ‖∑ j : Fin s, M i j • v j‖ ≤ ‖M‖ * ‖v‖ := by
  have hrow : ∑ j : Fin s, |M i j| ≤ ‖M‖ := by
    have hsup : ((∑ j : Fin s, ‖M i j‖₊ : NNReal) : ℝ) ≤ ‖M‖ := by
      rw [Matrix.linfty_opNorm_def]
      exact NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun k : Fin s ↦ ∑ j : Fin s, ‖M k j‖₊) (Finset.mem_univ i))
    simpa [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using hsup
  calc
    ‖∑ j : Fin s, M i j • v j‖ ≤ ∑ j : Fin s, ‖M i j • v j‖ := norm_sum_le _ _
    _ = ∑ j : Fin s, |M i j| * ‖v j‖ := by simp [norm_smul]
    _ ≤ ∑ j : Fin s, |M i j| * ‖v‖ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j : Fin s, |M i j|) * ‖v‖ := (Finset.sum_mul ..).symm
    _ ≤ ‖M‖ * ‖v‖ := mul_le_mul_of_nonneg_right hrow (norm_nonneg v)

private lemma norm_sum_weights_smul_le {s m : ℕ} (w : Fin s → ℝ) (v : Fin s → (Fin m → ℝ))
    {B : ℝ} (hv : ∀ i : Fin s, ‖v i‖ ≤ B) :
    ‖∑ i : Fin s, w i • v i‖ ≤ (∑ i : Fin s, |w i|) * B :=
  ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _))).trans_eq
    (Finset.sum_mul ..).symm

private lemma norm_mulVec_le_of_norm_le {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    {v : Fin n → ℝ} {C B : ℝ} (hC : 0 ≤ C) (hM : ‖M‖ ≤ C) (hv : ‖v‖ ≤ B) :
    ‖M *ᵥ v‖ ≤ C * B :=
  (Matrix.linfty_opNorm_mulVec M v).trans (mul_le_mul hM hv (norm_nonneg v) hC)

end Helpers

/-! ### Continuous Index-2 Hessenberg DAEs and Runge–Kutta Discretizations -/

section DAEDefinitions

variable {s nx nz : ℕ}

/-- A pair `(x, z)` solves the continuous semi-explicit index-2 Hessenberg DAE
`x'(t) = f(t, x(t), z(t))`, `g(x(t)) = 0` on `I : Set ℝ`. -/
@[expose] def IsIndexTwoDAESolution (f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ))
    (g : (Fin nx → ℝ) → (Fin nz → ℝ)) (x : ℝ → (Fin nx → ℝ)) (z : ℝ → (Fin nz → ℝ))
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt x (f t (x t) (z t)) t ∧ g (x t) = 0

/-- Definitional unfolding of `IsIndexTwoDAESolution`. -/
lemma isIndexTwoDAESolution_def (f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ))
    (g : (Fin nx → ℝ) → (Fin nz → ℝ)) (x : ℝ → (Fin nx → ℝ)) (z : ℝ → (Fin nz → ℝ)) (I : Set ℝ) :
    IsIndexTwoDAESolution f g x z I =
      (∀ t ∈ I, HasDerivAt x (f t (x t) (z t)) t ∧ g (x t) = 0) := rfl

/-- Characterization of `IsIndexTwoDAESolution`. -/
@[simp, grind =] lemma isIndexTwoDAESolution_iff
    {f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ)}
    {g : (Fin nx → ℝ) → (Fin nz → ℝ)} {x : ℝ → (Fin nx → ℝ)} {z : ℝ → (Fin nz → ℝ)} {I : Set ℝ} :
    IsIndexTwoDAESolution f g x z I ↔
      ∀ t ∈ I, HasDerivAt x (f t (x t) (z t)) t ∧ g (x t) = 0 := Iff.rfl

/-- The `ℓ^1`-norm `∑ j, |b⁻_j|` of the inverse weights `T.invWeights`. -/
@[expose] noncomputable def invWeightNorm (T : ButcherTableau s) : ℝ :=
  ∑ j : Fin s, |T.invWeights j|

/-- Definitional unfolding of `invWeightNorm`. -/
lemma invWeightNorm_def (T : ButcherTableau s) :
    T.invWeightNorm = ∑ j : Fin s, |T.invWeights j| := rfl

/-- The `ℓ^1`-norm of `T.invWeights` is non-negative. -/
theorem invWeightNorm_nonneg (T : ButcherTableau s) : 0 ≤ T.invWeightNorm :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- When `T.stabilityAtInfinity = 0`, the inverse weights `T.invWeights` sum to `1`. -/
theorem sum_invWeights_eq_one_of_stabilityAtInfinity_eq_zero {T : ButcherTableau s}
    (hR : T.stabilityAtInfinity = 0) : ∑ j : Fin s, T.invWeights j = 1 := by
  rw [T.sum_invWeights_eq_one_sub_stabilityAtInfinity, hR, sub_zero]

/-- Stage-derivative formulation of the Runge–Kutta discretization of an index-2 Hessenberg DAE:
`X_i = x₀ + h ∑_j a_{ij} X'_j`, `X'_i = f(t₀ + c_i h, X_i, Z_i)`, and `g(X_i) = 0`. -/
@[expose] def IsDAEStageDerivSolution (T : ButcherTableau s)
    (f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ))
    (g : (Fin nx → ℝ) → (Fin nz → ℝ)) (t₀ h : ℝ) (x₀ : Fin nx → ℝ)
    (X X' : Fin s → (Fin nx → ℝ)) (Z : Fin s → (Fin nz → ℝ)) : Prop :=
  (∀ i : Fin s, X i = x₀ + h • ∑ j : Fin s, T.matrix i j • X' j) ∧
    (∀ i : Fin s, X' i = f (t₀ + T.nodes i * h) (X i) (Z i)) ∧
    (∀ i : Fin s, g (X i) = 0)

/-- Definitional unfolding of `IsDAEStageDerivSolution`. -/
lemma isDAEStageDerivSolution_def (T : ButcherTableau s)
    (f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ))
    (g : (Fin nx → ℝ) → (Fin nz → ℝ)) (t₀ h : ℝ) (x₀ : Fin nx → ℝ)
    (X X' : Fin s → (Fin nx → ℝ)) (Z : Fin s → (Fin nz → ℝ)) :
    T.IsDAEStageDerivSolution f g t₀ h x₀ X X' Z =
      ((∀ i : Fin s, X i = x₀ + h • ∑ j : Fin s, T.matrix i j • X' j) ∧
        (∀ i : Fin s, X' i = f (t₀ + T.nodes i * h) (X i) (Z i)) ∧
        (∀ i : Fin s, g (X i) = 0)) := rfl

/-- Characterization of `IsDAEStageDerivSolution`. -/
@[simp, grind =] lemma isDAEStageDerivSolution_iff {T : ButcherTableau s}
    {f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ)}
    {g : (Fin nx → ℝ) → (Fin nz → ℝ)} {t₀ h : ℝ} {x₀ : Fin nx → ℝ}
    {X X' : Fin s → (Fin nx → ℝ)} {Z : Fin s → (Fin nz → ℝ)} :
    T.IsDAEStageDerivSolution f g t₀ h x₀ X X' Z ↔
      (∀ i : Fin s, X i = x₀ + h • ∑ j : Fin s, T.matrix i j • X' j) ∧
        (∀ i : Fin s, X' i = f (t₀ + T.nodes i * h) (X i) (Z i)) ∧
        (∀ i : Fin s, g (X i) = 0) := Iff.rfl

/-- Eliminated stage formulation of the Runge–Kutta discretization of an index-2 Hessenberg DAE:
`X_i = x₀ + h ∑_j a_{ij} f(t₀ + c_j h, X_j, Z_j)` and `g(X_i) = 0`. -/
@[expose] def IsDAEStageSolution (T : ButcherTableau s)
    (f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ))
    (g : (Fin nx → ℝ) → (Fin nz → ℝ)) (t₀ h : ℝ) (x₀ : Fin nx → ℝ)
    (X : Fin s → (Fin nx → ℝ)) (Z : Fin s → (Fin nz → ℝ)) : Prop :=
  (∀ i : Fin s,
      X i = x₀ + h • ∑ j : Fin s, T.matrix i j • f (t₀ + T.nodes j * h) (X j) (Z j)) ∧
    (∀ i : Fin s, g (X i) = 0)

/-- Definitional unfolding of `IsDAEStageSolution`. -/
lemma isDAEStageSolution_def (T : ButcherTableau s)
    (f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ))
    (g : (Fin nx → ℝ) → (Fin nz → ℝ)) (t₀ h : ℝ) (x₀ : Fin nx → ℝ)
    (X : Fin s → (Fin nx → ℝ)) (Z : Fin s → (Fin nz → ℝ)) :
    T.IsDAEStageSolution f g t₀ h x₀ X Z =
      ((∀ i : Fin s,
          X i = x₀ + h • ∑ j : Fin s, T.matrix i j • f (t₀ + T.nodes j * h) (X j) (Z j)) ∧
        (∀ i : Fin s, g (X i) = 0)) := rfl

/-- Characterization of `IsDAEStageSolution`. -/
@[simp, grind =] lemma isDAEStageSolution_iff {T : ButcherTableau s}
    {f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ)}
    {g : (Fin nx → ℝ) → (Fin nz → ℝ)} {t₀ h : ℝ} {x₀ : Fin nx → ℝ}
    {X : Fin s → (Fin nx → ℝ)} {Z : Fin s → (Fin nz → ℝ)} :
    T.IsDAEStageSolution f g t₀ h x₀ X Z ↔
      (∀ i : Fin s,
        X i = x₀ + h • ∑ j : Fin s, T.matrix i j • f (t₀ + T.nodes j * h) (X j) (Z j)) ∧
      (∀ i : Fin s, g (X i) = 0) := Iff.rfl

/-- Perturbed Runge–Kutta DAE stage equations with differential perturbations `δ` and algebraic
perturbations `θ`: `X_i = x₀ + h ∑_j a_{ij} f(t₀ + c_j h, X_j, Z_j) + δ_i` and `g(X_i) = θ_i`. -/
@[expose] def IsPerturbedDAEStageSolution (T : ButcherTableau s)
    (f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ))
    (g : (Fin nx → ℝ) → (Fin nz → ℝ)) (t₀ h : ℝ) (x₀ : Fin nx → ℝ)
    (δ : Fin s → (Fin nx → ℝ)) (θ : Fin s → (Fin nz → ℝ))
    (X : Fin s → (Fin nx → ℝ)) (Z : Fin s → (Fin nz → ℝ)) : Prop :=
  (∀ i : Fin s,
      X i = x₀ + h • ∑ j : Fin s, T.matrix i j • f (t₀ + T.nodes j * h) (X j) (Z j) + δ i) ∧
    (∀ i : Fin s, g (X i) = θ i)

/-- Definitional unfolding of `IsPerturbedDAEStageSolution`. -/
lemma isPerturbedDAEStageSolution_def (T : ButcherTableau s)
    (f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ))
    (g : (Fin nx → ℝ) → (Fin nz → ℝ)) (t₀ h : ℝ) (x₀ : Fin nx → ℝ)
    (δ : Fin s → (Fin nx → ℝ)) (θ : Fin s → (Fin nz → ℝ))
    (X : Fin s → (Fin nx → ℝ)) (Z : Fin s → (Fin nz → ℝ)) :
    T.IsPerturbedDAEStageSolution f g t₀ h x₀ δ θ X Z =
      ((∀ i : Fin s,
          X i = x₀ + h • ∑ j : Fin s, T.matrix i j • f (t₀ + T.nodes j * h) (X j) (Z j) + δ i) ∧
        (∀ i : Fin s, g (X i) = θ i)) := rfl

/-- Characterization of `IsPerturbedDAEStageSolution`. -/
@[simp, grind =] lemma isPerturbedDAEStageSolution_iff {T : ButcherTableau s}
    {f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ)}
    {g : (Fin nx → ℝ) → (Fin nz → ℝ)} {t₀ h : ℝ} {x₀ : Fin nx → ℝ}
    {δ : Fin s → (Fin nx → ℝ)} {θ : Fin s → (Fin nz → ℝ)}
    {X : Fin s → (Fin nx → ℝ)} {Z : Fin s → (Fin nz → ℝ)} :
    T.IsPerturbedDAEStageSolution f g t₀ h x₀ δ θ X Z ↔
      (∀ i : Fin s,
        X i = x₀ + h • ∑ j : Fin s, T.matrix i j • f (t₀ + T.nodes j * h) (X j) (Z j) + δ i) ∧
      (∀ i : Fin s, g (X i) = θ i) := Iff.rfl

/-- An unperturbed DAE stage solution coincides with a perturbed solution with `δ = 0`, `θ = 0`. -/
theorem isPerturbedDAEStageSolution_zero_iff {T : ButcherTableau s}
    {f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ)}
    {g : (Fin nx → ℝ) → (Fin nz → ℝ)} {t₀ h : ℝ} {x₀ : Fin nx → ℝ}
    {X : Fin s → (Fin nx → ℝ)} {Z : Fin s → (Fin nz → ℝ)} :
    T.IsPerturbedDAEStageSolution f g t₀ h x₀ 0 0 X Z ↔ T.IsDAEStageSolution f g t₀ h x₀ X Z := by
  simp [IsPerturbedDAEStageSolution, IsDAEStageSolution]

/-- Runge–Kutta differential step update `x⁺ = x₀ + h ∑_i b_i f(t₀ + c_i h, X_i, Z_i)`. -/
@[expose] def daeDiffStepUpdate (T : ButcherTableau s)
    (f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ)) (t₀ h : ℝ) (x₀ : Fin nx → ℝ)
    (X : Fin s → (Fin nx → ℝ)) (Z : Fin s → (Fin nz → ℝ)) : Fin nx → ℝ :=
  x₀ + h • ∑ i : Fin s, T.weights i • f (t₀ + T.nodes i * h) (X i) (Z i)

/-- Definitional unfolding of `daeDiffStepUpdate`. -/
lemma daeDiffStepUpdate_def (T : ButcherTableau s)
    (f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ)) (t₀ h : ℝ) (x₀ : Fin nx → ℝ)
    (X : Fin s → (Fin nx → ℝ)) (Z : Fin s → (Fin nz → ℝ)) :
    T.daeDiffStepUpdate f t₀ h x₀ X Z =
      x₀ + h • ∑ i : Fin s, T.weights i • f (t₀ + T.nodes i * h) (X i) (Z i) := rfl

/-- Stage-derivative differential step update `x⁺ = x₀ + h ∑_i b_i X'_i`. -/
@[expose] def daeDiffStepUpdateFromDeriv (T : ButcherTableau s) (h : ℝ) (x₀ : Fin nx → ℝ)
    (X' : Fin s → (Fin nx → ℝ)) : Fin nx → ℝ :=
  x₀ + h • ∑ i : Fin s, T.weights i • X' i

/-- Definitional unfolding of `daeDiffStepUpdateFromDeriv`. -/
lemma daeDiffStepUpdateFromDeriv_def (T : ButcherTableau s) (h : ℝ) (x₀ : Fin nx → ℝ)
    (X' : Fin s → (Fin nx → ℝ)) :
    T.daeDiffStepUpdateFromDeriv h x₀ X' = x₀ + h • ∑ i : Fin s, T.weights i • X' i := rfl

/-- Runge–Kutta algebraic step update `z⁺ = R(∞) z₀ + ∑_j b⁻_j Z_j`. -/
@[expose] noncomputable def daeAlgStepUpdate (T : ButcherTableau s) (z₀ : Fin nz → ℝ)
    (Z : Fin s → (Fin nz → ℝ)) : Fin nz → ℝ :=
  T.stabilityAtInfinity • z₀ + ∑ j : Fin s, T.invWeights j • Z j

/-- Definitional unfolding of `daeAlgStepUpdate`. -/
lemma daeAlgStepUpdate_def (T : ButcherTableau s) (z₀ : Fin nz → ℝ) (Z : Fin s → (Fin nz → ℝ)) :
    T.daeAlgStepUpdate z₀ Z = T.stabilityAtInfinity • z₀ + ∑ j : Fin s, T.invWeights j • Z j :=
  rfl

/-- Centered form of the algebraic step update:
`T.daeAlgStepUpdate z₀ Z = z₀ + ∑ j, T.invWeights j • (Z j - z₀)`. -/
theorem daeAlgStepUpdate_eq_add_sum_sub (T : ButcherTableau s) (z₀ : Fin nz → ℝ)
    (Z : Fin s → (Fin nz → ℝ)) :
    T.daeAlgStepUpdate z₀ Z = z₀ + ∑ j : Fin s, T.invWeights j • (Z j - z₀) := by
  have hR : T.stabilityAtInfinity = 1 - ∑ j : Fin s, T.invWeights j := by
    linarith [T.sum_invWeights_eq_one_sub_stabilityAtInfinity]
  rw [daeAlgStepUpdate_def, hR]; ext r
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Elimination of algebraic stage derivatives `Z'_i`: when `IsUnit T.matrix.det` and `h ≠ 0`,
`Z_i = z₀ + h ∑_j a_{ij} Z'_j` for all `i` iff `Z'_i = h⁻¹ ∑_j (A⁻¹)_{ij} (Z_j - z₀)` for all
`i`. -/
theorem daeAlgStage_eq_iff_stageDeriv {T : ButcherTableau s} (hA : IsUnit T.matrix.det)
    {h : ℝ} (hh : h ≠ 0) (z₀ : Fin nz → ℝ) (Z Z' : Fin s → (Fin nz → ℝ)) :
    (∀ i : Fin s, Z i = z₀ + h • ∑ j : Fin s, T.matrix i j • Z' j) ↔
      (∀ i : Fin s, Z' i = h⁻¹ • ∑ j : Fin s, T.matrix⁻¹ i j • (Z j - z₀)) := by
  constructor
  · intro hZ i
    have hsub : ∀ j : Fin s, Z j - z₀ = h • ∑ k : Fin s, T.matrix j k • Z' k :=
      fun j ↦ by rw [hZ j, add_sub_cancel_left]
    rw [stage_mulVec_inv_mul hA (fun j ↦ Z j - z₀) Z' h hsub i, smul_smul,
      inv_mul_cancel₀ hh, one_smul]
  · intro hZ' i
    have hsum : ∑ k : Fin s, T.matrix i k • Z' k = h⁻¹ • (Z i - z₀) := by
      have h1 : ∑ k : Fin s, T.matrix i k • (h⁻¹ • ∑ j : Fin s, T.matrix⁻¹ k j • (Z j - z₀)) =
          h⁻¹ • (Z i - z₀) := by
        simp_rw [smul_comm (T.matrix i _) h⁻¹, ← Finset.smul_sum,
          stage_mulVec_mul_inv hA (fun j ↦ Z j - z₀) i]
      simpa only [hZ'] using h1
    rw [hsum, smul_smul, mul_inv_cancel₀ hh, one_smul, add_sub_cancel]

/-- When `IsUnit T.matrix.det` and `Z_i = z₀ + h ∑_j a_{ij} Z'_j`, the algebraic step update
`T.daeAlgStepUpdate z₀ Z` coincides with the stage-derivative update `z₀ + h ∑_i b_i Z'_i`. -/
theorem daeAlgStepUpdate_eq_fromDeriv {T : ButcherTableau s} (hA : IsUnit T.matrix.det)
    {h : ℝ} (z₀ : Fin nz → ℝ) {Z Z' : Fin s → (Fin nz → ℝ)}
    (hZ : ∀ i : Fin s, Z i = z₀ + h • ∑ j : Fin s, T.matrix i j • Z' j) :
    T.daeAlgStepUpdate z₀ Z = z₀ + h • ∑ i : Fin s, T.weights i • Z' i := by
  have hsub : ∀ j : Fin s, Z j - z₀ = h • ∑ k : Fin s, T.matrix j k • Z' k :=
    fun j ↦ by rw [hZ j, add_sub_cancel_left]
  rw [T.daeAlgStepUpdate_eq_add_sum_sub, invWeights_smul_sum]
  congr 1
  calc
    ∑ i : Fin s, T.weights i • ∑ j : Fin s, T.matrix⁻¹ i j • (Z j - z₀)
        = ∑ i : Fin s, T.weights i • (h • Z' i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [stage_mulVec_inv_mul hA (fun j ↦ Z j - z₀) Z' h hsub i]
    _ = h • ∑ i : Fin s, T.weights i • Z' i := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- Exact equivalence between the stage-derivative formulation (`IsDAEStageDerivSolution`) and the
eliminated stage formulation (`IsDAEStageSolution`) when `IsUnit T.matrix.det` and `h ≠ 0`. -/
theorem isDAEStageDerivSolution_iff_isDAEStageSolution {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) {f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ)}
    {g : (Fin nx → ℝ) → (Fin nz → ℝ)} {t₀ h : ℝ} (hh : h ≠ 0) {x₀ : Fin nx → ℝ}
    {X : Fin s → (Fin nx → ℝ)} {Z : Fin s → (Fin nz → ℝ)} :
    (∃ X', T.IsDAEStageDerivSolution f g t₀ h x₀ X X' Z) ↔
      T.IsDAEStageSolution f g t₀ h x₀ X Z := by
  constructor
  · rintro ⟨X', hX, hX', hg⟩
    refine ⟨fun i ↦ ?_, hg⟩
    rw [hX i]; congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [hX' j]
  · rintro ⟨hX, hg⟩
    refine ⟨fun i ↦ h⁻¹ • ∑ j : Fin s, T.matrix⁻¹ i j • (X j - x₀), ?_, ?_, hg⟩
    · exact (daeAlgStage_eq_iff_stageDeriv hA hh x₀ X _).mpr fun _ ↦ rfl
    · exact fun i ↦ ((daeAlgStage_eq_iff_stageDeriv hA hh x₀ X
        (fun k ↦ f (t₀ + T.nodes k * h) (X k) (Z k))).mp hX i).symm

/-- For any stage-derivative solution `(X, X', Z)`, the eliminated and stage-derivative
differential step updates coincide. -/
theorem daeDiffStepUpdate_eq_fromDeriv {T : ButcherTableau s}
    {f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ)}
    {g : (Fin nx → ℝ) → (Fin nz → ℝ)} {t₀ h : ℝ} {x₀ : Fin nx → ℝ}
    {X X' : Fin s → (Fin nx → ℝ)} {Z : Fin s → (Fin nz → ℝ)}
    (hsol : T.IsDAEStageDerivSolution f g t₀ h x₀ X X' Z) :
    T.daeDiffStepUpdate f t₀ h x₀ X Z = T.daeDiffStepUpdateFromDeriv h x₀ X' := by
  rw [daeDiffStepUpdate_def, daeDiffStepUpdateFromDeriv_def]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [hsol.2.1 i]

/-- Rewriting the differential step update via `b⁻ = bᵀ A⁻¹` when `IsUnit T.matrix.det`:
`daeDiffStepUpdate f t₀ h x₀ X Z = x₀ + ∑_j b⁻_j • (X_j - x₀ - δ_j)`. -/
theorem daeDiffStepUpdate_eq_sum_invWeights {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) {f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ)}
    {g : (Fin nx → ℝ) → (Fin nz → ℝ)} {t₀ h : ℝ} {x₀ : Fin nx → ℝ}
    {δ : Fin s → (Fin nx → ℝ)} {θ : Fin s → (Fin nz → ℝ)}
    {X : Fin s → (Fin nx → ℝ)} {Z : Fin s → (Fin nz → ℝ)}
    (hsol : T.IsPerturbedDAEStageSolution f g t₀ h x₀ δ θ X Z) :
    T.daeDiffStepUpdate f t₀ h x₀ X Z =
      x₀ + ∑ j : Fin s, T.invWeights j • (X j - x₀ - δ j) := by
  have hsub : ∀ j : Fin s,
      X j - x₀ - δ j = h • ∑ k : Fin s, T.matrix j k • f (t₀ + T.nodes k * h) (X k) (Z k) :=
    fun j ↦ by rw [hsol.1 j]; abel
  rw [daeDiffStepUpdate_def, invWeights_smul_sum]
  congr 1; symm
  calc
    ∑ i : Fin s, T.weights i • ∑ j : Fin s, T.matrix⁻¹ i j • (X j - x₀ - δ j)
        = ∑ i : Fin s, T.weights i • (h • f (t₀ + T.nodes i * h) (X i) (Z i)) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [stage_mulVec_inv_mul hA (fun j ↦ X j - x₀ - δ j) _ h hsub i]
    _ = h • ∑ i : Fin s, T.weights i • f (t₀ + T.nodes i * h) (X i) (Z i) := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

end DAEDefinitions

/-! ### Perturbation Theorem for Index-2 Hessenberg DAEs (Hairer–Lubich–Roche 1989, Theorem 4.2) -/

section PerturbationTheory

variable {s nx nz : ℕ}

private lemma dae_alg_stage_identity_of_pair {T : ButcherTableau s} (hA : IsUnit T.matrix.det)
    {f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ)}
    {gStage : Fin s → (Fin nx → ℝ) → (Fin nz → ℝ)} {t₀ h : ℝ}
    {x₀n x₀p : Fin nx → ℝ} {δn δp : Fin s → (Fin nx → ℝ)} {θ : Fin s → (Fin nz → ℝ)}
    {Xn Xp : Fin s → (Fin nx → ℝ)} {Zn Zp : Fin s → (Fin nz → ℝ)}
    (hnX : ∀ i : Fin s,
      Xn i = x₀n + h • ∑ j : Fin s, T.matrix i j • f (t₀ + T.nodes j * h) (Xn j) (Zn j) + δn i)
    (hng : ∀ i : Fin s, gStage i (Xn i) = 0)
    (hpX : ∀ i : Fin s,
      Xp i = x₀p + h • ∑ j : Fin s, T.matrix i j • f (t₀ + T.nodes j * h) (Xp j) (Zp j) + δp i)
    (hpg : ∀ i : Fin s, gStage i (Xp i) = θ i)
    (J : Fin s → Matrix (Fin nz) (Fin nx) ℝ) (K : Fin s → Matrix (Fin nx) (Fin nz) ℝ)
    (hM : ∀ i : Fin s, IsUnit (J i * K i).det) (i : Fin s) :
    let δEff : Fin s → (Fin nx → ℝ) := fun j ↦ (x₀p - x₀n) + (δp j - δn j)
    let dX : Fin s → (Fin nx → ℝ) := Xp - Xn
    let dZ : Fin s → (Fin nz → ℝ) := Zp - Zn
    let rf : Fin s → (Fin nx → ℝ) := fun j ↦
      (f (t₀ + T.nodes j * h) (Xp j) (Zp j) - f (t₀ + T.nodes j * h) (Xn j) (Zn j)) -
        K j *ᵥ dZ j
    let rg : Fin s → (Fin nz → ℝ) := fun j ↦ (gStage j (Xp j) - gStage j (Xn j)) - J j *ᵥ dX j
    h • dZ i = (J i * K i)⁻¹ *ᵥ
      (∑ j : Fin s, T.matrix⁻¹ i j • (θ j - rg j - J i *ᵥ δEff j) +
        ∑ j : Fin s, T.matrix⁻¹ i j • ((J i - J j) *ᵥ dX j) - h • (J i *ᵥ rf i)) := by
  intro δEff dX dZ rf rg
  have hdiffX : ∀ j : Fin s, dX j - δEff j =
      h • ∑ k : Fin s, T.matrix j k •
        (f (t₀ + T.nodes k * h) (Xp k) (Zp k) - f (t₀ + T.nodes k * h) (Xn k) (Zn k)) := fun j ↦ by
    have hnj := hnX j; have hpj := hpX j
    have hsub : Xp j - Xn j - δEff j =
        (h • ∑ k : Fin s, T.matrix j k • f (t₀ + T.nodes k * h) (Xp k) (Zp k)) -
          (h • ∑ k : Fin s, T.matrix j k • f (t₀ + T.nodes k * h) (Xn k) (Zn k)) := by
      rw [hpj, hnj]; simp only [δEff]; abel
    change Xp j - Xn j - δEff j = _
    rw [hsub, ← smul_sub, ← Finset.sum_sub_distrib]; simp_rw [← smul_sub]
  have hinvf : h • (f (t₀ + T.nodes i * h) (Xp i) (Zp i) - f (t₀ + T.nodes i * h) (Xn i) (Zn i)) =
      ∑ j : Fin s, T.matrix⁻¹ i j • (dX j - δEff j) :=
    (stage_mulVec_inv_mul hA (fun j ↦ dX j - δEff j) _ h hdiffX i).symm
  have hJdX : ∀ j : Fin s, J i *ᵥ (dX j - δEff j) =
      (θ j - rg j - J i *ᵥ δEff j) + (J i - J j) *ᵥ dX j := fun j ↦ by
    have hJj : J j *ᵥ dX j = θ j - rg j := by simp only [rg, hpg j, hng j, sub_zero]; abel
    rw [Matrix.mulVec_sub, show J i *ᵥ dX j = J j *ᵥ dX j + (J i - J j) *ᵥ dX j by
      rw [Matrix.sub_mulVec]; abel, hJj]; abel
  have hMK : (J i * K i) *ᵥ (h • dZ i) =
      ∑ j : Fin s, T.matrix⁻¹ i j • (θ j - rg j - J i *ᵥ δEff j) +
        ∑ j : Fin s, T.matrix⁻¹ i j • ((J i - J j) *ᵥ dX j) - h • (J i *ᵥ rf i) := by
    have h1 : h • (K i *ᵥ dZ i) =
        h • (f (t₀ + T.nodes i * h) (Xp i) (Zp i) - f (t₀ + T.nodes i * h) (Xn i) (Zn i)) -
          h • rf i := by simp only [rf, smul_sub]; abel
    calc
      (J i * K i) *ᵥ (h • dZ i) = J i *ᵥ (K i *ᵥ (h • dZ i)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = J i *ᵥ (h • (K i *ᵥ dZ i)) := by rw [Matrix.mulVec_smul]
      _ = J i *ᵥ (∑ j : Fin s, T.matrix⁻¹ i j • (dX j - δEff j)) - h • (J i *ᵥ rf i) := by
          rw [h1, hinvf, Matrix.mulVec_sub, Matrix.mulVec_smul]
      _ = ∑ j : Fin s, T.matrix⁻¹ i j • (J i *ᵥ (dX j - δEff j)) - h • (J i *ᵥ rf i) := by
          rw [Matrix.mulVec_sum]; simp_rw [Matrix.mulVec_smul]
      _ = _ := by simp_rw [hJdX, smul_add, Finset.sum_add_distrib]
  calc
    h • dZ i = ((J i * K i)⁻¹ * (J i * K i)) *ᵥ (h • dZ i) := by
        rw [Matrix.nonsing_inv_mul _ (hM i), Matrix.one_mulVec]
    _ = (J i * K i)⁻¹ *ᵥ ((J i * K i) *ᵥ (h • dZ i)) := by rw [Matrix.mulVec_mulVec]
    _ = _ := by rw [hMK]

/-- **Two-sided stagewise perturbation theorem for index-2 Hessenberg DAEs**
(Hairer–Lubich–Roche 1989, Theorem 4.2): compares two stage solutions `(Xn, Zn)` and `(Xp, Zp)`
with stagewise constraints `gStage i`, initial values `x₀n, x₀p`, and RHS defects `δn, δp`, `θ`
in terms of the effective defect `δEff i = (x₀p - x₀n) + (δp i - δn i)` and `θ`. -/
theorem norm_daeStage_sub_le_of_pair {T : ButcherTableau s} (hA : IsUnit T.matrix.det)
    {f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ)}
    {gStage : Fin s → (Fin nx → ℝ) → (Fin nz → ℝ)} {t₀ h : ℝ} (hh : 0 < h)
    {x₀n x₀p : Fin nx → ℝ} {δn δp : Fin s → (Fin nx → ℝ)} {θ : Fin s → (Fin nz → ℝ)}
    {Xn Xp : Fin s → (Fin nx → ℝ)} {Zn Zp : Fin s → (Fin nz → ℝ)}
    (hnX : ∀ i : Fin s,
      Xn i = x₀n + h • ∑ j : Fin s, T.matrix i j • f (t₀ + T.nodes j * h) (Xn j) (Zn j) + δn i)
    (hng : ∀ i : Fin s, gStage i (Xn i) = 0)
    (hpX : ∀ i : Fin s,
      Xp i = x₀p + h • ∑ j : Fin s, T.matrix i j • f (t₀ + T.nodes j * h) (Xp j) (Zp j) + δp i)
    (hpg : ∀ i : Fin s, gStage i (Xp i) = θ i)
    {J : Fin s → Matrix (Fin nz) (Fin nx) ℝ} {K : Fin s → Matrix (Fin nx) (Fin nz) ℝ}
    {C_M C_J C_K L_J L_x ε_z ε_g : ℝ}
    (hCM : 0 ≤ C_M) (hCJ : 0 ≤ C_J) (hCK : 0 ≤ C_K)
    (hLJ : 0 ≤ L_J) (hLx : 0 ≤ L_x) (hεz : 0 ≤ ε_z) (hεg : 0 ≤ ε_g)
    (hM : ∀ i : Fin s, IsUnit (J i * K i).det)
    (hM_bd : ∀ i : Fin s, ‖(J i * K i)⁻¹‖ ≤ C_M)
    (hJ_bd : ∀ i : Fin s, ‖J i‖ ≤ C_J) (hK_bd : ∀ i : Fin s, ‖K i‖ ≤ C_K)
    (hJ_lip : ∀ i j : Fin s, ‖J i - J j‖ ≤ L_J * h)
    (hrf : ∀ j : Fin s,
      ‖(f (t₀ + T.nodes j * h) (Xp j) (Zp j) - f (t₀ + T.nodes j * h) (Xn j) (Zn j)) -
          K j *ᵥ (Zp j - Zn j)‖ ≤ L_x * ‖Xp j - Xn j‖ + ε_z * ‖Zp j - Zn j‖)
    (hrg : ∀ j : Fin s,
      ‖(gStage j (Xp j) - gStage j (Xn j)) - J j *ᵥ (Xp j - Xn j)‖ ≤ ε_g * ‖Xp j - Xn j‖)
    (hsmall :
      let γ := C_M * (‖T.matrix⁻¹‖ * (ε_g + L_J * h) + h * C_J * L_x)
      let η := C_M * C_J * ε_z
      η < 1 / 2 ∧ ‖T.matrix‖ * ((h * L_x + 2 * C_K * γ) + 2 * ε_z * γ) < 1 / 2) :
    let δEff : Fin s → (Fin nx → ℝ) := fun i ↦ (x₀p - x₀n) + (δp i - δn i)
    let α := C_M * ‖T.matrix⁻¹‖ * (1 + C_J)
    let C_x := 2 * (1 + 2 * ‖T.matrix‖ * (C_K + ε_z) * α)
    let C_z := 2 * α + 2 * C_M * (‖T.matrix⁻¹‖ * (ε_g + L_J * h) + h * C_J * L_x) * C_x
    ‖Xp - Xn‖ ≤ C_x * (‖δEff‖ + ‖θ‖) ∧ ‖Zp - Zn‖ ≤ (C_z / h) * (‖δEff‖ + ‖θ‖) := by
  dsimp only at hsmall ⊢
  set δEff : Fin s → (Fin nx → ℝ) := fun i ↦ (x₀p - x₀n) + (δp i - δn i)
  set γ : ℝ := C_M * (‖T.matrix⁻¹‖ * (ε_g + L_J * h) + h * C_J * L_x)
  set η : ℝ := C_M * C_J * ε_z
  set α : ℝ := C_M * ‖T.matrix⁻¹‖ * (1 + C_J)
  set C_x : ℝ := 2 * (1 + 2 * ‖T.matrix‖ * (C_K + ε_z) * α)
  have hη_lt : η < 1 / 2 := hsmall.1
  have hρ_lt : ‖T.matrix‖ * ((h * L_x + 2 * C_K * γ) + 2 * ε_z * γ) < 1 / 2 := hsmall.2
  have hA_nn : 0 ≤ ‖T.matrix‖ := norm_nonneg _
  have hAinv_nn : 0 ≤ ‖T.matrix⁻¹‖ := norm_nonneg _
  set dX : Fin s → (Fin nx → ℝ) := Xp - Xn
  set dZ : Fin s → (Fin nz → ℝ) := Zp - Zn
  set rf : Fin s → (Fin nx → ℝ) := fun j ↦
    (f (t₀ + T.nodes j * h) (Xp j) (Zp j) - f (t₀ + T.nodes j * h) (Xn j) (Zn j)) - K j *ᵥ dZ j
  set rg : Fin s → (Fin nz → ℝ) := fun j ↦ (gStage j (Xp j) - gStage j (Xn j)) - J j *ᵥ dX j
  have hrf_bd : ∀ j : Fin s, ‖rf j‖ ≤ L_x * ‖dX‖ + ε_z * ‖dZ‖ := fun j ↦
    (hrf j).trans (add_le_add (mul_le_mul_of_nonneg_left (norm_le_pi_norm dX j) hLx)
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm dZ j) hεz))
  have hrg_bd : ∀ j : Fin s, ‖rg j‖ ≤ ε_g * ‖dX‖ := fun j ↦
    (hrg j).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm dX j) hεg)
  -- Step 1: Bound `h * ‖dZ‖` from the exact stage identity.
  have hdZ_step : h * ‖dZ‖ ≤ α * (‖δEff‖ + ‖θ‖) + γ * ‖dX‖ + η * (h * ‖dZ‖) := by
    have hpi : ∀ i : Fin s, ‖h • dZ i‖ ≤ α * (‖δEff‖ + ‖θ‖) + γ * ‖dX‖ + η * (h * ‖dZ‖) := by
      intro i
      rw [dae_alg_stage_identity_of_pair hA hnX hng hpX hpg J K hM i]
      have hterm1 : ‖∑ j : Fin s, T.matrix⁻¹ i j • (θ j - rg j - J i *ᵥ δEff j)‖ ≤
          ‖T.matrix⁻¹‖ * (‖θ‖ + ε_g * ‖dX‖ + C_J * ‖δEff‖) := by
        refine (norm_sum_matrix_smul_le T.matrix⁻¹ _ i).trans
          (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_)
            hAinv_nn)
        have hJδ : ‖J i *ᵥ δEff j‖ ≤ C_J * ‖δEff‖ :=
          norm_mulVec_le_of_norm_le hCJ (hJ_bd i) (norm_le_pi_norm δEff j)
        linarith [norm_sub_le (θ j - rg j) (J i *ᵥ δEff j), norm_sub_le (θ j) (rg j),
          norm_le_pi_norm θ j, hrg_bd j]
      have hterm2 : ‖∑ j : Fin s, T.matrix⁻¹ i j • ((J i - J j) *ᵥ dX j)‖ ≤
          ‖T.matrix⁻¹‖ * (L_J * h * ‖dX‖) :=
        (norm_sum_matrix_smul_le T.matrix⁻¹ _ i).trans (mul_le_mul_of_nonneg_left
          ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦
            norm_mulVec_le_of_norm_le (mul_nonneg hLJ hh.le) (hJ_lip i j) (norm_le_pi_norm dX j))
          hAinv_nn)
      have hterm3 : ‖h • (J i *ᵥ rf i)‖ ≤ h * C_J * (L_x * ‖dX‖ + ε_z * ‖dZ‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
        have hJrf : ‖J i *ᵥ rf i‖ ≤ C_J * (L_x * ‖dX‖ + ε_z * ‖dZ‖) :=
          norm_mulVec_le_of_norm_le hCJ (hJ_bd i) (hrf_bd i)
        nlinarith [hh.le]
      have hsum_bd : ‖∑ j : Fin s, T.matrix⁻¹ i j • (θ j - rg j - J i *ᵥ δEff j) +
            ∑ j : Fin s, T.matrix⁻¹ i j • ((J i - J j) *ᵥ dX j) - h • (J i *ᵥ rf i)‖ ≤
          ‖T.matrix⁻¹‖ * (‖θ‖ + ε_g * ‖dX‖ + C_J * ‖δEff‖) +
            ‖T.matrix⁻¹‖ * (L_J * h * ‖dX‖) + h * C_J * (L_x * ‖dX‖ + ε_z * ‖dZ‖) :=
        (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hterm1 hterm2))
          hterm3)
      have houter := norm_mulVec_le_of_norm_le hCM (hM_bd i) hsum_bd
      have hδθ : C_M * ‖T.matrix⁻¹‖ * (‖θ‖ + C_J * ‖δEff‖) ≤ α * (‖δEff‖ + ‖θ‖) := by
        have h1 : ‖θ‖ + C_J * ‖δEff‖ ≤ (1 + C_J) * (‖δEff‖ + ‖θ‖) := by
          nlinarith [norm_nonneg δEff, norm_nonneg θ]
        simpa only [α, mul_assoc] using mul_le_mul_of_nonneg_left h1 (mul_nonneg hCM hAinv_nn)
      have hring : C_M * (‖T.matrix⁻¹‖ * (‖θ‖ + ε_g * ‖dX‖ + C_J * ‖δEff‖) +
            ‖T.matrix⁻¹‖ * (L_J * h * ‖dX‖) + h * C_J * (L_x * ‖dX‖ + ε_z * ‖dZ‖)) =
          C_M * ‖T.matrix⁻¹‖ * (‖θ‖ + C_J * ‖δEff‖) + γ * ‖dX‖ + η * (h * ‖dZ‖) := by
        simp only [γ, η]; ring
      linarith
    simpa [← Pi.smul_def, norm_smul, Real.norm_eq_abs, abs_of_pos hh] using
      (pi_norm_le_iff_of_nonneg (by positivity)).2 hpi
  -- Step 2: Absorb `η * (h * ‖dZ‖)` using `η < 1 / 2`.
  have hdZ_elim : h * ‖dZ‖ ≤ 2 * α * (‖δEff‖ + ‖θ‖) + 2 * γ * ‖dX‖ := by
    nlinarith [mul_nonneg hh.le (norm_nonneg dZ)]
  -- Step 3: Bound `‖dX‖` in terms of `‖δEff‖`, `‖dX‖`, and `h * ‖dZ‖`.
  have hdX_step : ‖dX‖ ≤ ‖δEff‖ + ‖T.matrix‖ * (h * L_x * ‖dX‖ + (C_K + ε_z) * (h * ‖dZ‖)) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have hdXi : dX i = δEff i + ∑ j : Fin s, T.matrix i j •
        (h • (f (t₀ + T.nodes j * h) (Xp j) (Zp j) -
          f (t₀ + T.nodes j * h) (Xn j) (Zn j))) := by
      have hni := hnX i; have hpi := hpX i
      have hsub : Xp i - Xn i = δEff i +
          (h • ∑ j : Fin s, T.matrix i j • f (t₀ + T.nodes j * h) (Xp j) (Zp j) -
            h • ∑ j : Fin s, T.matrix i j • f (t₀ + T.nodes j * h) (Xn j) (Zn j)) := by
        rw [hpi, hni]; simp only [δEff]; abel
      change Xp i - Xn i = _
      rw [hsub, ← smul_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_sub, smul_comm]
    rw [hdXi]
    refine (norm_add_le _ _).trans (add_le_add (norm_le_pi_norm δEff i)
      ((norm_sum_matrix_smul_le T.matrix _ i).trans (mul_le_mul_of_nonneg_left
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_) hA_nn)))
    have hdfj : f (t₀ + T.nodes j * h) (Xp j) (Zp j) - f (t₀ + T.nodes j * h) (Xn j) (Zn j) =
        rf j + K j *ᵥ dZ j := by simp only [rf]; abel
    rw [hdfj, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    have hKdz : ‖K j *ᵥ dZ j‖ ≤ C_K * ‖dZ‖ :=
      norm_mulVec_le_of_norm_le hCK (hK_bd j) (norm_le_pi_norm dZ j)
    have hsum : ‖rf j + K j *ᵥ dZ j‖ ≤ L_x * ‖dX‖ + (C_K + ε_z) * ‖dZ‖ := by
      linarith [hrf_bd j, norm_add_le (rf j) (K j *ᵥ dZ j)]
    exact (mul_le_mul_of_nonneg_left hsum hh.le).trans_eq (by ring)
  -- Step 4: Substitute `hdZ_elim` into `hdX_step` and close the coupled contraction.
  have hdX_comb : ‖dX‖ ≤ (1 + 2 * ‖T.matrix‖ * (C_K + ε_z) * α) * (‖δEff‖ + ‖θ‖) +
      (‖T.matrix‖ * ((h * L_x + 2 * C_K * γ) + 2 * ε_z * γ)) * ‖dX‖ := by
    have hinner : h * L_x * ‖dX‖ + (C_K + ε_z) * (h * ‖dZ‖) ≤
        h * L_x * ‖dX‖ + (C_K + ε_z) * (2 * α * (‖δEff‖ + ‖θ‖) + 2 * γ * ‖dX‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hdZ_elim (add_nonneg hCK hεz))
    linarith [mul_le_mul_of_nonneg_left hinner hA_nn,
      (le_add_of_nonneg_right (norm_nonneg θ) : ‖δEff‖ ≤ ‖δEff‖ + ‖θ‖)]
  have hdX_final : ‖dX‖ ≤ C_x * (‖δEff‖ + ‖θ‖) := by
    have hhalf : (1 / 2 : ℝ) * ‖dX‖ ≤ (1 + 2 * ‖T.matrix‖ * (C_K + ε_z) * α) * (‖δEff‖ + ‖θ‖) :=
      by nlinarith [norm_nonneg dX]
    simp only [C_x]; linarith
  have hdZ_final : ‖dZ‖ ≤ ((2 * α + 2 * C_M * (‖T.matrix⁻¹‖ * (ε_g + L_J * h) + h * C_J * L_x) *
      C_x) / h) * (‖δEff‖ + ‖θ‖) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hh, mul_comm _ h]
    calc
      h * ‖dZ‖ ≤ 2 * α * (‖δEff‖ + ‖θ‖) + 2 * γ * ‖dX‖ := hdZ_elim
      _ ≤ 2 * α * (‖δEff‖ + ‖θ‖) + 2 * γ * (C_x * (‖δEff‖ + ‖θ‖)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hdX_final (by positivity))
      _ = _ := by simp only [γ]; ring
  exact ⟨hdX_final, hdZ_final⟩

/-- **Perturbation theorem for Runge–Kutta stage solutions of index-2 Hessenberg DAEs**
(Hairer–Lubich–Roche 1989, Theorem 4.2): under invertibility of `T.matrix` and `M_i = J_i K_i`,
uniform operator-norm bounds on `(J_i K_i)⁻¹`, `J_i`, `K_i`, stage variation
`‖J_i - J_j‖ ≤ L_J * h`, and linearization remainder bounds with contraction smallness
`< 1 / 2`, the perturbed and unperturbed stage solutions satisfy `‖Xp - Xn‖ ≤ C_x * (‖δ‖ + ‖θ‖)`
and `‖Zp - Zn‖ ≤ (C_z / h) * (‖δ‖ + ‖θ‖)`. -/
theorem norm_daeStage_sub_le {T : ButcherTableau s} (hA : IsUnit T.matrix.det)
    {f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ)}
    {g : (Fin nx → ℝ) → (Fin nz → ℝ)} {t₀ h : ℝ} (hh : 0 < h) {x₀ : Fin nx → ℝ}
    {δ : Fin s → (Fin nx → ℝ)} {θ : Fin s → (Fin nz → ℝ)}
    {Xn Xp : Fin s → (Fin nx → ℝ)} {Zn Zp : Fin s → (Fin nz → ℝ)}
    (hn : T.IsDAEStageSolution f g t₀ h x₀ Xn Zn)
    (hp : T.IsPerturbedDAEStageSolution f g t₀ h x₀ δ θ Xp Zp)
    {J : Fin s → Matrix (Fin nz) (Fin nx) ℝ} {K : Fin s → Matrix (Fin nx) (Fin nz) ℝ}
    {C_M C_J C_K L_J L_x ε_z ε_g : ℝ}
    (hCM : 0 ≤ C_M) (hCJ : 0 ≤ C_J) (hCK : 0 ≤ C_K)
    (hLJ : 0 ≤ L_J) (hLx : 0 ≤ L_x) (hεz : 0 ≤ ε_z) (hεg : 0 ≤ ε_g)
    (hM : ∀ i : Fin s, IsUnit (J i * K i).det)
    (hM_bd : ∀ i : Fin s, ‖(J i * K i)⁻¹‖ ≤ C_M)
    (hJ_bd : ∀ i : Fin s, ‖J i‖ ≤ C_J) (hK_bd : ∀ i : Fin s, ‖K i‖ ≤ C_K)
    (hJ_lip : ∀ i j : Fin s, ‖J i - J j‖ ≤ L_J * h)
    (hrf : ∀ j : Fin s,
      ‖(f (t₀ + T.nodes j * h) (Xp j) (Zp j) - f (t₀ + T.nodes j * h) (Xn j) (Zn j)) -
          K j *ᵥ (Zp j - Zn j)‖ ≤ L_x * ‖Xp j - Xn j‖ + ε_z * ‖Zp j - Zn j‖)
    (hrg : ∀ j : Fin s, ‖(g (Xp j) - g (Xn j)) - J j *ᵥ (Xp j - Xn j)‖ ≤ ε_g * ‖Xp j - Xn j‖)
    (hsmall :
      let γ := C_M * (‖T.matrix⁻¹‖ * (ε_g + L_J * h) + h * C_J * L_x)
      let η := C_M * C_J * ε_z
      η < 1 / 2 ∧ ‖T.matrix‖ * ((h * L_x + 2 * C_K * γ) + 2 * ε_z * γ) < 1 / 2) :
    let α := C_M * ‖T.matrix⁻¹‖ * (1 + C_J)
    let C_x := 2 * (1 + 2 * ‖T.matrix‖ * (C_K + ε_z) * α)
    let C_z := 2 * α + 2 * C_M * (‖T.matrix⁻¹‖ * (ε_g + L_J * h) + h * C_J * L_x) * C_x
    ‖Xp - Xn‖ ≤ C_x * (‖δ‖ + ‖θ‖) ∧ ‖Zp - Zn‖ ≤ (C_z / h) * (‖δ‖ + ‖θ‖) := by
  have hres := norm_daeStage_sub_le_of_pair hA hh (gStage := fun _ ↦ g)
    (fun i ↦ by rw [hn.1 i, add_zero]) hn.2 hp.1 hp.2
    hCM hCJ hCK hLJ hLx hεz hεg hM hM_bd hJ_bd hK_bd hJ_lip hrf hrg hsmall
  have hδ : (fun i : Fin s ↦ (x₀ - x₀) + (δ i - 0)) = δ := by ext i r; simp
  dsimp only at hres ⊢; rwa [hδ] at hres

/-- **Main-step differential perturbation bound** (Hairer–Lubich–Roche 1989, Theorem 4.2):
`‖x^p⁺ - x^n⁺‖ ≤ C_xs * (‖δ‖ + ‖θ‖) + ‖δ_step‖`. -/
theorem norm_daeDiffStep_sub_le {T : ButcherTableau s}
    {f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ)} {t₀ h : ℝ} (hh : 0 < h)
    {x₀ : Fin nx → ℝ} {δ : Fin s → (Fin nx → ℝ)} {θ : Fin s → (Fin nz → ℝ)}
    {δ_step : Fin nx → ℝ} {Xn Xp : Fin s → (Fin nx → ℝ)} {Zn Zp : Fin s → (Fin nz → ℝ)}
    {K : Fin s → Matrix (Fin nx) (Fin nz) ℝ} {C_K L_x ε_z C_x C_z : ℝ}
    (hCK : 0 ≤ C_K) (hLx : 0 ≤ L_x) (hεz : 0 ≤ ε_z)
    (hK_bd : ∀ i : Fin s, ‖K i‖ ≤ C_K)
    (hrf : ∀ j : Fin s,
      ‖(f (t₀ + T.nodes j * h) (Xp j) (Zp j) - f (t₀ + T.nodes j * h) (Xn j) (Zn j)) -
          K j *ᵥ (Zp j - Zn j)‖ ≤ L_x * ‖Xp j - Xn j‖ + ε_z * ‖Zp j - Zn j‖)
    (hX_bd : ‖Xp - Xn‖ ≤ C_x * (‖δ‖ + ‖θ‖)) (hZ_bd : ‖Zp - Zn‖ ≤ (C_z / h) * (‖δ‖ + ‖θ‖)) :
    ‖(T.daeDiffStepUpdate f t₀ h x₀ Xp Zp + δ_step) -
        T.daeDiffStepUpdate f t₀ h x₀ Xn Zn‖ ≤
      T.weightNorm * (h * L_x * C_x + (C_K + ε_z) * C_z) * (‖δ‖ + ‖θ‖) + ‖δ_step‖ := by
  have hsplit : (T.daeDiffStepUpdate f t₀ h x₀ Xp Zp + δ_step) -
        T.daeDiffStepUpdate f t₀ h x₀ Xn Zn =
      h • (∑ i : Fin s, T.weights i •
        (f (t₀ + T.nodes i * h) (Xp i) (Zp i) - f (t₀ + T.nodes i * h) (Xn i) (Zn i))) +
        δ_step := by
    rw [daeDiffStepUpdate_def, daeDiffStepUpdate_def, add_sub_right_comm,
      add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1; congr 1; ext i
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_sub]
  rw [hsplit]; refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  have hdf : ∀ i : Fin s,
      ‖f (t₀ + T.nodes i * h) (Xp i) (Zp i) - f (t₀ + T.nodes i * h) (Xn i) (Zn i)‖ ≤
        L_x * ‖Xp - Xn‖ + (C_K + ε_z) * ‖Zp - Zn‖ := fun i ↦ by
    set diff := f (t₀ + T.nodes i * h) (Xp i) (Zp i) - f (t₀ + T.nodes i * h) (Xn i) (Zn i)
    set rem := diff - K i *ᵥ (Zp i - Zn i)
    have hde : diff = rem + K i *ᵥ (Zp i - Zn i) := by simp only [rem]; abel
    have hKdz : ‖K i *ᵥ (Zp i - Zn i)‖ ≤ C_K * ‖Zp - Zn‖ :=
      norm_mulVec_le_of_norm_le hCK (hK_bd i) (norm_le_pi_norm (Zp - Zn) i)
    have hr : ‖rem‖ ≤ L_x * ‖Xp - Xn‖ + ε_z * ‖Zp - Zn‖ := (hrf i).trans (add_le_add
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Xp - Xn) i) hLx)
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Zp - Zn) i) hεz))
    linarith [hde ▸ norm_add_le rem (K i *ᵥ (Zp i - Zn i))]
  have hsum : ‖∑ i : Fin s, T.weights i •
      (f (t₀ + T.nodes i * h) (Xp i) (Zp i) - f (t₀ + T.nodes i * h) (Xn i) (Zn i))‖ ≤
      T.weightNorm * (L_x * ‖Xp - Xn‖ + (C_K + ε_z) * ‖Zp - Zn‖) := by
    simpa [weightNorm_def] using norm_sum_weights_smul_le T.weights _ hdf
  have hhZ : h * ‖Zp - Zn‖ ≤ C_z * (‖δ‖ + ‖θ‖) :=
    (mul_le_mul_of_nonneg_left hZ_bd hh.le).trans_eq (by field_simp [hh.ne'])
  calc
    h * ‖∑ i : Fin s, T.weights i •
        (f (t₀ + T.nodes i * h) (Xp i) (Zp i) - f (t₀ + T.nodes i * h) (Xn i) (Zn i))‖
        ≤ T.weightNorm * (h * L_x * ‖Xp - Xn‖ + (C_K + ε_z) * (h * ‖Zp - Zn‖)) := by
          nlinarith [hh.le, hsum]
    _ ≤ T.weightNorm * (h * L_x * (C_x * (‖δ‖ + ‖θ‖)) + (C_K + ε_z) * (C_z * (‖δ‖ + ‖θ‖))) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hX_bd
          (mul_nonneg hh.le hLx)) (mul_le_mul_of_nonneg_left hhZ (add_nonneg hCK hεz)))
          T.weightNorm_nonneg
    _ = T.weightNorm * (h * L_x * C_x + (C_K + ε_z) * C_z) * (‖δ‖ + ‖θ‖) := by ring

/-- **Main-step algebraic perturbation bound** (Hairer–Lubich–Roche 1989, Theorem 4.2):
`‖z^p⁺ - z^n⁺‖ ≤ (T.invWeightNorm * C_z / h) * (‖δ‖ + ‖θ‖) + ‖δ_alg‖`. -/
theorem norm_daeAlgStep_sub_le {T : ButcherTableau s} {h : ℝ} {z₀ : Fin nz → ℝ}
    {δ : Fin s → (Fin nx → ℝ)} {θ : Fin s → (Fin nz → ℝ)} {δ_alg : Fin nz → ℝ}
    {Zn Zp : Fin s → (Fin nz → ℝ)} {C_z : ℝ}
    (hZ_bd : ‖Zp - Zn‖ ≤ (C_z / h) * (‖δ‖ + ‖θ‖)) :
    ‖(T.daeAlgStepUpdate z₀ Zp + δ_alg) - T.daeAlgStepUpdate z₀ Zn‖ ≤
      (T.invWeightNorm * C_z / h) * (‖δ‖ + ‖θ‖) + ‖δ_alg‖ := by
  have hsplit : (T.daeAlgStepUpdate z₀ Zp + δ_alg) - T.daeAlgStepUpdate z₀ Zn =
      (∑ j : Fin s, T.invWeights j • (Zp j - Zn j)) + δ_alg := by
    rw [daeAlgStepUpdate_def, daeAlgStepUpdate_def]; simp_rw [smul_sub, Finset.sum_sub_distrib]
    abel
  rw [hsplit]; refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  calc
    ‖∑ j : Fin s, T.invWeights j • (Zp j - Zn j)‖
        ≤ T.invWeightNorm * ‖Zp - Zn‖ := by
          simpa [invWeightNorm_def] using
            norm_sum_weights_smul_le T.invWeights (fun j ↦ Zp j - Zn j)
              (norm_le_pi_norm (Zp - Zn))
    _ ≤ (T.invWeightNorm * C_z / h) * (‖δ‖ + ‖θ‖) :=
        (mul_le_mul_of_nonneg_left hZ_bd T.invWeightNorm_nonneg).trans_eq (by ring)

end PerturbationTheory

/-! ### Oblique Projections and One-Step Contraction Stability -/

section ObliqueProjections

variable {nx nz : ℕ}

/-- The oblique normal projection `P = K * (J * K)⁻¹ * J` onto `range K` along `ker J`. -/
@[expose] noncomputable def daeNormalProj (J : Matrix (Fin nz) (Fin nx) ℝ)
    (K : Matrix (Fin nx) (Fin nz) ℝ) : Matrix (Fin nx) (Fin nx) ℝ := K * (J * K)⁻¹ * J

/-- Definitional unfolding of `daeNormalProj`. -/
lemma daeNormalProj_def (J : Matrix (Fin nz) (Fin nx) ℝ) (K : Matrix (Fin nx) (Fin nz) ℝ) :
    daeNormalProj J K = K * (J * K)⁻¹ * J := rfl

/-- The complementary oblique tangent projection `Q = 1 - P = 1 - K * (J * K)⁻¹ * J` onto `ker J`
along `range K`. -/
@[expose] noncomputable def daeTangentProj (J : Matrix (Fin nz) (Fin nx) ℝ)
    (K : Matrix (Fin nx) (Fin nz) ℝ) : Matrix (Fin nx) (Fin nx) ℝ := 1 - daeNormalProj J K

/-- Definitional unfolding of `daeTangentProj`. -/
lemma daeTangentProj_def (J : Matrix (Fin nz) (Fin nx) ℝ) (K : Matrix (Fin nx) (Fin nz) ℝ) :
    daeTangentProj J K = 1 - daeNormalProj J K := rfl

/-- Decomposition `P + Q = 1` of the oblique normal and tangent projections. -/
@[simp, grind =] lemma daeNormalProj_add_daeTangentProj (J : Matrix (Fin nz) (Fin nx) ℝ)
    (K : Matrix (Fin nx) (Fin nz) ℝ) : daeNormalProj J K + daeTangentProj J K = 1 := by
  rw [daeTangentProj_def, add_sub_cancel]

/-- Idempotence `P * P = P` of the oblique normal projection when `J * K` is invertible. -/
theorem daeNormalProj_mul_self {J : Matrix (Fin nz) (Fin nx) ℝ}
    {K : Matrix (Fin nx) (Fin nz) ℝ} (hM : IsUnit (J * K).det) :
    daeNormalProj J K * daeNormalProj J K = daeNormalProj J K := by
  rw [daeNormalProj_def]
  calc
    (K * (J * K)⁻¹ * J) * (K * (J * K)⁻¹ * J)
        = K * ((J * K)⁻¹ * (J * K)) * (J * K)⁻¹ * J := by simp only [Matrix.mul_assoc]
    _ = K * (J * K)⁻¹ * J := by rw [Matrix.nonsing_inv_mul _ hM, Matrix.mul_one]

/-- Idempotence `Q * Q = Q` of the oblique tangent projection when `J * K` is invertible. -/
theorem daeTangentProj_mul_self {J : Matrix (Fin nz) (Fin nx) ℝ}
    {K : Matrix (Fin nx) (Fin nz) ℝ} (hM : IsUnit (J * K).det) :
    daeTangentProj J K * daeTangentProj J K = daeTangentProj J K := by
  have h1 : (1 - daeNormalProj J K) * (1 - daeNormalProj J K) =
      1 - daeNormalProj J K - (daeNormalProj J K - daeNormalProj J K * daeNormalProj J K) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
      Matrix.one_mul (daeNormalProj J K), Matrix.mul_one (daeNormalProj J K)]
  rw [daeTangentProj_def, h1, daeNormalProj_mul_self hM, sub_self, sub_zero]

/-- Annihilation `J * Q = 0` of the tangent projection by the constraint Jacobian `J`. -/
theorem mul_daeTangentProj_eq_zero {J : Matrix (Fin nz) (Fin nx) ℝ}
    {K : Matrix (Fin nx) (Fin nz) ℝ} (hM : IsUnit (J * K).det) :
    J * daeTangentProj J K = 0 := by
  rw [daeTangentProj_def, daeNormalProj_def, Matrix.mul_sub, Matrix.mul_one]
  have h1 : J * (K * (J * K)⁻¹ * J) = J := by
    calc
      J * (K * (J * K)⁻¹ * J) = ((J * K) * (J * K)⁻¹) * J := by simp only [Matrix.mul_assoc]
      _ = J := by rw [Matrix.mul_nonsing_inv _ hM, Matrix.one_mul]
  rw [h1, sub_self]

/-- Invariance `P * K = K` of the column space of `K` under the oblique normal projection. -/
theorem daeNormalProj_mul_eq_self {J : Matrix (Fin nz) (Fin nx) ℝ}
    {K : Matrix (Fin nx) (Fin nz) ℝ} (hM : IsUnit (J * K).det) :
    daeNormalProj J K * K = K := by
  rw [daeNormalProj_def]
  calc
    K * (J * K)⁻¹ * J * K = K * ((J * K)⁻¹ * (J * K)) := by simp only [Matrix.mul_assoc]
    _ = K := by rw [Matrix.nonsing_inv_mul _ hM, Matrix.mul_one]

/-- Annihilation `Q * K = 0` of `K` by the oblique tangent projection. -/
theorem daeTangentProj_mul_eq_zero {J : Matrix (Fin nz) (Fin nx) ℝ}
    {K : Matrix (Fin nx) (Fin nz) ℝ} (hM : IsUnit (J * K).det) :
    daeTangentProj J K * K = 0 := by
  rw [daeTangentProj_def, Matrix.sub_mul, Matrix.one_mul, daeNormalProj_mul_eq_self hM, sub_self]

/-- Orthogonality `P * Q = 0` of the complementary oblique projections. -/
theorem daeNormalProj_mul_daeTangentProj {J : Matrix (Fin nz) (Fin nx) ℝ}
    {K : Matrix (Fin nx) (Fin nz) ℝ} (hM : IsUnit (J * K).det) :
    daeNormalProj J K * daeTangentProj J K = 0 := by
  rw [daeTangentProj_def, Matrix.mul_sub, Matrix.mul_one, daeNormalProj_mul_self hM, sub_self]

end ObliqueProjections

section OneStepStability

variable {s nx nz : ℕ}

/-- **One-step oblique-projection stability contraction** (Hairer–Lubich–Roche 1989, Theorem 4.4):
when `T.stabilityAtInfinity = 0` (`R(∞) = 0`), `IsUnit T.matrix.det`, `J₀ * K₀` is invertible, and
the initial differential perturbation `δ` satisfies `‖J₀ *ᵥ δ‖ ≤ C_n * h * ‖δ‖`, the leading normal
component `P₀ *ᵥ δ` cancels in `x^p⁺ - x^n⁺`, yielding `‖x^p⁺ - x^n⁺‖ ≤ (1 + Λ * h) * ‖δ‖`. -/
theorem norm_daeDiffStep_sub_le_one_add {T : ButcherTableau s} (hA : IsUnit T.matrix.det)
    (hR : T.stabilityAtInfinity = 0)
    {f : ℝ → (Fin nx → ℝ) → (Fin nz → ℝ) → (Fin nx → ℝ)}
    {g : (Fin nx → ℝ) → (Fin nz → ℝ)} {t₀ h : ℝ} (hh : 0 < h) {x₀ : Fin nx → ℝ}
    {δ : Fin nx → ℝ} {Xn Xp : Fin s → (Fin nx → ℝ)} {Zn Zp : Fin s → (Fin nz → ℝ)}
    (hn : T.IsDAEStageSolution f g t₀ h x₀ Xn Zn)
    (hp : T.IsPerturbedDAEStageSolution f g t₀ h x₀ (fun _ ↦ δ) 0 Xp Zp)
    {J₀ : Matrix (Fin nz) (Fin nx) ℝ} {K₀ : Matrix (Fin nx) (Fin nz) ℝ}
    (hM₀ : IsUnit (J₀ * K₀).det) {C_M C_K L_x L_z L_g C_n C_x C_z : ℝ}
    (hCM : 0 ≤ C_M) (hCK : 0 ≤ C_K) (hLx : 0 ≤ L_x) (hLz : 0 ≤ L_z) (hLg : 0 ≤ L_g)
    (hM₀_bd : ‖(J₀ * K₀)⁻¹‖ ≤ C_M) (hK₀_bd : ‖K₀‖ ≤ C_K) (hJδ : ‖J₀ *ᵥ δ‖ ≤ C_n * h * ‖δ‖)
    (hrf : ∀ j : Fin s,
      ‖(f (t₀ + T.nodes j * h) (Xp j) (Zp j) - f (t₀ + T.nodes j * h) (Xn j) (Zn j)) -
          K₀ *ᵥ (Zp j - Zn j)‖ ≤ L_x * ‖Xp j - Xn j‖ + L_z * h * ‖Zp j - Zn j‖)
    (hrg : ∀ j : Fin s,
      ‖(g (Xp j) - g (Xn j)) - J₀ *ᵥ (Xp j - Xn j)‖ ≤ L_g * h * ‖Xp j - Xn j‖)
    (hX_bd : ‖Xp - Xn‖ ≤ C_x * ‖δ‖) (hZ_bd : ‖Zp - Zn‖ ≤ (C_z / h) * ‖δ‖) :
    let Λ := T.weightNorm * (L_x * C_x + L_z * C_z) +
      C_K * C_M * (T.invWeightNorm * L_g * C_x + C_n +
        ‖J₀‖ * T.weightNorm * (L_x * C_x + L_z * C_z))
    ‖(T.daeDiffStepUpdate f t₀ h x₀ Xp Zp + δ) -
        T.daeDiffStepUpdate f t₀ h x₀ Xn Zn‖ ≤ (1 + Λ * h) * ‖δ‖ := by
  intro Λ
  set dX : Fin s → (Fin nx → ℝ) := Xp - Xn
  set dZ : Fin s → (Fin nz → ℝ) := Zp - Zn
  set rf : Fin s → (Fin nx → ℝ) := fun j ↦
    (f (t₀ + T.nodes j * h) (Xp j) (Zp j) - f (t₀ + T.nodes j * h) (Xn j) (Zn j)) - K₀ *ᵥ dZ j
  set rg : Fin s → (Fin nz → ℝ) := fun j ↦ (g (Xp j) - g (Xn j)) - J₀ *ᵥ dX j
  set w : Fin nx → ℝ := h • ∑ i : Fin s, T.weights i • rf i
  set sZ : Fin nz → ℝ := h • ∑ i : Fin s, T.weights i • dZ i
  set dx : Fin nx → ℝ := (T.daeDiffStepUpdate f t₀ h x₀ Xp Zp + δ) -
    T.daeDiffStepUpdate f t₀ h x₀ Xn Zn
  -- Step 1: Decompose `dx = δ + w + K₀ *ᵥ sZ`.
  have hdx_eq : dx = δ + w + K₀ *ᵥ sZ := by
    have hdiff : dx = δ + h • ∑ i : Fin s, T.weights i •
        (f (t₀ + T.nodes i * h) (Xp i) (Zp i) - f (t₀ + T.nodes i * h) (Xn i) (Zn i)) := by
      simp only [dx, daeDiffStepUpdate_def]; simp_rw [smul_sub, Finset.sum_sub_distrib, smul_sub]
      abel
    have hsum : ∑ i : Fin s, T.weights i •
        (f (t₀ + T.nodes i * h) (Xp i) (Zp i) - f (t₀ + T.nodes i * h) (Xn i) (Zn i)) =
        (∑ i : Fin s, T.weights i • rf i) + K₀ *ᵥ (∑ i : Fin s, T.weights i • dZ i) := by
      rw [Matrix.mulVec_sum]; simp_rw [Matrix.mulVec_smul, ← Finset.sum_add_distrib, ← smul_add]
      exact Finset.sum_congr rfl fun i _ ↦ by congr 1; simp only [rf]; abel
    rw [hdiff, hsum, smul_add, Matrix.mulVec_smul]; simp only [w]; abel
  -- Step 2: Cancel `δ` in the `b⁻`-representation via `R(∞) = 0`, giving `J₀ *ᵥ dx = -∑ b⁻_j rg_j`.
  have hdx_bbar : dx = ∑ j : Fin s, T.invWeights j • dX j := by
    have h1 := T.daeDiffStepUpdate_eq_sum_invWeights hA hp
    have h2 := T.daeDiffStepUpdate_eq_sum_invWeights hA
      (isPerturbedDAEStageSolution_zero_iff.mpr hn)
    have hδ_sum : ∑ j : Fin s, T.invWeights j • δ = δ := by
      rw [← Finset.sum_smul, sum_invWeights_eq_one_of_stabilityAtInfinity_eq_zero hR, one_smul]
    have hsub : (∑ j : Fin s, T.invWeights j • (Xp j - x₀ - δ)) -
        (∑ j : Fin s, T.invWeights j • (Xn j - x₀ - 0)) =
        (∑ j : Fin s, T.invWeights j • dX j) - ∑ j : Fin s, T.invWeights j • δ := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← smul_sub, ← smul_sub]; congr 1; simp only [dX, Pi.sub_apply]; abel
    calc
      dx = ((∑ j : Fin s, T.invWeights j • (Xp j - x₀ - δ)) -
            (∑ j : Fin s, T.invWeights j • (Xn j - x₀ - 0))) + δ := by
          simp only [dx, h1, h2, Pi.zero_apply]; abel
      _ = ∑ j : Fin s, T.invWeights j • dX j := by rw [hsub, hδ_sum, sub_add_cancel]
  have hJdx : J₀ *ᵥ dx = -∑ j : Fin s, T.invWeights j • rg j := by
    rw [hdx_bbar, Matrix.mulVec_sum]; simp_rw [Matrix.mulVec_smul]; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      have hJj : J₀ *ᵥ dX j = -rg j := by
        simp only [rg, hp.2 j, hn.2 j, Pi.zero_apply, sub_zero, zero_sub, neg_neg]
      rw [hJj, smul_neg]
  -- Step 3: Solve for `sZ = (J₀ * K₀)⁻¹ *ᵥ (J₀ *ᵥ dx - J₀ *ᵥ δ - J₀ *ᵥ w)`.
  have hsZ : sZ = (J₀ * K₀)⁻¹ *ᵥ (J₀ *ᵥ dx - J₀ *ᵥ δ - J₀ *ᵥ w) := by
    have hMK : (J₀ * K₀) *ᵥ sZ = J₀ *ᵥ dx - J₀ *ᵥ δ - J₀ *ᵥ w := by
      have hJeq : J₀ *ᵥ dx = J₀ *ᵥ δ + J₀ *ᵥ w + (J₀ * K₀) *ᵥ sZ := by
        rw [hdx_eq, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec]
      rw [hJeq]; abel
    calc
      sZ = ((J₀ * K₀)⁻¹ * (J₀ * K₀)) *ᵥ sZ := by
          rw [Matrix.nonsing_inv_mul _ hM₀, Matrix.one_mulVec]
      _ = (J₀ * K₀)⁻¹ *ᵥ ((J₀ * K₀) *ᵥ sZ) := by rw [Matrix.mulVec_mulVec]
      _ = _ := by rw [hMK]
  -- Step 4: Bound `‖w‖`, `‖J₀ *ᵥ dx‖`, and `‖K₀ *ᵥ sZ‖`, then combine.
  have hw_bd : ‖w‖ ≤ T.weightNorm * (L_x * C_x + L_z * C_z) * h * ‖δ‖ := by
    rw [show w = h • ∑ i : Fin s, T.weights i • rf i from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos hh]
    have hrf_i : ∀ i : Fin s, ‖rf i‖ ≤ (L_x * C_x + L_z * C_z) * ‖δ‖ := fun i ↦ by
      have hhZ : h * ‖dZ‖ ≤ C_z * ‖δ‖ :=
        (mul_le_mul_of_nonneg_left hZ_bd hh.le).trans_eq (by field_simp [hh.ne'])
      have h1 : ‖rf i‖ ≤ L_x * ‖dX‖ + L_z * h * ‖dZ‖ := (hrf i).trans (add_le_add
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm dX i) hLx)
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm dZ i) (mul_nonneg hLz hh.le)))
      nlinarith [mul_le_mul_of_nonneg_left hX_bd hLx, mul_le_mul_of_nonneg_left hhZ hLz]
    have hsum : ‖∑ i : Fin s, T.weights i • rf i‖ ≤
        T.weightNorm * ((L_x * C_x + L_z * C_z) * ‖δ‖) := by
      simpa [weightNorm_def] using norm_sum_weights_smul_le T.weights rf hrf_i
    nlinarith [hh.le]
  have hJdx_bd : ‖J₀ *ᵥ dx‖ ≤ T.invWeightNorm * L_g * C_x * h * ‖δ‖ := by
    rw [hJdx, norm_neg]
    have hrg_j : ∀ j : Fin s, ‖rg j‖ ≤ L_g * C_x * h * ‖δ‖ := fun j ↦
      (hrg j).trans ((mul_le_mul_of_nonneg_left (norm_le_pi_norm dX j) (mul_nonneg hLg hh.le)).trans
        ((mul_le_mul_of_nonneg_left hX_bd (mul_nonneg hLg hh.le)).trans_eq (by ring)))
    simpa [invWeightNorm_def, mul_assoc] using norm_sum_weights_smul_le T.invWeights rg hrg_j
  have hKsZ_bd : ‖K₀ *ᵥ sZ‖ ≤
      C_K * C_M * (T.invWeightNorm * L_g * C_x + C_n +
        ‖J₀‖ * T.weightNorm * (L_x * C_x + L_z * C_z)) * h * ‖δ‖ := by
    have hJw : ‖J₀ *ᵥ w‖ ≤ ‖J₀‖ * (T.weightNorm * (L_x * C_x + L_z * C_z) * h * ‖δ‖) :=
      norm_mulVec_le_of_norm_le (norm_nonneg J₀) le_rfl hw_bd
    have hinner : ‖J₀ *ᵥ dx - J₀ *ᵥ δ - J₀ *ᵥ w‖ ≤
        (T.invWeightNorm * L_g * C_x + C_n +
          ‖J₀‖ * T.weightNorm * (L_x * C_x + L_z * C_z)) * h * ‖δ‖ := by
      linarith [norm_sub_le (J₀ *ᵥ dx - J₀ *ᵥ δ) (J₀ *ᵥ w), norm_sub_le (J₀ *ᵥ dx) (J₀ *ᵥ δ)]
    have hsZ_bd : ‖sZ‖ ≤ C_M * ((T.invWeightNorm * L_g * C_x + C_n +
          ‖J₀‖ * T.weightNorm * (L_x * C_x + L_z * C_z)) * h * ‖δ‖) := by
      rw [hsZ]; exact norm_mulVec_le_of_norm_le hCM hM₀_bd hinner
    exact (norm_mulVec_le_of_norm_le hCK hK₀_bd hsZ_bd).trans_eq (by ring)
  calc
    ‖dx‖ ≤ ‖δ + w‖ + ‖K₀ *ᵥ sZ‖ := hdx_eq ▸ norm_add_le _ _
    _ ≤ (‖δ‖ + ‖w‖) + ‖K₀ *ᵥ sZ‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (1 + Λ * h) * ‖δ‖ := by simp only [Λ]; linarith

end OneStepStability

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

/-- The canonical 2D differential / 1D algebraic Hessenberg index-2 DAE right-hand side
`f(t, (x₁, x₂), z) = (z, x₁)`. -/
@[expose] def testIndexTwoF (_ : ℝ) (x : Fin 2 → ℝ) (z : Fin 1 → ℝ) : Fin 2 → ℝ := ![z 0, x 0]

/-- The canonical 1D algebraic constraint `g(x₁, x₂) = (x₁)` for the 2D/1D index-2 DAE. -/
@[expose] def testIndexTwoG (x : Fin 2 → ℝ) : Fin 1 → ℝ := ![x 0]

/-- Exact Jacobian `g_x = [1, 0]` of `testIndexTwoG`. -/
@[expose] def testIndexTwoJ : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Exact coupling matrix `f_z = [1, 0]ᵀ` of `testIndexTwoF`. -/
@[expose] def testIndexTwoK : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Definitional unfolding of `testIndexTwoF`. -/
lemma testIndexTwoF_def :
    testIndexTwoF = fun (_ : ℝ) (x : Fin 2 → ℝ) (z : Fin 1 → ℝ) ↦ ![z 0, x 0] := rfl

/-- Definitional unfolding of `testIndexTwoG`. -/
lemma testIndexTwoG_def : testIndexTwoG = fun (x : Fin 2 → ℝ) ↦ ![x 0] := rfl

/-- Definitional unfolding of `testIndexTwoJ`. -/
lemma testIndexTwoJ_def : testIndexTwoJ = Matrix.of fun _ j ↦ if j = 0 then 1 else 0 := rfl

/-- Definitional unfolding of `testIndexTwoK`. -/
lemma testIndexTwoK_def : testIndexTwoK = Matrix.of fun i _ ↦ if i = 0 then 1 else 0 := rfl

private lemma backwardEulerTableau_matrix_eq_one :
    backwardEulerTableau.matrix = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp

/-- The 1-stage Backward Euler tableau has invertible coefficient matrix `A = (1)`. -/
theorem backwardEulerTableau_isUnit_det : IsUnit backwardEulerTableau.matrix.det := by
  rw [backwardEulerTableau_matrix_eq_one, Matrix.det_one]; exact isUnit_one

/-- The 1-stage Backward Euler tableau satisfies `R(∞) = 0`. -/
theorem backwardEulerTableau_stabilityAtInfinity :
    backwardEulerTableau.stabilityAtInfinity = 0 :=
  backwardEulerTableau.stabilityAtInfinity_eq_zero backwardEulerTableau_isUnit_det
    ⟨0, by ext j; fin_cases j; simp⟩

/-- **Sharpness witness for the `1 / h` algebraic perturbation amplification**:
on `x₁' = z`, `x₂' = x₁`, `0 = x₁` discretized by 1-stage Backward Euler at any `h > 0`,
a differential perturbation `δ = (δ₁, 0)` yields `‖Zp - Zn‖ = ‖δ‖ / h`. -/
theorem backwardEuler_indexTwoDAE_alg_blowup_sharp {h : ℝ} (hh : 0 < h) (δ₁ : ℝ) :
    let x₀ : Fin 2 → ℝ := ![0, 0]
    let δ : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![δ₁, 0]
    let Xn : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![0, 0]
    let Zn : Fin 1 → (Fin 1 → ℝ) := fun _ ↦ ![0]
    let Xp : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![0, 0]
    let Zp : Fin 1 → (Fin 1 → ℝ) := fun _ ↦ ![-δ₁ / h]
    backwardEulerTableau.IsDAEStageSolution testIndexTwoF testIndexTwoG 0 h x₀ Xn Zn ∧
      backwardEulerTableau.IsPerturbedDAEStageSolution testIndexTwoF testIndexTwoG 0 h x₀
        δ 0 Xp Zp ∧
      ‖Zp - Zn‖ = ‖δ‖ / h := by
  intro x₀ δ Xn Zn Xp Zp
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · ext r; fin_cases i; fin_cases r <;> simp [Xn, Zn, x₀, testIndexTwoF]
    · ext r; fin_cases i; fin_cases r; simp [Xn, testIndexTwoG]
  · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · ext r; fin_cases i; fin_cases r
      · simp only [Xp, Zp, x₀, δ, testIndexTwoF, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          backwardEulerTableau_matrix_apply, one_smul, smul_eq_mul]
        change (0 : ℝ) = 0 + h * (-δ₁ / h) + δ₁; field_simp [hh.ne']; ring
      · simp [Xp, Zp, x₀, δ, testIndexTwoF]
    · ext r; fin_cases i; fin_cases r; simp [Xp, testIndexTwoG]
  · have h1 : ‖Zp - Zn‖ = |δ₁| / h := by simp [Pi.norm_def, Zp, Zn, abs_of_pos hh]
    have hvec : ‖(![δ₁, 0] : Fin 2 → ℝ)‖ = |δ₁| :=
      le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg δ₁)).2 fun i ↦ by fin_cases i <;> simp)
        (by simpa using norm_le_pi_norm (![δ₁, 0] : Fin 2 → ℝ) 0)
    have h2 : ‖δ‖ = |δ₁| := le_antisymm
      ((pi_norm_le_iff_of_nonneg (abs_nonneg δ₁)).2 fun _ ↦ hvec.le) (by simp [δ, hvec])
    rw [h1, h2]

/-- **Joint non-vacuity witness for `norm_daeStage_sub_le`**: on `x₁' = z`, `x₂' = x₁`, `0 = x₁`
with 1-stage Backward Euler (`h = 1 / 8`), every hypothesis of the perturbation theorem holds
simultaneously (`γ = h = 1/8`, contraction factor `3/8 < 1/2`) and the resulting bounds hold. -/
theorem backwardEuler_indexTwoDAE_nonvacuous (δ₁ : ℝ) :
    let h : ℝ := 1 / 8
    let x₀ : Fin 2 → ℝ := ![0, 0]
    let δ : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![δ₁, 0]
    let Xn : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![0, 0]
    let Zn : Fin 1 → (Fin 1 → ℝ) := fun _ ↦ ![0]
    let Xp : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![0, 0]
    let Zp : Fin 1 → (Fin 1 → ℝ) := fun _ ↦ ![-δ₁ / h]
    backwardEulerTableau.IsDAEStageSolution testIndexTwoF testIndexTwoG 0 h x₀ Xn Zn ∧
      backwardEulerTableau.IsPerturbedDAEStageSolution testIndexTwoF testIndexTwoG 0 h x₀
        δ 0 Xp Zp ∧
      ‖Xp - Xn‖ ≤ 10 * (‖δ‖ + ‖(0 : Fin 1 → (Fin 1 → ℝ))‖) ∧
      ‖Zp - Zn‖ ≤ (4 / h) * (‖δ‖ + ‖(0 : Fin 1 → (Fin 1 → ℝ))‖) := by
  intro h x₀ δ Xn Zn Xp Zp
  have hh : 0 < h := by norm_num [h]
  obtain ⟨hn, hp, hZ_exact⟩ := backwardEuler_indexTwoDAE_alg_blowup_sharp hh δ₁
  have hJK : testIndexTwoJ * testIndexTwoK = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, testIndexTwoJ, testIndexTwoK]
  have hA_norm : ‖backwardEulerTableau.matrix‖ = 1 := by
    rw [backwardEulerTableau_matrix_eq_one]; simp
  have hAinv_norm : ‖backwardEulerTableau.matrix⁻¹‖ = 1 := by
    rw [backwardEulerTableau_matrix_eq_one, inv_one]; simp
  have hJ_norm : ‖testIndexTwoJ‖ ≤ 1 := by
    rw [Matrix.linfty_opNorm_def]; simp [Fin.sum_univ_two, testIndexTwoJ]
  have hK_norm : ‖testIndexTwoK‖ ≤ 1 := by
    rw [Matrix.linfty_opNorm_def]
    have hsup : Finset.univ.sup (fun i : Fin 2 ↦ ∑ j : Fin 1, ‖testIndexTwoK i j‖₊) ≤ 1 :=
      Finset.sup_le fun i _ ↦ by fin_cases i <;> simp [testIndexTwoK]
    exact NNReal.coe_le_coe.mpr hsup
  have hpert := backwardEulerTableau.norm_daeStage_sub_le backwardEulerTableau_isUnit_det hh hn hp
    (J := fun _ ↦ testIndexTwoJ) (K := fun _ ↦ testIndexTwoK)
    (C_M := 1) (C_J := 1) (C_K := 1) (L_J := 0) (L_x := 1) (ε_z := 0) (ε_g := 0)
    zero_le_one zero_le_one zero_le_one le_rfl zero_le_one le_rfl le_rfl
    (fun _ ↦ by rw [hJK, Matrix.det_one]; exact isUnit_one)
    (fun _ ↦ by rw [hJK, inv_one]; simp) (fun _ ↦ hJ_norm) (fun _ ↦ hK_norm) (fun _ _ ↦ by simp)
    (fun j ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun r ↦ by
      fin_cases r
      · simp [testIndexTwoF, testIndexTwoK]
      · have heq : (testIndexTwoF (0 + backwardEulerTableau.nodes j * h) (Xp j) (Zp j) -
            testIndexTwoF (0 + backwardEulerTableau.nodes j * h) (Xn j) (Zn j) -
            testIndexTwoK *ᵥ (Zp j - Zn j)) (1 : Fin 2) = (Xp j - Xn j) 0 := by
          simp [testIndexTwoF, testIndexTwoK, Matrix.mulVec, dotProduct]
        change ‖(testIndexTwoF (0 + backwardEulerTableau.nodes j * h) (Xp j) (Zp j) -
            testIndexTwoF (0 + backwardEulerTableau.nodes j * h) (Xn j) (Zn j) -
            testIndexTwoK *ᵥ (Zp j - Zn j)) (1 : Fin 2)‖ ≤
          1 * ‖Xp j - Xn j‖ + 0 * ‖Zp j - Zn j‖
        rw [heq]; linarith [norm_le_pi_norm (Xp j - Xn j) 0])
    (fun j ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun r ↦ by
      fin_cases r; simp [testIndexTwoG, testIndexTwoJ])
    (by
      rw [hA_norm, hAinv_norm]; change _ ∧ _; rw [show h = 1 / 8 from rfl]
      constructor <;> norm_num)
  have hX_simp : ‖Xp - Xn‖ ≤ 10 * (‖δ‖ + ‖(0 : Fin 1 → (Fin 1 → ℝ))‖) := by
    have h1 := hpert.1; rw [hA_norm, hAinv_norm] at h1
    rw [show (2 * (1 + 2 * (1 : ℝ) * (1 + 0) * (1 * 1 * (1 + 1))) : ℝ) = 10 by norm_num] at h1
    exact h1
  refine ⟨hn, hp, hX_simp, ?_⟩
  rw [hZ_exact, norm_zero, add_zero]
  have : 0 ≤ ‖δ‖ / h := div_nonneg (norm_nonneg δ) hh.le
  linarith [show (4 / h) * ‖δ‖ = 4 * (‖δ‖ / h) by ring]

end ConcreteWitnesses

end ButcherTableau
