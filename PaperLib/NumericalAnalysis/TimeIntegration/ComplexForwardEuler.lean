module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Complex Forward Euler Sub-Stepping and Polynomial Stability Regions

General theory of complex Forward Euler (`cFE`) sub-stepping on arbitrary complex modules,
Dahlquist linear stability regions for complex polynomials, linear-operator polynomial equivalence,
universal complex realization of normalized stability polynomials, and the algebraic obstruction
against purely real second-order `cFE` weights.

## Main declarations

- **Polynomial stability regions (`Dahlquist`)**:
  `Dahlquist.polyStabilityRegion`, `Dahlquist.polyStabilityRegion_def`,
  `Dahlquist.mem_polyStabilityRegion`,
  `Dahlquist.norm_apply_mul_le_of_mem_stabilityRegion`,
  `Dahlquist.norm_mul_le_of_mem_stabilityRegion`,
  `Dahlquist.norm_mul_le_iff_mem_stabilityRegion`,
  `Dahlquist.norm_pow_mul_le_of_mem_stabilityRegion`,
  `Dahlquist.poly_eval_star_of_real_coeffs`,
  `Dahlquist.polyStabilityRegion_conj_iff_of_real_coeffs`,
  `Dahlquist.polyStabilityRegion_conj_iff_expTaylorPolynomial`.
- **Complex Forward Euler sub-stepping (`NumericalAnalysis`)**:
  `NumericalAnalysis.complexEulerStep`, `NumericalAnalysis.complexEulerStep_def`,
  `NumericalAnalysis.complexEulerStep_apply`, `NumericalAnalysis.complexEulerStep_zero`,
  `NumericalAnalysis.complexEulerRollout`, `NumericalAnalysis.complexEulerRollout_def`,
  `NumericalAnalysis.complexEulerRollout_zero`,
  `NumericalAnalysis.complexEulerRollout_succ_last`,
  `NumericalAnalysis.complexEulerRollout_snoc`,
  `NumericalAnalysis.complexEulerRollout_zero_step`,
  `NumericalAnalysis.complexEulerRollout_fin_one`,
  `NumericalAnalysis.complexEulerRollout_fin_two`,
  `NumericalAnalysis.complexEulerRollout_fin_three`.
- **Complex Forward Euler stability polynomials & linear equivalence**:
  `NumericalAnalysis.cfeStabilityPoly`, `NumericalAnalysis.cfeStabilityPoly_def`,
  `NumericalAnalysis.eval_cfeStabilityPoly`, `NumericalAnalysis.cfeStabilityPoly_zero`,
  `NumericalAnalysis.cfeStabilityPoly_succ_last`, `NumericalAnalysis.cfeStabilityPoly_snoc`,
  `NumericalAnalysis.eval_cfeStabilityPoly_zero`,
  `NumericalAnalysis.coeff_cfeStabilityPoly_zero`,
  `NumericalAnalysis.coeff_cfeStabilityPoly_one`,
  `NumericalAnalysis.two_mul_coeff_cfeStabilityPoly_two_add_sum_sq`,
  `NumericalAnalysis.natDegree_cfeStabilityPoly_le`,
  `NumericalAnalysis.cfeStabilityPoly_fin_one`,
  `NumericalAnalysis.cfeStabilityPoly_fin_two`,
  `NumericalAnalysis.cfeStabilityPoly_fin_three`,
  `NumericalAnalysis.complexEulerRollout_linear_eq_aeval`,
  `NumericalAnalysis.complexEulerRollout_dahlquist`.
- **Universal complex realization & real-weight obstruction**:
  `NumericalAnalysis.exists_cfeStabilityPoly_eq`,
  `NumericalAnalysis.not_exists_real_cfe_second_order`,
  `NumericalAnalysis.not_exists_real_cfe_eq_expTaylorPolynomial`,
  `NumericalAnalysis.cfeStabilityPoly_rk2_witness`,
  `NumericalAnalysis.exists_cfeStabilityPoly_eq_expTaylorPolynomial`.
-/

public section

namespace Dahlquist

/-! ### Polynomial Stability Regions and Conjugation Symmetry -/

/-- Region of absolute stability `{z : ℂ | ‖P.eval z‖ ≤ 1}` of a complex stability polynomial
`P : Polynomial ℂ`. -/
@[expose] noncomputable def polyStabilityRegion (P : Polynomial ℂ) : Set ℂ :=
  stabilityRegion P.eval

lemma polyStabilityRegion_def (P : Polynomial ℂ) :
    polyStabilityRegion P = stabilityRegion P.eval := rfl

@[simp, grind =] lemma mem_polyStabilityRegion {P : Polynomial ℂ} {z : ℂ} :
    z ∈ polyStabilityRegion P ↔ ‖P.eval z‖ ≤ 1 :=
  mem_stabilityRegion_iff

/-- If `z ∈ stabilityRegion Φ`, multiplying any complex state `y : ℂ` by `Φ z` does not increase
its norm. -/
theorem norm_apply_mul_le_of_mem_stabilityRegion {Φ : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ stabilityRegion Φ) (y : ℂ) : ‖Φ z * y‖ ≤ ‖y‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg y) (mem_stabilityRegion_iff.mp hz)

/-- If `lam * Δt ∈ stabilityRegion Φ`, one step `y ↦ Φ (lam * Δt) * y` on the scalar Dahlquist
test problem is norm-nonexpansive for every `y : ℂ`. -/
theorem norm_mul_le_of_mem_stabilityRegion {Φ : ℂ → ℂ} {lam : ℂ} {Δt : ℝ}
    (hz : lam * Δt ∈ stabilityRegion Φ) (y : ℂ) : ‖Φ (lam * Δt) * y‖ ≤ ‖y‖ :=
  norm_apply_mul_le_of_mem_stabilityRegion hz y

/-- For any nonzero state `y : ℂ`, one-step Dahlquist contractivity `‖Φ (lam * Δt) * y‖ ≤ ‖y‖`
holds if and only if `lam * Δt ∈ stabilityRegion Φ`. -/
theorem norm_mul_le_iff_mem_stabilityRegion {Φ : ℂ → ℂ} {lam : ℂ} {Δt : ℝ} {y : ℂ}
    (hy : y ≠ 0) : ‖Φ (lam * Δt) * y‖ ≤ ‖y‖ ↔ lam * Δt ∈ stabilityRegion Φ := by
  rw [norm_mul, mem_stabilityRegion_iff, mul_le_iff_le_one_left (norm_pos_iff.mpr hy)]

/-- If `z ∈ stabilityRegion Φ`, iterating `n` steps `y ↦ Φ z ^ n * y` remains norm-bounded by
`‖y‖` for every `n : ℕ`. -/
theorem norm_pow_mul_le_of_mem_stabilityRegion {Φ : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ stabilityRegion Φ) (y : ℂ) (n : ℕ) : ‖Φ z ^ n * y‖ ≤ ‖y‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg y)
    (pow_le_one₀ (norm_nonneg _) (mem_stabilityRegion_iff.mp hz))

/-- Any complex polynomial `P` whose coefficients are all purely real (`(P.coeff k).im = 0`)
commutes with complex conjugation (`P.eval (star z) = star (P.eval z)`). -/
theorem poly_eval_star_of_real_coeffs {P : Polynomial ℂ} (hreal : ∀ k : ℕ, (P.coeff k).im = 0)
    (z : ℂ) : P.eval (star z) = star (P.eval z) := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : star (P.coeff k) = P.coeff k := Complex.conj_eq_iff_im.mpr (hreal k)
  rw [star_mul, star_pow, hk, mul_comm]

/-- The region of absolute stability `polyStabilityRegion P` of any real-coefficient polynomial `P`
is symmetric about the real axis (`star z ∈ polyStabilityRegion P ↔ z ∈ polyStabilityRegion P`). -/
theorem polyStabilityRegion_conj_iff_of_real_coeffs {P : Polynomial ℂ}
    (hreal : ∀ k : ℕ, (P.coeff k).im = 0) (z : ℂ) :
    star z ∈ polyStabilityRegion P ↔ z ∈ polyStabilityRegion P := by
  rw [mem_polyStabilityRegion, mem_polyStabilityRegion, poly_eval_star_of_real_coeffs hreal,
    norm_star]

/-- The stability region of every truncated exponential Taylor polynomial `expTaylorPolynomial K`
is symmetric under complex conjugation. -/
theorem polyStabilityRegion_conj_iff_expTaylorPolynomial (K : ℕ) (z : ℂ) :
    star z ∈ polyStabilityRegion (expTaylorPolynomial K) ↔
      z ∈ polyStabilityRegion (expTaylorPolynomial K) := by
  refine polyStabilityRegion_conj_iff_of_real_coeffs (fun k ↦ ?_) z
  rw [coeff_expTaylorPolynomial]
  split_ifs <;> simp

end Dahlquist

namespace NumericalAnalysis

/-! ### Complex Forward Euler Sub-Stepping on Complex Modules -/

section ComplexModule
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- One complex Forward Euler step `y ↦ y + τ • F y` with complex increment `τ : ℂ`. -/
@[expose] def complexEulerStep (F : E → E) (τ : ℂ) (y : E) : E :=
  y + τ • F y

lemma complexEulerStep_def (F : E → E) (τ : ℂ) (y : E) :
    complexEulerStep F τ y = y + τ • F y := rfl

@[simp, grind =] lemma complexEulerStep_apply (F : E → E) (τ : ℂ) (y : E) :
    complexEulerStep F τ y = y + τ • F y := rfl

/-- At `τ = 0`, `complexEulerStep` is the identity on `E`. -/
@[grind =] lemma complexEulerStep_zero (F : E → E) (y : E) :
    complexEulerStep F 0 y = y := by
  simp

/-- Multi-substep complex Forward Euler rollout with complex increments `w i * (Δt : ℂ)`. -/
@[expose] def complexEulerRollout {m : ℕ} (F : E → E) (w : Fin m → ℂ) (Δt : ℝ) (y₀ : E) : E :=
  Fin.foldl m (fun y i ↦ complexEulerStep F (w i * (Δt : ℂ)) y) y₀

lemma complexEulerRollout_def {m : ℕ} (F : E → E) (w : Fin m → ℂ) (Δt : ℝ) (y₀ : E) :
    complexEulerRollout F w Δt y₀ =
      Fin.foldl m (fun y i ↦ complexEulerStep F (w i * (Δt : ℂ)) y) y₀ := rfl

/-- Base case `m = 0` of `complexEulerRollout`. -/
@[simp, grind =] lemma complexEulerRollout_zero (F : E → E) (w : Fin 0 → ℂ) (Δt : ℝ) (y₀ : E) :
    complexEulerRollout F w Δt y₀ = y₀ := rfl

/-- Unfolding the last substep of an `(m + 1)`-stage `complexEulerRollout`. -/
theorem complexEulerRollout_succ_last {m : ℕ} (F : E → E) (w : Fin (m + 1) → ℂ) (Δt : ℝ)
    (y₀ : E) :
    complexEulerRollout F w Δt y₀ =
      complexEulerStep F (w (Fin.last m) * (Δt : ℂ))
        (complexEulerRollout F (w ∘ Fin.castSucc) Δt y₀) := by
  rw [complexEulerRollout_def, Fin.foldl_succ_last]; rfl

/-- Appending a substep weight `α` via `Fin.snoc` applies one outer `complexEulerStep`. -/
@[simp, grind =] lemma complexEulerRollout_snoc {m : ℕ} (F : E → E) (w : Fin m → ℂ) (α : ℂ)
    (Δt : ℝ) (y₀ : E) :
    complexEulerRollout F (Fin.snoc w α) Δt y₀ =
      complexEulerStep F (α * (Δt : ℂ)) (complexEulerRollout F w Δt y₀) := by
  rw [complexEulerRollout_succ_last, Fin.snoc_last]
  have hinit : Fin.snoc w α ∘ Fin.castSucc = w := by ext i; simp
  rw [hinit]

/-- At zero macro time step `Δt = 0`, `complexEulerRollout` leaves `y₀` fixed. -/
@[simp, grind =] theorem complexEulerRollout_zero_step {m : ℕ} (F : E → E) (w : Fin m → ℂ)
    (y₀ : E) : complexEulerRollout F w 0 y₀ = y₀ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [complexEulerRollout_succ_last, ih]; simp

/-- Explicit formula for a 1-substep `complexEulerRollout`. -/
theorem complexEulerRollout_fin_one (F : E → E) (w : Fin 1 → ℂ) (Δt : ℝ) (y₀ : E) :
    complexEulerRollout F w Δt y₀ = complexEulerStep F (w 0 * (Δt : ℂ)) y₀ := by
  rw [complexEulerRollout_succ_last, complexEulerRollout_zero]; rfl

/-- Explicit formula for a 2-substep `complexEulerRollout`. -/
theorem complexEulerRollout_fin_two (F : E → E) (w : Fin 2 → ℂ) (Δt : ℝ) (y₀ : E) :
    complexEulerRollout F w Δt y₀ =
      complexEulerStep F (w 1 * (Δt : ℂ)) (complexEulerStep F (w 0 * (Δt : ℂ)) y₀) := by
  rw [complexEulerRollout_succ_last, complexEulerRollout_fin_one]; rfl

/-- Explicit formula for a 3-substep `complexEulerRollout`. -/
theorem complexEulerRollout_fin_three (F : E → E) (w : Fin 3 → ℂ) (Δt : ℝ) (y₀ : E) :
    complexEulerRollout F w Δt y₀ =
      complexEulerStep F (w 2 * (Δt : ℂ))
        (complexEulerStep F (w 1 * (Δt : ℂ)) (complexEulerStep F (w 0 * (Δt : ℂ)) y₀)) := by
  rw [complexEulerRollout_succ_last, complexEulerRollout_fin_two]; rfl

end ComplexModule

/-! ### Stability Polynomials of Complex Forward Euler Sub-Stepping -/

/-- Stability polynomial `∏ i : Fin m, (1 + w_i z)` of an `m`-substep complex Forward Euler
integrator. -/
@[expose] noncomputable def cfeStabilityPoly {m : ℕ} (w : Fin m → ℂ) : Polynomial ℂ :=
  ∏ i : Fin m, (1 + Polynomial.C (w i) * Polynomial.X)

lemma cfeStabilityPoly_def {m : ℕ} (w : Fin m → ℂ) :
    cfeStabilityPoly w = ∏ i : Fin m, (1 + Polynomial.C (w i) * Polynomial.X) := rfl

@[simp, grind =] lemma eval_cfeStabilityPoly {m : ℕ} (w : Fin m → ℂ) (z : ℂ) :
    (cfeStabilityPoly w).eval z = ∏ i : Fin m, (1 + w i * z) := by
  simp [cfeStabilityPoly_def, Polynomial.eval_prod]

/-- For `m = 0`, `cfeStabilityPoly w = 1`. -/
@[simp, grind =] lemma cfeStabilityPoly_zero (w : Fin 0 → ℂ) : cfeStabilityPoly w = 1 := by
  simp [cfeStabilityPoly_def]

/-- Peeling the last linear factor off `cfeStabilityPoly w` for `w : Fin (m + 1) → ℂ`. -/
lemma cfeStabilityPoly_succ_last {m : ℕ} (w : Fin (m + 1) → ℂ) :
    cfeStabilityPoly w =
      cfeStabilityPoly (w ∘ Fin.castSucc) *
        (1 + Polynomial.C (w (Fin.last m)) * Polynomial.X) := by
  rw [cfeStabilityPoly_def, Fin.prod_univ_castSucc]; rfl

/-- Appending `α` via `Fin.snoc` multiplies `cfeStabilityPoly w` by `1 + α X`. -/
@[simp, grind =] lemma cfeStabilityPoly_snoc {m : ℕ} (w : Fin m → ℂ) (α : ℂ) :
    cfeStabilityPoly (Fin.snoc w α) =
      cfeStabilityPoly w * (1 + Polynomial.C α * Polynomial.X) := by
  rw [cfeStabilityPoly_succ_last, Fin.snoc_last]
  have hinit : Fin.snoc w α ∘ Fin.castSucc = w := by ext i; simp
  rw [hinit]

/-- Normalization `(cfeStabilityPoly w).eval 0 = 1`. -/
lemma eval_cfeStabilityPoly_zero {m : ℕ} (w : Fin m → ℂ) :
    (cfeStabilityPoly w).eval 0 = 1 := by simp

/-- Constant coefficient `(cfeStabilityPoly w).coeff 0 = 1`. -/
@[simp, grind =] lemma coeff_cfeStabilityPoly_zero {m : ℕ} (w : Fin m → ℂ) :
    (cfeStabilityPoly w).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_cfeStabilityPoly_zero]

/-- Linear coefficient `(cfeStabilityPoly w).coeff 1 = ∑ i : Fin m, w i` (first-order consistency
requires the complex time weights to sum to `1`). -/
@[simp, grind =] lemma coeff_cfeStabilityPoly_one {m : ℕ} (w : Fin m → ℂ) :
    (cfeStabilityPoly w).coeff 1 = ∑ i : Fin m, w i := by
  induction m with
  | zero => simp [Polynomial.coeff_one]
  | succ m ih =>
    rw [cfeStabilityPoly_succ_last, Fin.sum_univ_castSucc, ← ih]
    have hmul : cfeStabilityPoly (w ∘ Fin.castSucc) *
          (1 + Polynomial.C (w (Fin.last m)) * Polynomial.X) =
        cfeStabilityPoly (w ∘ Fin.castSucc) +
          Polynomial.C (w (Fin.last m)) *
            (cfeStabilityPoly (w ∘ Fin.castSucc) * Polynomial.X) := by ring
    rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
      coeff_cfeStabilityPoly_zero, mul_one]; rfl

/-- Newton identity linking the quadratic coefficient of `cfeStabilityPoly w` to the sum and sum of
squares of the weights: `2 * (cfeStabilityPoly w).coeff 2 + ∑ i, w i ^ 2 = (∑ i, w i) ^ 2`. -/
theorem two_mul_coeff_cfeStabilityPoly_two_add_sum_sq {m : ℕ} (w : Fin m → ℂ) :
    2 * (cfeStabilityPoly w).coeff 2 + ∑ i : Fin m, w i ^ 2 = (∑ i : Fin m, w i) ^ 2 := by
  induction m with
  | zero => simp [Polynomial.coeff_one]
  | succ m ih =>
    have hprev := ih (w ∘ Fin.castSucc)
    have hc2 : (cfeStabilityPoly w).coeff 2 =
        (cfeStabilityPoly (w ∘ Fin.castSucc)).coeff 2 +
          w (Fin.last m) * ∑ i : Fin m, w (Fin.castSucc i) := by
      rw [cfeStabilityPoly_succ_last]
      have hmul : cfeStabilityPoly (w ∘ Fin.castSucc) *
            (1 + Polynomial.C (w (Fin.last m)) * Polynomial.X) =
          cfeStabilityPoly (w ∘ Fin.castSucc) +
            Polynomial.C (w (Fin.last m)) *
              (cfeStabilityPoly (w ∘ Fin.castSucc) * Polynomial.X) := by ring
      rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
        coeff_cfeStabilityPoly_one]
      rfl
    rw [hc2, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    dsimp only [Function.comp_apply] at hprev ⊢
    linear_combination hprev

/-- The degree of `cfeStabilityPoly w` for `w : Fin m → ℂ` is at most `m`. -/
theorem natDegree_cfeStabilityPoly_le {m : ℕ} (w : Fin m → ℂ) :
    (cfeStabilityPoly w).natDegree ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [cfeStabilityPoly_succ_last]
    have hlin : (1 + Polynomial.C (w (Fin.last m)) * Polynomial.X).natDegree ≤ 1 := by
      compute_degree!
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (ih _) hlin)

/-- For `m = 1`, `cfeStabilityPoly w` unfolds to `1 + w 0 * X`. -/
theorem cfeStabilityPoly_fin_one (w : Fin 1 → ℂ) :
    cfeStabilityPoly w = 1 + Polynomial.C (w 0) * Polynomial.X := by
  rw [cfeStabilityPoly_def, Fin.prod_univ_one]

/-- For `m = 2`, `cfeStabilityPoly w` unfolds to `(1 + w 0 * X) * (1 + w 1 * X)`. -/
theorem cfeStabilityPoly_fin_two (w : Fin 2 → ℂ) :
    cfeStabilityPoly w =
      (1 + Polynomial.C (w 0) * Polynomial.X) * (1 + Polynomial.C (w 1) * Polynomial.X) := by
  rw [cfeStabilityPoly_def, Fin.prod_univ_two]

/-- For `m = 3`, `cfeStabilityPoly w` unfolds to `(1 + w 0 * X) * (1 + w 1 * X) * (1 + w 2 * X)`. -/
theorem cfeStabilityPoly_fin_three (w : Fin 3 → ℂ) :
    cfeStabilityPoly w =
      (1 + Polynomial.C (w 0) * Polynomial.X) * (1 + Polynomial.C (w 1) * Polynomial.X) *
        (1 + Polynomial.C (w 2) * Polynomial.X) := by
  rw [cfeStabilityPoly_def, Fin.prod_univ_three]

/-! ### Linear-ODE Equivalence and Scalar Dahlquist Formula -/

/-- On any complex module `E` and linear operator `A : E →ₗ[ℂ] E`, `complexEulerRollout` with
weight vector `w : Fin m → ℂ` and step size `Δt : ℝ` acts as operator polynomial evaluation
`Polynomial.aeval ((Δt : ℂ) • A) (cfeStabilityPoly w)`. -/
theorem complexEulerRollout_linear_eq_aeval {E : Type*} [AddCommGroup E] [Module ℂ E] {m : ℕ}
    (A : E →ₗ[ℂ] E) (w : Fin m → ℂ) (Δt : ℝ) (y₀ : E) :
    complexEulerRollout (fun y ↦ A y) w Δt y₀ =
      (Polynomial.aeval ((Δt : ℂ) • A) (cfeStabilityPoly w)) y₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [complexEulerRollout_succ_last, cfeStabilityPoly_succ_last,
      mul_comm (cfeStabilityPoly _), map_mul, mul_apply_eq_comp, ← ih]
    set u := complexEulerRollout (fun y ↦ A y) (w ∘ Fin.castSucc) Δt y₀
    rw [← Polynomial.smul_eq_C_mul]
    simp only [complexEulerStep_apply, map_add, map_one, map_smul, Polynomial.aeval_X,
      LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply, smul_smul]

/-- Scalar Dahlquist rollout formula: `m` complex Forward Euler substeps on `y' = lam * y`
multiply the state by `(cfeStabilityPoly w).eval (lam * Δt)`. -/
theorem complexEulerRollout_dahlquist {m : ℕ} (lam : ℂ) (w : Fin m → ℂ) (Δt : ℝ) (y₀ : ℂ) :
    complexEulerRollout (fun y : ℂ ↦ lam * y) w Δt y₀ =
      (cfeStabilityPoly w).eval (lam * Δt) * y₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [complexEulerRollout_succ_last, ih, cfeStabilityPoly_succ_last, Polynomial.eval_mul]
    simp only [complexEulerStep_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring

/-! ### Universal Complex Realization and Purely Real Second-Order Obstruction -/

/-- **Universal Complex Realization of Stability Polynomials**: every complex polynomial
`P : Polynomial ℂ` satisfying `P.eval 0 = 1` and `P.natDegree ≤ m` is realized as
`cfeStabilityPoly w` for some complex substep weight vector `w : Fin m → ℂ`. -/
theorem exists_cfeStabilityPoly_eq {m : ℕ} {P : Polynomial ℂ} (h0 : P.eval 0 = 1)
    (hdeg : P.natDegree ≤ m) :
    ∃ w : Fin m → ℂ, cfeStabilityPoly w = P := by
  induction m generalizing P with
  | zero =>
    have hP : P = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg),
        Polynomial.coeff_zero_eq_eval_zero, h0, map_one]
    exact ⟨Fin.elim0, by simp [hP]⟩
  | succ m ih =>
    by_cases hle : P.natDegree ≤ m
    · obtain ⟨w', hw'⟩ := ih h0 hle
      exact ⟨Fin.snoc w' 0, by simp [hw']⟩
    · have hpos : 0 < P.natDegree := by omega
      have hdeg_ne : P.degree ≠ 0 := (Polynomial.natDegree_pos_iff_degree_pos.mp hpos).ne'
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg_ne
      have hr0 : r ≠ 0 := fun h ↦ by
        rw [h, Polynomial.IsRoot.def, h0] at hr
        exact one_ne_zero hr
      obtain ⟨Q₀, hQ₀⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      let α : ℂ := -r⁻¹
      have hα0 : α ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hr0)
      let Q : Polynomial ℂ := Polynomial.C (-r) * Q₀
      have hfac : Q * (1 + Polynomial.C α * Polynomial.X) = P := by
        have hlin : 1 + Polynomial.C α * Polynomial.X =
            Polynomial.C α * (Polynomial.X - Polynomial.C r) := by
          dsimp only [α]
          rw [mul_sub, ← Polynomial.C_mul, neg_mul, inv_mul_cancel₀ hr0]
          simp [sub_neg_eq_add, add_comm]
        rw [hlin]
        calc
          Polynomial.C (-r) * Q₀ * (Polynomial.C α * (Polynomial.X - Polynomial.C r))
              = (Polynomial.C (-r) * Polynomial.C α) *
                  ((Polynomial.X - Polynomial.C r) * Q₀) := by ring
          _ = Polynomial.C ((-r) * α) * ((Polynomial.X - Polynomial.C r) * Q₀) := by
                rw [Polynomial.C_mul]
          _ = P := by
            have hmul1 : (-r) * α = 1 := by dsimp only [α]; field_simp
            rw [hmul1, map_one, one_mul, ← hQ₀]
      have hQ_eval0 : Q.eval 0 = 1 := by
        have hp0 := congrArg (Polynomial.eval 0) hfac
        simpa [h0] using hp0
      have hQ_ne : Q ≠ 0 := fun hQ0 ↦ by
        rw [hQ0, Polynomial.eval_zero] at hQ_eval0
        exact zero_ne_one hQ_eval0
      have hlin_deg : (1 + Polynomial.C α * Polynomial.X).natDegree = 1 := by compute_degree!
      have hlin_ne : 1 + Polynomial.C α * Polynomial.X ≠ 0 := fun h0_lin ↦ by
        rw [h0_lin, Polynomial.natDegree_zero] at hlin_deg
        exact zero_ne_one hlin_deg
      have hQ_deg : Q.natDegree ≤ m := by
        have hmul_deg := Polynomial.natDegree_mul hQ_ne hlin_ne
        rw [hfac, hlin_deg] at hmul_deg
        omega
      obtain ⟨w', hw'⟩ := ih hQ_eval0 hQ_deg
      exact ⟨Fin.snoc w' α, by rw [cfeStabilityPoly_snoc, hw', hfac]⟩

/-- **Real-Weight Obstruction for Second-Order Accuracy**: for every `m : ℕ`, no purely real
weight vector `r : Fin m → ℝ` can produce a stability polynomial `cfeStabilityPoly (r ·)` with
second-order Taylor coefficients `coeff 1 = 1` and `coeff 2 = 1 / 2`. -/
theorem not_exists_real_cfe_second_order {m : ℕ} {P : Polynomial ℂ} (h1 : P.coeff 1 = 1)
    (h2 : P.coeff 2 = 1 / 2) :
    ¬ ∃ r : Fin m → ℝ, cfeStabilityPoly (fun i ↦ (r i : ℂ)) = P := by
  rintro ⟨r, hP⟩
  have hsum1 : ∑ i : Fin m, r i = 1 := by
    have h1c : ((∑ i : Fin m, r i : ℝ) : ℂ) = 1 := by
      simpa [hP, h1] using (coeff_cfeStabilityPoly_one (fun i ↦ (r i : ℂ))).symm
    exact Complex.ofReal_injective h1c
  have hc2 : (cfeStabilityPoly (fun i ↦ (r i : ℂ))).coeff 2 = 1 / 2 := by
    rw [hP, h2]
  have hnewton := two_mul_coeff_cfeStabilityPoly_two_add_sum_sq (fun i ↦ (r i : ℂ))
  rw [hc2] at hnewton
  have hcast : ((1 + ∑ i : Fin m, r i ^ 2 : ℝ) : ℂ) = (((∑ i : Fin m, r i) ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination hnewton
  have hreal : 1 + ∑ i : Fin m, r i ^ 2 = (∑ i : Fin m, r i) ^ 2 :=
    Complex.ofReal_injective hcast
  rw [hsum1, one_pow] at hreal
  have hsum_sq : ∑ i : Fin m, r i ^ 2 = 0 := by linarith
  have hzero : ∀ i ∈ Finset.univ, r i ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (r i)).mp hsum_sq
  have hr0 : ∀ i : Fin m, r i = 0 := fun i ↦
    sq_eq_zero_iff.mp (hzero i (Finset.mem_univ i))
  have hsum0 : ∑ i : Fin m, r i = 0 := Finset.sum_eq_zero fun i _ ↦ hr0 i
  linarith

/-- No purely real weight vector `r : Fin m → ℝ` can realize the truncated exponential Taylor
polynomial `Dahlquist.expTaylorPolynomial K` for any order `K ≥ 2`. -/
theorem not_exists_real_cfe_eq_expTaylorPolynomial {m K : ℕ} (hK : 2 ≤ K) :
    ¬ ∃ r : Fin m → ℝ,
      cfeStabilityPoly (fun i ↦ (r i : ℂ)) = Dahlquist.expTaylorPolynomial K := by
  refine not_exists_real_cfe_second_order ?_ ?_
  · rw [Dahlquist.coeff_expTaylorPolynomial, ite_eq_left (by omega)]
    norm_num
  · rw [Dahlquist.coeff_expTaylorPolynomial, ite_eq_left hK]
    norm_num [Nat.factorial]

/-- Explicit conjugate-pair witness realizing the second-order exponential Taylor polynomial
`Dahlquist.expTaylorPolynomial 2` with `2` complex Forward Euler substeps. -/
theorem cfeStabilityPoly_rk2_witness :
    cfeStabilityPoly ![(1 + Complex.I) / 2, (1 - Complex.I) / 2] =
      Dahlquist.expTaylorPolynomial 2 := by
  have hexp : cfeStabilityPoly ![(1 + Complex.I) / 2, (1 - Complex.I) / 2] =
      1 + Polynomial.X + Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ 2 := by
    rw [cfeStabilityPoly_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hprod : ((1 + Complex.I) / 2) * ((1 - Complex.I) / 2) = (1 / 2 : ℂ) := by
      linear_combination -(1 / 4 : ℂ) * Complex.I_sq
    calc
      (1 + Polynomial.C ((1 + Complex.I) / 2) * Polynomial.X) *
          (1 + Polynomial.C ((1 - Complex.I) / 2) * Polynomial.X)
          = 1 + Polynomial.C ((1 + Complex.I) / 2 + (1 - Complex.I) / 2) * Polynomial.X +
              Polynomial.C (((1 + Complex.I) / 2) * ((1 - Complex.I) / 2)) *
                Polynomial.X ^ 2 := by
            simp only [map_add, map_mul]; ring
      _ = 1 + Polynomial.X + Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ 2 := by
            rw [hprod]
            have hsum : (1 + Complex.I) / 2 + (1 - Complex.I) / 2 = (1 : ℂ) := by ring
            rw [hsum, map_one, one_mul]
  rw [hexp]
  ext n
  have hdegL : (1 + Polynomial.X + Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ 2).natDegree ≤ 2 := by
    compute_degree!
  have hdegR : (Dahlquist.expTaylorPolynomial 2).natDegree ≤ 2 := by
    rw [Dahlquist.natDegree_expTaylorPolynomial]
  by_cases hn : n ≤ 2
  · rw [Dahlquist.coeff_expTaylorPolynomial, ite_eq_left hn]
    interval_cases n <;> simp [Polynomial.coeff_one, Polynomial.coeff_X, Nat.factorial]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegL (not_le.mp hn)),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegR (not_le.mp hn))]

/-- Every truncated exponential Taylor polynomial `Dahlquist.expTaylorPolynomial K` of order
`K ≤ m` is realized by an `m`-substep complex Forward Euler weight vector `w : Fin m → ℂ`. -/
theorem exists_cfeStabilityPoly_eq_expTaylorPolynomial {m K : ℕ} (hKm : K ≤ m) :
    ∃ w : Fin m → ℂ, cfeStabilityPoly w = Dahlquist.expTaylorPolynomial K := by
  refine exists_cfeStabilityPoly_eq ?_ ?_
  · rw [← Polynomial.coeff_zero_eq_eval_zero, Dahlquist.coeff_expTaylorPolynomial,
      ite_eq_left (Nat.zero_le K)]
    norm_num
  · rw [Dahlquist.natDegree_expTaylorPolynomial]; exact hKm

end NumericalAnalysis
