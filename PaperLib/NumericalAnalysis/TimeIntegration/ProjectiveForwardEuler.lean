module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta.DahlquistStability

import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Projective Forward Euler and Variable-Step Projective Integration

Projective Forward Euler (`PFE`) inner-stage sequences, slope-extrapolation and
divided-difference step operators, the `(K + 1)`-stage explicit Runge–Kutta Butcher tableau
`pfeTableau`, closed-form linear stability polynomials `pfeStabilityPoly`, and variable-step
projective integration (`piInnerPoly`, `piStabilityPoly`, `variableFESteps`) acting on linear
differential equations over complex modules (Gear–Kevrekidis 2003, Lafitte–Melis–Samaey 2016).

All results are proved under standard Lean axioms.

## Main declarations

- **Projective Forward Euler stages and step operators (`NumericalAnalysis`)**:
  `NumericalAnalysis.pfeInnerStage`, `NumericalAnalysis.pfeInnerStage_zero`,
  `NumericalAnalysis.pfeInnerStage_succ`, `NumericalAnalysis.pfeInnerStage_eq_iterate`,
  `NumericalAnalysis.pfeInnerStage_zero_step`, `NumericalAnalysis.pfeInnerStage_eq_add_sum`,
  `NumericalAnalysis.pfeStep`, `NumericalAnalysis.pfeStep_def`,
  `NumericalAnalysis.pfeStep_apply`, `NumericalAnalysis.pfeStep_eq_succ_extrapolation`,
  `NumericalAnalysis.pfeStep_one_eq_two_step_fe`, `NumericalAnalysis.pfeDivDiffStep`,
  `NumericalAnalysis.pfeDivDiffStep_def`, `NumericalAnalysis.pfeDivDiffStep_apply`,
  `NumericalAnalysis.pfeDivDiffStep_eq_pfeStep`,
  `NumericalAnalysis.pfeDivDiffStep_one_eq_two_step_fe`.
- **Variable-step Projective Integration and linear stability polynomials (`NumericalAnalysis`)**:
  `NumericalAnalysis.pfeStabilityPoly`, `NumericalAnalysis.pfeStabilityPoly_def`,
  `NumericalAnalysis.pfeStabilityPoly_eval`, `NumericalAnalysis.piInnerPoly`,
  `NumericalAnalysis.piInnerPoly_def`, `NumericalAnalysis.piInnerPoly_eval`,
  `NumericalAnalysis.piInnerPoly_eval_eq_zero_iff`, `NumericalAnalysis.piStabilityPoly`,
  `NumericalAnalysis.piStabilityPoly_def`, `NumericalAnalysis.piStabilityPoly_eval`,
  `NumericalAnalysis.piStabilityPoly_const_eq_pfeStabilityPoly`,
  `NumericalAnalysis.variableFESteps`, `NumericalAnalysis.variableFESteps_zero`,
  `NumericalAnalysis.variableFESteps_succ`,
  `NumericalAnalysis.variableFESteps_const_eq_pfeInnerStage`,
  `NumericalAnalysis.variableFESteps_linear_eq_aeval_piInnerPoly`,
  `NumericalAnalysis.aeval_piStabilityPoly_apply`, `NumericalAnalysis.pfeStep_linear_eq_aeval`.
- **Runge–Kutta Butcher tableau realization (`ButcherTableau`)**:
  `ButcherTableau.pfeTableau`, `ButcherTableau.pfeTableau_def`,
  `ButcherTableau.pfeTableau_matrix_apply`, `ButcherTableau.pfeTableau_weights_apply`,
  `ButcherTableau.pfeTableau_nodes_apply`, `ButcherTableau.pfeTableau_zero`,
  `ButcherTableau.pfeTableau_isExplicit`, `ButcherTableau.pfeTableau_isNodeConsistent`,
  `ButcherTableau.pfeTableau_isOrderOne`,
  `ButcherTableau.pfeTableau_explicitStages_eq_pfeInnerStage`,
  `ButcherTableau.pfeTableau_explicitStep_eq_pfeStep`,
  `ButcherTableau.pfeTableau_explicitStep_div_eq_pfeDivDiffStep`,
  `ButcherTableau.det_pfeTableau_stabilityPencil`,
  `ButcherTableau.pfeTableau_stabilityFunction_eq`,
  `ButcherTableau.pfeTableau_explicitStabilityPoly_eq`.
-/

public section

open scoped Matrix Polynomial

namespace NumericalAnalysis

/-! ### Projective Forward Euler Inner Stages and Step Operators -/

section PFEAlgebraic

variable {𝕜 E : Type*} [CommRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Inner Forward Euler stage sequence `y^{n,0} = y₀`, `y^{n,k+1} = y^{n,k} + δt • f(y^{n,k})` of
the Projective Forward Euler method over a module `E` with scalar ring `𝕜`. -/
@[expose] def pfeInnerStage (f : E → E) (δt : 𝕜) (y₀ : E) : ℕ → E
  | 0 => y₀
  | k + 1 => pfeInnerStage f δt y₀ k + δt • f (pfeInnerStage f δt y₀ k)

@[simp, grind =] lemma pfeInnerStage_zero (f : E → E) (δt : 𝕜) (y₀ : E) :
    pfeInnerStage f δt y₀ 0 = y₀ := rfl

@[simp, grind =] lemma pfeInnerStage_succ (f : E → E) (δt : 𝕜) (y₀ : E) (k : ℕ) :
    pfeInnerStage f δt y₀ (k + 1) =
      pfeInnerStage f δt y₀ k + δt • f (pfeInnerStage f δt y₀ k) := rfl

/-- Stage `k` of `pfeInnerStage` equals the `k`-fold iterate of `y ↦ y + δt • f y`. -/
theorem pfeInnerStage_eq_iterate (f : E → E) (δt : 𝕜) (y₀ : E) (k : ℕ) :
    pfeInnerStage f δt y₀ k = (fun y ↦ y + δt • f y)^[k] y₀ := by
  induction k with
  | zero => rfl
  | succ m ih => rw [pfeInnerStage_succ, Function.iterate_succ_apply', ih]

@[simp, grind =] lemma pfeInnerStage_zero_step (f : E → E) (y₀ : E) (k : ℕ) :
    pfeInnerStage f (0 : 𝕜) y₀ k = y₀ := by
  induction k with
  | zero => rfl
  | succ m ih => simp [ih]

/-- Telescoping sum representation `y^{n,m} = y₀ + ∑_{k < m} δt • f(y^{n,k})` of `pfeInnerStage`.
-/
theorem pfeInnerStage_eq_add_sum (f : E → E) (δt : 𝕜) (y₀ : E) (m : ℕ) :
    pfeInnerStage f δt y₀ m =
      y₀ + ∑ k ∈ Finset.range m, δt • f (pfeInnerStage f δt y₀ k) := by
  induction m with
  | zero => simp
  | succ k ih => rw [pfeInnerStage_succ, Finset.sum_range_succ, ← add_assoc, ← ih]

/-- Slope-extrapolation form `y^{n,K} + (Δt - K * δt) • f(y^{n,K})` of the Projective Forward
Euler step, defined totally over any commutative scalar ring `𝕜`. -/
@[expose] def pfeStep (K : ℕ) (f : E → E) (δt Δt : 𝕜) (y₀ : E) : E :=
  pfeInnerStage f δt y₀ K + (Δt - (K : 𝕜) * δt) • f (pfeInnerStage f δt y₀ K)

lemma pfeStep_def (K : ℕ) (f : E → E) (δt Δt : 𝕜) :
    pfeStep K f δt Δt = fun y₀ ↦
      pfeInnerStage f δt y₀ K + (Δt - (K : 𝕜) * δt) • f (pfeInnerStage f δt y₀ K) := rfl

@[simp, grind =] lemma pfeStep_apply (K : ℕ) (f : E → E) (δt Δt : 𝕜) (y₀ : E) :
    pfeStep K f δt Δt y₀ =
      pfeInnerStage f δt y₀ K + (Δt - (K : 𝕜) * δt) • f (pfeInnerStage f δt y₀ K) := rfl

/-- Unconditional algebraic identity rewriting `pfeStep` as extrapolation from stage `K + 1` over
the remaining step `Δt - (K + 1) * δt`. -/
theorem pfeStep_eq_succ_extrapolation (K : ℕ) (f : E → E) (δt Δt : 𝕜) (y₀ : E) :
    pfeStep K f δt Δt y₀ =
      pfeInnerStage f δt y₀ (K + 1) +
        (Δt - (K + 1 : 𝕜) * δt) • f (pfeInnerStage f δt y₀ K) := by
  rw [pfeStep_apply, pfeInnerStage_succ]; module

/-- For `K = 1`, `pfeStep` simplifies to two sequential Forward Euler steps of sizes `δt` and
`Δt - δt`. -/
theorem pfeStep_one_eq_two_step_fe (f : E → E) (δt Δt : 𝕜) (y : E) :
    pfeStep 1 f δt Δt y = (let y₁ := y + δt • f y; y₁ + (Δt - δt) • f y₁) := by
  simp [pfeStep_apply]

end PFEAlgebraic

section PFEDivDiff

variable {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Divided-difference extrapolation form
`y^{n,K+1} + (Δt - (K + 1) * δt) • (δt⁻¹ • (y^{n,K+1} - y^{n,K}))` of Projective Forward Euler
over a scalar field `𝕜`. -/
@[expose] def pfeDivDiffStep (K : ℕ) (f : E → E) (δt Δt : 𝕜) (y₀ : E) : E :=
  pfeInnerStage f δt y₀ (K + 1) +
    (Δt - (K + 1 : 𝕜) * δt) • (δt⁻¹ • (pfeInnerStage f δt y₀ (K + 1) - pfeInnerStage f δt y₀ K))

lemma pfeDivDiffStep_def (K : ℕ) (f : E → E) (δt Δt : 𝕜) :
    pfeDivDiffStep K f δt Δt = fun y₀ ↦ pfeInnerStage f δt y₀ (K + 1) +
      (Δt - (K + 1 : 𝕜) * δt) • (δt⁻¹ • (pfeInnerStage f δt y₀ (K + 1) -
        pfeInnerStage f δt y₀ K)) :=
  rfl

@[simp, grind =] lemma pfeDivDiffStep_apply (K : ℕ) (f : E → E) (δt Δt : 𝕜) (y₀ : E) :
    pfeDivDiffStep K f δt Δt y₀ = pfeInnerStage f δt y₀ (K + 1) +
      (Δt - (K + 1 : 𝕜) * δt) • (δt⁻¹ • (pfeInnerStage f δt y₀ (K + 1) -
        pfeInnerStage f δt y₀ K)) :=
  rfl

/-- Whenever `δt ≠ 0`, the divided-difference Projective Forward Euler step `pfeDivDiffStep`
coincides with the slope-extrapolation step `pfeStep`. -/
theorem pfeDivDiffStep_eq_pfeStep (K : ℕ) (f : E → E) {δt : 𝕜} (hδt : δt ≠ 0) (Δt : 𝕜) (y₀ : E) :
    pfeDivDiffStep K f δt Δt y₀ = pfeStep K f δt Δt y₀ := by
  have hdiff : pfeInnerStage f δt y₀ (K + 1) - pfeInnerStage f δt y₀ K =
      δt • f (pfeInnerStage f δt y₀ K) := by rw [pfeInnerStage_succ, add_sub_cancel_left]
  rw [pfeDivDiffStep_apply, pfeStep_eq_succ_extrapolation, hdiff,
    smul_smul δt⁻¹ δt, inv_mul_cancel₀ hδt, one_smul]

/-- Equivalence of the divided-difference `K = 1` Projective Forward Euler update with two
sequential Forward Euler steps of sizes `δt` and `Δt - δt` whenever `δt ≠ 0`. -/
theorem pfeDivDiffStep_one_eq_two_step_fe (f : E → E) {δt : 𝕜} (hδt : δt ≠ 0) (Δt : 𝕜) (y : E) :
    pfeDivDiffStep 1 f δt Δt y = (let y₁ := y + δt • f y; y₁ + (Δt - δt) • f y₁) := by
  rw [pfeDivDiffStep_eq_pfeStep 1 f hδt Δt y, pfeStep_one_eq_two_step_fe]

end PFEDivDiff

/-! ### Stability Polynomials and Variable-Step Projective Integration -/

section VariableStepPI

/-- Stability polynomial `Φ(z) = (1 + Λ z)^K (1 + (1 - K Λ) z)` of Projective Forward Euler with
`K + 1` stages (`K` inner steps and one extrapolation step) and step ratio `Λ`. -/
@[expose] noncomputable def pfeStabilityPoly (K : ℕ) (Λ : ℂ) : Polynomial ℂ :=
  (1 + Polynomial.C Λ * Polynomial.X) ^ K * (1 + Polynomial.C (1 - (K : ℂ) * Λ) * Polynomial.X)

lemma pfeStabilityPoly_def (K : ℕ) (Λ : ℂ) :
    pfeStabilityPoly K Λ = (1 + Polynomial.C Λ * Polynomial.X) ^ K *
      (1 + Polynomial.C (1 - (K : ℂ) * Λ) * Polynomial.X) := rfl

@[simp, grind =] lemma pfeStabilityPoly_eval (K : ℕ) (Λ z : ℂ) :
    (pfeStabilityPoly K Λ).eval z = (1 + Λ * z) ^ K * (1 + (1 - (K : ℂ) * Λ) * z) := by
  simp [pfeStabilityPoly]

/-- Inner stability polynomial `Φ_inner(z) = ∏_n (1 + a_n z)` of `m` variable Forward Euler
inner steps with normalized step ratios `a_n = δt_n / Δt`. -/
@[expose] noncomputable def piInnerPoly {m : ℕ} (a : Fin m → ℂ) : Polynomial ℂ :=
  ∏ n : Fin m, (1 + Polynomial.C (a n) * Polynomial.X)

lemma piInnerPoly_def {m : ℕ} (a : Fin m → ℂ) :
    piInnerPoly a = ∏ n : Fin m, (1 + Polynomial.C (a n) * Polynomial.X) := rfl

@[simp, grind =] lemma piInnerPoly_eval {m : ℕ} (a : Fin m → ℂ) (z : ℂ) :
    (piInnerPoly a).eval z = ∏ n : Fin m, (1 + a n * z) := by
  simp [piInnerPoly, Polynomial.eval_prod]

/-- Root characterization of `piInnerPoly`: when `∀ n, a n ≠ 0`, the roots of `Φ_inner(z)` are
precisely `-1 / a_n`. -/
theorem piInnerPoly_eval_eq_zero_iff {m : ℕ} {a : Fin m → ℂ} (ha : ∀ n : Fin m, a n ≠ 0)
    (z : ℂ) :
    (piInnerPoly a).eval z = 0 ↔ ∃ n : Fin m, z = -(a n)⁻¹ := by
  rw [piInnerPoly_eval, Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨n, _, hn⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, Finset.mem_univ n, ?_⟩⟩
  · have hmul : a n * z = -1 := by linear_combination hn
    calc z = (a n)⁻¹ * (a n * z) := by rw [← mul_assoc, inv_mul_cancel₀ (ha n), one_mul]
      _ = -(a n)⁻¹ := by rw [hmul, mul_neg_one]
  · rw [hn, mul_neg, mul_inv_cancel₀ (ha n), add_neg_cancel]

/-- Concatenated Projective Integration stability polynomial
`Φ_PI(z) = Φ_inner(z) * P_outer(z)`. -/
@[expose] noncomputable def piStabilityPoly {m : ℕ} (a : Fin m → ℂ) (P_outer : Polynomial ℂ) :
    Polynomial ℂ :=
  piInnerPoly a * P_outer

lemma piStabilityPoly_def {m : ℕ} (a : Fin m → ℂ) (P_outer : Polynomial ℂ) :
    piStabilityPoly a P_outer = piInnerPoly a * P_outer := rfl

@[simp, grind =] lemma piStabilityPoly_eval {m : ℕ} (a : Fin m → ℂ) (P_outer : Polynomial ℂ)
    (z : ℂ) :
    (piStabilityPoly a P_outer).eval z = (piInnerPoly a).eval z * P_outer.eval z := by
  simp [piStabilityPoly]

/-- For constant inner step ratios `a_n = Λ` (`m = K`) and Forward Euler outer step
`1 + (1 - K Λ) X`, `piStabilityPoly` recovers `pfeStabilityPoly K Λ`. -/
theorem piStabilityPoly_const_eq_pfeStabilityPoly (K : ℕ) (Λ : ℂ) :
    piStabilityPoly (fun _ : Fin K ↦ Λ)
        (1 + Polynomial.C (1 - (K : ℂ) * Λ) * Polynomial.X) =
      pfeStabilityPoly K Λ := by
  simp [piStabilityPoly, piInnerPoly, pfeStabilityPoly]

/-- Rollout of `m` sequential Forward Euler inner steps with variable step increments
`δt : Fin m → 𝕜` over any module `E`. -/
@[expose] def variableFESteps {𝕜 E : Type*} [CommRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (f : E → E) : {m : ℕ} → (Fin m → 𝕜) → E → E
  | 0, _, y => y
  | m + 1, δt, y =>
    let y_prev := variableFESteps f (fun i : Fin m ↦ δt i.castSucc) y
    y_prev + δt (Fin.last m) • f y_prev

@[simp, grind =] lemma variableFESteps_zero {𝕜 E : Type*} [CommRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (f : E → E) (δt : Fin 0 → 𝕜) (y : E) :
    variableFESteps f δt y = y := rfl

@[simp, grind =] lemma variableFESteps_succ {𝕜 E : Type*} [CommRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (f : E → E) {m : ℕ} (δt : Fin (m + 1) → 𝕜) (y : E) :
    variableFESteps f δt y =
      let y_prev := variableFESteps f (fun i : Fin m ↦ δt i.castSucc) y
      y_prev + δt (Fin.last m) • f y_prev := rfl

/-- Constant-increment `variableFESteps` agrees with `pfeInnerStage`. -/
theorem variableFESteps_const_eq_pfeInnerStage {𝕜 E : Type*} [CommRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (f : E → E) (δt : 𝕜) (y₀ : E) (m : ℕ) :
    variableFESteps f (fun _ : Fin m ↦ δt) y₀ = pfeInnerStage f δt y₀ m := by
  induction m with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Linear operator action of `variableFESteps`: on `y' = A y` (`A : E →ₗ[ℂ] E`), `m` variable
Forward Euler steps with increments `a n * Δt` act as `(piInnerPoly a)(Δt • A)`. -/
theorem variableFESteps_linear_eq_aeval_piInnerPoly {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A : E →ₗ[ℂ] E) {m : ℕ} (a : Fin m → ℂ) (Δt : ℂ) (y₀ : E) :
    variableFESteps A (fun n ↦ a n * Δt) y₀ =
      (Polynomial.aeval (Δt • A) (piInnerPoly a)) y₀ := by
  induction m with
  | zero => simp [piInnerPoly]
  | succ k ih =>
    rw [variableFESteps_succ, ih]
    have hprod : piInnerPoly a =
        (1 + Polynomial.C (a (Fin.last k)) * Polynomial.X) *
          piInnerPoly (fun i : Fin k ↦ a i.castSucc) := by
      rw [piInnerPoly_def, Fin.prod_univ_castSucc, mul_comm, piInnerPoly_def]
    rw [hprod, map_mul, mul_apply_eq_comp, map_add, map_one, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X]
    simp [LinearMap.add_apply, smul_smul, mul_comm]

/-- Linear operator action of variable-step Projective Integration: `m` variable Forward Euler
inner steps with increments `a n * Δt` followed by the outer polynomial step `P_outer(Δt • A)`
apply `(piStabilityPoly a P_outer)(Δt • A)`. -/
theorem aeval_piStabilityPoly_apply {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A : E →ₗ[ℂ] E) {m : ℕ} (a : Fin m → ℂ) (P_outer : Polynomial ℂ) (Δt : ℂ) (y₀ : E) :
    (Polynomial.aeval (Δt • A) P_outer) (variableFESteps A (fun n ↦ a n * Δt) y₀) =
      (Polynomial.aeval (Δt • A) (piStabilityPoly a P_outer)) y₀ := by
  rw [variableFESteps_linear_eq_aeval_piInnerPoly, ← mul_apply_eq_comp, ← map_mul,
    mul_comm P_outer, ← piStabilityPoly_def]

/-- Linear operator action of `pfeStep`: on `y' = A y` (`A : E →ₗ[ℂ] E`) with `Δt ≠ 0`, one
Projective Forward Euler step applies `(pfeStabilityPoly K (δt / Δt))(Δt • A)`. -/
theorem pfeStep_linear_eq_aeval {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A : E →ₗ[ℂ] E) (K : ℕ) (δt : ℂ) {Δt : ℂ} (hΔt : Δt ≠ 0) (y₀ : E) :
    pfeStep K (fun y ↦ A y) δt Δt y₀ =
      (Polynomial.aeval (Δt • A) (pfeStabilityPoly K (δt / Δt))) y₀ := by
  let P_outer : Polynomial ℂ := 1 + Polynomial.C (1 - (K : ℂ) * (δt / Δt)) * Polynomial.X
  have hsteps : (fun _ : Fin K ↦ δt) = fun _ : Fin K ↦ (δt / Δt) * Δt :=
    funext fun _ ↦ (div_mul_cancel₀ δt hΔt).symm
  have hinner : pfeInnerStage (fun y ↦ A y) δt y₀ K =
      (Polynomial.aeval (Δt • A) (piInnerPoly (fun _ : Fin K ↦ δt / Δt))) y₀ := by
    rw [← variableFESteps_const_eq_pfeInnerStage, hsteps,
      variableFESteps_linear_eq_aeval_piInnerPoly]
  have houter (w : E) :
      w + (Δt - (K : ℂ) * δt) • A w = (Polynomial.aeval (Δt • A) P_outer) w := by
    have hcoeff : Δt - (K : ℂ) * δt = (1 - (K : ℂ) * (δt / Δt)) * Δt := by field_simp
    simpa [P_outer, piInnerPoly, hcoeff] using
      variableFESteps_linear_eq_aeval_piInnerPoly A (fun _ : Fin 1 ↦ 1 - (K : ℂ) * (δt / Δt)) Δt w
  rw [pfeStep_apply, houter, hinner, ← mul_apply_eq_comp, ← map_mul,
    mul_comm P_outer, ← piStabilityPoly_def, piStabilityPoly_const_eq_pfeStabilityPoly]

end VariableStepPI

end NumericalAnalysis

/-! ### Projective Forward Euler Butcher Tableau and Stability Function -/

namespace ButcherTableau

section PFETableau

private lemma sum_fin_ite_lt {M : Type*} [AddCommMonoid M] {s m : ℕ} (hm : m ≤ s) (g : ℕ → M) :
    (∑ j : Fin s, if j.1 < m then g j.1 else 0) = ∑ k ∈ Finset.range m, g k := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hn : n < s := Nat.lt_of_succ_le hm
    rw [Finset.sum_range_succ, ← ih (Nat.le_of_lt hn)]
    have hsplit : ∀ j : Fin s,
        (if j.1 < n + 1 then g j.1 else 0) =
          (if j.1 < n then g j.1 else 0) + if j = ⟨n, hn⟩ then g n else 0 := fun j ↦ by
      rcases lt_trichotomy j.1 n with hlt | heq | hgt
      · have hjne : j ≠ ⟨n, hn⟩ := fun h ↦ by subst h; exact lt_irrefl n hlt
        simp [hlt, Nat.lt_succ_of_lt hlt, hjne]
      · have hjeq : j = ⟨n, hn⟩ := Fin.ext heq; subst hjeq; simp
      · have hjne : j ≠ ⟨n, hn⟩ := fun h ↦ by subst h; exact lt_irrefl n hgt
        simp [Nat.not_lt.mpr hgt.le, Nat.not_lt.mpr (Nat.succ_le_of_lt hgt), hjne]
    simp_rw [hsplit]; rw [Finset.sum_add_distrib]; simp

private lemma one_add_pow_sub_mul_geom_sum (w : ℂ) (m : ℕ) :
    (1 + w) ^ m - w * (∑ k ∈ Finset.range m, (1 + w) ^ k) = 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    calc (1 + w) ^ (k + 1) - w * (∑ j ∈ Finset.range (k + 1), (1 + w) ^ j)
        = (1 + w) ^ k - w * (∑ j ∈ Finset.range k, (1 + w) ^ j) := by
          rw [Finset.sum_range_succ, pow_succ]; ring
      _ = 1 := ih

/-- The `(K + 1)`-stage explicit Runge–Kutta Butcher tableau representing Projective Forward Euler
with inner-to-outer step ratio `Λ = δt / Δt`. -/
@[expose] def pfeTableau (K : ℕ) (Λ : ℝ) : ButcherTableau (K + 1) where
  matrix := Matrix.of fun i j ↦ if j.1 < i.1 then Λ else 0
  weights := fun j ↦ if j.1 < K then Λ else 1 - (K : ℝ) * Λ
  nodes := fun i ↦ (i.1 : ℝ) * Λ

lemma pfeTableau_def (K : ℕ) (Λ : ℝ) :
    pfeTableau K Λ = ⟨Matrix.of fun i j ↦ if j.1 < i.1 then Λ else 0,
      fun j ↦ if j.1 < K then Λ else 1 - (K : ℝ) * Λ, fun i ↦ (i.1 : ℝ) * Λ⟩ := rfl

@[simp, grind =] lemma pfeTableau_matrix_apply (K : ℕ) (Λ : ℝ) (i j : Fin (K + 1)) :
    (pfeTableau K Λ).matrix i j = if j.1 < i.1 then Λ else 0 := rfl

@[simp, grind =] lemma pfeTableau_weights_apply (K : ℕ) (Λ : ℝ) (j : Fin (K + 1)) :
    (pfeTableau K Λ).weights j = if j.1 < K then Λ else 1 - (K : ℝ) * Λ := rfl

@[simp, grind =] lemma pfeTableau_nodes_apply (K : ℕ) (Λ : ℝ) (i : Fin (K + 1)) :
    (pfeTableau K Λ).nodes i = (i.1 : ℝ) * Λ := rfl

/-- At `K = 0`, `pfeTableau 0 Λ` reduces to the classical 1-stage `forwardEulerTableau`. -/
theorem pfeTableau_zero (Λ : ℝ) : pfeTableau 0 Λ = forwardEulerTableau := by
  refine ButcherTableau.ext ?_ ?_ ?_
  · ext i j; simp [Fin.eq_zero i, Fin.eq_zero j]
  · ext i; simp [Fin.eq_zero i]
  · ext i; simp [Fin.eq_zero i]

/-- The `(K + 1)`-stage Projective Forward Euler Butcher tableau is explicit. -/
theorem pfeTableau_isExplicit (K : ℕ) (Λ : ℝ) : (pfeTableau K Λ).IsExplicit := by
  rw [isExplicit_iff]
  intro i j hij; simp [Nat.not_lt.mpr (Fin.le_def.mp hij)]

/-- The `(K + 1)`-stage Projective Forward Euler Butcher tableau is node-consistent
(`c_i = i * Λ = ∑_j a_{ij}`). -/
theorem pfeTableau_isNodeConsistent (K : ℕ) (Λ : ℝ) : (pfeTableau K Λ).IsNodeConsistent := by
  rw [isNodeConsistent_iff]
  intro i; rw [pfeTableau_nodes_apply]; simp only [pfeTableau_matrix_apply]
  rw [sum_fin_ite_lt i.2.le (fun _ ↦ Λ), Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The `(K + 1)`-stage Projective Forward Euler Butcher tableau satisfies the classical order-1
condition `∑_j b_j = 1`. -/
theorem pfeTableau_isOrderOne (K : ℕ) (Λ : ℝ) : (pfeTableau K Λ).IsOrderOne := by
  rw [isOrderOne_iff, Fin.sum_univ_castSucc]
  have hinit : (∑ j : Fin K, (pfeTableau K Λ).weights j.castSucc) = (K : ℝ) * Λ := by simp
  rw [hinit, pfeTableau_weights_apply, Fin.val_last, ite_eq_right_iff.mpr (by omega)]; ring

section NonlinearEquivalence

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Every stage `i : Fin (K + 1)` of `(pfeTableau K Λ).explicitStages f Δt y₀` coincides with the
inner Forward Euler stage `NumericalAnalysis.pfeInnerStage f (Λ * Δt) y₀ i.1`. -/
theorem pfeTableau_explicitStages_eq_pfeInnerStage (K : ℕ) (Λ : ℝ) (f : E → E) (Δt : ℝ)
    (y₀ : E) (i : Fin (K + 1)) :
    (pfeTableau K Λ).explicitStages f Δt y₀ i =
      NumericalAnalysis.pfeInnerStage f (Λ * Δt) y₀ i.1 := by
  suffices hrec : ∀ m : ℕ, ∀ r : Fin (K + 1), r.1 = m →
      (pfeTableau K Λ).explicitStages f Δt y₀ r =
        NumericalAnalysis.pfeInnerStage f (Λ * Δt) y₀ r.1 from
    hrec i.1 i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro r hr
    rw [explicitStages_apply, NumericalAnalysis.pfeInnerStage_eq_add_sum]; congr 1
    have hcongr : (∑ j : Fin (K + 1), if j.1 < r.1 then
            (pfeTableau K Λ).matrix r j • f ((pfeTableau K Λ).explicitStages f Δt y₀ j)
          else 0) =
        ∑ j : Fin (K + 1),
          if j.1 < r.1 then
            Λ • f (NumericalAnalysis.pfeInnerStage f (Λ * Δt) y₀ j.1)
          else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 < r.1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
          pfeTableau_matrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
          ih j.1 (hr ▸ hj) j rfl]
      · simp [hj]
    rw [hcongr,
      sum_fin_ite_lt r.2.le (fun k ↦ Λ • f (NumericalAnalysis.pfeInnerStage f (Λ * Δt) y₀ k)),
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_comm]

/-- The explicit Runge–Kutta step of `pfeTableau K Λ` at outer step `Δt` coincides identically with
`NumericalAnalysis.pfeStep K f (Λ * Δt) Δt y₀` for any vector field `f : E → E` on any real
module `E`. -/
theorem pfeTableau_explicitStep_eq_pfeStep (K : ℕ) (Λ : ℝ) (f : E → E) (Δt : ℝ) (y₀ : E) :
    (pfeTableau K Λ).explicitStep f Δt y₀ =
      NumericalAnalysis.pfeStep K f (Λ * Δt) Δt y₀ := by
  rw [explicitStep_eq_add_smul, Fin.sum_univ_castSucc, smul_add, ← add_assoc,
    NumericalAnalysis.pfeStep_apply]
  nth_rw 1 [NumericalAnalysis.pfeInnerStage_eq_add_sum]; congr 1
  · congr 1
    rw [Finset.smul_sum, ← Fin.sum_univ_eq_sum_range
      (fun k ↦ (Λ * Δt) • f (NumericalAnalysis.pfeInnerStage f (Λ * Δt) y₀ k)) K]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pfeTableau_weights_apply, Fin.val_castSucc, ite_eq_left_iff.mpr (fun h ↦ absurd j.2 h),
      pfeTableau_explicitStages_eq_pfeInnerStage, Fin.val_castSucc, smul_smul, mul_comm]
  · rw [pfeTableau_weights_apply, Fin.val_last, ite_eq_right_iff.mpr (by omega),
      pfeTableau_explicitStages_eq_pfeInnerStage, Fin.val_last, smul_smul]
    congr 1; ring

/-- When `δt ≠ 0` and `Δt ≠ 0`, setting `Λ = δt / Δt` identifies
`(pfeTableau K (δt / Δt)).explicitStep` with `NumericalAnalysis.pfeDivDiffStep K f δt Δt y₀`. -/
theorem pfeTableau_explicitStep_div_eq_pfeDivDiffStep (K : ℕ) (f : E → E) {δt Δt : ℝ}
    (hδt : δt ≠ 0) (hΔt : Δt ≠ 0) (y₀ : E) :
    (pfeTableau K (δt / Δt)).explicitStep f Δt y₀ =
      NumericalAnalysis.pfeDivDiffStep K f δt Δt y₀ := by
  rw [pfeTableau_explicitStep_eq_pfeStep, div_mul_cancel₀ δt hΔt,
    NumericalAnalysis.pfeDivDiffStep_eq_pfeStep K f hδt Δt y₀]

end NonlinearEquivalence

/-- The stability pencil `I - z A_ℂ` of `pfeTableau K Λ` is unit lower-triangular with determinant
`1` for every `z : ℂ`. -/
theorem det_pfeTableau_stabilityPencil (K : ℕ) (Λ : ℝ) (z : ℂ) :
    ((pfeTableau K Λ).stabilityPencil z).det = 1 := by
  have hlt : ((pfeTableau K Λ).stabilityPencil z).IsLowerTriangular := by
    intro i j hij; have hij' : i < j := hij
    rw [stabilityPencil_apply, Matrix.one_apply_ne hij'.ne,
      pfeTableau_matrix_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.lt_def.mp hij') (not_lt_of_gt h))]
    simp
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  exact Finset.prod_eq_one fun i _ ↦ by simp [stabilityPencil_apply]

/-- The Runge–Kutta linear stability function of `pfeTableau K Λ` equals
`(NumericalAnalysis.pfeStabilityPoly K (Λ : ℂ)).eval z = (1 + Λ z)^K * (1 + (1 - K Λ) z)`. -/
theorem pfeTableau_stabilityFunction_eq (K : ℕ) (Λ : ℝ) (z : ℂ) :
    (pfeTableau K Λ).stabilityFunction z =
      (NumericalAnalysis.pfeStabilityPoly K (Λ : ℂ)).eval z := by
  let T := pfeTableau K Λ
  let w : ℂ := (Λ : ℂ) * z
  let v : Fin (K + 1) → ℂ := fun i ↦ (1 + w) ^ i.1
  have hdet : IsUnit (T.stabilityPencil z).det := by
    rw [det_pfeTableau_stabilityPencil]; exact isUnit_one
  have hmul : T.stabilityPencil z *ᵥ v = 1 := by
    ext i; rw [Matrix.mulVec, dotProduct, Pi.one_apply]
    have hrow : (∑ j : Fin (K + 1), T.stabilityPencil z i j * v j) =
        v i - ∑ j : Fin (K + 1), if j.1 < i.1 then w * v j else 0 := by
      have hterm : ∀ j : Fin (K + 1), T.stabilityPencil z i j * v j =
          (if j = i then v i else 0) - if j.1 < i.1 then w * v j else 0 := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp [T, stabilityPencil_apply]
        · rw [stabilityPencil_apply, Matrix.one_apply_ne (Ne.symm hji)]
          dsimp only [T, w]; rw [pfeTableau_matrix_apply]
          by_cases hlt : j.1 < i.1 <;> simp [hji, hlt, mul_comm]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ i) h)]
    rw [hrow, sum_fin_ite_lt i.2.le (fun k ↦ w * (1 + w) ^ k), ← Finset.mul_sum]
    exact one_add_pow_sub_mul_geom_sum w i.1
  have hinv_one : (T.stabilityPencil z)⁻¹ *ᵥ (1 : Fin (K + 1) → ℂ) = v := by
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [T.stabilityFunction_of_isUnit hdet, hinv_one, NumericalAnalysis.pfeStabilityPoly_eval,
    dotProduct, Fin.sum_univ_castSucc]
  have hinit : (∑ j : Fin K, T.complexWeights j.castSucc * v j.castSucc) =
      (Λ : ℂ) * ∑ k ∈ Finset.range K, (1 + w) ^ k := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun k ↦ (Λ : ℂ) * (1 + w) ^ k) K]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [T, v, j.2]
  have hsum_eq : 1 + w * (∑ k ∈ Finset.range K, (1 + w) ^ k) = (1 + w) ^ K := by
    linear_combination -one_add_pow_sub_mul_geom_sum w K
  rw [hinit]
  calc 1 + z * ((Λ : ℂ) * (∑ k ∈ Finset.range K, (1 + w) ^ k) +
          T.complexWeights (Fin.last K) * v (Fin.last K))
      = (1 + w * ∑ k ∈ Finset.range K, (1 + w) ^ k) +
          (1 + w) ^ K * ((1 - (K : ℂ) * (Λ : ℂ)) * z) := by
        simp only [T, v, w, pfeTableau_weights_apply, Fin.val_last,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl K)), complexWeights_apply,
          Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
    _ = (1 + w) ^ K + (1 + w) ^ K * ((1 - (K : ℂ) * (Λ : ℂ)) * z) := by rw [hsum_eq]
    _ = (1 + (Λ : ℂ) * z) ^ K * (1 + (1 - (K : ℂ) * (Λ : ℂ)) * z) := by dsimp only [w]; ring

/-- The explicit Runge–Kutta stability polynomial `(pfeTableau K Λ).explicitStabilityPoly` equals
`NumericalAnalysis.pfeStabilityPoly K (Λ : ℂ)`. -/
theorem pfeTableau_explicitStabilityPoly_eq (K : ℕ) (Λ : ℝ) :
    (pfeTableau K Λ).explicitStabilityPoly = NumericalAnalysis.pfeStabilityPoly K (Λ : ℂ) := by
  refine Polynomial.funext fun z ↦ ?_
  rw [← (pfeTableau_isExplicit K Λ).stabilityFunction_eq_eval_explicitStabilityPoly z,
    pfeTableau_stabilityFunction_eq]

end PFETableau

end ButcherTableau
