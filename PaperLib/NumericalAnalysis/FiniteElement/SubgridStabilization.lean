module

public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Algebraic Subgrid Scale Stabilization Parameters and Discrete Energy Absorption

General theory for Algebraic Subgrid Scale (ASGS) stabilized finite element methods:
dynamic subscale parameter algebra, 4×4 block-diagonal stabilization matrices,
Stokes–Darcy–Brinkman and variable advection–diffusion–reaction (VADR) parameter bounds,
weighted Young inequalities, coercivity-division helpers, and sharp Young-absorption thresholds.

## Main declarations (namespace `NumericalAnalysis`)

* Dynamic subscale algebra & history series: `asgsTauPrime`, `asgsTauPrime_eq_inv`,
  `asgsTauPrime_pos`, `asgsTauPrime_lt_dt`, `asgsTauPrime_lt_tau`, `asgsTauPrime_div_dt_pos`,
  `asgsTauPrime_div_dt_lt_one`, `inv_mul_asgsTauPrime`, `one_sub_inv_mul_asgsTauPrime`,
  `asgsHistoryCoeff`, `asgsHistoryCoeff_eq`, `asgsHistoryCoeff_pos`, `asgsTauPrime_div_sub_eq`,
  `asgsHistoryCoeff_lt_limit`, `hasSum_asgsHistorySeries`, `asgsTauPrime_mul_one_add_history_lt`,
  `inv_mul_asgsTauPrime_mul_history_lt`, `asgsTauPrime_le_div_sub`, `tau_div_add_le_div_sub`,
  `asgsTauPrime_div_dt_le_div_sub`, `one_sub_inv_mul_asgsTauPrime_le_div_sub`,
  `asgsHistoryCoeff_le_div_sub`.
* 4×4 ASGS matrices: `asgsMassMatrix`, `asgsTauMatrix`, `asgsTauPrimeMatrix`,
  `asgsTauPrimeMatrix_mul_eq_one`, `one_sub_tauInv_mul_asgsTauPrimeMatrix`,
  `asgsHistoryMatrix_pow`, `asgsHistoryMatrix_sum`, `asgsHistoryMatrix_mulVec_eq`,
  `asgsHistoryMatrix_mulVec_zero_components`.
* Concrete parameters: `stokesBrinkmanTau1`, `stokesBrinkmanTau2`, `vadrTau3` with positivity and
  regime bounds (`stokesBrinkmanTau1_le_inv_sigma`, `stokesBrinkmanTau1_le_h_sq`,
  `vadrTau3_le_inv_alpha`, `vadrTau3_le_h_sq`, `vadrTau3_le_h`).
* Weighted Young, coercivity division & sharp absorption: `mul_le_weighted_young`,
  `abs_mul_le_weighted_young`, `abs_inner_le_weighted_young`, `sum_le_div_min_of_weighted_le`,
  `sum_le_div_inf'_of_weighted_le`, `exists_young_eps_absorption_iff`,
  `exists_young_eps_absorption_single_iff`, `not_exists_young_eps_absorption_of_ge`.
* Witnesses: `asgsParameters_pos_witness`, `vadrTau3_zero_diffusion_witness`,
  `young_eps_absorption_pos_witness`, `young_eps_absorption_sharp_counterexample`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace NumericalAnalysis

/-! ### 1. Dynamic Subscale Parameter Algebra and Geometric History Series -/

section DynamicSubscale

/-- Dynamic ASGS stabilization parameter $\tau' = (\tau \cdot \Delta t) / (\Delta t + \tau)$
arising from backward-Euler tracking of the time-dependent subscale equation. -/
def asgsTauPrime (dt τ : ℝ) : ℝ := (τ * dt) / (dt + τ)

lemma asgsTauPrime_def (dt τ : ℝ) : asgsTauPrime dt τ = (τ * dt) / (dt + τ) := by rfl

/-- Accumulated dynamic subscale history coefficient
$H_n(\Delta t, \tau) = \sum_{i=1}^{n+1} (\tau' / \Delta t)^i$. -/
def asgsHistoryCoeff (dt τ : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (n + 1), (asgsTauPrime dt τ / dt) ^ i

lemma asgsHistoryCoeff_def (dt τ : ℝ) (n : ℕ) :
    asgsHistoryCoeff dt τ n = ∑ i ∈ Finset.Icc 1 (n + 1), (asgsTauPrime dt τ / dt) ^ i := by rfl

@[simp]
lemma asgsHistoryCoeff_zero (dt τ : ℝ) : asgsHistoryCoeff dt τ 0 = asgsTauPrime dt τ / dt := by
  simp [asgsHistoryCoeff_def]

@[simp]
lemma asgsHistoryCoeff_succ (dt τ : ℝ) (n : ℕ) :
    asgsHistoryCoeff dt τ (n + 1) =
      asgsHistoryCoeff dt τ n + (asgsTauPrime dt τ / dt) ^ (n + 2) := by
  rw [asgsHistoryCoeff_def, asgsHistoryCoeff_def,
    show Finset.Icc 1 (n + 1 + 1) = insert (n + 2) (Finset.Icc 1 (n + 1)) from by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp)]
  ring

variable {dt τ : ℝ}

/-- Parallel-resistance identity $\tau' = ((\Delta t)^{-1} + \tau^{-1})^{-1}$ for
$\Delta t, \tau > 0$. -/
theorem asgsTauPrime_eq_inv (hdt : 0 < dt) (hτ : 0 < τ) :
    asgsTauPrime dt τ = (dt⁻¹ + τ⁻¹)⁻¹ := by
  rw [asgsTauPrime_def]
  have hsum : dt + τ ≠ 0 := by positivity
  field_simp [hdt.ne', hτ.ne', hsum]; ring

/-- Positivity of `asgsTauPrime` for $\Delta t, \tau > 0$. -/
theorem asgsTauPrime_pos (hdt : 0 < dt) (hτ : 0 < τ) : 0 < asgsTauPrime dt τ := by
  rw [asgsTauPrime_def]; positivity

/-- Strict bound $\tau' < \Delta t$ for $\Delta t, \tau > 0$. -/
theorem asgsTauPrime_lt_dt (hdt : 0 < dt) (hτ : 0 < τ) : asgsTauPrime dt τ < dt := by
  rw [asgsTauPrime_def, div_lt_iff₀ (by linarith)]; nlinarith

/-- Strict bound $\tau' < \tau$ for $\Delta t, \tau > 0$. -/
theorem asgsTauPrime_lt_tau (hdt : 0 < dt) (hτ : 0 < τ) : asgsTauPrime dt τ < τ := by
  rw [asgsTauPrime_def, div_lt_iff₀ (by linarith)]; nlinarith

lemma asgsTauPrime_div_dt_eq (hdt : dt ≠ 0) : asgsTauPrime dt τ / dt = τ / (dt + τ) := by
  rw [asgsTauPrime_def, div_div, mul_div_mul_right _ _ hdt]

/-- Positivity of the dynamic subscale amplification factor $\tau' / \Delta t$. -/
theorem asgsTauPrime_div_dt_pos (hdt : 0 < dt) (hτ : 0 < τ) : 0 < asgsTauPrime dt τ / dt :=
  div_pos (asgsTauPrime_pos hdt hτ) hdt

/-- Strict contractivity $\tau' / \Delta t < 1$ of the dynamic subscale amplification factor. -/
theorem asgsTauPrime_div_dt_lt_one (hdt : 0 < dt) (hτ : 0 < τ) : asgsTauPrime dt τ / dt < 1 :=
  (div_lt_one hdt).mpr (asgsTauPrime_lt_dt hdt hτ)

/-- Identity $\tau^{-1} \tau' = \Delta t / (\Delta t + \tau)$ for $\Delta t, \tau > 0$. -/
theorem inv_mul_asgsTauPrime (hdt : 0 < dt) (hτ : 0 < τ) :
    τ⁻¹ * asgsTauPrime dt τ = dt / (dt + τ) := by
  rw [asgsTauPrime_def]; have hsum : dt + τ ≠ 0 := by positivity
  field_simp [hτ.ne', hsum]

/-- Identity $1 - \tau^{-1} \tau' = \tau / (\Delta t + \tau)$ for $\Delta t, \tau > 0$. -/
theorem one_sub_inv_mul_asgsTauPrime (hdt : 0 < dt) (hτ : 0 < τ) :
    1 - τ⁻¹ * asgsTauPrime dt τ = τ / (dt + τ) := by
  rw [inv_mul_asgsTauPrime hdt hτ]; have hsum : dt + τ ≠ 0 := by positivity
  field_simp [hsum]; ring

/-- Closed form of the finite dynamic subscale history geometric sum:
$H_n(\Delta t, \tau) = (\tau / \Delta t) \bigl(1 - (\tau / (\Delta t + \tau))^{n+1}\bigr)$. -/
theorem asgsHistoryCoeff_eq (hdt : 0 < dt) (hτ : 0 < τ) (n : ℕ) :
    asgsHistoryCoeff dt τ n = (τ / dt) * (1 - (τ / (dt + τ)) ^ (n + 1)) := by
  have hr : asgsTauPrime dt τ / dt = τ / (dt + τ) := asgsTauPrime_div_dt_eq hdt.ne'
  have hsum : dt + τ ≠ 0 := by positivity
  have hratio : (τ / dt) * (1 - τ / (dt + τ)) = τ / (dt + τ) := by
    field_simp [hdt.ne', hsum]; ring
  induction n with
  | zero => rw [asgsHistoryCoeff_zero, hr, pow_one, hratio]
  | succ k ih =>
    rw [asgsHistoryCoeff_succ, ih, hr]
    set r : ℝ := τ / (dt + τ)
    have hpow : r ^ (k + 2) = r * r ^ (k + 1) := pow_succ' r (k + 1)
    calc
      τ / dt * (1 - r ^ (k + 1)) + r ^ (k + 2)
          = τ / dt * (1 - r ^ (k + 1)) + r * r ^ (k + 1) := by rw [hpow]
      _ = τ / dt * (1 - r ^ (k + 1)) + (τ / dt * (1 - r)) * r ^ (k + 1) := by rw [hratio]
      _ = τ / dt * (1 - r ^ (k + 2)) := by rw [hpow]; ring

/-- Positivity of `asgsHistoryCoeff` for $\Delta t, \tau > 0$. -/
theorem asgsHistoryCoeff_pos (hdt : 0 < dt) (hτ : 0 < τ) (n : ℕ) :
    0 < asgsHistoryCoeff dt τ n := by
  rw [asgsHistoryCoeff_eq hdt hτ]
  have hpow : (τ / (dt + τ)) ^ (n + 1) < 1 :=
    pow_lt_one₀ (by positivity) ((div_lt_one (by linarith)).mpr (by linarith)) (Nat.succ_ne_zero n)
  exact mul_pos (div_pos hτ hdt) (sub_pos.mpr hpow)

/-- Rational identity $\tau' / (\Delta t - \tau') = \tau / \Delta t$ for $\Delta t, \tau > 0$. -/
theorem asgsTauPrime_div_sub_eq (hdt : 0 < dt) (hτ : 0 < τ) :
    asgsTauPrime dt τ / (dt - asgsTauPrime dt τ) = τ / dt := by
  have hsub : dt - asgsTauPrime dt τ ≠ 0 := sub_ne_zero.mpr (asgsTauPrime_lt_dt hdt hτ).ne'
  have hsum : dt + τ ≠ 0 := by positivity
  rw [asgsTauPrime_def] at hsub ⊢
  field_simp [hdt.ne', hsum, hsub]; ring

/-- Uniform upper bound $H_n(\Delta t, \tau) < \tau / \Delta t$ independent of $n$. -/
theorem asgsHistoryCoeff_lt_limit (hdt : 0 < dt) (hτ : 0 < τ) (n : ℕ) :
    asgsHistoryCoeff dt τ n < τ / dt := by
  rw [asgsHistoryCoeff_eq hdt hτ]
  have hpow : 0 < (τ / (dt + τ)) ^ (n + 1) := by positivity
  simpa using mul_lt_mul_of_pos_left (show 1 - (τ / (dt + τ)) ^ (n + 1) < 1 by linarith)
    (div_pos hτ hdt)

/-- Convergence of the infinite dynamic subscale geometric series
$\sum_{i=0}^{\infty} (\tau' / \Delta t)^{i+1} = \tau / \Delta t$. -/
theorem hasSum_asgsHistorySeries (hdt : 0 < dt) (hτ : 0 < τ) :
    HasSum (fun i : ℕ ↦ (asgsTauPrime dt τ / dt) ^ (i + 1)) (τ / dt) := by
  set r : ℝ := asgsTauPrime dt τ / dt
  have hr1 : r < 1 := asgsTauPrime_div_dt_lt_one hdt hτ
  have hgeom := (hasSum_geometric_of_lt_one (asgsTauPrime_div_dt_pos hdt hτ).le hr1).mul_left r
  have hval : r * (1 - r)⁻¹ = τ / dt := by
    have h1mr : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
    have hsum : dt + τ ≠ 0 := by positivity
    rw [show r = τ / (dt + τ) from asgsTauPrime_div_dt_eq hdt.ne'] at h1mr ⊢
    field_simp [hdt.ne', hsum, h1mr]; ring
  rw [hval] at hgeom
  exact hgeom.congr_fun fun i ↦ by rw [pow_succ']

/-- Combined dynamic stabilization weight satisfies $\tau'(1 + H_n) < \tau$ for all $n$. -/
theorem asgsTauPrime_mul_one_add_history_lt (hdt : 0 < dt) (hτ : 0 < τ) (n : ℕ) :
    asgsTauPrime dt τ * (1 + asgsHistoryCoeff dt τ n) < τ := by
  have hlt := asgsHistoryCoeff_lt_limit hdt hτ n
  have hprod : asgsTauPrime dt τ * (1 + τ / dt) = τ := by
    rw [asgsTauPrime_def]
    have hsum : dt + τ ≠ 0 := by positivity
    field_simp [hdt.ne', hsum]
  calc
    asgsTauPrime dt τ * (1 + asgsHistoryCoeff dt τ n)
        < asgsTauPrime dt τ * (1 + τ / dt) :=
      mul_lt_mul_of_pos_left (by linarith) (asgsTauPrime_pos hdt hτ)
    _ = τ := hprod

/-- Rescaled history feedback factor satisfies $\tau^{-1} \tau' H_n < \tau / (\Delta t + \tau)$. -/
theorem inv_mul_asgsTauPrime_mul_history_lt (hdt : 0 < dt) (hτ : 0 < τ) (n : ℕ) :
    τ⁻¹ * asgsTauPrime dt τ * asgsHistoryCoeff dt τ n < τ / (dt + τ) := by
  rw [inv_mul_asgsTauPrime hdt hτ]
  calc
    dt / (dt + τ) * asgsHistoryCoeff dt τ n
        < dt / (dt + τ) * (τ / dt) :=
      mul_lt_mul_of_pos_left (asgsHistoryCoeff_lt_limit hdt hτ n) (by positivity)
    _ = τ / (dt + τ) := by
      have hsum : dt + τ ≠ 0 := by positivity
      field_simp [hdt.ne', hsum]

variable {C_τ T₀ : ℝ}

/-- Uniform upper bound $\tau' \le C_\tau T / (T_0 - C_\tau)$ when
$0 < \tau \le C_\tau < T_0 \le \Delta t \le T$. -/
theorem asgsTauPrime_le_div_sub {T : ℝ}
    (hτ : 0 < τ) (hτC : τ ≤ C_τ) (hCT₀ : C_τ < T₀) (hT₀dt : T₀ ≤ dt) (hdtT : dt ≤ T) :
    asgsTauPrime dt τ ≤ C_τ * T / (T₀ - C_τ) := by
  rw [asgsTauPrime_def]
  have hC : 0 < C_τ := lt_of_lt_of_le hτ hτC
  have hdt : 0 < dt := lt_of_lt_of_le (lt_trans hC hCT₀) hT₀dt
  have hT : 0 < T := lt_of_lt_of_le hdt hdtT
  exact div_le_div₀ (by positivity) (mul_le_mul hτC hdtT hdt.le hC.le) (sub_pos.mpr hCT₀)
    (by linarith)

/-- Uniform upper bound $\tau / (\Delta t + \tau) \le C_\tau / (T_0 - C_\tau)$ when
$0 < \tau \le C_\tau < T_0 \le \Delta t$. -/
theorem tau_div_add_le_div_sub
    (hτ : 0 < τ) (hτC : τ ≤ C_τ) (hCT₀ : C_τ < T₀) (hT₀dt : T₀ ≤ dt) :
    τ / (dt + τ) ≤ C_τ / (T₀ - C_τ) :=
  div_le_div₀ (lt_of_lt_of_le hτ hτC).le hτC (sub_pos.mpr hCT₀) (by linarith)

/-- Uniform upper bound $\tau' / \Delta t \le C_\tau / (T_0 - C_\tau)$ when
$0 < \tau \le C_\tau < T_0 \le \Delta t$. -/
theorem asgsTauPrime_div_dt_le_div_sub
    (hτ : 0 < τ) (hτC : τ ≤ C_τ) (hCT₀ : C_τ < T₀) (hT₀dt : T₀ ≤ dt) :
    asgsTauPrime dt τ / dt ≤ C_τ / (T₀ - C_τ) := by
  have hdt : 0 < dt := lt_of_lt_of_le (lt_trans (lt_of_lt_of_le hτ hτC) hCT₀) hT₀dt
  rw [asgsTauPrime_div_dt_eq hdt.ne']
  exact tau_div_add_le_div_sub hτ hτC hCT₀ hT₀dt

/-- Uniform upper bound $1 - \tau^{-1} \tau' \le C_\tau / (T_0 - C_\tau)$ when
$0 < \tau \le C_\tau < T_0 \le \Delta t$. -/
theorem one_sub_inv_mul_asgsTauPrime_le_div_sub
    (hτ : 0 < τ) (hτC : τ ≤ C_τ) (hCT₀ : C_τ < T₀) (hT₀dt : T₀ ≤ dt) :
    1 - τ⁻¹ * asgsTauPrime dt τ ≤ C_τ / (T₀ - C_τ) := by
  have hdt : 0 < dt := lt_of_lt_of_le (lt_trans (lt_of_lt_of_le hτ hτC) hCT₀) hT₀dt
  rw [one_sub_inv_mul_asgsTauPrime hdt hτ]
  exact tau_div_add_le_div_sub hτ hτC hCT₀ hT₀dt

/-- Uniform upper bound $H_n(\Delta t, \tau) \le C_\tau / (T_0 - C_\tau)$ when
$0 < \tau \le C_\tau < T_0 \le \Delta t$. -/
theorem asgsHistoryCoeff_le_div_sub
    (hτ : 0 < τ) (hτC : τ ≤ C_τ) (hCT₀ : C_τ < T₀) (hT₀dt : T₀ ≤ dt) (n : ℕ) :
    asgsHistoryCoeff dt τ n ≤ C_τ / (T₀ - C_τ) := by
  have hC : 0 < C_τ := lt_of_lt_of_le hτ hτC
  have hdt : 0 < dt := lt_of_lt_of_le (lt_trans hC hCT₀) hT₀dt
  exact (asgsHistoryCoeff_lt_limit hdt hτ n).le.trans
    (div_le_div₀ hC.le hτC (sub_pos.mpr hCT₀) (by linarith))

end DynamicSubscale

/-! ### 2. 4×4 Block-Diagonal ASGS Stabilization Matrices -/

section ASGSMatrices

/-- 4×4 temporal mass selector matrix $M = \mathrm{diag}(0, 0, 0, 1)$ isolating the evolutionary
scalar transport component in a 2D coupled flow-and-transport system. -/
def asgsMassMatrix : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![0, 0, 0, 1]

lemma asgsMassMatrix_def : asgsMassMatrix = Matrix.diagonal ![(0 : ℝ), 0, 0, 1] := by rfl

@[simp]
lemma asgsMassMatrix_apply (i j : Fin 4) :
    asgsMassMatrix i j = if i = j then (![(0 : ℝ), 0, 0, 1] i) else 0 := by
  simp [asgsMassMatrix_def, Matrix.diagonal_apply]

/-- 4×4 static ASGS stabilization matrix $\mathrm{diag}(\tau_1, \tau_1, \tau_2, \tau_3)$. -/
def asgsTauMatrix (τ₁ τ₂ τ₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![τ₁, τ₁, τ₂, τ₃]

lemma asgsTauMatrix_def (τ₁ τ₂ τ₃ : ℝ) :
    asgsTauMatrix τ₁ τ₂ τ₃ = Matrix.diagonal ![τ₁, τ₁, τ₂, τ₃] := by rfl

@[simp]
lemma asgsTauMatrix_apply (τ₁ τ₂ τ₃ : ℝ) (i j : Fin 4) :
    asgsTauMatrix τ₁ τ₂ τ₃ i j = if i = j then (![τ₁, τ₁, τ₂, τ₃] i) else 0 := by
  simp [asgsTauMatrix_def, Matrix.diagonal_apply]

/-- 4×4 dynamic ASGS stabilization matrix
$\tau' = \mathrm{diag}(\tau_1, \tau_1, \tau_2, \tau'_3(\Delta t, \tau_3))$. -/
def asgsTauPrimeMatrix (dt τ₁ τ₂ τ₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![τ₁, τ₁, τ₂, asgsTauPrime dt τ₃]

lemma asgsTauPrimeMatrix_def (dt τ₁ τ₂ τ₃ : ℝ) :
    asgsTauPrimeMatrix dt τ₁ τ₂ τ₃ = Matrix.diagonal ![τ₁, τ₁, τ₂, asgsTauPrime dt τ₃] := by rfl

@[simp]
lemma asgsTauPrimeMatrix_apply (dt τ₁ τ₂ τ₃ : ℝ) (i j : Fin 4) :
    asgsTauPrimeMatrix dt τ₁ τ₂ τ₃ i j =
      if i = j then (![τ₁, τ₁, τ₂, asgsTauPrime dt τ₃] i) else 0 := by
  simp [asgsTauPrimeMatrix_def, Matrix.diagonal_apply]

/-- Exact matrix inverse identity $((\Delta t)^{-1} M + \tau^{-1}) \tau' = I_4$. -/
theorem asgsTauPrimeMatrix_mul_eq_one {dt τ₁ τ₂ τ₃ : ℝ}
    (hdt : 0 < dt) (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hτ₃ : 0 < τ₃) :
    ((dt⁻¹ • asgsMassMatrix) + Matrix.diagonal ![τ₁⁻¹, τ₁⁻¹, τ₂⁻¹, τ₃⁻¹]) *
      asgsTauPrimeMatrix dt τ₁ τ₂ τ₃ = 1 := by
  rw [asgsMassMatrix_def, asgsTauPrimeMatrix_def, ← Matrix.diagonal_smul, add_mul,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have h3 : (dt⁻¹ + τ₃⁻¹) * asgsTauPrime dt τ₃ = 1 := by
    rw [asgsTauPrime_eq_inv hdt hτ₃]
    exact mul_inv_cancel₀ (show (0 : ℝ) < dt⁻¹ + τ₃⁻¹ by positivity).ne'
  ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [hτ₁, hτ₂, ← add_mul, h3]

/-- Matrix identity $I_4 - \tau^{-1} \tau' = \mathrm{diag}(0, 0, 0, \tau_3 / (\Delta t + \tau_3))$,
showing that the dynamic-tracking defect vanishes on the three quasi-static flow components. -/
theorem one_sub_tauInv_mul_asgsTauPrimeMatrix {dt τ₁ τ₂ τ₃ : ℝ}
    (hdt : 0 < dt) (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hτ₃ : 0 < τ₃) :
    1 - Matrix.diagonal ![τ₁⁻¹, τ₁⁻¹, τ₂⁻¹, τ₃⁻¹] * asgsTauPrimeMatrix dt τ₁ τ₂ τ₃ =
      Matrix.diagonal ![0, 0, 0, τ₃ / (dt + τ₃)] := by
  rw [asgsTauPrimeMatrix_def, Matrix.diagonal_mul_diagonal]
  have h3 := one_sub_inv_mul_asgsTauPrime hdt hτ₃
  ext i j; simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp [hτ₁, hτ₂, h3]

private lemma asgsHistoryMatrix_step (dt τ₁ τ₂ τ₃ : ℝ) :
    (dt⁻¹ • asgsMassMatrix) * asgsTauPrimeMatrix dt τ₁ τ₂ τ₃ =
      Matrix.diagonal ![0, 0, 0, asgsTauPrime dt τ₃ / dt] := by
  rw [asgsMassMatrix_def, asgsTauPrimeMatrix_def, ← Matrix.diagonal_smul,
    Matrix.diagonal_mul_diagonal]
  ext i j; simp only [Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp [div_eq_inv_mul]

/-- Exact $k$-th power of the dynamic subscale transition matrix for $k \ge 1$:
$((\Delta t)^{-1} M \tau')^k = \mathrm{diag}(0, 0, 0, (\tau'_3 / \Delta t)^k)$. -/
theorem asgsHistoryMatrix_pow (dt τ₁ τ₂ τ₃ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((dt⁻¹ • asgsMassMatrix) * asgsTauPrimeMatrix dt τ₁ τ₂ τ₃) ^ k =
      Matrix.diagonal ![0, 0, 0, (asgsTauPrime dt τ₃ / dt) ^ k] := by
  rw [asgsHistoryMatrix_step]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, pow_succ, ih, Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp [pow_succ]

/-- Sum of powers of the dynamic subscale transition matrix over $i \in \{1, \dots, n + 1\}$:
$\sum_{i=1}^{n+1} ((\Delta t)^{-1} M \tau')^i = \mathrm{diag}(0, 0, 0, H_n(\Delta t, \tau_3))$. -/
theorem asgsHistoryMatrix_sum (dt τ₁ τ₂ τ₃ : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 (n + 1),
        ((dt⁻¹ • asgsMassMatrix) * asgsTauPrimeMatrix dt τ₁ τ₂ τ₃) ^ i) =
      Matrix.diagonal ![0, 0, 0, asgsHistoryCoeff dt τ₃ n] := by
  rw [Finset.sum_congr rfl fun i hi ↦
    asgsHistoryMatrix_pow dt τ₁ τ₂ τ₃ (Finset.mem_Icc.mp hi).1]
  ext i j; rw [Matrix.sum_apply, Matrix.diagonal_apply, asgsHistoryCoeff_def]
  fin_cases i <;> fin_cases j <;> simp

/-- Action of the dynamic subscale history matrix on an arbitrary 4-component residual vector
`r`. -/
theorem asgsHistoryMatrix_mulVec_eq (dt τ₁ τ₂ τ₃ : ℝ) (n : ℕ) (r : Fin 4 → ℝ) :
    (∑ i ∈ Finset.Icc 1 (n + 1),
        ((dt⁻¹ • asgsMassMatrix) * asgsTauPrimeMatrix dt τ₁ τ₂ τ₃) ^ i) *ᵥ r =
      ![0, 0, 0, asgsHistoryCoeff dt τ₃ n * r 3] := by
  rw [asgsHistoryMatrix_sum]; ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]

/-- Componentwise vanishing of the first three entries (`0, 1, 2`) and exact fourth entry (`3`)
of the dynamic subscale history vector. -/
theorem asgsHistoryMatrix_mulVec_zero_components (dt τ₁ τ₂ τ₃ : ℝ) (n : ℕ) (r : Fin 4 → ℝ) :
    let v := (∑ i ∈ Finset.Icc 1 (n + 1),
      ((dt⁻¹ • asgsMassMatrix) * asgsTauPrimeMatrix dt τ₁ τ₂ τ₃) ^ i) *ᵥ r
    v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = asgsHistoryCoeff dt τ₃ n * r 3 := by
  dsimp only; rw [asgsHistoryMatrix_mulVec_eq]; simp

end ASGSMatrices

/-! ### 3. Concrete Stokes–Darcy–Brinkman and VADR Stabilization Parameters -/

section ConcreteParameters

/-- Momentum stabilization parameter $\tau_1 = (c_1 \mu_l / h^2 + c_2 \sigma)^{-1}$ for the
unified Stokes–Darcy–Brinkman system. -/
def stokesBrinkmanTau1 (c₁ c₂ μ_l σ h : ℝ) : ℝ := (c₁ * (μ_l / h ^ 2) + c₂ * σ)⁻¹

lemma stokesBrinkmanTau1_def (c₁ c₂ μ_l σ h : ℝ) :
    stokesBrinkmanTau1 c₁ c₂ μ_l σ h = (c₁ * (μ_l / h ^ 2) + c₂ * σ)⁻¹ := by rfl

/-- Divergence stabilization parameter $\tau_2 = c_1 \mu_l + c_2 \sigma h^2$ for the unified
Stokes–Darcy–Brinkman system. -/
def stokesBrinkmanTau2 (c₁ c₂ μ_l σ h : ℝ) : ℝ := c₁ * μ_l + c₂ * σ * h ^ 2

lemma stokesBrinkmanTau2_def (c₁ c₂ μ_l σ h : ℝ) :
    stokesBrinkmanTau2 c₁ c₂ μ_l σ h = c₁ * μ_l + c₂ * σ * h ^ 2 := by rfl

/-- Transport stabilization parameter $\tau_3 = (9 D / (4 h^2) + 3 U / (2 h) + \alpha)^{-1}$ for
VADR equations, remaining strictly positive even at $D = 0$. -/
def vadrTau3 (D U α h : ℝ) : ℝ := (9 * D / (4 * h ^ 2) + 3 * U / (2 * h) + α)⁻¹

lemma vadrTau3_def (D U α h : ℝ) :
    vadrTau3 D U α h = (9 * D / (4 * h ^ 2) + 3 * U / (2 * h) + α)⁻¹ := by rfl

section StokesBrinkman

variable {c₁ c₂ μ_l σ h : ℝ}

/-- Positivity of `stokesBrinkmanTau1` when $c_1, \mu_l, h > 0$ and $c_2, \sigma \ge 0$. -/
theorem stokesBrinkmanTau1_pos (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hμ : 0 < μ_l) (hσ : 0 ≤ σ)
    (hh : 0 < h) : 0 < stokesBrinkmanTau1 c₁ c₂ μ_l σ h := by
  rw [stokesBrinkmanTau1_def]
  have h1 : 0 < c₁ * (μ_l / h ^ 2) := by positivity
  exact inv_pos.mpr (by linarith [mul_nonneg hc₂ hσ])

/-- Positivity of `stokesBrinkmanTau2` when $c_1, \mu_l > 0$ and $c_2, \sigma \ge 0$. -/
theorem stokesBrinkmanTau2_pos (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hμ : 0 < μ_l) (hσ : 0 ≤ σ) :
    0 < stokesBrinkmanTau2 c₁ c₂ μ_l σ h := by
  rw [stokesBrinkmanTau2_def]
  linarith [mul_pos hc₁ hμ, show 0 ≤ c₂ * σ * h ^ 2 by positivity]

/-- Reaction/Darcy-regime upper bound $\tau_1 \le (c_2 \sigma)^{-1}$. -/
theorem stokesBrinkmanTau1_le_inv_sigma (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂) (hμ : 0 ≤ μ_l)
    (hσ : 0 < σ) (hh : 0 < h) : stokesBrinkmanTau1 c₁ c₂ μ_l σ h ≤ (c₂ * σ)⁻¹ := by
  rw [stokesBrinkmanTau1_def]
  exact inv_anti₀ (mul_pos hc₂ hσ) (by linarith [show 0 ≤ c₁ * (μ_l / h ^ 2) by positivity])

/-- Viscous/Stokes-regime $O(h^2)$ upper bound $\tau_1 \le h^2 / (c_1 \mu_l)$. -/
theorem stokesBrinkmanTau1_le_h_sq (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hμ : 0 < μ_l) (hσ : 0 ≤ σ)
    (hh : 0 < h) : stokesBrinkmanTau1 c₁ c₂ μ_l σ h ≤ h ^ 2 / (c₁ * μ_l) := by
  rw [stokesBrinkmanTau1_def]
  calc
    (c₁ * (μ_l / h ^ 2) + c₂ * σ)⁻¹ ≤ (c₁ * (μ_l / h ^ 2))⁻¹ :=
      inv_anti₀ (by positivity) (by linarith [mul_nonneg hc₂ hσ])
    _ = h ^ 2 / (c₁ * μ_l) := by field_simp [hc₁.ne', hμ.ne', hh.ne']

end StokesBrinkman

section VADR

variable {D U α h : ℝ}

/-- Positivity of `vadrTau3` for $D \ge 0$ (including $D = 0$), $U \ge 0$, $\alpha > 0$,
and $h > 0$. -/
theorem vadrTau3_pos (hD : 0 ≤ D) (hU : 0 ≤ U) (hα : 0 < α) (hh : 0 < h) :
    0 < vadrTau3 D U α h := by
  rw [vadrTau3_def]
  exact inv_pos.mpr (by linarith [show 0 ≤ 9 * D / (4 * h ^ 2) by positivity,
    show 0 ≤ 3 * U / (2 * h) by positivity])

/-- Reaction-regime upper bound $\tau_3 \le \alpha^{-1}$. -/
theorem vadrTau3_le_inv_alpha (hD : 0 ≤ D) (hU : 0 ≤ U) (hα : 0 < α) (hh : 0 < h) :
    vadrTau3 D U α h ≤ α⁻¹ := by
  rw [vadrTau3_def]
  exact inv_anti₀ hα (by linarith [show 0 ≤ 9 * D / (4 * h ^ 2) by positivity,
    show 0 ≤ 3 * U / (2 * h) by positivity])

/-- Diffusion-regime $O(h^2)$ upper bound $\tau_3 \le 4 h^2 / (9 D)$ when $D > 0$. -/
theorem vadrTau3_le_h_sq (hD : 0 < D) (hU : 0 ≤ U) (hα : 0 ≤ α) (hh : 0 < h) :
    vadrTau3 D U α h ≤ 4 * h ^ 2 / (9 * D) := by
  rw [vadrTau3_def]
  calc
    (9 * D / (4 * h ^ 2) + 3 * U / (2 * h) + α)⁻¹ ≤ (9 * D / (4 * h ^ 2))⁻¹ :=
      inv_anti₀ (by positivity) (by linarith [show 0 ≤ 3 * U / (2 * h) by positivity])
    _ = 4 * h ^ 2 / (9 * D) := by field_simp [hD.ne', hh.ne']

/-- Advection-regime $O(h)$ upper bound $\tau_3 \le 2 h / (3 U)$ when $U > 0$. -/
theorem vadrTau3_le_h (hD : 0 ≤ D) (hU : 0 < U) (hα : 0 ≤ α) (hh : 0 < h) :
    vadrTau3 D U α h ≤ 2 * h / (3 * U) := by
  rw [vadrTau3_def]
  calc
    (9 * D / (4 * h ^ 2) + 3 * U / (2 * h) + α)⁻¹ ≤ (3 * U / (2 * h))⁻¹ :=
      inv_anti₀ (by positivity) (by linarith [show 0 ≤ 9 * D / (4 * h ^ 2) by positivity])
    _ = 2 * h / (3 * U) := by field_simp [hU.ne', hh.ne']

end VADR

end ConcreteParameters

/-! ### 4. Weighted Young Inequalities, Coercivity Division, and Sharp Absorption Criteria -/

section YoungAndAbsorption

/-- Weighted Young inequality $a b \le \frac{1}{2\varepsilon} a^2 + \frac{\varepsilon}{2} b^2$
for $\varepsilon > 0$. -/
theorem mul_le_weighted_young {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    a * b ≤ (1 / (2 * ε)) * a ^ 2 + (ε / 2) * b ^ 2 := by
  have hdiv : 0 ≤ (a - ε * b) ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by positivity)
  have hid :
      (1 / (2 * ε)) * a ^ 2 + (ε / 2) * b ^ 2 - a * b = (a - ε * b) ^ 2 / (2 * ε) := by
    field_simp [hε.ne']; ring
  linarith

/-- Absolute-value weighted Young inequality
$|a b| \le \frac{1}{2\varepsilon} a^2 + \frac{\varepsilon}{2} b^2$ for $\varepsilon > 0$. -/
theorem abs_mul_le_weighted_young {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    |a * b| ≤ (1 / (2 * ε)) * a ^ 2 + (ε / 2) * b ^ 2 := by
  rw [abs_mul]; simpa [sq_abs] using mul_le_weighted_young hε |a| |b|

/-- Real inner-product weighted Young inequality
$|\langle x, y \rangle| \le \frac{1}{2\varepsilon} \|x\|^2 + \frac{\varepsilon}{2} \|y\|^2$
in any real seminormed inner product space. -/
theorem abs_inner_le_weighted_young {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ε : ℝ} (hε : 0 < ε) (x y : H) :
    |⟪x, y⟫_ℝ| ≤ (1 / (2 * ε)) * ‖x‖ ^ 2 + (ε / 2) * ‖y‖ ^ 2 :=
  (abs_real_inner_le_norm x y).trans (mul_le_weighted_young hε ‖x‖ ‖y‖)

/-- Coercivity-division helper: if nonnegative terms $x_i$ satisfy
$\sum_{i \in s} c_i x_i \le R$ with uniform positive lower bound $0 < m \le c_i$, then
$\sum_{i \in s} x_i \le R / m$. -/
theorem sum_le_div_min_of_weighted_le {ι : Type*} {s : Finset ι} {c x : ι → ℝ} {R m : ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hsum : ∑ i ∈ s, c i * x i ≤ R)
    (hm : 0 < m) (hmc : ∀ i ∈ s, m ≤ c i) :
    ∑ i ∈ s, x i ≤ R / m := by
  rw [le_div_iff₀ hm, mul_comm, Finset.mul_sum]
  exact (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (hmc i hi) (hx i hi)).trans hsum

/-- Coercivity-division helper dividing by the exact minimum $\min_{i \in s} c_i$ over a nonempty
finite index set `s`. -/
theorem sum_le_div_inf'_of_weighted_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {c x : ι → ℝ} {R : ℝ} (hc : ∀ i ∈ s, 0 < c i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hsum : ∑ i ∈ s, c i * x i ≤ R) :
    ∑ i ∈ s, x i ≤ R / s.inf' hs c :=
  sum_le_div_min_of_weighted_le hx hsum ((Finset.lt_inf'_iff hs).mpr hc)
    fun _ hi ↦ Finset.inf'_le c hi

/-- Exact sharp necessary and sufficient criterion for simultaneous Young absorption of two
cross-terms against diffusion $D_l > 0$ and reaction $\alpha > 0$:
there exists $\varepsilon > 0$ with $C_1 / \varepsilon < D_l$, $C_2 / \varepsilon < D_l$, and
$2 \varepsilon (C_1 + C_2) < \alpha$ if and only if
$2 \max(C_1, C_2) (C_1 + C_2) < D_l \alpha$. -/
theorem exists_young_eps_absorption_iff {D_l α C₁ C₂ : ℝ}
    (hD : 0 < D_l) (hα : 0 < α) (hC : 0 ≤ C₁ + C₂) :
    (∃ ε > 0, C₁ / ε < D_l ∧ C₂ / ε < D_l ∧ 2 * ε * (C₁ + C₂) < α) ↔
      2 * max C₁ C₂ * (C₁ + C₂) < D_l * α := by
  constructor
  · rintro ⟨ε, hε, h1, h2, h3⟩
    rcases hC.eq_or_lt with hC0 | hCpos
    · rw [← hC0, mul_zero]; exact mul_pos hD hα
    · have hmax : max C₁ C₂ < D_l * ε :=
        max_lt ((div_lt_iff₀ hε).mp h1) ((div_lt_iff₀ hε).mp h2)
      calc
        2 * max C₁ C₂ * (C₁ + C₂) < 2 * (D_l * ε) * (C₁ + C₂) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hmax two_pos) hCpos
        _ = D_l * (2 * ε * (C₁ + C₂)) := by ring
        _ < D_l * α := mul_lt_mul_of_pos_left h3 hD
  · intro hsharp
    rcases hC.eq_or_lt with hC0 | hCpos
    · set ε : ℝ := (max (max C₁ C₂) 0 + 1) / D_l
      have hε : 0 < ε := by positivity
      have hmul : D_l * ε = max (max C₁ C₂) 0 + 1 := mul_div_cancel₀ _ hD.ne'
      refine ⟨ε, hε, (div_lt_iff₀ hε).mpr ?_, (div_lt_iff₀ hε).mpr ?_, ?_⟩
      · linarith [le_max_left C₁ C₂, le_max_left (max C₁ C₂) 0]
      · linarith [le_max_right C₁ C₂, le_max_left (max C₁ C₂) 0]
      · rw [← hC0, mul_zero]; exact hα
    · set M : ℝ := max C₁ C₂
      have hM_pos : 0 < M := by linarith [le_max_left C₁ C₂, le_max_right C₁ C₂]
      have hlo_lt_hi : M / D_l < α / (2 * (C₁ + C₂)) := by
        rw [div_lt_div_iff₀ hD (by positivity)]; linarith
      set ε : ℝ := (M / D_l + α / (2 * (C₁ + C₂))) / 2
      have hε_pos : 0 < ε := by positivity
      have hM_lt : M < D_l * ε := by
        have := (div_lt_iff₀ hD).mp (show M / D_l < ε by dsimp [ε]; linarith); linarith
      refine ⟨ε, hε_pos, (div_lt_iff₀ hε_pos).mpr ((le_max_left C₁ C₂).trans_lt hM_lt),
        (div_lt_iff₀ hε_pos).mpr ((le_max_right C₁ C₂).trans_lt hM_lt), ?_⟩
      have := (lt_div_iff₀ (show 0 < 2 * (C₁ + C₂) by positivity)).mp
        (show ε < α / (2 * (C₁ + C₂)) by dsimp [ε]; linarith)
      linarith

/-- One-parameter specialization of `exists_young_eps_absorption_iff`:
there exists $\varepsilon > 0$ with $C / \varepsilon < D_l$ and $2 \varepsilon C < \alpha$
if and only if $2 C^2 < D_l \alpha$. -/
theorem exists_young_eps_absorption_single_iff {D_l α C : ℝ}
    (hD : 0 < D_l) (hα : 0 < α) (hC : 0 ≤ C) :
    (∃ ε > 0, C / ε < D_l ∧ 2 * ε * C < α) ↔ 2 * C ^ 2 < D_l * α := by
  have hiff := exists_young_eps_absorption_iff hD hα (show 0 ≤ C + 0 by linarith)
  rw [add_zero, max_eq_left hC, show 2 * C * C = 2 * C ^ 2 by ring] at hiff
  rw [← hiff]
  exact ⟨fun ⟨ε, hε, h1, h3⟩ ↦ ⟨ε, hε, h1, by simpa using hD, h3⟩,
    fun ⟨ε, hε, h1, _, h3⟩ ↦ ⟨ε, hε, h1, h3⟩⟩

/-- Impossibility of Young absorption at or above the sharp threshold
$2 \max(C_1, C_2) (C_1 + C_2) \ge D_l \alpha$. -/
theorem not_exists_young_eps_absorption_of_ge {D_l α C₁ C₂ : ℝ}
    (hD : 0 < D_l) (hα : 0 < α) (hC : 0 ≤ C₁ + C₂)
    (hge : D_l * α ≤ 2 * max C₁ C₂ * (C₁ + C₂)) :
    ¬ ∃ ε > 0, C₁ / ε < D_l ∧ C₂ / ε < D_l ∧ 2 * ε * (C₁ + C₂) < α := by
  rw [exists_young_eps_absorption_iff hD hα hC]
  exact not_lt.mpr hge

end YoungAndAbsorption

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Active positive-diffusion witness verifying simultaneous positivity of all Stokes–Darcy–Brinkman
and VADR stabilization parameters, dynamic $\tau'$, and finite history coefficient $H_n$. -/
theorem asgsParameters_pos_witness :
    0 < stokesBrinkmanTau1 4 2 1 1 1 ∧ 0 < stokesBrinkmanTau2 4 2 1 1 1 ∧
    0 < vadrTau3 1 1 1 1 ∧ 0 < asgsTauPrime 1 (vadrTau3 1 1 1 1) ∧
    0 < asgsHistoryCoeff 1 (vadrTau3 1 1 1 1) 2 := by
  have hτ₃ : 0 < vadrTau3 1 1 1 1 :=
    vadrTau3_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨stokesBrinkmanTau1_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    stokesBrinkmanTau2_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hτ₃, asgsTauPrime_pos (by norm_num) hτ₃, asgsHistoryCoeff_pos (by norm_num) hτ₃ 2⟩

/-- Zero-diffusion ($D = 0$) witness showing that `vadrTau3` and its dynamic counterpart remain
strictly positive in the purely advective-reactive limit. -/
theorem vadrTau3_zero_diffusion_witness :
    vadrTau3 0 1 1 1 = 2 / 5 ∧ 0 < vadrTau3 0 1 1 1 ∧ 0 < asgsTauPrime 1 (vadrTau3 0 1 1 1) := by
  have hpos : 0 < vadrTau3 0 1 1 1 := vadrTau3_pos le_rfl (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by rw [vadrTau3_def]; norm_num, hpos, asgsTauPrime_pos (by norm_num) hpos⟩

/-- Active positive witness where the sharp Young-absorption criterion holds
($D_l = 2, \alpha = 3, C_1 = 1, C_2 = 1$). -/
theorem young_eps_absorption_pos_witness :
    ∃ ε > 0, (1 : ℝ) / ε < 2 ∧ (1 : ℝ) / ε < 2 ∧ 2 * ε * (1 + 1) < 3 := by
  rw [exists_young_eps_absorption_iff (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Sharpness counterexample showing that for $D_l = 1, \alpha = 1, C_1 = 1, C_2 = 1$ (where
$2 \max(C_1, C_2)(C_1 + C_2) = 4 \ge 1 = D_l \alpha$), no positive Young weight $\varepsilon$
can simultaneously absorb both cross-terms. -/
theorem young_eps_absorption_sharp_counterexample :
    ¬ ∃ ε > 0, (1 : ℝ) / ε < 1 ∧ (1 : ℝ) / ε < 1 ∧ 2 * ε * (1 + 1) < 1 :=
  not_exists_young_eps_absorption_of_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Witnesses

end NumericalAnalysis
