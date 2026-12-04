/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.EpsteinZinHJB.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.PDE.EpsteinZinHJB.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Late-Resolution Two-Income Epstein–Zin HJB System: Precautionary Threshold and Boundary Calculus

Precautionary high-income saving threshold at the borrowing limit, boundary singular coefficient
$\varkappa$, optimal saving sign characterization relative to $p_{\min}$, classical HJB identities
up to the borrowing boundary for $C^1$ constrained viscosity solutions, and the differentiated
low-income HJB identity governing boundary asymptotics.

## Main declarations

* **Precautionary saving condition and witness**:
  `PaperLib.Analysis.PDE.EpsteinZinHJB.precautionaryCond`,
  `PaperLib.Analysis.PDE.EpsteinZinHJB.precautionaryCond_def`,
  `PaperLib.Analysis.PDE.EpsteinZinHJB.precautionaryCond_iff`,
  `PaperLib.Analysis.PDE.EpsteinZinHJB.precautionaryCond_iff_ratio`,
  `PaperLib.Analysis.PDE.EpsteinZinHJB.precautionaryCond_examplePreference`.
* **Boundary singular coefficient**:
  `PaperLib.Analysis.PDE.EpsteinZinHJB.boundaryKappa`,
  `PaperLib.Analysis.PDE.EpsteinZinHJB.boundaryKappa_def`.
* **Optimal saving signs and classical HJB identities**:
  `PaperLib.Analysis.PDE.EpsteinZinHJB.optimalSaving_pos_iff_pMin_lt`,
  `PaperLib.Analysis.PDE.EpsteinZinHJB.optimalSaving_neg_iff_lt_pMin`,
  `PaperLib.Analysis.PDE.EpsteinZinHJB.optimalSaving_eq_zero_iff_eq_pMin`,
  `PaperLib.Analysis.PDE.EpsteinZinHJB.deriv_nonneg_of_isConstrainedViscositySol`,
  `PaperLib.Analysis.PDE.EpsteinZinHJB.hjb_eq_of_isConstrainedViscositySol`,
  `PaperLib.Analysis.PDE.EpsteinZinHJB.deriv_zero_pos_of_le_one`,
  `PaperLib.Analysis.PDE.EpsteinZinHJB.derivWithin_nonneg_of_isConstrainedViscositySol`,
  `PaperLib.Analysis.PDE.EpsteinZinHJB.hjb_eq_within_of_isConstrainedViscositySol`,
  `PaperLib.Analysis.PDE.EpsteinZinHJB.differentiated_hjb_lowIncome_eq`.
-/

noncomputable section

open Filter Set Topology
open EpsteinZin

namespace PaperLib.Analysis.PDE.EpsteinZinHJB

/-! ### 1. Precautionary saving threshold and boundary singular coefficient -/

/-- Strict precautionary saving condition at the borrowing limit $\underline{x}$ ensuring
positive saving in the high-income regime:
$(\rho - r)(r \underline{x} + y_2)^{-1/\psi} +
\lambda_2 \bigl((r \underline{x} + y_2)^{-1/\psi} -
(r \underline{x} + y_1)^{-1/\psi}\bigr) < 0$. -/
@[expose] public def precautionaryCond (P : EpsteinZinPreference) : Prop :=
  (P.rho - P.r) * (P.r * P.ux + P.y2) ^ (-P.psi⁻¹) +
    P.lam2 * ((P.r * P.ux + P.y2) ^ (-P.psi⁻¹) - (P.r * P.ux + P.y1) ^ (-P.psi⁻¹)) < 0

/-- Definitional unfolding of `precautionaryCond`. -/
public theorem precautionaryCond_def (P : EpsteinZinPreference) :
    precautionaryCond P =
      ((P.rho - P.r) * (P.r * P.ux + P.y2) ^ (-P.psi⁻¹) +
        P.lam2 * ((P.r * P.ux + P.y2) ^ (-P.psi⁻¹) - (P.r * P.ux + P.y1) ^ (-P.psi⁻¹)) < 0) :=
  rfl

/-- Logical equivalence unfolding `precautionaryCond`. -/
public theorem precautionaryCond_iff (P : EpsteinZinPreference) :
    precautionaryCond P ↔
      (P.rho - P.r) * (P.r * P.ux + P.y2) ^ (-P.psi⁻¹) +
        P.lam2 * ((P.r * P.ux + P.y2) ^ (-P.psi⁻¹) - (P.r * P.ux + P.y1) ^ (-P.psi⁻¹)) < 0 :=
  Iff.rfl

/-- Ratio characterization of the precautionary saving condition for an admissible preference:
`precautionaryCond P` holds if and only if
$1 + (\rho - r) / \lambda_2 <
\bigl((r \underline{x} + y_2) / (r \underline{x} + y_1)\bigr)^{1/\psi}$. -/
public theorem precautionaryCond_iff_ratio {P : EpsteinZinPreference} (hP : P.IsAdmissible) :
    precautionaryCond P ↔
      1 + (P.rho - P.r) / P.lam2 <
        ((P.r * P.ux + P.y2) / (P.r * P.ux + P.y1)) ^ P.psi⁻¹ := by
  rw [precautionaryCond_iff]
  have hc1 : 0 < P.r * P.ux + P.y1 := hP.r_mul_add_y1_pos le_rfl
  have hc2 : 0 < P.r * P.ux + P.y2 := lt_trans hc1 (by linarith [hP.y1_lt_y2])
  have hlam2 : 0 < P.lam2 := hP.lam2_pos
  have hA : 0 < (P.r * P.ux + P.y2) ^ (-P.psi⁻¹) := Real.rpow_pos_of_pos hc2 _
  have hdiv_pow :
      (P.r * P.ux + P.y1) ^ (-P.psi⁻¹) / (P.r * P.ux + P.y2) ^ (-P.psi⁻¹) =
        ((P.r * P.ux + P.y2) / (P.r * P.ux + P.y1)) ^ P.psi⁻¹ := by
    rw [Real.rpow_neg hc1.le, Real.rpow_neg hc2.le, inv_div_inv, Real.div_rpow hc2.le hc1.le]
  rw [← hdiv_pow]
  have hmul_pos : 0 < P.lam2 * (P.r * P.ux + P.y2) ^ (-P.psi⁻¹) := mul_pos hlam2 hA
  constructor
  · intro h
    have h1 : (P.rho - P.r + P.lam2) * (P.r * P.ux + P.y2) ^ (-P.psi⁻¹) <
        P.lam2 * (P.r * P.ux + P.y1) ^ (-P.psi⁻¹) := by linarith
    have h2 : (P.rho - P.r + P.lam2) / P.lam2 <
        (P.r * P.ux + P.y1) ^ (-P.psi⁻¹) / (P.r * P.ux + P.y2) ^ (-P.psi⁻¹) := by
      rw [div_lt_div_iff₀ hlam2 hA]
      linarith
    have h3 : 1 + (P.rho - P.r) / P.lam2 = (P.rho - P.r + P.lam2) / P.lam2 := by
      field_simp [hlam2.ne']
      ring
    linarith
  · intro h
    have h1 : (P.rho - P.r + P.lam2) / P.lam2 <
        (P.r * P.ux + P.y1) ^ (-P.psi⁻¹) / (P.r * P.ux + P.y2) ^ (-P.psi⁻¹) := by
      have h3 : 1 + (P.rho - P.r) / P.lam2 = (P.rho - P.r + P.lam2) / P.lam2 := by
        field_simp [hlam2.ne']
        ring
      linarith
    rw [div_lt_div_iff₀ hlam2 hA] at h1
    linarith

/-- Boundary singular coefficient for a pair `v : Fin 2 → ℝ → ℝ` at the borrowing limit
$\underline{x}$ with right derivatives $D v_j(\underline{x})$ along $[\underline{x}, +\infty)$:
$\varkappa = (\rho / \theta - r) D v_0(\underline{x}) +
\lambda_1 \bigl(D v_0(\underline{x}) - D v_1(\underline{x})\bigr) -
H_v\bigl(v_0(\underline{x}), D v_0(\underline{x})\bigr) D v_0(\underline{x})$,
where $H_v$ is `EpsteinZinPreference.hamiltonianV`. -/
@[expose] public def boundaryKappa (P : EpsteinZinPreference) (v : Fin 2 → ℝ → ℝ) : ℝ :=
  let dv1 := derivWithin (v 0) (Set.Ici P.ux) P.ux
  let dv2 := derivWithin (v 1) (Set.Ici P.ux) P.ux
  (P.rho / P.theta - P.r) * dv1 + P.lam1 * (dv1 - dv2) -
    P.hamiltonianV (v 0 P.ux) dv1 * dv1

/-- Definitional unfolding of `boundaryKappa`. -/
public theorem boundaryKappa_def (P : EpsteinZinPreference) (v : Fin 2 → ℝ → ℝ) :
    boundaryKappa P v =
      (P.rho / P.theta - P.r) * derivWithin (v 0) (Set.Ici P.ux) P.ux +
        P.lam1 * (derivWithin (v 0) (Set.Ici P.ux) P.ux -
          derivWithin (v 1) (Set.Ici P.ux) P.ux) -
        P.hamiltonianV (v 0 P.ux) (derivWithin (v 0) (Set.Ici P.ux) P.ux) *
          derivWithin (v 0) (Set.Ici P.ux) P.ux :=
  rfl

/-- Joint non-vacuity check: `examplePreference` simultaneously satisfies `IsAdmissible`,
$1 \le \theta$, and `precautionaryCond`. -/
public theorem precautionaryCond_examplePreference :
    examplePreference.IsAdmissible ∧ 1 ≤ examplePreference.theta ∧
      precautionaryCond examplePreference := by
  refine ⟨isAdmissible_examplePreference, ?_, ?_⟩
  · rw [EpsteinZinPreference.theta_def]
    norm_num
  · rw [precautionaryCond_iff_ratio isAdmissible_examplePreference]
    simp only [examplePreference_rho, examplePreference_r, examplePreference_ux,
      examplePreference_y1, examplePreference_y2, examplePreference_psi, examplePreference_lam2]
    have hratio : (3 : ℝ) <
        (288 / 10000 * (-3 / 20) + 3 / 2) / (288 / 10000 * (-3 / 20) + 1 / 2) := by
      norm_num
    have hpow3 : (9 : ℝ) ≤ (3 : ℝ) ^ (5 / 2 : ℝ) := by
      have h9 : (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h9]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hpow : (9 : ℝ) <
        ((288 / 10000 * (-3 / 20) + 3 / 2) /
          (288 / 10000 * (-3 / 20) + 1 / 2)) ^ (2 / 5 : ℝ)⁻¹ := by
      have hp : (2 / 5 : ℝ)⁻¹ = (5 / 2 : ℝ) := by norm_num
      rw [hp]
      exact lt_of_le_of_lt hpow3 (Real.rpow_lt_rpow (by norm_num) hratio (by norm_num))
    linarith

/-! ### 2. Optimal saving signs relative to the Hamiltonian minimizer -/

private theorem optimalC_strictAnti_p {P : EpsteinZinPreference} (hP : P.IsAdmissible)
    {v p q : ℝ} (hv : v < 0) (hp : 0 < p) (hpq : p < q) :
    P.optimalC v q < P.optimalC v p := by
  rw [P.optimalC_def, P.optimalC_def]
  have hrho : 0 < P.rho ^ P.psi := Real.rpow_pos_of_pos hP.rho_pos _
  have hval : 0 < ((1 - P.gamma) * v) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) :=
    Real.rpow_pos_of_pos (hP.one_sub_gamma_mul_pos hv) _
  have hpow : q ^ (-P.psi) < p ^ (-P.psi) := by
    rw [Real.rpow_neg (hp.trans hpq).le, Real.rpow_neg hp.le,
      inv_lt_inv₀ (Real.rpow_pos_of_pos (hp.trans hpq) _) (Real.rpow_pos_of_pos hp _)]
    exact Real.rpow_lt_rpow hp.le hpq hP.psi_pos
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpow hrho) hval

/-- Optimal saving $s_j(x, v, p)$ is strictly positive if and only if $p_{\min}(x, y_j, v) < p$. -/
public theorem optimalSaving_pos_iff_pMin_lt {P : EpsteinZinPreference} (hP : P.IsAdmissible)
    {j : Fin 2} {x v p : ℝ} (hxy : 0 < P.r * x + P.income j) (hv : v < 0) (hp : 0 < p) :
    0 < P.optimalSaving j x v p ↔ P.pMin x (P.income j) v < p := by
  have hpMin : 0 < P.pMin x (P.income j) v := P.pMin_pos hP hxy hv
  have hcMin : P.optimalC v (P.pMin x (P.income j) v) = P.r * x + P.income j :=
    P.optimalC_at_pMin hP hxy hv
  rw [P.optimalSaving_def, sub_pos, ← hcMin]
  constructor
  · intro h
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
    · exact lt_irrefl _ h
    · exact lt_asymm h (optimalC_strictAnti_p hP hv hp hlt)
  · intro hlt
    exact optimalC_strictAnti_p hP hv hpMin hlt

/-- Optimal saving $s_j(x, v, p)$ is strictly negative if and only if $p < p_{\min}(x, y_j, v)$. -/
public theorem optimalSaving_neg_iff_lt_pMin {P : EpsteinZinPreference} (hP : P.IsAdmissible)
    {j : Fin 2} {x v p : ℝ} (hxy : 0 < P.r * x + P.income j) (hv : v < 0) (hp : 0 < p) :
    P.optimalSaving j x v p < 0 ↔ p < P.pMin x (P.income j) v := by
  have hpMin : 0 < P.pMin x (P.income j) v := P.pMin_pos hP hxy hv
  have hcMin : P.optimalC v (P.pMin x (P.income j) v) = P.r * x + P.income j :=
    P.optimalC_at_pMin hP hxy hv
  rw [P.optimalSaving_def, sub_neg, ← hcMin]
  constructor
  · intro h
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
    · rw [heq] at h
      exact lt_irrefl _ h
    · exact lt_asymm h (optimalC_strictAnti_p hP hv hpMin hlt)
  · intro hlt
    exact optimalC_strictAnti_p hP hv hp hlt

/-- Optimal saving $s_j(x, v, p)$ vanishes if and only if $p = p_{\min}(x, y_j, v)$. -/
public theorem optimalSaving_eq_zero_iff_eq_pMin {P : EpsteinZinPreference} (hP : P.IsAdmissible)
    {j : Fin 2} {x v p : ℝ} (hxy : 0 < P.r * x + P.income j) (hv : v < 0) (hp : 0 < p) :
    P.optimalSaving j x v p = 0 ↔ p = P.pMin x (P.income j) v := by
  constructor
  · intro h
    rcases lt_trichotomy p (P.pMin x (P.income j) v) with hlt | rfl | hgt
    · exact False.elim ((ne_of_lt ((optimalSaving_neg_iff_lt_pMin hP hxy hv hp).mpr hlt)) h)
    · rfl
    · exact False.elim ((ne_of_gt ((optimalSaving_pos_iff_pMin_lt hP hxy hv hp).mpr hgt)) h)
  · rintro rfl
    exact P.optimalSaving_at_pMin hP hxy hv

/-! ### 3. Classical HJB equations up to the borrowing boundary -/

/-- Any constrained viscosity solution differentiable at an interior point $x > \underline{x}$ has
non-negative spatial derivative $D v_j(x) \ge 0$. -/
public theorem deriv_nonneg_of_isConstrainedViscositySol {P : EpsteinZinPreference}
    {v : Fin 2 → ℝ → ℝ} (hsol : IsConstrainedViscositySol P v) {j : Fin 2} {x : ℝ}
    (hx : P.ux < x) (hd : DifferentiableAt ℝ (v j) x) :
    0 ≤ deriv (v j) x := by
  by_contra hneg
  have hlt : deriv (v j) x < 0 := not_le.mp hneg
  have hsup_on := (isConstrainedViscositySol_iff P v).mp hsol |>.1
  have hsup := ((isViscositySupersolOn_iff P (Set.Ioi P.ux) v).mp hsup_on).2.2
    j x hx (v j) hd (Filter.Eventually.of_forall fun _ ↦ by simp)
  rw [P.hamiltonian_of_neg x (P.income j) (v j x) hlt, WithTop.top_add] at hsup
  exact not_le_of_gt (WithTop.coe_lt_top _) hsup

/-- Any constrained viscosity solution differentiable at an interior point $x > \underline{x}$
satisfies the classical Epstein–Zin HJB equation at $x$. -/
public theorem hjb_eq_of_isConstrainedViscositySol {P : EpsteinZinPreference}
    {v : Fin 2 → ℝ → ℝ} (hsol : IsConstrainedViscositySol P v) {j : Fin 2} {x : ℝ}
    (hx : P.ux < x) (hd : DifferentiableAt ℝ (v j) x) :
    (P.rho / P.theta) * v j x =
      P.hamiltonianVal x (P.income j) (v j x) (deriv (v j) x) +
        P.switchRate j * (v (otherIdx j) x - v j x) := by
  have hp : 0 ≤ deriv (v j) x := deriv_nonneg_of_isConstrainedViscositySol hsol hx hd
  obtain ⟨hsup_on, hsub_on⟩ := (isConstrainedViscositySol_iff P v).mp hsol
  have hsup := ((isViscositySupersolOn_iff P (Set.Ioi P.ux) v).mp hsup_on).2.2
    j x hx (v j) hd (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hsub := ((isViscositySubsolOn_iff P (Set.Ici P.ux) v).mp hsub_on).2.2
    j x hx.le (v j) hd (Filter.Eventually.of_forall fun _ ↦ by simp)
  rw [P.hamiltonian_of_nonneg x (P.income j) (v j x) hp] at hsup hsub
  norm_cast at hsup hsub
  exact le_antisymm hsub hsup

/-- Under `v 0 x ≤ v 1 x`, a constrained viscosity solution differentiable at an interior point
$x > \underline{x}$ has strictly positive low-income derivative $D v_0(x) > 0$. -/
public theorem deriv_zero_pos_of_le_one {P : EpsteinZinPreference} (hP : P.IsAdmissible)
    {v : Fin 2 → ℝ → ℝ} (hsol : IsConstrainedViscositySol P v) {x : ℝ} (hx : P.ux < x)
    (hd : DifferentiableAt ℝ (v 0) x) (hle : v 0 x ≤ v 1 x) :
    0 < deriv (v 0) x := by
  have hnonneg : 0 ≤ deriv (v 0) x := deriv_nonneg_of_isConstrainedViscositySol hsol hx hd
  refine lt_of_le_of_ne hnonneg ?_
  intro hzero
  have heq := hjb_eq_of_isConstrainedViscositySol hsol hx hd
  rw [← hzero, P.hamiltonianVal_def, mul_zero, zero_add] at heq
  have hpsi_ne : 1 - P.psi ≠ 0 := ne_of_gt hP.one_sub_psi_pos
  rw [Real.zero_rpow hpsi_ne, mul_zero, zero_mul, zero_add] at heq
  have hsub_on := ((isConstrainedViscositySol_iff P v).mp hsol).2
  have hv0_neg : v 0 x < 0 :=
    ((isViscositySubsolOn_iff P (Set.Ici P.ux) v).mp hsub_on).2.1 0 x hx.le
  have hrho_theta : 0 < P.rho / P.theta := div_pos hP.rho_pos hP.theta_pos
  have hlhs : (P.rho / P.theta) * v 0 x < 0 := mul_neg_of_pos_of_neg hrho_theta hv0_neg
  have hrhs : 0 ≤ P.switchRate 0 * (v (otherIdx 0) x - v 0 x) := by
    rw [P.switchRate_zero, otherIdx_zero]
    exact mul_nonneg hP.lam1_pos.le (sub_nonneg.mpr hle)
  linarith

/-- For a $C^1$ constrained viscosity solution on $[\underline{x}, +\infty)$, the right
derivative $D v_j(x)$ along $[\underline{x}, +\infty)$ is non-negative at every
$x \ge \underline{x}$, including at the borrowing boundary $x = \underline{x}$. -/
public theorem derivWithin_nonneg_of_isConstrainedViscositySol {P : EpsteinZinPreference}
    {v : Fin 2 → ℝ → ℝ} (hsol : IsConstrainedViscositySol P v)
    (hc1 : ∀ j : Fin 2, ContDiffOn ℝ 1 (v j) (Set.Ici P.ux)) {j : Fin 2} {x : ℝ}
    (hx : P.ux ≤ x) :
    0 ≤ derivWithin (v j) (Set.Ici P.ux) x := by
  have hdOn : DifferentiableOn ℝ (v j) (Set.Ici P.ux) := (hc1 j).differentiableOn one_ne_zero
  rcases eq_or_lt_of_le hx with rfl | hgt
  · have hcont : ContinuousWithinAt (derivWithin (v j) (Set.Ici P.ux)) (Set.Ici P.ux) P.ux :=
      ((hc1 j).continuousOn_derivWithin (uniqueDiffOn_Ici P.ux) le_rfl) P.ux le_rfl
    have hcont_Ioi : ContinuousWithinAt (derivWithin (v j) (Set.Ici P.ux)) (Set.Ioi P.ux) P.ux :=
      hcont.mono Set.Ioi_subset_Ici_self
    have hmem : ∀ᶠ z in 𝓝[Set.Ioi P.ux] P.ux,
        0 ≤ derivWithin (v j) (Set.Ici P.ux) z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hdz : DifferentiableAt ℝ (v j) z := hdOn.differentiableAt (Ici_mem_nhds hz)
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds hz)]
      exact deriv_nonneg_of_isConstrainedViscositySol hsol hz hdz
    have : (𝓝[Set.Ioi P.ux] P.ux).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact ge_of_tendsto hcont_Ioi.tendsto hmem
  · have hdx : DifferentiableAt ℝ (v j) x := hdOn.differentiableAt (Ici_mem_nhds hgt)
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hgt)]
    exact deriv_nonneg_of_isConstrainedViscositySol hsol hgt hdx

/-- A $C^1$ constrained viscosity solution on $[\underline{x}, +\infty)$ satisfies the classical
Epstein–Zin HJB equation with right derivatives $D v_j(x)$ at every $x \ge \underline{x}$,
including at the borrowing boundary $x = \underline{x}$. -/
public theorem hjb_eq_within_of_isConstrainedViscositySol {P : EpsteinZinPreference}
    (hP : P.IsAdmissible) {v : Fin 2 → ℝ → ℝ} (hsol : IsConstrainedViscositySol P v)
    (hc1 : ∀ j : Fin 2, ContDiffOn ℝ 1 (v j) (Set.Ici P.ux)) {j : Fin 2} {x : ℝ}
    (hx : P.ux ≤ x) :
    (P.rho / P.theta) * v j x =
      P.hamiltonianVal x (P.income j) (v j x) (derivWithin (v j) (Set.Ici P.ux) x) +
        P.switchRate j * (v (otherIdx j) x - v j x) := by
  have hdOn : DifferentiableOn ℝ (v j) (Set.Ici P.ux) := (hc1 j).differentiableOn one_ne_zero
  rcases eq_or_lt_of_le hx with rfl | hgt
  · have hvj_cont : ContinuousWithinAt (v j) (Set.Ioi P.ux) P.ux :=
      ((hc1 j).continuousOn P.ux le_rfl).mono Set.Ioi_subset_Ici_self
    have hvo_cont : ContinuousWithinAt (v (otherIdx j)) (Set.Ioi P.ux) P.ux :=
      ((hc1 (otherIdx j)).continuousOn P.ux le_rfl).mono Set.Ioi_subset_Ici_self
    have hd_cont : ContinuousWithinAt (derivWithin (v j) (Set.Ici P.ux)) (Set.Ioi P.ux) P.ux :=
      (((hc1 j).continuousOn_derivWithin (uniqueDiffOn_Ici P.ux) le_rfl) P.ux le_rfl).mono
        Set.Ioi_subset_Ici_self
    have hsub_on := ((isConstrainedViscositySol_iff P v).mp hsol).2
    have hv_neg : v j P.ux < 0 :=
      ((isViscositySubsolOn_iff P (Set.Ici P.ux) v).mp hsub_on).2.1 j P.ux le_rfl
    have hH_cont : ContinuousWithinAt
        (fun z ↦ P.hamiltonianVal z (P.income j) (v j z) (derivWithin (v j) (Set.Ici P.ux) z))
        (Set.Ioi P.ux) P.ux := by
      simp only [EpsteinZinPreference.hamiltonianVal_def]
      have hlin : ContinuousWithinAt
          (fun z ↦ (P.r * z + P.income j) * derivWithin (v j) (Set.Ici P.ux) z)
          (Set.Ioi P.ux) P.ux :=
        ((continuousWithinAt_const.mul continuousWithinAt_id).add continuousWithinAt_const).mul
          hd_cont
      have hp_pow : ContinuousWithinAt
          (fun z ↦ derivWithin (v j) (Set.Ici P.ux) z ^ (1 - P.psi)) (Set.Ioi P.ux) P.ux :=
        (Real.continuous_rpow_const hP.one_sub_psi_pos.le).continuousAt.continuousWithinAt.comp
          hd_cont (Set.mapsTo_univ _ _)
      have h1gv_pos : 0 < (1 - P.gamma) * v j P.ux := hP.one_sub_gamma_mul_pos hv_neg
      have hv_pow : ContinuousWithinAt
          (fun z ↦ ((1 - P.gamma) * v j z) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)))
          (Set.Ioi P.ux) P.ux :=
        (continuousWithinAt_const.mul hvj_cont).rpow_const (Or.inl h1gv_pos.ne')
      exact hlin.add ((continuousWithinAt_const.mul hp_pow).mul hv_pow)
    have hlhs_t : Tendsto (fun z ↦ (P.rho / P.theta) * v j z) (𝓝[Set.Ioi P.ux] P.ux)
        (𝓝 ((P.rho / P.theta) * v j P.ux)) :=
      (continuousWithinAt_const.mul hvj_cont).tendsto
    have hrhs_t : Tendsto
        (fun z ↦ P.hamiltonianVal z (P.income j) (v j z) (derivWithin (v j) (Set.Ici P.ux) z) +
          P.switchRate j * (v (otherIdx j) z - v j z))
        (𝓝[Set.Ioi P.ux] P.ux)
        (𝓝 (P.hamiltonianVal P.ux (P.income j) (v j P.ux)
          (derivWithin (v j) (Set.Ici P.ux) P.ux) +
          P.switchRate j * (v (otherIdx j) P.ux - v j P.ux))) :=
      (hH_cont.add (continuousWithinAt_const.mul (hvo_cont.sub hvj_cont))).tendsto
    have heq_ev : (fun z ↦ (P.rho / P.theta) * v j z) =ᶠ[𝓝[Set.Ioi P.ux] P.ux]
        (fun z ↦ P.hamiltonianVal z (P.income j) (v j z) (derivWithin (v j) (Set.Ici P.ux) z) +
          P.switchRate j * (v (otherIdx j) z - v j z)) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hdz : DifferentiableAt ℝ (v j) z := hdOn.differentiableAt (Ici_mem_nhds hz)
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds hz)]
      exact hjb_eq_of_isConstrainedViscositySol hsol hz hdz
    have : (𝓝[Set.Ioi P.ux] P.ux).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact tendsto_nhds_unique (hlhs_t.congr' heq_ev) hrhs_t
  · have hdx : DifferentiableAt ℝ (v j) x := hdOn.differentiableAt (Ici_mem_nhds hgt)
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hgt)]
    exact hjb_eq_of_isConstrainedViscositySol hsol hgt hdx

/-! ### 4. Differentiated low-income HJB identity -/

private theorem hasDerivAt_hamiltonianVal_comp {P : EpsteinZinPreference} (hP : P.IsAdmissible)
    {y x : ℝ} {v p : ℝ → ℝ} {v' p' : ℝ} (hv_neg : v x < 0) (hp_pos : 0 < p x)
    (hv : HasDerivAt v v' x) (hp : HasDerivAt p p' x) :
    HasDerivAt (fun z ↦ P.hamiltonianVal z y (v z) (p z))
      (P.r * p x + P.hamiltonianV (v x) (p x) * v' + P.hamiltonianP x y (v x) (p x) * p') x := by
  have hlin : HasDerivAt (fun z ↦ (P.r * z + y) * p z)
      (P.r * p x + (P.r * x + y) * p') x := by
    have hxy : HasDerivAt (fun z ↦ P.r * z + y) P.r x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul P.r).add_const y
    refine (hxy.mul hp).congr_deriv ?_
    ring
  have hp_pow : HasDerivAt (fun z ↦ p z ^ (1 - P.psi))
      ((1 - P.psi) * p x ^ (1 - P.psi - 1) * p') x := by
    have hr := Real.hasDerivAt_rpow_const (p := 1 - P.psi) (Or.inl hp_pos.ne')
    refine (hr.comp x hp).congr_deriv ?_
    ring
  have hv_inner : HasDerivAt (fun z ↦ (1 - P.gamma) * v z) ((1 - P.gamma) * v') x :=
    hv.const_mul (1 - P.gamma)
  have h1gv_pos : 0 < (1 - P.gamma) * v x := hP.one_sub_gamma_mul_pos hv_neg
  have hv_pow : HasDerivAt (fun z ↦ ((1 - P.gamma) * v z) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)))
      (((1 - P.gamma * P.psi) / (1 - P.gamma)) *
        ((1 - P.gamma) * v x) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma) - 1) *
        ((1 - P.gamma) * v')) x := by
    have hr := Real.hasDerivAt_rpow_const (p := (1 - P.gamma * P.psi) / (1 - P.gamma))
      (Or.inl h1gv_pos.ne')
    refine (hr.comp x hv_inner).congr_deriv ?_
    ring
  have hprod := (hp_pow.const_mul (P.rho ^ P.psi / (P.psi - 1))).mul hv_pow
  have htot := hlin.add hprod
  convert htot using 1
  · ext z
    simp [EpsteinZinPreference.hamiltonianVal_def, mul_assoc]
  · have hpsi1 : P.psi - 1 ≠ 0 := sub_ne_zero.mpr hP.psi_lt_one.ne
    have h1g : 1 - P.gamma ≠ 0 := sub_ne_zero.mpr hP.one_lt_gamma.ne
    have hexp_p1 : 1 - P.psi - 1 = -P.psi := by ring
    have hexp_v1 : (1 - P.gamma * P.psi) / (1 - P.gamma) - 1 =
        (P.gamma * (1 - P.psi)) / (1 - P.gamma) := by
      field_simp [h1g]
      ring
    rw [P.hamiltonianV_def, P.hamiltonianP_def, P.optimalC_def]
    rw [hexp_p1, hexp_v1]
    have hdiv_g : (1 - P.gamma * P.psi) / (1 - P.gamma) * (1 - P.gamma) = 1 - P.gamma * P.psi := by
      field_simp [h1g]
    have hc1 : (P.rho ^ P.psi / (P.psi - 1)) * ((1 - P.psi) * p x ^ (-P.psi) * p') *
          ((1 - P.gamma) * v x) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) =
        -(P.rho ^ P.psi * p x ^ (-P.psi) *
          ((1 - P.gamma) * v x) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma))) * p' := by
      have hfac : (P.rho ^ P.psi / (P.psi - 1)) * (1 - P.psi) = -P.rho ^ P.psi := by
        field_simp [hpsi1]
        ring
      calc (P.rho ^ P.psi / (P.psi - 1)) * ((1 - P.psi) * p x ^ (-P.psi) * p') *
            ((1 - P.gamma) * v x) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma))
          = ((P.rho ^ P.psi / (P.psi - 1)) * (1 - P.psi)) * p x ^ (-P.psi) *
              ((1 - P.gamma) * v x) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) * p' := by ring
        _ = _ := by rw [hfac]; ring
    have hc2 : (P.rho ^ P.psi / (P.psi - 1)) * p x ^ (1 - P.psi) *
          (((1 - P.gamma * P.psi) / (1 - P.gamma)) *
            ((1 - P.gamma) * v x) ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma)) *
            ((1 - P.gamma) * v')) =
        (P.rho ^ P.psi / (P.psi - 1)) * p x ^ (1 - P.psi) * (1 - P.gamma * P.psi) *
          ((1 - P.gamma) * v x) ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma)) * v' := by
      calc (P.rho ^ P.psi / (P.psi - 1)) * p x ^ (1 - P.psi) *
            (((1 - P.gamma * P.psi) / (1 - P.gamma)) *
              ((1 - P.gamma) * v x) ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma)) *
              ((1 - P.gamma) * v'))
          = (P.rho ^ P.psi / (P.psi - 1)) * p x ^ (1 - P.psi) *
              (((1 - P.gamma * P.psi) / (1 - P.gamma) * (1 - P.gamma)) *
                ((1 - P.gamma) * v x) ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma)) * v') := by ring
        _ = _ := by rw [hdiv_g]; ring
    linarith

/-- Differentiated low-income HJB identity: if `v` satisfies the $j = 0$ HJB equation in a
neighborhood of $x$, with $v_0(x) < 0$ and $D v_0(x) = p(x) > 0$, then
$(\rho / \theta - r) p(x) + \lambda_1 (p(x) - q) - H_v(v_0(x), p(x)) p(x) =
s_0(x, v_0(x), p(x)) p'(x)$. -/
public theorem differentiated_hjb_lowIncome_eq {P : EpsteinZinPreference} (hP : P.IsAdmissible)
    {x q p' : ℝ} {v : Fin 2 → ℝ → ℝ} {p : ℝ → ℝ}
    (hv0_neg : v 0 x < 0) (hp_pos : 0 < p x)
    (hv0 : HasDerivAt (v 0) (p x) x) (hv1 : HasDerivAt (v 1) q x) (hp : HasDerivAt p p' x)
    (hEq : ∀ᶠ z in 𝓝 x,
      (P.rho / P.theta) * v 0 z =
        P.hamiltonianVal z P.y1 (v 0 z) (p z) + P.lam1 * (v 1 z - v 0 z)) :
    (P.rho / P.theta - P.r) * p x + P.lam1 * (p x - q) -
        P.hamiltonianV (v 0 x) (p x) * p x =
      P.optimalSaving 0 x (v 0 x) (p x) * p' := by
  have hlhs : HasDerivAt (fun z ↦ (P.rho / P.theta) * v 0 z)
      ((P.rho / P.theta) * p x) x := hv0.const_mul (P.rho / P.theta)
  have hH := hasDerivAt_hamiltonianVal_comp hP (y := P.y1) hv0_neg hp_pos hv0 hp
  have hsw : HasDerivAt (fun z ↦ P.lam1 * (v 1 z - v 0 z)) (P.lam1 * (q - p x)) x :=
    (hv1.sub hv0).const_mul P.lam1
  have hrhs : HasDerivAt
      (fun z ↦ P.hamiltonianVal z P.y1 (v 0 z) (p z) + P.lam1 * (v 1 z - v 0 z))
      ((P.r * p x + P.hamiltonianV (v 0 x) (p x) * p x +
          P.hamiltonianP x P.y1 (v 0 x) (p x) * p') +
        P.lam1 * (q - p x)) x := hH.add hsw
  have heq_deriv := (hlhs.congr_of_eventuallyEq (Filter.EventuallyEq.symm hEq)).unique hrhs
  rw [← P.income_zero, P.hamiltonianP_eq_optimalSaving] at heq_deriv
  linarith

end PaperLib.Analysis.PDE.EpsteinZinHJB
