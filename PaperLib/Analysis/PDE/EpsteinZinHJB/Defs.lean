/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Order.WithBot
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Two-Income Epstein–Zin Recursive Utility HJB System: Definitions

Preference parameters, admissibility predicates, derived constants, Epstein–Zin recursive
aggregator, extended-real Hamiltonian $H$ in `WithTop ℝ`, optimal consumption and saving maps,
partial derivatives, constrained viscosity solution predicates, `TauCeti.Wkp` local Sobolev
regularity, and barrier functions for the two-income continuous-time Epstein–Zin
Hamilton–Jacobi–Bellman system on $[\underline{x}, +\infty)$.

## Main declarations

* **Preferences and constants**: `EpsteinZin.EpsteinZinPreference`,
  `EpsteinZin.EpsteinZinPreference.IsAdmissible`, `EpsteinZin.EpsteinZinPreference.income`,
  `EpsteinZin.EpsteinZinPreference.switchRate`, `EpsteinZin.otherIdx`,
  `EpsteinZin.EpsteinZinPreference.theta`, `EpsteinZin.EpsteinZinPreference.b`,
  `EpsteinZin.EpsteinZinPreference.IsAdmissible.r_lt_b`,
  `EpsteinZin.EpsteinZinPreference.IsAdmissible.b_lt_rho`, `EpsteinZin.examplePreference`.
* **Aggregator, Hamiltonian, and optimal policies**: `EpsteinZin.EpsteinZinPreference.calF`,
  `EpsteinZin.EpsteinZinPreference.ezAggregator`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianVal`,
  `EpsteinZin.EpsteinZinPreference.hamiltonian`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianMin`, `EpsteinZin.EpsteinZinPreference.pMin`,
  `EpsteinZin.EpsteinZinPreference.cbar`, `EpsteinZin.EpsteinZinPreference.optimalC`,
  `EpsteinZin.EpsteinZinPreference.optimalSaving`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianP`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianPP`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianV`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianVP`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianVV`.
* **Viscosity solutions, Sobolev regularity, and barriers**:
  `EpsteinZin.IsViscositySubsolOn`, `EpsteinZin.IsViscositySupersolOn`,
  `EpsteinZin.IsConstrainedViscositySol`, `EpsteinZin.IsFrozenViscositySubsolOn`,
  `EpsteinZin.IsFrozenViscositySupersolOn`, `EpsteinZin.IsFrozenConstrainedViscositySol`,
  `EpsteinZin.IsW2InfOn`, `EpsteinZin.IsW2InfLocOn`,
  `EpsteinZin.EpsteinZinPreference.checkU`, `EpsteinZin.EpsteinZinPreference.checkV`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace EpsteinZin

/-! ### 1. Preference specification and derived constants -/

/-- Recursive preference and income-switching parameters for a two-income continuous-time
Epstein–Zin heterogeneous-agent Hamilton–Jacobi–Bellman system: subjective discount rate `rho`,
relative risk aversion `gamma`, elasticity of intertemporal substitution `psi`, risk-free rate
`r`, two income levels `y1 < y2`, Poisson switching intensities `lam1, lam2`, and borrowing
constraint `ux`. -/
@[ext] structure EpsteinZinPreference where
  /-- Subjective discount factor $\rho > 0$. -/
  rho : ℝ
  /-- Relative risk aversion $\gamma > 1$. -/
  gamma : ℝ
  /-- Elasticity of intertemporal substitution $\psi \in (0, 1)$. -/
  psi : ℝ
  /-- Risk-free interest rate $r \in (0, \rho)$. -/
  r : ℝ
  /-- Lower income flow $y_1 > 0$. -/
  y1 : ℝ
  /-- Higher income flow $y_2 > y_1$. -/
  y2 : ℝ
  /-- Poisson transition intensity $\lambda_1 > 0$ from index $0$ to index $1$. -/
  lam1 : ℝ
  /-- Poisson transition intensity $\lambda_2 > 0$ from index $1$ to index $0$. -/
  lam2 : ℝ
  /-- Borrowing limit $\underline{x}$ satisfying $\rho \underline{x} + y_1 > 0$. -/
  ux : ℝ

/-- Income flow indexed by `j : Fin 2` (`0 ↦ y1`, `1 ↦ y2`). -/
def EpsteinZinPreference.income (P : EpsteinZinPreference) (j : Fin 2) : ℝ :=
  if j = 0 then P.y1 else P.y2

theorem EpsteinZinPreference.income_def (P : EpsteinZinPreference) (j : Fin 2) :
    P.income j = if j = 0 then P.y1 else P.y2 := by rfl

@[simp, grind =] theorem EpsteinZinPreference.income_zero (P : EpsteinZinPreference) :
    P.income 0 = P.y1 := by rfl

@[simp, grind =] theorem EpsteinZinPreference.income_one (P : EpsteinZinPreference) :
    P.income 1 = P.y2 := by rfl

/-- Poisson transition intensity out of income index `j : Fin 2` (`0 ↦ lam1`, `1 ↦ lam2`). -/
def EpsteinZinPreference.switchRate (P : EpsteinZinPreference) (j : Fin 2) : ℝ :=
  if j = 0 then P.lam1 else P.lam2

theorem EpsteinZinPreference.switchRate_def (P : EpsteinZinPreference) (j : Fin 2) :
    P.switchRate j = if j = 0 then P.lam1 else P.lam2 := by rfl

@[simp, grind =] theorem EpsteinZinPreference.switchRate_zero (P : EpsteinZinPreference) :
    P.switchRate 0 = P.lam1 := by rfl

@[simp, grind =] theorem EpsteinZinPreference.switchRate_one (P : EpsteinZinPreference) :
    P.switchRate 1 = P.lam2 := by rfl

/-- The complementary income index $\bar{\jmath} = 1 - j$ in `Fin 2`. -/
def otherIdx (j : Fin 2) : Fin 2 := 1 - j

theorem otherIdx_def (j : Fin 2) : otherIdx j = 1 - j := by rfl

@[simp, grind =] theorem otherIdx_zero : otherIdx 0 = 1 := by rfl

@[simp, grind =] theorem otherIdx_one : otherIdx 1 = 0 := by rfl

@[simp, grind =] theorem otherIdx_otherIdx (j : Fin 2) :
    otherIdx (otherIdx j) = j := by
  fin_cases j <;> rfl

theorem otherIdx_ne (j : Fin 2) : otherIdx j ≠ j := by
  fin_cases j <;> decide

/-- Epstein–Zin timing-preference exponent $\theta = (1 - \psi^{-1}) / (1 - \gamma)$. -/
def EpsteinZinPreference.theta (P : EpsteinZinPreference) : ℝ :=
  (1 - P.psi⁻¹) / (1 - P.gamma)

theorem EpsteinZinPreference.theta_def (P : EpsteinZinPreference) :
    P.theta = (1 - P.psi⁻¹) / (1 - P.gamma) := by rfl

/-- Auxiliary barrier rate $b = \rho \bigl((r + \psi(\rho - r)) / \rho\bigr)^{1 / (1 - \psi)}$. -/
def EpsteinZinPreference.b (P : EpsteinZinPreference) : ℝ :=
  P.rho * ((P.r + P.psi * (P.rho - P.r)) / P.rho) ^ (1 - P.psi)⁻¹

theorem EpsteinZinPreference.b_def (P : EpsteinZinPreference) :
    P.b = P.rho * ((P.r + P.psi * (P.rho - P.r)) / P.rho) ^ (1 - P.psi)⁻¹ := by rfl

/-- Standing admissibility conditions for `EpsteinZinPreference`:
$\gamma > 1$, $0 < \psi < 1$, $0 < r < \rho$, $0 < y_1 < y_2$, $\lambda_1, \lambda_2 > 0$,
and $\rho \underline{x} + y_1 > 0$. -/
def EpsteinZinPreference.IsAdmissible (P : EpsteinZinPreference) : Prop :=
  1 < P.gamma ∧ 0 < P.psi ∧ P.psi < 1 ∧ 0 < P.r ∧ P.r < P.rho ∧
    0 < P.y1 ∧ P.y1 < P.y2 ∧ 0 < P.lam1 ∧ 0 < P.lam2 ∧ 0 < P.rho * P.ux + P.y1

theorem EpsteinZinPreference.isAdmissible_def (P : EpsteinZinPreference) :
    P.IsAdmissible =
      (1 < P.gamma ∧ 0 < P.psi ∧ P.psi < 1 ∧ 0 < P.r ∧ P.r < P.rho ∧
        0 < P.y1 ∧ P.y1 < P.y2 ∧ 0 < P.lam1 ∧ 0 < P.lam2 ∧ 0 < P.rho * P.ux + P.y1) := by rfl

@[simp, grind =] theorem EpsteinZinPreference.isAdmissible_iff (P : EpsteinZinPreference) :
    P.IsAdmissible ↔
      1 < P.gamma ∧ 0 < P.psi ∧ P.psi < 1 ∧ 0 < P.r ∧ P.r < P.rho ∧
        0 < P.y1 ∧ P.y1 < P.y2 ∧ 0 < P.lam1 ∧ 0 < P.lam2 ∧ 0 < P.rho * P.ux + P.y1 := by rfl

/-- Concrete non-degenerate admissible `EpsteinZinPreference` witness with negative borrowing
limit $\underline{x} = -3/20$ and $\theta = 3/2 > 1$. -/
def examplePreference : EpsteinZinPreference where
  rho := 1 / 20
  gamma := 2
  psi := 2 / 5
  r := 288 / 10000
  y1 := 1 / 2
  y2 := 3 / 2
  lam1 := 1 / 5
  lam2 := 1 / 5
  ux := -3 / 20

@[simp, grind =] theorem examplePreference_rho : examplePreference.rho = 1 / 20 := by rfl

@[simp, grind =] theorem examplePreference_gamma : examplePreference.gamma = 2 := by rfl

@[simp, grind =] theorem examplePreference_psi : examplePreference.psi = 2 / 5 := by rfl

@[simp, grind =] theorem examplePreference_r : examplePreference.r = 288 / 10000 := by rfl

@[simp, grind =] theorem examplePreference_y1 : examplePreference.y1 = 1 / 2 := by rfl

@[simp, grind =] theorem examplePreference_y2 : examplePreference.y2 = 3 / 2 := by rfl

@[simp, grind =] theorem examplePreference_lam1 : examplePreference.lam1 = 1 / 5 := by rfl

@[simp, grind =] theorem examplePreference_lam2 : examplePreference.lam2 = 1 / 5 := by rfl

@[simp, grind =] theorem examplePreference_ux : examplePreference.ux = -3 / 20 := by rfl

/-- Admissibility of `examplePreference`. -/
theorem isAdmissible_examplePreference : examplePreference.IsAdmissible := by
  rw [EpsteinZinPreference.isAdmissible_iff]
  norm_num

namespace EpsteinZinPreference

namespace IsAdmissible

variable {P : EpsteinZinPreference}

theorem one_lt_gamma (hP : P.IsAdmissible) : 1 < P.gamma := hP.1

theorem psi_pos (hP : P.IsAdmissible) : 0 < P.psi := hP.2.1

theorem psi_lt_one (hP : P.IsAdmissible) : P.psi < 1 := hP.2.2.1

theorem r_pos (hP : P.IsAdmissible) : 0 < P.r := hP.2.2.2.1

theorem r_lt_rho (hP : P.IsAdmissible) : P.r < P.rho := hP.2.2.2.2.1

theorem rho_pos (hP : P.IsAdmissible) : 0 < P.rho := (r_pos hP).trans (r_lt_rho hP)

theorem y1_pos (hP : P.IsAdmissible) : 0 < P.y1 := hP.2.2.2.2.2.1

theorem y1_lt_y2 (hP : P.IsAdmissible) : P.y1 < P.y2 := hP.2.2.2.2.2.2.1

theorem y2_pos (hP : P.IsAdmissible) : 0 < P.y2 := (y1_pos hP).trans (y1_lt_y2 hP)

theorem lam1_pos (hP : P.IsAdmissible) : 0 < P.lam1 := hP.2.2.2.2.2.2.2.1

theorem lam2_pos (hP : P.IsAdmissible) : 0 < P.lam2 := hP.2.2.2.2.2.2.2.2.1

theorem rho_mul_ux_add_y1_pos (hP : P.IsAdmissible) : 0 < P.rho * P.ux + P.y1 :=
  hP.2.2.2.2.2.2.2.2.2

theorem one_sub_gamma_neg (hP : P.IsAdmissible) : 1 - P.gamma < 0 :=
  sub_neg.mpr (one_lt_gamma hP)

theorem gamma_sub_one_pos (hP : P.IsAdmissible) : 0 < P.gamma - 1 :=
  sub_pos.mpr (one_lt_gamma hP)

theorem one_sub_psi_pos (hP : P.IsAdmissible) : 0 < 1 - P.psi :=
  sub_pos.mpr (psi_lt_one hP)

theorem one_sub_psi_inv_neg (hP : P.IsAdmissible) : 1 - P.psi⁻¹ < 0 := by
  have h1 : 1 < P.psi⁻¹ := one_lt_inv₀ (psi_pos hP) |>.mpr (psi_lt_one hP)
  linarith

/-- Positivity $\theta > 0$ under admissibility. -/
theorem theta_pos (hP : P.IsAdmissible) : 0 < P.theta := by
  rw [theta_def]
  exact div_pos_of_neg_of_neg (one_sub_psi_inv_neg hP) (one_sub_gamma_neg hP)

theorem income_pos (hP : P.IsAdmissible) (j : Fin 2) : 0 < P.income j := by
  fin_cases j
  · exact y1_pos hP
  · exact y2_pos hP

theorem income_zero_lt_one (hP : P.IsAdmissible) : P.income 0 < P.income 1 := by
  simpa using y1_lt_y2 hP

theorem y1_le_income (hP : P.IsAdmissible) (j : Fin 2) : P.y1 ≤ P.income j := by
  fin_cases j
  · exact le_rfl
  · exact (y1_lt_y2 hP).le

theorem income_le_y2 (hP : P.IsAdmissible) (j : Fin 2) : P.income j ≤ P.y2 := by
  fin_cases j
  · exact (y1_lt_y2 hP).le
  · exact le_rfl

theorem switchRate_pos (hP : P.IsAdmissible) (j : Fin 2) : 0 < P.switchRate j := by
  fin_cases j
  · exact lam1_pos hP
  · exact lam2_pos hP

theorem r_mul_add_y1_pos (hP : P.IsAdmissible) {x : ℝ} (hx : P.ux ≤ x) :
    0 < P.r * x + P.y1 := by
  have h0 : 0 < P.r * P.ux + P.y1 := by
    by_cases hux : P.ux ≤ 0
    · have : P.rho * P.ux ≤ P.r * P.ux :=
        mul_le_mul_of_nonpos_right (r_lt_rho hP).le hux
      linarith [rho_mul_ux_add_y1_pos hP]
    · have hux_pos : 0 < P.ux := lt_of_not_ge hux
      have : 0 < P.r * P.ux := mul_pos (r_pos hP) hux_pos
      linarith [y1_pos hP]
  nlinarith [r_pos hP]

theorem r_mul_add_income_pos (hP : P.IsAdmissible) (j : Fin 2) {x : ℝ} (hx : P.ux ≤ x) :
    0 < P.r * x + P.income j := by
  have h1 := r_mul_add_y1_pos hP hx
  have h2 := y1_le_income hP j
  linarith

theorem add_y2_div_r_pos (hP : P.IsAdmissible) {x : ℝ} (hx : P.ux ≤ x) :
    0 < x + P.y2 / P.r := by
  have hr : 0 < P.r := r_pos hP
  have h2 := r_mul_add_income_pos hP 1 hx
  simp only [income_one] at h2
  have hmul : P.r * (x + P.y2 / P.r) = P.r * x + P.y2 := by field_simp [hr.ne']
  nlinarith

/-- Strict lower bound $r < b$ on the auxiliary barrier rate under admissibility. -/
theorem r_lt_b (hP : P.IsAdmissible) : P.r < P.b := by
  rw [b_def]
  have hrho : 0 < P.rho := rho_pos hP
  have hr : 0 < P.r := r_pos hP
  have hpsi0 : 0 < P.psi := psi_pos hP
  have hpsi1 : 0 < 1 - P.psi := one_sub_psi_pos hP
  set w : ℝ := P.r / P.rho
  have hw_pos : 0 < w := div_pos hr hrho
  have hw_lt1 : w < 1 := (div_lt_one hrho).mpr (r_lt_rho hP)
  have hgm := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos hpsi1 hpsi0 hw_pos.le
    zero_le_one (by ring)).mpr hw_lt1.ne
  rw [Real.one_rpow, mul_one, mul_one] at hgm
  have hmix : (1 - P.psi) * w + P.psi = (P.r + P.psi * (P.rho - P.r)) / P.rho := by
    dsimp [w]; field_simp [hrho.ne']; ring
  rw [hmix] at hgm
  have hpow := Real.rpow_lt_rpow (by positivity) hgm (inv_pos.mpr hpsi1)
  rw [← Real.rpow_mul hw_pos.le, mul_inv_cancel₀ hpsi1.ne', Real.rpow_one] at hpow
  have hmul : P.rho * w < P.rho * ((P.r + P.psi * (P.rho - P.r)) / P.rho) ^ (1 - P.psi)⁻¹ :=
    mul_lt_mul_of_pos_left hpow hrho
  simpa [w, mul_div_cancel₀ _ hrho.ne'] using hmul

theorem b_pos (hP : P.IsAdmissible) : 0 < P.b := (r_pos hP).trans (r_lt_b hP)

/-- Strict upper bound $b < \rho$ on the auxiliary barrier rate under admissibility. -/
theorem b_lt_rho (hP : P.IsAdmissible) : P.b < P.rho := by
  rw [b_def]
  have hrho : 0 < P.rho := rho_pos hP
  have hpsi0 : 0 < P.psi := psi_pos hP
  have hpsi1 : 0 < 1 - P.psi := one_sub_psi_pos hP
  set m : ℝ := (P.r + P.psi * (P.rho - P.r)) / P.rho
  have hm_pos : 0 < m := by
    have : 0 < P.r + P.psi * (P.rho - P.r) :=
      add_pos (r_pos hP) (mul_pos hpsi0 (sub_pos.mpr (r_lt_rho hP)))
    exact div_pos this hrho
  have hm_lt1 : m < 1 := by
    rw [div_lt_one hrho]
    nlinarith [r_lt_rho hP]
  have hpow_lt : m ^ (1 - P.psi)⁻¹ < 1 :=
    Real.rpow_lt_one hm_pos.le hm_lt1 (inv_pos.mpr hpsi1)
  calc
    P.rho * m ^ (1 - P.psi)⁻¹ < P.rho * 1 := mul_lt_mul_of_pos_left hpow_lt hrho
    _ = P.rho := mul_one P.rho

theorem one_sub_gamma_mul_pos (hP : P.IsAdmissible) {v : ℝ} (hv : v < 0) :
    0 < (1 - P.gamma) * v :=
  mul_pos_of_neg_of_neg (one_sub_gamma_neg hP) hv

end IsAdmissible

/-! ### 2. Modified aggregator, Hamiltonian, optimal policies, and derivatives -/

/-- Modified Epstein–Zin aggregator $\mathcal{F}(c, v) = \frac{\rho}{1 - \psi^{-1}}
c^{1 - \psi^{-1}} / \bigl((1 - \gamma) v\bigr)^{\theta - 1}$, defined for $c > 0, v < 0$. -/
def calF (P : EpsteinZinPreference) (c v : ℝ) : ℝ :=
  (P.rho / (1 - P.psi⁻¹)) * c ^ (1 - P.psi⁻¹) / ((1 - P.gamma) * v) ^ (P.theta - 1)

theorem calF_def (P : EpsteinZinPreference) (c v : ℝ) :
    calF P c v =
      (P.rho / (1 - P.psi⁻¹)) * c ^ (1 - P.psi⁻¹) / ((1 - P.gamma) * v) ^ (P.theta - 1) := by
  rfl

/-- Epstein–Zin recursive aggregator $f(c, v) = \mathcal{F}(c, v) - \frac{\rho}{\theta} v$. -/
def ezAggregator (P : EpsteinZinPreference) (c v : ℝ) : ℝ :=
  P.calF c v - (P.rho / P.theta) * v

theorem ezAggregator_def (P : EpsteinZinPreference) (c v : ℝ) :
    ezAggregator P c v = P.calF c v - (P.rho / P.theta) * v := by rfl

/-- Finite part ($p \ge 0$) of the Hamiltonian $H(x, y, v, p)$:
$(r x + y) p + \frac{\rho^\psi}{\psi - 1} p^{1 - \psi}
\bigl((1 - \gamma) v\bigr)^{\frac{1 - \gamma \psi}{1 - \gamma}}$. -/
def hamiltonianVal (P : EpsteinZinPreference) (x y v p : ℝ) : ℝ :=
  (P.r * x + y) * p +
    (P.rho ^ P.psi / (P.psi - 1)) * p ^ (1 - P.psi) *
      ((1 - P.gamma) * v) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma))

theorem hamiltonianVal_def (P : EpsteinZinPreference) (x y v p : ℝ) :
    hamiltonianVal P x y v p =
      (P.r * x + y) * p +
        (P.rho ^ P.psi / (P.psi - 1)) * p ^ (1 - P.psi) *
          ((1 - P.gamma) * v) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) := by
  rfl

/-- Extended-real Hamiltonian $H(x, y, v, p) \in \mathbb{R} \cup \{+\infty\}$, equal to
`hamiltonianVal P x y v p` for $p \ge 0$ and $\top$ ($+\infty$) for $p < 0$. -/
def hamiltonian (P : EpsteinZinPreference) (x y v p : ℝ) : WithTop ℝ :=
  if 0 ≤ p then ↑(P.hamiltonianVal x y v p) else ⊤

theorem hamiltonian_def (P : EpsteinZinPreference) (x y v p : ℝ) :
    hamiltonian P x y v p = if 0 ≤ p then ↑(P.hamiltonianVal x y v p) else ⊤ := by rfl

@[simp, grind =] theorem hamiltonian_of_nonneg (P : EpsteinZinPreference) (x y v : ℝ) {p : ℝ}
    (hp : 0 ≤ p) : P.hamiltonian x y v p = ↑(P.hamiltonianVal x y v p) := by
  rw [hamiltonian_def, ite_eq_left hp]

@[simp, grind =] theorem hamiltonian_of_neg (P : EpsteinZinPreference) (x y v : ℝ) {p : ℝ}
    (hp : p < 0) : P.hamiltonian x y v p = ⊤ := by
  rw [hamiltonian_def, ite_eq_right (not_le.mpr hp)]

/-- Minimum of the Hamiltonian $H_{\min}(x, y, v) =
\rho \frac{(r x + y)^{1 - \psi^{-1}}}{1 - \psi^{-1}}
\bigl((1 - \gamma) v\bigr)^{\frac{\psi^{-1} - \gamma}{1 - \gamma}}$. -/
def hamiltonianMin (P : EpsteinZinPreference) (x y v : ℝ) : ℝ :=
  P.rho * ((P.r * x + y) ^ (1 - P.psi⁻¹) / (1 - P.psi⁻¹)) *
    ((1 - P.gamma) * v) ^ ((P.psi⁻¹ - P.gamma) / (1 - P.gamma))

theorem hamiltonianMin_def (P : EpsteinZinPreference) (x y v : ℝ) :
    hamiltonianMin P x y v =
      P.rho * ((P.r * x + y) ^ (1 - P.psi⁻¹) / (1 - P.psi⁻¹)) *
        ((1 - P.gamma) * v) ^ ((P.psi⁻¹ - P.gamma) / (1 - P.gamma)) := by
  rfl

/-- Minimizer $p_{\min}(x, y, v) =
\rho (r x + y)^{-\psi^{-1}} \bigl((1 - \gamma) v\bigr)^{\frac{\psi^{-1} - \gamma}{1 - \gamma}}$
of $p \mapsto H(x, y, v, p)$ over $p > 0$. -/
def pMin (P : EpsteinZinPreference) (x y v : ℝ) : ℝ :=
  P.rho * (P.r * x + y) ^ (-P.psi⁻¹) *
    ((1 - P.gamma) * v) ^ ((P.psi⁻¹ - P.gamma) / (1 - P.gamma))

theorem pMin_def (P : EpsteinZinPreference) (x y v : ℝ) :
    pMin P x y v =
      P.rho * (P.r * x + y) ^ (-P.psi⁻¹) *
        ((1 - P.gamma) * v) ^ ((P.psi⁻¹ - P.gamma) / (1 - P.gamma)) := by
  rfl

/-- Zero-saving consumption level $\bar{c}(x, y) = r x + y$. -/
def cbar (P : EpsteinZinPreference) (x y : ℝ) : ℝ := P.r * x + y

theorem cbar_def (P : EpsteinZinPreference) (x y : ℝ) : cbar P x y = P.r * x + y := by rfl

/-- Interior optimal consumption $c^*(v, p) =
\rho^\psi p^{-\psi} \bigl((1 - \gamma) v\bigr)^{\frac{1 - \gamma \psi}{1 - \gamma}}$
for $p > 0, v < 0$. -/
def optimalC (P : EpsteinZinPreference) (v p : ℝ) : ℝ :=
  P.rho ^ P.psi * p ^ (-P.psi) *
    ((1 - P.gamma) * v) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma))

theorem optimalC_def (P : EpsteinZinPreference) (v p : ℝ) :
    optimalC P v p =
      P.rho ^ P.psi * p ^ (-P.psi) *
        ((1 - P.gamma) * v) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) := by
  rfl

/-- Optimal saving rate $s_j(x, v, p) = r x + y_j - c^*(v, p)$. -/
def optimalSaving (P : EpsteinZinPreference) (j : Fin 2) (x v p : ℝ) : ℝ :=
  P.r * x + P.income j - P.optimalC v p

theorem optimalSaving_def (P : EpsteinZinPreference) (j : Fin 2) (x v p : ℝ) :
    optimalSaving P j x v p = P.r * x + P.income j - P.optimalC v p := by rfl

/-- First derivative $H_p(x, y, v, p) = r x + y - c^*(v, p)$ for $p > 0$. -/
def hamiltonianP (P : EpsteinZinPreference) (x y v p : ℝ) : ℝ :=
  P.r * x + y - P.optimalC v p

theorem hamiltonianP_def (P : EpsteinZinPreference) (x y v p : ℝ) :
    hamiltonianP P x y v p = P.r * x + y - P.optimalC v p := by rfl

/-- Second derivative $H_{pp}(x, y, v, p) =
\psi \rho^\psi p^{-\psi - 1} \bigl((1 - \gamma) v\bigr)^{\frac{1 - \gamma \psi}{1 - \gamma}}$. -/
def hamiltonianPP (P : EpsteinZinPreference) (v p : ℝ) : ℝ :=
  P.psi * P.rho ^ P.psi * p ^ (-P.psi - 1) *
    ((1 - P.gamma) * v) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma))

theorem hamiltonianPP_def (P : EpsteinZinPreference) (v p : ℝ) :
    hamiltonianPP P v p =
      P.psi * P.rho ^ P.psi * p ^ (-P.psi - 1) *
        ((1 - P.gamma) * v) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) := by
  rfl

/-- First derivative $H_v(x, y, v, p)$ with respect to $v$ for $p \ge 0, v < 0$. -/
def hamiltonianV (P : EpsteinZinPreference) (v p : ℝ) : ℝ :=
  (P.rho ^ P.psi / (P.psi - 1)) * p ^ (1 - P.psi) * (1 - P.gamma * P.psi) *
    ((1 - P.gamma) * v) ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma))

theorem hamiltonianV_def (P : EpsteinZinPreference) (v p : ℝ) :
    hamiltonianV P v p =
      (P.rho ^ P.psi / (P.psi - 1)) * p ^ (1 - P.psi) * (1 - P.gamma * P.psi) *
        ((1 - P.gamma) * v) ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma)) := by
  rfl

/-- Mixed second derivative $H_{vp}(x, y, v, p)$ for $p > 0, v < 0$. -/
def hamiltonianVP (P : EpsteinZinPreference) (v p : ℝ) : ℝ :=
  -(P.rho ^ P.psi * p ^ (-P.psi) * (1 - P.gamma * P.psi) *
    ((1 - P.gamma) * v) ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma)))

theorem hamiltonianVP_def (P : EpsteinZinPreference) (v p : ℝ) :
    hamiltonianVP P v p =
      -(P.rho ^ P.psi * p ^ (-P.psi) * (1 - P.gamma * P.psi) *
        ((1 - P.gamma) * v) ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma))) := by
  rfl

/-- Second derivative $H_{vv}(x, y, v, p)$ with respect to $v$ for $p \ge 0, v < 0$. -/
def hamiltonianVV (P : EpsteinZinPreference) (v p : ℝ) : ℝ :=
  (P.rho ^ P.psi / (P.psi - 1)) * p ^ (1 - P.psi) *
    (1 - P.gamma * P.psi) * (P.gamma * (1 - P.psi)) *
    ((1 - P.gamma) * v) ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma) - 1)

theorem hamiltonianVV_def (P : EpsteinZinPreference) (v p : ℝ) :
    hamiltonianVV P v p =
      (P.rho ^ P.psi / (P.psi - 1)) * p ^ (1 - P.psi) *
        (1 - P.gamma * P.psi) * (P.gamma * (1 - P.psi)) *
        ((1 - P.gamma) * v) ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma) - 1) := by
  rfl

/-- Lower barrier function $\check{\mathsf{u}}(x) = \frac{(r x + y_1)^{1 - \gamma}}{1 - \gamma}$. -/
def checkU (P : EpsteinZinPreference) (x : ℝ) : ℝ :=
  (P.r * x + P.y1) ^ (1 - P.gamma) / (1 - P.gamma)

theorem checkU_def (P : EpsteinZinPreference) (x : ℝ) :
    checkU P x = (P.r * x + P.y1) ^ (1 - P.gamma) / (1 - P.gamma) := by rfl

/-- Upper barrier function $\check{\mathsf{v}}(x) =
\frac{(b (x + y_2 / r))^{1 - \gamma}}{1 - \gamma}$. -/
def checkV (P : EpsteinZinPreference) (x : ℝ) : ℝ :=
  (P.b * (x + P.y2 / P.r)) ^ (1 - P.gamma) / (1 - P.gamma)

theorem checkV_def (P : EpsteinZinPreference) (x : ℝ) :
    checkV P x = (P.b * (x + P.y2 / P.r)) ^ (1 - P.gamma) / (1 - P.gamma) := by rfl

end EpsteinZinPreference

/-! ### 3. Constrained viscosity solutions and local Sobolev regularity -/

/-- Viscosity subsolution of the two-income Epstein–Zin HJB system on a set `S : Set ℝ`. -/
def IsViscositySubsolOn (P : EpsteinZinPreference) (S : Set ℝ) (v : Fin 2 → ℝ → ℝ) : Prop :=
  (∀ j : Fin 2, ContinuousOn (v j) S) ∧
  (∀ j : Fin 2, ∀ x ∈ S, v j x < 0) ∧
  (∀ (j : Fin 2) (x : ℝ), x ∈ S → ∀ φ : ℝ → ℝ, DifferentiableAt ℝ φ x →
    IsMaxFilter (fun z ↦ v j z - φ z) (𝓝[S] x) x →
    (↑((P.rho / P.theta) * v j x) : WithTop ℝ) ≤
      P.hamiltonian x (P.income j) (v j x) (deriv φ x) +
        ↑(P.switchRate j * (v (otherIdx j) x - v j x)))

theorem isViscositySubsolOn_def (P : EpsteinZinPreference) (S : Set ℝ) (v : Fin 2 → ℝ → ℝ) :
    IsViscositySubsolOn P S v =
      ((∀ j : Fin 2, ContinuousOn (v j) S) ∧
      (∀ j : Fin 2, ∀ x ∈ S, v j x < 0) ∧
      (∀ (j : Fin 2) (x : ℝ), x ∈ S → ∀ φ : ℝ → ℝ, DifferentiableAt ℝ φ x →
        IsMaxFilter (fun z ↦ v j z - φ z) (𝓝[S] x) x →
        (↑((P.rho / P.theta) * v j x) : WithTop ℝ) ≤
          P.hamiltonian x (P.income j) (v j x) (deriv φ x) +
            ↑(P.switchRate j * (v (otherIdx j) x - v j x)))) := by rfl

@[simp, grind =] theorem isViscositySubsolOn_iff (P : EpsteinZinPreference) (S : Set ℝ)
    (v : Fin 2 → ℝ → ℝ) :
    IsViscositySubsolOn P S v ↔
      (∀ j : Fin 2, ContinuousOn (v j) S) ∧
      (∀ j : Fin 2, ∀ x ∈ S, v j x < 0) ∧
      (∀ (j : Fin 2) (x : ℝ), x ∈ S → ∀ φ : ℝ → ℝ, DifferentiableAt ℝ φ x →
        IsMaxFilter (fun z ↦ v j z - φ z) (𝓝[S] x) x →
        (↑((P.rho / P.theta) * v j x) : WithTop ℝ) ≤
          P.hamiltonian x (P.income j) (v j x) (deriv φ x) +
            ↑(P.switchRate j * (v (otherIdx j) x - v j x))) := by rfl

/-- Viscosity supersolution of the two-income Epstein–Zin HJB system on a set `S : Set ℝ`. -/
def IsViscositySupersolOn (P : EpsteinZinPreference) (S : Set ℝ) (v : Fin 2 → ℝ → ℝ) : Prop :=
  (∀ j : Fin 2, ContinuousOn (v j) S) ∧
  (∀ j : Fin 2, ∀ x ∈ S, v j x < 0) ∧
  (∀ (j : Fin 2) (x : ℝ), x ∈ S → ∀ φ : ℝ → ℝ, DifferentiableAt ℝ φ x →
    IsMinFilter (fun z ↦ v j z - φ z) (𝓝[S] x) x →
    P.hamiltonian x (P.income j) (v j x) (deriv φ x) +
        ↑(P.switchRate j * (v (otherIdx j) x - v j x)) ≤
      (↑((P.rho / P.theta) * v j x) : WithTop ℝ))

theorem isViscositySupersolOn_def (P : EpsteinZinPreference) (S : Set ℝ) (v : Fin 2 → ℝ → ℝ) :
    IsViscositySupersolOn P S v =
      ((∀ j : Fin 2, ContinuousOn (v j) S) ∧
      (∀ j : Fin 2, ∀ x ∈ S, v j x < 0) ∧
      (∀ (j : Fin 2) (x : ℝ), x ∈ S → ∀ φ : ℝ → ℝ, DifferentiableAt ℝ φ x →
        IsMinFilter (fun z ↦ v j z - φ z) (𝓝[S] x) x →
        P.hamiltonian x (P.income j) (v j x) (deriv φ x) +
            ↑(P.switchRate j * (v (otherIdx j) x - v j x)) ≤
          (↑((P.rho / P.theta) * v j x) : WithTop ℝ))) := by rfl

@[simp, grind =] theorem isViscositySupersolOn_iff (P : EpsteinZinPreference) (S : Set ℝ)
    (v : Fin 2 → ℝ → ℝ) :
    IsViscositySupersolOn P S v ↔
      (∀ j : Fin 2, ContinuousOn (v j) S) ∧
      (∀ j : Fin 2, ∀ x ∈ S, v j x < 0) ∧
      (∀ (j : Fin 2) (x : ℝ), x ∈ S → ∀ φ : ℝ → ℝ, DifferentiableAt ℝ φ x →
        IsMinFilter (fun z ↦ v j z - φ z) (𝓝[S] x) x →
        P.hamiltonian x (P.income j) (v j x) (deriv φ x) +
            ↑(P.switchRate j * (v (otherIdx j) x - v j x)) ≤
          (↑((P.rho / P.theta) * v j x) : WithTop ℝ)) := by rfl

/-- Constrained viscosity solution of the two-income Epstein–Zin HJB system on
$[\underline{x}, +\infty)$: a viscosity supersolution on $(\underline{x}, +\infty)$ and a
viscosity subsolution on $[\underline{x}, +\infty)$. -/
def IsConstrainedViscositySol (P : EpsteinZinPreference) (v : Fin 2 → ℝ → ℝ) : Prop :=
  IsViscositySupersolOn P (Set.Ioi P.ux) v ∧ IsViscositySubsolOn P (Set.Ici P.ux) v

theorem isConstrainedViscositySol_def (P : EpsteinZinPreference) (v : Fin 2 → ℝ → ℝ) :
    IsConstrainedViscositySol P v =
      (IsViscositySupersolOn P (Set.Ioi P.ux) v ∧ IsViscositySubsolOn P (Set.Ici P.ux) v) := by rfl

@[simp, grind =] theorem isConstrainedViscositySol_iff (P : EpsteinZinPreference)
    (v : Fin 2 → ℝ → ℝ) :
    IsConstrainedViscositySol P v ↔
      IsViscositySupersolOn P (Set.Ioi P.ux) v ∧ IsViscositySubsolOn P (Set.Ici P.ux) v := by rfl

/-- Viscosity subsolution of the frozen-value Epstein–Zin HJB system with fixed `vTilde`. -/
def IsFrozenViscositySubsolOn (P : EpsteinZinPreference) (vTilde : Fin 2 → ℝ → ℝ) (S : Set ℝ)
    (v : Fin 2 → ℝ → ℝ) : Prop :=
  (∀ j : Fin 2, ContinuousOn (v j) S) ∧
  (∀ j : Fin 2, ∀ x ∈ S, v j x < 0) ∧
  (∀ (j : Fin 2) (x : ℝ), x ∈ S → ∀ φ : ℝ → ℝ, DifferentiableAt ℝ φ x →
    IsMaxFilter (fun z ↦ v j z - φ z) (𝓝[S] x) x →
    (↑((P.rho / P.theta) * v j x) : WithTop ℝ) ≤
      P.hamiltonian x (P.income j) (vTilde j x) (deriv φ x) +
        ↑(P.switchRate j * (v (otherIdx j) x - v j x)))

theorem isFrozenViscositySubsolOn_def (P : EpsteinZinPreference) (vTilde : Fin 2 → ℝ → ℝ)
    (S : Set ℝ) (v : Fin 2 → ℝ → ℝ) :
    IsFrozenViscositySubsolOn P vTilde S v =
      ((∀ j : Fin 2, ContinuousOn (v j) S) ∧
      (∀ j : Fin 2, ∀ x ∈ S, v j x < 0) ∧
      (∀ (j : Fin 2) (x : ℝ), x ∈ S → ∀ φ : ℝ → ℝ, DifferentiableAt ℝ φ x →
        IsMaxFilter (fun z ↦ v j z - φ z) (𝓝[S] x) x →
        (↑((P.rho / P.theta) * v j x) : WithTop ℝ) ≤
          P.hamiltonian x (P.income j) (vTilde j x) (deriv φ x) +
            ↑(P.switchRate j * (v (otherIdx j) x - v j x)))) := by rfl

@[simp, grind =] theorem isFrozenViscositySubsolOn_iff (P : EpsteinZinPreference)
    (vTilde : Fin 2 → ℝ → ℝ) (S : Set ℝ) (v : Fin 2 → ℝ → ℝ) :
    IsFrozenViscositySubsolOn P vTilde S v ↔
      (∀ j : Fin 2, ContinuousOn (v j) S) ∧
      (∀ j : Fin 2, ∀ x ∈ S, v j x < 0) ∧
      (∀ (j : Fin 2) (x : ℝ), x ∈ S → ∀ φ : ℝ → ℝ, DifferentiableAt ℝ φ x →
        IsMaxFilter (fun z ↦ v j z - φ z) (𝓝[S] x) x →
        (↑((P.rho / P.theta) * v j x) : WithTop ℝ) ≤
          P.hamiltonian x (P.income j) (vTilde j x) (deriv φ x) +
            ↑(P.switchRate j * (v (otherIdx j) x - v j x))) := by rfl

/-- Viscosity supersolution of the frozen-value Epstein–Zin HJB system with fixed `vTilde`. -/
def IsFrozenViscositySupersolOn (P : EpsteinZinPreference) (vTilde : Fin 2 → ℝ → ℝ) (S : Set ℝ)
    (v : Fin 2 → ℝ → ℝ) : Prop :=
  (∀ j : Fin 2, ContinuousOn (v j) S) ∧
  (∀ j : Fin 2, ∀ x ∈ S, v j x < 0) ∧
  (∀ (j : Fin 2) (x : ℝ), x ∈ S → ∀ φ : ℝ → ℝ, DifferentiableAt ℝ φ x →
    IsMinFilter (fun z ↦ v j z - φ z) (𝓝[S] x) x →
    P.hamiltonian x (P.income j) (vTilde j x) (deriv φ x) +
        ↑(P.switchRate j * (v (otherIdx j) x - v j x)) ≤
      (↑((P.rho / P.theta) * v j x) : WithTop ℝ))

theorem isFrozenViscositySupersolOn_def (P : EpsteinZinPreference) (vTilde : Fin 2 → ℝ → ℝ)
    (S : Set ℝ) (v : Fin 2 → ℝ → ℝ) :
    IsFrozenViscositySupersolOn P vTilde S v =
      ((∀ j : Fin 2, ContinuousOn (v j) S) ∧
      (∀ j : Fin 2, ∀ x ∈ S, v j x < 0) ∧
      (∀ (j : Fin 2) (x : ℝ), x ∈ S → ∀ φ : ℝ → ℝ, DifferentiableAt ℝ φ x →
        IsMinFilter (fun z ↦ v j z - φ z) (𝓝[S] x) x →
        P.hamiltonian x (P.income j) (vTilde j x) (deriv φ x) +
            ↑(P.switchRate j * (v (otherIdx j) x - v j x)) ≤
          (↑((P.rho / P.theta) * v j x) : WithTop ℝ))) := by rfl

@[simp, grind =] theorem isFrozenViscositySupersolOn_iff (P : EpsteinZinPreference)
    (vTilde : Fin 2 → ℝ → ℝ) (S : Set ℝ) (v : Fin 2 → ℝ → ℝ) :
    IsFrozenViscositySupersolOn P vTilde S v ↔
      (∀ j : Fin 2, ContinuousOn (v j) S) ∧
      (∀ j : Fin 2, ∀ x ∈ S, v j x < 0) ∧
      (∀ (j : Fin 2) (x : ℝ), x ∈ S → ∀ φ : ℝ → ℝ, DifferentiableAt ℝ φ x →
        IsMinFilter (fun z ↦ v j z - φ z) (𝓝[S] x) x →
        P.hamiltonian x (P.income j) (vTilde j x) (deriv φ x) +
            ↑(P.switchRate j * (v (otherIdx j) x - v j x)) ≤
          (↑((P.rho / P.theta) * v j x) : WithTop ℝ)) := by rfl

/-- Constrained viscosity solution of the frozen-value Epstein–Zin HJB system on
$[\underline{x}, +\infty)$. -/
def IsFrozenConstrainedViscositySol (P : EpsteinZinPreference) (vTilde : Fin 2 → ℝ → ℝ)
    (v : Fin 2 → ℝ → ℝ) : Prop :=
  IsFrozenViscositySupersolOn P vTilde (Set.Ioi P.ux) v ∧
    IsFrozenViscositySubsolOn P vTilde (Set.Ici P.ux) v

theorem isFrozenConstrainedViscositySol_def (P : EpsteinZinPreference) (vTilde : Fin 2 → ℝ → ℝ)
    (v : Fin 2 → ℝ → ℝ) :
    IsFrozenConstrainedViscositySol P vTilde v =
      (IsFrozenViscositySupersolOn P vTilde (Set.Ioi P.ux) v ∧
        IsFrozenViscositySubsolOn P vTilde (Set.Ici P.ux) v) := by rfl

@[simp, grind =] theorem isFrozenConstrainedViscositySol_iff (P : EpsteinZinPreference)
    (vTilde : Fin 2 → ℝ → ℝ) (v : Fin 2 → ℝ → ℝ) :
    IsFrozenConstrainedViscositySol P vTilde v ↔
      IsFrozenViscositySupersolOn P vTilde (Set.Ioi P.ux) v ∧
        IsFrozenViscositySubsolOn P vTilde (Set.Ici P.ux) v := by rfl

/-- Membership of `f : ℝ → ℝ` in $W^{2,\infty}(a, b)$ with $a < b$ using `TauCeti.Wkp`. -/
def IsW2InfOn (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  a < b ∧
  ∃ u : TauCeti.Wkp MeasureTheory.volume ⟨Set.Ioo a b, isOpen_Ioo⟩ ⊤ 2,
    TauCeti.Wkp.value 2 u =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)] f

theorem isW2InfOn_def (a b : ℝ) (f : ℝ → ℝ) :
    IsW2InfOn a b f =
      (a < b ∧
        ∃ u : TauCeti.Wkp MeasureTheory.volume ⟨Set.Ioo a b, isOpen_Ioo⟩ ⊤ 2,
          TauCeti.Wkp.value 2 u =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)] f) := by rfl

@[simp, grind =] theorem isW2InfOn_iff (a b : ℝ) (f : ℝ → ℝ) :
    IsW2InfOn a b f ↔
      a < b ∧
        ∃ u : TauCeti.Wkp MeasureTheory.volume ⟨Set.Ioo a b, isOpen_Ioo⟩ ⊤ 2,
          TauCeti.Wkp.value 2 u =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)] f := by rfl

/-- Membership of `f : ℝ → ℝ` in $W^{2,\infty}_{\mathrm{loc}}(a, +\infty)$: `f ∈ W^{2,\infty}(c, d)`
for every bounded open subinterval $(c, d) \subseteq (a, +\infty)$. -/
def IsW2InfLocOn (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ c d : ℝ, a < c → c < d → IsW2InfOn c d f

theorem isW2InfLocOn_def (a : ℝ) (f : ℝ → ℝ) :
    IsW2InfLocOn a f = (∀ c d : ℝ, a < c → c < d → IsW2InfOn c d f) := by rfl

@[simp, grind =] theorem isW2InfLocOn_iff (a : ℝ) (f : ℝ → ℝ) :
    IsW2InfLocOn a f ↔ ∀ c d : ℝ, a < c → c < d → IsW2InfOn c d f := by rfl

end EpsteinZin
