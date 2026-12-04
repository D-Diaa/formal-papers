module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Planar Equilibrium Linearization and Self-Similar Compressible Euler Shocks

This module develops two algebraic and analytic pillars for radial self-similar compressible Euler
flows:
1. **Planar rational ODE equilibrium linearization invariants**: the Wronskian $W$, discriminant
   $R^2$, primary and secondary node slopes $L_1, L_2$, and characteristic exponents $E_1, E_2$
   associated to the first-order autonomous system $\frac{dC}{dV} = \frac{F(V, C)}{G(V, C)}$ near
   an equilibrium with Jacobian entries $(F_C, F_V, G_C, G_V)$.
2. **Self-similar Rankine–Hugoniot jump relations and Lax shock admissibility**: the post-shock
   velocity map $V_+^{\mathrm{RH}}(\gamma, V_-, C_-)$, squared post-shock sound speed
   $(C_+^{\mathrm{RH}})^2(\gamma, V_-, C_-, V_+)$, the three-equation Rankine–Hugoniot jump
   predicate `IsRankineHugoniotJump`, the Lax 1-shock and 3-shock admissibility predicates
   `IsLaxOneShock` and `IsLaxThreeShock`, quiescent Guderley shock evaluation, and sonic critical
   line fixed-point identities.

## Main declarations

- `odeWronskian`, `odeDiscriminantSq`, `odePrimarySlope`, `odeSecondarySlope`, `odePrimaryExp`,
  `odeSecondaryExp`: equilibrium linearization invariants $W, R^2, L_1, L_2, E_1, E_2$ (each with
  an untagged `*_def` equation lemma).
- `odeDiscriminantSq_eq_add_sq_sub_four_mul_odeWronskian`,
  `abs_odePrimaryExp_lt_abs_odeSecondaryExp`, `odePrimarySlope_lt_odeSecondarySlope`,
  `odeSlope_quadratic_root_primary`, `odeSlope_quadratic_root_secondary`, `odePrimaryCharRatio`,
  `odeSecondaryCharRatio`: algebraic, order, and characteristic-root identities for planar
  equilibrium linearization.
- `rhPostV`, `rhPostCSq`, `IsRankineHugoniotJump`, `IsLaxOneShock`, `IsLaxThreeShock`:
  self-similar Rankine–Hugoniot post-shock maps and Lax 1-shock and 3-shock predicates, with
  `*_def`, `@[simp, grind =] *_iff`, and positive and negative witnesses on $\mathbb{R}$.
- `one_add_rhPostV_eq`, `one_add_rhPostV_pos`, `sub_rhPostV_eq`,
  `rhPostCSq_sub_sq_one_add_rhPostV`: shifted post-shock velocity and sonic-polynomial jump
  identities.
- `rhPostV_zero_zero`, `rhPostCSq_zero_zero`, `rhPostCSq_zero_zero_eq_one_add_mul_two_add`,
  `isRankineHugoniotJump_quiescent`, `isLaxOneShock_quiescent`: quiescent pre-shock state
  $(V_-, C_-) = (0, 0)$ post-shock evaluation and Lax 1-shock admissibility.
- `rhPostV_on_upperCritLine`, `rhPostV_on_lowerCritLine`, `rhPostCSq_on_upperCritLine`,
  `rhPostCSq_on_lowerCritLine`: fixed-point identities along the sonic critical lines
  $C_- = \pm(1 + V_-)$.
-/

@[expose] public section

noncomputable section

namespace CompressibleEuler

section PlanarODELinearization

/-- Equilibrium Wronskian (Jacobian determinant) $W = F_C G_V - F_V G_C$ of a planar autonomous
system $(V', C') = (G(V, C), F(V, C))$. -/
def odeWronskian (fC fV gC gV : ℝ) : ℝ :=
  fC * gV - fV * gC

/-- Defining equation of `odeWronskian`. -/
theorem odeWronskian_def (fC fV gC gV : ℝ) :
    odeWronskian fC fV gC gV = fC * gV - fV * gC := rfl

/-- Squared linearization discriminant $R^2 = (F_C - G_V)^2 + 4 F_V G_C$ at an equilibrium of a
planar autonomous system $(V', C') = (G(V, C), F(V, C))$. -/
def odeDiscriminantSq (fC fV gC gV : ℝ) : ℝ :=
  (fC - gV) ^ 2 + 4 * fV * gC

/-- Defining equation of `odeDiscriminantSq`. -/
theorem odeDiscriminantSq_def (fC fV gC gV : ℝ) :
    odeDiscriminantSq fC fV gC gV = (fC - gV) ^ 2 + 4 * fV * gC := rfl

/-- Primary characteristic slope $L_1 = \frac{F_C - G_V - R}{2 G_C}$ at an equilibrium of a planar
autonomous system with Jacobian entries $(F_C, F_V, G_C, G_V)$ and discriminant root $R$. -/
def odePrimarySlope (fC gC gV R : ℝ) : ℝ :=
  (fC - gV - R) / (2 * gC)

/-- Defining equation of `odePrimarySlope`. -/
theorem odePrimarySlope_def (fC gC gV R : ℝ) :
    odePrimarySlope fC gC gV R = (fC - gV - R) / (2 * gC) := rfl

/-- Secondary characteristic slope $L_2 = \frac{F_C - G_V + R}{2 G_C}$ at an equilibrium of a planar
autonomous system with Jacobian entries $(F_C, F_V, G_C, G_V)$ and discriminant root $R$. -/
def odeSecondarySlope (fC gC gV R : ℝ) : ℝ :=
  (fC - gV + R) / (2 * gC)

/-- Defining equation of `odeSecondarySlope`. -/
theorem odeSecondarySlope_def (fC gC gV R : ℝ) :
    odeSecondarySlope fC gC gV R = (fC - gV + R) / (2 * gC) := rfl

/-- Primary characteristic exponent $E_1 = \frac{F_C + G_V - R}{2 G_C}$ associated to the primary
node direction at an equilibrium of a planar autonomous system. -/
def odePrimaryExp (fC gC gV R : ℝ) : ℝ :=
  (fC + gV - R) / (2 * gC)

/-- Defining equation of `odePrimaryExp`. -/
theorem odePrimaryExp_def (fC gC gV R : ℝ) :
    odePrimaryExp fC gC gV R = (fC + gV - R) / (2 * gC) := rfl

/-- Secondary characteristic exponent $E_2 = \frac{F_C + G_V + R}{2 G_C}$ associated to the
secondary node direction at an equilibrium of a planar autonomous system. -/
def odeSecondaryExp (fC gC gV R : ℝ) : ℝ :=
  (fC + gV + R) / (2 * gC)

/-- Defining equation of `odeSecondaryExp`. -/
theorem odeSecondaryExp_def (fC gC gV R : ℝ) :
    odeSecondaryExp fC gC gV R = (fC + gV + R) / (2 * gC) := rfl

/-- Trace-determinant form of the planar linearization discriminant:
$R^2 = (F_C + G_V)^2 - 4 W$. -/
theorem odeDiscriminantSq_eq_add_sq_sub_four_mul_odeWronskian (fC fV gC gV : ℝ) :
    odeDiscriminantSq fC fV gC gV = (fC + gV) ^ 2 - 4 * odeWronskian fC fV gC gV := by
  rw [odeDiscriminantSq_def, odeWronskian_def]
  ring

/-- Primary exponent dominance $|E_1| < |E_2|$ whenever $G_C \ne 0$, $F_C + G_V > 0$, and
$R > 0$. -/
theorem abs_odePrimaryExp_lt_abs_odeSecondaryExp {fC gC gV R : ℝ}
    (hgC : gC ≠ 0) (hsum : 0 < fC + gV) (hR : 0 < R) :
    |odePrimaryExp fC gC gV R| < |odeSecondaryExp fC gC gV R| := by
  rw [odePrimaryExp_def, odeSecondaryExp_def, abs_div, abs_div]
  have hden : 0 < |2 * gC| := abs_pos.mpr (mul_ne_zero two_ne_zero hgC)
  refine div_lt_div_of_pos_right ?_ hden
  rw [abs_of_pos (by linarith : 0 < fC + gV + R), abs_lt]
  constructor <;> linarith

/-- Strict ordering $L_1 < L_2$ of the primary and secondary characteristic slopes whenever
$G_C > 0$ and $R > 0$. -/
theorem odePrimarySlope_lt_odeSecondarySlope {fC gC gV R : ℝ}
    (hgC : 0 < gC) (hR : 0 < R) :
    odePrimarySlope fC gC gV R < odeSecondarySlope fC gC gV R := by
  rw [odePrimarySlope_def, odeSecondarySlope_def]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- When $G_C \ne 0$ and $R^2 = (F_C - G_V)^2 + 4 F_V G_C$, the primary slope $L_1$ solves the
characteristic slope quadratic $F_V + F_C L = L (G_V + G_C L)$. -/
theorem odeSlope_quadratic_root_primary {fC fV gC gV R : ℝ}
    (hgC : gC ≠ 0) (hR : R ^ 2 = odeDiscriminantSq fC fV gC gV) :
    fV + fC * odePrimarySlope fC gC gV R =
      odePrimarySlope fC gC gV R * (gV + gC * odePrimarySlope fC gC gV R) := by
  rw [odePrimarySlope_def]
  rw [odeDiscriminantSq_def] at hR
  field_simp [hgC]
  linear_combination -hR

/-- When $G_C \ne 0$ and $R^2 = (F_C - G_V)^2 + 4 F_V G_C$, the secondary slope $L_2$ solves the
characteristic slope quadratic $F_V + F_C L = L (G_V + G_C L)$. -/
theorem odeSlope_quadratic_root_secondary {fC fV gC gV R : ℝ}
    (hgC : gC ≠ 0) (hR : R ^ 2 = odeDiscriminantSq fC fV gC gV) :
    fV + fC * odeSecondarySlope fC gC gV R =
      odeSecondarySlope fC gC gV R * (gV + gC * odeSecondarySlope fC gC gV R) := by
  rw [odeSecondarySlope_def]
  rw [odeDiscriminantSq_def] at hR
  field_simp [hgC]
  linear_combination -hR

/-- Characteristic eigenvalue identity along the primary slope: for $G_C \ne 0$,
$G_V + G_C L_1 = \frac{F_C + G_V - R}{2}$. -/
theorem odePrimaryCharRatio {fC gC gV R : ℝ} (hgC : gC ≠ 0) :
    gV + gC * odePrimarySlope fC gC gV R = (fC + gV - R) / 2 := by
  rw [odePrimarySlope_def]
  field_simp [hgC]
  ring

/-- Characteristic eigenvalue identity along the secondary slope: for $G_C \ne 0$,
$G_V + G_C L_2 = \frac{F_C + G_V + R}{2}$. -/
theorem odeSecondaryCharRatio {fC gC gV R : ℝ} (hgC : gC ≠ 0) :
    gV + gC * odeSecondarySlope fC gC gV R = (fC + gV + R) / 2 := by
  rw [odeSecondarySlope_def]
  field_simp [hgC]
  ring

end PlanarODELinearization

section SelfSimilarShocks

/-- Post-shock reduced velocity
$V_+^{\mathrm{RH}}(\gamma, V_-, C_-) = \frac{\gamma - 1}{\gamma + 1}(1 + V_-) +
\frac{2 C_-^2}{(\gamma + 1)(1 + V_-)} - 1$ determined by the self-similar Rankine–Hugoniot
relations for an ideal polytropic gas with adiabatic index $\gamma$. -/
def rhPostV (γ vMinus cMinus : ℝ) : ℝ :=
  (γ - 1) / (γ + 1) * (1 + vMinus) + 2 * cMinus ^ 2 / ((γ + 1) * (1 + vMinus)) - 1

/-- Defining equation of `rhPostV`. -/
theorem rhPostV_def (γ vMinus cMinus : ℝ) :
    rhPostV γ vMinus cMinus =
      (γ - 1) / (γ + 1) * (1 + vMinus) + 2 * cMinus ^ 2 / ((γ + 1) * (1 + vMinus)) - 1 := rfl

/-- Evenness of `rhPostV` in the pre-shock reduced sound speed $C_-$. -/
@[simp, grind =]
theorem rhPostV_neg_right (γ vMinus cMinus : ℝ) :
    rhPostV γ vMinus (-cMinus) = rhPostV γ vMinus cMinus := by
  rw [rhPostV_def, rhPostV_def, neg_sq]

/-- Squared post-shock reduced sound speed
$(C_+^{\mathrm{RH}})^2(\gamma, V_-, C_-, V_+) = C_-^2 +
\frac{\gamma - 1}{2}\big((1 + V_-)^2 - (1 + V_+)^2\big)$ determined by the self-similar
Rankine–Hugoniot energy relation. -/
def rhPostCSq (γ vMinus cMinus vPlus : ℝ) : ℝ :=
  cMinus ^ 2 + (γ - 1) / 2 * ((1 + vMinus) ^ 2 - (1 + vPlus) ^ 2)

/-- Defining equation of `rhPostCSq`. -/
theorem rhPostCSq_def (γ vMinus cMinus vPlus : ℝ) :
    rhPostCSq γ vMinus cMinus vPlus =
      cMinus ^ 2 + (γ - 1) / 2 * ((1 + vMinus) ^ 2 - (1 + vPlus) ^ 2) := rfl

/-- Evenness of `rhPostCSq` in the pre-shock reduced sound speed $C_-$. -/
@[simp, grind =]
theorem rhPostCSq_neg_cMinus (γ vMinus cMinus vPlus : ℝ) :
    rhPostCSq γ vMinus (-cMinus) vPlus = rhPostCSq γ vMinus cMinus vPlus := by
  rw [rhPostCSq_def, rhPostCSq_def, neg_sq]

/-- The self-similar Rankine–Hugoniot jump relations connecting pre-shock reduced state
$(V_-, C_-, R_-)$ to post-shock reduced state $(V_+, C_+, R_+)$ for adiabatic index $\gamma$:
1. $1 + V_+ = \frac{\gamma - 1}{\gamma + 1}(1 + V_-) + \frac{2 C_-^2}{(\gamma + 1)(1 + V_-)}$;
2. $C_+^2 = C_-^2 + \frac{\gamma - 1}{2}\big((1 + V_-)^2 - (1 + V_+)^2\big)$;
3. $R_+ (1 + V_+) = R_- (1 + V_-)$. -/
def IsRankineHugoniotJump (γ vMinus cMinus rMinus vPlus cPlus rPlus : ℝ) : Prop :=
  1 + vPlus = (γ - 1) / (γ + 1) * (1 + vMinus) +
      2 * cMinus ^ 2 / ((γ + 1) * (1 + vMinus)) ∧
    cPlus ^ 2 = cMinus ^ 2 + (γ - 1) / 2 * ((1 + vMinus) ^ 2 - (1 + vPlus) ^ 2) ∧
    rPlus * (1 + vPlus) = rMinus * (1 + vMinus)

/-- Defining equation of `IsRankineHugoniotJump`. -/
theorem isRankineHugoniotJump_def (γ vMinus cMinus rMinus vPlus cPlus rPlus : ℝ) :
    IsRankineHugoniotJump γ vMinus cMinus rMinus vPlus cPlus rPlus =
      (1 + vPlus = (γ - 1) / (γ + 1) * (1 + vMinus) +
          2 * cMinus ^ 2 / ((γ + 1) * (1 + vMinus)) ∧
        cPlus ^ 2 = cMinus ^ 2 + (γ - 1) / 2 * ((1 + vMinus) ^ 2 - (1 + vPlus) ^ 2) ∧
        rPlus * (1 + vPlus) = rMinus * (1 + vMinus)) := rfl

/-- Characterization of `IsRankineHugoniotJump` by its three algebraic jump equations. -/
@[simp, grind =]
theorem isRankineHugoniotJump_iff (γ vMinus cMinus rMinus vPlus cPlus rPlus : ℝ) :
    IsRankineHugoniotJump γ vMinus cMinus rMinus vPlus cPlus rPlus ↔
      1 + vPlus = (γ - 1) / (γ + 1) * (1 + vMinus) +
          2 * cMinus ^ 2 / ((γ + 1) * (1 + vMinus)) ∧
        cPlus ^ 2 = cMinus ^ 2 + (γ - 1) / 2 * ((1 + vMinus) ^ 2 - (1 + vPlus) ^ 2) ∧
        rPlus * (1 + vPlus) = rMinus * (1 + vMinus) := Iff.rfl

/-- Characterization of `IsRankineHugoniotJump` in terms of `rhPostV` and `rhPostCSq`. -/
theorem isRankineHugoniotJump_iff_rhPost (γ vMinus cMinus rMinus vPlus cPlus rPlus : ℝ) :
    IsRankineHugoniotJump γ vMinus cMinus rMinus vPlus cPlus rPlus ↔
      vPlus = rhPostV γ vMinus cMinus ∧
        cPlus ^ 2 = rhPostCSq γ vMinus cMinus vPlus ∧
        rPlus * (1 + vPlus) = rMinus * (1 + vMinus) := by
  rw [isRankineHugoniotJump_iff, rhPostV_def, rhPostCSq_def]
  constructor <;> rintro ⟨hV, hC, hR⟩ <;> exact ⟨by linarith, hC, hR⟩

/-- Lax entropy admissibility condition for a converging self-similar 1-shock (for $x < 0$,
$C > 0$): the pre-shock state lies strictly below the upper sonic line $\mathcal{L}_+$
($C_- < 1 + V_-$) and the post-shock state lies strictly above $\mathcal{L}_+$ ($1 + V_+ < C_+$). -/
def IsLaxOneShock (vMinus cMinus vPlus cPlus : ℝ) : Prop :=
  cMinus < 1 + vMinus ∧ 1 + vPlus < cPlus

/-- Defining equation of `IsLaxOneShock`. -/
theorem isLaxOneShock_def (vMinus cMinus vPlus cPlus : ℝ) :
    IsLaxOneShock vMinus cMinus vPlus cPlus =
      (cMinus < 1 + vMinus ∧ 1 + vPlus < cPlus) := rfl

/-- Characterization of `IsLaxOneShock` as $C_- < 1 + V_-$ and $1 + V_+ < C_+$. -/
@[simp, grind =]
theorem isLaxOneShock_iff (vMinus cMinus vPlus cPlus : ℝ) :
    IsLaxOneShock vMinus cMinus vPlus cPlus ↔
      cMinus < 1 + vMinus ∧ 1 + vPlus < cPlus := Iff.rfl

/-- Lax entropy admissibility condition for an outgoing self-similar 3-shock (for $x > 0$,
$C < 0$): the pre-shock state lies strictly above the lower sonic line $\mathcal{L}_-$
($-(1 + V_-) < C_-$) and the post-shock state lies strictly below $\mathcal{L}_-$
($C_+ < -(1 + V_+)$). -/
def IsLaxThreeShock (vMinus cMinus vPlus cPlus : ℝ) : Prop :=
  -(1 + vMinus) < cMinus ∧ cPlus < -(1 + vPlus)

/-- Defining equation of `IsLaxThreeShock`. -/
theorem isLaxThreeShock_def (vMinus cMinus vPlus cPlus : ℝ) :
    IsLaxThreeShock vMinus cMinus vPlus cPlus =
      (-(1 + vMinus) < cMinus ∧ cPlus < -(1 + vPlus)) := rfl

/-- Characterization of `IsLaxThreeShock` as $-(1 + V_-) < C_-$ and $C_+ < -(1 + V_+)$. -/
@[simp, grind =]
theorem isLaxThreeShock_iff (vMinus cMinus vPlus cPlus : ℝ) :
    IsLaxThreeShock vMinus cMinus vPlus cPlus ↔
      -(1 + vMinus) < cMinus ∧ cPlus < -(1 + vPlus) := Iff.rfl

/-- Non-vacuity witness on $\mathbb{R}$ for `IsRankineHugoniotJump`: a nontrivial strong shock with
$\gamma = 2$ from $(V_-, C_-, R_-) = (0, 0, 1)$ to $(V_+, C_+, R_+) = (-2/3, 2/3, 3)$. -/
theorem exists_isRankineHugoniotJump :
    ∃ γ vMinus cMinus rMinus vPlus cPlus rPlus : ℝ,
      IsRankineHugoniotJump γ vMinus cMinus rMinus vPlus cPlus rPlus :=
  ⟨2, 0, 0, 1, -2 / 3, 2 / 3, 3, by rw [isRankineHugoniotJump_iff]; norm_num⟩

/-- Non-tautology witness on $\mathbb{R}$ for `IsRankineHugoniotJump`. -/
theorem exists_not_isRankineHugoniotJump :
    ∃ γ vMinus cMinus rMinus vPlus cPlus rPlus : ℝ,
      ¬ IsRankineHugoniotJump γ vMinus cMinus rMinus vPlus cPlus rPlus :=
  ⟨2, 0, 0, 1, 0, 0, 1, by rw [isRankineHugoniotJump_iff]; norm_num⟩

/-- Non-vacuity witness on $\mathbb{R}$ for `IsLaxOneShock`. -/
theorem exists_isLaxOneShock :
    ∃ vMinus cMinus vPlus cPlus : ℝ, IsLaxOneShock vMinus cMinus vPlus cPlus :=
  ⟨0, 0, -2 / 3, 2 / 3, by rw [isLaxOneShock_iff]; norm_num⟩

/-- Non-tautology witness on $\mathbb{R}$ for `IsLaxOneShock`. -/
theorem exists_not_isLaxOneShock :
    ∃ vMinus cMinus vPlus cPlus : ℝ, ¬ IsLaxOneShock vMinus cMinus vPlus cPlus :=
  ⟨0, 2, 0, 0, by rw [isLaxOneShock_iff]; norm_num⟩

/-- Non-vacuity witness on $\mathbb{R}$ for `IsLaxThreeShock`. -/
theorem exists_isLaxThreeShock :
    ∃ vMinus cMinus vPlus cPlus : ℝ, IsLaxThreeShock vMinus cMinus vPlus cPlus :=
  ⟨0, 0, 0, -2, by rw [isLaxThreeShock_iff]; norm_num⟩

/-- Non-tautology witness on $\mathbb{R}$ for `IsLaxThreeShock`. -/
theorem exists_not_isLaxThreeShock :
    ∃ vMinus cMinus vPlus cPlus : ℝ, ¬ IsLaxThreeShock vMinus cMinus vPlus cPlus :=
  ⟨0, -2, 0, 0, by rw [isLaxThreeShock_iff]; norm_num⟩

/-- Rational formula for the shifted post-shock velocity:
$1 + V_+^{\mathrm{RH}} = \frac{(\gamma - 1)(1 + V_-)^2 + 2 C_-^2}{(\gamma + 1)(1 + V_-)}$
whenever $\gamma + 1 \ne 0$ and $1 + V_- \ne 0$. -/
theorem one_add_rhPostV_eq {γ vMinus cMinus : ℝ}
    (hγ : γ + 1 ≠ 0) (hV : 1 + vMinus ≠ 0) :
    1 + rhPostV γ vMinus cMinus =
      ((γ - 1) * (1 + vMinus) ^ 2 + 2 * cMinus ^ 2) / ((γ + 1) * (1 + vMinus)) := by
  rw [rhPostV_def]
  field_simp [hγ, hV]
  ring

/-- Whenever $\gamma > 1$ and $1 + V_- > 0$, the shifted post-shock velocity $1 + V_+^{\mathrm{RH}}$
is strictly positive. -/
theorem one_add_rhPostV_pos {γ vMinus cMinus : ℝ}
    (hγ : 1 < γ) (hV : 0 < 1 + vMinus) :
    0 < 1 + rhPostV γ vMinus cMinus := by
  have hγ_add : 0 < γ + 1 := by linarith
  have hγ_sub : 0 < γ - 1 := sub_pos.mpr hγ
  rw [one_add_rhPostV_eq hγ_add.ne' hV.ne']
  positivity

/-- Velocity jump identity expressing $V_- - V_+^{\mathrm{RH}}$ in terms of the sonic polynomial
$(1 + V_-)^2 - C_-^2$:
$V_- - V_+^{\mathrm{RH}} = \frac{2((1 + V_-)^2 - C_-^2)}{(\gamma + 1)(1 + V_-)}$. -/
theorem sub_rhPostV_eq {γ vMinus cMinus : ℝ}
    (hγ : γ + 1 ≠ 0) (hV : 1 + vMinus ≠ 0) :
    vMinus - rhPostV γ vMinus cMinus =
      2 * ((1 + vMinus) ^ 2 - cMinus ^ 2) / ((γ + 1) * (1 + vMinus)) := by
  rw [rhPostV_def]
  field_simp [hγ, hV]
  ring

/-- Sonic-gap factorization for the post-shock state:
$(C_+^{\mathrm{RH}})^2 - (1 + V_+^{\mathrm{RH}})^2 =
\frac{((1 + V_-)^2 - C_-^2)(1 + V_+^{\mathrm{RH}})}{1 + V_-}$
whenever $\gamma + 1 \ne 0$ and $1 + V_- \ne 0$. -/
theorem rhPostCSq_sub_sq_one_add_rhPostV {γ vMinus cMinus : ℝ}
    (hγ : γ + 1 ≠ 0) (hV : 1 + vMinus ≠ 0) :
    rhPostCSq γ vMinus cMinus (rhPostV γ vMinus cMinus) -
        (1 + rhPostV γ vMinus cMinus) ^ 2 =
      ((1 + vMinus) ^ 2 - cMinus ^ 2) * (1 + rhPostV γ vMinus cMinus) / (1 + vMinus) := by
  rw [rhPostCSq_def, rhPostV_def]
  field_simp [hγ, hV]
  ring

/-- Post-shock reduced velocity from the quiescent pre-shock state $(V_-, C_-) = (0, 0)$:
$V_+^{\mathrm{RH}}(\gamma, 0, 0) = -\frac{2}{\gamma + 1}$ for $\gamma + 1 \ne 0$. -/
theorem rhPostV_zero_zero {γ : ℝ} (hγ : γ + 1 ≠ 0) :
    rhPostV γ 0 0 = -2 / (γ + 1) := by
  rw [rhPostV_def]
  field_simp [hγ]
  ring

/-- Squared post-shock reduced sound speed from the quiescent pre-shock state $(V_-, C_-) = (0, 0)$:
$(C_+^{\mathrm{RH}})^2(\gamma, 0, 0, V_+^{\mathrm{RH}}(\gamma, 0, 0)) =
\frac{2\gamma(\gamma - 1)}{(\gamma + 1)^2}$ for $\gamma + 1 \ne 0$. -/
theorem rhPostCSq_zero_zero {γ : ℝ} (hγ : γ + 1 ≠ 0) :
    rhPostCSq γ 0 0 (rhPostV γ 0 0) = 2 * γ * (γ - 1) / (γ + 1) ^ 2 := by
  rw [rhPostV_zero_zero hγ, rhPostCSq_def]
  field_simp [hγ]
  ring

/-- Curve identity for the quiescent post-shock state:
$(C_+^{\mathrm{RH}})^2(\gamma, 0, 0, V_+^{\mathrm{RH}}(\gamma, 0, 0)) =
(1 + V_+^{\mathrm{RH}}(\gamma, 0, 0))(2 + V_+^{\mathrm{RH}}(\gamma, 0, 0))$
for $\gamma + 1 \ne 0$. -/
theorem rhPostCSq_zero_zero_eq_one_add_mul_two_add {γ : ℝ} (hγ : γ + 1 ≠ 0) :
    rhPostCSq γ 0 0 (rhPostV γ 0 0) =
      (1 + rhPostV γ 0 0) * (2 + rhPostV γ 0 0) := by
  rw [rhPostCSq_zero_zero hγ, rhPostV_zero_zero hγ]
  field_simp [hγ]
  ring

/-- For $\gamma > 1$, the Guderley post-shock state
$(V_+, C_+, R_+) = \bigl(-\frac{2}{\gamma + 1}, \frac{\sqrt{2\gamma(\gamma - 1)}}{\gamma + 1},
\frac{\gamma + 1}{\gamma - 1} R_-\bigr)$ satisfies the self-similar Rankine–Hugoniot jump
relations from the quiescent pre-shock state $(0, 0, R_-)$. -/
theorem isRankineHugoniotJump_quiescent {γ rMinus : ℝ} (hγ : 1 < γ) :
    IsRankineHugoniotJump γ 0 0 rMinus (-2 / (γ + 1))
      (Real.sqrt (2 * γ * (γ - 1)) / (γ + 1)) ((γ + 1) / (γ - 1) * rMinus) := by
  have hγ_add : γ + 1 ≠ 0 := by linarith
  have hγ_sub : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have h_rad : 0 ≤ 2 * γ * (γ - 1) := by
    have : 0 < γ - 1 := sub_pos.mpr hγ
    positivity
  rw [isRankineHugoniotJump_iff_rhPost, rhPostV_zero_zero hγ_add]
  refine ⟨rfl, ?_, ?_⟩
  · rw [← rhPostV_zero_zero hγ_add, rhPostCSq_zero_zero hγ_add, div_pow, Real.sq_sqrt h_rad]
  · field_simp [hγ_add, hγ_sub]
    ring

/-- For $\gamma > 1$, the converging shock jump from the quiescent state $(0, 0)$ to the Guderley
post-shock state $\bigl(-\frac{2}{\gamma + 1}, \frac{\sqrt{2\gamma(\gamma - 1)}}{\gamma + 1}\bigr)$
satisfies the Lax 1-shock entropy condition. -/
theorem isLaxOneShock_quiescent {γ : ℝ} (hγ : 1 < γ) :
    IsLaxOneShock 0 0 (-2 / (γ + 1)) (Real.sqrt (2 * γ * (γ - 1)) / (γ + 1)) := by
  rw [isLaxOneShock_iff]
  refine ⟨by norm_num, ?_⟩
  have hγ_add : 0 < γ + 1 := by linarith
  have h_lhs : 1 + -2 / (γ + 1) = (γ - 1) / (γ + 1) := by
    field_simp [hγ_add.ne']
    ring
  rw [h_lhs]
  refine div_lt_div_of_pos_right ?_ hγ_add
  exact Real.lt_sqrt_of_sq_lt (by nlinarith)

/-- On the upper sonic critical line $\mathcal{L}_+ = \{C = 1 + V\}$, the Rankine–Hugoniot
post-shock velocity fixes $V$ for all $\gamma + 1 \ne 0$. -/
theorem rhPostV_on_upperCritLine {γ V : ℝ} (hγ : γ + 1 ≠ 0) :
    rhPostV γ V (1 + V) = V := by
  rw [rhPostV_def]
  by_cases hV : 1 + V = 0
  · rw [hV]
    have hV' : V = -1 := by linarith
    rw [hV']
    ring
  · field_simp [hγ, hV]
    ring

/-- On the lower sonic critical line $\mathcal{L}_- = \{C = -(1 + V)\}$, the Rankine–Hugoniot
post-shock velocity fixes $V$ for all $\gamma + 1 \ne 0$. -/
theorem rhPostV_on_lowerCritLine {γ V : ℝ} (hγ : γ + 1 ≠ 0) :
    rhPostV γ V (-(1 + V)) = V := by
  rw [rhPostV_neg_right, rhPostV_on_upperCritLine hγ]

/-- On the upper sonic critical line $\mathcal{L}_+ = \{C = 1 + V\}$, the squared Rankine–Hugoniot
post-shock sound speed equals $(1 + V)^2$ for all $\gamma + 1 \ne 0$. -/
theorem rhPostCSq_on_upperCritLine {γ V : ℝ} (hγ : γ + 1 ≠ 0) :
    rhPostCSq γ V (1 + V) (rhPostV γ V (1 + V)) = (1 + V) ^ 2 := by
  rw [rhPostV_on_upperCritLine hγ, rhPostCSq_def]
  ring

/-- On the lower sonic critical line $\mathcal{L}_- = \{C = -(1 + V)\}$, the squared
Rankine–Hugoniot post-shock sound speed equals $(1 + V)^2$ for all $\gamma + 1 \ne 0$. -/
theorem rhPostCSq_on_lowerCritLine {γ V : ℝ} (hγ : γ + 1 ≠ 0) :
    rhPostCSq γ V (-(1 + V)) (rhPostV γ V (-(1 + V))) = (1 + V) ^ 2 := by
  rw [rhPostV_on_lowerCritLine hγ, rhPostCSq_def]
  ring

end SelfSimilarShocks

end CompressibleEuler
