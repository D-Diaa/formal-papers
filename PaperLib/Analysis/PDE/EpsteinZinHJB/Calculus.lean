/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.EpsteinZinHJB.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity

/-!
# Epstein–Zin Hamiltonian Calculus, Legendre Duality, and Barrier Regularity

Differentiability, partial derivatives, strict convexity in momentum $p$, Legendre duality
relating $H$ and $\mathcal{F}$, monotonicity and concavity or convexity in value $v$ according to
whether $\theta > 1$ or $0 < \theta < 1$, coercivity bounds, and smoothness, concavity, and
exact barrier identities for $\check{\mathsf{u}}$ and $\check{\mathsf{v}}$.

## Main declarations

* **Exponents and signs**:
  `EpsteinZin.EpsteinZinPreference.IsAdmissible.zero_lt_one_sub_gamma_psi_iff`,
  `EpsteinZin.EpsteinZinPreference.IsAdmissible.one_sub_gamma_psi_lt_zero_iff`,
  `EpsteinZin.EpsteinZinPreference.IsAdmissible.one_sub_gamma_psi_eq_zero_iff`.
* **Hamiltonian extrema and duality**: `EpsteinZin.EpsteinZinPreference.pMin_pos`,
  `EpsteinZin.EpsteinZinPreference.optimalC_pos`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianMin_neg`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianMin_eq_calF_cbar`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianVal_at_pMin`,
  `EpsteinZin.EpsteinZinPreference.optimalC_at_pMin`,
  `EpsteinZin.EpsteinZinPreference.optimalSaving_at_pMin`,
  `EpsteinZin.EpsteinZinPreference.continuousOn_hamiltonianVal_p`,
  `EpsteinZin.EpsteinZinPreference.strictConvexOn_hamiltonianVal_p`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianMin_le_hamiltonianVal`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianMin_lt_hamiltonianVal_of_ne`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianVal_strictAnti_on_Icc_pMin`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianVal_strictMono_on_Ici_pMin`,
  `EpsteinZin.EpsteinZinPreference.calF_add_le_hamiltonianVal`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianVal_eq_calF_optimalC`.
* **Derivatives and monotonicity**:
  `EpsteinZin.EpsteinZinPreference.hasDerivAt_hamiltonianVal_p`,
  `EpsteinZin.EpsteinZinPreference.hasDerivAt_hamiltonianP_p`,
  `EpsteinZin.EpsteinZinPreference.hasDerivAt_hamiltonianVal_v`,
  `EpsteinZin.EpsteinZinPreference.hasDerivAt_hamiltonianV_v`,
  `EpsteinZin.EpsteinZinPreference.hasDerivAt_hamiltonianV_p`,
  `EpsteinZin.EpsteinZinPreference.hasDerivAt_hamiltonianVal_x`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianP_eq_optimalSaving`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianV_neg_of_one_lt_theta`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianV_pos_of_theta_lt_one`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianVP_neg_of_one_lt_theta`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianVP_pos_of_theta_lt_one`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianVV_neg_of_one_lt_theta`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianVV_pos_of_theta_lt_one`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianVal_anti_v_of_one_le_theta`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianVal_strictMono_v_of_theta_lt_one`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianVal_mono_v_of_theta_lt_one`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianVal_strictMono_y`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianVal_mono_y`,
  `EpsteinZin.EpsteinZinPreference.calF_strictAnti_v_of_one_lt_theta`,
  `EpsteinZin.EpsteinZinPreference.calF_strictMono_v_of_theta_lt_one`,
  `EpsteinZin.EpsteinZinPreference.calF_sub_calF_le_of_le_cbar`,
  `EpsteinZin.EpsteinZinPreference.calF_sub_calF_le_of_le_cbar_early`,
  `EpsteinZin.EpsteinZinPreference.calF_mono_c`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianV_at_pMin`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianVal_linear_lower_bound`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianVal_coercive_bound`.
* **Barrier calculus**: `EpsteinZin.EpsteinZinPreference.checkU_neg`,
  `EpsteinZin.EpsteinZinPreference.checkV_neg`,
  `EpsteinZin.EpsteinZinPreference.checkU_le_checkV`,
  `EpsteinZin.EpsteinZinPreference.checkU_lt_checkV`,
  `EpsteinZin.EpsteinZinPreference.hasDerivAt_checkU`,
  `EpsteinZin.EpsteinZinPreference.hasDerivAt_checkV`,
  `EpsteinZin.EpsteinZinPreference.contDiffOn_checkU`,
  `EpsteinZin.EpsteinZinPreference.contDiffOn_checkV`,
  `EpsteinZin.EpsteinZinPreference.checkU_strictMono`,
  `EpsteinZin.EpsteinZinPreference.checkV_strictMono`,
  `EpsteinZin.EpsteinZinPreference.checkU_strictConcave`,
  `EpsteinZin.EpsteinZinPreference.checkV_strictConcave`,
  `EpsteinZin.EpsteinZinPreference.checkU_bounded`,
  `EpsteinZin.EpsteinZinPreference.checkV_bounded`,
  `EpsteinZin.EpsteinZinPreference.calF_cbar_checkU`,
  `EpsteinZin.EpsteinZinPreference.hamiltonianVal_checkV`.
-/

public section

noncomputable section

open Filter Set Topology

namespace EpsteinZin

namespace EpsteinZinPreference

section UnconditionalCalculus

variable {P : EpsteinZinPreference}

/-- Spatial derivative $\partial_x H(x, y, v, p) = r p$ of `hamiltonianVal`. -/
theorem hasDerivAt_hamiltonianVal_x {x y v p : ℝ} :
    HasDerivAt (fun z ↦ P.hamiltonianVal z y v p) (P.r * p) x := by
  have hfun : (fun z ↦ P.hamiltonianVal z y v p) =
      fun z ↦ (P.r * z + y) * p +
        (P.rho ^ P.psi / (P.psi - 1)) * p ^ (1 - P.psi) *
          ((1 - P.gamma) * v) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) := by
    ext z; exact P.hamiltonianVal_def z y v p
  rw [hfun]
  have h1 := (((hasDerivAt_id x).const_mul P.r).add_const y).mul_const p |>.add_const
    ((P.rho ^ P.psi / (P.psi - 1)) * p ^ (1 - P.psi) *
      ((1 - P.gamma) * v) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)))
  exact h1.congr_deriv (by ring)

/-- Identity $H_p(x, y_j, v, p) = s_j(x, v, p)$. -/
theorem hamiltonianP_eq_optimalSaving (j : Fin 2) (x v p : ℝ) :
    P.hamiltonianP x (P.income j) v p = P.optimalSaving j x v p := by
  rw [P.hamiltonianP_def, P.optimalSaving_def]

/-- Second momentum derivative $\partial_{pp} H(x, y, v, p) = H_{pp}(v, p)$ for $p > 0$. -/
theorem hasDerivAt_hamiltonianP_p {x y v p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun q ↦ P.hamiltonianP x y v q) (P.hamiltonianPP v p) p := by
  have hfun : (fun q ↦ P.hamiltonianP x y v q) =
      fun q ↦ P.r * x + y -
        P.rho ^ P.psi * q ^ (-P.psi) *
          ((1 - P.gamma) * v) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) := by
    ext q; rw [P.hamiltonianP_def, P.optimalC_def]
  rw [hfun, P.hamiltonianPP_def]
  have h1 := (hasDerivAt_const p (P.r * x + y)).sub
    ((((hasDerivAt_id p).rpow_const (p := -P.psi) (Or.inl hp.ne')).const_mul
      (P.rho ^ P.psi)).mul_const (((1 - P.gamma) * v) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma))))
  refine h1.congr_deriv ?_
  dsimp only [id]
  ring

/-- Strict monotonicity of $H(x, y, v, p)$ with respect to income $y$ when $p > 0$. -/
theorem hamiltonianVal_strictMono_y {x y1 y2 v p : ℝ} (hy : y1 < y2) (hp : 0 < p) :
    P.hamiltonianVal x y1 v p < P.hamiltonianVal x y2 v p := by
  rw [P.hamiltonianVal_def, P.hamiltonianVal_def]
  nlinarith

/-- Monotonicity of $H(x, y, v, p)$ with respect to income $y$ when $p \ge 0$. -/
theorem hamiltonianVal_mono_y {x y1 y2 v p : ℝ} (hy : y1 ≤ y2) (hp : 0 ≤ p) :
    P.hamiltonianVal x y1 v p ≤ P.hamiltonianVal x y2 v p := by
  rw [P.hamiltonianVal_def, P.hamiltonianVal_def]
  nlinarith

end UnconditionalCalculus

section AdmissibleCalculus

variable {P : EpsteinZinPreference} (hP : P.IsAdmissible)
include hP

private lemma exp_theta_sub_one : P.theta - 1 = (P.gamma - P.psi⁻¹) / (1 - P.gamma) := by
  rw [P.theta_def]
  have hg : 1 - P.gamma ≠ 0 := hP.one_sub_gamma_neg.ne
  field_simp [hg]; ring

private lemma exp_pMin_eq_neg_theta_sub_one :
    (P.psi⁻¹ - P.gamma) / (1 - P.gamma) = -(P.theta - 1) := by
  rw [exp_theta_sub_one hP]; ring

private lemma exp_one_sub_gamma_psi_div :
    (1 - P.gamma * P.psi) / (1 - P.gamma) = P.psi * (1 - P.theta) := by
  rw [P.theta_def]
  have hg : 1 - P.gamma ≠ 0 := hP.one_sub_gamma_neg.ne
  have hp : P.psi ≠ 0 := hP.psi_pos.ne'
  field_simp [hg, hp]; ring

/-- Under admissibility, $1 - \gamma \psi > 0$ holds if and only if $\theta > 1$ (late resolution
of uncertainty). -/
theorem IsAdmissible.zero_lt_one_sub_gamma_psi_iff : 0 < 1 - P.gamma * P.psi ↔ 1 < P.theta := by
  have hg : 1 - P.gamma < 0 := hP.one_sub_gamma_neg
  have hp : 0 < P.psi := hP.psi_pos
  have hid : (1 - P.gamma * P.psi) / (1 - P.gamma) = P.psi * (1 - P.theta) :=
    exp_one_sub_gamma_psi_div hP
  constructor
  · intro h
    have hneg : (1 - P.gamma * P.psi) / (1 - P.gamma) < 0 := div_neg_of_pos_of_neg h hg
    rw [hid] at hneg
    have h1t : 1 - P.theta < 0 := by
      by_contra hge
      push Not at hge
      linarith [mul_nonneg hp.le hge]
    linarith
  · intro h
    have hneg : (1 - P.gamma * P.psi) / (1 - P.gamma) < 0 := by
      rw [hid]; exact mul_neg_of_pos_of_neg hp (sub_neg.mpr h)
    have hmul := mul_pos_of_neg_of_neg hneg hg
    rwa [div_mul_cancel₀ _ hg.ne] at hmul

/-- Under admissibility, $1 - \gamma \psi < 0$ holds if and only if $\theta < 1$ (early resolution
of uncertainty). -/
theorem IsAdmissible.one_sub_gamma_psi_lt_zero_iff : 1 - P.gamma * P.psi < 0 ↔ P.theta < 1 := by
  have hg : 1 - P.gamma < 0 := hP.one_sub_gamma_neg
  have hp : 0 < P.psi := hP.psi_pos
  have hid : (1 - P.gamma * P.psi) / (1 - P.gamma) = P.psi * (1 - P.theta) :=
    exp_one_sub_gamma_psi_div hP
  constructor
  · intro h
    have hpos : 0 < (1 - P.gamma * P.psi) / (1 - P.gamma) := div_pos_of_neg_of_neg h hg
    rw [hid] at hpos
    have h1t : 0 < 1 - P.theta := by
      by_contra hle
      push Not at hle
      linarith [mul_nonpos_of_nonneg_of_nonpos hp.le hle]
    linarith
  · intro h
    have hpos : 0 < (1 - P.gamma * P.psi) / (1 - P.gamma) := by
      rw [hid]; exact mul_pos hp (sub_pos.mpr h)
    have hmul := mul_neg_of_pos_of_neg hpos hg
    rwa [div_mul_cancel₀ _ hg.ne] at hmul

/-- Under admissibility, $1 - \gamma \psi = 0$ holds if and only if $\theta = 1$ (CRRA utility). -/
theorem IsAdmissible.one_sub_gamma_psi_eq_zero_iff : 1 - P.gamma * P.psi = 0 ↔ P.theta = 1 := by
  have hg : 1 - P.gamma ≠ 0 := hP.one_sub_gamma_neg.ne
  have hp : P.psi ≠ 0 := hP.psi_pos.ne'
  have hid : (1 - P.gamma * P.psi) / (1 - P.gamma) = P.psi * (1 - P.theta) :=
    exp_one_sub_gamma_psi_div hP
  constructor
  · intro h
    have h0 : P.psi * (1 - P.theta) = 0 := by rw [← hid, h, zero_div]
    rcases mul_eq_zero.mp h0 with hp0 | ht0
    · exact absurd hp0 hp
    · linarith
  · intro h
    have h0 : (1 - P.gamma * P.psi) / (1 - P.gamma) = 0 := by rw [hid, h]; ring
    exact (div_eq_zero_iff.mp h0).resolve_right hg

/-- Positivity of the Hamiltonian minimizer $p_{\min}(x, y, v) > 0$ for $r x + y > 0$ and
$v < 0$. -/
theorem pMin_pos {x y v : ℝ} (hxy : 0 < P.r * x + y) (hv : v < 0) :
    0 < P.pMin x y v := by
  rw [P.pMin_def]
  have hrho : 0 < P.rho := hP.rho_pos
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  positivity

/-- Positivity of optimal consumption $c^*(v, p) > 0$ for $v < 0$ and $p > 0$. -/
theorem optimalC_pos {v p : ℝ} (hv : v < 0) (hp : 0 < p) :
    0 < P.optimalC v p := by
  rw [P.optimalC_def]
  have hrho : 0 < P.rho := hP.rho_pos
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  positivity

/-- Strict negativity of the Hamiltonian minimum $H_{\min}(x, y, v) < 0$ for $r x + y > 0$ and
$v < 0$. -/
theorem hamiltonianMin_neg {x y v : ℝ} (hxy : 0 < P.r * x + y) (hv : v < 0) :
    P.hamiltonianMin x y v < 0 := by
  rw [P.hamiltonianMin_def]
  have hrho : 0 < P.rho := hP.rho_pos
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  have hden : 1 - P.psi⁻¹ < 0 := hP.one_sub_psi_inv_neg
  have h1 : (P.r * x + y) ^ (1 - P.psi⁻¹) / (1 - P.psi⁻¹) < 0 :=
    div_neg_of_pos_of_neg (Real.rpow_pos_of_pos hxy _) hden
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hrho h1) (Real.rpow_pos_of_pos hgv _)

/-- Identity $H_{\min}(x, y, v) = \mathcal{F}(\bar{c}(x, y), v)$ for $v < 0$. -/
theorem hamiltonianMin_eq_calF_cbar {x y v : ℝ} (hv : v < 0) :
    P.hamiltonianMin x y v = P.calF (P.cbar x y) v := by
  rw [P.hamiltonianMin_def, P.calF_def, P.cbar_def]
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  have hexp : (P.psi⁻¹ - P.gamma) / (1 - P.gamma) = -(P.theta - 1) :=
    exp_pMin_eq_neg_theta_sub_one hP
  rw [hexp, Real.rpow_neg hgv.le]
  ring

/-- Evaluation $H(x, y, v, p_{\min}(x, y, v)) = H_{\min}(x, y, v)$ for $r x + y > 0$ and $v < 0$. -/
theorem hamiltonianVal_at_pMin {x y v : ℝ} (hxy : 0 < P.r * x + y) (hv : v < 0) :
    P.hamiltonianVal x y v (P.pMin x y v) = P.hamiltonianMin x y v := by
  rw [P.hamiltonianVal_def, P.pMin_def, P.hamiltonianMin_def]
  have hrho : 0 < P.rho := hP.rho_pos
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  have hpsi : 0 < P.psi := hP.psi_pos
  have hpsi1 : P.psi < 1 := hP.psi_lt_one
  have hp1 : 0 < (P.r * x + y) ^ (-P.psi⁻¹) := Real.rpow_pos_of_pos hxy _
  set A := P.r * x + y
  set B := (1 - P.gamma) * v
  set α := (P.psi⁻¹ - P.gamma) / (1 - P.gamma)
  have hpow_mul : (P.rho * A ^ (-P.psi⁻¹) * B ^ α) ^ (1 - P.psi) =
      P.rho ^ (1 - P.psi) * A ^ (1 - P.psi⁻¹) * B ^ (α * (1 - P.psi)) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hrho.le hp1.le, ← Real.rpow_mul hxy.le, ← Real.rpow_mul hgv.le]
    have e1 : -P.psi⁻¹ * (1 - P.psi) = 1 - P.psi⁻¹ := by field_simp [hpsi.ne']; ring
    rw [e1]
  have hgv_comb : B ^ (α * (1 - P.psi)) * B ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) = B ^ α := by
    rw [← Real.rpow_add hgv]
    congr 1
    dsimp [α]
    have hg : 1 - P.gamma ≠ 0 := hP.one_sub_gamma_neg.ne
    have hp' : P.psi ≠ 0 := hpsi.ne'
    field_simp [hg, hp']; ring
  have hA_mul : A * A ^ (-P.psi⁻¹) = A ^ (1 - P.psi⁻¹) := by
    nth_rw 1 [← Real.rpow_one A]
    rw [← Real.rpow_add hxy, sub_eq_add_neg]
  have hrho_mul : P.rho ^ P.psi * P.rho ^ (1 - P.psi) = P.rho := by
    rw [← Real.rpow_add hrho, add_sub_cancel, Real.rpow_one]
  calc
    A * (P.rho * A ^ (-P.psi⁻¹) * B ^ α) +
        P.rho ^ P.psi / (P.psi - 1) * (P.rho * A ^ (-P.psi⁻¹) * B ^ α) ^ (1 - P.psi) *
          B ^ ((1 - P.gamma * P.psi) / (1 - P.gamma))
      = P.rho * (A * A ^ (-P.psi⁻¹)) * B ^ α +
          (P.rho ^ P.psi * P.rho ^ (1 - P.psi)) / (P.psi - 1) * A ^ (1 - P.psi⁻¹) *
            (B ^ (α * (1 - P.psi)) * B ^ ((1 - P.gamma * P.psi) / (1 - P.gamma))) := by
          rw [hpow_mul]; ring
    _ = P.rho * A ^ (1 - P.psi⁻¹) * B ^ α +
          P.rho / (P.psi - 1) * A ^ (1 - P.psi⁻¹) * B ^ α := by
          rw [hA_mul, hrho_mul, hgv_comb]
    _ = P.rho * (A ^ (1 - P.psi⁻¹) / (1 - P.psi⁻¹)) * B ^ α := by
          have h1 : 1 - P.psi⁻¹ ≠ 0 := hP.one_sub_psi_inv_neg.ne
          have h2 : P.psi - 1 ≠ 0 := (sub_neg.mpr hpsi1).ne
          have hc : (1 : ℝ) + 1 / (P.psi - 1) = 1 / (1 - P.psi⁻¹) := by
            field_simp [hpsi.ne', h1, h2]; ring
          calc
            P.rho * A ^ (1 - P.psi⁻¹) * B ^ α + P.rho / (P.psi - 1) * A ^ (1 - P.psi⁻¹) * B ^ α
              = P.rho * A ^ (1 - P.psi⁻¹) * B ^ α * (1 + 1 / (P.psi - 1)) := by ring
            _ = P.rho * A ^ (1 - P.psi⁻¹) * B ^ α * (1 / (1 - P.psi⁻¹)) := by rw [hc]
            _ = P.rho * (A ^ (1 - P.psi⁻¹) / (1 - P.psi⁻¹)) * B ^ α := by ring

/-- Optimal consumption at $p_{\min}(x, y, v)$ equals $\bar{c}(x, y) = r x + y$. -/
theorem optimalC_at_pMin {x y v : ℝ} (hxy : 0 < P.r * x + y) (hv : v < 0) :
    P.optimalC v (P.pMin x y v) = P.r * x + y := by
  rw [P.optimalC_def, P.pMin_def]
  have hrho : 0 < P.rho := hP.rho_pos
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  have hpsi : 0 < P.psi := hP.psi_pos
  have hp1 : 0 < (P.r * x + y) ^ (-P.psi⁻¹) := Real.rpow_pos_of_pos hxy _
  set A := P.r * x + y
  set B := (1 - P.gamma) * v
  set α := (P.psi⁻¹ - P.gamma) / (1 - P.gamma)
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hrho.le hp1.le, ← Real.rpow_mul hxy.le, ← Real.rpow_mul hgv.le]
  have hA : A ^ (-P.psi⁻¹ * -P.psi) = A := by
    rw [neg_mul_neg, inv_mul_cancel₀ hpsi.ne', Real.rpow_one]
  have hrho1 : P.rho ^ P.psi * P.rho ^ (-P.psi) = 1 := by
    rw [← Real.rpow_add hrho, add_neg_cancel, Real.rpow_zero]
  have hB : B ^ (α * -P.psi) * B ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) = 1 := by
    rw [← Real.rpow_add hgv]
    convert Real.rpow_zero B using 2
    dsimp [α]
    have hg : 1 - P.gamma ≠ 0 := hP.one_sub_gamma_neg.ne
    have hp' : P.psi ≠ 0 := hpsi.ne'
    field_simp [hg, hp']; ring
  calc
    P.rho ^ P.psi * (P.rho ^ (-P.psi) * A ^ (-P.psi⁻¹ * -P.psi) * B ^ (α * -P.psi)) *
        B ^ ((1 - P.gamma * P.psi) / (1 - P.gamma))
      = (P.rho ^ P.psi * P.rho ^ (-P.psi)) * A ^ (-P.psi⁻¹ * -P.psi) *
          (B ^ (α * -P.psi) * B ^ ((1 - P.gamma * P.psi) / (1 - P.gamma))) := by ring
    _ = 1 * A * 1 := by rw [hrho1, hA, hB]
    _ = A := by ring

/-- Optimal saving vanishes at the Hamiltonian minimizer $p_{\min}$. -/
theorem optimalSaving_at_pMin {j : Fin 2} {x v : ℝ} (hxy : 0 < P.r * x + P.income j)
    (hv : v < 0) :
    P.optimalSaving j x v (P.pMin x (P.income j) v) = 0 := by
  rw [P.optimalSaving_def, P.optimalC_at_pMin hP hxy hv, sub_self]

/-- First momentum derivative $\partial_p H(x, y, v, p) = H_p(x, y, v, p)$ for $p > 0$. -/
theorem hasDerivAt_hamiltonianVal_p {x y v p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun q ↦ P.hamiltonianVal x y v q) (P.hamiltonianP x y v p) p := by
  have hfun : (fun q ↦ P.hamiltonianVal x y v q) =
      fun q ↦ (P.r * x + y) * q +
        (P.rho ^ P.psi / (P.psi - 1)) * q ^ (1 - P.psi) *
          ((1 - P.gamma) * v) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) := by
    ext q; exact P.hamiltonianVal_def x y v q
  rw [hfun, P.hamiltonianP_def, P.optimalC_def]
  have h1 := ((hasDerivAt_id p).const_mul (P.r * x + y)).add
    ((((hasDerivAt_id p).rpow_const (p := 1 - P.psi) (Or.inl hp.ne')).const_mul
      (P.rho ^ P.psi / (P.psi - 1))).mul_const
        (((1 - P.gamma) * v) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma))))
  refine h1.congr_deriv ?_
  dsimp only [id]
  have hpsi1 : P.psi - 1 ≠ 0 := (sub_neg.mpr hP.psi_lt_one).ne
  have hexp : 1 - P.psi - 1 = -P.psi := by ring
  rw [hexp]
  field_simp [hpsi1]
  ring

/-- Strict positivity $H_{pp}(v, p) > 0$ for $v < 0$ and $p > 0$. -/
theorem hamiltonianPP_pos {v p : ℝ} (hv : v < 0) (hp : 0 < p) :
    0 < P.hamiltonianPP v p := by
  rw [P.hamiltonianPP_def]
  have hpsi : 0 < P.psi := hP.psi_pos
  have hrho : 0 < P.rho := hP.rho_pos
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  positivity

/-- Continuity of $p \mapsto H(x, y, v, p)$ on $[0, +\infty)$. -/
theorem continuousOn_hamiltonianVal_p {x y v : ℝ} :
    ContinuousOn (fun p ↦ P.hamiltonianVal x y v p) (Set.Ici 0) := by
  intro p _
  have hfun : (fun q ↦ P.hamiltonianVal x y v q) =
      fun q ↦ (P.r * x + y) * q +
        (P.rho ^ P.psi / (P.psi - 1)) * q ^ (1 - P.psi) *
          ((1 - P.gamma) * v) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) := by
    ext q; exact P.hamiltonianVal_def x y v q
  rw [hfun]
  refine (ContinuousAt.mul continuousAt_const continuousAt_id).add ?_ |>.continuousWithinAt
  refine ContinuousAt.mul (ContinuousAt.mul continuousAt_const ?_) continuousAt_const
  exact (continuous_id.rpow_const fun _ ↦ Or.inr hP.one_sub_psi_pos.le).continuousAt

/-- Strict convexity of $p \mapsto H(x, y, v, p)$ on $[0, +\infty)$ for $v < 0$. -/
theorem strictConvexOn_hamiltonianVal_p {x y v : ℝ} (hv : v < 0) :
    StrictConvexOn ℝ (Set.Ici 0) (fun p ↦ P.hamiltonianVal x y v p) := by
  have hmono : StrictMonoOn (deriv (fun p ↦ P.hamiltonianVal x y v p)) (interior (Set.Ici 0)) := by
    rw [interior_Ici]
    intro p1 hp1 p2 hp2 hlt
    rw [(P.hasDerivAt_hamiltonianVal_p hP hp1).deriv,
      (P.hasDerivAt_hamiltonianVal_p hP hp2).deriv,
      P.hamiltonianP_def, P.hamiltonianP_def, P.optimalC_def, P.optimalC_def]
    have hrho : 0 < P.rho ^ P.psi := Real.rpow_pos_of_pos hP.rho_pos _
    have hgv : 0 < ((1 - P.gamma) * v) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) :=
      Real.rpow_pos_of_pos (hP.one_sub_gamma_mul_pos hv) _
    have hp_lt : p2 ^ (-P.psi) < p1 ^ (-P.psi) := by
      rw [Real.rpow_neg hp2.le, Real.rpow_neg hp1.le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos hp1 _) (Real.rpow_lt_rpow hp1.le hlt hP.psi_pos)
    have hmul : P.rho ^ P.psi * p2 ^ (-P.psi) *
        ((1 - P.gamma) * v) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) <
        P.rho ^ P.psi * p1 ^ (-P.psi) *
          ((1 - P.gamma) * v) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) := by
      nlinarith [mul_pos hrho hgv]
    linarith
  exact hmono.strictConvexOn_of_deriv (convex_Ici 0) (P.continuousOn_hamiltonianVal_p hP)

/-- Strict decrease of $p \mapsto H(x, y, v, p)$ on $[0, p_{\min}(x, y, v)]$. -/
theorem hamiltonianVal_strictAnti_on_Icc_pMin {x y v : ℝ} (hxy : 0 < P.r * x + y) (hv : v < 0) :
    StrictAntiOn (fun p ↦ P.hamiltonianVal x y v p) (Set.Icc 0 (P.pMin x y v)) := by
  have hp0_pos : 0 < P.pMin x y v := P.pMin_pos hP hxy hv
  have hcont : ContinuousOn (fun p ↦ P.hamiltonianVal x y v p) (Set.Icc 0 (P.pMin x y v)) :=
    (P.continuousOn_hamiltonianVal_p hP).mono Set.Icc_subset_Ici_self
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont ?_
  intro p hp
  rw [interior_Icc] at hp
  have hd := P.hasDerivAt_hamiltonianVal_p hP (x := x) (y := y) (v := v) hp.1
  rw [hd.deriv, P.hamiltonianP_def, P.optimalC_def, ← P.optimalC_at_pMin hP hxy hv, P.optimalC_def]
  have hrho : 0 < P.rho ^ P.psi := Real.rpow_pos_of_pos hP.rho_pos _
  have hgv : 0 < ((1 - P.gamma) * v) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) :=
    Real.rpow_pos_of_pos (hP.one_sub_gamma_mul_pos hv) _
  have hp_lt : (P.pMin x y v) ^ (-P.psi) < p ^ (-P.psi) := by
    rw [Real.rpow_neg hp0_pos.le, Real.rpow_neg hp.1.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hp.1 _) (Real.rpow_lt_rpow hp.1.le hp.2 hP.psi_pos)
  nlinarith [mul_pos hrho hgv]

/-- Strict increase of $p \mapsto H(x, y, v, p)$ on $[p_{\min}(x, y, v), +\infty)$. -/
theorem hamiltonianVal_strictMono_on_Ici_pMin {x y v : ℝ} (hxy : 0 < P.r * x + y) (hv : v < 0) :
    StrictMonoOn (fun p ↦ P.hamiltonianVal x y v p) (Set.Ici (P.pMin x y v)) := by
  have hp0_pos : 0 < P.pMin x y v := P.pMin_pos hP hxy hv
  have hcont : ContinuousOn (fun p ↦ P.hamiltonianVal x y v p) (Set.Ici (P.pMin x y v)) :=
    (P.continuousOn_hamiltonianVal_p hP).mono (Set.Ici_subset_Ici.mpr hp0_pos.le)
  refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont ?_
  intro p hp
  rw [interior_Ici] at hp
  have hp_pos : 0 < p := hp0_pos.trans hp
  have hd := P.hasDerivAt_hamiltonianVal_p hP (x := x) (y := y) (v := v) hp_pos
  rw [hd.deriv, P.hamiltonianP_def, P.optimalC_def, ← P.optimalC_at_pMin hP hxy hv, P.optimalC_def]
  have hrho : 0 < P.rho ^ P.psi := Real.rpow_pos_of_pos hP.rho_pos _
  have hgv : 0 < ((1 - P.gamma) * v) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) :=
    Real.rpow_pos_of_pos (hP.one_sub_gamma_mul_pos hv) _
  have hp_lt : p ^ (-P.psi) < (P.pMin x y v) ^ (-P.psi) := by
    rw [Real.rpow_neg hp_pos.le, Real.rpow_neg hp0_pos.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hp0_pos _)
      (Real.rpow_lt_rpow hp0_pos.le hp hP.psi_pos)
  nlinarith [mul_pos hrho hgv]

/-- Strict global minimum $H_{\min}(x, y, v) < H(x, y, v, p)$ for $p \ge 0$ with
$p \ne p_{\min}(x, y, v)$. -/
theorem hamiltonianMin_lt_hamiltonianVal_of_ne {x y v p : ℝ} (hxy : 0 < P.r * x + y) (hv : v < 0)
    (hp : 0 ≤ p) (hne : p ≠ P.pMin x y v) :
    P.hamiltonianMin x y v < P.hamiltonianVal x y v p := by
  have hp0_pos : 0 < P.pMin x y v := P.pMin_pos hP hxy hv
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti := P.hamiltonianVal_strictAnti_on_Icc_pMin hP hxy hv
    have hval := hanti ⟨hp, hlt.le⟩ ⟨hp0_pos.le, le_rfl⟩ hlt
    dsimp only at hval
    rwa [P.hamiltonianVal_at_pMin hP hxy hv] at hval
  · have hmono := P.hamiltonianVal_strictMono_on_Ici_pMin hP hxy hv
    have hval := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt
    dsimp only at hval
    rwa [P.hamiltonianVal_at_pMin hP hxy hv] at hval

/-- Global minimum bound $H_{\min}(x, y, v) \le H(x, y, v, p)$ for all $p \ge 0$. -/
theorem hamiltonianMin_le_hamiltonianVal {x y v p : ℝ} (hxy : 0 < P.r * x + y) (hv : v < 0)
    (hp : 0 ≤ p) :
    P.hamiltonianMin x y v ≤ P.hamiltonianVal x y v p := by
  by_cases hne : p = P.pMin x y v
  · rw [hne, P.hamiltonianVal_at_pMin hP hxy hv]
  · exact (P.hamiltonianMin_lt_hamiltonianVal_of_ne hP hxy hv hp hne).le

/-- Exact Legendre representation $H(x, y, v, p) = \mathcal{F}(c^*(v, p), v) +
(r x + y - c^*(v, p)) p$ for $v < 0$ and $p > 0$. -/
theorem hamiltonianVal_eq_calF_optimalC {x y v p : ℝ} (hv : v < 0) (hp : 0 < p) :
    P.hamiltonianVal x y v p =
      P.calF (P.optimalC v p) v + (P.r * x + y - P.optimalC v p) * p := by
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  have hpsi : 0 < P.psi := hP.psi_pos
  have hpsi1 : P.psi < 1 := hP.psi_lt_one
  have hrho : 0 < P.rho := hP.rho_pos
  set B := (1 - P.gamma) * v
  have hB : 0 < B := hgv
  rw [P.calF_def, P.optimalC_def, P.hamiltonianVal_def]
  have hpow : (P.rho ^ P.psi * p ^ (-P.psi) * B ^ ((1 - P.gamma * P.psi) / (1 - P.gamma))) ^
        (1 - P.psi⁻¹) =
      P.rho ^ (P.psi * (1 - P.psi⁻¹)) * p ^ (-P.psi * (1 - P.psi⁻¹)) *
        B ^ ((1 - P.gamma * P.psi) / (1 - P.gamma) * (1 - P.psi⁻¹)) := by
    have hpos1 : 0 ≤ P.rho ^ P.psi * p ^ (-P.psi) :=
      mul_nonneg (Real.rpow_nonneg hrho.le _) (Real.rpow_nonneg hp.le _)
    have hpos2 : 0 ≤ B ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) :=
      Real.rpow_nonneg hB.le _
    rw [Real.mul_rpow hpos1 hpos2,
      Real.mul_rpow (Real.rpow_nonneg hrho.le _) (Real.rpow_nonneg hp.le _),
      ← Real.rpow_mul hrho.le, ← Real.rpow_mul hp.le, ← Real.rpow_mul hB.le]
  rw [hpow]
  have e_rho : P.psi * (1 - P.psi⁻¹) = P.psi - 1 := by field_simp [hpsi.ne']
  have e_p : -P.psi * (1 - P.psi⁻¹) = 1 - P.psi := by field_simp [hpsi.ne']; ring
  have e_v : (1 - P.gamma * P.psi) / (1 - P.gamma) * (1 - P.psi⁻¹) - (P.theta - 1) =
      (1 - P.gamma * P.psi) / (1 - P.gamma) := by
    rw [P.theta_def]
    have hg : 1 - P.gamma ≠ 0 := hP.one_sub_gamma_neg.ne
    field_simp [hpsi.ne', hg]; ring
  have hrho_e : P.rho * P.rho ^ (P.psi - 1) = P.rho ^ P.psi := by
    nth_rw 1 [← Real.rpow_one P.rho]
    rw [← Real.rpow_add hrho, add_sub_cancel]
  have hden_eq : (1 : ℝ) / (1 - P.psi⁻¹) - 1 = 1 / (P.psi - 1) := by
    have h1 : 1 - P.psi⁻¹ ≠ 0 := hP.one_sub_psi_inv_neg.ne
    have h2 : P.psi - 1 ≠ 0 := (sub_neg.mpr hpsi1).ne
    field_simp [hpsi.ne', h1, h2]; ring
  have hv_div : B ^ ((1 - P.gamma * P.psi) / (1 - P.gamma) * (1 - P.psi⁻¹)) /
      B ^ (P.theta - 1) = B ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) := by
    rw [← Real.rpow_sub hB, e_v]
  have hp_mul : p ^ (-P.psi) * p = p ^ (1 - P.psi) := by
    nth_rw 2 [← Real.rpow_one p]
    rw [← Real.rpow_add hp, neg_add_eq_sub]
  calc
    (P.r * x + y) * p +
        P.rho ^ P.psi / (P.psi - 1) * p ^ (1 - P.psi) *
          B ^ ((1 - P.gamma * P.psi) / (1 - P.gamma))
      = (1 / (1 - P.psi⁻¹) - 1) * P.rho ^ P.psi * p ^ (1 - P.psi) *
          B ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) +
          (P.r * x + y) * p := by rw [hden_eq]; ring
    _ = (1 / (1 - P.psi⁻¹)) * (P.rho * P.rho ^ (P.psi - 1)) * p ^ (1 - P.psi) *
          (B ^ ((1 - P.gamma * P.psi) / (1 - P.gamma) * (1 - P.psi⁻¹)) /
            B ^ (P.theta - 1)) -
          P.rho ^ P.psi * (p ^ (-P.psi) * p) *
            B ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) +
          (P.r * x + y) * p := by rw [hrho_e, hv_div, hp_mul]; ring
    _ = P.rho / (1 - P.psi⁻¹) *
          (P.rho ^ (P.psi * (1 - P.psi⁻¹)) * p ^ (-P.psi * (1 - P.psi⁻¹)) *
            B ^ ((1 - P.gamma * P.psi) / (1 - P.gamma) * (1 - P.psi⁻¹))) /
          B ^ (P.theta - 1) +
          (P.r * x + y -
            P.rho ^ P.psi * p ^ (-P.psi) *
              B ^ ((1 - P.gamma * P.psi) / (1 - P.gamma))) * p := by
          rw [e_rho, e_p]; ring

/-- Fenchel–Young / Legendre inequality $\mathcal{F}(c, v) + (r x + y - c) p \le H(x, y, v, p)$
for all $c > 0$, $v < 0$, and $p \ge 0$. -/
theorem calF_add_le_hamiltonianVal {x y v c p : ℝ} (hc : 0 < c) (hv : v < 0) (hp : 0 ≤ p) :
    P.calF c v + (P.r * x + y - c) * p ≤ P.hamiltonianVal x y v p := by
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  have hpsi : 0 < P.psi := hP.psi_pos
  have hrho : 0 < P.rho := hP.rho_pos
  set B := (1 - P.gamma) * v
  have hB : 0 < B := hgv
  by_cases hp0 : p = 0
  · subst hp0
    have hc_neg : P.calF c v < 0 := by
      rw [P.calF_def]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hrho hP.one_sub_psi_inv_neg)
          (Real.rpow_pos_of_pos hc _))
        (Real.rpow_pos_of_pos hgv _)
    have h0 : P.hamiltonianVal x y v 0 = 0 := by
      rw [P.hamiltonianVal_def, mul_zero, zero_add, Real.zero_rpow hP.one_sub_psi_pos.ne',
        mul_zero, zero_mul]
    linarith
  · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    let g : ℝ → ℝ := fun z ↦ P.calF z v - z * p
    have hg_deriv : ∀ w > (0 : ℝ),
        HasDerivAt g (P.rho * w ^ (-P.psi⁻¹) / B ^ (P.theta - 1) - p) w := by
      intro w hw
      have hg_eq : g = fun z ↦
          (P.rho / (1 - P.psi⁻¹)) * z ^ (1 - P.psi⁻¹) / B ^ (P.theta - 1) - z * p := by
        ext z; dsimp [g, B]; rw [P.calF_def]
      rw [hg_eq]
      have hd := (((((hasDerivAt_id w).rpow_const (p := 1 - P.psi⁻¹)
        (Or.inl hw.ne')).const_mul (P.rho / (1 - P.psi⁻¹))).div_const
          (B ^ (P.theta - 1))).sub ((hasDerivAt_id w).mul_const p))
      refine hd.congr_deriv ?_
      dsimp only [id]
      have h1 : 1 - P.psi⁻¹ ≠ 0 := hP.one_sub_psi_inv_neg.ne
      have h2 : 1 - P.psi⁻¹ - 1 = -P.psi⁻¹ := by ring
      rw [h2]
      calc
        P.rho / (1 - P.psi⁻¹) * (1 * (1 - P.psi⁻¹) * w ^ (-P.psi⁻¹)) / B ^ (P.theta - 1) - 1 * p
          = (P.rho / (1 - P.psi⁻¹) * (1 - P.psi⁻¹)) * w ^ (-P.psi⁻¹) / B ^ (P.theta - 1) - p := by
              ring
        _ = P.rho * w ^ (-P.psi⁻¹) / B ^ (P.theta - 1) - p := by rw [div_mul_cancel₀ _ h1]
    set c0 := P.optimalC v p
    have hc0 : 0 < c0 := P.optimalC_pos hP hv hp_pos
    have hc0_pow : c0 ^ (-P.psi⁻¹) = P.rho⁻¹ * p * B ^ (P.theta - 1) := by
      dsimp [c0]; rw [P.optimalC_def]
      have hpos1 : 0 ≤ P.rho ^ P.psi * p ^ (-P.psi) :=
        mul_nonneg (Real.rpow_nonneg hrho.le _) (Real.rpow_nonneg hp_pos.le _)
      have hpos2 : 0 ≤ B ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) :=
        Real.rpow_nonneg hB.le _
      change (P.rho ^ P.psi * p ^ (-P.psi) * B ^ ((1 - P.gamma * P.psi) / (1 - P.gamma))) ^
          (-P.psi⁻¹) = P.rho⁻¹ * p * B ^ (P.theta - 1)
      rw [Real.mul_rpow hpos1 hpos2,
        Real.mul_rpow (Real.rpow_nonneg hrho.le _) (Real.rpow_nonneg hp_pos.le _),
        ← Real.rpow_mul hrho.le, ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hB.le]
      rw [mul_neg, mul_inv_cancel₀ hpsi.ne', neg_mul_neg, mul_inv_cancel₀ hpsi.ne',
        Real.rpow_neg_one, Real.rpow_one]
      have hexp : (1 - P.gamma * P.psi) / (1 - P.gamma) * -P.psi⁻¹ = P.theta - 1 := by
        rw [exp_one_sub_gamma_psi_div hP]; field_simp [hpsi.ne']; ring
      rw [hexp]
    have hg_c0_deriv : P.rho * c0 ^ (-P.psi⁻¹) / B ^ (P.theta - 1) - p = 0 := by
      have hden_ne : B ^ (P.theta - 1) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
      rw [hc0_pow]; field_simp [hrho.ne', hden_ne]; ring
    have hg_cont : ∀ a b : ℝ, 0 < a → ContinuousOn g (Set.Icc a b) := by
      intro a b ha z hz
      exact (hg_deriv z (ha.trans_le hz.1)).continuousAt.continuousWithinAt
    have hle : g c ≤ g c0 := by
      rcases lt_trichotomy c c0 with hlt | rfl | hgt
      · have hdiff : DifferentiableOn ℝ g (interior (Set.Icc c c0)) := by
          rw [interior_Icc]
          intro z hz
          exact (hg_deriv z (hc.trans hz.1)).differentiableAt.differentiableWithinAt
        have hmono : MonotoneOn g (Set.Icc c c0) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc c c0) (hg_cont c c0 hc) hdiff ?_
          intro z hz
          rw [interior_Icc] at hz
          have hz_pos : 0 < z := hc.trans hz.1
          rw [(hg_deriv z hz_pos).deriv, ← hg_c0_deriv]
          have hpow : c0 ^ (-P.psi⁻¹) ≤ z ^ (-P.psi⁻¹) :=
            Real.rpow_le_rpow_of_nonpos hz_pos hz.2.le (neg_nonpos.mpr (inv_pos.mpr hpsi).le)
          have hden_pos : 0 < B ^ (P.theta - 1) := Real.rpow_pos_of_pos hB _
          have hmul : P.rho * c0 ^ (-P.psi⁻¹) ≤ P.rho * z ^ (-P.psi⁻¹) :=
            mul_le_mul_of_nonneg_left hpow hrho.le
          linarith [div_le_div_of_nonneg_right hmul hden_pos.le]
        exact hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
      · exact le_rfl
      · have hdiff : DifferentiableOn ℝ g (interior (Set.Icc c0 c)) := by
          rw [interior_Icc]
          intro z hz
          exact (hg_deriv z (hc0.trans hz.1)).differentiableAt.differentiableWithinAt
        have hanti : AntitoneOn g (Set.Icc c0 c) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc c0 c) (hg_cont c0 c hc0) hdiff ?_
          intro z hz
          rw [interior_Icc] at hz
          have hz_pos : 0 < z := hc0.trans hz.1
          rw [(hg_deriv z hz_pos).deriv, ← hg_c0_deriv]
          have hpow : z ^ (-P.psi⁻¹) ≤ c0 ^ (-P.psi⁻¹) :=
            Real.rpow_le_rpow_of_nonpos hc0 hz.1.le (neg_nonpos.mpr (inv_pos.mpr hpsi).le)
          have hden_pos : 0 < B ^ (P.theta - 1) := Real.rpow_pos_of_pos hB _
          have hmul : P.rho * z ^ (-P.psi⁻¹) ≤ P.rho * c0 ^ (-P.psi⁻¹) :=
            mul_le_mul_of_nonneg_left hpow hrho.le
          linarith [div_le_div_of_nonneg_right hmul hden_pos.le]
        exact hanti ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le
    have hval := P.hamiltonianVal_eq_calF_optimalC hP (x := x) (y := y) hv hp_pos
    dsimp [g, c0] at hle
    linarith

/-- First derivative $\partial_v H(x, y, v, p) = H_v(v, p)$ for $v < 0$. -/
theorem hasDerivAt_hamiltonianVal_v {x y v p : ℝ} (hv : v < 0) :
    HasDerivAt (fun w ↦ P.hamiltonianVal x y w p) (P.hamiltonianV v p) v := by
  have hfun : (fun w ↦ P.hamiltonianVal x y w p) =
      fun w ↦ (P.r * x + y) * p +
        (P.rho ^ P.psi / (P.psi - 1)) * p ^ (1 - P.psi) *
          ((1 - P.gamma) * w) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) := by
    ext w; exact P.hamiltonianVal_def x y w p
  rw [hfun, P.hamiltonianV_def]
  have hgv : (1 - P.gamma) * v ≠ 0 := (hP.one_sub_gamma_mul_pos hv).ne'
  have h1 := ((((hasDerivAt_id v).const_mul (1 - P.gamma)).rpow_const
    (p := (1 - P.gamma * P.psi) / (1 - P.gamma)) (Or.inl hgv)).const_mul
      ((P.rho ^ P.psi / (P.psi - 1)) * p ^ (1 - P.psi))).const_add ((P.r * x + y) * p)
  refine h1.congr_deriv ?_
  dsimp only [id]
  have hg : 1 - P.gamma ≠ 0 := hP.one_sub_gamma_neg.ne
  have hexp : (1 - P.gamma * P.psi) / (1 - P.gamma) - 1 =
      (P.gamma * (1 - P.psi)) / (1 - P.gamma) := by
    field_simp [hg]; ring
  rw [hexp, mul_one, mul_div_cancel₀ _ hg]
  ring

/-- Second derivative $\partial_{vv} H(x, y, v, p) = H_{vv}(v, p)$ for $v < 0$. -/
theorem hasDerivAt_hamiltonianV_v {v p : ℝ} (hv : v < 0) :
    HasDerivAt (fun w ↦ P.hamiltonianV w p) (P.hamiltonianVV v p) v := by
  have hfun : (fun w ↦ P.hamiltonianV w p) =
      fun w ↦ (P.rho ^ P.psi / (P.psi - 1)) * p ^ (1 - P.psi) * (1 - P.gamma * P.psi) *
        ((1 - P.gamma) * w) ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma)) := by
    ext w; exact P.hamiltonianV_def w p
  rw [hfun, P.hamiltonianVV_def]
  have hgv : (1 - P.gamma) * v ≠ 0 := (hP.one_sub_gamma_mul_pos hv).ne'
  have h1 := (((hasDerivAt_id v).const_mul (1 - P.gamma)).rpow_const
    (p := (P.gamma * (1 - P.psi)) / (1 - P.gamma)) (Or.inl hgv)).const_mul
    ((P.rho ^ P.psi / (P.psi - 1)) * p ^ (1 - P.psi) * (1 - P.gamma * P.psi))
  refine h1.congr_deriv ?_
  dsimp only [id]
  have hg : 1 - P.gamma ≠ 0 := hP.one_sub_gamma_neg.ne
  rw [mul_one, mul_div_cancel₀ _ hg]
  ring

/-- Cross derivative $\partial_p H_v(v, p) = H_{vp}(v, p)$ for $p > 0$. -/
theorem hasDerivAt_hamiltonianV_p {v p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun q ↦ P.hamiltonianV v q) (P.hamiltonianVP v p) p := by
  have hfun : (fun q ↦ P.hamiltonianV v q) =
      fun q ↦ (P.rho ^ P.psi / (P.psi - 1)) * q ^ (1 - P.psi) * (1 - P.gamma * P.psi) *
        ((1 - P.gamma) * v) ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma)) := by
    ext q; exact P.hamiltonianV_def v q
  rw [hfun, P.hamiltonianVP_def]
  have h1 := ((((hasDerivAt_id p).rpow_const (p := 1 - P.psi) (Or.inl hp.ne')).const_mul
    (P.rho ^ P.psi / (P.psi - 1))).mul_const (1 - P.gamma * P.psi)).mul_const
      (((1 - P.gamma) * v) ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma)))
  refine h1.congr_deriv ?_
  dsimp only [id]
  have hpsi1 : P.psi - 1 ≠ 0 := (sub_neg.mpr hP.psi_lt_one).ne
  have hexp : 1 - P.psi - 1 = -P.psi := by ring
  rw [hexp]
  field_simp [hpsi1]
  ring

/-- For $\theta > 1$, $H_v(v, p) < 0$ when $v < 0$ and $p > 0$. -/
theorem hamiltonianV_neg_of_one_lt_theta (hθ : 1 < P.theta) {v p : ℝ} (hv : v < 0)
    (hp : 0 < p) : P.hamiltonianV v p < 0 := by
  rw [P.hamiltonianV_def]
  have hrho : 0 < P.rho := hP.rho_pos
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  have h1 : P.rho ^ P.psi / (P.psi - 1) < 0 :=
    div_neg_of_pos_of_neg (Real.rpow_pos_of_pos hrho _) (sub_neg.mpr hP.psi_lt_one)
  have h2 : 0 < 1 - P.gamma * P.psi := (IsAdmissible.zero_lt_one_sub_gamma_psi_iff hP).mpr hθ
  have h3 : 0 < p ^ (1 - P.psi) := Real.rpow_pos_of_pos hp _
  have h4 : 0 < ((1 - P.gamma) * v) ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma)) :=
    Real.rpow_pos_of_pos hgv _
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 h3) h2) h4

/-- For $\theta < 1$, $H_v(v, p) > 0$ when $v < 0$ and $p > 0$. -/
theorem hamiltonianV_pos_of_theta_lt_one (hθ : P.theta < 1) {v p : ℝ} (hv : v < 0)
    (hp : 0 < p) : 0 < P.hamiltonianV v p := by
  rw [P.hamiltonianV_def]
  have hrho : 0 < P.rho := hP.rho_pos
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  have h1 : P.rho ^ P.psi / (P.psi - 1) < 0 :=
    div_neg_of_pos_of_neg (Real.rpow_pos_of_pos hrho _) (sub_neg.mpr hP.psi_lt_one)
  have h2 : 1 - P.gamma * P.psi < 0 := (IsAdmissible.one_sub_gamma_psi_lt_zero_iff hP).mpr hθ
  have h3 : 0 < p ^ (1 - P.psi) := Real.rpow_pos_of_pos hp _
  have h4 : 0 < ((1 - P.gamma) * v) ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma)) :=
    Real.rpow_pos_of_pos hgv _
  exact mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h1 h3) h2) h4

/-- For $\theta > 1$, $H_{vp}(v, p) < 0$ when $v < 0$ and $p > 0$. -/
theorem hamiltonianVP_neg_of_one_lt_theta (hθ : 1 < P.theta) {v p : ℝ} (hv : v < 0)
    (hp : 0 < p) : P.hamiltonianVP v p < 0 := by
  rw [P.hamiltonianVP_def]
  have hrho : 0 < P.rho := hP.rho_pos
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  have h2 : 0 < 1 - P.gamma * P.psi := (IsAdmissible.zero_lt_one_sub_gamma_psi_iff hP).mpr hθ
  have h3 : 0 < p ^ (-P.psi) := Real.rpow_pos_of_pos hp _
  have h4 : 0 < ((1 - P.gamma) * v) ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma)) :=
    Real.rpow_pos_of_pos hgv _
  linarith [mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hrho P.psi) h3) h2) h4]

/-- For $\theta < 1$, $H_{vp}(v, p) > 0$ when $v < 0$ and $p > 0$. -/
theorem hamiltonianVP_pos_of_theta_lt_one (hθ : P.theta < 1) {v p : ℝ} (hv : v < 0)
    (hp : 0 < p) : 0 < P.hamiltonianVP v p := by
  rw [P.hamiltonianVP_def]
  have hrho : 0 < P.rho := hP.rho_pos
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  have h2 : 1 - P.gamma * P.psi < 0 := (IsAdmissible.one_sub_gamma_psi_lt_zero_iff hP).mpr hθ
  have h3 : 0 < p ^ (-P.psi) := Real.rpow_pos_of_pos hp _
  have h4 : 0 < ((1 - P.gamma) * v) ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma)) :=
    Real.rpow_pos_of_pos hgv _
  have hneg : P.rho ^ P.psi * p ^ (-P.psi) * (1 - P.gamma * P.psi) *
      ((1 - P.gamma) * v) ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma)) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (Real.rpow_pos_of_pos hrho _) h3) h2) h4
  linarith

/-- For $\theta > 1$, $H_{vv}(v, p) < 0$ when $v < 0$ and $p > 0$. -/
theorem hamiltonianVV_neg_of_one_lt_theta (hθ : 1 < P.theta) {v p : ℝ} (hv : v < 0)
    (hp : 0 < p) : P.hamiltonianVV v p < 0 := by
  rw [P.hamiltonianVV_def]
  have hrho : 0 < P.rho := hP.rho_pos
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  have h1 : P.rho ^ P.psi / (P.psi - 1) < 0 :=
    div_neg_of_pos_of_neg (Real.rpow_pos_of_pos hrho _) (sub_neg.mpr hP.psi_lt_one)
  have h2 : 0 < 1 - P.gamma * P.psi := (IsAdmissible.zero_lt_one_sub_gamma_psi_iff hP).mpr hθ
  have h3 : 0 < p ^ (1 - P.psi) := Real.rpow_pos_of_pos hp _
  have h4 : 0 < P.gamma * (1 - P.psi) := mul_pos (by linarith [hP.one_lt_gamma]) hP.one_sub_psi_pos
  have h5 : 0 < ((1 - P.gamma) * v) ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma) - 1) :=
    Real.rpow_pos_of_pos hgv _
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 h3) h2) h4) h5

/-- For $\theta < 1$, $H_{vv}(v, p) > 0$ when $v < 0$ and $p > 0$. -/
theorem hamiltonianVV_pos_of_theta_lt_one (hθ : P.theta < 1) {v p : ℝ} (hv : v < 0)
    (hp : 0 < p) : 0 < P.hamiltonianVV v p := by
  rw [P.hamiltonianVV_def]
  have hrho : 0 < P.rho := hP.rho_pos
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  have h1 : P.rho ^ P.psi / (P.psi - 1) < 0 :=
    div_neg_of_pos_of_neg (Real.rpow_pos_of_pos hrho _) (sub_neg.mpr hP.psi_lt_one)
  have h2 : 1 - P.gamma * P.psi < 0 := (IsAdmissible.one_sub_gamma_psi_lt_zero_iff hP).mpr hθ
  have h3 : 0 < p ^ (1 - P.psi) := Real.rpow_pos_of_pos hp _
  have h4 : 0 < P.gamma * (1 - P.psi) := mul_pos (by linarith [hP.one_lt_gamma]) hP.one_sub_psi_pos
  have h5 : 0 < ((1 - P.gamma) * v) ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma) - 1) :=
    Real.rpow_pos_of_pos hgv _
  exact mul_pos (mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h1 h3) h2) h4) h5

/-- For $\theta \ge 1$, $v \mapsto H(x, y, v, p)$ is antitone on $(-\infty, 0)$ for $p \ge 0$. -/
theorem hamiltonianVal_anti_v_of_one_le_theta (hθ : 1 ≤ P.theta) {x y u v p : ℝ}
    (hu : u ≤ v) (hv : v < 0) (hp : 0 ≤ p) :
    P.hamiltonianVal x y v p ≤ P.hamiltonianVal x y u p := by
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  have hgv_le : (1 - P.gamma) * v ≤ (1 - P.gamma) * u :=
    mul_le_mul_of_nonpos_left hu hP.one_sub_gamma_neg.le
  have hexp : (1 - P.gamma * P.psi) / (1 - P.gamma) ≤ 0 := by
    rw [exp_one_sub_gamma_psi_div hP]
    exact mul_nonpos_of_nonneg_of_nonpos hP.psi_pos.le (sub_nonpos.mpr hθ)
  have hpow : ((1 - P.gamma) * u) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) ≤
      ((1 - P.gamma) * v) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) :=
    Real.rpow_le_rpow_of_nonpos hgv hgv_le hexp
  have hcoeff : P.rho ^ P.psi / (P.psi - 1) * p ^ (1 - P.psi) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hP.rho_pos.le _)
        (sub_nonpos.mpr hP.psi_lt_one.le))
      (Real.rpow_nonneg hp _)
  rw [P.hamiltonianVal_def, P.hamiltonianVal_def]
  linarith [mul_le_mul_of_nonpos_left hpow hcoeff]

/-- For $\theta < 1$, $v \mapsto H(x, y, v, p)$ is strictly monotone on $(-\infty, 0)$ when
$p > 0$. -/
theorem hamiltonianVal_strictMono_v_of_theta_lt_one (hθ : P.theta < 1) {x y u v p : ℝ}
    (hu : u < v) (hv : v < 0) (hp : 0 < p) :
    P.hamiltonianVal x y u p < P.hamiltonianVal x y v p := by
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  have hgv_lt : (1 - P.gamma) * v < (1 - P.gamma) * u :=
    mul_lt_mul_of_neg_left hu hP.one_sub_gamma_neg
  have hexp : 0 < (1 - P.gamma * P.psi) / (1 - P.gamma) := by
    rw [exp_one_sub_gamma_psi_div hP]
    exact mul_pos hP.psi_pos (sub_pos.mpr hθ)
  have hpow : ((1 - P.gamma) * v) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) <
      ((1 - P.gamma) * u) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) :=
    Real.rpow_lt_rpow hgv.le hgv_lt hexp
  have hcoeff : P.rho ^ P.psi / (P.psi - 1) * p ^ (1 - P.psi) < 0 :=
    mul_neg_of_neg_of_pos
      (div_neg_of_pos_of_neg (Real.rpow_pos_of_pos hP.rho_pos _) (sub_neg.mpr hP.psi_lt_one))
      (Real.rpow_pos_of_pos hp _)
  rw [P.hamiltonianVal_def, P.hamiltonianVal_def]
  linarith [mul_lt_mul_of_neg_left hpow hcoeff]

/-- For $\theta < 1$, $v \mapsto H(x, y, v, p)$ is monotone on $(-\infty, 0)$ when $p \ge 0$. -/
theorem hamiltonianVal_mono_v_of_theta_lt_one (hθ : P.theta < 1) {x y u v p : ℝ}
    (hu : u ≤ v) (hv : v < 0) (hp : 0 ≤ p) :
    P.hamiltonianVal x y u p ≤ P.hamiltonianVal x y v p := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · exact le_rfl
  · rcases eq_or_lt_of_le hp with rfl | hp_pos
    · simp [P.hamiltonianVal_def, Real.zero_rpow hP.one_sub_psi_pos.ne']
    · exact (P.hamiltonianVal_strictMono_v_of_theta_lt_one hP hθ hlt hv hp_pos).le

/-- For $\theta > 1$, $v \mapsto \mathcal{F}(c, v)$ is strictly antitone on $(-\infty, 0)$ for
$c > 0$. -/
theorem calF_strictAnti_v_of_one_lt_theta (hθ : 1 < P.theta) {c u v : ℝ}
    (hc : 0 < c) (hu : u < v) (hv : v < 0) :
    P.calF c v < P.calF c u := by
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  have hgv_lt : (1 - P.gamma) * v < (1 - P.gamma) * u :=
    mul_lt_mul_of_neg_left hu hP.one_sub_gamma_neg
  have hexp : 0 < P.theta - 1 := sub_pos.mpr hθ
  have hpow : ((1 - P.gamma) * v) ^ (P.theta - 1) < ((1 - P.gamma) * u) ^ (P.theta - 1) :=
    Real.rpow_lt_rpow hgv.le hgv_lt hexp
  have hnum : (P.rho / (1 - P.psi⁻¹)) * c ^ (1 - P.psi⁻¹) < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hP.rho_pos hP.one_sub_psi_inv_neg)
      (Real.rpow_pos_of_pos hc _)
  rw [P.calF_def, P.calF_def]
  have hdiv : (((1 - P.gamma) * u) ^ (P.theta - 1))⁻¹ <
      (((1 - P.gamma) * v) ^ (P.theta - 1))⁻¹ :=
    inv_strictAnti₀ (Real.rpow_pos_of_pos hgv _) hpow
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_neg_left hdiv hnum

/-- For $\theta < 1$, $v \mapsto \mathcal{F}(c, v)$ is strictly monotone on $(-\infty, 0)$ for
$c > 0$. -/
theorem calF_strictMono_v_of_theta_lt_one (hθ : P.theta < 1) {c u v : ℝ}
    (hc : 0 < c) (hu : u < v) (hv : v < 0) :
    P.calF c u < P.calF c v := by
  have hu_neg : u < 0 := hu.trans hv
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  have hgv_lt : (1 - P.gamma) * v < (1 - P.gamma) * u :=
    mul_lt_mul_of_neg_left hu hP.one_sub_gamma_neg
  have hexp : P.theta - 1 < 0 := sub_neg.mpr hθ
  have hpow : ((1 - P.gamma) * u) ^ (P.theta - 1) < ((1 - P.gamma) * v) ^ (P.theta - 1) :=
    Real.rpow_lt_rpow_of_neg hgv hgv_lt hexp
  have hnum : (P.rho / (1 - P.psi⁻¹)) * c ^ (1 - P.psi⁻¹) < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hP.rho_pos hP.one_sub_psi_inv_neg)
      (Real.rpow_pos_of_pos hc _)
  rw [P.calF_def, P.calF_def]
  have hdiv : (((1 - P.gamma) * v) ^ (P.theta - 1))⁻¹ <
      (((1 - P.gamma) * u) ^ (P.theta - 1))⁻¹ :=
    inv_strictAnti₀ (Real.rpow_pos_of_pos (hP.one_sub_gamma_mul_pos hu_neg) _) hpow
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_neg_left hdiv hnum

/-- Difference monotonicity of $\mathcal{F}(c, \cdot) - \mathcal{F}(\bar{c}, \cdot)$ for
$\theta \ge 1$ and $0 < c \le \bar{c}$. -/
theorem calF_sub_calF_le_of_le_cbar (hθ : 1 ≤ P.theta) {c cb u v : ℝ}
    (hc : 0 < c) (hcb : c ≤ cb) (hu : u ≤ v) (hv : v < 0) :
    P.calF c v - P.calF cb v ≤ P.calF c u - P.calF cb u := by
  have hu_neg : u < 0 := lt_of_le_of_lt hu hv
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  have hgv_le : (1 - P.gamma) * v ≤ (1 - P.gamma) * u :=
    mul_le_mul_of_nonpos_left hu hP.one_sub_gamma_neg.le
  have hpow_neg : ((1 - P.gamma) * u) ^ (-(P.theta - 1)) ≤
      ((1 - P.gamma) * v) ^ (-(P.theta - 1)) :=
    Real.rpow_le_rpow_of_nonpos hgv hgv_le (neg_nonpos.mpr (sub_nonneg.mpr hθ))
  have hc_pow : cb ^ (1 - P.psi⁻¹) ≤ c ^ (1 - P.psi⁻¹) :=
    Real.rpow_le_rpow_of_nonpos hc hcb hP.one_sub_psi_inv_neg.le
  have hcoeff : (P.rho / (1 - P.psi⁻¹)) * (c ^ (1 - P.psi⁻¹) - cb ^ (1 - P.psi⁻¹)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_neg_of_pos_of_neg hP.rho_pos hP.one_sub_psi_inv_neg).le
      (sub_nonneg.mpr hc_pow)
  have hfact (w : ℝ) (hw : 0 < (1 - P.gamma) * w) :
      P.calF c w - P.calF cb w =
        (P.rho / (1 - P.psi⁻¹)) * (c ^ (1 - P.psi⁻¹) - cb ^ (1 - P.psi⁻¹)) *
          ((1 - P.gamma) * w) ^ (-(P.theta - 1)) := by
    rw [P.calF_def, P.calF_def, Real.rpow_neg hw.le]
    ring
  rw [hfact v hgv, hfact u (hP.one_sub_gamma_mul_pos hu_neg)]
  exact mul_le_mul_of_nonpos_left hpow_neg hcoeff

/-- Difference monotonicity of $\mathcal{F}(c, \cdot) - \mathcal{F}(\bar{c}, \cdot)$ for
$\theta < 1$ and $0 < c \le \bar{c}$. -/
theorem calF_sub_calF_le_of_le_cbar_early (hθ : P.theta < 1) {c cb u v : ℝ}
    (hc : 0 < c) (hcb : c ≤ cb) (hu : u ≤ v) (hv : v < 0) :
    P.calF c u - P.calF cb u ≤ P.calF c v - P.calF cb v := by
  have hu_neg : u < 0 := lt_of_le_of_lt hu hv
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  have hgv_le : (1 - P.gamma) * v ≤ (1 - P.gamma) * u :=
    mul_le_mul_of_nonpos_left hu hP.one_sub_gamma_neg.le
  have hpow_neg : ((1 - P.gamma) * v) ^ (-(P.theta - 1)) ≤
      ((1 - P.gamma) * u) ^ (-(P.theta - 1)) :=
    Real.rpow_le_rpow hgv.le hgv_le (neg_nonneg.mpr (sub_nonpos.mpr hθ.le))
  have hc_pow : cb ^ (1 - P.psi⁻¹) ≤ c ^ (1 - P.psi⁻¹) :=
    Real.rpow_le_rpow_of_nonpos hc hcb hP.one_sub_psi_inv_neg.le
  have hcoeff : (P.rho / (1 - P.psi⁻¹)) * (c ^ (1 - P.psi⁻¹) - cb ^ (1 - P.psi⁻¹)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_neg_of_pos_of_neg hP.rho_pos hP.one_sub_psi_inv_neg).le
      (sub_nonneg.mpr hc_pow)
  have hfact (w : ℝ) (hw : 0 < (1 - P.gamma) * w) :
      P.calF c w - P.calF cb w =
        (P.rho / (1 - P.psi⁻¹)) * (c ^ (1 - P.psi⁻¹) - cb ^ (1 - P.psi⁻¹)) *
          ((1 - P.gamma) * w) ^ (-(P.theta - 1)) := by
    rw [P.calF_def, P.calF_def, Real.rpow_neg hw.le]
    ring
  rw [hfact u (hP.one_sub_gamma_mul_pos hu_neg), hfact v hgv]
  exact mul_le_mul_of_nonpos_left hpow_neg hcoeff

/-- Monotonicity of $c \mapsto \mathcal{F}(c, v)$ for $0 < c_1 \le c_2$ and $v < 0$. -/
theorem calF_mono_c {c1 c2 v : ℝ} (hc1 : 0 < c1) (hc12 : c1 ≤ c2) (hv : v < 0) :
    P.calF c1 v ≤ P.calF c2 v := by
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  have hpow : c2 ^ (1 - P.psi⁻¹) ≤ c1 ^ (1 - P.psi⁻¹) :=
    Real.rpow_le_rpow_of_nonpos hc1 hc12 hP.one_sub_psi_inv_neg.le
  have hcoeff : P.rho / (1 - P.psi⁻¹) / ((1 - P.gamma) * v) ^ (P.theta - 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (div_neg_of_pos_of_neg hP.rho_pos hP.one_sub_psi_inv_neg).le
      (Real.rpow_nonneg hgv.le _)
  rw [P.calF_def, P.calF_def]
  have hrw (c : ℝ) :
      (P.rho / (1 - P.psi⁻¹)) * c ^ (1 - P.psi⁻¹) / ((1 - P.gamma) * v) ^ (P.theta - 1) =
        (P.rho / (1 - P.psi⁻¹) / ((1 - P.gamma) * v) ^ (P.theta - 1)) * c ^ (1 - P.psi⁻¹) := by
    ring
  rw [hrw c1, hrw c2]
  exact mul_le_mul_of_nonpos_left hpow hcoeff

/-- Envelope identity $H_v(v, p_{\min}(x, y, v)) = (1 - \theta) H_{\min}(x, y, v) / v$. -/
theorem hamiltonianV_at_pMin {x y v : ℝ} (hxy : 0 < P.r * x + y) (hv : v < 0) :
    P.hamiltonianV v (P.pMin x y v) = (1 - P.theta) * P.hamiltonianMin x y v / v := by
  rw [P.hamiltonianV_def, P.hamiltonianMin_def, P.pMin_def]
  have hrho : 0 < P.rho := hP.rho_pos
  have hgv : 0 < (1 - P.gamma) * v := hP.one_sub_gamma_mul_pos hv
  have hpsi : 0 < P.psi := hP.psi_pos
  have hpsi1 : P.psi - 1 ≠ 0 := (sub_neg.mpr hP.psi_lt_one).ne
  have hpsi_inv : 1 - P.psi⁻¹ ≠ 0 := hP.one_sub_psi_inv_neg.ne
  have hg : 1 - P.gamma ≠ 0 := hP.one_sub_gamma_neg.ne
  have hp1 : 0 < (P.r * x + y) ^ (-P.psi⁻¹) := Real.rpow_pos_of_pos hxy _
  set A := P.r * x + y
  set B := (1 - P.gamma) * v
  set α := (P.psi⁻¹ - P.gamma) / (1 - P.gamma)
  have hpow : (P.rho * A ^ (-P.psi⁻¹) * B ^ α) ^ (1 - P.psi) =
      P.rho ^ (1 - P.psi) * A ^ (1 - P.psi⁻¹) * B ^ (α * (1 - P.psi)) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hrho.le hp1.le, ← Real.rpow_mul hxy.le, ← Real.rpow_mul hgv.le]
    have e1 : -P.psi⁻¹ * (1 - P.psi) = 1 - P.psi⁻¹ := by field_simp [hpsi.ne']; ring
    rw [e1]
  have hrho_mul : P.rho ^ P.psi * P.rho ^ (1 - P.psi) = P.rho := by
    rw [← Real.rpow_add hrho, add_sub_cancel, Real.rpow_one]
  have hB : B ^ (α * (1 - P.psi)) * B ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma)) =
      B ^ α / B := by
    rw [← Real.rpow_add hgv, ← Real.rpow_sub_one hgv.ne']
    congr 1
    dsimp [α]
    field_simp [hg, hpsi.ne']; ring
  have hc_const : (1 - P.gamma * P.psi) / (P.psi - 1) =
      (1 - P.theta) * (1 - P.gamma) / (1 - P.psi⁻¹) := by
    rw [P.theta_def]
    field_simp [hg, hpsi.ne', hpsi1, hpsi_inv]
    ring
  calc
    P.rho ^ P.psi / (P.psi - 1) * (P.rho * A ^ (-P.psi⁻¹) * B ^ α) ^ (1 - P.psi) *
        (1 - P.gamma * P.psi) * B ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma))
      = (P.rho ^ P.psi * P.rho ^ (1 - P.psi)) * ((1 - P.gamma * P.psi) / (P.psi - 1)) *
          A ^ (1 - P.psi⁻¹) *
          (B ^ (α * (1 - P.psi)) * B ^ ((P.gamma * (1 - P.psi)) / (1 - P.gamma))) := by
          rw [hpow]; ring
    _ = P.rho * ((1 - P.theta) * (1 - P.gamma) / (1 - P.psi⁻¹)) * A ^ (1 - P.psi⁻¹) *
          (B ^ α / B) := by rw [hrho_mul, hc_const, hB]
    _ = (1 - P.theta) * (P.rho * (A ^ (1 - P.psi⁻¹) / (1 - P.psi⁻¹)) * B ^ α) / v := by
          dsimp [B]; field_simp [hg, hv.ne]

/-- Linear coercivity lower bound $\mathcal{F}((r x + y)/2, v) + \frac{r x + y}{2} p \le
H(x, y, v, p)$ for $p \ge 0$. -/
theorem hamiltonianVal_linear_lower_bound {x y v p : ℝ} (hxy : 0 < P.r * x + y) (hv : v < 0)
    (hp : 0 ≤ p) :
    P.calF ((P.r * x + y) / 2) v + (P.r * x + y) / 2 * p ≤ P.hamiltonianVal x y v p := by
  have hc : 0 < (P.r * x + y) / 2 := by linarith
  have hle := P.calF_add_le_hamiltonianVal hP (x := x) (y := y) hc hv hp
  have hring : (P.r * x + y - (P.r * x + y) / 2) * p = (P.r * x + y) / 2 * p := by ring
  rwa [hring] at hle

/-- Quantitative coercivity bound on $p \ge 0$ from an upper bound $H(x, y, v, p) \le M$. -/
theorem hamiltonianVal_coercive_bound {x y v p : ℝ} (hxy : 0 < P.r * x + y) (hv : v < 0)
    (hp : 0 ≤ p) {M : ℝ} (hM : P.hamiltonianVal x y v p ≤ M) :
    p ≤ 2 * (M - P.calF ((P.r * x + y) / 2) v) / (P.r * x + y) := by
  have hlb := P.hamiltonianVal_linear_lower_bound hP hxy hv hp
  have h1 : (P.r * x + y) * p ≤ 2 * (M - P.calF ((P.r * x + y) / 2) v) := by linarith
  exact (le_div_iff₀ hxy).mpr (by linarith)

/-! ### Barrier calculus -/

/-- Strict negativity $\check{\mathsf{u}}(x) < 0$ on $[\underline{x}, +\infty)$. -/
theorem checkU_neg {x : ℝ} (hx : P.ux ≤ x) : P.checkU x < 0 := by
  rw [P.checkU_def]
  exact div_neg_of_pos_of_neg (Real.rpow_pos_of_pos (hP.r_mul_add_y1_pos hx) _)
    hP.one_sub_gamma_neg

/-- Strict negativity $\check{\mathsf{v}}(x) < 0$ on $[\underline{x}, +\infty)$. -/
theorem checkV_neg {x : ℝ} (hx : P.ux ≤ x) : P.checkV x < 0 := by
  rw [P.checkV_def]
  have hpos : 0 < P.b * (x + P.y2 / P.r) := mul_pos hP.b_pos (hP.add_y2_div_r_pos hx)
  exact div_neg_of_pos_of_neg (Real.rpow_pos_of_pos hpos _) hP.one_sub_gamma_neg

/-- Pointwise ordering $\check{\mathsf{u}}(x) < \check{\mathsf{v}}(x)$ on
$[\underline{x}, +\infty)$. -/
theorem checkU_lt_checkV {x : ℝ} (hx : P.ux ≤ x) : P.checkU x < P.checkV x := by
  rw [P.checkU_def, P.checkV_def]
  have h1 : 0 < P.r * x + P.y1 := hP.r_mul_add_y1_pos hx
  have h2 : P.r * x + P.y1 < P.b * (x + P.y2 / P.r) := by
    have hr := hP.r_pos
    have hxy := hP.add_y2_div_r_pos hx
    have hr_mul : P.r * (x + P.y2 / P.r) = P.r * x + P.y2 := by field_simp [hr.ne']
    have hlt1 : P.r * x + P.y1 < P.r * x + P.y2 := by linarith [hP.y1_lt_y2]
    have hlt2 : P.r * (x + P.y2 / P.r) < P.b * (x + P.y2 / P.r) :=
      mul_lt_mul_of_pos_right hP.r_lt_b hxy
    linarith
  have hpow : (P.b * (x + P.y2 / P.r)) ^ (1 - P.gamma) < (P.r * x + P.y1) ^ (1 - P.gamma) :=
    Real.rpow_lt_rpow_of_neg h1 h2 hP.one_sub_gamma_neg
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_neg_right hpow (inv_neg''.mpr hP.one_sub_gamma_neg)

/-- Pointwise ordering $\check{\mathsf{u}}(x) \le \check{\mathsf{v}}(x)$ on
$[\underline{x}, +\infty)$. -/
theorem checkU_le_checkV {x : ℝ} (hx : P.ux ≤ x) : P.checkU x ≤ P.checkV x :=
  (P.checkU_lt_checkV hP hx).le

/-- Classical derivative $D\check{\mathsf{u}}(x) = r (r x + y_1)^{-\gamma}$ on
$[\underline{x}, +\infty)$. -/
theorem hasDerivAt_checkU {x : ℝ} (hx : P.ux ≤ x) :
    HasDerivAt P.checkU (P.r * (P.r * x + P.y1) ^ (-P.gamma)) x := by
  have hfun : P.checkU = fun z ↦ (P.r * z + P.y1) ^ (1 - P.gamma) / (1 - P.gamma) := by
    ext z; exact P.checkU_def z
  rw [hfun]
  have h1 : 0 < P.r * x + P.y1 := hP.r_mul_add_y1_pos hx
  have hd := (((hasDerivAt_id x).const_mul P.r).add_const P.y1).rpow_const
    (p := 1 - P.gamma) (Or.inl h1.ne') |>.div_const (1 - P.gamma)
  refine hd.congr_deriv ?_
  dsimp only [id]
  have hg : 1 - P.gamma ≠ 0 := hP.one_sub_gamma_neg.ne
  have hsub : 1 - P.gamma - 1 = -P.gamma := by ring
  rw [hsub]; field_simp [hg]

/-- Classical derivative $D\check{\mathsf{v}}(x) = b (b (x + y_2 / r))^{-\gamma}$ on
$[\underline{x}, +\infty)$. -/
theorem hasDerivAt_checkV {x : ℝ} (hx : P.ux ≤ x) :
    HasDerivAt P.checkV (P.b * (P.b * (x + P.y2 / P.r)) ^ (-P.gamma)) x := by
  have hfun : P.checkV = fun z ↦ (P.b * (z + P.y2 / P.r)) ^ (1 - P.gamma) / (1 - P.gamma) := by
    ext z; exact P.checkV_def z
  rw [hfun]
  have h1 : 0 < P.b * (x + P.y2 / P.r) := mul_pos hP.b_pos (hP.add_y2_div_r_pos hx)
  have hd := ((((hasDerivAt_id x).add_const (P.y2 / P.r)).const_mul P.b).rpow_const
    (p := 1 - P.gamma) (Or.inl h1.ne')).div_const (1 - P.gamma)
  refine hd.congr_deriv ?_
  dsimp only [id]
  have hg : 1 - P.gamma ≠ 0 := hP.one_sub_gamma_neg.ne
  have hsub : 1 - P.gamma - 1 = -P.gamma := by ring
  rw [hsub]; field_simp [hg]

/-- Smoothness ($C^\infty$) of $\check{\mathsf{u}}$ on $[\underline{x}, +\infty)$. -/
theorem contDiffOn_checkU : ContDiffOn ℝ ⊤ P.checkU (Set.Ici P.ux) := by
  have hfun : P.checkU = fun z ↦ (P.r * z + P.y1) ^ (1 - P.gamma) / (1 - P.gamma) := by
    ext z; exact P.checkU_def z
  rw [hfun]
  have hlin : ContDiffOn ℝ ⊤ (fun z ↦ P.r * z + P.y1) (Set.Ici P.ux) :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
  exact (hlin.rpow_const_of_ne fun x hx ↦ (hP.r_mul_add_y1_pos hx).ne').div_const _

/-- Smoothness ($C^\infty$) of $\check{\mathsf{v}}$ on $[\underline{x}, +\infty)$. -/
theorem contDiffOn_checkV : ContDiffOn ℝ ⊤ P.checkV (Set.Ici P.ux) := by
  have hfun : P.checkV = fun z ↦ (P.b * (z + P.y2 / P.r)) ^ (1 - P.gamma) / (1 - P.gamma) := by
    ext z; exact P.checkV_def z
  rw [hfun]
  have hlin : ContDiffOn ℝ ⊤ (fun z ↦ P.b * (z + P.y2 / P.r)) (Set.Ici P.ux) :=
    (contDiff_const.mul (contDiff_id.add contDiff_const)).contDiffOn
  exact (hlin.rpow_const_of_ne fun x hx ↦
    (mul_pos hP.b_pos (hP.add_y2_div_r_pos hx)).ne').div_const _

/-- Strict monotonicity of $\check{\mathsf{u}}$ on $[\underline{x}, +\infty)$. -/
theorem checkU_strictMono : StrictMonoOn P.checkU (Set.Ici P.ux) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici P.ux) (P.contDiffOn_checkU hP).continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [(P.hasDerivAt_checkU hP hx.le).deriv]
  exact mul_pos hP.r_pos (Real.rpow_pos_of_pos (hP.r_mul_add_y1_pos hx.le) _)

/-- Strict monotonicity of $\check{\mathsf{v}}$ on $[\underline{x}, +\infty)$. -/
theorem checkV_strictMono : StrictMonoOn P.checkV (Set.Ici P.ux) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici P.ux) (P.contDiffOn_checkV hP).continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [(P.hasDerivAt_checkV hP hx.le).deriv]
  exact mul_pos hP.b_pos
    (Real.rpow_pos_of_pos (mul_pos hP.b_pos (hP.add_y2_div_r_pos hx.le)) _)

/-- Strict concavity of $\check{\mathsf{u}}$ on $[\underline{x}, +\infty)$. -/
theorem checkU_strictConcave : StrictConcaveOn ℝ (Set.Ici P.ux) P.checkU := by
  have hanti : StrictAntiOn (deriv P.checkU) (interior (Set.Ici P.ux)) := by
    rw [interior_Ici]
    intro x1 hx1 x2 hx2 hlt
    rw [(P.hasDerivAt_checkU hP hx1.le).deriv, (P.hasDerivAt_checkU hP hx2.le).deriv]
    have h1 : 0 < P.r * x1 + P.y1 := hP.r_mul_add_y1_pos hx1.le
    have h12 : P.r * x1 + P.y1 < P.r * x2 + P.y1 := by nlinarith [hP.r_pos]
    have hg : -P.gamma < 0 := by linarith [hP.one_lt_gamma]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg h1 h12 hg) hP.r_pos
  exact hanti.strictConcaveOn_of_deriv (convex_Ici P.ux) (P.contDiffOn_checkU hP).continuousOn

/-- Strict concavity of $\check{\mathsf{v}}$ on $[\underline{x}, +\infty)$. -/
theorem checkV_strictConcave : StrictConcaveOn ℝ (Set.Ici P.ux) P.checkV := by
  have hanti : StrictAntiOn (deriv P.checkV) (interior (Set.Ici P.ux)) := by
    rw [interior_Ici]
    intro x1 hx1 x2 hx2 hlt
    rw [(P.hasDerivAt_checkV hP hx1.le).deriv, (P.hasDerivAt_checkV hP hx2.le).deriv]
    have h1 : 0 < P.b * (x1 + P.y2 / P.r) := mul_pos hP.b_pos (hP.add_y2_div_r_pos hx1.le)
    have h12 : P.b * (x1 + P.y2 / P.r) < P.b * (x2 + P.y2 / P.r) := by nlinarith [hP.b_pos]
    have hg : -P.gamma < 0 := by linarith [hP.one_lt_gamma]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg h1 h12 hg) hP.b_pos
  exact hanti.strictConcaveOn_of_deriv (convex_Ici P.ux) (P.contDiffOn_checkV hP).continuousOn

/-- Uniform bounds $\check{\mathsf{u}}(\underline{x}) \le \check{\mathsf{u}}(x) < 0$ for
$x \ge \underline{x}$. -/
theorem checkU_bounded {x : ℝ} (hx : P.ux ≤ x) :
    P.checkU P.ux ≤ P.checkU x ∧ P.checkU x < 0 :=
  ⟨(P.checkU_strictMono hP).monotoneOn (Set.mem_Ici.mpr le_rfl) hx hx, P.checkU_neg hP hx⟩

/-- Uniform bounds $\check{\mathsf{v}}(\underline{x}) \le \check{\mathsf{v}}(x) < 0$ for
$x \ge \underline{x}$. -/
theorem checkV_bounded {x : ℝ} (hx : P.ux ≤ x) :
    P.checkV P.ux ≤ P.checkV x ∧ P.checkV x < 0 :=
  ⟨(P.checkV_strictMono hP).monotoneOn (Set.mem_Ici.mpr le_rfl) hx hx, P.checkV_neg hP hx⟩

/-- Exact lower-barrier identity $\mathcal{F}(r x + y_1, \check{\mathsf{u}}(x)) =
\frac{\rho}{\theta} \check{\mathsf{u}}(x)$ on $[\underline{x}, +\infty)$. -/
theorem calF_cbar_checkU {x : ℝ} (hx : P.ux ≤ x) :
    P.calF (P.cbar x P.y1) (P.checkU x) = (P.rho / P.theta) * P.checkU x := by
  rw [P.calF_def, P.cbar_def, P.checkU_def, P.theta_def]
  have h1 : 0 < P.r * x + P.y1 := hP.r_mul_add_y1_pos hx
  have hg : 1 - P.gamma ≠ 0 := hP.one_sub_gamma_neg.ne
  have hpsi : 1 - P.psi⁻¹ ≠ 0 := hP.one_sub_psi_inv_neg.ne
  set A := P.r * x + P.y1
  have hmul : (1 - P.gamma) * (A ^ (1 - P.gamma) / (1 - P.gamma)) = A ^ (1 - P.gamma) :=
    mul_div_cancel₀ _ hg
  rw [hmul, ← Real.rpow_mul h1.le]
  have hexp : (1 - P.gamma) * ((1 - P.psi⁻¹) / (1 - P.gamma) - 1) =
      (1 - P.psi⁻¹) - (1 - P.gamma) := by
    field_simp [hg]
  rw [hexp, Real.rpow_sub h1 (1 - P.psi⁻¹) (1 - P.gamma)]
  have hA1 : A ^ (1 - P.psi⁻¹) ≠ 0 := (Real.rpow_pos_of_pos h1 _).ne'
  have hA2 : A ^ (1 - P.gamma) ≠ 0 := (Real.rpow_pos_of_pos h1 _).ne'
  generalize A ^ (1 - P.psi⁻¹) = R1 at hA1 ⊢
  generalize A ^ (1 - P.gamma) = R2 at hA2 ⊢
  field_simp [hg, hpsi, hA1, hA2]

/-- Exact upper-barrier HJB identity $H(x, y_2, \check{\mathsf{v}}(x), D\check{\mathsf{v}}(x)) =
\frac{\rho}{\theta} \check{\mathsf{v}}(x)$ on $[\underline{x}, +\infty)$. -/
theorem hamiltonianVal_checkV {x : ℝ} (hx : P.ux ≤ x) :
    P.hamiltonianVal x P.y2 (P.checkV x) (P.b * (P.b * (x + P.y2 / P.r)) ^ (-P.gamma)) =
      (P.rho / P.theta) * P.checkV x := by
  rw [P.hamiltonianVal_def, P.checkV_def, P.theta_def]
  have hr : 0 < P.r := hP.r_pos
  have hrho : 0 < P.rho := hP.rho_pos
  have hb : 0 < P.b := hP.b_pos
  have hpsi : 0 < P.psi := hP.psi_pos
  have hpsi1 : 0 < 1 - P.psi := hP.one_sub_psi_pos
  have hg : 1 - P.gamma ≠ 0 := hP.one_sub_gamma_neg.ne
  have hxy : 0 < x + P.y2 / P.r := hP.add_y2_div_r_pos hx
  set Z := P.b * (x + P.y2 / P.r)
  have hZ : 0 < Z := mul_pos hb hxy
  have hrx : P.r * x + P.y2 = (P.r / P.b) * Z := by
    dsimp [Z]; field_simp [hr.ne', hb.ne']
  have hgv : (1 - P.gamma) * (Z ^ (1 - P.gamma) / (1 - P.gamma)) = Z ^ (1 - P.gamma) :=
    mul_div_cancel₀ _ hg
  have hp_pow : (P.b * Z ^ (-P.gamma)) ^ (1 - P.psi) =
      P.b ^ (1 - P.psi) * Z ^ (-P.gamma * (1 - P.psi)) := by
    rw [Real.mul_rpow hb.le (Real.rpow_nonneg hZ.le _), ← Real.rpow_mul hZ.le]
  have hv_pow : (Z ^ (1 - P.gamma)) ^ ((1 - P.gamma * P.psi) / (1 - P.gamma)) =
      Z ^ (1 - P.gamma * P.psi) := by
    rw [← Real.rpow_mul hZ.le, mul_div_cancel₀ _ hg]
  have hZ1 : Z * (P.b * Z ^ (-P.gamma)) = P.b * Z ^ (1 - P.gamma) := by
    calc
      Z * (P.b * Z ^ (-P.gamma)) = P.b * (Z ^ (1 : ℝ) * Z ^ (-P.gamma)) := by
        rw [Real.rpow_one]; ring
      _ = P.b * Z ^ (1 - P.gamma) := by rw [← Real.rpow_add hZ, sub_eq_add_neg]
  have hZ2 : Z ^ (-P.gamma * (1 - P.psi)) * Z ^ (1 - P.gamma * P.psi) = Z ^ (1 - P.gamma) := by
    rw [← Real.rpow_add hZ]
    congr 1
    ring
  have hm_pos : 0 < (P.r + P.psi * (P.rho - P.r)) / P.rho :=
    div_pos (add_pos hr (mul_pos hpsi (sub_pos.mpr hP.r_lt_rho))) hrho
  have hb_pow : P.b ^ (1 - P.psi) =
      P.rho ^ (1 - P.psi) * ((P.r + P.psi * (P.rho - P.r)) / P.rho) := by
    rw [P.b_def, Real.mul_rpow hrho.le (Real.rpow_nonneg hm_pos.le _), ← Real.rpow_mul hm_pos.le,
      inv_mul_cancel₀ hpsi1.ne', Real.rpow_one]
  have hrho_comb : P.rho ^ P.psi * P.rho ^ (1 - P.psi) = P.rho := by
    rw [← Real.rpow_add hrho, add_sub_cancel, Real.rpow_one]
  rw [hrx, hgv, hp_pow, hv_pow]
  calc
    P.r / P.b * Z * (P.b * Z ^ (-P.gamma)) +
        P.rho ^ P.psi / (P.psi - 1) * (P.b ^ (1 - P.psi) * Z ^ (-P.gamma * (1 - P.psi))) *
          Z ^ (1 - P.gamma * P.psi)
      = (P.r / P.b) * (Z * (P.b * Z ^ (-P.gamma))) +
          (P.rho ^ P.psi * P.b ^ (1 - P.psi)) / (P.psi - 1) *
            (Z ^ (-P.gamma * (1 - P.psi)) * Z ^ (1 - P.gamma * P.psi)) := by ring
    _ = (P.r / P.b * P.b +
          (P.rho ^ P.psi * P.rho ^ (1 - P.psi)) *
            ((P.r + P.psi * (P.rho - P.r)) / P.rho) / (P.psi - 1)) *
          Z ^ (1 - P.gamma) := by
          rw [hZ1, hZ2, hb_pow]; ring
    _ = (P.r + P.rho * ((P.r + P.psi * (P.rho - P.r)) / P.rho) / (P.psi - 1)) *
          Z ^ (1 - P.gamma) := by
          rw [div_mul_cancel₀ _ hb.ne', hrho_comb]
    _ = P.rho / ((1 - P.psi⁻¹) / (1 - P.gamma)) * (Z ^ (1 - P.gamma) / (1 - P.gamma)) := by
          have h1 : P.psi - 1 ≠ 0 := (sub_neg.mpr hP.psi_lt_one).ne
          have h2 : 1 - P.psi⁻¹ ≠ 0 := hP.one_sub_psi_inv_neg.ne
          field_simp [hrho.ne', hpsi.ne', hg, h1, h2]
          ring

end AdmissibleCalculus

end EpsteinZinPreference

end EpsteinZin
