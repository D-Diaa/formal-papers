/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.LongRangeQuantumDynamics.MultiscaleLDTCube

/-!
# Asymptotic Scale Thresholds for Multiscale Schur–Cartan Large Deviation Estimates

Parameterized asymptotic dominance estimates (proved under standard Lean axioms) used to decouple
subscale polynomial growth, exponential prefactors, Cartan complexity bounds, Schur-block operator
norm bounds, and stretched-exponential versus subscale-decay comparisons in multiscale
Schur–Cartan large deviation arguments.

## Main results

- `PaperLib.Analysis.LongRangeQuantumDynamics.exists_subscale_poly_rpow_le_rpow`:
  polynomial subscale growth absorbed by a strict real power gap.
- `PaperLib.Analysis.LongRangeQuantumDynamics.mul_exp_rpow_add_linear_add_one_le`:
  pointwise exponential prefactor bound for sublinear-plus-linear exponents.
- `PaperLib.Analysis.LongRangeQuantumDynamics.exists_cartan_complexity_le_rpow`:
  asymptotic power bound on the logarithmic Cartan complexity parameter.
- `PaperLib.Analysis.LongRangeQuantumDynamics.exists_schurBlock_bound_le_exp`:
  asymptotic stretched-exponential bound for Schur-block operator norm estimates.
- `PaperLib.Analysis.LongRangeQuantumDynamics.exists_exp_rpow_mul_exp_neg_subscale_le_one`:
  dominance of subscale-rate exponential decay over stretched-exponential growth.

## References

- H. L. Cycon, R. G. Froese, W. Kirsch, and B. Simon, *Schrödinger Operators*,
  Springer, 1987, DOI: 10.1007/978-3-540-77522-5.
- J. Bourgain and M. Goldstein, *On Nonperturbative Localization with Quasi-Periodic Potential*,
  Ann. of Math. 152 (2000), 835–879, DOI: 10.2307/2661356.
- J. Bourgain, M. Goldstein, and W. Schlag, *Anderson localization for Schrödinger operators on
  $\mathbb{Z}^2$ with quasi-periodic potential*, Acta Math. 188 (2002), 41–86,
  DOI: 10.1007/bf02392795.
- G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  American Mathematical Society, 2009, DOI: 10.1090/gsm/099.
- S. Jitomirskaya, W. Liu, and Y. Shi, *Anderson localization for multi-frequency quasi-periodic
  operators on $\mathbb{Z}^d$*, Geom. Funct. Anal. 30 (2020), 457–481,
  DOI: 10.1007/s00039-020-00530-8.
- W. Liu, *Quantitative inductive estimates for Green's functions of non-self-adjoint matrices*,
  Anal. PDE 15 (2022), 2061–2108, DOI: 10.2140/apde.2022.15.2061.
-/

public section

noncomputable section

namespace PaperLib.Analysis.LongRangeQuantumDynamics

/-- **Subscale polynomial growth absorbed by a power gap**: if a subscale `N₁ ≤ N ^ α` feeds
through polynomial degrees `d₁, d₂` and a base power `N ^ e_base` with strict exponent gap
`e_base + α * (1 + d₁ * d₂) < e_target`, then the resulting quantity `B_max` is bounded by
`N ^ e_target` for all sufficiently large `N`. -/
theorem exists_subscale_poly_rpow_le_rpow (d₁ d₂ : ℕ)
    {C₁ C₂ C₃ α e_base e_target : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hα : 0 ≤ α) (he_base : 0 ≤ e_base)
    (hexp : e_base + α * (1 + (d₁ : ℝ) * (d₂ : ℝ)) < e_target) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ {N₁ : ℕ} {B₁ B_bd B_max : ℝ},
        1 ≤ N₁ → (N₁ : ℝ) ≤ (N : ℝ) ^ α →
        0 ≤ B₁ → B₁ ≤ C₁ * ((N₁ : ℝ) + 1) ^ d₁ →
        0 ≤ B_bd → B_bd ≤ C₂ * B₁ ^ d₂ * (N : ℝ) ^ e_base →
        B_max ≤ C₃ * (N₁ : ℝ) * (B_bd + 1) →
        B_max ≤ (N : ℝ) ^ e_target := by
  let e_sub : ℝ := e_base + α * (1 + (d₁ : ℝ) * (d₂ : ℝ))
  let C_tot : ℝ := C₃ * (C₂ * (C₁ * 2 ^ d₁) ^ d₂ + 1) + 1
  have hCtot_pos : 0 < C_tot := by dsimp only [C_tot]; positivity
  obtain ⟨N₀, hN₀_ge1, hN₀⟩ := PaperLib.Dynamics.exists_mul_rpow_lt_rpow hCtot_pos hexp
  refine ⟨N₀, hN₀_ge1, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN₀_ge1.trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  intro N₁ B₁ B_bd B_max _ hN1_ub hB1_nn hB1_le hBbd_nn hBbd_le hBmax_le
  have hB1_rpow : B₁ ≤ C₁ * 2 ^ d₁ * (N : ℝ) ^ (α * (d₁ : ℝ)) := by
    have hN1p : (N₁ : ℝ) + 1 ≤ 2 * (N : ℝ) ^ α := by
      linarith only [hN1_ub, Real.one_le_rpow hN1 hα]
    calc B₁ ≤ C₁ * ((N₁ : ℝ) + 1) ^ d₁ := hB1_le
      _ ≤ C₁ * (2 * (N : ℝ) ^ α) ^ d₁ := by gcongr
      _ = C₁ * 2 ^ d₁ * ((N : ℝ) ^ α) ^ d₁ := by rw [mul_pow]; ring
      _ = C₁ * 2 ^ d₁ * (N : ℝ) ^ (α * (d₁ : ℝ)) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ α) d₁, ← Real.rpow_mul hNpos.le]
  have hBbd_rpow : B_bd ≤ C₂ * (C₁ * 2 ^ d₁) ^ d₂ *
      (N : ℝ) ^ (e_base + α * ((d₁ : ℝ) * (d₂ : ℝ))) := by
    have hpow : B₁ ^ d₂ ≤ (C₁ * 2 ^ d₁) ^ d₂ *
        (N : ℝ) ^ (α * ((d₁ : ℝ) * (d₂ : ℝ))) := by
      calc B₁ ^ d₂
          ≤ (C₁ * 2 ^ d₁ * (N : ℝ) ^ (α * (d₁ : ℝ))) ^ d₂ := by gcongr
        _ = (C₁ * 2 ^ d₁) ^ d₂ * (N : ℝ) ^ (α * ((d₁ : ℝ) * (d₂ : ℝ))) := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (α * (d₁ : ℝ))) d₂,
            ← Real.rpow_mul hNpos.le, mul_assoc]
    calc B_bd ≤ C₂ * B₁ ^ d₂ * (N : ℝ) ^ e_base := hBbd_le
      _ ≤ C₂ * ((C₁ * 2 ^ d₁) ^ d₂ * (N : ℝ) ^ (α * ((d₁ : ℝ) * (d₂ : ℝ)))) *
            (N : ℝ) ^ e_base := by gcongr
      _ = C₂ * (C₁ * 2 ^ d₁) ^ d₂ *
            ((N : ℝ) ^ e_base * (N : ℝ) ^ (α * ((d₁ : ℝ) * (d₂ : ℝ)))) := by ring
      _ = C₂ * (C₁ * 2 ^ d₁) ^ d₂ *
            (N : ℝ) ^ (e_base + α * ((d₁ : ℝ) * (d₂ : ℝ))) := by
        rw [← Real.rpow_add hNpos]
  have h1_le_pow : 1 ≤ (N : ℝ) ^ (e_base + α * ((d₁ : ℝ) * (d₂ : ℝ))) :=
    Real.one_le_rpow hN1 (by positivity)
  have hBmax_pre : B_max ≤ C_tot * (N : ℝ) ^ e_sub := by
    have hadd : B_bd + 1 ≤ (C₂ * (C₁ * 2 ^ d₁) ^ d₂ + 1) *
        (N : ℝ) ^ (e_base + α * ((d₁ : ℝ) * (d₂ : ℝ))) := by
      linarith only [hBbd_rpow, h1_le_pow]
    have hC_le : C₃ * (C₂ * (C₁ * 2 ^ d₁) ^ d₂ + 1) ≤ C_tot := by
      dsimp only [C_tot]; linarith
    calc B_max ≤ C₃ * (N₁ : ℝ) * (B_bd + 1) := hBmax_le
      _ ≤ C₃ * (N : ℝ) ^ α * ((C₂ * (C₁ * 2 ^ d₁) ^ d₂ + 1) *
            (N : ℝ) ^ (e_base + α * ((d₁ : ℝ) * (d₂ : ℝ)))) := by gcongr
      _ = C₃ * (C₂ * (C₁ * 2 ^ d₁) ^ d₂ + 1) *
            ((N : ℝ) ^ α * (N : ℝ) ^ (e_base + α * ((d₁ : ℝ) * (d₂ : ℝ)))) := by ring
      _ = C₃ * (C₂ * (C₁ * 2 ^ d₁) ^ d₂ + 1) * (N : ℝ) ^ e_sub := by
        rw [← Real.rpow_add hNpos]; congr 2; dsimp only [e_sub]; ring
      _ ≤ C_tot * (N : ℝ) ^ e_sub := by gcongr
  exact hBmax_pre.trans (hN₀ N hN).le

/-- **Sublinear-plus-linear exponential prefactor bound**: for `1 ≤ m ≤ N ^ γ`, `σ ≤ 1`,
`c₀ ≤ c`, `0 ≤ c`, and `0 ≤ a`, the quantity `a * (exp (m ^ σ) * exp (c₀ * m) + 1)` is bounded by
`2 * a * exp ((1 + c) * N ^ γ)`. -/
theorem mul_exp_rpow_add_linear_add_one_le
    {a c₀ c σ γ m N : ℝ}
    (ha : 0 ≤ a) (hm : 1 ≤ m) (hσ : σ ≤ 1) (hc₀ : c₀ ≤ c) (hc : 0 ≤ c)
    (hN : 1 ≤ N) (hγ : 0 ≤ γ) (hm_le : m ≤ N ^ γ) :
    a * (Real.exp (m ^ σ) * Real.exp (c₀ * m) + 1) ≤
      2 * a * Real.exp ((1 + c) * N ^ γ) := by
  have hm_nn : 0 ≤ m := le_trans zero_le_one hm
  have h1 : m ^ σ ≤ m := (Real.rpow_le_rpow_of_exponent_le hm hσ).trans_eq (Real.rpow_one m)
  have hexp_bd : m ^ σ + c₀ * m ≤ (1 + c) * N ^ γ := by
    calc m ^ σ + c₀ * m ≤ m + c * m := add_le_add h1 (mul_le_mul_of_nonneg_right hc₀ hm_nn)
      _ = (1 + c) * m := by ring
      _ ≤ (1 + c) * N ^ γ := mul_le_mul_of_nonneg_left hm_le (by linarith only [hc])
  have hNγ_ge1 : (1 : ℝ) ≤ N ^ γ := Real.one_le_rpow hN hγ
  have h1_le_exp : 1 ≤ Real.exp ((1 + c) * N ^ γ) :=
    Real.one_le_exp (mul_nonneg (by linarith only [hc]) (le_trans zero_le_one hNγ_ge1))
  have hsum : Real.exp (m ^ σ) * Real.exp (c₀ * m) + 1 ≤
      2 * Real.exp ((1 + c) * N ^ γ) := by
    rw [← Real.exp_add]
    linarith only [Real.exp_le_exp.2 hexp_bd, h1_le_exp]
  calc a * (Real.exp (m ^ σ) * Real.exp (c₀ * m) + 1)
      ≤ a * (2 * Real.exp ((1 + c) * N ^ γ)) := mul_le_mul_of_nonneg_left hsum ha
    _ = 2 * a * Real.exp ((1 + c) * N ^ γ) := by ring

/-- **Asymptotic Cartan complexity bound**: given power bounds on `B_max`, polynomial-times-
stretched-exponential bounds on `K_S` at exponent `α < γ`, and stretched-exponential bounds on
`K_inv_M` at exponent `γ`, the logarithmic Cartan complexity `D_cart` obeys
`D_cart ≤ (4 + c_M) * N ^ (e_B + γ)` for all sufficiently large `N`. -/
theorem exists_cartan_complexity_le_rpow (p_S : ℕ)
    {C_S C_G C_M c_G c_M α γ e_B : ℝ}
    (hCS : 0 ≤ C_S) (hCG : 0 ≤ C_G) (hCM : 0 ≤ C_M) (hcG : 0 ≤ c_G) (hcM : 0 ≤ c_M)
    (hα : 0 ≤ α) (hαγ : α < γ) (heB0 : 0 ≤ e_B) (heB1 : e_B ≤ 1) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ {B_max K_S K_inv_M D_cart : ℝ},
        1 ≤ B_max → B_max ≤ (N : ℝ) ^ e_B →
        0 ≤ K_S → K_S ≤ C_S * (N : ℝ) ^ p_S * (C_G * Real.exp (c_G * (N : ℝ) ^ α)) →
        0 ≤ K_inv_M → K_inv_M ≤ C_M * Real.exp (c_M * (N : ℝ) ^ γ) →
        D_cart ≤ B_max * (Real.log (max 1 (B_max * K_S)) +
          Real.log (max 1 (B_max * K_inv_M))) + 1 →
        D_cart ≤ (4 + c_M) * (N : ℝ) ^ (e_B + γ) := by
  have hγ : 0 < γ := lt_of_le_of_lt hα hαγ
  obtain ⟨N₁, _, hN₁⟩ := PaperLib.Dynamics.exists_mul_rpow_lt_rpow
    (C := c_G + 1) (by linarith only [hcG]) hαγ
  obtain ⟨N₂, _, hN₂⟩ := PaperLib.Dynamics.exists_poly_lt_exp_rpow
    (C := C_S * C_G + 1) (p := ((p_S + 1 : ℕ) : ℝ)) (c := 1) (γ := γ)
    (by positivity) one_pos hγ
  obtain ⟨N₃, _, hN₃⟩ := PaperLib.Dynamics.exists_poly_lt_exp_rpow
    (C := C_M + 1) (p := 1) (c := 1) (γ := γ)
    (by linarith only [hCM]) one_pos hγ
  refine ⟨max 1 (max N₁ (max N₂ N₃)), le_max_left _ _, fun N hN ↦ ?_⟩
  simp only [max_le_iff] at hN
  rcases hN with ⟨hN1_nat, hN₁', hN₂', hN₃'⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1_nat
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  intro B_max K_S K_inv_M D_cart hB_ge1 hB_ub hKS_nn hKS_ub hKM_nn hKM_ub hD_ub
  have hB_nn : 0 ≤ B_max := le_trans zero_le_one hB_ge1
  have hB_le_N : B_max ≤ (N : ℝ) :=
    hB_ub.trans ((Real.rpow_le_rpow_of_exponent_le hN1 heB1).trans_eq (Real.rpow_one _))
  have hBKS_le : B_max * K_S ≤ Real.exp (2 * (N : ℝ) ^ γ) := by
    have hα_le_γ : c_G * (N : ℝ) ^ α ≤ (N : ℝ) ^ γ := by
      have h1 : c_G * (N : ℝ) ^ α ≤ (c_G + 1) * (N : ℝ) ^ α := by
        have := (Real.rpow_pos_of_pos hNpos α).le
        nlinarith only [this]
      exact h1.trans (hN₁ N hN₁').le
    have hpoly : (C_S * C_G + 1) * (N : ℝ) ^ (p_S + 1) ≤ Real.exp ((N : ℝ) ^ γ) := by
      have h' := (hN₂ N hN₂').le
      rw [Real.rpow_natCast, one_mul] at h'
      exact h'
    have h1 : B_max * K_S ≤
        ((C_S * C_G + 1) * (N : ℝ) ^ (p_S + 1)) * Real.exp ((N : ℝ) ^ γ) := by
      have hC_le : C_S * C_G ≤ C_S * C_G + 1 := by linarith
      calc B_max * K_S
          ≤ (N : ℝ) * (C_S * (N : ℝ) ^ p_S * (C_G * Real.exp (c_G * (N : ℝ) ^ α))) :=
            mul_le_mul hB_le_N hKS_ub hKS_nn hNpos.le
        _ = (C_S * C_G) * ((N : ℝ) * (N : ℝ) ^ p_S) * Real.exp (c_G * (N : ℝ) ^ α) := by ring
        _ = (C_S * C_G) * (N : ℝ) ^ (p_S + 1) * Real.exp (c_G * (N : ℝ) ^ α) := by
          rw [pow_succ']
        _ ≤ (C_S * C_G + 1) * (N : ℝ) ^ (p_S + 1) * Real.exp ((N : ℝ) ^ γ) := by
          gcongr
    exact h1.trans ((mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, two_mul]))
  have hlogKS : Real.log (max 1 (B_max * K_S)) ≤ 2 * (N : ℝ) ^ γ :=
    (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (max_le (Real.one_le_exp (by positivity)) hBKS_le)).trans_eq (Real.log_exp _)
  have hBKM_le : B_max * K_inv_M ≤ Real.exp ((1 + c_M) * (N : ℝ) ^ γ) := by
    have hpoly : (C_M + 1) * (N : ℝ) ≤ Real.exp ((N : ℝ) ^ γ) := by
      have h' := (hN₃ N hN₃').le
      rw [Real.rpow_one, one_mul] at h'
      exact h'
    have h1 : B_max * K_inv_M ≤ ((C_M + 1) * (N : ℝ)) * Real.exp (c_M * (N : ℝ) ^ γ) := by
      have hC_le : C_M ≤ C_M + 1 := by linarith
      calc B_max * K_inv_M
          ≤ (N : ℝ) * (C_M * Real.exp (c_M * (N : ℝ) ^ γ)) :=
            mul_le_mul hB_le_N hKM_ub hKM_nn hNpos.le
        _ = (C_M * (N : ℝ)) * Real.exp (c_M * (N : ℝ) ^ γ) := by ring
        _ ≤ ((C_M + 1) * (N : ℝ)) * Real.exp (c_M * (N : ℝ) ^ γ) := by gcongr
    exact h1.trans ((mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring))
  have hlogKM : Real.log (max 1 (B_max * K_inv_M)) ≤ (1 + c_M) * (N : ℝ) ^ γ :=
    (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (max_le (Real.one_le_exp (by positivity)) hBKM_le)).trans_eq (Real.log_exp _)
  have h1_le_pow : (1 : ℝ) ≤ (N : ℝ) ^ (e_B + γ) :=
    Real.one_le_rpow hN1 (add_nonneg heB0 hγ.le)
  have h3_nn : 0 ≤ 3 + c_M := by linarith only [hcM]
  calc D_cart
      ≤ B_max * (2 * (N : ℝ) ^ γ + (1 + c_M) * (N : ℝ) ^ γ) + 1 :=
        hD_ub.trans (add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add hlogKS hlogKM) hB_nn) le_rfl)
    _ = (3 + c_M) * (B_max * (N : ℝ) ^ γ) + 1 := by ring
    _ ≤ (3 + c_M) * ((N : ℝ) ^ e_B * (N : ℝ) ^ γ) + (N : ℝ) ^ (e_B + γ) := by gcongr
    _ = (4 + c_M) * (N : ℝ) ^ (e_B + γ) := by rw [← Real.rpow_add hNpos]; ring

/-- **Asymptotic Schur-block operator norm bound**: whenever the good-region resolvent bound `K_G`,
bad-block count `B_max`, and Cartan complexity `D_cart` grow strictly below the target exponent
`σ₁` with `0 ≤ θ < 1` and `e_B ≤ 1`, the assembled Schur-block estimate satisfies
`(2 * N + 1) * K_tot ≤ exp (N ^ σ₁)` for all sufficiently large `N`. -/
theorem exists_schurBlock_bound_le_exp
    {C₁ c_base C_G c_G C_D θ α e_B e_D σ₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hcbase : 0 ≤ c_base) (hCG : 0 ≤ C_G) (hcG : 0 ≤ c_G) (hCD : 0 ≤ C_D)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hα0 : 0 ≤ α) (hασ₁ : α < σ₁)
    (heB0 : 0 ≤ e_B) (heB1 : e_B ≤ 1) (heBσ₁ : e_B < σ₁)
    (heD0 : 0 ≤ e_D) (heDσ₁ : e_D < σ₁) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ {K_G B_max D_cart K_tot : ℝ},
        0 ≤ K_G → K_G ≤ C_G * Real.exp (c_G * (N : ℝ) ^ α) →
        0 ≤ B_max → B_max ≤ (N : ℝ) ^ e_B →
        0 ≤ D_cart → D_cart ≤ C_D * (N : ℝ) ^ e_D →
        K_tot ≤ 2 * K_G + (1 + (2 * (N : ℝ) + 1) * C₁ * (2 * K_G)) ^ 2 * B_max ^ 2 *
          Real.exp (D_cart + θ * (N : ℝ) ^ σ₁ + c_base * B_max) →
        (2 * (N : ℝ) + 1) * K_tot ≤ Real.exp ((N : ℝ) ^ σ₁) := by
  let δ : ℝ := (1 - θ) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith only [hθ1]
  have hσ₁ : 0 < σ₁ := lt_of_le_of_lt hα0 hασ₁
  let C_tot : ℝ := 3 * (2 * C_G + (1 + 6 * C₁ * C_G) ^ 2)
  have hCtot_pos : 0 < C_tot := by dsimp only [C_tot]; positivity
  obtain ⟨N₁, _, hN₁⟩ := PaperLib.Dynamics.exists_mul_rpow_lt_rpow
    (C := (2 * c_G + 1) / δ) (by positivity) hασ₁
  obtain ⟨N₂, _, hN₂⟩ := PaperLib.Dynamics.exists_mul_rpow_lt_rpow
    (C := (C_D + 1) / δ) (by positivity) heDσ₁
  obtain ⟨N₃, _, hN₃⟩ := PaperLib.Dynamics.exists_mul_rpow_lt_rpow
    (C := (c_base + 1) / δ) (by positivity) heBσ₁
  obtain ⟨N₄, _, hN₄⟩ := PaperLib.Dynamics.exists_poly_lt_exp_rpow
    (C := C_tot) (p := 5) (c := δ) (γ := σ₁) hCtot_pos hδ hσ₁
  refine ⟨max 1 (max (max N₁ N₂) (max N₃ N₄)), le_max_left _ _, fun N hN ↦ ?_⟩
  simp only [max_le_iff] at hN
  rcases hN with ⟨hN1_nat, ⟨hN₁', hN₂'⟩, ⟨hN₃', hN₄'⟩⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1_nat
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  intro K_G B_max D_cart K_tot hKG_nn hKG_ub hB_nn hB_ub hD_nn hD_ub hKtot_ub
  have h2N_le : 2 * (N : ℝ) + 1 ≤ 3 * (N : ℝ) := by linarith only [hN1]
  have hB_le_N : B_max ≤ (N : ℝ) :=
    hB_ub.trans ((Real.rpow_le_rpow_of_exponent_le hN1 heB1).trans_eq (Real.rpow_one _))
  have hcG_nn : 0 ≤ c_G * (N : ℝ) ^ α := mul_nonneg hcG (Real.rpow_pos_of_pos hNpos α).le
  have hExpG_ge1 : 1 ≤ Real.exp (c_G * (N : ℝ) ^ α) := Real.one_le_exp hcG_nn
  have hExpG_le2 : Real.exp (c_G * (N : ℝ) ^ α) ≤ Real.exp (2 * c_G * (N : ℝ) ^ α) :=
    Real.exp_le_exp.2 (by linarith only [hcG_nn])
  have hExpS_ge1 : 1 ≤ Real.exp (D_cart + θ * (N : ℝ) ^ σ₁ + c_base * B_max) :=
    Real.one_le_exp (add_nonneg
      (add_nonneg hD_nn (mul_nonneg hθ0 (Real.rpow_pos_of_pos hNpos _).le))
      (mul_nonneg hcbase hB_nn))
  have hpre2 : (1 + (2 * (N : ℝ) + 1) * C₁ * (2 * K_G)) ^ 2 * B_max ^ 2 ≤
      (1 + 6 * C₁ * C_G) ^ 2 * (N : ℝ) ^ 4 * Real.exp (2 * c_G * (N : ℝ) ^ α) := by
    have h1 : 1 + (2 * (N : ℝ) + 1) * C₁ * (2 * K_G) ≤
        (1 + 6 * C₁ * C_G) * (N : ℝ) * Real.exp (c_G * (N : ℝ) ^ α) := by
      have hN_exp : (1 : ℝ) ≤ (N : ℝ) * Real.exp (c_G * (N : ℝ) ^ α) :=
        one_le_mul_of_one_le_of_one_le hN1 hExpG_ge1
      have hprod : (2 * (N : ℝ) + 1) * C₁ * (2 * K_G) ≤
          6 * C₁ * C_G * (N : ℝ) * Real.exp (c_G * (N : ℝ) ^ α) := by
        calc (2 * (N : ℝ) + 1) * C₁ * (2 * K_G)
            ≤ (3 * (N : ℝ)) * C₁ * (2 * (C_G * Real.exp (c_G * (N : ℝ) ^ α))) := by gcongr
          _ = 6 * C₁ * C_G * (N : ℝ) * Real.exp (c_G * (N : ℝ) ^ α) := by ring
      linarith only [hN_exp, hprod]
    have hsq : (1 + (2 * (N : ℝ) + 1) * C₁ * (2 * K_G)) ^ 2 ≤
        (1 + 6 * C₁ * C_G) ^ 2 * (N : ℝ) ^ 2 * Real.exp (2 * c_G * (N : ℝ) ^ α) := by
      calc (1 + (2 * (N : ℝ) + 1) * C₁ * (2 * K_G)) ^ 2
          ≤ ((1 + 6 * C₁ * C_G) * (N : ℝ) * Real.exp (c_G * (N : ℝ) ^ α)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = (1 + 6 * C₁ * C_G) ^ 2 * (N : ℝ) ^ 2 * Real.exp (2 * c_G * (N : ℝ) ^ α) := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    have hB2 : B_max ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hB_nn hB_le_N 2
    calc (1 + (2 * (N : ℝ) + 1) * C₁ * (2 * K_G)) ^ 2 * B_max ^ 2
        ≤ ((1 + 6 * C₁ * C_G) ^ 2 * (N : ℝ) ^ 2 * Real.exp (2 * c_G * (N : ℝ) ^ α)) *
            (N : ℝ) ^ 2 := by gcongr
      _ = (1 + 6 * C₁ * C_G) ^ 2 * (N : ℝ) ^ 4 * Real.exp (2 * c_G * (N : ℝ) ^ α) := by ring
  have hpre1 : 2 * K_G ≤ 2 * C_G * (N : ℝ) ^ 4 * Real.exp (2 * c_G * (N : ℝ) ^ α) *
      Real.exp (D_cart + θ * (N : ℝ) ^ σ₁ + c_base * B_max) := by
    have hN4 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1
    calc 2 * K_G
        ≤ 2 * C_G * Real.exp (c_G * (N : ℝ) ^ α) := by linarith only [hKG_ub]
      _ ≤ 2 * C_G * Real.exp (2 * c_G * (N : ℝ) ^ α) := by gcongr
      _ = 2 * C_G * Real.exp (2 * c_G * (N : ℝ) ^ α) * 1 := (mul_one _).symm
      _ ≤ 2 * C_G * Real.exp (2 * c_G * (N : ℝ) ^ α) * ((N : ℝ) ^ 4 *
            Real.exp (D_cart + θ * (N : ℝ) ^ σ₁ + c_base * B_max)) := by
          gcongr; exact one_le_mul_of_one_le_of_one_le hN4 hExpS_ge1
      _ = _ := by ring
  have hKtot_sum : K_tot ≤ (2 * C_G + (1 + 6 * C₁ * C_G) ^ 2) * (N : ℝ) ^ 4 *
      Real.exp (2 * c_G * (N : ℝ) ^ α) *
      Real.exp (D_cart + θ * (N : ℝ) ^ σ₁ + c_base * B_max) := by
    have hterm2 := mul_le_mul_of_nonneg_right hpre2 (zero_le_one.trans hExpS_ge1)
    linarith only [hKtot_ub, hpre1, hterm2]
  have hKtot_bd : (2 * (N : ℝ) + 1) * K_tot ≤ (C_tot * (N : ℝ) ^ 5) *
      Real.exp (2 * c_G * (N : ℝ) ^ α + D_cart + θ * (N : ℝ) ^ σ₁ + c_base * B_max) := by
    have h2N_pos : 0 ≤ 2 * (N : ℝ) + 1 := by positivity
    have hrhs_nn : 0 ≤ (2 * C_G + (1 + 6 * C₁ * C_G) ^ 2) * (N : ℝ) ^ 4 *
        Real.exp (2 * c_G * (N : ℝ) ^ α) *
        Real.exp (D_cart + θ * (N : ℝ) ^ σ₁ + c_base * B_max) := by positivity
    calc (2 * (N : ℝ) + 1) * K_tot
        ≤ (2 * (N : ℝ) + 1) * ((2 * C_G + (1 + 6 * C₁ * C_G) ^ 2) * (N : ℝ) ^ 4 *
            Real.exp (2 * c_G * (N : ℝ) ^ α) *
            Real.exp (D_cart + θ * (N : ℝ) ^ σ₁ + c_base * B_max)) :=
          mul_le_mul_of_nonneg_left hKtot_sum h2N_pos
      _ ≤ (3 * (N : ℝ)) * ((2 * C_G + (1 + 6 * C₁ * C_G) ^ 2) * (N : ℝ) ^ 4 *
            Real.exp (2 * c_G * (N : ℝ) ^ α) *
            Real.exp (D_cart + θ * (N : ℝ) ^ σ₁ + c_base * B_max)) :=
          mul_le_mul_of_nonneg_right h2N_le hrhs_nn
      _ = (C_tot * (N : ℝ) ^ 5) * Real.exp (2 * c_G * (N : ℝ) ^ α + D_cart +
            θ * (N : ℝ) ^ σ₁ + c_base * B_max) := by
        rw [mul_assoc _ (Real.exp (2 * c_G * (N : ℝ) ^ α)), ← Real.exp_add]
        dsimp only [C_tot]; ring_nf
  have hpoly_e : C_tot * (N : ℝ) ^ 5 ≤ Real.exp (δ * (N : ℝ) ^ σ₁) := by
    have h' := (hN₄ N hN₄').le
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h'
    exact h'
  have h2cG : 2 * c_G * (N : ℝ) ^ α ≤ δ * (N : ℝ) ^ σ₁ := by
    have h1 : (2 * c_G + 1) * (N : ℝ) ^ α < δ * (N : ℝ) ^ σ₁ := by
      have hmul := mul_lt_mul_of_pos_left (hN₁ N hN₁') hδ
      rwa [show δ * ((2 * c_G + 1) / δ * (N : ℝ) ^ α) = (2 * c_G + 1) * (N : ℝ) ^ α by
        field_simp [hδ.ne']] at hmul
    have hα_nn : 0 ≤ (N : ℝ) ^ α := (Real.rpow_pos_of_pos hNpos α).le
    nlinarith only [h1, hα_nn]
  have hD_le : D_cart ≤ δ * (N : ℝ) ^ σ₁ := by
    have h1 : (C_D + 1) * (N : ℝ) ^ e_D < δ * (N : ℝ) ^ σ₁ := by
      have hmul := mul_lt_mul_of_pos_left (hN₂ N hN₂') hδ
      rwa [show δ * ((C_D + 1) / δ * (N : ℝ) ^ e_D) = (C_D + 1) * (N : ℝ) ^ e_D by
        field_simp [hδ.ne']] at hmul
    have heD_nn : 0 ≤ (N : ℝ) ^ e_D := le_trans zero_le_one (Real.one_le_rpow hN1 heD0)
    nlinarith only [hD_ub, h1, heD_nn]
  have hcB_le : c_base * B_max ≤ δ * (N : ℝ) ^ σ₁ := by
    have h1 : (c_base + 1) * (N : ℝ) ^ e_B < δ * (N : ℝ) ^ σ₁ := by
      have hmul := mul_lt_mul_of_pos_left (hN₃ N hN₃') hδ
      rwa [show δ * ((c_base + 1) / δ * (N : ℝ) ^ e_B) = (c_base + 1) * (N : ℝ) ^ e_B by
        field_simp [hδ.ne']] at hmul
    have h2 : c_base * B_max ≤ c_base * (N : ℝ) ^ e_B := mul_le_mul_of_nonneg_left hB_ub hcbase
    have heB_nn : 0 ≤ (N : ℝ) ^ e_B := le_trans zero_le_one (Real.one_le_rpow hN1 heB0)
    nlinarith only [h2, h1, heB_nn]
  have hexp_sum : 2 * c_G * (N : ℝ) ^ α + D_cart + θ * (N : ℝ) ^ σ₁ + c_base * B_max ≤
      (θ + 3 * δ) * (N : ℝ) ^ σ₁ := by
    linarith only [h2cG, hD_le, hcB_le]
  have hcomb : δ * (N : ℝ) ^ σ₁ + (θ + 3 * δ) * (N : ℝ) ^ σ₁ = (N : ℝ) ^ σ₁ := by
    dsimp only [δ]; ring
  exact hKtot_bd.trans ((mul_le_mul hpoly_e (Real.exp_le_exp.2 hexp_sum)
    (Real.exp_pos _).le (Real.exp_pos _).le).trans
    ((Real.exp_add _ _).symm.trans_le (Real.exp_le_exp.2 hcomb.le)))

/-- **Subscale exponential decay dominates stretched-exponential growth**: if `σ₁ < 1 - α * p` and
`rate ≥ c_rate * (1 / N₁) ^ p` for a subscale `1 ≤ N₁ ≤ N ^ α`, then any `K ≤ exp (N ^ σ₁)`
satisfies `K * exp (-rate * N) ≤ 1` for all sufficiently large `N`. -/
theorem exists_exp_rpow_mul_exp_neg_subscale_le_one
    {σ₁ α p c_rate : ℝ}
    (hc_rate : 0 < c_rate) (hp : 0 ≤ p) (hα : 0 ≤ α) (hexp : σ₁ < 1 - α * p) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ {N₁ : ℕ} {K rate : ℝ},
        1 ≤ N₁ → (N₁ : ℝ) ≤ (N : ℝ) ^ α →
        0 ≤ K → K ≤ Real.exp ((N : ℝ) ^ σ₁) →
        c_rate * (1 / (N₁ : ℝ)) ^ p ≤ rate →
        K * Real.exp (-rate * (N : ℝ)) ≤ 1 := by
  obtain ⟨N₀, hN₀_ge1, hN₀⟩ := PaperLib.Dynamics.exists_mul_rpow_lt_rpow
    (C := 1 / c_rate) (one_div_pos.2 hc_rate) hexp
  refine ⟨N₀, hN₀_ge1, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN₀_ge1.trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hNα_nn : (0 : ℝ) ≤ (N : ℝ) ^ α := le_trans zero_le_one (Real.one_le_rpow hN1 hα)
  intro N₁ K rate hN1_ge1 hN1_ub _ hK_ub hrate_lb
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN1_ge1
  have hrate_rpow : c_rate * (N : ℝ) ^ (-(α * p)) ≤ rate := by
    have hrp := Real.rpow_le_rpow (one_div_nonneg.2 hNα_nn)
      (one_div_le_one_div_of_le hN1_pos hN1_ub) hp
    rw [one_div, ← Real.rpow_neg hNpos.le, ← Real.rpow_mul hNpos.le, neg_mul] at hrp
    exact (mul_le_mul_of_nonneg_left hrp hc_rate.le).trans hrate_lb
  have hlt : (N : ℝ) ^ σ₁ < c_rate * (N : ℝ) ^ (1 - α * p) := by
    have hmul := mul_lt_mul_of_pos_left (hN₀ N hN) hc_rate
    rwa [show c_rate * (1 / c_rate * (N : ℝ) ^ σ₁) = (N : ℝ) ^ σ₁ by
      field_simp [hc_rate.ne']] at hmul
  have hN_eq : (N : ℝ) ^ (-(α * p)) * (N : ℝ) = (N : ℝ) ^ (1 - α * p) := by
    nth_rw 2 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos]
    congr 1; ring
  have hrate_N : (N : ℝ) ^ σ₁ ≤ rate * (N : ℝ) := by
    calc (N : ℝ) ^ σ₁
        ≤ c_rate * (N : ℝ) ^ (1 - α * p) := hlt.le
      _ = (c_rate * (N : ℝ) ^ (-(α * p))) * (N : ℝ) := by rw [← hN_eq]; ring
      _ ≤ rate * (N : ℝ) := mul_le_mul_of_nonneg_right hrate_rpow hNpos.le
  exact (mul_le_mul_of_nonneg_right hK_ub (Real.exp_pos _).le).trans
    ((Real.exp_add _ _).symm.trans_le (Real.exp_le_one_iff.2 (by linarith only [hrate_N])))

end PaperLib.Analysis.LongRangeQuantumDynamics
