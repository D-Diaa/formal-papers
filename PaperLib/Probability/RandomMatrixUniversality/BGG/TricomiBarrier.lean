/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.BarrierProfiles
public import PaperLib.Probability.RandomMatrixUniversality.BGG.DiscreteOpBound
public import PaperLib.Probability.RandomMatrixUniversality.BGG.FarFieldProfile

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Explicit Tricomi Far-Field + Fractional Barrier Construction

Assembles the super- and sub-barrier profiles
`ψ_σ(t) := C_0 + barrierFn c_b y_* y^* t + σ * farPhi w_L w_R S_far y y' y_s t`
(`σ ∈ {-1, +1}`) for the Dyson block comparison operator `blockDiscreteOp` on `rigidBlockDomain`.

Geometry around the block `[y_L, y_R]` (where `y_L = y_s (blockLeftIdx ha hN)` and
`y_R = y_s (blockRightIdx hN)`):
* `s_L := y_L - L_0`, `s_R := y_R + L_0` (continuum operator window)
* `w_L := y_L - 2 * L_0`, `w_R := y_R + 2 * L_0` (Tricomi `farPhi` window)
* `y_* := y_L - 4 * L_0`, `y^* := y_R + 4 * L_0` (fractional `barrierFn` window)
* `S_far := {r : BlockExt N a K | y_s r ≤ y_L - 3 * L_0 ∨ y_R + 3 * L_0 ≤ y_s r}`

Adding the constant shift `C_0 = 2 * Δ_b + 2 * K₀_f * M_far + Δ₀ * K₁_f * M_far / L_0`
(`O_κ(M_far)`) gives three exact miracles simultaneously:
1. `blockDiscreteOp y_s (fun _ ↦ C_0) 0 0 u k` equals
   `(N / 2) * C_0 + ∑ r, C_0 / (u k - y_s r)² ≥ 0` with **zero** Riemann-sum error.
2. The `C_0 / (u k - y_s r)²` sum dominates EVERY near-exterior term
   `|y' r - y r| / (u k - y_s r)²` and every interior-strip `|farPhi (y_s r)| / (u k - y_s r)²`
   **term by term**, eliminating all boundary-collision singularities near `y_L` and `y_R`.
3. `0 ≤ ψ_σ t` and `Δ₀ * |ψ_σ' t| ≤ ψ_σ t` hold EVERYWHERE on `[s_L, s_R]`, matching
   `BlockScore.wallDerivTerm_nonneg` for both `ψ_+` and `ψ_-` simultaneously!
-/

public section
noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability Topology

namespace ProbabilityTheory

/-! ### 1. Explicit `κ'`-dependent barrier constants -/

/-- Lower bound `ρ₀(κ') = √(2 c) / (2 π)` on `stdSemicircleDensity` over `[-2 + c, 2 - c]`
where `c = κ' * π / 4`. -/
def tricomiRhoLow (κ' : ℝ) : ℝ :=
  Real.sqrt (2 * (κ' * Real.pi / 4)) / (2 * Real.pi)

/-- Definitional expansion of `ProbabilityTheory.tricomiRhoLow`. -/
theorem tricomiRhoLow_def (κ' : ℝ) :
    tricomiRhoLow κ' = Real.sqrt (2 * (κ' * Real.pi / 4)) / (2 * Real.pi) := (rfl)

/-- First density derivative bound `r₁` for margin `c = κ' * π / 4`. -/
def rhoB1 (κ' : ℝ) : ℝ :=
  1 / (Real.pi * Real.sqrt (2 * (κ' * Real.pi / 4)))

/-- Definitional expansion of `ProbabilityTheory.rhoB1`. -/
theorem rhoB1_def (κ' : ℝ) :
    rhoB1 κ' = 1 / (Real.pi * Real.sqrt (2 * (κ' * Real.pi / 4))) := (rfl)

/-- Second density derivative bound `r₂` for margin `c = κ' * π / 4`. -/
def rhoB2 (κ' : ℝ) : ℝ :=
  1 / (Real.pi * (κ' * Real.pi / 4) * Real.sqrt (2 * (κ' * Real.pi / 4)))

/-- Definitional expansion of `ProbabilityTheory.rhoB2`. -/
theorem rhoB2_def (κ' : ℝ) :
    rhoB2 κ' =
      1 / (Real.pi * (κ' * Real.pi / 4) * Real.sqrt (2 * (κ' * Real.pi / 4))) := (rfl)

/-- Third density derivative bound `r₃` for margin `c = κ' * π / 4`. -/
def rhoB3 (κ' : ℝ) : ℝ :=
  3 / (Real.pi * (κ' * Real.pi / 4) ^ 2 * Real.sqrt (2 * (κ' * Real.pi / 4)))

/-- Definitional expansion of `ProbabilityTheory.rhoB3`. -/
theorem rhoB3_def (κ' : ℝ) :
    rhoB3 κ' =
      3 / (Real.pi * (κ' * Real.pi / 4) ^ 2 * Real.sqrt (2 * (κ' * Real.pi / 4))) := (rfl)

/-- Explicit `0`-th order `divRho` constant `1 / ρ₀`. -/
def tricomiDivK0 (κ' : ℝ) : ℝ := 1 / tricomiRhoLow κ'

/-- Definitional expansion of `ProbabilityTheory.tricomiDivK0`. -/
theorem tricomiDivK0_def (κ' : ℝ) : tricomiDivK0 κ' = 1 / tricomiRhoLow κ' := (rfl)

/-- Explicit `1`-st order `divRho` constant for relative derivative multiplier `A₁`. -/
def tricomiDivK1 (κ' A₁ : ℝ) : ℝ :=
  A₁ / tricomiRhoLow κ' + 4 * rhoB1 κ' / tricomiRhoLow κ' ^ 2

/-- Definitional expansion of `ProbabilityTheory.tricomiDivK1`. -/
theorem tricomiDivK1_def (κ' A₁ : ℝ) :
    tricomiDivK1 κ' A₁ =
      A₁ / tricomiRhoLow κ' + 4 * rhoB1 κ' / tricomiRhoLow κ' ^ 2 := (rfl)

/-- Explicit `2`-nd order `divRho` constant for relative multipliers `(A₁, A₂)`. -/
def tricomiDivK2 (κ' A₁ A₂ : ℝ) : ℝ :=
  A₂ / tricomiRhoLow κ' + 8 * A₁ * rhoB1 κ' / tricomiRhoLow κ' ^ 2 +
    16 * rhoB2 κ' / tricomiRhoLow κ' ^ 2 + 32 * rhoB1 κ' ^ 2 / tricomiRhoLow κ' ^ 3

/-- Definitional expansion of `ProbabilityTheory.tricomiDivK2`. -/
theorem tricomiDivK2_def (κ' A₁ A₂ : ℝ) :
    tricomiDivK2 κ' A₁ A₂ =
      A₂ / tricomiRhoLow κ' + 8 * A₁ * rhoB1 κ' / tricomiRhoLow κ' ^ 2 +
        16 * rhoB2 κ' / tricomiRhoLow κ' ^ 2 + 32 * rhoB1 κ' ^ 2 / tricomiRhoLow κ' ^ 3 := (rfl)

/-- Explicit `3`-rd order `divRho` constant for relative multipliers `(A₁, A₂, A₃)`. -/
def tricomiDivK3 (κ' A₁ A₂ A₃ : ℝ) : ℝ :=
  A₃ / tricomiRhoLow κ' + 12 * A₂ * rhoB1 κ' / tricomiRhoLow κ' ^ 2 +
    48 * A₁ * rhoB2 κ' / tricomiRhoLow κ' ^ 2 +
    96 * A₁ * rhoB1 κ' ^ 2 / tricomiRhoLow κ' ^ 3 +
    64 * rhoB3 κ' / tricomiRhoLow κ' ^ 2 +
    384 * rhoB1 κ' * rhoB2 κ' / tricomiRhoLow κ' ^ 3 +
    384 * rhoB1 κ' ^ 3 / tricomiRhoLow κ' ^ 4

/-- Definitional expansion of `ProbabilityTheory.tricomiDivK3`. -/
theorem tricomiDivK3_def (κ' A₁ A₂ A₃ : ℝ) :
    tricomiDivK3 κ' A₁ A₂ A₃ =
      A₃ / tricomiRhoLow κ' + 12 * A₂ * rhoB1 κ' / tricomiRhoLow κ' ^ 2 +
        48 * A₁ * rhoB2 κ' / tricomiRhoLow κ' ^ 2 +
        96 * A₁ * rhoB1 κ' ^ 2 / tricomiRhoLow κ' ^ 3 +
        64 * rhoB3 κ' / tricomiRhoLow κ' ^ 2 +
        384 * rhoB1 κ' * rhoB2 κ' / tricomiRhoLow κ' ^ 3 +
        384 * rhoB1 κ' ^ 3 / tricomiRhoLow κ' ^ 4 := (rfl)

/-- Explicit `farGAbs` upper envelope `M_far` from `farGAbs_le`. -/
def tricomiFarEnv (N : ℕ) (κ' τ Δ_b : ℝ) : ℝ :=
  (12 / Real.pi) * Δ_b +
    480 / (Real.pi * (κ' * Real.pi / 16) ^ 2) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)

/-- Definitional expansion of `ProbabilityTheory.tricomiFarEnv`. -/
theorem tricomiFarEnv_def (N : ℕ) (κ' τ Δ_b : ℝ) :
    tricomiFarEnv N κ' τ Δ_b =
      (12 / Real.pi) * Δ_b +
        480 / (Real.pi * (κ' * Real.pi / 16) ^ 2) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := (rfl)

/-- Explicit constant shift `C_0` ensuring strict positivity, near-exterior domination, and wall
compatibility of both `ψ_+` and `ψ_-`. -/
def tricomiShiftC0 (κ' Δ_b M_far Δ₀ L_0 : ℝ) : ℝ :=
  2 * Δ_b + 2 * tricomiDivK0 κ' * M_far + Δ₀ * tricomiDivK1 κ' 2 * M_far / L_0

/-- Definitional expansion of `ProbabilityTheory.tricomiShiftC0`. -/
theorem tricomiShiftC0_def (κ' Δ_b M_far Δ₀ L_0 : ℝ) :
    tricomiShiftC0 κ' Δ_b M_far Δ₀ L_0 =
      2 * Δ_b + 2 * tricomiDivK0 κ' * M_far + Δ₀ * tricomiDivK1 κ' 2 * M_far / L_0 := (rfl)

/-- Explicit bulk error multiplier `tricomiErrBulk κ'` combining `farPhi` and `barrierFn`. -/
def tricomiErrBulk (κ' : ℝ) : ℝ :=
  4 * (3776 * tricomiDivK0 κ' + 544 * tricomiDivK1 κ' 2 +
        3 * tricomiDivK2 κ' 2 5 + tricomiDivK3 κ' 2 5 18) +
    128 * (3776 * tricomiDivK0 κ' + 544 * tricomiDivK1 κ' (1 / 4) +
        3 * tricomiDivK2 κ' (1 / 4) (5 / 16) + tricomiDivK3 κ' (1 / 4) (5 / 16) (45 / 64))

/-- Definitional expansion of `ProbabilityTheory.tricomiErrBulk`. -/
theorem tricomiErrBulk_def (κ' : ℝ) :
    tricomiErrBulk κ' =
      4 * (3776 * tricomiDivK0 κ' + 544 * tricomiDivK1 κ' 2 +
            3 * tricomiDivK2 κ' 2 5 + tricomiDivK3 κ' 2 5 18) +
        128 * (3776 * tricomiDivK0 κ' + 544 * tricomiDivK1 κ' (1 / 4) +
            3 * tricomiDivK2 κ' (1 / 4) (5 / 16) +
            tricomiDivK3 κ' (1 / 4) (5 / 16) (45 / 64)) := (rfl)

/-- Explicit edge error multiplier `tricomiErrEdge κ'` combining `farPhi` and `barrierFn`. -/
def tricomiErrEdge (κ' : ℝ) : ℝ :=
  (32 * tricomiDivK0 κ' / (κ' * Real.pi / 16) + 8 * tricomiDivK1 κ' 2 +
      128 * (32 * tricomiDivK0 κ' / (κ' * Real.pi / 16) + 4 * tricomiDivK1 κ' (1 / 4))) /
    (κ' * Real.pi / 16) ^ 2

/-- Definitional expansion of `ProbabilityTheory.tricomiErrEdge`. -/
theorem tricomiErrEdge_def (κ' : ℝ) :
    tricomiErrEdge κ' =
      (32 * tricomiDivK0 κ' / (κ' * Real.pi / 16) + 8 * tricomiDivK1 κ' 2 +
          128 * (32 * tricomiDivK0 κ' / (κ' * Real.pi / 16) + 4 * tricomiDivK1 κ' (1 / 4))) /
        (κ' * Real.pi / 16) ^ 2 := (rfl)

/-! ### 2. Signed Tricomi + fractional barrier profile `ψ_σ` -/

/-- Signed barrier profile `ψ_σ(t) = C_0 + barrierFn c_b y_* y^* t + σ * farPhi ... t`.
Set `σ = 1` for the super-barrier `ψ_+` and `σ = -1` for the sub-barrier `ψ_-`. -/
def tricomiBarrierFn {N a K : ℕ} (σ C_0 c_b yL' yR' w_L w_R : ℝ)
    (S_far : Finset (BlockExt N a K)) (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) : ℝ :=
  C_0 + barrierFn c_b yL' yR' t + σ * farPhi w_L w_R S_far y y' y_s t

/-- Definitional expansion of `ProbabilityTheory.tricomiBarrierFn`. -/
theorem tricomiBarrierFn_def {N a K : ℕ} (σ C_0 c_b yL' yR' w_L w_R : ℝ)
    (S_far : Finset (BlockExt N a K)) (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) :
    tricomiBarrierFn σ C_0 c_b yL' yR' w_L w_R S_far y y' y_s t =
      C_0 + barrierFn c_b yL' yR' t + σ * farPhi w_L w_R S_far y y' y_s t := (rfl)

/-- First derivative of `tricomiBarrierFn`. -/
def tricomiBarrierDeriv {N a K : ℕ} (σ c_b yL' yR' w_L w_R : ℝ)
    (S_far : Finset (BlockExt N a K)) (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) : ℝ :=
  barrierDeriv c_b yL' yR' t + σ * farPhiDeriv w_L w_R S_far y y' y_s t

/-- Definitional expansion of `ProbabilityTheory.tricomiBarrierDeriv`. -/
theorem tricomiBarrierDeriv_def {N a K : ℕ} (σ c_b yL' yR' w_L w_R : ℝ)
    (S_far : Finset (BlockExt N a K)) (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) :
    tricomiBarrierDeriv σ c_b yL' yR' w_L w_R S_far y y' y_s t =
      barrierDeriv c_b yL' yR' t + σ * farPhiDeriv w_L w_R S_far y y' y_s t := (rfl)

/-- Second derivative of `tricomiBarrierFn`. -/
def tricomiBarrierDeriv2 {N a K : ℕ} (σ c_b yL' yR' w_L w_R : ℝ)
    (S_far : Finset (BlockExt N a K)) (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) : ℝ :=
  barrierDeriv2 c_b yL' yR' t + σ * farPhiDeriv2 w_L w_R S_far y y' y_s t

/-- Definitional expansion of `ProbabilityTheory.tricomiBarrierDeriv2`. -/
theorem tricomiBarrierDeriv2_def {N a K : ℕ} (σ c_b yL' yR' w_L w_R : ℝ)
    (S_far : Finset (BlockExt N a K)) (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) :
    tricomiBarrierDeriv2 σ c_b yL' yR' w_L w_R S_far y y' y_s t =
      barrierDeriv2 c_b yL' yR' t + σ * farPhiDeriv2 w_L w_R S_far y y' y_s t := (rfl)

/-- Third derivative of `tricomiBarrierFn`. -/
def tricomiBarrierDeriv3 {N a K : ℕ} (σ c_b yL' yR' w_L w_R : ℝ)
    (S_far : Finset (BlockExt N a K)) (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) : ℝ :=
  barrierDeriv3 c_b yL' yR' t + σ * farPhiDeriv3 w_L w_R S_far y y' y_s t

/-- Definitional expansion of `ProbabilityTheory.tricomiBarrierDeriv3`. -/
theorem tricomiBarrierDeriv3_def {N a K : ℕ} (σ c_b yL' yR' w_L w_R : ℝ)
    (S_far : Finset (BlockExt N a K)) (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) :
    tricomiBarrierDeriv3 σ c_b yL' yR' w_L w_R S_far y y' y_s t =
      barrierDeriv3 c_b yL' yR' t + σ * farPhiDeriv3 w_L w_R S_far y y' y_s t := (rfl)

@[simp] theorem tricomiBarrierFn_zero {N a K : ℕ} (σ yL' yR' w_L w_R : ℝ)
    (y y' y_s : BlockExt N a K → ℝ) (t : ℝ) :
    tricomiBarrierFn σ 0 0 yL' yR' w_L w_R ∅ y y' y_s t = 0 := by
  simp [tricomiBarrierFn_def, barrierFn_def, barrG_def]

@[simp] theorem tricomiShiftC0_zero (κ' L_0 : ℝ) :
    tricomiShiftC0 κ' 0 0 0 L_0 = 0 := by
  simp [tricomiShiftC0_def]

/-- `C³` derivative chain for `tricomiBarrierFn` on `(w_L, w_R) ∩ (yL', yR') ∩ (-2, 2)`. -/
theorem hasDerivAt_tricomiBarrierFn_chain {N a K : ℕ} {σ C_0 c_b yL' yR' w_L w_R t : ℝ}
    {S_far : Finset (BlockExt N a K)} {y y' y_s : BlockExt N a K → ℝ}
    (hty : t ∈ Ioo yL' yR') (htw : t ∈ Ioo w_L w_R) (ht_sc : t ∈ Ioo (-2 : ℝ) 2)
    (hfar : ∀ r ∈ S_far, y_s r < w_L ∨ w_R < y_s r) :
    HasDerivAt (tricomiBarrierFn σ C_0 c_b yL' yR' w_L w_R S_far y y' y_s)
      (tricomiBarrierDeriv σ c_b yL' yR' w_L w_R S_far y y' y_s t) t ∧
    HasDerivAt (tricomiBarrierDeriv σ c_b yL' yR' w_L w_R S_far y y' y_s)
      (tricomiBarrierDeriv2 σ c_b yL' yR' w_L w_R S_far y y' y_s t) t ∧
    HasDerivAt (tricomiBarrierDeriv2 σ c_b yL' yR' w_L w_R S_far y y' y_s)
      (tricomiBarrierDeriv3 σ c_b yL' yR' w_L w_R S_far y y' y_s t) t := by
  have hb := hasDerivAt_barrierFn_chain (c_b := c_b) hty ht_sc
  have hf := hasDerivAt_farPhi_chain (y := y) (y' := y') htw ht_sc hfar
  refine ⟨?_, ?_, ?_⟩
  · have heq : tricomiBarrierFn σ C_0 c_b yL' yR' w_L w_R S_far y y' y_s = fun r ↦
        C_0 + barrierFn c_b yL' yR' r + σ * farPhi w_L w_R S_far y y' y_s r :=
      funext (tricomiBarrierFn_def _ _ _ _ _ _ _ _ _ _ _)
    rw [heq, tricomiBarrierDeriv_def]
    exact (hb.1.const_add C_0).add (hf.1.const_mul σ)
  · have heq : tricomiBarrierDeriv σ c_b yL' yR' w_L w_R S_far y y' y_s = fun r ↦
        barrierDeriv c_b yL' yR' r + σ * farPhiDeriv w_L w_R S_far y y' y_s r :=
      funext (tricomiBarrierDeriv_def _ _ _ _ _ _ _ _ _ _)
    rw [heq, tricomiBarrierDeriv2_def]
    exact hb.2.1.add (hf.2.1.const_mul σ)
  · have heq : tricomiBarrierDeriv2 σ c_b yL' yR' w_L w_R S_far y y' y_s = fun r ↦
        barrierDeriv2 c_b yL' yR' r + σ * farPhiDeriv2 w_L w_R S_far y y' y_s r :=
      funext (tricomiBarrierDeriv2_def _ _ _ _ _ _ _ _ _ _)
    rw [heq, tricomiBarrierDeriv3_def]
    exact hb.2.2.add (hf.2.2.const_mul σ)

/-! ### 3. Main Tricomi + fractional barrier theorem -/

/-- Helper checking `[-2 + κ' π / 4, 2 - κ' π / 4]` confinement of `[y_*, y^*]` from CDF margins
on `w_L, w_R`. -/
private lemma window_bulk_margin {κ' w_L w_R L_0 : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hL0 : 0 < L_0)
    (hwL_cdf : 5 * κ' / 8 ≤ cdf (semicircleReal 0 1) w_L)
    (hwR_cdf : cdf (semicircleReal 0 1) w_R ≤ 1 - 5 * κ' / 8)
    (hL0_cap : 2 * L_0 ≤ κ' * Real.pi / 8) :
    -2 + κ' * Real.pi / 4 ≤ w_L - 2 * L_0 ∧ w_R + 2 * L_0 ≤ 2 - κ' * Real.pi / 4 := by
  have hκ'_pos : 0 < κ' := hκ'.1
  have hcdf_neg2 : cdf (semicircleReal 0 1) (-2) = 0 := by simp
  have hcdf_pos2 : cdf (semicircleReal 0 1) 2 = 1 := by simp
  constructor
  · have hwL_ge : (-2 : ℝ) ≤ w_L := by
      by_contra hlt; push Not at hlt
      have h0 : cdf (semicircleReal 0 1) w_L = 0 := by
        have hle := (cdf (semicircleReal 0 1)).mono hlt.le
        have hnn : 0 ≤ cdf (semicircleReal 0 1) w_L := cdf_nonneg _ _
        linarith only [hle, hcdf_neg2, hnn]
      linarith only [hwL_cdf, h0, hκ'_pos]
    have hdiff := cdf_semicircle_sub_le hwL_ge
    rw [hcdf_neg2, sub_zero] at hdiff
    have hmul := mul_le_mul_of_nonneg_left (hwL_cdf.trans hdiff) Real.pi_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at hmul
    linarith only [hmul, hL0_cap, hκ'_pos, Real.pi_pos, hL0]
  · have hwR_le : w_R ≤ (2 : ℝ) := by
      by_contra hgt; push Not at hgt
      have h1 : cdf (semicircleReal 0 1) w_R = 1 := by
        have hge := (cdf (semicircleReal 0 1)).mono hgt.le
        have hle1 : cdf (semicircleReal 0 1) w_R ≤ 1 := cdf_le_one _ _
        linarith only [hge, hcdf_pos2, hle1]
      linarith only [hwR_cdf, h1, hκ'_pos]
    have hdiff := cdf_semicircle_sub_le hwR_le
    rw [hcdf_pos2] at hdiff
    have hmul := mul_le_mul_of_nonneg_left (by linarith only [hwR_cdf, hdiff] :
      5 * κ' / 8 ≤ Real.pi⁻¹ * (2 - w_R)) Real.pi_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at hmul
    linarith only [hmul, hL0_cap, hκ'_pos, Real.pi_pos, hL0]

/-- Pure scalar helper combining the bulk and edge operator approximation bounds for
`farPhi` and `barrierFn` into `32 * N * M * L₀^(1/4) * Dy^(-5/4)`. -/
private lemma tricomi_err_combine_le
    {N R L0 M k0 k1f k2f k3f k1b k2b k3b Llog Dw Dy E m_e : ℝ}
    (hN : 0 < N) (hR : 0 < R) (hL0 : 0 < L0) (hM : 0 ≤ M)
    (hk0 : 0 ≤ k0) (hk1f : 0 ≤ k1f) (hk2f : 0 ≤ k2f) (hk3f : 0 ≤ k3f)
    (hk1b : 0 ≤ k1b) (hk2b : 0 ≤ k2b) (hk3b : 0 ≤ k3b)
    (hLlog : 0 ≤ Llog) (hDw : 0 < Dw) (hDy : 0 < Dy)
    (hDy_L : L0 ≤ Dy) (hDy4 : Dy ≤ 4) (hDy2w : Dy ≤ 2 * Dw)
    (hE : 0 ≤ E) (hme : 0 < m_e)
    (hbulk : (4 * (3776 * k0 + 544 * k1f + 3 * k2f + k3f) +
        128 * (3776 * k0 + 544 * k1b + 3 * k2b + k3b)) * (R / L0) * (1 + Llog) ≤ 16)
    (hedge : ((32 * k0 / m_e + 8 * k1f +
        128 * (32 * k0 / m_e + 4 * k1b)) / m_e ^ 2) * (E / (N * L0 ^ (1 / 4 : ℝ))) ≤ 16) :
    (N * R * (3776 * (k0 * M) + (480 + 64 * Llog) * (k1f * M) +
        3 * (k2f * M) + k3f * M) / Dw ^ 2 +
      4 * E / m_e ^ 3 * (k0 * M) + 2 * E / m_e ^ 2 * (k1f * M / Dw)) +
    (N * R * (3776 * (k0 * (128 * M)) + (480 + 64 * Llog) * (k1b * (128 * M)) +
        3 * (k2b * (128 * M)) + k3b * (128 * M)) / Dy ^ 2 +
      4 * E / m_e ^ 3 * (k0 * (128 * M)) + 2 * E / m_e ^ 2 * (k1b * (128 * M) / Dy)) ≤
      32 * N * M * L0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ)) := by
  have hDw_inv1 : 1 / Dw ≤ 2 / Dy := by
    calc 1 / Dw = 2 / (2 * Dw) := by ring
      _ ≤ 2 / Dy := div_le_div_of_nonneg_left (by norm_num) hDy hDy2w
  have hDw_inv2 : 1 / Dw ^ 2 ≤ 4 / Dy ^ 2 := by
    have hsq : Dy ^ 2 ≤ (2 * Dw) ^ 2 := pow_le_pow_left₀ hDy.le hDy2w 2
    calc 1 / Dw ^ 2 = 4 / (2 * Dw) ^ 2 := by ring
      _ ≤ 4 / Dy ^ 2 := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hDy) hsq
  have hDy_rpow := inv_sq_le_rpow_five_fourths hL0 hDy_L
  have hDy_edge := rpow_neg_five_fourths_bounds hDy hDy4
  have hL_id : L0 * L0 ^ (-(3 / 4 : ℝ)) = L0 ^ (1 / 4 : ℝ) := by
    rw [show L0 * L0 ^ (-(3 / 4 : ℝ)) = L0 ^ (1 : ℝ) * L0 ^ (-(3 / 4 : ℝ)) by
      rw [Real.rpow_one], ← Real.rpow_add hL0]
    norm_num
  have h1_480 : 480 + 64 * Llog ≤ 544 * (1 + Llog) := by linarith only [hLlog]
  have hf_num : 3776 * (k0 * M) + (480 + 64 * Llog) * (k1f * M) +
      3 * (k2f * M) + k3f * M ≤
      (3776 * k0 + 544 * k1f + 3 * k2f + k3f) * M * (1 + Llog) := by
    have h0 : 3776 * k0 + (480 + 64 * Llog) * k1f + 3 * k2f + k3f ≤
        (3776 * k0 + 544 * k1f + 3 * k2f + k3f) * (1 + Llog) := by
      have ha : (480 + 64 * Llog) * k1f ≤ 544 * (1 + Llog) * k1f :=
        mul_le_mul_of_nonneg_right h1_480 hk1f
      have hb : 0 ≤ (3776 * k0 + 3 * k2f + k3f) * Llog := by positivity
      linarith only [ha, hb,
        show (3776 * k0 + 544 * k1f + 3 * k2f + k3f) * (1 + Llog) =
          3776 * k0 + 544 * (1 + Llog) * k1f + 3 * k2f + k3f +
            (3776 * k0 + 3 * k2f + k3f) * Llog by ring]
    calc 3776 * (k0 * M) + (480 + 64 * Llog) * (k1f * M) + 3 * (k2f * M) + k3f * M
        = (3776 * k0 + (480 + 64 * Llog) * k1f + 3 * k2f + k3f) * M := by ring
      _ ≤ (3776 * k0 + 544 * k1f + 3 * k2f + k3f) * (1 + Llog) * M :=
          mul_le_mul_of_nonneg_right h0 hM
      _ = (3776 * k0 + 544 * k1f + 3 * k2f + k3f) * M * (1 + Llog) := by ring
  have hb_num : 3776 * (k0 * (128 * M)) + (480 + 64 * Llog) * (k1b * (128 * M)) +
      3 * (k2b * (128 * M)) + k3b * (128 * M) ≤
      128 * (3776 * k0 + 544 * k1b + 3 * k2b + k3b) * M * (1 + Llog) := by
    have h0 : 3776 * k0 + (480 + 64 * Llog) * k1b + 3 * k2b + k3b ≤
        (3776 * k0 + 544 * k1b + 3 * k2b + k3b) * (1 + Llog) := by
      have ha : (480 + 64 * Llog) * k1b ≤ 544 * (1 + Llog) * k1b :=
        mul_le_mul_of_nonneg_right h1_480 hk1b
      have hb : 0 ≤ (3776 * k0 + 3 * k2b + k3b) * Llog := by positivity
      linarith only [ha, hb,
        show (3776 * k0 + 544 * k1b + 3 * k2b + k3b) * (1 + Llog) =
          3776 * k0 + 544 * (1 + Llog) * k1b + 3 * k2b + k3b +
            (3776 * k0 + 3 * k2b + k3b) * Llog by ring]
    calc 3776 * (k0 * (128 * M)) + (480 + 64 * Llog) * (k1b * (128 * M)) +
          3 * (k2b * (128 * M)) + k3b * (128 * M)
        = (3776 * k0 + (480 + 64 * Llog) * k1b + 3 * k2b + k3b) * (128 * M) := by ring
      _ ≤ (3776 * k0 + 544 * k1b + 3 * k2b + k3b) * (1 + Llog) * (128 * M) :=
          mul_le_mul_of_nonneg_right h0 (by positivity)
      _ = 128 * (3776 * k0 + 544 * k1b + 3 * k2b + k3b) * M * (1 + Llog) := by ring
  set cf := 3776 * k0 + 544 * k1f + 3 * k2f + k3f
  set cb := 3776 * k0 + 544 * k1b + 3 * k2b + k3b
  have hcf_nn : 0 ≤ cf := by dsimp only [cf]; positivity
  have hcb_nn : 0 ≤ cb := by dsimp only [cb]; positivity
  have hbulk1 : (3776 * (k0 * M) + (480 + 64 * Llog) * (k1f * M) +
      3 * (k2f * M) + k3f * M) / Dw ^ 2 ≤ 4 * cf * M * (1 + Llog) / Dy ^ 2 := by
    rw [div_eq_mul_inv, show (Dw ^ 2)⁻¹ = 1 / Dw ^ 2 by rw [one_div]]
    calc _ ≤ (cf * M * (1 + Llog)) * (4 / Dy ^ 2) :=
          mul_le_mul hf_num hDw_inv2 (by positivity) (by positivity)
      _ = 4 * cf * M * (1 + Llog) / Dy ^ 2 := by ring
  have hbulk2 : (3776 * (k0 * (128 * M)) + (480 + 64 * Llog) * (k1b * (128 * M)) +
      3 * (k2b * (128 * M)) + k3b * (128 * M)) / Dy ^ 2 ≤
      128 * cb * M * (1 + Llog) / Dy ^ 2 := div_le_div_of_nonneg_right hb_num (sq_nonneg Dy)
  have hbulk_tot :
      N * R * (3776 * (k0 * M) + (480 + 64 * Llog) * (k1f * M) +
        3 * (k2f * M) + k3f * M) / Dw ^ 2 +
      N * R * (3776 * (k0 * (128 * M)) + (480 + 64 * Llog) * (k1b * (128 * M)) +
        3 * (k2b * (128 * M)) + k3b * (128 * M)) / Dy ^ 2 ≤
      16 * N * M * L0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ)) := by
    have hs : (3776 * (k0 * M) + (480 + 64 * Llog) * (k1f * M) +
          3 * (k2f * M) + k3f * M) / Dw ^ 2 +
        (3776 * (k0 * (128 * M)) + (480 + 64 * Llog) * (k1b * (128 * M)) +
          3 * (k2b * (128 * M)) + k3b * (128 * M)) / Dy ^ 2 ≤
        (4 * cf + 128 * cb) * M * (1 + Llog) * (1 / Dy ^ 2) := by
      calc _ ≤ 4 * cf * M * (1 + Llog) / Dy ^ 2 + 128 * cb * M * (1 + Llog) / Dy ^ 2 :=
            add_le_add hbulk1 hbulk2
        _ = (4 * cf + 128 * cb) * M * (1 + Llog) * (1 / Dy ^ 2) := by ring
    have hL14_nn : 0 ≤ L0 ^ (1 / 4 : ℝ) := Real.rpow_nonneg hL0.le _
    have hDy54_nn : 0 ≤ Dy ^ (-(5 / 4 : ℝ)) := Real.rpow_nonneg hDy.le _
    calc _ = N * R * ((3776 * (k0 * M) + (480 + 64 * Llog) * (k1f * M) +
              3 * (k2f * M) + k3f * M) / Dw ^ 2 +
            (3776 * (k0 * (128 * M)) + (480 + 64 * Llog) * (k1b * (128 * M)) +
              3 * (k2b * (128 * M)) + k3b * (128 * M)) / Dy ^ 2) := by ring
      _ ≤ N * R * ((4 * cf + 128 * cb) * M * (1 + Llog) * (1 / Dy ^ 2)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ N * R * ((4 * cf + 128 * cb) * M * (1 + Llog) *
            (L0 ^ (-(3 / 4 : ℝ)) * Dy ^ (-(5 / 4 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDy_rpow (by positivity))
            (by positivity)
      _ = ((4 * cf + 128 * cb) * (R / L0) * (1 + Llog)) *
            (N * M * (L0 * L0 ^ (-(3 / 4 : ℝ))) * Dy ^ (-(5 / 4 : ℝ))) := by
          field_simp [hL0.ne']
      _ = ((4 * cf + 128 * cb) * (R / L0) * (1 + Llog)) *
            (N * M * L0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ))) := by rw [hL_id]
      _ ≤ 16 * (N * M * L0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right hbulk (by positivity)
      _ = 16 * N * M * L0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ)) := by ring
  have hf1_d : 1 / Dw ≤ 4 * Dy ^ (-(5 / 4 : ℝ)) := by
    calc 1 / Dw ≤ 2 / Dy := hDw_inv1
      _ = 2 * (1 / Dy) := by ring
      _ ≤ 2 * (2 * Dy ^ (-(5 / 4 : ℝ))) := mul_le_mul_of_nonneg_left hDy_edge.2 (by norm_num)
      _ = 4 * Dy ^ (-(5 / 4 : ℝ)) := by ring
  have ht1 : 4 * E / m_e ^ 3 * (k0 * M) ≤
      (32 * k0 / m_e) / m_e ^ 2 * E * M * Dy ^ (-(5 / 4 : ℝ)) := by
    calc 4 * E / m_e ^ 3 * (k0 * M) = (4 * k0 / m_e) / m_e ^ 2 * E * M * 1 := by ring
      _ ≤ (4 * k0 / m_e) / m_e ^ 2 * E * M * (8 * Dy ^ (-(5 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hDy_edge.1 (by positivity)
      _ = _ := by ring
  have ht2 : 2 * E / m_e ^ 2 * (k1f * M / Dw) ≤
      (8 * k1f) / m_e ^ 2 * E * M * Dy ^ (-(5 / 4 : ℝ)) := by
    calc 2 * E / m_e ^ 2 * (k1f * M / Dw) = (2 * k1f) / m_e ^ 2 * E * M * (1 / Dw) := by ring
      _ ≤ (2 * k1f) / m_e ^ 2 * E * M * (4 * Dy ^ (-(5 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hf1_d (by positivity)
      _ = _ := by ring
  have ht3 : 4 * E / m_e ^ 3 * (k0 * (128 * M)) ≤
      (128 * (32 * k0 / m_e)) / m_e ^ 2 * E * M * Dy ^ (-(5 / 4 : ℝ)) := by
    calc 4 * E / m_e ^ 3 * (k0 * (128 * M))
        = 128 * ((4 * k0 / m_e) / m_e ^ 2 * E * M) * 1 := by ring
      _ ≤ 128 * ((4 * k0 / m_e) / m_e ^ 2 * E * M) * (8 * Dy ^ (-(5 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hDy_edge.1 (by positivity)
      _ = _ := by ring
  have ht4 : 2 * E / m_e ^ 2 * (k1b * (128 * M) / Dy) ≤
      (128 * (4 * k1b)) / m_e ^ 2 * E * M * Dy ^ (-(5 / 4 : ℝ)) := by
    calc 2 * E / m_e ^ 2 * (k1b * (128 * M) / Dy)
        = 128 * ((2 * k1b) / m_e ^ 2 * E * M) * (1 / Dy) := by ring
      _ ≤ 128 * ((2 * k1b) / m_e ^ 2 * E * M) * (2 * Dy ^ (-(5 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hDy_edge.2 (by positivity)
      _ = _ := by ring
  have hL14_pos : 0 < L0 ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hDy54_nn : 0 ≤ Dy ^ (-(5 / 4 : ℝ)) := Real.rpow_nonneg hDy.le _
  have hedge_tot :
      (4 * E / m_e ^ 3 * (k0 * M) + 2 * E / m_e ^ 2 * (k1f * M / Dw)) +
      (4 * E / m_e ^ 3 * (k0 * (128 * M)) + 2 * E / m_e ^ 2 * (k1b * (128 * M) / Dy)) ≤
      16 * N * M * L0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ)) := by
    have hsum : (4 * E / m_e ^ 3 * (k0 * M) + 2 * E / m_e ^ 2 * (k1f * M / Dw)) +
        (4 * E / m_e ^ 3 * (k0 * (128 * M)) + 2 * E / m_e ^ 2 * (k1b * (128 * M) / Dy)) ≤
        ((32 * k0 / m_e + 8 * k1f +
          128 * (32 * k0 / m_e + 4 * k1b)) / m_e ^ 2) * E * M * Dy ^ (-(5 / 4 : ℝ)) := by
      have heq : (32 * k0 / m_e) / m_e ^ 2 * E * M * Dy ^ (-(5 / 4 : ℝ)) +
          (8 * k1f) / m_e ^ 2 * E * M * Dy ^ (-(5 / 4 : ℝ)) +
          ((128 * (32 * k0 / m_e)) / m_e ^ 2 * E * M * Dy ^ (-(5 / 4 : ℝ)) +
          (128 * (4 * k1b)) / m_e ^ 2 * E * M * Dy ^ (-(5 / 4 : ℝ))) =
          ((32 * k0 / m_e + 8 * k1f + 128 * (32 * k0 / m_e + 4 * k1b)) / m_e ^ 2) *
            E * M * Dy ^ (-(5 / 4 : ℝ)) := by ring
      linarith only [ht1, ht2, ht3, ht4, heq]
    calc _ ≤ ((32 * k0 / m_e + 8 * k1f +
              128 * (32 * k0 / m_e + 4 * k1b)) / m_e ^ 2) * E * M * Dy ^ (-(5 / 4 : ℝ)) := hsum
      _ = (((32 * k0 / m_e + 8 * k1f + 128 * (32 * k0 / m_e + 4 * k1b)) / m_e ^ 2) *
            (E / (N * L0 ^ (1 / 4 : ℝ)))) *
            (N * M * L0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ))) := by
          field_simp [hN.ne', hL14_pos.ne']
      _ ≤ 16 * (N * M * L0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right hedge (by positivity)
      _ = 16 * N * M * L0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ)) := by ring
  linarith only [hbulk_tot, hedge_tot]

/-- Scalar final assembly closing the signed discrete operator inequality. -/
private lemma tricomi_final_algebra
    {σ c_op_b c_op_f d_op_b d_op_f sum_far sum_near e_in_b e_in_f
      tailL tailR C0_term sum_c0 err_f err_b S : ℝ}
    (hC0 : 0 ≤ C0_term)
    (hnear : 0 ≤ sum_c0 + e_in_b + σ * e_in_f - σ * sum_near)
    (hcont_f : c_op_f = sum_far + tailL + tailR)
    (herr_f : -err_f ≤ σ * (d_op_f - c_op_f - e_in_f))
    (herr_b : -err_b ≤ d_op_b - c_op_b - e_in_b)
    (htail : -(|tailL| + |tailR|) ≤ σ * tailL + σ * tailR)
    (hsurp : S ≤ c_op_b - (|tailL| + |tailR|))
    (herr_sum : err_f + err_b ≤ S) :
    σ * (sum_far + sum_near) ≤ C0_term + sum_c0 + d_op_b + σ * d_op_f := by
  have h1 : σ * c_op_f = σ * sum_far + σ * tailL + σ * tailR := by rw [hcont_f]; ring
  linarith only [hC0, hnear, h1, herr_f, herr_b, htail, hsurp, herr_sum]

/-- **Main explicit Tricomi + fractional barrier theorem**:
Given an interpolated exterior configuration `y_s ∈ extWeylChamber N a K` bridging `y` and `y'`
with bulk rigidity `Δ_b`, wall width `Δ₀ ≤ Δ_b`, and separation scale `L_0` satisfying the
two explicit scale conditions (`hbulk_scale` and `hedge_scale`), the explicit `C³` profiles
`ψ_σ := tricomiBarrierFn σ C_0 c_b y_* y^* w_L w_R S_far y y' y_s` (`σ ∈ {-1, +1}`) satisfy:
1. `C³` derivative chain on `[s_L, s_R]` (containing `(y_L, y_R)`).
2. Strict nonnegativity `0 ≤ ψ_σ t`, sharp pointwise interior bound, and uniform upper bound
   `ψ_σ t ≤ C_0 + (129 / tricomiRhoLow κ') * M_far`.
3. **Wall compatibility**: `Δ₀ * |ψ_σ' t| ≤ ψ_σ t` everywhere on `[s_L, s_R]`.
4. **Discrete super/sub-barrier inequality** at EVERY `u ∈ rigidBlockDomain ha hN Δ₀ y_s`
   and EVERY `k : Fin K`:
   `σ * ∑ r : BlockExt N a K, (y' r - y r) / (u k - y_s r)² ≤`
   `blockDiscreteOp y_s ψ_σ ψ_σ' ψ_σ'' u k`.
5. **Wall-augmented inequality**: adding the nonnegative `WallPotential` derivative term
   `(1 / Δ₀²) * wallPhiDeriv2 v * ψ_σ(u k) + (1 / Δ₀) * wallPhiDeriv v * ψ_σ'(u k)` keeps
   the bound `≥ σ * ∑ r, (y' r - y r) / (u k - y_s r)²`! -/
theorem tricomiBarrier_discreteOp_ge {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {κ' τ Δ_b Δ₀ L_0 σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hΔb : 0 < Δ_b) (hΔ0 : 0 < Δ₀)
    (hΔ0_le : Δ₀ ≤ Δ_b)
    (hN_bulk : 16 ≤ κ' * (N : ℝ)) (hL0 : 0 < L_0)
    (hL0_cap : 2 * L_0 ≤ κ' * Real.pi / 8)
    (y y' y_s : BlockExt N a K → ℝ) (hy_s : y_s ∈ extWeylChamber N a K)
    (hwL_cdf : 5 * κ' / 8 ≤
      cdf (semicircleReal 0 1) (y_s (blockLeftIdx ha hN) - 2 * L_0))
    (hwR_cdf : cdf (semicircleReal 0 1) (y_s (blockRightIdx hN) + 2 * L_0) ≤
      1 - 5 * κ' / 8)
    (hedge_sep : Δ_b + 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) ≤ κ' * Real.pi / 32)
    (hnear_sep : L_0 ≤ κ' * Real.pi / 32)
    (hdiff_bulk : ∀ r : BlockExt N a K, (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) →
      (r.1.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) → |y' r - y r| ≤ 2 * Δ_b)
    (hdiff_all : ∀ r : BlockExt N a K, |y' r - y r| ≤ 2 * rigidityTol N τ r.1)
    (hys_bulk : ∀ r : BlockExt N a K, (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) →
      (r.1.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) → |y_s r - classicalIncLoc N r.1| ≤ Δ_b)
    (hys_all : ∀ r : BlockExt N a K, |y_s r - classicalIncLoc N r.1| ≤
      Δ_b + rigidityTol N τ r.1)
    (hRL : Δ_b + (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ) ≤ L_0 / 16)
    (hwall_ratio : Δ₀ * (1 / (12 * L_0) + 1 / (κ' * Real.pi / 4)) ≤ 1)
    (hbulk_scale : tricomiErrBulk κ' *
      ((Δ_b + (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ)) / L_0) *
      (1 + max 0 (Real.log (4 / L_0))) ≤ 16)
    (hedge_scale : tricomiErrEdge κ' *
      ((120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4) /
        ((N : ℝ) * L_0 ^ (1 / 4 : ℝ))) ≤ 16) :
    let y_L := y_s (blockLeftIdx ha hN)
    let y_R := y_s (blockRightIdx hN)
    let s_L := y_L - L_0
    let s_R := y_R + L_0
    let w_L := y_L - 2 * L_0
    let w_R := y_R + 2 * L_0
    let yL' := y_L - 4 * L_0
    let yR' := y_R + 4 * L_0
    let S_far := Finset.univ.filter fun r : BlockExt N a K ↦
      y_s r ≤ y_L - 3 * L_0 ∨ y_R + 3 * L_0 ≤ y_s r
    let M_far := tricomiFarEnv N κ' τ Δ_b
    let c_b := 64 * M_far * L_0 ^ (1 / 4 : ℝ)
    let C_0 := tricomiShiftC0 κ' Δ_b M_far Δ₀ L_0
    let ψ := tricomiBarrierFn σ C_0 c_b yL' yR' w_L w_R S_far y y' y_s
    let ψ' := tricomiBarrierDeriv σ c_b yL' yR' w_L w_R S_far y y' y_s
    let ψ'' := tricomiBarrierDeriv2 σ c_b yL' yR' w_L w_R S_far y y' y_s
    let ψ''' := tricomiBarrierDeriv3 σ c_b yL' yR' w_L w_R S_far y y' y_s
    (∀ t ∈ Icc s_L s_R,
      HasDerivAt ψ (ψ' t) t ∧ HasDerivAt ψ' (ψ'' t) t ∧ HasDerivAt ψ'' (ψ''' t) t) ∧
    (∀ t ∈ Icc s_L s_R,
      0 ≤ ψ t ∧ Δ₀ * |ψ' t| ≤ ψ t ∧
      ψ t ≤ C_0 + (129 / tricomiRhoLow κ') * M_far ∧
      ψ t ≤ C_0 + (1 / tricomiRhoLow κ') *
        (c_b * ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ))) + M_far)) ∧
    (∀ u ∈ rigidBlockDomain ha hN Δ₀ y_s, ∀ k : Fin K,
      σ * ∑ r : BlockExt N a K, (y' r - y r) / (u k - y_s r) ^ 2 ≤
        blockDiscreteOp y_s ψ ψ' ψ'' u k ∧
      σ * ∑ r : BlockExt N a K, (y' r - y r) / (u k - y_s r) ^ 2 ≤
        blockDiscreteOp y_s ψ ψ' ψ'' u k +
          ((1 / Δ₀ ^ 2) * wallPhiDeriv2
              ((u k - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) * ψ (u k) +
            (1 / Δ₀) * wallPhiDeriv
              ((u k - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) * ψ' (u k))) := by
  intro y_L y_R s_L s_R w_L w_R yL' yR' S_far M_far c_b C_0 ψ ψ' ψ'' ψ'''
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hκ'_pos : 0 < κ' := hκ'.1
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_le1 : |σ| ≤ 1 := hσ_abs.le
  have hyLR : y_L < y_R := by
    have hlt : (blockLeftIdx ha hN).1 < (blockRightIdx hN).1 := by
      rw [Fin.lt_def, blockLeftIdx_def, blockRightIdx_def]; dsimp; omega
    exact (extWeylChamber_def N a K ▸ hy_s) _ _ hlt
  have hwLR : w_L < w_R := by dsimp only [w_L, w_R]; linarith only [hyLR, hL0]
  have hsLR : s_L < s_R := by dsimp only [s_L, s_R]; linarith only [hyLR, hL0]
  have hcm := window_bulk_margin hκ' hL0 hwL_cdf hwR_cdf hL0_cap
  set c := κ' * Real.pi / 4
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hyL'_bulk : -2 + c ≤ yL' := by
    have heq : yL' = w_L - 2 * L_0 := by dsimp only [yL', w_L]; ring
    linarith only [hcm.1, heq]
  have hyR'_bulk : yR' ≤ 2 - c := by
    have heq : yR' = w_R + 2 * L_0 := by dsimp only [yR', w_R]; ring
    linarith only [hcm.2, heq]
  have hyL'_sc : -2 < yL' := by linarith only [hyL'_bulk, hc_pos]
  have hyR'_sc : yR' < 2 := by linarith only [hyR'_bulk, hc_pos]
  have hwL_mem : w_L ∈ Ioo (-2 : ℝ) 2 :=
    ⟨by linarith only [hyL'_sc, hL0], by linarith only [hwLR, hyR'_sc, hL0]⟩
  have hwR_mem : w_R ∈ Ioo (-2 : ℝ) 2 :=
    ⟨by linarith only [hwL_mem.1, hwLR], by linarith only [hyR'_sc, hL0]⟩
  have hρ0_pos : 0 < tricomiRhoLow κ' := by
    rw [tricomiRhoLow_def]
    exact div_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)
  have hMfar_pos : 0 < M_far := by
    dsimp only [M_far]; rw [tricomiFarEnv_def]
    have : 0 < (12 / Real.pi) * Δ_b := by positivity
    have : 0 ≤ 480 / (Real.pi * (κ' * Real.pi / 16) ^ 2) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hN_pos.le _)
    linarith only [this, ‹0 < (12 / Real.pi) * Δ_b›]
  have hcb_nn : 0 ≤ c_b := by dsimp only [c_b]; positivity
  have hfar_sep : ∀ r ∈ S_far, y_s r ≤ w_L - L_0 ∨ w_R + L_0 ≤ y_s r := fun r hr ↦ by
    have hmem := (Finset.mem_filter.mp hr).2
    rcases hmem with h1 | h2
    · exact Or.inl (by dsimp only [w_L]; linarith only [h1])
    · exact Or.inr (by dsimp only [w_R]; linarith only [h2])
  have hfar_strict : ∀ r ∈ S_far, y_s r < w_L ∨ w_R < y_s r := fun r hr ↦ by
    rcases hfar_sep r hr with h1 | h2
    · exact Or.inl (by linarith only [h1, hL0])
    · exact Or.inr (by linarith only [h2, hL0])
  have hfar_Ioo : ∀ t ∈ Icc s_L s_R, t ∈ Ioo w_L w_R := fun t ht ↦
    ⟨by dsimp only [s_L, w_L] at ht ⊢; linarith only [ht.1, hL0],
     by dsimp only [s_R, w_R] at ht ⊢; linarith only [ht.2, hL0]⟩
  have hbar_Ioo : ∀ t ∈ Icc s_L s_R, t ∈ Ioo yL' yR' := fun t ht ↦
    ⟨by dsimp only [s_L, yL'] at ht ⊢; linarith only [ht.1, hL0],
     by dsimp only [s_R, yR'] at ht ⊢; linarith only [ht.2, hL0]⟩
  have hbulk_Icc : ∀ t ∈ Icc s_L s_R, t ∈ Icc (-2 + c) (2 - c) := fun t ht ↦
    ⟨by linarith only [hyL'_bulk, (hbar_Ioo t ht).1],
     by linarith only [hyR'_bulk, (hbar_Ioo t ht).2]⟩
  have hsc_Ioo : ∀ t ∈ Icc s_L s_R, t ∈ Ioo (-2 : ℝ) 2 := fun t ht ↦
    ⟨by linarith only [(hbulk_Icc t ht).1, hc_pos],
     by linarith only [(hbulk_Icc t ht).2, hc_pos]⟩
  -- `farGAbs` upper bound `M_far` on `(w_L, w_R)`.
  set w := (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ)
  set R := Δ_b + w
  have hw_pos : 0 < w := by
    have : 0 < Real.sqrt (κ' * Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
    dsimp only [w]; positivity
  have hR_pos : 0 < R := add_pos hΔb hw_pos
  have hfar_env : ∀ t ∈ Ioo w_L w_R,
      farGAbs w_L w_R S_far y y' y_s t ≤ M_far := fun t ht ↦ by
    dsimp only [M_far]; rw [tricomiFarEnv_def]
    exact farGAbs_le hN1 hκ' hΔb hN_bulk hwLR hwL_mem hwR_mem hwL_cdf hwR_cdf
      (L_sep := L_0) (by have hRL' : R ≤ L_0 / 16 := hRL; linarith only [hRL', hR_pos])
      hedge_sep S_far y y' y_s hfar_sep
      (fun r _ h1 h2 ↦ hdiff_bulk r h1 h2) (fun r _ ↦ hdiff_all r)
      (fun r _ h1 h2 ↦ hys_bulk r h1 h2) (fun r _ ↦ hys_all r) ht
  -- Uniform `divRho_deriv_bounds` for `farPhi` and `barrierFn` on `[s_L, s_R]`.
  have hfar_deriv_bds : ∀ t ∈ Icc s_L s_R,
      let dw := min (t - w_L) (w_R - t)
      |farPhi w_L w_R S_far y y' y_s t| ≤ tricomiDivK0 κ' * M_far ∧
      |farPhiDeriv w_L w_R S_far y y' y_s t| ≤ tricomiDivK1 κ' 2 * M_far / dw ∧
      |farPhiDeriv2 w_L w_R S_far y y' y_s t| ≤ tricomiDivK2 κ' 2 5 * M_far / dw ^ 2 ∧
      |farPhiDeriv3 w_L w_R S_far y y' y_s t| ≤ tricomiDivK3 κ' 2 5 18 * M_far / dw ^ 3 := by
    intro t ht dw
    have htw := hfar_Ioo t ht
    have hdw_pos : 0 < dw := lt_min (sub_pos.mpr htw.1) (sub_pos.mpr htw.2)
    have hdw_le4 : dw ≤ 4 := by
      have : t - w_L ≤ 4 := by linarith only [hwL_mem.1, htw.2, hwR_mem.2]
      exact (min_le_left _ _).trans this
    have hfg := farG_deriv_le_farGAbs htw hfar_strict (y := y) (y' := y')
    have hM := hfar_env t htw
    have hbd := divRho_deriv_bounds (g := farG w_L w_R S_far y y' y_s)
      (g' := farGDeriv w_L w_R S_far y y' y_s)
      (g'' := farGDeriv2 w_L w_R S_far y y' y_s)
      (g''' := farGDeriv3 w_L w_R S_far y y' y_s)
      (A₁ := 2) (A₂ := 5) (A₃ := 18)
      hc_pos (hbulk_Icc t ht) hdw_pos hdw_le4 hMfar_pos.le (by norm_num) (by norm_num) (by norm_num)
      ((hfg.1).trans hM)
      ((hfg.2.1).trans (by
        calc 2 / dw * farGAbs w_L w_R S_far y y' y_s t ≤ 2 / dw * M_far :=
              mul_le_mul_of_nonneg_left hM (by positivity)
          _ = 2 * M_far / dw := by ring))
      ((hfg.2.2.1).trans (by
        calc 5 / dw ^ 2 * farGAbs w_L w_R S_far y y' y_s t ≤ 5 / dw ^ 2 * M_far :=
              mul_le_mul_of_nonneg_left hM (by positivity)
          _ = 5 * M_far / dw ^ 2 := by ring))
      ((hfg.2.2.2).trans (by
        calc 18 / dw ^ 3 * farGAbs w_L w_R S_far y y' y_s t ≤ 18 / dw ^ 3 * M_far :=
              mul_le_mul_of_nonneg_left hM (by positivity)
          _ = 18 * M_far / dw ^ 3 := by ring))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [farPhi_def, tricomiDivK0_def, tricomiRhoLow_def]
      convert hbd.1 using 1
    · rw [farPhiDeriv_def, tricomiDivK1_def, tricomiRhoLow_def, rhoB1_def]
      convert hbd.2.1 using 1
    · rw [farPhiDeriv2_def, tricomiDivK2_def, tricomiRhoLow_def, rhoB1_def, rhoB2_def]
      convert hbd.2.2.1 using 1
    · rw [farPhiDeriv3_def, tricomiDivK3_def, tricomiRhoLow_def, rhoB1_def, rhoB2_def, rhoB3_def]
      convert hbd.2.2.2 using 1
  have hbarr_env : ∀ t ∈ Icc s_L s_R, barrG c_b yL' yR' t ≤ 128 * M_far := fun t ht ↦ by
    rw [barrG_def, fracBarrierL_def, fracBarrierR_def]
    have h1 : L_0 ≤ t - yL' := by dsimp only [s_L, yL'] at ht ⊢; linarith only [ht.1, hL0]
    have h2 : L_0 ≤ yR' - t := by dsimp only [s_R, yR'] at ht ⊢; linarith only [ht.2, hL0]
    have hr1 : (t - yL') ^ (-(1 / 4 : ℝ)) ≤ L_0 ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hL0 h1 (by norm_num)
    have hr2 : (yR' - t) ^ (-(1 / 4 : ℝ)) ≤ L_0 ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hL0 h2 (by norm_num)
    have hcancel : L_0 ^ (1 / 4 : ℝ) * L_0 ^ (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]
    calc c_b * ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ)))
        ≤ c_b * (L_0 ^ (-(1 / 4 : ℝ)) + L_0 ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add hr1 hr2) hcb_nn
      _ = 128 * M_far * (L_0 ^ (1 / 4 : ℝ) * L_0 ^ (-(1 / 4 : ℝ))) := by
          dsimp only [c_b]; ring
      _ = 128 * M_far := by rw [hcancel, mul_one]
  have hbar_deriv_bds : ∀ t ∈ Icc s_L s_R,
      let dy := min (t - yL') (yR' - t)
      |barrierFn c_b yL' yR' t| ≤ tricomiDivK0 κ' * (128 * M_far) ∧
      |barrierDeriv c_b yL' yR' t| ≤ tricomiDivK1 κ' (1 / 4) * (128 * M_far) / dy ∧
      |barrierDeriv2 c_b yL' yR' t| ≤
        tricomiDivK2 κ' (1 / 4) (5 / 16) * (128 * M_far) / dy ^ 2 ∧
      |barrierDeriv3 c_b yL' yR' t| ≤
        tricomiDivK3 κ' (1 / 4) (5 / 16) (45 / 64) * (128 * M_far) / dy ^ 3 := by
    intro t ht dy
    have hty := hbar_Ioo t ht
    have hdy_pos : 0 < dy := lt_min (sub_pos.mpr hty.1) (sub_pos.mpr hty.2)
    have hdy_le4 : dy ≤ 4 := by
      have : t - yL' ≤ 4 := by linarith only [hyL'_sc, hty.2, hyR'_sc]
      exact (min_le_left _ _).trans this
    have hbg := barrG_rel_deriv_bounds hcb_nn hty
    have hbg_nn : 0 ≤ barrG c_b yL' yR' t := by
      rw [barrG_def, fracBarrierL_def, fracBarrierR_def]
      exact mul_nonneg hcb_nn (add_nonneg (Real.rpow_nonneg (sub_pos.mpr hty.1).le _)
        (Real.rpow_nonneg (sub_pos.mpr hty.2).le _))
    have hM := hbarr_env t ht
    have hbd := divRho_deriv_bounds (g := barrG c_b yL' yR') (g' := barrGDeriv c_b yL' yR')
      (g'' := barrGDeriv2 c_b yL' yR') (g''' := barrGDeriv3 c_b yL' yR')
      (A₁ := 1 / 4) (A₂ := 5 / 16) (A₃ := 45 / 64)
      hc_pos (hbulk_Icc t ht) hdy_pos hdy_le4 (by positivity) (by norm_num) (by norm_num)
      (by norm_num)
      (by rw [abs_of_nonneg hbg_nn]; exact hM)
      (hbg.1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM (by norm_num)) hdy_pos.le))
      (hbg.2.1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM (by norm_num)) (sq_nonneg dy)))
      (hbg.2.2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM (by norm_num)) (pow_nonneg hdy_pos.le 3)))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [barrierFn_def, tricomiDivK0_def, tricomiRhoLow_def]
      convert hbd.1 using 1
    · rw [barrierDeriv_def, tricomiDivK1_def, tricomiRhoLow_def, rhoB1_def]
      convert hbd.2.1 using 1
    · rw [barrierDeriv2_def, tricomiDivK2_def, tricomiRhoLow_def, rhoB1_def, rhoB2_def]
      convert hbd.2.2.1 using 1
    · rw [barrierDeriv3_def, tricomiDivK3_def, tricomiRhoLow_def, rhoB1_def, rhoB2_def, rhoB3_def]
      convert hbd.2.2.2 using 1
  -- Claim 2 proved once as `hpt_bounds` and reused inside Claim 3 for wall compatibility.
  have hpt_bounds : ∀ t ∈ Icc s_L s_R,
      0 ≤ ψ t ∧ Δ₀ * |ψ' t| ≤ ψ t ∧
      ψ t ≤ C_0 + (129 / tricomiRhoLow κ') * M_far ∧
      ψ t ≤ C_0 + (1 / tricomiRhoLow κ') *
        (c_b * ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ))) + M_far) := by
    intro t ht
    have hty := hbar_Ioo t ht
    have htw := hfar_Ioo t ht
    have hb_nn : 0 ≤ barrierFn c_b yL' yR' t := by
      rw [barrierFn_def]
      refine div_nonneg ?_ (stdSemicircleDensity_nonneg t)
      rw [barrG_def, fracBarrierL_def, fracBarrierR_def]
      exact mul_nonneg hcb_nn (add_nonneg (Real.rpow_nonneg (sub_pos.mpr hty.1).le _)
        (Real.rpow_nonneg (sub_pos.mpr hty.2).le _))
    have hdw_ge : L_0 ≤ min (t - w_L) (w_R - t) :=
      le_min (by dsimp only [s_L, w_L] at ht ⊢; linarith only [ht.1, hL0])
        (by dsimp only [s_R, w_R] at ht ⊢; linarith only [ht.2, hL0])
    have hdy_ge : 3 * L_0 ≤ min (t - yL') (yR' - t) :=
      le_min (by dsimp only [s_L, yL'] at ht ⊢; linarith only [ht.1, hL0])
        (by dsimp only [s_R, yR'] at ht ⊢; linarith only [ht.2, hL0])
    have hf0 : |farPhi w_L w_R S_far y y' y_s t| ≤ tricomiDivK0 κ' * M_far :=
      (hfar_deriv_bds t ht).1
    have hf1 : |farPhiDeriv w_L w_R S_far y y' y_s t| ≤ tricomiDivK1 κ' 2 * M_far / L_0 := by
      have h1 := (hfar_deriv_bds t ht).2.1
      have hK1_nn : 0 ≤ tricomiDivK1 κ' 2 := by
        rw [tricomiDivK1_def, rhoB1]; positivity
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) hL0 hdw_ge)
    have hbr := abs_barrierDeriv_le_mul_barrierFn hcb_nn hc_pos hty (hbulk_Icc t ht)
    have hbr_le : Δ₀ * |barrierDeriv c_b yL' yR' t| ≤ barrierFn c_b yL' yR' t := by
      have hratio : 1 / (4 * min (t - yL') (yR' - t)) + 1 / c ≤
          1 / (12 * L_0) + 1 / (κ' * Real.pi / 4) := by
        have h1 : 1 / (4 * min (t - yL') (yR' - t)) ≤ 1 / (12 * L_0) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hdy_ge])
        dsimp only [c]; linarith only [h1]
      calc Δ₀ * |barrierDeriv c_b yL' yR' t|
          ≤ Δ₀ * ((1 / (4 * min (t - yL') (yR' - t)) + 1 / c) * barrierFn c_b yL' yR' t) :=
            mul_le_mul_of_nonneg_left hbr hΔ0.le
        _ ≤ Δ₀ * ((1 / (12 * L_0) + 1 / (κ' * Real.pi / 4)) * barrierFn c_b yL' yR' t) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio hb_nn) hΔ0.le
        _ = (Δ₀ * (1 / (12 * L_0) + 1 / (κ' * Real.pi / 4))) *
              barrierFn c_b yL' yR' t := by ring
        _ ≤ 1 * barrierFn c_b yL' yR' t := mul_le_mul_of_nonneg_right hwall_ratio hb_nn
        _ = barrierFn c_b yL' yR' t := one_mul _
    have hσf : |σ * farPhi w_L w_R S_far y y' y_s t| ≤ tricomiDivK0 κ' * M_far := by
      rw [abs_mul, hσ_abs, one_mul]; exact hf0
    have hσf' : Δ₀ * |σ * farPhiDeriv w_L w_R S_far y y' y_s t| ≤
        Δ₀ * tricomiDivK1 κ' 2 * M_far / L_0 := by
      rw [abs_mul, hσ_abs, one_mul]
      calc Δ₀ * |farPhiDeriv w_L w_R S_far y y' y_s t|
          ≤ Δ₀ * (tricomiDivK1 κ' 2 * M_far / L_0) := mul_le_mul_of_nonneg_left hf1 hΔ0.le
        _ = Δ₀ * tricomiDivK1 κ' 2 * M_far / L_0 := by ring
    have hwall : Δ₀ * |ψ' t| ≤ ψ t := by
      dsimp only [ψ, ψ']; rw [tricomiBarrierFn_def, tricomiBarrierDeriv_def]
      have htri := abs_add_le (barrierDeriv c_b yL' yR' t)
        (σ * farPhiDeriv w_L w_R S_far y y' y_s t)
      have hmul := mul_le_mul_of_nonneg_left htri hΔ0.le
      have hC0 : C_0 = 2 * Δ_b + 2 * tricomiDivK0 κ' * M_far +
          Δ₀ * tricomiDivK1 κ' 2 * M_far / L_0 := tricomiShiftC0_def _ _ _ _ _
      have hK0_nn : 0 ≤ tricomiDivK0 κ' := by rw [tricomiDivK0_def]; positivity
      have hK0M_nn : 0 ≤ tricomiDivK0 κ' * M_far := mul_nonneg hK0_nn hMfar_pos.le
      have hlo : -(tricomiDivK0 κ' * M_far) ≤ σ * farPhi w_L w_R S_far y y' y_s t :=
        (abs_le.mp hσf).1
      linarith only [hmul, hbr_le, hσf', hC0, hlo, hΔb, hK0M_nn]
    have hnonneg : 0 ≤ ψ t := (mul_nonneg hΔ0.le (abs_nonneg _)).trans hwall
    have hρ_lo : tricomiRhoLow κ' ≤ stdSemicircleDensity t := by
      rw [tricomiRhoLow_def]
      exact (stdSemicircleDensity_deriv_bounds_of_margin hc_pos t (hbulk_Icc t ht)).1
    have hbar_pt : barrierFn c_b yL' yR' t ≤
        (1 / tricomiRhoLow κ') *
          (c_b * ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ)))) := by
      rw [barrierFn_def, barrG_def, fracBarrierL_def, fracBarrierR_def]
      have hgnn : 0 ≤ c_b * ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ))) :=
        mul_nonneg hcb_nn (add_nonneg (Real.rpow_nonneg (sub_pos.mpr hty.1).le _)
          (Real.rpow_nonneg (sub_pos.mpr hty.2).le _))
      calc c_b * ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ))) /
            stdSemicircleDensity t
          ≤ c_b * ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ))) /
              tricomiRhoLow κ' := div_le_div_of_nonneg_left hgnn hρ0_pos hρ_lo
        _ = (1 / tricomiRhoLow κ') *
              (c_b * ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ)))) := by ring
    have hbar_unif : barrierFn c_b yL' yR' t ≤ (128 / tricomiRhoLow κ') * M_far := by
      have h0 := (hbar_deriv_bds t ht).1
      rw [abs_of_nonneg hb_nn, tricomiDivK0_def] at h0
      linarith only [h0, show 1 / tricomiRhoLow κ' * (128 * M_far) =
        128 / tricomiRhoLow κ' * M_far by ring]
    have hf_hi : σ * farPhi w_L w_R S_far y y' y_s t ≤ (1 / tricomiRhoLow κ') * M_far := by
      have h := (abs_le.mp hσf).2
      rwa [tricomiDivK0_def] at h
    refine ⟨hnonneg, hwall, ?_, ?_⟩
    · dsimp only [ψ]; rw [tricomiBarrierFn_def]
      linarith only [hbar_unif, hf_hi, show 128 / tricomiRhoLow κ' * M_far +
        1 / tricomiRhoLow κ' * M_far = 129 / tricomiRhoLow κ' * M_far by ring]
    · dsimp only [ψ]; rw [tricomiBarrierFn_def]
      linarith only [hbar_pt, hf_hi, show (1 / tricomiRhoLow κ') *
        (c_b * ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ)))) +
        (1 / tricomiRhoLow κ') * M_far =
        (1 / tricomiRhoLow κ') *
          (c_b * ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ))) + M_far) by ring]
  -- Prove the 3 bundled claims:
  refine ⟨?_, hpt_bounds, ?_⟩
  · -- Claim 1: `C³` derivative chain on `[s_L, s_R]`.
    intro t ht
    exact hasDerivAt_tricomiBarrierFn_chain (hbar_Ioo t ht) (hfar_Ioo t ht) (hsc_Ioo t ht)
      hfar_strict
  · -- Claim 3: discrete super/sub-barrier operator inequality (both raw and wall-augmented).
    intro u hu k
    have hu' := rigidBlockDomain_def ha hN Δ₀ y_s ▸ hu
    have hch := blockChamber_def K y_L y_R ▸ hu'.1
    have hbx := rigidBlockBox_def N a K (le_of_lt hN) Δ₀ ▸ hu'.2
    have hu_in_y : ∀ j : Fin K, y_L < u j ∧ u j < y_R := fun j ↦ hch.2 j
    have hu_in_s : ∀ j : Fin K, s_L < u j ∧ u j < s_R := fun j ↦
      ⟨by dsimp only [s_L]; linarith only [(hu_in_y j).1, hL0],
       by dsimp only [s_R]; linarith only [(hu_in_y j).2, hL0]⟩
    have hu_ne : ∀ j : Fin K, j ≠ k → u j ≠ u k := fun j hjk ↦
      hch.1.injective.ne hjk
    have hy_ne : ∀ r : BlockExt N a K, y_s r ≠ u k := fun r ↦ by
      rcases r.2 with hL | hR
      · have hle : y_s r ≤ y_L := by
          by_cases heq : r = blockLeftIdx ha hN
          · rw [heq]
          · have hlt : r.1 < (blockLeftIdx ha hN).1 := by
              rw [Fin.lt_def, blockLeftIdx_def]; dsimp
              have : r.1.val ≠ a - 1 := fun hv ↦ heq (Subtype.ext (Fin.ext (by
                rw [blockLeftIdx_def]; exact hv)))
              omega
            exact ((extWeylChamber_def N a K ▸ hy_s) _ _ hlt).le
        exact ne_of_lt (lt_of_le_of_lt hle (hu_in_y k).1)
      · have hge : y_R ≤ y_s r := by
          by_cases heq : r = blockRightIdx hN
          · rw [heq]
          · have hlt : (blockRightIdx hN).1 < r.1 := by
              rw [Fin.lt_def, blockRightIdx_def]; dsimp
              have : r.1.val ≠ a + K := fun hv ↦ heq (Subtype.ext (Fin.ext (by
                rw [blockRightIdx_def]; exact hv)))
              omega
            exact ((extWeylChamber_def N a K ▸ hy_s) _ _ hlt).le
        exact ne_of_gt (lt_of_lt_of_le (hu_in_y k).2 hge)
    set x := u k
    set z := blockMerge (le_of_lt hN) u y_s
    -- Bulk rigidity of merged vector `z`.
    have hz_bulk : ∀ m : Fin N, (κ' / 2) * (N : ℝ) ≤ (m.val + 1 : ℝ) →
        (m.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) → |z m - classicalIncLoc N m| ≤ Δ_b := by
      intro m h1 h2
      by_cases hm : a ≤ m.val ∧ m.val < a + K
      · set j : Fin K := ⟨m.val - a, by omega⟩
        have hidx : m = blockIdx (le_of_lt hN) j := by
          ext; rw [blockIdx_def]; dsimp only [j]; omega
        rw [hidx]; dsimp only [z]; rw [blockMerge_blockIdx]
        exact (hbx j).le.trans hΔ0_le
      · have hext : m.val < a ∨ a + K ≤ m.val := by omega
        set r : BlockExt N a K := ⟨m, hext⟩
        have hzm : z m = y_s r := by
          dsimp only [z]; exact blockMerge_ext (le_of_lt hN) u y_s r
        rw [hzm]; exact hys_bulk r h1 h2
    have hz_all : ∀ m : Fin N, |z m - classicalIncLoc N m| ≤ Δ_b + rigidityTol N τ m := by
      intro m
      by_cases hm : a ≤ m.val ∧ m.val < a + K
      · set j : Fin K := ⟨m.val - a, by omega⟩
        have hidx : m = blockIdx (le_of_lt hN) j := by
          ext; rw [blockIdx_def]; dsimp only [j]; omega
        rw [hidx]; dsimp only [z]; rw [blockMerge_blockIdx]
        have htol_nn : 0 ≤ rigidityTol N τ (blockIdx (le_of_lt hN) j) :=
          rigidityTol_nonneg N τ _
        linarith only [(hbx j).le, hΔ0_le, htol_nn]
      · have hext : m.val < a ∨ a + K ≤ m.val := by omega
        set r : BlockExt N a K := ⟨m, hext⟩
        have hzm : z m = y_s r := by
          dsimp only [z]; exact blockMerge_ext (le_of_lt hN) u y_s r
        rw [hzm]; exact hys_all r
    -- Linearity decomposition of `blockDiscreteOp y_s ψ ψ' ψ'' u k`.
    have hlin : blockDiscreteOp y_s ψ ψ' ψ'' u k =
        (N : ℝ) / 2 * C_0 + (∑ r : BlockExt N a K, C_0 / (x - y_s r) ^ 2) +
        blockDiscreteOp y_s (barrierFn c_b yL' yR') (barrierDeriv c_b yL' yR')
          (barrierDeriv2 c_b yL' yR') u k +
        σ * blockDiscreteOp y_s (farPhi w_L w_R S_far y y' y_s)
          (farPhiDeriv w_L w_R S_far y y' y_s) (farPhiDeriv2 w_L w_R S_far y y' y_s) u k := by
      have h0 : ψ = fun t ↦ (C_0 + barrierFn c_b yL' yR' t) +
          σ * farPhi w_L w_R S_far y y' y_s t :=
        funext (tricomiBarrierFn_def _ _ _ _ _ _ _ _ _ _ _)
      have h1 : ψ' = fun t ↦ (0 + barrierDeriv c_b yL' yR' t) +
          σ * farPhiDeriv w_L w_R S_far y y' y_s t := by
        ext t; simp [ψ', tricomiBarrierDeriv_def]
      have h2 : ψ'' = fun t ↦ (0 + barrierDeriv2 c_b yL' yR' t) +
          σ * farPhiDeriv2 w_L w_R S_far y y' y_s t := by
        ext t; simp [ψ'', tricomiBarrierDeriv2_def]
      rw [h0, h1, h2, blockDiscreteOp_add, blockDiscreteOp_add,
        blockDiscreteOp_const, blockDiscreteOp_const_mul]
    -- Window distances for `x ∈ (y_L, y_R)`:
    have hxL_y : y_L < x := (hu_in_y k).1
    have hxR_y : x < y_R := (hu_in_y k).2
    have hxsL : L_0 ≤ x - s_L := by dsimp only [s_L]; linarith only [hxL_y]
    have hxsR : L_0 ≤ s_R - x := by dsimp only [s_R]; linarith only [hxR_y]
    have hxwL : 2 * L_0 ≤ x - w_L := by dsimp only [w_L]; linarith only [hxL_y]
    have hxwR : 2 * L_0 ≤ w_R - x := by dsimp only [w_R]; linarith only [hxR_y]
    have hxyL : 4 * L_0 ≤ x - yL' := by dsimp only [yL']; linarith only [hxL_y]
    have hxyR : 4 * L_0 ≤ yR' - x := by dsimp only [yR']; linarith only [hxR_y]
    set Dw := min (x - w_L) (w_R - x)
    set Dy := min (x - yL') (yR' - x)
    have hDw_pos : 0 < Dw := lt_of_lt_of_le (by positivity) (le_min hxwL hxwR)
    have hDy_pos : 0 < Dy := lt_of_lt_of_le (by positivity) (le_min hxyL hxyR)
    have hDy_ge4L : 4 * L_0 ≤ Dy := le_min hxyL hxyR
    have hDy_geL : L_0 ≤ Dy := by linarith only [hDy_ge4L, hL0]
    have hDy_le4 : Dy ≤ 4 :=
      (min_le_left _ _).trans (by linarith only [hyL'_sc, hxR_y, hyR'_sc, hL0])
    have hDy_le2Dw : Dy ≤ 2 * Dw := by
      have h1 : x - yL' ≤ 2 * (x - w_L) := by dsimp only [yL', w_L]; linarith only [hxwL]
      have h2 : yR' - x ≤ 2 * (w_R - x) := by dsimp only [yR', w_R]; linarith only [hxwR]
      rw [show 2 * Dw = min (2 * (x - w_L)) (2 * (w_R - x)) by
        simpa [two_mul] using
          (mul_min_of_nonneg (x - w_L) (w_R - x) (by norm_num : (0 : ℝ) ≤ 2))]
      exact min_le_min h1 h2
    have hDw_margin : Dw / 4 ≤ min (x - s_L) (s_R - x) := by
      refine le_min ?_ ?_
      · have h1 : Dw ≤ x - w_L := min_le_left _ _
        have heq : x - w_L = (x - s_L) + L_0 := by dsimp only [s_L, w_L]; ring
        linarith only [h1, heq, hxsL, hL0]
      · have h1 : Dw ≤ w_R - x := min_le_right _ _
        have heq : w_R - x = (s_R - x) + L_0 := by dsimp only [s_R, w_R]; ring
        linarith only [h1, heq, hxsR, hL0]
    have hDy_margin : Dy / 4 ≤ min (x - s_L) (s_R - x) := by
      refine le_min ?_ ?_
      · have h1 : Dy ≤ x - yL' := min_le_left _ _
        have heq : x - yL' = (x - s_L) + 3 * L_0 := by dsimp only [s_L, yL']; ring
        linarith only [h1, heq, hxsL]
      · have h1 : Dy ≤ yR' - x := min_le_right _ _
        have heq : yR' - x = (s_R - x) + 3 * L_0 := by dsimp only [s_R, yR']; ring
        linarith only [h1, heq, hxsR]
    -- Apply `operator_error_bound_of_deriv_bounds` to BOTH `farPhi` and `barrierFn`.
    have hsL_cdf : 5 * κ' / 8 ≤ cdf (semicircleReal 0 1) s_L :=
      hwL_cdf.trans ((cdf (semicircleReal 0 1)).mono
        (by dsimp only [s_L, w_L]; linarith only [hL0]))
    have hsR_cdf : cdf (semicircleReal 0 1) s_R ≤ 1 - 5 * κ' / 8 :=
      ((cdf (semicircleReal 0 1)).mono (by dsimp only [s_R, w_R]; linarith only [hL0])).trans
        hwR_cdf
    let E_in := Finset.univ.filter fun r : BlockExt N a K ↦ s_L < y_s r ∧ y_s r < s_R
    have hRL' : R ≤ L_0 / 16 := hRL
    have hDw_ge2L : 2 * L_0 ≤ Dw := le_min hxwL hxwR
    have herr_far := operator_error_bound_of_deriv_bounds (le_of_lt hN) hN1 hκ' hΔb hN_bulk hL0
      (M₀ := tricomiDivK0 κ' * M_far) (M₁ := tricomiDivK1 κ' 2 * M_far)
      (M₂ := tricomiDivK2 κ' 2 5 * M_far) (M₃ := tricomiDivK3 κ' 2 5 18 * M_far)
      (by rw [tricomiDivK0_def]; positivity)
      (by rw [tricomiDivK1_def, rhoB1_def]; positivity)
      (by rw [tricomiDivK2_def, rhoB1_def, rhoB2_def]; positivity)
      (by rw [tricomiDivK3_def, rhoB1_def, rhoB2_def, rhoB3_def]; positivity)
      (by dsimp only [w_L, s_L]; linarith) (by dsimp only [w_R, s_R]; linarith)
      hwL_mem.1 hwR_mem.2 hsL_cdf hsR_cdf hedge_sep y_s u k hu_in_s hu_ne hy_ne hz_bulk hz_all
      hDw_margin hRL (by change R ≤ Dw / 16; linarith only [hRL', hDw_ge2L, hL0])
      (fun t ht ↦ (hasDerivAt_farPhi_chain (y := y) (y' := y') (hfar_Ioo t ht) (hsc_Ioo t ht)
        hfar_strict).1)
      (fun t ht ↦ (hasDerivAt_farPhi_chain (y := y) (y' := y') (hfar_Ioo t ht) (hsc_Ioo t ht)
        hfar_strict).2.1)
      (fun t ht ↦ (hasDerivAt_farPhi_chain (y := y) (y' := y') (hfar_Ioo t ht) (hsc_Ioo t ht)
        hfar_strict).2.2)
      (fun t ht ↦ (hfar_deriv_bds t ht).1) (fun t ht ↦ (hfar_deriv_bds t ht).2.1)
      (fun t ht ↦ (hfar_deriv_bds t ht).2.2.1) (fun t ht ↦ (hfar_deriv_bds t ht).2.2.2)
    have herr_bar := operator_error_bound_of_deriv_bounds (le_of_lt hN) hN1 hκ' hΔb hN_bulk hL0
      (M₀ := tricomiDivK0 κ' * (128 * M_far))
      (M₁ := tricomiDivK1 κ' (1 / 4) * (128 * M_far))
      (M₂ := tricomiDivK2 κ' (1 / 4) (5 / 16) * (128 * M_far))
      (M₃ := tricomiDivK3 κ' (1 / 4) (5 / 16) (45 / 64) * (128 * M_far))
      (by rw [tricomiDivK0_def]; positivity)
      (by rw [tricomiDivK1_def, rhoB1]; positivity)
      (by rw [tricomiDivK2_def, rhoB1, rhoB2]; positivity)
      (by rw [tricomiDivK3_def, rhoB1, rhoB2, rhoB3]; positivity)
      (by dsimp only [yL', s_L]; linarith only [hL0])
      (by dsimp only [yR', s_R]; linarith only [hL0])
      hyL'_sc hyR'_sc hsL_cdf hsR_cdf hedge_sep y_s u k hu_in_s hu_ne hy_ne hz_bulk hz_all
      hDy_margin hRL (by linarith only [hRL, hDy_geL])
      (fun t ht ↦ (hasDerivAt_barrierFn_chain (c_b := c_b) (hbar_Ioo t ht) (hsc_Ioo t ht)).1)
      (fun t ht ↦ (hasDerivAt_barrierFn_chain (c_b := c_b) (hbar_Ioo t ht) (hsc_Ioo t ht)).2.1)
      (fun t ht ↦ (hasDerivAt_barrierFn_chain (c_b := c_b) (hbar_Ioo t ht) (hsc_Ioo t ht)).2.2)
      (fun t ht ↦ (hbar_deriv_bds t ht).1) (fun t ht ↦ (hbar_deriv_bds t ht).2.1)
      (fun t ht ↦ (hbar_deriv_bds t ht).2.2.1) (fun t ht ↦ (hbar_deriv_bds t ht).2.2.2)
    -- Continuum operator exact identity for `farPhi` and lower bound for `barrierFn`.
    have hcont_far := continuumOp_farPhi_eq hN1 hwL_mem.1
      (by dsimp only [w_L, s_L]; linarith only [hL0]) (hu_in_s k).1 (hu_in_s k).2
      (by dsimp only [w_R, s_R]; linarith only [hL0]) hwR_mem.2 hfar_strict (y := y) (y' := y')
    have hcont_bar := continuumOp_barrierFn_ge hcb_nn hyL'_sc
      (by dsimp only [yL', s_L]; linarith only [hL0]) (hu_in_s k).1 (hu_in_s k).2
      (by dsimp only [yR', s_R]; linarith only [hL0]) hyR'_sc
    -- Tail integrals of `farPhi` (`≤ 16 * N * M_far * L_0^{1/4} * ((x - yL')^{-5/4} + ...)`).
    have htail_bd : (N : ℝ) *
        |∫ t in w_L..s_L, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2| +
        (N : ℝ) *
        |∫ t in s_R..w_R, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2| ≤
        16 * (N : ℝ) * M_far * L_0 ^ (1 / 4 : ℝ) *
          ((x - yL') ^ (-(5 / 4 : ℝ)) + (yR' - x) ^ (-(5 / 4 : ℝ))) := by
      have hg_cont := continuousOn_farG hfar_strict (y := y) (y' := y')
      have hg_bdL : ∀ t ∈ Icc w_L s_L,
          |farG w_L w_R S_far y y' y_s t| ≤ M_far := fun t ht ↦ by
        by_cases he : t = w_L
        · subst he; rw [farG_def]
          have h0 : ∀ r ∈ S_far, tricomiKernel w_L w_R (y_s r) w_L = 0 := fun r _ ↦ by
            rw [tricomiKernel_def]; simp
          rw [Finset.sum_eq_zero fun r hr ↦ by rw [h0 r hr, mul_zero], mul_zero, abs_zero]
          exact hMfar_pos.le
        · have hto : t ∈ Ioo w_L w_R := ⟨lt_of_le_of_ne ht.1 (Ne.symm he),
            by dsimp only [s_L, w_R] at ht ⊢; linarith only [ht.2, hyLR, hL0]⟩
          exact (farG_deriv_le_farGAbs hto hfar_strict (y := y) (y' := y')).1.trans
            (hfar_env t hto)
      have hg_bdR : ∀ t ∈ Icc s_R w_R,
          |farG w_L w_R S_far y y' y_s t| ≤ M_far := fun t ht ↦ by
        by_cases he : t = w_R
        · subst he; rw [farG_def]
          have h0 : ∀ r ∈ S_far, tricomiKernel w_L w_R (y_s r) w_R = 0 := fun r _ ↦ by
            rw [tricomiKernel_def]; simp
          rw [Finset.sum_eq_zero fun r hr ↦ by rw [h0 r hr, mul_zero], mul_zero, abs_zero]
          exact hMfar_pos.le
        · have hto : t ∈ Ioo w_L w_R :=
            ⟨by dsimp only [s_R, w_L] at ht ⊢; linarith only [ht.1, hyLR, hL0],
             lt_of_le_of_ne ht.2 he⟩
          exact (farG_deriv_le_farGAbs hto hfar_strict (y := y) (y' := y')).1.trans
            (hfar_env t hto)
      have hgiL : IntervalIntegrable (farG w_L w_R S_far y y' y_s) volume w_L s_L :=
        (hg_cont.mono (Icc_subset_Icc le_rfl
          (by dsimp only [s_L, w_R]; linarith only [hyLR, hL0]))).intervalIntegrable_of_Icc
            (by dsimp only [w_L, s_L]; linarith only [hL0])
      have hgiR : IntervalIntegrable (farG w_L w_R S_far y y' y_s) volume s_R w_R :=
        (hg_cont.mono (Icc_subset_Icc
          (by dsimp only [s_R, w_L]; linarith only [hyLR, hL0]) le_rfl)).intervalIntegrable_of_Icc
            (by dsimp only [s_R, w_R]; linarith only [hL0])
      have htL := abs_tail_integral_le (by dsimp only [w_L, s_L]; linarith only [hL0])
        (hu_in_s k).1 hMfar_pos.le hgiL hg_bdL
      have htR := abs_tail_integral_right_le (by dsimp only [s_R, w_R]; linarith only [hL0])
        (hu_in_s k).2 hMfar_pos.le hgiR hg_bdR
      have hL_pow : M_far * (s_L - w_L) / ((x - s_L) * (x - w_L)) ≤
          16 * M_far * L_0 ^ (1 / 4 : ℝ) * (x - yL') ^ (-(5 / 4 : ℝ)) := by
        have hsw : s_L - w_L = L_0 := by dsimp only [s_L, w_L]; ring
        have hxyL_pos : 0 < x - yL' := by linarith only [hxyL, hL0]
        have hxy_le : x - yL' ≤ 4 * (x - s_L) := by dsimp only [yL', s_L]; linarith only [hxsL]
        have hden : (x - yL') ^ 2 / 16 ≤ (x - s_L) * (x - w_L) := by
          have h1 : (x - s_L) ≤ x - w_L := by dsimp only [s_L, w_L]; linarith only [hL0]
          nlinarith only [hxy_le, h1, hxsL, hL0]
        have hinv := inv_sq_le_rpow_five_fourths (d := x - yL') hL0 (by linarith only [hxyL, hL0])
        have hL_id : L_0 * L_0 ^ (-(3 / 4 : ℝ)) = L_0 ^ (1 / 4 : ℝ) := by
          rw [show L_0 * L_0 ^ (-(3 / 4 : ℝ)) = L_0 ^ (1 : ℝ) * L_0 ^ (-(3 / 4 : ℝ)) by
            rw [Real.rpow_one], ← Real.rpow_add hL0]
          norm_num
        rw [hsw]
        calc M_far * L_0 / ((x - s_L) * (x - w_L))
            ≤ M_far * L_0 / ((x - yL') ^ 2 / 16) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = 16 * M_far * L_0 * (1 / (x - yL') ^ 2) := by
              field_simp [hxyL_pos.ne']
          _ ≤ 16 * M_far * L_0 * (L_0 ^ (-(3 / 4 : ℝ)) * (x - yL') ^ (-(5 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = 16 * M_far * (L_0 * L_0 ^ (-(3 / 4 : ℝ))) * (x - yL') ^ (-(5 / 4 : ℝ)) := by ring
          _ = 16 * M_far * L_0 ^ (1 / 4 : ℝ) * (x - yL') ^ (-(5 / 4 : ℝ)) := by rw [hL_id]
      have hR_pow : M_far * (w_R - s_R) / ((s_R - x) * (w_R - x)) ≤
          16 * M_far * L_0 ^ (1 / 4 : ℝ) * (yR' - x) ^ (-(5 / 4 : ℝ)) := by
        have hsw : w_R - s_R = L_0 := by dsimp only [s_R, w_R]; ring
        have hxyR_pos : 0 < yR' - x := by linarith only [hxyR, hL0]
        have hxy_le : yR' - x ≤ 4 * (s_R - x) := by dsimp only [yR', s_R]; linarith only [hxsR]
        have hden : (yR' - x) ^ 2 / 16 ≤ (s_R - x) * (w_R - x) := by
          have h1 : (s_R - x) ≤ w_R - x := by dsimp only [s_R, w_R]; linarith only [hL0]
          nlinarith only [hxy_le, h1, hxsR, hL0]
        have hinv := inv_sq_le_rpow_five_fourths (d := yR' - x) hL0 (by linarith only [hxyR, hL0])
        have hL_id : L_0 * L_0 ^ (-(3 / 4 : ℝ)) = L_0 ^ (1 / 4 : ℝ) := by
          rw [show L_0 * L_0 ^ (-(3 / 4 : ℝ)) = L_0 ^ (1 : ℝ) * L_0 ^ (-(3 / 4 : ℝ)) by
            rw [Real.rpow_one], ← Real.rpow_add hL0]
          norm_num
        rw [hsw]
        calc M_far * L_0 / ((s_R - x) * (w_R - x))
            ≤ M_far * L_0 / ((yR' - x) ^ 2 / 16) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = 16 * M_far * L_0 * (1 / (yR' - x) ^ 2) := by
              field_simp [hxyR_pos.ne']
          _ ≤ 16 * M_far * L_0 * (L_0 ^ (-(3 / 4 : ℝ)) * (yR' - x) ^ (-(5 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = 16 * M_far * (L_0 * L_0 ^ (-(3 / 4 : ℝ))) * (yR' - x) ^ (-(5 / 4 : ℝ)) := by ring
          _ = 16 * M_far * L_0 ^ (1 / 4 : ℝ) * (yR' - x) ^ (-(5 / 4 : ℝ)) := by rw [hL_id]
      have h1 := mul_le_mul_of_nonneg_left (htL.trans hL_pow) hN_pos.le
      have h2 := mul_le_mul_of_nonneg_left (htR.trans hR_pow) hN_pos.le
      linarith only [h1, h2, show (N : ℝ) *
          (16 * M_far * L_0 ^ (1 / 4 : ℝ) * (x - yL') ^ (-(5 / 4 : ℝ))) +
        (N : ℝ) *
          (16 * M_far * L_0 ^ (1 / 4 : ℝ) * (yR' - x) ^ (-(5 / 4 : ℝ))) =
        16 * (N : ℝ) * M_far * L_0 ^ (1 / 4 : ℝ) *
          ((x - yL') ^ (-(5 / 4 : ℝ)) + (yR' - x) ^ (-(5 / 4 : ℝ))) by ring]
    -- Surplus of `N * continuumOp barrierFn` minus `tail`.
    have hsurplus : 32 * (N : ℝ) * M_far * L_0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ)) ≤
        (N : ℝ) * continuumOp s_L s_R (barrierFn c_b yL' yR') (barrierDeriv c_b yL' yR') x -
          ((N : ℝ) * |∫ t in w_L..s_L, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2| +
           (N : ℝ) * |∫ t in s_R..w_R, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2|) := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hsum_ge : Dy ^ (-(5 / 4 : ℝ)) ≤
          (x - yL') ^ (-(5 / 4 : ℝ)) + (yR' - x) ^ (-(5 / 4 : ℝ)) := by
        rcases le_total (x - yL') (yR' - x) with hle | hle
        · have hmin : Dy = x - yL' := min_eq_left hle
          have hnn : 0 ≤ (yR' - x) ^ (-(5 / 4 : ℝ)) :=
            Real.rpow_nonneg (by linarith only [hxyR, hL0]) _
          rw [hmin]; linarith only [hnn]
        · have hmin : Dy = yR' - x := min_eq_right hle
          have hnn : 0 ≤ (x - yL') ^ (-(5 / 4 : ℝ)) :=
            Real.rpow_nonneg (by linarith only [hxyL, hL0]) _
          rw [hmin]; linarith only [hnn]
      have hbar_48 : 48 * (N : ℝ) * M_far * L_0 ^ (1 / 4 : ℝ) *
          ((x - yL') ^ (-(5 / 4 : ℝ)) + (yR' - x) ^ (-(5 / 4 : ℝ))) ≤
          (N : ℝ) * continuumOp s_L s_R (barrierFn c_b yL' yR')
            (barrierDeriv c_b yL' yR') x := by
        have hpos_sum : 0 ≤ (x - yL') ^ (-(5 / 4 : ℝ)) + (yR' - x) ^ (-(5 / 4 : ℝ)) :=
          add_nonneg (Real.rpow_nonneg (by linarith only [hxyL, hL0]) _)
            (Real.rpow_nonneg (by linarith only [hxyR, hL0]) _)
        have hcoeff : 48 * M_far * L_0 ^ (1 / 4 : ℝ) ≤ c_b * (Real.pi / 4) := by
          dsimp only [c_b]
          have hnn : 0 ≤ M_far * L_0 ^ (1 / 4 : ℝ) := by positivity
          nlinarith only [hpi3, hnn]
        calc 48 * (N : ℝ) * M_far * L_0 ^ (1 / 4 : ℝ) *
              ((x - yL') ^ (-(5 / 4 : ℝ)) + (yR' - x) ^ (-(5 / 4 : ℝ)))
            = (N : ℝ) * ((48 * M_far * L_0 ^ (1 / 4 : ℝ)) *
                ((x - yL') ^ (-(5 / 4 : ℝ)) + (yR' - x) ^ (-(5 / 4 : ℝ)))) := by ring
          _ ≤ (N : ℝ) * (c_b * (Real.pi / 4) *
                ((x - yL') ^ (-(5 / 4 : ℝ)) + (yR' - x) ^ (-(5 / 4 : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoeff hpos_sum) hN_pos.le
          _ ≤ (N : ℝ) * continuumOp s_L s_R (barrierFn c_b yL' yR')
                (barrierDeriv c_b yL' yR') x :=
              mul_le_mul_of_nonneg_left hcont_bar hN_pos.le
      have h32 := mul_le_mul_of_nonneg_left hsum_ge
        (by positivity : 0 ≤ 32 * (N : ℝ) * M_far * L_0 ^ (1 / 4 : ℝ))
      linarith only [hbar_48, htail_bd, h32,
        show 48 * (N : ℝ) * M_far * L_0 ^ (1 / 4 : ℝ) *
            ((x - yL') ^ (-(5 / 4 : ℝ)) + (yR' - x) ^ (-(5 / 4 : ℝ))) -
          16 * (N : ℝ) * M_far * L_0 ^ (1 / 4 : ℝ) *
            ((x - yL') ^ (-(5 / 4 : ℝ)) + (yR' - x) ^ (-(5 / 4 : ℝ))) =
          32 * (N : ℝ) * M_far * L_0 ^ (1 / 4 : ℝ) *
            ((x - yL') ^ (-(5 / 4 : ℝ)) + (yR' - x) ^ (-(5 / 4 : ℝ))) by ring]
    -- Show `err_far_bound + err_bar_bound ≤ 32 * N * M_far * L_0^{1/4} * Dy^{-5/4}`.
    set E_edge := 120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4
    set m_e := κ' * Real.pi / 16
    set Llog := max 0 (Real.log (4 / L_0))
    have hK0_nn : 0 ≤ tricomiDivK0 κ' := by rw [tricomiDivK0_def]; positivity
    have hK1f_nn : 0 ≤ tricomiDivK1 κ' 2 := by rw [tricomiDivK1_def, rhoB1_def]; positivity
    have hK2f_nn : 0 ≤ tricomiDivK2 κ' 2 5 := by
      rw [tricomiDivK2_def, rhoB1_def, rhoB2_def]; positivity
    have hK3f_nn : 0 ≤ tricomiDivK3 κ' 2 5 18 := by
      rw [tricomiDivK3_def, rhoB1_def, rhoB2_def, rhoB3_def]; positivity
    have hK1b_nn : 0 ≤ tricomiDivK1 κ' (1 / 4) := by rw [tricomiDivK1_def, rhoB1_def]; positivity
    have hK2b_nn : 0 ≤ tricomiDivK2 κ' (1 / 4) (5 / 16) := by
      rw [tricomiDivK2_def, rhoB1_def, rhoB2_def]; positivity
    have hK3b_nn : 0 ≤ tricomiDivK3 κ' (1 / 4) (5 / 16) (45 / 64) := by
      rw [tricomiDivK3_def, rhoB1_def, rhoB2_def, rhoB3_def]; positivity
    have hcomb_alg := tricomi_err_combine_le hN_pos hR_pos hL0 hMfar_pos.le
      hK0_nn hK1f_nn hK2f_nn hK3f_nn hK1b_nn hK2b_nn hK3b_nn
      (le_max_left 0 (Real.log (4 / L_0))) hDw_pos hDy_pos hDy_geL hDy_le4 hDy_le2Dw
      (by positivity : 0 ≤ E_edge) (by positivity : 0 < m_e)
      (by rwa [tricomiErrBulk_def] at hbulk_scale)
      (by rwa [tricomiErrEdge_def] at hedge_scale)
    -- Near-exterior `S_near` bulk domination via `C_0 / (x - y_s r)²` (term by term!).
    have hnear_bulk : ∀ r : BlockExt N a K, r ∉ S_far → |y' r - y r| ≤ 2 * Δ_b := by
      intro r hr
      have hmem : ¬(y_s r ≤ y_L - 3 * L_0 ∨ y_R + 3 * L_0 ≤ y_s r) := by
        simpa [S_far] using hr
      push Not at hmem
      refine hdiff_bulk r ?_ ?_ <;> by_contra hnb <;> push Not at hnb
      · have htol := rigidityTol_le_global hN1 τ r.1
        have hcls := classicalIncLoc_mem_cell_Ioo r.1
        have hcdf_q : cdf (semicircleReal 0 1) (semicircleCell N (r.1.val + 1)) =
            (r.1.val + 1 : ℝ) / (N : ℝ) := by
          rw [cdf_semicircleCell hN1 (Nat.le_of_lt_succ (Nat.lt_succ_of_le r.1.isLt))]
          push_cast; rfl
        have hlt1 : (r.1.val + 1 : ℝ) / (N : ℝ) < κ' / 2 := (div_lt_iff₀ hN_pos).mpr hnb
        have hq_le : semicircleCell N (r.1.val + 1) ≤ w_L := by
          by_contra hgt; push Not at hgt
          have := (cdf (semicircleReal 0 1)).mono hgt.le; rw [hcdf_q] at this
          linarith only [hwL_cdf, this, hlt1, hκ'_pos]
        have hdiff := cdf_semicircle_sub_le hq_le; rw [hcdf_q] at hdiff
        have hgap := mul_le_mul_of_nonneg_left (by linarith only [hwL_cdf, hlt1, hdiff] :
          κ' / 8 ≤ Real.pi⁻¹ * (w_L - semicircleCell N (r.1.val + 1))) Real.pi_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at hgap
        have hys_hi := (abs_le.mp (hys_all r)).2
        have hpk : 0 < κ' * Real.pi := by positivity
        dsimp only [w_L] at hgap
        linarith only [hmem.1, hys_hi, hcls.2, hgap, htol, hedge_sep, hnear_sep, hpk]
      · have htol := rigidityTol_le_global hN1 τ r.1
        have hcls := classicalIncLoc_mem_cell_Ioo r.1
        have hcdf_q : cdf (semicircleReal 0 1) (semicircleCell N r.1.val) =
            (r.1.val : ℝ) / (N : ℝ) := cdf_semicircleCell hN1 r.1.isLt.le
        have hgt1 : 1 - κ' / 2 < (r.1.val : ℝ) / (N : ℝ) := (lt_div_iff₀ hN_pos).mpr hnb
        have hq_ge : w_R ≤ semicircleCell N r.1.val := by
          by_contra hlt; push Not at hlt
          have := (cdf (semicircleReal 0 1)).mono hlt.le; rw [hcdf_q] at this
          linarith only [hwR_cdf, this, hgt1, hκ'_pos]
        have hdiff := cdf_semicircle_sub_le hq_ge; rw [hcdf_q] at hdiff
        have hgap := mul_le_mul_of_nonneg_left (by linarith only [hwR_cdf, hgt1, hdiff] :
          κ' / 8 ≤ Real.pi⁻¹ * (semicircleCell N r.1.val - w_R)) Real.pi_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at hgap
        have hys_lo := (abs_le.mp (hys_all r)).1
        have hpk : 0 < κ' * Real.pi := by positivity
        dsimp only [w_R] at hgap
        linarith only [hmem.2, hys_lo, hcls.1, hgap, htol, hedge_sep, hnear_sep, hpk]
    have hnear_sum_nn : 0 ≤ (∑ r : BlockExt N a K, C_0 / (x - y_s r) ^ 2) +
        (∑ r ∈ E_in, barrierFn c_b yL' yR' (y_s r) / (x - y_s r) ^ 2) +
        σ * (∑ r ∈ E_in, farPhi w_L w_R S_far y y' y_s (y_s r) / (x - y_s r) ^ 2) -
        σ * (∑ r ∈ Finset.univ \ S_far, (y' r - y r) / (x - y_s r) ^ 2) := by
      have hE_sub : E_in ⊆ Finset.univ \ S_far := fun r hr ↦ by
        have hm := (Finset.mem_filter.mp hr).2
        rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ r, ?_⟩
        simp only [S_far, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_le]
        exact ⟨by dsimp only [s_L] at hm; linarith only [hm.1, hL0],
               by dsimp only [s_R] at hm; linarith only [hm.2, hL0]⟩
      have hterm : ∀ r : BlockExt N a K,
          0 ≤ C_0 / (x - y_s r) ^ 2 +
            (if r ∈ E_in then barrierFn c_b yL' yR' (y_s r) / (x - y_s r) ^ 2 +
                σ * (farPhi w_L w_R S_far y y' y_s (y_s r) / (x - y_s r) ^ 2) else 0) -
            (if r ∈ Finset.univ \ S_far then σ * ((y' r - y r) / (x - y_s r) ^ 2) else 0) := by
        intro r
        have hC0 : C_0 = 2 * Δ_b + 2 * tricomiDivK0 κ' * M_far +
            Δ₀ * tricomiDivK1 κ' 2 * M_far / L_0 := tricomiShiftC0_def _ _ _ _ _
        have hC0_tail : 0 ≤ Δ₀ * tricomiDivK1 κ' 2 * M_far / L_0 := by positivity
        split_ifs with h1 h2 h2
        · have hr_not : r ∉ S_far := (Finset.mem_sdiff.mp h2).2
          have hdy_bd := hnear_bulk r hr_not
          have hm := (Finset.mem_filter.mp h1).2
          have hr_in : y_s r ∈ Icc s_L s_R := ⟨hm.1.le, hm.2.le⟩
          have hb_nn : 0 ≤ barrierFn c_b yL' yR' (y_s r) := by
            rw [barrierFn_def]
            refine div_nonneg ?_ (stdSemicircleDensity_nonneg _)
            rw [barrG_def, fracBarrierL_def, fracBarrierR_def]
            exact mul_nonneg hcb_nn (add_nonneg
              (Real.rpow_nonneg (sub_pos.mpr (hbar_Ioo _ hr_in).1).le _)
              (Real.rpow_nonneg (sub_pos.mpr (hbar_Ioo _ hr_in).2).le _))
          have hf_bd : |σ * farPhi w_L w_R S_far y y' y_s (y_s r)| ≤
              tricomiDivK0 κ' * M_far := by
            rw [abs_mul, hσ_abs, one_mul]; exact (hfar_deriv_bds _ hr_in).1
          have hσy : |σ * (y' r - y r)| ≤ 2 * Δ_b := by
            rw [abs_mul, hσ_abs, one_mul]; exact hdy_bd
          have hK0M_nn : 0 ≤ tricomiDivK0 κ' * M_far := mul_nonneg hK0_nn hMfar_pos.le
          have hnum : 0 ≤ C_0 + barrierFn c_b yL' yR' (y_s r) +
              σ * farPhi w_L w_R S_far y y' y_s (y_s r) - σ * (y' r - y r) := by
            linarith only [hC0, hC0_tail, hb_nn, (abs_le.mp hf_bd).1, (abs_le.mp hσy).2,
              hK0M_nn]
          calc (0 : ℝ) ≤ (C_0 + barrierFn c_b yL' yR' (y_s r) +
                σ * farPhi w_L w_R S_far y y' y_s (y_s r) - σ * (y' r - y r)) /
                (x - y_s r) ^ 2 := div_nonneg hnum (sq_nonneg _)
            _ = _ := by ring
        · exact False.elim (h2 (hE_sub h1))
        · have hr_not : r ∉ S_far := (Finset.mem_sdiff.mp h2).2
          have hσy : |σ * (y' r - y r)| ≤ 2 * Δ_b := by
            rw [abs_mul, hσ_abs, one_mul]; exact hnear_bulk r hr_not
          have hK0M_nn : 0 ≤ tricomiDivK0 κ' * M_far := mul_nonneg hK0_nn hMfar_pos.le
          have hnum : 0 ≤ C_0 - σ * (y' r - y r) := by
            linarith only [hC0, hC0_tail, (abs_le.mp hσy).2, hK0M_nn]
          calc (0 : ℝ) ≤ (C_0 - σ * (y' r - y r)) / (x - y_s r) ^ 2 :=
                div_nonneg hnum (sq_nonneg _)
            _ = _ := by ring
        · rw [add_zero, sub_zero]
          have hK0M_nn : 0 ≤ tricomiDivK0 κ' * M_far := mul_nonneg hK0_nn hMfar_pos.le
          exact div_nonneg (by linarith only [hC0, hC0_tail, hΔb, hK0M_nn])
            (sq_nonneg _)
      have hsum := Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ hterm r
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
      have hi1 : ∑ r : BlockExt N a K,
          (if r ∈ E_in then barrierFn c_b yL' yR' (y_s r) / (x - y_s r) ^ 2 +
            σ * (farPhi w_L w_R S_far y y' y_s (y_s r) / (x - y_s r) ^ 2) else 0) =
          (∑ r ∈ E_in, barrierFn c_b yL' yR' (y_s r) / (x - y_s r) ^ 2) +
            σ * ∑ r ∈ E_in, farPhi w_L w_R S_far y y' y_s (y_s r) / (x - y_s r) ^ 2 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib, Finset.mul_sum]
      have hi2 : ∑ r : BlockExt N a K,
          (if r ∈ Finset.univ \ S_far then σ * ((y' r - y r) / (x - y_s r) ^ 2) else 0) =
          σ * ∑ r ∈ Finset.univ \ S_far, (y' r - y r) / (x - y_s r) ^ 2 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
      rw [hi1, hi2] at hsum
      linarith only [hsum]
    -- Split `∑ r : BlockExt, (y' r - y r) / (x - y_s r)²` into `S_far` and `univ \ S_far`.
    have hsplit_ext : ∑ r : BlockExt N a K, (y' r - y r) / (x - y_s r) ^ 2 =
        (∑ r ∈ S_far, (y' r - y r) / (x - y_s r) ^ 2) +
          ∑ r ∈ Finset.univ \ S_far, (y' r - y r) / (x - y_s r) ^ 2 :=
      (Finset.sum_sdiff (Finset.subset_univ S_far)).symm.trans (add_comm _ _)
    have hC0_nn : 0 ≤ (N : ℝ) / 2 * C_0 := by
      have hC0 : C_0 = 2 * Δ_b + 2 * tricomiDivK0 κ' * M_far +
          Δ₀ * tricomiDivK1 κ' 2 * M_far / L_0 := tricomiShiftC0_def _ _ _ _ _
      rw [hC0]; positivity
    -- Combine EVERYTHING: `S_far` cancels identically!
    have hfar_err_signed :
        |σ * (blockDiscreteOp y_s (farPhi w_L w_R S_far y y' y_s)
            (farPhiDeriv w_L w_R S_far y y' y_s) (farPhiDeriv2 w_L w_R S_far y y' y_s) u k -
          (N : ℝ) * continuumOp s_L s_R (farPhi w_L w_R S_far y y' y_s)
            (farPhiDeriv w_L w_R S_far y y' y_s) x -
          ∑ r ∈ E_in, farPhi w_L w_R S_far y y' y_s (y_s r) / (x - y_s r) ^ 2)| ≤
        (N : ℝ) * R * (3776 * (tricomiDivK0 κ' * M_far) +
            (480 + 64 * Llog) * (tricomiDivK1 κ' 2 * M_far) +
            3 * (tricomiDivK2 κ' 2 5 * M_far) + tricomiDivK3 κ' 2 5 18 * M_far) / Dw ^ 2 +
          4 * E_edge / m_e ^ 3 * (tricomiDivK0 κ' * M_far) +
          2 * E_edge / m_e ^ 2 * (tricomiDivK1 κ' 2 * M_far / Dw) := by
      rw [abs_mul, hσ_abs, one_mul]; exact herr_far
    have htail_signed :
        |σ * ((N : ℝ) * ∫ t in w_L..s_L, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2) +
         σ * ((N : ℝ) * ∫ t in s_R..w_R, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2)| ≤
        (N : ℝ) * |∫ t in w_L..s_L, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2| +
        (N : ℝ) * |∫ t in s_R..w_R, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2| := by
      have t1 := abs_add_le
        (σ * ((N : ℝ) * ∫ t in w_L..s_L, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2))
        (σ * ((N : ℝ) * ∫ t in s_R..w_R, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2))
      simpa only [abs_mul, hσ_abs, one_mul, abs_of_pos hN_pos] using t1
    have hcont_far_N : (N : ℝ) * continuumOp s_L s_R (farPhi w_L w_R S_far y y' y_s)
        (farPhiDeriv w_L w_R S_far y y' y_s) x =
        (∑ r ∈ S_far, (y' r - y r) / (x - y_s r) ^ 2) +
        (N : ℝ) * (∫ t in w_L..s_L, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2) +
        (N : ℝ) * (∫ t in s_R..w_R, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2) := hcont_far
    have hmain : σ * ∑ r : BlockExt N a K, (y' r - y r) / (x - y_s r) ^ 2 ≤
        blockDiscreteOp y_s ψ ψ' ψ'' u k := by
      rw [hlin, hsplit_ext]
      have htail_absL :
          |(N : ℝ) * ∫ t in w_L..s_L, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2| =
          (N : ℝ) * |∫ t in w_L..s_L, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2| := by
        rw [abs_mul, abs_of_pos hN_pos]
      have htail_absR :
          |(N : ℝ) * ∫ t in s_R..w_R, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2| =
          (N : ℝ) * |∫ t in s_R..w_R, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2| := by
        rw [abs_mul, abs_of_pos hN_pos]
      have hsurp' : 32 * (N : ℝ) * M_far * L_0 ^ (1 / 4 : ℝ) * Dy ^ (-(5 / 4 : ℝ)) ≤
          (N : ℝ) * continuumOp s_L s_R (barrierFn c_b yL' yR') (barrierDeriv c_b yL' yR') x -
          (|(N : ℝ) * ∫ t in w_L..s_L, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2| +
           |(N : ℝ) * ∫ t in s_R..w_R, farG w_L w_R S_far y y' y_s t / (x - t) ^ 2|) := by
        rwa [htail_absL, htail_absR]
      have htail' := (abs_le.mp htail_signed).1
      rw [← htail_absL, ← htail_absR] at htail'
      exact tricomi_final_algebra hC0_nn hnear_sum_nn hcont_far_N
        (abs_le.mp hfar_err_signed).1 (abs_le.mp herr_bar).1 htail' hsurp' hcomb_alg
    -- Wall-augmented inequality via direct wall-term nonnegativity.
    have hx_in_s : x ∈ Icc s_L s_R := ⟨(hu_in_s k).1.le, (hu_in_s k).2.le⟩
    have hwall_nn : 0 ≤ (1 / Δ₀ ^ 2) * wallPhiDeriv2
        ((x - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) * ψ x +
        (1 / Δ₀) * wallPhiDeriv
        ((x - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) * ψ' x := by
      set v := (x - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀
      have hcompat : Δ₀ * |ψ' x| ≤ ψ x := (hpt_bounds x hx_in_s).2.1
      have hw2_nn : 0 ≤ wallPhiDeriv2 v := wallPhiDeriv2_nonneg v
      have habs : |(1 / Δ₀) * wallPhiDeriv v * ψ' x| ≤
          (1 / Δ₀ ^ 2) * wallPhiDeriv2 v * ψ x := by
        rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hΔ0)]
        calc (1 / Δ₀) * |wallPhiDeriv v| * |ψ' x|
            = (1 / Δ₀ ^ 2) * |wallPhiDeriv v| * (Δ₀ * |ψ' x|) := by field_simp [hΔ0.ne']
          _ ≤ (1 / Δ₀ ^ 2) * wallPhiDeriv2 v * ψ x :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left (abs_wallPhiDeriv_le_wallPhiDeriv2 v) (by positivity))
                hcompat (by positivity) (mul_nonneg (by positivity) hw2_nn)
      linarith only [(abs_le.mp habs).1]
    exact ⟨hmain, by linarith only [hmain, hwall_nn]⟩

end ProbabilityTheory
