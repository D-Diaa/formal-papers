/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.InducedOperatorNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Normed.Field.Basic

/-!
# Multi-Layer Feedforward Postactivations and Spectral Moment Transfer

Paper-independent formulation of the bias-free multi-layer feedforward postactivation map
`PaperLib.Optimization.mlpPostAct`, one-step Euclidean norm-squared transfer under matrix spectral
norms and Lipschitz activations vanishing at zero, deterministic multi-layer norm bounds under
spectral width scaling, and almost-everywhere expected squared postactivation upper bounds.

## Main declarations

- `PaperLib.Optimization.mlpPostAct`: 1-based layer-indexed forward postactivations `h^{(ℓ)}(z)`
  of a bias-free feedforward network with layer widths `d : ℕ → ℕ`, elementwise activation
  `σ : ℝ → ℝ`, and weight matrices `W ℓ : Matrix (Fin (d ℓ)) (Fin (d (ℓ - 1))) ℝ`.
- `PaperLib.Optimization.mlpPostAct_zero`, `PaperLib.Optimization.mlpPostAct_succ`,
  `PaperLib.Optimization.mlpPostAct_apply`, `PaperLib.Optimization.mlpPostAct_of_one_le`:
  definitional and recursive layer identities.
- `PaperLib.Optimization.norm_sq_mlpPostAct_succ_le`: one-step Euclidean norm-squared bound
  `‖h^{(k+1)}(z)‖_2^2 ≤ K^2 * spectralNorm (W (k + 1))^2 * ‖h^{(k)}(z)‖_2^2`.
- `PaperLib.Optimization.norm_sq_mlpPostAct_le`: deterministic multi-layer bound
  `‖h^{(m)}(z)‖_2^2 ≤ (C^2 * K^2)^m * (d m / d 0) * ‖z‖_2^2` under layerwise spectral scaling
  `spectralNorm (W j) ≤ C * √(d j / d (j - 1))`.
- `PaperLib.Optimization.integral_norm_sq_mlpPostAct_le`: expected squared postactivation upper
  bound `E[‖h^{(m)}(z)‖_2^2] ≤ (C^2 * K^2)^m * (d m / d 0) * E[‖z‖_2^2]` when the spectral
  scaling holds `ℙ`-almost everywhere.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators Matrix NNReal

namespace PaperLib.Optimization

section MLPPostAct

/-- 1-based layer-indexed forward postactivations `h^{(ℓ)}(z)` of a bias-free feedforward neural
network with layer widths `d : ℕ → ℕ`, elementwise activation `σ : ℝ → ℝ`, and weight matrices
`W ℓ : Matrix (Fin (d ℓ)) (Fin (d (ℓ - 1))) ℝ`. -/
@[expose]
def mlpPostAct (d : ℕ → ℕ) (σ : ℝ → ℝ)
    (W : ∀ ℓ : ℕ, Matrix (Fin (d ℓ)) (Fin (d (ℓ - 1))) ℝ) (z : Fin (d 0) → ℝ) :
    ∀ ℓ : ℕ, Fin (d ℓ) → ℝ
  | 0 => z
  | k + 1 => fun i ↦ σ ((W (k + 1) *ᵥ mlpPostAct d σ W z k) i)

/-- Base case `h^{(0)}(z) = z` of `PaperLib.Optimization.mlpPostAct`. -/
@[simp, grind =] theorem mlpPostAct_zero (d : ℕ → ℕ) (σ : ℝ → ℝ)
    (W : ∀ ℓ : ℕ, Matrix (Fin (d ℓ)) (Fin (d (ℓ - 1))) ℝ) (z : Fin (d 0) → ℝ) :
    mlpPostAct d σ W z 0 = z := rfl

/-- Recursive step `h^{(k+1)}(z)_i = σ ((W^{(k+1)} h^{(k)}(z))_i)` of
`PaperLib.Optimization.mlpPostAct`. -/
@[simp, grind =] theorem mlpPostAct_succ (d : ℕ → ℕ) (σ : ℝ → ℝ)
    (W : ∀ ℓ : ℕ, Matrix (Fin (d ℓ)) (Fin (d (ℓ - 1))) ℝ) (z : Fin (d 0) → ℝ) (k : ℕ) :
    mlpPostAct d σ W z (k + 1) = fun i ↦ σ ((W (k + 1) *ᵥ mlpPostAct d σ W z k) i) := rfl

/-- Coordinatewise formula `h^{(k+1)}(z)_i = σ ((W^{(k+1)} h^{(k)}(z))_i)`. -/
theorem mlpPostAct_apply (d : ℕ → ℕ) (σ : ℝ → ℝ)
    (W : ∀ ℓ : ℕ, Matrix (Fin (d ℓ)) (Fin (d (ℓ - 1))) ℝ) (z : Fin (d 0) → ℝ) (k : ℕ)
    (i : Fin (d (k + 1))) :
    mlpPostAct d σ W z (k + 1) i = σ ((W (k + 1) *ᵥ mlpPostAct d σ W z k) i) := rfl

/-- Layer equation for `1 ≤ ℓ`:
`h^{(ℓ)}(z) = fun i ↦ σ ((W^{(ℓ)} h^{(ℓ - 1)}(z))_i)`. -/
theorem mlpPostAct_of_one_le (d : ℕ → ℕ) (σ : ℝ → ℝ)
    (W : ∀ ℓ : ℕ, Matrix (Fin (d ℓ)) (Fin (d (ℓ - 1))) ℝ) (z : Fin (d 0) → ℝ)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    mlpPostAct d σ W z ℓ = fun i ↦ σ ((W ℓ *ᵥ mlpPostAct d σ W z (ℓ - 1)) i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hℓ)
  rfl

end MLPPostAct

section SpectralTransfer

private lemma norm_toLp_two_sq_local {n : Type*} [Fintype n] (v : n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : n, v i ^ 2 := by
  rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_mulVec_le_spectralNorm_local {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) (v : n → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ v)‖ ^ 2 ≤ Matrix.spectralNorm M ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
  have hlin : ‖WithLp.toLp 2 (M *ᵥ v)‖ = ‖M.toEuclideanLin (WithLp.toLp 2 v)‖ := rfl
  rw [hlin]
  have hle : ‖M.toEuclideanLin (WithLp.toLp 2 v)‖ ≤
      Matrix.spectralNorm M * ‖WithLp.toLp 2 v‖ :=
    Matrix.norm_toEuclideanLin_le_spectralNorm M (WithLp.toLp 2 v)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rwa [mul_pow] at hsq

private lemma norm_sq_mlpPostAct_le_mulVec_local (d : ℕ → ℕ) {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ0 : σ 0 = 0) (hσ : LipschitzWith K σ)
    (W : ∀ ℓ : ℕ, Matrix (Fin (d ℓ)) (Fin (d (ℓ - 1))) ℝ) (z : Fin (d 0) → ℝ)
    (k : ℕ) :
    ‖WithLp.toLp 2 (mlpPostAct d σ W z (k + 1))‖ ^ 2 ≤
      (K : ℝ) ^ 2 * ‖WithLp.toLp 2 (W (k + 1) *ᵥ mlpPostAct d σ W z k)‖ ^ 2 := by
  rw [norm_toLp_two_sq_local, norm_toLp_two_sq_local, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hpt := hσ.dist_le_mul ((W (k + 1) *ᵥ mlpPostAct d σ W z k) i) 0
  rw [Real.dist_eq, Real.dist_eq, hσ0, sub_zero, sub_zero] at hpt
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hpt 2
  rw [sq_abs, mul_pow, sq_abs] at hsq
  simpa [mlpPostAct_apply] using hsq

/-- One-step Euclidean norm-squared bound for `PaperLib.Optimization.mlpPostAct` under a
Lipschitz activation vanishing at `0`:
`‖h^{(k+1)}(z)‖_2^2 ≤ K^2 * spectralNorm (W (k + 1))^2 * ‖h^{(k)}(z)‖_2^2`. -/
theorem norm_sq_mlpPostAct_succ_le (d : ℕ → ℕ) {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ0 : σ 0 = 0) (hσ : LipschitzWith K σ)
    (W : ∀ ℓ : ℕ, Matrix (Fin (d ℓ)) (Fin (d (ℓ - 1))) ℝ) (z : Fin (d 0) → ℝ) (k : ℕ) :
    ‖WithLp.toLp 2 (mlpPostAct d σ W z (k + 1))‖ ^ 2 ≤
      (K : ℝ) ^ 2 * Matrix.spectralNorm (W (k + 1)) ^ 2 *
        ‖WithLp.toLp 2 (mlpPostAct d σ W z k)‖ ^ 2 := by
  have hact := norm_sq_mlpPostAct_le_mulVec_local d hσ0 hσ W z k
  have hspec := norm_sq_mulVec_le_spectralNorm_local (W (k + 1)) (mlpPostAct d σ W z k)
  exact (hact.trans (mul_le_mul_of_nonneg_left hspec (sq_nonneg _))).trans_eq (by ring)

/-- Deterministic multi-layer Euclidean norm-squared bound for
`PaperLib.Optimization.mlpPostAct` under spectral width scaling: when `d k > 0` for all `k ≤ m`,
`σ 0 = 0`, `σ` is `K`-Lipschitz, and `spectralNorm (W j) ≤ C * √(d j / d (j - 1))` for all
`1 ≤ j ≤ m`, one has `‖h^{(m)}(z)‖_2^2 ≤ (C^2 * K^2)^m * (d m / d 0) * ‖z‖_2^2`. -/
theorem norm_sq_mlpPostAct_le (d : ℕ → ℕ) {σ : ℝ → ℝ} {K : ℝ≥0} {C : ℝ} (m : ℕ)
    (hd : ∀ k ≤ m, 0 < d k) (hσ0 : σ 0 = 0) (hσ : LipschitzWith K σ)
    (W : ∀ ℓ : ℕ, Matrix (Fin (d ℓ)) (Fin (d (ℓ - 1))) ℝ) (z : Fin (d 0) → ℝ)
    (hW : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      Matrix.spectralNorm (W j) ≤ C * Real.sqrt ((d j : ℝ) / (d (j - 1) : ℝ))) :
    ‖WithLp.toLp 2 (mlpPostAct d σ W z m)‖ ^ 2 ≤
      (C ^ 2 * (K : ℝ) ^ 2) ^ m * ((d m : ℝ) / (d 0 : ℝ)) * ‖WithLp.toLp 2 z‖ ^ 2 := by
  induction m with
  | zero =>
    have hd0_pos : (0 : ℝ) < d 0 := Nat.cast_pos.mpr (hd 0 le_rfl)
    rw [mlpPostAct_zero, pow_zero, one_mul, div_self hd0_pos.ne', one_mul]
  | succ r ihr =>
    have hdr_pos : (0 : ℝ) < d r := Nat.cast_pos.mpr (hd r (Nat.le_succ r))
    have ihr' := ihr (fun k hk ↦ hd k (Nat.le_succ_of_le hk))
      (fun j hj1 hj2 ↦ hW j hj1 (Nat.le_succ_of_le hj2))
    have hspec_le : Matrix.spectralNorm (W (r + 1)) ≤
        C * Real.sqrt ((d (r + 1) : ℝ) / (d r : ℝ)) :=
      hW (r + 1) (Nat.succ_pos r) le_rfl
    have hspec_sq : Matrix.spectralNorm (W (r + 1)) ^ 2 ≤
        C ^ 2 * ((d (r + 1) : ℝ) / (d r : ℝ)) := by
      have hsq := pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hspec_le 2
      rwa [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at hsq
    have hstep : ‖WithLp.toLp 2 (mlpPostAct d σ W z (r + 1))‖ ^ 2 ≤
        (K : ℝ) ^ 2 * (C ^ 2 * ((d (r + 1) : ℝ) / (d r : ℝ))) *
          ‖WithLp.toLp 2 (mlpPostAct d σ W z r)‖ ^ 2 := by
      refine (norm_sq_mlpPostAct_succ_le d hσ0 hσ W z r).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hspec_sq (sq_nonneg _)) (sq_nonneg _)
    have hcoef : 0 ≤ (K : ℝ) ^ 2 * (C ^ 2 * ((d (r + 1) : ℝ) / (d r : ℝ))) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    calc ‖WithLp.toLp 2 (mlpPostAct d σ W z (r + 1))‖ ^ 2
        ≤ (K : ℝ) ^ 2 * (C ^ 2 * ((d (r + 1) : ℝ) / (d r : ℝ))) *
            ((C ^ 2 * (K : ℝ) ^ 2) ^ r * ((d r : ℝ) / (d 0 : ℝ)) *
              ‖WithLp.toLp 2 z‖ ^ 2) :=
          hstep.trans (mul_le_mul_of_nonneg_left ihr' hcoef)
      _ = (C ^ 2 * (K : ℝ) ^ 2) ^ (r + 1) * ((d (r + 1) : ℝ) / (d 0 : ℝ)) *
            ‖WithLp.toLp 2 z‖ ^ 2 := by
          rw [pow_succ']
          field_simp [hdr_pos.ne']
          ring

/-- Expected squared postactivation upper bound under almost-everywhere spectral scaling:
when `d k > 0` for all `k ≤ m`, `σ 0 = 0`, `σ` is `K`-Lipschitz, `‖z‖_2^2` is `ℙ`-integrable,
and `spectralNorm (W ω j) ≤ C * √(d j / d (j - 1))` for all `1 ≤ j ≤ m` `ℙ`-almost everywhere,
one has `E[‖h^{(m)}(z)‖_2^2] ≤ (C^2 * K^2)^m * (d m / d 0) * E[‖z‖_2^2]`. -/
theorem integral_norm_sq_mlpPostAct_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} (d : ℕ → ℕ) {σ : ℝ → ℝ} {K : ℝ≥0} {C : ℝ} (m : ℕ)
    (hd : ∀ k ≤ m, 0 < d k) (hσ0 : σ 0 = 0) (hσ : LipschitzWith K σ)
    (W : Ω → ∀ ℓ : ℕ, Matrix (Fin (d ℓ)) (Fin (d (ℓ - 1))) ℝ) (z : Ω → Fin (d 0) → ℝ)
    (hz_int : Integrable (fun ω ↦ ‖WithLp.toLp 2 (z ω)‖ ^ 2) ℙ)
    (hW : ∀ᵐ ω ∂ℙ, ∀ j : ℕ, 1 ≤ j → j ≤ m →
      Matrix.spectralNorm (W ω j) ≤ C * Real.sqrt ((d j : ℝ) / (d (j - 1) : ℝ))) :
    (∫ ω, ‖WithLp.toLp 2 (mlpPostAct d σ (W ω) (z ω) m)‖ ^ 2 ∂ℙ) ≤
      (C ^ 2 * (K : ℝ) ^ 2) ^ m * ((d m : ℝ) / (d 0 : ℝ)) *
        ∫ ω, ‖WithLp.toLp 2 (z ω)‖ ^ 2 ∂ℙ := by
  let coeff : ℝ := (C ^ 2 * (K : ℝ) ^ 2) ^ m * ((d m : ℝ) / (d 0 : ℝ))
  have hpt : ∀ᵐ ω ∂ℙ, ‖WithLp.toLp 2 (mlpPostAct d σ (W ω) (z ω) m)‖ ^ 2 ≤
      coeff * ‖WithLp.toLp 2 (z ω)‖ ^ 2 :=
    hW.mono fun ω hω ↦ norm_sq_mlpPostAct_le d m hd hσ0 hσ (W ω) (z ω) hω
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (hz_int.const_mul coeff) hpt

end SpectralTransfer

end PaperLib.Optimization

end
