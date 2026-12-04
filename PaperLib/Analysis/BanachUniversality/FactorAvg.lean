/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachUniversality.FactorDecay

/-!
# Average-Rademacher Trace-Factorization Decay Bounds

Proves a general trace-factorization decay bound for operators factoring through a normed space
satisfying an `L₁`-Rademacher cotype-`q` inequality, together with its specialization to subspaces
of `ℓ₁`-direct sums of finite-dimensional `ℓ_r` spaces (`2 ≤ r m ≤ q ≤ 4`).

## Main declarations

- `PaperLib.NormedSpace.factor_trace_bound_of_cotype_l1`: abstract average-Rademacher
  trace-factorization bound through a space satisfying an `L₁`-Rademacher cotype-`q` inequality.
- `PaperLib.NormedSpace.factor_trace_bound_avg`: specialization to subspaces of `ℓ₁`-direct sums
  of finite-dimensional `PiLp` spaces with `2 ≤ r m ≤ q ≤ 4`.
-/

open scoped BigOperators
open NormedSpace.JohnsonSzankowski

namespace PaperLib.NormedSpace

/-- **Abstract average-Rademacher trace-factorization bound**: if an operator `A ∘ B` on a real
normed space `X` factors through a real normed space `Y` satisfying an `L₁`-Rademacher cotype-`q`
inequality (`1 ≤ q`) with constant `K ≥ 0`, where `‖A‖ ≤ M_A`, `‖B‖ ≤ M_B`, `‖φ j‖ ≤ C` for all
`j : Fin N`, and `(2 ^ N)⁻¹ * ∑ ε, ‖rademacherSum u ε‖ ≤ R`, then the normalized trace is bounded
by `K * C * M_A * M_B * R * N ^ (-(1 / q))`. -/
public theorem factor_trace_bound_of_cotype_l1
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {N : ℕ} (hN : 0 < N) (u : Fin N → X) (φ : Fin N → StrongDual ℝ X)
    {C M_A M_B R q K : ℝ} (hq : 1 ≤ q) (hK : 0 ≤ K)
    (hφ : ∀ j, ‖φ j‖ ≤ C)
    (hu : (2 ^ N : ℝ)⁻¹ * ∑ ε : Fin N → Bool, ‖rademacherSum u ε‖ ≤ R)
    (A : Y →L[ℝ] X) (B : X →L[ℝ] Y) (hA : ‖A‖ ≤ M_A) (hB : ‖B‖ ≤ M_B)
    (hcotype : ∀ y : Fin N → Y,
      (∑ j : Fin N, ‖y j‖ ^ q) ^ (1 / q) ≤
        K * ((2 ^ N : ℝ)⁻¹ * ∑ ε : Fin N → Bool, ‖rademacherSum y ε‖)) :
    |(∑ j : Fin N, φ j (A (B (u j)))) / (N : ℝ)| ≤
      K * C * M_A * M_B * R * (N : ℝ) ^ (-(1 / q)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hC : 0 ≤ C := le_trans (norm_nonneg (φ ⟨0, hN⟩)) (hφ ⟨0, hN⟩)
  have hMA : 0 ≤ M_A := le_trans (norm_nonneg A) hA
  have hMB : 0 ≤ M_B := le_trans (norm_nonneg B) hB
  let y : Fin N → Y := fun j ↦ B (u j)
  have hrad_y : ∀ ε : Fin N → Bool, ‖rademacherSum y ε‖ ≤ M_B * ‖rademacherSum u ε‖ :=
    fun ε ↦ by
      have hmap : rademacherSum y ε = B (rademacherSum u ε) := by
        dsimp [y]
        rw [rademacherSum_def, rademacherSum_def]
        simp [map_sum, map_smul]
      rw [hmap]
      exact le_trans (B.le_opNorm _) (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  have hrad_avg : (2 ^ N : ℝ)⁻¹ * ∑ ε : Fin N → Bool, ‖rademacherSum y ε‖ ≤ M_B * R := by
    calc (2 ^ N : ℝ)⁻¹ * ∑ ε : Fin N → Bool, ‖rademacherSum y ε‖
        ≤ (2 ^ N : ℝ)⁻¹ * ∑ ε : Fin N → Bool, M_B * ‖rademacherSum u ε‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hrad_y ε) (by positivity)
      _ = M_B * ((2 ^ N : ℝ)⁻¹ * ∑ ε : Fin N → Bool, ‖rademacherSum u ε‖) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ M_B * R := mul_le_mul_of_nonneg_left hu hMB
  have hy_rpow : (∑ j : Fin N, ‖y j‖ ^ q) ^ (1 / q) ≤ K * (M_B * R) :=
    le_trans (hcotype y) (mul_le_mul_of_nonneg_left hrad_avg hK)
  have hy_sum : ∑ j : Fin N, ‖y j‖ ≤ (N : ℝ) ^ (1 - 1 / q) * (K * (M_B * R)) :=
    le_trans (sum_le_card_rpow hN hq (fun j ↦ ‖y j‖) (fun j ↦ norm_nonneg _))
      (mul_le_mul_of_nonneg_left hy_rpow (Real.rpow_nonneg hNpos.le _))
  have hterm : ∀ j : Fin N, |φ j (A (y j))| ≤ C * M_A * ‖y j‖ := fun j ↦ by
    have h1 : |φ j (A (y j))| ≤ ‖φ j‖ * ‖A (y j)‖ := (φ j).le_opNorm _
    have h2 : ‖A (y j)‖ ≤ M_A * ‖y j‖ :=
      le_trans (A.le_opNorm _) (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    calc |φ j (A (y j))| ≤ ‖φ j‖ * ‖A (y j)‖ := h1
      _ ≤ C * (M_A * ‖y j‖) := mul_le_mul (hφ j) h2 (norm_nonneg _) hC
      _ = C * M_A * ‖y j‖ := by ring
  rw [abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
  calc |∑ j : Fin N, φ j (A (B (u j)))|
      ≤ ∑ j : Fin N, |φ j (A (y j))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin N, C * M_A * ‖y j‖ := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = C * M_A * ∑ j : Fin N, ‖y j‖ := by rw [← Finset.mul_sum]
    _ ≤ C * M_A * ((N : ℝ) ^ (1 - 1 / q) * (K * (M_B * R))) :=
        mul_le_mul_of_nonneg_left hy_sum (mul_nonneg hC hMA)
    _ = K * C * M_A * M_B * R * (N : ℝ) ^ (-(1 / q)) * (N : ℝ) := by
        have hpow : (N : ℝ) ^ (1 - 1 / q) = (N : ℝ) ^ (-(1 / q)) * (N : ℝ) := by
          conv_rhs =>
            arg 2
            rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hNpos]
          congr 1
          ring
        rw [hpow]
        ring

/-- **Average-Rademacher trace-factorization decay bound**: if `A ∘ B` on a real normed space `X`
factors through a subspace `S ≤ lp G 1`, where `G m = ℓ_{r m}^{d m}` with `2 ≤ r m ≤ q ≤ 4` for
all `m`, and `u` satisfies `(2 ^ N)⁻¹ * ∑ ε, ‖rademacherSum u ε‖ ≤ C_u * N^(1/p)`, then the
normalized trace is bounded by `6 * C * M₀^2 * C_u * N^{1/p - 1/q}`. -/
public theorem factor_trace_bound_avg
    {I : Type*} (d : I → ℕ) (r : I → ℝ)
    [∀ m, Fact (1 ≤ ENNReal.ofReal (r m))]
    {q : ℝ} (hq2 : 2 ≤ q) (hq4 : q ≤ 4)
    (hr : ∀ m, 2 ≤ r m ∧ r m ≤ q)
    (S : Submodule ℝ (lp (fun m : I ↦ PiLp (ENNReal.ofReal (r m)) (fun _ : Fin (d m) ↦ ℝ)) 1))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : ℕ} (hN : 0 < N) (u : Fin N → X) (φ : Fin N → StrongDual ℝ X)
    {C C_u p M₀ : ℝ}
    (hφ : ∀ j, ‖φ j‖ ≤ C)
    (hu : (2 ^ N : ℝ)⁻¹ * ∑ ε : Fin N → Bool, ‖rademacherSum u ε‖ ≤ C_u * (N : ℝ) ^ (1 / p))
    (A : S →L[ℝ] X) (B : X →L[ℝ] S) (hA : ‖A‖ ≤ M₀) (hB : ‖B‖ ≤ M₀) :
    |(∑ j : Fin N, φ j (A (B (u j)))) / (N : ℝ)| ≤
      6 * C * M₀ ^ 2 * C_u * (N : ℝ) ^ (1 / p - 1 / q) := by
  have hq1 : 1 ≤ q := by linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcotype : ∀ y : Fin N → S,
      (∑ j : Fin N, ‖y j‖ ^ q) ^ (1 / q) ≤
        6 * ((2 ^ N : ℝ)⁻¹ * ∑ ε : Fin N → Bool, ‖rademacherSum y ε‖) := fun y ↦ by
    let y' : Fin N →
        lp (fun m : I ↦ PiLp (ENNReal.ofReal (r m)) (fun _ : Fin (d m) ↦ ℝ)) 1 :=
      fun j ↦ (y j).1
    have hcotype_m :
        ∀ (m : I) (z : Fin N → PiLp (ENNReal.ofReal (r m)) (fun _ : Fin (d m) ↦ ℝ)),
          (∑ j : Fin N, ‖z j‖ ^ q) ^ (1 / q) ≤
            6 * ((2 ^ N : ℝ)⁻¹ * ∑ ε : Fin N → Bool, ‖rademacherSum z ε‖) :=
      fun m z ↦ piLp_cotype_l1 (hr m).1 (hr m).2 hq4 z
    have hrad : ∀ ε : Fin N → Bool, rademacherSum y' ε = (rademacherSum y ε).1 := fun ε ↦ by
      rw [rademacherSum_def, rademacherSum_def, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (Submodule.coe_smul (boolSign (ε j)) (y j)).symm
    have hres := lp_one_cotype_l1 hq1 (by norm_num) hcotype_m y'
    have h1 : (∑ j : Fin N, ‖y' j‖ ^ q) = ∑ j : Fin N, ‖y j‖ ^ q := rfl
    have h2 : (∑ ε : Fin N → Bool, ‖rademacherSum y' ε‖) =
        ∑ ε : Fin N → Bool, ‖rademacherSum y ε‖ := by
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [hrad ε]
      rfl
    rw [h1, h2] at hres
    exact hres
  have hbound :=
    factor_trace_bound_of_cotype_l1 hN u φ hq1 (by norm_num : (0 : ℝ) ≤ 6) hφ hu A B hA hB hcotype
  refine le_trans hbound (le_of_eq ?_)
  have hpq : (N : ℝ) ^ (1 / p) * (N : ℝ) ^ (-(1 / q)) = (N : ℝ) ^ (1 / p - 1 / q) := by
    rw [← Real.rpow_add hNpos]
    ring_nf
  calc 6 * C * M₀ * M₀ * (C_u * (N : ℝ) ^ (1 / p)) * (N : ℝ) ^ (-(1 / q))
      = 6 * C * M₀ ^ 2 * C_u * ((N : ℝ) ^ (1 / p) * (N : ℝ) ^ (-(1 / q))) := by ring
    _ = 6 * C * M₀ ^ 2 * C_u * (N : ℝ) ^ (1 / p - 1 / q) := by rw [hpq]

end PaperLib.NormedSpace
