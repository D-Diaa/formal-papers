/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Fejer
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Endpoint Sharpness of the Torus Riesz Projection at `p = 1`

This module proves that the Riesz projection on `Lᵖ(𝕋)` (`1 < p < ∞`), constructed in
`PaperLib.Analysis.Complex.HardySpace.TorusRieszProjection`, fails to extend to a bounded
operator on `L¹(𝕋)`.

The proof pairs the `L¹`-normalized Fejér kernel (`TauCeti.fejerKernel`) of order `M = 2N`
against the uniformly bounded antisymmetric conjugate-Dirichlet trigonometric polynomial
`g_N(x) = ∑_{k=1}^N (e_{-k}(x) - e_k(x)) / k`, whose uniform `L^∞` bound follows from Abel
summation and Jordan's inequality `Real.mul_le_sin`, while the pairing produces at least
`(1 / 2) ∑_{k=1}^N 1 / k`, contradicting divergence of the harmonic series.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.AddCircle.conjDirichletPoly`: the antisymmetric conjugate-Dirichlet polynomial
  `x ↦ ∑_{k=1}^N (e_{-k}(x) - e_k(x)) / k` on `AddCircle T`.

## Main results

* `PaperLib.Real.abs_sum_sin_le_of_pos_le_pi`: Dirichlet sine-sum bound
  `|∑_{k=1}^m sin(k θ)| ≤ π / θ` for `0 < θ ≤ π`.
* `PaperLib.Real.abs_sum_sin_div_le`: uniform conjugate-Dirichlet partial-sum bound
  `|∑_{k=1}^N sin(k θ) / k| ≤ 1 + 2π` for `0 ≤ θ ≤ π`.
* `PaperLib.AddCircle.conjDirichletPoly_zero`, `PaperLib.AddCircle.conjDirichletPoly_succ`,
  `PaperLib.AddCircle.continuous_conjDirichletPoly`, `PaperLib.AddCircle.conjDirichletPoly_neg`,
  `PaperLib.AddCircle.conjDirichletPoly_coe`, `PaperLib.AddCircle.norm_conjDirichletPoly_le`,
  `PaperLib.AddCircle.fourierCoeff_conjDirichletPoly`: regularity, parity, sine representation,
  uniform supremum bound `2 * (1 + 2π)`, and Fourier coefficients of `conjDirichletPoly`.
* `PaperLib.AddCircle.norm_fejerKernel_fourierLp_eq_one`: unit `L¹` norm of the Fejér kernel on
  `AddCircle T`.
* `PaperLib.AddCircle.not_exists_bounded_rieszProjection_one`: no bounded complex-linear operator
  on `L¹(𝕋)` fixes `fourierLp 1 n` for `n ≥ 0` and annihilates `fourierLp 1 n` for `n < 0`.
* `PaperLib.AddCircle.not_exists_bounded_rieszProjection_one_fourierCoeff`: Fourier-coefficient
  formulation of non-existence of a bounded Riesz projection on `L¹(𝕋)`.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), Third Edition, McGraw-Hill Book
  Company, Chapter 4 and Chapter 5, ISBN 0-07-100276-6.
* M. Riesz, *Sur les fonctions conjuguées*, Math. Z. **27** (1928), 218–244.
* A. Zygmund, *Trigonometric Series*, 3rd ed., Cambridge University Press (2002), Vol. I,
  Chapter II and Chapter VII.

## Tags

Riesz projection, Hardy space, Fejér kernel, conjugate Dirichlet kernel, L¹ sharpness
-/

public section

noncomputable section

open Filter Finset
open scoped Real

namespace PaperLib.Real

open _root_.Real

/-! ### Uniform Conjugate-Dirichlet Trigonometric Bounds -/

/-- For `0 < θ ≤ π`, the Dirichlet-type sine sum satisfies
`|∑_{k=1}^m sin(k θ)| ≤ π / θ`, proved via telescoping against `2 sin(θ / 2)` and Jordan's
inequality `Real.mul_le_sin`. -/
theorem abs_sum_sin_le_of_pos_le_pi {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ π) (m : ℕ) :
    |∑ k ∈ Finset.range m, sin (((k : ℝ) + 1) * θ)| ≤ π / θ := by
  have hsin_le : θ / π ≤ sin (θ / 2) := by
    have h := mul_le_sin (x := θ / 2) (by positivity) (by linarith)
    have hlin : 2 / π * (θ / 2) = θ / π := by ring
    linarith
  have hsin_pos : 0 < sin (θ / 2) := lt_of_lt_of_le (div_pos hθ0 pi_pos) hsin_le
  have htele : 2 * sin (θ / 2) * ∑ k ∈ Finset.range m, sin (((k : ℝ) + 1) * θ) =
      cos (θ / 2) - cos (((m : ℝ) + 1 / 2) * θ) := by
    rw [Finset.mul_sum]
    have hterm (k : ℕ) : 2 * sin (θ / 2) * sin (((k : ℝ) + 1) * θ) =
        cos (((k : ℝ) + 1 / 2) * θ) - cos ((((k + 1 : ℕ) : ℝ) + 1 / 2) * θ) := by
      have h2 := two_mul_sin_mul_sin (((k : ℝ) + 1) * θ) (θ / 2)
      push_cast
      have hl : ((k : ℝ) + 1) * θ - θ / 2 = ((k : ℝ) + 1 / 2) * θ := by ring
      have hr : ((k : ℝ) + 1) * θ + θ / 2 = ((k : ℝ) + 1 + 1 / 2) * θ := by ring
      rw [hl, hr] at h2
      linarith
    simp_rw [hterm]
    rw [Finset.sum_range_sub' (fun k ↦ cos (((k : ℝ) + 1 / 2) * θ)) m]
    congr 2
    simp
    ring
  have habs_tele :
      2 * sin (θ / 2) * |∑ k ∈ Finset.range m, sin (((k : ℝ) + 1) * θ)| ≤ 2 := by
    calc 2 * sin (θ / 2) * |∑ k ∈ Finset.range m, sin (((k : ℝ) + 1) * θ)|
        = |2 * sin (θ / 2) * ∑ k ∈ Finset.range m, sin (((k : ℝ) + 1) * θ)| := by
          rw [abs_mul, abs_of_pos (mul_pos two_pos hsin_pos)]
      _ = |cos (θ / 2) - cos (((m : ℝ) + 1 / 2) * θ)| := by rw [htele]
      _ ≤ |cos (θ / 2)| + |cos (((m : ℝ) + 1 / 2) * θ)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (abs_cos_le_one _) (abs_cos_le_one _)
      _ = 2 := by norm_num
  have h1 : |∑ k ∈ Finset.range m, sin (((k : ℝ) + 1) * θ)| ≤ 1 / sin (θ / 2) :=
    (le_div_iff₀ hsin_pos).mpr (by linarith)
  refine h1.trans ?_
  rw [div_le_div_iff₀ hsin_pos hθ0, one_mul, mul_comm]
  exact (div_le_iff₀ pi_pos).mp hsin_le

/-- Uniform conjugate-Dirichlet bound: for every `N : ℕ` and `θ ∈ [0, π]`,
`|∑_{k=1}^N sin(k θ) / k| ≤ 1 + 2π`. -/
theorem abs_sum_sin_div_le (N : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ π) :
    |∑ k ∈ Finset.range N, sin (((k : ℝ) + 1) * θ) / ((k : ℝ) + 1)| ≤ 1 + 2 * π := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · simp only [mul_zero, sin_zero, zero_div, Finset.sum_const_zero, abs_zero]
    positivity
  set K : ℕ := min N (Nat.floor (1 / θ))
  have hKN : K ≤ N := min_le_left _ _
  have hK_floor : (K : ℝ) ≤ 1 / θ := by
    calc (K : ℝ) ≤ (Nat.floor (1 / θ) : ℝ) := by exact_mod_cast min_le_right _ _
      _ ≤ 1 / θ := Nat.floor_le (by positivity)
  rw [← Finset.sum_range_add_sum_Ico _ hKN]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  -- Step 1: Bound the head block `0 ≤ k < K` via `|sin u| ≤ |u|`.
  · have hhead : |∑ k ∈ Finset.range K, sin (((k : ℝ) + 1) * θ) / ((k : ℝ) + 1)| ≤
        ∑ k ∈ Finset.range K, |sin (((k : ℝ) + 1) * θ) / ((k : ℝ) + 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ k ∈ Finset.range K,
        |sin (((k : ℝ) + 1) * θ) / ((k : ℝ) + 1)| ≤ θ := fun k _ ↦ by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      refine (div_le_div_of_nonneg_right abs_sin_le_abs (by positivity)).trans_eq ?_
      rw [abs_of_pos (mul_pos (by positivity) hθ_pos), mul_div_cancel_left₀ _ (by positivity)]
    calc |∑ k ∈ Finset.range K, sin (((k : ℝ) + 1) * θ) / ((k : ℝ) + 1)|
        ≤ ∑ k ∈ Finset.range K, θ := hhead.trans (Finset.sum_le_sum hterm)
      _ = (K : ℝ) * θ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 / θ) * θ := mul_le_mul_of_nonneg_right hK_floor hθ0
      _ = 1 := one_div_mul_cancel hθ_pos.ne'
  -- Step 2: Apply Abel summation to the tail block `K ≤ k < N`.
  · by_cases hKeq : K = N
    · rw [hKeq, Finset.Ico_self, Finset.sum_empty, abs_zero]
      positivity
    have hK_lt : K < N := lt_of_le_of_ne hKN hKeq
    have hK_eq : K = Nat.floor (1 / θ) := by omega
    have hK1_gt : 1 < ((K : ℝ) + 1) * θ := by
      have hlt : 1 / θ < (K : ℝ) + 1 := by rw [hK_eq]; exact Nat.lt_floor_add_one (1 / θ)
      exact (div_lt_iff₀ hθ_pos).mp hlt
    let S : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range m, sin (((k : ℝ) + 1) * θ)
    let T : ℕ → ℝ := fun m ↦ S m / ((m : ℝ) + 1)
    let B : ℝ := π / θ
    have hB : ∀ m : ℕ, |S m| ≤ B := fun m ↦ abs_sum_sin_le_of_pos_le_pi hθ_pos hθpi m
    have hS_step (k : ℕ) : S (k + 1) - S k = sin (((k : ℝ) + 1) * θ) := by
      dsimp [S]
      rw [Finset.sum_range_succ]
      ring
    have hsplit (k : ℕ) : sin (((k : ℝ) + 1) * θ) / ((k : ℝ) + 1) =
        (T (k + 1) - T k) + S (k + 1) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
      dsimp [T]
      rw [← hS_step k]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have hcast : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      field_simp
      ring
    have htele_T : ∑ k ∈ Finset.Ico K N, (T (k + 1) - T k) = T N - T K :=
      Finset.sum_Ico_sub T hKN
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, htele_T]
    have htail_sum :
        |∑ k ∈ Finset.Ico K N, S (k + 1) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))| ≤
          B * (1 / ((K : ℝ) + 1) - 1 / ((N : ℝ) + 1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsub_nn (k : ℕ) : 0 ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
      calc ∑ k ∈ Finset.Ico K N, |S (k + 1) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))|
          ≤ ∑ k ∈ Finset.Ico K N, B * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hsub_nn k)]
            exact mul_le_mul_of_nonneg_right (hB (k + 1)) (hsub_nn k)
        _ = B * - ∑ k ∈ Finset.Ico K N,
              (1 / (((k + 1 : ℕ) : ℝ) + 1) - 1 / ((k : ℝ) + 1)) := by
            rw [← Finset.mul_sum]
            congr 1
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
        _ = B * (1 / ((K : ℝ) + 1) - 1 / ((N : ℝ) + 1)) := by
            rw [Finset.sum_Ico_sub (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) hKN]
            ring
    calc |T N - T K + ∑ k ∈ Finset.Ico K N, S (k + 1) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))|
        ≤ |T N - T K| +
            |∑ k ∈ Finset.Ico K N, S (k + 1) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))| :=
          abs_add_le _ _
      _ ≤ (|T N| + |T K|) + B * (1 / ((K : ℝ) + 1) - 1 / ((N : ℝ) + 1)) :=
          add_le_add (abs_sub _ _) htail_sum
      _ ≤ (B / ((N : ℝ) + 1) + B / ((K : ℝ) + 1)) +
            B * (1 / ((K : ℝ) + 1) - 1 / ((N : ℝ) + 1)) := by
          refine add_le_add (add_le_add ?_ ?_) le_rfl
          · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
            exact div_le_div_of_nonneg_right (hB N) (by positivity)
          · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (K : ℝ) + 1)]
            exact div_le_div_of_nonneg_right (hB K) (by positivity)
      _ = 2 * B / ((K : ℝ) + 1) := by ring
      _ = 2 * π / (((K : ℝ) + 1) * θ) := by
          have hθne : θ ≠ 0 := hθ_pos.ne'
          have hKne : (K : ℝ) + 1 ≠ 0 := by positivity
          dsimp [B]
          field_simp
      _ ≤ 2 * π := div_le_self (by positivity) hK1_gt.le

end PaperLib.Real

open Complex MeasureTheory
open scoped ComplexConjugate ENNReal NNReal
open _root_.AddCircle

namespace PaperLib.AddCircle

/-! ### Conjugate-Dirichlet Polynomial and Fejér Kernel in `L¹(𝕋)` -/

/-- The antisymmetric conjugate-Dirichlet trigonometric polynomial
`x ↦ ∑_{k=1}^N (e_{-k}(x) - e_k(x)) / k` on `AddCircle T`. -/
def conjDirichletPoly {T : ℝ} (N : ℕ) (x : AddCircle T) : ℂ :=
  ∑ k ∈ Finset.range N, ((k : ℂ) + 1)⁻¹ *
    (fourier (T := T) (-((k + 1 : ℕ) : ℤ)) x -
      fourier (T := T) ((k + 1 : ℕ) : ℤ) x)

/-- At order `0`, `conjDirichletPoly` vanishes identically. -/
@[simp]
theorem conjDirichletPoly_zero {T : ℝ} (x : AddCircle T) :
    conjDirichletPoly (T := T) 0 x = 0 := by
  simp [conjDirichletPoly]

/-- Recurrence relation for `conjDirichletPoly` in the order `N`. -/
theorem conjDirichletPoly_succ {T : ℝ} (N : ℕ) (x : AddCircle T) :
    conjDirichletPoly (T := T) (N + 1) x = conjDirichletPoly (T := T) N x +
      ((N : ℂ) + 1)⁻¹ *
        (fourier (T := T) (-((N + 1 : ℕ) : ℤ)) x -
          fourier (T := T) ((N + 1 : ℕ) : ℤ) x) := by
  simp [conjDirichletPoly, Finset.sum_range_succ]

/-- `conjDirichletPoly` is continuous on `AddCircle T`. -/
@[fun_prop]
theorem continuous_conjDirichletPoly {T : ℝ} (N : ℕ) :
    Continuous (conjDirichletPoly (T := T) N) := by
  unfold conjDirichletPoly
  fun_prop

/-- `conjDirichletPoly` is odd under reflection `x ↦ -x`. -/
@[simp]
theorem conjDirichletPoly_neg {T : ℝ} (N : ℕ) (x : AddCircle T) :
    conjDirichletPoly (T := T) N (-x) = -conjDirichletPoly (T := T) N x := by
  unfold conjDirichletPoly
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_neg]
  congr 1
  have hfn (m : ℤ) : fourier (T := T) m (-x) = fourier (T := T) (-m) x := by
    simp only [fourier_apply, smul_neg, neg_smul]
  rw [hfn, neg_neg, hfn, neg_sub]

/-- Real-parameter evaluation of `conjDirichletPoly` on `AddCircle T` in terms of sines. -/
theorem conjDirichletPoly_coe {T : ℝ} (N : ℕ) (t : ℝ) :
    conjDirichletPoly (T := T) N (t : AddCircle T) =
      (-2 * Complex.I) *
        ((∑ k ∈ Finset.range N,
          Real.sin (2 * π * ((k : ℝ) + 1) * t / T) / ((k : ℝ) + 1) : ℝ) : ℂ) := by
  have hz (z : ℂ) : star z - z = (-2 * Complex.I) * (z.im : ℂ) := by
    apply Complex.ext
    · simp [RCLike.star_def]
    · simp [RCLike.star_def]; ring
  have hterm (k : ℕ) :
      ((k : ℂ) + 1)⁻¹ *
        (fourier (T := T) (-((k + 1 : ℕ) : ℤ)) (t : AddCircle T) -
          fourier (T := T) ((k + 1 : ℕ) : ℤ) (t : AddCircle T)) =
        (-2 * Complex.I) *
          ((Real.sin (2 * π * ((k : ℝ) + 1) * t / T) / ((k : ℝ) + 1) : ℝ) : ℂ) := by
    have hpos : fourier (T := T) ((k + 1 : ℕ) : ℤ) (t : AddCircle T) =
        Complex.exp (((2 * π * ((k : ℝ) + 1) * t / T : ℝ) : ℂ) * Complex.I) := by
      rw [fourier_coe_apply]
      push_cast
      ring_nf
    have hsub : fourier (T := T) (-((k + 1 : ℕ) : ℤ)) (t : AddCircle T) -
        fourier (T := T) ((k + 1 : ℕ) : ℤ) (t : AddCircle T) =
        (-2 * Complex.I) * ((Real.sin (2 * π * ((k : ℝ) + 1) * t / T) : ℝ) : ℂ) := by
      rw [fourier_neg, ← RCLike.star_def, hz, hpos, Complex.exp_ofReal_mul_I_im]
    rw [hsub]
    push_cast
    ring
  unfold conjDirichletPoly
  simp_rw [hterm, ← Finset.mul_sum]
  push_cast
  rfl

/-- Uniform supremum bound: `‖conjDirichletPoly N x‖ ≤ 2 * (1 + 2π)` for all `N : ℕ` and
`x : AddCircle T`. -/
theorem norm_conjDirichletPoly_le {T : ℝ} [Fact (0 < T)] (N : ℕ) (x : AddCircle T) :
    ‖conjDirichletPoly (T := T) N x‖ ≤ 2 * (1 + 2 * π) := by
  have hT : (0 : ℝ) < T := Fact.out
  let t : ℝ := equivIco T 0 x
  have ht_mem : t ∈ Set.Ico (0 : ℝ) (0 + T) := (equivIco T 0 x).2
  have htx : (t : AddCircle T) = x := coe_equivIco (p := T) (a := 0)
  have hnorm_of_le_half : ∀ {s : ℝ}, 0 ≤ s → s ≤ T / 2 →
      ‖conjDirichletPoly (T := T) N (s : AddCircle T)‖ ≤ 2 * (1 + 2 * π) := fun {s} hs0 hs1 ↦ by
    rw [conjDirichletPoly_coe, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hc : ‖(-2 : ℂ) * Complex.I‖ = 2 := by
      rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]
    rw [hc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsin_eq (k : ℕ) : Real.sin (2 * π * ((k : ℝ) + 1) * s / T) / ((k : ℝ) + 1) =
        Real.sin (((k : ℝ) + 1) * (2 * π * s / T)) / ((k : ℝ) + 1) := by ring_nf
    simp_rw [hsin_eq]
    have hθ_pi : 2 * π * s / T ≤ π := by
      rw [div_le_iff₀ hT]
      nlinarith [Real.pi_pos]
    exact PaperLib.Real.abs_sum_sin_div_le N (by positivity) hθ_pi
  rcases le_or_gt t (T / 2) with ht | ht
  · rw [← htx]
    exact hnorm_of_le_half ht_mem.1 ht
  · have hneg_x : ((T - t : ℝ) : AddCircle T) = -x := by
      rw [← htx, _root_.AddCircle.coe_sub, coe_period, zero_sub]
    rw [← norm_neg, ← conjDirichletPoly_neg, ← hneg_x]
    exact hnorm_of_le_half (by linarith [ht_mem.2]) (by linarith)

/-- Exact Fourier coefficients of `conjDirichletPoly`. -/
theorem fourierCoeff_conjDirichletPoly {T : ℝ} [Fact (0 < T)] (N : ℕ) (m : ℤ) :
    fourierCoeff (conjDirichletPoly (T := T) N) m =
      if 1 ≤ -m ∧ -m ≤ N then ((-m : ℂ))⁻¹
      else if 1 ≤ m ∧ m ≤ N then -(m : ℂ)⁻¹
      else 0 := by
  have hint (k : ℕ) : Integrable (fun x : AddCircle T ↦
      ((k : ℂ) + 1)⁻¹ * (fourier (T := T) (-((k + 1 : ℕ) : ℤ)) x -
        fourier (T := T) ((k + 1 : ℕ) : ℤ) x)) haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)
  have hpoly : conjDirichletPoly (T := T) N = ∑ k ∈ Finset.range N, fun x : AddCircle T ↦
      ((k : ℂ) + 1)⁻¹ * (fourier (T := T) (-((k + 1 : ℕ) : ℤ)) x -
        fourier (T := T) ((k + 1 : ℕ) : ℤ) x) := by
    ext x
    simp [conjDirichletPoly]
  rw [hpoly, fourierCoeff.sum (Finset.range N) _ (fun k _ ↦ hint k)]
  simp only [Finset.sum_apply, fourierCoeff.const_mul]
  have hsub (k : ℕ) :
      fourierCoeff (fun x : AddCircle T ↦
        fourier (T := T) (-((k + 1 : ℕ) : ℤ)) x -
          fourier (T := T) ((k + 1 : ℕ) : ℤ) x) m =
        (if m = -((k + 1 : ℕ) : ℤ) then (1 : ℂ) else 0) -
          (if m = ((k + 1 : ℕ) : ℤ) then 1 else 0) := by
    rw [TauCeti.fourierCoeff_sub
      ((fourier _).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((fourier _).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),
      fourierCoeff_fourier, fourierCoeff_fourier, Pi.single_apply, Pi.single_apply]
  simp_rw [hsub]
  split_ifs with hm_neg hm_pos
  · let k₀ : ℕ := (-m - 1).toNat
    have hk₀_range : k₀ ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hk₀_eq : ((k₀ + 1 : ℕ) : ℤ) = -m := by omega
    rw [Finset.sum_eq_single k₀]
    · have h1 : m = -((k₀ + 1 : ℕ) : ℤ) := by omega
      have h2 : m ≠ ((k₀ + 1 : ℕ) : ℤ) := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2), sub_zero, mul_one]
      congr 1
      have hcast : ((k₀ : ℂ) + 1) = (-m : ℂ) := by exact_mod_cast hk₀_eq
      exact hcast
    · intro k _ hk_ne
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), sub_self, mul_zero]
    · intro hk₀'
      exact absurd hk₀_range hk₀'
  · let k₀ : ℕ := (m - 1).toNat
    have hk₀_range : k₀ ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hk₀_eq : ((k₀ + 1 : ℕ) : ℤ) = m := by omega
    rw [Finset.sum_eq_single k₀]
    · have h1 : m ≠ -((k₀ + 1 : ℕ) : ℤ) := by omega
      have h2 : m = ((k₀ + 1 : ℕ) : ℤ) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), zero_sub, mul_neg, mul_one]
      congr 2
      have hcast : ((k₀ : ℂ) + 1) = (m : ℂ) := by exact_mod_cast hk₀_eq
      exact hcast
    · intro k _ hk_ne
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), sub_self, mul_zero]
    · intro hk₀'
      exact absurd hk₀_range hk₀'
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), sub_self, mul_zero]

private lemma fejerKernelLp_ae_eq_fejerKernel {T : ℝ} [Fact (0 < T)] (M : ℕ) :
    (((M : ℂ)⁻¹ • ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
        fourierLp (T := T) 1 ((j : ℤ) - l) : Lp ℂ 1 (haarAddCircle (T := T))) :
      AddCircle T → ℂ) =ᵐ[haarAddCircle]
      fun x ↦ (TauCeti.fejerKernel (T := T) M x : ℂ) := by
  have hsum1 (j : ℕ) :
      ((∑ l ∈ Finset.range M, fourierLp (T := T) 1 ((j : ℤ) - l) :
          Lp ℂ 1 (haarAddCircle (T := T))) : AddCircle T → ℂ) =ᵐ[haarAddCircle]
        fun x ↦ ∑ l ∈ Finset.range M, fourier (T := T) ((j : ℤ) - l) x := by
    have hs := Lp.coeFn_finsetSum (Finset.range M) fun l ↦ fourierLp (T := T) 1 ((j : ℤ) - l)
    have hterm : ∀ l ∈ Finset.range M, ∀ᵐ x ∂haarAddCircle (T := T),
        ((fourierLp (T := T) 1 ((j : ℤ) - l) : Lp ℂ 1 (haarAddCircle (T := T))) :
          AddCircle T → ℂ) x = fourier (T := T) ((j : ℤ) - l) x :=
      fun l _ ↦ coeFn_fourierLp (T := T) 1 _
    filter_upwards [hs, (eventually_all_finset (Finset.range M)).mpr hterm] with x h1 h2
    rw [h1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l hl ↦ h2 l hl
  have hsum2 := Lp.coeFn_finsetSum (Finset.range M)
    fun j ↦ ∑ l ∈ Finset.range M, fourierLp (T := T) 1 ((j : ℤ) - l)
  filter_upwards [Lp.coeFn_smul ((M : ℂ)⁻¹)
    (∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M, fourierLp (T := T) 1 ((j : ℤ) - l)),
    hsum2, (eventually_all_finset (Finset.range M)).mpr fun j _ ↦ hsum1 j] with x h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, Finset.sum_apply]
  have hinner : ∑ j ∈ Finset.range M,
      ((∑ l ∈ Finset.range M, fourierLp (T := T) 1 ((j : ℤ) - l) :
          Lp ℂ 1 (haarAddCircle (T := T))) : AddCircle T → ℂ) x =
      ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M, fourier (T := T) ((j : ℤ) - l) x :=
    Finset.sum_congr rfl fun j hj ↦ h3 j hj
  rw [hinner, ← TauCeti.ofReal_fejerKernel]

/-- The `L¹` Fejér kernel of positive order `M` on `AddCircle T` has `L¹` norm `1`. -/
theorem norm_fejerKernel_fourierLp_eq_one {T : ℝ} [Fact (0 < T)] {M : ℕ} (hM : 0 < M) :
    ‖((M : ℂ)⁻¹ • ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
        fourierLp (T := T) 1 ((j : ℤ) - l) : Lp ℂ 1 (haarAddCircle (T := T)))‖ = 1 := by
  let K : Lp ℂ 1 (haarAddCircle (T := T)) :=
    (M : ℂ)⁻¹ • ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M, fourierLp (T := T) 1 ((j : ℤ) - l)
  have hae : (K : AddCircle T → ℂ) =ᵐ[haarAddCircle]
      fun x ↦ (TauCeti.fejerKernel (T := T) M x : ℂ) :=
    fejerKernelLp_ae_eq_fejerKernel M
  have hcont : Continuous fun x : AddCircle T ↦ (TauCeti.fejerKernel (T := T) M x : ℂ) :=
    Complex.continuous_ofReal.comp (TauCeti.continuous_fejerKernel M)
  have hint_real : ∫ x : AddCircle T,
      ‖(TauCeti.fejerKernel (T := T) M x : ℂ)‖ ∂haarAddCircle = 1 := by
    have hnorm (x : AddCircle T) :
        ‖(TauCeti.fejerKernel (T := T) M x : ℂ)‖ = TauCeti.fejerKernel (T := T) M x := by
      rw [Complex.norm_real, Real.norm_of_nonneg (TauCeti.fejerKernel_nonneg M x)]
    simp_rw [hnorm]
    exact TauCeti.integral_fejerKernel M hM
  rw [Lp.norm_def, eLpNorm_congr_ae hae,
    eLpNorm_one_eq_lintegral_eNorm hcont.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    hint_real, ENNReal.ofReal_one, ENNReal.toReal_one]

/-! ### Endpoint Sharpness of the Torus Riesz Projection at `p = 1` -/

private abbrev μT : Measure (AddCircle (1 : ℝ)) := haarAddCircle (T := 1)

private theorem norm_integral_mul_conjDirichletPoly_le (f : Lp ℂ 1 μT) (N : ℕ) :
    ‖∫ x : AddCircle (1 : ℝ),
      (f : AddCircle (1 : ℝ) → ℂ) x * conjDirichletPoly (T := (1 : ℝ)) N x ∂μT‖ ≤
      2 * (1 + 2 * π) * ‖f‖ := by
  have hf_int : Integrable (f : AddCircle (1 : ℝ) → ℂ) μT := (Lp.memLp f).integrable le_rfl
  have hprod_bound (x : AddCircle (1 : ℝ)) :
      ‖(f : AddCircle (1 : ℝ) → ℂ) x * conjDirichletPoly (T := (1 : ℝ)) N x‖ ≤
        (2 * (1 + 2 * π)) * ‖(f : AddCircle (1 : ℝ) → ℂ) x‖ := by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_conjDirichletPoly_le N x) (norm_nonneg _)
  have hprod_int : Integrable (fun x ↦
      (f : AddCircle (1 : ℝ) → ℂ) x * conjDirichletPoly (T := (1 : ℝ)) N x) μT :=
    (hf_int.norm.const_mul (2 * (1 + 2 * π))).mono
      ((Lp.aestronglyMeasurable f).mul
        (continuous_conjDirichletPoly N).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
        exact hprod_bound x)
  have hnorm_f : ∫ x : AddCircle (1 : ℝ), ‖(f : AddCircle (1 : ℝ) → ℂ) x‖ ∂μT = ‖f‖ := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
      ← ofReal_integral_norm_eq_lintegral_eNorm hf_int,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  calc ‖∫ x : AddCircle (1 : ℝ),
          (f : AddCircle (1 : ℝ) → ℂ) x * conjDirichletPoly (T := (1 : ℝ)) N x ∂μT‖
      ≤ ∫ x : AddCircle (1 : ℝ),
          ‖(f : AddCircle (1 : ℝ) → ℂ) x * conjDirichletPoly (T := (1 : ℝ)) N x‖ ∂μT :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : AddCircle (1 : ℝ),
          (2 * (1 + 2 * π)) * ‖(f : AddCircle (1 : ℝ) → ℂ) x‖ ∂μT :=
        integral_mono hprod_int.norm (hf_int.norm.const_mul _) hprod_bound
    _ = 2 * (1 + 2 * π) * ‖f‖ := by rw [integral_const_mul, hnorm_f]

private theorem rieszProj_fejerKernelLp_ae
    (P : Lp ℂ 1 μT →L[ℂ] Lp ℂ 1 μT)
    (hP : ∀ n : ℤ, P (fourierLp (T := 1) 1 n) = if 0 ≤ n then fourierLp (T := 1) 1 n else 0)
    (M : ℕ) :
    ((P ((M : ℂ)⁻¹ • ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
        fourierLp (T := 1) 1 ((j : ℤ) - l)) : Lp ℂ 1 μT) : AddCircle (1 : ℝ) → ℂ) =ᵐ[μT]
      fun x ↦ ((M : ℂ)⁻¹) * ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
        if l ≤ j then fourier (T := (1 : ℝ)) ((j : ℤ) - l) x else 0 := by
  have hPK_eq : P ((M : ℂ)⁻¹ • ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
        fourierLp (T := 1) 1 ((j : ℤ) - l)) =
      (M : ℂ)⁻¹ • ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
        if l ≤ j then fourierLp (T := 1) 1 ((j : ℤ) - l) else 0 := by
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hP ((j : ℤ) - l)]
    split_ifs <;> first | omega | rfl
  have hsum1 (j : ℕ) :
      ((∑ l ∈ Finset.range M,
          (if l ≤ j then fourierLp (T := 1) 1 ((j : ℤ) - l) else 0) : Lp ℂ 1 μT) :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[μT]
        fun x ↦ ∑ l ∈ Finset.range M,
          if l ≤ j then fourier (T := (1 : ℝ)) ((j : ℤ) - l) x else 0 := by
    have hs := Lp.coeFn_finsetSum (Finset.range M) fun l ↦
      if l ≤ j then fourierLp (T := 1) 1 ((j : ℤ) - l) else (0 : Lp ℂ 1 μT)
    have hterm : ∀ l ∈ Finset.range M, ∀ᵐ x ∂μT,
        ((if l ≤ j then fourierLp (T := 1) 1 ((j : ℤ) - l) else (0 : Lp ℂ 1 μT) :
            Lp ℂ 1 μT) : AddCircle (1 : ℝ) → ℂ) x =
          if l ≤ j then fourier (T := (1 : ℝ)) ((j : ℤ) - l) x else 0 := by
      intro l _
      split_ifs
      · exact coeFn_fourierLp (T := 1) 1 ((j : ℤ) - l)
      · exact Lp.coeFn_zero ℂ 1 μT
    filter_upwards [hs, (eventually_all_finset (Finset.range M)).mpr hterm] with x h1 h2
    rw [h1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l hl ↦ h2 l hl
  have hsum2 := Lp.coeFn_finsetSum (Finset.range M) fun j ↦
    ∑ l ∈ Finset.range M, if l ≤ j then fourierLp (T := 1) 1 ((j : ℤ) - l) else (0 : Lp ℂ 1 μT)
  rw [hPK_eq]
  filter_upwards [Lp.coeFn_smul ((M : ℂ)⁻¹)
    (∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
      if l ≤ j then fourierLp (T := 1) 1 ((j : ℤ) - l) else 0),
    hsum2, (eventually_all_finset (Finset.range M)).mpr fun j _ ↦ hsum1 j] with x h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, Finset.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ h3 j hj

private theorem integral_rieszProj_fejerKernel_mul_conjDirichletPoly
    {PK : Lp ℂ 1 μT} {M N : ℕ}
    (hPK_ae : (PK : AddCircle (1 : ℝ) → ℂ) =ᵐ[μT]
      fun x ↦ ((M : ℂ)⁻¹) * ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
        if l ≤ j then fourier (T := (1 : ℝ)) ((j : ℤ) - l) x else 0) :
    ∫ x : AddCircle (1 : ℝ),
      (PK : AddCircle (1 : ℝ) → ℂ) x * conjDirichletPoly (T := (1 : ℝ)) N x ∂μT =
      ((M : ℂ)⁻¹) * ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
        if 1 ≤ (j : ℤ) - l ∧ (j : ℤ) - l ≤ N then (((j : ℤ) - l : ℤ) : ℂ)⁻¹ else 0 := by
  have hint_ite (m : ℤ) (P : Prop) [Decidable P] :
      Integrable (fun x : AddCircle (1 : ℝ) ↦
        if P then fourier (T := (1 : ℝ)) m x * conjDirichletPoly (T := (1 : ℝ)) N x else 0)
        μT := by
    split_ifs
    · exact ((fourier _).continuous.mul
        (continuous_conjDirichletPoly N)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    · exact integrable_zero _ _ _
  have hcongr : ∫ x : AddCircle (1 : ℝ),
      (PK : AddCircle (1 : ℝ) → ℂ) x * conjDirichletPoly (T := (1 : ℝ)) N x ∂μT =
      ∫ x : AddCircle (1 : ℝ), ((M : ℂ)⁻¹) *
        (∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
          if l ≤ j then fourier (T := (1 : ℝ)) ((j : ℤ) - l) x *
            conjDirichletPoly (T := (1 : ℝ)) N x else 0) ∂μT := by
    refine integral_congr_ae ?_
    filter_upwards [hPK_ae] with x hx
    rw [hx, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> first | rfl | exact zero_mul _
  rw [hcongr, integral_const_mul,
    integral_finsetSum _ (fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hint_ite _ _)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ (fun _ _ ↦ hint_ite _ _)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hlj : l ≤ j
  · simp only [hlj, ↓reduceIte]
    have hcoeff : ∫ x : AddCircle (1 : ℝ),
        fourier (T := (1 : ℝ)) ((j : ℤ) - l) x *
          conjDirichletPoly (T := (1 : ℝ)) N x ∂μT =
        fourierCoeff (conjDirichletPoly (T := (1 : ℝ)) N) ((l : ℤ) - j) := by
      simp only [fourierCoeff, smul_eq_mul, neg_sub]
    rw [hcoeff, fourierCoeff_conjDirichletPoly]
    have hnot : ¬ (1 ≤ (l : ℤ) - j ∧ (l : ℤ) - j ≤ N) := by omega
    have hneg : -((l : ℤ) - j) = (j : ℤ) - l := by ring
    rw [hneg, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    have hcast : -(((l : ℤ) - j : ℤ) : ℂ) = (((j : ℤ) - l : ℤ) : ℂ) := by push_cast; ring
    rw [hcast]
  · simp_rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlj), integral_zero]
    exact (ite_eq_right_iff.mpr (fun h ↦ by omega)).symm

private theorem harmonic_half_le_double_sum {N : ℕ} (hN : 0 < N) :
    (1 / 2 : ℝ) * ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) ≤
      ((2 * N : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (2 * N), ∑ l ∈ Finset.range (2 * N),
        if 1 ≤ (j : ℤ) - l ∧ (j : ℤ) - l ≤ N then (((j : ℤ) - l : ℤ) : ℝ)⁻¹ else 0 := by
  let M : ℕ := 2 * N
  let f : ℕ → ℕ → ℝ := fun l j ↦
    if 1 ≤ (j : ℤ) - l ∧ (j : ℤ) - l ≤ N then (((j : ℤ) - l : ℤ) : ℝ)⁻¹ else 0
  have hf_nn (l j : ℕ) : 0 ≤ f l j := by
    dsimp [f]
    split_ifs with h
    · have hpos : (0 : ℝ) < ((j : ℤ) - l : ℤ) := by exact_mod_cast h.1
      positivity
    · exact le_rfl
  have hdouble : (N : ℝ) * ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ ≤
      ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M, f l j := by
    calc (N : ℝ) * ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹
        = ∑ _l ∈ Finset.range N, ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ l ∈ Finset.range N, ∑ k ∈ Finset.range N, f l (l + (k + 1)) := by
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          dsimp [f]
          split_ifs with h
          · congr 1; push_cast; ring
          · exfalso; omega
      _ ≤ ∑ l ∈ Finset.range N, ∑ j ∈ Finset.range M, f l j := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have himg : ∑ k ∈ Finset.range N, f l (l + (k + 1)) =
              ∑ j ∈ (Finset.range N).image (fun k ↦ l + (k + 1)), f l j :=
            (Finset.sum_image fun _ _ _ _ h ↦ by omega).symm
          rw [himg]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ hf_nn l j)
          intro j hj
          rw [Finset.mem_image] at hj
          obtain ⟨k, hk, rfl⟩ := hj
          rw [Finset.mem_range] at hl hk ⊢
          omega
      _ ≤ ∑ l ∈ Finset.range M, ∑ j ∈ Finset.range M, f l j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : N ≤ M))
            fun l _ _ ↦ Finset.sum_nonneg fun j _ ↦ hf_nn l j
      _ = ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M, f l j := Finset.sum_comm
  calc (1 / 2 : ℝ) * ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1))
      = ((2 * N : ℕ) : ℝ)⁻¹ * ((N : ℝ) * ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) := by
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        push_cast
        simp_rw [one_div]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hdouble (by positivity)

/-- There is no bounded complex-linear operator on `L¹(𝕋)` sending each Fourier mode
`fourierLp 1 n` to `fourierLp 1 n` for `n ≥ 0` and to `0` for `n < 0`. -/
theorem not_exists_bounded_rieszProjection_one :
    ¬ ∃ P : Lp ℂ 1 (haarAddCircle (T := 1)) →L[ℂ] Lp ℂ 1 (haarAddCircle (T := 1)),
      ∀ n : ℤ, P (fourierLp (T := 1) 1 n) = if 0 ≤ n then fourierLp (T := 1) 1 n else 0 := by
  rintro ⟨P, hP⟩
  -- Step 1: Choose `N' ≥ 1` with `∑_{k=1}^{N'} 1/k ≥ 4(1 + 2π)‖P‖ + 2`.
  obtain ⟨N, hN_ge⟩ :=
    (Filter.tendsto_atTop_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop)
      (4 * (1 + 2 * π) * ‖P‖ + 2)
  set N' : ℕ := max N 1
  have hN'_pos : 0 < N' := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  have hharm_ge : 4 * (1 + 2 * π) * ‖P‖ + 2 ≤
      ∑ k ∈ Finset.range N', (1 / ((k : ℝ) + 1)) := by
    refine (hN_ge N le_rfl).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
    · exact Finset.range_mono (le_max_left N 1)
    · intro _ _ _
      positivity
  -- Step 2: Form the `L¹`-normalized Fejér kernel `K` of order `M = 2 * N'`.
  let M : ℕ := 2 * N'
  have hM_pos : 0 < M := by omega
  let K : Lp ℂ 1 μT := (M : ℂ)⁻¹ • ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
    fourierLp (T := 1) 1 ((j : ℤ) - l)
  have hK_norm : ‖K‖ = 1 := norm_fejerKernel_fourierLp_eq_one hM_pos
  -- Step 3: Upper-bound `‖∫ (P K) * g_{N'}‖ ≤ 2(1 + 2π)‖P‖`.
  have hupper : ‖∫ x : AddCircle (1 : ℝ),
      (P K : AddCircle (1 : ℝ) → ℂ) x * conjDirichletPoly (T := (1 : ℝ)) N' x ∂μT‖ ≤
      2 * (1 + 2 * π) * ‖P‖ := by
    calc ‖∫ x : AddCircle (1 : ℝ),
            (P K : AddCircle (1 : ℝ) → ℂ) x * conjDirichletPoly (T := (1 : ℝ)) N' x ∂μT‖
        ≤ 2 * (1 + 2 * π) * ‖P K‖ := norm_integral_mul_conjDirichletPoly_le (P K) N'
      _ ≤ 2 * (1 + 2 * π) * (‖P‖ * ‖K‖) := by gcongr; exact P.le_opNorm K
      _ = 2 * (1 + 2 * π) * ‖P‖ := by rw [hK_norm, mul_one]
  -- Step 4: Lower-bound the pairing integral by `(1 / 2) ∑_{k=1}^{N'} 1/k`, contradicting Step 1.
  have hpair_eq := integral_rieszProj_fejerKernel_mul_conjDirichletPoly (N := N')
    (rieszProj_fejerKernelLp_ae P hP M)
  have hre : (∫ x : AddCircle (1 : ℝ),
      (P K : AddCircle (1 : ℝ) → ℂ) x * conjDirichletPoly (T := (1 : ℝ)) N' x ∂μT).re =
      ((M : ℝ)⁻¹) * ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
        if 1 ≤ (j : ℤ) - l ∧ (j : ℤ) - l ≤ N' then (((j : ℤ) - l : ℤ) : ℝ)⁻¹ else 0 := by
    rw [hpair_eq]
    have heq_cast : ((M : ℂ)⁻¹) * (∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
        if 1 ≤ (j : ℤ) - l ∧ (j : ℤ) - l ≤ N' then (((j : ℤ) - l : ℤ) : ℂ)⁻¹ else 0) =
        ((((M : ℝ)⁻¹) * ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
          if 1 ≤ (j : ℤ) - l ∧ (j : ℤ) - l ≤ N' then (((j : ℤ) - l : ℤ) : ℝ)⁻¹ else 0 :
          ℝ) : ℂ) := by
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs <;> simp
    rw [heq_cast, Complex.ofReal_re]
  have hlower : (1 / 2 : ℝ) * ∑ k ∈ Finset.range N', (1 / ((k : ℝ) + 1)) ≤
      ‖∫ x : AddCircle (1 : ℝ),
        (P K : AddCircle (1 : ℝ) → ℂ) x * conjDirichletPoly (T := (1 : ℝ)) N' x ∂μT‖ := by
    refine le_trans ?_ ((Complex.abs_re_le_norm _).trans_eq rfl)
    refine le_trans ?_ (le_abs_self _)
    rw [hre]
    exact harmonic_half_le_double_sum hN'_pos
  linarith

/-- There is no bounded complex-linear operator on `L¹(𝕋)` projecting Fourier coefficients onto
nonnegative frequencies. -/
theorem not_exists_bounded_rieszProjection_one_fourierCoeff :
    ¬ ∃ P : Lp ℂ 1 (haarAddCircle (T := 1)) →L[ℂ] Lp ℂ 1 (haarAddCircle (T := 1)),
      ∀ (f : Lp ℂ 1 (haarAddCircle (T := 1))) (n : ℤ),
        fourierCoeff (P f : AddCircle (1 : ℝ) → ℂ) n =
          if 0 ≤ n then fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) n else 0 := by
  rintro ⟨P, hP⟩
  refine not_exists_bounded_rieszProjection_one ⟨P, fun k ↦ ?_⟩
  apply Lp.ext
  refine ((Lp.memLp _).integrable le_rfl).ae_eq_of_forall_fourierCoeff_eq
    ((Lp.memLp _).integrable le_rfl) fun n ↦ ?_
  rw [hP (fourierLp (T := 1) 1 k) n]
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte, TauCeti.fourierCoeff_fourierLp]
    split_ifs <;> first | omega | rfl
  · simp only [hk, ↓reduceIte, TauCeti.fourierCoeff_fourierLp]
    rw [fourierCoeff_congr_ae (Lp.coeFn_zero ℂ 1 μT)]
    simp only [fourierCoeff, Pi.zero_apply, smul_zero, integral_zero]
    split_ifs with hn hnk
    · exact absurd (hnk ▸ hn) hk
    · rfl
    · rfl

end PaperLib.AddCircle
