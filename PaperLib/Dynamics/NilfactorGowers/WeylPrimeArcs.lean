module

public import PaperLib.Dynamics.NilfactorGowers.PolyMinorArcs
public import Mathlib.Algebra.Polynomial.Basic

import PaperLib.Dynamics.NilfactorGowers.PrimePolyMinor
import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.NumberTheory.Analytic.PrimeExpSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Weyl & Prime Minor-Arc and Major-Arc Estimates

This module completes the multi-coefficient polynomial circle-method package for both unweighted
Weyl sums (`polyExpSum`, re-exported from `PolyMinorArcs` and `CompleteGaussDecay`) and von
Mangoldt weighted polynomial exponential sums (`vonMangoldtPolyExpSum`), for every degree `d ≥ 1`.

## Main results

* `exists_vonMangoldtPolyExpSum_minorArc_bound`: zero-`N^ε`-loss multi-coefficient minor-arc bound
  on `vonMangoldtPolyExpSum d N ξ` for every `d ≥ 1` and every `B > 0`.
* `exists_vonMangoldt_poly_minorArc_bound`: polynomial `P : ℝ[X]` version of the zero-`N^ε`-loss
  prime minor-arc bound.
* `exists_vonMangoldtPolyExpSum_majorArc_bound`: Siegel–Walfisz major-arc asymptotic for
  `vonMangoldtPolyExpSum d N`.
-/

@[expose] public section

open Finset BigOperators
open scoped Polynomial

namespace MeasureTheory.WeylPrimeArcs

/-- For every `E > 0` and `η > 0`, `(1 + log N)^E ≤ N^η` for all sufficiently large `N`. -/
private lemma exists_nat_log_rpow_le {E η : ℝ} (hE : 0 < E) (hη : 0 < η) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → (1 + Real.log (N : ℝ)) ^ E ≤ (N : ℝ) ^ η := by
  have hev := (Asymptotics.isLittleO_iff.mp (isLittleO_log_rpow_rpow_atTop E hη))
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-E))
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max (Nat.ceil (max X₀ (Real.exp 1))) 2, le_max_right _ _, fun N hN ↦ ?_⟩
  have hN_geX : X₀ ≤ (N : ℝ) :=
    (le_max_left _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hN))
  have hN_geE : Real.exp 1 ≤ (N : ℝ) :=
    (le_max_right _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hN))
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) hN_geE
  have hbd := hX₀ (N : ℝ) hN_geX
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) E),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) η)] at hbd
  calc (1 + Real.log (N : ℝ)) ^ E
      ≤ (2 * Real.log (N : ℝ)) ^ E := Real.rpow_le_rpow (by linarith) (by linarith) hE.le
    _ = (2 : ℝ) ^ E * (Real.log (N : ℝ)) ^ E := Real.mul_rpow (by norm_num) (by linarith)
    _ ≤ (2 : ℝ) ^ E * ((2 : ℝ) ^ (-E) * (N : ℝ) ^ η) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = ((2 : ℝ) ^ E * (2 : ℝ) ^ (-E)) * (N : ℝ) ^ η := by ring
    _ = (N : ℝ) ^ η := by rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]

/-! ### 1. Zero-`N^ε`-Loss Prime Minor-Arc Bound (`vonMangoldtPolyExpSum`) -/

private lemma sum_Icc_vonMangoldt_le {Y N : ℕ} (hYN : Y ≤ N) :
    ∑ n ∈ Icc 1 Y, ArithmeticFunction.vonMangoldt n ≤ (Y : ℝ) * Real.log (N : ℝ) := by
  calc ∑ n ∈ Icc 1 Y, ArithmeticFunction.vonMangoldt n
      ≤ ∑ _n ∈ Icc 1 Y, Real.log (N : ℝ) := Finset.sum_le_sum fun n hn ↦ by
        rw [mem_Icc] at hn
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (Nat.cast_pos.mpr hn.1) (Nat.cast_le.mpr (hn.2.trans hYN)))
    _ = (Y : ℝ) * Real.log (N : ℝ) := by simp

private lemma norm_sum_vonMangoldt_stdExp_le {Y N : ℕ} (hYN : Y ≤ N) (φ : ℕ → ℝ) :
    ‖∑ n ∈ Icc 1 Y, (ArithmeticFunction.vonMangoldt n : ℂ) * CircleMethod.stdExp (φ n)‖ ≤
      (Y : ℝ) * Real.log (N : ℝ) := by
  calc _ ≤ ∑ n ∈ Icc 1 Y, ArithmeticFunction.vonMangoldt n :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
          rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg])
    _ ≤ (Y : ℝ) * Real.log (N : ℝ) := sum_Icc_vonMangoldt_le hYN

/-- Linear (`j₀ = 0`) inner partial-sum bound for `vonMangoldtPolyExpSum`, using Vinogradov's
linear prime exponential sum bound `CircleMethod.norm_primeExpSum_le_of_rat_approx`. -/
private lemma vonMangoldt_minor_inner_linear {d N Y q_hi h : ℕ} {ξ : Fin d → ℝ}
    {B₁ M_tot M₁ S_hi : ℝ}
    (hd : 1 ≤ d) (hN : 3 ≤ N) (hY : Y ∈ Icc 1 N) (hqhi : 1 ≤ q_hi)
    (hB₁ : 0 < B₁) (hShi_nn : 0 ≤ S_hi) (hM₁ : 2 * (B₁ + 6) + 2 ≤ M₁)
    (hM_tot : M₁ + S_hi + B₁ + 2 ≤ M_tot)
    (hN_big : (Real.log (N : ℝ)) ^ (M₁ + B₁ + 3) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
    (hlog_ge1 : 1 ≤ Real.log (N : ℝ))
    (hqhi_le : (q_hi : ℝ) ≤ (Real.log (N : ℝ)) ^ S_hi)
    (happrox_hi : ∀ j : Fin d, 0 < j.1 → ∃ a_j : ℤ,
      |ξ j - (a_j : ℝ) / (q_hi : ℝ)| ≤ (Real.log (N : ℝ)) ^ M_tot / (N : ℝ) ^ (j.1 + 1))
    (hminor : ∀ (q : ℕ) (a : Fin d → ℤ), 1 ≤ q → (q : ℝ) ≤ (Real.log (N : ℝ)) ^ M_tot →
      ∃ j : Fin d, (Real.log (N : ℝ)) ^ M_tot / (N : ℝ) ^ (j.1 + 1) <
        |ξ j - (a j : ℝ) / q|) :
    ‖∑ n ∈ Icc 1 Y, (ArithmeticFunction.vonMangoldt n : ℂ) *
      CircleMethod.stdExp ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) + (n : ℝ) * ξ ⟨0, hd⟩)‖ ≤
      3600 * (N : ℝ) * (Real.log (N : ℝ)) ^ (-B₁) := by
  set L : ℝ := Real.log (N : ℝ); have hLp : 0 < L := by linarith
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hY1 : 1 ≤ Y := (mem_Icc.mp hY).1; have hYN : Y ≤ N := (mem_Icc.mp hY).2
  set α : ℝ := (h : ℝ) / (q_hi : ℝ) + ξ ⟨0, hd⟩
  have hphase : ∀ n : ℕ, (h : ℝ) * (n : ℝ) / (q_hi : ℝ) + (n : ℝ) * ξ ⟨0, hd⟩ =
      (n : ℝ) * α := fun n ↦ by dsimp [α]; ring
  simp_rw [hphase]
  by_cases hY_small : (Y : ℝ) ≤ (N : ℝ) * L ^ (-(B₁ + 1))
  · calc _ ≤ (Y : ℝ) * L := norm_sum_vonMangoldt_stdExp_le hYN (fun n ↦ (n : ℝ) * α)
      _ ≤ ((N : ℝ) * L ^ (-(B₁ + 1))) * L := mul_le_mul_of_nonneg_right hY_small hLp.le
      _ = (N : ℝ) * (L ^ (-(B₁ + 1)) * L ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = (N : ℝ) * L ^ (-B₁) := by rw [← Real.rpow_add hLp]; congr 2; ring
      _ ≤ 3600 * (N : ℝ) * L ^ (-B₁) := by
          have hnn : 0 ≤ (N : ℝ) * L ^ (-B₁) := by positivity
          linarith
  push Not at hY_small
  have hYp : (0 : ℝ) < Y := Nat.cast_pos.mpr hY1
  have hM1_pos : 0 < M₁ := by linarith
  -- Lower bound Y ≥ N^(9/10) ≥ 2 and H' = Y / L^M₁ ≥ 1
  have hN_ge_L : L ^ (M₁ + B₁ + 3) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := hN_big
  have hN10_ge : (N : ℝ) ^ (1 / 10 : ℝ) ≥ L ^ (B₁ + 1) := by
    have h1 : B₁ + 1 ≤ M₁ + B₁ + 3 := by linarith
    exact (Real.rpow_le_rpow_of_exponent_le hlog_ge1 h1).trans hN_ge_L
  have hY_ge_N910 : (N : ℝ) ^ (9 / 10 : ℝ) ≤ (Y : ℝ) := by
    have h1 : (N : ℝ) ^ (9 / 10 : ℝ) ≤ (N : ℝ) * L ^ (-(B₁ + 1)) := by
      rw [Real.rpow_neg hLp.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc (N : ℝ) ^ (9 / 10 : ℝ) * L ^ (B₁ + 1)
          ≤ (N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_left hN10_ge (by positivity)
        _ = (N : ℝ) := by rw [← Real.rpow_add hNp]; norm_num
    exact h1.trans hY_small.le
  have hY_ge_LM : L ^ M₁ ≤ (Y : ℝ) := by
    have h1 : L ^ M₁ ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)).trans hN_ge_L
    have h2 : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    exact (h1.trans h2).trans hY_ge_N910
  have hY_ge2 : (2 : ℝ) ≤ (Y : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h2_le : (2 : ℝ) ≤ (3 : ℝ) ^ (9 / 10 : ℝ) := by
      have h10 : (2 : ℝ) ^ (10 : ℝ) ≤ ((3 : ℝ) ^ (9 / 10 : ℝ)) ^ (10 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]; norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : (10 : ℕ) ≠ 0) (by positivity)
        (by simpa [Real.rpow_natCast] using h10)
    exact (h2_le.trans (Real.rpow_le_rpow (by norm_num) h3 (by norm_num))).trans hY_ge_N910
  set H' : ℝ := (Y : ℝ) / L ^ M₁
  have hH'_ge1 : 1 ≤ H' := (one_le_div (by positivity)).mpr hY_ge_LM
  obtain ⟨a_h, q_h, hqh_pos, hqh_le, hcop, hα_ap⟩ := dirichlet_approx_coprime α hH'_ge1
  have hqh_big : L ^ M₁ < (q_h : ℝ) := by
    by_contra! hle
    set q_tot : ℕ := q_h * q_hi
    have hqtot_pos : 1 ≤ q_tot := Nat.mul_pos hqh_pos hqhi
    have hqtot_le : (q_tot : ℝ) ≤ L ^ M_tot := by
      calc (q_tot : ℝ) = (q_h : ℝ) * (q_hi : ℝ) := by dsimp [q_tot]; push_cast; rfl
        _ ≤ L ^ M₁ * L ^ S_hi := mul_le_mul hle hqhi_le (Nat.cast_nonneg _) (by positivity)
        _ = L ^ (M₁ + S_hi) := (Real.rpow_add hLp _ _).symm
        _ ≤ L ^ M_tot := Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)
    choose a_hi ha_hi using happrox_hi
    let a_vec : Fin d → ℤ := fun j ↦
      if hj : j.1 = 0 then a_h * (q_hi : ℤ) - (h : ℤ) * (q_h : ℤ)
      else (q_h : ℤ) * a_hi j (Nat.pos_of_ne_zero hj)
    obtain ⟨j, hj⟩ := hminor q_tot a_vec hqtot_pos hqtot_le
    by_cases hj0 : j.1 = 0
    · have hjeq : j = ⟨0, hd⟩ := Fin.ext hj0
      rw [hjeq] at hj
      have ha0 : (a_vec ⟨0, hd⟩ : ℝ) / (q_tot : ℝ) =
          (a_h : ℝ) / (q_h : ℝ) - (h : ℝ) / (q_hi : ℝ) := by
        have hqh0 : (q_h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hqhi0 : (q_hi : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp [a_vec, q_tot]; push_cast; field_simp [hqh0, hqhi0]
      rw [ha0] at hj
      have hdiff : ξ ⟨0, hd⟩ - ((a_h : ℝ) / (q_h : ℝ) - (h : ℝ) / (q_hi : ℝ)) =
          α - (a_h : ℝ) / (q_h : ℝ) := by dsimp [α]; ring
      rw [hdiff] at hj
      have herr_le : 1 / ((q_h : ℝ) * H') ≤ L ^ M_tot / (N : ℝ) := by
        have hq1 : (1 : ℝ) ≤ (q_h : ℝ) := by exact_mod_cast hqh_pos
        have hY_lo : (N : ℝ) / L ^ (B₁ + 1) ≤ (Y : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hLp.le]; exact hY_small.le
        calc 1 / ((q_h : ℝ) * H') ≤ 1 / (1 * H') := one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_right hq1 (by positivity))
          _ = L ^ M₁ / (Y : ℝ) := by dsimp [H']; field_simp [hYp.ne']
          _ ≤ L ^ M₁ / ((N : ℝ) / L ^ (B₁ + 1)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hY_lo
          _ = L ^ (M₁ + (B₁ + 1)) / (N : ℝ) := by
              rw [Real.rpow_add hLp M₁ (B₁ + 1)]; field_simp [hNp.ne']
          _ ≤ L ^ M_tot / (N : ℝ) :=
              div_le_div_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)) hNp.le
      have hj' : L ^ M_tot / (N : ℝ) < |α - (a_h : ℝ) / (q_h : ℝ)| := by
        simpa using hj
      linarith
    · have ha_j : (a_vec j : ℝ) / (q_tot : ℝ) =
          (a_hi j (Nat.pos_of_ne_zero hj0) : ℝ) / (q_hi : ℝ) := by
        have hqh0 : (q_h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hqhi0 : (q_hi : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp [a_vec, q_tot]; rw [dite_eq_right (fun h ↦ absurd h hj0)]
        push_cast; field_simp [hqh0, hqhi0]
      rw [ha_j] at hj
      linarith [ha_hi j (Nat.pos_of_ne_zero hj0)]
  -- Apply Vinogradov's linear prime exponential sum bound
  have hsum_eq : ∑ n ∈ Icc 1 Y, (ArithmeticFunction.vonMangoldt n : ℂ) *
      CircleMethod.stdExp ((n : ℝ) * α) = CircleMethod.primeExpSum (Y : ℝ) α := by
    rw [CircleMethod.primeExpSum_def, Nat.floor_natCast]
  rw [hsum_eq]
  have hcopZ : IsCoprime a_h (q_h : ℤ) := by
    have h1 : IsCoprime (a_h.natAbs : ℤ) (q_h : ℤ) :=
      (Nat.isCoprime_iff_coprime).mpr hcop
    rcases Int.natAbs_eq a_h with ha | ha
    · rwa [← ha] at h1
    · have h2 : a_h = -(a_h.natAbs : ℤ) := by omega
      rw [h2]; exact h1.neg_left
  have hα_sq : |α - (a_h : ℝ) / (q_h : ℝ)| ≤ 1 / (q_h : ℝ) ^ 2 := by
    refine hα_ap.trans ?_
    rw [sq]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hqh_le (Nat.cast_nonneg _))
  have hVin := CircleMethod.norm_primeExpSum_le_of_rat_approx hY_ge2 hqh_pos hcopZ hα_sq
  -- Bound each of the three bracket terms by N * L^(-M₁ / 2)
  have hterm1 : (Y : ℝ) * (q_h : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (N : ℝ) * L ^ (-(M₁ / 2)) := by
    have hq_inv : (q_h : ℝ) ^ (-(1 / 2 : ℝ)) ≤ L ^ (-(M₁ / 2)) := by
      calc (q_h : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (L ^ M₁) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hqh_big.le (by norm_num)
        _ = L ^ (-(M₁ / 2)) := by rw [← Real.rpow_mul hLp.le]; congr 1; ring
    exact mul_le_mul (Nat.cast_le.mpr hYN) hq_inv (by positivity) hNp.le
  have hterm2 : (Y : ℝ) ^ (4 / 5 : ℝ) ≤ (N : ℝ) * L ^ (-(M₁ / 2)) := by
    have hN15 : L ^ (M₁ / 2) ≤ (N : ℝ) ^ (1 / 5 : ℝ) := by
      have h1 : L ^ (M₁ / 2) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)).trans hN_ge_L
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num))
    calc (Y : ℝ) ^ (4 / 5 : ℝ) ≤ (N : ℝ) ^ (4 / 5 : ℝ) :=
          Real.rpow_le_rpow hYp.le (Nat.cast_le.mpr hYN) (by norm_num)
      _ = (N : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
          rw [← Real.rpow_one_add' hNp.le (by norm_num : (1 : ℝ) + -(1 / 5) ≠ 0)]; norm_num
      _ ≤ (N : ℝ) * L ^ (-(M₁ / 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hNp.le
          rw [Real.rpow_neg hNp.le, Real.rpow_neg hLp.le]
          exact inv_anti₀ (by positivity) hN15
  have hterm3 : (Y : ℝ) ^ (1 / 2 : ℝ) * (q_h : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) * L ^ (-(M₁ / 2)) := by
    have hq_hi' : (q_h : ℝ) ^ (1 / 2 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) * L ^ (-(M₁ / 2)) := by
      calc (q_h : ℝ) ^ (1 / 2 : ℝ) ≤ ((Y : ℝ) * L ^ (-M₁)) ^ (1 / 2 : ℝ) := by
            refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by norm_num)
            simpa [H', div_eq_mul_inv, Real.rpow_neg hLp.le] using hqh_le
        _ = (Y : ℝ) ^ (1 / 2 : ℝ) * (L ^ (-M₁)) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow hYp.le (by positivity)
        _ = (Y : ℝ) ^ (1 / 2 : ℝ) * L ^ (-(M₁ / 2)) := by
            rw [← Real.rpow_mul hLp.le]; congr 2; ring
    calc (Y : ℝ) ^ (1 / 2 : ℝ) * (q_h : ℝ) ^ (1 / 2 : ℝ)
        ≤ (Y : ℝ) ^ (1 / 2 : ℝ) * ((Y : ℝ) ^ (1 / 2 : ℝ) * L ^ (-(M₁ / 2))) :=
          mul_le_mul_of_nonneg_left hq_hi' (by positivity)
      _ = (Y : ℝ) * L ^ (-(M₁ / 2)) := by
          rw [← mul_assoc, ← Real.rpow_add hYp]; norm_num
      _ ≤ (N : ℝ) * L ^ (-(M₁ / 2)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hYN) (by positivity)
  have h1logY : 1 + Real.log (Y : ℝ) ≤ 2 * L := by
    have h1 : Real.log (Y : ℝ) ≤ L := Real.log_le_log hYp (Nat.cast_le.mpr hYN)
    linarith
  have hlog4 : (1 + Real.log (Y : ℝ)) ^ 4 ≤ 16 * L ^ (4 : ℝ) := by
    calc (1 + Real.log (Y : ℝ)) ^ 4 ≤ (2 * L) ^ 4 :=
          pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg Y]) h1logY 4
      _ = 16 * L ^ (4 : ℝ) := by rw [mul_pow, ← Real.rpow_natCast]; norm_num
  calc ‖CircleMethod.primeExpSum (Y : ℝ) α‖
      ≤ 75 * (1 + Real.log (Y : ℝ)) ^ 4 *
          ((Y : ℝ) * (q_h : ℝ) ^ (-(1 / 2 : ℝ)) + (Y : ℝ) ^ (4 / 5 : ℝ) +
            (Y : ℝ) ^ (1 / 2 : ℝ) * (q_h : ℝ) ^ (1 / 2 : ℝ)) := hVin
    _ ≤ 75 * (16 * L ^ (4 : ℝ)) * (3 * ((N : ℝ) * L ^ (-(M₁ / 2)))) := by
        have hbr : (Y : ℝ) * (q_h : ℝ) ^ (-(1 / 2 : ℝ)) + (Y : ℝ) ^ (4 / 5 : ℝ) +
            (Y : ℝ) ^ (1 / 2 : ℝ) * (q_h : ℝ) ^ (1 / 2 : ℝ) ≤
            3 * ((N : ℝ) * L ^ (-(M₁ / 2))) := by linarith
        refine mul_le_mul (mul_le_mul_of_nonneg_left hlog4 (by norm_num)) hbr
          (by positivity) (by positivity)
    _ = 3600 * (N : ℝ) * (L ^ (4 : ℝ) * L ^ (-(M₁ / 2))) := by ring
    _ = 3600 * (N : ℝ) * L ^ (4 + -(M₁ / 2)) := by rw [← Real.rpow_add hLp]
    _ ≤ 3600 * (N : ℝ) * L ^ (-B₁) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)) (by positivity)

/-- Higher-degree (`d₀ = j₀.1 + 1 ≥ 2`) inner partial-sum bound for
`vonMangoldtPolyExpSum`, applying `exists_vonMangoldt_poly_rat_bound` with a fresh `Y`-scale
Dirichlet approximation whose denominator is bounded below by Farey repulsion. -/
private lemma vonMangoldt_minor_inner_deg {d N Y q_hi h q_j₀ : ℕ} {a_j₀ : ℤ} {ξ : Fin d → ℝ}
    {j₀ : Fin d} {B_j M_j M'_j C_j : ℝ}
    (hN : 8 ≤ N) (hY : Y ∈ Icc 1 N) (hqj₀ : 1 ≤ q_j₀) (hj₀_pos : 1 ≤ j₀.1)
    (hBj_pos : 0 < B_j) (hM'j_pos : 0 < M'_j) (hCj_pos : 0 < C_j)
    (hMj_ge : M'_j + ((j₀.1 + 1 : ℕ) : ℝ) * (B_j + 1) + 2 ≤ M_j)
    (hlog_ge2 : 2 ≤ Real.log (N : ℝ))
    (hN_big : (Real.log (N : ℝ)) ^ (2 * M_j + B_j + 3) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
    (hqj₀_lo : (Real.log (N : ℝ)) ^ M_j < (q_j₀ : ℝ))
    (hqj₀_hi : (q_j₀ : ℝ) ≤ (N : ℝ) ^ (j₀.1 + 1) / (Real.log (N : ℝ)) ^ M_j)
    (hcop : Nat.Coprime a_j₀.natAbs q_j₀)
    (hap_j₀ : |ξ j₀ - (a_j₀ : ℝ) / (q_j₀ : ℝ)| ≤
      (Real.log (N : ℝ)) ^ M_j / ((q_j₀ : ℝ) * (N : ℝ) ^ (j₀.1 + 1)))
    (hRat : ∀ (M : ℕ), 2 ≤ M → ∀ (P : ℝ[X]), P.natDegree ≤ j₀.1 + 1 →
      ∀ (a : ℤ) (q : ℕ), 1 ≤ q → Nat.Coprime a.natAbs q →
        (Real.log (M : ℝ)) ^ M'_j < (q : ℝ) →
        (q : ℝ) ≤ (M : ℝ) ^ (j₀.1 + 1) / (Real.log (M : ℝ)) ^ M'_j →
        |P.coeff (j₀.1 + 1) - (a : ℝ) / (q : ℝ)| ≤
          1 / ((q : ℝ) * ((M : ℝ) ^ (j₀.1 + 1) / (Real.log (M : ℝ)) ^ M'_j)) →
        ‖∑ n ∈ Icc 1 M, (ArithmeticFunction.vonMangoldt n : ℂ) *
          CircleMethod.stdExp (P.eval (n : ℝ))‖ ≤
          C_j * (M : ℝ) * (Real.log (M : ℝ)) ^ (-B_j)) :
    let S_lo : Finset (Fin d) := univ.filter (fun j : Fin d ↦ j ≤ j₀)
    ‖∑ n ∈ Icc 1 Y, (ArithmeticFunction.vonMangoldt n : ℂ) *
      CircleMethod.stdExp ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) +
        ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ξ j)‖ ≤
      max (C_j * (2 : ℝ) ^ B_j) 1 * (N : ℝ) * (Real.log (N : ℝ)) ^ (-B_j) := by
  intro S_lo; set d₀ : ℕ := j₀.1 + 1; set L : ℝ := Real.log (N : ℝ)
  have hlog_ge1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hY1 : 1 ≤ Y := (mem_Icc.mp hY).1; have hYN : Y ≤ N := (mem_Icc.mp hY).2
  have hMj_pos : 0 < M_j := by
    have hdB : (0 : ℝ) ≤ (d₀ : ℝ) * (B_j + 1) := by positivity
    linarith
  by_cases hY_small : (Y : ℝ) ≤ (N : ℝ) * L ^ (-(B_j + 1))
  · calc _ ≤ (Y : ℝ) * L := norm_sum_vonMangoldt_stdExp_le hYN _
      _ ≤ ((N : ℝ) * L ^ (-(B_j + 1))) * L := mul_le_mul_of_nonneg_right hY_small hLp.le
      _ = (N : ℝ) * (L ^ (-(B_j + 1)) * L ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = 1 * (N : ℝ) * L ^ (-B_j) := by rw [← Real.rpow_add hLp]; ring_nf
      _ ≤ max (C_j * (2 : ℝ) ^ B_j) 1 * (N : ℝ) * L ^ (-B_j) := by gcongr; exact le_max_right _ _
  push Not at hY_small; have hYp : (0 : ℝ) < Y := Nat.cast_pos.mpr hY1
  have hN_big_half : L ^ (B_j + 1) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
    ((Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)).trans hN_big).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num))
  have hY_ge_sqrt : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (Y : ℝ) := by
    have h1 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) * L ^ (-(B_j + 1)) := by
      rw [Real.rpow_neg hLp.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc (N : ℝ) ^ (1 / 2 : ℝ) * L ^ (B_j + 1)
          ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hN_big_half (by positivity)
        _ = (N : ℝ) := by rw [← Real.rpow_add hNp]; norm_num
    exact h1.trans hY_small.le
  have hY_ge2 : 2 ≤ Y := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h8 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hsq : (2 : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNp.le]; norm_num; linarith
      exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) hsq
    exact_mod_cast (show (2 : ℝ) ≤ (Y : ℝ) from h2.trans hY_ge_sqrt)
  have hlogY_ge : L / 2 ≤ Real.log (Y : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hY_ge_sqrt; rw [Real.log_rpow hNp] at h1; linarith
  have hlogY_le : Real.log (Y : ℝ) ≤ L := Real.log_le_log hYp (Nat.cast_le.mpr hYN)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  let P_h : ℝ[X] := Polynomial.C ((h : ℝ) / (q_hi : ℝ)) * Polynomial.X +
    ∑ j ∈ S_lo, Polynomial.C (ξ j) * Polynomial.X ^ (j.1 + 1)
  have hPh_eval : ∀ n : ℕ, P_h.eval (n : ℝ) =
      (h : ℝ) * (n : ℝ) / (q_hi : ℝ) + ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ξ j := fun n ↦ by
    dsimp [P_h]; rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hsum_ev : Polynomial.eval (n : ℝ)
          (∑ j ∈ S_lo, Polynomial.C (ξ j) * Polynomial.X ^ (j.1 + 1)) =
        ∑ j ∈ S_lo, Polynomial.eval (n : ℝ) (Polynomial.C (ξ j) * Polynomial.X ^ (j.1 + 1)) :=
      map_sum (Polynomial.evalRingHom (n : ℝ)) _ S_lo
    rw [hsum_ev]; congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ by
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
  have hPh_deg : P_h.natDegree ≤ d₀ := by
    dsimp [P_h]; refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans (by omega)
    · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
      rw [mem_filter] at hj; have hle : j.1 ≤ j₀.1 := hj.2
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hPh_coeff : P_h.coeff d₀ = ξ j₀ := by
    dsimp [P_h]
    have hsum_c : (∑ j ∈ S_lo, Polynomial.C (ξ j) * Polynomial.X ^ (j.1 + 1)).coeff d₀ =
        ∑ j ∈ S_lo, (Polynomial.C (ξ j) * Polynomial.X ^ (j.1 + 1)).coeff d₀ :=
      map_sum (Polynomial.lcoeff ℝ d₀) _ S_lo
    rw [Polynomial.coeff_C_mul_X, ite_eq_right (by omega : d₀ ≠ 1),
      zero_add, hsum_c, Finset.sum_eq_single j₀]
    · rw [Polynomial.coeff_C_mul_X_pow]; simp [d₀]
    · intro j _ hne; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
      intro heq; apply hne; exact Fin.ext (by omega)
    · intro hnot; simp [S_lo] at hnot
  set H_Y : ℝ := (Y : ℝ) ^ d₀ / (Real.log (Y : ℝ)) ^ M'_j
  have hYd0_ge : (N : ℝ) ^ d₀ / L ^ ((d₀ : ℝ) * (B_j + 1)) ≤ (Y : ℝ) ^ d₀ := by
    calc (N : ℝ) ^ d₀ / L ^ ((d₀ : ℝ) * (B_j + 1))
        = ((N : ℝ) * L ^ (-(B_j + 1))) ^ d₀ := by
          rw [mul_pow, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hLp.le,
            show -(B_j + 1) * (d₀ : ℝ) = -((d₀ : ℝ) * (B_j + 1)) by ring,
            Real.rpow_neg hLp.le, div_eq_mul_inv]
      _ ≤ (Y : ℝ) ^ d₀ := pow_le_pow_left₀ (by positivity) hY_small.le d₀
  have hq0_le_HY : (q_j₀ : ℝ) * L ^ (2 : ℝ) ≤ H_Y := by
    have hL_split : L ^ M'_j * L ^ ((d₀ : ℝ) * (B_j + 1)) * L ^ (2 : ℝ) ≤ L ^ M_j := by
      rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
      exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 hMj_ge
    have hHY_ge : (N : ℝ) ^ d₀ / (L ^ M'_j * L ^ ((d₀ : ℝ) * (B_j + 1))) ≤ H_Y := by
      calc (N : ℝ) ^ d₀ / (L ^ M'_j * L ^ ((d₀ : ℝ) * (B_j + 1)))
          = ((N : ℝ) ^ d₀ / L ^ ((d₀ : ℝ) * (B_j + 1))) / L ^ M'_j := by ring
        _ ≤ (Y : ℝ) ^ d₀ / L ^ M'_j := div_le_div_of_nonneg_right hYd0_ge (by positivity)
        _ ≤ H_Y := div_le_div_of_nonneg_left (by positivity) (by positivity)
            (Real.rpow_le_rpow hlogY_pos.le hlogY_le hM'j_pos.le)
    calc (q_j₀ : ℝ) * L ^ (2 : ℝ)
        ≤ ((N : ℝ) ^ d₀ / L ^ M_j) * L ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_right hqj₀_hi (by positivity)
      _ ≤ ((N : ℝ) ^ d₀ / (L ^ M'_j * L ^ ((d₀ : ℝ) * (B_j + 1)) * L ^ (2 : ℝ))) * L ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hL_split) (by positivity)
      _ = (N : ℝ) ^ d₀ / (L ^ M'_j * L ^ ((d₀ : ℝ) * (B_j + 1))) := by
          have hL2 : L ^ (2 : ℝ) ≠ 0 := by positivity
          field_simp [hL2]
      _ ≤ H_Y := hHY_ge
  have hHY_ge1 : 1 ≤ H_Y := by
    have hq1 : (1 : ℝ) ≤ (q_j₀ : ℝ) := by exact_mod_cast hqj₀
    have hL2 : (1 : ℝ) ≤ L ^ (2 : ℝ) := Real.one_le_rpow hlog_ge1 (by norm_num)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (q_j₀ : ℝ) * L ^ (2 : ℝ) := mul_le_mul hq1 hL2 zero_le_one (by linarith)
      _ ≤ H_Y := hq0_le_HY
  obtain ⟨a', q', hq'_pos, hq'_le, hcop', hap'⟩ :=
    dirichlet_approx_coprime (ξ j₀) (H := H_Y) hHY_ge1
  have hq'_lo : (Real.log (Y : ℝ)) ^ M'_j < (q' : ℝ) := by
    by_contra! hq'_small
    have hq'_le_LM' : (q' : ℝ) ≤ L ^ M'_j :=
      hq'_small.trans (Real.rpow_le_rpow hlogY_pos.le hlogY_le hM'j_pos.le)
    have hM'leM : M'_j ≤ M_j := by
      have hdB : (0 : ℝ) ≤ (d₀ : ℝ) * (B_j + 1) := by positivity
      linarith
    have hq'_lt_q0 : q' < q_j₀ := by
      have : (q' : ℝ) < (q_j₀ : ℝ) := hq'_le_LM'.trans_lt
        ((Real.rpow_le_rpow_of_exponent_le hlog_ge1 hM'leM).trans_lt hqj₀_lo)
      exact_mod_cast this
    have hne_num : a' * (q_j₀ : ℤ) - a_j₀ * (q' : ℤ) ≠ 0 := by
      intro hzero
      have hq'_dvd : q' ∣ q_j₀ := hcop'.symm.dvd_of_dvd_mul_left (by
        have h1 : (q' : ℤ) ∣ a' * (q_j₀ : ℤ) := ⟨a_j₀, by linarith⟩
        simpa [Int.natAbs_mul] using Int.natCast_dvd.mp h1)
      have hq0_dvd : q_j₀ ∣ q' := hcop.symm.dvd_of_dvd_mul_left (by
        have h1 : (q_j₀ : ℤ) ∣ a_j₀ * (q' : ℤ) := ⟨a', by linarith⟩
        simpa [Int.natAbs_mul] using Int.natCast_dvd.mp h1)
      exact absurd (Nat.dvd_antisymm hq'_dvd hq0_dvd) (Nat.ne_of_lt hq'_lt_q0)
    have hq'p : (0 : ℝ) < q' := Nat.cast_pos.mpr hq'_pos
    have hq0p : (0 : ℝ) < q_j₀ := Nat.cast_pos.mpr hqj₀
    have hsep : 1 / ((q' : ℝ) * (q_j₀ : ℝ)) ≤
        |(a' : ℝ) / (q' : ℝ) - (a_j₀ : ℝ) / (q_j₀ : ℝ)| := by
      have h1 : (1 : ℝ) ≤ |((a' * (q_j₀ : ℤ) - a_j₀ * (q' : ℤ) : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hne_num
      have hdiff : |(a' : ℝ) / (q' : ℝ) - (a_j₀ : ℝ) / (q_j₀ : ℝ)| =
          |((a' * (q_j₀ : ℤ) - a_j₀ * (q' : ℤ) : ℤ) : ℝ)| / ((q' : ℝ) * (q_j₀ : ℝ)) := by
        rw [div_sub_div _ _ hq'p.ne' hq0p.ne', abs_div, abs_of_pos (mul_pos hq'p hq0p)]
        push_cast; ring_nf
      rw [hdiff]; exact div_le_div_of_nonneg_right h1 (by positivity)
    have htri : 1 / ((q' : ℝ) * (q_j₀ : ℝ)) ≤
        1 / ((q' : ℝ) * H_Y) + L ^ M_j / ((q_j₀ : ℝ) * (N : ℝ) ^ d₀) := by
      have h1 : |(a' : ℝ) / (q' : ℝ) - (a_j₀ : ℝ) / (q_j₀ : ℝ)| ≤
          |ξ j₀ - (a' : ℝ) / (q' : ℝ)| + |ξ j₀ - (a_j₀ : ℝ) / (q_j₀ : ℝ)| := by
        have hsub : (a' : ℝ) / (q' : ℝ) - (a_j₀ : ℝ) / (q_j₀ : ℝ) =
            -(ξ j₀ - (a' : ℝ) / (q' : ℝ)) + (ξ j₀ - (a_j₀ : ℝ) / (q_j₀ : ℝ)) := by ring
        rw [hsub]; exact (abs_add_le _ _).trans (by rw [abs_neg])
      exact hsep.trans (h1.trans (add_le_add hap' hap_j₀))
    have h1_le : (1 : ℝ) ≤ (q_j₀ : ℝ) / H_Y + (q' : ℝ) * L ^ M_j / (N : ℝ) ^ d₀ := by
      have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ (q' : ℝ) * (q_j₀ : ℝ))
      have hHYp : H_Y ≠ 0 := by positivity
      have hNd0p : (N : ℝ) ^ d₀ ≠ 0 := by positivity
      have hlhs : (q' : ℝ) * (q_j₀ : ℝ) * (1 / ((q' : ℝ) * (q_j₀ : ℝ))) = 1 := by
        field_simp [hq'p.ne', hq0p.ne']
      have hrhs : (q' : ℝ) * (q_j₀ : ℝ) *
          (1 / ((q' : ℝ) * H_Y) + L ^ M_j / ((q_j₀ : ℝ) * (N : ℝ) ^ d₀)) =
          (q_j₀ : ℝ) / H_Y + (q' : ℝ) * L ^ M_j / (N : ℝ) ^ d₀ := by
        field_simp [hq'p.ne', hq0p.ne', hHYp, hNd0p]
      linarith
    have ht1 : (q_j₀ : ℝ) / H_Y ≤ 1 / 4 := by
      have hL2 : (4 : ℝ) ≤ L ^ (2 : ℝ) := by
        have h1 : (2 : ℝ) ^ (2 : ℕ) ≤ L ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) hlog_ge2 2
        rw [← Real.rpow_natCast] at h1; norm_num at h1 ⊢; exact h1
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have ht2 : (q' : ℝ) * L ^ M_j / (N : ℝ) ^ d₀ ≤ 1 / 2 := by
      have hnum : (q' : ℝ) * L ^ M_j ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
        calc (q' : ℝ) * L ^ M_j ≤ L ^ M'_j * L ^ M_j :=
              mul_le_mul_of_nonneg_right hq'_le_LM' (by positivity)
          _ = L ^ (M'_j + M_j) := (Real.rpow_add hLp _ _).symm
          _ ≤ L ^ (2 * M_j + B_j + 3) :=
              Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)
          _ ≤ (N : ℝ) ^ (1 / 10 : ℝ) := hN_big
      have hden : (N : ℝ) ≤ (N : ℝ) ^ d₀ := by
        simpa using pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ N)
          (by omega : 1 ≤ d₀)
      have hN910 : (2 : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by
        have h8 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hpow : (2 : ℝ) ^ (10 : ℕ) ≤ ((8 : ℝ) ^ (9 / 10 : ℝ)) ^ (10 : ℕ) := by
          rw [← Real.rpow_natCast ((8 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
        exact (le_of_pow_le_pow_left₀ (by norm_num : (10 : ℕ) ≠ 0) (by positivity) hpow).trans
          (Real.rpow_le_rpow (by norm_num) h8 (by norm_num))
      rw [div_le_iff₀ (by positivity)]
      calc (q' : ℝ) * L ^ M_j ≤ (N : ℝ) ^ (1 / 10 : ℝ) := hnum
        _ = (1 / 2 : ℝ) * (2 * (N : ℝ) ^ (1 / 10 : ℝ)) := by ring
        _ ≤ (1 / 2 : ℝ) * ((N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ)) := by gcongr
        _ = (1 / 2 : ℝ) * (N : ℝ) := by rw [← Real.rpow_add hNp]; norm_num
        _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ d₀ := by gcongr
    linarith
  simp_rw [← hPh_eval]
  have hbd := hRat Y hY_ge2 P_h hPh_deg a' q' hq'_pos hcop' hq'_lo hq'_le (by rwa [hPh_coeff])
  have hlogY_inv : (Real.log (Y : ℝ)) ^ (-B_j) ≤ (2 : ℝ) ^ B_j * L ^ (-B_j) := by
    calc (Real.log (Y : ℝ)) ^ (-B_j) ≤ (L / 2) ^ (-B_j) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlogY_ge (by linarith)
      _ = (2 : ℝ) ^ B_j * L ^ (-B_j) := by
          rw [div_eq_mul_inv, Real.mul_rpow hLp.le (by norm_num),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]; ring
  calc ‖∑ n ∈ Icc 1 Y, (ArithmeticFunction.vonMangoldt n : ℂ) *
          CircleMethod.stdExp (P_h.eval (n : ℝ))‖
      ≤ C_j * (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-B_j) := hbd
    _ ≤ C_j * (N : ℝ) * ((2 : ℝ) ^ B_j * L ^ (-B_j)) := by
        have hYN_R : (Y : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hYN; gcongr
    _ = (C_j * (2 : ℝ) ^ B_j) * (N : ℝ) * L ^ (-B_j) := by ring
    _ ≤ max (C_j * (2 : ℝ) ^ B_j) 1 * (N : ℝ) * L ^ (-B_j) := by gcongr; exact le_max_left _ _

/-- Downward recursive construction of the logarithmic thresholds `M_fn : Fin d → ℝ` and
corresponding prime minor-arc bounds for `exists_vonMangoldtPolyExpSum_minorArc_bound`. -/
private lemma build_prime_minor_thresholds (d : ℕ) (B : ℝ) (hB : 0 < B) :
    ∀ r : ℕ, r ≤ d →
      ∃ (M_fn C_fn M'_fn : Fin d → ℝ),
        (∀ j : Fin d, 1 ≤ M_fn j ∧ 0 < C_fn j ∧ 0 < M'_fn j) ∧
        (∀ j : Fin d, d - r ≤ j.1 →
          let S_hi : ℝ := ∑ i ∈ univ.filter (fun i : Fin d ↦ j < i), M_fn i
          let B_j : ℝ := B + 3 * S_hi + 2
          (j.1 = 0 → 2 * (B_j + 6) + 2 ≤ M_fn j) ∧
          (1 ≤ j.1 →
            M'_fn j + ((j.1 + 1 : ℕ) : ℝ) * (B_j + 1) + 2 ≤ M_fn j ∧
            ∀ (M : ℕ), 2 ≤ M → ∀ (P : ℝ[X]), P.natDegree ≤ j.1 + 1 →
              ∀ (a : ℤ) (q : ℕ), 1 ≤ q → Nat.Coprime a.natAbs q →
                (Real.log (M : ℝ)) ^ M'_fn j < (q : ℝ) →
                (q : ℝ) ≤ (M : ℝ) ^ (j.1 + 1) / (Real.log (M : ℝ)) ^ M'_fn j →
                |P.coeff (j.1 + 1) - (a : ℝ) / (q : ℝ)| ≤
                  1 / ((q : ℝ) * ((M : ℝ) ^ (j.1 + 1) / (Real.log (M : ℝ)) ^ M'_fn j)) →
                ‖∑ n ∈ Icc 1 M, (ArithmeticFunction.vonMangoldt n : ℂ) *
                  CircleMethod.stdExp (P.eval (n : ℝ))‖ ≤
                  C_fn j * (M : ℝ) * (Real.log (M : ℝ)) ^ (-B_j)))
  | 0, _ =>
      ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ ⟨le_rfl, zero_lt_one, zero_lt_one⟩,
        fun j hj ↦ by omega⟩
  | r + 1, hr => by
      classical
      obtain ⟨M₀, C₀, M'₀, hpos₀, hih⟩ := build_prime_minor_thresholds d B hB r (by omega)
      set j_new : Fin d := ⟨d - (r + 1), by omega⟩
      set S_new : ℝ := ∑ i ∈ univ.filter (fun i : Fin d ↦ j_new < i), M₀ i
      have hS_nn : 0 ≤ S_new := Finset.sum_nonneg fun i _ ↦ by linarith [(hpos₀ i).1]
      set B_new : ℝ := B + 3 * S_new + 2
      have hB_new : 0 < B_new := by dsimp [B_new]; linarith
      by_cases hj0 : j_new.1 = 0
      · set M_val : ℝ := max 1 (2 * (B_new + 6) + 2)
        refine ⟨Function.update M₀ j_new M_val, C₀, M'₀, fun j ↦ ?_, fun j hj ↦ ?_⟩
        · by_cases heq : j = j_new
          · subst heq; simp only [Function.update_self]
            exact ⟨le_max_left _ _, (hpos₀ j_new).2.1, (hpos₀ j_new).2.2⟩
          · rw [Function.update_of_ne heq]; exact hpos₀ j
        · have hS_eq : ∑ i ∈ univ.filter (fun i : Fin d ↦ j < i),
              Function.update M₀ j_new M_val i =
              ∑ i ∈ univ.filter (fun i : Fin d ↦ j < i), M₀ i :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [mem_filter] at hi
              have hne : i ≠ j_new := fun h ↦ by have hlt : j.1 < i.1 := hi.2; subst h; omega
              rw [Function.update_of_ne hne]
          by_cases heq : j = j_new
          · subst heq; dsimp only; rw [hS_eq, Function.update_self]
            exact ⟨fun _ ↦ le_max_right _ _, fun h1 ↦ by omega⟩
          · have hgt : d - r ≤ j.1 := by
              have hne : j.1 ≠ d - (r + 1) := fun h ↦ heq (Fin.ext h); omega
            dsimp only; rw [hS_eq, Function.update_of_ne heq]; exact hih j hgt
      · obtain ⟨C_val, M'_val, hC_val, hM'_val, hRat_val⟩ :=
          PaperLib.Dynamics.NilfactorGowers.exists_vonMangoldt_poly_rat_bound
            (j_new.1 + 1) (by omega) B_new hB_new
        set M_val : ℝ := max 1 (M'_val + ((j_new.1 + 1 : ℕ) : ℝ) * (B_new + 1) + 2)
        refine ⟨Function.update M₀ j_new M_val, Function.update C₀ j_new C_val,
          Function.update M'₀ j_new M'_val, fun j ↦ ?_, fun j hj ↦ ?_⟩
        · by_cases heq : j = j_new
          · subst heq; simp only [Function.update_self]
            exact ⟨le_max_left _ _, hC_val, hM'_val⟩
          · simp only [Function.update_of_ne heq]; exact hpos₀ j
        · have hS_eq : ∑ i ∈ univ.filter (fun i : Fin d ↦ j < i),
              Function.update M₀ j_new M_val i =
              ∑ i ∈ univ.filter (fun i : Fin d ↦ j < i), M₀ i :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [mem_filter] at hi
              have hne : i ≠ j_new := fun h ↦ by
                have hlt : j.1 < i.1 := hi.2; subst h; dsimp only [j_new] at hlt; omega
              rw [Function.update_of_ne hne]
          by_cases heq : j = j_new
          · subst heq; dsimp only
            rw [hS_eq, Function.update_self, Function.update_self, Function.update_self]
            exact ⟨fun h0 ↦ absurd h0 hj0, fun _ ↦ ⟨le_max_right _ _, hRat_val⟩⟩
          · have hgt : d - r ≤ j.1 := by
              have hne : j.1 ≠ d - (r + 1) := fun h ↦ heq (Fin.ext h); omega
            dsimp only
            rw [hS_eq, Function.update_of_ne heq, Function.update_of_ne heq,
              Function.update_of_ne heq]
            exact hih j hgt

/-- **Zero-`N^ε`-loss multi-coefficient prime minor-arc bound**: for every degree `d ≥ 1` and
every `B > 0`, there exist `C, M > 0` such that for all `N ≥ 2` and `ξ : Fin d → ℝ` with no
simultaneous rational approximation `1 ≤ q ≤ (log N)^M` satisfying
`|ξ j - a_j / q| ≤ (log N)^M / N^(j+1)` for every `j : Fin d`, we have
`‖vonMangoldtPolyExpSum d N ξ‖ ≤ C * N * (log N)^(-B)`. -/
theorem exists_vonMangoldtPolyExpSum_minorArc_bound (d : ℕ) (hd : 1 ≤ d)
    (B : ℝ) (hB : 0 < B) :
    ∃ (C M : ℝ), 0 < C ∧ 0 < M ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (ξ : Fin d → ℝ),
        (∀ (q : ℕ) (a : Fin d → ℤ), 1 ≤ q → (q : ℝ) ≤ (Real.log (N : ℝ)) ^ M →
          ∃ j : Fin d, (Real.log (N : ℝ)) ^ M / (N : ℝ) ^ (j.1 + 1) <
            |ξ j - (a j : ℝ) / q|) →
        ‖vonMangoldtPolyExpSum d N ξ‖ ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-B) := by
  classical
  obtain ⟨M_fn, C_fn, M'_fn, hpos, hspec⟩ := build_prime_minor_thresholds d B hB d le_rfl
  set M_sum : ℝ := ∑ j : Fin d, M_fn j
  have hMsum_pos : 0 < M_sum :=
    Finset.sum_pos (fun j _ ↦ by linarith [(hpos j).1]) ⟨⟨0, hd⟩, mem_univ _⟩
  set B_max : ℝ := B + 3 * M_sum + 2
  have hBmax_pos : 0 < B_max := by dsimp [B_max]; linarith
  set M_tot : ℝ := 2 * M_sum + B_max + 4
  have hMtot_pos : 0 < M_tot := by dsimp [M_tot]; linarith
  set E_big : ℝ := 2 * M_tot + B_max + 4
  have hEbig_pos : 0 < E_big := by dsimp [E_big]; linarith
  have hN0_ex : ∃ N₀ : ℕ, 8 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      2 ≤ Real.log (N : ℝ) ∧ (Real.log (N : ℝ)) ^ E_big ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    obtain ⟨N₁, _, hdom⟩ := exists_nat_log_rpow_le (E := E_big) (η := 1 / 10)
      hEbig_pos (by norm_num)
    refine ⟨max N₁ 8, le_max_right _ _, fun N hN ↦ ?_⟩
    have hN8 : 8 ≤ N := (le_max_right _ _).trans hN
    have hlog2 : 2 ≤ Real.log (N : ℝ) := by
      have he1 : Real.exp 1 ≤ (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have he2 : Real.exp 2 ≤ (8 : ℝ) := by
        have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        have h2 : (Real.exp 1) ^ 2 ≤ (2.72 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le he1 2
        rw [h1]; norm_num at h2 ⊢; linarith
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 2)
            (he2.trans (by exact_mod_cast hN8))
    have h2 := hdom N ((le_max_left _ _).trans hN)
    have h3 : (Real.log (N : ℝ)) ^ E_big ≤ (1 + Real.log (N : ℝ)) ^ E_big :=
      Real.rpow_le_rpow (by linarith) (by linarith) hEbig_pos.le
    exact ⟨hlog2, h3.trans h2⟩
  obtain ⟨N₀, hN0_ge8, hN0_prop⟩ := hN0_ex
  set C_in_max : ℝ := 3600 + ∑ j : Fin d, max (C_fn j * (2 : ℝ) ^ B_max) 1
  have hCin_pos : 0 < C_in_max := by
    have hsum_nn : 0 ≤ ∑ j : Fin d, max (C_fn j * (2 : ℝ) ^ B_max) 1 :=
      Finset.sum_nonneg fun j _ ↦ le_trans zero_le_one (le_max_right _ _)
    dsimp [C_in_max]; linarith
  set C_big : ℝ := max ((1 + 2 * Real.pi * (d : ℝ)) * C_in_max) ((Real.log (N₀ : ℝ)) ^ (B + 1))
  have hCbig_pos : 0 < C_big := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_big, M_tot, hCbig_pos, hMtot_pos, fun N hN ξ hminor ↦ ?_⟩
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  by_cases hN_small : N < N₀
  · have htriv : ‖vonMangoldtPolyExpSum d N ξ‖ ≤ (N : ℝ) * Real.log (N : ℝ) := by
      rw [vonMangoldtPolyExpSum_def]; exact norm_sum_vonMangoldt_stdExp_le le_rfl _
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (N₀ : ℝ) :=
      Real.log_le_log hNp (by exact_mod_cast hN_small.le)
    have hpow_le : (Real.log (N : ℝ)) ^ (B + 1) ≤ C_big :=
      (Real.rpow_le_rpow hlogN_pos.le hlog_le (by positivity)).trans (le_max_right _ _)
    calc ‖vonMangoldtPolyExpSum d N ξ‖
        ≤ (N : ℝ) * Real.log (N : ℝ) := htriv
      _ = (N : ℝ) * (Real.log (N : ℝ)) ^ (B + 1) * (Real.log (N : ℝ)) ^ (-B) := by
          rw [mul_assoc, ← Real.rpow_add hlogN_pos, show B + 1 + -B = 1 by ring, Real.rpow_one]
      _ ≤ C_big * (N : ℝ) * (Real.log (N : ℝ)) ^ (-B) := by
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hNp.le)
            (by positivity : 0 ≤ (Real.log (N : ℝ)) ^ (-B))
          linarith
  push Not at hN_small
  obtain ⟨hlog2, hL_big⟩ := hN0_prop N hN_small
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by linarith
  have hN8 : 8 ≤ N := hN0_ge8.trans hN_small
  set L : ℝ := Real.log (N : ℝ)
  have hLp : 0 < L := by linarith
  -- Dirichlet approximation in every coordinate with H_j := N^(j+1) / L^(M_fn j)
  have hH_ge1 : ∀ j : Fin d, 1 ≤ (N : ℝ) ^ (j.1 + 1) / L ^ (M_fn j) := fun j ↦ by
    have hMj_le : M_fn j ≤ E_big := by
      have h1 : M_fn j ≤ M_sum :=
        Finset.single_le_sum (fun i _ ↦ by linarith [(hpos i).1]) (mem_univ j)
      dsimp [E_big, M_tot]; linarith
    have hL_le_N : L ^ (M_fn j) ≤ (N : ℝ) ^ (j.1 + 1) := by
      have h1 : L ^ (M_fn j) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hlog1 hMj_le).trans hL_big
      have h2 : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
          (by norm_num : (1 / 10 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
      have h3 : (N : ℝ) ≤ (N : ℝ) ^ (j.1 + 1) := by
        simpa using pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ N)
          (by omega : 1 ≤ j.1 + 1)
      exact (h1.trans h2).trans h3
    exact (one_le_div (by positivity)).mpr hL_le_N
  have hdir_all : ∀ j : Fin d, ∃ (a_j : ℤ) (q_j : ℕ), 1 ≤ q_j ∧
      (q_j : ℝ) ≤ (N : ℝ) ^ (j.1 + 1) / L ^ (M_fn j) ∧ Nat.Coprime a_j.natAbs q_j ∧
      |ξ j - (a_j : ℝ) / (q_j : ℝ)| ≤ L ^ (M_fn j) / ((q_j : ℝ) * (N : ℝ) ^ (j.1 + 1)) := fun j ↦ by
    obtain ⟨a_j, q_j, h1, h2, h3, h4⟩ := dirichlet_approx_coprime (ξ j) (hH_ge1 j)
    refine ⟨a_j, q_j, h1, h2, h3, ?_⟩
    have h4' : 1 / ((q_j : ℝ) * ((N : ℝ) ^ (j.1 + 1) / L ^ (M_fn j))) =
        L ^ (M_fn j) / ((q_j : ℝ) * (N : ℝ) ^ (j.1 + 1)) := by
      have hqjp : (q_j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hLp' : L ^ (M_fn j) ≠ 0 := by positivity
      field_simp [hqjp, hLp']
    rwa [← h4']
  choose a_fn q_fn hqj_pos hqj_hi hcop_fn hdir_err using hdir_all
  -- By the minor-arc hypothesis, some index j satisfies L^(M_fn j) < q_j
  have hex_big : ∃ j : Fin d, L ^ (M_fn j) < (q_fn j : ℝ) := by
    by_contra! hall
    set q_tot : ℕ := ∏ j : Fin d, q_fn j
    have hqtot_pos : 1 ≤ q_tot :=
      Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by have := hqj_pos j; omega)
    have hqtot_le : (q_tot : ℝ) ≤ L ^ M_tot := by
      calc (q_tot : ℝ) = ∏ j : Fin d, (q_fn j : ℝ) := by dsimp [q_tot]; push_cast; rfl
        _ ≤ ∏ j : Fin d, L ^ (M_fn j) := by gcongr with j; exact hall j
        _ = L ^ M_sum := (Real.rpow_sum_of_pos hLp M_fn univ).symm
        _ ≤ L ^ M_tot := Real.rpow_le_rpow_of_exponent_le hlog1 (by dsimp [M_tot]; linarith)
    let a_vec : Fin d → ℤ := fun j ↦ a_fn j * ((q_tot / q_fn j : ℕ) : ℤ)
    obtain ⟨j, hj⟩ := hminor q_tot a_vec hqtot_pos hqtot_le
    have hqj_dvd : q_fn j ∣ q_tot := Finset.dvd_prod_of_mem q_fn (mem_univ j)
    have hrat_eq : (a_vec j : ℝ) / (q_tot : ℝ) = (a_fn j : ℝ) / (q_fn j : ℝ) := by
      set q_div : ℕ := q_tot / q_fn j
      have hqjp : (q_fn j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hqj_pos j; omega)
      have hqt_fac : (q_tot : ℝ) = (q_fn j : ℝ) * (q_div : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hqj_dvd).symm
      have ha_eq : (a_vec j : ℝ) = (a_fn j : ℝ) * (q_div : ℝ) := by
        dsimp [a_vec, q_div]; push_cast; rfl
      have hdiv0 : (q_div : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hqtot_pos hqj_dvd) (hqj_pos j)).ne'
      rw [ha_eq, hqt_fac]; field_simp [hqjp, hdiv0]
    rw [hrat_eq] at hj
    have hMj_le : M_fn j ≤ M_tot := by
      have h1 : M_fn j ≤ M_sum :=
        Finset.single_le_sum (fun i _ ↦ by linarith [(hpos i).1]) (mem_univ j)
      dsimp [M_tot]; linarith
    have herr_le : L ^ (M_fn j) / ((q_fn j : ℝ) * (N : ℝ) ^ (j.1 + 1)) ≤
        L ^ M_tot / (N : ℝ) ^ (j.1 + 1) := by
      have hq1 : (1 : ℝ) ≤ (q_fn j : ℝ) := by exact_mod_cast hqj_pos j
      calc L ^ (M_fn j) / ((q_fn j : ℝ) * (N : ℝ) ^ (j.1 + 1))
          ≤ L ^ M_tot / (1 * (N : ℝ) ^ (j.1 + 1)) :=
            div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hlog1 hMj_le)
              (by positivity) (mul_le_mul_of_nonneg_right hq1 (by positivity))
        _ = L ^ M_tot / (N : ℝ) ^ (j.1 + 1) := by rw [one_mul]
    linarith [hdir_err j]
  -- Choose largest index j₀ with L^(M_fn j₀) < q_{j₀}
  set S_big : Finset (Fin d) := univ.filter (fun j : Fin d ↦ L ^ (M_fn j) < (q_fn j : ℝ))
  have hSbig_ne : S_big.Nonempty := by
    obtain ⟨j, hj⟩ := hex_big; exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  set j₀ : Fin d := S_big.max' hSbig_ne
  have hj₀_big : L ^ (M_fn j₀) < (q_fn j₀ : ℝ) := (mem_filter.mp (Finset.max'_mem S_big hSbig_ne)).2
  set S_hi : Finset (Fin d) := univ.filter (fun j : Fin d ↦ j₀ < j)
  set S_lo : Finset (Fin d) := univ.filter (fun j : Fin d ↦ j ≤ j₀)
  have hhi_le : ∀ j ∈ S_hi, (q_fn j : ℝ) ≤ L ^ (M_fn j) := fun j hj ↦ by
    by_contra! hgt
    have hle := Finset.le_max' S_big j (mem_filter.mpr ⟨mem_univ j, hgt⟩)
    rw [mem_filter] at hj; exact not_lt_of_ge hle hj.2
  set S_exp : ℝ := ∑ j ∈ S_hi, M_fn j
  have hSexp_nn : 0 ≤ S_exp := Finset.sum_nonneg fun j _ ↦ by linarith [(hpos j).1]
  have hSexp_le : S_exp ≤ M_sum :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S_hi) fun j _ _ ↦ by
      linarith [(hpos j).1]
  set B_j₀ : ℝ := B + 3 * S_exp + 2
  have hBj₀_pos : 0 < B_j₀ := by dsimp [B_j₀]; linarith
  have hBj₀_le : B_j₀ ≤ B_max := by dsimp [B_j₀, B_max]; linarith
  set q_hi : ℕ := ∏ j ∈ S_hi, q_fn j
  have hqhi_pos : 1 ≤ q_hi :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by have := hqj_pos j; omega)
  have hqhi_le : (q_hi : ℝ) ≤ L ^ S_exp := by
    calc (q_hi : ℝ) = ∏ j ∈ S_hi, (q_fn j : ℝ) := by dsimp [q_hi]; push_cast; rfl
      _ ≤ ∏ j ∈ S_hi, L ^ (M_fn j) := by gcongr with j hj; exact hhi_le j hj
      _ = L ^ S_exp := (Real.rpow_sum_of_pos hLp M_fn S_hi).symm
  -- Split high-degree phase into q_hi-periodic g_hi and smooth phase ψ_hi
  let β : Fin d → ℝ := fun j ↦ ξ j - (a_fn j : ℝ) / (q_fn j : ℝ)
  let g_hi : ℕ → ℂ := fun n ↦
    CircleMethod.stdExp (∑ j ∈ S_hi, (n : ℝ) ^ (j.1 + 1) * ((a_fn j : ℝ) / (q_fn j : ℝ)))
  have hg_per : ∀ n : ℕ, g_hi n = g_hi (n % q_hi) := fun n ↦ by
    dsimp [g_hi]
    have hdiff_each : ∀ j ∈ S_hi, ∃ m : ℤ,
        (n : ℝ) ^ (j.1 + 1) * ((a_fn j : ℝ) / (q_fn j : ℝ)) -
          ((n % q_hi : ℕ) : ℝ) ^ (j.1 + 1) * ((a_fn j : ℝ) / (q_fn j : ℝ)) = (m : ℝ) :=
      fun j hj ↦ by
        have hqj_dvd : q_fn j ∣ q_hi := Finset.dvd_prod_of_mem q_fn hj
        have h1 : (q_fn j : ℤ) ∣ ((n : ℤ) - ((n % q_hi : ℕ) : ℤ)) := by
          have hqhi_dvd : (q_hi : ℤ) ∣ ((n : ℤ) - ((n % q_hi : ℕ) : ℤ)) := by
            refine ⟨(n / q_hi : ℕ), ?_⟩; have := Nat.div_add_mod n q_hi; omega
          exact (Int.natCast_dvd_natCast.mpr hqj_dvd).trans hqhi_dvd
        obtain ⟨t, ht⟩ := h1.trans (sub_dvd_pow_sub_pow _ _ (j.1 + 1))
        refine ⟨t * a_fn j, ?_⟩
        have hqjp : (q_fn j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hqj_pos j; omega)
        have htR : (n : ℝ) ^ (j.1 + 1) - ((n % q_hi : ℕ) : ℝ) ^ (j.1 + 1) =
            (q_fn j : ℝ) * (t : ℝ) := by exact_mod_cast ht
        push_cast; rw [← sub_mul, htR]; field_simp [hqjp]
    choose m_fn hm_fn using hdiff_each
    have hsum_int : ∑ j ∈ S_hi, (n : ℝ) ^ (j.1 + 1) * ((a_fn j : ℝ) / (q_fn j : ℝ)) =
        (∑ j ∈ S_hi, ((n % q_hi : ℕ) : ℝ) ^ (j.1 + 1) * ((a_fn j : ℝ) / (q_fn j : ℝ))) +
          ((∑ j ∈ S_hi.attach, m_fn j.1 j.2 : ℤ) : ℝ) := by
      have hsub : ∑ j ∈ S_hi, (n : ℝ) ^ (j.1 + 1) * ((a_fn j : ℝ) / (q_fn j : ℝ)) -
          ∑ j ∈ S_hi, ((n % q_hi : ℕ) : ℝ) ^ (j.1 + 1) * ((a_fn j : ℝ) / (q_fn j : ℝ)) =
          ((∑ j ∈ S_hi.attach, m_fn j.1 j.2 : ℤ) : ℝ) := by
        rw [← Finset.sum_sub_distrib, Int.cast_sum, ← Finset.sum_attach S_hi]
        exact Finset.sum_congr rfl fun j _ ↦ hm_fn j.1 j.2
      linarith
    rw [hsum_int, CircleMethod.stdExp_add_intCast]
  obtain ⟨c_hat, hchat_le, hg_exp⟩ := discrete_fourier_periodic_decomp
    hqhi_pos g_hi hg_per (fun _ _ ↦ (CircleMethod.norm_stdExp _).le)
  let ψ_hi : ℕ → ℂ := fun n ↦
    CircleMethod.stdExp (∑ j ∈ S_hi, (n : ℝ) ^ (j.1 + 1) * β j)
  have hvm_split : vonMangoldtPolyExpSum d N ξ = ∑ h ∈ range q_hi, c_hat h *
      ∑ n ∈ Icc 1 N, ψ_hi n * ((ArithmeticFunction.vonMangoldt n : ℂ) * CircleMethod.stdExp
        ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) + ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ξ j)) := by
    rw [vonMangoldtPolyExpSum_def]
    have hterm : ∀ n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
        CircleMethod.stdExp (polyPhase d ξ (n : ℝ)) =
        ∑ h ∈ range q_hi, c_hat h * (ψ_hi n * ((ArithmeticFunction.vonMangoldt n : ℂ) *
          CircleMethod.stdExp ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) +
            ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ξ j))) := fun n ↦ by
      have hphase : CircleMethod.stdExp (polyPhase d ξ (n : ℝ)) =
          g_hi n * (ψ_hi n * CircleMethod.stdExp (∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ξ j)) := by
        dsimp [g_hi, ψ_hi]; rw [← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]
        have hunion : S_hi ∪ S_lo = univ := by
          ext j; simp only [S_hi, S_lo, mem_union, mem_filter, mem_univ, true_and]
          exact iff_true_intro (lt_or_ge j₀ j)
        have hdisj : Disjoint S_hi S_lo := by
          rw [Finset.disjoint_left]; intro j h1 h2; rw [mem_filter] at h1 h2
          exact not_lt_of_ge h2.2 h1.2
        congr 1; rw [← hunion, Finset.sum_union hdisj, ← add_assoc]
        congr 1; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp [β]; ring
      rw [hphase, hg_exp, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [show (ArithmeticFunction.vonMangoldt n : ℂ) *
          (c_hat h * CircleMethod.stdExp ((h : ℝ) * (n : ℝ) / (q_hi : ℝ)) *
            (ψ_hi n * CircleMethod.stdExp (∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ξ j))) =
          c_hat h * (ψ_hi n * ((ArithmeticFunction.vonMangoldt n : ℂ) *
            (CircleMethod.stdExp ((h : ℝ) * (n : ℝ) / (q_hi : ℝ)) *
              CircleMethod.stdExp (∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ξ j)))) by ring,
        ← CircleMethod.stdExp_add]
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ by rw [← Finset.mul_sum]
  -- Abel total variation factor: ≤ (1 + 2π d) * L^S_exp
  have habel_var : 1 + ∑ n ∈ Icc 1 (N - 1), ‖ψ_hi (n + 1) - ψ_hi n‖ ≤
      (1 + 2 * Real.pi * (d : ℝ)) * L ^ S_exp := by
    have h1 := sum_norm_diff_stdExp_poly_le (by omega : 1 ≤ N) S_hi β
    have hsum_β : ∑ j ∈ S_hi, (N : ℝ) ^ (j.1 + 1) * |β j| ≤ (d : ℝ) * L ^ S_exp := by
      have hterm_β : ∀ j ∈ S_hi, (N : ℝ) ^ (j.1 + 1) * |β j| ≤ L ^ S_exp := fun j hj ↦ by
        have hq1 : (1 : ℝ) ≤ (q_fn j : ℝ) := by exact_mod_cast hqj_pos j
        have hMj_le : M_fn j ≤ S_exp :=
          Finset.single_le_sum (fun i _ ↦ by linarith [(hpos i).1]) hj
        calc (N : ℝ) ^ (j.1 + 1) * |β j|
            ≤ (N : ℝ) ^ (j.1 + 1) * (L ^ (M_fn j) / ((q_fn j : ℝ) * (N : ℝ) ^ (j.1 + 1))) :=
              mul_le_mul_of_nonneg_left (hdir_err j) (by positivity)
          _ = L ^ (M_fn j) / (q_fn j : ℝ) := by
              have hNd : (N : ℝ) ^ (j.1 + 1) ≠ 0 := by positivity
              field_simp [hNd]
          _ ≤ L ^ (M_fn j) := div_le_self (by positivity) hq1
          _ ≤ L ^ S_exp := Real.rpow_le_rpow_of_exponent_le hlog1 hMj_le
      calc ∑ j ∈ S_hi, (N : ℝ) ^ (j.1 + 1) * |β j|
          ≤ ∑ _j ∈ S_hi, L ^ S_exp := Finset.sum_le_sum hterm_β
        _ = (#S_hi : ℝ) * L ^ S_exp := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d : ℝ) * L ^ S_exp := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast ((Finset.card_le_univ S_hi).trans (by simp))
    have hLS_ge1 : (1 : ℝ) ≤ L ^ S_exp := Real.one_le_rpow hlog1 hSexp_nn
    calc 1 + ∑ n ∈ Icc 1 (N - 1), ‖ψ_hi (n + 1) - ψ_hi n‖
        ≤ 1 + 2 * Real.pi * ((d : ℝ) * L ^ S_exp) := by
          linarith [h1.trans (mul_le_mul_of_nonneg_left hsum_β (by positivity))]
      _ ≤ L ^ S_exp + 2 * Real.pi * ((d : ℝ) * L ^ S_exp) := by linarith
      _ = (1 + 2 * Real.pi * (d : ℝ)) * L ^ S_exp := by ring
  -- Uniform inner partial-sum bound C_in_max * N * L^(-B_j₀)
  have hspec_j₀ := hspec j₀ (by omega)
  have hinner_unif : ∀ h ∈ range q_hi, ∀ Y ∈ Icc 1 N,
      ‖∑ n ∈ Icc 1 Y, (ArithmeticFunction.vonMangoldt n : ℂ) *
        CircleMethod.stdExp ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) +
          ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ξ j)‖ ≤
      C_in_max * (N : ℝ) * L ^ (-B_j₀) := by
    intro h _ Y hY
    by_cases hj₀_zero : j₀.1 = 0
    · have hSlo_eq : S_lo = {⟨0, hd⟩} := by
        ext j; simp only [S_lo, mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun hle ↦ Fin.ext (by change j.1 ≤ j₀.1 at hle; change j.1 = 0; omega),
          fun h ↦ by subst h; change (0 : ℕ) ≤ j₀.1; exact Nat.zero_le _⟩
      simp_rw [hSlo_eq, Finset.sum_singleton, zero_add, pow_one]
      have hM_j0_le : M_fn j₀ ≤ M_sum :=
        Finset.single_le_sum (fun i _ ↦ by linarith [(hpos i).1]) (mem_univ j₀)
      have hMtot_ge : M_fn j₀ + S_exp + B_j₀ + 2 ≤ M_tot := by
        dsimp [M_tot]; linarith
      have hN_big' : L ^ (M_fn j₀ + B_j₀ + 3) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hlog1 (by dsimp [E_big, M_tot]; linarith)).trans hL_big
      have happrox_hi : ∀ j : Fin d, 0 < j.1 → ∃ a_j : ℤ,
          |ξ j - (a_j : ℝ) / (q_hi : ℝ)| ≤ L ^ M_tot / (N : ℝ) ^ (j.1 + 1) := fun j hjpos ↦ by
        have hj_hi : j ∈ S_hi := mem_filter.mpr ⟨mem_univ j, by change j₀.1 < j.1; omega⟩
        have hqj_dvd : q_fn j ∣ q_hi := Finset.dvd_prod_of_mem q_fn hj_hi
        set q_div : ℕ := q_hi / q_fn j
        refine ⟨a_fn j * (q_div : ℤ), ?_⟩
        have hrat : ((a_fn j * (q_div : ℤ) : ℤ) : ℝ) / (q_hi : ℝ) =
            (a_fn j : ℝ) / (q_fn j : ℝ) := by
          have hqjp : (q_fn j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hqj_pos j; omega)
          have hqhi_fac : (q_hi : ℝ) = (q_fn j : ℝ) * (q_div : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' hqj_dvd).symm
          have hdiv0 : (q_div : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hqhi_pos hqj_dvd) (hqj_pos j)).ne'
          push_cast; rw [hqhi_fac]; field_simp [hqjp, hdiv0]
        rw [hrat]
        have hMj_le : M_fn j ≤ M_tot := by
          have h1 : M_fn j ≤ M_sum :=
            Finset.single_le_sum (fun i _ ↦ by linarith [(hpos i).1]) (mem_univ j)
          dsimp [M_tot]; linarith
        have hq1 : (1 : ℝ) ≤ (q_fn j : ℝ) := by exact_mod_cast hqj_pos j
        have htrans : L ^ (M_fn j) / ((q_fn j : ℝ) * (N : ℝ) ^ (j.1 + 1)) ≤
            L ^ M_tot / (N : ℝ) ^ (j.1 + 1) := by
          calc L ^ (M_fn j) / ((q_fn j : ℝ) * (N : ℝ) ^ (j.1 + 1))
              ≤ L ^ M_tot / (1 * (N : ℝ) ^ (j.1 + 1)) :=
                div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hlog1 hMj_le)
                  (by positivity) (mul_le_mul_of_nonneg_right hq1 (by positivity))
            _ = L ^ M_tot / (N : ℝ) ^ (j.1 + 1) := by rw [one_mul]
        exact (hdir_err j).trans htrans
      have hlin := vonMangoldt_minor_inner_linear (h := h) hd (by omega : 3 ≤ N) hY hqhi_pos
        hBj₀_pos hSexp_nn (hspec_j₀.1 hj₀_zero) hMtot_ge hN_big' hlog1 hqhi_le happrox_hi hminor
      have h3600_le : (3600 : ℝ) ≤ C_in_max := by
        have hsum_nn : 0 ≤ ∑ j : Fin d, max (C_fn j * (2 : ℝ) ^ B_max) 1 :=
          Finset.sum_nonneg fun j _ ↦ le_trans zero_le_one (le_max_right _ _)
        dsimp [C_in_max]; linarith
      exact hlin.trans (by gcongr)
    · have hspec_hi := hspec_j₀.2 (by omega)
      have hM_j0_le : M_fn j₀ ≤ M_sum :=
        Finset.single_le_sum (fun i _ ↦ by linarith [(hpos i).1]) (mem_univ j₀)
      have hN_big' : L ^ (2 * M_fn j₀ + B_j₀ + 3) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hlog1 (by dsimp [E_big, M_tot]; linarith)).trans hL_big
      have hdeg := vonMangoldt_minor_inner_deg (q_hi := q_hi) (h := h) hN8 hY (hqj_pos j₀)
        (by omega) hBj₀_pos (hpos j₀).2.2 (hpos j₀).2.1 hspec_hi.1 hlog2 hN_big' hj₀_big
        (hqj_hi j₀) (hcop_fn j₀) (hdir_err j₀) hspec_hi.2
      have hC_le : max (C_fn j₀ * (2 : ℝ) ^ B_j₀) 1 ≤ C_in_max := by
        have h1 : max (C_fn j₀ * (2 : ℝ) ^ B_j₀) 1 ≤ max (C_fn j₀ * (2 : ℝ) ^ B_max) 1 := by
          refine max_le_max_right 1 ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le one_le_two hBj₀_le) (hpos j₀).2.1.le
        have h2 : max (C_fn j₀ * (2 : ℝ) ^ B_max) 1 ≤
            ∑ j : Fin d, max (C_fn j * (2 : ℝ) ^ B_max) 1 :=
          Finset.single_le_sum (f := fun j ↦ max (C_fn j * (2 : ℝ) ^ B_max) 1)
            (fun j _ ↦ le_trans zero_le_one (le_max_right _ _)) (mem_univ j₀)
        dsimp [C_in_max]; linarith
      exact hdeg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hNp.le)
        (Real.rpow_nonneg hLp.le _))
  -- Combine Fourier sum over h ∈ range q_hi with Abel summation
  set M_in : ℝ := C_in_max * (N : ℝ) * L ^ (-B_j₀)
  have hMin_nn : 0 ≤ M_in :=
    mul_nonneg (mul_nonneg hCin_pos.le hNp.le) (Real.rpow_nonneg hLp.le _)
  have hAnn : 0 ≤ (1 + 2 * Real.pi * (d : ℝ)) * L ^ S_exp :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hLp.le _)
  have hsum_bd : ‖vonMangoldtPolyExpSum d N ξ‖ ≤
      (q_hi : ℝ) * ((1 + 2 * Real.pi * (d : ℝ)) * L ^ S_exp) * M_in := by
    rw [hvm_split]
    calc _ ≤ ∑ h ∈ range q_hi, ‖c_hat h‖ *
              ‖∑ n ∈ Icc 1 N, ψ_hi n * ((ArithmeticFunction.vonMangoldt n : ℂ) *
                CircleMethod.stdExp ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) +
                  ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ξ j))‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_); rw [norm_mul]
      _ ≤ ∑ _h ∈ range q_hi, (1 * (((1 + 2 * Real.pi * (d : ℝ)) * L ^ S_exp) * M_in)) := by
            refine Finset.sum_le_sum fun h hh ↦
              mul_le_mul (hchat_le h hh) ?_ (norm_nonneg _) zero_le_one
            have habel := abel_smooth_phase_le (by omega : 1 ≤ N) ψ_hi
              (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) * CircleMethod.stdExp
                ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) + ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ξ j))
              (CircleMethod.norm_stdExp _).le (hinner_unif h hh)
            exact habel.trans (mul_le_mul_of_nonneg_right habel_var hMin_nn)
      _ = (q_hi : ℝ) * ((1 + 2 * Real.pi * (d : ℝ)) * L ^ S_exp) * M_in := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_mul]; ring
  calc ‖vonMangoldtPolyExpSum d N ξ‖
      ≤ L ^ S_exp * ((1 + 2 * Real.pi * (d : ℝ)) * L ^ S_exp) * M_in :=
        hsum_bd.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hqhi_le hAnn) hMin_nn)
    _ = ((1 + 2 * Real.pi * (d : ℝ)) * C_in_max) * (N : ℝ) *
          (L ^ S_exp * L ^ S_exp * L ^ (-B_j₀)) := by dsimp [M_in]; ring
    _ = ((1 + 2 * Real.pi * (d : ℝ)) * C_in_max) * (N : ℝ) * L ^ (S_exp + S_exp + -B_j₀) := by
        rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
    _ ≤ C_big * (N : ℝ) * L ^ (-B) := by
        have hC_le : (1 + 2 * Real.pi * (d : ℝ)) * C_in_max ≤ C_big := le_max_left _ _
        have hexp : S_exp + S_exp + -B_j₀ ≤ -B := by dsimp [B_j₀]; linarith
        have hL_le : L ^ (S_exp + S_exp + -B_j₀) ≤ L ^ (-B) :=
          Real.rpow_le_rpow_of_exponent_le hlog1 hexp
        exact mul_le_mul (mul_le_mul_of_nonneg_right hC_le hNp.le) hL_le
          (Real.rpow_nonneg hLp.le _) (mul_nonneg hCbig_pos.le hNp.le)

/-- **Polynomial `ℝ[X]` version of the zero-`N^ε`-loss prime minor-arc bound**: for every
`d ≥ 1` and `B > 0`, there exist `C, M > 0` such that for any `N ≥ 2` and real polynomial `P`
of degree `≤ d` whose non-constant coefficients `P.coeff (j + 1)` fail to admit a simultaneous
rational approximation with denominator `1 ≤ q ≤ (log N)^M` and error `≤ (log N)^M / N^(j+1)`,
we have `‖∑_{n=1}^N Λ(n) e(P(n))‖ ≤ C * N * (log N)^(-B)`. -/
theorem exists_vonMangoldt_poly_minorArc_bound (d : ℕ) (hd : 1 ≤ d)
    (B : ℝ) (hB : 0 < B) :
    ∃ (C M : ℝ), 0 < C ∧ 0 < M ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (P : ℝ[X]), P.natDegree ≤ d →
        (∀ (q : ℕ) (a : Fin d → ℤ), 1 ≤ q → (q : ℝ) ≤ (Real.log (N : ℝ)) ^ M →
          ∃ j : Fin d, (Real.log (N : ℝ)) ^ M / (N : ℝ) ^ (j.1 + 1) <
            |P.coeff (j.1 + 1) - (a j : ℝ) / q|) →
        ‖∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
          CircleMethod.stdExp (P.eval (n : ℝ))‖ ≤
          C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-B) := by
  obtain ⟨C, M, hC, hM, hmain⟩ := exists_vonMangoldtPolyExpSum_minorArc_bound d hd B hB
  refine ⟨C, M, hC, hM, fun N hN P hPdeg hminor ↦ ?_⟩
  let ξ : Fin d → ℝ := fun j ↦ P.coeff (j.1 + 1)
  have heval : ∀ t : ℝ, P.eval t = P.coeff 0 + polyPhase d ξ t := fun t ↦ by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPdeg), Finset.sum_range_succ']
    rw [pow_zero, mul_one, add_comm, polyPhase_def]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ t ^ (k + 1) * P.coeff (k + 1)) d]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_eq : ∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
      CircleMethod.stdExp (P.eval (n : ℝ)) =
      CircleMethod.stdExp (P.coeff 0) * vonMangoldtPolyExpSum d N ξ := by
    rw [vonMangoldtPolyExpSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [heval (n : ℝ), CircleMethod.stdExp_add]; ring
  rw [hsum_eq, norm_mul, CircleMethod.norm_stdExp, one_mul]
  exact hmain N hN ξ hminor


/-! ### 4. Siegel–Walfisz Major-Arc Asymptotic for `vonMangoldtPolyExpSum` -/

private lemma sum_Icc_vonMangoldt_not_coprime_le {Y q : ℕ} (hY : 1 ≤ Y) (hq : 1 ≤ q) :
    ∑ n ∈ (Icc 1 Y).filter (fun n ↦ ¬ Nat.Coprime n q), ArithmeticFunction.vonMangoldt n ≤
      2 * (q : ℝ) * (1 + Real.log (Y : ℝ)) ^ 2 := by
  have hsub : ∀ n ∈ (Icc 1 Y).filter (fun n ↦ ¬ Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n ≠ 0 →
      ∃ p ∈ (range (q + 1)).filter Nat.Prime, p ∣ q ∧
        ∃ k ∈ Icc 1 (Nat.log 2 Y), n = p ^ k := fun n hn hne ↦ by
    rw [mem_filter, mem_Icc] at hn; rw [ArithmeticFunction.vonMangoldt_ne_zero_iff] at hne
    obtain ⟨p, k, hp, hk, rfl⟩ := hne
    have hp_dvd : p ∣ q :=
      not_not.mp (hp.nat_prime.coprime_iff_not_dvd.not.mp fun hcop ↦ hn.2 (hcop.pow_left k))
    have hp_le : p ≤ q := Nat.le_of_dvd hq hp_dvd
    have hk_le : k ≤ Nat.log 2 Y :=
      Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_le_pow_left hp.nat_prime.two_le k).trans hn.1.2)
    exact ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp.nat_prime⟩, hp_dvd,
      k, mem_Icc.mpr ⟨hk, hk_le⟩, rfl⟩
  have hcard_le : #((Icc 1 Y).filter (fun n ↦ ¬ Nat.Coprime n q ∧
        ArithmeticFunction.vonMangoldt n ≠ 0)) ≤ q * Nat.log 2 Y := by
    let S_pair : Finset (ℕ × ℕ) :=
      ((range (q + 1)).filter (fun p ↦ p.Prime ∧ p ∣ q)) ×ˢ Icc 1 (Nat.log 2 Y)
    have himg : (Icc 1 Y).filter (fun n ↦ ¬ Nat.Coprime n q ∧
        ArithmeticFunction.vonMangoldt n ≠ 0) ⊆ S_pair.image (fun pk ↦ pk.1 ^ pk.2) := by
      intro n hn; rw [mem_filter] at hn
      obtain ⟨p, hp, hpdvd, k, hk, rfl⟩ := hsub n (mem_filter.mpr ⟨hn.1, hn.2.1⟩) hn.2.2
      rw [mem_filter] at hp
      exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
        ⟨mem_filter.mpr ⟨hp.1, hp.2, hpdvd⟩, hk⟩, rfl⟩
    have hprime_le : #((range (q + 1)).filter (fun p ↦ p.Prime ∧ p ∣ q)) ≤ q := by
      have hsubq : (range (q + 1)).filter (fun p ↦ p.Prime ∧ p ∣ q) ⊆ Icc 1 q := fun p hp ↦ by
        rw [mem_filter, mem_range] at hp; rw [mem_Icc]; exact ⟨hp.2.1.one_le, by omega⟩
      exact (Finset.card_le_card hsubq).trans (by simp)
    calc _ ≤ #(S_pair.image (fun pk ↦ pk.1 ^ pk.2)) := Finset.card_le_card himg
      _ ≤ #S_pair := Finset.card_image_le
      _ = #((range (q + 1)).filter (fun p ↦ p.Prime ∧ p ∣ q)) * #(Icc 1 (Nat.log 2 Y)) :=
          Finset.card_product _ _
      _ ≤ q * Nat.log 2 Y := by
          have hc : #(Icc 1 (Nat.log 2 Y)) = Nat.log 2 Y := by simp
          rw [hc]; exact Nat.mul_le_mul_right _ hprime_le
  have hlog2_le : (Nat.log 2 Y : ℝ) ≤ 2 * Real.log (Y : ℝ) := by
    have h2pow : (2 : ℝ) ^ Nat.log 2 Y ≤ (Y : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : Y ≠ 0)
    have hlog := Real.log_le_log (by positivity) h2pow; rw [Real.log_pow] at hlog
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 Y)]
  have hsum_eq : ∑ n ∈ (Icc 1 Y).filter (fun n ↦ ¬ Nat.Coprime n q),
        ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ (Icc 1 Y).filter (fun n ↦ ¬ Nat.Coprime n q ∧
        ArithmeticFunction.vonMangoldt n ≠ 0), ArithmeticFunction.vonMangoldt n := by
    symm
    refine Finset.sum_subset (fun n hn ↦ by rw [mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩)
      fun n hn hnot ↦ by rw [mem_filter] at hn hnot; by_contra hne; exact hnot ⟨hn.1, hn.2, hne⟩
  rw [hsum_eq]; have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_natCast_nonneg Y
  calc _ ≤ ∑ _n ∈ (Icc 1 Y).filter (fun n ↦ ¬ Nat.Coprime n q ∧
            ArithmeticFunction.vonMangoldt n ≠ 0), Real.log (Y : ℝ) :=
          Finset.sum_le_sum fun n hn ↦ by
            rw [mem_filter, mem_Icc] at hn
            exact ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (Nat.cast_pos.mpr hn.1.1) (Nat.cast_le.mpr hn.1.2))
    _ = (#((Icc 1 Y).filter (fun n ↦ ¬ Nat.Coprime n q ∧
            ArithmeticFunction.vonMangoldt n ≠ 0)) : ℝ) * Real.log (Y : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((q : ℝ) * (Nat.log 2 Y : ℝ)) * Real.log (Y : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hlogY_nn
    _ ≤ ((q : ℝ) * (2 * Real.log (Y : ℝ))) * Real.log (Y : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg q))
            hlogY_nn
    _ ≤ 2 * (q : ℝ) * (1 + Real.log (Y : ℝ)) ^ 2 := by
          have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q; nlinarith

/-- **Siegel–Walfisz major-arc asymptotic for `vonMangoldtPolyExpSum`**: for every degree `d`,
`A > 0`, and `B > 0`, there exists `C > 0` such that for all `N ≥ 3`, `1 ≤ q ≤ (log N)^A`,
`a : Fin d → ℤ`, and `β : Fin d → ℝ`,
`‖vonMangoldtPolyExpSum d N (a/q + β) - N * primeCompletePolySum d q a * polyOscInt d N β‖ ≤
  C * N * (1 + ∑ j, N^(j+1) * |β j|) * (log N)^(-B)`. -/
theorem exists_vonMangoldtPolyExpSum_majorArc_bound (d : ℕ) (A B : ℝ)
    (hA : 0 < A) (hB : 0 < B) :
    ∃ C > 0, ∀ (N q : ℕ) (a : Fin d → ℤ) (β : Fin d → ℝ),
      3 ≤ N → 1 ≤ q → (q : ℝ) ≤ (Real.log (N : ℝ)) ^ A →
      ‖vonMangoldtPolyExpSum d N (fun j ↦ (a j : ℝ) / q + β j) -
          (N : ℂ) * primeCompletePolySum d q a * polyOscInt d (N : ℝ) β‖ ≤
        C * (N : ℝ) * (1 + ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) *
          (Real.log (N : ℝ)) ^ (-B) := by
  classical
  set A' : ℝ := max (A + B + 2) (2 * A + B + 2)
  have hA'_pos : 0 < A' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨C_sw, hCsw_pos, hSW⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_walfisz_prime_ap A' hA'_pos
  -- Choose N₀ ≥ 55 so for all N ≥ N₀: log N ≥ 4 and (log N)^(A + B + 4) ≤ N^(1/2)
  obtain ⟨N₁, _, hdom⟩ := exists_nat_log_rpow_le (E := A + B + 4) (η := 1 / 2)
    (by positivity) (by norm_num)
  set N₀ : ℕ := max N₁ 55
  have hN0_ge55 : 55 ≤ N₀ := le_max_right _ _
  have hlog_ge4_of : ∀ N : ℕ, N₀ ≤ N → 4 ≤ Real.log (N : ℝ) := fun N hN ↦ by
    have he1 : Real.exp 1 ≤ (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have he4 : Real.exp 4 ≤ (55 : ℝ) := by
      have h1 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h2 : (Real.exp 1) ^ 4 ≤ (2.72 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
      rw [h1]; norm_num at h2 ⊢; linarith
    have h2 : Real.exp 4 ≤ (N : ℝ) := he4.trans (by exact_mod_cast (hN0_ge55.trans hN))
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 4) h2
  set C_main : ℝ := (2 * Real.pi + 1) * (C_sw * (2 : ℝ) ^ A' + 12)
  set C_big : ℝ := max C_main ((Real.log (N₀ : ℝ) + 1) * (Real.log (N₀ : ℝ)) ^ B)
  have hCbig_pos : 0 < C_big := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_big, hCbig_pos, fun N q a β hN hq hq_le ↦ ?_⟩
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set L : ℝ := Real.log (N : ℝ)
  set V : ℝ := ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun j _ ↦ by positivity
  set S : ℂ := primeCompletePolySum d q a
  have hS_le1 : ‖S‖ ≤ 1 := by
    have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
    have hcard : #((range q).filter (fun r ↦ Nat.Coprime r q)) = q.totient := by
      rw [Nat.totient_eq_card_coprime]
      exact congrArg Finset.card (Finset.filter_congr fun r _ ↦ Nat.coprime_comm)
    have h1 : ‖∑ r ∈ (range q).filter (fun r ↦ Nat.Coprime r q),
        CircleMethod.stdExp (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) (r : ℝ))‖ ≤
        (q.totient : ℝ) := by
      calc _ ≤ ∑ _r ∈ (range q).filter (fun r ↦ Nat.Coprime r q), (1 : ℝ) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ by rw [CircleMethod.norm_stdExp])
        _ = (q.totient : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    change ‖primeCompletePolySum d q a‖ ≤ 1
    rw [primeCompletePolySum_def, norm_mul, norm_inv, Complex.norm_natCast]
    calc (q.totient : ℝ)⁻¹ * _ ≤ (q.totient : ℝ)⁻¹ * (q.totient : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ htot_pos.ne'
  by_cases hN_small : N < N₀
  · have htriv1 : ‖vonMangoldtPolyExpSum d N (fun j ↦ (a j : ℝ) / q + β j)‖ ≤ (N : ℝ) * L := by
      rw [vonMangoldtPolyExpSum_def]; exact norm_sum_vonMangoldt_stdExp_le le_rfl _
    have htriv2 : ‖(N : ℂ) * S * polyOscInt d (N : ℝ) β‖ ≤ (N : ℝ) := by
      have hosc_le1 : ‖polyOscInt d (N : ℝ) β‖ ≤ 1 := by
        rw [polyOscInt_def]
        simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := 1) (f := fun u ↦ CircleMethod.stdExp (polyPhase d β ((N : ℝ) * u)))
          (fun u _ ↦ (CircleMethod.norm_stdExp _).le)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc (N : ℝ) * ‖S‖ * ‖polyOscInt d (N : ℝ) β‖ ≤ (N : ℝ) * 1 * 1 := by gcongr
        _ = (N : ℝ) := by ring
    have hlog_le : L ≤ Real.log (N₀ : ℝ) := Real.log_le_log hNp (by exact_mod_cast hN_small.le)
    have hcoeff_le : (L + 1) * L ^ B ≤ C_big :=
      (mul_le_mul (by linarith) (Real.rpow_le_rpow hlogN_pos.le hlog_le hB.le)
        (by positivity) (by positivity)).trans (le_max_right _ _)
    calc ‖vonMangoldtPolyExpSum d N (fun j ↦ (a j : ℝ) / q + β j) -
            (N : ℂ) * S * polyOscInt d (N : ℝ) β‖
        ≤ (N : ℝ) * L + (N : ℝ) := (norm_sub_le _ _).trans (add_le_add htriv1 htriv2)
      _ = ((L + 1) * L ^ B) * (N : ℝ) * 1 * L ^ (-B) := by
          have h1 : L ^ B * L ^ (-B) = 1 := by
            rw [← Real.rpow_add hlogN_pos, add_neg_cancel, Real.rpow_zero]
          calc (N : ℝ) * L + (N : ℝ) = (L + 1) * (N : ℝ) * (L ^ B * L ^ (-B)) := by rw [h1]; ring
            _ = ((L + 1) * L ^ B) * (N : ℝ) * 1 * L ^ (-B) := by ring
      _ ≤ C_big * (N : ℝ) * (1 + V) * L ^ (-B) := by gcongr; linarith
  push Not at hN_small
  have hlog4 : 4 ≤ L := hlog_ge4_of N hN_small; have hlog1 : 1 ≤ L := by linarith
  have hdom_N : (1 + L) ^ (A + B + 4) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
    hdom N ((le_max_left _ _).trans hN_small)
  have hL_dom : L ^ (A + B + 4) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
    (Real.rpow_le_rpow hlogN_pos.le (by linarith) (by positivity)).trans hdom_N
  let g : ℕ → ℂ := fun n ↦
    CircleMethod.stdExp (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) (n : ℝ))
  let ψ : ℕ → ℂ := fun n ↦ CircleMethod.stdExp (polyPhase d β (n : ℝ))
  have hg_per : ∀ n : ℕ, g n = g (n % q) := fun n ↦ by
    have hdiff : ∀ j : Fin d, ∃ m : ℤ,
        (n : ℝ) ^ (j.1 + 1) * ((a j : ℝ) / (q : ℝ)) -
          ((n % q : ℕ) : ℝ) ^ (j.1 + 1) * ((a j : ℝ) / (q : ℝ)) = (m : ℝ) := fun j ↦ by
      have h1 : (q : ℤ) ∣ ((n : ℤ) - ((n % q : ℕ) : ℤ)) :=
        ⟨(n / q : ℕ), by have := Nat.div_add_mod n q; omega⟩
      obtain ⟨t, ht⟩ := h1.trans (sub_dvd_pow_sub_pow _ _ (j.1 + 1))
      refine ⟨t * a j, ?_⟩
      have hqp : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have htR : (n : ℝ) ^ (j.1 + 1) - ((n % q : ℕ) : ℝ) ^ (j.1 + 1) = (q : ℝ) * (t : ℝ) := by
        exact_mod_cast ht
      push_cast; rw [← sub_mul, htR]; field_simp [hqp]
    choose m_fn hm_fn using hdiff
    have hsum : polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) (n : ℝ) =
        polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) ((n % q : ℕ) : ℝ) +
          ((∑ j : Fin d, m_fn j : ℤ) : ℝ) := by
      have hsub : polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) (n : ℝ) -
          polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) ((n % q : ℕ) : ℝ) =
          ((∑ j : Fin d, m_fn j : ℤ) : ℝ) := by
        rw [polyPhase_def, polyPhase_def, ← Finset.sum_sub_distrib, Int.cast_sum]
        exact Finset.sum_congr rfl fun j _ ↦ hm_fn j
      linarith
    change CircleMethod.stdExp (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) (n : ℝ)) =
      CircleMethod.stdExp (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) ((n % q : ℕ) : ℝ))
    rw [hsum, CircleMethod.stdExp_add_intCast]
  -- Uniform partial-sum bound via Siegel–Walfisz on residue classes mod q:
  -- ‖∑_{k=1}^Y (Λ(k) g(k) - S)‖ ≤ (C_sw * 2^A' + 10) * N * L^(-B)
  have hpart : ∀ Y ∈ Icc 1 N,
      ‖∑ k ∈ Icc 1 Y, ((ArithmeticFunction.vonMangoldt k : ℂ) * g k - S)‖ ≤
        (C_sw * (2 : ℝ) ^ A' + 10) * (N : ℝ) * L ^ (-B) := fun Y hY ↦ by
    have hY1 : 1 ≤ Y := (mem_Icc.mp hY).1
    have hYN : Y ≤ N := (mem_Icc.mp hY).2
    -- Small Y ≤ N * L^(-(B+1)): trivial bound
    by_cases hY_small : (Y : ℝ) ≤ (N : ℝ) * L ^ (-(B + 1))
    · have htriv : ‖∑ k ∈ Icc 1 Y, ((ArithmeticFunction.vonMangoldt k : ℂ) * g k - S)‖ ≤
          (Y : ℝ) * L + (Y : ℝ) := by
        calc _ ≤ ∑ k ∈ Icc 1 Y, (ArithmeticFunction.vonMangoldt k + 1) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
                (norm_sub_le _ _).trans (by
                  rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real,
                    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                  linarith))
          _ = (∑ k ∈ Icc 1 Y, ArithmeticFunction.vonMangoldt k) + (Y : ℝ) := by
              rw [Finset.sum_add_distrib]; simp
          _ ≤ (Y : ℝ) * L + (Y : ℝ) := by linarith [sum_Icc_vonMangoldt_le hYN]
      calc _ ≤ (Y : ℝ) * (2 * L) := by nlinarith [show (0 : ℝ) ≤ Y from Nat.cast_nonneg Y]
        _ ≤ ((N : ℝ) * L ^ (-(B + 1))) * (2 * L) :=
            mul_le_mul_of_nonneg_right hY_small (by positivity)
        _ = 2 * (N : ℝ) * (L ^ (-(B + 1)) * L ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 2 * (N : ℝ) * L ^ (-B) := by rw [← Real.rpow_add hlogN_pos]; congr 2; ring
        _ ≤ (C_sw * (2 : ℝ) ^ A' + 10) * (N : ℝ) * L ^ (-B) := by
            have h1 : (2 : ℝ) ≤ C_sw * (2 : ℝ) ^ A' + 10 := by
              linarith [show 0 < C_sw * (2 : ℝ) ^ A' by positivity]
            gcongr
    push Not at hY_small
    have hYp : (0 : ℝ) < Y := Nat.cast_pos.mpr hY1
    have hY_ge_sqrt : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (Y : ℝ) := by
      have hL_le : L ^ (B + 1) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)).trans hL_dom
      have h1 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) * L ^ (-(B + 1)) := by
        rw [Real.rpow_neg hlogN_pos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        calc (N : ℝ) ^ (1 / 2 : ℝ) * L ^ (B + 1)
            ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hL_le (by positivity)
          _ = (N : ℝ) := by rw [← Real.rpow_add hNp]; norm_num
      exact h1.trans hY_small.le
    have hlogY_ge : L / 2 ≤ Real.log (Y : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hY_ge_sqrt
      rw [Real.log_rpow hNp] at h1; linarith
    have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
    have hY_ge3 : 3 ≤ Y := by
      have h55 : (55 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hN0_ge55.trans hN_small)
      have hsqrt_ge3 : (3 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        have hsq : (3 : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNp.le]; norm_num; linarith
        exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) hsq
      exact_mod_cast (hsqrt_ge3.trans hY_ge_sqrt)
    have hsplit_cop : ∑ k ∈ Icc 1 Y, ((ArithmeticFunction.vonMangoldt k : ℂ) * g k - S) =
        (∑ r ∈ (range q).filter (fun r ↦ Nat.Coprime r q),
          g r * (((∑ k ∈ (Icc 1 Y).filter (fun k ↦ k % q = r % q),
            ArithmeticFunction.vonMangoldt k : ℝ) - (Y : ℝ) / q.totient : ℝ) : ℂ)) +
        ∑ k ∈ (Icc 1 Y).filter (fun k ↦ ¬ Nat.Coprime k q),
          (ArithmeticFunction.vonMangoldt k : ℂ) * g k := by
      have hS_sum : ∑ k ∈ Icc 1 Y, S =
          ∑ r ∈ (range q).filter (fun r ↦ Nat.Coprime r q),
            g r * (((Y : ℝ) / q.totient : ℝ) : ℂ) := by
        rw [Finset.sum_const, Nat.card_Icc, show Y + 1 - 1 = Y by omega, nsmul_eq_mul]
        dsimp [S, g]; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by push_cast; ring
      have hcop_part : ∑ k ∈ (Icc 1 Y).filter (fun k ↦ Nat.Coprime k q),
          (ArithmeticFunction.vonMangoldt k : ℂ) * g k =
          ∑ r ∈ (range q).filter (fun r ↦ Nat.Coprime r q),
            g r * (((∑ k ∈ (Icc 1 Y).filter (fun k ↦ k % q = r % q),
              ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)) := by
        have hfib : (Icc 1 Y).filter (fun k ↦ Nat.Coprime k q) =
            ((range q).filter (fun r ↦ Nat.Coprime r q)).biUnion
              (fun r ↦ (Icc 1 Y).filter (fun k ↦ k % q = r % q)) := by
          ext k; simp only [mem_filter, mem_biUnion, mem_range]
          constructor
          · rintro ⟨hk, hcop⟩
            refine ⟨k % q, ⟨Nat.mod_lt k hq, ?_⟩, hk, by rw [Nat.mod_mod]⟩
            rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact hcop
          · rintro ⟨r, ⟨hr, hrcop⟩, hk, hmod⟩
            refine ⟨hk, ?_⟩; rw [Nat.mod_eq_of_lt hr] at hmod
            rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod]; exact hrcop
        rw [hfib, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [mem_filter, mem_range] at hr; rw [Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [mem_filter] at hk; rw [hg_per k, hk.2, Nat.mod_eq_of_lt hr.1, mul_comm]
        · intro r₁ hr₁ r₂ hr₂ hne
          change Disjoint _ _; rw [Finset.disjoint_left]; intro k hk₁ hk₂
          rw [mem_filter] at hk₁ hk₂; rw [Finset.mem_coe, mem_filter, mem_range] at hr₁ hr₂
          rw [Nat.mod_eq_of_lt hr₁.1] at hk₁; rw [Nat.mod_eq_of_lt hr₂.1] at hk₂
          exact hne (by omega)
      have htot_split : ∑ k ∈ Icc 1 Y, (ArithmeticFunction.vonMangoldt k : ℂ) * g k =
          (∑ k ∈ (Icc 1 Y).filter (fun k ↦ Nat.Coprime k q),
            (ArithmeticFunction.vonMangoldt k : ℂ) * g k) +
          (∑ k ∈ (Icc 1 Y).filter (fun k ↦ ¬ Nat.Coprime k q),
            (ArithmeticFunction.vonMangoldt k : ℂ) * g k) :=
        (Finset.sum_filter_add_sum_filter_not (Icc 1 Y) (fun k ↦ Nat.Coprime k q) _).symm
      rw [Finset.sum_sub_distrib, htot_split, hcop_part, hS_sum]
      have hsub_sum : (∑ r ∈ (range q).filter (fun r ↦ Nat.Coprime r q),
            g r * ((∑ k ∈ (Icc 1 Y).filter (fun k ↦ k % q = r % q),
              ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)) -
          (∑ r ∈ (range q).filter (fun r ↦ Nat.Coprime r q),
            g r * (((Y : ℝ) / q.totient : ℝ) : ℂ)) =
          ∑ r ∈ (range q).filter (fun r ↦ Nat.Coprime r q),
            g r * (((∑ k ∈ (Icc 1 Y).filter (fun k ↦ k % q = r % q),
              ArithmeticFunction.vonMangoldt k : ℝ) - (Y : ℝ) / q.totient : ℝ) : ℂ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by push_cast; ring
      rw [← hsub_sum]; ring
    rw [hsplit_cop]
    -- Check q ≤ (log Y)^A' for Siegel–Walfisz (since L ≥ 4 ⇒ L/2 ≥ 2)
    have hq_le_Y : (q : ℝ) ≤ (Real.log (Y : ℝ)) ^ A' := by
      have h2A : L ^ A ≤ (Real.log (Y : ℝ)) ^ (2 * A) := by
        calc L ^ A = (2 * (L / 2)) ^ A := by ring_nf
          _ = (2 : ℝ) ^ A * (L / 2) ^ A := Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ (L / 2) ^ A * (L / 2) ^ A :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by norm_num) (by linarith) hA.le)
                (by positivity)
          _ = (L / 2) ^ (2 * A) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
          _ ≤ (Real.log (Y : ℝ)) ^ (2 * A) :=
              Real.rpow_le_rpow (by positivity) hlogY_ge (by positivity)
      exact hq_le.trans (h2A.trans (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (le_trans (by linarith : 2 * A ≤ 2 * A + B + 2) (le_max_right _ _))))
    -- Bound the Siegel–Walfisz sum over coprime r
    have hsw_bd : ‖∑ r ∈ (range q).filter (fun r ↦ Nat.Coprime r q),
          g r * (((∑ k ∈ (Icc 1 Y).filter (fun k ↦ k % q = r % q),
            ArithmeticFunction.vonMangoldt k : ℝ) - (Y : ℝ) / q.totient : ℝ) : ℂ)‖ ≤
        C_sw * (2 : ℝ) ^ A' * (N : ℝ) * L ^ (-B) := by
      have hterm_sw : ∀ r ∈ (range q).filter (fun r ↦ Nat.Coprime r q),
          ‖g r * (((∑ k ∈ (Icc 1 Y).filter (fun k ↦ k % q = r % q),
            ArithmeticFunction.vonMangoldt k : ℝ) - (Y : ℝ) / q.totient : ℝ) : ℂ)‖ ≤
          C_sw * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A' := fun r hr ↦ by
        rw [mem_filter] at hr
        rw [norm_mul, CircleMethod.norm_stdExp, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact hSW Y q r hY_ge3 hq hq_le_Y hr.2
      have hcard_le_q : (#((range q).filter (fun r ↦ Nat.Coprime r q)) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast ((Finset.card_filter_le _ _).trans (by simp))
      have hlogY_pow : (L / 2) ^ A' ≤ (Real.log (Y : ℝ)) ^ A' :=
        Real.rpow_le_rpow (by positivity) hlogY_ge hA'_pos.le
      calc _ ≤ ∑ r ∈ (range q).filter (fun r ↦ Nat.Coprime r q),
                C_sw * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A' :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_sw)
        _ = (#((range q).filter (fun r ↦ Nat.Coprime r q)) : ℝ) *
              (C_sw * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A') := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (q : ℝ) * (C_sw * (N : ℝ) / (L / 2) ^ A') := by
              have hYN_R : (Y : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hYN
              have hdiv : C_sw * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A' ≤
                  C_sw * (N : ℝ) / (L / 2) ^ A' :=
                div_le_div₀ (by positivity) (by gcongr) (by positivity) hlogY_pow
              exact mul_le_mul hcard_le_q hdiv (by positivity) (Nat.cast_nonneg q)
        _ ≤ L ^ A * (C_sw * (N : ℝ) / (L / 2) ^ A') :=
              mul_le_mul_of_nonneg_right hq_le (by positivity)
        _ = C_sw * (2 : ℝ) ^ A' * (N : ℝ) * (L ^ A * L ^ (-A')) := by
              rw [div_eq_mul_inv (L : ℝ) 2, Real.mul_rpow hlogN_pos.le (by norm_num),
                Real.inv_rpow (by norm_num), Real.rpow_neg hlogN_pos.le]
              field_simp [show (2 : ℝ) ^ A' ≠ 0 by positivity, show L ^ A' ≠ 0 by positivity]
        _ = C_sw * (2 : ℝ) ^ A' * (N : ℝ) * L ^ (A - A') := by
              rw [← Real.rpow_add hlogN_pos, sub_eq_add_neg]
        _ ≤ C_sw * (2 : ℝ) ^ A' * (N : ℝ) * L ^ (-B) := by
              have hA'_ge : A + B + 2 ≤ A' := le_max_left _ _
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)) (by positivity)
    -- Bound the non-coprime sum by 8 * N * L^(-B)
    have hncop_bd : ‖∑ k ∈ (Icc 1 Y).filter (fun k ↦ ¬ Nat.Coprime k q),
          (ArithmeticFunction.vonMangoldt k : ℂ) * g k‖ ≤ 8 * (N : ℝ) * L ^ (-B) := by
      have h1 : ‖∑ k ∈ (Icc 1 Y).filter (fun k ↦ ¬ Nat.Coprime k q),
            (ArithmeticFunction.vonMangoldt k : ℂ) * g k‖ ≤
          2 * (q : ℝ) * (1 + Real.log (Y : ℝ)) ^ 2 := by
        calc _ ≤ ∑ k ∈ (Icc 1 Y).filter (fun k ↦ ¬ Nat.Coprime k q),
                  ArithmeticFunction.vonMangoldt k :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
                  rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real,
                    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg])
          _ ≤ 2 * (q : ℝ) * (1 + Real.log (Y : ℝ)) ^ 2 :=
                sum_Icc_vonMangoldt_not_coprime_le hY1 hq
      have hlogY_le : 1 + Real.log (Y : ℝ) ≤ 2 * L := by
        have := Real.log_le_log hYp (Nat.cast_le.mpr hYN); linarith
      have h2 : 2 * (q : ℝ) * (1 + Real.log (Y : ℝ)) ^ 2 ≤ 8 * L ^ (A + 2) := by
        calc 2 * (q : ℝ) * (1 + Real.log (Y : ℝ)) ^ 2
            ≤ 2 * L ^ A * (2 * L) ^ 2 := mul_le_mul (by linarith)
                (pow_le_pow_left₀ (by positivity) hlogY_le 2) (by positivity) (by positivity)
          _ = 8 * (L ^ A * L ^ (2 : ℝ)) := by rw [mul_pow, ← Real.rpow_natCast]; norm_num; ring
          _ = 8 * L ^ (A + 2) := by rw [← Real.rpow_add hlogN_pos]
      have h3 : L ^ (A + 2) ≤ (N : ℝ) * L ^ (-B) := by
        rw [Real.rpow_neg hlogN_pos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
          ← Real.rpow_add hlogN_pos]
        exact ((Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)).trans hL_dom).trans
          ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
            (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
      calc _ ≤ 8 * L ^ (A + 2) := h1.trans h2
        _ ≤ 8 * ((N : ℝ) * L ^ (-B)) := mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ = 8 * (N : ℝ) * L ^ (-B) := by ring
    calc _ ≤ C_sw * (2 : ℝ) ^ A' * (N : ℝ) * L ^ (-B) + 8 * (N : ℝ) * L ^ (-B) :=
          (norm_add_le _ _).trans (add_le_add hsw_bd hncop_bd)
      _ ≤ (C_sw * (2 : ℝ) ^ A' + 10) * (N : ℝ) * L ^ (-B) := by
          have hnn : 0 ≤ (N : ℝ) * L ^ (-B) := by positivity
          linarith
  have hdecomp : vonMangoldtPolyExpSum d N (fun j ↦ (a j : ℝ) / q + β j) -
      (N : ℂ) * S * polyOscInt d (N : ℝ) β =
      (∑ n ∈ Icc 1 N, ψ n * ((ArithmeticFunction.vonMangoldt n : ℂ) * g n - S)) +
        S * ((∑ n ∈ Icc 1 N, ψ n) - (N : ℂ) * polyOscInt d (N : ℝ) β) := by
    have hmul_sum : vonMangoldtPolyExpSum d N (fun j ↦ (a j : ℝ) / q + β j) =
        ∑ n ∈ Icc 1 N, ψ n * ((ArithmeticFunction.vonMangoldt n : ℂ) * g n) := by
      rw [vonMangoldtPolyExpSum_def]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [ψ, g]; rw [mul_left_comm, ← CircleMethod.stdExp_add, ← Finset.sum_add_distrib]
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul_sum, mul_sub, Finset.mul_sum, ← add_sub_assoc, ← Finset.sum_add_distrib]
    have hsum_eq : ∑ n ∈ Icc 1 N,
          (ψ n * ((ArithmeticFunction.vonMangoldt n : ℂ) * g n - S) + S * ψ n) =
        ∑ n ∈ Icc 1 N, ψ n * ((ArithmeticFunction.vonMangoldt n : ℂ) * g n) :=
      Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hsum_eq]; ring
  rw [hdecomp]
  have habel := abel_smooth_phase_le (by omega : 1 ≤ N) ψ
    (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ) * g k - S) (CircleMethod.norm_stdExp _).le hpart
  have hvar := sum_norm_diff_stdExp_poly_le (by omega : 1 ≤ N) (univ : Finset (Fin d)) β
  have hvar1 : 1 + ∑ n ∈ Icc 1 (N - 1), ‖ψ (n + 1) - ψ n‖ ≤ (2 * Real.pi + 1) * (1 + V) := by
    dsimp [ψ, V]; linarith [Real.pi_pos]
  have hterm1 : ‖∑ n ∈ Icc 1 N, ψ n * ((ArithmeticFunction.vonMangoldt n : ℂ) * g n - S)‖ ≤
      (2 * Real.pi + 1) * (C_sw * (2 : ℝ) ^ A' + 10) * (N : ℝ) * (1 + V) * L ^ (-B) := by
    calc _ ≤ (1 + ∑ n ∈ Icc 1 (N - 1), ‖ψ (n + 1) - ψ n‖) *
              ((C_sw * (2 : ℝ) ^ A' + 10) * (N : ℝ) * L ^ (-B)) := habel
      _ ≤ ((2 * Real.pi + 1) * (1 + V)) * ((C_sw * (2 : ℝ) ^ A' + 10) * (N : ℝ) * L ^ (-B)) :=
            mul_le_mul_of_nonneg_right hvar1 (by positivity)
      _ = (2 * Real.pi + 1) * (C_sw * (2 : ℝ) ^ A' + 10) * (N : ℝ) * (1 + V) * L ^ (-B) := by ring
  have hterm2 : ‖S * ((∑ n ∈ Icc 1 N, ψ n) - (N : ℂ) * polyOscInt d (N : ℝ) β)‖ ≤
      (2 * Real.pi + 1) * 2 * (N : ℝ) * (1 + V) * L ^ (-B) := by
    have hosc := norm_sum_stdExp_polyPhase_sub_oscInt_le (by omega : 1 ≤ N) β
    have h1_le_NL : (1 : ℝ) ≤ (N : ℝ) * L ^ (-B) := by
      rw [Real.rpow_neg hlogN_pos.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact ((Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)).trans hL_dom).trans
        ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
          (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
    rw [norm_mul]
    calc ‖S‖ * ‖(∑ n ∈ Icc 1 N, ψ n) - (N : ℂ) * polyOscInt d (N : ℝ) β‖
        ≤ 1 * (1 + 2 * Real.pi * V) := mul_le_mul hS_le1 hosc (norm_nonneg _) zero_le_one
      _ ≤ (2 * Real.pi + 1) * (1 + V) * 1 := by have := Real.pi_pos; nlinarith
      _ ≤ (2 * Real.pi + 1) * (1 + V) * ((N : ℝ) * L ^ (-B)) :=
          mul_le_mul_of_nonneg_left h1_le_NL (by positivity)
      _ ≤ (2 * Real.pi + 1) * 2 * (N : ℝ) * (1 + V) * L ^ (-B) := by
          have hnn : 0 ≤ (2 * Real.pi + 1) * (1 + V) * ((N : ℝ) * L ^ (-B)) := by positivity
          linarith
  calc _ ≤ (2 * Real.pi + 1) * (C_sw * (2 : ℝ) ^ A' + 10) * (N : ℝ) * (1 + V) * L ^ (-B) +
            (2 * Real.pi + 1) * 2 * (N : ℝ) * (1 + V) * L ^ (-B) :=
          (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    _ = C_main * (N : ℝ) * (1 + V) * L ^ (-B) := by dsimp [C_main]; ring
    _ ≤ C_big * (N : ℝ) * (1 + V) * L ^ (-B) := by gcongr; exact le_max_left _ _

end MeasureTheory.WeylPrimeArcs

end
