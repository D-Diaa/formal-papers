module

public import PaperLib.Dynamics.NilfactorGowers.LatticeTransference
public import PaperLib.Dynamics.NilfactorGowers.VariationalTransfer

import PaperLib.Dynamics.NilfactorGowers.PrimePowerError
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.PrimeCounting

/-!
# Reduction from Prime Averages to von Mangoldt Averages

This module proves that for any `1 < p < ∞`, `2 ≤ r`, and `d ≥ 1`, an `ℓ^p(ℤ^d)` $r$-variation
bound for the von Mangoldt polynomial lattice average `vonMangoldtLatticeAvg`, together with a
Prime Number Theorem error bound of the form `|ψ(N) - N| ≤ C * N / (log N)^2`, implies the
corresponding `ℓ^p(ℤ^d)` $r$-variation bound for `primeLatticeAvg` on `{N | 2 ≤ N}`.

## Main declarations

* `MeasureTheory.PrimeReduction.eLpNorm_rVariation_primeLatticeAvg_le_of_vonMangoldt`:
  reduces the `ℓ^p(ℤ^d)` $r$-variation inequality for `primeLatticeAvg` to `vonMangoldtLatticeAvg`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory.VariationalTransfer MeasureTheory.LatticeTransference

namespace MeasureTheory.PrimeReduction

/-! ### 3. Exact Finite Abel Summation and Smooth Weight Estimates -/

private lemma invLog_pos_of_ge_two {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < n))

private noncomputable def invLogDiff (k : ℕ) : ℝ :=
  (Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹

private lemma invLogDiff_nonneg {k : ℕ} (hk : 2 ≤ k) : 0 ≤ invLogDiff k := by
  unfold invLogDiff
  have h1 := invLog_pos_of_ge_two hk
  have hle : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ k)
  exact sub_nonneg.mpr (inv_anti₀ h1 hle)

private lemma invLogDiff_le {k : ℕ} (hk : 2 ≤ k) :
    invLogDiff k ≤ 1 / ((k : ℝ) * Real.log (k : ℝ) ^ 2) := by
  unfold invLogDiff
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogk : 0 < Real.log (k : ℝ) := invLog_pos_of_ge_two hk
  have hlogk1 : 0 < Real.log ((k + 1 : ℕ) : ℝ) := invLog_pos_of_ge_two (by omega)
  have hdiff : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
    rw [← Real.log_div (Nat.cast_ne_zero.mpr (by omega)) hkpos.ne']
    have hdiv : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
      push_cast; field_simp [hkpos.ne']
    rw [hdiv]
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (k : ℝ))]
  have hprod : Real.log (k : ℝ) ^ 2 ≤ Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log hkpos (by exact_mod_cast Nat.le_succ k)) hlogk.le
  have heq : (Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹ =
      (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) /
        (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
    field_simp [hlogk.ne', hlogk1.ne']
  rw [heq]
  calc (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) /
          (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))
      ≤ (1 / (k : ℝ)) / (Real.log (k : ℝ) ^ 2) :=
        div_le_div₀ (by positivity) hdiff (pow_pos hlogk 2) hprod
    _ = 1 / ((k : ℝ) * Real.log (k : ℝ) ^ 2) := by ring

private noncomputable def abelErr (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (N - 1), (k : ℝ) * invLogDiff k

private noncomputable def abelMain (N : ℕ) : ℝ :=
  (N : ℝ) / Real.log (N : ℝ) + abelErr N

private lemma abelErr_nonneg (N : ℕ) : 0 ≤ abelErr N :=
  Finset.sum_nonneg fun k hk ↦
    mul_nonneg (Nat.cast_nonneg k) (invLogDiff_nonneg (Finset.mem_Icc.mp hk).1)

private lemma abelMain_ge_div_log {N : ℕ} (_hN : 2 ≤ N) :
    (N : ℝ) / Real.log (N : ℝ) ≤ abelMain N := by
  unfold abelMain; linarith [abelErr_nonneg N]

private lemma abelMain_pos {N : ℕ} (hN : 2 ≤ N) : 0 < abelMain N := by
  have h1 : 0 < (N : ℝ) / Real.log (N : ℝ) :=
    div_pos (Nat.cast_pos.mpr (by omega)) (invLog_pos_of_ge_two hN)
  linarith [abelMain_ge_div_log hN]

private lemma abelErr_succ_sub {N : ℕ} (hN : 2 ≤ N) :
    abelErr (N + 1) - abelErr N = (N : ℝ) * invLogDiff N := by
  unfold abelErr
  have h1 : N + 1 - 1 = N := by omega
  have hIcc : Finset.Icc 2 N = insert N (Finset.Icc 2 (N - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, hIcc, Finset.sum_insert (by simp; omega)]
  ring

private lemma abelMain_succ_sub {N : ℕ} (hN : 2 ≤ N) :
    abelMain (N + 1) - abelMain N = (Real.log ((N + 1 : ℕ) : ℝ))⁻¹ := by
  have hlogN := (invLog_pos_of_ge_two hN).ne'
  have hlogN1 := (invLog_pos_of_ge_two (by omega : 2 ≤ N + 1)).ne'
  calc abelMain (N + 1) - abelMain N
      = ((N + 1 : ℕ) : ℝ) / Real.log ((N + 1 : ℕ) : ℝ) - (N : ℝ) / Real.log (N : ℝ) +
          (abelErr (N + 1) - abelErr N) := by unfold abelMain; ring
    _ = ((N + 1 : ℕ) : ℝ) / Real.log ((N + 1 : ℕ) : ℝ) - (N : ℝ) / Real.log (N : ℝ) +
          (N : ℝ) * ((Real.log (N : ℝ))⁻¹ - (Real.log ((N + 1 : ℕ) : ℝ))⁻¹) := by
          rw [abelErr_succ_sub hN, invLogDiff]
    _ = (Real.log ((N + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast; field_simp [hlogN, hlogN1]; ring

private lemma abel_prime_sum (a : ℕ → ℂ) : ∀ N : ℕ, 2 ≤ N →
    ∑ q ∈ (Finset.Icc 2 N).filter Nat.Prime, a q =
      ((Real.log (N : ℝ))⁻¹ : ℂ) *
          (∑ q ∈ (Finset.Icc 2 N).filter Nat.Prime, (Real.log (q : ℝ) : ℂ) * a q) +
        ∑ k ∈ Finset.Icc 2 (N - 1), (invLogDiff k : ℂ) *
          (∑ q ∈ (Finset.Icc 2 k).filter Nat.Prime, (Real.log (q : ℝ) : ℂ) * a q) := by
  classical
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    have hfilt : (Finset.Icc 2 2).filter Nat.Prime = {2} := by decide
    have hemp : Finset.Icc 2 (2 - 1) = ∅ := by decide
    have hlog2 : (Real.log (2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
    rw [hfilt, hemp, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_empty, add_zero,
      Nat.cast_ofNat, ← mul_assoc, inv_mul_cancel₀ hlog2, one_mul]
  | succ N hN ih =>
    have hIcc_N : Finset.Icc 2 (N + 1) = insert (N + 1) (Finset.Icc 2 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc_k : Finset.Icc 2 (N + 1 - 1) = insert N (Finset.Icc 2 (N - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_k, Finset.sum_insert (by simp; omega)]
    set S : ℕ → ℂ := fun M ↦
      ∑ q ∈ (Finset.Icc 2 M).filter Nat.Prime, (Real.log (q : ℝ) : ℂ) * a q
    have hS_step : S (N + 1) = S N +
        if Nat.Prime (N + 1) then (Real.log ((N + 1 : ℕ) : ℝ) : ℂ) * a (N + 1) else 0 := by
      simp only [S, hIcc_N, Finset.filter_insert]
      split_ifs with hp
      · rw [Finset.sum_insert (by simp), add_comm]
      · simp
    have hLHS_step : ∑ q ∈ (Finset.Icc 2 (N + 1)).filter Nat.Prime, a q =
        (∑ q ∈ (Finset.Icc 2 N).filter Nat.Prime, a q) +
          if Nat.Prime (N + 1) then a (N + 1) else 0 := by
      rw [hIcc_N, Finset.filter_insert]
      split_ifs with hp
      · rw [Finset.sum_insert (by simp), add_comm]
      · simp
    rw [hLHS_step, ih]
    change (((Real.log (N : ℝ))⁻¹ : ℂ) * S N +
        ∑ k ∈ Finset.Icc 2 (N - 1), (invLogDiff k : ℂ) * S k) +
        (if Nat.Prime (N + 1) then a (N + 1) else 0) =
      ((Real.log ((N + 1 : ℕ) : ℝ))⁻¹ : ℂ) * S (N + 1) +
        ((invLogDiff N : ℂ) * S N +
          ∑ k ∈ Finset.Icc 2 (N - 1), (invLogDiff k : ℂ) * S k)
    rw [hS_step]
    have hinv : (invLogDiff N : ℂ) =
        ((Real.log (N : ℝ))⁻¹ : ℂ) - ((Real.log ((N + 1 : ℕ) : ℝ))⁻¹ : ℂ) := by
      simp [invLogDiff]
    rw [hinv]
    have hterm : ((Real.log ((N + 1 : ℕ) : ℝ))⁻¹ : ℂ) *
        (if Nat.Prime (N + 1) then (Real.log ((N + 1 : ℕ) : ℝ) : ℂ) * a (N + 1) else 0) =
        if Nat.Prime (N + 1) then a (N + 1) else 0 := by
      have hlog1 : (Real.log ((N + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (invLog_pos_of_ge_two (by omega)).ne'
      split_ifs
      · rw [← mul_assoc, inv_mul_cancel₀ hlog1, one_mul]
      · simp
    calc (((Real.log (N : ℝ))⁻¹ : ℂ) * S N +
            ∑ k ∈ Finset.Icc 2 (N - 1), (invLogDiff k : ℂ) * S k) +
            (if Nat.Prime (N + 1) then a (N + 1) else 0)
        = ((Real.log ((N + 1 : ℕ) : ℝ))⁻¹ : ℂ) * S N +
            (if Nat.Prime (N + 1) then a (N + 1) else 0) +
            ((((Real.log (N : ℝ))⁻¹ : ℂ) - ((Real.log ((N + 1 : ℕ) : ℝ))⁻¹ : ℂ)) * S N +
              ∑ k ∈ Finset.Icc 2 (N - 1), (invLogDiff k : ℂ) * S k) := by ring
      _ = _ := by rw [← hterm]; ring

private noncomputable def thetaSum (N : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (q : ℝ)

private lemma primeCounting_eq_card_filter (N : ℕ) :
    Nat.primeCounting N = ((Finset.Icc 2 N).filter Nat.Prime).card := by
  classical
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  exact ⟨fun ⟨hn, hp⟩ ↦ ⟨⟨hp.two_le, by omega⟩, hp⟩,
    fun ⟨⟨_, hn⟩, hp⟩ ↦ ⟨by omega, hp⟩⟩

private lemma primeCounting_sub_abelMain {N : ℕ} (hN : 2 ≤ N) :
    (Nat.primeCounting N : ℝ) - abelMain N =
      (thetaSum N - (N : ℝ)) / Real.log (N : ℝ) +
        ∑ k ∈ Finset.Icc 2 (N - 1), (thetaSum k - (k : ℝ)) * invLogDiff k := by
  have hC := abel_prime_sum (fun _ ↦ (1 : ℂ)) N hN
  have hLHS : ∑ _q ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℂ) =
      ((Nat.primeCounting N : ℝ) : ℂ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, primeCounting_eq_card_filter,
      Complex.ofReal_natCast]
  have hRHS : ((Real.log (N : ℝ))⁻¹ : ℂ) *
        (∑ q ∈ (Finset.Icc 2 N).filter Nat.Prime, (Real.log (q : ℝ) : ℂ) * 1) +
      ∑ k ∈ Finset.Icc 2 (N - 1), (invLogDiff k : ℂ) *
        (∑ q ∈ (Finset.Icc 2 k).filter Nat.Prime, (Real.log (q : ℝ) : ℂ) * 1) =
      (((Real.log (N : ℝ))⁻¹ * thetaSum N +
        ∑ k ∈ Finset.Icc 2 (N - 1), invLogDiff k * thetaSum k : ℝ) : ℂ) := by
    simp only [thetaSum, mul_one, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum,
      Complex.ofReal_inv]
  have hRe' : (Nat.primeCounting N : ℝ) =
      (Real.log (N : ℝ))⁻¹ * thetaSum N +
        ∑ k ∈ Finset.Icc 2 (N - 1), invLogDiff k * thetaSum k :=
    Complex.ofReal_injective (by rw [← hLHS, hC, hRHS])
  rw [hRe', abelMain, abelErr]
  calc (Real.log (N : ℝ))⁻¹ * thetaSum N +
          ∑ k ∈ Finset.Icc 2 (N - 1), invLogDiff k * thetaSum k -
          ((N : ℝ) / Real.log (N : ℝ) + ∑ k ∈ Finset.Icc 2 (N - 1), (k : ℝ) * invLogDiff k)
      = ((Real.log (N : ℝ))⁻¹ * thetaSum N - (N : ℝ) / Real.log (N : ℝ)) +
          ∑ k ∈ Finset.Icc 2 (N - 1), (invLogDiff k * thetaSum k - (k : ℝ) * invLogDiff k) := by
          rw [Finset.sum_sub_distrib]; ring
    _ = (thetaSum N - (N : ℝ)) / Real.log (N : ℝ) +
          ∑ k ∈ Finset.Icc 2 (N - 1), (thetaSum k - (k : ℝ)) * invLogDiff k := by
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma exists_abelErr_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → abelErr N ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := sum_inv_log_pow_le 2 (by norm_num)
  refine ⟨C, hCpos, fun N hN ↦ ?_⟩
  calc abelErr N
      ≤ ∑ k ∈ Finset.Icc 2 (N - 1), (Real.log (k : ℝ))⁻¹ ^ 2 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        calc (k : ℝ) * invLogDiff k
            ≤ (k : ℝ) * (1 / ((k : ℝ) * Real.log (k : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left (invLogDiff_le hk2) hkpos.le
          _ = (Real.log (k : ℝ))⁻¹ ^ 2 := by rw [inv_pow]; field_simp [hkpos.ne']
    _ ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ 2 := hC N hN

private lemma exists_abelErr_step_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (abelErr (N + 1) - abelErr N) / abelMain (N + 1) +
        abelErr N * (abelMain (N + 1) - abelMain N) / (abelMain N * abelMain (N + 1)) ≤
      C / ((N : ℝ) * Real.log (N : ℝ)) := by
  obtain ⟨C₂, hC₂pos, hC₂⟩ := exists_abelErr_le
  refine ⟨2 + C₂, by positivity, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN : 0 < Real.log (N : ℝ) := invLog_pos_of_ge_two hN
  have hlogN1 : 0 < Real.log ((N + 1 : ℕ) : ℝ) := invLog_pos_of_ge_two (by omega)
  have hlog_rat : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hle : ((N + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : N + 1 ≤ N * N := by nlinarith
      rw [sq]; exact_mod_cast this
    calc Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log hN1pos hle
      _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
  have hW1 : (N : ℝ) / Real.log ((N + 1 : ℕ) : ℝ) ≤ abelMain (N + 1) := by
    calc (N : ℝ) / Real.log ((N + 1 : ℕ) : ℝ)
        ≤ ((N + 1 : ℕ) : ℝ) / Real.log ((N + 1 : ℕ) : ℝ) := by
          gcongr; exact_mod_cast Nat.le_succ N
      _ ≤ abelMain (N + 1) := abelMain_ge_div_log (by omega)
  have hWN : (N : ℝ) / Real.log (N : ℝ) ≤ abelMain N := abelMain_ge_div_log hN
  have hterm1 : (abelErr (N + 1) - abelErr N) / abelMain (N + 1) ≤
      2 / ((N : ℝ) * Real.log (N : ℝ)) := by
    rw [abelErr_succ_sub hN]
    have hnum : (N : ℝ) * invLogDiff N ≤ 1 / Real.log (N : ℝ) ^ 2 := by
      calc (N : ℝ) * invLogDiff N ≤ (N : ℝ) * (1 / ((N : ℝ) * Real.log (N : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (invLogDiff_le hN) hNpos.le
        _ = 1 / Real.log (N : ℝ) ^ 2 := by field_simp [hNpos.ne']
    calc ((N : ℝ) * invLogDiff N) / abelMain (N + 1)
        ≤ (1 / Real.log (N : ℝ) ^ 2) / ((N : ℝ) / Real.log ((N + 1 : ℕ) : ℝ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hW1
      _ = Real.log ((N + 1 : ℕ) : ℝ) / ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
          field_simp [hNpos.ne', hlogN.ne', hlogN1.ne']
      _ ≤ (2 * Real.log (N : ℝ)) / ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by gcongr
      _ = 2 / ((N : ℝ) * Real.log (N : ℝ)) := by field_simp [hNpos.ne', hlogN.ne']
  have hterm2 : abelErr N * (abelMain (N + 1) - abelMain N) / (abelMain N * abelMain (N + 1)) ≤
      C₂ / ((N : ℝ) * Real.log (N : ℝ)) := by
    rw [abelMain_succ_sub hN]
    have hrat : abelErr N / abelMain N ≤ C₂ / Real.log (N : ℝ) := by
      calc abelErr N / abelMain N
          ≤ (C₂ * (N : ℝ) / Real.log (N : ℝ) ^ 2) / ((N : ℝ) / Real.log (N : ℝ)) :=
            div_le_div₀ (by positivity) (hC₂ N hN) (by positivity) hWN
        _ = C₂ / Real.log (N : ℝ) := by field_simp [hNpos.ne', hlogN.ne']
    have h2nd : (Real.log ((N + 1 : ℕ) : ℝ))⁻¹ / abelMain (N + 1) ≤ 1 / (N : ℝ) := by
      calc (Real.log ((N + 1 : ℕ) : ℝ))⁻¹ / abelMain (N + 1)
          ≤ (Real.log ((N + 1 : ℕ) : ℝ))⁻¹ / ((N : ℝ) / Real.log ((N + 1 : ℕ) : ℝ)) :=
            div_le_div₀ (by positivity) le_rfl (by positivity) hW1
        _ = 1 / (N : ℝ) := by field_simp [hNpos.ne', hlogN1.ne']
    calc abelErr N * (Real.log ((N + 1 : ℕ) : ℝ))⁻¹ / (abelMain N * abelMain (N + 1))
        = (abelErr N / abelMain N) * ((Real.log ((N + 1 : ℕ) : ℝ))⁻¹ / abelMain (N + 1)) := by
          ring
      _ ≤ (C₂ / Real.log (N : ℝ)) * (1 / (N : ℝ)) :=
          mul_le_mul hrat h2nd
            (div_nonneg (inv_nonneg.mpr hlogN1.le) (abelMain_pos (by omega)).le)
            (div_nonneg hC₂pos.le (invLog_pos_of_ge_two hN).le)
      _ = C₂ / ((N : ℝ) * Real.log (N : ℝ)) := by ring
  calc _ ≤ 2 / ((N : ℝ) * Real.log (N : ℝ)) + C₂ / ((N : ℝ) * Real.log (N : ℝ)) :=
        add_le_add hterm1 hterm2
    _ = (2 + C₂) / ((N : ℝ) * Real.log (N : ℝ)) := by ring

private lemma sum_Ico_inv_mul_log_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ N ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), 1 / ((N : ℝ) * Real.log (N : ℝ)) ≤
      (Real.log 2)⁻¹ / (k : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hterm : ∀ N ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
      1 / ((N : ℝ) * Real.log (N : ℝ)) ≤ 1 / (((2 ^ k : ℕ) : ℝ) * ((k : ℝ) * Real.log 2)) := by
    intro N hN
    have hge : 2 ^ k ≤ N := (Finset.mem_Ico.mp hN).1
    have hlog_ge : (k : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      calc (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := (Real.log_pow 2 k).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hge)
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul (by exact_mod_cast hge) hlog_ge (by positivity) (Nat.cast_nonneg N))
  have hcard : ((Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ)).card : ℝ) = ((2 ^ k : ℕ) : ℝ) := by
    rw [Nat.card_Ico, show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by rw [pow_succ]; omega]
  calc ∑ N ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), 1 / ((N : ℝ) * Real.log (N : ℝ))
      ≤ ∑ _N ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
          1 / (((2 ^ k : ℕ) : ℝ) * ((k : ℝ) * Real.log 2)) := Finset.sum_le_sum hterm
    _ = ((2 ^ k : ℕ) : ℝ) * (1 / (((2 ^ k : ℕ) : ℝ) * ((k : ℝ) * Real.log 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ = (Real.log 2)⁻¹ / (k : ℝ) := by field_simp [h2k_pos.ne', hkpos.ne', hlog2.ne']

/-! ### 4. Dyadic $V^2$ Bounds for `ratioSeq`, `alphaSeq`, and `tailAvg` -/

private noncomputable def ratioSeq (N : ℕ) : ℂ :=
  ((abelMain N / (Nat.primeCounting N : ℝ) : ℝ) : ℂ)

private noncomputable def alphaSeq (N : ℕ) : ℂ :=
  ((((N : ℝ) / Real.log (N : ℝ)) / abelMain N : ℝ) : ℂ)

private noncomputable def tailAvg (d N : ℕ) (g : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) : ℂ :=
  ((abelMain N : ℂ)⁻¹) * ∑ k ∈ Finset.Icc 2 (N - 1),
    (((k : ℝ) * invLogDiff k : ℝ) : ℂ) * primeLogLatticeAvg d k g m

private lemma exists_primeCounting_ratio_bounds
    (hPNT : ∃ C_pnt : ℝ, 0 < C_pnt ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n - (N : ℝ)| ≤
        C_pnt * (N : ℝ) / Real.log (N : ℝ) ^ 2) :
    ∃ (c₀ C_r : ℝ), 0 < c₀ ∧ 0 < C_r ∧
      (∀ N : ℕ, 2 ≤ N → c₀ * abelMain N ≤ (Nat.primeCounting N : ℝ)) ∧
      (∀ N : ℕ, 2 ≤ N → (Nat.primeCounting N : ℝ) ≤ (1 + C_r) * abelMain N) ∧
      (∀ N : ℕ, 2 ≤ N → |abelMain N / (Nat.primeCounting N : ℝ) - 1| ≤
        C_r / Real.log (N : ℝ) ^ 2) := by
  obtain ⟨C_pnt, hCpnt_pos, hCpnt⟩ := hPNT
  obtain ⟨C₄, hC₄pos, hC₄⟩ := sum_inv_log_pow_le 4 (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hθ : ∃ C_θ : ℝ, 0 < C_θ ∧ ∀ N : ℕ, 2 ≤ N →
      |thetaSum N - (N : ℝ)| ≤ C_θ * (N : ℝ) / Real.log (N : ℝ) ^ 2 := by
    refine ⟨C_pnt + 4 * 64, by positivity, fun N hN ↦ ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogN : 0 < Real.log (N : ℝ) := invLog_pos_of_ge_two hN
    have hsplit : ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n =
        thetaSum N + ppSum N := by
      classical
      unfold thetaSum
      rw [ppSum_apply]
      have hsub : (Finset.Icc 2 N).filter Nat.Prime = (Finset.Icc 1 N).filter Nat.Prime := by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨⟨h2, hN⟩, hp⟩ ↦ ⟨⟨by omega, hN⟩, hp⟩,
          fun ⟨⟨_, hN⟩, hp⟩ ↦ ⟨⟨hp.two_le, hN⟩, hp⟩⟩
      rw [hsub, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hp : Nat.Prime n
      · simp [ppWeight_apply, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
      · simp [ppWeight_apply, hp]
    have hpp_log : ppSum N ≤ 4 * 64 * (N : ℝ) / Real.log (N : ℝ) ^ 2 := by
      have hlog8 : Real.log (N : ℝ) ≤ 8 * (N : ℝ) ^ (1 / 8 : ℝ) := by
        simpa [one_div, inv_inv] using log_le_inv_mul_rpow (α := (8 : ℝ)⁻¹) (by norm_num) hNpos
      have hsq : Real.log (N : ℝ) ^ 2 ≤ 64 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        calc Real.log (N : ℝ) ^ 2 ≤ (8 * (N : ℝ) ^ (1 / 8 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hlogN.le hlog8 2
          _ = 64 * ((N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) := by ring
          _ = 64 * (N : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
      rw [le_div_iff₀ (pow_pos hlogN 2)]
      calc ppSum N * Real.log (N : ℝ) ^ 2
          ≤ (4 * (N : ℝ) ^ (3 / 4 : ℝ)) * (64 * (N : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul (ppSum_le_four_mul_rpow N (by omega)) hsq (sq_nonneg _) (by positivity)
        _ = 4 * 64 * ((N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = 4 * 64 * (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    have hdiff : thetaSum N - (N : ℝ) =
        (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n - (N : ℝ)) - ppSum N := by linarith
    rw [hdiff]
    calc |(∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n - (N : ℝ)) - ppSum N|
        ≤ |∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n - (N : ℝ)| + |ppSum N| :=
          abs_sub _ _
      _ = |∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n - (N : ℝ)| + ppSum N := by
          rw [abs_of_nonneg (ppSum_nonneg N)]
      _ ≤ C_pnt * (N : ℝ) / Real.log (N : ℝ) ^ 2 +
            4 * 64 * (N : ℝ) / Real.log (N : ℝ) ^ 2 := add_le_add (hCpnt N hN) hpp_log
      _ = (C_pnt + 4 * 64) * (N : ℝ) / Real.log (N : ℝ) ^ 2 := by ring
  obtain ⟨C_θ, hCθ_pos, hCθ⟩ := hθ
  let C_π : ℝ := C_θ + C_θ * C₄ / Real.log 2
  have hCπ_pos : 0 < C_π := by positivity
  have hπ_err : ∀ N : ℕ, 2 ≤ N →
      |(Nat.primeCounting N : ℝ) - abelMain N| ≤ C_π * (N : ℝ) / Real.log (N : ℝ) ^ 3 := by
    intro N hN
    have hlogN : 0 < Real.log (N : ℝ) := invLog_pos_of_ge_two hN
    rw [primeCounting_sub_abelMain hN]
    have h1 : |(thetaSum N - (N : ℝ)) / Real.log (N : ℝ)| ≤
        C_θ * (N : ℝ) / Real.log (N : ℝ) ^ 3 := by
      rw [abs_div, abs_of_pos hlogN]
      calc |thetaSum N - (N : ℝ)| / Real.log (N : ℝ)
          ≤ (C_θ * (N : ℝ) / Real.log (N : ℝ) ^ 2) / Real.log (N : ℝ) :=
            div_le_div_of_nonneg_right (hCθ N hN) hlogN.le
        _ = C_θ * (N : ℝ) / Real.log (N : ℝ) ^ 3 := by ring
    have h2 : |∑ k ∈ Finset.Icc 2 (N - 1), (thetaSum k - (k : ℝ)) * invLogDiff k| ≤
        (C_θ * C₄ / Real.log 2) * (N : ℝ) / Real.log (N : ℝ) ^ 3 := by
      calc |∑ k ∈ Finset.Icc 2 (N - 1), (thetaSum k - (k : ℝ)) * invLogDiff k|
          ≤ ∑ k ∈ Finset.Icc 2 (N - 1), |(thetaSum k - (k : ℝ)) * invLogDiff k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc 2 (N - 1), C_θ * (Real.log (k : ℝ))⁻¹ ^ 4 := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
            rw [abs_mul, abs_of_nonneg (invLogDiff_nonneg hk2)]
            calc |thetaSum k - (k : ℝ)| * invLogDiff k
                ≤ (C_θ * (k : ℝ) / Real.log (k : ℝ) ^ 2) *
                    (1 / ((k : ℝ) * Real.log (k : ℝ) ^ 2)) :=
                  mul_le_mul (hCθ k hk2) (invLogDiff_le hk2)
                    (invLogDiff_nonneg hk2) (by positivity)
              _ = C_θ * (Real.log (k : ℝ))⁻¹ ^ 4 := by
                  rw [inv_pow]; field_simp [hkpos.ne', (invLog_pos_of_ge_two hk2).ne']
        _ = C_θ * ∑ k ∈ Finset.Icc 2 (N - 1), (Real.log (k : ℝ))⁻¹ ^ 4 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ C_θ * (C₄ * (N : ℝ) / Real.log (N : ℝ) ^ 4) := by gcongr; exact hC₄ N hN
        _ ≤ (C_θ * C₄ / Real.log 2) * (N : ℝ) / Real.log (N : ℝ) ^ 3 := by
            have hlog_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
              Real.log_le_log (by norm_num) (by exact_mod_cast hN)
            have hle : (Real.log (N : ℝ))⁻¹ ≤ (Real.log 2)⁻¹ := inv_anti₀ hlog2 hlog_ge
            calc C_θ * (C₄ * (N : ℝ) / Real.log (N : ℝ) ^ 4)
                = (C_θ * C₄ * (N : ℝ) / Real.log (N : ℝ) ^ 3) * (Real.log (N : ℝ))⁻¹ := by ring
              _ ≤ (C_θ * C₄ * (N : ℝ) / Real.log (N : ℝ) ^ 3) * (Real.log 2)⁻¹ := by gcongr
              _ = (C_θ * C₄ / Real.log 2) * (N : ℝ) / Real.log (N : ℝ) ^ 3 := by ring
    calc _ ≤ C_θ * (N : ℝ) / Real.log (N : ℝ) ^ 3 +
            (C_θ * C₄ / Real.log 2) * (N : ℝ) / Real.log (N : ℝ) ^ 3 :=
          (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = C_π * (N : ℝ) / Real.log (N : ℝ) ^ 3 := by dsimp only [C_π]; ring
  have hrel : ∀ N : ℕ, 2 ≤ N →
      |(Nat.primeCounting N : ℝ) - abelMain N| / abelMain N ≤ C_π / Real.log (N : ℝ) ^ 2 := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogN : 0 < Real.log (N : ℝ) := invLog_pos_of_ge_two hN
    calc |(Nat.primeCounting N : ℝ) - abelMain N| / abelMain N
        ≤ (C_π * (N : ℝ) / Real.log (N : ℝ) ^ 3) / ((N : ℝ) / Real.log (N : ℝ)) :=
          div_le_div₀ (by positivity) (hπ_err N hN) (by positivity) (abelMain_ge_div_log hN)
      _ = C_π / Real.log (N : ℝ) ^ 2 := by field_simp [hNpos.ne', hlogN.ne']
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp (Real.sqrt (2 * C_π)))
  let M_fin : ℝ := max 1 (∑ N ∈ Finset.Icc 2 (max N₀ 2), abelMain N)
  have hM_fin_pos : 0 < M_fin := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c₀ : ℝ := min (1 / 2) (M_fin⁻¹)
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (inv_pos.mpr hM_fin_pos)
  have hlower : ∀ N : ℕ, 2 ≤ N → c₀ * abelMain N ≤ (Nat.primeCounting N : ℝ) := fun N hN ↦ by
    by_cases hbig : N₀ ≤ N
    · have hlog_gt : Real.sqrt (2 * C_π) < Real.log (N : ℝ) := by
        rw [← Real.log_exp (Real.sqrt (2 * C_π))]
        exact Real.log_lt_log (Real.exp_pos _) (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hbig))
      have hsq : 2 * C_π ≤ Real.log (N : ℝ) ^ 2 := by
        calc 2 * C_π = Real.sqrt (2 * C_π) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ Real.log (N : ℝ) ^ 2 :=
              sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * C_π)]) hlog_gt.le
      have hhalf : C_π / Real.log (N : ℝ) ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ (pow_pos (invLog_pos_of_ge_two hN) 2)]; linarith
      have habs : |(Nat.primeCounting N : ℝ) - abelMain N| ≤ (1 / 2) * abelMain N := by
        have h1 := (hrel N hN).trans hhalf
        rwa [div_le_iff₀ (abelMain_pos hN)] at h1
      have hge := (abs_sub_le_iff.mp habs).2
      calc c₀ * abelMain N ≤ (1 / 2) * abelMain N :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (abelMain_pos hN).le
        _ ≤ (Nat.primeCounting N : ℝ) := by linarith
    · have hNle : N ≤ max N₀ 2 := le_trans (by omega) (le_max_left _ _)
      have hW_le : abelMain N ≤ M_fin := by
        calc abelMain N ≤ ∑ k ∈ Finset.Icc 2 (max N₀ 2), abelMain k :=
              Finset.single_le_sum (fun k hk ↦ (abelMain_pos (Finset.mem_Icc.mp hk).1).le)
                (Finset.mem_Icc.mpr ⟨hN, hNle⟩)
          _ ≤ M_fin := le_max_right _ _
      have hpi1 : (1 : ℝ) ≤ (Nat.primeCounting N : ℝ) := by
        have h1 : 1 ≤ Nat.primeCounting N := by
          rw [primeCounting_eq_card_filter]
          exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, Nat.prime_two⟩⟩
        exact_mod_cast h1
      calc c₀ * abelMain N ≤ M_fin⁻¹ * M_fin :=
            mul_le_mul (min_le_right _ _) hW_le (abelMain_pos hN).le (inv_nonneg.mpr hM_fin_pos.le)
        _ = 1 := inv_mul_cancel₀ hM_fin_pos.ne'
        _ ≤ (Nat.primeCounting N : ℝ) := hpi1
  let C_r : ℝ := max (C_π / c₀) (C_π / Real.log 2 ^ 2)
  have hCr_pos : 0 < C_r := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨c₀, C_r, hc₀_pos, hCr_pos, hlower, fun N hN ↦ ?_, fun N hN ↦ ?_⟩
  · have h1 := hrel N hN
    have hlog_ge : Real.log 2 ^ 2 ≤ Real.log (N : ℝ) ^ 2 :=
      pow_le_pow_left₀ hlog2.le (Real.log_le_log (by norm_num) (by exact_mod_cast hN)) 2
    have hle : |(Nat.primeCounting N : ℝ) - abelMain N| / abelMain N ≤ C_r := by
      calc _ ≤ C_π / Real.log (N : ℝ) ^ 2 := h1
        _ ≤ C_π / Real.log 2 ^ 2 := div_le_div_of_nonneg_left hCπ_pos.le (pow_pos hlog2 2) hlog_ge
        _ ≤ C_r := le_max_right _ _
    rw [div_le_iff₀ (abelMain_pos hN)] at hle
    linarith [(abs_sub_le_iff.mp hle).1]
  · have hpi_pos : 0 < (Nat.primeCounting N : ℝ) :=
      lt_of_lt_of_le (mul_pos hc₀_pos (abelMain_pos hN)) (hlower N hN)
    have heq : abelMain N / (Nat.primeCounting N : ℝ) - 1 =
        (abelMain N - (Nat.primeCounting N : ℝ)) / (Nat.primeCounting N : ℝ) := by
      field_simp [hpi_pos.ne']
    rw [heq, abs_div, abs_of_pos hpi_pos, abs_sub_comm]
    calc |(Nat.primeCounting N : ℝ) - abelMain N| / (Nat.primeCounting N : ℝ)
        ≤ |(Nat.primeCounting N : ℝ) - abelMain N| / (c₀ * abelMain N) :=
          div_le_div_of_nonneg_left (abs_nonneg _)
            (mul_pos hc₀_pos (abelMain_pos hN)) (hlower N hN)
      _ = c₀⁻¹ * (|(Nat.primeCounting N : ℝ) - abelMain N| / abelMain N) := by ring
      _ ≤ c₀⁻¹ * (C_π / Real.log (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hrel N hN) (inv_nonneg.mpr hc₀_pos.le)
      _ = (C_π / c₀) / Real.log (N : ℝ) ^ 2 := by ring
      _ ≤ C_r / Real.log (N : ℝ) ^ 2 := by gcongr; exact le_max_left _ _

private lemma exists_ratioSeq_bounds
    (hPNT : ∃ C_pnt : ℝ, 0 < C_pnt ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n - (N : ℝ)| ≤
        C_pnt * (N : ℝ) / Real.log (N : ℝ) ^ 2) :
    ∃ C : ℝ, 0 < C ∧
      (∀ N : ℕ, 2 ≤ N → ‖ratioSeq N‖ ≤ C) ∧
      rVariationSeminorm {N : ℕ | 2 ≤ N} 2 ratioSeq ≤ ENNReal.ofReal C := by
  obtain ⟨c₀, C_r, hc₀_pos, hCr_pos, hlo, hhi, herr⟩ := exists_primeCounting_ratio_bounds hPNT
  obtain ⟨C₂, hC₂pos, hC₂⟩ := exists_abelErr_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnorm_le : ∀ N : ℕ, 2 ≤ N → ‖ratioSeq N‖ ≤ c₀⁻¹ := fun N hN ↦ by
    have hWpos := abelMain_pos hN
    have hpipos : 0 < (Nat.primeCounting N : ℝ) :=
      lt_of_lt_of_le (mul_pos hc₀_pos hWpos) (hlo N hN)
    simp only [ratioSeq, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hWpos.le hpipos.le)]
    rw [div_le_iff₀ hpipos]
    calc abelMain N = c₀⁻¹ * (c₀ * abelMain N) := by field_simp [hc₀_pos.ne']
      _ ≤ c₀⁻¹ * (Nat.primeCounting N : ℝ) := by gcongr; exact hlo N hN
  let u : ℕ → ℝ := fun k ↦ if k = 0 then 0 else C_r / ((k : ℝ) * Real.log 2) ^ 2
  let C_hi : ℝ := 1 + C₂ / Real.log 2
  let C_v : ℝ := c₀⁻¹ + c₀⁻¹ * ((1 + C_r) * C_hi * 2 / c₀)
  let v : ℕ → ℝ := fun _ ↦ C_v
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ by dsimp only [u]; split_ifs <;> positivity
  have hv_nn : ∀ k, 0 ≤ v k := fun _ ↦ by positivity
  have hsum_u_base : Summable fun k : ℕ ↦ (C_r / Real.log 2 ^ 2) * ((k : ℝ) ^ 2)⁻¹ :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left _
  have hsum_u : Summable fun k : ℕ ↦ (u k) ^ 2 := by
    have hdom : Summable fun k : ℕ ↦ (C_r / Real.log 2 ^ 2) ^ 2 * ((k : ℝ) ^ 4)⁻¹ :=
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 4)).mul_left _
    refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _) (fun k ↦ ?_) hdom
    dsimp only [u]; split_ifs with hk
    · simp only [zero_pow (by norm_num : 2 ≠ 0)]; positivity
    · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      have heq : (C_r / ((k : ℝ) * Real.log 2) ^ 2) ^ 2 =
          (C_r / Real.log 2 ^ 2) ^ 2 * ((k : ℝ) ^ 4)⁻¹ := by
        field_simp [hk0, hlog2.ne']
      exact heq.le
  have hsum_uv : Summable fun k : ℕ ↦ u k * v k := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hu_nn k) (hv_nn k)) (fun k ↦ ?_)
      (hsum_u_base.mul_right C_v)
    dsimp only [u, v]; split_ifs with hk
    · simp only [zero_mul]; positivity
    · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      have heq : C_r / ((k : ℝ) * Real.log 2) ^ 2 * C_v =
          (C_r / Real.log 2 ^ 2) * ((k : ℝ) ^ 2)⁻¹ * C_v := by
        field_simp [hk0, hlog2.ne']
      exact heq.le
  have hsup : ∀ k ≥ 1, ∀ N ∈ Set.Ico (2 ^ k) (2 ^ (k + 1)), ‖ratioSeq N - 1‖ ≤ u k * 1 := by
    intro k hk N hN
    have hN2 : 2 ≤ N := le_trans (by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk; omega)
      hN.1
    have hlog_ge : (k : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      calc (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := (Real.log_pow 2 k).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hN.1)
    have hk0 : k ≠ 0 := by omega
    simp only [ratioSeq, u, hk0, ↓reduceIte, mul_one]
    rw [show ((abelMain N / (Nat.primeCounting N : ℝ) : ℝ) : ℂ) - 1 =
        ((abelMain N / (Nat.primeCounting N : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    calc |abelMain N / (Nat.primeCounting N : ℝ) - 1|
        ≤ C_r / Real.log (N : ℝ) ^ 2 := herr N hN2
      _ ≤ C_r / ((k : ℝ) * Real.log 2) ^ 2 := by gcongr
  have hvar : ∀ k ≥ 1, rVariationSeminorm (Set.Ico (2 ^ k) (2 ^ (k + 1))) 1 ratioSeq ≤
      ENNReal.ofReal (v k * 1) := fun k hk ↦ by
    have h2k_ge2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hle_Icc : rVariationSeminorm (Set.Ico (2 ^ k) (2 ^ (k + 1))) 1 ratioSeq ≤
        rVariationSeminorm (Set.Icc (2 ^ k) (2 ^ (k + 1) - 1)) 1 ratioSeq :=
      rVariationSeminorm_mono_idx (Idx₁ := Set.Ico (2 ^ k) (2 ^ (k + 1)))
        (Idx₂ := Set.Icc (2 ^ k) (2 ^ (k + 1) - 1))
        (fun N hN ↦ ⟨hN.1, Nat.le_sub_one_of_lt hN.2⟩) 1 ratioSeq
    refine hle_Icc.trans ((rVariationSeminorm_one_Icc_le_sum_succ _ _ _).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _), mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hstep_le : ∀ N ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1) - 1),
        ‖ratioSeq (N + 1) - ratioSeq N‖ ≤
          c₀⁻¹ / ((2 ^ k : ℕ) : ℝ) +
            c₀⁻¹ * ((Nat.primeCounting (N + 1) : ℝ) - (Nat.primeCounting N : ℝ)) /
              (Nat.primeCounting (2 ^ k) : ℝ) := fun N hN ↦ by
      have hNge : 2 ^ k ≤ N := (Finset.mem_Ico.mp hN).1
      have hN2 : 2 ≤ N := le_trans h2k_ge2 hNge
      have hpiN : 0 < (Nat.primeCounting N : ℝ) :=
        lt_of_lt_of_le (mul_pos hc₀_pos (abelMain_pos hN2)) (hlo N hN2)
      have hpiN1 : 0 < (Nat.primeCounting (N + 1) : ℝ) :=
        lt_of_lt_of_le (mul_pos hc₀_pos (abelMain_pos (by omega))) (hlo (N + 1) (by omega))
      have hpi2k : 0 < (Nat.primeCounting (2 ^ k) : ℝ) :=
        lt_of_lt_of_le (mul_pos hc₀_pos (abelMain_pos h2k_ge2)) (hlo (2 ^ k) h2k_ge2)
      have hpi_mono : (Nat.primeCounting (2 ^ k) : ℝ) ≤ (Nat.primeCounting (N + 1) : ℝ) :=
        Nat.cast_le.mpr (Nat.monotone_primeCounting (by omega))
      have hpi_step : 0 ≤ (Nat.primeCounting (N + 1) : ℝ) - (Nat.primeCounting N : ℝ) :=
        sub_nonneg.mpr (Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.le_succ N)))
      have heq : abelMain (N + 1) / (Nat.primeCounting (N + 1) : ℝ) -
          abelMain N / (Nat.primeCounting N : ℝ) =
          (abelMain (N + 1) - abelMain N) / (Nat.primeCounting (N + 1) : ℝ) -
            (abelMain N / (Nat.primeCounting N : ℝ)) *
              (((Nat.primeCounting (N + 1) : ℝ) - (Nat.primeCounting N : ℝ)) /
                (Nat.primeCounting (N + 1) : ℝ)) := by
        field_simp [hpiN.ne', hpiN1.ne']; ring
      have hterm1 : (abelMain (N + 1) - abelMain N) / (Nat.primeCounting (N + 1) : ℝ) ≤
          c₀⁻¹ / ((2 ^ k : ℕ) : ℝ) := by
        rw [abelMain_succ_sub hN2]
        have hlo1 : c₀ * (((N + 1 : ℕ) : ℝ) / Real.log ((N + 1 : ℕ) : ℝ)) ≤
            (Nat.primeCounting (N + 1) : ℝ) :=
          (mul_le_mul_of_nonneg_left (abelMain_ge_div_log (by omega)) hc₀_pos.le).trans
            (hlo (N + 1) (by omega))
        have hlog1 : 0 < Real.log ((N + 1 : ℕ) : ℝ) := invLog_pos_of_ge_two (by omega)
        calc (Real.log ((N + 1 : ℕ) : ℝ))⁻¹ / (Nat.primeCounting (N + 1) : ℝ)
            ≤ (Real.log ((N + 1 : ℕ) : ℝ))⁻¹ /
                (c₀ * (((N + 1 : ℕ) : ℝ) / Real.log ((N + 1 : ℕ) : ℝ))) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hlo1
          _ = c₀⁻¹ / ((N + 1 : ℕ) : ℝ) := by
              field_simp [hc₀_pos.ne', hlog1.ne', (Nat.cast_pos.mpr (by omega : 0 < N + 1)).ne']
          _ ≤ c₀⁻¹ / ((2 ^ k : ℕ) : ℝ) := by
              gcongr; exact_mod_cast (by omega : 2 ^ k ≤ N + 1)
      have hterm2 : (abelMain N / (Nat.primeCounting N : ℝ)) *
            (((Nat.primeCounting (N + 1) : ℝ) - (Nat.primeCounting N : ℝ)) /
              (Nat.primeCounting (N + 1) : ℝ)) ≤
          c₀⁻¹ * ((Nat.primeCounting (N + 1) : ℝ) - (Nat.primeCounting N : ℝ)) /
            (Nat.primeCounting (2 ^ k) : ℝ) := by
        have hrat_le : abelMain N / (Nat.primeCounting N : ℝ) ≤ c₀⁻¹ := by
          simpa only [ratioSeq, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (abelMain_pos hN2).le hpiN.le)] using hnorm_le N hN2
        calc _ ≤ c₀⁻¹ * (((Nat.primeCounting (N + 1) : ℝ) - (Nat.primeCounting N : ℝ)) /
                (Nat.primeCounting (2 ^ k) : ℝ)) :=
              mul_le_mul hrat_le (div_le_div_of_nonneg_left hpi_step hpi2k hpi_mono)
                (by positivity) (by positivity)
          _ = _ := by ring
      rw [show ratioSeq (N + 1) - ratioSeq N =
          ((abelMain (N + 1) / (Nat.primeCounting (N + 1) : ℝ) -
            abelMain N / (Nat.primeCounting N : ℝ) : ℝ) : ℂ) by simp [ratioSeq],
        Complex.norm_real, Real.norm_eq_abs, heq]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (div_nonneg (by rw [abelMain_succ_sub hN2]; positivity) hpiN1.le),
        abs_of_nonneg (mul_nonneg (div_nonneg (abelMain_pos hN2).le hpiN.le)
          (div_nonneg hpi_step hpiN1.le))]
      exact add_le_add hterm1 hterm2
    have htele : ∑ N ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1) - 1),
        ((Nat.primeCounting (N + 1) : ℝ) - (Nat.primeCounting N : ℝ)) ≤
        (Nat.primeCounting (2 ^ (k + 1)) : ℝ) := by
      have hle : 2 ^ k ≤ 2 ^ (k + 1) - 1 := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
        omega
      rw [Finset.sum_Ico_eq_sum_range]
      have hsum_t : ∀ m : ℕ, ∑ i ∈ Finset.range m,
          ((Nat.primeCounting (2 ^ k + i + 1) : ℝ) - (Nat.primeCounting (2 ^ k + i) : ℝ)) =
          (Nat.primeCounting (2 ^ k + m) : ℝ) - (Nat.primeCounting (2 ^ k) : ℝ) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih, show 2 ^ k + (m + 1) = 2 ^ k + m + 1 by omega]; ring
      rw [hsum_t]
      have hle2 : 2 ^ k + (2 ^ (k + 1) - 1 - 2 ^ k) ≤ 2 ^ (k + 1) := by omega
      have hmono : (Nat.primeCounting (2 ^ k + (2 ^ (k + 1) - 1 - 2 ^ k)) : ℝ) ≤
          (Nat.primeCounting (2 ^ (k + 1)) : ℝ) :=
        Nat.cast_le.mpr (Nat.monotone_primeCounting hle2)
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.primeCounting (2 ^ k))]
    have hratio_pi : (Nat.primeCounting (2 ^ (k + 1)) : ℝ) / (Nat.primeCounting (2 ^ k) : ℝ) ≤
        (1 + C_r) * C_hi * 2 / c₀ := by
      have h2k1_ge2 : 2 ≤ 2 ^ (k + 1) := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
        omega
      have hlog_ge : Real.log ((2 ^ k : ℕ) : ℝ) ≤ Real.log ((2 ^ (k + 1) : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 ^ k ≤ 2 ^ (k + 1)))
      have hW_hi : abelMain (2 ^ (k + 1)) ≤
          C_hi * ((2 ^ (k + 1) : ℕ) : ℝ) / Real.log ((2 ^ (k + 1) : ℕ) : ℝ) := by
        unfold abelMain
        have hlog1 : Real.log 2 ≤ Real.log ((2 ^ (k + 1) : ℕ) : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast h2k1_ge2)
        have hinv : (Real.log ((2 ^ (k + 1) : ℕ) : ℝ))⁻¹ ≤ (Real.log 2)⁻¹ :=
          inv_anti₀ hlog2 hlog1
        have he := hC₂ (2 ^ (k + 1)) h2k1_ge2
        have hle_e : abelErr (2 ^ (k + 1)) ≤
            (C₂ / Real.log 2) * ((2 ^ (k + 1) : ℕ) : ℝ) / Real.log ((2 ^ (k + 1) : ℕ) : ℝ) := by
          calc abelErr (2 ^ (k + 1))
              ≤ (C₂ * ((2 ^ (k + 1) : ℕ) : ℝ) / Real.log ((2 ^ (k + 1) : ℕ) : ℝ)) *
                  (Real.log ((2 ^ (k + 1) : ℕ) : ℝ))⁻¹ := by
                simpa [sq, div_mul_eq_div_div, div_eq_mul_inv, mul_assoc] using he
            _ ≤ (C₂ * ((2 ^ (k + 1) : ℕ) : ℝ) / Real.log ((2 ^ (k + 1) : ℕ) : ℝ)) *
                  (Real.log 2)⁻¹ := by gcongr
            _ = _ := by ring
        calc ((2 ^ (k + 1) : ℕ) : ℝ) / Real.log ((2 ^ (k + 1) : ℕ) : ℝ) + abelErr (2 ^ (k + 1))
            ≤ ((2 ^ (k + 1) : ℕ) : ℝ) / Real.log ((2 ^ (k + 1) : ℕ) : ℝ) +
                (C₂ / Real.log 2) * ((2 ^ (k + 1) : ℕ) : ℝ) /
                  Real.log ((2 ^ (k + 1) : ℕ) : ℝ) := by linarith
          _ = C_hi * ((2 ^ (k + 1) : ℕ) : ℝ) / Real.log ((2 ^ (k + 1) : ℕ) : ℝ) := by
              dsimp only [C_hi]; ring
      have hnum : (Nat.primeCounting (2 ^ (k + 1)) : ℝ) ≤
          (1 + C_r) * C_hi * (2 * ((2 ^ k : ℕ) : ℝ)) / Real.log ((2 ^ k : ℕ) : ℝ) := by
        calc (Nat.primeCounting (2 ^ (k + 1)) : ℝ)
            ≤ (1 + C_r) * abelMain (2 ^ (k + 1)) := hhi _ h2k1_ge2
          _ ≤ (1 + C_r) * (C_hi * ((2 ^ (k + 1) : ℕ) : ℝ) /
                Real.log ((2 ^ (k + 1) : ℕ) : ℝ)) := by gcongr
          _ ≤ (1 + C_r) * (C_hi * ((2 ^ (k + 1) : ℕ) : ℝ) /
                Real.log ((2 ^ k : ℕ) : ℝ)) := by
              gcongr; exact invLog_pos_of_ge_two h2k_ge2
          _ = (1 + C_r) * C_hi * (2 * ((2 ^ k : ℕ) : ℝ)) / Real.log ((2 ^ k : ℕ) : ℝ) := by
              rw [pow_succ]; push_cast; ring
      have hden : c₀ * (((2 ^ k : ℕ) : ℝ) / Real.log ((2 ^ k : ℕ) : ℝ)) ≤
          (Nat.primeCounting (2 ^ k) : ℝ) :=
        (mul_le_mul_of_nonneg_left (abelMain_ge_div_log h2k_ge2) hc₀_pos.le).trans
          (hlo _ h2k_ge2)
      calc (Nat.primeCounting (2 ^ (k + 1)) : ℝ) / (Nat.primeCounting (2 ^ k) : ℝ)
          ≤ ((1 + C_r) * C_hi * (2 * ((2 ^ k : ℕ) : ℝ)) / Real.log ((2 ^ k : ℕ) : ℝ)) /
              (c₀ * (((2 ^ k : ℕ) : ℝ) / Real.log ((2 ^ k : ℕ) : ℝ))) :=
            div_le_div₀ (by positivity) hnum
              (mul_pos hc₀_pos (div_pos (by positivity) (invLog_pos_of_ge_two h2k_ge2))) hden
        _ = (1 + C_r) * C_hi * 2 / c₀ := by
            have h1 : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
            have h2 : Real.log ((2 ^ k : ℕ) : ℝ) ≠ 0 := (invLog_pos_of_ge_two h2k_ge2).ne'
            field_simp [h1, h2, hc₀_pos.ne']
    have hcard_le : ((Finset.Ico (2 ^ k) (2 ^ (k + 1) - 1)).card : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
      have hle : (Finset.Ico (2 ^ k) (2 ^ (k + 1) - 1)).card ≤ 2 ^ k := by
        rw [Nat.card_Ico, pow_succ]; omega
      exact_mod_cast hle
    calc ∑ N ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1) - 1), ‖ratioSeq (N + 1) - ratioSeq N‖
        ≤ ∑ N ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1) - 1),
            (c₀⁻¹ / ((2 ^ k : ℕ) : ℝ) +
              c₀⁻¹ * ((Nat.primeCounting (N + 1) : ℝ) - (Nat.primeCounting N : ℝ)) /
                (Nat.primeCounting (2 ^ k) : ℝ)) := Finset.sum_le_sum hstep_le
      _ = ((Finset.Ico (2 ^ k) (2 ^ (k + 1) - 1)).card : ℝ) * (c₀⁻¹ / ((2 ^ k : ℕ) : ℝ)) +
            c₀⁻¹ * (∑ N ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1) - 1),
              ((Nat.primeCounting (N + 1) : ℝ) - (Nat.primeCounting N : ℝ))) /
              (Nat.primeCounting (2 ^ k) : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div,
            ← Finset.mul_sum]
      _ ≤ ((2 ^ k : ℕ) : ℝ) * (c₀⁻¹ / ((2 ^ k : ℕ) : ℝ)) +
            c₀⁻¹ * ((Nat.primeCounting (2 ^ (k + 1)) : ℝ) / (Nat.primeCounting (2 ^ k) : ℝ)) := by
          rw [mul_div_assoc]; gcongr
      _ ≤ c₀⁻¹ + c₀⁻¹ * ((1 + C_r) * C_hi * 2 / c₀) := by
          rw [mul_div_cancel₀ _ (by positivity : ((2 ^ k : ℕ) : ℝ) ≠ 0)]
          gcongr
  have hv2 := rVariationSeminorm_two_ge_two_le_of_dyadic_pair ratioSeq 1 zero_le_one
    hu_nn hv_nn hsum_u hsum_uv hsup hvar
  let C_tot : ℝ := max c₀⁻¹ (2 * (∑' k : ℕ, ((u k) ^ 2 + u k * v k)) ^ (1 / 2 : ℝ))
  have hCtot_pos : 0 < C_tot := lt_of_lt_of_le (inv_pos.mpr hc₀_pos) (le_max_left _ _)
  refine ⟨C_tot, hCtot_pos, fun N hN ↦ (hnorm_le N hN).trans (le_max_left _ _), ?_⟩
  refine hv2.trans ?_
  rw [one_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

private lemma exists_alphaSeq_and_tailAvg_bounds (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ N : ℕ, 2 ≤ N → ‖alphaSeq N‖ ≤ 1) ∧
      rVariationSeminorm {N : ℕ | 2 ≤ N} 2 alphaSeq ≤ ENNReal.ofReal C ∧
      (∀ (g : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) (M : ℝ), 0 ≤ M →
        (∀ N : ℕ, 2 ≤ N → ‖primeLogLatticeAvg d N g m‖ ≤ M) →
        (∀ N : ℕ, 2 ≤ N → ‖tailAvg d N g m‖ ≤ M) ∧
        rVariationSeminorm {N : ℕ | 2 ≤ N} 2 (fun N ↦ tailAvg d N g m) ≤
          ENNReal.ofReal (C * M)) := by
  obtain ⟨C₂, hC₂pos, hC₂⟩ := exists_abelErr_le
  obtain ⟨C_s, hCs_pos, hCs⟩ := exists_abelErr_step_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrat_le : ∀ N : ℕ, 2 ≤ N → abelErr N / abelMain N ≤ C₂ / Real.log (N : ℝ) := fun N hN ↦ by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogN : 0 < Real.log (N : ℝ) := invLog_pos_of_ge_two hN
    calc abelErr N / abelMain N
        ≤ (C₂ * (N : ℝ) / Real.log (N : ℝ) ^ 2) / ((N : ℝ) / Real.log (N : ℝ)) :=
          div_le_div₀ (by positivity) (hC₂ N hN) (by positivity) (abelMain_ge_div_log hN)
      _ = C₂ / Real.log (N : ℝ) := by field_simp [hNpos.ne', hlogN.ne']
  have hrat_le_one : ∀ N : ℕ, 2 ≤ N → abelErr N / abelMain N ≤ 1 := fun N hN ↦ by
    rw [div_le_one (abelMain_pos hN)]
    unfold abelMain
    have : 0 ≤ (N : ℝ) / Real.log (N : ℝ) :=
      div_nonneg (Nat.cast_nonneg N) (invLog_pos_of_ge_two hN).le
    linarith
  let K₁ : ℝ := max (C₂ / Real.log 2) (C_s * (Real.log 2)⁻¹)
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let u : ℕ → ℝ := fun k ↦ if k = 0 then 0 else K₁ / (k : ℝ)
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ by dsimp only [u]; split_ifs <;> positivity
  have hsum_u : Summable fun k : ℕ ↦ (u k) ^ 2 := by
    have hdom : Summable fun k : ℕ ↦ K₁ ^ 2 * ((k : ℝ) ^ 2)⁻¹ :=
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left _
    refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _) (fun k ↦ ?_) hdom
    dsimp only [u]; split_ifs with hk
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
    · rw [div_pow, div_eq_mul_inv]
  have hsum_uu : Summable fun k : ℕ ↦ u k * u k := by simpa only [sq] using hsum_u
  let C_v : ℝ := max 1 (2 * (∑' k : ℕ, ((u k) ^ 2 + u k * u k)) ^ (1 / 2 : ℝ))
  have hCv_pos : 0 < C_v := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have halpha_norm : ∀ N : ℕ, 2 ≤ N → ‖alphaSeq N‖ ≤ 1 := fun N hN ↦ by
    have hnn : 0 ≤ ((N : ℝ) / Real.log (N : ℝ)) / abelMain N :=
      div_nonneg (div_nonneg (Nat.cast_nonneg N) (invLog_pos_of_ge_two hN).le)
        (abelMain_pos hN).le
    simp only [alphaSeq, Complex.norm_real, Real.norm_of_nonneg hnn]
    exact (div_le_one (abelMain_pos hN)).mpr (abelMain_ge_div_log hN)
  have halpha_sub : ∀ N : ℕ, 2 ≤ N → alphaSeq N - 1 = (-(abelErr N / abelMain N) : ℝ) := by
    intro N hN
    have hW := (abelMain_pos hN).ne'
    have hr : ((N : ℝ) / Real.log (N : ℝ)) / abelMain N - 1 = -(abelErr N / abelMain N) := by
      unfold abelMain at hW ⊢; field_simp [hW]; ring
    simp only [alphaSeq]
    rw [show (((N : ℝ) / Real.log (N : ℝ) / abelMain N : ℝ) : ℂ) - 1 =
        ((((N : ℝ) / Real.log (N : ℝ)) / abelMain N - 1 : ℝ) : ℂ) by push_cast; rfl, hr]
  have halpha_v2 : rVariationSeminorm {N : ℕ | 2 ≤ N} 2 alphaSeq ≤ ENNReal.ofReal C_v := by
    have hsup : ∀ k ≥ 1, ∀ N ∈ Set.Ico (2 ^ k) (2 ^ (k + 1)), ‖alphaSeq N - 1‖ ≤ u k * 1 := by
      intro k hk N hN
      have hN2 : 2 ≤ N := le_trans
        (by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk; omega) hN.1
      have hlog_ge : (k : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
        calc (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := (Real.log_pow 2 k).symm
          _ ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hN.1)
      have hk0 : k ≠ 0 := by omega
      rw [halpha_sub N hN2, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (div_nonneg (abelErr_nonneg N) (abelMain_pos hN2).le)]
      simp only [u, hk0, ↓reduceIte, mul_one]
      calc abelErr N / abelMain N ≤ C₂ / Real.log (N : ℝ) := hrat_le N hN2
        _ ≤ C₂ / ((k : ℝ) * Real.log 2) := by gcongr
        _ = (C₂ / Real.log 2) / (k : ℝ) := by ring
        _ ≤ K₁ / (k : ℝ) := by gcongr; exact le_max_left _ _
    have hvar : ∀ k ≥ 1, rVariationSeminorm (Set.Ico (2 ^ k) (2 ^ (k + 1))) 1 alphaSeq ≤
        ENNReal.ofReal (u k * 1) := fun k hk ↦ by
      have h2k_ge2 : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have hle_Icc : rVariationSeminorm (Set.Ico (2 ^ k) (2 ^ (k + 1))) 1 alphaSeq ≤
          rVariationSeminorm (Set.Icc (2 ^ k) (2 ^ (k + 1) - 1)) 1 alphaSeq :=
        rVariationSeminorm_mono_idx (Idx₁ := Set.Ico (2 ^ k) (2 ^ (k + 1)))
          (Idx₂ := Set.Icc (2 ^ k) (2 ^ (k + 1) - 1))
          (fun N hN ↦ ⟨hN.1, Nat.le_sub_one_of_lt hN.2⟩) 1 alphaSeq
      refine hle_Icc.trans ((rVariationSeminorm_one_Icc_le_sum_succ _ _ _).trans ?_)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _), mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hstep : ∀ N ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1) - 1),
          ‖alphaSeq (N + 1) - alphaSeq N‖ ≤ C_s / ((N : ℝ) * Real.log (N : ℝ)) := fun N hN ↦ by
        have hN2 : 2 ≤ N := le_trans h2k_ge2 (Finset.mem_Ico.mp hN).1
        have hdiff_eq : alphaSeq (N + 1) - alphaSeq N =
            ((abelErr N / abelMain N - abelErr (N + 1) / abelMain (N + 1) : ℝ) : ℂ) := by
          have h1 := halpha_sub N hN2
          have h2 := halpha_sub (N + 1) (by omega)
          calc alphaSeq (N + 1) - alphaSeq N = (alphaSeq (N + 1) - 1) - (alphaSeq N - 1) := by ring
            _ = _ := by rw [h1, h2]; push_cast; ring
        have hW := (abelMain_pos hN2).ne'
        have hW1 := (abelMain_pos (by omega : 2 ≤ N + 1)).ne'
        have halg : abelErr N / abelMain N - abelErr (N + 1) / abelMain (N + 1) =
            -((abelErr (N + 1) - abelErr N) / abelMain (N + 1)) +
              abelErr N * (abelMain (N + 1) - abelMain N) / (abelMain N * abelMain (N + 1)) := by
          field_simp [hW, hW1]; ring
        rw [hdiff_eq, Complex.norm_real, Real.norm_eq_abs, halg]
        have h1nn : 0 ≤ (abelErr (N + 1) - abelErr N) / abelMain (N + 1) :=
          div_nonneg (by
              rw [abelErr_succ_sub hN2]
              exact mul_nonneg (Nat.cast_nonneg N) (invLogDiff_nonneg hN2))
            (abelMain_pos (by omega)).le
        have h2nn : 0 ≤ abelErr N * (abelMain (N + 1) - abelMain N) /
            (abelMain N * abelMain (N + 1)) :=
          div_nonneg (mul_nonneg (abelErr_nonneg N)
            (by rw [abelMain_succ_sub hN2]; positivity))
            (mul_nonneg (abelMain_pos hN2).le (abelMain_pos (by omega)).le)
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_of_nonneg h1nn, abs_of_nonneg h2nn]
        exact hCs N hN2
      have hsub : Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) - 1) ⊆
          Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ) :=
        Finset.Ico_subset_Ico_right (Nat.sub_le _ _)
      have hk0 : k ≠ 0 := by omega
      simp only [u, hk0, ↓reduceIte]
      calc ∑ N ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) - 1), ‖alphaSeq (N + 1) - alphaSeq N‖
          ≤ ∑ N ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) - 1),
              C_s * (1 / ((N : ℝ) * Real.log (N : ℝ))) :=
            Finset.sum_le_sum fun N hN ↦ (hstep N hN).trans_eq (by ring)
        _ ≤ ∑ N ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
              C_s * (1 / ((N : ℝ) * Real.log (N : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun N hN _ ↦ by
              have hN2 : 2 ≤ N := le_trans h2k_ge2 (Finset.mem_Ico.mp hN).1
              have := invLog_pos_of_ge_two hN2; positivity
        _ = C_s * ∑ N ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
              1 / ((N : ℝ) * Real.log (N : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ C_s * ((Real.log 2)⁻¹ / (k : ℝ)) := by gcongr; exact sum_Ico_inv_mul_log_le k hk
        _ = (C_s * (Real.log 2)⁻¹) / (k : ℝ) := by ring
        _ ≤ K₁ / (k : ℝ) := by gcongr; exact le_max_right _ _
    refine (rVariationSeminorm_two_ge_two_le_of_dyadic_pair alphaSeq 1 zero_le_one
      hu_nn hu_nn hsum_u hsum_uu hsup hvar).trans ?_
    rw [one_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  refine ⟨C_v, hCv_pos, halpha_norm, halpha_v2, fun g m M hM hbound ↦ ?_⟩
  have htail_norm : ∀ N : ℕ, 2 ≤ N → ‖tailAvg d N g m‖ ≤ (abelErr N / abelMain N) * M := by
    intro N hN
    unfold tailAvg
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (abelMain_pos hN).le]
    calc (abelMain N)⁻¹ * ‖∑ k ∈ Finset.Icc 2 (N - 1),
            (((k : ℝ) * invLogDiff k : ℝ) : ℂ) * primeLogLatticeAvg d k g m‖
        ≤ (abelMain N)⁻¹ * ∑ k ∈ Finset.Icc 2 (N - 1),
            ‖(((k : ℝ) * invLogDiff k : ℝ) : ℂ) * primeLogLatticeAvg d k g m‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (abelMain_pos hN).le)
      _ ≤ (abelMain N)⁻¹ * ∑ k ∈ Finset.Icc 2 (N - 1), ((k : ℝ) * invLogDiff k) * M := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_)
            (inv_nonneg.mpr (abelMain_pos hN).le)
          have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (invLogDiff_nonneg hk2))]
          exact mul_le_mul_of_nonneg_left (hbound k hk2)
            (mul_nonneg (Nat.cast_nonneg k) (invLogDiff_nonneg hk2))
      _ = (abelErr N / abelMain N) * M := by
          rw [← Finset.sum_mul, ← abelErr]; ring
  refine ⟨fun N hN ↦ (htail_norm N hN).trans (by
    calc (abelErr N / abelMain N) * M ≤ 1 * M := mul_le_mul_of_nonneg_right (hrat_le_one N hN) hM
      _ = M := one_mul M), ?_⟩
  have hsup : ∀ k ≥ 1, ∀ N ∈ Set.Ico (2 ^ k) (2 ^ (k + 1)),
      ‖tailAvg d N g m - 0‖ ≤ u k * M := fun k hk N hN ↦ by
    rw [sub_zero]
    have hN2 : 2 ≤ N := le_trans
      (by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk; omega) hN.1
    have hlog_ge : (k : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      calc (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := (Real.log_pow 2 k).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hN.1)
    have hk0 : k ≠ 0 := by omega
    simp only [u, hk0, ↓reduceIte]
    refine (htail_norm N hN2).trans (mul_le_mul_of_nonneg_right ?_ hM)
    calc abelErr N / abelMain N ≤ C₂ / Real.log (N : ℝ) := hrat_le N hN2
      _ ≤ C₂ / ((k : ℝ) * Real.log 2) := by gcongr
      _ = (C₂ / Real.log 2) / (k : ℝ) := by ring
      _ ≤ K₁ / (k : ℝ) := by gcongr; exact le_max_left _ _
  have hvar : ∀ k ≥ 1, rVariationSeminorm (Set.Ico (2 ^ k) (2 ^ (k + 1))) 1
      (fun N ↦ tailAvg d N g m) ≤ ENNReal.ofReal (u k * M) := fun k hk ↦ by
    have h2k_ge2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hle_Icc : rVariationSeminorm (Set.Ico (2 ^ k) (2 ^ (k + 1))) 1
          (fun N ↦ tailAvg d N g m) ≤
        rVariationSeminorm (Set.Icc (2 ^ k) (2 ^ (k + 1) - 1)) 1
          (fun N ↦ tailAvg d N g m) :=
      rVariationSeminorm_mono_idx (Idx₁ := Set.Ico (2 ^ k) (2 ^ (k + 1)))
        (Idx₂ := Set.Icc (2 ^ k) (2 ^ (k + 1) - 1))
        (fun N hN ↦ ⟨hN.1, Nat.le_sub_one_of_lt hN.2⟩) 1 (fun N ↦ tailAvg d N g m)
    refine hle_Icc.trans ((rVariationSeminorm_one_Icc_le_sum_succ _ _ _).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hstep : ∀ N ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1) - 1),
        ‖tailAvg d (N + 1) g m - tailAvg d N g m‖ ≤
          (C_s / ((N : ℝ) * Real.log (N : ℝ))) * M := fun N hN ↦ by
      have hN2 : 2 ≤ N := le_trans h2k_ge2 (Finset.mem_Ico.mp hN).1
      set TN : ℂ := ∑ j ∈ Finset.Icc 2 (N - 1),
        (((j : ℝ) * invLogDiff j : ℝ) : ℂ) * primeLogLatticeAvg d j g m
      have hTN_le : ‖TN‖ ≤ abelErr N * M := by
        calc ‖TN‖ ≤ ∑ j ∈ Finset.Icc 2 (N - 1),
              ‖(((j : ℝ) * invLogDiff j : ℝ) : ℂ) * primeLogLatticeAvg d j g m‖ :=
            norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.Icc 2 (N - 1), ((j : ℝ) * invLogDiff j) * M := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg j) (invLogDiff_nonneg hj2))]
            exact mul_le_mul_of_nonneg_left (hbound j hj2)
              (mul_nonneg (Nat.cast_nonneg j) (invLogDiff_nonneg hj2))
          _ = abelErr N * M := by rw [← Finset.sum_mul, ← abelErr]
      have hW := Complex.ofReal_ne_zero.mpr (abelMain_pos hN2).ne'
      have hW1 := Complex.ofReal_ne_zero.mpr (abelMain_pos (by omega : 2 ≤ N + 1)).ne'
      have hdiff : tailAvg d (N + 1) g m - tailAvg d N g m =
          (((abelMain (N + 1) : ℂ)⁻¹) * (((N : ℝ) * invLogDiff N : ℝ) : ℂ)) *
            primeLogLatticeAvg d N g m -
            ((((abelMain (N + 1) - abelMain N : ℝ) : ℂ) /
              ((abelMain N : ℂ) * (abelMain (N + 1) : ℂ)))) * TN := by
        unfold tailAvg
        have h1 : N + 1 - 1 = N := by omega
        have hIcc : Finset.Icc 2 N = insert N (Finset.Icc 2 (N - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, hIcc, Finset.sum_insert (by simp; omega)]
        change ((abelMain (N + 1) : ℂ)⁻¹) *
            ((((N : ℝ) * invLogDiff N : ℝ) : ℂ) * primeLogLatticeAvg d N g m + TN) -
            ((abelMain N : ℂ)⁻¹) * TN = _
        have hinv : ((abelMain (N + 1) : ℂ)⁻¹) - ((abelMain N : ℂ)⁻¹) =
            -(((abelMain (N + 1) - abelMain N : ℝ) : ℂ) /
              ((abelMain N : ℂ) * (abelMain (N + 1) : ℂ))) := by
          push_cast; field_simp [hW, hW1]; ring
        calc ((abelMain (N + 1) : ℂ)⁻¹) *
              ((((N : ℝ) * invLogDiff N : ℝ) : ℂ) * primeLogLatticeAvg d N g m + TN) -
              ((abelMain N : ℂ)⁻¹) * TN
            = (((abelMain (N + 1) : ℂ)⁻¹) * (((N : ℝ) * invLogDiff N : ℝ) : ℂ)) *
                primeLogLatticeAvg d N g m +
                (((abelMain (N + 1) : ℂ)⁻¹) - ((abelMain N : ℂ)⁻¹)) * TN := by ring
          _ = _ := by rw [hinv]; ring
      rw [hdiff]
      have h1_le : ‖(((abelMain (N + 1) : ℂ)⁻¹) * (((N : ℝ) * invLogDiff N : ℝ) : ℂ)) *
            primeLogLatticeAvg d N g m‖ ≤
          ((abelErr (N + 1) - abelErr N) / abelMain (N + 1)) * M := by
        rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (abelMain_pos (by omega)).le,
          Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (invLogDiff_nonneg hN2)),
          ← abelErr_succ_sub hN2, inv_mul_eq_div]
        exact mul_le_mul_of_nonneg_left (hbound N hN2)
          (div_nonneg (by
              rw [abelErr_succ_sub hN2]
              exact mul_nonneg (Nat.cast_nonneg N) (invLogDiff_nonneg hN2))
            (abelMain_pos (by omega)).le)
      have h2_le : ‖((((abelMain (N + 1) - abelMain N : ℝ) : ℂ) /
            ((abelMain N : ℂ) * (abelMain (N + 1) : ℂ)))) * TN‖ ≤
          (abelErr N * (abelMain (N + 1) - abelMain N) /
            (abelMain N * abelMain (N + 1))) * M := by
        rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by rw [abelMain_succ_sub hN2]; positivity),
          Real.norm_of_nonneg (abelMain_pos hN2).le,
          Real.norm_of_nonneg (abelMain_pos (by omega)).le]
        calc (abelMain (N + 1) - abelMain N) / (abelMain N * abelMain (N + 1)) * ‖TN‖
            ≤ (abelMain (N + 1) - abelMain N) / (abelMain N * abelMain (N + 1)) *
                (abelErr N * M) :=
              mul_le_mul_of_nonneg_left hTN_le
                (div_nonneg (by rw [abelMain_succ_sub hN2]; positivity)
                  (mul_nonneg (abelMain_pos hN2).le (abelMain_pos (by omega)).le))
          _ = _ := by ring
      calc _ ≤ ((abelErr (N + 1) - abelErr N) / abelMain (N + 1)) * M +
              (abelErr N * (abelMain (N + 1) - abelMain N) /
                (abelMain N * abelMain (N + 1))) * M :=
            (norm_sub_le _ _).trans (add_le_add h1_le h2_le)
        _ = ((abelErr (N + 1) - abelErr N) / abelMain (N + 1) +
              abelErr N * (abelMain (N + 1) - abelMain N) /
                (abelMain N * abelMain (N + 1))) * M := by ring
        _ ≤ (C_s / ((N : ℝ) * Real.log (N : ℝ))) * M :=
            mul_le_mul_of_nonneg_right (hCs N hN2) hM
    have hsub : Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) - 1) ⊆
        Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ) :=
      Finset.Ico_subset_Ico_right (Nat.sub_le _ _)
    have hk0 : k ≠ 0 := by omega
    simp only [u, hk0, ↓reduceIte]
    calc ∑ N ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) - 1),
          ‖tailAvg d (N + 1) g m - tailAvg d N g m‖
        ≤ ∑ N ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) - 1),
            (C_s * M) * (1 / ((N : ℝ) * Real.log (N : ℝ))) :=
          Finset.sum_le_sum fun N hN ↦ by
            have := hstep N hN; linarith [show (C_s / ((N : ℝ) * Real.log (N : ℝ))) * M =
              (C_s * M) * (1 / ((N : ℝ) * Real.log (N : ℝ))) by ring]
      _ ≤ ∑ N ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
            (C_s * M) * (1 / ((N : ℝ) * Real.log (N : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun N hN _ ↦ by
            have hN2 : 2 ≤ N := le_trans h2k_ge2 (Finset.mem_Ico.mp hN).1
            have := invLog_pos_of_ge_two hN2; positivity
      _ = (C_s * M) * ∑ N ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
            1 / ((N : ℝ) * Real.log (N : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (C_s * M) * ((Real.log 2)⁻¹ / (k : ℝ)) := by gcongr; exact sum_Ico_inv_mul_log_le k hk
      _ = ((C_s * (Real.log 2)⁻¹) / (k : ℝ)) * M := by ring
      _ ≤ (K₁ / (k : ℝ)) * M := by gcongr; exact le_max_right _ _
  refine (rVariationSeminorm_two_ge_two_le_of_dyadic_pair (fun N ↦ tailAvg d N g m) 0 hM
    hu_nn hu_nn hsum_u hsum_uu hsup hvar).trans ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc 2 * (M * (∑' k : ℕ, ((u k) ^ 2 + u k * u k)) ^ (1 / 2 : ℝ))
      = (2 * (∑' k : ℕ, ((u k) ^ 2 + u k * u k)) ^ (1 / 2 : ℝ)) * M := by ring
    _ ≤ C_v * M := mul_le_mul_of_nonneg_right (le_max_right _ _) hM

/-! ### 5. Main Reduction Theorem -/

private lemma primeLatticeAvg_eq_abel_decomp (d : ℕ) {N : ℕ} (hN : 2 ≤ N)
    (g : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) :
    primeLatticeAvg d N g m =
      ratioSeq N * (alphaSeq N * primeLogLatticeAvg d N g m + tailAvg d N g m) := by
  have habel := abel_prime_sum (fun q ↦ g (m + polyVec d q)) N hN
  have hW : (abelMain N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abelMain_pos hN).ne'
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm1 : (((N : ℝ) / Real.log (N : ℝ) : ℝ) : ℂ) * primeLogLatticeAvg d N g m =
      ((Real.log (N : ℝ))⁻¹ : ℂ) *
        ∑ q ∈ (Finset.Icc 2 N).filter Nat.Prime,
          (Real.log (q : ℝ) : ℂ) * g (m + polyVec d q) := by
    rw [primeLogLatticeAvg_apply, Complex.ofReal_div, Complex.ofReal_natCast, div_eq_mul_inv,
      mul_comm (N : ℂ), mul_assoc, ← mul_assoc (N : ℂ), mul_inv_cancel₀ hN0, one_mul,
      ← Complex.ofReal_inv]
  have hterm2 : ∑ k ∈ Finset.Icc 2 (N - 1),
        (((k : ℝ) * invLogDiff k : ℝ) : ℂ) * primeLogLatticeAvg d k g m =
      ∑ k ∈ Finset.Icc 2 (N - 1), (invLogDiff k : ℂ) *
        ∑ q ∈ (Finset.Icc 2 k).filter Nat.Prime,
          (Real.log (q : ℝ) : ℂ) * g (m + polyVec d q) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    rw [primeLogLatticeAvg_apply]
    push_cast
    rw [mul_comm (k : ℂ), mul_assoc (invLogDiff k : ℂ), ← mul_assoc (k : ℂ),
      mul_inv_cancel₀ hk0, one_mul]
  rw [primeLatticeAvg_apply, habel, ← hterm1, ← hterm2]
  simp only [ratioSeq, alphaSeq, tailAvg]
  push_cast
  field_simp [hW]

/-- **Prime-to-von Mangoldt Variational Reduction**: for `1 < p < ∞`, `2 ≤ r`, and `d ≥ 1`, an
`ℓ^p(ℤ^d)` $r$-variation bound on `vonMangoldtLatticeAvg` (for finitely supported functions)
together with the Prime Number Theorem error bound `|ψ(N) - N| ≤ C * N / (log N)^2` implies an
`ℓ^p(ℤ^d)` $r$-variation bound on `primeLatticeAvg` over `{N | 2 ≤ N}`. -/
public theorem eLpNorm_rVariation_primeLatticeAvg_le_of_vonMangoldt
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) {r : ℝ} (hr : 2 ≤ r) (d : ℕ)
    (hPNT : ∃ C_pnt : ℝ, 0 < C_pnt ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n - (N : ℝ)| ≤
        C_pnt * (N : ℝ) / Real.log (N : ℝ) ^ 2)
    {C_vM : ℝ≥0}
    (hvM : ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
      eLpNorm (rVariationFunctional {N : ℕ | 2 ≤ N} r (fun N ↦ vonMangoldtLatticeAvg d N g))
        p Measure.count ≤ (C_vM : ℝ≥0∞) * eLpNorm g p Measure.count) :
    ∃ C : ℝ≥0, ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
      eLpNorm (rVariationFunctional {N : ℕ | 2 ≤ N} r (fun N ↦ primeLatticeAvg d N g))
        p Measure.count ≤ (C : ℝ≥0∞) * eLpNorm g p Measure.count := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨C_pp, hC_pp⟩ := exists_eLpNorm_rVariation_one_primePowErrAvg_le hp1 hpt d
  obtain ⟨C_rat, hCrat_pos, hrat_sup, hrat_v2⟩ := exists_ratioSeq_bounds hPNT
  obtain ⟨C_at, hCat_pos, halpha_sup, halpha_v2, htail_all⟩ :=
    exists_alphaSeq_and_tailAvg_bounds d
  let C_log : ℝ≥0 := C_vM + C_pp
  let C_M : ℝ≥0 := 1 + C_log
  let C_rat_nn : ℝ≥0 := ⟨C_rat, hCrat_pos.le⟩
  let C_at_nn : ℝ≥0 := ⟨C_at, hCat_pos.le⟩
  let C_tot : ℝ≥0 := C_rat_nn * C_log + (C_rat_nn * (C_at_nn + C_at_nn) + 2 * C_rat_nn) * C_M
  refine ⟨C_tot, fun g hg ↦ ?_⟩
  have hlog_vr : eLpNorm
      (rVariationFunctional {N : ℕ | 2 ≤ N} r (fun N ↦ primeLogLatticeAvg d N g))
      p Measure.count ≤ (C_log : ℝ≥0∞) * eLpNorm g p Measure.count := by
    have hpt : ∀ m : Fin d → ℤ,
        rVariationFunctional {N : ℕ | 2 ≤ N} r (fun N ↦ primeLogLatticeAvg d N g) m ≤
          rVariationFunctional {N : ℕ | 2 ≤ N} r (fun N ↦ vonMangoldtLatticeAvg d N g) m +
            rVariationFunctional {N : ℕ | 2 ≤ N} 1 (fun N ↦ primePowErrAvg d N g) m := fun m ↦ by
      simp only [rVariationFunctional_apply]
      have hfun : (fun N ↦ primeLogLatticeAvg d N g m) =
          (fun N ↦ vonMangoldtLatticeAvg d N g m) + (fun N ↦ -primePowErrAvg d N g m) := by
        ext N; simp only [Pi.add_apply]; rw [vonMangoldtLatticeAvg_eq_add]; ring
      rw [hfun]
      refine (rVariationSeminorm_add_le _ hr1 _ _).trans (add_le_add le_rfl ?_)
      have hneg : rVariationSeminorm {N : ℕ | 2 ≤ N} r (fun N ↦ -primePowErrAvg d N g m) =
          rVariationSeminorm {N : ℕ | 2 ≤ N} r (fun N ↦ primePowErrAvg d N g m) := by
        simpa using rVariationSeminorm_smul {N : ℕ | 2 ≤ N} hr0 (-1 : ℂ)
          (fun N ↦ primePowErrAvg d N g m)
      rw [hneg]
      exact rVariationSeminorm_mono_exp _ one_pos hr1 _
    refine (eLpNorm_mono_eNorm (g := rVariationFunctional {N : ℕ | 2 ≤ N} r
        (fun N ↦ vonMangoldtLatticeAvg d N g) +
        rVariationFunctional {N : ℕ | 2 ≤ N} 1 (fun N ↦ primePowErrAvg d N g))
      (measurable_of_countable _).aestronglyMeasurable
      fun m ↦ by simpa only [eNorm_eq_self, Pi.add_apply] using hpt m).trans ?_
    refine (eLpNorm_add_le hp1).trans ?_
    calc _ ≤ (C_vM : ℝ≥0∞) * eLpNorm g p Measure.count +
            (C_pp : ℝ≥0∞) * eLpNorm g p Measure.count := add_le_add (hvM g hg) (hC_pp g)
      _ = (C_log : ℝ≥0∞) * eLpNorm g p Measure.count := by
          rw [← add_mul]; push_cast [C_log]; rfl
  let M_log : (Fin d → ℤ) → ℝ≥0∞ :=
    maximalSupFunctional {N : ℕ | 2 ≤ N} (fun N ↦ primeLogLatticeAvg d N g)
  have hM_lp : eLpNorm M_log p Measure.count ≤ (C_M : ℝ≥0∞) * eLpNorm g p Measure.count := by
    have hpt_M : ∀ m : Fin d → ℤ, M_log m ≤
        ‖g (m + polyVec d 2)‖ₑ +
          rVariationFunctional {N : ℕ | 2 ≤ N} r (fun N ↦ primeLogLatticeAvg d N g) m := fun m ↦ by
      have hbase := maximalSupSeminorm_le_add_rVariationSeminorm {N : ℕ | 2 ≤ N} hr0
        (fun N ↦ primeLogLatticeAvg d N g m) (N₀ := 2) (by simp)
      refine hbase.trans (add_le_add ?_ le_rfl)
      have h2 : primeLogLatticeAvg d 2 g m =
          (((Real.log 2 / 2 : ℝ) : ℂ)) * g (m + polyVec d 2) := by
        have hfilt : (Finset.Icc 2 2).filter Nat.Prime = {2} := by decide
        rw [primeLogLatticeAvg_apply]
        rw [hfilt, Finset.sum_singleton]
        push_cast; ring
      rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hlog2_le : Real.log 2 / 2 ≤ 1 := by
        have : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg (g (m + polyVec d 2))])
    refine (eLpNorm_mono_eNorm (g := (fun m ↦ ‖g (m + polyVec d 2)‖ₑ) +
        rVariationFunctional {N : ℕ | 2 ≤ N} r (fun N ↦ primeLogLatticeAvg d N g))
      (measurable_of_countable _).aestronglyMeasurable
      fun m ↦ by simpa only [eNorm_eq_self, Pi.add_apply] using hpt_M m).trans ?_
    refine (eLpNorm_add_le hp1).trans ?_
    have hsh2 : eLpNorm (fun m ↦ ‖g (m + polyVec d 2)‖ₑ) p Measure.count =
        eLpNorm g p Measure.count := by
      rw [eLpNorm_eNorm (f := fun m ↦ g (m + polyVec d 2)),
        eLpNorm_shift_count (polyVec d 2) hp0 hpt]
      exact (measurable_of_countable _).aestronglyMeasurable
    rw [hsh2]
    calc eLpNorm g p Measure.count +
            eLpNorm (rVariationFunctional {N : ℕ | 2 ≤ N} r (fun N ↦ primeLogLatticeAvg d N g))
              p Measure.count
        ≤ 1 * eLpNorm g p Measure.count + (C_log : ℝ≥0∞) * eLpNorm g p Measure.count := by
          rw [one_mul]; exact add_le_add le_rfl hlog_vr
      _ = (C_M : ℝ≥0∞) * eLpNorm g p Measure.count := by
          rw [← add_mul]; push_cast [C_M]; rfl
  have hg_lt : eLpNorm g p Measure.count < ⊤ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (measurable_of_countable _).aestronglyMeasurable, lintegral_count]
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    rw [tsum_eq_sum (s := hg.toFinset) fun m hm ↦ by
      have h0 : g m = 0 := Function.notMem_support.mp (by simpa using hm)
      simp [h0, ENNReal.zero_rpow_of_pos hpr]]
    exact (ENNReal.sum_lt_top.mpr fun m _ ↦
      ENNReal.rpow_lt_top_of_nonneg hpr.le eNorm_ne_top).ne
  have hM_fin : ∀ m : Fin d → ℤ, M_log m ≠ ⊤ := fun m ↦ by
    have hM_lt : eLpNorm M_log p Measure.count < ⊤ :=
      lt_of_le_of_lt hM_lp (ENNReal.mul_lt_top ENNReal.coe_lt_top hg_lt)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (measurable_of_countable _).aestronglyMeasurable, lintegral_count] at hM_lt
    simp only [eNorm_eq_self] at hM_lt
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
    intro htop
    have hge : (⊤ : ℝ≥0∞) ≤ ∑' x : Fin d → ℤ, M_log x ^ p.toReal := by
      calc (⊤ : ℝ≥0∞) = M_log m ^ p.toReal := by rw [htop, ENNReal.top_rpow_of_pos hpr]
        _ ≤ ∑' x : Fin d → ℤ, M_log x ^ p.toReal := le_tsum (fun x ↦ M_log x ^ p.toReal) m
    rw [top_le_iff.mp hge, ENNReal.top_rpow_of_pos (by positivity)] at hM_lt
    exact lt_irrefl ⊤ hM_lt
  have hpt_main : ∀ m : Fin d → ℤ,
      rVariationFunctional {N : ℕ | 2 ≤ N} r (fun N ↦ primeLatticeAvg d N g) m ≤
        (C_rat_nn : ℝ≥0∞) *
            rVariationFunctional {N : ℕ | 2 ≤ N} r (fun N ↦ primeLogLatticeAvg d N g) m +
          ((C_rat_nn * (C_at_nn + C_at_nn) + 2 * C_rat_nn : ℝ≥0) : ℝ≥0∞) * M_log m := fun m ↦ by
    have hM_bound : ∀ N : ℕ, 2 ≤ N → ‖primeLogLatticeAvg d N g m‖ ≤ (M_log m).toReal := by
      intro N hN
      have hle : ENNReal.ofReal ‖primeLogLatticeAvg d N g m‖ ≤ M_log m :=
        le_iSup_of_le N <| le_iSup_of_le hN le_rfl
      have htr := ENNReal.toReal_mono (hM_fin m) hle
      rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at htr
    obtain ⟨htail_sup, htail_v2⟩ := htail_all g m (M_log m).toReal ENNReal.toReal_nonneg hM_bound
    have heq_on : rVariationSeminorm {N : ℕ | 2 ≤ N} r (fun N ↦ primeLatticeAvg d N g m) =
        rVariationSeminorm {N : ℕ | 2 ≤ N} r
          (fun N ↦ ratioSeq N * (alphaSeq N * primeLogLatticeAvg d N g m + tailAvg d N g m)) := by
      rw [rVariationSeminorm_def, rVariationSeminorm_def]
      refine iSup_congr fun K ↦ iSup_congr fun _ ↦ iSup_congr fun s ↦ iSup_congr fun _ ↦
        iSup_congr fun hmem ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [primeLatticeAvg_eq_abel_decomp d (hmem j.succ) g m,
        primeLatticeAvg_eq_abel_decomp d (hmem j.castSucc) g m]
    rw [rVariationFunctional_apply, rVariationFunctional_apply, heq_on]
    set inner : ℕ → ℂ := fun N ↦ alphaSeq N * primeLogLatticeAvg d N g m + tailAvg d N g m
    have hsup_rat : maximalSupSeminorm {N : ℕ | 2 ≤ N} ratioSeq ≤ (C_rat_nn : ℝ≥0∞) := by
      refine iSup_le fun N ↦ iSup_le fun hN ↦ ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hrat_sup N hN)
    have hsup_alpha : maximalSupSeminorm {N : ℕ | 2 ≤ N} alphaSeq ≤ 1 := by
      refine iSup_le fun N ↦ iSup_le fun hN ↦ ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (halpha_sup N hN)
    have hsup_inner : maximalSupSeminorm {N : ℕ | 2 ≤ N} inner ≤ 2 * M_log m := by
      refine iSup_le fun N ↦ iSup_le fun hN ↦ ?_
      have htri : ‖inner N‖ ≤ 2 * (M_log m).toReal := by
        dsimp only [inner]
        have h1 : ‖alphaSeq N * primeLogLatticeAvg d N g m‖ ≤ (M_log m).toReal := by
          rw [norm_mul]
          calc ‖alphaSeq N‖ * ‖primeLogLatticeAvg d N g m‖
              ≤ 1 * (M_log m).toReal :=
                mul_le_mul (halpha_sup N hN) (hM_bound N hN) (norm_nonneg _) zero_le_one
            _ = (M_log m).toReal := one_mul _
        linarith [norm_add_le (alphaSeq N * primeLogLatticeAvg d N g m) (tailAvg d N g m),
          htail_sup N hN]
      calc ENNReal.ofReal ‖inner N‖ ≤ ENNReal.ofReal (2 * (M_log m).toReal) :=
            ENNReal.ofReal_le_ofReal htri
        _ = 2 * M_log m := by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
              show ENNReal.ofReal 2 = 2 by norm_num, ENNReal.ofReal_toReal (hM_fin m)]
    have hvr_rat : rVariationSeminorm {N : ℕ | 2 ≤ N} r ratioSeq ≤ (C_rat_nn : ℝ≥0∞) := by
      refine (rVariationSeminorm_mono_exp _ (by norm_num : (0 : ℝ) < 2) hr _).trans ?_
      rwa [← ENNReal.ofReal_coe_nnreal]
    have hvr_alpha : rVariationSeminorm {N : ℕ | 2 ≤ N} r alphaSeq ≤ (C_at_nn : ℝ≥0∞) := by
      refine (rVariationSeminorm_mono_exp _ (by norm_num : (0 : ℝ) < 2) hr _).trans ?_
      rwa [← ENNReal.ofReal_coe_nnreal]
    have hvr_tail : rVariationSeminorm {N : ℕ | 2 ≤ N} r (fun N ↦ tailAvg d N g m) ≤
        (C_at_nn : ℝ≥0∞) * M_log m := by
      refine (rVariationSeminorm_mono_exp _ (by norm_num : (0 : ℝ) < 2) hr _).trans
        (htail_v2.trans ?_)
      rw [ENNReal.ofReal_mul hCat_pos.le, ENNReal.ofReal_toReal (hM_fin m),
        ENNReal.ofReal_eq_coe_nnreal hCat_pos.le]
      rfl
    have hvr_inner : rVariationSeminorm {N : ℕ | 2 ≤ N} r inner ≤
        rVariationSeminorm {N : ℕ | 2 ≤ N} r (fun N ↦ primeLogLatticeAvg d N g m) +
          ((C_at_nn + C_at_nn : ℝ≥0) : ℝ≥0∞) * M_log m := by
      refine (rVariationSeminorm_add_le _ hr1 _ _).trans ?_
      have hmul := rVariationSeminorm_mul_le {N : ℕ | 2 ≤ N} hr1 alphaSeq
        (fun N ↦ primeLogLatticeAvg d N g m)
      have h1 : maximalSupSeminorm {N : ℕ | 2 ≤ N} alphaSeq *
            rVariationSeminorm {N : ℕ | 2 ≤ N} r (fun N ↦ primeLogLatticeAvg d N g m) ≤
          rVariationSeminorm {N : ℕ | 2 ≤ N} r (fun N ↦ primeLogLatticeAvg d N g m) := by
        calc _ ≤ 1 * rVariationSeminorm {N : ℕ | 2 ≤ N} r (fun N ↦ primeLogLatticeAvg d N g m) :=
              mul_le_mul' hsup_alpha le_rfl
          _ = _ := one_mul _
      have h2 : maximalSupSeminorm {N : ℕ | 2 ≤ N} (fun N ↦ primeLogLatticeAvg d N g m) *
            rVariationSeminorm {N : ℕ | 2 ≤ N} r alphaSeq ≤ (C_at_nn : ℝ≥0∞) * M_log m := by
        rw [mul_comm]; exact mul_le_mul' hvr_alpha le_rfl
      calc _ ≤ (rVariationSeminorm {N : ℕ | 2 ≤ N} r (fun N ↦ primeLogLatticeAvg d N g m) +
              (C_at_nn : ℝ≥0∞) * M_log m) + (C_at_nn : ℝ≥0∞) * M_log m :=
            add_le_add (hmul.trans (add_le_add h1 h2)) hvr_tail
        _ = rVariationSeminorm {N : ℕ | 2 ≤ N} r (fun N ↦ primeLogLatticeAvg d N g m) +
              ((C_at_nn + C_at_nn : ℝ≥0) : ℝ≥0∞) * M_log m := by
            push_cast; ring
    have hmul_tot := rVariationSeminorm_mul_le {N : ℕ | 2 ≤ N} hr1 ratioSeq inner
    calc rVariationSeminorm {N : ℕ | 2 ≤ N} r (fun N ↦ ratioSeq N * inner N)
        ≤ maximalSupSeminorm {N : ℕ | 2 ≤ N} ratioSeq *
              rVariationSeminorm {N : ℕ | 2 ≤ N} r inner +
            maximalSupSeminorm {N : ℕ | 2 ≤ N} inner *
              rVariationSeminorm {N : ℕ | 2 ≤ N} r ratioSeq := hmul_tot
      _ ≤ (C_rat_nn : ℝ≥0∞) *
              (rVariationSeminorm {N : ℕ | 2 ≤ N} r (fun N ↦ primeLogLatticeAvg d N g m) +
                ((C_at_nn + C_at_nn : ℝ≥0) : ℝ≥0∞) * M_log m) +
            (2 * M_log m) * (C_rat_nn : ℝ≥0∞) :=
          add_le_add (mul_le_mul' hsup_rat hvr_inner) (mul_le_mul' hsup_inner hvr_rat)
      _ = (C_rat_nn : ℝ≥0∞) *
              rVariationSeminorm {N : ℕ | 2 ≤ N} r (fun N ↦ primeLogLatticeAvg d N g m) +
            ((C_rat_nn * (C_at_nn + C_at_nn) + 2 * C_rat_nn : ℝ≥0) : ℝ≥0∞) * M_log m := by
          push_cast; ring
  refine (eLpNorm_mono_eNorm
    (g := (fun m ↦ (C_rat_nn : ℝ≥0∞) *
        rVariationFunctional {N : ℕ | 2 ≤ N} r (fun N ↦ primeLogLatticeAvg d N g) m) +
      (fun m ↦ ((C_rat_nn * (C_at_nn + C_at_nn) + 2 * C_rat_nn : ℝ≥0) : ℝ≥0∞) * M_log m))
    (measurable_of_countable _).aestronglyMeasurable
    fun m ↦ by simpa only [eNorm_eq_self, Pi.add_apply] using hpt_main m).trans ?_
  refine (eLpNorm_add_le hp1).trans ?_
  rw [eLpNorm_const_mul_count hp0 hpt, eLpNorm_const_mul_count hp0 hpt]
  calc (C_rat_nn : ℝ≥0∞) *
          eLpNorm (rVariationFunctional {N : ℕ | 2 ≤ N} r (fun N ↦ primeLogLatticeAvg d N g))
            p Measure.count +
        ((C_rat_nn * (C_at_nn + C_at_nn) + 2 * C_rat_nn : ℝ≥0) : ℝ≥0∞) *
          eLpNorm M_log p Measure.count
      ≤ (C_rat_nn : ℝ≥0∞) * ((C_log : ℝ≥0∞) * eLpNorm g p Measure.count) +
        ((C_rat_nn * (C_at_nn + C_at_nn) + 2 * C_rat_nn : ℝ≥0) : ℝ≥0∞) *
          ((C_M : ℝ≥0∞) * eLpNorm g p Measure.count) :=
        add_le_add (mul_le_mul' le_rfl hlog_vr) (mul_le_mul' le_rfl hM_lp)
    _ = (C_tot : ℝ≥0∞) * eLpNorm g p Measure.count := by
        dsimp only [C_tot]; push_cast; ring

end MeasureTheory.PrimeReduction
