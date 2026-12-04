/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SeparationProfile.WiringLower
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Wiring-Profile Lower Bounds from Separation Profiles

This module inverts the dyadic separation-profile sum inequality of
`PaperLib.Combinatorics.SimpleGraph.SeparationProfile.WiringLower` to obtain pointwise
multiplicative and asymptotic lower bounds on coarse wiring volumes and wiring profiles for
graphs whose separation profiles satisfy polynomial-logarithmic bounds.

## Main declarations

* `PaperLib.SimpleGraph.wiring_volume_ge_of_cutNumber_pos`,
  `PaperLib.SimpleGraph.wiring_volume_ge_of_vertexCheegerConstant_pos`:
  pointwise multiplicative volume lower bounds for coarse `k`-wirings of graphs with large cut
  number or uniform vertex Cheeger constant.
* `PaperLib.SimpleGraph.asympLE_wiringProfile_of_separationProfile_pos`,
  `PaperLib.SimpleGraph.asympLE_wiringProfile_of_separationProfile_zero`:
  asymptotic coarse wiring profile lower bounds from polynomial-logarithmic separation profiles
  (`\label{thm:sp-aw-wirsep-pos}`, `\label{thm:sp-aw-wirsep-zero}`).
-/

public section

open Finset
open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

section AnalyticInversion

private lemma log_two_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

private lemma log_add_two_pos {x : ℝ} (hx : 0 ≤ x) : 0 < Real.log (2 + x) :=
  Real.log_pos (by linarith)

private lemma clog_add_one_le_log {N : ℕ} (hN : 1 ≤ N) :
    ((Nat.clog 2 (N + 1) + 1 : ℕ) : ℝ) ≤ (3 / Real.log 2) * Real.log (2 + (N : ℝ)) := by
  have hpos : 0 < Nat.clog 2 (N + 1) := Nat.clog_pos (by norm_num) (by omega)
  have hlt : 2 ^ (Nat.clog 2 (N + 1) - 1) < N + 1 := by
    simpa [Nat.pred_eq_sub_one] using
      Nat.pow_pred_clog_lt_self 2 (by omega : 1 < N + 1)
  have hreal : ((2 : ℝ) ^ (Nat.clog 2 (N + 1) - 1)) ≤ 2 + (N : ℝ) := by
    have : 2 ^ (Nat.clog 2 (N + 1) - 1) ≤ 2 + N := by omega
    exact_mod_cast this
  have hlog' : ((Nat.clog 2 (N + 1) - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (2 + (N : ℝ)) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hreal
  rw [Nat.cast_sub hpos, Nat.cast_one] at hlog'
  have hdiv : (Nat.clog 2 (N + 1) : ℝ) - 1 ≤ Real.log (2 + (N : ℝ)) / Real.log 2 :=
    (le_div_iff₀ log_two_pos).mpr hlog'
  have h1_le : (1 : ℝ) ≤ Real.log (2 + (N : ℝ)) / Real.log 2 :=
    (one_le_div log_two_pos).mpr
      (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) N]))
  push_cast
  linarith [show (3 / Real.log 2) * Real.log (2 + (N : ℝ)) =
    3 * (Real.log (2 + (N : ℝ)) / Real.log 2) by ring]

private lemma log_mul_add_two_le {C x : ℝ} (hC : 1 ≤ C) (hx : 0 ≤ x) :
    Real.log (2 + C * x) ≤ (1 + Real.log C / Real.log 2) * Real.log (2 + x) := by
  have hC_pos : 0 < C := by linarith
  have h1 : 2 + C * x ≤ C * (2 + x) := by nlinarith
  have h2 : Real.log (2 + C * x) ≤ Real.log C + Real.log (2 + x) := by
    rw [← Real.log_mul hC_pos.ne' (by linarith)]
    exact Real.log_le_log (by positivity) h1
  have h3 : Real.log C ≤ (Real.log C / Real.log 2) * Real.log (2 + x) := by
    have hge : Real.log 2 ≤ Real.log (2 + x) := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log C = (Real.log C / Real.log 2) * Real.log 2 := by field_simp [log_two_pos.ne']
      _ ≤ (Real.log C / Real.log 2) * Real.log (2 + x) :=
          mul_le_mul_of_nonneg_left hge (div_nonneg (Real.log_nonneg hC) log_two_pos.le)
  linarith

private lemma geom_sum_two_rpow_neg_le {p : ℝ} (hp : 0 < p) (m : ℕ) :
    ∑ s ∈ Finset.range m, ((2 : ℝ) ^ (-p)) ^ s ≤ (1 - (2 : ℝ) ^ (-p))⁻¹ := by
  have hr_nonneg : 0 ≤ (2 : ℝ) ^ (-p) := by positivity
  have hr_lt_one : (2 : ℝ) ^ (-p) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hp)
  rw [geom_sum_eq hr_lt_one.ne]
  have h1 : 0 < 1 - (2 : ℝ) ^ (-p) := sub_pos.mpr hr_lt_one
  rw [show ((2 : ℝ) ^ (-p)) ^ m - 1 = -(1 - ((2 : ℝ) ^ (-p)) ^ m) by ring,
    show (2 : ℝ) ^ (-p) - 1 = -(1 - (2 : ℝ) ^ (-p)) by ring, neg_div_neg_eq, div_eq_mul_inv]
  have hle : 1 - ((2 : ℝ) ^ (-p)) ^ m ≤ 1 := by linarith [pow_nonneg hr_nonneg m]
  simpa using mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr h1.le)

/-- For `a > 0` and any `b : ℝ`, `(log (2 + x))^b ≤ K * (1 + x)^a` for all `x ≥ 0`. -/
private lemma exists_const_log_rpow_le_rpow {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 ≤ x → (Real.log (2 + x)) ^ b ≤ K * (1 + x) ^ a := by
  by_cases hb : b ≤ 0
  · refine ⟨(Real.log 2) ^ b, Real.rpow_pos_of_pos log_two_pos b, fun x hx ↦ ?_⟩
    have hlog : (Real.log (2 + x)) ^ b ≤ (Real.log 2) ^ b :=
      Real.rpow_le_rpow_of_nonpos log_two_pos (Real.log_le_log (by norm_num) (by linarith)) hb
    have hpow : (1 : ℝ) ≤ (1 + x) ^ a := Real.one_le_rpow (by linarith) ha.le
    calc (Real.log (2 + x)) ^ b ≤ (Real.log 2) ^ b := hlog
      _ = (Real.log 2) ^ b * 1 := (mul_one _).symm
      _ ≤ (Real.log 2) ^ b * (1 + x) ^ a :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg log_two_pos.le b)
  · push Not at hb
    set t : ℝ := a / b
    have ht : 0 < t := div_pos ha hb
    refine ⟨((2 : ℝ) ^ t / t) ^ b, by positivity, fun x hx ↦ ?_⟩
    have hlog_le : Real.log (2 + x) ≤ (2 + x) ^ t / t := by
      have h1 : t * Real.log (2 + x) = Real.log ((2 + x) ^ t) :=
        (Real.log_rpow (by linarith : (0 : ℝ) < 2 + x) t).symm
      have h2 : Real.log ((2 + x) ^ t) ≤ (2 + x) ^ t := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 2 + x) t)]
      rw [le_div_iff₀ ht, mul_comm]; linarith
    have h2 : (2 + x) ^ t / t ≤ ((2 : ℝ) ^ t / t) * (1 + x) ^ t := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ ht.le
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) ht.le
    have h3 : (Real.log (2 + x)) ^ b ≤ (((2 : ℝ) ^ t / t) * (1 + x) ^ t) ^ b :=
      Real.rpow_le_rpow (Real.log_nonneg (by linarith)) (hlog_le.trans h2) hb.le
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by linarith) t),
      ← Real.rpow_mul (by linarith), show t * b = a by simp [t, div_mul_cancel₀ _ hb.ne']] at h3
    exact h3

/-- For `r > 0`, `s : ℝ`, and `B > 0`, `(1 + x)^r * (log (2 + x))^s ≥ B` once `x` exceeds an
explicit threshold. -/
private lemma rpow_log_ge_of_large {r B : ℝ} (hr : 0 < r) (hB : 0 < B) (s : ℝ) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → B ≤ (1 + x) ^ r * (Real.log (2 + x)) ^ s := by
  obtain ⟨K, hK, hlogK⟩ := exists_const_log_rpow_le_rpow (half_pos hr) (-s)
  refine ⟨max 1 ((B * K) ^ (2 / r)), le_max_left _ _, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := by linarith [le_max_left (1 : ℝ) ((B * K) ^ (2 / r))]
  have hlogx : 0 < Real.log (2 + x) := log_add_two_pos hx0
  have hge : (B * K) ^ (2 / r) ≤ 1 + x := by
    have := le_max_right (1 : ℝ) ((B * K) ^ (2 / r))
    linarith
  have hpow_ge : B * K ≤ (1 + x) ^ (r / 2) := by
    have h := Real.rpow_le_rpow (by positivity) hge (by positivity : 0 ≤ r / 2)
    rw [← Real.rpow_mul (by positivity),
      show 2 / r * (r / 2) = 1 by field_simp [hr.ne'], Real.rpow_one] at h
    exact h
  have hstep := mul_le_mul_of_nonneg_right (hlogK x hx0) (Real.rpow_nonneg hlogx.le s)
  rw [← Real.rpow_add hlogx, neg_add_cancel, Real.rpow_zero] at hstep
  have hpow : (1 + x) ^ (r / 2) * (1 + x) ^ (r / 2) = (1 + x) ^ r := by
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  have hprod : K * B ≤ K * ((1 + x) ^ r * (Real.log (2 + x)) ^ s) := by
    calc K * B = B * K := mul_comm _ _
      _ ≤ (1 + x) ^ (r / 2) := hpow_ge
      _ = (1 + x) ^ (r / 2) * 1 := (mul_one _).symm
      _ ≤ (1 + x) ^ (r / 2) * (K * (1 + x) ^ (r / 2) * (Real.log (2 + x)) ^ s) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = K * ((1 + x) ^ (r / 2) * (1 + x) ^ (r / 2) * (Real.log (2 + x)) ^ s) := by ring
      _ = K * ((1 + x) ^ r * (Real.log (2 + x)) ^ s) := by rw [hpow]
  exact le_of_mul_le_mul_left hprod hK

private lemma dyadic_base_rpow_le {p : ℝ} (hp : 0 < p) {N s : ℕ} (hN : 1 ≤ N)
    (hs : s ≤ Nat.clog 2 (N + 1)) :
    (1 + (N : ℝ) / (2 : ℝ) ^ s) ^ p ≤
      (3 : ℝ) ^ p * (1 + (N : ℝ)) ^ p * ((2 : ℝ) ^ (-p)) ^ s := by
  have hpow_le : 2 ^ s ≤ 2 * N := by
    have h1 : 2 ^ s ≤ 2 ^ Nat.clog 2 (N + 1) := Nat.pow_le_pow_right (by norm_num) hs
    have hpos : 0 < Nat.clog 2 (N + 1) := Nat.clog_pos (by norm_num) (by omega)
    have hlt : 2 ^ (Nat.clog 2 (N + 1) - 1) < N + 1 := by
      simpa [Nat.pred_eq_sub_one] using
        Nat.pow_pred_clog_lt_self 2 (by omega : 1 < N + 1)
    have hmul : 2 ^ Nat.clog 2 (N + 1) = 2 * 2 ^ (Nat.clog 2 (N + 1) - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    omega
  have h1le : (1 : ℝ) ≤ 2 * ((N : ℝ) / (2 : ℝ) ^ s) := by
    rw [mul_div_assoc', one_le_div (by positivity)]
    exact_mod_cast hpow_le
  have h2 : (1 + (N : ℝ) / (2 : ℝ) ^ s) ^ p ≤ (3 * ((N : ℝ) / (2 : ℝ) ^ s)) ^ p :=
    Real.rpow_le_rpow (by positivity) (by linarith) hp.le
  rw [Real.mul_rpow (by norm_num) (by positivity),
    Real.div_rpow (Nat.cast_nonneg N) (by positivity)] at h2
  have hN_le : (N : ℝ) ^ p ≤ (1 + (N : ℝ)) ^ p :=
    Real.rpow_le_rpow (Nat.cast_nonneg N) (by linarith) hp.le
  have hpow_eq : ((2 : ℝ) ^ s) ^ p = (((2 : ℝ) ^ (-p)) ^ s)⁻¹ := by
    rw [← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-p)) s, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    congr 1; ring
  rw [hpow_eq, div_inv_eq_mul] at h2
  calc (1 + (N : ℝ) / (2 : ℝ) ^ s) ^ p
      ≤ (3 : ℝ) ^ p * ((N : ℝ) ^ p * ((2 : ℝ) ^ (-p)) ^ s) := h2
    _ ≤ (3 : ℝ) ^ p * ((1 + (N : ℝ)) ^ p * ((2 : ℝ) ^ (-p)) ^ s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN_le (by positivity)) (by positivity)
    _ = (3 : ℝ) ^ p * (1 + (N : ℝ)) ^ p * ((2 : ℝ) ^ (-p)) ^ s := by ring

/-- Dyadic sum upper bound for `p > 0` and arbitrary `q : ℝ`. -/
private lemma dyadic_sum_rpow_log_le_of_pos {p : ℝ} (hp : 0 < p) (q : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ s ∈ Finset.range (Nat.clog 2 (N + 1) + 1),
        (1 + (N : ℝ) / (2 : ℝ) ^ s) ^ p * (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q ≤
      K * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q := by
  set G : ℝ := (1 - (2 : ℝ) ^ (-p))⁻¹
  have hG : 0 < G := by
    refine inv_pos.mpr (sub_pos.mpr ?_)
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hp)
  by_cases hq : 0 ≤ q
  · refine ⟨(3 : ℝ) ^ p * G, by positivity, fun N hN ↦ ?_⟩
    have hlogN_nn : 0 ≤ Real.log (2 + (N : ℝ)) := (log_add_two_pos (Nat.cast_nonneg N)).le
    have hterm : ∀ s ∈ Finset.range (Nat.clog 2 (N + 1) + 1),
        (1 + (N : ℝ) / (2 : ℝ) ^ s) ^ p * (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q ≤
        (3 : ℝ) ^ p * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q *
          ((2 : ℝ) ^ (-p)) ^ s := by
      intro s hs
      have hbase := dyadic_base_rpow_le hp hN (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
      have hxs : 0 ≤ (N : ℝ) / (2 : ℝ) ^ s := by positivity
      have hlog : (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q ≤ (Real.log (2 + (N : ℝ))) ^ q := by
        refine Real.rpow_le_rpow (log_add_two_pos hxs).le
          (Real.log_le_log (by positivity) ?_) hq
        linarith [div_le_self (Nat.cast_nonneg N)
          (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := s))]
      calc (1 + (N : ℝ) / (2 : ℝ) ^ s) ^ p * (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q
          ≤ ((3 : ℝ) ^ p * (1 + (N : ℝ)) ^ p * ((2 : ℝ) ^ (-p)) ^ s) *
              (Real.log (2 + (N : ℝ))) ^ q :=
            mul_le_mul hbase hlog (Real.rpow_nonneg (log_add_two_pos hxs).le q) (by positivity)
        _ = (3 : ℝ) ^ p * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q *
              ((2 : ℝ) ^ (-p)) ^ s := by ring
    calc ∑ s ∈ Finset.range (Nat.clog 2 (N + 1) + 1),
            (1 + (N : ℝ) / (2 : ℝ) ^ s) ^ p * (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q
        ≤ ∑ s ∈ Finset.range (Nat.clog 2 (N + 1) + 1),
            (3 : ℝ) ^ p * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q *
              ((2 : ℝ) ^ (-p)) ^ s := Finset.sum_le_sum hterm
      _ = (3 : ℝ) ^ p * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q *
            ∑ s ∈ Finset.range (Nat.clog 2 (N + 1) + 1), ((2 : ℝ) ^ (-p)) ^ s := by
          rw [← Finset.mul_sum]
      _ ≤ (3 : ℝ) ^ p * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q * G :=
          mul_le_mul_of_nonneg_left (geom_sum_two_rpow_neg_le hp _)
            (mul_nonneg (by positivity) (Real.rpow_nonneg hlogN_nn q))
      _ = (3 : ℝ) ^ p * G * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q := by ring
  · push Not at hq
    obtain ⟨K_tail, hK_tail, htail_bound⟩ := exists_const_log_rpow_le_rpow (half_pos hp) (1 - q)
    set K₁ : ℝ := (3 : ℝ) ^ p * (4 : ℝ) ^ (-q) * G
    set K₂ : ℝ := (3 : ℝ) ^ p * (Real.log 2) ^ q * (3 / Real.log 2) * K_tail
    have hK₁_pos : 0 < K₁ := by positivity
    have hK₂_pos : 0 < K₂ :=
      mul_pos (mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos log_two_pos q))
        (div_pos (by norm_num) log_two_pos)) hK_tail
    refine ⟨K₁ + K₂, add_pos hK₁_pos hK₂_pos, fun N hN ↦ ?_⟩
    have hlogN_pos : 0 < Real.log (2 + (N : ℝ)) := log_add_two_pos (Nat.cast_nonneg N)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    let R := Finset.range (Nat.clog 2 (N + 1) + 1)
    let P (s : ℕ) : Prop := (2 : ℝ) ^ s ≤ Real.sqrt (1 + (N : ℝ))
    classical
    have hsplit :
        ∑ s ∈ R, (1 + (N : ℝ) / (2 : ℝ) ^ s) ^ p * (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q =
        (∑ s ∈ R.filter P,
          (1 + (N : ℝ) / (2 : ℝ) ^ s) ^ p * (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q) +
        (∑ s ∈ R.filter (fun s ↦ ¬ P s),
          (1 + (N : ℝ) / (2 : ℝ) ^ s) ^ p * (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q) :=
      (Finset.sum_filter_add_sum_filter_not R P _).symm
    have hhead :
        ∑ s ∈ R.filter P,
          (1 + (N : ℝ) / (2 : ℝ) ^ s) ^ p * (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q ≤
        K₁ * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q := by
      have hterm : ∀ s ∈ R.filter P,
          (1 + (N : ℝ) / (2 : ℝ) ^ s) ^ p * (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q ≤
          (3 : ℝ) ^ p * (4 : ℝ) ^ (-q) * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q *
            ((2 : ℝ) ^ (-p)) ^ s := by
        intro s hs
        obtain ⟨hs_r, hs_le⟩ := Finset.mem_filter.mp hs
        have hbase := dyadic_base_rpow_le hp hN (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_r))
        have hxs : 0 ≤ (N : ℝ) / (2 : ℝ) ^ s := by positivity
        have hlog_ge : (Real.log (2 + (N : ℝ))) / 4 ≤ Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s) := by
          set u : ℝ := Real.sqrt (1 + (N : ℝ))
          have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
          have hu_sq : u ^ 2 = 1 + (N : ℝ) := Real.sq_sqrt (by linarith)
          have hge_u : u / 2 ≤ (N : ℝ) / (2 : ℝ) ^ s := by
            calc u / 2 = ((1 + (N : ℝ)) / 2) / u := by field_simp [hu_pos.ne']; linarith [hu_sq]
              _ ≤ (N : ℝ) / (2 : ℝ) ^ s :=
                  div_le_div₀ (by linarith) (by linarith) (by positivity) hs_le
          have h4 : 2 + (N : ℝ) ≤ (2 + (N : ℝ) / (2 : ℝ) ^ s) ^ 4 := by
            have hexp : (2 + u / 2) ^ 4 = 16 + 16 * u + 6 * u ^ 2 + u ^ 3 + u ^ 4 / 16 := by ring
            have hstep1 : 2 + (N : ℝ) ≤ (2 + u / 2) ^ 4 := by
              have : 0 ≤ u ^ 3 := by positivity
              have : 0 ≤ u ^ 4 := by positivity
              nlinarith
            exact hstep1.trans (pow_le_pow_left₀ (by linarith) (by linarith) 4)
          have hlog4 : Real.log (2 + (N : ℝ)) ≤ 4 * Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s) := by
            calc Real.log (2 + (N : ℝ))
                ≤ Real.log ((2 + (N : ℝ) / (2 : ℝ) ^ s) ^ 4) :=
                  Real.log_le_log (by linarith) h4
              _ = 4 * Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s) := by rw [Real.log_pow]; norm_num
          linarith
        have hlog_rpow :
            (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q ≤
              (4 : ℝ) ^ (-q) * (Real.log (2 + (N : ℝ))) ^ q := by
          have h1 : (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q ≤
              ((Real.log (2 + (N : ℝ))) / 4) ^ q :=
            Real.rpow_le_rpow_of_nonpos (div_pos hlogN_pos (by norm_num)) hlog_ge hq.le
          have h4eq : ((Real.log (2 + (N : ℝ))) / 4) ^ q =
              (4 : ℝ) ^ (-q) * (Real.log (2 + (N : ℝ))) ^ q := by
            rw [Real.div_rpow hlogN_pos.le (by norm_num), div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), mul_comm]
          exact h1.trans_eq h4eq
        calc (1 + (N : ℝ) / (2 : ℝ) ^ s) ^ p * (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q
            ≤ ((3 : ℝ) ^ p * (1 + (N : ℝ)) ^ p * ((2 : ℝ) ^ (-p)) ^ s) *
                ((4 : ℝ) ^ (-q) * (Real.log (2 + (N : ℝ))) ^ q) :=
              mul_le_mul hbase hlog_rpow
                (Real.rpow_nonneg (log_add_two_pos hxs).le q) (by positivity)
          _ = (3 : ℝ) ^ p * (4 : ℝ) ^ (-q) * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q *
                ((2 : ℝ) ^ (-p)) ^ s := by ring
      have hfac_nn : 0 ≤ (3 : ℝ) ^ p * (4 : ℝ) ^ (-q) * (1 + (N : ℝ)) ^ p *
          (Real.log (2 + (N : ℝ))) ^ q :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hlogN_pos.le q)
      calc ∑ s ∈ R.filter P,
            (1 + (N : ℝ) / (2 : ℝ) ^ s) ^ p * (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q
          ≤ ∑ s ∈ R.filter P,
            (3 : ℝ) ^ p * (4 : ℝ) ^ (-q) * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q *
              ((2 : ℝ) ^ (-p)) ^ s := Finset.sum_le_sum hterm
        _ ≤ ∑ s ∈ R,
            (3 : ℝ) ^ p * (4 : ℝ) ^ (-q) * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q *
              ((2 : ℝ) ^ (-p)) ^ s :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              mul_nonneg hfac_nn (by positivity)
        _ = (3 : ℝ) ^ p * (4 : ℝ) ^ (-q) * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q *
              ∑ s ∈ R, ((2 : ℝ) ^ (-p)) ^ s := by rw [← Finset.mul_sum]
        _ ≤ (3 : ℝ) ^ p * (4 : ℝ) ^ (-q) * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q * G :=
            mul_le_mul_of_nonneg_left (geom_sum_two_rpow_neg_le hp _) hfac_nn
        _ = K₁ * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q := by ring
    have htail :
        ∑ s ∈ R.filter (fun s ↦ ¬ P s),
          (1 + (N : ℝ) / (2 : ℝ) ^ s) ^ p * (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q ≤
        K₂ * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q := by
      have hterm : ∀ s ∈ R.filter (fun s ↦ ¬ P s),
          (1 + (N : ℝ) / (2 : ℝ) ^ s) ^ p * (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q ≤
          (3 : ℝ) ^ p * (1 + (N : ℝ)) ^ (p / 2) * (Real.log 2) ^ q := by
        intro s hs
        obtain ⟨_, hs_gt⟩ := Finset.mem_filter.mp hs
        have hxs : 0 ≤ (N : ℝ) / (2 : ℝ) ^ s := by positivity
        have hgt : Real.sqrt (1 + (N : ℝ)) < (2 : ℝ) ^ s := lt_of_not_ge hs_gt
        have hpos_sqrt : 0 < Real.sqrt (1 + (N : ℝ)) := Real.sqrt_pos.mpr (by linarith)
        have hdiv_le : (N : ℝ) / (2 : ℝ) ^ s ≤ Real.sqrt (1 + (N : ℝ)) := by
          calc (N : ℝ) / (2 : ℝ) ^ s
              ≤ (1 + (N : ℝ)) / Real.sqrt (1 + (N : ℝ)) :=
                div_le_div₀ (by linarith) (by linarith) hpos_sqrt hgt.le
            _ = Real.sqrt (1 + (N : ℝ)) := by
                field_simp [hpos_sqrt.ne']
                exact (Real.sq_sqrt (by linarith)).symm
        have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (1 + (N : ℝ)) := by
          have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + (N : ℝ) by linarith)
          rwa [Real.sqrt_one] at this
        have hbase : (1 + (N : ℝ) / (2 : ℝ) ^ s) ^ p ≤
            (3 : ℝ) ^ p * (1 + (N : ℝ)) ^ (p / 2) := by
          calc (1 + (N : ℝ) / (2 : ℝ) ^ s) ^ p
              ≤ (3 * Real.sqrt (1 + (N : ℝ))) ^ p :=
                Real.rpow_le_rpow (by positivity) (by linarith) hp.le
            _ = (3 : ℝ) ^ p * (Real.sqrt (1 + (N : ℝ))) ^ p :=
                Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _)
            _ = (3 : ℝ) ^ p * (1 + (N : ℝ)) ^ (p / 2) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; congr 2; ring
        have hlog_le : (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q ≤ (Real.log 2) ^ q :=
          Real.rpow_le_rpow_of_nonpos log_two_pos
            (Real.log_le_log (by norm_num) (by linarith)) hq.le
        exact mul_le_mul hbase hlog_le (Real.rpow_nonneg (log_add_two_pos hxs).le q) (by positivity)
      have hcard_le : ((R.filter (fun s ↦ ¬ P s)).card : ℝ) ≤
          (3 / Real.log 2) * Real.log (2 + (N : ℝ)) := by
        have h1 : (R.filter (fun s ↦ ¬ P s)).card ≤ Nat.clog 2 (N + 1) + 1 :=
          (Finset.card_filter_le _ _).trans (by simp [R])
        exact (Nat.cast_le.mpr h1).trans (clog_add_one_le_log hN)
      have htb := htail_bound (N : ℝ) (Nat.cast_nonneg N)
      have hpow_mul : (1 + (N : ℝ)) ^ (p / 2) * (1 + (N : ℝ)) ^ (p / 2) = (1 + (N : ℝ)) ^ p := by
        rw [← Real.rpow_add (by linarith)]; congr 1; ring
      have hlog_mul : Real.log (2 + (N : ℝ)) =
          (Real.log (2 + (N : ℝ))) ^ (1 - q) * (Real.log (2 + (N : ℝ))) ^ q := by
        rw [← Real.rpow_add hlogN_pos, sub_add_cancel, Real.rpow_one]
      have hconst_nn : 0 ≤ (3 : ℝ) ^ p * (1 + (N : ℝ)) ^ (p / 2) * (Real.log 2) ^ q :=
        mul_nonneg (by positivity) (Real.rpow_nonneg log_two_pos.le q)
      have hcoef_nn : 0 ≤ (3 : ℝ) ^ p * (Real.log 2) ^ q * (3 / Real.log 2) :=
        mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg log_two_pos.le q))
          (div_nonneg (by norm_num) log_two_pos.le)
      calc ∑ s ∈ R.filter (fun s ↦ ¬ P s),
            (1 + (N : ℝ) / (2 : ℝ) ^ s) ^ p * (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q
          ≤ ∑ _s ∈ R.filter (fun s ↦ ¬ P s),
            (3 : ℝ) ^ p * (1 + (N : ℝ)) ^ (p / 2) * (Real.log 2) ^ q := Finset.sum_le_sum hterm
        _ = ((R.filter (fun s ↦ ¬ P s)).card : ℝ) *
              ((3 : ℝ) ^ p * (1 + (N : ℝ)) ^ (p / 2) * (Real.log 2) ^ q) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((3 / Real.log 2) * Real.log (2 + (N : ℝ))) *
              ((3 : ℝ) ^ p * (1 + (N : ℝ)) ^ (p / 2) * (Real.log 2) ^ q) :=
            mul_le_mul_of_nonneg_right hcard_le hconst_nn
        _ = (3 : ℝ) ^ p * (Real.log 2) ^ q * (3 / Real.log 2) *
              ((1 + (N : ℝ)) ^ (p / 2) * (Real.log (2 + (N : ℝ))) ^ (1 - q)) *
              (Real.log (2 + (N : ℝ))) ^ q := by
            conv_lhs => rw [hlog_mul]
            ring
        _ ≤ (3 : ℝ) ^ p * (Real.log 2) ^ q * (3 / Real.log 2) *
              ((1 + (N : ℝ)) ^ (p / 2) * (K_tail * (1 + (N : ℝ)) ^ (p / 2))) *
              (Real.log (2 + (N : ℝ))) ^ q := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left htb (by positivity)) hcoef_nn)
              (Real.rpow_nonneg hlogN_pos.le q)
        _ = K₂ * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q := by
            calc (3 : ℝ) ^ p * (Real.log 2) ^ q * (3 / Real.log 2) *
                  ((1 + (N : ℝ)) ^ (p / 2) * (K_tail * (1 + (N : ℝ)) ^ (p / 2))) *
                  (Real.log (2 + (N : ℝ))) ^ q
                = K₂ * ((1 + (N : ℝ)) ^ (p / 2) * (1 + (N : ℝ)) ^ (p / 2)) *
                    (Real.log (2 + (N : ℝ))) ^ q := by simp only [K₂]; ring
              _ = K₂ * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q := by rw [hpow_mul]
    rw [hsplit]
    linarith

/-- Dyadic sum upper bound for `p = 0` and `q ≥ 0`. -/
private lemma dyadic_sum_log_le_of_zero {q : ℝ} (hq : 0 ≤ q) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ s ∈ Finset.range (Nat.clog 2 (N + 1) + 1),
        (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q ≤
      K * (Real.log (2 + (N : ℝ))) ^ (q + 1) := by
  refine ⟨3 / Real.log 2, div_pos (by norm_num) log_two_pos, fun N hN ↦ ?_⟩
  have hlogN_pos : 0 < Real.log (2 + (N : ℝ)) := log_add_two_pos (Nat.cast_nonneg N)
  have hterm : ∀ s ∈ Finset.range (Nat.clog 2 (N + 1) + 1),
      (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q ≤ (Real.log (2 + (N : ℝ))) ^ q := by
    intro s _
    have hxs : 0 ≤ (N : ℝ) / (2 : ℝ) ^ s := by positivity
    refine Real.rpow_le_rpow (log_add_two_pos hxs).le (Real.log_le_log (by positivity) ?_) hq
    linarith [div_le_self (Nat.cast_nonneg N) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := s))]
  calc ∑ s ∈ Finset.range (Nat.clog 2 (N + 1) + 1),
          (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q
      ≤ ∑ _s ∈ Finset.range (Nat.clog 2 (N + 1) + 1), (Real.log (2 + (N : ℝ))) ^ q :=
        Finset.sum_le_sum hterm
    _ = ((Nat.clog 2 (N + 1) + 1 : ℕ) : ℝ) * (Real.log (2 + (N : ℝ))) ^ q := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((3 / Real.log 2) * Real.log (2 + (N : ℝ))) * (Real.log (2 + (N : ℝ))) ^ q :=
        mul_le_mul_of_nonneg_right (clog_add_one_le_log hN) (Real.rpow_nonneg hlogN_pos.le q)
    _ = (3 / Real.log 2) * (Real.log (2 + (N : ℝ))) ^ (q + 1) := by
        rw [Real.rpow_add hlogN_pos, Real.rpow_one]; ring

private lemma sum_separationProfile_le_of_asympLE_pos {W : Type*} {Y : SimpleGraph W}
    {p q : ℝ} (hp : 0 < p)
    (hY : AsympLE (separationProfile Y) (fun x ↦ (1 + x) ^ p * (Real.log (2 + x)) ^ q)) :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ s ∈ Finset.range (Nat.clog 2 (N + 1) + 1),
        separationProfile Y ((N : ℝ) / (2 : ℝ) ^ s) ≤
      M * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q := by
  obtain ⟨C, hC, hC_le⟩ := (asympLE_def _ _).mp hY
  obtain ⟨K_dyad, hK_dyad, hdyad⟩ := dyadic_sum_rpow_log_le_of_pos hp q
  obtain ⟨K_tail, hK_tail, htail⟩ := exists_const_log_rpow_le_rpow hp (1 - q)
  set C₁ : ℝ := max C 1
  have hC₁ : 1 ≤ C₁ := le_max_right C 1
  have hC₁_pos : 0 < C₁ := by linarith
  set L_hi : ℝ := 1 + Real.log C₁ / Real.log 2
  have hL_hi_pos : 0 < L_hi := by
    have : 0 ≤ Real.log C₁ / Real.log 2 := div_nonneg (Real.log_nonneg hC₁) log_two_pos.le
    linarith
  set c_lo : ℝ := min C 1
  have hc_lo_pos : 0 < c_lo := lt_min hC zero_lt_one
  have hc_lo_inv_ge1 : 1 ≤ c_lo⁻¹ := (one_le_inv₀ hc_lo_pos).mpr (min_le_right C 1)
  set L_lo_inv : ℝ := 1 + Real.log c_lo⁻¹ / Real.log 2
  have hL_lo_inv_pos : 0 < L_lo_inv := by
    have : 0 ≤ Real.log c_lo⁻¹ / Real.log 2 :=
      div_nonneg (Real.log_nonneg hc_lo_inv_ge1) log_two_pos.le
    linarith
  set A_log : ℝ := if 0 ≤ q then L_hi ^ q else (L_lo_inv⁻¹) ^ q
  have hA_log_pos : 0 < A_log := by
    dsimp only [A_log]
    split_ifs
    · exact Real.rpow_pos_of_pos hL_hi_pos q
    · exact Real.rpow_pos_of_pos (inv_pos.mpr hL_lo_inv_pos) q
  have hlog_rpow_C : ∀ x : ℝ, 0 ≤ x →
      (Real.log (2 + C * x)) ^ q ≤ A_log * (Real.log (2 + x)) ^ q := by
    intro x hx
    have hCx_nn : 0 ≤ C * x := mul_nonneg hC.le hx
    by_cases hq : 0 ≤ q
    · simp only [A_log, hq, ↓reduceIte]
      have hle : Real.log (2 + C * x) ≤ L_hi * Real.log (2 + x) := by
        have h1 : Real.log (2 + C * x) ≤ Real.log (2 + C₁ * x) :=
          Real.log_le_log (by positivity) (by nlinarith [le_max_left C 1])
        exact h1.trans (log_mul_add_two_le hC₁ hx)
      calc (Real.log (2 + C * x)) ^ q ≤ (L_hi * Real.log (2 + x)) ^ q :=
            Real.rpow_le_rpow (log_add_two_pos hCx_nn).le hle hq
        _ = L_hi ^ q * (Real.log (2 + x)) ^ q :=
            Real.mul_rpow hL_hi_pos.le (Real.log_nonneg (by linarith))
    · simp only [A_log, hq, ↓reduceIte]
      push Not at hq
      have hlo : L_lo_inv⁻¹ * Real.log (2 + x) ≤ Real.log (2 + C * x) := by
        have h1 : 2 + x ≤ c_lo⁻¹ * (2 + C * x) := by
          have : c_lo * (2 + x) ≤ 2 + C * x := by
            nlinarith [min_le_left C 1, min_le_right C 1]
          rwa [le_inv_mul_iff₀ hc_lo_pos]
        have h2 : Real.log (2 + x) ≤ Real.log c_lo⁻¹ + Real.log (2 + C * x) := by
          rw [← Real.log_mul (inv_pos.mpr hc_lo_pos).ne' (by positivity)]
          exact Real.log_le_log (by linarith) h1
        have h3 : Real.log c_lo⁻¹ ≤ (Real.log c_lo⁻¹ / Real.log 2) * Real.log (2 + C * x) := by
          calc Real.log c_lo⁻¹ = (Real.log c_lo⁻¹ / Real.log 2) * Real.log 2 := by
                field_simp [log_two_pos.ne']
            _ ≤ (Real.log c_lo⁻¹ / Real.log 2) * Real.log (2 + C * x) :=
                mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by linarith))
                  (div_nonneg (Real.log_nonneg hc_lo_inv_ge1) log_two_pos.le)
        rw [inv_mul_le_iff₀ hL_lo_inv_pos]
        linarith
      calc (Real.log (2 + C * x)) ^ q ≤ (L_lo_inv⁻¹ * Real.log (2 + x)) ^ q :=
            Real.rpow_le_rpow_of_nonpos
              (mul_pos (inv_pos.mpr hL_lo_inv_pos) (log_add_two_pos hx)) hlo hq.le
        _ = (L_lo_inv⁻¹) ^ q * (Real.log (2 + x)) ^ q :=
            Real.mul_rpow (inv_nonneg.mpr hL_lo_inv_pos.le) (Real.log_nonneg (by linarith))
  have hM_pos : 0 < C * C₁ ^ p * A_log * K_dyad + C * (3 / Real.log 2) * K_tail :=
    add_pos (mul_pos (mul_pos (mul_pos hC (Real.rpow_pos_of_pos hC₁_pos p)) hA_log_pos) hK_dyad)
      (mul_pos (mul_pos hC (div_pos (by norm_num) log_two_pos)) hK_tail)
  refine ⟨C * C₁ ^ p * A_log * K_dyad + C * (3 / Real.log 2) * K_tail, hM_pos, fun N hN ↦ ?_⟩
  have hlogN_pos : 0 < Real.log (2 + (N : ℝ)) := log_add_two_pos (Nat.cast_nonneg N)
  have hterm : ∀ s ∈ Finset.range (Nat.clog 2 (N + 1) + 1),
      separationProfile Y ((N : ℝ) / (2 : ℝ) ^ s) ≤
      (C * C₁ ^ p * A_log) *
        ((1 + (N : ℝ) / (2 : ℝ) ^ s) ^ p * (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q) + C := by
    intro s _
    set x : ℝ := (N : ℝ) / (2 : ℝ) ^ s
    have hx : 0 ≤ x := by positivity
    have hCx_nn : 0 ≤ C * x := mul_nonneg hC.le hx
    have h1 := hC_le x hx
    have h2 : (1 + C * x) ^ p ≤ C₁ ^ p * (1 + x) ^ p := by
      calc (1 + C * x) ^ p ≤ (C₁ * (1 + x)) ^ p :=
            Real.rpow_le_rpow (by positivity) (by nlinarith [le_max_left C 1]) hp.le
        _ = C₁ ^ p * (1 + x) ^ p := Real.mul_rpow hC₁_pos.le (by linarith)
    have h4 : (1 + C * x) ^ p * (Real.log (2 + C * x)) ^ q ≤
        (C₁ ^ p * A_log) * ((1 + x) ^ p * (Real.log (2 + x)) ^ q) := by
      calc (1 + C * x) ^ p * (Real.log (2 + C * x)) ^ q
          ≤ (C₁ ^ p * (1 + x) ^ p) * (A_log * (Real.log (2 + x)) ^ q) :=
            mul_le_mul h2 (hlog_rpow_C x hx)
              (Real.rpow_nonneg (log_add_two_pos hCx_nn).le q) (by positivity)
        _ = (C₁ ^ p * A_log) * ((1 + x) ^ p * (Real.log (2 + x)) ^ q) := by ring
    linarith [mul_le_mul_of_nonneg_left h4 hC.le]
  have hconst_sum : ((Nat.clog 2 (N + 1) + 1 : ℕ) : ℝ) * C ≤
      C * (3 / Real.log 2) * K_tail * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q := by
    have htb := htail (N : ℝ) (Nat.cast_nonneg N)
    have hlog_mul : Real.log (2 + (N : ℝ)) =
        (Real.log (2 + (N : ℝ))) ^ (1 - q) * (Real.log (2 + (N : ℝ))) ^ q := by
      rw [← Real.rpow_add hlogN_pos, sub_add_cancel, Real.rpow_one]
    have hcoef_nn : 0 ≤ C * (3 / Real.log 2) :=
      mul_nonneg hC.le (div_nonneg (by norm_num) log_two_pos.le)
    calc ((Nat.clog 2 (N + 1) + 1 : ℕ) : ℝ) * C
        ≤ ((3 / Real.log 2) * Real.log (2 + (N : ℝ))) * C :=
          mul_le_mul_of_nonneg_right (clog_add_one_le_log hN) hC.le
      _ = C * (3 / Real.log 2) * (Real.log (2 + (N : ℝ))) ^ (1 - q) *
            (Real.log (2 + (N : ℝ))) ^ q := by
          conv_lhs => rw [hlog_mul]
          ring
      _ ≤ C * (3 / Real.log 2) * (K_tail * (1 + (N : ℝ)) ^ p) *
            (Real.log (2 + (N : ℝ))) ^ q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htb hcoef_nn)
            (Real.rpow_nonneg hlogN_pos.le q)
      _ = C * (3 / Real.log 2) * K_tail * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q := by
          ring
  calc ∑ s ∈ Finset.range (Nat.clog 2 (N + 1) + 1),
          separationProfile Y ((N : ℝ) / (2 : ℝ) ^ s)
      ≤ ∑ s ∈ Finset.range (Nat.clog 2 (N + 1) + 1),
          ((C * C₁ ^ p * A_log) *
            ((1 + (N : ℝ) / (2 : ℝ) ^ s) ^ p * (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q) + C) :=
        Finset.sum_le_sum hterm
    _ = (C * C₁ ^ p * A_log) *
          (∑ s ∈ Finset.range (Nat.clog 2 (N + 1) + 1),
            (1 + (N : ℝ) / (2 : ℝ) ^ s) ^ p * (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ s)) ^ q) +
          ((Nat.clog 2 (N + 1) + 1 : ℕ) : ℝ) * C := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
    _ ≤ (C * C₁ ^ p * A_log) * (K_dyad * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q) +
          C * (3 / Real.log 2) * K_tail * (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q :=
        add_le_add (mul_le_mul_of_nonneg_left (hdyad N hN) (by positivity)) hconst_sum
    _ = (C * C₁ ^ p * A_log * K_dyad + C * (3 / Real.log 2) * K_tail) *
          (1 + (N : ℝ)) ^ p * (Real.log (2 + (N : ℝ))) ^ q := by ring

private lemma sum_separationProfile_le_of_asympLE_zero {W : Type*} {Y : SimpleGraph W}
    {q : ℝ} (hq : 0 ≤ q)
    (hY : AsympLE (separationProfile Y) (fun x ↦ (Real.log (2 + x)) ^ q)) :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ s ∈ Finset.range (Nat.clog 2 (N + 1) + 1),
        separationProfile Y ((N : ℝ) / (2 : ℝ) ^ s) ≤
      M * (Real.log (2 + (N : ℝ))) ^ (q + 1) := by
  obtain ⟨C_Y, hC_Y, hY_le⟩ := (asympLE_def _ _).mp hY
  obtain ⟨K_dyad, hK_dyad, hdyad⟩ := dyadic_sum_log_le_of_zero hq
  set C₁ : ℝ := max C_Y 1
  have hC₁ : 1 ≤ C₁ := le_max_right C_Y 1
  set L_hi : ℝ := 1 + Real.log C₁ / Real.log 2
  have hL_hi_pos : 0 < L_hi := by
    have : 0 ≤ Real.log C₁ / Real.log 2 := div_nonneg (Real.log_nonneg hC₁) log_two_pos.le
    linarith
  have hM_pos : 0 < C_Y * L_hi ^ q * K_dyad + C_Y * (3 / Real.log 2) * (Real.log 2) ^ (-q) :=
    add_pos (mul_pos (mul_pos hC_Y (Real.rpow_pos_of_pos hL_hi_pos q)) hK_dyad)
      (mul_pos (mul_pos hC_Y (div_pos (by norm_num) log_two_pos))
        (Real.rpow_pos_of_pos log_two_pos (-q)))
  refine ⟨C_Y * L_hi ^ q * K_dyad + C_Y * (3 / Real.log 2) * (Real.log 2) ^ (-q), hM_pos,
    fun N hN ↦ ?_⟩
  have hlogN_pos : 0 < Real.log (2 + (N : ℝ)) := log_add_two_pos (Nat.cast_nonneg N)
  have hterm : ∀ i ∈ Finset.range (Nat.clog 2 (N + 1) + 1),
      separationProfile Y ((N : ℝ) / (2 : ℝ) ^ i) ≤
      C_Y * L_hi ^ q * (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ i)) ^ q + C_Y := by
    intro i _
    set u : ℝ := (N : ℝ) / (2 : ℝ) ^ i
    have hu : 0 ≤ u := by positivity
    have hCYu : 0 ≤ C_Y * u := mul_nonneg hC_Y.le hu
    have h2 : Real.log (2 + C_Y * u) ≤ L_hi * Real.log (2 + u) :=
      (Real.log_le_log (by positivity) (by nlinarith [le_max_left C_Y 1])).trans
        (log_mul_add_two_le hC₁ hu)
    have h3 : (Real.log (2 + C_Y * u)) ^ q ≤ L_hi ^ q * (Real.log (2 + u)) ^ q := by
      calc (Real.log (2 + C_Y * u)) ^ q ≤ (L_hi * Real.log (2 + u)) ^ q :=
            Real.rpow_le_rpow (log_add_two_pos hCYu).le h2 hq
        _ = L_hi ^ q * (Real.log (2 + u)) ^ q :=
            Real.mul_rpow hL_hi_pos.le (Real.log_nonneg (by linarith))
    linarith [hY_le u hu, mul_le_mul_of_nonneg_left h3 hC_Y.le]
  have h1_le_q : 1 ≤ (Real.log 2) ^ (-q) * (Real.log (2 + (N : ℝ))) ^ q := by
    have hge : (Real.log 2) ^ q ≤ (Real.log (2 + (N : ℝ))) ^ q :=
      Real.rpow_le_rpow log_two_pos.le
        (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) N])) hq
    calc (1 : ℝ) = (Real.log 2) ^ (-q) * (Real.log 2) ^ q := by
          rw [← Real.rpow_add log_two_pos, neg_add_cancel, Real.rpow_zero]
      _ ≤ (Real.log 2) ^ (-q) * (Real.log (2 + (N : ℝ))) ^ q :=
          mul_le_mul_of_nonneg_left hge (Real.rpow_nonneg log_two_pos.le (-q))
  have hmul : Real.log (2 + (N : ℝ)) * (Real.log (2 + (N : ℝ))) ^ q =
      (Real.log (2 + (N : ℝ))) ^ (q + 1) := by
    rw [Real.rpow_add hlogN_pos, Real.rpow_one]; ring
  have hstep1 : C_Y * L_hi ^ q *
      (∑ i ∈ Finset.range (Nat.clog 2 (N + 1) + 1),
        (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ i)) ^ q) ≤
      C_Y * L_hi ^ q * (K_dyad * (Real.log (2 + (N : ℝ))) ^ (q + 1)) :=
    mul_le_mul_of_nonneg_left (hdyad N hN) (mul_nonneg hC_Y.le (Real.rpow_nonneg hL_hi_pos.le q))
  have hstep2 : ((Nat.clog 2 (N + 1) + 1 : ℕ) : ℝ) * C_Y ≤
      ((3 / Real.log 2) * Real.log (2 + (N : ℝ))) * C_Y *
        ((Real.log 2) ^ (-q) * (Real.log (2 + (N : ℝ))) ^ q) :=
    (mul_le_mul_of_nonneg_right (clog_add_one_le_log hN) hC_Y.le).trans
      (le_mul_of_one_le_right
        (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) log_two_pos.le) hlogN_pos.le) hC_Y.le)
        h1_le_q)
  calc ∑ i ∈ Finset.range (Nat.clog 2 (N + 1) + 1),
          separationProfile Y ((N : ℝ) / (2 : ℝ) ^ i)
      ≤ ∑ i ∈ Finset.range (Nat.clog 2 (N + 1) + 1),
          (C_Y * L_hi ^ q * (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ i)) ^ q + C_Y) :=
        Finset.sum_le_sum hterm
    _ = C_Y * L_hi ^ q *
          (∑ i ∈ Finset.range (Nat.clog 2 (N + 1) + 1),
            (Real.log (2 + (N : ℝ) / (2 : ℝ) ^ i)) ^ q) +
          ((Nat.clog 2 (N + 1) + 1 : ℕ) : ℝ) * C_Y := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
    _ ≤ C_Y * L_hi ^ q * (K_dyad * (Real.log (2 + (N : ℝ))) ^ (q + 1)) +
          ((3 / Real.log 2) * Real.log (2 + (N : ℝ))) * C_Y *
            ((Real.log 2) ^ (-q) * (Real.log (2 + (N : ℝ))) ^ q) := add_le_add hstep1 hstep2
    _ = (C_Y * L_hi ^ q * K_dyad + C_Y * (3 / Real.log 2) * (Real.log 2) ^ (-q)) *
          (Real.log (2 + (N : ℝ))) ^ (q + 1) := by
        calc C_Y * L_hi ^ q * (K_dyad * (Real.log (2 + (N : ℝ))) ^ (q + 1)) +
              ((3 / Real.log 2) * Real.log (2 + (N : ℝ))) * C_Y *
                ((Real.log 2) ^ (-q) * (Real.log (2 + (N : ℝ))) ^ q)
            = C_Y * L_hi ^ q * K_dyad * (Real.log (2 + (N : ℝ))) ^ (q + 1) +
              C_Y * (3 / Real.log 2) * (Real.log 2) ^ (-q) *
                (Real.log (2 + (N : ℝ)) * (Real.log (2 + (N : ℝ))) ^ q) := by ring
          _ = _ := by rw [hmul]; ring

/-- Algebraic inversion for `p > 0`. -/
private lemma invert_rpow_log_pos {p r α : ℝ} (hp : 0 < p) (hr : 0 < r) (hα : 0 < α) (q s : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n W : ℝ, 0 ≤ n → 1 ≤ W →
      α * (1 + n) ^ r * (Real.log (2 + n)) ^ s ≤ (1 + W) ^ p * (Real.log (2 + W)) ^ q →
      c * (1 + n) ^ (r / p) * (Real.log (2 + n)) ^ ((s - q) / p) ≤ W := by
  obtain ⟨K_q, hK_q, hlog_q⟩ := exists_const_log_rpow_le_rpow hp q
  obtain ⟨K_s, hK_s, hlog_s⟩ := exists_const_log_rpow_le_rpow (half_pos hr) (-s)
  obtain ⟨K_sq, hK_sq, hlog_sq⟩ :=
    exists_const_log_rpow_le_rpow (div_pos hr (by positivity : 0 < 2 * p)) ((s - q) / p)
  set β : ℝ := (α / (K_s * K_q)) ^ (1 / (2 * p))
  have hβ : 0 < β := Real.rpow_pos_of_pos (div_pos hα (mul_pos hK_s hK_q)) _
  set L_hi : ℝ := Real.log (2 + K_sq) / Real.log 2 + 3 * r / (2 * p)
  have hL_hi_pos : 0 < L_hi := by
    have : 0 ≤ Real.log (2 + K_sq) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by linarith)) log_two_pos.le
    have : 0 < 3 * r / (2 * p) := by positivity
    linarith
  set N₀ : ℝ := max 1 ((2 ^ (r / (4 * p)) / β) ^ (8 * p / r))
  have hN₀_ge1 : 1 ≤ N₀ := le_max_left _ _
  set L_eff : ℝ := if 0 ≤ q then L_hi ^ q else (r / (8 * p)) ^ q
  have hL_eff_pos : 0 < L_eff := by
    dsimp only [L_eff]
    split_ifs
    · exact Real.rpow_pos_of_pos hL_hi_pos q
    · exact Real.rpow_pos_of_pos (div_pos hr (by positivity)) q
  set d₀ : ℝ := min 1 ((α / (2 ^ p * L_eff)) ^ (1 / p) / 2)
  have hd₀_pos : 0 < d₀ :=
    lt_min zero_lt_one (div_pos
      (Real.rpow_pos_of_pos (div_pos hα (mul_pos (by positivity) hL_eff_pos)) _) (by norm_num))
  have hd₀_le1 : d₀ ≤ 1 := min_le_left _ _
  set B_small : ℝ := K_sq * (1 + N₀) ^ (3 * r / (2 * p))
  have hB_small_pos : 0 < B_small := mul_pos hK_sq (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨min d₀ (1 / B_small), lt_min hd₀_pos (div_pos zero_lt_one hB_small_pos),
    fun n W hn hW hmain ↦ ?_⟩
  rw [mul_assoc]
  set F : ℝ := (1 + n) ^ (r / p) * (Real.log (2 + n)) ^ ((s - q) / p)
  have hlogn_pos : 0 < Real.log (2 + n) := log_add_two_pos hn
  have hF_pos : 0 < F := mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos hlogn_pos _)
  by_cases hn_small : n ≤ N₀
  · have hF_le : F ≤ B_small := by
      calc F ≤ (1 + n) ^ (r / p) * (K_sq * (1 + n) ^ (r / (2 * p))) :=
            mul_le_mul_of_nonneg_left (hlog_sq n hn) (by positivity)
        _ = K_sq * ((1 + n) ^ (r / p) * (1 + n) ^ (r / (2 * p))) := by ring
        _ = K_sq * (1 + n) ^ (3 * r / (2 * p)) := by
            rw [← Real.rpow_add (by linarith)]; congr 2; ring
        _ ≤ B_small := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)) hK_sq.le
    calc min d₀ (1 / B_small) * F ≤ (1 / B_small) * B_small :=
          mul_le_mul (min_le_right _ _) hF_le hF_pos.le (div_nonneg zero_le_one hB_small_pos.le)
      _ = 1 := one_div_mul_cancel hB_small_pos.ne'
      _ ≤ W := hW
  · push Not at hn_small
    by_contra hlt
    push Not at hlt
    have hW_lt : W < d₀ * F :=
      lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right (min_le_left _ _) hF_pos.le)
    have h1W_le : 1 + W ≤ 2 * (d₀ * F) := by linarith
    have hlogW_rpow : (Real.log (2 + W)) ^ q ≤ L_eff * (Real.log (2 + n)) ^ q := by
      by_cases hq : 0 ≤ q
      · simp only [L_eff, hq, ↓reduceIte]
        have hW_poly : W ≤ K_sq * (1 + n) ^ (3 * r / (2 * p)) := by
          calc W ≤ d₀ * F := hW_lt.le
            _ ≤ 1 * F := mul_le_mul_of_nonneg_right hd₀_le1 hF_pos.le
            _ = F := one_mul F
            _ ≤ (1 + n) ^ (r / p) * (K_sq * (1 + n) ^ (r / (2 * p))) :=
                mul_le_mul_of_nonneg_left (hlog_sq n hn) (by positivity)
            _ = K_sq * (1 + n) ^ (3 * r / (2 * p)) := by
                rw [show (1 + n) ^ (r / p) * (K_sq * (1 + n) ^ (r / (2 * p))) =
                  K_sq * ((1 + n) ^ (r / p) * (1 + n) ^ (r / (2 * p))) by ring,
                  ← Real.rpow_add (by linarith)]
                congr 2; ring
        have h2W : 2 + W ≤ (2 + K_sq) * (2 + n) ^ (3 * r / (2 * p)) := by
          have hpow1 : (1 : ℝ) ≤ (2 + n) ^ (3 * r / (2 * p)) :=
            Real.one_le_rpow (by linarith) (by positivity)
          have hpow2 : (1 + n) ^ (3 * r / (2 * p)) ≤ (2 + n) ^ (3 * r / (2 * p)) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
          nlinarith
        have hlogW : Real.log (2 + W) ≤ L_hi * Real.log (2 + n) := by
          have h1 : Real.log (2 + W) ≤
              Real.log (2 + K_sq) + (3 * r / (2 * p)) * Real.log (2 + n) := by
            have hmul : Real.log ((2 + K_sq) * (2 + n) ^ (3 * r / (2 * p))) =
                Real.log (2 + K_sq) + (3 * r / (2 * p)) * Real.log (2 + n) := by
              rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos (by linarith) _).ne',
                Real.log_rpow (by linarith)]
            rw [← hmul]
            exact Real.log_le_log (by linarith) h2W
          have h2 : Real.log (2 + K_sq) ≤
              (Real.log (2 + K_sq) / Real.log 2) * Real.log (2 + n) := by
            calc Real.log (2 + K_sq) = (Real.log (2 + K_sq) / Real.log 2) * Real.log 2 := by
                  field_simp [log_two_pos.ne']
              _ ≤ (Real.log (2 + K_sq) / Real.log 2) * Real.log (2 + n) :=
                  mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by linarith))
                    (div_nonneg (Real.log_nonneg (by linarith)) log_two_pos.le)
          calc Real.log (2 + W) ≤ (Real.log (2 + K_sq) / Real.log 2) * Real.log (2 + n) +
                (3 * r / (2 * p)) * Real.log (2 + n) := by linarith
            _ = L_hi * Real.log (2 + n) := by simp only [L_hi]; ring
        calc (Real.log (2 + W)) ^ q ≤ (L_hi * Real.log (2 + n)) ^ q :=
              Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlogW hq
          _ = L_hi ^ q * (Real.log (2 + n)) ^ q := Real.mul_rpow hL_hi_pos.le hlogn_pos.le
      · simp only [L_eff, hq, ↓reduceIte]
        push Not at hq
        have hlow_W : β * (1 + n) ^ (r / (4 * p)) ≤ 1 + W := by
          have h1 : (1 + W) ^ p * (Real.log (2 + W)) ^ q ≤ K_q * (1 + W) ^ (2 * p) := by
            calc (1 + W) ^ p * (Real.log (2 + W)) ^ q
                ≤ (1 + W) ^ p * (K_q * (1 + W) ^ p) :=
                  mul_le_mul_of_nonneg_left (hlog_q W (by linarith)) (by positivity)
              _ = K_q * ((1 + W) ^ p * (1 + W) ^ p) := by ring
              _ = K_q * (1 + W) ^ (2 * p) := by rw [← Real.rpow_add (by linarith)]; congr 2; ring
          have h2 : (1 + n) ^ (r / 2) ≤ K_s * (1 + n) ^ r * (Real.log (2 + n)) ^ s := by
            have hstep := mul_le_mul_of_nonneg_right (hlog_s n hn) (Real.rpow_nonneg hlogn_pos.le s)
            rw [← Real.rpow_add hlogn_pos, neg_add_cancel, Real.rpow_zero] at hstep
            have hpow : (1 + n) ^ (r / 2) * (1 + n) ^ (r / 2) = (1 + n) ^ r := by
              rw [← Real.rpow_add (by linarith)]; congr 1; ring
            calc (1 + n) ^ (r / 2) = (1 + n) ^ (r / 2) * 1 := (mul_one _).symm
              _ ≤ (1 + n) ^ (r / 2) * (K_s * (1 + n) ^ (r / 2) * (Real.log (2 + n)) ^ s) :=
                  mul_le_mul_of_nonneg_left hstep (by positivity)
              _ = K_s * ((1 + n) ^ (r / 2) * (1 + n) ^ (r / 2)) * (Real.log (2 + n)) ^ s := by ring
              _ = K_s * (1 + n) ^ r * (Real.log (2 + n)) ^ s := by rw [hpow]
          have h3 : (α / (K_s * K_q)) * (1 + n) ^ (r / 2) ≤ (1 + W) ^ (2 * p) := by
            have hcomb : α * (1 + n) ^ (r / 2) ≤ K_s * K_q * (1 + W) ^ (2 * p) := by
              have h2' := mul_le_mul_of_nonneg_left h2 hα.le
              have hmain' := mul_le_mul_of_nonneg_left (hmain.trans h1) hK_s.le
              linarith
            rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hK_s hK_q)]
            linarith
          have h4 := Real.rpow_le_rpow (by positivity) h3 (by positivity : 0 ≤ 1 / (2 * p))
          rw [Real.mul_rpow (div_nonneg hα.le (mul_nonneg hK_s.le hK_q.le)) (by positivity),
            ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith),
            show r / 2 * (1 / (2 * p)) = r / (4 * p) by ring,
            show 2 * p * (1 / (2 * p)) = 1 by field_simp [hp.ne'], Real.rpow_one] at h4
          exact h4
        have h2W_ge : (2 + n) ^ (r / (8 * p)) ≤ 2 + W := by
          have h2 : (2 + n) ^ (r / (4 * p)) ≤ 2 ^ (r / (4 * p)) * (1 + n) ^ (r / (4 * p)) := by
            rw [← Real.mul_rpow (by norm_num) (by linarith)]
            exact Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
          have h3 : 2 ^ (r / (4 * p)) / β ≤ (2 + n) ^ (r / (8 * p)) := by
            have hn_ge : (2 ^ (r / (4 * p)) / β) ^ (8 * p / r) ≤ 2 + n := by
              linarith [le_max_right (1 : ℝ) ((2 ^ (r / (4 * p)) / β) ^ (8 * p / r))]
            have h4 := Real.rpow_le_rpow (by positivity) hn_ge (by positivity : 0 ≤ r / (8 * p))
            rw [← Real.rpow_mul (div_nonneg (by positivity) hβ.le),
              show 8 * p / r * (r / (8 * p)) = 1 by field_simp [hp.ne', hr.ne'],
              Real.rpow_one] at h4
            exact h4
          have hsplit_pow : (2 + n) ^ (r / (4 * p)) =
              (2 + n) ^ (r / (8 * p)) * (2 + n) ^ (r / (8 * p)) := by
            rw [← Real.rpow_add (by linarith)]; congr 1; ring
          have h6 : (2 ^ (r / (4 * p)) / β) * (2 + n) ^ (r / (8 * p)) ≤
              2 ^ (r / (4 * p)) * (1 + n) ^ (r / (4 * p)) := by
            calc (2 ^ (r / (4 * p)) / β) * (2 + n) ^ (r / (8 * p))
                ≤ (2 + n) ^ (r / (8 * p)) * (2 + n) ^ (r / (8 * p)) :=
                  mul_le_mul_of_nonneg_right h3 (by positivity)
              _ = (2 + n) ^ (r / (4 * p)) := hsplit_pow.symm
              _ ≤ 2 ^ (r / (4 * p)) * (1 + n) ^ (r / (4 * p)) := h2
          rw [div_mul_eq_mul_div, div_le_iff₀ hβ] at h6
          have h5 : (2 + n) ^ (r / (8 * p)) ≤ β * (1 + n) ^ (r / (4 * p)) :=
            le_of_mul_le_mul_left (by linarith :
              (2 : ℝ) ^ (r / (4 * p)) * (2 + n) ^ (r / (8 * p)) ≤
              (2 : ℝ) ^ (r / (4 * p)) * (β * (1 + n) ^ (r / (4 * p)))) (by positivity)
          linarith
        have hlogW_ge : (r / (8 * p)) * Real.log (2 + n) ≤ Real.log (2 + W) := by
          rw [← Real.log_rpow (by linarith)]
          exact Real.log_le_log (by positivity) h2W_ge
        calc (Real.log (2 + W)) ^ q ≤ ((r / (8 * p)) * Real.log (2 + n)) ^ q :=
              Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) hlogn_pos) hlogW_ge hq.le
          _ = (r / (8 * p)) ^ q * (Real.log (2 + n)) ^ q :=
              Real.mul_rpow (by positivity) hlogn_pos.le
    have hupper : (1 + W) ^ p * (Real.log (2 + W)) ^ q ≤
        (2 * d₀) ^ p * L_eff * (1 + n) ^ r * (Real.log (2 + n)) ^ s := by
      have h1 : (1 + W) ^ p ≤ (2 * d₀) ^ p * F ^ p := by
        calc (1 + W) ^ p ≤ (2 * d₀ * F) ^ p :=
              Real.rpow_le_rpow (by linarith) (by linarith) hp.le
          _ = (2 * d₀) ^ p * F ^ p := Real.mul_rpow (by positivity) hF_pos.le
      have hFp : F ^ p = (1 + n) ^ r * (Real.log (2 + n)) ^ (s - q) := by
        simp only [F]
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hlogn_pos.le _),
          ← Real.rpow_mul (by linarith), ← Real.rpow_mul hlogn_pos.le,
          div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne']
      have hlog_comb : (Real.log (2 + n)) ^ (s - q) * (Real.log (2 + n)) ^ q =
          (Real.log (2 + n)) ^ s := by
        rw [← Real.rpow_add hlogn_pos, sub_add_cancel]
      calc (1 + W) ^ p * (Real.log (2 + W)) ^ q
          ≤ ((2 * d₀) ^ p * F ^ p) * (L_eff * (Real.log (2 + n)) ^ q) :=
            mul_le_mul h1 hlogW_rpow (Real.rpow_nonneg (Real.log_nonneg (by linarith)) q)
              (by positivity)
        _ = (2 * d₀) ^ p * L_eff * (1 + n) ^ r *
              ((Real.log (2 + n)) ^ (s - q) * (Real.log (2 + n)) ^ q) := by rw [hFp]; ring
        _ = (2 * d₀) ^ p * L_eff * (1 + n) ^ r * (Real.log (2 + n)) ^ s := by rw [hlog_comb]
    have hcoeff_lt : (2 * d₀) ^ p * L_eff < α := by
      have h2d₀ : 2 * d₀ ≤ (α / (2 ^ p * L_eff)) ^ (1 / p) := by
        linarith [min_le_right 1 ((α / (2 ^ p * L_eff)) ^ (1 / p) / 2)]
      have hpow_le : (2 * d₀) ^ p ≤ α / (2 ^ p * L_eff) := by
        calc (2 * d₀) ^ p ≤ ((α / (2 ^ p * L_eff)) ^ (1 / p)) ^ p :=
              Real.rpow_le_rpow (by positivity) h2d₀ hp.le
          _ = α / (2 ^ p * L_eff) := by
              rw [← Real.rpow_mul (div_nonneg hα.le (mul_nonneg (by positivity) hL_eff_pos.le)),
                one_div_mul_cancel hp.ne', Real.rpow_one]
      have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp
      calc (2 * d₀) ^ p * L_eff ≤ (α / (2 ^ p * L_eff)) * L_eff :=
            mul_le_mul_of_nonneg_right hpow_le hL_eff_pos.le
        _ = α / (2 : ℝ) ^ p := by field_simp [hL_eff_pos.ne']
        _ < α := div_lt_self hα h2p_gt1
    have hpos_rhs : 0 < (1 + n) ^ r * (Real.log (2 + n)) ^ s :=
      mul_pos (Real.rpow_pos_of_pos (by linarith) r) (Real.rpow_pos_of_pos hlogn_pos s)
    have := mul_lt_mul_of_pos_right hcoeff_lt hpos_rhs
    linarith

/-- **Pointwise multiplicative wiring volume lower bound** (`p > 0`). -/
theorem wiring_volume_ge_of_cutNumber_pos {W : Type*} {Y : SimpleGraph W}
    {Δ_Y k : ℕ} (hY : Y.HasMaxDegreeLE Δ_Y) (hk : 1 ≤ k)
    {p q r s c₀ : ℝ} (hp : 0 < p) (hr : 0 < r) (hc₀ : 0 < c₀)
    (hsepY : AsympLE (separationProfile Y) (fun x ↦ (1 + x) ^ p * (Real.log (2 + x)) ^ q)) :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type*} [Fintype V] [Nonempty V] (Γ : SimpleGraph V)
      (ψ : Wiring Γ Y), ψ.IsCoarse k →
      c₀ * (1 + (Fintype.card V : ℝ)) ^ r * (Real.log (2 + (Fintype.card V : ℝ))) ^ s ≤
        (cutNumber Γ : ℝ) →
      c * (1 + (Fintype.card V : ℝ)) ^ (r / p) *
        (Real.log (2 + (Fintype.card V : ℝ))) ^ ((s - q) / p) ≤ (ψ.volume : ℝ) := by
  obtain ⟨M, hM, hsumY⟩ := sum_separationProfile_le_of_asympLE_pos hp hsepY
  have hden_pos : (0 : ℝ) < ((2 * Δ_Y + 1) * k : ℝ) * M := by
    have : 0 < (2 * Δ_Y + 1) * k := Nat.mul_pos (by omega) (by omega)
    exact mul_pos (by exact_mod_cast this) hM
  set α : ℝ := c₀ / (((2 * Δ_Y + 1) * k : ℝ) * M)
  obtain ⟨c, hc, hinv⟩ := invert_rpow_log_pos hp hr (div_pos hc₀ hden_pos) q s
  refine ⟨c, hc, fun {V} _ _ Γ ψ hψ hcut ↦ ?_⟩
  have hvol_pos : 1 ≤ ψ.volume := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    rw [Wiring.volume_def]
    exact Nat.pos_of_ne_zero ((Set.ncard_pos ψ.imageVerts_finite).mpr
      ⟨ψ.vertexMap v₀, ψ.vertexMap_mem_imageVerts v₀⟩).ne'
  have hbound := (cutNumber_le_sum_separationProfile_of_wiring hY hψ).trans
    (mul_le_mul_of_nonneg_left (hsumY ψ.volume hvol_pos) (by positivity))
  have hcomb :
      α * (1 + (Fintype.card V : ℝ)) ^ r * (Real.log (2 + (Fintype.card V : ℝ))) ^ s ≤
      (1 + (ψ.volume : ℝ)) ^ p * (Real.log (2 + (ψ.volume : ℝ))) ^ q := by
    have hdiv := (div_le_iff₀' hden_pos).mpr (by linarith :
      c₀ * (1 + (Fintype.card V : ℝ)) ^ r * (Real.log (2 + (Fintype.card V : ℝ))) ^ s ≤
      (((2 * Δ_Y + 1) * k : ℝ) * M) *
        ((1 + (ψ.volume : ℝ)) ^ p * (Real.log (2 + (ψ.volume : ℝ))) ^ q))
    calc α * (1 + (Fintype.card V : ℝ)) ^ r * (Real.log (2 + (Fintype.card V : ℝ))) ^ s
        = (c₀ * (1 + (Fintype.card V : ℝ)) ^ r * (Real.log (2 + (Fintype.card V : ℝ))) ^ s) /
            (((2 * Δ_Y + 1) * k : ℝ) * M) := by simp only [α]; ring
      _ ≤ (1 + (ψ.volume : ℝ)) ^ p * (Real.log (2 + (ψ.volume : ℝ))) ^ q := hdiv
  exact hinv (Fintype.card V : ℝ) (ψ.volume : ℝ) (Nat.cast_nonneg _) (by exact_mod_cast hvol_pos)
    hcomb

/-- **Pointwise multiplicative wiring volume lower bound for expanders**
(`h(Γ) ≥ δ > 0`, `p > 0`). -/
theorem wiring_volume_ge_of_vertexCheegerConstant_pos {W : Type*} {Y : SimpleGraph W}
    {Δ_Y k : ℕ} (hY : Y.HasMaxDegreeLE Δ_Y) (hk : 1 ≤ k)
    {p q δ : ℝ} (hp : 0 < p) (hδ : 0 < δ)
    (hsepY : AsympLE (separationProfile Y) (fun x ↦ (1 + x) ^ p * (Real.log (2 + x)) ^ q)) :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type*} [Fintype V] [Nonempty V] (Γ : SimpleGraph V)
      (ψ : Wiring Γ Y), ψ.IsCoarse k → δ ≤ vertexCheegerConstant Γ →
      c * (Fintype.card V : ℝ) ^ (1 / p) *
        (Real.log (1 + (Fintype.card V : ℝ))) ^ (-q / p) ≤ (ψ.volume : ℝ) := by
  set c₀ : ℝ := min (1 / 3 : ℝ) (δ / 4) / 2
  have hc₀ : 0 < c₀ := div_pos (lt_min (by norm_num) (by positivity)) (by norm_num)
  obtain ⟨c₁, hc₁, hmain⟩ := wiring_volume_ge_of_cutNumber_pos hY hk hp zero_lt_one hc₀
    (q := q) (s := 0) hsepY
  set L : ℝ := if 0 ≤ -q / p then (1 : ℝ) else (2 : ℝ) ^ (-q / p)
  have hL_pos : 0 < L := by dsimp only [L]; split_ifs <;> positivity
  set c_one : ℝ := (Real.log 2) ^ (q / p)
  have hc_one_pos : 0 < c_one := Real.rpow_pos_of_pos log_two_pos _
  refine ⟨min (c₁ * L) c_one, lt_min (mul_pos hc₁ hL_pos) hc_one_pos,
    fun {V} _ _ Γ ψ hψ hcheeg ↦ ?_⟩
  have hvol_pos : 1 ≤ ψ.volume := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    rw [Wiring.volume_def]
    exact Nat.pos_of_ne_zero ((Set.ncard_pos ψ.imageVerts_finite).mpr
      ⟨ψ.vertexMap v₀, ψ.vertexMap_mem_imageVerts v₀⟩).ne'
  by_cases hcard1 : Fintype.card V = 1
  · rw [hcard1, Nat.cast_one, Real.one_rpow, mul_one, show (1 : ℝ) + 1 = 2 by norm_num]
    have hmul : c_one * (Real.log 2) ^ (-q / p) = 1 := by
      simp only [c_one]
      rw [← Real.rpow_add log_two_pos, show q / p + -q / p = 0 by ring, Real.rpow_zero]
    calc min (c₁ * L) c_one * (Real.log 2) ^ (-q / p)
        ≤ c_one * (Real.log 2) ^ (-q / p) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg log_two_pos.le _)
      _ = 1 := hmul
      _ ≤ (ψ.volume : ℝ) := by exact_mod_cast hvol_pos
  · have hcard2 : 2 ≤ Fintype.card V := by
      have := Fintype.card_pos (α := V)
      omega
    have hcut_ge : c₀ * (1 + (Fintype.card V : ℝ)) ^ (1 : ℝ) *
        (Real.log (2 + (Fintype.card V : ℝ))) ^ (0 : ℝ) ≤ (cutNumber Γ : ℝ) := by
      rw [Real.rpow_one, Real.rpow_zero, mul_one]
      have h1 := cutNumber_ge_of_vertexCheegerConstant Γ hcard2 hδ hcheeg
      have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard2
      have hmin_nn : 0 ≤ min (1 / 3 : ℝ) (δ / 4) := le_min (by norm_num) (by positivity)
      simp only [c₀]
      nlinarith
    have hres := hmain Γ ψ hψ hcut_ge
    rw [zero_sub] at hres
    have hpow_le : (Fintype.card V : ℝ) ^ (1 / p) ≤ (1 + (Fintype.card V : ℝ)) ^ (1 / p) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (by positivity)
    have hN1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ Fintype.card V)
    have hlog1_pos : 0 < Real.log (1 + (Fintype.card V : ℝ)) := Real.log_pos (by linarith)
    have hlog_comp : L * (Real.log (1 + (Fintype.card V : ℝ))) ^ (-q / p) ≤
        (Real.log (2 + (Fintype.card V : ℝ))) ^ (-q / p) := by
      by_cases hqp : 0 ≤ -q / p
      · simp only [L, hqp, ↓reduceIte, one_mul]
        exact Real.rpow_le_rpow hlog1_pos.le
          (Real.log_le_log (by linarith) (by linarith)) hqp
      · simp only [L, hqp, ↓reduceIte]
        push Not at hqp
        have hlog_le : Real.log (2 + (Fintype.card V : ℝ)) ≤
            2 * Real.log (1 + (Fintype.card V : ℝ)) := by
          calc Real.log (2 + (Fintype.card V : ℝ))
              ≤ Real.log ((1 + (Fintype.card V : ℝ)) ^ 2) :=
                Real.log_le_log (by linarith) (by nlinarith)
            _ = 2 * Real.log (1 + (Fintype.card V : ℝ)) := by rw [Real.log_pow]; norm_num
        have hrpow := Real.rpow_le_rpow_of_nonpos (Real.log_pos (by linarith)) hlog_le hqp.le
        rwa [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hlog1_pos.le] at hrpow
    calc min (c₁ * L) c_one * (Fintype.card V : ℝ) ^ (1 / p) *
            (Real.log (1 + (Fintype.card V : ℝ))) ^ (-q / p)
        ≤ (c₁ * L) * (Fintype.card V : ℝ) ^ (1 / p) *
            (Real.log (1 + (Fintype.card V : ℝ))) ^ (-q / p) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
            (Real.rpow_nonneg hlog1_pos.le _)
      _ = c₁ * (Fintype.card V : ℝ) ^ (1 / p) *
            (L * (Real.log (1 + (Fintype.card V : ℝ))) ^ (-q / p)) := by ring
      _ ≤ c₁ * (1 + (Fintype.card V : ℝ)) ^ (1 / p) *
            (Real.log (2 + (Fintype.card V : ℝ))) ^ (-q / p) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hc₁.le) hlog_comp
            (mul_nonneg hL_pos.le (Real.rpow_nonneg hlog1_pos.le _)) (by positivity)
      _ ≤ (ψ.volume : ℝ) := hres

/-- **Asymptotic coarse wiring profile lower bound (`p > 0`, `\label{thm:sp-aw-wirsep-pos}`)**:
if `Y.HasMaxDegreeLE Δ_Y`, `wiringProfile k X Y n < ⊤` for all `n`, `r > 0`, `p > 0`,
`sep_X ≳ (1 + x)^r * (log (2 + x))^s`, and `sep_Y ≲ (1 + x)^p * (log (2 + x))^q`, then
`(1 + x)^(r/p) * (log (2 + x))^((s - q)/p) ≲ fun x ↦ (wiringProfile k X Y ⌊x⌋₊).toNat`. -/
theorem asympLE_wiringProfile_of_separationProfile_pos {V W : Type*}
    {X : SimpleGraph V} {Y : SimpleGraph W} {Δ_Y k : ℕ}
    (hY : Y.HasMaxDegreeLE Δ_Y) (hk : 1 ≤ k)
    (hfin : ∀ n : ℕ, wiringProfile k X Y n < ⊤)
    {r s p q : ℝ} (hr : 0 < r) (hp : 0 < p)
    (hsepX : AsympLE (fun x ↦ (1 + x) ^ r * (Real.log (2 + x)) ^ s) (separationProfile X))
    (hsepY : AsympLE (separationProfile Y) (fun x ↦ (1 + x) ^ p * (Real.log (2 + x)) ^ q)) :
    AsympLE
      (fun x ↦ (1 + x) ^ (r / p) * (Real.log (2 + x)) ^ ((s - q) / p))
      (fun x ↦ ((wiringProfile k X Y ⌊x⌋₊).toNat : ℝ)) := by
  obtain ⟨C_X, hC_X, hX_le⟩ := (asympLE_def _ _).mp hsepX
  obtain ⟨M, hM, hsumY⟩ := sum_separationProfile_le_of_asympLE_pos hp hsepY
  obtain ⟨X₀, hX₀_ge1, hX_big⟩ := rpow_log_ge_of_large hr (show 0 < 2 * C_X by positivity) s
  have hden_pos : (0 : ℝ) < ((2 * Δ_Y + 1) * k : ℝ) * M := by
    have : 0 < (2 * Δ_Y + 1) * k := Nat.mul_pos (by omega) (by omega)
    exact mul_pos (by exact_mod_cast this) hM
  set α : ℝ := 1 / (2 * C_X * (((2 * Δ_Y + 1) * k : ℝ) * M))
  have hα : 0 < α := div_pos zero_lt_one (mul_pos (by positivity) hden_pos)
  obtain ⟨c_inv, hc_inv, hinv⟩ := invert_rpow_log_pos hp hr hα q s
  obtain ⟨K_sq, hK_sq, hlog_sq⟩ :=
    exists_const_log_rpow_le_rpow (div_pos hr (by positivity : 0 < 2 * p)) ((s - q) / p)
  set A : ℝ := max C_X 1 + 1
  set B_small : ℝ := K_sq * (1 + X₀) ^ (3 * r / (2 * p))
  have hB_small_pos : 0 < B_small := mul_pos hK_sq (Real.rpow_pos_of_pos (by linarith) _)
  set C_final : ℝ := max (max A (1 / c_inv)) B_small
  have hC_final_pos : 0 < C_final := lt_of_lt_of_le hB_small_pos (le_max_right _ _)
  rw [asympLE_def]
  refine ⟨C_final, hC_final_pos, fun x hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log (2 + x) := log_add_two_pos hx
  set F : ℝ := (1 + x) ^ (r / p) * (Real.log (2 + x)) ^ ((s - q) / p)
  by_cases hx_small : x ≤ X₀
  · have hF_le : F ≤ B_small := by
      calc F ≤ (1 + x) ^ (r / p) * (K_sq * (1 + x) ^ (r / (2 * p))) :=
            mul_le_mul_of_nonneg_left (hlog_sq x hx) (by positivity)
        _ = K_sq * ((1 + x) ^ (r / p) * (1 + x) ^ (r / (2 * p))) := by ring
        _ = K_sq * (1 + x) ^ (3 * r / (2 * p)) := by
            rw [← Real.rpow_add (by linarith)]; congr 2; ring
        _ ≤ B_small := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)) hK_sq.le
    have hW_nn : (0 : ℝ) ≤ ((wiringProfile k X Y ⌊C_final * x⌋₊).toNat : ℝ) := Nat.cast_nonneg _
    linarith [le_max_right (max A (1 / c_inv)) B_small, mul_nonneg hC_final_pos.le hW_nn]
  · push Not at hx_small
    set n : ℕ := ⌊C_final * x⌋₊
    have hCx_le_n : C_X * x ≤ (n : ℝ) := by
      have hA_le : A ≤ C_final := (le_max_left A (1 / c_inv)).trans (le_max_left _ _)
      have hCX_le : C_X + 1 ≤ C_final := by linarith [le_max_left C_X 1]
      have hlt := Nat.lt_floor_add_one (C_final * x)
      have hx1 : 1 ≤ x := by linarith
      nlinarith
    have hX_ge : (1 / (2 * C_X)) * (1 + x) ^ r * (Real.log (2 + x)) ^ s ≤
        separationProfile X (n : ℝ) := by
      have h1 := hX_le x hx
      have h2 := separationProfile_mono X hCx_le_n
      have hbig := hX_big x hx_small.le
      have hhalf : (1 / 2 : ℝ) * ((1 + x) ^ r * (Real.log (2 + x)) ^ s) ≤
          C_X * separationProfile X (n : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left h2 hC_X.le]
      have hdiv := (div_le_iff₀' hC_X).mpr hhalf
      calc (1 / (2 * C_X)) * (1 + x) ^ r * (Real.log (2 + x)) ^ s
          = (1 / 2 * ((1 + x) ^ r * (Real.log (2 + x)) ^ s)) / C_X := by ring
        _ ≤ separationProfile X (n : ℝ) := hdiv
    set W_nat : ℕ := (wiringProfile k X Y n).toNat
    have hsep_bound := separationProfile_le_sum_of_wiringProfile hY (hfin n)
    have hW_pos : 1 ≤ W_nat := by
      by_contra hW0
      have hW_eq0 : W_nat = 0 := by omega
      have hsum0 : ∑ i ∈ Finset.range (Nat.clog 2 (W_nat + 1) + 1),
          separationProfile Y ((W_nat : ℝ) / (2 : ℝ) ^ i) = 0 := by
        rw [hW_eq0]
        exact Finset.sum_eq_zero fun i _ ↦ separationProfile_of_lt_one Y (by norm_num)
      have hX_pos : 0 < separationProfile X (n : ℝ) := lt_of_lt_of_le
        (mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (by linarith) r))
          (Real.rpow_pos_of_pos hlogx_pos s)) hX_ge
      rw [show (wiringProfile k X Y n).toNat = W_nat from rfl, hsum0, mul_zero] at hsep_bound
      linarith
    have hcomb : α * (1 + x) ^ r * (Real.log (2 + x)) ^ s ≤
        (1 + (W_nat : ℝ)) ^ p * (Real.log (2 + (W_nat : ℝ))) ^ q := by
      have h1 := hsep_bound.trans (mul_le_mul_of_nonneg_left (hsumY W_nat hW_pos) (by positivity))
      have hdiv := (div_le_iff₀' hden_pos).mpr (by linarith :
        (1 / (2 * C_X)) * (1 + x) ^ r * (Real.log (2 + x)) ^ s ≤
        (((2 * Δ_Y + 1) * k : ℝ) * M) *
          ((1 + (W_nat : ℝ)) ^ p * (Real.log (2 + (W_nat : ℝ))) ^ q))
      have hα_eq : α * (1 + x) ^ r * (Real.log (2 + x)) ^ s =
          (1 / (2 * C_X) * (1 + x) ^ r * (Real.log (2 + x)) ^ s) /
            (((2 * Δ_Y + 1) * k : ℝ) * M) := by
        simp only [α]
        field_simp [hC_X.ne', hden_pos.ne']
      rwa [hα_eq]
    have hW_ge := hinv x (W_nat : ℝ) hx (by exact_mod_cast hW_pos) hcomb
    have hinv_le : 1 / c_inv ≤ C_final := (le_max_right A (1 / c_inv)).trans (le_max_left _ _)
    have hF_le_CW : F ≤ (1 / c_inv) * (W_nat : ℝ) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hc_inv]; linarith
    have hW_nn : (0 : ℝ) ≤ (W_nat : ℝ) := Nat.cast_nonneg _
    calc F ≤ (1 / c_inv) * (W_nat : ℝ) := hF_le_CW
      _ ≤ C_final * (W_nat : ℝ) := mul_le_mul_of_nonneg_right hinv_le hW_nn
      _ ≤ C_final * (W_nat : ℝ) + C_final := by linarith

private lemma exists_scale_exp_ratio {e_r α' : ℝ} (he_r : 0 < e_r) (hα' : 0 < α') (e_s : ℝ) :
    ∃ A : ℝ, 2 ≤ A ∧
      2 ≤ α' * (A / 2) ^ e_r * (1 + Real.log A / Real.log 2) ^ (min 0 e_s) := by
  obtain ⟨K_es, hK_es, hlog_es⟩ := exists_const_log_rpow_le_rpow (half_pos he_r) (-min 0 e_s)
  set K_fac : ℝ := (2 / Real.log 2) ^ (-min 0 e_s) * K_es * (4 : ℝ) ^ (e_r / 2)
  have hK_fac : 0 < K_fac :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (div_pos (by norm_num) log_two_pos) _) hK_es)
      (by positivity)
  set A : ℝ := max 2 ((2 * K_fac / α') ^ (2 / e_r) * 2)
  have hA_ge2 : 2 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith
  refine ⟨A, hA_ge2, ?_⟩
  have hlogA_pos : 0 < 1 + Real.log A / Real.log 2 := by
    have : 0 ≤ Real.log A / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by linarith)) log_two_pos.le
    linarith
  have hlogA : 1 + Real.log A / Real.log 2 ≤ (2 / Real.log 2) * Real.log (2 + A) := by
    have h1 : (1 : ℝ) ≤ Real.log (2 + A) / Real.log 2 :=
      (one_le_div log_two_pos).mpr (Real.log_le_log (by norm_num) (by linarith))
    have h2 : Real.log A / Real.log 2 ≤ Real.log (2 + A) / Real.log 2 :=
      div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith)) log_two_pos.le
    linarith [show (2 / Real.log 2) * Real.log (2 + A) =
      2 * (Real.log (2 + A) / Real.log 2) by ring]
  have hneg_nn : 0 ≤ -min 0 e_s := neg_nonneg.mpr (min_le_left 0 e_s)
  have h1 : (1 + Real.log A / Real.log 2) ^ (-min 0 e_s) ≤ K_fac * (A / 2) ^ (e_r / 2) := by
    have hpow_1A : (1 + A) ^ (e_r / 2) ≤ (4 : ℝ) ^ (e_r / 2) * (A / 2) ^ (e_r / 2) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
    calc (1 + Real.log A / Real.log 2) ^ (-min 0 e_s)
        ≤ ((2 / Real.log 2) * Real.log (2 + A)) ^ (-min 0 e_s) :=
          Real.rpow_le_rpow hlogA_pos.le hlogA hneg_nn
      _ = (2 / Real.log 2) ^ (-min 0 e_s) * (Real.log (2 + A)) ^ (-min 0 e_s) :=
          Real.mul_rpow (div_nonneg (by norm_num) log_two_pos.le) (Real.log_nonneg (by linarith))
      _ ≤ (2 / Real.log 2) ^ (-min 0 e_s) * (K_es * (1 + A) ^ (e_r / 2)) :=
          mul_le_mul_of_nonneg_left (hlog_es A hA_pos.le)
            (Real.rpow_nonneg (div_nonneg (by norm_num) log_two_pos.le) _)
      _ ≤ (2 / Real.log 2) ^ (-min 0 e_s) * (K_es * ((4 : ℝ) ^ (e_r / 2) * (A / 2) ^ (e_r / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_1A hK_es.le)
            (Real.rpow_nonneg (div_nonneg (by norm_num) log_two_pos.le) _)
      _ = K_fac * (A / 2) ^ (e_r / 2) := by simp only [K_fac]; ring
  have hpow_A : 2 * K_fac / α' ≤ (A / 2) ^ (e_r / 2) := by
    have hge : (2 * K_fac / α') ^ (2 / e_r) ≤ A / 2 := by
      linarith [le_max_right (2 : ℝ) ((2 * K_fac / α') ^ (2 / e_r) * 2)]
    have h := Real.rpow_le_rpow (by positivity) hge (by positivity : 0 ≤ e_r / 2)
    rw [← Real.rpow_mul (div_nonneg (by positivity) hα'.le),
      show 2 / e_r * (e_r / 2) = 1 by field_simp [he_r.ne'], Real.rpow_one] at h
    exact h
  have hsplit : (A / 2) ^ e_r = (A / 2) ^ (e_r / 2) * (A / 2) ^ (e_r / 2) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have hprod : 2 * (1 + Real.log A / Real.log 2) ^ (-min 0 e_s) ≤ α' * (A / 2) ^ e_r := by
    calc 2 * (1 + Real.log A / Real.log 2) ^ (-min 0 e_s)
        ≤ 2 * (K_fac * (A / 2) ^ (e_r / 2)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = α' * (2 * K_fac / α') * (A / 2) ^ (e_r / 2) := by field_simp [hα'.ne']
      _ ≤ α' * (A / 2) ^ (e_r / 2) * (A / 2) ^ (e_r / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_A hα'.le) (by positivity)
      _ = α' * (A / 2) ^ e_r := by rw [hsplit]; ring
  have hinv_rpow : (1 + Real.log A / Real.log 2) ^ (-min 0 e_s) *
      (1 + Real.log A / Real.log 2) ^ (min 0 e_s) = 1 := by
    rw [← Real.rpow_add hlogA_pos, neg_add_cancel, Real.rpow_zero]
  calc (2 : ℝ) = 2 * ((1 + Real.log A / Real.log 2) ^ (-min 0 e_s) *
          (1 + Real.log A / Real.log 2) ^ (min 0 e_s)) := by rw [hinv_rpow, mul_one]
    _ = (2 * (1 + Real.log A / Real.log 2) ^ (-min 0 e_s)) *
          (1 + Real.log A / Real.log 2) ^ (min 0 e_s) := by ring
    _ ≤ (α' * (A / 2) ^ e_r) * (1 + Real.log A / Real.log 2) ^ (min 0 e_s) :=
        mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hlogA_pos.le _)

/-- **Asymptotic coarse wiring profile lower bound** (`p = 0, q ≥ 0`,
`\label{thm:sp-aw-wirsep-zero}`):
if `Y.HasMaxDegreeLE Δ_Y`, `wiringProfile k X Y n < ⊤` for all `n`, `r > 0`, `q ≥ 0`,
`sep_X ≳ (1 + x)^r * (log (2 + x))^s`, and `sep_Y ≲ (log (2 + x))^q`, then
`exp ((1 + x)^(r/(q+1)) * (log (2 + x))^(s/(q+1))) ≲ fun x ↦ (wiringProfile k X Y ⌊x⌋₊).toNat`. -/
theorem asympLE_wiringProfile_of_separationProfile_zero {V W : Type*}
    {X : SimpleGraph V} {Y : SimpleGraph W} {Δ_Y k : ℕ}
    (hY : Y.HasMaxDegreeLE Δ_Y) (hk : 1 ≤ k)
    (hfin : ∀ n : ℕ, wiringProfile k X Y n < ⊤)
    {r s q : ℝ} (hr : 0 < r) (hq : 0 ≤ q)
    (hsepX : AsympLE (fun x ↦ (1 + x) ^ r * (Real.log (2 + x)) ^ s) (separationProfile X))
    (hsepY : AsympLE (separationProfile Y) (fun x ↦ (Real.log (2 + x)) ^ q)) :
    AsympLE
      (fun x ↦ Real.exp ((1 + x) ^ (r / (q + 1)) * (Real.log (2 + x)) ^ (s / (q + 1))))
      (fun x ↦ ((wiringProfile k X Y ⌊x⌋₊).toNat : ℝ)) := by
  obtain ⟨C_X, hC_X, hX_le⟩ := (asympLE_def _ _).mp hsepX
  obtain ⟨M, hM, hsumY_le⟩ := sum_separationProfile_le_of_asympLE_zero hq hsepY
  have hden_pos : (0 : ℝ) < ((2 * Δ_Y + 1) * k : ℝ) * M := by
    have : 0 < (2 * Δ_Y + 1) * k := Nat.mul_pos (by omega) (by omega)
    exact mul_pos (by exact_mod_cast this) hM
  have hq1_pos : 0 < q + 1 := by linarith
  set α : ℝ := 1 / (2 * C_X * (((2 * Δ_Y + 1) * k : ℝ) * M))
  have hα : 0 < α := div_pos zero_lt_one (mul_pos (by positivity) hden_pos)
  set α' : ℝ := α ^ (1 / (q + 1))
  have hα' : 0 < α' := Real.rpow_pos_of_pos hα _
  set e_r : ℝ := r / (q + 1)
  set e_s : ℝ := s / (q + 1)
  have he_r : 0 < e_r := div_pos hr hq1_pos
  obtain ⟨A, hA_ge2, hA_ratio⟩ := exists_scale_exp_ratio he_r hα' e_s
  obtain ⟨Y₀, hY₀_ge1, hY_big⟩ := rpow_log_ge_of_large hr (show 0 < 2 * C_X by positivity) s
  obtain ⟨X₀', hX₀'_ge1, hEx_big⟩ :=
    rpow_log_ge_of_large he_r (Real.log_pos (by norm_num : (1 : ℝ) < 4)) e_s
  obtain ⟨K_es3, hK_es3, hlog_es3⟩ := exists_const_log_rpow_le_rpow (half_pos he_r) e_s
  set X₁ : ℝ := max Y₀ X₀'
  have hX₁_ge1 : 1 ≤ X₁ := hY₀_ge1.trans (le_max_left _ _)
  set B_small : ℝ := Real.exp (K_es3 * (1 + X₁) ^ (3 * e_r / 2))
  set C_scale : ℝ := (max C_X 1 + 1) * A
  set C_final : ℝ := max (max C_scale B_small) 2
  have hC_final_pos : 0 < C_final := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  rw [asympLE_def]
  refine ⟨C_final, hC_final_pos, fun x hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log (2 + x) := log_add_two_pos hx
  set E_x : ℝ := (1 + x) ^ e_r * (Real.log (2 + x)) ^ e_s
  by_cases hx_small : x ≤ X₁
  · have hEx_le : E_x ≤ K_es3 * (1 + X₁) ^ (3 * e_r / 2) := by
      calc E_x ≤ (1 + x) ^ e_r * (K_es3 * (1 + x) ^ (e_r / 2)) :=
            mul_le_mul_of_nonneg_left (hlog_es3 x hx) (by positivity)
        _ = K_es3 * ((1 + x) ^ e_r * (1 + x) ^ (e_r / 2)) := by ring
        _ = K_es3 * (1 + x) ^ (3 * e_r / 2) := by
            rw [← Real.rpow_add (by linarith)]; congr 2; ring
        _ ≤ K_es3 * (1 + X₁) ^ (3 * e_r / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)) hK_es3.le
    have hB_le : B_small ≤ C_final := (le_max_right _ _).trans (le_max_left _ _)
    have hW_nn : (0 : ℝ) ≤ ((wiringProfile k X Y ⌊C_final * x⌋₊).toNat : ℝ) := Nat.cast_nonneg _
    linarith [Real.exp_le_exp.mpr hEx_le, mul_nonneg hC_final_pos.le hW_nn]
  · push Not at hx_small
    set y : ℝ := A * x
    have hy_nonneg : 0 ≤ y := by positivity
    have hy_ge_Y0 : Y₀ ≤ y := by
      have : Y₀ ≤ x := (le_max_left _ _).trans hx_small.le
      nlinarith
    set n : ℕ := ⌊C_final * x⌋₊
    have hCy_le_n : C_X * y ≤ (n : ℝ) := by
      have hC_ge : C_scale ≤ C_final := (le_max_left _ _).trans (le_max_left _ _)
      have hCX_le : C_X + 1 ≤ max C_X 1 + 1 := by linarith [le_max_left C_X 1]
      have hlt := Nat.lt_floor_add_one (C_final * x)
      have hx1 : 1 ≤ x := by linarith
      have h1 : C_X * y + 1 ≤ C_scale * x := by simp only [C_scale, y]; nlinarith
      linarith [mul_le_mul_of_nonneg_right hC_ge hx]
    have hlogy_pos : 0 < Real.log (2 + y) := log_add_two_pos hy_nonneg
    have hX_ge : (1 / (2 * C_X)) * (1 + y) ^ r * (Real.log (2 + y)) ^ s ≤
        separationProfile X (n : ℝ) := by
      have hhalf : (1 / 2 : ℝ) * ((1 + y) ^ r * (Real.log (2 + y)) ^ s) ≤
          C_X * separationProfile X (n : ℝ) := by
        linarith [hX_le y hy_nonneg, hY_big y hy_ge_Y0,
          mul_le_mul_of_nonneg_left (separationProfile_mono X hCy_le_n) hC_X.le]
      have hdiv := (div_le_iff₀' hC_X).mpr hhalf
      calc (1 / (2 * C_X)) * (1 + y) ^ r * (Real.log (2 + y)) ^ s
          = (1 / 2 * ((1 + y) ^ r * (Real.log (2 + y)) ^ s)) / C_X := by ring
        _ ≤ separationProfile X (n : ℝ) := hdiv
    set W_nat : ℕ := (wiringProfile k X Y n).toNat
    have hsep_bound := separationProfile_le_sum_of_wiringProfile hY (hfin n)
    have hW_pos : 1 ≤ W_nat := by
      by_contra hW0
      have hW_eq0 : W_nat = 0 := by omega
      have hsum0 : ∑ i ∈ Finset.range (Nat.clog 2 (W_nat + 1) + 1),
          separationProfile Y ((W_nat : ℝ) / (2 : ℝ) ^ i) = 0 := by
        rw [hW_eq0]
        exact Finset.sum_eq_zero fun i _ ↦ separationProfile_of_lt_one Y (by norm_num)
      have hX_pos : 0 < separationProfile X (n : ℝ) := lt_of_lt_of_le
        (mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (by linarith) r))
          (Real.rpow_pos_of_pos hlogy_pos s)) hX_ge
      rw [show (wiringProfile k X Y n).toNat = W_nat from rfl, hsum0, mul_zero] at hsep_bound
      linarith
    have hlogW_pow : α * (1 + y) ^ r * (Real.log (2 + y)) ^ s ≤
        (Real.log (2 + (W_nat : ℝ))) ^ (q + 1) := by
      have h1 := hsep_bound.trans
        (mul_le_mul_of_nonneg_left (hsumY_le W_nat hW_pos) (by positivity))
      have hdiv := (div_le_iff₀' hden_pos).mpr (by linarith :
        (1 / (2 * C_X)) * (1 + y) ^ r * (Real.log (2 + y)) ^ s ≤
        (((2 * Δ_Y + 1) * k : ℝ) * M) * (Real.log (2 + (W_nat : ℝ))) ^ (q + 1))
      have hα_eq : α * (1 + y) ^ r * (Real.log (2 + y)) ^ s =
          (1 / (2 * C_X) * (1 + y) ^ r * (Real.log (2 + y)) ^ s) /
            (((2 * Δ_Y + 1) * k : ℝ) * M) := by
        simp only [α]
        field_simp [hC_X.ne', hden_pos.ne']
      rwa [hα_eq]
    have hlogW_ge : α' * (1 + y) ^ e_r * (Real.log (2 + y)) ^ e_s ≤
        Real.log (2 + (W_nat : ℝ)) := by
      have hnn1 : 0 ≤ α * (1 + y) ^ r := mul_nonneg hα.le (Real.rpow_nonneg (by linarith) r)
      have hnn2 : 0 ≤ (Real.log (2 + y)) ^ s := Real.rpow_nonneg hlogy_pos.le s
      have h1 := Real.rpow_le_rpow (mul_nonneg hnn1 hnn2) hlogW_pow
        (by positivity : 0 ≤ 1 / (q + 1))
      rw [Real.mul_rpow hnn1 hnn2, Real.mul_rpow hα.le (Real.rpow_nonneg (by linarith) r),
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul hlogy_pos.le,
        ← Real.rpow_mul (log_add_two_pos (Nat.cast_nonneg W_nat)).le,
        mul_one_div_cancel hq1_pos.ne', Real.rpow_one] at h1
      simpa only [α', e_r, e_s, mul_one_div] using h1
    have hlogA_pos : 0 < 1 + Real.log A / Real.log 2 := by
      have : 0 ≤ Real.log A / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by linarith)) log_two_pos.le
      linarith
    have hpow_y : (A / 2) ^ e_r * (1 + x) ^ e_r ≤ (1 + y) ^ e_r := by
      rw [← Real.mul_rpow (by positivity) (by linarith)]
      exact Real.rpow_le_rpow (by positivity) (by simp only [y]; nlinarith) he_r.le
    have hlog_y : (1 + Real.log A / Real.log 2) ^ (min 0 e_s) * (Real.log (2 + x)) ^ e_s ≤
        (Real.log (2 + y)) ^ e_s := by
      by_cases hes : 0 ≤ e_s
      · rw [min_eq_left hes, Real.rpow_zero, one_mul]
        exact Real.rpow_le_rpow hlogx_pos.le
          (Real.log_le_log (by linarith) (by simp only [y]; nlinarith)) hes
      · push Not at hes
        rw [min_eq_right hes.le]
        have hlog_le := log_mul_add_two_le (by linarith : 1 ≤ A) hx
        have hrpow := Real.rpow_le_rpow_of_nonpos hlogy_pos (by simpa [y] using hlog_le) hes.le
        rwa [Real.mul_rpow hlogA_pos.le hlogx_pos.le] at hrpow
    have h2Ex_le_logW : 2 * E_x ≤ Real.log (2 + (W_nat : ℝ)) := by
      have hEx_nn : 0 ≤ E_x :=
        mul_nonneg (Real.rpow_nonneg (by linarith) e_r) (Real.rpow_nonneg hlogx_pos.le e_s)
      have hstep : (α' * (A / 2) ^ e_r * (1 + Real.log A / Real.log 2) ^ (min 0 e_s)) * E_x ≤
          α' * (1 + y) ^ e_r * (Real.log (2 + y)) ^ e_s := by
        calc (α' * (A / 2) ^ e_r * (1 + Real.log A / Real.log 2) ^ (min 0 e_s)) * E_x
            = α' * ((A / 2) ^ e_r * (1 + x) ^ e_r) *
                ((1 + Real.log A / Real.log 2) ^ (min 0 e_s) * (Real.log (2 + x)) ^ e_s) := by
              simp only [E_x]; ring
          _ ≤ α' * (1 + y) ^ e_r * (Real.log (2 + y)) ^ e_s :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow_y hα'.le) hlog_y
                (mul_nonneg (Real.rpow_nonneg hlogA_pos.le _) (Real.rpow_nonneg hlogx_pos.le _))
                (mul_nonneg hα'.le (Real.rpow_nonneg (by linarith) e_r))
      exact (mul_le_mul_of_nonneg_right hA_ratio hEx_nn).trans (hstep.trans hlogW_ge)
    have hEx_ge_log4 : Real.log 4 ≤ E_x := hEx_big x ((le_max_right _ _).trans hx_small.le)
    have hexp_le_2W : Real.exp (2 * E_x) ≤ 2 + (W_nat : ℝ) := by
      have := Real.exp_le_exp.mpr h2Ex_le_logW
      rwa [Real.exp_log (by positivity)] at this
    have h4_le_exp : (4 : ℝ) ≤ Real.exp E_x := by
      have := Real.exp_le_exp.mpr hEx_ge_log4
      rwa [Real.exp_log (by norm_num)] at this
    have hexp_sq : Real.exp (2 * E_x) = Real.exp E_x * Real.exp E_x := by
      rw [two_mul, Real.exp_add]
    have hC2 : (2 : ℝ) ≤ C_final := le_max_right _ _
    have hW_nn : (0 : ℝ) ≤ (W_nat : ℝ) := Nat.cast_nonneg _
    nlinarith [Real.exp_pos E_x]

end AnalyticInversion

end PaperLib.SimpleGraph
