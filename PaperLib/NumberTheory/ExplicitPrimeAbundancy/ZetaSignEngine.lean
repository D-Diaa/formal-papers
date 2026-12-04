module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSignRat

import Mathlib.Topology.Order.IntermediateValue

/-!
# Verified Pure-`Nat` Rational-Kernel Sign Checker and Certificate Tree Engine

This module defines the pure-`Nat` boolean sign checkers `checkRat0`, `checkRat1`, the unified
dispatcher `checkCert`, and the balanced certificate tree `CertTree` / `checkCertTree`.
It proves (under standard Lean axioms) soundness (`checkRat0_sound`, `checkRat1_sound`,
`checkCert_sound`) via
`hardyZ_pos_of_ratSum1` / `hardyZ_neg_of_ratSum1`, and converts a verified `CertTree` into an
explicit `Finset ℝ` of critical-line zeros of `hardyZ` via the intermediate value theorem
(`certTree_zeros`, `stitch_cert_zeros`).
-/

@[expose] public section

open Complex Real

namespace ExplicitPrimeAbundancy

/-! ### 1. Pure-`Nat` rational-kernel checkers and certificate trees -/

/-- Post-fold decision body of `checkRat0`. -/
def checkRat0Body (tNum A N rp rn : ℕ) (wantPos : Bool) : Bool :=
  let (okSign, magS) :=
    if wantPos then (decide (rn < rp), (rp - rn) / signS)
    else (decide (rp < rn), (rn - rp) / signS)
  if !okSign then false
  else
    let (errBase, sqrtNHi) := ratAnalyticErrBase tNum A N
    let cimS := (signS * sqrtNHi * (2 * A + A * A) * 64) / (100 * tNum) + 1
    let w0BdS := (signS * sqrtNHi) / 50 + 1
    let e4 := (10240 * (w0BdS + cimS)) / tNum + 1
    let roundS := 2 * N + 10 * sqrtNHi + 10
    let e5 := (25 * 1048576 * (magS + roundS + cimS)) / (tNum * tNum) + 1
    decide (errBase + e4 + e5 + 2 * cimS + 2 * roundS < 2 * magS)

/-- Pure-`Nat` zeroth-order smoothed rational-kernel sign checker for `hardyZ (tNum / 1024)`. -/
def checkRat0 (tNum A N : ℕ) (wantPos : Bool) : Bool :=
  if !validRatParams tNum A N then false
  else
    let m := A / 2
    let thL := thetaShiftNat tNum
    let (rp, rn) := treeFold2 N (fun _ k2 lk isk ↦ rat0Step tNum m thL k2 lk isk) masterTree
    checkRat0Body tNum A N rp rn wantPos

/-- Post-fold decision body of `checkRat1`. -/
def checkRat1Body (tNum A N rp rn ip in_ : ℕ) (wantPos : Bool) : Bool :=
  let (okSign, magRe) :=
    if wantPos then (decide (rn < rp), (rp - rn) / signS)
    else (decide (rp < rn), (rn - rp) / signS)
  if !okSign then false
  else
    let magIm := if in_ ≤ ip then (ip - in_) / signS else (in_ - ip) / signS
    let (errBase, sqrtNHi) := ratAnalyticErrBase tNum A N
    let roundZ := 4 * N + 4 * sqrtNHi + 10
    let e4 := (10240 * (magIm + roundZ)) / tNum + 1
    let e5 := (25 * 1048576 * (magRe + roundZ)) / (tNum * tNum) + 1
    decide (errBase + e4 + e5 + 2 * roundZ < 2 * magRe)

/-- Pure-`Nat` first-order smoothed rational-kernel sign checker for `hardyZ (tNum / 1024)`. -/
def checkRat1 (tNum A N : ℕ) (wantPos : Bool) : Bool :=
  if !validRatParams tNum A N then false
  else
    let m := A / 2
    let thL := thetaShiftNat tNum
    let (rp, rn, ip, in_) :=
      treeFold4 N (fun _ k2 lk isk ↦ rat1Step tNum A m thL k2 lk isk) masterTree
    checkRat1Body tNum A N rp rn ip in_ wantPos

/-- Unified sign-check dispatcher (`0 = EM4`, `1 = Rat0`, `2 = Rat1`). -/
def checkCert (method tNum A N : ℕ) (wantPos : Bool) : Bool :=
  if method == 0 then checkEM4 tNum N wantPos
  else if method == 1 then checkRat0 tNum A N wantPos
  else if method == 2 then checkRat1 tNum A N wantPos
  else false

/-- Balanced binary tree of sign-change certificate points. -/
inductive CertTree where
  | leaf (method tNum A N : ℕ) (wantPos : Bool)
  | node (l r : CertTree)

/-- Recursively verifies a `CertTree` and returns
`some (loT, sLo, hiT, sHi, count)` giving the endpoint coordinates, certified endpoint signs,
and exact number of strict sign changes. -/
def checkCertTree : CertTree → Option (ℕ × Bool × ℕ × Bool × ℕ)
  | .leaf method tNum A N wantPos =>
    if checkCert method tNum A N wantPos then some (tNum, wantPos, tNum, wantPos, 0) else none
  | .node l r =>
    match checkCertTree l, checkCertTree r with
    | some (loL, sLoL, hiL, sHiL, cL), some (loR, sLoR, hiR, sHiR, cR) =>
      if hiL < loR && sHiL != sLoR then some (loL, sLoL, hiR, sHiR, cL + cR + 1) else none
    | _, _ => none

@[simp]
theorem checkCertTree_leaf (method tNum A N : ℕ) (wantPos : Bool) :
    checkCertTree (.leaf method tNum A N wantPos) =
      if checkCert method tNum A N wantPos then some (tNum, wantPos, tNum, wantPos, 0) else none :=
  rfl


/-! ### 2. Soundness helpers and finalization for `checkRat0` and `checkRat1` -/

private lemma rat_tNum_ge180 {tNum A m : ℕ} (hm3 : 3 ≤ m) (hAm : A = 2 * m)
    (htLo : 30 * A * 1024 ≤ tNum) : 180 * 1024 ≤ tNum := by
  nlinarith

private lemma rat_finalize {tNum A N rp rn errBase e4 totRound : ℕ} {wantPos : Bool}
    (hA_lo : (6 : ℝ) ≤ (A : ℝ)) (hA_hi : (A : ℝ) ≤ 16)
    (htA : 30 * (A : ℝ) ≤ (tNum : ℝ) / 1024) (hNLo : 1 ≤ N) (htNum_pos : 0 < tNum)
    (hbase : 4 * Real.sqrt (N : ℝ) *
        (((A : ℝ) ^ 4 / 50 + 3 * (A : ℝ) ^ 3 / 50 + (A : ℝ) ^ 2 / 8 + 5 * (A : ℝ) / 2) /
          ((tNum : ℝ) / 1024) ^ 2 + ((tNum : ℝ) / 1024) ^ (1 / 4 : ℝ) / 500000) +
      14 * Real.sqrt (((tNum : ℝ) / 1024) / (2 * π)) ^ ((A : ℝ) - 1) /
        (N : ℝ) ^ ((A : ℝ) - 3 / 2) +
      1 / (1000000 * ((tNum : ℝ) / 1024) ^ 2) ≤ (errBase : ℝ) / (signS : ℝ))
    (he4 : (10 / ((tNum : ℝ) / 1024)) *
        |(Complex.exp (I * (thetaMain ((tNum : ℝ) / 1024) : ℂ)) *
          ratSum1 ((tNum : ℝ) / 1024) (A : ℝ) N).im| ≤ (e4 : ℝ) / (signS : ℝ))
    (hre : |((rp : ℝ) - (rn : ℝ)) / (signS : ℝ) ^ 2 -
        (Complex.exp (I * (thetaMain ((tNum : ℝ) / 1024) : ℂ)) *
          ratSum1 ((tNum : ℝ) / 1024) (A : ℝ) N).re| ≤ ((totRound : ℝ) - 1) / (signS : ℝ))
    (hchk : if wantPos then
        rn < rp ∧ errBase + e4 +
          ((25 * 1048576 * ((rp - rn) / signS + totRound)) / (tNum * tNum) + 1) +
          2 * totRound < 2 * ((rp - rn) / signS)
      else
        rp < rn ∧ errBase + e4 +
          ((25 * 1048576 * ((rn - rp) / signS + totRound)) / (tNum * tNum) + 1) +
          2 * totRound < 2 * ((rn - rp) / signS)) :
    if wantPos then 0 < hardyZ ((tNum : ℝ) / 1024) else hardyZ ((tNum : ℝ) / 1024) < 0 := by
  set t : ℝ := (tNum : ℝ) / 1024
  set z := Complex.exp (I * (thetaMain t : ℂ)) * ratSum1 t (A : ℝ) N
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS_def]
  have hS2 : (0 : ℝ) < (signS : ℝ) ^ 2 := sq_pos_of_pos hS
  have htNum_ne : (tNum : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htNum_pos.ne'
  have ht_pos : 0 < t := by linarith
  have hre' := abs_le.mp hre
  have hstep : ∀ (hi lo : ℕ), lo < hi →
      errBase + e4 + ((25 * 1048576 * ((hi - lo) / signS + totRound)) / (tNum * tNum) + 1) +
        2 * totRound < 2 * ((hi - lo) / signS) →
      (hi = rp ∧ lo = rn ∨ hi = rn ∧ lo = rp) →
      4 * Real.sqrt (N : ℝ) *
        (((A : ℝ) ^ 4 / 50 + 3 * (A : ℝ) ^ 3 / 50 + (A : ℝ) ^ 2 / 8 + 5 * (A : ℝ) / 2) / t ^ 2 +
          t ^ (1 / 4 : ℝ) / 500000) +
      14 * Real.sqrt (t / (2 * π)) ^ ((A : ℝ) - 1) / (N : ℝ) ^ ((A : ℝ) - 3 / 2) +
      1 / (1000000 * t ^ 2) + (10 / t) * |z.im| + (25 / t ^ 2) * |z.re| <
        2 * (if hi = rp then z.re else -z.re) := by
    intro hi lo hlt hmag hcases
    set magS := (hi - lo) / signS
    set e5 := (25 * 1048576 * (magS + totRound)) / (tNum * tNum) + 1
    have hdiv_le : (magS : ℝ) / (signS : ℝ) ≤ ((hi : ℝ) - (lo : ℝ)) / (signS : ℝ) ^ 2 := by
      have h1 := natDiv_real_le (hi - lo) signS
      rw [Nat.cast_sub hlt.le] at h1
      have h2 := div_le_div_of_nonneg_right h1 hS.le
      rwa [div_div, ← sq] at h2
    have hdiv_lt : ((hi : ℝ) - (lo : ℝ)) / (signS : ℝ) ^ 2 < ((magS : ℝ) + 1) / (signS : ℝ) := by
      have h1 := natDiv_real_gt (hi - lo) (b := signS) (by norm_num [signS_def])
      rw [Nat.cast_sub hlt.le] at h1
      have h2 := div_lt_div_of_pos_right (show ((hi : ℝ) - (lo : ℝ)) / (signS : ℝ) <
        (magS : ℝ) + 1 by linarith) hS
      rwa [div_div, ← sq] at h2
    have hnn : (0 : ℝ) ≤ ((hi : ℝ) - (lo : ℝ)) / (signS : ℝ) ^ 2 := by
      have : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast hlt
      exact div_nonneg (by linarith) hS2.le
    have hrew1 : ((magS : ℝ) + 1) / (signS : ℝ) + ((totRound : ℝ) - 1) / (signS : ℝ) =
        ((magS : ℝ) + (totRound : ℝ)) / (signS : ℝ) := by ring
    have hzre_abs : |z.re| ≤ ((magS : ℝ) + (totRound : ℝ)) / (signS : ℝ) := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [abs_le]; constructor <;> linarith only [hdiv_lt, hre'.1, hre'.2, hrew1, hnn]
      · have hneg : ((lo : ℝ) - (hi : ℝ)) / (signS : ℝ) ^ 2 =
            -(((hi : ℝ) - (lo : ℝ)) / (signS : ℝ) ^ 2) := by ring
        rw [hneg] at hre'
        rw [abs_le]; constructor <;> linarith only [hdiv_lt, hre'.1, hre'.2, hrew1, hnn]
    have he5_bd : (25 / t ^ 2) * |z.re| ≤ (e5 : ℝ) / (signS : ℝ) := by
      have hgt := natDiv_real_gt (25 * 1048576 * (magS + totRound))
        (b := tNum * tNum) (by positivity)
      have hrat : ((25 * 1048576 * (magS + totRound) : ℕ) : ℝ) /
          ((tNum * tNum : ℕ) : ℝ) / (signS : ℝ) =
          (25 / t ^ 2) * (((magS : ℝ) + (totRound : ℝ)) / (signS : ℝ)) := by
        push_cast; simp only [t]; field_simp [htNum_ne, hS.ne']; ring
      have h1 := mul_le_mul_of_nonneg_left hzre_abs (by positivity : 0 ≤ 25 / t ^ 2)
      have h2 : ((25 * 1048576 * (magS + totRound) : ℕ) : ℝ) /
          ((tNum * tNum : ℕ) : ℝ) < (e5 : ℝ) := by
        have : (e5 : ℝ) = (((25 * 1048576 * (magS + totRound)) /
            (tNum * tNum) : ℕ) : ℝ) + 1 := by simp only [e5, Nat.cast_add, Nat.cast_one]
        linarith
      have h3 := div_lt_div_of_pos_right h2 hS
      linarith only [h1, h3, hrat]
    have hmagR : ((errBase : ℝ) + (e4 : ℝ) + (e5 : ℝ) + 2 * (totRound : ℝ)) / (signS : ℝ) <
        2 * ((magS : ℝ) / (signS : ℝ)) := by
      have h1 : ((errBase + e4 + e5 + 2 * totRound : ℕ) : ℝ) < ((2 * magS : ℕ) : ℝ) := by
        exact_mod_cast hmag
      push_cast at h1
      have h2 := div_lt_div_of_pos_right h1 hS
      rwa [mul_div_assoc] at h2
    have hsplit : ((errBase : ℝ) + (e4 : ℝ) + (e5 : ℝ) + 2 * (totRound : ℝ)) / (signS : ℝ) =
        (errBase : ℝ) / (signS : ℝ) + (e4 : ℝ) / (signS : ℝ) + (e5 : ℝ) / (signS : ℝ) +
          2 * (((totRound : ℝ) - 1) / (signS : ℝ)) + 2 / (signS : ℝ) := by ring
    have h2S : (0 : ℝ) < 2 / (signS : ℝ) := by positivity
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [↓reduceIte]
      linarith only [hbase, he4, he5_bd, hmagR, hsplit, hdiv_le, hre'.2, h2S]
    · have hne : hi ≠ lo := hlt.ne'
      simp only [hne, ↓reduceIte]
      have hneg : ((lo : ℝ) - (hi : ℝ)) / (signS : ℝ) ^ 2 =
          -(((hi : ℝ) - (lo : ℝ)) / (signS : ℝ) ^ 2) := by ring
      rw [hneg] at hre'
      linarith only [hbase, he4, he5_bd, hmagR, hsplit, hdiv_le, hre'.1, h2S]
  cases wantPos
  · simp only [Bool.false_eq_true, ↓reduceIte] at hchk ⊢
    have hmain := hstep rn rp hchk.1 hchk.2 (Or.inr ⟨rfl, rfl⟩)
    have hne : rn ≠ rp := hchk.1.ne'
    simp only [hne, ↓reduceIte] at hmain
    refine hardyZ_neg_of_ratSum1 hA_lo hA_hi htA hNLo ?_
    dsimp only; change _ < -(2 * z.re); linarith only [hmain]
  · simp only [↓reduceIte] at hchk ⊢
    have hmain := hstep rp rn hchk.1 hchk.2 (Or.inl ⟨rfl, rfl⟩)
    simp only [↓reduceIte] at hmain
    refine hardyZ_pos_of_ratSum1 hA_lo hA_hi htA hNLo ?_
    dsimp only; change _ < 2 * z.re; linarith only [hmain]

private lemma checkRat0Body_spec {tNum A N rp rn : ℕ} {wantPos : Bool}
    (h : checkRat0Body tNum A N rp rn wantPos = true) :
    let (errBase, sqrtNHi) := ratAnalyticErrBase tNum A N
    let cimS := (signS * sqrtNHi * (2 * A + A * A) * 64) / (100 * tNum) + 1
    let w0BdS := (signS * sqrtNHi) / 50 + 1
    let e4 := (10240 * (w0BdS + cimS)) / tNum + 1
    let roundS := 2 * N + 10 * sqrtNHi + 10
    if wantPos then
      rn < rp ∧ errBase + e4 +
        ((25 * 1048576 * ((rp - rn) / signS + (roundS + cimS))) / (tNum * tNum) + 1) +
        2 * (roundS + cimS) < 2 * ((rp - rn) / signS)
    else
      rp < rn ∧ errBase + e4 +
        ((25 * 1048576 * ((rn - rp) / signS + (roundS + cimS))) / (tNum * tNum) + 1) +
        2 * (roundS + cimS) < 2 * ((rn - rp) / signS) := by
  simp only [checkRat0Body] at h
  generalize ratAnalyticErrBase tNum A N = p at h ⊢
  rcases p with ⟨errBase, sqrtNHi⟩
  cases wantPos <;> simp only [↓reduceIte, Bool.false_eq_true] at h ⊢
  · by_cases hlt : rp < rn
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq] at h
      refine ⟨hlt, ?_⟩
      have ha : (rn - rp) / signS + (2 * N + 10 * sqrtNHi + 10 +
          ((signS * sqrtNHi * (2 * A + A * A) * 64) / (100 * tNum) + 1)) =
          (rn - rp) / signS + (2 * N + 10 * sqrtNHi + 10) +
          ((signS * sqrtNHi * (2 * A + A * A) * 64) / (100 * tNum) + 1) := by omega
      rw [ha]; omega
    · simp only [hlt, decide_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at h
  · by_cases hlt : rn < rp
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq] at h
      refine ⟨hlt, ?_⟩
      have ha : (rp - rn) / signS + (2 * N + 10 * sqrtNHi + 10 +
          ((signS * sqrtNHi * (2 * A + A * A) * 64) / (100 * tNum) + 1)) =
          (rp - rn) / signS + (2 * N + 10 * sqrtNHi + 10) +
          ((signS * sqrtNHi * (2 * A + A * A) * 64) / (100 * tNum) + 1) := by omega
      rw [ha]; omega
    · simp only [hlt, decide_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at h

private lemma checkRat1Body_spec {tNum A N rp rn ip in_ : ℕ} {wantPos : Bool}
    (h : checkRat1Body tNum A N rp rn ip in_ wantPos = true) :
    let (errBase, sqrtNHi) := ratAnalyticErrBase tNum A N
    let magIm := if in_ ≤ ip then (ip - in_) / signS else (in_ - ip) / signS
    let roundZ := 4 * N + 4 * sqrtNHi + 10
    let e4 := (10240 * (magIm + roundZ)) / tNum + 1
    if wantPos then
      rn < rp ∧ errBase + e4 +
        ((25 * 1048576 * ((rp - rn) / signS + roundZ)) / (tNum * tNum) + 1) +
        2 * roundZ < 2 * ((rp - rn) / signS)
    else
      rp < rn ∧ errBase + e4 +
        ((25 * 1048576 * ((rn - rp) / signS + roundZ)) / (tNum * tNum) + 1) +
        2 * roundZ < 2 * ((rn - rp) / signS) := by
  simp only [checkRat1Body] at h
  generalize ratAnalyticErrBase tNum A N = p at h ⊢
  rcases p with ⟨errBase, sqrtNHi⟩
  cases wantPos <;> simp only [↓reduceIte, Bool.false_eq_true] at h ⊢
  · by_cases hlt : rp < rn
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq] at h
      exact ⟨hlt, h⟩
    · simp only [hlt, decide_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at h
  · by_cases hlt : rn < rp
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq] at h
      exact ⟨hlt, h⟩
    · simp only [hlt, decide_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at h


/-! ### 3. Soundness of `checkRat0`, `checkRat1`, and `checkCert` -/

/-- Soundness of `checkRat0`: certifies the strict sign of `hardyZ (tNum / 1024)`. -/
theorem checkRat0_sound {tNum A N : ℕ} {wantPos : Bool}
    (h : checkRat0 tNum A N wantPos = true) :
    if wantPos then 0 < hardyZ ((tNum : ℝ) / 1024) else hardyZ ((tNum : ℝ) / 1024) < 0 := by
  have hvalid : validRatParams tNum A N = true := by
    by_contra hfv
    have hf : validRatParams tNum A N = false := Bool.eq_false_iff.mpr hfv
    simp only [checkRat0, hf, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at h
  obtain ⟨m, hm3, hm8, hAm, htLo, htHi, hNLo, hNHi⟩ := validRatParams_unpack hvalid
  have htNum_ge : 180 * 1024 ≤ tNum := rat_tNum_ge180 hm3 hAm htLo
  have htNum_pos : 0 < tNum := by omega
  have htNum_ne : (tNum : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htNum_pos.ne'
  have hm_eq : A / 2 = m := by omega
  have hbody : checkRat0Body tNum A N
      (treeFold2 N (fun _ k2 lk isk ↦ rat0Step tNum m (thetaShiftNat tNum) k2 lk isk)
        masterTree).1
      (treeFold2 N (fun _ k2 lk isk ↦ rat0Step tNum m (thetaShiftNat tNum) k2 lk isk)
        masterTree).2 wantPos = true := by
    unfold checkRat0 at h
    simpa only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hm_eq] using h
  have hchk := checkRat0Body_spec hbody
  dsimp only at hchk
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS_def]
  set t : ℝ := (tNum : ℝ) / 1024
  have hA_lo : (6 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 6 ≤ A)
  have hA_hi : (A : ℝ) ≤ 16 := by exact_mod_cast (by omega : A ≤ 16)
  have htA : 30 * (A : ℝ) ≤ t := by
    have : ((30 * A * 1024 : ℕ) : ℝ) ≤ (tNum : ℝ) := by exact_mod_cast htLo
    push_cast at this; simp only [t]; linarith
  have ht_pos : 0 < t := by linarith
  have hth_bd := abs_thetaShiftNat_sub_thetaMain
    (le_trans (by norm_num) htNum_ge : 13 * 1024 ≤ tNum) htHi
  have hth_le : thetaShiftNat tNum ≤ 10 ^ 6 * signSL :=
    hth_bd.2.trans (by norm_num [signSL_def])
  have hbase := ratAnalyticErrBase_sound hm3 hm8 hAm htLo htHi hNLo hNHi
  dsimp only at hbase
  set errBase := (ratAnalyticErrBase tNum A N).1
  set sqrtNHi := (ratAnalyticErrBase tNum A N).2
  set f0 : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ := fun _ k2 lk isk ↦
    rat0Step tNum m (thetaShiftNat tNum) k2 lk isk
  have hfold := treeFold2_masterTree hNHi f0
  set rp := (treeFold2 N f0 masterTree).1
  set rn := (treeFold2 N f0 masterTree).2
  set cimS := (signS * sqrtNHi * (2 * A + A * A) * 64) / (100 * tNum) + 1
  set w0BdS := (signS * sqrtNHi) / 50 + 1
  set e4 := (10240 * (w0BdS + cimS)) / tNum + 1
  set roundS := 2 * N + 10 * sqrtNHi + 10
  set X : ℝ := Real.sqrt (t / (2 * π))
  set z0Re : ℝ := ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
    ratWeight0 (A : ℝ) (Real.log (X / ((n : ℝ) + 1))) *
      Real.cos (thetaMain t - t * Real.log ((n : ℝ) + 1))
  have hsum_inv := sum_inv_sqrt_le_two_sqrt N
  have hz0_err : |((rp : ℝ) - (rn : ℝ)) / (signS : ℝ) ^ 2 - z0Re| ≤
      ((roundS : ℝ) - 1) / (signS : ℝ) := by
    have hrp_eq : ((rp : ℝ) - (rn : ℝ)) / (signS : ℝ) ^ 2 =
        ∑ n ∈ Finset.range N,
          (((f0 (n + 1) ((n + 1) * (n + 1)) (logRatNat (n + 1) 1)
              (isqrtBits 27 (signS * signS / (n + 1)))).1 : ℝ) -
           ((f0 (n + 1) ((n + 1) * (n + 1)) (logRatNat (n + 1) 1)
              (isqrtBits 27 (signS * signS / (n + 1)))).2 : ℝ)) / (signS : ℝ) ^ 2 := by
      simp only [rp, rn, hfold, Nat.cast_sum]
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
    rw [hrp_eq, show z0Re = _ from rfl, ← Finset.sum_sub_distrib]
    have hper : ∀ n ∈ Finset.range N,
        |(((f0 (n + 1) ((n + 1) * (n + 1)) (logRatNat (n + 1) 1)
              (isqrtBits 27 (signS * signS / (n + 1)))).1 : ℝ) -
           ((f0 (n + 1) ((n + 1) * (n + 1)) (logRatNat (n + 1) 1)
              (isqrtBits 27 (signS * signS / (n + 1)))).2 : ℝ)) / (signS : ℝ) ^ 2 -
          ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
            ratWeight0 (A : ℝ) (Real.log (X / ((n : ℝ) + 1))) *
            Real.cos (thetaMain t - t * Real.log ((n : ℝ) + 1))| ≤
          (2 + 445 * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) / (signS : ℝ) := by
      intro n hn
      have hnN : n < N := Finset.mem_range.mp hn
      have hlk := abs_logRatNat_sub_log (p := n + 1) (q := 1) (by norm_num) (by omega) (by omega)
      simp only [Nat.cast_one, div_one, Nat.cast_add] at hlk
      have hisk := isqrt_inv_sqrt_bounds (k := n + 1) (by omega)
      simp only [Nat.cast_add, Nat.cast_one] at hisk
      exact rat0_term_err hm3 hm8 hAm htLo htHi (by omega) hth_le hth_bd.1 hlk hisk.1 hisk.2
    calc |∑ n ∈ Finset.range N, _|
        ≤ ∑ n ∈ Finset.range N, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range N, (2 + 445 * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) / (signS : ℝ) :=
          Finset.sum_le_sum hper
      _ = (2 * (N : ℝ) + 445 * ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) /
            (signS : ℝ) := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, ← Finset.mul_sum]; ring
      _ ≤ (2 * (N : ℝ) + 445 * (2 * Real.sqrt (N : ℝ))) / (signS : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hS.le
      _ ≤ ((roundS : ℝ) - 1) / (signS : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hS.le
          simp only [roundS, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          linarith [hbase.1]
  set z := Complex.exp (I * (thetaMain t : ℂ)) * ratSum1 t (A : ℝ) N
  have hreim := ratSum1_re_im_eq t (A : ℝ) N
  dsimp only at hreim
  have hcimS_bd : 2 * Real.sqrt (N : ℝ) * ((2 * (A : ℝ) + (A : ℝ) ^ 2) / (32 * t)) ≤
      (cimS : ℝ) / (signS : ℝ) := by
    have hmono : 2 * Real.sqrt (N : ℝ) * ((2 * (A : ℝ) + (A : ℝ) ^ 2) / (32 * t)) ≤
        2 * ((sqrtNHi : ℝ) / 100) * ((2 * (A : ℝ) + (A : ℝ) ^ 2) / (32 * t)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase.1 (by norm_num)) (by positivity)
    have hgt := natDiv_real_gt (signS * sqrtNHi * (2 * A + A * A) * 64)
      (b := 100 * tNum) (by positivity)
    have hrat : ((signS * sqrtNHi * (2 * A + A * A) * 64 : ℕ) : ℝ) / ((100 * tNum : ℕ) : ℝ) =
        (signS : ℝ) * (2 * ((sqrtNHi : ℝ) / 100) * ((2 * (A : ℝ) + (A : ℝ) ^ 2) / (32 * t))) := by
      push_cast; simp only [t]; field_simp [htNum_ne]; ring
    rw [le_div_iff₀ hS, mul_comm _ (signS : ℝ)]
    have hcast : (cimS : ℝ) = (((signS * sqrtNHi * (2 * A + A * A) * 64) /
        (100 * tNum) : ℕ) : ℝ) + 1 := by simp only [cimS, Nat.cast_add, Nat.cast_one]
    rw [hrat] at hgt
    have := mul_le_mul_of_nonneg_left hmono hS.le
    linarith only [hcast, hgt, this]
  have hw0BdS_bd : 2 * Real.sqrt (N : ℝ) ≤ (w0BdS : ℝ) / (signS : ℝ) := by
    have hgt := natDiv_real_gt (signS * sqrtNHi) (b := 50) (by norm_num)
    have hrat : ((signS * sqrtNHi : ℕ) : ℝ) / ((50 : ℕ) : ℝ) =
        (signS : ℝ) * (2 * ((sqrtNHi : ℝ) / 100)) := by push_cast; ring
    rw [le_div_iff₀ hS, mul_comm _ (signS : ℝ)]
    have hcast : (w0BdS : ℝ) = (((signS * sqrtNHi) / 50 : ℕ) : ℝ) + 1 := by
      simp only [w0BdS, Nat.cast_add, Nat.cast_one]
    rw [hrat] at hgt
    have h2n : 2 * Real.sqrt (N : ℝ) ≤ 2 * ((sqrtNHi : ℝ) / 100) :=
      mul_le_mul_of_nonneg_left hbase.1 (by norm_num)
    have := mul_le_mul_of_nonneg_left h2n hS.le
    linarith only [hcast, hgt, this]
  have hre_diff : |z.re - z0Re| ≤ (cimS : ℝ) / (signS : ℝ) := by
    have heq : z.re - z0Re = ∑ n ∈ Finset.range N, -(((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
        (((ratWeight1 (A : ℝ) (Real.log (X / ((n : ℝ) + 1))) -
          ratWeight2 (A : ℝ) (Real.log (X / ((n : ℝ) + 1)))) / (4 * t)) *
          Real.sin (thetaMain t - t * Real.log ((n : ℝ) + 1)))) := by
      rw [hreim.1, show z0Re = _ from rfl, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [heq]
    calc |∑ n ∈ Finset.range N, _|
        ≤ ∑ n ∈ Finset.range N, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
            ((2 * (A : ℝ) + (A : ℝ) ^ 2) / (32 * t)) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [abs_neg, abs_mul, abs_mul, abs_div,
            abs_of_pos (by positivity : 0 < ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))),
            abs_of_pos (by positivity : 0 < 4 * t)]
          set yn : ℝ := Real.log (X / ((n : ℝ) + 1))
          have hw := abs_ratWeight1_sub_ratWeight2_le (A := (A : ℝ)) (y := yn) (by linarith)
          have h1 : |ratWeight1 (A : ℝ) yn - ratWeight2 (A : ℝ) yn| / (4 * t) *
              |Real.sin (thetaMain t - t * Real.log ((n : ℝ) + 1))| ≤
              (2 * (A : ℝ) + (A : ℝ) ^ 2) / (32 * t) := by
            calc _ ≤ (((2 * (A : ℝ) + (A : ℝ) ^ 2) / 8) / (4 * t)) * 1 :=
                  mul_le_mul (div_le_div_of_nonneg_right hw (by positivity))
                    (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
              _ = (2 * (A : ℝ) + (A : ℝ) ^ 2) / (32 * t) := by ring
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) *
            ((2 * (A : ℝ) + (A : ℝ) ^ 2) / (32 * t)) := by rw [← Finset.sum_mul]
      _ ≤ (2 * Real.sqrt (N : ℝ)) * ((2 * (A : ℝ) + (A : ℝ) ^ 2) / (32 * t)) :=
          mul_le_mul_of_nonneg_right hsum_inv (by positivity)
      _ ≤ (cimS : ℝ) / (signS : ℝ) := hcimS_bd
  have him_bd : |z.im| ≤ ((w0BdS : ℝ) + (cimS : ℝ)) / (signS : ℝ) := by
    rw [hreim.2]
    have hstep : |∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
          (ratWeight0 (A : ℝ) (Real.log (X / ((n : ℝ) + 1))) *
            Real.sin (thetaMain t - t * Real.log ((n : ℝ) + 1)) +
           ((ratWeight1 (A : ℝ) (Real.log (X / ((n : ℝ) + 1))) -
             ratWeight2 (A : ℝ) (Real.log (X / ((n : ℝ) + 1)))) / (4 * t)) *
            Real.cos (thetaMain t - t * Real.log ((n : ℝ) + 1)))| ≤
        (2 * Real.sqrt (N : ℝ)) * (1 + (2 * (A : ℝ) + (A : ℝ) ^ 2) / (32 * t)) := by
      calc |∑ n ∈ Finset.range N, _|
          ≤ ∑ n ∈ Finset.range N, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
              (1 + (2 * (A : ℝ) + (A : ℝ) ^ 2) / (32 * t)) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [abs_mul, abs_of_pos (by positivity : 0 < ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)))]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            set yn : ℝ := Real.log (X / ((n : ℝ) + 1))
            have htri := abs_add_le
              (ratWeight0 (A : ℝ) yn * Real.sin (thetaMain t - t * Real.log ((n : ℝ) + 1)))
              (((ratWeight1 (A : ℝ) yn - ratWeight2 (A : ℝ) yn) / (4 * t)) *
                Real.cos (thetaMain t - t * Real.log ((n : ℝ) + 1)))
            have hw0_1 : |ratWeight0 (A : ℝ) yn| ≤ 1 := by
              rw [ratWeight0_eq, abs_of_pos (by positivity)]
              exact div_le_one_of_le₀ (by linarith [Real.exp_pos (-(A : ℝ) * yn)]) (by positivity)
            have ha : |ratWeight0 (A : ℝ) yn *
                Real.sin (thetaMain t - t * Real.log ((n : ℝ) + 1))| ≤ 1 := by
              rw [abs_mul]
              calc _ ≤ 1 * 1 := mul_le_mul hw0_1 (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            have hb : |((ratWeight1 (A : ℝ) yn - ratWeight2 (A : ℝ) yn) / (4 * t)) *
                Real.cos (thetaMain t - t * Real.log ((n : ℝ) + 1))| ≤
                (2 * (A : ℝ) + (A : ℝ) ^ 2) / (32 * t) := by
              rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 4 * t)]
              have hw := abs_ratWeight1_sub_ratWeight2_le (A := (A : ℝ)) (y := yn) (by linarith)
              calc _ ≤ (((2 * (A : ℝ) + (A : ℝ) ^ 2) / 8) / (4 * t)) * 1 :=
                    mul_le_mul (div_le_div_of_nonneg_right hw (by positivity))
                      (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
                _ = (2 * (A : ℝ) + (A : ℝ) ^ 2) / (32 * t) := by ring
            linarith only [htri, ha, hb]
        _ = (∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) *
              (1 + (2 * (A : ℝ) + (A : ℝ) ^ 2) / (32 * t)) := by rw [← Finset.sum_mul]
        _ ≤ (2 * Real.sqrt (N : ℝ)) * (1 + (2 * (A : ℝ) + (A : ℝ) ^ 2) / (32 * t)) :=
            mul_le_mul_of_nonneg_right hsum_inv (by positivity)
    rw [add_div]
    have hmul : 2 * Real.sqrt (N : ℝ) * (1 + (2 * (A : ℝ) + (A : ℝ) ^ 2) / (32 * t)) =
        2 * Real.sqrt (N : ℝ) + 2 * Real.sqrt (N : ℝ) * ((2 * (A : ℝ) + (A : ℝ) ^ 2) / (32 * t)) :=
      by ring
    linarith only [hstep, hmul, hw0BdS_bd, hcimS_bd]
  have he4_bd : (10 / t) * |z.im| ≤ (e4 : ℝ) / (signS : ℝ) := by
    have hgt := natDiv_real_gt (10240 * (w0BdS + cimS)) htNum_pos
    have hrat : ((10240 * (w0BdS + cimS) : ℕ) : ℝ) / (tNum : ℝ) / (signS : ℝ) =
        (10 / t) * (((w0BdS : ℝ) + (cimS : ℝ)) / (signS : ℝ)) := by
      push_cast; simp only [t]; field_simp [htNum_ne, hS.ne']; ring
    have h1 := mul_le_mul_of_nonneg_left him_bd (by positivity : 0 ≤ 10 / t)
    have h2 : ((10240 * (w0BdS + cimS) : ℕ) : ℝ) / (tNum : ℝ) < (e4 : ℝ) := by
      have : (e4 : ℝ) = (((10240 * (w0BdS + cimS)) / tNum : ℕ) : ℝ) + 1 := by
        simp only [e4, Nat.cast_add, Nat.cast_one]
      linarith only [hgt, this]
    have h3 := div_lt_div_of_pos_right h2 hS
    linarith only [h1, h3, hrat]
  have hre_tot : |((rp : ℝ) - (rn : ℝ)) / (signS : ℝ) ^ 2 - z.re| ≤
      (((roundS + cimS : ℕ) : ℝ) - 1) / (signS : ℝ) := by
    have h1 := abs_le.mp hz0_err
    have h2 := abs_le.mp hre_diff
    have hrew : ((roundS : ℝ) - 1) / (signS : ℝ) + (cimS : ℝ) / (signS : ℝ) =
        (((roundS + cimS : ℕ) : ℝ) - 1) / (signS : ℝ) := by
      rw [Nat.cast_add (m := roundS) (n := cimS)]; ring
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hrew]
  exact rat_finalize hA_lo hA_hi htA hNLo htNum_pos hbase.2 he4_bd hre_tot hchk

/-- Soundness of `checkRat1`: certifies the strict sign of `hardyZ (tNum / 1024)`. -/
theorem checkRat1_sound {tNum A N : ℕ} {wantPos : Bool}
    (h : checkRat1 tNum A N wantPos = true) :
    if wantPos then 0 < hardyZ ((tNum : ℝ) / 1024) else hardyZ ((tNum : ℝ) / 1024) < 0 := by
  have hvalid : validRatParams tNum A N = true := by
    by_contra hfv
    have hf : validRatParams tNum A N = false := Bool.eq_false_iff.mpr hfv
    simp only [checkRat1, hf, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at h
  obtain ⟨m, hm3, hm8, hAm, htLo, htHi, hNLo, hNHi⟩ := validRatParams_unpack hvalid
  have htNum_ge : 180 * 1024 ≤ tNum := rat_tNum_ge180 hm3 hAm htLo
  have htNum_pos : 0 < tNum := by omega
  have htNum_ne : (tNum : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htNum_pos.ne'
  have hm_eq : A / 2 = m := by omega
  set f1 : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ := fun _ k2 lk isk ↦
    rat1Step tNum A m (thetaShiftNat tNum) k2 lk isk
  set res := treeFold4 N f1 masterTree
  have hbody : checkRat1Body tNum A N res.1 res.2.1 res.2.2.1 res.2.2.2 wantPos = true := by
    unfold checkRat1 at h
    simpa only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hm_eq] using h
  have hchk := checkRat1Body_spec hbody
  dsimp only at hchk
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS_def]
  have hS2 : (0 : ℝ) < (signS : ℝ) ^ 2 := sq_pos_of_pos hS
  set t : ℝ := (tNum : ℝ) / 1024
  have hA_lo : (6 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 6 ≤ A)
  have hA_hi : (A : ℝ) ≤ 16 := by exact_mod_cast (by omega : A ≤ 16)
  have htA : 30 * (A : ℝ) ≤ t := by
    have : ((30 * A * 1024 : ℕ) : ℝ) ≤ (tNum : ℝ) := by exact_mod_cast htLo
    push_cast at this; simp only [t]; linarith
  have ht_pos : 0 < t := by linarith
  have hth_bd := abs_thetaShiftNat_sub_thetaMain
    (le_trans (by norm_num) htNum_ge : 13 * 1024 ≤ tNum) htHi
  have hth_le : thetaShiftNat tNum ≤ 10 ^ 6 * signSL :=
    hth_bd.2.trans (by norm_num [signSL_def])
  have hbase := ratAnalyticErrBase_sound hm3 hm8 hAm htLo htHi hNLo hNHi
  dsimp only at hbase
  set errBase := (ratAnalyticErrBase tNum A N).1
  set sqrtNHi := (ratAnalyticErrBase tNum A N).2
  have hfold := treeFold4_masterTree hNHi f1
  set rp := res.1
  set rn := res.2.1
  set ip := res.2.2.1
  set in_ := res.2.2.2
  set magIm := if in_ ≤ ip then (ip - in_) / signS else (in_ - ip) / signS
  set roundZ := 4 * N + 4 * sqrtNHi + 10
  set e4 := (10240 * (magIm + roundZ)) / tNum + 1
  set z := Complex.exp (I * (thetaMain t : ℂ)) * ratSum1 t (A : ℝ) N
  have hreim := ratSum1_re_im_eq t (A : ℝ) N
  dsimp only at hreim
  have hsum_inv := sum_inv_sqrt_le_two_sqrt N
  have hre_im_err : |((rp : ℝ) - (rn : ℝ)) / (signS : ℝ) ^ 2 - z.re| ≤
        ((roundZ : ℝ) - 1) / (signS : ℝ) ∧
      |((ip : ℝ) - (in_ : ℝ)) / (signS : ℝ) ^ 2 - z.im| ≤
        ((roundZ : ℝ) - 1) / (signS : ℝ) := by
    have hper : ∀ n ∈ Finset.range N,
        let r := f1 (n + 1) ((n + 1) * (n + 1)) (logRatNat (n + 1) 1)
          (isqrtBits 27 (signS * signS / (n + 1)))
        let k : ℝ := (n : ℝ) + 1
        let w0R := ratWeight0 (A : ℝ) (Real.log (Real.sqrt (t / (2 * π)) / k))
        let cimR := (ratWeight1 (A : ℝ) (Real.log (Real.sqrt (t / (2 * π)) / k)) -
          ratWeight2 (A : ℝ) (Real.log (Real.sqrt (t / (2 * π)) / k))) / (4 * t)
        let φ := thetaMain t - t * Real.log k
        |((r.1 : ℝ) - (r.2.1 : ℝ)) / (signS : ℝ) ^ 2 -
            k ^ (-(1 / 2 : ℝ)) * (w0R * Real.cos φ - cimR * Real.sin φ)| ≤
            (4 + 127 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) ∧
          |((r.2.2.1 : ℝ) - (r.2.2.2 : ℝ)) / (signS : ℝ) ^ 2 -
            k ^ (-(1 / 2 : ℝ)) * (w0R * Real.sin φ + cimR * Real.cos φ)| ≤
            (4 + 127 * k ^ (-(1 / 2 : ℝ))) / (signS : ℝ) := by
      intro n hn
      have hnN : n < N := Finset.mem_range.mp hn
      have hlk := abs_logRatNat_sub_log (p := n + 1) (q := 1) (by norm_num) (by omega) (by omega)
      simp only [Nat.cast_one, div_one, Nat.cast_add] at hlk
      have hisk := isqrt_inv_sqrt_bounds (k := n + 1) (by omega)
      simp only [Nat.cast_add, Nat.cast_one] at hisk
      exact rat1_term_err hm3 hm8 hAm htLo htHi (by omega) hth_le hth_bd.1 hlk hisk.1 hisk.2
    have hsum_bd : ∑ n ∈ Finset.range N, (4 + 127 * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) / (signS : ℝ) ≤
        ((roundZ : ℝ) - 1) / (signS : ℝ) := by
      have h1 : ∑ n ∈ Finset.range N, (4 + 127 * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) / (signS : ℝ) =
          (4 * (N : ℝ) + 127 * ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) /
            (signS : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, ← Finset.mul_sum]; ring
      rw [h1]
      refine div_le_div_of_nonneg_right ?_ hS.le
      simp only [roundZ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linarith [hbase.1]
    constructor
    · have hrp_eq : ((rp : ℝ) - (rn : ℝ)) / (signS : ℝ) ^ 2 =
          ∑ n ∈ Finset.range N,
            (((f1 (n + 1) ((n + 1) * (n + 1)) (logRatNat (n + 1) 1)
                (isqrtBits 27 (signS * signS / (n + 1)))).1 : ℝ) -
             ((f1 (n + 1) ((n + 1) * (n + 1)) (logRatNat (n + 1) 1)
                (isqrtBits 27 (signS * signS / (n + 1)))).2.1 : ℝ)) / (signS : ℝ) ^ 2 := by
        simp only [rp, rn, res, hfold, Nat.cast_sum]
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
      rw [hrp_eq, hreim.1, ← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun n hn ↦ (hper n hn).1).trans hsum_bd)
    · have hip_eq : ((ip : ℝ) - (in_ : ℝ)) / (signS : ℝ) ^ 2 =
          ∑ n ∈ Finset.range N,
            (((f1 (n + 1) ((n + 1) * (n + 1)) (logRatNat (n + 1) 1)
                (isqrtBits 27 (signS * signS / (n + 1)))).2.2.1 : ℝ) -
             ((f1 (n + 1) ((n + 1) * (n + 1)) (logRatNat (n + 1) 1)
                (isqrtBits 27 (signS * signS / (n + 1)))).2.2.2 : ℝ)) / (signS : ℝ) ^ 2 := by
        simp only [ip, in_, res, hfold, Nat.cast_sum]
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
      rw [hip_eq, hreim.2, ← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun n hn ↦ (hper n hn).2).trans hsum_bd)
  have hzim_abs : |z.im| ≤ ((magIm : ℝ) + (roundZ : ℝ)) / (signS : ℝ) := by
    have hip_lt : |((ip : ℝ) - (in_ : ℝ)) / (signS : ℝ) ^ 2| < ((magIm : ℝ) + 1) / (signS : ℝ) := by
      by_cases hle : in_ ≤ ip
      · have hmag : magIm = (ip - in_) / signS := by simp only [magIm, hle, ↓reduceIte]
        have hgt := natDiv_real_gt (ip - in_) (b := signS) (by norm_num [signS_def])
        rw [Nat.cast_sub hle] at hgt
        have h1 : ((ip : ℝ) - (in_ : ℝ)) / (signS : ℝ) ^ 2 < ((magIm : ℝ) + 1) / (signS : ℝ) := by
          have h := div_lt_div_of_pos_right (show ((ip : ℝ) - (in_ : ℝ)) / (signS : ℝ) <
            (magIm : ℝ) + 1 by rw [hmag]; linarith) hS
          rwa [div_div, ← sq] at h
        have hnn : (0 : ℝ) ≤ ((ip : ℝ) - (in_ : ℝ)) / (signS : ℝ) ^ 2 := by
          have : (in_ : ℝ) ≤ (ip : ℝ) := by exact_mod_cast hle
          exact div_nonneg (by linarith) hS2.le
        rwa [abs_of_nonneg hnn]
      · have hmag : magIm = (in_ - ip) / signS := by simp only [magIm, hle, ↓reduceIte]
        have hlt : ip ≤ in_ := by omega
        have hgt := natDiv_real_gt (in_ - ip) (b := signS) (by norm_num [signS_def])
        rw [Nat.cast_sub hlt] at hgt
        have h1 : ((in_ : ℝ) - (ip : ℝ)) / (signS : ℝ) ^ 2 < ((magIm : ℝ) + 1) / (signS : ℝ) := by
          have h := div_lt_div_of_pos_right (show ((in_ : ℝ) - (ip : ℝ)) / (signS : ℝ) <
            (magIm : ℝ) + 1 by rw [hmag]; linarith) hS
          rwa [div_div, ← sq] at h
        have hnp : ((ip : ℝ) - (in_ : ℝ)) / (signS : ℝ) ^ 2 ≤ 0 := by
          have : (ip : ℝ) ≤ (in_ : ℝ) := by exact_mod_cast hlt
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) hS2.le
        rw [abs_of_nonpos hnp, ← neg_div, neg_sub]; exact h1
    have h1 := abs_le.mp hip_lt.le; have h2 := abs_le.mp hre_im_err.2
    have hrew : ((magIm : ℝ) + 1) / (signS : ℝ) + ((roundZ : ℝ) - 1) / (signS : ℝ) =
        ((magIm : ℝ) + (roundZ : ℝ)) / (signS : ℝ) := by ring
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hrew]
  have he4_bd : (10 / t) * |z.im| ≤ (e4 : ℝ) / (signS : ℝ) := by
    have hgt := natDiv_real_gt (10240 * (magIm + roundZ)) htNum_pos
    have hrat : ((10240 * (magIm + roundZ) : ℕ) : ℝ) / (tNum : ℝ) / (signS : ℝ) =
        (10 / t) * (((magIm : ℝ) + (roundZ : ℝ)) / (signS : ℝ)) := by
      push_cast; simp only [t]; field_simp [htNum_ne, hS.ne']; ring
    have h1 := mul_le_mul_of_nonneg_left hzim_abs (by positivity : 0 ≤ 10 / t)
    have h2 : ((10240 * (magIm + roundZ) : ℕ) : ℝ) / (tNum : ℝ) < (e4 : ℝ) := by
      have : (e4 : ℝ) = (((10240 * (magIm + roundZ)) / tNum : ℕ) : ℝ) + 1 := by
        simp only [e4, Nat.cast_add, Nat.cast_one]
      linarith only [hgt, this]
    have h3 := div_lt_div_of_pos_right h2 hS
    linarith only [h1, h3, hrat]
  exact rat_finalize hA_lo hA_hi htA hNLo htNum_pos hbase.2 he4_bd hre_im_err.1 hchk

/-- Soundness of the unified certificate dispatcher `checkCert`. -/
theorem checkCert_sound {method tNum A N : ℕ} {wantPos : Bool}
    (h : checkCert method tNum A N wantPos = true) :
    if wantPos then 0 < hardyZ ((tNum : ℝ) / 1024) else hardyZ ((tNum : ℝ) / 1024) < 0 := by
  simp only [checkCert] at h
  split_ifs at h with h0 h1 h2
  · exact checkEM4_sound h
  · exact checkRat0_sound h
  · exact checkRat1_sound h


/-! ### 4. Intermediate value theorem bridge for `CertTree` -/

private lemma exists_hardyZ_zero_between {a b : ℝ} {sa sb : Bool} (hab : a < b)
    (hs : sa != sb)
    (ha : if sa then 0 < hardyZ a else hardyZ a < 0)
    (hb : if sb then 0 < hardyZ b else hardyZ b < 0) :
    ∃ t : ℝ, a < t ∧ t < b ∧ hardyZ t = 0 := by
  have hcont : ContinuousOn hardyZ (Set.Icc a b) := continuous_hardyZ.continuousOn
  cases sa <;> cases sb <;>
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hs ha hb
  · have hmem : (0 : ℝ) ∈ Set.Icc (hardyZ a) (hardyZ b) := ⟨ha.le, hb.le⟩
    obtain ⟨t, ht, hZt⟩ := intermediate_value_Icc hab.le hcont hmem
    have hta : a < t := lt_of_le_of_ne ht.1 fun h ↦ by subst h; linarith
    have htb : t < b := lt_of_le_of_ne ht.2 fun h ↦ by subst h; linarith
    exact ⟨t, hta, htb, hZt⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (hardyZ b) (hardyZ a) := ⟨hb.le, ha.le⟩
    obtain ⟨t, ht, hZt⟩ := intermediate_value_Icc' hab.le hcont hmem
    have hta : a < t := lt_of_le_of_ne ht.1 fun h ↦ by subst h; linarith
    have htb : t < b := lt_of_le_of_ne ht.2 fun h ↦ by subst h; linarith
    exact ⟨t, hta, htb, hZt⟩

/-- Stitch two adjacent certified zero blocks with strictly separated endpoints and opposite
boundary signs, gaining one additional IVT zero in the gap. -/
theorem stitch_cert_zeros {loL hiL loR hiR cL cR : ℕ} {sLoL sHiL sLoR sHiR : Bool}
    (hsep : hiL < loR) (hsign : sHiL != sLoR)
    (hL : loL ≤ hiL ∧
      (if sLoL then 0 < hardyZ ((loL : ℝ) / 1024) else hardyZ ((loL : ℝ) / 1024) < 0) ∧
      (if sHiL then 0 < hardyZ ((hiL : ℝ) / 1024) else hardyZ ((hiL : ℝ) / 1024) < 0) ∧
      ∃ ZL : Finset ℝ, ZL.card = cL ∧
        ∀ t ∈ ZL, (loL : ℝ) / 1024 < t ∧ t < (hiL : ℝ) / 1024 ∧ hardyZ t = 0)
    (hR : loR ≤ hiR ∧
      (if sLoR then 0 < hardyZ ((loR : ℝ) / 1024) else hardyZ ((loR : ℝ) / 1024) < 0) ∧
      (if sHiR then 0 < hardyZ ((hiR : ℝ) / 1024) else hardyZ ((hiR : ℝ) / 1024) < 0) ∧
      ∃ ZR : Finset ℝ, ZR.card = cR ∧
        ∀ t ∈ ZR, (loR : ℝ) / 1024 < t ∧ t < (hiR : ℝ) / 1024 ∧ hardyZ t = 0) :
    loL ≤ hiR ∧
      (if sLoL then 0 < hardyZ ((loL : ℝ) / 1024) else hardyZ ((loL : ℝ) / 1024) < 0) ∧
      (if sHiR then 0 < hardyZ ((hiR : ℝ) / 1024) else hardyZ ((hiR : ℝ) / 1024) < 0) ∧
      ∃ Z : Finset ℝ, Z.card = cL + cR + 1 ∧
        ∀ t ∈ Z, (loL : ℝ) / 1024 < t ∧ t < (hiR : ℝ) / 1024 ∧ hardyZ t = 0 := by
  obtain ⟨hleL, hsLoL, hsHiL, ZL, hcardL, hmemL⟩ := hL
  obtain ⟨hleR, hsLoR, hsHiR, ZR, hcardR, hmemR⟩ := hR
  have hsepR : (hiL : ℝ) / 1024 < (loR : ℝ) / 1024 := by
    have : (hiL : ℝ) < (loR : ℝ) := by exact_mod_cast hsep
    linarith
  have hloL_le : (loL : ℝ) / 1024 ≤ (hiL : ℝ) / 1024 := by
    have : (loL : ℝ) ≤ (hiL : ℝ) := by exact_mod_cast hleL
    linarith
  have hloR_le : (loR : ℝ) / 1024 ≤ (hiR : ℝ) / 1024 := by
    have : (loR : ℝ) ≤ (hiR : ℝ) := by exact_mod_cast hleR
    linarith
  obtain ⟨zm, hzmL, hzmR, hzm0⟩ := exists_hardyZ_zero_between hsepR hsign hsHiL hsLoR
  have hdisj : Disjoint ZL ZR := Finset.disjoint_left.mpr fun t htL htR ↦ by
    have h1 := (hmemL t htL).2.1
    have h2 := (hmemR t htR).1
    linarith
  have hzm_not : zm ∉ ZL ∪ ZR := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hL' | hR'
    · linarith [(hmemL zm hL').2.1]
    · linarith [(hmemR zm hR').1]
  refine ⟨by omega, hsLoL, hsHiR, insert zm (ZL ∪ ZR), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hzm_not, Finset.card_union_of_disjoint hdisj, hcardL, hcardR]
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | hLR
    · exact ⟨by linarith, by linarith, hzm0⟩
    · rcases Finset.mem_union.mp hLR with hL' | hR'
      · obtain ⟨h1, h2, h3⟩ := hmemL t hL'
        exact ⟨h1, by linarith, h3⟩
      · obtain ⟨h1, h2, h3⟩ := hmemR t hR'
        exact ⟨by linarith, h2, h3⟩

/-- Soundness of `checkCertTree`: a verified `CertTree` yields an explicit `Finset ℝ` of `cnt`
distinct critical-line zeros of `hardyZ` strictly inside `(loT / 1024, hiT / 1024)`. -/
theorem certTree_zeros : ∀ (T : CertTree) {loT hiT cnt : ℕ} {sLo sHi : Bool},
    checkCertTree T = some (loT, sLo, hiT, sHi, cnt) →
    loT ≤ hiT ∧
      (if sLo then 0 < hardyZ ((loT : ℝ) / 1024) else hardyZ ((loT : ℝ) / 1024) < 0) ∧
      (if sHi then 0 < hardyZ ((hiT : ℝ) / 1024) else hardyZ ((hiT : ℝ) / 1024) < 0) ∧
      ∃ Z : Finset ℝ, Z.card = cnt ∧
        ∀ t ∈ Z, (loT : ℝ) / 1024 < t ∧ t < (hiT : ℝ) / 1024 ∧ hardyZ t = 0
  | .leaf method tNum A N wantPos, loT, hiT, cnt, sLo, sHi, h => by
    simp only [checkCertTree] at h
    split_ifs at h with hc
    injection h with htu
    have h1 : tNum = loT := by cases htu; rfl
    have h2 : wantPos = sLo := by cases htu; rfl
    have h3 : tNum = hiT := by cases htu; rfl
    have h4 : wantPos = sHi := by cases htu; rfl
    have h5 : 0 = cnt := by cases htu; rfl
    subst h1; subst h2; subst h3; subst h4; subst h5
    have hs := checkCert_sound hc
    exact ⟨le_rfl, hs, hs, ∅, rfl, fun _ ht ↦ (Finset.notMem_empty _ ht).elim⟩
  | .node l r, loT, hiT, cnt, sLo, sHi, h => by
    simp only [checkCertTree] at h
    cases hl : checkCertTree l with
    | none => simp [hl] at h
    | some pL =>
      rcases pL with ⟨loL, sLoL, hiL, sHiL, cL⟩
      cases hr : checkCertTree r with
      | none => simp [hl, hr] at h
      | some pR =>
        rcases pR with ⟨loR, sLoR, hiR, sHiR, cR⟩
        simp only [hl, hr] at h
        split_ifs at h with hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        injection h with htu
        have h1 : loL = loT := by cases htu; rfl
        have h2 : sLoL = sLo := by cases htu; rfl
        have h3 : hiR = hiT := by cases htu; rfl
        have h4 : sHiR = sHi := by cases htu; rfl
        have h5 : cL + cR + 1 = cnt := by cases htu; rfl
        subst h1; subst h2; subst h3; subst h4; subst h5
        exact stitch_cert_zeros hcond.1 hcond.2 (certTree_zeros l hl) (certTree_zeros r hr)

end ExplicitPrimeAbundancy
