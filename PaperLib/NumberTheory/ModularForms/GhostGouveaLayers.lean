/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.GhostRankCompanion

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.Analysis.Convex.Sequence.Basic

/-!
# Horizontal Layer Decomposition and Carry Bounds for Unramified Ghost Slopes

This module develops the threshold arithmetic (`ghostUnramifiedKmax`, `ghostIwahoriKmin`),
factorial `p`-adic valuation weights (`ghostPadicFactorialVal`, `ghostIntervalWeight`), secant
convexity reduction, horizontal layer decomposition, and carry-cancellation per-layer bounds
used to prove the sharpened Gouvêa bound for Bergdall–Pollack ghost series unconditionally under
standard Lean axioms.

## Main definitions

* `PaperLib.ModularForm.GhostSeries.ghostUnramifiedKmax`: largest `k_•` threshold separating
  `d_ur(k_•) ≤ t` from `d_ur(k_•) ≥ t + 1`.
* `PaperLib.ModularForm.GhostSeries.ghostIwahoriKmin`: smallest `k' : ℕ` satisfying
  `t < d_iw(k') - d_ur(k')`.
* `PaperLib.ModularForm.GhostSeries.ghostPadicFactorialVal`: sum of `p`-adic valuations
  `∑_{x = 1}^n v_p(x) = v_p(n!)`.
* `PaperLib.ModularForm.GhostSeries.ghostIntervalWeight`: integer interval weight
  `(B - A + 1) + (v_p(B.toNat!) - v_p((A - 1).toNat!))` for `A ≤ B` (and `0` otherwise), equalling
  `∑_{x = A}^B (1 + v_p(x))` whenever `1 ≤ A ≤ B`.

## Main results

* `PaperLib.ModularForm.GhostSeries.ghostSharpBound_eq_int`: integer expression for the sharpened
  Gouvêa slope threshold in terms of `ghostUnramifiedKmax`.
* `PaperLib.ModularForm.GhostSeries.ghostSharpBound_le_gouvea`: comparison between the sharpened
  unramified slope threshold and Gouvêa's classical integer bound
  `⌊(k - 1 - min(a + 1, p - 2 - a)) / (p + 1)⌋`.
* `PaperLib.ModularForm.GhostSeries.ghostUnitSlope_le_of_secant`: secant convexity reduction for
  unit slopes of `TauCeti.lowerConvexEnvelope`.
* `PaperLib.ModularForm.GhostSeries.padicNormAddVal_eval_ghostCoeffPoly_eq_sum`: exact evaluation
  of `v_p(g_n(w_k))` as a weighted multiplicity sum for `n ≤ d_k^ur`.
* `PaperLib.ModularForm.GhostSeries.ghostVal_sub_eq_sum_layers`: horizontal layer decomposition
  of `v_p(g_N(w_k)) - v_p(g_j(w_k))` as a difference of `ghostIntervalWeight` terms.
* `PaperLib.ModularForm.GhostSeries.ghostLayerDecomp_subcase23_le`: carry-cancellation per-layer
  upper bound when the negative layer lower endpoint agrees with the midpoint shift.

## References

* R. Liu, N. X. Truong, L. Xiao, and B. Zhao, "A local analogue of the ghost conjecture of
  Bergdall–Pollack", *Peking Math. J.* **7** (2024), 247–344, Proposition 4.28.
-/

public section

open ModularForm.GhostSeries Filter Polynomial Topology
open scoped BigOperators

namespace PaperLib.ModularForm.GhostSeries

/-! ### 1. Basic integer arithmetic on `deltaShift`, `urShift1`, `urShift2`, and `kmax` -/

/-- Bounds `0 ≤ deltaShift p a s ≤ 1` for `7 ≤ p` and `s < p - 1`. -/
theorem ghostDeltaShift_bounds {p a s : ℕ} (hp : 7 ≤ p) (hs : s < p - 1) :
    0 ≤ deltaShift p a s ∧ deltaShift p a s ≤ 1 := by
  have hp2 : 2 < p := by omega
  have hu_lt : modSubOne p ((a : ℤ) + (s : ℤ)) < p - 1 := modSubOne_lt hp2 _
  refine ⟨by rw [deltaShift_eq]; exact Int.ediv_nonneg (by positivity) (by omega), ?_⟩
  rw [deltaShift_eq]
  have hlt2 : ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) / ((p : ℤ) - 1) < 2 :=
    Int.ediv_lt_of_lt_mul (by omega) (by omega)
  omega

/-- Ordering and gap inequalities for `urShift1 p a s` and `urShift2 p a s`. -/
theorem ghostUrShift_relations {p a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) :
    deltaShift p a s ≤ urShift1 p a s ∧
    urShift1 p a s ≤ (p : ℤ) - 2 ∧
    urShift1 p a s + 3 ≤ urShift2 p a s ∧
    urShift2 p a s ≤ urShift1 p a s + (p : ℤ) - 2 ∧
    urShift2 p a s ≤ (p : ℤ) + deltaShift p a s := by
  have ⟨hd0, hd1⟩ := ghostDeltaShift_bounds (a := a) hp hs
  by_cases has : a + s < p - 1
  · have hu : modSubOne p ((a : ℤ) + (s : ℤ)) = a + s := by
      rw [show (a : ℤ) + (s : ℤ) = ((a + s : ℕ) : ℤ) by omega]
      exact modSubOne_natCast_of_lt has
    have hd_iff : deltaShift p a s = 1 → p - 1 ≤ a + 2 * s := by
      intro h1; by_contra hlt
      rw [deltaShift_eq, hu] at h1
      have h0 : ((s : ℤ) + ((a + s : ℕ) : ℤ)) / ((p : ℤ) - 1) = 0 :=
        Int.ediv_eq_zero_of_lt (by omega) (by omega)
      omega
    rw [urShift1_eq, urShift2_eq, ite_eq_left_iff.mpr (fun h ↦ absurd has h),
      ite_eq_left_iff.mpr (fun h ↦ absurd has h)]
    by_cases h1 : deltaShift p a s = 1
    · have := hd_iff h1; omega
    · omega
  · have hu : modSubOne p ((a : ℤ) + (s : ℤ)) = a + s + 1 - p := by
      rw [modSubOne_eq]
      have hsum : (a : ℤ) + (s : ℤ) = ((a + s + 1 - p : ℕ) : ℤ) + 1 * ((p : ℤ) - 1) := by omega
      rw [hsum, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by omega)]
      omega
    rw [urShift1_eq, urShift2_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h has),
      ite_eq_right_iff.mpr (fun h ↦ absurd h has), hu]
    omega

/-- Largest `k_•` threshold separating `d_ur(k_•) ≤ t` from `d_ur(k_•) ≥ t + 1`. -/
def ghostUnramifiedKmax (p a s : ℕ) (t : ℤ) : ℤ :=
  if t % 2 = 0 then ((p : ℤ) + 1) / 2 * t + urShift1 p a s - 1
  else ((p : ℤ) + 1) / 2 * (t - 1) + urShift2 p a s - 1

/-- Evaluation of `ghostUnramifiedKmax` at even integers `t`. -/
theorem ghostUnramifiedKmax_even {p a s : ℕ} {t : ℤ} (ht : t % 2 = 0) :
    ghostUnramifiedKmax p a s t = ((p : ℤ) + 1) / 2 * t + urShift1 p a s - 1 := by
  unfold ghostUnramifiedKmax; exact ite_eq_left_iff.mpr (fun h ↦ absurd ht h)

/-- Evaluation of `ghostUnramifiedKmax` at odd integers `t`. -/
theorem ghostUnramifiedKmax_odd {p a s : ℕ} {t : ℤ} (ht : t % 2 ≠ 0) :
    ghostUnramifiedKmax p a s t = ((p : ℤ) + 1) / 2 * (t - 1) + urShift2 p a s - 1 := by
  unfold ghostUnramifiedKmax; exact ite_eq_right_iff.mpr (fun h ↦ absurd h ht)

private lemma prime_odd_of_seven_le {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) : p % 2 = 1 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hodd
  · omega
  · exact hodd

private lemma two_mul_half_p_add_one {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    2 * (((p : ℤ) + 1) / 2) = (p : ℤ) + 1 := by
  have := prime_odd_of_seven_le hp; omega

/-- Periodicity of `ghostUnramifiedKmax` under shifting the index by `2`. -/
theorem ghostUnramifiedKmax_add_two {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (t : ℤ) :
    ghostUnramifiedKmax p a s (t + 2) = ghostUnramifiedKmax p a s t + ((p : ℤ) + 1) := by
  have h2 := two_mul_half_p_add_one hp
  unfold ghostUnramifiedKmax; rw [show (t + 2) % 2 = t % 2 by omega]; split_ifs <;> linarith

/-- Difference of `ghostUnramifiedKmax` across an even step `2 * c`. -/
theorem ghostUnramifiedKmax_sub_two_mul {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (t : ℤ) (c : ℕ) :
    ghostUnramifiedKmax p a s t - ghostUnramifiedKmax p a s (t - 2 * (c : ℤ)) =
      ((p : ℤ) + 1) * (c : ℤ) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hstep := ghostUnramifiedKmax_add_two (p := p) (a := a) (s := s) hp
      (t - 2 * ((c + 1 : ℕ) : ℤ))
    rw [show t - 2 * ((c + 1 : ℕ) : ℤ) + 2 = t - 2 * (c : ℤ) by push_cast; ring] at hstep
    push_cast at hstep ⊢; linarith

/-- Single-step lower and upper bounds `3 ≤ kmax(t + 1) - kmax(t) ≤ p - 2`. -/
theorem ghostUnramifiedKmax_step_bounds {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (t : ℤ) :
    3 ≤ ghostUnramifiedKmax p a s (t + 1) - ghostUnramifiedKmax p a s t ∧
      ghostUnramifiedKmax p a s (t + 1) - ghostUnramifiedKmax p a s t ≤ (p : ℤ) - 2 := by
  have h2 := two_mul_half_p_add_one hp
  have ⟨_, _, h12, h12u, _⟩ := ghostUrShift_relations hp ha1 ha2 hs
  by_cases ht : t % 2 = 0
  · rw [ghostUnramifiedKmax_even ht, ghostUnramifiedKmax_odd (by omega)]; constructor <;> linarith
  · rw [ghostUnramifiedKmax_odd ht, ghostUnramifiedKmax_even (by omega)]; constructor <;> linarith

/-- Linear lower bound `3 * d ≤ kmax(t) - kmax(t - d)`. -/
theorem ghostUnramifiedKmax_sub_ge_three_mul {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (t : ℤ) (d : ℕ) :
    3 * (d : ℤ) ≤ ghostUnramifiedKmax p a s t - ghostUnramifiedKmax p a s (t - (d : ℤ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := (ghostUnramifiedKmax_step_bounds hp ha1 ha2 hs (t - ((d + 1 : ℕ) : ℤ))).1
    rw [show t - ((d + 1 : ℕ) : ℤ) + 1 = t - (d : ℤ) by push_cast; ring] at hstep
    push_cast at hstep ⊢; linarith

/-- Strict monotonicity of `ghostUnramifiedKmax p a s`. -/
theorem ghostUnramifiedKmax_strictMono {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {t₁ t₂ : ℤ} (h : t₁ < t₂) :
    ghostUnramifiedKmax p a s t₁ < ghostUnramifiedKmax p a s t₂ := by
  have hsub := ghostUnramifiedKmax_sub_ge_three_mul hp ha1 ha2 hs t₂ (t₂ - t₁).toNat
  rw [show t₂ - ((t₂ - t₁).toNat : ℤ) = t₁ by omega] at hsub
  omega

/-- Integer-extended unramified classical rank function `d_ur(z)` for `z : ℤ`. -/
private def durInt (p a s : ℕ) (z : ℤ) : ℤ :=
  (z - urShift1 p a s) / ((p : ℤ) + 1) + (z - urShift2 p a s) / ((p : ℤ) + 1) + 2

private lemma durInt_ofNat (p a s k : ℕ) :
    durInt p a s (k : ℤ) = unramifiedClassicalRank p a s k := by
  rw [durInt, unramifiedClassicalRank_eq]

private lemma durInt_mono {p a s : ℕ} {x y : ℤ} (hxy : x ≤ y) :
    durInt p a s x ≤ durInt p a s y := by
  unfold durInt
  have h1 := Int.ediv_le_ediv (by omega : (0 : ℤ) < (p : ℤ) + 1)
    (by omega : x - urShift1 p a s ≤ y - urShift1 p a s)
  have h2 := Int.ediv_le_ediv (by omega : (0 : ℤ) < (p : ℤ) + 1)
    (by omega : x - urShift2 p a s ≤ y - urShift2 p a s)
  omega

private lemma durInt_add_mul {p a s : ℕ} (z q : ℤ) :
    durInt p a s (z + q * ((p : ℤ) + 1)) = durInt p a s z + 2 * q := by
  unfold durInt
  have hq : (p : ℤ) + 1 ≠ 0 := by omega
  rw [show z + q * ((p : ℤ) + 1) - urShift1 p a s = (z - urShift1 p a s) + q * ((p : ℤ) + 1)
        by ring,
    show z + q * ((p : ℤ) + 1) - urShift2 p a s = (z - urShift2 p a s) + q * ((p : ℤ) + 1)
        by ring,
    Int.add_mul_ediv_right _ _ hq, Int.add_mul_ediv_right _ _ hq]
  ring

private lemma durInt_succ_le {p a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (z : ℤ) :
    durInt p a s (z + 1) ≤ durInt p a s z + 1 := by
  have ⟨_, _, h12, h12u, _⟩ := ghostUrShift_relations hp ha1 ha2 hs
  set M : ℤ := (p : ℤ) + 1
  have hM : 0 < M := by dsimp [M]; omega
  have hstep : ∀ u : ℤ, (u + 1) / M ≤ u / M + 1 ∧ ((u + 1) / M = u / M + 1 → (u + 1) % M = 0) := by
    intro u
    have := Int.emod_def u M
    have := Int.emod_def (u + 1) M
    have := Int.emod_nonneg u (by omega : M ≠ 0)
    have := Int.emod_lt_of_pos u hM
    have := Int.emod_nonneg (u + 1) (by omega : M ≠ 0)
    have := Int.emod_lt_of_pos (u + 1) hM
    exact ⟨by nlinarith, fun heq ↦ by nlinarith⟩
  obtain ⟨ha_le, ha_eq⟩ := hstep (z - urShift1 p a s)
  obtain ⟨hb_le, hb_eq⟩ := hstep (z - urShift2 p a s)
  unfold durInt
  change (z + 1 - urShift1 p a s) / M + (z + 1 - urShift2 p a s) / M + 2 ≤
    (z - urShift1 p a s) / M + (z - urShift2 p a s) / M + 2 + 1
  rw [show z + 1 - urShift1 p a s = z - urShift1 p a s + 1 by ring,
    show z + 1 - urShift2 p a s = z - urShift2 p a s + 1 by ring]
  by_contra hgt
  have hm1 := ha_eq (by omega)
  have hm2 := hb_eq (by omega)
  have hdiff : M ∣ (urShift2 p a s - urShift1 p a s) := by
    rw [show urShift2 p a s - urShift1 p a s =
      (z - urShift1 p a s + 1) - (z - urShift2 p a s + 1) by ring]
    exact dvd_sub (Int.dvd_of_emod_eq_zero hm1) (Int.dvd_of_emod_eq_zero hm2)
  obtain ⟨c, hc⟩ := hdiff
  rcases (by omega : c = 0 ∨ 1 ≤ c ∨ c ≤ -1) with rfl | hc1 | hc1 <;> nlinarith

private lemma durInt_le_iff_le_ghostUnramifiedKmax {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (z t : ℤ) :
    durInt p a s z ≤ t ↔ z ≤ ghostUnramifiedKmax p a s t := by
  have h2 := two_mul_half_p_add_one hp
  have ⟨_, _, h12, h12u, _⟩ := ghostUrShift_relations hp ha1 ha2 hs
  set M : ℤ := (p : ℤ) + 1
  have hM : 0 < M := by dsimp [M]; omega
  set q₁ : ℤ := (z - urShift1 p a s) / M
  set q₂ : ℤ := (z - urShift2 p a s) / M
  have hmod1 : M * q₁ ≤ z - urShift1 p a s ∧ z - urShift1 p a s < M * (q₁ + 1) := by
    have := Int.emod_def (z - urShift1 p a s) M
    have := Int.emod_nonneg (z - urShift1 p a s) (by omega : M ≠ 0)
    have := Int.emod_lt_of_pos (z - urShift1 p a s) hM
    exact ⟨by nlinarith, by nlinarith⟩
  have hmod2 : M * q₂ ≤ z - urShift2 p a s ∧ z - urShift2 p a s < M * (q₂ + 1) := by
    have := Int.emod_def (z - urShift2 p a s) M
    have := Int.emod_nonneg (z - urShift2 p a s) (by omega : M ≠ 0)
    have := Int.emod_lt_of_pos (z - urShift2 p a s) hM
    exact ⟨by nlinarith, by nlinarith⟩
  have hq_rel : q₂ ≤ q₁ ∧ q₁ ≤ q₂ + 1 :=
    ⟨Int.ediv_le_ediv hM (by omega),
      by have : q₁ < q₂ + 2 := Int.ediv_lt_of_lt_mul hM (by nlinarith); omega⟩
  change q₁ + q₂ + 2 ≤ t ↔ z ≤ ghostUnramifiedKmax p a s t
  by_cases ht : t % 2 = 0
  · obtain ⟨c, rfl⟩ : ∃ c : ℤ, t = 2 * c := ⟨t / 2, by omega⟩
    rw [ghostUnramifiedKmax_even ht,
      show ((p : ℤ) + 1) / 2 * (2 * c) + urShift1 p a s - 1 = M * c + urShift1 p a s - 1 by
        dsimp [M]; linear_combination c * h2]
    constructor
    · intro hle
      have hq1 : q₁ + 1 ≤ c := by omega
      have : M * (q₁ + 1) ≤ M * c := mul_le_mul_of_nonneg_left hq1 hM.le
      omega
    · intro hz; have : q₁ < c := Int.ediv_lt_of_lt_mul hM (by nlinarith); omega
  · obtain ⟨c, rfl⟩ : ∃ c : ℤ, t = 2 * c + 1 := ⟨t / 2, by omega⟩
    rw [ghostUnramifiedKmax_odd ht,
      show ((p : ℤ) + 1) / 2 * (2 * c + 1 - 1) + urShift2 p a s - 1 = M * c + urShift2 p a s - 1 by
        dsimp [M]; linear_combination c * h2]
    constructor
    · intro hle
      have hq2 : q₂ + 1 ≤ c := by omega
      have : M * (q₂ + 1) ≤ M * c := mul_le_mul_of_nonneg_left hq2 hM.le
      omega
    · intro hz; have : q₂ < c := Int.ediv_lt_of_lt_mul hM (by nlinarith); omega

private lemma unramifiedClassicalRank_lt_iff_le_ghostUnramifiedKmax {p a s : ℕ} [Fact p.Prime]
    (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (k : ℕ) (t : ℤ) :
    unramifiedClassicalRank p a s k < t ↔ (k : ℤ) ≤ ghostUnramifiedKmax p a s (t - 1) := by
  rw [← durInt_ofNat]
  have := durInt_le_iff_le_ghostUnramifiedKmax hp ha1 ha2 hs (k : ℤ) (t - 1)
  omega

/-- Strict lower and weak upper bounds `kmax(N - 1) < k ≤ kmax(N)` when `d_ur(k) = N`. -/
theorem ghostUnramifiedKmax_lt_of_rank_eq {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k N : ℕ} (hN : unramifiedClassicalRank p a s k = (N : ℤ)) :
    ghostUnramifiedKmax p a s ((N : ℤ) - 1) < (k : ℤ) ∧
      (k : ℤ) ≤ ghostUnramifiedKmax p a s (N : ℤ) := by
  refine ⟨?_, (durInt_le_iff_le_ghostUnramifiedKmax hp ha1 ha2 hs (k : ℤ) (N : ℤ)).mp
    (by rw [durInt_ofNat, hN])⟩
  by_contra hnot
  have := (durInt_le_iff_le_ghostUnramifiedKmax hp ha1 ha2 hs (k : ℤ) ((N : ℤ) - 1)).mpr (by omega)
  rw [durInt_ofNat, hN] at this; omega

/-! ### 2. Part 2b: Comparison of the sharpened bound with Gouvêa's integer bound -/

/-- Integer formula for the sharpened Gouvêa unramified slope bound via `ghostUnramifiedKmax`. -/
theorem ghostSharpBound_eq_int {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (N : ℕ) (hN : 1 ≤ N) :
    ((p : ℝ) - 1) / 2 * ((N : ℝ) - 1) - (deltaShift p a s : ℝ) +
        gouveaBetaShift p a s (N - 1) =
      ((ghostUnramifiedKmax p a s ((N : ℤ) - 1) -
        (((N : ℤ) - 1) + deltaShift p a s) + 1 : ℤ) : ℝ) := by
  have h2 := two_mul_half_p_add_one hp
  set m : ℕ := N - 1
  have hm_cast : (m : ℤ) = (N : ℤ) - 1 := by dsimp [m]; omega
  have hm_real : (m : ℝ) = (N : ℝ) - 1 := by exact_mod_cast hm_cast
  rw [gouveaBetaShift_eq]
  change ((p : ℝ) - 1) / 2 * ((N : ℝ) - 1) - (deltaShift p a s : ℝ) +
      (if m % 2 = 0 then (urShift1 p a s : ℝ) else (urShift2 p a s : ℝ) - ((p : ℝ) + 1) / 2) = _
  rw [← hm_cast, ← hm_real]
  by_cases hm : m % 2 = 0
  · obtain ⟨c, hc⟩ : ∃ c : ℕ, m = 2 * c := ⟨m / 2, by omega⟩
    have hc_z : (m : ℤ) = 2 * (c : ℤ) := by exact_mod_cast hc
    have hc_r : (m : ℝ) = 2 * (c : ℝ) := by exact_mod_cast hc
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), ghostUnramifiedKmax_even (by omega),
      show ((p : ℤ) + 1) / 2 * (m : ℤ) = ((p : ℤ) + 1) * (c : ℤ) by
        rw [hc_z]; linear_combination (c : ℤ) * h2, hc_z, hc_r]
    push_cast; ring
  · obtain ⟨c, hc⟩ : ∃ c : ℕ, m = 2 * c + 1 := ⟨m / 2, by omega⟩
    have hc_z : (m : ℤ) = 2 * (c : ℤ) + 1 := by exact_mod_cast hc
    have hc_r : (m : ℝ) = 2 * (c : ℝ) + 1 := by exact_mod_cast hc
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), ghostUnramifiedKmax_odd (by omega),
      show ((p : ℤ) + 1) / 2 * ((m : ℤ) - 1) = ((p : ℤ) + 1) * (c : ℤ) by
        rw [hc_z]; linear_combination (c : ℤ) * h2, hc_z, hc_r]
    push_cast; ring

/-- Comparison of the sharpened unramified ghost slope bound with Gouvêa's integer bound. -/
theorem ghostSharpBound_le_gouvea {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet : ℕ)
    (hN_pos : 0 < unramifiedClassicalRank p a s k_bullet) :
    ((p : ℝ) - 1) / 2 * ((unramifiedClassicalRank p a s k_bullet : ℝ) - 1) -
        (deltaShift p a s : ℝ) +
        gouveaBetaShift p a s (unramifiedClassicalRank p a s k_bullet - 1).toNat ≤
      ((((ghostWeight p a s k_bullet : ℤ) - 1 -
        min ((a : ℤ) + 1) ((p : ℤ) - 2 - (a : ℤ))) / ((p : ℤ) + 1) : ℤ) : ℝ) := by
  set N : ℕ := (unramifiedClassicalRank p a s k_bullet).toNat
  have hN_cast : (N : ℤ) = unramifiedClassicalRank p a s k_bullet := Int.toNat_of_nonneg (by omega)
  have hN1 : 1 ≤ N := by omega
  have hN_real : (unramifiedClassicalRank p a s k_bullet : ℝ) = (N : ℝ) := by
    exact_mod_cast hN_cast.symm
  rw [hN_real, show (unramifiedClassicalRank p a s k_bullet - 1).toNat = N - 1 by omega,
    ghostSharpBound_eq_int hp N hN1]
  have hhp2 : 2 < p := by omega
  have h2 := two_mul_half_p_add_one hp
  have ⟨hkt_gt, _⟩ := ghostUnramifiedKmax_lt_of_rank_eq hp ha1 ha2 hs hN_cast.symm
  set B : ℤ := ghostUnramifiedKmax p a s ((N : ℤ) - 1) - (((N : ℤ) - 1) + deltaShift p a s) + 1
  suffices hB_int : B ≤ ((ghostWeight p a s k_bullet : ℤ) - 1 -
      min ((a : ℤ) + 1) ((p : ℤ) - 2 - (a : ℤ))) / ((p : ℤ) + 1) by exact_mod_cast hB_int
  refine Int.le_ediv_of_mul_le (by omega) ?_
  have hw_eq : (ghostWeight p a s k_bullet : ℤ) - 1 =
      ((p : ℤ) - 1) * (k_bullet : ℤ) + 1 + (s : ℤ) +
        (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) - ((p : ℤ) - 1) * deltaShift p a s := by
    rw [ghostWeight_eq, ghostBaseWeight_eq]
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hu_eq := coe_modSubOne_eq_emod hhp2 ((a : ℤ) + (s : ℤ))
    have h2s_eq : (modSubOne p ((a : ℤ) + 2 * (s : ℤ)) : ℤ) =
        ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) % ((p : ℤ) - 1) := by
      rw [coe_modSubOne_eq_emod hhp2, hu_eq,
        show (a : ℤ) + 2 * (s : ℤ) = (s : ℤ) + ((a : ℤ) + (s : ℤ)) by ring,
        Int.add_emod, Int.add_emod (s : ℤ), Int.emod_emod]
    have hmod_def := Int.emod_def ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) ((p : ℤ) - 1)
    rw [← deltaShift_eq] at hmod_def
    push_cast; rw [hp1, h2s_eq, hmod_def]; ring
  set m : ℤ := (N : ℤ) - 1
  have hB_def : B = ghostUnramifiedKmax p a s m - (m + deltaShift p a s) + 1 := rfl
  have hm_eq : ((p : ℤ) + 1) * B ≤ ((p : ℤ) - 1) * (k_bullet : ℤ) +
      (if m % 2 = 0 then 2 * urShift1 p a s - ((p : ℤ) + 1) * deltaShift p a s
       else 2 * urShift2 p a s - ((p : ℤ) + 1) * deltaShift p a s - ((p : ℤ) + 1)) := by
    by_cases hm : m % 2 = 0
    · obtain ⟨c, hc⟩ : ∃ c : ℤ, m = 2 * c := ⟨m / 2, by omega⟩
      have hkm : ghostUnramifiedKmax p a s m = ((p : ℤ) + 1) * c + urShift1 p a s - 1 := by
        rw [ghostUnramifiedKmax_even hm, hc]; linear_combination c * h2
      have hB_eq : B = ((p : ℤ) - 1) * c + urShift1 p a s - deltaShift p a s := by
        rw [hB_def, hkm, hc]; ring
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), hB_eq]; nlinarith
    · obtain ⟨c, hc⟩ : ∃ c : ℤ, m = 2 * c + 1 := ⟨m / 2, by omega⟩
      have hkm : ghostUnramifiedKmax p a s m = ((p : ℤ) + 1) * c + urShift2 p a s - 1 := by
        rw [ghostUnramifiedKmax_odd hm, hc]; linear_combination c * h2
      have hB_eq : B = ((p : ℤ) - 1) * c + urShift2 p a s - deltaShift p a s - 1 := by
        rw [hB_def, hkm, hc]; ring
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), hB_eq]; nlinarith
  have hmin1 : min ((a : ℤ) + 1) ((p : ℤ) - 2 - (a : ℤ)) ≤ (a : ℤ) + 1 := min_le_left _ _
  have hmin2 : min ((a : ℤ) + 1) ((p : ℤ) - 2 - (a : ℤ)) ≤ (p : ℤ) - 2 - (a : ℤ) :=
    min_le_right _ _
  by_cases has : a + s < p - 1
  · have hu : modSubOne p ((a : ℤ) + (s : ℤ)) = a + s := by
      rw [show (a : ℤ) + (s : ℤ) = ((a + s : ℕ) : ℤ) by omega]; exact modSubOne_natCast_of_lt has
    rw [urShift1_eq, urShift2_eq, ite_eq_left_iff.mpr (fun h ↦ absurd has h),
      ite_eq_left_iff.mpr (fun h ↦ absurd has h)] at hm_eq
    rw [hw_eq, hu]; split_ifs at hm_eq <;> push_cast <;> linarith
  · have hu : modSubOne p ((a : ℤ) + (s : ℤ)) = a + s + 1 - p := by
      rw [modSubOne_eq]
      have hsum : (a : ℤ) + (s : ℤ) = ((a + s + 1 - p : ℕ) : ℤ) + 1 * ((p : ℤ) - 1) := by omega
      rw [hsum, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by omega)]; omega
    rw [urShift1_eq, urShift2_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h has),
      ite_eq_right_iff.mpr (fun h ↦ absurd h has), hu] at hm_eq
    rw [hw_eq, hu]
    have hcast : ((a + s + 1 - p : ℕ) : ℤ) = (a : ℤ) + (s : ℤ) + 1 - (p : ℤ) := by omega
    rw [hcast] at hm_eq ⊢; split_ifs at hm_eq <;> linarith

/-! ### 3. Step A: Convexity reduction for `unitSlope (lowerConvexEnvelope v) i ≤ B` -/

/-- Secant convexity reduction: if `(v N - v j) ≤ B * (N - j)` for all `j ≤ N`,
then every unit slope before `N` is `≤ B`. -/
theorem ghostUnitSlope_le_of_secant {v : ℕ → WithTop ℝ}
    (hv : TauCeti.IsAdmissible v) {N : ℕ} (hN : 1 ≤ N) (hvN : v N ≠ ⊤) {B : ℝ}
    (hsec : ∀ j : ℕ, j ≤ N → v j ≠ ⊤ ∧ (v N).untop₀ - (v j).untop₀ ≤ B * ((N - j : ℕ) : ℝ))
    {i : ℕ} (hi : i < N) :
    TauCeti.unitSlope (TauCeti.lowerConvexEnvelope v) i ≤ B := by
  set h := TauCeti.lowerConvexEnvelope v
  have hh_conv : TauCeti.IsConvexSeq h := TauCeti.isConvexSeq_lowerConvexEnvelope v
  have hh_le : h ≤ v := TauCeti.lowerConvexEnvelope_le hv
  have hv0 : v 0 ≠ ⊤ := (hsec 0 (Nat.zero_le N)).1
  have hh_ne : ∀ n : ℕ, n ≤ N → h n ≠ ⊤ := fun n hn ↦
    (TauCeti.lowerConvexEnvelope_ne_top_iff hv).mpr ⟨0, Nat.zero_le n, N, hn, hv0, hvN⟩
  have hslope_le_last : TauCeti.unitSlope h i ≤ TauCeti.unitSlope h (N - 1) := by
    have h1 := hh_conv.mul_slope_le_sub (hh_ne N le_rfl) (hh_ne i (by omega))
      (by omega : N - 1 ≤ N) (by omega : i ≤ N - 1)
    rw [show ((N - (N - 1) : ℕ) : ℝ) = 1 by exact_mod_cast (by omega : N - (N - 1) = 1),
      one_mul] at h1
    rw [TauCeti.unitSlope_def (h := h) (N - 1), show N - 1 + 1 = N by omega]; exact h1
  refine hslope_le_last.trans ?_
  rw [TauCeti.unitSlope_def, show N - 1 + 1 = N by omega]
  suffices hgoal : (h N).untop₀ - B ≤ (h (N - 1)).untop₀ by linarith
  have hle_N : (h N).untop₀ ≤ (v N).untop₀ := WithTop.untop₀_le_untop₀ hvN (hh_le N)
  have hr_le : (((h N).untop₀ - B : ℝ) : WithTop ℝ) ≤ h (N - 1) := by
    by_cases hN1 : N = 1
    · subst hN1
      have h0_eq : h 0 = v 0 :=
        TauCeti.lowerConvexEnvelope_eq_of_forall_lt hv (fun n hn ↦ by omega)
      have hsec0 := (hsec 0 (Nat.zero_le 1)).2
      simp only [Nat.sub_zero, Nat.cast_one, mul_one] at hsec0
      rw [Nat.sub_self, h0_eq, ← WithTop.coe_untop₀_of_ne_top hv0, WithTop.coe_le_coe]; linarith
    · rw [PowerSeries.coe_le_lowerConvexEnvelope_iff_chords hv (by omega) hv0]
      refine ⟨?_, fun n_minus n_plus hlt1 hlt2 hne_m hne_p ↦ ?_⟩
      · have hsec1 := hsec (N - 1) (by omega)
        rw [show ((N - (N - 1) : ℕ) : ℝ) = 1 by exact_mod_cast (by omega : N - (N - 1) = 1),
          mul_one] at hsec1
        rw [← WithTop.coe_untop₀_of_ne_top hsec1.1, WithTop.coe_le_coe]; linarith
      · have hden_pos : (0 : ℝ) < ((n_plus - n_minus : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < n_plus - n_minus)
        rw [le_div_iff₀ hden_pos]
        have hsec_m := (hsec n_minus (by omega)).2
        have hch_N := (PowerSeries.coe_le_lowerConvexEnvelope_iff_chords hv (by omega : 0 < N) hv0
          (h N).untop₀).mp (by rw [WithTop.coe_untop₀_of_ne_top (hh_ne N le_rfl)])
        by_cases hnp_eq : n_plus = N
        · rw [hnp_eq]
          have h1 : ((N - 1 - n_minus : ℕ) : ℝ) = ((N - n_minus : ℕ) : ℝ) - 1 := by
            have : ((N - 1 - n_minus + 1 : ℕ) : ℝ) = ((N - n_minus : ℕ) : ℝ) := by
              exact_mod_cast (by omega : N - 1 - n_minus + 1 = N - n_minus)
            push_cast at this; linarith
          rw [h1, show ((N - (N - 1) : ℕ) : ℝ) = 1 by
            exact_mod_cast (by omega : N - (N - 1) = 1)]
          nlinarith
        · have hch := hch_N.2 n_minus n_plus (by omega) (by omega) hne_m hne_p
          rw [le_div_iff₀ hden_pos] at hch
          have hd1 : ((N - 1 - n_minus : ℕ) : ℝ) = ((N - n_minus : ℕ) : ℝ) - 1 := by
            have : ((N - 1 - n_minus + 1 : ℕ) : ℝ) = ((N - n_minus : ℕ) : ℝ) := by
              exact_mod_cast (by omega : N - 1 - n_minus + 1 = N - n_minus)
            push_cast at this; linarith
          have hd2 : ((n_plus - (N - 1) : ℕ) : ℝ) = ((n_plus - N : ℕ) : ℝ) + 1 := by
            have : ((n_plus - (N - 1) : ℕ) : ℝ) = ((n_plus - N + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : n_plus - (N - 1) = n_plus - N + 1)
            push_cast at this; linarith
          have hdn : ((n_plus - n_minus : ℕ) : ℝ) =
              ((N - n_minus : ℕ) : ℝ) + ((n_plus - N : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n_plus - n_minus = (N - n_minus) + (n_plus - N))
          have hnm_pos : (0 : ℝ) < ((N - n_minus : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < N - n_minus)
          have hvm_bd : (h N).untop₀ - (v n_minus).untop₀ ≤ B * ((N - n_minus : ℕ) : ℝ) := by
            linarith
          have hvp_bd : ((n_plus - N : ℕ) : ℝ) * ((h N).untop₀ - (v n_minus).untop₀) ≤
              ((N - n_minus : ℕ) : ℝ) * ((v n_plus).untop₀ - (h N).untop₀) := by
            rw [hdn] at hch; linarith
          have halg :
              ((N - n_minus : ℕ) : ℝ) *
                (((N - 1 - n_minus : ℕ) : ℝ) * (v n_plus).untop₀ +
                  ((n_plus - (N - 1) : ℕ) : ℝ) * (v n_minus).untop₀ -
                  ((n_plus - n_minus : ℕ) : ℝ) * ((h N).untop₀ - B)) =
              ((N - 1 - n_minus : ℕ) : ℝ) *
                (((N - n_minus : ℕ) : ℝ) * ((v n_plus).untop₀ - (h N).untop₀) -
                  ((n_plus - N : ℕ) : ℝ) * ((h N).untop₀ - (v n_minus).untop₀)) +
              ((n_plus - n_minus : ℕ) : ℝ) *
                (B * ((N - n_minus : ℕ) : ℝ) - ((h N).untop₀ - (v n_minus).untop₀)) := by
            rw [hd1, hd2, hdn]; ring
          have hprod_nn :
              0 ≤ ((N - n_minus : ℕ) : ℝ) *
                (((N - 1 - n_minus : ℕ) : ℝ) * (v n_plus).untop₀ +
                  ((n_plus - (N - 1) : ℕ) : ℝ) * (v n_minus).untop₀ -
                  ((n_plus - n_minus : ℕ) : ℝ) * ((h N).untop₀ - B)) := by
            rw [halg]
            exact add_nonneg (mul_nonneg (by positivity) (by linarith))
              (mul_nonneg hden_pos.le (by linarith))
          nlinarith
  rw [← WithTop.coe_untop₀_of_ne_top (hh_ne (N - 1) (by omega)), WithTop.coe_le_coe] at hr_le
  exact hr_le

/-! ### 4. Step B: Reduction of `v_p(g_n(w_k))` to factorial `p`-adic valuations `vpFact` -/

/-- Sum of `p`-adic valuations `∑_{x = 1}^n v_p(x) = v_p(n!)`. -/
def ghostPadicFactorialVal (p n : ℕ) : ℕ :=
  ∑ x ∈ Finset.Icc 1 n, x.factorization p

/-- `ghostPadicFactorialVal p 0 = 0`. -/
@[simp]
theorem ghostPadicFactorialVal_zero (p : ℕ) : ghostPadicFactorialVal p 0 = 0 := by
  simp [ghostPadicFactorialVal]

private lemma ghostPadicFactorialVal_succ (p n : ℕ) :
    ghostPadicFactorialVal p (n + 1) =
      ghostPadicFactorialVal p n + (n + 1).factorization p := by
  unfold ghostPadicFactorialVal
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]; ring

/-- Monotonicity of `ghostPadicFactorialVal p`. -/
@[gcongr]
theorem ghostPadicFactorialVal_mono (p : ℕ) {a b : ℕ} (hab : a ≤ b) :
    ghostPadicFactorialVal p a ≤ ghostPadicFactorialVal p b :=
  Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hab)

private lemma sum_Icc_one_add_factorization (p : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ x ∈ Finset.Icc a b, (1 + x.factorization p) =
      (b - a + 1) + (ghostPadicFactorialVal p b - ghostPadicFactorialVal p (a - 1)) := by
  have hunion : Finset.Icc 1 b = Finset.Icc 1 (a - 1) ∪ Finset.Icc a b := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (a - 1)) (Finset.Icc a b) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hsum : ghostPadicFactorialVal p b =
      ghostPadicFactorialVal p (a - 1) + ∑ x ∈ Finset.Icc a b, x.factorization p := by
    unfold ghostPadicFactorialVal; rw [hunion, Finset.sum_union hdisj]
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]; omega

private lemma ghostPadicFactorialVal_eq_sum_div {p : ℕ} [Fact p.Prime] {n K : ℕ} (hnK : n < p ^ K) :
    ghostPadicFactorialVal p n = ∑ e ∈ Finset.Ico 1 K, n / p ^ e := by
  have hp_prime : p.Prime := Fact.out
  induction n with
  | zero => simp [ghostPadicFactorialVal_zero]
  | succ m ih =>
    rw [ghostPadicFactorialVal_succ, ih (by omega)]
    have hstep : ∀ e ∈ Finset.Ico 1 K,
        (m + 1) / p ^ e = m / p ^ e + if p ^ e ∣ (m + 1) then 1 else 0 := fun e _ ↦ Nat.succ_div
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    congr 1
    have hfac_lt : (m + 1).factorization p < K := by
      by_contra hge
      have hK_le : K ≤ (m + 1).factorization p := by omega
      have hdvd : p ^ K ∣ m + 1 :=
        (hp_prime.pow_dvd_iff_le_factorization (Nat.succ_ne_zero m)).mpr hK_le
      have := Nat.le_of_dvd (Nat.succ_pos m) hdvd; omega
    calc
      (m + 1).factorization p
        = (Finset.Icc 1 ((m + 1).factorization p)).card := by rw [Nat.card_Icc]; omega
      _ = ∑ e ∈ Finset.Ico 1 K, if e ≤ (m + 1).factorization p then 1 else 0 := by
          rw [← Finset.card_filter]; congr 1; ext e
          simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico]; omega
      _ = ∑ e ∈ Finset.Ico 1 K, if p ^ e ∣ (m + 1) then 1 else 0 :=
          Finset.sum_congr rfl fun e _ ↦ by
            simp only [hp_prime.pow_dvd_iff_le_factorization (Nat.succ_ne_zero m)]

/-- Legendre recursion `v_p(n!) = ⌊n / p⌋ + v_p(⌊n / p⌋!)`. -/
theorem ghostPadicFactorialVal_rec {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ghostPadicFactorialVal p n = n / p + ghostPadicFactorialVal p (n / p) := by
  have hp_prime : p.Prime := Fact.out
  obtain ⟨K, hK1, hK2⟩ : ∃ K : ℕ, n < p ^ K ∧ 2 ≤ K :=
    ⟨max (n + 2) 2, lt_of_lt_of_le (by omega) (le_trans (le_max_left _ _)
      (Nat.lt_pow_self hp_prime.one_lt).le), le_max_right _ _⟩
  have hdiv_lt : n / p < p ^ (K - 1) := by
    rw [Nat.div_lt_iff_lt_mul hp_prime.pos, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ K)]
    exact hK1
  rw [ghostPadicFactorialVal_eq_sum_div hK1, ghostPadicFactorialVal_eq_sum_div hdiv_lt,
    show Finset.Ico 1 K = insert 1 (Finset.Ico 2 K) by
      ext e; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), pow_one]
  congr 1
  refine Finset.sum_nbij (fun e ↦ e - 1)
    (fun e he ↦ by simp only [Finset.mem_Ico] at he ⊢; omega)
    (fun e₁ he₁ e₂ he₂ heq ↦ by
      have h1 := Finset.mem_Ico.mp (Finset.mem_coe.mp he₁)
      have h2 := Finset.mem_Ico.mp (Finset.mem_coe.mp he₂)
      dsimp only at heq; omega)
    (fun e he ↦ by
      have h1 := Finset.mem_Ico.mp (Finset.mem_coe.mp he)
      exact ⟨e + 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
        by dsimp only; omega⟩)
    (fun e he ↦ by
      simp only [Finset.mem_Ico] at he
      rw [Nat.div_div_eq_div_mul, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ e)])

/-- Legendre upper bound `(p - 1) * v_p(n!) ≤ n`. -/
theorem mul_ghostPadicFactorialVal_le {p : ℕ} [Fact p.Prime] (n : ℕ) :
    (p - 1) * ghostPadicFactorialVal p n ≤ n := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [ghostPadicFactorialVal_zero]
    · have hih := ih (n / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp_prime.one_lt)
      rw [ghostPadicFactorialVal_rec, mul_add]
      have hmul : p * (n / p) ≤ n := Nat.mul_div_le n p
      have : (p - 1) * (n / p) + (n / p) = p * (n / p) := by
        cases p with
        | zero => omega
        | succ k => simp [Nat.succ_mul]
      omega

/-- Evaluation `v_p(n!) = n / p` whenever `n < p * p`. -/
theorem ghostPadicFactorialVal_le_of_lt_sq {p n : ℕ} [Fact p.Prime] (hn : n < p * p) :
    ghostPadicFactorialVal p n = n / p := by
  have hp_prime : p.Prime := Fact.out
  rw [ghostPadicFactorialVal_rec]
  have hdiv_lt : n / p < p ^ 1 := by simpa using (Nat.div_lt_iff_lt_mul hp_prime.pos).mpr hn
  rw [ghostPadicFactorialVal_eq_sum_div hdiv_lt]; simp

private lemma padicNormAddVal_weight_sub_nat {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (a s : ℕ)
    {k₁ k₂ : ℕ} (hk : k₂ < k₁) :
    padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p])) =
      (((1 + (k₁ - k₂).factorization p : ℕ) : ℝ) : WithTop ℝ) := by
  have hp_prime : p.Prime := Fact.out
  have hp1_r : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos hp1_r).ne'
  set x : ℕ := k₁ - k₂
  have hdiff_w : (ghostWeight p a s k₁ : ℤ) - (ghostWeight p a s k₂ : ℤ) =
      ((p - 1 : ℕ) : ℤ) * (x : ℤ) := by
    rw [ghostWeight_eq, ghostWeight_eq]
    have hx_z : (x : ℤ) = (k₁ : ℤ) - (k₂ : ℤ) := by dsimp [x]; omega
    push_cast; rw [hx_z]; ring
  have hnorm_p1 : ‖(((p - 1 : ℕ) : ℤ) : ℚ_[p])‖ = 1 := by
    have hnotdvd : ¬ p ∣ (p - 1) := fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
    have hne : (((p - 1 : ℕ) : ℤ) : ℚ_[p]) ≠ 0 := by
      exact_mod_cast (by omega : ((p - 1 : ℕ) : ℤ) ≠ 0)
    rw [Padic.norm_eq_zpow_neg_valuation hne,
      show (((p - 1 : ℕ) : ℤ) : ℚ_[p]) = ((p - 1 : ℕ) : ℚ_[p]) by norm_cast,
      Padic.valuation_natCast, ← Nat.factorization_def (p - 1) hp_prime,
      Nat.factorization_eq_zero_of_not_dvd hnotdvd]
    simp
  have hnorm_x : ‖((x : ℤ) : ℚ_[p])‖ = (p : ℝ) ^ (-(x.factorization p : ℤ)) := by
    have hne : ((x : ℤ) : ℚ_[p]) ≠ 0 := by exact_mod_cast (by omega : (x : ℤ) ≠ 0)
    rw [Padic.norm_eq_zpow_neg_valuation hne,
      show ((x : ℤ) : ℚ_[p]) = (x : ℚ_[p]) by norm_cast,
      Padic.valuation_natCast, ← Nat.factorization_def x hp_prime]
  have hnorm_sub :
      ‖((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
        ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p])‖ =
      (p : ℝ) ^ (-((1 + x.factorization p : ℕ) : ℤ)) := by
    rw [norm_weightPoint_sub_eq (by omega), hdiff_w, Int.cast_mul, norm_mul, hnorm_p1, one_mul,
      hnorm_x, ← zpow_neg_one, ← zpow_add₀ (by linarith : (p : ℝ) ≠ 0)]
    congr 1; push_cast; ring
  have hw_ne :
      ((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
        ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm_sub
    have : (0 : ℝ) < (p : ℝ) ^ (-((1 + x.factorization p : ℕ) : ℤ)) := by positivity
    linarith
  rw [padicNormAddVal_apply_of_ne_zero hw_ne, hnorm_sub, Real.log_zpow]
  congr 1; push_cast; field_simp [hlogp]

private lemma ghostExp_eq_zero_of_le_unramifiedRank {p a s n k_bullet k' : ℕ}
    (hn : (n : ℤ) ≤ unramifiedClassicalRank p a s k_bullet) (hk : k_bullet ≤ k') :
    ghostExp p a s n k' = 0 := by
  have hmono : unramifiedClassicalRank p a s k_bullet ≤ unramifiedClassicalRank p a s k' := by
    rw [← durInt_ofNat, ← durInt_ofNat]; exact durInt_mono (by exact_mod_cast hk)
  rw [ghostExp_eq]; dsimp only; split_ifs <;> first | rfl | omega

/-- Exact valuation formula `v_p(g_n(w_k)) = ∑_{x=1}^k m_n(k - x) (1 + v_p(x))` for `n ≤ d_k^ur`. -/
theorem padicNormAddVal_eval_ghostCoeffPoly_eq_sum {p : ℕ} [Fact p.Prime] {a s : ℕ}
    (hp : 7 ≤ p) (ha2 : a ≤ p - 4) (hs : s < p - 1) {k_bullet n : ℕ}
    (hn : (n : ℤ) ≤ unramifiedClassicalRank p a s k_bullet) :
    let w_k : ℚ_[p] := ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])
    padicNormAddVal p ℚ_[p]
      (Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_k
        (ghostCoeffPoly p a s n)) =
      (((∑ x ∈ Finset.Icc 1 k_bullet,
          ghostExp p a s n (k_bullet - x) * (1 + x.factorization p) : ℕ) : ℝ) : WithTop ℝ) := by
  intro w_k
  set B_n : ℕ := ghostSupportBound p n
  set M : ℕ := max B_n k_bullet
  have hprod_eq :
      Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_k
        (ghostCoeffPoly p a s n) =
      ∏ k' ∈ Finset.range k_bullet,
        (w_k - ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) ^
          ghostExp p a s n k' := by
    rw [ghostCoeffPoly_eq]
    let φ := Polynomial.eval₂RingHom
      ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_k
    change φ _ = _; rw [map_prod]
    have heval : ∀ k' : ℕ,
        φ ((Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
            ghostExp p a s n k') =
          (w_k - ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) ^
            ghostExp p a s n k' := fun k' ↦ by
      dsimp [φ]
      simp only [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X,
        Polynomial.eval₂_C, RingHom.comp_apply, RingHom.id_apply]; rfl
    rw [Finset.prod_congr rfl (fun k' _ ↦ heval k')]
    have h1 :
        ∏ k' ∈ Finset.range B_n,
          (w_k - ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) ^
            ghostExp p a s n k' =
        ∏ k' ∈ Finset.range M,
          (w_k - ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) ^
            ghostExp p a s n k' := by
      refine Finset.prod_subset (Finset.range_mono (le_max_left B_n k_bullet)) fun k' _ hk'not ↦ ?_
      rw [ghostExp_eq_zero_of_ge_bound (by omega) (by omega) hs
        (by by_contra h; exact hk'not (Finset.mem_range.mpr (by omega))), pow_zero]
    have h2 :
        ∏ k' ∈ Finset.range k_bullet,
          (w_k - ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) ^
            ghostExp p a s n k' =
        ∏ k' ∈ Finset.range M,
          (w_k - ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) ^
            ghostExp p a s n k' := by
      refine Finset.prod_subset (Finset.range_mono (le_max_right B_n k_bullet)) fun k' _ hk'not ↦ ?_
      rw [ghostExp_eq_zero_of_le_unramifiedRank hn
        (by by_contra h; exact hk'not (Finset.mem_range.mpr (by omega))), pow_zero]
    rw [h1, h2]
  rw [hprod_eq, AddValuation.map_prod]
  have hterm : ∀ k' ∈ Finset.range k_bullet,
      padicNormAddVal p ℚ_[p]
        ((w_k - ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) ^
          ghostExp p a s n k') =
      (((ghostExp p a s n k' * (1 + (k_bullet - k').factorization p) : ℕ) : ℝ) : WithTop ℝ) := by
    intro k' hk'
    rw [AddValuation.map_pow, padicNormAddVal_weight_sub_nat hp a s (Finset.mem_range.mp hk')]
    change ghostExp p a s n k' • (((1 + (k_bullet - k').factorization p : ℕ) : ℝ) : WithTop ℝ) = _
    rw [← WithTop.coe_nsmul, nsmul_eq_mul]; push_cast; rfl
  rw [Finset.sum_congr rfl hterm]
  have hsum_coe : ∀ (S : Finset ℕ) (f : ℕ → ℕ),
      (∑ x ∈ S, (((f x : ℕ) : ℝ) : WithTop ℝ)) = (((∑ x ∈ S, f x : ℕ) : ℝ) : WithTop ℝ) := by
    intro S f; induction S using Finset.induction_on with
    | empty => simp
    | @insert x S hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, ← WithTop.coe_add]; push_cast; rfl
  rw [hsum_coe]; congr 2
  refine Finset.sum_nbij (fun k' ↦ k_bullet - k')
    (fun k' hk' ↦ by simp only [Finset.mem_range] at hk'; simp only [Finset.mem_Icc]; omega)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have h1 := Finset.mem_range.mp (Finset.mem_coe.mp hk₁)
      have h2 := Finset.mem_range.mp (Finset.mem_coe.mp hk₂)
      dsimp only at heq; omega)
    (fun x hx ↦ by
      have h1 := Finset.mem_Icc.mp (Finset.mem_coe.mp hx)
      exact ⟨k_bullet - x, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
        by dsimp only; omega⟩)
    (fun k' hk' ↦ by
      simp only [Finset.mem_range] at hk'
      rw [show k_bullet - (k_bullet - k') = k' by omega])

/-! ### 5. Step C: Exact horizontal layer decomposition via `kmin` -/

private lemma iwSubDur_strictMono {p a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) :
    StrictMono (fun z : ℤ ↦ 2 * z + 2 - 2 * deltaShift p a s - durInt p a s z) := by
  intro x y hxy
  have hstep : ∀ d : ℕ,
      (2 * x + 2 - 2 * deltaShift p a s - durInt p a s x) + (d : ℤ) ≤
        2 * (x + (d : ℤ)) + 2 - 2 * deltaShift p a s - durInt p a s (x + (d : ℤ)) := by
    intro d; induction d with
    | zero => simp
    | succ d ih =>
      have hs1 := durInt_succ_le hp ha1 ha2 hs (x + (d : ℤ))
      rw [show x + ((d + 1 : ℕ) : ℤ) = x + (d : ℤ) + 1 by push_cast; ring]
      push_cast; linarith
  have hspec := hstep (y - x).toNat
  rw [show x + ((y - x).toNat : ℤ) = y by omega] at hspec
  dsimp only; omega

private lemma exists_ghostIwahoriKmin {p a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (t : ℤ) :
    ∃ k : ℕ, t < 2 * (k : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k := by
  have ⟨hd0, hd1⟩ := ghostDeltaShift_bounds (a := a) hp hs
  have ⟨ht1_ge, _, _, _, _⟩ := ghostUrShift_relations hp ha1 ha2 hs
  refine ⟨(max t 0 + 3).toNat, ?_⟩
  set k : ℕ := (max t 0 + 3).toNat
  have hdiv : ∀ u : ℤ, 0 ≤ u → ((k : ℤ) - u) / ((p : ℤ) + 1) ≤ (k : ℤ) / 2 := by
    intro u hu
    have h1 := Int.ediv_le_ediv (by omega : (0 : ℤ) < (p : ℤ) + 1)
      (by omega : (k : ℤ) - u ≤ (k : ℤ))
    have h2 : (k : ℤ) / ((p : ℤ) + 1) ≤ (k : ℤ) / 2 := by
      refine Int.le_ediv_of_mul_le (by omega) ?_
      have := Int.emod_nonneg (k : ℤ) (by omega : (p : ℤ) + 1 ≠ 0)
      have := Int.emod_def (k : ℤ) ((p : ℤ) + 1)
      have := Int.ediv_nonneg (by omega : (0 : ℤ) ≤ (k : ℤ)) (by omega : (0 : ℤ) ≤ (p : ℤ) + 1)
      nlinarith
    omega
  rw [unramifiedClassicalRank_eq]
  have := hdiv (urShift1 p a s) (by omega)
  have := hdiv (urShift2 p a s) (by omega)
  dsimp [k] at *; omega

/-- Smallest `k' : ℕ` with `d_iw(k') - d_ur(k') > t` (totalized to `0` if none exists). -/
noncomputable def ghostIwahoriKmin (p a s : ℕ) (t : ℤ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ,
      t < 2 * (k : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k
    then Nat.find h else 0

/-- Characterization `ghostIwahoriKmin p a s t ≤ k ↔ t < d_iw(k) - d_ur(k)`. -/
theorem ghostIwahoriKmin_le_iff {p a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (t : ℤ) (k : ℕ) :
    ghostIwahoriKmin p a s t ≤ k ↔
      t < 2 * (k : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k := by
  classical
  have hex := exists_ghostIwahoriKmin hp ha1 ha2 hs t
  have hdef : ghostIwahoriKmin p a s t = Nat.find hex := by
    unfold ghostIwahoriKmin; exact dite_eq_left hex
  rw [hdef]
  have hspec := Nat.find_spec hex
  constructor
  · intro hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq]; exact hspec
    · have hlt_z : ((Nat.find hex : ℕ) : ℤ) < (k : ℤ) := Nat.cast_lt.mpr hlt
      have hmono := iwSubDur_strictMono hp ha1 ha2 hs hlt_z
      dsimp only at hmono; rw [durInt_ofNat, durInt_ofNat] at hmono; omega
  · exact Nat.find_min' hex

private lemma int_sub_eq_sum_layers {u v : ℤ} {r : ℕ} (hdiff1 : u - v ≤ (r : ℤ))
    (hdiff2 : v - u ≤ (r : ℤ)) :
    u - v = ∑ h ∈ Finset.Icc 1 r,
      ((if (h : ℤ) ≤ u - v then (1 : ℤ) else 0) - (if (h : ℤ) ≤ v - u then (1 : ℤ) else 0)) := by
  have hcnt : ∀ w : ℤ, 0 ≤ w → w ≤ (r : ℤ) →
      (∑ h ∈ Finset.Icc 1 r, if (h : ℤ) ≤ w then (1 : ℤ) else 0) = w := by
    intro w hw0 hwr
    have hfilt : (Finset.Icc 1 r).filter (fun h : ℕ ↦ (h : ℤ) ≤ w) = Finset.Icc 1 w.toNat := by
      ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hfilt, Nat.card_Icc]; omega
  rw [Finset.sum_sub_distrib]
  rcases le_or_gt v u with hvu | huv
  · rw [hcnt (u - v) (by omega) hdiff1, Finset.sum_eq_zero (fun h hh ↦
      ite_eq_right_iff.mpr fun hc ↦ by have := (Finset.mem_Icc.mp hh).1; omega), sub_zero]
  · rw [Finset.sum_eq_zero (fun h hh ↦
      ite_eq_right_iff.mpr fun hc ↦ by have := (Finset.mem_Icc.mp hh).1; omega),
      hcnt (v - u) (by omega) hdiff2]; ring

private lemma ghostExp_sub_pointwise_layers {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {k_bullet N j : ℕ}
    (hN1 : 1 ≤ N) (hj : j < N) {x : ℕ} (hxb : x ≤ k_bullet) :
    let m : ℕ := N - 1
    let r : ℕ := N - j
    let vm : ℤ := (k_bullet : ℤ) - ((m : ℤ) + deltaShift p a s)
    (ghostExp p a s N (k_bullet - x) : ℤ) - (ghostExp p a s j (k_bullet - x) : ℤ) =
      ∑ h ∈ Finset.Icc 1 r,
        ((if (k_bullet : ℤ) - ghostUnramifiedKmax p a s ((m : ℤ) - (h : ℤ) + 1) ≤ (x : ℤ) ∧
              (x : ℤ) ≤ min (vm + (((r - h : ℕ) / 2 : ℕ) : ℤ))
                ((k_bullet : ℤ) - (ghostIwahoriKmin p a s ((m : ℤ) + (h : ℤ)) : ℤ))
              then (1 : ℤ) else 0) -
         (if h ≤ j ∧
              max (vm + 1 + (((r + h - 1 : ℕ) / 2 : ℕ) : ℤ))
                ((k_bullet : ℤ) - ghostUnramifiedKmax p a s ((j : ℤ) - (h : ℤ))) ≤ (x : ℤ) ∧
              (x : ℤ) ≤ (k_bullet : ℤ) -
                (ghostIwahoriKmin p a s ((j : ℤ) + (h : ℤ) - 1) : ℤ) then (1 : ℤ)
          else 0)) := by
  intro m r vm
  set kp : ℕ := k_bullet - x
  have hkp_cast : (kp : ℤ) = (k_bullet : ℤ) - (x : ℤ) := by dsimp [kp]; omega
  set d_ur : ℤ := unramifiedClassicalRank p a s kp
  set d_iw : ℤ := 2 * (kp : ℤ) + 2 - 2 * deltaShift p a s
  have hd_ur_nn : 0 ≤ d_ur := by
    have ⟨_, hd1⟩ := ghostDeltaShift_bounds (a := a) hp hs
    have ⟨_, ht1u, _, _, ht2u⟩ := ghostUrShift_relations hp ha1 ha2 hs
    dsimp [d_ur]; rw [unramifiedClassicalRank_eq]
    have := Int.le_ediv_of_mul_le (by omega : (0 : ℤ) < (p : ℤ) + 1)
      (by omega : (-1) * ((p : ℤ) + 1) ≤ (kp : ℤ) - urShift1 p a s)
    have := Int.le_ediv_of_mul_le (by omega : (0 : ℤ) < (p : ℤ) + 1)
      (by omega : (-1) * ((p : ℤ) + 1) ≤ (kp : ℤ) - urShift2 p a s)
    omega
  have hg_formula : ∀ n : ℕ, (ghostExp p a s n kp : ℤ) =
      if n = 0 then 0 else max 0 (min ((n : ℤ) - d_ur) (d_iw - d_ur - (n : ℤ))) := by
    intro n; rw [ghostExp_eq]; dsimp only; split_ifs with hn0 hcond
    · rfl
    · change ((min ((n : ℤ) - d_ur) (d_iw - d_ur - (n : ℤ))).toNat : ℤ) = _
      rw [Int.toNat_of_nonneg (by omega), max_eq_right (by omega)]
    · rw [max_eq_left (by omega)]; rfl
  have hgeN : (ghostExp p a s N kp : ℤ) = max 0 (min ((N : ℤ) - d_ur) (d_iw - d_ur - (N : ℤ))) := by
    rw [hg_formula N, ite_eq_right_iff.mpr (by omega)]
  have hgej := hg_formula j
  have hdiff1 : (ghostExp p a s N kp : ℤ) - (ghostExp p a s j kp : ℤ) ≤ (r : ℤ) := by
    rw [hgeN, hgej]; dsimp [r]; split_ifs <;> omega
  have hdiff2 : (ghostExp p a s j kp : ℤ) - (ghostExp p a s N kp : ℤ) ≤ (r : ℤ) := by
    rw [hgeN, hgej]; dsimp [r]; split_ifs <;> omega
  rw [int_sub_eq_sum_layers (r := r) hdiff1 hdiff2]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  have ⟨hh1, hhr⟩ := Finset.mem_Icc.mp hh
  have hpos_iff : (h : ℤ) ≤ (ghostExp p a s N kp : ℤ) - (ghostExp p a s j kp : ℤ) ↔
      (k_bullet : ℤ) - ghostUnramifiedKmax p a s ((m : ℤ) - (h : ℤ) + 1) ≤ (x : ℤ) ∧
        (x : ℤ) ≤ min (vm + (((r - h : ℕ) / 2 : ℕ) : ℤ))
          ((k_bullet : ℤ) - (ghostIwahoriKmin p a s ((m : ℤ) + (h : ℤ)) : ℤ)) := by
    have h1_iff : d_ur < (N : ℤ) - (h : ℤ) + 1 ↔
        (k_bullet : ℤ) - ghostUnramifiedKmax p a s ((m : ℤ) - (h : ℤ) + 1) ≤ (x : ℤ) := by
      have hkm := unramifiedClassicalRank_lt_iff_le_ghostUnramifiedKmax hp ha1 ha2 hs kp
        ((N : ℤ) - (h : ℤ) + 1)
      rw [show (N : ℤ) - (h : ℤ) + 1 - 1 = (m : ℤ) - (h : ℤ) + 1 by dsimp [m]; omega] at hkm
      dsimp [d_ur]; rw [hkm, hkp_cast]; omega
    have h2_iff : (m : ℤ) + (h : ℤ) < d_iw - d_ur ↔
        (x : ℤ) ≤ (k_bullet : ℤ) - (ghostIwahoriKmin p a s ((m : ℤ) + (h : ℤ)) : ℤ) := by
      have hkm := ghostIwahoriKmin_le_iff hp ha1 ha2 hs ((m : ℤ) + (h : ℤ)) kp
      dsimp [d_iw, d_ur] at hkm ⊢; rw [← hkm]; omega
    have h3_iff : (h : ℤ) ≤ (d_iw - d_ur - (N : ℤ)) - ((j : ℤ) - d_ur) ↔
        (x : ℤ) ≤ vm + (((r - h : ℕ) / 2 : ℕ) : ℤ) := by
      dsimp [d_iw, vm, m, r]; rw [hkp_cast]; omega
    rw [le_min_iff, ← h1_iff, ← h2_iff, ← h3_iff, hgeN, hgej]
    by_cases hj0 : j = 0
    · subst hj0; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; dsimp [m, r]; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)]; dsimp [m, r]; omega
  have hneg_iff : (h : ℤ) ≤ (ghostExp p a s j kp : ℤ) - (ghostExp p a s N kp : ℤ) ↔
      h ≤ j ∧
        max (vm + 1 + (((r + h - 1 : ℕ) / 2 : ℕ) : ℤ))
          ((k_bullet : ℤ) - ghostUnramifiedKmax p a s ((j : ℤ) - (h : ℤ))) ≤ (x : ℤ) ∧
        (x : ℤ) ≤ (k_bullet : ℤ) - (ghostIwahoriKmin p a s ((j : ℤ) + (h : ℤ) - 1) : ℤ) := by
    have h1_iff : d_ur < (j : ℤ) - (h : ℤ) + 1 ↔
        (k_bullet : ℤ) - ghostUnramifiedKmax p a s ((j : ℤ) - (h : ℤ)) ≤ (x : ℤ) := by
      have hkm := unramifiedClassicalRank_lt_iff_le_ghostUnramifiedKmax hp ha1 ha2 hs kp
        ((j : ℤ) - (h : ℤ) + 1)
      rw [show (j : ℤ) - (h : ℤ) + 1 - 1 = (j : ℤ) - (h : ℤ) by ring] at hkm
      dsimp [d_ur]; rw [hkm, hkp_cast]; omega
    have h2_iff : (j : ℤ) + (h : ℤ) - 1 < d_iw - d_ur ↔
        (x : ℤ) ≤ (k_bullet : ℤ) - (ghostIwahoriKmin p a s ((j : ℤ) + (h : ℤ) - 1) : ℤ) := by
      have hkm := ghostIwahoriKmin_le_iff hp ha1 ha2 hs ((j : ℤ) + (h : ℤ) - 1) kp
      dsimp [d_iw, d_ur] at hkm ⊢; rw [← hkm]; omega
    have h3_iff : (h : ℤ) ≤ ((j : ℤ) - d_ur) - (d_iw - d_ur - (N : ℤ)) ↔
        vm + 1 + (((r + h - 1 : ℕ) / 2 : ℕ) : ℤ) ≤ (x : ℤ) := by
      dsimp [d_iw, vm, m, r]; rw [hkp_cast]; omega
    rw [max_le_iff, ← h1_iff, ← h2_iff, ← h3_iff, hgeN, hgej]
    by_cases hj0 : j = 0
    · subst hj0; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)]; omega
  simp only [hpos_iff, hneg_iff]

/-- Integer interval weight `(B - A + 1) + (v_p(B.toNat!) - v_p((A - 1).toNat!))` for `A ≤ B`
(and `0` otherwise), which equals `∑_{x = A}^B (1 + v_p(x))` whenever `1 ≤ A ≤ B`. -/
def ghostIntervalWeight (p : ℕ) (A B : ℤ) : ℤ :=
  if A ≤ B then
    (B - A + 1) +
      ((ghostPadicFactorialVal p B.toNat : ℤ) - (ghostPadicFactorialVal p (A - 1).toNat : ℤ))
  else 0

/-- Evaluation of `ghostIntervalWeight p A B` when `A ≤ B`. -/
theorem ghostIntervalWeight_eq_of_le (p : ℕ) {A B : ℤ} (h : A ≤ B) :
    ghostIntervalWeight p A B =
      (B - A + 1) +
        ((ghostPadicFactorialVal p B.toNat : ℤ) - (ghostPadicFactorialVal p (A - 1).toNat : ℤ)) :=
  ite_eq_left h

/-- Vanishing of `ghostIntervalWeight p A B` when `B < A`. -/
theorem ghostIntervalWeight_eq_zero_of_lt (p : ℕ) {A B : ℤ} (h : B < A) :
    ghostIntervalWeight p A B = 0 :=
  ite_eq_right (not_le.mpr h)

private lemma sum_Icc_ite_eq_ghostIntervalWeight (p : ℕ) {k_bullet : ℕ} {A B : ℤ}
    (hA1 : 1 ≤ A) (hBk : B ≤ (k_bullet : ℤ)) :
    (∑ x ∈ Finset.Icc 1 k_bullet,
      (if A ≤ (x : ℤ) ∧ (x : ℤ) ≤ B then (1 : ℤ) else 0) * ((1 + x.factorization p : ℕ) : ℤ)) =
      ghostIntervalWeight p A B := by
  unfold ghostIntervalWeight
  by_cases hAB : A ≤ B
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hAB h)]
    have hfilt : (Finset.Icc 1 k_bullet).filter (fun x : ℕ ↦ A ≤ (x : ℤ) ∧ (x : ℤ) ≤ B) =
        Finset.Icc A.toNat B.toNat := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have hrw :
        (∑ x ∈ Finset.Icc 1 k_bullet,
          (if A ≤ (x : ℤ) ∧ (x : ℤ) ≤ B then (1 : ℤ) else 0) *
            ((1 + x.factorization p : ℕ) : ℤ)) =
        ∑ x ∈ (Finset.Icc 1 k_bullet).filter (fun x : ℕ ↦ A ≤ (x : ℤ) ∧ (x : ℤ) ≤ B),
          ((1 + x.factorization p : ℕ) : ℤ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
    rw [hrw, hfilt,
      show (∑ x ∈ Finset.Icc A.toNat B.toNat, ((1 + x.factorization p : ℕ) : ℤ)) =
        ((∑ x ∈ Finset.Icc A.toNat B.toNat, (1 + x.factorization p) : ℕ) : ℤ) by push_cast; rfl,
      sum_Icc_one_add_factorization p (by omega) (by omega)]
    have hmono := ghostPadicFactorialVal_mono p (by omega : A.toNat - 1 ≤ B.toNat)
    rw [show A.toNat - 1 = (A - 1).toNat by omega] at hmono ⊢; omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hAB)]
    exact Finset.sum_eq_zero fun x _ ↦ by
      rw [ite_eq_right_iff.mpr (by omega), zero_mul]

/-- Nonnegativity of `ghostIntervalWeight p A B` for `1 ≤ A`. -/
theorem ghostIntervalWeight_nonneg (p : ℕ) {A B : ℤ} (hA : 1 ≤ A) :
    0 ≤ ghostIntervalWeight p A B := by
  unfold ghostIntervalWeight; split_ifs with hAB
  · have := ghostPadicFactorialVal_mono p (by omega : (A - 1).toNat ≤ B.toNat); omega
  · rfl

/-- Monotonicity of `ghostIntervalWeight p A B` in its right endpoint `B`. -/
@[gcongr]
theorem ghostIntervalWeight_mono_right (p : ℕ) {A B₁ B₂ : ℤ} (hA : 1 ≤ A) (hB : B₁ ≤ B₂) :
    ghostIntervalWeight p A B₁ ≤ ghostIntervalWeight p A B₂ := by
  unfold ghostIntervalWeight; split_ifs with h1 h2
  · have := ghostPadicFactorialVal_mono p (by omega : B₁.toNat ≤ B₂.toNat); omega
  · omega
  · have := ghostPadicFactorialVal_mono p (by omega : (A - 1).toNat ≤ B₂.toNat); omega
  · rfl

/-- Horizontal layer decomposition of `v_p(g_N(w_k)) - v_p(g_j(w_k))` via `ghostIntervalWeight`. -/
theorem ghostVal_sub_eq_sum_layers {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k_bullet N j : ℕ}
    (hN : unramifiedClassicalRank p a s k_bullet = (N : ℤ)) (hN1 : 1 ≤ N) (hj : j < N) :
    let m : ℕ := N - 1
    let r : ℕ := N - j
    let vm : ℤ := (k_bullet : ℤ) - ((m : ℤ) + deltaShift p a s)
    (∑ x ∈ Finset.Icc 1 k_bullet,
        (ghostExp p a s N (k_bullet - x) : ℤ) * ((1 + x.factorization p : ℕ) : ℤ)) -
      (∑ x ∈ Finset.Icc 1 k_bullet,
        (ghostExp p a s j (k_bullet - x) : ℤ) * ((1 + x.factorization p : ℕ) : ℤ)) =
    ∑ h ∈ Finset.Icc 1 r,
      (ghostIntervalWeight p ((k_bullet : ℤ) - ghostUnramifiedKmax p a s ((m : ℤ) - (h : ℤ) + 1))
          (min (vm + (((r - h : ℕ) / 2 : ℕ) : ℤ))
            ((k_bullet : ℤ) - (ghostIwahoriKmin p a s ((m : ℤ) + (h : ℤ)) : ℤ))) -
       if h ≤ j then
         ghostIntervalWeight p
           (max (vm + 1 + (((r + h - 1 : ℕ) / 2 : ℕ) : ℤ))
             ((k_bullet : ℤ) - ghostUnramifiedKmax p a s ((j : ℤ) - (h : ℤ))))
           ((k_bullet : ℤ) - (ghostIwahoriKmin p a s ((j : ℤ) + (h : ℤ) - 1) : ℤ))
       else 0) := by
  intro m r vm
  have ⟨hkt_gt, _⟩ := ghostUnramifiedKmax_lt_of_rank_eq hp ha1 ha2 hs hN
  rw [← Finset.sum_sub_distrib]
  have hrw1 : ∀ x ∈ Finset.Icc 1 k_bullet,
      (ghostExp p a s N (k_bullet - x) : ℤ) * ((1 + x.factorization p : ℕ) : ℤ) -
        (ghostExp p a s j (k_bullet - x) : ℤ) * ((1 + x.factorization p : ℕ) : ℤ) =
      ∑ h ∈ Finset.Icc 1 r,
        (((if (k_bullet : ℤ) - ghostUnramifiedKmax p a s ((m : ℤ) - (h : ℤ) + 1) ≤ (x : ℤ) ∧
              (x : ℤ) ≤ min (vm + (((r - h : ℕ) / 2 : ℕ) : ℤ))
                ((k_bullet : ℤ) - (ghostIwahoriKmin p a s ((m : ℤ) + (h : ℤ)) : ℤ))
              then (1 : ℤ) else 0) *
            ((1 + x.factorization p : ℕ) : ℤ)) -
         ((if h ≤ j ∧
              max (vm + 1 + (((r + h - 1 : ℕ) / 2 : ℕ) : ℤ))
                ((k_bullet : ℤ) - ghostUnramifiedKmax p a s ((j : ℤ) - (h : ℤ))) ≤ (x : ℤ) ∧
              (x : ℤ) ≤ (k_bullet : ℤ) -
                (ghostIwahoriKmin p a s ((j : ℤ) + (h : ℤ) - 1) : ℤ) then (1 : ℤ)
          else 0) * ((1 + x.factorization p : ℕ) : ℤ))) := by
    intro x hx
    have ⟨_, hxb⟩ := Finset.mem_Icc.mp hx
    have hpt := ghostExp_sub_pointwise_layers hp ha1 ha2 hs hN1 hj hxb
    calc
      _ = ((ghostExp p a s N (k_bullet - x) : ℤ) - (ghostExp p a s j (k_bullet - x) : ℤ)) *
            ((1 + x.factorization p : ℕ) : ℤ) := by ring
      _ = _ := by rw [hpt, Finset.sum_mul]; exact Finset.sum_congr rfl fun h _ ↦ by ring
  rw [Finset.sum_congr rfl hrw1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  have ⟨hh1, _⟩ := Finset.mem_Icc.mp hh
  rw [Finset.sum_sub_distrib]
  have hA1 : 1 ≤ (k_bullet : ℤ) - ghostUnramifiedKmax p a s ((m : ℤ) - (h : ℤ) + 1) := by
    have hle : ghostUnramifiedKmax p a s ((m : ℤ) - (h : ℤ) + 1) ≤
        ghostUnramifiedKmax p a s ((N : ℤ) - 1) := by
      rcases eq_or_lt_of_le (by dsimp [m]; omega : (m : ℤ) - (h : ℤ) + 1 ≤ (N : ℤ) - 1) with
        heq | hlt
      · rw [heq]
      · exact (ghostUnramifiedKmax_strictMono hp ha1 ha2 hs hlt).le
    omega
  rw [sum_Icc_ite_eq_ghostIntervalWeight p hA1 ((min_le_right _ _).trans (by omega))]
  congr 1
  by_cases hhj : h ≤ j
  · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hhj hc)]
    have hC1 : 1 ≤ max (vm + 1 + (((r + h - 1 : ℕ) / 2 : ℕ) : ℤ))
        ((k_bullet : ℤ) - ghostUnramifiedKmax p a s ((j : ℤ) - (h : ℤ))) :=
      le_trans (by
        have := (ghostUnramifiedKmax_strictMono hp ha1 ha2 hs
          (by omega : (j : ℤ) - (h : ℤ) < (N : ℤ) - 1)).le
        omega) (le_max_right _ _)
    have hcond : ∀ x ∈ Finset.Icc 1 k_bullet,
        (if h ≤ j ∧
            max (vm + 1 + (((r + h - 1 : ℕ) / 2 : ℕ) : ℤ))
              ((k_bullet : ℤ) - ghostUnramifiedKmax p a s ((j : ℤ) - (h : ℤ))) ≤ (x : ℤ) ∧
            (x : ℤ) ≤ (k_bullet : ℤ) -
              (ghostIwahoriKmin p a s ((j : ℤ) + (h : ℤ) - 1) : ℤ) then (1 : ℤ)
         else 0) * ((1 + x.factorization p : ℕ) : ℤ) =
        (if max (vm + 1 + (((r + h - 1 : ℕ) / 2 : ℕ) : ℤ))
              ((k_bullet : ℤ) - ghostUnramifiedKmax p a s ((j : ℤ) - (h : ℤ))) ≤ (x : ℤ) ∧
            (x : ℤ) ≤ (k_bullet : ℤ) -
              (ghostIwahoriKmin p a s ((j : ℤ) + (h : ℤ) - 1) : ℤ) then (1 : ℤ)
         else 0) * ((1 + x.factorization p : ℕ) : ℤ) := fun x _ ↦ by simp only [hhj, true_and]
    rw [Finset.sum_congr rfl hcond, sum_Icc_ite_eq_ghostIntervalWeight p hC1 (by omega)]
  · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hhj)]
    exact Finset.sum_eq_zero fun x _ ↦ by simp [hhj]

/-! ### 6. Step D, Case 2 (`8 * j > 3 * N`): Per-layer bound -/

private lemma endpoint_lemma {p a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k_bullet N j h : ℕ}
    (hN : unramifiedClassicalRank p a s k_bullet = (N : ℤ)) (hN1 : 1 ≤ N)
    (hj1 : 1 ≤ j) (hjN : j < N) (hh1 : 1 ≤ h) (hhr : h ≤ N - j) :
    let m : ℕ := N - 1
    let r : ℕ := N - j
    let Bu : ℤ := (k_bullet : ℤ) - ((m : ℤ) + deltaShift p a s) + (((r - h : ℕ) / 2 : ℕ) : ℤ)
    let sgn : ℤ := (((r - h : ℕ) % 2 : ℕ) : ℤ)
    Bu + (Bu + sgn) / (p : ℤ) ≤
      (k_bullet : ℤ) - (ghostIwahoriKmin p a s ((j : ℤ) + (h : ℤ) - 1) : ℤ) := by
  intro m r Bu sgn
  have ⟨hd0, hd1⟩ := ghostDeltaShift_bounds (a := a) hp hs
  have ⟨_, ht1_le, _, _, _ht2_le⟩ := ghostUrShift_relations hp ha1 ha2 hs
  set Q : ℤ := (Bu + sgn) / (p : ℤ)
  set R : ℤ := (Bu + sgn) % (p : ℤ)
  have hQR : (p : ℤ) * Q + R = Bu + sgn := by
    dsimp [Q, R]; linarith [Int.emod_def (Bu + sgn) (p : ℤ)]
  have hR0 : 0 ≤ R := Int.emod_nonneg (Bu + sgn) (by omega)
  have _hRp : R < (p : ℤ) := Int.emod_lt_of_pos (Bu + sgn) (by omega)
  set K : ℤ := (k_bullet : ℤ) - Bu - Q
  have hkb_eq : (k_bullet : ℤ) = (K + R - sgn) + Q * ((p : ℤ) + 1) := by dsimp [K]; linarith
  have hdur_K : durInt p a s K ≤ (N : ℤ) + sgn - 2 * Q := by
    have hdur_shift : durInt p a s (K + R - sgn) = (N : ℤ) - 2 * Q := by
      have h1 := durInt_add_mul (p := p) (a := a) (s := s) (K + R - sgn) Q
      rw [← hkb_eq, durInt_ofNat, hN] at h1; omega
    by_cases hRs : sgn ≤ R
    · have := durInt_mono (p := p) (a := a) (s := s) (by omega : K ≤ K + R - sgn)
      dsimp [sgn] at *; omega
    · have hKeq : K = (K + R - sgn) + 1 := by dsimp [sgn] at *; omega
      have hsucc := durInt_succ_le hp ha1 ha2 hs (K + R - sgn)
      rw [← hKeq] at hsucc; dsimp [sgn] at *; omega
  have hfK : (j : ℤ) + (h : ℤ) - 1 < 2 * K + 2 - 2 * deltaShift p a s - durInt p a s K := by
    have hrh : 2 * (((r - h : ℕ) / 2 : ℕ) : ℤ) + sgn = (r : ℤ) - (h : ℤ) := by dsimp [sgn]; omega
    have hm_cast : (m : ℤ) = (N : ℤ) - 1 := by dsimp [m]; omega
    have hr_cast : (r : ℤ) = (N : ℤ) - (j : ℤ) := by dsimp [r]; omega
    have _hK_val : K = (m : ℤ) + deltaShift p a s - (((r - h : ℕ) / 2 : ℕ) : ℤ) - Q := by
      dsimp [K, Bu]; ring
    linarith
  have hf_m1 : 2 * (-1 : ℤ) + 2 - 2 * deltaShift p a s - durInt p a s (-1) ≤ 1 := by
    have hd_m1 : -1 ≤ durInt p a s (-1) := by
      unfold durInt
      have := Int.le_ediv_of_mul_le (by omega : (0 : ℤ) < (p : ℤ) + 1)
        (by omega : (-1) * ((p : ℤ) + 1) ≤ -1 - urShift1 p a s)
      have := Int.le_ediv_of_mul_le (by omega : (0 : ℤ) < (p : ℤ) + 1)
        (by omega : (-2) * ((p : ℤ) + 1) ≤ -1 - urShift2 p a s)
      omega
    omega
  have hK_nn : 0 ≤ K := by
    by_contra hneg
    have hf_le : 2 * K + 2 - 2 * deltaShift p a s - durInt p a s K ≤
        2 * (-1 : ℤ) + 2 - 2 * deltaShift p a s - durInt p a s (-1) := by
      rcases eq_or_lt_of_le (by omega : K ≤ -1) with heq | hlt
      · rw [heq]
      · exact (iwSubDur_strictMono hp ha1 ha2 hs hlt).le
    omega
  have hkmin_le : ghostIwahoriKmin p a s ((j : ℤ) + (h : ℤ) - 1) ≤ K.toNat := by
    rw [ghostIwahoriKmin_le_iff hp ha1 ha2 hs, ← durInt_ofNat, Int.toNat_of_nonneg hK_nn]; exact hfK
  dsimp [K] at *; omega

private lemma pow_ge_succ_mul {p h : ℕ} (hp : 7 ≤ p) (hh : 2 ≤ h) : (p + 1) * h ≤ p ^ h := by
  induction h with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk; rw [pow_two]; nlinarith
    · have hih := ih (by omega)
      have hk2 : 2 ≤ k := by omega
      have hstep : (p + 1) * (k + 1) ≤ p * ((p + 1) * k) := by
        have : (p + 1) * (k + 1) ≤ (p + 1) * (p * k) :=
          Nat.mul_le_mul_left (p + 1) (by nlinarith)
        linarith
      rw [pow_succ']
      exact hstep.trans (Nat.mul_le_mul_left p hih)

private lemma subcase23_carry_sum_le {p h r Bu_n Dh_n Ah1_n Ch1_n : ℕ} [Fact p.Prime]
    (hp : 7 ≤ p) (hh1 : 1 ≤ h) (hAh_ge : 2 ≤ h → (h - 1) + (r - h) % 2 ≤ Ah1_n)
    (hCh_eq : Ch1_n = Bu_n + ((h - 1) + (r - h) % 2))
    (hDh_ge : Bu_n + (Bu_n + (r - h) % 2) / p ≤ Dh_n) {K : ℕ}
    (hBu_ltK : Bu_n < p ^ K) (hDh_ltK : Dh_n < p ^ K)
    (hCh_ltK : Ch1_n < p ^ K) (hAh_ltK : Ah1_n < p ^ K) :
    ((ghostPadicFactorialVal p Bu_n : ℤ) - (ghostPadicFactorialVal p Ah1_n : ℤ)) -
        ((ghostPadicFactorialVal p Dh_n : ℤ) - (ghostPadicFactorialVal p Ch1_n : ℤ)) ≤
      ((Bu_n / p : ℕ) : ℤ) + ((h - 1 : ℕ) : ℤ) := by
  have hp_prime : p.Prime := Fact.out
  set delta2 : ℕ := (h - 1) + (r - h) % 2
  set sgn_n : ℕ := (r - h) % 2
  have hvp_Bu : (ghostPadicFactorialVal p Bu_n : ℤ) =
      ((Bu_n / p : ℕ) : ℤ) + ∑ e ∈ Finset.Ico 1 K, ((Bu_n / p ^ (e + 1) : ℕ) : ℤ) := by
    rw [ghostPadicFactorialVal_rec,
      ghostPadicFactorialVal_eq_sum_div (lt_of_le_of_lt (Nat.div_le_self _ _) hBu_ltK),
      Nat.cast_add, Nat.cast_sum]
    congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
  set Q : ℕ → ℤ := fun e ↦
    ((Bu_n / p ^ (e + 1) : ℕ) : ℤ) + ((Ch1_n / p ^ e : ℕ) : ℤ) -
      ((Dh_n / p ^ e : ℕ) : ℤ) - ((Ah1_n / p ^ e : ℕ) : ℤ)
  have hvp_diff : ((ghostPadicFactorialVal p Bu_n : ℤ) - (ghostPadicFactorialVal p Ah1_n : ℤ)) -
      ((ghostPadicFactorialVal p Dh_n : ℤ) - (ghostPadicFactorialVal p Ch1_n : ℤ)) =
      ((Bu_n / p : ℕ) : ℤ) + ∑ e ∈ Finset.Ico 1 K, Q e := by
    rw [hvp_Bu, ghostPadicFactorialVal_eq_sum_div hAh_ltK,
      ghostPadicFactorialVal_eq_sum_div hDh_ltK, ghostPadicFactorialVal_eq_sum_div hCh_ltK,
      Nat.cast_sum, Nat.cast_sum, Nat.cast_sum]
    have hsumQ : ∑ e ∈ Finset.Ico 1 K, Q e =
        (∑ e ∈ Finset.Ico 1 K, ((Bu_n / p ^ (e + 1) : ℕ) : ℤ)) +
          (∑ e ∈ Finset.Ico 1 K, ((Ch1_n / p ^ e : ℕ) : ℤ)) -
          (∑ e ∈ Finset.Ico 1 K, ((Dh_n / p ^ e : ℕ) : ℤ)) -
          (∑ e ∈ Finset.Ico 1 K, ((Ah1_n / p ^ e : ℕ) : ℤ)) := by
      simp only [Q, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith
  have hQ_bound : ∀ e : ℕ, 1 ≤ e →
      let rem : ℕ := Bu_n % p ^ (e + 1)
      Q e ≤ (((rem + delta2) / p ^ e : ℕ) : ℤ) -
        (((rem + (rem + sgn_n) / p) / p ^ e : ℕ) : ℤ) -
        ((Ah1_n / p ^ e : ℕ) : ℤ) := by
    intro e _ rem
    have hpe_pos : 0 < p ^ e := pow_pos hp_prime.pos e
    have hpe1_eq : p ^ (e + 1) = p * p ^ e := by rw [pow_succ']
    set q : ℕ := Bu_n / p ^ (e + 1)
    have hBu_split : Bu_n = q * p ^ (e + 1) + rem := by
      dsimp [q, rem]; rw [mul_comm]; exact (Nat.div_add_mod Bu_n (p ^ (e + 1))).symm
    have hCh_div : Ch1_n / p ^ e = p * q + (rem + delta2) / p ^ e := by
      rw [hCh_eq, hBu_split, hpe1_eq,
        show q * (p * p ^ e) + rem + delta2 = (rem + delta2) + (p * q) * p ^ e by ring,
        Nat.add_mul_div_right _ _ hpe_pos]; ring
    have hBu_sgn_div : (Bu_n + sgn_n) / p = q * p ^ e + (rem + sgn_n) / p := by
      rw [hBu_split, hpe1_eq,
        show q * (p * p ^ e) + rem + sgn_n = (rem + sgn_n) + (q * p ^ e) * p by ring,
        Nat.add_mul_div_right _ _ hp_prime.pos]; ring
    have hDh_div : (p + 1) * q + (rem + (rem + sgn_n) / p) / p ^ e ≤ Dh_n / p ^ e := by
      have hge : (p + 1) * q * p ^ e + (rem + (rem + sgn_n) / p) ≤ Dh_n := by
        have : Bu_n + (Bu_n + sgn_n) / p = (p + 1) * q * p ^ e + (rem + (rem + sgn_n) / p) := by
          rw [hBu_sgn_div, hBu_split, hpe1_eq]; ring
        omega
      calc (p + 1) * q + (rem + (rem + sgn_n) / p) / p ^ e
          = ((rem + (rem + sgn_n) / p) + ((p + 1) * q) * p ^ e) / p ^ e := by
              rw [Nat.add_mul_div_right _ _ hpe_pos]; ring
        _ ≤ Dh_n / p ^ e := Nat.div_le_div_right (by linarith)
    have hQ_eq : Q e = (q : ℤ) + ((p * q + (rem + delta2) / p ^ e : ℕ) : ℤ) -
        ((Dh_n / p ^ e : ℕ) : ℤ) - ((Ah1_n / p ^ e : ℕ) : ℤ) := by
      have h1 : ((Ch1_n / p ^ e : ℕ) : ℤ) = ((p * q + (rem + delta2) / p ^ e : ℕ) : ℤ) :=
        congrArg Nat.cast hCh_div
      change (q : ℤ) + ((Ch1_n / p ^ e : ℕ) : ℤ) - ((Dh_n / p ^ e : ℕ) : ℤ) -
        ((Ah1_n / p ^ e : ℕ) : ℤ) = _
      rw [h1]
    have hDh_z : (((p + 1) * q + (rem + (rem + sgn_n) / p) / p ^ e : ℕ) : ℤ) ≤
        ((Dh_n / p ^ e : ℕ) : ℤ) := by exact_mod_cast hDh_div
    rw [hQ_eq]; push_cast at hDh_z ⊢; linarith
  rw [hvp_diff]; suffices hsum : ∑ e ∈ Finset.Ico 1 K, Q e ≤ ((h - 1 : ℕ) : ℤ) by linarith
  by_cases hh_one : h = 1
  · subst hh_one; simp only [Nat.sub_self, Nat.cast_zero]
    refine Finset.sum_nonpos fun e he ↦ ?_
    have he1 : 1 ≤ e := (Finset.mem_Ico.mp he).1
    have hQb := hQ_bound e he1; dsimp only at hQb
    have hpe_ge_p : p ≤ p ^ e := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right hp_prime.pos he1
    set rem := Bu_n % p ^ (e + 1)
    have hd2_eq : delta2 = sgn_n := by dsimp [delta2, sgn_n]; omega
    rw [hd2_eq] at hQb
    have hle_nat : (rem + sgn_n) / p ^ e ≤ (rem + (rem + sgn_n) / p) / p ^ e := by
      rcases (by dsimp [sgn_n]; omega : sgn_n = 0 ∨ sgn_n = 1) with hs0 | hs1
      · rw [hs0, add_zero]; exact Nat.div_le_div_right (Nat.le_add_right rem (rem / p))
      · rw [hs1]
        by_cases hrem : rem + 1 < p
        · rw [Nat.div_eq_of_lt (lt_of_lt_of_le hrem hpe_ge_p)]; exact Nat.zero_le _
        · have hge1 : 1 ≤ (rem + 1) / p := (Nat.le_div_iff_mul_le hp_prime.pos).mpr (by omega)
          exact Nat.div_le_div_right (by omega)
    have hle_z : (((rem + sgn_n) / p ^ e : ℕ) : ℤ) ≤
        (((rem + (rem + sgn_n) / p) / p ^ e : ℕ) : ℤ) := by exact_mod_cast hle_nat
    have _hnn : (0 : ℤ) ≤ ((Ah1_n / p ^ e : ℕ) : ℤ) := Nat.cast_nonneg _
    linarith
  · have hh2 : 2 ≤ h := by omega
    have hQ_le_one : ∀ e : ℕ, 1 ≤ e → Q e ≤ 1 := by
      intro e he1
      have hQb := hQ_bound e he1; dsimp only at hQb
      set rem : ℕ := Bu_n % p ^ (e + 1)
      have hpe_pos : 0 < p ^ e := pow_pos hp_prime.pos e
      have hadd_div : (rem + delta2) / p ^ e ≤ rem / p ^ e + delta2 / p ^ e + 1 := by
        have := Nat.div_add_mod rem (p ^ e); have := Nat.div_add_mod delta2 (p ^ e)
        have := Nat.mod_lt rem hpe_pos; have := Nat.mod_lt delta2 hpe_pos
        have := (Nat.div_lt_iff_lt_mul hpe_pos).mpr
          (by nlinarith : rem + delta2 < (rem / p ^ e + delta2 / p ^ e + 2) * p ^ e)
        omega
      have h1 : rem / p ^ e ≤ (rem + (rem + sgn_n) / p) / p ^ e :=
        Nat.div_le_div_right (Nat.le_add_right rem _)
      have h2 : delta2 / p ^ e ≤ Ah1_n / p ^ e := Nat.div_le_div_right (hAh_ge hh2)
      have h3 : (rem + delta2) / p ^ e ≤ (rem + (rem + sgn_n) / p) / p ^ e + Ah1_n / p ^ e + 1 :=
        by omega
      have h3z : (((rem + delta2) / p ^ e : ℕ) : ℤ) ≤
          (((rem + (rem + sgn_n) / p) / p ^ e : ℕ) : ℤ) + ((Ah1_n / p ^ e : ℕ) : ℤ) + 1 := by
        exact_mod_cast h3
      linarith
    have hQ_le_zero : ∀ e : ℕ, h ≤ e → Q e ≤ 0 := by
      intro e heh
      have hQb := hQ_bound e (by omega); dsimp only at hQb
      set rem : ℕ := Bu_n % p ^ (e + 1)
      have hpe_ge : (p + 1) * h ≤ p ^ e :=
        (pow_ge_succ_mul hp hh2).trans (Nat.pow_le_pow_right hp_prime.pos heh)
      have hle_nat : (rem + delta2) / p ^ e ≤ (rem + (rem + sgn_n) / p) / p ^ e := by
        by_cases h1 : delta2 ≤ (rem + sgn_n) / p
        · exact Nat.div_le_div_right (by omega)
        · have hlt_div : (rem + sgn_n) / p < delta2 := Nat.lt_of_not_ge h1
          have hrem_bd : rem + sgn_n < delta2 * p :=
            (Nat.div_lt_iff_lt_mul hp_prime.pos).mp hlt_div
          have hd2_le : delta2 ≤ h := by dsimp [delta2, sgn_n]; omega
          have hlt_pe : rem + delta2 < p ^ e := by nlinarith
          rw [Nat.div_eq_of_lt hlt_pe]; exact Nat.zero_le _
      have hle_z : (((rem + delta2) / p ^ e : ℕ) : ℤ) ≤
          (((rem + (rem + sgn_n) / p) / p ^ e : ℕ) : ℤ) := by exact_mod_cast hle_nat
      have _hnn : (0 : ℤ) ≤ ((Ah1_n / p ^ e : ℕ) : ℤ) := Nat.cast_nonneg _
      linarith
    calc ∑ e ∈ Finset.Ico 1 K, Q e
        ≤ ∑ e ∈ Finset.Ico 1 K, (if e < h then (1 : ℤ) else 0) :=
          Finset.sum_le_sum fun e he ↦ by
            split_ifs with hlt
            · exact hQ_le_one e (Finset.mem_Ico.mp he).1
            · exact hQ_le_zero e (by omega)
      _ = (((Finset.Ico 1 K).filter (fun e ↦ e < h)).card : ℤ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((Finset.Ico 1 h).card : ℤ) := by
          exact_mod_cast Finset.card_le_card (fun e he ↦ by
            simp only [Finset.mem_filter, Finset.mem_Ico] at he ⊢; omega)
      _ = ((h - 1 : ℕ) : ℤ) := by rw [Nat.card_Ico]

/-- Per-layer carry-cancellation upper bound when the negative layer lower endpoint
equals the midpoint shift. -/
theorem ghostLayerDecomp_subcase23_le {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k_bullet N j h : ℕ}
    (hN : unramifiedClassicalRank p a s k_bullet = (N : ℤ)) (hN1 : 1 ≤ N)
    (hj1 : 1 ≤ j) (hjN : j < N) (hh1 : 1 ≤ h) (hhr : h ≤ N - j)
    (hAh_le : (k_bullet : ℤ) - ghostUnramifiedKmax p a s (((N - 1 : ℕ) : ℤ) - (h : ℤ) + 1) ≤
      (k_bullet : ℤ) - (((N - 1 : ℕ) : ℤ) + deltaShift p a s) + ((((N - j) - h) / 2 : ℕ) : ℤ))
    (hCh_eq : (k_bullet : ℤ) - ghostUnramifiedKmax p a s ((j : ℤ) - (h : ℤ)) ≤
      (k_bullet : ℤ) - (((N - 1 : ℕ) : ℤ) + deltaShift p a s) + 1 +
        ((((N - j) + h - 1) / 2 : ℕ) : ℤ)) :
    let m : ℕ := N - 1
    let r : ℕ := N - j
    let vm : ℤ := (k_bullet : ℤ) - ((m : ℤ) + deltaShift p a s)
    let B : ℤ := ghostUnramifiedKmax p a s (m : ℤ) - ((m : ℤ) + deltaShift p a s) + 1
    ghostIntervalWeight p ((k_bullet : ℤ) - ghostUnramifiedKmax p a s ((m : ℤ) - (h : ℤ) + 1))
        (min (vm + (((r - h : ℕ) / 2 : ℕ) : ℤ))
          ((k_bullet : ℤ) - (ghostIwahoriKmin p a s ((m : ℤ) + (h : ℤ)) : ℤ))) -
      ghostIntervalWeight p
        (max (vm + 1 + (((r + h - 1 : ℕ) / 2 : ℕ) : ℤ))
          ((k_bullet : ℤ) - ghostUnramifiedKmax p a s ((j : ℤ) - (h : ℤ))))
        ((k_bullet : ℤ) - (ghostIwahoriKmin p a s ((j : ℤ) + (h : ℤ) - 1) : ℤ)) ≤
      B + (((r - h + 1 : ℕ) / 2 : ℕ) : ℤ) - ((h : ℤ) - 1) := by
  intro m r vm B
  have hp_prime : p.Prime := Fact.out
  have ⟨hkt_gt, _⟩ := ghostUnramifiedKmax_lt_of_rank_eq hp ha1 ha2 hs hN
  have hm_cast : (m : ℤ) = (N : ℤ) - 1 := by dsimp [m]; omega
  set Ah : ℤ := (k_bullet : ℤ) - ghostUnramifiedKmax p a s ((m : ℤ) - (h : ℤ) + 1)
  set Bu : ℤ := vm + (((r - h : ℕ) / 2 : ℕ) : ℤ)
  set Ch : ℤ := vm + 1 + (((r + h - 1 : ℕ) / 2 : ℕ) : ℤ)
  set Dh : ℤ := (k_bullet : ℤ) - (ghostIwahoriKmin p a s ((j : ℤ) + (h : ℤ) - 1) : ℤ)
  set delta_h : ℤ :=
    ghostUnramifiedKmax p a s (m : ℤ) - ghostUnramifiedKmax p a s ((m : ℤ) - (h : ℤ) + 1)
  set sgn : ℤ := (((r - h : ℕ) % 2 : ℕ) : ℤ)
  have hkt_m : ghostUnramifiedKmax p a s (m : ℤ) < (k_bullet : ℤ) := by rwa [hm_cast]
  have hAh_ge1 : 1 ≤ Ah := by
    have hle : ghostUnramifiedKmax p a s ((m : ℤ) - (h : ℤ) + 1) ≤
        ghostUnramifiedKmax p a s (m : ℤ) := by
      rcases eq_or_lt_of_le (by omega : (m : ℤ) - (h : ℤ) + 1 ≤ (m : ℤ)) with heq | hlt
      · rw [heq]
      · exact (ghostUnramifiedKmax_strictMono hp ha1 ha2 hs hlt).le
    dsimp [Ah]; linarith
  have hdelta_ge : 3 * ((h : ℤ) - 1) ≤ delta_h := by
    have hsub := ghostUnramifiedKmax_sub_ge_three_mul hp ha1 ha2 hs (m : ℤ) (h - 1)
    rw [show (m : ℤ) - ((h - 1 : ℕ) : ℤ) = (m : ℤ) - (h : ℤ) + 1 by omega] at hsub
    dsimp [delta_h]; omega
  have hBu_nn : 0 ≤ Bu := by omega
  have hBu_eq : (Bu.toNat : ℤ) = Bu := Int.toNat_of_nonneg hBu_nn
  have hBu_sub_Ah : Bu - Ah + 1 = B + (((r - h : ℕ) / 2 : ℕ) : ℤ) - delta_h := by
    dsimp [Bu, Ah, B, vm, delta_h]; ring
  have hCh_sub_Bu : Ch - 1 - Bu = (h : ℤ) - 1 + sgn := by dsimp [Ch, Bu, sgn]; omega
  have hCh_sub_Ah : Ch - Ah = B + (((r - h + 1 : ℕ) / 2 : ℕ) : ℤ) + ((h : ℤ) - 1) - delta_h := by
    dsimp [Ch, Ah, B, vm, delta_h]; omega
  have hstep_r : (((r - h + 1 : ℕ) / 2 : ℕ) : ℤ) - (((r - h : ℕ) / 2 : ℕ) : ℤ) = sgn := by
    dsimp [sgn]; omega
  have hend : Bu + (Bu + sgn) / (p : ℤ) ≤ Dh :=
    endpoint_lemma hp ha1 ha2 hs hN hN1 hj1 hjN hh1 hhr
  rw [max_eq_left hCh_eq]
  refine (sub_le_sub_right (ghostIntervalWeight_mono_right p hAh_ge1 (min_le_left _ _)) _).trans ?_
  by_cases hCD : Ch ≤ Dh
  · unfold ghostIntervalWeight
    rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hAh_le hc),
      ite_eq_left_iff.mpr (fun hc ↦ absurd hCD hc)]
    set M0 : ℕ := max (max Bu.toNat Dh.toNat) (max (Ch - 1).toNat (Ah - 1).toNat)
    set K : ℕ := max (M0 + 2) 2
    have hM0_ltK : M0 < p ^ K :=
      lt_of_lt_of_le (by omega : M0 < M0 + 2)
        ((le_max_left (M0 + 2) 2).trans (Nat.lt_pow_self hp_prime.one_lt).le)
    have hBu_ltK : Bu.toNat < p ^ K :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hM0_ltK
    have hDh_ltK : Dh.toNat < p ^ K :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hM0_ltK
    have hCh_ltK : (Ch - 1).toNat < p ^ K :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hM0_ltK
    have hAh_ltK : (Ah - 1).toNat < p ^ K :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hM0_ltK
    have hBdiv : ((Bu.toNat / p : ℕ) : ℤ) ≤ (Bu + sgn) / (p : ℤ) := by
      rw [Int.natCast_ediv, hBu_eq]
      exact Int.ediv_le_ediv (by omega) (by dsimp [sgn]; omega)
    have hDh_ge_nat : Bu.toNat + (Bu.toNat + (r - h) % 2) / p ≤ Dh.toNat := by
      have hdiv_eq : (((Bu.toNat + (r - h) % 2) / p : ℕ) : ℤ) = (Bu + sgn) / (p : ℤ) := by
        rw [Int.natCast_ediv, Nat.cast_add, hBu_eq]
      have hDh_nn : 0 ≤ Dh := by
        have _h0 : 0 ≤ (Bu + sgn) / (p : ℤ) := Int.ediv_nonneg (by dsimp [sgn]; omega) (by omega)
        linarith
      have hDh_eq : (Dh.toNat : ℤ) = Dh := Int.toNat_of_nonneg hDh_nn
      have hle_z : (Bu.toNat : ℤ) + (((Bu.toNat + (r - h) % 2) / p : ℕ) : ℤ) ≤ (Dh.toNat : ℤ) :=
        by linarith
      exact_mod_cast hle_z
    have hCh_eq_nat : (Ch - 1).toNat = Bu.toNat + ((h - 1) + (r - h) % 2) := by
      have hCh_nn : 0 ≤ Ch - 1 := by dsimp [sgn] at hCh_sub_Bu; omega
      have hCh_cast : ((Ch - 1).toNat : ℤ) = Ch - 1 := Int.toNat_of_nonneg hCh_nn
      have hcast : ((Ch - 1).toNat : ℤ) = ((Bu.toNat + ((h - 1) + (r - h) % 2) : ℕ) : ℤ) := by
        push_cast; rw [hCh_cast, hBu_eq]; dsimp [sgn] at hCh_sub_Bu; omega
      exact_mod_cast hcast
    have hAh_ge_d2 : 2 ≤ h → (h - 1) + (r - h) % 2 ≤ (Ah - 1).toNat := by
      intro hh2
      have _hAh_lb : 1 + delta_h ≤ Ah := by dsimp [Ah, delta_h]; linarith
      have hAh1_cast : ((Ah - 1).toNat : ℤ) = Ah - 1 := Int.toNat_of_nonneg (by omega)
      have h1 : (h : ℤ) - 1 + sgn ≤ Ah - 1 := by dsimp [sgn]; omega
      have : (((h - 1) + (r - h) % 2 : ℕ) : ℤ) ≤ ((Ah - 1).toNat : ℤ) := by
        push_cast; rw [hAh1_cast]; dsimp [sgn] at h1; omega
      exact_mod_cast this
    have hcarry := subcase23_carry_sum_le hp hh1 hAh_ge_d2 hCh_eq_nat hDh_ge_nat
      hBu_ltK hDh_ltK hCh_ltK hAh_ltK
    have hh_cast : ((h - 1 : ℕ) : ℤ) = (h : ℤ) - 1 := by omega
    rw [hh_cast] at hcarry
    linarith
  · rw [show ghostIntervalWeight p Ch Dh = 0 by
      unfold ghostIntervalWeight; exact ite_eq_right_iff.mpr (fun hc ↦ absurd hc hCD), sub_zero]
    unfold ghostIntervalWeight; rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hAh_le hc)]
    have hdiv_le : (Bu + sgn) / (p : ℤ) ≤ (h : ℤ) - 1 + sgn := by linarith
    by_cases hh_one : h = 1
    · subst hh_one
      have hdelta0 : delta_h = 0 := by dsimp [delta_h]; simp
      have hvp_le : (ghostPadicFactorialVal p Bu.toNat : ℤ) ≤ sgn := by
        rcases (by dsimp [sgn]; omega : sgn = 0 ∨ sgn = 1) with hs0 | hs1
        · rw [hs0] at hdiv_le ⊢
          have hBu_lt : Bu.toNat < p := by
            by_contra hge
            have : 1 ≤ Bu / (p : ℤ) := Int.le_ediv_of_mul_le (by omega) (by omega)
            rw [add_zero] at hdiv_le; omega
          rw [ghostPadicFactorialVal_le_of_lt_sq (lt_of_lt_of_le hBu_lt (Nat.le_mul_self p)),
            Nat.div_eq_of_lt hBu_lt]; rfl
        · rw [hs1] at hdiv_le ⊢
          have hBu_lt : Bu.toNat + 1 < 2 * p := by
            by_contra hge
            have : 2 ≤ (Bu + 1) / (p : ℤ) := Int.le_ediv_of_mul_le (by omega) (by omega); omega
          rw [ghostPadicFactorialVal_le_of_lt_sq (by nlinarith : Bu.toNat < p * p)]
          have := (Nat.div_lt_iff_lt_mul hp_prime.pos).mpr (by omega : Bu.toNat < 2 * p); omega
      omega
    · have hBu_div : Bu.toNat / p ≤ h := by
        have hcast_div : ((Bu.toNat / p : ℕ) : ℤ) = Bu / (p : ℤ) := by rw [Int.natCast_ediv, hBu_eq]
        have := Int.ediv_le_ediv (by omega : (0 : ℤ) < (p : ℤ))
          (by dsimp [sgn]; omega : Bu ≤ Bu + sgn)
        dsimp [sgn] at hdiv_le ⊢; omega
      have hvp_le : (ghostPadicFactorialVal p Bu.toNat : ℤ) ≤ 2 * ((h : ℤ) - 1) := by
        rw [ghostPadicFactorialVal_rec]
        have h3 : ghostPadicFactorialVal p (Bu.toNat / p) ≤ h / (p - 1) :=
          (Nat.le_div_iff_mul_le (by omega : 0 < p - 1)).mpr
            (by linarith [mul_ghostPadicFactorialVal_le (p := p) (Bu.toNat / p)])
        have h4 : h / (p - 1) ≤ h / 6 := Nat.div_le_div_left (by omega) (by omega)
        omega
      omega

end PaperLib.ModularForm.GhostSeries
