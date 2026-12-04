/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.GhostRankCompanion

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import PaperLib.NumberTheory.ModularForms.GhostGouveaLayers
import TauCeti.Analysis.Convex.Sequence.Basic

/-!
# Sharpened Gouvêa Slope Bound for Unramified Ghost Slopes

This module proves unconditionally under standard Lean axioms the sharpened Gouvêa bound for the
unramified slopes of Bergdall–Pollack ghost series at classical weights `k = k_ε + (p - 1) k_•`
(Liu–Truong–Xiao–Zhao, Proposition 4.28).

## Main definitions

This module introduces no new public definitions; it proves theorems on the canonical carriers
`ModularForm.GhostSeries.ghostClassicalSlope`, `ModularForm.GhostSeries.unramifiedClassicalRank`,
`ModularForm.GhostSeries.ghostWeight`, `ModularForm.GhostSeries.deltaShift`, and
`ModularForm.GhostSeries.gouveaBetaShift`.

## Main results

* `PaperLib.ModularForm.GhostSeries.ghostGouveaSharpBound`: for `7 ≤ p`, `1 ≤ a ≤ p - 4`,
  `s < p - 1`, and `i < unramifiedClassicalRank p a s k_bullet`, the `i`-th classical ghost slope
  at `k = ghostWeight p a s k_bullet` satisfies
  `ghostClassicalSlope p a s k i ≤ ((p - 1) / 2) * (d_k^ur - 1) - δ_ε + β_{[d_k^ur - 1]}` and
  `((p - 1) / 2) * (d_k^ur - 1) - δ_ε + β_{[d_k^ur - 1]} ≤`
  `⌊(k - 1 - min(a + 1, p - 2 - a)) / (p + 1)⌋`.
* `PaperLib.ModularForm.GhostSeries.ghostVal_unramified_secant_le`: nonvanishing and Gouvêa
  secant upper bound `v_p(g_N(w_k)) - v_p(g_j(w_k)) ≤ ⌊(k - 1 - min(a + 1, p - 2 - a)) /`
  `(p + 1)⌋ * (N - j)` for `0 ≤ j ≤ N := d_k^ur`.

## References

* R. Liu, N. X. Truong, L. Xiao, and B. Zhao, "A local analogue of the ghost conjecture of
  Bergdall–Pollack", *Peking Math. J.* **7** (2024), 247–344, Proposition 4.28.
-/

public section

open ModularForm.GhostSeries Filter Polynomial Topology
open scoped BigOperators

namespace PaperLib.ModularForm.GhostSeries

/-! ### 1. Auxiliary threshold and sum inequalities -/

private lemma two_mul_half_p_add_one {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    2 * (((p : ℤ) + 1) / 2) = (p : ℤ) + 1 := by
  have hodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | h
    · omega
    · exact h
  omega

private lemma two_mul_kmax_lower {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (t : ℤ) :
    ((p : ℤ) + 1) * t + 2 * deltaShift p a s - (p : ℤ) + 3 ≤
      2 * ghostUnramifiedKmax p a s t := by
  have h2 := two_mul_half_p_add_one hp
  have ⟨hu1d, _, h12, _, _⟩ := ghostUrShift_relations hp ha1 ha2 hs
  by_cases ht : t % 2 = 0
  · rw [ghostUnramifiedKmax_even ht]
    have hmul : 2 * (((p : ℤ) + 1) / 2 * t) = ((p : ℤ) + 1) * t := by linear_combination t * h2
    linarith
  · rw [ghostUnramifiedKmax_odd ht]
    have hmul : 2 * (((p : ℤ) + 1) / 2 * (t - 1)) = ((p : ℤ) + 1) * (t - 1) := by
      linear_combination (t - 1) * h2
    linarith

private lemma two_mul_vm_upper {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k_bullet N : ℕ}
    (hN : unramifiedClassicalRank p a s k_bullet = (N : ℤ)) (hN1 : 1 ≤ N) :
    let vm : ℤ := (k_bullet : ℤ) - (((N - 1 : ℕ) : ℤ) + deltaShift p a s)
    2 * vm ≤ ((p : ℤ) - 1) * (N : ℤ) + (if N % 2 = 0 then 2 * (p : ℤ) - 4 else (p : ℤ) - 1) ∧
      2 * vm ≤ ((p : ℤ) - 1) * (N : ℤ) + 2 * (p : ℤ) - 4 := by
  intro vm
  have h2 := two_mul_half_p_add_one hp
  have ⟨_hd0, _⟩ := ghostDeltaShift_bounds (a := a) hp hs
  have ⟨_, _hu1u, _, _, hu2d⟩ := ghostUrShift_relations hp ha1 ha2 hs
  have ⟨_, hkt_le⟩ := ghostUnramifiedKmax_lt_of_rank_eq hp ha1 ha2 hs hN
  have hN_sub : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
  by_cases hNe : N % 2 = 0
  · have hkmax := ghostUnramifiedKmax_even (p := p) (a := a) (s := s) (t := (N : ℤ)) (by omega)
    have hmul : 2 * (((p : ℤ) + 1) / 2 * (N : ℤ)) = ((p : ℤ) + 1) * (N : ℤ) := by
      linear_combination (N : ℤ) * h2
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hNe h)]
    constructor <;> (dsimp [vm]; linarith)
  · have hkmax := ghostUnramifiedKmax_odd (p := p) (a := a) (s := s) (t := (N : ℤ)) (by omega)
    have hmul : 2 * (((p : ℤ) + 1) / 2 * ((N : ℤ) - 1)) = ((p : ℤ) + 1) * ((N : ℤ) - 1) := by
      linear_combination ((N : ℤ) - 1) * h2
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hNe)]
    constructor <;> (dsimp [vm]; linarith)

private lemma two_mul_B_lower {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {N : ℕ} (hN2 : 2 ≤ N) :
    ((p : ℤ) - 1) * ((N : ℤ) - 2) + 4 ≤
      2 * (ghostUnramifiedKmax p a s ((N - 1 : ℕ) : ℤ) -
        (((N - 1 : ℕ) : ℤ) + deltaShift p a s) + 1) := by
  have h2 := two_mul_half_p_add_one hp
  have ⟨hu1d, _, h12, _, _⟩ := ghostUrShift_relations hp ha1 ha2 hs
  have hm_cast : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
  by_cases hm : (N - 1) % 2 = 0
  · have hkmax := ghostUnramifiedKmax_even (p := p) (a := a) (s := s) (t := ((N - 1 : ℕ) : ℤ))
      (by omega)
    have hmul : 2 * (((p : ℤ) + 1) / 2 * ((N - 1 : ℕ) : ℤ)) = ((p : ℤ) + 1) * ((N - 1 : ℕ) : ℤ) :=
      by linear_combination ((N - 1 : ℕ) : ℤ) * h2
    have _hm_ge1 : (1 : ℤ) ≤ ((N - 1 : ℕ) : ℤ) := by omega
    rw [hkmax]; nlinarith
  · have hkmax := ghostUnramifiedKmax_odd (p := p) (a := a) (s := s) (t := ((N - 1 : ℕ) : ℤ))
      (by omega)
    have hmul : 2 * (((p : ℤ) + 1) / 2 * (((N - 1 : ℕ) : ℤ) - 1)) =
        ((p : ℤ) + 1) * (((N - 1 : ℕ) : ℤ) - 1) := by
      linear_combination (((N - 1 : ℕ) : ℤ) - 1) * h2
    rw [hkmax]; nlinarith

private lemma kmax_sub_lower_parity {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (t : ℤ) (h : ℕ) (hh1 : 1 ≤ h) :
    ((p : ℤ) + 1) * (((h - 1) / 2 : ℕ) : ℤ) + 3 * (((h - 1) % 2 : ℕ) : ℤ) ≤
      ghostUnramifiedKmax p a s t - ghostUnramifiedKmax p a s (t - (h : ℤ) + 1) := by
  set q : ℕ := (h - 1) / 2
  set rem : ℕ := (h - 1) % 2
  have hsplit : (h : ℤ) - 1 = 2 * (q : ℤ) + (rem : ℤ) := by dsimp [q, rem]; omega
  have heven := ghostUnramifiedKmax_sub_two_mul (p := p) (a := a) (s := s) hp t q
  rcases (by dsimp [rem]; omega : rem = 0 ∨ rem = 1) with h0 | h1
  · rw [show t - (h : ℤ) + 1 = t - 2 * (q : ℤ) by omega, h0]; simp; linarith
  · have hstep := (ghostUnramifiedKmax_step_bounds hp ha1 ha2 hs (t - 2 * (q : ℤ) - 1)).1
    rw [show t - 2 * (q : ℤ) - 1 + 1 = t - 2 * (q : ℤ) by ring] at hstep
    rw [show t - (h : ℤ) + 1 = t - 2 * (q : ℤ) - 1 by omega, h1]; simp; linarith

private lemma vpFact_le_of_lt_mul {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) {x : ℤ} {T : ℤ}
    (hx : 0 ≤ x) (hlt : x < ((p : ℤ) - 1) * (T + 1)) :
    (ghostPadicFactorialVal p x.toNat : ℤ) ≤ T := by
  have hleg := mul_ghostPadicFactorialVal_le (p := p) x.toNat
  have hleg_z : ((p : ℤ) - 1) * (ghostPadicFactorialVal p x.toNat : ℤ) ≤ x := by
    have hx_eq : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hcast : (((p - 1) * ghostPadicFactorialVal p x.toNat : ℕ) : ℤ) ≤ (x.toNat : ℤ) :=
      Nat.cast_le.mpr hleg
    rw [Nat.cast_mul, hp1, hx_eq] at hcast; exact hcast
  by_contra hgt
  have _hge : T + 1 ≤ (ghostPadicFactorialVal p x.toNat : ℤ) := by omega
  nlinarith

private lemma sum_Icc_half_sub_le_sum_pred (r : ℕ) :
    ∑ h ∈ Finset.Icc 1 r, ((((r - h + 1 : ℕ) / 2 : ℕ) : ℤ) - ((h : ℤ) - 1)) ≤ 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hdiff :
        ∑ h ∈ Finset.Icc 1 r, ((((r + 1 - h + 1 : ℕ) / 2 : ℕ) : ℤ) - ((h : ℤ) - 1)) -
          ∑ h ∈ Finset.Icc 1 r, ((((r - h + 1 : ℕ) / 2 : ℕ) : ℤ) - ((h : ℤ) - 1)) ≤ (r : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ _h ∈ Finset.Icc 1 r, (1 : ℤ) :=
            Finset.sum_le_sum fun h _ ↦ by omega
        _ = (r : ℤ) := by simp
    have hlast : ((((r + 1 - (r + 1) + 1 : ℕ) / 2 : ℕ) : ℤ) - (((r + 1 : ℕ) : ℤ) - 1)) =
        -(r : ℤ) := by
      have : (r + 1 - (r + 1) + 1) / 2 = 0 := by omega
      rw [this]; push_cast; ring
    linarith

private lemma four_mul_sum_half_sub_le (r H : ℕ) (hHr : H ≤ r) :
    4 * ∑ h ∈ Finset.Icc 1 H, (((r - h : ℕ) / 2 : ℕ) : ℤ) ≤
      2 * (H : ℤ) * (r : ℤ) - (H : ℤ) * ((H : ℤ) + 1) := by
  induction H with
  | zero => simp
  | succ H ih =>
    have hIcc : Finset.Icc 1 (H + 1) = insert (H + 1) (Finset.Icc 1 H) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add]
    have hstep : 4 * (((r - (H + 1) : ℕ) / 2 : ℕ) : ℤ) ≤ 2 * ((r : ℤ) - ((H : ℤ) + 1)) := by omega
    have hih := ih (by omega)
    have hcast : ((H + 1 : ℕ) : ℤ) = (H : ℤ) + 1 := by omega
    rw [hcast]; linarith

private lemma four_mul_sum_dlb_ge {p : ℕ} (hp : 7 ≤ p) (H : ℕ) :
    ((p : ℤ) + 1) * (H : ℤ) * ((H : ℤ) - 1) - ((p : ℤ) - 5) * (H : ℤ) ≤
      4 * ∑ h ∈ Finset.Icc 1 H,
        (((p : ℤ) + 1) * (((h - 1) / 2 : ℕ) : ℤ) + 3 * (((h - 1) % 2 : ℕ) : ℤ)) := by
  induction H using Nat.strong_induction_on with
  | _ H ih =>
    rcases H with _ | _ | K
    · simp
    · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Nat.zero_div, Nat.zero_mod,
        Nat.cast_zero, mul_zero, add_zero]
      omega
    · have hIcc2 : Finset.Icc 1 (K + 2) =
          insert (K + 2) (insert (K + 1) (Finset.Icc 1 K)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hih := ih K (by omega)
      have hsub1 : K + 1 - 1 = K := by omega
      have hsub2 : K + 2 - 1 = K + 1 := by omega
      have hdiv_sum : ((K / 2 : ℕ) : ℤ) + (((K + 1) / 2 : ℕ) : ℤ) = (K : ℤ) := by omega
      have hmod_sum : ((K % 2 : ℕ) : ℤ) + (((K + 1) % 2 : ℕ) : ℤ) = 1 := by omega
      have hK2 : ((K + 2 : ℕ) : ℤ) = (K : ℤ) + 2 := by omega
      rw [hsub1, hsub2, hK2]
      nlinarith

/-! ### 2. Case 2 (`8 * j > 3 * N`): Per-layer upper bound -/

private def case2VpFactGoal (p a s k_bullet N j h : ℕ) : Prop :=
  let m : ℕ := N - 1
  let r : ℕ := N - j
  let vm : ℤ := (k_bullet : ℤ) - ((m : ℤ) + deltaShift p a s)
  let Bu : ℤ := vm + (((r - h : ℕ) / 2 : ℕ) : ℤ)
  let delta_h : ℤ :=
    ghostUnramifiedKmax p a s (m : ℤ) - ghostUnramifiedKmax p a s ((m : ℤ) - (h : ℤ) + 1)
  0 ≤ Bu → (ghostPadicFactorialVal p Bu.toNat : ℤ) ≤ delta_h - ((h : ℤ) - 1)

private lemma case2_sub2a_vpFact_le {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k_bullet N j h : ℕ}
    (hN : unramifiedClassicalRank p a s k_bullet = (N : ℤ)) (hN1 : 1 ≤ N)
    (hjN : j < N) (h8j : 3 * N < 8 * j) (hh1 : 1 ≤ h) (hhr : h ≤ N - j) (hhj : j < h) :
    case2VpFactGoal p a s k_bullet N j h := by
  unfold case2VpFactGoal
  intro m r vm Bu delta_h hBu_nn
  have hvm_u := (two_mul_vm_upper hp ha1 ha2 hs hN hN1).2
  have hdelta_par := kmax_sub_lower_parity hp ha1 ha2 hs (m : ℤ) h hh1
  set T : ℤ := delta_h - ((h : ℤ) - 1)
  have hT_coarse : ((p : ℤ) - 1) * (h : ℤ) - 2 * (p : ℤ) + 8 ≤ 2 * (T + 1) := by
    have hq : 2 * (((h - 1) / 2 : ℕ) : ℤ) + (((h - 1) % 2 : ℕ) : ℤ) = (h : ℤ) - 1 := by omega
    have hr1 : (((h - 1) % 2 : ℕ) : ℤ) ≤ 1 := by omega
    dsimp [T, delta_h]; nlinarith
  have hj1 : 1 ≤ j := by omega
  have hh3 : 3 ≤ h := by omega
  have h3N : 3 * (N : ℤ) ≤ 8 * (h : ℤ) - 9 := by omega
  have h2Bu : 2 * Bu ≤ (p : ℤ) * (N : ℤ) + 2 * (p : ℤ) - 5 - (h : ℤ) := by
    have hrh : 2 * (((r - h : ℕ) / 2 : ℕ) : ℤ) ≤ (N : ℤ) - (j : ℤ) - (h : ℤ) := by
      dsimp [r]; omega
    have _hvm_u' : 2 * vm ≤ ((p : ℤ) - 1) * (N : ℤ) + 2 * (p : ℤ) - 4 := hvm_u
    have _hBu_def : Bu = vm + (((r - h : ℕ) / 2 : ℕ) : ℤ) := rfl
    linarith
  refine vpFact_le_of_lt_mul hp hBu_nn ?_
  have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
  have _hp1_pos : (0 : ℤ) < (p : ℤ) - 1 := by omega
  have h6Bu : 6 * Bu ≤ (8 * (p : ℤ) - 3) * (h : ℤ) - 3 * (p : ℤ) - 15 := by
    have hpN : (p : ℤ) * (3 * (N : ℤ)) ≤ (p : ℤ) * (8 * (h : ℤ) - 9) :=
      mul_le_mul_of_nonneg_left h3N hp_pos.le
    linarith
  have h6T : 3 * ((p : ℤ) - 1) * (((p : ℤ) - 1) * (h : ℤ) - 2 * (p : ℤ) + 8) ≤
      6 * (((p : ℤ) - 1) * (T + 1)) := by
    have hmul := mul_le_mul_of_nonneg_left hT_coarse (show (0 : ℤ) ≤ 3 * ((p : ℤ) - 1) by omega)
    linarith
  have hgap : (8 * (p : ℤ) - 3) * (h : ℤ) - 3 * (p : ℤ) - 15 <
      3 * ((p : ℤ) - 1) * (((p : ℤ) - 1) * (h : ℤ) - 2 * (p : ℤ) + 8) := by
    have hq1 : 0 ≤ 3 * (p : ℤ) * (p : ℤ) - 14 * (p : ℤ) + 6 := by nlinarith
    have _hq2 : 0 < 3 * (p : ℤ) * (p : ℤ) - 9 * (p : ℤ) + 9 := by nlinarith
    have hmul := mul_nonneg (show (0 : ℤ) ≤ (h : ℤ) - 3 by omega) hq1
    linarith
  linarith

private lemma case2_sub2b_h2_vpFact_le {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k_bullet N j : ℕ}
    (hN : unramifiedClassicalRank p a s k_bullet = (N : ℤ)) (hN1 : 1 ≤ N)
    (hjN : j < N) (h8j : 3 * N < 8 * j) (h2j : 2 ≤ j) (h2r : 2 ≤ N - j)
    (hkmax_lt : ghostUnramifiedKmax p a s ((j : ℤ) - 2) ≤
      (N : ℤ) - 3 + deltaShift p a s - ((((N - j) + 2 - 1 : ℕ) / 2 : ℕ) : ℤ)) :
    let m : ℕ := N - 1
    let r : ℕ := N - j
    let vm : ℤ := (k_bullet : ℤ) - ((m : ℤ) + deltaShift p a s)
    let Bu : ℤ := vm + (((r - 2 : ℕ) / 2 : ℕ) : ℤ)
    let delta_h : ℤ :=
      ghostUnramifiedKmax p a s (m : ℤ) - ghostUnramifiedKmax p a s ((m : ℤ) - 2 + 1)
    (ghostPadicFactorialVal p Bu.toNat : ℤ) ≤ delta_h - 1 := by
  intro m r vm Bu delta_h
  have hp_prime : p.Prime := Fact.out
  have h2 := two_mul_half_p_add_one hp
  have ⟨hd0, _⟩ := ghostDeltaShift_bounds (a := a) hp hs
  have ⟨hu1d, hu1u, h12, _, hu2d⟩ := ghostUrShift_relations hp ha1 ha2 hs
  have ⟨_, hkt_le⟩ := ghostUnramifiedKmax_lt_of_rank_eq hp ha1 ha2 hs hN
  have hdelta_3 := ghostUnramifiedKmax_sub_ge_three_mul hp ha1 ha2 hs (m : ℤ) 1
  rw [show (m : ℤ) - ((1 : ℕ) : ℤ) = (m : ℤ) - 2 + 1 by omega] at hdelta_3
  have h2k_lo := two_mul_kmax_lower hp ha1 ha2 hs ((j : ℤ) - 2)
  have h2rh : (N : ℤ) - (j : ℤ) ≤ 2 * (((r + 2 - 1 : ℕ) / 2 : ℕ) : ℤ) := by dsimp [r]; omega
  have hpjh : (p : ℤ) * ((j : ℤ) - 2) ≤ (N : ℤ) + (p : ℤ) - 7 := by linarith
  have h3p8N : (3 * (p : ℤ) - 8) * (N : ℤ) ≤ 23 * (p : ℤ) - 56 := by
    have _h8jz : 3 * (N : ℤ) + 1 ≤ 8 * (j : ℤ) := by omega
    nlinarith
  have hN_ge4 : 4 ≤ N := by omega
  have hN_le7 : N ≤ 7 := by
    by_cases hp7 : p = 7
    · subst hp7
      have : N ≤ 8 := by omega
      by_cases hN8 : N = 8
      · subst hN8; omega
      · omega
    · have hp11 : (11 : ℤ) ≤ (p : ℤ) := by
        have : p ≠ 8 ∧ p ≠ 9 ∧ p ≠ 10 := by
          refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
            (subst h; exact absurd hp_prime (by decide))
        omega
      nlinarith
  have hcases : (N = 4 ∧ j = 2) ∨ (N = 5 ∧ j = 2) ∨ (N = 7 ∧ j = 3) := by
    have hj_le3 : j ≤ 3 := by
      by_contra h4
      have _hge4 : 4 ≤ j := by omega
      have h2p : 2 * (p : ℤ) ≤ (p : ℤ) * ((j : ℤ) - 2) := by nlinarith
      omega
    interval_cases N <;> interval_cases j <;> omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hBu_lt : Bu.toNat < 3 * p := by
      have hkm4 : ghostUnramifiedKmax p a s 4 = 2 * ((p : ℤ) + 1) + urShift1 p a s - 1 := by
        rw [ghostUnramifiedKmax_even (by norm_num)]; linarith
      have hkt4 : (k_bullet : ℤ) ≤ ghostUnramifiedKmax p a s 4 := hkt_le
      have hBu_le : Bu ≤ 3 * (p : ℤ) - 4 := by dsimp [Bu, vm, m, r]; norm_num; linarith
      omega
    rw [ghostPadicFactorialVal_le_of_lt_sq
      (lt_of_lt_of_le hBu_lt (Nat.mul_le_mul_right p (by omega)))]
    have hdiv : Bu.toNat / p ≤ 2 := by
      have := (Nat.div_lt_iff_lt_mul hp_prime.pos).mpr hBu_lt; omega
    dsimp [delta_h]; omega
  · have hBu_lt : Bu.toNat < 3 * p := by
      have hkm5 : ghostUnramifiedKmax p a s 5 = 2 * ((p : ℤ) + 1) + urShift2 p a s - 1 := by
        rw [ghostUnramifiedKmax_odd (by norm_num)]; linarith
      have hkt5 : (k_bullet : ℤ) ≤ ghostUnramifiedKmax p a s 5 := hkt_le
      have hBu_le : Bu ≤ 3 * (p : ℤ) - 3 := by dsimp [Bu, vm, m, r]; norm_num; linarith
      omega
    rw [ghostPadicFactorialVal_le_of_lt_sq
      (lt_of_lt_of_le hBu_lt (Nat.mul_le_mul_right p (by omega)))]
    have hdiv : Bu.toNat / p ≤ 2 := by
      have := (Nat.div_lt_iff_lt_mul hp_prime.pos).mpr hBu_lt; omega
    dsimp [delta_h]; omega
  · have hkm1 : ghostUnramifiedKmax p a s 1 = urShift2 p a s - 1 := by
      rw [ghostUnramifiedKmax_odd (by norm_num)]; ring
    have hu2_le : urShift2 p a s ≤ deltaShift p a s + 3 := by
      norm_num at hkmax_lt; linarith
    have hu1_eq : urShift1 p a s = deltaShift p a s := by omega
    have _hu2_eq : urShift2 p a s = deltaShift p a s + 3 := by omega
    have hdelta_eq : delta_h = (p : ℤ) - 2 := by
      have hkm6 : ghostUnramifiedKmax p a s 6 = 3 * ((p : ℤ) + 1) + urShift1 p a s - 1 := by
        rw [ghostUnramifiedKmax_even (by norm_num)]; linarith
      have hkm5 : ghostUnramifiedKmax p a s 5 = 2 * ((p : ℤ) + 1) + urShift2 p a s - 1 := by
        rw [ghostUnramifiedKmax_odd (by norm_num)]; linarith
      dsimp [delta_h, m]; linarith
    have hBu_le : Bu.toNat ≤ 3 * p := by
      have hkm7 : ghostUnramifiedKmax p a s 7 = 3 * ((p : ℤ) + 1) + urShift2 p a s - 1 := by
        rw [ghostUnramifiedKmax_odd (by norm_num)]; linarith
      have hkt7 : (k_bullet : ℤ) ≤ ghostUnramifiedKmax p a s 7 := hkt_le
      have hBu_z : Bu ≤ 3 * (p : ℤ) := by dsimp [Bu, vm, m, r]; linarith
      omega
    have hBu_lt4 : Bu.toNat < 4 * p := by omega
    rw [ghostPadicFactorialVal_le_of_lt_sq
      (lt_of_lt_of_le hBu_lt4 (Nat.mul_le_mul_right p (by omega)))]
    have hdiv : Bu.toNat / p ≤ 3 := by
      have := (Nat.div_lt_iff_lt_mul hp_prime.pos).mpr hBu_lt4; omega
    omega

private lemma case2_sub2b_hge3_vpFact_le {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k_bullet N j h : ℕ}
    (hN : unramifiedClassicalRank p a s k_bullet = (N : ℤ)) (hN1 : 1 ≤ N)
    (hjN : j < N) (h8j : 3 * N < 8 * j) (hh3 : 3 ≤ h) (hhj : h ≤ j) (hhr : h ≤ N - j)
    (hkmax_lt : ghostUnramifiedKmax p a s ((j : ℤ) - (h : ℤ)) ≤
      (N : ℤ) - 3 + deltaShift p a s - ((((N - j) + h - 1 : ℕ) / 2 : ℕ) : ℤ)) :
    case2VpFactGoal p a s k_bullet N j h := by
  unfold case2VpFactGoal
  intro m r vm Bu delta_h hBu_nn
  have hp_prime : p.Prime := Fact.out
  have ⟨hvm_par, hvm_u⟩ := two_mul_vm_upper hp ha1 ha2 hs hN hN1
  have hdelta_par := kmax_sub_lower_parity hp ha1 ha2 hs (m : ℤ) h (by omega)
  set T : ℤ := delta_h - ((h : ℤ) - 1)
  have hT_coarse : ((p : ℤ) - 1) * (h : ℤ) - 2 * (p : ℤ) + 8 ≤ 2 * (T + 1) := by
    have hq : 2 * (((h - 1) / 2 : ℕ) : ℤ) + (((h - 1) % 2 : ℕ) : ℤ) = (h : ℤ) - 1 := by omega
    have hr1 : (((h - 1) % 2 : ℕ) : ℤ) ≤ 1 := by omega
    dsimp [T, delta_h]; nlinarith
  have hT_odd : h % 2 = 1 → ((p : ℤ) - 1) * (h : ℤ) - (p : ℤ) + 3 ≤ 2 * (T + 1) := by
    intro hodd
    have hq : 2 * (((h - 1) / 2 : ℕ) : ℤ) = (h : ℤ) - 1 := by omega
    have _hr0 : (((h - 1) % 2 : ℕ) : ℤ) = 0 := by omega
    dsimp [T, delta_h]; nlinarith
  have h2k_lo := two_mul_kmax_lower hp ha1 ha2 hs ((j : ℤ) - (h : ℤ))
  have h2rh : (N : ℤ) - (j : ℤ) + (h : ℤ) - 2 ≤ 2 * (((r + h - 1 : ℕ) / 2 : ℕ) : ℤ) := by
    dsimp [r]; omega
  have hpjh : (p : ℤ) * ((j : ℤ) - (h : ℤ)) ≤ (N : ℤ) + (p : ℤ) - 7 := by linarith
  have h3p8N : (3 * (p : ℤ) - 8) * (N : ℤ) ≤ 8 * (p : ℤ) * (h : ℤ) + 7 * (p : ℤ) - 56 := by
    have _h8jz : 3 * (N : ℤ) + 1 ≤ 8 * (j : ℤ) := by omega
    nlinarith
  have h2Bu : 2 * Bu ≤ (p : ℤ) * (N : ℤ) + 2 * (p : ℤ) - 4 - 2 * (h : ℤ) := by
    have hrh : 2 * (((r - h : ℕ) / 2 : ℕ) : ℤ) ≤ (N : ℤ) - 2 * (h : ℤ) := by dsimp [r]; omega
    have _hvm_u' : 2 * vm ≤ ((p : ℤ) - 1) * (N : ℤ) + 2 * (p : ℤ) - 4 := hvm_u
    have _hBu_def : Bu = vm + (((r - h : ℕ) / 2 : ℕ) : ℤ) := rfl
    linarith
  refine vpFact_le_of_lt_mul hp hBu_nn ?_
  have h3p8_pos : (0 : ℤ) < 3 * (p : ℤ) - 8 := by omega
  have hLHS : (3 * (p : ℤ) - 8) * (2 * Bu) ≤
      (p : ℤ) * (8 * (p : ℤ) * (h : ℤ) + 7 * (p : ℤ) - 56) +
        (3 * (p : ℤ) - 8) * (2 * (p : ℤ) - 4 - 2 * (h : ℤ)) := by
    have hmul1 := mul_le_mul_of_nonneg_left h2Bu h3p8_pos.le
    have hmul2 := mul_le_mul_of_nonneg_left h3p8N (show (0 : ℤ) ≤ (p : ℤ) by omega)
    linarith
  by_cases hp7 : p = 7
  · subst hp7
    by_cases hh6 : 6 ≤ h
    · norm_num at hLHS hT_coarse ⊢
      have _h1 : 26 * Bu ≤ 366 * (h : ℤ) + 81 := by linarith
      have _h2 : 468 * (h : ℤ) - 468 ≤ 156 * (T + 1) := by linarith
      omega
    · interval_cases h
      · have hN10 : N ≤ 10 := by omega
        have hT_ge : 6 ≤ T := by have := hT_odd (by norm_num); omega
        norm_num at h2Bu ⊢
        omega
      · have hN15 : N ≤ 15 := by omega
        have _hT_ge : 8 ≤ T := by
          have hq : ((4 - 1) / 2 : ℕ) = 1 := by norm_num
          have hr : ((4 - 1) % 2 : ℕ) = 1 := by norm_num
          rw [hq, hr] at hdelta_par; dsimp [T, delta_h]; omega
        have h2vm_s : 2 * vm ≤ 6 * (N : ℤ) + (if N % 2 = 0 then 10 else 6) := hvm_par
        have hBu_lt54 : Bu < 54 := by
          have hrh : 2 * (((r - 4 : ℕ) / 2 : ℕ) : ℤ) ≤ (N : ℤ) - (j : ℤ) - 4 := by
            dsimp [r]; omega
          dsimp [Bu]
          by_cases hNe : N % 2 = 0
          · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hNe hc)] at h2vm_s; omega
          · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hNe)] at h2vm_s; omega
        omega
      · have hodd := hT_odd (by norm_num)
        norm_num at hLHS hodd ⊢
        omega
  · have hp11 : (11 : ℤ) ≤ (p : ℤ) := by
      have : p ≠ 8 ∧ p ≠ 9 ∧ p ≠ 10 := by
        refine ⟨fun hc ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_⟩ <;>
          (subst hc; exact absurd hp_prime (by decide))
      omega
    have hRHS : (3 * (p : ℤ) - 8) * ((p : ℤ) - 1) * (((p : ℤ) - 1) * (h : ℤ) - 2 * (p : ℤ) + 8) ≤
        (3 * (p : ℤ) - 8) * (2 * (((p : ℤ) - 1) * (T + 1))) := by
      have hfac : 0 ≤ (3 * (p : ℤ) - 8) * ((p : ℤ) - 1) :=
        mul_nonneg h3p8_pos.le (by omega)
      have hmul := mul_le_mul_of_nonneg_left hT_coarse hfac
      linarith
    have hstrict :
        (p : ℤ) * (8 * (p : ℤ) * (h : ℤ) + 7 * (p : ℤ) - 56) +
          (3 * (p : ℤ) - 8) * (2 * (p : ℤ) - 4 - 2 * (h : ℤ)) <
        (3 * (p : ℤ) - 8) * ((p : ℤ) - 1) * (((p : ℤ) - 1) * (h : ℤ) - 2 * (p : ℤ) + 8) := by
      have hcoeff : 0 ≤ 3 * (p : ℤ) ^ 3 - 22 * (p : ℤ) ^ 2 + 25 * (p : ℤ) - 24 := by
        have _hp0 : (0 : ℤ) ≤ (p : ℤ) - 11 := by omega
        have h_id : 3 * (p : ℤ) ^ 3 - 22 * (p : ℤ) ^ 2 + 25 * (p : ℤ) - 24 =
            3 * ((p : ℤ) - 11) ^ 3 + 77 * ((p : ℤ) - 11) ^ 2 + 630 * ((p : ℤ) - 11) + 1582 := by
          ring
        rw [h_id]; positivity
      have hbase : 0 < 3 * (p : ℤ) ^ 3 - 33 * (p : ℤ) ^ 2 + 55 * (p : ℤ) - 40 := by
        have _hp0 : (0 : ℤ) ≤ (p : ℤ) - 11 := by omega
        have h_id : 3 * (p : ℤ) ^ 3 - 33 * (p : ℤ) ^ 2 + 55 * (p : ℤ) - 40 =
            3 * ((p : ℤ) - 11) ^ 3 + 66 * ((p : ℤ) - 11) ^ 2 + 418 * ((p : ℤ) - 11) + 565 := by
          ring
        rw [h_id]; positivity
      have hmul := mul_nonneg (show (0 : ℤ) ≤ (h : ℤ) - 3 by omega) hcoeff
      have _h_id2 :
          (3 * (p : ℤ) - 8) * ((p : ℤ) - 1) * (((p : ℤ) - 1) * (h : ℤ) - 2 * (p : ℤ) + 8) -
          ((p : ℤ) * (8 * (p : ℤ) * (h : ℤ) + 7 * (p : ℤ) - 56) +
            (3 * (p : ℤ) - 8) * (2 * (p : ℤ) - 4 - 2 * (h : ℤ))) =
          ((h : ℤ) - 3) * (3 * (p : ℤ) ^ 3 - 22 * (p : ℤ) ^ 2 + 25 * (p : ℤ) - 24) +
            (3 * (p : ℤ) ^ 3 - 33 * (p : ℤ) ^ 2 + 55 * (p : ℤ) - 40) := by ring
      linarith
    have hlt_mul : (3 * (p : ℤ) - 8) * (2 * Bu) <
        (3 * (p : ℤ) - 8) * (2 * (((p : ℤ) - 1) * (T + 1))) := by linarith
    have hlt2 : 2 * Bu < 2 * (((p : ℤ) - 1) * (T + 1)) :=
      lt_of_mul_lt_mul_left hlt_mul h3p8_pos.le
    linarith

private lemma case2_vpFact_le_delta_sub {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k_bullet N j h : ℕ}
    (hN : unramifiedClassicalRank p a s k_bullet = (N : ℤ)) (hN1 : 1 ≤ N)
    (hjN : j < N) (h8j : 3 * N < 8 * j) (hh1 : 1 ≤ h) (hhr : h ≤ N - j)
    (hbranch : j < h ∨
      (k_bullet : ℤ) - (((N - 1 : ℕ) : ℤ) + deltaShift p a s) + 1 +
          ((((N - j) + h - 1 : ℕ) / 2 : ℕ) : ℤ) <
        (k_bullet : ℤ) - ghostUnramifiedKmax p a s ((j : ℤ) - (h : ℤ))) :
    case2VpFactGoal p a s k_bullet N j h := by
  unfold case2VpFactGoal
  intro m r vm Bu delta_h hBu_nn
  rcases hbranch with hhj | hCh
  · exact case2_sub2a_vpFact_le hp ha1 ha2 hs hN hN1 hjN h8j hh1 hhr hhj hBu_nn
  · by_cases hhj : j < h
    · exact case2_sub2a_vpFact_le hp ha1 ha2 hs hN hN1 hjN h8j hh1 hhr hhj hBu_nn
    push Not at hhj
    have hkmax_lt : ghostUnramifiedKmax p a s ((j : ℤ) - (h : ℤ)) ≤
        (N : ℤ) - 3 + deltaShift p a s - (((r + h - 1 : ℕ) / 2 : ℕ) : ℤ) := by
      have hm_z : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
      dsimp [r]; omega
    by_cases hh1_eq : h = 1
    · subst hh1_eq
      have h2 := two_mul_half_p_add_one hp
      have ⟨hu1d, _, _, _, _⟩ := ghostUrShift_relations hp ha1 ha2 hs
      have ⟨_, hkt_le⟩ := ghostUnramifiedKmax_lt_of_rank_eq hp ha1 ha2 hs hN
      have hkm0 : ghostUnramifiedKmax p a s 0 + 3 * ((j : ℤ) - 1) ≤
          ghostUnramifiedKmax p a s ((j : ℤ) - 1) := by
        have h3 := ghostUnramifiedKmax_sub_ge_three_mul hp ha1 ha2 hs ((j : ℤ) - 1) (j - 1)
        rw [show (j : ℤ) - 1 - ((j - 1 : ℕ) : ℤ) = 0 by omega] at h3; omega
      have hkm0_eq : ghostUnramifiedKmax p a s 0 = urShift1 p a s - 1 := by
        rw [ghostUnramifiedKmax_even (by norm_num)]; ring
      have hr2 : (N : ℤ) - (j : ℤ) - 1 ≤ 2 * (((r + 1 - 1 : ℕ) / 2 : ℕ) : ℤ) := by dsimp [r]; omega
      have hkm_cast : ghostUnramifiedKmax p a s ((j : ℤ) - ((1 : ℕ) : ℤ)) =
          ghostUnramifiedKmax p a s ((j : ℤ) - 1) := by norm_num
      rw [hkm_cast] at hkmax_lt
      have hN2 : N = 2 ∧ j = 1 := by omega
      rcases hN2 with ⟨rfl, rfl⟩
      have hu1_eq : urShift1 p a s = deltaShift p a s := by
        dsimp [r] at hkmax_lt; norm_num at hkmax_lt; omega
      have hkm2 : ghostUnramifiedKmax p a s 2 = (p : ℤ) + urShift1 p a s := by
        rw [ghostUnramifiedKmax_even (by norm_num)]; linarith
      have hBu_lt : Bu.toNat < p := by
        have hkt2 : (k_bullet : ℤ) ≤ ghostUnramifiedKmax p a s 2 := hkt_le
        have hBu_le : Bu ≤ (p : ℤ) - 1 := by
          dsimp [Bu, vm, m, r]; norm_num; linarith
        omega
      rw [ghostPadicFactorialVal_le_of_lt_sq (lt_of_lt_of_le hBu_lt (Nat.le_mul_self p)),
        Nat.div_eq_of_lt hBu_lt]
      dsimp [delta_h]; simp
    · by_cases hh2_eq : h = 2
      · subst hh2_eq
        exact case2_sub2b_h2_vpFact_le hp ha1 ha2 hs hN hN1 hjN h8j hhj hhr hkmax_lt
      · exact case2_sub2b_hge3_vpFact_le hp ha1 ha2 hs hN hN1 hjN h8j (by omega) hhj hhr
          hkmax_lt hBu_nn

private lemma secant_bound_case2 {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k_bullet N j : ℕ}
    (hN : unramifiedClassicalRank p a s k_bullet = (N : ℤ)) (hN1 : 1 ≤ N)
    (hjN : j < N) (h8j : 3 * N < 8 * j) :
    let m : ℕ := N - 1
    let r : ℕ := N - j
    let B : ℤ := ghostUnramifiedKmax p a s (m : ℤ) - ((m : ℤ) + deltaShift p a s) + 1
    (∑ x ∈ Finset.Icc 1 k_bullet,
        (ghostExp p a s N (k_bullet - x) : ℤ) * ((1 + x.factorization p : ℕ) : ℤ)) -
      (∑ x ∈ Finset.Icc 1 k_bullet,
        (ghostExp p a s j (k_bullet - x) : ℤ) * ((1 + x.factorization p : ℕ) : ℤ)) ≤
      B * (r : ℤ) := by
  intro m r B
  have hj1 : 1 ≤ j := by omega
  have hN2 : 2 ≤ N := by omega
  have ⟨hkt_gt, _⟩ := ghostUnramifiedKmax_lt_of_rank_eq hp ha1 ha2 hs hN
  have hm_z : (m : ℤ) = (N : ℤ) - 1 := by dsimp [m]; omega
  have hkt_m : ghostUnramifiedKmax p a s (m : ℤ) < (k_bullet : ℤ) := by rwa [hm_z]
  have h2B : ((p : ℤ) - 1) * ((N : ℤ) - 2) + 4 ≤ 2 * B := two_mul_B_lower hp ha1 ha2 hs hN2
  rw [ghostVal_sub_eq_sum_layers hp ha1 ha2 hs hN hN1 hjN]
  set vm : ℤ := (k_bullet : ℤ) - ((m : ℤ) + deltaShift p a s)
  have hper_layer : ∀ h ∈ Finset.Icc 1 r,
      ghostIntervalWeight p ((k_bullet : ℤ) - ghostUnramifiedKmax p a s ((m : ℤ) - (h : ℤ) + 1))
          (min (vm + (((r - h : ℕ) / 2 : ℕ) : ℤ))
            ((k_bullet : ℤ) - (ghostIwahoriKmin p a s ((m : ℤ) + (h : ℤ)) : ℤ))) -
        (if h ≤ j then
          ghostIntervalWeight p
            (max (vm + 1 + (((r + h - 1 : ℕ) / 2 : ℕ) : ℤ))
              ((k_bullet : ℤ) - ghostUnramifiedKmax p a s ((j : ℤ) - (h : ℤ))))
            ((k_bullet : ℤ) - (ghostIwahoriKmin p a s ((j : ℤ) + (h : ℤ) - 1) : ℤ))
        else 0) ≤
      B + ((((r - h + 1 : ℕ) / 2 : ℕ) : ℤ) - ((h : ℤ) - 1)) := by
    intro h hh
    have ⟨hh1, hhr⟩ := Finset.mem_Icc.mp hh
    set Ah : ℤ := (k_bullet : ℤ) - ghostUnramifiedKmax p a s ((m : ℤ) - (h : ℤ) + 1)
    set Bu : ℤ := vm + (((r - h : ℕ) / 2 : ℕ) : ℤ)
    set Ch0 : ℤ := vm + 1 + (((r + h - 1 : ℕ) / 2 : ℕ) : ℤ)
    set Ch1 : ℤ := (k_bullet : ℤ) - ghostUnramifiedKmax p a s ((j : ℤ) - (h : ℤ))
    have hAh_ge1 : 1 ≤ Ah := by
      have hle : ghostUnramifiedKmax p a s ((m : ℤ) - (h : ℤ) + 1) ≤
          ghostUnramifiedKmax p a s (m : ℤ) := by
        rcases eq_or_lt_of_le (by omega : (m : ℤ) - (h : ℤ) + 1 ≤ (m : ℤ)) with heq | hlt
        · rw [heq]
        · exact (ghostUnramifiedKmax_strictMono hp ha1 ha2 hs hlt).le
      dsimp [Ah]; linarith
    have hneg_nn : 0 ≤ (if h ≤ j then
        ghostIntervalWeight p (max Ch0 Ch1)
          ((k_bullet : ℤ) - (ghostIwahoriKmin p a s ((j : ℤ) + (h : ℤ) - 1) : ℤ))
      else 0) := by
      split_ifs with hhj
      · refine ghostIntervalWeight_nonneg p (le_trans ?_ (le_max_right _ _))
        have hlt : (j : ℤ) - (h : ℤ) < (N : ℤ) - 1 := by omega
        have := (ghostUnramifiedKmax_strictMono hp ha1 ha2 hs hlt).le
        dsimp [Ch1]; linarith
      · rfl
    by_cases hAh_le : Ah ≤ Bu
    · by_cases hcase : h ≤ j ∧ Ch1 ≤ Ch0
      · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hcase.1 hc)]
        have h23 := ghostLayerDecomp_subcase23_le hp ha1 ha2 hs hN hN1 hj1 hjN hh1 hhr
          hAh_le hcase.2
        linarith
      · have hbranch : j < h ∨ Ch0 < Ch1 := by omega
        have hpos_le : ghostIntervalWeight p Ah
            (min Bu ((k_bullet : ℤ) - (ghostIwahoriKmin p a s ((m : ℤ) + (h : ℤ)) : ℤ))) ≤
            ghostIntervalWeight p Ah Bu :=
          ghostIntervalWeight_mono_right p hAh_ge1 (min_le_left _ _)
        rw [ghostIntervalWeight_eq_of_le p hAh_le] at hpos_le
        have hBu_nn : 0 ≤ Bu := by omega
        have hvp := case2_vpFact_le_delta_sub hp ha1 ha2 hs hN hN1 hjN h8j hh1 hhr hbranch hBu_nn
        have _hBu_sub : Bu - Ah + 1 =
            B + (((r - h : ℕ) / 2 : ℕ) : ℤ) -
              (ghostUnramifiedKmax p a s (m : ℤ) -
                ghostUnramifiedKmax p a s ((m : ℤ) - (h : ℤ) + 1)) := by
          dsimp [Bu, Ah, B, vm]; ring
        have hhalf_le : (((r - h : ℕ) / 2 : ℕ) : ℤ) ≤ (((r - h + 1 : ℕ) / 2 : ℕ) : ℤ) := by omega
        linarith
    · have hlt : min Bu ((k_bullet : ℤ) - (ghostIwahoriKmin p a s ((m : ℤ) + (h : ℤ)) : ℤ)) < Ah :=
        lt_of_le_of_lt (min_le_left _ _) (not_le.mp hAh_le)
      rw [ghostIntervalWeight_eq_zero_of_lt p hlt]
      have hB_ge : (h : ℤ) - 1 ≤ B := by
        have hN_ge : (h : ℤ) - 1 ≤ (N : ℤ) - 2 := by dsimp [r] at hhr; omega
        nlinarith
      omega
  calc
    _ ≤ ∑ h ∈ Finset.Icc 1 r, (B + ((((r - h + 1 : ℕ) / 2 : ℕ) : ℤ) - ((h : ℤ) - 1))) :=
        Finset.sum_le_sum hper_layer
    _ = ∑ _h ∈ Finset.Icc 1 r, B +
          ∑ h ∈ Finset.Icc 1 r, ((((r - h + 1 : ℕ) / 2 : ℕ) : ℤ) - ((h : ℤ) - 1)) :=
        Finset.sum_add_distrib
    _ ≤ B * (r : ℤ) := by
        have hsum_B : ∑ _h ∈ Finset.Icc 1 r, B = B * (r : ℤ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hr_c : ((r + 1 - 1 : ℕ) : ℤ) = (r : ℤ) := by omega
          rw [hr_c]; ring
        linarith [sum_Icc_half_sub_le_sum_pred r]

/-! ### 3. Case 1 (`8 * j ≤ 3 * N`): Concave quadratic sum bound -/

private lemma case1_quad_nonpos {p N r H : ℕ} (hp : 7 ≤ p) (hN5 : 5 ≤ N)
    (h5N : 5 * N ≤ 8 * r) (hrN : r ≤ N) (hH2 : 2 ≤ H) (hHr : H ≤ r) :
    let a3 : ℤ := 3 * ((p : ℤ) + 2)
    let b3 : ℤ := (6 * (p : ℤ) + 1) * (N : ℤ) + 6 * (r : ℤ) - 6 * (p : ℤ) + 35
    let c3 : ℤ := 6 * (((p : ℤ) - 1) * ((N : ℤ) - 2) + 4) * (r : ℤ)
    (-a3) * (H : ℤ) ^ 2 + b3 * (H : ℤ) - c3 ≤ 0 := by
  intro a3 b3 c3
  have hr4 : 4 ≤ r := by omega
  have ha3_pos : 0 < a3 := by dsimp [a3]; omega
  have hF_r : -a3 * (r : ℤ) ^ 2 + b3 * (r : ℤ) - c3 ≤ 0 := by
    have hfac : -a3 * (r : ℤ) ^ 2 + b3 * (r : ℤ) - c3 =
        -(r : ℤ) * (3 * (p : ℤ) * (r : ℤ) - 7 * (N : ℤ) - 6 * (p : ℤ) + 1) := by
      dsimp [a3, b3, c3]; ring
    rw [hfac]
    have hpos : 0 ≤ 3 * (p : ℤ) * (r : ℤ) - 7 * (N : ℤ) - 6 * (p : ℤ) + 1 := by
      by_cases hr4_eq : r = 4
      · subst hr4_eq
        have _hN_le6 : N ≤ 6 := by omega
        omega
      · have hr5 : 5 ≤ r := by omega
        have _h58 : 5 * (N : ℤ) ≤ 8 * (r : ℤ) := by omega
        have hmul : 0 ≤ ((p : ℤ) - 7) * ((r : ℤ) - 5) := mul_nonneg (by omega) (by omega)
        have : 15 * (p : ℤ) * (r : ℤ) - 56 * (r : ℤ) - 30 * (p : ℤ) + 5 ≥ 0 := by
          have _hid : 15 * (p : ℤ) * (r : ℤ) - 56 * (r : ℤ) - 30 * (p : ℤ) + 5 =
              15 * ((p : ℤ) - 7) * ((r : ℤ) - 5) + 49 * ((r : ℤ) - 5) +
                45 * ((p : ℤ) - 7) + 40 := by ring
          linarith
        linarith
    nlinarith
  have hF_2 : -a3 * 2 ^ 2 + b3 * 2 - c3 ≤ 0 := by
    have hlin : -a3 * 2 ^ 2 + b3 * 2 - c3 =
        (-12 * (p : ℤ) * (N : ℤ) + 26 * (N : ℤ) + 24 * (p : ℤ) - 50) +
          ((r : ℤ) - 4) * (-6 * ((p : ℤ) - 1) * ((N : ℤ) - 2) - 12) := by
      dsimp [a3, b3, c3]; ring
    rw [hlin]
    have h1 : -12 * (p : ℤ) * (N : ℤ) + 26 * (N : ℤ) + 24 * (p : ℤ) - 50 ≤ 0 := by nlinarith
    have h2 : ((r : ℤ) - 4) * (-6 * ((p : ℤ) - 1) * ((N : ℤ) - 2) - 12) ≤ 0 := by
      have _hneg : -6 * ((p : ℤ) - 1) * ((N : ℤ) - 2) - 12 ≤ 0 := by nlinarith
      nlinarith
    linarith
  by_cases hb_hi : 2 * a3 * (r : ℤ) ≤ b3
  · have _hstep : (-a3 * (H : ℤ) ^ 2 + b3 * (H : ℤ) - c3) -
        (-a3 * (r : ℤ) ^ 2 + b3 * (r : ℤ) - c3) =
        ((H : ℤ) - (r : ℤ)) * (b3 - a3 * ((H : ℤ) + (r : ℤ))) := by ring
    have hge : 0 ≤ b3 - a3 * ((H : ℤ) + (r : ℤ)) := by nlinarith
    have hle : ((H : ℤ) - (r : ℤ)) * (b3 - a3 * ((H : ℤ) + (r : ℤ))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) hge
    linarith
  · by_cases hb_lo : b3 ≤ 4 * a3
    · have _hstep : (-a3 * (H : ℤ) ^ 2 + b3 * (H : ℤ) - c3) -
          (-a3 * 2 ^ 2 + b3 * 2 - c3) =
          ((H : ℤ) - 2) * (b3 - a3 * ((H : ℤ) + 2)) := by ring
      have hle0 : b3 - a3 * ((H : ℤ) + 2) ≤ 0 := by nlinarith
      have hle : ((H : ℤ) - 2) * (b3 - a3 * ((H : ℤ) + 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by omega) hle0
      linarith
    · set u : ℤ := 2 * a3 * (r : ℤ) - b3
      have hu_pos : 0 < u := by dsimp [u]; omega
      have hdisc_id : 4 * a3 * (-a3 * (H : ℤ) ^ 2 + b3 * (H : ℤ) - c3) =
          -(2 * a3 * (H : ℤ) - b3) ^ 2 + (b3 ^ 2 - 4 * a3 * c3) := by ring
      have hdisc_neg : b3 ^ 2 - 4 * a3 * c3 ≤ 0 := by
        by_cases h557 : p = 7 ∧ N = 5 ∧ r = 5
        · rcases h557 with ⟨rfl, rfl, rfl⟩; dsimp [a3, b3, c3]; norm_num
        · have hc_ge : a3 * (r : ℤ) ^ 2 ≤ c3 := by
            have hfac : c3 - a3 * (r : ℤ) ^ 2 =
                3 * (r : ℤ) *
                  (2 * ((p : ℤ) - 1) * ((N : ℤ) - 2) + 8 - ((p : ℤ) + 2) * (r : ℤ)) := by
              dsimp [a3, c3]; ring
            have hinner :
                0 ≤ 2 * ((p : ℤ) - 1) * ((N : ℤ) - 2) + 8 - ((p : ℤ) + 2) * (r : ℤ) := by
              by_cases hN6 : 6 ≤ N
              · nlinarith
              · have hN5_eq : N = 5 := by omega
                subst hN5_eq
                by_cases hr4_eq : r = 4
                · subst hr4_eq; omega
                · have hr5_eq : r = 5 := by omega
                  subst hr5_eq
                  have hp8 : 8 ≤ p := by omega
                  omega
            have hnonneg : 0 ≤ c3 - a3 * (r : ℤ) ^ 2 := by rw [hfac]; nlinarith
            linarith
          have _hu_le : u ≤ 4 * a3 * (r : ℤ) := by
            have _hb_pos : 0 ≤ b3 := by dsimp [b3]; nlinarith
            dsimp [u]; linarith
          have hrew : b3 ^ 2 - 4 * a3 * c3 =
              -4 * a3 * (c3 - a3 * (r : ℤ) ^ 2) - u * (4 * a3 * (r : ℤ) - u) := by
            dsimp [u]; ring
          rw [hrew]
          nlinarith [mul_nonneg hu_pos.le (show 0 ≤ 4 * a3 * (r : ℤ) - u by linarith)]
      nlinarith [sq_nonneg (2 * a3 * (H : ℤ) - b3)]

private lemma case1_vp0_bounds {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) {N r : ℕ} {Bu0 : ℤ}
    (hrN : r ≤ N) (hBu0_nn : 0 ≤ Bu0)
    (hBu0_bound : 2 * Bu0 ≤ ((p : ℤ) - 1) * (N : ℤ) +
      (if N % 2 = 0 then 2 * (p : ℤ) - 4 else (p : ℤ) - 1) + ((r : ℤ) - 1)) :
    let vp0 : ℤ := (ghostPadicFactorialVal p Bu0.toNat : ℤ)
    (N = 2 → vp0 ≤ 1) ∧ (N = 3 → vp0 ≤ 1) ∧ (N = 4 → vp0 ≤ 2) ∧
      (5 ≤ N → 12 * vp0 ≤ 7 * (N : ℤ) + 14) := by
  intro vp0
  have hp_prime : p.Prime := Fact.out
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hN2_eq; subst hN2_eq
    have hlt : Bu0.toNat < 2 * p := by
      have : (2 : ℕ) % 2 = 0 := by norm_num
      rw [ite_eq_left_iff.mpr (fun hc ↦ absurd this hc)] at hBu0_bound; omega
    dsimp [vp0]; rw [ghostPadicFactorialVal_le_of_lt_sq (by nlinarith : Bu0.toNat < p * p)]
    have := (Nat.div_lt_iff_lt_mul hp_prime.pos).mpr hlt; omega
  · intro hN3_eq; subst hN3_eq
    have hlt : Bu0.toNat < 2 * p := by
      have : (3 : ℕ) % 2 ≠ 0 := by norm_num
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc this)] at hBu0_bound; omega
    dsimp [vp0]; rw [ghostPadicFactorialVal_le_of_lt_sq (by nlinarith : Bu0.toNat < p * p)]
    have := (Nat.div_lt_iff_lt_mul hp_prime.pos).mpr hlt; omega
  · intro hN4_eq; subst hN4_eq
    have hlt : Bu0.toNat < 3 * p := by
      have : (4 : ℕ) % 2 = 0 := by norm_num
      rw [ite_eq_left_iff.mpr (fun hc ↦ absurd this hc)] at hBu0_bound; omega
    dsimp [vp0]; rw [ghostPadicFactorialVal_le_of_lt_sq (by nlinarith : Bu0.toNat < p * p)]
    have := (Nat.div_lt_iff_lt_mul hp_prime.pos).mpr hlt; omega
  · intro _hN5
    have hleg := mul_ghostPadicFactorialVal_le (p := p) Bu0.toNat
    have hleg_z : ((p : ℤ) - 1) * vp0 ≤ Bu0 := by
      have hBu0_eq : (Bu0.toNat : ℤ) = Bu0 := Int.toNat_of_nonneg hBu0_nn
      have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      have hcast : (((p - 1) * ghostPadicFactorialVal p Bu0.toNat : ℕ) : ℤ) ≤
          (Bu0.toNat : ℤ) := Nat.cast_le.mpr hleg
      rw [Nat.cast_mul, hp1, hBu0_eq] at hcast; exact hcast
    have h2Bu0 : 2 * Bu0 ≤ (p : ℤ) * (N : ℤ) + 2 * (p : ℤ) - 5 := by
      by_cases hNe : N % 2 = 0
      · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hNe hc)] at hBu0_bound; linarith
      · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hNe)] at hBu0_bound; linarith
    have hmul : 12 * ((p : ℤ) - 1) * vp0 ≤ ((p : ℤ) - 1) * (7 * (N : ℤ) + 14) := by nlinarith
    exact le_of_mul_le_mul_left (by linarith : ((p : ℤ) - 1) * (12 * vp0) ≤
      ((p : ℤ) - 1) * (7 * (N : ℤ) + 14)) (by omega)

private lemma case1_Flo_nonpos {p N r H : ℕ} {vp0 : ℤ} (hp : 7 ≤ p) (hN2 : 2 ≤ N)
    (hr2 : 2 ≤ r) (hrN : r ≤ N) (h5N : 5 * N ≤ 8 * r) (hH2 : 2 ≤ H) (hHr : H ≤ r)
    (hvp0 : (N = 2 → vp0 ≤ 1) ∧ (N = 3 → vp0 ≤ 1) ∧ (N = 4 → vp0 ≤ 2) ∧
      (5 ≤ N → 12 * vp0 ≤ 7 * (N : ℤ) + 14)) :
    2 * (((p : ℤ) - 1) * ((N : ℤ) - 2) + 4) * ((H : ℤ) - (r : ℤ)) +
      (H : ℤ) * (4 * vp0 + 2 * (r : ℤ) + 2 * (p : ℤ) - 5 - ((p : ℤ) + 2) * (H : ℤ)) ≤ 0 := by
  by_cases hN5 : 5 ≤ N
  · have hvp := hvp0.2.2.2 hN5
    have hquad := case1_quad_nonpos hp hN5 h5N hrN hH2 hHr
    nlinarith
  · interval_cases N
    · have h1 := hvp0.1 rfl
      have : r = 2 ∧ H = 2 := by omega
      rcases this with ⟨rfl, rfl⟩; norm_num; linarith
    · have h1 := hvp0.2.1 rfl
      have hr_cases : r = 2 ∨ r = 3 := by omega
      rcases hr_cases with rfl | rfl
      · have : H = 2 := by omega
        subst this; norm_num; linarith
      · have hH_cases : H = 2 ∨ H = 3 := by omega
        rcases hH_cases with rfl | rfl <;> (norm_num; linarith)
    · have h1 := hvp0.2.2.1 rfl
      have hr_cases : r = 3 ∨ r = 4 := by omega
      rcases hr_cases with rfl | rfl
      · have hH_cases : H = 2 ∨ H = 3 := by omega
        rcases hH_cases with rfl | rfl <;> (norm_num; linarith)
      · have hH_cases : H = 2 ∨ H = 3 ∨ H = 4 := by omega
        rcases hH_cases with rfl | rfl | rfl <;> (norm_num; linarith)

private lemma secant_bound_case1 {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k_bullet N j : ℕ}
    (hN : unramifiedClassicalRank p a s k_bullet = (N : ℤ)) (hN1 : 1 ≤ N)
    (hjN : j < N) (h8j : 8 * j ≤ 3 * N) :
    let m : ℕ := N - 1
    let r : ℕ := N - j
    let B : ℤ := ghostUnramifiedKmax p a s (m : ℤ) - ((m : ℤ) + deltaShift p a s) + 1
    (∑ x ∈ Finset.Icc 1 k_bullet,
        (ghostExp p a s N (k_bullet - x) : ℤ) * ((1 + x.factorization p : ℕ) : ℤ)) -
      (∑ x ∈ Finset.Icc 1 k_bullet,
        (ghostExp p a s j (k_bullet - x) : ℤ) * ((1 + x.factorization p : ℕ) : ℤ)) ≤
      B * (r : ℤ) := by
  intro m r B
  have _hp_prime : p.Prime := Fact.out
  have ⟨_hd0, _⟩ := ghostDeltaShift_bounds (a := a) hp hs
  have ⟨hu1d, hu1u, _, _, hu2d⟩ := ghostUrShift_relations hp ha1 ha2 hs
  have ⟨hkt_gt, hkt_le⟩ := ghostUnramifiedKmax_lt_of_rank_eq hp ha1 ha2 hs hN
  have hm_z : (m : ℤ) = (N : ℤ) - 1 := by dsimp [m]; omega
  have hkt_m : ghostUnramifiedKmax p a s (m : ℤ) < (k_bullet : ℤ) := by rwa [hm_z]
  have hvm_par := (two_mul_vm_upper hp ha1 ha2 hs hN hN1).1
  rw [ghostVal_sub_eq_sum_layers hp ha1 ha2 hs hN hN1 hjN]
  set vm : ℤ := (k_bullet : ℤ) - ((m : ℤ) + deltaShift p a s)
  have hdrop :
      ∑ h ∈ Finset.Icc 1 r,
        (ghostIntervalWeight p ((k_bullet : ℤ) - ghostUnramifiedKmax p a s ((m : ℤ) - (h : ℤ) + 1))
            (min (vm + (((r - h : ℕ) / 2 : ℕ) : ℤ))
              ((k_bullet : ℤ) - (ghostIwahoriKmin p a s ((m : ℤ) + (h : ℤ)) : ℤ))) -
         if h ≤ j then
           ghostIntervalWeight p
             (max (vm + 1 + (((r + h - 1 : ℕ) / 2 : ℕ) : ℤ))
               ((k_bullet : ℤ) - ghostUnramifiedKmax p a s ((j : ℤ) - (h : ℤ))))
             ((k_bullet : ℤ) - (ghostIwahoriKmin p a s ((j : ℤ) + (h : ℤ) - 1) : ℤ))
         else 0) ≤
      ∑ h ∈ Finset.Icc 1 r,
        ghostIntervalWeight p ((k_bullet : ℤ) - ghostUnramifiedKmax p a s ((m : ℤ) - (h : ℤ) + 1))
          (vm + (((r - h : ℕ) / 2 : ℕ) : ℤ)) := by
    refine Finset.sum_le_sum fun h hh ↦ ?_
    have ⟨hh1, _⟩ := Finset.mem_Icc.mp hh
    have hAh_ge1 : 1 ≤ (k_bullet : ℤ) - ghostUnramifiedKmax p a s ((m : ℤ) - (h : ℤ) + 1) := by
      have hle : ghostUnramifiedKmax p a s ((m : ℤ) - (h : ℤ) + 1) ≤
          ghostUnramifiedKmax p a s (m : ℤ) := by
        rcases eq_or_lt_of_le (by omega : (m : ℤ) - (h : ℤ) + 1 ≤ (m : ℤ)) with heq | hlt
        · rw [heq]
        · exact (ghostUnramifiedKmax_strictMono hp ha1 ha2 hs hlt).le
      linarith
    have hpos := ghostIntervalWeight_mono_right p hAh_ge1 (min_le_left
      (vm + (((r - h : ℕ) / 2 : ℕ) : ℤ))
      ((k_bullet : ℤ) - (ghostIwahoriKmin p a s ((m : ℤ) + (h : ℤ)) : ℤ)))
    have hneg : 0 ≤ (if h ≤ j then
        ghostIntervalWeight p
          (max (vm + 1 + (((r + h - 1 : ℕ) / 2 : ℕ) : ℤ))
            ((k_bullet : ℤ) - ghostUnramifiedKmax p a s ((j : ℤ) - (h : ℤ))))
          ((k_bullet : ℤ) - (ghostIwahoriKmin p a s ((j : ℤ) + (h : ℤ) - 1) : ℤ))
      else 0) := by
      split_ifs with hhj
      · refine ghostIntervalWeight_nonneg p (le_trans ?_ (le_max_right _ _))
        have := (ghostUnramifiedKmax_strictMono hp ha1 ha2 hs
          (by omega : (j : ℤ) - (h : ℤ) < (N : ℤ) - 1)).le
        linarith
      · rfl
    linarith
  refine hdrop.trans ?_
  by_cases hr1 : r = 1
  · have hN1_eq : N = 1 ∧ j = 0 := by omega
    rcases hN1_eq with ⟨rfl, rfl⟩
    change ∑ h ∈ Finset.Icc 1 1, _ ≤ B * (1 : ℤ)
    rw [Finset.Icc_self, Finset.sum_singleton]
    have hkm1 : ghostUnramifiedKmax p a s 1 = urShift2 p a s - 1 := by
      rw [ghostUnramifiedKmax_odd (by norm_num)]; ring
    have hkt_le1 : (k_bullet : ℤ) ≤ ghostUnramifiedKmax p a s 1 := hkt_le
    have hvm_lt : vm < (p : ℤ) := by dsimp [vm, m]; norm_num; linarith
    have hAh_eq : (k_bullet : ℤ) - ghostUnramifiedKmax p a s ((m : ℤ) - (1 : ℕ) + 1) =
        (k_bullet : ℤ) - ghostUnramifiedKmax p a s 0 := rfl
    have hBu_eq : vm + (((r - 1 : ℕ) / 2 : ℕ) : ℤ) = vm := by dsimp [r]; norm_num
    rw [hAh_eq, hBu_eq]
    by_cases hle : (k_bullet : ℤ) - ghostUnramifiedKmax p a s 0 ≤ vm
    · rw [ghostIntervalWeight_eq_of_le p hle]
      have hvm_nat : vm.toNat < p := by omega
      rw [ghostPadicFactorialVal_le_of_lt_sq (lt_of_lt_of_le hvm_nat (Nat.le_mul_self p)),
        Nat.div_eq_of_lt hvm_nat]
      dsimp [B, vm, m]; omega
    · rw [ghostIntervalWeight_eq_zero_of_lt p (not_le.mp hle)]
      have hkm0 : ghostUnramifiedKmax p a s 0 = urShift1 p a s - 1 := by
        rw [ghostUnramifiedKmax_even (by norm_num)]; ring
      dsimp [B, m]; omega
  · have hr2 : 2 ≤ r := by omega
    have hN2 : 2 ≤ N := by omega
    have hrN : r ≤ N := by dsimp [r]; omega
    have h5N : 5 * N ≤ 8 * r := by dsimp [r]; omega
    have h2B : ((p : ℤ) - 1) * ((N : ℤ) - 2) + 4 ≤ 2 * B := two_mul_B_lower hp ha1 ha2 hs hN2
    have hB_nn : 0 ≤ B := by nlinarith
    set Ah_fn : ℕ → ℤ := fun h ↦
      (k_bullet : ℤ) - ghostUnramifiedKmax p a s ((m : ℤ) - (h : ℤ) + 1)
    set Bu_fn : ℕ → ℤ := fun h ↦ vm + (((r - h : ℕ) / 2 : ℕ) : ℤ)
    set S : Finset ℕ := (Finset.Icc 1 r).filter (fun h ↦ Ah_fn h ≤ Bu_fn h)
    have hS_sum :
        ∑ h ∈ Finset.Icc 1 r, ghostIntervalWeight p (Ah_fn h) (Bu_fn h) =
          ∑ h ∈ S, ghostIntervalWeight p (Ah_fn h) (Bu_fn h) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      by_cases hle : Ah_fn h ≤ Bu_fn h
      · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hle hc)]
      · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hle),
          ghostIntervalWeight_eq_zero_of_lt p (not_le.mp hle)]
    rw [hS_sum]
    by_cases hS_empty : S = ∅
    · rw [hS_empty, Finset.sum_empty]; exact mul_nonneg hB_nn (by positivity)
    · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
      set H : ℕ := S.max' hS_ne
      have hH_mem : H ∈ S := Finset.max'_mem S hS_ne
      have ⟨hH_Icc, hH_le⟩ := Finset.mem_filter.mp hH_mem
      have ⟨hH1, hHr⟩ := Finset.mem_Icc.mp hH_Icc
      have hS_eq : S = Finset.Icc 1 H := by
        ext h; simp only [S, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · intro ⟨⟨hh1, hhr⟩, hle⟩
          exact ⟨hh1, Finset.le_max' S h
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hh1, hhr⟩, hle⟩)⟩
        · intro ⟨hh1, hhH⟩
          refine ⟨⟨hh1, hhH.trans hHr⟩, ?_⟩
          have hAh_mono : Ah_fn h ≤ Ah_fn H := by
            dsimp [Ah_fn]
            rcases eq_or_lt_of_le (by omega : (m : ℤ) - (H : ℤ) + 1 ≤ (m : ℤ) - (h : ℤ) + 1) with
              heq | hlt
            · rw [heq]
            · linarith [ghostUnramifiedKmax_strictMono hp ha1 ha2 hs hlt]
          have hBu_anti : Bu_fn H ≤ Bu_fn h := by dsimp [Bu_fn]; omega
          linarith
      rw [hS_eq]
      set Bu0 : ℤ := Bu_fn 1
      have hBu0_nn : 0 ≤ Bu0 := by
        have h1_mem : 1 ∈ S := by rw [hS_eq]; exact Finset.mem_Icc.mpr ⟨le_rfl, hH1⟩
        have h1_le := (Finset.mem_filter.mp h1_mem).2
        have hAh1 : 1 ≤ Ah_fn 1 := by dsimp [Ah_fn]; simp; linarith
        linarith
      set vp0 : ℤ := (ghostPadicFactorialVal p Bu0.toNat : ℤ)
      have hterm_le : ∀ h ∈ Finset.Icc 1 H,
          ghostIntervalWeight p (Ah_fn h) (Bu_fn h) ≤
            B + (((r - h : ℕ) / 2 : ℕ) : ℤ) -
              (((p : ℤ) + 1) * (((h - 1) / 2 : ℕ) : ℤ) + 3 * (((h - 1) % 2 : ℕ) : ℤ)) + vp0 := by
        intro h hh
        have hmem : h ∈ S := by rwa [hS_eq]
        have hle := (Finset.mem_filter.mp hmem).2
        have ⟨hh1, _⟩ := Finset.mem_Icc.mp hh
        rw [ghostIntervalWeight_eq_of_le p hle]
        have hdelta := kmax_sub_lower_parity hp ha1 ha2 hs (m : ℤ) h hh1
        have hBu_mono : Bu_fn h ≤ Bu0 := by dsimp [Bu0, Bu_fn]; omega
        have hvp_le : (ghostPadicFactorialVal p (Bu_fn h).toNat : ℤ) ≤ vp0 := by
          dsimp [vp0]
          exact Nat.cast_le.mpr (ghostPadicFactorialVal_mono p (Int.toNat_le_toNat hBu_mono))
        have _hsub_id : Bu_fn h - Ah_fn h + 1 =
            B + (((r - h : ℕ) / 2 : ℕ) : ℤ) -
              (ghostUnramifiedKmax p a s (m : ℤ) -
                ghostUnramifiedKmax p a s ((m : ℤ) - (h : ℤ) + 1)) := by
          dsimp [Bu_fn, Ah_fn, B, vm]; ring
        linarith
      have hBu0_bound : 2 * Bu0 ≤ ((p : ℤ) - 1) * (N : ℤ) +
          (if N % 2 = 0 then 2 * (p : ℤ) - 4 else (p : ℤ) - 1) + ((r : ℤ) - 1) := by
        have _hvm_par' : 2 * vm ≤ ((p : ℤ) - 1) * (N : ℤ) +
            (if N % 2 = 0 then 2 * (p : ℤ) - 4 else (p : ℤ) - 1) := hvm_par
        have hhalf : 2 * (((r - 1 : ℕ) / 2 : ℕ) : ℤ) ≤ (r : ℤ) - 1 := by omega
        have _hBu0_def : Bu0 = vm + (((r - 1 : ℕ) / 2 : ℕ) : ℤ) := rfl
        linarith
      have hvp0_cases : (N = 2 → vp0 ≤ 1) ∧ (N = 3 → vp0 ≤ 1) ∧ (N = 4 → vp0 ≤ 2) ∧
          (5 ≤ N → 12 * vp0 ≤ 7 * (N : ℤ) + 14) :=
        case1_vp0_bounds hp (by dsimp [r]; omega) hBu0_nn hBu0_bound
      by_cases hH1_eq : H = 1
      · rw [hH1_eq, Finset.Icc_self, Finset.sum_singleton]
        have h1 := hterm_le 1 (by simp [hH1_eq])
        simp only [Nat.sub_self, Nat.zero_div, Nat.zero_mod, Nat.cast_zero, mul_zero, add_zero,
          sub_zero] at h1
        have hneed : (((r - 1 : ℕ) / 2 : ℕ) : ℤ) + vp0 ≤ B * ((r : ℤ) - 1) := by
          have hhalf : 2 * (((r - 1 : ℕ) / 2 : ℕ) : ℤ) ≤ (r : ℤ) - 1 := by omega
          have hB_ge : 3 * ((N : ℤ) - 2) + 2 ≤ B := by
            have h6 : 6 * ((N : ℤ) - 2) ≤ ((p : ℤ) - 1) * ((N : ℤ) - 2) :=
              mul_le_mul_of_nonneg_right (by omega) (by omega)
            linarith
          by_cases hN5 : 5 ≤ N
          · have hvp : 12 * vp0 ≤ 7 * (N : ℤ) + 14 := hvp0_cases.2.2.2 hN5
            have hr_ge : 4 ≤ r := by omega
            have hBr : (3 * ((N : ℤ) - 2) + 2) * 3 ≤ B * ((r : ℤ) - 1) :=
              mul_le_mul hB_ge (by omega) (by omega) hB_nn
            have _hr_leN : (r : ℤ) ≤ (N : ℤ) := by dsimp [r]; omega
            omega
          · interval_cases N
            · have hvp : vp0 ≤ 1 := hvp0_cases.1 rfl
              have _hr2_eq : r = 2 := by dsimp [r] at *; omega
              have hBr : 2 * 1 ≤ B * ((r : ℤ) - 1) :=
                mul_le_mul (by omega) (by omega) (by omega) hB_nn
              omega
            · have hvp : vp0 ≤ 1 := hvp0_cases.2.1 rfl
              have hBr : 5 * ((r : ℤ) - 1) ≤ B * ((r : ℤ) - 1) :=
                mul_le_mul_of_nonneg_right (by omega) (by omega)
              omega
            · have hvp : vp0 ≤ 2 := hvp0_cases.2.2.1 rfl
              have hBr : 8 * ((r : ℤ) - 1) ≤ B * ((r : ℤ) - 1) :=
                mul_le_mul_of_nonneg_right (by omega) (by omega)
              omega
        linarith
      · have hH2 : 2 ≤ H := by omega
        have hsum_le :
            4 * ∑ h ∈ Finset.Icc 1 H, ghostIntervalWeight p (Ah_fn h) (Bu_fn h) ≤
              4 * (H : ℤ) * B +
                (2 * (H : ℤ) * (r : ℤ) - (H : ℤ) * ((H : ℤ) + 1)) -
                (((p : ℤ) + 1) * (H : ℤ) * ((H : ℤ) - 1) - ((p : ℤ) - 5) * (H : ℤ)) +
                4 * (H : ℤ) * vp0 := by
          have h1 := Finset.sum_le_sum hterm_le
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
            nsmul_eq_mul] at h1
          have hcard : ((H + 1 - 1 : ℕ) : ℤ) = (H : ℤ) := by omega
          rw [hcard] at h1
          have hdlb := four_mul_sum_dlb_ge hp H
          rw [Finset.sum_add_distrib] at hdlb
          linarith [four_mul_sum_half_sub_le r H hHr, hdlb]
        have h4diff :
            4 * (∑ h ∈ Finset.Icc 1 H, ghostIntervalWeight p (Ah_fn h) (Bu_fn h) - B * (r : ℤ)) ≤
              2 * (((p : ℤ) - 1) * ((N : ℤ) - 2) + 4) * ((H : ℤ) - (r : ℤ)) +
                (H : ℤ) * (4 * vp0 + 2 * (r : ℤ) + 2 * (p : ℤ) - 5 - ((p : ℤ) + 2) * (H : ℤ)) := by
          have hBsub : 4 * B * ((H : ℤ) - (r : ℤ)) ≤
              2 * (((p : ℤ) - 1) * ((N : ℤ) - 2) + 4) * ((H : ℤ) - (r : ℤ)) := by
            have hHr_neg : (H : ℤ) - (r : ℤ) ≤ 0 := by omega
            nlinarith only [h2B, hHr_neg]
          linarith only [hsum_le, hBsub]
        have hFlo := case1_Flo_nonpos hp hN2 hr2 hrN h5N hH2 hHr hvp0_cases
        linarith only [h4diff, hFlo]

/-! ### 4. Main theorem: Sharpened Gouvêa bound for unramified ghost slopes -/

private lemma padicNormAddVal_eval_ghostCoeffPoly_nonneg {p : ℕ} [Fact p.Prime] (a s n : ℕ)
    (k : ℤ) :
    (0 : WithTop ℝ) ≤ padicNormAddVal p ℚ_[p]
      (Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p]))
        ((weightPoint p k : ℤ_[p]) : ℚ_[p]) (ghostCoeffPoly p a s n)) := by
  have heval :
      Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p]))
        ((weightPoint p k : ℤ_[p]) : ℚ_[p]) (ghostCoeffPoly p a s n) =
      (((ghostCoeffPoly p a s n).eval (weightPoint p k) : ℤ_[p]) : ℚ_[p]) :=
    (Polynomial.hom_eval₂ (ghostCoeffPoly p a s n) (RingHom.id ℤ_[p])
      PadicInt.Coe.ringHom (weightPoint p k)).symm
  rw [heval]
  set z : ℤ_[p] := (ghostCoeffPoly p a s n).eval (weightPoint p k)
  by_cases hz : (z : ℚ_[p]) = 0
  · rw [hz, (padicNormAddVal p ℚ_[p]).map_zero]; exact le_top
  · rw [padicNormAddVal_apply_of_ne_zero hz]
    exact WithTop.coe_le_coe.mpr (by
      have hlogp : 0 < Real.log (p : ℝ) :=
        Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
      have hnorm : ‖(z : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one z
      have hlog : Real.log ‖(z : ℚ_[p])‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) hnorm
      exact div_nonneg (neg_nonneg.mpr hlog) hlogp.le)

/-- **Sharpened Gouvêa bound for unramified ghost slopes** (Liu–Truong–Xiao–Zhao, Proposition 4.28,
proved unconditionally under standard Lean axioms): for `7 ≤ p`, `1 ≤ a ≤ p - 4`, `s < p - 1`, and
`i < unramifiedClassicalRank p a s k_bullet`, the `i`-th classical ghost slope at
`k = ghostWeight p a s k_bullet` is bounded above by the sharpened threshold
`((p - 1) / 2) * (d_k^ur - 1) - δ_ε + β_{[d_k^ur - 1]}`, which in turn is bounded above by
Gouvêa's classical integer threshold `⌊(k - 1 - min(a + 1, p - 2 - a)) / (p + 1)⌋`. -/
theorem ghostGouveaSharpBound
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (k_bullet i : ℕ) (hi : (i : ℤ) < unramifiedClassicalRank p a s k_bullet) :
    ghostClassicalSlope p a s (ghostWeight p a s k_bullet : ℤ) i ≤
        ((p : ℝ) - 1) / 2 * ((unramifiedClassicalRank p a s k_bullet : ℝ) - 1) -
          (deltaShift p a s : ℝ) +
          gouveaBetaShift p a s (unramifiedClassicalRank p a s k_bullet - 1).toNat ∧
      ((p : ℝ) - 1) / 2 * ((unramifiedClassicalRank p a s k_bullet : ℝ) - 1) -
          (deltaShift p a s : ℝ) +
          gouveaBetaShift p a s (unramifiedClassicalRank p a s k_bullet - 1).toNat ≤
        ((((ghostWeight p a s k_bullet : ℤ) - 1 -
          min ((a : ℤ) + 1) ((p : ℤ) - 2 - (a : ℤ))) / ((p : ℤ) + 1) : ℤ) : ℝ) := by
  have hN_pos : 0 < unramifiedClassicalRank p a s k_bullet := lt_of_le_of_lt (by positivity) hi
  refine ⟨?_, ghostSharpBound_le_gouvea hp ha1 ha2 hs k_bullet hN_pos⟩
  set N : ℕ := (unramifiedClassicalRank p a s k_bullet).toNat
  have hN_cast : (N : ℤ) = unramifiedClassicalRank p a s k_bullet := Int.toNat_of_nonneg (by omega)
  have hN1 : 1 ≤ N := by omega
  have hiN : i < N := by omega
  have hN_real : (unramifiedClassicalRank p a s k_bullet : ℝ) = (N : ℝ) := by
    exact_mod_cast hN_cast.symm
  rw [hN_real, show (unramifiedClassicalRank p a s k_bullet - 1).toNat = N - 1 by omega,
    ghostSharpBound_eq_int hp N hN1]
  set m : ℕ := N - 1
  set B : ℤ := ghostUnramifiedKmax p a s (m : ℤ) - ((m : ℤ) + deltaShift p a s) + 1
  have hB_eq : ((ghostUnramifiedKmax p a s ((N : ℤ) - 1) -
      (((N : ℤ) - 1) + deltaShift p a s) + 1 : ℤ) : ℝ) = (B : ℝ) := by
    have hm_z : (m : ℤ) = (N : ℤ) - 1 := by dsimp [m]; omega
    rw [← hm_z]
  rw [hB_eq, ghostClassicalSlope_eq, ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def]
  set w_k : ℚ_[p] := ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])
  set v : ℕ → WithTop ℝ := fun n ↦
    padicNormAddVal p ℚ_[p]
      (PowerSeries.coeff n (evalGhostSeries p a s
        ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_k))
  have hv_eq : ∀ n : ℕ, v n = padicNormAddVal p ℚ_[p]
      (Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_k
        (ghostCoeffPoly p a s n)) := fun n ↦ by
    dsimp [v]; rw [coeff_evalGhostSeries]
  have hv_adm : TauCeti.IsAdmissible v := by
    rw [TauCeti.isAdmissible_iff]
    refine ⟨0, 0, fun n ↦ ?_⟩
    rw [hv_eq n]
    simpa using padicNormAddVal_eval_ghostCoeffPoly_nonneg (p := p) a s n
      (ghostWeight p a s k_bullet : ℤ)
  have hv_sum : ∀ n : ℕ, n ≤ N → v n =
      (((∑ x ∈ Finset.Icc 1 k_bullet,
          ghostExp p a s n (k_bullet - x) * (1 + x.factorization p) : ℕ) : ℝ) : WithTop ℝ) :=
    fun n hn ↦ by
      rw [hv_eq n]
      exact padicNormAddVal_eval_ghostCoeffPoly_eq_sum hp ha2 hs (by omega)
  have hvN_ne : v N ≠ ⊤ := by rw [hv_sum N le_rfl]; exact WithTop.coe_ne_top
  refine ghostUnitSlope_le_of_secant hv_adm hN1 hvN_ne (fun j hj ↦ ?_) hiN
  refine ⟨by rw [hv_sum j hj]; exact WithTop.coe_ne_top, ?_⟩
  rw [hv_sum N le_rfl, hv_sum j hj, WithTop.untop₀_coe, WithTop.untop₀_coe]
  rcases eq_or_lt_of_le hj with rfl | hjN
  · simp
  · have hsec_int :
        (∑ x ∈ Finset.Icc 1 k_bullet,
            (ghostExp p a s N (k_bullet - x) : ℤ) * ((1 + x.factorization p : ℕ) : ℤ)) -
          (∑ x ∈ Finset.Icc 1 k_bullet,
            (ghostExp p a s j (k_bullet - x) : ℤ) * ((1 + x.factorization p : ℕ) : ℤ)) ≤
          B * ((N - j : ℕ) : ℤ) := by
      by_cases h8j : 3 * N < 8 * j
      · exact secant_bound_case2 hp ha1 ha2 hs hN_cast.symm hN1 hjN h8j
      · exact secant_bound_case1 hp ha1 ha2 hs hN_cast.symm hN1 hjN (by omega)
    have hcast_sum : ∀ n : ℕ,
        (((∑ x ∈ Finset.Icc 1 k_bullet,
            ghostExp p a s n (k_bullet - x) * (1 + x.factorization p) : ℕ) : ℤ)) =
          ∑ x ∈ Finset.Icc 1 k_bullet,
            (ghostExp p a s n (k_bullet - x) : ℤ) * ((1 + x.factorization p : ℕ) : ℤ) :=
      fun n ↦ by push_cast; rfl
    have hsec_z :
        (((∑ x ∈ Finset.Icc 1 k_bullet,
              ghostExp p a s N (k_bullet - x) * (1 + x.factorization p) : ℕ) : ℤ)) -
          (((∑ x ∈ Finset.Icc 1 k_bullet,
              ghostExp p a s j (k_bullet - x) * (1 + x.factorization p) : ℕ) : ℤ)) ≤
          B * ((N - j : ℕ) : ℤ) := by
      rw [hcast_sum N, hcast_sum j]; exact hsec_int
    have hsec_real :
        (((∑ x ∈ Finset.Icc 1 k_bullet,
              ghostExp p a s N (k_bullet - x) * (1 + x.factorization p) : ℕ) : ℤ) : ℝ) -
          (((∑ x ∈ Finset.Icc 1 k_bullet,
              ghostExp p a s j (k_bullet - x) * (1 + x.factorization p) : ℕ) : ℤ) : ℝ) ≤
          (B : ℝ) * (((N - j : ℕ) : ℤ) : ℝ) := by
      exact_mod_cast hsec_z
    simpa only [Int.cast_natCast] using hsec_real

/-- Unramified ghost valuation secant upper bound (`[LTXZ24]`, Proposition 4.28): for `7 ≤ p`,
`1 ≤ a ≤ p - 4`, `s < p - 1`, and `0 ≤ j ≤ N := (unramifiedClassicalRank p a s k_bullet).toNat`,
both `g_N(w_k)` and `g_j(w_k)` are nonzero in `ℚ_[p]` and satisfy
`v_p(g_N(w_k)) - v_p(g_j(w_k)) ≤ ⌊(k - 1 - min(a + 1, p - 2 - a)) / (p + 1)⌋ * (N - j)`. -/
theorem ghostVal_unramified_secant_le
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (k_bullet j : ℕ)
    (hj : (j : ℤ) ≤ unramifiedClassicalRank p a s k_bullet) :
    let N : ℕ := (unramifiedClassicalRank p a s k_bullet).toNat
    let w_k : ℚ_[p] := ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])
    Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_k
        (ghostCoeffPoly p a s j) ≠ 0 ∧
      (padicNormAddVal p ℚ_[p]
        (Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_k
          (ghostCoeffPoly p a s N))).untop₀ -
      (padicNormAddVal p ℚ_[p]
        (Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_k
          (ghostCoeffPoly p a s j))).untop₀ ≤
        ((((ghostWeight p a s k_bullet : ℤ) - 1 -
          min ((a : ℤ) + 1) ((p : ℤ) - 2 - (a : ℤ))) / ((p : ℤ) + 1) : ℤ) : ℝ) *
          ((N - j : ℕ) : ℝ) := by
  intro N w_k
  have hN_nn : 0 ≤ unramifiedClassicalRank p a s k_bullet := by
    have ⟨_, _, _, _, hu2d⟩ := ghostUrShift_relations hp ha1 ha2 hs
    have ⟨_, hd1⟩ := ghostDeltaShift_bounds (a := a) hp hs
    rw [unramifiedClassicalRank_eq]
    have h1 : -1 ≤ ((k_bullet : ℤ) - urShift1 p a s) / ((p : ℤ) + 1) :=
      Int.le_ediv_of_mul_le (by omega) (by omega)
    have h2 : -1 ≤ ((k_bullet : ℤ) - urShift2 p a s) / ((p : ℤ) + 1) :=
      Int.le_ediv_of_mul_le (by omega) (by omega)
    omega
  have hN_cast : (N : ℤ) = unramifiedClassicalRank p a s k_bullet := Int.toNat_of_nonneg hN_nn
  have hj_le_N : j ≤ N := by omega
  have hv_sum : ∀ n : ℕ, n ≤ N →
      padicNormAddVal p ℚ_[p]
        (Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_k
          (ghostCoeffPoly p a s n)) =
      (((∑ x ∈ Finset.Icc 1 k_bullet,
          ghostExp p a s n (k_bullet - x) * (1 + x.factorization p) : ℕ) : ℝ) : WithTop ℝ) :=
    fun n hn ↦ padicNormAddVal_eval_ghostCoeffPoly_eq_sum hp ha2 hs (by omega)
  have hne_j : Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_k
      (ghostCoeffPoly p a s j) ≠ 0 := by
    intro h0
    have hv := hv_sum j hj_le_N
    rw [h0, AddValuation.map_zero] at hv
    exact WithTop.top_ne_coe hv
  refine ⟨hne_j, ?_⟩
  rcases Nat.eq_zero_or_pos N with hN0 | hN1
  · have hjN_eq : j = N := by omega
    rw [hjN_eq, sub_self, Nat.sub_self]
    simp
  · have hbound := ghostSharpBound_le_gouvea hp ha1 ha2 hs k_bullet (by omega)
    have hN_real : (unramifiedClassicalRank p a s k_bullet : ℝ) = (N : ℝ) := by
      exact_mod_cast hN_cast.symm
    rw [hN_real, show (unramifiedClassicalRank p a s k_bullet - 1).toNat = N - 1 by omega,
      ghostSharpBound_eq_int hp N hN1] at hbound
    set m : ℕ := N - 1
    set B : ℤ := ghostUnramifiedKmax p a s (m : ℤ) - ((m : ℤ) + deltaShift p a s) + 1
    have hB_le : (B : ℝ) ≤ ((((ghostWeight p a s k_bullet : ℤ) - 1 -
        min ((a : ℤ) + 1) ((p : ℤ) - 2 - (a : ℤ))) / ((p : ℤ) + 1) : ℤ) : ℝ) := by
      have hm_z : (m : ℤ) = (N : ℤ) - 1 := by dsimp [m]; omega
      simpa [B, hm_z] using hbound
    rcases eq_or_lt_of_le hj_le_N with rfl | hjN
    · simp
    · have hsec_int :
          (∑ x ∈ Finset.Icc 1 k_bullet,
              (ghostExp p a s N (k_bullet - x) : ℤ) * ((1 + x.factorization p : ℕ) : ℤ)) -
            (∑ x ∈ Finset.Icc 1 k_bullet,
              (ghostExp p a s j (k_bullet - x) : ℤ) * ((1 + x.factorization p : ℕ) : ℤ)) ≤
            B * ((N - j : ℕ) : ℤ) := by
        by_cases h8j : 3 * N < 8 * j
        · exact secant_bound_case2 hp ha1 ha2 hs hN_cast.symm hN1 hjN h8j
        · exact secant_bound_case1 hp ha1 ha2 hs hN_cast.symm hN1 hjN (by omega)
      have hcast_sum : ∀ n : ℕ,
          (((∑ x ∈ Finset.Icc 1 k_bullet,
              ghostExp p a s n (k_bullet - x) * (1 + x.factorization p) : ℕ) : ℤ)) =
            ∑ x ∈ Finset.Icc 1 k_bullet,
              (ghostExp p a s n (k_bullet - x) : ℤ) * ((1 + x.factorization p : ℕ) : ℤ) :=
        fun n ↦ by push_cast; rfl
      have hsec_z :
          (((∑ x ∈ Finset.Icc 1 k_bullet,
                ghostExp p a s N (k_bullet - x) * (1 + x.factorization p) : ℕ) : ℤ)) -
            (((∑ x ∈ Finset.Icc 1 k_bullet,
                ghostExp p a s j (k_bullet - x) * (1 + x.factorization p) : ℕ) : ℤ)) ≤
            B * ((N - j : ℕ) : ℤ) := by
        rw [hcast_sum N, hcast_sum j]; exact hsec_int
      have hsec_real :
          (padicNormAddVal p ℚ_[p]
            (Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_k
              (ghostCoeffPoly p a s N))).untop₀ -
          (padicNormAddVal p ℚ_[p]
            (Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_k
              (ghostCoeffPoly p a s j))).untop₀ ≤
            (B : ℝ) * ((N - j : ℕ) : ℝ) := by
        rw [hv_sum N le_rfl, hv_sum j hj_le_N, WithTop.untop₀_coe, WithTop.untop₀_coe]
        exact_mod_cast hsec_z
      exact hsec_real.trans (mul_le_mul_of_nonneg_right hB_le (by positivity))

/-! ### 5. Non-degeneracy witness -/

example : let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ghostClassicalSlope 7 2 0 (ghostWeight 7 2 0 5 : ℤ) 1 ≤
        ((7 : ℝ) - 1) / 2 * ((unramifiedClassicalRank 7 2 0 5 : ℝ) - 1) -
          (deltaShift 7 2 0 : ℝ) +
          gouveaBetaShift 7 2 0 (unramifiedClassicalRank 7 2 0 5 - 1).toNat ∧
      ((7 : ℝ) - 1) / 2 * ((unramifiedClassicalRank 7 2 0 5 : ℝ) - 1) -
          (deltaShift 7 2 0 : ℝ) +
          gouveaBetaShift 7 2 0 (unramifiedClassicalRank 7 2 0 5 - 1).toNat ≤
        ((((ghostWeight 7 2 0 5 : ℤ) - 1 -
          min ((2 : ℤ) + 1) ((7 : ℤ) - 2 - (2 : ℤ))) / ((7 : ℤ) + 1) : ℤ) : ℝ) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ghostGouveaSharpBound 7 (a := 2) (s := 0) (by decide) (by decide) (by decide) (by decide)
    5 1 (by simp only [unramifiedClassicalRank_eq, urShift1_eq, urShift2_eq, deltaShift_eq,
      modSubOne_eq]; decide)

example : let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let N : ℕ := (unramifiedClassicalRank 7 2 0 5).toNat
    let w_k : ℚ_[7] := ((weightPoint 7 (ghostWeight 7 2 0 5 : ℤ) : ℤ_[7]) : ℚ_[7])
    Polynomial.eval₂ ((algebraMap ℚ_[7] ℚ_[7]).comp (algebraMap ℤ_[7] ℚ_[7])) w_k
        (ghostCoeffPoly 7 2 0 1) ≠ 0 ∧
      (padicNormAddVal 7 ℚ_[7]
        (Polynomial.eval₂ ((algebraMap ℚ_[7] ℚ_[7]).comp (algebraMap ℤ_[7] ℚ_[7])) w_k
          (ghostCoeffPoly 7 2 0 N))).untop₀ -
      (padicNormAddVal 7 ℚ_[7]
        (Polynomial.eval₂ ((algebraMap ℚ_[7] ℚ_[7]).comp (algebraMap ℤ_[7] ℚ_[7])) w_k
          (ghostCoeffPoly 7 2 0 1))).untop₀ ≤
        ((((ghostWeight 7 2 0 5 : ℤ) - 1 -
          min ((2 : ℤ) + 1) ((7 : ℤ) - 2 - (2 : ℤ))) / ((7 : ℤ) + 1) : ℤ) : ℝ) *
          ((N - 1 : ℕ) : ℝ) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ghostVal_unramified_secant_le 7 (a := 2) (s := 0) (by decide) (by decide) (by decide)
    (by decide) 5 1 (by simp only [unramifiedClassicalRank_eq, urShift1_eq, urShift2_eq,
      deltaShift_eq, modSubOne_eq]; decide)

end PaperLib.ModularForm.GhostSeries
