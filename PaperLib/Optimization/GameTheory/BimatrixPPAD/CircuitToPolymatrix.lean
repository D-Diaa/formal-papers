module

public import PaperLib.Optimization.GameTheory.BimatrixPPAD.SpernerPolymatrix

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bit-Extraction, Circuit Simulation, and Witness Recovery for the Bimatrix Reduction

This module completes the semantic soundness proof for `spernerBimatrixGame I` by proving:
1. Exact binary bit-extraction (`bit_ladder_exact`) on clean coordinates of an $\varepsilon$-WSNE.
2. Exact simulation of `spernerCircuit I` (`clean_sample_outputs`) on clean $7 \times 7$ grid
   samples.
3. Existence of a trichromatic unit square in the $7 \times 7$ sample neighborhood
   (`exists_trichromatic_of_wsne`) by pigeonhole on the clean rows and columns.
4. Witness recovery (`recoverEOLSolution`, `isEndOfTheLineSolution_recoverEOLSolution`) mapping any
   rational Nash equilibrium of `spernerBimatrixGame I` to a valid `EndOfTheLine` solution of `I`.

## Main declarations

- `PaperLib.Optimization.GameTheory.BimatrixPPAD.zeroIsEOLSolution`:
  decidable check for whether the origin vertex is already an `EndOfTheLine` solution.
- `PaperLib.Optimization.GameTheory.BimatrixPPAD.recoverEOLSolution`:
  witness recovery map from a rational Nash equilibrium of `spernerBimatrixGame I`.
- `PaperLib.Optimization.GameTheory.BimatrixPPAD.isEndOfTheLineSolution_recoverEOLSolution`:
  every rational Nash equilibrium of `spernerBimatrixGame I` recovers a valid `EndOfTheLine`
  solution of `I`.
-/

public section

namespace PaperLib.Optimization.GameTheory.BimatrixPPAD

open _root_.Computability
open _root_.GameTheory

/-! ### Clean-Coordinate Bit-Extraction Ladder -/

private def IsCleanCoord (m : ℕ) (u : ℚ) : Prop :=
  ∀ k : ℕ, (1 / 32 : ℚ) < |(2 ^ m : ℚ) * u - (k : ℚ)|

private lemma bit_ladder_exact {m S : ℕ} {gateCode : ℕ → ℕ × ℕ × ℕ} {out1 out2 : ℕ}
    (hm : 1 ≤ m) {p q : Fin (spernerPlayerCount m S) → ℚ}
    (hwsne : IsEpsWSNE (spernerPolymatrixGame m S gateCode out1 out2) (spernerEps m) p q)
    {rIdx bIdx : Fin m → Fin (spernerPlayerCount m S)} {u : ℚ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hclean : IsCleanCoord m u)
    (hrL : ∀ j : Fin m, (spernerPolymatrixGame m S gateCode out1 out2).advL q (rIdx j) =
      1 / 2 - q (rIdx j))
    (hbL : ∀ j : Fin m, (spernerPolymatrixGame m S gateCode out1 out2).advL q (bIdx j) =
      q (bIdx j) - 1 / 2)
    (hr0 : (spernerPolymatrixGame m S gateCode out1 out2).advR p (rIdx ⟨0, by omega⟩) =
      p (rIdx ⟨0, by omega⟩) - u)
    (hrStep : ∀ (k : ℕ) (hk : k + 1 < m),
      (spernerPolymatrixGame m S gateCode out1 out2).advR p (rIdx ⟨k + 1, hk⟩) =
        p (rIdx ⟨k + 1, hk⟩) - (2 * p (rIdx ⟨k, by omega⟩) - p (bIdx ⟨k, by omega⟩)))
    (hbR : ∀ j : Fin m, (spernerPolymatrixGame m S gateCode out1 out2).advR p (bIdx j) =
      p (rIdx j) - 1 / 2) :
    let ix := Int.toNat ⌊(2 ^ m : ℚ) * u⌋
    ix < 2 ^ m ∧ ∀ j : Fin m, p (bIdx j) = boolToRat (ix.testBit (m - 1 - j.1)) := by
  set ε := spernerEps m
  have hP_ge : (16 : ℚ) ≤ (spernerScalePow m : ℚ) := spernerScalePow_ge_sixteen hm
  have hε0 : 0 ≤ ε := by dsimp only [ε]; rw [spernerEps_def]; positivity
  have hε_lt : ε < 1 / 2 := by
    dsimp only [ε]; rw [spernerEps_def]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hε_eq : ε = 1 / ((2 : ℚ) ^ (2 * m + 8)) := by
    dsimp only [ε]; rw [spernerEps_def, spernerScalePow_def]; push_cast
    rw [show 2 * m + 8 = (m + 3) + (m + 3) + 2 by omega, pow_add, pow_add]; ring
  set ix := Int.toNat ⌊(2 ^ m : ℚ) * u⌋
  have hfl_nonneg : (0 : ℤ) ≤ ⌊(2 ^ m : ℚ) * u⌋ :=
    Int.floor_nonneg.mpr (by positivity)
  have hix_cast : (ix : ℚ) = (⌊(2 ^ m : ℚ) * u⌋ : ℚ) := by
    have : (ix : ℤ) = ⌊(2 ^ m : ℚ) * u⌋ := Int.toNat_of_nonneg hfl_nonneg
    exact_mod_cast this
  have hix_le : (ix : ℚ) ≤ (2 ^ m : ℚ) * u := by rw [hix_cast]; exact Int.floor_le _
  have hix_lt_q : (2 ^ m : ℚ) * u < (ix : ℚ) + 1 := by rw [hix_cast]; exact Int.lt_floor_add_one _
  have hix_lt : ix < 2 ^ m := by
    have h1 : (ix : ℚ) < (2 ^ m : ℚ) :=
      lt_of_le_of_lt hix_le (by nlinarith [pow_pos (by norm_num : (0 : ℚ) < 2) m])
    exact_mod_cast h1
  have hlow : (ix : ℚ) + 1 / 32 < (2 ^ m : ℚ) * u := by
    have h := hclean ix
    rw [abs_of_nonneg (by linarith)] at h; linarith
  have hhi : (2 ^ m : ℚ) * u < (ix : ℚ) + 1 - 1 / 32 := by
    have h := hclean (ix + 1)
    push_cast at h
    rw [abs_of_neg (by linarith)] at h; linarith
  let rem : ℕ → ℚ := fun j ↦ (2 ^ j : ℚ) * u - ((ix / 2 ^ (m - j) : ℕ) : ℚ)
  have hrem_bds : ∀ j ≤ m,
      (1 / (2 ^ (m - j + 5) : ℚ) < rem j ∧ rem j < 1 - 1 / (2 ^ (m - j + 5) : ℚ)) := by
    intro j hj
    have hpow_split : (2 : ℚ) ^ m = (2 : ℚ) ^ j * (2 : ℚ) ^ (m - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    have hpos : (0 : ℚ) < (2 : ℚ) ^ (m - j) := by positivity
    have hdivmod : (ix : ℚ) = ((2 ^ (m - j) : ℕ) : ℚ) * ((ix / 2 ^ (m - j) : ℕ) : ℚ) +
        ((ix % 2 ^ (m - j) : ℕ) : ℚ) := by
      have := Nat.div_add_mod ix (2 ^ (m - j)); exact_mod_cast this.symm
    have hmod_lt : ((ix % 2 ^ (m - j) : ℕ) : ℚ) ≤ (2 : ℚ) ^ (m - j) - 1 := by
      have hlt : ix % 2 ^ (m - j) + 1 ≤ 2 ^ (m - j) := Nat.mod_lt ix (Nat.two_pow_pos _)
      have : ((ix % 2 ^ (m - j) : ℕ) : ℚ) + 1 ≤ (2 : ℚ) ^ (m - j) := by exact_mod_cast hlt
      linarith
    have hmod_ge : (0 : ℚ) ≤ ((ix % 2 ^ (m - j) : ℕ) : ℚ) := by positivity
    have hmul : (2 : ℚ) ^ (m - j) * rem j = (2 : ℚ) ^ m * u - (ix : ℚ) +
        ((ix % 2 ^ (m - j) : ℕ) : ℚ) := by
      dsimp only [rem]; rw [hpow_split, hdivmod]; push_cast; ring
    have hpow5 : (2 : ℚ) ^ (m - j + 5) = (2 : ℚ) ^ (m - j) * 32 := by rw [pow_add]; norm_num
    constructor
    · rw [div_lt_iff₀ (by positivity), hpow5]
      nlinarith
    · rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity), hpow5]
      nlinarith
  have hrem_half : ∀ (j : ℕ) (hj : j < m),
      let b := ix.testBit (m - 1 - j)
      (b = true → 1 / 2 + 1 / (2 ^ (m - j + 5) : ℚ) < rem j) ∧
      (b = false → rem j < 1 / 2 - 1 / (2 ^ (m - j + 5) : ℚ)) := by
    intro j hj
    set k := m - 1 - j
    have hmj : m - j = k + 1 := by omega
    have hpow_split : (2 : ℚ) ^ m = (2 : ℚ) ^ j * (2 : ℚ) ^ (k + 1) := by
      rw [← pow_add, show j + (k + 1) = m by omega]
    have hdivmod : (ix : ℚ) = ((2 ^ (k + 1) : ℕ) : ℚ) * ((ix / 2 ^ (k + 1) : ℕ) : ℚ) +
        ((ix % 2 ^ (k + 1) : ℕ) : ℚ) := by
      have := Nat.div_add_mod ix (2 ^ (k + 1)); exact_mod_cast this.symm
    have hmul : (2 : ℚ) ^ (k + 1) * rem j = (2 : ℚ) ^ m * u - (ix : ℚ) +
        ((ix % 2 ^ (k + 1) : ℕ) : ℚ) := by
      dsimp only [rem]; rw [hmj, hpow_split, hdivmod]; push_cast; ring
    have hpow5 : (2 : ℚ) ^ (m - j + 5) = (2 : ℚ) ^ (k + 1) * 32 := by
      rw [hmj, pow_add]; norm_num
    have hmod_split : ix % 2 ^ (k + 1) = ix % 2 ^ k + 2 ^ k * (ix / 2 ^ k % 2) := by
      rw [pow_succ, Nat.mod_mul]
    have hbit_eq : ix.testBit k = decide (ix / 2 ^ k % 2 = 1) :=
      Nat.testBit_eq_decide_div_mod_eq
    have hmodk_lt : ix % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hpowk1 : (2 : ℚ) ^ (k + 1) = 2 * (2 : ℚ) ^ k := by rw [pow_succ]; ring
    have hpos : (0 : ℚ) < (2 : ℚ) ^ (k + 1) := by positivity
    constructor
    · intro hb
      have hpar : ix / 2 ^ k % 2 = 1 := by rw [hbit_eq, decide_eq_true_eq] at hb; exact hb
      have hge : 2 ^ k ≤ ix % 2 ^ (k + 1) := by rw [hmod_split, hpar]; omega
      have hgeq : (2 : ℚ) ^ k ≤ ((ix % 2 ^ (k + 1) : ℕ) : ℚ) := by exact_mod_cast hge
      have hgoal : (2 : ℚ) ^ (k + 1) * (1 / 2 + 1 / (2 ^ (m - j + 5) : ℚ)) <
          (2 : ℚ) ^ (k + 1) * rem j := by
        rw [hmul, hpow5]
        have h32 : (2 : ℚ) ^ (k + 1) * (1 / ((2 : ℚ) ^ (k + 1) * 32)) = 1 / 32 := by
          field_simp [hpos.ne']
        rw [mul_add, h32, hpowk1]; linarith
      exact lt_of_mul_lt_mul_left hgoal hpos.le
    · intro hb
      have hpar : ix / 2 ^ k % 2 = 0 := by
        rw [hbit_eq, decide_eq_false_iff_not] at hb; omega
      have hlt : ix % 2 ^ (k + 1) + 1 ≤ 2 ^ k := by rw [hmod_split, hpar]; omega
      have hltq : ((ix % 2 ^ (k + 1) : ℕ) : ℚ) + 1 ≤ (2 : ℚ) ^ k := by exact_mod_cast hlt
      have hgoal : (2 : ℚ) ^ (k + 1) * rem j <
          (2 : ℚ) ^ (k + 1) * (1 / 2 - 1 / (2 ^ (m - j + 5) : ℚ)) := by
        rw [hmul, hpow5]
        have h32 : (2 : ℚ) ^ (k + 1) * (1 / ((2 : ℚ) ^ (k + 1) * 32)) = 1 / 32 := by
          field_simp [hpos.ne']
        rw [mul_sub, h32, hpowk1]; linarith
      exact lt_of_mul_lt_mul_left hgoal hpos.le
  have hrem_step : ∀ (j : ℕ) (hj : j < m),
      2 * rem j - boolToRat (ix.testBit (m - 1 - j)) = rem (j + 1) := by
    intro j hj
    set k := m - 1 - j
    have hmj : m - j = k + 1 := by omega
    have hmj1 : m - (j + 1) = k := by omega
    have hdiv_step : ix / 2 ^ k = 2 * (ix / 2 ^ (k + 1)) + (ix / 2 ^ k % 2) := by
      have h1 : ix / 2 ^ (k + 1) = (ix / 2 ^ k) / 2 := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [h1]; have := Nat.div_add_mod (ix / 2 ^ k) 2; omega
    have hbit_rat : boolToRat (ix.testBit k) = ((ix / 2 ^ k % 2 : ℕ) : ℚ) := by
      rw [boolToRat_def, Nat.testBit_eq_decide_div_mod_eq]
      have hpar : ix / 2 ^ k % 2 = 0 ∨ ix / 2 ^ k % 2 = 1 := by omega
      rcases hpar with h0 | h1
      · simp [h0]
      · simp [h1]
    have hdiv_q : ((ix / 2 ^ k : ℕ) : ℚ) =
        2 * ((ix / 2 ^ (k + 1) : ℕ) : ℚ) + ((ix / 2 ^ k % 2 : ℕ) : ℚ) := by
      exact_mod_cast hdiv_step
    dsimp only [rem]; rw [hmj, hmj1, hbit_rat, hdiv_q, pow_succ]; ring
  have herr_small : ∀ (j : ℕ) (hj : j < m),
      (2 : ℚ) ^ (j + 2) * ε < 1 / (2 ^ (m - j + 5) : ℚ) := by
    intro j hj
    rw [hε_eq, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    have hexp : j + 2 + (m - j + 5) < 2 * m + 8 := by omega
    exact pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) hexp
  have hind : ∀ (j : ℕ) (hj : j < m),
      |p (rIdx ⟨j, hj⟩) - rem j| ≤ ((2 : ℚ) ^ (j + 1) - 1) * ε ∧
      p (bIdx ⟨j, hj⟩) = boolToRat (ix.testBit (m - 1 - j)) := by
    intro j
    induction j with
    | zero =>
      intro h0
      have hrem0 : rem 0 = u := by
        dsimp only [rem]; rw [pow_zero, one_mul, Nat.sub_zero, Nat.div_eq_of_lt hix_lt]; simp
      have hclamp0 : max (0 : ℚ) (min 1 u) = u := by
        rw [min_eq_right hu1.le, max_eq_right hu0]
      have herr0' : |p (rIdx ⟨0, h0⟩) - rem 0| ≤ ε := by
        have hc := hwsne.clampedAffine hε0 hε_lt hr0 (hrL ⟨0, h0⟩)
        rw [hclamp0] at hc; rw [hrem0]; exact hc
      have herr0 : |p (rIdx ⟨0, h0⟩) - rem 0| ≤ ((2 : ℚ) ^ (0 + 1) - 1) * ε := by
        have hcoef : ((2 : ℚ) ^ (0 + 1) - 1) * ε = ε := by norm_num
        rw [hcoef]; exact herr0'
      refine ⟨herr0, ?_⟩
      have hsm := herr_small 0 h0
      have hhalf := hrem_half 0 h0
      have hbound : 2 * ε < 1 / (2 ^ (m - 0 + 5) : ℚ) := by
        have h1 : 2 * ε ≤ (2 : ℚ) ^ (0 + 2) * ε := by
          have : (2 : ℚ) ^ (0 + 2) * ε = 4 * ε := by norm_num
          linarith
        exact lt_of_le_of_lt h1 hsm
      cases hb : ix.testBit (m - 1 - 0)
      · rw [boolToRat_def]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hr_lt := hhalf.2 hb
        exact hwsne.threshold_lt hε_lt (hbR ⟨0, h0⟩) (hbL ⟨0, h0⟩)
          (by linarith [(abs_le.mp herr0').2, hbound, hr_lt])
      · rw [boolToRat_def]; simp only [↓reduceIte]
        have hr_gt := hhalf.1 hb
        exact hwsne.threshold_gt hε_lt (hbR ⟨0, h0⟩) (hbL ⟨0, h0⟩)
          (by linarith [(abs_le.mp herr0').1, hbound, hr_gt])
    | succ j ih =>
      intro hj1
      obtain ⟨herr_prev, hbit_prev⟩ := ih (by omega)
      set expr := 2 * p (rIdx ⟨j, by omega⟩) - p (bIdx ⟨j, by omega⟩)
      have hexpr_diff : |expr - rem (j + 1)| ≤ 2 * (((2 : ℚ) ^ (j + 1) - 1) * ε) := by
        have hsub : expr - rem (j + 1) = 2 * (p (rIdx ⟨j, by omega⟩) - rem j) := by
          dsimp only [expr]; rw [hbit_prev, ← hrem_step j (by omega)]; ring
        rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
        linarith
      have hrem_in := hrem_bds (j + 1) (by omega)
      have hsm_prev := herr_small j (by omega)
      have hpow_step : (1 : ℚ) / (2 ^ (m - j + 5) : ℚ) ≤ 1 / (2 ^ (m - (j + 1) + 5) : ℚ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h2err : 2 * (((2 : ℚ) ^ (j + 1) - 1) * ε) < 1 / (2 ^ (m - (j + 1) + 5) : ℚ) := by
        have h1 : 2 * (((2 : ℚ) ^ (j + 1) - 1) * ε) ≤ (2 : ℚ) ^ (j + 2) * ε := by
          have hpow : (2 : ℚ) ^ (j + 2) = 2 * (2 : ℚ) ^ (j + 1) := by rw [pow_succ]; ring
          have hdiff : (2 : ℚ) ^ (j + 2) * ε - 2 * (((2 : ℚ) ^ (j + 1) - 1) * ε) = 2 * ε := by
            rw [hpow]; ring
          linarith
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le hsm_prev hpow_step)
      have hexpr0 : 0 ≤ expr := by linarith [(abs_le.mp hexpr_diff).1, hrem_in.1]
      have hexpr1 : expr ≤ 1 := by linarith [(abs_le.mp hexpr_diff).2, hrem_in.2]
      have hclamp : max (0 : ℚ) (min 1 expr) = expr := by
        rw [min_eq_right hexpr1, max_eq_right hexpr0]
      have hc := hwsne.clampedAffine hε0 hε_lt (hrStep j hj1) (hrL ⟨j + 1, hj1⟩)
      rw [hclamp] at hc
      have herr_cur : |p (rIdx ⟨j + 1, hj1⟩) - rem (j + 1)| ≤
          ((2 : ℚ) ^ (j + 1 + 1) - 1) * ε := by
        have htri := abs_sub_le (p (rIdx ⟨j + 1, hj1⟩)) expr (rem (j + 1))
        have hEq : ((2 : ℚ) ^ (j + 1 + 1) - 1) * ε = 2 * (((2 : ℚ) ^ (j + 1) - 1) * ε) + ε := by
          rw [pow_succ]; ring
        rw [hEq]; linarith
      refine ⟨herr_cur, ?_⟩
      have hsm := herr_small (j + 1) hj1
      have hhalf := hrem_half (j + 1) hj1
      have hbound : ((2 : ℚ) ^ (j + 1 + 1) - 1) * ε + ε < 1 / (2 ^ (m - (j + 1) + 5) : ℚ) := by
        have h1 : ((2 : ℚ) ^ (j + 1 + 1) - 1) * ε + ε = (2 : ℚ) ^ (j + 1 + 1) * ε := by ring
        have h2 : (2 : ℚ) ^ (j + 1 + 1) * ε ≤ (2 : ℚ) ^ (j + 1 + 2) * ε :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hε0
        rw [h1]; exact lt_of_le_of_lt h2 hsm
      cases hb : ix.testBit (m - 1 - (j + 1))
      · rw [boolToRat_def]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact hwsne.threshold_lt hε_lt (hbR ⟨j + 1, hj1⟩) (hbL ⟨j + 1, hj1⟩)
          (by linarith [(abs_le.mp herr_cur).2, hhalf.2 hb])
      · rw [boolToRat_def]; simp only [↓reduceIte]
        exact hwsne.threshold_gt hε_lt (hbR ⟨j + 1, hj1⟩) (hbL ⟨j + 1, hj1⟩)
          (by linarith [(abs_le.mp herr_cur).1, hhalf.1 hb])
  exact ⟨hix_lt, fun j ↦ (hind j.1 j.2).2⟩

/-! ### Exact Circuit Simulation on Clean Samples -/

private lemma clean_sample_outputs (I : EndOfTheLineInstance)
    {p q : Fin (spernerPlayerCount (I.dim + 5)
      (spernerSize I.dim I.succCircuit.size I.predCircuit.size)) → ℚ}
    (hwsne : IsEpsWSNE
      (spernerPolymatrixGame (I.dim + 5)
        (spernerSize I.dim I.succCircuit.size I.predCircuit.size)
        (spernerGateCode I)
        (spernerOut1 I.dim I.succCircuit.size I.predCircuit.size)
        (spernerOut2 I.dim I.succCircuit.size I.predCircuit.size))
      (spernerEps (I.dim + 5)) p q)
    {s : ℕ} (hs : s < 49)
    (hcx : IsCleanCoord (I.dim + 5)
      ((1 - 7 * spernerStepH (I.dim + 5)) * p ⟨0, by rw [spernerPlayerCount_def]; omega⟩ +
        ((s / 7 : ℕ) + 1 / 2 : ℚ) * spernerStepH (I.dim + 5)))
    (hcy : IsCleanCoord (I.dim + 5)
      ((1 - 7 * spernerStepH (I.dim + 5)) * p ⟨1, by rw [spernerPlayerCount_def]; omega⟩ +
        ((s % 7 : ℕ) + 1 / 2 : ℚ) * spernerStepH (I.dim + 5))) :
    let m := I.dim + 5
    let S := spernerSize I.dim I.succCircuit.size I.predCircuit.size
    let h := spernerStepH m
    let ux := (1 - 7 * h) * p ⟨0, by rw [spernerPlayerCount_def]; omega⟩ +
      ((s / 7 : ℕ) + 1 / 2 : ℚ) * h
    let uy := (1 - 7 * h) * p ⟨1, by rw [spernerPlayerCount_def]; omega⟩ +
      ((s % 7 : ℕ) + 1 / 2 : ℚ) * h
    let ix := Int.toNat ⌊(2 ^ m : ℚ) * ux⌋
    let iy := Int.toNat ⌊(2 ^ m : ℚ) * uy⌋
    let c := graphColor (2 ^ I.dim) (evalCircuitNat I.predCircuit) (evalCircuitNat I.succCircuit)
      (2 ^ m - 1) (ix, iy)
    ix < 2 ^ m ∧ iy < 2 ^ m ∧
      p ⟨2 + s * spernerBlockSize m S + (4 * m + S),
          block_idx_lt hs (by rw [spernerBlockSize_def]; omega)⟩ = boolToRat (decide (c = 1)) ∧
      p ⟨2 + s * spernerBlockSize m S + (4 * m + S + 1),
          block_idx_lt hs (by rw [spernerBlockSize_def]; omega)⟩ = boolToRat (decide (c = 2)) := by
  let m := I.dim + 5
  have hm : 1 ≤ m := by omega
  let S := spernerSize I.dim I.succCircuit.size I.predCircuit.size
  let G := spernerPolymatrixGame m S (spernerGateCode I)
    (spernerOut1 I.dim I.succCircuit.size I.predCircuit.size)
    (spernerOut2 I.dim I.succCircuit.size I.predCircuit.size)
  let base := 2 + s * spernerBlockSize m S
  have hP : (16 : ℚ) ≤ (spernerScalePow m : ℚ) := spernerScalePow_ge_sixteen hm
  have hh_pos : 0 < spernerStepH m := by rw [spernerStepH_def]; positivity
  have hh_le : 7 * spernerStepH m < 1 := by
    rw [spernerStepH_def]; rw [mul_one_div, div_lt_one (by linarith)]; linarith
  have hε_lt : spernerEps m < 1 / 2 := by
    rw [spernerEps_def, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  let ux := (1 - 7 * spernerStepH m) * p ⟨0, by rw [spernerPlayerCount_def]; omega⟩ +
    ((s / 7 : ℕ) + 1 / 2 : ℚ) * spernerStepH m
  let uy := (1 - 7 * spernerStepH m) * p ⟨1, by rw [spernerPlayerCount_def]; omega⟩ +
    ((s % 7 : ℕ) + 1 / 2 : ℚ) * spernerStepH m
  have ha_le : ((s / 7 : ℕ) : ℚ) ≤ 6 := by have : s / 7 ≤ 6 := (by omega); exact_mod_cast this
  have hb_le : ((s % 7 : ℕ) : ℚ) ≤ 6 := by have : s % 7 ≤ 6 := (by omega); exact_mod_cast this
  have hwsne_d := (isEpsWSNE_def _ _ _ _).mp hwsne
  have hp0 := hwsne_d.1 ⟨0, by rw [spernerPlayerCount_def]; omega⟩
  have hp1 := hwsne_d.1 ⟨1, by rw [spernerPlayerCount_def]; omega⟩
  have hux0 : 0 ≤ ux := by dsimp only [ux]; nlinarith [Nat.cast_nonneg (α := ℚ) (s / 7)]
  have hux1 : ux < 1 := by dsimp only [ux]; nlinarith
  have huy0 : 0 ≤ uy := by dsimp only [uy]; nlinarith [Nat.cast_nonneg (α := ℚ) (s % 7)]
  have huy1 : uy < 1 := by dsimp only [uy]; nlinarith
  have hx_lad := bit_ladder_exact hm hwsne hux0 hux1 hcx
    (rIdx := fun j ↦ ⟨base + j.1, block_idx_lt hs (by rw [spernerBlockSize_def]; omega)⟩)
    (bIdx := fun j ↦ ⟨base + m + j.1, by
      rw [Nat.add_assoc]; exact block_idx_lt hs (by rw [spernerBlockSize_def]; omega)⟩)
    (fun j ↦ by
      rw [advL_eq, ite_eq_left]
      have hdm := (block_div_mod (m := m) (S := S) (s := s) (off := j.1)
        (by rw [spernerBlockSize_def]; omega)).2
      dsimp only; rw [hdm]; exact Or.inr (Or.inl j.2))
    (fun j ↦ by
      rw [advL_eq, ite_eq_right]
      have hdm := (block_div_mod (m := m) (S := S) (s := s) (off := m + j.1)
        (by rw [spernerBlockSize_def]; omega)).2
      intro hc; dsimp only at hc; rw [Nat.add_assoc, hdm] at hc; omega)
    (by
      simpa [base, ux] using (advR_rx0 (gateCode := spernerGateCode I)
        (out1 := spernerOut1 I.dim I.succCircuit.size I.predCircuit.size)
        (out2 := spernerOut2 I.dim I.succCircuit.size I.predCircuit.size) hm p hs))
    (fun k hk ↦ advR_rx_step p hs hk)
    (fun j ↦ advR_bx p hs j.2)
  have hy_lad := bit_ladder_exact hm hwsne huy0 huy1 hcy
    (rIdx := fun j ↦ ⟨base + 2 * m + j.1, by
      rw [Nat.add_assoc]; exact block_idx_lt hs (by rw [spernerBlockSize_def]; omega)⟩)
    (bIdx := fun j ↦ ⟨base + 3 * m + j.1, by
      rw [Nat.add_assoc]; exact block_idx_lt hs (by rw [spernerBlockSize_def]; omega)⟩)
    (fun j ↦ by
      rw [advL_eq, ite_eq_left]
      have hdm := (block_div_mod (m := m) (S := S) (s := s) (off := 2 * m + j.1)
        (by rw [spernerBlockSize_def]; omega)).2
      dsimp only; rw [Nat.add_assoc, hdm]; exact Or.inr (Or.inr ⟨by omega, by omega⟩))
    (fun j ↦ by
      rw [advL_eq, ite_eq_right]
      have hdm := (block_div_mod (m := m) (S := S) (s := s) (off := 3 * m + j.1)
        (by rw [spernerBlockSize_def]; omega)).2
      intro hc; dsimp only at hc; rw [Nat.add_assoc, hdm] at hc; omega)
    (by
      simpa [base, uy] using (advR_ry0 (gateCode := spernerGateCode I)
        (out1 := spernerOut1 I.dim I.succCircuit.size I.predCircuit.size)
        (out2 := spernerOut2 I.dim I.succCircuit.size I.predCircuit.size) hm p hs))
    (fun k hk ↦ advR_ry_step p hs hk)
    (fun j ↦ advR_by p hs j.2)
  set ix := Int.toNat ⌊(2 ^ m : ℚ) * ux⌋
  set iy := Int.toNat ⌊(2 ^ m : ℚ) * uy⌋
  set v := packXYBits I.dim ix iy
  set gv := gateValNat (spernerCircuit I) v
  have hwire : ∀ (k : ℕ) (hk : k ≤ S),
      (∀ (j : ℕ) (hj : j < k), p ⟨base + 4 * m + j, by
          rw [Nat.add_assoc]; exact block_idx_lt hs (by rw [spernerBlockSize_def]; omega)⟩ =
        boolToRat (gv j)) →
      ∀ w < 2 + 2 * m + k, wireValP p s w = boolToRat (evalWireCode v gv w) := by
    intro k hk hprev w hw
    rw [wireValP_def, wireConstInt_def, wirePlayerIdx_def]
    rw [evalWireCode_def]
    by_cases hw0 : w = 0
    · subst hw0; simp [boolToRat_def]
    · by_cases hw1 : w = 1
      · subst hw1; simp [boolToRat_def]
      · have hw_ge2 : ¬(w < 2) := by omega
        simp only [hw0, hw1, hw_ge2, ↓reduceIte, ↓reduceDIte, Int.cast_zero, zero_add]
        by_cases hwx : w < 2 + (I.dim + 5)
        · have hwin : w < 2 + 2 * (I.dim + 5) := by omega
          simp only [hwx, hwin, ↓reduceIte, ↓reduceDIte]
          rw [dite_eq_left (by
            rw [Nat.add_assoc]
            exact block_idx_lt (m := m) (S := S) hs (off := m + (m - 1 - (w - 2)))
              (by rw [spernerBlockSize_def]; omega))]
          have hbit := hx_lad.2 ⟨m - 1 - (w - 2), by omega⟩
          have hrev : m - 1 - (m - 1 - (w - 2)) = w - 2 := by omega
          rw [hrev] at hbit
          dsimp only [v]; rw [packXYBits_def]
          simp only [show w - 2 < I.dim + 5 by omega, ↓reduceIte]
          exact hbit
        · by_cases hwy : w < 2 + 2 * (I.dim + 5)
          · simp only [hwx, hwy, ↓reduceIte, ↓reduceDIte]
            rw [dite_eq_left (by
              rw [Nat.add_assoc]
              exact block_idx_lt (m := m) (S := S) hs (off := 3 * m + (m - 1 - (w - 2 - m)))
                (by rw [spernerBlockSize_def]; omega))]
            have hbit := hy_lad.2 ⟨m - 1 - (w - 2 - m), by omega⟩
            have hrev : m - 1 - (m - 1 - (w - 2 - m)) = w - 2 - m := by omega
            rw [hrev] at hbit
            dsimp only [v]; rw [packXYBits_def]
            simp only [show ¬(w - 2 < I.dim + 5) by omega, ↓reduceIte]
            exact hbit
          · simp only [hwx, hwy, ↓reduceIte, ↓reduceDIte]
            have hgk : w - (2 + 2 * m) < k := by omega
            rw [dite_eq_left (by
              rw [Nat.add_assoc]
              exact block_idx_lt (m := m) (S := S) hs (off := 4 * m + (w - (2 + 2 * m)))
                (by rw [spernerBlockSize_def]; omega))]
            exact hprev (w - (2 + 2 * m)) hgk
  have hgates : ∀ (k : ℕ) (hk : k < S),
      p ⟨base + 4 * m + k, by
          rw [Nat.add_assoc]; exact block_idx_lt hs (by rw [spernerBlockSize_def]; omega)⟩ =
        boolToRat (gv k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hwf := spernerGateCode_wf I hk
      have hgv_eq := spernerCircuit_gateVal_eq I v hk
      have hw1 := hwire k hk.le (fun j hj ↦ ih j hj (lt_trans hj hk)) _ hwf.2.1
      have hw2 := hwire k hk.le (fun j hj ↦ ih j hj (lt_trans hj hk)) _ hwf.2.2
      have hR := advR_gate (gateCode := spernerGateCode I)
        (out1 := spernerOut1 I.dim I.succCircuit.size I.predCircuit.size)
        (out2 := spernerOut2 I.dim I.succCircuit.size I.predCircuit.size) hm p hs hk
      have hL : G.advL q
          ⟨base + 4 * m + k, by
            rw [Nat.add_assoc]; exact block_idx_lt hs (by rw [spernerBlockSize_def]; omega)⟩ =
          q ⟨base + 4 * m + k, by
            rw [Nat.add_assoc]; exact block_idx_lt hs (by rw [spernerBlockSize_def]; omega)⟩ -
            1 / 2 := by
        rw [advL_eq, ite_eq_right]
        have hdm := (block_div_mod (m := m) (S := S) (s := s) (off := 4 * m + k)
          (by rw [spernerBlockSize_def]; omega)).2
        intro hc; dsimp only at hc; rw [Nat.add_assoc, hdm] at hc; omega
      dsimp only [gv]; rw [hgv_eq, evalGateCode_def]
      dsimp only at hR ⊢
      by_cases hg0 : (spernerGateCode I k).1 = 0
      · simp only [hg0, ↓reduceIte] at hR ⊢
        exact hwsne.boolCopyL hε_lt (hwsne.boolNotR hε_lt hw1 hR) hL
      · by_cases hg1 : (spernerGateCode I k).1 = 1
        · simp only [hg1, ↓reduceIte] at hR ⊢
          exact hwsne.boolCopyL hε_lt (hwsne.boolAndR hε_lt hw1 hw2 hR) hL
        · simp only [hg0, hg1, ↓reduceIte] at hR ⊢
          exact hwsne.boolCopyL hε_lt (hwsne.boolOrR hε_lt hw1 hw2 hR) hL
  have hOut1_lt : spernerOut1 I.dim I.succCircuit.size I.predCircuit.size < 2 + 2 * m + S :=
    spernerOut1_lt I.one_le_dim
  have hOut2_lt : spernerOut2 I.dim I.succCircuit.size I.predCircuit.size < 2 + 2 * m + S :=
    spernerOut2_lt I.one_le_dim
  have heval := spernerCircuit_eval I hx_lad.1 hy_lad.1
  have ho1_eq : p ⟨base + (4 * m + S), block_idx_lt hs (by rw [spernerBlockSize_def]; omega)⟩ =
      boolToRat ((spernerCircuit I).eval v ⟨0, by decide⟩) := by
    rw [spernerCircuit_eval_output_zero]
    have hR := advR_out1 (gateCode := spernerGateCode I)
      (out1 := spernerOut1 I.dim I.succCircuit.size I.predCircuit.size)
      (out2 := spernerOut2 I.dim I.succCircuit.size I.predCircuit.size) hm p hs
    have hL : G.advL q
        ⟨base + (4 * m + S), block_idx_lt hs (by rw [spernerBlockSize_def]; omega)⟩ =
        q ⟨base + (4 * m + S), block_idx_lt hs (by rw [spernerBlockSize_def]; omega)⟩ - 1 / 2 := by
      rw [advL_eq]
      have hdm := (block_div_mod (m := m) (S := S) (s := s) (off := 4 * m + S)
        (by rw [spernerBlockSize_def]; omega)).2
      have hno : ¬(base + (4 * m + S) < 2 ∨ 4 * m + S < m ∨
          (2 * m ≤ 4 * m + S ∧ 4 * m + S < 3 * m)) := by omega
      rw [ite_eq_right]; intro hc; exact absurd (by rwa [hdm] at hc) hno
    exact hwsne.boolCopyL hε_lt (hwsne.boolCopyR hε_lt (hwire S le_rfl hgates _ hOut1_lt) hR) hL
  have ho2_eq : p ⟨base + (4 * m + S + 1), block_idx_lt hs (by rw [spernerBlockSize_def]; omega)⟩ =
      boolToRat ((spernerCircuit I).eval v ⟨1, by decide⟩) := by
    rw [spernerCircuit_eval_output_one]
    have hR := advR_out2 (gateCode := spernerGateCode I)
      (out1 := spernerOut1 I.dim I.succCircuit.size I.predCircuit.size)
      (out2 := spernerOut2 I.dim I.succCircuit.size I.predCircuit.size) hm p hs
    have hL : G.advL q
        ⟨base + (4 * m + S + 1), block_idx_lt hs (by rw [spernerBlockSize_def]; omega)⟩ =
        q ⟨base + (4 * m + S + 1),
          block_idx_lt hs (by rw [spernerBlockSize_def]; omega)⟩ - 1 / 2 := by
      rw [advL_eq]
      have hdm := (block_div_mod (m := m) (S := S) (s := s) (off := 4 * m + S + 1)
        (by rw [spernerBlockSize_def]; omega)).2
      have hno : ¬(base + (4 * m + S + 1) < 2 ∨ 4 * m + S + 1 < m ∨
          (2 * m ≤ 4 * m + S + 1 ∧ 4 * m + S + 1 < 3 * m)) := by omega
      rw [ite_eq_right]; intro hc; exact absurd (by rwa [hdm] at hc) hno
    exact hwsne.boolCopyL hε_lt (hwsne.boolCopyR hε_lt (hwire S le_rfl hgates _ hOut2_lt) hR) hL
  exact ⟨hx_lad.1, hy_lad.1, by rw [ho1_eq, heval.1], by rw [ho2_eq, heval.2]⟩

/-! ### Pigeonhole Clean Count and Trichromatic Triangle Extraction -/

private lemma at_most_one_not_clean {m : ℕ} (t : ℚ) :
    ∀ a₁ a₂ : Fin 7,
      ¬ IsCleanCoord m ((1 - 7 * spernerStepH m) * t + ((a₁.1 : ℚ) + 1 / 2) * spernerStepH m) →
      ¬ IsCleanCoord m ((1 - 7 * spernerStepH m) * t + ((a₂.1 : ℚ) + 1 / 2) * spernerStepH m) →
      a₁ = a₂ := by
  intro a₁ a₂ h1 h2
  by_contra hne
  wlog hlt : a₁.1 < a₂.1 generalizing a₁ a₂
  · exact this a₂ a₁ h2 h1 (Ne.symm hne) (by omega)
  simp only [IsCleanCoord, not_forall, not_lt] at h1 h2
  obtain ⟨k₁, hk₁⟩ := h1
  obtain ⟨k₂, hk₂⟩ := h2
  have hstep : (2 ^ m : ℚ) * spernerStepH m = 1 / 8 := by
    rw [spernerStepH_def, spernerScalePow_def]; push_cast
    rw [pow_add]; field_simp [pow_ne_zero m (by norm_num : (2 : ℚ) ≠ 0)]; norm_num
  have hdiff : (2 ^ m : ℚ) *
      ((1 - 7 * spernerStepH m) * t + ((a₂.1 : ℚ) + 1 / 2) * spernerStepH m) -
      (2 ^ m : ℚ) * ((1 - 7 * spernerStepH m) * t + ((a₁.1 : ℚ) + 1 / 2) * spernerStepH m) =
      ((a₂.1 : ℚ) - (a₁.1 : ℚ)) / 8 := by
    have : (2 ^ m : ℚ) * ((1 - 7 * spernerStepH m) * t + ((a₂.1 : ℚ) + 1 / 2) * spernerStepH m) -
        (2 ^ m : ℚ) * ((1 - 7 * spernerStepH m) * t + ((a₁.1 : ℚ) + 1 / 2) * spernerStepH m) =
        ((a₂.1 : ℚ) - (a₁.1 : ℚ)) * ((2 ^ m : ℚ) * spernerStepH m) := by ring
    rw [this, hstep]; ring
  have ha_ge : (1 : ℚ) ≤ (a₂.1 : ℚ) - (a₁.1 : ℚ) := by
    have : a₁.1 + 1 ≤ a₂.1 := by omega
    have : (a₁.1 : ℚ) + 1 ≤ (a₂.1 : ℚ) := by exact_mod_cast this
    linarith
  have ha_le : (a₂.1 : ℚ) - (a₁.1 : ℚ) ≤ 6 := by
    have : a₂.1 ≤ 6 := by omega
    have h2' : (a₂.1 : ℚ) ≤ 6 := by exact_mod_cast this
    linarith [Nat.cast_nonneg (α := ℚ) a₁.1]
  have hk_gt : (0 : ℚ) < (k₂ : ℚ) - (k₁ : ℚ) := by
    linarith [(abs_le.mp hk₁).1, (abs_le.mp hk₁).2, (abs_le.mp hk₂).1, (abs_le.mp hk₂).2]
  have hk_lt : (k₂ : ℚ) - (k₁ : ℚ) < 1 := by
    linarith [(abs_le.mp hk₁).1, (abs_le.mp hk₁).2, (abs_le.mp hk₂).1, (abs_le.mp hk₂).2]
  have hk1_lt_k2 : k₁ < k₂ := by exact_mod_cast (sub_pos.mp hk_gt)
  have hk1_add : (k₁ : ℚ) + 1 ≤ (k₂ : ℚ) := by exact_mod_cast (Nat.succ_le_of_lt hk1_lt_k2)
  linarith

private lemma sampleIdx_props (m : ℕ) (hm : 1 ≤ m) (p0 : ℚ) (hp0 : 0 ≤ p0 ∧ p0 ≤ 1)
    (a : Fin 7) :
    let h := spernerStepH m
    let u : Fin 7 → ℚ := fun k ↦ (1 - 7 * h) * p0 + ((k.1 : ℚ) + 1 / 2) * h
    let idx : Fin 7 → ℕ := fun k ↦ Int.toNat ⌊(2 ^ m : ℚ) * u k⌋
    idx ⟨0, by decide⟩ ≤ idx a ∧ idx a ≤ idx ⟨0, by decide⟩ + 1 ∧ idx a < 2 ^ m := by
  intro h u idx
  have hP : (16 : ℚ) ≤ (spernerScalePow m : ℚ) := spernerScalePow_ge_sixteen hm
  have hh_pos : 0 < h := by dsimp only [h]; rw [spernerStepH_def]; positivity
  have hh_le : 7 * h < 1 := by
    dsimp only [h]; rw [spernerStepH_def, mul_one_div, div_lt_one (by linarith)]; linarith
  have hstep : (2 ^ m : ℚ) * h = 1 / 8 := by
    dsimp only [h]; rw [spernerStepH_def, spernerScalePow_def]; push_cast
    rw [pow_add]; field_simp [pow_ne_zero m (by norm_num : (2 : ℚ) ≠ 0)]; norm_num
  have hdiff : (2 ^ m : ℚ) * u a - (2 ^ m : ℚ) * u ⟨0, by decide⟩ = (a.1 : ℚ) / 8 := by
    have : (2 ^ m : ℚ) * u a - (2 ^ m : ℚ) * u ⟨0, by decide⟩ =
        (a.1 : ℚ) * ((2 ^ m : ℚ) * h) := by dsimp only [u]; ring
    rw [this, hstep]; ring
  have ha_le : (a.1 : ℚ) ≤ 6 := by have : a.1 ≤ 6 := (by omega); exact_mod_cast this
  have ha_ge : (0 : ℚ) ≤ (a.1 : ℚ) := Nat.cast_nonneg a.1
  have hu0_nn : 0 ≤ u ⟨0, by decide⟩ := by
    dsimp only [u]; nlinarith [hp0.1]
  have hua_nn : 0 ≤ u a := by dsimp only [u]; nlinarith [hp0.1]
  have hua_lt1 : u a < 1 := by dsimp only [u]; nlinarith [hp0.2]
  have hpow_pos : (0 : ℚ) < (2 ^ m : ℚ) := pow_pos (by norm_num) m
  have hfl0 : (idx ⟨0, by decide⟩ : ℚ) = (⌊(2 ^ m : ℚ) * u ⟨0, by decide⟩⌋ : ℚ) := by
    have : (idx ⟨0, by decide⟩ : ℤ) = ⌊(2 ^ m : ℚ) * u ⟨0, by decide⟩⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg hpow_pos.le hu0_nn))
    exact_mod_cast this
  have hfla : (idx a : ℚ) = (⌊(2 ^ m : ℚ) * u a⌋ : ℚ) := by
    have : (idx a : ℤ) = ⌊(2 ^ m : ℚ) * u a⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg hpow_pos.le hua_nn))
    exact_mod_cast this
  have hle1 : (idx ⟨0, by decide⟩ : ℚ) ≤ (idx a : ℚ) := by
    have hfl : ⌊(2 ^ m : ℚ) * u ⟨0, by decide⟩⌋ ≤ ⌊(2 ^ m : ℚ) * u a⌋ :=
      Int.floor_mono (by linarith [hdiff, ha_ge])
    rw [hfl0, hfla]; exact_mod_cast hfl
  have hle2 : (idx a : ℚ) < (idx ⟨0, by decide⟩ : ℚ) + 2 := by
    have h1 : (idx a : ℚ) ≤ (2 ^ m : ℚ) * u a := by rw [hfla]; exact Int.floor_le _
    have h2 : (2 ^ m : ℚ) * u ⟨0, by decide⟩ < (idx ⟨0, by decide⟩ : ℚ) + 1 := by
      rw [hfl0]; exact Int.lt_floor_add_one _
    linarith
  have hltM : (idx a : ℚ) < (2 ^ m : ℚ) := by
    have h1 : (idx a : ℚ) ≤ (2 ^ m : ℚ) * u a := by rw [hfla]; exact Int.floor_le _
    nlinarith
  exact ⟨by exact_mod_cast hle1, by
    have : idx a < idx ⟨0, by decide⟩ + 2 := by exact_mod_cast hle2
    omega, by exact_mod_cast hltM⟩

private lemma sum_split_fin49 (cleanS : Fin 49 → Prop) [DecidablePred cleanS]
    (f : Fin 49 → ℚ) (cGood cBad : ℚ)
    (hg : ∀ s, cleanS s → cGood ≤ f s) (hb : ∀ s, cBad ≤ f s) :
    (Finset.univ.filter cleanS).card * cGood +
      (49 - (Finset.univ.filter cleanS).card) * cBad ≤ ∑ s : Fin 49, f s := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := cleanS)]
  have h1 : (Finset.univ.filter cleanS).card * cGood ≤
      ∑ s ∈ Finset.univ.filter cleanS, f s := by
    calc (Finset.univ.filter cleanS).card * cGood
        = ∑ _s ∈ Finset.univ.filter cleanS, cGood := by simp
      _ ≤ ∑ s ∈ Finset.univ.filter cleanS, f s :=
          Finset.sum_le_sum fun s hs ↦ hg s (Finset.mem_filter.mp hs).2
  have hcard_not : ((Finset.univ.filter fun s ↦ ¬ cleanS s).card : ℚ) =
      49 - ((Finset.univ.filter cleanS).card : ℚ) := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 49))) cleanS
    simp only [Finset.card_univ, Fintype.card_fin] at htot
    have hle : (Finset.univ.filter cleanS).card ≤ 49 := by omega
    have hsub : (Finset.univ.filter fun s ↦ ¬ cleanS s).card =
        49 - (Finset.univ.filter cleanS).card := by omega
    rw [hsub, Nat.cast_sub hle]; simp
  have h2 : (49 - (Finset.univ.filter cleanS).card) * cBad ≤
      ∑ s ∈ Finset.univ.filter (fun s ↦ ¬ cleanS s), f s := by
    calc (49 - (Finset.univ.filter cleanS).card) * cBad
        = ∑ _s ∈ Finset.univ.filter (fun s ↦ ¬ cleanS s), cBad := by
          rw [← hcard_not]; simp
      _ ≤ ∑ s ∈ Finset.univ.filter (fun s ↦ ¬ cleanS s), f s :=
          Finset.sum_le_sum fun s _ ↦ hb s
  linarith

private lemma clean_grid_card (m : ℕ) (p0 p1 : ℚ) :
    let h := spernerStepH m
    let cleanS : Fin 49 → Prop := fun s ↦
      IsCleanCoord m ((1 - 7 * h) * p0 + (((s.1 / 7 : ℕ) : ℚ) + 1 / 2) * h) ∧
      IsCleanCoord m ((1 - 7 * h) * p1 + (((s.1 % 7 : ℕ) : ℚ) + 1 / 2) * h)
    ∃ (_ : DecidablePred cleanS), 36 ≤ (Finset.univ.filter cleanS).card := by
  classical
  intro h cleanS
  refine ⟨inferInstance, ?_⟩
  let cleanX : Fin 7 → Prop := fun a ↦ IsCleanCoord m ((1 - 7 * h) * p0 + ((a.1 : ℚ) + 1 / 2) * h)
  let cleanY : Fin 7 → Prop := fun b ↦ IsCleanCoord m ((1 - 7 * h) * p1 + ((b.1 : ℚ) + 1 / 2) * h)
  have hcardX : 6 ≤ (Finset.univ.filter cleanX).card := by
    have hbad : (Finset.univ.filter fun a : Fin 7 ↦ ¬ cleanX a).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a₁ h1 a₂ h2
      exact at_most_one_not_clean p0 a₁ a₂ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 7))) cleanX
    simp only [Finset.card_univ, Fintype.card_fin] at htot; omega
  have hcardY : 6 ≤ (Finset.univ.filter cleanY).card := by
    have hbad : (Finset.univ.filter fun b : Fin 7 ↦ ¬ cleanY b).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro b₁ h1 b₂ h2
      exact at_most_one_not_clean p1 b₁ b₂ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 7))) cleanY
    simp only [Finset.card_univ, Fintype.card_fin] at htot; omega
  let e : Fin 7 × Fin 7 ≃ Fin 49 :=
    { toFun := fun ab ↦ ⟨ab.1.1 * 7 + ab.2.1, by omega⟩
      invFun := fun s ↦ (⟨s.1 / 7, by omega⟩, ⟨s.1 % 7, by omega⟩)
      left_inv := fun ⟨a, b⟩ ↦ by ext <;> dsimp only <;> omega
      right_inv := fun s ↦ by ext; dsimp only; omega }
  have hbij : ((Finset.univ.filter cleanX) ×ˢ (Finset.univ.filter cleanY)).card =
      (Finset.univ.filter cleanS).card := by
    refine Finset.card_bij (fun ab _ ↦ e ab) ?_ ?_ ?_
    · intro ab hab
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      have h1 : (e ab).1 / 7 = ab.1.1 := by dsimp [e]; omega
      have h2 : (e ab).1 % 7 = ab.2.1 := by dsimp [e]; omega
      exact ⟨by simpa [cleanS, cleanX, h1] using hab.1, by simpa [cleanS, cleanY, h2] using hab.2⟩
    · intro ab₁ _ ab₂ _ heq; exact e.injective heq
    · intro s hs
      refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact hs
  rw [← hbij, Finset.card_product]; nlinarith

private lemma trichromatic_of_grid_data (m : ℕ) (hm : 1 ≤ m) (col : ℕ × ℕ → Fin 3)
    (hcol_x0 : ∀ y, col (0, y) ≠ 0)
    (hcol_y0 : ∀ x, col (x, 0) = 2)
    (hcol_xM : ∀ y, col (2 ^ m - 1, y) ≠ 1)
    (hcol_yM : ∀ x, col (x, 2 ^ m - 1) ≠ 2)
    (p0 p1 ε : ℚ) (o1 o2 : Fin 49 → ℚ)
    (hp0_b : 0 ≤ p0 ∧ p0 ≤ 1) (hp1_b : 0 ≤ p1 ∧ p1 ≤ 1)
    (ho1_b : ∀ s, 0 ≤ o1 s ∧ o1 s ≤ 1) (ho2_b : ∀ s, 0 ≤ o2 s ∧ o2 s ≤ 1)
    (hε_tiny : 2 * ε < 10 / 49)
    (hclean_out : ∀ s : Fin 49,
      let h := spernerStepH m
      let ux := (1 - 7 * h) * p0 + (((s.1 / 7 : ℕ) : ℚ) + 1 / 2) * h
      let uy := (1 - 7 * h) * p1 + (((s.1 % 7 : ℕ) : ℚ) + 1 / 2) * h
      IsCleanCoord m ux → IsCleanCoord m uy →
        o1 s = boolToRat (decide (col (Int.toNat ⌊(2 ^ m : ℚ) * ux⌋,
          Int.toNat ⌊(2 ^ m : ℚ) * uy⌋) = 1)) ∧
        o2 s = boolToRat (decide (col (Int.toNat ⌊(2 ^ m : ℚ) * ux⌋,
          Int.toNat ⌊(2 ^ m : ℚ) * uy⌋) = 2)))
    (hp0_eq1 : (10 / 49 : ℚ) ≤ (1 / 49 : ℚ) * ∑ s : Fin 49, (3 * o1 s + 3 * o2 s - 2) → p0 = 1)
    (hp0_eq0 : (1 / 49 : ℚ) * ∑ s : Fin 49, (3 * o1 s + 3 * o2 s - 2) < -ε → p0 = 0)
    (hp1_eq0 : (1 / 49 : ℚ) * ∑ s : Fin 49, (3 * o2 s - 1) ≤ -(10 / 49 : ℚ) → p1 = 0)
    (hp1_eq1 : (10 / 49 : ℚ) ≤ (1 / 49 : ℚ) * ∑ s : Fin 49, (3 * o2 s - 1) → p1 = 1)
    (hp1_eq1' : ε < (1 / 49 : ℚ) * ∑ s : Fin 49, (3 * o2 s - 1) → p1 = 1) :
    let h := spernerStepH m
    let ux0 := (1 - 7 * h) * p0 + (1 / 2 : ℚ) * h
    let uy0 := (1 - 7 * h) * p1 + (1 / 2 : ℚ) * h
    let ix0 := Int.toNat ⌊(2 ^ m : ℚ) * ux0⌋
    let iy0 := Int.toNat ⌊(2 ^ m : ℚ) * uy0⌋
    ix0 < 2 ^ m - 1 ∧ iy0 < 2 ^ m - 1 ∧ PanchromaticSquare col ix0 iy0 := by
  let h := spernerStepH m
  let ux : Fin 7 → ℚ := fun a ↦ (1 - 7 * h) * p0 + ((a.1 : ℚ) + 1 / 2) * h
  let uy : Fin 7 → ℚ := fun b ↦ (1 - 7 * h) * p1 + ((b.1 : ℚ) + 1 / 2) * h
  let ix : Fin 7 → ℕ := fun a ↦ Int.toNat ⌊(2 ^ m : ℚ) * ux a⌋
  let iy : Fin 7 → ℕ := fun b ↦ Int.toNat ⌊(2 ^ m : ℚ) * uy b⌋
  let cleanS : Fin 49 → Prop := fun s ↦
    IsCleanCoord m (ux ⟨s.1 / 7, by omega⟩) ∧ IsCleanCoord m (uy ⟨s.1 % 7, by omega⟩)
  obtain ⟨instDec, hcardS⟩ := clean_grid_card m p0 p1
  let _ : DecidablePred cleanS := instDec
  have hc36 : (36 : ℚ) ≤ ((Finset.univ.filter cleanS).card : ℚ) := by exact_mod_cast hcardS
  let dx : Fin 49 → ℚ := fun s ↦ 3 * o1 s + 3 * o2 s - 2
  let dy : Fin 49 → ℚ := fun s ↦ 3 * o2 s - 1
  have hdx_bds : ∀ s : Fin 49, -2 ≤ dx s ∧ dx s ≤ 4 := fun s ↦ by
    have := ho1_b s; have := ho2_b s; dsimp only [dx]; constructor <;> linarith
  have hdy_bds : ∀ s : Fin 49, -1 ≤ dy s ∧ dy s ≤ 2 := fun s ↦ by
    have := ho2_b s; dsimp only [dy]; constructor <;> linarith
  have hdiff_bds : ∀ s : Fin 49, -1 ≤ dx s - dy s ∧ dx s - dy s ≤ 2 := fun s ↦ by
    have := ho1_b s; dsimp only [dx, dy]; constructor <;> linarith
  have hcol_cases : ∀ z, col z = 0 ∨ col z = 1 ∨ col z = 2 := fun z ↦ by
    match col z with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr rfl)
  have hstep_eq : (2 ^ m : ℚ) * h = 1 / 8 := by
    dsimp only [h]; rw [spernerStepH_def, spernerScalePow_def]; push_cast
    rw [pow_add]; field_simp [pow_ne_zero m (by norm_num : (2 : ℚ) ≠ 0)]; norm_num
  have hclean_out' : ∀ s : Fin 49, cleanS s →
      o1 s = boolToRat (decide (col (ix ⟨s.1 / 7, by omega⟩, iy ⟨s.1 % 7, by omega⟩) = 1)) ∧
      o2 s = boolToRat (decide (col (ix ⟨s.1 / 7, by omega⟩, iy ⟨s.1 % 7, by omega⟩) = 2)) :=
    fun s hs ↦ hclean_out s hs.1 hs.2
  have hno0_imp : (∀ s, cleanS s → col (ix ⟨s.1 / 7, by omega⟩, iy ⟨s.1 % 7, by omega⟩) ≠ 0) →
      p0 = 1 := fun hno0 ↦ hp0_eq1 <| by
    have hsum := sum_split_fin49 cleanS dx 1 (-2) (fun s hs ↦ by
      have hout := hclean_out' s hs
      have hne := hno0 s hs
      dsimp only [dx]; rw [hout.1, hout.2, boolToRat_def, boolToRat_def]
      rcases hcol_cases (ix ⟨s.1 / 7, by omega⟩, iy ⟨s.1 % 7, by omega⟩) with hc | hc | hc
      · exact absurd hc hne
      · rw [hc]; norm_num
      · rw [hc]; norm_num) (fun s ↦ (hdx_bds s).1)
    linarith
  have hno2_imp : (∀ s, cleanS s → col (ix ⟨s.1 / 7, by omega⟩, iy ⟨s.1 % 7, by omega⟩) ≠ 2) →
      p1 = 0 := fun hno2 ↦ hp1_eq0 <| by
    have hsum := sum_split_fin49 cleanS (fun s ↦ -dy s) 1 (-2) (fun s hs ↦ by
      have hout := hclean_out' s hs
      have hne := hno2 s hs
      dsimp only [dy]; rw [hout.2, boolToRat_def, decide_eq_false hne]; norm_num)
      (fun s ↦ by linarith [(hdy_bds s).2])
    rw [Finset.sum_neg_distrib] at hsum; linarith
  have hidx_at0 : ∀ k : Fin 7, Int.toNat ⌊(2 ^ m : ℚ) * (((k.1 : ℚ) + 1 / 2) * h)⌋ = 0 := fun k ↦ by
    have hmul : (2 ^ m : ℚ) * (((k.1 : ℚ) + 1 / 2) * h) = ((k.1 : ℚ) + 1 / 2) / 8 := by
      calc _ = ((k.1 : ℚ) + 1 / 2) * ((2 ^ m : ℚ) * h) := by ring
        _ = ((k.1 : ℚ) + 1 / 2) / 8 := by rw [hstep_eq]; ring
    have hk_le : (k.1 : ℚ) ≤ 6 := by have : k.1 ≤ 6 := (by omega); exact_mod_cast this
    rw [hmul, Int.floor_eq_zero_iff.mpr ⟨by positivity, by linarith⟩]; rfl
  have hidx_at1 : ∀ k : Fin 7,
      Int.toNat ⌊(2 ^ m : ℚ) * (1 - 7 * h + ((k.1 : ℚ) + 1 / 2) * h)⌋ = 2 ^ m - 1 := fun k ↦ by
    have hmul : (2 ^ m : ℚ) * (1 - 7 * h + ((k.1 : ℚ) + 1 / 2) * h) =
        (2 ^ m : ℚ) - (7 - ((k.1 : ℚ) + 1 / 2)) / 8 := by
      calc _ = (2 ^ m : ℚ) - (7 - ((k.1 : ℚ) + 1 / 2)) * ((2 ^ m : ℚ) * h) := by ring
        _ = (2 ^ m : ℚ) - (7 - ((k.1 : ℚ) + 1 / 2)) / 8 := by rw [hstep_eq]; ring
    have hk_le : (k.1 : ℚ) ≤ 6 := by have : k.1 ≤ 6 := (by omega); exact_mod_cast this
    have hk_ge : (0 : ℚ) ≤ (k.1 : ℚ) := by positivity
    rw [hmul]
    have hfl : ⌊(2 ^ m : ℚ) - (7 - ((k.1 : ℚ) + 1 / 2)) / 8⌋ = ((2 ^ m - 1 : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      have hcast : (((2 ^ m - 1 : ℕ) : ℤ) : ℚ) = (2 ^ m : ℚ) - 1 := by
        rw [Int.cast_natCast, Nat.cast_sub (Nat.two_pow_pos m)]; simp
      rw [hcast]; constructor <;> linarith
    rw [hfl]; rfl
  have hp0_ne0 : p0 ≠ 0 := fun hp0z ↦ by
    have hix0 : ∀ a : Fin 7, ix a = 0 := fun a ↦ by
      dsimp only [ix, ux]; rw [hp0z, mul_zero, zero_add]; exact hidx_at0 a
    have h1 := hno0_imp fun s _ ↦ by rw [hix0 ⟨s.1 / 7, by omega⟩]; exact hcol_x0 _
    linarith
  have hp1_ne0 : p1 ≠ 0 := fun hp1z ↦ by
    have hiy0 : ∀ b : Fin 7, iy b = 0 := fun b ↦ by
      dsimp only [iy, uy]; rw [hp1z, mul_zero, zero_add]; exact hidx_at0 b
    have hsum := sum_split_fin49 cleanS dy 2 (-1) (fun s hs ↦ by
      have hout := hclean_out' s hs
      dsimp only [dy]; rw [hout.2, hiy0 ⟨s.1 % 7, by omega⟩, hcol_y0, boolToRat_def]; norm_num)
      (fun s ↦ (hdy_bds s).1)
    have h1 := hp1_eq1 (by linarith); linarith
  have hp1_lt1 : p1 < 1 := by
    by_contra hge
    have hp1_eq : p1 = 1 := le_antisymm hp1_b.2 (not_lt.mp hge)
    have hiyM : ∀ b : Fin 7, iy b = 2 ^ m - 1 := fun b ↦ by
      dsimp only [iy, uy]; rw [hp1_eq, mul_one]; exact hidx_at1 b
    exact hp1_ne0 (hno2_imp fun s _ ↦ by rw [hiyM ⟨s.1 % 7, by omega⟩]; exact hcol_yM _)
  have havgx_ge : -ε ≤ (1 / 49 : ℚ) * ∑ s : Fin 49, dx s := by
    by_contra hlt; exact hp0_ne0 (hp0_eq0 (not_le.mp hlt))
  have havgy_le : (1 / 49 : ℚ) * ∑ s : Fin 49, dy s ≤ ε := by
    by_contra hgt; have := hp1_eq1' (not_le.mp hgt); linarith
  have hex1 : ∃ s : Fin 49, cleanS s ∧
      col (ix ⟨s.1 / 7, by omega⟩, iy ⟨s.1 % 7, by omega⟩) = 1 := by
    by_contra hno1; push Not at hno1
    have hsum := sum_split_fin49 cleanS (fun s ↦ -(dx s - dy s)) 1 (-2) (fun s hs ↦ by
      have hout := hclean_out' s hs
      dsimp only [dx, dy]; rw [hout.1, boolToRat_def, decide_eq_false (hno1 s hs)]; norm_num)
      (fun s ↦ by linarith [(hdiff_bds s).2])
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib] at hsum; linarith
  have hex2 : ∃ s : Fin 49, cleanS s ∧
      col (ix ⟨s.1 / 7, by omega⟩, iy ⟨s.1 % 7, by omega⟩) = 2 := by
    by_contra hno2; push Not at hno2; exact hp1_ne0 (hno2_imp hno2)
  have hix_props : ∀ a : Fin 7,
      ix ⟨0, by decide⟩ ≤ ix a ∧ ix a ≤ ix ⟨0, by decide⟩ + 1 ∧ ix a < 2 ^ m :=
    fun a ↦ sampleIdx_props m hm p0 hp0_b a
  have hiy_props : ∀ b : Fin 7,
      iy ⟨0, by decide⟩ ≤ iy b ∧ iy b ≤ iy ⟨0, by decide⟩ + 1 ∧ iy b < 2 ^ m :=
    fun b ↦ sampleIdx_props m hm p1 hp1_b b
  have hix0_lt : ix ⟨0, by decide⟩ < 2 ^ m - 1 := by
    by_contra hge
    have hix0_eq : ix ⟨0, by decide⟩ = 2 ^ m - 1 := by have := (hix_props ⟨0, by decide⟩).2.2; omega
    obtain ⟨s, _, hc1⟩ := hex1
    have hixa : ix ⟨s.1 / 7, by omega⟩ = 2 ^ m - 1 := by
      have := hix_props ⟨s.1 / 7, by omega⟩; omega
    rw [hixa] at hc1; exact hcol_xM _ hc1
  have hiy0_lt : iy ⟨0, by decide⟩ < 2 ^ m - 1 := by
    by_contra hge
    have hiy0_eq : iy ⟨0, by decide⟩ = 2 ^ m - 1 := by have := (hiy_props ⟨0, by decide⟩).2.2; omega
    obtain ⟨s, _, hc2⟩ := hex2
    have hiyb : iy ⟨s.1 % 7, by omega⟩ = 2 ^ m - 1 := by
      have := hiy_props ⟨s.1 % 7, by omega⟩; omega
    rw [hiyb] at hc2; exact hcol_yM _ hc2
  have hex0 : ∃ s : Fin 49, cleanS s ∧
      col (ix ⟨s.1 / 7, by omega⟩, iy ⟨s.1 % 7, by omega⟩) = 0 := by
    by_contra hno0; push Not at hno0
    have hp0_eq : p0 = 1 := hno0_imp hno0
    have hix0_eq : ix ⟨0, by decide⟩ = 2 ^ m - 1 := by
      dsimp only [ix, ux]; rw [hp0_eq, mul_one]; exact hidx_at1 ⟨0, by decide⟩
    omega
  have hux0 : (1 - 7 * h) * p0 + (1 / 2 : ℚ) * h = ux ⟨0, by decide⟩ := by
    dsimp only [ux]; simp
  have huy0 : (1 - 7 * h) * p1 + (1 / 2 : ℚ) * h = uy ⟨0, by decide⟩ := by
    dsimp only [uy]; simp
  dsimp only
  change Int.toNat ⌊(2 ^ m : ℚ) * ((1 - 7 * h) * p0 + (1 / 2 : ℚ) * h)⌋ < 2 ^ m - 1 ∧
    Int.toNat ⌊(2 ^ m : ℚ) * ((1 - 7 * h) * p1 + (1 / 2 : ℚ) * h)⌋ < 2 ^ m - 1 ∧
    PanchromaticSquare col
      (Int.toNat ⌊(2 ^ m : ℚ) * ((1 - 7 * h) * p0 + (1 / 2 : ℚ) * h)⌋)
      (Int.toNat ⌊(2 ^ m : ℚ) * ((1 - 7 * h) * p1 + (1 / 2 : ℚ) * h)⌋)
  rw [hux0, huy0]
  refine ⟨hix0_lt, hiy0_lt, ?_⟩
  have hcorner : ∀ c, (∃ s : Fin 49, cleanS s ∧
      col (ix ⟨s.1 / 7, by omega⟩, iy ⟨s.1 % 7, by omega⟩) = c) →
      col (ix ⟨0, by decide⟩, iy ⟨0, by decide⟩) = c ∨
      col (ix ⟨0, by decide⟩ + 1, iy ⟨0, by decide⟩) = c ∨
      col (ix ⟨0, by decide⟩, iy ⟨0, by decide⟩ + 1) = c ∨
      col (ix ⟨0, by decide⟩ + 1, iy ⟨0, by decide⟩ + 1) = c := by
    rintro c ⟨s, _, hc⟩
    have hx := hix_props ⟨s.1 / 7, by omega⟩
    have hy := hiy_props ⟨s.1 % 7, by omega⟩
    have hx2 : ix ⟨s.1 / 7, by omega⟩ = ix ⟨0, by decide⟩ ∨
        ix ⟨s.1 / 7, by omega⟩ = ix ⟨0, by decide⟩ + 1 := by omega
    have hy2 : iy ⟨s.1 % 7, by omega⟩ = iy ⟨0, by decide⟩ ∨
        iy ⟨s.1 % 7, by omega⟩ = iy ⟨0, by decide⟩ + 1 := by omega
    rcases hx2 with hx2 | hx2 <;> rcases hy2 with hy2 | hy2 <;> rw [hx2, hy2] at hc
    · exact Or.inl hc
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inr hc))
  rw [panchromaticSquare_def]; intro c; fin_cases c
  · exact hcorner 0 hex0
  · exact hcorner 1 hex1
  · exact hcorner 2 hex2

private lemma exists_trichromatic_of_wsne (I : EndOfTheLineInstance)
    {p q : Fin (spernerPlayerCount (I.dim + 5)
      (spernerSize I.dim I.succCircuit.size I.predCircuit.size)) → ℚ}
    (hwsne : IsEpsWSNE
      (spernerPolymatrixGame (I.dim + 5)
        (spernerSize I.dim I.succCircuit.size I.predCircuit.size)
        (spernerGateCode I)
        (spernerOut1 I.dim I.succCircuit.size I.predCircuit.size)
        (spernerOut2 I.dim I.succCircuit.size I.predCircuit.size))
      (spernerEps (I.dim + 5)) p q) :
    let m := I.dim + 5
    let h := spernerStepH m
    let ux0 := (1 - 7 * h) * p ⟨0, by rw [spernerPlayerCount_def]; omega⟩ + (1 / 2 : ℚ) * h
    let uy0 := (1 - 7 * h) * p ⟨1, by rw [spernerPlayerCount_def]; omega⟩ + (1 / 2 : ℚ) * h
    let ix0 := Int.toNat ⌊(2 ^ m : ℚ) * ux0⌋
    let iy0 := Int.toNat ⌊(2 ^ m : ℚ) * uy0⌋
    ix0 < 2 ^ m - 1 ∧ iy0 < 2 ^ m - 1 ∧
      PanchromaticSquare
        (graphColor (2 ^ I.dim) (evalCircuitNat I.predCircuit) (evalCircuitNat I.succCircuit)
          (2 ^ m - 1)) ix0 iy0 := by
  let m := I.dim + 5
  have hm : 1 ≤ m := by omega
  let S := spernerSize I.dim I.succCircuit.size I.predCircuit.size
  let G := spernerPolymatrixGame m S (spernerGateCode I)
    (spernerOut1 I.dim I.succCircuit.size I.predCircuit.size)
    (spernerOut2 I.dim I.succCircuit.size I.predCircuit.size)
  let ε := spernerEps m
  let col := graphColor (2 ^ I.dim) (evalCircuitNat I.predCircuit)
    (evalCircuitNat I.succCircuit) (2 ^ m - 1)
  have hwsne_d := (isEpsWSNE_def _ _ _ _).mp hwsne
  have hP : (16 : ℚ) ≤ (spernerScalePow m : ℚ) := spernerScalePow_ge_sixteen hm
  have hε_lt : ε < 1 / 2 := by
    dsimp only [ε]; rw [spernerEps_def, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hε_tiny : 2 * ε < 10 / 49 := by
    dsimp only [ε]
    rw [spernerEps_def, mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hMpos : 0 < 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  have hcol_x0 : ∀ y, col (0, y) ≠ 0 := fun y ↦ by
    dsimp only [col]; rw [graphColor_def, boundaryColor_def]
    simp only [true_or, ↓reduceIte]; split_ifs <;> decide
  have hcol_y0 : ∀ x, col (x, 0) = 2 := fun x ↦ by
    dsimp only [col]; rw [graphColor_def, boundaryColor_def]; simp
  have hcol_xM : ∀ y, col (2 ^ m - 1, y) ≠ 1 := fun y ↦ by
    dsimp only [col]; rw [graphColor_def, boundaryColor_def]
    simp only [true_or, or_true, ↓reduceIte, show 2 ^ m - 1 ≠ 0 by omega]
    split_ifs <;> decide
  have hcol_yM : ∀ x, col (x, 2 ^ m - 1) ≠ 2 := fun x ↦ by
    dsimp only [col]; rw [graphColor_def, boundaryColor_def]
    simp only [or_true, ↓reduceIte, show 2 ^ m - 1 ≠ 0 by omega]
    split_ifs <;> decide
  let o1 : Fin 49 → ℚ := fun s ↦
    p ⟨2 + s.1 * spernerBlockSize m S + (4 * m + S),
      block_idx_lt s.2 (by rw [spernerBlockSize_def]; omega)⟩
  let o2 : Fin 49 → ℚ := fun s ↦
    p ⟨2 + s.1 * spernerBlockSize m S + (4 * m + S + 1),
      block_idx_lt s.2 (by rw [spernerBlockSize_def]; omega)⟩
  have hadv0 : G.advR p ⟨0, by rw [spernerPlayerCount_def]; omega⟩ =
      -(1 / 49 : ℚ) * ∑ s : Fin 49, (3 * o1 s + 3 * o2 s - 2) := advR_zero p
  have hadv1 : G.advR p ⟨1, by rw [spernerPlayerCount_def]; omega⟩ =
      -(1 / 49 : ℚ) * ∑ s : Fin 49, (3 * o2 s - 1) := advR_one p
  have hadvL0 : G.advL q ⟨0, by rw [spernerPlayerCount_def]; omega⟩ =
      1 / 2 - q ⟨0, by rw [spernerPlayerCount_def]; omega⟩ := by rw [advL_eq]; simp
  have hadvL1 : G.advL q ⟨1, by rw [spernerPlayerCount_def]; omega⟩ =
      1 / 2 - q ⟨1, by rw [spernerPlayerCount_def]; omega⟩ := by rw [advL_eq]; simp
  refine trichromatic_of_grid_data m hm col hcol_x0 hcol_y0 hcol_xM hcol_yM
    (p ⟨0, by rw [spernerPlayerCount_def]; omega⟩)
    (p ⟨1, by rw [spernerPlayerCount_def]; omega⟩) ε o1 o2
    (hwsne_d.1 _) (hwsne_d.1 _) (fun s ↦ hwsne_d.1 _) (fun s ↦ hwsne_d.1 _) hε_tiny
    (fun s hcx hcy ↦ by
      have hc := clean_sample_outputs I hwsne s.2 hcx hcy
      exact ⟨hc.2.2.1, hc.2.2.2⟩)
    (fun hge ↦ by
      have hq0 : q ⟨0, by rw [spernerPlayerCount_def]; omega⟩ = 0 :=
        hwsne_d.2.2.2.2.2 ⟨0, by rw [spernerPlayerCount_def]; omega⟩ (by linarith)
      exact hwsne_d.2.2.1 ⟨0, by rw [spernerPlayerCount_def]; omega⟩ (by linarith))
    (fun hlt ↦ by
      have hq0 : q ⟨0, by rw [spernerPlayerCount_def]; omega⟩ = 1 :=
        hwsne_d.2.2.2.2.1 ⟨0, by rw [spernerPlayerCount_def]; omega⟩ (by linarith)
      exact hwsne_d.2.2.2.1 ⟨0, by rw [spernerPlayerCount_def]; omega⟩ (by linarith))
    (fun hle ↦ by
      have hq1 : q ⟨1, by rw [spernerPlayerCount_def]; omega⟩ = 1 :=
        hwsne_d.2.2.2.2.1 ⟨1, by rw [spernerPlayerCount_def]; omega⟩ (by linarith)
      exact hwsne_d.2.2.2.1 ⟨1, by rw [spernerPlayerCount_def]; omega⟩ (by linarith))
    (fun hge ↦ by
      have hq1 : q ⟨1, by rw [spernerPlayerCount_def]; omega⟩ = 0 :=
        hwsne_d.2.2.2.2.2 ⟨1, by rw [spernerPlayerCount_def]; omega⟩ (by linarith)
      exact hwsne_d.2.2.1 ⟨1, by rw [spernerPlayerCount_def]; omega⟩ (by linarith))
    (fun hgt ↦ by
      have hq1 : q ⟨1, by rw [spernerPlayerCount_def]; omega⟩ = 0 :=
        hwsne_d.2.2.2.2.2 ⟨1, by rw [spernerPlayerCount_def]; omega⟩ (by linarith)
      exact hwsne_d.2.2.1 ⟨1, by rw [spernerPlayerCount_def]; omega⟩ (by linarith))

/-! ### Witness Recovery for `EndOfTheLine` -/

/-- Decidable check whether the zero vertex `0 ^ I.dim` is already a valid `EndOfTheLine`
solution (i.e., fails to be a strict unbalanced source). -/
def zeroIsEOLSolution (I : EndOfTheLineInstance) : Bool :=
  let zv : Fin I.dim → Bool := fun _ ↦ false
  let s0 := I.succCircuit.eval zv
  let p0 := I.predCircuit.eval zv
  let hasOut := decide (s0 ≠ zv) && decide (I.predCircuit.eval s0 = zv)
  let hasIn := decide (p0 ≠ zv) && decide (I.succCircuit.eval p0 = zv)
  !(hasOut && !hasIn)

/-- Deterministic recovery map from any rational bimatrix strategy pair `w : RatVec × RatVec`
to a candidate `EndOfTheLine` vertex of `I`. -/
def recoverEOLSolution (I : EndOfTheLineInstance) (w : RatVec × RatVec) : List Bool :=
  let x0 := if h0 : 0 < w.1.1 then w.1.2 ⟨0, h0⟩ else 0
  let x1 := if h1 : 1 < w.1.1 then w.1.2 ⟨1, h1⟩ else 0
  if zeroIsEOLSolution I || !(decide (0 ≤ x0) && decide (0 ≤ x1) && decide (0 < x0 + x1)) then
    List.replicate I.dim false
  else
    let m := I.dim + 5
    let p0 := x1 / (x0 + x1)
    let h := spernerStepH m
    let u0 := (1 - 7 * h) * p0 + (1 / 2 : ℚ) * h
    let ix0 := Int.toNat ⌊(2 ^ m : ℚ) * u0⌋
    (List.finRange I.dim).map (natToBits I.dim (ix0 / 16 - 1))

theorem zeroIsEOLSolution_def (I : EndOfTheLineInstance) :
    zeroIsEOLSolution I =
      let zv : Fin I.dim → Bool := fun _ ↦ false
      let s0 := I.succCircuit.eval zv
      let p0 := I.predCircuit.eval zv
      let hasOut := decide (s0 ≠ zv) && decide (I.predCircuit.eval s0 = zv)
      let hasIn := decide (p0 ≠ zv) && decide (I.succCircuit.eval p0 = zv)
      !(hasOut && !hasIn) := by rfl

theorem recoverEOLSolution_def (I : EndOfTheLineInstance) (w : RatVec × RatVec) :
    recoverEOLSolution I w =
      let x0 := if h0 : 0 < w.1.1 then w.1.2 ⟨0, h0⟩ else 0
      let x1 := if h1 : 1 < w.1.1 then w.1.2 ⟨1, h1⟩ else 0
      if zeroIsEOLSolution I || !(decide (0 ≤ x0) && decide (0 ≤ x1) && decide (0 < x0 + x1)) then
        List.replicate I.dim false
      else
        let m := I.dim + 5
        let p0 := x1 / (x0 + x1)
        let h := spernerStepH m
        let u0 := (1 - 7 * h) * p0 + (1 / 2 : ℚ) * h
        let ix0 := Int.toNat ⌊(2 ^ m : ℚ) * u0⌋
        (List.finRange I.dim).map (natToBits I.dim (ix0 / 16 - 1)) := by rfl

/-- `recoverEOLSolution I w` always outputs a bit-vector of length `I.dim`. -/
@[simp] theorem recoverEOLSolution_length (I : EndOfTheLineInstance) (w : RatVec × RatVec) :
    (recoverEOLSolution I w).length = I.dim := by
  rw [recoverEOLSolution_def]; dsimp only; split_ifs <;> simp

private lemma zeroIsEOLSolution_iff (I : EndOfTheLineInstance) :
    zeroIsEOLSolution I = false ↔
      ((outNeighbor? I zeroVertex).isSome = true ∧ (inNeighbor? I zeroVertex).isNone = true) := by
  rw [zeroIsEOLSolution_def]
  simp only [Bool.not_eq_false', Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  rw [isSome_outNeighbor?_iff, Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none,
    isSome_inNeighbor?_iff]
  tauto

/-- **End-to-end mathematical soundness**: any rational Nash equilibrium `w` of
`spernerBimatrixGame I` recovers a valid `EndOfTheLine` solution of `I`. -/
theorem isEndOfTheLineSolution_recoverEOLSolution (I : EndOfTheLineInstance)
    (w : RatVec × RatVec)
    (hw : bimatrixNashProblem.rel (spernerBimatrixGame I) w) :
    endOfTheLineProblem.rel I (recoverEOLSolution I w) := by
  change IsEndOfTheLineSolution I (recoverEOLSolution I w)
  rw [recoverEOLSolution_def]
  dsimp only
  cases hz : zeroIsEOLSolution I
  · simp only [Bool.false_or]
    have h0_src := (zeroIsEOLSolution_iff I).mp hz
    have h0_not : ¬ IsEndOfTheLineSolution I (List.replicate I.dim false) := by
      intro hsol
      rw [isEndOfTheLineSolution_iff] at hsol
      have hv_eq : (fun i : Fin I.dim ↦ (List.replicate I.dim false).getD i.1 false) =
          zeroVertex := by
        ext i; rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        simp only [i.2, ↓reduceIte]; rfl
      dsimp only at hsol
      rw [hv_eq] at hsol
      rcases hsol.2 with ⟨_, hbad⟩ | ⟨hne, _⟩
      · exact hbad h0_src
      · exact hne rfl
    rcases hw with ⟨x, y, hw1, _hw2, hNash⟩
    have hwsne := isEpsWSNE_spernerPolymatrixGame I hNash
    let m := I.dim + 5
    let S := spernerSize I.dim I.succCircuit.size I.predCircuit.size
    let N := spernerPlayerCount m S
    have hN : 0 < N := by dsimp only [N]; rw [spernerPlayerCount_def]; omega
    have h2N : (spernerBimatrixGame I).rowsMinusOne + 1 = 2 * N := by
      rw [spernerBimatrixGame_rowsMinusOne]; change 2 * N - 1 + 1 = 2 * N; omega
    have h0 : 0 < (spernerBimatrixGame I).rowsMinusOne + 1 := by omega
    have h1 : 1 < (spernerBimatrixGame I).rowsMinusOne + 1 := by omega
    rw [hw1]
    dsimp only
    have hx0_nn : 0 ≤ x ⟨0, h0⟩ := hNash.1 ⟨0, h0⟩
    have hx1_nn : 0 ≤ x ⟨1, h1⟩ := hNash.1 ⟨1, h1⟩
    have hmass0 : 0 < x ⟨0, h0⟩ + x ⟨1, h1⟩ := by
      have hm0 := hwsne.1 ⟨0, hN⟩
      rw [blockMass_def] at hm0
      exact hm0
    simp only [h0, h1, ↓reduceDIte, hx0_nn, hx1_nn, hmass0, decide_true, Bool.and_self,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have htri := exists_trichromatic_of_wsne I hwsne.2.2
    obtain ⟨hix_lt, hiy_lt, hpan⟩ := htri
    have hp0_eq : condProb (fun r : Fin (2 * N) ↦ x (r.cast h2N.symm)) ⟨0, hN⟩ =
        x ⟨1, h1⟩ / (x ⟨0, h0⟩ + x ⟨1, h1⟩) := by
      rw [condProb_def, blockMass_def]; rfl
    have hsol := panchromaticSquare_imp_isEndOfTheLineSolution I h0_not hix_lt hiy_lt hpan
    rwa [hp0_eq] at hsol
  · simp only [Bool.true_or, ↓reduceIte]
    rw [isEndOfTheLineSolution_iff]
    refine ⟨by simp, Or.inl ?_⟩
    have hnot : ¬ ((outNeighbor? I zeroVertex).isSome = true ∧
        (inNeighbor? I zeroVertex).isNone = true) := by
      intro h; have := (zeroIsEOLSolution_iff I).mpr h; rw [hz] at this; cases this
    refine ⟨?_, hnot⟩
    ext i
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp only [i.2, ↓reduceIte]; rfl

end PaperLib.Optimization.GameTheory.BimatrixPPAD

end
