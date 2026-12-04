/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Weighted Bivariate Monomial Counts and Harmonic Number Bounds

This module develops exact and non-asymptotic enumerative identities for weighted bivariate degree
sets alongside real-valued bounds on Mathlib's `harmonic : ℕ → ℚ` in `Combinatorics`:

1. **Weighted bivariate monomial counts (`Combinatorics.weightedDegreePairFinset`)**: exact
   Euclidean division-remainder formula for the number of pairs `(a, b) ∈ ℕ × ℕ` satisfying
   `a + k * b < D`, together with sharp integer and real lower and upper bounds.
2. **Harmonic number bounds (`harmonic`)**: finite-sum real cast
   `Combinatorics.harmonic_cast_eq_sum_fin`, nonnegativity and positivity
   (`Combinatorics.harmonic_real_nonneg`, `Combinatorics.harmonic_real_pos`), linear upper bound
   `H_d ≤ d` (`Combinatorics.harmonic_real_le_nat`), Euler–Mascheroni bound `H_d ≤ log d + 2 / 3`
   for `10 ≤ d` (`Combinatorics.harmonic_sub_log_le_of_ten_le`), and shifted binomial exponential
   ratio (`Combinatorics.choose_add_le_exp`).
3. **Non-vacuity and sharpness witnesses**: concrete evaluations verifying exact equality in both
   the lower and upper bivariate count inequalities as well as explicit harmonic evaluations.

## Main declarations

- `Combinatorics.weightedDegreePairFinset`, `Combinatorics.weightedDegreePairFinset_def`,
  `Combinatorics.mem_weightedDegreePairFinset`,
  `Combinatorics.weightedDegreePairFinset_zero_right`,
  `Combinatorics.two_mul_mul_card_weightedDegreePairFinset`,
  `Combinatorics.mul_add_le_two_mul_mul_card_weightedDegreePairFinset`,
  `Combinatorics.eight_mul_mul_card_weightedDegreePairFinset_le`,
  `Combinatorics.real_div_le_card_weightedDegreePairFinset`,
  `Combinatorics.card_weightedDegreePairFinset_le_real`.
- `Combinatorics.harmonic_cast_eq_sum_fin`, `Combinatorics.harmonic_real_nonneg`,
  `Combinatorics.harmonic_real_pos`, `Combinatorics.harmonic_real_le_nat`,
  `Combinatorics.harmonic_sub_log_le_of_ten_le`, `Combinatorics.choose_add_le_exp`.
- `Combinatorics.weightedDegreePairFinset_three_five_witness`,
  `Combinatorics.weightedDegreePairFinset_lower_sharp_witness`,
  `Combinatorics.weightedDegreePairFinset_upper_sharp_witness`,
  `Combinatorics.harmonic_witness`.
-/

public section

namespace Combinatorics

/-! ### Weighted bivariate monomial counts -/

section WeightedDegreePair

/-- Finset of nonnegative integer pairs `(a, b)` satisfying `a + k * b < D` (for `1 ≤ k`). -/
def weightedDegreePairFinset (k D : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range D ×ˢ Finset.range D).filter fun p ↦ p.1 + k * p.2 < D

/-- Definitional characterization of `Combinatorics.weightedDegreePairFinset`. -/
theorem weightedDegreePairFinset_def (k D : ℕ) :
    weightedDegreePairFinset k D =
      (Finset.range D ×ˢ Finset.range D).filter fun p ↦ p.1 + k * p.2 < D := by
  rw [weightedDegreePairFinset]

/-- Membership characterization for `Combinatorics.weightedDegreePairFinset` when `1 ≤ k`. -/
@[simp, grind =]
theorem mem_weightedDegreePairFinset {k D a b : ℕ} (hk : 1 ≤ k) :
    (a, b) ∈ weightedDegreePairFinset k D ↔ a + k * b < D := by
  rw [weightedDegreePairFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, ?_⟩, h⟩⟩
  have hb : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  omega

/-- At threshold `D = 0`, `Combinatorics.weightedDegreePairFinset k 0` is empty. -/
@[simp]
theorem weightedDegreePairFinset_zero_right (k : ℕ) :
    weightedDegreePairFinset k 0 = ∅ := by
  simp [weightedDegreePairFinset_def]

private lemma card_weightedDegreePairFinset_eq_sum {k D : ℕ} (hk : 1 ≤ k) (hD : 1 ≤ D) :
    (weightedDegreePairFinset k D).card =
      ∑ b ∈ Finset.range ((D - 1) / k + 1), (D - k * b) := by
  set q : ℕ := (D - 1) / k
  have hqr : k * q + (D - 1) % k = D - 1 := Nat.div_add_mod (D - 1) k
  let S : Finset (Σ _ : Fin (q + 1), ℕ) :=
    (Finset.univ : Finset (Fin (q + 1))).sigma fun b ↦ Finset.range (D - k * b.1)
  have hcard : (weightedDegreePairFinset k D).card = S.card := by
    symm
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1.1)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun p hp ↦ ?_)
    · rcases Finset.mem_sigma.mp hp with ⟨_, ha⟩
      rw [Finset.mem_range] at ha
      have h2 : k * p.1.1 ≤ k * q := Nat.mul_le_mul_left k (Nat.lt_succ_iff.mp p.1.2)
      exact (mem_weightedDegreePairFinset hk).mpr (by omega)
    · rcases p₁ with ⟨⟨b₁, _⟩, a₁⟩
      rcases p₂ with ⟨⟨b₂, _⟩, a₂⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · rcases p with ⟨a, b⟩
      rw [mem_weightedDegreePairFinset hk] at hp
      have hbq : b < q + 1 := by
        by_contra hnot
        have h2 : k * (q + 1) ≤ k * b := Nat.mul_le_mul_left k (Nat.le_of_not_lt hnot)
        have h3 : k * (q + 1) = k * q + k := Nat.mul_succ k q
        have hrk : (D - 1) % k < k := Nat.mod_lt (D - 1) hk
        omega
      have ha_lt : a < D - k * b := by omega
      exact ⟨⟨⟨b, hbq⟩, a⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ha_lt⟩, rfl⟩
  rw [hcard, Finset.card_sigma]
  simp only [Finset.card_range]
  exact Fin.sum_univ_eq_sum_range (fun b ↦ D - k * b) (q + 1)

/-- Exact division-remainder formula for `(weightedDegreePairFinset k D).card` when `1 ≤ k` and
`1 ≤ D`. -/
theorem two_mul_mul_card_weightedDegreePairFinset {k D : ℕ} (hk : 1 ≤ k) (hD : 1 ≤ D) :
    2 * k * (weightedDegreePairFinset k D).card =
      D * (D + k) + ((D - 1) % k + 1) * (k - 1 - (D - 1) % k) := by
  set q : ℕ := (D - 1) / k
  set r : ℕ := (D - 1) % k
  have hqr : k * q + r = D - 1 := Nat.div_add_mod (D - 1) k
  have hrk : r < k := Nat.mod_lt (D - 1) hk
  have hsum : (weightedDegreePairFinset k D).card =
      (∑ j ∈ Finset.range (q + 1), j) * k + (q + 1) * (r + 1) := by
    rw [card_weightedDegreePairFinset_eq_sum hk hD]
    have hcongr : (∑ b ∈ Finset.range (q + 1), (D - k * b)) =
        ∑ b ∈ Finset.range (q + 1), ((q - b) * k + (r + 1)) := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hbq : b ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      rw [Nat.sub_mul, Nat.mul_comm q k, Nat.mul_comm b k]
      have hkb : k * b ≤ k * q := Nat.mul_le_mul_left k hbq
      omega
    have hrefl := Finset.sum_range_reflect (fun j ↦ j * k + (r + 1)) (q + 1)
    simp only [Nat.succ_sub_one] at hrefl
    rw [hcongr, hrefl, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
  have hid : 2 * ∑ j ∈ Finset.range (q + 1), j = (q + 1) * q := by
    rw [Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm 2, Nat.mul_comm (q + 1) q]
    exact Nat.div_mul_cancel (Nat.even_mul_succ_self q).two_dvd
  have h2kcard : 2 * k * (weightedDegreePairFinset k D).card =
      k * (k * q * (q + 1) + 2 * (q + 1) * (r + 1)) := by
    calc 2 * k * (weightedDegreePairFinset k D).card
        = k * ((2 * ∑ j ∈ Finset.range (q + 1), j) * k + 2 * ((q + 1) * (r + 1))) := by
          rw [hsum]; ring
      _ = k * (k * q * (q + 1) + 2 * (q + 1) * (r + 1)) := by rw [hid]; ring
  have hD_eq : D = k * q + r + 1 := by omega
  have hr_le : r ≤ k - 1 := Nat.le_pred_of_lt hrk
  zify [hk, hD, hr_le] at h2kcard ⊢
  rw [h2kcard]
  have hD_int : (D : ℤ) = (k : ℤ) * (q : ℤ) + (r : ℤ) + 1 := by exact_mod_cast hD_eq
  rw [hD_int]
  ring

/-- Lower bound `D * (D + k) ≤ 2 * k * (weightedDegreePairFinset k D).card` for `1 ≤ k`. -/
theorem mul_add_le_two_mul_mul_card_weightedDegreePairFinset {k D : ℕ} (hk : 1 ≤ k) :
    D * (D + k) ≤ 2 * k * (weightedDegreePairFinset k D).card := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  · rw [two_mul_mul_card_weightedDegreePairFinset hk hD]
    exact Nat.le_add_right _ _

/-- Upper bound `8 * k * (weightedDegreePairFinset k D).card ≤ 4 * D * (D + k) + k ^ 2`. -/
theorem eight_mul_mul_card_weightedDegreePairFinset_le (k D : ℕ) :
    8 * k * (weightedDegreePairFinset k D).card ≤ 4 * D * (D + k) + k ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rcases Nat.eq_zero_or_pos D with rfl | hD
    · simp
    · have hexact := two_mul_mul_card_weightedDegreePairFinset hk hD
      set r : ℕ := (D - 1) % k
      have hr_le : r ≤ k - 1 := Nat.le_pred_of_lt (Nat.mod_lt (D - 1) hk)
      have h8 : 8 * k * (weightedDegreePairFinset k D).card =
          4 * D * (D + k) + 4 * ((r + 1) * (k - 1 - r)) := by
        calc 8 * k * (weightedDegreePairFinset k D).card
            = 4 * (2 * k * (weightedDegreePairFinset k D).card) := by ring
          _ = 4 * D * (D + k) + 4 * ((r + 1) * (k - 1 - r)) := by rw [hexact]; ring
      rw [h8]
      have hrem : 4 * ((r + 1) * (k - 1 - r)) ≤ k ^ 2 := by
        zify [hk, hr_le]
        nlinarith [sq_nonneg ((k : ℤ) - 2 * (r : ℤ) - 2)]
      omega

/-- Real lower bound `(D * (D + k) : ℝ) / (2 * k) ≤ (weightedDegreePairFinset k D).card`
for `1 ≤ k`. -/
theorem real_div_le_card_weightedDegreePairFinset {k D : ℕ} (hk : 1 ≤ k) :
    (D * (D + k) : ℝ) / (2 * k) ≤ (weightedDegreePairFinset k D).card := by
  rw [div_le_iff₀ (by positivity)]
  have hnat : ((D * (D + k) : ℕ) : ℝ) ≤
      ((2 * k * (weightedDegreePairFinset k D).card : ℕ) : ℝ) :=
    Nat.cast_le.mpr (mul_add_le_two_mul_mul_card_weightedDegreePairFinset hk)
  push_cast at hnat
  linarith

/-- Real upper bound `((weightedDegreePairFinset k D).card : ℝ) ≤ (D * (D + k)) / (2 * k) + k / 8`
for `1 ≤ k`. -/
theorem card_weightedDegreePairFinset_le_real {k D : ℕ} (hk : 1 ≤ k) :
    ((weightedDegreePairFinset k D).card : ℝ) ≤
      (D * (D + k) : ℝ) / (2 * k) + (k : ℝ) / 8 := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hreal : (8 : ℝ) * k * (weightedDegreePairFinset k D).card ≤
      4 * (D * (D + k) : ℝ) + (k : ℝ) ^ 2 := by
    have hcast : ((8 * k * (weightedDegreePairFinset k D).card : ℕ) : ℝ) ≤
        ((4 * D * (D + k) + k ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (eight_mul_mul_card_weightedDegreePairFinset_le k D)
    push_cast at hcast
    linarith
  have hmul : ((weightedDegreePairFinset k D).card : ℝ) * (8 * k) ≤
      ((D * (D + k) : ℝ) / (2 * k) + (k : ℝ) / 8) * (8 * k) := by
    calc ((weightedDegreePairFinset k D).card : ℝ) * (8 * k)
        = 8 * k * (weightedDegreePairFinset k D).card := by ring
      _ ≤ 4 * (D * (D + k) : ℝ) + (k : ℝ) ^ 2 := hreal
      _ = ((D * (D + k) : ℝ) / (2 * k) + (k : ℝ) / 8) * (8 * k) := by field_simp; ring
  exact le_of_mul_le_mul_right hmul (by positivity)

end WeightedDegreePair

/-! ### Harmonic number and shifted binomial bounds -/

section HarmonicBounds

/-- Real-valued cast of Mathlib's `harmonic d` expressed as a `Fin d` sum of reciprocals. -/
theorem harmonic_cast_eq_sum_fin (d : ℕ) :
    ((harmonic d : ℚ) : ℝ) = ∑ i : Fin d, (((i.1 + 1 : ℕ) : ℝ))⁻¹ := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ)⁻¹) d,
    Finset.range_eq_Ico, Finset.sum_Ico_add' (fun i : ℕ ↦ (i : ℝ)⁻¹) 0 d (c := 1)]
  simp [Finset.Ico_add_one_right_eq_Icc]

/-- Every harmonic number `(harmonic d : ℝ)` is nonnegative. -/
theorem harmonic_real_nonneg (d : ℕ) : (0 : ℝ) ≤ (harmonic d : ℝ) := by
  rw [harmonic_cast_eq_sum_fin]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Every harmonic number `(harmonic d : ℝ)` for `1 ≤ d` is strictly positive. -/
theorem harmonic_real_pos {d : ℕ} (hd : 1 ≤ d) : (0 : ℝ) < (harmonic d : ℝ) := by
  rw [harmonic_cast_eq_sum_fin]
  refine Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨⟨0, hd⟩, Finset.mem_univ _, by positivity⟩

/-- Elementary linear upper bound `(harmonic d : ℝ) ≤ d` for all `d : ℕ`. -/
theorem harmonic_real_le_nat (d : ℕ) : (harmonic d : ℝ) ≤ d := by
  rw [harmonic_cast_eq_sum_fin]
  calc ∑ i : Fin d, (((i.1 + 1 : ℕ) : ℝ))⁻¹
      ≤ ∑ _i : Fin d, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ inv_le_one_of_one_le₀ (by norm_cast; omega)
    _ = d := by simp

/-- Euler–Mascheroni upper bound `(harmonic d : ℝ) ≤ Real.log d + 2 / 3` for `10 ≤ d`. -/
theorem harmonic_sub_log_le_of_ten_le {d : ℕ} (hd : 10 ≤ d) :
    (harmonic d : ℝ) ≤ Real.log d + 2 / 3 := by
  have hd0 : d ≠ 0 := by omega
  have hanti : Real.eulerMascheroniSeq' d ≤ Real.eulerMascheroniSeq' 6 :=
    Real.strictAnti_eulerMascheroniSeq'.antitone (by omega)
  have hsix : Real.eulerMascheroniSeq' 6 < 2 / 3 := Real.eulerMascheroniSeq'_six_lt_two_thirds
  have hdef : Real.eulerMascheroniSeq' d = (harmonic d : ℝ) - Real.log d := by
    simp [Real.eulerMascheroniSeq', hd0]
  linarith

/-- Non-asymptotic exponential ratio bound for shifted binomial coefficients:
`((W + K + d).choose d : ℝ) ≤ ((W + d).choose d : ℝ) * Real.exp ((d * K) / (W + 1))`. -/
theorem choose_add_le_exp (W d K : ℕ) :
    ((W + K + d).choose d : ℝ) ≤
      ((W + d).choose d : ℝ) * Real.exp (((d * K : ℕ) : ℝ) / (W + 1 : ℝ)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hnat : (W + K + d).choose d * (W + K + d + 1) =
        (W + (K + 1) + d).choose d * (W + K + 1) := by
      have h := Nat.choose_mul_succ_eq (W + K + d) d
      have hsub : W + K + d + 1 - d = W + K + 1 := by omega
      have hadd : (W + K + d + 1).choose d = (W + (K + 1) + d).choose d := by congr 1; omega
      rwa [hsub, hadd] at h
    have hreal : ((W + (K + 1) + d).choose d : ℝ) * (W + K + 1 : ℝ) =
        ((W + K + d).choose d : ℝ) * (W + K + d + 1 : ℝ) := by
      have hcast : (((W + (K + 1) + d).choose d * (W + K + 1) : ℕ) : ℝ) =
          (((W + K + d).choose d * (W + K + d + 1) : ℕ) : ℝ) := by exact_mod_cast hnat.symm
      push_cast at hcast; exact hcast
    have hWK_pos : (0 : ℝ) < (W + K + 1 : ℝ) := by positivity
    have hstep : ((W + (K + 1) + d).choose d : ℝ) ≤
        ((W + K + d).choose d : ℝ) * Real.exp ((d : ℝ) / (W + 1 : ℝ)) := by
      have hdiv : ((W + (K + 1) + d).choose d : ℝ) =
          ((W + K + d).choose d : ℝ) * (1 + (d : ℝ) / (W + K + 1 : ℝ)) := by
        rw [eq_comm, ← mul_left_inj' hWK_pos.ne']
        calc ((W + K + d).choose d : ℝ) * (1 + (d : ℝ) / (W + K + 1 : ℝ)) * (W + K + 1 : ℝ)
            = ((W + K + d).choose d : ℝ) * (W + K + d + 1 : ℝ) := by field_simp; ring
          _ = ((W + (K + 1) + d).choose d : ℝ) * (W + K + 1 : ℝ) := hreal.symm
      rw [hdiv]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h1 : 1 + (d : ℝ) / (W + K + 1 : ℝ) ≤ 1 + (d : ℝ) / (W + 1 : ℝ) := by gcongr; linarith
      exact h1.trans ((add_comm 1 _).trans_le (Real.add_one_le_exp ((d : ℝ) / (W + 1 : ℝ))))
    refine hstep.trans ?_
    calc ((W + K + d).choose d : ℝ) * Real.exp ((d : ℝ) / (W + 1 : ℝ))
        ≤ ((W + d).choose d : ℝ) * Real.exp (((d * K : ℕ) : ℝ) / (W + 1 : ℝ)) *
            Real.exp ((d : ℝ) / (W + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = ((W + d).choose d : ℝ) * Real.exp (((d * (K + 1) : ℕ) : ℝ) / (W + 1 : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

end HarmonicBounds

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness for `two_mul_mul_card_weightedDegreePairFinset` at `(k, D) = (3, 5)`:
`(weightedDegreePairFinset 3 5).card = 7` and `2 * 3 * 7 = 42`. -/
theorem weightedDegreePairFinset_three_five_witness :
    (weightedDegreePairFinset 3 5).card = 7 ∧
      2 * 3 * (weightedDegreePairFinset 3 5).card =
        5 * (5 + 3) + ((5 - 1) % 3 + 1) * (3 - 1 - (5 - 1) % 3) := by
  have hcard : (weightedDegreePairFinset 3 5).card = 7 := by
    rw [card_weightedDegreePairFinset_eq_sum (by omega) (by omega)]
    norm_num [Finset.sum_range_succ]
  rw [hcard]
  decide

/-- Sharpness witness for `mul_add_le_two_mul_mul_card_weightedDegreePairFinset`: when `k = 2`
and `D = 4`, equality `4 * (4 + 2) = 2 * 2 * (weightedDegreePairFinset 2 4).card` holds. -/
theorem weightedDegreePairFinset_lower_sharp_witness :
    4 * (4 + 2) = 2 * 2 * (weightedDegreePairFinset 2 4).card := by
  rw [card_weightedDegreePairFinset_eq_sum (by omega) (by omega)]
  norm_num [Finset.sum_range_succ]

/-- Sharpness witness for `eight_mul_mul_card_weightedDegreePairFinset_le`: when `k = 2` and
`D = 3`, equality `8 * 2 * (weightedDegreePairFinset 2 3).card = 4 * 3 * (3 + 2) + 2 ^ 2` holds.
-/
theorem weightedDegreePairFinset_upper_sharp_witness :
    8 * 2 * (weightedDegreePairFinset 2 3).card = 4 * 3 * (3 + 2) + 2 ^ 2 := by
  rw [card_weightedDegreePairFinset_eq_sum (by omega) (by omega)]
  norm_num [Finset.sum_range_succ]

/-- Concrete harmonic number witnesses at `d = 2` and `d = 10`, showing `(harmonic 2 : ℝ) = 3 / 2`
and `Real.log 11 ≤ (harmonic 10 : ℝ) ≤ Real.log 10 + 2 / 3`. -/
theorem harmonic_witness :
    ((harmonic 2 : ℚ) : ℝ) = 3 / 2 ∧
      Real.log 11 ≤ (harmonic 10 : ℝ) ∧
      (harmonic 10 : ℝ) ≤ Real.log 10 + 2 / 3 := by
  refine ⟨?_, ?_, harmonic_sub_log_le_of_ten_le (by omega)⟩
  · norm_num [harmonic_succ]
  · have h10 := log_add_one_le_harmonic 10
    rwa [show ((10 + 1 : ℕ) : ℝ) = 11 by norm_num] at h10

end Witnesses

end Combinatorics
