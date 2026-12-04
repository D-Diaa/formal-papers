module

public import PaperLib.NumberTheory.Farey.Neighbors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closest Farey Approximation and Mediant Gap Bounds

This module constructs the canonical closest order-`n` Farey rational approximation
`Rat.fareyApprox n α` of any real number `α : ℝ` (together with its reduced numerator
`Rat.fareyApproxNum n α` and denominator `Rat.fareyApproxDen n α`), extending the consecutive
Farey neighbor and mediant API of `PaperLib.NumberTheory.Farey.{Sequence,Mediant,Neighbors}`
(which already exports `Rat.lt_mediant` and `Rat.mediant_lt`):

- **Strict Farey mediant gap estimates**: for consecutive Farey neighbors `r < r'` of order `n`,
  exact rational and real formulas
  `(mediant r r' : ℝ) - r = 1 / (r.den * (r.den + r'.den))` and
  `(r' : ℝ) - mediant r r' = 1 / (r'.den * (r.den + r'.den))`, together with the sharp upper
  bounds `≤ 1 / (r.den * (n + 1))` and `≤ 1 / (r'.den * (n + 1))` and the strict inequalities
  `< 1 / (r.den * n)` and `< 1 / (r'.den * n)`.
- **Unique Farey bracketing on `[0, 1)`**: `Rat.fareyBracket n x` picks the largest element of
  `Rat.fareyHalfOpenFinset n` not exceeding `x`, giving the unique `r ∈ fareyHalfOpenFinset n`
  such that `(r : ℝ) ≤ x < (fareySucc n r : ℝ)` whenever `1 ≤ n` and `x ∈ [0, 1)`.
- **Closest Farey approximation**: decomposing `α = ⌊α⌋ + Int.fract α`, `Rat.fareyApprox n α`
  returns `⌊α⌋` when `n = 0`, and otherwise returns `⌊α⌋ + r` when `Int.fract α` lies strictly
  below `mediant r (fareySucc n r)` and `⌊α⌋ + fareySucc n r` otherwise, where
  `r = fareyBracket n (Int.fract α)`.
- **Algebraic, arithmetic, and Diophantine properties**: reducedness and denominator bounds
  `1 ≤ fareyApproxDen n α ≤ max 1 n` (and `≤ n` for `1 ≤ n`), integer translation equivariance
  `fareyApprox n (α + k) = fareyApprox n α + k`, exact reproduction of Farey fractions and all
  rationals of denominator at most `n`, and the Dirichlet-type approximation inequalities
  `|α - fareyApprox n α| ≤ 1 / (fareyApproxDen n α * (n + 1)) < 1 / (fareyApproxDen n α * n)`
  and `|fareyApproxDen n α * α - fareyApproxNum n α| ≤ 1 / (n + 1) < 1 / n`.
- **Concrete witnesses**: explicit evaluations at orders `n = 2` and `n = 3`, including a
  mediant tie-breaking sharpness witness attaining equality at `1 / (n + 1)`.

## Main declarations

- `Rat.IsConsecutiveFarey.mediant_sub_left`, `Rat.IsConsecutiveFarey.right_sub_mediant`,
  `Rat.IsConsecutiveFarey.mediant_sub_left_real`,
  `Rat.IsConsecutiveFarey.right_sub_mediant_real`,
  `Rat.IsConsecutiveFarey.mediant_sub_left_le_inv_den_mul_add_one`,
  `Rat.IsConsecutiveFarey.right_sub_mediant_le_inv_den_mul_add_one`,
  `Rat.IsConsecutiveFarey.mediant_sub_left_lt_inv_den_mul`,
  `Rat.IsConsecutiveFarey.right_sub_mediant_lt_inv_den_mul`: exact mediant gap identities and
  sharp/strict upper bounds for consecutive Farey fractions.
- `Rat.fareyBracket`, `Rat.existsUnique_mem_fareyHalfOpenFinset_le_lt_fareySucc`: unique
  left Farey bracket of `x ∈ [0, 1)`.
- `Rat.fareyApprox`, `Rat.fareyApproxNum`, `Rat.fareyApproxDen`: closest Farey rational
  approximant and its reduced numerator and denominator.
- `Rat.fareyApprox_add_intCast`, `Rat.fareyApproxNum_add_intCast`,
  `Rat.fareyApproxDen_add_intCast`: integer-shift equivariance.
- `Rat.fareyApprox_eq_of_fract_mem_fareyFinset`, `Rat.fareyApprox_of_mem_fareyFinset`,
  `Rat.fareyApprox_ratCast_of_den_le`: exact reproduction of Farey and bounded-denominator
  rationals.
- `Rat.abs_sub_fareyApprox_le`, `Rat.abs_sub_fareyApprox_lt`,
  `Rat.abs_fareyApproxDen_mul_sub_fareyApproxNum_le`,
  `Rat.abs_fareyApproxDen_mul_sub_fareyApproxNum_lt`: sharp and strict approximation bounds.
-/

public section

namespace Rat

private lemma add_intCast_num_eq (q : ℚ) (k : ℤ) :
    (q + (k : ℚ)).num = q.num + k * (q.den : ℤ) := by
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcast : (((q + (k : ℚ)).num : ℤ) : ℚ) = ((q.num + k * (q.den : ℤ) : ℤ) : ℚ) := by
    have h1 : (((q + (k : ℚ)).num : ℤ) : ℚ) / (q.den : ℚ) = q + (k : ℚ) := by
      rw [← Rat.add_intCast_den q k, Rat.num_div_den]
    have h2 : ((q.num + k * (q.den : ℤ) : ℤ) : ℚ) / (q.den : ℚ) = q + (k : ℚ) := by
      push_cast
      rw [add_div, mul_div_cancel_right₀ _ hden, Rat.num_div_den]
    exact (div_left_inj₀ hden).mp (h1.trans h2.symm)
  exact Int.cast_injective hcast

/-! ### Strict Farey Mediant Gap Estimates -/

/-- Exact rational left mediant gap for consecutive Farey fractions of order `n`:
`mediant r r' - r = 1 / (r.den * (r.den + r'.den))`. -/
lemma IsConsecutiveFarey.mediant_sub_left {n : ℕ} {r r' : ℚ}
    (h : IsConsecutiveFarey n r r') :
    mediant r r' - r = 1 / ((r.den : ℚ) * ((r.den : ℚ) + (r'.den : ℚ))) :=
  h.areFareyNeighbors.mediant_sub_left

/-- Exact rational right mediant gap for consecutive Farey fractions of order `n`:
`r' - mediant r r' = 1 / (r'.den * (r.den + r'.den))`. -/
lemma IsConsecutiveFarey.right_sub_mediant {n : ℕ} {r r' : ℚ}
    (h : IsConsecutiveFarey n r r') :
    r' - mediant r r' = 1 / ((r'.den : ℚ) * ((r.den : ℚ) + (r'.den : ℚ))) :=
  h.areFareyNeighbors.right_sub_mediant

/-- Exact real left mediant gap for consecutive Farey fractions of order `n`:
`(mediant r r' : ℝ) - r = 1 / (r.den * (r.den + r'.den))`. -/
lemma IsConsecutiveFarey.mediant_sub_left_real {n : ℕ} {r r' : ℚ}
    (h : IsConsecutiveFarey n r r') :
    (mediant r r' : ℝ) - (r : ℝ) = 1 / ((r.den : ℝ) * ((r.den : ℝ) + (r'.den : ℝ))) := by
  have hq := congrArg (fun q : ℚ ↦ (q : ℝ)) h.mediant_sub_left
  simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_add,
    Rat.cast_natCast] using hq

/-- Exact real right mediant gap for consecutive Farey fractions of order `n`:
`(r' : ℝ) - mediant r r' = 1 / (r'.den * (r.den + r'.den))`. -/
lemma IsConsecutiveFarey.right_sub_mediant_real {n : ℕ} {r r' : ℚ}
    (h : IsConsecutiveFarey n r r') :
    (r' : ℝ) - (mediant r r' : ℝ) = 1 / ((r'.den : ℝ) * ((r.den : ℝ) + (r'.den : ℝ))) := by
  have hq := congrArg (fun q : ℚ ↦ (q : ℝ)) h.right_sub_mediant
  simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_add,
    Rat.cast_natCast] using hq

/-- Sharp real upper bound for the left mediant gap of consecutive Farey fractions:
`(mediant r r' : ℝ) - r ≤ 1 / (r.den * (n + 1))`. -/
theorem IsConsecutiveFarey.mediant_sub_left_le_inv_den_mul_add_one {n : ℕ} {r r' : ℚ}
    (h : IsConsecutiveFarey n r r') :
    (mediant r r' : ℝ) - (r : ℝ) ≤ 1 / ((r.den : ℝ) * ((n : ℝ) + 1)) := by
  rw [h.mediant_sub_left_real]
  have hr : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.den_pos
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsum : (n : ℝ) + 1 ≤ (r.den : ℝ) + (r'.den : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt h.lt_add_den
  exact one_div_le_one_div_of_le (mul_pos hr hn1) (mul_le_mul_of_nonneg_left hsum hr.le)

/-- Sharp real upper bound for the right mediant gap of consecutive Farey fractions:
`(r' : ℝ) - mediant r r' ≤ 1 / (r'.den * (n + 1))`. -/
theorem IsConsecutiveFarey.right_sub_mediant_le_inv_den_mul_add_one {n : ℕ} {r r' : ℚ}
    (h : IsConsecutiveFarey n r r') :
    (r' : ℝ) - (mediant r r' : ℝ) ≤ 1 / ((r'.den : ℝ) * ((n : ℝ) + 1)) := by
  rw [h.right_sub_mediant_real]
  have hr' : (0 : ℝ) < (r'.den : ℝ) := Nat.cast_pos.mpr r'.den_pos
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsum : (n : ℝ) + 1 ≤ (r.den : ℝ) + (r'.den : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt h.lt_add_den
  exact one_div_le_one_div_of_le (mul_pos hr' hn1) (mul_le_mul_of_nonneg_left hsum hr'.le)

/-- Strict real upper bound for the left mediant gap of consecutive Farey fractions:
`(mediant r r' : ℝ) - r < 1 / (r.den * n)`. -/
theorem IsConsecutiveFarey.mediant_sub_left_lt_inv_den_mul {n : ℕ} {r r' : ℚ}
    (h : IsConsecutiveFarey n r r') :
    (mediant r r' : ℝ) - (r : ℝ) < 1 / ((r.den : ℝ) * (n : ℝ)) := by
  rw [h.mediant_sub_left_real]
  have hr : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.den_pos
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one h.one_le_order)
  have hsum : (n : ℝ) < (r.den : ℝ) + (r'.den : ℝ) := by
    exact_mod_cast h.lt_add_den
  exact one_div_lt_one_div_of_lt (mul_pos hr hn) (mul_lt_mul_of_pos_left hsum hr)

/-- Strict real upper bound for the right mediant gap of consecutive Farey fractions:
`(r' : ℝ) - mediant r r' < 1 / (r'.den * n)`. -/
theorem IsConsecutiveFarey.right_sub_mediant_lt_inv_den_mul {n : ℕ} {r r' : ℚ}
    (h : IsConsecutiveFarey n r r') :
    (r' : ℝ) - (mediant r r' : ℝ) < 1 / ((r'.den : ℝ) * (n : ℝ)) := by
  rw [h.right_sub_mediant_real]
  have hr' : (0 : ℝ) < (r'.den : ℝ) := Nat.cast_pos.mpr r'.den_pos
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one h.one_le_order)
  have hsum : (n : ℝ) < (r.den : ℝ) + (r'.den : ℝ) := by
    exact_mod_cast h.lt_add_den
  exact one_div_lt_one_div_of_lt (mul_pos hr' hn) (mul_lt_mul_of_pos_left hsum hr')

/-! ### Unique Farey Bracketing of the Half-Open Unit Interval -/

/-- The greatest element of `Rat.fareyHalfOpenFinset n` whose real cast is at most `x`,
defaulting to `0` when no such element exists. For `1 ≤ n` and `x ∈ [0, 1)`, this is the unique
left endpoint `r ∈ fareyHalfOpenFinset n` satisfying `(r : ℝ) ≤ x < (fareySucc n r : ℝ)`. -/
@[expose] noncomputable def fareyBracket (n : ℕ) (x : ℝ) : ℚ := by
  classical
  exact if h : ((fareyHalfOpenFinset n).filter fun r : ℚ ↦ (r : ℝ) ≤ x).Nonempty then
    ((fareyHalfOpenFinset n).filter fun r : ℚ ↦ (r : ℝ) ≤ x).max' h
  else
    0

/-- Definitional conditional-maximum formula for `Rat.fareyBracket`. -/
lemma fareyBracket_def (n : ℕ) (x : ℝ) :
    fareyBracket n x = by
      classical
      exact if h : ((fareyHalfOpenFinset n).filter fun r : ℚ ↦ (r : ℝ) ≤ x).Nonempty then
        ((fareyHalfOpenFinset n).filter fun r : ℚ ↦ (r : ℝ) ≤ x).max' h
      else
        0 :=
  rfl

/-- At order `0`, `Rat.fareyBracket 0 x = 0` for every real number `x`. -/
@[simp, grind =]
lemma fareyBracket_zero_left (x : ℝ) : fareyBracket 0 x = 0 := by
  classical
  simp [fareyBracket_def]

/-- At `x = 0`, `Rat.fareyBracket n 0 = 0` for every order `n`. -/
@[simp, grind =]
lemma fareyBracket_zero (n : ℕ) : fareyBracket n 0 = 0 := by
  classical
  rw [fareyBracket_def]
  split_ifs with h
  · apply le_antisymm
    · have hmem := Finset.max'_mem _ h
      rw [Finset.mem_filter] at hmem
      exact_mod_cast hmem.2
    · have hmem := Finset.max'_mem _ h
      rw [Finset.mem_filter, mem_fareyHalfOpenFinset] at hmem
      exact hmem.1.1.1
  · rfl

private lemma fareyBracket_filter_nonempty {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x) :
    (by classical exact ((fareyHalfOpenFinset n).filter fun r : ℚ ↦ (r : ℝ) ≤ x).Nonempty) := by
  classical
  refine ⟨0, Finset.mem_filter.mpr ⟨zero_mem_fareyHalfOpenFinset hn, ?_⟩⟩
  simpa only [Rat.cast_zero] using hx0

private lemma fareyBracket_eq_max' {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x) :
    fareyBracket n x =
      (by
        classical
        exact ((fareyHalfOpenFinset n).filter fun r : ℚ ↦ (r : ℝ) ≤ x).max'
          (fareyBracket_filter_nonempty hn hx0)) := by
  classical
  have hne := fareyBracket_filter_nonempty hn hx0
  rw [fareyBracket_def]
  split_ifs
  rfl

/-- For `1 ≤ n` and `0 ≤ x`, `Rat.fareyBracket n x` lies in `Rat.fareyHalfOpenFinset n`. -/
theorem fareyBracket_mem_fareyHalfOpenFinset {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x) :
    fareyBracket n x ∈ fareyHalfOpenFinset n := by
  classical
  rw [fareyBracket_eq_max' hn hx0]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ (fareyBracket_filter_nonempty hn hx0))).1

/-- For `1 ≤ n` and `0 ≤ x`, `(fareyBracket n x : ℝ) ≤ x`. -/
theorem fareyBracket_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x) :
    (fareyBracket n x : ℝ) ≤ x := by
  classical
  rw [fareyBracket_eq_max' hn hx0]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ (fareyBracket_filter_nonempty hn hx0))).2

/-- For `1 ≤ n` and `x ∈ [0, 1)`, `x` lies strictly below the Farey successor of
`Rat.fareyBracket n x`. -/
theorem lt_fareySucc_fareyBracket {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x < (fareySucc n (fareyBracket n x) : ℝ) := by
  classical
  by_contra hnot
  push Not at hnot
  have hmem_half : fareyBracket n x ∈ fareyHalfOpenFinset n :=
    fareyBracket_mem_fareyHalfOpenFinset hn hx0
  have hsucc_mem : fareySucc n (fareyBracket n x) ∈ fareyFinset n :=
    mem_fareyFinset_fareySucc hmem_half
  have hsucc_lt_one : fareySucc n (fareyBracket n x) < 1 := by
    have : (fareySucc n (fareyBracket n x) : ℝ) < (1 : ℚ) := by
      simpa only [Rat.cast_one] using lt_of_le_of_lt hnot hx1
    exact Rat.cast_lt.mp this
  have hsucc_half : fareySucc n (fareyBracket n x) ∈ fareyHalfOpenFinset n := by
    rw [mem_fareyHalfOpenFinset]
    have hmem' := mem_fareyFinset.mp hsucc_mem
    exact ⟨⟨hmem'.1.1, hsucc_lt_one⟩, hmem'.2⟩
  have hsucc_filt :
      fareySucc n (fareyBracket n x) ∈
        (fareyHalfOpenFinset n).filter fun r : ℚ ↦ (r : ℝ) ≤ x :=
    Finset.mem_filter.mpr ⟨hsucc_half, hnot⟩
  have hle : fareySucc n (fareyBracket n x) ≤ fareyBracket n x := by
    conv_rhs => rw [fareyBracket_eq_max' hn hx0]
    exact Finset.le_max' _ _ hsucc_filt
  exact not_lt_of_ge hle (lt_fareySucc_of_mem_fareyHalfOpenFinset hmem_half)

/-- For `1 ≤ n` and `0 ≤ x`, `fareyBracket n x` and `fareySucc n (fareyBracket n x)` are
consecutive Farey fractions of order `n`. -/
theorem isConsecutiveFarey_fareyBracket {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x) :
    IsConsecutiveFarey n (fareyBracket n x) (fareySucc n (fareyBracket n x)) :=
  isConsecutiveFarey_fareySucc (fareyBracket_mem_fareyHalfOpenFinset hn hx0)

/-- Uniqueness characterization of `Rat.fareyBracket`: any `r ∈ fareyHalfOpenFinset n` with
`(r : ℝ) ≤ x < (fareySucc n r : ℝ)` equals `fareyBracket n x`. -/
theorem fareyBracket_eq_of_le_lt {n : ℕ} {r : ℚ} {x : ℝ}
    (hr : r ∈ fareyHalfOpenFinset n) (hle : (r : ℝ) ≤ x) (hlt : x < (fareySucc n r : ℝ)) :
    fareyBracket n x = r := by
  have hcons : IsConsecutiveFarey n r (fareySucc n r) := isConsecutiveFarey_fareySucc hr
  have hn : 1 ≤ n := hcons.one_le_order
  have hx0 : 0 ≤ x := le_trans (by exact_mod_cast (mem_fareyHalfOpenFinset.mp hr).1.1) hle
  have hbr_mem : fareyBracket n x ∈ fareyHalfOpenFinset n :=
    fareyBracket_mem_fareyHalfOpenFinset hn hx0
  have hbr_le : (fareyBracket n x : ℝ) ≤ x := fareyBracket_le hn hx0
  have hsucc_le : fareySucc n r ≤ 1 :=
    (mem_fareyFinset.mp (mem_fareyFinset_fareySucc hr)).1.2
  have hx1 : x < 1 := lt_of_lt_of_le hlt (by exact_mod_cast hsucc_le)
  have hbr_lt : x < (fareySucc n (fareyBracket n x) : ℝ) :=
    lt_fareySucc_fareyBracket hn hx0 hx1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt_r | hgt_r
  · have hnot := (isConsecutiveFarey_fareyBracket hn hx0).not_between
      (fareyHalfOpenFinset_subset_fareyFinset n hr)
    have hge : fareySucc n (fareyBracket n x) ≤ r := by
      by_contra hlt'
      exact hnot ⟨hlt_r, lt_of_not_ge hlt'⟩
    have hgeR : (fareySucc n (fareyBracket n x) : ℝ) ≤ (r : ℝ) := Rat.cast_le.mpr hge
    linarith
  · have hnot := hcons.not_between (fareyHalfOpenFinset_subset_fareyFinset n hbr_mem)
    have hge : fareySucc n r ≤ fareyBracket n x := by
      by_contra hlt'
      exact hnot ⟨hgt_r, lt_of_not_ge hlt'⟩
    have hgeR : (fareySucc n r : ℝ) ≤ (fareyBracket n x : ℝ) := Rat.cast_le.mpr hge
    linarith

/-- On any fraction `r ∈ fareyHalfOpenFinset n`, `Rat.fareyBracket n (r : ℝ) = r`. -/
theorem fareyBracket_of_mem_fareyHalfOpenFinset {n : ℕ} {r : ℚ}
    (hr : r ∈ fareyHalfOpenFinset n) : fareyBracket n (r : ℝ) = r :=
  fareyBracket_eq_of_le_lt hr le_rfl (Rat.cast_lt.mpr (lt_fareySucc_of_mem_fareyHalfOpenFinset hr))

/-- Existence and uniqueness of the Farey bracketing interval: for `1 ≤ n` and `x ∈ [0, 1)`,
there exists a unique `r ∈ fareyHalfOpenFinset n` such that
`(r : ℝ) ≤ x < (fareySucc n r : ℝ)`. -/
theorem existsUnique_mem_fareyHalfOpenFinset_le_lt_fareySucc {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∃! r ∈ fareyHalfOpenFinset n, (r : ℝ) ≤ x ∧ x < (fareySucc n r : ℝ) :=
  ⟨fareyBracket n x,
    ⟨fareyBracket_mem_fareyHalfOpenFinset hn hx0, fareyBracket_le hn hx0,
      lt_fareySucc_fareyBracket hn hx0 hx1⟩,
    fun _ ⟨hr, hle, hlt⟩ ↦ (fareyBracket_eq_of_le_lt hr hle hlt).symm⟩

/-! ### Closest Farey Approximation, Reduced Numerator, and Denominator -/

/-- The closest order-`n` Farey approximation of `α : ℝ`. For `n = 0`, it returns `⌊α⌋`.
For `1 ≤ n`, letting `r = fareyBracket n (Int.fract α)` be the unique Farey left bracket of
`Int.fract α`, it returns `⌊α⌋ + r` if `Int.fract α < mediant r (fareySucc n r)` and
`⌊α⌋ + fareySucc n r` otherwise. -/
@[expose] noncomputable def fareyApprox (n : ℕ) (α : ℝ) : ℚ :=
  if n = 0 then
    (⌊α⌋ : ℚ)
  else
    let r := fareyBracket n (Int.fract α)
    (⌊α⌋ : ℚ) + if Int.fract α < (mediant r (fareySucc n r) : ℝ) then r else fareySucc n r

/-- Definitional formula for `Rat.fareyApprox`. -/
lemma fareyApprox_def (n : ℕ) (α : ℝ) :
    fareyApprox n α =
      if n = 0 then
        (⌊α⌋ : ℚ)
      else
        let r := fareyBracket n (Int.fract α)
        (⌊α⌋ : ℚ) + if Int.fract α < (mediant r (fareySucc n r) : ℝ) then r else fareySucc n r :=
  rfl

/-- The reduced numerator of the closest order-`n` Farey approximation `Rat.fareyApprox n α`. -/
@[expose] noncomputable def fareyApproxNum (n : ℕ) (α : ℝ) : ℤ :=
  (fareyApprox n α).num

/-- Definitional formula for `Rat.fareyApproxNum`. -/
lemma fareyApproxNum_def (n : ℕ) (α : ℝ) : fareyApproxNum n α = (fareyApprox n α).num :=
  rfl

/-- The reduced denominator of the closest order-`n` Farey approximation
`Rat.fareyApprox n α`. -/
@[expose] noncomputable def fareyApproxDen (n : ℕ) (α : ℝ) : ℕ :=
  (fareyApprox n α).den

/-- Definitional formula for `Rat.fareyApproxDen`. -/
lemma fareyApproxDen_def (n : ℕ) (α : ℝ) : fareyApproxDen n α = (fareyApprox n α).den :=
  rfl

/-- At order `0`, `Rat.fareyApprox 0 α = ⌊α⌋`. -/
@[simp, grind =]
lemma fareyApprox_zero_left (α : ℝ) : fareyApprox 0 α = (⌊α⌋ : ℚ) := by
  simp [fareyApprox_def]

/-- At order `0`, `Rat.fareyApproxNum 0 α = ⌊α⌋`. -/
@[simp, grind =]
lemma fareyApproxNum_zero_left (α : ℝ) : fareyApproxNum 0 α = ⌊α⌋ := by
  rw [fareyApproxNum_def, fareyApprox_zero_left, Rat.num_intCast]

/-- At order `0`, `Rat.fareyApproxDen 0 α = 1`. -/
@[simp, grind =]
lemma fareyApproxDen_zero_left (α : ℝ) : fareyApproxDen 0 α = 1 := by
  rw [fareyApproxDen_def, fareyApprox_zero_left, Rat.den_intCast]

/-- Fraction representation of `Rat.fareyApprox n α` in `ℚ`. -/
lemma fareyApprox_eq_num_div_den (n : ℕ) (α : ℝ) :
    fareyApprox n α = (fareyApproxNum n α : ℚ) / (fareyApproxDen n α : ℚ) := by
  rw [fareyApproxNum_def, fareyApproxDen_def, Rat.num_div_den]

/-- Real cast of `Rat.fareyApprox n α` as the ratio of its reduced numerator and denominator. -/
lemma cast_fareyApprox (n : ℕ) (α : ℝ) :
    (fareyApprox n α : ℝ) = (fareyApproxNum n α : ℝ) / (fareyApproxDen n α : ℝ) := by
  rw [fareyApproxNum_def, fareyApproxDen_def, Rat.cast_def]

/-- The reduced numerator and denominator of `Rat.fareyApprox n α` are coprime. -/
lemma coprime_fareyApproxNum_fareyApproxDen (n : ℕ) (α : ℝ) :
    Nat.Coprime (fareyApproxNum n α).natAbs (fareyApproxDen n α) := by
  rw [fareyApproxNum_def, fareyApproxDen_def]
  exact (fareyApprox n α).reduced

/-- The denominator `Rat.fareyApproxDen n α` is strictly positive. -/
lemma fareyApproxDen_pos (n : ℕ) (α : ℝ) : 0 < fareyApproxDen n α := by
  rw [fareyApproxDen_def]
  exact (fareyApprox n α).den_pos

/-- The denominator `Rat.fareyApproxDen n α` is at least `1`. -/
lemma one_le_fareyApproxDen (n : ℕ) (α : ℝ) : 1 ≤ fareyApproxDen n α :=
  fareyApproxDen_pos n α

/-- Left-half characterization: if `r ∈ fareyHalfOpenFinset n` satisfies
`(r : ℝ) ≤ Int.fract α < (mediant r (fareySucc n r) : ℝ)`, then
`fareyApprox n α = (⌊α⌋ : ℚ) + r`. -/
theorem fareyApprox_eq_add_left_of_lt_mediant {n : ℕ} {α : ℝ} {r : ℚ}
    (hr : r ∈ fareyHalfOpenFinset n) (hle : (r : ℝ) ≤ Int.fract α)
    (hlt : Int.fract α < (mediant r (fareySucc n r) : ℝ)) :
    fareyApprox n α = (⌊α⌋ : ℚ) + r := by
  have hcons : IsConsecutiveFarey n r (fareySucc n r) := isConsecutiveFarey_fareySucc hr
  have hn : n ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le Nat.zero_lt_one hcons.one_le_order)
  have hlt_succ : Int.fract α < (fareySucc n r : ℝ) :=
    lt_trans hlt (Rat.cast_lt.mpr hcons.mediant_lt)
  have hbr : fareyBracket n (Int.fract α) = r := fareyBracket_eq_of_le_lt hr hle hlt_succ
  rw [fareyApprox_def, ite_eq_right hn]
  dsimp only
  rw [hbr]
  split_ifs
  rfl

/-- Right-half characterization: if `r ∈ fareyHalfOpenFinset n` satisfies
`(mediant r (fareySucc n r) : ℝ) ≤ Int.fract α < (fareySucc n r : ℝ)`, then
`fareyApprox n α = (⌊α⌋ : ℚ) + fareySucc n r`. -/
theorem fareyApprox_eq_add_right_of_mediant_le {n : ℕ} {α : ℝ} {r : ℚ}
    (hr : r ∈ fareyHalfOpenFinset n) (hle : (mediant r (fareySucc n r) : ℝ) ≤ Int.fract α)
    (hlt : Int.fract α < (fareySucc n r : ℝ)) :
    fareyApprox n α = (⌊α⌋ : ℚ) + fareySucc n r := by
  have hcons : IsConsecutiveFarey n r (fareySucc n r) := isConsecutiveFarey_fareySucc hr
  have hn : n ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le Nat.zero_lt_one hcons.one_le_order)
  have hle_left : (r : ℝ) ≤ Int.fract α :=
    le_trans (Rat.cast_le.mpr hcons.lt_mediant.le) hle
  have hbr : fareyBracket n (Int.fract α) = r := fareyBracket_eq_of_le_lt hr hle_left hlt
  rw [fareyApprox_def, ite_eq_right hn]
  dsimp only
  rw [hbr]
  split_ifs with h
  · exact False.elim (not_lt_of_ge hle h)
  · rfl

/-- For `1 ≤ n`, subtracting `⌊α⌋` from `Rat.fareyApprox n α` produces an element of
`Rat.fareyFinset n`. -/
theorem fareyApprox_sub_floor_mem_fareyFinset {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    fareyApprox n α - (⌊α⌋ : ℚ) ∈ fareyFinset n := by
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [fareyApprox_def, ite_eq_right hn0]
  dsimp only
  rw [add_sub_cancel_left]
  have hbr_half : fareyBracket n (Int.fract α) ∈ fareyHalfOpenFinset n :=
    fareyBracket_mem_fareyHalfOpenFinset hn (Int.fract_nonneg α)
  split_ifs
  · exact fareyHalfOpenFinset_subset_fareyFinset n hbr_half
  · exact mem_fareyFinset_fareySucc hbr_half

/-- The reduced denominator of `Rat.fareyApprox n α` equals that of its fractional part
`fareyApprox n α - ⌊α⌋`. -/
theorem fareyApproxDen_eq_sub_floor_den (n : ℕ) (α : ℝ) :
    fareyApproxDen n α = (fareyApprox n α - (⌊α⌋ : ℚ)).den := by
  rw [fareyApproxDen_def, Rat.sub_intCast_den]

/-- The reduced numerator of `Rat.fareyApprox n α` satisfies
`fareyApproxNum n α = (fareyApprox n α - ⌊α⌋).num + ⌊α⌋ * (fareyApprox n α - ⌊α⌋).den`. -/
theorem fareyApproxNum_eq_sub_floor_num_add (n : ℕ) (α : ℝ) :
    fareyApproxNum n α =
      (fareyApprox n α - (⌊α⌋ : ℚ)).num + ⌊α⌋ * ((fareyApprox n α - (⌊α⌋ : ℚ)).den : ℤ) := by
  have h : fareyApprox n α = (fareyApprox n α - (⌊α⌋ : ℚ)) + (⌊α⌋ : ℚ) := by ring
  rw [fareyApproxNum_def]
  conv_lhs => rw [h, add_intCast_num_eq]

/-- For `1 ≤ n`, the reduced denominator of `Rat.fareyApprox n α` is at most `n`. -/
theorem fareyApproxDen_le {n : ℕ} (hn : 1 ≤ n) (α : ℝ) : fareyApproxDen n α ≤ n := by
  rw [fareyApproxDen_eq_sub_floor_den]
  exact (mem_fareyFinset.mp (fareyApprox_sub_floor_mem_fareyFinset hn α)).2

/-- For every order `n : ℕ`, `Rat.fareyApproxDen n α ≤ max 1 n`. -/
theorem fareyApproxDen_le_max (n : ℕ) (α : ℝ) : fareyApproxDen n α ≤ max 1 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact le_trans (fareyApproxDen_le hn α) (le_max_right 1 n)

/-! ### Integer Translation Equivariance and Exactness on Farey Fractions -/

/-- Integer translation equivariance of `Rat.fareyApprox`:
`fareyApprox n (α + k) = fareyApprox n α + k`. -/
@[simp, grind =]
theorem fareyApprox_add_intCast (n : ℕ) (α : ℝ) (k : ℤ) :
    fareyApprox n (α + (k : ℝ)) = fareyApprox n α + (k : ℚ) := by
  rw [fareyApprox_def, fareyApprox_def, Int.floor_add_intCast, Int.fract_add_intCast]
  split_ifs <;> push_cast <;> ring

/-- Integer translation equivariance of `Rat.fareyApproxDen`:
`fareyApproxDen n (α + k) = fareyApproxDen n α`. -/
@[simp, grind =]
theorem fareyApproxDen_add_intCast (n : ℕ) (α : ℝ) (k : ℤ) :
    fareyApproxDen n (α + (k : ℝ)) = fareyApproxDen n α := by
  rw [fareyApproxDen_def, fareyApproxDen_def, fareyApprox_add_intCast, Rat.add_intCast_den]

/-- Integer translation equivariance of `Rat.fareyApproxNum`:
`fareyApproxNum n (α + k) = fareyApproxNum n α + k * fareyApproxDen n α`. -/
@[simp, grind =]
theorem fareyApproxNum_add_intCast (n : ℕ) (α : ℝ) (k : ℤ) :
    fareyApproxNum n (α + (k : ℝ)) = fareyApproxNum n α + k * (fareyApproxDen n α : ℤ) := by
  rw [fareyApproxNum_def, fareyApproxNum_def, fareyApproxDen_def, fareyApprox_add_intCast,
    add_intCast_num_eq]

/-- If `r ∈ fareyFinset n` equals `Int.fract α`, then `fareyApprox n α = ⌊α⌋ + r`. -/
theorem fareyApprox_eq_of_fract_mem_fareyFinset {n : ℕ} {α : ℝ} {r : ℚ}
    (hr : r ∈ fareyFinset n) (hα : Int.fract α = (r : ℝ)) :
    fareyApprox n α = (⌊α⌋ : ℚ) + r := by
  have hr_lt_one : r < 1 := by
    have h1 : (r : ℝ) < 1 := hα ▸ Int.fract_lt_one α
    exact_mod_cast h1
  have hr_half : r ∈ fareyHalfOpenFinset n := by
    rw [mem_fareyHalfOpenFinset]
    have hmem := mem_fareyFinset.mp hr
    exact ⟨⟨hmem.1.1, hr_lt_one⟩, hmem.2⟩
  refine fareyApprox_eq_add_left_of_lt_mediant hr_half (le_of_eq hα.symm) ?_
  rw [hα]
  exact Rat.cast_lt.mpr (isConsecutiveFarey_fareySucc hr_half).lt_mediant

/-- On every integer `k : ℤ`, `Rat.fareyApprox n (k : ℝ) = k`. -/
@[simp, grind =]
theorem fareyApprox_intCast (n : ℕ) (k : ℤ) : fareyApprox n (k : ℝ) = (k : ℚ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simpa only [Int.floor_intCast, add_zero] using fareyApprox_eq_of_fract_mem_fareyFinset
      (zero_mem_fareyFinset hn) (by simp : Int.fract (k : ℝ) = ((0 : ℚ) : ℝ))

/-- On every integer `k : ℤ`, `Rat.fareyApproxNum n (k : ℝ) = k`. -/
@[simp, grind =]
theorem fareyApproxNum_intCast (n : ℕ) (k : ℤ) : fareyApproxNum n (k : ℝ) = k := by
  rw [fareyApproxNum_def, fareyApprox_intCast, Rat.num_intCast]

/-- On every integer `k : ℤ`, `Rat.fareyApproxDen n (k : ℝ) = 1`. -/
@[simp, grind =]
theorem fareyApproxDen_intCast (n : ℕ) (k : ℤ) : fareyApproxDen n (k : ℝ) = 1 := by
  rw [fareyApproxDen_def, fareyApprox_intCast, Rat.den_intCast]

/-- At `α = 0`, `Rat.fareyApprox n 0 = 0` for every order `n`. -/
@[simp, grind =]
theorem fareyApprox_zero (n : ℕ) : fareyApprox n 0 = 0 := by
  simpa only [Int.cast_zero] using fareyApprox_intCast n 0

/-- At `α = 1`, `Rat.fareyApprox n 1 = 1` for every order `n`. -/
@[simp, grind =]
theorem fareyApprox_one (n : ℕ) : fareyApprox n 1 = 1 := by
  simpa only [Int.cast_one] using fareyApprox_intCast n 1

/-- At `α = 0`, `Rat.fareyApproxNum n 0 = 0` for every order `n`. -/
@[simp, grind =]
theorem fareyApproxNum_zero (n : ℕ) : fareyApproxNum n 0 = 0 := by
  simpa only [Int.cast_zero] using fareyApproxNum_intCast n 0

/-- At `α = 0`, `Rat.fareyApproxDen n 0 = 1` for every order `n`. -/
@[simp, grind =]
theorem fareyApproxDen_zero (n : ℕ) : fareyApproxDen n 0 = 1 := by
  simpa only [Int.cast_zero] using fareyApproxDen_intCast n 0

/-- At `α = 1`, `Rat.fareyApproxNum n 1 = 1` for every order `n`. -/
@[simp, grind =]
theorem fareyApproxNum_one (n : ℕ) : fareyApproxNum n 1 = 1 := by
  simpa only [Int.cast_one] using fareyApproxNum_intCast n 1

/-- At `α = 1`, `Rat.fareyApproxDen n 1 = 1` for every order `n`. -/
@[simp, grind =]
theorem fareyApproxDen_one (n : ℕ) : fareyApproxDen n 1 = 1 := by
  simpa only [Int.cast_one] using fareyApproxDen_intCast n 1

/-- For `1 ≤ n` and `α ∈ [0, 1]`, `Rat.fareyApprox n α ∈ fareyFinset n`. -/
theorem fareyApprox_mem_fareyFinset {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    fareyApprox n α ∈ fareyFinset n := by
  rcases h1.lt_or_eq with hlt | rfl
  · have hfl : ⌊α⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h0, hlt⟩
    simpa only [hfl, Int.cast_zero, sub_zero] using fareyApprox_sub_floor_mem_fareyFinset hn α
  · rw [fareyApprox_one]; exact one_mem_fareyFinset hn

/-- Exactness on Farey fractions: every `r ∈ fareyFinset n` is fixed by `Rat.fareyApprox n`. -/
theorem fareyApprox_of_mem_fareyFinset {n : ℕ} {r : ℚ} (hr : r ∈ fareyFinset n) :
    fareyApprox n (r : ℝ) = r := by
  have hmem := mem_fareyFinset.mp hr
  rcases hmem.1.2.lt_or_eq with hlt | rfl
  · have hr0 : (0 : ℝ) ≤ (r : ℝ) := Rat.cast_nonneg.mpr hmem.1.1
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hlt
    have hfl : ⌊(r : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hr0, hr1⟩
    simpa only [hfl, Int.cast_zero, zero_add] using
      fareyApprox_eq_of_fract_mem_fareyFinset hr (Int.fract_eq_self.mpr ⟨hr0, hr1⟩)
  · simp

/-- Exactness on bounded-denominator rationals: if `q.den ≤ n`, then
`fareyApprox n (q : ℝ) = q`. -/
theorem fareyApprox_ratCast_of_den_le {n : ℕ} {q : ℚ} (hq : q.den ≤ n) :
    fareyApprox n (q : ℝ) = q := by
  set k : ℤ := ⌊(q : ℝ)⌋
  set r : ℚ := q - (k : ℚ)
  have hfr : Int.fract (q : ℝ) = (r : ℝ) := by
    simp only [r, k, Int.fract, Rat.cast_sub, Rat.cast_intCast]
  have hr_mem : r ∈ fareyFinset n := mem_fareyFinset.mpr
    ⟨⟨by exact_mod_cast (hfr ▸ Int.fract_nonneg (q : ℝ)),
      by exact_mod_cast (hfr ▸ (Int.fract_lt_one (q : ℝ)).le)⟩,
      by simpa only [r, Rat.sub_intCast_den] using hq⟩
  rw [fareyApprox_eq_of_fract_mem_fareyFinset hr_mem hfr]
  simp only [k, r]; ring

/-! ### Dirichlet-Type Approximation Bounds -/

/-- Sharp rational approximation bound for `Rat.fareyApprox n α`: for `1 ≤ n`,
`|α - fareyApprox n α| ≤ 1 / (fareyApproxDen n α * (n + 1))`. -/
theorem abs_sub_fareyApprox_le {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    |α - (fareyApprox n α : ℝ)| ≤ 1 / ((fareyApproxDen n α : ℝ) * ((n : ℝ) + 1)) := by
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le Nat.zero_lt_one hn)
  set r : ℚ := fareyBracket n (Int.fract α)
  set r' : ℚ := fareySucc n r
  have hcons : IsConsecutiveFarey n r r' := isConsecutiveFarey_fareyBracket hn (Int.fract_nonneg α)
  have hle_x : (r : ℝ) ≤ Int.fract α := fareyBracket_le hn (Int.fract_nonneg α)
  have hx_lt : Int.fract α < (r' : ℝ) :=
    lt_fareySucc_fareyBracket hn (Int.fract_nonneg α) (Int.fract_lt_one α)
  by_cases hlt : Int.fract α < (mediant r r' : ℝ)
  · have hfa : fareyApprox n α = (⌊α⌋ : ℚ) + r := by
      rw [fareyApprox_def, ite_eq_right hn0]
      dsimp only
      split_ifs with h
      · rfl
      · exact False.elim (h hlt)
    have hden : fareyApproxDen n α = r.den := by
      rw [fareyApproxDen_def, hfa, Rat.intCast_add_den]
    have hsub : α - (fareyApprox n α : ℝ) = Int.fract α - (r : ℝ) := by
      rw [hfa, Int.fract, Rat.cast_add, Rat.cast_intCast]
      ring
    rw [hsub, hden, abs_of_nonneg (sub_nonneg.mpr hle_x)]
    exact le_trans (sub_le_sub_right hlt.le (r : ℝ)) hcons.mediant_sub_left_le_inv_den_mul_add_one
  · have hge : (mediant r r' : ℝ) ≤ Int.fract α := le_of_not_gt hlt
    have hfa : fareyApprox n α = (⌊α⌋ : ℚ) + r' := by
      rw [fareyApprox_def, ite_eq_right hn0]
      dsimp only
      split_ifs with h
      · exact False.elim (hlt h)
      · rfl
    have hden : fareyApproxDen n α = r'.den := by
      rw [fareyApproxDen_def, hfa, Rat.intCast_add_den]
    have hsub : α - (fareyApprox n α : ℝ) = Int.fract α - (r' : ℝ) := by
      rw [hfa, Int.fract, Rat.cast_add, Rat.cast_intCast]
      ring
    rw [hsub, hden, abs_of_neg (sub_neg.mpr hx_lt), neg_sub]
    exact le_trans (sub_le_sub_left hge (r' : ℝ)) hcons.right_sub_mediant_le_inv_den_mul_add_one

/-- Strict rational approximation bound for `Rat.fareyApprox n α`: for `1 ≤ n`,
`|α - fareyApprox n α| < 1 / (fareyApproxDen n α * n)`. -/
theorem abs_sub_fareyApprox_lt {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    |α - (fareyApprox n α : ℝ)| < 1 / ((fareyApproxDen n α : ℝ) * (n : ℝ)) := by
  have hden_pos : (0 : ℝ) < (fareyApproxDen n α : ℝ) :=
    Nat.cast_pos.mpr (fareyApproxDen_pos n α)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hlt : (fareyApproxDen n α : ℝ) * (n : ℝ) < (fareyApproxDen n α : ℝ) * ((n : ℝ) + 1) :=
    mul_lt_mul_of_pos_left (lt_add_one (n : ℝ)) hden_pos
  exact lt_of_le_of_lt (abs_sub_fareyApprox_le hn α)
    (one_div_lt_one_div_of_lt (mul_pos hden_pos hn_pos) hlt)

private lemma abs_fareyApproxDen_mul_sub_fareyApproxNum_eq (n : ℕ) (α : ℝ) :
    |(fareyApproxDen n α : ℝ) * α - (fareyApproxNum n α : ℝ)| =
      (fareyApproxDen n α : ℝ) * |α - (fareyApprox n α : ℝ)| := by
  have hden_pos : (0 : ℝ) < (fareyApproxDen n α : ℝ) :=
    Nat.cast_pos.mpr (fareyApproxDen_pos n α)
  have hmul : (fareyApproxDen n α : ℝ) * (α - (fareyApprox n α : ℝ)) =
      (fareyApproxDen n α : ℝ) * α - (fareyApproxNum n α : ℝ) := by
    rw [cast_fareyApprox, mul_sub, mul_div_cancel₀ _ hden_pos.ne']
  rw [← hmul, abs_mul, abs_of_pos hden_pos]

/-- Sharp Dirichlet linear-form bound for `Rat.fareyApprox n α`: for `1 ≤ n`,
`|fareyApproxDen n α * α - fareyApproxNum n α| ≤ 1 / (n + 1)`. -/
theorem abs_fareyApproxDen_mul_sub_fareyApproxNum_le {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    |(fareyApproxDen n α : ℝ) * α - (fareyApproxNum n α : ℝ)| ≤ 1 / ((n : ℝ) + 1) := by
  rw [abs_fareyApproxDen_mul_sub_fareyApproxNum_eq]
  have hden_pos : (0 : ℝ) < (fareyApproxDen n α : ℝ) :=
    Nat.cast_pos.mpr (fareyApproxDen_pos n α)
  calc
    (fareyApproxDen n α : ℝ) * |α - (fareyApprox n α : ℝ)|
      ≤ (fareyApproxDen n α : ℝ) * (1 / ((fareyApproxDen n α : ℝ) * ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (abs_sub_fareyApprox_le hn α) hden_pos.le
    _ = 1 / ((n : ℝ) + 1) := by
        rw [mul_one_div, ← div_div, div_self hden_pos.ne']

/-- Strict Dirichlet linear-form bound for `Rat.fareyApprox n α`: for `1 ≤ n`,
`|fareyApproxDen n α * α - fareyApproxNum n α| < 1 / n`. -/
theorem abs_fareyApproxDen_mul_sub_fareyApproxNum_lt {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    |(fareyApproxDen n α : ℝ) * α - (fareyApproxNum n α : ℝ)| < 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  exact lt_of_le_of_lt (abs_fareyApproxDen_mul_sub_fareyApproxNum_le hn α)
    (one_div_lt_one_div_of_lt hn_pos (lt_add_one (n : ℝ)))

/-! ### Concrete Witnesses and Mediant Tie-Breaking -/

private lemma fareySucc_three_one_third : fareySucc 3 (1 / 3) = 1 / 2 := by
  have hcons : IsConsecutiveFarey 3 (1 / 3) (1 / 2) := by
    refine isConsecutiveFarey_iff_areFareyNeighbors.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_fareyFinset]; norm_num
    · rw [mem_fareyFinset]; norm_num
    · rw [areFareyNeighbors_iff]; norm_num
    · norm_num
  exact (eq_fareySucc_of_isConsecutiveFarey hcons).symm

/-- Concrete evaluation at order `2`: `1 / 4 < mediant 0 (1 / 2) = 1 / 3`, so
`fareyApprox 2 (1 / 4) = 0`. -/
lemma fareyApprox_two_one_fourth : fareyApprox 2 (1 / 4 : ℝ) = 0 := by
  have h0 : (0 : ℚ) ∈ fareyHalfOpenFinset 2 := zero_mem_fareyHalfOpenFinset (by norm_num)
  have hsucc : fareySucc 2 0 = 1 / 2 := by
    simpa only [Nat.cast_ofNat] using fareySucc_zero (Q := 2) (by norm_num)
  have hmed : mediant (0 : ℚ) (1 / 2) = 1 / 3 := by rw [mediant_def]; norm_num
  have hfl : ⌊(1 / 4 : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr (by norm_num)
  have hfr : Int.fract (1 / 4 : ℝ) = 1 / 4 := Int.fract_eq_self.mpr (by norm_num)
  have h := fareyApprox_eq_add_left_of_lt_mediant (α := (1 / 4 : ℝ)) h0
    (by rw [hfr]; norm_num) (by rw [hfr, hsucc, hmed]; norm_num)
  simpa only [hfl, Int.cast_zero, zero_add] using h

/-- Concrete mediant tie-breaking witness at order `2`: `1 / 3 = mediant 0 (1 / 2)`, so
`fareyApprox 2 (1 / 3) = 1 / 2`. -/
lemma fareyApprox_two_one_third : fareyApprox 2 (1 / 3 : ℝ) = 1 / 2 := by
  have h0 : (0 : ℚ) ∈ fareyHalfOpenFinset 2 := zero_mem_fareyHalfOpenFinset (by norm_num)
  have hsucc : fareySucc 2 0 = 1 / 2 := by
    simpa only [Nat.cast_ofNat] using fareySucc_zero (Q := 2) (by norm_num)
  have hmed : mediant (0 : ℚ) (1 / 2) = 1 / 3 := by rw [mediant_def]; norm_num
  have hfl : ⌊(1 / 3 : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr (by norm_num)
  have hfr : Int.fract (1 / 3 : ℝ) = 1 / 3 := Int.fract_eq_self.mpr (by norm_num)
  have h := fareyApprox_eq_add_right_of_mediant_le (α := (1 / 3 : ℝ)) h0
    (by rw [hfr, hsucc, hmed]; norm_num) (by rw [hfr, hsucc]; norm_num)
  simpa only [hfl, Int.cast_zero, zero_add, hsucc] using h

/-- Sharpness witness for `Rat.abs_fareyApproxDen_mul_sub_fareyApproxNum_le`: at order `2` and
`α = 1 / 3`, the linear-form error equals `1 / (2 + 1) = 1 / 3`. -/
lemma abs_fareyApproxDen_mul_sub_fareyApproxNum_two_one_third :
    |(fareyApproxDen 2 (1 / 3 : ℝ) : ℝ) * (1 / 3 : ℝ) -
      (fareyApproxNum 2 (1 / 3 : ℝ) : ℝ)| = 1 / ((2 : ℝ) + 1) := by
  rw [fareyApproxDen_def, fareyApproxNum_def, fareyApprox_two_one_third]
  norm_num

/-- Concrete evaluation at order `3`: `mediant (1 / 3) (1 / 2) = 2 / 5 ≤ 5 / 12 < 1 / 2`, so
`fareyApprox 3 (5 / 12) = 1 / 2`. -/
lemma fareyApprox_three_five_twelfths : fareyApprox 3 (5 / 12 : ℝ) = 1 / 2 := by
  have hmem : (1 / 3 : ℚ) ∈ fareyHalfOpenFinset 3 := by rw [mem_fareyHalfOpenFinset]; norm_num
  have hfl : ⌊(5 / 12 : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr (by norm_num)
  have hfr : Int.fract (5 / 12 : ℝ) = 5 / 12 := Int.fract_eq_self.mpr (by norm_num)
  have h := fareyApprox_eq_add_right_of_mediant_le (α := (5 / 12 : ℝ)) hmem
    (by rw [hfr, fareySucc_three_one_third, mediant_one_third_one_half]; norm_num)
    (by rw [hfr, fareySucc_three_one_third]; norm_num)
  simpa only [hfl, Int.cast_zero, zero_add, fareySucc_three_one_third] using h

/-- Concrete evaluation at order `3`: `1 / 3 ≤ 3 / 8 < mediant (1 / 3) (1 / 2) = 2 / 5`, so
`fareyApprox 3 (3 / 8) = 1 / 3`. -/
lemma fareyApprox_three_three_eighths : fareyApprox 3 (3 / 8 : ℝ) = 1 / 3 := by
  have hmem : (1 / 3 : ℚ) ∈ fareyHalfOpenFinset 3 := by rw [mem_fareyHalfOpenFinset]; norm_num
  have hfl : ⌊(3 / 8 : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr (by norm_num)
  have hfr : Int.fract (3 / 8 : ℝ) = 3 / 8 := Int.fract_eq_self.mpr (by norm_num)
  have h := fareyApprox_eq_add_left_of_lt_mediant (α := (3 / 8 : ℝ)) hmem
    (by rw [hfr]; norm_num)
    (by rw [hfr, fareySucc_three_one_third, mediant_one_third_one_half]; norm_num)
  simpa only [hfl, Int.cast_zero, zero_add] using h

end Rat
