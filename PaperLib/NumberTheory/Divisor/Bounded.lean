module

public import Mathlib.Data.Nat.Squarefree

import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Bounded Divisor Sets, Complementary Symmetry, and Difference-of-Squares Factorizations

This module develops the theory of bounded divisor sets of natural numbers, the truncated
divisor-counting function $d_{\le i}(k)$, the complementary divisor involution $d \mapsto k / d$,
balanced divisors $\min(d, k / d) > i$, strictly increasing divisor pairs $d < n / d$, and positive
difference-of-squares representations $b^2 = a^2 + n$.

## Main declarations

* `Nat.divisorsLe`, `Nat.countDivisorsLe`: positive divisors of $k$ at most $i$ and $d_{\le i}(k)$,
  with membership, monotonicity, saturation, step recursion, and `countDivisorsLe_five_fifteen`.
* `Nat.divisorsCompLe`, `Nat.divisorsBothGt`: complementary-bounded divisors $k / d \le i$ and
  central balanced divisors $\min(d, k / d) > i$, with involution identities
  `Nat.image_div_divisorsLe` and `Nat.card_divisorsCompLe_eq_countDivisorsLe`.
* `Nat.disjoint_divisorsLe_divisorsCompLe`, `Nat.divisors_eq_union_of_sq_lt`,
  `Nat.two_mul_countDivisorsLe_le_card_divisors`, `Nat.card_divisorsBothGt_eq`,
  `Nat.card_divisorsBothGt_cast_int`, `Nat.card_divisorsBothGt_cast_rat`,
  `Nat.not_card_divisorsBothGt_cast_int_two_four`: three-way divisor partition for $i^2 < k$,
  guarded signed/rational formulas, and sharpness at $i = 2, k = 4$.
* `Nat.divisorsLt`, `Nat.card_divisors_eq_two_mul_card_divisorsLt_add`,
  `Nat.two_mul_card_divisorsLt_eq_card_divisors`, `Nat.card_divisors_eq_two_pow_card_primeFactors`,
  `Nat.card_divisorsLt_eq_two_pow_pred`, `Nat.even_card_divisorsLt_of_squarefree_of_even`:
  strictly increasing divisor pairs $d < n / d$, square-parity criteria, and squarefree formulas.
* `Nat.diffSqPairs`, `Nat.diffSqPairsEquiv`, `Nat.diffSqPairsFstEquiv`, `Nat.card_diffSqPairs`,
  `Nat.card_diffSqPairs_of_squarefree_of_even`, `Nat.card_diffSqPairs_of_odd`,
  `Nat.card_diffSqPairs_of_squarefree_of_odd`, `Nat.sum_card_divisorsBothGt_shifted_sq`,
  `Nat.even_card_divisorsLt_add_card_diffSqPairs`,
  `Nat.even_card_divisorsLt_add_sum_card_divisorsBothGt`: positive difference-of-squares pairs
  $b^2 = a^2 + n$ ($0 < a < b$), same-parity and first-coordinate bijections, shifted-square
  balanced-divisor summation, and squarefree parity corollaries for $n \ge 3$.
-/

public section

namespace PaperLib.Nat

/-! ### Bounded divisor sets and the truncated divisor function -/

section BoundedDivisors

/-- The finset of positive divisors of `k` that do not exceed `i` (`divisorsLe i 0 = ∅`). -/
@[expose] def divisorsLe (i k : ℕ) : Finset ℕ :=
  k.divisors.filter (· ≤ i)

/-- Unfolding identity for `Nat.divisorsLe`. -/
theorem divisorsLe_def (i k : ℕ) : divisorsLe i k = k.divisors.filter (· ≤ i) := rfl

@[simp, grind =]
theorem mem_divisorsLe {i k d : ℕ} : d ∈ divisorsLe i k ↔ d ∣ k ∧ k ≠ 0 ∧ d ≤ i := by
  rw [divisorsLe_def, Finset.mem_filter, Nat.mem_divisors, and_assoc]

/-- Characterization of `Nat.divisorsLe` via membership in `k.divisors`. -/
theorem mem_divisorsLe_iff_mem_divisors {i k d : ℕ} :
    d ∈ divisorsLe i k ↔ d ∈ k.divisors ∧ d ≤ i :=
  Finset.mem_filter

/-- Every element of `divisorsLe i k` belongs to `k.divisors`. -/
theorem mem_divisors_of_mem_divisorsLe {i k d : ℕ} (h : d ∈ divisorsLe i k) : d ∈ k.divisors :=
  (mem_divisorsLe_iff_mem_divisors.mp h).1

/-- Every element of `divisorsLe i k` divides `k`. -/
theorem dvd_of_mem_divisorsLe {i k d : ℕ} (h : d ∈ divisorsLe i k) : d ∣ k :=
  (mem_divisorsLe.mp h).1

/-- Every element of `divisorsLe i k` is at most `i`. -/
theorem le_of_mem_divisorsLe {i k d : ℕ} (h : d ∈ divisorsLe i k) : d ≤ i :=
  (mem_divisorsLe.mp h).2.2

/-- Every element of `divisorsLe i k` is positive. -/
theorem pos_of_mem_divisorsLe {i k d : ℕ} (h : d ∈ divisorsLe i k) : 0 < d :=
  Nat.pos_of_mem_divisors (mem_divisors_of_mem_divisorsLe h)

/-- Every bounded divisor of `k` is a divisor of `k`. -/
theorem divisorsLe_subset_divisors (i k : ℕ) :
    divisorsLe i k ⊆ k.divisors := Finset.filter_subset _ _

/-- Every bounded divisor of `k` up to `i` lies in `[1, i]`. -/
theorem divisorsLe_subset_Icc (i k : ℕ) : divisorsLe i k ⊆ Finset.Icc 1 i :=
  fun _ hd ↦ Finset.mem_Icc.mpr ⟨pos_of_mem_divisorsLe hd, le_of_mem_divisorsLe hd⟩

/-- Monotonicity of `Nat.divisorsLe` in the upper threshold `i`. -/
@[gcongr]
theorem divisorsLe_mono_left {i j k : ℕ} (h : i ≤ j) : divisorsLe i k ⊆ divisorsLe j k :=
  fun _ hd ↦ mem_divisorsLe.mpr ⟨(mem_divisorsLe.mp hd).1, (mem_divisorsLe.mp hd).2.1,
    (mem_divisorsLe.mp hd).2.2.trans h⟩

/-- The map `i ↦ divisorsLe i k` is monotone. -/
theorem monotone_divisorsLe (k : ℕ) :
    Monotone (fun i ↦ divisorsLe i k) := fun _ _ h ↦ divisorsLe_mono_left h

@[simp]
theorem divisorsLe_zero_right (i : ℕ) : divisorsLe i 0 = ∅ := by simp [divisorsLe_def]

@[simp]
theorem divisorsLe_zero_left (k : ℕ) : divisorsLe 0 k = ∅ := by
  ext d
  simp only [mem_divisorsLe, nonpos_iff_eq_zero, Finset.notMem_empty, iff_false, not_and]
  rintro hd hk rfl; exact hk (zero_dvd_iff.mp hd)

/-- For nonzero `k`, the only positive divisor of `k` at most `1` is `1`. -/
theorem divisorsLe_one_left {k : ℕ} (hk : k ≠ 0) : divisorsLe 1 k = {1} := by
  ext d
  simp only [mem_divisorsLe, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, _, hle⟩
    have hpos := Nat.pos_of_dvd_of_pos hd hk.bot_lt
    omega
  · rintro rfl
    exact ⟨one_dvd k, hk, le_rfl⟩

/-- For `1 ≤ i`, `divisorsLe i 1 = {1}`. -/
theorem divisorsLe_one_right {i : ℕ} (hi : 1 ≤ i) : divisorsLe i 1 = {1} := by
  ext d
  simp only [mem_divisorsLe, Nat.dvd_one, ne_eq, one_ne_zero, not_false_eq_true, true_and,
    Finset.mem_singleton]
  omega

/-- When `k ≤ i`, `divisorsLe i k` coincides with `k.divisors`. -/
theorem divisorsLe_of_ge {i k : ℕ} (h : k ≤ i) : divisorsLe i k = k.divisors :=
  Finset.filter_eq_self.mpr fun _ hd ↦ (Nat.divisor_le hd).trans h

/-- At threshold `k`, `divisorsLe k k` is `k.divisors`. -/
theorem divisorsLe_self (k : ℕ) : divisorsLe k k = k.divisors := divisorsLe_of_ge le_rfl

/-- One-step threshold recursion for `Nat.divisorsLe` when `k ≠ 0`. -/
theorem divisorsLe_succ_left {k : ℕ} (hk : k ≠ 0) (i : ℕ) :
    divisorsLe (i + 1) k =
      if i + 1 ∣ k then insert (i + 1) (divisorsLe i k) else divisorsLe i k := by
  ext d
  split_ifs with hdvd
  · simp only [mem_divisorsLe, Finset.mem_insert]
    refine ⟨fun ⟨hd, _, hle⟩ ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hd, hk, by omega⟩
    · rintro (rfl | ⟨hd, -, hle⟩)
      · exact ⟨hdvd, hk, le_rfl⟩
      · exact ⟨hd, hk, by omega⟩
  · simp only [mem_divisorsLe]
    refine ⟨fun ⟨hd, _, hle⟩ ↦ ⟨hd, hk, ?_⟩, fun ⟨hd, _, _hle⟩ ↦ ⟨hd, hk, by omega⟩⟩
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact absurd hd hdvd
    · omega

/-- The truncated divisor-counting function $d_{\le i}(k)$, giving the number of positive divisors
of `k` that do not exceed `i` (`countDivisorsLe i 0 = 0`). -/
@[expose] def countDivisorsLe (i k : ℕ) : ℕ := (divisorsLe i k).card

/-- Unfolding identity for `Nat.countDivisorsLe`. -/
theorem countDivisorsLe_def (i k : ℕ) : countDivisorsLe i k = (divisorsLe i k).card := rfl

/-- Zero has no bounded positive divisors (`countDivisorsLe i 0 = 0`). -/
theorem countDivisorsLe_zero_right (i : ℕ) :
    countDivisorsLe i 0 = 0 := by simp [countDivisorsLe_def]

@[simp]
theorem countDivisorsLe_zero_left (k : ℕ) :
    countDivisorsLe 0 k = 0 := by simp [countDivisorsLe_def]

/-- For nonzero `k`, `countDivisorsLe 1 k = 1`. -/
theorem countDivisorsLe_one_left {k : ℕ} (hk : k ≠ 0) : countDivisorsLe 1 k = 1 := by
  simp [countDivisorsLe_def, divisorsLe_one_left hk]

/-- For `1 ≤ i`, `countDivisorsLe i 1 = 1`. -/
theorem countDivisorsLe_one_right {i : ℕ} (hi : 1 ≤ i) : countDivisorsLe i 1 = 1 := by
  rw [countDivisorsLe_def, divisorsLe_one_right hi, Finset.card_singleton]

/-- For `1 ≤ i` and `k ≠ 0`, `countDivisorsLe i k` is positive since `1` divides `k`. -/
theorem countDivisorsLe_pos {i k : ℕ} (hi : 1 ≤ i) (hk : k ≠ 0) : 0 < countDivisorsLe i k :=
  Finset.card_pos.mpr ⟨1, mem_divisorsLe.mpr ⟨one_dvd k, hk, hi⟩⟩

/-- `countDivisorsLe i k` never exceeds `k.divisors.card`. -/
theorem countDivisorsLe_le_card_divisors (i k : ℕ) : countDivisorsLe i k ≤ k.divisors.card :=
  Finset.card_le_card (divisorsLe_subset_divisors i k)

/-- `countDivisorsLe i k` never exceeds the threshold `i`. -/
theorem countDivisorsLe_le_left (i k : ℕ) : countDivisorsLe i k ≤ i :=
  (Finset.card_le_card (divisorsLe_subset_Icc i k)).trans (by simp)

/-- Monotonicity of `Nat.countDivisorsLe` in the upper threshold `i`. -/
@[gcongr]
theorem countDivisorsLe_mono_left {i j k : ℕ} (h : i ≤ j) :
    countDivisorsLe i k ≤ countDivisorsLe j k :=
  Finset.card_le_card (divisorsLe_mono_left h)

/-- The map `i ↦ countDivisorsLe i k` is monotone. -/
theorem monotone_countDivisorsLe (k : ℕ) : Monotone (fun i ↦ countDivisorsLe i k) :=
  fun _ _ h ↦ countDivisorsLe_mono_left h

/-- When `k ≤ i`, `countDivisorsLe i k` equals `k.divisors.card`. -/
@[simp]
theorem countDivisorsLe_of_ge {i k : ℕ} (h : k ≤ i) :
    countDivisorsLe i k = k.divisors.card := by rw [countDivisorsLe_def, divisorsLe_of_ge h]

/-- At threshold `k`, `countDivisorsLe k k` equals `k.divisors.card`. -/
theorem countDivisorsLe_self (k : ℕ) :
    countDivisorsLe k k = k.divisors.card := countDivisorsLe_of_ge le_rfl

/-- One-step threshold recursion for `Nat.countDivisorsLe` when `k ≠ 0`. -/
theorem countDivisorsLe_succ_left {k : ℕ} (hk : k ≠ 0) (i : ℕ) :
    countDivisorsLe (i + 1) k = countDivisorsLe i k + if i + 1 ∣ k then 1 else 0 := by
  rw [countDivisorsLe_def, divisorsLe_succ_left hk]
  split_ifs with hdvd
  · have hnotMem : i + 1 ∉ divisorsLe i k := by rw [mem_divisorsLe]; omega
    rw [Finset.card_insert_of_notMem hnotMem, countDivisorsLe_def]
  · rw [add_zero, countDivisorsLe_def]

/-- Benchmark evaluation: `15` has `4` positive divisors `{1, 3, 5, 15}`, of which `3` (`{1, 3, 5}`)
do not exceed `5`. -/
theorem countDivisorsLe_five_fifteen :
    (Nat.divisors 15).card = 4 ∧ countDivisorsLe 5 15 = 3 := by decide

end BoundedDivisors

/-! ### Complementary divisor involution and balanced divisors -/

section ComplementarySymmetryAndBalancedDivisors

private lemma div_div_eq_of_dvd {k d : ℕ} (hd : d ∣ k) (hk : k ≠ 0) : k / (k / d) = d := by
  have hmul : d * (k / d) = k := Nat.mul_div_cancel' hd
  have hpos : 0 < k / d := by
    rcases eq_or_lt_of_le (Nat.zero_le (k / d)) with h0 | hpos
    · exfalso; rw [← h0, mul_zero] at hmul; exact hk hmul.symm
    · exact hpos
  exact Nat.div_eq_of_eq_mul_left hpos hmul.symm

/-- The finset of positive divisors `d` of `k` whose complementary divisor `k / d` is at most `i`
(`divisorsCompLe i 0 = ∅`). -/
@[expose] def divisorsCompLe (i k : ℕ) : Finset ℕ :=
  k.divisors.filter (fun d ↦ k / d ≤ i)

/-- Unfolding identity for `Nat.divisorsCompLe`. -/
theorem divisorsCompLe_def (i k : ℕ) :
    divisorsCompLe i k = k.divisors.filter (fun d ↦ k / d ≤ i) := rfl

@[simp, grind =]
theorem mem_divisorsCompLe {i k d : ℕ} :
    d ∈ divisorsCompLe i k ↔ d ∣ k ∧ k ≠ 0 ∧ k / d ≤ i := by
  rw [divisorsCompLe_def, Finset.mem_filter, Nat.mem_divisors, and_assoc]

/-- Characterization of `Nat.divisorsCompLe` via membership in `k.divisors`. -/
theorem mem_divisorsCompLe_iff_mem_divisors {i k d : ℕ} :
    d ∈ divisorsCompLe i k ↔ d ∈ k.divisors ∧ k / d ≤ i :=
  Finset.mem_filter

/-- Every element of `divisorsCompLe i k` is a divisor of `k`. -/
theorem divisorsCompLe_subset_divisors (i k : ℕ) : divisorsCompLe i k ⊆ k.divisors :=
  Finset.filter_subset _ _

@[simp]
theorem divisorsCompLe_zero_right (i : ℕ) : divisorsCompLe i 0 = ∅ := by simp [divisorsCompLe_def]

@[simp]
theorem divisorsCompLe_zero_left (k : ℕ) : divisorsCompLe 0 k = ∅ := by
  ext d
  simp only [mem_divisorsCompLe, nonpos_iff_eq_zero, Finset.notMem_empty, iff_false, not_and]
  intro hd hk hdiv0
  exact (Nat.div_pos (Nat.le_of_dvd hk.bot_lt hd) (Nat.pos_of_dvd_of_pos hd hk.bot_lt)).ne' hdiv0

/-- The complementary divisor map `d ↦ k / d` sends `divisorsLe i k` onto `divisorsCompLe i k`. -/
theorem image_div_divisorsLe (i k : ℕ) :
    (divisorsLe i k).image (fun d ↦ k / d) = divisorsCompLe i k := by
  ext e
  simp only [Finset.mem_image, mem_divisorsLe, mem_divisorsCompLe]
  exact ⟨fun ⟨d, ⟨hd, hk, hd_le⟩, h⟩ ↦
      h ▸ ⟨Nat.div_dvd_of_dvd hd, hk, (div_div_eq_of_dvd hd hk).le.trans hd_le⟩,
    fun ⟨he, hk, he_le⟩ ↦ ⟨k / e, ⟨Nat.div_dvd_of_dvd he, hk, he_le⟩, div_div_eq_of_dvd he hk⟩⟩

/-- The complementary divisor map `d ↦ k / d` sends `divisorsCompLe i k` onto `divisorsLe i k`. -/
theorem image_div_divisorsCompLe (i k : ℕ) :
    (divisorsCompLe i k).image (fun d ↦ k / d) = divisorsLe i k := by
  ext d
  simp only [Finset.mem_image, mem_divisorsCompLe, mem_divisorsLe]
  exact ⟨fun ⟨e, ⟨he, hk, he_le⟩, h⟩ ↦ h ▸ ⟨Nat.div_dvd_of_dvd he, hk, he_le⟩,
    fun ⟨hd, hk, hd_le⟩ ↦ ⟨k / d,
      ⟨Nat.div_dvd_of_dvd hd, hk, (div_div_eq_of_dvd hd hk).le.trans hd_le⟩,
      div_div_eq_of_dvd hd hk⟩⟩

/-- Complementary divisor symmetry: `(divisorsCompLe i k).card = countDivisorsLe i k` for all
`i, k : ℕ`. -/
theorem card_divisorsCompLe_eq_countDivisorsLe (i k : ℕ) :
    (divisorsCompLe i k).card = countDivisorsLe i k := by
  rw [← image_div_divisorsLe, countDivisorsLe_def]
  refine Finset.card_image_of_injOn fun d₁ hd₁ d₂ hd₂ hEq ↦ ?_
  rw [Finset.mem_coe, mem_divisorsLe] at hd₁ hd₂
  calc d₁ = k / (k / d₁) := (div_div_eq_of_dvd hd₁.1 hd₁.2.1).symm
    _ = k / (k / d₂) := by rw [hEq]
    _ = d₂ := div_div_eq_of_dvd hd₂.1 hd₂.2.1

/-- The finset of balanced positive divisors `d` of `k` satisfying both `i < d` and `i < k / d`
(`divisorsBothGt i 0 = ∅`). -/
@[expose] def divisorsBothGt (i k : ℕ) : Finset ℕ :=
  k.divisors.filter (fun d ↦ i < d ∧ i < k / d)

/-- Unfolding identity for `Nat.divisorsBothGt`. -/
theorem divisorsBothGt_def (i k : ℕ) :
    divisorsBothGt i k = k.divisors.filter (fun d ↦ i < d ∧ i < k / d) := rfl

@[simp, grind =]
theorem mem_divisorsBothGt {i k d : ℕ} :
    d ∈ divisorsBothGt i k ↔ d ∣ k ∧ k ≠ 0 ∧ i < d ∧ i < k / d := by
  rw [divisorsBothGt_def, Finset.mem_filter, Nat.mem_divisors, and_assoc]

/-- Characterization of `Nat.divisorsBothGt` via membership in `k.divisors`. -/
theorem mem_divisorsBothGt_iff_mem_divisors {i k d : ℕ} :
    d ∈ divisorsBothGt i k ↔ d ∈ k.divisors ∧ i < d ∧ i < k / d :=
  Finset.mem_filter

/-- Every element of `divisorsBothGt i k` is a divisor of `k`. -/
theorem divisorsBothGt_subset_divisors (i k : ℕ) : divisorsBothGt i k ⊆ k.divisors :=
  Finset.filter_subset _ _

@[simp]
theorem divisorsBothGt_zero_right (i : ℕ) : divisorsBothGt i 0 = ∅ := by simp [divisorsBothGt_def]

@[simp]
theorem divisorsBothGt_zero_left (k : ℕ) : divisorsBothGt 0 k = k.divisors := by
  ext d
  rw [mem_divisorsBothGt_iff_mem_divisors]
  exact ⟨fun h ↦ h.1, fun hd ↦ ⟨hd, Nat.pos_of_mem_divisors hd,
    Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)⟩⟩

/-- `divisorsBothGt i k` is stable under the complementary divisor involution `d ↦ k / d`. -/
theorem image_div_divisorsBothGt (i k : ℕ) :
    (divisorsBothGt i k).image (fun d ↦ k / d) = divisorsBothGt i k := by
  ext e
  simp only [Finset.mem_image, mem_divisorsBothGt]
  refine ⟨fun ⟨d, ⟨hd, hk, hd_gt, hq_gt⟩, h⟩ ↦ ?_, fun ⟨he, hk, he_gt, hq_gt⟩ ↦ ?_⟩
  · subst h; rw [div_div_eq_of_dvd hd hk]; exact ⟨Nat.div_dvd_of_dvd hd, hk, hq_gt, hd_gt⟩
  · exact ⟨k / e, ⟨Nat.div_dvd_of_dvd he, hk, hq_gt, (div_div_eq_of_dvd he hk).symm ▸ he_gt⟩,
      div_div_eq_of_dvd he hk⟩

/-- When `k < (i + 1) ^ 2`, no divisor `d` of `k` satisfies both `i < d` and `i < k / d`. -/
theorem divisorsBothGt_eq_empty_of_lt_succ_sq {i k : ℕ} (h : k < (i + 1) ^ 2) :
    divisorsBothGt i k = ∅ := by
  ext d
  simp only [mem_divisorsBothGt, Finset.notMem_empty, iff_false, not_and]
  intro hd _ hd_gt hq_gt
  have hmul : d * (k / d) = k := Nat.mul_div_cancel' hd
  have hge : (i + 1) * (i + 1) ≤ d * (k / d) := Nat.mul_le_mul hd_gt hq_gt
  nlinarith

/-- Whenever `k ≤ i ^ 2`, the balanced divisor finset `divisorsBothGt i k` is empty. -/
theorem divisorsBothGt_eq_empty_of_le_sq {i k : ℕ} (h : k ≤ i ^ 2) :
    divisorsBothGt i k = ∅ :=
  divisorsBothGt_eq_empty_of_lt_succ_sq
    (lt_of_le_of_lt h (Nat.pow_lt_pow_left (lt_add_one i) (by decide)))

/-- For every `i, k : ℕ`, `k.divisors` is the union of `divisorsLe i k`, `divisorsCompLe i k`, and
`divisorsBothGt i k`. -/
theorem divisors_eq_union (i k : ℕ) :
    k.divisors = divisorsLe i k ∪ divisorsCompLe i k ∪ divisorsBothGt i k := by
  ext d
  simp only [Finset.mem_union, mem_divisorsLe_iff_mem_divisors,
    mem_divisorsCompLe_iff_mem_divisors, mem_divisorsBothGt_iff_mem_divisors]
  refine ⟨fun hd ↦ ?_, fun h ↦ by rcases h with ((⟨hd, -⟩ | ⟨hd, -⟩) | ⟨hd, -⟩) <;> exact hd⟩
  by_cases h1 : d ≤ i
  · exact Or.inl (Or.inl ⟨hd, h1⟩)
  · by_cases h2 : k / d ≤ i
    · exact Or.inl (Or.inr ⟨hd, h2⟩)
    · exact Or.inr ⟨hd, Nat.lt_of_not_ge h1, Nat.lt_of_not_ge h2⟩

/-- `divisorsLe i k` and `divisorsBothGt i k` are always disjoint. -/
theorem disjoint_divisorsLe_divisorsBothGt (i k : ℕ) :
    Disjoint (divisorsLe i k) (divisorsBothGt i k) :=
  Finset.disjoint_left.mpr fun _ hd1 hd2 ↦
    not_lt_of_ge (mem_divisorsLe.mp hd1).2.2 (mem_divisorsBothGt.mp hd2).2.2.1

/-- `divisorsCompLe i k` and `divisorsBothGt i k` are always disjoint. -/
theorem disjoint_divisorsCompLe_divisorsBothGt (i k : ℕ) :
    Disjoint (divisorsCompLe i k) (divisorsBothGt i k) :=
  Finset.disjoint_left.mpr fun _ hd1 hd2 ↦
    not_lt_of_ge (mem_divisorsCompLe.mp hd1).2.2 (mem_divisorsBothGt.mp hd2).2.2.2

/-- Under the strict threshold bound `i ^ 2 < k`, no divisor of `k` satisfies both `d ≤ i` and
`k / d ≤ i`, so `divisorsLe i k` and `divisorsCompLe i k` are disjoint. -/
theorem disjoint_divisorsLe_divisorsCompLe {i k : ℕ} (h : i ^ 2 < k) :
    Disjoint (divisorsLe i k) (divisorsCompLe i k) := by
  rw [Finset.disjoint_left]
  intro d hd1 hd2
  obtain ⟨hd, -, hd_le⟩ := mem_divisorsLe.mp hd1
  have hq_le := (mem_divisorsCompLe.mp hd2).2.2
  have hmul : d * (k / d) = k := Nat.mul_div_cancel' hd
  have hprod_le : d * (k / d) ≤ i * i := Nat.mul_le_mul hd_le hq_le
  nlinarith

/-- Whenever `i ^ 2 < k`, `k.divisors` decomposes into the pairwise disjoint union of
`divisorsLe i k`, `divisorsCompLe i k`, and `divisorsBothGt i k`. -/
theorem divisors_eq_union_of_sq_lt {i k : ℕ} (h : i ^ 2 < k) :
    k.divisors = divisorsLe i k ∪ divisorsCompLe i k ∪ divisorsBothGt i k ∧
      Disjoint (divisorsLe i k) (divisorsCompLe i k) ∧
      Disjoint (divisorsLe i k) (divisorsBothGt i k) ∧
      Disjoint (divisorsCompLe i k) (divisorsBothGt i k) :=
  ⟨divisors_eq_union i k, disjoint_divisorsLe_divisorsCompLe h,
    disjoint_divisorsLe_divisorsBothGt i k, disjoint_divisorsCompLe_divisorsBothGt i k⟩

/-- Additive divisor-count decomposition for `i ^ 2 < k`:
`k.divisors.card = 2 * countDivisorsLe i k + (divisorsBothGt i k).card`. -/
theorem card_divisors_eq_two_mul_countDivisorsLe_add {i k : ℕ} (h : i ^ 2 < k) :
    k.divisors.card = 2 * countDivisorsLe i k + (divisorsBothGt i k).card := by
  have hdisj12 := disjoint_divisorsLe_divisorsCompLe h
  have hdisj3 : Disjoint (divisorsLe i k ∪ divisorsCompLe i k) (divisorsBothGt i k) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_divisorsLe_divisorsBothGt i k, disjoint_divisorsCompLe_divisorsBothGt i k⟩
  conv_lhs => rw [divisors_eq_union i k]
  rw [Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj12,
    card_divisorsCompLe_eq_countDivisorsLe, ← countDivisorsLe_def, two_mul]

/-- Whenever `i ^ 2 < k`, twice `countDivisorsLe i k` does not exceed `k.divisors.card`. -/
theorem two_mul_countDivisorsLe_le_card_divisors {i k : ℕ} (h : i ^ 2 < k) :
    2 * countDivisorsLe i k ≤ k.divisors.card :=
  (card_divisors_eq_two_mul_countDivisorsLe_add h).symm ▸ Nat.le_add_right _ _

/-- Whenever `i ^ 2 < k`, `(divisorsBothGt i k).card = k.divisors.card - 2 * countDivisorsLe i k`.
-/
theorem card_divisorsBothGt_eq {i k : ℕ} (h : i ^ 2 < k) :
    (divisorsBothGt i k).card = k.divisors.card - 2 * countDivisorsLe i k := by
  have hadd := card_divisors_eq_two_mul_countDivisorsLe_add h; omega

/-- Guarded ring-cast identity for `(divisorsBothGt i k).card` in any ring `R` when `i ^ 2 < k`. -/
theorem card_divisorsBothGt_cast {R : Type*} [Ring R] {i k : ℕ} (h : i ^ 2 < k) :
    ((divisorsBothGt i k).card : R) = (k.divisors.card : R) - 2 * (countDivisorsLe i k : R) := by
  have hadd : ((k.divisors.card : ℕ) : R) =
      ((2 * countDivisorsLe i k + (divisorsBothGt i k).card : ℕ) : R) :=
    congrArg Nat.cast (card_divisors_eq_two_mul_countDivisorsLe_add h)
  push_cast at hadd; rw [eq_sub_iff_add_eq', hadd]

/-- Guarded integer-cast identity for `(divisorsBothGt i k).card` when `i ^ 2 < k`. -/
theorem card_divisorsBothGt_cast_int {i k : ℕ} (h : i ^ 2 < k) :
    ((divisorsBothGt i k).card : ℤ) = (k.divisors.card : ℤ) - 2 * (countDivisorsLe i k : ℤ) :=
  card_divisorsBothGt_cast h

/-- Guarded rational-cast identity for `(divisorsBothGt i k).card` when `i ^ 2 < k`. -/
theorem card_divisorsBothGt_cast_rat {i k : ℕ} (h : i ^ 2 < k) :
    ((divisorsBothGt i k).card : ℚ) = (k.divisors.card : ℚ) - 2 * (countDivisorsLe i k : ℚ) :=
  card_divisorsBothGt_cast h

/-- Explicit evaluations at the boundary case `i = 2, k = 4` (`i ^ 2 = k`), where `2` lies in the
overlap `divisorsLe 2 4 ∩ divisorsCompLe 2 4`. -/
theorem card_divisorsBothGt_two_four :
    (divisorsBothGt 2 4).card = 0 ∧ (Nat.divisors 4).card = 3 ∧ countDivisorsLe 2 4 = 2 := by
  decide

/-- Sharpness of `i ^ 2 < k` in `card_divisorsBothGt_cast_int`: at `i = 2, k = 4` (`i ^ 2 = k`),
`(divisorsBothGt 2 4).card = 0` whereas `4.divisors.card - 2 * countDivisorsLe 2 4 = 3 - 4 = -1`
in `ℤ`. -/
theorem not_card_divisorsBothGt_cast_int_two_four :
    ((divisorsBothGt 2 4).card : ℤ) ≠
      ((Nat.divisors 4).card : ℤ) - 2 * (countDivisorsLe 2 4 : ℤ) := by
  obtain ⟨h1, h2, h3⟩ := card_divisorsBothGt_two_four; rw [h1, h2, h3]; decide

end ComplementarySymmetryAndBalancedDivisors

/-! ### Strictly increasing divisor pairs and squarefree divisor counts -/

section StrictlyIncreasingDivisorPairs

/-- The finset of positive divisors `d` of `n` strictly smaller than `n / d`
(`divisorsLt 0 = ∅`). -/
@[expose] def divisorsLt (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d ↦ d < n / d)

/-- Unfolding identity for `Nat.divisorsLt`. -/
theorem divisorsLt_def (n : ℕ) : divisorsLt n = n.divisors.filter (fun d ↦ d < n / d) := rfl

@[simp, grind =]
theorem mem_divisorsLt {n d : ℕ} : d ∈ divisorsLt n ↔ d ∣ n ∧ n ≠ 0 ∧ d < n / d := by
  rw [divisorsLt_def, Finset.mem_filter, Nat.mem_divisors, and_assoc]

/-- Characterization of `Nat.divisorsLt` via membership in `n.divisors`. -/
theorem mem_divisorsLt_iff_mem_divisors {n d : ℕ} :
    d ∈ divisorsLt n ↔ d ∈ n.divisors ∧ d < n / d :=
  Finset.mem_filter

/-- Quadratic characterization: `d ∈ divisorsLt n` if and only if `d ∣ n` and `d ^ 2 < n`. -/
theorem mem_divisorsLt_iff_sq_lt {n d : ℕ} : d ∈ divisorsLt n ↔ d ∣ n ∧ d ^ 2 < n := by
  rw [mem_divisorsLt]
  refine ⟨fun ⟨hd, _, hlt⟩ ↦ ⟨hd, ?_⟩, fun ⟨hd, _hsq⟩ ↦ ?_⟩
  · have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
    have hpos : 0 < d := by
      rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hpos
      · simp at hlt
      · exact hpos
    have hsq : d * d < d * (n / d) := Nat.mul_lt_mul_of_pos_left hlt hpos
    nlinarith
  · have hn0 : n ≠ 0 := by omega
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
    exact ⟨hd, hn0, by nlinarith⟩

/-- Every element of `divisorsLt n` is a divisor of `n`. -/
theorem divisorsLt_subset_divisors (n : ℕ) : divisorsLt n ⊆ n.divisors :=
  Finset.filter_subset _ _

@[simp]
theorem divisorsLt_zero : divisorsLt 0 = ∅ := by simp [divisorsLt_def]

@[simp]
theorem divisorsLt_one : divisorsLt 1 = ∅ := by
  ext d
  rw [mem_divisorsLt_iff_sq_lt]
  simp only [Nat.dvd_one, Finset.notMem_empty, iff_false, not_and]
  rintro rfl
  decide

/-- When `n` is not a square, `divisorsLt n` coincides with `divisorsLe n.sqrt n`. -/
theorem divisorsLt_eq_divisorsLe_sqrt {n : ℕ} (hnsq : ¬ IsSquare n) :
    divisorsLt n = divisorsLe n.sqrt n := by
  have hn0 : n ≠ 0 := fun h ↦ hnsq (h ▸ ⟨0, rfl⟩)
  ext d
  rw [mem_divisorsLt_iff_sq_lt, mem_divisorsLe]
  refine ⟨fun ⟨hd, _hlt⟩ ↦ ⟨hd, hn0, Nat.le_sqrt.mpr (by nlinarith)⟩,
    fun ⟨hd, _, hle⟩ ↦ ⟨hd, ?_⟩⟩
  have hlt_sq : d * d < n :=
    lt_of_le_of_ne (Nat.le_sqrt.mp hle) (fun heq ↦ hnsq ⟨d, heq.symm⟩)
  nlinarith

/-- Exact divisor-count decomposition for nonzero `n`:
`n.divisors.card = 2 * (divisorsLt n).card + (if IsSquare n then 1 else 0)`. -/
theorem card_divisors_eq_two_mul_card_divisorsLt_add {n : ℕ} (hn0 : n ≠ 0) :
    n.divisors.card = 2 * (divisorsLt n).card + if IsSquare n then 1 else 0 := by
  classical
  let gtSet : Finset ℕ := n.divisors.filter (fun d ↦ n / d < d)
  let eqSet : Finset ℕ := n.divisors.filter (fun d ↦ d = n / d)
  have hunion : n.divisors = divisorsLt n ∪ gtSet ∪ eqSet := by
    ext d
    simp only [Finset.mem_union, mem_divisorsLt_iff_mem_divisors, gtSet, eqSet, Finset.mem_filter]
    refine ⟨fun hd ↦ ?_, fun h ↦ by rcases h with ((⟨hd, -⟩ | ⟨hd, -⟩) | ⟨hd, -⟩) <;> exact hd⟩
    rcases lt_trichotomy d (n / d) with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨hd, hlt⟩)
    · exact Or.inr ⟨hd, heq⟩
    · exact Or.inl (Or.inr ⟨hd, hgt⟩)
  have hdisj12 : Disjoint (divisorsLt n) gtSet :=
    Finset.disjoint_left.mpr fun _ hd1 hd2 ↦
      lt_asymm (mem_divisorsLt_iff_mem_divisors.mp hd1).2 (Finset.mem_filter.mp hd2).2
  have hdisj3 : Disjoint (divisorsLt n ∪ gtSet) eqSet := by
    refine Finset.disjoint_left.mpr fun d hd1 hd2 ↦ ?_
    have heq := (Finset.mem_filter.mp hd2).2
    rcases Finset.mem_union.mp hd1 with h1 | h2
    · exact (mem_divisorsLt_iff_mem_divisors.mp h1).2.ne heq
    · exact (Finset.mem_filter.mp h2).2.ne' heq
  have hgt_card : gtSet.card = (divisorsLt n).card := by
    have himg : (divisorsLt n).image (fun d ↦ n / d) = gtSet := by
      ext e
      simp only [Finset.mem_image, mem_divisorsLt, gtSet, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨fun ⟨d, ⟨hd, _, hlt⟩, h⟩ ↦ ?_, fun ⟨⟨he, _⟩, hgt⟩ ↦ ?_⟩
      · subst h; rw [div_div_eq_of_dvd hd hn0]; exact ⟨⟨Nat.div_dvd_of_dvd hd, hn0⟩, hlt⟩
      · exact ⟨n / e, ⟨Nat.div_dvd_of_dvd he, hn0, (div_div_eq_of_dvd he hn0).symm ▸ hgt⟩,
          div_div_eq_of_dvd he hn0⟩
    rw [← himg]
    refine Finset.card_image_of_injOn fun d₁ hd₁ d₂ hd₂ hEq ↦ ?_
    rw [Finset.mem_coe, mem_divisorsLt] at hd₁ hd₂
    exact (div_div_eq_of_dvd hd₁.1 hn0).symm.trans (hEq ▸ div_div_eq_of_dvd hd₂.1 hn0)
  have heq_card : eqSet.card = if IsSquare n then 1 else 0 := by
    split_ifs with hsq
    · obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := fun h ↦ hn0 (by simp [hr, h])
      have heqSet : eqSet = {r} := by
        ext d
        simp only [eqSet, Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
        refine ⟨fun ⟨⟨hd, _⟩, hdeq⟩ ↦ ?_, fun hdr ↦ ?_⟩
        · have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
          rw [← hdeq, hr] at hmul; nlinarith
        · subst hdr
          exact ⟨⟨⟨d, hr⟩, hn0⟩, by rw [hr, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hr0)]⟩
      rw [heqSet, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro d hd
      have hdf := Finset.mem_filter.mp hd
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdf.1)
      rw [← hdf.2] at hmul; exact hsq ⟨d, hmul.symm⟩
  conv_lhs => rw [hunion]
  rw [Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj12,
    hgt_card, heq_card, two_mul]

/-- When `n` is not a square, complementary pairing partitions `n.divisors` into pairs `{d, n / d}`
with `d < n / d`, so `2 * (divisorsLt n).card = n.divisors.card`. -/
theorem two_mul_card_divisorsLt_eq_card_divisors_of_not_isSquare {n : ℕ} (hnsq : ¬ IsSquare n) :
    2 * (divisorsLt n).card = n.divisors.card := by
  have hn0 : n ≠ 0 := fun h ↦ hnsq (h ▸ ⟨0, rfl⟩)
  rw [card_divisors_eq_two_mul_card_divisorsLt_add hn0, ite_eq_right hnsq, add_zero]

/-- For nonzero non-square `n`, `2 * (divisorsLt n).card = n.divisors.card`. -/
theorem two_mul_card_divisorsLt_eq_card_divisors {n : ℕ} (hn0 : n ≠ 0) (hnsq : ¬ IsSquare n) :
    2 * (divisorsLt n).card = n.divisors.card := by
  rw [card_divisors_eq_two_mul_card_divisorsLt_add hn0, ite_eq_right hnsq, add_zero]

/-- For nonzero `n`, `2 * (divisorsLt n).card = n.divisors.card` holds if and only if `n` is not a
square. -/
theorem two_mul_card_divisorsLt_eq_card_divisors_iff {n : ℕ} (hn0 : n ≠ 0) :
    2 * (divisorsLt n).card = n.divisors.card ↔ ¬ IsSquare n := by
  rw [card_divisors_eq_two_mul_card_divisorsLt_add hn0]
  split_ifs with hsq <;> simp [hsq]

/-- Decomposition of `(divisorsBothGt i k).card` when `i ^ 2 < k` into complementary pairs in
`divisorsLt k` above `i` plus the square indicator of `k`. -/
theorem card_divisorsBothGt_eq_two_mul_add_ite {i k : ℕ} (h : i ^ 2 < k) :
    (divisorsBothGt i k).card =
      2 * ((divisorsLt k).filter (i < ·)).card + if IsSquare k then 1 else 0 := by
  classical
  have hk0 : k ≠ 0 := by omega
  have hpart : divisorsLt k = divisorsLe i k ∪ (divisorsLt k).filter (i < ·) := by
    ext d
    simp only [Finset.mem_union, Finset.mem_filter, mem_divisorsLt_iff_sq_lt, mem_divisorsLe]
    refine ⟨fun ⟨hd, hsq⟩ ↦ ?_, ?_⟩
    · rcases le_or_gt d i with hle | hgt
      · exact Or.inl ⟨hd, hk0, hle⟩
      · exact Or.inr ⟨⟨hd, hsq⟩, hgt⟩
    · rintro (⟨hd, -, hle⟩ | ⟨⟨hd, hsq⟩, -⟩)
      · exact ⟨hd, by nlinarith⟩
      · exact ⟨hd, hsq⟩
  have hdisj : Disjoint (divisorsLe i k) ((divisorsLt k).filter (i < ·)) :=
    Finset.disjoint_left.mpr fun _ hd1 hd2 ↦
      not_lt_of_ge (le_of_mem_divisorsLe hd1) (Finset.mem_filter.mp hd2).2
  have hlt_card : (divisorsLt k).card =
      countDivisorsLe i k + ((divisorsLt k).filter (i < ·)).card := by
    conv_lhs => rw [hpart]
    rw [Finset.card_union_of_disjoint hdisj, countDivisorsLe_def]
  have h1 := card_divisors_eq_two_mul_countDivisorsLe_add h
  have h2 := card_divisors_eq_two_mul_card_divisorsLt_add hk0
  rw [hlt_card] at h2; omega

/-- For `i ^ 2 < k`, `(divisorsBothGt i k).card` is even if and only if `k` is not a square. -/
theorem even_card_divisorsBothGt_iff {i k : ℕ} (h : i ^ 2 < k) :
    Even (divisorsBothGt i k).card ↔ ¬ IsSquare k := by
  rw [card_divisorsBothGt_eq_two_mul_add_ite h]
  split_ifs with hsq <;> simp [hsq, Nat.not_even_bit1]

/-- For `i ^ 2 < k`, `(divisorsBothGt i k).card` is odd if and only if `k` is a square. -/
theorem odd_card_divisorsBothGt_iff {i k : ℕ} (h : i ^ 2 < k) :
    Odd (divisorsBothGt i k).card ↔ IsSquare k := by
  rw [← Nat.not_even_iff_odd, even_card_divisorsBothGt_iff h, not_not]

/-- For any squarefree `n ≠ 1`, `2 * (divisorsLt n).card = n.divisors.card`. -/
theorem two_mul_card_divisorsLt_eq_of_squarefree {n : ℕ} (hn : Squarefree n) (hne1 : n ≠ 1) :
    2 * (divisorsLt n).card = n.divisors.card := by
  refine two_mul_card_divisorsLt_eq_card_divisors hn.ne_zero fun ⟨r, hr⟩ ↦ ?_
  subst hr; have hu := Nat.isUnit_iff.mp (hn r dvd_rfl); subst hu; exact hne1 rfl

/-- A squarefree natural number `n` has `2 ^ n.primeFactors.card` positive divisors. -/
theorem card_divisors_eq_two_pow_card_primeFactors {n : ℕ} (hn : Squarefree n) :
    n.divisors.card = 2 ^ n.primeFactors.card := by
  rw [Nat.card_divisors hn.ne_zero]
  have hprod : ∏ p ∈ n.primeFactors, (n.factorization p + 1) = ∏ _p ∈ n.primeFactors, 2 := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    obtain ⟨hp_prime, hp_dvd, -⟩ := Nat.mem_primeFactors.mp hp
    rw [Nat.factorization_eq_one_of_squarefree hn hp_prime hp_dvd]
  rw [hprod, Finset.prod_const]

/-- For any squarefree `n ≠ 1`, `(divisorsLt n).card = 2 ^ (n.primeFactors.card - 1)`. -/
theorem card_divisorsLt_eq_two_pow_pred {n : ℕ} (hn : Squarefree n) (hne1 : n ≠ 1) :
    (divisorsLt n).card = 2 ^ (n.primeFactors.card - 1) := by
  have hmin : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne1, Nat.minFac_dvd n, hn.ne_zero⟩
  have hcard_pos : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr ⟨n.minFac, hmin⟩
  have hmul := two_mul_card_divisorsLt_eq_of_squarefree hn hne1
  rw [card_divisors_eq_two_pow_card_primeFactors hn] at hmul
  have hpow : 2 ^ n.primeFactors.card = 2 * 2 ^ (n.primeFactors.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hcard_pos, pow_succ']
  omega

/-- Every even squarefree integer `n > 2` has at least two distinct prime factors (`2` and an odd
prime), so `(divisorsLt n).card` is even. -/
theorem even_card_divisorsLt_of_squarefree_of_even {n : ℕ} (hn : Squarefree n)
    (heven : Even n) (h2 : 2 < n) : Even (divisorsLt n).card := by
  have h2_mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp heven, hn.ne_zero⟩
  have hcard_ge_two : 2 ≤ n.primeFactors.card := by
    by_contra hlt
    have hsub : n.primeFactors ⊆ {2} := fun p hp ↦
      Finset.mem_singleton.mpr (Finset.card_le_one.mp (by omega) p hp 2 h2_mem)
    have heq : n.primeFactors = {2} :=
      Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h2_mem)
    have hprod := Nat.prod_primeFactors_of_squarefree hn
    rw [heq, Finset.prod_singleton] at hprod; omega
  rw [card_divisorsLt_eq_two_pow_pred hn (by omega)]
  have hexp : n.primeFactors.card - 1 = (n.primeFactors.card - 2) + 1 := by omega
  rw [hexp, pow_succ']
  exact ⟨2 ^ (n.primeFactors.card - 2), two_mul _⟩

/-- Sharpness of `2 < n` in `even_card_divisorsLt_of_squarefree_of_even`: at `n = 2`,
`divisorsLt 2 = {1}` has odd cardinality `1`. -/
theorem not_even_card_divisorsLt_two : ¬ Even (divisorsLt 2).card := by decide

end StrictlyIncreasingDivisorPairs

/-! ### Difference-of-squares representations -/

section DifferenceOfSquaresFactorizations

/-- The finset of positive integer pairs `(a, b)` with `0 < a < b` and `b ^ 2 = a ^ 2 + n`
(`diffSqPairs 0 = ∅`). -/
@[expose] def diffSqPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 < p.2 ∧ p.2 ^ 2 = p.1 ^ 2 + n)

/-- Unfolding identity for `Nat.diffSqPairs`. -/
theorem diffSqPairs_def (n : ℕ) :
    diffSqPairs n = (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
      (fun p ↦ p.1 < p.2 ∧ p.2 ^ 2 = p.1 ^ 2 + n) := rfl

@[simp]
theorem diffSqPairs_zero : diffSqPairs 0 = ∅ := by simp [diffSqPairs_def]

@[simp, grind =]
theorem mem_diffSqPairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ diffSqPairs n ↔ 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ^ 2 = p.1 ^ 2 + n := by
  rw [diffSqPairs_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha1, _⟩, _⟩, hab, hsq⟩
    exact ⟨ha1, hab, hsq⟩
  · rintro ⟨ha_pos, hab, hsq⟩
    have hd_pos : 1 ≤ p.2 - p.1 := by omega
    have hb_eq : p.2 = p.1 + (p.2 - p.1) := by omega
    have hn_eq : n = 2 * p.1 * (p.2 - p.1) + (p.2 - p.1) ^ 2 := by
      have hsq' : (p.1 + (p.2 - p.1)) ^ 2 = p.1 ^ 2 + n := by rw [← hb_eq, hsq]
      nlinarith
    exact ⟨⟨⟨ha_pos, by nlinarith⟩, ⟨by omega, by nlinarith⟩⟩, hab, hsq⟩

/-- Every pair `(a, b) ∈ diffSqPairs n` satisfies `2 * a + 1 ≤ n`, hence `a ≤ (n - 1) / 2`. -/
theorem fst_le_half_pred_of_mem_diffSqPairs {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ diffSqPairs n) :
    p.1 ≤ (n - 1) / 2 := by
  obtain ⟨_, hab, hsq⟩ := mem_diffSqPairs.mp hp
  have hle : (p.1 + 1) ^ 2 ≤ p.2 ^ 2 := Nat.pow_le_pow_left hab 2
  have h2a : 2 * p.1 + 1 ≤ n := by nlinarith
  omega

/-- Explicit equivalence between positive difference-of-squares pairs `(a, b)` for
`b ^ 2 = a ^ 2 + n` and divisors `d ∈ divisorsLt n` having the same parity as `n / d`, sending
`(a, b) ↦ b - a` with inverse `d ↦ ((n / d - d) / 2, (n / d + d) / 2)`. -/
@[expose] def diffSqPairsEquiv (n : ℕ) :
    {p // p ∈ diffSqPairs n} ≃ {d // d ∈ divisorsLt n ∧ d % 2 = (n / d) % 2} where
  toFun p :=
    ⟨p.val.2 - p.val.1, by
      obtain ⟨ha_pos, hab, hsq⟩ := mem_diffSqPairs.mp p.2
      have hd_pos : 0 < p.val.2 - p.val.1 := by omega
      have hb_eq : p.val.2 = p.val.1 + (p.val.2 - p.val.1) := by omega
      have hmul : (p.val.2 + p.val.1) * (p.val.2 - p.val.1) = n := by
        have _hsq' : (p.val.1 + (p.val.2 - p.val.1)) ^ 2 = p.val.1 ^ 2 + n := by rw [← hb_eq, hsq]
        nlinarith
      have hdvd : p.val.2 - p.val.1 ∣ n := ⟨p.val.2 + p.val.1, by linarith⟩
      have hdiv : n / (p.val.2 - p.val.1) = p.val.2 + p.val.1 :=
        Nat.div_eq_of_eq_mul_left hd_pos hmul.symm
      have hn0 : n ≠ 0 := by nlinarith
      rw [mem_divisorsLt, hdiv]
      exact ⟨⟨hdvd, hn0, by omega⟩, by omega⟩⟩
  invFun d :=
    ⟨((n / d.val - d.val) / 2, (n / d.val + d.val) / 2), by
      obtain ⟨hd_lt, _hpar⟩ := d.2
      obtain ⟨hdvd, _, hlt⟩ := mem_divisorsLt.mp hd_lt
      have hd_pos : 0 < d.val :=
        Nat.pos_of_mem_divisors (mem_divisorsLt_iff_mem_divisors.mp hd_lt).1
      have hmul : d.val * (n / d.val) = n := Nat.mul_div_cancel' hdvd
      rw [mem_diffSqPairs]
      dsimp only
      refine ⟨by omega, by omega, ?_⟩
      set a := (n / d.val - d.val) / 2
      set b := (n / d.val + d.val) / 2
      have hb_eq : b = a + d.val := by omega
      have hsum : b + a = n / d.val := by omega
      have hprod : d.val * (b + a) = n := by rw [hsum, hmul]
      rw [hb_eq]; nlinarith⟩
  left_inv p := by
    obtain ⟨ha_pos, hab, hsq⟩ := mem_diffSqPairs.mp p.2
    have hd_pos : 0 < p.val.2 - p.val.1 := by omega
    have hb_eq : p.val.2 = p.val.1 + (p.val.2 - p.val.1) := by omega
    have hmul : (p.val.2 + p.val.1) * (p.val.2 - p.val.1) = n := by
      have _hsq' : (p.val.1 + (p.val.2 - p.val.1)) ^ 2 = p.val.1 ^ 2 + n := by rw [← hb_eq, hsq]
      nlinarith
    have hdiv : n / (p.val.2 - p.val.1) = p.val.2 + p.val.1 :=
      Nat.div_eq_of_eq_mul_left hd_pos hmul.symm
    apply Subtype.ext; apply Prod.ext <;> dsimp only <;> rw [hdiv] <;> omega
  right_inv d := by
    obtain ⟨hd_lt, _hpar⟩ := d.2
    have hlt := (mem_divisorsLt.mp hd_lt).2.2
    have hd_pos := Nat.pos_of_mem_divisors (mem_divisorsLt_iff_mem_divisors.mp hd_lt).1
    apply Subtype.ext; dsimp only; omega

@[simp]
theorem diffSqPairsEquiv_apply (n : ℕ) (p : {p // p ∈ diffSqPairs n}) :
    (diffSqPairsEquiv n p).val = p.val.2 - p.val.1 := rfl

@[simp]
theorem diffSqPairsEquiv_symm_apply (n : ℕ)
    (d : {d // d ∈ divisorsLt n ∧ d % 2 = (n / d) % 2}) :
    ((diffSqPairsEquiv n).symm d).val = ((n / d.val - d.val) / 2, (n / d.val + d.val) / 2) := rfl

/-- For every `n : ℕ`, `(diffSqPairs n).card` equals the number of divisors `d ∈ divisorsLt n`
having the same parity as `n / d`. -/
theorem card_diffSqPairs (n : ℕ) :
    (diffSqPairs n).card = ((divisorsLt n).filter (fun d ↦ d % 2 = (n / d) % 2)).card := by
  have heq : {d // d ∈ (divisorsLt n).filter (fun d ↦ d % 2 = (n / d) % 2)} ≃
      {d // d ∈ divisorsLt n ∧ d % 2 = (n / d) % 2} :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter
  simpa using Fintype.card_congr ((diffSqPairsEquiv n).trans heq.symm)

/-- First-coordinate equivalence for `0 < n` between `diffSqPairs n` and indices
`i ∈ Finset.Icc 1 ((n - 1) / 2)` for which `i ^ 2 + n` is a square, sending `(a, b) ↦ a` and
`i ↦ (i, (i ^ 2 + n).sqrt)`. -/
@[expose] def diffSqPairsFstEquiv {n : ℕ} (hn : 0 < n) :
    {p // p ∈ diffSqPairs n} ≃
      {i // i ∈ (Finset.Icc 1 ((n - 1) / 2)).filter (fun i ↦ IsSquare (i ^ 2 + n))} where
  toFun p :=
    ⟨p.val.1, by
      obtain ⟨ha_pos, _, hsq⟩ := mem_diffSqPairs.mp p.2
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨ha_pos, fst_le_half_pred_of_mem_diffSqPairs p.2⟩, ⟨p.val.2, by rw [← hsq, sq]⟩⟩⟩
  invFun i :=
    ⟨(i.val, (i.val ^ 2 + n).sqrt), by
      obtain ⟨hi_Icc, r, hr⟩ := Finset.mem_filter.mp i.2
      obtain ⟨hi_pos, _⟩ := Finset.mem_Icc.mp hi_Icc
      have hsqrt_sq : (i.val ^ 2 + n).sqrt ^ 2 = i.val ^ 2 + n := by
        rw [hr, Nat.sqrt_eq r, sq, ← hr]
      exact mem_diffSqPairs.mpr ⟨hi_pos, by nlinarith, hsqrt_sq⟩⟩
  left_inv p := by
    obtain ⟨_, _, hsq⟩ := mem_diffSqPairs.mp p.2
    refine Subtype.ext (Prod.ext rfl ?_)
    dsimp only; rw [← hsq, sq, Nat.sqrt_eq]
  right_inv _ := Subtype.ext rfl

@[simp]
theorem diffSqPairsFstEquiv_apply {n : ℕ} (hn : 0 < n) (p : {p // p ∈ diffSqPairs n}) :
    (diffSqPairsFstEquiv hn p).val = p.val.1 := rfl

@[simp]
theorem diffSqPairsFstEquiv_symm_apply {n : ℕ} (hn : 0 < n)
    (i : {i // i ∈ (Finset.Icc 1 ((n - 1) / 2)).filter (fun i ↦ IsSquare (i ^ 2 + n))}) :
    ((diffSqPairsFstEquiv hn).symm i).val = (i.val, (i.val ^ 2 + n).sqrt) := rfl

/-- For `0 < n`, `(diffSqPairs n).card` counts the indices `1 ≤ i ≤ (n - 1) / 2` such that
`i ^ 2 + n` is a square. -/
theorem card_diffSqPairs_eq_card_filter_isSquare {n : ℕ} (hn : 0 < n) :
    (diffSqPairs n).card =
      ((Finset.Icc 1 ((n - 1) / 2)).filter (fun i ↦ IsSquare (i ^ 2 + n))).card := by
  simpa using Fintype.card_congr (diffSqPairsFstEquiv hn)

/-- Exact shifted-square balanced-divisor summation identity for `0 < n`: summing
`(divisorsBothGt i (i ^ 2 + n)).card` over `1 ≤ i ≤ (n - 1) / 2` yields an even pair contribution
plus `(diffSqPairs n).card`. -/
theorem sum_card_divisorsBothGt_shifted_sq {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ Finset.Icc 1 ((n - 1) / 2), (divisorsBothGt i (i ^ 2 + n)).card) =
      2 * (∑ i ∈ Finset.Icc 1 ((n - 1) / 2), ((divisorsLt (i ^ 2 + n)).filter (i < ·)).card) +
        (diffSqPairs n).card := by
  classical
  have hcongr :
      (∑ i ∈ Finset.Icc 1 ((n - 1) / 2), (divisorsBothGt i (i ^ 2 + n)).card) =
        ∑ i ∈ Finset.Icc 1 ((n - 1) / 2),
          (2 * ((divisorsLt (i ^ 2 + n)).filter (i < ·)).card +
            if IsSquare (i ^ 2 + n) then 1 else 0) :=
    Finset.sum_congr rfl fun i _ ↦ card_divisorsBothGt_eq_two_mul_add_ite (by omega)
  rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id,
    card_diffSqPairs_eq_card_filter_isSquare hn]

/-- No integer congruent to `2` modulo `4` is a difference of two squares, so
`diffSqPairs n = ∅` whenever `n % 4 = 2`. -/
theorem diffSqPairs_eq_empty_of_mod_four_eq_two {n : ℕ} (h : n % 4 = 2) : diffSqPairs n = ∅ := by
  rw [← Finset.card_eq_zero, card_diffSqPairs, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro d hd
  obtain ⟨hd_lt, hpar⟩ := Finset.mem_filter.mp hd
  set q := n / d
  have hmul : d * q = n := Nat.mul_div_cancel' (mem_divisorsLt.mp hd_lt).1
  rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
  · set u := d / 2; set v := q / 2
    have hu : d = 2 * u := by omega
    have hv : q = 2 * v := by omega
    have hn4 : n = 4 * (u * v) := by rw [← hmul, hu, hv]; ring
    omega
  · set u := d / 2; set v := q / 2
    have hu : d = 2 * u + 1 := by omega
    have hv : q = 2 * v + 1 := by omega
    have hn_odd : n = 2 * (u + v + 2 * u * v) + 1 := by rw [← hmul, hu, hv]; ring
    omega

/-- Every even squarefree integer `n` satisfies `n ≡ 2 (mod 4)`, so `(diffSqPairs n).card = 0`. -/
theorem card_diffSqPairs_of_squarefree_of_even {n : ℕ} (hn : Squarefree n) (heven : Even n) :
    (diffSqPairs n).card = 0 := by
  have h2 : 2 ∣ n := even_iff_two_dvd.mp heven
  have hnot4 : ¬ 4 ∣ n := fun h4 ↦ absurd (hn 2 h4) (by decide)
  rw [diffSqPairs_eq_empty_of_mod_four_eq_two (by omega), Finset.card_empty]

/-- For every odd natural number `n`, every divisor `d` of `n` and its cofactor `n / d` are both
odd, so `(diffSqPairs n).card = (divisorsLt n).card`. -/
theorem card_diffSqPairs_of_odd {n : ℕ} (hodd : Odd n) :
    (diffSqPairs n).card = (divisorsLt n).card := by
  rw [card_diffSqPairs]
  congr 1
  refine Finset.filter_eq_self.mpr fun d hd ↦ ?_
  set q := n / d
  have hmul : d * q = n := Nat.mul_div_cancel' (mem_divisorsLt.mp hd).1
  obtain ⟨k, hk⟩ := hodd
  rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
  · set u := d / 2
    have hu : d = 2 * u := by omega
    have hn_even : n = 2 * (u * q) := by rw [← hmul, hu]; ring
    omega
  · rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
    · set v := q / 2
      have hv : q = 2 * v := by omega
      have hn_even : n = 2 * (d * v) := by rw [← hmul, hv]; ring
      omega
    · omega

/-- For every odd squarefree integer `n ≠ 1`,
`(diffSqPairs n).card = 2 ^ (n.primeFactors.card - 1)`. -/
theorem card_diffSqPairs_of_squarefree_of_odd {n : ℕ} (hn : Squarefree n) (hodd : Odd n)
    (hne1 : n ≠ 1) : (diffSqPairs n).card = 2 ^ (n.primeFactors.card - 1) := by
  rw [card_diffSqPairs_of_odd hodd, card_divisorsLt_eq_two_pow_pred hn hne1]

/-- For every squarefree integer `n ≥ 3`, the combined count
`(divisorsLt n).card + (diffSqPairs n).card` is even. -/
theorem even_card_divisorsLt_add_card_diffSqPairs {n : ℕ} (hn : Squarefree n) (hn3 : 3 ≤ n) :
    Even ((divisorsLt n).card + (diffSqPairs n).card) := by
  rcases Nat.even_or_odd n with heven | hodd
  · rw [card_diffSqPairs_of_squarefree_of_even hn heven, add_zero]
    exact even_card_divisorsLt_of_squarefree_of_even hn heven (by omega)
  · rw [card_diffSqPairs_of_odd hodd]; exact ⟨(divisorsLt n).card, rfl⟩

/-- Combined parity corollary for squarefree `n ≥ 3`: the sum of `(divisorsLt n).card` and the
shifted-square balanced-divisor sum `∑_{i=1}^{⌊(n-1)/2⌋} (divisorsBothGt i (i ^ 2 + n)).card` is
even. -/
theorem even_card_divisorsLt_add_sum_card_divisorsBothGt {n : ℕ} (hn : Squarefree n)
    (hn3 : 3 ≤ n) :
    Even ((divisorsLt n).card +
      ∑ i ∈ Finset.Icc 1 ((n - 1) / 2), (divisorsBothGt i (i ^ 2 + n)).card) := by
  rw [sum_card_divisorsBothGt_shifted_sq (by omega)]
  obtain ⟨m, hm⟩ := even_card_divisorsLt_add_card_diffSqPairs hn hn3
  refine ⟨m + ∑ i ∈ Finset.Icc 1 ((n - 1) / 2), ((divisorsLt (i ^ 2 + n)).filter (i < ·)).card, ?_⟩
  omega

/-- Sharpness of `3 ≤ n` in `even_card_divisorsLt_add_card_diffSqPairs`: at the squarefree integer
`n = 2`, `(divisorsLt 2).card + (diffSqPairs 2).card = 1 + 0 = 1` is odd. -/
theorem not_even_card_divisorsLt_add_card_diffSqPairs_two :
    ¬ Even ((divisorsLt 2).card + (diffSqPairs 2).card) := by decide

end DifferenceOfSquaresFactorizations

end PaperLib.Nat
