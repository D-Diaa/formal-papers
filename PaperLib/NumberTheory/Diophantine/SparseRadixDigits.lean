module

public import PaperLib.Data.Nat.Popcount

import PaperLib.NumberTheory.Diophantine.ConsecutivePowers
import PaperLib.NumberTheory.DiophantineApproximation.SchmidtSubspace

/-!
# Sparse Radix Expansions and Perfect Powers with Few Binary Digits

This module develops a theory (under standard Lean axioms) of nonzero digit counts `(Nat.digits b
n).countP (· ≠ 0)` in
radix `b ≥ 2`, establishes canonical sparse radix representations, and proves complete Diophantine
classifications of perfect powers with at most three nonzero binary digits:

1. **Sparse radix representations**: shifting invariance under `b ^ m`, block-splitting additivity
   for `r + b ^ k * q` (`r < b ^ k`), exact cardinality evaluation `s.card` for sparse radix sums,
   and canonical strictly monotone representations when `¬ b ∣ n`.
2. **Two-digit odd perfect powers**: via `Nat.pow_sub_one_eq_two_pow_iff`, `9 = 3 ^ 2 = 1 + 2 ^ 3`
   is the unique odd perfect power with two nonzero binary digits.
3. **Three-digit `d`-th powers (Corvaja–Zannier)**: via Ridout's $S$-smooth denominator theorem
   (`IsAlgebraic.finite_setOf_den_mem_factoredNumbers_abs_sub_le`), for every `d ≥ 2` the `d`-th
   powers with at most `3` nonzero binary digits consist of finitely many dyadic orbits
   `q * 2 ^ (m * d)` together with `(2 ^ a + 2 ^ b) ^ 2` when `d = 2`.

## Main declarations

- `Nat.countP_ne_zero_digits_zero`, `Nat.countP_ne_zero_digits_eq_zero_iff`,
  `Nat.countP_ne_zero_digits_two_eq_popcount`, `Nat.countP_ne_zero_digits_pow_mul`,
  `Nat.countP_ne_zero_digits_mul_pow`, `Nat.countP_ne_zero_digits_mul_base`,
  `Nat.countP_ne_zero_digits_add_mul_pow`, `Nat.countP_ne_zero_digits_mul_pow_eq_one`,
  `Nat.countP_ne_zero_digits_sum_mul_pow`, `Nat.exists_finset_sparse_radix_sum`,
  `Nat.exists_strictMono_sparse_radix_repr_iff`:
  nonzero base-`b` digit count identities and sparse radix representations.
- `Nat.odd_and_perfectPower_and_countP_digits_two_eq_two_iff`:
  `9` is the unique odd perfect power with exactly two nonzero binary digits.
- `Nat.exists_finset_dthPower_le_three_binary_digits`:
  finite-orbit and parametric classification of `d`-th powers (`d ≥ 2`) with at most three nonzero
  binary digits.
-/

public section

namespace Nat

/-! ### 1. Base-`b` Nonzero Digit Count and Sparse Radix Representations -/

/-- Zero has zero nonzero digits in every base `b`. -/
@[grind =]
theorem countP_ne_zero_digits_zero (b : ℕ) : (Nat.digits b 0).countP (· ≠ 0) = 0 := by simp

/-- In any base `b`, the number of nonzero digits of `n` vanishes if and only if `n = 0`. -/
theorem countP_ne_zero_digits_eq_zero_iff {b n : ℕ} :
    (Nat.digits b n).countP (· ≠ 0) = 0 ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hn
  have hnil : Nat.digits b n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hzero := List.countP_eq_zero.mp h _ (List.getLast_mem hnil)
  simp [Nat.getLast_digit_ne_zero b hn] at hzero

private lemma list_countP_ne_zero_eq_sum_of_lt_two :
    ∀ {L : List ℕ}, (∀ d ∈ L, d < 2) → L.countP (· ≠ 0) = L.sum
  | [], _ => by simp
  | d :: L, hL => by
    have hd : d < 2 := hL d List.mem_cons_self
    have ih := list_countP_ne_zero_eq_sum_of_lt_two fun x hx ↦ hL x (List.mem_cons_of_mem d hx)
    interval_cases d
    · rw [List.countP_cons_of_neg (by decide), List.sum_cons, zero_add, ih]
    · rw [List.countP_cons_of_pos (by decide), List.sum_cons, ih, Nat.add_comm]

/-- In base `2`, `(Nat.digits 2 n).countP (· ≠ 0)` coincides with `n.popcount`. -/
theorem countP_ne_zero_digits_two_eq_popcount (n : ℕ) :
    (Nat.digits 2 n).countP (· ≠ 0) = n.popcount := by
  rw [popcount_eq_sum_digits_two]
  exact list_countP_ne_zero_eq_sum_of_lt_two fun d hd ↦ Nat.digits_lt_base one_lt_two hd

/-- Left-multiplying `n` by `b ^ m` (`2 ≤ b`) preserves the number of nonzero base-`b` digits. -/
theorem countP_ne_zero_digits_pow_mul {b m n : ℕ} (hb : 2 ≤ b) :
    (Nat.digits b (b ^ m * n)).countP (· ≠ 0) = (Nat.digits b n).countP (· ≠ 0) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Nat.digits_base_pow_mul hb (Nat.pos_of_ne_zero hn), List.countP_append,
      List.countP_replicate]; simp

/-- Right-multiplying `n` by `b ^ m` (`2 ≤ b`) preserves the number of nonzero base-`b` digits. -/
theorem countP_ne_zero_digits_mul_pow {b n m : ℕ} (hb : 2 ≤ b) :
    (Nat.digits b (n * b ^ m)).countP (· ≠ 0) = (Nat.digits b n).countP (· ≠ 0) := by
  rw [mul_comm, countP_ne_zero_digits_pow_mul hb]

/-- Right-multiplying `n` by `b` (`2 ≤ b`) preserves the number of nonzero base-`b` digits. -/
theorem countP_ne_zero_digits_mul_base {b n : ℕ} (hb : 2 ≤ b) :
    (Nat.digits b (n * b)).countP (· ≠ 0) = (Nat.digits b n).countP (· ≠ 0) := by
  simpa using countP_ne_zero_digits_mul_pow (m := 1) hb

/-- **Block-splitting additivity**: for `2 ≤ b` and `r < b ^ k`, the nonzero base-`b` digit count
of `r + b ^ k * q` equals the sum of the nonzero digit counts of `r` and `q`. -/
theorem countP_ne_zero_digits_add_mul_pow {b r q k : ℕ} (hb : 2 ≤ b) (hr : r < b ^ k) :
    (Nat.digits b (r + b ^ k * q)).countP (· ≠ 0) =
      (Nat.digits b r).countP (· ≠ 0) + (Nat.digits b q).countP (· ≠ 0) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [← Nat.add_sub_of_le ((Nat.digits_length_le_iff hb r).mpr hr),
      ← Nat.digits_append_zeroes_append_digits hb (Nat.pos_of_ne_zero hq),
      List.countP_append, List.countP_append, List.countP_replicate]; simp

/-- A single nonzero base-`b` monomial `c * b ^ m` (`2 ≤ b`, `0 < c < b`) has one nonzero digit. -/
theorem countP_ne_zero_digits_mul_pow_eq_one {b c m : ℕ} (hb : 2 ≤ b)
    (hc_pos : 0 < c) (hc_lt : c < b) :
    (Nat.digits b (c * b ^ m)).countP (· ≠ 0) = 1 := by
  rw [countP_ne_zero_digits_mul_pow hb, Nat.digits_of_lt b c hc_pos.ne' hc_lt]; simp [hc_pos.ne']

private lemma sum_range_sub_one_mul_pow_add_one {b : ℕ} (hb : 1 ≤ b) (M : ℕ) :
    (∑ m ∈ Finset.range M, (b - 1) * b ^ m) + 1 = b ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih, pow_succ',
      show b ^ M + (b - 1) * b ^ M = (1 + (b - 1)) * b ^ M by ring, show 1 + (b - 1) = b by omega]

private lemma sum_mul_pow_lt_pow {b M : ℕ} (hb : 1 ≤ b) {s : Finset ℕ} {c : ℕ → ℕ}
    (hs : ∀ m ∈ s, m < M) (hc : ∀ m ∈ s, c m < b) : ∑ m ∈ s, c m * b ^ m < b ^ M := by
  have hle1 : ∑ m ∈ s, c m * b ^ m ≤ ∑ m ∈ s, (b - 1) * b ^ m :=
    Finset.sum_le_sum fun m hm ↦ Nat.mul_le_mul_right (b ^ m) (by have := hc m hm; omega)
  have hle2 : ∑ m ∈ s, (b - 1) * b ^ m ≤ ∑ m ∈ Finset.range M, (b - 1) * b ^ m :=
    Finset.sum_le_sum_of_subset fun m hm ↦ Finset.mem_range.mpr (hs m hm)
  have hgeom := sum_range_sub_one_mul_pow_add_one hb M; omega

/-- **Sparse radix digit-count theorem**: for `2 ≤ b`, any finite set of exponents `s : Finset ℕ`,
and coefficients `c : ℕ → ℕ` satisfying `0 < c m < b` on `s`, the sum `∑ m ∈ s, c m * b ^ m` has
exactly `s.card` nonzero base-`b` digits. -/
theorem countP_ne_zero_digits_sum_mul_pow {b : ℕ} (hb : 2 ≤ b) (s : Finset ℕ) (c : ℕ → ℕ)
    (hc_pos : ∀ m ∈ s, 0 < c m) (hc_lt : ∀ m ∈ s, c m < b) :
    (Nat.digits b (∑ m ∈ s, c m * b ^ m)).countP (· ≠ 0) = s.card := by
  revert hc_pos hc_lt
  refine Finset.induction_on_max s (fun _ _ ↦ by simp) fun M t hMt ih hc_pos hc_lt ↦ ?_
  have hM_notMem : M ∉ t := fun hM ↦ Nat.lt_irrefl M (hMt M hM)
  have hpos_t : ∀ m ∈ t, 0 < c m := fun m hm ↦ hc_pos m (Finset.mem_insert_of_mem hm)
  have hlt_t : ∀ m ∈ t, c m < b := fun m hm ↦ hc_lt m (Finset.mem_insert_of_mem hm)
  have hsum_lt : ∑ m ∈ t, c m * b ^ m < b ^ M := sum_mul_pow_lt_pow (by omega) hMt hlt_t
  have hsplit : ∑ m ∈ insert M t, c m * b ^ m = (∑ m ∈ t, c m * b ^ m) + b ^ M * c M := by
    rw [Finset.sum_insert hM_notMem, add_comm, mul_comm (c M)]
  have hcM_cnt : (Nat.digits b (c M)).countP (· ≠ 0) = 1 := by
    simpa using countP_ne_zero_digits_mul_pow_eq_one (m := 0) hb
      (hc_pos M (Finset.mem_insert_self M t)) (hc_lt M (Finset.mem_insert_self M t))
  rw [hsplit, countP_ne_zero_digits_add_mul_pow hb hsum_lt, ih hpos_t hlt_t, hcM_cnt,
    Finset.card_insert_of_notMem hM_notMem]

private lemma exists_finset_sparse_radix_sum_aux {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    ∃ (s : Finset ℕ) (c : ℕ → ℕ),
      (∀ m ∈ s, 0 < c m ∧ c m < b) ∧ n = ∑ m ∈ s, c m * b ^ m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨∅, fun _ ↦ 0, by simp, by simp⟩
    · obtain ⟨s', c', hc', hq_eq⟩ := ih (n / b) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hb)
      let s₁ : Finset ℕ := s'.image (· + 1)
      let c₁ : ℕ → ℕ := fun m ↦ if m = 0 then n % b else c' (m - 1)
      have hs₁_sum : ∑ m ∈ s₁, c₁ m * b ^ m = b * (n / b) := by
        rw [hq_eq, Finset.mul_sum, Finset.sum_image (fun _ _ _ _ hxy ↦ by omega)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [c₁, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_succ']; ring
      have hs₁_bounds : ∀ m ∈ s₁, 0 < c₁ m ∧ c₁ m < b := fun m hm ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm; simpa [c₁] using hc' k hk
      have hdiv : n % b + b * (n / b) = n := Nat.mod_add_div n b
      have hr_lt : n % b < b := Nat.mod_lt n (by omega)
      rcases eq_or_ne (n % b) 0 with hr0 | hr_pos
      · exact ⟨s₁, c₁, hs₁_bounds, by omega⟩
      · have h0_notMem : 0 ∉ s₁ := fun h0 ↦ by
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h0; omega
        refine ⟨insert 0 s₁, c₁, fun m hm ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hm with rfl | hm'
          · exact ⟨Nat.pos_of_ne_zero hr_pos, hr_lt⟩
          · exact hs₁_bounds m hm'
        · rw [Finset.sum_insert h0_notMem, hs₁_sum]
          simp only [c₁, ↓reduceIte, pow_zero, mul_one]; exact hdiv.symm

/-- Every natural number `n` admits a sparse base-`b` representation (`2 ≤ b`) over a finite
exponent set `s : Finset ℕ` of cardinality `(Nat.digits b n).countP (· ≠ 0)` with coefficients
satisfying `0 < c m < b` on `s`. -/
theorem exists_finset_sparse_radix_sum {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    ∃ (s : Finset ℕ) (c : ℕ → ℕ),
      s.card = (Nat.digits b n).countP (· ≠ 0) ∧
      (∀ m ∈ s, 0 < c m ∧ c m < b) ∧
      n = ∑ m ∈ s, c m * b ^ m := by
  obtain ⟨s, c, hc, hn⟩ := exists_finset_sparse_radix_sum_aux hb n
  exact ⟨s, c, (hn ▸ countP_ne_zero_digits_sum_mul_pow hb s c (fun m hm ↦ (hc m hm).1)
    (fun m hm ↦ (hc m hm).2)).symm, hc, hn⟩

private lemma dvd_sum_mul_pow_iff_zero_notMem {b : ℕ} {s : Finset ℕ} {c : ℕ → ℕ}
    (hc : ∀ m ∈ s, 0 < c m ∧ c m < b) :
    b ∣ ∑ m ∈ s, c m * b ^ m ↔ 0 ∉ s := by
  by_cases h0 : 0 ∈ s
  · simp only [h0, not_true_eq_false, iff_false]
    rw [← Finset.add_sum_erase s _ h0, pow_zero, mul_one]
    have hdvd_rest : b ∣ ∑ m ∈ s.erase 0, c m * b ^ m :=
      Finset.dvd_sum fun m hm ↦
        dvd_mul_of_dvd_right (dvd_pow_self b (Finset.ne_of_mem_erase hm)) (c m)
    exact fun hdvd ↦ Nat.not_dvd_of_pos_of_lt (hc 0 h0).1 (hc 0 h0).2
      ((Nat.dvd_add_iff_left hdvd_rest).mpr hdvd)
  · simp only [h0, not_false_eq_true, iff_true]
    exact Finset.dvd_sum fun m hm ↦
      dvd_mul_of_dvd_right (dvd_pow_self b fun h ↦ h0 (h ▸ hm)) (c m)

/-- **Canonical sparse radix representation**: for `2 ≤ b` and `1 ≤ k`, a natural number `n` is
not divisible by `b` and has `k` nonzero base-`b` digits if and only if `n` decomposes as
`c₀ + ∑ i : Fin (k - 1), c i * b ^ m i` with `0 < c₀ < b`, `0 < c i < b`, positive exponents
`0 < m i`, and `StrictMono m`. -/
theorem exists_strictMono_sparse_radix_repr_iff {b k n : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) :
    (¬ b ∣ n ∧ (Nat.digits b n).countP (· ≠ 0) = k) ↔
      ∃ (c₀ : ℕ) (c m : Fin (k - 1) → ℕ),
        0 < c₀ ∧ c₀ < b ∧ (∀ i, 0 < c i ∧ c i < b) ∧
        (∀ i, 0 < m i) ∧ StrictMono m ∧
        n = c₀ + ∑ i : Fin (k - 1), c i * b ^ m i := by
  classical
  constructor
  · rintro ⟨hndvd, hcnt⟩
    obtain ⟨s, d, hs_card, hd, hn⟩ := exists_finset_sparse_radix_sum hb n
    have h0 : 0 ∈ s := by
      by_contra h0_not
      exact hndvd (hn ▸ (dvd_sum_mul_pow_iff_zero_notMem hd).mpr h0_not)
    set s' : Finset ℕ := s.erase 0
    have hs'_card : s'.card = k - 1 := by rw [Finset.card_erase_of_mem h0, hs_card, hcnt]
    let e : Fin (k - 1) ≃o s' := s'.orderIsoOfFin hs'_card
    refine ⟨d 0, fun i ↦ d (e i : ℕ), fun i ↦ (e i : ℕ), (hd 0 h0).1, (hd 0 h0).2,
      fun i ↦ hd (e i : ℕ) (Finset.mem_of_mem_erase (e i).2),
      fun i ↦ Nat.pos_of_ne_zero (Finset.ne_of_mem_erase (e i).2),
      fun i j hij ↦ e.strictMono hij, ?_⟩
    rw [hn, ← Finset.add_sum_erase s _ h0, pow_zero, mul_one]
    congr 1
    rw [← Finset.sum_coe_sort s' (fun x ↦ d x * b ^ x),
      ← e.toEquiv.sum_comp (fun x : s' ↦ d (x : ℕ) * b ^ (x : ℕ))]
    rfl
  · rintro ⟨c₀, c, m, hc₀_pos, hc₀_lt, hc, hm_pos, hm_mono, hn⟩
    let s' : Finset ℕ := Finset.univ.image m
    let s : Finset ℕ := insert 0 s'
    have h0_notMem : 0 ∉ s' := fun h0 ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h0; exact (hm_pos i).ne' hi
    let d : ℕ → ℕ := fun x ↦
      if x = 0 then c₀ else if h : ∃ i, m i = x then c h.choose else 0
    have hd_zero : d 0 = c₀ := by simp [d]
    have hd_m : ∀ i, d (m i) = c i := fun i ↦ by
      have hex : ∃ j, m j = m i := ⟨i, rfl⟩
      simp [d, (hm_pos i).ne', hex, hm_mono.injective hex.choose_spec]
    have hd_bounds : ∀ x ∈ s, 0 < d x ∧ d x < b := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simpa [hd_zero] using ⟨hc₀_pos, hc₀_lt⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx'; simpa [hd_m i] using hc i
    have hsum_eq : ∑ x ∈ s, d x * b ^ x = n := by
      rw [Finset.sum_insert h0_notMem, hd_zero, pow_zero, mul_one,
        Finset.sum_image (fun _ _ _ _ hij ↦ hm_mono.injective hij), hn]
      exact congrArg (c₀ + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [hd_m i])
    have hs_card : s.card = k := by
      rw [Finset.card_insert_of_notMem h0_notMem,
        Finset.card_image_of_injective _ hm_mono.injective, Finset.card_univ, Fintype.card_fin]
      omega
    exact ⟨by rw [← hsum_eq, dvd_sum_mul_pow_iff_zero_notMem hd_bounds]; simp [s],
      by rw [← hsum_eq, countP_ne_zero_digits_sum_mul_pow hb s d (fun x hx ↦ (hd_bounds x hx).1)
        (fun x hx ↦ (hd_bounds x hx).2), hs_card]⟩

/-! ### 2. Odd Perfect Powers with Two Binary Digits -/

private lemma eq_one_of_odd_and_countP_digits_two_eq_one {n : ℕ} (hodd : Odd n)
    (hcnt : (Nat.digits 2 n).countP (· ≠ 0) = 1) : n = 1 := by
  have hndvd : ¬ 2 ∣ n := even_iff_two_dvd.not.mp (Nat.not_even_iff_odd.mpr hodd)
  obtain ⟨c₀, _, _, hc₀_pos, hc₀_lt, _, _, _, hn⟩ :=
    (exists_strictMono_sparse_radix_repr_iff (by decide) le_rfl).mp ⟨hndvd, hcnt⟩
  have hc₀ : c₀ = 1 := by omega
  simpa [hc₀] using hn

private lemma exists_of_odd_and_countP_digits_two_eq_two {n : ℕ} (hodd : Odd n)
    (hcnt : (Nat.digits 2 n).countP (· ≠ 0) = 2) : ∃ a : ℕ, 0 < a ∧ n = 1 + 2 ^ a := by
  have hndvd : ¬ 2 ∣ n := even_iff_two_dvd.not.mp (Nat.not_even_iff_odd.mpr hodd)
  obtain ⟨c₀, c, m, hc₀_pos, hc₀_lt, hc, hm_pos, _, hn⟩ :=
    (exists_strictMono_sparse_radix_repr_iff (by decide) (by decide)).mp ⟨hndvd, hcnt⟩
  have hc₀ : c₀ = 1 := by omega
  have hc0 : c 0 = 1 := by have := hc 0; omega
  exact ⟨m 0, hm_pos 0, by simpa [hc₀, hc0] using hn⟩

private lemma exists_of_odd_and_countP_digits_two_eq_three {n : ℕ} (hodd : Odd n)
    (hcnt : (Nat.digits 2 n).countP (· ≠ 0) = 3) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ n = 1 + 2 ^ a + 2 ^ b := by
  have hndvd : ¬ 2 ∣ n := even_iff_two_dvd.not.mp (Nat.not_even_iff_odd.mpr hodd)
  obtain ⟨c₀, c, m, hc₀_pos, hc₀_lt, hc, hm_pos, hm_mono, hn⟩ :=
    (exists_strictMono_sparse_radix_repr_iff (by decide) (by decide)).mp ⟨hndvd, hcnt⟩
  have hc₀ : c₀ = 1 := by omega
  have hc0 : c 0 = 1 := by have := hc 0; omega
  have hc1 : c 1 = 1 := by have := hc 1; omega
  exact ⟨m 0, m 1, hm_pos 0, hm_mono (by decide : (0 : Fin 2) < 1),
    by simpa [Fin.sum_univ_two, hc₀, hc0, hc1, add_assoc] using hn⟩

/-- **Odd perfect powers with two binary digits**: `9 = 3 ^ 2 = 1 + 2 ^ 3` is the unique odd
perfect power whose base-`2` expansion contains exactly two nonzero digits. -/
theorem odd_and_perfectPower_and_countP_digits_two_eq_two_iff {n : ℕ} :
    (Odd n ∧ (∃ y d : ℕ, 2 ≤ d ∧ y ^ d = n) ∧ (Nat.digits 2 n).countP (· ≠ 0) = 2) ↔ n = 9 := by
  refine ⟨?_, fun h ↦ h ▸ ⟨⟨4, rfl⟩, ⟨3, 2, le_rfl, by norm_num⟩, by decide⟩⟩
  rintro ⟨hodd, ⟨y, d, hd, rfl⟩, hcnt⟩
  obtain ⟨a, ha_pos, heq⟩ := exists_of_odd_and_countP_digits_two_eq_two hodd hcnt
  have ha2 : 2 ≤ 2 ^ a := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha_pos
  have hy2 : 2 ≤ y := by
    by_contra! hy1; interval_cases y
    · rw [zero_pow (by omega)] at heq; omega
    · rw [one_pow] at heq; omega
  obtain ⟨rfl, rfl, _⟩ :=
    (Nat.pow_sub_one_eq_two_pow_iff hy2 hd).mp (by omega : y ^ d - 1 = 2 ^ a)
  norm_num

private lemma odd_perfectPower_le_three_digits_cases {q z d : ℕ} (hd : 2 ≤ d) (hodd : Odd q)
    (hz_pow : z ^ d = q) (hcnt : (Nat.digits 2 q).countP (· ≠ 0) ≤ 3) :
    q = 1 ∨ q = 9 ∨ (Odd z ∧ ∃ a b : ℕ, 0 < a ∧ a < b ∧ q = 1 + 2 ^ a + 2 ^ b) := by
  have hcnt_pos : 1 ≤ (Nat.digits 2 q).countP (· ≠ 0) := by
    by_contra! h0
    have hq0 : q = 0 := (countP_ne_zero_digits_eq_zero_iff (b := 2)).mp (by omega)
    rcases hodd with ⟨k, hk⟩; omega
  rcases (show (Nat.digits 2 q).countP (· ≠ 0) = 1 ∨
      (Nat.digits 2 q).countP (· ≠ 0) = 2 ∨
      (Nat.digits 2 q).countP (· ≠ 0) = 3 by omega) with h1 | h2 | h3
  · exact Or.inl (eq_one_of_odd_and_countP_digits_two_eq_one hodd h1)
  · exact Or.inr (Or.inl (odd_and_perfectPower_and_countP_digits_two_eq_two_iff.mp
      ⟨hodd, ⟨z, d, hd, hz_pow⟩, h2⟩))
  · refine Or.inr (Or.inr ⟨?_, exists_of_odd_and_countP_digits_two_eq_three hodd h3⟩)
    by_contra hz_not_odd
    have hz_even : Even z := Nat.not_odd_iff_even.mp hz_not_odd
    exact Nat.not_even_iff_odd.mpr hodd (hz_pow ▸ hz_even.pow_of_ne_zero (by omega))

end Nat

/-! ### 3. Ridout Bounds and Diophantine Helpers for Three-Binary-Digit Powers -/

section ThreeDigitHelpers

private lemma isAlgebraic_of_pow_eq_nat {α : ℝ} {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    (hpow : α ^ d = (m : ℝ)) : IsAlgebraic ℚ α := by
  refine ⟨Polynomial.X ^ d - Polynomial.C (m : ℚ), fun hzero ↦ ?_, by simp [map_sub, map_pow, hpow]⟩
  have hc := congrArg (fun q : Polynomial ℚ ↦ q.coeff d) hzero
  simp [show d ≠ 0 by omega] at hc

private lemma isAlgebraic_sqrt_two : IsAlgebraic ℚ (Real.sqrt 2) :=
  isAlgebraic_of_pow_eq_nat (by decide : 1 ≤ 2) 2 (by norm_num [Real.sq_sqrt])

private lemma rpow_inv_nat_pow {m d : ℕ} (hd : 1 ≤ d) :
    ((m : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ d = (m : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m),
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

private lemma isAlgebraic_rpow_inv_nat (m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    IsAlgebraic ℚ ((m : ℝ) ^ ((1 : ℝ) / (d : ℝ))) :=
  isAlgebraic_of_pow_eq_nat hd m (rpow_inv_nat_pow hd)

private lemma two_pow_mem_factoredNumbers_two (u : ℕ) : 2 ^ u ∈ Nat.factoredNumbers {2} :=
  Nat.mem_factoredNumbers'.mpr fun p hp hdvd ↦
    show p ∈ ({2} : Finset ℕ) from Finset.mem_singleton.mpr
      (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)).resolve_left hp.ne_one)

private lemma rat_den_and_num_of_odd_div_two_pow {x u : ℕ} (hx : Odd x) :
    let q : ℚ := (x : ℚ) / ((2 ^ u : ℕ) : ℚ)
    q.den = 2 ^ u ∧ q.num.natAbs = x := by
  intro q
  have h2u_ne : ((2 ^ u : ℕ) : ℚ) ≠ 0 := by positivity
  have hmulQ : (q.num : ℚ) * ((2 ^ u : ℕ) : ℚ) = (x : ℚ) * (q.den : ℚ) := by
    calc (q.num : ℚ) * ((2 ^ u : ℕ) : ℚ)
        = (q * (q.den : ℚ)) * ((2 ^ u : ℕ) : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = ((x : ℚ) / ((2 ^ u : ℕ) : ℚ) * ((2 ^ u : ℕ) : ℚ)) * (q.den : ℚ) := by simp only [q]; ring
      _ = (x : ℚ) * (q.den : ℚ) := by rw [div_mul_cancel₀ _ h2u_ne]
  have hmulZ : q.num * (2 ^ u : ℤ) = (x : ℤ) * (q.den : ℤ) := by exact_mod_cast hmulQ
  have hmulN : q.num.natAbs * 2 ^ u = x * q.den := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hmulZ
  have hcop_x : Nat.Coprime x (2 ^ u) := (Nat.coprime_two_right.mpr hx).pow_right u
  have hdvd1 : q.den ∣ 2 ^ u :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨x, by rw [hmulN, mul_comm]⟩
  have hdvd2 : 2 ^ u ∣ q.den :=
    hcop_x.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by rw [← hmulN, mul_comm]⟩
  have hden_eq : q.den = 2 ^ u := Nat.dvd_antisymm hdvd1 hdvd2
  exact ⟨hden_eq, Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos u) (hden_eq ▸ hmulN)⟩

private lemma finite_odd_pair_abs_div_two_pow_sub_le {α : ℝ} (hα : IsAlgebraic ℚ α)
    {ε : ℝ} (hε : 0 < ε) :
    {p : ℕ × ℕ | Odd p.1 ∧
      |(p.1 : ℝ) / (2 : ℝ) ^ p.2 - α| ≤ ((2 : ℝ) ^ p.2) ^ (-(1 + ε))}.Finite := by
  let f : ℕ × ℕ → ℚ := fun p ↦ (p.1 : ℚ) / ((2 ^ p.2 : ℕ) : ℚ)
  refine Set.Finite.of_injOn (f := f) ?_ ?_
    (hα.finite_setOf_den_mem_factoredNumbers_abs_sub_le {2} hε)
  · rintro ⟨x, u⟩ ⟨hx, habs⟩
    obtain ⟨hden, _⟩ := rat_den_and_num_of_odd_div_two_pow (u := u) hx
    refine ⟨hden ▸ two_pow_mem_factoredNumbers_two u, ?_⟩
    rwa [show (f (x, u) : ℝ) = (x : ℝ) / (2 : ℝ) ^ u by simp [f],
      show ((f (x, u)).den : ℝ) = (2 : ℝ) ^ u by rw [hden]; simp]
  · rintro ⟨x₁, u₁⟩ ⟨hx₁, _⟩ ⟨x₂, u₂⟩ ⟨hx₂, _⟩ hfeq
    obtain ⟨hden₁, hnum₁⟩ := rat_den_and_num_of_odd_div_two_pow (u := u₁) hx₁
    obtain ⟨hden₂, hnum₂⟩ := rat_den_and_num_of_odd_div_two_pow (u := u₂) hx₂
    exact Prod.ext (hnum₁.symm.trans ((congrArg (Int.natAbs ∘ Rat.num) hfeq).trans hnum₂))
      (Nat.pow_right_injective (by decide : 2 ≤ 2)
        (hden₁.symm.trans ((congrArg Rat.den hfeq).trans hden₂)))

private lemma exists_bound_odd_pair_abs_div_two_pow_sub_le_mul {α : ℝ} (hα : IsAlgebraic ℚ α)
    (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, ∀ x u : ℕ, Odd x →
      |(x : ℝ) / (2 : ℝ) ^ u - α| ≤ C * ((2 : ℝ) ^ u) ^ (-(1 + ε)) →
      x ≤ B ∧ u ≤ B := by
  classical
  set C' : ℝ := max C 1
  have hC'_pos : 0 < C' := zero_lt_one.trans_le (le_max_right C 1)
  obtain ⟨U, hU⟩ := exists_nat_ge (C' ^ (ε / 2)⁻¹)
  obtain ⟨X, hX⟩ := exists_nat_ge ((|α| + C') * (2 : ℝ) ^ U)
  have hfin := finite_odd_pair_abs_div_two_pow_sub_le hα (half_pos hε)
  set B₁ : ℕ := max (hfin.toFinset.sup Prod.fst) (hfin.toFinset.sup Prod.snd)
  refine ⟨max (max X U) B₁, fun x u hx habs ↦ ?_⟩
  have h2u_ge : (1 : ℝ) ≤ (2 : ℝ) ^ u := one_le_pow₀ (by norm_num)
  have h2u_pos : (0 : ℝ) < (2 : ℝ) ^ u := zero_lt_one.trans_le h2u_ge
  have hrpow_nn : 0 ≤ ((2 : ℝ) ^ u) ^ (-(1 + ε)) := Real.rpow_nonneg h2u_pos.le _
  have habs' : |(x : ℝ) / (2 : ℝ) ^ u - α| ≤ C' * ((2 : ℝ) ^ u) ^ (-(1 + ε)) :=
    habs.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hrpow_nn)
  by_cases hu : u < U
  · have hrpow_le1 : ((2 : ℝ) ^ u) ^ (-(1 + ε)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h2u_ge (by linarith)
    have hdiv_le : (x : ℝ) / (2 : ℝ) ^ u ≤ |α| + C' := by
      have htri := abs_sub_abs_le_abs_sub ((x : ℝ) / (2 : ℝ) ^ u) α
      have h1 := habs'.trans (mul_le_of_le_one_right hC'_pos.le hrpow_le1)
      linarith [le_abs_self ((x : ℝ) / (2 : ℝ) ^ u)]
    have hxR : (x : ℝ) ≤ (X : ℝ) :=
      (((div_le_iff₀ h2u_pos).mp hdiv_le).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hu.le) (by positivity))).trans
        hX
    have hx_le : x ≤ X := Nat.cast_le.mp hxR
    omega
  · push Not at hu
    have hU2 : (U : ℝ) ≤ (2 : ℝ) ^ u :=
      by exact_mod_cast hu.trans (Nat.lt_two_pow_self (n := u)).le
    have hC'_le : C' ≤ ((2 : ℝ) ^ u) ^ (ε / 2) := by
      calc C' = (C' ^ (ε / 2)⁻¹) ^ (ε / 2) := by
            rw [← Real.rpow_mul hC'_pos.le, inv_mul_cancel₀ (by positivity), Real.rpow_one]
        _ ≤ ((2 : ℝ) ^ u) ^ (ε / 2) :=
            Real.rpow_le_rpow (by positivity) (hU.trans hU2) (by positivity)
    have hmem : (x, u) ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨hx, (habs'.trans (mul_le_mul_of_nonneg_right hC'_le hrpow_nn)).trans_eq ?_⟩
      rw [← Real.rpow_add h2u_pos]; ring_nf
    have hx_le := Finset.le_sup (f := Prod.fst) hmem
    have hu_le := Finset.le_sup (f := Prod.snd) hmem
    omega

private lemma two_pow_add_one_le_succ (a : ℕ) : (2 : ℝ) ^ a + 1 ≤ (2 : ℝ) ^ (a + 1) := by
  rw [pow_succ']; linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ a from one_le_pow₀ (by norm_num)]

private lemma abs_div_two_pow_sub_le_rpow (x u : ℕ) {α E c ε : ℝ}
    (hdiff : |(x : ℝ) - α * (2 : ℝ) ^ u| ≤ (2 : ℝ) ^ E)
    (hexp : E - (u : ℝ) ≤ c + (-(1 + ε)) * (u : ℝ)) :
    |(x : ℝ) / (2 : ℝ) ^ u - α| ≤ (2 : ℝ) ^ c * ((2 : ℝ) ^ u) ^ (-(1 + ε)) := by
  have h2u_pos : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
  have hdiv : (x : ℝ) / (2 : ℝ) ^ u - α = ((x : ℝ) - α * (2 : ℝ) ^ u) / (2 : ℝ) ^ u := by
    field_simp [h2u_pos.ne']
  rw [hdiv, abs_div, abs_of_pos h2u_pos]
  calc |(x : ℝ) - α * (2 : ℝ) ^ u| / (2 : ℝ) ^ u
      ≤ (2 : ℝ) ^ E / (2 : ℝ) ^ (u : ℝ) := by
        rw [Real.rpow_natCast]; exact div_le_div_of_nonneg_right hdiff h2u_pos.le
    _ = (2 : ℝ) ^ (E - (u : ℝ)) := (Real.rpow_sub (by norm_num : (0 : ℝ) < 2) E u).symm
    _ ≤ (2 : ℝ) ^ (c + (-(1 + ε)) * (u : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = (2 : ℝ) ^ c * ((2 : ℝ) ^ u) ^ (-(1 + ε)) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast 2 u,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (u : ℝ)]

private lemma sq_eq_one_add_two_pow_add_two_pow_lt_four {z a b : ℕ} (hz : Odd z)
    (ha_pos : 0 < a) (ha_lt : a < 4) (hab : a < b) (hsq : z ^ 2 = 1 + 2 ^ a + 2 ^ b) :
    z ^ 2 = 25 := by
  obtain ⟨k, rfl⟩ := hz
  have hmod8 : (2 * k + 1) ^ 2 % 8 = 1 := by
    obtain ⟨m, hm⟩ := Nat.even_mul_succ_self k
    rw [show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring, hm]; omega
  interval_cases a
  · by_cases hb2 : b = 2
    · subst hb2; omega
    · have h8b : 8 ∣ 2 ^ b := by simpa using Nat.pow_dvd_pow 2 (by omega : 3 ≤ b)
      omega
  · have h8b : 8 ∣ 2 ^ b := by simpa using Nat.pow_dvd_pow 2 (by omega : 3 ≤ b)
    omega
  · by_cases hk2 : k ≤ 2
    · interval_cases k
      · exfalso; have := Nat.two_pow_pos b; omega
      · exfalso; have := Nat.two_pow_pos b; omega
      · norm_num
    · exfalso
      have hfact : (2 * k - 2) * (2 * k + 4) = 2 ^ b := by
        zify [show 2 ≤ 2 * k by omega]
        linear_combination (by exact_mod_cast hsq : ((2 * k + 1 : ℤ) ^ 2 = 1 + 8 + 2 ^ b))
      obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨2 * k + 4, hfact.symm⟩
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        ⟨2 * k - 2, by rw [mul_comm, hfact]⟩
      have hi2 : 2 ≤ i := by by_contra! hi1; interval_cases i <;> omega
      have hj2 : 2 ≤ j := by by_contra! hj1; interval_cases j <;> omega
      have h4i : 4 ∣ 2 ^ i := by simpa using Nat.pow_dvd_pow 2 hi2
      have h4j : 4 ∣ 2 ^ j := by simpa using Nat.pow_dvd_pow 2 hj2
      omega

private lemma exists_odd_v_of_sq_eq_one_add_two_pow_add_two_pow {z a b : ℕ} (hz : Odd z)
    (ha : 4 ≤ a) (hab : a < b) (hsq : z ^ 2 = 1 + 2 ^ a + 2 ^ b) :
    ∃ (v : ℕ) (ε : ℤ), Odd v ∧ 1 ≤ v ∧ (ε = 1 ∨ ε = -1) ∧
      (z : ℤ) = (2 : ℤ) ^ (a - 1) * (v : ℤ) + ε ∧
      (2 : ℤ) ^ (a - 2) * (v : ℤ) ^ 2 + ε * (v : ℤ) - 1 = (2 : ℤ) ^ (b - a) := by
  obtain ⟨k, rfl⟩ := hz
  have hk_pos : 1 ≤ k := by
    by_contra! hk0; rw [show k = 0 by omega] at hsq
    have := Nat.two_pow_pos a; have := Nat.two_pow_pos b; omega
  have hpow_a : 2 ^ a = 4 * 2 ^ (a - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (a - 2) = a by omega]
  have hpow_b : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by
    rw [← pow_add, show a + (b - a) = b by omega]
  have hkk : k * (k + 1) = 2 ^ (a - 2) * (2 ^ (b - a) + 1) := by
    have hlhs : 4 * (k * (k + 1)) + 1 = (2 * k + 1) ^ 2 := by ring
    have hrhs : 2 ^ a + 2 ^ b = 4 * (2 ^ (a - 2) * (2 ^ (b - a) + 1)) := by
      rw [hpow_b, hpow_a]; ring
    omega
  have hrhs_odd : Odd (2 ^ (b - a) + 1) :=
    ⟨2 ^ (b - a - 1), by rw [← pow_succ', show b - a - 1 + 1 = b - a by omega]⟩
  have ha1_pow : (2 : ℤ) * (2 : ℤ) ^ (a - 2) = (2 : ℤ) ^ (a - 1) := by
    rw [← pow_succ', show a - 2 + 1 = a - 1 by omega]
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · have hcop := (Nat.coprime_two_left.mpr hk_even.add_one).pow_left (a - 2)
    obtain ⟨v, hv⟩ := hcop.dvd_of_dvd_mul_right ⟨2 ^ (b - a) + 1, hkk⟩
    have hv_pos : 1 ≤ v := by by_contra! hv0; rw [show v = 0 by omega, mul_zero] at hv; omega
    have hv_eq : v * (k + 1) = 2 ^ (b - a) + 1 := Nat.eq_of_mul_eq_mul_left
      (Nat.two_pow_pos (a - 2)) (by rw [← mul_assoc, ← hv, hkk])
    have hkZ : (k : ℤ) = (2 : ℤ) ^ (a - 2) * (v : ℤ) := by exact_mod_cast hv
    have hvZ : (v : ℤ) * ((2 : ℤ) ^ (a - 2) * (v : ℤ) + 1) = (2 : ℤ) ^ (b - a) + 1 := by
      rw [hv] at hv_eq; exact_mod_cast hv_eq
    exact ⟨v, 1, (Nat.odd_mul.mp (hv_eq ▸ hrhs_odd)).1, hv_pos, Or.inl rfl,
      by rw [← ha1_pow]; push_cast; linear_combination 2 * hkZ, by linear_combination hvZ⟩
  · have hcop := (Nat.coprime_two_left.mpr hk_odd).pow_left (a - 2)
    obtain ⟨v, hv⟩ := hcop.dvd_of_dvd_mul_left ⟨2 ^ (b - a) + 1, hkk⟩
    have hv_pos : 1 ≤ v := by by_contra! hv0; rw [show v = 0 by omega, mul_zero] at hv; omega
    have hv_eq : k * v = 2 ^ (b - a) + 1 := Nat.eq_of_mul_eq_mul_left
      (Nat.two_pow_pos (a - 2)) (by rw [mul_left_comm, ← hv, hkk])
    have hkZ : (k : ℤ) + 1 = (2 : ℤ) ^ (a - 2) * (v : ℤ) := by exact_mod_cast hv
    have hvZ : (k : ℤ) * (v : ℤ) = (2 : ℤ) ^ (b - a) + 1 := by exact_mod_cast hv_eq
    exact ⟨v, -1, (Nat.odd_mul.mp (hv_eq ▸ hrhs_odd)).2, hv_pos, Or.inr rfl,
      by rw [← ha1_pow]; push_cast; linear_combination 2 * hkZ,
      by linear_combination hvZ - (v : ℤ) * hkZ⟩

private lemma bound_sq_subcase_large_b {B₁ z a b : ℕ}
    (hB₁ : ∀ x u : ℕ, Odd x →
      |(x : ℝ) / (2 : ℝ) ^ u - Real.sqrt 2| ≤
        (2 : ℝ) ^ (7 / 5 : ℝ) * ((2 : ℝ) ^ u) ^ (-(1 + (1 / 5 : ℝ))) →
      x ≤ B₁ ∧ u ≤ B₁)
    (hz : Odd z) (ha : 4 ≤ a) (h5a : 5 * a ≤ 2 * b) (hsq : z ^ 2 = 1 + 2 ^ a + 2 ^ b) :
    z ≤ B₁ := by
  rcases Nat.even_or_odd b with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exfalso
    have h2a_pos := Nat.two_pow_pos a
    have h2a_lt : 2 ^ a < 2 ^ u := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : a < u)
    have h2uu : 2 ^ (u + u) = (2 ^ u) ^ 2 := by rw [← pow_mul, show u * 2 = u + u by omega]
    have hlow : (2 ^ u) ^ 2 < z ^ 2 := by rw [hsq, h2uu]; omega
    have hhigh : z ^ 2 < (2 ^ u + 1) ^ 2 := by
      rw [hsq, h2uu, show (2 ^ u + 1) ^ 2 = 1 + 2 * 2 ^ u + (2 ^ u) ^ 2 by ring]; omega
    have hz_gt := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hlow
    have hz_lt := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hhigh
    omega
  · refine (hB₁ z u hz ?_).1
    have hsqrt_ge1 : 1 ≤ Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
    have h2u_pos : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
    have hsqR : (z : ℝ) ^ 2 - (Real.sqrt 2 * (2 : ℝ) ^ u) ^ 2 = (2 : ℝ) ^ a + 1 := by
      have hzR : (z : ℝ) ^ 2 = 1 + (2 : ℝ) ^ a + (2 : ℝ) ^ (2 * u + 1) := by exact_mod_cast hsq
      rw [hzR, pow_succ', mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul, mul_comm u 2]; ring
    have hz_gt : Real.sqrt 2 * (2 : ℝ) ^ u < (z : ℝ) := by
      by_contra! hle
      have := pow_le_pow_left₀ (Nat.cast_nonneg z) hle 2
      linarith [show (0 : ℝ) < (2 : ℝ) ^ a by positivity]
    have hdenom_ge : (2 : ℝ) ^ u ≤ (z : ℝ) + Real.sqrt 2 * (2 : ℝ) ^ u := by
      have := Nat.cast_nonneg (α := ℝ) z; nlinarith
    have hdiff : |(z : ℝ) - Real.sqrt 2 * (2 : ℝ) ^ u| ≤ (2 : ℝ) ^ ((a : ℝ) + 1 - (u : ℝ)) := by
      rw [abs_of_pos (by linarith)]
      have h1 : (z : ℝ) - Real.sqrt 2 * (2 : ℝ) ^ u ≤ (2 : ℝ) ^ (a + 1) / (2 : ℝ) ^ u := by
        rw [le_div_iff₀ h2u_pos]; have := two_pow_add_one_le_succ a; nlinarith
      refine h1.trans_eq ?_
      rw [← Real.rpow_natCast 2 (a + 1), ← Real.rpow_natCast 2 u,
        ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      push_cast; rfl
    refine abs_div_two_pow_sub_le_rpow z u hdiff ?_
    have h5aR : 5 * (a : ℝ) ≤ 4 * (u : ℝ) + 2 := by exact_mod_cast (show 5 * a ≤ 4 * u + 2 by omega)
    linarith

private lemma bound_sq_subcase_small_b {B₂ v a b : ℕ} {ε : ℤ}
    (hB₂ : ∀ x s : ℕ, Odd x →
      |(x : ℝ) / (2 : ℝ) ^ s - Real.sqrt 2| ≤
        (16 : ℝ) * ((2 : ℝ) ^ s) ^ (-(1 + (4 : ℝ))) →
      x ≤ B₂ ∧ s ≤ B₂)
    (hv_odd : Odd v) (hv3 : 3 ≤ v) (hε : ε = 1 ∨ ε = -1) (ha : 4 ≤ a)
    (h2b : 2 * b < 5 * a)
    (heq : (2 : ℤ) ^ (a - 2) * (v : ℤ) ^ 2 + ε * (v : ℤ) - 1 = (2 : ℤ) ^ (b - a)) :
    a ≤ B₂ + 3 ∧ b ≤ 2 * (B₂ + 3) + 2 * B₂ := by
  have h2a2_ge4 : (4 : ℤ) ≤ (2 : ℤ) ^ (a - 2) := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ a - 2))
  have hpow_gt : 2 ^ (a - 1) < 2 ^ (b - a) := by
    have hZ : (2 : ℤ) ^ (a - 1) < (2 : ℤ) ^ (b - a) := by
      have ha1 : (2 : ℤ) ^ (a - 1) = 2 * (2 : ℤ) ^ (a - 2) := by
        rw [← pow_succ', show a - 2 + 1 = a - 1 by omega]
      have hvZ : (3 : ℤ) ≤ (v : ℤ) := by exact_mod_cast hv3
      have hprod_nn : 0 ≤ ((2 : ℤ) ^ (a - 2) - 4) * ((v : ℤ) ^ 2 - 2) :=
        mul_nonneg (by linarith) (by nlinarith)
      have hid : (2 : ℤ) ^ (a - 2) * (v : ℤ) ^ 2 -
          (2 * (2 : ℤ) ^ (a - 2) + 4 * ((v : ℤ) ^ 2 - 2)) =
          ((2 : ℤ) ^ (a - 2) - 4) * ((v : ℤ) ^ 2 - 2) := by ring
      rcases hε with rfl | rfl <;> nlinarith
    exact_mod_cast hZ
  have h2a_le_b : 2 * a ≤ b := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_gt; omega
  set m : ℕ := b + 2 - 2 * a
  have hm_ge2 : 2 ≤ m := by omega
  have hba_eq : b - a = (a - 2) + m := by omega
  have hrel : (2 : ℤ) ^ (a - 2) * ((v : ℤ) ^ 2 - (2 : ℤ) ^ m) = 1 - ε * (v : ℤ) := by
    have heq' := heq; rw [hba_eq, pow_add] at heq'; linear_combination heq'
  rcases Nat.even_or_odd m with ⟨s, hm_even⟩ | ⟨s, hm_odd⟩
  · exfalso
    have hs_pos : 1 ≤ s := by omega
    have hv_ne : v ≠ 2 ^ s := by
      rintro rfl; obtain ⟨k, hk⟩ := hv_odd
      have hdvd : 2 ∣ 2 ^ s := dvd_pow_self 2 (by omega)
      omega
    have hdiff_ge1 : (1 : ℤ) ≤ |(v : ℤ) - (2 : ℤ) ^ s| :=
      Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hv_ne))
    have h2s_ge2 : (2 : ℤ) ≤ (2 : ℤ) ^ s :=
      by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hs_pos)
    have hsq_m : (2 : ℤ) ^ m = ((2 : ℤ) ^ s) ^ 2 := by rw [hm_even, ← two_mul, pow_mul']
    have hprod1 : (v : ℤ) + 2 ≤ |(v : ℤ) - (2 : ℤ) ^ s| * ((v : ℤ) + (2 : ℤ) ^ s) := by
      calc (v : ℤ) + 2 ≤ 1 * ((v : ℤ) + (2 : ℤ) ^ s) := by linarith
        _ ≤ |(v : ℤ) - (2 : ℤ) ^ s| * ((v : ℤ) + (2 : ℤ) ^ s) :=
            mul_le_mul_of_nonneg_right hdiff_ge1 (by positivity)
    have hlhs_ge : (4 : ℤ) * ((v : ℤ) + 2) ≤
        |(2 : ℤ) ^ (a - 2) * ((v : ℤ) ^ 2 - (2 : ℤ) ^ m)| := by
      rw [hsq_m, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ (a - 2)),
        show (v : ℤ) ^ 2 - ((2 : ℤ) ^ s) ^ 2 = ((v : ℤ) - (2 : ℤ) ^ s) * ((v : ℤ) + (2 : ℤ) ^ s)
          by ring,
        abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (v : ℤ) + (2 : ℤ) ^ s)]
      exact mul_le_mul h2a2_ge4 hprod1 (by positivity) (by positivity)
    have hrhs_le : |1 - ε * (v : ℤ)| ≤ (v : ℤ) + 1 := by
      rcases hε with rfl | rfl
      · rw [one_mul, abs_sub_comm, abs_of_nonneg (by omega)]; omega
      · simp only [neg_one_mul, sub_neg_eq_add]; rw [abs_of_nonneg (by omega)]; omega
    rw [hrel] at hlhs_ge; linarith
  · have hvs : v ≤ B₂ ∧ s ≤ B₂ := by
      refine hB₂ v s hv_odd ?_
      have h2a2_pos : (0 : ℝ) < (2 : ℝ) ^ (a - 2) := by positivity
      have hsq_m : (2 : ℤ) ^ m = 2 * ((2 : ℤ) ^ s) ^ 2 := by rw [hm_odd, pow_succ', pow_mul']
      have hrelR : (2 : ℝ) ^ (a - 2) * ((v : ℝ) ^ 2 - 2 * ((2 : ℝ) ^ s) ^ 2) =
          1 - (ε : ℝ) * (v : ℝ) := by rw [hsq_m] at hrel; exact_mod_cast hrel
      have hrhs_abs : |1 - (ε : ℝ) * (v : ℝ)| ≤ 2 * ((v : ℝ) + Real.sqrt 2 * (2 : ℝ) ^ s) := by
        have hvR : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv3
        have h2s_nn : 0 ≤ Real.sqrt 2 * (2 : ℝ) ^ s := by positivity
        rcases hε with rfl | rfl
        · simp only [Int.cast_one, one_mul]
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        · simp only [Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add]
          rw [abs_of_nonneg (by linarith)]; linarith
      have hprod_abs : (2 : ℝ) ^ (a - 2) *
          (|(v : ℝ) - Real.sqrt 2 * (2 : ℝ) ^ s| * ((v : ℝ) + Real.sqrt 2 * (2 : ℝ) ^ s)) =
          |1 - (ε : ℝ) * (v : ℝ)| := by
        have hdiff_sq : (v : ℝ) ^ 2 - 2 * ((2 : ℝ) ^ s) ^ 2 =
            ((v : ℝ) - Real.sqrt 2 * (2 : ℝ) ^ s) * ((v : ℝ) + Real.sqrt 2 * (2 : ℝ) ^ s) := by
          symm
          calc ((v : ℝ) - Real.sqrt 2 * (2 : ℝ) ^ s) * ((v : ℝ) + Real.sqrt 2 * (2 : ℝ) ^ s)
              = (v : ℝ) ^ 2 - Real.sqrt 2 ^ 2 * ((2 : ℝ) ^ s) ^ 2 := by ring
            _ = (v : ℝ) ^ 2 - 2 * ((2 : ℝ) ^ s) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
        have := congrArg abs hrelR
        rwa [abs_mul, abs_of_pos h2a2_pos, hdiff_sq, abs_mul,
          abs_of_pos (by positivity : 0 < (v : ℝ) + Real.sqrt 2 * (2 : ℝ) ^ s)] at this
      have hdiff : |(v : ℝ) - Real.sqrt 2 * (2 : ℝ) ^ s| ≤
          (2 : ℝ) ^ (1 - ((a - 2 : ℕ) : ℝ)) := by
        have hv_sub_le : |(v : ℝ) - Real.sqrt 2 * (2 : ℝ) ^ s| ≤ 2 / (2 : ℝ) ^ (a - 2) := by
          rw [le_div_iff₀ h2a2_pos]
          exact le_of_mul_le_mul_right (by linarith)
            (by positivity : 0 < (v : ℝ) + Real.sqrt 2 * (2 : ℝ) ^ s)
        exact hv_sub_le.trans_eq
          (by rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_natCast])
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num]
      refine abs_div_two_pow_sub_le_rpow v s hdiff ?_
      have h4sR : 4 * (s : ℝ) ≤ ((a - 2 : ℕ) : ℝ) + 3 :=
        by exact_mod_cast (show 4 * s ≤ (a - 2) + 3 by omega)
      linarith
    have hrhs_ne : 1 - ε * (v : ℤ) ≠ 0 := by rcases hε with rfl | rfl <;> omega
    have hfactor_ne : (v : ℤ) ^ 2 - (2 : ℤ) ^ m ≠ 0 := fun h0 ↦
      hrhs_ne (by rw [← hrel, h0, mul_zero])
    have h2a2_le : 2 ^ (a - 2) ≤ v + 1 := by
      have habs_eq : 2 ^ (a - 2) * ((v : ℤ) ^ 2 - (2 : ℤ) ^ m).natAbs =
          (1 - ε * (v : ℤ)).natAbs := by
        simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hrel
      have hfac_pos : 1 ≤ ((v : ℤ) ^ 2 - (2 : ℤ) ^ m).natAbs :=
        Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hfactor_ne)
      have hrhs_natAbs : (1 - ε * (v : ℤ)).natAbs ≤ v + 1 := by rcases hε with rfl | rfl <;> omega
      have hle := Nat.mul_le_mul_left (2 ^ (a - 2)) hfac_pos
      rw [habs_eq, mul_one] at hle; omega
    have ha2_lt : a - 2 < 2 ^ (a - 2) := Nat.lt_two_pow_self
    exact ⟨by omega, by omega⟩

private lemma exists_bound_odd_sq_le_three_digits :
    ∃ B : ℕ, ∀ q : ℕ,
      Odd q → (∃ z : ℕ, z ^ 2 = q) → (Nat.digits 2 q).countP (· ≠ 0) ≤ 3 →
      (¬ ∃ m : ℕ, q = (2 ^ m + 1) ^ 2) → q ≤ B := by
  obtain ⟨B₁, hB₁⟩ := exists_bound_odd_pair_abs_div_two_pow_sub_le_mul isAlgebraic_sqrt_two
    ((2 : ℝ) ^ (7 / 5 : ℝ)) (ε := 1 / 5) (by norm_num)
  obtain ⟨B₂, hB₂⟩ := exists_bound_odd_pair_abs_div_two_pow_sub_le_mul isAlgebraic_sqrt_two
    (16 : ℝ) (ε := 4) (by norm_num)
  set A_max : ℕ := B₂ + 3
  set B_max : ℕ := 2 * A_max + 2 * B₂
  refine ⟨max 49 (max (B₁ ^ 2) (1 + 2 ^ A_max + 2 ^ B_max)),
    fun q hodd ⟨z, hz_sq⟩ hcnt hnot_param ↦ ?_⟩
  rcases Nat.odd_perfectPower_le_three_digits_cases le_rfl hodd hz_sq hcnt with
    rfl | rfl | ⟨hz_odd, a, b, ha_pos, hab, hq_eq⟩
  · omega
  · omega
  · have hsq : z ^ 2 = 1 + 2 ^ a + 2 ^ b := hz_sq.trans hq_eq
    by_cases ha4 : a < 4
    · have h25 := sq_eq_one_add_two_pow_add_two_pow_lt_four hz_odd ha_pos ha4 hab hsq; omega
    · push Not at ha4
      obtain ⟨v, ε, hv_odd, _, hε, hz_v, heq_v⟩ :=
        exists_odd_v_of_sq_eq_one_add_two_pow_add_two_pow hz_odd ha4 hab hsq
      by_cases hv1 : v = 1
      · subst hv1
        rcases hε with rfl | rfl
        · exfalso
          have hzZ : ((z : ℕ) : ℤ) = ((2 ^ (a - 1) + 1 : ℕ) : ℤ) := by
            push_cast; linear_combination hz_v
          exact hnot_param ⟨a - 1, by rw [← hz_sq, Int.ofNat.inj hzZ]⟩
        · have hpowZ : ((2 ^ (a - 2) : ℕ) : ℤ) = ((2 ^ (b - a) + 2 : ℕ) : ℤ) := by
            push_cast; linear_combination heq_v
          have hpowN : 2 ^ (a - 2) = 2 ^ (b - a) + 2 := Int.ofNat.inj hpowZ
          have h4a := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ a - 2)
          have hba1 : b - a = 1 := by
            by_contra hne1
            rcases eq_or_ne (b - a) 0 with h0 | h0
            · rw [h0] at hpowN; omega
            · have h4l : 4 ∣ 2 ^ (a - 2) := by simpa using Nat.pow_dvd_pow 2 (by omega : 2 ≤ a - 2)
              have h4r : 4 ∣ 2 ^ (b - a) := by simpa using Nat.pow_dvd_pow 2 (by omega : 2 ≤ b - a)
              omega
          have ha_le4 : a ≤ 4 := by
            by_contra! ha5
            have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ a - 2)
            rw [hba1] at hpowN; omega
          rw [hq_eq, show a = 4 by omega, show b = 5 by omega]; omega
      · have hv3 : 3 ≤ v := by rcases hv_odd with ⟨r, rfl⟩; omega
        by_cases h5a : 5 * a ≤ 2 * b
        · have hz_le : z ≤ B₁ := bound_sq_subcase_large_b hB₁ hz_odd ha4 h5a hsq
          exact (hz_sq ▸ Nat.pow_le_pow_left hz_le 2).trans ((le_max_left _ _).trans
            (le_max_right _ _))
        · push Not at h5a
          obtain ⟨ha_le, hb_le⟩ := bound_sq_subcase_small_b hB₂ hv_odd hv3 hε ha4 h5a heq_v
          have h2a : 2 ^ a ≤ 2 ^ A_max := Nat.pow_le_pow_right (by decide : 0 < 2) ha_le
          have h2b : 2 ^ b ≤ 2 ^ B_max := Nat.pow_le_pow_right (by decide : 0 < 2) hb_le
          exact (show q ≤ 1 + 2 ^ A_max + 2 ^ B_max by omega).trans
            ((le_max_right _ _).trans (le_max_right _ _))

private lemma add_one_pow_ge_pow_add_one (x : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    x ^ k + 1 ≤ (x + 1) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    calc x ^ (k + 1) + 1 = x ^ k * x + 1 := by rw [pow_succ]
      _ ≤ x ^ k * x + x ^ k + x + 1 := by omega
      _ = (x ^ k + 1) * (x + 1) := by ring
      _ ≤ (x + 1) ^ k * (x + 1) := Nat.mul_le_mul_right (x + 1) ih
      _ = (x + 1) ^ (k + 1) := by rw [pow_succ]

private lemma geom_sum_mul_sub_one (z d : ℕ) (hz : 1 ≤ z) :
    (z - 1) * ∑ j ∈ Finset.range d, z ^ j = z ^ d - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
    zify [hz, Nat.one_le_pow d z hz, show 1 ≤ z * z ^ d by nlinarith [Nat.one_le_pow d z hz]]
    ring

private lemma sub_mul_pow_le_pow_sub_pow {x w : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hw : 0 ≤ w) (hwx : w ≤ x) :
    (x - w) * w ^ (d - 1) ≤ x ^ d - w ^ d := by
  have hd_eq : d = (d - 1) + 1 := by omega
  have hpow : w ^ (d - 1) ≤ x ^ (d - 1) := pow_le_pow_left₀ hw hwx (d - 1)
  have hid : x ^ d - w ^ d =
      x ^ (d - 1) * (x - w) + (x ^ (d - 1) - w ^ (d - 1)) * w := by
    nth_rw 1 [hd_eq]; nth_rw 2 [hd_eq]; rw [pow_succ, pow_succ]; ring
  rw [hid]; nlinarith

private lemma three_mul_le_of_odd_pow_eq {d z a b : ℕ} (hd3 : 3 ≤ d) (hd_odd : Odd d)
    (hz_odd : Odd z) (ha_pos : 0 < a) (hab : a < b) (heq : z ^ d = 1 + 2 ^ a + 2 ^ b) :
    3 * a ≤ b := by
  have hz3 : 3 ≤ z := by
    rcases hz_odd with ⟨k, rfl⟩
    rcases eq_or_ne k 0 with rfl | _
    · exfalso; simp at heq; have := Nat.two_pow_pos a; have := Nat.two_pow_pos b; omega
    · omega
  let S : ℕ := ∑ j ∈ Finset.range d, z ^ j
  have hS_odd : Odd S := by
    rw [Nat.odd_iff, Finset.sum_nat_mod,
      Finset.sum_congr rfl fun j _ ↦ Nat.odd_iff.mp hz_odd.pow,
      Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, ← Nat.odd_iff]
    exact hd_odd
  have hcop : Nat.Coprime (2 ^ a) S := (Nat.coprime_two_left.mpr hS_odd).pow_left a
  have hprod : (z - 1) * S = 2 ^ a * (2 ^ (b - a) + 1) := by
    rw [geom_sum_mul_sub_one z d (by omega), heq, Nat.add_assoc 1, Nat.add_sub_cancel_left,
      show 2 ^ b = 2 ^ a * 2 ^ (b - a) by rw [← pow_add, show a + (b - a) = b by omega]]
    ring
  have hdvd : 2 ^ a ∣ z - 1 := hcop.dvd_of_dvd_mul_right ⟨2 ^ (b - a) + 1, hprod⟩
  have hz_ge : 2 ^ a + 1 ≤ z := by have := Nat.le_of_dvd (by omega) hdvd; omega
  have hpow_lt : 2 ^ (3 * a) < 2 ^ (b + 1) := by
    have h2b1 : 2 ≤ 2 ^ (b - 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ b - 1)
    have h2ab := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : a ≤ b - 1)
    have hsum_lt : 1 + 2 ^ a + 2 ^ b < 2 ^ (b + 1) := by
      have : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ', show b - 1 + 1 = b by omega]
      rw [pow_succ']; omega
    calc 2 ^ (3 * a) = (2 ^ a) ^ 3 := by rw [mul_comm 3 a, pow_mul]
      _ < (2 ^ a + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by decide : 3 ≠ 0)
      _ ≤ (2 ^ a + 1) ^ d := Nat.pow_le_pow_right (by omega) hd3
      _ ≤ z ^ d := Nat.pow_le_pow_left hz_ge d
      _ = 1 + 2 ^ a + 2 ^ b := heq
      _ < 2 ^ (b + 1) := hsum_lt
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt; omega

private lemma exists_bound_odd_pow_le_three_digits_of_odd {d : ℕ} (hd3 : 3 ≤ d) (hd_odd : Odd d) :
    ∃ B : ℕ, ∀ q : ℕ,
      Odd q → (∃ z : ℕ, z ^ d = q) → (Nat.digits 2 q).countP (· ≠ 0) ≤ 3 → q ≤ B := by
  classical
  let α : ℕ → ℝ := fun r ↦ ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  let C : ℝ := (2 : ℝ) ^ ((d : ℝ) / 3 + 1)
  have hex_r : ∀ r : ℕ, ∃ Br : ℕ, ∀ x u : ℕ, Odd x →
      |(x : ℝ) / (2 : ℝ) ^ u - α r| ≤ C * ((2 : ℝ) ^ u) ^ (-(1 + (1 : ℝ))) →
      x ≤ Br ∧ u ≤ Br := fun r ↦
    exists_bound_odd_pair_abs_div_two_pow_sub_le_mul
      (isAlgebraic_rpow_inv_nat (2 ^ r) (by omega)) C (by norm_num)
  choose Br hBr using hex_r
  set Z_max : ℕ := (Finset.Ico 1 d).sup Br
  refine ⟨max 9 (Z_max ^ d), fun q hodd ⟨z, hz_pow⟩ hcnt ↦ ?_⟩
  rcases Nat.odd_perfectPower_le_three_digits_cases (by omega) hodd hz_pow hcnt with
    rfl | rfl | ⟨hz_odd, a, b, ha_pos, hab, hq_eq⟩
  · omega
  · omega
  · have heq : z ^ d = 1 + 2 ^ a + 2 ^ b := hz_pow.trans hq_eq
    have h3a : 3 * a ≤ b := three_mul_le_of_odd_pow_eq hd3 hd_odd hz_odd ha_pos hab heq
    set u : ℕ := b / d; set r : ℕ := b % d
    have hb_div : d * u + r = b := Nat.div_add_mod b d
    have hr_lt : r < d := Nat.mod_lt b (by omega)
    rcases eq_or_ne r 0 with hr0 | hr_pos
    · exfalso; rw [hr0, add_zero] at hb_div
      have ha_le : a ≤ (d - 1) * u := by
        have hd_ineq := Nat.mul_le_mul_right u (by omega : d ≤ 3 * (d - 1))
        rw [mul_assoc] at hd_ineq; omega
      have h2a_le : 2 ^ a ≤ (2 ^ u) ^ (d - 1) := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (ha_le.trans_eq (mul_comm _ _))
      have h2b_eq : 2 ^ b = (2 ^ u) ^ d := by rw [← hb_div, mul_comm d u, pow_mul]
      have hlow : (2 ^ u) ^ d < z ^ d := by have := Nat.two_pow_pos a; rw [heq, h2b_eq]; omega
      have hhigh : z ^ d < (2 ^ u + 1) ^ d := by
        have hstep := add_one_pow_ge_pow_add_one (2 ^ u) (k := d - 1) (by omega)
        have hpow_d : (2 ^ u + 1) ^ d = (2 ^ u + 1) ^ (d - 1) * (2 ^ u + 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
        have hpow_u : (2 ^ u) ^ d = (2 ^ u) ^ (d - 1) * 2 ^ u := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
        have hprod := Nat.mul_le_mul_right (2 ^ u + 1) hstep
        rw [heq, h2b_eq]; nlinarith [Nat.one_le_two_pow (n := u)]
      have hz_gt := (Nat.pow_lt_pow_iff_left (by omega : d ≠ 0)).mp hlow
      have hz_lt := (Nat.pow_lt_pow_iff_left (by omega : d ≠ 0)).mp hhigh
      omega
    · have hr_mem : r ∈ Finset.Ico 1 d := Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hr_pos, hr_lt⟩
      have hα_ge1 : 1 ≤ α r :=
        Real.one_le_rpow (by exact_mod_cast Nat.one_le_two_pow (n := r)) (by positivity)
      have h2u_pos : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
      set w : ℝ := α r * (2 : ℝ) ^ u
      have hw_ge : (2 : ℝ) ^ u ≤ w := le_mul_of_one_le_left h2u_pos.le hα_ge1
      have hw_pow : w ^ d = (2 : ℝ) ^ b := by
        rw [mul_pow, rpow_inv_nat_pow (by omega : 1 ≤ d), Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
          mul_comm u d, ← pow_add, add_comm r (d * u), hb_div]
      have hzd_sub : (z : ℝ) ^ d - w ^ d = (2 : ℝ) ^ a + 1 := by
        linarith [show (z : ℝ) ^ d = 1 + (2 : ℝ) ^ a + (2 : ℝ) ^ b by exact_mod_cast heq]
      have hw_lt_z : w < (z : ℝ) := by
        by_contra! hle; have := pow_le_pow_left₀ (Nat.cast_nonneg z) hle d
        linarith [show (0 : ℝ) < (2 : ℝ) ^ a by positivity]
      have hmv := sub_mul_pow_le_pow_sub_pow (by omega : 1 ≤ d) (h2u_pos.le.trans hw_ge) hw_lt_z.le
      have hw_d1 := pow_le_pow_left₀ h2u_pos.le hw_ge (d - 1)
      have hsub_mul : ((z : ℝ) - w) * ((2 : ℝ) ^ u) ^ (d - 1) ≤ (2 : ℝ) ^ (a + 1) := by
        have := mul_le_mul_of_nonneg_left hw_d1 (by linarith : 0 ≤ (z : ℝ) - w)
        linarith [two_pow_add_one_le_succ a]
      have hdiff : |(z : ℝ) - α r * (2 : ℝ) ^ u| ≤
          (2 : ℝ) ^ ((a : ℝ) + 1 - ((d - 1 : ℕ) : ℝ) * (u : ℝ)) := by
        rw [show α r * (2 : ℝ) ^ u = w from rfl, abs_of_pos (by linarith)]
        have h1 : (z : ℝ) - w ≤ (2 : ℝ) ^ (a + 1) / (2 : ℝ) ^ ((d - 1) * u) := by
          rw [le_div_iff₀ (by positivity), mul_comm (d - 1) u, pow_mul]; exact hsub_mul
        exact h1.trans_eq (by
          rw [← Real.rpow_natCast 2 (a + 1), ← Real.rpow_natCast 2 ((d - 1) * u),
            ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
          push_cast; rfl)
      have hbound_r : |(z : ℝ) / (2 : ℝ) ^ u - α r| ≤ C * ((2 : ℝ) ^ u) ^ (-(1 + (1 : ℝ))) := by
        refine abs_div_two_pow_sub_le_rpow z u hdiff ?_
        have hd1R : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        have h3aR : 3 * (a : ℝ) ≤ (d : ℝ) * (u : ℝ) + (d : ℝ) :=
          by exact_mod_cast (show 3 * a ≤ d * u + d by omega)
        rw [hd1R]; nlinarith [show (3 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd3]
      have hz_le := (hBr r z u hz_odd hbound_r).1.trans (Finset.le_sup (f := Br) hr_mem)
      exact (hz_pow ▸ Nat.pow_le_pow_left hz_le d).trans (le_max_right _ _)

private lemma exists_bound_odd_pow_unified {d : ℕ} (hd : 2 ≤ d) :
    ∃ B : ℕ, ∀ q : ℕ,
      Odd q → (∃ z : ℕ, z ^ d = q) → (Nat.digits 2 q).countP (· ≠ 0) ≤ 3 →
      (d = 2 → ¬ ∃ a : ℕ, q = (2 ^ a + 1) ^ 2) → q ≤ B := by
  by_cases hd2 : d = 2
  · subst hd2; obtain ⟨B, hB⟩ := exists_bound_odd_sq_le_three_digits
    exact ⟨B, fun q hodd hz hcnt hnot ↦ hB q hodd hz hcnt (hnot rfl)⟩
  · have hd3 : 3 ≤ d := by omega
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | hd_odd
    · obtain ⟨B₂, hB₂⟩ := exists_bound_odd_sq_le_three_digits
      have hk2 : 2 ≤ k := by omega
      refine ⟨max B₂ 81, fun q hodd ⟨z, hz_pow⟩ hcnt _ ↦ ?_⟩
      have hsq : (z ^ k) ^ 2 = q := by rw [← pow_mul, show k * 2 = k + k by omega, hz_pow]
      by_cases hparam : ∃ m : ℕ, q = (2 ^ m + 1) ^ 2
      · obtain ⟨m, hm⟩ := hparam
        have hzk_eq := Nat.pow_left_injective (by decide : 2 ≠ 0) (hsq.trans hm)
        have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hz2 : 2 ≤ z := by
          by_contra! hz1; interval_cases z
          · rw [zero_pow (by omega)] at hzk_eq; omega
          · rw [one_pow] at hzk_eq; omega
        obtain ⟨rfl, rfl, rfl⟩ :=
          (Nat.pow_sub_one_eq_two_pow_iff hz2 hk2).mp (by omega : z ^ k - 1 = 2 ^ m)
        rw [hm]; omega
      · exact (hB₂ q hodd ⟨z ^ k, hsq⟩ hcnt hparam).trans (le_max_left _ _)
    · obtain ⟨B, hB⟩ := exists_bound_odd_pow_le_three_digits_of_odd hd3 hd_odd
      exact ⟨B, fun q hodd hz hcnt _ ↦ hB q hodd hz hcnt⟩

end ThreeDigitHelpers

namespace Nat

private lemma countP_digits_two_add_two_pow_sq_le_three (a b : ℕ) :
    (Nat.digits 2 ((2 ^ a + 2 ^ b) ^ 2)).countP (· ≠ 0) ≤ 3 := by
  rw [countP_ne_zero_digits_two_eq_popcount,
    show (2 ^ a + 2 ^ b) ^ 2 = (2 ^ a) ^ 2 + 2 ^ a * 2 ^ b * 2 ^ 1 + (2 ^ b) ^ 2 by ring,
    ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  have h1 := popcount_add_le (2 ^ (a * 2) + 2 ^ (a + b + 1)) (2 ^ (b * 2))
  have h2 := popcount_add_le (2 ^ (a * 2)) (2 ^ (a + b + 1))
  simp only [popcount_two_pow] at h1 h2; omega

/-- **Corvaja–Zannier classification of `d`-th powers with at most three binary digits**: for every
exponent `d ≥ 2`, there exists a finite set `Q : Finset ℕ` such that the natural numbers `n` that
are `d`-th powers and have at most `3` nonzero binary digits are precisely the dyadic shifts
`q * 2 ^ (m * d)` (`q ∈ Q`, `m : ℕ`), together with the two-parameter infinite family
`(2 ^ a + 2 ^ b) ^ 2` when `d = 2`. -/
theorem exists_finset_dthPower_le_three_binary_digits {d : ℕ} (hd : 2 ≤ d) :
    ∃ Q : Finset ℕ,
      {n : ℕ | (∃ y : ℕ, y ^ d = n) ∧ (Nat.digits 2 n).countP (· ≠ 0) ≤ 3} =
        (⋃ q ∈ Q, {n : ℕ | ∃ m : ℕ, n = q * 2 ^ (m * d)}) ∪
          if d = 2 then {n : ℕ | ∃ a b : ℕ, n = (2 ^ a + 2 ^ b) ^ 2} else ∅ := by
  classical
  obtain ⟨B, hB⟩ := exists_bound_odd_pow_unified hd
  let Q : Finset ℕ := (Finset.Iic B).filter fun q ↦
    (∃ y : ℕ, y ^ d = q) ∧ (Nat.digits 2 q).countP (· ≠ 0) ≤ 3
  refine ⟨Q, Set.Subset.antisymm ?_ ?_⟩
  · rintro n ⟨⟨y, rfl⟩, hcnt⟩
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
    rcases eq_or_ne y 0 with rfl | hy
    · have h0d : 0 ^ d = 0 := zero_pow (by omega)
      exact Or.inl ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le B), ⟨0, h0d⟩,
        by simp⟩, 0, by simp [h0d]⟩
    · obtain ⟨m, z, hz_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hy
      have hn_eq : (2 ^ m * z) ^ d = z ^ d * 2 ^ (m * d) := by rw [mul_pow, ← pow_mul, mul_comm]
      have hcnt_z : (Nat.digits 2 (z ^ d)).countP (· ≠ 0) ≤ 3 := by
        rwa [hn_eq, countP_ne_zero_digits_mul_pow (by decide : 2 ≤ 2)] at hcnt
      by_cases hparam : d = 2 ∧ ∃ a : ℕ, z ^ d = (2 ^ a + 1) ^ 2
      · obtain ⟨rfl, a, ha⟩ := hparam
        refine Or.inr ?_
        simp only [↓reduceIte, Set.mem_ofPred_eq]
        refine ⟨a + m, m, ?_⟩
        rw [hn_eq, ha, show 2 ^ (m * 2) = (2 ^ m) ^ 2 by rw [← pow_mul], ← mul_pow,
          add_mul, ← pow_add, one_mul]
      · refine Or.inl ⟨z ^ d, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ?_, ⟨z, rfl⟩, hcnt_z⟩,
          m, hn_eq⟩
        exact hB (z ^ d) hz_odd.pow ⟨z, rfl⟩ hcnt_z fun hd2 hex ↦ hparam ⟨hd2, hex⟩
  · intro n hn
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq] at hn ⊢
    rcases hn with ⟨q, hqQ, m, rfl⟩ | hfam
    · obtain ⟨_, ⟨y, rfl⟩, hq_cnt⟩ := Finset.mem_filter.mp hqQ
      exact ⟨⟨y * 2 ^ m, by rw [mul_pow, ← pow_mul]⟩,
        (countP_ne_zero_digits_mul_pow (by decide : 2 ≤ 2)).symm ▸ hq_cnt⟩
    · split_ifs at hfam with hd2
      · subst hd2; obtain ⟨a, b, rfl⟩ := hfam
        exact ⟨⟨2 ^ a + 2 ^ b, rfl⟩, countP_digits_two_add_two_pow_sq_le_three a b⟩
      · exact False.elim hfam

end Nat
