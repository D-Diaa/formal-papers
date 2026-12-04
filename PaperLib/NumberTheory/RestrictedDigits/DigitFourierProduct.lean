module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.RestrictedDigits.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Missing-Digit Discrete Fourier Product, Parseval Identities, and Minor-Arc Saving

This module develops the discrete Fourier analysis of base-`b` and base-`10` restricted-digit
sets following J. Maynard, *Primes with restricted digits*, Invent. Math. **217** (2019),
127–218 (§4.1 and §9.1), under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

* **Single-digit and multi-digit missing-digit exponential sums**:
  `digitTrigFactor`, `omitsDigitExpSum`, `strictZeroFreeFinset`, and `strictZeroFreeExpSum`,
  together with `@[scoped simp]` zero-frequency evaluations, unit periodicity, continuity,
  cardinality and subset properties of `strictZeroFreeFinset`, and sharp triangle bounds;
* **Exact `k`-fold product factorization**:
  `omitsDigitExpSum_eq_prod` (and decimal `omitsDigitExpSum_ten_eq_prod`) for nonzero digits
  `1 ≤ d` on `Finset.range (b ^ k)`, `strictZeroFreeExpSum_eq_prod` for `d = 0` on strict
  `k`-digit integers `strictZeroFreeFinset b k` (`1 ≤ k`), and the hypothesis-sharpness witness
  `omitsDigitExpSum_three_zero_two_zero_ne_pow` (`7 ≠ 4` at `b = 3, d = 0, k = 2, t = 0`);
* **Orthogonality, shifted & modular Parseval identities, and discrete Fourier inversion**:
  `sum_range_stdExp_div_eq`, shifted `1`-step Parseval `sum_range_norm_sq_digitTrigFactor_shift`,
  full `b ^ k`-point Parseval identities `sum_range_norm_sq_omitsDigitExpSum` and
  `sum_range_norm_sq_strictZeroFreeExpSum`, and discrete Fourier inversion modulo `b ^ k` in both
  exponential-sum and factored-product forms (`fourierInversion_omitsDigitExpSum`,
  `fourierInversion_prod_digitTrigFactor`, `fourierInversion_strictZeroFreeExpSum`,
  `fourierInversion_prod_digitTrigFactor_zero`);
* **Digit-reversal symmetry and base-`10` adjacent-digit minor-arc saving**:
  frequency-reflection norm invariance `norm_digitTrigFactor_neg`, phase-conjugated digit-reversal
  identity `digitTrigFactor_reflect` and norm symmetry `norm_digitTrigFactor_reflect`,
  consecutive-phase cosine identity `norm_one_add_stdExp`, the base-`10` bound
  `norm_digitTrigFactor_ten_le` (`≤ 7 + 2 * |cos (π * t)|`), strict saving `< 9` away from
  integers `norm_digitTrigFactor_ten_lt_nine`, and concrete `b = 10, d = 7` witnesses
  `digitTrigFactor_ten_seven_eval`.

## Main declarations

* `Nat.RestrictedDigits.FourierProduct.digitTrigFactor`,
  `Nat.RestrictedDigits.FourierProduct.digitTrigFactor_def`,
  `Nat.RestrictedDigits.FourierProduct.omitsDigitExpSum`,
  `Nat.RestrictedDigits.FourierProduct.omitsDigitExpSum_def`,
  `Nat.RestrictedDigits.FourierProduct.strictZeroFreeFinset`,
  `Nat.RestrictedDigits.FourierProduct.strictZeroFreeFinset_def`,
  `Nat.RestrictedDigits.FourierProduct.strictZeroFreeExpSum`,
  `Nat.RestrictedDigits.FourierProduct.strictZeroFreeExpSum_def`.
* `Nat.RestrictedDigits.FourierProduct.digitTrigFactor_zero`,
  `Nat.RestrictedDigits.FourierProduct.omitsDigitExpSum_zero_right`,
  `Nat.RestrictedDigits.FourierProduct.strictZeroFreeFinset_subset_filter_range`,
  `Nat.RestrictedDigits.FourierProduct.card_strictZeroFreeFinset`,
  `Nat.RestrictedDigits.FourierProduct.strictZeroFreeExpSum_zero_right`,
  `Nat.RestrictedDigits.FourierProduct.digitTrigFactor_add_one`,
  `Nat.RestrictedDigits.FourierProduct.omitsDigitExpSum_add_one`,
  `Nat.RestrictedDigits.FourierProduct.strictZeroFreeExpSum_add_one`,
  `Nat.RestrictedDigits.FourierProduct.continuous_digitTrigFactor`,
  `Nat.RestrictedDigits.FourierProduct.continuous_omitsDigitExpSum`,
  `Nat.RestrictedDigits.FourierProduct.norm_digitTrigFactor_le`,
  `Nat.RestrictedDigits.FourierProduct.norm_omitsDigitExpSum_le`.
* `Nat.RestrictedDigits.FourierProduct.omitsDigitExpSum_eq_prod`,
  `Nat.RestrictedDigits.FourierProduct.omitsDigitExpSum_ten_eq_prod`,
  `Nat.RestrictedDigits.FourierProduct.strictZeroFreeExpSum_eq_prod`,
  `Nat.RestrictedDigits.FourierProduct.omitsDigitExpSum_three_zero_two_zero_ne_pow`.
* `Nat.RestrictedDigits.FourierProduct.sum_range_stdExp_div_eq`,
  `Nat.RestrictedDigits.FourierProduct.sum_range_norm_sq_digitTrigFactor_shift`,
  `Nat.RestrictedDigits.FourierProduct.sum_range_norm_sq_omitsDigitExpSum`,
  `Nat.RestrictedDigits.FourierProduct.sum_range_norm_sq_strictZeroFreeExpSum`,
  `Nat.RestrictedDigits.FourierProduct.fourierInversion_omitsDigitExpSum`,
  `Nat.RestrictedDigits.FourierProduct.fourierInversion_prod_digitTrigFactor`,
  `Nat.RestrictedDigits.FourierProduct.fourierInversion_strictZeroFreeExpSum`,
  `Nat.RestrictedDigits.FourierProduct.fourierInversion_prod_digitTrigFactor_zero`.
* `Nat.RestrictedDigits.FourierProduct.norm_digitTrigFactor_neg`,
  `Nat.RestrictedDigits.FourierProduct.digitTrigFactor_reflect`,
  `Nat.RestrictedDigits.FourierProduct.norm_digitTrigFactor_reflect`,
  `Nat.RestrictedDigits.FourierProduct.norm_one_add_stdExp`,
  `Nat.RestrictedDigits.FourierProduct.norm_digitTrigFactor_ten_le`,
  `Nat.RestrictedDigits.FourierProduct.norm_digitTrigFactor_ten_lt_nine`,
  `Nat.RestrictedDigits.FourierProduct.digitTrigFactor_ten_seven_witness`.

## Source correspondence

* J. Maynard, *Primes with restricted digits*, Invent. Math. **217** (2019), 127–218, §4.1 and
  §9.1; companion blueprint subsections on single-digit and multi-digit missing-digit exponential
  sums, exact `k`-fold product factorization, Parseval identities and discrete Fourier inversion,
  and digit-reversal symmetry with base-`10` minor-arc saving.
-/

@[expose] public section

namespace Nat.RestrictedDigits.FourierProduct

/-! ### 1. Single-Digit and Multi-Digit Missing-Digit Exponential Sums -/

/-- Single-digit missing-digit trigonometric factor
`F_{b, d}(t) = ∑_{0 ≤ r < b, r ≠ d} e(r t)` in base `b` omitting digit `d`. -/
noncomputable def digitTrigFactor (b d : ℕ) (t : ℝ) : ℂ :=
  ∑ r ∈ (Finset.range b).erase d, CircleMethod.stdExp ((r : ℝ) * t)

/-- Definitional unfolding of `digitTrigFactor`. -/
theorem digitTrigFactor_def (b d : ℕ) (t : ℝ) :
    digitTrigFactor b d t =
      ∑ r ∈ (Finset.range b).erase d, CircleMethod.stdExp ((r : ℝ) * t) :=
  rfl

/-- Multi-digit missing-digit exponential sum over all `n < b ^ k` whose canonical base-`b`
expansion omits `d`. -/
noncomputable def omitsDigitExpSum (b d k : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ (Finset.range (b ^ k)).filter (Nat.OmitsDigit b d),
    CircleMethod.stdExp ((n : ℝ) * t)

/-- Definitional unfolding of `omitsDigitExpSum`. -/
theorem omitsDigitExpSum_def (b d k : ℕ) (t : ℝ) :
    omitsDigitExpSum b d k t =
      ∑ n ∈ (Finset.range (b ^ k)).filter (Nat.OmitsDigit b d),
        CircleMethod.stdExp ((n : ℝ) * t) :=
  rfl

/-- Finite set of strict `k`-digit base-`b` integers `b ^ (k - 1) ≤ n < b ^ k` omitting the
digit `0` in base `b` (matching Maynard's `k`-digit support `[b^{k-1}, b^k)` when `d = 0`). -/
def strictZeroFreeFinset (b k : ℕ) : Finset ℕ :=
  (Finset.Ico (b ^ (k - 1)) (b ^ k)).filter (Nat.OmitsDigit b 0)

/-- Definitional unfolding of `strictZeroFreeFinset`. -/
theorem strictZeroFreeFinset_def (b k : ℕ) :
    strictZeroFreeFinset b k =
      (Finset.Ico (b ^ (k - 1)) (b ^ k)).filter (Nat.OmitsDigit b 0) :=
  rfl

/-- Exponential sum over the strict `k`-digit zero-free integer set `strictZeroFreeFinset b k`. -/
noncomputable def strictZeroFreeExpSum (b k : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ strictZeroFreeFinset b k, CircleMethod.stdExp ((n : ℝ) * t)

/-- Definitional unfolding of `strictZeroFreeExpSum`. -/
theorem strictZeroFreeExpSum_def (b k : ℕ) (t : ℝ) :
    strictZeroFreeExpSum b k t =
      ∑ n ∈ strictZeroFreeFinset b k, CircleMethod.stdExp ((n : ℝ) * t) :=
  rfl

private lemma card_range_erase_of_lt {b d : ℕ} (hdb : d < b) :
    ((Finset.range b).erase d).card = b - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hdb), Finset.card_range]

private lemma sum_stdExp_zero_eq_card (S : Finset ℕ) :
    (∑ n ∈ S, CircleMethod.stdExp ((n : ℝ) * 0)) = (S.card : ℂ) := by
  simp only [mul_zero, CircleMethod.stdExp_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma sum_stdExp_add_one (S : Finset ℕ) (t : ℝ) :
    (∑ n ∈ S, CircleMethod.stdExp ((n : ℝ) * (t + 1))) =
      ∑ n ∈ S, CircleMethod.stdExp ((n : ℝ) * t) := by
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hmul : (n : ℝ) * (t + 1) = (n : ℝ) * t + ((n : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hmul, CircleMethod.stdExp_add_intCast]

private lemma norm_sum_stdExp_le_card (S : Finset ℕ) (t : ℝ) :
    ‖∑ n ∈ S, CircleMethod.stdExp ((n : ℝ) * t)‖ ≤ (S.card : ℝ) := by
  calc
    ‖∑ n ∈ S, CircleMethod.stdExp ((n : ℝ) * t)‖
      ≤ ∑ n ∈ S, ‖CircleMethod.stdExp ((n : ℝ) * t)‖ := norm_sum_le S _
    _ = ∑ _n ∈ S, (1 : ℝ) := by simp only [CircleMethod.norm_stdExp]
    _ = (S.card : ℝ) := by simp

private lemma continuous_sum_stdExp (S : Finset ℕ) :
    Continuous (fun t : ℝ ↦ ∑ n ∈ S, CircleMethod.stdExp ((n : ℝ) * t)) := by
  fun_prop

/-- At `t = 0`, the single-digit factor `digitTrigFactor b d 0` evaluates to `b - 1` whenever
`d < b`. -/
@[scoped simp]
theorem digitTrigFactor_zero {b d : ℕ} (hdb : d < b) :
    digitTrigFactor b d 0 = ((b - 1 : ℕ) : ℂ) := by
  rw [digitTrigFactor_def, sum_stdExp_zero_eq_card, card_range_erase_of_lt hdb]

/-- At `t = 0`, the multi-digit missing-digit sum `omitsDigitExpSum b d k 0` evaluates to
`(b - 1) ^ k` whenever `2 ≤ b` and `1 ≤ d < b`. -/
@[scoped simp]
theorem omitsDigitExpSum_zero_right {b d : ℕ} (hb : 2 ≤ b) (hd0 : 1 ≤ d) (hdb : d < b)
    (k : ℕ) :
    omitsDigitExpSum b d k 0 = ((b - 1 : ℕ) : ℂ) ^ k := by
  rw [omitsDigitExpSum_def, sum_stdExp_zero_eq_card,
    Nat.card_filter_omitsDigit_range_pow hb hd0 hdb k, Nat.cast_pow]

/-- Every strict `k`-digit zero-free integer in `strictZeroFreeFinset b k` lies below `b ^ k`
and omits `0` in base `b`. -/
theorem strictZeroFreeFinset_subset_filter_range (b k : ℕ) :
    strictZeroFreeFinset b k ⊆ (Finset.range (b ^ k)).filter (Nat.OmitsDigit b 0) := by
  intro n hn
  rw [strictZeroFreeFinset_def, Finset.mem_filter, Finset.mem_Ico] at hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn.1.2, hn.2⟩

private lemma strictZeroFreeFinset_one (b : ℕ) :
    strictZeroFreeFinset b 1 = (Finset.range b).erase 0 := by
  ext n
  simp only [strictZeroFreeFinset_def, Nat.sub_self, pow_zero, pow_one, Finset.mem_filter,
    Finset.mem_Ico, Finset.mem_erase, Finset.mem_range]
  refine ⟨fun ⟨⟨h1, hlt⟩, _⟩ ↦ ⟨by omega, hlt⟩, fun ⟨hne, hlt⟩ ↦ ⟨⟨by omega, hlt⟩, ?_⟩⟩
  exact Nat.omitsDigit_of_lt hlt hne

private lemma sum_strictZeroFreeFinset_succ {M : Type*} [AddCommMonoid M] {b m : ℕ}
    (hb : 2 ≤ b) (hm : 1 ≤ m) (g : ℕ → M) :
    (∑ n ∈ strictZeroFreeFinset b (m + 1), g n) =
      ∑ q ∈ strictZeroFreeFinset b m,
        ∑ r ∈ (Finset.range b).erase 0, g (b * q + r) := by
  let S := strictZeroFreeFinset b m
  let R₀ := (Finset.range b).erase 0
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ ↦ b * p.1 + p.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hqS, hrR⟩ := Finset.mem_product.mp hp
    rw [strictZeroFreeFinset_def, Finset.mem_filter, Finset.mem_Ico] at hqS
    obtain ⟨⟨hq_lo, hq_hi⟩, hq_omit⟩ := hqS
    have hr_ne : p.2 ≠ 0 := Finset.ne_of_mem_erase hrR
    have hr_lt : p.2 < b := Finset.mem_range.mp (Finset.mem_of_mem_erase hrR)
    rw [strictZeroFreeFinset_def, Nat.add_sub_cancel, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨?_, ?_⟩, (Nat.omitsDigit_zero_mul_add_iff hb (by omega) hr_lt).mpr hq_omit⟩
    · have hmul_lo : b * b ^ (m - 1) ≤ b * p.1 := Nat.mul_le_mul_left b hq_lo
      have hpow_eq : b * b ^ (m - 1) = b ^ m := by
        conv_rhs => rw [← Nat.sub_add_cancel hm]
        exact Nat.pow_succ'.symm
      omega
    · calc
        b * p.1 + p.2 < b * p.1 + b := by omega
        _ = b * (p.1 + 1) := by ring
        _ ≤ b * b ^ m := Nat.mul_le_mul_left b hq_hi
        _ = b ^ (m + 1) := Nat.pow_succ'.symm
  · intro p₁ hp₁ p₂ hp₂ heq
    have hr₁ : p₁.2 < b :=
      Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_product.mp hp₁).2)
    have hr₂ : p₂.2 < b :=
      Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_product.mp hp₂).2)
    have hmod : (b * p₁.1 + p₁.2) % b = (b * p₂.1 + p₂.2) % b := congrArg (· % b) heq
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₂] at hmod
    have hb_pos : 0 < b := by omega
    have hfst : p₁.1 = p₂.1 := Nat.eq_of_mul_eq_mul_left hb_pos (by omega)
    exact Prod.ext hfst hmod
  · intro n hn
    rw [strictZeroFreeFinset_def, Nat.add_sub_cancel, Finset.mem_filter, Finset.mem_Ico] at hn
    obtain ⟨⟨hn_lo, hn_hi⟩, hn_omit⟩ := hn
    have hbm_pos : 0 < b ^ m := Nat.pow_pos (by omega)
    have hn_pos : 0 < n := lt_of_lt_of_le hbm_pos hn_lo
    obtain ⟨hr_ne, hq_omit⟩ := (Nat.omitsDigit_iff_mod_and_div hb hn_pos).mp hn_omit
    have hr_lt : n % b < b := Nat.mod_lt n (by omega)
    have hq_hi : n / b < b ^ m := by
      refine Nat.div_lt_of_lt_mul ?_
      simpa only [pow_succ'] using hn_hi
    have hq_lo : b ^ (m - 1) ≤ n / b := by
      refine (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr ?_
      have hpow_eq : b ^ (m - 1) * b = b ^ m := by
        conv_rhs => rw [← Nat.sub_add_cancel hm]
        exact (Nat.pow_succ b (m - 1)).symm
      omega
    refine ⟨(n / b, n % b), Finset.mem_product.mpr ⟨?_, ?_⟩, Nat.div_add_mod n b⟩
    · rw [strictZeroFreeFinset_def, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hq_lo, hq_hi⟩, hq_omit⟩
    · exact Finset.mem_erase.mpr ⟨hr_ne, Finset.mem_range.mpr hr_lt⟩
  · intro _ _
    rfl

/-- For `2 ≤ b` and `1 ≤ k`, the number of strict `k`-digit integers in `[b ^ (k - 1), b ^ k)`
omitting `0` in base `b` equals `(b - 1) ^ k`. -/
theorem card_strictZeroFreeFinset {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) :
    (strictZeroFreeFinset b k).card = (b - 1) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero =>
    rw [add_zero, strictZeroFreeFinset_one, card_range_erase_of_lt (by omega), pow_one]
  | succ m ih =>
    have hm1 : 1 ≤ 1 + m := by omega
    have hstep : 1 + (m + 1) = (1 + m) + 1 := by omega
    have hsum := sum_strictZeroFreeFinset_succ hb hm1 (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    rw [hstep, hsum, ih hm1, card_range_erase_of_lt (by omega), ← pow_succ]

/-- At `t = 0`, the strict `k`-digit zero-free exponential sum evaluates to `(b - 1) ^ k` whenever
`2 ≤ b` and `1 ≤ k`. -/
@[scoped simp]
theorem strictZeroFreeExpSum_zero_right {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) :
    strictZeroFreeExpSum b k 0 = ((b - 1 : ℕ) : ℂ) ^ k := by
  rw [strictZeroFreeExpSum_def, sum_stdExp_zero_eq_card, card_strictZeroFreeFinset hb hk,
    Nat.cast_pow]

/-- Unit periodicity `F_{b, d}(t + 1) = F_{b, d}(t)` of the single-digit factor. -/
@[scoped simp]
theorem digitTrigFactor_add_one (b d : ℕ) (t : ℝ) :
    digitTrigFactor b d (t + 1) = digitTrigFactor b d t := by
  rw [digitTrigFactor_def, digitTrigFactor_def, sum_stdExp_add_one]

/-- Unit periodicity of `omitsDigitExpSum b d k`. -/
@[scoped simp]
theorem omitsDigitExpSum_add_one (b d k : ℕ) (t : ℝ) :
    omitsDigitExpSum b d k (t + 1) = omitsDigitExpSum b d k t := by
  rw [omitsDigitExpSum_def, omitsDigitExpSum_def, sum_stdExp_add_one]

/-- Unit periodicity of `strictZeroFreeExpSum b k`. -/
@[scoped simp]
theorem strictZeroFreeExpSum_add_one (b k : ℕ) (t : ℝ) :
    strictZeroFreeExpSum b k (t + 1) = strictZeroFreeExpSum b k t := by
  rw [strictZeroFreeExpSum_def, strictZeroFreeExpSum_def, sum_stdExp_add_one]

/-- Continuity of the single-digit trigonometric factor `digitTrigFactor b d`. -/
theorem continuous_digitTrigFactor (b d : ℕ) :
    Continuous (digitTrigFactor b d) := by
  have heq : digitTrigFactor b d =
      fun t : ℝ ↦ ∑ r ∈ (Finset.range b).erase d, CircleMethod.stdExp ((r : ℝ) * t) :=
    funext (digitTrigFactor_def b d)
  rw [heq]
  exact continuous_sum_stdExp _

/-- Continuity of the multi-digit missing-digit exponential sum `omitsDigitExpSum b d k`. -/
theorem continuous_omitsDigitExpSum (b d k : ℕ) :
    Continuous (omitsDigitExpSum b d k) := by
  have heq : omitsDigitExpSum b d k =
      fun t : ℝ ↦ ∑ n ∈ (Finset.range (b ^ k)).filter (Nat.OmitsDigit b d),
        CircleMethod.stdExp ((n : ℝ) * t) :=
    funext (omitsDigitExpSum_def b d k)
  rw [heq]
  exact continuous_sum_stdExp _

/-- Sharp triangle inequality `‖digitTrigFactor b d t‖ ≤ b - 1` for `d < b`. -/
theorem norm_digitTrigFactor_le {b d : ℕ} (hdb : d < b) (t : ℝ) :
    ‖digitTrigFactor b d t‖ ≤ ((b - 1 : ℕ) : ℝ) := by
  rw [digitTrigFactor_def, ← card_range_erase_of_lt hdb]
  exact norm_sum_stdExp_le_card _ t

/-- Sharp triangle inequality `‖omitsDigitExpSum b d k t‖ ≤ (b - 1) ^ k` for `2 ≤ b` and
`1 ≤ d < b`. -/
theorem norm_omitsDigitExpSum_le {b d : ℕ} (hb : 2 ≤ b) (hd0 : 1 ≤ d) (hdb : d < b)
    (k : ℕ) (t : ℝ) :
    ‖omitsDigitExpSum b d k t‖ ≤ ((b - 1 : ℕ) : ℝ) ^ k := by
  rw [omitsDigitExpSum_def]
  calc
    ‖∑ n ∈ (Finset.range (b ^ k)).filter (Nat.OmitsDigit b d),
        CircleMethod.stdExp ((n : ℝ) * t)‖
      ≤ (((Finset.range (b ^ k)).filter (Nat.OmitsDigit b d)).card : ℝ) :=
        norm_sum_stdExp_le_card _ t
    _ = (((b - 1) ^ k : ℕ) : ℝ) := by
        rw [Nat.card_filter_omitsDigit_range_pow hb hd0 hdb k]
    _ = ((b - 1 : ℕ) : ℝ) ^ k := Nat.cast_pow (b - 1) k

/-! ### 2. Exact `k`-Fold Product Factorization -/

private lemma sum_omitsDigit_succ {M : Type*} [AddCommMonoid M] {b d : ℕ}
    (hb : 2 ≤ b) (hd0 : 1 ≤ d) (k : ℕ) (g : ℕ → M) :
    (∑ n ∈ (Finset.range (b ^ (k + 1))).filter (Nat.OmitsDigit b d), g n) =
      ∑ q ∈ (Finset.range (b ^ k)).filter (Nat.OmitsDigit b d),
        ∑ r ∈ (Finset.range b).erase d, g (b * q + r) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ ↦ b * p.1 + p.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hqS, hrR⟩ := Finset.mem_product.mp hp
    obtain ⟨hq_range, hq_omit⟩ := Finset.mem_filter.mp hqS
    have hq_lt : p.1 < b ^ k := Finset.mem_range.mp hq_range
    have hr_ne : p.2 ≠ d := Finset.ne_of_mem_erase hrR
    have hr_lt : p.2 < b := Finset.mem_range.mp (Finset.mem_of_mem_erase hrR)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · calc
        b * p.1 + p.2 < b * p.1 + b := by omega
        _ = b * (p.1 + 1) := by ring
        _ ≤ b * b ^ k := Nat.mul_le_mul_left b hq_lt
        _ = b ^ (k + 1) := Nat.pow_succ'.symm
    · exact (Nat.omitsDigit_mul_add_iff hb hd0 hr_lt).mpr ⟨hr_ne, hq_omit⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hr₁ : p₁.2 < b :=
      Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_product.mp hp₁).2)
    have hr₂ : p₂.2 < b :=
      Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_product.mp hp₂).2)
    have hmod : (b * p₁.1 + p₁.2) % b = (b * p₂.1 + p₂.2) % b := congrArg (· % b) heq
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₂] at hmod
    have hb_pos : 0 < b := by omega
    have hfst : p₁.1 = p₂.1 := Nat.eq_of_mul_eq_mul_left hb_pos (by omega)
    exact Prod.ext hfst hmod
  · intro n hn
    obtain ⟨hn_range, hn_omit⟩ := Finset.mem_filter.mp hn
    have hn_lt : n < b ^ (k + 1) := Finset.mem_range.mp hn_range
    have hr_lt : n % b < b := Nat.mod_lt n (by omega)
    have hdiv_eq : b * (n / b) + n % b = n := Nat.div_add_mod n b
    have hn_omit' : Nat.OmitsDigit b d (b * (n / b) + n % b) := hdiv_eq.symm ▸ hn_omit
    obtain ⟨hr_ne, hq_omit⟩ := (Nat.omitsDigit_mul_add_iff hb hd0 hr_lt).mp hn_omit'
    have hq_lt : n / b < b ^ k := by
      refine Nat.div_lt_of_lt_mul ?_
      simpa only [pow_succ'] using hn_lt
    refine ⟨(n / b, n % b), Finset.mem_product.mpr ⟨?_, ?_⟩, hdiv_eq⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, hq_omit⟩
    · exact Finset.mem_erase.mpr ⟨hr_ne, Finset.mem_range.mpr hr_lt⟩
  · intro _ _
    rfl

private lemma stdExp_mul_add_eq (b q r : ℕ) (t : ℝ) :
    CircleMethod.stdExp (((b * q + r : ℕ) : ℝ) * t) =
      CircleMethod.stdExp ((q : ℝ) * ((b : ℝ) * t)) *
        CircleMethod.stdExp ((r : ℝ) * t) := by
  have hlin : ((b * q + r : ℕ) : ℝ) * t = (q : ℝ) * ((b : ℝ) * t) + (r : ℝ) * t := by
    push_cast
    ring
  rw [hlin, CircleMethod.stdExp_add]

/-- Exact `k`-fold product factorization for nonzero digits (Maynard 2019, §4.1 & Lemma 9.1):
for `2 ≤ b` and `1 ≤ d`, the exponential sum over `n < b ^ k` omitting `d` factors as
`∏ j ∈ Finset.range k, digitTrigFactor b d ((b : ℝ) ^ j * t)`. -/
theorem omitsDigitExpSum_eq_prod {b d : ℕ} (hb : 2 ≤ b) (hd0 : 1 ≤ d) (k : ℕ) (t : ℝ) :
    omitsDigitExpSum b d k t =
      ∏ j ∈ Finset.range k, digitTrigFactor b d ((b : ℝ) ^ j * t) := by
  induction k generalizing t with
  | zero =>
    have hfilter : (Finset.range (b ^ 0)).filter (Nat.OmitsDigit b d) = {0} := by
      ext n
      simp only [pow_zero, Finset.mem_filter, Finset.mem_range, Nat.lt_one_iff,
        Finset.mem_singleton]
      exact ⟨And.left, fun hn ↦ ⟨hn, hn ▸ Nat.omitsDigit_zero b d⟩⟩
    rw [omitsDigitExpSum_def, hfilter, Finset.sum_singleton, Finset.prod_range_zero]
    simp
  | succ k ih =>
    rw [omitsDigitExpSum_def, sum_omitsDigit_succ hb hd0 k]
    simp_rw [stdExp_mul_add_eq, ← Finset.mul_sum, ← Finset.sum_mul, ← digitTrigFactor_def,
      ← omitsDigitExpSum_def]
    rw [ih ((b : ℝ) * t), Finset.prod_range_succ']
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ congrArg (digitTrigFactor b d) ?_
      rw [pow_succ]
      ring
    · rw [pow_zero, one_mul]

/-- Decimal specialization of `omitsDigitExpSum_eq_prod`: for `1 ≤ d`, `omitsDigitExpSum 10 d k t`
factors into `∏ j ∈ Finset.range k, digitTrigFactor 10 d (10 ^ j * t)`. -/
theorem omitsDigitExpSum_ten_eq_prod {d : ℕ} (hd0 : 1 ≤ d) (k : ℕ) (t : ℝ) :
    omitsDigitExpSum 10 d k t =
      ∏ j ∈ Finset.range k, digitTrigFactor 10 d ((10 : ℝ) ^ j * t) :=
  omitsDigitExpSum_eq_prod (by decide) hd0 k t

/-- Exact `k`-fold product factorization for the digit `0` on strict `k`-digit integers: for
`2 ≤ b` and `1 ≤ k`, `strictZeroFreeExpSum b k t` equals
`∏ j ∈ Finset.range k, digitTrigFactor b 0 ((b : ℝ) ^ j * t)`. -/
theorem strictZeroFreeExpSum_eq_prod {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) (t : ℝ) :
    strictZeroFreeExpSum b k t =
      ∏ j ∈ Finset.range k, digitTrigFactor b 0 ((b : ℝ) ^ j * t) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m generalizing t with
  | zero =>
    rw [add_zero, strictZeroFreeExpSum_def, strictZeroFreeFinset_one, ← digitTrigFactor_def,
      Finset.prod_range_one, pow_zero, one_mul]
  | succ m ih =>
    have hm1 : 1 ≤ 1 + m := by omega
    have hstep : 1 + (m + 1) = (1 + m) + 1 := by omega
    rw [hstep, strictZeroFreeExpSum_def, sum_strictZeroFreeFinset_succ hb hm1]
    simp_rw [stdExp_mul_add_eq, ← Finset.mul_sum, ← Finset.sum_mul, ← digitTrigFactor_def,
      ← strictZeroFreeExpSum_def]
    rw [ih ((b : ℝ) * t) hm1, Finset.prod_range_succ']
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ congrArg (digitTrigFactor b 0) ?_
      rw [pow_succ]
      ring
    · rw [pow_zero, one_mul]

/-- Hypothesis-sharpness witness at `b = 3, d = 0, k = 2, t = 0`: on the full interval
`Finset.range (3 ^ 2)`, `omitsDigitExpSum 3 0 2 0 = 7` (counting `{0, 1, 2, 4, 5, 7, 8}`), whereas
`∏ j ∈ Finset.range 2, digitTrigFactor 3 0 ((3 : ℝ) ^ j * 0) = 4`, showing `1 ≤ d` cannot be
omitted in `omitsDigitExpSum_eq_prod`. -/
theorem omitsDigitExpSum_three_zero_two_zero_ne_pow :
    omitsDigitExpSum 3 0 2 0 = 7 ∧
      (∏ j ∈ Finset.range 2, digitTrigFactor 3 0 ((3 : ℝ) ^ j * 0)) = 4 ∧
      omitsDigitExpSum 3 0 2 0 ≠
        ∏ j ∈ Finset.range 2, digitTrigFactor 3 0 ((3 : ℝ) ^ j * 0) := by
  have hsum : omitsDigitExpSum 3 0 2 0 = 7 := by
    rw [omitsDigitExpSum_def, sum_stdExp_zero_eq_card,
      Nat.card_filter_omitsDigit_zero_range_pow (by decide) 2]
    norm_num [Finset.sum_range_succ]
  have hprod : (∏ j ∈ Finset.range 2, digitTrigFactor 3 0 ((3 : ℝ) ^ j * 0)) = 4 := by
    have hfac : ∀ j : ℕ, digitTrigFactor 3 0 ((3 : ℝ) ^ j * 0) = 2 := by
      intro j
      rw [mul_zero, digitTrigFactor_zero (by decide)]
      norm_num
    simp only [hfac, Finset.prod_const, Finset.card_range]
    norm_num
  refine ⟨hsum, hprod, ?_⟩
  rw [hsum, hprod]
  norm_num

/-! ### 3. Orthogonality, Discrete Parseval Identities, and Fourier Inversion Modulo `b ^ k` -/

private lemma stdExp_eq_one_iff_exists_int {α : ℝ} :
    CircleMethod.stdExp α = 1 ↔ ∃ q : ℤ, α = q := by
  refine ⟨fun h ↦ ?_, fun ⟨q, hq⟩ ↦ hq ▸ CircleMethod.stdExp_intCast q⟩
  rw [CircleMethod.stdExp_def, Complex.exp_eq_one_iff] at h
  obtain ⟨q, hq⟩ := h
  have hc_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have heqC : (α : ℂ) = ((q : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hc_ne
    calc
      2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) = (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hq
      _ = 2 * (Real.pi : ℂ) * Complex.I * ((q : ℝ) : ℂ) := by
        push_cast
        ring
  exact ⟨q, Complex.ofReal_injective heqC⟩

private lemma mul_geom_sum_complex (z : ℂ) (n : ℕ) :
    (z - 1) * (∑ a ∈ Finset.range n, z ^ a) = z ^ n - 1 := by
  induction n with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_range_succ, mul_add, ihm, pow_succ]
    ring

/-- Discrete orthogonality of additive characters modulo `M ≥ 1`: for every integer `m : ℤ`,
`∑ a ∈ Finset.range M, e(m a / M)` equals `M` when `M ∣ m` and `0` otherwise. -/
theorem sum_range_stdExp_div_eq {M : ℕ} (hM : 1 ≤ M) (m : ℤ) :
    ∑ a ∈ Finset.range M, CircleMethod.stdExp ((m : ℝ) * (a : ℝ) / (M : ℝ)) =
      if (M : ℤ) ∣ m then (M : ℂ) else 0 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hterm : ∀ a : ℕ, CircleMethod.stdExp ((((M : ℤ) * q : ℤ) : ℝ) * (a : ℝ) / (M : ℝ)) = 1 :=
      fun a ↦ by
        have hdiv : ((((M : ℤ) * q : ℤ) : ℝ) * (a : ℝ) / (M : ℝ)) = ((q * (a : ℤ) : ℤ) : ℝ) := by
          push_cast
          field_simp [hM_ne]
        rw [hdiv, CircleMethod.stdExp_intCast]
    simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · let z : ℂ := CircleMethod.stdExp ((m : ℝ) / (M : ℝ))
    have hpow : ∀ a : ℕ, CircleMethod.stdExp ((m : ℝ) * (a : ℝ) / (M : ℝ)) = z ^ a := fun a ↦ by
      dsimp only [z]
      rw [← CircleMethod.stdExp_nat_mul]
      congr 1
      ring
    have hz_ne : z ≠ 1 := by
      intro hz1
      obtain ⟨q, hq⟩ := stdExp_eq_one_iff_exists_int.mp hz1
      have hm_real : (m : ℝ) = ((M : ℤ) * q : ℤ) := by
        have hmul : (m : ℝ) = (q : ℝ) * (M : ℝ) := (div_eq_iff hM_ne).mp hq
        push_cast
        linarith
      have hm_int : m = (M : ℤ) * q := by exact_mod_cast hm_real
      exact hdvd ⟨q, hm_int⟩
    have hzM : z ^ M = 1 := by
      dsimp only [z]
      rw [← CircleMethod.stdExp_nat_mul, mul_div_cancel₀ _ hM_ne, CircleMethod.stdExp_intCast]
    simp_rw [hpow]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hz_ne)
    rw [mul_geom_sum_complex z M, hzM, sub_self, mul_zero]

private lemma int_dvd_sub_iff_eq_of_lt {M r₁ r₂ : ℕ} (hr₁ : r₁ < M) (hr₂ : r₂ < M) :
    ((M : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ)) ↔ r₁ = r₂ := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hq0 : q = 0 := by
      by_contra hq_ne
      rcases lt_or_gt_of_ne hq_ne with hneg | hpos
      · have hle : q ≤ -1 := Int.le_sub_one_of_lt hneg
        have hmul : (M : ℤ) * q ≤ -(M : ℤ) := by nlinarith
        omega
      · have hge : 1 ≤ q := hpos
        have hmul : (M : ℤ) ≤ (M : ℤ) * q := by nlinarith
        omega
    rw [hq0, mul_zero] at hq
    omega
  · rw [h, sub_self]
    exact dvd_zero (M : ℤ)

private lemma ofReal_norm_sq_eq_mul_star (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]

private lemma sum_range_norm_sq_expSum_shift {M : ℕ} (hM : 1 ≤ M) {S : Finset ℕ}
    (hS : S ⊆ Finset.range M) (t : ℝ) :
    ∑ a ∈ Finset.range M,
      ‖∑ n ∈ S, CircleMethod.stdExp ((n : ℝ) * ((t + (a : ℝ)) / (M : ℝ)))‖ ^ 2 =
      (M : ℝ) * (S.card : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
  simp_rw [ofReal_norm_sq_eq_mul_star, star_sum, CircleMethod.star_stdExp, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      (∑ r₁ ∈ S, ∑ a ∈ Finset.range M, ∑ r₂ ∈ S,
        CircleMethod.stdExp ((r₁ : ℝ) * ((t + (a : ℝ)) / (M : ℝ))) *
          CircleMethod.stdExp (-((r₂ : ℝ) * ((t + (a : ℝ)) / (M : ℝ))))) =
      ∑ r₁ ∈ S, ∑ r₂ ∈ S,
        CircleMethod.stdExp (((r₁ : ℝ) - (r₂ : ℝ)) * t / (M : ℝ)) *
          ∑ a ∈ Finset.range M,
            CircleMethod.stdExp ((((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (M : ℝ)) := by
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]
    congr 1
    push_cast
    ring
  rw [hswap]
  have hdiag : ∀ r₁ ∈ S,
      (∑ r₂ ∈ S,
        CircleMethod.stdExp (((r₁ : ℝ) - (r₂ : ℝ)) * t / (M : ℝ)) *
          ∑ a ∈ Finset.range M,
            CircleMethod.stdExp ((((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (M : ℝ))) =
      (M : ℂ) := by
    intro r₁ hr₁
    have hr₁_lt : r₁ < M := Finset.mem_range.mp (hS hr₁)
    have hinner : ∀ r₂ ∈ S,
        CircleMethod.stdExp (((r₁ : ℝ) - (r₂ : ℝ)) * t / (M : ℝ)) *
          (∑ a ∈ Finset.range M,
            CircleMethod.stdExp ((((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (M : ℝ))) =
        if r₂ = r₁ then (M : ℂ) else 0 := by
      intro r₂ hr₂
      have hr₂_lt : r₂ < M := Finset.mem_range.mp (hS hr₂)
      rw [sum_range_stdExp_div_eq hM ((r₁ : ℤ) - (r₂ : ℤ))]
      simp only [int_dvd_sub_iff_eq_of_lt hr₁_lt hr₂_lt]
      by_cases heq : r₂ = r₁
      · subst heq
        simp
      · have hne : r₁ ≠ r₂ := fun h ↦ heq h.symm
        simp [heq, hne]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' S r₁]
    simp [hr₁]
  rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma sum_range_expSum_mul_stdExp_neg {M : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.range M) {n : ℕ} (hn : n < M) :
    ∑ a ∈ Finset.range M,
      (∑ m ∈ S, CircleMethod.stdExp ((m : ℝ) * ((a : ℝ) / (M : ℝ)))) *
        CircleMethod.stdExp (-((a * n : ℕ) : ℝ) / (M : ℝ)) =
      if n ∈ S then (M : ℂ) else 0 := by
  have hM : 1 ≤ M := by omega
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ m ∈ S,
      (∑ a ∈ Finset.range M,
        CircleMethod.stdExp ((m : ℝ) * ((a : ℝ) / (M : ℝ))) *
          CircleMethod.stdExp (-((a * n : ℕ) : ℝ) / (M : ℝ))) =
      if m = n then (M : ℂ) else 0 := by
    intro m hm
    have hm_lt : m < M := Finset.mem_range.mp (hS hm)
    have hcombine : ∀ a : ℕ,
        CircleMethod.stdExp ((m : ℝ) * ((a : ℝ) / (M : ℝ))) *
          CircleMethod.stdExp (-((a * n : ℕ) : ℝ) / (M : ℝ)) =
        CircleMethod.stdExp ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * (a : ℝ) / (M : ℝ)) := fun a ↦ by
      rw [← CircleMethod.stdExp_add]
      congr 1
      push_cast
      ring
    simp_rw [hcombine]
    rw [sum_range_stdExp_div_eq hM ((m : ℤ) - (n : ℤ))]
    simp only [int_dvd_sub_iff_eq_of_lt hm_lt hn]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S n]

/-- Shifted `1`-step discrete Parseval identity: for `d < b` and any shift `t : ℝ`,
`∑ a ∈ Finset.range b, ‖digitTrigFactor b d ((t + a) / b)‖ ^ 2 = b * (b - 1)`. -/
theorem sum_range_norm_sq_digitTrigFactor_shift {b d : ℕ} (hdb : d < b) (t : ℝ) :
    ∑ a ∈ Finset.range b,
      ‖digitTrigFactor b d ((t + (a : ℝ)) / (b : ℝ))‖ ^ 2 =
      (b : ℝ) * ((b - 1 : ℕ) : ℝ) := by
  have hb1 : 1 ≤ b := by omega
  simp_rw [digitTrigFactor_def]
  rw [sum_range_norm_sq_expSum_shift hb1 (Finset.erase_subset d (Finset.range b)) t,
    card_range_erase_of_lt hdb]

/-- Full `b ^ k`-point discrete Parseval identity for nonzero digits: for `2 ≤ b` and `1 ≤ d < b`,
`∑ a ∈ Finset.range (b ^ k), ‖omitsDigitExpSum b d k (a / b ^ k)‖ ^ 2 = b ^ k * (b - 1) ^ k`. -/
theorem sum_range_norm_sq_omitsDigitExpSum {b d : ℕ} (hb : 2 ≤ b) (hd0 : 1 ≤ d) (hdb : d < b)
    (k : ℕ) :
    ∑ a ∈ Finset.range (b ^ k),
      ‖omitsDigitExpSum b d k ((a : ℝ) / ((b ^ k : ℕ) : ℝ))‖ ^ 2 =
      ((b ^ k * (b - 1) ^ k : ℕ) : ℝ) := by
  have hbk1 : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
  have hzero_shift : ∀ a : ℕ,
      omitsDigitExpSum b d k ((a : ℝ) / ((b ^ k : ℕ) : ℝ)) =
        ∑ n ∈ (Finset.range (b ^ k)).filter (Nat.OmitsDigit b d),
          CircleMethod.stdExp ((n : ℝ) * (((0 : ℝ) + (a : ℝ)) / ((b ^ k : ℕ) : ℝ))) := fun a ↦ by
    rw [zero_add, omitsDigitExpSum_def]
  simp_rw [hzero_shift]
  rw [sum_range_norm_sq_expSum_shift hbk1 (Finset.filter_subset _ _) 0,
    Nat.card_filter_omitsDigit_range_pow hb hd0 hdb k, Nat.cast_mul]

/-- Full `b ^ k`-point discrete Parseval identity for strict `k`-digit zero-free integers
(`2 ≤ b`, `1 ≤ k`). -/
theorem sum_range_norm_sq_strictZeroFreeExpSum {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) :
    ∑ a ∈ Finset.range (b ^ k),
      ‖strictZeroFreeExpSum b k ((a : ℝ) / ((b ^ k : ℕ) : ℝ))‖ ^ 2 =
      ((b ^ k * (b - 1) ^ k : ℕ) : ℝ) := by
  have hbk1 : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
  have hsub : strictZeroFreeFinset b k ⊆ Finset.range (b ^ k) :=
    (strictZeroFreeFinset_subset_filter_range b k).trans (Finset.filter_subset _ _)
  have hzero_shift : ∀ a : ℕ,
      strictZeroFreeExpSum b k ((a : ℝ) / ((b ^ k : ℕ) : ℝ)) =
        ∑ n ∈ strictZeroFreeFinset b k,
          CircleMethod.stdExp ((n : ℝ) * (((0 : ℝ) + (a : ℝ)) / ((b ^ k : ℕ) : ℝ))) := fun a ↦ by
    rw [zero_add, strictZeroFreeExpSum_def]
  simp_rw [hzero_shift]
  rw [sum_range_norm_sq_expSum_shift hbk1 hsub 0, card_strictZeroFreeFinset hb hk, Nat.cast_mul]

/-- Exact discrete Fourier inversion modulo `b ^ k` for `omitsDigitExpSum`: for every `n < b ^ k`,
inverting `omitsDigitExpSum b d k (a / b ^ k)` recovers `(b : ℂ) ^ k` when `Nat.OmitsDigit b d n`
and `0` otherwise. -/
theorem fourierInversion_omitsDigitExpSum {b d k n : ℕ} (hn : n < b ^ k) :
    ∑ a ∈ Finset.range (b ^ k),
      omitsDigitExpSum b d k ((a : ℝ) / ((b ^ k : ℕ) : ℝ)) *
        CircleMethod.stdExp (-((a * n : ℕ) : ℝ) / ((b ^ k : ℕ) : ℝ)) =
      if Nat.OmitsDigit b d n then (b : ℂ) ^ k else 0 := by
  simp_rw [omitsDigitExpSum_def]
  rw [sum_range_expSum_mul_stdExp_neg (Finset.filter_subset _ _) hn]
  have hmem : n ∈ (Finset.range (b ^ k)).filter (Nat.OmitsDigit b d) ↔ Nat.OmitsDigit b d n := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h ↦ ⟨hn, h⟩⟩
  simp only [hmem, Nat.cast_pow]

/-- Factored-product discrete Fourier inversion modulo `b ^ k` for nonzero digits (`2 ≤ b`,
`1 ≤ d`, `n < b ^ k`; Maynard 2019, §4.1). -/
theorem fourierInversion_prod_digitTrigFactor {b d k n : ℕ} (hb : 2 ≤ b) (hd0 : 1 ≤ d)
    (hn : n < b ^ k) :
    ∑ a ∈ Finset.range (b ^ k),
      (∏ j ∈ Finset.range k,
        digitTrigFactor b d ((b : ℝ) ^ j * ((a : ℝ) / ((b ^ k : ℕ) : ℝ)))) *
        CircleMethod.stdExp (-((a * n : ℕ) : ℝ) / ((b ^ k : ℕ) : ℝ)) =
      if Nat.OmitsDigit b d n then (b : ℂ) ^ k else 0 := by
  simp_rw [← omitsDigitExpSum_eq_prod hb hd0 k]
  exact fourierInversion_omitsDigitExpSum hn

/-- Exact discrete Fourier inversion modulo `b ^ k` for `strictZeroFreeExpSum` (`n < b ^ k`). -/
theorem fourierInversion_strictZeroFreeExpSum {b k n : ℕ} (hn : n < b ^ k) :
    ∑ a ∈ Finset.range (b ^ k),
      strictZeroFreeExpSum b k ((a : ℝ) / ((b ^ k : ℕ) : ℝ)) *
        CircleMethod.stdExp (-((a * n : ℕ) : ℝ) / ((b ^ k : ℕ) : ℝ)) =
      if n ∈ strictZeroFreeFinset b k then (b : ℂ) ^ k else 0 := by
  have hsub : strictZeroFreeFinset b k ⊆ Finset.range (b ^ k) :=
    (strictZeroFreeFinset_subset_filter_range b k).trans (Finset.filter_subset _ _)
  simp_rw [strictZeroFreeExpSum_def]
  rw [sum_range_expSum_mul_stdExp_neg hsub hn, Nat.cast_pow]

/-- Factored-product discrete Fourier inversion modulo `b ^ k` for strict `k`-digit zero-free
integers (`2 ≤ b`, `1 ≤ k`, `n < b ^ k`). -/
theorem fourierInversion_prod_digitTrigFactor_zero {b k n : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hn : n < b ^ k) :
    ∑ a ∈ Finset.range (b ^ k),
      (∏ j ∈ Finset.range k,
        digitTrigFactor b 0 ((b : ℝ) ^ j * ((a : ℝ) / ((b ^ k : ℕ) : ℝ)))) *
        CircleMethod.stdExp (-((a * n : ℕ) : ℝ) / ((b ^ k : ℕ) : ℝ)) =
      if n ∈ strictZeroFreeFinset b k then (b : ℂ) ^ k else 0 := by
  simp_rw [← strictZeroFreeExpSum_eq_prod hb hk]
  exact fourierInversion_strictZeroFreeExpSum hn

/-! ### 4. Digit-Reversal Symmetry and Base-`10` Adjacent-Digit Minor-Arc Saving -/

private lemma digitTrigFactor_neg_eq_star (b d : ℕ) (t : ℝ) :
    digitTrigFactor b d (-t) = star (digitTrigFactor b d t) := by
  rw [digitTrigFactor_def, digitTrigFactor_def, star_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [CircleMethod.star_stdExp]
  congr 1
  ring

/-- Frequency-negation norm symmetry `‖digitTrigFactor b d (-t)‖ = ‖digitTrigFactor b d t‖`. -/
@[scoped simp]
theorem norm_digitTrigFactor_neg (b d : ℕ) (t : ℝ) :
    ‖digitTrigFactor b d (-t)‖ = ‖digitTrigFactor b d t‖ := by
  rw [digitTrigFactor_neg_eq_star, norm_star]

/-- Phase-conjugated digit-reversal identity: for `d < b`, replacing `d` by `b - 1 - d` satisfies
`digitTrigFactor b (b - 1 - d) t = e((b - 1) t) * digitTrigFactor b d (-t)`. -/
theorem digitTrigFactor_reflect {b d : ℕ} (hdb : d < b) (t : ℝ) :
    digitTrigFactor b (b - 1 - d) t =
      CircleMethod.stdExp (((b - 1 : ℕ) : ℝ) * t) * digitTrigFactor b d (-t) := by
  rw [digitTrigFactor_def, digitTrigFactor_def, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun r _ ↦ b - 1 - r) ?_ ?_ ?_ ?_
  · intro r hr
    have hr_ne : r ≠ d := Finset.ne_of_mem_erase hr
    have hr_lt : r < b := Finset.mem_range.mp (Finset.mem_of_mem_erase hr)
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    have hr₁_lt : r₁ < b := Finset.mem_range.mp (Finset.mem_of_mem_erase hr₁)
    have hr₂_lt : r₂ < b := Finset.mem_range.mp (Finset.mem_of_mem_erase hr₂)
    omega
  · intro s hs
    have hs_ne : s ≠ b - 1 - d := Finset.ne_of_mem_erase hs
    have hs_lt : s < b := Finset.mem_range.mp (Finset.mem_of_mem_erase hs)
    refine ⟨b - 1 - s, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, by omega⟩
  · intro r hr
    have hr_lt : r < b := Finset.mem_range.mp (Finset.mem_of_mem_erase hr)
    have hle : r ≤ b - 1 := by omega
    rw [← CircleMethod.stdExp_add]
    congr 1
    rw [Nat.cast_sub hle]
    ring

/-- Digit-reversal norm symmetry `‖digitTrigFactor b (b - 1 - d) t‖ = ‖digitTrigFactor b d t‖`
for `d < b`. -/
theorem norm_digitTrigFactor_reflect {b d : ℕ} (hdb : d < b) (t : ℝ) :
    ‖digitTrigFactor b (b - 1 - d) t‖ = ‖digitTrigFactor b d t‖ := by
  rw [digitTrigFactor_reflect hdb, norm_mul, CircleMethod.norm_stdExp, one_mul,
    norm_digitTrigFactor_neg]

/-- Consecutive-phase cosine identity `‖1 + e(t)‖ = 2 * |cos (π t)|`. -/
theorem norm_one_add_stdExp (t : ℝ) :
    ‖1 + CircleMethod.stdExp t‖ = 2 * |Real.cos (Real.pi * t)| := by
  let θ : ℝ := Real.pi * t
  have hfac : 1 + CircleMethod.stdExp t =
      Complex.exp ((θ : ℂ) * Complex.I) * ((2 * Real.cos θ : ℝ) : ℂ) := by
    have hsum : Complex.exp (-(θ : ℂ) * Complex.I) + Complex.exp ((θ : ℂ) * Complex.I) =
        ((2 * Real.cos θ : ℝ) : ℂ) := by
      have hneg : (-(θ : ℂ) : ℂ) = ((-θ : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hneg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    calc
      1 + CircleMethod.stdExp t
        = Complex.exp 0 + Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) := by
            rw [Complex.exp_zero, CircleMethod.stdExp_def]
      _ = Complex.exp ((θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I) +
            Complex.exp ((θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I) := by
            congr 1
            · congr 1
              ring
            · congr 1
              dsimp only [θ]
              push_cast
              ring
      _ = Complex.exp ((θ : ℂ) * Complex.I) *
            (Complex.exp (-(θ : ℂ) * Complex.I) + Complex.exp ((θ : ℂ) * Complex.I)) := by
            rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
      _ = Complex.exp ((θ : ℂ) * Complex.I) * ((2 * Real.cos θ : ℝ) : ℂ) := by
            rw [hsum]
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]

private lemma norm_digitTrigFactor_le_of_four_le {b d : ℕ} (hb : 4 ≤ b) (hdb : d < b) (t : ℝ) :
    ‖digitTrigFactor b d t‖ ≤ ((b - 3 : ℕ) : ℝ) + 2 * |Real.cos (Real.pi * t)| := by
  let r₀ : ℕ := if d < 2 then 2 else 0
  let R : Finset ℕ := (Finset.range b).erase d
  let P : Finset ℕ := {r₀, r₀ + 1}
  have hr₀_mem : r₀ ∈ R := by
    dsimp only [R, r₀]
    split_ifs with hd2
    · exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    · exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  have hr₁_mem : r₀ + 1 ∈ R := by
    dsimp only [R, r₀]
    split_ifs with hd2
    · exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    · exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  have hP_sub : P ⊆ R := by
    intro x hx
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hr₀_mem
    · exact hr₁_mem
  have hP_card : P.card = 2 := Finset.card_pair (by omega)
  have hR_card : R.card = b - 1 := card_range_erase_of_lt hdb
  have hsdiff_card : (R \ P).card = b - 3 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hP_sub, hP_card, hR_card]
    omega
  have hsplit : (∑ r ∈ R, CircleMethod.stdExp ((r : ℝ) * t)) =
      (∑ r ∈ P, CircleMethod.stdExp ((r : ℝ) * t)) +
        ∑ r ∈ R \ P, CircleMethod.stdExp ((r : ℝ) * t) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hP_sub]
  have hpair_norm : ‖∑ r ∈ P, CircleMethod.stdExp ((r : ℝ) * t)‖ =
      2 * |Real.cos (Real.pi * t)| := by
    have hp_sum : (∑ r ∈ P, CircleMethod.stdExp ((r : ℝ) * t)) =
        CircleMethod.stdExp ((r₀ : ℝ) * t) * (1 + CircleMethod.stdExp t) := by
      dsimp only [P]
      rw [Finset.sum_pair (by omega), mul_add, mul_one, ← CircleMethod.stdExp_add]
      congr 2
      push_cast
      ring
    rw [hp_sum, norm_mul, CircleMethod.norm_stdExp, one_mul, norm_one_add_stdExp]
  have hrem_norm : ‖∑ r ∈ R \ P, CircleMethod.stdExp ((r : ℝ) * t)‖ ≤ ((b - 3 : ℕ) : ℝ) := by
    rw [← hsdiff_card]
    exact norm_sum_stdExp_le_card (R \ P) t
  rw [digitTrigFactor_def]
  change ‖∑ r ∈ R, CircleMethod.stdExp ((r : ℝ) * t)‖ ≤ _
  rw [hsplit]
  calc
    ‖(∑ r ∈ P, CircleMethod.stdExp ((r : ℝ) * t)) +
        ∑ r ∈ R \ P, CircleMethod.stdExp ((r : ℝ) * t)‖
      ≤ ‖∑ r ∈ P, CircleMethod.stdExp ((r : ℝ) * t)‖ +
          ‖∑ r ∈ R \ P, CircleMethod.stdExp ((r : ℝ) * t)‖ := norm_add_le _ _
    _ ≤ 2 * |Real.cos (Real.pi * t)| + ((b - 3 : ℕ) : ℝ) := by linarith
    _ = ((b - 3 : ℕ) : ℝ) + 2 * |Real.cos (Real.pi * t)| := add_comm _ _

/-- Base-`10` adjacent-digit trigonometric bound: for every decimal digit `d < 10` and every
`t : ℝ`, pairing two consecutive surviving digits yields
`‖digitTrigFactor 10 d t‖ ≤ 7 + 2 * |Real.cos (Real.pi * t)|`. -/
theorem norm_digitTrigFactor_ten_le {d : ℕ} (hd : d < 10) (t : ℝ) :
    ‖digitTrigFactor 10 d t‖ ≤ 7 + 2 * |Real.cos (Real.pi * t)| := by
  simpa using norm_digitTrigFactor_le_of_four_le (b := 10) (by decide) hd t

/-- Strict decimal minor-arc saving: for every `d < 10` and every non-integer `t : ℝ`
(`∀ m : ℤ, t ≠ m`), `‖digitTrigFactor 10 d t‖ < 9`. -/
theorem norm_digitTrigFactor_ten_lt_nine {d : ℕ} (hd : d < 10) {t : ℝ}
    (ht : ∀ m : ℤ, t ≠ m) :
    ‖digitTrigFactor 10 d t‖ < 9 := by
  have hcos_lt : |Real.cos (Real.pi * t)| < 1 := by
    refine lt_of_le_of_ne (Real.abs_cos_le_one (Real.pi * t)) fun habs ↦ ?_
    have hcos_sq : Real.cos (Real.pi * t) ^ 2 = 1 := by
      rw [← sq_abs, habs, one_pow]
    have hsin_sq : Real.sin (Real.pi * t) ^ 2 = 0 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    have hsin_zero : Real.sin (Real.pi * t) = 0 := sq_eq_zero_iff.mp hsin_sq
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin_zero
    have htm : t = m := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      linarith
    exact ht m htm
  linarith [norm_digitTrigFactor_ten_le hd t]

private lemma stdExp_half_eq_neg_one : CircleMethod.stdExp (1 / 2) = -1 := by
  rw [CircleMethod.stdExp_def]
  have harg : (2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ)) = (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_pi_mul_I]

/-- Concrete decimal witnesses for `b = 10, d = 7`: exact midpoint evaluation
`digitTrigFactor 10 7 (1 / 2) = 1` (`‖digitTrigFactor 10 7 (1 / 2)‖ = 1 < 9`), together with
strict saving `‖digitTrigFactor 10 7 t‖ < 9` at every non-integer frequency `t`. -/
theorem digitTrigFactor_ten_seven_eval :
    digitTrigFactor 10 7 (1 / 2) = 1 ∧
      ‖digitTrigFactor 10 7 (1 / 2)‖ = 1 ∧
      ∀ t : ℝ, (∀ m : ℤ, t ≠ m) → ‖digitTrigFactor 10 7 t‖ < 9 := by
  have hhalf : digitTrigFactor 10 7 (1 / 2) = 1 := by
    rw [digitTrigFactor_def]
    have hpow : ∀ r : ℕ, CircleMethod.stdExp ((r : ℝ) * (1 / 2)) = (-1 : ℂ) ^ r := fun r ↦ by
      rw [CircleMethod.stdExp_nat_mul, stdExp_half_eq_neg_one]
    simp_rw [hpow]
    rw [Finset.sum_erase_eq_sub (Finset.mem_range.mpr (by decide : 7 < 10))]
    norm_num [Finset.sum_range_succ]
  refine ⟨hhalf, ?_, fun t ht ↦ norm_digitTrigFactor_ten_lt_nine (by decide) ht⟩
  rw [hhalf, norm_one]

end Nat.RestrictedDigits.FourierProduct
