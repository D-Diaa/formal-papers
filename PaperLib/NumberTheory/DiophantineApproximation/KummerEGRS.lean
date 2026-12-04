module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Set.Finite.Basic

import PaperLib.Dynamics.Torus.KroneckerApprox
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Interval.Finset.Basic

/-!
# Base-$g$ Digit Patterns, Kummer Bounds for Central Binomial Coefficients, and the EGRS Theorem

This module develops reusable infrastructure for base-$g$ digit bounds, Kummer's valuation theory
for central binomial coefficients, and a constructive proof of the Erdős–Graham–Ruzsa–Straus
simultaneous small-digit theorem:

1. **Base-$g$ digit thresholds, counts, and low-order perturbation stability**:
   `PaperLib.Nat.HasSmallDigits`, `PaperLib.Nat.countDigitsGe`, range-card and zero-count
   characterizations, and preservation of base-$g$ digits above position `ℓ` under additions
   `< g ^ ℓ` when the digit at position `ℓ` is at most `g - 2`.
2. **Kummer's criterion and two-sided valuation bounds for `Nat.centralBinom`**:
   exact carry-count identity `PaperLib.Nat.factorization_centralBinom_eq_card_carries`, sharp
   two-sided digit-count bounds `(p + 1) / 2` (lower) and `p / 2` (upper), exact prime
   divisibility and coprimality criteria `PaperLib.Nat.prime_dvd_centralBinom_iff` and
   `PaperLib.Nat.coprime_prime_centralBinom_iff`, and concrete strict-gap witnesses.
3. **Constructive proof of the Erdős–Graham–Ruzsa–Straus theorem**:
   nested digit-prefix intervals, balance and overlap stepping invariants,
   starting-pair construction via rational commensurability or Kronecker Diophantine approximation
   (`UnitAddTorus.exists_nat_ge_abs_mul_sub_sub_lt_of_isNonResonantModZ`), the main infinity
   theorems `PaperLib.Nat.erdos_graham_ruzsa_straus_hasSmallDigits` and
   `PaperLib.Nat.erdos_graham_ruzsa_straus`, positive witnesses, and the boundary sharpness
   counterexample `PaperLib.Nat.not_erdos_graham_ruzsa_straus_boundary` at `κ₁ = 1 / g₁`.

## Main declarations

- `PaperLib.Nat.HasSmallDigits`, `PaperLib.Nat.hasSmallDigits_def`,
  `PaperLib.Nat.hasSmallDigits_iff`, `PaperLib.Nat.hasSmallDigits_zero`,
  `PaperLib.Nat.hasSmallDigits_mono`, `PaperLib.Nat.hasSmallDigits_base`,
  `PaperLib.Nat.hasSmallDigits_iff_forall_getD`, `PaperLib.Nat.hasSmallDigits_half_succ_iff`.
- `PaperLib.Nat.countDigitsGe`, `PaperLib.Nat.countDigitsGe_def`,
  `PaperLib.Nat.countDigitsGe_zero`, `PaperLib.Nat.countDigitsGe_le_length_digits`,
  `PaperLib.Nat.countDigitsGe_eq_card_filter_range`, `PaperLib.Nat.countDigitsGe_antitone`,
  `PaperLib.Nat.countDigitsGe_pos_iff`, `PaperLib.Nat.countDigitsGe_eq_zero_iff`,
  `PaperLib.Nat.countDigitsGe_eq_zero_iff_hasSmallDigits`.
- `PaperLib.Nat.mod_pow_succ_eq_mod_pow_add_getD_digits`,
  `PaperLib.Nat.div_pow_succ_add_of_getD_digits_le`,
  `PaperLib.Nat.getD_digits_add_eq_of_lt_pow`.
- `PaperLib.Nat.factorization_centralBinom_eq_card_carries`,
  `PaperLib.Nat.countDigitsGe_le_factorization_centralBinom`,
  `PaperLib.Nat.factorization_centralBinom_le_countDigitsGe`,
  `PaperLib.Nat.factorization_centralBinom_two_eq_countDigitsGe`,
  `PaperLib.Nat.prime_dvd_centralBinom_iff`, `PaperLib.Nat.coprime_prime_centralBinom_iff`,
  `PaperLib.Nat.prime_coprime_centralBinom_iff`,
  `PaperLib.Nat.hasSmallDigits_centralBinom_coprime`.
- `PaperLib.Nat.erdos_graham_ruzsa_straus_hasSmallDigits`,
  `PaperLib.Nat.erdos_graham_ruzsa_straus`,
  `PaperLib.Nat.not_erdos_graham_ruzsa_straus_boundary`.
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-! ### Base-$g$ Digit Thresholds, Counts, and Perturbation Stability -/

/-- A natural number `n` has base-`g` digits strictly below `t`. -/
def HasSmallDigits (g t n : ℕ) : Prop :=
  ∀ d ∈ g.digits n, d < t

/-- Definitional equality for `PaperLib.Nat.HasSmallDigits`. -/
theorem hasSmallDigits_def (g t n : ℕ) :
    HasSmallDigits g t n = (∀ d ∈ g.digits n, d < t) := by
  rfl

/-- Unfolding characterization of `PaperLib.Nat.HasSmallDigits`. -/
theorem hasSmallDigits_iff {g t n : ℕ} :
    HasSmallDigits g t n ↔ ∀ d ∈ g.digits n, d < t := by
  exact Iff.rfl

/-- Zero has empty base-`g` digit list, hence satisfies `HasSmallDigits g t 0`. -/
theorem hasSmallDigits_zero (g t : ℕ) : HasSmallDigits g t 0 := by
  simp [hasSmallDigits_iff]

/-- Monotonicity of `PaperLib.Nat.HasSmallDigits` in the upper digit bound `t`. -/
theorem hasSmallDigits_mono {g t₁ t₂ n : ℕ} (ht : t₁ ≤ t₂) (h : HasSmallDigits g t₁ n) :
    HasSmallDigits g t₂ n :=
  fun d hd ↦ lt_of_lt_of_le (h d hd) ht

/-- Every natural number has all base-`g` digits strictly below `g` when `1 < g`. -/
theorem hasSmallDigits_base {g n : ℕ} (hg : 1 < g) : HasSmallDigits g g n :=
  fun _ hd ↦ Nat.digits_lt_base hg hd

/-- Positional characterization of `PaperLib.Nat.HasSmallDigits` via `List.getD` when `0 < t`. -/
theorem hasSmallDigits_iff_forall_getD {g t n : ℕ} (ht : 0 < t) :
    HasSmallDigits g t n ↔ ∀ k : ℕ, (g.digits n).getD k 0 < t := by
  rw [hasSmallDigits_iff]
  constructor
  · intro h k
    by_cases hk : k < (g.digits n).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact h _ (List.getElem_mem hk)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk),
        Option.getD_none]
      exact ht
  · intro h d hd
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
    have hk' := h k
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hk'

/-- Equivalence between `HasSmallDigits p ((p + 1) / 2) n` and `2 * d < p` for every digit. -/
theorem hasSmallDigits_half_succ_iff {p n : ℕ} :
    HasSmallDigits p ((p + 1) / 2) n ↔ ∀ d ∈ p.digits n, 2 * d < p := by
  rw [hasSmallDigits_iff]
  constructor <;> intro h d hd
  · have := h d hd
    omega
  · have := h d hd
    omega

/-- The number of base-`g` digits of `n` that are at least `t`. -/
def countDigitsGe (g t n : ℕ) : ℕ :=
  ((g.digits n).filter fun d ↦ decide (t ≤ d)).length

/-- Definitional equality for `PaperLib.Nat.countDigitsGe`. -/
theorem countDigitsGe_def (g t n : ℕ) :
    countDigitsGe g t n = ((g.digits n).filter fun d ↦ decide (t ≤ d)).length := by
  rfl

/-- Zero has no base-`g` digits, so `countDigitsGe g t 0 = 0`. -/
@[simp, grind =]
theorem countDigitsGe_zero (g t : ℕ) : countDigitsGe g t 0 = 0 := by
  simp [countDigitsGe_def]

/-- `countDigitsGe g t n` is at most the number of base-`g` digits of `n`. -/
theorem countDigitsGe_le_length_digits (g t n : ℕ) :
    countDigitsGe g t n ≤ (g.digits n).length :=
  List.length_filter_le _ _

private theorem list_length_filter_ge_eq_card_range (L : List ℕ) (t : ℕ) :
    (L.filter fun d ↦ decide (t ≤ d)).length =
      ((Finset.range L.length).filter fun i ↦ t ≤ L.getD i 0).card := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons, List.length_cons, Finset.card_filter, Finset.sum_range_succ']
    rw [Finset.card_filter] at ih
    simp only [List.getD_cons_zero, List.getD_cons_succ, ← ih]
    by_cases hta : t ≤ a
    · simp only [hta, decide_true, ↓reduceIte, List.length_cons]
    · simp only [hta, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]

/-- Positional index-set formula for `PaperLib.Nat.countDigitsGe`. -/
theorem countDigitsGe_eq_card_filter_range (g t n : ℕ) :
    countDigitsGe g t n =
      ((Finset.range (g.digits n).length).filter fun i ↦ t ≤ (g.digits n).getD i 0).card :=
  list_length_filter_ge_eq_card_range (g.digits n) t

/-- Antitonicity of `PaperLib.Nat.countDigitsGe` in the threshold `t`. -/
theorem countDigitsGe_antitone {g n t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    countDigitsGe g t₂ n ≤ countDigitsGe g t₁ n := by
  rw [countDigitsGe_eq_card_filter_range, countDigitsGe_eq_card_filter_range]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨hi.1, ht.trans hi.2⟩

/-- `countDigitsGe g t n` is positive if and only if some base-`g` digit of `n` is at least `t`. -/
theorem countDigitsGe_pos_iff {g t n : ℕ} :
    0 < countDigitsGe g t n ↔ ∃ d ∈ g.digits n, t ≤ d := by
  rw [countDigitsGe_def, List.length_pos_iff_ne_nil, ne_eq, List.filter_eq_nil_iff]
  simp only [decide_eq_true_eq, not_forall, Classical.not_not]
  exact ⟨fun ⟨d, hd⟩ ↦ ⟨d, hd.1, hd.2⟩, fun ⟨d, hd⟩ ↦ ⟨d, hd.1, hd.2⟩⟩

/-- `countDigitsGe g t n` vanishes if and only if every base-`g` digit of `n` is below `t`. -/
theorem countDigitsGe_eq_zero_iff {g t n : ℕ} :
    countDigitsGe g t n = 0 ↔ ∀ d ∈ g.digits n, d < t := by
  rw [← Nat.pos_iff_ne_zero.not_left, countDigitsGe_pos_iff]
  push Not
  rfl

/-- Equivalence between `countDigitsGe g t n = 0` and `HasSmallDigits g t n`. -/
theorem countDigitsGe_eq_zero_iff_hasSmallDigits {g t n : ℕ} :
    countDigitsGe g t n = 0 ↔ HasSmallDigits g t n :=
  countDigitsGe_eq_zero_iff.trans hasSmallDigits_iff.symm

/-- Splitting `s % g ^ (ℓ + 1)` into `s % g ^ ℓ` and the `ℓ`-th base-`g` digit of `s`. -/
theorem mod_pow_succ_eq_mod_pow_add_getD_digits {g : ℕ} (hg : 2 ≤ g) (s ℓ : ℕ) :
    s % g ^ (ℓ + 1) = s % g ^ ℓ + (g.digits s).getD ℓ 0 * g ^ ℓ := by
  have hg_pos : 0 < g := by omega
  have hb_pos : 0 < g ^ ℓ := Nat.pow_pos hg_pos
  have hlt_pow : s % g ^ ℓ + (s / g ^ ℓ % g) * g ^ ℓ < g ^ (ℓ + 1) := by
    have hmod_b : s % g ^ ℓ < g ^ ℓ := Nat.mod_lt s hb_pos
    have hmod_g : s / g ^ ℓ % g + 1 ≤ g := Nat.mod_lt (s / g ^ ℓ) hg_pos
    calc
      s % g ^ ℓ + (s / g ^ ℓ % g) * g ^ ℓ
          < g ^ ℓ + (s / g ^ ℓ % g) * g ^ ℓ := by omega
      _ = (s / g ^ ℓ % g + 1) * g ^ ℓ := by ring
      _ ≤ g * g ^ ℓ := Nat.mul_le_mul_right (g ^ ℓ) hmod_g
      _ = g ^ (ℓ + 1) := by rw [Nat.pow_succ']
  have hdecomp :
      s = (s % g ^ ℓ + (s / g ^ ℓ % g) * g ^ ℓ) + g ^ (ℓ + 1) * (s / g ^ ℓ / g) := by
    calc
      s = s % g ^ ℓ + g ^ ℓ * (s / g ^ ℓ) := (Nat.mod_add_div s (g ^ ℓ)).symm
      _ = s % g ^ ℓ + g ^ ℓ * (s / g ^ ℓ % g + g * (s / g ^ ℓ / g)) := by
            rw [Nat.mod_add_div (s / g ^ ℓ) g]
      _ = (s % g ^ ℓ + (s / g ^ ℓ % g) * g ^ ℓ) + g ^ (ℓ + 1) * (s / g ^ ℓ / g) := by
            rw [Nat.pow_succ']
            ring
  rw [Nat.getD_digits s ℓ hg]
  conv_lhs => rw [hdecomp]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_pow]

/-- Low-order perturbation `r < g ^ ℓ` does not affect `(r + s) / g ^ (ℓ + 1)` when the `ℓ`-th
base-`g` digit of `s` is at most `g - 2`. -/
theorem div_pow_succ_add_of_getD_digits_le {g r s ℓ : ℕ} (hg : 2 ≤ g) (hr : r < g ^ ℓ)
    (hd : (g.digits s).getD ℓ 0 ≤ g - 2) :
    (r + s) / g ^ (ℓ + 1) = s / g ^ (ℓ + 1) := by
  have hg_pos : 0 < g := by omega
  have hpow_pos : 0 < g ^ (ℓ + 1) := Nat.pow_pos hg_pos
  have hlt : r + s % g ^ (ℓ + 1) < g ^ (ℓ + 1) := by
    rw [mod_pow_succ_eq_mod_pow_add_getD_digits hg s ℓ]
    have hs_mod : s % g ^ ℓ < g ^ ℓ := Nat.mod_lt s (Nat.pow_pos hg_pos)
    have hmul : (g.digits s).getD ℓ 0 * g ^ ℓ ≤ (g - 2) * g ^ ℓ :=
      Nat.mul_le_mul_right (g ^ ℓ) hd
    have h2 : 2 + (g - 2) = g := by omega
    calc
      r + (s % g ^ ℓ + (g.digits s).getD ℓ 0 * g ^ ℓ)
          < g ^ ℓ + (g ^ ℓ + (g - 2) * g ^ ℓ) := by omega
      _ = (2 + (g - 2)) * g ^ ℓ := by ring
      _ = g * g ^ ℓ := by rw [h2]
      _ = g ^ (ℓ + 1) := by rw [Nat.pow_succ']
  have hs_decomp : s = s % g ^ (ℓ + 1) + g ^ (ℓ + 1) * (s / g ^ (ℓ + 1)) :=
    (Nat.mod_add_div s (g ^ (ℓ + 1))).symm
  conv_lhs =>
    rw [hs_decomp, ← add_assoc, Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hlt, zero_add]

/-- Adding `r < g ^ ℓ` preserves every base-`g` digit of `s` at index `k > ℓ`, provided the `ℓ`-th
digit of `s` is at most `g - 2`. -/
theorem getD_digits_add_eq_of_lt_pow {g r s ℓ k : ℕ} (hg : 2 ≤ g) (hr : r < g ^ ℓ)
    (hd : (g.digits s).getD ℓ 0 ≤ g - 2) (hk : ℓ < k) :
    (g.digits (r + s)).getD k 0 = (g.digits s).getD k 0 := by
  have hk_split : k = (ℓ + 1) + (k - (ℓ + 1)) := by omega
  rw [Nat.getD_digits (r + s) k hg, Nat.getD_digits s k hg]
  conv_lhs => rw [hk_split, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  rw [div_pow_succ_add_of_getD_digits_le hg hr hd]
  conv_rhs => rw [hk_split, Nat.pow_add, ← Nat.div_div_eq_div_mul]

/-! ### Kummer's Criterion and Two-Sided Valuation Bounds for Central Binomial Coefficients -/

/-- Kummer's carry-count formula for the `p`-adic valuation of the `n`-th central binomial
coefficient `Nat.centralBinom n = (2 * n).choose n`, restricted to `1 ≤ i ≤ (p.digits n).length`. -/
theorem factorization_centralBinom_eq_card_carries {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (Nat.centralBinom n).factorization p =
      ((Finset.Ico 1 ((p.digits n).length + 1)).filter fun i ↦ p ^ i ≤ 2 * (n % p ^ i)).card := by
  have hlog : Nat.log p (n + n) < (p.digits n).length + 1 := by
    by_cases hn : n = 0
    · simp [hn]
    · rw [Nat.log_lt_iff_lt_pow hp.one_lt (by omega)]
      have hn_lt : n < p ^ (p.digits n).length := Nat.lt_base_pow_length_digits hp.one_lt
      have h2p : 2 ≤ p := hp.two_le
      calc
        n + n = 2 * n := (two_mul n).symm
        _ < 2 * p ^ (p.digits n).length := by omega
        _ ≤ p * p ^ (p.digits n).length := Nat.mul_le_mul_right _ h2p
        _ = p ^ ((p.digits n).length + 1) := by rw [Nat.pow_succ']
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  simp only [two_mul]

/-- Lower Kummer digit-count bound: every base-`p` digit of `n` at least `(p + 1) / 2` generates
a carry in `n + n`, so `countDigitsGe p ((p + 1) / 2) n ≤ (Nat.centralBinom n).factorization p`. -/
theorem countDigitsGe_le_factorization_centralBinom {p : ℕ} (hp : p.Prime) (n : ℕ) :
    countDigitsGe p ((p + 1) / 2) n ≤ (Nat.centralBinom n).factorization p := by
  rw [countDigitsGe_eq_card_filter_range, factorization_centralBinom_eq_card_carries hp n]
  refine Finset.card_le_card_of_injOn (fun j ↦ j + 1) ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [mod_pow_succ_eq_mod_pow_add_getD_digits hp.two_le n j]
    have hp_le : p ≤ 2 * (p.digits n).getD j 0 := by omega
    calc
      p ^ (j + 1) = p * p ^ j := by rw [Nat.pow_succ']
      _ ≤ (2 * (p.digits n).getD j 0) * p ^ j := Nat.mul_le_mul_right _ hp_le
      _ = 2 * ((p.digits n).getD j 0 * p ^ j) := by ring
      _ ≤ 2 * (n % p ^ j + (p.digits n).getD j 0 * p ^ j) :=
            Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
  · intro j₁ _ j₂ _ h
    exact Nat.succ.inj h

/-- Upper Kummer digit-count bound: any carry at position `j + 1` in `n + n` forces the `j`-th
base-`p` digit of `n` to be at least `p / 2`, so
`(Nat.centralBinom n).factorization p ≤ countDigitsGe p (p / 2) n`. -/
theorem factorization_centralBinom_le_countDigitsGe {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (Nat.centralBinom n).factorization p ≤ countDigitsGe p (p / 2) n := by
  rw [factorization_centralBinom_eq_card_carries hp n, countDigitsGe_eq_card_filter_range]
  refine Finset.card_le_card_of_injOn (fun i ↦ i - 1) ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hi ⊢
    rcases hi with ⟨⟨hi1, hi_len⟩, hcarry⟩
    refine ⟨by omega, ?_⟩
    by_contra hlt
    have h2d : 2 * (p.digits n).getD (i - 1) 0 + 2 ≤ p := by omega
    have hi_eq : i = (i - 1) + 1 := by omega
    rw [hi_eq, mod_pow_succ_eq_mod_pow_add_getD_digits hp.two_le n (i - 1)] at hcarry
    have hmod_lt : n % p ^ (i - 1) < p ^ (i - 1) := Nat.mod_lt n (Nat.pow_pos hp.pos)
    have hupper :
        2 * (n % p ^ (i - 1) + (p.digits n).getD (i - 1) 0 * p ^ (i - 1)) < p ^ ((i - 1) + 1) := by
      calc
        2 * (n % p ^ (i - 1) + (p.digits n).getD (i - 1) 0 * p ^ (i - 1))
            = 2 * (n % p ^ (i - 1)) + (2 * (p.digits n).getD (i - 1) 0) * p ^ (i - 1) := by ring
        _ < 2 * p ^ (i - 1) + (2 * (p.digits n).getD (i - 1) 0) * p ^ (i - 1) := by omega
        _ = (2 * (p.digits n).getD (i - 1) 0 + 2) * p ^ (i - 1) := by ring
        _ ≤ p * p ^ (i - 1) := Nat.mul_le_mul_right _ h2d
        _ = p ^ ((i - 1) + 1) := by rw [Nat.pow_succ']
    exact Nat.not_le_of_gt hupper hcarry
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hi₁ hi₂
    dsimp only at h
    omega

/-- At `p = 2`, the lower and upper Kummer digit-count bounds coincide and evaluate
`(Nat.centralBinom n).factorization 2` to the binary digit-`1` count `countDigitsGe 2 1 n`. -/
theorem factorization_centralBinom_two_eq_countDigitsGe (n : ℕ) :
    (Nat.centralBinom n).factorization 2 = countDigitsGe 2 1 n := by
  have hlo := countDigitsGe_le_factorization_centralBinom Nat.prime_two n
  have hhi := factorization_centralBinom_le_countDigitsGe Nat.prime_two n
  norm_num at hlo hhi
  exact le_antisymm hhi hlo

private theorem two_mul_mod_pow_lt_of_forall_two_mul_lt {p n : ℕ} (hp : p.Prime)
    (h : ∀ d ∈ p.digits n, 2 * d < p) (i : ℕ) :
    2 * (n % p ^ i) < p ^ i := by
  induction i with
  | zero =>
    simp [Nat.mod_one]
  | succ i ih =>
    rw [mod_pow_succ_eq_mod_pow_add_getD_digits hp.two_le n i]
    have hd : 2 * (p.digits n).getD i 0 < p := by
      by_cases hi : i < (p.digits n).length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact h _ (List.getElem_mem hi)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
          Option.getD_none]
        simpa using hp.pos
    have hd1 : 2 * (p.digits n).getD i 0 + 1 ≤ p := by omega
    calc
      2 * (n % p ^ i + (p.digits n).getD i 0 * p ^ i)
          = 2 * (n % p ^ i) + (2 * (p.digits n).getD i 0) * p ^ i := by ring
      _ < p ^ i + (2 * (p.digits n).getD i 0) * p ^ i := Nat.add_lt_add_right ih _
      _ = (2 * (p.digits n).getD i 0 + 1) * p ^ i := by ring
      _ ≤ p * p ^ i := Nat.mul_le_mul_right _ hd1
      _ = p ^ (i + 1) := by rw [Nat.pow_succ']

/-- **Kummer's divisibility criterion for central binomial coefficients**: for prime `p`,
`p ∣ Nat.centralBinom n` if and only if some base-`p` digit `d` of `n` satisfies `p ≤ 2 * d`. -/
theorem prime_dvd_centralBinom_iff {p : ℕ} (hp : p.Prime) (n : ℕ) :
    p ∣ Nat.centralBinom n ↔ ∃ d ∈ p.digits n, p ≤ 2 * d := by
  constructor
  · intro hdvd
    by_contra hno
    push Not at hno
    have hcarries :
        (Nat.centralBinom n).factorization p = 0 := by
      rw [factorization_centralBinom_eq_card_carries hp n, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro i _
      exact Nat.not_le_of_gt (two_mul_mod_pow_lt_of_forall_two_mul_lt hp hno i)
    have h1 : 1 ≤ (Nat.centralBinom n).factorization p :=
      (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mp hdvd
    omega
  · rintro ⟨d, hd, hpd⟩
    have hcnt : 0 < countDigitsGe p ((p + 1) / 2) n :=
      countDigitsGe_pos_iff.mpr ⟨d, hd, by omega⟩
    have h1 : 1 ≤ (Nat.centralBinom n).factorization p :=
      lt_of_lt_of_le hcnt (countDigitsGe_le_factorization_centralBinom hp n)
    exact (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mpr h1

/-- Contrapositive form of Kummer's criterion: for prime `p`, `p ∤ Nat.centralBinom n` if and
only if every base-`p` digit `d` of `n` satisfies `2 * d < p`. -/
theorem coprime_prime_centralBinom_iff {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬ p ∣ Nat.centralBinom n ↔ ∀ d ∈ p.digits n, 2 * d < p := by
  rw [prime_dvd_centralBinom_iff hp n]
  push Not
  rfl

/-- Coprimality form of Kummer's criterion for `Nat.centralBinom n`. -/
theorem prime_coprime_centralBinom_iff {p : ℕ} (hp : p.Prime) (n : ℕ) :
    Nat.Coprime p (Nat.centralBinom n) ↔ ∀ d ∈ p.digits n, 2 * d < p := by
  rw [hp.coprime_iff_not_dvd]
  exact coprime_prime_centralBinom_iff hp n

/-- Real-threshold form of Kummer's coprimality criterion for `Nat.centralBinom n`. -/
theorem hasSmallDigits_centralBinom_coprime {p : ℕ} (hp : p.Prime) (n : ℕ)
    (h : ∀ d ∈ p.digits n, (d : ℝ) < (p : ℝ) / 2) :
    Nat.Coprime p (Nat.centralBinom n) := by
  refine (prime_coprime_centralBinom_iff hp n).mpr fun d hd ↦ ?_
  have hreal : ((2 * d : ℕ) : ℝ) < (p : ℝ) := by
    push_cast
    linarith [h d hd]
  exact_mod_cast hreal

/-- Strict lower-bound gap witness at `p = 3, n = 5 = (12)_3`:
`countDigitsGe 3 2 5 = 1 < 2 = (Nat.centralBinom 5).factorization 3 = countDigitsGe 3 1 5`. -/
private theorem centralBinom_three_five_witness :
    (Nat.centralBinom 5).factorization 3 = 2 ∧
      countDigitsGe 3 2 5 = 1 ∧ countDigitsGe 3 1 5 = 2 := by
  have hcb : Nat.centralBinom 5 = 252 := by decide
  have hfac : (252 : ℕ).factorization 3 = 2 := by
    have h252 : (252 : ℕ) = 3 ^ 2 * 28 := by norm_num
    rw [h252, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
  refine ⟨hcb ▸ hfac, ?_, ?_⟩ <;> simp [countDigitsGe_def]

/-- Strict lower-bound gap witness at `p = 3, n = 14 = (112)_3`:
`countDigitsGe 3 2 14 = 1 < 3 = (Nat.centralBinom 14).factorization 3 = countDigitsGe 3 1 14`. -/
private theorem centralBinom_three_fourteen_witness :
    (Nat.centralBinom 14).factorization 3 = 3 ∧
      countDigitsGe 3 2 14 = 1 ∧ countDigitsGe 3 1 14 = 3 := by
  have hfac : (Nat.centralBinom 14).factorization 3 = 3 := by
    rw [factorization_centralBinom_eq_card_carries Nat.prime_three 14]
    decide
  refine ⟨hfac, ?_, ?_⟩ <;> simp [countDigitsGe_def]

/-- Double strict-gap witness at `p = 3, n = 16 = (121)_3`: `countDigitsGe 3 2 16 = 1`,
`(Nat.centralBinom 16).factorization 3 = 2`, and `countDigitsGe 3 1 16 = 3`. -/
private theorem centralBinom_three_sixteen_witness :
    (Nat.centralBinom 16).factorization 3 = 2 ∧
      countDigitsGe 3 2 16 = 1 ∧ countDigitsGe 3 1 16 = 3 := by
  have hfac : (Nat.centralBinom 16).factorization 3 = 2 := by
    rw [factorization_centralBinom_eq_card_carries Nat.prime_three 16]
    decide
  refine ⟨hfac, ?_, ?_⟩ <;> simp [countDigitsGe_def]

/-- Coprime upper-bound gap witness at `p = 3, n = 4 = (11)_3`: `3 ∤ Nat.centralBinom 4 = 70` and
`0 = (Nat.centralBinom 4).factorization 3 < 2 = countDigitsGe 3 1 4`. -/
private theorem centralBinom_three_four_witness :
    Nat.Coprime 3 (Nat.centralBinom 4) ∧
      (Nat.centralBinom 4).factorization 3 = 0 ∧ countDigitsGe 3 1 4 = 2 := by
  have hcb : Nat.centralBinom 4 = 70 := by decide
  refine ⟨hcb ▸ by decide, ?_, ?_⟩
  · rw [hcb, Nat.factorization_eq_zero_of_not_dvd (by decide)]
  · simp [countDigitsGe_def]

/-! ### Constructive Proof of the Erdős–Graham–Ruzsa–Straus Theorem -/

/-- Width `s * ∑_{i < u} g^i` of a level-`u` base-`g` digit-prefix interval with digit bound `s`. -/
private def egrsWidth (g s u : ℕ) : ℕ :=
  s * ∑ i ∈ Finset.range u, g ^ i

/-- Definitional equality for `egrsWidth`. -/
private theorem egrsWidth_def (g s u : ℕ) :
    egrsWidth g s u = s * ∑ i ∈ Finset.range u, g ^ i :=
  rfl

/-- At level `0`, the digit-prefix interval has width `0`. -/
private theorem egrsWidth_zero (g s : ℕ) : egrsWidth g s 0 = 0 := by
  simp [egrsWidth_def]

/-- Inductive recurrence for `egrsWidth` at level `u + 1`. -/
private theorem egrsWidth_succ (g s u : ℕ) :
    egrsWidth g s (u + 1) = s * g ^ u + egrsWidth g s u := by
  simp only [egrsWidth_def, Finset.sum_range_succ, mul_add]
  ring

/-- Geometric sum identity `(g - 1) * ∑_{i < u} g^i = g ^ u - 1` for `1 ≤ g`. -/
private theorem sub_one_mul_geomSum_eq (g u : ℕ) (hg : 1 ≤ g) :
    (g - 1) * ∑ i ∈ Finset.range u, g ^ i = g ^ u - 1 := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.pow_succ']
    have hpow : 1 ≤ g ^ u := Nat.one_le_pow u g hg
    have hpow1 : 1 ≤ g * g ^ u := Nat.mul_pos hg hpow
    zify [hg, hpow, hpow1]
    ring

/-- Cleared-denominator identity for `egrsWidth`:
`(g - 1) * egrsWidth g s u = s * (g ^ u - 1)` when `1 ≤ g`. -/
private theorem sub_one_mul_egrsWidth (g s u : ℕ) (hg : 1 ≤ g) :
    (g - 1) * egrsWidth g s u = s * (g ^ u - 1) := by
  rw [egrsWidth_def, ← mul_assoc, mul_comm (g - 1) s, mul_assoc, sub_one_mul_geomSum_eq g u hg]

/-- For `2 ≤ g` and `s ≤ g - 1`, `egrsWidth g s u < g ^ u`. -/
private theorem egrsWidth_lt_pow {g s u : ℕ} (hg : 2 ≤ g) (hs : s ≤ g - 1) :
    egrsWidth g s u < g ^ u := by
  have h1 : 1 ≤ g := by omega
  have hpow : 1 ≤ g ^ u := Nat.one_le_pow u g h1
  calc
    egrsWidth g s u = s * ∑ i ∈ Finset.range u, g ^ i := rfl
    _ ≤ (g - 1) * ∑ i ∈ Finset.range u, g ^ i := Nat.mul_le_mul_right _ hs
    _ = g ^ u - 1 := sub_one_mul_geomSum_eq g u h1
    _ < g ^ u := by omega

/-- Closed endpoint pair `(m * g ^ u, m * g ^ u + egrsWidth g s u)` representing integers whose
base-`g` digits above `u` form `m` and whose bottom `u` digits are at most `s`. -/
private def egrsInterval (g s u m : ℕ) : ℕ × ℕ :=
  (m * g ^ u, m * g ^ u + egrsWidth g s u)

/-- Definitional equality for `egrsInterval`. -/
private theorem egrsInterval_def (g s u m : ℕ) :
    egrsInterval g s u m = (m * g ^ u, m * g ^ u + egrsWidth g s u) :=
  rfl

/-- At level `0`, `egrsInterval g s 0 m` collapses to the singleton interval `(m, m)`. -/
private theorem egrsInterval_zero (g s m : ℕ) : egrsInterval g s 0 m = (m, m) := by
  simp [egrsInterval_def, egrsWidth_zero]

/-- Each child interval `egrsInterval g s u (m * g + d)` (`d ≤ s`) lies inside
`egrsInterval g s (u + 1) m`. -/
private theorem egrsInterval_step_subinterval {g s u m d : ℕ} (hd : d ≤ s) :
    (egrsInterval g s (u + 1) m).1 ≤ (egrsInterval g s u (m * g + d)).1 ∧
      (egrsInterval g s u (m * g + d)).2 ≤ (egrsInterval g s (u + 1) m).2 := by
  simp only [egrsInterval_def, egrsWidth_succ]
  have hmul : (m * g + d) * g ^ u = m * g ^ (u + 1) + d * g ^ u := by
    rw [Nat.pow_succ]
    ring
  have hd_mul : d * g ^ u ≤ s * g ^ u := Nat.mul_le_mul_right _ hd
  omega

/-- Leftmost (`d = 0`) and rightmost (`d = s`) endpoints of child intervals match the parent. -/
private theorem egrsInterval_step_endpoints (g s u m : ℕ) :
    (egrsInterval g s u (m * g)).1 = (egrsInterval g s (u + 1) m).1 ∧
      (egrsInterval g s u (m * g + s)).2 = (egrsInterval g s (u + 1) m).2 := by
  simp only [egrsInterval_def, egrsWidth_succ, Nat.pow_succ']
  constructor <;> ring

/-- Overlap predicate for two closed `ℕ`-intervals represented as endpoint pairs `(lo, hi)`. -/
private def EgrsOverlap (I J : ℕ × ℕ) : Prop :=
  I.1 ≤ J.2 ∧ J.1 ≤ I.2

/-- Definitional equality for `EgrsOverlap`. -/
private theorem egrsOverlap_def (I J : ℕ × ℕ) : EgrsOverlap I J = (I.1 ≤ J.2 ∧ J.1 ≤ I.2) :=
  rfl

/-- Unfolding characterization of `EgrsOverlap`. -/
private theorem egrsOverlap_iff {I J : ℕ × ℕ} : EgrsOverlap I J ↔ I.1 ≤ J.2 ∧ J.1 ≤ I.2 :=
  Iff.rfl

/-- Symmetry of `EgrsOverlap`. -/
private theorem egrsOverlap_comm {I J : ℕ × ℕ} : EgrsOverlap I J ↔ EgrsOverlap J I :=
  and_comm

/-- Scale-balance invariant `(u = 0 ∨ g₁ ^ (u - 1) ≤ g₂ ^ v) ∧ (v = 0 ∨ g₂ ^ (v - 1) ≤ g₁ ^ u)`. -/
private def EgrsBalanced (g₁ g₂ u v : ℕ) : Prop :=
  (u = 0 ∨ g₁ ^ (u - 1) ≤ g₂ ^ v) ∧ (v = 0 ∨ g₂ ^ (v - 1) ≤ g₁ ^ u)

/-- Definitional equality for `EgrsBalanced`. -/
private theorem egrsBalanced_def (g₁ g₂ u v : ℕ) :
    EgrsBalanced g₁ g₂ u v =
      ((u = 0 ∨ g₁ ^ (u - 1) ≤ g₂ ^ v) ∧ (v = 0 ∨ g₂ ^ (v - 1) ≤ g₁ ^ u)) :=
  rfl

/-- Unfolding characterization of `EgrsBalanced`. -/
private theorem egrsBalanced_iff {g₁ g₂ u v : ℕ} :
    EgrsBalanced g₁ g₂ u v ↔
      (u = 0 ∨ g₁ ^ (u - 1) ≤ g₂ ^ v) ∧ (v = 0 ∨ g₂ ^ (v - 1) ≤ g₁ ^ u) :=
  Iff.rfl

/-- Symmetry of `EgrsBalanced`. -/
private theorem egrsBalanced_comm {g₁ g₂ u v : ℕ} :
    EgrsBalanced g₁ g₂ u v ↔ EgrsBalanced g₂ g₁ v u :=
  and_comm

private lemma egrs_gap_lt_width_add_two {g₁ g₂ s₁ s₂ u' v : ℕ}
    (hg₁ : 2 ≤ g₁) (hg₂ : 2 ≤ g₂) (hs₁ : s₁ ≤ g₁ - 1) (hs₂ : s₂ ≤ g₂ - 1)
    (hsum : (1 : ℝ) ≤ (s₁ : ℝ) / ((g₁ : ℝ) - 1) + (s₂ : ℝ) / ((g₂ : ℝ) - 1))
    (hbal : g₁ ^ u' ≤ g₂ ^ v) :
    ((g₁ : ℝ) ^ u') - (egrsWidth g₁ s₁ u' : ℝ) < (egrsWidth g₂ s₂ v : ℝ) + 2 := by
  have hg₁R : (0 : ℝ) < (g₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (g₁ : ℝ) := by exact_mod_cast hg₁
    linarith
  have hg₂R : (0 : ℝ) < (g₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (g₂ : ℝ) := by exact_mod_cast hg₂
    linarith
  let α₁ : ℝ := (s₁ : ℝ) / ((g₁ : ℝ) - 1)
  let α₂ : ℝ := (s₂ : ℝ) / ((g₂ : ℝ) - 1)
  have hα₁_nonneg : 0 ≤ α₁ := by positivity
  have hα₁_le : α₁ ≤ 1 := by
    rw [div_le_one hg₁R]
    have hs₁' : (s₁ : ℝ) ≤ ((g₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hs₁
    rwa [Nat.cast_sub (by omega : 1 ≤ g₁), Nat.cast_one] at hs₁'
  have hα₂_nonneg : 0 ≤ α₂ := by positivity
  have hα₂_le : α₂ ≤ 1 := by
    rw [div_le_one hg₂R]
    have hs₂' : (s₂ : ℝ) ≤ ((g₂ - 1 : ℕ) : ℝ) := by exact_mod_cast hs₂
    rwa [Nat.cast_sub (by omega : 1 ≤ g₂), Nat.cast_one] at hs₂'
  have hw₁ : (egrsWidth g₁ s₁ u' : ℝ) = α₁ * ((g₁ : ℝ) ^ u' - 1) := by
    have hmul := sub_one_mul_egrsWidth g₁ s₁ u' (by omega)
    have hpow₁ : 1 ≤ g₁ ^ u' := Nat.one_le_pow u' g₁ (by omega)
    have hmulR : ((g₁ : ℝ) - 1) * (egrsWidth g₁ s₁ u' : ℝ) = (s₁ : ℝ) * ((g₁ : ℝ) ^ u' - 1) := by
      have h' : (((g₁ - 1 : ℕ) : ℝ) * (egrsWidth g₁ s₁ u' : ℝ)) =
          ((s₁ : ℝ) * ((g₁ ^ u' - 1 : ℕ) : ℝ)) := by exact_mod_cast hmul
      rwa [Nat.cast_sub (by omega : 1 ≤ g₁), Nat.cast_sub hpow₁, Nat.cast_one,
        Nat.cast_pow] at h'
    dsimp [α₁]
    rw [div_mul_eq_mul_div, eq_div_iff hg₁R.ne']
    linarith
  have hw₂ : (egrsWidth g₂ s₂ v : ℝ) = α₂ * ((g₂ : ℝ) ^ v - 1) := by
    have hmul := sub_one_mul_egrsWidth g₂ s₂ v (by omega)
    have hpow₂ : 1 ≤ g₂ ^ v := Nat.one_le_pow v g₂ (by omega)
    have hmulR : ((g₂ : ℝ) - 1) * (egrsWidth g₂ s₂ v : ℝ) = (s₂ : ℝ) * ((g₂ : ℝ) ^ v - 1) := by
      have h' : (((g₂ - 1 : ℕ) : ℝ) * (egrsWidth g₂ s₂ v : ℝ)) =
          ((s₂ : ℝ) * ((g₂ ^ v - 1 : ℕ) : ℝ)) := by exact_mod_cast hmul
      rwa [Nat.cast_sub (by omega : 1 ≤ g₂), Nat.cast_sub hpow₂, Nat.cast_one,
        Nat.cast_pow] at h'
    dsimp [α₂]
    rw [div_mul_eq_mul_div, eq_div_iff hg₂R.ne']
    linarith
  have hpow_le : (g₁ : ℝ) ^ u' ≤ (g₂ : ℝ) ^ v := by exact_mod_cast hbal
  have hpow₂_ge : (1 : ℝ) ≤ (g₂ : ℝ) ^ v := by exact_mod_cast Nat.one_le_pow v g₂ (by omega)
  have hdiff_id :
      ((egrsWidth g₂ s₂ v : ℝ) + 2) - ((g₁ : ℝ) ^ u' - (egrsWidth g₁ s₁ u' : ℝ)) =
        (α₂ * (g₂ : ℝ) ^ v - (1 - α₁) * (g₁ : ℝ) ^ u') + (2 - α₁ - α₂) := by
    rw [hw₁, hw₂]
    ring
  have hterm1 : 0 ≤ α₂ * (g₂ : ℝ) ^ v - (1 - α₁) * (g₁ : ℝ) ^ u' := by
    have h1a : 1 - α₁ ≤ α₂ := by linarith
    have hpow₁_nn : (0 : ℝ) ≤ (g₁ : ℝ) ^ u' := by positivity
    nlinarith
  have hpos : 0 < ((egrsWidth g₂ s₂ v : ℝ) + 2) - ((g₁ : ℝ) ^ u' - (egrsWidth g₁ s₁ u' : ℝ)) := by
    rw [hdiff_id]
    by_cases hboth : α₁ = 1 ∧ α₂ = 1
    · rcases hboth with ⟨hα₁, hα₂⟩
      rw [hα₁, hα₂]
      linarith
    · have hlt2 : α₁ + α₂ < 2 := by
        rcases eq_or_lt_of_le hα₁_le with h1 | h1
        · rcases eq_or_lt_of_le hα₂_le with h2 | h2
          · exact False.elim (hboth ⟨h1, h2⟩)
          · linarith
        · linarith
      linarith
  linarith

/-- One-step overlap preservation on the left when `1 ≤ u` and `g₁ ^ (u - 1) ≤ g₂ ^ v`. -/
private theorem exists_egrs_step_left {g₁ g₂ s₁ s₂ u v m k : ℕ}
    (hg₁ : 2 ≤ g₁) (hg₂ : 2 ≤ g₂) (hs₁ : s₁ ≤ g₁ - 1) (hs₂ : s₂ ≤ g₂ - 1)
    (hsum : (1 : ℝ) ≤ (s₁ : ℝ) / ((g₁ : ℝ) - 1) + (s₂ : ℝ) / ((g₂ : ℝ) - 1))
    (hu : 1 ≤ u) (hbal : g₁ ^ (u - 1) ≤ g₂ ^ v)
    (hov : EgrsOverlap (egrsInterval g₁ s₁ u m) (egrsInterval g₂ s₂ v k)) :
    ∃ d ≤ s₁, EgrsOverlap (egrsInterval g₁ s₁ (u - 1) (m * g₁ + d)) (egrsInterval g₂ s₂ v k) := by
  by_contra hno
  push Not at hno
  let u' := u - 1
  have hu_eq : u = u' + 1 := by omega
  have hbal' : g₁ ^ u' ≤ g₂ ^ v := hbal
  have hov' : EgrsOverlap (egrsInterval g₁ s₁ (u' + 1) m) (egrsInterval g₂ s₂ v k) := by
    rwa [← hu_eq]
  let I : ℕ → ℕ × ℕ := fun d ↦ egrsInterval g₁ s₁ u' (m * g₁ + d)
  let J : ℕ × ℕ := egrsInterval g₂ s₂ v k
  have hgap := egrs_gap_lt_width_add_two hg₁ hg₂ hs₁ hs₂ hsum hbal'
  have hleft : ∀ d ≤ s₁, (I d).2 < J.1 := by
    intro d hd
    induction d with
    | zero =>
      have hno0 : ¬ EgrsOverlap (I 0) J := hno 0 (Nat.zero_le s₁)
      have hfst : (I 0).1 = (egrsInterval g₁ s₁ (u' + 1) m).1 := by
        simpa [I] using (egrsInterval_step_endpoints g₁ s₁ u' m).1
      have h1 : (I 0).1 ≤ J.2 := by
        rw [hfst]
        exact hov'.1
      by_contra hge
      exact hno0 ⟨h1, Nat.le_of_not_lt hge⟩
    | succ d ih =>
      have hd_lt : d ≤ s₁ := Nat.le_of_succ_le hd
      have hprev : (I d).2 < J.1 := ih hd_lt
      have hno_succ : ¬ EgrsOverlap (I (d + 1)) J := hno (d + 1) hd
      have hnext_le : (I (d + 1)).1 ≤ J.2 := by
        by_contra hgt
        have h1 : (I d).2 + 1 ≤ J.1 := hprev
        have h2 : J.2 + 1 ≤ (I (d + 1)).1 := Nat.lt_of_not_le hgt
        have hI_diff : ((I (d + 1)).1 : ℝ) - ((I d).2 : ℝ) =
            ((g₁ : ℝ) ^ u') - (egrsWidth g₁ s₁ u' : ℝ) := by
          simp only [I, egrsInterval_def]
          push_cast
          ring
        have hJ_diff : (J.2 : ℝ) - (J.1 : ℝ) = (egrsWidth g₂ s₂ v : ℝ) := by
          simp only [J, egrsInterval_def]
          push_cast
          ring
        have h1R : ((I d).2 : ℝ) + 1 ≤ (J.1 : ℝ) := by exact_mod_cast h1
        have h2R : (J.2 : ℝ) + 1 ≤ ((I (d + 1)).1 : ℝ) := by exact_mod_cast h2
        linarith
      by_contra hge
      exact hno_succ ⟨hnext_le, Nat.le_of_not_lt hge⟩
  have hlast : (I s₁).2 < J.1 := hleft s₁ (le_refl s₁)
  have hsnd : (I s₁).2 = (egrsInterval g₁ s₁ (u' + 1) m).2 :=
    (egrsInterval_step_endpoints g₁ s₁ u' m).2
  rw [hsnd] at hlast
  exact Nat.not_le_of_gt hlast hov'.2

private lemma forall_digits_le_mul_add {g s m d : ℕ} (hg : 2 ≤ g) (hs : s ≤ g - 1)
    (hm : ∀ x ∈ g.digits m, x ≤ s) (hd : d ≤ s) :
    ∀ x ∈ g.digits (m * g + d), x ≤ s := by
  rw [add_comm, mul_comm m g]
  by_cases hdm : d = 0 ∧ m = 0
  · rcases hdm with ⟨rfl, rfl⟩
    simp
  · have hne : d ≠ 0 ∨ m ≠ 0 := not_and_or.mp hdm
    have hd_lt : d < g := by omega
    rw [Nat.digits_add g (by omega : 1 < g) d m hd_lt hne]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hd
    · exact hm x hx'

/-- Constructive descent: from any balanced, overlapping pair of base-`g₁` and base-`g₂`
digit-prefix intervals whose prefix integers `m` and `k` satisfy the digit bounds `≤ s₁` and
`≤ s₂`, produce a common integer `n` inside the first interval satisfying both digit bounds. -/
private theorem exists_egrs_common_mem_of_overlap {g₁ g₂ s₁ s₂ : ℕ}
    (hg₁ : 2 ≤ g₁) (hg₂ : 2 ≤ g₂) (hs₁ : s₁ ≤ g₁ - 1) (hs₂ : s₂ ≤ g₂ - 1)
    (hsum : (1 : ℝ) ≤ (s₁ : ℝ) / ((g₁ : ℝ) - 1) + (s₂ : ℝ) / ((g₂ : ℝ) - 1)) :
    ∀ t u v m k : ℕ, u + v = t → EgrsBalanced g₁ g₂ u v →
      EgrsOverlap (egrsInterval g₁ s₁ u m) (egrsInterval g₂ s₂ v k) →
      (∀ d ∈ g₁.digits m, d ≤ s₁) → (∀ e ∈ g₂.digits k, e ≤ s₂) →
      ∃ n : ℕ, (egrsInterval g₁ s₁ u m).1 ≤ n ∧ n ≤ (egrsInterval g₁ s₁ u m).2 ∧
        (∀ d ∈ g₁.digits n, d ≤ s₁) ∧ (∀ e ∈ g₂.digits n, e ≤ s₂) := by
  intro t
  induction t with
  | zero =>
    intro u v m k huv _ hov hm hk
    have hu0 : u = 0 := by omega
    have hv0 : v = 0 := by omega
    subst hu0 hv0
    simp only [egrsInterval_zero, EgrsOverlap] at hov ⊢
    have hmk : m = k := le_antisymm hov.1 hov.2
    subst hmk
    exact ⟨m, le_refl m, le_refl m, hm, hk⟩
  | succ t ih =>
    intro u v m k huv hbal hov hm hk
    have hstepLeft : ∀ (hu : 1 ≤ u), g₁ ^ (u - 1) ≤ g₂ ^ v →
        EgrsBalanced g₁ g₂ (u - 1) v →
        ∃ n : ℕ, (egrsInterval g₁ s₁ u m).1 ≤ n ∧ n ≤ (egrsInterval g₁ s₁ u m).2 ∧
          (∀ d ∈ g₁.digits n, d ≤ s₁) ∧ (∀ e ∈ g₂.digits n, e ≤ s₂) := by
      intro hu hle hbal'
      obtain ⟨d, hd, hov'⟩ := exists_egrs_step_left hg₁ hg₂ hs₁ hs₂ hsum hu hle hov
      obtain ⟨n, hn1, hn2, hn_g1, hn_g2⟩ :=
        ih (u - 1) v (m * g₁ + d) k (by omega) hbal' hov'
          (forall_digits_le_mul_add hg₁ hs₁ hm hd) hk
      have hsub := egrsInterval_step_subinterval (g := g₁) (s := s₁) (u := u - 1) (m := m) hd
      have hu_eq : u - 1 + 1 = u := by omega
      rw [hu_eq] at hsub
      exact ⟨n, hsub.1.trans hn1, hn2.trans hsub.2, hn_g1, hn_g2⟩
    have hstepRight : ∀ (hv : 1 ≤ v), g₂ ^ (v - 1) ≤ g₁ ^ u →
        EgrsBalanced g₁ g₂ u (v - 1) →
        ∃ n : ℕ, (egrsInterval g₁ s₁ u m).1 ≤ n ∧ n ≤ (egrsInterval g₁ s₁ u m).2 ∧
          (∀ d ∈ g₁.digits n, d ≤ s₁) ∧ (∀ e ∈ g₂.digits n, e ≤ s₂) := by
      intro hv hle hbal'
      have hsum' : (1 : ℝ) ≤ (s₂ : ℝ) / ((g₂ : ℝ) - 1) + (s₁ : ℝ) / ((g₁ : ℝ) - 1) := by
        linarith
      obtain ⟨e, he, hov'⟩ := exists_egrs_step_left hg₂ hg₁ hs₂ hs₁ hsum' hv hle
        (egrsOverlap_comm.mp hov)
      exact ih u (v - 1) m (k * g₂ + e) (by omega) hbal' (egrsOverlap_comm.mp hov') hm
        (forall_digits_le_mul_add hg₂ hs₂ hk he)
    rcases Nat.eq_zero_or_pos v with rfl | hv_pos
    · have hu_pos : 1 ≤ u := by omega
      have hle : g₁ ^ (u - 1) ≤ g₂ ^ 0 := hbal.1.resolve_left (by omega)
      have hbal' : EgrsBalanced g₁ g₂ (u - 1) 0 := by
        refine ⟨?_, Or.inl rfl⟩
        by_cases hu1 : u - 1 = 0
        · exact Or.inl hu1
        · right
          calc
            g₁ ^ (u - 1 - 1) ≤ g₁ ^ (u - 1) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            _ ≤ g₂ ^ 0 := hle
      exact hstepLeft hu_pos hle hbal'
    · rcases Nat.eq_zero_or_pos u with rfl | hu_pos
      · have hle : g₂ ^ (v - 1) ≤ g₁ ^ 0 := hbal.2.resolve_left (by omega)
        have hbal' : EgrsBalanced g₁ g₂ 0 (v - 1) := by
          refine ⟨Or.inl rfl, ?_⟩
          by_cases hv1 : v - 1 = 0
          · exact Or.inl hv1
          · right
            calc
              g₂ ^ (v - 1 - 1) ≤ g₂ ^ (v - 1) :=
                Nat.pow_le_pow_right (by omega) (by omega)
              _ ≤ g₁ ^ 0 := hle
        exact hstepRight hv_pos hle hbal'
      · by_cases hcmp : g₂ ^ (v - 1) ≤ g₁ ^ (u - 1)
        · have hle : g₁ ^ (u - 1) ≤ g₂ ^ v := hbal.1.resolve_left (by omega)
          have hbal' : EgrsBalanced g₁ g₂ (u - 1) v := by
            refine ⟨?_, Or.inr hcmp⟩
            by_cases hu1 : u - 1 = 0
            · exact Or.inl hu1
            · right
              calc
                g₁ ^ (u - 1 - 1) ≤ g₁ ^ (u - 1) :=
                  Nat.pow_le_pow_right (by omega) (by omega)
                _ ≤ g₂ ^ v := hle
          exact hstepLeft hu_pos hle hbal'
        · have hle' : g₁ ^ (u - 1) ≤ g₂ ^ (v - 1) := Nat.le_of_lt (Nat.lt_of_not_le hcmp)
          have hle : g₂ ^ (v - 1) ≤ g₁ ^ u := hbal.2.resolve_left (by omega)
          have hbal' : EgrsBalanced g₁ g₂ u (v - 1) := by
            refine ⟨Or.inr hle', ?_⟩
            by_cases hv1 : v - 1 = 0
            · exact Or.inl hv1
            · right
              calc
                g₂ ^ (v - 1 - 1) ≤ g₂ ^ (v - 1) :=
                  Nat.pow_le_pow_right (by omega) (by omega)
                _ ≤ g₁ ^ u := hle
          exact hstepRight hv_pos hle hbal'

private lemma start_pair_of_pow_le_width {g₁ g₂ s₁ s₂ u v : ℕ}
    (hg₁ : 2 ≤ g₁) (hg₂ : 2 ≤ g₂) (hs₂ : s₂ ≤ g₂ - 1)
    (hlo : g₂ ^ (v - 1) ≤ g₁ ^ u) (hhi : g₁ ^ u ≤ egrsWidth g₂ s₂ v) :
    EgrsBalanced g₁ g₂ u v ∧
      EgrsOverlap (egrsInterval g₁ s₁ u 1) (egrsInterval g₂ s₂ v 0) := by
  have hw : egrsWidth g₂ s₂ v < g₂ ^ v := egrsWidth_lt_pow hg₂ hs₂
  have h1 : g₁ ^ (u - 1) ≤ g₂ ^ v := by
    calc
      g₁ ^ (u - 1) ≤ g₁ ^ u := Nat.pow_le_pow_right (by omega : 1 ≤ g₁) (by omega)
      _ ≤ egrsWidth g₂ s₂ v := hhi
      _ ≤ g₂ ^ v := hw.le
  refine ⟨⟨Or.inr h1, Or.inr hlo⟩, ?_⟩
  simp only [egrsInterval_def, EgrsOverlap, one_mul, zero_mul, zero_add]
  exact ⟨hhi, Nat.zero_le _⟩

private lemma isNonResonantModZ_const_of_irrational {θ : ℝ} (hθ : Irrational θ) :
    UnitAddTorus.IsNonResonantModZ (fun _ : Fin 1 ↦ θ) := by
  refine UnitAddTorus.isNonResonantModZ_of_linearIndependent_cons_one ?_
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  simp only [Fin.cons_zero, Rat.smul_def, mul_one] at hc
  have hc1 : c 1 = 0 := by
    by_contra h1
    have h1R : (c 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
    have hθ_eq : (c 1 : ℝ) * θ = -(c 0 : ℝ) := by
      have h01 : Fin.cons (α := fun _ ↦ ℝ) (1 : ℝ) (fun _ : Fin 1 ↦ θ) 1 = θ := by simp
      rw [h01] at hc
      linarith
    have hrat : θ = ((-c 0 / c 1 : ℚ) : ℝ) := by
      push_cast
      rw [eq_div_iff h1R]
      linarith
    exact hθ ⟨-c 0 / c 1, hrat.symm⟩
  have hc0 : c 0 = 0 := by
    rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hc
    exact Rat.cast_eq_zero.mp hc
  fin_cases i
  · exact hc0
  · exact hc1

/-- Finding arbitrarily large starting pairs `(u, v)` with `N ≤ g₁ ^ u`, `EgrsBalanced g₁ g₂ u v`,
and `EgrsOverlap (egrsInterval g₁ s₁ u 1) (egrsInterval g₂ s₂ v 0)`. -/
private theorem exists_egrs_start_pair {g₁ g₂ s₁ s₂ : ℕ}
    (hg₁ : 2 ≤ g₁) (hg₂ : 2 ≤ g₂) (hs₂_pos : 1 ≤ s₂) (hs₂_le : s₂ ≤ g₂ - 1)
    (N : ℕ) :
    ∃ u v : ℕ, N ≤ g₁ ^ u ∧ EgrsBalanced g₁ g₂ u v ∧
      EgrsOverlap (egrsInterval g₁ s₁ u 1) (egrsInterval g₂ s₂ v 0) := by
  have hg₁_gt1 : (1 : ℝ) < (g₁ : ℝ) := by exact_mod_cast (by omega : 1 < g₁)
  have hg₂_gt1 : (1 : ℝ) < (g₂ : ℝ) := by exact_mod_cast (by omega : 1 < g₂)
  have hlog₁_pos : 0 < Real.log (g₁ : ℝ) := Real.log_pos hg₁_gt1
  have hlog₂_pos : 0 < Real.log (g₂ : ℝ) := Real.log_pos hg₂_gt1
  have hg₁_pos : (0 : ℝ) < (g₁ : ℝ) := by linarith
  have hg₂_pos : (0 : ℝ) < (g₂ : ℝ) := by linarith
  by_cases hirr : Irrational (Real.log (g₁ : ℝ) / Real.log (g₂ : ℝ))
  · let θ : ℝ := Real.log (g₁ : ℝ) / Real.log (g₂ : ℝ)
    have hθ_pos : 0 < θ := by
      dsimp [θ]
      exact _root_.div_pos hlog₁_pos hlog₂_pos
    have hg₂R_sub : (0 : ℝ) < (g₂ : ℝ) - 1 := by linarith
    let ratio : ℝ := 1 + 1 / (2 * ((g₂ : ℝ) - 1))
    have hratio_gt1 : 1 < ratio := by
      dsimp [ratio]
      linarith [_root_.div_pos one_pos (_root_.mul_pos _root_.two_pos hg₂R_sub)]
    have hratio_pos : 0 < ratio := by linarith
    let δ : ℝ := Real.log ratio / Real.log (g₂ : ℝ)
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      exact _root_.div_pos (Real.log_pos hratio_gt1) hlog₂_pos
    obtain ⟨M, hM⟩ := exists_nat_ge (max ((N + 1 : ℕ) : ℝ) ((δ + 1) / θ))
    have hMN : N + 1 ≤ M := by
      have : ((N + 1 : ℕ) : ℝ) ≤ (M : ℝ) := (le_max_left _ _).trans hM
      exact_mod_cast this
    have hMθ : δ + 1 ≤ (M : ℝ) * θ := by
      have h1 : (δ + 1) / θ ≤ (M : ℝ) := (le_max_right _ _).trans hM
      exact (div_le_iff₀ hθ_pos).mp h1
    obtain ⟨u, p, hMu, hp⟩ :=
      UnitAddTorus.exists_nat_ge_abs_mul_sub_sub_lt_of_isNonResonantModZ
        (isNonResonantModZ_const_of_irrational hirr) M (fun _ ↦ δ / 2) (half_pos hδ_pos)
    have hp0 := hp 0
    rw [abs_lt] at hp0
    have hdiff_pos : 0 < (u : ℝ) * θ - (p 0 : ℝ) := by linarith [hp0.1]
    have hdiff_lt : (u : ℝ) * θ - (p 0 : ℝ) < δ := by linarith [hp0.2]
    have huθ_ge : δ + 1 ≤ (u : ℝ) * θ := by
      have hMuR : (M : ℝ) ≤ (u : ℝ) := by exact_mod_cast hMu
      nlinarith
    have hp0_gt : (1 : ℝ) < (p 0 : ℝ) := by linarith
    have hp0_pos : (0 : ℤ) < p 0 := by
      have : (1 : ℤ) < p 0 ∨ (1 : ℤ) = p 0 := by
        by_contra h
        push Not at h
        have : p 0 ≤ 0 := by omega
        have : (p 0 : ℝ) ≤ 0 := by exact_mod_cast this
        linarith
      omega
    let v₀ : ℕ := (p 0).toNat
    have hv₀_cast : (v₀ : ℝ) = (p 0 : ℝ) := by
      have hv₀Z : (v₀ : ℤ) = p 0 := Int.toNat_of_nonneg hp0_pos.le
      exact_mod_cast hv₀Z
    have hv₀_ge1 : 1 ≤ v₀ := by
      have : (1 : ℝ) < (v₀ : ℝ) := by rw [hv₀_cast]; exact hp0_gt
      have : 1 < v₀ := by exact_mod_cast this
      omega
    let v : ℕ := v₀ + 1
    have hlog_pow_lo : (v₀ : ℝ) * Real.log (g₂ : ℝ) < (u : ℝ) * Real.log (g₁ : ℝ) := by
      have h1 : (v₀ : ℝ) < (u : ℝ) * θ := by rw [hv₀_cast]; linarith
      have h2 := mul_lt_mul_of_pos_right h1 hlog₂_pos
      dsimp [θ] at h2
      rwa [mul_assoc (u : ℝ), div_mul_cancel₀ _ hlog₂_pos.ne'] at h2
    have hlo : g₂ ^ (v - 1) ≤ g₁ ^ u := by
      have hv_eq : v - 1 = v₀ := by omega
      rw [hv_eq]
      have hlog_lt : Real.log (((g₂ ^ v₀ : ℕ) : ℝ)) < Real.log (((g₁ ^ u : ℕ) : ℝ)) := by
        push_cast
        simpa [Real.log_pow] using hlog_pow_lo
      have hexp := Real.exp_lt_exp.mpr hlog_lt
      rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
      exact (Nat.cast_lt.mp hexp).le
    have hlog_pow_hi :
        (u : ℝ) * Real.log (g₁ : ℝ) < (v₀ : ℝ) * Real.log (g₂ : ℝ) + Real.log ratio := by
      have h1 : (u : ℝ) * θ - (v₀ : ℝ) < δ := by rw [hv₀_cast]; exact hdiff_lt
      have h2 := mul_lt_mul_of_pos_right h1 hlog₂_pos
      dsimp [θ, δ] at h2
      rw [sub_mul, mul_assoc (u : ℝ), div_mul_cancel₀ _ hlog₂_pos.ne',
        div_mul_cancel₀ _ hlog₂_pos.ne'] at h2
      linarith
    have hhi_real : ((g₁ ^ u : ℕ) : ℝ) < ((g₂ ^ v₀ : ℕ) : ℝ) * ratio := by
      have hlog_lt : Real.log (((g₁ ^ u : ℕ) : ℝ)) < Real.log (((g₂ ^ v₀ : ℕ) : ℝ) * ratio) := by
        rw [Real.log_mul (by positivity) hratio_pos.ne']
        push_cast
        simpa [Real.log_pow] using hlog_pow_hi
      have hexp := Real.exp_lt_exp.mpr hlog_lt
      rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
      exact hexp
    have hwidth_ge : ((g₂ ^ v₀ : ℕ) : ℝ) * ratio ≤ (egrsWidth g₂ s₂ v : ℝ) := by
      have hmul := sub_one_mul_egrsWidth g₂ s₂ v (by omega)
      have hpow_ge1 : 1 ≤ g₂ ^ v := Nat.one_le_pow v g₂ (by omega)
      have hmulR : ((g₂ : ℝ) - 1) * (egrsWidth g₂ s₂ v : ℝ) = (s₂ : ℝ) * ((g₂ : ℝ) ^ v - 1) := by
        have h' : (((g₂ - 1 : ℕ) : ℝ) * (egrsWidth g₂ s₂ v : ℝ)) =
            ((s₂ : ℝ) * ((g₂ ^ v - 1 : ℕ) : ℝ)) := by exact_mod_cast hmul
        rwa [Nat.cast_sub (by omega : 1 ≤ g₂), Nat.cast_sub hpow_ge1, Nat.cast_one,
          Nat.cast_pow] at h'
      have hs₂R : (1 : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs₂_pos
      have hv_pow : (g₂ : ℝ) ^ v = (g₂ : ℝ) * (g₂ : ℝ) ^ v₀ := by
        dsimp [v]
        rw [_root_.pow_succ']
      have hpow_v0_ge2 : (2 : ℝ) ≤ (g₂ : ℝ) ^ v₀ := by
        have h2 : 2 ≤ g₂ ^ v₀ := by
          calc
            2 ≤ g₂ := hg₂
            _ = g₂ ^ 1 := (pow_one g₂).symm
            _ ≤ g₂ ^ v₀ := Nat.pow_le_pow_right (by omega) hv₀_ge1
        exact_mod_cast h2
      have h1le_pow : (1 : ℝ) ≤ (g₂ : ℝ) ^ v₀ := by linarith
      have hrhs_ge : ((g₂ : ℝ) - 1) * (((g₂ ^ v₀ : ℕ) : ℝ) * ratio) ≤
          ((g₂ : ℝ) - 1) * (egrsWidth g₂ s₂ v : ℝ) := by
        have hleft_id :
            ((g₂ : ℝ) - 1) * (((g₂ ^ v₀ : ℕ) : ℝ) * ratio) =
              (g₂ : ℝ) * (g₂ : ℝ) ^ v₀ - (1 / 2 : ℝ) * (g₂ : ℝ) ^ v₀ := by
          push_cast
          dsimp [ratio]
          field_simp [hg₂R_sub.ne']
          ring
        have hpow_ge1_v : (1 : ℝ) ≤ (g₂ : ℝ) ^ v := by exact_mod_cast hpow_ge1
        have hright_ge : (g₂ : ℝ) ^ v - 1 ≤ ((g₂ : ℝ) - 1) * (egrsWidth g₂ s₂ v : ℝ) := by
          rw [hmulR]
          nlinarith
        rw [hleft_id]
        rw [hv_pow] at hright_ge
        linarith
      exact le_of_mul_le_mul_left hrhs_ge hg₂R_sub
    have hhi : g₁ ^ u ≤ egrsWidth g₂ s₂ v := by
      have : ((g₁ ^ u : ℕ) : ℝ) < (egrsWidth g₂ s₂ v : ℝ) := lt_of_lt_of_le hhi_real hwidth_ge
      exact (Nat.cast_lt.mp this).le
    have hN : N ≤ g₁ ^ u := by
      have hNu : N < u := by omega
      exact le_trans hNu.le (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_left hg₁ u)).le
    have hsp := start_pair_of_pow_le_width (s₁ := s₁) hg₁ hg₂ hs₂_le hlo hhi
    exact ⟨u, v, hN, hsp.1, hsp.2⟩
  · obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hirr
    have hq_pos : 0 < q := by
      have hqR : (0 : ℝ) < (q : ℝ) := by
        rw [← hq]
        exact _root_.div_pos hlog₁_pos hlog₂_pos
      exact_mod_cast hqR
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    let a : ℕ := q.num.natAbs
    let b : ℕ := q.den
    have ha_pos : 1 ≤ a := by
      dsimp [a]
      omega
    have hb_pos : 1 ≤ b := q.den_nz.bot_lt
    have ha_cast : (a : ℝ) = (q.num : ℝ) := by
      have : (a : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
      exact_mod_cast this
    have hlog_eq : (b : ℝ) * Real.log (g₁ : ℝ) = (a : ℝ) * Real.log (g₂ : ℝ) := by
      have hq' : Real.log (g₁ : ℝ) / Real.log (g₂ : ℝ) = (a : ℝ) / (b : ℝ) := by
        rw [hq, Rat.cast_def, ha_cast]
      have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_eq_div_iff hlog₂_pos.ne' hbR] at hq'
      linarith
    have hpow_eq : g₁ ^ b = g₂ ^ a := by
      have hlogp : Real.log (((g₁ ^ b : ℕ) : ℝ)) = Real.log (((g₂ ^ a : ℕ) : ℝ)) := by
        push_cast
        simpa [Real.log_pow] using hlog_eq
      have hexp := congrArg Real.exp hlogp
      rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
      exact_mod_cast hexp
    let k : ℕ := N + 1
    let u : ℕ := k * b
    let v : ℕ := k * a + 1
    have hpow_uv : g₁ ^ u = g₂ ^ (v - 1) := by
      have hv_eq : v - 1 = k * a := by omega
      rw [hv_eq, show u = b * k by ring, show k * a = a * k by ring,
        Nat.pow_mul, Nat.pow_mul, hpow_eq]
    have hlo : g₂ ^ (v - 1) ≤ g₁ ^ u := hpow_uv.symm.le
    have hhi : g₁ ^ u ≤ egrsWidth g₂ s₂ v := by
      rw [hpow_uv]
      have h1 : 1 ≤ g₂ := by omega
      have hpow_ge1 : 1 ≤ g₂ ^ (v - 1) := Nat.one_le_pow _ _ h1
      have hmul : (g₂ - 1) * g₂ ^ (v - 1) ≤ (g₂ - 1) * egrsWidth g₂ s₂ v := by
        rw [sub_one_mul_egrsWidth g₂ s₂ v h1]
        have hv_eq : g₂ ^ v = g₂ * g₂ ^ (v - 1) := by
          conv_lhs => rw [show v = (v - 1) + 1 by omega, Nat.pow_succ']
        have hstep : (g₂ - 1) * g₂ ^ (v - 1) ≤ g₂ ^ v - 1 := by
          rw [hv_eq]
          have hpow_mul_ge1 : 1 ≤ g₂ * g₂ ^ (v - 1) := Nat.mul_pos h1 hpow_ge1
          zify [h1, hpow_mul_ge1]
          linarith [show (1 : ℤ) ≤ (g₂ ^ (v - 1) : ℤ) from by exact_mod_cast hpow_ge1]
        exact hstep.trans (Nat.le_mul_of_pos_left _ hs₂_pos)
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    have hN : N ≤ g₁ ^ u := by
      have hNu : N < u := by
        calc
          N < N + 1 := Nat.lt_succ_self N
          _ = k * 1 := (mul_one k).symm
          _ ≤ k * b := Nat.mul_le_mul_left k hb_pos
      exact le_trans hNu.le (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_left hg₁ u)).le
    have hsp := start_pair_of_pow_le_width (s₁ := s₁) hg₁ hg₂ hs₂_le hlo hhi
    exact ⟨u, v, hN, hsp.1, hsp.2⟩

/-- Integer-threshold form of the **Erdős–Graham–Ruzsa–Straus theorem**: if `2 ≤ g₁, g₂`,
`2 ≤ t₁ ≤ g₁`, `2 ≤ t₂ ≤ g₂`, and `(t₁ - 1) / (g₁ - 1) + (t₂ - 1) / (g₂ - 1) ≥ 1`, then
infinitely many natural numbers have all base-`g₁` digits `< t₁` and all base-`g₂` digits
`< t₂`. -/
theorem erdos_graham_ruzsa_straus_hasSmallDigits {g₁ g₂ t₁ t₂ : ℕ}
    (hg₁ : 2 ≤ g₁) (hg₂ : 2 ≤ g₂) (ht₁_ge : 2 ≤ t₁) (ht₁_le : t₁ ≤ g₁)
    (ht₂_ge : 2 ≤ t₂) (ht₂_le : t₂ ≤ g₂)
    (hsum : (1 : ℝ) ≤ ((t₁ : ℝ) - 1) / ((g₁ : ℝ) - 1) + ((t₂ : ℝ) - 1) / ((g₂ : ℝ) - 1)) :
    Set.Infinite {n : ℕ | HasSmallDigits g₁ t₁ n ∧ HasSmallDigits g₂ t₂ n} := by
  rw [Set.infinite_iff_exists_gt]
  intro a
  let s₁ : ℕ := t₁ - 1
  let s₂ : ℕ := t₂ - 1
  have hs₁_pos : 1 ≤ s₁ := by omega
  have hs₁_le : s₁ ≤ g₁ - 1 := by omega
  have hs₂_pos : 1 ≤ s₂ := by omega
  have hs₂_le : s₂ ≤ g₂ - 1 := by omega
  have hsum' : (1 : ℝ) ≤ (s₁ : ℝ) / ((g₁ : ℝ) - 1) + (s₂ : ℝ) / ((g₂ : ℝ) - 1) := by
    have hs₁R : (s₁ : ℝ) = (t₁ : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ t₁), Nat.cast_one]
    have hs₂R : (s₂ : ℝ) = (t₂ : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ t₂), Nat.cast_one]
    rwa [hs₁R, hs₂R]
  obtain ⟨u, v, hN, hbal, hov⟩ :=
    exists_egrs_start_pair hg₁ hg₂ hs₂_pos hs₂_le (a + 1)
  have hm1 : ∀ d ∈ g₁.digits 1, d ≤ s₁ := by
    rw [Nat.digits_of_lt g₁ 1 one_ne_zero (by omega)]
    intro d hd
    simp only [List.mem_singleton] at hd
    omega
  have hk0 : ∀ e ∈ g₂.digits 0, e ≤ s₂ := by simp
  obtain ⟨n, hn1, _, hn_g1, hn_g2⟩ :=
    exists_egrs_common_mem_of_overlap hg₁ hg₂ hs₁_le hs₂_le hsum' (u + v) u v 1 0 rfl
      hbal hov hm1 hk0
  have ha_lt : a < n := by
    have hlo : g₁ ^ u ≤ n := by simpa [egrsInterval_def] using hn1
    omega
  refine ⟨n, ⟨?_, ?_⟩, ha_lt⟩
  · exact fun d hd ↦ by have := hn_g1 d hd; omega
  · exact fun e he ↦ by have := hn_g2 e he; omega

/-- **Erdős–Graham–Ruzsa–Straus theorem** (repaired threshold form): for integer bases
`g₁, g₂ ≥ 2` and real thresholds `1 / g₁ < κ₁ ≤ 1`, `1 / g₂ < κ₂ ≤ 1` satisfying
`(⌈κ₁ g₁⌉ - 1) / (g₁ - 1) + (⌈κ₂ g₂⌉ - 1) / (g₂ - 1) ≥ 1`, there exist infinitely many natural
numbers whose base-`g₁` digits are all `< κ₁ g₁` and whose base-`g₂` digits are all `< κ₂ g₂`. -/
theorem erdos_graham_ruzsa_straus {g₁ g₂ : ℕ} (hg₁ : 2 ≤ g₁) (hg₂ : 2 ≤ g₂)
    {κ₁ κ₂ : ℝ} (hκ₁_gt : 1 / (g₁ : ℝ) < κ₁) (hκ₁_le : κ₁ ≤ 1)
    (hκ₂_gt : 1 / (g₂ : ℝ) < κ₂) (hκ₂_le : κ₂ ≤ 1)
    (hsum : (1 : ℝ) ≤ ((Nat.ceil (κ₁ * (g₁ : ℝ)) : ℝ) - 1) / ((g₁ : ℝ) - 1) +
      ((Nat.ceil (κ₂ * (g₂ : ℝ)) : ℝ) - 1) / ((g₂ : ℝ) - 1)) :
    Set.Infinite
      {n : ℕ | (∀ d ∈ g₁.digits n, (d : ℝ) < κ₁ * (g₁ : ℝ)) ∧
        (∀ d ∈ g₂.digits n, (d : ℝ) < κ₂ * (g₂ : ℝ))} := by
  let t₁ : ℕ := Nat.ceil (κ₁ * (g₁ : ℝ))
  let t₂ : ℕ := Nat.ceil (κ₂ * (g₂ : ℝ))
  have hg₁R : (0 : ℝ) < (g₁ : ℝ) := by exact_mod_cast (by omega : 0 < g₁)
  have hg₂R : (0 : ℝ) < (g₂ : ℝ) := by exact_mod_cast (by omega : 0 < g₂)
  have h1_lt_1 : (1 : ℝ) < κ₁ * (g₁ : ℝ) := (div_lt_iff₀ hg₁R).mp hκ₁_gt
  have h1_lt_2 : (1 : ℝ) < κ₂ * (g₂ : ℝ) := (div_lt_iff₀ hg₂R).mp hκ₂_gt
  have ht₁_ge : 2 ≤ t₁ := Nat.lt_ceil.mpr (by simpa using h1_lt_1)
  have ht₂_ge : 2 ≤ t₂ := Nat.lt_ceil.mpr (by simpa using h1_lt_2)
  have ht₁_le : t₁ ≤ g₁ := Nat.ceil_le.mpr (by nlinarith)
  have ht₂_le : t₂ ≤ g₂ := Nat.ceil_le.mpr (by nlinarith)
  have hset :
      {n : ℕ | HasSmallDigits g₁ t₁ n ∧ HasSmallDigits g₂ t₂ n} =
        {n : ℕ | (∀ d ∈ g₁.digits n, (d : ℝ) < κ₁ * (g₁ : ℝ)) ∧
          (∀ d ∈ g₂.digits n, (d : ℝ) < κ₂ * (g₂ : ℝ))} := by
    ext n
    simp only [Set.mem_ofPred_eq, hasSmallDigits_iff, Nat.lt_ceil, t₁, t₂]
  rw [← hset]
  exact erdos_graham_ruzsa_straus_hasSmallDigits hg₁ hg₂ ht₁_ge ht₁_le ht₂_ge ht₂_le hsum

/-- Sharpness witness for the strict lower threshold `1 / g₁ < κ₁`: at `(g₁, g₂) = (2, 3)` and
`(κ₁, κ₂) = (1 / 2, 1)`, the normalized ceiling sum equals `1`, yet only `n = 0` satisfies both
digit bounds. -/
theorem not_erdos_graham_ruzsa_straus_boundary :
    ((Nat.ceil ((1 / 2 : ℝ) * (2 : ℕ)) : ℝ) - 1) / ((2 : ℕ) - 1) +
        ((Nat.ceil ((1 : ℝ) * (3 : ℕ)) : ℝ) - 1) / ((3 : ℕ) - 1) = 1 ∧
      ¬ Set.Infinite
        {n : ℕ | (∀ d ∈ (2 : ℕ).digits n, (d : ℝ) < (1 / 2 : ℝ) * (2 : ℕ)) ∧
          (∀ d ∈ (3 : ℕ).digits n, (d : ℝ) < (1 : ℝ) * (3 : ℕ))} := by
  constructor
  · norm_num
  · have hsub :
        {n : ℕ | (∀ d ∈ (2 : ℕ).digits n, (d : ℝ) < (1 / 2 : ℝ) * (2 : ℕ)) ∧
          (∀ d ∈ (3 : ℕ).digits n, (d : ℝ) < (1 : ℝ) * (3 : ℕ))} ⊆ {0} := by
      intro n hn
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hn ⊢
      by_contra hn0
      have hne : (2 : ℕ).digits n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn0
      have hlast_ne : ((2 : ℕ).digits n).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 2 hn0
      have hlast_lt : (((2 : ℕ).digits n).getLast hne : ℝ) < (1 / 2 : ℝ) * (2 : ℕ) :=
        hn.1 _ (List.getLast_mem hne)
      have hlast_lt1 : ((2 : ℕ).digits n).getLast hne < 1 := by
        have : ((((2 : ℕ).digits n).getLast hne : ℕ) : ℝ) < (1 : ℝ) := by linarith
        exact_mod_cast this
      omega
    exact fun hinf ↦ (Set.finite_singleton 0).subset hsub |>.not_infinite hinf

/-- Positive witness: in bases `2` and `3` with `κ₁ = 1` and `κ₂ = 2 / 3`, infinitely many
natural numbers have base-`2` digits `< 2` and base-`3` digits `< 2` (binary-ternary `{0, 1}`
digits). -/
private theorem erdos_graham_ruzsa_straus_two_three_witness :
    Set.Infinite
      {n : ℕ | (∀ d ∈ (2 : ℕ).digits n, (d : ℝ) < (1 : ℝ) * (2 : ℕ)) ∧
        (∀ d ∈ (3 : ℕ).digits n, (d : ℝ) < (2 / 3 : ℝ) * (3 : ℕ))} := by
  refine erdos_graham_ruzsa_straus (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_
  norm_num

end PaperLib.Nat
