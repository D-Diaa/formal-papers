module

public import PaperLib.Combinatorics.Additive.WeakIntPFR
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Iterated Sumsets and Product Sets, Logarithmic Caps, and Weak-PFR Sum–Product Growth

This module develops the unconditional algebraic, order-theoretic, and sharpness theory for
`m`-fold sumsets `m • A` and `m`-fold product sets `A ^ m`, formulates Mudgal's weak-PFR iterated
real sum–product hypothesis (`Finset.MudgalRealSumProductHypothesis`), and derives constant-free
(`c = 1`) divergent-exponent and threshold sum–product growth over `ℝ`, proved in full under
standard Lean axioms.

1. **Ordered and torsion-free iterated sumset lower bounds**: in any linearly ordered cancellative
   additive commutative monoid (such as `ℝ`, `ℚ`, `ℤ`, or `ℕ`) and in any torsion-free additive
   commutative group, every nonempty finite set `A` and `1 ≤ m` satisfy
   `m * (#A - 1) + 1 ≤ #(m • A)`. In particular, `2 ≤ #A` implies `m + 1 ≤ #(m • A)`.
2. **Product-set monotonicity and `G ≤ 1` base cases**: `#(A ^ m)` is monotone in `m` over any
   right-cancellative monoid with zero (`ℝ`, `ℚ`, `ℤ`, fields, and integral domains) whenever `A`
   contains a nonzero element — in particular whenever `2 ≤ #A` — and exponents `G ≤ 1` hold
   unconditionally for all `1 ≤ m`.
3. **Sharpness obstructions and logarithmic exponent cap**:
   * *Singleton obstruction (`#A = 1`)*: `m • {a}` and `{a} ^ m` have cardinality `1` for all `m`.
   * *Logarithmic upper cap on `{1, 2} ⊂ ℝ`*: `#(m • {1, 2}) = m + 1` and `#({1, 2} ^ m) = m + 1`
     for every `m : ℕ`, forcing any universal real sum–product exponent `f : ℕ → ℝ` to satisfy
     `f m ≤ Real.logb 2 (m + 1)` (and `f m < m` for `2 ≤ m`).
   * *Positive-characteristic obstruction (`ZMod p`)*: for every prime `p`, `A = Finset.univ` in
     `ZMod p` satisfies `2 ≤ #A = p` yet `#(m • A) = p = #(A ^ m)` for all `1 ≤ m`, refuting any
     divergent exponent `f → +∞` in `ZMod p` and refuting `c * (#A) ^ G` (`G > 1`) uniformly
     across prime fields.
4. **Mudgal's real sum–product hypothesis and constant-free (`c = 1`) growth**: assuming
   `Finset.MudgalRealSumProductHypothesis` and positive weak integer PFR exponents `(C₁, C₂)`,
   absorbing `c` on small sets via `m + 1 ≤ #(m • A)` constructs `f : ℕ → ℝ` with `f m → +∞` as
   `m → ∞` such that `(#A : ℝ) ^ f m ≤ #(m • A) ∨ (#A : ℝ) ^ f m ≤ #(A ^ m)` for all `A ⊆ ℝ` with
   `2 ≤ #A` and all `m : ℕ`.

## Main declarations

* `Finset.mul_card_sub_one_add_one_le_card_nsmul`,
  `Finset.mul_card_sub_one_add_one_le_card_nsmul_of_isAddTorsionFree`,
  `Finset.add_one_le_card_nsmul_of_two_le_card`: `m`-fold sumset lower bounds.
* `Finset.exists_mem_ne_zero_of_two_le_card`, `Finset.card_pow_mono_of_exists_ne_zero`,
  `Finset.card_pow_mono_of_two_le_card`, `Finset.card_le_card_pow_of_two_le_card`,
  `Finset.rpow_le_card_nsmul_of_le_one`, `Finset.rpow_le_card_pow_of_le_one`: product-set
  monotonicity and unconditional `G ≤ 1` base cases.
* `Finset.not_sum_product_growth_singleton`, `Finset.nsmul_pair_one_two_real`,
  `Finset.card_nsmul_pair_one_two_real`, `Finset.pow_pair_one_two_real`,
  `Finset.card_pow_pair_one_two_real`, `Finset.le_logb_two_add_one_of_pair_one_two`,
  `Finset.iterated_sum_product_exponent_le_logb_two`,
  `Finset.iterated_sum_product_exponent_lt_self`: singleton obstruction and logarithmic cap.
* `Finset.nsmul_univ_zmod`, `Finset.pow_univ_zmod`,
  `Finset.not_iterated_sum_product_gt_one_zmod`,
  `Finset.not_exists_tendsto_iterated_sum_product_zmod`,
  `Finset.exists_prime_not_sum_product_zmod`: positive-characteristic obstructions in `ZMod p`.
* `Finset.MudgalRealSumProductHypothesis`, `Finset.mudgalRealSumProductHypothesis_def`,
  `Finset.mudgalRealSumProductHypothesis_iff`,
  `Finset.exists_tendsto_iterated_sum_product_of_isWeakIntPFRExponent`,
  `Finset.forall_threshold_iterated_sum_product_of_isWeakIntPFRExponent`: conditional real
  iterated sum–product hypothesis and unconditional derivation of constant-free divergent growth.
-/

public section

open scoped Finset Pointwise

namespace Finset

section OrderedIteratedSumset

/-- **Ordered iterated sumset lower bound**: in any linearly ordered cancellative additive
commutative monoid (such as `ℝ`, `ℚ`, `ℤ`, or `ℕ`), every nonempty finite subset `A` and `1 ≤ m`
satisfy `m * (#A - 1) + 1 ≤ #(m • A)`, proved under standard Lean axioms. -/
theorem mul_card_sub_one_add_one_le_card_nsmul {G : Type*} [AddCommMonoid G] [LinearOrder G]
    [IsCancelAdd G] [AddLeftMono G] [AddRightMono G] {A : Finset G} (hA : A.Nonempty)
    {m : ℕ} (hm : 1 ≤ m) :
    m * (#A - 1) + 1 ≤ #(m • A) := by
  have hcard_pos : 1 ≤ #A := hA.card_pos
  induction m, hm using Nat.le_induction with
  | base =>
    rw [one_nsmul]
    omega
  | succ k hk ih =>
    rw [succ_nsmul]
    have hcd : #(k • A) + #A - 1 ≤ #(k • A + A) :=
      cauchy_davenport_add_of_linearOrder_isCancelAdd hA.nsmul hA
    have hstep : (k + 1) * (#A - 1) + 1 = (k * (#A - 1) + 1) + (#A - 1) := by
      rw [Nat.add_mul, one_mul]
      omega
    omega

/-- **Torsion-free iterated sumset lower bound**: in any torsion-free additive commutative group,
every nonempty finite subset `A` and `1 ≤ m` satisfy `m * (#A - 1) + 1 ≤ #(m • A)`, proved under
standard Lean axioms. -/
theorem mul_card_sub_one_add_one_le_card_nsmul_of_isAddTorsionFree {G : Type*}
    [AddCommGroup G] [IsAddTorsionFree G] [DecidableEq G] {A : Finset G} (hA : A.Nonempty)
    {m : ℕ} (hm : 1 ≤ m) :
    m * (#A - 1) + 1 ≤ #(m • A) := by
  have hcard_pos : 1 ≤ #A := hA.card_pos
  induction m, hm using Nat.le_induction with
  | base =>
    rw [one_nsmul]
    omega
  | succ k hk ih =>
    rw [succ_nsmul]
    have hcd : #(k • A) + #A - 1 ≤ #(k • A + A) :=
      cauchy_davenport_of_isAddTorsionFree hA.nsmul hA
    have hstep : (k + 1) * (#A - 1) + 1 = (k * (#A - 1) + 1) + (#A - 1) := by
      rw [Nat.add_mul, one_mul]
      omega
    omega

/-- For any finite subset `A` with `2 ≤ #A` in a linearly ordered cancellative additive
commutative monoid (such as `ℝ` or `ℤ`) and any `1 ≤ m`, one has `m + 1 ≤ #(m • A)`. -/
theorem add_one_le_card_nsmul_of_two_le_card {G : Type*} [AddCommMonoid G] [LinearOrder G]
    [IsCancelAdd G] [AddLeftMono G] [AddRightMono G] {A : Finset G} (hA : 2 ≤ #A)
    {m : ℕ} (hm : 1 ≤ m) :
    m + 1 ≤ #(m • A) := by
  have hA_ne : A.Nonempty := card_pos.mp (by omega)
  have hsub : 1 ≤ #A - 1 := by omega
  calc
    m + 1 = m * 1 + 1 := by ring
    _ ≤ m * (#A - 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left m hsub) 1
    _ ≤ #(m • A) := mul_card_sub_one_add_one_le_card_nsmul hA_ne hm

end OrderedIteratedSumset

section MonotonicityAndBaseCases

/-- Every finite subset `A` of cardinality at least `2` in a type with `0` contains at least one
nonzero element. -/
theorem exists_mem_ne_zero_of_two_le_card {R : Type*} [Zero R] {A : Finset R} (hA : 2 ≤ #A) :
    ∃ b ∈ A, b ≠ 0 := by
  classical
  have hne : (A.erase 0).Nonempty := by
    by_cases h0 : (0 : R) ∈ A
    · rw [← card_pos, card_erase_of_mem h0]
      omega
    · rw [erase_eq_of_notMem h0, ← card_pos]
      omega
  obtain ⟨b, hb⟩ := hne
  exact ⟨b, mem_of_mem_erase hb, ne_of_mem_erase hb⟩

/-- Monotonicity of `#(A ^ m)` in `m` over any right-cancellative monoid with zero (including `ℝ`,
`ℚ`, `ℤ`, and any field or integral domain) whenever `A` contains a nonzero element. -/
theorem card_pow_mono_of_exists_ne_zero {R : Type*} [MonoidWithZero R] [IsRightCancelMulZero R]
    [DecidableEq R] {A : Finset R} (hA : ∃ b ∈ A, b ≠ 0) :
    Monotone fun m : ℕ ↦ #(A ^ m) := by
  obtain ⟨b, hb, hb0⟩ := hA
  refine monotone_nat_of_le_succ fun m ↦ ?_
  rw [pow_succ]
  calc
    #(A ^ m) = #((A ^ m).image (· * b)) :=
      (card_image_of_injective (A ^ m) (mul_left_injective₀ hb0)).symm
    _ ≤ #(A ^ m * A) := by
      refine card_le_card fun y hy ↦ ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact mul_mem_mul hx hb

/-- Monotonicity of `#(A ^ m)` in `m` whenever `2 ≤ #A` over a right-cancellative monoid with
zero. -/
theorem card_pow_mono_of_two_le_card {R : Type*} [MonoidWithZero R] [IsRightCancelMulZero R]
    [DecidableEq R] {A : Finset R} (hA : 2 ≤ #A) :
    Monotone fun m : ℕ ↦ #(A ^ m) :=
  card_pow_mono_of_exists_ne_zero (exists_mem_ne_zero_of_two_le_card hA)

/-- For `2 ≤ #A` and `1 ≤ m` over a right-cancellative monoid with zero, `#A ≤ #(A ^ m)`. -/
theorem card_le_card_pow_of_two_le_card {R : Type*} [MonoidWithZero R]
    [IsRightCancelMulZero R] [DecidableEq R] {A : Finset R} (hA : 2 ≤ #A)
    {m : ℕ} (hm : 1 ≤ m) :
    #A ≤ #(A ^ m) := by
  simpa using card_pow_mono_of_two_le_card hA hm

private lemma rpow_zero_le_card_zero_nsmul (A : Finset ℝ) :
    (#A : ℝ) ^ (0 : ℝ) ≤ (#(0 • A) : ℝ) := by
  have h0 : (0 : ℕ) • A = {0} := by simp [singleton_zero]
  rw [Real.rpow_zero, h0, card_singleton, Nat.cast_one]

private lemma rpow_one_le_card_nsmul {A : Finset ℝ} (hA : A.Nonempty) {m : ℕ} (hm : 1 ≤ m) :
    (#A : ℝ) ^ (1 : ℝ) ≤ (#(m • A) : ℝ) := by
  rw [Real.rpow_one]
  exact Nat.cast_le.mpr (by simpa using hA.card_nsmul_mono hm)

/-- Unconditional sumset bound for every exponent `G ≤ 1`, `1 ≤ m`, and nonempty `A ⊆ ℝ`. -/
theorem rpow_le_card_nsmul_of_le_one {A : Finset ℝ} (hA : A.Nonempty) {G : ℝ} (hG : G ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    (#A : ℝ) ^ G ≤ (#(m • A) : ℝ) := by
  have h1 : (1 : ℝ) ≤ (#A : ℝ) := Nat.one_le_cast.mpr hA.card_pos
  exact (Real.rpow_le_rpow_of_exponent_le h1 hG).trans (rpow_one_le_card_nsmul hA hm)

/-- Unconditional product-set bound for every exponent `G ≤ 1`, `1 ≤ m`, and finite `A ⊆ ℝ` with
`2 ≤ #A`. -/
theorem rpow_le_card_pow_of_le_one {A : Finset ℝ} (hA : 2 ≤ #A) {G : ℝ} (hG : G ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    (#A : ℝ) ^ G ≤ (#(A ^ m) : ℝ) := by
  have hA_ne : A.Nonempty := card_pos.mp (by omega)
  have h1 : (1 : ℝ) ≤ (#A : ℝ) := Nat.one_le_cast.mpr hA_ne.card_pos
  have hpow1 : (#A : ℝ) ^ (1 : ℝ) ≤ (#(A ^ m) : ℝ) := by
    rw [Real.rpow_one]
    exact Nat.cast_le.mpr (card_le_card_pow_of_two_le_card hA hm)
  exact (Real.rpow_le_rpow_of_exponent_le h1 hG).trans hpow1

end MonotonicityAndBaseCases

section SharpnessAndLogarithmicCap

/-- **Singleton sharpness (`#A = 1`)**: for any singleton `{a} ⊆ ℝ`, any `m : ℕ`, any `G : ℝ`, and
any constant `c > 1`, neither `c * (#{a}) ^ G ≤ #(m • {a})` nor `c * (#{a}) ^ G ≤ #({a} ^ m)`
holds. -/
theorem not_sum_product_growth_singleton (a : ℝ) (G : ℝ) {c : ℝ} (hc : 1 < c) (m : ℕ) :
    #({a} : Finset ℝ) = 1 ∧
      #(m • ({a} : Finset ℝ)) = 1 ∧
      #(({a} : Finset ℝ) ^ m) = 1 ∧
      ¬ (c * (#({a} : Finset ℝ) : ℝ) ^ G ≤ (#(m • ({a} : Finset ℝ)) : ℝ) ∨
        c * (#({a} : Finset ℝ) : ℝ) ^ G ≤ (#(({a} : Finset ℝ) ^ m) : ℝ)) := by
  have hcard : #({a} : Finset ℝ) = 1 := card_singleton a
  have hsum : #(m • ({a} : Finset ℝ)) = 1 := by simp [nsmul_singleton]
  have hprod : #(({a} : Finset ℝ) ^ m) = 1 := by simp [singleton_pow]
  refine ⟨hcard, hsum, hprod, ?_⟩
  rw [hcard, hsum, hprod, Nat.cast_one, Real.one_rpow, mul_one]
  push Not
  exact ⟨hc, hc⟩

/-- Exact structure of the `m`-fold sumset `m • {1, 2}` in `ℝ`: it equals
`{m, m + 1, ..., 2 * m}`. -/
theorem nsmul_pair_one_two_real (m : ℕ) :
    m • ({1, 2} : Finset ℝ) = (Finset.Icc m (2 * m)).image Nat.cast := by
  induction m with
  | zero =>
    simp [singleton_zero]
  | succ k ih =>
    rw [succ_nsmul, ih]
    ext x
    simp only [mem_add, mem_image, mem_Icc, mem_insert, mem_singleton]
    constructor
    · rintro ⟨_, ⟨j, ⟨hj1, hj2⟩, rfl⟩, y, rfl | rfl, rfl⟩
      · refine ⟨j + 1, ⟨by omega, by omega⟩, by push_cast; ring⟩
      · refine ⟨j + 2, ⟨by omega, by omega⟩, by push_cast; ring⟩
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
      by_cases hlt : j ≤ 2 * k + 1
      · refine ⟨((j - 1 : ℕ) : ℝ), ⟨j - 1, ⟨by omega, by omega⟩, rfl⟩, 1, Or.inl rfl, ?_⟩
        have hj_pos : 1 ≤ j := by omega
        push_cast [hj_pos]
        ring
      · have hj_eq : j = 2 * k + 2 := by omega
        subst hj_eq
        refine ⟨((2 * k : ℕ) : ℝ), ⟨2 * k, ⟨by omega, le_rfl⟩, rfl⟩, 2, Or.inr rfl, ?_⟩
        push_cast
        ring

/-- Exact cardinality `#(m • ({1, 2} : Finset ℝ)) = m + 1` for every `m : ℕ`. -/
theorem card_nsmul_pair_one_two_real (m : ℕ) :
    #(m • ({1, 2} : Finset ℝ)) = m + 1 := by
  rw [nsmul_pair_one_two_real, card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
  omega

/-- Exact structure of the `m`-fold product set `{1, 2} ^ m` in `ℝ`: it equals
`{2 ^ 0, ..., 2 ^ m}`. -/
theorem pow_pair_one_two_real (m : ℕ) :
    ({1, 2} : Finset ℝ) ^ m = (Finset.range (m + 1)).image (fun k : ℕ ↦ (2 : ℝ) ^ k) := by
  induction m with
  | zero =>
    simp [singleton_one]
  | succ n ih =>
    rw [pow_succ, ih]
    ext x
    simp only [mem_mul, mem_image, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, y, rfl | rfl, rfl⟩
      · exact ⟨k, by omega, (mul_one _).symm⟩
      · exact ⟨k + 1, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      by_cases hle : k ≤ n
      · exact ⟨(2 : ℝ) ^ k, ⟨k, by omega, rfl⟩, 1, Or.inl rfl, mul_one _⟩
      · have hk_eq : k = n + 1 := by omega
        subst hk_eq
        exact ⟨(2 : ℝ) ^ n, ⟨n, by omega, rfl⟩, 2, Or.inr rfl, rfl⟩

/-- Exact cardinality `#(({1, 2} : Finset ℝ) ^ m) = m + 1` for every `m : ℕ`. -/
theorem card_pow_pair_one_two_real (m : ℕ) :
    #(({1, 2} : Finset ℝ) ^ m) = m + 1 := by
  have hinj : Function.Injective (fun k : ℕ ↦ (2 : ℝ) ^ k) :=
    (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective
  rw [pow_pair_one_two_real, card_image_of_injective _ hinj, card_range]

private lemma card_pair_one_two_real : #({1, 2} : Finset ℝ) = 2 := by
  rw [card_pair (by norm_num : (1 : ℝ) ≠ 2)]

/-- Any exponent `e : ℝ` satisfying the `m`-fold sum–product disjunction on `{1, 2} ⊆ ℝ` must
satisfy `e ≤ Real.logb 2 (m + 1)`. -/
theorem le_logb_two_add_one_of_pair_one_two {m : ℕ} {e : ℝ}
    (h : (#({1, 2} : Finset ℝ) : ℝ) ^ e ≤ (#(m • ({1, 2} : Finset ℝ)) : ℝ) ∨
      (#({1, 2} : Finset ℝ) : ℝ) ^ e ≤ (#(({1, 2} : Finset ℝ) ^ m) : ℝ)) :
    e ≤ Real.logb 2 (m + 1) := by
  rw [card_pair_one_two_real, card_nsmul_pair_one_two_real, card_pow_pair_one_two_real,
    or_self, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at h
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  exact (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hm_pos).mpr h

/-- **Universal logarithmic exponent cap**: any function `f : ℕ → ℝ` such that every `A ⊆ ℝ` with
`2 ≤ #A` satisfies `(#A) ^ f m ≤ #(m • A) ∨ (#A) ^ f m ≤ #(A ^ m)` must obey
`f m ≤ Real.logb 2 (m + 1)` for all `m : ℕ`. -/
theorem iterated_sum_product_exponent_le_logb_two {f : ℕ → ℝ}
    (hf : ∀ A : Finset ℝ, 2 ≤ #A → ∀ m : ℕ,
      (#A : ℝ) ^ f m ≤ (#(m • A) : ℝ) ∨ (#A : ℝ) ^ f m ≤ (#(A ^ m) : ℝ))
    (m : ℕ) :
    f m ≤ Real.logb 2 (m + 1) := by
  have h2 : 2 ≤ #({1, 2} : Finset ℝ) := by rw [card_pair_one_two_real]
  exact le_logb_two_add_one_of_pair_one_two (hf ({1, 2} : Finset ℝ) h2 m)

/-- **Refutation of linear exponent growth**: any universal sum–product exponent `f : ℕ → ℝ` on
sets `A ⊆ ℝ` with `2 ≤ #A` strictly satisfies `f m < m` for every `2 ≤ m`. -/
theorem iterated_sum_product_exponent_lt_self {f : ℕ → ℝ}
    (hf : ∀ A : Finset ℝ, 2 ≤ #A → ∀ m : ℕ,
      (#A : ℝ) ^ f m ≤ (#(m • A) : ℝ) ∨ (#A : ℝ) ^ f m ≤ (#(A ^ m) : ℝ))
    {m : ℕ} (hm : 2 ≤ m) :
    f m < m := by
  have hcap : f m ≤ Real.logb 2 (m + 1) := iterated_sum_product_exponent_le_logb_two hf m
  have hpow : m + 1 < 2 ^ m := by
    clear hcap
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 1 with rfl | hk1
      · norm_num
      · have hk2 : 2 ≤ k := by omega
        have hik := ih hk2
        rw [pow_succ]
        omega
  have hpow_real : ((m : ℝ) + 1) < (2 : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hpow
  have hlt : Real.logb 2 (m + 1) < m := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)]
    exact hpow_real
  exact hcap.trans_lt hlt

end SharpnessAndLogarithmicCap

section PositiveCharacteristicObstruction

/-- In `ZMod p` (`p ≥ 1`), the `m`-fold sumset of `Finset.univ` equals `Finset.univ` for all
`1 ≤ m`. -/
theorem nsmul_univ_zmod (p : ℕ) [NeZero p] {m : ℕ} (hm : 1 ≤ m) :
    m • (Finset.univ : Finset (ZMod p)) = Finset.univ := by
  apply Subset.antisymm (subset_univ _)
  exact subset_nsmul (mem_univ (0 : ZMod p)) (by omega)

/-- In `ZMod p` (`p ≥ 1`), the `m`-fold product set of `Finset.univ` equals `Finset.univ` for all
`1 ≤ m`. -/
theorem pow_univ_zmod (p : ℕ) [NeZero p] {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ : Finset (ZMod p)) ^ m = Finset.univ := by
  apply Subset.antisymm (subset_univ _)
  exact subset_pow (mem_univ (1 : ZMod p)) (by omega)

/-- **Positive-characteristic obstruction for `G > 1` (`c = 1`)**: for every prime `p`, the full
field `A = Finset.univ : Finset (ZMod p)` has `2 ≤ #A = p`, yet for every `G > 1` and every
`1 ≤ m`, neither `(#A) ^ G ≤ #(m • A)` nor `(#A) ^ G ≤ #(A ^ m)` holds. -/
theorem not_iterated_sum_product_gt_one_zmod (p : ℕ) [Fact p.Prime] {G : ℝ} (hG : 1 < G)
    {m : ℕ} (hm : 1 ≤ m) :
    2 ≤ #(Finset.univ : Finset (ZMod p)) ∧
      ¬ (((#(Finset.univ : Finset (ZMod p)) : ℝ) ^ G ≤
          (#(m • (Finset.univ : Finset (ZMod p))) : ℝ)) ∨
        ((#(Finset.univ : Finset (ZMod p)) : ℝ) ^ G ≤
          (#((Finset.univ : Finset (ZMod p)) ^ m) : ℝ))) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcard : #(Finset.univ : Finset (ZMod p)) = p := by simp
  refine ⟨by rw [hcard]; exact hp2, ?_⟩
  rw [nsmul_univ_zmod p hm, pow_univ_zmod p hm, hcard, or_self]
  push Not
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  simpa using Real.rpow_lt_rpow_of_exponent_lt hp1 hG

/-- **No divergent sum–product exponent in `ZMod p`**: for every prime `p`, there does not exist a
function `f : ℕ → ℝ` tending to `+∞` such that every `A : Finset (ZMod p)` with `2 ≤ #A` satisfies
`(#A) ^ f m ≤ #(m • A) ∨ (#A) ^ f m ≤ #(A ^ m)` for all `m : ℕ`. -/
theorem not_exists_tendsto_iterated_sum_product_zmod (p : ℕ) [Fact p.Prime] :
    ¬ ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop ∧
      ∀ A : Finset (ZMod p), 2 ≤ #A → ∀ m : ℕ,
        (#A : ℝ) ^ f m ≤ (#(m • A) : ℝ) ∨ (#A : ℝ) ^ f m ≤ (#(A ^ m) : ℝ) := by
  rintro ⟨f, hf_tendsto, hf_bound⟩
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hf_tendsto 2
  let m : ℕ := max 1 M
  have hm1 : 1 ≤ m := le_max_left 1 M
  have hfm : 2 ≤ f m := hM m (le_max_right 1 M)
  have hgt : 1 < f m := by linarith
  obtain ⟨hcard2, hnot⟩ := not_iterated_sum_product_gt_one_zmod p hgt hm1
  exact hnot (hf_bound Finset.univ hcard2 m)

/-- **Uniform positive-characteristic obstruction across prime fields**: for every exponent
`G > 1` and every positive constant `c > 0`, there exists a prime `p` such that `A = Finset.univ`
in `ZMod p` has `2 ≤ #A` and violates both `c * (#A) ^ G ≤ #(m • A)` and `c * (#A) ^ G ≤ #(A ^ m)`
for every `1 ≤ m`. -/
theorem exists_prime_not_sum_product_zmod {G : ℝ} (hG : 1 < G) {c : ℝ} (hc : 0 < c) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      2 ≤ #(Finset.univ : Finset (ZMod p)) ∧
      ∀ ⦃m : ℕ⦄, 1 ≤ m →
        ¬ (c * (#(Finset.univ : Finset (ZMod p)) : ℝ) ^ G ≤
            (#(m • (Finset.univ : Finset (ZMod p))) : ℝ) ∨
          c * (#(Finset.univ : Finset (ZMod p)) : ℝ) ^ G ≤
            (#((Finset.univ : Finset (ZMod p)) ^ m) : ℝ)) := by
  let B : ℕ := max 2 (Nat.ceil ((c⁻¹) ^ (1 / (G - 1))) + 1)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes B
  let _ : Fact p.Prime := ⟨hp_prime⟩
  refine ⟨p, inferInstance, by simp [hp_prime.two_le], fun {m} hm ↦ ?_⟩
  rw [nsmul_univ_zmod p hm, pow_univ_zmod p hm, or_self]
  simp only [card_univ, ZMod.card, not_le]
  have hp_gt : (c⁻¹) ^ (1 / (G - 1)) < (p : ℝ) := by
    have hceil : Nat.ceil ((c⁻¹) ^ (1 / (G - 1))) < p := by omega
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast hceil)
  have hG_sub : 0 < G - 1 := by linarith
  have hpow : c⁻¹ < (p : ℝ) ^ (G - 1) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hp_gt hG_sub
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hG_sub.ne', Real.rpow_one] at h1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hmul : 1 < c * (p : ℝ) ^ (G - 1) := by
    have := mul_lt_mul_of_pos_left hpow hc
    rwa [mul_inv_cancel₀ hc.ne'] at this
  calc
    (p : ℝ) = 1 * (p : ℝ) := (one_mul _).symm
    _ < (c * (p : ℝ) ^ (G - 1)) * (p : ℝ) := mul_lt_mul_of_pos_right hmul hp_pos
    _ = c * ((p : ℝ) ^ (G - 1) * (p : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one, mul_assoc]
    _ = c * (p : ℝ) ^ G := by
      rw [← Real.rpow_add hp_pos]
      ring_nf

end PositiveCharacteristicObstruction

section MudgalRealSumProduct

/-- Hypothesis from A. Mudgal, "An Elekes–Rónyai theorem for sets with few products",
`arXiv:2308.04191`, Theorem 6.2: if positive weak polynomial Freiman–Ruzsa exponents `(C₁, C₂)`
exist on finite-dimensional integer lattices, then for every real exponent `G : ℝ` there exist
`m₀ : ℕ` and `c > 0` such that every `m ≥ m₀` and every finite set `A ⊆ ℝ` with `2 ≤ #A` satisfy
`c * (#A : ℝ) ^ G ≤ #(m • A) ∨ c * (#A : ℝ) ^ G ≤ #(A ^ m)`. -/
def MudgalRealSumProductHypothesis : Prop :=
  (∃ C₁ > 0, ∃ C₂ > 0, Finset.IsWeakIntPFRExponent C₁ C₂) →
    ∀ G : ℝ, ∃ (m₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ ⦃m : ℕ⦄, m₀ ≤ m → ∀ ⦃A : Finset ℝ⦄, 2 ≤ #A →
        c * (#A : ℝ) ^ G ≤ (#(m • A) : ℝ) ∨ c * (#A : ℝ) ^ G ≤ (#(A ^ m) : ℝ)

/-- Definitional unfolding of `Finset.MudgalRealSumProductHypothesis`. -/
theorem mudgalRealSumProductHypothesis_def :
    MudgalRealSumProductHypothesis =
      ((∃ C₁ > 0, ∃ C₂ > 0, Finset.IsWeakIntPFRExponent C₁ C₂) →
        ∀ G : ℝ, ∃ (m₀ : ℕ) (c : ℝ), 0 < c ∧
          ∀ ⦃m : ℕ⦄, m₀ ≤ m → ∀ ⦃A : Finset ℝ⦄, 2 ≤ #A →
            c * (#A : ℝ) ^ G ≤ (#(m • A) : ℝ) ∨ c * (#A : ℝ) ^ G ≤ (#(A ^ m) : ℝ)) := by
  rfl

/-- Characterization of `Finset.MudgalRealSumProductHypothesis`. -/
@[simp, grind =]
theorem mudgalRealSumProductHypothesis_iff :
    MudgalRealSumProductHypothesis ↔
      ((∃ C₁ > 0, ∃ C₂ > 0, Finset.IsWeakIntPFRExponent C₁ C₂) →
        ∀ G : ℝ, ∃ (m₀ : ℕ) (c : ℝ), 0 < c ∧
          ∀ ⦃m : ℕ⦄, m₀ ≤ m → ∀ ⦃A : Finset ℝ⦄, 2 ≤ #A →
            c * (#A : ℝ) ^ G ≤ (#(m • A) : ℝ) ∨ c * (#A : ℝ) ^ G ≤ (#(A ^ m) : ℝ)) := by
  rfl

/-- **Uniform constant-free divergent sum–product exponent (`c = 1`)**: assuming
`Finset.MudgalRealSumProductHypothesis` and positive weak polynomial Freiman–Ruzsa exponents
`(C₁, C₂)` on integer lattices, there exists `f : ℕ → ℝ` tending to `+∞` as `m → ∞` such that
every `A : Finset ℝ` with `2 ≤ #A` and every `m : ℕ` satisfy
`(#A : ℝ) ^ f m ≤ #(m • A) ∨ (#A : ℝ) ^ f m ≤ #(A ^ m)`, proved under standard Lean axioms. -/
theorem exists_tendsto_iterated_sum_product_of_isWeakIntPFRExponent
    (hMudgal : MudgalRealSumProductHypothesis)
    (hWPFR : ∃ C₁ > 0, ∃ C₂ > 0, Finset.IsWeakIntPFRExponent C₁ C₂) :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop ∧
      ∀ A : Finset ℝ, 2 ≤ #A → ∀ m : ℕ,
        (#A : ℝ) ^ f m ≤ (#(m • A) : ℝ) ∨ (#A : ℝ) ^ f m ≤ (#(A ^ m) : ℝ) := by
  have hex : ∀ k : ℕ, ∃ (m₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ ⦃m : ℕ⦄, m₀ ≤ m → ∀ ⦃A : Finset ℝ⦄, 2 ≤ #A →
        c * (#A : ℝ) ^ ((k : ℝ) + 1) ≤ (#(m • A) : ℝ) ∨
          c * (#A : ℝ) ^ ((k : ℝ) + 1) ≤ (#(A ^ m) : ℝ) :=
    fun k ↦ hMudgal hWPFR ((k : ℝ) + 1)
  choose m₀ c hc_pos hmud using hex
  let c' : ℕ → ℝ := fun k ↦ min (c k) (1 / 2)
  have hc'_pos : ∀ k : ℕ, 0 < c' k := fun k ↦ lt_min (hc_pos k) (by norm_num)
  have hc'_le_c : ∀ k : ℕ, c' k ≤ c k := fun k ↦ min_le_left _ _
  let step : ℕ → ℕ := fun k ↦ max (m₀ k) (Nat.ceil (((c' k)⁻¹) ^ (k + 1)))
  let M : ℕ → ℕ := fun k ↦ Nat.rec 1 (fun j prev ↦ max (prev + 1) (step (j + 1))) k
  have hM_zero : M 0 = 1 := rfl
  have hM_succ : ∀ j : ℕ, M (j + 1) = max (M j + 1) (step (j + 1)) := fun _ ↦ rfl
  have hM_strict : StrictMono M :=
    strictMono_nat_of_lt_succ fun j ↦ by
      rw [hM_succ j]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (M j)) (le_max_left _ _)
  have hM_ge_id : ∀ k : ℕ, k + 1 ≤ M k := by
    intro k
    induction k with
    | zero => simp [hM_zero]
    | succ j ih =>
      have hlt : M j < M (j + 1) := hM_strict (Nat.lt_succ_self j)
      omega
  have hM_ge_m0 : ∀ k : ℕ, 1 ≤ k → m₀ k ≤ M k := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [hM_succ j]
    exact (le_max_left (m₀ (j + 1)) _).trans (le_max_right _ _)
  have hM_ge_ceil : ∀ k : ℕ, 1 ≤ k → ((c' k)⁻¹ : ℝ) ^ (k + 1) ≤ Nat.cast (M k) := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hnat : Nat.ceil (((c' (j + 1))⁻¹) ^ (j + 2)) ≤ M (j + 1) := by
      rw [hM_succ j]
      exact (le_max_right (m₀ (j + 1)) _).trans (le_max_right _ _)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hnat)
  let S : ℕ → Finset ℕ := fun (m : ℕ) ↦
    @Finset.filter ℕ (fun k : ℕ ↦ M k ≤ m) (fun k ↦ Nat.decLe (M k) m) (Finset.range (m + 1))
  have hS_mem : ∀ {m k : ℕ}, k ∈ S m ↔ k < m + 1 ∧ M k ≤ m := by
    intro m k
    change k ∈ @Finset.filter ℕ (fun k : ℕ ↦ M k ≤ m) (fun k ↦ Nat.decLe (M k) m)
      (Finset.range (m + 1)) ↔ _
    rw [@Finset.mem_filter ℕ (fun k : ℕ ↦ M k ≤ m) (fun k ↦ Nat.decLe (M k) m), mem_range]
  have hS_nonempty : ∀ {m : ℕ}, 1 ≤ m → (S m).Nonempty := by
    intro m hm
    refine ⟨0, hS_mem.mpr ⟨by omega, ?_⟩⟩
    rwa [hM_zero]
  let idx : ℕ → ℕ := fun m ↦ if hm : 1 ≤ m then (S m).max' (hS_nonempty hm) else 0
  let f : ℕ → ℝ := fun m ↦ if m = 0 then 0 else Nat.cast (max 1 (idx m))
  refine ⟨f, ?_, ?_⟩
  · rw [Filter.tendsto_atTop_atTop]
    intro B
    let K : ℕ := max 1 (Nat.ceil B)
    refine ⟨M K, fun m hm ↦ ?_⟩
    have hm1 : 1 ≤ m := (by omega : 1 ≤ K + 1).trans ((hM_ge_id K).trans hm)
    have hm_ne : m ≠ 0 := by omega
    have hK_mem : K ∈ S m := by
      refine hS_mem.mpr ⟨?_, hm⟩
      have hKM : K + 1 ≤ M K := hM_ge_id K
      omega
    have hK_le_idx : K ≤ idx m := by
      have hidx_eq : idx m = (S m).max' (hS_nonempty hm1) := by simp [idx, hm1]
      rw [hidx_eq]
      exact le_max' (S m) K hK_mem
    have hf_eq : f m = Nat.cast (max 1 (idx m)) := by simp [f, hm_ne]
    rw [hf_eq]
    calc
      B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
      _ ≤ (K : ℝ) := Nat.cast_le.mpr (le_max_right 1 (Nat.ceil B))
      _ ≤ Nat.cast (max 1 (idx m)) := Nat.cast_le.mpr (hK_le_idx.trans (le_max_right 1 (idx m)))
  · intro A hA m
    rcases eq_or_ne m 0 with rfl | hm0
    · left
      have hf0 : f 0 = 0 := by simp [f]
      rw [hf0]
      exact rpow_zero_le_card_zero_nsmul A
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hf_eq : f m = Nat.cast (max 1 (idx m)) := by simp [f, hm0]
      rw [hf_eq]
      let k : ℕ := idx m
      have hk_mem : k ∈ S m := by
        have hk_eq : k = (S m).max' (hS_nonempty hm1) := by simp [k, idx, hm1]
        rw [hk_eq]
        exact max'_mem (S m) (hS_nonempty hm1)
      have hMk_le : M k ≤ m := (hS_mem.mp hk_mem).2
      have hA_ne : A.Nonempty := card_pos.mp (by omega)
      rcases eq_or_ne k 0 with hkz | hknz
      · left
        have hmax : max 1 k = 1 := by omega
        change (#A : ℝ) ^ (Nat.cast (max 1 k) : ℝ) ≤ (#(m • A) : ℝ)
        rw [hmax, Nat.cast_one]
        exact rpow_one_le_card_nsmul hA_ne hm1
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hknz
        have hmax : max 1 k = k := max_eq_right hk1
        change (#A : ℝ) ^ (Nat.cast (max 1 k) : ℝ) ≤ (#(m • A) : ℝ) ∨
          (#A : ℝ) ^ (Nat.cast (max 1 k) : ℝ) ≤ (#(A ^ m) : ℝ)
        rw [hmax]
        by_cases hlarge : (c' k)⁻¹ ≤ (#A : ℝ)
        · have hm0_le : m₀ k ≤ m := (hM_ge_m0 k hk1).trans hMk_le
          have hc_mul : 1 ≤ c k * (#A : ℝ) := by
            have h1 : 1 ≤ c' k * (#A : ℝ) := by
              have hpos : 0 < c' k := hc'_pos k
              have := mul_le_mul_of_nonneg_left hlarge hpos.le
              rwa [mul_inv_cancel₀ hpos.ne'] at this
            exact h1.trans (mul_le_mul_of_nonneg_right (hc'_le_c k) (Nat.cast_nonneg #A))
          have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
          have hrpow_le : (#A : ℝ) ^ (k : ℝ) ≤ c k * (#A : ℝ) ^ ((k : ℝ) + 1) := by
            rw [Real.rpow_add hA_pos, Real.rpow_one, ← mul_assoc,
              mul_comm (c k) ((#A : ℝ) ^ (k : ℝ)), mul_assoc]
            exact le_mul_of_one_le_right (Real.rpow_nonneg hA_pos.le _) hc_mul
          rcases hmud k hm0_le hA with hsum | hprod
          · exact Or.inl (hrpow_le.trans hsum)
          · exact Or.inr (hrpow_le.trans hprod)
        · left
          push Not at hlarge
          have hA_ge1 : (1 : ℝ) ≤ (#A : ℝ) := Nat.one_le_cast.mpr hA_ne.card_pos
          have hpow_le : (#A : ℝ) ^ (k : ℝ) ≤ (((c' k)⁻¹) ^ (k + 1) : ℝ) := by
            calc
              (#A : ℝ) ^ (k : ℝ) ≤ (#A : ℝ) ^ ((k + 1 : ℕ) : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hA_ge1 (by exact_mod_cast Nat.le_succ k)
              _ = (#A : ℝ) ^ (k + 1) := Real.rpow_natCast (#A : ℝ) (k + 1)
              _ ≤ ((c' k)⁻¹) ^ (k + 1) :=
                pow_le_pow_left₀ (Nat.cast_nonneg #A) hlarge.le (k + 1)
          have hcard_sum : (m : ℝ) + 1 ≤ (#(m • A) : ℝ) := by
            exact_mod_cast add_one_le_card_nsmul_of_two_le_card hA hm1
          calc
            (#A : ℝ) ^ (k : ℝ) ≤ ((c' k)⁻¹) ^ (k + 1) := hpow_le
            _ ≤ Nat.cast (M k) := hM_ge_ceil k hk1
            _ ≤ (m : ℝ) := Nat.cast_le.mpr hMk_le
            _ ≤ (m : ℝ) + 1 := by linarith
            _ ≤ (#(m • A) : ℝ) := hcard_sum

/-- **Constant-free threshold sum–product growth (`c = 1`)**: assuming
`Finset.MudgalRealSumProductHypothesis` and positive weak polynomial Freiman–Ruzsa exponents
`(C₁, C₂)` on integer lattices, for every target exponent `B : ℝ` there exists a threshold
`m₁ : ℕ` such that all `m ≥ m₁` and all `A : Finset ℝ` with `2 ≤ #A` satisfy
`(#A : ℝ) ^ B ≤ #(m • A) ∨ (#A : ℝ) ^ B ≤ #(A ^ m)`, proved under standard Lean axioms. -/
theorem forall_threshold_iterated_sum_product_of_isWeakIntPFRExponent
    (hMudgal : MudgalRealSumProductHypothesis)
    (hWPFR : ∃ C₁ > 0, ∃ C₂ > 0, Finset.IsWeakIntPFRExponent C₁ C₂) (B : ℝ) :
    ∃ m₁ : ℕ, ∀ ⦃m : ℕ⦄, m₁ ≤ m → ∀ ⦃A : Finset ℝ⦄, 2 ≤ #A →
      (#A : ℝ) ^ B ≤ (#(m • A) : ℝ) ∨ (#A : ℝ) ^ B ≤ (#(A ^ m) : ℝ) := by
  obtain ⟨f, hf_tendsto, hf_bound⟩ :=
    exists_tendsto_iterated_sum_product_of_isWeakIntPFRExponent hMudgal hWPFR
  obtain ⟨m₁, hm₁⟩ := Filter.tendsto_atTop_atTop.mp hf_tendsto B
  refine ⟨m₁, fun {m} hm {A} hA ↦ ?_⟩
  have hB : B ≤ f m := hm₁ m hm
  have hA1 : (1 : ℝ) ≤ (#A : ℝ) := by
    have : 1 ≤ #A := by omega
    exact_mod_cast this
  have hrpow : (#A : ℝ) ^ B ≤ (#A : ℝ) ^ f m := Real.rpow_le_rpow_of_exponent_le hA1 hB
  rcases hf_bound A hA m with hsum | hprod
  · exact Or.inl (hrpow.trans hsum)
  · exact Or.inr (hrpow.trans hprod)

end MudgalRealSumProduct

end Finset
