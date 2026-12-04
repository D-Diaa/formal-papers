/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Polynomial.FiniteDifference

import Mathlib.Algebra.Order.Ring.Abs

/-!
# Generalized Zeros, Discrete Rolle's Lemma, and Sign-Structure Preorders

This module develops reusable finite-difference analysis infrastructure for sequences indexed by
`ℤ` (or arbitrary index sets for sign-structure comparison) taking values in ordered commutative
rings (`[CommRing R] [LinearOrder R] [IsStrictOrderedRing R]`, covering `ℤ`, `ℚ`, and `ℝ`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Generalized zeros (`IsGeneralizedZero`)**: an integer `μ : ℤ` is a generalized zero of
   `a : ℤ → R` when `a μ = 0`, or `a μ ≠ 0` and `a μ * a (μ + 1) < 0`. We establish the
   algebraic invariance API (negation, nonzero scalar multiplication, index translation), sign
   constancy on bounded and unbounded intervals avoiding generalized zeros, and sign forcing on
   left rays `(-∞, k₁]` from monotonicity of `backwardDiff 1 a`.
2. **Discrete Rolle's lemma and interlacing**: between any two generalized zeros `μ < ν` of `a`,
   the backward difference `backwardDiff 1 a` admits a generalized zero `j ∈ (μ, ν]`. Iterating
   across `m + 1` strictly ordered generalized zeros yields `m` strictly ordered interlacing
   generalized zeros of `backwardDiff 1 a`, with cardinality lower bounds on finite sets, exact
   enumeration when `backwardDiff 1 a` has at most `m` generalized zeros, and the at-most-one
   generalized zero principle for strictly monotone or antitone sequences on rays.
3. **Sign-structure preorder (`FollowsSignStructure`)**: a sequence `b : ι → R` follows the sign
   structure of `a : ι → R` over `S : Set ι` when `0 ≤ a n * b n` and `a n = 0 → b n = 0`
   for all `n ∈ S`. We prove reflexivity, transitivity, convex-cone closure, subset monotonicity,
   and the triangle-equality identity `∑ j ∈ t, |A j k| = |∑ j ∈ t, A j k|` for families
   following a common sign structure.

## Main definitions

* `IsGeneralizedZero`: predicate characterizing generalized zeros of a two-sided sequence
  `a : ℤ → R` (`a μ = 0`, or `a μ ≠ 0` and `a μ * a (μ + 1) < 0`).
* `FollowsSignStructure`: sign-structure preorder comparing `b a : ι → R` over `S : Set ι`.

## Main results

* `isGeneralizedZero_iff_eq_zero_or_mul_neg`, `isGeneralizedZero_of_eq_zero`,
  `isGeneralizedZero_of_mul_neg`, `IsGeneralizedZero.mul_nonpos`, `isGeneralizedZero_neg_iff`,
  `isGeneralizedZero_smul_iff`, `isGeneralizedZero_comp_add_iff`, `isGeneralizedZero_zero_fun`:
  characterizations and algebraic invariance API for generalized zeros.
* `nonneg_of_pos_of_no_isGeneralizedZero`, `nonpos_of_neg_of_no_isGeneralizedZero`,
  `pos_of_pos_of_no_isGeneralizedZero`, `neg_of_neg_of_no_isGeneralizedZero`,
  `nonneg_on_Ioc_of_no_isGeneralizedZero`, `nonpos_on_Ioc_of_no_isGeneralizedZero`,
  `pos_on_Ioi_of_no_isGeneralizedZero`, `neg_on_Ioi_of_no_isGeneralizedZero`,
  `nonneg_on_Ioi_of_no_isGeneralizedZero`, `nonpos_on_Ioi_of_no_isGeneralizedZero`,
  `nonneg_on_Iic_of_antitone_of_isGeneralizedZero`,
  `nonpos_on_Iic_of_monotone_of_isGeneralizedZero`: sign constancy between generalized zeros and
  monotonicity sign forcing on left rays.
* `exists_isGeneralizedZero_backwardDiff`, `exists_strictMono_isGeneralizedZero_backwardDiff`,
  `exists_finset_isGeneralizedZero_backwardDiff`,
  `exists_unique_interlacing_isGeneralizedZero_backwardDiff`: Discrete Rolle's lemma and its
  multi-zero cardinality and unique-interlacing consequences.
* `not_isGeneralizedZero_of_strictMonoOn_Ici`, `not_isGeneralizedZero_of_strictAntiOn_Ici`,
  `not_isGeneralizedZero_of_strictMonoOn_Iic`, `not_isGeneralizedZero_of_strictAntiOn_Iic`:
  strictly monotone or antitone sequences on rays have at most one generalized zero.
* `followsSignStructure_refl`, `followsSignStructure_trans`, `followsSignStructure_zero_left`,
  `followsSignStructure_add`, `followsSignStructure_sum`, `followsSignStructure_smul_nonneg`,
  `followsSignStructure_convex`, `followsSignStructure_mono`: preorder and convex-cone closure for
  `FollowsSignStructure`.
* `sum_abs_eq_abs_sum_of_followsSignStructure`,
  `sum_abs_eq_abs_of_followsSignStructure_of_sum_eq`: exact cancellation-free triangle-equality
  criteria under a common sign structure.
* `exists_isGeneralizedZero_int`, `exists_not_isGeneralizedZero_mul_eq_zero_int`,
  `exists_followsSignStructure_int`, `exists_followsSignStructure_not_symm_int`:
  concrete non-vacuity, sharpness, and non-symmetry results on `ℤ`.

## References

* F. R. Gantmacher and M. G. Krein, *Oscillation Matrices and Kernels and Small Vibrations of
  Mechanical Systems*, AMS Chelsea Publishing, 2002, DOI: 10.1090/chel/345.
* G. Pólya and G. Szegő, *Problems and Theorems in Analysis*, Vol. I, Springer, 1972,
  DOI: 10.1007/978-1-4757-1640-5.

## Tags

finite difference, generalized zero, discrete Rolle, interlacing, sign structure
-/

public section

section GeneralizedZeroBasic

/-- An integer `μ : ℤ` is a generalized zero of `a : ℤ → R` if either `a μ = 0`, or
`a μ ≠ 0` and `a μ * a (μ + 1) < 0`. -/
@[expose] def IsGeneralizedZero {R : Type*} [Mul R] [Zero R] [LT R] (a : ℤ → R) (μ : ℤ) : Prop :=
  a μ = 0 ∨ (a μ ≠ 0 ∧ a μ * a (μ + 1) < 0)

/-- Unapplied definitional equation for `IsGeneralizedZero`. -/
theorem isGeneralizedZero_def {R : Type*} [Mul R] [Zero R] [LT R] (a : ℤ → R) :
    IsGeneralizedZero a = fun μ ↦ a μ = 0 ∨ (a μ ≠ 0 ∧ a μ * a (μ + 1) < 0) :=
  rfl

/-- Definitional characterization of `IsGeneralizedZero`. -/
@[simp, grind =]
theorem isGeneralizedZero_iff {R : Type*} [Mul R] [Zero R] [LT R] (a : ℤ → R) (μ : ℤ) :
    IsGeneralizedZero a μ ↔ a μ = 0 ∨ (a μ ≠ 0 ∧ a μ * a (μ + 1) < 0) :=
  Iff.rfl

/-- Any index at which `a` vanishes is a generalized zero of `a`. -/
theorem isGeneralizedZero_of_eq_zero {R : Type*} [Mul R] [Zero R] [LT R] {a : ℤ → R} {μ : ℤ}
    (h : a μ = 0) : IsGeneralizedZero a μ :=
  Or.inl h

/-- The constant zero sequence has every integer as a generalized zero. -/
theorem isGeneralizedZero_zero_fun {R : Type*} [Mul R] [Zero R] [LT R] (μ : ℤ) :
    IsGeneralizedZero (0 : ℤ → R) μ :=
  Or.inl rfl

/-- Shifting an integer-indexed sequence by `k : ℤ` shifts its generalized zeros by `k`. -/
theorem isGeneralizedZero_comp_add_iff {R : Type*} [Mul R] [Zero R] [LT R] (a : ℤ → R)
    (k μ : ℤ) :
    IsGeneralizedZero (fun n ↦ a (n + k)) μ ↔ IsGeneralizedZero a (μ + k) := by
  simp only [isGeneralizedZero_iff, add_right_comm μ 1 k]

end GeneralizedZeroBasic

section GeneralizedZeroMulZero

/-- Over a ring-like ordered structure with `0 * x = 0` and irreflexive `<`, `μ` is a generalized
zero of `a` if and only if `a μ = 0` or `a μ * a (μ + 1) < 0`. -/
theorem isGeneralizedZero_iff_eq_zero_or_mul_neg {R : Type*} [MulZeroClass R] [Preorder R]
    {a : ℤ → R} {μ : ℤ} :
    IsGeneralizedZero a μ ↔ a μ = 0 ∨ a μ * a (μ + 1) < 0 := by
  rw [isGeneralizedZero_iff]
  constructor
  · rintro (h0 | ⟨_, hlt⟩)
    · exact Or.inl h0
    · exact Or.inr hlt
  · rintro (h0 | hlt)
    · exact Or.inl h0
    · refine Or.inr ⟨fun h0 ↦ ?_, hlt⟩
      rw [h0, zero_mul] at hlt
      exact lt_irrefl 0 hlt

/-- If `a μ * a (μ + 1) < 0`, then `μ` is a generalized zero of `a`. -/
theorem isGeneralizedZero_of_mul_neg {R : Type*} [MulZeroClass R] [Preorder R]
    {a : ℤ → R} {μ : ℤ} (h : a μ * a (μ + 1) < 0) :
    IsGeneralizedZero a μ :=
  isGeneralizedZero_iff_eq_zero_or_mul_neg.mpr (Or.inr h)

/-- At every generalized zero `μ` of `a`, the consecutive product `a μ * a (μ + 1)` is
nonpositive. -/
theorem IsGeneralizedZero.mul_nonpos {R : Type*} [MulZeroClass R] [Preorder R]
    {a : ℤ → R} {μ : ℤ} (h : IsGeneralizedZero a μ) :
    a μ * a (μ + 1) ≤ 0 := by
  rcases isGeneralizedZero_iff_eq_zero_or_mul_neg.mp h with h0 | hlt
  · rw [h0, zero_mul]
  · exact le_of_lt hlt

/-- Negating a sequence preserves its generalized zeros. -/
theorem isGeneralizedZero_neg_iff {R : Type*} [Ring R] [Preorder R] (a : ℤ → R) (μ : ℤ) :
    IsGeneralizedZero (-a) μ ↔ IsGeneralizedZero a μ := by
  simp only [isGeneralizedZero_iff_eq_zero_or_mul_neg, Pi.neg_apply, neg_eq_zero, neg_mul_neg]

end GeneralizedZeroMulZero

section GeneralizedZeroOrderedRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Scaling a sequence by a nonzero constant preserves its generalized zeros. -/
theorem isGeneralizedZero_smul_iff {c : R} (hc : c ≠ 0) (a : ℤ → R) (μ : ℤ) :
    IsGeneralizedZero (c • a) μ ↔ IsGeneralizedZero a μ := by
  have hc2 : 0 < c * c := mul_self_pos.mpr hc
  simp only [isGeneralizedZero_iff_eq_zero_or_mul_neg, Pi.smul_apply, smul_eq_mul,
    mul_eq_zero, hc, false_or]
  have hmul : (c * a μ) * (c * a (μ + 1)) = (c * c) * (a μ * a (μ + 1)) := by ring
  rw [hmul, mul_neg_iff]
  constructor
  · rintro (h0 | ⟨_, hneg⟩ | ⟨hneg, _⟩)
    · exact Or.inl h0
    · exact Or.inr hneg
    · exact absurd hneg (not_lt.mpr (le_of_lt hc2))
  · rintro (h0 | hneg)
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨hc2, hneg⟩)

private lemma int_le_induction {P : ℤ → Prop} {m n : ℤ} (hmn : m ≤ n) (hbase : P m)
    (hstep : ∀ k, m ≤ k → k < n → P k → P (k + 1)) : P n := by
  obtain ⟨d, hd⟩ := Int.le.dest hmn
  subst hd
  have haux : ∀ r : ℕ, r ≤ d → P (m + r) := by
    intro r hr
    induction r with
    | zero => simpa using hbase
    | succ r ih =>
      have hnext := hstep (m + r) (by omega) (by omega) (ih (Nat.le_of_succ_le hr))
      simpa [Nat.cast_succ, add_assoc] using hnext
  exact haux d le_rfl

private lemma nonneg_succ_of_pos_of_not_isGeneralizedZero {a : ℤ → R} {k : ℤ}
    (hk : 0 < a k) (hno : ¬ IsGeneralizedZero a k) : 0 ≤ a (k + 1) := by
  by_contra hlt
  push Not at hlt
  exact hno (isGeneralizedZero_of_mul_neg (mul_neg_of_pos_of_neg hk hlt))

private lemma pos_of_pos_of_no_isGeneralizedZero_lt {a : ℤ → R} {m n : ℤ} (hmn : m ≤ n)
    (hm : 0 < a m) (hno : ∀ k, m ≤ k → k ≤ n → ¬ IsGeneralizedZero a k) :
    0 < a n := by
  refine int_le_induction (P := fun x ↦ 0 < a x) hmn hm fun k hmk hkn hk_pos ↦ ?_
  have hge : 0 ≤ a (k + 1) :=
    nonneg_succ_of_pos_of_not_isGeneralizedZero hk_pos (hno k hmk (by omega))
  refine lt_of_le_of_ne hge (Ne.symm fun h0 ↦ ?_)
  exact hno (k + 1) (by omega) (by omega) (isGeneralizedZero_of_eq_zero h0)

/-- If `a m > 0` and `a` has no generalized zeros in `[m, n)`, then `a n ≥ 0`. -/
theorem nonneg_of_pos_of_no_isGeneralizedZero {a : ℤ → R} {m n : ℤ} (hmn : m ≤ n)
    (hm : 0 < a m) (hno : ∀ k, m ≤ k → k < n → ¬ IsGeneralizedZero a k) :
    0 ≤ a n := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_of_lt hm
  · have hpred_pos : 0 < a (n - 1) :=
      pos_of_pos_of_no_isGeneralizedZero_lt (by omega) hm fun k hmk hkn ↦ hno k hmk (by omega)
    have hsucc : 0 ≤ a (n - 1 + 1) :=
      nonneg_succ_of_pos_of_not_isGeneralizedZero hpred_pos (hno (n - 1) (by omega) (by omega))
    rwa [sub_add_cancel] at hsucc

/-- If `a m < 0` and `a` has no generalized zeros in `[m, n)`, then `a n ≤ 0`. -/
theorem nonpos_of_neg_of_no_isGeneralizedZero {a : ℤ → R} {m n : ℤ} (hmn : m ≤ n)
    (hm : a m < 0) (hno : ∀ k, m ≤ k → k < n → ¬ IsGeneralizedZero a k) :
    a n ≤ 0 := by
  have h := nonneg_of_pos_of_no_isGeneralizedZero (a := -a) hmn (neg_pos.mpr hm)
    fun k hmk hkn ↦ (isGeneralizedZero_neg_iff a k).not.mpr (hno k hmk hkn)
  exact neg_nonneg.mp h

/-- If `a m > 0` and `a` has no generalized zeros in `[m, n]`, then `a n > 0`. -/
theorem pos_of_pos_of_no_isGeneralizedZero {a : ℤ → R} {m n : ℤ} (hmn : m ≤ n)
    (hm : 0 < a m) (hno : ∀ k, m ≤ k → k ≤ n → ¬ IsGeneralizedZero a k) :
    0 < a n :=
  pos_of_pos_of_no_isGeneralizedZero_lt hmn hm hno

/-- If `a m < 0` and `a` has no generalized zeros in `[m, n]`, then `a n < 0`. -/
theorem neg_of_neg_of_no_isGeneralizedZero {a : ℤ → R} {m n : ℤ} (hmn : m ≤ n)
    (hm : a m < 0) (hno : ∀ k, m ≤ k → k ≤ n → ¬ IsGeneralizedZero a k) :
    a n < 0 := by
  have h := pos_of_pos_of_no_isGeneralizedZero (a := -a) hmn (neg_pos.mpr hm)
    fun k hmk hkn ↦ (isGeneralizedZero_neg_iff a k).not.mpr (hno k hmk hkn)
  exact neg_pos.mp h

/-- If `a` has no generalized zeros strictly between `l` and `r` and `0 ≤ a (l + 1)`, then
`0 ≤ a j` for all `j ∈ (l, r]`. -/
theorem nonneg_on_Ioc_of_no_isGeneralizedZero {a : ℤ → R} {l r : ℤ}
    (hno : ∀ j, l < j → j < r → ¬ IsGeneralizedZero a j) (hstart : 0 ≤ a (l + 1)) :
    ∀ j, l < j → j ≤ r → 0 ≤ a j := by
  intro j hlj hjr
  rcases eq_or_lt_of_le (show l + 1 ≤ j by omega) with rfl | hlt
  · exact hstart
  · have hpos : 0 < a (l + 1) :=
      lt_of_le_of_ne hstart (Ne.symm fun h0 ↦
        hno (l + 1) (by omega) (by omega) (isGeneralizedZero_of_eq_zero h0))
    exact nonneg_of_pos_of_no_isGeneralizedZero (by omega) hpos fun k hk1 hkj ↦
      hno k (by omega) (by omega)

/-- If `a` has no generalized zeros strictly between `l` and `r` and `a (l + 1) ≤ 0`, then
`a j ≤ 0` for all `j ∈ (l, r]`. -/
theorem nonpos_on_Ioc_of_no_isGeneralizedZero {a : ℤ → R} {l r : ℤ}
    (hno : ∀ j, l < j → j < r → ¬ IsGeneralizedZero a j) (hstart : a (l + 1) ≤ 0) :
    ∀ j, l < j → j ≤ r → a j ≤ 0 := by
  intro j hlj hjr
  have h := nonneg_on_Ioc_of_no_isGeneralizedZero (a := -a)
    (fun k hlk hkr ↦ (isGeneralizedZero_neg_iff a k).not.mpr (hno k hlk hkr))
    (neg_nonneg.mpr hstart) j hlj hjr
  exact neg_nonneg.mp h

/-- If `a` has no generalized zeros in `(l, ∞)` and `0 ≤ a (l + 1)`, then `0 < a j` for all
`j > l`. -/
theorem pos_on_Ioi_of_no_isGeneralizedZero {a : ℤ → R} {l : ℤ}
    (hno : ∀ j, l < j → ¬ IsGeneralizedZero a j) (hstart : 0 ≤ a (l + 1)) :
    ∀ j, l < j → 0 < a j := by
  intro j hlj
  have hpos : 0 < a (l + 1) :=
    lt_of_le_of_ne hstart (Ne.symm fun h0 ↦
      hno (l + 1) (by omega) (isGeneralizedZero_of_eq_zero h0))
  exact pos_of_pos_of_no_isGeneralizedZero (by omega) hpos fun k hk1 _ ↦ hno k (by omega)

/-- If `a` has no generalized zeros in `(l, ∞)` and `a (l + 1) ≤ 0`, then `a j < 0` for all
`j > l`. -/
theorem neg_on_Ioi_of_no_isGeneralizedZero {a : ℤ → R} {l : ℤ}
    (hno : ∀ j, l < j → ¬ IsGeneralizedZero a j) (hstart : a (l + 1) ≤ 0) :
    ∀ j, l < j → a j < 0 := by
  intro j hlj
  have h := pos_on_Ioi_of_no_isGeneralizedZero (a := -a)
    (fun k hlk ↦ (isGeneralizedZero_neg_iff a k).not.mpr (hno k hlk))
    (neg_nonneg.mpr hstart) j hlj
  exact neg_pos.mp h

/-- If `a` has no generalized zeros in `(l, ∞)` and `0 ≤ a (l + 1)`, then `0 ≤ a j` for all
`j > l`. -/
theorem nonneg_on_Ioi_of_no_isGeneralizedZero {a : ℤ → R} {l : ℤ}
    (hno : ∀ j, l < j → ¬ IsGeneralizedZero a j) (hstart : 0 ≤ a (l + 1)) :
    ∀ j, l < j → 0 ≤ a j :=
  fun j hlj ↦ le_of_lt (pos_on_Ioi_of_no_isGeneralizedZero hno hstart j hlj)

/-- If `a` has no generalized zeros in `(l, ∞)` and `a (l + 1) ≤ 0`, then `a j ≤ 0` for all
`j > l`. -/
theorem nonpos_on_Ioi_of_no_isGeneralizedZero {a : ℤ → R} {l : ℤ}
    (hno : ∀ j, l < j → ¬ IsGeneralizedZero a j) (hstart : a (l + 1) ≤ 0) :
    ∀ j, l < j → a j ≤ 0 :=
  fun j hlj ↦ le_of_lt (neg_on_Ioi_of_no_isGeneralizedZero hno hstart j hlj)

private lemma le_of_backwardDiff_nonneg {a : ℤ → R} {m n : ℤ} (hmn : m ≤ n)
    (hdiff : ∀ j, m < j → j ≤ n → 0 ≤ backwardDiff (1 : ℤ) a j) :
    a m ≤ a n := by
  refine int_le_induction (P := fun x ↦ a m ≤ a x) hmn le_rfl fun k hmk hkn hk_le ↦ ?_
  have hstep : 0 ≤ a (k + 1) - a k := by
    simpa [backwardDiff_apply] using hdiff (k + 1) (by omega) (by omega)
  linarith

/-- If `backwardDiff 1 a j ≥ 0` for all `j ≤ k₁ + 1` and `k₁` is a generalized zero of `a`,
then `a j ≤ 0` for all `j ≤ k₁`. -/
theorem nonpos_on_Iic_of_monotone_of_isGeneralizedZero {a : ℤ → R} {k₁ : ℤ}
    (hmono : ∀ j ≤ k₁ + 1, 0 ≤ backwardDiff (1 : ℤ) a j) (hz : IsGeneralizedZero a k₁) :
    ∀ j ≤ k₁, a j ≤ 0 := by
  intro j hjk
  by_contra hpos
  push Not at hpos
  have h1 : a j ≤ a k₁ :=
    le_of_backwardDiff_nonneg hjk fun i _ hik ↦ hmono i (by omega)
  have h2 : a k₁ ≤ a (k₁ + 1) :=
    le_of_backwardDiff_nonneg (by omega) fun i _ hik ↦ hmono i hik
  have hk1_pos : 0 < a k₁ := lt_of_lt_of_le hpos h1
  have hk2_pos : 0 < a (k₁ + 1) := lt_of_lt_of_le hk1_pos h2
  exact not_lt.mpr hz.mul_nonpos (mul_pos hk1_pos hk2_pos)

/-- If `backwardDiff 1 a j ≤ 0` for all `j ≤ k₁ + 1` and `k₁` is a generalized zero of `a`,
then `0 ≤ a j` for all `j ≤ k₁`. -/
theorem nonneg_on_Iic_of_antitone_of_isGeneralizedZero {a : ℤ → R} {k₁ : ℤ}
    (hanti : ∀ j ≤ k₁ + 1, backwardDiff (1 : ℤ) a j ≤ 0) (hz : IsGeneralizedZero a k₁) :
    ∀ j ≤ k₁, 0 ≤ a j := by
  intro j hjk
  have hmono : ∀ i ≤ k₁ + 1, 0 ≤ backwardDiff (1 : ℤ) (-a) i := by
    intro i hi
    rw [backwardDiff_neg, Pi.neg_apply]
    exact neg_nonneg.mpr (hanti i hi)
  have h := nonpos_on_Iic_of_monotone_of_isGeneralizedZero hmono
    ((isGeneralizedZero_neg_iff a k₁).mpr hz) j hjk
  exact neg_nonpos.mp h

private lemma pos_succ_of_isGeneralizedZero_of_lt {a : ℤ → R} {μ : ℤ}
    (hμ : IsGeneralizedZero a μ) (hlt : a μ < a (μ + 1)) : 0 < a (μ + 1) := by
  rcases isGeneralizedZero_iff_eq_zero_or_mul_neg.mp hμ with h0 | hneg
  · linarith
  · by_contra hle
    push Not at hle
    have hμ_neg : a μ ≤ 0 := le_of_lt (lt_of_lt_of_le hlt hle)
    exact not_le.mpr hneg (mul_nonneg_of_nonpos_of_nonpos hμ_neg hle)

private lemma false_of_no_isGeneralizedZero_backwardDiff_of_pos {a : ℤ → R} {μ ν : ℤ}
    (hμν : μ < ν) (hμ : IsGeneralizedZero a μ) (hν : IsGeneralizedZero a ν)
    (hno : ∀ j, μ < j → j ≤ ν → ¬ IsGeneralizedZero (backwardDiff (1 : ℤ) a) j)
    (hstart : 0 < backwardDiff (1 : ℤ) a (μ + 1)) : False := by
  have hpos : ∀ j, μ < j → j ≤ ν → 0 < backwardDiff (1 : ℤ) a j := fun j hμj hjν ↦
    pos_of_pos_of_no_isGeneralizedZero (by omega) hstart fun k hk1 hkj ↦
      hno k (by omega) (by omega)
  have hlast : 0 ≤ backwardDiff (1 : ℤ) a (ν + 1) :=
    nonneg_of_pos_of_no_isGeneralizedZero (by omega) hstart fun k hk1 hkn ↦
      hno k (by omega) (by omega)
  have hlt1 : a μ < a (μ + 1) := by
    have h := hstart
    rw [backwardDiff_apply, add_sub_cancel_right] at h
    linarith
  have ha1 : 0 < a (μ + 1) := pos_succ_of_isGeneralizedZero_of_lt hμ hlt1
  have haν : a (μ + 1) ≤ a ν :=
    le_of_backwardDiff_nonneg (by omega) fun j hj1 hjν ↦ le_of_lt (hpos j (by omega) hjν)
  have haν1 : a ν ≤ a (ν + 1) := by
    rw [backwardDiff_apply, add_sub_cancel_right] at hlast
    linarith
  have hν_pos : 0 < a ν := lt_of_lt_of_le ha1 haν
  have hν1_pos : 0 < a (ν + 1) := lt_of_lt_of_le hν_pos haν1
  exact not_lt.mpr hν.mul_nonpos (mul_pos hν_pos hν1_pos)

/-- **Discrete Rolle's lemma**: if `a : ℤ → R` has generalized zeros at `μ < ν`, then the
unit-step backward difference `backwardDiff 1 a` has a generalized zero `j` with `μ < j ≤ ν`. -/
theorem exists_isGeneralizedZero_backwardDiff {a : ℤ → R} {μ ν : ℤ} (hμν : μ < ν)
    (hμ : IsGeneralizedZero a μ) (hν : IsGeneralizedZero a ν) :
    ∃ j, μ < j ∧ j ≤ ν ∧ IsGeneralizedZero (backwardDiff (1 : ℤ) a) j := by
  by_contra hno
  push Not at hno
  have hne : backwardDiff (1 : ℤ) a (μ + 1) ≠ 0 := fun h0 ↦
    hno (μ + 1) (by omega) (by omega) (isGeneralizedZero_of_eq_zero h0)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine false_of_no_isGeneralizedZero_backwardDiff_of_pos (a := -a) hμν
      ((isGeneralizedZero_neg_iff a μ).mpr hμ) ((isGeneralizedZero_neg_iff a ν).mpr hν)
      (fun j hμj hjν ↦ ?_) ?_
    · rw [backwardDiff_neg, isGeneralizedZero_neg_iff]
      exact hno j hμj hjν
    · rw [backwardDiff_neg, Pi.neg_apply]
      exact neg_pos.mpr hneg
  · exact false_of_no_isGeneralizedZero_backwardDiff_of_pos hμν hμ hν hno hpos

/-- Given `m + 1` strictly increasing generalized zeros `k₀ < k₁ < ⋯ < kₘ` of `a`, there
exist `m` strictly increasing generalized zeros `ν₀ < ⋯ < νₘ₋₁` of `backwardDiff 1 a`
interlacing `k` (`kᵢ < νᵢ ≤ kᵢ₊₁`). -/
theorem exists_strictMono_isGeneralizedZero_backwardDiff {a : ℤ → R} {m : ℕ}
    {k : Fin (m + 1) → ℤ} (hk : StrictMono k) (hz : ∀ i, IsGeneralizedZero a (k i)) :
    ∃ ν : Fin m → ℤ, StrictMono ν ∧
      (∀ i, k i.castSucc < ν i ∧ ν i ≤ k i.succ) ∧
      (∀ i, IsGeneralizedZero (backwardDiff (1 : ℤ) a) (ν i)) := by
  have hstep : ∀ i : Fin m, ∃ j,
      k i.castSucc < j ∧ j ≤ k i.succ ∧ IsGeneralizedZero (backwardDiff (1 : ℤ) a) j :=
    fun i ↦ exists_isGeneralizedZero_backwardDiff (hk (Fin.castSucc_lt_succ (i := i)))
      (hz i.castSucc) (hz i.succ)
  choose ν hlt hle hzero using hstep
  refine ⟨ν, ?_, fun i ↦ ⟨hlt i, hle i⟩, hzero⟩
  intro i j hij
  exact lt_of_le_of_lt ((hle i).trans (hk.monotone (Fin.succ_le_castSucc_iff.mpr hij))) (hlt j)

/-- If `a` has a finite set `S` of generalized zeros of cardinality at least `m + 1`, then
`backwardDiff 1 a` admits a finite set `T` of generalized zeros of cardinality `m`. -/
theorem exists_finset_isGeneralizedZero_backwardDiff {a : ℤ → R} {m : ℕ} {S : Finset ℤ}
    (hS : ∀ x ∈ S, IsGeneralizedZero a x) (hcard : m + 1 ≤ S.card) :
    ∃ T : Finset ℤ,
      T.card = m ∧ ∀ y ∈ T, IsGeneralizedZero (backwardDiff (1 : ℤ) a) y := by
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let k : Fin (m + 1) → ℤ := fun i ↦ (e ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcard⟩).val
  have hk : StrictMono k := fun _ _ hij ↦ e.strictMono hij
  have hz : ∀ i, IsGeneralizedZero a (k i) := fun i ↦
    hS _ (e ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcard⟩).property
  obtain ⟨ν, hν_mono, _, hν_zero⟩ := exists_strictMono_isGeneralizedZero_backwardDiff hk hz
  refine ⟨Finset.univ.image ν, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hν_mono.injective, Finset.card_fin]
  · intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact hν_zero i

/-- **Unique interlacing**: if `a` has `m + 1` strictly increasing generalized zeros
`k₀ < ⋯ < kₘ` and `backwardDiff 1 a` has at most `m` generalized zeros (every finite set of
generalized zeros of `backwardDiff 1 a` has cardinality at most `m`), then there is a strictly
increasing enumeration `ν : Fin m → ℤ` of all generalized zeros of `backwardDiff 1 a`
interlacing `k` (`kᵢ < νᵢ ≤ kᵢ₊₁`). -/
theorem exists_unique_interlacing_isGeneralizedZero_backwardDiff {a : ℤ → R} {m : ℕ}
    {k : Fin (m + 1) → ℤ} (hk : StrictMono k) (hz : ∀ i, IsGeneralizedZero a (k i))
    (hmax : ∀ T : Finset ℤ,
      (∀ y ∈ T, IsGeneralizedZero (backwardDiff (1 : ℤ) a) y) → T.card ≤ m) :
    ∃ ν : Fin m → ℤ, StrictMono ν ∧
      (∀ i, k i.castSucc < ν i ∧ ν i ≤ k i.succ) ∧
      (∀ i, IsGeneralizedZero (backwardDiff (1 : ℤ) a) (ν i)) ∧
      (∀ y, IsGeneralizedZero (backwardDiff (1 : ℤ) a) y → ∃ i, ν i = y) := by
  obtain ⟨ν, hν_mono, hν_inter, hν_zero⟩ :=
    exists_strictMono_isGeneralizedZero_backwardDiff hk hz
  refine ⟨ν, hν_mono, hν_inter, hν_zero, fun y hy ↦ ?_⟩
  let T : Finset ℤ := Finset.univ.image ν
  have hT_card : T.card = m := by
    rw [Finset.card_image_of_injective _ hν_mono.injective, Finset.card_fin]
  have hyT : y ∈ T := by
    by_contra hy_not
    have hbound : (insert y T).card ≤ m := by
      refine hmax (insert y T) fun z hz' ↦ ?_
      rcases Finset.mem_insert.mp hz' with rfl | hzT
      · exact hy
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hzT
        exact hν_zero i
    rw [Finset.card_insert_of_notMem hy_not, hT_card] at hbound
    omega
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hyT
  exact ⟨i, hi⟩

private lemma not_two_isGeneralizedZero_of_chain {a : ℤ → R} {μ ν : ℤ}
    (h1 : a μ < a (μ + 1)) (h2 : a (μ + 1) ≤ a ν) (h3 : a ν < a (ν + 1)) :
    ¬ (IsGeneralizedZero a μ ∧ IsGeneralizedZero a ν) := by
  rintro ⟨hμ, hν⟩
  have hpos1 : 0 < a (μ + 1) := pos_succ_of_isGeneralizedZero_of_lt hμ h1
  have hposν : 0 < a ν := lt_of_lt_of_le hpos1 h2
  have hposν1 : 0 < a (ν + 1) := lt_trans hposν h3
  exact not_lt.mpr hν.mul_nonpos (mul_pos hposν hposν1)

/-- A sequence strictly increasing on `[m, ∞)` has at most one generalized zero in `[m, ∞)`. -/
theorem not_isGeneralizedZero_of_strictMonoOn_Ici {a : ℤ → R} {m μ ν : ℤ}
    (hmono : StrictMonoOn a (Set.Ici m)) (hmμ : m ≤ μ) (hμν : μ < ν) :
    ¬ (IsGeneralizedZero a μ ∧ IsGeneralizedZero a ν) :=
  not_two_isGeneralizedZero_of_chain
    (hmono hmμ (show m ≤ μ + 1 by omega) (by omega))
    (hmono.monotoneOn (show m ≤ μ + 1 by omega) (show m ≤ ν by omega) (by omega))
    (hmono (show m ≤ ν by omega) (show m ≤ ν + 1 by omega) (by omega))

/-- A sequence strictly decreasing on `[m, ∞)` has at most one generalized zero in `[m, ∞)`. -/
theorem not_isGeneralizedZero_of_strictAntiOn_Ici {a : ℤ → R} {m μ ν : ℤ}
    (hanti : StrictAntiOn a (Set.Ici m)) (hmμ : m ≤ μ) (hμν : μ < ν) :
    ¬ (IsGeneralizedZero a μ ∧ IsGeneralizedZero a ν) := by
  have hmono : StrictMonoOn (-a) (Set.Ici m) := fun x hx y hy hxy ↦
    neg_lt_neg (hanti hx hy hxy)
  rintro ⟨hμ, hν⟩
  exact not_isGeneralizedZero_of_strictMonoOn_Ici hmono hmμ hμν
    ⟨(isGeneralizedZero_neg_iff a μ).mpr hμ, (isGeneralizedZero_neg_iff a ν).mpr hν⟩

/-- A sequence strictly increasing on `(-∞, m + 1]` has at most one generalized zero in
`(-∞, m]`. -/
theorem not_isGeneralizedZero_of_strictMonoOn_Iic {a : ℤ → R} {m μ ν : ℤ}
    (hmono : StrictMonoOn a (Set.Iic (m + 1))) (hμν : μ < ν) (hνm : ν ≤ m) :
    ¬ (IsGeneralizedZero a μ ∧ IsGeneralizedZero a ν) :=
  not_two_isGeneralizedZero_of_chain
    (hmono (show μ ≤ m + 1 by omega) (show μ + 1 ≤ m + 1 by omega) (by omega))
    (hmono.monotoneOn (show μ + 1 ≤ m + 1 by omega) (show ν ≤ m + 1 by omega) (by omega))
    (hmono (show ν ≤ m + 1 by omega) (show ν + 1 ≤ m + 1 by omega) (by omega))

/-- A sequence strictly decreasing on `(-∞, m + 1]` has at most one generalized zero in
`(-∞, m]`. -/
theorem not_isGeneralizedZero_of_strictAntiOn_Iic {a : ℤ → R} {m μ ν : ℤ}
    (hanti : StrictAntiOn a (Set.Iic (m + 1))) (hμν : μ < ν) (hνm : ν ≤ m) :
    ¬ (IsGeneralizedZero a μ ∧ IsGeneralizedZero a ν) := by
  have hmono : StrictMonoOn (-a) (Set.Iic (m + 1)) := fun x hx y hy hxy ↦
    neg_lt_neg (hanti hx hy hxy)
  rintro ⟨hμ, hν⟩
  exact not_isGeneralizedZero_of_strictMonoOn_Iic hmono hμν hνm
    ⟨(isGeneralizedZero_neg_iff a μ).mpr hμ, (isGeneralizedZero_neg_iff a ν).mpr hν⟩

end GeneralizedZeroOrderedRing

section SignStructureBasic

/-- Sequence `b` follows the sign structure of `a` over `S` if for every `n ∈ S`,
`0 ≤ a n * b n` and `a n = 0 → b n = 0`. -/
@[expose] def FollowsSignStructure {ι R : Type*} [Mul R] [Zero R] [LE R]
    (S : Set ι) (b a : ι → R) : Prop :=
  (∀ n ∈ S, 0 ≤ a n * b n) ∧ (∀ n ∈ S, a n = 0 → b n = 0)

/-- Unapplied definitional equation for `FollowsSignStructure`. -/
theorem followsSignStructure_def {ι R : Type*} [Mul R] [Zero R] [LE R] (S : Set ι) :
    FollowsSignStructure (R := R) S =
      fun b a ↦ (∀ n ∈ S, 0 ≤ a n * b n) ∧ (∀ n ∈ S, a n = 0 → b n = 0) :=
  rfl

/-- Definitional characterization of `FollowsSignStructure`. -/
@[simp, grind =]
theorem followsSignStructure_iff {ι R : Type*} [Mul R] [Zero R] [LE R]
    {S : Set ι} {b a : ι → R} :
    FollowsSignStructure S b a ↔
      (∀ n ∈ S, 0 ≤ a n * b n) ∧ (∀ n ∈ S, a n = 0 → b n = 0) :=
  Iff.rfl

/-- Following the sign structure is antitone in the index subset `S`. -/
theorem followsSignStructure_mono {ι R : Type*} [Mul R] [Zero R] [LE R]
    {S₁ S₂ : Set ι} {b a : ι → R} (hS : S₁ ⊆ S₂) (h : FollowsSignStructure S₂ b a) :
    FollowsSignStructure S₁ b a :=
  ⟨fun n hn ↦ h.1 n (hS hn), fun n hn ha ↦ h.2 n (hS hn) ha⟩

/-- The zero sequence follows the sign structure of any sequence over any subset `S`. -/
theorem followsSignStructure_zero_left {ι R : Type*} [MulZeroClass R] [Preorder R]
    (S : Set ι) (a : ι → R) :
    FollowsSignStructure S (0 : ι → R) a :=
  ⟨fun n _ ↦ by rw [Pi.zero_apply, mul_zero], fun _ _ _ ↦ rfl⟩

end SignStructureBasic

section SignStructureOrderedRing

variable {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Every sequence follows its own sign structure over any subset `S`. -/
theorem followsSignStructure_refl (S : Set ι) (a : ι → R) :
    FollowsSignStructure S a a :=
  ⟨fun n _ ↦ mul_self_nonneg (a n), fun _ _ h ↦ h⟩

/-- Following the sign structure is transitive. -/
theorem followsSignStructure_trans {S : Set ι} {c b a : ι → R}
    (hcb : FollowsSignStructure S c b) (hba : FollowsSignStructure S b a) :
    FollowsSignStructure S c a := by
  refine ⟨fun n hn ↦ ?_, fun n hn ha ↦ hcb.2 n hn (hba.2 n hn ha)⟩
  by_cases hb : b n = 0
  · rw [hcb.2 n hn hb, mul_zero]
  · have hbb : 0 < b n * b n := mul_self_pos.mpr hb
    have hprod : 0 ≤ (b n * b n) * (a n * c n) := by
      have heq : (b n * b n) * (a n * c n) = (a n * b n) * (b n * c n) := by ring
      rw [heq]
      exact mul_nonneg (hba.1 n hn) (hcb.1 n hn)
    exact nonneg_of_mul_nonneg_right hprod hbb

/-- Sequences following the sign structure of `a` are closed under pointwise addition. -/
theorem followsSignStructure_add {S : Set ι} {b₁ b₂ a : ι → R}
    (h₁ : FollowsSignStructure S b₁ a) (h₂ : FollowsSignStructure S b₂ a) :
    FollowsSignStructure S (b₁ + b₂) a := by
  refine ⟨fun n hn ↦ ?_, fun n hn ha ↦ ?_⟩
  · rw [Pi.add_apply, mul_add]
    exact add_nonneg (h₁.1 n hn) (h₂.1 n hn)
  · rw [Pi.add_apply, h₁.2 n hn ha, h₂.2 n hn ha, add_zero]

/-- Finite sums of sequences following the sign structure of `a` also follow the sign structure
of `a`. -/
theorem followsSignStructure_sum {κ : Type*} {S : Set ι} {t : Finset κ}
    {A : κ → ι → R} {a : ι → R} (hA : ∀ j ∈ t, FollowsSignStructure S (A j) a) :
    FollowsSignStructure S (∑ j ∈ t, A j) a :=
  Finset.sum_induction A (fun f ↦ FollowsSignStructure S f a)
    (fun _ _ hf hg ↦ followsSignStructure_add hf hg) (followsSignStructure_zero_left S a) hA

/-- Scaling by a nonnegative scalar preserves following the sign structure of `a`. -/
theorem followsSignStructure_smul_nonneg {S : Set ι} {b a : ι → R} {c : R}
    (hc : 0 ≤ c) (h : FollowsSignStructure S b a) :
    FollowsSignStructure S (c • b) a := by
  refine ⟨fun n hn ↦ ?_, fun n hn ha ↦ ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_nonneg hc (h.1 n hn)
  · rw [Pi.smul_apply, smul_eq_mul, h.2 n hn ha, mul_zero]

/-- Convex combinations of sequences following the sign structure of `a` also follow the sign
structure of `a`. -/
theorem followsSignStructure_convex {S : Set ι} {b₁ b₂ a : ι → R} {τ : R}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (h₁ : FollowsSignStructure S b₁ a) (h₂ : FollowsSignStructure S b₂ a) :
    FollowsSignStructure S (τ • b₁ + (1 - τ) • b₂) a :=
  followsSignStructure_add
    (followsSignStructure_smul_nonneg hτ0 h₁)
    (followsSignStructure_smul_nonneg (sub_nonneg.mpr hτ1) h₂)

/-- If every sequence in a finite family `A` follows the sign structure of `p` over `S`, then at
every `k ∈ S` there is no cancellation in the sum `∑ j ∈ t, A j k`:
`∑ j ∈ t, |A j k| = |∑ j ∈ t, A j k|`. -/
theorem sum_abs_eq_abs_sum_of_followsSignStructure {κ : Type*} {S : Set ι}
    {t : Finset κ} {A : κ → ι → R} {p : ι → R}
    (hA : ∀ j ∈ t, FollowsSignStructure S (A j) p) {k : ι} (hk : k ∈ S) :
    ∑ j ∈ t, |A j k| = |∑ j ∈ t, A j k| := by
  rcases lt_trichotomy (p k) 0 with hneg | hzero | hpos
  · have hnonpos : ∀ j ∈ t, A j k ≤ 0 := fun j hj ↦
      nonpos_of_mul_nonneg_right ((hA j hj).1 k hk) hneg
    have hsum_nonpos : ∑ j ∈ t, A j k ≤ 0 := Finset.sum_nonpos hnonpos
    rw [abs_of_nonpos hsum_nonpos, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ abs_of_nonpos (hnonpos j hj)
  · have hzero' : ∀ j ∈ t, A j k = 0 := fun j hj ↦ (hA j hj).2 k hk hzero
    rw [Finset.sum_eq_zero fun j hj ↦ by rw [hzero' j hj, abs_zero],
      Finset.sum_eq_zero hzero', abs_zero]
  · have hnonneg : ∀ j ∈ t, 0 ≤ A j k := fun j hj ↦
      nonneg_of_mul_nonneg_right ((hA j hj).1 k hk) hpos
    have hsum_nonneg : 0 ≤ ∑ j ∈ t, A j k := Finset.sum_nonneg hnonneg
    rw [abs_of_nonneg hsum_nonneg]
    exact Finset.sum_congr rfl fun j hj ↦ abs_of_nonneg (hnonneg j hj)

/-- If every sequence in a finite family `A` follows the sign structure of `p` over `S` and
`∑ j ∈ t, A j k = p k`, then `∑ j ∈ t, |A j k| = |p k|`. -/
theorem sum_abs_eq_abs_of_followsSignStructure_of_sum_eq {κ : Type*} {S : Set ι}
    {t : Finset κ} {A : κ → ι → R} {p : ι → R}
    (hA : ∀ j ∈ t, FollowsSignStructure S (A j) p) {k : ι} (hk : k ∈ S)
    (hsum : ∑ j ∈ t, A j k = p k) :
    ∑ j ∈ t, |A j k| = |p k| := by
  rw [sum_abs_eq_abs_sum_of_followsSignStructure hA hk, hsum]

end SignStructureOrderedRing

section Witnesses

/-- Non-vacuity witness on `ℤ`: there exist integer sequences admitting both a vanishing
generalized zero and a nonvanishing strict sign-change generalized zero. -/
theorem exists_isGeneralizedZero_int :
    (∃ (a : ℤ → ℤ) (μ : ℤ), a μ = 0 ∧ IsGeneralizedZero a μ) ∧
      (∃ (a : ℤ → ℤ) (μ : ℤ), a μ ≠ 0 ∧ IsGeneralizedZero a μ) := by
  refine ⟨⟨id, 0, rfl, isGeneralizedZero_of_eq_zero rfl⟩,
    ⟨fun n ↦ 2 * n + 1, -1, by decide, ?_⟩⟩
  exact isGeneralizedZero_of_mul_neg (by decide)

/-- Non-tautology and sharpness witness on `ℤ`: an index `μ` with `a μ ≠ 0` and
`a (μ + 1) = 0` satisfies `a μ * a (μ + 1) = 0 ≤ 0` yet is not a generalized zero of `a`. -/
theorem exists_not_isGeneralizedZero_mul_eq_zero_int :
    ∃ (a : ℤ → ℤ) (μ : ℤ),
      a μ ≠ 0 ∧ a (μ + 1) = 0 ∧ a μ * a (μ + 1) = 0 ∧ ¬ IsGeneralizedZero a μ := by
  refine ⟨id, -1, by decide, by decide, by decide, ?_⟩
  simp only [isGeneralizedZero_iff, id_eq]
  decide

/-- Non-vacuity witness on `ℤ`: there exist distinct nonzero sequences `b ≠ a` such that `b`
follows the sign structure of `a` over `Set.univ`. -/
theorem exists_followsSignStructure_int :
    ∃ (b a : ℤ → ℤ), b ≠ a ∧ FollowsSignStructure Set.univ b a := by
  refine ⟨fun n ↦ 2 * n, id, ?_, ?_⟩
  · intro h
    have h1 : (2 : ℤ) * 1 = 1 := congr_fun h 1
    omega
  · refine ⟨fun n _ ↦ ?_, fun n _ hn ↦ ?_⟩
    · change 0 ≤ n * (2 * n)
      have hsq : 0 ≤ n * n := mul_self_nonneg n
      linarith
    · change n = 0 at hn
      change 2 * n = 0
      omega

/-- Non-symmetry and non-tautology witness on `ℤ`: `FollowsSignStructure` is not symmetric,
because a sequence may vanish at points where the reference sequence is nonzero. -/
theorem exists_followsSignStructure_not_symm_int :
    ∃ (b a : ℤ → ℤ),
      FollowsSignStructure Set.univ b a ∧ ¬ FollowsSignStructure Set.univ a b := by
  refine ⟨fun n ↦ if n = 0 then 0 else 1, fun _ ↦ 1, ?_, ?_⟩
  · refine ⟨fun n _ ↦ ?_, fun _ _ h ↦ absurd h one_ne_zero⟩
    dsimp only
    split_ifs <;> decide
  · intro h
    have h0 := h.2 0 (Set.mem_univ 0) (by decide)
    exact one_ne_zero h0

end Witnesses
