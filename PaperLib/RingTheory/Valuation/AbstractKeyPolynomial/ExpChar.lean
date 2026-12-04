/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Characteristic Exponents of Additive Field and Polynomial Valuations

This module develops ultrametric helpers, real-value extraction for `WithTop ℝ`-valued domain
valuations, and the theory of the **characteristic exponent** of additive valuations on fields
and univariate polynomial rings `K[X]` under standard Lean axioms.

Given a field `K`, a linearly ordered abelian group with top `Γ₀`, and an additive valuation
`w : AddValuation K Γ₀`, the **characteristic exponent** `PaperLib.AddValuation.expChar w` is
`ringExpChar` of the residue field of `(AddValuation.toValuation w).valuationSubring`; for a
polynomial valuation `ν : AddValuation K[X] Γ₀`, `PaperLib.AddValuation.polyExpChar ν` is the
characteristic exponent of `ν.comap Polynomial.C`. Over any
`LinearOrderedAddCommGroupWithTop Γ₀`, this module proves integer-cast divisibility,
residue-characteristic, equal-versus-mixed-characteristic, and polynomial-scaling characterizations
of the characteristic exponent, together with the canonical `X`-adic trailing-degree valuation
`PaperLib.Polynomial.gaussTrailAddValuation` and witnesses in both characteristic exponent `1`
(`ℚ[X]`) and prime characteristic exponent `2` (`(ZMod 2)[X]`).

## Main definitions

* `PaperLib.AddValuation.valReal`: totalized real-value extraction `(ν x).untopD 0` for
  `WithTop ℝ`-valued additive valuations.
* `PaperLib.AddValuation.expChar`: characteristic exponent of an additive field valuation, defined
  as the exponential characteristic of its residue field.
* `PaperLib.AddValuation.polyExpChar`: characteristic exponent of a polynomial additive valuation
  `ν : AddValuation K[X] Γ₀`, defined via restriction along `Polynomial.C`.
* `PaperLib.Polynomial.gaussTrailAddValuation`: canonical `X`-adic trailing-degree additive
  valuation on `K[X]` with values in `WithTop ℝ`.

## Main results

* `PaperLib.AddValuation.map_natCast_nonneg`, `PaperLib.AddValuation.map_intCast_nonneg`,
  `PaperLib.AddValuation.map_sum_eq_inf_of_unique_min`,
  `PaperLib.AddValuation.top_iff_eq_zero_of_supp_eq_bot`,
  `PaperLib.AddValuation.ne_top_iff_ne_zero_of_supp_eq_bot`: ultrametric and trivial-support API.
* `PaperLib.AddValuation.valReal_mul`, `PaperLib.AddValuation.valReal_pow`,
  `PaperLib.AddValuation.valReal_le_iff`, `PaperLib.AddValuation.valReal_lt_iff`: multiplicativity
  and order compatibility of `valReal` on domain valuations.
* `PaperLib.AddValuation.expChar_pos`, `PaperLib.AddValuation.expChar_eq_one_or_prime`,
  `PaperLib.AddValuation.one_lt_expChar_iff_prime`: positivity and prime-or-one dichotomy.
* `PaperLib.AddValuation.map_natCast_pos_iff`, `PaperLib.AddValuation.map_natCast_eq_zero_iff`,
  `PaperLib.AddValuation.map_intCast_pos_iff_ringChar_dvd`,
  `PaperLib.AddValuation.map_intCast_pos_iff`, `PaperLib.AddValuation.map_intCast_eq_zero_iff`,
  `PaperLib.AddValuation.expChar_eq_one_iff_forall_intCast_eq_zero`,
  `PaperLib.AddValuation.expChar_eq_prime_iff_pos`,
  `PaperLib.AddValuation.expChar_eq_prime_iff_forall_intCast_pos`: integer-cast and
  prime-characteristic characterizations of `expChar`.
* `PaperLib.AddValuation.map_expChar_eq_top_iff_charP`,
  `PaperLib.AddValuation.map_expChar_lt_top_iff_charZero`,
  `PaperLib.AddValuation.map_intCast_eq_zero_of_not_dvd`,
  `PaperLib.AddValuation.map_pow_expChar_mul_intCast`: equal versus mixed characteristic and
  `p`-adic scaling on `ℤ`.
* `PaperLib.AddValuation.poly_map_natCast_pos_iff`,
  `PaperLib.AddValuation.poly_map_natCast_eq_zero_iff`,
  `PaperLib.AddValuation.poly_map_intCast_mul_eq`,
  `PaperLib.AddValuation.poly_map_intCast_mul_ge_of_dvd`,
  `PaperLib.AddValuation.poly_map_intCast_mul_gt_of_dvd`: polynomial scaling under integer casts.
* `PaperLib.AddValuation.polyExpChar_gaussTrail_rat`,
  `PaperLib.AddValuation.polyExpChar_gaussTrail_zmod2`: witnesses for characteristic exponent `1`
  on `ℚ[X]` and prime characteristic exponent `2` on `(ZMod 2)[X]`.

## References

* S. Mac Lane, *A construction for absolute values in polynomial rings*, Trans. Amer. Math. Soc.
  40 (1936), 363–395, DOI: `10.1090/s0002-9947-1936-1501879-8`.
* O. Zariski and P. Samuel, *Commutative Algebra*, Vol. II, Springer (1960),
  DOI: `10.1007/978-3-662-29244-0`.
* N. Bourbaki, *Commutative Algebra. Chapters 1–7*, Springer-Verlag, Berlin (1989),
  ISBN `3-540-19371-5`.
* M. Vaquié, *Extension d'une valuation*, Trans. Amer. Math. Soc. 359 (2007), 3439–3481,
  DOI: `10.1090/s0002-9947-07-04184-0`.
* J. Novacoski and M. Spivakovsky, *Key polynomials and pseudo-convergent sequences*, J. Algebra
  495 (2018), 199–219, DOI: `10.1016/j.jalgebra.2017.11.006`.

## Tags

additive valuation, characteristic exponent, residue field, ultrametric inequality, Gauss valuation
-/

open scoped Polynomial

public section

namespace PaperLib.AddValuation

open _root_.AddValuation (toValuation mem_supp_iff top_iff ne_top_iff)

/-! ### 1. Domain additive valuations and real extraction -/

section Ultrametric

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedAddCommMonoidWithTop Γ₀]

/-- Every natural number has nonnegative additive valuation. -/
theorem map_natCast_nonneg (v : AddValuation R Γ₀) : ∀ n : ℕ, (0 : Γ₀) ≤ v (n : R)
  | 0 => by simp
  | n + 1 => by
      rw [Nat.cast_add, Nat.cast_one]
      exact v.map_le_add (map_natCast_nonneg v n) (by simp)

/-- Every integer has nonnegative additive valuation. -/
theorem map_intCast_nonneg (v : AddValuation R Γ₀) (n : ℤ) : (0 : Γ₀) ≤ v (n : R) := by
  cases n with
  | ofNat k =>
      rw [Int.ofNat_eq_natCast, Int.cast_natCast]
      exact map_natCast_nonneg v k
  | negSucc k =>
      rw [Int.cast_negSucc, v.map_neg]
      exact map_natCast_nonneg v (k + 1)

/-- If a single summand in a finite sum has strictly smallest additive valuation, then the
valuation of the sum equals the valuation of that unique minimizer. -/
theorem map_sum_eq_inf_of_unique_min {ι : Type*} (v : AddValuation R Γ₀)
    {s : Finset ι} {f : ι → R} {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hmin : ∀ i ∈ s, i ≠ i₀ → v (f i₀) < v (f i)) :
    v (∑ i ∈ s, f i) = v (f i₀) := by
  classical
  rw [← Finset.add_sum_erase _ _ hi₀]
  by_cases htop : v (f i₀) = ⊤
  · have herase : s.erase i₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
      not_top_lt (htop ▸ hmin i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))
    simp [herase]
  · exact v.map_add_eq_of_lt_left (v.map_lt_sum htop fun i hi ↦
      hmin i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))

end Ultrametric

section DomainSupp

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedAddCommMonoidWithTop Γ₀]

/-- For an additive valuation with trivial support `ν.supp = ⊥`, an element has infinite
valuation if and only if it is zero. -/
theorem top_iff_eq_zero_of_supp_eq_bot {ν : AddValuation R Γ₀} (hν : ν.supp = ⊥) {x : R} :
    ν x = (⊤ : Γ₀) ↔ x = 0 := by rw [← mem_supp_iff, hν, Ideal.mem_bot]

/-- For an additive valuation with trivial support `ν.supp = ⊥`, an element has finite valuation
if and only if it is nonzero. -/
theorem ne_top_iff_ne_zero_of_supp_eq_bot {ν : AddValuation R Γ₀} (hν : ν.supp = ⊥)
    {x : R} : ν x ≠ (⊤ : Γ₀) ↔ x ≠ 0 := (top_iff_eq_zero_of_supp_eq_bot hν).not

end DomainSupp

section ValReal

section Ring

variable {R : Type*} [Ring R]

/-- Real extraction of a real-valued additive valuation `ν : AddValuation R (WithTop ℝ)`,
returning `0` on elements with infinite valuation and the underlying real number otherwise. -/
@[expose] noncomputable def valReal (ν : AddValuation R (WithTop ℝ)) (x : R) : ℝ :=
  (ν x).untopD 0

/-- Definitional unfolding of `PaperLib.AddValuation.valReal`. -/
theorem valReal_def (ν : AddValuation R (WithTop ℝ)) (x : R) :
    valReal ν x = (ν x).untopD 0 := rfl

/-- Real extraction vanishes at `0`. -/
@[simp, grind =]
theorem valReal_zero (ν : AddValuation R (WithTop ℝ)) : valReal ν 0 = 0 := by simp [valReal_def]

/-- Real extraction vanishes at `1`. -/
@[simp, grind =]
theorem valReal_one (ν : AddValuation R (WithTop ℝ)) : valReal ν 1 = 0 := by
  rw [valReal_def, ν.map_one]; exact WithTop.untopD_coe 0 0

/-- Real extraction is invariant under negation. -/
@[simp, grind =]
theorem valReal_neg (ν : AddValuation R (WithTop ℝ)) (x : R) :
    valReal ν (-x) = valReal ν x := by
  simp [valReal_def]

/-- Coercing `valReal ν x` back to `WithTop ℝ` recovers `ν x` whenever `ν x ≠ ⊤`. -/
@[simp]
theorem coe_valReal_of_ne_top (ν : AddValuation R (WithTop ℝ)) {x : R} (hx : ν x ≠ ⊤) :
    (valReal ν x : WithTop ℝ) = ν x := by
  rw [valReal_def]
  cases h : ν x with
  | top => exact absurd h hx
  | coe r => simp [WithTop.untopD_coe]

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- For a domain additive valuation (`ν.supp = ⊥`), coercing `valReal ν x` back to `WithTop ℝ`
recovers `ν x` whenever `x ≠ 0`. -/
theorem coe_valReal_of_ne_zero {ν : AddValuation R (WithTop ℝ)} (hν : ν.supp = ⊥)
    {x : R} (hx : x ≠ 0) : (valReal ν x : WithTop ℝ) = ν x :=
  coe_valReal_of_ne_top ν ((ne_top_iff_ne_zero_of_supp_eq_bot hν).mpr hx)

/-- Real valuations are additive on products of nonzero elements when `ν.supp = ⊥`. -/
theorem valReal_mul {ν : AddValuation R (WithTop ℝ)} (hν : ν.supp = ⊥)
    {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    valReal ν (x * y) = valReal ν x + valReal ν y := by
  have hxy : ν (x * y) = ((valReal ν x + valReal ν y : ℝ) : WithTop ℝ) := by
    rw [ν.map_mul, ← coe_valReal_of_ne_zero hν hx, ← coe_valReal_of_ne_zero hν hy,
      WithTop.coe_add]
  exact WithTop.coe_injective ((coe_valReal_of_ne_top ν (hxy ▸ WithTop.coe_ne_top)).trans hxy)

/-- Real valuations scale multiplicatively on powers of nonzero elements when `ν.supp = ⊥`. -/
theorem valReal_pow {ν : AddValuation R (WithTop ℝ)} (hν : ν.supp = ⊥)
    {x : R} (hx : x ≠ 0) (n : ℕ) : valReal ν (x ^ n) = (n : ℝ) * valReal ν x := by
  have hxn : ν (x ^ n) = (((n : ℝ) * valReal ν x : ℝ) : WithTop ℝ) := by
    rw [ν.map_pow, ← coe_valReal_of_ne_zero hν hx, ← WithTop.coe_nsmul, nsmul_eq_mul]
  exact WithTop.coe_injective ((coe_valReal_of_ne_top ν (hxn ▸ WithTop.coe_ne_top)).trans hxn)

/-- On nonzero elements of a valuation with trivial support, `valReal` preserves nonstrict
inequalities. -/
theorem valReal_le_iff {ν : AddValuation R (WithTop ℝ)} (hν : ν.supp = ⊥)
    {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) : valReal ν x ≤ valReal ν y ↔ ν x ≤ ν y := by
  rw [← coe_valReal_of_ne_zero hν hx, ← coe_valReal_of_ne_zero hν hy, WithTop.coe_le_coe]

/-- On nonzero elements of a valuation with trivial support, `valReal` preserves strict
inequalities. -/
theorem valReal_lt_iff {ν : AddValuation R (WithTop ℝ)} (hν : ν.supp = ⊥)
    {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) : valReal ν x < valReal ν y ↔ ν x < ν y := by
  rw [← coe_valReal_of_ne_zero hν hx, ← coe_valReal_of_ne_zero hν hy, WithTop.coe_lt_coe]

end CommRing

end ValReal

/-! ### 2. Characteristic exponent of field and polynomial valuations -/

section ExpChar

variable {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]

/-- The characteristic exponent of a field valuation `w : AddValuation K Γ₀`, defined as the
exponential characteristic of the residue field of its valuation subring: it equals the residue
characteristic when positive and `1` when the residue characteristic is zero. -/
@[expose] noncomputable def expChar (w : AddValuation K Γ₀) : ℕ :=
  ringExpChar (IsLocalRing.ResidueField (toValuation w).valuationSubring)

/-- Definitional unfolding of `PaperLib.AddValuation.expChar`. -/
theorem expChar_def (w : AddValuation K Γ₀) :
    expChar w = ringExpChar (IsLocalRing.ResidueField (toValuation w).valuationSubring) := rfl

/-- The characteristic exponent of a polynomial valuation `ν : AddValuation K[X] Γ₀`, defined as
the characteristic exponent of its restriction `ν.comap Polynomial.C` to `K`. -/
@[expose] noncomputable def polyExpChar (ν : AddValuation K[X] Γ₀) : ℕ :=
  expChar (ν.comap _root_.Polynomial.C)

/-- Definitional unfolding of `PaperLib.AddValuation.polyExpChar`. -/
theorem polyExpChar_def (ν : AddValuation K[X] Γ₀) :
    polyExpChar ν = expChar (ν.comap _root_.Polynomial.C) := rfl

/-- The characteristic exponent of an additive valuation on a field is strictly positive. -/
theorem expChar_pos (w : AddValuation K Γ₀) : 0 < expChar w := by
  rw [expChar_def]
  exact _root_.expChar_pos
    (IsLocalRing.ResidueField (toValuation w).valuationSubring) _

/-- The characteristic exponent of an additive valuation on a field is either `1` or prime. -/
theorem expChar_eq_one_or_prime (w : AddValuation K Γ₀) :
    expChar w = 1 ∨ Nat.Prime (expChar w) := by
  rw [expChar_def]
  exact (_root_.expChar_is_prime_or_one
    (IsLocalRing.ResidueField (toValuation w).valuationSubring) _).symm

/-- The characteristic exponent of a field valuation exceeds `1` if and only if it is prime. -/
theorem one_lt_expChar_iff_prime (w : AddValuation K Γ₀) :
    1 < expChar w ↔ Nat.Prime (expChar w) :=
  ⟨fun h ↦ (expChar_eq_one_or_prime w).resolve_left (by omega), Nat.Prime.one_lt⟩

/-- A natural number `n : ℕ` has strictly positive valuation under `w` if and only if its image in
the residue field of `(toValuation w).valuationSubring` is zero. -/
theorem map_natCast_pos_iff_residue_eq_zero (w : AddValuation K Γ₀) (n : ℕ) :
    (0 : Γ₀) < w (n : K) ↔
      (n : IsLocalRing.ResidueField (toValuation w).valuationSubring) = 0 := by
  let A := (toValuation w).valuationSubring
  rw [show (n : IsLocalRing.ResidueField A) = IsLocalRing.residue A (n : A) by rw [map_natCast],
    IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  change (0 : Γ₀) < w (n : K) ↔ (toValuation w) ((n : A) : K) < 1
  rw [show ((n : A) : K) = (n : K) from map_natCast A.subtype n]; rfl

/-- An integer `n : ℤ` has strictly positive valuation under `w` if and only if its image in the
residue field of `(toValuation w).valuationSubring` is zero. -/
theorem map_intCast_pos_iff_residue_eq_zero (w : AddValuation K Γ₀) (n : ℤ) :
    (0 : Γ₀) < w (n : K) ↔
      (n : IsLocalRing.ResidueField (toValuation w).valuationSubring) = 0 := by
  let A := (toValuation w).valuationSubring
  rw [show (n : IsLocalRing.ResidueField A) = IsLocalRing.residue A (n : A) by rw [map_intCast],
    IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  change (0 : Γ₀) < w (n : K) ↔ (toValuation w) ((n : A) : K) < 1
  rw [show ((n : A) : K) = (n : K) from map_intCast A.subtype n]; rfl

/-- An integer `n : ℤ` has strictly positive valuation under `w` if and only if the characteristic
of the residue field of `(toValuation w).valuationSubring` divides `n`. -/
theorem map_intCast_pos_iff_ringChar_dvd (w : AddValuation K Γ₀) (n : ℤ) :
    (0 : Γ₀) < w (n : K) ↔
      (ringChar (IsLocalRing.ResidueField (toValuation w).valuationSubring) : ℤ) ∣ n :=
  (map_intCast_pos_iff_residue_eq_zero w n).trans (CharP.intCast_eq_zero_iff _ _ n)

/-- For a nonzero natural number `n`, we have `0 < w (n : K)` if and only if the residue
characteristic exponent is prime (`1 < expChar w`) and divides `n`. -/
theorem map_natCast_pos_iff (w : AddValuation K Γ₀) {n : ℕ} (hn : n ≠ 0) :
    (0 : Γ₀) < w (n : K) ↔ 1 < expChar w ∧ expChar w ∣ n := by
  rw [map_natCast_pos_iff_residue_eq_zero w n]
  let κ := IsLocalRing.ResidueField (toValuation w).valuationSubring
  obtain ⟨q, hq⟩ := ExpChar.exists κ
  rw [show expChar w = q from ringExpChar.eq κ q]
  cases hq with
  | zero => simp [Nat.cast_eq_zero, hn]
  | prime hp =>
      have : CharP κ q := ‹_›
      simp [CharP.cast_eq_zero_iff κ q n, hp.one_lt]

/-- For a nonzero integer `n`, we have `0 < w (n : K)` if and only if the residue characteristic
exponent is prime (`1 < expChar w`) and divides `n`. -/
theorem map_intCast_pos_iff (w : AddValuation K Γ₀) {n : ℤ} (hn : n ≠ 0) :
    (0 : Γ₀) < w (n : K) ↔ 1 < expChar w ∧ (expChar w : ℤ) ∣ n := by
  rw [map_intCast_pos_iff_residue_eq_zero w n]
  let κ := IsLocalRing.ResidueField (toValuation w).valuationSubring
  obtain ⟨q, hq⟩ := ExpChar.exists κ
  rw [show expChar w = q from ringExpChar.eq κ q]
  cases hq with
  | zero => simp [Int.cast_eq_zero, hn]
  | prime hp =>
      have : CharP κ q := ‹_›
      simp [CharP.intCast_eq_zero_iff κ q n, hp.one_lt]

/-- For a nonzero natural number `n`, we have `w (n : K) = 0` if and only if either the
characteristic exponent is `1` or it does not divide `n`. -/
theorem map_natCast_eq_zero_iff_of_ne_zero (w : AddValuation K Γ₀) {n : ℕ} (hn : n ≠ 0) :
    w (n : K) = 0 ↔ expChar w = 1 ∨ ¬ expChar w ∣ n := by
  have h0 : w (n : K) = 0 ↔ ¬ (0 : Γ₀) < w (n : K) :=
    ⟨fun h ↦ by simp [h], fun h ↦ le_antisymm (not_lt.mp h) (map_natCast_nonneg w n)⟩
  rw [h0, map_natCast_pos_iff w hn, not_and_or,
    show (¬ 1 < expChar w ↔ expChar w = 1) by have := expChar_pos w; omega]

/-- For any natural number `n`, we have `w (n : K) = 0` if and only if `n ≠ 0` and either
`expChar w = 1` or `¬ expChar w ∣ n`. -/
theorem map_natCast_eq_zero_iff (w : AddValuation K Γ₀) (n : ℕ) :
    w (n : K) = 0 ↔ n ≠ 0 ∧ (expChar w = 1 ∨ ¬ expChar w ∣ n) := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn, map_natCast_eq_zero_iff_of_ne_zero w hn]

/-- For a nonzero integer `n`, we have `w (n : K) = 0` if and only if either the characteristic
exponent is `1` or it does not divide `n`. -/
theorem map_intCast_eq_zero_iff_of_ne_zero (w : AddValuation K Γ₀) {n : ℤ} (hn : n ≠ 0) :
    w (n : K) = 0 ↔ expChar w = 1 ∨ ¬ (expChar w : ℤ) ∣ n := by
  have h0 : w (n : K) = 0 ↔ ¬ (0 : Γ₀) < w (n : K) :=
    ⟨fun h ↦ by simp [h], fun h ↦ le_antisymm (not_lt.mp h) (map_intCast_nonneg w n)⟩
  rw [h0, map_intCast_pos_iff w hn, not_and_or,
    show (¬ 1 < expChar w ↔ expChar w = 1) by have := expChar_pos w; omega]

/-- For any integer `n`, we have `w (n : K) = 0` if and only if `n ≠ 0` and either `expChar w = 1`
or `¬ (expChar w : ℤ) ∣ n`. -/
theorem map_intCast_eq_zero_iff (w : AddValuation K Γ₀) (n : ℤ) :
    w (n : K) = 0 ↔ n ≠ 0 ∧ (expChar w = 1 ∨ ¬ (expChar w : ℤ) ∣ n) := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn, map_intCast_eq_zero_iff_of_ne_zero w hn]

/-- When `1 < expChar w`, a natural number has strictly positive valuation iff `expChar w ∣ n`. -/
theorem map_natCast_pos_iff_dvd_of_one_lt_expChar (w : AddValuation K Γ₀)
    (hp : 1 < expChar w) (n : ℕ) : (0 : Γ₀) < w (n : K) ↔ expChar w ∣ n := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [map_natCast_pos_iff w hn]; simp [hp]

/-- When `1 < expChar w`, a natural number has zero valuation iff `¬ expChar w ∣ n`. -/
theorem map_natCast_eq_zero_iff_not_dvd_of_one_lt_expChar (w : AddValuation K Γ₀)
    (hp : 1 < expChar w) (n : ℕ) : w (n : K) = 0 ↔ ¬ expChar w ∣ n := by
  have h0 : w (n : K) = 0 ↔ ¬ (0 : Γ₀) < w (n : K) :=
    ⟨fun h ↦ by simp [h], fun h ↦ le_antisymm (not_lt.mp h) (map_natCast_nonneg w n)⟩
  rw [h0, map_natCast_pos_iff_dvd_of_one_lt_expChar w hp n]

/-- When `1 < expChar w`, the characteristic exponent itself has strictly positive valuation. -/
theorem map_expChar_pos_of_one_lt_expChar (w : AddValuation K Γ₀) (hp : 1 < expChar w) :
    (0 : Γ₀) < w (expChar w : K) :=
  (map_natCast_pos_iff_dvd_of_one_lt_expChar w hp (expChar w)).mpr dvd_rfl

/-- When `expChar w = 1`, every nonzero natural number has valuation `0`. -/
theorem map_natCast_eq_zero_of_expChar_eq_one (w : AddValuation K Γ₀) (h1 : expChar w = 1)
    {n : ℕ} (hn : n ≠ 0) : w (n : K) = 0 :=
  (map_natCast_eq_zero_iff_of_ne_zero w hn).mpr (Or.inl h1)

/-- The characteristic exponent of `w` equals `1` if and only if every nonzero integer has
valuation `0`. -/
theorem expChar_eq_one_iff_forall_intCast_eq_zero (w : AddValuation K Γ₀) :
    expChar w = 1 ↔ ∀ n : ℤ, n ≠ 0 → w (n : K) = 0 := by
  constructor
  · intro h1 n hn
    exact (map_intCast_eq_zero_iff_of_ne_zero w hn).mpr (Or.inl h1)
  · intro hall
    by_contra hne
    have hgt : 1 < expChar w := by have := expChar_pos w; omega
    have hpos : (0 : Γ₀) < w ((expChar w : ℤ) : K) := by
      simpa using map_expChar_pos_of_one_lt_expChar w hgt
    have hzero : w ((expChar w : ℤ) : K) = 0 :=
      hall (expChar w : ℤ) (Int.natCast_ne_zero.mpr (expChar_pos w).ne')
    exact lt_irrefl (0 : Γ₀) (hzero ▸ hpos)

/-- For a prime `q`, the characteristic exponent of `w` equals `q` if and only if
`0 < w (q : K)`. -/
theorem expChar_eq_prime_iff_pos (w : AddValuation K Γ₀) {q : ℕ} (hq : q.Prime) :
    expChar w = q ↔ (0 : Γ₀) < w (q : K) := by
  constructor
  · rintro rfl
    exact map_expChar_pos_of_one_lt_expChar w hq.one_lt
  · intro hpos
    obtain ⟨hgt, hdvd⟩ := (map_natCast_pos_iff w hq.ne_zero).mp hpos
    have hp : (expChar w).Prime := (one_lt_expChar_iff_prime w).mp hgt
    exact ((Nat.dvd_prime hq).mp hdvd).resolve_left hp.ne_one

/-- For a prime `q`, the characteristic exponent of `w` equals `q` if and only if an integer `n` has
strictly positive valuation precisely when `q ∣ n`. -/
theorem expChar_eq_prime_iff_forall_intCast_pos (w : AddValuation K Γ₀) {q : ℕ}
    (hq : q.Prime) :
    expChar w = q ↔ ∀ n : ℤ, ((0 : Γ₀) < w (n : K) ↔ (q : ℤ) ∣ n) := by
  constructor
  · intro heq n
    by_cases hn : n = 0
    · subst hn; simp
    · rw [map_intCast_pos_iff w hn, heq]
      simp [hq.one_lt]
  · intro hall
    exact (expChar_eq_prime_iff_pos w hq).mpr (by simpa using (hall (q : ℤ)).mpr dvd_rfl)

/-- When `1 < expChar w`, the valuation of `expChar w` in `K` is `⊤` if and only if `K` has
characteristic `expChar w` (equal characteristic `p`). -/
theorem map_expChar_eq_top_iff_charP (w : AddValuation K Γ₀) (hp : 1 < expChar w) :
    w (expChar w : K) = ⊤ ↔ CharP K (expChar w) := by
  rw [top_iff, CharP.charP_iff_prime_eq_zero ((one_lt_expChar_iff_prime w).mp hp)]

/-- When `1 < expChar w`, the valuation of `expChar w` in `K` is `⊤` if and only if
`ringChar K = expChar w`. -/
theorem map_expChar_eq_top_iff_ringChar_eq (w : AddValuation K Γ₀) (hp : 1 < expChar w) :
    w (expChar w : K) = ⊤ ↔ ringChar K = expChar w := by
  rw [map_expChar_eq_top_iff_charP w hp, ringChar.eq_iff]

/-- When `1 < expChar w`, the valuation of `expChar w` in `K` is finite (`< ⊤`) if and only if
`K` has characteristic zero (mixed characteristic `(0, p)`). -/
theorem map_expChar_lt_top_iff_charZero (w : AddValuation K Γ₀) (hp : 1 < expChar w) :
    w (expChar w : K) < ⊤ ↔ CharZero K := by
  rw [lt_top_iff_ne_top, ne_top_iff]
  constructor
  · intro hne
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hprime | hzero
    · exfalso
      have hcast_zero : ((ringChar K : ℕ) : K) = 0 := ringChar.Nat.cast_ringChar
      have hpos : (0 : Γ₀) < w ((ringChar K : ℕ) : K) := by
        rw [hcast_zero, w.map_zero]; exact LinearOrderedAddCommGroupWithTop.top_pos
      have heq : expChar w = ringChar K := (expChar_eq_prime_iff_pos w hprime).mpr hpos
      exact hne (heq ▸ hcast_zero)
    · have : CharP K 0 := hzero ▸ ringChar.charP K
      exact CharP.charP_to_charZero K
  · intro _
    exact Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hp).ne'

/-- When `1 < expChar w`, `0 < w (expChar w : K) < ⊤` holds if and only if `CharZero K`. -/
theorem map_expChar_pos_and_lt_top_iff_charZero (w : AddValuation K Γ₀) (hp : 1 < expChar w) :
    ((0 : Γ₀) < w (expChar w : K) ∧ w (expChar w : K) < ⊤) ↔ CharZero K := by
  rw [and_iff_right (map_expChar_pos_of_one_lt_expChar w hp),
    map_expChar_lt_top_iff_charZero w hp]

/-- Every integer `m` not divisible by `expChar w` has valuation `0`. -/
theorem map_intCast_eq_zero_of_not_dvd (w : AddValuation K Γ₀)
    {m : ℤ} (hm : ¬ (expChar w : ℤ) ∣ m) : w (m : K) = 0 := by
  have hm0 : m ≠ 0 := by
    rintro rfl; exact hm (dvd_zero _)
  exact (map_intCast_eq_zero_iff_of_ne_zero w hm0).mpr (Or.inr hm)

/-- For any `e : ℕ` and any integer `m` not divisible by `expChar w`,
`w ((expChar w : K) ^ e * (m : K)) = e • w (expChar w : K)`. -/
theorem map_pow_expChar_mul_intCast (w : AddValuation K Γ₀)
    (e : ℕ) {m : ℤ} (hm : ¬ (expChar w : ℤ) ∣ m) :
    w ((expChar w : K) ^ e * (m : K)) = e • w (expChar w : K) := by
  rw [w.map_mul, w.map_pow, map_intCast_eq_zero_of_not_dvd w hm, add_zero]

/-- The characteristic exponent of a polynomial valuation is strictly positive. -/
theorem polyExpChar_pos (ν : AddValuation K[X] Γ₀) : 0 < polyExpChar ν :=
  expChar_pos (ν.comap _root_.Polynomial.C)

/-- The characteristic exponent of a polynomial valuation is either `1` or prime. -/
theorem polyExpChar_eq_one_or_prime (ν : AddValuation K[X] Γ₀) :
    polyExpChar ν = 1 ∨ Nat.Prime (polyExpChar ν) :=
  expChar_eq_one_or_prime (ν.comap _root_.Polynomial.C)

/-- The characteristic exponent of a polynomial valuation exceeds `1` iff it is prime. -/
theorem one_lt_polyExpChar_iff_prime (ν : AddValuation K[X] Γ₀) :
    1 < polyExpChar ν ↔ Nat.Prime (polyExpChar ν) :=
  one_lt_expChar_iff_prime (ν.comap _root_.Polynomial.C)

private lemma comap_C_natCast (ν : AddValuation K[X] Γ₀) (n : ℕ) :
    (ν.comap _root_.Polynomial.C) (n : K) = ν (n : K[X]) := by
  change ν (_root_.Polynomial.C (n : K)) = ν (n : K[X])
  rw [_root_.Polynomial.C_eq_natCast]

private lemma comap_C_intCast (ν : AddValuation K[X] Γ₀) (n : ℤ) :
    (ν.comap _root_.Polynomial.C) (n : K) = ν (n : K[X]) := by
  change ν (_root_.Polynomial.C (n : K)) = ν (n : K[X]); rw [map_intCast]

/-- For a polynomial valuation `ν` and a nonzero natural number `n`, we have `0 < ν (n : K[X])` if
and only if `1 < polyExpChar ν` and `polyExpChar ν ∣ n`. -/
theorem poly_map_natCast_pos_iff (ν : AddValuation K[X] Γ₀) {n : ℕ} (hn : n ≠ 0) :
    (0 : Γ₀) < ν (n : K[X]) ↔ 1 < polyExpChar ν ∧ polyExpChar ν ∣ n := by
  rw [← comap_C_natCast, polyExpChar_def]
  exact map_natCast_pos_iff (ν.comap _root_.Polynomial.C) hn

/-- For a polynomial valuation `ν` and any natural number `n`, we have `ν (n : K[X]) = 0` if and
only if `n ≠ 0` and either `polyExpChar ν = 1` or `¬ polyExpChar ν ∣ n`. -/
theorem poly_map_natCast_eq_zero_iff (ν : AddValuation K[X] Γ₀) (n : ℕ) :
    ν (n : K[X]) = 0 ↔ n ≠ 0 ∧ (polyExpChar ν = 1 ∨ ¬ polyExpChar ν ∣ n) := by
  rw [← comap_C_natCast, polyExpChar_def]
  exact map_natCast_eq_zero_iff (ν.comap _root_.Polynomial.C) n

/-- When `1 < polyExpChar ν`, `0 < ν (n : K[X])` if and only if `polyExpChar ν ∣ n`. -/
theorem poly_map_natCast_pos_iff_dvd_of_one_lt (ν : AddValuation K[X] Γ₀)
    (hp : 1 < polyExpChar ν) (n : ℕ) : (0 : Γ₀) < ν (n : K[X]) ↔ polyExpChar ν ∣ n := by
  rw [← comap_C_natCast, polyExpChar_def]
  exact map_natCast_pos_iff_dvd_of_one_lt_expChar (ν.comap _root_.Polynomial.C) hp n

/-- When `1 < polyExpChar ν`, `ν (n : K[X]) = 0` if and only if `¬ polyExpChar ν ∣ n`. -/
theorem poly_map_natCast_eq_zero_iff_not_dvd_of_one_lt (ν : AddValuation K[X] Γ₀)
    (hp : 1 < polyExpChar ν) (n : ℕ) : ν (n : K[X]) = 0 ↔ ¬ polyExpChar ν ∣ n := by
  rw [← comap_C_natCast, polyExpChar_def]
  exact map_natCast_eq_zero_iff_not_dvd_of_one_lt_expChar (ν.comap _root_.Polynomial.C) hp n

/-- When `1 < polyExpChar ν`, the characteristic exponent itself has positive valuation. -/
theorem poly_map_polyExpChar_pos_of_one_lt (ν : AddValuation K[X] Γ₀)
    (hp : 1 < polyExpChar ν) : (0 : Γ₀) < ν (polyExpChar ν : K[X]) :=
  (poly_map_natCast_pos_iff_dvd_of_one_lt ν hp (polyExpChar ν)).mpr dvd_rfl

/-- Scaling a polynomial `f` by an integer `m` that is nonzero (when `polyExpChar ν = 1`) or not
divisible by `polyExpChar ν` preserves its valuation. -/
theorem poly_map_intCast_mul_eq (ν : AddValuation K[X] Γ₀) (f : K[X]) {m : ℤ}
    (hm : (polyExpChar ν = 1 ∧ m ≠ 0) ∨ ¬ (polyExpChar ν : ℤ) ∣ m) :
    ν ((m : K[X]) * f) = ν f := by
  have hm0 : ν (m : K[X]) = 0 := by
    rw [← comap_C_intCast]
    rcases hm with ⟨h1, hne⟩ | hndvd
    · exact (map_intCast_eq_zero_iff_of_ne_zero
        (ν.comap _root_.Polynomial.C) hne).mpr (Or.inl h1)
    · exact map_intCast_eq_zero_of_not_dvd (ν.comap _root_.Polynomial.C) hndvd
  rw [ν.map_mul, hm0, zero_add]

/-- When `polyExpChar ν ∣ m`, multiplying a polynomial `f` by `m` increases its valuation by at
least `ν (polyExpChar ν : K[X])`. -/
theorem poly_map_intCast_mul_ge_of_dvd (ν : AddValuation K[X] Γ₀)
    (f : K[X]) {m : ℤ} (hdvd : (polyExpChar ν : ℤ) ∣ m) :
    ν (polyExpChar ν : K[X]) + ν f ≤ ν ((m : K[X]) * f) := by
  rcases hdvd with ⟨k, rfl⟩
  have hmk : ν (((polyExpChar ν : ℤ) * k : ℤ) : K[X]) =
      ν (polyExpChar ν : K[X]) + ν (k : K[X]) := by
    rw [Int.cast_mul, Int.cast_natCast, ν.map_mul]
  rw [ν.map_mul, hmk, add_assoc]
  exact add_le_add_right (le_add_of_nonneg_left (map_intCast_nonneg ν k)) _

/-- When `1 < polyExpChar ν`, `ν f < ⊤`, and `polyExpChar ν ∣ m`, multiplying `f` by `m`
strictly increases its valuation. -/
theorem poly_map_intCast_mul_gt_of_dvd (ν : AddValuation K[X] Γ₀)
    (hp : 1 < polyExpChar ν) {f : K[X]} (hf : ν f < ⊤) {m : ℤ}
    (hdvd : (polyExpChar ν : ℤ) ∣ m) :
    ν f < ν ((m : K[X]) * f) := by
  have hpos : (0 : Γ₀) < ν (polyExpChar ν : K[X]) := poly_map_polyExpChar_pos_of_one_lt ν hp
  have hlt : ν f < ν (polyExpChar ν : K[X]) + ν f := by
    simpa [zero_add] using
      (add_lt_add_iff_left_of_ne_top (lt_top_iff_ne_top.mp hf)).mpr hpos
  exact lt_of_lt_of_le hlt (poly_map_intCast_mul_ge_of_dvd ν f hdvd)

end ExpChar

end PaperLib.AddValuation

/-! ### 3. Canonical trailing-degree valuation and characteristic-exponent witnesses -/

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- The canonical `X`-adic trailing-degree additive valuation on `K[X]` with values in
`WithTop ℝ`, sending `0 ↦ ⊤` and every nonzero polynomial `f` to its trailing degree. -/
@[expose] noncomputable def gaussTrailAddValuation (K : Type*) [Field K] :
    AddValuation K[X] (WithTop ℝ) :=
  let := Classical.decEq K[X]
  _root_.AddValuation.of
    (fun f ↦ if f = 0 then ⊤ else ((f.natTrailingDegree : ℝ) : WithTop ℝ))
    (by simp) (by simp)
    (by
      intro f g
      by_cases hf : f = 0; · simp [hf]
      by_cases hg : g = 0; · simp [hg]
      by_cases hfg : f + g = 0; · simp [hfg]
      simp only [hf, hg, hfg, ↓reduceIte, ← WithTop.coe_min, WithTop.coe_le_coe,
        ← Nat.cast_min, Nat.cast_le]
      refine le_natTrailingDegree hfg fun m hm ↦ ?_
      rw [coeff_add,
        coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hm (min_le_left _ _)),
        coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hm (min_le_right _ _)),
        add_zero])
    (by
      intro f g
      by_cases hf : f = 0; · simp [hf]
      by_cases hg : g = 0; · simp [hg]
      simp only [hf, hg, mul_ne_zero hf hg, ↓reduceIte, ← WithTop.coe_add]
      congr 1; rw [natTrailingDegree_mul hf hg, Nat.cast_add])

/-- Evaluation of `PaperLib.Polynomial.gaussTrailAddValuation` on a nonzero polynomial. -/
theorem gaussTrailAddValuation_apply_of_ne_zero {K : Type*} [Field K] {f : K[X]} (hf : f ≠ 0) :
    gaussTrailAddValuation K f = ((f.natTrailingDegree : ℝ) : WithTop ℝ) := by
  unfold gaussTrailAddValuation; rw [_root_.AddValuation.of_apply]; simp [hf]

/-- The trailing-degree additive valuation has trivial support. -/
@[simp, grind =]
theorem supp_gaussTrailAddValuation (K : Type*) [Field K] :
    (gaussTrailAddValuation K).supp = ⊥ := by
  ext f; rw [_root_.AddValuation.mem_supp_iff, Ideal.mem_bot]
  by_cases hf : f = 0 <;> simp [hf, gaussTrailAddValuation_apply_of_ne_zero]

/-- Real extraction of `PaperLib.Polynomial.gaussTrailAddValuation` recovers `f.natTrailingDegree`.
-/
@[simp, grind =]
theorem valReal_gaussTrailAddValuation (K : Type*) [Field K] (f : K[X]) :
    PaperLib.AddValuation.valReal (gaussTrailAddValuation K) f = (f.natTrailingDegree : ℝ) := by
  by_cases hf : f = 0; · simp [hf]
  rw [PaperLib.AddValuation.valReal_def, gaussTrailAddValuation_apply_of_ne_zero hf]
  exact WithTop.untopD_coe 0 _

end PaperLib.Polynomial

namespace PaperLib.AddValuation

/-- Characteristic-exponent witness: the `X`-adic trailing-degree valuation on `ℚ[X]` has
characteristic exponent `1` (residue characteristic zero). -/
theorem polyExpChar_gaussTrail_rat :
    polyExpChar (PaperLib.Polynomial.gaussTrailAddValuation ℚ) = 1 := by
  have hpos := polyExpChar_pos (PaperLib.Polynomial.gaussTrailAddValuation ℚ)
  by_contra hne
  have hval := poly_map_polyExpChar_pos_of_one_lt
    (PaperLib.Polynomial.gaussTrailAddValuation ℚ) (by omega)
  have hcast_ne : (polyExpChar (PaperLib.Polynomial.gaussTrailAddValuation ℚ) : ℚ[X]) ≠ 0 :=
    Nat.cast_ne_zero.mpr hpos.ne'
  rw [PaperLib.Polynomial.gaussTrailAddValuation_apply_of_ne_zero hcast_ne,
    _root_.Polynomial.natTrailingDegree_natCast, Nat.cast_zero] at hval
  exact lt_irrefl (0 : WithTop ℝ) hval

/-- Prime characteristic-exponent witness: the `X`-adic trailing-degree valuation on
`(ZMod 2)[X]` has characteristic exponent `2`. -/
theorem polyExpChar_gaussTrail_zmod2 :
    polyExpChar (PaperLib.Polynomial.gaussTrailAddValuation (ZMod 2)) = 2 := by
  rw [polyExpChar_def, expChar_eq_prime_iff_pos _ Nat.prime_two]
  change (0 : WithTop ℝ) <
    (PaperLib.Polynomial.gaussTrailAddValuation (ZMod 2)) (_root_.Polynomial.C (2 : ZMod 2))
  have h2 : (2 : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
  rw [h2, _root_.Polynomial.C_0, _root_.AddValuation.map_zero]
  exact LinearOrderedAddCommGroupWithTop.top_pos

end PaperLib.AddValuation
