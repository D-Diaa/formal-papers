module

public import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable

import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Diophantine Type and Minimal Type Index

This module develops the classical Arnol'd--Oh notion of Diophantine type
(`TauCeti.DiophantineType`) and the minimal type index (`TauCeti.minimalTypeIndex`) of a real
number, built directly on `TauCeti.irrationalityExponent` and `TauCeti.BadlyApproximable`.

A real number `ρ : ℝ` is of *Diophantine type* `ν : ℝ` (`DiophantineType ν ρ`) if there exists a
constant `K > 0` such that `K / |q| ^ (2 + ν) ≤ |ρ - p / q|` for all integers `p, q` with `q ≠ 0`
(equivalently `K / |q| ^ (1 + ν) ≤ |q * ρ - p|`). Its *minimal type index* is the extended
nonnegative real infimum
`minimalTypeIndex ρ = ⨅ (ν : ℝ) (_ : DiophantineType ν ρ), ENNReal.ofReal ν` in `ℝ≥0∞`.

## Main declarations

* `TauCeti.DiophantineType`, `TauCeti.diophantineType_def`: Diophantine type predicate of order `ν`.
* `TauCeti.DiophantineType.mono`, `TauCeti.DiophantineType.irrational`,
  `TauCeti.not_diophantineType_ratCast`, `TauCeti.not_diophantineType_of_lt_zero`,
  `TauCeti.DiophantineType.nonneg`: monotonicity, irrationality, and Dirichlet nonnegativity
  `ν ≥ 0`.
* `TauCeti.diophantineType_iff_exists_int_mul_sub_ge`,
  `TauCeti.DiophantineType.exists_int_mul_sub_ge`,
  `TauCeti.diophantineType_zero_iff_badlyApproximable`: linear-form equivalence and identification
  of type `0` with `TauCeti.BadlyApproximable`.
* `TauCeti.diophantineType_add_ratCast_iff`, `TauCeti.diophantineType_ratCast_mul_iff`,
  `TauCeti.diophantineType_neg_iff`, `TauCeti.diophantineType_rat_affine_iff`: invariance under
  rational affine transformations `ρ ↦ a * ρ + b` (`a ≠ 0`).
* `TauCeti.DiophantineType.not_liouvilleWith`,
  `TauCeti.irrationalityExponent_le_of_diophantineType`,
  `TauCeti.diophantineType_of_not_liouvilleWith`,
  `TauCeti.diophantineType_of_irrationalityExponent_lt`: comparison with `LiouvilleWith` and
  `TauCeti.irrationalityExponent`.
* `TauCeti.minimalTypeIndex`, `TauCeti.minimalTypeIndex_def`, `TauCeti.le_minimalTypeIndex_iff`:
  minimal type index and its order-theoretic API.
* `TauCeti.minimalTypeIndex_ratCast`, `TauCeti.minimalTypeIndex_eq_top_of_liouville`,
  `TauCeti.minimalTypeIndex_eq_top_iff`,
  `TauCeti.minimalTypeIndex_eq_irrationalityExponent_sub_two`: exact evaluation on rationals,
  Liouville numbers, and arbitrary irrational numbers.
* `TauCeti.minimalTypeIndex_le_of_diophantineType`,
  `TauCeti.diophantineType_of_minimalTypeIndex_lt`,
  `TauCeti.diophantineType_of_minimalTypeIndex_eq_coe_add`: order-theoretic bridges between
  `DiophantineType` and `minimalTypeIndex`.
* `TauCeti.minimalTypeIndex_neg`, `TauCeti.minimalTypeIndex_add_rat`,
  `TauCeti.minimalTypeIndex_rat_mul`, `TauCeti.minimalTypeIndex_rat_affine`,
  `TauCeti.minimalTypeIndex_mul_add_div_mul_add`: invariance under rational affine and nonsingular
  rational Möbius (`PGL₂(ℚ)`) transformations.
* `TauCeti.ae_minimalTypeIndex_eq_zero`: almost every real number has minimal type index `0`.
* `TauCeti.diophantineType_zero_sqrt_two`, `TauCeti.minimalTypeIndex_sqrt_two`,
  `TauCeti.minimalTypeIndex_zero`, `TauCeti.minimalTypeIndex_liouvilleNumber_two`: concrete
  non-degeneracy witnesses.
-/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TauCeti

/-! ### Diophantine type -/

/-- A real number `ρ` is of *Diophantine type* `ν : ℝ` if there is a positive constant `K > 0`
such that `K / |q| ^ (2 + ν) ≤ |ρ - p / q|` for all integers `p, q` with `q ≠ 0`. -/
def DiophantineType (ν ρ : ℝ) : Prop :=
  ∃ K > (0 : ℝ), ∀ p q : ℤ, q ≠ 0 → K / |(q : ℝ)| ^ (2 + ν) ≤ |ρ - (p : ℝ) / q|

/-- Definitional characterization of `DiophantineType`. -/
theorem diophantineType_def (ν ρ : ℝ) :
    DiophantineType ν ρ ↔
      ∃ K > (0 : ℝ), ∀ p q : ℤ, q ≠ 0 → K / |(q : ℝ)| ^ (2 + ν) ≤ |ρ - (p : ℝ) / q| :=
  Iff.rfl

/-- Diophantine type is monotone in the type exponent `ν`. -/
theorem DiophantineType.mono {ν₁ ν₂ ρ : ℝ} (h : DiophantineType ν₁ ρ) (hle : ν₁ ≤ ν₂) :
    DiophantineType ν₂ ρ := by
  obtain ⟨K, hK, hbound⟩ := h
  refine ⟨K, hK, fun p q hq ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  have hq0 : (0 : ℝ) < |(q : ℝ)| := zero_lt_one.trans_le hq1
  refine le_trans ?_ (hbound p q hq)
  exact div_le_div_of_nonneg_left hK.le (Real.rpow_pos_of_pos hq0 _)
    (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))

/-- Every real number of some Diophantine type is irrational. -/
theorem DiophantineType.irrational {ν ρ : ℝ} (h : DiophantineType ν ρ) : Irrational ρ := by
  obtain ⟨K, hK, hbound⟩ := h
  rintro ⟨r, rfl⟩
  have hq : (r.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr r.den_pos.ne'
  have hle := hbound r.num (r.den : ℤ) hq
  rw [Int.cast_natCast, ← Rat.cast_def, sub_self, abs_zero] at hle
  have hqpos : (0 : ℝ) < |(r.den : ℝ)| := by
    rw [abs_of_pos (Nat.cast_pos.mpr r.den_pos)]
    exact Nat.cast_pos.mpr r.den_pos
  exact hle.not_gt (div_pos hK (Real.rpow_pos_of_pos hqpos _))

/-- No rational number has any Diophantine type. -/
@[simp]
theorem not_diophantineType_ratCast (ν : ℝ) (r : ℚ) : ¬DiophantineType ν (r : ℝ) :=
  fun h ↦ r.not_irrational h.irrational

/-- By Dirichlet's approximation theorem, no real number has a negative Diophantine type. -/
theorem not_diophantineType_of_lt_zero {ν : ℝ} (hν : ν < 0) (ρ : ℝ) : ¬DiophantineType ν ρ := by
  rintro ⟨K, hK, hbound⟩
  have hfreq : ∃ᶠ q : ℕ in atTop, 0 < q ∧ (q : ℝ) * |q * ρ - round (q * ρ)| ≤ 1 :=
    Nat.frequently_atTop_iff_infinite.mpr (Real.infinite_setOf_mul_abs_mul_sub_round_le_one ρ)
  have hsmall : ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ ν < K := by
    have htend := (tendsto_rpow_neg_atTop (neg_pos.mpr hν)).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, neg_neg] using htend.eventually (gt_mem_nhds hK)
  obtain ⟨q, hqK, hqpos, hdir⟩ := (hsmall.and_frequently hfreq).exists
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hqpos
  have hqne : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hqpos.ne'
  have hlow := hbound (round ((q : ℝ) * ρ)) (q : ℤ) hqne
  rw [Int.cast_natCast, abs_of_pos hqR] at hlow
  have hup : |ρ - (round ((q : ℝ) * ρ) : ℝ) / q| ≤ 1 / (q : ℝ) ^ (2 : ℝ) := by
    have hmul : (q : ℝ) ^ 2 * |ρ - (round ((q : ℝ) * ρ) : ℝ) / q| =
        (q : ℝ) * |(q : ℝ) * ρ - round ((q : ℝ) * ρ)| := by
      have hsub : (q : ℝ) * (ρ - (round ((q : ℝ) * ρ) : ℝ) / q) =
          (q : ℝ) * ρ - round ((q : ℝ) * ρ) := by
        field_simp
      rw [sq, mul_assoc, ← abs_of_pos hqR, ← abs_mul, abs_of_pos hqR, hsub]
    rw [Real.rpow_two, le_div_iff₀ (sq_pos_of_pos hqR), mul_comm, hmul]
    exact hdir
  have hle : K / (q : ℝ) ^ (2 + ν) ≤ 1 / (q : ℝ) ^ (2 : ℝ) := hlow.trans hup
  have hKq : K ≤ (q : ℝ) ^ ν := by
    have hsplit : (q : ℝ) ^ (2 + ν) = (q : ℝ) ^ (2 : ℝ) * (q : ℝ) ^ ν :=
      Real.rpow_add hqR 2 ν
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hqR _) (Real.rpow_pos_of_pos hqR _), one_mul,
      hsplit] at hle
    exact le_of_mul_le_mul_left (by linarith) (Real.rpow_pos_of_pos hqR (2 : ℝ))
  exact hqK.not_ge hKq

/-- Every Diophantine type exponent witnessed by a real number is nonnegative. -/
theorem DiophantineType.nonneg {ν ρ : ℝ} (h : DiophantineType ν ρ) : 0 ≤ ν :=
  not_lt.mp fun hlt ↦ not_diophantineType_of_lt_zero hlt ρ h

/-- Diophantine type in linear-form residual form: `K / |q| ^ (1 + ν) ≤ |q * ρ - p|` for all
`p, q : ℤ` with `q ≠ 0`. -/
theorem diophantineType_iff_exists_int_mul_sub_ge (ν ρ : ℝ) :
    DiophantineType ν ρ ↔
      ∃ K > (0 : ℝ), ∀ p q : ℤ, q ≠ 0 → K / |(q : ℝ)| ^ (1 + ν) ≤ |q * ρ - p| := by
  refine exists_congr fun K ↦ and_congr_right fun _ ↦
    forall_congr' fun p ↦ forall_congr' fun q ↦ imp_congr_right fun hq ↦ ?_
  have hq0 : (0 : ℝ) < |(q : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hq)
  have hsplit : |(q : ℝ)| ^ (2 + ν) = |(q : ℝ)| ^ (1 + ν) * |(q : ℝ)| := by
    rw [show (2 : ℝ) + ν = (1 + ν) + 1 by ring, Real.rpow_add hq0, Real.rpow_one]
  have hlin : |(q : ℝ) * ρ - p| = |(q : ℝ)| * |ρ - (p : ℝ) / q| := by
    rw [← abs_mul, mul_sub, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hq)]
  rw [hlin, hsplit, ← div_div, div_le_iff₀' hq0]

/-- Linear-form lower bound implied by `DiophantineType ν ρ`. -/
theorem DiophantineType.exists_int_mul_sub_ge {ν ρ : ℝ} (h : DiophantineType ν ρ) :
    ∃ K > (0 : ℝ), ∀ p q : ℤ, q ≠ 0 → K / |(q : ℝ)| ^ (1 + ν) ≤ |q * ρ - p| :=
  (diophantineType_iff_exists_int_mul_sub_ge ν ρ).mp h

/-- Diophantine type `0` coincides with `TauCeti.BadlyApproximable`. -/
theorem diophantineType_zero_iff_badlyApproximable (ρ : ℝ) :
    DiophantineType 0 ρ ↔ BadlyApproximable ρ := by
  rw [diophantineType_def, badlyApproximable_iff_forall_ratCast]
  refine ⟨fun ⟨K, hK, hbound⟩ ↦ ⟨K, hK, fun r ↦ ?_⟩, fun ⟨c, hc, hbound⟩ ↦ ⟨c, hc, fun p q hq ↦ ?_⟩⟩
  · have hq : (r.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr r.den_pos.ne'
    have := hbound r.num (r.den : ℤ) hq
    rw [add_zero, Int.cast_natCast, abs_of_pos (Nat.cast_pos.mpr r.den_pos), Real.rpow_two,
      ← Rat.cast_def] at this
    exact this
  · set r : ℚ := (p : ℚ) / q
    have hr : (r : ℝ) = (p : ℝ) / q := by simp [r]
    have hden : r.den ≤ q.natAbs := by
      have hdvd : (r.den : ℤ) ∣ q := by
        simpa [r, Rat.divInt_eq_div] using Rat.den_dvd p q
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hq) (Int.natCast_dvd.mp hdvd)
    have hdenR : (r.den : ℝ) ≤ |(q : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast hden
    have hdenPos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.den_pos
    rw [add_zero, Real.rpow_two, ← hr]
    exact (div_le_div_of_nonneg_left hc.le (sq_pos_of_pos hdenPos)
      (pow_le_pow_left₀ hdenPos.le hdenR 2)).trans (hbound r)

/-! ### Rational affine invariance of Diophantine type -/

private theorem DiophantineType.add_ratCast {ν ρ : ℝ} (h : DiophantineType ν ρ) (b : ℚ) :
    DiophantineType ν (ρ + b) := by
  obtain ⟨K, hK, hbound⟩ := h
  have hd : (0 : ℝ) < b.den := Nat.cast_pos.mpr b.den_pos
  refine ⟨K / (b.den : ℝ) ^ (2 + ν), div_pos hK (Real.rpow_pos_of_pos hd _), fun p q hq ↦ ?_⟩
  have hqd : q * (b.den : ℤ) ≠ 0 := mul_ne_zero hq (Int.natCast_ne_zero.mpr b.den_pos.ne')
  have heq : ρ + (b : ℝ) - (p : ℝ) / q =
      ρ - ((p * (b.den : ℤ) - b.num * q : ℤ) : ℝ) / ((q * (b.den : ℤ) : ℤ) : ℝ) := by
    rw [Rat.cast_def]
    push_cast
    have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
    field_simp
    ring
  have habs : |((q * (b.den : ℤ) : ℤ) : ℝ)| = |(q : ℝ)| * (b.den : ℝ) := by
    push_cast
    rw [abs_mul, abs_of_pos hd]
  rw [heq]
  refine le_trans ?_ (hbound (p * (b.den : ℤ) - b.num * q) (q * (b.den : ℤ)) hqd)
  rw [habs, Real.mul_rpow (abs_nonneg _) hd.le, div_div, mul_comm ((b.den : ℝ) ^ (2 + ν))]

/-- Adding a rational number preserves Diophantine type. -/
@[simp]
theorem diophantineType_add_ratCast_iff (ν ρ : ℝ) (b : ℚ) :
    DiophantineType ν (ρ + b) ↔ DiophantineType ν ρ :=
  ⟨fun h ↦ by simpa using h.add_ratCast (-b), fun h ↦ h.add_ratCast b⟩

private theorem DiophantineType.ratCast_mul {ν ρ : ℝ} (h : DiophantineType ν ρ) {a : ℚ}
    (ha : a ≠ 0) : DiophantineType ν (a * ρ) := by
  obtain ⟨K, hK, hbound⟩ := h
  have hanum : a.num ≠ 0 := Rat.num_ne_zero.mpr ha
  have hanumR : (0 : ℝ) < |(a.num : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hanum)
  have haR : (0 : ℝ) < |(a : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr ha)
  refine ⟨|(a : ℝ)| * K / |(a.num : ℝ)| ^ (2 + ν),
    div_pos (mul_pos haR hK) (Real.rpow_pos_of_pos hanumR _), fun p q hq ↦ ?_⟩
  have hqa : q * a.num ≠ 0 := mul_ne_zero hq hanum
  have heq : (a : ℝ) * ρ - (p : ℝ) / q =
      (a : ℝ) * (ρ - ((p * (a.den : ℤ) : ℤ) : ℝ) / ((q * a.num : ℤ) : ℝ)) := by
    rw [Rat.cast_def]
    push_cast
    have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
    have hdR : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_pos.ne'
    have hnR : (a.num : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hanum
    field_simp
  have habs : |((q * a.num : ℤ) : ℝ)| = |(q : ℝ)| * |(a.num : ℝ)| := by
    push_cast
    rw [abs_mul]
  rw [heq, abs_mul]
  calc |(a : ℝ)| * K / |(a.num : ℝ)| ^ (2 + ν) / |(q : ℝ)| ^ (2 + ν)
      = |(a : ℝ)| * (K / |((q * a.num : ℤ) : ℝ)| ^ (2 + ν)) := by
        rw [habs, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        ring
    _ ≤ |(a : ℝ)| * |ρ - ((p * (a.den : ℤ) : ℤ) : ℝ) / ((q * a.num : ℤ) : ℝ)| :=
        mul_le_mul_of_nonneg_left (hbound (p * (a.den : ℤ)) (q * a.num) hqa) haR.le

/-- Multiplying by a nonzero rational number preserves Diophantine type. -/
@[simp]
theorem diophantineType_ratCast_mul_iff (ν : ℝ) {a : ℚ} (ha : a ≠ 0) (ρ : ℝ) :
    DiophantineType ν (a * ρ) ↔ DiophantineType ν ρ :=
  ⟨fun h ↦ by simpa [ha] using h.ratCast_mul (inv_ne_zero ha), fun h ↦ h.ratCast_mul ha⟩

/-- Negation preserves Diophantine type. -/
@[simp]
theorem diophantineType_neg_iff (ν ρ : ℝ) : DiophantineType ν (-ρ) ↔ DiophantineType ν ρ := by
  simpa using diophantineType_ratCast_mul_iff ν (a := -1) (by norm_num) ρ

/-- Rational affine transformations `ρ ↦ a * ρ + b` (`a ≠ 0`) preserve Diophantine type. -/
theorem diophantineType_rat_affine_iff (ν : ℝ) {a b : ℚ} (ha : a ≠ 0) (ρ : ℝ) :
    DiophantineType ν (a * ρ + b) ↔ DiophantineType ν ρ := by
  rw [diophantineType_add_ratCast_iff, diophantineType_ratCast_mul_iff ν ha]

/-! ### Comparison with `LiouvilleWith` and `irrationalityExponent` -/

/-- A number of Diophantine type `ν` is not a Liouville number with any exponent `p > 2 + ν`. -/
theorem DiophantineType.not_liouvilleWith {ν ρ p : ℝ} (h : DiophantineType ν ρ)
    (hp : 2 + ν < p) : ¬LiouvilleWith p ρ := by
  intro hL
  obtain ⟨K, hK, hbound⟩ := h
  obtain ⟨s, hs1, hs2⟩ := exists_between hp
  have hsmall : ∀ᶠ n : ℕ in atTop, 0 < n ∧ (n : ℝ) ^ (2 + ν - s) < K := by
    refine (eventually_gt_atTop 0).and ?_
    have htend := (tendsto_rpow_neg_atTop (sub_pos.mpr hs1)).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, neg_sub] using htend.eventually (gt_mem_nhds hK)
  obtain ⟨n, ⟨hn, hnK⟩, m, -, hm⟩ := (hsmall.and_frequently (hL.frequently_lt_rpow_neg hs2)).exists
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlow := hbound m (n : ℤ) (Int.natCast_ne_zero.mpr hn.ne')
  rw [Int.cast_natCast, abs_of_pos hnR] at hlow
  have hlt : K < K := calc
    K = (n : ℝ) ^ (2 + ν) * (K / (n : ℝ) ^ (2 + ν)) := by
      rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hnR _).ne']
    _ ≤ (n : ℝ) ^ (2 + ν) * |ρ - (m : ℝ) / n| :=
      mul_le_mul_of_nonneg_left hlow (Real.rpow_pos_of_pos hnR _).le
    _ < (n : ℝ) ^ (2 + ν) * (n : ℝ) ^ (-s) :=
      mul_lt_mul_of_pos_left hm (Real.rpow_pos_of_pos hnR _)
    _ = (n : ℝ) ^ (2 + ν - s) := by rw [← Real.rpow_add hnR, sub_eq_add_neg]
    _ < K := hnK
  exact lt_irrefl K hlt

/-- If `ρ` has Diophantine type `ν`, then `irrationalityExponent ρ ≤ ENNReal.ofReal (2 + ν)`. -/
theorem irrationalityExponent_le_of_diophantineType {ν ρ : ℝ} (h : DiophantineType ν ρ) :
    irrationalityExponent ρ ≤ ENNReal.ofReal (2 + ν) := by
  rw [irrationalityExponent_le_iff]
  intro p hp
  exact ENNReal.ofReal_le_ofReal (not_lt.mp fun hlt ↦ h.not_liouvilleWith hlt hp)

/-- An irrational number that is not `LiouvilleWith (2 + ν)` has Diophantine type `ν`. -/
theorem diophantineType_of_not_liouvilleWith {ν ρ : ℝ} (hρ : Irrational ρ)
    (hL : ¬LiouvilleWith (2 + ν) ρ) : DiophantineType ν ρ := by
  have hev : ∀ᶠ n : ℕ in atTop, ∀ m : ℤ, (1 : ℝ) / (n : ℝ) ^ (2 + ν) ≤ |ρ - (m : ℝ) / n| := by
    have hnot : ¬∃ᶠ n : ℕ in atTop, ∃ m : ℤ, ρ ≠ (m : ℝ) / n ∧
        |ρ - (m : ℝ) / n| < 1 / (n : ℝ) ^ (2 + ν) := fun h ↦ hL ⟨1, h⟩
    rw [not_frequently] at hnot
    filter_upwards [hnot, eventually_gt_atTop 0] with n hn hn0 m
    push Not at hn
    exact hn m (hρ.ne_rat ((m : ℚ) / n) |> fun hne ↦ by simpa using hne)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let f : ℕ → ℝ := fun n ↦ |(n : ℝ) * ρ - round ((n : ℝ) * ρ)| * (n : ℝ) ^ (1 + ν)
  let S : Finset ℝ := insert 1 ((Finset.Ico 1 N).image f)
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  have hS_pos : ∀ x ∈ S, (0 : ℝ) < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact zero_lt_one
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx'
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hdist : 0 < |(n : ℝ) * ρ - round ((n : ℝ) * ρ)| :=
        abs_pos.mpr (sub_ne_zero.mpr ((hρ.natCast_mul (by omega)).ne_int _))
      exact mul_pos hdist (Real.rpow_pos_of_pos hnR _)
  set K : ℝ := S.min' hS_ne
  have hKpos : 0 < K := (Finset.lt_min'_iff S hS_ne).mpr hS_pos
  have hK1 : K ≤ 1 := Finset.min'_le S 1 (Finset.mem_insert_self _ _)
  have hnat : ∀ (n : ℕ), 0 < n → ∀ m : ℤ, K / (n : ℝ) ^ (2 + ν) ≤ |ρ - (m : ℝ) / n| := by
    intro n hn m
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    by_cases hle : N ≤ n
    · exact (div_le_div_of_nonneg_right hK1 (Real.rpow_pos_of_pos hnR _).le).trans (hN n hle m)
    · have hmem : f n ∈ S :=
        Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem f (Finset.mem_Ico.mpr ⟨hn, not_le.mp hle⟩))
      have hKf : K ≤ f n := Finset.min'_le S (f n) hmem
      have hsplit : (n : ℝ) ^ (2 + ν) = (n : ℝ) * (n : ℝ) ^ (1 + ν) := by
        rw [show (2 : ℝ) + ν = 1 + (1 + ν) by ring, Real.rpow_add hnR, Real.rpow_one]
      calc K / (n : ℝ) ^ (2 + ν)
          ≤ f n / (n : ℝ) ^ (2 + ν) :=
            div_le_div_of_nonneg_right hKf (Real.rpow_pos_of_pos hnR _).le
        _ = |(n : ℝ) * ρ - round ((n : ℝ) * ρ)| / n := by
            dsimp only [f]
            rw [hsplit, mul_div_mul_right _ _ (Real.rpow_pos_of_pos hnR _).ne']
        _ ≤ |(n : ℝ) * ρ - m| / n :=
            div_le_div_of_nonneg_right (round_le ((n : ℝ) * ρ) m) hnR.le
        _ = |ρ - (m : ℝ) / n| := by
            rw [sub_div' hnR.ne', abs_div, abs_of_pos hnR, mul_comm]
  refine ⟨K, hKpos, fun p q hq ↦ ?_⟩
  rcases lt_or_gt_of_ne hq with hqneg | hqpos
  · lift -q to ℕ using (neg_pos.mpr hqneg).le with n hn
    have hqn : q = -(n : ℤ) := by omega
    have hn0 : 0 < n := by omega
    have habs : |(q : ℝ)| = (n : ℝ) := by rw [hqn]; simp
    have hdiv : (p : ℝ) / (q : ℝ) = ((-p : ℤ) : ℝ) / (n : ℝ) := by
      rw [hqn]; push_cast; ring
    rw [habs, hdiv]
    exact hnat n hn0 (-p)
  · lift q to ℕ using hqpos.le with n hn
    have hn0 : 0 < n := by omega
    have habs : |((n : ℤ) : ℝ)| = (n : ℝ) := by simp
    rw [habs, Int.cast_natCast]
    exact hnat n hn0 p

/-- An irrational number with `irrationalityExponent ρ < ENNReal.ofReal (2 + ν)` has
Diophantine type `ν`. -/
theorem diophantineType_of_irrationalityExponent_lt {ν ρ : ℝ} (hρ : Irrational ρ)
    (h : irrationalityExponent ρ < ENNReal.ofReal (2 + ν)) : DiophantineType ν ρ :=
  diophantineType_of_not_liouvilleWith hρ fun hL ↦
    h.not_ge (le_irrationalityExponent_of_liouvilleWith hL)

/-! ### Minimal type index -/

/-- The *minimal type index* of a real number `ρ` is the infimum in `ℝ≥0∞` of `ENNReal.ofReal ν`
over all exponents `ν : ℝ` for which `ρ` has Diophantine type `ν`. -/
noncomputable def minimalTypeIndex (ρ : ℝ) : ℝ≥0∞ :=
  ⨅ (ν : ℝ) (_ : DiophantineType ν ρ), ENNReal.ofReal ν

/-- Definitional unfolding of `minimalTypeIndex`. -/
theorem minimalTypeIndex_def (ρ : ℝ) :
    minimalTypeIndex ρ = ⨅ (ν : ℝ) (_ : DiophantineType ν ρ), ENNReal.ofReal ν := by
  rfl

/-- Order-theoretic characterization of lower bounds on `minimalTypeIndex`. -/
theorem le_minimalTypeIndex_iff {ρ : ℝ} {a : ℝ≥0∞} :
    a ≤ minimalTypeIndex ρ ↔ ∀ ν : ℝ, DiophantineType ν ρ → a ≤ ENNReal.ofReal ν := by
  simp [minimalTypeIndex]

/-- Any exponent witnessing `DiophantineType ν ρ` bounds `minimalTypeIndex ρ` from above. -/
theorem minimalTypeIndex_le_of_diophantineType {ν ρ : ℝ} (h : DiophantineType ν ρ) :
    minimalTypeIndex ρ ≤ ENNReal.ofReal ν :=
  iInf₂_le ν h

/-- Any exponent strictly above `minimalTypeIndex ρ` is a Diophantine type of `ρ`. -/
theorem diophantineType_of_minimalTypeIndex_lt {ν ρ : ℝ}
    (h : minimalTypeIndex ρ < ENNReal.ofReal ν) : DiophantineType ν ρ := by
  rw [minimalTypeIndex, iInf_lt_iff] at h
  obtain ⟨ν₀, hν₀⟩ := h
  rw [iInf_lt_iff] at hν₀
  obtain ⟨hDT, hlt⟩ := hν₀
  exact hDT.mono (ENNReal.ofReal_lt_ofReal_iff'.mp hlt).1.le

/-- If `minimalTypeIndex ρ = ENNReal.ofReal r` with `0 ≤ r`, then `ρ` has Diophantine type `r + ε`
for every `ε > 0`. -/
theorem diophantineType_of_minimalTypeIndex_eq_coe_add {ρ : ℝ} {r ε : ℝ}
    (hr : minimalTypeIndex ρ = ENNReal.ofReal r) (hr0 : 0 ≤ r) (hε : 0 < ε) :
    DiophantineType (r + ε) ρ := by
  refine diophantineType_of_minimalTypeIndex_lt ?_
  rw [hr]
  exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hr0 hε)).mpr
    (lt_add_of_pos_right r hε)

/-- Every rational number has minimal type index `⊤`. -/
@[simp]
theorem minimalTypeIndex_ratCast (q : ℚ) : minimalTypeIndex (q : ℝ) = ⊤ := by
  simp [minimalTypeIndex]

/-- Every Liouville number has minimal type index `⊤`. -/
theorem minimalTypeIndex_eq_top_of_liouville {ρ : ℝ} (h : Liouville ρ) :
    minimalTypeIndex ρ = ⊤ := by
  rw [eq_top_iff, le_minimalTypeIndex_iff]
  intro ν hDT
  have hle := irrationalityExponent_le_of_diophantineType hDT
  rw [(irrationalityExponent_eq_top_iff ρ).mpr h] at hle
  exact (ENNReal.ofReal_ne_top (top_le_iff.mp hle)).elim

/-- For every irrational real number `ρ`, its minimal type index equals
`irrationalityExponent ρ - 2`. -/
theorem minimalTypeIndex_eq_irrationalityExponent_sub_two {ρ : ℝ} (h : Irrational ρ) :
    minimalTypeIndex ρ = irrationalityExponent ρ - 2 := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne (irrationalityExponent ρ) ⊤ with htop | hne
    · rw [htop, ENNReal.top_sub ENNReal.ofNat_ne_top]
      exact le_top
    · set μ : ℝ := (irrationalityExponent ρ).toReal
      have hμ_eq : irrationalityExponent ρ = ENNReal.ofReal μ := (ENNReal.ofReal_toReal hne).symm
      have h2μ : (2 : ℝ) ≤ μ := by
        have h2 : (2 : ℝ≥0∞) ≤ irrationalityExponent ρ := (two_le_irrationalityExponent_iff ρ).mpr h
        rw [hμ_eq, ← ENNReal.ofReal_ofNat] at h2
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h2
      have hsub : irrationalityExponent ρ - 2 = ENNReal.ofReal (μ - 2) := by
        rw [hμ_eq, ← ENNReal.ofReal_ofNat, ENNReal.ofReal_sub _ zero_le_two]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
      have hlt : irrationalityExponent ρ < ENNReal.ofReal (2 + (μ - 2 + (ε : ℝ))) := by
        rw [hμ_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      have hDT : DiophantineType (μ - 2 + (ε : ℝ)) ρ :=
        diophantineType_of_irrationalityExponent_lt h hlt
      calc minimalTypeIndex ρ
          ≤ ENNReal.ofReal (μ - 2 + (ε : ℝ)) := minimalTypeIndex_le_of_diophantineType hDT
        _ = ENNReal.ofReal (μ - 2) + ENNReal.ofReal (ε : ℝ) :=
            ENNReal.ofReal_add (sub_nonneg.mpr h2μ) hεR.le
        _ = (irrationalityExponent ρ - 2) + (ε : ℝ≥0∞) := by
            rw [hsub, ENNReal.ofReal_coe_nnreal]
  · rw [le_minimalTypeIndex_iff]
    intro ν hDT
    rw [tsub_le_iff_left]
    have hle := irrationalityExponent_le_of_diophantineType hDT
    rwa [ENNReal.ofReal_add zero_le_two hDT.nonneg, ENNReal.ofReal_ofNat] at hle

/-- A real number has minimal type index `⊤` if and only if it is rational or Liouville. -/
theorem minimalTypeIndex_eq_top_iff (ρ : ℝ) :
    minimalTypeIndex ρ = ⊤ ↔ ¬Irrational ρ ∨ Liouville ρ := by
  constructor
  · intro htop
    by_cases hρ : Irrational ρ
    · right
      rw [minimalTypeIndex_eq_irrationalityExponent_sub_two hρ] at htop
      rw [← irrationalityExponent_eq_top_iff]
      by_contra hne
      exact ENNReal.sub_ne_top hne htop
    · exact Or.inl hρ
  · rintro (hnot | hL)
    · obtain ⟨q, rfl⟩ := not_not.mp hnot
      exact minimalTypeIndex_ratCast q
    · exact minimalTypeIndex_eq_top_of_liouville hL

/-! ### Invariance and full-measure law -/

/-- Negation does not change the minimal type index. -/
@[simp]
theorem minimalTypeIndex_neg (ρ : ℝ) : minimalTypeIndex (-ρ) = minimalTypeIndex ρ := by
  simp only [minimalTypeIndex, diophantineType_neg_iff]

/-- Adding a rational number does not change the minimal type index. -/
@[simp]
theorem minimalTypeIndex_add_rat (ρ : ℝ) (b : ℚ) :
    minimalTypeIndex (ρ + b) = minimalTypeIndex ρ := by
  simp only [minimalTypeIndex, diophantineType_add_ratCast_iff]

/-- Multiplying by a nonzero rational number does not change the minimal type index. -/
@[simp]
theorem minimalTypeIndex_rat_mul (a : ℚ) (ha : a ≠ 0) (ρ : ℝ) :
    minimalTypeIndex (a * ρ) = minimalTypeIndex ρ := by
  simp only [minimalTypeIndex, diophantineType_ratCast_mul_iff _ ha]

/-- Rational affine transformations `ρ ↦ a * ρ + b` (`a ≠ 0`) preserve the minimal type index. -/
theorem minimalTypeIndex_rat_affine (a b : ℚ) (ha : a ≠ 0) (ρ : ℝ) :
    minimalTypeIndex (a * ρ + b) = minimalTypeIndex ρ := by
  rw [minimalTypeIndex_add_rat, minimalTypeIndex_rat_mul a ha]

/-- Nonsingular rational Möbius transformations `ρ ↦ (a * ρ + b) / (c * ρ + d)`
(`a * d - b * c ≠ 0`) preserve the minimal type index. -/
theorem minimalTypeIndex_mul_add_div_mul_add (ρ : ℝ) {a b c d : ℚ} (h : a * d - b * c ≠ 0) :
    minimalTypeIndex ((a * ρ + b) / (c * ρ + d)) = minimalTypeIndex ρ := by
  by_cases hρ : Irrational ρ
  · have hmob : Irrational ((a * ρ + b) / (c * ρ + d)) := by
      rw [← two_le_irrationalityExponent_iff, irrationalityExponent_mul_add_div_mul_add ρ h,
        two_le_irrationalityExponent_iff]
      exact hρ
    rw [minimalTypeIndex_eq_irrationalityExponent_sub_two hmob,
      minimalTypeIndex_eq_irrationalityExponent_sub_two hρ,
      irrationalityExponent_mul_add_div_mul_add ρ h]
  · obtain ⟨r, rfl⟩ := not_not.mp hρ
    have hrat : (((a : ℝ) * (r : ℝ) + b) / ((c : ℝ) * (r : ℝ) + d)) =
        (((a * r + b) / (c * r + d) : ℚ) : ℝ) := by
      push_cast
      rfl
    rw [hrat, minimalTypeIndex_ratCast, minimalTypeIndex_ratCast]

/-- Almost every real number has minimal type index `0`. -/
theorem ae_minimalTypeIndex_eq_zero :
    ∀ᵐ ρ ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), minimalTypeIndex ρ = 0 := by
  filter_upwards [ae_irrationalityExponent_eq_two] with ρ hρ
  have hirr : Irrational ρ := (two_le_irrationalityExponent_iff ρ).mp hρ.ge
  rw [minimalTypeIndex_eq_irrationalityExponent_sub_two hirr, hρ, tsub_self]

/-! ### Non-degeneracy witnesses -/

/-- `√2` has Diophantine type `0` (as a badly approximable quadratic irrational). -/
theorem diophantineType_zero_sqrt_two : DiophantineType 0 (Real.sqrt 2) :=
  (diophantineType_zero_iff_badlyApproximable (Real.sqrt 2)).mpr badlyApproximable_sqrt_two

/-- The minimal type index of `√2` is `0`. -/
theorem minimalTypeIndex_sqrt_two : minimalTypeIndex (Real.sqrt 2) = 0 := by
  rw [minimalTypeIndex_eq_irrationalityExponent_sub_two irrational_sqrt_two,
    badlyApproximable_sqrt_two.irrationalityExponent_eq, tsub_self]

/-- The minimal type index of `0` is `⊤`. -/
theorem minimalTypeIndex_zero : minimalTypeIndex (0 : ℝ) = ⊤ := by
  simpa using minimalTypeIndex_ratCast 0

/-- Liouville's constant `liouvilleNumber 2` is an irrational witness with minimal type index
`⊤`. -/
theorem minimalTypeIndex_liouvilleNumber_two : minimalTypeIndex (liouvilleNumber 2) = ⊤ :=
  minimalTypeIndex_eq_top_of_liouville (liouville_liouvilleNumber le_rfl)

end TauCeti
