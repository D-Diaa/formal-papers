/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.LinearRecurrence.DominantRoot
public import PaperLib.Analysis.Real.CardanoCubic
public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem

/-!
# The Plastic Constant and the Padovan–Perrin Linear Recurrence

This module develops the algebraic, order, Galois-conjugate, and linear-recurrence theory of the
**plastic constant** (plastic ratio, Padovan–Perrin constant) `Real.plasticRatio`
($\rho \approx 1.324717957$), the unique real root of the depressed cubic `X ^ 3 - X - 1` and the
smallest Pisot–Vijayaraghavan number.

Defined explicitly via Cardano's formula (`PaperLib.Analysis.Real.CardanoCubic`) on the
depressed cubic `x ^ 3 - x - 1 = 0`, `ρ` admits both signed cube-root and positive-radicand `rpow`
formulas (`0 < 108 - 12 * √69`), is characterized uniquely on `ℝ` by `x ^ 3 = x + 1`, satisfies
sharp rational enclosures `33 / 25 < 331 / 250 < ρ < 133 / 100`, and obeys the reciprocal and
shift identities `ρ ^ 2 - 1 = ρ⁻¹`, `ρ⁻¹ ^ 3 + ρ⁻¹ ^ 2 = 1`, `ρ ^ 5 = ρ ^ 4 + 1`, and
`ρ ^ (n + 3) = ρ ^ (n + 1) + ρ ^ n`. We prove that `Polynomial.plasticPoly = X ^ 3 - X - 1` is
irreducible over `ℤ` and `ℚ`, deduce that `ρ` is an irrational algebraic integer with minimal
polynomial `X ^ 3 - X - 1`, factor `plasticPoly` over `ℂ` into `(X - ρ)` and two non-real
complex-conjugate roots of common modulus `1 / √ρ = ρ ^ (-1 / 2) ∈ (86 / 100, 87 / 100)`, derive
the explicit Cardano radical representation for `Complex.plasticConj`, and establish both the
unique simple dominant root property (`PaperLib.Algebra.LinearRecurrence.DominantRoot`) and the
Pisot property (`TauCeti.IsPisot`). Finally, we define the order-`3` Padovan–Perrin linear
recurrence `LinearRecurrence.padovanRec` (`u (n + 3) = u (n + 1) + u n`), prove the exact
eigenmode identity for its leading coefficient `Real.plasticCoeff u`, and establish quantitative
Binet remainder bounds `|u n - plasticCoeff u * ρ ^ n| ≤ C * (1 / √ρ) ^ n` for every real
solution `u`.

## Main declarations

* `Real.plasticRatio`, `Real.plasticRatio_def`, `Real.plasticRatio_eq_radical`,
  `Real.plasticRatio_eq_div_six`, `Real.plasticRatio_eq_rpow_div_six`: Cardano definition and
  explicit signed-cube-root and positive-base `rpow` radical formulas for the plastic constant `ρ`.
* `Real.plasticRatio_cube`, `Real.plasticRatio_pow_three_sub_self_sub_one`,
  `Real.pow_three_eq_add_one_iff`, `Real.existsUnique_pow_three_eq_add_one`,
  `Real.lt_plasticRatio_iff`, `Real.plasticRatio_lt_iff`: defining cubic equation, global real
  uniqueness, and order characterizations.
* `Real.one_lt_plasticRatio`, `Real.plasticRatio_pos`, `Real.plasticRatio_ne_zero`,
  `Real.plasticRatio_gt_132`, `Real.plasticRatio_gt_1324`, `Real.plasticRatio_lt_133`,
  `Real.plasticRatio_lt_two`, `Real.plasticRatio_sq_sub_one_eq_inv`,
  `Real.inv_cube_add_inv_sq_plasticRatio`, `Real.inv_plasticRatio_cube_add_inv_sq`,
  `Real.plasticRatio_pow_four`, `Real.plasticRatio_pow_five`, `Real.plasticRatio_pow_add_three`:
  sharp bounds, reciprocal identities, pentanomial identity, and power recurrence.
* `Polynomial.plasticPoly`, `Polynomial.plasticPoly_def`, `Polynomial.monic_plasticPoly`,
  `Polynomial.natDegree_plasticPoly`, `Polynomial.irreducible_plasticPoly_rat`,
  `Polynomial.irreducible_plasticPoly`, `Real.irrational_plasticRatio`,
  `Real.isIntegral_plasticRatio`, `Real.minpoly_int_plasticRatio`,
  `Real.minpoly_rat_plasticRatio`: characteristic cubic, irreducibility over `ℚ` and `ℤ`,
  irrationality, and minimal polynomials.
* `Complex.plasticConj`, `Complex.plasticConj_def`, `Complex.norm_plasticConj`,
  `Complex.norm_plasticConj_eq_rpow`, `Complex.norm_plasticConj_gt_086`,
  `Complex.norm_plasticConj_lt_087`, `Complex.norm_plasticConj_lt_one`,
  `Complex.plasticConj_cube`, `Complex.plasticConj_eq_radical`,
  `Polynomial.plasticPoly_map_complex_eq_mul_quadratic`,
  `Polynomial.plasticPoly_map_complex_eq_mul_linear`, `Polynomial.rootSet_plasticPoly_complex`,
  `Polynomial.isUniqueSimpleDominantRoot_plasticPoly`,
  `Polynomial.hasUniqueSimpleDominantRealRoot_plasticPoly`,
  `Polynomial.subdominantNorm_plasticPoly`, `Real.isPisot_plasticRatio`,
  `Real.isPerron_plasticRatio`, `Real.not_isSalem_plasticRatio`: complex conjugates, sharp modulus
  bounds, radical formula, factorization, dominant-root classification, and Pisot/Perron/non-Salem
  properties.
* `LinearRecurrence.padovanRec`, `LinearRecurrence.isSolution_padovanRec_iff`,
  `LinearRecurrence.charPoly_padovanRec`, `LinearRecurrence.geom_plasticRatio_isSol_padovanRec`,
  `LinearRecurrence.not_geom_goldenRatio_isSol_padovanRec`: the Padovan–Perrin linear recurrence
  and geometric solution witnesses.
* `Real.plasticCoeff`, `Real.plasticCoeff_pow`, `Real.plasticCoeff_pos`,
  `Real.plasticCoeff_pos_of_pos`, `Real.padovan_eigenmode_eq`,
  `Real.exists_abs_sub_plasticCoeff_mul_pow_le`,
  `Real.exists_abs_sub_plasticCoeff_mul_pow_le_const`, `Real.tendsto_div_plasticRatio_pow`:
  leading coefficient, eigenmode identity, and quantitative Binet asymptotics for arbitrary real
  solutions of `u (n + 3) = u (n + 1) + u n`.
-/

public section

open Filter Polynomial

/-! ### 1. Definition, radical forms, uniqueness, bounds, and identities for `Real.plasticRatio` -/

namespace Real

/-- The **plastic constant** (plastic ratio, Padovan–Perrin constant), the unique real root of
`x ^ 3 - x - 1 = 0`, defined explicitly via Cardano's formula `cardanoRoot (-1) (-1)`. -/
noncomputable def plasticRatio : ℝ := cardanoRoot (-1) (-1)

/-- Definitional expansion of `Real.plasticRatio` via `Real.cardanoRoot`. -/
theorem plasticRatio_def : plasticRatio = cardanoRoot (-1) (-1) := by rfl

private lemma depressedCubicDiscriminant_plastic :
    depressedCubicDiscriminant (-1) (-1) = -23 := by
  rw [depressedCubicDiscriminant_def]; norm_num

private lemma depressedCubicRadicand_plastic :
    depressedCubicRadicand (-1) (-1) = 69 / 324 := by
  rw [depressedCubicRadicand_def]; norm_num

/-- Explicit Cardano nested-radical formula for `Real.plasticRatio`:
`plasticRatio = signedCbrt ((9 + √69) / 18) + signedCbrt ((9 - √69) / 18)`. -/
theorem plasticRatio_eq_radical :
    plasticRatio = signedCbrt ((9 + √69) / 18) + signedCbrt ((9 - √69) / 18) := by
  have hsqrt : √(depressedCubicRadicand (-1) (-1)) = √69 / 18 := by
    rw [depressedCubicRadicand_plastic, sqrt_div (by norm_num : (0 : ℝ) ≤ 69),
      show (324 : ℝ) = 18 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [plasticRatio_def, cardanoRoot_def, hsqrt,
    show -(-1 : ℝ) / 2 + √69 / 18 = (9 + √69) / 18 by ring,
    show -(-1 : ℝ) / 2 - √69 / 18 = (9 - √69) / 18 by ring]

/-- Denominator-`6` radical formula for `Real.plasticRatio`:
`plasticRatio = (signedCbrt (108 + 12 * √69) + signedCbrt (108 - 12 * √69)) / 6`. -/
theorem plasticRatio_eq_div_six :
    plasticRatio = (signedCbrt (108 + 12 * √69) + signedCbrt (108 - 12 * √69)) / 6 := by
  have hcbrt216 : signedCbrt (216 : ℝ) = 6 := by
    rw [show (216 : ℝ) = 6 ^ 3 by norm_num, signedCbrt_cube]
  have h1 : signedCbrt ((9 + √69) / 18) = signedCbrt (108 + 12 * √69) / 6 := by
    rw [show (9 + √69) / 18 = (108 + 12 * √69) / 216 by ring, signedCbrt_div, hcbrt216]
  have h2 : signedCbrt ((9 - √69) / 18) = signedCbrt (108 - 12 * √69) / 6 := by
    rw [show (9 - √69) / 18 = (108 - 12 * √69) / 216 by ring, signedCbrt_div, hcbrt216]
  rw [plasticRatio_eq_radical, h1, h2]; ring

private lemma plastic_radicand_sub_pos : 0 < 108 - 12 * √69 := by
  have h12 : (12 : ℝ) * √69 = √(12 ^ 2 * 69) := by
    rw [sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  have hlt : 12 * √69 < 108 := by
    rw [h12, show (108 : ℝ) = √(108 ^ 2) from (sqrt_sq (by norm_num)).symm]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Positive-base fractional-power (`Real.rpow`) formula for `Real.plasticRatio`:
`plasticRatio = ((108 + 12 * √69) ^ (1 / 3) + (108 - 12 * √69) ^ (1 / 3)) / 6`. -/
theorem plasticRatio_eq_rpow_div_six :
    plasticRatio =
      ((108 + 12 * √69) ^ ((1 : ℝ) / 3) + (108 - 12 * √69) ^ ((1 : ℝ) / 3)) / 6 := by
  rw [plasticRatio_eq_div_six, signedCbrt_of_nonneg (by positivity),
    signedCbrt_of_nonneg plastic_radicand_sub_pos.le]

/-- Global uniqueness characterization of `Real.plasticRatio` on `ℝ`:
`x ^ 3 = x + 1 ↔ x = plasticRatio`. -/
theorem pow_three_eq_add_one_iff {x : ℝ} : x ^ 3 = x + 1 ↔ x = plasticRatio := by
  have hΔ : depressedCubicDiscriminant (-1) (-1) < 0 := by
    rw [depressedCubicDiscriminant_plastic]; norm_num
  have hshift : x ^ 3 = x + 1 ↔ depressedCubic (-1) (-1) x = 0 := by
    rw [depressedCubic_def]; constructor <;> intro h <;> linarith
  rw [hshift, depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hΔ, plasticRatio_def]

/-- Existence and uniqueness of a real solution to `x ^ 3 = x + 1`. -/
theorem existsUnique_pow_three_eq_add_one : ∃! x : ℝ, x ^ 3 = x + 1 :=
  ⟨plasticRatio, pow_three_eq_add_one_iff.mpr rfl, fun _ hx ↦ pow_three_eq_add_one_iff.mp hx⟩

/-- Defining cubic identity for the plastic constant: `plasticRatio ^ 3 = plasticRatio + 1`. -/
@[simp, grind =]
theorem plasticRatio_cube : plasticRatio ^ 3 = plasticRatio + 1 :=
  pow_three_eq_add_one_iff.mpr rfl

/-- Polynomial vanishing form of the defining identity:
`plasticRatio ^ 3 - plasticRatio - 1 = 0`. -/
theorem plasticRatio_pow_three_sub_self_sub_one : plasticRatio ^ 3 - plasticRatio - 1 = 0 := by
  linarith [plasticRatio_cube]

private lemma three_mul_plasticRatio_sq_sub_four_pos : 0 < 3 * plasticRatio ^ 2 - 4 := by
  have hcube := plasticRatio_cube
  have hprod : (3 * plasticRatio ^ 2 - 4) * (3 * plasticRatio ^ 2 - 1) ^ 2 = 23 := by
    calc
      (3 * plasticRatio ^ 2 - 4) * (3 * plasticRatio ^ 2 - 1) ^ 2
          = 27 * (plasticRatio ^ 3 - plasticRatio) ^ 2 - 4 := by ring
      _ = 23 := by rw [show plasticRatio ^ 3 - plasticRatio = 1 by linarith]; norm_num
  rcases (sq_nonneg (3 * plasticRatio ^ 2 - 1)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero] at hprod; norm_num at hprod
  · exact pos_of_mul_pos_left (by linarith) hpos.le

private lemma plastic_quadratic_factor_pos (x : ℝ) :
    0 < x ^ 2 + plasticRatio * x + (plasticRatio ^ 2 - 1) := by
  have hdisc := three_mul_plasticRatio_sq_sub_four_pos
  rw [show x ^ 2 + plasticRatio * x + (plasticRatio ^ 2 - 1) =
    (x + plasticRatio / 2) ^ 2 + (3 * plasticRatio ^ 2 - 4) / 4 by ring]
  nlinarith [sq_nonneg (x + plasticRatio / 2)]

private lemma plastic_cubic_sub_factor (x : ℝ) :
    x ^ 3 - x - 1 =
      (x - plasticRatio) * (x ^ 2 + plasticRatio * x + (plasticRatio ^ 2 - 1)) := by
  linear_combination plasticRatio_pow_three_sub_self_sub_one

/-- Order characterization below `Real.plasticRatio`: `x < plasticRatio ↔ x ^ 3 < x + 1`. -/
theorem lt_plasticRatio_iff {x : ℝ} : x < plasticRatio ↔ x ^ 3 < x + 1 := by
  have hpos := plastic_quadratic_factor_pos x
  have hfac := plastic_cubic_sub_factor x
  constructor
  · intro hlt
    have hneg : x ^ 3 - x - 1 < 0 := by
      rw [hfac]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hpos
    linarith
  · intro hlt
    have hneg :
        (x - plasticRatio) * (x ^ 2 + plasticRatio * x + (plasticRatio ^ 2 - 1)) < 0 := by
      rw [← hfac]; linarith
    have hsub : x - plasticRatio < 0 := by
      by_contra hge; push Not at hge; exact not_lt_of_ge (mul_nonneg hge hpos.le) hneg
    linarith

/-- Order characterization above `Real.plasticRatio`: `plasticRatio < x ↔ x + 1 < x ^ 3`. -/
theorem plasticRatio_lt_iff {x : ℝ} : plasticRatio < x ↔ x + 1 < x ^ 3 := by
  have hpos := plastic_quadratic_factor_pos x
  have hfac := plastic_cubic_sub_factor x
  constructor
  · intro hlt
    have hgt : 0 < x ^ 3 - x - 1 := by rw [hfac]; exact mul_pos (sub_pos.mpr hlt) hpos
    linarith
  · intro hlt
    have hgt :
        0 < (x - plasticRatio) * (x ^ 2 + plasticRatio * x + (plasticRatio ^ 2 - 1)) := by
      rw [← hfac]; linarith
    linarith [pos_of_mul_pos_left hgt hpos.le]

/-- The plastic constant strictly exceeds `1`. -/
theorem one_lt_plasticRatio : 1 < plasticRatio := lt_plasticRatio_iff.mpr (by norm_num)

/-- The plastic constant is strictly positive. -/
theorem plasticRatio_pos : 0 < plasticRatio := zero_lt_one.trans one_lt_plasticRatio

/-- The plastic constant is nonzero. -/
theorem plasticRatio_ne_zero : plasticRatio ≠ 0 := plasticRatio_pos.ne'

/-- Sharp rational lower bound `33 / 25 < Real.plasticRatio` (`1.32 < ρ`). -/
theorem plasticRatio_gt_132 : (33 : ℝ) / 25 < plasticRatio :=
  lt_plasticRatio_iff.mpr (by norm_num)

/-- Refined rational lower bound `331 / 250 < Real.plasticRatio` (`1.324 < ρ`). -/
theorem plasticRatio_gt_1324 : (331 : ℝ) / 250 < plasticRatio :=
  lt_plasticRatio_iff.mpr (by norm_num)

/-- Sharp rational upper bound `Real.plasticRatio < 133 / 100` (`ρ < 1.33`). -/
theorem plasticRatio_lt_133 : plasticRatio < 133 / 100 :=
  plasticRatio_lt_iff.mpr (by norm_num)

/-- Upper bound `Real.plasticRatio < 2`. -/
theorem plasticRatio_lt_two : plasticRatio < 2 := plasticRatio_lt_133.trans (by norm_num)

/-- Reciprocal difference identity `plasticRatio ^ 2 - 1 = plasticRatio⁻¹`. -/
theorem plasticRatio_sq_sub_one_eq_inv : plasticRatio ^ 2 - 1 = plasticRatio⁻¹ := by
  have hne : plasticRatio ≠ 0 := plasticRatio_ne_zero
  field_simp [hne]; linarith [plasticRatio_cube]

/-- Reciprocal identity `(plasticRatio ^ 3)⁻¹ + (plasticRatio ^ 2)⁻¹ = 1`. -/
theorem inv_cube_add_inv_sq_plasticRatio :
    (plasticRatio ^ 3)⁻¹ + (plasticRatio ^ 2)⁻¹ = 1 := by
  have hne : plasticRatio ≠ 0 := plasticRatio_ne_zero
  field_simp [hne]; linarith [plasticRatio_cube]

/-- Reciprocal power identity `plasticRatio⁻¹ ^ 3 + plasticRatio⁻¹ ^ 2 = 1`. -/
theorem inv_plasticRatio_cube_add_inv_sq :
    plasticRatio⁻¹ ^ 3 + plasticRatio⁻¹ ^ 2 = 1 := by
  rw [inv_pow, inv_pow]; exact inv_cube_add_inv_sq_plasticRatio

/-- Fourth-power identity `plasticRatio ^ 4 = plasticRatio ^ 2 + plasticRatio`. -/
theorem plasticRatio_pow_four : plasticRatio ^ 4 = plasticRatio ^ 2 + plasticRatio := by
  linear_combination plasticRatio * plasticRatio_cube

/-- Pentanomial fifth-power identity `plasticRatio ^ 5 = plasticRatio ^ 4 + 1`. -/
theorem plasticRatio_pow_five : plasticRatio ^ 5 = plasticRatio ^ 4 + 1 := by
  linear_combination (plasticRatio ^ 2 - plasticRatio + 1) * plasticRatio_cube

/-- Power recurrence for the plastic constant:
`plasticRatio ^ (n + 3) = plasticRatio ^ (n + 1) + plasticRatio ^ n`. -/
theorem plasticRatio_pow_add_three (n : ℕ) :
    plasticRatio ^ (n + 3) = plasticRatio ^ (n + 1) + plasticRatio ^ n := by
  rw [pow_add, pow_add, plasticRatio_cube]; ring

end Real

/-! ### 2. Characteristic cubic, irreducibility, minimal polynomial, conjugates, and Pisot
property -/

namespace Polynomial

/-- The characteristic cubic polynomial `X ^ 3 - X - 1` in `ℤ[X]` of the plastic constant and the
Padovan–Perrin recurrence. -/
noncomputable def plasticPoly : ℤ[X] := X ^ 3 - X - 1

/-- Definitional expansion of `Polynomial.plasticPoly`. -/
theorem plasticPoly_def : plasticPoly = X ^ 3 - X - 1 := by rfl

/-- `Polynomial.plasticPoly` is monic. -/
theorem monic_plasticPoly : plasticPoly.Monic := by
  rw [plasticPoly_def]; monicity!

/-- `Polynomial.plasticPoly` has natural degree `3`. -/
@[simp, grind =]
theorem natDegree_plasticPoly : plasticPoly.natDegree = 3 := by
  rw [plasticPoly_def]; compute_degree!

/-- `Polynomial.plasticPoly` is nonzero. -/
theorem plasticPoly_ne_zero : plasticPoly ≠ 0 := monic_plasticPoly.ne_zero

/-- `Real.plasticRatio` is a root of `Polynomial.plasticPoly`. -/
theorem aeval_plasticRatio_plasticPoly : aeval Real.plasticRatio plasticPoly = 0 := by
  rw [plasticPoly_def]
  simp only [map_sub, map_pow, aeval_X, map_one]
  exact Real.plasticRatio_pow_three_sub_self_sub_one

end Polynomial

namespace Real

/-- The plastic constant is irrational. -/
theorem irrational_plasticRatio : Irrational plasticRatio := by
  intro ⟨q, hq⟩
  have hq_rat : q ^ 3 = q + 1 := by
    exact_mod_cast (hq ▸ plasticRatio_cube : (q : ℝ) ^ 3 = (q : ℝ) + 1)
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q.num : ℚ) ^ 3 = (q.num : ℚ) * (q.den : ℚ) ^ 2 + (q.den : ℚ) ^ 3 := by
    rw [← Rat.num_div_den q] at hq_rat
    field_simp [hden0] at hq_rat; linarith
  have hZ : q.num ^ 3 = q.num * (q.den : ℤ) ^ 2 + (q.den : ℤ) ^ 3 := by exact_mod_cast hmul
  have hdvd_int : (q.den : ℤ) ∣ q.num ^ 3 := ⟨q.num * (q.den : ℤ) + (q.den : ℤ) ^ 2, by linarith⟩
  have hdvd_nat : q.den ∣ q.num.natAbs ^ 3 := by
    simpa only [Int.natAbs_natCast, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvd_int
  have hcop : Nat.Coprime q.den (q.num.natAbs ^ 3) := q.reduced.symm.pow_right 3
  have hden1 : q.den = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by
    simpa only [mul_one] using hdvd_nat))
  have hq_int : (q.num : ℝ) = plasticRatio := by
    have hdiv := Rat.num_div_den q
    rw [hden1, Nat.cast_one, div_one] at hdiv
    rw [← hq]; exact_mod_cast hdiv
  have h1 : (1 : ℤ) < q.num := by exact_mod_cast (hq_int ▸ one_lt_plasticRatio)
  have h2 : q.num < (2 : ℤ) := by exact_mod_cast (hq_int ▸ plasticRatio_lt_two)
  omega

/-- The plastic constant is an algebraic integer (`IsIntegral ℤ Real.plasticRatio`). -/
theorem isIntegral_plasticRatio : IsIntegral ℤ plasticRatio :=
  ⟨Polynomial.plasticPoly, Polynomial.monic_plasticPoly,
    Polynomial.aeval_plasticRatio_plasticPoly⟩

end Real

namespace Polynomial

private lemma exists_rat_root_of_natDegree_eq_one {f : ℚ[X]} (hf : f.natDegree = 1) :
    ∃ q : ℚ, f.eval q = 0 := by
  have hne : f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hf; omega
  have hle : f.degree ≤ 1 := by rw [degree_eq_natDegree hne, hf]; rfl
  have hc1 : f.coeff 1 ≠ 0 := hf ▸ leadingCoeff_ne_zero.mpr hne
  refine ⟨-f.coeff 0 / f.coeff 1, ?_⟩
  rw [congrArg (eval (-f.coeff 0 / f.coeff 1)) (eq_X_add_C_of_degree_le_one hle)]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  field_simp [hc1]; ring

private lemma isUnit_of_natDegree_eq_zero {f : ℚ[X]} (hf0 : f ≠ 0) (hf : f.natDegree = 0) :
    IsUnit f := by
  rw [eq_C_of_natDegree_eq_zero hf]
  exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (hf ▸ leadingCoeff_ne_zero.mpr hf0))

/-- The rational cubic `X ^ 3 - X - 1` is irreducible over `ℚ`. -/
theorem irreducible_plasticPoly_rat :
    Irreducible (plasticPoly.map (Int.castRingHom ℚ)) := by
  set P : ℚ[X] := plasticPoly.map (Int.castRingHom ℚ)
  have hP_monic : P.Monic := monic_plasticPoly.map (Int.castRingHom ℚ)
  have hP_deg : P.natDegree = 3 := by
    rw [monic_plasticPoly.natDegree_map (Int.castRingHom ℚ), natDegree_plasticPoly]
  have hno_root : ∀ q : ℚ, P.eval q ≠ 0 := by
    intro q hq
    have hq_eq : q ^ 3 - q - 1 = 0 := by
      have : (plasticPoly.map (Int.castRingHom ℚ)).eval q = 0 := hq
      rw [plasticPoly_def] at this
      simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
        eval_sub, eval_pow, eval_X, eval_one] using this
    have hreal : (q : ℝ) ^ 3 = (q : ℝ) + 1 := by exact_mod_cast (by linarith : q ^ 3 = q + 1)
    exact Real.irrational_plasticRatio ⟨q, Real.pow_three_eq_add_one_iff.mp hreal⟩
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hP_monic.ne_zero)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hP_monic.ne_zero)
  have hsum : a.natDegree + b.natDegree = 3 := by rw [← natDegree_mul ha0 hb0, ← hab, hP_deg]
  by_cases ha : a.natDegree = 0
  · exact Or.inl (isUnit_of_natDegree_eq_zero ha0 ha)
  · by_cases hb : b.natDegree = 0
    · exact Or.inr (isUnit_of_natDegree_eq_zero hb0 hb)
    · rcases (by omega : a.natDegree = 1 ∨ b.natDegree = 1) with ha1 | hb1
      · obtain ⟨q, hq⟩ := exists_rat_root_of_natDegree_eq_one ha1
        exact (hno_root q (by rw [hab, eval_mul, hq, zero_mul])).elim
      · obtain ⟨q, hq⟩ := exists_rat_root_of_natDegree_eq_one hb1
        exact (hno_root q (by rw [hab, eval_mul, hq, mul_zero])).elim

/-- The integer cubic `X ^ 3 - X - 1` is irreducible over `ℤ`. -/
theorem irreducible_plasticPoly : Irreducible plasticPoly :=
  monic_plasticPoly.irreducible_iff_irreducible_map_fraction_map.mpr irreducible_plasticPoly_rat

end Polynomial

namespace Real

/-- The minimal polynomial of `Real.plasticRatio` over `ℤ` is `Polynomial.plasticPoly`. -/
@[simp, grind =]
theorem minpoly_int_plasticRatio : minpoly ℤ plasticRatio = Polynomial.plasticPoly :=
  minpoly_int_eq_of_irreducible_rat Polynomial.monic_plasticPoly
    Polynomial.irreducible_plasticPoly_rat Polynomial.aeval_plasticRatio_plasticPoly

/-- The minimal polynomial of `Real.plasticRatio` over `ℚ` is
`Polynomial.plasticPoly.map (Int.castRingHom ℚ)`. -/
@[simp, grind =]
theorem minpoly_rat_plasticRatio :
    minpoly ℚ plasticRatio = Polynomial.plasticPoly.map (Int.castRingHom ℚ) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ isIntegral_plasticRatio,
    minpoly_int_plasticRatio]
  rfl

end Real

namespace Complex

/-- The upper-half-plane complex conjugate root of `X ^ 3 - X - 1`, equal to
`-ρ / 2 + (√(3 * ρ ^ 2 - 4) / 2) * I` where `ρ = Real.plasticRatio`. -/
noncomputable def plasticConj : ℂ :=
  ((-Real.plasticRatio / 2 : ℝ) : ℂ) + ((√(3 * Real.plasticRatio ^ 2 - 4) / 2 : ℝ) : ℂ) * I

/-- Definitional expansion of `Complex.plasticConj`. -/
theorem plasticConj_def :
    plasticConj =
      ((-Real.plasticRatio / 2 : ℝ) : ℂ) +
        ((√(3 * Real.plasticRatio ^ 2 - 4) / 2 : ℝ) : ℂ) * I := by rfl

/-- Real part of `Complex.plasticConj`. -/
@[simp, grind =]
theorem plasticConj_re : plasticConj.re = -Real.plasticRatio / 2 := by
  simp [plasticConj_def]

/-- Imaginary part of `Complex.plasticConj`. -/
@[simp, grind =]
theorem plasticConj_im : plasticConj.im = √(3 * Real.plasticRatio ^ 2 - 4) / 2 := by
  simp [plasticConj_def]

/-- The imaginary part of `Complex.plasticConj` is strictly positive. -/
theorem plasticConj_im_pos : 0 < plasticConj.im := by
  rw [plasticConj_im]
  exact div_pos (Real.sqrt_pos.mpr Real.three_mul_plasticRatio_sq_sub_four_pos) two_pos

/-- `Complex.plasticConj` is not real. -/
theorem plasticConj_ne_ofReal (x : ℝ) : plasticConj ≠ (x : ℂ) := by
  intro h
  have him := congrArg Complex.im h
  rw [ofReal_im] at him
  exact plasticConj_im_pos.ne' him

/-- `Complex.plasticConj` is distinct from its complex conjugate. -/
theorem plasticConj_ne_conj : plasticConj ≠ starRingEnd ℂ plasticConj := by
  intro h
  have him := congrArg Complex.im h
  simp only [conj_im] at him
  linarith [plasticConj_im_pos]

/-- Sum of the two non-real roots of `X ^ 3 - X - 1`:
`plasticConj + conj plasticConj = -plasticRatio`. -/
theorem plasticConj_add_conj :
    plasticConj + starRingEnd ℂ plasticConj = -(Real.plasticRatio : ℂ) := by
  apply Complex.ext <;> simp [plasticConj_re, plasticConj_im]

private lemma plastic_disc_eq :
    (Real.plasticRatio ^ 2 + (3 * Real.plasticRatio ^ 2 - 4)) / 4 = Real.plasticRatio⁻¹ := by
  linarith [Real.plasticRatio_sq_sub_one_eq_inv]

/-- Squared modulus of `Complex.plasticConj` equals `Real.plasticRatio⁻¹`. -/
theorem normSq_plasticConj : Complex.normSq plasticConj = Real.plasticRatio⁻¹ := by
  rw [Complex.normSq_apply, plasticConj_re, plasticConj_im]
  have hsq : √(3 * Real.plasticRatio ^ 2 - 4) ^ 2 = 3 * Real.plasticRatio ^ 2 - 4 :=
    Real.sq_sqrt Real.three_mul_plasticRatio_sq_sub_four_pos.le
  calc
    -Real.plasticRatio / 2 * (-Real.plasticRatio / 2) +
        √(3 * Real.plasticRatio ^ 2 - 4) / 2 * (√(3 * Real.plasticRatio ^ 2 - 4) / 2)
        = (Real.plasticRatio ^ 2 + √(3 * Real.plasticRatio ^ 2 - 4) ^ 2) / 4 := by ring
    _ = (Real.plasticRatio ^ 2 + (3 * Real.plasticRatio ^ 2 - 4)) / 4 := by rw [hsq]
    _ = Real.plasticRatio⁻¹ := plastic_disc_eq

/-- Product of the two non-real roots of `X ^ 3 - X - 1`:
`plasticConj * conj plasticConj = plasticRatio⁻¹`. -/
theorem plasticConj_mul_conj :
    plasticConj * starRingEnd ℂ plasticConj = ((Real.plasticRatio⁻¹ : ℝ) : ℂ) := by
  rw [Complex.mul_conj, normSq_plasticConj]

/-- Modulus of `Complex.plasticConj`: `‖plasticConj‖ = 1 / √Real.plasticRatio`. -/
@[simp, grind =]
theorem norm_plasticConj : ‖plasticConj‖ = 1 / √Real.plasticRatio := by
  have hpos : 0 < √Real.plasticRatio := Real.sqrt_pos.mpr Real.plasticRatio_pos
  have hsq : ‖plasticConj‖ ^ 2 = (1 / √Real.plasticRatio) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_plasticConj, div_pow, one_pow,
      Real.sq_sqrt Real.plasticRatio_pos.le, one_div]
  nlinarith [norm_nonneg plasticConj, div_nonneg zero_le_one hpos.le]

/-- Fractional-power form of the modulus of `Complex.plasticConj`:
`‖plasticConj‖ = Real.plasticRatio ^ (-1 / 2)`. -/
theorem norm_plasticConj_eq_rpow : ‖plasticConj‖ = Real.plasticRatio ^ (-(1 : ℝ) / 2) := by
  rw [norm_plasticConj, one_div, Real.sqrt_eq_rpow,
    ← Real.rpow_neg Real.plasticRatio_pos.le, neg_div]

/-- Sharp lower bound `86 / 100 < ‖Complex.plasticConj‖`. -/
theorem norm_plasticConj_gt_086 : (86 : ℝ) / 100 < ‖plasticConj‖ := by
  rw [norm_plasticConj]
  have hρ_pos : 0 < Real.plasticRatio := Real.plasticRatio_pos
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr hρ_pos)]
  have hsq : ((86 : ℝ) / 100 * √Real.plasticRatio) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hρ_pos.le]; linarith [Real.plasticRatio_lt_133]
  nlinarith [show 0 ≤ (86 : ℝ) / 100 * √Real.plasticRatio by positivity]

/-- Sharp upper bound `‖Complex.plasticConj‖ < 87 / 100`. -/
theorem norm_plasticConj_lt_087 : ‖plasticConj‖ < 87 / 100 := by
  rw [norm_plasticConj]
  have hρ_pos : 0 < Real.plasticRatio := Real.plasticRatio_pos
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr hρ_pos)]
  have hsq : (1 : ℝ) ^ 2 < (87 / 100 * √Real.plasticRatio) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hρ_pos.le]; linarith [Real.plasticRatio_gt_1324]
  nlinarith [show 0 ≤ (87 : ℝ) / 100 * √Real.plasticRatio by positivity]

/-- Both non-real conjugates of `Real.plasticRatio` lie strictly inside the open unit disk. -/
theorem norm_plasticConj_lt_one : ‖plasticConj‖ < 1 :=
  norm_plasticConj_lt_087.trans (by norm_num)

/-- Quadratic relation satisfied by `Complex.plasticConj`:
`plasticConj ^ 2 + ρ * plasticConj + ρ⁻¹ = 0`. -/
theorem plasticConj_sq_add :
    plasticConj ^ 2 + (Real.plasticRatio : ℂ) * plasticConj +
      ((Real.plasticRatio⁻¹ : ℝ) : ℂ) = 0 := by
  linear_combination plasticConj * plasticConj_add_conj - plasticConj_mul_conj

/-- Defining cubic relation satisfied by `Complex.plasticConj`:
`plasticConj ^ 3 = plasticConj + 1`. -/
theorem plasticConj_cube : plasticConj ^ 3 = plasticConj + 1 := by
  have h1 : ((Real.plasticRatio⁻¹ : ℝ) : ℂ) - (Real.plasticRatio : ℂ) ^ 2 = -1 := by
    exact_mod_cast (by linarith [Real.plasticRatio_sq_sub_one_eq_inv] :
      Real.plasticRatio⁻¹ - Real.plasticRatio ^ 2 = -1)
  have h2 : (Real.plasticRatio : ℂ) * ((Real.plasticRatio⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ Real.plasticRatio_ne_zero
  linear_combination
    (plasticConj - (Real.plasticRatio : ℂ)) * plasticConj_sq_add - plasticConj * h1 + h2

/-- Explicit Cardano radical formula for `Complex.plasticConj`:
`-(r₁ + r₂) / 12 + (√3 * (r₁ - r₂) / 12) * I` where `r₁, r₂ = signedCbrt (108 ± 12 * √69)`. -/
theorem plasticConj_eq_radical :
    plasticConj =
      (((-(Real.signedCbrt (108 + 12 * √69) +
          Real.signedCbrt (108 - 12 * √69)) / 12 : ℝ) : ℂ) +
        ((√3 * (Real.signedCbrt (108 + 12 * √69) -
          Real.signedCbrt (108 - 12 * √69)) / 12 : ℝ) : ℂ) * I) := by
  set r₁ : ℝ := Real.signedCbrt (108 + 12 * √69)
  set r₂ : ℝ := Real.signedCbrt (108 - 12 * √69)
  have hsum : r₁ + r₂ = 6 * Real.plasticRatio := by linarith [Real.plasticRatio_eq_div_six]
  have hprod : r₁ * r₂ = 12 := by
    dsimp only [r₁, r₂]
    rw [← Real.signedCbrt_mul,
      show (108 + 12 * √69) * (108 - 12 * √69) = 108 ^ 2 - 144 * (√69) ^ 2 by ring,
      Real.sq_sqrt (by norm_num), show (108 : ℝ) ^ 2 - 144 * 69 = 12 ^ 3 by norm_num,
      Real.signedCbrt_cube]
  have hr_lt : r₂ < r₁ := by
    dsimp only [r₁, r₂]
    rw [Real.signedCbrt_lt_signedCbrt_iff]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 69)]
  have him_eq : √(3 * Real.plasticRatio ^ 2 - 4) / 2 = √3 * (r₁ - r₂) / 12 := by
    have hD_pos : 0 ≤ 3 * Real.plasticRatio ^ 2 - 4 :=
      Real.three_mul_plasticRatio_sq_sub_four_pos.le
    have hlhs_nn : 0 ≤ √(3 * Real.plasticRatio ^ 2 - 4) / 2 := by positivity
    have hrhs_nn : 0 ≤ √3 * (r₁ - r₂) / 12 :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg 3) (by linarith)) (by norm_num)
    have hsq : (√(3 * Real.plasticRatio ^ 2 - 4) / 2) ^ 2 = (√3 * (r₁ - r₂) / 12) ^ 2 := by
      calc
        (√(3 * Real.plasticRatio ^ 2 - 4) / 2) ^ 2
            = (3 * Real.plasticRatio ^ 2 - 4) / 4 := by
                rw [div_pow, Real.sq_sqrt hD_pos]; norm_num
        _ = 3 * ((6 * Real.plasticRatio) ^ 2 - 4 * 12) / 144 := by ring
        _ = 3 * ((r₁ + r₂) ^ 2 - 4 * (r₁ * r₂)) / 144 := by rw [hsum, hprod]
        _ = (√3) ^ 2 * (r₁ - r₂) ^ 2 / 144 := by
              rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
        _ = (√3 * (r₁ - r₂) / 12) ^ 2 := by ring
    nlinarith
  apply Complex.ext
  · simp only [plasticConj_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero]
    linarith
  · simp only [plasticConj_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
      mul_one, add_zero, zero_add]
    exact him_eq

end Complex

namespace Polynomial

/-- Factorization of `X ^ 3 - X - 1` over `ℂ` into a linear factor at `Real.plasticRatio` and the
real-coefficient quadratic factor `X ^ 2 + ρ * X + ρ⁻¹`. -/
theorem plasticPoly_map_complex_eq_mul_quadratic :
    plasticPoly.map (Int.castRingHom ℂ) =
      (X - C (Real.plasticRatio : ℂ)) *
        (X ^ 2 + C (Real.plasticRatio : ℂ) * X + C (Real.plasticRatio⁻¹ : ℂ)) := by
  rw [plasticPoly_def]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  have h1 : (Real.plasticRatio : ℂ) ^ 2 - (Real.plasticRatio⁻¹ : ℂ) = 1 := by
    exact_mod_cast (by linarith [Real.plasticRatio_sq_sub_one_eq_inv] :
      Real.plasticRatio ^ 2 - Real.plasticRatio⁻¹ = 1)
  have h2 : (Real.plasticRatio : ℂ) * (Real.plasticRatio⁻¹ : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ Real.plasticRatio_ne_zero
  have hC1 : C (Real.plasticRatio : ℂ) ^ 2 - C (Real.plasticRatio⁻¹ : ℂ) = 1 := by
    rw [← map_pow, ← map_sub, h1, map_one]
  have hC2 : C (Real.plasticRatio : ℂ) * C (Real.plasticRatio⁻¹ : ℂ) = 1 := by
    rw [← map_mul, h2, map_one]
  linear_combination X * hC1 + hC2

/-- Complete linear factorization of `X ^ 3 - X - 1` over `ℂ`. -/
theorem plasticPoly_map_complex_eq_mul_linear :
    plasticPoly.map (Int.castRingHom ℂ) =
      (X - C (Real.plasticRatio : ℂ)) * (X - C Complex.plasticConj) *
        (X - C (starRingEnd ℂ Complex.plasticConj)) := by
  rw [plasticPoly_map_complex_eq_mul_quadratic, mul_assoc]
  congr 1
  have hsum : C Complex.plasticConj + C (starRingEnd ℂ Complex.plasticConj) =
      -C (Real.plasticRatio : ℂ) := by
    rw [← map_add, Complex.plasticConj_add_conj, map_neg]
  have hprod : C Complex.plasticConj * C (starRingEnd ℂ Complex.plasticConj) =
      C (Real.plasticRatio⁻¹ : ℂ) := by
    rw [← map_mul, Complex.plasticConj_mul_conj, Complex.ofReal_inv]
  linear_combination X * hsum - hprod

/-- Exact complex root set of `Polynomial.plasticPoly.map (Int.castRingHom ℂ)`. -/
theorem rootSet_plasticPoly_complex :
    (plasticPoly.map (Int.castRingHom ℂ)).rootSet ℂ =
      {(Real.plasticRatio : ℂ), Complex.plasticConj,
        starRingEnd ℂ Complex.plasticConj} := by
  have hne : plasticPoly.map (Int.castRingHom ℂ) ≠ 0 :=
    (monic_plasticPoly.map (Int.castRingHom ℂ)).ne_zero
  ext w
  rw [mem_rootSet_of_ne hne, aeval_def, eval₂_eq_eval_map]
  change ((plasticPoly.map (Int.castRingHom ℂ)).map (RingHom.id ℂ)).eval w = 0 ↔ _
  rw [Polynomial.map_id, plasticPoly_map_complex_eq_mul_linear]
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- `Real.plasticRatio` is the unique simple dominant complex root of `X ^ 3 - X - 1`. -/
theorem isUniqueSimpleDominantRoot_plasticPoly :
    (plasticPoly.map (Int.castRingHom ℂ)).IsUniqueSimpleDominantRoot
      (Real.plasticRatio : ℂ) := by
  rw [plasticPoly_map_complex_eq_mul_linear, mul_assoc]
  have hQ : (X - C Complex.plasticConj) *
      (X - C (starRingEnd ℂ Complex.plasticConj)) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  refine isUniqueSimpleDominantRoot_X_sub_C_mul hQ fun w hw ↦ ?_
  have hw_eval : ((X - C Complex.plasticConj) *
      (X - C (starRingEnd ℂ Complex.plasticConj))).eval w = 0 := by
    have h := (mem_rootSet_of_ne hQ).mp hw
    rw [aeval_def, eval₂_eq_eval_map] at h
    change (((X - C Complex.plasticConj) *
      (X - C (starRingEnd ℂ Complex.plasticConj))).map (RingHom.id ℂ)).eval w = 0 at h
    simpa [Polynomial.map_id] using h
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hw_eval
  have hnorm_ρ : ‖(Real.plasticRatio : ℂ)‖ = Real.plasticRatio := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.plasticRatio_pos]
  rw [hnorm_ρ]
  rcases hw_eval with rfl | rfl
  · exact Complex.norm_plasticConj_lt_one.trans Real.one_lt_plasticRatio
  · rw [Complex.norm_conj]
    exact Complex.norm_plasticConj_lt_one.trans Real.one_lt_plasticRatio

/-- `Real.plasticRatio` is the unique simple dominant real root of the rational cubic
`X ^ 3 - X - 1`. -/
theorem hasUniqueSimpleDominantRealRoot_plasticPoly :
    (plasticPoly.map (Int.castRingHom ℚ)).HasUniqueSimpleDominantRealRoot
      Real.plasticRatio := by
  rw [hasUniqueSimpleDominantRealRoot_iff, Polynomial.map_map,
    show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
  exact isUniqueSimpleDominantRoot_plasticPoly

/-- The subdominant root norm of `X ^ 3 - X - 1` at `Real.plasticRatio` is
`1 / √Real.plasticRatio`. -/
theorem subdominantNorm_plasticPoly :
    (plasticPoly.map (Int.castRingHom ℂ)).subdominantNorm (Real.plasticRatio : ℂ) =
      1 / √Real.plasticRatio := by
  apply le_antisymm
  · rw [subdominantNorm_le_iff (by positivity)]
    intro w hw hne
    rw [rootSet_plasticPoly_complex, Set.mem_insert_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact Complex.norm_plasticConj.le
    · rw [Complex.norm_conj]; exact Complex.norm_plasticConj.le
  · rw [← Complex.norm_plasticConj]
    refine norm_le_subdominantNorm ?_ (Complex.plasticConj_ne_ofReal Real.plasticRatio)
    rw [rootSet_plasticPoly_complex]; simp

end Polynomial

namespace Real

/-- The plastic constant is a cubic Pisot number (`TauCeti.IsPisot Real.plasticRatio`). -/
theorem isPisot_plasticRatio : TauCeti.IsPisot plasticRatio := by
  rw [TauCeti.isPisot_iff_rootSet_minpoly_rat]
  refine ⟨one_lt_plasticRatio, isIntegral_plasticRatio, fun γ hγ hne ↦ ?_⟩
  have hmem : γ ∈ (Polynomial.plasticPoly.map (Int.castRingHom ℂ)).rootSet ℂ := by
    rw [minpoly_rat_plasticRatio,
      Polynomial.mem_rootSet_of_ne (Polynomial.monic_plasticPoly.map (Int.castRingHom ℚ)).ne_zero,
      Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map,
      show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from
        RingHom.ext_int _ _] at hγ
    rw [Polynomial.mem_rootSet_of_ne
        (Polynomial.monic_plasticPoly.map (Int.castRingHom ℂ)).ne_zero,
      Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    change ((Polynomial.plasticPoly.map (Int.castRingHom ℂ)).map (RingHom.id ℂ)).eval γ = 0
    rwa [Polynomial.map_id]
  rw [Polynomial.rootSet_plasticPoly_complex, Set.mem_insert_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact (hne rfl).elim
  · exact Complex.norm_plasticConj_lt_one
  · rw [Complex.norm_conj]; exact Complex.norm_plasticConj_lt_one

/-- The plastic constant is a Perron number. -/
theorem isPerron_plasticRatio : plasticRatio.IsPerron := isPisot_plasticRatio.isPerron

/-- The plastic constant is not a Salem number. -/
theorem not_isSalem_plasticRatio : ¬ plasticRatio.IsSalem :=
  isPisot_plasticRatio.not_isSalem

end Real

/-! ### 3. The homogeneous Padovan–Perrin linear recurrence and Binet asymptotics -/

namespace LinearRecurrence

/-- The order-`3` homogeneous **Padovan–Perrin linear recurrence** `u (n + 3) = u (n + 1) + u n`
over a commutative semiring `α`, with coefficient vector `![1, 1, 0]`. -/
@[expose] def padovanRec (α : Type*) [CommSemiring α] : LinearRecurrence α := ⟨3, ![1, 1, 0]⟩

/-- Definitional expansion of `LinearRecurrence.padovanRec`. -/
theorem padovanRec_def (α : Type*) [CommSemiring α] : padovanRec α = ⟨3, ![1, 1, 0]⟩ := rfl

/-- The order of `LinearRecurrence.padovanRec α` is `3`. -/
@[simp, grind =]
theorem padovanRec_order (α : Type*) [CommSemiring α] : (padovanRec α).order = 3 := rfl

/-- The coefficient vector of `LinearRecurrence.padovanRec α` is `![1, 1, 0]`. -/
@[simp, grind =]
theorem padovanRec_coeffs (α : Type*) [CommSemiring α] : (padovanRec α).coeffs = ![1, 1, 0] := rfl

/-- A sequence `u : ℕ → α` solves `padovanRec α` if and only if
`u (n + 3) = u (n + 1) + u n` for every `n : ℕ`. -/
theorem isSolution_padovanRec_iff {α : Type*} [CommSemiring α] (u : ℕ → α) :
    (padovanRec α).IsSolution u ↔ ∀ n : ℕ, u (n + 3) = u (n + 1) + u n := by
  refine forall_congr' fun n ↦ ?_
  change u (n + 3) = ∑ i : Fin 3, ![1, 1, 0] i * u (n + i) ↔ u (n + 3) = u (n + 1) + u n
  rw [Fin.sum_univ_three]; simp [add_comm]

/-- The characteristic polynomial of `LinearRecurrence.padovanRec α` over a commutative ring `α`
is `X ^ 3 - X - 1`. -/
theorem charPoly_padovanRec (α : Type*) [CommRing α] :
    (padovanRec α).charPoly = X ^ 3 - X - 1 := by
  rw [charPoly, padovanRec, Fin.sum_univ_three]
  simp [← C_mul_X_pow_eq_monomial]
  ring

/-- Over `ℤ`, the characteristic polynomial of `padovanRec ℤ` equals `Polynomial.plasticPoly`. -/
theorem charPoly_padovanRec_int : (padovanRec ℤ).charPoly = Polynomial.plasticPoly := by
  rw [charPoly_padovanRec, Polynomial.plasticPoly_def]

/-- Positive geometric witness: the powers `n ↦ Real.plasticRatio ^ n` solve `padovanRec ℝ`. -/
theorem geom_plasticRatio_isSol_padovanRec :
    (padovanRec ℝ).IsSolution (Real.plasticRatio ^ ·) :=
  (isSolution_padovanRec_iff _).mpr Real.plasticRatio_pow_add_three

/-- Negative witness on `[Nontrivial]` carrier `ℝ`: the powers `n ↦ Real.goldenRatio ^ n` do not
solve `padovanRec ℝ`. -/
theorem not_geom_goldenRatio_isSol_padovanRec :
    ¬ (padovanRec ℝ).IsSolution (Real.goldenRatio ^ ·) := by
  rw [isSolution_padovanRec_iff]
  intro h
  have h0 := h 0
  simp only [zero_add, pow_zero, pow_one] at h0
  nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]

end LinearRecurrence

namespace Real

/-- Explicit plastic leading coefficient for a real sequence `u : ℕ → ℝ` solving the
Padovan–Perrin recurrence `u (n + 3) = u (n + 1) + u n`:
`(u 2 + ρ * u 1 + (ρ ^ 2 - 1) * u 0) / (3 * ρ ^ 2 - 1)`. -/
@[expose] noncomputable def plasticCoeff (u : ℕ → ℝ) : ℝ :=
  (u 2 + plasticRatio * u 1 + (plasticRatio ^ 2 - 1) * u 0) / (3 * plasticRatio ^ 2 - 1)

/-- Definitional expansion of `Real.plasticCoeff`. -/
theorem plasticCoeff_def (u : ℕ → ℝ) :
    plasticCoeff u =
      (u 2 + plasticRatio * u 1 + (plasticRatio ^ 2 - 1) * u 0) / (3 * plasticRatio ^ 2 - 1) := rfl

private lemma plastic_deriv_pos : 0 < 3 * plasticRatio ^ 2 - 1 := by
  nlinarith [one_lt_plasticRatio]

/-- For the geometric eigenmode `n ↦ plasticRatio ^ n`, `plasticCoeff` equals `1`. -/
@[simp, grind =]
theorem plasticCoeff_pow : plasticCoeff (plasticRatio ^ ·) = 1 := by
  rw [plasticCoeff_def, div_eq_one_iff_eq plastic_deriv_pos.ne']; ring

/-- Positivity of `Real.plasticCoeff u` under nonnegative initial values not all zero. -/
theorem plasticCoeff_pos {u : ℕ → ℝ} (h0 : 0 ≤ u 0) (h1 : 0 ≤ u 1) (h2 : 0 ≤ u 2)
    (hsum : 0 < u 0 + u 1 + u 2) :
    0 < plasticCoeff u := by
  rw [plasticCoeff_def]
  refine div_pos ?_ plastic_deriv_pos
  have hc1 : 0 < plasticRatio := plasticRatio_pos
  have hc0 : 0 < plasticRatio ^ 2 - 1 :=
    plasticRatio_sq_sub_one_eq_inv ▸ inv_pos.mpr plasticRatio_pos
  rcases h0.eq_or_lt with h0' | h0'
  · rcases h1.eq_or_lt with h1' | h1'
    · nlinarith [show 0 < u 2 by linarith]
    · nlinarith
  · nlinarith

/-- Positivity of `Real.plasticCoeff u` when the first three terms are strictly positive. -/
theorem plasticCoeff_pos_of_pos {u : ℕ → ℝ} (h0 : 0 < u 0) (h1 : 0 < u 1) (h2 : 0 < u 2) :
    0 < plasticCoeff u :=
  plasticCoeff_pos h0.le h1.le h2.le (by linarith)

/-- Exact eigenmode identity for any real solution `u` of `u (n + 3) = u (n + 1) + u n`:
the linear functional `u (n + 2) + ρ * u (n + 1) + (ρ ^ 2 - 1) * u n` scales by `ρ` at each step
and equals `plasticCoeff u * (3 * ρ ^ 2 - 1) * ρ ^ n`. -/
theorem padovan_eigenmode_eq {u : ℕ → ℝ} (hu : ∀ n : ℕ, u (n + 3) = u (n + 1) + u n) (n : ℕ) :
    u (n + 2) + plasticRatio * u (n + 1) + (plasticRatio ^ 2 - 1) * u n =
      plasticCoeff u * (3 * plasticRatio ^ 2 - 1) * plasticRatio ^ n := by
  induction n with
  | zero => rw [plasticCoeff_def, pow_zero, mul_one, div_mul_cancel₀ _ plastic_deriv_pos.ne']
  | succ k ih =>
    calc
      u (k + 1 + 2) + plasticRatio * u (k + 1 + 1) + (plasticRatio ^ 2 - 1) * u (k + 1)
          = (u (k + 1) + u k) + plasticRatio * u (k + 2) +
              (plasticRatio ^ 2 - 1) * u (k + 1) := by
              rw [show k + 1 + 2 = k + 3 from rfl, show k + 1 + 1 = k + 2 from rfl, hu k]
      _ = plasticRatio *
            (u (k + 2) + plasticRatio * u (k + 1) + (plasticRatio ^ 2 - 1) * u k) := by
            linear_combination -u k * plasticRatio_cube
      _ = plasticRatio *
            (plasticCoeff u * (3 * plasticRatio ^ 2 - 1) * plasticRatio ^ k) := by rw [ih]
      _ = plasticCoeff u * (3 * plasticRatio ^ 2 - 1) * plasticRatio ^ (k + 1) := by
            rw [pow_succ]; ring

private lemma padovan_remainder_order_two {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u (n + 3) = u (n + 1) + u n) (n : ℕ) :
    (u (n + 2) - plasticCoeff u * plasticRatio ^ (n + 2)) +
        plasticRatio * (u (n + 1) - plasticCoeff u * plasticRatio ^ (n + 1)) +
        plasticRatio⁻¹ * (u n - plasticCoeff u * plasticRatio ^ n) = 0 := by
  rw [← plasticRatio_sq_sub_one_eq_inv]
  linear_combination padovan_eigenmode_eq hu n

private lemma padovan_remainder_complex_binet {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u (n + 3) = u (n + 1) + u n) :
    ∃ a b : ℂ, ∀ n : ℕ,
      ((u n - plasticCoeff u * plasticRatio ^ n : ℝ) : ℂ) =
        a * Complex.plasticConj ^ n + b * (starRingEnd ℂ Complex.plasticConj) ^ n := by
  set r : ℕ → ℝ := fun n ↦ u n - plasticCoeff u * plasticRatio ^ n
  set z₁ : ℂ := Complex.plasticConj
  set z₂ : ℂ := starRingEnd ℂ Complex.plasticConj
  have hz_ne : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr Complex.plasticConj_ne_conj
  set a : ℂ := ((r 1 : ℂ) - z₂ * (r 0 : ℂ)) / (z₁ - z₂)
  set b : ℂ := (z₁ * (r 0 : ℂ) - (r 1 : ℂ)) / (z₁ - z₂)
  have hz₁_sq : z₁ ^ 2 + (plasticRatio : ℂ) * z₁ + ((plasticRatio⁻¹ : ℝ) : ℂ) = 0 :=
    Complex.plasticConj_sq_add
  have hz₂_sq : z₂ ^ 2 + (plasticRatio : ℂ) * z₂ + ((plasticRatio⁻¹ : ℝ) : ℂ) = 0 := by
    simpa only [map_add, map_mul, map_pow, map_zero, Complex.conj_ofReal] using
      congrArg (starRingEnd ℂ) hz₁_sq
  have hbase0 : (r 0 : ℂ) = a * z₁ ^ 0 + b * z₂ ^ 0 := by
    simp only [a, b, pow_zero, mul_one]; field_simp [hz_ne]; ring
  have hbase1 : (r 1 : ℂ) = a * z₁ ^ 1 + b * z₂ ^ 1 := by
    simp only [a, b, pow_one]; field_simp [hz_ne]; ring
  have hpair : ∀ n : ℕ, (r n : ℂ) = a * z₁ ^ n + b * z₂ ^ n ∧
      (r (n + 1) : ℂ) = a * z₁ ^ (n + 1) + b * z₂ ^ (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨hbase0, hbase1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hrec : (r (k + 2) : ℂ) + (plasticRatio : ℂ) * (r (k + 1) : ℂ) +
          ((plasticRatio⁻¹ : ℝ) : ℂ) * (r k : ℂ) = 0 := by
        exact_mod_cast padovan_remainder_order_two hu k
      rw [ih.1, ih.2] at hrec
      linear_combination hrec - a * z₁ ^ k * hz₁_sq - b * z₂ ^ k * hz₂_sq
  exact ⟨a, b, fun n ↦ (hpair n).1⟩

/-- **Quantitative Binet remainder bound** for arbitrary real solutions of the Padovan–Perrin
recurrence: every sequence `u : ℕ → ℝ` with `u (n + 3) = u (n + 1) + u n` obeys
`|u n - plasticCoeff u * ρ ^ n| ≤ C * (1 / √ρ) ^ n` for some `C ≥ 0`. -/
theorem exists_abs_sub_plasticCoeff_mul_pow_le {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u (n + 3) = u (n + 1) + u n) :
    ∃ C ≥ 0, ∀ n : ℕ,
      |u n - plasticCoeff u * plasticRatio ^ n| ≤ C * (1 / √plasticRatio) ^ n := by
  obtain ⟨a, b, hbinet⟩ := padovan_remainder_complex_binet hu
  refine ⟨‖a‖ + ‖b‖, by positivity, fun n ↦ ?_⟩
  rw [show |u n - plasticCoeff u * plasticRatio ^ n| =
      ‖((u n - plasticCoeff u * plasticRatio ^ n : ℝ) : ℂ)‖ by
    rw [Complex.norm_real, Real.norm_eq_abs], hbinet n]
  calc
    ‖a * Complex.plasticConj ^ n + b * (starRingEnd ℂ Complex.plasticConj) ^ n‖
        ≤ ‖a * Complex.plasticConj ^ n‖ +
            ‖b * (starRingEnd ℂ Complex.plasticConj) ^ n‖ := norm_add_le _ _
    _ = (‖a‖ + ‖b‖) * (1 / √plasticRatio) ^ n := by
          rw [norm_mul, norm_mul, norm_pow, norm_pow,
            Complex.norm_conj, Complex.norm_plasticConj]
          ring

/-- Uniform boundedness of the Binet error `|u n - plasticCoeff u * ρ ^ n| ≤ C` for every real
solution of `u (n + 3) = u (n + 1) + u n`. -/
theorem exists_abs_sub_plasticCoeff_mul_pow_le_const {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u (n + 3) = u (n + 1) + u n) :
    ∃ C ≥ 0, ∀ n : ℕ, |u n - plasticCoeff u * plasticRatio ^ n| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_sub_plasticCoeff_mul_pow_le hu
  have hr_le : 1 / √plasticRatio ≤ 1 :=
    Complex.norm_plasticConj ▸ Complex.norm_plasticConj_lt_one.le
  refine ⟨C, hC, fun n ↦ (hbound n).trans ?_⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hr_le) hC

/-- Asymptotic convergence `u n / ρ ^ n → plasticCoeff u` for every real solution of the
Padovan–Perrin recurrence `u (n + 3) = u (n + 1) + u n`. -/
theorem tendsto_div_plasticRatio_pow {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u (n + 3) = u (n + 1) + u n) :
    Tendsto (fun n : ℕ ↦ u n / plasticRatio ^ n) atTop (nhds (plasticCoeff u)) := by
  obtain ⟨C, _, hbound⟩ := exists_abs_sub_plasticCoeff_mul_pow_le hu
  set θ : ℝ := (1 / √plasticRatio) / plasticRatio
  have hθ_nonneg : 0 ≤ θ := div_nonneg (by positivity) plasticRatio_pos.le
  have hθ_lt : θ < 1 := by
    have h1 : 1 / √plasticRatio < 1 :=
      Complex.norm_plasticConj ▸ Complex.norm_plasticConj_lt_one
    rw [show θ = (1 / √plasticRatio) / plasticRatio from rfl, div_lt_one plasticRatio_pos]
    exact h1.trans one_lt_plasticRatio
  have hzero : Tendsto (fun n : ℕ ↦ C * θ ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nonneg hθ_lt).const_mul C
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero
  have hρn_pos : 0 < plasticRatio ^ n := pow_pos plasticRatio_pos n
  rw [Real.norm_eq_abs, show u n / plasticRatio ^ n - plasticCoeff u =
      (u n - plasticCoeff u * plasticRatio ^ n) / plasticRatio ^ n by
    field_simp [hρn_pos.ne'], abs_div, abs_of_pos hρn_pos, div_le_iff₀ hρn_pos]
  have hθ_mul : θ ^ n * plasticRatio ^ n = (1 / √plasticRatio) ^ n := by
    rw [← mul_pow, show θ * plasticRatio = 1 / √plasticRatio from
      div_mul_cancel₀ _ plasticRatio_ne_zero]
  exact (hbound n).trans_eq (by rw [mul_assoc, hθ_mul])

end Real
