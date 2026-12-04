module

public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import TauCeti.NumberTheory.DirichletCharacter.GaussSum
public import TauCeti.NumberTheory.DirichletCharacter.LValues
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic
public import TauCeti.NumberTheory.LSeries.Quadratic.Character

import TauCeti.Data.ZMod.Count
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Cotangent
import TauCeti.NumberTheory.LegendreSymbol.ZModChar

/-!
# Functional Equation Critical-Value Pairing and Quadratic Gauss Sums

This module develops the unconditional special-value theory pairing positive-integer critical
values of `riemannZeta` and primitive quadratic `DirichletCharacter.LFunction` with generalized
Bernoulli numbers and primitive quadratic Gauss sums, following L. C. Washington, *Introduction to
Cyclotomic Fields*, 2nd ed., Springer (1997), Ch. 4, H. Davenport, *Multiplicative Number Theory*,
3rd ed., Springer (2000), Ch. 4 and Ch. 9, and B. H. Gross, *On the motive of a reductive group*,
Invent. Math. 130 (1997), 287–313.

## Main declarations

All declarations reside in `NumberTheory.HermitianLattices`:
* **Gauss sums**: `inv_eq_self_of_isQuadratic`, `odd_ne_one_and_two_lt_level`,
  `sq_gaussSum_of_isPrimitive_isQuadratic_odd`, `sq_gaussSum_of_isPrimitive_isQuadratic_even`,
  `norm_gaussSum_stdAddChar_of_isPrimitive`,
  `exists_int_sign_gaussSum_of_isPrimitive_isQuadratic_odd`,
  `exists_int_sign_gaussSum_of_isPrimitive_isQuadratic_even`,
  `rootNumber_eq_one_or_neg_one_of_isPrimitive_isQuadratic`.
* **Gauss–Bernoulli & negative values**: `tsum_int_mul_zpow_neg_eq_two_mul_LFunction`,
  `tsum_int_inv_mul_zpow_neg_odd_eq_two_mul_LFunction`,
  `two_mul_gaussSum_mul_LFunction_inv_eq_generalizedBernoulli`,
  `LFunction_one_sub_nat_eq_generalizedBernoulli`.
* **Odd & unified critical pairing**: `LFunction_odd_nat_re_pos_and_im_eq_zero`,
  `generalizedBernoulli_odd_ne_zero`, `LFunction_one_re_of_isPrimitive_isQuadratic_odd`,
  `LFunction_odd_nat_re_eq`, `generalizedBernoulli_odd_sign_of_gaussSum_eq_I_mul_sqrt`,
  `bernoulli'_two_mul_ne_zero`, `riemannZeta_two_mul_nat_re_eq`, `primUnitaryPositiveLVal`,
  `primUnitaryBernoulliRatAbs`, `primUnitaryPositiveLVal_pos`, `primUnitaryBernoulliRatAbs_pos`,
  `primUnitaryPositiveLVal_eq_archimedean_mul_bernoulliRat`, `prod_Icc_primUnitaryPositiveLVal_eq`.
* **Witnesses & sharpness**: `quadCharModFour`, `quadCharModThree`, `LFunction_quadCharModFour_one`,
  `LFunction_quadCharModFour_three`, `LFunction_quadCharModThree_one`,
  `LFunction_quadCharModThree_three`, `riemannZeta_two_re`, `riemannZeta_four_re`,
  `even_quadratic_odd_bernoulli_and_neg_LFunction_eq_zero`, `quadCharModEight`,
  `imprimQuadCharModTwenty`, `imprimQuadCharModTwenty_sharpness`.
-/

@[expose] public section

open Complex AddChar Finset
open scoped Real Topology ComplexOrder

namespace NumberTheory.HermitianLattices

/-! ### Part 1: Quadratic character transport and primitive quadratic Gauss sums -/
section QuadraticGaussSums

private lemma isPrimitive_ringHomComp_rat_complex {D : ℕ} (χℚ : DirichletCharacter ℚ D)
    (hprim : χℚ.IsPrimitive) :
    DirichletCharacter.IsPrimitive (χℚ.ringHomComp (algebraMap ℚ ℂ)) :=
  (DirichletCharacter.isPrimitive_ringHomComp_iff χℚ (algebraMap ℚ ℂ)
    (algebraMap ℚ ℂ).injective).mpr hprim

private lemma odd_ringHomComp_rat_complex {D : ℕ} (χℚ : DirichletCharacter ℚ D)
    (hodd : χℚ.Odd) : DirichletCharacter.Odd (χℚ.ringHomComp (algebraMap ℚ ℂ)) := by
  change (χℚ.ringHomComp (algebraMap ℚ ℂ)) (-1) = -1
  have h : χℚ (-1) = -1 := hodd
  rw [MulChar.ringHomComp_apply, h, map_neg, map_one]

private lemma even_ringHomComp_rat_complex {D : ℕ} (χℚ : DirichletCharacter ℚ D)
    (heven : χℚ.Even) : DirichletCharacter.Even (χℚ.ringHomComp (algebraMap ℚ ℂ)) := by
  change (χℚ.ringHomComp (algebraMap ℚ ℂ)) (-1) = 1
  have h : χℚ (-1) = 1 := heven
  rw [MulChar.ringHomComp_apply, h, map_one]

private lemma generalizedBernoulli_ringHomComp_rat_complex {D : ℕ} [NeZero D]
    (χℚ : DirichletCharacter ℚ D) (k : ℕ) :
    DirichletCharacter.generalizedBernoulli
        (χℚ.ringHomComp (algebraMap ℚ ℂ) : DirichletCharacter ℂ D) k =
      ((χℚ.generalizedBernoulli k : ℚ) : ℂ) :=
  (DirichletCharacter.map_generalizedBernoulli χℚ (Algebra.ofId ℚ ℂ) k).symm

/-- Every quadratic Dirichlet character is self-inverse (`χ⁻¹ = χ`)
(`\label{lem:hl-quadratic-char-inv}`). -/
theorem inv_eq_self_of_isQuadratic {R : Type*} [CommRing R] {D : ℕ}
    {χ : DirichletCharacter R D} (hquad : χ.IsQuadratic) : χ⁻¹ = χ :=
  hquad.inv

/-- An odd Dirichlet character modulo `D > 0` over a commutative ring with `2 ≠ 0` is nonprincipal
and satisfies `2 < D` (`\label{lem:hl-quadratic-char-inv}`). -/
theorem odd_ne_one_and_two_lt_level {R : Type*} [CommRing R] [NeZero (2 : R)]
    {D : ℕ} [NeZero D] {χ : DirichletCharacter R D} (hodd : χ.Odd) :
    χ ≠ 1 ∧ 2 < D := by
  have hodd_val : χ (-1) = -1 := hodd
  have hne2 : (-1 : R) ≠ 1 := by
    intro h
    have h2 : (2 : R) = 0 := by linear_combination -h
    exact NeZero.ne (2 : R) h2
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    have hone : (1 : DirichletCharacter R D) (-1) = 1 := MulChar.one_apply isUnit_one.neg
    exact hne2 (hodd_val.symm.trans hone)
  refine ⟨hχ1, ?_⟩
  by_contra hD
  have heven : χ (-1) = 1 := DirichletCharacter.even_of_le_two (Nat.not_lt.mp hD) χ
  exact hne2 (hodd_val.symm.trans heven)

/-- For a primitive odd quadratic Dirichlet character `χ` modulo `D`, the square of its standard
Gauss sum `τ(χ)` equals `-D` (`\label{thm:hl-quadratic-gauss-sum}`). -/
theorem sq_gaussSum_of_isPrimitive_isQuadratic_odd {D : ℕ} [NeZero D]
    {χ : DirichletCharacter ℂ D} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    (hodd : χ.Odd) :
    (gaussSum χ ZMod.stdAddChar) ^ 2 = -(D : ℂ) := by
  have hsq := DirichletCharacter.gaussSum_sq_of_isPrimitive_of_isQuadratic hprim hquad
    (ZMod.isPrimitive_stdAddChar D)
  have hodd_val : χ (-1) = -1 := hodd
  rw [ZMod.card, hodd_val, neg_one_mul] at hsq
  exact hsq

/-- For a primitive even quadratic Dirichlet character `χ` modulo `D`, the square of its standard
Gauss sum `τ(χ)` equals `D` (`\label{thm:hl-quadratic-gauss-sum}`). -/
theorem sq_gaussSum_of_isPrimitive_isQuadratic_even {D : ℕ} [NeZero D]
    {χ : DirichletCharacter ℂ D} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    (heven : χ.Even) :
    (gaussSum χ ZMod.stdAddChar) ^ 2 = (D : ℂ) := by
  have hsq := DirichletCharacter.gaussSum_sq_of_isPrimitive_of_isQuadratic hprim hquad
    (ZMod.isPrimitive_stdAddChar D)
  have heven_val : χ (-1) = 1 := heven
  rw [ZMod.card, heven_val, one_mul] at hsq
  exact hsq

/-- The complex norm of the standard Gauss sum of any primitive Dirichlet character modulo `D` is
`√D` (`\label{thm:hl-quadratic-gauss-sum}`). -/
theorem norm_gaussSum_stdAddChar_of_isPrimitive {D : ℕ} [NeZero D]
    {χ : DirichletCharacter ℂ D} (hprim : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt D :=
  hprim.norm_gaussSum (ZMod.isPrimitive_stdAddChar D)

/-- For any primitive odd quadratic Dirichlet character `χ` modulo `D`, there is a sign
`ε ∈ {1, -1} ⊂ ℤ` such that `τ(χ) = ε · i · √D` (`\label{thm:hl-quadratic-gauss-sum}`). -/
theorem exists_int_sign_gaussSum_of_isPrimitive_isQuadratic_odd {D : ℕ} [NeZero D]
    {χ : DirichletCharacter ℂ D} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    (hodd : χ.Odd) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      gaussSum χ ZMod.stdAddChar = (ε : ℂ) * Complex.I * Real.sqrt D := by
  have hsq := sq_gaussSum_of_isPrimitive_isQuadratic_odd hprim hquad hodd
  have hsqrt_sq : ((Real.sqrt D : ℝ) : ℂ) ^ 2 = (D : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (Nat.cast_nonneg D)
  have hw_sq : (Complex.I * (Real.sqrt D : ℂ)) ^ 2 = -(D : ℂ) := by
    rw [mul_pow, Complex.I_sq, hsqrt_sq, neg_one_mul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans hw_sq.symm) with hpos | hneg
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [Int.cast_one, one_mul]
    exact hpos
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [Int.cast_neg, Int.cast_one, neg_one_mul, neg_mul]
    exact hneg

/-- For any primitive even quadratic Dirichlet character `χ` modulo `D`, there is a sign
`ε ∈ {1, -1} ⊂ ℤ` such that `τ(χ) = ε · √D` (`\label{thm:hl-quadratic-gauss-sum}`). -/
theorem exists_int_sign_gaussSum_of_isPrimitive_isQuadratic_even {D : ℕ} [NeZero D]
    {χ : DirichletCharacter ℂ D} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    (heven : χ.Even) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      gaussSum χ ZMod.stdAddChar = (ε : ℂ) * Real.sqrt D := by
  have hsq := sq_gaussSum_of_isPrimitive_isQuadratic_even hprim hquad heven
  have hsqrt_sq : ((Real.sqrt D : ℝ) : ℂ) ^ 2 = (D : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (Nat.cast_nonneg D)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans hsqrt_sq.symm) with hpos | hneg
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [Int.cast_one, one_mul]
    exact hpos
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [Int.cast_neg, Int.cast_one, neg_one_mul]
    exact hneg

private lemma natCast_cpow_half_eq_sqrt (D : ℕ) :
    (D : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt D : ℂ) := by
  have hD : (D : ℂ) = ((D : ℝ) : ℂ) := (Complex.ofReal_natCast D).symm
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hD, hhalf, ← Complex.ofReal_cpow (Nat.cast_nonneg D), Real.sqrt_eq_rpow]

/-- The global root number of any primitive quadratic Dirichlet character is `1` or `-1`
(`\label{thm:hl-quadratic-gauss-sum}`). -/
theorem rootNumber_eq_one_or_neg_one_of_isPrimitive_isQuadratic {D : ℕ} [NeZero D]
    {χ : DirichletCharacter ℂ D} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    χ.rootNumber = 1 ∨ χ.rootNumber = -1 := by
  have hDpos : 0 < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have hsqrt_ne : (Real.sqrt D : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hDpos)
  rw [DirichletCharacter.rootNumber, natCast_cpow_half_eq_sqrt]
  rcases χ.even_or_odd with heven | hodd
  · obtain ⟨ε, hε, hτ⟩ := exists_int_sign_gaussSum_of_isPrimitive_isQuadratic_even hprim hquad heven
    simp only [heven, ↓reduceIte, pow_zero, div_one]
    rw [hτ, mul_div_cancel_right₀ _ hsqrt_ne]
    rcases hε with rfl | rfl
    · exact Or.inl Int.cast_one
    · rw [Int.cast_neg, Int.cast_one]
      exact Or.inr rfl
  · obtain ⟨ε, hε, hτ⟩ := exists_int_sign_gaussSum_of_isPrimitive_isQuadratic_odd hprim hquad hodd
    simp only [hodd.not_even, ↓reduceIte, pow_one]
    rw [hτ, mul_right_comm, mul_div_cancel_right₀ _ Complex.I_ne_zero,
      mul_div_cancel_right₀ _ hsqrt_ne]
    rcases hε with rfl | rfl
    · exact Or.inl Int.cast_one
    · rw [Int.cast_neg, Int.cast_one]
      exact Or.inr rfl

end QuadraticGaussSums

/-! ### Part 2: Bilateral series, universal Gauss–Bernoulli identity, and negative L-values -/
section MasterGaussBernoulli

private lemma summable_nat_char_mul_zpow_neg {D k : ℕ} (χ : DirichletCharacter ℂ D)
    (hk : 2 ≤ k) :
    Summable (fun n : ℕ ↦ χ (n : ZMod D) * (n : ℂ) ^ (-(k : ℤ))) := by
  have hs : 1 < (k : ℂ).re := by
    rw [Complex.natCast_re]
    exact Nat.one_lt_cast.mpr (by omega)
  refine (χ.LSeriesSummable_of_one_lt_re hs).congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have hkz : -(k : ℤ) ≠ 0 := by omega
    simp [LSeries.term_zero, zero_zpow _ hkz]
  · rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, Complex.cpow_natCast, zpow_neg, zpow_natCast]

private lemma tsum_nat_char_mul_zpow_neg_eq_LFunction {D k : ℕ} [NeZero D]
    (χ : DirichletCharacter ℂ D) (hk : 2 ≤ k) :
    (∑' n : ℕ, χ (n : ZMod D) * (n : ℂ) ^ (-(k : ℤ))) = χ.LFunction k := by
  have hs : 1 < (k : ℂ).re := by
    rw [Complex.natCast_re]
    exact Nat.one_lt_cast.mpr (by omega)
  rw [χ.LFunction_eq_LSeries hs, LSeries]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have hkz : -(k : ℤ) ≠ 0 := by omega
    simp [LSeries.term_zero, zero_zpow _ hkz]
  · rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, Complex.cpow_natCast, zpow_neg, zpow_natCast]

/-- For any Dirichlet character `χ` modulo `D` and integer weight `k ≥ 2` of matching parity
`χ (-1) = (-1) ^ k`, the bilateral integer series `∑' n : ℤ, χ(n) n ^ (-k)` equals
`2 * L(k, χ)` (`\label{lem:hl-bilateral-lseries-sum}`). -/
theorem tsum_int_mul_zpow_neg_eq_two_mul_LFunction {D k : ℕ} [NeZero D]
    (χ : DirichletCharacter ℂ D) (hk : 2 ≤ k) (hpar : χ (-1) = (-1 : ℂ) ^ k) :
    (∑' n : ℤ, χ (n : ZMod D) * (n : ℂ) ^ (-(k : ℤ))) = 2 * χ.LFunction k := by
  have heven : ∀ z : ℤ,
      χ ((-z : ℤ) : ZMod D) * ((-z : ℤ) : ℂ) ^ (-(k : ℤ)) =
        χ (z : ZMod D) * (z : ℂ) ^ (-(k : ℤ)) := by
    intro z
    have hz : ((-z : ℤ) : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k * (z : ℂ) ^ (-(k : ℤ)) := by
      rw [Int.cast_neg, neg_eq_neg_one_mul, mul_zpow, zpow_neg, zpow_natCast, zpow_neg,
        zpow_natCast, ← inv_pow, inv_neg_one]
    have hc : χ ((-z : ℤ) : ZMod D) = (-1 : ℂ) ^ k * χ (z : ZMod D) := by
      rw [Int.cast_neg, neg_eq_neg_one_mul, map_mul, hpar]
    rw [hz, hc]
    rcases neg_one_pow_eq_or ℂ k with h | h
    · rw [h]
      ring
    · rw [h]
      ring
  have hsnat := summable_nat_char_mul_zpow_neg χ hk
  have hsnatℤ : Summable (fun n : ℕ ↦ ‖χ ((n : ℤ) : ZMod D) * ((n : ℤ) : ℂ) ^ (-(k : ℤ))‖) :=
    hsnat.norm.congr fun n ↦ by simp
  have hsnegℤ : Summable (fun n : ℕ ↦ ‖χ ((-n : ℤ) : ZMod D) * ((-n : ℤ) : ℂ) ^ (-(k : ℤ))‖) :=
    hsnatℤ.congr fun n ↦ congrArg norm (heven (n : ℤ)).symm
  have hkz : -(k : ℤ) ≠ 0 := by omega
  have hzero : χ ((0 : ℤ) : ZMod D) * ((0 : ℤ) : ℂ) ^ (-(k : ℤ)) = 0 := by
    simp [zero_zpow _ hkz]
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat]
  · rw [hzero, zero_add, two_nsmul, ← two_mul]
    congr 1
    have hpnat := tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ χ (n : ZMod D) * (n : ℂ) ^ (-(k : ℤ)))
    simp only [Int.cast_natCast]
    rw [hpnat]
    have htsum := tsum_nat_char_mul_zpow_neg_eq_LFunction χ hk
    rw [hsnat.tsum_eq_zero_add] at htsum
    have h0' : χ ((0 : ℕ) : ZMod D) * ((0 : ℕ) : ℂ) ^ (-(k : ℤ)) = 0 := by
      simp [zero_zpow _ hkz]
    rw [h0', zero_add] at htsum
    exact htsum
  · exact heven
  · exact (Summable.of_nat_of_neg hsnatℤ hsnegℤ).of_norm

/-- Specialization of the bilateral series identity to an odd quadratic Dirichlet character `χ` at
any odd weight `2 * m + 1 ≥ 3` (`m ≥ 1`): `∑' n : ℤ, χ⁻¹(n) n ^ (-(2m + 1)) = 2 * L(2m + 1, χ)`
(`\label{lem:hl-bilateral-lseries-sum}`). -/
theorem tsum_int_inv_mul_zpow_neg_odd_eq_two_mul_LFunction {D m : ℕ} [NeZero D]
    {χ : DirichletCharacter ℂ D} (hquad : χ.IsQuadratic) (hodd : χ.Odd) (hm : 1 ≤ m) :
    (∑' n : ℤ, χ⁻¹ (n : ZMod D) * (n : ℂ) ^ (-((2 * m + 1 : ℕ) : ℤ))) =
      2 * χ.LFunction (2 * m + 1 : ℕ) := by
  rw [hquad.inv]
  have hodd_val : χ (-1) = -1 := hodd
  have hpar : χ (-1) = (-1 : ℂ) ^ (2 * m + 1) := by
    rw [hodd_val, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
  exact tsum_int_mul_zpow_neg_eq_two_mul_LFunction χ (by omega) hpar

/-- **Universal Primitive Gauss–Bernoulli Identity (`1 ≤ k`).** For any primitive Dirichlet
character `χ` modulo `D` and any integer `k ≥ 1` of matching parity `χ (-1) = (-1) ^ k`,
`2 * τ(χ) * L(k, χ⁻¹) = -(2πi) ^ k / (k! * D ^ (k - 1)) * B_{k, χ}`. This unifies the weight-one
cotangent evaluation (`k = 1`) and the Fourier–Bernoulli evaluation (`k ≥ 2`) into a single formula
valid for all `k ≥ 1` (`\label{thm:hl-master-gauss-bernoulli}`). -/
theorem two_mul_gaussSum_mul_LFunction_inv_eq_generalizedBernoulli {D k : ℕ} [NeZero D]
    {χ : DirichletCharacter ℂ D} (hprim : χ.IsPrimitive) (hk : 1 ≤ k)
    (hpar : χ (-1) = (-1 : ℂ) ^ k) :
    2 * gaussSum χ ZMod.stdAddChar * χ⁻¹.LFunction k =
      -(2 * Real.pi * Complex.I) ^ k / ((k.factorial : ℂ) * (D : ℂ) ^ (k - 1)) *
        χ.generalizedBernoulli k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hodd : χ.Odd := by
      change χ (-1) = -1
      simpa only [pow_one] using hpar
    have hodd_val : χ (-1) = -1 := hodd
    have hχ1 : χ ≠ 1 := (odd_ne_one_and_two_lt_level hodd).1
    have hinv_odd : χ⁻¹.Odd := by
      change χ⁻¹ (-1) = -1
      rw [MulChar.inv_apply_eq_inv', hodd_val, inv_neg, inv_one]
    have hcot := χ⁻¹.two_mul_LFunction_one_eq_sum_mul_cot hinv_odd
    have hsum := hprim.sum_inv_mul_pi_mul_cot (dvd_refl D) hχ1
    simp only [ZMod.natCast_zmod_val] at hsum
    simp_rw [div_mul_eq_mul_div] at hcot
    rw [← Finset.sum_div, hsum] at hcot
    have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
    rw [mul_div_cancel_left₀ _ hD0] at hcot
    have hprod := DirichletCharacter.gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive
      hprim (ZMod.isPrimitive_stdAddChar D)
    rw [ZMod.card, hodd_val, neg_one_mul] at hprod
    simp only [Nat.cast_one, Nat.factorial_one, Nat.sub_self, pow_zero, mul_one, pow_one, div_one]
    have hlhs : 2 * gaussSum χ ZMod.stdAddChar * χ⁻¹.LFunction 1 =
        gaussSum χ ZMod.stdAddChar * (2 * χ⁻¹.LFunction 1) := by ring
    rw [hlhs, hcot]
    calc
      gaussSum χ ZMod.stdAddChar *
          (2 * ↑Real.pi * Complex.I / ↑D * gaussSum χ⁻¹ ZMod.stdAddChar *
            χ.generalizedBernoulli 1) =
          (2 * ↑Real.pi * Complex.I / ↑D) *
            (gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar) *
            χ.generalizedBernoulli 1 := by ring
      _ = (2 * ↑Real.pi * Complex.I / ↑D) * (-(D : ℂ)) * χ.generalizedBernoulli 1 := by
        rw [hprod]
      _ = -(2 * ↑Real.pi * Complex.I) * χ.generalizedBernoulli 1 := by
        field_simp
  · have hpar_inv : χ⁻¹ (-1) = (-1 : ℂ) ^ k := by
      rw [MulChar.inv_apply_eq_inv', hpar]
      rcases neg_one_pow_eq_or ℂ k with h | h
      · rw [h, inv_one]
      · rw [h, inv_neg, inv_one]
    have hbil := tsum_int_mul_zpow_neg_eq_two_mul_LFunction χ⁻¹ hk2 hpar_inv
    have hgb := χ.gaussSum_mul_tsum_inv_pow_eq_generalizedBernoulli hprim hk2
    rw [hbil] at hgb
    have hlhs : 2 * gaussSum χ ZMod.stdAddChar * χ⁻¹.LFunction k =
        gaussSum χ ZMod.stdAddChar * (2 * χ⁻¹.LFunction k) := by ring
    rw [hlhs]
    exact hgb

private lemma gammaℝ_two : Complex.Gammaℝ 2 = (Real.pi : ℂ)⁻¹ := by
  rw [Complex.Gammaℝ_def]
  have h1 : (2 : ℂ) / 2 = 1 := by norm_num
  have h2 : -(2 : ℂ) / 2 = -1 := by norm_num
  rw [h1, h2, Complex.Gamma_one, mul_one, Complex.cpow_neg_one]

private lemma eval_map_algebraMap_rat_complex (p : Polynomial ℚ) (q : ℚ) :
    (p.map (algebraMap ℚ ℂ)).eval ((q : ℝ) : ℂ) = algebraMap ℚ ℂ (p.eval q) := by
  have hq : ((q : ℝ) : ℂ) = algebraMap ℚ ℂ q := by simp
  rw [hq, Polynomial.eval_map, Polynomial.eval₂_at_apply]

/-- **Negative-Integer Algebraic Special Values (`j ≥ 1`).** For any primitive Dirichlet character
`χ` modulo `D` and every integer `j ≥ 1`, `L(1 - j, χ) = -B_{j, χ} / j`
(`\label{prop:hl-negative-integer-lvalues}`). -/
theorem LFunction_one_sub_nat_eq_generalizedBernoulli {D j : ℕ} [NeZero D]
    {χ : DirichletCharacter ℂ D} (hprim : χ.IsPrimitive) (hj : 1 ≤ j) :
    χ.LFunction (1 - (j : ℂ)) = -χ.generalizedBernoulli j / (j : ℂ) := by
  rcases eq_or_lt_of_le hj with rfl | hj2
  · simp only [Nat.cast_one, sub_self, div_one]
    rcases eq_or_ne D 1 with rfl | hD1
    · rw [DirichletCharacter.LFunction_modOne_eq, riemannZeta_zero,
        DirichletCharacter.generalizedBernoulli_modOne, bernoulli'_one]
      norm_num
    · rcases χ.even_or_odd with heven | hodd
      · have heven_val : χ (-1) = 1 := heven
        have h0 : χ.LFunction 0 = 0 := by
          rw [DirichletCharacter.LFunction, ZMod.LFunction_apply_zero_of_even heven.to_fun,
            χ.map_zero' hD1, neg_zero, zero_div]
        have hB0 : χ.generalizedBernoulli 1 = 0 := by
          apply DirichletCharacter.generalizedBernoulli_eq_zero_of_apply_neg_one_eq_neg (Or.inr hD1)
          rw [pow_one, neg_neg]
          exact heven_val
        rw [h0, hB0, neg_zero]
      · have hodd_val : χ (-1) = -1 := hodd
        have hinv_odd : χ⁻¹.Odd := by
          change χ⁻¹ (-1) = -1
          rw [MulChar.inv_apply_eq_inv', hodd_val, inv_neg, inv_one]
        have hfe := hprim.completedLFunction_one_sub 1
        rw [sub_self] at hfe
        have hL0 := χ.LFunction_eq_completed_div_gammaFactor 0 (Or.inr hD1)
        rw [hodd.gammaFactor_def, zero_add, Complex.Gammaℝ_one, div_one] at hL0
        have hL1 : χ⁻¹.completedLFunction 1 = (Real.pi : ℂ)⁻¹ * χ⁻¹.LFunction 1 := by
          have h := χ⁻¹.LFunction_eq_completed_div_gammaFactor 1 (Or.inl one_ne_zero)
          rw [hinv_odd.gammaFactor_def, show (1 : ℂ) + 1 = 2 by ring, gammaℝ_two,
            div_inv_eq_mul] at h
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          calc
            χ⁻¹.completedLFunction 1 =
                (Real.pi : ℂ)⁻¹ * (χ⁻¹.completedLFunction 1 * Real.pi) := by
              field_simp
            _ = (Real.pi : ℂ)⁻¹ * χ⁻¹.LFunction 1 := by rw [← h]
        have hexp : (1 : ℂ) - 1 / 2 = 1 / 2 := by ring
        rw [hfe, hexp, DirichletCharacter.rootNumber] at hL0
        simp only [hodd.not_even, ↓reduceIte, pow_one] at hL0
        rw [hL1] at hL0
        have hDpos : 0 < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
        have hhalf_ne : (D : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
          rw [natCast_cpow_half_eq_sqrt]
          exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hDpos)
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hpar1 : χ (-1) = (-1 : ℂ) ^ 1 := by
          rw [pow_one]
          exact hodd_val
        have hmaster :=
          two_mul_gaussSum_mul_LFunction_inv_eq_generalizedBernoulli hprim le_rfl hpar1
        simp only [Nat.cast_one, Nat.factorial_one, Nat.sub_self, pow_zero, mul_one, pow_one,
          div_one] at hmaster
        calc
          χ.LFunction 0 =
              (2 * Real.pi * Complex.I)⁻¹ *
                (2 * gaussSum χ ZMod.stdAddChar * χ⁻¹.LFunction 1) := by
            rw [hL0]
            field_simp [Complex.I_ne_zero]
          _ = (2 * Real.pi * Complex.I)⁻¹ *
                (-(2 * Real.pi * Complex.I) * χ.generalizedBernoulli 1) := by
            rw [hmaster]
          _ = -χ.generalizedBernoulli 1 := by
            field_simp [Complex.I_ne_zero]
  · set k := j - 1 with hk_def
    have hk_ne : k ≠ 0 := by omega
    have hj_eq : j = k + 1 := by omega
    have h1j : (1 : ℂ) - (j : ℂ) = -(k : ℂ) := by
      rw [hj_eq, Nat.cast_add, Nat.cast_one]
      ring
    rw [h1j, DirichletCharacter.LFunction, ZMod.LFunction]
    have hpow : (D : ℂ) ^ (- -(k : ℂ)) = (D : ℂ) ^ k := by
      rw [neg_neg, Complex.cpow_natCast]
    rw [hpow]
    have hterm : ∀ a : ZMod D,
        HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) (-(k : ℂ)) =
          -1 / ((k : ℂ) + 1) *
            algebraMap ℚ ℂ ((Polynomial.bernoulli (k + 1)).eval ((a.val : ℚ) / (D : ℚ))) := by
      intro a
      have hmem : (a.val : ℝ) / (D : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        refine Set.mem_Icc.mpr ⟨by positivity, ?_⟩
        exact (div_le_one (Nat.cast_pos.mpr (NeZero.pos D))).mpr (Nat.cast_le.mpr a.val_lt.le)
      rw [ZMod.toAddCircle_apply, HurwitzZeta.hurwitzZeta_neg_nat hk_ne hmem]
      have hrat : ((a.val : ℝ) / (D : ℝ) : ℝ) = (((a.val : ℚ) / (D : ℚ) : ℚ) : ℝ) := by
        push_cast
        rfl
      rw [hrat, eval_map_algebraMap_rat_complex]
    simp_rw [hterm, ← hj_eq]
    rw [χ.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval hj2]
    have hj_cast : ((k : ℂ) + 1) = (j : ℂ) := by
      rw [hj_eq, Nat.cast_add, Nat.cast_one]
    simp_rw [hj_cast]
    rw [Finset.mul_sum]
    calc
      ∑ x : ZMod D,
          (D : ℂ) ^ (j - 1) *
            (χ x * (-1 / (j : ℂ) *
              (algebraMap ℚ ℂ) ((Polynomial.bernoulli j).eval ((x.val : ℚ) / (D : ℚ))))) =
          (-1 / (j : ℂ)) * ((D : ℂ) ^ (j - 1) *
            ∑ x : ZMod D, χ x *
              (algebraMap ℚ ℂ) ((Polynomial.bernoulli j).eval ((x.val : ℚ) / (D : ℚ)))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring
      _ = -((D : ℂ) ^ (j - 1) *
            ∑ x : ZMod D, χ x *
              (algebraMap ℚ ℂ) ((Polynomial.bernoulli j).eval ((x.val : ℚ) / (D : ℚ)))) /
          (j : ℂ) := by ring

end MasterGaussBernoulli

/-! ### Part 3: Odd-integer critical values and unconditional Bernoulli nonvanishing -/
section OddCriticalValues

/-- At every positive odd integer `2 * m + 1`, the continued L-function of a nonprincipal quadratic
Dirichlet character is strictly positive real (`\label{prop:hl-odd-lvalue-pos}`). -/
theorem LFunction_odd_nat_re_pos_and_im_eq_zero {D : ℕ} [NeZero D]
    {χ : DirichletCharacter ℂ D} (hquad : χ.IsQuadratic) (hχ1 : χ ≠ 1) (m : ℕ) :
    0 < (χ.LFunction (2 * m + 1 : ℕ)).re ∧ (χ.LFunction (2 * m + 1 : ℕ)).im = 0 := by
  have hle : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ 2 * m + 1)
  have hpos := DirichletCharacter.LFunction_pos_of_one_le hquad hχ1 hle
  rw [Complex.ofReal_natCast] at hpos
  obtain ⟨hre, him⟩ := Complex.pos_iff.mp hpos
  exact ⟨hre, him.symm⟩

private lemma odd_pow_two_pi_I (m : ℕ) :
    -(2 * (Real.pi : ℂ) * Complex.I) ^ (2 * m + 1) =
      ((-1 : ℂ) ^ (m + 1) * (2 * (Real.pi : ℂ)) ^ (2 * m + 1)) * Complex.I := by
  have hI : Complex.I ^ (2 * m + 1) = (-1 : ℂ) ^ m * Complex.I := by
    rw [pow_add, pow_mul, Complex.I_sq, pow_one]
  calc
    -(2 * (Real.pi : ℂ) * Complex.I) ^ (2 * m + 1) =
        -(2 * (Real.pi : ℂ)) ^ (2 * m + 1) * Complex.I ^ (2 * m + 1) := by
      rw [mul_pow, neg_mul]
    _ = -(2 * (Real.pi : ℂ)) ^ (2 * m + 1) * ((-1 : ℂ) ^ m * Complex.I) := by
      rw [hI]
    _ = ((-1 : ℂ) ^ (m + 1) * (2 * (Real.pi : ℂ)) ^ (2 * m + 1)) * Complex.I := by
      rw [pow_succ]
      ring

private lemma LFunction_odd_nat_re_signed {D : ℕ} [NeZero D]
    {χℚ : DirichletCharacter ℚ D} (hprim : χℚ.IsPrimitive) (hquad : χℚ.IsQuadratic)
    (hodd : χℚ.Odd) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hτ : gaussSum (χℚ.ringHomComp (algebraMap ℚ ℂ) : DirichletCharacter ℂ D) ZMod.stdAddChar =
      (ε : ℂ) * Complex.I * Real.sqrt D) (m : ℕ) :
    (DirichletCharacter.LFunction (χℚ.ringHomComp (algebraMap ℚ ℂ)) (2 * m + 1 : ℕ)).re =
      (2 * Real.pi) ^ (2 * m + 1) /
        (2 * ((2 * m).factorial : ℝ) * (D : ℝ) ^ (2 * m) * Real.sqrt D) *
        ((ε : ℝ) * (-1 : ℝ) ^ (m + 1) * (χℚ.generalizedBernoulli (2 * m + 1) : ℝ) /
          (2 * m + 1 : ℝ)) := by
  set χ : DirichletCharacter ℂ D := χℚ.ringHomComp (algebraMap ℚ ℂ)
  have hprimℂ : χ.IsPrimitive := isPrimitive_ringHomComp_rat_complex χℚ hprim
  have hquadℂ : χ.IsQuadratic := hquad.comp _
  have hoddℂ : χ.Odd := odd_ringHomComp_rat_complex χℚ hodd
  have hodd_val : χ (-1) = -1 := hoddℂ
  have hpar : χ (-1) = (-1 : ℂ) ^ (2 * m + 1) := by
    rw [hodd_val, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
  have hmaster := two_mul_gaussSum_mul_LFunction_inv_eq_generalizedBernoulli hprimℂ
    (by omega : 1 ≤ 2 * m + 1) hpar
  rw [hquadℂ.inv, hτ, odd_pow_two_pi_I m,
    generalizedBernoulli_ringHomComp_rat_complex χℚ (2 * m + 1)] at hmaster
  have hsub : 2 * m + 1 - 1 = 2 * m := by omega
  have hfac : ((2 * m + 1).factorial : ℂ) = ((2 * m + 1 : ℕ) : ℂ) * ((2 * m).factorial : ℂ) := by
    exact_mod_cast Nat.factorial_succ (2 * m)
  rw [hsub, hfac] at hmaster
  have hDpos : 0 < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have hsqrt_ne : (Real.sqrt D : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hDpos)
  have h2I_ne : 2 * (ε : ℂ) * Complex.I * (Real.sqrt D : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) hsqrt_ne
    rcases hε with rfl | rfl
    · norm_num
    · norm_num
  have hL_eq : χ.LFunction (2 * m + 1 : ℕ) =
      (((2 * Real.pi) ^ (2 * m + 1) /
          (2 * ((2 * m).factorial : ℝ) * (D : ℝ) ^ (2 * m) * Real.sqrt D) *
          ((ε : ℝ) * (-1 : ℝ) ^ (m + 1) * (χℚ.generalizedBernoulli (2 * m + 1) : ℝ) /
            (2 * m + 1 : ℝ)) : ℝ) : ℂ) := by
    apply mul_left_cancel₀ h2I_ne
    have hlhs : 2 * (ε : ℂ) * Complex.I * (Real.sqrt D : ℂ) * χ.LFunction (2 * m + 1 : ℕ) =
        2 * ((ε : ℂ) * Complex.I * (Real.sqrt D : ℂ)) * χ.LFunction (2 * m + 1 : ℕ) := by ring
    rw [hlhs, hmaster]
    have hfac0 : ((2 * m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hDpow0 : (D : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne D))
    have hodd0 : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rcases hε with rfl | rfl
    · push_cast
      field_simp [Complex.I_ne_zero]
    · push_cast
      field_simp [Complex.I_ne_zero]
  have hre := congrArg Complex.re hL_eq
  rwa [Complex.ofReal_re] at hre

private lemma signed_bernoulli_odd_pos {D : ℕ} [NeZero D]
    {χℚ : DirichletCharacter ℚ D} (hprim : χℚ.IsPrimitive) (hquad : χℚ.IsQuadratic)
    (hodd : χℚ.Odd) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hτ : gaussSum (χℚ.ringHomComp (algebraMap ℚ ℂ) : DirichletCharacter ℂ D) ZMod.stdAddChar =
      (ε : ℂ) * Complex.I * Real.sqrt D) (m : ℕ) :
    0 < (ε : ℚ) * (-1 : ℚ) ^ (m + 1) * χℚ.generalizedBernoulli (2 * m + 1) := by
  set χ : DirichletCharacter ℂ D := χℚ.ringHomComp (algebraMap ℚ ℂ)
  have hoddℂ : χ.Odd := odd_ringHomComp_rat_complex χℚ hodd
  have hχ1ℂ : χ ≠ 1 := (odd_ne_one_and_two_lt_level hoddℂ).1
  have hLpos := (LFunction_odd_nat_re_pos_and_im_eq_zero (hquad.comp _) hχ1ℂ m).1
  rw [LFunction_odd_nat_re_signed hprim hquad hodd hε hτ m] at hLpos
  have hDpos : 0 < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have harch_pos : 0 < (2 * Real.pi) ^ (2 * m + 1) /
      (2 * ((2 * m).factorial : ℝ) * (D : ℝ) ^ (2 * m) * Real.sqrt D) := by
    positivity
  have hquot_pos := pos_of_mul_pos_right hLpos harch_pos.le
  have h2m1_pos : (0 : ℝ) < (2 * m + 1 : ℝ) := by positivity
  have hnum_pos := (div_pos_iff_of_pos_right h2m1_pos).mp hquot_pos
  exact_mod_cast hnum_pos

/-- **Unconditional Nonvanishing of Odd Generalized Bernoulli Numbers.** For every primitive odd
quadratic Dirichlet character `χℚ : DirichletCharacter ℚ D` and every `m : ℕ`,
`B_{2m+1, χℚ} ≠ 0` (`\label{thm:hl-odd-critical-bernoulli}`). -/
theorem generalizedBernoulli_odd_ne_zero {D : ℕ} [NeZero D]
    {χℚ : DirichletCharacter ℚ D} (hprim : χℚ.IsPrimitive) (hquad : χℚ.IsQuadratic)
    (hodd : χℚ.Odd) (m : ℕ) :
    χℚ.generalizedBernoulli (2 * m + 1) ≠ 0 := by
  set χ : DirichletCharacter ℂ D := χℚ.ringHomComp (algebraMap ℚ ℂ)
  have hprimℂ : χ.IsPrimitive := isPrimitive_ringHomComp_rat_complex χℚ hprim
  have hoddℂ : χ.Odd := odd_ringHomComp_rat_complex χℚ hodd
  obtain ⟨ε, hε, hτ⟩ := exists_int_sign_gaussSum_of_isPrimitive_isQuadratic_odd
    hprimℂ (hquad.comp _) hoddℂ
  have hpos := signed_bernoulli_odd_pos hprim hquad hodd hε hτ m
  intro hzero
  rw [hzero, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Positive Odd-Integer Critical Value Formula (`j = 2m + 1`, `m ≥ 0`).** For any primitive odd
quadratic character `χℚ : DirichletCharacter ℚ D` with complexification
`χ = χℚ.ringHomComp (algebraMap ℚ ℂ)` and every `m : ℕ`,
`Re L(2m + 1, χ) = (2π) ^ (2m + 1) / (2 · (2m)! · D ^ (2m) · √D) · (|B_{2m+1, χℚ}| / (2m + 1))`
(`\label{thm:hl-odd-critical-bernoulli}`). -/
theorem LFunction_odd_nat_re_eq {D : ℕ} [NeZero D]
    {χℚ : DirichletCharacter ℚ D} (hprim : χℚ.IsPrimitive) (hquad : χℚ.IsQuadratic)
    (hodd : χℚ.Odd) (m : ℕ) :
    (DirichletCharacter.LFunction (χℚ.ringHomComp (algebraMap ℚ ℂ)) (2 * m + 1 : ℕ)).re =
      (2 * Real.pi) ^ (2 * m + 1) /
        (2 * ((2 * m).factorial : ℝ) * (D : ℝ) ^ (2 * m) * Real.sqrt D) *
        (|(χℚ.generalizedBernoulli (2 * m + 1) : ℝ)| / (2 * m + 1 : ℝ)) := by
  set χ : DirichletCharacter ℂ D := χℚ.ringHomComp (algebraMap ℚ ℂ)
  have hprimℂ : χ.IsPrimitive := isPrimitive_ringHomComp_rat_complex χℚ hprim
  have hoddℂ : χ.Odd := odd_ringHomComp_rat_complex χℚ hodd
  obtain ⟨ε, hε, hτ⟩ := exists_int_sign_gaussSum_of_isPrimitive_isQuadratic_odd
    hprimℂ (hquad.comp _) hoddℂ
  rw [LFunction_odd_nat_re_signed hprim hquad hodd hε hτ m]
  have hpos_rat := signed_bernoulli_odd_pos hprim hquad hodd hε hτ m
  have hpos_real : 0 < (ε : ℝ) * (-1 : ℝ) ^ (m + 1) *
      (χℚ.generalizedBernoulli (2 * m + 1) : ℝ) := by
    exact_mod_cast hpos_rat
  have habs_eps : |(ε : ℝ)| = 1 := by
    rcases hε with rfl | rfl
    · simp
    · simp
  have habs_eq : (ε : ℝ) * (-1 : ℝ) ^ (m + 1) * (χℚ.generalizedBernoulli (2 * m + 1) : ℝ) =
      |(χℚ.generalizedBernoulli (2 * m + 1) : ℝ)| := by
    calc
      (ε : ℝ) * (-1 : ℝ) ^ (m + 1) * (χℚ.generalizedBernoulli (2 * m + 1) : ℝ) =
          |(ε : ℝ) * (-1 : ℝ) ^ (m + 1) * (χℚ.generalizedBernoulli (2 * m + 1) : ℝ)| :=
        (abs_of_pos hpos_real).symm
      _ = |(ε : ℝ)| * |(-1 : ℝ) ^ (m + 1)| * |(χℚ.generalizedBernoulli (2 * m + 1) : ℝ)| := by
        rw [abs_mul, abs_mul]
      _ = |(χℚ.generalizedBernoulli (2 * m + 1) : ℝ)| := by
        rw [habs_eps, abs_neg_one_pow, one_mul, one_mul]
  rw [habs_eq]

/-- **Dirichlet Class-Number Critical Value at `s = 1`.** For any primitive odd quadratic character
`χℚ : DirichletCharacter ℚ D` with `χ = χℚ.ringHomComp (algebraMap ℚ ℂ)`,
`Re L(1, χ) = (π / √D) · |B_{1, χℚ}|` and `0 < Re L(1, χ)`
(`\label{thm:hl-odd-critical-bernoulli}`). -/
theorem LFunction_one_re_of_isPrimitive_isQuadratic_odd {D : ℕ} [NeZero D]
    {χℚ : DirichletCharacter ℚ D} (hprim : χℚ.IsPrimitive) (hquad : χℚ.IsQuadratic)
    (hodd : χℚ.Odd) :
    (DirichletCharacter.LFunction (χℚ.ringHomComp (algebraMap ℚ ℂ)) 1).re =
      Real.pi / Real.sqrt D * |((χℚ.generalizedBernoulli 1 : ℚ) : ℝ)| ∧
      0 < (DirichletCharacter.LFunction (χℚ.ringHomComp (algebraMap ℚ ℂ)) 1).re := by
  set χ : DirichletCharacter ℂ D := χℚ.ringHomComp (algebraMap ℚ ℂ)
  have hoddℂ : χ.Odd := odd_ringHomComp_rat_complex χℚ hodd
  have hχ1ℂ : χ ≠ 1 := (odd_ne_one_and_two_lt_level hoddℂ).1
  have hpos := (LFunction_odd_nat_re_pos_and_im_eq_zero (hquad.comp _) hχ1ℂ 0).1
  simp only [mul_zero, zero_add, Nat.cast_one] at hpos
  have h0 := LFunction_odd_nat_re_eq hprim hquad hodd 0
  simp only [mul_zero, zero_add, Nat.cast_one, pow_one, Nat.factorial_zero, pow_zero, mul_one] at h0
  refine ⟨?_, hpos⟩
  rw [h0]
  ring

/-- When the standard Gauss sum of a primitive odd quadratic character satisfies the normalized
Gauss sign `τ(χ) = i √D`, the odd generalized Bernoulli numbers alternate strictly in sign:
`0 < (-1) ^ (m + 1) * B_{2m+1, χℚ}` for every `m : ℕ`, and in particular `B_{1, χℚ} < 0`
(`\label{cor:hl-odd-bernoulli-sign}`). -/
theorem generalizedBernoulli_odd_sign_of_gaussSum_eq_I_mul_sqrt {D : ℕ} [NeZero D]
    {χℚ : DirichletCharacter ℚ D} (hprim : χℚ.IsPrimitive) (hquad : χℚ.IsQuadratic)
    (hodd : χℚ.Odd)
    (hτ : gaussSum (χℚ.ringHomComp (algebraMap ℚ ℂ) : DirichletCharacter ℂ D) ZMod.stdAddChar =
      Complex.I * Real.sqrt D) (m : ℕ) :
    0 < (-1 : ℚ) ^ (m + 1) * χℚ.generalizedBernoulli (2 * m + 1) := by
  have hτ1 : gaussSum (χℚ.ringHomComp (algebraMap ℚ ℂ) : DirichletCharacter ℂ D) ZMod.stdAddChar =
      ((1 : ℤ) : ℂ) * Complex.I * Real.sqrt D := by
    rw [Int.cast_one, one_mul]
    exact hτ
  have h := signed_bernoulli_odd_pos hprim hquad hodd (Or.inl rfl) hτ1 m
  simpa only [Int.cast_one, one_mul] using h

end OddCriticalValues

/-! ### Part 4: Even-integer Riemann zeta values and unified `1 ≤ j` unitary pairing -/
section UnifiedUnitaryPairing

/-- At every positive even integer `2 * m` (`m ≥ 1`), `riemannZeta (2 * m)` is strictly positive
real (`\label{prop:hl-even-zeta-bernoulli}`). -/
theorem riemannZeta_two_mul_nat_re_pos_and_im_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    0 < (riemannZeta (2 * m : ℕ)).re ∧ (riemannZeta (2 * m : ℕ)).im = 0 := by
  have hgt : (1 : ℝ) < ((2 * m : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 < 2 * m)
  have hpos := DirichletCharacter.LFunction_pos_of_one_lt
    (χ := (1 : DirichletCharacter ℂ 1)) MulChar.isQuadratic_one hgt
  rw [DirichletCharacter.LFunction_modOne_eq, Complex.ofReal_natCast] at hpos
  obtain ⟨hre, him⟩ := Complex.pos_iff.mp hpos
  exact ⟨hre, him.symm⟩

private lemma riemannZeta_two_mul_nat_re_signed {m : ℕ} (hm : 1 ≤ m) :
    (riemannZeta (2 * m : ℕ)).re =
      (2 * Real.pi) ^ (2 * m) / (2 * ((2 * m - 1).factorial : ℝ)) *
        ((-1 : ℝ) ^ (m + 1) * (_root_.bernoulli' (2 * m) : ℝ) / (2 * m : ℝ)) := by
  have hm0 : m ≠ 0 := by omega
  have h2m1 : 2 * m ≠ 1 := by omega
  have hz := riemannZeta_two_mul_nat hm0
  rw [bernoulli_eq_bernoulli'_of_ne_one h2m1] at hz
  have hcast : (2 * (m : ℂ)) = ((2 * m : ℕ) : ℂ) := by
    push_cast
    rfl
  rw [hcast] at hz
  have hfac : ((2 * m).factorial : ℂ) = ((2 * m : ℕ) : ℂ) * ((2 * m - 1).factorial : ℂ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : 2 * m ≠ 0)).symm
  have hpow2 : (2 : ℂ) ^ (2 * m) = 2 * (2 : ℂ) ^ (2 * m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
    rw [pow_succ']
  have hz' : riemannZeta (2 * m : ℕ) =
      (((2 * Real.pi) ^ (2 * m) / (2 * ((2 * m - 1).factorial : ℝ)) *
          ((-1 : ℝ) ^ (m + 1) * (_root_.bernoulli' (2 * m) : ℝ) / (2 * m : ℝ)) : ℝ) : ℂ) := by
    rw [hz, hfac]
    have hfac0 : ((2 * m - 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2m0 : ((2 * m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    rw [mul_pow, hpow2]
    field_simp
  have hre := congrArg Complex.re hz'
  rwa [Complex.ofReal_re] at hre

/-- Every positive-index even Bernoulli number `_root_.bernoulli' (2 * m)` (`m ≥ 1`) satisfies
`0 < (-1) ^ (m + 1) * _root_.bernoulli' (2 * m)` and in particular is nonzero
(`\label{prop:hl-even-zeta-bernoulli}`). -/
theorem bernoulli'_two_mul_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    _root_.bernoulli' (2 * m) ≠ 0 := by
  have hpos := (riemannZeta_two_mul_nat_re_pos_and_im_eq_zero hm).1
  rw [riemannZeta_two_mul_nat_re_signed hm] at hpos
  have harch : 0 < (2 * Real.pi) ^ (2 * m) / (2 * ((2 * m - 1).factorial : ℝ)) := by
    positivity
  have hquot := pos_of_mul_pos_right hpos harch.le
  have h2m : (0 : ℝ) < (2 * m : ℝ) := by positivity
  have hnum := (div_pos_iff_of_pos_right h2m).mp hquot
  intro hzero
  rw [hzero, Rat.cast_zero, mul_zero] at hnum
  exact lt_irrefl 0 hnum

/-- **Positive Even-Integer Riemann Zeta Critical Value Formula (`j = 2m`, `m ≥ 1`).** For every
`m ≥ 1`, `Re ζ(2m) = (2π) ^ (2m) / (2 · (2m - 1)!) · (|B_{2m}| / (2m))`
(`\label{prop:hl-even-zeta-bernoulli}`). -/
theorem riemannZeta_two_mul_nat_re_eq {m : ℕ} (hm : 1 ≤ m) :
    (riemannZeta (2 * m : ℕ)).re =
      (2 * Real.pi) ^ (2 * m) / (2 * ((2 * m - 1).factorial : ℝ)) *
        (|(_root_.bernoulli' (2 * m) : ℝ)| / (2 * m : ℝ)) := by
  have hpos := (riemannZeta_two_mul_nat_re_pos_and_im_eq_zero hm).1
  rw [riemannZeta_two_mul_nat_re_signed hm] at hpos ⊢
  have harch : 0 < (2 * Real.pi) ^ (2 * m) / (2 * ((2 * m - 1).factorial : ℝ)) := by
    positivity
  have hquot := pos_of_mul_pos_right hpos harch.le
  have h2m : (0 : ℝ) < (2 * m : ℝ) := by positivity
  have hnum := (div_pos_iff_of_pos_right h2m).mp hquot
  have habs : (-1 : ℝ) ^ (m + 1) * (_root_.bernoulli' (2 * m) : ℝ) =
      |(_root_.bernoulli' (2 * m) : ℝ)| := by
    calc
      (-1 : ℝ) ^ (m + 1) * (_root_.bernoulli' (2 * m) : ℝ) =
          |(-1 : ℝ) ^ (m + 1) * (_root_.bernoulli' (2 * m) : ℝ)| := (abs_of_pos hnum).symm
      _ = |(-1 : ℝ) ^ (m + 1)| * |(_root_.bernoulli' (2 * m) : ℝ)| := abs_mul _ _
      _ = |(_root_.bernoulli' (2 * m) : ℝ)| := by rw [abs_neg_one_pow, one_mul]
  rw [habs]

/-- **Unitary Gross Motive Positive Critical L-Value (`j ≥ 1`).** Given a quadratic character
`χE : DirichletCharacter ℚ D`, `primUnitaryPositiveLVal χE j` is `Re ζ(j)` for even `j` and
`Re L(j, χE)` for odd `j` (`\label{def:hl-prim-unitary-pairing}`). -/
noncomputable def primUnitaryPositiveLVal {D : ℕ} [NeZero D]
    (χE : DirichletCharacter ℚ D) (j : ℕ) : ℝ :=
  if Even j then (riemannZeta (j : ℕ)).re
  else (DirichletCharacter.LFunction (χE.ringHomComp (algebraMap ℚ ℂ)) (j : ℕ)).re

/-- **Unitary Gross Motive Rational Bernoulli–Hurwitz Factor (`j ≥ 1`).** Given
`χE : DirichletCharacter ℚ D`, `primUnitaryBernoulliRatAbs χE j` is `|B_j| / (2j)` for even `j`
and `|B_{j, χE}| / (2j)` for odd `j`, matching `|L(1 - j, χE ^ j)| / 2`
(`\label{def:hl-prim-unitary-pairing}`). -/
noncomputable def primUnitaryBernoulliRatAbs {D : ℕ} [NeZero D]
    (χE : DirichletCharacter ℚ D) (j : ℕ) : ℚ :=
  if Even j then |_root_.bernoulli' j| / (2 * (j : ℚ))
  else |χE.generalizedBernoulli j| / (2 * (j : ℚ))

@[simp] theorem primUnitaryPositiveLVal_of_even {D : ℕ} [NeZero D]
    (χE : DirichletCharacter ℚ D) {j : ℕ} (hj : Even j) :
    primUnitaryPositiveLVal χE j = (riemannZeta (j : ℕ)).re := by
  simp [primUnitaryPositiveLVal, hj]

@[simp] theorem primUnitaryPositiveLVal_of_odd {D : ℕ} [NeZero D]
    (χE : DirichletCharacter ℚ D) {j : ℕ} (hj : Odd j) :
    primUnitaryPositiveLVal χE j =
      (DirichletCharacter.LFunction (χE.ringHomComp (algebraMap ℚ ℂ)) (j : ℕ)).re := by
  simp [primUnitaryPositiveLVal, Nat.not_even_iff_odd.mpr hj]

@[simp] theorem primUnitaryBernoulliRatAbs_of_even {D : ℕ} [NeZero D]
    (χE : DirichletCharacter ℚ D) {j : ℕ} (hj : Even j) :
    primUnitaryBernoulliRatAbs χE j = |_root_.bernoulli' j| / (2 * (j : ℚ)) := by
  simp [primUnitaryBernoulliRatAbs, hj]

@[simp] theorem primUnitaryBernoulliRatAbs_of_odd {D : ℕ} [NeZero D]
    (χE : DirichletCharacter ℚ D) {j : ℕ} (hj : Odd j) :
    primUnitaryBernoulliRatAbs χE j = |χE.generalizedBernoulli j| / (2 * (j : ℚ)) := by
  simp [primUnitaryBernoulliRatAbs, Nat.not_even_iff_odd.mpr hj]

/-- Strict positivity of `primUnitaryPositiveLVal χE j` at every degree `j ≥ 1` for any primitive
odd quadratic character `χE` (`\label{thm:hl-unified-unitary-critical-pairing}`). -/
theorem primUnitaryPositiveLVal_pos {D j : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hquad : χE.IsQuadratic) (hodd : χE.Odd) (hj : 1 ≤ j) :
    0 < primUnitaryPositiveLVal χE j := by
  rcases j.even_or_odd with hje | hjo
  · rw [primUnitaryPositiveLVal_of_even χE hje]
    obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hje
    exact (riemannZeta_two_mul_nat_re_pos_and_im_eq_zero (by omega)).1
  · rw [primUnitaryPositiveLVal_of_odd χE hjo]
    obtain ⟨m, rfl⟩ := hjo
    have hoddℂ := odd_ringHomComp_rat_complex χE hodd
    have hχ1ℂ := (odd_ne_one_and_two_lt_level hoddℂ).1
    exact (LFunction_odd_nat_re_pos_and_im_eq_zero (hquad.comp _) hχ1ℂ m).1

/-- Strict positivity of the rational Bernoulli–Hurwitz factor `primUnitaryBernoulliRatAbs χE j` at
every degree `j ≥ 1` for any primitive odd quadratic character `χE`
(`\label{thm:hl-unified-unitary-critical-pairing}`). -/
theorem primUnitaryBernoulliRatAbs_pos {D j : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hprim : χE.IsPrimitive) (hquad : χE.IsQuadratic)
    (hodd : χE.Odd) (hj : 1 ≤ j) :
    0 < primUnitaryBernoulliRatAbs χE j := by
  have h2j : (0 : ℚ) < 2 * (j : ℚ) := by positivity
  rcases j.even_or_odd with hje | hjo
  · rw [primUnitaryBernoulliRatAbs_of_even χE hje]
    obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hje
    exact div_pos (abs_pos.mpr (bernoulli'_two_mul_ne_zero (m := m) (by omega))) h2j
  · rw [primUnitaryBernoulliRatAbs_of_odd χE hjo]
    obtain ⟨m, rfl⟩ := hjo
    exact div_pos (abs_pos.mpr (generalizedBernoulli_odd_ne_zero hprim hquad hodd m)) h2j

/-- **Unified Unitary Critical-Value Pairing (`1 ≤ j`).** For any primitive odd quadratic character
`χE : DirichletCharacter ℚ D` and every integer `j ≥ 1`, `primUnitaryPositiveLVal χE j` factors into
the explicit archimedean period `(2π)^j / (j - 1)!`, the discriminant root power
`(D ^ (j - 1) √D)⁻¹` in odd degrees, and the positive rational Bernoulli–Hurwitz mass factor
`primUnitaryBernoulliRatAbs χE j` (`\label{thm:hl-unified-unitary-critical-pairing}`). -/
theorem primUnitaryPositiveLVal_eq_archimedean_mul_bernoulliRat {D j : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hprim : χE.IsPrimitive) (hquad : χE.IsQuadratic)
    (hodd : χE.Odd) (hj : 1 ≤ j) :
    primUnitaryPositiveLVal χE j =
      ((2 * Real.pi) ^ j / ((j - 1).factorial : ℝ)) *
        (if Even j then 1 else ((D : ℝ) ^ (j - 1) * Real.sqrt D)⁻¹) *
        (primUnitaryBernoulliRatAbs χE j : ℝ) := by
  rcases j.even_or_odd with hje | hjo
  · rw [primUnitaryPositiveLVal_of_even χE hje, primUnitaryBernoulliRatAbs_of_even χE hje]
    simp only [hje, ↓reduceIte, mul_one]
    obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hje
    have hm : 1 ≤ m := by omega
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac0 : ((2 * m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [riemannZeta_two_mul_nat_re_eq hm]
    push_cast
    field_simp
  · rw [primUnitaryPositiveLVal_of_odd χE hjo, primUnitaryBernoulliRatAbs_of_odd χE hjo]
    have hne_even : ¬ Even j := Nat.not_even_iff_odd.mpr hjo
    simp only [hne_even, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hjo
    have hsub : 2 * m + 1 - 1 = 2 * m := by omega
    have hDpos : 0 < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
    have hsqrt_ne : Real.sqrt D ≠ 0 := Real.sqrt_ne_zero'.mpr hDpos
    have hDpow_ne : (D : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ hDpos.ne'
    have hfac0 : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hodd0 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    rw [hsub, LFunction_odd_nat_re_eq hprim hquad hodd m]
    push_cast
    field_simp

/-- **Finite Motive Product Factorization (`1 ≤ j ≤ n`).** For any rank `n : ℕ` and primitive odd
quadratic character `χE : DirichletCharacter ℚ D`, the product of `primUnitaryPositiveLVal χE j`
over `j ∈ Icc 1 n` equals the product of the archimedean/discriminant periods times the strictly
positive rational product `∏ j ∈ Icc 1 n, primUnitaryBernoulliRatAbs χE j`
(`\label{cor:hl-finite-product-unitary-lvalues}`). -/
theorem prod_Icc_primUnitaryPositiveLVal_eq {D : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hprim : χE.IsPrimitive) (hquad : χE.IsQuadratic)
    (hodd : χE.Odd) (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 n, primUnitaryPositiveLVal χE j) =
      (∏ j ∈ Finset.Icc 1 n,
        ((2 * Real.pi) ^ j / ((j - 1).factorial : ℝ)) *
          (if Even j then 1 else ((D : ℝ) ^ (j - 1) * Real.sqrt D)⁻¹)) *
        ((∏ j ∈ Finset.Icc 1 n, primUnitaryBernoulliRatAbs χE j : ℚ) : ℝ) ∧
      0 < (∏ j ∈ Finset.Icc 1 n, primUnitaryBernoulliRatAbs χE j) := by
  refine ⟨?_, ?_⟩
  · rw [Rat.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    exact primUnitaryPositiveLVal_eq_archimedean_mul_bernoulliRat hprim hquad hodd
      (Finset.mem_Icc.mp hj).1
  · refine Finset.prod_pos fun j hj ↦ ?_
    exact primUnitaryBernoulliRatAbs_pos hprim hquad hodd (Finset.mem_Icc.mp hj).1

end UnifiedUnitaryPairing

/-! ### Part 5: Concrete imaginary-quadratic and Riemann zeta witnesses (`D = 4`, `D = 3`) -/
section ConcreteWitnesses

/-- The primitive odd quadratic Dirichlet character `χ_{-4} : DirichletCharacter ℚ 4` attached to
`ℚ(i)/ℚ` (`\label{def:hl-concrete-quadratic-chars}`). -/
def quadCharModFour : DirichletCharacter ℚ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℚ)

/-- The primitive odd quadratic Dirichlet character `χ_{-3} : DirichletCharacter ℚ 3` attached to
`ℚ(√-3)/ℚ` (`\label{def:hl-concrete-quadratic-chars}`). -/
def quadCharModThree : DirichletCharacter ℚ 3 :=
  (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℚ)

@[scoped simp] theorem quadCharModFour_apply (a : ZMod 4) : quadCharModFour a = (ZMod.χ₄ a : ℚ) :=
  rfl

@[scoped simp] theorem quadCharModThree_apply (a : ZMod 3) :
    quadCharModThree a = (quadraticChar (ZMod 3) a : ℚ) := rfl

/-- Primitivity, quadraticity, and oddness of `quadCharModFour`
(`\label{def:hl-concrete-quadratic-chars}`). -/
theorem isPrimitive_isQuadratic_odd_quadCharModFour :
    quadCharModFour.IsPrimitive ∧ quadCharModFour.IsQuadratic ∧ quadCharModFour.Odd := by
  have hcond : DirichletCharacter.conductor ZMod.χ₄ = 4 :=
    DirichletCharacter.conductor_eq_four_of_apply_one_ne_apply_three ZMod.χ₄ (by decide)
  have hprimℤ : DirichletCharacter.IsPrimitive ZMod.χ₄ :=
    (DirichletCharacter.isPrimitive_def ZMod.χ₄).mpr hcond
  have hprim : quadCharModFour.IsPrimitive :=
    (DirichletCharacter.isPrimitive_ringHomComp_iff ZMod.χ₄ (Int.castRingHom ℚ)
      Int.cast_injective).mpr hprimℤ
  have hquad : quadCharModFour.IsQuadratic := ZMod.isQuadratic_χ₄.comp _
  have hodd : quadCharModFour.Odd := by
    change quadCharModFour (-1) = -1
    rw [quadCharModFour_apply]
    have hval : ZMod.χ₄ (-1) = -1 := by decide
    rw [hval, Int.cast_neg, Int.cast_one]
  exact ⟨hprim, hquad, hodd⟩

private lemma quadraticChar_zmod_three_neg_one :
    quadraticChar (ZMod 3) (-1) = -1 := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hchar : ringChar (ZMod 3) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  rw [quadraticChar_neg_one hchar, ZMod.card]
  decide

private lemma quadraticChar_zmod_three_two :
    quadraticChar (ZMod 3) 2 = -1 := by
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2]
  exact quadraticChar_zmod_three_neg_one

/-- Primitivity, quadraticity, and oddness of `quadCharModThree`
(`\label{def:hl-concrete-quadratic-chars}`). -/
theorem isPrimitive_isQuadratic_odd_quadCharModThree :
    quadCharModThree.IsPrimitive ∧ quadCharModThree.IsQuadratic ∧ quadCharModThree.Odd := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcond_lift := DirichletCharacter.conductor_changeLevel_quadraticChar (R := ℚ) (p := 3)
    (N := 3) (by norm_num) (by decide) (dvd_refl 3)
  rw [DirichletCharacter.changeLevel_self] at hcond_lift
  have hprim : quadCharModThree.IsPrimitive :=
    (DirichletCharacter.isPrimitive_def quadCharModThree).mpr hcond_lift
  have hquad : quadCharModThree.IsQuadratic := (quadraticChar_isQuadratic (ZMod 3)).comp _
  have hodd : quadCharModThree.Odd := by
    change quadCharModThree (-1) = -1
    rw [quadCharModThree_apply, quadraticChar_zmod_three_neg_one, Int.cast_neg, Int.cast_one]
  exact ⟨hprim, hquad, hodd⟩

private lemma bernoulli_three_eval (x : ℚ) :
    (Polynomial.bernoulli 3).eval x = x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x := by
  simp_rw [Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_add,
    Polynomial.eval_monomial]
  rw [Finset.sum_range_zero, Polynomial.eval_zero, zero_add, _root_.bernoulli_one]
  rw [bernoulli_eq_bernoulli'_of_ne_one zero_ne_one, bernoulli'_zero,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 3 ≠ 1), bernoulli'_three]
  norm_num [Nat.choose]
  ring

private lemma sum_zmod_mul_val_eq_sum_range {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℚ N) (g : ℕ → ℚ) :
    (∑ a : ZMod N, χ a * g a.val) = ∑ i ∈ Finset.range N, χ (i : ZMod N) * g i := by
  have hcongr : (∑ a : ZMod N, χ a * g a.val) =
      ∑ a : ZMod N, χ (a.val : ZMod N) * g a.val := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ZMod.natCast_zmod_val]
  rw [hcongr, ZMod.sum_val_eq_sum_range (fun i ↦ χ (i : ZMod N) * g i)]

/-- Exact generalized Bernoulli numbers `B_{1, χ_{-4}} = -1 / 2` and `B_{3, χ_{-4}} = 3 / 2`
(`\label{prop:hl-concrete-critical-witnesses}`). -/
theorem generalizedBernoulli_quadCharModFour_one_and_three :
    quadCharModFour.generalizedBernoulli 1 = -1 / 2 ∧
      quadCharModFour.generalizedBernoulli 3 = 3 / 2 := by
  obtain ⟨_, _, hodd⟩ := isPrimitive_isQuadratic_odd_quadCharModFour
  have hne1 : quadCharModFour ≠ 1 := (odd_ne_one_and_two_lt_level hodd).1
  have h0 : ZMod.χ₄ 0 = 0 := by decide
  have h1 : ZMod.χ₄ 1 = 1 := by decide
  have h2 : ZMod.χ₄ 2 = 0 := by decide
  have h3 : ZMod.χ₄ 3 = -1 := by decide
  refine ⟨?_, ?_⟩
  · rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one hne1]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [sum_zmod_mul_val_eq_sum_range quadCharModFour (fun i ↦ (i : ℚ) / ((4 : ℕ) : ℚ))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, quadCharModFour_apply,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, h0, h1, h2, h3]
    norm_num
  · rw [quadCharModFour.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval (by decide : 2 ≤ 3)]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [sum_zmod_mul_val_eq_sum_range quadCharModFour
      (fun i ↦ (Polynomial.bernoulli 3).eval ((i : ℚ) / ((4 : ℕ) : ℚ)))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_three_eval,
      quadCharModFour_apply, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, h0, h1, h2, h3]
    norm_num

/-- Exact generalized Bernoulli numbers `B_{1, χ_{-3}} = -1 / 3` and `B_{3, χ_{-3}} = 2 / 3`
(`\label{prop:hl-concrete-critical-witnesses}`). -/
theorem generalizedBernoulli_quadCharModThree_one_and_three :
    quadCharModThree.generalizedBernoulli 1 = -1 / 3 ∧
      quadCharModThree.generalizedBernoulli 3 = 2 / 3 := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨_, _, hodd⟩ := isPrimitive_isQuadratic_odd_quadCharModThree
  have hne1 : quadCharModThree ≠ 1 := (odd_ne_one_and_two_lt_level hodd).1
  have h0 : quadraticChar (ZMod 3) 0 = 0 := quadraticChar_zero
  have h1 : quadraticChar (ZMod 3) 1 = 1 := map_one _
  have h2 : quadraticChar (ZMod 3) 2 = -1 := quadraticChar_zmod_three_two
  refine ⟨?_, ?_⟩
  · rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one hne1]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [sum_zmod_mul_val_eq_sum_range quadCharModThree (fun i ↦ (i : ℚ) / ((3 : ℕ) : ℚ))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, quadCharModThree_apply,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, h0, h1, h2]
    norm_num
  · rw [quadCharModThree.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval (by decide : 2 ≤ 3)]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [sum_zmod_mul_val_eq_sum_range quadCharModThree
      (fun i ↦ (Polynomial.bernoulli 3).eval ((i : ℚ) / ((3 : ℕ) : ℚ)))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_three_eval,
      quadCharModThree_apply, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, h0, h1, h2]
    norm_num

private lemma complex_LFunction_odd_eq_ofReal {D : ℕ} [NeZero D]
    {χℚ : DirichletCharacter ℚ D} (hquad : χℚ.IsQuadratic) (hodd : χℚ.Odd) (m : ℕ) {r : ℝ}
    (hre : (DirichletCharacter.LFunction (χℚ.ringHomComp (algebraMap ℚ ℂ)) (2 * m + 1 : ℕ)).re =
      r) :
    DirichletCharacter.LFunction (χℚ.ringHomComp (algebraMap ℚ ℂ)) (2 * m + 1 : ℕ) = (r : ℂ) := by
  have hoddℂ := odd_ringHomComp_rat_complex χℚ hodd
  have hχ1ℂ := (odd_ne_one_and_two_lt_level hoddℂ).1
  have him := (LFunction_odd_nat_re_pos_and_im_eq_zero (hquad.comp _) hχ1ℂ m).2
  exact Complex.ext (hre.trans (Complex.ofReal_re r).symm) (him.trans (Complex.ofReal_im r).symm)

private lemma sqrt_four_nat : Real.sqrt (4 : ℕ) = 2 := by
  rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Leibniz critical value `L(1, χ_{-4}) = π / 4`
(`\label{prop:hl-concrete-critical-witnesses}`). -/
theorem LFunction_quadCharModFour_one :
    DirichletCharacter.LFunction (quadCharModFour.ringHomComp (algebraMap ℚ ℂ)) 1 =
      (Real.pi : ℂ) / 4 := by
  obtain ⟨hprim, hquad, hodd⟩ := isPrimitive_isQuadratic_odd_quadCharModFour
  have hre := (LFunction_one_re_of_isPrimitive_isQuadratic_odd hprim hquad hodd).1
  rw [generalizedBernoulli_quadCharModFour_one_and_three.1, sqrt_four_nat] at hre
  have h1 := complex_LFunction_odd_eq_ofReal hquad hodd 0 (r := Real.pi / 4) (by
    simp only [mul_zero, zero_add, Nat.cast_one]
    rw [hre]
    norm_num
    ring)
  simpa only [mul_zero, zero_add, Nat.cast_one, Complex.ofReal_div, Complex.ofReal_ofNat] using h1

/-- Weight-three critical value `L(3, χ_{-4}) = π ^ 3 / 32`
(`\label{prop:hl-concrete-critical-witnesses}`). -/
theorem LFunction_quadCharModFour_three :
    DirichletCharacter.LFunction (quadCharModFour.ringHomComp (algebraMap ℚ ℂ)) 3 =
      (Real.pi : ℂ) ^ 3 / 32 := by
  obtain ⟨hprim, hquad, hodd⟩ := isPrimitive_isQuadratic_odd_quadCharModFour
  have hre := LFunction_odd_nat_re_eq hprim hquad hodd 1
  rw [generalizedBernoulli_quadCharModFour_one_and_three.2, sqrt_four_nat] at hre
  have h3 := complex_LFunction_odd_eq_ofReal hquad hodd 1 (r := Real.pi ^ 3 / 32) (by
    rw [hre]
    norm_num [Nat.factorial]
    ring)
  have harg : ((2 * 1 + 1 : ℕ) : ℂ) = 3 := by norm_num
  rw [harg] at h3
  rw [h3]
  push_cast
  rfl

/-- Weight-one Eisenstein critical value `L(1, χ_{-3}) = π / (3 √3)`
(`\label{prop:hl-concrete-critical-witnesses}`). -/
theorem LFunction_quadCharModThree_one :
    DirichletCharacter.LFunction (quadCharModThree.ringHomComp (algebraMap ℚ ℂ)) 1 =
      (Real.pi : ℂ) / (3 * Real.sqrt 3) := by
  obtain ⟨hprim, hquad, hodd⟩ := isPrimitive_isQuadratic_odd_quadCharModThree
  have hre := (LFunction_one_re_of_isPrimitive_isQuadratic_odd hprim hquad hodd).1
  rw [generalizedBernoulli_quadCharModThree_one_and_three.1] at hre
  have h1 := complex_LFunction_odd_eq_ofReal hquad hodd 0 (r := Real.pi / (3 * Real.sqrt 3)) (by
    simp only [mul_zero, zero_add, Nat.cast_one]
    rw [hre]
    norm_num
    ring)
  simp only [mul_zero, zero_add, Nat.cast_one] at h1
  rw [h1]
  push_cast
  rfl

/-- Weight-three Eisenstein critical value `L(3, χ_{-3}) = 4 π ^ 3 / (81 √3)`
(`\label{prop:hl-concrete-critical-witnesses}`). -/
theorem LFunction_quadCharModThree_three :
    DirichletCharacter.LFunction (quadCharModThree.ringHomComp (algebraMap ℚ ℂ)) 3 =
      4 * (Real.pi : ℂ) ^ 3 / (81 * Real.sqrt 3) := by
  obtain ⟨hprim, hquad, hodd⟩ := isPrimitive_isQuadratic_odd_quadCharModThree
  have hre := LFunction_odd_nat_re_eq hprim hquad hodd 1
  rw [generalizedBernoulli_quadCharModThree_one_and_three.2] at hre
  have h3 := complex_LFunction_odd_eq_ofReal hquad hodd 1
    (r := 4 * Real.pi ^ 3 / (81 * Real.sqrt 3)) (by
      rw [hre]
      norm_num [Nat.factorial]
      ring)
  have harg : ((2 * 1 + 1 : ℕ) : ℂ) = 3 := by norm_num
  rw [harg] at h3
  rw [h3]
  push_cast
  rfl

/-- Real-part Euler value `Re ζ(2) = π ^ 2 / 6`
(`\label{prop:hl-concrete-critical-witnesses}`). -/
theorem riemannZeta_two_re : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
  have h : riemannZeta 2 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
    rw [riemannZeta_two]
    push_cast
    rfl
  rw [h, Complex.ofReal_re]

/-- Real-part Euler value `Re ζ(4) = π ^ 4 / 90`
(`\label{prop:hl-concrete-critical-witnesses}`). -/
theorem riemannZeta_four_re : (riemannZeta 4).re = Real.pi ^ 4 / 90 := by
  have h : riemannZeta 4 = ((Real.pi ^ 4 / 90 : ℝ) : ℂ) := by
    rw [riemannZeta_four]
    push_cast
    rfl
  rw [h, Complex.ofReal_re]

end ConcreteWitnesses

/-! ### Part 6: Parity and primitivity sharpness -/
section Sharpness

/-- **Parity Sharpness (Real Quadratic Gamma-Pole Asymmetry).** For any even primitive quadratic
Dirichlet character `χF : DirichletCharacter ℚ D` of conductor `D > 1` and every `m : ℕ`:
`B_{2m+1, χF} = 0` and `L(1 - (2m + 1), χF) = 0`, even though `Re L(2m + 1, χF) > 0` and the
completed value `Λ(1 - (2m + 1), χF) ≠ 0` is nonzero because the archimedean Gamma factor
`gammaFactor χF (1 - (2m + 1))` vanishes (`\label{thm:hl-even-quadratic-sharpness}`). -/
theorem even_quadratic_odd_bernoulli_and_neg_LFunction_eq_zero {D : ℕ} [NeZero D]
    {χF : DirichletCharacter ℚ D} (hD : 1 < D) (hprim : χF.IsPrimitive)
    (hquad : χF.IsQuadratic) (heven : χF.Even) (m : ℕ) :
    χF.generalizedBernoulli (2 * m + 1) = 0 ∧
      DirichletCharacter.LFunction (χF.ringHomComp (algebraMap ℚ ℂ))
        (1 - (2 * (m : ℂ) + 1)) = 0 ∧
      DirichletCharacter.gammaFactor (χF.ringHomComp (algebraMap ℚ ℂ))
        (1 - (2 * (m : ℂ) + 1)) = 0 ∧
      DirichletCharacter.completedLFunction (χF.ringHomComp (algebraMap ℚ ℂ))
        (1 - (2 * (m : ℂ) + 1)) ≠ 0 ∧
      0 < (DirichletCharacter.LFunction (χF.ringHomComp (algebraMap ℚ ℂ))
        (2 * m + 1 : ℕ)).re := by
  set χ : DirichletCharacter ℂ D := χF.ringHomComp (algebraMap ℚ ℂ)
  have hD1 : D ≠ 1 := by omega
  have heven_val : χF (-1) = 1 := heven
  have hB0 : χF.generalizedBernoulli (2 * m + 1) = 0 := by
    apply DirichletCharacter.generalizedBernoulli_eq_zero_of_apply_neg_one_eq_neg (Or.inr hD1)
    rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_neg]
    exact heven_val
  have hprimℂ : χ.IsPrimitive := isPrimitive_ringHomComp_rat_complex χF hprim
  have hquadℂ : χ.IsQuadratic := hquad.comp _
  have hevenℂ : χ.Even := even_ringHomComp_rat_complex χF heven
  have hχ1ℂ : χ ≠ 1 := fun h1 ↦ hD1 (hprimℂ.eq_one_iff.mp h1)
  have hcast : (2 * (m : ℂ) + 1) = ((2 * m + 1 : ℕ) : ℂ) := by
    push_cast
    rfl
  have hLneg : χ.LFunction (1 - (2 * (m : ℂ) + 1)) = 0 := by
    rw [hcast, LFunction_one_sub_nat_eq_generalizedBernoulli hprimℂ (by omega : 1 ≤ 2 * m + 1),
      generalizedBernoulli_ringHomComp_rat_complex χF (2 * m + 1), hB0, Rat.cast_zero,
      neg_zero, zero_div]
  have hΓ0 : χ.gammaFactor (1 - (2 * (m : ℂ) + 1)) = 0 := by
    rw [DirichletCharacter.gammaFactor_eq_zero_iff_of_even hevenℂ]
    refine ⟨m, ?_⟩
    ring
  have hpos_re := (LFunction_odd_nat_re_pos_and_im_eq_zero hquadℂ hχ1ℂ m).1
  have hcomp_ne : χ.completedLFunction (1 - (2 * (m : ℂ) + 1)) ≠ 0 := by
    rw [hcast, hprimℂ.completedLFunction_one_sub, hquadℂ.inv]
    have hpow_ne : (D : ℂ) ^ (((2 * m + 1 : ℕ) : ℂ) - 1 / 2) ≠ 0 := by
      rw [Complex.cpow_ne_zero_iff]
      exact Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne D))
    have hroot_ne : χ.rootNumber ≠ 0 := by
      rcases rootNumber_eq_one_or_neg_one_of_isPrimitive_isQuadratic hprimℂ hquadℂ with hr | hr
      · rw [hr]
        exact one_ne_zero
      · rw [hr]
        exact neg_ne_zero.mpr one_ne_zero
    have hLpos_ne : χ.LFunction (2 * m + 1 : ℕ) ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hpos_re
      exact lt_irrefl 0 hpos_re
    have hdiv := χ.LFunction_eq_completed_div_gammaFactor (2 * m + 1 : ℕ) (Or.inr hD1)
    have hcomp_pos_ne : χ.completedLFunction (2 * m + 1 : ℕ) ≠ 0 := by
      intro hc0
      rw [hc0, zero_div] at hdiv
      exact hLpos_ne hdiv
    exact mul_ne_zero (mul_ne_zero hpow_ne hroot_ne) hcomp_pos_ne
  exact ⟨hB0, hLneg, hΓ0, hcomp_ne, hpos_re⟩

/-- The primitive even quadratic character `χ_8 : DirichletCharacter ℚ 8` attached to `ℚ(√2)/ℚ`,
providing a concrete witness to `even_quadratic_odd_bernoulli_and_neg_LFunction_eq_zero`
(`\label{thm:hl-even-quadratic-sharpness}`). -/
def quadCharModEight : DirichletCharacter ℚ 8 :=
  ZMod.χ₈.ringHomComp (Int.castRingHom ℚ)

@[scoped simp] theorem quadCharModEight_apply (a : ZMod 8) : quadCharModEight a = (ZMod.χ₈ a : ℚ) :=
  rfl

/-- `quadCharModEight` is primitive, quadratic, and even at modulus `8 > 1`
(`\label{thm:hl-even-quadratic-sharpness}`). -/
theorem isPrimitive_isQuadratic_even_quadCharModEight :
    quadCharModEight.IsPrimitive ∧ quadCharModEight.IsQuadratic ∧ quadCharModEight.Even := by
  have hcond : DirichletCharacter.conductor ZMod.χ₈ = 8 :=
    DirichletCharacter.conductor_eq_eight_of_apply_one_ne_apply_five ZMod.χ₈ (by decide)
  have hprimℤ : DirichletCharacter.IsPrimitive ZMod.χ₈ :=
    (DirichletCharacter.isPrimitive_def ZMod.χ₈).mpr hcond
  have hprim : quadCharModEight.IsPrimitive :=
    (DirichletCharacter.isPrimitive_ringHomComp_iff ZMod.χ₈ (Int.castRingHom ℚ)
      Int.cast_injective).mpr hprimℤ
  have hquad : quadCharModEight.IsQuadratic := ZMod.isQuadratic_χ₈.comp _
  have heven : quadCharModEight.Even := by
    change quadCharModEight (-1) = 1
    rw [quadCharModEight_apply]
    have hval : ZMod.χ₈ (-1) = 1 := by decide
    rw [hval, Int.cast_one]
  exact ⟨hprim, hquad, heven⟩

/-- The imprimitive odd quadratic Dirichlet character modulo `20` induced by `χ_{-4}`, where the
split prime `5 ≡ 1 (mod 4)` kills the Euler factor at `s = 0`
(`\label{prop:hl-imprimitive-odd-sharpness}`). -/
noncomputable def imprimQuadCharModTwenty : DirichletCharacter ℚ 20 :=
  DirichletCharacter.changeLevel (by decide : 4 ∣ 20) quadCharModFour

private lemma imprimQuadCharModTwenty_natCast_of_coprime {n : ℕ} (hn : n.Coprime 20) :
    imprimQuadCharModTwenty (n : ZMod 20) = quadCharModFour (n : ZMod 4) :=
  DirichletCharacter.changeLevel_natCast_of_coprime _ _ hn

private lemma primeFactors_twenty : (20 : ℕ).primeFactors = ({2, 5} : Finset ℕ) := by
  have h20 : (20 : ℕ) = 2 ^ 2 * 5 := by norm_num
  rw [h20, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_pow_succ, Nat.Prime.primeFactors Nat.prime_two,
    Nat.Prime.primeFactors (by decide : Nat.Prime 5)]
  rfl

private lemma imprimQuadCharModTwenty_eval_nat (i : ℕ) :
    imprimQuadCharModTwenty (i : ZMod 20) =
      if i.Coprime 20 then (ZMod.χ₄ i : ℚ) else 0 := by
  split_ifs with hc
  · rw [imprimQuadCharModTwenty_natCast_of_coprime hc, quadCharModFour_apply]
  · refine MulChar.map_nonunit _ ?_
    rwa [ZMod.isUnit_iff_coprime]

/-- **Primitivity Sharpness (Imprimitive Split-Prime Vanishing).** The character
`imprimQuadCharModTwenty` modulo `20` is odd and quadratic with `Re L(1, ψ) = π / 5 > 0`, yet it is
not primitive and satisfies `B_{1, ψ} = 0` and `L(0, ψ) = 0`, showing that `IsPrimitive` cannot be
omitted from `generalizedBernoulli_odd_ne_zero` (`\label{prop:hl-imprimitive-odd-sharpness}`). -/
theorem imprimQuadCharModTwenty_sharpness :
    imprimQuadCharModTwenty.IsQuadratic ∧
      imprimQuadCharModTwenty.Odd ∧
      ¬ imprimQuadCharModTwenty.IsPrimitive ∧
      imprimQuadCharModTwenty.generalizedBernoulli 1 = 0 ∧
      DirichletCharacter.LFunction (imprimQuadCharModTwenty.ringHomComp (algebraMap ℚ ℂ)) 0 = 0 ∧
      (DirichletCharacter.LFunction
        (imprimQuadCharModTwenty.ringHomComp (algebraMap ℚ ℂ)) 1).re = Real.pi / 5 := by
  obtain ⟨hprim4, hquad4, hodd4⟩ := isPrimitive_isQuadratic_odd_quadCharModFour
  have hdvd : 4 ∣ 20 := by decide
  have hquad20 : imprimQuadCharModTwenty.IsQuadratic := hquad4.changeLevel hdvd
  have hodd20 : imprimQuadCharModTwenty.Odd := by
    change imprimQuadCharModTwenty (-1) = -1
    rw [imprimQuadCharModTwenty, DirichletCharacter.changeLevel_apply_neg_one hdvd]
    exact hodd4
  have hnot_prim : ¬ imprimQuadCharModTwenty.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, imprimQuadCharModTwenty,
      DirichletCharacter.conductor_changeLevel, (DirichletCharacter.isPrimitive_def _).mp hprim4]
    decide
  have hne1 : imprimQuadCharModTwenty ≠ 1 := (odd_ne_one_and_two_lt_level hodd20).1
  have hB0 : imprimQuadCharModTwenty.generalizedBernoulli 1 = 0 := by
    have hmul := DirichletCharacter.natCast_mul_generalizedBernoulli_one_of_ne_one hne1
    rw [sum_zmod_mul_val_eq_sum_range imprimQuadCharModTwenty (fun i ↦ (i : ℚ))] at hmul
    simp_rw [imprimQuadCharModTwenty_eval_nat] at hmul
    have hsum_int :
        (∑ i ∈ Finset.range 20, (if i.Coprime 20 then ZMod.χ₄ i else 0) * (i : ℤ)) = 0 := by
      decide
    have hsum_rat :
        (∑ i ∈ Finset.range 20,
          (if i.Coprime 20 then (ZMod.χ₄ i : ℚ) else 0) * (i : ℚ)) = 0 := by
      have hc := congrArg (Int.cast : ℤ → ℚ) hsum_int
      rw [Int.cast_sum, Int.cast_zero] at hc
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hc
      split_ifs
      · rw [Int.cast_mul, Int.cast_natCast]
      · simp
    rw [hsum_rat] at hmul
    have h20 : (20 : ℚ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp hmul).resolve_left h20
  set χ4ℂ : DirichletCharacter ℂ 4 := quadCharModFour.ringHomComp (algebraMap ℚ ℂ)
  set ψ20ℂ : DirichletCharacter ℂ 20 := imprimQuadCharModTwenty.ringHomComp (algebraMap ℚ ℂ)
  have hψ_eq : ψ20ℂ = DirichletCharacter.changeLevel hdvd χ4ℂ := by
    apply MulChar.ext
    intro u
    rw [MulChar.ringHomComp_apply, imprimQuadCharModTwenty,
      DirichletCharacter.changeLevel_eq_cast_of_dvd,
      DirichletCharacter.changeLevel_eq_cast_of_dvd, MulChar.ringHomComp_apply]
  have hχ4_ne1 : χ4ℂ ≠ 1 := (odd_ne_one_and_two_lt_level
    (odd_ringHomComp_rat_complex quadCharModFour hodd4)).1
  have hχ4_2 : χ4ℂ (2 : ℕ) = 0 := by
    change (algebraMap ℚ ℂ) (quadCharModFour 2) = 0
    rw [quadCharModFour_apply]
    have h : ZMod.χ₄ 2 = 0 := by decide
    rw [h, Int.cast_zero, map_zero]
  have hχ4_5 : χ4ℂ (5 : ℕ) = 1 := by
    change (algebraMap ℚ ℂ) (quadCharModFour 5) = 1
    rw [quadCharModFour_apply]
    have h : ZMod.χ₄ 5 = 1 := by decide
    rw [h, Int.cast_one, map_one]
  have hL0 : ψ20ℂ.LFunction 0 = 0 := by
    rw [hψ_eq, DirichletCharacter.LFunction_changeLevel hdvd χ4ℂ (Or.inl hχ4_ne1),
      primeFactors_twenty, Finset.prod_pair (by decide : (2 : ℕ) ≠ 5), hχ4_5]
    simp
  have hL1 : (ψ20ℂ.LFunction 1).re = Real.pi / 5 := by
    rw [hψ_eq, DirichletCharacter.LFunction_changeLevel hdvd χ4ℂ (Or.inl hχ4_ne1),
      primeFactors_twenty, Finset.prod_pair (by decide : (2 : ℕ) ≠ 5), hχ4_2, hχ4_5,
      LFunction_quadCharModFour_one]
    have h5 : ((5 : ℕ) : ℂ) ^ (-(1 : ℂ)) = ((5 : ℕ) : ℂ)⁻¹ := Complex.cpow_neg_one _
    have heq :
        (Real.pi : ℂ) / 4 *
            ((1 - 0 * ((2 : ℕ) : ℂ) ^ (-(1 : ℂ))) * (1 - 1 * ((5 : ℕ) : ℂ) ^ (-(1 : ℂ)))) =
          ((Real.pi / 5 : ℝ) : ℂ) := by
      rw [h5]
      push_cast
      ring
    rw [heq, Complex.ofReal_re]
  exact ⟨hquad20, hodd20, hnot_prim, hB0, hL0, hL1⟩

end Sharpness

end NumberTheory.HermitianLattices
