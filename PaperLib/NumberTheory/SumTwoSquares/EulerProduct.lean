module

public import Mathlib.NumberTheory.SumTwoSquares
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Cotangent

import TauCeti.NumberTheory.DirichletCharacter.Basic

/-!
# Sums of Two Squares: Euler Product and Landau–Ramanujan Constant

This module develops the Dirichlet series infrastructure for the indicator function of positive
sums of two squares, the nonprincipal quadratic character modulo $4$, the Landau–Ramanujan
constant, and the holomorphic Euler cofactor relating the squared $L$-series to
$\zeta(s) L(s, \chi_4)$:

1. **Sums-of-two-squares indicator and multiplicativity**: defines `SumTwoSquares.sumTwoSquaresSet`,
   `SumTwoSquares.posSumTwoSquaresSet`, `SumTwoSquares.sumTwoSquaresInd`, and the bundled
   multiplicative arithmetic function `SumTwoSquares.sumTwoSquaresArith`, deriving the prime-power
   evaluation and absolute convergence of `LSeries SumTwoSquares.sumTwoSquaresInd s` on
   $\mathrm{Re}(s) > 1$ from Fermat's two-square characterization (`Nat.eq_sq_add_sq_iff`).
2. **Character modulo $4$ and $L(1, \chi_4) = \pi / 4$**: defines `SumTwoSquares.chi4`,
   establishes its oddness, nontriviality, primitivity, conductor $4$, and prime values, and
   computes `SumTwoSquares.chi4_LFunction_one_eq : chi4.LFunction 1 = π / 4` via the cotangent
   formula `DirichletCharacter.two_mul_LFunction_one_eq_sum_mul_cot`.
3. **Landau–Ramanujan constant**: defines `SumTwoSquares.landauRamanujanConst`, proves positivity
   and its infinite product expansion over primes $p \equiv 3 \pmod 4$.
4. **Euler cofactor and squared Euler product**: defines `SumTwoSquares.eulerCofactor`, proves
   its evaluation `2 * landauRamanujanConst` at $s = 1$, holomorphy on $\mathrm{Re}(s) > 1/2$,
   uniform boundedness on half-planes $\mathrm{Re}(s) \ge \sigma_0 > 1/2$, nonvanishing, real
   positivity, and the Euler product identity
   `(LSeries sumTwoSquaresInd s) ^ 2 = (eulerCofactor s) ^ 2 * riemannZeta s * chi4.LFunction s`
   for $\mathrm{Re}(s) > 1$.

## Main declarations

- `SumTwoSquares.sumTwoSquaresSet`, `SumTwoSquares.posSumTwoSquaresSet`,
  `SumTwoSquares.sumTwoSquaresInd`, `SumTwoSquares.sumTwoSquaresArith`: indicator of positive sums
  of two squares and its multiplicative `ArithmeticFunction ℂ` witness.
- `SumTwoSquares.chi4`, `SumTwoSquares.chi4_LFunction_one_eq`: the primitive odd Dirichlet
  character modulo $4$ and its special value $L(1, \chi_4) = \pi / 4$.
- `SumTwoSquares.landauRamanujanConst`, `SumTwoSquares.landauRamanujanConst_pos`,
  `SumTwoSquares.landauRamanujanConst_eq_tprod`: the Landau–Ramanujan constant $K > 0$ and its
  Euler product representation.
- `SumTwoSquares.eulerCofactor`, `SumTwoSquares.differentiableOn_eulerCofactor`,
  `SumTwoSquares.LSeries_sumTwoSquaresInd_sq`: the holomorphic Euler cofactor on
  $\mathrm{Re}(s) > 1/2$ and the squared Euler product identity for $\mathrm{Re}(s) > 1$.
-/

@[expose] public section

open Complex Filter Topology
open scoped LSeries.notation

namespace SumTwoSquares

/-! ### Sums of two squares indicator and multiplicativity -/

/-- The set of natural numbers representable as a sum of two squares `x ^ 2 + y ^ 2`. -/
def sumTwoSquaresSet : Set ℕ :=
  {n : ℕ | ∃ x y : ℕ, n = x ^ 2 + y ^ 2}

theorem sumTwoSquaresSet_def :
    sumTwoSquaresSet = {n : ℕ | ∃ x y : ℕ, n = x ^ 2 + y ^ 2} := rfl

@[simp, grind =]
theorem mem_sumTwoSquaresSet {n : ℕ} :
    n ∈ sumTwoSquaresSet ↔ ∃ x y : ℕ, n = x ^ 2 + y ^ 2 := Iff.rfl

/-- Decidability of membership in `sumTwoSquaresSet`, via Mathlib's two-square criterion. -/
instance instDecidablePredMemSumTwoSquaresSet : DecidablePred (· ∈ sumTwoSquaresSet) :=
  fun _ ↦ decidable_of_iff' _ mem_sumTwoSquaresSet

/-- The set of positive natural numbers representable as a sum of two squares. -/
def posSumTwoSquaresSet : Set ℕ :=
  {n : ℕ | 0 < n ∧ n ∈ sumTwoSquaresSet}

theorem posSumTwoSquaresSet_def :
    posSumTwoSquaresSet = {n : ℕ | 0 < n ∧ n ∈ sumTwoSquaresSet} := rfl

theorem mem_posSumTwoSquaresSet_iff_mem {n : ℕ} :
    n ∈ posSumTwoSquaresSet ↔ 0 < n ∧ n ∈ sumTwoSquaresSet := Iff.rfl

@[simp, grind =]
theorem mem_posSumTwoSquaresSet {n : ℕ} :
    n ∈ posSumTwoSquaresSet ↔ 0 < n ∧ ∃ x y : ℕ, n = x ^ 2 + y ^ 2 := Iff.rfl

/-- Decidability of membership in `posSumTwoSquaresSet`. -/
instance instDecidablePredMemPosSumTwoSquaresSet : DecidablePred (· ∈ posSumTwoSquaresSet) :=
  fun _ ↦ decidable_of_iff' _ mem_posSumTwoSquaresSet_iff_mem

/-- Characterization of sums of two squares in terms of `Nat.factorization` at primes
`p ≡ 3 (mod 4)`. -/
theorem mem_sumTwoSquaresSet_iff_factorization {n : ℕ} :
    n ∈ sumTwoSquaresSet ↔ ∀ p : ℕ, p.Prime → p % 4 = 3 → Even (n.factorization p) := by
  rw [mem_sumTwoSquaresSet, Nat.eq_sq_add_sq_iff]
  constructor
  · intro h p hp hp3
    by_cases hpn : p ∈ n.primeFactors
    · rw [Nat.factorization_def n hp, ← Nat.padicValNat_def]
      exact h p hpn hp3
    · rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hndvd : ¬ p ∣ n := fun hd ↦ hpn (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩)
        simp [Nat.factorization_eq_zero_of_not_dvd hndvd]
  · intro h p hp hp3
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [Nat.padicValNat_def, ← Nat.factorization_def n hpr]
    exact h p hpr hp3

/-- Fermat's two-square characterization for positive integers in terms of `Nat.factorization`. -/
theorem mem_posSumTwoSquaresSet_iff {n : ℕ} (hn : 0 < n) :
    n ∈ posSumTwoSquaresSet ↔ ∀ p : ℕ, p.Prime → p % 4 = 3 → Even (n.factorization p) := by
  rw [mem_posSumTwoSquaresSet_iff_mem, and_iff_right hn, mem_sumTwoSquaresSet_iff_factorization]

/-- Fermat's two-square characterization for positive integers in terms of `padicValNat`. -/
theorem mem_posSumTwoSquaresSet_iff_padicValNat {n : ℕ} (hn : 0 < n) :
    n ∈ posSumTwoSquaresSet ↔ ∀ p : ℕ, p.Prime → p % 4 = 3 → Even (padicValNat p n) := by
  rw [mem_posSumTwoSquaresSet_iff hn]
  refine forall₃_congr fun p hp _ ↦ ?_
  rw [Nat.padicValNat_def, ← Nat.factorization_def n hp]

/-- The indicator function `sumTwoSquaresInd : ℕ → ℂ` of positive integers that are sums of two
squares, equal to `1` on `posSumTwoSquaresSet` and `0` otherwise. -/
def sumTwoSquaresInd (n : ℕ) : ℂ :=
  if 0 < n ∧ n ∈ sumTwoSquaresSet then 1 else 0

theorem sumTwoSquaresInd_def (n : ℕ) :
    sumTwoSquaresInd n = if 0 < n ∧ n ∈ sumTwoSquaresSet then 1 else 0 := rfl

@[simp, grind =]
theorem sumTwoSquaresInd_zero : sumTwoSquaresInd 0 = 0 := by
  simp [sumTwoSquaresInd_def]

@[simp, grind =]
theorem sumTwoSquaresInd_one : sumTwoSquaresInd 1 = 1 := by
  simp only [sumTwoSquaresInd_def, one_pos, mem_sumTwoSquaresSet, true_and, ite_eq_left_iff,
    not_exists, not_forall, zero_ne_one, imp_false, not_not]
  exact ⟨0, 1, by norm_num⟩

theorem sumTwoSquaresInd_eq_one_iff {n : ℕ} :
    sumTwoSquaresInd n = 1 ↔ 0 < n ∧ n ∈ sumTwoSquaresSet := by
  rw [sumTwoSquaresInd_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

theorem sumTwoSquaresInd_eq_zero_iff {n : ℕ} :
    sumTwoSquaresInd n = 0 ↔ n = 0 ∨ n ∉ sumTwoSquaresSet := by
  rw [sumTwoSquaresInd_def]
  split_ifs with h
  · refine iff_of_false one_ne_zero ?_
    rintro (rfl | hnot)
    · exact Nat.lt_irrefl 0 h.1
    · exact hnot h.2
  · refine iff_of_true rfl ?_
    by_cases hn : n = 0
    · exact Or.inl hn
    · exact Or.inr fun hm ↦ h ⟨Nat.pos_of_ne_zero hn, hm⟩

/-- The indicator `sumTwoSquaresInd` has complex norm at most `1`. -/
theorem norm_sumTwoSquaresInd_le_one (n : ℕ) : ‖sumTwoSquaresInd n‖ ≤ 1 := by
  rw [sumTwoSquaresInd_def]
  split_ifs <;> simp

/-- The real part of `sumTwoSquaresInd n` is nonnegative. -/
theorem sumTwoSquaresInd_nonneg (n : ℕ) : 0 ≤ (sumTwoSquaresInd n).re := by
  rw [sumTwoSquaresInd_def]
  split_ifs <;> simp

@[simp]
theorem sumTwoSquaresInd_im (n : ℕ) : (sumTwoSquaresInd n).im = 0 := by
  rw [sumTwoSquaresInd_def]
  split_ifs <;> simp

private theorem mem_sumTwoSquaresSet_mul_iff_of_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : m.Coprime n) :
    m * n ∈ sumTwoSquaresSet ↔ m ∈ sumTwoSquaresSet ∧ n ∈ sumTwoSquaresSet := by
  constructor
  · intro hmul
    simp_rw [mem_sumTwoSquaresSet_iff_factorization] at hmul ⊢
    refine ⟨fun p hp hp3 ↦ ?_, fun p hp hp3 ↦ ?_⟩
    · have hfac := hmul p hp hp3
      rw [Nat.factorization_mul hm.ne' hn.ne', Finsupp.coe_add, Pi.add_apply] at hfac
      by_cases hpn : p ∣ n
      · have hpm : ¬ p ∣ m := fun hpm ↦ hp.not_dvd_one (hmn ▸ Nat.dvd_gcd hpm hpn)
        rw [Nat.factorization_eq_zero_of_not_dvd hpm]
        exact Even.zero
      · rw [Nat.factorization_eq_zero_of_not_dvd hpn, add_zero] at hfac
        exact hfac
    · have hfac := hmul p hp hp3
      rw [Nat.factorization_mul hm.ne' hn.ne', Finsupp.coe_add, Pi.add_apply] at hfac
      by_cases hpm : p ∣ m
      · have hpn : ¬ p ∣ n := fun hpn ↦ hp.not_dvd_one (hmn ▸ Nat.dvd_gcd hpm hpn)
        rw [Nat.factorization_eq_zero_of_not_dvd hpn]
        exact Even.zero
      · rw [Nat.factorization_eq_zero_of_not_dvd hpm, zero_add] at hfac
        exact hfac
  · rintro ⟨⟨x, y, rfl⟩, ⟨u, v, rfl⟩⟩
    exact mem_sumTwoSquaresSet.mpr (Nat.sq_add_sq_mul rfl rfl)

/-- The indicator `sumTwoSquaresInd` is multiplicative on coprime natural numbers. -/
theorem sumTwoSquaresInd_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) :
    sumTwoSquaresInd (m * n) = sumTwoSquaresInd m * sumTwoSquaresInd n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  by_cases hprod : m * n ∈ sumTwoSquaresSet
  · have hpair := (mem_sumTwoSquaresSet_mul_iff_of_coprime hmpos hnpos hmn).mp hprod
    rw [sumTwoSquaresInd_eq_one_iff.mpr ⟨Nat.mul_pos hmpos hnpos, hprod⟩,
      sumTwoSquaresInd_eq_one_iff.mpr ⟨hmpos, hpair.1⟩,
      sumTwoSquaresInd_eq_one_iff.mpr ⟨hnpos, hpair.2⟩, mul_one]
  · rw [sumTwoSquaresInd_eq_zero_iff.mpr (Or.inr hprod)]
    have hnot : ¬ (m ∈ sumTwoSquaresSet ∧ n ∈ sumTwoSquaresSet) :=
      fun h ↦ hprod ((mem_sumTwoSquaresSet_mul_iff_of_coprime hmpos hnpos hmn).mpr h)
    rcases not_and_or.mp hnot with hmnot | hnnot
    · rw [sumTwoSquaresInd_eq_zero_iff.mpr (Or.inr hmnot), zero_mul]
    · rw [sumTwoSquaresInd_eq_zero_iff.mpr (Or.inr hnnot), mul_zero]

/-- The bundled `ArithmeticFunction ℂ` associated to `sumTwoSquaresInd`. -/
def sumTwoSquaresArith : ArithmeticFunction ℂ :=
  ⟨sumTwoSquaresInd, sumTwoSquaresInd_zero⟩

theorem sumTwoSquaresArith_def :
    sumTwoSquaresArith = ⟨sumTwoSquaresInd, sumTwoSquaresInd_zero⟩ := rfl

@[simp, grind =]
theorem sumTwoSquaresArith_apply (n : ℕ) :
    sumTwoSquaresArith n = sumTwoSquaresInd n := rfl

/-- `sumTwoSquaresArith` is a multiplicative arithmetic function. -/
theorem isMultiplicative_sumTwoSquaresArith : sumTwoSquaresArith.IsMultiplicative :=
  ⟨sumTwoSquaresInd_one, fun {_ _} hmn ↦ sumTwoSquaresInd_mul_of_coprime hmn⟩

/-- Every power of `2` is a sum of two squares. -/
theorem sumTwoSquaresInd_two_pow (k : ℕ) : sumTwoSquaresInd (2 ^ k) = 1 := by
  rw [sumTwoSquaresInd_eq_one_iff]
  refine ⟨pow_pos two_pos k, ?_⟩
  rw [mem_sumTwoSquaresSet_iff_factorization]
  intro q hq hq3
  have hq2 : q ≠ 2 := by intro h; subst h; norm_num at hq3
  simp [Nat.Prime.factorization_pow Nat.prime_two, hq2.symm, Even.zero]

/-- Every power of a prime `p ≡ 1 (mod 4)` is a sum of two squares. -/
theorem sumTwoSquaresInd_prime_pow_of_mod_four_eq_one {p : ℕ} (hp : p.Prime)
    (hp1 : p % 4 = 1) (k : ℕ) : sumTwoSquaresInd (p ^ k) = 1 := by
  rw [sumTwoSquaresInd_eq_one_iff]
  refine ⟨pow_pos hp.pos k, ?_⟩
  rw [mem_sumTwoSquaresSet_iff_factorization]
  intro q hq hq3
  have hqp : p ≠ q := fun h ↦ by subst h; omega
  simp [Nat.Prime.factorization_pow hp, hqp, Even.zero]

/-- A power `p ^ k` of a prime `p ≡ 3 (mod 4)` is a sum of two squares if and only if `k` is
even. -/
theorem sumTwoSquaresInd_prime_pow_of_mod_four_eq_three {p : ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) (k : ℕ) :
    sumTwoSquaresInd (p ^ k) = if Even k then 1 else 0 := by
  by_cases hk : Even k
  · simp only [hk, ite_true, sumTwoSquaresInd_eq_one_iff]
    refine ⟨pow_pos hp.pos k, ?_⟩
    rw [mem_sumTwoSquaresSet_iff_factorization]
    intro q _ _
    rw [Nat.Prime.factorization_pow hp, Finsupp.single_apply]
    split_ifs
    · exact hk
    · exact Even.zero
  · simp only [hk, ite_false, sumTwoSquaresInd_eq_zero_iff]
    refine Or.inr ?_
    rw [mem_sumTwoSquaresSet_iff_factorization]
    push Not
    refine ⟨p, hp, hp3, ?_⟩
    simpa [Nat.Prime.factorization_pow hp] using hk

/-- Explicit evaluation of `sumTwoSquaresInd` at any prime power `p ^ k`. -/
theorem sumTwoSquaresInd_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sumTwoSquaresInd (p ^ k) = if p % 4 = 3 then (if Even k then 1 else 0) else 1 := by
  by_cases hp3 : p % 4 = 3
  · simp only [hp3, ite_true]
    exact sumTwoSquaresInd_prime_pow_of_mod_four_eq_three hp hp3 k
  · simp only [hp3, ite_false]
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact sumTwoSquaresInd_two_pow k
    · have hp1 : p % 4 = 1 := by omega
      exact sumTwoSquaresInd_prime_pow_of_mod_four_eq_one hp hp1 k

/-- The Dirichlet series of `sumTwoSquaresInd` converges absolutely for `1 < s.re`. -/
theorem LSeriesSummable_sumTwoSquaresInd {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable sumTwoSquaresInd s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ norm_sumTwoSquaresInd_le_one n) hs

/-- For real `x > 1`, `LSeries sumTwoSquaresInd x` is positive and real. -/
theorem LSeries_sumTwoSquaresInd_real_pos {x : ℝ} (hx : 1 < x) :
    0 < (LSeries sumTwoSquaresInd x).re ∧ (LSeries sumTwoSquaresInd x).im = 0 := by
  open scoped ComplexOrder in
  have hnonneg : (0 : ℕ → ℂ) ≤ sumTwoSquaresInd := fun n ↦
    Complex.le_def.mpr ⟨sumTwoSquaresInd_nonneg n, (sumTwoSquaresInd_im n).symm⟩
  have h1 : (0 : ℂ) < sumTwoSquaresInd 1 := by
    rw [sumTwoSquaresInd_one]
    exact zero_lt_one
  have habsc : LSeries.abscissaOfAbsConv sumTwoSquaresInd ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ ↦ norm_sumTwoSquaresInd_le_one n⟩
  have hpos := LSeries.positive hnonneg h1 (habsc.trans_lt (mod_cast hx))
  exact ⟨(Complex.pos_iff.mp hpos).1, (Complex.pos_iff.mp hpos).2.symm⟩

/-! ### Character `chi4` and `L(1, chi4) = π / 4` -/

/-- The nontrivial quadratic Dirichlet character modulo `4`, taking values `1` on `1 (mod 4)`,
`-1` on `3 (mod 4)`, and `0` on even integers. -/
noncomputable def chi4 : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

theorem chi4_def : chi4 = ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) := rfl

@[simp, grind =]
theorem chi4_apply (a : ZMod 4) : chi4 a = (ZMod.χ₄ a : ℂ) := rfl

/-- `chi4` is an odd Dirichlet character (`chi4 (-1) = -1`). -/
theorem chi4_odd : chi4.Odd := by
  rw [DirichletCharacter.Odd, chi4_apply]
  norm_cast

/-- `chi4` is nontrivial (`chi4 ≠ 1`). -/
theorem chi4_ne_one : chi4 ≠ 1 := by
  intro h
  have h1 : chi4 (-1) = 1 := h ▸ MulChar.one_apply isUnit_one.neg
  have h2 : chi4 (-1) = -1 := chi4_odd
  rw [h1] at h2
  norm_num at h2

/-- The conductor of `chi4` is `4`. -/
theorem chi4_conductor_eq : chi4.conductor = 4 := by
  refine DirichletCharacter.conductor_eq_four_of_apply_one_ne_apply_three chi4 ?_
  have h1 : chi4 (1 : ℤ) = 1 := by simp [chi4_apply]
  have h3 : chi4 (3 : ℤ) = -1 := by
    rw [chi4_apply, ZMod.χ₄_int_three_mod_four (by norm_num)]; norm_num
  rw [h1, h3]; norm_num

/-- `chi4` is primitive modulo `4`. -/
theorem chi4_isPrimitive : chi4.IsPrimitive :=
  (DirichletCharacter.isPrimitive_def chi4).mpr chi4_conductor_eq

/-- Explicit evaluation of `chi4` on natural numbers. -/
theorem chi4_apply_nat (n : ℕ) :
    chi4 n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  rw [chi4_apply, ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

/-- `chi4` vanishes at `2`. -/
theorem chi4_apply_two : chi4 (2 : ℕ) = 0 := by
  simp

/-- `chi4` equals `1` at primes `p ≡ 1 (mod 4)`. -/
theorem chi4_apply_prime_of_mod_four_eq_one {p : ℕ} (_hp : p.Prime) (hp1 : p % 4 = 1) :
    chi4 p = 1 := by
  rw [chi4_apply_nat]
  simp [show p % 2 ≠ 0 by omega, hp1]

/-- `chi4` equals `-1` at primes `p ≡ 3 (mod 4)`. -/
theorem chi4_apply_prime_of_mod_four_eq_three {p : ℕ} (_hp : p.Prime) (hp3 : p % 4 = 3) :
    chi4 p = -1 := by
  rw [chi4_apply_nat]
  simp [show p % 2 ≠ 0 by omega, show p % 4 ≠ 1 by omega]

/-- Explicit evaluation of `chi4` at any prime `p`. -/
theorem chi4_apply_prime {p : ℕ} (hp : p.Prime) :
    chi4 p = if p = 2 then 0 else if p % 4 = 1 then 1 else -1 := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · simp
  · have hp2 : p ≠ 2 := by omega
    rw [chi4_apply_nat]
    simp [hp2, show p % 2 ≠ 0 by omega]

/-- Leibniz's formula for the continued Dirichlet $L$-function of `chi4` at `1`:
`chi4.LFunction 1 = π / 4`. -/
theorem chi4_LFunction_one_eq : chi4.LFunction 1 = (Real.pi : ℂ) / 4 := by
  have hcot := DirichletCharacter.two_mul_LFunction_one_eq_sum_mul_cot chi4 chi4_odd
  have hpi4 : Complex.cot ((Real.pi : ℂ) / 4) = 1 := by
    have harg : (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; rfl
    rw [harg, Complex.cot_eq_cos_div_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (div_pos (Real.sqrt_pos.mpr two_pos) two_pos).ne'
    exact div_self hsq
  have h3pi4 : Complex.cot ((Real.pi : ℂ) * (3 / 4)) = -1 := by
    have hsub : (Real.pi : ℂ) * (3 / 4) = (Real.pi : ℂ) - (Real.pi : ℂ) / 4 := by ring
    rw [hsub, Complex.cot_eq_cos_div_sin, Complex.cos_pi_sub, Complex.sin_pi_sub, neg_div,
      ← Complex.cot_eq_cos_div_sin, hpi4]
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have h0 : chi4 (0 : ZMod 4) = 0 := by simp [chi4_apply]
  have h1 : chi4 (1 : ZMod 4) = 1 := by simp [chi4_apply]
  have h2 : chi4 (2 : ZMod 4) = 0 := by
    rw [chi4_apply, show ZMod.χ₄ (2 : ZMod 4) = 0 by decide]; simp
  have h3 : chi4 (3 : ZMod 4) = -1 := by
    rw [chi4_apply, show ZMod.χ₄ (3 : ZMod 4) = -1 by decide]; simp
  have hsum :
      (∑ a : ZMod 4,
          chi4 a / (4 : ℕ) * (Real.pi * Complex.cot (Real.pi * (a.val / (4 : ℕ))))) =
        (Real.pi : ℂ) / 2 := by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, ZMod.val_zero]
    have hv1 : (1 : ZMod 4).val = 1 := by decide
    have hv2 : (2 : ZMod 4).val = 2 := by decide
    have hv3 : (3 : ZMod 4).val = 3 := by decide
    rw [hv1, hv2, hv3, h0, h1, h2, h3]
    push_cast
    have h14 : (Real.pi : ℂ) * (1 / 4) = (Real.pi : ℂ) / 4 := by ring
    rw [h14, hpi4, h3pi4]
    ring
  rw [hsum] at hcot
  linear_combination (1 / 2 : ℂ) * hcot

/-! ### Landau–Ramanujan constant -/

/-- The Landau–Ramanujan constant
`K = (√2)⁻¹ * exp (∑'_{p ≡ 3 (mod 4)} (-1/2) * log (1 - p⁻²))`. -/
noncomputable def landauRamanujanConst : ℝ :=
  (Real.sqrt 2)⁻¹ *
    Real.exp (∑' p : Nat.Primes,
      if (p : ℕ) % 4 = 3 then -(1 / 2 : ℝ) * Real.log (1 - ((p : ℝ) ^ 2)⁻¹) else 0)

theorem landauRamanujanConst_def :
    landauRamanujanConst =
      (Real.sqrt 2)⁻¹ *
        Real.exp (∑' p : Nat.Primes,
          if (p : ℕ) % 4 = 3 then -(1 / 2 : ℝ) * Real.log (1 - ((p : ℝ) ^ 2)⁻¹) else 0) :=
  rfl

/-- The Landau–Ramanujan constant is strictly positive. -/
theorem landauRamanujanConst_pos : 0 < landauRamanujanConst :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr two_pos)) (Real.exp_pos _)

private lemma one_sub_prime_sq_inv_pos (p : Nat.Primes) :
    0 < 1 - ((p : ℝ) ^ 2)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
  have hp4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  have hinv : ((p : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp4
  linarith

private lemma summable_landauRamanujan_log :
    Summable fun p : Nat.Primes ↦
      if (p : ℕ) % 4 = 3 then -(1 / 2 : ℝ) * Real.log (1 - ((p : ℝ) ^ 2)⁻¹) else 0 := by
  have hsq : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := by simp
  have hsqp : Summable fun p : Nat.Primes ↦ -((p : ℝ) ^ 2)⁻¹ :=
    (hsq.comp_injective Nat.Primes.coe_nat_injective).neg
  have hlog : Summable fun p : Nat.Primes ↦ Real.log (1 - ((p : ℝ) ^ 2)⁻¹) := by
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hsqp
  have hmul : Summable fun p : Nat.Primes ↦ -(1 / 2 : ℝ) * Real.log (1 - ((p : ℝ) ^ 2)⁻¹) :=
    hlog.mul_left _
  refine hmul.norm.of_norm_bounded (fun p ↦ ?_)
  split_ifs
  · exact le_rfl
  · simp

/-- `HasProd` presentation for the prime product part of the Landau–Ramanujan constant. -/
theorem hasProd_landauRamanujanConst :
    HasProd
      (fun p : Nat.Primes ↦
        if (p : ℕ) % 4 = 3 then (1 - ((p : ℝ) ^ 2)⁻¹) ^ (-(1 / 2 : ℝ)) else 1)
      (Real.sqrt 2 * landauRamanujanConst) := by
  have h2 : Real.sqrt 2 * landauRamanujanConst =
      Real.exp (∑' p : Nat.Primes,
        if (p : ℕ) % 4 = 3 then -(1 / 2 : ℝ) * Real.log (1 - ((p : ℝ) ^ 2)⁻¹) else 0) := by
    rw [landauRamanujanConst_def, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr two_pos).ne',
      one_mul]
  rw [h2]
  have hpos : ∀ p : Nat.Primes,
      0 < if (p : ℕ) % 4 = 3 then (1 - ((p : ℝ) ^ 2)⁻¹) ^ (-(1 / 2 : ℝ)) else 1 := by
    intro p
    split_ifs
    · exact Real.rpow_pos_of_pos (one_sub_prime_sq_inv_pos p) _
    · exact zero_lt_one
  have hlog : ∀ p : Nat.Primes,
      Real.log (if (p : ℕ) % 4 = 3 then (1 - ((p : ℝ) ^ 2)⁻¹) ^ (-(1 / 2 : ℝ)) else 1) =
        if (p : ℕ) % 4 = 3 then -(1 / 2 : ℝ) * Real.log (1 - ((p : ℝ) ^ 2)⁻¹) else 0 := by
    intro p
    split_ifs
    · rw [Real.log_rpow (one_sub_prime_sq_inv_pos p), mul_comm]
    · exact Real.log_one
  have hsum : HasSum
      (fun p : Nat.Primes ↦
        Real.log (if (p : ℕ) % 4 = 3 then (1 - ((p : ℝ) ^ 2)⁻¹) ^ (-(1 / 2 : ℝ)) else 1))
      (∑' p : Nat.Primes,
        if (p : ℕ) % 4 = 3 then -(1 / 2 : ℝ) * Real.log (1 - ((p : ℝ) ^ 2)⁻¹) else 0) := by
    simpa only [hlog] using summable_landauRamanujan_log.hasSum
  exact Real.hasProd_of_hasSum_log hpos hsum

/-- Infinite product representation of the Landau–Ramanujan constant over primes `p ≡ 3 (mod 4)`.
-/
theorem landauRamanujanConst_eq_tprod :
    landauRamanujanConst =
      (Real.sqrt 2)⁻¹ *
        ∏' p : Nat.Primes,
          if (p : ℕ) % 4 = 3 then (1 - ((p : ℝ) ^ 2)⁻¹) ^ (-(1 / 2 : ℝ)) else 1 := by
  rw [hasProd_landauRamanujanConst.tprod_eq, ← mul_assoc,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr two_pos).ne', one_mul]

/-! ### Euler cofactor and squared Euler product identity -/

/-- The Euler cofactor `eulerCofactor s` on `Re s > 1 / 2`, given by
`(1 - 2 ^ (-s)) ^ (-1/2) * exp (∑'_{p ≡ 3 (mod 4)} (-1/2) * log (1 - p ^ (-2s)))`. -/
noncomputable def eulerCofactor (s : ℂ) : ℂ :=
  (1 - (2 : ℂ) ^ (-s)) ^ (-(1 / 2 : ℂ)) *
    Complex.exp (∑' p : Nat.Primes,
      if (p : ℕ) % 4 = 3 then -(1 / 2 : ℂ) * Complex.log (1 - (p : ℂ) ^ (-2 * s)) else 0)

theorem eulerCofactor_def (s : ℂ) :
    eulerCofactor s =
      (1 - (2 : ℂ) ^ (-s)) ^ (-(1 / 2 : ℂ)) *
        Complex.exp (∑' p : Nat.Primes,
          if (p : ℕ) % 4 = 3 then -(1 / 2 : ℂ) * Complex.log (1 - (p : ℂ) ^ (-2 * s)) else 0) :=
  rfl

private lemma norm_two_cpow_neg_lt_one {s : ℂ} (hs : 0 < s.re) :
    ‖(2 : ℂ) ^ (-s)‖ < 1 := by
  have hnorm : ‖(2 : ℂ) ^ (-s)‖ = (2 : ℝ) ^ (-s.re) := by
    simpa only [Complex.ofReal_ofNat, neg_re] using
      Complex.norm_cpow_eq_rpow_re_of_pos two_pos (-s)
  rw [hnorm]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

private lemma one_sub_two_cpow_neg_mem_slitPlane {s : ℂ} (hs : 0 < s.re) :
    1 - (2 : ℂ) ^ (-s) ∈ Complex.slitPlane := by
  rw [sub_eq_add_neg]
  exact Complex.mem_slitPlane_of_norm_lt_one (by simpa using norm_two_cpow_neg_lt_one hs)

private lemma norm_prime_cpow_neg_two_mul_le {σ₀ : ℝ} (p : Nat.Primes)
    {s : ℂ} (hs : σ₀ ≤ s.re) :
    ‖(p : ℂ) ^ (-2 * s)‖ ≤ (p : ℝ) ^ (-2 * σ₀) := by
  have hnorm : ‖(p : ℂ) ^ (-2 * s)‖ = (p : ℝ) ^ (-2 * s.re) := by
    have hre : (-2 * s).re = -2 * s.re := by simp
    let q : ℕ := p
    change ‖(q : ℂ) ^ (-2 * s)‖ = (q : ℝ) ^ (-2 * s.re)
    rw [← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.prop.pos), hre]
  rw [hnorm]
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.one_lt.le
  exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)

private lemma norm_prime_cpow_neg_two_mul_le_half {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) (p : Nat.Primes)
    {s : ℂ} (hs : σ₀ ≤ s.re) :
    ‖(p : ℂ) ^ (-2 * s)‖ ≤ 1 / 2 := by
  refine (norm_prime_cpow_neg_two_mul_le p hs).trans ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
  have hexp : -2 * σ₀ ≤ 0 := by linarith
  calc (p : ℝ) ^ (-2 * σ₀) ≤ (2 : ℝ) ^ (-2 * σ₀) :=
        Real.rpow_le_rpow_of_nonpos two_pos hp2 hexp
    _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 1 / 2 := by norm_num

private lemma one_sub_prime_cpow_mem_slitPlane {s : ℂ} (hs : 1 / 2 < s.re) (p : Nat.Primes) :
    1 - (p : ℂ) ^ (-2 * s) ∈ Complex.slitPlane := by
  have hlt : ‖(p : ℂ) ^ (-2 * s)‖ < 1 :=
    (norm_prime_cpow_neg_two_mul_le_half hs p le_rfl).trans_lt (by norm_num)
  rw [sub_eq_add_neg]
  exact Complex.mem_slitPlane_of_norm_lt_one (by simpa using hlt)

private lemma summable_eulerCofactor_majorant {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    Summable fun p : Nat.Primes ↦ (3 / 4 : ℝ) * (p : ℝ) ^ (-2 * σ₀) := by
  have hnat : Summable fun n : ℕ ↦ (n : ℝ) ^ (-2 * σ₀) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact (hnat.comp_injective Nat.Primes.coe_nat_injective).mul_left (3 / 4)

private lemma norm_eulerCofactor_term_le {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) (p : Nat.Primes)
    {s : ℂ} (hs : σ₀ ≤ s.re) :
    ‖if (p : ℕ) % 4 = 3 then -(1 / 2 : ℂ) * Complex.log (1 - (p : ℂ) ^ (-2 * s)) else 0‖ ≤
      (3 / 4 : ℝ) * (p : ℝ) ^ (-2 * σ₀) := by
  split_ifs with hp3
  · have hhalf : ‖-((p : ℂ) ^ (-2 * s))‖ ≤ 1 / 2 := by
      simpa using norm_prime_cpow_neg_two_mul_le_half hσ₀ p hs
    have hlog := Complex.norm_log_one_add_half_le_self hhalf
    rw [← sub_eq_add_neg] at hlog
    rw [norm_mul, norm_neg, Complex.norm_div, norm_one, Complex.norm_ofNat]
    have hpow := norm_prime_cpow_neg_two_mul_le p hs
    have hnorm_neg : ‖-((p : ℂ) ^ (-2 * s))‖ = ‖(p : ℂ) ^ (-2 * s)‖ := norm_neg _
    rw [hnorm_neg] at hlog
    calc (1 / 2 : ℝ) * ‖Complex.log (1 - (p : ℂ) ^ (-2 * s))‖
        ≤ (1 / 2 : ℝ) * ((3 / 2 : ℝ) * ‖(p : ℂ) ^ (-2 * s)‖) := by gcongr
      _ ≤ (1 / 2 : ℝ) * ((3 / 2 : ℝ) * (p : ℝ) ^ (-2 * σ₀)) := by gcongr
      _ = (3 / 4 : ℝ) * (p : ℝ) ^ (-2 * σ₀) := by ring
  · simp only [norm_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma summable_eulerCofactor_log {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable fun p : Nat.Primes ↦
      if (p : ℕ) % 4 = 3 then -(1 / 2 : ℂ) * Complex.log (1 - (p : ℂ) ^ (-2 * s)) else 0 := by
  refine (summable_eulerCofactor_majorant hs).of_norm_bounded fun p ↦ ?_
  exact norm_eulerCofactor_term_le hs p le_rfl

/-- At `s = 1`, the Euler cofactor evaluates to `2 * landauRamanujanConst`. -/
theorem eulerCofactor_one : eulerCofactor 1 = ((2 * landauRamanujanConst : ℝ) : ℂ) := by
  rw [eulerCofactor_def]
  have h12 : (1 - (2 : ℂ) ^ (-(1 : ℂ))) ^ (-(1 / 2 : ℂ)) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    have hpow : (2 : ℂ) ^ (-(1 : ℂ)) = ((2⁻¹ : ℝ) : ℂ) := by
      rw [Complex.cpow_neg, Complex.cpow_one]
      norm_num
    have hsub : (1 : ℂ) - ((2⁻¹ : ℝ) : ℂ) = (((2⁻¹ : ℝ) : ℂ)) := by norm_num
    rw [hpow, hsub]
    have hexp : -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by norm_num
    rw [hexp, ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    congr 1
    rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv, Real.sqrt_eq_rpow]
  have hterm (p : Nat.Primes) :
      (if (p : ℕ) % 4 = 3 then
          -(1 / 2 : ℂ) * Complex.log (1 - (p : ℂ) ^ (-2 * (1 : ℂ))) else 0) =
        (((if (p : ℕ) % 4 = 3 then
            -(1 / 2 : ℝ) * Real.log (1 - ((p : ℝ) ^ 2)⁻¹) else 0 : ℝ) : ℂ)) := by
    let q : ℕ := p
    change (if q % 4 = 3 then -(1 / 2 : ℂ) * Complex.log (1 - (q : ℂ) ^ (-2 * (1 : ℂ))) else 0) =
      (((if q % 4 = 3 then -(1 / 2 : ℝ) * Real.log (1 - ((q : ℝ) ^ 2)⁻¹) else 0 : ℝ) : ℂ))
    split_ifs
    · have hpow : (q : ℂ) ^ (-2 * (1 : ℂ)) = ((((q : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
        rw [mul_one, ← Complex.ofReal_natCast,
          show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow (Nat.cast_nonneg q) (-2 : ℝ)]
        norm_num [Real.rpow_neg, Real.rpow_two]
      have hlog : Complex.log (1 - ((((q : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)) =
          ((Real.log (1 - ((q : ℝ) ^ 2)⁻¹) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.ofReal_log (one_sub_prime_sq_inv_pos p).le]
      rw [hpow, hlog]
      push_cast
      ring
    · simp
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_exp, h12, ← Complex.ofReal_mul,
    landauRamanujanConst_def]
  congr 1
  rw [← mul_assoc]
  congr 1
  have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc Real.sqrt 2 = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr two_pos).ne', mul_one]
    _ = 2 * (Real.sqrt 2)⁻¹ := by rw [h2sq]

/-- The Euler cofactor `eulerCofactor` is holomorphic on `{s : ℂ | 1 / 2 < s.re}`. -/
theorem differentiableOn_eulerCofactor :
    DifferentiableOn ℂ eulerCofactor {s : ℂ | 1 / 2 < s.re} := by
  intro s₀ hs₀
  have hs₀' : 1 / 2 < s₀.re := hs₀
  let σ₀ : ℝ := (1 / 2 + s₀.re) / 2
  have hσ₀ : 1 / 2 < σ₀ := by dsimp only [σ₀]; linarith
  have hs₀σ₀ : σ₀ < s₀.re := by dsimp only [σ₀]; linarith
  let U : Set ℂ := {s : ℂ | σ₀ < s.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hs₀U : s₀ ∈ U := hs₀σ₀
  let F : Nat.Primes → ℂ → ℂ := fun p s ↦
    if (p : ℕ) % 4 = 3 then -(1 / 2 : ℂ) * Complex.log (1 - (p : ℂ) ^ (-2 * s)) else 0
  have hF_diff : ∀ p : Nat.Primes, DifferentiableOn ℂ (F p) U := by
    intro p s hs
    dsimp only [F]
    split_ifs
    · have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
      have hpow : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - (p : ℂ) ^ (-2 * z)) s := by
        refine (differentiableAt_const _).sub ?_
        exact ((differentiableAt_const (-2 : ℂ)).mul differentiableAt_id).const_cpow
          (Or.inl hp0)
      have hslit : 1 - (p : ℂ) ^ (-2 * s) ∈ Complex.slitPlane :=
        one_sub_prime_cpow_mem_slitPlane (hσ₀.trans hs) p
      exact ((hpow.clog hslit).const_mul (-(1 / 2 : ℂ))).differentiableWithinAt
    · exact differentiableWithinAt_const _
  have hsum_diff : DifferentiableOn ℂ (fun s ↦ ∑' p : Nat.Primes, F p s) U :=
    Complex.differentiableOn_tsum_of_summable_norm (summable_eulerCofactor_majorant hσ₀)
      hF_diff hUopen fun p s hs ↦ norm_eulerCofactor_term_le hσ₀ p (le_of_lt hs)
  have hsum_at : DifferentiableAt ℂ (fun s ↦ ∑' p : Nat.Primes, F p s) s₀ :=
    hsum_diff.differentiableAt (hUopen.mem_nhds hs₀U)
  have htwo_at : DifferentiableAt ℂ (fun s ↦ (1 - (2 : ℂ) ^ (-s)) ^ (-(1 / 2 : ℂ))) s₀ := by
    have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - (2 : ℂ) ^ (-z)) s₀ :=
      (differentiableAt_const _).sub
        ((differentiableAt_id.neg).const_cpow (Or.inl (by norm_num)))
    exact h2.cpow_const (one_sub_two_cpow_neg_mem_slitPlane (by linarith))
  exact (htwo_at.mul hsum_at.cexp).differentiableWithinAt

/-- On every closed half-plane `σ₀ ≤ s.re` with `σ₀ > 1 / 2`, `eulerCofactor s` is uniformly
bounded. -/
theorem exists_norm_eulerCofactor_le {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    ∃ C > 0, ∀ s : ℂ, σ₀ ≤ s.re → ‖eulerCofactor s‖ ≤ C := by
  have hσ₀pos : 0 < σ₀ := by linarith
  have h2lt : (2 : ℝ) ^ (-σ₀) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set c₁ : ℝ := 1 - (2 : ℝ) ^ (-σ₀)
  have hc₁ : 0 < c₁ := sub_pos.mpr h2lt
  set M₁ : ℝ := c₁ ^ (-(1 / 2 : ℝ))
  have hM₁ : 0 < M₁ := Real.rpow_pos_of_pos hc₁ _
  set M₂ : ℝ := Real.exp (∑' p : Nat.Primes, (3 / 4 : ℝ) * (p : ℝ) ^ (-2 * σ₀))
  have hM₂ : 0 < M₂ := Real.exp_pos _
  refine ⟨M₁ * M₂, mul_pos hM₁ hM₂, fun s hs ↦ ?_⟩
  rw [eulerCofactor_def, norm_mul]
  have hspos : 0 < s.re := hσ₀pos.trans_le hs
  have hw_le : ‖(2 : ℂ) ^ (-s)‖ ≤ (2 : ℝ) ^ (-σ₀) := by
    have hnorm : ‖(2 : ℂ) ^ (-s)‖ = (2 : ℝ) ^ (-s.re) := by
      simpa only [Complex.ofReal_ofNat, neg_re] using
        Complex.norm_cpow_eq_rpow_re_of_pos two_pos (-s)
    rw [hnorm]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hw_ge : c₁ ≤ ‖1 - (2 : ℂ) ^ (-s)‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) ((2 : ℂ) ^ (-s))
    rw [norm_one] at hrev
    linarith
  have hw_ne : 1 - (2 : ℂ) ^ (-s) ≠ 0 :=
    Complex.slitPlane_ne_zero (one_sub_two_cpow_neg_mem_slitPlane hspos)
  have hfac1 : ‖(1 - (2 : ℂ) ^ (-s)) ^ (-(1 / 2 : ℂ))‖ ≤ M₁ := by
    rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.norm_exp]
    have hre : (Complex.log (1 - (2 : ℂ) ^ (-s)) * (-(1 / 2 : ℂ))).re =
        Real.log ‖1 - (2 : ℂ) ^ (-s)‖ * -(1 / 2 : ℝ) := by
      have him : (-(1 / 2 : ℂ)).im = 0 := by simp
      have hcre : (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) := by simp
      rw [Complex.mul_re, him, mul_zero, sub_zero, hcre, Complex.log_re]
    rw [hre, ← Real.rpow_def_of_pos (hc₁.trans_le hw_ge)]
    exact Real.rpow_le_rpow_of_nonpos hc₁ hw_ge (by norm_num)
  have hfac2 :
      ‖Complex.exp (∑' p : Nat.Primes,
        if (p : ℕ) % 4 = 3 then
          -(1 / 2 : ℂ) * Complex.log (1 - (p : ℂ) ^ (-2 * s)) else 0)‖ ≤ M₂ := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (∑' p : Nat.Primes,
        if (p : ℕ) % 4 = 3 then -(1 / 2 : ℂ) * Complex.log (1 - (p : ℂ) ^ (-2 * s)) else 0).re ≤
        ‖∑' p : Nat.Primes,
          if (p : ℕ) % 4 = 3 then -(1 / 2 : ℂ) * Complex.log (1 - (p : ℂ) ^ (-2 * s)) else 0‖ :=
      Complex.re_le_norm _
    have hsum :
        Summable fun p : Nat.Primes ↦
          ‖if (p : ℕ) % 4 = 3 then
            -(1 / 2 : ℂ) * Complex.log (1 - (p : ℂ) ^ (-2 * s)) else 0‖ :=
      (summable_eulerCofactor_majorant hσ₀).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun p ↦ norm_eulerCofactor_term_le hσ₀ p hs)
    have htsum :
        ‖∑' p : Nat.Primes,
          if (p : ℕ) % 4 = 3 then
            -(1 / 2 : ℂ) * Complex.log (1 - (p : ℂ) ^ (-2 * s)) else 0‖ ≤
          ∑' p : Nat.Primes, (3 / 4 : ℝ) * (p : ℝ) ^ (-2 * σ₀) :=
      (norm_tsum_le_tsum_norm hsum).trans
        (hsum.tsum_le_tsum (fun p ↦ norm_eulerCofactor_term_le hσ₀ p hs)
          (summable_eulerCofactor_majorant hσ₀))
    exact hre.trans htsum
  exact mul_le_mul hfac1 hfac2 (norm_nonneg _) hM₁.le

/-- The Euler cofactor `eulerCofactor s` never vanishes on `1 / 2 < s.re`. -/
theorem eulerCofactor_ne_zero {s : ℂ} (hs : 1 / 2 < s.re) : eulerCofactor s ≠ 0 := by
  rw [eulerCofactor_def]
  have h1 : 1 - (2 : ℂ) ^ (-s) ≠ 0 :=
    Complex.slitPlane_ne_zero (one_sub_two_cpow_neg_mem_slitPlane (by linarith))
  have hcpow : (1 - (2 : ℂ) ^ (-s)) ^ (-(1 / 2 : ℂ)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h1]
    exact Complex.exp_ne_zero _
  exact mul_ne_zero hcpow (Complex.exp_ne_zero _)

/-- For real `x > 1 / 2`, `eulerCofactor x` is positive and real. -/
theorem eulerCofactor_real_pos {x : ℝ} (hx : 1 / 2 < x) :
    0 < (eulerCofactor x).re ∧ (eulerCofactor x).im = 0 := by
  rw [eulerCofactor_def]
  have hxpos : 0 < x := by linarith
  have h2lt : (2 : ℝ) ^ (-x) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsub2 : 0 < 1 - (2 : ℝ) ^ (-x) := sub_pos.mpr h2lt
  have hfac1 : (1 - (2 : ℂ) ^ (-(x : ℂ))) ^ (-(1 / 2 : ℂ)) =
      ((((1 - (2 : ℝ) ^ (-x)) ^ (-(1 / 2 : ℝ)) : ℝ)) : ℂ) := by
    have h2c : (2 : ℂ) ^ (-(x : ℂ)) = (((2 : ℝ) ^ (-x) : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_ofNat, Complex.ofReal_neg] using
        (Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2) (-x)).symm
    have hexp : -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by norm_num
    rw [hexp, h2c, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact (Complex.ofReal_cpow hsub2.le (-(1 / 2 : ℝ))).symm
  have hterm (p : Nat.Primes) :
      (if (p : ℕ) % 4 = 3 then
          -(1 / 2 : ℂ) * Complex.log (1 - (p : ℂ) ^ (-2 * (x : ℂ)))
        else 0) =
        (((if (p : ℕ) % 4 = 3 then
            -(1 / 2 : ℝ) * Real.log (1 - (p : ℝ) ^ (-2 * x))
          else 0 : ℝ) : ℂ)) := by
    let q : ℕ := p
    change (if q % 4 = 3 then -(1 / 2 : ℂ) * Complex.log (1 - (q : ℂ) ^ (-2 * (x : ℂ))) else 0) =
      (((if q % 4 = 3 then -(1 / 2 : ℝ) * Real.log (1 - (q : ℝ) ^ (-2 * x)) else 0 : ℝ) : ℂ))
    split_ifs
    · have hp1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast p.prop.one_lt
      have hplt : (q : ℝ) ^ (-2 * x) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
      have hsubp : 0 < 1 - (q : ℝ) ^ (-2 * x) := sub_pos.mpr hplt
      have hpc : (q : ℂ) ^ (-2 * (x : ℂ)) = (((q : ℝ) ^ (-2 * x) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast,
          show (-2 : ℂ) * (x : ℂ) = ((-2 * x : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow (Nat.cast_nonneg q) (-2 * x)]
      have hlog : Complex.log (1 - (((q : ℝ) ^ (-2 * x) : ℝ) : ℂ)) =
          ((Real.log (1 - (q : ℝ) ^ (-2 * x)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_log hsubp.le]
      rw [hpc, hlog]
      push_cast
      ring
    · simp
  simp_rw [hterm]
  rw [hfac1, ← Complex.ofReal_tsum, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  refine ⟨mul_pos (Real.rpow_pos_of_pos hsub2 _) (Real.exp_pos _), by simp⟩

/-- Euler product (`HasProd` form) for `LSeries sumTwoSquaresInd s` on `1 < s.re`. -/
theorem LSeries_sumTwoSquaresInd_eulerProduct_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun p : Nat.Primes ↦
        if (p : ℕ) % 4 = 3 then (1 - (p : ℂ) ^ (-2 * s))⁻¹ else (1 - (p : ℂ) ^ (-s))⁻¹)
      (LSeries sumTwoSquaresInd s) := by
  let f : ArithmeticFunction ℂ :=
    ⟨fun n ↦ LSeries.term sumTwoSquaresInd s n, LSeries.term_zero sumTwoSquaresInd s⟩
  have hf_mul : f.IsMultiplicative := by
    rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
    refine ⟨?_, fun {m n} hm hn hmn ↦ ?_⟩
    · simp [f, LSeries.term_of_ne_zero]
    · simp only [f, ArithmeticFunction.coe_mk]
      rw [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
        LSeries.term_of_ne_zero hn, sumTwoSquaresInd_mul_of_coprime hmn, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow, mul_div_mul_comm]
  have hf_sum : Summable (fun n ↦ ‖f n‖) := (LSeriesSummable_sumTwoSquaresInd hs).norm
  have hprod := hf_mul.eulerProduct_hasProd hf_sum
  have htsum : ∑' n : ℕ, f n = LSeries sumTwoSquaresInd s := rfl
  rw [htsum] at hprod
  refine hprod.congr_fun fun p ↦ ?_
  let q : ℕ := p
  change (if q % 4 = 3 then (1 - (q : ℂ) ^ (-2 * s))⁻¹ else (1 - (q : ℂ) ^ (-s))⁻¹) =
    ∑' e : ℕ, f (q ^ e)
  have hzp : ‖(q : ℂ) ^ (-s)‖ < 1 := by
    have hnorm : ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := by
      rw [← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.prop.pos), neg_re]
    rw [hnorm]
    exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast p.prop.one_lt) (by linarith)
  have hterm_pow (e : ℕ) : f (q ^ e) = sumTwoSquaresInd (q ^ e) * ((q : ℂ) ^ (-s)) ^ e := by
    change LSeries.term sumTwoSquaresInd s (q ^ e) =
      sumTwoSquaresInd (q ^ e) * ((q : ℂ) ^ (-s)) ^ e
    rw [LSeries.term_of_ne_zero (pow_ne_zero e p.prop.ne_zero), Nat.cast_pow,
      ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, Complex.cpow_neg, inv_pow,
      div_eq_mul_inv]
  by_cases hp3 : q % 4 = 3
  · simp only [hp3, ite_true]
    have h2 : ((q : ℂ) ^ (-s)) ^ 2 = (q : ℂ) ^ (-2 * s) := by
      rw [← Complex.cpow_nat_mul]
      congr 1
      push_cast
      ring
    have hgeom : HasSum (fun k : ℕ ↦ ((q : ℂ) ^ (-2 * s)) ^ k) (1 - (q : ℂ) ^ (-2 * s))⁻¹ := by
      rw [← h2]
      exact hasSum_geometric_of_norm_lt_one
        (by simpa [norm_pow] using pow_lt_one₀ (norm_nonneg _) hzp two_ne_zero)
    have hsum_even :
        HasSum (fun e : ℕ ↦ f (q ^ e)) (1 - (q : ℂ) ^ (-2 * s))⁻¹ := by
      have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) :=
        mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0)
      refine (hinj.hasSum_iff ?_).mp ?_
      · intro e he
        rw [hterm_pow e, sumTwoSquaresInd_prime_pow_of_mod_four_eq_three p.prop hp3 e]
        have hnot : ¬ Even e := by
          rintro ⟨k, rfl⟩
          exact he ⟨k, two_mul k⟩
        simp [hnot]
      · refine hgeom.congr_fun fun k ↦ ?_
        dsimp only [Function.comp_apply]
        have heven : Even (2 * k) := ⟨k, two_mul k⟩
        rw [hterm_pow (2 * k),
          sumTwoSquaresInd_prime_pow_of_mod_four_eq_three p.prop hp3 (2 * k)]
        simp only [heven, ite_true, one_mul, pow_mul, h2]
    exact hsum_even.tsum_eq.symm
  · simp only [hp3, ite_false]
    have hgeom : HasSum (fun e : ℕ ↦ f (q ^ e)) (1 - (q : ℂ) ^ (-s))⁻¹ := by
      refine (hasSum_geometric_of_norm_lt_one hzp).congr_fun fun e ↦ ?_
      rw [hterm_pow e, sumTwoSquaresInd_prime_pow p.prop e]
      have hp3' : (p : ℕ) % 4 ≠ 3 := hp3
      simp only [hp3', ite_false, one_mul]
    exact hgeom.tsum_eq.symm

/-- Euler product (`tprod` form) for `LSeries sumTwoSquaresInd s` on `1 < s.re`. -/
theorem LSeries_sumTwoSquaresInd_eulerProduct_tprod {s : ℂ} (hs : 1 < s.re) :
    (∏' p : Nat.Primes,
      if (p : ℕ) % 4 = 3 then (1 - (p : ℂ) ^ (-2 * s))⁻¹ else (1 - (p : ℂ) ^ (-s))⁻¹) =
      LSeries sumTwoSquaresInd s :=
  (LSeries_sumTwoSquaresInd_eulerProduct_hasProd hs).tprod_eq

/-- **Squared Euler product identity.** For `1 < s.re`,
`(LSeries sumTwoSquaresInd s) ^ 2 = (eulerCofactor s) ^ 2 * riemannZeta s * chi4.LFunction s`. -/
theorem LSeries_sumTwoSquaresInd_sq {s : ℂ} (hs : 1 < s.re) :
    (LSeries sumTwoSquaresInd s) ^ 2 =
      (eulerCofactor s) ^ 2 * riemannZeta s * chi4.LFunction s := by
  classical
  have hs_half : 1 / 2 < s.re := by linarith
  have hsts_sq := (LSeries_sumTwoSquaresInd_eulerProduct_hasProd hs).mul
    (LSeries_sumTwoSquaresInd_eulerProduct_hasProd hs)
  have hzeta := riemannZeta_eulerProduct_hasProd hs
  have hchi4 :
      HasProd (fun p : Nat.Primes ↦ (1 - chi4 p * (p : ℂ) ^ (-s))⁻¹) (chi4.LFunction s) := by
    rw [chi4.LFunction_eq_LSeries hs]
    exact chi4.LSeries_eulerProduct_hasProd hs
  have htwo_sq : ((1 - (2 : ℂ) ^ (-s)) ^ (-(1 / 2 : ℂ))) ^ 2 = (1 - (2 : ℂ) ^ (-s))⁻¹ := by
    rw [← Complex.cpow_nat_mul]
    have hexp : (2 : ℕ) * (-(1 / 2 : ℂ)) = (-1 : ℂ) := by push_cast; ring
    rw [hexp, Complex.cpow_neg_one]
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  have htwo_prod :
      HasProd (fun p : Nat.Primes ↦ if p = p2 then (1 - (2 : ℂ) ^ (-s))⁻¹ else 1)
        ((1 - (2 : ℂ) ^ (-s))⁻¹) :=
    hasProd_ite_eq p2 (1 - (2 : ℂ) ^ (-s))⁻¹
  let logTerm : Nat.Primes → ℂ := fun p ↦
    if (p : ℕ) % 4 = 3 then -(1 / 2 : ℂ) * Complex.log (1 - (p : ℂ) ^ (-2 * s)) else 0
  have hexp_sq :
      (Complex.exp (∑' p : Nat.Primes, logTerm p)) ^ 2 =
        Complex.exp (∑' p : Nat.Primes, 2 * logTerm p) := by
    rw [← Complex.exp_nat_mul, Nat.cast_ofNat, ← tsum_mul_left]
  have hexp_prod :
      HasProd
        (fun p : Nat.Primes ↦ if (p : ℕ) % 4 = 3 then (1 - (p : ℂ) ^ (-2 * s))⁻¹ else 1)
        ((Complex.exp (∑' p : Nat.Primes, logTerm p)) ^ 2) := by
    rw [hexp_sq]
    refine ((summable_eulerCofactor_log hs_half).mul_left 2).hasSum.cexp.congr_fun fun p ↦ ?_
    dsimp only [Function.comp_apply, logTerm]
    split_ifs with hp3
    · have hexp_arg : 2 * (-(1 / 2 : ℂ) * Complex.log (1 - (p : ℂ) ^ (-2 * s))) =
          -Complex.log (1 - (p : ℂ) ^ (-2 * s)) := by ring
      have hne : 1 - (p : ℂ) ^ (-2 * s) ≠ 0 :=
        Complex.slitPlane_ne_zero (one_sub_prime_cpow_mem_slitPlane hs_half p)
      rw [hexp_arg, Complex.exp_neg, Complex.exp_log hne]
    · simp
  have hcof_sq :
      (eulerCofactor s) ^ 2 =
        (1 - (2 : ℂ) ^ (-s))⁻¹ * (Complex.exp (∑' p : Nat.Primes, logTerm p)) ^ 2 := by
    rw [eulerCofactor_def, mul_pow, htwo_sq]
  have hprod_rhs := ((htwo_prod.mul hexp_prod).mul hzeta).mul hchi4
  rw [← hcof_sq] at hprod_rhs
  have hsame :
      (fun p : Nat.Primes ↦
        (if (p : ℕ) % 4 = 3 then (1 - (p : ℂ) ^ (-2 * s))⁻¹ else (1 - (p : ℂ) ^ (-s))⁻¹) *
        (if (p : ℕ) % 4 = 3 then (1 - (p : ℂ) ^ (-2 * s))⁻¹ else (1 - (p : ℂ) ^ (-s))⁻¹)) =
      fun p : Nat.Primes ↦
        (if p = p2 then (1 - (2 : ℂ) ^ (-s))⁻¹ else 1) *
          (if (p : ℕ) % 4 = 3 then (1 - (p : ℂ) ^ (-2 * s))⁻¹ else 1) *
          (1 - (p : ℂ) ^ (-s))⁻¹ * (1 - chi4 p * (p : ℂ) ^ (-s))⁻¹ := by
    ext p
    by_cases hp2 : p = p2
    · subst hp2
      change (if (2 : ℕ) % 4 = 3 then (1 - (2 : ℂ) ^ (-2 * s))⁻¹ else (1 - (2 : ℂ) ^ (-s))⁻¹) *
          (if (2 : ℕ) % 4 = 3 then (1 - (2 : ℂ) ^ (-2 * s))⁻¹ else (1 - (2 : ℂ) ^ (-s))⁻¹) =
        (if p2 = p2 then (1 - (2 : ℂ) ^ (-s))⁻¹ else 1) *
          (if (2 : ℕ) % 4 = 3 then (1 - (2 : ℂ) ^ (-2 * s))⁻¹ else 1) *
          (1 - (2 : ℂ) ^ (-s))⁻¹ * (1 - chi4 (2 : ℕ) * (2 : ℂ) ^ (-s))⁻¹
      simp
    · have hpne2 : (p : ℕ) ≠ 2 := fun h ↦ hp2 (Subtype.ext h)
      have hchi : chi4 (p : ℕ) = if (p : ℕ) % 4 = 1 then 1 else -1 := by
        rw [chi4_apply_prime p.prop]; simp only [hpne2, ite_false]
      let q : ℕ := p
      change (if q % 4 = 3 then (1 - (q : ℂ) ^ (-2 * s))⁻¹ else (1 - (q : ℂ) ^ (-s))⁻¹) *
          (if q % 4 = 3 then (1 - (q : ℂ) ^ (-2 * s))⁻¹ else (1 - (q : ℂ) ^ (-s))⁻¹) =
        (if p = p2 then (1 - (2 : ℂ) ^ (-s))⁻¹ else 1) *
          (if q % 4 = 3 then (1 - (q : ℂ) ^ (-2 * s))⁻¹ else 1) *
          (1 - (q : ℂ) ^ (-s))⁻¹ * (1 - chi4 (p : ℕ) * (q : ℂ) ^ (-s))⁻¹
      rw [hchi]
      by_cases hp3 : q % 4 = 3
      · have hp1 : (p : ℕ) % 4 ≠ 1 := by omega
        have hp3' : q % 4 = 3 := hp3
        simp only [hp2, hp3', hp1, ite_false, ite_true, one_mul]
        have h2 : ((q : ℂ) ^ (-s)) ^ 2 = (q : ℂ) ^ (-2 * s) := by
          rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
        have hsq : (1 - (q : ℂ) ^ (-s)) * (1 - (-1 : ℂ) * (q : ℂ) ^ (-s)) =
            1 - (q : ℂ) ^ (-2 * s) := by rw [← h2]; ring
        have hinv : (1 - (q : ℂ) ^ (-s))⁻¹ * (1 - (-1 : ℂ) * (q : ℂ) ^ (-s))⁻¹ =
            (1 - (q : ℂ) ^ (-2 * s))⁻¹ := by rw [← mul_inv, hsq]
        rw [mul_assoc, hinv]
      · rcases p.prop.eq_two_or_odd with h2 | hodd
        · exact absurd h2 hpne2
        · have hp1 : (p : ℕ) % 4 = 1 := by omega
          simp only [hp2, hp3, hp1, ite_false, ite_true]; ring
  rw [← hsame] at hprod_rhs
  rw [pow_two]
  exact hsts_sq.unique hprod_rhs

end SumTwoSquares
