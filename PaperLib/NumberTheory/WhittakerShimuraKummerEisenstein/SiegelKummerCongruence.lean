module

public import PaperLib.NumberTheory.BernoulliPolynomial.ToddDenominator
public import PaperLib.NumberTheory.ModularForms.EisensteinCongruence
public import PaperLib.NumberTheory.UnitaryShimura.QuadIntMod
public import PaperLib.NumberTheory.UnitaryShimura.VolumeFactor
public import PaperLib.NumberTheory.WhittakerShimuraKummerEisenstein.HermitianConeGamma
public import PaperLib.NumberTheory.WhittakerShimuraKummerEisenstein.HolomorphicFourierFormula
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
public import TauCeti.NumberTheory.Padics.PadicIntegers

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.ZetaValues
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.DirichletCharacter.LValues

/-!
# Siegel Eisenstein Period Cancellation, Local Euler Sums, and Mod-$p$ Congruences

This module connects the holomorphic limit Fourier formula of `HolomorphicFourierFormula` to
algebraic $L$-values, local Hermitian Siegel series over `UnitaryShimura.QuadIntMod`, and
$p$-adic integrality / mod-$p$ Eisenstein congruence laws over `ℚ_[p]` and `ℤ_[p]` via
`ModularForm.eisensteinCoeffRat`.

## Main declarations

* `SiegelEisenstein.tsum_int_inv_mul_zpow_eq_two_mul_LFunction`,
  `SiegelEisenstein.LFunction_nat_eq_generalizedBernoulli`: exact relation between integer
  Dirichlet $L$-values $L(\chi^{-1}, k)$, `DirichletCharacter.LFunction`, and generalized Bernoulli
  numbers `DirichletCharacter.generalizedBernoulli`.
* `SiegelEisenstein.unitaryEisensteinArchPeriod`,
  `SiegelEisenstein.siegelEisensteinArchPeriod_div_prod_LFunction_eq`,
  `SiegelEisenstein.shimuraXi_div_prod_LFunction_eq`: exact cancellation of all powers of $\pi$ and
  $\Gamma_n(k)$ when dividing the holomorphic Archimedean factor by
  $\prod_{j=0}^{n-1} L(k - j, \chi_j^{-1})$.
* `SiegelEisenstein.hermitianSiegelPartialSum`,
  `SiegelEisenstein.siegelEisensteinConstTerm`,
  `SiegelEisenstein.siegelEisensteinDivisorCoeff`,
  `SiegelEisenstein.siegelEisensteinConstTerm_mul_eisensteinCoeffRat_eq`: finite local Hermitian
  representation partial sums over `UnitaryShimura.QuadIntMod`, normalized $p$-depleted constant
  terms and divisor coefficients, and exact bridge to `ModularForm.eisensteinCoeffRat`.
* `SiegelEisenstein.unitaryEisensteinPeriodCancel_witness_one`,
  `SiegelEisenstein.unitaryEisensteinPeriodCancel_two_four_eq`,
  `SiegelEisenstein.eisensteinCoeffRat_five_four_witness`: concrete $n = 1$ and $n = 2$
  period-cancellation and mod-$p$ congruence witnesses.

## Source correspondence

* G. Shimura, *Euler Products and Eisenstein Series*, CBMS 93, AMS, 1997;
  M. Harris, J.-S. Li, and C. Skinner, *The Rallis inner product formula and $p$-adic
  $L$-functions*,
  Documenta Math. Extra Vol. (2006), 353–464.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Matrix Set Topology
open scoped ComplexOrder

namespace SiegelEisenstein

/-! ### 1. Dirichlet $L$-values, generalized Bernoulli numbers, and period cancellation -/

section PeriodCancellation

private lemma inv_neg_one_mul_neg_one_zpow_eq_one {N k : ℕ}
    {χ : DirichletCharacter ℂ N} (hχ_par : χ (-1) = (-1 : ℂ) ^ k) :
    χ⁻¹ (-1) * (-1 : ℂ) ^ (-(k : ℤ)) = 1 := by
  have hinv_zmod : Ring.inverse (-1 : ZMod N) = -1 := by
    have h := Ring.inverse_unit (-1 : (ZMod N)ˣ)
    simpa using h
  have hinv_neg : χ⁻¹ (-1) = (-1 : ℂ) ^ k := by
    rw [MulChar.inv_apply, hinv_zmod, hχ_par]
  have hzpow : (-1 : ℂ) ^ (-(k : ℤ)) = ((-1 : ℂ) ^ k)⁻¹ := by
    rw [_root_.zpow_neg, zpow_natCast]
  rw [hinv_neg, hzpow]
  exact mul_inv_cancel₀ (pow_ne_zero k (by norm_num))

/-- Exact relation between the doubly infinite Dirichlet series $\sum_{d \in \mathbb{Z}}
\chi^{-1}(d)\,d^{-k}$ and $2 L(\chi^{-1}, k)$ for $k \ge 2$ and $\chi(-1) = (-1)^k$. -/
theorem tsum_int_inv_mul_zpow_eq_two_mul_LFunction {N k : ℕ} [NeZero N] (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ N} (hχ_par : χ (-1) = (-1 : ℂ) ^ k) :
    ∑' d : ℤ, χ⁻¹ (d : ZMod N) * (d : ℂ) ^ (-(k : ℤ)) =
      2 * DirichletCharacter.LFunction χ⁻¹ k := by
  have hk_re : 1 < ((k : ℕ) : ℂ).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < k)
  rw [DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hk_re]
  change _ = 2 * ∑' n : ℕ, LSeries.term (fun n : ℕ ↦ χ⁻¹ (n : ZMod N)) k n
  have hsumm_L : LSeriesSummable (fun n : ℕ ↦ χ⁻¹ (n : ZMod N)) k :=
    (DirichletCharacter.LSeriesSummable_iff (NeZero.ne N) χ⁻¹).mpr hk_re
  have hsumm_nat : Summable (fun n : ℕ ↦ χ⁻¹ (n : ZMod N) * (n : ℂ) ^ (-(k : ℤ))) := by
    refine hsumm_L.congr fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn
      have hk0 : (-(k : ℤ)) ≠ 0 := by omega
      simp [LSeries.term_zero, _root_.zero_zpow _ hk0]
    · rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, _root_.zpow_neg, zpow_natCast,
        Complex.cpow_natCast]
  have hterm_eq : ∀ m : ℕ,
      χ⁻¹ (((m + 1 : ℕ) : ℤ) : ZMod N) * (((m + 1 : ℕ) : ℤ) : ℂ) ^ (-(k : ℤ)) =
        LSeries.term (fun n : ℕ ↦ χ⁻¹ (n : ZMod N)) k (m + 1) := by
    intro m
    rw [Int.cast_natCast, Int.cast_natCast, LSeries.term_of_ne_zero (Nat.succ_ne_zero m),
      div_eq_mul_inv, _root_.zpow_neg, zpow_natCast, Complex.cpow_natCast]
  have hneg_eq : ∀ m : ℕ,
      χ⁻¹ (Int.negSucc m : ZMod N) * ((Int.negSucc m : ℤ) : ℂ) ^ (-(k : ℤ)) =
        χ⁻¹ ((m + 1 : ℕ) : ZMod N) * ((m + 1 : ℕ) : ℂ) ^ (-(k : ℤ)) := by
    intro m
    have hZ : (Int.negSucc m : ℤ) = -((m + 1 : ℕ) : ℤ) := rfl
    rw [hZ, Int.cast_neg, Int.cast_natCast, Int.cast_neg, Int.cast_natCast]
    have hmul_char : χ⁻¹ (-((m + 1 : ℕ) : ZMod N)) =
        χ⁻¹ (-1) * χ⁻¹ ((m + 1 : ℕ) : ZMod N) := by
      rw [← map_mul]; simp
    have hmul_zpow : (-((m + 1 : ℕ) : ℂ)) ^ (-(k : ℤ)) =
        (-1 : ℂ) ^ (-(k : ℤ)) * ((m + 1 : ℕ) : ℂ) ^ (-(k : ℤ)) := by
      rw [neg_eq_neg_one_mul, mul_zpow]
    rw [hmul_char, hmul_zpow]
    calc (χ⁻¹ (-1) * χ⁻¹ ((m + 1 : ℕ) : ZMod N)) *
          ((-1 : ℂ) ^ (-(k : ℤ)) * ((m + 1 : ℕ) : ℂ) ^ (-(k : ℤ)))
        = (χ⁻¹ (-1) * (-1 : ℂ) ^ (-(k : ℤ))) *
            (χ⁻¹ ((m + 1 : ℕ) : ZMod N) * ((m + 1 : ℕ) : ℂ) ^ (-(k : ℤ))) := by ring
      _ = χ⁻¹ ((m + 1 : ℕ) : ZMod N) * ((m + 1 : ℕ) : ℂ) ^ (-(k : ℤ)) := by
          rw [inv_neg_one_mul_neg_one_zpow_eq_one hχ_par, one_mul]
  have hsumm_neg : Summable (fun m : ℕ ↦
      χ⁻¹ (Int.negSucc m : ZMod N) * ((Int.negSucc m : ℤ) : ℂ) ^ (-(k : ℤ))) := by
    simp_rw [hneg_eq]
    exact (summable_nat_add_iff 1).mpr hsumm_nat
  have hsumm_ofNat : Summable (fun m : ℕ ↦
      χ⁻¹ ((m : ℤ) : ZMod N) * ((m : ℤ) : ℂ) ^ (-(k : ℤ))) := by
    simpa [Int.cast_natCast] using hsumm_nat
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim Int.ofNat Int.negSucc
      invFun := fun z ↦ match z with
        | Int.ofNat n => Sum.inl n
        | Int.negSucc n => Sum.inr n
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun z ↦ by cases z <;> rfl }
  let F : ℕ ⊕ ℕ → ℂ := fun x ↦
    χ⁻¹ ((e x : ℤ) : ZMod N) * ((e x : ℤ) : ℂ) ^ (-(k : ℤ))
  have h1 : Summable (F ∘ Sum.inl) := hsumm_ofNat
  have h2 : Summable (F ∘ Sum.inr) := hsumm_neg
  have hts : ∑' d : ℤ, χ⁻¹ (d : ZMod N) * (d : ℂ) ^ (-(k : ℤ)) =
      (∑' m : ℕ, F (Sum.inl m)) + ∑' m : ℕ, F (Sum.inr m) := by
    rw [← e.tsum_eq]
    exact Summable.tsum_sum h1 h2
  rw [hts]
  have h_pos : (∑' m : ℕ, F (Sum.inl m)) =
      ∑' n : ℕ, LSeries.term (fun n : ℕ ↦ χ⁻¹ (n : ZMod N)) k n := by
    refine tsum_congr fun n ↦ ?_
    change χ⁻¹ ((n : ℤ) : ZMod N) * ((n : ℤ) : ℂ) ^ (-(k : ℤ)) = _
    by_cases hn : n = 0
    · subst hn
      have hk0 : (-(k : ℤ)) ≠ 0 := by omega
      simp [LSeries.term_zero, _root_.zero_zpow _ hk0]
    · cases n with
      | zero => exact absurd rfl hn
      | succ m => exact hterm_eq m
  have h_neg : (∑' m : ℕ, F (Sum.inr m)) =
      ∑' n : ℕ, LSeries.term (fun n : ℕ ↦ χ⁻¹ (n : ZMod N)) k n := by
    rw [hsumm_L.tsum_eq_zero_add, LSeries.term_zero, zero_add]
    refine tsum_congr fun m ↦ ?_
    change χ⁻¹ (Int.negSucc m : ZMod N) * ((Int.negSucc m : ℤ) : ℂ) ^ (-(k : ℤ)) = _
    rw [hneg_eq]
    simpa [Int.cast_natCast] using hterm_eq m
  rw [h_pos, h_neg, two_mul]

/-- Exact evaluation of `DirichletCharacter.LFunction χ⁻¹ k` at integer $k \ge 2$ with parity
$\chi(-1) = (-1)^k$ in terms of `DirichletCharacter.generalizedBernoulli`. -/
theorem LFunction_nat_eq_generalizedBernoulli {N k : ℕ} [NeZero N] (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hχ_par : χ (-1) = (-1 : ℂ) ^ k) :
    DirichletCharacter.LFunction χ⁻¹ k =
      -((-2 * Real.pi * Complex.I) ^ k / (2 * ((k - 1).factorial : ℂ) * (N : ℂ) ^ k) *
        gaussSum χ⁻¹ ZMod.stdAddChar) * (χ.generalizedBernoulli k / k) := by
  have hbern := DirichletCharacter.inv_normalization_mul_tsum_eq_generalizedBernoulli χ hk hχ
  rw [tsum_int_inv_mul_zpow_eq_two_mul_LFunction hk hχ_par] at hbern
  have hg_ne : gaussSum χ⁻¹ ZMod.stdAddChar ≠ 0 :=
    DirichletCharacter.gaussSum_inv_ne_zero_of_isPrimitive hχ (ZMod.isPrimitive_stdAddChar N)
  have hpi_ne : (-2 * (Real.pi : ℂ) * Complex.I) ^ k ≠ 0 :=
    pow_ne_zero k (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have hfac_ne : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hN_ne : (N : ℂ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c : ℂ := 2 * (-2 * Real.pi * Complex.I) ^ k / (((k - 1).factorial : ℂ) * (N : ℂ) ^ k) *
    gaussSum χ⁻¹ ZMod.stdAddChar
  have hc_ne : c ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) hpi_ne) (mul_ne_zero hfac_ne hN_ne)) hg_ne
  have hmul : 2 * DirichletCharacter.LFunction χ⁻¹ k =
    c * (-χ.generalizedBernoulli k / (2 * k)) := by
    calc 2 * DirichletCharacter.LFunction χ⁻¹ k
        = c * (c⁻¹ * (2 * DirichletCharacter.LFunction χ⁻¹ k)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
      _ = c * (-χ.generalizedBernoulli k / (2 * k)) := by rw [hbern]
  calc DirichletCharacter.LFunction χ⁻¹ k
      = (2 * DirichletCharacter.LFunction χ⁻¹ k) / 2 := by ring
    _ = (c * (-χ.generalizedBernoulli k / (2 * k))) / 2 := by rw [hmul]
    _ = -((-2 * Real.pi * Complex.I) ^ k / (2 * ((k - 1).factorial : ℂ) * (N : ℂ) ^ k) *
          gaussSum χ⁻¹ ZMod.stdAddChar) * (χ.generalizedBernoulli k / k) := by
        dsimp only [c]; field_simp [hk_ne, hfac_ne, hN_ne]

/-- Leading Archimedean period factor appearing in `shimuraXi_zero_eq_of_posDef`:
$$
P_n(k) := \frac{2^{-n(n-1)}\,(-2\pi i)^{nk}}{\Gamma_n(k)}.
$$ -/
def unitaryEisensteinArchPeriod (n k : ℕ) : ℂ :=
  ((2 : ℂ) ^ (n * (n - 1)))⁻¹ * (-2 * Real.pi * Complex.I) ^ (n * k) / hermitianGamma n k

/-- Unfolding lemma for `unitaryEisensteinArchPeriod`. -/
theorem unitaryEisensteinArchPeriod_def (n k : ℕ) :
    unitaryEisensteinArchPeriod n k =
      ((2 : ℂ) ^ (n * (n - 1)))⁻¹ * (-2 * Real.pi * Complex.I) ^ (n * k) /
        hermitianGamma n k := by
  unfold unitaryEisensteinArchPeriod
  rfl

@[simp]
theorem unitaryEisensteinArchPeriod_zero (k : ℕ) :
    unitaryEisensteinArchPeriod 0 k = 1 := by
  simp [unitaryEisensteinArchPeriod_def]

private lemma sum_range_sub_eq (n k : ℕ) (hk : n ≤ k) :
    ∑ j ∈ Finset.range n, (k - j) = n * k - n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm : m ≤ k := Nat.le_of_succ_le hk
    rw [Finset.sum_range_succ, ih hm]
    have htri : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
      cases m with
      | zero => simp
      | succ t =>
        rw [show (t + 1 + 1) * (t + 1) = (t + 1) * t + 2 * (t + 1) by ring,
          Nat.add_mul_div_left _ _ (by decide)]
        simp
    have hle1 : m * (m - 1) / 2 ≤ m * k := by
      have : m * (m - 1) / 2 ≤ m * m := by
        calc m * (m - 1) / 2 ≤ m * (m - 1) := Nat.div_le_self _ 2
          _ ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
      exact this.trans (Nat.mul_le_mul_left m hm)
    have hle2 : (m + 1) * m / 2 ≤ (m + 1) * k := by
      have : (m + 1) * m / 2 ≤ (m + 1) * m := Nat.div_le_self _ 2
      exact this.trans (Nat.mul_le_mul_left (m + 1) hm)
    rw [Nat.add_sub_cancel]
    zify [hm, hle1, hle2]
    have htriZ : ((m * (m - 1) / 2 : ℕ) : ℤ) + (m : ℤ) = (((m + 1) * m / 2 : ℕ) : ℤ) := by
      exact_mod_cast htri
    linarith

private lemma prod_range_pow_sub (a : ℂ) (n k : ℕ) :
    ∏ j ∈ Finset.range n, a ^ (k - j) = a ^ ∑ j ∈ Finset.range n, (k - j) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, pow_add]

/-- Factoring the Hermitian Archimedean period `unitaryEisensteinArchPeriod` into a product over
$j = 0, \dots, n - 1$ matching the $L(k - j, \chi_j^{-1})$ periods. -/
theorem unitaryEisensteinArchPeriod_eq_prod {n k : ℕ} (hk : n ≤ k) :
    unitaryEisensteinArchPeriod n k =
      ((2 : ℂ) ^ (n * (n - 1)))⁻¹ * (-2 * Complex.I) ^ (n * (n - 1) / 2) *
        ∏ j ∈ Finset.range n, (-2 * Real.pi * Complex.I) ^ (k - j) /
          ((k - 1 - j).factorial : ℂ) := by
  rw [unitaryEisensteinArchPeriod_def, hermitianGamma_nat_eq n k hk, Finset.prod_div_distrib]
  have hsum := sum_range_sub_eq n k hk
  have htri_le : n * (n - 1) / 2 ≤ n * k := by
    calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ 2
      _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      _ ≤ n * k := Nat.mul_le_mul_left n hk
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfac_ne : (∏ j ∈ Finset.range n, ((k - 1 - j).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod_num : ∏ j ∈ Finset.range n, (-2 * Real.pi * Complex.I) ^ (k - j) =
      (-2 * Complex.I) ^ (n * k - n * (n - 1) / 2) *
        (Real.pi : ℂ) ^ (n * k - n * (n - 1) / 2) := by
    have hsplit : ∀ j : ℕ, (-2 * Real.pi * Complex.I) ^ (k - j) =
        (-2 * Complex.I) ^ (k - j) * (Real.pi : ℂ) ^ (k - j) := fun j ↦ by
      rw [← mul_pow]; congr 1; ring
    simp_rw [hsplit, Finset.prod_mul_distrib, prod_range_pow_sub, hsum]
  have hpi_split : (Real.pi : ℂ) ^ (n * k) =
      (Real.pi : ℂ) ^ (n * (n - 1) / 2) * (Real.pi : ℂ) ^ (n * k - n * (n - 1) / 2) := by
    rw [← pow_add, Nat.add_sub_cancel' htri_le]
  have h2I_split : (-2 * Complex.I) ^ (n * k) =
      (-2 * Complex.I) ^ (n * (n - 1) / 2) * (-2 * Complex.I) ^ (n * k - n * (n - 1) / 2) := by
    rw [← pow_add, Nat.add_sub_cancel' htri_le]
  have hnum_eq : (-2 * Real.pi * Complex.I) ^ (n * k) =
      (-2 * Complex.I) ^ (n * k) * (Real.pi : ℂ) ^ (n * k) := by
    rw [← mul_pow]; congr 1; ring
  rw [hprod_num, hnum_eq, hpi_split, h2I_split]
  have hpi_pow_ne : (Real.pi : ℂ) ^ (n * (n - 1) / 2) ≠ 0 := pow_ne_zero _ hpi_ne
  field_simp [hpi_pow_ne, hfac_ne]

/-- **Exact Hermitian Period Cancellation Theorem**: dividing the holomorphic Archimedean period
`unitaryEisensteinArchPeriod n k` by the normalizing $L$-product
$\prod_{j=0}^{n-1} L(k - j, \chi_j^{-1})$ cancels all powers of $\pi$ and $\Gamma_n(k)$
identically, leaving an algebraic product in generalized Bernoulli numbers and Gauss sums. -/
theorem siegelEisensteinArchPeriod_div_prod_LFunction_eq {n k : ℕ} (hk : n + 1 < k)
    (N : Fin n → ℕ) [∀ j, NeZero (N j)]
    (χ : ∀ j : Fin n, DirichletCharacter ℂ (N j))
    (hprim : ∀ j, (χ j).IsPrimitive)
    (hpar : ∀ j, χ j (-1) = (-1 : ℂ) ^ (k - j.1))
    (hB : ∀ j, (χ j).generalizedBernoulli (k - j.1) ≠ 0) :
    unitaryEisensteinArchPeriod n k /
        (∏ j : Fin n, DirichletCharacter.LFunction (χ j)⁻¹ ((k - j.1 : ℕ) : ℂ)) =
      ((2 : ℂ) ^ (n * (n - 1)))⁻¹ * (-2 * Complex.I) ^ (n * (n - 1) / 2) *
        ∏ j : Fin n, (-(2 : ℂ) * ((k - j.1 : ℕ) : ℂ) * ((N j : ℂ) ^ (k - j.1))) /
          (gaussSum (χ j)⁻¹ ZMod.stdAddChar * (χ j).generalizedBernoulli (k - j.1)) := by
  have hk_le : n ≤ k := by omega
  rw [unitaryEisensteinArchPeriod_eq_prod hk_le]
  have hprod_fin : ∏ j ∈ Finset.range n, (-2 * Real.pi * Complex.I) ^ (k - j) /
        ((k - 1 - j).factorial : ℂ) =
      ∏ j : Fin n, (-2 * Real.pi * Complex.I) ^ (k - j.1) /
        ((k - 1 - j.1).factorial : ℂ) := by
    rw [Fin.prod_univ_eq_prod_range (fun j ↦ (-2 * Real.pi * Complex.I) ^ (k - j) /
      ((k - 1 - j).factorial : ℂ)) n]
  rw [hprod_fin]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hL_eq : ∀ j : Fin n,
      DirichletCharacter.LFunction (χ j)⁻¹ ((k - j.1 : ℕ) : ℂ) =
        -((-2 * Real.pi * Complex.I) ^ (k - j.1) /
            (2 * ((k - j.1 - 1).factorial : ℂ) * (N j : ℂ) ^ (k - j.1)) *
          gaussSum (χ j)⁻¹ ZMod.stdAddChar) * ((χ j).generalizedBernoulli (k - j.1) /
            ((k - j.1 : ℕ) : ℂ)) := by
    intro j
    have hj : 2 ≤ k - j.1 := by have := j.isLt; omega
    exact LFunction_nat_eq_generalizedBernoulli hj (hprim j) (hpar j)
  have hterm_div : ∀ j : Fin n,
      ((-2 * Real.pi * Complex.I) ^ (k - j.1) / ((k - 1 - j.1).factorial : ℂ)) /
        DirichletCharacter.LFunction (χ j)⁻¹ ((k - j.1 : ℕ) : ℂ) =
      (-(2 : ℂ) * ((k - j.1 : ℕ) : ℂ) * ((N j : ℂ) ^ (k - j.1))) /
        (gaussSum (χ j)⁻¹ ZMod.stdAddChar * (χ j).generalizedBernoulli (k - j.1)) := by
    intro j
    have hj : 2 ≤ k - j.1 := by have := j.isLt; omega
    have hsub : k - 1 - j.1 = k - j.1 - 1 := by omega
    rw [hL_eq j, hsub]
    have hfac_ne : ((k - j.1 - 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hN_ne : (N j : ℂ) ^ (k - j.1) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne (N j)))
    have hk_ne : ((k - j.1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2piI_ne : (-2 * Real.pi * Complex.I) ^ (k - j.1) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) hpi_ne) Complex.I_ne_zero)
    have hg_ne : gaussSum (χ j)⁻¹ ZMod.stdAddChar ≠ 0 :=
      DirichletCharacter.gaussSum_inv_ne_zero_of_isPrimitive (hprim j)
        (ZMod.isPrimitive_stdAddChar (N j))
    have hBj_ne : (χ j).generalizedBernoulli (k - j.1) ≠ 0 := hB j
    field_simp [hfac_ne, hN_ne, hk_ne, h2piI_ne, hg_ne, hBj_ne]
  rw [mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ hterm_div j

/-- Direct bridge combining `HolomorphicFourierFormula.shimuraXi_zero_eq_of_posDef` ($k \ge 2n$)
with `siegelEisensteinArchPeriod_div_prod_LFunction_eq`: for $n \ge 2$ and $k \ge 2n$, dividing
$\Xi(I_n, \beta; k, 0)$ by $\prod_{j=0}^{n-1} L(k - j, \chi_j^{-1})$ eliminates $\pi$ and
$\Gamma_n(k)$ completely. -/
theorem shimuraXi_div_prod_LFunction_eq {n k : ℕ} (hn : 2 ≤ n) (hk : 2 * n ≤ k)
    {Y β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)}
    (hY : Y ∈ hermPosDefSet n) (hβ : β ∈ hermPosDefSet n)
    (N : Fin n → ℕ) [∀ j, NeZero (N j)]
    (χ : ∀ j : Fin n, DirichletCharacter ℂ (N j))
    (hprim : ∀ j, (χ j).IsPrimitive)
    (hpar : ∀ j, χ j (-1) = (-1 : ℂ) ^ (k - j.1))
    (hB : ∀ j, (χ j).generalizedBernoulli (k - j.1) ≠ 0) :
    shimuraXi n k 0 Y β /
        (∏ j : Fin n, DirichletCharacter.LFunction (χ j)⁻¹ ((k - j.1 : ℕ) : ℂ)) =
      (((2 : ℂ) ^ (n * (n - 1)))⁻¹ * (-2 * Complex.I) ^ (n * (n - 1) / 2) *
        ∏ j : Fin n, (-(2 : ℂ) * ((k - j.1 : ℕ) : ℂ) * ((N j : ℂ) ^ (k - j.1))) /
          (gaussSum (χ j)⁻¹ ZMod.stdAddChar * (χ j).generalizedBernoulli (k - j.1))) *
        ((β : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n) *
        cexp (-2 * Real.pi * ((β : Matrix (Fin n) (Fin n) ℂ) *
          (Y : Matrix (Fin n) (Fin n) ℂ)).trace) := by
  have hxi := shimuraXi_zero_eq_of_posDef hk hY hβ
  have hk_lt : n + 1 < k := by omega
  have hper := siegelEisensteinArchPeriod_div_prod_LFunction_eq hk_lt N χ hprim hpar hB
  rw [hxi, ← unitaryEisensteinArchPeriod_def]
  calc (unitaryEisensteinArchPeriod n k * ((β : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n) *
          cexp (-2 * Real.pi * ((β : Matrix (Fin n) (Fin n) ℂ) *
            (Y : Matrix (Fin n) (Fin n) ℂ)).trace)) /
          (∏ j : Fin n, DirichletCharacter.LFunction (χ j)⁻¹ ((k - j.1 : ℕ) : ℂ))
      = (unitaryEisensteinArchPeriod n k /
          (∏ j : Fin n, DirichletCharacter.LFunction (χ j)⁻¹ ((k - j.1 : ℕ) : ℂ))) *
          ((β : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n) *
          cexp (-2 * Real.pi * ((β : Matrix (Fin n) (Fin n) ℂ) *
            (Y : Matrix (Fin n) (Fin n) ℂ)).trace) := by ring
    _ = _ := by rw [hper]

/-- Concrete $n = 1$, $k = 2$, $\chi = 1$ period cancellation witness:
$P_1(2) / \zeta(2) = -24$. -/
theorem unitaryEisensteinPeriodCancel_witness_one :
    unitaryEisensteinArchPeriod 1 2 / riemannZeta 2 = -24 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [unitaryEisensteinArchPeriod_def, hermitianGamma_one, riemannZeta_two]
  have hg2 : Complex.Gamma (2 : ℂ) = 1 := by
    have h2 : (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 := by norm_num
    rw [h2, Complex.Gamma_nat_eq_factorial]
    norm_num
  simp only [Nat.sub_self, mul_zero, pow_zero, inv_one, one_mul, Nat.cast_ofNat, hg2, div_one]
  rw [mul_pow, mul_pow, Complex.I_sq]
  field_simp [hpi]
  ring

/-- Concrete $n = 2$, $k = 4$, $D = 4$ ($K = \mathbb{Q}(i)$) period cancellation witness:
$$
\frac{P_2(4)}{L(4, 1) \cdot L(3, \chi_{-4}^{-1})} = 15360.
$$ -/
theorem unitaryEisensteinPeriodCancel_two_four_eq
    (hD4 : Int.IsFundamentalDiscr (-(4 : ℤ))) :
    unitaryEisensteinArchPeriod 2 4 /
        (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)⁻¹ 4 *
          DirichletCharacter.LFunction (UnitaryShimura.quadChar 4 hD4)⁻¹ 3) =
      15360 := by
  let N : Fin 2 → ℕ := fun j ↦ if j.1 = 0 then 1 else 4
  have hN : ∀ j : Fin 2, NeZero (N j) := fun j ↦ by
    fin_cases j <;> exact ⟨by decide⟩
  let χ : ∀ j : Fin 2, DirichletCharacter ℂ (N j) := fun j ↦
    match j with
    | ⟨0, _⟩ => (1 : DirichletCharacter ℂ 1)
    | ⟨1, _⟩ => UnitaryShimura.quadChar 4 hD4
  have hprim : ∀ j : Fin 2, (χ j).IsPrimitive := fun j ↦ by
    fin_cases j
    · exact DirichletCharacter.isPrimitive_one_level_one
    · exact UnitaryShimura.quadChar_isPrimitive 4 hD4
  have hpar : ∀ j : Fin 2, χ j (-1) = (-1 : ℂ) ^ (4 - j.1) := fun j ↦ by
    fin_cases j
    · change (1 : DirichletCharacter ℂ 1) (-1) = (-1 : ℂ) ^ 4
      simp; norm_num
    · change (UnitaryShimura.quadChar 4 hD4) (-1) = (-1 : ℂ) ^ 3
      have hodd : (UnitaryShimura.quadChar 4 hD4) (-1) = -1 := UnitaryShimura.quadChar_odd 4 hD4
      rw [hodd]; norm_num
  have hB0 : (χ 0).generalizedBernoulli 4 = (-1 / 30 : ℚ) := by
    change (1 : DirichletCharacter ℂ 1).generalizedBernoulli 4 = (-1 / 30 : ℚ)
    rw [DirichletCharacter.generalizedBernoulli_modOne]
    norm_num [bernoulli'_four]
  have hB1 : (χ 1).generalizedBernoulli 3 = (3 / 2 : ℚ) := by
    change (UnitaryShimura.quadChar 4 hD4).generalizedBernoulli 3 = (3 / 2 : ℚ)
    rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ (by omega : 2 ≤ 3)]
    have h4 : ((4 : ℕ) : ℂ) ^ (3 - 1) = 16 := by norm_num
    rw [h4]
    have h0 : UnitaryShimura.quadChar 4 hD4 (0 : ZMod 4) = 0 :=
      MulChar.map_nonunit _ (by decide : ¬ IsUnit (0 : ZMod 4))
    have h1 : UnitaryShimura.quadChar 4 hD4 (1 : ZMod 4) = 1 := map_one _
    have h2 : UnitaryShimura.quadChar 4 hD4 (2 : ZMod 4) = 0 :=
      MulChar.map_nonunit _ (by decide : ¬ IsUnit (2 : ZMod 4))
    have h3 : UnitaryShimura.quadChar 4 hD4 (3 : ZMod 4) = -1 := by
      have h3eq : (3 : ZMod 4) = -1 := by decide
      rw [h3eq]
      exact UnitaryShimura.quadChar_odd 4 hD4
    rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hv1 : ((1 : ZMod 4).val : ℚ) = 1 := by decide
    have hv3 : ((3 : ZMod 4).val : ℚ) = 3 := by decide
    have hb3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
    simp only [h0, h1, h2, h3, hv1, hv3]
    simp only [Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self, Polynomial.eval_add,
      Polynomial.eval_monomial, bernoulli_zero, hb3]
    norm_num
  have hB : ∀ j : Fin 2, (χ j).generalizedBernoulli (4 - j.1) ≠ 0 := fun j ↦ by
    fin_cases j
    · change (χ 0).generalizedBernoulli 4 ≠ 0
      rw [hB0]; norm_num
    · change (χ 1).generalizedBernoulli 3 ≠ 0
      rw [hB1]; norm_num
  have hmain := siegelEisensteinArchPeriod_div_prod_LFunction_eq (n := 2) (k := 4) (by omega)
    N χ hprim hpar hB
  rw [Fin.prod_univ_two, Fin.prod_univ_two] at hmain
  simp only [Fin.val_zero, Fin.val_one] at hmain
  have hgauss0 : gaussSum (χ 0)⁻¹ ZMod.stdAddChar = 1 := by
    change gaussSum (1 : DirichletCharacter ℂ 1)⁻¹ ZMod.stdAddChar = 1
    rw [inv_one]
    have h1a : ∀ x : ZMod 1, (1 : DirichletCharacter ℂ 1) x = 1 := fun x ↦ by
      rw [Subsingleton.elim x 1, map_one]
    have h2a : ∀ x : ZMod 1, ZMod.stdAddChar x = 1 := fun x ↦ by
      rw [Subsingleton.elim x (0 : ℤ), ZMod.stdAddChar_coe]; simp
    simp [gaussSum, h1a, h2a]
  have hgauss1 : gaussSum (χ 1)⁻¹ ZMod.stdAddChar = 2 * Complex.I := by
    change gaussSum (UnitaryShimura.quadChar 4 hD4)⁻¹ ZMod.stdAddChar = 2 * Complex.I
    have hinv_eq : (UnitaryShimura.quadChar 4 hD4)⁻¹ = UnitaryShimura.quadChar 4 hD4 := by
      ext a
      have ha := UnitaryShimura.quadChar_isQuadratic 4 hD4 a
      simp only [MulChar.inv_apply]
      rcases ha with h | h | h <;> simp [h]
    rw [hinv_eq, UnitaryShimura.quadChar_gaussSum 4 hD4]
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    push_cast; ring
  change unitaryEisensteinArchPeriod 2 4 /
      (DirichletCharacter.LFunction (χ 0)⁻¹ ((4 - 0 : ℕ) : ℂ) *
        DirichletCharacter.LFunction (χ 1)⁻¹ ((4 - 1 : ℕ) : ℂ)) = 15360
  rw [hmain, hgauss0, hgauss1]
  have hB0' : (χ 0).generalizedBernoulli (4 - 0) = (-1 / 30 : ℚ) := hB0
  have hB1' : (χ 1).generalizedBernoulli (4 - 1) = (3 / 2 : ℚ) := hB1
  have hN0 : (N 0 : ℂ) = 1 := by simp [N]
  have hN1 : (N 1 : ℂ) = 4 := by simp [N]
  rw [hB0', hB1', hN0, hN1]
  norm_num
  field_simp [Complex.I_ne_zero]
  ring

end PeriodCancellation

/-! ### 2. Local Hermitian Siegel series, normalized coefficients, and mod-$p$ congruences -/

section LocalSiegelAndCongruences

/-- Finite level-$N$ partial sum of the local Hermitian Euler series
`UnitaryShimura.hermitianLocalEulerSeries` at $p$ for $A \in M_n(\mathcal{O}_K)$ and
$m \in \mathbb{Z}$. -/
def hermitianSiegelPartialSum {n D : ℕ} (A : Matrix (Fin n) (Fin n) (UnitaryShimura.QuadIntMod D 0))
    (m : ℤ) (p : ℕ) [Fact p.Prime] (N : ℕ) (s : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ ((2 * n - 1 : ℂ) - s)) *
    ∑ ν ∈ Finset.range N,
      (UnitaryShimura.hermitianRepCount
        (A.map (UnitaryShimura.QuadIntMod.modHom D (p ^ ν))) m : ℂ) *
        (p : ℂ) ^ (-(ν : ℂ) * s)

/-- Unfolding lemma for `hermitianSiegelPartialSum`. -/
theorem hermitianSiegelPartialSum_def {n D : ℕ}
    (A : Matrix (Fin n) (Fin n) (UnitaryShimura.QuadIntMod D 0))
    (m : ℤ) (p : ℕ) [Fact p.Prime] (N : ℕ) (s : ℂ) :
    hermitianSiegelPartialSum A m p N s =
      (1 - (p : ℂ) ^ ((2 * n - 1 : ℂ) - s)) *
        ∑ ν ∈ Finset.range N,
          (UnitaryShimura.hermitianRepCount
            (A.map (UnitaryShimura.QuadIntMod.modHom D (p ^ ν))) m : ℂ) *
            (p : ℂ) ^ (-(ν : ℂ) * s) := by
  unfold hermitianSiegelPartialSum
  rfl

@[simp]
theorem hermitianSiegelPartialSum_zero_level {n D : ℕ}
    (A : Matrix (Fin n) (Fin n) (UnitaryShimura.QuadIntMod D 0))
    (m : ℤ) (p : ℕ) [Fact p.Prime] (s : ℂ) :
    hermitianSiegelPartialSum A m p 0 s = 0 := by
  simp [hermitianSiegelPartialSum_def]

/-- Convergence of the finite local Hermitian partial sums `hermitianSiegelPartialSum` to
`UnitaryShimura.hermitianLocalEulerSeries` whenever the series is summable. -/
theorem hermitianSiegelPartialSum_tendsto {n D : ℕ}
    (A : Matrix (Fin n) (Fin n) (UnitaryShimura.QuadIntMod D 0))
    (m : ℤ) (p : ℕ) [Fact p.Prime] (s : ℂ)
    (hsumm : Summable (fun ν : ℕ ↦
      (UnitaryShimura.hermitianRepCount
        (A.map (UnitaryShimura.QuadIntMod.modHom D (p ^ ν))) m : ℂ) *
        (p : ℂ) ^ (-(ν : ℂ) * s))) :
    Tendsto (fun N : ℕ ↦ hermitianSiegelPartialSum A m p N s) atTop
      (𝓝 (UnitaryShimura.hermitianLocalEulerSeries A m p s)) := by
  rw [UnitaryShimura.hermitianLocalEulerSeries_def]
  simp_rw [hermitianSiegelPartialSum_def]
  exact tendsto_const_nhds.mul hsumm.hasSum.tendsto_sum_nat

/-- Normalized $p$-depleted unitary Siegel Eisenstein constant term:
$$
C_{n, k}^{(p)}(\chi_0, \dots, \chi_{n-1})
:= \prod_{j=0}^{n-1} -\left(1 - \chi_j(p)\,p^{k - j - 1}\right)
  \frac{B_{k - j, \chi_j}}{2(k - j)}.
$$ -/
def siegelEisensteinConstTerm (n k p : ℕ) (N : Fin n → ℕ) [∀ j, NeZero (N j)]
    (χ : ∀ j : Fin n, DirichletCharacter ℂ (N j)) : ℂ :=
  ∏ j : Fin n,
    -(1 - (χ j) (p : ZMod (N j)) * (p : ℂ) ^ (k - j.1 - 1)) *
      (χ j).generalizedBernoulli (k - j.1) / (2 * ((k - j.1 : ℕ) : ℂ))

/-- Unfolding lemma for `siegelEisensteinConstTerm`. -/
theorem siegelEisensteinConstTerm_def (n k p : ℕ) (N : Fin n → ℕ) [∀ j, NeZero (N j)]
    (χ : ∀ j : Fin n, DirichletCharacter ℂ (N j)) :
    siegelEisensteinConstTerm n k p N χ =
      ∏ j : Fin n,
        -(1 - (χ j) (p : ZMod (N j)) * (p : ℂ) ^ (k - j.1 - 1)) *
          (χ j).generalizedBernoulli (k - j.1) / (2 * ((k - j.1 : ℕ) : ℂ)) := by
  unfold siegelEisensteinConstTerm
  rfl

@[simp]
theorem siegelEisensteinConstTerm_zero_n (k p : ℕ) (N : Fin 0 → ℕ) [∀ j, NeZero (N j)]
    (χ : ∀ j : Fin 0, DirichletCharacter ℂ (N j)) :
    siegelEisensteinConstTerm 0 k p N χ = 1 := by
  simp [siegelEisensteinConstTerm_def]

/-- Concrete $n = 1$ trivial-character evaluation of `siegelEisensteinConstTerm`:
$C_{1, k}^{(p)}(1) = -(1 - p^{k-1}) \frac{B_k}{2k}$. -/
theorem siegelEisensteinConstTerm_one_triv_eq (k p : ℕ) (hk : 1 ≤ k) :
    siegelEisensteinConstTerm 1 k p (fun _ ↦ 1) (fun _ ↦ 1) =
      -(1 - (p : ℂ) ^ (k - 1)) * (bernoulli k : ℂ) / (2 * (k : ℂ)) := by
  rw [siegelEisensteinConstTerm_def, Fin.prod_univ_one]
  have hB : (1 : DirichletCharacter ℂ 1).generalizedBernoulli k =
      (bernoulli' k : ℂ) := by
    simp [DirichletCharacter.generalizedBernoulli_modOne]
  have h1 : k ≠ 1 → (bernoulli' k : ℂ) = (bernoulli k : ℂ) := by
    intro hne
    rw [bernoulli'_eq_bernoulli k]
    rcases Nat.even_or_odd k with hk_even | hk_odd
    · simp [hk_even.neg_one_pow]
    · simp [bernoulli_eq_zero_of_odd hk_odd (by omega : 1 < k)]
  by_cases hk1 : k = 1
  · subst hk1
    simp [DirichletCharacter.generalizedBernoulli_modOne, bernoulli'_one, bernoulli_one]
  · simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.sub_zero]
    have htriv : (1 : DirichletCharacter ℂ 1) (p : ZMod 1) = 1 := by simp
    rw [htriv, one_mul, hB, h1 hk1]

/-- $p$-depleted divisor-sum Fourier coefficient for weight $k \ge 1$ and index $m \in \mathbb{N}$:
$\sigma_{k-1, \psi}^{(p)}(m) := \sum_{d \mid m,\, p \nmid d} \psi(d)\,d^{k - 1}$. -/
def siegelEisensteinDivisorCoeff (p k m : ℕ) (ψ : ℕ → ℂ) : ℂ :=
  ∑ d ∈ m.divisors.filter (fun d ↦ ¬ p ∣ d), ψ d * (d : ℂ) ^ (k - 1)

/-- Unfolding lemma for `siegelEisensteinDivisorCoeff`. -/
theorem siegelEisensteinDivisorCoeff_def (p k m : ℕ) (ψ : ℕ → ℂ) :
    siegelEisensteinDivisorCoeff p k m ψ =
      ∑ d ∈ m.divisors.filter (fun d ↦ ¬ p ∣ d), ψ d * (d : ℂ) ^ (k - 1) := by
  unfold siegelEisensteinDivisorCoeff
  rfl

@[simp]
theorem siegelEisensteinDivisorCoeff_zero (p k : ℕ) (ψ : ℕ → ℂ) :
    siegelEisensteinDivisorCoeff p k 0 ψ = 0 := by
  simp [siegelEisensteinDivisorCoeff_def]

@[simp]
theorem siegelEisensteinDivisorCoeff_one {p : ℕ} [Fact p.Prime] (k : ℕ) (ψ : ℕ → ℂ) :
    siegelEisensteinDivisorCoeff p k 1 ψ = ψ 1 := by
  rw [siegelEisensteinDivisorCoeff_def]
  have hnp : ¬ p ∣ 1 := Nat.Prime.not_dvd_one Fact.out
  simp [Nat.divisors_one, Finset.filter_singleton, hnp]

/-- When $\psi = 1$ and $p \nmid m$, the $p$-depleted divisor coefficient recovers the classical
divisor power sum $\sigma_{k-1}(m)$. -/
theorem siegelEisensteinDivisorCoeff_one_triv {p k m : ℕ} (hpm : ¬ p ∣ m) :
    siegelEisensteinDivisorCoeff p k m (fun _ ↦ 1) =
      (ArithmeticFunction.sigma (k - 1) m : ℂ) := by
  rw [siegelEisensteinDivisorCoeff_def]
  have hfilt : m.divisors.filter (fun d ↦ ¬ p ∣ d) = m.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, and_iff_left_iff_imp]
    intro hd hpd
    exact hpm (hpd.trans hd.1)
  rw [hfilt, ArithmeticFunction.sigma_apply]
  simp [Nat.cast_sum]

/-- Exact $n = 1$ normalization bridge linking `siegelEisensteinConstTerm`,
`ModularForm.eisensteinCoeffRat`, and `siegelEisensteinDivisorCoeff`: for even $k > 0$,
$m \ge 1$, and $p \nmid m$,
$$
C_{1, k}^{(p)}(1) \cdot a_k(m) = (1 - p^{k - 1})\,\sigma_{k - 1}^{(p)}(m).
$$ -/
theorem siegelEisensteinConstTerm_mul_eisensteinCoeffRat_eq {p k m : ℕ}
    (hk : 0 < k) (hk2 : Even k) (hm : m ≠ 0) (hpm : ¬ p ∣ m) :
    siegelEisensteinConstTerm 1 k p (fun _ ↦ 1) (fun _ ↦ 1) *
        (ModularForm.eisensteinCoeffRat k m : ℂ) =
      (1 - (p : ℂ) ^ (k - 1)) * siegelEisensteinDivisorCoeff p k m (fun _ ↦ 1) := by
  rw [siegelEisensteinConstTerm_one_triv_eq k p hk, ModularForm.eisensteinCoeffRat_of_ne_zero hm,
    siegelEisensteinDivisorCoeff_one_triv hpm]
  have hBk : (bernoulli k : ℂ) ≠ 0 := by
    exact_mod_cast ModularForm.bernoulli_ne_zero_of_even hk hk2
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  push_cast
  field_simp [hBk, hk_ne]

/-- Concrete mod-$5$ bridge witness at $p = 5$, $k = 4$, $m = 1$:
`ModularForm.eisensteinCoeffRat 4 1 = 240`, `‖(ModularForm.eisensteinCoeffRat 4 1 : ℚ_[5])‖ ≤ 5⁻¹`,
and `C_{1, 4}^{(5)}(1) · a_4(1) = (1 - 5^3) σ_3^{(5)}(1)`. -/
theorem eisensteinCoeffRat_five_four_witness {p : ℕ} [Fact p.Prime] (hp : p = 5) :
    ‖(ModularForm.eisensteinCoeffRat 4 1 : ℚ_[p])‖ ≤ (5 : ℝ)⁻¹ ∧
      ModularForm.eisensteinCoeffRat 4 1 = 240 ∧
      siegelEisensteinConstTerm 1 4 p (fun _ ↦ 1) (fun _ ↦ 1) *
          (ModularForm.eisensteinCoeffRat 4 1 : ℂ) =
        (1 - (p : ℂ) ^ 3) * siegelEisensteinDivisorCoeff p 4 1 (fun _ ↦ 1) := by
  subst hp
  refine ⟨?_, ModularForm.eisensteinCoeffRat_four_one, ?_⟩
  · simpa using ModularForm.norm_eisensteinCoeffRat_padic_le_inv (p := 5) (k := 4) (m := 1)
      (by omega) (by decide) (by decide) (by omega)
  · simpa using siegelEisensteinConstTerm_mul_eisensteinCoeffRat_eq (p := 5) (k := 4) (m := 1)
      (by omega) (by decide) (by decide) (by decide)

end LocalSiegelAndCongruences

end SiegelEisenstein
