module

public import PaperLib.NumberTheory.Prime.LeastPrimeAP.Defs
public import PaperLib.NumberTheory.RiemannHypothesis.DirichletQuasi
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.ClassFieldHecke.Linnik.Theorem
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import PaperLib.NumberTheory.LFunctions.DirichletSmoothedExplicit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# Asymptotic Upper Bounds for the Least Prime in an Arithmetic Progression

This module proves the classical unconditional and conditional upper bounds on
`PaperLib.Nat.leastPrimeAP` ($p(n, a)$) and `PaperLib.Nat.maxLeastPrimeAP` ($P(n)$) under
standard Lean axioms:

1. **Linnik's theorem (1944)**: `PaperLib.Nat.exists_linnik_maxLeastPrimeAP_le_rpow` and
   `PaperLib.Nat.exists_linnik_maxLeastPrimeAP_lt_rpow` establish $P(n) \le n^L$ and $P(n) < n^A$
   for all moduli $n \ge 2$ and absolute exponents $L, A > 1$, reusing
   `PaperLib.NumberTheory.ClassFieldHecke.Linnik.Theorem`.
2. **Titchmarsh's conditional GRH theorem (1930)**: assuming
   `DirichletCharacter.ModQuasiRiemannHypothesis` at $\sigma_0 = 1 / 2$ (and in particular under
   `GeneralizedRiemannHypothesis`),
   `PaperLib.Nat.exists_const_maxLeastPrimeAP_le_totient_sq_log_sq_of_modQRH`,
   `PaperLib.Nat.exists_const_maxLeastPrimeAP_le_totient_sq_log_pow_four_of_modQRH`, and
   `PaperLib.Nat.exists_const_maxLeastPrimeAP_le_totient_sq_log_pow_four_of_grh` prove
   $P(n) \le C\,\varphi(n)^2 (\log n)^2$ and $P(n) \le C\,\varphi(n)^2 (\log n)^4$ for all
   $n \ge 2$ via Dirichlet character orthogonality and the Riesz-weighted explicit formula bound
   `DirichletCharacter.exists_norm_weightedTheta_le_of_modQuasiRiemannHypothesis`.
3. **Turán's conditional GRH theorem (1936/37)**: for every $\delta > 0$, combining the
   Riesz-weighted explicit formula with Parseval's $L^2$ identity on
   $(\mathbb{Z}/n\mathbb{Z})^\times$ yields
   `PaperLib.Nat.exists_turan_exceptional_count_le_of_modQRH`, bounding the count of exceptional
   coprime residues $a < n$ with $p(n, a) > n (\log n)^{2 + \delta}$ by
   $C\,\varphi(n) / (\log n)^\delta$, and
   `PaperLib.Nat.turan_exceptional_count_isLittleO_totient_of_grh`, showing that this exceptional
   count is $o(\varphi(n))$ under `GeneralizedRiemannHypothesis`.
4. **Unconditional base-case and sharpness witnesses**:
   `PaperLib.Nat.not_exists_maxLeastPrimeAP_le_rpow_one`,
   `PaperLib.Nat.not_exists_maxLeastPrimeAP_lt_rpow_one`,
   `PaperLib.Nat.not_maxLeastPrimeAP_le_self`,
   `PaperLib.Nat.not_maxLeastPrimeAP_one_le_totient_sq_log_sq`,
   `PaperLib.Nat.maxLeastPrimeAP_two_lt_two_sq`, and
   `PaperLib.Nat.maxLeastPrimeAP_three_lt_three_sq`.

## Main results

- `PaperLib.Nat.exists_linnik_maxLeastPrimeAP_le_rpow`,
  `PaperLib.Nat.exists_linnik_maxLeastPrimeAP_lt_rpow`: unconditional Linnik power bounds on
  `PaperLib.Nat.maxLeastPrimeAP`.
- `PaperLib.Nat.exists_const_maxLeastPrimeAP_le_totient_sq_log_sq_of_modQRH`,
  `PaperLib.Nat.exists_const_maxLeastPrimeAP_le_totient_sq_log_pow_four_of_modQRH`,
  `PaperLib.Nat.exists_const_maxLeastPrimeAP_le_totient_sq_log_pow_four_of_grh`: Titchmarsh's
  conditional bounds $P(n) \ll \varphi(n)^2 (\log n)^2$ and $P(n) \ll \varphi(n)^2 (\log n)^4$.
- `PaperLib.Nat.exists_turan_exceptional_count_le_of_modQRH`,
  `PaperLib.Nat.turan_exceptional_count_isLittleO_totient_of_grh`: Turán's conditional GRH bound
  on exceptional progressions exceeding $n (\log n)^{2 + \delta}$.
- `PaperLib.Nat.not_exists_maxLeastPrimeAP_le_rpow_one`,
  `PaperLib.Nat.not_exists_maxLeastPrimeAP_lt_rpow_one`,
  `PaperLib.Nat.not_maxLeastPrimeAP_le_self`,
  `PaperLib.Nat.not_maxLeastPrimeAP_one_le_totient_sq_log_sq`,
  `PaperLib.Nat.maxLeastPrimeAP_two_lt_two_sq`, `PaperLib.Nat.maxLeastPrimeAP_three_lt_three_sq`:
  unconditional sharpness and small-modulus witnesses.

## References

- Yu. V. Linnik, *On the least prime in an arithmetic progression. I. The basic theorem*, Rec.
  Math. (Mat. Sbornik) N.S. **15** (57) (1944), 139–178.
- E. C. Titchmarsh, *A divisor problem*, Rend. Circ. Mat. Palermo **54** (1930), 414–429.
- P. Turán, *Über die Primzahlen der arithmetischen Progression*, Acta Litt. Sci. Szeged **8**
  (1936/37), 226–235.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge University Press (2006), DOI: `10.1017/cbo9780511618314`.
- D. R. Heath-Brown, *Zero-free regions for Dirichlet $L$-functions, and the least prime in an
  arithmetic progression*, Proc. London Math. Soc. (3) **64** (1992), 265–338,
  DOI: `10.1112/plms/s3-64.2.265`.
-/

public section

open Filter Finset
open scoped Topology

namespace PaperLib.Nat

/-! ### 1. Unconditional Linnik Bounds -/

/-- **Linnik's theorem for `PaperLib.Nat.maxLeastPrimeAP`**: there exists an absolute constant
$L > 1$ such that `maxLeastPrimeAP n ≤ n ^ L` for every modulus $n \ge 2$. -/
theorem exists_linnik_maxLeastPrimeAP_le_rpow :
    ∃ L : ℝ, 1 < L ∧ ∀ n : ℕ, 2 ≤ n → (maxLeastPrimeAP n : ℝ) ≤ (n : ℝ) ^ L := by
  obtain ⟨L, hL, hmain⟩ := _root_.Nat.exists_prime_modEq_le_rpow_of_two_le
  refine ⟨L, hL, fun n hn ↦ ?_⟩
  obtain ⟨a, _, hcop, heq⟩ := exists_coprime_lt_maxLeastPrimeAP_eq (by omega : 0 < n)
  obtain ⟨p, hp, hmod, hle⟩ := hmain hn hcop
  have hle_p : maxLeastPrimeAP n ≤ p := by
    rw [heq]
    exact leastPrimeAP_le_of_prime_modEq hp hmod
  exact (Nat.cast_le.mpr hle_p).trans hle

/-- **Strict-inequality form of Linnik's theorem for `PaperLib.Nat.maxLeastPrimeAP`**: there exists
an absolute constant $A > 1$ such that `maxLeastPrimeAP n < n ^ A` for every modulus $n \ge 2$. -/
theorem exists_linnik_maxLeastPrimeAP_lt_rpow :
    ∃ A : ℝ, 1 < A ∧ ∀ n : ℕ, 2 ≤ n → (maxLeastPrimeAP n : ℝ) < (n : ℝ) ^ A := by
  obtain ⟨L, hL, hbound⟩ := exists_linnik_maxLeastPrimeAP_le_rpow
  refine ⟨L + 1, by linarith, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  exact (hbound n hn).trans_lt (Real.rpow_lt_rpow_of_exponent_lt hn1 (by linarith))

/-! ### 2. Character Orthogonality, Principal-Character Lower Bound, and Parseval -/

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have h : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h

private lemma sum_log_not_coprime_primes_le_log {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ) :
    ∑ p ∈ S.filter (fun p : ℕ ↦ p.Prime ∧ ¬ p.Coprime n), Real.log p ≤ Real.log n := by
  have hsub : S.filter (fun p : ℕ ↦ p.Prime ∧ ¬ p.Coprime n) ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨_, hp_prime, hncop⟩ := Finset.mem_filter.mp hp
    have hdvd : p ∣ n := by
      by_contra hndvd
      exact hncop (hp_prime.coprime_iff_not_dvd.mpr hndvd)
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, by omega⟩
  have hle1 : ∑ p ∈ S.filter (fun p : ℕ ↦ p.Prime ∧ ¬ p.Coprime n), Real.log p ≤
      ∑ p ∈ n.primeFactors, Real.log p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
      Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).one_le)
  have hprod_pos : 0 < ∏ p ∈ n.primeFactors, (p : ℝ) :=
    Finset.prod_pos fun p hp ↦ Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  have hprod_le : (∏ p ∈ n.primeFactors, p) ≤ n :=
    Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hprod_le_real : ∏ p ∈ n.primeFactors, (p : ℝ) ≤ n := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr hprod_le
  rw [← Real.log_prod fun p hp ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero]
    at hle1
  exact hle1.trans (Real.log_le_log hprod_pos hprod_le_real)

private lemma weightedTheta_one_re_ge {n : ℕ} (hn1 : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) :
    Chebyshev.weightedTheta x - Real.log n ≤
      (DirichletCharacter.weightedTheta x (1 : DirichletCharacter ℂ n)).re := by
  classical
  let P : Finset ℕ := (Finset.Iic ⌊x⌋₊).filter Nat.Prime
  rw [DirichletCharacter.weightedTheta_def, Complex.re_sum]
  have hsplit : Chebyshev.weightedTheta x -
      (∑ p ∈ P, (((1 - (p : ℝ) / x : ℝ) : ℂ) * (1 : DirichletCharacter ℂ n) p *
        (Real.log p : ℂ)).re) =
      ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ¬ p.Coprime n),
        (1 - (p : ℝ) / x) * Real.log p := by
    rw [Chebyshev.weightedTheta_def, ← Finset.sum_sub_distrib]
    have hterm : ∀ p ∈ P,
        (1 - (p : ℝ) / x) * Real.log p -
          (((1 - (p : ℝ) / x : ℝ) : ℂ) * (1 : DirichletCharacter ℂ n) p *
            (Real.log p : ℂ)).re =
        if ¬ p.Coprime n then (1 - (p : ℝ) / x) * Real.log p else 0 := by
      intro p _
      split_ifs with hncp
      · have hp_unit : IsUnit (p : ZMod n) := (ZMod.isUnit_iff_coprime p n).mpr hncp
        simp only [MulChar.one_apply hp_unit, mul_one, ← Complex.ofReal_mul,
          Complex.ofReal_re, sub_self]
      · have hp_nunit : ¬ IsUnit (p : ZMod n) := fun hu' ↦
          hncp ((ZMod.isUnit_iff_coprime p n).mp hu')
        simp only [MulChar.map_nonunit _ hp_nunit, mul_zero, zero_mul, Complex.zero_re, sub_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_filter]
  have hbad_le : ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ¬ p.Coprime n),
      (1 - (p : ℝ) / x) * Real.log p ≤ Real.log n := by
    refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
      (sum_log_not_coprime_primes_le_log hn1 (Finset.Iic ⌊x⌋₊))
    obtain ⟨_, hp_prime, _⟩ := Finset.mem_filter.mp hp
    have hw1 : 1 - (p : ℝ) / x ≤ 1 := sub_le_self 1 (by positivity)
    calc (1 - (p : ℝ) / x) * Real.log p ≤ 1 * Real.log p :=
          mul_le_mul_of_nonneg_right hw1
            (Real.log_nonneg (Nat.one_le_cast.mpr hp_prime.one_le))
      _ = Real.log p := one_mul _
  linarith

private lemma sum_char_mul_weightedTheta_eq {n a : ℕ} [NeZero n] (ha : a.Coprime n) (x : ℝ) :
    ∑ χ : DirichletCharacter ℂ n,
        χ ((ZMod.unitOfCoprime a ha)⁻¹ : (ZMod n)ˣ) *
          DirichletCharacter.weightedTheta x χ =
      (((n.totient : ℝ) *
        ∑ p ∈ ((Finset.Iic ⌊x⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ p ≡ a [MOD n]),
          (1 - (p : ℝ) / x) * Real.log p : ℝ) : ℂ) := by
  classical
  let P : Finset ℕ := (Finset.Iic ⌊x⌋₊).filter Nat.Prime
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime a ha
  have hu_coe : (u : ZMod n) = (a : ZMod n) := ZMod.coe_unitOfCoprime a ha
  have hu_inv : ((u⁻¹ : (ZMod n)ˣ) : ZMod n) = (u : ZMod n)⁻¹ := (ZMod.inv_coe_unit u).symm
  simp_rw [DirichletCharacter.weightedTheta_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ p ∈ P,
      (∑ χ : DirichletCharacter ℂ n,
        χ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) *
          (((1 - (p : ℝ) / x : ℝ) : ℂ) * χ p * (Real.log p : ℂ))) =
      if p ≡ a [MOD n] then
        (((n.totient : ℝ) * ((1 - (p : ℝ) / x) * Real.log p) : ℝ) : ℂ)
      else 0 := by
    intro p _
    calc ∑ χ : DirichletCharacter ℂ n,
            χ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) *
              (((1 - (p : ℝ) / x : ℝ) : ℂ) * χ p * (Real.log p : ℂ))
        = (((1 - (p : ℝ) / x : ℝ) : ℂ) * (Real.log p : ℂ)) *
            ∑ χ : DirichletCharacter ℂ n, χ (u : ZMod n)⁻¹ * χ (p : ZMod n) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          rw [hu_inv]
          ring
      _ = (((1 - (p : ℝ) / x : ℝ) : ℂ) * (Real.log p : ℂ)) *
            (if (u : ZMod n) = (p : ZMod n) then (n.totient : ℂ) else 0) := by
          rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit (p : ZMod n)]
      _ = if p ≡ a [MOD n] then
            (((n.totient : ℝ) * ((1 - (p : ℝ) / x) * Real.log p) : ℝ) : ℂ) else 0 := by
          have heq : ((u : ZMod n) = (p : ZMod n)) ↔ p ≡ a [MOD n] := by
            rw [hu_coe, eq_comm, ZMod.natCast_eq_natCast_iff]
          split_ifs with h1 h2 h2
          · push_cast; ring
          · exact absurd (heq.mp h1) h2
          · exact absurd (heq.mpr h2) h1
          · simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Complex.ofReal_sum]

private lemma card_erase_one_dirichlet_le {n : ℕ} [NeZero n]
    [DecidableEq (DirichletCharacter ℂ n)] :
    ((Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1).card ≤ n.totient := by
  have hc1 : ((Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1).card ≤
      (Finset.univ : Finset (DirichletCharacter ℂ n)).card := Finset.card_erase_le
  have hc2 : (Finset.univ : Finset (DirichletCharacter ℂ n)).card = n.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ n]
  exact hc1.trans_eq hc2

private lemma weightedTheta_progression_lower_bound {n a : ℕ} [NeZero n] (hn1 : 1 ≤ n)
    (ha : a.Coprime n) {x C : ℝ} (hC_nn : 0 ≤ C) (hx0 : 0 < x)
    (hwt : ∀ χ : DirichletCharacter ℂ n, χ ≠ 1 →
      ‖DirichletCharacter.weightedTheta x χ‖ ≤ C * x ^ (1 / 2 : ℝ) * Real.log n) :
    Chebyshev.weightedTheta x - Real.log n -
        (n.totient : ℝ) * (C * x ^ (1 / 2 : ℝ) * Real.log n) ≤
      (n.totient : ℝ) *
        ∑ p ∈ ((Finset.Iic ⌊x⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ p ≡ a [MOD n]),
          (1 - (p : ℝ) / x) * Real.log p := by
  classical
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime a ha
  have hre_eq : (n.totient : ℝ) *
        ∑ p ∈ ((Finset.Iic ⌊x⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ p ≡ a [MOD n]),
          (1 - (p : ℝ) / x) * Real.log p =
      ((1 : DirichletCharacter ℂ n) ((u⁻¹ : (ZMod n)ˣ) : ZMod n) *
        DirichletCharacter.weightedTheta x (1 : DirichletCharacter ℂ n)).re +
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1,
        (χ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * DirichletCharacter.weightedTheta x χ).re := by
    have hre := congrArg Complex.re (sum_char_mul_weightedTheta_eq ha x)
    rw [Complex.ofReal_re, Complex.re_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ n))] at hre
    exact hre.symm
  have hprinc : Chebyshev.weightedTheta x - Real.log n ≤
      ((1 : DirichletCharacter ℂ n) ((u⁻¹ : (ZMod n)ˣ) : ZMod n) *
        DirichletCharacter.weightedTheta x (1 : DirichletCharacter ℂ n)).re := by
    rw [MulChar.one_apply_coe u⁻¹, one_mul]
    exact weightedTheta_one_re_ge hn1 hx0
  have hnonprinc : -((n.totient : ℝ) * (C * x ^ (1 / 2 : ℝ) * Real.log n)) ≤
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1,
        (χ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * DirichletCharacter.weightedTheta x χ).re := by
    have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    have hx_nn : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
    have hterm : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1,
        -(C * x ^ (1 / 2 : ℝ) * Real.log n) ≤
          (χ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * DirichletCharacter.weightedTheta x χ).re := by
      intro χ hχ
      have hnorm : ‖χ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) *
          DirichletCharacter.weightedTheta x χ‖ ≤ C * x ^ (1 / 2 : ℝ) * Real.log n := by
        rw [norm_mul]
        calc ‖χ ((u⁻¹ : (ZMod n)ˣ) : ZMod n)‖ * ‖DirichletCharacter.weightedTheta x χ‖
            ≤ 1 * (C * x ^ (1 / 2 : ℝ) * Real.log n) :=
              mul_le_mul (χ.norm_le_one _)
                (hwt χ (Finset.mem_erase.mp hχ).1) (norm_nonneg _) zero_le_one
          _ = C * x ^ (1 / 2 : ℝ) * Real.log n := one_mul _
      linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)).1]
    have hcard : (((Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1).card : ℝ) ≤
        n.totient := by
      exact_mod_cast (card_erase_one_dirichlet_le (n := n))
    have hC_prod_nn : 0 ≤ C * x ^ (1 / 2 : ℝ) * Real.log n :=
      mul_nonneg (mul_nonneg hC_nn hx_nn) hlogn_nn
    calc -((n.totient : ℝ) * (C * x ^ (1 / 2 : ℝ) * Real.log n))
        ≤ -((((Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1).card : ℝ) *
            (C * x ^ (1 / 2 : ℝ) * Real.log n)) :=
          neg_le_neg (mul_le_mul_of_nonneg_right hcard hC_prod_nn)
      _ = ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1,
            -(C * x ^ (1 / 2 : ℝ) * Real.log n) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1,
            (χ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * DirichletCharacter.weightedTheta x χ).re :=
          Finset.sum_le_sum hterm
  linarith

private lemma dirichlet_unit_inv_eq {n : ℕ} (χ : DirichletCharacter ℂ n) (u : (ZMod n)ˣ) :
    χ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) = χ⁻¹ (u : ZMod n) := by
  have hmul : χ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * χ (u : ZMod n) = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, MulChar.map_one]
  rw [MulChar.inv_apply_eq_inv']
  exact eq_inv_of_mul_eq_one_left hmul

private lemma star_dirichlet_unit_inv_eq {n : ℕ} (χ : DirichletCharacter ℂ n) (u : (ZMod n)ˣ) :
    star (χ ((u⁻¹ : (ZMod n)ˣ) : ZMod n)) = χ (u : ZMod n) := by
  rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
  have hmul : χ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * χ (u : ZMod n) = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, MulChar.map_one]
  exact inv_eq_of_mul_eq_one_right hmul

private lemma sum_units_norm_sum_sq {n : ℕ} [NeZero n]
    (T : Finset (DirichletCharacter ℂ n)) (f : DirichletCharacter ℂ n → ℂ) :
    ∑ u : (ZMod n)ˣ, ‖∑ χ ∈ T, χ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * f χ‖ ^ 2 =
      (n.totient : ℝ) * ∑ χ ∈ T, ‖f χ‖ ^ 2 := by
  classical
  have horth : ∀ χ ψ : DirichletCharacter ℂ n,
      ∑ u : (ZMod n)ˣ, (χ⁻¹ * ψ) (u : ZMod n) = if χ = ψ then (n.totient : ℂ) else 0 := by
    intro χ ψ
    have hsum : ∑ u : (ZMod n)ˣ, (χ⁻¹ * ψ) (u : ZMod n) = ∑ x : ZMod n, (χ⁻¹ * ψ) x := by
      have hsub : Finset.univ.map ⟨((↑) : (ZMod n)ˣ → ZMod n), Units.val_injective⟩ ⊆
          (Finset.univ : Finset (ZMod n)) := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_map]; rfl
      · intro x _ hx
        rw [Finset.mem_map] at hx
        have hnu : ¬ IsUnit x := fun hu ↦ hx ⟨hu.unit, Finset.mem_univ _, rfl⟩
        exact MulChar.map_nonunit _ hnu
    rw [hsum]
    split_ifs with h
    · subst h
      rw [inv_mul_cancel, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
    · exact MulChar.sum_eq_zero_of_ne_one (inv_mul_eq_one.not.mpr h)
  have hnormSq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm, starRingEnd_apply]
  have hC :
      (((∑ u : (ZMod n)ˣ, ‖∑ χ ∈ T, χ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * f χ‖ ^ 2 : ℝ) : ℂ)) =
      (((n.totient : ℝ) * ∑ χ ∈ T, ‖f χ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    calc ∑ u : (ZMod n)ˣ,
            ((‖∑ χ ∈ T, χ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * f χ‖ ^ 2 : ℝ) : ℂ)
        = ∑ u : (ZMod n)ˣ,
            (∑ χ ∈ T, χ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * f χ) *
              star (∑ ψ ∈ T, ψ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * f ψ) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [hnormSq]
      _ = ∑ u : (ZMod n)ˣ, ∑ χ ∈ T, ∑ ψ ∈ T,
            (χ⁻¹ * ψ) (u : ZMod n) * (f χ * star (f ψ)) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ψ _ ↦ ?_
          rw [star_mul', star_dirichlet_unit_inv_eq, dirichlet_unit_inv_eq, MulChar.mul_apply]
          ring
      _ = ∑ χ ∈ T, ∑ ψ ∈ T,
            (∑ u : (ZMod n)ˣ, (χ⁻¹ * ψ) (u : ZMod n)) * (f χ * star (f ψ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ψ _ ↦ ?_
          rw [Finset.sum_mul]
      _ = ∑ χ ∈ T, (n.totient : ℂ) * (f χ * star (f χ)) := by
          refine Finset.sum_congr rfl fun χ hχ ↦ ?_
          rw [Finset.sum_eq_single χ]
          · rw [horth χ χ, ite_eq_left rfl]
          · intro ψ _ hψ
            rw [horth χ ψ, ite_eq_right (Ne.symm hψ), zero_mul]
          · intro hnot
            exact absurd hχ hnot
      _ = (((n.totient : ℝ) * ∑ χ ∈ T, ‖f χ‖ ^ 2 : ℝ) : ℂ) := by
          rw [← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_sum]
          congr 1
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          rw [← hnormSq]
  exact Complex.ofReal_inj.mp hC

/-! ### 3. Titchmarsh's Conditional GRH Theorem (1930) -/

/-- **Titchmarsh's conditional GRH theorem (1930)** in $\varphi(n)^2 (\log n)^2$ form under
`DirichletCharacter.ModQuasiRiemannHypothesis`: there exists an absolute constant $C > 0$ such
that for every modulus $n \ge 2$ satisfying `ModQuasiRiemannHypothesis n (1 / 2)`,
`maxLeastPrimeAP n ≤ C * (n.totient : ℝ) ^ 2 * (Real.log n) ^ 2`. -/
theorem exists_const_maxLeastPrimeAP_le_totient_sq_log_sq_of_modQRH :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], 2 ≤ n →
      DirichletCharacter.ModQuasiRiemannHypothesis n (1 / 2) →
      (maxLeastPrimeAP n : ℝ) ≤ C * (n.totient : ℝ) ^ 2 * (Real.log n) ^ 2 := by
  classical
  obtain ⟨C₀, hC₀_pos, hwt⟩ :=
    DirichletCharacter.exists_norm_weightedTheta_le_of_modQuasiRiemannHypothesis
      (σ₀ := 1 / 2) le_rfl (by norm_num)
  obtain ⟨X₀, hX₀_ge, hw_lo⟩ := Chebyshev.exists_weightedTheta_ge_quarter_self
  let K : ℝ := max X₀ ((4 * (C₀ + 1) + 1) ^ 2)
  have hK_pos : 0 < K := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let C : ℝ := max K (3 / (Real.log 2) ^ 2)
  have hC_pos : 0 < C := lt_of_lt_of_le hK_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun n _ hn2 hQRH ↦ ?_⟩
  rcases eq_or_lt_of_le hn2 with rfl | hn3
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_sq_pos : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos hlog2_pos
    rw [maxLeastPrimeAP_two]
    norm_num
    calc (3 : ℝ) = (3 / (Real.log 2) ^ 2) * (Real.log 2) ^ 2 := by
          field_simp [hlog2_sq_pos.ne']
      _ ≤ C * (Real.log 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hlog2_sq_pos.le
  · have hφ1 : (1 : ℝ) ≤ (n.totient : ℝ) :=
      Nat.one_le_cast.mpr (Nat.totient_pos.mpr (by omega))
    have hlog3_lt_n : (1 : ℝ) < Real.log n :=
      one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
    let x : ℝ := K * (n.totient : ℝ) ^ 2 * (Real.log n) ^ 2
    have hx_ge_K : K ≤ x := by
      have hφ_sq : 1 ≤ (n.totient : ℝ) ^ 2 := by nlinarith
      have hlog_sq : 1 ≤ (Real.log n) ^ 2 := by nlinarith
      have h1 : 1 ≤ (n.totient : ℝ) ^ 2 * (Real.log n) ^ 2 := by nlinarith
      calc K = K * 1 := (mul_one K).symm
        _ ≤ K * ((n.totient : ℝ) ^ 2 * (Real.log n) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hK_pos.le
        _ = x := by ring
    have hx_X₀ : X₀ ≤ x := (le_max_left _ _).trans hx_ge_K
    have hx2 : 2 ≤ x := hX₀_ge.trans hx_X₀
    have hx_pos : 0 < x := by linarith
    obtain ⟨a, _, ha_cop, heq⟩ := exists_coprime_lt_maxLeastPrimeAP_eq (by omega : 0 < n)
    let P : Finset ℕ := (Finset.Iic ⌊x⌋₊).filter Nat.Prime
    let P_mod : Finset ℕ := P.filter (fun p : ℕ ↦ p ≡ a [MOD n])
    let S : ℝ := ∑ p ∈ P_mod, (1 - (p : ℝ) / x) * Real.log p
    have h_orth := weightedTheta_progression_lower_bound (by omega) ha_cop hC₀_pos.le hx_pos
      (fun χ hχ ↦ hwt n hn3 hQRH χ hχ x hx2)
    have hx_half_eq : x ^ (1 / 2 : ℝ) = Real.sqrt K * (n.totient : ℝ) * Real.log n := by
      dsimp only [x]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith)]
    have hsqrtK_gt : 4 * (C₀ + 1) < Real.sqrt K := by
      have h1 : (4 * (C₀ + 1) + 1) ^ 2 ≤ K := le_max_right _ _
      have h2 : 4 * (C₀ + 1) + 1 ≤ Real.sqrt K := Real.le_sqrt_of_sq_le h1
      linarith
    have hx_half_ge1 : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have herr_bd : Real.log n + (n.totient : ℝ) * (C₀ * x ^ (1 / 2 : ℝ) * Real.log n) ≤
        (C₀ + 1) * (n.totient : ℝ) * Real.log n * x ^ (1 / 2 : ℝ) := by
      have hlog_le : Real.log n ≤ (n.totient : ℝ) * Real.log n * x ^ (1 / 2 : ℝ) := by
        have hmul : 1 ≤ (n.totient : ℝ) * x ^ (1 / 2 : ℝ) := by nlinarith
        calc Real.log n = 1 * Real.log n := (one_mul _).symm
          _ ≤ ((n.totient : ℝ) * x ^ (1 / 2 : ℝ)) * Real.log n :=
              mul_le_mul_of_nonneg_right hmul (by linarith)
          _ = (n.totient : ℝ) * Real.log n * x ^ (1 / 2 : ℝ) := by ring
      linarith
    have hmain_gt : (C₀ + 1) * (n.totient : ℝ) * Real.log n * x ^ (1 / 2 : ℝ) < x / 4 := by
      have hx_split : x / 4 =
          (Real.sqrt K / 4) * (n.totient : ℝ) * Real.log n * x ^ (1 / 2 : ℝ) := by
        calc x / 4 = (x ^ (1 / 2 : ℝ) / 4) * x ^ (1 / 2 : ℝ) := by
              rw [div_mul_eq_mul_div, ← Real.rpow_add hx_pos]
              norm_num
          _ = (Real.sqrt K / 4) * (n.totient : ℝ) * Real.log n * x ^ (1 / 2 : ℝ) := by
              rw [hx_half_eq]; ring
      rw [hx_split]
      have hcoeff : C₀ + 1 < Real.sqrt K / 4 := by linarith
      exact mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_right hcoeff (by linarith)) (by linarith))
        (by positivity)
    have hS_pos_mul : 0 < (n.totient : ℝ) * S := by
      have hmain_lo : x / 4 ≤ Chebyshev.weightedTheta x := hw_lo x hx_X₀
      linarith
    have hS_ne : S ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hS_pos_mul; exact lt_irrefl 0 hS_pos_mul
    obtain ⟨p, hp_mem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS_ne
    obtain ⟨hpP, hp_mod⟩ := Finset.mem_filter.mp hp_mem
    obtain ⟨hp_iic, hp_prime⟩ := Finset.mem_filter.mp hpP
    have hp_le_x : (p : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Iic.mp hp_iic)).trans (Nat.floor_le hx_pos.le)
    have hmax_le_p : maxLeastPrimeAP n ≤ p := by
      rw [heq]
      exact leastPrimeAP_le_of_prime_modEq hp_prime hp_mod
    calc (maxLeastPrimeAP n : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hmax_le_p
      _ ≤ x := hp_le_x
      _ ≤ C * (n.totient : ℝ) ^ 2 * (Real.log n) ^ 2 := by
          dsimp only [x]
          have hKC : K ≤ C := le_max_left _ _
          gcongr

/-- **Titchmarsh's conditional GRH theorem (1930)** in $\varphi(n)^2 (\log n)^4$ form under
`DirichletCharacter.ModQuasiRiemannHypothesis`: there exists an absolute constant $C > 0$ such
that for every modulus $n \ge 2$ satisfying `ModQuasiRiemannHypothesis n (1 / 2)`,
`maxLeastPrimeAP n ≤ C * (n.totient : ℝ) ^ 2 * (Real.log n) ^ 4`. -/
theorem exists_const_maxLeastPrimeAP_le_totient_sq_log_pow_four_of_modQRH :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], 2 ≤ n →
      DirichletCharacter.ModQuasiRiemannHypothesis n (1 / 2) →
      (maxLeastPrimeAP n : ℝ) ≤ C * (n.totient : ℝ) ^ 2 * (Real.log n) ^ 4 := by
  obtain ⟨C₁, hC₁_pos, hbound⟩ := exists_const_maxLeastPrimeAP_le_totient_sq_log_sq_of_modQRH
  let C : ℝ := max C₁ (C₁ / (Real.log 2) ^ 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun n _ hn2 hQRH ↦ ?_⟩
  have hsq := hbound n hn2 hQRH
  rcases eq_or_lt_of_le hn2 with rfl | hn3
  · have hlog2_sq_pos : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos hlog2_pos
    calc (maxLeastPrimeAP 2 : ℝ)
        ≤ C₁ * ((2 : ℕ).totient : ℝ) ^ 2 * (Real.log 2) ^ 2 := hsq
      _ = (C₁ / (Real.log 2) ^ 2) * ((2 : ℕ).totient : ℝ) ^ 2 * (Real.log 2) ^ 4 := by
          field_simp [hlog2_sq_pos.ne']
      _ ≤ C * ((2 : ℕ).totient : ℝ) ^ 2 * (Real.log 2) ^ 4 := by
          gcongr
          exact le_max_right _ _
  · have hlogn_gt1 : (1 : ℝ) < Real.log n :=
      one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
    have hlogn_sq_ge1 : (1 : ℝ) ≤ (Real.log n) ^ 2 := by nlinarith
    calc (maxLeastPrimeAP n : ℝ)
        ≤ C₁ * (n.totient : ℝ) ^ 2 * (Real.log n) ^ 2 := hsq
      _ ≤ C * (n.totient : ℝ) ^ 2 * ((Real.log n) ^ 2 * (Real.log n) ^ 2) := by
          have hC₁_le : C₁ ≤ C := le_max_left _ _
          have hpow : (Real.log n) ^ 2 ≤ (Real.log n) ^ 2 * (Real.log n) ^ 2 :=
            le_mul_of_one_le_right (sq_nonneg _) hlogn_sq_ge1
          gcongr
      _ = C * (n.totient : ℝ) ^ 2 * (Real.log n) ^ 4 := by ring

/-- **Titchmarsh's conditional GRH theorem (1930)** under `GeneralizedRiemannHypothesis`: there
exists an absolute constant $C > 0$ such that `maxLeastPrimeAP n ≤ C * φ(n)^2 * (log n)^4` for
every modulus $n \ge 2$. -/
theorem exists_const_maxLeastPrimeAP_le_totient_sq_log_pow_four_of_grh
    (hGRH : GeneralizedRiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (maxLeastPrimeAP n : ℝ) ≤ C * (n.totient : ℝ) ^ 2 * (Real.log n) ^ 4 := by
  obtain ⟨C, hC_pos, hmod⟩ := exists_const_maxLeastPrimeAP_le_totient_sq_log_pow_four_of_modQRH
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  have : NeZero n := ⟨by omega⟩
  exact hmod n hn (hGRH.modQuasiRiemannHypothesis n le_rfl)

/-! ### 4. Turán's Conditional GRH Theorem (1936/37) -/

/-- **Turán's conditional GRH theorem (1936/37)** under
`DirichletCharacter.ModQuasiRiemannHypothesis`: for every $\delta > 0$, there exist $C > 0$ and
$N_0 \ge 3$ such that for every modulus $n \ge N_0$ satisfying
`ModQuasiRiemannHypothesis n (1 / 2)`, the number of coprime residue classes $a < n$ with
`leastPrimeAP n a > n * (Real.log n) ^ (2 + δ)` is at most $C\,\varphi(n) / (\log n)^\delta$. -/
theorem exists_turan_exceptional_count_le_of_modQRH :
    ∀ {δ : ℝ}, 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ (n : ℕ) [NeZero n], N₀ ≤ n →
        DirichletCharacter.ModQuasiRiemannHypothesis n (1 / 2) →
        (((Finset.range n).filter
          (fun a ↦ a.Coprime n ∧
            (n : ℝ) * (Real.log n) ^ (2 + δ) < (leastPrimeAP n a : ℝ))).card : ℝ) ≤
          C * (n.totient : ℝ) / (Real.log n) ^ δ := by
  classical
  intro δ hδ
  obtain ⟨C₀, hC₀_pos, hwt⟩ :=
    DirichletCharacter.exists_norm_weightedTheta_le_of_modQuasiRiemannHypothesis
      (σ₀ := 1 / 2) le_rfl (by norm_num)
  obtain ⟨X₀, hX₀_ge, hw_lo⟩ := Chebyshev.exists_weightedTheta_ge_quarter_self
  let N₀ : ℕ := max 8 ⌈X₀⌉₊
  refine ⟨64 * C₀ ^ 2, by positivity, N₀, le_trans (by decide : 3 ≤ 8) (le_max_left _ _),
    fun n _ hnN₀ hQRH ↦ ?_⟩
  have hn8 : 8 ≤ n := (le_max_left _ _).trans hnN₀
  have hn3 : 3 ≤ n := by omega
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hn_X₀ : X₀ ≤ (n : ℝ) :=
    (Nat.le_ceil X₀).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hnN₀))
  have hlogn_gt1 : (1 : ℝ) < Real.log n :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
  have hlogn_pos : 0 < Real.log n := by linarith
  let x : ℝ := (n : ℝ) * (Real.log n) ^ (2 + δ)
  have hlogpow_ge_log : Real.log n ≤ (Real.log n) ^ (2 + δ) := by
    conv_lhs => rw [← Real.rpow_one (Real.log n)]
    exact Real.rpow_le_rpow_of_exponent_le hlogn_gt1.le (by linarith)
  have hlogpow_ge1 : 1 ≤ (Real.log n) ^ (2 + δ) := hlogn_gt1.le.trans hlogpow_ge_log
  have hx_ge_n : (n : ℝ) ≤ x := le_mul_of_one_le_right hn_pos.le hlogpow_ge1
  have hx_X₀ : X₀ ≤ x := hn_X₀.trans hx_ge_n
  have hx2 : 2 ≤ x := hX₀_ge.trans hx_X₀
  have hx_pos : 0 < x := by linarith
  have h8log_le_x : 8 * Real.log n ≤ x := by
    calc 8 * Real.log n ≤ (n : ℝ) * Real.log n :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hn8) hlogn_pos.le
      _ ≤ (n : ℝ) * (Real.log n) ^ (2 + δ) :=
          mul_le_mul_of_nonneg_left hlogpow_ge_log hn_pos.le
      _ = x := rfl
  let E : Finset ℕ := (Finset.range n).filter
    (fun a ↦ a.Coprime n ∧ x < (leastPrimeAP n a : ℝ))
  let T : Finset (DirichletCharacter ℂ n) :=
    (Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1
  let err (u : (ZMod n)ˣ) : ℂ :=
    ∑ χ ∈ T, χ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * DirichletCharacter.weightedTheta x χ
  let toUnit (a : ℕ) : (ZMod n)ˣ :=
    if h : a.Coprime n then ZMod.unitOfCoprime a h else 1
  have ha_lower : ∀ a ∈ E, (x / 8) ^ 2 ≤ ‖err (toUnit a)‖ ^ 2 := by
    intro a ha
    have ha_mem := Finset.mem_filter.mp ha
    have ha_cop : a.Coprime n := ha_mem.2.1
    have ha_gt : x < (leastPrimeAP n a : ℝ) := ha_mem.2.2
    let u : (ZMod n)ˣ := ZMod.unitOfCoprime a ha_cop
    have hu_eq : toUnit a = u := dite_eq_left ha_cop
    have hP_empty :
        ((Finset.Iic ⌊x⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ p ≡ a [MOD n]) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨hpP, hp_mod⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_iic, hp_prime⟩ := Finset.mem_filter.mp hpP
      have hp_le_x : (p : ℝ) ≤ x :=
        (Nat.cast_le.mpr (Finset.mem_Iic.mp hp_iic)).trans (Nat.floor_le hx_pos.le)
      have hleast_le : (leastPrimeAP n a : ℝ) ≤ (p : ℝ) :=
        Nat.cast_le.mpr (leastPrimeAP_le_of_prime_modEq hp_prime hp_mod)
      linarith [ha_gt]
    have hsum0 := sum_char_mul_weightedTheta_eq ha_cop x
    rw [hP_empty, Finset.sum_empty, mul_zero, Complex.ofReal_zero] at hsum0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ n))] at hsum0
    have h1 : (1 : DirichletCharacter ℂ n) ((u⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 :=
      MulChar.one_apply_coe u⁻¹
    rw [h1, one_mul] at hsum0
    have herr_eq :
        err (toUnit a) = -DirichletCharacter.weightedTheta x (1 : DirichletCharacter ℂ n) := by
      rw [hu_eq]
      exact eq_neg_of_add_eq_zero_right hsum0
    have hre_ge : x / 8 ≤
        (DirichletCharacter.weightedTheta x (1 : DirichletCharacter ℂ n)).re := by
      have h1 := weightedTheta_one_re_ge (by omega : 1 ≤ n) hx_pos
      have h2 := hw_lo x hx_X₀
      linarith
    have hnorm_ge : x / 8 ≤ ‖err (toUnit a)‖ := by
      rw [herr_eq, norm_neg]
      exact hre_ge.trans (Complex.re_le_norm _)
    exact pow_le_pow_left₀ (by positivity) hnorm_ge 2
  have hinj : Set.InjOn toUnit E := by
    intro a₁ ha₁ a₂ ha₂ heq
    have ha₁_mem := Finset.mem_filter.mp ha₁
    have ha₂_mem := Finset.mem_filter.mp ha₂
    have ha₁_lt : a₁ < n := Finset.mem_range.mp ha₁_mem.1
    have ha₂_lt : a₂ < n := Finset.mem_range.mp ha₂_mem.1
    have hcoe : ((toUnit a₁ : (ZMod n)ˣ) : ZMod n) = ((toUnit a₂ : (ZMod n)ˣ) : ZMod n) :=
      congrArg Units.val heq
    dsimp only [toUnit] at hcoe
    rw [dite_eq_left ha₁_mem.2.1, dite_eq_left ha₂_mem.2.1, ZMod.coe_unitOfCoprime,
      ZMod.coe_unitOfCoprime, ZMod.natCast_eq_natCast_iff] at hcoe
    change a₁ % n = a₂ % n at hcoe
    rwa [Nat.mod_eq_of_lt ha₁_lt, Nat.mod_eq_of_lt ha₂_lt] at hcoe
  have hsum_lo : (E.card : ℝ) * (x / 8) ^ 2 ≤ ∑ u : (ZMod n)ˣ, ‖err u‖ ^ 2 := by
    have h1 : (E.card : ℝ) * (x / 8) ^ 2 = ∑ _a ∈ E, (x / 8) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ _a ∈ E, (x / 8) ^ 2 ≤ ∑ a ∈ E, ‖err (toUnit a)‖ ^ 2 :=
      Finset.sum_le_sum fun a ha ↦ ha_lower a ha
    have h3 : ∑ a ∈ E, ‖err (toUnit a)‖ ^ 2 = ∑ u ∈ E.image toUnit, ‖err u‖ ^ 2 :=
      (Finset.sum_image (f := fun u ↦ ‖err u‖ ^ 2) fun a₁ ha₁ a₂ ha₂ h ↦ hinj ha₁ ha₂ h).symm
    have h4 : ∑ u ∈ E.image toUnit, ‖err u‖ ^ 2 ≤ ∑ u : (ZMod n)ˣ, ‖err u‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun u ↦ sq_nonneg _
    linarith
  have hparseval : ∑ u : (ZMod n)ˣ, ‖err u‖ ^ 2 =
      (n.totient : ℝ) * ∑ χ ∈ T, ‖DirichletCharacter.weightedTheta x χ‖ ^ 2 :=
    sum_units_norm_sum_sq T (DirichletCharacter.weightedTheta x)
  have hterm_hi : ∀ χ ∈ T,
      ‖DirichletCharacter.weightedTheta x χ‖ ^ 2 ≤ C₀ ^ 2 * x * (Real.log n) ^ 2 := by
    intro χ hχ
    have hχ_ne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
    have hbd := hwt n hn3 hQRH χ hχ_ne x hx2
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hbd 2
    have hx_sq : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      norm_num
    calc ‖DirichletCharacter.weightedTheta x χ‖ ^ 2
        ≤ (C₀ * x ^ (1 / 2 : ℝ) * Real.log n) ^ 2 := hsq
      _ = C₀ ^ 2 * (x ^ (1 / 2 : ℝ)) ^ 2 * (Real.log n) ^ 2 := by ring
      _ = C₀ ^ 2 * x * (Real.log n) ^ 2 := by rw [hx_sq]
  have hsum_hi : ∑ u : (ZMod n)ˣ, ‖err u‖ ^ 2 ≤
      (n.totient : ℝ) ^ 2 * C₀ ^ 2 * x * (Real.log n) ^ 2 := by
    rw [hparseval]
    have hT_sum : ∑ χ ∈ T, ‖DirichletCharacter.weightedTheta x χ‖ ^ 2 ≤
        (T.card : ℝ) * (C₀ ^ 2 * x * (Real.log n) ^ 2) := by
      calc ∑ χ ∈ T, ‖DirichletCharacter.weightedTheta x χ‖ ^ 2
          ≤ ∑ _χ ∈ T, (C₀ ^ 2 * x * (Real.log n) ^ 2) := Finset.sum_le_sum hterm_hi
        _ = (T.card : ℝ) * (C₀ ^ 2 * x * (Real.log n) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hT_card : (T.card : ℝ) ≤ n.totient := by
      exact_mod_cast (card_erase_one_dirichlet_le (n := n))
    calc (n.totient : ℝ) * ∑ χ ∈ T, ‖DirichletCharacter.weightedTheta x χ‖ ^ 2
        ≤ (n.totient : ℝ) * ((T.card : ℝ) * (C₀ ^ 2 * x * (Real.log n) ^ 2)) :=
          mul_le_mul_of_nonneg_left hT_sum (Nat.cast_nonneg _)
      _ ≤ (n.totient : ℝ) * ((n.totient : ℝ) * (C₀ ^ 2 * x * (Real.log n) ^ 2)) := by
          gcongr
      _ = (n.totient : ℝ) ^ 2 * C₀ ^ 2 * x * (Real.log n) ^ 2 := by ring
  have hcard_x : (E.card : ℝ) ≤
      64 * C₀ ^ 2 * (n.totient : ℝ) ^ 2 * (Real.log n) ^ 2 / x := by
    rw [le_div_iff₀ hx_pos]
    have hmul : (E.card : ℝ) * (x / 8) ^ 2 ≤
        (n.totient : ℝ) ^ 2 * C₀ ^ 2 * x * (Real.log n) ^ 2 := hsum_lo.trans hsum_hi
    calc (E.card : ℝ) * x = ((E.card : ℝ) * (x / 8) ^ 2) * (64 / x) := by
          field_simp [hx_pos.ne']; norm_num
      _ ≤ ((n.totient : ℝ) ^ 2 * C₀ ^ 2 * x * (Real.log n) ^ 2) * (64 / x) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = 64 * C₀ ^ 2 * (n.totient : ℝ) ^ 2 * (Real.log n) ^ 2 := by
          field_simp [hx_pos.ne']
  have htot_le : (n.totient : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.totient_le n)
  have hlog_pow_split : (Real.log n) ^ (2 + δ) = (Real.log n) ^ 2 * (Real.log n) ^ δ := by
    rw [Real.rpow_add hlogn_pos, ← Real.rpow_natCast (Real.log n) 2]
    norm_num
  have hdiv_log : (Real.log n) ^ 2 / (Real.log n) ^ (2 + δ) = 1 / (Real.log n) ^ δ := by
    rw [hlog_pow_split]
    have hlog_sq_ne : (Real.log n) ^ 2 ≠ 0 := (sq_pos_of_pos hlogn_pos).ne'
    have hlog_d_ne : (Real.log n) ^ δ ≠ 0 := (Real.rpow_pos_of_pos hlogn_pos δ).ne'
    field_simp [hlog_sq_ne, hlog_d_ne]
  calc (E.card : ℝ)
      ≤ 64 * C₀ ^ 2 * (n.totient : ℝ) ^ 2 * (Real.log n) ^ 2 / x := hcard_x
    _ = (64 * C₀ ^ 2 * (n.totient : ℝ) * ((n.totient : ℝ) / (n : ℝ))) *
          ((Real.log n) ^ 2 / (Real.log n) ^ (2 + δ)) := by
        dsimp only [x]
        ring
    _ ≤ (64 * C₀ ^ 2 * (n.totient : ℝ) * 1) * (1 / (Real.log n) ^ δ) := by
        rw [hdiv_log]
        have hratio : (n.totient : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr htot_le
        have hlogd_nn : 0 ≤ 1 / (Real.log n) ^ δ := by positivity
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hratio (by positivity)) hlogd_nn
    _ = 64 * C₀ ^ 2 * (n.totient : ℝ) / (Real.log n) ^ δ := by ring

/-- **Turán's conditional GRH theorem (1936/37)** in little-$o$ form under
`GeneralizedRiemannHypothesis`: for every $\delta > 0$, the number of coprime residue classes
$a < n$ with `leastPrimeAP n a > n * (Real.log n) ^ (2 + δ)` is $o(\varphi(n))$ as
$n \to \infty$. -/
theorem turan_exceptional_count_isLittleO_totient_of_grh (hGRH : GeneralizedRiemannHypothesis) :
    ∀ {δ : ℝ}, 0 < δ →
      (fun n : ℕ ↦
        (((Finset.range n).filter
          (fun a ↦ a.Coprime n ∧
            (n : ℝ) * (Real.log n) ^ (2 + δ) < (leastPrimeAP n a : ℝ))).card : ℝ))
        =o[Filter.atTop] (fun n : ℕ ↦ (n.totient : ℝ)) := by
  intro δ hδ
  obtain ⟨C, _, N₀, hN₀, hbound⟩ := exists_turan_exceptional_count_le_of_modQRH hδ
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have htend : Tendsto (fun n : ℕ ↦ C / (Real.log n) ^ δ) atTop (𝓝 0) := by
    have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hpow : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ δ) atTop atTop :=
      (tendsto_rpow_atTop hδ).comp hlog
    exact tendsto_const_nhds.div_atTop hpow
  have hev_small : ∀ᶠ n : ℕ in atTop, C / (Real.log n) ^ δ ≤ c :=
    htend.eventually (Iic_mem_nhds hc)
  have hev_ge : ∀ᶠ n : ℕ in atTop, N₀ ≤ n := eventually_ge_atTop N₀
  filter_upwards [hev_small, hev_ge] with n hn_small hn_ge
  have : NeZero n := ⟨by omega⟩
  have hbd := hbound n hn_ge (hGRH.modQuasiRiemannHypothesis n le_rfl)
  have hnorm_lhs : ‖(((Finset.range n).filter
      (fun a ↦ a.Coprime n ∧
        (n : ℝ) * (Real.log n) ^ (2 + δ) < (leastPrimeAP n a : ℝ))).card : ℝ)‖ =
      (((Finset.range n).filter
        (fun a ↦ a.Coprime n ∧
          (n : ℝ) * (Real.log n) ^ (2 + δ) < (leastPrimeAP n a : ℝ))).card : ℝ) :=
    Real.norm_of_nonneg (Nat.cast_nonneg _)
  have hnorm_rhs : ‖(n.totient : ℝ)‖ = (n.totient : ℝ) := Real.norm_of_nonneg (Nat.cast_nonneg _)
  rw [hnorm_lhs, hnorm_rhs]
  calc (((Finset.range n).filter
          (fun a ↦ a.Coprime n ∧
            (n : ℝ) * (Real.log n) ^ (2 + δ) < (leastPrimeAP n a : ℝ))).card : ℝ)
      ≤ C * (n.totient : ℝ) / (Real.log n) ^ δ := hbd
    _ = (C / (Real.log n) ^ δ) * (n.totient : ℝ) := by ring
    _ ≤ c * (n.totient : ℝ) := mul_le_mul_of_nonneg_right hn_small (Nat.cast_nonneg _)

/-! ### 5. Unconditional Base-Case and Sharpness Witnesses -/

/-- **Sharpness of `2 ≤ n` in Linnik's `≤ n ^ L` bound**: at $n = 1$, no exponent $L$ satisfies
`maxLeastPrimeAP 1 ≤ 1 ^ L`, since `maxLeastPrimeAP 1 = 2 > 1`. -/
theorem not_exists_maxLeastPrimeAP_le_rpow_one (L : ℝ) :
    ¬ ((maxLeastPrimeAP 1 : ℝ) ≤ (1 : ℝ) ^ L) := by
  rw [maxLeastPrimeAP_one, Real.one_rpow]
  norm_num

/-- **Sharpness of `2 ≤ n` in Linnik's `< n ^ A` bound**: at $n = 1$, no exponent $A$ satisfies
`maxLeastPrimeAP 1 < 1 ^ A`, since `maxLeastPrimeAP 1 = 2 > 1`. -/
theorem not_exists_maxLeastPrimeAP_lt_rpow_one (A : ℝ) :
    ¬ ((maxLeastPrimeAP 1 : ℝ) < (1 : ℝ) ^ A) :=
  fun h ↦ not_exists_maxLeastPrimeAP_le_rpow_one A h.le

/-- **Sharpness of superlinear growth for `PaperLib.Nat.maxLeastPrimeAP`**: for every modulus
$n \ge 2$, `maxLeastPrimeAP n ≤ n` is false, since `n + 1 ≤ maxLeastPrimeAP n`. -/
theorem not_maxLeastPrimeAP_le_self (n : ℕ) (hn : 2 ≤ n) : ¬ (maxLeastPrimeAP n ≤ n) := by
  have h := n_add_one_le_maxLeastPrimeAP hn
  omega

/-- **Sharpness of `2 ≤ n` in Titchmarsh's conditional GRH bound**: at $n = 1$,
`maxLeastPrimeAP 1 ≤ C * φ(1)^2 * (log 1)^2` fails for every $C \in \mathbb{R}$, since
`log 1 = 0` while `maxLeastPrimeAP 1 = 2`. -/
theorem not_maxLeastPrimeAP_one_le_totient_sq_log_sq (C : ℝ) :
    ¬ ((maxLeastPrimeAP 1 : ℝ) ≤ C * ((1 : ℕ).totient : ℝ) ^ 2 * (Real.log (1 : ℕ)) ^ 2) := by
  rw [maxLeastPrimeAP_one, Nat.cast_one, Real.log_one]
  norm_num

/-- **Small-modulus base-case witness (`n = 2`)**: `maxLeastPrimeAP 2 = 3 < 2 ^ 2`. -/
theorem maxLeastPrimeAP_two_lt_two_sq : (maxLeastPrimeAP 2 : ℝ) < (2 : ℝ) ^ (2 : ℝ) := by
  rw [maxLeastPrimeAP_two, Real.rpow_two]
  norm_num

/-- **Small-modulus base-case witness (`n = 3`)**: `maxLeastPrimeAP 3 = 7 < 3 ^ 2`. -/
theorem maxLeastPrimeAP_three_lt_three_sq : (maxLeastPrimeAP 3 : ℝ) < (3 : ℝ) ^ (2 : ℝ) := by
  rw [maxLeastPrimeAP_three, Real.rpow_two]
  norm_num

end PaperLib.Nat
