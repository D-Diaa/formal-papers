module

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import PaperLib.Combinatorics.Enumerative.Touchard
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.PowerSeries.Exp

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Order.Partition.Finpartition

/-!
# Complementary Bell Numbers, Exponential Generating Series, and Bell Bounds

This module formalizes identities for the Rao Uppuluri--Carpenter complementary Bell numbers
$B_n^* = T_n(-1)$ (OEIS A000587) via the canonical Touchard polynomial evaluation
`(Polynomial.touchardPoly ℤ n).eval (-1)` and their sign-balance interpretation over finite set
partitions, the formal and analytic exponential generating series of standard and complementary
Bell numbers, and sharp structural inequalities and ratio limits for standard Bell numbers.

## Main declarations

- `Polynomial.eval_neg_one_touchardPoly_eq_sum`, `Polynomial.eval_neg_one_touchardPoly_zero`,
  `Polynomial.eval_neg_one_touchardPoly_one`, `Polynomial.eval_neg_one_touchardPoly_two`,
  `Polynomial.eval_neg_one_touchardPoly_three`, `Polynomial.eval_neg_one_touchardPoly_four`,
  `Polynomial.eval_neg_one_touchardPoly_five`, `Polynomial.eval_neg_one_touchardPoly_succ`,
  `Polynomial.sum_choose_mul_eval_neg_one_touchardPoly_sub`: alternating Stirling expansion, base
  values, and binomial recurrences for $T_n(-1) = B_n^*$.
- `Finpartition.sum_neg_one_pow_card_parts`: block-parity sign sum
  $\sum_{P \in \Pi(S)} (-1)^{|P|} = T_{|S|}(-1)$ over `Finpartition s`.
- `PowerSeries.bellEgf`, `PowerSeries.complementaryBellEgf`, `PowerSeries.bellEgf_eq_egf`,
  `PowerSeries.complementaryBellEgf_eq_egf`, `PowerSeries.bellEgf_eq_exp_subst`,
  `PowerSeries.derivative_bellEgf`, `PowerSeries.complementaryBellEgf_eq_exp_subst`,
  `PowerSeries.derivative_complementaryBellEgf`,
  `PowerSeries.derivative_sub_second_derivative_complementaryBellEgf`,
  `Polynomial.eval_neg_one_touchardPoly_succ_sub_succ_succ_eq_neg_sum`,
  `Polynomial.eval_neg_one_touchardPoly_succ_sub_succ_succ_eq_sum`,
  `Real.hasSum_bell_div_factorial`, `Real.hasSum_eval_neg_one_touchardPoly_div_factorial`: formal
  and real analytic exponential generating series, differential equations, and
  consecutive-difference recurrences.
- `Nat.bell_pos`, `Nat.bell_succ_eq_bell_add_sum`, `Nat.bell_lt_bell_succ`,
  `Nat.doubleFactorial_le_bell_of_odd`, `Nat.doubleFactorial_lt_bell_of_odd`,
  `Nat.bell_mul_bell_le_bell_add`, `Nat.bell_mul_bell_lt_bell_add`,
  `Nat.tendsto_bell_div_bell_succ`: positivity, strict monotonicity from $n \ge 1$, shifted
  binomial recurrence, odd double-factorial bounds, supermultiplicativity, and consecutive ratio
  limit $B_n / B_{n+1} \to 0$.
-/

open scoped Finset Nat PowerSeries Topology

/-! ### Complementary Bell evaluations, recurrences, and set-partition sign-balance -/

private lemma sum_choose_mul_stirlingSecond (n k : ℕ) :
    ∑ i ∈ Finset.range (n + 1), n.choose i * i.stirlingSecond k =
      (n + 1).stirlingSecond (k + 1) := by
  have hst : ∀ m : ℕ, PowerSeries.stirlingSecondPow ℚ m =
      PowerSeries.egf (fun j ↦ (j.stirlingSecond m : ℚ)) := fun m ↦ by
    ext j
    rw [PowerSeries.coeff_stirlingSecondPow, PowerSeries.coeff_egf]
    simp [div_eq_inv_mul]
  have hderiv : d⁄dX (PowerSeries.stirlingSecondPow ℚ (k + 1)) =
      PowerSeries.stirlingSecondPow ℚ k * PowerSeries.exp ℚ := by
    rw [PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow,
      PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow,
      Derivation.map_smul, PowerSeries.derivative_pow, Nat.add_sub_cancel,
      map_sub, PowerSeries.derivative_exp, PowerSeries.derivative_one, sub_zero,
      PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
    have hfac : ((1 / ((k + 1).factorial : ℚ)) : ℚ) * (k + 1 : ℚ) = 1 / (k.factorial : ℚ) := by
      rw [Nat.factorial_succ]
      push_cast
      have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
      field_simp [hk0]
    have hC : PowerSeries.C (algebraMap ℚ ℚ (1 / ((k + 1).factorial : ℚ))) *
        (((k + 1 : ℕ) : ℚ⟦X⟧) * (PowerSeries.exp ℚ - 1) ^ k * PowerSeries.exp ℚ) =
        PowerSeries.C (algebraMap ℚ ℚ (1 / (k.factorial : ℚ))) * (PowerSeries.exp ℚ - 1) ^ k *
          PowerSeries.exp ℚ := by
      rw [← map_natCast (PowerSeries.C (R := ℚ)) (k + 1)]
      calc
        PowerSeries.C (algebraMap ℚ ℚ (1 / ((k + 1).factorial : ℚ))) *
            (PowerSeries.C ((k + 1 : ℕ) : ℚ) * (PowerSeries.exp ℚ - 1) ^ k * PowerSeries.exp ℚ)
            = (PowerSeries.C (algebraMap ℚ ℚ (1 / ((k + 1).factorial : ℚ))) *
                PowerSeries.C ((k + 1 : ℕ) : ℚ)) *
                (PowerSeries.exp ℚ - 1) ^ k * PowerSeries.exp ℚ := by ring
        _ = PowerSeries.C (algebraMap ℚ ℚ (1 / (k.factorial : ℚ))) *
              (PowerSeries.exp ℚ - 1) ^ k * PowerSeries.exp ℚ := by
              rw [← map_mul, Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply,
                Nat.cast_add, Nat.cast_one, hfac]
    exact hC
  have hegf : PowerSeries.egf (fun j ↦ ((j + 1).stirlingSecond (k + 1) : ℚ)) =
      PowerSeries.egf (fun j ↦
        ∑ ij ∈ Finset.antidiagonal j, (j.choose ij.1 : ℚ) * (ij.1.stirlingSecond k : ℚ) * 1) := by
    rw [← PowerSeries.derivative_egf (fun j ↦ (j.stirlingSecond (k + 1) : ℚ)), ← hst (k + 1),
      hderiv, hst k, ← PowerSeries.egf_const_one, PowerSeries.egf_mul]
  have hcoef := congrArg (fun f ↦ PowerSeries.coeff n (PowerSeries.laplaceTransform f)) hegf
  rw [PowerSeries.laplaceTransform_egf, PowerSeries.laplaceTransform_egf,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i _ ↦ (n.choose i : ℚ) * (i.stirlingSecond k : ℚ) * (1 : ℚ)) n] at hcoef
  simp only [mul_one] at hcoef
  exact_mod_cast hcoef.symm

namespace Polynomial

/-- Alternating Stirling expansion
$T_n(-1) = \sum_{k=0}^{n}
  (-1)^k \genfrac{\{}{\}}{0pt}{}{n}{k}$ of the complementary Bell numbers. -/
public theorem eval_neg_one_touchardPoly_eq_sum (n : ℕ) :
    (touchardPoly ℤ n).eval (-1) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (Nat.stirlingSecond n k : ℤ) := by
  rw [touchardPoly_def, ← coe_evalRingHom, map_sum]
  simp [mul_comm]

/-- Base evaluation $T_0(-1) = 1$. -/
@[grind =]
public theorem eval_neg_one_touchardPoly_zero : (touchardPoly ℤ 0).eval (-1) = 1 := by
  simp [touchardPoly_zero]

/-- Evaluation $T_1(-1) = -1$. -/
@[grind =]
public theorem eval_neg_one_touchardPoly_one : (touchardPoly ℤ 1).eval (-1) = -1 := by
  simp [touchardPoly_one]

/-- Evaluation $T_2(-1) = 0$. -/
@[grind =]
public theorem eval_neg_one_touchardPoly_two : (touchardPoly ℤ 2).eval (-1) = 0 := by
  rw [eval_neg_one_touchardPoly_eq_sum]
  decide

/-- Evaluation $T_3(-1) = 1$. -/
@[grind =]
public theorem eval_neg_one_touchardPoly_three : (touchardPoly ℤ 3).eval (-1) = 1 := by
  rw [eval_neg_one_touchardPoly_eq_sum]
  decide

/-- Evaluation $T_4(-1) = 1$. -/
@[grind =]
public theorem eval_neg_one_touchardPoly_four : (touchardPoly ℤ 4).eval (-1) = 1 := by
  rw [eval_neg_one_touchardPoly_eq_sum]
  decide

/-- Evaluation $T_5(-1) = -2$. -/
@[grind =]
public theorem eval_neg_one_touchardPoly_five : (touchardPoly ℤ 5).eval (-1) = -2 := by
  rw [eval_neg_one_touchardPoly_eq_sum]
  decide

/-- Binomial recurrence
$T_{n+1}(-1) = -\sum_{i=0}^{n} \binom{n}{i} T_i(-1)$ for complementary Bell numbers. -/
public theorem eval_neg_one_touchardPoly_succ (n : ℕ) :
    (touchardPoly ℤ (n + 1)).eval (-1) =
      -∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * (touchardPoly ℤ i).eval (-1) := by
  have hinner : ∀ i ∈ Finset.range (n + 1),
      (touchardPoly ℤ i).eval (-1) =
        ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (i.stirlingSecond k : ℤ) := fun i hi ↦ by
    rw [eval_neg_one_touchardPoly_eq_sum]
    refine Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.1 hi; omega))
      fun k _ hk ↦ ?_
    have hik : i < k := by simp only [Finset.mem_range, not_lt] at hk; omega
    simp [Nat.stirlingSecond_eq_zero_of_lt hik]
  symm
  calc
    -∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * (touchardPoly ℤ i).eval (-1)
        = -∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) *
            ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (i.stirlingSecond k : ℤ) := by
          rw [Finset.sum_congr rfl fun i hi ↦ by rw [hinner i hi]]
    _ = -∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k *
          ∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * (i.stirlingSecond k : ℤ) := by
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (k + 1) * ((n + 1).stirlingSecond (k + 1) : ℤ) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hsum : (∑ i ∈ Finset.range (n + 1),
              (n.choose i : ℤ) * (i.stirlingSecond k : ℤ)) =
              ((n + 1).stirlingSecond (k + 1) : ℤ) := by
            exact_mod_cast sum_choose_mul_stirlingSecond n k
          rw [hsum, pow_succ]
          ring
    _ = ∑ k ∈ Finset.range (n + 2), (-1 : ℤ) ^ k * ((n + 1).stirlingSecond k : ℤ) := by
          rw [Finset.sum_range_succ' _ (n + 1)]
          simp
    _ = (touchardPoly ℤ (n + 1)).eval (-1) := (eval_neg_one_touchardPoly_eq_sum (n + 1)).symm

/-- Reflected binomial convolution identity
$\sum_{i=0}^{n} \binom{n}{i} T_{n - i}(-1) = -T_{n+1}(-1)$. -/
public theorem sum_choose_mul_eval_neg_one_touchardPoly_sub (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * (touchardPoly ℤ (n - i)).eval (-1)) =
      -(touchardPoly ℤ (n + 1)).eval (-1) := by
  have hrefl :
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * (touchardPoly ℤ (n - i)).eval (-1)) =
        ∑ i ∈ Finset.range (n + 1),
          (n.choose (n - i) : ℤ) * (touchardPoly ℤ (n - i)).eval (-1) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Nat.choose_symm (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  have hsum :
      (∑ i ∈ Finset.range (n + 1),
          (n.choose (n - i) : ℤ) * (touchardPoly ℤ (n - i)).eval (-1)) =
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) * (touchardPoly ℤ j).eval (-1) := by
    simpa using
      Finset.sum_range_reflect (fun j ↦ (n.choose j : ℤ) * (touchardPoly ℤ j).eval (-1)) (n + 1)
  rw [hrefl, hsum, eval_neg_one_touchardPoly_succ, neg_neg]

end Polynomial

/-- Sign-balance of finite set partitions: summing $(-1)^{|P|}$ over all set partitions `P` of `s`
yields `(Polynomial.touchardPoly ℤ #s).eval (-1)`. -/
public theorem Finpartition.sum_neg_one_pow_card_parts {α : Type*} [DecidableEq α]
    (s : Finset α) :
    (∑ P : Finpartition s, (-1 : ℤ) ^ #P.parts) = (Polynomial.touchardPoly ℤ #s).eval (-1) := by
  have hmaps : ∀ P ∈ (Finset.univ : Finset (Finpartition s)), #P.parts ∈ Finset.range (#s + 1) :=
    fun P _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le P.card_parts_le_card)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Polynomial.eval_neg_one_touchardPoly_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.1 hP).2], Finset.sum_const,
    Finpartition.card_filter_card_parts_eq, nsmul_eq_mul, mul_comm]

/-! ### Formal and analytic exponential generating series -/

namespace PowerSeries

section BellSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The formal exponential generating series
$\sum_{n=0}^{\infty} \frac{B_n}{n!} X^n \in R\llbracket X \rrbracket$ of the Bell numbers over a
commutative $\mathbb{Q}$-algebra $R$. -/
@[expose] public def bellEgf : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.bell n : ℚ) / (n.factorial : ℚ))

/-- The formal exponential generating series
$\sum_{n=0}^{\infty} \frac{T_n(-1)}{n!} X^n \in R\llbracket X \rrbracket$ of the complementary
Bell numbers over a commutative $\mathbb{Q}$-algebra $R$. -/
@[expose] public noncomputable def complementaryBellEgf : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R ((((Polynomial.touchardPoly ℤ n).eval (-1) : ℤ) : ℚ) / (n.factorial : ℚ))

variable {R}

/-- Definitional unfolding of `PowerSeries.bellEgf`. -/
public theorem bellEgf_def :
    bellEgf R = PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.bell n : ℚ) / (n.factorial : ℚ)) :=
  rfl

/-- Definitional unfolding of `PowerSeries.complementaryBellEgf`. -/
public theorem complementaryBellEgf_def :
    complementaryBellEgf R =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R
          ((((Polynomial.touchardPoly ℤ n).eval (-1) : ℤ) : ℚ) / (n.factorial : ℚ)) :=
  rfl

/-- Coefficient of $X^n$ in `PowerSeries.bellEgf R`. -/
@[simp, grind =]
public theorem coeff_bellEgf (n : ℕ) :
    coeff n (bellEgf R) = algebraMap ℚ R ((Nat.bell n : ℚ) / (n.factorial : ℚ)) :=
  coeff_mk _ _

/-- Coefficient of $X^n$ in `PowerSeries.complementaryBellEgf R`. -/
@[simp, grind =]
public theorem coeff_complementaryBellEgf (n : ℕ) :
    coeff n (complementaryBellEgf R) =
      algebraMap ℚ R
        ((((Polynomial.touchardPoly ℤ n).eval (-1) : ℤ) : ℚ) / (n.factorial : ℚ)) :=
  coeff_mk _ _

/-- Constant term of `PowerSeries.bellEgf R`. -/
@[simp, grind =]
public theorem constantCoeff_bellEgf : constantCoeff (bellEgf R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_bellEgf]
  simp

/-- Constant term of `PowerSeries.complementaryBellEgf R`. -/
@[simp, grind =]
public theorem constantCoeff_complementaryBellEgf :
    constantCoeff (complementaryBellEgf R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_complementaryBellEgf]
  simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `PowerSeries.bellEgf`. -/
@[simp, grind =]
public theorem map_bellEgf {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    map f (bellEgf R) = bellEgf S := by
  ext n
  simp [RingHom.map_rat_algebraMap]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PowerSeries.complementaryBellEgf`. -/
@[simp, grind =]
public theorem map_complementaryBellEgf {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    map f (complementaryBellEgf R) = complementaryBellEgf S := by
  ext n
  simp [RingHom.map_rat_algebraMap]

/-- `PowerSeries.bellEgf R` agrees with `PowerSeries.egf` of the Bell numbers. -/
public theorem bellEgf_eq_egf : bellEgf R = egf (fun n ↦ (Nat.bell n : R)) := by
  ext n
  rw [coeff_bellEgf, coeff_egf, div_eq_inv_mul, map_mul, map_natCast, one_div]

/-- `PowerSeries.complementaryBellEgf R` agrees with `PowerSeries.egf` of the complementary Bell
numbers. -/
public theorem complementaryBellEgf_eq_egf :
    complementaryBellEgf R =
      egf (fun n ↦ (((Polynomial.touchardPoly ℤ n).eval (-1) : ℤ) : R)) := by
  ext n
  rw [coeff_complementaryBellEgf, coeff_egf, div_eq_inv_mul, map_mul, map_intCast, one_div]

private lemma eq_of_derivative_eq_mul_of_constantCoeff_eq {f g a : R⟦X⟧}
    (hf : d⁄dX f = a * f) (hg : d⁄dX g = a * g) (hc : constantCoeff f = constantCoeff g) :
    f = g := by
  have : HasUniqueDiv R := .of_module_rat R
  suffices h0 : ∀ n : ℕ, coeff n (f - g) = 0 by
    ext n
    exact sub_eq_zero.1 (h0 n)
  have hd : d⁄dX (f - g) = a * (f - g) := by rw [map_sub, hf, hg, mul_sub]
  intro n
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simpa [coeff_zero_eq_constantCoeff_apply, sub_eq_zero] using hc
    | succ k =>
      apply nsmul_right_injective (Nat.succ_ne_zero k)
      dsimp only
      rw [nsmul_zero, ← Nat.cast_smul_eq_nsmul R, smul_eq_mul, Nat.cast_succ, mul_comm,
        ← coeff_derivative, hd, coeff_mul]
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      have hij' : ij.1 + ij.2 = k := Finset.mem_antidiagonal.1 hij
      rw [ih ij.2 (by omega), mul_zero]

/-- Linear differential equation $\frac{\mathrm{d}}{\mathrm{d}X} B(X) = e^X B(X)$ satisfied by
`PowerSeries.bellEgf`. -/
public theorem derivative_bellEgf : d⁄dX (bellEgf R) = PowerSeries.exp R * bellEgf R := by
  rw [bellEgf_eq_egf, derivative_egf, ← egf_const_one, egf_mul]
  congr 1
  ext n
  rw [Nat.bell_succ', Nat.cast_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Nat.cast_mul, mul_one]

/-- Formal compositional identity $B(X) = \exp(e^X - 1)$ for `PowerSeries.bellEgf`. -/
theorem bellEgf_eq_exp_subst :
    bellEgf R = (PowerSeries.exp R).subst (PowerSeries.exp R - 1) := by
  have h0 : constantCoeff (PowerSeries.exp R - 1) = 0 := by simp
  have hsub : HasSubst (PowerSeries.exp R - 1) := .of_constantCoeff_zero' h0
  refine eq_of_derivative_eq_mul_of_constantCoeff_eq derivative_bellEgf ?_ ?_
  · rw [derivative_subst hsub, derivative_exp, map_sub, derivative_exp, derivative_one, sub_zero,
      mul_comm]
  · rw [constantCoeff_bellEgf, constantCoeff_eq,
      constantCoeff_subst_of_constantCoeff_zero (by rwa [← constantCoeff_eq]),
      constantCoeff_exp, map_one]

/-- Linear differential equation $\frac{\mathrm{d}}{\mathrm{d}X} B^*(X) = -e^X B^*(X)$ satisfied by
`PowerSeries.complementaryBellEgf`. -/
theorem derivative_complementaryBellEgf :
    d⁄dX (complementaryBellEgf R) = -(PowerSeries.exp R * complementaryBellEgf R) := by
  rw [complementaryBellEgf_eq_egf, derivative_egf, ← egf_const_one, egf_mul,
    ← neg_one_smul R (egf _), ← egf_smul]
  congr 1
  ext n
  have hsum := congrArg (Int.cast (R := R))
    (Polynomial.sum_choose_mul_eval_neg_one_touchardPoly_sub n)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_neg] at hsum
  simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (n.choose i : R) * (((Polynomial.touchardPoly ℤ j).eval (-1) : ℤ) : R)) n, hsum]
  ring

/-- Formal compositional identity $B^*(X) = \exp(1 - e^X)$ for
`PowerSeries.complementaryBellEgf`. -/
theorem complementaryBellEgf_eq_exp_subst :
    complementaryBellEgf R = (PowerSeries.exp R).subst (1 - PowerSeries.exp R) := by
  have h0 : constantCoeff (1 - PowerSeries.exp R) = 0 := by simp
  have hsub : HasSubst (1 - PowerSeries.exp R) := .of_constantCoeff_zero' h0
  have hd1 : d⁄dX (complementaryBellEgf R) = -PowerSeries.exp R * complementaryBellEgf R := by
    rw [derivative_complementaryBellEgf, neg_mul]
  refine eq_of_derivative_eq_mul_of_constantCoeff_eq hd1 ?_ ?_
  · rw [derivative_subst hsub, derivative_exp, map_sub, derivative_one, derivative_exp, zero_sub,
      mul_neg, neg_mul, mul_comm]
  · rw [constantCoeff_complementaryBellEgf, constantCoeff_eq,
      constantCoeff_subst_of_constantCoeff_zero (by rwa [← constantCoeff_eq]),
      constantCoeff_exp, map_one]

/-- Second-order differential identity
$\frac{\mathrm{d}}{\mathrm{d}X} B^*(X) - \frac{\mathrm{d}^2}{\mathrm{d}X^2} B^*(X)
= -e^{2X} B^*(X)$ for `PowerSeries.complementaryBellEgf`. -/
theorem derivative_sub_second_derivative_complementaryBellEgf :
    d⁄dX (complementaryBellEgf R) - d⁄dX (d⁄dX (complementaryBellEgf R)) =
      -(PowerSeries.exp R ^ 2 * complementaryBellEgf R) := by
  conv_lhs =>
    rhs
    rw [derivative_complementaryBellEgf, map_neg, Derivation.leibniz, derivative_exp,
      derivative_complementaryBellEgf, smul_eq_mul, smul_eq_mul]
  rw [derivative_complementaryBellEgf]
  ring

end BellSeries

end PowerSeries

namespace Polynomial

/-- Weighted binomial recurrence
$T_{n+1}(-1) - T_{n+2}(-1) = -\sum_{i=0}^{n} \binom{n}{i} 2^i T_{n - i}(-1)$ extracted from
`PowerSeries.derivative_sub_second_derivative_complementaryBellEgf`. -/
theorem eval_neg_one_touchardPoly_succ_sub_succ_succ_eq_neg_sum (n : ℕ) :
    (touchardPoly ℤ (n + 1)).eval (-1) - (touchardPoly ℤ (n + 2)).eval (-1) =
      -∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℤ) * 2 ^ i * (touchardPoly ℤ (n - i)).eval (-1) := by
  have hexp_sq : (PowerSeries.exp ℚ) ^ 2 = PowerSeries.egf (fun k ↦ (2 : ℚ) ^ k) := by
    rw [sq, ← PowerSeries.egf_const_one, PowerSeries.egf_mul]
    congr 1
    ext k
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ ↦ (k.choose i : ℚ) * 1 * 1) k]
    simpa using congrArg (Nat.cast (R := ℚ)) (Nat.sum_range_choose k)
  have hode := PowerSeries.derivative_sub_second_derivative_complementaryBellEgf (R := ℚ)
  rw [PowerSeries.complementaryBellEgf_eq_egf, PowerSeries.derivative_egf,
    PowerSeries.derivative_egf, hexp_sq, PowerSeries.egf_mul] at hode
  have hcoef := congrArg (fun f ↦ PowerSeries.coeff n (PowerSeries.laplaceTransform f)) hode
  simp only [map_sub, map_neg, PowerSeries.laplaceTransform_egf, PowerSeries.coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (n.choose i : ℚ) * (2 : ℚ) ^ i * (((touchardPoly ℤ j).eval (-1) : ℤ) : ℚ)) n]
    at hcoef
  exact_mod_cast hcoef

/-- Shifted binomial recurrence
$T_{n+1}(-1) - T_{n+2}(-1) = \sum_{i=0}^{n} \binom{n}{i} T_{n - i + 1}(-1)$ for consecutive
differences of complementary Bell numbers. -/
theorem eval_neg_one_touchardPoly_succ_sub_succ_succ_eq_sum (n : ℕ) :
    (touchardPoly ℤ (n + 1)).eval (-1) - (touchardPoly ℤ (n + 2)).eval (-1) =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℤ) * (touchardPoly ℤ (n - i + 1)).eval (-1) := by
  let F : ℚ⟦X⟧ := PowerSeries.complementaryBellEgf ℚ
  have hode : d⁄dX F - d⁄dX (d⁄dX F) = PowerSeries.exp ℚ * d⁄dX F := by
    conv_lhs =>
      rhs
      rw [PowerSeries.derivative_complementaryBellEgf, map_neg, Derivation.leibniz,
        PowerSeries.derivative_exp, smul_eq_mul, smul_eq_mul,
        mul_comm (PowerSeries.complementaryBellEgf ℚ) (PowerSeries.exp ℚ),
        ← neg_eq_iff_eq_neg.2 (PowerSeries.derivative_complementaryBellEgf (R := ℚ))]
    ring
  rw [show F = PowerSeries.egf (fun k ↦ (((touchardPoly ℤ k).eval (-1) : ℤ) : ℚ)) from
      PowerSeries.complementaryBellEgf_eq_egf,
    PowerSeries.derivative_egf, PowerSeries.derivative_egf, ← PowerSeries.egf_const_one,
    PowerSeries.egf_mul] at hode
  have hcoef := congrArg (fun f ↦ PowerSeries.coeff n (PowerSeries.laplaceTransform f)) hode
  simp only [map_sub, PowerSeries.laplaceTransform_egf, PowerSeries.coeff_mk, mul_one] at hcoef
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (n.choose i : ℚ) * (((touchardPoly ℤ (j + 1)).eval (-1) : ℤ) : ℚ)) n] at hcoef
  have hcast : (touchardPoly ℤ (n + 1)).eval (-1) - (touchardPoly ℤ (n + 1 + 1)).eval (-1) =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℤ) * (touchardPoly ℤ (n - i + 1)).eval (-1) := by
    exact_mod_cast hcoef
  exact hcast

end Polynomial

section RealSeries

private lemma iteratedDeriv_cexp_zero (k : ℕ) : iteratedDeriv k Complex.exp 0 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ', Complex.deriv_exp, ih]

private lemma iteratedDeriv_cexp_cexp_sub_one_zero (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ Complex.exp (Complex.exp z - 1)) 0 = (Nat.bell n : ℂ) := by
  let g : ℂ → ℂ := fun z ↦ Complex.exp (Complex.exp z - 1)
  have hg_smooth : ContDiff ℂ ⊤ g :=
    Complex.contDiff_exp.comp (Complex.contDiff_exp.sub contDiff_const)
  have hg_deriv : deriv g = Complex.exp * g := by
    ext z
    have hd : HasDerivAt g (Complex.exp (Complex.exp z - 1) * Complex.exp z) z :=
      (Complex.hasDerivAt_exp (Complex.exp z - 1)).comp z ((Complex.hasDerivAt_exp z).sub_const 1)
    rw [hd.deriv, Pi.mul_apply, mul_comm]
  change iteratedDeriv n g 0 = (Nat.bell n : ℂ)
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [g]
    | succ k =>
      rw [iteratedDeriv_succ', hg_deriv,
        iteratedDeriv_mul (Complex.contDiff_exp.contDiffAt.of_le le_top)
          (hg_smooth.contDiffAt.of_le le_top),
        Nat.bell_succ, ← Nat.range_succ_eq_Iic, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [iteratedDeriv_cexp_zero, mul_one, ih (k - i) (by omega), Nat.cast_mul]

private lemma iteratedDeriv_cexp_one_sub_cexp_zero (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ Complex.exp (1 - Complex.exp z)) 0 =
      (((Polynomial.touchardPoly ℤ n).eval (-1) : ℤ) : ℂ) := by
  let g : ℂ → ℂ := fun z ↦ Complex.exp (1 - Complex.exp z)
  have hg_smooth : ContDiff ℂ ⊤ g :=
    Complex.contDiff_exp.comp (contDiff_const.sub Complex.contDiff_exp)
  have hg_deriv : deriv g = -(Complex.exp * g) := by
    ext z
    have hd : HasDerivAt g (Complex.exp (1 - Complex.exp z) * (0 - Complex.exp z)) z :=
      (Complex.hasDerivAt_exp (1 - Complex.exp z)).comp z
        ((hasDerivAt_const z (1 : ℂ)).sub (Complex.hasDerivAt_exp z))
    rw [hd.deriv, zero_sub, mul_neg, Pi.neg_apply, Pi.mul_apply, mul_comm]
  change iteratedDeriv n g 0 = (((Polynomial.touchardPoly ℤ n).eval (-1) : ℤ) : ℂ)
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [g]
    | succ k =>
      rw [iteratedDeriv_succ', hg_deriv, iteratedDeriv_neg,
        iteratedDeriv_mul (Complex.contDiff_exp.contDiffAt.of_le le_top)
          (hg_smooth.contDiffAt.of_le le_top)]
      have hsum := congrArg (Int.cast (R := ℂ))
        (Polynomial.sum_choose_mul_eval_neg_one_touchardPoly_sub k)
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_neg] at hsum
      have heq : (∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℂ) * iteratedDeriv i Complex.exp 0 * iteratedDeriv (k - i) g 0) =
          ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℂ) * (((Polynomial.touchardPoly ℤ (k - i)).eval (-1) : ℤ) : ℂ) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [iteratedDeriv_cexp_zero, mul_one, ih (k - i) (by omega)]
      rw [heq, hsum, neg_neg]

namespace Real

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} B_n \frac{x^n}{n!} = \exp(e^x - 1)$ for all $x \in \mathbb{R}$. -/
theorem hasSum_bell_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ (Nat.bell n : ℝ) * x ^ n / (n.factorial : ℝ))
      (Real.exp (Real.exp x - 1)) := by
  let g : ℂ → ℂ := fun z ↦ Complex.exp (Complex.exp z - 1)
  have hg_diff : Differentiable ℂ g :=
    Complex.differentiable_exp.comp (Complex.differentiable_exp.sub (differentiable_const 1))
  have hC := Complex.hasSum_re (Complex.hasSum_taylorSeries_of_entire hg_diff 0 (x : ℂ))
  have hlim : (g (x : ℂ)).re = Real.exp (Real.exp x - 1) := by
    change (Complex.exp (Complex.exp (x : ℂ) - 1)).re = Real.exp (Real.exp x - 1)
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_exp,
      Complex.ofReal_re]
  rw [hlim] at hC
  refine hC.congr_fun fun n ↦ ?_
  rw [sub_zero, smul_eq_mul, smul_eq_mul, iteratedDeriv_cexp_cexp_sub_one_zero]
  have hterm : (n.factorial : ℂ)⁻¹ * ((x : ℂ) ^ n * (Nat.bell n : ℂ)) =
      (((Nat.bell n : ℝ) * x ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hterm, Complex.ofReal_re]

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} T_n(-1) \frac{x^n}{n!} = \exp(1 - e^x)$ for all $x \in \mathbb{R}$. -/
theorem hasSum_eval_neg_one_touchardPoly_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦
      (((Polynomial.touchardPoly ℤ n).eval (-1) : ℤ) : ℝ) * x ^ n / (n.factorial : ℝ))
      (Real.exp (1 - Real.exp x)) := by
  let g : ℂ → ℂ := fun z ↦ Complex.exp (1 - Complex.exp z)
  have hg_diff : Differentiable ℂ g :=
    Complex.differentiable_exp.comp ((differentiable_const 1).sub Complex.differentiable_exp)
  have hC := Complex.hasSum_re (Complex.hasSum_taylorSeries_of_entire hg_diff 0 (x : ℂ))
  have hlim : (g (x : ℂ)).re = Real.exp (1 - Real.exp x) := by
    change (Complex.exp (1 - Complex.exp (x : ℂ))).re = Real.exp (1 - Real.exp x)
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_exp,
      Complex.ofReal_re]
  rw [hlim] at hC
  refine hC.congr_fun fun n ↦ ?_
  rw [sub_zero, smul_eq_mul, smul_eq_mul, iteratedDeriv_cexp_one_sub_cexp_zero]
  have hterm :
      (n.factorial : ℂ)⁻¹ *
          ((x : ℂ) ^ n * (((Polynomial.touchardPoly ℤ n).eval (-1) : ℤ) : ℂ)) =
        ((((Polynomial.touchardPoly ℤ n).eval (-1) : ℤ) : ℝ) *
          x ^ n / (n.factorial : ℝ) : ℝ) := by
    push_cast
    ring
  rw [hterm, Complex.ofReal_re]

end Real

end RealSeries

/-! ### Bell number bounds, supermultiplicativity, and consecutive ratio limit -/

namespace Nat

/-- Every Bell number `Nat.bell n` is strictly positive. -/
theorem bell_pos (n : ℕ) : 0 < Nat.bell n := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [Nat.bell_succ]
      refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨0, Finset.mem_Iic.2 (Nat.zero_le k), ?_⟩
      simpa using ih k (Nat.lt_succ_self k)

/-- Shifted binomial recurrence
$B_{n+1} = B_n + \sum_{k=0}^{n - 1} \binom{n - 1}{k} B_{n - k}$ for all $n \ge 1$. -/
theorem bell_succ_eq_bell_add_sum {n : ℕ} (hn : 1 ≤ n) :
    Nat.bell (n + 1) = Nat.bell n + ∑ k ∈ Finset.range n, (n - 1).choose k * Nat.bell (n - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, Nat.bell_succ (m + 1), ← Nat.range_succ_eq_Iic,
    Finset.sum_range_succ' _ (m + 1)]
  simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.choose_succ_succ, add_mul,
    Finset.sum_add_distrib]
  have hbell_m1 : ∑ k ∈ Finset.range (m + 1), m.choose k * (m + 1 - (k + 1)).bell =
      (m + 1).bell := by
    rw [Nat.bell_succ m, ← Nat.range_succ_eq_Iic]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_sub_add_right]
  have hshift :
      (∑ k ∈ Finset.range (m + 1), m.choose (k + 1) * (m + 1 - (k + 1)).bell) + (m + 1).bell =
        ∑ k ∈ Finset.range (m + 1), m.choose k * (m + 1 - k).bell := by
    rw [Finset.sum_range_succ _ m, Nat.choose_succ_self m, zero_mul, add_zero,
      Finset.sum_range_succ' _ m, Nat.choose_zero_right, one_mul, Nat.sub_zero]
  linarith

/-- Strict monotonicity $B_n < B_{n+1}$ of Bell numbers for all $n \ge 1$. -/
theorem bell_lt_bell_succ {n : ℕ} (hn : 1 ≤ n) : Nat.bell n < Nat.bell (n + 1) := by
  rw [bell_succ_eq_bell_add_sum hn]
  have hsum_pos : 0 < ∑ k ∈ Finset.range n, (n - 1).choose k * Nat.bell (n - k) := by
    refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨0, Finset.mem_range.2 hn, ?_⟩
    simpa using bell_pos n
  omega

private lemma doubleFactorial_two_mul_add_three_lt_bell (k : ℕ) :
    (2 * k + 3)‼ < Nat.bell (2 * k + 3) ∧ (2 * k + 1)‼ ≤ Nat.bell (2 * k + 1) := by
  induction k with
  | zero =>
    rw [Nat.bell_eq_sum_stirlingSecond, Nat.bell_eq_sum_stirlingSecond]
    decide
  | succ k ih =>
    have hodd_le : (2 * (k + 1) + 1)‼ ≤ Nat.bell (2 * (k + 1) + 1) := ih.1.le
    refine ⟨?_, hodd_le⟩
    set m := 2 * (k + 1) + 1
    have hm1 : 1 ≤ m := by omega
    have hlt : Nat.bell m < Nat.bell (m + 1) := bell_lt_bell_succ hm1
    have hpair : Nat.bell (m + 1) + (m + 1) * Nat.bell m ≤ Nat.bell (m + 2) := by
      rw [show m + 2 = (m + 1) + 1 by omega, Nat.bell_succ (m + 1)]
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.Iic (m + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_Iic]
        omega
      have hle := Finset.sum_le_sum_of_subset hsub
        (f := fun i ↦ (m + 1).choose i * (m + 1 - i).bell)
      simpa [Nat.choose_one_right] using hle
    have hdf : (2 * (k + 1) + 3)‼ = (m + 2) * m‼ := by
      change (m + 2)‼ = (m + 2) * m‼
      exact Nat.doubleFactorial_add_two m
    calc
      (2 * (k + 1) + 3)‼ = (m + 2) * m‼ := hdf
      _ ≤ (m + 2) * Nat.bell m := Nat.mul_le_mul_left (m + 2) hodd_le
      _ = Nat.bell m + (m + 1) * Nat.bell m := by ring
      _ < Nat.bell (m + 1) + (m + 1) * Nat.bell m := by omega
      _ ≤ Nat.bell (m + 2) := hpair

/-- For every odd natural number $n$, the double factorial $n‼$ is at most the Bell number
`Nat.bell n`. -/
theorem doubleFactorial_le_bell_of_odd {n : ℕ} (hn : Odd n) : n‼ ≤ Nat.bell n := by
  obtain ⟨k, rfl⟩ := hn
  exact (doubleFactorial_two_mul_add_three_lt_bell k).2

/-- For every odd natural number $n \ge 3$, the double factorial $n‼$ is strictly less than the
Bell number `Nat.bell n`. -/
theorem doubleFactorial_lt_bell_of_odd {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) : n‼ < Nat.bell n := by
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  simpa [show 2 * (j + 1) + 1 = 2 * j + 3 by omega] using
    (doubleFactorial_two_mul_add_three_lt_bell j).1

private def finpartitionDisjointUnion {α : Type*} [DecidableEq α] {s t : Finset α}
    (hst : Disjoint s t) (P : Finpartition s) (Q : Finpartition t) : Finpartition (s ∪ t) where
  parts := P.parts ∪ Q.parts
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.coe_union, Set.pairwiseDisjoint_union]
    refine ⟨P.disjoint, Q.disjoint, fun B hB C hC _ ↦ ?_⟩
    exact hst.mono (P.le (Finset.mem_coe.1 hB)) (Q.le (Finset.mem_coe.1 hC))
  sup_parts := by rw [Finset.sup_union, P.sup_parts, Q.sup_parts]
  bot_notMem := by
    rw [Finset.mem_union]
    rintro (h | h)
    exacts [P.bot_notMem h, Q.bot_notMem h]

private lemma part_finpartitionDisjointUnion_left {α : Type*} [DecidableEq α] {s t : Finset α}
    (hst : Disjoint s t) (P : Finpartition s) (Q : Finpartition t) {x : α} (hx : x ∈ s) :
    (finpartitionDisjointUnion hst P Q).part x = P.part x :=
  (finpartitionDisjointUnion hst P Q).part_eq_of_mem
    (Finset.mem_union.2 (Or.inl (P.part_mem.2 hx))) (P.mem_part hx)

private lemma part_finpartitionDisjointUnion_right {α : Type*} [DecidableEq α] {s t : Finset α}
    (hst : Disjoint s t) (P : Finpartition s) (Q : Finpartition t) {y : α} (hy : y ∈ t) :
    (finpartitionDisjointUnion hst P Q).part y = Q.part y :=
  (finpartitionDisjointUnion hst P Q).part_eq_of_mem
    (Finset.mem_union.2 (Or.inr (Q.part_mem.2 hy))) (Q.mem_part hy)

private lemma finpartitionDisjointUnion_injective {α : Type*} [DecidableEq α] {s t : Finset α}
    (hst : Disjoint s t) :
    Function.Injective (fun p : Finpartition s × Finpartition t ↦
      finpartitionDisjointUnion hst p.1 p.2) := by
  rintro ⟨P₁, Q₁⟩ ⟨P₂, Q₂⟩ hEq
  dsimp only at hEq
  refine Prod.ext (Finpartition.ext_of_part fun x hx ↦ ?_)
    (Finpartition.ext_of_part fun y hy ↦ ?_)
  · rw [← part_finpartitionDisjointUnion_left hst P₁ Q₁ hx,
      ← part_finpartitionDisjointUnion_left hst P₂ Q₂ hx, hEq]
  · rw [← part_finpartitionDisjointUnion_right hst P₁ Q₁ hy,
      ← part_finpartitionDisjointUnion_right hst P₂ Q₂ hy, hEq]

/-- Supermultiplicativity $B_a B_b \le B_{a + b}$ of Bell numbers for all $a, b \in \mathbb{N}$. -/
theorem bell_mul_bell_le_bell_add (a b : ℕ) : Nat.bell a * Nat.bell b ≤ Nat.bell (a + b) := by
  let s : Finset (Fin a ⊕ Fin b) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let t : Finset (Fin a ⊕ Fin b) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hst : Disjoint s t := by
    rw [Finset.disjoint_left]
    simp [s, t]
  have hs : Fintype.card (Finpartition s) = a.bell := by
    rw [Finpartition.card_finpartition]; simp [s]
  have ht : Fintype.card (Finpartition t) = b.bell := by
    rw [Finpartition.card_finpartition]; simp [t]
  have hst_card : Fintype.card (Finpartition (s ∪ t)) = (a + b).bell := by
    rw [Finpartition.card_finpartition, Finset.card_union_of_disjoint hst]; simp [s, t]
  rw [← hs, ← ht, ← hst_card, ← Fintype.card_prod]
  exact Fintype.card_le_of_injective _ (finpartitionDisjointUnion_injective hst)

/-- Strict supermultiplicativity $B_a B_b < B_{a + b}$ of Bell numbers for all $a \ge 1$ and
$b \ge 1$. -/
theorem bell_mul_bell_lt_bell_add {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.bell a * Nat.bell b < Nat.bell (a + b) := by
  let s : Finset (Fin a ⊕ Fin b) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let t : Finset (Fin a ⊕ Fin b) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hst : Disjoint s t := by
    rw [Finset.disjoint_left]
    simp [s, t]
  have hs : Fintype.card (Finpartition s) = a.bell := by
    rw [Finpartition.card_finpartition]; simp [s]
  have ht : Fintype.card (Finpartition t) = b.bell := by
    rw [Finpartition.card_finpartition]; simp [t]
  have hst_card : Fintype.card (Finpartition (s ∪ t)) = (a + b).bell := by
    rw [Finpartition.card_finpartition, Finset.card_union_of_disjoint hst]; simp [s, t]
  rw [← hs, ← ht, ← hst_card, ← Fintype.card_prod]
  refine Fintype.card_lt_of_injective_of_notMem _ (finpartitionDisjointUnion_injective hst)
    (b := (⊤ : Finpartition (s ∪ t))) ?_
  rw [Set.mem_range]
  rintro ⟨⟨P, Q⟩, htop⟩
  let x : Fin a ⊕ Fin b := Sum.inl ⟨0, ha⟩
  let y : Fin a ⊕ Fin b := Sum.inr ⟨0, hb⟩
  have hx : x ∈ s := Finset.mem_map_of_mem _ (Finset.mem_univ _)
  have hy : y ∈ t := Finset.mem_map_of_mem _ (Finset.mem_univ _)
  have hpart := congrArg (fun R : Finpartition (s ∪ t) ↦ R.part x) htop
  rw [part_finpartitionDisjointUnion_left hst P Q hx,
    Finpartition.part_top (Finset.mem_union_left t hx)] at hpart
  have hys : y ∈ s := P.part_subset x (hpart ▸ Finset.mem_union_right s hy)
  exact Finset.disjoint_left.1 hst hys hy

private lemma hasSum_pow_div_factorial_bell (n : ℕ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) ^ n / (k.factorial : ℝ)) (Real.exp 1 * (Nat.bell n : ℝ)) := by
  have hdesc : ∀ r : ℕ,
      HasSum (fun k : ℕ ↦ (k.descFactorial r : ℝ) / (k.factorial : ℝ)) (Real.exp 1) := fun r ↦ by
    rw [← hasSum_nat_add_iff' r]
    have hzero : ∑ i ∈ Finset.range r, (i.descFactorial r : ℝ) / (i.factorial : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hi), Nat.cast_zero, zero_div]
    rw [hzero, sub_zero]
    have hexp : HasSum (fun m : ℕ ↦ (1 : ℝ) ^ m / (m.factorial : ℝ)) (Real.exp 1) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
    refine hexp.congr_fun fun m ↦ ?_
    rw [add_comm m r]
    have hfac : (r + m).descFactorial r * m.factorial = (r + m).factorial := by
      have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right r m)
      rw [Nat.add_sub_cancel_left] at hch
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      linear_combination hch
    have hfac_cast : ((r + m).descFactorial r : ℝ) * (m.factorial : ℝ) =
        ((r + m).factorial : ℝ) := by exact_mod_cast hfac
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
    have hrm_ne : ((r + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (r + m).factorial_ne_zero
    rw [one_pow, div_eq_div_iff hrm_ne hm_ne, one_mul, hfac_cast]
  have hsum_stirling :
      HasSum (fun k : ℕ ↦ ∑ r ∈ Finset.range (n + 1),
        (n.stirlingSecond r : ℝ) * ((k.descFactorial r : ℝ) / (k.factorial : ℝ)))
        (∑ r ∈ Finset.range (n + 1), (n.stirlingSecond r : ℝ) * Real.exp 1) :=
    hasSum_sum fun r _ ↦ (hdesc r).mul_left (n.stirlingSecond r : ℝ)
  have hlim : (∑ r ∈ Finset.range (n + 1), (n.stirlingSecond r : ℝ) * Real.exp 1) =
      Real.exp 1 * (Nat.bell n : ℝ) := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, ← Nat.bell_eq_sum_stirlingSecond, mul_comm]
  rw [hlim] at hsum_stirling
  refine hsum_stirling.congr_fun fun k ↦ ?_
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  congr 1
  exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k n

private lemma bell_succ_sq_le_bell_mul_bell_succ_succ (n : ℕ) :
    Nat.bell (n + 1) ^ 2 ≤ Nat.bell n * Nat.bell (n + 2) := by
  let t : ℝ := (Nat.bell (n + 1) : ℝ) / (Nat.bell n : ℝ)
  have h0 := hasSum_pow_div_factorial_bell n
  have h1 := hasSum_pow_div_factorial_bell (n + 1)
  have h2 := hasSum_pow_div_factorial_bell (n + 2)
  have hquad : HasSum (fun k : ℕ ↦ (k : ℝ) ^ n / (k.factorial : ℝ) * ((k : ℝ) - t) ^ 2)
      (Real.exp 1 * (Nat.bell (n + 2) : ℝ) - 2 * t * (Real.exp 1 * (Nat.bell (n + 1) : ℝ)) +
        t ^ 2 * (Real.exp 1 * (Nat.bell n : ℝ))) := by
    refine ((h2.sub (h1.mul_left (2 * t))).add (h0.mul_left (t ^ 2))).congr_fun fun k ↦ ?_
    rw [pow_add, pow_two, pow_add, pow_one]
    ring
  have hnonneg : 0 ≤ Real.exp 1 * (Nat.bell (n + 2) : ℝ) -
      2 * t * (Real.exp 1 * (Nat.bell (n + 1) : ℝ)) +
      t ^ 2 * (Real.exp 1 * (Nat.bell n : ℝ)) :=
    hquad.nonneg fun k ↦ mul_nonneg (div_nonneg (by positivity) (by positivity)) (sq_nonneg _)
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hbn_pos : (0 : ℝ) < (Nat.bell n : ℝ) := Nat.cast_pos.2 (bell_pos n)
  have hbn_ne : (Nat.bell n : ℝ) ≠ 0 := hbn_pos.ne'
  have hfactor : Real.exp 1 * (Nat.bell (n + 2) : ℝ) -
      2 * t * (Real.exp 1 * (Nat.bell (n + 1) : ℝ)) +
      t ^ 2 * (Real.exp 1 * (Nat.bell n : ℝ)) =
      Real.exp 1 / (Nat.bell n : ℝ) *
        ((Nat.bell n : ℝ) * (Nat.bell (n + 2) : ℝ) - (Nat.bell (n + 1) : ℝ) ^ 2) := by
    dsimp only [t]
    field_simp [hbn_ne]
    ring
  rw [hfactor] at hnonneg
  have hsub_nonneg : 0 ≤ (Nat.bell n : ℝ) * (Nat.bell (n + 2) : ℝ) -
      (Nat.bell (n + 1) : ℝ) ^ 2 :=
    nonneg_of_mul_nonneg_right hnonneg (_root_.div_pos hexp_pos hbn_pos)
  have hreal : ((Nat.bell (n + 1)) ^ 2 : ℝ) ≤ (Nat.bell n : ℝ) * (Nat.bell (n + 2) : ℝ) := by
    linarith
  exact_mod_cast hreal

private lemma succ_mul_bell_succ_sq_le_bell_succ_succ_sq (n : ℕ) :
    (n + 1) * Nat.bell (n + 1) ^ 2 ≤ Nat.bell (n + 2) ^ 2 := by
  have hlin : (n + 1) * Nat.bell n ≤ Nat.bell (n + 2) := by
    rw [show n + 2 = (n + 1) + 1 by omega, Nat.bell_succ (n + 1)]
    have hmem : (1 : ℕ) ∈ Finset.Iic (n + 1) := Finset.mem_Iic.2 (by omega)
    have hle := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
      (f := fun i ↦ (n + 1).choose i * (n + 1 - i).bell)
    simpa [Nat.choose_one_right] using hle
  have hlog := bell_succ_sq_le_bell_mul_bell_succ_succ n
  have hmul : ((n + 1) * Nat.bell n) * Nat.bell (n + 1) ^ 2 ≤
      Nat.bell (n + 2) * (Nat.bell n * Nat.bell (n + 2)) :=
    Nat.mul_le_mul hlin hlog
  have hrew : Nat.bell n * ((n + 1) * Nat.bell (n + 1) ^ 2) ≤
      Nat.bell n * Nat.bell (n + 2) ^ 2 := by
    calc
      Nat.bell n * ((n + 1) * Nat.bell (n + 1) ^ 2)
          = ((n + 1) * Nat.bell n) * Nat.bell (n + 1) ^ 2 := by ring
      _ ≤ Nat.bell (n + 2) * (Nat.bell n * Nat.bell (n + 2)) := hmul
      _ = Nat.bell n * Nat.bell (n + 2) ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_left hrew (bell_pos n)

/-- The ratio $B_n / B_{n+1}$ of consecutive Bell numbers converges to $0$ as $n \to \infty$. -/
theorem tendsto_bell_div_bell_succ :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.bell n : ℝ) / (Nat.bell (n + 1) : ℝ))
      Filter.atTop (𝓝 0) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  let r : ℕ → ℝ := fun n ↦ (Nat.bell (n + 1) : ℝ) / (Nat.bell (n + 2) : ℝ)
  have hr_nonneg : ∀ n : ℕ, 0 ≤ r n := fun n ↦ div_nonneg (by positivity) (by positivity)
  have hr_sq_le : ∀ n : ℕ, (r n) ^ 2 ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hb2_pos : (0 : ℝ) < ((Nat.bell (n + 2)) ^ 2 : ℝ) := by
      exact_mod_cast pow_pos (bell_pos (n + 2)) 2
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_pow, div_le_div_iff₀ hb2_pos hn1_pos, one_mul, mul_comm]
    exact_mod_cast succ_mul_bell_succ_sq_le_bell_succ_succ_sq n
  have hr_sq_tendsto : Filter.Tendsto (fun n : ℕ ↦ (r n) ^ 2) Filter.atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ sq_nonneg (r n)) hr_sq_le tendsto_one_div_add_atTop_nhds_zero_nat
  have hsqrt : Filter.Tendsto (Real.sqrt ∘ fun n : ℕ ↦ (r n) ^ 2) Filter.atTop
      (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hr_sq_tendsto
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (hr_nonneg n)

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

/-- Concrete evaluation and hypothesis-sharpness witnesses:
- $B_5^* = -2$, exhibiting negative oscillation beyond the `@[simp]` values $B_0^*, \dots, B_4^*$;
- at $n = 0$, $B_0 = B_1 = 1$, showing sharpness of `1 ≤ n` in `Nat.bell_lt_bell_succ`;
- at odd $n = 1$, $1‼ = B_1 = 1$, showing sharpness of `3 ≤ n` in
  `Nat.doubleFactorial_lt_bell_of_odd`, while at odd $n = 3$, $3‼ = 3 < 5 = B_3$;
- at $a = 0, b = 2$, $B_0 B_2 = B_2 = 2$, showing sharpness of `1 ≤ a` in
  `Nat.bell_mul_bell_lt_bell_add`, while at $a = 2, b = 2$, $B_2 B_2 = 4 < 15 = B_4$. -/
theorem complementaryBell_and_bell_witnesses :
    (Polynomial.touchardPoly ℤ 5).eval (-1) = -2 ∧
      ¬(Nat.bell 0 < Nat.bell 1) ∧
      Odd 1 ∧ ¬(1‼ < Nat.bell 1) ∧
      (3‼ < Nat.bell 3) ∧
      ¬(Nat.bell 0 * Nat.bell 2 < Nat.bell (0 + 2)) ∧
      (Nat.bell 2 * Nat.bell 2 < Nat.bell (2 + 2)) := by
  refine ⟨Polynomial.eval_neg_one_touchardPoly_five, by simp, by decide, by simp,
    ?_, by simp, ?_⟩ <;>
  · simp only [Nat.bell_eq_sum_stirlingSecond]
    decide

end Nat
