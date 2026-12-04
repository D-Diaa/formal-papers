module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.FundamentalDiscriminant
public import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced
public import TauCeti.NumberTheory.HurwitzClassNumber

import PaperLib.NumberTheory.EulerProduct.MertensProduct
import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Discriminant
import PaperLib.NumberTheory.QuadraticOrder.ImaginaryClassNumber
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Totient
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
import TauCeti.NumberTheory.NumberField.Quadratic.Units

/-!
# Landau–Gronwall Prime-Divisor Bounds and Hurwitz–Kronecker Class Number Envelopes

This module establishes unconditional upper bounds of Landau–Gronwall type on prime-divisor Euler
products, reciprocal Euler totient ratios, and the sum-of-divisors function, and combines them
with Dirichlet's imaginary quadratic class number bound and Cox's conductor-order formula to prove
explicit and asymptotic upper bounds on primitive reduced forms, reduced positive-definite binary
quadratic forms, and the Hurwitz class number (H. W. Lenstra Jr., *Ann. of Math.* (2) **126**
(1987), Proposition 1.8).

## Main declarations

- Landau–Gronwall Euler-product, totient, and abundancy bounds:
  `Nat.prod_primeFactors_one_add_inv_le_abundancyEulerProd`,
  `Nat.div_totient_eq_abundancyEulerProd`,
  `Nat.exists_abundancyEulerProd_le_log_log`,
  `Nat.exists_prod_primeFactors_one_add_inv_le_log_log`,
  `Nat.exists_div_totient_le_log_log`,
  `Nat.exists_abundancyIndex_le_log_log`,
  `ArithmeticFunction.exists_sigma_one_le_mul_log_log`.
- Explicit reduced-form and Hurwitz class number comparisons and conductor-product bounds:
  `QuadraticOrder.hurwitzClassNumber_le_card_reducedForms`,
  `QuadraticOrder.card_reducedForms_le_three_mul_hurwitzClassNumber`,
  `QuadraticOrder.card_primitiveReducedForms_le_of_isFundamentalDiscr`,
  `QuadraticOrder.card_primitiveReducedForms_le_sqrt_mul_log_mul_prod`,
  `QuadraticOrder.card_reducedForms_le_sqrt_mul_log_mul_abundancy_mul_prod`,
  `QuadraticOrder.hurwitzClassNumber_le_sqrt_mul_log_mul_abundancy_mul_prod`.
- Asymptotic class number envelopes and fourfold-prime-interval bounds:
  `QuadraticOrder.exists_card_primitiveReducedForms_le`,
  `QuadraticOrder.exists_card_reducedForms_le`,
  `QuadraticOrder.exists_hurwitzClassNumber_le`,
  `QuadraticOrder.exists_card_reducedForms_le_of_le_four_mul`,
  `QuadraticOrder.exists_hurwitzClassNumber_le_of_le_four_mul`.
- Concrete benchmark witnesses:
  `QuadraticOrder.hurwitzClassNumber_and_reducedForms_twelve_fifteen_witness`.
-/

public section

open scoped BigOperators NumberField

/-! ### Section 1: Landau–Gronwall prime-divisor Euler product and totient/abundancy bounds -/

namespace Nat

/-- For every natural number $n$, $\prod_{p \mid n} (1 + 1 / p) \le \prod_{p \mid n} p / (p - 1)$.
-/
theorem prod_primeFactors_one_add_inv_le_abundancyEulerProd (n : ℕ) :
    ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ)) ≤ n.abundancyEulerProd := by
  rw [abundancyEulerProd_def]
  refine Finset.prod_le_prod₀ (fun p _ ↦ by positivity) fun p hp ↦ ?_
  have hpr : p.Prime := prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hpr.two_le
  rw [one_add_div (by linarith : (p : ℝ) ≠ 0), div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- For every nonzero natural number $n$, $n / \varphi(n) = \prod_{p \mid n} p / (p - 1)$. -/
theorem div_totient_eq_abundancyEulerProd {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) / (n.totient : ℝ) = n.abundancyEulerProd := by
  have htot_pos : 0 < n.totient := totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have htot_ne : (n.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htot_pos.ne'
  have hprod_sub_ne : (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ by
      have : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (prime_of_mem_primeFactors hp).two_le
      linarith
  have hid := congrArg (Nat.cast : ℕ → ℝ) (totient_mul_prod_primeFactors n)
  push_cast at hid
  have hid' :
      (n.totient : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) =
        (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    rw [hid]
    congr 1
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Nat.cast_sub (prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  rw [abundancyEulerProd_def, Finset.prod_div_distrib, div_eq_div_iff htot_ne hprod_sub_ne]
  linarith

private lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp : Real.exp 1 < (n : ℝ) := Real.exp_one_lt_three.trans_le h3
  simpa using Real.log_lt_log (Real.exp_pos 1) hexp

private lemma log_log_pos_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    0 < Real.log (Real.log (n : ℝ)) :=
  Real.log_pos (one_lt_log_of_three_le hn)

private lemma abundancyEulerProd_le_exp_two_mul_mertens {n : ℕ} (hn : 27 ≤ n) :
    n.abundancyEulerProd ≤
      Real.exp 2 *
        ∏ p ∈ (Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊).filter Nat.Prime,
          ((p : ℝ) / ((p : ℝ) - 1)) := by
  classical
  have hlog3 : 3 < Real.log (n : ℝ) := by
    have hexp3 : Real.exp 3 < (n : ℝ) := by
      have h1 : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h2 : (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide)
      have h27 : (27 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    simpa using Real.log_lt_log (Real.exp_pos 3) hexp3
  set S_le : Finset ℕ := n.primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ Real.log (n : ℝ)
  set S_gt : Finset ℕ := n.primeFactors.filter fun p : ℕ ↦ ¬ (p : ℝ) ≤ Real.log (n : ℝ)
  have hsplit :
      n.abundancyEulerProd =
        (∏ p ∈ S_le, ((p : ℝ) / ((p : ℝ) - 1))) *
          ∏ p ∈ S_gt, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [abundancyEulerProd_def]
    exact (Finset.prod_filter_mul_prod_filter_not n.primeFactors
      (fun p : ℕ ↦ (p : ℝ) ≤ Real.log (n : ℝ)) _).symm
  have hsub_le : S_le ⊆ (Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpf, hple⟩ := Finset.mem_filter.mp hp
    have hpr : p.Prime := prime_of_mem_primeFactors hpf
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, Nat.le_floor hple⟩, hpr⟩
  have hprod_le :
      ∏ p ∈ S_le, ((p : ℝ) / ((p : ℝ) - 1)) ≤
        ∏ p ∈ (Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊).filter Nat.Prime,
          ((p : ℝ) / ((p : ℝ) - 1)) :=
    Finset.prod_le_prod_of_subset_of_one_le₀ hsub_le
      (fun p hp ↦
        zero_le_one.trans
          (one_lt_prime_div_pred (prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)).le)
      (fun p hp _ ↦ (one_lt_prime_div_pred (Finset.mem_filter.mp hp).2).le)
  have hcard_le : (S_gt.card : ℝ) ≤ Real.log (n : ℝ) := by
    have hdvd : (∏ p ∈ S_gt, p) ∣ n :=
      (Finset.prod_dvd_prod_of_subset S_gt n.primeFactors id (Finset.filter_subset _ _)).trans
        (prod_primeFactors_dvd n)
    have hprod_pos : (0 : ℝ) < ∏ p ∈ S_gt, (p : ℝ) :=
      Finset.prod_pos fun p hp ↦
        Nat.cast_pos.mpr (prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    have hprod_le_n : (∏ p ∈ S_gt, (p : ℝ)) ≤ (n : ℝ) := by
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hdvd)
    have hlog_prod :
        Real.log (∏ p ∈ S_gt, (p : ℝ)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hprod_pos hprod_le_n
    rw [Real.log_prod fun p hp ↦
      Nat.cast_ne_zero.mpr (prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero]
      at hlog_prod
    have h1_le_log : ∀ p ∈ S_gt, (1 : ℝ) ≤ Real.log (p : ℝ) := by
      intro p hp
      have hgt : Real.log (n : ℝ) < (p : ℝ) := not_le.mp (Finset.mem_filter.mp hp).2
      have hexp : Real.exp 1 < (p : ℝ) := Real.exp_one_lt_three.trans (hlog3.trans hgt)
      have hlt : 1 < Real.log (p : ℝ) := by
        simpa using Real.log_lt_log (Real.exp_pos 1) hexp
      exact hlt.le
    calc (S_gt.card : ℝ)
        = ∑ _p ∈ S_gt, (1 : ℝ) := by simp
      _ ≤ ∑ p ∈ S_gt, Real.log (p : ℝ) := Finset.sum_le_sum h1_le_log
      _ ≤ Real.log (n : ℝ) := hlog_prod
  have hprod_gt :
      ∏ p ∈ S_gt, ((p : ℝ) / ((p : ℝ) - 1)) ≤ Real.exp 2 := by
    have hterm : ∀ p ∈ S_gt, (p : ℝ) / ((p : ℝ) - 1) ≤ Real.exp (2 / Real.log (n : ℝ)) := by
      intro p hp
      have hgt : Real.log (n : ℝ) < (p : ℝ) := not_le.mp (Finset.mem_filter.mp hp).2
      have hp3 : (3 : ℝ) < (p : ℝ) := hlog3.trans hgt
      have hsub_ge : Real.log (n : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
      have hdiv_le : (p : ℝ) / ((p : ℝ) - 1) ≤ 1 + 2 / Real.log (n : ℝ) := by
        have h1 : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by
          field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
        rw [h1]
        have h2 : 1 / ((p : ℝ) - 1) ≤ 1 / (Real.log (n : ℝ) / 2) :=
          one_div_le_one_div_of_le (by linarith) hsub_ge
        have h3 : 1 / (Real.log (n : ℝ) / 2) = 2 / Real.log (n : ℝ) := by ring
        linarith
      exact hdiv_le.trans (by linarith [Real.add_one_le_exp (2 / Real.log (n : ℝ))])
    calc ∏ p ∈ S_gt, ((p : ℝ) / ((p : ℝ) - 1))
        ≤ ∏ _p ∈ S_gt, Real.exp (2 / Real.log (n : ℝ)) :=
          Finset.prod_le_prod₀ (fun p hp ↦
            zero_le_one.trans
              (one_lt_prime_div_pred
                (prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)).le) hterm
      _ = Real.exp ((S_gt.card : ℝ) * (2 / Real.log (n : ℝ))) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]
      _ ≤ Real.exp 2 := by
          apply Real.exp_le_exp.mpr
          have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
          calc (S_gt.card : ℝ) * (2 / Real.log (n : ℝ))
              = 2 * (S_gt.card : ℝ) / Real.log (n : ℝ) := by ring
            _ ≤ 2 * Real.log (n : ℝ) / Real.log (n : ℝ) := by gcongr
            _ = 2 := mul_div_cancel_right₀ 2 hlog_pos.ne'
  rw [hsplit, mul_comm]
  exact mul_le_mul hprod_gt hprod_le
    (Finset.prod_nonneg fun p hp ↦
      zero_le_one.trans
        (one_lt_prime_div_pred (prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)).le)
    (Real.exp_pos 2).le

private lemma abundancyEulerProd_le_three_of_lt_twenty_seven {n : ℕ} (hn : n < 27) :
    n.abundancyEulerProd ≤ 3 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  by_cases h2 : 2 ∈ n.primeFactors
  · by_cases h3 : 3 ∈ n.primeFactors
    · have hsub : n.primeFactors ⊆ {2, 3} := by
        intro p hp
        by_contra hp23
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp23
        have hpr := prime_of_mem_primeFactors hp
        have hp5 : 5 ≤ p := by
          have := hpr.two_le
          rcases eq_or_ne p 4 with rfl | hp4
          · exact absurd hpr (by decide : ¬ Nat.Prime 4)
          · omega
        have hsub3 : ({2, 3, p} : Finset ℕ) ⊆ n.primeFactors := by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> assumption
        have hdvd : (∏ q ∈ ({2, 3, p} : Finset ℕ), q) ∣ n :=
          (Finset.prod_dvd_prod_of_subset _ _ id hsub3).trans (prod_primeFactors_dvd n)
        have h2not : (2 : ℕ) ∉ ({3, p} : Finset ℕ) := by
          simp [Ne.symm hp23.1]
        have h3not : (3 : ℕ) ∉ ({p} : Finset ℕ) := by
          simp [Ne.symm hp23.2]
        have hprod_eq : ∏ q ∈ ({2, 3, p} : Finset ℕ), q = 6 * p := by
          rw [Finset.prod_insert h2not, Finset.prod_insert h3not, Finset.prod_singleton]
          ring
        rw [hprod_eq] at hdvd
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
        omega
      calc n.abundancyEulerProd
          ≤ ∏ p ∈ ({2, 3} : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1)) := by
            rw [abundancyEulerProd_def]
            exact Finset.prod_le_prod_of_subset_of_one_le₀ hsub
              (fun p hp ↦
                zero_le_one.trans (one_lt_prime_div_pred (prime_of_mem_primeFactors hp)).le)
              (fun p hp _ ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                rcases hp with rfl | rfl <;> norm_num)
        _ = 3 := by norm_num
    · by_cases hother : (n.primeFactors.erase 2).Nonempty
      · obtain ⟨q, hq⟩ := hother
        have hq_ne2 : q ≠ 2 := (Finset.mem_erase.mp hq).1
        have hq_mem : q ∈ n.primeFactors := (Finset.mem_erase.mp hq).2
        have hq_pr : q.Prime := prime_of_mem_primeFactors hq_mem
        have hq5 : 5 ≤ q := by
          have := hq_pr.two_le
          have hq_ne3 : q ≠ 3 := fun h ↦ h3 (h ▸ hq_mem)
          rcases eq_or_ne q 4 with rfl | hq4
          · exact absurd hq_pr (by decide : ¬ Nat.Prime 4)
          · omega
        have hsub : n.primeFactors ⊆ {2, q} := by
          intro r hr
          by_contra hr2q
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr2q
          have hr_pr := prime_of_mem_primeFactors hr
          have hr5 : 5 ≤ r := by
            have := hr_pr.two_le
            have hr_ne3 : r ≠ 3 := fun h ↦ h3 (h ▸ hr)
            rcases eq_or_ne r 4 with rfl | hr4
            · exact absurd hr_pr (by decide : ¬ Nat.Prime 4)
            · omega
          have hsub3 : ({2, q, r} : Finset ℕ) ⊆ n.primeFactors := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hdvd : (∏ x ∈ ({2, q, r} : Finset ℕ), x) ∣ n :=
            (Finset.prod_dvd_prod_of_subset _ _ id hsub3).trans (prod_primeFactors_dvd n)
          have h2not : (2 : ℕ) ∉ ({q, r} : Finset ℕ) := by
            simp [hq_ne2.symm, Ne.symm hr2q.1]
          have hqnot : q ∉ ({r} : Finset ℕ) := by
            simp [Ne.symm hr2q.2]
          have hprod_eq : ∏ x ∈ ({2, q, r} : Finset ℕ), x = 2 * q * r := by
            rw [Finset.prod_insert h2not, Finset.prod_insert hqnot, Finset.prod_singleton]
            ring
          rw [hprod_eq] at hdvd
          have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
          nlinarith
        have hq_fac : (q : ℝ) / ((q : ℝ) - 1) ≤ (5 : ℝ) / 4 := by
          have := nat_div_pred_le (by decide : 2 ≤ 5) hq5
          norm_num at this ⊢
          exact this
        calc n.abundancyEulerProd
            ≤ ∏ p ∈ ({2, q} : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1)) := by
              rw [abundancyEulerProd_def]
              exact Finset.prod_le_prod_of_subset_of_one_le₀ hsub
                (fun p hp ↦
                  zero_le_one.trans (one_lt_prime_div_pred (prime_of_mem_primeFactors hp)).le)
                (fun p hp _ ↦ by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                  rcases hp with rfl | rfl
                  · norm_num
                  · exact (one_lt_prime_div_pred hq_pr).le)
          _ = 2 * ((q : ℝ) / ((q : ℝ) - 1)) := by
              rw [Finset.prod_insert (by simp [hq_ne2.symm]), Finset.prod_singleton]
              norm_num
          _ ≤ 2 * (5 / 4) := by linarith
          _ ≤ 3 := by norm_num
      · rw [Finset.not_nonempty_iff_eq_empty] at hother
        have hsub : n.primeFactors ⊆ {2} := by
          intro p hp
          by_contra hp2
          exact Finset.notMem_empty p (hother ▸ Finset.mem_erase.mpr ⟨by simpa using hp2, hp⟩)
        calc n.abundancyEulerProd
            ≤ ∏ p ∈ ({2} : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1)) := by
              rw [abundancyEulerProd_def]
              exact Finset.prod_le_prod_of_subset_of_one_le₀ hsub
                (fun p hp ↦
                  zero_le_one.trans (one_lt_prime_div_pred (prime_of_mem_primeFactors hp)).le)
                (fun p hp _ ↦ by
                  simp only [Finset.mem_singleton] at hp; subst hp; norm_num)
          _ ≤ 3 := by norm_num
  · have hcard_le2 : n.primeFactors.card ≤ 2 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hgt
      have h3_le : ∀ p ∈ T, 3 ≤ p := fun p hp ↦ by
        have hpr := prime_of_mem_primeFactors (hTsub hp)
        have hp_ne2 : p ≠ 2 := fun h ↦ h2 (h ▸ hTsub hp)
        have := hpr.two_le; omega
      have hprod_ge : 3 ^ 3 ≤ ∏ p ∈ T, p := by
        calc 3 ^ 3 = ∏ _p ∈ T, 3 := by rw [Finset.prod_const, hTcard]
          _ ≤ ∏ p ∈ T, p := Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) h3_le
      have hdvd : (∏ p ∈ T, p) ∣ n :=
        (Finset.prod_dvd_prod_of_subset _ _ id hTsub).trans (prod_primeFactors_dvd n)
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
      omega
    have hfac_le : ∀ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤ 3 / 2 := fun p hp ↦ by
      have hpr := prime_of_mem_primeFactors hp
      have hp_ne2 : p ≠ 2 := fun h ↦ h2 (h ▸ hp)
      have hp3 : 3 ≤ p := by have := hpr.two_le; omega
      have := nat_div_pred_le (by decide : 2 ≤ 3) hp3
      norm_num at this ⊢; exact this
    calc n.abundancyEulerProd
        = ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := rfl
      _ ≤ ∏ _p ∈ n.primeFactors, (3 / 2 : ℝ) :=
          Finset.prod_le_prod₀
            (fun p hp ↦ zero_le_one.trans (one_lt_prime_div_pred (prime_of_mem_primeFactors hp)).le)
            hfac_le
      _ = (3 / 2 : ℝ) ^ n.primeFactors.card := by rw [Finset.prod_const]
      _ ≤ (3 / 2 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hcard_le2
      _ ≤ 3 := by norm_num

/-- **Unconditional Landau prime-divisor Euler product bound**: there exists an absolute constant
$C > 0$ such that for every integer $n \ge 3$,
$\prod_{p \mid n} p / (p - 1) \le C \log \log n$. -/
theorem exists_abundancyEulerProd_le_log_log :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 3 ≤ n →
      n.abundancyEulerProd ≤ C * Real.log (Real.log (n : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := EulerProduct.exists_abs_prod_prime_div_sub_one_div_log_sub_le
  have hll3_pos : 0 < Real.log (Real.log (3 : ℝ)) := log_log_pos_of_three_le (le_refl 3)
  let C₁ : ℝ := Real.exp 2 * (Real.exp Real.eulerMascheroniConstant + C₀)
  let C₂ : ℝ := 3 / Real.log (Real.log (3 : ℝ))
  refine ⟨max C₁ C₂, lt_max_of_lt_left (by positivity), fun {n} hn ↦ ?_⟩
  by_cases hn27 : 27 ≤ n
  · have hlog3 : 3 < Real.log (n : ℝ) := by
      have hexp3 : Real.exp 3 < (n : ℝ) := by
        have h1 : Real.exp 3 = (Real.exp 1) ^ 3 := by
          rw [← Real.exp_nat_mul]; norm_num
        have h2 : (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide)
        have h27 : (27 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn27
        linarith
      simpa using Real.log_lt_log (Real.exp_pos 3) hexp3
    have hll1 : 1 < Real.log (Real.log (n : ℝ)) := by
      have hexp : Real.exp 1 < Real.log (n : ℝ) := Real.exp_one_lt_three.trans hlog3
      simpa using Real.log_lt_log (Real.exp_pos 1) hexp
    have hmert := hC₀ (Real.log (n : ℝ)) (by linarith)
    have hmert_upper :
        (∏ p ∈ (Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊).filter Nat.Prime,
            ((p : ℝ) / ((p : ℝ) - 1))) ≤
          (Real.exp Real.eulerMascheroniConstant + C₀) * Real.log (Real.log (n : ℝ)) := by
      have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
      have hdiv_le :
          (∏ p ∈ (Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊).filter Nat.Prime,
              ((p : ℝ) / ((p : ℝ) - 1))) / Real.log (Real.log (n : ℝ)) ≤
            Real.exp Real.eulerMascheroniConstant + C₀ := by
        have h1 := (abs_sub_le_iff.mp hmert).1
        have h2 : C₀ / Real.log (Real.log (n : ℝ)) ≤ C₀ :=
          _root_.div_le_self hC₀_pos.le hll1.le
        linarith
      exact (div_le_iff₀ hll_pos).mp hdiv_le
    calc n.abundancyEulerProd
        ≤ Real.exp 2 *
            ∏ p ∈ (Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊).filter Nat.Prime,
              ((p : ℝ) / ((p : ℝ) - 1)) := abundancyEulerProd_le_exp_two_mul_mertens hn27
      _ ≤ Real.exp 2 *
            ((Real.exp Real.eulerMascheroniConstant + C₀) * Real.log (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hmert_upper (Real.exp_pos 2).le
      _ = C₁ * Real.log (Real.log (n : ℝ)) := by ring
      _ ≤ max C₁ C₂ * Real.log (Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  · push Not at hn27
    have hll_mono : Real.log (Real.log (3 : ℝ)) ≤ Real.log (Real.log (n : ℝ)) := by
      apply Real.log_le_log (Real.log_pos (by norm_num))
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    calc n.abundancyEulerProd
        ≤ 3 := abundancyEulerProd_le_three_of_lt_twenty_seven hn27
      _ = C₂ * Real.log (Real.log (3 : ℝ)) := by
          dsimp [C₂]; exact (div_mul_cancel₀ 3 hll3_pos.ne').symm
      _ ≤ C₂ * Real.log (Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hll_mono (by positivity)
      _ ≤ max C₁ C₂ * Real.log (Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (log_log_pos_of_three_le hn).le

/-- Unconditional logarithmic bound $\prod_{p \mid n} (1 + 1 / p) \le C \log \log n$ for all
$n \ge 3$. -/
theorem exists_prod_primeFactors_one_add_inv_le_log_log :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 3 ≤ n →
      ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ)) ≤ C * Real.log (Real.log (n : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abundancyEulerProd_le_log_log
  exact ⟨C, hC_pos, fun hn ↦
    (prod_primeFactors_one_add_inv_le_abundancyEulerProd _).trans (hC hn)⟩

/-- **Landau's reciprocal totient bound**: there exists $C > 0$ such that for all $n \ge 3$,
$n / \varphi(n) \le C \log \log n$. -/
theorem exists_div_totient_le_log_log :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 3 ≤ n →
      (n : ℝ) / (n.totient : ℝ) ≤ C * Real.log (Real.log (n : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abundancyEulerProd_le_log_log
  refine ⟨C, hC_pos, fun {n} hn ↦ ?_⟩
  rw [div_totient_eq_abundancyEulerProd (by omega)]
  exact hC hn

/-- Unconditional abundancy-index upper bound $(I(n) : \mathbb{R}) \le C \log \log n$ for all
$n \ge 3$. -/
theorem exists_abundancyIndex_le_log_log :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 3 ≤ n →
      (n.abundancyIndex : ℝ) ≤ C * Real.log (Real.log (n : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abundancyEulerProd_le_log_log
  exact ⟨C, hC_pos, fun hn ↦ (abundancyIndex_le_abundancyEulerProd _).trans (hC hn)⟩

end Nat

namespace ArithmeticFunction

/-- **Gronwall's unconditional divisor-sum upper bound**: there exists $C > 0$ such that for all
$n \ge 3$, $\sigma_1(n) \le C \, n \log \log n$. -/
theorem exists_sigma_one_le_mul_log_log :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 3 ≤ n →
      (sigma 1 n : ℝ) ≤ C * (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := Nat.exists_abundancyIndex_le_log_log
  refine ⟨C, hC_pos, fun {n} hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hab := hC hn
  have hcast : (n.abundancyIndex : ℝ) = (sigma 1 n : ℝ) / (n : ℝ) := by
    rw [Nat.abundancyIndex_eq_sigma_one_div]; push_cast; rfl
  rw [hcast, div_le_iff₀ hn_pos] at hab
  linarith

end ArithmeticFunction

/-! ### Section 2: Explicit and asymptotic imaginary quadratic & Hurwitz class number bounds -/

namespace QuadraticOrder

open Finset

private lemma fact_not_isSquare_neg_natCast {d : ℕ} (hd : 0 < d) :
    Fact (¬ IsSquare (-(d : ℤ))) :=
  ⟨fun ⟨r, hr⟩ ↦ by
    have : (0 : ℤ) < d := Int.natCast_pos.mpr hd
    nlinarith [sq_nonneg r]⟩

private lemma reducedFormWeight_bounds_of_mem {Δ : ℕ} {f : TauCeti.BinaryQuadraticForm ℤ}
    (hf : f ∈ TauCeti.reducedForms Δ) :
    (1 / 3 : ℚ) ≤ TauCeti.reducedFormWeight f ∧ TauCeti.reducedFormWeight f ≤ 1 := by
  have ha : f.a ≠ 0 := (TauCeti.a_pos_of_mem_reducedForms hf).ne'
  by_cases h₁ : f.b = 0 ∧ f.a = f.c
  · obtain ⟨a, b, c⟩ := f
    change b = 0 ∧ a = c at h₁
    obtain ⟨rfl, rfl⟩ := h₁
    rw [TauCeti.reducedFormWeight_self_zero_self]
    norm_num
  · by_cases h₂ : f.a = f.b ∧ f.b = f.c
    · obtain ⟨a, b, c⟩ := f
      change a ≠ 0 at ha
      change a = b ∧ b = c at h₂
      obtain ⟨rfl, hc⟩ := h₂
      obtain rfl := hc.symm
      rw [TauCeti.reducedFormWeight_self_self_self ha]
      norm_num
    · rw [TauCeti.reducedFormWeight_eq_one h₁ h₂]
      norm_num

/-- For every natural number $\Delta$, the Hurwitz class number $H(\Delta)$ never exceeds the
cardinality of `TauCeti.reducedForms Δ`. -/
theorem hurwitzClassNumber_le_card_reducedForms (Δ : ℕ) :
    (TauCeti.hurwitzClassNumber Δ : ℝ) ≤ (#(TauCeti.reducedForms Δ) : ℝ) := by
  rcases eq_or_ne Δ 0 with rfl | hΔ
  · simp [TauCeti.hurwitzClassNumber_zero, TauCeti.reducedForms_zero]
    norm_num
  · rw [TauCeti.hurwitzClassNumber_of_ne_zero hΔ, Rat.cast_sum, card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun f hf ↦ ?_
    exact_mod_cast (reducedFormWeight_bounds_of_mem hf).2

/-- For every nonzero natural number $\Delta \ne 0$, the cardinality of `TauCeti.reducedForms Δ`
is at most $3 H(\Delta)$. -/
theorem card_reducedForms_le_three_mul_hurwitzClassNumber {Δ : ℕ} (hΔ : Δ ≠ 0) :
    (#(TauCeti.reducedForms Δ) : ℝ) ≤ 3 * (TauCeti.hurwitzClassNumber Δ : ℝ) := by
  rw [TauCeti.hurwitzClassNumber_of_ne_zero hΔ, Rat.cast_sum, Finset.mul_sum, card_eq_sum_ones,
    Nat.cast_sum]
  refine Finset.sum_le_sum fun f hf ↦ ?_
  have hw : (1 : ℚ) ≤ 3 * TauCeti.reducedFormWeight f := by
    linarith [(reducedFormWeight_bounds_of_mem hf).1]
  exact_mod_cast hw

/-- **Explicit fundamental imaginary quadratic class number bound**: for every negative fundamental
discriminant $-d < 0$ ($d \in \mathbb{N}$), the number of primitive reduced forms of discriminant
$-d$ satisfies $\#\mathrm{primitiveReducedForms}(d) \le \sqrt{d}\,(2 + \log d)$. -/
theorem card_primitiveReducedForms_le_of_isFundamentalDiscr {d : ℕ}
    (hfund : Int.IsFundamentalDiscr (-(d : ℤ))) :
    (#(TauCeti.primitiveReducedForms d) : ℝ) ≤ Real.sqrt (d : ℝ) * (2 + Real.log (d : ℝ)) := by
  have hd_pos : 0 < d := by have := hfund.ne_zero; omega
  have : NeZero d := ⟨hd_pos.ne'⟩
  let D : ℤ := -(d : ℤ)
  have hD_fund : D.IsFundamentalDiscr := hfund
  have : Fact (¬ IsSquare D) := fact_not_isSquare_neg_natCast hd_pos
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hD_neg : (D : ℚ) < 0 := by exact_mod_cast (by omega : D < 0)
  have : NumberField.IsTotallyComplex K := QuadraticAlgebra.isTotallyComplex_iff.mpr hD_neg
  have hdiscr : NumberField.discr K = -(d : ℤ) := by
    rw [TauCeti.QuadraticOrder.discr_quadraticAlgebra_eq_fundamentalDiscrPart D
      hD_fund.emod_four_eq_zero_or_one, hD_fund.fundamentalDiscrPart_eq]
  have hcl_eq : NumberField.classNumber K = #(TauCeti.primitiveReducedForms d) :=
    TauCeti.BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms d hfund
  have hbd := NumberField.classNumber_le_card_units_mul_sqrt_discr_mul_log hK
  rw [hcl_eq, hdiscr, Int.natAbs_neg, Int.natAbs_natCast] at hbd
  have hw_le : (Nat.card (𝓞 K)ˣ : ℝ) ≤ 6 := by
    rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr hK]
    split_ifs <;> norm_num
  have hpi3 : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hw_div_le : (Nat.card (𝓞 K)ˣ : ℝ) / (2 * Real.pi) ≤ 1 :=
    (div_le_one (by positivity)).mpr (hw_le.trans hpi3)
  have hrhs_nn : 0 ≤ Real.sqrt (d : ℝ) * (2 + Real.log (d : ℝ)) := by
    have h2log_nn : 0 ≤ 2 + Real.log (d : ℝ) := by
      linarith [Real.log_nonneg (by exact_mod_cast hd_pos : (1 : ℝ) ≤ (d : ℝ))]
    positivity
  calc (#(TauCeti.primitiveReducedForms d) : ℝ)
      ≤ (Nat.card (𝓞 K)ˣ : ℝ) * Real.sqrt (d : ℝ) * (2 + Real.log (d : ℝ)) / (2 * Real.pi) := hbd
    _ = ((Nat.card (𝓞 K)ˣ : ℝ) / (2 * Real.pi)) * (Real.sqrt (d : ℝ) * (2 + Real.log (d : ℝ))) :=
        by ring
    _ ≤ 1 * (Real.sqrt (d : ℝ) * (2 + Real.log (d : ℝ))) :=
        mul_le_mul_of_nonneg_right hw_div_le hrhs_nn
    _ = Real.sqrt (d : ℝ) * (2 + Real.log (d : ℝ)) := one_mul _

/-- **Explicit arbitrary-conductor imaginary quadratic order class number bound**: for every
natural number $\Delta$,
$\#\mathrm{primitiveReducedForms}(\Delta) \le \sqrt{\Delta}\,(2 + \log \Delta)
\prod_{p \mid \Delta} (1 + 1 / p)$. -/
theorem card_primitiveReducedForms_le_sqrt_mul_log_mul_prod (Δ : ℕ) :
    (#(TauCeti.primitiveReducedForms Δ) : ℝ) ≤
      Real.sqrt (Δ : ℝ) * (2 + Real.log (Δ : ℝ)) *
        ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ)) := by
  rcases eq_or_ne Δ 0 with rfl | hΔ0
  · have hemp : TauCeti.primitiveReducedForms 0 = ∅ :=
      Finset.subset_empty.mp (TauCeti.reducedForms_zero ▸
        TauCeti.primitiveReducedForms_subset_reducedForms 0)
    simp [hemp]
  by_cases hmod : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1
  · have : NeZero Δ := ⟨hΔ0⟩
    let D : ℤ := -(Δ : ℤ)
    have hD_quad : D.IsQuadraticDiscr := hmod
    have hD_ne : D ≠ 0 := by omega
    have hD_neg : D < 0 := by omega
    let f : ℕ := D.conductorPart
    let D₀ : ℤ := D.fundamentalDiscrPart
    have hf_pos : 0 < f := Int.conductorPart_pos hD_quad hD_ne
    have : NeZero f := ⟨hf_pos.ne'⟩
    have hD₀_fund : D₀.IsFundamentalDiscr := Int.isFundamentalDiscr_fundamentalDiscrPart hD_ne
    have hD_eq : D = (f : ℤ) ^ 2 * D₀ :=
      Int.eq_conductorPart_sq_mul_fundamentalDiscrPart hD_quad hD_ne
    have hD₀_neg : D₀ < 0 := by
      have hf2_pos : (0 : ℤ) < (f : ℤ) ^ 2 := by positivity
      by_contra hge
      push Not at hge
      have : (0 : ℤ) ≤ (f : ℤ) ^ 2 * D₀ := mul_nonneg hf2_pos.le hge
      linarith
    let d : ℕ := D₀.natAbs
    have hD₀_eq : D₀ = -(d : ℤ) := by omega
    have hd_fund : Int.IsFundamentalDiscr (-(d : ℤ)) := hD₀_eq ▸ hD₀_fund
    have hd_pos : 0 < d := by have := hD₀_fund.ne_zero; omega
    have : NeZero d := ⟨hd_pos.ne'⟩
    have hΔ_eq : Δ = f ^ 2 * d := by
      have hZ : -(Δ : ℤ) = (f : ℤ) ^ 2 * -(d : ℤ) := by
        change D = (f : ℤ) ^ 2 * -(d : ℤ)
        rw [← hD₀_eq]
        exact hD_eq
      have hZ' : (Δ : ℤ) = ((f ^ 2 * d : ℕ) : ℤ) := by push_cast; linarith
      exact Int.ofNat.inj hZ'
    have : Fact (¬ IsSquare (-(d : ℤ))) := fact_not_isSquare_neg_natCast hd_pos
    let K := QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0
    have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
    have hdiscr : NumberField.discr K = -(d : ℤ) := by
      rw [TauCeti.QuadraticOrder.discr_quadraticAlgebra_eq_fundamentalDiscrPart (-(d : ℤ))
        hd_fund.emod_four_eq_zero_or_one, hd_fund.fundamentalDiscrPart_eq]
    have hpic_eq :
        Nat.card (TauCeti.GlobalNumberFields.Pic
          (TauCeti.GlobalNumberFields.intAddMulOrder K f)) =
          #(TauCeti.primitiveReducedForms Δ) :=
      TauCeti.BinaryQuadraticForm.card_pic_intAddMulOrder_eq_card_primitiveReducedForms hK
        (by rw [hdiscr, hΔ_eq]; push_cast; ring)
    have hcl_K : NumberField.classNumber K = #(TauCeti.primitiveReducedForms d) :=
      TauCeti.BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms d hd_fund
    have hcox :=
      TauCeti.GlobalNumberFields.NumberFieldOrder.card_pic_intAddMulOrder_eq (F := ℝ) hK f
    set I : ℕ :=
      (Units.map ((TauCeti.GlobalNumberFields.intAddMulOrder K f).toRingOfIntegers.val :
        (TauCeti.GlobalNumberFields.intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index
    have hI_pos : 1 ≤ I := by
      by_contra hI0
      have hI_eq0 : I = 0 := by omega
      have hf_ne_bot : Ideal.span {(f : 𝓞 K)} ≠ ⊥ := by
        rw [ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
        exact hf_pos.ne'
      have : Finite (𝓞 K ⧸ Ideal.span {(f : 𝓞 K)}) :=
        Ideal.finiteQuotientOfFreeOfNeBot _ hf_ne_bot
      have htot :=
        TauCeti.GlobalNumberFields.NumberFieldOrder.card_pic_intAddMulOrder_mul_index_mul_totient
          hK f
      change _ * I * _ = _ at htot
      rw [hI_eq0, mul_zero, zero_mul] at htot
      exact (Nat.mul_pos Nat.card_pos Nat.card_pos).ne' htot.symm
    have hdiv_I_le :
        (Nat.card (ClassGroup (𝓞 K)) : ℝ) * (f : ℝ) / (I : ℝ) ≤
          (#(TauCeti.primitiveReducedForms d) : ℝ) * (f : ℝ) := by
      have hcl_card : Nat.card (ClassGroup (𝓞 K)) = NumberField.classNumber K :=
        Nat.card_eq_fintype_card
      rw [hcl_card, hcl_K]
      exact div_le_self (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (by exact_mod_cast hI_pos)
    let χ := TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr K)
      (TauCeti.Multiquadratic.isFundamentalDiscr_discr hK)
    have hprod_le :
        ∏ p ∈ f.primeFactors, (1 - (χ p : ℝ) / (p : ℝ)) ≤
          ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ)) := by
      have hsub : f.primeFactors ⊆ Δ.primeFactors := by
        refine Nat.primeFactors_mono ?_ hΔ0
        rw [hΔ_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self f two_ne_zero) d
      have hfactor_le :
          ∏ p ∈ f.primeFactors, (1 - (χ p : ℝ) / (p : ℝ)) ≤
            ∏ p ∈ f.primeFactors, (1 + 1 / (p : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) fun p hp ↦ ?_
        · have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
            Nat.ofNat_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).two_le
          have hχ1 : (χ p : ℝ) ≤ 1 := by
            exact_mod_cast TauCeti.Multiquadratic.fundamentalDiscriminantChar_le_one _ _
          have hdiv1 : (χ p : ℝ) / (p : ℝ) ≤ 1 :=
            (div_le_one (by linarith)).mpr (hχ1.trans (by linarith))
          linarith
        · have hp_pos : (0 : ℝ) < (p : ℝ) :=
            Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
          have hneg1 : (-1 : ℝ) ≤ (χ p : ℝ) := by
            rcases TauCeti.Multiquadratic.fundamentalDiscriminantChar_isQuadratic
                (TauCeti.Multiquadratic.isFundamentalDiscr_discr hK) p with h | h | h <;>
              simp [χ, h]
          have : -(1 / (p : ℝ)) ≤ (χ p : ℝ) / (p : ℝ) := by
            rw [← neg_div]; exact div_le_div_of_nonneg_right hneg1 hp_pos.le
          linarith
      exact hfactor_le.trans
        (Finset.prod_le_prod_of_subset_of_one_le₀ hsub
          (fun p _ ↦ by positivity)
          (fun p _ _ ↦ by
            have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
            linarith))
    have hprod_f_nn : 0 ≤ ∏ p ∈ f.primeFactors, (1 - (χ p : ℝ) / (p : ℝ)) := by
      refine Finset.prod_nonneg fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
        Nat.ofNat_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).two_le
      have hχ1 : (χ p : ℝ) ≤ 1 := by
        exact_mod_cast TauCeti.Multiquadratic.fundamentalDiscriminantChar_le_one _ _
      have hdiv1 : (χ p : ℝ) / (p : ℝ) ≤ 1 :=
        (div_le_one (by linarith)).mpr (hχ1.trans (by linarith))
      linarith
    have hd_le_Δ : (d : ℝ) ≤ (Δ : ℝ) := by
      have : d ≤ Δ := by
        rw [hΔ_eq]
        exact Nat.le_mul_of_pos_left d (pow_pos hf_pos 2)
      exact_mod_cast this
    have hlog_le : 2 + Real.log (d : ℝ) ≤ 2 + Real.log (Δ : ℝ) :=
      add_le_add_right (Real.log_le_log (by exact_mod_cast hd_pos) hd_le_Δ) 2
    have hsqrt_eq : Real.sqrt (d : ℝ) * (f : ℝ) = Real.sqrt (Δ : ℝ) := by
      have hΔ_cast : (Δ : ℝ) = (f : ℝ) ^ 2 * (d : ℝ) := by
        have := congrArg (Nat.cast : ℕ → ℝ) hΔ_eq
        push_cast at this
        exact this
      rw [hΔ_cast, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg f), mul_comm]
    have hprod_Δ_nn : 0 ≤ ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ)) :=
      Finset.prod_nonneg fun _ _ ↦ by positivity
    rw [← hpic_eq]
    calc (Nat.card (TauCeti.GlobalNumberFields.Pic
            (TauCeti.GlobalNumberFields.intAddMulOrder K f)) : ℝ)
        = (Nat.card (ClassGroup (𝓞 K)) : ℝ) * (f : ℝ) / (I : ℝ) *
            ∏ p ∈ f.primeFactors, (1 - (χ p : ℝ) / (p : ℝ)) := hcox
      _ ≤ ((#(TauCeti.primitiveReducedForms d) : ℝ) * (f : ℝ)) *
            ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ)) :=
          mul_le_mul hdiv_I_le hprod_le hprod_f_nn
            (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ ≤ ((Real.sqrt (d : ℝ) * (2 + Real.log (d : ℝ))) * (f : ℝ)) *
            ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (card_primitiveReducedForms_le_of_isFundamentalDiscr hd_fund) (Nat.cast_nonneg f))
            hprod_Δ_nn
      _ = (Real.sqrt (d : ℝ) * (f : ℝ)) * (2 + Real.log (d : ℝ)) *
            ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ)) := by ring
      _ = Real.sqrt (Δ : ℝ) * (2 + Real.log (d : ℝ)) *
            ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ)) := by rw [hsqrt_eq]
      _ ≤ Real.sqrt (Δ : ℝ) * (2 + Real.log (Δ : ℝ)) *
            ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg _)) hprod_Δ_nn
  · have hmod' : Δ % 4 = 1 ∨ Δ % 4 = 2 := by omega
    have hemp : TauCeti.primitiveReducedForms Δ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf
      exact Finset.notMem_empty f
        (TauCeti.reducedForms_eq_empty_of_mod_four_eq_one_or_two hmod' ▸
          TauCeti.primitiveReducedForms_subset_reducedForms Δ hf)
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hΔ0)
    have h2log_nn : 0 ≤ 2 + Real.log (Δ : ℝ) := by linarith [Real.log_nonneg hΔ1]
    have hprod_nn : 0 ≤ ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ)) :=
      Finset.prod_nonneg fun _ _ ↦ by positivity
    positivity

/-- **Explicit reduced-form count bound**: for every natural number $\Delta$,
$\#\mathrm{reducedForms}(\Delta) \le \sqrt{\Delta}\,(2 + \log \Delta)\,I(\Delta)
\prod_{p \mid \Delta} (1 + 1 / p)$. -/
theorem card_reducedForms_le_sqrt_mul_log_mul_abundancy_mul_prod (Δ : ℕ) :
    (#(TauCeti.reducedForms Δ) : ℝ) ≤
      Real.sqrt (Δ : ℝ) * (2 + Real.log (Δ : ℝ)) * (Δ.abundancyIndex : ℝ) *
        ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ)) := by
  rcases eq_or_ne Δ 0 with rfl | hΔ0
  · simp [TauCeti.reducedForms_zero]
  rw [TauCeti.BinaryQuadraticForm.card_reducedForms hΔ0, Nat.cast_sum]
  have h2log_Δ_nn : 0 ≤ 2 + Real.log (Δ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hΔ0)
    linarith [Real.log_nonneg h1]
  have hprod_Δ_nn : 0 ≤ ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ)) :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  have hterm :
      ∀ g ∈ Δ.divisors.filter (fun g ↦ g ^ 2 ∣ Δ),
        (#(TauCeti.primitiveReducedForms (Δ / g ^ 2)) : ℝ) ≤
          (1 / (g : ℝ)) *
            (Real.sqrt (Δ : ℝ) * (2 + Real.log (Δ : ℝ)) *
              ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ))) := by
    intro g hg
    obtain ⟨hg_div, hg_sq⟩ := Finset.mem_filter.mp hg
    have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg_div
    have hquot_pos : 0 < Δ / g ^ 2 :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hΔ0) hg_sq) (pow_pos hg_pos 2)
    have hquot_le : ((Δ / g ^ 2 : ℕ) : ℝ) ≤ (Δ : ℝ) := by
      exact_mod_cast Nat.div_le_self Δ (g ^ 2)
    have hsqrt_quot : Real.sqrt ((Δ / g ^ 2 : ℕ) : ℝ) = Real.sqrt (Δ : ℝ) / (g : ℝ) := by
      have hcast : ((Δ / g ^ 2 : ℕ) : ℝ) = (Δ : ℝ) / (g : ℝ) ^ 2 := by
        have hmul : g ^ 2 * (Δ / g ^ 2) = Δ := Nat.mul_div_cancel' hg_sq
        have hmulR : (g : ℝ) ^ 2 * ((Δ / g ^ 2 : ℕ) : ℝ) = (Δ : ℝ) := by
          have := congrArg (Nat.cast : ℕ → ℝ) hmul
          push_cast at this
          exact this
        exact eq_div_of_mul_eq (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hg_pos.ne'))
          (by linarith)
      rw [hcast, Real.sqrt_div (Nat.cast_nonneg Δ), Real.sqrt_sq (Nat.cast_nonneg g)]
    have hlog_quot : 2 + Real.log ((Δ / g ^ 2 : ℕ) : ℝ) ≤ 2 + Real.log (Δ : ℝ) :=
      add_le_add_right (Real.log_le_log (by exact_mod_cast hquot_pos) hquot_le) 2
    have hprod_quot :
        ∏ p ∈ (Δ / g ^ 2).primeFactors, (1 + 1 / (p : ℝ)) ≤
          ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ)) := by
      have hdvd_quot : Δ / g ^ 2 ∣ Δ := ⟨g ^ 2, (Nat.div_mul_cancel hg_sq).symm⟩
      exact Finset.prod_le_prod_of_subset_of_one_le₀
        (Nat.primeFactors_mono hdvd_quot hΔ0)
        (fun p _ ↦ by positivity)
        (fun p _ _ ↦ by
          have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
          linarith)
    have hprod_quot_nn : 0 ≤ ∏ p ∈ (Δ / g ^ 2).primeFactors, (1 + 1 / (p : ℝ)) :=
      Finset.prod_nonneg fun _ _ ↦ by positivity
    calc (#(TauCeti.primitiveReducedForms (Δ / g ^ 2)) : ℝ)
        ≤ Real.sqrt ((Δ / g ^ 2 : ℕ) : ℝ) * (2 + Real.log ((Δ / g ^ 2 : ℕ) : ℝ)) *
            ∏ p ∈ (Δ / g ^ 2).primeFactors, (1 + 1 / (p : ℝ)) :=
          card_primitiveReducedForms_le_sqrt_mul_log_mul_prod (Δ / g ^ 2)
      _ ≤ (Real.sqrt (Δ : ℝ) / (g : ℝ)) * (2 + Real.log (Δ : ℝ)) *
            ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ)) := by
          rw [hsqrt_quot]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hlog_quot (by positivity))
            hprod_quot hprod_quot_nn (by positivity)
      _ = (1 / (g : ℝ)) *
            (Real.sqrt (Δ : ℝ) * (2 + Real.log (Δ : ℝ)) *
              ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ))) := by ring
  have hsum_inv_le :
      (∑ g ∈ Δ.divisors.filter (fun g ↦ g ^ 2 ∣ Δ), (1 : ℝ) / (g : ℝ)) ≤
        (Δ.abundancyIndex : ℝ) := by
    rw [Nat.cast_abundancyIndex_eq_sum_one_div_divisors_real hΔ0]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
      by positivity
  have hfac_nn :
      0 ≤ Real.sqrt (Δ : ℝ) * (2 + Real.log (Δ : ℝ)) *
        ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ)) := by positivity
  calc (∑ g ∈ Δ.divisors.filter (fun g ↦ g ^ 2 ∣ Δ),
          (#(TauCeti.primitiveReducedForms (Δ / g ^ 2)) : ℝ))
      ≤ ∑ g ∈ Δ.divisors.filter (fun g ↦ g ^ 2 ∣ Δ),
          (1 / (g : ℝ)) *
            (Real.sqrt (Δ : ℝ) * (2 + Real.log (Δ : ℝ)) *
              ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ))) := Finset.sum_le_sum hterm
    _ = (∑ g ∈ Δ.divisors.filter (fun g ↦ g ^ 2 ∣ Δ), (1 : ℝ) / (g : ℝ)) *
          (Real.sqrt (Δ : ℝ) * (2 + Real.log (Δ : ℝ)) *
            ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ))) := (Finset.sum_mul _ _ _).symm
    _ ≤ (Δ.abundancyIndex : ℝ) *
          (Real.sqrt (Δ : ℝ) * (2 + Real.log (Δ : ℝ)) *
            ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ))) :=
        mul_le_mul_of_nonneg_right hsum_inv_le hfac_nn
    _ = Real.sqrt (Δ : ℝ) * (2 + Real.log (Δ : ℝ)) * (Δ.abundancyIndex : ℝ) *
          ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ)) := by ring

/-- **Explicit Hurwitz class number upper bound**: for every natural number $\Delta$,
$H(\Delta) \le \sqrt{\Delta}\,(2 + \log \Delta)\,I(\Delta) \prod_{p \mid \Delta} (1 + 1 / p)$. -/
theorem hurwitzClassNumber_le_sqrt_mul_log_mul_abundancy_mul_prod (Δ : ℕ) :
    (TauCeti.hurwitzClassNumber Δ : ℝ) ≤
      Real.sqrt (Δ : ℝ) * (2 + Real.log (Δ : ℝ)) * (Δ.abundancyIndex : ℝ) *
        ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ)) :=
  (hurwitzClassNumber_le_card_reducedForms Δ).trans
    (card_reducedForms_le_sqrt_mul_log_mul_abundancy_mul_prod Δ)

/-- **Asymptotic imaginary quadratic order class number bound**: there exists $C > 0$ such that for
every integer $\Delta \ge 3$,
$\#\mathrm{primitiveReducedForms}(\Delta) \le C \sqrt{\Delta}\,\log \Delta\,\log \log \Delta$. -/
theorem exists_card_primitiveReducedForms_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {Δ : ℕ}, 3 ≤ Δ →
      (#(TauCeti.primitiveReducedForms Δ) : ℝ) ≤
        C * Real.sqrt (Δ : ℝ) * Real.log (Δ : ℝ) * Real.log (Real.log (Δ : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := Nat.exists_prod_primeFactors_one_add_inv_le_log_log
  refine ⟨3 * C₁, by positivity, fun {Δ} hΔ ↦ ?_⟩
  have hlog1 : 1 < Real.log (Δ : ℝ) := by
    have hexp : Real.exp 1 < (Δ : ℝ) := Real.exp_one_lt_three.trans_le (by exact_mod_cast hΔ)
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp
  have h2log : 2 + Real.log (Δ : ℝ) ≤ 3 * Real.log (Δ : ℝ) := by linarith
  have hprod_nn : 0 ≤ ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ)) :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  calc (#(TauCeti.primitiveReducedForms Δ) : ℝ)
      ≤ Real.sqrt (Δ : ℝ) * (2 + Real.log (Δ : ℝ)) *
          ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ)) :=
        card_primitiveReducedForms_le_sqrt_mul_log_mul_prod Δ
    _ ≤ Real.sqrt (Δ : ℝ) * (3 * Real.log (Δ : ℝ)) *
          (C₁ * Real.log (Real.log (Δ : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2log (Real.sqrt_nonneg _)) (hC₁ hΔ) hprod_nn
          (by positivity)
    _ = (3 * C₁) * Real.sqrt (Δ : ℝ) * Real.log (Δ : ℝ) * Real.log (Real.log (Δ : ℝ)) := by ring

/-- **Unweighted Kronecker reduced-form upper bound**: there exists $C > 0$ such that for every
integer $\Delta \ge 3$,
$\#\mathrm{reducedForms}(\Delta) \le C \sqrt{\Delta}\,\log \Delta\,(\log \log \Delta)^2$. -/
theorem exists_card_reducedForms_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {Δ : ℕ}, 3 ≤ Δ →
      (#(TauCeti.reducedForms Δ) : ℝ) ≤
        C * Real.sqrt (Δ : ℝ) * Real.log (Δ : ℝ) * (Real.log (Real.log (Δ : ℝ))) ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := Nat.exists_abundancyEulerProd_le_log_log
  refine ⟨3 * C₁ ^ 2, by positivity, fun {Δ} hΔ ↦ ?_⟩
  have hlog1 : 1 < Real.log (Δ : ℝ) := by
    have hexp : Real.exp 1 < (Δ : ℝ) := Real.exp_one_lt_three.trans_le (by exact_mod_cast hΔ)
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp
  have hll_pos : 0 < Real.log (Real.log (Δ : ℝ)) := Real.log_pos hlog1
  have h2log : 2 + Real.log (Δ : ℝ) ≤ 3 * Real.log (Δ : ℝ) := by linarith
  have hab_le : (Δ.abundancyIndex : ℝ) ≤ C₁ * Real.log (Real.log (Δ : ℝ)) :=
    (Nat.abundancyIndex_le_abundancyEulerProd Δ).trans (hC₁ hΔ)
  have hprod_le :
      ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ)) ≤ C₁ * Real.log (Real.log (Δ : ℝ)) :=
    (Nat.prod_primeFactors_one_add_inv_le_abundancyEulerProd Δ).trans (hC₁ hΔ)
  have hab_nn : 0 ≤ (Δ.abundancyIndex : ℝ) := by exact_mod_cast Nat.abundancyIndex_nonneg Δ
  have hprod_nn : 0 ≤ ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ)) :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  calc (#(TauCeti.reducedForms Δ) : ℝ)
      ≤ Real.sqrt (Δ : ℝ) * (2 + Real.log (Δ : ℝ)) * (Δ.abundancyIndex : ℝ) *
          ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ)) :=
        card_reducedForms_le_sqrt_mul_log_mul_abundancy_mul_prod Δ
    _ = (Real.sqrt (Δ : ℝ) * (2 + Real.log (Δ : ℝ))) *
          ((Δ.abundancyIndex : ℝ) * ∏ p ∈ Δ.primeFactors, (1 + 1 / (p : ℝ))) := by ring
    _ ≤ (Real.sqrt (Δ : ℝ) * (3 * Real.log (Δ : ℝ))) *
          ((C₁ * Real.log (Real.log (Δ : ℝ))) * (C₁ * Real.log (Real.log (Δ : ℝ)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2log (Real.sqrt_nonneg _))
          (mul_le_mul hab_le hprod_le hprod_nn (by positivity))
          (mul_nonneg hab_nn hprod_nn) (by positivity)
    _ = (3 * C₁ ^ 2) * Real.sqrt (Δ : ℝ) * Real.log (Δ : ℝ) *
          (Real.log (Real.log (Δ : ℝ))) ^ 2 := by ring

/-- **Lenstra's Hurwitz–Kronecker class number upper bound** (Lenstra 1987, Proposition 1.8):
there exists $C > 0$ such that for every integer $\Delta \ge 3$,
$H(\Delta) \le C \sqrt{\Delta}\,\log \Delta\,(\log \log \Delta)^2$. -/
theorem exists_hurwitzClassNumber_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {Δ : ℕ}, 3 ≤ Δ →
      (TauCeti.hurwitzClassNumber Δ : ℝ) ≤
        C * Real.sqrt (Δ : ℝ) * Real.log (Δ : ℝ) * (Real.log (Real.log (Δ : ℝ))) ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := exists_card_reducedForms_le
  exact ⟨C, hC_pos, fun hΔ ↦ (hurwitzClassNumber_le_card_reducedForms _).trans (hC hΔ)⟩

/-- Uniform reduced-form upper envelope over any discriminant interval $\Delta \le 4 n$ ($n \ge 3$):
there exists $C > 0$ such that whenever $3 \le n$ and $\Delta \le 4 n$,
$\#\mathrm{reducedForms}(\Delta) \le C \sqrt{n}\,\log n\,(\log \log n)^2$. -/
theorem exists_card_reducedForms_le_of_le_four_mul :
    ∃ C : ℝ, 0 < C ∧ ∀ {Δ n : ℕ}, 3 ≤ n → Δ ≤ 4 * n →
      (#(TauCeti.reducedForms Δ) : ℝ) ≤
        C * Real.sqrt (n : ℝ) * Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_card_reducedForms_le
  have hlog3_gt1 : 1 < Real.log (3 : ℝ) := by
    simpa using Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
  have hll3_pos : 0 < Real.log (Real.log (3 : ℝ)) := Real.log_pos hlog3_gt1
  let K₁ : ℝ := Real.log 4 + 1
  let K₂ : ℝ := Real.log K₁ / Real.log (Real.log (3 : ℝ)) + 1
  have hK₁_gt1 : 1 < K₁ := by
    have : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
    dsimp [K₁]; linarith
  have hK₂_pos : 0 < K₂ := by
    have : 0 < Real.log K₁ := Real.log_pos hK₁_gt1
    dsimp [K₂]; positivity
  refine ⟨C₀ * 2 * K₁ * K₂ ^ 2, by positivity, fun {Δ n} hn hΔ_le ↦ ?_⟩
  have hn_log1 : 1 < Real.log (n : ℝ) := by
    have hexp : Real.exp 1 < (n : ℝ) := Real.exp_one_lt_three.trans_le (by exact_mod_cast hn)
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp
  have hn_ll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hn_log1
  by_cases hΔ3 : 3 ≤ Δ
  · have hΔ_le_r : (Δ : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hΔ_le
    have hΔ_pos_r : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
    have hΔ_log1 : 1 < Real.log (Δ : ℝ) := by
      have hexp : Real.exp 1 < (Δ : ℝ) := Real.exp_one_lt_three.trans_le (by exact_mod_cast hΔ3)
      simpa using Real.log_lt_log (Real.exp_pos 1) hexp
    have hΔ_ll_pos : 0 < Real.log (Real.log (Δ : ℝ)) := Real.log_pos hΔ_log1
    have hsqrt_le : Real.sqrt (Δ : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      calc Real.sqrt (Δ : ℝ)
          ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt hΔ_le_r
        _ = 2 * Real.sqrt (n : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq zero_le_two]
    have hlog4n_le : Real.log (4 * (n : ℝ)) ≤ K₁ * Real.log (n : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      dsimp [K₁]
      nlinarith
    have hlog_le : Real.log (Δ : ℝ) ≤ K₁ * Real.log (n : ℝ) :=
      (Real.log_le_log hΔ_pos_r hΔ_le_r).trans hlog4n_le
    have hll_mono3 : Real.log (Real.log (3 : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log (by positivity)
        (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
    have hll_le : Real.log (Real.log (Δ : ℝ)) ≤ K₂ * Real.log (Real.log (n : ℝ)) := by
      have h1 : Real.log (Real.log (Δ : ℝ)) ≤ Real.log (K₁ * Real.log (n : ℝ)) :=
        Real.log_le_log (by positivity) hlog_le
      rw [Real.log_mul (by positivity) (by positivity)] at h1
      have h2 : Real.log K₁ ≤ (Real.log K₁ / Real.log (Real.log (3 : ℝ))) *
          Real.log (Real.log (n : ℝ)) := by
        calc Real.log K₁
            = (Real.log K₁ / Real.log (Real.log (3 : ℝ))) * Real.log (Real.log (3 : ℝ)) :=
              (div_mul_cancel₀ _ hll3_pos.ne').symm
          _ ≤ (Real.log K₁ / Real.log (Real.log (3 : ℝ))) * Real.log (Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hll_mono3
                (div_nonneg (Real.log_pos hK₁_gt1).le hll3_pos.le)
      dsimp [K₂]
      linarith
    have hll_sq_le :
        (Real.log (Real.log (Δ : ℝ))) ^ 2 ≤ (K₂ * Real.log (Real.log (n : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hΔ_ll_pos.le hll_le 2
    calc (#(TauCeti.reducedForms Δ) : ℝ)
        ≤ C₀ * Real.sqrt (Δ : ℝ) * Real.log (Δ : ℝ) * (Real.log (Real.log (Δ : ℝ))) ^ 2 :=
          hC₀ hΔ3
      _ = C₀ * (Real.sqrt (Δ : ℝ) * Real.log (Δ : ℝ)) * (Real.log (Real.log (Δ : ℝ))) ^ 2 :=
          by ring
      _ ≤ C₀ * ((2 * Real.sqrt (n : ℝ)) * (K₁ * Real.log (n : ℝ))) *
            (K₂ * Real.log (Real.log (n : ℝ))) ^ 2 := by
          have hmul1 :
              Real.sqrt (Δ : ℝ) * Real.log (Δ : ℝ) ≤
                (2 * Real.sqrt (n : ℝ)) * (K₁ * Real.log (n : ℝ)) :=
            mul_le_mul hsqrt_le hlog_le (by positivity) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hmul1 hC₀_pos.le) hll_sq_le
            (sq_nonneg _) (by positivity)
      _ = (C₀ * 2 * K₁ * K₂ ^ 2) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) *
            (Real.log (Real.log (n : ℝ))) ^ 2 := by ring
  · push Not at hΔ3
    have hemp : TauCeti.reducedForms Δ = ∅ := by
      interval_cases Δ
      · exact TauCeti.reducedForms_zero
      · exact TauCeti.reducedForms_eq_empty_of_mod_four_eq_one_or_two (Or.inl rfl)
      · exact TauCeti.reducedForms_eq_empty_of_mod_four_eq_one_or_two (Or.inr rfl)
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    have hlog_n_pos : 0 < Real.log (n : ℝ) := by linarith
    positivity

/-- Uniform Hurwitz class number upper envelope over any discriminant interval $\Delta \le 4 n$
($n \ge 3$): there exists $C > 0$ such that whenever $3 \le n$ and $\Delta \le 4 n$,
$H(\Delta) \le C \sqrt{n}\,\log n\,(\log \log n)^2$. -/
theorem exists_hurwitzClassNumber_le_of_le_four_mul :
    ∃ C : ℝ, 0 < C ∧ ∀ {Δ n : ℕ}, 3 ≤ n → Δ ≤ 4 * n →
      (TauCeti.hurwitzClassNumber Δ : ℝ) ≤
        C * Real.sqrt (n : ℝ) * Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := exists_card_reducedForms_le_of_le_four_mul
  exact ⟨C, hC_pos, fun hn hΔ ↦ (hurwitzClassNumber_le_card_reducedForms _).trans (hC hn hΔ)⟩

/-! ### Section 3: Concrete witnesses comparing `hurwitzClassNumber` and `reducedForms` -/

/-- Concrete benchmark checks at $\Delta = 12$ and $\Delta = 15$:
at the non-fundamental discriminant $-12 = 2^2 (-3)$, $H(12) = 4 / 3 < 2 =
\#\mathrm{reducedForms}(12)$ due to the weight-$1/3$ form $2(x^2 + xy + y^2)$, whereas at the
fundamental discriminant $-15$, $H(15) = 2 = \#\mathrm{reducedForms}(15)$. -/
theorem hurwitzClassNumber_and_reducedForms_twelve_fifteen_witness :
    TauCeti.hurwitzClassNumber 12 = 4 / 3 ∧
      #(TauCeti.reducedForms 12) = 2 ∧
      (TauCeti.hurwitzClassNumber 12 : ℝ) < (#(TauCeti.reducedForms 12) : ℝ) ∧
      TauCeti.hurwitzClassNumber 15 = 2 ∧
      #(TauCeti.reducedForms 15) = 2 := by
  refine ⟨TauCeti.hurwitzClassNumber_twelve, by decide +kernel, ?_,
    TauCeti.hurwitzClassNumber_fifteen, by decide +kernel⟩
  rw [TauCeti.hurwitzClassNumber_twelve, (by decide +kernel : #(TauCeti.reducedForms 12) = 2)]
  norm_num

end QuadraticOrder

end
