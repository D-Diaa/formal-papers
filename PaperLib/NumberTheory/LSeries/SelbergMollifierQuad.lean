/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.NumberTheory.Analytic.SelbergMollifier
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Selberg's Squarefree Zeta Mollifier and Shifted Quadratic Forms

This module constructs Selberg's explicit squarefree Dirichlet-polynomial mollifier
`M_X(s) = ∑_{A ∈ Q_X} λ_A * (∏_{p ∈ A} p) ^ (-s)` for `riemannZeta` in `namespace PaperLib.LSeries`
and establishes all algebraic, coefficient, analytic, and quadratic-form estimates required for
Selberg's zero-density theorem near the critical line:

1. **Downward-closed prime-set support and Selberg coefficients**:
   `selbergPrimeSets N` consists of all finite sets `A` of primes with `∏_{p ∈ A} p ≤ N`. Setting
   `c_p = p ^ (-(1 + 2 * δ))` and choosing the Cauchy–Schwarz optimal shift density
   `ξ₀(A) = (-1) ^ |A| * (∏_{p ∈ A} (1 - p ^ (-(1 + 2 * δ)))⁻¹) / S_{N, δ}` in
   `AnalyticNumberTheory.selbergCoeff` gives `λ(∅) = 1` and the exact uniform bound `|λ(A)| ≤ 1`
   for all `A ∈ selbergPrimeSets N`.
2. **Entireness and vertical-strip bounds for `selbergMollifierPoly`**:
   `selbergMollifierPoly X δ` is entire on `ℂ`, satisfies
   `‖M_X(z) - 1‖ ≤ (1 / 4) * 2 ^ (-(z.re - 4))` on `4 ≤ z.re` (hence is nonvanishing with positive
   real part on `Re z ≥ 4`), and satisfies `‖M_X(z)‖ ≤ 2 * √X` for `X ≥ 1` and `1 / 2 ≤ z.re`.
3. **Shifted diagonal quadratic forms at `1 + 2 * δ` and `1 - 2 * δ`**:
   by `AnalyticNumberTheory.sum_selbergShift_sq_eq_double_sum`,
   - at `s₀ = 1 + 2 * δ` (`0 < δ ≤ 1 / 2`, `X ≥ 4`, `X ^ (-2 * δ) ≤ 1 / 2`), the diagonal form
     equals `1 / S_{⌊X⌋₊, δ}` and satisfies `(riemannZeta (1 + 2 * δ)).re / S_{⌊X⌋₊, δ} ≤
     1 + 4 * X ^ (-2 * δ)`;
   - at `s₁ = 1 - 2 * δ` (`0 < δ < 1 / 2`), the diagonal form is a sum of nonnegative squares while
     `(riemannZeta (1 - 2 * δ)).re < 0`, so their product is `≤ 0`.

## Main definitions

- `PaperLib.LSeries.selbergPrimeSets`: downward-closed `Finset (Finset ℕ)` of prime sets with
  product at most `N`.
- `PaperLib.LSeries.selbergMollifierWeight`: normalized Selberg mollifier coefficients `λ_A` for
  `A ∈ selbergPrimeSets ⌊X⌋₊`.
- `PaperLib.LSeries.selbergMollifierPoly`: squarefree Dirichlet polynomial `M_X(s)`.

## Main results

- `PaperLib.LSeries.prod_pos_of_forall_prime`,
  `PaperLib.LSeries.prod_injOn_prime_finset`,
  `PaperLib.LSeries.coprime_prod_sdiff_of_prime`: positivity, product injectivity, and symmetric
  difference coprimality on finite sets of primes.
- `PaperLib.LSeries.selbergMollifierWeight_empty`,
  `PaperLib.LSeries.abs_selbergMollifierWeight_le_one`: `λ(∅) = 1` (`@[simp]`) and `|λ(A)| ≤ 1`.
- `PaperLib.LSeries.selbergMollifierPoly_def`,
  `PaperLib.LSeries.differentiable_selbergMollifierPoly`,
  `PaperLib.LSeries.norm_selbergMollifierPoly_sub_one_le_of_four_le_re`,
  `PaperLib.LSeries.norm_selbergMollifierPoly_le_two_mul_sqrt_of_half_le_re`: definitional
  expansion, entireness (`@[fun_prop]`), `Re z ≥ 4` tail bound, and `Re z ≥ 1 / 2` growth bound.
- `PaperLib.LSeries.selbergMollifier_quadForm_pos_le`,
  `PaperLib.LSeries.selbergMollifier_quadForm_neg_nonpos`: upper bounds for the `1 + 2 * δ` and
  `1 - 2 * δ` diagonal residues.

## References

- A. Selberg, *Contributions to the theory of the Riemann zeta-function*, Arch. Math. Naturv. B
  **48** (1946), no. 5, 89–155, §§3–4.
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed. (rev. D. R. Heath-Brown),
  Oxford University Press, 1986, ISBN 978-0-19-853369-6, §9.22.
-/

public section

open Complex Filter MeasureTheory Real Set Topology
open scoped Interval

namespace PaperLib.LSeries

/-! ### 1. Downward-Closed Squarefree Prime Sets and Factorization Helpers -/

/-- Finite sets `A` of primes with squarefree product `∏ p ∈ A, p ≤ N`. -/
def selbergPrimeSets (N : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 N).powerset.filter fun A ↦ (∀ p ∈ A, p.Prime) ∧ ∏ p ∈ A, p ≤ N

theorem mem_selbergPrimeSets_iff {N : ℕ} {A : Finset ℕ} :
    A ∈ selbergPrimeSets N ↔ A ⊆ Finset.Icc 1 N ∧ (∀ p ∈ A, p.Prime) ∧ ∏ p ∈ A, p ≤ N := by
  simp [selbergPrimeSets]

@[simp]
theorem empty_mem_selbergPrimeSets_iff {N : ℕ} :
    (∅ : Finset ℕ) ∈ selbergPrimeSets N ↔ 1 ≤ N := by
  simp [selbergPrimeSets]

theorem selbergPrimeSets_downward {N : ℕ} ⦃A B : Finset ℕ⦄ (hAB : A ⊆ B)
    (hB : B ∈ selbergPrimeSets N) : A ∈ selbergPrimeSets N := by
  simp only [selbergPrimeSets, Finset.mem_filter, Finset.mem_powerset] at hB ⊢
  refine ⟨hAB.trans hB.1, fun p hp ↦ hB.2.1 p (hAB hp), ?_⟩
  exact (Finset.prod_le_prod_of_subset_of_one_le hAB fun p hp _ ↦
    (hB.2.1 p hp).one_lt.le).trans hB.2.2

theorem prod_pos_of_forall_prime {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    0 < ∏ p ∈ A, p :=
  Finset.prod_pos fun p hp ↦ (hA p hp).pos

theorem prod_injOn_prime_finset {A B : Finset ℕ} (hA : ∀ p ∈ A, p.Prime)
    (hB : ∀ p ∈ B, p.Prime) (hEq : ∏ p ∈ A, p = ∏ p ∈ B, p) : A = B := by
  ext q
  constructor
  · intro hqA
    by_contra hqB
    have hq_prime : q.Prime := hA q hqA
    have hdvd : q ∣ ∏ p ∈ B, p := hEq ▸ Finset.dvd_prod_of_mem _ hqA
    have hcop : Nat.Coprime q (∏ p ∈ B, p) :=
      Nat.Coprime.prod_right fun p hpB ↦ hq_prime.coprime_iff_not_dvd.mpr fun hqp ↦
        hqB (((Nat.prime_dvd_prime_iff_eq hq_prime (hB p hpB)).mp hqp) ▸ hpB)
    exact hq_prime.not_dvd_one (hcop.dvd_of_dvd_mul_right (by simpa using hdvd))
  · intro hqB
    by_contra hqA
    have hq_prime : q.Prime := hB q hqB
    have hdvd : q ∣ ∏ p ∈ A, p := hEq.symm ▸ Finset.dvd_prod_of_mem _ hqB
    have hcop : Nat.Coprime q (∏ p ∈ A, p) :=
      Nat.Coprime.prod_right fun p hpA ↦ hq_prime.coprime_iff_not_dvd.mpr fun hqp ↦
        hqA (((Nat.prime_dvd_prime_iff_eq hq_prime (hA p hpA)).mp hqp) ▸ hpA)
    exact hq_prime.not_dvd_one (hcop.dvd_of_dvd_mul_right (by simpa using hdvd))

theorem coprime_prod_sdiff_of_prime {A B : Finset ℕ} (hA : ∀ p ∈ A, p.Prime)
    (hB : ∀ p ∈ B, p.Prime) :
    Nat.Coprime (∏ p ∈ A \ B, p) (∏ q ∈ B \ A, q) := by
  refine Nat.Coprime.prod_left fun p hp ↦ Nat.Coprime.prod_right fun q hq ↦ ?_
  obtain ⟨hpA, hpB⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqB, _⟩ := Finset.mem_sdiff.mp hq
  exact (hA p hpA).coprime_iff_not_dvd.mpr fun hpq ↦
    hpB (((Nat.prime_dvd_prime_iff_eq (hA p hpA) (hB q hqB)).mp hpq) ▸ hqB)

private lemma prod_prime_subset_dvd {A : Finset ℕ} {n : ℕ}
    (hA : ∀ p ∈ A, p.Prime ∧ p ∣ n) : (∏ p ∈ A, p) ∣ n := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp := hA p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime ∧ q ∣ n := fun q hq ↦ hA q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps]
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hqs ↦ hp.1.coprime_iff_not_dvd.mpr fun hpq ↦
        hps (((Nat.prime_dvd_prime_iff_eq hp.1 (hs q hqs).1).mp hpq) ▸ hqs)
    exact hcop.mul_dvd_of_dvd_of_dvd hp.2 (ih hs)

private lemma primeFactors_mem_selbergPrimeSets {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    n.primeFactors ∈ selbergPrimeSets N := by
  have hn0 : n ≠ 0 := by omega
  have hdvd : (∏ p ∈ n.primeFactors, p) ∣ n :=
    prod_prime_subset_dvd fun p hp ↦
      ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
  have hprod_le : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd (by omega) hdvd
  simp only [selbergPrimeSets, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ Nat.prime_of_mem_primeFactors hp, hprod_le.trans hnN⟩
  rw [Finset.mem_Icc]
  exact ⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le,
    (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hnN⟩

/-! ### 2. Normalized Selberg Mollifier Weights and Uniform `|λ(A)| ≤ 1` Bound -/

private noncomputable def mollifierEulerWeight (δ : ℝ) (p : ℕ) : ℝ :=
  if 2 ≤ p then ((p : ℝ) ^ (1 + 2 * δ) - 1)⁻¹ else 0

private lemma mollifierEulerWeight_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (p : ℕ) :
    0 ≤ mollifierEulerWeight δ p := by
  dsimp only [mollifierEulerWeight]
  split_ifs with hp
  · have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hrp : (1 : ℝ) < (p : ℝ) ^ (1 + 2 * δ) := Real.one_lt_rpow hp1 (by linarith)
    exact inv_nonneg.mpr (sub_nonneg.mpr hrp.le)
  · exact le_rfl

private lemma rpow_neg_mul_one_add_eulerWeight {δ : ℝ} (hδ : 0 ≤ δ) {p : ℕ} (hp : 2 ≤ p) :
    (p : ℝ) ^ (-(1 + 2 * δ)) * (1 + mollifierEulerWeight δ p) = mollifierEulerWeight δ p ∧
      (1 - (p : ℝ) ^ (-(1 + 2 * δ))) * (1 + mollifierEulerWeight δ p) = 1 := by
  dsimp only [mollifierEulerWeight]
  simp only [hp, ↓reduceIte]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  set y : ℝ := (p : ℝ) ^ (1 + 2 * δ)
  have hy1 : 1 < y := Real.one_lt_rpow hp1 (by linarith)
  have hy_pos : 0 < y := by linarith
  have hy_sub_ne : y - 1 ≠ 0 := by linarith
  have hneg : (p : ℝ) ^ (-(1 + 2 * δ)) = y⁻¹ := Real.rpow_neg hp_pos.le (1 + 2 * δ)
  rw [hneg]
  constructor
  · field_simp [hy_pos.ne', hy_sub_ne]
    ring
  · field_simp [hy_pos.ne', hy_sub_ne]
    ring

private noncomputable def mollifierNormSum (N : ℕ) (δ : ℝ) : ℝ :=
  ∑ A ∈ selbergPrimeSets N, ∏ p ∈ A, mollifierEulerWeight δ p

private lemma one_le_mollifierNormSum {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 ≤ mollifierNormSum N δ := by
  dsimp only [mollifierNormSum]
  have hemp : (∅ : Finset ℕ) ∈ selbergPrimeSets N := empty_mem_selbergPrimeSets_iff.mpr hN
  calc (1 : ℝ) = ∏ p ∈ (∅ : Finset ℕ), mollifierEulerWeight δ p := by simp
    _ ≤ ∑ A ∈ selbergPrimeSets N, ∏ p ∈ A, mollifierEulerWeight δ p :=
      Finset.single_le_sum (f := fun A : Finset ℕ ↦ ∏ p ∈ A, mollifierEulerWeight δ p)
        (fun _ _ ↦ Finset.prod_nonneg fun p _ ↦ mollifierEulerWeight_nonneg hδ p) hemp

private noncomputable def mollifierOptShift (N : ℕ) (δ : ℝ) (A : Finset ℕ) : ℝ :=
  (-1 : ℝ) ^ A.card * (∏ p ∈ A, (1 + mollifierEulerWeight δ p)) / mollifierNormSum N δ

/-- Normalized Selberg mollifier weight `λ_A` for `A ∈ selbergPrimeSets ⌊X⌋₊` and shift `δ`. -/
noncomputable def selbergMollifierWeight (X δ : ℝ) (A : Finset ℕ) : ℝ :=
  if A ∈ selbergPrimeSets ⌊X⌋₊ then
    AnalyticNumberTheory.selbergCoeff (selbergPrimeSets ⌊X⌋₊)
      (mollifierOptShift ⌊X⌋₊ δ) (fun p : ℕ ↦ (p : ℝ) ^ (-(1 + 2 * δ))) A
  else 0

theorem selbergMollifierWeight_eq_zero_of_notMem {X δ : ℝ} {A : Finset ℕ}
    (hA : A ∉ selbergPrimeSets ⌊X⌋₊) :
    selbergMollifierWeight X δ A = 0 := by
  simp [selbergMollifierWeight, hA]

/-- At the empty prime set (`m = 1`), `selbergMollifierWeight X δ ∅ = 1` whenever `1 ≤ X` and
`0 ≤ δ`. -/
@[simp]
theorem selbergMollifierWeight_empty {X δ : ℝ} (hX : 1 ≤ X) (hδ : 0 ≤ δ) :
    selbergMollifierWeight X δ ∅ = 1 := by
  have hN : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  have hemp : (∅ : Finset ℕ) ∈ selbergPrimeSets ⌊X⌋₊ := empty_mem_selbergPrimeSets_iff.mpr hN
  have hS_pos : 0 < mollifierNormSum ⌊X⌋₊ δ :=
    zero_lt_one.trans_le (one_le_mollifierNormSum hN hδ)
  dsimp only [selbergMollifierWeight]
  simp only [hemp, ↓reduceIte, AnalyticNumberTheory.selbergCoeff_def]
  have hfilt : (selbergPrimeSets ⌊X⌋₊).filter
      (fun F ↦ Disjoint (∅ : Finset ℕ) F ∧ (∅ : Finset ℕ) ∪ F ∈ selbergPrimeSets ⌊X⌋₊) =
      selbergPrimeSets ⌊X⌋₊ := by
    ext F
    simp
  rw [hfilt]
  have hterm : ∀ F ∈ selbergPrimeSets ⌊X⌋₊,
      (-1 : ℝ) ^ F.card * (∏ p ∈ F, (p : ℝ) ^ (-(1 + 2 * δ))) *
        mollifierOptShift ⌊X⌋₊ δ (∅ ∪ F) =
      (∏ p ∈ F, mollifierEulerWeight δ p) / mollifierNormSum ⌊X⌋₊ δ := by
    intro F hF
    have hFp : ∀ p ∈ F, 2 ≤ p := fun p hp ↦
      ((Finset.mem_filter.mp hF).2.1 p hp).two_le
    rw [Finset.empty_union]
    dsimp only [mollifierOptShift]
    have hsign : (-1 : ℝ) ^ F.card * (-1 : ℝ) ^ F.card = 1 := by
      rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
    have hprod : (∏ p ∈ F, (p : ℝ) ^ (-(1 + 2 * δ))) *
        (∏ p ∈ F, (1 + mollifierEulerWeight δ p)) =
        ∏ p ∈ F, mollifierEulerWeight δ p := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p hp ↦
        (rpow_neg_mul_one_add_eulerWeight hδ (hFp p hp)).1
    calc (-1 : ℝ) ^ F.card * (∏ p ∈ F, (p : ℝ) ^ (-(1 + 2 * δ))) *
            ((-1 : ℝ) ^ F.card * (∏ p ∈ F, (1 + mollifierEulerWeight δ p)) /
              mollifierNormSum ⌊X⌋₊ δ)
        = ((-1 : ℝ) ^ F.card * (-1 : ℝ) ^ F.card) *
            ((∏ p ∈ F, (p : ℝ) ^ (-(1 + 2 * δ))) *
              (∏ p ∈ F, (1 + mollifierEulerWeight δ p))) /
            mollifierNormSum ⌊X⌋₊ δ := by ring
      _ = (∏ p ∈ F, mollifierEulerWeight δ p) / mollifierNormSum ⌊X⌋₊ δ := by
          rw [hsign, one_mul, hprod]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  exact div_self hS_pos.ne'

/-- **Uniform coefficient bound**: `|selbergMollifierWeight X δ A| ≤ 1` for all `X ≥ 1`, `δ ≥ 0`,
and `A : Finset ℕ`. -/
theorem abs_selbergMollifierWeight_le_one {X δ : ℝ} (hX : 1 ≤ X) (hδ : 0 ≤ δ) (A : Finset ℕ) :
    |selbergMollifierWeight X δ A| ≤ 1 := by
  classical
  set Q := selbergPrimeSets ⌊X⌋₊
  dsimp only [selbergMollifierWeight]
  split_ifs with hA
  · have hN : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
    have hS_pos : 0 < mollifierNormSum ⌊X⌋₊ δ :=
      zero_lt_one.trans_le (one_le_mollifierNormSum hN hδ)
    let Fset := Q.filter fun F ↦ Disjoint A F ∧ A ∪ F ∈ Q
    have hrew : (-1 : ℝ) ^ A.card * mollifierNormSum ⌊X⌋₊ δ *
        AnalyticNumberTheory.selbergCoeff Q (mollifierOptShift ⌊X⌋₊ δ)
          (fun p : ℕ ↦ (p : ℝ) ^ (-(1 + 2 * δ))) A =
        (∏ p ∈ A, (1 + mollifierEulerWeight δ p)) *
          ∑ F ∈ Fset, ∏ p ∈ F, mollifierEulerWeight δ p := by
      rw [AnalyticNumberTheory.selbergCoeff_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun F hF ↦ ?_
      obtain ⟨hFQ, hdisj, _⟩ := Finset.mem_filter.mp hF
      have hFp : ∀ p ∈ F, 2 ≤ p := fun p hp ↦ ((Finset.mem_filter.mp hFQ).2.1 p hp).two_le
      dsimp only [mollifierOptShift]
      rw [Finset.card_union_of_disjoint hdisj, pow_add,
        Finset.prod_union hdisj]
      have hprodF : (∏ p ∈ F, (p : ℝ) ^ (-(1 + 2 * δ))) *
          (∏ p ∈ F, (1 + mollifierEulerWeight δ p)) =
          ∏ p ∈ F, mollifierEulerWeight δ p := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun p hp ↦
          (rpow_neg_mul_one_add_eulerWeight hδ (hFp p hp)).1
      have hsignA : (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ A.card = 1 := by
        rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
      have hsignF : (-1 : ℝ) ^ F.card * (-1 : ℝ) ^ F.card = 1 := by
        rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
      calc (-1 : ℝ) ^ A.card * mollifierNormSum ⌊X⌋₊ δ *
              ((-1 : ℝ) ^ F.card * (∏ p ∈ F, (p : ℝ) ^ (-(1 + 2 * δ))) *
                ((-1 : ℝ) ^ A.card * (-1 : ℝ) ^ F.card *
                  ((∏ p ∈ A, (1 + mollifierEulerWeight δ p)) *
                    (∏ p ∈ F, (1 + mollifierEulerWeight δ p))) /
                  mollifierNormSum ⌊X⌋₊ δ))
          = ((-1 : ℝ) ^ A.card * (-1 : ℝ) ^ A.card) *
              ((-1 : ℝ) ^ F.card * (-1 : ℝ) ^ F.card) *
              (mollifierNormSum ⌊X⌋₊ δ / mollifierNormSum ⌊X⌋₊ δ) *
              (∏ p ∈ A, (1 + mollifierEulerWeight δ p)) *
              ((∏ p ∈ F, (p : ℝ) ^ (-(1 + 2 * δ))) *
                (∏ p ∈ F, (1 + mollifierEulerWeight δ p))) := by ring
        _ = (∏ p ∈ A, (1 + mollifierEulerWeight δ p)) *
              ∏ p ∈ F, mollifierEulerWeight δ p := by
            rw [hsignA, hsignF, div_self hS_pos.ne', hprodF]
            ring
    have hnn_rhs : 0 ≤ (∏ p ∈ A, (1 + mollifierEulerWeight δ p)) *
        ∑ F ∈ Fset, ∏ p ∈ F, mollifierEulerWeight δ p :=
      mul_nonneg
        (Finset.prod_nonneg fun p _ ↦ add_nonneg zero_le_one (mollifierEulerWeight_nonneg hδ p))
        (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun p _ ↦ mollifierEulerWeight_nonneg hδ p)
    -- Expand `∏ p ∈ A, (1 + w p) = ∑ E ∈ A.powerset, ∏ p ∈ E, w p` and inject `(E, F) ↦ E ∪ F`
    -- into `Q`.
    have hub_rhs : (∏ p ∈ A, (1 + mollifierEulerWeight δ p)) *
          (∑ F ∈ Fset, ∏ p ∈ F, mollifierEulerWeight δ p) ≤
        mollifierNormSum ⌊X⌋₊ δ := by
      have hexpA : (∏ p ∈ A, (1 + mollifierEulerWeight δ p)) =
          ∑ E ∈ A.powerset, ∏ p ∈ E, mollifierEulerWeight δ p := by
        have hcomm : (∏ p ∈ A, (1 + mollifierEulerWeight δ p)) =
            ∏ p ∈ A, (mollifierEulerWeight δ p + 1) :=
          Finset.prod_congr rfl fun _ _ ↦ add_comm _ _
        rw [hcomm, Finset.prod_add (mollifierEulerWeight δ) (fun _ ↦ (1 : ℝ)) A]
        simp
      rw [hexpA, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      let P := A.powerset ×ˢ Fset
      have hmemQ : ∀ x ∈ P, x.1 ∪ x.2 ∈ Q := by
        intro x hx
        obtain ⟨hxE, hxF⟩ := Finset.mem_product.mp hx
        have hEA : x.1 ⊆ A := Finset.mem_powerset.mp hxE
        have hAF : A ∪ x.2 ∈ Q := (Finset.mem_filter.mp hxF).2.2
        exact selbergPrimeSets_downward (Finset.union_subset_union_left hEA) hAF
      have hinj : ∀ x ∈ P, ∀ y ∈ P, x.1 ∪ x.2 = y.1 ∪ y.2 → x = y := by
        intro x hx y hy hEq
        obtain ⟨hxE, hxF⟩ := Finset.mem_product.mp hx
        obtain ⟨hyE, hyF⟩ := Finset.mem_product.mp hy
        have hEA : x.1 ⊆ A := Finset.mem_powerset.mp hxE
        have hYA : y.1 ⊆ A := Finset.mem_powerset.mp hyE
        have hdX : Disjoint A x.2 := (Finset.mem_filter.mp hxF).2.1
        have hdY : Disjoint A y.2 := (Finset.mem_filter.mp hyF).2.1
        have h1 : x.1 = (x.1 ∪ x.2) ∩ A := by
          ext p
          simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun hp ↦ ⟨Or.inl hp, hEA hp⟩,
            fun ⟨h, hpA⟩ ↦ h.elim id fun hp2 ↦ False.elim (Finset.disjoint_left.mp hdX hpA hp2)⟩
        have h2 : y.1 = (y.1 ∪ y.2) ∩ A := by
          ext p
          simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun hp ↦ ⟨Or.inl hp, hYA hp⟩,
            fun ⟨h, hpA⟩ ↦ h.elim id fun hp2 ↦ False.elim (Finset.disjoint_left.mp hdY hpA hp2)⟩
        have h3 : x.2 = (x.1 ∪ x.2) \ A := by
          ext p
          simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun hp2 ↦ ⟨Or.inr hp2, fun hpA ↦ Finset.disjoint_left.mp hdX hpA hp2⟩,
            fun ⟨h, hpA⟩ ↦ h.elim (fun hp1 ↦ False.elim (hpA (hEA hp1))) id⟩
        have h4 : y.2 = (y.1 ∪ y.2) \ A := by
          ext p
          simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun hp2 ↦ ⟨Or.inr hp2, fun hpA ↦ Finset.disjoint_left.mp hdY hpA hp2⟩,
            fun ⟨h, hpA⟩ ↦ h.elim (fun hp1 ↦ False.elim (hpA (hYA hp1))) id⟩
        exact Prod.ext (by rw [h1, h2, hEq]) (by rw [h3, h4, hEq])
      have hterm_eq : ∀ x ∈ P,
          (∏ p ∈ x.1, mollifierEulerWeight δ p) * (∏ p ∈ x.2, mollifierEulerWeight δ p) =
            ∏ p ∈ x.1 ∪ x.2, mollifierEulerWeight δ p := by
        intro x hx
        obtain ⟨hxE, hxF⟩ := Finset.mem_product.mp hx
        have hdisj : Disjoint x.1 x.2 :=
          Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hxE)
            (Finset.mem_filter.mp hxF).2.1
        exact (Finset.prod_union hdisj).symm
      have himg : (∑ B ∈ P.image (fun x ↦ x.1 ∪ x.2), ∏ p ∈ B, mollifierEulerWeight δ p) =
          ∑ x ∈ P, ∏ p ∈ x.1 ∪ x.2, mollifierEulerWeight δ p :=
        Finset.sum_image hinj
      rw [Finset.sum_congr rfl hterm_eq, ← himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun B hB ↦ by rcases Finset.mem_image.mp hB with ⟨x, hx, rfl⟩; exact hmemQ x hx)
        (fun B _ _ ↦ Finset.prod_nonneg fun p _ ↦ mollifierEulerWeight_nonneg hδ p)
    have habs_lhs : |(-1 : ℝ) ^ A.card * mollifierNormSum ⌊X⌋₊ δ *
          AnalyticNumberTheory.selbergCoeff Q (mollifierOptShift ⌊X⌋₊ δ)
            (fun p : ℕ ↦ (p : ℝ) ^ (-(1 + 2 * δ))) A| =
        mollifierNormSum ⌊X⌋₊ δ *
          |AnalyticNumberTheory.selbergCoeff Q (mollifierOptShift ⌊X⌋₊ δ)
            (fun p : ℕ ↦ (p : ℝ) ^ (-(1 + 2 * δ))) A| := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hS_pos]
    have hle_mul : mollifierNormSum ⌊X⌋₊ δ *
        |AnalyticNumberTheory.selbergCoeff Q (mollifierOptShift ⌊X⌋₊ δ)
          (fun p : ℕ ↦ (p : ℝ) ^ (-(1 + 2 * δ))) A| ≤
        mollifierNormSum ⌊X⌋₊ δ * 1 := by
      rw [mul_one, ← habs_lhs, hrew, abs_of_nonneg hnn_rhs]
      exact hub_rhs
    exact le_of_mul_le_mul_left hle_mul hS_pos
  · simp

/-! ### 3. Squarefree Mollifier Dirichlet Polynomial and Analytic Strip Bounds -/

/-- Selberg's squarefree Dirichlet-polynomial mollifier
`M_X(s) = ∑ A ∈ selbergPrimeSets ⌊X⌋₊, selbergMollifierWeight X δ A * (∏ p ∈ A, p) ^ (-s)`. -/
noncomputable def selbergMollifierPoly (X δ : ℝ) (s : ℂ) : ℂ :=
  ∑ A ∈ selbergPrimeSets ⌊X⌋₊,
    (selbergMollifierWeight X δ A : ℂ) * ((∏ p ∈ A, p : ℕ) : ℂ) ^ (-s)

/-- Definitional sum expansion of `selbergMollifierPoly`. -/
theorem selbergMollifierPoly_def (X δ : ℝ) (s : ℂ) :
    selbergMollifierPoly X δ s =
      ∑ A ∈ selbergPrimeSets ⌊X⌋₊,
        (selbergMollifierWeight X δ A : ℂ) * ((∏ p ∈ A, p : ℕ) : ℂ) ^ (-s) := by
  unfold selbergMollifierPoly
  rfl

/-- `selbergMollifierPoly X δ` is entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_selbergMollifierPoly (X δ : ℝ) :
    Differentiable ℂ (selbergMollifierPoly X δ) := by
  unfold selbergMollifierPoly
  refine Differentiable.fun_sum fun A hA ↦ ?_
  have hpos : 0 < ∏ p ∈ A, p :=
    prod_pos_of_forall_prime (Finset.mem_filter.mp hA).2.1
  have hne : ((∏ p ∈ A, p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  refine Differentiable.const_mul ?_ _
  have heq : (fun s : ℂ ↦ ((∏ p ∈ A, p : ℕ) : ℂ) ^ (-s)) =
      fun s : ℂ ↦ Complex.exp (Complex.log ((∏ p ∈ A, p : ℕ) : ℂ) * (-s)) := by
    ext s
    rw [Complex.cpow_def_of_ne_zero hne]
  rw [heq]
  fun_prop

private lemma summable_and_tsum_inv_fourth_ge_two :
    Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2) ^ 4) ∧
      (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ 4) ≤ 1 / 4 := by
  have htele : HasSum (fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1 := by
    have h1 : ∀ k : ℕ, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
        1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := fun k ↦ by
      have ha : (k : ℝ) + 1 ≠ 0 := by positivity
      have hb : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    simp_rw [h1]
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by rw [← h1 k]; positivity) 1).mpr ?_
    have hpar : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
        1 - 1 / ((N : ℝ) + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
    simp_rw [hpar]
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hdom := htele.summable.mul_left (1 / 4 : ℝ)
  have hpt : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ 4 ≤
      (1 / 4 : ℝ) * ((1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
    intro k
    rw [one_div_mul_one_div]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hsq1 : (4 : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
    have hsq2 : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
    have hpow4 : 4 * (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ ((k : ℝ) + 2) ^ 4 := by
      calc 4 * (((k : ℝ) + 1) * ((k : ℝ) + 2))
          ≤ ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 2) ^ 2 :=
            mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
        _ = ((k : ℝ) + 2) ^ 4 := by ring
    exact one_div_le_one_div_of_le (by positivity) hpow4
  have hsum4 : Summable fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2) ^ 4 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt hdom
  have hle := hsum4.tsum_le_tsum hpt hdom
  rw [tsum_mul_left, htele.tsum_eq, mul_one] at hle
  exact ⟨hsum4, hle⟩

/-- On the half-plane `4 ≤ z.re` (for `X ≥ 1` and `δ ≥ 0`),
`‖selbergMollifierPoly X δ z - 1‖ ≤ (1 / 4) * 2 ^ (-(z.re - 4))`. -/
theorem norm_selbergMollifierPoly_sub_one_le_of_four_le_re {X δ : ℝ} (hX : 1 ≤ X) (hδ : 0 ≤ δ)
    {z : ℂ} (hz : 4 ≤ z.re) :
    ‖selbergMollifierPoly X δ z - 1‖ ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(z.re - 4)) := by
  have hN : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  set Q := selbergPrimeSets ⌊X⌋₊
  have hemp : (∅ : Finset ℕ) ∈ Q := empty_mem_selbergPrimeSets_iff.mpr hN
  have hsplit : selbergMollifierPoly X δ z - 1 =
      ∑ A ∈ Q.erase ∅, (selbergMollifierWeight X δ A : ℂ) * ((∏ p ∈ A, p : ℕ) : ℂ) ^ (-z) := by
    rw [selbergMollifierPoly, ← Finset.add_sum_erase _ _ hemp,
      selbergMollifierWeight_empty hX hδ, Finset.prod_empty, Nat.cast_one, Complex.one_cpow,
      Complex.ofReal_one, one_mul, add_sub_cancel_left]
  rw [hsplit]
  calc ‖∑ A ∈ Q.erase ∅, (selbergMollifierWeight X δ A : ℂ) * ((∏ p ∈ A, p : ℕ) : ℂ) ^ (-z)‖
      ≤ ∑ A ∈ Q.erase ∅, ‖(selbergMollifierWeight X δ A : ℂ) * ((∏ p ∈ A, p : ℕ) : ℂ) ^ (-z)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ A ∈ Q.erase ∅, ((1 / ((∏ p ∈ A, p : ℕ) : ℝ) ^ 4) * (2 : ℝ) ^ (-(z.re - 4))) := by
        refine Finset.sum_le_sum fun A hA ↦ ?_
        obtain ⟨hA_ne, hAQ⟩ := Finset.mem_erase.mp hA
        have hAp := (Finset.mem_filter.mp hAQ).2.1
        obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA_ne
        have hm_ge2 : 2 ≤ ∏ p ∈ A, p := by
          have hp₀2 : 2 ≤ p₀ := (hAp p₀ hp₀).two_le
          have hdvd : p₀ ∣ ∏ p ∈ A, p := Finset.dvd_prod_of_mem _ hp₀
          exact hp₀2.trans (Nat.le_of_dvd (prod_pos_of_forall_prime hAp) hdvd)
        set m : ℝ := ((∏ p ∈ A, p : ℕ) : ℝ)
        have hm_pos : 0 < m := by dsimp [m]; exact_mod_cast (by omega : 0 < ∏ p ∈ A, p)
        have hm2 : (2 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast hm_ge2
        have hm_cast : ((∏ p ∈ A, p : ℕ) : ℂ) = (m : ℂ) := (Complex.ofReal_natCast _).symm
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, neg_re]
        have hw_le := abs_selbergMollifierWeight_le_one hX hδ A
        have hrp_eq : m ^ (-z.re) = (1 / m ^ 4) * m ^ (-(z.re - 4)) := by
          rw [one_div, ← Real.rpow_natCast m 4, ← Real.rpow_neg hm_pos.le,
            ← Real.rpow_add hm_pos, Nat.cast_ofNat]
          congr 1
          ring
        have hm_dec : m ^ (-(z.re - 4)) ≤ (2 : ℝ) ^ (-(z.re - 4)) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_two hm2 (by linarith)
        rw [hrp_eq]
        calc |selbergMollifierWeight X δ A| * (1 / m ^ 4 * m ^ (-(z.re - 4)))
            ≤ 1 * (1 / m ^ 4 * (2 : ℝ) ^ (-(z.re - 4))) :=
              mul_le_mul hw_le
                (mul_le_mul_of_nonneg_left hm_dec (by positivity))
                (by positivity) zero_le_one
          _ = (1 / m ^ 4) * (2 : ℝ) ^ (-(z.re - 4)) := one_mul _
    _ = (∑ A ∈ Q.erase ∅, (1 : ℝ) / ((∏ p ∈ A, p : ℕ) : ℝ) ^ 4) * (2 : ℝ) ^ (-(z.re - 4)) := by
        rw [← Finset.sum_mul]
    _ ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(z.re - 4)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hinj : Set.InjOn (fun A : Finset ℕ ↦ ∏ p ∈ A, p) (Q.erase ∅ : Set (Finset ℕ)) :=
          fun A₁ hA₁ A₂ hA₂ hEq ↦
            prod_injOn_prime_finset
              (Finset.mem_filter.mp (Finset.mem_erase.mp hA₁).2).2.1
              (Finset.mem_filter.mp (Finset.mem_erase.mp hA₂).2).2.1 hEq
        have hsub : (Q.erase ∅).image (fun A : Finset ℕ ↦ ∏ p ∈ A, p) ⊆ Finset.Icc 2 ⌊X⌋₊ := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨A, hA, rfl⟩
          obtain ⟨hA_ne, hAQ⟩ := Finset.mem_erase.mp hA
          obtain ⟨_, hAp, hAprod⟩ := Finset.mem_filter.mp hAQ
          obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA_ne
          have hm2 : 2 ≤ ∏ p ∈ A, p :=
            (hAp p₀ hp₀).two_le.trans
              (Nat.le_of_dvd (prod_pos_of_forall_prime hAp) (Finset.dvd_prod_of_mem _ hp₀))
          exact Finset.mem_Icc.mpr ⟨hm2, hAprod⟩
        have himgQ : (∑ m ∈ (Q.erase ∅).image (fun A : Finset ℕ ↦ ∏ p ∈ A, p),
            (1 : ℝ) / (m : ℝ) ^ 4) =
            ∑ A ∈ Q.erase ∅, (1 : ℝ) / ((∏ p ∈ A, p : ℕ) : ℝ) ^ 4 :=
          Finset.sum_image hinj
        have hsub2 : Finset.Icc 2 ⌊X⌋₊ ⊆ (Finset.range ⌊X⌋₊).image (fun k : ℕ ↦ k + 2) := by
          intro m hm
          obtain ⟨hm2, hmN⟩ := Finset.mem_Icc.mp hm
          exact Finset.mem_image.mpr ⟨m - 2, Finset.mem_range.mpr (by omega), by omega⟩
        have himg2 : (∑ m ∈ (Finset.range ⌊X⌋₊).image (fun k : ℕ ↦ k + 2),
            (1 : ℝ) / (m : ℝ) ^ 4) =
            ∑ k ∈ Finset.range ⌊X⌋₊, (1 : ℝ) / (((k + 2 : ℕ) : ℝ)) ^ 4 :=
          Finset.sum_image fun a _ b _ h ↦ by omega
        calc (∑ A ∈ Q.erase ∅, (1 : ℝ) / ((∏ p ∈ A, p : ℕ) : ℝ) ^ 4)
            = ∑ m ∈ (Q.erase ∅).image (fun A : Finset ℕ ↦ ∏ p ∈ A, p), (1 : ℝ) / (m : ℝ) ^ 4 :=
              himgQ.symm
          _ ≤ ∑ m ∈ Finset.Icc 2 ⌊X⌋₊, (1 : ℝ) / (m : ℝ) ^ 4 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
          _ ≤ ∑ k ∈ Finset.range ⌊X⌋₊, (1 : ℝ) / ((k : ℝ) + 2) ^ 4 := by
              refine (Finset.sum_le_sum_of_subset_of_nonneg hsub2
                fun _ _ _ ↦ by positivity).trans_eq ?_
              rw [himg2]
              exact Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl
          _ ≤ ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ 4 :=
              summable_and_tsum_inv_fourth_ge_two.1.sum_le_tsum
                (Finset.range ⌊X⌋₊) fun _ _ ↦ by positivity
          _ ≤ 1 / 4 := summable_and_tsum_inv_fourth_ge_two.2

/-- On `1 / 2 ≤ z.re` (for `X ≥ 1` and `δ ≥ 0`), `‖selbergMollifierPoly X δ z‖ ≤ 2 * √X`. -/
theorem norm_selbergMollifierPoly_le_two_mul_sqrt_of_half_le_re {X δ : ℝ}
    (hX : 1 ≤ X) (hδ : 0 ≤ δ) {z : ℂ} (hz : (1 / 2 : ℝ) ≤ z.re) :
    ‖selbergMollifierPoly X δ z‖ ≤ 2 * √X := by
  classical
  set Q := selbergPrimeSets ⌊X⌋₊
  have hN : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  have hinj : Set.InjOn (fun A : Finset ℕ ↦ ∏ p ∈ A, p) (Q : Set (Finset ℕ)) :=
    fun A₁ hA₁ A₂ hA₂ hEq ↦
      prod_injOn_prime_finset (Finset.mem_filter.mp hA₁).2.1 (Finset.mem_filter.mp hA₂).2.1 hEq
  have hsub : Q.image (fun A : Finset ℕ ↦ ∏ p ∈ A, p) ⊆ Finset.Icc 1 ⌊X⌋₊ := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨A, hA, rfl⟩
    obtain ⟨_, hAp, hAprod⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_Icc.mpr ⟨prod_pos_of_forall_prime hAp, hAprod⟩
  have himgQ : (∑ m ∈ Q.image (fun A : Finset ℕ ↦ ∏ p ∈ A, p), (m : ℝ) ^ (-(1 / 2 : ℝ))) =
      ∑ A ∈ Q, ((∏ p ∈ A, p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Finset.sum_image hinj
  calc ‖selbergMollifierPoly X δ z‖
      ≤ ∑ A ∈ Q, ‖(selbergMollifierWeight X δ A : ℂ) * ((∏ p ∈ A, p : ℕ) : ℂ) ^ (-z)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ A ∈ Q, ((∏ p ∈ A, p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
        refine Finset.sum_le_sum fun A hA ↦ ?_
        have hAp := (Finset.mem_filter.mp hA).2.1
        have hm1 : 1 ≤ ∏ p ∈ A, p := prod_pos_of_forall_prime hAp
        set m : ℝ := ((∏ p ∈ A, p : ℕ) : ℝ)
        have hm_pos : 0 < m := by dsimp [m]; exact_mod_cast (by omega : 0 < ∏ p ∈ A, p)
        have hm_ge1 : (1 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast hm1
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show ((∏ p ∈ A, p : ℕ) : ℂ) = (m : ℂ) by simp [m],
          Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, neg_re]
        calc |selbergMollifierWeight X δ A| * m ^ (-z.re)
            ≤ 1 * m ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul (abs_selbergMollifierWeight_le_one hX hδ A)
                (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith))
                (by positivity) zero_le_one
          _ = m ^ (-(1 / 2 : ℝ)) := one_mul _
    _ = ∑ m ∈ Q.image (fun A : Finset ℕ ↦ ∏ p ∈ A, p), (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
        himgQ.symm
    _ ≤ ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ 2 * √(⌊X⌋₊ : ℝ) := by
        -- Telescoping bound `(m : ℝ) ^ (-1/2) ≤ 2 * (√m - √(m - 1))` for `m ≥ 1`.
        have hstep : ∀ m ∈ Finset.Icc 1 ⌊X⌋₊,
            (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (√(m : ℝ) - √((m : ℝ) - 1)) := by
          intro m hm
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
          have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
          rw [Real.rpow_neg hm_pos.le, ← Real.sqrt_eq_rpow]
          have hsum_le : √(m : ℝ) + √((m : ℝ) - 1) ≤ 2 * √(m : ℝ) := by
            linarith [Real.sqrt_le_sqrt (by linarith : (m : ℝ) - 1 ≤ (m : ℝ))]
          have hprod : (√(m : ℝ) - √((m : ℝ) - 1)) * (√(m : ℝ) + √((m : ℝ) - 1)) = 1 := by
            have h1 := Real.sq_sqrt hm_pos.le
            have h2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (m : ℝ) - 1)
            nlinarith
          have hsub_nn : 0 ≤ √(m : ℝ) - √((m : ℝ) - 1) :=
            sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
          have hmul : 1 ≤ 2 * √(m : ℝ) * (√(m : ℝ) - √((m : ℝ) - 1)) := by
            calc (1 : ℝ) = (√(m : ℝ) - √((m : ℝ) - 1)) * (√(m : ℝ) + √((m : ℝ) - 1)) :=
                  hprod.symm
              _ ≤ (√(m : ℝ) - √((m : ℝ) - 1)) * (2 * √(m : ℝ)) :=
                  mul_le_mul_of_nonneg_left hsum_le hsub_nn
              _ = 2 * √(m : ℝ) * (√(m : ℝ) - √((m : ℝ) - 1)) := by ring
          exact (inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hm_pos)).mpr
            (by linarith [hmul, show √(m : ℝ) * (2 * (√(m : ℝ) - √((m : ℝ) - 1))) =
              2 * √(m : ℝ) * (√(m : ℝ) - √((m : ℝ) - 1)) by ring])
        calc ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, (m : ℝ) ^ (-(1 / 2 : ℝ))
            ≤ ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, 2 * (√(m : ℝ) - √((m : ℝ) - 1)) :=
              Finset.sum_le_sum hstep
          _ = 2 * √(⌊X⌋₊ : ℝ) := by
              clear hstep hinj hsub hN hX
              induction ⌊X⌋₊ with
              | zero => simp
              | succ k ih =>
                have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
                  ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hIcc, Finset.sum_insert (by simp), ih, Nat.cast_add, Nat.cast_one]
                ring_nf
    _ ≤ 2 * √X := by
        gcongr
        exact Nat.floor_le (by linarith)

/-! ### 4. Shifted Quadratic Forms at `1 + 2 * δ` and `1 - 2 * δ` -/

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hat, Finset.prod_insert hat,
      Real.mul_rpow ha (Finset.prod_nonneg ht), ih ht]

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have htg : ∀ i ∈ t, f i ≤ g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact mul_le_mul hag (ih ht0 htg) (Finset.prod_nonneg ht0) (ha0.trans hag)

private lemma sum_Icc_rpow_neg_le_mollifierNormSum (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 + 2 * δ))) ≤ mollifierNormSum N δ := by
  classical
  set s₀ : ℝ := 1 + 2 * δ
  have hs₀ : 1 < s₀ := by dsimp only [s₀]; linarith
  -- Partition `Finset.Icc 1 N` by `n ↦ n.primeFactors ∈ selbergPrimeSets N`.
  have hpart : (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-s₀)) =
      ∑ A ∈ selbergPrimeSets N,
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n.primeFactors = A), (n : ℝ) ^ (-s₀) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (fun n hn ↦ primeFactors_mem_selbergPrimeSets (Finset.mem_Icc.mp hn).1
        (Finset.mem_Icc.mp hn).2) _
  rw [hpart]
  dsimp only [mollifierNormSum]
  refine Finset.sum_le_sum fun A hA ↦ ?_
  have hAp := (Finset.mem_filter.mp hA).2.1
  -- For each `p ∈ A`, `∑_{k = 1}^N p ^ (-k * s₀) ≤ mollifierEulerWeight δ p`.
  have hgeom_le : ∀ p ∈ A,
      (∑ k ∈ Finset.Icc 1 N, (p : ℝ) ^ (-(k : ℝ) * s₀)) ≤ mollifierEulerWeight δ p := by
    intro p hp
    have hp2 : 2 ≤ p := (hAp p hp).two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    set r : ℝ := (p : ℝ) ^ (-s₀)
    have hr_pos : 0 < r := by positivity
    have hr_lt1 : r < 1 := by
      dsimp only [r]
      rw [Real.rpow_neg hp_pos.le]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 (by linarith))
    have hterm : ∀ k ∈ Finset.Icc 1 N, (p : ℝ) ^ (-(k : ℝ) * s₀) = r * r ^ (k - 1) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      dsimp only [r]
      rw [← pow_succ', Nat.sub_add_cancel hk1, ← Real.rpow_natCast,
        ← Real.rpow_mul hp_pos.le]
      congr 1
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbij : (∑ k ∈ Finset.Icc 1 N, r ^ (k - 1)) = ∑ j ∈ Finset.range N, r ^ j := by
      refine Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega,
          by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, geom_sum_eq hr_lt1.ne]
    have h1r_pos : 0 < 1 - r := by linarith
    have hle1 : r * ((r ^ N - 1) / (r - 1)) ≤ r / (1 - r) := by
      have heq : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
        have hne1 : r - 1 ≠ 0 := by linarith
        field_simp [hne1, h1r_pos.ne']
        ring
      rw [heq, mul_div_assoc']
      exact div_le_div_of_nonneg_right
        (by nlinarith [pow_nonneg hr_pos.le N]) h1r_pos.le
    refine hle1.trans_eq ?_
    have h1 := (rpow_neg_mul_one_add_eulerWeight hδ.le hp2).1
    rw [div_eq_iff h1r_pos.ne']
    dsimp only [r, s₀]
    calc (p : ℝ) ^ (-(1 + 2 * δ))
        = (p : ℝ) ^ (-(1 + 2 * δ)) * (1 + mollifierEulerWeight δ p) -
            (p : ℝ) ^ (-(1 + 2 * δ)) * mollifierEulerWeight δ p := by ring
      _ = mollifierEulerWeight δ p -
            (p : ℝ) ^ (-(1 + 2 * δ)) * mollifierEulerWeight δ p := by rw [h1]
      _ = mollifierEulerWeight δ p * (1 - (p : ℝ) ^ (-(1 + 2 * δ))) := by ring
  calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n.primeFactors = A), (n : ℝ) ^ (-s₀)
      ≤ ∏ p ∈ A, ∑ k ∈ Finset.Icc 1 N, (p : ℝ) ^ (-(k : ℝ) * s₀) := by
        classical
        rw [Finset.prod_sum]
        -- Map each `n` (`n.primeFactors = A`, `1 ≤ n ≤ N`) to `fun p : A ↦ n.factorization p`.
        let mapF : ℕ → (∀ p ∈ A, ℕ) := fun n p _ ↦ n.factorization p
        have hmaps : ∀ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n.primeFactors = A),
            mapF n ∈ A.pi fun _ ↦ Finset.Icc 1 N := by
          intro n hn
          obtain ⟨hn_icc, hn_pf⟩ := Finset.mem_filter.mp hn
          obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn_icc
          have hn0 : n ≠ 0 := by omega
          rw [Finset.mem_pi]
          intro p hpA
          rw [Finset.mem_Icc]
          have hp_pf : p ∈ n.primeFactors := hn_pf.symm ▸ hpA
          have hpos_f : 1 ≤ n.factorization p :=
            Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp_pf) hn0
              (Nat.dvd_of_mem_primeFactors hp_pf)
          have hle_f : n.factorization p ≤ n := by
            have hlt : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
            have hpow : 2 ^ n.factorization p ≤ p ^ n.factorization p :=
              Nat.pow_le_pow_left (hAp p hpA).two_le _
            have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
            exact hlt.le.trans (hpow.trans (Nat.le_of_dvd (by omega) hdvd))
          exact ⟨hpos_f, hle_f.trans hnN⟩
        have hinj : Set.InjOn mapF
            (((Finset.Icc 1 N).filter (fun n ↦ n.primeFactors = A)) : Set ℕ) := by
          intro n₁ hn₁ n₂ hn₂ hEq
          obtain ⟨hn₁_icc, hn₁_pf⟩ := Finset.mem_filter.mp hn₁
          obtain ⟨hn₂_icc, hn₂_pf⟩ := Finset.mem_filter.mp hn₂
          have hn₁0 : n₁ ≠ 0 := by have := Finset.mem_Icc.mp hn₁_icc; omega
          have hn₂0 : n₂ ≠ 0 := by have := Finset.mem_Icc.mp hn₂_icc; omega
          have hfac1 := Nat.prod_factorization_pow_eq_self hn₁0
          have hfac2 := Nat.prod_factorization_pow_eq_self hn₂0
          rw [Finsupp.prod, Nat.support_factorization, hn₁_pf] at hfac1
          rw [Finsupp.prod, Nat.support_factorization, hn₂_pf] at hfac2
          rw [← hfac1, ← hfac2]
          refine Finset.prod_congr rfl fun p hpA ↦ ?_
          have hk : mapF n₁ p hpA = mapF n₂ p hpA := congrFun₂ hEq p hpA
          exact congrArg (p ^ ·) hk
        have hval : ∀ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n.primeFactors = A),
            (n : ℝ) ^ (-s₀) =
              ∏ p ∈ A.attach, (p.1 : ℝ) ^ (-(mapF n p.1 p.2 : ℝ) * s₀) := by
          intro n hn
          obtain ⟨hn_icc, hn_pf⟩ := Finset.mem_filter.mp hn
          have hn0 : n ≠ 0 := by have := Finset.mem_Icc.mp hn_icc; omega
          have hfac := Nat.prod_factorization_pow_eq_self hn0
          rw [Finsupp.prod, Nat.support_factorization, hn_pf] at hfac
          conv_lhs => rw [← hfac]
          push_cast
          rw [finset_prod_rpow_nonneg _ _ (fun p _ ↦ by positivity), ← Finset.prod_attach A
            (fun p ↦ ((p : ℝ) ^ n.factorization p) ^ (-s₀))]
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          rw [← Real.rpow_natCast (p.1 : ℝ), ← Real.rpow_mul (by positivity)]
          congr 1
          dsimp only [mapF]
          ring
        have himg_f : (∑ f ∈ ((Finset.Icc 1 N).filter (fun n ↦ n.primeFactors = A)).image mapF,
            ∏ p ∈ A.attach, (p.1 : ℝ) ^ (-(f p.1 p.2 : ℝ) * s₀)) =
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n.primeFactors = A),
              ∏ p ∈ A.attach, (p.1 : ℝ) ^ (-(mapF n p.1 p.2 : ℝ) * s₀) :=
          Finset.sum_image hinj
        rw [Finset.sum_congr rfl hval, ← himg_f]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun f hf ↦ by rcases Finset.mem_image.mp hf with ⟨n, hn, rfl⟩; exact hmaps n hn)
          (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
    _ ≤ ∏ p ∈ A, mollifierEulerWeight δ p :=
        finset_prod_le_prod_nonneg A _ _
          (fun p _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _) hgeom_le

/-- **Selberg's `1 + 2 * δ` diagonal residue bound**: for `4 ≤ X`, `0 < δ ≤ 1 / 2`, and
`X ^ (-2 * δ) ≤ 1 / 2`,
`(riemannZeta (1 + 2 * δ)).re * ∑ q₁, q₂ ∈ Q, λ_{q₁} * λ_{q₂} * (∏_{p ∈ q₁ Δ q₂} p *
∏_{p ∈ q₁ ∩ q₂} p) ^ (-(1 + 2 * δ)) ≤ 1 + 4 * X ^ (-2 * δ)`. -/
theorem selbergMollifier_quadForm_pos_le {X δ : ℝ} (hX : 4 ≤ X) (hδ0 : 0 < δ)
    (hδ_hi : δ ≤ 1 / 2) (hXδ : X ^ (-2 * δ) ≤ 1 / 2) :
    (riemannZeta (((1 + 2 * δ : ℝ) : ℂ))).re *
        (∑ q₁ ∈ selbergPrimeSets ⌊X⌋₊, ∑ q₂ ∈ selbergPrimeSets ⌊X⌋₊,
          selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
            (∏ p ∈ symmDiff q₁ q₂, (p : ℝ) ^ (-(1 + 2 * δ))) *
            (∏ p ∈ q₁ ∩ q₂, (p : ℝ) ^ (-(1 + 2 * δ)))) ≤
      1 + 4 * X ^ (-2 * δ) := by
  set N : ℕ := ⌊X⌋₊
  have hN4 : 4 ≤ N := Nat.le_floor hX
  have hN1 : 1 ≤ N := by omega
  set Q := selbergPrimeSets N
  set s₀ : ℝ := 1 + 2 * δ
  let b_val : ℕ → ℝ := fun p ↦ (p : ℝ) ^ (-s₀)
  let h_val : ℕ → ℝ := fun p ↦ (p : ℝ) ^ (-s₀) - ((p : ℝ) ^ (-s₀)) ^ 2
  let a : Finset ℕ → ℝ := selbergMollifierWeight X δ
  have ha_eq : ∀ q ∈ Q, a q =
      AnalyticNumberTheory.selbergCoeff Q (mollifierOptShift N δ) b_val q := by
    intro q hq
    simp [a, selbergMollifierWeight, Q, N, b_val, s₀, hq]
  -- Evaluate the double sum via `AnalyticNumberTheory.sum_selbergShift_sq_eq_double_sum`.
  have hquad_eq :
      (∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
          a q₁ * a q₂ * (∏ p ∈ symmDiff q₁ q₂, b_val p) *
            (∏ p ∈ q₁ ∩ q₂, (p : ℝ) ^ (-s₀))) =
        1 / mollifierNormSum N δ := by
    have hb_add_h : ∀ q₁ q₂ : Finset ℕ,
        (∏ p ∈ q₁ ∩ q₂, (p : ℝ) ^ (-s₀)) = ∏ p ∈ q₁ ∩ q₂, (b_val p ^ 2 + h_val p) :=
      fun _ _ ↦ Finset.prod_congr rfl fun p _ ↦ by dsimp only [b_val, h_val]; ring
    simp_rw [hb_add_h]
    let a' : Finset ℕ → ℝ := AnalyticNumberTheory.selbergCoeff Q (mollifierOptShift N δ) b_val
    have hcongr_a :
        (∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
            a q₁ * a q₂ * (∏ p ∈ symmDiff q₁ q₂, b_val p) *
              (∏ p ∈ q₁ ∩ q₂, (b_val p ^ 2 + h_val p))) =
          ∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
            a' q₁ * a' q₂ * (∏ p ∈ symmDiff q₁ q₂, b_val p) *
              (∏ p ∈ q₁ ∩ q₂, (b_val p ^ 2 + h_val p)) := by
      refine Finset.sum_congr rfl fun q₁ hq₁ ↦ Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
      rw [ha_eq q₁ hq₁, ha_eq q₂ hq₂]
    rw [hcongr_a,
      ← AnalyticNumberTheory.sum_selbergShift_sq_eq_double_sum selbergPrimeSets_downward a' b_val
        h_val]
    have hS_pos : 0 < mollifierNormSum N δ :=
      zero_lt_one.trans_le (one_le_mollifierNormSum hN1 hδ0.le)
    have hterm_A : ∀ A ∈ Q,
        (∏ p ∈ A, h_val p) * (AnalyticNumberTheory.selbergShift Q a' b_val A) ^ 2 =
          (∏ p ∈ A, mollifierEulerWeight δ p) / (mollifierNormSum N δ) ^ 2 := by
      intro A hA
      have hAp : ∀ p ∈ A, 2 ≤ p := fun p hp ↦ ((Finset.mem_filter.mp hA).2.1 p hp).two_le
      rw [AnalyticNumberTheory.selbergShift_selbergCoeff_self selbergPrimeSets_downward
        (mollifierOptShift N δ) b_val hA]
      dsimp only [mollifierOptShift]
      rw [div_pow, mul_pow, ← pow_mul, show (-1 : ℝ) ^ (A.card * 2) = 1 by
        rw [mul_comm, pow_mul, neg_one_sq, one_pow], one_mul, ← Finset.prod_pow,
        mul_div_assoc', ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      obtain ⟨h1, h2⟩ := rpow_neg_mul_one_add_eulerWeight hδ0.le (hAp p hp)
      dsimp only [h_val, s₀]
      calc ((p : ℝ) ^ (-(1 + 2 * δ)) - ((p : ℝ) ^ (-(1 + 2 * δ))) ^ 2) *
              (1 + mollifierEulerWeight δ p) ^ 2
          = ((p : ℝ) ^ (-(1 + 2 * δ)) * (1 + mollifierEulerWeight δ p)) *
              ((1 - (p : ℝ) ^ (-(1 + 2 * δ))) * (1 + mollifierEulerWeight δ p)) := by ring
        _ = mollifierEulerWeight δ p := by rw [h1, h2, mul_one]
    rw [Finset.sum_congr rfl hterm_A, ← Finset.sum_div, sq]
    change mollifierNormSum N δ / (mollifierNormSum N δ * mollifierNormSum N δ) = _
    field_simp [hS_pos.ne']
  rw [hquad_eq]
  -- Bound `(riemannZeta s₀).re / S ≤ (riemannZeta s₀).re / (∑_{n=1}^N n^{-s₀}) ≤ 1 + 4 X^{-2δ}`.
  have hhas_ζ : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-s₀))
      (riemannZeta (s₀ : ℂ)).re := by
    simpa [s₀] using
      TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := s₀) (by dsimp [s₀]; linarith)
  have hζ_nn : 0 ≤ (riemannZeta (s₀ : ℂ)).re := hhas_ζ.nonneg fun _ ↦ by positivity
  set P_N : ℝ := ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-s₀)
  have hP_le_S : P_N ≤ mollifierNormSum N δ := sum_Icc_rpow_neg_le_mollifierNormSum N hδ0
  -- Integral lower bound on `P_N`: `P_N ≥ ∫_1^X u^{-s₀} du = (1 - X^{-2δ}) / (2δ)`.
  have hX_pos : 0 < X := by linarith
  have hP_lb : (1 - X ^ (-2 * δ)) / (2 * δ) ≤ P_N := by
    have hN_add1 : X ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one X).le
    have hstep_lb : ∀ n ∈ Finset.Icc 1 N,
        (∫ u in (n : ℝ)..((n : ℝ) + 1), u ^ (-s₀)) ≤ (n : ℝ) ^ (-s₀) := by
      intro n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (-s₀)) (Set.uIcc (n : ℝ) ((n : ℝ) + 1)) := by
        rw [Set.uIcc_of_le (by linarith)]
        exact ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (by linarith [hu.1])
      calc (∫ u in (n : ℝ)..((n : ℝ) + 1), u ^ (-s₀))
          ≤ ∫ _ in (n : ℝ)..((n : ℝ) + 1), (n : ℝ) ^ (-s₀) :=
            intervalIntegral.integral_mono_on (by linarith)
              (hcont.intervalIntegrable (μ := volume)) intervalIntegrable_const
              fun u hu ↦ Real.rpow_le_rpow_of_nonpos (by linarith) hu.1 (by dsimp [s₀]; linarith)
        _ = (n : ℝ) ^ (-s₀) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hsum_int : (∑ n ∈ Finset.Icc 1 N, ∫ u in (n : ℝ)..((n : ℝ) + 1), u ^ (-s₀)) =
        ∫ u in (1 : ℝ)..((N : ℝ) + 1), u ^ (-s₀) := by
      clear hP_le_S hN4 hN1 hstep_lb hN_add1
      induction N with
      | zero => simp
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ih, add_comm]
          have hc1 : ContinuousOn (fun u : ℝ ↦ u ^ (-s₀)) (Set.uIcc (1 : ℝ) ((k : ℝ) + 1)) := by
            rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) k])]
            exact ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (by linarith [hu.1])
          have hc2 : ContinuousOn (fun u : ℝ ↦ u ^ (-s₀))
              (Set.uIcc ((k : ℝ) + 1) (((k + 1 : ℕ) : ℝ) + 1)) := by
            rw [Set.uIcc_of_le (by push_cast; linarith)]
            exact ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (by linarith [hu.1])
          have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            hc1.intervalIntegrable hc2.intervalIntegrable
          simpa [Nat.cast_add, Nat.cast_one] using hadj
    have hint_X_le : (∫ u in (1 : ℝ)..X, u ^ (-s₀)) ≤
        ∫ u in (1 : ℝ)..((N : ℝ) + 1), u ^ (-s₀) := by
      have hc : ContinuousOn (fun u : ℝ ↦ u ^ (-s₀)) (Set.Icc (1 : ℝ) ((N : ℝ) + 1)) :=
        ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (by linarith [hu.1])
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := 1) (b := X) (c := (N : ℝ) + 1)
        ((hc.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc_right hN_add1)
          ).intervalIntegrable)
        ((hc.mono (by rw [Set.uIcc_of_le hN_add1]; exact Set.Icc_subset_Icc_left (by linarith))
          ).intervalIntegrable)
      have hnn2 : 0 ≤ ∫ u in X..((N : ℝ) + 1), u ^ (-s₀) :=
        intervalIntegral.integral_nonneg hN_add1 fun u hu ↦
          Real.rpow_nonneg (by linarith [hu.1]) _
      linarith
    have hftc_X : (∫ u in (1 : ℝ)..X, u ^ (-s₀)) = (1 - X ^ (-2 * δ)) / (2 * δ) := by
      have hd : ∀ u ∈ Set.uIcc (1 : ℝ) X,
          HasDerivAt (fun v : ℝ ↦ -(v ^ (-2 * δ)) / (2 * δ)) (u ^ (-s₀)) u := by
        intro u hu
        rw [Set.uIcc_of_le (by linarith)] at hu
        have hu_pos : 0 < u := by linarith [hu.1]
        have hrp := Real.hasDerivAt_rpow_const (p := -2 * δ) (Or.inl hu_pos.ne')
        refine ((hrp.neg).div_const (2 * δ)).congr_deriv ?_
        dsimp only [s₀]
        have hsub : -2 * δ - 1 = -(1 + 2 * δ) := by ring
        rw [hsub]
        field_simp [hδ0.ne']
      have hc : ContinuousOn (fun u : ℝ ↦ u ^ (-s₀)) (Set.uIcc (1 : ℝ) X) := by
        rw [Set.uIcc_of_le (by linarith)]
        exact ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (by linarith [hu.1])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable (μ := volume))]
      simp only [Real.one_rpow]
      ring
    calc (1 - X ^ (-2 * δ)) / (2 * δ)
        = ∫ u in (1 : ℝ)..X, u ^ (-s₀) := hftc_X.symm
      _ ≤ ∫ u in (1 : ℝ)..((N : ℝ) + 1), u ^ (-s₀) := hint_X_le
      _ = ∑ n ∈ Finset.Icc 1 N, ∫ u in (n : ℝ)..((n : ℝ) + 1), u ^ (-s₀) := hsum_int.symm
      _ ≤ P_N := Finset.sum_le_sum hstep_lb
  have hP_pos : 0 < P_N := lt_of_lt_of_le (div_pos (by linarith) (by positivity)) hP_lb
  -- Upper bound on tail `(riemannZeta s₀).re - P_N ≤ (N : ℝ) ^ (-2 * δ) / (2 * δ)`.
  have htail_ub : (riemannZeta (s₀ : ℂ)).re - P_N ≤ (N : ℝ) ^ (-2 * δ) / (2 * δ) := by
    have hsplit_ζ := hhas_ζ.summable.sum_add_tsum_nat_add N
    rw [hhas_ζ.tsum_eq] at hsplit_ζ
    have hsum_eq : (∑ i ∈ Finset.range N, ((i : ℝ) + 1) ^ (-s₀)) = P_N := by
      dsimp only [P_N]
      refine Finset.sum_bij (fun i _ ↦ i + 1)
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
        (fun i₁ _ i₂ _ h ↦ by omega)
        (fun n hn ↦ ⟨n - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega),
          by have := Finset.mem_Icc.mp hn; omega⟩)
        (fun i _ ↦ by push_cast; rfl)
    rw [← hsplit_ζ, hsum_eq, add_sub_cancel_left]
    -- Compare `∑_{k = 0}^M ((k + N + 1) ^ (-s₀))` with `∫_N^{N + M + 1} u ^ (-s₀) du`.
    have hsum_tail := (summable_nat_add_iff N).mpr hhas_ζ.summable
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    refine hsum_tail.tsum_le_of_sum_range_le fun M ↦ ?_
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · rw [Finset.range_zero, Finset.sum_empty]
      positivity
    · have hstep_ub : ∀ k ∈ Finset.range M,
          (((k + N : ℕ) : ℝ) + 1) ^ (-s₀) ≤
            ∫ u in ((N : ℝ) + (k : ℝ))..((N : ℝ) + (k : ℝ) + 1), u ^ (-s₀) := by
        intro k _
        have hlo_pos : 0 < (N : ℝ) + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hc : ContinuousOn (fun u : ℝ ↦ u ^ (-s₀))
            (Set.uIcc ((N : ℝ) + (k : ℝ)) ((N : ℝ) + (k : ℝ) + 1)) := by
          rw [Set.uIcc_of_le (by linarith)]
          exact ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (by linarith [hu.1])
        calc (((k + N : ℕ) : ℝ) + 1) ^ (-s₀)
            = ∫ _ in ((N : ℝ) + (k : ℝ))..((N : ℝ) + (k : ℝ) + 1),
                (((k + N : ℕ) : ℝ) + 1) ^ (-s₀) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ ≤ ∫ u in ((N : ℝ) + (k : ℝ))..((N : ℝ) + (k : ℝ) + 1), u ^ (-s₀) :=
              intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
                (hc.intervalIntegrable (μ := volume)) fun u hu ↦
                Real.rpow_le_rpow_of_nonpos (by linarith [hu.1])
                  (by push_cast; linarith [hu.2]) (by dsimp [s₀]; linarith)
      have hadj_M : (∑ k ∈ Finset.range M,
            ∫ u in ((N : ℝ) + (k : ℝ))..((N : ℝ) + (k : ℝ) + 1), u ^ (-s₀)) =
          ∫ u in (N : ℝ)..((N : ℝ) + (M : ℝ)), u ^ (-s₀) := by
        clear hM hstep_ub
        induction M with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hc1 : ContinuousOn (fun u : ℝ ↦ u ^ (-s₀))
              (Set.uIcc (N : ℝ) ((N : ℝ) + (m : ℝ))) := by
            rw [Set.uIcc_of_le (by linarith)]
            exact ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (by linarith [hu.1])
          have hc2 : ContinuousOn (fun u : ℝ ↦ u ^ (-s₀))
              (Set.uIcc ((N : ℝ) + (m : ℝ)) ((N : ℝ) + (m : ℝ) + 1)) := by
            rw [Set.uIcc_of_le (by linarith)]
            exact ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (by linarith [hu.1])
          rw [Nat.cast_succ, ← add_assoc]
          exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            hc1.intervalIntegrable hc2.intervalIntegrable
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hftc_M : (∫ u in (N : ℝ)..((N : ℝ) + (M : ℝ)), u ^ (-s₀)) =
          ((N : ℝ) ^ (-2 * δ) - ((N : ℝ) + (M : ℝ)) ^ (-2 * δ)) / (2 * δ) := by
        have hd : ∀ u ∈ Set.uIcc (N : ℝ) ((N : ℝ) + (M : ℝ)),
            HasDerivAt (fun v : ℝ ↦ -(v ^ (-2 * δ)) / (2 * δ)) (u ^ (-s₀)) u := by
          intro u hu
          rw [Set.uIcc_of_le (by linarith)] at hu
          have hu_pos : 0 < u := by linarith [hu.1]
          have hrp := Real.hasDerivAt_rpow_const (p := -2 * δ) (Or.inl hu_pos.ne')
          refine ((hrp.neg).div_const (2 * δ)).congr_deriv ?_
          dsimp only [s₀]
          rw [show -2 * δ - 1 = -(1 + 2 * δ) by ring]
          field_simp [hδ0.ne']
        have hc : ContinuousOn (fun u : ℝ ↦ u ^ (-s₀))
            (Set.uIcc (N : ℝ) ((N : ℝ) + (M : ℝ))) := by
          rw [Set.uIcc_of_le (by linarith)]
          exact ContinuousOn.rpow_const continuousOn_id fun u hu ↦
            Or.inl (by linarith [hu.1])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable (μ := volume))]
        ring
      calc ∑ k ∈ Finset.range M, (((k + N : ℕ) : ℝ) + 1) ^ (-s₀)
          ≤ ∑ k ∈ Finset.range M,
              ∫ u in ((N : ℝ) + (k : ℝ))..((N : ℝ) + (k : ℝ) + 1), u ^ (-s₀) :=
            Finset.sum_le_sum hstep_ub
        _ = ((N : ℝ) ^ (-2 * δ) - ((N : ℝ) + (M : ℝ)) ^ (-2 * δ)) / (2 * δ) := by
            rw [hadj_M, hftc_M]
        _ ≤ (N : ℝ) ^ (-2 * δ) / (2 * δ) := by
            have hrp_nn : 0 ≤ ((N : ℝ) + (M : ℝ)) ^ (-2 * δ) :=
              Real.rpow_nonneg (by positivity) _
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hN_ge_half : X / 2 ≤ (N : ℝ) := by
    have hlt := (Nat.lt_floor_add_one X).le
    have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    linarith
  have hN_rpow : (N : ℝ) ^ (-2 * δ) ≤ 2 * X ^ (-2 * δ) := by
    calc (N : ℝ) ^ (-2 * δ)
        ≤ (X / 2) ^ (-2 * δ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hN_ge_half (by linarith)
      _ = (2 : ℝ) ^ (2 * δ) * X ^ (-2 * δ) := by
          rw [div_eq_mul_inv, Real.mul_rpow hX_pos.le (by norm_num),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
            show -(-2 * δ) = 2 * δ by ring, mul_comm]
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * X ^ (-2 * δ) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
      _ = 2 * X ^ (-2 * δ) := by rw [Real.rpow_one]
  have hS_pos : 0 < mollifierNormSum N δ := hP_pos.trans_le hP_le_S
  calc (riemannZeta (s₀ : ℂ)).re * (1 / mollifierNormSum N δ)
      ≤ (riemannZeta (s₀ : ℂ)).re * (1 / P_N) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hP_pos hP_le_S) hζ_nn
    _ = 1 + ((riemannZeta (s₀ : ℂ)).re - P_N) / P_N := by
        field_simp [hP_pos.ne']
        ring
    _ ≤ 1 + (2 * X ^ (-2 * δ) / (2 * δ)) / ((1 - X ^ (-2 * δ)) / (2 * δ)) := by
        have hnum_nn : 0 ≤ 2 * X ^ (-2 * δ) / (2 * δ) := by positivity
        have hnum_le : (riemannZeta (s₀ : ℂ)).re - P_N ≤ 2 * X ^ (-2 * δ) / (2 * δ) :=
          htail_ub.trans (div_le_div_of_nonneg_right hN_rpow (by positivity))
        by_cases hsign : 0 ≤ (riemannZeta (s₀ : ℂ)).re - P_N
        · exact add_le_add le_rfl
            (div_le_div₀ hnum_nn hnum_le (div_pos (by linarith) (by positivity)) hP_lb)
        · exact add_le_add le_rfl
            ((div_nonpos_of_nonpos_of_nonneg (by linarith) hP_pos.le).trans
              (div_nonneg hnum_nn (div_nonneg (by linarith) (by positivity))))
    _ = 1 + 2 * X ^ (-2 * δ) / (1 - X ^ (-2 * δ)) := by
        congr 1
        have h2δ : 2 * δ ≠ 0 := by positivity
        have h1X : 1 - X ^ (-2 * δ) ≠ 0 := by linarith
        field_simp [h2δ, h1X]
    _ ≤ 1 + 2 * X ^ (-2 * δ) / (1 / 2) := by
        refine add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_)
        linarith
    _ = 1 + 4 * X ^ (-2 * δ) := by ring

/-- On `(0, 1)`, `(riemannZeta x).re ≤ 0`, hence multiplying by the positive-semidefinite
`1 - 2 * δ` Selberg quadratic form gives a nonpositive residue. -/
theorem selbergMollifier_quadForm_neg_nonpos {X δ : ℝ} (hδ0 : 0 < δ) (hδ_lt : δ < 1 / 2) :
    (riemannZeta (((1 - 2 * δ : ℝ) : ℂ))).re *
        (∑ q₁ ∈ selbergPrimeSets ⌊X⌋₊, ∑ q₂ ∈ selbergPrimeSets ⌊X⌋₊,
          selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
            (∏ p ∈ symmDiff q₁ q₂, (p : ℝ) ^ (-(1 - 2 * δ))) *
            (∏ p ∈ q₁ ∩ q₂, (p : ℝ) ^ (-(1 - 2 * δ)))) ≤ 0 := by
  set σ : ℝ := 1 - 2 * δ
  have hσ0 : 0 < σ := by dsimp [σ]; linarith
  have hσ1 : σ < 1 := by dsimp [σ]; linarith
  -- 1. `(riemannZeta σ).re ≤ 0` from `Complex.riemannZeta_eq_sub_integral_fract`.
  have hζ_nonpos : (riemannZeta (σ : ℂ)).re ≤ 0 := by
    have hne1 : (σ : ℂ) ≠ 1 := Complex.ofReal_ne_one.mpr hσ1.ne
    have hfrac := Complex.riemannZeta_eq_sub_integral_fract (s := (σ : ℂ)) (by simp [hσ0]) hne1
    have hre := congrArg Complex.re hfrac
    have hdiv_re : ((σ : ℂ) / ((σ : ℂ) - 1)).re = σ / (σ - 1) := by
      have : (σ : ℂ) / ((σ : ℂ) - 1) = ((σ / (σ - 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hint_eq : (∫ t : ℝ in Set.Ioi (1 : ℝ),
          ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-((σ : ℂ) + 1))) =
        ((∫ t : ℝ in Set.Ioi (1 : ℝ), Int.fract t * t ^ (-(σ + 1)) : ℝ) : ℂ) := by
      have hcongr : ∀ t ∈ Set.Ioi (1 : ℝ),
          ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-((σ : ℂ) + 1)) =
            ((Int.fract t * t ^ (-(σ + 1)) : ℝ) : ℂ) := by
        intro t ht
        have ht_pos : 0 < t := zero_lt_one.trans ht
        rw [show -((σ : ℂ) + 1) = ((-(σ + 1) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow ht_pos.le, ← Complex.ofReal_mul]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr]
      exact integral_ofReal
    rw [Complex.sub_re, hdiv_re, hint_eq, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    have hint_nn : 0 ≤ ∫ t : ℝ in Set.Ioi (1 : ℝ), Int.fract t * t ^ (-(σ + 1)) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht ↦
        mul_nonneg (Int.fract_nonneg t) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
    have h1_neg : σ / (σ - 1) < 0 := div_neg_of_pos_of_neg hσ0 (by linarith)
    nlinarith
  -- 2. The double sum equals a nonnegative sum of squares via `sum_selbergShift_sq_eq_double_sum`.
  set Q := selbergPrimeSets ⌊X⌋₊
  let b_val : ℕ → ℝ := fun p ↦ if 2 ≤ p then (p : ℝ) ^ (-σ) else 0
  let h_val : ℕ → ℝ := fun p ↦ if 2 ≤ p then (p : ℝ) ^ (-σ) - ((p : ℝ) ^ (-σ)) ^ 2 else 0
  have hquad_nn : 0 ≤ ∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
      selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
        (∏ p ∈ symmDiff q₁ q₂, (p : ℝ) ^ (-σ)) *
        (∏ p ∈ q₁ ∩ q₂, (p : ℝ) ^ (-σ)) := by
    have hcongr : (∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
        selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
          (∏ p ∈ symmDiff q₁ q₂, (p : ℝ) ^ (-σ)) *
          (∏ p ∈ q₁ ∩ q₂, (p : ℝ) ^ (-σ))) =
        ∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
          selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
            (∏ p ∈ symmDiff q₁ q₂, b_val p) *
            (∏ p ∈ q₁ ∩ q₂, (b_val p ^ 2 + h_val p)) := by
      refine Finset.sum_congr rfl fun q₁ hq₁ ↦ Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
      have hp1 := (Finset.mem_filter.mp hq₁).2.1
      have hp2 := (Finset.mem_filter.mp hq₂).2.1
      have hsym : (∏ p ∈ symmDiff q₁ q₂, (p : ℝ) ^ (-σ)) = ∏ p ∈ symmDiff q₁ q₂, b_val p := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp_ge2 : 2 ≤ p := by
          rcases Finset.mem_symmDiff.mp hp with ⟨h, _⟩ | ⟨h, _⟩
          · exact (hp1 p h).two_le
          · exact (hp2 p h).two_le
        simp [b_val, hp_ge2]
      have hint : (∏ p ∈ q₁ ∩ q₂, (p : ℝ) ^ (-σ)) =
          ∏ p ∈ q₁ ∩ q₂, (b_val p ^ 2 + h_val p) := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp_ge2 : 2 ≤ p := (hp1 p (Finset.mem_inter.mp hp).1).two_le
        dsimp only [b_val, h_val]
        simp only [hp_ge2, ↓reduceIte]
        ring
      rw [hsym, hint]
    rw [hcongr,
      ← AnalyticNumberTheory.sum_selbergShift_sq_eq_double_sum selbergPrimeSets_downward
        (selbergMollifierWeight X δ) b_val h_val]
    refine Finset.sum_nonneg fun A _ ↦ mul_nonneg (Finset.prod_nonneg fun p _ ↦ ?_) (sq_nonneg _)
    dsimp only [h_val]
    split_ifs with hp
    · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
      have hr_pos : 0 < (p : ℝ) ^ (-σ) := by positivity
      have hr_lt1 : (p : ℝ) ^ (-σ) < 1 := by
        rw [Real.rpow_neg hp_pos.le]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 hσ0)
      nlinarith
    · exact le_rfl
  exact mul_nonpos_of_nonpos_of_nonneg hζ_nonpos hquad_nn

end PaperLib.LSeries
