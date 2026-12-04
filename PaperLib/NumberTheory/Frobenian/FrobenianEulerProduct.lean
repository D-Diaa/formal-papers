module

public import PaperLib.NumberTheory.Frobenian.DirichletTwist
public import PaperLib.NumberTheory.Frobenian.PrimeAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.Basic

import PaperLib.NumberTheory.SelbergDelange.Cofactor
import PaperLib.NumberTheory.SelbergDelange.DivisorPower
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.LSeries.EulerProduct

/-!
# Conditionally Convergent Euler Product and Abelian Limit for Frobenian Functions

This module defines the conditionally convergent Euler-product constant
`NumberTheory.frobEulerConst` associated to a weak Frobenian multiplicative arithmetic
function `ρ : ℕ → ℂ` and establishes:

1. **Absolute convergence and Euler product on `Re(s) > 1`**
   (`NumberTheory.LSeriesSummable_of_isWeakFrobenianMultiplicative`).
2. **Ordered Euler-product convergence** (`NumberTheory.tendsto_frobEulerConst_partialProd`):
   the partial products `∏_{p ≤ N} (∑_{k ≥ 0} ρ(p^k) / p^k) (1 - 1 / p)^{m(ρ)}` converge to
   `L_prod = Γ(m(ρ)) c_ρ` as `N → ∞`.
3. **Positivity** (`NumberTheory.frobEulerConst_pos`): when `ρ` is real-valued and non-negative
   on all `ℕ` and `m(ρ) ≠ 0`, `c_ρ` is real and strictly positive.
4. **Abelian limit at `σ → 1⁺`** (`NumberTheory.tendsto_sub_one_cpow_mul_LSeries_eq`):
   `(σ - 1)^{m(ρ)} L(ρ, σ) → L_prod` as `σ → 1⁺` (including at non-positive integer means
   `m(ρ) ∈ ℤ_{≤ 0}` where `(Γ(m(ρ)))⁻¹ = 0` and `c_ρ = 0`).

## Main declarations

* `NumberTheory.frobEulerConst`, `NumberTheory.frobEulerConst_def`
* `NumberTheory.LSeriesSummable_of_isWeakFrobenianMultiplicative`
* `NumberTheory.tendsto_frobEulerConst_partialProd`
* `NumberTheory.frobEulerConst_pos`
* `NumberTheory.tendsto_sub_one_cpow_mul_LSeries_eq`
-/

public noncomputable section

open Filter
open scoped BigOperators Topology

namespace NumberTheory

/-- The conditionally convergent Euler-product constant `c_ρ` associated to a Frobenian
multiplicative function `ρ : ℕ → ℂ`, defined by
`(Γ(m(ρ)))⁻¹ lim_{N → ∞} ∏_{p ≤ N} (∑_{k ≥ 0} ρ(p^k) / p^k) (1 - p⁻¹)^{m(ρ)}`. -/
@[expose] def frobEulerConst (ρ : ℕ → ℂ) : ℂ :=
  (Complex.Gamma (frobenianMean ρ))⁻¹ *
    Filter.limUnder Filter.atTop (fun N : ℕ ↦
      ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        (∑' k : ℕ, ρ (p ^ k) / (p : ℂ) ^ k) * (1 - (p : ℂ)⁻¹) ^ frobenianMean ρ)

/-- Definitional unfolding of `NumberTheory.frobEulerConst`. -/
theorem frobEulerConst_def (ρ : ℕ → ℂ) :
    frobEulerConst ρ =
      (Complex.Gamma (frobenianMean ρ))⁻¹ *
        Filter.limUnder Filter.atTop (fun N : ℕ ↦
          ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            (∑' k : ℕ, ρ (p ^ k) / (p : ℂ) ^ k) * (1 - (p : ℂ)⁻¹) ^ frobenianMean ρ) :=
  rfl

/-! ### Private local and global summability helpers -/

private lemma exists_poly_bound_one_le {ε : ℝ} {ρ : ℕ → ℂ}
    (hρ : IsWeakFrobenianMultiplicative ε ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ‖ρ n‖ ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, _, hC⟩ := hρ.exists_poly_bound
  have h1 : (1 : ℝ) ≤ C := by
    have hle := hC 1 le_rfl
    simpa [hρ.map_one] using hle
  exact ⟨C, h1, hC⟩

private lemma norm_prime_pow_cpow_le {ε : ℝ} {ρ : ℕ → ℂ} {C : ℝ}
    (hC : ∀ n : ℕ, 1 ≤ n → ‖ρ n‖ ≤ C * (n : ℝ) ^ ε)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 ≤ s.re) (k : ℕ) :
    ‖ρ (p ^ k) * ((p : ℂ) ^ (-s)) ^ k‖ ≤ C * ((p : ℝ) ^ (ε - 1)) ^ k := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hnorm_cpow : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  have hcpow_le : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg hs)
  have hpow_le : ‖((p : ℂ) ^ (-s)) ^ k‖ ≤ ((p : ℝ) ^ (-1 : ℝ)) ^ k := by
    rw [norm_pow, hnorm_cpow]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hp_pos.le _) hcpow_le k
  have hpk_rpow : ((p ^ k : ℕ) : ℝ) ^ ε = ((p : ℝ) ^ ε) ^ k := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_natCast ((p : ℝ) ^ ε) k,
      ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le, mul_comm]
  have hmul_rpow : ((p : ℝ) ^ ε) ^ k * ((p : ℝ) ^ (-1 : ℝ)) ^ k = ((p : ℝ) ^ (ε - 1)) ^ k := by
    rw [← mul_pow, ← Real.rpow_add hp_pos, sub_eq_add_neg]
  calc
    ‖ρ (p ^ k) * ((p : ℂ) ^ (-s)) ^ k‖
        = ‖ρ (p ^ k)‖ * ‖((p : ℂ) ^ (-s)) ^ k‖ := norm_mul _ _
    _ ≤ (C * ((p ^ k : ℕ) : ℝ) ^ ε) * ((p : ℝ) ^ (-1 : ℝ)) ^ k :=
        mul_le_mul (hC (p ^ k) hpk1) hpow_le (norm_nonneg _)
          ((norm_nonneg (ρ (p ^ k))).trans (hC (p ^ k) hpk1))
    _ = C * (((p : ℝ) ^ ε) ^ k * ((p : ℝ) ^ (-1 : ℝ)) ^ k) := by rw [hpk_rpow]; ring
    _ = C * ((p : ℝ) ^ (ε - 1)) ^ k := by rw [hmul_rpow]

private lemma summable_prime_pow_cpow {ε : ℝ} {ρ : ℕ → ℂ}
    (hρ : IsWeakFrobenianMultiplicative ε ρ) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 ≤ s.re) :
    Summable (fun k : ℕ ↦ ρ (p ^ k) * ((p : ℂ) ^ (-s)) ^ k) := by
  obtain ⟨C, _, hC⟩ := exists_poly_bound_one_le hρ
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlt1 : (p : ℝ) ^ (ε - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp1 (sub_neg.mpr hρ.eps_lt_one)
  have hgeom : Summable (fun k : ℕ ↦ C * ((p : ℝ) ^ (ε - 1)) ^ k) :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg hp_pos.le _) hlt1).mul_left C
  exact hgeom.of_norm_bounded fun k ↦ norm_prime_pow_cpow_le hC hp hs k

private lemma norm_prime_pow_tail_le {ρ : ℕ → ℂ} {H : ℕ}
    (hH : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → ‖ρ (p ^ k)‖ ≤ (H : ℝ) ^ k)
    {p : ℕ} (hp : p.Prime) (hpH : 2 * H + 1 ≤ p) {s : ℂ} (hs : 1 ≤ s.re) :
    (∑' k : ℕ, ‖ρ (p ^ (k + 2)) * ((p : ℂ) ^ (-s)) ^ (k + 2)‖) ≤
      2 * (H : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hnorm_cpow : ‖(p : ℂ) ^ (-s)‖ ≤ (p : ℝ)⁻¹ := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, ← Real.rpow_neg_one (p : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg hs)
  have hHp_half : (H : ℝ) * (p : ℝ)⁻¹ ≤ 1 / 2 := by
    have hpH' : (2 * (H : ℝ) + 1) ≤ (p : ℝ) := by exact_mod_cast hpH
    rw [← div_eq_mul_inv, div_le_div_iff₀ hp_pos two_pos]
    linarith
  have hterm (k : ℕ) :
      ‖ρ (p ^ (k + 2)) * ((p : ℂ) ^ (-s)) ^ (k + 2)‖ ≤
        ((H : ℝ) ^ 2 / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k := by
    have h1 : ‖ρ (p ^ (k + 2))‖ ≤ (H : ℝ) ^ (k + 2) := hH p hp (k + 2) (by omega)
    have h2 : ‖((p : ℂ) ^ (-s)) ^ (k + 2)‖ ≤ ((p : ℝ)⁻¹) ^ (k + 2) := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_cpow (k + 2)
    have h3 : (H : ℝ) ^ (k + 2) * ((p : ℝ)⁻¹) ^ (k + 2) =
        ((H : ℝ) ^ 2 / (p : ℝ) ^ 2) * ((H : ℝ) * (p : ℝ)⁻¹) ^ k := by
      rw [pow_add, pow_add, mul_pow, div_eq_mul_inv, inv_pow]
      ring
    have h4 : ((H : ℝ) * (p : ℝ)⁻¹) ^ k ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) hHp_half k
    calc
      ‖ρ (p ^ (k + 2)) * ((p : ℂ) ^ (-s)) ^ (k + 2)‖
          = ‖ρ (p ^ (k + 2))‖ * ‖((p : ℂ) ^ (-s)) ^ (k + 2)‖ := norm_mul _ _
      _ ≤ (H : ℝ) ^ (k + 2) * ((p : ℝ)⁻¹) ^ (k + 2) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = ((H : ℝ) ^ 2 / (p : ℝ) ^ 2) * ((H : ℝ) * (p : ℝ)⁻¹) ^ k := h3
      _ ≤ ((H : ℝ) ^ 2 / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  have hgeom : Summable (fun k : ℕ ↦ ((H : ℝ) ^ 2 / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum_tail :
      Summable (fun k : ℕ ↦ ‖ρ (p ^ (k + 2)) * ((p : ℂ) ^ (-s)) ^ (k + 2)‖) :=
    hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  calc
    ∑' k : ℕ, ‖ρ (p ^ (k + 2)) * ((p : ℂ) ^ (-s)) ^ (k + 2)‖
        ≤ ∑' k : ℕ, ((H : ℝ) ^ 2 / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k :=
          hsum_tail.tsum_le_tsum hterm hgeom
    _ = ((H : ℝ) ^ 2 / (p : ℝ) ^ 2) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
    _ = ((H : ℝ) ^ 2 / (p : ℝ) ^ 2) * 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    _ = 2 * (H : ℝ) ^ 2 / (p : ℝ) ^ 2 := by ring

private lemma prime_pow_summable_for_eulerProduct {ε : ℝ} {ρ : ℕ → ℂ}
    (hρ : IsWeakFrobenianMultiplicative ε ρ) {s : ℂ} (hs : 1 < s.re) :
    (∀ p : Nat.Primes,
        Summable (fun k : ℕ ↦ ‖LSeries.term (fun n ↦ ρ n) s ((p : ℕ) ^ (k + 1))‖)) ∧
    Summable (fun p : Nat.Primes ↦
      ∑' k : ℕ, ‖LSeries.term (fun n ↦ ρ n) s ((p : ℕ) ^ (k + 1))‖) := by
  have hs1 : 1 ≤ s.re := hs.le
  have hloc (p : Nat.Primes) :
      Summable (fun k : ℕ ↦ ‖LSeries.term (fun n ↦ ρ n) s ((p : ℕ) ^ (k + 1))‖) := by
    have h0 := (summable_prime_pow_cpow hρ p.prop hs1).norm
    have h1 := (summable_nat_add_iff 1).mpr h0
    refine h1.congr fun k ↦ ?_
    rw [TauCeti.LSeries.term_pow (p : ℕ) p.prop.ne_zero (k + 1)]
  refine ⟨hloc, ?_⟩
  obtain ⟨B, hB_nn, hB⟩ := hρ.isFrobenian.exists_norm_prime_le
  obtain ⟨H, hH⟩ := hρ.exists_primePow_bound
  let P_lo : Finset ℕ := (Finset.range (2 * H + 1)).filter Nat.Prime
  let K₀ : ℝ := ∑ q ∈ P_lo,
    (∑' k : ℕ, ‖LSeries.term (fun n ↦ ρ n) s (q ^ (k + 1))‖) * (q : ℝ) ^ 2
  have hK₀_nn : 0 ≤ K₀ := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (tsum_nonneg fun _ ↦
    norm_nonneg _) (by positivity)
  have hbound (p : Nat.Primes) :
      ∑' k : ℕ, ‖LSeries.term (fun n ↦ ρ n) s ((p : ℕ) ^ (k + 1))‖ ≤
        B * (p : ℝ) ^ (-s.re) + max (2 * (H : ℝ) ^ 2) K₀ * (p : ℝ) ^ (-2 : ℝ) := by
    rw [(hloc p).tsum_eq_zero_add]
    have hp1 : ‖LSeries.term (fun n ↦ ρ n) s ((p : ℕ) ^ (0 + 1))‖ ≤ B * (p : ℝ) ^ (-s.re) := by
      rw [Nat.zero_add, TauCeti.LSeries.term_pow (p : ℕ) p.prop.ne_zero 1, pow_one, pow_one,
        norm_mul, Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
      exact mul_le_mul_of_nonneg_right (hB p p.prop) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hp2 :
        (∑' k : ℕ, ‖LSeries.term (fun n ↦ ρ n) s ((p : ℕ) ^ (k + 1 + 1))‖) ≤
          max (2 * (H : ℝ) ^ 2) K₀ * (p : ℝ) ^ (-2 : ℝ) := by
      by_cases hpH : 2 * H + 1 ≤ (p : ℕ)
      · have htail := norm_prime_pow_tail_le hH p.prop hpH hs1
        have heq : (fun k : ℕ ↦ ‖LSeries.term (fun n ↦ ρ n) s ((p : ℕ) ^ (k + 1 + 1))‖) =
            fun k : ℕ ↦ ‖ρ ((p : ℕ) ^ (k + 2)) * ((p : ℂ) ^ (-s)) ^ (k + 2)‖ := by
          ext k
          rw [TauCeti.LSeries.term_pow (p : ℕ) p.prop.ne_zero (k + 2)]
        rw [heq]
        refine htail.trans ?_
        rw [Real.rpow_neg (Nat.cast_nonneg (p : ℕ)), Real.rpow_two, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      · push Not at hpH
        have hp_mem : (p : ℕ) ∈ P_lo := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpH, p.prop⟩
        have hp_pos : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.prop.pos
        have hle_K₀ : (∑' k : ℕ, ‖LSeries.term (fun n ↦ ρ n) s ((p : ℕ) ^ (k + 1 + 1))‖) *
            ((p : ℕ) : ℝ) ^ 2 ≤ K₀ := by
          refine Finset.single_le_sum (fun q _ ↦ mul_nonneg (tsum_nonneg fun _ ↦
            norm_nonneg _) (by positivity)) hp_mem |>.trans' ?_
          have htail_le : (∑' k : ℕ, ‖LSeries.term (fun n ↦ ρ n) s ((p : ℕ) ^ (k + 1 + 1))‖) ≤
              ∑' k : ℕ, ‖LSeries.term (fun n ↦ ρ n) s ((p : ℕ) ^ (k + 1))‖ := by
            rw [(hloc p).tsum_eq_zero_add]
            exact le_add_of_nonneg_left (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right htail_le (by positivity)
        have hle2 : ∑' k : ℕ, ‖LSeries.term (fun n ↦ ρ n) s ((p : ℕ) ^ (k + 1 + 1))‖ ≤
            K₀ * (p : ℝ) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg (Nat.cast_nonneg (p : ℕ)), Real.rpow_two, ← div_eq_mul_inv,
            le_div_iff₀ (sq_pos_of_pos hp_pos)]
          exact hle_K₀
        exact hle2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    exact add_le_add hp1 hp2
  have hs_dom : Summable (fun p : Nat.Primes ↦
      B * (p : ℝ) ^ (-s.re) + max (2 * (H : ℝ) ^ 2) K₀ * (p : ℝ) ^ (-2 : ℝ)) :=
    ((Nat.Primes.summable_rpow.mpr (by linarith)).mul_left B).add
      ((Nat.Primes.summable_rpow.mpr (by norm_num)).mul_left _)
  exact hs_dom.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hbound

/-- For any weak Frobenian multiplicative function `ρ : ℕ → ℂ`, the Dirichlet series
`L(ρ, s)` converges absolutely on the half-plane `Re(s) > 1`. -/
theorem LSeriesSummable_of_isWeakFrobenianMultiplicative {ε : ℝ} {ρ : ℕ → ℂ}
    (hρ : IsWeakFrobenianMultiplicative ε ρ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ ρ n) s := by
  obtain ⟨hloc, hsum⟩ := prime_pow_summable_for_eulerProduct hρ hs
  have hh₁ : LSeries.term (fun n ↦ ρ n) s 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero, hρ.map_one, Nat.cast_one, Complex.one_cpow, div_one]
  exact (EulerProduct.summable_norm_of_prime_pow (LSeries.term_zero _ _) hh₁
    (TauCeti.LSeries.term_mul_of_coprime fun {m n} _ _ hmn ↦ hρ.map_mul_of_coprime hmn)
    hloc hsum).of_norm

private lemma hasProd_LSeries_of_isWeakFrobenianMultiplicative {ε : ℝ} {ρ : ℕ → ℂ}
    (hρ : IsWeakFrobenianMultiplicative ε ρ) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ ∑' k : ℕ, ρ ((p : ℕ) ^ k) * ((p : ℂ) ^ (-s)) ^ k)
      (LSeries (fun n ↦ ρ n) s) := by
  obtain ⟨hloc, hsum⟩ := prime_pow_summable_for_eulerProduct hρ hs
  have hh₁ : LSeries.term (fun n ↦ ρ n) s 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero, hρ.map_one, Nat.cast_one, Complex.one_cpow, div_one]
  have hprod := EulerProduct.eulerProduct_hasProd_of_prime_pow (LSeries.term_zero _ _) hh₁
    (TauCeti.LSeries.term_mul_of_coprime fun {m n} _ _ hmn ↦ hρ.map_mul_of_coprime hmn)
    hloc hsum
  refine hprod.congr_fun fun p ↦ ?_
  exact tsum_congr fun k ↦ (TauCeti.LSeries.term_pow (p : ℕ) p.prop.ne_zero k).symm

/-! ### Private local factor logarithm and Mertens-difference helpers -/

private noncomputable def frobLocalFactor (ρ : ℕ → ℂ) (σ : ℝ) (p : ℕ) : ℂ :=
  (∑' k : ℕ, ρ (p ^ k) * ((p : ℂ) ^ (-(σ : ℂ))) ^ k) *
    (1 - (p : ℂ) ^ (-(σ : ℂ))) ^ frobenianMean ρ

private lemma frobLocalFactor_one (ρ : ℕ → ℂ) (p : ℕ) :
    frobLocalFactor ρ 1 p =
      (∑' k : ℕ, ρ (p ^ k) / (p : ℂ) ^ k) * (1 - (p : ℂ)⁻¹) ^ frobenianMean ρ := by
  simp only [frobLocalFactor, Complex.ofReal_one, Complex.cpow_neg_one, inv_pow, div_eq_mul_inv]

private lemma prime_cpow_neg_real_eq {p : ℕ} (σ : ℝ) :
    (p : ℂ) ^ (-(σ : ℂ)) = (((p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg p), Complex.ofReal_natCast]

private lemma prime_one_sub_cpow_mem_slitPlane {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 ≤ σ) :
    1 - (p : ℂ) ^ (-(σ : ℂ)) ∈ Complex.slitPlane := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpow_le : (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp1.le (neg_le_neg hσ)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hhalf : (p : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg_one]; exact (inv_anti₀ (by norm_num) hp2).trans_eq (by norm_num)
  rw [prime_cpow_neg_real_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.ofReal_mem_slitPlane]
  linarith

private lemma prime_cpow_neg_norm_le_half {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 ≤ σ) :
    ‖(p : ℂ) ^ (-(σ : ℂ))‖ ≤ 1 / 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, Complex.ofReal_re]
  have h1 : (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hσ)
  rw [Real.rpow_neg_one] at h1
  exact h1.trans (by exact inv_anti₀ (by norm_num) hp2 |>.trans (by norm_num))

private lemma local_factor_log_approx {ε : ℝ} {ρ : ℕ → ℂ}
    (hρ : IsWeakFrobenianMultiplicative ε ρ) :
    ∃ (P₀ : ℕ) (C₂ : ℝ), 2 ≤ P₀ ∧ 0 ≤ C₂ ∧
      ∀ p : ℕ, p.Prime → P₀ ≤ p → ∀ σ : ℝ, 1 ≤ σ →
        let u := (∑' k : ℕ, ρ (p ^ k) * ((p : ℂ) ^ (-(σ : ℂ))) ^ k) - 1
        let a := Complex.log (1 + u) + frobenianMean ρ * Complex.log (1 - (p : ℂ) ^ (-(σ : ℂ)))
        ‖u‖ ≤ 1 / 2 ∧
        frobLocalFactor ρ σ p = Complex.exp a ∧
        ‖a - (ρ p - frobenianMean ρ) * (p : ℂ) ^ (-(σ : ℂ))‖ ≤ C₂ / (p : ℝ) ^ 2 := by
  obtain ⟨B, hB_nn, hB⟩ := hρ.isFrobenian.exists_norm_prime_le
  obtain ⟨H, hH⟩ := hρ.exists_primePow_bound
  set w := frobenianMean ρ
  set P₀ : ℕ := max 2 (max (4 * Nat.ceil B + 8 * H ^ 2 + 4) (2 * H + 2))
  set C₂ : ℝ := (B + 2 * (H : ℝ) ^ 2) ^ 2 + 2 * (H : ℝ) ^ 2 + ‖w‖
  refine ⟨P₀, C₂, le_max_left _ _, by positivity, fun p hp hpP₀ σ hσ ↦ ?_⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hpH : 2 * H + 1 ≤ p := by omega
  have hs1 : 1 ≤ (σ : ℂ).re := by simpa using hσ
  have hsum : Summable (fun k : ℕ ↦ ρ (p ^ k) * ((p : ℂ) ^ (-(σ : ℂ))) ^ k) :=
    summable_prime_pow_cpow hρ hp hs1
  have hsplit : (∑' k : ℕ, ρ (p ^ k) * ((p : ℂ) ^ (-(σ : ℂ))) ^ k) =
      1 + ρ p * (p : ℂ) ^ (-(σ : ℂ)) +
        ∑' k : ℕ, ρ (p ^ (k + 2)) * ((p : ℂ) ^ (-(σ : ℂ))) ^ (k + 2) := by
    rw [hsum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add]
    simp only [pow_zero, mul_one, hρ.map_one, Nat.zero_add, pow_one, add_assoc]
  set u := (∑' k : ℕ, ρ (p ^ k) * ((p : ℂ) ^ (-(σ : ℂ))) ^ k) - 1
  set tail := ∑' k : ℕ, ρ (p ^ (k + 2)) * ((p : ℂ) ^ (-(σ : ℂ))) ^ (k + 2)
  have hu_eq : u = ρ p * (p : ℂ) ^ (-(σ : ℂ)) + tail := by
    dsimp only [u]; rw [hsplit]; ring
  have htail_sum :
      Summable (fun k : ℕ ↦ ρ (p ^ (k + 2)) * ((p : ℂ) ^ (-(σ : ℂ))) ^ (k + 2)) :=
    (summable_nat_add_iff 2).mpr hsum
  have htail_bd : ‖tail‖ ≤ 2 * (H : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
    refine (norm_tsum_le_tsum_norm htail_sum.norm).trans ?_
    exact norm_prime_pow_tail_le hH hp hpH hs1
  have hcpow_inv : ‖(p : ℂ) ^ (-(σ : ℂ))‖ ≤ (p : ℝ)⁻¹ := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, Complex.ofReal_re,
      ← Real.rpow_neg_one (p : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg hσ)
  have hu_p_bd : ‖u‖ ≤ (B + 2 * (H : ℝ) ^ 2) / (p : ℝ) := by
    have h1 : ‖ρ p * (p : ℂ) ^ (-(σ : ℂ))‖ ≤ B / (p : ℝ) := by
      rw [norm_mul, div_eq_mul_inv]
      exact mul_le_mul (hB p hp) hcpow_inv (norm_nonneg _) hB_nn
    have h2 : 2 * (H : ℝ) ^ 2 / (p : ℝ) ^ 2 ≤ 2 * (H : ℝ) ^ 2 / (p : ℝ) := by
      rw [sq (p : ℝ)]
      exact div_le_div_of_nonneg_left (by positivity) hp_pos
        (le_mul_of_one_le_right hp_pos.le hp1)
    calc
      ‖u‖ ≤ ‖ρ p * (p : ℂ) ^ (-(σ : ℂ))‖ + ‖tail‖ := hu_eq ▸ norm_add_le _ _
      _ ≤ B / (p : ℝ) + 2 * (H : ℝ) ^ 2 / (p : ℝ) ^ 2 := add_le_add h1 htail_bd
      _ ≤ B / (p : ℝ) + 2 * (H : ℝ) ^ 2 / (p : ℝ) := add_le_add_right h2 _
      _ = (B + 2 * (H : ℝ) ^ 2) / (p : ℝ) := by ring
  have hu_half : ‖u‖ ≤ 1 / 2 := by
    have hP_bd : 4 * B + 8 * (H : ℝ) ^ 2 ≤ (p : ℝ) := by
      have hceil : B ≤ Nat.ceil B := Nat.le_ceil B
      have hp_nat : 4 * Nat.ceil B + 8 * H ^ 2 + 4 ≤ p := by omega
      have hp_real : (4 * (Nat.ceil B : ℝ) + 8 * (H : ℝ) ^ 2 + 4 : ℝ) ≤ p := by
        exact_mod_cast hp_nat
      linarith
    refine hu_p_bd.trans ?_
    rw [div_le_div_iff₀ hp_pos two_pos]
    linarith
  have h1_u_ne : 1 + u ≠ 0 := by
    intro h0
    have hneg : u = -1 := eq_neg_of_add_eq_zero_right h0
    rw [hneg, norm_neg, norm_one] at hu_half
    linarith
  have hsub_ne : 1 - (p : ℂ) ^ (-(σ : ℂ)) ≠ 0 :=
    Complex.slitPlane_ne_zero (prime_one_sub_cpow_mem_slitPlane hp hσ)
  set a := Complex.log (1 + u) + w * Complex.log (1 - (p : ℂ) ^ (-(σ : ℂ)))
  have hfac_exp : frobLocalFactor ρ σ p = Complex.exp a := by
    have h1u : 1 + u = ∑' k : ℕ, ρ (p ^ k) * ((p : ℂ) ^ (-(σ : ℂ))) ^ k := by
      dsimp only [u]; ring
    rw [frobLocalFactor, ← h1u, Complex.exp_add, Complex.exp_log h1_u_ne,
      Complex.cpow_def_of_ne_zero hsub_ne, mul_comm w]
  have hlog1 : ‖Complex.log (1 + u) - ρ p * (p : ℂ) ^ (-(σ : ℂ))‖ ≤
      ((B + 2 * (H : ℝ) ^ 2) ^ 2 + 2 * (H : ℝ) ^ 2) / (p : ℝ) ^ 2 := by
    have hu1 : ‖u‖ < 1 := hu_half.trans_lt (by norm_num)
    have h_inv : (1 - ‖u‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (sub_pos.mpr hu1) two_pos]; linarith
    have hbd1 : ‖Complex.log (1 + u) - u‖ ≤ (B + 2 * (H : ℝ) ^ 2) ^ 2 / (p : ℝ) ^ 2 := by
      calc
        ‖Complex.log (1 + u) - u‖ ≤ ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 :=
            Complex.norm_log_one_add_sub_self_le hu1
        _ ≤ ‖u‖ ^ 2 * 2 / 2 := by gcongr
        _ = ‖u‖ ^ 2 := by ring
        _ ≤ ((B + 2 * (H : ℝ) ^ 2) / (p : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_p_bd 2
        _ = (B + 2 * (H : ℝ) ^ 2) ^ 2 / (p : ℝ) ^ 2 := by rw [div_pow]
    have hbd2 : Complex.log (1 + u) - ρ p * (p : ℂ) ^ (-(σ : ℂ)) =
        (Complex.log (1 + u) - u) + tail := by
      rw [hu_eq]; ring
    calc
      ‖Complex.log (1 + u) - ρ p * (p : ℂ) ^ (-(σ : ℂ))‖
          ≤ ‖Complex.log (1 + u) - u‖ + ‖tail‖ := hbd2 ▸ norm_add_le _ _
      _ ≤ (B + 2 * (H : ℝ) ^ 2) ^ 2 / (p : ℝ) ^ 2 + 2 * (H : ℝ) ^ 2 / (p : ℝ) ^ 2 :=
          add_le_add hbd1 htail_bd
      _ = ((B + 2 * (H : ℝ) ^ 2) ^ 2 + 2 * (H : ℝ) ^ 2) / (p : ℝ) ^ 2 := by ring
  have hlog2 : ‖w * Complex.log (1 - (p : ℂ) ^ (-(σ : ℂ))) + w * (p : ℂ) ^ (-(σ : ℂ))‖ ≤
      ‖w‖ / (p : ℝ) ^ 2 := by
    set z := -(p : ℂ) ^ (-(σ : ℂ))
    have hz_norm : ‖z‖ ≤ 1 / 2 := by
      dsimp only [z]; rw [norm_neg]; exact prime_cpow_neg_norm_le_half hp hσ
    have hz1 : ‖z‖ < 1 := hz_norm.trans_lt (by norm_num)
    have h_inv : (1 - ‖z‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (sub_pos.mpr hz1) two_pos]; linarith
    have heq : w * Complex.log (1 - (p : ℂ) ^ (-(σ : ℂ))) + w * (p : ℂ) ^ (-(σ : ℂ)) =
        w * (Complex.log (1 + z) - z) := by
      dsimp only [z]; rw [← sub_eq_add_neg]; ring
    calc
      ‖w * Complex.log (1 - (p : ℂ) ^ (-(σ : ℂ))) + w * (p : ℂ) ^ (-(σ : ℂ))‖
          = ‖w‖ * ‖Complex.log (1 + z) - z‖ := by rw [heq, norm_mul]
      _ ≤ ‖w‖ * (‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2) :=
          mul_le_mul_of_nonneg_left (Complex.norm_log_one_add_sub_self_le hz1) (norm_nonneg _)
      _ ≤ ‖w‖ * (‖z‖ ^ 2 * 2 / 2) := by gcongr
      _ = ‖w‖ * ‖z‖ ^ 2 := by ring
      _ ≤ ‖w‖ * ((p : ℝ)⁻¹) ^ 2 := by
          gcongr; dsimp only [z]; rw [norm_neg]; exact hcpow_inv
      _ = ‖w‖ / (p : ℝ) ^ 2 := by rw [inv_pow, div_eq_mul_inv]
  have hdiff_eq : a - (ρ p - w) * (p : ℂ) ^ (-(σ : ℂ)) =
      (Complex.log (1 + u) - ρ p * (p : ℂ) ^ (-(σ : ℂ))) +
        (w * Complex.log (1 - (p : ℂ) ^ (-(σ : ℂ))) + w * (p : ℂ) ^ (-(σ : ℂ))) := by
    dsimp only [a]; ring
  refine ⟨hu_half, hfac_exp, ?_⟩
  calc
    ‖a - (ρ p - w) * (p : ℂ) ^ (-(σ : ℂ))‖
        ≤ ‖Complex.log (1 + u) - ρ p * (p : ℂ) ^ (-(σ : ℂ))‖ +
            ‖w * Complex.log (1 - (p : ℂ) ^ (-(σ : ℂ))) + w * (p : ℂ) ^ (-(σ : ℂ))‖ :=
          hdiff_eq ▸ norm_add_le _ _
    _ ≤ ((B + 2 * (H : ℝ) ^ 2) ^ 2 + 2 * (H : ℝ) ^ 2) / (p : ℝ) ^ 2 + ‖w‖ / (p : ℝ) ^ 2 :=
        add_le_add hlog1 hlog2
    _ = C₂ / (p : ℝ) ^ 2 := by dsimp only [C₂]; ring

private lemma exists_tendsto_mertens_diff {ε : ℝ} {ρ : ℕ → ℂ}
    (hρ : IsWeakFrobenianMultiplicative ε ρ) {P₀ : ℕ} (hP₀ : 2 ≤ P₀) :
    ∃ L_S : ℂ, Tendsto (fun N : ℕ ↦
        ∑ p ∈ (Finset.Icc P₀ N).filter Nat.Prime, (ρ p - frobenianMean ρ) / (p : ℂ))
      atTop (𝓝 L_S) := by
  set w := frobenianMean ρ
  obtain ⟨C_ρ, M₁, _, _, hM₁⟩ := exists_abs_frob_mertensSum_sub_le hρ.isFrobenian
  obtain ⟨C₁, M₂, _, _, hM₂⟩ := exists_abs_frob_mertensSum_sub_le (IsFrobenian.const 1)
  have hmean1 : frobenianMean (fun _ ↦ (1 : ℂ)) = 1 := frobenianMean_const 1
  set S_lo : ℂ := ∑ p ∈ (Finset.Icc 1 (P₀ - 1)).filter Nat.Prime, (ρ p - w) / (p : ℂ)
  set L_S : ℂ := (C_ρ - w * C₁) - S_lo
  refine ⟨L_S, ?_⟩
  have h_all : Tendsto (fun N : ℕ ↦
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (ρ p - w) / (p : ℂ)) - (C_ρ - w * C₁))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun N : ℕ ↦ (M₁ + ‖w‖ * M₂) / Real.log (N : ℝ))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hfl : ⌊(N : ℝ)⌋₊ = N := Nat.floor_natCast N
      have h1 := hM₁ (N : ℝ) hN2
      have h2 := hM₂ (N : ℝ) hN2
      rw [hfl] at h1 h2
      rw [hmean1, one_mul] at h2
      have hsub :
          (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (ρ p - w) / (p : ℂ)) - (C_ρ - w * C₁) =
            ((∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ρ p / (p : ℂ)) -
              (w * (Real.log (Real.log (N : ℝ)) : ℂ) + C_ρ)) -
            w * ((∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℂ) / (p : ℂ)) -
              ((Real.log (Real.log (N : ℝ)) : ℂ) + C₁)) := by
        have hsum_eq :
            ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (ρ p - w) / (p : ℂ) =
              (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ρ p / (p : ℂ)) -
                w * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℂ) / (p : ℂ) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          ring
        rw [hsum_eq]; ring
      rw [hsub]
      calc
        ‖_ - w * _‖
            ≤ ‖(∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ρ p / (p : ℂ)) -
                  (w * (Real.log (Real.log (N : ℝ)) : ℂ) + C_ρ)‖ +
                ‖w‖ * ‖(∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℂ) / (p : ℂ)) -
                  ((Real.log (Real.log (N : ℝ)) : ℂ) + C₁)‖ :=
              (norm_sub_le _ _).trans (by rw [norm_mul])
        _ ≤ M₁ / Real.log (N : ℝ) + ‖w‖ * (M₂ / Real.log (N : ℝ)) :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ = (M₁ + ‖w‖ * M₂) / Real.log (N : ℝ) := by ring
    · simpa only [div_eq_mul_inv, Pi.inv_apply, Function.comp_apply, mul_zero] using
        (tendsto_const_nhds (x := M₁ + ‖w‖ * M₂)).mul
          ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop)
  have h_all' : Tendsto (fun N : ℕ ↦
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (ρ p - w) / (p : ℂ)) - S_lo)
      atTop (𝓝 L_S) := by
    have h_add := h_all.add_const (C_ρ - w * C₁ - S_lo)
    simp only [zero_add] at h_add
    refine h_add.congr fun N ↦ ?_
    ring
  refine h_all'.congr' ?_
  filter_upwards [eventually_ge_atTop P₀] with N hN
  have hsplit : (Finset.Icc 1 N).filter Nat.Prime =
      (Finset.Icc 1 (P₀ - 1)).filter Nat.Prime ∪ (Finset.Icc P₀ N).filter Nat.Prime := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp1, hpN⟩, hpr⟩
      by_cases hpP : p ≤ P₀ - 1
      · exact Or.inl ⟨⟨hp1, hpP⟩, hpr⟩
      · exact Or.inr ⟨⟨by omega, hpN⟩, hpr⟩
    · rintro (⟨⟨hp1, hpP⟩, hpr⟩ | ⟨⟨hpP, hpN⟩, hpr⟩)
      · exact ⟨⟨hp1, by omega⟩, hpr⟩
      · exact ⟨⟨by omega, hpN⟩, hpr⟩
  have hdisj : Disjoint ((Finset.Icc 1 (P₀ - 1)).filter Nat.Prime)
      ((Finset.Icc P₀ N).filter Nat.Prime) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
  dsimp only [S_lo]
  rw [hsplit, Finset.sum_union hdisj]
  ring

/-! ### Private discrete Abel summation and dominated-convergence helpers -/

private lemma hasSum_rpow_diff_tail (K : ℕ) (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    HasSum (fun i : ℕ ↦ ((i + K : ℕ) : ℝ) ^ (-δ) - ((i + K + 1 : ℕ) : ℝ) ^ (-δ))
      ((K : ℝ) ^ (-δ)) := by
  let u : ℕ → ℝ := fun i ↦ ((i + K : ℕ) : ℝ) ^ (-δ)
  have hu_nonneg (i : ℕ) : 0 ≤ u i - u (i + 1) := by
    dsimp only [u]
    have hpos : (0 : ℝ) < (i + K : ℕ) := by exact_mod_cast (by omega : 0 < i + K)
    have hle : ((i + K : ℕ) : ℝ) ≤ ((i + 1 + K : ℕ) : ℝ) := by
      exact_mod_cast (by omega : i + K ≤ i + 1 + K)
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hpos hle (neg_nonpos.mpr hδ.le))
  have h_eq : (fun i : ℕ ↦ ((i + K : ℕ) : ℝ) ^ (-δ) - ((i + K + 1 : ℕ) : ℝ) ^ (-δ)) =
      fun i : ℕ ↦ u i - u (i + 1) := by
    ext i; simp only [u, Nat.add_right_comm]
  rw [h_eq, hasSum_iff_tendsto_nat_of_nonneg hu_nonneg ((K : ℝ) ^ (-δ))]
  have hsum (M : ℕ) : ∑ i ∈ Finset.range M, (u i - u (i + 1)) = u 0 - u M := by
    have := Finset.sum_range_sub' u M
    simpa only [Finset.sum_sub_distrib] using this
  simp_rw [hsum]
  have hu0 : u 0 = (K : ℝ) ^ (-δ) := by simp [u]
  have htend : Tendsto (fun M : ℕ ↦ ((M + K : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat K)
  have h_sub : Tendsto (fun M : ℕ ↦ (K : ℝ) ^ (-δ) - u M) atTop (𝓝 ((K : ℝ) ^ (-δ) - 0)) :=
    tendsto_const_nhds.sub ((tendsto_rpow_neg_atTop hδ).comp htend)
  simpa only [hu0, sub_zero] using h_sub

private lemma tendsto_abel_prime_diff {P₀ : ℕ} (hP₀ : 2 ≤ P₀) (c : ℕ → ℂ)
    (hc0 : ∀ n < P₀, c n = 0) {L_S : ℂ}
    (hs_lim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc P₀ n, c k) atTop (𝓝 L_S))
    (hc_sum : ∀ σ : ℝ, 1 < σ →
      Summable (fun n : ℕ ↦ c n * (((n : ℝ) ^ (-(σ - 1)) : ℝ) : ℂ))) :
    Tendsto (fun σ : ℝ ↦ ∑' n : ℕ, c n * (((n : ℝ) ^ (-(σ - 1)) : ℝ) : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 L_S) := by
  let s : ℕ → ℂ := fun n ↦ ∑ k ∈ Finset.Icc P₀ n, c k
  have hs_bdd : ∃ M_s : ℝ, 0 ≤ M_s ∧ ∀ n : ℕ, ‖s n‖ ≤ M_s := by
    obtain ⟨M₀, hM₀⟩ := (tendsto_norm.comp hs_lim).bddAbove_range
    refine ⟨max M₀ 0, le_max_right _ _, fun n ↦ ?_⟩
    exact (hM₀ ⟨n, rfl⟩).trans (le_max_left _ _)
  obtain ⟨M_s, _, hs_bd⟩ := hs_bdd
  have hweight (δ : ℝ) (hδ : 0 < δ) :
      Summable (fun n : ℕ ↦
        if P₀ ≤ n then ((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ)) else 0) ∧
      ∑' n : ℕ, (if P₀ ≤ n then ((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ)) else 0) =
        (P₀ : ℝ) ^ (-δ) := by
    have htail := hasSum_rpow_diff_tail P₀ (by omega) hδ
    have hshift :
        (fun i : ℕ ↦
          if P₀ ≤ i + P₀ then
            (((i + P₀ : ℕ) : ℝ) ^ (-δ) - ((i + P₀ + 1 : ℕ) : ℝ) ^ (-δ))
          else 0) =
        fun i : ℕ ↦ ((i + P₀ : ℕ) : ℝ) ^ (-δ) - ((i + P₀ + 1 : ℕ) : ℝ) ^ (-δ) := by
      ext i; exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
    have hsum_all : Summable (fun n : ℕ ↦
        if P₀ ≤ n then ((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ)) else 0) := by
      rw [← summable_nat_add_iff P₀, hshift]
      exact htail.summable
    have htsum_eq : ∑' n : ℕ,
        (if P₀ ≤ n then ((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ)) else 0) =
        (P₀ : ℝ) ^ (-δ) := by
      rw [← hsum_all.sum_add_tsum_nat_add P₀, Finset.sum_eq_zero (fun n hn ↦ by
        rw [Finset.mem_range] at hn
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)), zero_add, hshift]
      exact htail.tsum_eq
    exact ⟨hsum_all, htsum_eq⟩
  have h_abel_id (σ : ℝ) (hσ : 1 < σ) :
      let δ := σ - 1
      let g : ℕ → ℂ := fun n ↦
        if P₀ ≤ n then s n * (((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ) : ℝ) : ℂ) else 0
      Summable g ∧ ∑' n : ℕ, c n * (((n : ℝ) ^ (-δ) : ℝ) : ℂ) = ∑' n : ℕ, g n := by
    intro δ g
    have hδ : 0 < δ := sub_pos.mpr hσ
    obtain ⟨hw_sum, _⟩ := hweight δ hδ
    have hg_sum : Summable g := by
      refine (hw_sum.mul_left M_s).of_norm_bounded fun n ↦ ?_
      dsimp only [g]
      split_ifs with hn
      · have hdiff_nn : 0 ≤ (n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ) :=
          sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos
            (by exact_mod_cast (by omega : 0 < n))
            (by exact_mod_cast Nat.le_succ n) (neg_nonpos.mpr hδ.le))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
        exact mul_le_mul_of_nonneg_right (hs_bd n) hdiff_nn
      · rw [norm_zero, mul_zero]
    refine ⟨hg_sum, ?_⟩
    have hpart (M : ℕ) (hM : P₀ ≤ M) :
        ∑ n ∈ Finset.range (M + 1), c n * (((n : ℝ) ^ (-δ) : ℝ) : ℂ) =
          (∑ n ∈ Finset.range M, g n) + s M * (((M : ℝ) ^ (-δ) : ℝ) : ℂ) := by
      have hLHS : ∑ n ∈ Finset.range (M + 1), c n * (((n : ℝ) ^ (-δ) : ℝ) : ℂ) =
          ∑ n ∈ Finset.Ico P₀ (M + 1), c n * (((n : ℝ) ^ (-δ) : ℝ) : ℂ) := by
        rw [Finset.range_eq_Ico,
          ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ P₀) (by omega : P₀ ≤ M + 1)]
        have hz : ∑ n ∈ Finset.Ico 0 P₀, c n * (((n : ℝ) ^ (-δ) : ℝ) : ℂ) = 0 :=
          Finset.sum_eq_zero fun n hn ↦ by
            rw [hc0 n (Finset.mem_Ico.mp hn).2, zero_mul]
        rw [hz, zero_add]
      have hRHS : ∑ n ∈ Finset.range M, g n =
          ∑ n ∈ Finset.Ico P₀ M,
            s n * (((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ) : ℝ) : ℂ) := by
        rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ P₀) hM]
        have hz : ∑ n ∈ Finset.Ico 0 P₀, g n = 0 := Finset.sum_eq_zero fun n hn ↦ by
          dsimp only [g]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [(Finset.mem_Ico.mp hn).2])
        rw [hz, zero_add]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        dsimp only [g]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hn).1 h
      rw [hLHS, hRHS]
      have hc_diff (n : ℕ) (hn : P₀ ≤ n) : c n = s n - s (n - 1) := by
        dsimp only [s]
        rcases eq_or_lt_of_le hn with rfl | hgt
        · have hIcc1 : Finset.Icc P₀ P₀ = {P₀} := Finset.Icc_self P₀
          have hIcc2 : Finset.Icc P₀ (P₀ - 1) = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hIcc1, hIcc2, Finset.sum_singleton, Finset.sum_empty, sub_zero]
        · have hIcc : Finset.Icc P₀ n = insert n (Finset.Icc P₀ (n - 1)) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : n ∉ Finset.Icc P₀ (n - 1) := by simp [Finset.mem_Icc]; omega
          rw [hIcc, Finset.sum_insert hnot, add_sub_cancel_right]
      have h1 : ∑ n ∈ Finset.Ico P₀ (M + 1), c n * (((n : ℝ) ^ (-δ) : ℝ) : ℂ) =
          (∑ n ∈ Finset.Ico P₀ (M + 1), s n * (((n : ℝ) ^ (-δ) : ℝ) : ℂ)) -
            ∑ n ∈ Finset.Ico P₀ (M + 1), s (n - 1) * (((n : ℝ) ^ (-δ) : ℝ) : ℂ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [hc_diff n (Finset.mem_Ico.mp hn).1, sub_mul]
      have h2 : ∑ n ∈ Finset.Ico P₀ (M + 1), s n * (((n : ℝ) ^ (-δ) : ℝ) : ℂ) =
          (∑ n ∈ Finset.Ico P₀ M, s n * (((n : ℝ) ^ (-δ) : ℝ) : ℂ)) +
            s M * (((M : ℝ) ^ (-δ) : ℝ) : ℂ) :=
        Finset.sum_Ico_succ_top hM _
      have h3 : ∑ n ∈ Finset.Ico P₀ (M + 1), s (n - 1) * (((n : ℝ) ^ (-δ) : ℝ) : ℂ) =
          ∑ n ∈ Finset.Ico P₀ M, s n * ((((n + 1 : ℕ) : ℝ) ^ (-δ) : ℝ) : ℂ) := by
        have hbij : ∑ n ∈ Finset.Ico P₀ (M + 1), s (n - 1) * (((n : ℝ) ^ (-δ) : ℝ) : ℂ) =
            ∑ m ∈ Finset.Ico (P₀ - 1) M, s m * ((((m + 1 : ℕ) : ℝ) ^ (-δ) : ℝ) : ℂ) := by
          refine Finset.sum_bij (fun n _ ↦ n - 1)
            (fun n hn ↦ by simp only [Finset.mem_Ico] at hn ⊢; omega)
            (fun n₁ hn₁ n₂ hn₂ heq ↦ by
              simp only [Finset.mem_Ico] at hn₁ hn₂; omega)
            (fun m hm ↦ ⟨m + 1, by simp only [Finset.mem_Ico] at hm ⊢; omega, by omega⟩)
            (fun n hn ↦ by
              have hnP := (Finset.mem_Ico.mp hn).1
              rw [Nat.sub_add_cancel (by omega)])
        rw [hbij, Finset.sum_eq_sum_Ico_succ_bot (by omega : P₀ - 1 < M)]
        have hsP : s (P₀ - 1) = 0 := by
          dsimp only [s]; rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        rw [Nat.sub_add_cancel (by omega), hsP, zero_mul, zero_add]
      rw [h1, h2, h3]
      have hsub_add : ∀ a b c : ℂ, a + b - c = (a - c) + b := fun a b c ↦ by ring
      rw [hsub_add, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Complex.ofReal_sub]; ring
    have hL : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (M + 1), c n * (((n : ℝ) ^ (-δ) : ℝ) : ℂ))
        atTop (𝓝 (∑' n : ℕ, c n * (((n : ℝ) ^ (-δ) : ℝ) : ℂ))) :=
      (hc_sum σ hσ).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hR1 : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range M, g n) atTop (𝓝 (∑' n : ℕ, g n)) :=
      hg_sum.hasSum.tendsto_sum_nat
    have hR2 : Tendsto (fun M : ℕ ↦ s M * (((M : ℝ) ^ (-δ) : ℝ) : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun M : ℕ ↦ M_s * (M : ℝ) ^ (-δ))
        (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) ?_
      · have hnn := Real.rpow_nonneg (Nat.cast_nonneg M) (-δ)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_right (hs_bd M) hnn
      · simpa only [Function.comp_apply, mul_zero] using (tendsto_const_nhds (x := M_s)).mul
          ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop)
    have hR : Tendsto (fun M : ℕ ↦ (∑ n ∈ Finset.range M, g n) +
        s M * (((M : ℝ) ^ (-δ) : ℝ) : ℂ)) atTop (𝓝 (∑' n : ℕ, g n)) := by
      simpa only [add_zero] using hR1.add hR2
    exact tendsto_nhds_unique hL
      (hR.congr' (eventually_ge_atTop P₀ |>.mono fun M hM ↦ (hpart M hM).symm))
  have hdiff0 : Tendsto (fun σ : ℝ ↦
      (∑' n : ℕ, c n * (((n : ℝ) ^ (-(σ - 1)) : ℝ) : ℂ)) -
        L_S * (((P₀ : ℝ) ^ (-(σ - 1)) : ℝ) : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have hη2 : 0 < η / 2 := half_pos hη
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hs_lim) (η / 2) hη2
    let N₀ : ℕ := max P₀ N₁
    have hN₀_P₀ : P₀ ≤ N₀ := le_max_left _ _
    have hs_N₀ : ∀ n : ℕ, N₀ ≤ n → ‖s n - L_S‖ ≤ η / 2 := fun n hn ↦ by
      simpa only [dist_eq_norm] using (hN₁ n ((le_max_right _ _).trans hn)).le
    have hhead_lim : Tendsto (fun σ : ℝ ↦ ∑ n ∈ Finset.Ico P₀ N₀,
        (s n - L_S) * (((n : ℝ) ^ (-(σ - 1)) - ((n + 1 : ℕ) : ℝ) ^ (-(σ - 1)) : ℝ) : ℂ))
        (nhds 1) (𝓝 0) := by
      have hterm (n : ℕ) (hn : n ∈ Finset.Ico P₀ N₀) : Tendsto (fun σ : ℝ ↦
          (s n - L_S) * (((n : ℝ) ^ (-(σ - 1)) - ((n + 1 : ℕ) : ℝ) ^ (-(σ - 1)) : ℝ) : ℂ))
          (nhds 1) (𝓝 0) := by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Ico.mp hn).1])
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have hexp_cont : Continuous (fun σ : ℝ ↦ -(σ - 1)) :=
          (continuous_id.sub continuous_const).neg
        have hc1 : ContinuousAt (fun σ : ℝ ↦ (n : ℝ) ^ (-(σ - 1))) 1 :=
          ContinuousAt.rpow continuousAt_const hexp_cont.continuousAt (Or.inl hn0)
        have hc2 : ContinuousAt (fun σ : ℝ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(σ - 1))) 1 :=
          ContinuousAt.rpow continuousAt_const hexp_cont.continuousAt (Or.inl hn1)
        have hsub : Tendsto (fun σ : ℝ ↦ (n : ℝ) ^ (-(σ - 1)) - ((n + 1 : ℕ) : ℝ) ^ (-(σ - 1)))
            (nhds 1) (𝓝 0) := by
          simpa using hc1.tendsto.sub hc2.tendsto
        have hsub_c : Tendsto
            (fun σ : ℝ ↦ (((n : ℝ) ^ (-(σ - 1)) - ((n + 1 : ℕ) : ℝ) ^ (-(σ - 1)) : ℝ) : ℂ))
            (nhds 1) (𝓝 0) := by
          simpa only [Function.comp_def, Complex.ofReal_zero] using
            Complex.continuous_ofReal.continuousAt.tendsto.comp hsub
        simpa only [mul_zero] using tendsto_const_nhds.mul hsub_c
      simpa using tendsto_finsetSum (Finset.Ico P₀ N₀) hterm
    have hhead_ev : ∀ᶠ σ : ℝ in nhdsWithin 1 (Set.Ioi 1),
        ‖∑ n ∈ Finset.Ico P₀ N₀, (s n - L_S) *
          (((n : ℝ) ^ (-(σ - 1)) - ((n + 1 : ℕ) : ℝ) ^ (-(σ - 1)) : ℝ) : ℂ)‖ < η / 2 :=
      nhdsWithin_le_nhds ((Metric.tendsto_nhds.mp hhead_lim) (η / 2) hη2 |>.mono fun σ hσ ↦ by
        simpa only [Real.dist_eq, Complex.dist_eq, sub_zero] using hσ)
    filter_upwards [self_mem_nhdsWithin, hhead_ev] with σ hσ1 hhead
    have hσ : 1 < σ := hσ1
    set δ := σ - 1
    have hδ : 0 < δ := sub_pos.mpr hσ
    obtain ⟨hg_sum, h_id⟩ := h_abel_id σ hσ
    obtain ⟨hw_sum, hw_eq⟩ := hweight δ hδ
    let g₁ : ℕ → ℂ := fun n ↦
      if P₀ ≤ n then s n * (((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ) : ℝ) : ℂ) else 0
    let g₂ : ℕ → ℂ := fun n ↦
      if P₀ ≤ n then L_S * (((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ) : ℝ) : ℂ) else 0
    let g₃ : ℕ → ℂ := fun n ↦
      if P₀ ≤ n then (s n - L_S) * (((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ) : ℝ) : ℂ) else 0
    have hg₂_eq : g₂ = fun n ↦ L_S *
        ((if P₀ ≤ n then ((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ)) else 0 : ℝ) : ℂ) := by
      ext n; dsimp only [g₂]; split_ifs <;> simp
    have hg₂_sum : Summable g₂ := by
      rw [hg₂_eq]
      have hreal_sum : Summable (fun n ↦
          ((if P₀ ≤ n then ((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ)) else 0 : ℝ) : ℂ)) := by
        simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.summable hw_sum
      exact hreal_sum.mul_left L_S
    have hg₂_tsum : ∑' n : ℕ, g₂ n = L_S * (((P₀ : ℝ) ^ (-δ) : ℝ) : ℂ) := by
      rw [hg₂_eq, tsum_mul_left, ← Complex.ofReal_tsum, hw_eq]
    have hg₃_eq : g₃ = fun n ↦ g₁ n - g₂ n := by
      ext n; dsimp only [g₁, g₂, g₃]; split_ifs <;> [ring; simp]
    have hg₃_sum : Summable g₃ := hg₃_eq ▸ hg_sum.sub hg₂_sum
    have hdiff_tsum :
        (∑' n : ℕ, c n * (((n : ℝ) ^ (-δ) : ℝ) : ℂ)) - L_S * (((P₀ : ℝ) ^ (-δ) : ℝ) : ℂ) =
          ∑' n : ℕ, g₃ n := by
      rw [h_id, ← hg₂_tsum, hg₃_eq, hg_sum.tsum_sub hg₂_sum]
    rw [dist_zero_right, hdiff_tsum, ← hg₃_sum.sum_add_tsum_nat_add N₀]
    have hhead_eq : ∑ n ∈ Finset.range N₀, g₃ n = ∑ n ∈ Finset.Ico P₀ N₀,
        (s n - L_S) * (((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ) : ℝ) : ℂ) := by
      rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ P₀) hN₀_P₀]
      have hz : ∑ n ∈ Finset.Ico 0 P₀, g₃ n = 0 := Finset.sum_eq_zero fun n hn ↦ by
        dsimp only [g₃]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [(Finset.mem_Ico.mp hn).2])
      rw [hz, zero_add]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      dsimp only [g₃]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hn).1 h
    have htail_bd : ‖∑' i : ℕ, g₃ (i + N₀)‖ ≤ η / 2 := by
      have hsh_sum : Summable (fun i : ℕ ↦ g₃ (i + N₀)) :=
        (summable_nat_add_iff N₀).mpr hg₃_sum
      have hwt := hasSum_rpow_diff_tail N₀ (by omega) hδ
      have hterm_bd (i : ℕ) : ‖g₃ (i + N₀)‖ ≤
          (η / 2) * (((i + N₀ : ℕ) : ℝ) ^ (-δ) - ((i + N₀ + 1 : ℕ) : ℝ) ^ (-δ)) := by
        dsimp only [g₃]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), norm_mul, Complex.norm_real]
        have hdiff_nn : 0 ≤ ((i + N₀ : ℕ) : ℝ) ^ (-δ) - ((i + N₀ + 1 : ℕ) : ℝ) ^ (-δ) :=
          sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos
            (by exact_mod_cast (by omega : 0 < i + N₀))
            (by exact_mod_cast Nat.le_succ (i + N₀)) (neg_nonpos.mpr hδ.le))
        rw [Real.norm_of_nonneg hdiff_nn]
        exact mul_le_mul_of_nonneg_right (hs_N₀ (i + N₀) (by omega)) hdiff_nn
      have hw_le : (N₀ : ℝ) ^ (-δ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ N₀))
          (neg_nonpos.mpr hδ.le)
      calc
        ‖∑' i : ℕ, g₃ (i + N₀)‖
            ≤ ∑' i : ℕ, ‖g₃ (i + N₀)‖ := norm_tsum_le_tsum_norm hsh_sum.norm
        _ ≤ ∑' i : ℕ, (η / 2) * (((i + N₀ : ℕ) : ℝ) ^ (-δ) - ((i + N₀ + 1 : ℕ) : ℝ) ^ (-δ)) :=
            hsh_sum.norm.tsum_le_tsum hterm_bd (hwt.summable.mul_left (η / 2))
        _ = (η / 2) * ∑' i : ℕ, (((i + N₀ : ℕ) : ℝ) ^ (-δ) - ((i + N₀ + 1 : ℕ) : ℝ) ^ (-δ)) :=
            tsum_mul_left
        _ = (η / 2) * (N₀ : ℝ) ^ (-δ) := by rw [hwt.tsum_eq]
        _ ≤ (η / 2) * 1 := mul_le_mul_of_nonneg_left hw_le hη2.le
        _ = η / 2 := mul_one _
    calc
      ‖(∑ n ∈ Finset.range N₀, g₃ n) + ∑' i : ℕ, g₃ (i + N₀)‖
          ≤ ‖∑ n ∈ Finset.range N₀, g₃ n‖ + ‖∑' i : ℕ, g₃ (i + N₀)‖ := norm_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add_of_lt_of_le (by rwa [hhead_eq]) htail_bd
      _ = η := add_halves η
  have hP_lim : Tendsto (fun σ : ℝ ↦ L_S * (((P₀ : ℝ) ^ (-(σ - 1)) : ℝ) : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 L_S) := by
    have hp0 : (P₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp_cont : Continuous (fun σ : ℝ ↦ -(σ - 1)) :=
      (continuous_id.sub continuous_const).neg
    have hc : ContinuousAt (fun σ : ℝ ↦ (P₀ : ℝ) ^ (-(σ - 1))) 1 :=
      ContinuousAt.rpow continuousAt_const hexp_cont.continuousAt (Or.inl hp0)
    have hc' : Tendsto (fun σ : ℝ ↦ (((P₀ : ℝ) ^ (-(σ - 1)) : ℝ) : ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (𝓝 1) := by
      have h_lim : Tendsto (fun σ : ℝ ↦ (((P₀ : ℝ) ^ (-(σ - 1)) : ℝ) : ℂ))
          (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (((P₀ : ℝ) ^ (-(1 - 1 : ℝ)) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (hc.tendsto.mono_left nhdsWithin_le_nhds)
      simpa using h_lim
    simpa only [mul_one] using tendsto_const_nhds.mul hc'
  simpa only [sub_add_cancel, zero_add] using hdiff0.add hP_lim

private lemma tendsto_prime_pow_tsum_nhdsWithin {ε : ℝ} {ρ : ℕ → ℂ}
    (hρ : IsWeakFrobenianMultiplicative ε ρ) {p : ℕ} (hp : p.Prime) :
    Tendsto (fun σ : ℝ ↦ ∑' k : ℕ, ρ (p ^ k) * ((p : ℂ) ^ (-(σ : ℂ))) ^ k)
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (∑' k : ℕ, ρ (p ^ k) / (p : ℂ) ^ k)) := by
  obtain ⟨C, _, hC⟩ := exists_poly_bound_one_le hρ
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlt1 : (p : ℝ) ^ (ε - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp1 (sub_neg.mpr hρ.eps_lt_one)
  have hbound_sum : Summable (fun k : ℕ ↦ C * ((p : ℝ) ^ (ε - 1)) ^ k) :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg hp_pos.le _) hlt1).mul_left C
  have h_pt (k : ℕ) :
      Tendsto (fun σ : ℝ ↦ ρ (p ^ k) * ((p : ℂ) ^ (-(σ : ℂ))) ^ k)
        (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (ρ (p ^ k) / (p : ℂ) ^ k)) := by
    have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hc : ContinuousAt (fun σ : ℝ ↦ ((p : ℂ) ^ (-(σ : ℂ))) ^ k) 1 :=
      ((continuousAt_const_cpow hp_c).comp
        (Complex.continuous_ofReal.continuousAt.neg)).pow k
    have hlim : Tendsto (fun σ : ℝ ↦ ρ (p ^ k) * ((p : ℂ) ^ (-(σ : ℂ))) ^ k)
        (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (ρ (p ^ k) * ((p : ℂ) ^ (-(1 : ℝ) : ℂ)) ^ k)) :=
      tendsto_const_nhds.mul (hc.tendsto.mono_left nhdsWithin_le_nhds)
    simpa only [Complex.ofReal_one, Complex.cpow_neg_one, inv_pow, div_eq_mul_inv] using hlim
  have h_dom : ∀ᶠ σ : ℝ in nhdsWithin 1 (Set.Ioi 1),
      ∀ k : ℕ, ‖ρ (p ^ k) * ((p : ℂ) ^ (-(σ : ℂ))) ^ k‖ ≤ C * ((p : ℝ) ^ (ε - 1)) ^ k := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ k
    exact norm_prime_pow_cpow_le hC hp (by simpa using (hσ : 1 < σ).le) k
  exact tendsto_tsum_of_dominated_convergence hbound_sum h_pt h_dom

private lemma tendsto_frobLocalFactor_nhdsWithin {ε : ℝ} {ρ : ℕ → ℂ}
    (hρ : IsWeakFrobenianMultiplicative ε ρ) {p : ℕ} (hp : p.Prime) :
    Tendsto (fun σ : ℝ ↦ frobLocalFactor ρ σ p) (nhdsWithin 1 (Set.Ioi 1))
      (𝓝 (frobLocalFactor ρ 1 p)) := by
  have h1 := tendsto_prime_pow_tsum_nhdsWithin hρ hp
  have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hslit : 1 - (p : ℂ) ^ (-((1 : ℝ) : ℂ)) ∈ Complex.slitPlane :=
    prime_one_sub_cpow_mem_slitPlane hp le_rfl
  have hc_base : ContinuousAt (fun σ : ℝ ↦ 1 - (p : ℂ) ^ (-(σ : ℂ))) 1 :=
    continuousAt_const.sub ((continuousAt_const_cpow hp_c).comp
      Complex.continuous_ofReal.continuousAt.neg)
  have h2 : Tendsto (fun σ : ℝ ↦ (1 - (p : ℂ) ^ (-(σ : ℂ))) ^ frobenianMean ρ)
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 ((1 - (p : ℂ)⁻¹) ^ frobenianMean ρ)) := by
    have hpow : Tendsto (fun σ : ℝ ↦ (1 - (p : ℂ) ^ (-(σ : ℂ))) ^ frobenianMean ρ)
        (𝓝 1) (𝓝 ((1 - (p : ℂ) ^ (-((1 : ℝ) : ℂ))) ^ frobenianMean ρ)) :=
      (continuousAt_cpow_const hslit).tendsto.comp hc_base.tendsto
    simpa only [Complex.ofReal_one, Complex.cpow_neg_one] using
      hpow.mono_left nhdsWithin_le_nhds
  rw [frobLocalFactor_one]
  exact h1.mul h2

private lemma tendsto_sub_one_cpow_mul_LSeries_divisorPow (w : ℂ) :
    Tendsto (fun σ : ℝ ↦
        ((σ - 1 : ℝ) : ℂ) ^ w * LSeries (ArithmeticFunction.divisorPow w ·) (σ : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 1) := by
  have hres : Tendsto (fun σ : ℝ ↦ (σ - 1) * (riemannZeta (σ : ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 1) := by
    have hc : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 1 {1}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      intro h1
      have := congrArg Complex.re h1
      simp only [Complex.ofReal_re, Complex.one_re] at this
      linarith [show (1 : ℝ) < σ from hσ]
    have hcomp := (Complex.continuous_re.continuousAt.tendsto.comp
      (riemannZeta_residue_one.comp hc))
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ _
    simp only [Function.comp_apply, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
      Complex.mul_re, Complex.sub_im, Complex.ofReal_im, Complex.one_im, sub_self, zero_mul,
      sub_zero]
  have hlog : Tendsto (fun σ : ℝ ↦ Real.log ((σ - 1) * (riemannZeta (σ : ℂ)).re))
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hres
  have hexp : Tendsto (fun σ : ℝ ↦
      Complex.exp (w * (Real.log ((σ - 1) * (riemannZeta (σ : ℂ)).re) : ℂ)))
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 1) := by
    have hlog_c : Tendsto
        (fun σ : ℝ ↦ (Real.log ((σ - 1) * (riemannZeta (σ : ℂ)).re) : ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hlog
    have hcont : Tendsto (fun σ : ℝ ↦
        w * (Real.log ((σ - 1) * (riemannZeta (σ : ℂ)).re) : ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hlog_c
    simpa only [Function.comp_def, Complex.exp_zero] using
      Complex.continuous_exp.continuousAt.tendsto.comp hcont
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ1 : 1 < σ := hσ
  have hs_re : 1 < (σ : ℂ).re := by simpa using hσ1
  have hsub_pos : 0 < σ - 1 := sub_pos.mpr hσ1
  have him_log : (Complex.logRiemannZeta (σ : ℂ)).im = 0 := by
    have hhas := Complex.hasSum_primes_neg_log_logRiemannZeta hs_re
    have him := Complex.imCLM.hasSum hhas
    have hzero : (fun p : Nat.Primes ↦
        Complex.imCLM (-Complex.log (1 - (p : ℂ) ^ (-(σ : ℂ))))) = fun _ ↦ 0 := by
      ext p
      have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.prop.one_lt
      have hp_pos : 0 < 1 - ((p : ℕ) : ℝ) ^ (-σ) := by
        have := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith : -σ < 0)
        linarith
      rw [Complex.imCLM_apply, prime_cpow_neg_real_eq, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, ← Complex.ofReal_log hp_pos.le, Complex.neg_im,
        Complex.ofReal_im, neg_zero]
    rw [hzero] at him
    exact him.unique hasSum_zero
  have hlog_eq :
      Complex.logRiemannZeta (σ : ℂ) = ((Complex.logRiemannZeta (σ : ℂ)).re : ℂ) :=
    Complex.ext rfl (by simp [him_log])
  have hzeta_eq : riemannZeta (σ : ℂ) =
      ((Real.exp (Complex.logRiemannZeta (σ : ℂ)).re : ℝ) : ℂ) := by
    have hexp_rz := Complex.exp_logRiemannZeta hs_re
    rw [hlog_eq, ← Complex.ofReal_exp] at hexp_rz
    exact hexp_rz.symm
  have hzeta_pos : 0 < (riemannZeta (σ : ℂ)).re := by
    rw [hzeta_eq, Complex.ofReal_re]; exact Real.exp_pos _
  have hlog_re : (Complex.logRiemannZeta (σ : ℂ)).re = Real.log (riemannZeta (σ : ℂ)).re := by
    have hre : (riemannZeta (σ : ℂ)).re = Real.exp (Complex.logRiemannZeta (σ : ℂ)).re := by
      rw [hzeta_eq, Complex.ofReal_re]
    rw [hre, Real.log_exp]
  have hL : LSeries (ArithmeticFunction.divisorPow w ·) (σ : ℂ) =
      Complex.exp (w * (Real.log (riemannZeta (σ : ℂ)).re : ℂ)) := by
    rw [ArithmeticFunction.LSeries_divisorPow_eq_riemannZetaPow w hs_re,
      Complex.riemannZetaPow_def, hlog_eq, hlog_re]
  have hcpow : ((σ - 1 : ℝ) : ℂ) ^ w = Complex.exp (w * (Real.log (σ - 1) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hsub_pos.ne'),
      ← Complex.ofReal_log hsub_pos.le, mul_comm]
  rw [hcpow, hL, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add,
    ← Real.log_mul hsub_pos.ne' hzeta_pos.ne']

/-! ### Core decomposition and main public theorems -/

private lemma eulerProduct_core {ε : ℝ} {ρ : ℕ → ℂ}
    (hρ : IsWeakFrobenianMultiplicative ε ρ) :
    ∃ L_prod : ℂ,
      ((∀ p : ℕ, p.Prime → frobLocalFactor ρ 1 p ≠ 0) → L_prod ≠ 0) ∧
      frobEulerConst ρ = (Complex.Gamma (frobenianMean ρ))⁻¹ * L_prod ∧
      Tendsto (fun N : ℕ ↦
        ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          (∑' k : ℕ, ρ (p ^ k) / (p : ℂ) ^ k) * (1 - (p : ℂ)⁻¹) ^ frobenianMean ρ)
        atTop (𝓝 L_prod) ∧
      Tendsto (fun σ : ℝ ↦
        ((σ - 1 : ℝ) : ℂ) ^ frobenianMean ρ * LSeries (fun n ↦ ρ n) (σ : ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (𝓝 L_prod) := by
  set w := frobenianMean ρ
  obtain ⟨B, _, hB⟩ := hρ.isFrobenian.exists_norm_prime_le
  obtain ⟨P₀, C₂, hP₀, hC₂_nn, happrox⟩ := local_factor_log_approx hρ
  obtain ⟨L_S, hL_S⟩ := exists_tendsto_mertens_diff hρ hP₀
  let u : ℝ → ℕ → ℂ := fun σ p ↦
    (∑' k : ℕ, ρ (p ^ k) * ((p : ℂ) ^ (-(σ : ℂ))) ^ k) - 1
  let a : ℝ → ℕ → ℂ := fun σ p ↦
    Complex.log (1 + u σ p) + w * Complex.log (1 - (p : ℂ) ^ (-(σ : ℂ)))
  let r : ℝ → ℕ → ℂ := fun σ p ↦
    a σ p - (ρ p - w) * (p : ℂ) ^ (-(σ : ℂ))
  let s_fin : Finset Nat.Primes := Finset.subtype Nat.Prime (Finset.Icc 1 (P₀ - 1))
  let s_set : Set Nat.Primes := (s_fin : Set Nat.Primes)
  let s_compl : Set Nat.Primes := s_setᶜ
  have hs_fin_mem (p : Nat.Primes) : p ∈ s_fin ↔ (p : ℕ) < P₀ := by
    let p' : Subtype Nat.Prime := p
    suffices h : p' ∈ Finset.subtype Nat.Prime (Finset.Icc 1 (P₀ - 1)) ↔ (p' : ℕ) < P₀ from h
    rw [Finset.mem_subtype, Finset.mem_Icc]
    have hp1 : 1 ≤ (p : ℕ) := p.prop.pos
    exact ⟨fun h ↦ by omega, fun h ↦ ⟨hp1, by omega⟩⟩
  have hs_compl_mem (p : Nat.Primes) : p ∈ s_compl ↔ P₀ ≤ (p : ℕ) := by
    change p ∉ s_fin ↔ P₀ ≤ (p : ℕ)
    rw [hs_fin_mem]; omega
  let r_sub : ℝ → s_compl → ℂ := fun σ p ↦ r σ (p.1 : ℕ)
  have hr_bd (σ : ℝ) (hσ : 1 ≤ σ) (p : s_compl) :
      ‖r_sub σ p‖ ≤ C₂ / ((p.1 : ℕ) : ℝ) ^ 2 :=
    (happrox (p.1 : ℕ) p.1.prop ((hs_compl_mem p.1).mp p.2) σ hσ).2.2
  have hbound_sum : Summable (fun p : s_compl ↦ C₂ / ((p.1 : ℕ) : ℝ) ^ 2) := by
    have hinj : Function.Injective (fun p : s_compl ↦ (p.1 : ℕ)) :=
      fun _ _ h ↦ Subtype.ext (Subtype.ext h)
    have hnat : Summable (fun n : ℕ ↦ C₂ / (n : ℝ) ^ 2) := by
      simpa only [Real.rpow_two, ← div_eq_mul_inv] using
        (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).mul_left C₂
    exact hnat.comp_injective hinj
  have hr_sum (σ : ℝ) (hσ : 1 ≤ σ) : Summable (r_sub σ) :=
    hbound_sum.of_norm_bounded fun p ↦ hr_bd σ hσ p
  let F₀ : ℝ → ℂ := fun σ ↦
    ∏ p ∈ (Finset.Icc 1 (P₀ - 1)).filter Nat.Prime, frobLocalFactor ρ σ p
  let R_err : ℝ → ℂ := fun σ ↦ ∑' p : s_compl, r_sub σ p
  let L_prod : ℂ := F₀ 1 * Complex.exp (L_S + R_err 1)
  have hL_ne : (∀ p : ℕ, p.Prime → frobLocalFactor ρ 1 p ≠ 0) → L_prod ≠ 0 := by
    intro hne
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    dsimp only [F₀]
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact hne p (Finset.mem_filter.mp hp).2
  have hpart_lim : Tendsto (fun N : ℕ ↦
      ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        (∑' k : ℕ, ρ (p ^ k) / (p : ℂ) ^ k) * (1 - (p : ℂ)⁻¹) ^ w)
      atTop (𝓝 L_prod) := by
    let r_ext : Nat.Primes → ℂ := fun p ↦ if P₀ ≤ (p : ℕ) then r 1 (p : ℕ) else 0
    have hr_ext_sum : Summable r_ext := by
      have hinj : Function.Injective (fun p : Nat.Primes ↦ (p : ℕ)) := Subtype.val_injective
      have hnat : Summable (fun n : ℕ ↦ C₂ / (n : ℝ) ^ 2) := by
        simpa only [Real.rpow_two, ← div_eq_mul_inv] using
          (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).mul_left C₂
      refine (hnat.comp_injective hinj).of_norm_bounded fun p ↦ ?_
      dsimp only [r_ext]
      split_ifs with hpP
      · exact (happrox (p : ℕ) p.prop hpP 1 le_rfl).2.2
      · rw [norm_zero]; exact div_nonneg hC₂_nn (sq_nonneg _)
    have hr_ext_tsum : ∑' p : Nat.Primes, r_ext p = R_err 1 := by
      rw [← hr_ext_sum.sum_add_tsum_compl (s := s_fin)]
      have hzero : ∑ p ∈ s_fin, r_ext p = 0 := Finset.sum_eq_zero fun p hp ↦ by
        dsimp only [r_ext]
        exact ite_eq_right_iff.mpr fun h ↦ absurd ((hs_fin_mem p).mp hp) (by omega)
      have hcompl : (∑' p : s_compl, r_ext (p : Nat.Primes)) = R_err 1 := by
        dsimp only [R_err]
        refine tsum_congr fun p ↦ ?_
        dsimp only [r_ext, r_sub]
        exact ite_eq_left_iff.mpr fun h ↦ absurd ((hs_compl_mem p.1).mp p.2) h
      rw [hzero, zero_add]
      exact hcompl
    let primesFinset : ℕ → Finset Nat.Primes := fun N ↦
      Finset.subtype Nat.Prime (Finset.Icc 1 N)
    have hpf_mono : Monotone primesFinset := fun m n hmn ↦
      Finset.subtype_mono (Finset.Icc_subset_Icc_right hmn)
    have hpf_cov : ∀ p : Nat.Primes, ∃ N : ℕ, p ∈ primesFinset N := fun p ↦
      ⟨(p : ℕ), by
        let p' : Subtype Nat.Prime := p
        suffices h : p' ∈ Finset.subtype Nat.Prime (Finset.Icc 1 (p : ℕ)) from h
        rw [Finset.mem_subtype, Finset.mem_Icc]
        exact ⟨p.prop.pos, le_rfl⟩⟩
    have hpf_tendsto : Tendsto primesFinset atTop atTop :=
      Filter.tendsto_atTop_finset_of_monotone hpf_mono hpf_cov
    have hr_hasSum : HasSum r_ext (R_err 1) := hr_ext_tsum ▸ hr_ext_sum.hasSum
    have hr_nat_lim :
        Tendsto (fun N : ℕ ↦ ∑ p ∈ primesFinset N, r_ext p) atTop (𝓝 (R_err 1)) :=
      hr_hasSum.comp hpf_tendsto
    have hr_icc_lim : Tendsto (fun N : ℕ ↦
        ∑ p ∈ (Finset.Icc P₀ N).filter Nat.Prime, r 1 p) atTop (𝓝 (R_err 1)) := by
      refine hr_nat_lim.congr' ?_
      filter_upwards [eventually_ge_atTop P₀] with N hN
      have hsub_eq : ∑ p ∈ primesFinset N, r_ext p =
          ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            (if P₀ ≤ p then r 1 p else 0) := by
        change ∑ p ∈ Finset.subtype Nat.Prime (Finset.Icc 1 N),
            (if P₀ ≤ (p : ℕ) then r 1 p else 0) =
          ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            (if P₀ ≤ p then r 1 p else 0)
        exact Finset.sum_subtype_eq_sum_filter
          (fun p ↦ if P₀ ≤ p then r 1 p else 0)
      have hsplit : (Finset.Icc 1 N).filter Nat.Prime =
          (Finset.Icc 1 (P₀ - 1)).filter Nat.Prime ∪
            (Finset.Icc P₀ N).filter Nat.Prime := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hp1, hpN⟩, hpr⟩
          by_cases hpP : p ≤ P₀ - 1
          · exact Or.inl ⟨⟨hp1, hpP⟩, hpr⟩
          · exact Or.inr ⟨⟨by omega, hpN⟩, hpr⟩
        · rintro (⟨⟨hp1, hpP⟩, hpr⟩ | ⟨⟨hpP, hpN⟩, hpr⟩)
          · exact ⟨⟨hp1, by omega⟩, hpr⟩
          · exact ⟨⟨by omega, hpN⟩, hpr⟩
      have hdisj : Disjoint ((Finset.Icc 1 (P₀ - 1)).filter Nat.Prime)
          ((Finset.Icc P₀ N).filter Nat.Prime) :=
        Finset.disjoint_left.mpr fun p h1 h2 ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
      rw [hsub_eq, hsplit, Finset.sum_union hdisj]
      have hlo : ∑ p ∈ (Finset.Icc 1 (P₀ - 1)).filter Nat.Prime,
          (if P₀ ≤ p then r 1 p else 0) = 0 := Finset.sum_eq_zero fun p hp ↦ by
        have hpP : p ≤ P₀ - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      have hhi : ∑ p ∈ (Finset.Icc P₀ N).filter Nat.Prime,
          (if P₀ ≤ p then r 1 p else 0) =
          ∑ p ∈ (Finset.Icc P₀ N).filter Nat.Prime, r 1 p :=
        Finset.sum_congr rfl fun p hp ↦
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1 h
      rw [hlo, zero_add, hhi]
    have ha_lim : Tendsto (fun N : ℕ ↦
        ∑ p ∈ (Finset.Icc P₀ N).filter Nat.Prime, a 1 p) atTop (𝓝 (L_S + R_err 1)) := by
      refine (hL_S.add hr_icc_lim).congr' ?_
      filter_upwards [eventually_ge_atTop P₀] with N _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [r]
      rw [Complex.ofReal_one, Complex.cpow_neg_one, div_eq_mul_inv]
      ring
    have hexp_lim : Tendsto (fun N : ℕ ↦
        F₀ 1 * Complex.exp (∑ p ∈ (Finset.Icc P₀ N).filter Nat.Prime, a 1 p))
        atTop (𝓝 L_prod) :=
      tendsto_const_nhds.mul (Complex.continuous_exp.continuousAt.tendsto.comp ha_lim)
    refine hexp_lim.congr' ?_
    filter_upwards [eventually_ge_atTop P₀] with N hN
    have hsplit : (Finset.Icc 1 N).filter Nat.Prime =
        (Finset.Icc 1 (P₀ - 1)).filter Nat.Prime ∪
          (Finset.Icc P₀ N).filter Nat.Prime := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hp1, hpN⟩, hpr⟩
        by_cases hpP : p ≤ P₀ - 1
        · exact Or.inl ⟨⟨hp1, hpP⟩, hpr⟩
        · exact Or.inr ⟨⟨by omega, hpN⟩, hpr⟩
      · rintro (⟨⟨hp1, hpP⟩, hpr⟩ | ⟨⟨hpP, hpN⟩, hpr⟩)
        · exact ⟨⟨hp1, by omega⟩, hpr⟩
        · exact ⟨⟨by omega, hpN⟩, hpr⟩
    have hdisj : Disjoint ((Finset.Icc 1 (P₀ - 1)).filter Nat.Prime)
        ((Finset.Icc P₀ N).filter Nat.Prime) :=
      Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
    have hexp_prod : Complex.exp (∑ p ∈ (Finset.Icc P₀ N).filter Nat.Prime, a 1 p) =
        ∏ p ∈ (Finset.Icc P₀ N).filter Nat.Prime, frobLocalFactor ρ 1 p := by
      rw [Complex.exp_sum]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
      exact ((happrox p hpr (Finset.mem_Icc.mp hpI).1 1 le_rfl).2.1).symm
    rw [hexp_prod]
    dsimp only [F₀]
    rw [← Finset.prod_union hdisj, ← hsplit]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    exact frobLocalFactor_one ρ p
  have hfrob_eq : frobEulerConst ρ = (Complex.Gamma w)⁻¹ * L_prod := by
    rw [frobEulerConst_def, hpart_lim.limUnder_eq]
  have hR_lim : Tendsto R_err (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (R_err 1)) := by
    have h_pt (p : s_compl) :
        Tendsto (fun σ : ℝ ↦ r_sub σ p) (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (r_sub 1 p)) := by
      set q : ℕ := (p.1 : ℕ)
      have hq : q.Prime := p.1.prop
      have hqP₀ : P₀ ≤ q := (hs_compl_mem p.1).mp p.2
      have hq_c : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
      have hu_lim : Tendsto (fun σ : ℝ ↦ 1 + u σ q)
          (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (1 + u 1 q)) := by
        have ht := tendsto_prime_pow_tsum_nhdsWithin hρ hq
        have h1u : ∀ σ : ℝ, 1 + u σ q =
            ∑' k : ℕ, ρ (q ^ k) * ((q : ℂ) ^ (-(σ : ℂ))) ^ k := fun σ ↦ by
          dsimp only [u]; ring
        simp_rw [h1u]
        simpa only [Complex.ofReal_one, Complex.cpow_neg_one, inv_pow, div_eq_mul_inv] using ht
      have h1u_slit : 1 + u 1 q ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        refine Or.inl ?_
        have hu_half := (happrox q hq hqP₀ 1 le_rfl).1
        have hre_abs : |(u 1 q).re| ≤ ‖u 1 q‖ := Complex.abs_re_le_norm (u 1 q)
        have hre_ge : -(1 / 2 : ℝ) ≤ (u 1 q).re := by linarith [(abs_le.mp hre_abs).1]
        rw [Complex.add_re, Complex.one_re]
        linarith
      have hlog1 : Tendsto (fun σ : ℝ ↦ Complex.log (1 + u σ q))
          (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (Complex.log (1 + u 1 q))) :=
        (continuousAt_clog h1u_slit).tendsto.comp hu_lim
      have hsub_lim : Tendsto (fun σ : ℝ ↦ 1 - (q : ℂ) ^ (-(σ : ℂ)))
          (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (1 - (q : ℂ) ^ (-(1 : ℂ)))) := by
        have hc : ContinuousAt (fun σ : ℝ ↦ 1 - (q : ℂ) ^ (-(σ : ℂ))) 1 :=
          continuousAt_const.sub ((continuousAt_const_cpow hq_c).comp
            Complex.continuous_ofReal.continuousAt.neg)
        simpa only [Complex.ofReal_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hsub_slit : 1 - (q : ℂ) ^ (-(1 : ℂ)) ∈ Complex.slitPlane := by
        simpa only [Complex.ofReal_one] using prime_one_sub_cpow_mem_slitPlane hq le_rfl
      have hlog2 : Tendsto (fun σ : ℝ ↦ w * Complex.log (1 - (q : ℂ) ^ (-(σ : ℂ))))
          (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (w * Complex.log (1 - (q : ℂ) ^ (-(1 : ℂ))))) :=
        tendsto_const_nhds.mul ((continuousAt_clog hsub_slit).tendsto.comp hsub_lim)
      have hpow_lim : Tendsto (fun σ : ℝ ↦ (ρ q - w) * (q : ℂ) ^ (-(σ : ℂ)))
          (nhdsWithin 1 (Set.Ioi 1)) (𝓝 ((ρ q - w) * (q : ℂ) ^ (-(1 : ℂ)))) := by
        have hc : ContinuousAt (fun σ : ℝ ↦ (q : ℂ) ^ (-(σ : ℂ))) 1 :=
          (continuousAt_const_cpow hq_c).comp Complex.continuous_ofReal.continuousAt.neg
        exact tendsto_const_nhds.mul
          (by simpa only [Complex.ofReal_one] using hc.tendsto.mono_left nhdsWithin_le_nhds)
      exact (hlog1.add hlog2).sub hpow_lim
    have h_dom : ∀ᶠ σ : ℝ in nhdsWithin 1 (Set.Ioi 1),
        ∀ p : s_compl, ‖r_sub σ p‖ ≤ C₂ / ((p.1 : ℕ) : ℝ) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with σ hσ p
      exact hr_bd σ (hσ : 1 < σ).le p
    exact tendsto_tsum_of_dominated_convergence hbound_sum h_pt h_dom
  have hF₀_lim : Tendsto F₀ (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (F₀ 1)) := by
    dsimp only [F₀]
    refine tendsto_finsetProd _ fun p hp ↦ ?_
    exact tendsto_frobLocalFactor_nhdsWithin hρ (Finset.mem_filter.mp hp).2
  let S_diff : ℝ → ℂ := fun σ ↦
    ∑' p : s_compl, (ρ (p.1 : ℕ) - w) * ((p.1 : ℕ) : ℂ) ^ (-(σ : ℂ))
  have hS_diff_lim : Tendsto S_diff (nhdsWithin 1 (Set.Ioi 1)) (𝓝 L_S) := by
    let c : ℕ → ℂ := fun n ↦ if P₀ ≤ n ∧ n.Prime then (ρ n - w) / (n : ℂ) else 0
    have hc0 : ∀ n < P₀, c n = 0 := fun n hn ↦ by
      dsimp only [c]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega)
    have hs_lim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc P₀ n, c k) atTop (𝓝 L_S) := by
      refine hL_S.congr fun n ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkP : P₀ ≤ k := (Finset.mem_Icc.mp hk).1
      dsimp only [c]
      by_cases hkpr : k.Prime
      · simp only [hkpr, hkP, and_self, ↓reduceIte]; rfl
      · simp only [hkpr, and_false, ↓reduceIte]
    have hc_term (σ : ℝ) (n : ℕ) (hnP : P₀ ≤ n) (hnpr : n.Prime) :
        ((ρ n - w) / (n : ℂ)) * (((n : ℝ) ^ (-(σ - 1)) : ℝ) : ℂ) =
          (ρ n - w) * (n : ℂ) ^ (-(σ : ℂ)) := by
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnpr.ne_zero
      rw [div_eq_mul_inv, mul_assoc]
      congr 1
      rw [← Complex.cpow_neg_one (n : ℂ), ← Complex.ofReal_natCast n,
        Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast, Complex.ofReal_neg,
        Complex.ofReal_sub, Complex.ofReal_one, ← Complex.cpow_add _ _ hn0]
      congr 1; ring
    have hc_sum (σ : ℝ) (hσ : 1 < σ) :
        Summable (fun n : ℕ ↦ c n * (((n : ℝ) ^ (-(σ - 1)) : ℝ) : ℂ)) := by
      have hnat : Summable (fun n : ℕ ↦ (B + ‖w‖) * (n : ℝ) ^ (-σ)) := by
        refine ((Real.summable_nat_rpow_inv.mpr hσ).congr fun n ↦ ?_).mul_left (B + ‖w‖)
        rw [Real.rpow_neg (Nat.cast_nonneg n)]
      refine hnat.of_norm_bounded fun n ↦ ?_
      dsimp only [c]
      split_ifs with h
      · rw [hc_term σ n h.1 h.2, norm_mul,
          Complex.norm_natCast_cpow_of_pos h.2.pos, Complex.neg_re, Complex.ofReal_re]
        exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hB n h.2) le_rfl))
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      · rw [zero_mul, norm_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hS_eq : ∀ σ : ℝ, 1 < σ →
        S_diff σ = ∑' n : ℕ, c n * (((n : ℝ) ^ (-(σ - 1)) : ℝ) : ℂ) := by
      intro σ _
      let j : s_compl → ℕ := fun p ↦ (p.1 : ℕ)
      have hj_inj : Function.Injective j := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
      have hsupp : Function.support (fun n : ℕ ↦ c n * (((n : ℝ) ^ (-(σ - 1)) : ℝ) : ℂ)) ⊆
          Set.range j := by
        intro n hn
        rw [Function.mem_support] at hn
        by_contra hnot
        apply hn
        have hn' : ¬ (P₀ ≤ n ∧ n.Prime) := by
          rintro ⟨hnP, hnpr⟩
          exact hnot ⟨⟨⟨n, hnpr⟩, (hs_compl_mem ⟨n, hnpr⟩).mpr hnP⟩, rfl⟩
        dsimp only [c]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn', zero_mul]
      rw [← hj_inj.tsum_eq hsupp]
      refine tsum_congr fun p ↦ ?_
      have hpP : P₀ ≤ j p := (hs_compl_mem p.1).mp p.2
      have hppr : (j p).Prime := p.1.prop
      dsimp only [j, c]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hpP, hppr⟩ h, hc_term σ (j p) hpP hppr]
    have h_abel := tendsto_abel_prime_diff hP₀ c hc0 hs_lim hc_sum
    refine h_abel.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (hS_eq σ hσ).symm
  have hprod_rhs_lim : Tendsto (fun σ : ℝ ↦ F₀ σ * Complex.exp (S_diff σ + R_err σ))
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 L_prod) :=
    hF₀_lim.mul (Complex.continuous_exp.continuousAt.tendsto.comp (hS_diff_lim.add hR_lim))
  have hL_prod_lim : Tendsto (fun σ : ℝ ↦
      LSeries (fun n ↦ ρ n) (σ : ℂ) * LSeries (ArithmeticFunction.divisorPow (-w) ·) (σ : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 L_prod) := by
    refine hprod_rhs_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ1 : 1 < σ := hσ
    have hs_re : 1 < (σ : ℂ).re := by simpa using hσ1
    have h1 := hasProd_LSeries_of_isWeakFrobenianMultiplicative hρ hs_re
    have h2 := ArithmeticFunction.LSeries_divisorPow_eulerProduct_hasProd (-w) hs_re
    have hmul : HasProd (fun p : Nat.Primes ↦ frobLocalFactor ρ σ (p : ℕ))
        (LSeries (fun n ↦ ρ n) (σ : ℂ) *
          LSeries (ArithmeticFunction.divisorPow (-w) ·) (σ : ℂ)) := by
      refine (h1.mul h2).congr_fun fun p ↦ ?_
      dsimp only [frobLocalFactor]
      rw [neg_neg]
    have hlo : HasProd (fun p : s_set ↦ frobLocalFactor ρ σ (p.1 : ℕ))
        (F₀ σ) := by
      have hfin := s_fin.hasProd (fun p : Nat.Primes ↦ frobLocalFactor ρ σ (p : ℕ))
      have hF₀_eq : ∏ p ∈ s_fin, frobLocalFactor ρ σ (p : ℕ) = F₀ σ := by
        change ∏ p ∈ Finset.subtype Nat.Prime (Finset.Icc 1 (P₀ - 1)),
            frobLocalFactor ρ σ p = F₀ σ
        exact Finset.prod_subtype_eq_prod_filter (fun p ↦ frobLocalFactor ρ σ p)
      rwa [hF₀_eq] at hfin
    have hS_sum : Summable (fun p : s_compl ↦
        (ρ (p.1 : ℕ) - w) * ((p.1 : ℕ) : ℂ) ^ (-(σ : ℂ))) := by
      have hinj : Function.Injective (fun p : s_compl ↦ (p.1 : ℕ)) :=
        fun _ _ h ↦ Subtype.ext (Subtype.ext h)
      have hnat : Summable (fun n : ℕ ↦ (B + ‖w‖) * (n : ℝ) ^ (-σ)) :=
        ((Real.summable_nat_rpow_inv.mpr hσ1).congr fun n ↦ by
          rw [Real.rpow_neg (Nat.cast_nonneg n)]).mul_left (B + ‖w‖)
      refine (hnat.comp_injective hinj).of_norm_bounded fun p ↦ ?_
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos p.1.prop.pos, Complex.neg_re,
        Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans (add_le_add (hB (p.1 : ℕ) p.1.prop) le_rfl))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have ha_sum : HasSum (fun p : s_compl ↦ a σ (p.1 : ℕ))
        (S_diff σ + R_err σ) := by
      have hadd := hS_sum.hasSum.add (hr_sum σ hσ1.le).hasSum
      refine hadd.congr_fun fun p ↦ ?_
      dsimp only [r_sub, r]; ring
    have hhi : HasProd (fun p : s_compl ↦ frobLocalFactor ρ σ (p.1 : ℕ))
        (Complex.exp (S_diff σ + R_err σ)) := by
      refine ha_sum.cexp.congr_fun fun p ↦ ?_
      exact (happrox (p.1 : ℕ) p.1.prop ((hs_compl_mem p.1).mp p.2) σ hσ1.le).2.1
    exact (hmul.unique (hlo.mul_compl hhi)).symm
  have habel_lim : Tendsto (fun σ : ℝ ↦
      ((σ - 1 : ℝ) : ℂ) ^ w * LSeries (fun n ↦ ρ n) (σ : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 L_prod) := by
    have hmul_lim := hL_prod_lim.mul (tendsto_sub_one_cpow_mul_LSeries_divisorPow w)
    rw [mul_one] at hmul_lim
    refine hmul_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hs_re : 1 < (σ : ℂ).re := by simpa using (hσ : 1 < σ)
    have hinv : LSeries (ArithmeticFunction.divisorPow (-w) ·) (σ : ℂ) *
        LSeries (ArithmeticFunction.divisorPow w ·) (σ : ℂ) = 1 := by
      rw [ArithmeticFunction.LSeries_divisorPow_eq_riemannZetaPow (-w) hs_re,
        ArithmeticFunction.LSeries_divisorPow_eq_riemannZetaPow w hs_re,
        Complex.riemannZetaPow_neg,
        inv_mul_cancel₀ (Complex.riemannZetaPow_ne_zero w (σ : ℂ))]
    calc
      (LSeries (fun n ↦ ρ n) (σ : ℂ) * LSeries (ArithmeticFunction.divisorPow (-w) ·) (σ : ℂ)) *
          (((σ - 1 : ℝ) : ℂ) ^ w * LSeries (ArithmeticFunction.divisorPow w ·) (σ : ℂ))
          = (((σ - 1 : ℝ) : ℂ) ^ w * LSeries (fun n ↦ ρ n) (σ : ℂ)) *
              (LSeries (ArithmeticFunction.divisorPow (-w) ·) (σ : ℂ) *
                LSeries (ArithmeticFunction.divisorPow w ·) (σ : ℂ)) := by ring
      _ = ((σ - 1 : ℝ) : ℂ) ^ w * LSeries (fun n ↦ ρ n) (σ : ℂ) := by rw [hinv, mul_one]
  exact ⟨L_prod, hL_ne, hfrob_eq, hpart_lim, habel_lim⟩

/-- **Convergence of the Frobenian Euler product**: for any weak Frobenian multiplicative
function `ρ : ℕ → ℂ`, the ordered partial Euler products
`∏_{p ≤ N} (∑_{k ≥ 0} ρ(p^k) / p^k) (1 - p⁻¹)^{m(ρ)}` converge to a limit
`L_prod = Γ(m(ρ)) c_ρ` as `N → ∞`. -/
theorem tendsto_frobEulerConst_partialProd {ε : ℝ} {ρ : ℕ → ℂ}
    (hρ : IsWeakFrobenianMultiplicative ε ρ) :
    ∃ L_prod : ℂ,
      frobEulerConst ρ = (Complex.Gamma (frobenianMean ρ))⁻¹ * L_prod ∧
      Tendsto (fun N : ℕ ↦
        ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          (∑' k : ℕ, ρ (p ^ k) / (p : ℂ) ^ k) * (1 - (p : ℂ)⁻¹) ^ frobenianMean ρ)
        atTop (𝓝 L_prod) := by
  obtain ⟨L_prod, _, hfrob, hpart, _⟩ := eulerProduct_core hρ
  exact ⟨L_prod, hfrob, hpart⟩

/-- **Positivity of the Frobenian Euler-product constant**: if `ρ` is real-valued and
non-negative on all `ℕ` with `m(ρ) ≠ 0`, then `c_ρ` is real and strictly positive. -/
theorem frobEulerConst_pos {ε : ℝ} {ρ : ℕ → ℂ}
    (hρ : IsWeakFrobenianMultiplicative ε ρ)
    (hnonneg : ∀ n : ℕ, (ρ n).im = 0 ∧ 0 ≤ (ρ n).re)
    (hm_ne : frobenianMean ρ ≠ 0) :
    (frobEulerConst ρ).im = 0 ∧ 0 < (frobEulerConst ρ).re := by
  set w := frobenianMean ρ
  have hw_im : w.im = 0 := frobenianMean_im_eq_zero_of_cofinite_im_eq_zero hρ.isFrobenian
    (Filter.Eventually.of_forall fun p _ ↦ (hnonneg p).1)
  have hw_re_nn : 0 ≤ w.re := frobenianMean_re_nonneg_of_cofinite_nonneg hρ.isFrobenian
    (Filter.Eventually.of_forall fun p _ ↦ (hnonneg p).2)
  have hw_re_pos : 0 < w.re := by
    refine lt_of_le_of_ne hw_re_nn fun h0 ↦ hm_ne ?_
    exact Complex.ext h0.symm hw_im
  have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simp [hw_im])
  have hGamma_eq : (Complex.Gamma w)⁻¹ = (((Real.Gamma w.re)⁻¹ : ℝ) : ℂ) := by
    have hG : Complex.Gamma w = (Real.Gamma w.re : ℂ) := by
      rw [← Complex.Gamma_ofReal, ← hw_eq]
    rw [hG, Complex.ofReal_inv]
  have hGamma_pos : 0 < (Real.Gamma w.re)⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos hw_re_pos)
  have hloc_pos : ∀ p : ℕ, p.Prime →
      (frobLocalFactor ρ 1 p).im = 0 ∧ 0 < (frobLocalFactor ρ 1 p).re := by
    intro p hp
    have hsum_c : Summable (fun k : ℕ ↦ ρ (p ^ k) / (p : ℂ) ^ k) := by
      simpa only [Complex.ofReal_one, Complex.cpow_neg_one, inv_pow, div_eq_mul_inv] using
        summable_prime_pow_cpow hρ hp (by simp : (1 : ℝ) ≤ (1 : ℂ).re)
    let f_p : ℕ → ℝ := fun k ↦ (ρ (p ^ k)).re / (p : ℝ) ^ k
    have hterm_eq (k : ℕ) : ρ (p ^ k) / (p : ℂ) ^ k = (f_p k : ℂ) := by
      have hre : ρ (p ^ k) = ((ρ (p ^ k)).re : ℂ) :=
        Complex.ext rfl (by simp [(hnonneg (p ^ k)).1])
      rw [hre, ← Complex.ofReal_natCast p, ← Complex.ofReal_pow, ← Complex.ofReal_div]
    have hf_sum : Summable f_p := by
      simpa only [Complex.reCLM_apply, hterm_eq, Complex.ofReal_re] using
        Complex.reCLM.summable hsum_c
    have hS_eq : (∑' k : ℕ, ρ (p ^ k) / (p : ℂ) ^ k) = ((∑' k : ℕ, f_p k : ℝ) : ℂ) := by
      simp_rw [hterm_eq]; rw [← Complex.ofReal_tsum]
    have hS_ge : 1 ≤ ∑' k : ℕ, f_p k := by
      rw [hf_sum.tsum_eq_zero_add]
      have hf0 : f_p 0 = 1 := by simp [f_p, hρ.map_one]
      have hf_nn : ∀ k : ℕ, 0 ≤ f_p (k + 1) := fun k ↦
        div_nonneg (hnonneg (p ^ (k + 1))).2 (pow_nonneg (Nat.cast_nonneg p) _)
      rw [hf0]
      exact le_add_of_nonneg_right (tsum_nonneg hf_nn)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hbase_pos : 0 < 1 - (p : ℝ)⁻¹ := by
      have := inv_anti₀ (by norm_num) hp2
      linarith
    have hpow_eq : (1 - (p : ℂ)⁻¹) ^ w = (((1 - (p : ℝ)⁻¹) ^ w.re : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hbase_pos.le, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_inv, Complex.ofReal_natCast, ← hw_eq]
    have hpow_pos : 0 < (1 - (p : ℝ)⁻¹) ^ w.re := Real.rpow_pos_of_pos hbase_pos w.re
    rw [frobLocalFactor_one, hS_eq, hpow_eq, ← Complex.ofReal_mul]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact mul_pos (by linarith) hpow_pos⟩
  obtain ⟨L_prod, hL_ne_of, hfrob, hpart, _⟩ := eulerProduct_core hρ
  have hL_ne : L_prod ≠ 0 := hL_ne_of fun p hp h0 ↦ by
    have := (hloc_pos p hp).2
    rw [h0, Complex.zero_re] at this
    exact lt_irrefl 0 this
  have hP_real (N : ℕ) :
      (∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        (∑' k : ℕ, ρ (p ^ k) / (p : ℂ) ^ k) * (1 - (p : ℂ)⁻¹) ^ w).im = 0 ∧
      0 ≤ (∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        (∑' k : ℕ, ρ (p ^ k) / (p : ℂ) ^ k) * (1 - (p : ℂ)⁻¹) ^ w).re := by
    have hfac (p : ℕ) (hp : p ∈ (Finset.Icc 1 N).filter Nat.Prime) :
        ((∑' k : ℕ, ρ (p ^ k) / (p : ℂ) ^ k) * (1 - (p : ℂ)⁻¹) ^ w).im = 0 ∧
        0 ≤ ((∑' k : ℕ, ρ (p ^ k) / (p : ℂ) ^ k) * (1 - (p : ℂ)⁻¹) ^ w).re := by
      have hlp := hloc_pos p (Finset.mem_filter.mp hp).2
      rw [frobLocalFactor_one] at hlp
      exact ⟨hlp.1, hlp.2.le⟩
    have hprod_real : ∀ S : Finset ℕ,
        (∀ p ∈ S,
          ((∑' k : ℕ, ρ (p ^ k) / (p : ℂ) ^ k) * (1 - (p : ℂ)⁻¹) ^ w).im = 0 ∧
          0 ≤ ((∑' k : ℕ, ρ (p ^ k) / (p : ℂ) ^ k) * (1 - (p : ℂ)⁻¹) ^ w).re) →
        (∏ p ∈ S,
          (∑' k : ℕ, ρ (p ^ k) / (p : ℂ) ^ k) * (1 - (p : ℂ)⁻¹) ^ w).im = 0 ∧
        0 ≤ (∏ p ∈ S,
          (∑' k : ℕ, ρ (p ^ k) / (p : ℂ) ^ k) * (1 - (p : ℂ)⁻¹) ^ w).re := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp
      | @insert p s hps ih =>
          have hps' := hS p (Finset.mem_insert_self p s)
          have ih' := ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
          rw [Finset.prod_insert hps]
          refine ⟨by simp [Complex.mul_im, hps'.1, ih'.1], ?_⟩
          rw [Complex.mul_re, hps'.1, ih'.1, mul_zero, sub_zero]
          exact mul_nonneg hps'.2 ih'.2
    exact hprod_real _ hfac
  have hL_im : L_prod.im = 0 :=
    tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hpart)
      (tendsto_const_nhds.congr fun N ↦ (hP_real N).1.symm)
  have hL_nn : 0 ≤ L_prod.re :=
    ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hpart)
      (Eventually.of_forall fun N ↦ (hP_real N).2)
  have hL_pos : 0 < L_prod.re := by
    refine lt_of_le_of_ne hL_nn fun h0 ↦ hL_ne ?_
    exact Complex.ext h0.symm hL_im
  rw [hfrob, hGamma_eq, show L_prod = (L_prod.re : ℂ) from Complex.ext rfl (by simp [hL_im]),
    ← Complex.ofReal_mul]
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact mul_pos hGamma_pos hL_pos⟩

/-- **Abelian limit for weak Frobenian multiplicative functions**: for any weak Frobenian
multiplicative function `ρ : ℕ → ℂ`, as real `σ → 1⁺`,
`(σ - 1)^{m(ρ)} L(ρ, σ) → L_prod = Γ(m(ρ)) c_ρ` where `L_prod` is the convergent ordered
Euler product of `ρ` (valid even when `m(ρ) ∈ ℤ_{≤ 0}`). -/
theorem tendsto_sub_one_cpow_mul_LSeries_eq {ε : ℝ} {ρ : ℕ → ℂ}
    (hρ : IsWeakFrobenianMultiplicative ε ρ) :
    ∃ L_prod : ℂ,
      frobEulerConst ρ = (Complex.Gamma (frobenianMean ρ))⁻¹ * L_prod ∧
      Tendsto (fun N : ℕ ↦
        ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          (∑' k : ℕ, ρ (p ^ k) / (p : ℂ) ^ k) * (1 - (p : ℂ)⁻¹) ^ frobenianMean ρ)
        atTop (𝓝 L_prod) ∧
      Tendsto (fun σ : ℝ ↦
        ((σ - 1 : ℝ) : ℂ) ^ frobenianMean ρ * LSeries (fun n ↦ ρ n) (σ : ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (𝓝 L_prod) := by
  obtain ⟨L_prod, _, hfrob, hpart, habel⟩ := eulerProduct_core hρ
  exact ⟨L_prod, hfrob, hpart, habel⟩

end NumberTheory
