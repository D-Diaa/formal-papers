module

public import PaperLib.NumberTheory.Harmonic.EulerConstant
public import PaperLib.NumberTheory.Harmonic.WeierstrassProduct
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Generalized Gamma Functions and Gauss-Type Product Limit Formula

This module defines the generalized Euler–Mascheroni polynomial $Q_m(z)$, the rank-$m$ generalized
Gamma function $\tilde{\Gamma}_m(z) = \exp(Q_m(z)) / (z \tilde{f}_m(z))$, and its $n$-th Gauss-type
product approximant $G_{m,n}(z)$, proves the Gauss-type limit formula
$\lim_{n \to \infty} G_{m,n}(z) = \tilde{\Gamma}_m(z)$ away from the non-positive fractional-power
poles $\{-k^{1/m} \mid k \in \mathbb{N}\}$, and establishes the classical specializations
$\tilde{\Gamma}_1(z) = \Gamma(z)$, $\tilde{f}_1(z) = e^{-\gamma z} / \Gamma(1 + z)$, and the
conjugate-paired reciprocal Gamma product identity for $\prod_{k=1}^\infty (1 + k^{-q})$ at
integer exponents $q > 1$.

## Main declarations

- `Complex.genEulerPoly`, `Complex.genGamma`, `Complex.genGammaSeq`: generalized Euler–Mascheroni
  polynomial $Q_m(z)$, rank-$m$ generalized Gamma function $\tilde{\Gamma}_m(z)$, and Gauss-type
  product approximant $G_{m,n}(z)$
- `Complex.prod_weierstrassElemFactor_inv_eq`, `Complex.tendsto_genGammaSeq`: finite-$n$ algebraic
  factorization and Gauss-type limit formula $\lim_{n \to \infty} G_{m,n}(z) = \tilde{\Gamma}_m(z)$
- `Complex.genGamma_one_eq_Gamma`, `Complex.finiteRankWeierstrass_one_eq`: classical Gamma and
  reciprocal Gamma specializations at $m = 1$
- `Complex.weierstrassPowerProduct_nat_eq_prod_inv_Gamma`,
  `Complex.weierstrassPowerProduct_nat_eq_prod_norm_Gamma_sq_inv`,
  `Complex.weierstrassPowerProduct_nat_eq_ofReal_prod_norm_Gamma_sq_inv`: closed-form Gamma
  evaluations of $F_q(1) = \prod_{k=1}^\infty (1 + k^{-q})$ for integers $q > 1$
-/

namespace Complex

/-! ### Generalized Euler Polynomial, Generalized Gamma Function, and Gauss Limit Formula -/

section GeneralizedGammaGaussFormula

open Finset Filter Harmonic
open scoped Topology

/-- The generalized Euler–Mascheroni polynomial of degree $m \in \mathbb{N}$:
$Q_m(z) = \sum_{p=1}^m \frac{(-z)^p}{p}\,\gamma_{p/m}.$ -/
@[expose] public noncomputable def genEulerPoly (m : ℕ) (z : ℂ) : ℂ :=
  ∑ p ∈ Icc 1 m, (-z) ^ p / (p : ℂ) * (Real.genEulerConstant ((p : ℝ) / (m : ℝ)) : ℂ)

/-- The rank-$m$ generalized Gamma function associated with the negative fractional-power nodes
$-k^{1/m}$:
$\tilde{\Gamma}_m(z) = \frac{\exp(Q_m(z))}{z\,\tilde{f}_m(z)}.$ -/
@[expose] public noncomputable def genGamma (m : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (genEulerPoly m z) / (z * finiteRankWeierstrass m z)

/-- The $n$-th Gauss-type product approximant to $\tilde{\Gamma}_m(z)$:
$G_{m,n}(z) = \frac{(n!)^{1/m}}{\prod_{k=0}^n (z + k^{1/m})}\, n^{-(-z)^m / m}\,
  \exp\left(-m \sum_{p=1}^{m-1} \frac{(-z)^p (n^{(m-p)/m} - 1)}{p (m - p)}\right).$ -/
@[expose] public noncomputable def genGammaSeq (m : ℕ) (z : ℂ) (n : ℕ) : ℂ :=
  ((((n.factorial : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) /
      ∏ k ∈ range (n + 1), (z + (((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ))) *
    (n : ℂ) ^ (-((-z) ^ m / (m : ℂ))) *
    Complex.exp (-(m : ℂ) * ∑ p ∈ Icc 1 (m - 1),
      ((-z) ^ p * ((((n : ℝ) ^ (((m - p : ℕ) : ℝ) / (m : ℝ)) - 1 : ℝ)) : ℂ)) /
        ((p : ℂ) * ((m - p : ℕ) : ℂ)))

/-- Definitional expansion of `Complex.genEulerPoly`. -/
public lemma genEulerPoly_def (m : ℕ) (z : ℂ) :
    genEulerPoly m z =
      ∑ p ∈ Icc 1 m, (-z) ^ p / (p : ℂ) * (Real.genEulerConstant ((p : ℝ) / (m : ℝ)) : ℂ) := rfl

/-- Definitional expansion of `Complex.genGamma`. -/
public lemma genGamma_def (m : ℕ) (z : ℂ) :
    genGamma m z = Complex.exp (genEulerPoly m z) / (z * finiteRankWeierstrass m z) := rfl

/-- Definitional expansion of `Complex.genGammaSeq`. -/
public lemma genGammaSeq_def (m : ℕ) (z : ℂ) (n : ℕ) :
    genGammaSeq m z n =
      ((((n.factorial : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) /
          ∏ k ∈ range (n + 1), (z + (((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ))) *
        (n : ℂ) ^ (-((-z) ^ m / (m : ℂ))) *
        Complex.exp (-(m : ℂ) * ∑ p ∈ Icc 1 (m - 1),
          ((-z) ^ p * ((((n : ℝ) ^ (((m - p : ℕ) : ℝ) / (m : ℝ)) - 1 : ℝ)) : ℂ)) /
            ((p : ℂ) * ((m - p : ℕ) : ℂ))) := rfl

/-- At degree $m = 0$, the generalized Euler–Mascheroni polynomial $Q_0(z)$ vanishes. -/
@[simp, grind =]
public lemma genEulerPoly_zero_left (z : ℂ) : genEulerPoly 0 z = 0 := by
  simp [genEulerPoly_def]

/-- At $z = 0$, the generalized Euler–Mascheroni polynomial $Q_m(0)$ vanishes for every $m$. -/
@[simp, grind =]
public lemma genEulerPoly_zero_right (m : ℕ) : genEulerPoly m 0 = 0 := by
  rw [genEulerPoly_def]
  refine sum_eq_zero fun p hp ↦ ?_
  have hp0 : p ≠ 0 := by rw [mem_Icc] at hp; omega
  simp [zero_pow hp0]

/-- At $m = 1$, the generalized Euler–Mascheroni polynomial evaluates to $Q_1(z) = -\gamma z$. -/
@[simp, grind =]
public lemma genEulerPoly_one (z : ℂ) :
    genEulerPoly 1 z = -(Real.eulerMascheroniConstant : ℂ) * z := by
  rw [genEulerPoly_def, Icc_self, sum_singleton]
  simp only [pow_one, Nat.cast_one, div_one, Real.genEulerConstant_one]
  ring

private lemma prod_range_add_rpow_eq_Icc (m n : ℕ) (z : ℂ) :
    ∏ j ∈ range n, (z + ((((j + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ)) =
      ∏ k ∈ Icc 1 n, (z + (((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, prod_Icc_succ_top (Nat.succ_pos n), ih]

private lemma prod_rpow_inv_Icc_eq_factorial_rpow (m n : ℕ) :
    ∏ k ∈ Icc 1 n, (((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) =
      (((n.factorial : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_Icc_succ_top (Nat.succ_pos n), ih, Nat.factorial_succ, Nat.cast_mul, mul_comm,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Complex.ofReal_mul]

/-- Sum of reciprocal fractional powers $\sum_{k=1}^n (k^{p/m})^{-1} = H_{n,p/m}$
in $\mathbb{C}$. -/
public lemma sum_inv_rpow_Icc_eq_genHarmonic (m n p : ℕ) :
    ∑ k ∈ Icc 1 n, ((((k : ℝ) ^ ((p : ℝ) / (m : ℝ)) : ℝ) : ℂ))⁻¹ =
      (genHarmonic n ((p : ℝ) / (m : ℝ)) : ℂ) := by
  rw [genHarmonic_def, Complex.ofReal_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Real.rpow_neg (Nat.cast_nonneg k), Complex.ofReal_inv]

/-- Exact finite-$n$ algebraic factorization relating $(z \prod_{k=1}^n W_{m,k}(z))^{-1}$ to the
Gauss-type approximant $G_{m,n}(z)$ and the discrepancy sum
$\sum_{p=1}^m \frac{(-z)^p}{p} E_{p/m}(n)$ when $m \ge 1$, $n \ge 1$, $z \ne 0$, and
$z \ne -k^{1/m}$ for $1 \le k \le n$. -/
public lemma prod_weierstrassElemFactor_inv_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {z : ℂ}
    (hz0 : z ≠ 0)
    (hz : ∀ k ∈ Icc 1 n, z ≠ -(((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ)) :
    (z * ∏ k ∈ Icc 1 n, weierstrassElemFactor m k z)⁻¹ =
      Complex.exp
        (-∑ p ∈ Icc 1 m, (-z) ^ p / (p : ℂ) * (Real.genEulerSeq ((p : ℝ) / (m : ℝ)) n : ℂ)) *
        genGammaSeq m z n := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_cne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod_lin : z * ∏ k ∈ Icc 1 n, (1 + z / (((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ)) =
      (∏ k ∈ range (n + 1), (z + (((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ))) /
        (((n.factorial : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) := by
    rw [prod_range_succ', Nat.cast_zero, Real.zero_rpow (one_div_ne_zero hm_ne),
      Complex.ofReal_zero, add_zero, mul_comm _ z, ← prod_rpow_inv_Icc_eq_factorial_rpow m n,
      prod_range_add_rpow_eq_Icc m n z,
      mul_div_assoc]
    congr 1
    rw [← prod_div_distrib]
    refine prod_congr rfl fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (mem_Icc.mp hk).1
    have hr_ne : (((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hk_pos _).ne'
    field_simp [hr_ne]; ring
  have hprod_ne : ∏ k ∈ range (n + 1), (z + (((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ)) ≠ 0 := by
    rw [prod_range_succ', Nat.cast_zero, Real.zero_rpow (one_div_ne_zero hm_ne),
      Complex.ofReal_zero, add_zero,
      prod_range_add_rpow_eq_Icc m n z]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k hk hzk ↦ ?_) hz0
    exact hz k hk (eq_neg_of_add_eq_zero_left hzk)
  have hfac_ne : (((n.factorial : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr n.factorial_pos) _).ne'
  have hprod_elem : ∏ k ∈ Icc 1 n, weierstrassElemFactor m k z =
      (∏ k ∈ Icc 1 n, (1 + z / (((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ))) *
        Complex.exp (∑ p ∈ Icc 1 m,
          (-z) ^ p / (p : ℂ) * (genHarmonic n ((p : ℝ) / (m : ℝ)) : ℂ)) := by
    simp_rw [weierstrassElemFactor_def]
    rw [prod_mul_distrib, ← Complex.exp_sum, Finset.sum_comm]
    congr 2
    refine sum_congr rfl fun p _ ↦ ?_
    rw [← sum_inv_rpow_Icc_eq_genHarmonic, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hsplit_sum : ∑ p ∈ Icc 1 m, (-z) ^ p / (p : ℂ) * (genHarmonic n ((p : ℝ) / (m : ℝ)) : ℂ) =
      (∑ p ∈ Icc 1 m, (-z) ^ p / (p : ℂ) * (Real.genEulerSeq ((p : ℝ) / (m : ℝ)) n : ℂ)) +
        ((-z) ^ m / (m : ℂ) * Complex.log (n : ℂ) +
          (m : ℂ) * ∑ p ∈ Icc 1 (m - 1),
            ((-z) ^ p * ((((n : ℝ) ^ (((m - p : ℕ) : ℝ) / (m : ℝ)) - 1 : ℝ)) : ℂ)) /
              ((p : ℂ) * ((m - p : ℕ) : ℂ))) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hm1_ne : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hm1_cne : ((m' + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')
    rw [Nat.add_sub_cancel, sum_Icc_succ_top (Nat.succ_pos m'), sum_Icc_succ_top (Nat.succ_pos m')]
    have hlast : (((m' + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ)) = 1 := div_self hm1_ne
    have hE_last : (genHarmonic n 1 : ℂ) =
        (Real.genEulerSeq 1 n : ℂ) + Complex.log (n : ℂ) := by
      rw [genHarmonic_one, Real.genEulerSeq_one_left hn, Complex.ofReal_sub,
        Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast, sub_add_cancel]
    have hsum_init : ∑ p ∈ Icc 1 m',
        (-z) ^ p / (p : ℂ) * (genHarmonic n ((p : ℝ) / ((m' + 1 : ℕ) : ℝ)) : ℂ) =
        (∑ p ∈ Icc 1 m',
          (-z) ^ p / (p : ℂ) * (Real.genEulerSeq ((p : ℝ) / ((m' + 1 : ℕ) : ℝ)) n : ℂ)) +
          ((m' + 1 : ℕ) : ℂ) * ∑ p ∈ Icc 1 m',
            ((-z) ^ p *
              ((((n : ℝ) ^ ((((m' + 1 - p : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))) - 1 : ℝ)) : ℂ)) /
              ((p : ℂ) * ((m' + 1 - p : ℕ) : ℂ)) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p hp ↦ ?_
      have hp_lt : p < m' + 1 := by rw [mem_Icc] at hp; omega
      have hα_ne : ((p : ℝ) / ((m' + 1 : ℕ) : ℝ)) ≠ 1 := by
        rw [ne_eq, div_eq_one_iff_eq hm1_ne]; exact_mod_cast hp_lt.ne
      have h1sub : 1 - (p : ℝ) / ((m' + 1 : ℕ) : ℝ) =
          ((m' + 1 - p : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hp_lt.le, sub_div, div_self hm1_ne]
      have hmp_ne : ((m' + 1 - p : ℕ) : ℂ) ≠ 0 := mod_cast (show m' + 1 - p ≠ 0 by omega)
      have hp_cne : (p : ℂ) ≠ 0 := mod_cast (show p ≠ 0 by rw [mem_Icc] at hp; omega)
      rw [Real.genEulerSeq_of_ne_one hα_ne hn, h1sub, Complex.ofReal_sub, Complex.ofReal_div,
        Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
      generalize (((n : ℝ) ^ (((m' + 1 - p : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ)) - 1 : ℝ) : ℂ) = A
      generalize (genHarmonic n ((p : ℝ) / ((m' + 1 : ℕ) : ℝ)) : ℂ) = H
      field_simp [hm1_cne, hmp_ne, hp_cne]; ring
    rw [hlast, hE_last, hsum_init]; ring
  have hcpow : (n : ℂ) ^ (-((-z) ^ m / (m : ℂ))) =
      Complex.exp (-((-z) ^ m / (m : ℂ) * Complex.log (n : ℂ))) := by
    rw [Complex.cpow_def_of_ne_zero hn_cne]; congr 1; ring
  refine inv_eq_of_mul_eq_one_right ?_
  rw [hprod_elem, ← mul_assoc z, hprod_lin, genGammaSeq_def, hcpow, hsplit_sum]
  set P : ℂ := ∏ k ∈ range (n + 1), (z + (((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ))
  set F : ℂ := (((n.factorial : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ)
  set S₁ : ℂ := ∑ p ∈ Icc 1 m, (-z) ^ p / (p : ℂ) * (Real.genEulerSeq ((p : ℝ) / (m : ℝ)) n : ℂ)
  set S₂ : ℂ := (-z) ^ m / (m : ℂ) * Complex.log (n : ℂ)
  set S₃ : ℂ := ∑ p ∈ Icc 1 (m - 1),
    ((-z) ^ p * ((((n : ℝ) ^ (((m - p : ℕ) : ℝ) / (m : ℝ)) - 1 : ℝ)) : ℂ)) /
      ((p : ℂ) * ((m - p : ℕ) : ℂ))
  have hexp_cancel : Complex.exp (S₁ + (S₂ + (m : ℂ) * S₃)) * Complex.exp (-S₁) *
      Complex.exp (-S₂) * Complex.exp (-(m : ℂ) * S₃) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    convert Complex.exp_zero using 2; ring
  calc P / F * Complex.exp (S₁ + (S₂ + (m : ℂ) * S₃)) *
        (Complex.exp (-S₁) * (F / P * Complex.exp (-S₂) * Complex.exp (-(m : ℂ) * S₃)))
      = (P / F * (F / P)) * (Complex.exp (S₁ + (S₂ + (m : ℂ) * S₃)) * Complex.exp (-S₁) *
          Complex.exp (-S₂) * Complex.exp (-(m : ℂ) * S₃)) := by ring
    _ = 1 := by rw [hexp_cancel, mul_one]; field_simp [hprod_ne, hfac_ne]

/-- Gauss-type product limit formula for the generalized Gamma function $\tilde{\Gamma}_m(z)$:
for every $m \ge 1$ and every $z \in \mathbb{C} \setminus \{-k^{1/m} \mid k \in \mathbb{N}\}$,
$\lim_{n \to \infty} G_{m,n}(z) = \tilde{\Gamma}_m(z).$ -/
public theorem tendsto_genGammaSeq {m : ℕ} (hm : 0 < m) {z : ℂ}
    (hz : ∀ k : ℕ, z ≠ -(((k : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ)) :
    Tendsto (genGammaSeq m z) atTop (𝓝 (genGamma m z)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hz0 : z ≠ 0 := by
    have h0 := hz 0
    rwa [Nat.cast_zero, Real.zero_rpow (one_div_ne_zero hm_ne), Complex.ofReal_zero, neg_zero]
      at h0
  have hf_ne : finiteRankWeierstrass m z ≠ 0 := by
    intro hf0
    obtain ⟨k, _, hk_eq⟩ := (finiteRankWeierstrass_eq_zero_iff hm z).mp hf0
    exact hz k hk_eq
  have hprod_inv : Tendsto
      (fun n : ℕ ↦ (z * ∏ k ∈ Icc 1 n, weierstrassElemFactor m k z)⁻¹) atTop
      (𝓝 (z * finiteRankWeierstrass m z)⁻¹) :=
    (tendsto_const_nhds.mul (tendsto_prod_weierstrassElemFactor hm z)).inv₀ (mul_ne_zero hz0 hf_ne)
  have hexp : Tendsto
      (fun n : ℕ ↦ Complex.exp
        (∑ p ∈ Icc 1 m, (-z) ^ p / (p : ℂ) * (Real.genEulerSeq ((p : ℝ) / (m : ℝ)) n : ℂ)))
      atTop (𝓝 (Complex.exp (genEulerPoly m z))) := by
    refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
    rw [genEulerPoly_def]
    refine tendsto_finsetSum (Icc 1 m) fun p hp ↦ ?_
    have hα_pos : 0 < (p : ℝ) / (m : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by rw [mem_Icc] at hp; omega)) (Nat.cast_pos.mpr hm)
    exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_genEulerSeq hα_pos))
  have hmul := hexp.mul hprod_inv
  have hlim_eq : Complex.exp (genEulerPoly m z) * (z * finiteRankWeierstrass m z)⁻¹ =
      genGamma m z := by
    rw [genGamma_def, div_eq_mul_inv]
  rw [hlim_eq] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [prod_weierstrassElemFactor_inv_eq hm hn hz0 (fun k _ ↦ hz k), ← mul_assoc,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

end GeneralizedGammaGaussFormula

/-! ### Classical Gamma Specialization and Integer-Exponent Dirichlet Products -/

section ClassicalGammaSpecialization

open Finset Filter
open scoped Topology

/-- At $m = 1$, $z \in \mathbb{C}$, and $n \in \mathbb{N}$, the $n$-th Gauss approximant
$G_{1,n}(z)$ agrees with the classical Euler–Gauss sequence `Complex.GammaSeq` at $(z, n)$. -/
public lemma genGammaSeq_one_eq_GammaSeq (z : ℂ) (n : ℕ) :
    genGammaSeq 1 z n = GammaSeq z n := by
  rw [genGammaSeq_def, GammaSeq]
  have hIcc : (Icc 1 (1 - 1) : Finset ℕ) = ∅ := by decide
  rw [hIcc, sum_empty, mul_zero, Complex.exp_zero, mul_one]
  simp only [Nat.cast_one, div_one, pow_one, neg_neg, Real.rpow_one, Complex.ofReal_natCast]
  rw [div_mul_eq_mul_div, mul_comm]

/-- Specialization of $\tilde{\Gamma}_m(z)$ to $m = 1$: for every
$z \in \mathbb{C} \setminus \{-(k : \mathbb{C}) \mid k \in \mathbb{N}\}$,
$\tilde{\Gamma}_1(z) = \Gamma(z)$. -/
public theorem genGamma_one_eq_Gamma {z : ℂ} (hz : ∀ k : ℕ, z ≠ -(k : ℂ)) :
    genGamma 1 z = Gamma z := by
  have hz' : ∀ k : ℕ, z ≠ -(((k : ℝ) ^ (1 / ((1 : ℕ) : ℝ)) : ℝ) : ℂ) := fun k ↦ by
    simpa only [Nat.cast_one, div_one, Real.rpow_one, Complex.ofReal_natCast] using hz k
  have ht1 := tendsto_genGammaSeq zero_lt_one hz'
  have ht2 : Tendsto (genGammaSeq 1 z) atTop (𝓝 (Gamma z)) :=
    (GammaSeq_tendsto_Gamma z).congr fun n ↦ (genGammaSeq_one_eq_GammaSeq z n).symm
  exact tendsto_nhds_unique ht1 ht2

/-- Weierstrass product formula for the reciprocal Gamma function at $m = 1$: for every
$z \in \mathbb{C} \setminus \{-(k : \mathbb{C}) \mid k \in \mathbb{N},\; 1 \le k\}$,
$\tilde{f}_1(z) = \frac{\exp(-\gamma z)}{\Gamma(1 + z)}.$ -/
public theorem finiteRankWeierstrass_one_eq {z : ℂ} (hz : ∀ k : ℕ, 1 ≤ k → z ≠ -(k : ℂ)) :
    finiteRankWeierstrass 1 z =
      Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * z) / Gamma (1 + z) := by
  by_cases hz0 : z = 0
  · subst hz0
    simp [Gamma_one]
  · have hz_all : ∀ k : ℕ, z ≠ -(k : ℂ) := fun k ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa using hz0
      · exact hz k (Nat.pos_of_ne_zero hk0)
    have hG := genGamma_one_eq_Gamma hz_all
    rw [genGamma_def, genEulerPoly_one] at hG
    have hf_ne : finiteRankWeierstrass 1 z ≠ 0 := by
      intro hf0
      obtain ⟨k, hk, hk_eq⟩ := (finiteRankWeierstrass_eq_zero_iff zero_lt_one z).mp hf0
      simp only [Nat.cast_one, div_one, Real.rpow_one, Complex.ofReal_natCast] at hk_eq
      exact hz k hk hk_eq
    have hGamma_succ : Gamma (1 + z) = z * Gamma z := by
      rw [add_comm 1 z, Gamma_add_one z hz0]
    rw [hGamma_succ, ← hG]
    have hexp_ne : Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * z) ≠ 0 :=
      Complex.exp_ne_zero _
    field_simp [hz0, hf_ne, hexp_ne]

/-- Specialization of the rational-exponent Dirichlet product formula to integer exponents $q > 1$:
$F_q(1) = \prod_{l=1}^q (\Gamma(1 - \alpha_l(q)))^{-1}.$ -/
public theorem weierstrassPowerProduct_nat_eq_prod_inv_Gamma {q : ℕ} (hq : 1 < q) :
    weierstrassPowerProduct (q : ℝ) 1 =
      ∏ l ∈ Icc 1 q, (Gamma (1 - negOneRoot q l))⁻¹ := by
  have hprod := weierstrassPowerProduct_one_eq_prod_finiteRankWeierstrass zero_lt_one hq
  rw [Nat.cast_one, div_one] at hprod
  rw [hprod]
  have hfac : ∀ l ∈ Icc 1 q,
      finiteRankWeierstrass 1 (-negOneRoot q l) =
        Complex.exp ((Real.eulerMascheroniConstant : ℂ) * negOneRoot q l) *
          (Gamma (1 - negOneRoot q l))⁻¹ := by
    intro l _
    have hne : ∀ k : ℕ, 1 ≤ k → -negOneRoot q l ≠ -(k : ℂ) := by
      intro k _ heq
      have hroot : negOneRoot q l = (k : ℂ) := neg_inj.mp heq
      have hpow := negOneRoot_pow_eq_neg_one (by omega : 0 < q) l
      rw [hroot, ← Complex.ofReal_natCast, ← Complex.ofReal_pow] at hpow
      have hre := congr_arg Complex.re hpow
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre
      have hnonneg : (0 : ℝ) ≤ (k : ℝ) ^ q := by positivity
      linarith
    rw [finiteRankWeierstrass_one_eq hne, sub_eq_add_neg 1 (negOneRoot q l), div_eq_mul_inv]
    congr 2; ring
  have hsum1 : ∑ l ∈ Icc 1 q, negOneRoot q l = 0 := by
    simpa only [pow_one] using sum_negOneRoot_pow_eq_zero le_rfl hq
  rw [prod_congr rfl hfac, prod_mul_distrib, ← Complex.exp_sum, ← mul_sum, hsum1, mul_zero,
    Complex.exp_zero, one_mul]

private lemma prod_Icc_pair_even {M : Type*} [CommMonoid M] (m : ℕ) (g : ℕ → M) :
    ∏ l ∈ Icc 1 (2 * m), g l = ∏ l ∈ Icc 1 m, (g l * g (2 * m + 1 - l)) := by
  have hdisj : Disjoint (Icc 1 m) (Icc (m + 1) (2 * m)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by rw [mem_Icc] at hx1 hx2; omega
  have hunion : Icc 1 (2 * m) = Icc 1 m ∪ Icc (m + 1) (2 * m) := by
    ext x; simp only [mem_Icc, mem_union]; omega
  rw [hunion, prod_union hdisj, prod_mul_distrib]
  congr 1; symm
  refine prod_bij (fun l _ ↦ 2 * m + 1 - l) ?_ ?_ ?_ ?_
  · intro l hl; rw [mem_Icc] at hl ⊢; omega
  · intro a ha b hb hab; rw [mem_Icc] at ha hb; omega
  · intro b hb; rw [mem_Icc] at hb
    exact ⟨2 * m + 1 - b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

private lemma prod_Icc_pair_odd {M : Type*} [CommMonoid M] (m : ℕ) (g : ℕ → M) :
    ∏ l ∈ Icc 1 (2 * m + 1), g l =
      (∏ l ∈ Icc 1 m, (g l * g (2 * m + 2 - l))) * g (m + 1) := by
  have hdisj1 : Disjoint (Icc 1 m) {m + 1} := by simp [mem_Icc]
  have hdisj2 : Disjoint (Icc 1 (m + 1)) (Icc (m + 2) (2 * m + 1)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by rw [mem_Icc] at hx1 hx2; omega
  have hu1 : Icc 1 (m + 1) = Icc 1 m ∪ {m + 1} := by
    ext x; simp only [mem_Icc, mem_union, mem_singleton]; omega
  have hu2 : Icc 1 (2 * m + 1) = Icc 1 (m + 1) ∪ Icc (m + 2) (2 * m + 1) := by
    ext x; simp only [mem_Icc, mem_union]; omega
  rw [hu2, prod_union hdisj2, hu1, prod_union hdisj1, prod_singleton, mul_right_comm,
    prod_mul_distrib]
  congr 2; symm
  refine prod_bij (fun l _ ↦ 2 * m + 2 - l) ?_ ?_ ?_ ?_
  · intro l hl; rw [mem_Icc] at hl ⊢; omega
  · intro a ha b hb hab; rw [mem_Icc] at ha hb; omega
  · intro b hb; rw [mem_Icc] at hb
    exact ⟨2 * m + 2 - b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

/-- Conjugate-paired norm-squared Gamma product formula for integer exponents $q > 1$:
$F_q(1) = \prod_{l=1}^{\lfloor q / 2 \rfloor}
  \bigl(\lVert \Gamma(1 - \alpha_l(q)) \rVert^2\bigr)^{-1}.$ -/
public theorem weierstrassPowerProduct_nat_eq_prod_norm_Gamma_sq_inv {q : ℕ} (hq : 1 < q) :
    weierstrassPowerProduct (q : ℝ) 1 =
      ∏ l ∈ Icc 1 (q / 2), (((‖Gamma (1 - negOneRoot q l)‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
  rw [weierstrassPowerProduct_nat_eq_prod_inv_Gamma hq]
  have hpair : ∀ l : ℕ, 1 ≤ l → l ≤ q →
      (Gamma (1 - negOneRoot q l))⁻¹ * (Gamma (1 - negOneRoot q (q + 1 - l)))⁻¹ =
        (((‖Gamma (1 - negOneRoot q l)‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
    intro l hl1 hlq
    rw [← mul_inv, ← conj_negOneRoot hl1 hlq]
    have hsub : (1 : ℂ) - starRingEnd ℂ (negOneRoot q l) =
        starRingEnd ℂ (1 - negOneRoot q l) := by simp
    rw [hsub, Gamma_conj, mul_conj, normSq_eq_norm_sq]
  rcases Nat.even_or_odd' q with ⟨m, rfl | rfl⟩
  · have hdiv : 2 * m / 2 = m := Nat.mul_div_right m two_pos
    rw [hdiv, prod_Icc_pair_even]
    refine prod_congr rfl fun l hl ↦ ?_
    rw [mem_Icc] at hl
    exact hpair l hl.1 (by omega)
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    have hgamma2 : Gamma (1 - negOneRoot (2 * m + 1) (m + 1)) = 1 := by
      rw [negOneRoot_mid_odd, sub_neg_eq_add, Gamma_add_one 1 one_ne_zero, one_mul, Gamma_one]
    rw [hdiv, prod_Icc_pair_odd, hgamma2, inv_one, mul_one]
    refine prod_congr rfl fun l hl ↦ ?_
    rw [mem_Icc] at hl
    simpa only [show 2 * m + 1 + 1 = 2 * m + 2 by omega] using hpair l hl.1 (by omega)

/-- Real-cast form of the conjugate-paired norm-squared Gamma product formula for integer
exponents $q > 1$:
$F_q(1) = \prod_{l=1}^{\lfloor q / 2 \rfloor}
  \lVert \Gamma(1 - \alpha_l(q)) \rVert^{-2}.$ -/
public theorem weierstrassPowerProduct_nat_eq_ofReal_prod_norm_Gamma_sq_inv {q : ℕ} (hq : 1 < q) :
    weierstrassPowerProduct (q : ℝ) 1 =
      (((∏ l ∈ Icc 1 (q / 2), (‖Gamma (1 - negOneRoot q l)‖ ^ 2)⁻¹ : ℝ)) : ℂ) := by
  rw [weierstrassPowerProduct_nat_eq_prod_norm_Gamma_sq_inv hq, Complex.ofReal_prod]
  exact prod_congr rfl fun _ _ ↦ (Complex.ofReal_inv _).symm

end ClassicalGammaSpecialization

end Complex
