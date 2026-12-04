module

public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Gauss Multiplication Formula and Centered Symmetric Gamma Product Ratios

This module establishes Gauss's multiplication formula for the real and complex Euler Gamma
functions together with its centered symmetric product ratio identity in terms of
`PaperLib.Complex.sinc` and `Real.sinc`:

1. **Cyclotomic sine product**: for every positive integer $q \ge 1$,
   $$\prod_{k=1}^{q-1} \sin\!\left(\frac{\pi k}{q}\right) = \frac{q}{2^{q-1}},$$
   proved by factoring $X^q - 1$ over the complex $q$-th roots of unity, cancelling $X - 1$
   against the geometric sum, evaluating at $X = 1$, and taking norms.
2. **Euler rational Gamma product**: for every positive integer $q \ge 1$,
   $$\prod_{k=1}^{q} \Gamma\!\left(\frac{k}{q}\right)
     = (2\pi)^{(q - 1)/2}\, q^{-1/2}$$
   on both $\mathbb{R}$ and $\mathbb{C}$, proved by pairing $k$ with $q - k$ via Euler's
   reflection formula and the cyclotomic sine product.
3. **Gauss multiplication formula**: for every positive integer $q \ge 1$ and every
   $s \in \mathbb{C}$ (and $s \in \mathbb{R}$),
   $$\prod_{j=0}^{q-1} \Gamma\!\left(s + \frac{j}{q}\right)
     = (2\pi)^{(q - 1)/2}\, q^{1/2 - q s}\, \Gamma(q s),$$
   proved via Euler's limit formula `Complex.GammaSeq_tendsto_Gamma` by factoring the $q$-fold
   product of `GammaSeq` terms into an $s$-independent normalization constant $C(q, n)$,
   determining $\lim_{n \to \infty} C(q, n)$ at $s = 1 / q$, and taking $n \to \infty$ for general
   $s$ (with nonpositive integer pole values matched separately).
4. **Centered symmetric Gamma product ratio**: for every positive integer $q \ge 1$ and every
   $z \in \mathbb{C}$ (and $x \in \mathbb{R}$),
   $$\prod_{k=1}^{q} \frac{\Gamma(k / q)^2}{\Gamma((k - z) / q)\,\Gamma((k + z) / q)}
     = \mathrm{sinc}(\pi z),$$
   together with the pole-nonvanishing criterion away from $\mathbb{Z} \setminus \{0\}$ and
   concrete non-vacuity and sharpness witnesses at $q = 3$, $q = 0$, and $z = 1$.

## Main declarations

* `Real.prod_Ico_sin_pi_div`: cyclotomic sine product $\prod_{k=1}^{q-1} \sin(\pi k / q) =
  q / 2^{q-1}$ for $q \ge 1$.
* `Real.prod_Icc_Gamma_div`, `Complex.prod_Icc_Gamma_div`: Euler's rational Gamma product over
  $1 \le k \le q$ on $\mathbb{R}$ and $\mathbb{C}$.
* `Complex.prod_range_Gamma_add_div`, `Real.prod_range_Gamma_add_div`: Gauss's multiplication
  formula for $\prod_{j=0}^{q-1} \Gamma(s + j / q)$ on $\mathbb{C}$ and $\mathbb{R}$.
* `Complex.Gamma_sub_div_ne_zero_of_not_int`: nonvanishing of $\Gamma((k - z)/q)$ and
  $\Gamma((k + z)/q)$ for $1 \le k \le q$ and $z \notin \mathbb{Z} \setminus \{0\}$.
* `Complex.prod_Icc_Gamma_sub_mul_Gamma_add`,
  `Complex.prod_Icc_Gamma_sub_mul_Gamma_add_of_ne_zero`,
  `Real.prod_Icc_Gamma_sub_mul_Gamma_add`: centered symmetric Gamma product ratio equals
  $\mathrm{sinc}(\pi z)$ everywhere (and $\sin(\pi z)/(\pi z)$ for $z \ne 0$).
* `Real.Gamma_one_third_mul_Gamma_two_thirds`, `Real.prod_Ico_sin_pi_div_three`,
  `Real.prod_Ico_sin_pi_div_zero_ne`, `Complex.Gamma_sub_div_eq_zero_at_one`,
  `Complex.prod_Icc_Gamma_sub_mul_Gamma_add_at_one`,
  `Complex.prod_Icc_Gamma_sub_mul_Gamma_add_zero_ne_sinc`: non-vacuity and sharpness witnesses.
-/

@[expose] public section

open Filter Topology

namespace Real

/-! ### Cyclotomic Sine Product and Euler Rational Gamma Product -/

private lemma norm_one_sub_exp_two_mul_I {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < π) :
    ‖1 - Complex.exp (2 * (θ : ℂ) * Complex.I)‖ = 2 * sin θ := by
  have hexp : 1 - Complex.exp (2 * (θ : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) * (-2 * Complex.I * Complex.sin θ) := by
    rw [Complex.sin]
    have h1 : -2 * Complex.I *
        ((Complex.exp (-↑θ * Complex.I) - Complex.exp (↑θ * Complex.I)) *
          Complex.I / 2) =
        Complex.exp (-↑θ * Complex.I) - Complex.exp (↑θ * Complex.I) := by
      calc -2 * Complex.I *
            ((Complex.exp (-↑θ * Complex.I) - Complex.exp (↑θ * Complex.I)) *
              Complex.I / 2)
          = -(Complex.I * Complex.I) *
            (Complex.exp (-↑θ * Complex.I) - Complex.exp (↑θ * Complex.I)) := by ring
        _ = Complex.exp (-↑θ * Complex.I) - Complex.exp (↑θ * Complex.I) := by
            rw [Complex.I_mul_I]; ring
    rw [h1, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    ring_nf
    rw [Complex.exp_zero]
    ring
  rw [hexp, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    ← Complex.ofReal_sin, Complex.norm_real, norm_eq_abs,
    abs_of_pos (sin_pos_of_pos_of_lt_pi hθ0 hθπ)]
  norm_num

/-- Cyclotomic sine product formula: for every positive integer `q`,
`∏ k ∈ Finset.Ico 1 q, Real.sin (Real.pi * k / q) = q / 2 ^ (q - 1)`. -/
theorem prod_Ico_sin_pi_div {q : ℕ} (hq : 0 < q) :
    ∏ k ∈ Finset.Ico 1 q, sin (π * (k : ℝ) / q) = (q : ℝ) / 2 ^ (q - 1) := by
  let ζ : ℂ := Complex.exp (2 * π * Complex.I / q)
  have hζ : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq.ne'
  have hroots : Polynomial.nthRootsFinset q (1 : ℂ) =
      (Finset.range q).image (fun k : ℕ ↦ ζ ^ k) := by
    have : NeZero q := ⟨hq.ne'⟩
    ext η
    rw [Polynomial.mem_nthRootsFinset hq (1 : ℂ), Finset.mem_image]
    constructor
    · intro hη
      obtain ⟨k, hk, rfl⟩ := hζ.eq_pow_of_pow_eq_one hη
      exact ⟨k, Finset.mem_range.mpr hk, rfl⟩
    · rintro ⟨k, _, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hinj : Set.InjOn (fun k : ℕ ↦ ζ ^ k) (Finset.range q) :=
    fun a ha b hb hab ↦ hζ.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  have hpoly : (Polynomial.X - (1 : Polynomial ℂ)) *
      (∏ k ∈ Finset.Ico 1 q, (Polynomial.X - Polynomial.C (ζ ^ k))) =
      (Polynomial.X - (1 : Polynomial ℂ)) * (∑ i ∈ Finset.range q, Polynomial.X ^ i) := by
    rw [mul_geom_sum, Polynomial.X_pow_sub_one_eq_prod hq hζ, hroots, Finset.prod_image hinj]
    have hrange : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.prod_insert (by simp), pow_zero, map_one]
  have hcancel : ∏ k ∈ Finset.Ico 1 q, (Polynomial.X - Polynomial.C (ζ ^ k)) =
      ∑ i ∈ Finset.range q, Polynomial.X ^ i :=
    mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : ℂ)) hpoly
  have heval_lhs : Polynomial.eval (1 : ℂ)
      (∏ k ∈ Finset.Ico 1 q, (Polynomial.X - Polynomial.C (ζ ^ k))) =
      ∏ k ∈ Finset.Ico 1 q, (1 - ζ ^ k) := by
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have heval_rhs : Polynomial.eval (1 : ℂ) (∑ i ∈ Finset.range q, Polynomial.X ^ i) =
      (q : ℂ) := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp
  have heval : ∏ k ∈ Finset.Ico 1 q, (1 - ζ ^ k) = (q : ℂ) :=
    heval_lhs.symm.trans ((congrArg (Polynomial.eval (1 : ℂ)) hcancel).trans heval_rhs)
  have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) heval
  rw [Complex.norm_natCast, norm_prod] at hnorm
  have hterm : ∀ k ∈ Finset.Ico 1 q, ‖1 - ζ ^ k‖ = 2 * sin (π * (k : ℝ) / q) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
    have hk_lt : (k : ℝ) < q := Nat.cast_lt.mpr hk.2
    have hθ0 : 0 < π * (k : ℝ) / q := div_pos (mul_pos pi_pos hk_pos) hq_pos
    have hθπ : π * (k : ℝ) / q < π := by
      rw [div_lt_iff₀ hq_pos]
      exact mul_lt_mul_of_pos_left hk_lt pi_pos
    have hpow : ζ ^ k = Complex.exp (2 * ((π * (k : ℝ) / q : ℝ) : ℂ) * Complex.I) := by
      simp only [ζ, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hpow]
    exact norm_one_sub_exp_two_mul_I hθ0 hθπ
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
    Nat.card_Ico] at hnorm
  have h2pow : (2 : ℝ) ^ (q - 1) ≠ 0 := by positivity
  rw [eq_div_iff h2pow, mul_comm]
  exact hnorm

/-- Euler's rational Gamma product formula on `ℝ`: for every positive integer `q`,
`∏ k ∈ Finset.Icc 1 q, Real.Gamma (k / q) = (2 * Real.pi) ^ ((q - 1) / 2) * q ^ (-1 / 2)`. -/
theorem prod_Icc_Gamma_div {q : ℕ} (hq : 0 < q) :
    ∏ k ∈ Finset.Icc 1 q, Gamma ((k : ℝ) / q) =
      (2 * π) ^ (((q : ℝ) - 1) / 2) * (q : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hIcc : Finset.Icc 1 q = insert q (Finset.Ico 1 q) := (Finset.insert_right_Ico hq).symm
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hsplit : ∏ k ∈ Finset.Icc 1 q, Gamma ((k : ℝ) / q) =
      ∏ k ∈ Finset.Ico 1 q, Gamma ((k : ℝ) / q) := by
    rw [hIcc, Finset.prod_insert (by simp), div_self hq0, Gamma_one, one_mul]
  rw [hsplit]
  set P : ℝ := ∏ k ∈ Finset.Ico 1 q, Gamma ((k : ℝ) / q)
  have hP_nonneg : 0 ≤ P :=
    Finset.prod_nonneg fun k hk ↦
      (Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (Finset.mem_Ico.mp hk).1)
        (Nat.cast_pos.mpr hq))).le
  have hP_refl : P = ∏ k ∈ Finset.Ico 1 q, Gamma (1 - (k : ℝ) / q) := by
    refine Finset.prod_bij' (fun k _ ↦ q - k) (fun k _ ↦ q - k)
      (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_Ico] at hk ⊢
      omega
    · rw [Finset.mem_Ico] at hk ⊢
      omega
    · rw [Finset.mem_Ico] at hk
      omega
    · rw [Finset.mem_Ico] at hk
      omega
    · rw [Finset.mem_Ico] at hk
      rw [Nat.cast_sub hk.2.le]
      congr 1
      field_simp
      ring
  have hP_sq : P ^ 2 = (2 * π) ^ (q - 1) / (q : ℝ) := by
    calc P ^ 2 = P * P := sq P
      _ = (∏ k ∈ Finset.Ico 1 q, Gamma ((k : ℝ) / q)) *
            ∏ k ∈ Finset.Ico 1 q, Gamma (1 - (k : ℝ) / q) := by
          conv_rhs => rw [← hP_refl]
      _ = ∏ k ∈ Finset.Ico 1 q, (Gamma ((k : ℝ) / q) * Gamma (1 - (k : ℝ) / q)) :=
          (Finset.prod_mul_distrib).symm
      _ = ∏ k ∈ Finset.Ico 1 q, (π / sin (π * ((k : ℝ) / q))) :=
          Finset.prod_congr rfl fun k _ ↦ Gamma_mul_Gamma_one_sub ((k : ℝ) / q)
      _ = (∏ k ∈ Finset.Ico 1 q, π) / ∏ k ∈ Finset.Ico 1 q, sin (π * (k : ℝ) / q) := by
          rw [Finset.prod_div_distrib]
          simp_rw [mul_div_assoc]
      _ = π ^ (q - 1) / ((q : ℝ) / 2 ^ (q - 1)) := by
          rw [Finset.prod_const, Nat.card_Ico, prod_Ico_sin_pi_div hq]
      _ = (2 * π) ^ (q - 1) / (q : ℝ) := by
          rw [div_div_eq_mul_div, ← mul_pow, mul_comm π 2]
  set R : ℝ := (2 * π) ^ (((q : ℝ) - 1) / 2) * (q : ℝ) ^ (-(1 : ℝ) / 2)
  have hR_nonneg : 0 ≤ R := by positivity
  have hR_sq : R ^ 2 = (2 * π) ^ (q - 1) / (q : ℝ) := by
    calc R ^ 2 = ((2 * π) ^ (((q : ℝ) - 1) / 2)) ^ (2 : ℕ) *
          ((q : ℝ) ^ (-(1 : ℝ) / 2)) ^ (2 : ℕ) := by ring
      _ = (2 * π) ^ ((((q : ℝ) - 1) / 2) * 2) * (q : ℝ) ^ ((-(1 : ℝ) / 2) * 2) := by
          rw [← rpow_natCast ((2 * π) ^ _), ← rpow_natCast ((q : ℝ) ^ _),
            ← rpow_mul (by positivity), ← rpow_mul (Nat.cast_nonneg q)]
          norm_num
      _ = (2 * π) ^ ((q - 1 : ℕ) : ℝ) * (q : ℝ) ^ (-1 : ℝ) := by
          rw [Nat.cast_sub hq, Nat.cast_one]
          ring_nf
      _ = (2 * π) ^ (q - 1) / (q : ℝ) := by
          rw [rpow_natCast, rpow_neg_one, div_eq_mul_inv]
  exact sq_eq_sq₀ hP_nonneg hR_nonneg |>.mp (hP_sq.trans hR_sq.symm)

end Real

namespace Complex

/-! ### Complex Rational Gamma Product and Gauss Multiplication Formula -/

/-- Euler's rational Gamma product formula on `ℂ`: for every positive integer `q`,
`∏ k ∈ Finset.Icc 1 q, Complex.Gamma (k / q) = (2 * Real.pi : ℂ) ^ ((q - 1) / 2) * q ^ (-1 / 2)`.
-/
theorem prod_Icc_Gamma_div {q : ℕ} (hq : 0 < q) :
    ∏ k ∈ Finset.Icc 1 q, Gamma ((k : ℂ) / q) =
      (2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2) * (q : ℂ) ^ (-(1 : ℂ) / 2) := by
  have hR := congrArg ofReal (Real.prod_Icc_Gamma_div hq)
  have hL : ∏ k ∈ Finset.Icc 1 q, Gamma ((k : ℂ) / q) =
      ((∏ k ∈ Finset.Icc 1 q, Real.Gamma ((k : ℝ) / q) : ℝ) : ℂ) := by
    rw [ofReal_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← Gamma_ofReal]
    push_cast
    rfl
  have hcp1 : (((2 * Real.pi) ^ (((q : ℝ) - 1) / 2) : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2) := by
    rw [ofReal_cpow (by positivity)]
    push_cast
    rfl
  have hcp2 : (((q : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) =
      (q : ℂ) ^ (-(1 : ℂ) / 2) := by
    rw [ofReal_cpow (Nat.cast_nonneg q)]
    push_cast
    rfl
  rw [hL, hR, ofReal_mul, hcp1, hcp2]

private noncomputable def gaussMultConst (q n : ℕ) : ℂ :=
  (n : ℂ) ^ (((q : ℂ) - 1) / 2) * (Nat.factorial n : ℂ) ^ q * (q : ℂ) ^ (q * (n + 1)) /
    ((Nat.factorial (q * n) : ℂ) * ((q * n : ℕ) : ℂ) ^ (q - 1))

private lemma prod_range_cpow_add {w : ℂ} (hw : w ≠ 0) (m : ℕ) (f : ℕ → ℂ) :
    ∏ j ∈ Finset.range m, w ^ f j = w ^ (∑ j ∈ Finset.range m, f j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, cpow_add _ _ hw]

private lemma sum_range_natCast_div (q : ℕ) (hq : 0 < q) :
    (∑ j ∈ Finset.range q, (j : ℂ)) / q = ((q : ℂ) - 1) / 2 := by
  have h2 : ∀ m : ℕ, 2 * ∑ j ∈ Finset.range m, (j : ℂ) = (m : ℂ) * ((m : ℂ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  field_simp
  linear_combination h2 q

private lemma prod_range_GammaSeq_eq (q n : ℕ) (hq : 0 < q) (hn : 0 < n)
    (z : ℂ) (hz : ∀ m : ℕ, q * z ≠ -(m : ℂ)) :
    ∏ j ∈ Finset.range q, GammaSeq (z + (j : ℂ) / q) n =
      gaussMultConst q n *
        (∏ r ∈ Finset.Ico 1 q, ((q * n : ℕ) : ℂ) / (q * z + ((q * n : ℕ) : ℂ) + r)) *
        (q : ℂ) ^ (-q * z) * GammaSeq (q * z) (q * n) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnum_cpow : ∏ j ∈ Finset.range q, (n : ℂ) ^ (z + (j : ℂ) / q) =
      (q : ℂ) ^ (-q * z) * ((q * n : ℕ) : ℂ) ^ (q * z) *
        (n : ℂ) ^ (((q : ℂ) - 1) / 2) := by
    rw [prod_range_cpow_add hn0]
    have hsum : ∑ j ∈ Finset.range q, (z + (j : ℂ) / q) =
        q * z + ((q : ℂ) - 1) / 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_div, sum_range_natCast_div q hq]
    have hqn_cpow : ((q * n : ℕ) : ℂ) ^ (q * z) =
        (q : ℂ) ^ (q * z) * (n : ℂ) ^ (q * z) := by
      rw [Nat.cast_mul, ← ofReal_natCast q, ← ofReal_natCast n,
        mul_cpow_ofReal_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg n)]
    have hn_cpow : (n : ℂ) ^ (q * z) =
        (q : ℂ) ^ (-q * z) * ((q * n : ℕ) : ℂ) ^ (q * z) := by
      rw [hqn_cpow, ← mul_assoc, ← cpow_add _ _ hq0, neg_mul, neg_add_cancel,
        cpow_zero, one_mul]
    rw [hsum, cpow_add _ _ hn0, hn_cpow]
  have hdenom_prod :
      ∏ j ∈ Finset.range q, ∏ k ∈ Finset.range (n + 1), (q * z + ((q * k + j : ℕ) : ℂ)) =
        (∏ m ∈ Finset.range (q * n + 1), (q * z + (m : ℂ))) *
          ∏ r ∈ Finset.Ico 1 q, (q * z + ((q * n : ℕ) : ℂ) + (r : ℂ)) := by
    rw [← Finset.prod_product']
    have hbij :
        ∏ x ∈ Finset.range q ×ˢ Finset.range (n + 1), (q * z + ((q * x.2 + x.1 : ℕ) : ℂ)) =
          ∏ m ∈ Finset.range (q * (n + 1)), (q * z + (m : ℂ)) := by
      refine Finset.prod_bij' (fun x _ ↦ q * x.2 + x.1) (fun m _ ↦ (m % q, m / q))
        (fun x hx ↦ ?_) (fun m hm ↦ ?_) (fun x hx ↦ ?_) (fun m _ ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
        calc q * x.2 + x.1 < q * x.2 + q := Nat.add_lt_add_left hx.1 _
          _ = q * (x.2 + 1) := by ring
          _ ≤ q * (n + 1) := Nat.mul_le_mul_left q hx.2
      · simp only [Finset.mem_product, Finset.mem_range] at hm ⊢
        exact ⟨Nat.mod_lt m hq, Nat.div_lt_of_lt_mul (mul_comm q (n + 1) ▸ hm)⟩
      · simp only [Finset.mem_product, Finset.mem_range] at hx
        ext
        · simp [Nat.mod_eq_of_lt hx.1]
        · simp [Nat.mul_add_div hq, Nat.div_eq_of_lt hx.1]
      · exact Nat.div_add_mod m q
    rw [hbij, show q * (n + 1) = (q * n + 1) + (q - 1) by rw [mul_add, mul_one]; omega,
      Finset.prod_range_add]
    congr 1
    refine Finset.prod_bij' (fun r _ ↦ r + 1) (fun k _ ↦ k - 1)
      (fun r hr ↦ ?_) (fun k hk ↦ ?_) (fun r _ ↦ ?_) (fun k hk ↦ ?_) (fun r _ ↦ ?_)
    · simp only [Finset.mem_range, Finset.mem_Ico] at hr ⊢
      omega
    · simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
      omega
    · simp
    · simp only [Finset.mem_Ico] at hk
      omega
    · push_cast
      ring
  have hdenom_div :
      (∏ j ∈ Finset.range q, ∏ k ∈ Finset.range (n + 1), (z + (j : ℂ) / q + k)) *
        (q : ℂ) ^ (q * (n + 1)) =
        (∏ m ∈ Finset.range (q * n + 1), (q * z + (m : ℂ))) *
          ∏ r ∈ Finset.Ico 1 q, (q * z + ((q * n : ℕ) : ℂ) + (r : ℂ)) := by
    have hq_pow : (q : ℂ) ^ (q * (n + 1)) =
        ∏ _j ∈ Finset.range q, ∏ _k ∈ Finset.range (n + 1), (q : ℂ) := by
      simp only [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
    rw [← hdenom_prod, hq_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    push_cast
    field_simp
    ring
  have hIco_prod :
      (∏ r ∈ Finset.Ico 1 q, ((q * n : ℕ) : ℂ) / (q * z + ((q * n : ℕ) : ℂ) + r)) *
        (∏ r ∈ Finset.Ico 1 q, (q * z + ((q * n : ℕ) : ℂ) + (r : ℂ))) =
          ((q * n : ℕ) : ℂ) ^ (q - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine (Finset.prod_congr rfl fun r _ ↦ div_mul_cancel₀ _ ?_).trans ?_
    · have hne := hz (q * n + r)
      push_cast at hne ⊢
      exact fun h ↦ hne (by linear_combination h)
    · rw [Finset.prod_const, Nat.card_Ico]
  have hden5 : (q : ℂ) ^ (q * (n + 1)) ≠ 0 := pow_ne_zero _ hq0
  have hdenom_eq :
      (∏ j ∈ Finset.range q, ∏ k ∈ Finset.range (n + 1), (z + (j : ℂ) / q + k)) =
        ((∏ m ∈ Finset.range (q * n + 1), (q * z + (m : ℂ))) *
          ∏ r ∈ Finset.Ico 1 q, (q * z + ((q * n : ℕ) : ℂ) + (r : ℂ))) /
          (q : ℂ) ^ (q * (n + 1)) := by
    rw [eq_div_iff hden5]
    exact hdenom_div
  have hIco_ne :
      (∏ r ∈ Finset.Ico 1 q, ((q * n : ℕ) : ℂ) / (q * z + ((q * n : ℕ) : ℂ) + r)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun r _ ↦
      div_ne_zero (Nat.cast_ne_zero.mpr (Nat.mul_pos hq hn).ne') ?_
    have hne := hz (q * n + r)
    push_cast at hne ⊢
    exact fun h ↦ hne (by linear_combination h)
  have hIco_eq :
      (∏ r ∈ Finset.Ico 1 q, (q * z + ((q * n : ℕ) : ℂ) + (r : ℂ))) =
        ((q * n : ℕ) : ℂ) ^ (q - 1) /
          (∏ r ∈ Finset.Ico 1 q, ((q * n : ℕ) : ℂ) / (q * z + ((q * n : ℕ) : ℂ) + r)) := by
    rw [eq_div_iff hIco_ne, mul_comm]
    exact hIco_prod
  have hden2 : (∏ m ∈ Finset.range (q * n + 1), (q * z + (m : ℂ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun m _ ↦ ?_
    have hne := hz m
    exact fun h ↦ hne (by linear_combination h)
  have hden3 : ((q * n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hq hn).ne'
  have hden4 : (Nat.factorial (q * n) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n := q * n))
  simp only [GammaSeq, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range]
  rw [hnum_cpow, hdenom_eq, hIco_eq]
  simp only [gaussMultConst, Nat.card_Ico]
  field_simp

private lemma tendsto_prod_Ico_div (q : ℕ) (hq : 0 < q) (z : ℂ) :
    Tendsto (fun n : ℕ ↦
      ∏ r ∈ Finset.Ico 1 q, ((q * n : ℕ) : ℂ) / (q * z + ((q * n : ℕ) : ℂ) + r))
      atTop (𝓝 1) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hterm : ∀ r ∈ Finset.Ico 1 q,
      Tendsto (fun n : ℕ ↦ ((q * n : ℕ) : ℂ) / (q * z + ((q * n : ℕ) : ℂ) + r))
        atTop (𝓝 1) := by
    intro r _
    refine (tendsto_natCast_div_add_atTop (z + (r : ℂ) / q)).congr fun n ↦ ?_
    push_cast
    field_simp
    ring
  simpa using tendsto_finsetProd (Finset.Ico 1 q) hterm

private lemma tendsto_gaussMultConst (q : ℕ) (hq : 0 < q) :
    Tendsto (gaussMultConst q) atTop
      (𝓝 ((2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2) * (q : ℂ) ^ ((1 : ℂ) / 2))) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hz : ∀ m : ℕ, (q : ℂ) * ((1 : ℂ) / q) ≠ -(m : ℂ) := by
    intro m hm
    rw [mul_one_div_cancel hq0] at hm
    have h0 : (m : ℂ) + 1 = 0 := add_comm (1 : ℂ) (m : ℂ) ▸ eq_neg_iff_add_eq_zero.mp hm
    exact Nat.cast_add_one_ne_zero m h0
  let B : ℕ → ℂ := fun n ↦
    (∏ r ∈ Finset.Ico 1 q,
      ((q * n : ℕ) : ℂ) / (q * ((1 : ℂ) / q) + ((q * n : ℕ) : ℂ) + r)) *
      (q : ℂ) ^ (-q * ((1 : ℂ) / q)) * GammaSeq (q * ((1 : ℂ) / q)) (q * n)
  have hmul_tendsto : Tendsto (fun n : ℕ ↦ q * n) atTop atTop :=
    tendsto_id.const_mul_atTop' hq
  have hB_lim : Tendsto B atTop (𝓝 ((q : ℂ)⁻¹)) := by
    have h1 := tendsto_prod_Ico_div q hq ((1 : ℂ) / q)
    have h2 : (q : ℂ) ^ (-q * ((1 : ℂ) / q)) = (q : ℂ)⁻¹ := by
      rw [neg_mul, mul_one_div_cancel hq0, cpow_neg_one]
    have h3 : Tendsto (fun n : ℕ ↦ GammaSeq 1 (q * n)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (GammaSeq_tendsto_Gamma 1).comp hmul_tendsto
    have hB_eq : B = fun n ↦
        (∏ r ∈ Finset.Ico 1 q,
          ((q * n : ℕ) : ℂ) / (q * ((1 : ℂ) / q) + ((q * n : ℕ) : ℂ) + r)) *
          (q : ℂ)⁻¹ * GammaSeq 1 (q * n) := by
      ext n
      simp only [B, h2, mul_one_div_cancel hq0]
    rw [hB_eq]
    simpa only [one_mul, mul_one] using (h1.mul_const ((q : ℂ)⁻¹)).mul h3
  have hLHS_lim : Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range q, GammaSeq ((1 : ℂ) / q + j / q) n)
      atTop (𝓝 (∏ k ∈ Finset.Icc 1 q, Gamma ((k : ℂ) / q))) := by
    have hreidx : ∀ n : ℕ,
        ∏ j ∈ Finset.range q, GammaSeq ((1 : ℂ) / q + j / q) n =
          ∏ k ∈ Finset.Icc 1 q, GammaSeq ((k : ℂ) / q) n := by
      intro n
      refine Finset.prod_bij' (fun j _ ↦ j + 1) (fun k _ ↦ k - 1)
        (fun j hj ↦ ?_) (fun k hk ↦ ?_) (fun j _ ↦ ?_) (fun k hk ↦ ?_) (fun j _ ↦ ?_)
      · simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
        omega
      · simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
        omega
      · simp
      · simp only [Finset.mem_Icc] at hk
        omega
      · congr 1
        calc (1 : ℂ) / q + (j : ℂ) / q = ((j : ℂ) + 1) / q := by ring
          _ = ((j + 1 : ℕ) : ℂ) / q := by push_cast; rfl
    simp_rw [hreidx]
    exact tendsto_finsetProd (Finset.Icc 1 q) fun k _ ↦ GammaSeq_tendsto_Gamma ((k : ℂ) / q)
  have hdiv_lim : Tendsto (fun n : ℕ ↦
      (∏ j ∈ Finset.range q, GammaSeq ((1 : ℂ) / q + j / q) n) / B n)
      atTop (𝓝 ((∏ k ∈ Finset.Icc 1 q, Gamma ((k : ℂ) / q)) / (q : ℂ)⁻¹)) :=
    hLHS_lim.div hB_lim (inv_ne_zero hq0)
  have hev : (fun n : ℕ ↦
      (∏ j ∈ Finset.range q, GammaSeq ((1 : ℂ) / q + j / q) n) / B n) =ᶠ[atTop]
      gaussMultConst q := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hB_ne : B n ≠ 0 := by
      have hqn_ne : ((q * n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hq hn).ne'
      have hp1 : (∏ r ∈ Finset.Ico 1 q,
          ((q * n : ℕ) : ℂ) / (q * ((1 : ℂ) / q) + ((q * n : ℕ) : ℂ) + r)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ div_ne_zero hqn_ne ?_
        have hne := hz (q * n + r)
        push_cast at hne ⊢
        exact fun h ↦ hne (by linear_combination h)
      have hp2 : (q : ℂ) ^ (-q * ((1 : ℂ) / q)) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hq0)
      have hp3 : GammaSeq (q * ((1 : ℂ) / q)) (q * n) ≠ 0 := by
        rw [GammaSeq]
        refine div_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hqn_ne))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n := q * n)))) ?_
        refine Finset.prod_ne_zero_iff.mpr fun m _ ↦ ?_
        have hne := hz m
        exact fun h ↦ hne (by linear_combination h)
      exact mul_ne_zero (mul_ne_zero hp1 hp2) hp3
    rw [prod_range_GammaSeq_eq q n hq hn ((1 : ℂ) / q) hz,
      mul_assoc (gaussMultConst q n), mul_assoc (gaussMultConst q n)]
    exact mul_div_cancel_right₀ _ hB_ne
  have hq_half : (q : ℂ) ^ (-(1 : ℂ) / 2) * (q : ℂ) = (q : ℂ) ^ ((1 : ℂ) / 2) := by
    nth_rw 2 [← cpow_one (q : ℂ)]
    rw [← cpow_add _ _ hq0]
    norm_num
  refine (hdiv_lim.congr' hev).trans ?_
  rw [div_inv_eq_mul, prod_Icc_Gamma_div hq, mul_assoc, hq_half]

/-- **Gauss's multiplication formula** for the complex Gamma function: for every positive integer
`q` and every `s : ℂ`,
`∏ j ∈ Finset.range q, Complex.Gamma (s + j / q) =`
`(2 * Real.pi : ℂ) ^ ((q - 1) / 2) * q ^ (1 / 2 - q * s) * Complex.Gamma (q * s)`. -/
theorem prod_range_Gamma_add_div {q : ℕ} (hq : 0 < q) (s : ℂ) :
    ∏ j ∈ Finset.range q, Gamma (s + (j : ℂ) / q) =
      (2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2) * (q : ℂ) ^ ((1 : ℂ) / 2 - q * s) *
        Gamma (q * s) := by
  by_cases hpole : ∃ m : ℕ, (q : ℂ) * s = -(m : ℂ)
  · obtain ⟨m, hm⟩ := hpole
    rw [hm, Gamma_neg_nat_eq_zero, mul_zero]
    let a : ℕ := m / q
    let r : ℕ := m % q
    have hr : r < q := Nat.mod_lt m hq
    have hdiv : q * a + r = m := Nat.div_add_mod m q
    have harg : s + (r : ℂ) / q = -(a : ℂ) := by
      have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hm' : (m : ℂ) = (q : ℂ) * (a : ℂ) + (r : ℂ) := by exact_mod_cast hdiv.symm
      calc s + (r : ℂ) / q = ((q : ℂ) * s + (r : ℂ)) / q := by field_simp
        _ = (-(m : ℂ) + (r : ℂ)) / q := by rw [hm]
        _ = (-((q : ℂ) * (a : ℂ) + (r : ℂ)) + (r : ℂ)) / q := by rw [hm']
        _ = -(a : ℂ) := by field_simp; ring
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hr) ?_
    rw [harg, Gamma_neg_nat_eq_zero]
  · push Not at hpole
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hLHS : Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range q, GammaSeq (s + (j : ℂ) / q) n)
        atTop (𝓝 (∏ j ∈ Finset.range q, Gamma (s + (j : ℂ) / q))) :=
      tendsto_finsetProd (Finset.range q) fun j _ ↦ GammaSeq_tendsto_Gamma (s + (j : ℂ) / q)
    have hmul_tendsto : Tendsto (fun n : ℕ ↦ q * n) atTop atTop :=
      tendsto_id.const_mul_atTop' hq
    have hRHS : Tendsto (fun n : ℕ ↦
        gaussMultConst q n *
          (∏ r ∈ Finset.Ico 1 q, ((q * n : ℕ) : ℂ) / (q * s + ((q * n : ℕ) : ℂ) + r)) *
          (q : ℂ) ^ (-q * s) * GammaSeq (q * s) (q * n))
        atTop (𝓝 ((2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2) *
          (q : ℂ) ^ ((1 : ℂ) / 2 - q * s) * Gamma (q * s))) := by
      have h1 := tendsto_gaussMultConst q hq
      have h2 := tendsto_prod_Ico_div q hq s
      have h3 : Tendsto (fun n : ℕ ↦ GammaSeq (q * s) (q * n)) atTop (𝓝 (Gamma (q * s))) := by
        simpa [Function.comp_def] using (GammaSeq_tendsto_Gamma (q * s)).comp hmul_tendsto
      have hq_pow : (q : ℂ) ^ ((1 : ℂ) / 2) * (q : ℂ) ^ (-q * s) =
          (q : ℂ) ^ ((1 : ℂ) / 2 - q * s) := by
        rw [← cpow_add _ _ hq0, neg_mul, ← sub_eq_add_neg]
      have hprod := (((h1.mul h2).mul_const ((q : ℂ) ^ (-q * s))).mul h3)
      convert hprod using 2
      rw [mul_one, ← hq_pow]
      ring
    have hev : (fun n : ℕ ↦ ∏ j ∈ Finset.range q, GammaSeq (s + (j : ℂ) / q) n) =ᶠ[atTop]
        fun n : ℕ ↦ gaussMultConst q n *
          (∏ r ∈ Finset.Ico 1 q, ((q * n : ℕ) : ℂ) / (q * s + ((q * n : ℕ) : ℂ) + r)) *
          (q : ℂ) ^ (-q * s) * GammaSeq (q * s) (q * n) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact prod_range_GammaSeq_eq q n hq hn s hpole
    exact tendsto_nhds_unique (hLHS.congr' hev) hRHS

end Complex

namespace Real

/-- **Gauss's multiplication formula** for the real Gamma function: for every positive integer
`q` and every `s : ℝ`,
`∏ j ∈ Finset.range q, Real.Gamma (s + j / q) =`
`(2 * Real.pi) ^ ((q - 1) / 2) * q ^ (1 / 2 - q * s) * Real.Gamma (q * s)`. -/
theorem prod_range_Gamma_add_div {q : ℕ} (hq : 0 < q) (s : ℝ) :
    ∏ j ∈ Finset.range q, Gamma (s + (j : ℝ) / q) =
      (2 * π) ^ (((q : ℝ) - 1) / 2) * (q : ℝ) ^ ((1 : ℝ) / 2 - q * s) * Gamma (q * s) := by
  rw [← Complex.ofReal_inj]
  have hC := Complex.prod_range_Gamma_add_div hq (s : ℂ)
  have hL : ((∏ j ∈ Finset.range q, Gamma (s + (j : ℝ) / q) : ℝ) : ℂ) =
      ∏ j ∈ Finset.range q, Complex.Gamma ((s : ℂ) + (j : ℂ) / q) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Complex.Gamma_ofReal]
    push_cast
    rfl
  rw [hL, hC, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_cpow (by positivity), Complex.ofReal_cpow (Nat.cast_nonneg q),
    ← Complex.Gamma_ofReal]
  push_cast
  rfl

end Real

namespace Complex

/-! ### Centered Symmetric Gamma Product Ratio -/

/-- Away from nonzero integers `z ∈ ℤ \ {0}`, neither `Complex.Gamma ((k - z) / q)` nor
`Complex.Gamma ((k + z) / q)` vanishes for any `k ∈ Finset.Icc 1 q`. -/
theorem Gamma_sub_div_ne_zero_of_not_int {q k : ℕ} (hk : k ∈ Finset.Icc 1 q)
    {z : ℂ} (hz : ∀ n : ℤ, n ≠ 0 → z ≠ n) :
    Gamma (((k : ℂ) - z) / q) ≠ 0 ∧ Gamma (((k : ℂ) + z) / q) ≠ 0 := by
  rw [Finset.mem_Icc] at hk
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨Gamma_ne_zero fun m hm ↦ ?_, Gamma_ne_zero fun m hm ↦ ?_⟩
  · have h1 : (k : ℂ) - z = -(m : ℂ) * q := (div_eq_iff hq0).mp hm
    have hpos : 0 < k + m * q := Nat.add_pos_left hk.1 (m * q)
    have h2 : z = (((k + m * q : ℕ) : ℤ) : ℂ) := by
      push_cast
      linear_combination -h1
    exact hz (k + m * q : ℕ) (Int.natCast_ne_zero.mpr hpos.ne') h2
  · have h1 : (k : ℂ) + z = -(m : ℂ) * q := (div_eq_iff hq0).mp hm
    have hpos : 0 < k + m * q := Nat.add_pos_left hk.1 (m * q)
    have h2 : z = ((-(k + m * q : ℕ) : ℤ) : ℂ) := by
      push_cast
      linear_combination h1
    exact hz (-(k + m * q : ℕ) : ℤ) (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hpos.ne')) h2

private lemma prod_Icc_Gamma_add_div_eq {q : ℕ} (hq : 0 < q) (w : ℂ) :
    ∏ k ∈ Finset.Icc 1 q, Gamma (((k : ℂ) + w) / q) =
      (2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2) * (q : ℂ) ^ ((1 : ℂ) / 2 - (1 + w)) *
        Gamma (1 + w) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hreidx : ∏ k ∈ Finset.Icc 1 q, Gamma (((k : ℂ) + w) / q) =
      ∏ j ∈ Finset.range q, Gamma ((1 + w) / q + (j : ℂ) / q) := by
    refine Finset.prod_bij' (fun k _ ↦ k - 1) (fun j _ ↦ j + 1)
      (fun k hk ↦ ?_) (fun j hj ↦ ?_) (fun k hk ↦ ?_) (fun j _ ↦ ?_) (fun k hk ↦ ?_)
    · simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
      omega
    · simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
      omega
    · simp only [Finset.mem_Icc] at hk
      omega
    · simp
    · simp only [Finset.mem_Icc] at hk
      rw [Nat.cast_sub hk.1, Nat.cast_one]
      congr 1
      ring
  rw [hreidx, prod_range_Gamma_add_div hq ((1 + w) / q), mul_div_cancel₀ _ hq0]

/-- Centered symmetric Gamma product ratio on `ℂ`: for every positive integer `q` and every
`z : ℂ`,
`∏ k ∈ Finset.Icc 1 q, Complex.Gamma (k / q) ^ 2 /`
`(Complex.Gamma ((k - z) / q) * Complex.Gamma ((k + z) / q)) =`
`PaperLib.Complex.sinc (Real.pi * z)`. -/
theorem prod_Icc_Gamma_sub_mul_Gamma_add {q : ℕ} (hq : 0 < q) (z : ℂ) :
    ∏ k ∈ Finset.Icc 1 q,
      Gamma ((k : ℂ) / q) ^ 2 /
        (Gamma (((k : ℂ) - z) / q) * Gamma (((k : ℂ) + z) / q)) =
      PaperLib.Complex.sinc (Real.pi * z) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  by_cases hz0 : z = 0
  · subst hz0
    rw [mul_zero, PaperLib.Complex.sinc_zero]
    refine Finset.prod_eq_one fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hre : 0 < ((k : ℂ) / q).re := by
      have : (k : ℂ) / q = (((k : ℝ) / q : ℝ) : ℂ) := by push_cast; rfl
      rw [this, ofReal_re]
      exact div_pos (Nat.cast_pos.mpr hk.1) (Nat.cast_pos.mpr hq)
    have hΓ : Gamma ((k : ℂ) / q) ≠ 0 := Gamma_ne_zero_of_re_pos hre
    simp [sq, div_self (mul_ne_zero hΓ hΓ)]
  · by_cases hint : ∃ n : ℤ, n ≠ 0 ∧ z = n
    · obtain ⟨n, hn_ne, rfl⟩ := hint
      have hpi0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [PaperLib.Complex.sinc_of_ne_zero (mul_ne_zero hpi0 (Int.cast_ne_zero.mpr hn_ne)),
        mul_comm (Real.pi : ℂ), sin_int_mul_pi, zero_div]
      rcases lt_or_gt_of_ne hn_ne with hn_neg | hn_pos
      · let m : ℕ := (-n).natAbs
        have hm_pos : 0 < m := Int.natAbs_pos.mpr (neg_ne_zero.mpr hn_ne)
        have hn_eq : (n : ℂ) = -(m : ℂ) := by
          have : (-n : ℤ) = (m : ℤ) := (Int.natAbs_of_nonneg (neg_nonneg.mpr hn_neg.le)).symm
          exact_mod_cast neg_eq_iff_eq_neg.mp this
        set a : ℕ := (m - 1) / q
        set k : ℕ := (m - 1) % q + 1
        have hk_mem : k ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨by omega, Nat.mod_lt _ hq⟩
        have hka : q * a + k = m := by
          have hdiv := Nat.div_add_mod (m - 1) q
          dsimp [a, k]
          omega
        have harg : ((k : ℂ) + (n : ℂ)) / q = -(a : ℂ) := by
          have hka' : (m : ℂ) = (q : ℂ) * (a : ℂ) + (k : ℂ) := by exact_mod_cast hka.symm
          calc ((k : ℂ) + (n : ℂ)) / q = ((k : ℂ) - (m : ℂ)) / q := by rw [hn_eq, sub_eq_add_neg]
            _ = ((k : ℂ) - ((q : ℂ) * (a : ℂ) + (k : ℂ))) / q := by rw [hka']
            _ = -(a : ℂ) := by field_simp; ring
        refine Finset.prod_eq_zero hk_mem ?_
        rw [harg, Gamma_neg_nat_eq_zero, mul_zero, div_zero]
      · let m : ℕ := n.natAbs
        have hm_pos : 0 < m := Int.natAbs_pos.mpr hn_ne
        have hn_eq : (n : ℂ) = (m : ℂ) := by
          have : (n : ℤ) = (m : ℤ) := (Int.natAbs_of_nonneg hn_pos.le).symm
          exact_mod_cast this
        set a : ℕ := (m - 1) / q
        set k : ℕ := (m - 1) % q + 1
        have hk_mem : k ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨by omega, Nat.mod_lt _ hq⟩
        have hka : q * a + k = m := by
          have hdiv := Nat.div_add_mod (m - 1) q
          dsimp [a, k]
          omega
        have harg : ((k : ℂ) - (n : ℂ)) / q = -(a : ℂ) := by
          have hka' : (m : ℂ) = (q : ℂ) * (a : ℂ) + (k : ℂ) := by exact_mod_cast hka.symm
          calc ((k : ℂ) - (n : ℂ)) / q = ((k : ℂ) - (m : ℂ)) / q := by rw [hn_eq]
            _ = ((k : ℂ) - ((q : ℂ) * (a : ℂ) + (k : ℂ))) / q := by rw [hka']
            _ = -(a : ℂ) := by field_simp; ring
        refine Finset.prod_eq_zero hk_mem ?_
        rw [harg, Gamma_neg_nat_eq_zero, zero_mul, div_zero]
    · push Not at hint
      have hz_nz : ∀ n : ℤ, n ≠ 0 → z ≠ n := hint
      have hpi0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      have hsin : sin (Real.pi * z) ≠ 0 := by
        rw [sin_ne_zero_iff]
        intro k hk
        apply hz_nz k
        · rintro rfl
          rw [Int.cast_zero, zero_mul, mul_eq_zero] at hk
          exact hz0 (hk.resolve_left hpi0)
        · exact mul_left_cancel₀ hpi0 (hk.trans (mul_comm (k : ℂ) (Real.pi : ℂ)))
      rw [PaperLib.Complex.sinc_of_ne_zero (mul_ne_zero hpi0 hz0),
        Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_mul_distrib]
      have hsub : ∏ k ∈ Finset.Icc 1 q, Gamma (((k : ℂ) - z) / q) =
          (2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2) * (q : ℂ) ^ ((1 : ℂ) / 2 - (1 - z)) *
            Gamma (1 - z) := by
        have heq : ∏ k ∈ Finset.Icc 1 q, Gamma (((k : ℂ) - z) / q) =
            ∏ k ∈ Finset.Icc 1 q, Gamma (((k : ℂ) + (-z)) / q) := by
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [sub_eq_add_neg]
        rw [heq, prod_Icc_Gamma_add_div_eq hq (-z), sub_eq_add_neg 1 z]
      have hadd : ∏ k ∈ Finset.Icc 1 q, Gamma (((k : ℂ) + z) / q) =
          (2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2) * (q : ℂ) ^ ((1 : ℂ) / 2 - (1 + z)) *
            Gamma (1 + z) :=
        prod_Icc_Gamma_add_div_eq hq z
      rw [prod_Icc_Gamma_div hq, hsub, hadd]
      have hq_exp : (q : ℂ) ^ (-(1 : ℂ) / 2) * (q : ℂ) ^ (-(1 : ℂ) / 2) = (q : ℂ) ^ (-1 : ℂ) := by
        rw [← cpow_add _ _ hq0]
        norm_num
      have hq_exp2 : (q : ℂ) ^ ((1 : ℂ) / 2 - (1 - z)) * (q : ℂ) ^ ((1 : ℂ) / 2 - (1 + z)) =
          (q : ℂ) ^ (-1 : ℂ) := by
        rw [← cpow_add _ _ hq0]
        ring_nf
      have hrefl : Gamma (1 - z) * Gamma (1 + z) = Real.pi * z / sin (Real.pi * z) := by
        rw [add_comm 1 z, Gamma_add_one z hz0]
        calc Gamma (1 - z) * (z * Gamma z) = z * (Gamma z * Gamma (1 - z)) := by ring
          _ = z * (Real.pi / sin (Real.pi * z)) := by rw [Gamma_mul_Gamma_one_sub z]
          _ = Real.pi * z / sin (Real.pi * z) := by ring
      have h2pi_ne : (2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2) ≠ 0 :=
        cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero hpi0))
      have hq_ne : (q : ℂ) ^ (-1 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hq0)
      calc
        ((2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2) * (q : ℂ) ^ (-(1 : ℂ) / 2)) ^ 2 /
            (((2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2) * (q : ℂ) ^ ((1 : ℂ) / 2 - (1 - z)) *
                Gamma (1 - z)) *
              ((2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2) * (q : ℂ) ^ ((1 : ℂ) / 2 - (1 + z)) *
                Gamma (1 + z)))
          = (((2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2)) ^ 2 *
              ((q : ℂ) ^ (-(1 : ℂ) / 2) * (q : ℂ) ^ (-(1 : ℂ) / 2))) /
            (((2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2)) ^ 2 *
              ((q : ℂ) ^ ((1 : ℂ) / 2 - (1 - z)) * (q : ℂ) ^ ((1 : ℂ) / 2 - (1 + z))) *
              (Gamma (1 - z) * Gamma (1 + z))) := by ring
        _ = (((2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2)) ^ 2 * (q : ℂ) ^ (-1 : ℂ)) /
            ((((2 * Real.pi : ℂ) ^ (((q : ℂ) - 1) / 2)) ^ 2 * (q : ℂ) ^ (-1 : ℂ)) *
              (Real.pi * z / sin (Real.pi * z))) := by rw [hq_exp, hq_exp2, hrefl]
        _ = sin (Real.pi * z) / (Real.pi * z) := by
            field_simp

/-- Centered symmetric Gamma product ratio on `ℂ \ {0}` in `sin (π * z) / (π * z)` form. -/
theorem prod_Icc_Gamma_sub_mul_Gamma_add_of_ne_zero {q : ℕ} (hq : 0 < q)
    {z : ℂ} (hz : z ≠ 0) :
    ∏ k ∈ Finset.Icc 1 q,
      Gamma ((k : ℂ) / q) ^ 2 /
        (Gamma (((k : ℂ) - z) / q) * Gamma (((k : ℂ) + z) / q)) =
      sin (Real.pi * z) / (Real.pi * z) := by
  rw [prod_Icc_Gamma_sub_mul_Gamma_add hq z,
    PaperLib.Complex.sinc_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hz)]

end Complex

namespace Real

/-- Centered symmetric Gamma product ratio on `ℝ`: for every positive integer `q` and every
`x : ℝ`,
`∏ k ∈ Finset.Icc 1 q, Real.Gamma (k / q) ^ 2 /`
`(Real.Gamma ((k - x) / q) * Real.Gamma ((k + x) / q)) = Real.sinc (Real.pi * x)`. -/
theorem prod_Icc_Gamma_sub_mul_Gamma_add {q : ℕ} (hq : 0 < q) (x : ℝ) :
    ∏ k ∈ Finset.Icc 1 q,
      Gamma ((k : ℝ) / q) ^ 2 /
        (Gamma (((k : ℝ) - x) / q) * Gamma (((k : ℝ) + x) / q)) =
      sinc (π * x) := by
  rw [← Complex.ofReal_inj]
  have h := Complex.prod_Icc_Gamma_sub_mul_Gamma_add hq (x : ℂ)
  rw [← Complex.ofReal_mul, PaperLib.Complex.sinc_ofReal] at h
  have hL : ((∏ k ∈ Finset.Icc 1 q,
      Gamma ((k : ℝ) / q) ^ 2 /
        (Gamma (((k : ℝ) - x) / q) * Gamma (((k : ℝ) + x) / q)) : ℝ) : ℂ) =
      ∏ k ∈ Finset.Icc 1 q,
        Complex.Gamma ((k : ℂ) / q) ^ 2 /
          (Complex.Gamma (((k : ℂ) - x) / q) * Complex.Gamma (((k : ℂ) + x) / q)) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    push_cast
    simp only [← Complex.Gamma_ofReal]
    push_cast
    rfl
  exact hL.trans h

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness from $q = 3$: $\Gamma(1/3)\,\Gamma(2/3) = 2\pi / \sqrt{3}$. -/
theorem Gamma_one_third_mul_Gamma_two_thirds :
    Gamma (1 / 3) * Gamma (2 / 3) = 2 * π / √3 := by
  have h := prod_Icc_Gamma_div (by norm_num : 0 < 3)
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_insert,
    Finset.prod_singleton, Nat.cast_one, Nat.cast_ofNat,
    div_self (by norm_num : (3 : ℝ) ≠ 0), Gamma_one, mul_one] at h
  rw [h]
  have hpow1 : (2 * π) ^ (((3 : ℝ) - 1) / 2) = 2 * π := by norm_num
  have hpow2 : (3 : ℝ) ^ (-(1 : ℝ) / 2) = (√3)⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, rpow_neg (by norm_num), sqrt_eq_rpow]
  rw [hpow1, hpow2, div_eq_mul_inv]

/-- Non-vacuity witness for the cyclotomic sine product at $q = 3$:
$\sin(\pi/3)\,\sin(2\pi/3) = 3/4$. -/
theorem prod_Ico_sin_pi_div_three :
    ∏ k ∈ Finset.Ico (1 : ℕ) 3, sin (π * (k : ℝ) / 3) = 3 / 4 := by
  have h := prod_Ico_sin_pi_div (by norm_num : 0 < 3)
  norm_num at h ⊢
  exact h

/-- Sharpness witness showing the positivity hypothesis `0 < q` cannot be dropped in
`Real.prod_Ico_sin_pi_div`. -/
theorem prod_Ico_sin_pi_div_zero_ne :
    (∏ k ∈ Finset.Ico (1 : ℕ) 0, sin (π * (k : ℝ) / (0 : ℕ))) ≠ (0 : ℕ) / 2 ^ (0 - 1) := by
  rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty]
  norm_num

end Real

namespace Complex

/-- Pole-vanishing witness showing the integrality exclusion `z ∉ ℤ \ {0}` in
`Complex.Gamma_sub_div_ne_zero_of_not_int` is sharp: at `z = 1` and `k = 1`,
`Complex.Gamma ((1 - 1) / q) = 0`. -/
theorem Gamma_sub_div_eq_zero_at_one (q : ℕ) :
    Gamma (((1 : ℂ) - 1) / q) = 0 := by
  simp

/-- Pole-vanishing witness at `z = 1` for the centered symmetric Gamma product ratio: for every
`q ≥ 1`, both the product and `PaperLib.Complex.sinc Real.pi` vanish. -/
theorem prod_Icc_Gamma_sub_mul_Gamma_add_at_one {q : ℕ} (hq : 0 < q) :
    ∏ k ∈ Finset.Icc 1 q,
      Gamma ((k : ℂ) / q) ^ 2 /
        (Gamma (((k : ℂ) - 1) / q) * Gamma (((k : ℂ) + 1) / q)) = 0 := by
  rw [prod_Icc_Gamma_sub_mul_Gamma_add hq 1, mul_one,
    PaperLib.Complex.sinc_of_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero),
    ← ofReal_sin, Real.sin_pi, ofReal_zero, zero_div]

/-- Sharpness witness showing the positivity hypothesis `0 < q` cannot be dropped in
`Complex.prod_Icc_Gamma_sub_mul_Gamma_add`. -/
theorem prod_Icc_Gamma_sub_mul_Gamma_add_zero_ne_sinc :
    (∏ k ∈ Finset.Icc (1 : ℕ) 0,
      Gamma ((k : ℂ) / (0 : ℕ)) ^ 2 /
        (Gamma (((k : ℂ) - 1) / (0 : ℕ)) * Gamma (((k : ℂ) + 1) / (0 : ℕ)))) ≠
      PaperLib.Complex.sinc (Real.pi * 1) := by
  rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]
  simp [PaperLib.Complex.sinc_of_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero), ← ofReal_sin]

end Complex
