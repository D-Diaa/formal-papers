/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel

import PaperLib.Combinatorics.Enumerative.StirlingGenerating

/-!
# Higher-Order Nörlund Bernoulli Numbers and Stirling Convolutions

This module develops Nörlund's higher-order (generalized) Bernoulli numbers
$B_n^{(r)} \in \mathbb{Q}$, their formal exponential generating series over arbitrary commutative
$\mathbb{Q}$-algebras, their absolutely convergent complex and real Taylor expansions on the open
disk $\|z\| < 2\pi$ and open interval $(-2\pi, 2\pi)$, and Nörlund's binomial convolution identity
coupling higher-order Bernoulli numbers with Stirling numbers of the second kind, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* recursive binomial definition of `PaperLib.Bernoulli.higherOrder` ($B_n^{(r)}$), boundary
  specializations $B_n^{(0)} = \delta_{n, 0}$, $B_0^{(r)} = 1$, and $B_n^{(1)} = B_n$, and
  closed rational formulas $B_1^{(r)} = -r / 2$ and $B_2^{(r)} = r(3r - 1) / 12$;
* formal exponential generating series `PaperLib.Bernoulli.higherOrderSeries` in
  $A\llbracket X \rrbracket$, its identification with `bernoulliPowerSeries A ^ r`, the
  annihilation identity $\mathcal{B}^{(r)}_A(X) (\exp_A(X) - 1)^r = X^r$, multiplicative addition
  of orders, and the binomial order-addition law
  $B_n^{(r+s)} = \sum_{k=0}^n \binom{n}{k} B_k^{(r)} B_{n-k}^{(s)}$;
* absolute summability and convergent complex generating series
  $\sum_{n=0}^\infty B_n^{(r)} \frac{z^n}{n!} = g(0, z)^r$ on $\|z\| < 2\pi$, together with the real
  generating series on $|t| < 2\pi$;
* Nörlund's Stirling--Bernoulli convolution identity
  $\sum_{k=j}^n \binom{n+r}{k+r} \genfrac{\{}{\}}{0pt}{}{k+r}{j+r} B_{n-k}^{(r)} =
  \frac{\binom{n+r}{r}}{\binom{j+r}{r}} \genfrac{\{}{\}}{0pt}{}{n}{j}$ and its $r = 1$ classical
  Bernoulli specialization.

## Main definitions

* `PaperLib.Bernoulli.higherOrder`: higher-order (Nörlund) Bernoulli numbers
  $B_n^{(r)} \in \mathbb{Q}$.
* `PaperLib.Bernoulli.higherOrderSeries`: formal exponential generating series
  $\mathcal{B}^{(r)}_A(X) \in A\llbracket X \rrbracket$ over any commutative
  $\mathbb{Q}$-algebra $A$.

## Main results

* `PaperLib.Bernoulli.higherOrder_def`, `PaperLib.Bernoulli.higherOrder_succ`,
  `PaperLib.Bernoulli.higherOrder_zero_left`, `PaperLib.Bernoulli.higherOrder_zero_right`,
  `PaperLib.Bernoulli.higherOrder_one_left`, `PaperLib.Bernoulli.higherOrder_one_right`,
  `PaperLib.Bernoulli.higherOrder_two_right`: defining recurrence, boundary specializations, and
  low-degree closed forms.
* `PaperLib.Bernoulli.higherOrderSeries_def`, `PaperLib.Bernoulli.coeff_higherOrderSeries`,
  `PaperLib.Bernoulli.constantCoeff_higherOrderSeries`,
  `PaperLib.Bernoulli.map_higherOrderSeries`, `PaperLib.Bernoulli.higherOrderSeries_eq_pow`,
  `PaperLib.Bernoulli.higherOrderSeries_mul_exp_sub_one_pow`,
  `PaperLib.Bernoulli.higherOrderSeries_add`, `PaperLib.Bernoulli.higherOrder_add`: formal
  exponential generating series properties, power factorization, annihilation identity, and
  order-addition convolution law.
* `PaperLib.Bernoulli.summable_norm_higherOrder_complex`,
  `PaperLib.Bernoulli.hasSum_higherOrder_complex`,
  `PaperLib.Bernoulli.tsum_higherOrder_complex`, `PaperLib.Bernoulli.hasSum_higherOrder_real`,
  `PaperLib.Bernoulli.tsum_higherOrder_real`,
  `PaperLib.Bernoulli.tsum_higherOrder_real_of_ne_zero`: absolutely convergent complex and real
  exponential generating series on $\|z\| < 2\pi$ and $|t| < 2\pi$.
* `PaperLib.Bernoulli.sum_choose_stirlingSecond_higherOrder`,
  `PaperLib.Bernoulli.sum_choose_stirlingSecond_bernoulli`: Nörlund's Stirling--Bernoulli
  convolution identity and its classical $r = 1$ corollary.

## References

* N. E. Nörlund, *Vorlesungen über Differenzenrechnung*, Die Grundlehren der mathematischen
  Wissenschaften, Vol. 13, Verlag von Julius Springer, Berlin, 1924, Ch. 6.
* L. Comtet, *Advanced Combinatorics*, Springer, 1974, `doi:10.1007/978-94-010-2196-8`.
* T. Arakawa, T. Ibukiyama, and M. Kaneko, *Bernoulli Numbers and Zeta Functions*, Springer, 2014,
  `doi:10.1007/978-4-431-54919-2`.
* K. Dilcher, *Sums of Products of Bernoulli Numbers*, J. Number Theory **60** (1996), 23–41,
  `doi:10.1006/jnth.1996.0110`.
* H. M. Srivastava, *Some formulas for the Bernoulli and Euler polynomials at rational arguments*,
  Math. Proc. Cambridge Philos. Soc. **129** (2000), 77–84, `doi:10.1017/s0305004100004412`.
* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][IrelandRosen1990]
  (1990), 2nd ed., Graduate Texts in Mathematics 84, Springer-Verlag, New York, Chapter 15
  (Bernoulli Numbers), `doi:10.1007/978-1-4757-2103-4`, ISBN 0-387-97329-X.
* R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics: A Foundation for Computer
  Science*, 2nd ed., Addison-Wesley, 1994, Chapters 6 and 7, ISBN 978-0-201-55802-9.
* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012] (2012), 2nd ed., Cambridge
  Studies in Advanced Mathematics, Vol. 49, Cambridge University Press, Ch. 1 and Ch. 5,
  ISBN 978-1-107-60262-5.
* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), 3rd ed., McGraw-Hill Book Company,
  Chapter 10, ISBN 0-07-100276-6.

## Tags

higher-order Bernoulli numbers, Norlund Bernoulli numbers, exponential generating series,
Stirling numbers of the second kind
-/

public section

open Finset PowerSeries
open Bernoulli (bernoulliGenKernel bernoulliGenKernel_of_ne_zero
  hasSum_aeval_bernoulli_mul_pow_div_factorial
  summable_norm_aeval_bernoulli_mul_pow_div_factorial)

namespace PaperLib.Bernoulli

/-! ### Higher-order Nörlund Bernoulli numbers -/

section HigherOrderNumbers

/-- Nörlund's higher-order (generalized) Bernoulli number $B_n^{(r)} \in \mathbb{Q}$ of order
$r \in \mathbb{N}$ and degree $n \in \mathbb{N}$, defined recursively by
$B_n^{(0)} = \delta_{n, 0}$ and
$B_n^{(r + 1)} = \sum_{k = 0}^n \binom{n}{k} B_k^{(r)} B_{n - k}$. -/
@[expose]
def higherOrder : ℕ → ℕ → ℚ
  | 0, n => if n = 0 then 1 else 0
  | r + 1, n => ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * higherOrder r k * bernoulli (n - k)

/-- Pattern-matching characterization of `PaperLib.Bernoulli.higherOrder`. -/
theorem higherOrder_def (r n : ℕ) :
    higherOrder r n =
      match r with
      | 0 => if n = 0 then 1 else 0
      | r + 1 =>
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * higherOrder r k * bernoulli (n - k) := by
  cases r <;> rfl

/-- Order-stepping binomial recurrence
$B_n^{(r + 1)} = \sum_{k = 0}^n \binom{n}{k} B_k^{(r)} B_{n - k}$. -/
theorem higherOrder_succ (r n : ℕ) :
    higherOrder (r + 1) n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * higherOrder r k * bernoulli (n - k) :=
  rfl

/-- Order-$0$ boundary specialization $B_n^{(0)} = \delta_{n, 0}$. -/
@[simp, grind =]
theorem higherOrder_zero_left (n : ℕ) : higherOrder 0 n = if n = 0 then 1 else 0 :=
  rfl

/-- Degree-$0$ evaluation $B_0^{(r)} = 1$ for every order $r \in \mathbb{N}$. -/
@[simp, grind =]
theorem higherOrder_zero_right (r : ℕ) : higherOrder r 0 = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [higherOrder_succ, ih]

/-- Order-$1$ recovery of the classical Bernoulli numbers: $B_n^{(1)} = B_n$. -/
@[simp, grind =]
theorem higherOrder_one_left (n : ℕ) : higherOrder 1 n = bernoulli n := by
  rw [higherOrder_succ, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    simp [hk0]
  · simp

/-- Closed formula $B_1^{(r)} = -\frac{r}{2}$ for degree $1$ and all $r \in \mathbb{N}$. -/
theorem higherOrder_one_right (r : ℕ) : higherOrder r 1 = -(r : ℚ) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [higherOrder_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, higherOrder_zero_right, Nat.sub_zero,
      bernoulli_one, Nat.choose_self, ih, Nat.sub_self, bernoulli_zero, mul_one, Nat.cast_add]
    ring

/-- Closed formula $B_2^{(r)} = \frac{r(3r - 1)}{12}$ for degree $2$ and all $r \in \mathbb{N}$. -/
theorem higherOrder_two_right (r : ℕ) : higherOrder r 2 = (r : ℚ) * (3 * (r : ℚ) - 1) / 12 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [higherOrder_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      show 2 - 1 = 1 from rfl]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, higherOrder_zero_right, Nat.sub_zero,
      bernoulli_two, Nat.choose_one_right, Nat.cast_ofNat, higherOrder_one_right, bernoulli_one,
      Nat.choose_self, ih, Nat.sub_self, bernoulli_zero, mul_one, Nat.cast_add]
    ring

end HigherOrderNumbers

/-! ### Formal exponential generating series and addition law -/

section FormalGeneratingSeries

private lemma div_factorial_mul_div_factorial_eq {n k : ℕ} (hk : k ≤ n) (a b : ℚ) :
    (a / (k.factorial : ℚ)) * (b / ((n - k).factorial : ℚ)) =
      ((n.choose k : ℚ) * a * b) / (n.factorial : ℚ) := by
  have hch : ((n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ)) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hfk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfnk : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hfk hfnk) hfn, ← hch]
  ring

/-- The formal exponential generating series
$\sum_{n = 0}^\infty \iota_A(B_n^{(r)} / n!) X^n \in A\llbracket X \rrbracket$ of the order-$r$
Nörlund Bernoulli numbers over a commutative $\mathbb{Q}$-algebra $A$. -/
@[expose]
def higherOrderSeries (A : Type*) [CommRing A] [Algebra ℚ A] (r : ℕ) : A⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ A (higherOrder r n / (n.factorial : ℚ))

section SeriesAPI

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Definitional unfolding of `PaperLib.Bernoulli.higherOrderSeries`. -/
theorem higherOrderSeries_def (r : ℕ) :
    higherOrderSeries A r =
      PowerSeries.mk fun n ↦ algebraMap ℚ A (higherOrder r n / (n.factorial : ℚ)) :=
  rfl

/-- Coefficient of $X^n$ in `PaperLib.Bernoulli.higherOrderSeries A r`. -/
@[simp, grind =]
theorem coeff_higherOrderSeries (r n : ℕ) :
    PowerSeries.coeff n (higherOrderSeries A r) =
      algebraMap ℚ A (higherOrder r n / (n.factorial : ℚ)) :=
  PowerSeries.coeff_mk _ _

/-- Constant term $[X^0]\mathcal{B}^{(r)}_A(X) = 1$ for every order $r \in \mathbb{N}$. -/
@[simp]
theorem constantCoeff_higherOrderSeries (r : ℕ) :
    PowerSeries.constantCoeff (higherOrderSeries A r) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_higherOrderSeries]
  simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `higherOrderSeries`. -/
@[simp]
theorem map_higherOrderSeries {B : Type*} [CommRing B] [Algebra ℚ B] (f : A →+* B) (r : ℕ) :
    PowerSeries.map f (higherOrderSeries A r) = higherOrderSeries B r := by
  ext n
  simp [RingHom.map_rat_algebraMap]

end SeriesAPI

/-- Formal power representation $\mathcal{B}^{(r)}_A(X) = (\mathcal{B}_A(X))^r$ in
$A\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra $A$. -/
theorem higherOrderSeries_eq_pow (A : Type*) [CommRing A] [Algebra ℚ A] (r : ℕ) :
    higherOrderSeries A r = bernoulliPowerSeries A ^ r := by
  induction r with
  | zero =>
    ext n
    cases n <;> simp
  | succ r ih =>
    rw [pow_succ, ← ih]
    ext n
    rw [coeff_higherOrderSeries, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k l ↦ PowerSeries.coeff k (higherOrderSeries A r) *
          PowerSeries.coeff l (bernoulliPowerSeries A)),
      higherOrder_succ, Finset.sum_div, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [coeff_higherOrderSeries, bernoulliPowerSeries, PowerSeries.coeff_mk, ← map_mul,
      div_factorial_mul_div_factorial_eq (Finset.mem_range_succ_iff.mp hk)]

/-- Formal annihilation identity
$\mathcal{B}^{(r)}_A(X) (\exp_A(X) - 1)^r = X^r$ in $A\llbracket X \rrbracket$ over any
commutative $\mathbb{Q}$-algebra $A$. -/
theorem higherOrderSeries_mul_exp_sub_one_pow (A : Type*) [CommRing A] [Algebra ℚ A] (r : ℕ) :
    higherOrderSeries A r * (PowerSeries.exp A - 1) ^ r = PowerSeries.X ^ r := by
  rw [higherOrderSeries_eq_pow, ← mul_pow, bernoulliPowerSeries_mul_exp_sub_one]

/-- Multiplicative order-addition law
$\mathcal{B}^{(r + s)}_A(X) = \mathcal{B}^{(r)}_A(X) \mathcal{B}^{(s)}_A(X)$ in
$A\llbracket X \rrbracket$. -/
theorem higherOrderSeries_add (A : Type*) [CommRing A] [Algebra ℚ A] (r s : ℕ) :
    higherOrderSeries A (r + s) = higherOrderSeries A r * higherOrderSeries A s := by
  rw [higherOrderSeries_eq_pow, higherOrderSeries_eq_pow, higherOrderSeries_eq_pow, pow_add]

/-- Binomial order-addition convolution law
$B_n^{(r + s)} = \sum_{k = 0}^n \binom{n}{k} B_k^{(r)} B_{n - k}^{(s)}$ for all
$r, s, n \in \mathbb{N}$. -/
theorem higherOrder_add (r s n : ℕ) :
    higherOrder (r + s) n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * higherOrder r k * higherOrder s (n - k) := by
  have hcoeff := congr_arg (PowerSeries.coeff n) (higherOrderSeries_add ℚ r s)
  rw [coeff_higherOrderSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ PowerSeries.coeff k (higherOrderSeries ℚ r) *
        PowerSeries.coeff l (higherOrderSeries ℚ s))] at hcoeff
  simp only [coeff_higherOrderSeries, Algebra.algebraMap_self, RingHom.id_apply] at hcoeff
  have hrhs : (∑ k ∈ Finset.range (n + 1),
      (higherOrder r k / (k.factorial : ℚ)) *
        (higherOrder s (n - k) / ((n - k).factorial : ℚ))) =
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℚ) * higherOrder r k * higherOrder s (n - k)) / (n.factorial : ℚ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k hk ↦
      div_factorial_mul_div_factorial_eq (Finset.mem_range_succ_iff.mp hk) _ _
  rw [hrhs] at hcoeff
  have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  exact (div_left_inj₀ hfn).mp hcoeff

end FormalGeneratingSeries

/-! ### Convergent complex and real exponential generating series -/

section AnalyticGeneratingSeries

private lemma aeval_zero_bernoulli_complex (n : ℕ) :
    Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli n) = (bernoulli n : ℂ) := by
  rw [← Polynomial.eval_map_algebraMap, Polynomial.eval_zero_map, Polynomial.bernoulli_eval_zero,
    eq_ratCast]

private lemma summable_norm_bernoulli_complex {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    Summable (fun n : ℕ ↦ ‖(bernoulli n : ℂ) * z ^ n / (n.factorial : ℂ)‖) := by
  simpa only [aeval_zero_bernoulli_complex] using
    summable_norm_aeval_bernoulli_mul_pow_div_factorial 0 hz

private lemma hasSum_bernoulli_complex {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (bernoulli n : ℂ) * z ^ n / (n.factorial : ℂ))
      (bernoulliGenKernel 0 z) := by
  simpa only [aeval_zero_bernoulli_complex] using
    hasSum_aeval_bernoulli_mul_pow_div_factorial 0 hz

private lemma higherOrder_complex_term_succ (r n : ℕ) (z : ℂ) :
    (higherOrder (r + 1) n : ℂ) * z ^ n / (n.factorial : ℂ) =
      ∑ k ∈ Finset.range (n + 1),
        ((higherOrder r k : ℂ) * z ^ k / (k.factorial : ℂ)) *
          ((bernoulli (n - k) : ℂ) * z ^ (n - k) / ((n - k).factorial : ℂ)) := by
  rw [higherOrder_succ, Rat.cast_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hpow : z ^ k * z ^ (n - k) = z ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hkle]
  have hch : ((n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ)) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkle
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfnk : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  push_cast
  rw [div_mul_div_comm, div_eq_div_iff hfn (mul_ne_zero hfk hfnk)]
  calc
    (n.choose k : ℂ) * (higherOrder r k : ℂ) * (bernoulli (n - k) : ℂ) * z ^ n *
        ((k.factorial : ℂ) * ((n - k).factorial : ℂ))
      = ((n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ)) *
          ((higherOrder r k : ℂ) * (bernoulli (n - k) : ℂ) * z ^ n) := by ring
    _ = (n.factorial : ℂ) * ((higherOrder r k : ℂ) * (bernoulli (n - k) : ℂ) *
          (z ^ k * z ^ (n - k))) := by rw [hch, hpow]
    _ = (higherOrder r k : ℂ) * z ^ k * ((bernoulli (n - k) : ℂ) * z ^ (n - k)) *
          (n.factorial : ℂ) := by ring

/-- Absolute summability of the complex exponential generating series
$\sum_{n = 0}^\infty B_n^{(r)} \frac{z^n}{n!}$ on the open disk $\|z\| < 2\pi$. -/
theorem summable_norm_higherOrder_complex (r : ℕ) {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    Summable (fun n : ℕ ↦ ‖(higherOrder r n : ℂ) * z ^ n / (n.factorial : ℂ)‖) := by
  induction r with
  | zero =>
    have h0 : (fun n : ℕ ↦ ‖(higherOrder 0 n : ℂ) * z ^ n / (n.factorial : ℂ)‖) =
        fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 := by
      ext n
      cases n <;> simp
    rw [h0]
    exact (hasSum_ite_eq 0 (1 : ℝ)).summable
  | succ r ih =>
    simp_rw [higherOrder_complex_term_succ]
    exact summable_norm_sum_mul_range_of_summable_norm
      (f := fun k : ℕ ↦ (higherOrder r k : ℂ) * z ^ k / (k.factorial : ℂ))
      (g := fun l : ℕ ↦ (bernoulli l : ℂ) * z ^ l / (l.factorial : ℂ))
      ih (summable_norm_bernoulli_complex hz)

/-- Convergent complex exponential generating series of the higher-order Bernoulli numbers on the
open disk $\|z\| < 2\pi$: $\sum_{n = 0}^\infty B_n^{(r)} \frac{z^n}{n!} = g(0, z)^r$. -/
theorem hasSum_higherOrder_complex (r : ℕ) {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (higherOrder r n : ℂ) * z ^ n / (n.factorial : ℂ))
      ((bernoulliGenKernel 0 z) ^ r) := by
  induction r with
  | zero =>
    have h0 : (fun n : ℕ ↦ (higherOrder 0 n : ℂ) * z ^ n / (n.factorial : ℂ)) =
        fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 0 := by
      ext n
      cases n <;> simp
    rw [h0, pow_zero]
    exact hasSum_ite_eq 0 (1 : ℂ)
  | succ r ih =>
    simp_rw [higherOrder_complex_term_succ]
    have hprod := hasSum_sum_range_mul_of_summable_norm
      (f := fun k : ℕ ↦ (higherOrder r k : ℂ) * z ^ k / (k.factorial : ℂ))
      (g := fun l : ℕ ↦ (bernoulli l : ℂ) * z ^ l / (l.factorial : ℂ))
      (summable_norm_higherOrder_complex r hz) (summable_norm_bernoulli_complex hz)
    rwa [ih.tsum_eq, (hasSum_bernoulli_complex hz).tsum_eq, ← pow_succ] at hprod

/-- `tsum` evaluation of the complex exponential generating series
$\sum_{n = 0}^\infty B_n^{(r)} \frac{z^n}{n!} = g(0, z)^r$ on $\|z\| < 2\pi$. -/
theorem tsum_higherOrder_complex (r : ℕ) {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    (∑' n : ℕ, (higherOrder r n : ℂ) * z ^ n / (n.factorial : ℂ)) =
      (bernoulliGenKernel 0 z) ^ r :=
  (hasSum_higherOrder_complex r hz).tsum_eq

/-- Convergent real exponential generating series of the higher-order Bernoulli numbers on
$(-2\pi, 2\pi)$: $\sum_{n = 0}^\infty B_n^{(r)} \frac{t^n}{n!}$ equals $1$ at $t = 0$ and
$\bigl(\frac{t}{e^t - 1}\bigr)^r$ for $t \ne 0$. -/
theorem hasSum_higherOrder_real (r : ℕ) {t : ℝ} (ht : |t| < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (higherOrder r n : ℝ) * t ^ n / (n.factorial : ℝ))
      (if t = 0 then 1 else (t / (Real.exp t - 1)) ^ r) := by
  have hz : ‖(t : ℂ)‖ < 2 * Real.pi := by simpa [Complex.norm_real] using ht
  have hre := Complex.hasSum_re (hasSum_higherOrder_complex r hz)
  refine (hre.congr_fun fun n ↦ ?_).trans_eq ?_
  · have hterm : (higherOrder r n : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) =
        (((higherOrder r n : ℝ) * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hterm, Complex.ofReal_re]
  · by_cases ht0 : t = 0
    · subst ht0
      simp
    · simp only [ht0, ↓reduceIte]
      have hzc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      rw [bernoulliGenKernel_of_ne_zero 0 hzc, zero_mul, Complex.exp_zero, mul_one,
        ← Complex.ofReal_exp]
      have hval : ((t : ℂ) / ((Real.exp t : ℂ) - 1)) ^ r =
          (((t / (Real.exp t - 1)) ^ r : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hval, Complex.ofReal_re]

/-- `tsum` evaluation of the real exponential generating series of `PaperLib.Bernoulli.higherOrder`
on $|t| < 2\pi$. -/
theorem tsum_higherOrder_real (r : ℕ) {t : ℝ} (ht : |t| < 2 * Real.pi) :
    (∑' n : ℕ, (higherOrder r n : ℝ) * t ^ n / (n.factorial : ℝ)) =
      if t = 0 then 1 else (t / (Real.exp t - 1)) ^ r :=
  (hasSum_higherOrder_real r ht).tsum_eq

/-- For every nonzero real number $t$ with $|t| < 2\pi$,
$\sum_{n = 0}^\infty B_n^{(r)} \frac{t^n}{n!} = \bigl(\frac{t}{e^t - 1}\bigr)^r$. -/
theorem tsum_higherOrder_real_of_ne_zero (r : ℕ) {t : ℝ} (ht0 : t ≠ 0)
    (ht : |t| < 2 * Real.pi) :
    (∑' n : ℕ, (higherOrder r n : ℝ) * t ^ n / (n.factorial : ℝ)) =
      (t / (Real.exp t - 1)) ^ r := by
  simpa [ht0] using tsum_higherOrder_real r ht

end AnalyticGeneratingSeries

/-! ### Nörlund's Stirling–Bernoulli convolution identity -/

section StirlingBernoulliConvolution

private lemma sum_range_add_choose_stirlingSecond_higherOrder (n j r : ℕ) :
    (∑ m ∈ Finset.range (n + r + 1),
      ((n + r).choose m : ℚ) * (m.stirlingSecond (j + r) : ℚ) * higherOrder r (n + r - m)) =
    ∑ k ∈ Finset.Icc j n,
      ((n + r).choose (k + r) : ℚ) * ((k + r).stirlingSecond (j + r) : ℚ) *
        higherOrder r (n - k) := by
  have hsub : Finset.Icc (j + r) (n + r) ⊆ Finset.range (n + r + 1) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_bij (fun m _ ↦ m - r) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ h ↦ ?_)
      (fun k hk ↦ ⟨k + r, ?_, Nat.add_sub_cancel k r⟩) (fun m hm ↦ ?_)
    · rw [Finset.mem_Icc] at hm ⊢
      omega
    · rw [Finset.mem_Icc] at hm₁ hm₂
      omega
    · rw [Finset.mem_Icc] at hk ⊢
      omega
    · rw [Finset.mem_Icc] at hm
      have hmr : m - r + r = m := Nat.sub_add_cancel (by omega)
      have hsub_eq : n + r - m = n - (m - r) := by omega
      rw [hmr, hsub_eq]
  · intro m hm hnot
    rw [Finset.mem_range] at hm
    rw [Finset.mem_Icc] at hnot
    have hlt : m < j + r := by omega
    simp [Nat.stirlingSecond_eq_zero_of_lt hlt]

private lemma choose_add_mul_factorial_eq_add_factorial (m r : ℕ) :
    (((m + r).choose r : ℚ) * (r.factorial : ℚ) * (m.factorial : ℚ)) =
      ((m + r).factorial : ℚ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r m)
  rw [Nat.add_sub_cancel_right] at h
  exact_mod_cast h

/-- Nörlund's Stirling--Bernoulli convolution identity:
$\sum_{k = j}^n \binom{n + r}{k + r} \genfrac{\{}{\}}{0pt}{}{k + r}{j + r} B_{n - k}^{(r)} =
\frac{\binom{n + r}{r}}{\binom{j + r}{r}} \genfrac{\{}{\}}{0pt}{}{n}{j}$ for all
$n, j, r \in \mathbb{N}$. -/
theorem sum_choose_stirlingSecond_higherOrder (n j r : ℕ) :
    ∑ k ∈ Finset.Icc j n,
      ((n + r).choose (k + r) : ℚ) * ((k + r).stirlingSecond (j + r) : ℚ) * higherOrder r (n - k) =
    (((n + r).choose r : ℚ) / ((j + r).choose r : ℚ)) * (n.stirlingSecond j : ℚ) := by
  -- Step 1: Multiply `(e^X - 1)^(j+r)` by `higherOrderSeries ℚ r` to cancel `r` factors.
  have hps :
      (((j + r).factorial : ℚ) • PowerSeries.stirlingSecondPow ℚ (j + r)) * higherOrderSeries ℚ r =
        PowerSeries.X ^ r * ((j.factorial : ℚ) • PowerSeries.stirlingSecondPow ℚ j) := by
    rw [mul_comm, ← PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, add_comm j r,
      pow_add, ← mul_assoc, higherOrderSeries_mul_exp_sub_one_pow,
      PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow]
  -- Step 2: Extract `[X^(n+r)]` and shift the nonzero summation index from `m ≥ j + r` to `k ≥ j`.
  have hcoeff := congr_arg (PowerSeries.coeff (n + r)) hps
  rw [smul_mul_assoc, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul,
    PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondPow, smul_eq_mul, smul_eq_mul,
    Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun m l ↦ PowerSeries.coeff m (PowerSeries.stirlingSecondPow ℚ (j + r)) *
        PowerSeries.coeff l (higherOrderSeries ℚ r))] at hcoeff
  simp only [PowerSeries.coeff_stirlingSecondPow, coeff_higherOrderSeries,
    Algebra.algebraMap_self, RingHom.id_apply] at hcoeff
  have hsum_div :
      (∑ m ∈ Finset.range (n + r + 1),
        ((m.stirlingSecond (j + r) : ℚ) / (m.factorial : ℚ)) *
          (higherOrder r (n + r - m) / ((n + r - m).factorial : ℚ))) =
      (∑ m ∈ Finset.range (n + r + 1),
        ((n + r).choose m : ℚ) * (m.stirlingSecond (j + r) : ℚ) * higherOrder r (n + r - m)) /
        ((n + r).factorial : ℚ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun m hm ↦
      div_factorial_mul_div_factorial_eq (Finset.mem_range_succ_iff.mp hm) _ _
  rw [hsum_div, sum_range_add_choose_stirlingSecond_higherOrder] at hcoeff
  -- Step 3: Clear factorials in favor of `choose (n + r) r / choose (j + r) r`.
  have hfnr : ((n + r).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (n + r).factorial_ne_zero
  have hfjr : ((j + r).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (j + r).factorial_ne_zero
  have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hfr : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hch_jr : ((j + r).choose r : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left r j)).ne'
  set S : ℚ := ∑ k ∈ Finset.Icc j n,
    ((n + r).choose (k + r) : ℚ) * ((k + r).stirlingSecond (j + r) : ℚ) * higherOrder r (n - k)
  have hS : S = ((n + r).factorial : ℚ) / ((j + r).factorial : ℚ) *
      ((j.factorial : ℚ) * ((n.stirlingSecond j : ℚ) / (n.factorial : ℚ))) := by
    have hmul := congr_arg
      (fun q : ℚ ↦ ((n + r).factorial : ℚ) / ((j + r).factorial : ℚ) * q) hcoeff
    field_simp at hmul ⊢
    linarith
  rw [hS, ← choose_add_mul_factorial_eq_add_factorial n r,
    ← choose_add_mul_factorial_eq_add_factorial j r]
  field_simp

/-- Classical $r = 1$ Stirling--Bernoulli convolution identity:
$\sum_{k = j}^n \binom{n + 1}{k + 1} \genfrac{\{}{\}}{0pt}{}{k + 1}{j + 1} B_{n - k} =
\frac{n + 1}{j + 1} \genfrac{\{}{\}}{0pt}{}{n}{j}$. -/
theorem sum_choose_stirlingSecond_bernoulli (n j : ℕ) :
    ∑ k ∈ Finset.Icc j n,
      ((n + 1).choose (k + 1) : ℚ) * ((k + 1).stirlingSecond (j + 1) : ℚ) * bernoulli (n - k) =
    ((n + 1 : ℚ) / (j + 1 : ℚ)) * (n.stirlingSecond j : ℚ) := by
  simpa [higherOrder_one_left] using sum_choose_stirlingSecond_higherOrder n j 1

end StirlingBernoulliConvolution

example : higherOrder 2 2 = 5 / 6 := by
  rw [higherOrder_two_right]
  norm_num

example :
    ∑ k ∈ Finset.Icc 1 2,
      ((2 + 2).choose (k + 2) : ℚ) * ((k + 2).stirlingSecond (1 + 2) : ℚ) * higherOrder 2 (2 - k) =
    (((2 + 2).choose 2 : ℚ) / ((1 + 2).choose 2 : ℚ)) * ((2 : ℕ).stirlingSecond 1 : ℚ) :=
  sum_choose_stirlingSecond_higherOrder 2 1 2

end PaperLib.Bernoulli
