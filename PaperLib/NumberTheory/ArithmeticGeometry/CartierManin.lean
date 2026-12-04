module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Superelliptic Cartier--Manin Matrices and Binomial Congruences

Explicit Cartier--Manin matrices for superelliptic curves over prime fields $\mathbb{F}_p$,
together with three closed-form coefficient ratio theorems used in computing crystalline and
Cartier actions on regular differentials:

1. **Superelliptic Cartier--Manin matrices**: `Polynomial.cartierManinMatrix` packages the
   $g \times g$ matrix $((f^m)_{(i+1)p - (j+1)})_{0 \le i, j < g}$ over `ZMod p`.
2. **Binomial even-genus hyperelliptic curves**: for even $g \ge 2$, prime $p \equiv 1 \pmod{4g}$,
   $m = (p - 1) / 2$, and $c \in \mathbb{F}_p^\times$, the Cartier--Manin matrix of
   $f(X) = X^{2g+1} + c X$ is diagonal and invertible, and the product of its even-index diagonal
   entries equals $c^{(p-1)/4}$ times the product of its odd-index diagonal entries.
3. **Genus-2 palindromic curves**: for a prime $p = 4m + 1$ and any $a \in \mathbb{F}_p$, the
   polynomial $f(X) = X^5 + (a - 7) X^3 + 4(3 - a) X$ satisfies
   $(f^{2m})_{4m} = (a - 3)^m (f^{2m})_{8m}$ in $\mathbb{F}_p$.
4. **Prime $p = 6m + 1$ binomial congruences and bielliptic Picard curves**: a factorial ratio
   congruence modulo $p = 6m + 1$, the resulting binomial product congruence, a Vandermonde--Taylor
   polynomial identity in $\mathbb{F}_p[X]$, and the bielliptic Picard coefficient ratio
   $(f^{4m})_{6m} = (16 c (a^2 - 4c))^m (f^{2m})_{6m}$ for $f(X) = X^4 + a X^2 + c$.

## Main declarations

- `Polynomial.cartierManinMatrix`, `Polynomial.cartierManinMatrix_def`,
  `Polynomial.cartierManinMatrix_apply`: superelliptic Cartier--Manin matrix over `ZMod p`.
- `Polynomial.binomialHyperelliptic_pow_eq`,
  `Polynomial.cartierManinMatrix_binomial_eq_zero_of_ne`,
  `Polynomial.cartierManinMatrix_binomial_diag`,
  `Polynomial.det_cartierManinMatrix_binomial_ne_zero`,
  `Polynomial.cartierManinMatrix_binomial_even_odd_ratio`: diagonal structure, invertibility, and
  alternating diagonal product ratio for $f(X) = X^{2g+1} + c X$.
- `Polynomial.four_pow_eq_neg_one_pow_of_four_mul_add_one`,
  `Polynomial.coeff_palindromic_genus2_cartierManin`: palindromic genus-2 coefficient ratio for
  $p = 4m + 1$.
- `Polynomial.factorial_ratio_mod_six_mul_add_one`,
  `Polynomial.choose_mul_choose_congr_mod_six_mul_add_one`,
  `Polynomial.picard_vandermonde_taylor_poly_eq`,
  `Polynomial.coeff_bielliptic_picard_cartierManin`: prime $p = 6m + 1$ factorial/binomial
  congruences, Vandermonde--Taylor polynomial identity, and bielliptic Picard coefficient ratio.
- `Polynomial.cartierManinMatrix_binomial_p17_witness`,
  `Polynomial.coeff_palindromic_genus2_p5_witness`,
  `Polynomial.coeff_bielliptic_picard_p7_witness`,
  `Polynomial.coeff_bielliptic_picard_p13_witness`: concrete prime-field witnesses.
-/

@[expose] public section

namespace Polynomial

section Definition

/-- The `g × g` superelliptic Cartier--Manin matrix of `f : (ZMod p)[X]` with power `m`,
whose `(i, j)` entry is the coefficient of `X ^ ((i + 1) * p - (j + 1))` in `f ^ m`. -/
noncomputable def cartierManinMatrix (p m g : ℕ) (f : (ZMod p)[X]) :
    Matrix (Fin g) (Fin g) (ZMod p) :=
  Matrix.of fun i j ↦ (f ^ m).coeff ((i.1 + 1) * p - (j.1 + 1))

/-- Definitional expansion of `Polynomial.cartierManinMatrix`. -/
theorem cartierManinMatrix_def (p m g : ℕ) (f : (ZMod p)[X]) :
    cartierManinMatrix p m g f =
      Matrix.of fun i j ↦ (f ^ m).coeff ((i.1 + 1) * p - (j.1 + 1)) :=
  rfl

@[simp, grind =]
theorem cartierManinMatrix_apply (p m g : ℕ) (f : (ZMod p)[X]) (i j : Fin g) :
    cartierManinMatrix p m g f i j = (f ^ m).coeff ((i.1 + 1) * p - (j.1 + 1)) :=
  rfl

end Definition

section BinomialEvenGenus

/-- Binomial expansion of `(X ^ (2 * g + 1) + C c * X) ^ m` over `ZMod p`. -/
theorem binomialHyperelliptic_pow_eq (p m g : ℕ) (c : ZMod p) :
    (X ^ (2 * g + 1) + C c * X) ^ m =
      ∑ j ∈ Finset.range (m + 1),
        C ((m.choose j : ZMod p) * c ^ (m - j)) * X ^ (2 * g * j + m) := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : (2 * g + 1) * j + (m - j) = 2 * g * j + m := by
    rw [show (2 * g + 1) * j + (m - j) = 2 * g * j + (j + (m - j)) by ring,
      Nat.add_sub_cancel' hjm]
  calc
    (X ^ (2 * g + 1)) ^ j * (C c * X) ^ (m - j) * (m.choose j : (ZMod p)[X])
      = (C (m.choose j : ZMod p) * C (c ^ (m - j))) *
          (X ^ ((2 * g + 1) * j) * X ^ (m - j)) := by
        rw [mul_pow, ← pow_mul, ← map_pow, map_natCast]; ring
    _ = C ((m.choose j : ZMod p) * c ^ (m - j)) * X ^ (2 * g * j + m) := by
        rw [← map_mul, ← pow_add, hpow]

private lemma choose_cast_zmod_ne_zero {p m q : ℕ} [Fact p.Prime] (hq : q ≤ m) (hm : m < p) :
    (m.choose q : ZMod p) ≠ 0 := by
  intro hzero
  have hdvd : p ∣ m.choose q := (ZMod.natCast_eq_zero_iff (m.choose q) p).mp hzero
  have hp_dvd_fac : p ∣ m.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  have hle : p ≤ m := (Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp hp_dvd_fac
  omega

/-- Off-diagonal entries of the Cartier--Manin matrix of `X ^ (2 * g + 1) + C c * X` vanish
when `4 * g ∣ p - 1` and `m = (p - 1) / 2`. -/
theorem cartierManinMatrix_binomial_eq_zero_of_ne {p g : ℕ} [Fact p.Prime]
    (hp : 4 * g ∣ p - 1) (c : ZMod p) {i j : Fin g} (hij : i ≠ j) :
    cartierManinMatrix p ((p - 1) / 2) g (X ^ (2 * g + 1) + C c * X) i j = 0 := by
  set m := (p - 1) / 2
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases hp with ⟨r, hr⟩
  have hm_eq : m = 2 * g * r := by
    have hmul : p - 1 = 2 * (2 * g * r) := by rw [hr]; ring
    exact (congr_arg (· / 2) hmul).trans (Nat.mul_div_right _ (by norm_num))
  have hp_mod : p = 2 * m + 1 := by
    have : p - 1 = 2 * m := by rw [hr, hm_eq]; ring
    omega
  rw [cartierManinMatrix_apply, binomialHyperelliptic_pow_eq]
  change (lcoeff (ZMod p) ((i.1 + 1) * p - (j.1 + 1))) _ = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  change (C ((m.choose k : ZMod p) * c ^ (m - k)) * X ^ (2 * g * k + m)).coeff
    ((i.1 + 1) * p - (j.1 + 1)) = 0
  rw [coeff_C_mul_X_pow]
  refine ite_eq_right fun heq ↦ False.elim ?_
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hr; omega
  have hp_gt_g : g < p := by
    have : 4 * g ≤ 4 * g * r := Nat.le_mul_of_pos_right _ hr_pos
    omega
  have hmod1 : ((i.1 + 1) * p - (j.1 + 1)) + (j.1 + 1) = (i.1 + 1) * p :=
    Nat.sub_add_cancel (le_trans (by omega : j.1 + 1 ≤ p)
      (Nat.le_mul_of_pos_left p (Nat.succ_pos i.1)))
  have hlin : 2 * g * k + 2 * g * r + (j.1 + 1) =
      (i.1 + 1) * (2 * (2 * g * r)) + (i.1 + 1) := by
    rw [← hm_eq, ← heq, hmod1, hp_mod]; ring
  have hL : (2 * g * k + 2 * g * r + (j.1 + 1)) % (2 * g) = (j.1 + 1) % (2 * g) := by
    rw [show 2 * g * k + 2 * g * r + (j.1 + 1) = (j.1 + 1) + (2 * g) * (k + r) by ring,
      Nat.add_mul_mod_self_left]
  have hR : ((i.1 + 1) * (2 * (2 * g * r)) + (i.1 + 1)) % (2 * g) = (i.1 + 1) % (2 * g) := by
    rw [show (i.1 + 1) * (2 * (2 * g * r)) + (i.1 + 1) =
      (i.1 + 1) + (2 * g) * ((i.1 + 1) * (2 * r)) by ring, Nat.add_mul_mod_self_left]
  have hmod_eq : (j.1 + 1) % (2 * g) = (i.1 + 1) % (2 * g) := by rw [← hL, ← hR, hlin]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq
  exact hij (Fin.ext (by omega))

/-- Diagonal entries of the Cartier--Manin matrix of `X ^ (2 * g + 1) + C c * X` when
`4 * g ∣ p - 1`, `m = (p - 1) / 2`, and `c ≠ 0`. -/
theorem cartierManinMatrix_binomial_diag {p g : ℕ} [Fact p.Prime]
    (hp : 4 * g ∣ p - 1) {c : ZMod p} (hc : c ≠ 0) (k : Fin g) :
    let m := (p - 1) / 2
    let q := (2 * k.1 + 1) * m / (2 * g)
    2 * g ∣ (2 * k.1 + 1) * m ∧ q ≤ m ∧
      cartierManinMatrix p m g (X ^ (2 * g + 1) + C c * X) k k =
        (m.choose q : ZMod p) * c ^ (m - q) ∧
      cartierManinMatrix p m g (X ^ (2 * g + 1) + C c * X) k k ≠ 0 := by
  intro m q
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 k
  rcases hp with ⟨r, hr⟩
  have hm_eq : m = 2 * g * r := by
    have hmul : p - 1 = 2 * (2 * g * r) := by rw [hr]; ring
    exact (congr_arg (· / 2) hmul).trans (Nat.mul_div_right _ (by norm_num))
  have hp1 : p = 2 * m + 1 := by
    have : p - 1 = 2 * m := by rw [hr, hm_eq]; ring
    omega
  have hq_eq : q = (2 * k.1 + 1) * r := by
    have hmul : (2 * k.1 + 1) * m = 2 * g * ((2 * k.1 + 1) * r) := by rw [hm_eq]; ring
    exact (congr_arg (· / (2 * g)) hmul).trans (Nat.mul_div_right _ (by omega))
  have hdvd : 2 * g ∣ (2 * k.1 + 1) * m := ⟨(2 * k.1 + 1) * r, by rw [hm_eq]; ring⟩
  have hq_le : q ≤ m := by rw [hq_eq, hm_eq]; exact Nat.mul_le_mul_right r (by omega)
  have hcoeff : cartierManinMatrix p m g (X ^ (2 * g + 1) + C c * X) k k =
      (m.choose q : ZMod p) * c ^ (m - q) := by
    rw [cartierManinMatrix_apply, binomialHyperelliptic_pow_eq]
    have hidx : (k.1 + 1) * p - (k.1 + 1) = 2 * g * q + m := by
      have h1 : (k.1 + 1) * p - (k.1 + 1) = (k.1 + 1) * (2 * m) := by
        rw [hp1, mul_add, mul_one, Nat.add_sub_cancel]
      rw [h1, hq_eq, hm_eq]; ring
    rw [hidx]
    change (lcoeff (ZMod p) (2 * g * q + m)) _ = _
    rw [map_sum, Finset.sum_eq_single q]
    · change (C ((m.choose q : ZMod p) * c ^ (m - q)) * X ^ (2 * g * q + m)).coeff
        (2 * g * q + m) = _
      rw [coeff_C_mul_X_pow]; simp
    · intro j _ hjq
      change (C ((m.choose j : ZMod p) * c ^ (m - j)) * X ^ (2 * g * j + m)).coeff
        (2 * g * q + m) = 0
      rw [coeff_C_mul_X_pow]
      exact ite_eq_right fun heq ↦
        False.elim (hjq (Nat.eq_of_mul_eq_mul_left (by omega) (by omega : 2 * g * j = 2 * g * q)))
    · intro hq_not
      exact False.elim (hq_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hq_le)))
  exact ⟨hdvd, hq_le, hcoeff, by
    rw [hcoeff]; exact mul_ne_zero (choose_cast_zmod_ne_zero hq_le (by omega)) (pow_ne_zero _ hc)⟩

/-- The Cartier--Manin matrix of `X ^ (2 * g + 1) + C c * X` has nonzero determinant when
`4 * g ∣ p - 1`, `m = (p - 1) / 2`, and `c ≠ 0`. -/
theorem det_cartierManinMatrix_binomial_ne_zero {p g : ℕ} [Fact p.Prime]
    (hp : 4 * g ∣ p - 1) {c : ZMod p} (hc : c ≠ 0) :
    (cartierManinMatrix p ((p - 1) / 2) g (X ^ (2 * g + 1) + C c * X)).det ≠ 0 := by
  set M := cartierManinMatrix p ((p - 1) / 2) g (X ^ (2 * g + 1) + C c * X)
  have hdiag : M = Matrix.diagonal fun k ↦ M k k := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact cartierManinMatrix_binomial_eq_zero_of_ne hp c hij
  rw [hdiag, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ (cartierManinMatrix_binomial_diag hp hc k).2.2.2

/-- Alternating diagonal product ratio for the binomial even-genus hyperelliptic Cartier--Manin
matrix: letting `oddProd` be the product of diagonal entries at indices `2 * j` (corresponding to
odd-numbered differentials `ω_{2j+1}`) and `evenProd` the product at indices `2 * j + 1`, we have
`evenProd ≠ 0`, `oddProd = c ^ ((p - 1) / 4) * evenProd`, and
`oddProd / evenProd = c ^ ((p - 1) / 4)`. -/
theorem cartierManinMatrix_binomial_even_odd_ratio {p g : ℕ} [Fact p.Prime]
    (hg : 2 ≤ g) (hge : Even g) (hp : 4 * g ∣ p - 1) {c : ZMod p} (hc : c ≠ 0) :
    let m := (p - 1) / 2
    let f : (ZMod p)[X] := X ^ (2 * g + 1) + C c * X
    let oddProd : ZMod p :=
      ∏ j : Fin (g / 2),
        cartierManinMatrix p m g f ⟨2 * j.1, by omega⟩ ⟨2 * j.1, by omega⟩
    let evenProd : ZMod p :=
      ∏ j : Fin (g / 2),
        cartierManinMatrix p m g f ⟨2 * j.1 + 1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩
    evenProd ≠ 0 ∧ oddProd = c ^ ((p - 1) / 4) * evenProd ∧
      oddProd / evenProd = c ^ ((p - 1) / 4) := by
  intro m f oddProd evenProd
  rcases hge with ⟨h, rfl⟩
  have hh_ge1 : 1 ≤ h := by omega
  rcases hp with ⟨r, hr⟩
  have hm_eq : m = 4 * h * r := by
    have hmul : p - 1 = 2 * (4 * h * r) := by rw [hr]; ring
    exact (congr_arg (· / 2) hmul).trans (Nat.mul_div_right _ (by norm_num))
  have hdiv4 : (p - 1) / 4 = 2 * h * r := by
    have hmul : p - 1 = 4 * (2 * h * r) := by rw [hr]; ring
    exact (congr_arg (· / 4) hmul).trans (Nat.mul_div_right _ (by norm_num))
  have heven_ne : evenProd ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      (cartierManinMatrix_binomial_diag ⟨r, hr⟩ hc ⟨2 * j.1 + 1, by omega⟩).2.2.2
  have hodd_eq : oddProd =
      (∏ j : Fin ((h + h) / 2), (m.choose ((4 * j.1 + 1) * r) : ZMod p)) *
      (∏ j : Fin ((h + h) / 2), c ^ (m - (4 * j.1 + 1) * r)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hq : (2 * (2 * j.1) + 1) * m / (2 * (h + h)) = (4 * j.1 + 1) * r := by
      have hmul : (2 * (2 * j.1) + 1) * m = 2 * (h + h) * ((4 * j.1 + 1) * r) := by
        rw [hm_eq]; ring
      rw [hmul, Nat.mul_div_right _ (by omega)]
    change cartierManinMatrix p m (h + h) f ⟨2 * j.1, by omega⟩ ⟨2 * j.1, by omega⟩ = _
    rw [← hq]
    exact (cartierManinMatrix_binomial_diag ⟨r, hr⟩ hc ⟨2 * j.1, by omega⟩).2.2.1
  have heven_eq : evenProd =
      (∏ j : Fin ((h + h) / 2), (m.choose ((4 * j.1 + 3) * r) : ZMod p)) *
      (∏ j : Fin ((h + h) / 2), c ^ (m - (4 * j.1 + 3) * r)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hq : (2 * (2 * j.1 + 1) + 1) * m / (2 * (h + h)) = (4 * j.1 + 3) * r := by
      have hmul : (2 * (2 * j.1 + 1) + 1) * m = 2 * (h + h) * ((4 * j.1 + 3) * r) := by
        rw [hm_eq]; ring
      rw [hmul, Nat.mul_div_right _ (by omega)]
    change cartierManinMatrix p m (h + h) f ⟨2 * j.1 + 1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ = _
    rw [← hq]
    exact (cartierManinMatrix_binomial_diag ⟨r, hr⟩ hc ⟨2 * j.1 + 1, by omega⟩).2.2.1
  have hbinom_eq :
      (∏ j : Fin ((h + h) / 2), (m.choose ((4 * j.1 + 1) * r) : ZMod p)) =
      (∏ j : Fin ((h + h) / 2), (m.choose ((4 * j.1 + 3) * r) : ZMod p)) := by
    refine Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ ?_
    have hrev : (Fin.revPerm j).1 = h - 1 - j.1 := by simp [Fin.revPerm, Fin.val_rev]; omega
    rw [hrev]
    have hle : (4 * j.1 + 1) * r ≤ m := by rw [hm_eq]; exact Nat.mul_le_mul_right r (by omega)
    have hsymm : m - (4 * j.1 + 1) * r = (4 * (h - 1 - j.1) + 3) * r := by
      have h2 : (4 * (h - 1 - j.1) + 3) * r + (4 * j.1 + 1) * r = 4 * h * r := by
        rw [← add_mul, show 4 * (h - 1 - j.1) + 3 + (4 * j.1 + 1) = 4 * h by omega]
      omega
    rw [← Nat.choose_symm hle, hsymm]
  have hpow_eq :
      (∏ j : Fin ((h + h) / 2), c ^ (m - (4 * j.1 + 1) * r)) =
      c ^ ((p - 1) / 4) * (∏ j : Fin ((h + h) / 2), c ^ (m - (4 * j.1 + 3) * r)) := by
    have hstep : ∀ j : Fin ((h + h) / 2),
        c ^ (m - (4 * j.1 + 1) * r) = c ^ (2 * r) * c ^ (m - (4 * j.1 + 3) * r) := fun j ↦ by
      rw [← pow_add]; congr 1
      have hle : (4 * j.1 + 3) * r ≤ m := by rw [hm_eq]; exact Nat.mul_le_mul_right r (by omega)
      have hdiff : (4 * j.1 + 3) * r = (4 * j.1 + 1) * r + 2 * r := by ring
      omega
    calc
      (∏ j : Fin ((h + h) / 2), c ^ (m - (4 * j.1 + 1) * r))
        = (∏ _j : Fin ((h + h) / 2), c ^ (2 * r)) *
            (∏ j : Fin ((h + h) / 2), c ^ (m - (4 * j.1 + 3) * r)) := by
          rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ hstep j
      _ = c ^ ((p - 1) / 4) * (∏ j : Fin ((h + h) / 2), c ^ (m - (4 * j.1 + 3) * r)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
            show 2 * r * ((h + h) / 2) = (p - 1) / 4 by
              rw [show (h + h) / 2 = h by omega, hdiv4]; ring]
  have hmul_eq : oddProd = c ^ ((p - 1) / 4) * evenProd := by
    rw [hodd_eq, heven_eq, hbinom_eq, hpow_eq]; ring
  exact ⟨heven_ne, hmul_eq, by rw [hmul_eq, mul_div_cancel_right₀ _ heven_ne]⟩

end BinomialEvenGenus

section PalindromicGenus2

/-- For a prime `p = 4 * m + 1`, `(4 : ZMod p) ^ m = (-1 : ZMod p) ^ m` (equivalently
`(-4) ^ m = 1`, reflecting the quadratic character of `2` modulo `p`). -/
theorem four_pow_eq_neg_one_pow_of_four_mul_add_one {p m : ℕ} [Fact p.Prime]
    (hp : p = 4 * m + 1) : (4 : ZMod p) ^ m = (-1 : ZMod p) ^ m := by
  have hp_ne2 : p ≠ 2 := by omega
  have heuler : (legendreSym p 2 : ZMod p) = (2 : ZMod p) ^ (p / 2) := by
    simpa [Int.cast_ofNat] using (legendreSym.eq_pow p (2 : ℤ))
  have h4pow : (4 : ZMod p) ^ m = (2 : ZMod p) ^ (2 * m) := by rw [pow_mul]; norm_num
  rw [h4pow, show 2 * m = p / 2 by omega, ← heuler, legendreSym.at_two hp_ne2]
  have hodd : p % 2 ≠ 0 := by omega
  rcases (by omega : p % 8 = 1 ∨ p % 8 = 5) with h1 | h5
  · rw [ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right (fun h ↦ False.elim (hodd h)), h1,
      (show Even m from ⟨m / 2, by omega⟩).neg_one_pow]
    norm_num
  · rw [ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right (fun h ↦ False.elim (hodd h)), h5,
      (show Odd m from ⟨m / 2, by omega⟩).neg_one_pow]
    norm_num

/-- For a prime `p = 4 * m + 1` and `f = X ^ 5 + C (a - 7) * X ^ 3 + C (4 * (3 - a)) * X`,
the genus-2 Cartier--Manin coefficients satisfy
`(f ^ (2 * m)).coeff (4 * m) = (a - 3) ^ m * (f ^ (2 * m)).coeff (8 * m)`. -/
theorem coeff_palindromic_genus2_cartierManin {p m : ℕ} [Fact p.Prime]
    (hp : p = 4 * m + 1) (a : ZMod p) :
    let f : (ZMod p)[X] := X ^ 5 + C (a - 7) * X ^ 3 + C (4 * (3 - a)) * X
    (f ^ (2 * m)).coeff (4 * m) = (a - 3) ^ m * (f ^ (2 * m)).coeff (8 * m) := by
  intro f
  set b : ZMod p := a - 7
  set d : ZMod p := 4 * (3 - a)
  set g : (ZMod p)[X] := X ^ 2 + C b * X + C d
  have hf_pow : f ^ (2 * m) = X ^ (2 * m) * (g ^ (2 * m)).comp (X ^ 2) := by
    have hf_eq : f = X * g.comp (X ^ 2) := by
      simp only [f, g, b, d, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.X_comp, Polynomial.pow_comp]
      ring
    rw [hf_eq, mul_pow, ← Polynomial.pow_comp]
  have hcoeff_even :
      ∀ n : ℕ, ((g ^ (2 * m)).comp (X ^ 2)).coeff (2 * n) = (g ^ (2 * m)).coeff n := fun n ↦ by
    rw [← expand_eq_comp_X_pow, coeff_expand (by norm_num : 0 < 2)]; simp
  have hc4 : (f ^ (2 * m)).coeff (4 * m) = (g ^ (2 * m)).coeff m := by
    rw [hf_pow, show 4 * m = 2 * m + 2 * m by omega, coeff_X_pow_mul, hcoeff_even]
  have hc8 : (f ^ (2 * m)).coeff (8 * m) = (g ^ (2 * m)).coeff (3 * m) := by
    rw [hf_pow, show 8 * m = 2 * (3 * m) + 2 * m by omega, coeff_X_pow_mul, hcoeff_even]
  rw [hc4, hc8]
  have hdeg_g : g.natDegree ≤ 2 := by dsimp only [g]; compute_degree!
  have hcomp_refl : g.comp (C d * X) = C d * g.reflect 2 := by
    have hrefl_g : g.reflect 2 = C d * X ^ 2 + C b * X + 1 := by
      have hX : (X : (ZMod p)[X]) = X ^ 1 := (pow_one X).symm
      calc
        g.reflect 2 = (X ^ 2 + C b * X ^ 1 + C d).reflect 2 := by rw [← hX]
        _ = X ^ revAt 2 2 + C b * X ^ revAt 2 1 + C d * X ^ 2 := by
          simp only [reflect_add, reflect_C_mul, reflect_monomial, reflect_C]
        _ = C d * X ^ 2 + C b * X + 1 := by
          rw [revAt_le (le_refl 2), revAt_le (by norm_num)]; simp [add_comm, add_left_comm]
    rw [hrefl_g]
    simp only [g, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_comp, Polynomial.pow_comp]
    ring
  have hrefl_pow : ∀ k : ℕ, (g ^ k).reflect (2 * k) = (g.reflect 2) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hdeg_k : (g ^ k).natDegree ≤ 2 * k :=
        (natDegree_pow_le.trans (Nat.mul_le_mul_left k hdeg_g)).trans_eq (mul_comm k 2)
      rw [pow_succ, pow_succ, show 2 * (k + 1) = 2 * k + 2 by omega,
        reflect_mul _ _ hdeg_k hdeg_g, ih]
  have hpow_comp :
      (g ^ (2 * m)).comp (C d * X) = C (d ^ (2 * m)) * (g ^ (2 * m)).reflect (4 * m) := by
    rw [Polynomial.pow_comp, hcomp_refl, mul_pow, ← map_pow, ← hrefl_pow (2 * m),
      show 2 * (2 * m) = 4 * m by omega]
  have hkey : d ^ (3 * m) * (g ^ (2 * m)).coeff (3 * m) =
      d ^ (2 * m) * (g ^ (2 * m)).coeff m := by
    have h1 := congr_arg (fun P : (ZMod p)[X] ↦ P.coeff (3 * m)) hpow_comp
    rw [Polynomial.comp_C_mul_X_coeff, mul_comm, coeff_C_mul, coeff_reflect,
      revAt_le (by omega), show 4 * m - 3 * m = m by omega] at h1
    exact h1
  have hdm : d ^ m = (a - 3) ^ m := by
    calc
      d ^ m = (4 : ZMod p) ^ m * (3 - a) ^ m := by rw [← mul_pow]
      _ = ((-1 : ZMod p) * (3 - a)) ^ m := by
        rw [four_pow_eq_neg_one_pow_of_four_mul_add_one hp, ← mul_pow]
      _ = (a - 3) ^ m := by congr 1; ring
  by_cases hd0 : d = 0
  · have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have h4ne : (4 : ZMod p) ≠ 0 := fun h40 ↦ by
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 4 p).mp h40); omega
    have ha3 : a = 3 := by
      have h3a : (3 : ZMod p) - a = 0 := (mul_eq_zero.mp hd0).resolve_left h4ne
      linear_combination -h3a
    have hg0 : g = X * (X + C b) := by simp only [g, hd0, map_zero, add_zero]; ring
    have hleft0 : (g ^ (2 * m)).coeff m = 0 := by
      rw [hg0, mul_pow, coeff_X_pow_mul']
      exact ite_eq_right fun h ↦ False.elim (by omega)
    rw [hleft0, ha3, sub_self, zero_pow (by omega), zero_mul]
  · have h3m : d ^ (3 * m) = d ^ (2 * m) * d ^ m := by rw [← pow_add]; congr 1; omega
    rw [h3m, mul_assoc] at hkey
    rw [← mul_left_cancel₀ (pow_ne_zero _ hd0) hkey, hdm]

end PalindromicGenus2

section PicardBinomial

private lemma factorial_cast_zmod_ne_zero {p n : ℕ} [Fact p.Prime] (hn : n < p) :
    (n.factorial : ZMod p) ≠ 0 := fun h0 ↦ by
  have hle : p ≤ n :=
    (Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  omega

private lemma neg_cast_sub_zmod {p k : ℕ} (hk : k ≤ p) :
    (k : ZMod p) = -((p - k : ℕ) : ZMod p) := by
  have hadd : ((p - k : ℕ) : ZMod p) + (k : ZMod p) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hk, ZMod.natCast_self]
  linear_combination hadd

private lemma prod_Ioc_eq_factorial_mul (a b : ℕ) (hab : a ≤ b) :
    a.factorial * ∏ j ∈ Finset.Ioc a b, j = b.factorial := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; simp
    · have hIoc : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.prod_insert (by simp [Finset.mem_Ioc]), Nat.factorial_succ,
        ← mul_left_comm, ih (by omega)]

private lemma prod_Ioc_cast_zmod_reflect {p : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < p) :
    (∏ j ∈ Finset.Ioc a b, (j : ZMod p)) =
      (-1 : ZMod p) ^ (b - a) * ∏ j ∈ Finset.Ioc (p - 1 - b) (p - 1 - a), (j : ZMod p) := by
  have hbij :
      (∏ j ∈ Finset.Ioc a b, (j : ZMod p)) =
      ∏ j ∈ Finset.Ioc (p - 1 - b) (p - 1 - a), (-(j : ZMod p)) := by
    refine Finset.prod_bij (fun j _ ↦ p - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ioc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Ioc] at hj₁ hj₂; omega
    · intro k hk; simp only [Finset.mem_Ioc] at hk
      exact ⟨p - k, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; simp only [Finset.mem_Ioc] at hj; exact neg_cast_sub_zmod (by omega)
  rw [hbij, Finset.prod_neg, Nat.card_Ioc, show p - 1 - a - (p - 1 - b) = b - a by omega]

private lemma two_pow_three_mul_eq_neg_one_pow_of_six_mul_add_one {p m : ℕ} [Fact p.Prime]
    (hp : p = 6 * m + 1) :
    (2 : ZMod p) ^ (3 * m) = (-1 : ZMod p) ^ (m + (m + 1) / 2) := by
  rcases eq_or_ne m 0 with rfl | hm_pos
  · simp
  have hp_ne2 : p ≠ 2 := by omega
  have heuler : (legendreSym p 2 : ZMod p) = (2 : ZMod p) ^ (p / 2) := by
    simpa [Int.cast_ofNat] using (legendreSym.eq_pow p (2 : ℤ))
  rw [show 3 * m = p / 2 by omega, ← heuler, legendreSym.at_two hp_ne2]
  have hodd : p % 2 ≠ 0 := by omega
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h0 | h1 | h2 | h3
  · rw [ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right (fun h ↦ False.elim (hodd h)),
      show p % 8 = 1 by omega,
      (show Even (m + (m + 1) / 2) from ⟨(m + (m + 1) / 2) / 2, by omega⟩).neg_one_pow]
    norm_num
  · rw [ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right (fun h ↦ False.elim (hodd h)),
      show p % 8 = 7 by omega,
      (show Even (m + (m + 1) / 2) from ⟨(m + (m + 1) / 2) / 2, by omega⟩).neg_one_pow]
    norm_num
  · rw [ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right (fun h ↦ False.elim (hodd h)),
      show p % 8 = 5 by omega,
      (show Odd (m + (m + 1) / 2) from ⟨(m + (m + 1) / 2) / 2, by omega⟩).neg_one_pow]
    norm_num
  · rw [ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right (fun h ↦ False.elim (hodd h)),
      show p % 8 = 3 by omega,
      (show Odd (m + (m + 1) / 2) from ⟨(m + (m + 1) / 2) / 2, by omega⟩).neg_one_pow]
    norm_num

/-- Factorial ratio congruence modulo a prime `p = 6 * m + 1`:
`((4 * m)! * (3 * m)! : ZMod p) = 2 ^ (4 * m) * ((5 * m)! * (2 * m)!)`. -/
theorem factorial_ratio_mod_six_mul_add_one {p m : ℕ} [Fact p.Prime] (hp : p = 6 * m + 1) :
    ((4 * m).factorial : ZMod p) * ((3 * m).factorial : ZMod p) =
      (2 : ZMod p) ^ (4 * m) * ((5 * m).factorial : ZMod p) * ((2 * m).factorial : ZMod p) := by
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hm_pos : 1 ≤ m := by omega
  have hIoc_fac : ∀ a b : ℕ, a ≤ b →
      (a.factorial : ZMod p) * ∏ j ∈ Finset.Ioc a b, (j : ZMod p) = (b.factorial : ZMod p) :=
    fun a b hab ↦ by
      simpa only [Nat.cast_mul, Nat.cast_prod] using
        congr_arg (fun n : ℕ ↦ (n : ZMod p)) (prod_Ioc_eq_factorial_mul a b hab)
  have h54 : ((5 * m).factorial : ZMod p) * (m.factorial : ZMod p) =
      (-1 : ZMod p) ^ m * ((4 * m).factorial : ZMod p) * ((2 * m).factorial : ZMod p) := by
    have href := prod_Ioc_cast_zmod_reflect (p := p) (4 * m) (5 * m) (by omega) (by omega)
    rw [show p - 1 - 5 * m = m by omega, show p - 1 - 4 * m = 2 * m by omega,
      show 5 * m - 4 * m = m by omega] at href
    calc
      ((5 * m).factorial : ZMod p) * (m.factorial : ZMod p)
        = (-1 : ZMod p) ^ m * ((4 * m).factorial : ZMod p) *
            ((m.factorial : ZMod p) * ∏ j ∈ Finset.Ioc m (2 * m), (j : ZMod p)) := by
          rw [← hIoc_fac (4 * m) (5 * m) (by omega), href]; ring
      _ = _ := by rw [hIoc_fac m (2 * m) (by omega)]
  set evens23 := (Finset.Ioc (2 * m) (3 * m)).filter Even
  set evens34 := (Finset.Ioc (3 * m) (4 * m)).filter Even
  set odds23 := (Finset.Ioc (2 * m) (3 * m)).filter (fun k ↦ ¬ Even k)
  have hdouble :
      (2 : ZMod p) ^ m * (∏ j ∈ Finset.Ioc m (2 * m), (j : ZMod p)) =
      (∏ k ∈ evens23, (k : ZMod p)) * (∏ k ∈ evens34, (k : ZMod p)) := by
    have hsplit : Finset.Ioc (2 * m) (4 * m) =
        Finset.Ioc (2 * m) (3 * m) ∪ Finset.Ioc (3 * m) (4 * m) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint evens23 evens34 := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [evens23, evens34, Finset.mem_filter, Finset.mem_Ioc] at hx1 hx2; omega
    rw [← Finset.prod_union hdisj, ← Finset.filter_union, ← hsplit]
    have hbij : (∏ j ∈ Finset.Ioc m (2 * m), (2 : ZMod p) * (j : ZMod p)) =
        ∏ k ∈ (Finset.Ioc (2 * m) (4 * m)).filter Even, (k : ZMod p) := by
      refine Finset.prod_bij (fun j _ ↦ 2 * j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_Ioc] at hj ⊢
        exact ⟨⟨by omega, by omega⟩, ⟨j, by ring⟩⟩
      · intro _ _ _ _ heq; omega
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_Ioc] at hk
        rcases hk.2 with ⟨j, rfl⟩
        exact ⟨j, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by ring⟩
      · intro j _; push_cast; ring
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ioc,
      show 2 * m - m = m by omega] at hbij
    exact hbij
  have hcard_evens34 : evens34.card = (m + 1) / 2 := by
    have hbij : evens34 = (Finset.Ico ((3 * m + 2) / 2) (2 * m + 1)).image (fun t ↦ 2 * t) := by
      ext k
      simp only [evens34, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hk1, hk2⟩, ⟨t, rfl⟩⟩; exact ⟨t, ⟨by omega, by omega⟩, by ring⟩
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, ⟨t, by ring⟩⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ hab ↦ by omega), Nat.card_Ico]; omega
  have hevens34_eq :
      (∏ k ∈ evens34, (k : ZMod p)) =
        (-1 : ZMod p) ^ ((m + 1) / 2) * ∏ k ∈ odds23, (k : ZMod p) := by
    have hbij : (∏ k ∈ evens34, (k : ZMod p)) = ∏ k ∈ odds23, (-(k : ZMod p)) := by
      refine Finset.prod_bij (fun k _ ↦ p - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [evens34, odds23, Finset.mem_filter, Finset.mem_Ioc] at hk ⊢
        rcases hk.2 with ⟨t, rfl⟩; exact ⟨⟨by omega, by omega⟩, fun ⟨s, hs⟩ ↦ by omega⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [evens34, Finset.mem_filter, Finset.mem_Ioc] at hk₁ hk₂; omega
      · intro r hr; simp only [evens34, odds23, Finset.mem_filter, Finset.mem_Ioc] at hr ⊢
        have hodd_r : r % 2 = 1 := by by_contra h0; exact hr.2 ⟨r / 2, by omega⟩
        exact ⟨p - r, ⟨⟨by omega, by omega⟩, ⟨(p - r) / 2, by omega⟩⟩, by omega⟩
      · intro k hk; simp only [evens34, Finset.mem_filter, Finset.mem_Ioc] at hk
        exact neg_cast_sub_zmod (by omega)
    have hcard_eq : odds23.card = evens34.card := by
      refine Finset.card_bij (fun r _ ↦ p - r) ?_ ?_ ?_
      · intro r hr; simp only [odds23, evens34, Finset.mem_filter, Finset.mem_Ioc] at hr ⊢
        have hodd_r : r % 2 = 1 := by by_contra h0; exact hr.2 ⟨r / 2, by omega⟩
        exact ⟨⟨by omega, by omega⟩, ⟨(p - r) / 2, by omega⟩⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [odds23, Finset.mem_filter, Finset.mem_Ioc] at hr₁ hr₂; omega
      · intro k hk; simp only [evens34, odds23, Finset.mem_filter, Finset.mem_Ioc] at hk ⊢
        rcases hk.2 with ⟨t, rfl⟩
        exact ⟨p - (t + t), ⟨⟨by omega, by omega⟩, fun ⟨s, hs⟩ ↦ by omega⟩, by omega⟩
    rw [hbij, Finset.prod_neg, hcard_eq, hcard_evens34]
  have hfac_23 :
      (2 : ZMod p) ^ m * ((2 * m).factorial : ZMod p) * ((2 * m).factorial : ZMod p) =
      (-1 : ZMod p) ^ ((m + 1) / 2) * (m.factorial : ZMod p) * ((3 * m).factorial : ZMod p) := by
    have hIoc12_23 : (2 : ZMod p) ^ m * (∏ j ∈ Finset.Ioc m (2 * m), (j : ZMod p)) =
        (-1 : ZMod p) ^ ((m + 1) / 2) * ∏ k ∈ Finset.Ioc (2 * m) (3 * m), (k : ZMod p) := by
      rw [hdouble, hevens34_eq, mul_left_comm]
      congr 1
      exact Finset.prod_filter_mul_prod_filter_not (Finset.Ioc (2 * m) (3 * m)) Even _
    calc
      (2 : ZMod p) ^ m * ((2 * m).factorial : ZMod p) * ((2 * m).factorial : ZMod p)
        = (m.factorial : ZMod p) * ((2 * m).factorial : ZMod p) *
            ((2 : ZMod p) ^ m * ∏ j ∈ Finset.Ioc m (2 * m), (j : ZMod p)) := by
          rw [← hIoc_fac m (2 * m) (by omega)]; ring
      _ = (-1 : ZMod p) ^ ((m + 1) / 2) * (m.factorial : ZMod p) *
            (((2 * m).factorial : ZMod p) * ∏ k ∈ Finset.Ioc (2 * m) (3 * m), (k : ZMod p)) := by
          rw [hIoc12_23]; ring
      _ = _ := by rw [hIoc_fac (2 * m) (3 * m) (by omega)]
  have h2ne : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0); omega
  have h2pow6 : (2 : ZMod p) ^ (6 * m) = 1 := by
    simpa only [show p - 1 = 6 * m by omega] using ZMod.pow_card_sub_one_eq_one h2ne
  have hsign : (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ ((m + 1) / 2) = (2 : ZMod p) ^ (3 * m) := by
    rw [← pow_add, two_pow_three_mul_eq_neg_one_pow_of_six_mul_add_one hp]
  have hprod := congr_arg₂ (· * ·) h54 hfac_23
  have h2m_4m : (2 : ZMod p) ^ (2 * m) * (2 : ZMod p) ^ (4 * m) = 1 := by
    rw [← pow_add, show 2 * m + 4 * m = 6 * m by omega, h2pow6]
  have h3m_m : (2 : ZMod p) ^ (3 * m) = (2 : ZMod p) ^ m * (2 : ZMod p) ^ (2 * m) := by
    rw [← pow_add]; congr 1; omega
  have hcomb :
      (2 : ZMod p) ^ m * (m.factorial : ZMod p) * ((2 * m).factorial : ZMod p) *
        (((4 * m).factorial : ZMod p) * ((3 * m).factorial : ZMod p)) =
      (2 : ZMod p) ^ m * (m.factorial : ZMod p) * ((2 * m).factorial : ZMod p) *
        ((2 : ZMod p) ^ (4 * m) * ((5 * m).factorial : ZMod p) * ((2 * m).factorial : ZMod p)) := by
    calc
      _ = (2 : ZMod p) ^ (4 * m) *
            ((2 : ZMod p) ^ (3 * m) * (m.factorial : ZMod p) * ((2 * m).factorial : ZMod p) *
              ((4 * m).factorial : ZMod p) * ((3 * m).factorial : ZMod p)) := by
          rw [h3m_m]
          calc
            _ = ((2 : ZMod p) ^ (2 * m) * (2 : ZMod p) ^ (4 * m)) *
                  ((2 : ZMod p) ^ m * (m.factorial : ZMod p) * ((2 * m).factorial : ZMod p) *
                    (((4 * m).factorial : ZMod p) * ((3 * m).factorial : ZMod p))) := by
                  rw [h2m_4m, one_mul]
            _ = _ := by ring
      _ = (2 : ZMod p) ^ (4 * m) *
            ((-1 : ZMod p) ^ m * ((4 * m).factorial : ZMod p) * ((2 * m).factorial : ZMod p) *
              ((-1 : ZMod p) ^ ((m + 1) / 2) * (m.factorial : ZMod p) *
                ((3 * m).factorial : ZMod p))) := by rw [← hsign]; ring
      _ = (2 : ZMod p) ^ (4 * m) *
            (((5 * m).factorial : ZMod p) * (m.factorial : ZMod p) *
              ((2 : ZMod p) ^ m * ((2 * m).factorial : ZMod p) *
                ((2 * m).factorial : ZMod p))) := by rw [← hprod]
      _ = _ := by ring
  exact mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero (pow_ne_zero m h2ne) (factorial_cast_zmod_ne_zero (by omega)))
      (factorial_cast_zmod_ne_zero (by omega))) hcomb

/-- Binomial product congruence modulo a prime `p = 6 * m + 1` for `t ≤ m`:
`((4 * m).choose (2 * m + t) * (6 * m - t).choose (m - t) : ZMod p) =
  2 ^ (4 * m) * ((2 * m).choose t * (4 * m - t).choose (m - t))`. -/
theorem choose_mul_choose_congr_mod_six_mul_add_one {p m t : ℕ} [Fact p.Prime]
    (hp : p = 6 * m + 1) (ht : t ≤ m) :
    (((4 * m).choose (2 * m + t) * (6 * m - t).choose (m - t) : ℕ) : ZMod p) =
      (2 : ZMod p) ^ (4 * m) *
        (((2 * m).choose t * (4 * m - t).choose (m - t) : ℕ) : ZMod p) := by
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hfac := factorial_ratio_mod_six_mul_add_one hp
  have hrefl_fac : ∀ k : ℕ, k ≤ 6 * m →
      (k.factorial : ZMod p) * ((-1 : ZMod p) ^ (6 * m - k) * ((6 * m - k).factorial : ZMod p)) =
      ((6 * m).factorial : ZMod p) := fun k hk ↦ by
    have hnat : (k.factorial : ZMod p) * ∏ j ∈ Finset.Ioc k (6 * m), (j : ZMod p) =
        ((6 * m).factorial : ZMod p) := by
      simpa only [Nat.cast_mul, Nat.cast_prod] using
        congr_arg (fun n : ℕ ↦ (n : ZMod p)) (prod_Ioc_eq_factorial_mul k (6 * m) hk)
    have href := prod_Ioc_cast_zmod_reflect (p := p) k (6 * m) hk (by omega)
    rw [show p - 1 - 6 * m = 0 by omega, show p - 1 - k = 6 * m - k by omega] at href
    have h0 : (∏ j ∈ Finset.Ioc 0 (6 * m - k), (j : ZMod p)) =
        ((6 * m - k).factorial : ZMod p) := by
      simpa only [Nat.factorial_zero, one_mul, Nat.cast_mul, Nat.cast_prod] using
        congr_arg (fun n : ℕ ↦ (n : ZMod p))
          (prod_Ioc_eq_factorial_mul 0 (6 * m - k) (Nat.zero_le _))
    rw [href, h0] at hnat
    exact hnat
  have h6t : ((6 * m - t).factorial : ZMod p) * (t.factorial : ZMod p) =
      ((4 * m - t).factorial : ZMod p) * ((2 * m + t).factorial : ZMod p) := by
    have hA := hrefl_fac (6 * m - t) (by omega)
    have hB := hrefl_fac (2 * m + t) (by omega)
    rw [show 6 * m - (6 * m - t) = t by omega] at hA
    rw [show 6 * m - (2 * m + t) = 4 * m - t by omega] at hB
    have hneg_eq : (-1 : ZMod p) ^ (4 * m - t) = (-1 : ZMod p) ^ t := by
      have heven : (-1 : ZMod p) ^ (4 * m - t) * (-1 : ZMod p) ^ t = 1 := by
        rw [← pow_add, show 4 * m - t + t = 2 * (2 * m) by omega]
        exact (show Even (2 * (2 * m)) from ⟨2 * m, by ring⟩).neg_one_pow
      calc
        (-1 : ZMod p) ^ (4 * m - t)
          = ((-1 : ZMod p) ^ (4 * m - t) * (-1 : ZMod p) ^ t) * (-1 : ZMod p) ^ t := by
            rw [mul_assoc, ← pow_add, (show Even (t + t) from ⟨t, rfl⟩).neg_one_pow, mul_one]
        _ = (-1 : ZMod p) ^ t := by rw [heven, one_mul]
    rw [hneg_eq] at hB
    refine mul_left_cancel₀ (pow_ne_zero t (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0))) ?_
    calc
      _ = ((6 * m - t).factorial : ZMod p) * ((-1 : ZMod p) ^ t * (t.factorial : ZMod p)) := by ring
      _ = ((6 * m).factorial : ZMod p) := hA
      _ = ((2 * m + t).factorial : ZMod p) *
            ((-1 : ZMod p) ^ t * ((4 * m - t).factorial : ZMod p)) := hB.symm
      _ = _ := by ring
  have hcz : ∀ a b : ℕ, b ≤ a →
      ((a.choose b : ZMod p) * (b.factorial : ZMod p) * ((a - b).factorial : ZMod p)) =
        (a.factorial : ZMod p) := fun a b hba ↦ by
    simpa only [Nat.cast_mul] using
      congr_arg (fun n : ℕ ↦ (n : ZMod p)) (Nat.choose_mul_factorial_mul_factorial hba)
  have h1z := hcz (4 * m) (2 * m + t) (by omega)
  rw [show 4 * m - (2 * m + t) = 2 * m - t by omega] at h1z
  have h2z := hcz (6 * m - t) (m - t) (by omega)
  rw [show 6 * m - t - (m - t) = 5 * m by omega] at h2z
  have h3z := hcz (2 * m) t (by omega)
  have h4z := hcz (4 * m - t) (m - t) (by omega)
  rw [show 4 * m - t - (m - t) = 3 * m by omega] at h4z
  set D : ZMod p :=
    ((2 * m + t).factorial : ZMod p) * ((2 * m - t).factorial : ZMod p) *
      ((m - t).factorial : ZMod p) * ((5 * m).factorial : ZMod p) *
      (t.factorial : ZMod p) * ((3 * m).factorial : ZMod p)
  have hD_ne : D ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_ <;>
      exact factorial_cast_zmod_ne_zero (by omega)
  refine mul_left_cancel₀ hD_ne ?_
  push_cast
  calc
    D * (((4 * m).choose (2 * m + t) : ZMod p) * ((6 * m - t).choose (m - t) : ZMod p))
      = (((4 * m).choose (2 * m + t) : ZMod p) * ((2 * m + t).factorial : ZMod p) *
          ((2 * m - t).factorial : ZMod p)) *
        (((6 * m - t).choose (m - t) : ZMod p) * ((m - t).factorial : ZMod p) *
          ((5 * m).factorial : ZMod p)) *
        ((t.factorial : ZMod p) * ((3 * m).factorial : ZMod p)) := by ring
    _ = (((4 * m).factorial : ZMod p) * ((3 * m).factorial : ZMod p)) *
          (((6 * m - t).factorial : ZMod p) * (t.factorial : ZMod p)) := by rw [h1z, h2z]; ring
    _ = ((2 : ZMod p) ^ (4 * m) * ((5 * m).factorial : ZMod p) * ((2 * m).factorial : ZMod p)) *
          (((4 * m - t).factorial : ZMod p) * ((2 * m + t).factorial : ZMod p)) := by
        rw [hfac, h6t]
    _ = (2 : ZMod p) ^ (4 * m) * ((5 * m).factorial : ZMod p) *
          (((2 * m).choose t : ZMod p) * (t.factorial : ZMod p) *
            ((2 * m - t).factorial : ZMod p)) *
          (((4 * m - t).choose (m - t) : ZMod p) * ((m - t).factorial : ZMod p) *
            ((3 * m).factorial : ZMod p)) *
          ((2 * m + t).factorial : ZMod p) := by rw [h3z, h4z]; ring
    _ = D * ((2 : ZMod p) ^ (4 * m) *
          (((2 * m).choose t : ZMod p) * ((4 * m - t).choose (m - t) : ZMod p))) := by ring

private lemma vandermonde_sum_choose (A B R K : ℕ) (hKR : K ≤ R) (hKA : K ≤ A) :
    ∑ j ∈ Finset.Icc K R, A.choose j * (j.choose K * B.choose (R - j)) =
      A.choose K * (A + B - K).choose (R - K) := by
  calc
    ∑ j ∈ Finset.Icc K R, A.choose j * (j.choose K * B.choose (R - j))
      = A.choose K * ∑ j ∈ Finset.Icc K R, (A - K).choose (j - K) * B.choose (R - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [← mul_assoc, Nat.choose_mul (n := A) (Finset.mem_Icc.mp hj).1, mul_assoc]
    _ = A.choose K * ∑ i ∈ Finset.range (R - K + 1), (A - K).choose i * B.choose (R - K - i) := by
        congr 1
        refine Finset.sum_bij (fun j _ ↦ j - K) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ _; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro i hi; simp only [Finset.mem_range] at hi
          exact ⟨i + K, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; simp only [Finset.mem_Icc] at hj
          rw [show R - K - (j - K) = R - j by omega]
    _ = A.choose K * (A + B - K).choose (R - K) := by
        congr 1
        have hsum := Nat.add_choose_eq (A - K) B (R - K)
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          show A - K + B = A + B - K by omega] at hsum
        exact hsum.symm

private lemma taylor_one_choose_sum_coeff {p : ℕ} (A R k : ℕ) (hRA : R ≤ A) :
    (taylor (1 : ZMod p) (∑ j ∈ Finset.range (R + 1),
      C ((A.choose j * A.choose (R - j) : ℕ) : ZMod p) * X ^ j)).coeff k =
    if k ≤ R then ((A.choose k * (2 * A - k).choose (R - k) : ℕ) : ZMod p) else 0 := by
  rw [map_sum]
  change (lcoeff (ZMod p) k) _ = _
  rw [map_sum]
  have hterm : ∀ j ∈ Finset.range (R + 1),
      (lcoeff (ZMod p) k) (taylor (1 : ZMod p)
        (C ((A.choose j * A.choose (R - j) : ℕ) : ZMod p) * X ^ j)) =
      if k ≤ j then ((A.choose j * (j.choose k * A.choose (R - j)) : ℕ) : ZMod p) else 0 := by
    intro j _
    rw [← smul_eq_C_mul, LinearMap.map_smul, taylor_X_pow]
    change ((A.choose j * A.choose (R - j) : ℕ) : ZMod p) • ((X + C (1 : ZMod p)) ^ j).coeff k = _
    rw [map_one, coeff_X_add_one_pow, smul_eq_mul]
    split_ifs with hkj
    · push_cast; ring
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkj), Nat.cast_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hk
  · rw [← Finset.sum_filter]
    have hflt : (Finset.range (R + 1)).filter (fun j ↦ k ≤ j) = Finset.Icc k R := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hflt, ← Nat.cast_sum, vandermonde_sum_choose A A R k hk (by omega),
      show A + A - k = 2 * A - k by omega]
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    split_ifs with hkj
    · exact False.elim (hk (le_trans hkj hj_le))
    · rfl

/-- Vandermonde--Taylor polynomial identity in `(ZMod p)[X]` for prime `p = 6 * m + 1`. -/
theorem picard_vandermonde_taylor_poly_eq {p m : ℕ} [Fact p.Prime] (hp : p = 6 * m + 1) :
    ∑ j ∈ Finset.range (3 * m + 1),
      C (((4 * m).choose j * (4 * m).choose (3 * m - j) : ℕ) : ZMod p) * X ^ j =
    C ((2 : ZMod p) ^ (4 * m)) * (1 - X) ^ (2 * m) *
      ∑ j ∈ Finset.Icc m (2 * m),
        C (((2 * m).choose j * (2 * m).choose (3 * m - j) : ℕ) : ZMod p) * X ^ (j - m) := by
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set H : (ZMod p)[X] := ∑ j ∈ Finset.Icc m (2 * m),
    C (((2 * m).choose j * (2 * m).choose (3 * m - j) : ℕ) : ZMod p) * X ^ (j - m)
  have hH_symm : H = ∑ i ∈ Finset.range (m + 1),
      C (((2 * m).choose i * (2 * m).choose (m - i) : ℕ) : ZMod p) * X ^ i := by
    calc
      H = ∑ i ∈ Finset.range (m + 1),
            C (((2 * m).choose (m + i) * (2 * m).choose (2 * m - i) : ℕ) : ZMod p) * X ^ i := by
          refine Finset.sum_bij (fun j _ ↦ j - m) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
          · intro j₁ hj₁ j₂ hj₂ _; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
          · intro i hi; simp only [Finset.mem_range] at hi
            exact ⟨m + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj; simp only [Finset.mem_Icc] at hj
            rw [show m + (j - m) = j by omega, show 2 * m - (j - m) = 3 * m - j by omega]
      _ = _ := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1 : (2 * m).choose (m + i) = (2 * m).choose (m - i) := by
            rw [← Nat.choose_symm (by omega : m + i ≤ 2 * m)]; congr 1; omega
          rw [h1, Nat.choose_symm (by omega : i ≤ 2 * m), mul_comm ((2 * m).choose (m - i))]
  refine taylor_injective (1 : ZMod p) ?_
  ext k
  have hF := taylor_one_choose_sum_coeff (p := p) (4 * m) (3 * m) k (by omega)
  rw [show 2 * (4 * m) - k = 8 * m - k by omega] at hF
  have hH_t : (taylor (1 : ZMod p) H).coeff (k - 2 * m) =
      if k - 2 * m ≤ m then
        (((2 * m).choose (k - 2 * m) * (4 * m - (k - 2 * m)).choose (m - (k - 2 * m)) : ℕ) : ZMod p)
      else 0 := by
    rw [hH_symm]
    simpa only [show 2 * (2 * m) = 4 * m by omega] using
      taylor_one_choose_sum_coeff (p := p) (2 * m) m (k - 2 * m) (by omega)
  have hG_eq : taylor (1 : ZMod p) (C ((2 : ZMod p) ^ (4 * m)) * (1 - X) ^ (2 * m) * H) =
      C ((2 : ZMod p) ^ (4 * m)) * (X ^ (2 * m) * taylor (1 : ZMod p) H) := by
    have h1mX : taylor (1 : ZMod p) (1 - X) = -X := by
      simp only [map_sub, taylor_one, map_one, taylor_X]; ring
    have hnegX : (-X : (ZMod p)[X]) ^ (2 * m) = X ^ (2 * m) := by
      rw [neg_eq_neg_one_mul, mul_pow, (show Even (2 * m) from ⟨m, by ring⟩).neg_one_pow, one_mul]
    simp only [taylor_mul, taylor_C, taylor_pow, h1mX, hnegX, mul_assoc]
  rw [hF, hG_eq, coeff_C_mul, coeff_X_pow_mul']
  split_ifs with hk3m hk2m
  · rw [hH_t]
    split_ifs
    · have hcongr := choose_mul_choose_congr_mod_six_mul_add_one hp (show k - 2 * m ≤ m by omega)
      rw [show 2 * m + (k - 2 * m) = k by omega,
        show 6 * m - (k - 2 * m) = 8 * m - k by omega] at hcongr
      rwa [show 3 * m - k = m - (k - 2 * m) by omega]
    · omega
  · rw [mul_zero]
    have hp_dvd_choose : p ∣ (8 * m - k).choose (3 * m - k) := by
      have hmul := Nat.choose_mul_factorial_mul_factorial (n := 8 * m - k) (k := 3 * m - k)
        (by omega)
      rw [show 8 * m - k - (3 * m - k) = 5 * m by omega] at hmul
      have hp_top : p ∣ (8 * m - k).factorial :=
        (Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mpr (by omega)
      rw [← hmul] at hp_top
      rcases (Fact.out : p.Prime).dvd_mul.mp hp_top with h12 | h3
      · rcases (Fact.out : p.Prime).dvd_mul.mp h12 with h1 | h2
        · exact h1
        · exact False.elim (by
            have := (Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp h2; omega)
      · exact False.elim (by
          have := (Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp h3; omega)
    push_cast
    rw [(ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_choose, mul_zero]
  · rw [hH_t]
    split_ifs
    · omega
    · rw [mul_zero]
  · rw [mul_zero]

private lemma coeff_X_sub_C_pow {R : Type*} [CommRing R] (n j : ℕ) (α : R) :
    ((X - C α) ^ n).coeff j = (n.choose j : R) * (-α) ^ (n - j) := by
  rw [show X - C α = X + C (-α) by rw [map_neg, sub_eq_add_neg], add_pow]
  change (lcoeff R j) _ = _
  rw [map_sum]
  by_cases hj : j ≤ n
  · rw [Finset.sum_eq_single j]
    · change (X ^ j * (C (-α)) ^ (n - j) * (n.choose j : R[X])).coeff j = _
      rw [← map_pow, ← map_natCast C, mul_assoc, mul_comm (X ^ j), ← map_mul, coeff_C_mul_X_pow]
      simp [mul_comm]
    · intro i _ hij
      change (X ^ i * (C (-α)) ^ (n - i) * (n.choose i : R[X])).coeff j = 0
      rw [← map_pow, ← map_natCast C, mul_assoc, mul_comm (X ^ i), ← map_mul, coeff_C_mul_X_pow]
      exact ite_eq_right fun h ↦ False.elim (hij h.symm)
    · intro hj_not
      exact False.elim (hj_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj), Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    change (X ^ i * (C (-α)) ^ (n - i) * (n.choose i : R[X])).coeff j = 0
    rw [← map_pow, ← map_natCast C, mul_assoc, mul_comm (X ^ i), ← map_mul, coeff_C_mul_X_pow]
    exact ite_eq_right fun (h : j = i) ↦ False.elim (hj (h.symm ▸ hi_le))

private lemma quad_pow_coeff_eq_sum {R : Type*} [CommRing R] (n k : ℕ) (α β : R) :
    ((X - C α) ^ n * (X - C β) ^ n).coeff k =
      ∑ j ∈ Finset.range (k + 1),
        (n.choose j : R) * (-α) ^ (n - j) * (n.choose (k - j) : R) * (-β) ^ (n - (k - j)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_X_sub_C_pow, coeff_X_sub_C_pow]; ring

private lemma coeff_quad_pow_four_mul {R : Type*} [CommRing R] (m : ℕ) (α β : R) :
    (((X - C α) * (X - C β)) ^ (4 * m)).coeff (3 * m) =
      (-1 : R) ^ m * ∑ j ∈ Finset.range (3 * m + 1),
        (((4 * m).choose j * (4 * m).choose (3 * m - j) : ℕ) : R) *
          α ^ (4 * m - j) * β ^ (m + j) := by
  rw [mul_pow, quad_pow_coeff_eq_sum (4 * m) (3 * m) α β, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ 3 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show 4 * m - (3 * m - j) = m + j by omega, neg_eq_neg_one_mul α, neg_eq_neg_one_mul β,
    mul_pow, mul_pow]
  have hneg : (-1 : R) ^ (4 * m - j) * (-1 : R) ^ (m + j) = (-1 : R) ^ m := by
    rw [← pow_add, show 4 * m - j + (m + j) = m + 2 * (2 * m) by omega, pow_add,
      (show Even (2 * (2 * m)) from ⟨2 * m, by ring⟩).neg_one_pow, mul_one]
  push_cast
  calc
    _ = ((-1 : R) ^ (4 * m - j) * (-1 : R) ^ (m + j)) *
          (((4 * m).choose j : R) * ((4 * m).choose (3 * m - j) : R) *
            α ^ (4 * m - j) * β ^ (m + j)) := by ring
    _ = _ := by rw [hneg]

private lemma coeff_quad_pow_two_mul {R : Type*} [CommRing R] (m : ℕ) (α β : R) :
    (((X - C α) * (X - C β)) ^ (2 * m)).coeff (3 * m) =
      (-1 : R) ^ m * ∑ j ∈ Finset.Icc m (2 * m),
        (((2 * m).choose j * (2 * m).choose (3 * m - j) : ℕ) : R) *
          α ^ (2 * m - j) * β ^ (j - m) := by
  rw [mul_pow, quad_pow_coeff_eq_sum (2 * m) (3 * m) α β]
  have hsum_eq :
      (∑ j ∈ Finset.range (3 * m + 1),
        ((2 * m).choose j : R) * (-α) ^ (2 * m - j) *
          ((2 * m).choose (3 * m - j) : R) * (-β) ^ (2 * m - (3 * m - j))) =
      ∑ j ∈ Finset.Icc m (2 * m),
        ((2 * m).choose j : R) * (-α) ^ (2 * m - j) *
          ((2 * m).choose (3 * m - j) : R) * (-β) ^ (2 * m - (3 * m - j)) := by
    refine (Finset.sum_subset (fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega) ?_).symm
    intro j hj hj_not
    simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc] at hj_not
    by_cases hjm : j < m
    · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * m < 3 * m - j), Nat.cast_zero,
        mul_zero, zero_mul]
    · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * m < j), Nat.cast_zero,
        zero_mul, zero_mul, zero_mul]
  rw [hsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj
  rw [show 2 * m - (3 * m - j) = j - m by omega, neg_eq_neg_one_mul α, neg_eq_neg_one_mul β,
    mul_pow, mul_pow]
  have hneg : (-1 : R) ^ (2 * m - j) * (-1 : R) ^ (j - m) = (-1 : R) ^ m := by
    rw [← pow_add, show 2 * m - j + (j - m) = m by omega]
  push_cast
  calc
    _ = ((-1 : R) ^ (2 * m - j) * (-1 : R) ^ (j - m)) *
          (((2 * m).choose j : R) * ((2 * m).choose (3 * m - j) : R) *
            α ^ (2 * m - j) * β ^ (j - m)) := by ring
    _ = _ := by rw [hneg]

private lemma bielliptic_picard_root_ratio {p m : ℕ} [Fact p.Prime] (hp : p = 6 * m + 1)
    {K : Type*} [Field K] (ι : ZMod p →+* K) (α β : K) :
    (∑ j ∈ Finset.range (3 * m + 1),
      (((4 * m).choose j * (4 * m).choose (3 * m - j) : ℕ) : K) *
        α ^ (4 * m - j) * β ^ (m + j)) =
    ((2 : K) ^ 4 * (α * β) * (α - β) ^ 2) ^ m *
      ∑ j ∈ Finset.Icc m (2 * m),
        (((2 * m).choose j * (2 * m).choose (3 * m - j) : ℕ) : K) *
          α ^ (2 * m - j) * β ^ (j - m) := by
  by_cases hα0 : α = 0
  · subst hα0
    rcases eq_or_ne m 0 with rfl | hm_pos
    · simp
    · rw [zero_mul, mul_zero, zero_mul, zero_pow hm_pos, zero_mul]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_le : j ≤ 3 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [zero_pow (by omega), mul_zero, zero_mul]
  · have heval := congr_arg (Polynomial.eval₂RingHom ι (β / α))
      (picard_vandermonde_taylor_poly_eq hp)
    simp only [map_sum, map_mul, map_pow, map_sub, map_one, coe_eval₂RingHom, eval₂_X,
      map_natCast, map_ofNat] at heval
    have hL_eval :
        (∑ j ∈ Finset.range (3 * m + 1),
          (((4 * m).choose j * (4 * m).choose (3 * m - j) : ℕ) : K) *
            α ^ (4 * m - j) * β ^ (m + j)) =
        α ^ (4 * m) * β ^ m *
          ∑ j ∈ Finset.range (3 * m + 1),
            (((4 * m).choose j * (4 * m).choose (3 * m - j) : ℕ) : K) * (β / α) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ 3 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [div_pow, show α ^ (4 * m) = α ^ (4 * m - j) * α ^ j by
        rw [← pow_add]; congr 1; omega, pow_add]
      field_simp [hα0]
    have hR_eval :
        ((2 : K) ^ 4 * (α * β) * (α - β) ^ 2) ^ m *
          ∑ j ∈ Finset.Icc m (2 * m),
            (((2 * m).choose j * (2 * m).choose (3 * m - j) : ℕ) : K) *
              α ^ (2 * m - j) * β ^ (j - m) =
        α ^ (4 * m) * β ^ m *
          ((2 : K) ^ (4 * m) * (1 - β / α) ^ (2 * m) *
            ∑ j ∈ Finset.Icc m (2 * m),
              (((2 * m).choose j * (2 * m).choose (3 * m - j) : ℕ) : K) * (β / α) ^ (j - m)) := by
      have hα_sub : (α - β) ^ (2 * m) = α ^ (2 * m) * (1 - β / α) ^ (2 * m) := by
        rw [← mul_pow]; congr 1; field_simp [hα0]
      have hsum_α :
          (∑ j ∈ Finset.Icc m (2 * m),
            (((2 * m).choose j * (2 * m).choose (3 * m - j) : ℕ) : K) *
              α ^ (2 * m - j) * β ^ (j - m)) =
          α ^ m * ∑ j ∈ Finset.Icc m (2 * m),
            (((2 * m).choose j * (2 * m).choose (3 * m - j) : ℕ) : K) * (β / α) ^ (j - m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_Icc] at hj
        rw [div_pow, show α ^ m = α ^ (2 * m - j) * α ^ (j - m) by
          rw [← pow_add]; congr 1; omega]
        field_simp [hα0]
      have hα4 : α ^ m * α ^ (2 * m) * α ^ m = α ^ (4 * m) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc
        _ = (2 : K) ^ (4 * m) * α ^ m * β ^ m * (α - β) ^ (2 * m) *
              ∑ j ∈ Finset.Icc m (2 * m),
                (((2 * m).choose j * (2 * m).choose (3 * m - j) : ℕ) : K) *
                  α ^ (2 * m - j) * β ^ (j - m) := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
        _ = (2 : K) ^ (4 * m) * α ^ m * β ^ m * (α ^ (2 * m) * (1 - β / α) ^ (2 * m)) *
              (α ^ m * ∑ j ∈ Finset.Icc m (2 * m),
                (((2 * m).choose j * (2 * m).choose (3 * m - j) : ℕ) : K) *
                  (β / α) ^ (j - m)) := by rw [hα_sub, hsum_α]
        _ = _ := by rw [← hα4]; ring
    rw [hL_eval, heval, ← hR_eval]

/-- Bielliptic Picard Cartier--Manin coefficient ratio: for a prime `p = 6 * m + 1`, any
`a c : ZMod p`, and `f := X ^ 4 + C a * X ^ 2 + C c`, we have
`(f ^ (4 * m)).coeff (6 * m) = (16 * c * (a ^ 2 - 4 * c)) ^ m * (f ^ (2 * m)).coeff (6 * m)`. -/
theorem coeff_bielliptic_picard_cartierManin {p m : ℕ} [Fact p.Prime] (hp : p = 6 * m + 1)
    (a c : ZMod p) :
    let f : (ZMod p)[X] := X ^ 4 + C a * X ^ 2 + C c
    (f ^ (4 * m)).coeff (6 * m) =
      (16 * c * (a ^ 2 - 4 * c)) ^ m * (f ^ (2 * m)).coeff (6 * m) := by
  intro f
  set q : (ZMod p)[X] := X ^ 2 + C a * X + C c
  have hf_eq : f = q.comp (X ^ 2) := by
    simp only [f, q, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_comp, Polynomial.pow_comp]
    ring
  have hcoeff_even : ∀ (k n : ℕ), ((q ^ k).comp (X ^ 2)).coeff (2 * n) = (q ^ k).coeff n :=
    fun k n ↦ by rw [← expand_eq_comp_X_pow, coeff_expand (by norm_num : 0 < 2)]; simp
  rw [hf_eq, ← Polynomial.pow_comp, ← Polynomial.pow_comp, show 6 * m = 2 * (3 * m) by omega,
    hcoeff_even, hcoeff_even]
  let K := SplittingField q
  let ι : ZMod p →+* K := algebraMap (ZMod p) K
  apply RingHom.injective ι
  have hsplit : Splits (q.map ι) := SplittingField.splits q
  have hq_deg : q.natDegree = 2 := by dsimp only [q]; compute_degree!
  have hq_monic : q.Monic := by
    rw [Monic.def, leadingCoeff, hq_deg]; simp [q, coeff_X_pow]
  have hcard_roots : (q.map ι).roots.card = 2 := by
    rw [← hsplit.natDegree_eq_card_roots, hq_monic.natDegree_map, hq_deg]
  obtain ⟨α, β, hroots⟩ := Multiset.card_eq_two.mp hcard_roots
  have hq_factor : q.map ι = (X - C α) * (X - C β) := by
    simpa [hroots] using hsplit.eq_prod_roots_of_monic (hq_monic.map ι)
  have hexp_ab : (X - C α) * (X - C β) = X ^ 2 + C (-(α + β)) * X + C (α * β) := by
    simp only [map_neg, map_add, map_mul]; ring
  have ha_ab : ι a = -(α + β) := by
    have h1 := congr_arg (fun P : K[X] ↦ P.coeff 1) hq_factor
    simp only [q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, hexp_ab] at h1
    simpa [coeff_X_pow] using h1
  have hc_ab : ι c = α * β := by
    have h0 := congr_arg (fun P : K[X] ↦ P.coeff 0) hq_factor
    simp only [q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, hexp_ab] at h0
    simpa using h0
  have h16c_ab : ι (16 * c * (a ^ 2 - 4 * c)) = (2 : K) ^ 4 * (α * β) * (α - β) ^ 2 := by
    rw [map_mul, map_mul, map_sub, map_pow, map_mul, map_ofNat, map_ofNat, ha_ab, hc_ab]; ring
  rw [← coeff_map, Polynomial.map_pow, hq_factor, coeff_quad_pow_four_mul, map_mul, map_pow,
    ← coeff_map, Polynomial.map_pow, hq_factor, coeff_quad_pow_two_mul, h16c_ab,
    bielliptic_picard_root_ratio hp ι α β]
  ring

end PicardBinomial

section ConcreteWitnesses

/-- Concrete witness for the binomial genus-2 Cartier--Manin matrix at `p = 17`, `c = 2`. -/
theorem cartierManinMatrix_binomial_p17_witness :
    let m := (17 - 1) / 2
    let f : (ZMod 17)[X] := X ^ 5 + C 2 * X
    cartierManinMatrix 17 m 2 f 0 1 = 0 ∧
      cartierManinMatrix 17 m 2 f 1 0 = 0 ∧
      (cartierManinMatrix 17 m 2 f).det ≠ 0 ∧
      cartierManinMatrix 17 m 2 f 0 0 = (2 : ZMod 17) ^ 4 * cartierManinMatrix 17 m 2 f 1 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hp : 4 * 2 ∣ 17 - 1 := ⟨2, by norm_num⟩
  have hc : (2 : ZMod 17) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 17).mp h0); omega
  refine ⟨cartierManinMatrix_binomial_eq_zero_of_ne (p := 17) (g := 2) hp 2 (by decide),
    cartierManinMatrix_binomial_eq_zero_of_ne (p := 17) (g := 2) hp 2 (by decide),
    det_cartierManinMatrix_binomial_ne_zero (p := 17) (g := 2) hp hc, ?_⟩
  simpa using
    (cartierManinMatrix_binomial_even_odd_ratio (p := 17) (g := 2) le_rfl ⟨1, rfl⟩ hp hc).2.1

/-- Concrete witness for the genus-2 palindromic Cartier--Manin ratio at `p = 5`, `a = 1`. -/
theorem coeff_palindromic_genus2_p5_witness :
    let f : (ZMod 5)[X] :=
      X ^ 5 + C ((1 : ZMod 5) - 7) * X ^ 3 + C (4 * (3 - (1 : ZMod 5))) * X
    (f ^ 2).coeff 4 = ((1 : ZMod 5) - 3) ^ 1 * (f ^ 2).coeff 8 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  simpa using coeff_palindromic_genus2_cartierManin (p := 5) (m := 1) (by norm_num) (1 : ZMod 5)

/-- Concrete witness for the bielliptic Picard Cartier--Manin ratio at `p = 7`, `a = 1`, `c = 2`. -/
theorem coeff_bielliptic_picard_p7_witness :
    let f : (ZMod 7)[X] := X ^ 4 + C 1 * X ^ 2 + C 2
    (f ^ 4).coeff 6 = (16 * (2 : ZMod 7) * (1 ^ 2 - 4 * 2)) ^ 1 * (f ^ 2).coeff 6 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  simpa using coeff_bielliptic_picard_cartierManin (p := 7) (m := 1) (by norm_num) (1 : ZMod 7) 2

/-- Concrete witness for the bielliptic Picard ratio at `p = 13`, `a = 3`, `c = 1`. -/
theorem coeff_bielliptic_picard_p13_witness :
    let f : (ZMod 13)[X] := X ^ 4 + C 3 * X ^ 2 + C 1
    (f ^ 8).coeff 12 = (16 * (1 : ZMod 13) * (3 ^ 2 - 4 * 1)) ^ 2 * (f ^ 4).coeff 12 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  simpa using coeff_bielliptic_picard_cartierManin (p := 13) (m := 2) (by norm_num) (3 : ZMod 13) 1

end ConcreteWitnesses

end Polynomial
