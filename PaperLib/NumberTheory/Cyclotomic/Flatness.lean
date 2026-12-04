module

public import PaperLib.Algebra.Polynomial.BivariateShift
public import PaperLib.NumberTheory.Polynomial.KroneckerPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Radical.NatInt

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Flat Polynomials, Cyclotomic Radical Identities, and Migotti's Theorem

This module develops the theory of flat polynomials over linearly ordered rings—polynomials
whose coefficients all have absolute value at most `1`—together with cyclotomic radical expansion
identities, Migotti's theorem on the flatness of cyclotomic polynomials $\Phi_n$ with at most two
odd prime factors, flatness of adjacent cyclotomic products $\Phi_d \Phi_{dp}$, existence of
negative coefficients whenever $n$ has at least two distinct prime factors, and concrete positive
and negative witnesses ($\Phi_{15}$ and $\Phi_{105}$).

## Main declarations

- `Polynomial.IsFlat`: predicate asserting `∀ k : ℕ, |p.coeff k| ≤ 1` over a linearly ordered
  ring, with unfolding and membership API (`isFlat_def`, `isFlat_iff`,
  `IsFlat.abs_coeff_le_one`, `isFlat_iff_coeff_mem`, `IsFlat.coeff_mem`), closure under
  negation, monomial shifts, `comp (-X)`, `expand` for positive dilation, integer-cast maps,
  and bridges to `PaperLib.Polynomial.IsBorweinPoly` and `PaperLib.Polynomial.IsNewmanPoly`.
- `Polynomial.cyclotomic_eq_expand_radical`, `Polynomial.cyclotomic_two_mul_of_odd`: radical
  dilation identity $\Phi_n(X) = \Phi_{\mathrm{rad}(n)}(X^{n / \mathrm{rad}(n)})$ for $n > 0$
  and odd-index sign-flip identity $\Phi_{2m}(X) = \Phi_m(-X)$ for odd $m > 1$, with a
  sharpness witness at $m = 1$.
- `Polynomial.isFlat_cyclotomic_prime`, `Polynomial.isFlat_cyclotomic_primePow`,
  `Polynomial.hasNonnegCoeffs_cyclotomic_primePow`: flatness and coefficient nonnegativity for
  prime-power cyclotomic polynomials $\Phi_{p^k}$ ($k \ge 1$ for nonnegativity, with sharpness
  witness at $k = 0$).
- `Polynomial.isFlat_of_mul_one_sub_X_pow_eq`: coprime factorization flatness criterion for
  polynomials $P \in \mathbb{Z}[X]$ of degree $< u v$ satisfying
  $P(X)(1 - X^u)(1 - X^v) = (1 - X)(1 - X^{u v})$ with $\gcd(u, v) = 1$.
- `Polynomial.isFlat_cyclotomic_of_card_primeFactors_le_two`,
  `Polynomial.isFlat_cyclotomic_of_card_odd_primeFactors_le_two`,
  `Polynomial.isFlat_cyclotomic_mul_prime`: Migotti's flatness theorem for cyclotomic polynomials
  with at most two odd prime factors and flatness of the product $\Phi_d \Phi_{dp}$ when $d$ has
  at most two distinct prime factors and $p$ is prime.
- `Polynomial.exists_coeff_neg_cyclotomic_of_two_le_primeFactors`,
  `Polynomial.not_hasNonnegCoeffs_cyclotomic_of_two_le_primeFactors`,
  `Polynomial.isFlat_cyclotomic_15`, `Polynomial.coeff_seven_cyclotomic_105`,
  `Polynomial.not_isFlat_cyclotomic_105`: existence of negative coefficients whenever $n$ has at
  least two distinct prime factors, and concrete flatness/non-flatness witnesses at $n = 15$ and
  $n = 105$.
-/

public section

namespace Polynomial

/-! ### Flat Polynomials and Closure Properties -/

section IsFlat

/-- A polynomial $p \in R[X]$ over a linearly ordered ring is **flat** if every coefficient has
absolute value at most $1$. -/
@[expose]
def IsFlat {R : Type*} [Ring R] [LinearOrder R] (p : R[X]) : Prop :=
  ∀ k : ℕ, |p.coeff k| ≤ 1

/-- Unapplied unfolding equation for `Polynomial.IsFlat`. -/
theorem isFlat_def {R : Type*} [Ring R] [LinearOrder R] :
    (IsFlat (R := R)) = fun p ↦ ∀ k : ℕ, |p.coeff k| ≤ 1 :=
  rfl

/-- Characterization of `Polynomial.IsFlat` in terms of coefficient bounds. -/
@[simp, grind =]
theorem isFlat_iff {R : Type*} [Ring R] [LinearOrder R] (p : R[X]) :
    p.IsFlat ↔ ∀ k : ℕ, |p.coeff k| ≤ 1 :=
  Iff.rfl

/-- Extracts the coefficient bound `|p.coeff k| ≤ 1` from `p.IsFlat`. -/
theorem IsFlat.abs_coeff_le_one {R : Type*} [Ring R] [LinearOrder R] {p : R[X]}
    (hp : p.IsFlat) (k : ℕ) : |p.coeff k| ≤ 1 :=
  hp k

/-- Over $\mathbb{Z}$, a polynomial is flat if and only if every coefficient lies in
$\{-1, 0, 1\}$. -/
theorem isFlat_iff_coeff_mem (p : ℤ[X]) :
    p.IsFlat ↔ ∀ k : ℕ, p.coeff k ∈ ({-1, 0, 1} : Set ℤ) := by
  simp only [isFlat_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hp k
    have hk := abs_le.mp (hp k)
    omega
  · intro hp k
    rcases hp k with h | h | h <;> simp [h]

/-- Every coefficient of a flat integer polynomial belongs to $\{-1, 0, 1\}$. -/
theorem IsFlat.coeff_mem {p : ℤ[X]} (hp : p.IsFlat) (k : ℕ) :
    p.coeff k ∈ ({-1, 0, 1} : Set ℤ) :=
  (isFlat_iff_coeff_mem p).mp hp k

private lemma abs_zero_le_one {R : Type*} [Ring R] [LinearOrder R] [ZeroLEOneClass R] :
    |(0 : R)| ≤ 1 := by
  change (0 : R) ⊔ -(0 : R) ≤ 1
  rw [neg_zero, sup_idem]
  exact zero_le_one

/-- The zero polynomial is flat over any linearly ordered ring with $0 \le 1$. -/
theorem isFlat_zero {R : Type*} [Ring R] [LinearOrder R] [ZeroLEOneClass R] :
    (0 : R[X]).IsFlat := by
  intro k
  rw [coeff_zero]
  exact abs_zero_le_one

/-- The constant polynomial $1$ is flat over any linearly ordered ring with ordered addition and
$0 \le 1$. -/
theorem isFlat_one {R : Type*} [Ring R] [LinearOrder R] [IsOrderedAddMonoid R]
    [ZeroLEOneClass R] : (1 : R[X]).IsFlat := by
  intro k
  rw [coeff_one]
  split_ifs
  · exact abs_le.mpr ⟨neg_le_self zero_le_one, le_rfl⟩
  · exact abs_zero_le_one

/-- The indeterminate $X$ is flat over any linearly ordered ring with ordered addition and
$0 \le 1$. -/
theorem isFlat_X {R : Type*} [Ring R] [LinearOrder R] [IsOrderedAddMonoid R]
    [ZeroLEOneClass R] : (X : R[X]).IsFlat := by
  intro k
  rw [coeff_X]
  split_ifs
  · exact abs_le.mpr ⟨neg_le_self zero_le_one, le_rfl⟩
  · exact abs_zero_le_one

/-- Every monomial power $X^n$ is flat over any linearly ordered ring with ordered addition and
$0 \le 1$. -/
theorem isFlat_X_pow {R : Type*} [Ring R] [LinearOrder R] [IsOrderedAddMonoid R]
    [ZeroLEOneClass R] (n : ℕ) : ((X : R[X]) ^ n).IsFlat := by
  intro k
  rw [coeff_X_pow]
  split_ifs
  · exact abs_le.mpr ⟨neg_le_self zero_le_one, le_rfl⟩
  · exact abs_zero_le_one

/-- Negating a flat polynomial preserves flatness. -/
theorem IsFlat.neg {R : Type*} [Ring R] [LinearOrder R] {p : R[X]}
    (hp : p.IsFlat) : (-p).IsFlat := by
  intro k
  rw [coeff_neg, abs_neg]
  exact hp k

/-- Left-multiplying a flat polynomial by $X^m$ preserves flatness. -/
theorem IsFlat.X_pow_mul {R : Type*} [Ring R] [LinearOrder R] [ZeroLEOneClass R] {p : R[X]}
    (hp : p.IsFlat) (m : ℕ) : (X ^ m * p).IsFlat := by
  intro k
  rw [coeff_X_pow_mul']
  split_ifs
  · exact hp (k - m)
  · exact abs_zero_le_one

/-- Right-multiplying a flat polynomial by $X^m$ preserves flatness. -/
theorem IsFlat.mul_X_pow {R : Type*} [Ring R] [LinearOrder R] [ZeroLEOneClass R] {p : R[X]}
    (hp : p.IsFlat) (m : ℕ) : (p * X ^ m).IsFlat := by
  intro k
  rw [coeff_mul_X_pow']
  split_ifs
  · exact hp (k - m)
  · exact abs_zero_le_one

private lemma coeff_comp_neg_X {R : Type*} [Ring R] (p : R[X]) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1 : R) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [add_comp, coeff_add, hf, hg, mul_add]
  | monomial n a =>
    have hneg : (-X : R[X]) ^ n = C ((-1 : R) ^ n) * X ^ n := by
      rw [neg_pow, ← map_one (C : R →+* R[X]), ← map_neg, ← map_pow]
    have hcomm : a * (-1 : R) ^ n = (-1 : R) ^ n * a :=
      ((Commute.neg_one_right a).pow_right n).eq
    rw [monomial_comp, hneg, ← mul_assoc, ← C_mul, hcomm, C_mul_X_pow_eq_monomial,
      coeff_monomial_apply, coeff_monomial_apply]
    split_ifs with h
    · subst h
      rfl
    · rw [mul_zero]

/-- Substituting $-X$ for $X$ in a flat polynomial preserves flatness. -/
theorem IsFlat.comp_neg_X {R : Type*} [Ring R] [LinearOrder R]
    {p : R[X]} (hp : p.IsFlat) : (p.comp (-X)).IsFlat := by
  intro k
  rw [coeff_comp_neg_X]
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow, one_mul]
    exact hp k
  · rw [hk.neg_one_pow, neg_one_mul, abs_neg]
    exact hp k

/-- Dilating a flat polynomial by $X \mapsto X^m$ for $m > 0$ preserves flatness. -/
theorem IsFlat.expand {R : Type*} [CommRing R] [LinearOrder R] [ZeroLEOneClass R] {p : R[X]}
    (hp : p.IsFlat) {m : ℕ} (hm : 0 < m) : (expand R m p).IsFlat := by
  intro k
  rw [coeff_expand hm]
  split_ifs
  · exact hp (k / m)
  · exact abs_zero_le_one

/-- For every $n \in \mathbb{N}$, $X^n - 1$ is flat over any linearly ordered ring with ordered
addition and $0 \le 1$. -/
theorem isFlat_X_pow_sub_one {R : Type*} [Ring R] [LinearOrder R] [IsOrderedAddMonoid R]
    [ZeroLEOneClass R] (n : ℕ) : (X ^ n - 1 : R[X]).IsFlat := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [pow_zero, sub_self]
    exact isFlat_zero
  · intro k
    rw [coeff_sub, coeff_X_pow, coeff_one]
    split_ifs with h1 h2 h2
    · exact absurd (h1.symm.trans h2) hn
    · rw [sub_zero]
      exact abs_le.mpr ⟨neg_le_self zero_le_one, le_rfl⟩
    · rw [zero_sub, abs_neg]
      exact abs_le.mpr ⟨neg_le_self zero_le_one, le_rfl⟩
    · rw [sub_self]
      exact abs_zero_le_one

/-- Mapping a flat integer polynomial into any linearly ordered ring with ordered addition and
$0 \le 1$ yields a flat polynomial. -/
theorem IsFlat.map_intCast {R : Type*} [Ring R] [LinearOrder R] [IsOrderedAddMonoid R]
    [ZeroLEOneClass R] {p : ℤ[X]} (hp : p.IsFlat) :
    (p.map (Int.castRingHom R)).IsFlat := by
  intro k
  rw [coeff_map]
  rcases hp.coeff_mem k with h | h | h <;> rw [h]
  · rw [map_neg, map_one, abs_neg]
    exact abs_le.mpr ⟨neg_le_self zero_le_one, le_rfl⟩
  · rw [map_zero]
    exact abs_zero_le_one
  · rw [map_one]
    exact abs_le.mpr ⟨neg_le_self zero_le_one, le_rfl⟩

/-- Every Borwein polynomial is flat. -/
theorem IsBorweinPoly.isFlat {p : ℤ[X]} (hp : PaperLib.Polynomial.IsBorweinPoly p) : p.IsFlat :=
  hp.abs_coeff_le_one

/-- Every Newman polynomial is flat. -/
theorem IsNewmanPoly.isFlat {p : ℤ[X]} (hp : PaperLib.Polynomial.IsNewmanPoly p) : p.IsFlat :=
  IsBorweinPoly.isFlat hp.isBorweinPoly

/-- A flat integer polynomial with nonzero constant term is a Borwein polynomial. -/
theorem IsFlat.isBorweinPoly_of_coeff_zero_ne_zero {p : ℤ[X]} (hp : p.IsFlat)
    (hp0 : p.coeff 0 ≠ 0) : PaperLib.Polynomial.IsBorweinPoly p := by
  rw [PaperLib.Polynomial.isBorweinPoly_iff]
  refine ⟨fun k ↦ ?_, hp0⟩
  rcases hp.coeff_mem k with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- A flat integer polynomial with nonnegative coefficients and constant term $1$ is a Newman
polynomial. -/
theorem IsFlat.isNewmanPoly_of_hasNonnegCoeffs {p : ℤ[X]} (hp : p.IsFlat)
    (hpos : p.HasNonnegCoeffs) (hp0 : p.coeff 0 = 1) : PaperLib.Polynomial.IsNewmanPoly p := by
  rw [PaperLib.Polynomial.isNewmanPoly_iff]
  refine ⟨fun k ↦ ?_, hp0⟩
  have h0 : 0 ≤ p.coeff k := hpos.coeff_nonneg k
  rcases hp.coeff_mem k with h | h | h
  · omega
  · exact Or.inl h
  · exact Or.inr h

/-- Negative witness: the constant polynomial $C(2) \in \mathbb{Z}[X]$ is not flat. -/
theorem not_isFlat_C_two : ¬ (C (2 : ℤ)).IsFlat := by
  intro h
  have h0 := h 0
  simp at h0

/-- Sharpness witness for the positivity hypothesis $0 < m$ in `Polynomial.IsFlat.expand`:
for the flat polynomial $X + 1$, dilation by $m = 0$ yields $C(2)$, which is not flat. -/
theorem not_isFlat_expand_zero : ¬ (expand ℤ 0 (X + 1 : ℤ[X])).IsFlat := by
  rw [expand_zero]
  simpa using not_isFlat_C_two

end IsFlat

/-! ### Cyclotomic Radical, Parity, and Prime-Power Identities -/

section CyclotomicIdentities

open UniqueFactorizationMonoid

private lemma cyclotomic_mul_eq_expand_of_primeFactors_subset {R : Type*} [CommRing R] :
    ∀ m : ℕ, 0 < m → ∀ k : ℕ, 0 < k → m.primeFactors ⊆ k.primeFactors →
      cyclotomic (k * m) R = expand R m (cyclotomic k R) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm k hk hsub
    rcases eq_or_ne m 1 with rfl | hm1
    · rw [mul_one, expand_one]
    · have hm_gt : 1 < m := lt_of_le_of_ne hm hm1.symm
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hpm : p ∣ m := Nat.minFac_dvd m
      let m' := m / p
      have hm'_mul : m' * p = m := Nat.div_mul_cancel hpm
      have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm hpm) hp.pos
      have hm'_lt : m' < m := by
        calc
          m' < m' * p := lt_mul_of_one_lt_right hm'_pos hp.one_lt
          _ = m := hm'_mul
      have hpmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩
      have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors (hsub hpmem)
      have hm'_sub : m'.primeFactors ⊆ k.primeFactors :=
        (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpm) hm.ne').trans hsub
      have ih' := ih m' hm'_lt hm'_pos k hk hm'_sub
      calc
        cyclotomic (k * m) R = cyclotomic (k * m' * p) R := by
          rw [← hm'_mul, mul_assoc]
        _ = expand R p (cyclotomic (k * m') R) :=
          (cyclotomic_expand_eq_cyclotomic hp (dvd_mul_of_dvd_left hpk m') R).symm
        _ = expand R p (expand R m' (cyclotomic k R)) := by rw [ih']
        _ = expand R (p * m') (cyclotomic k R) := (expand_mul p m' (cyclotomic k R)).symm
        _ = expand R m (cyclotomic k R) := by rw [mul_comm p m', hm'_mul]

/-- Every positive-index cyclotomic polynomial is the dilation of the radical-index cyclotomic
polynomial: $\Phi_n(X) = \Phi_{\mathrm{rad}(n)}(X^{n / \mathrm{rad}(n)})$. -/
theorem cyclotomic_eq_expand_radical {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] :
    cyclotomic n R = expand R (n / radical n) (cyclotomic (radical n) R) := by
  have hrad_pos : 0 < radical n := Nat.radical_pos n
  have hrad_dvd : radical n ∣ n := radical_dvd_self
  have hm_pos : 0 < n / radical n := Nat.div_pos (Nat.le_of_dvd hn hrad_dvd) hrad_pos
  have hsub : (n / radical n).primeFactors ⊆ (radical n).primeFactors := by
    rw [Nat.primeFactors_radical]
    exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd hrad_dvd) hn.ne'
  calc
    cyclotomic n R = cyclotomic (radical n * (n / radical n)) R := by
      rw [Nat.mul_div_cancel' hrad_dvd]
    _ = expand R (n / radical n) (cyclotomic (radical n) R) :=
      cyclotomic_mul_eq_expand_of_primeFactors_subset (n / radical n) hm_pos (radical n)
        hrad_pos hsub

private lemma isPrimitiveRoot_neg_two_mul_iff {m : ℕ} (hm : Odd m) (hm1 : 1 < m) (ζ : ℂ) :
    IsPrimitiveRoot (-ζ) (2 * m) ↔ IsPrimitiveRoot ζ m := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm1
  have hcop : m.Coprime 2 := hm.coprime_two_right
  constructor
  · intro h
    refine (IsPrimitiveRoot.iff_def ζ m).mpr ⟨?_, ?_⟩
    · have hsq : ((-ζ) ^ m) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm m 2]
        exact h.pow_eq_one
      have hne : (-ζ) ^ m ≠ 1 := h.pow_ne_one_of_pos_of_lt hm0.ne' (by omega)
      have hneg1 : (-ζ) ^ m = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne
      rw [neg_pow, hm.neg_one_pow, neg_one_mul] at hneg1
      exact neg_inj.mp hneg1
    · intro l hl
      have h2l : (-ζ) ^ (2 * l) = 1 := by
        rw [pow_mul, neg_sq, ← pow_mul, mul_comm 2 l, pow_mul, hl, one_pow]
      exact Nat.dvd_of_mul_dvd_mul_left two_pos (h.dvd_of_pow_eq_one (2 * l) h2l)
  · intro h
    refine (IsPrimitiveRoot.iff_def (-ζ) (2 * m)).mpr ⟨?_, ?_⟩
    · rw [pow_mul, neg_sq, ← pow_mul, mul_comm 2 m, pow_mul, h.pow_eq_one, one_pow]
    · intro l hl
      have h2l : ζ ^ (2 * l) = 1 := by
        rw [pow_mul, ← neg_sq, ← pow_mul, mul_comm 2 l, pow_mul, hl, one_pow]
      have hml : m ∣ l := hcop.dvd_of_dvd_mul_left (h.dvd_of_pow_eq_one (2 * l) h2l)
      have h2l_dvd : 2 ∣ l := by
        by_contra hnot
        have hlodd : Odd l := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hnot)
        have hζl : ζ ^ l = 1 := (h.pow_eq_one_iff_dvd l).mpr hml
        rw [neg_pow, hlodd.neg_one_pow, hζl, mul_one] at hl
        norm_num at hl
      exact hcop.symm.mul_dvd_of_dvd_of_dvd h2l_dvd hml

/-- For an odd integer $m > 1$, $\Phi_{2m}(X) = \Phi_m(-X)$ over any commutative ring. -/
theorem cyclotomic_two_mul_of_odd {m : ℕ} (hm : Odd m) (hm1 : 1 < m) (R : Type*)
    [CommRing R] : cyclotomic (2 * m) R = (cyclotomic m R).comp (-X) := by
  suffices hZ : cyclotomic (2 * m) ℤ = (cyclotomic m ℤ).comp (-X) by
    rw [← map_cyclotomic_int (2 * m) R, hZ, map_comp, Polynomial.map_neg, map_X,
      map_cyclotomic_int]
  symm
  apply int_cyclotomic_unique
  rw [map_comp, Polynomial.map_neg, map_X, map_cyclotomic_int]
  have hm0 : 0 < m := lt_trans zero_lt_one hm1
  have hm2 : 2 < m := by
    by_contra hle
    have : m = 2 := by omega
    subst this
    exact absurd hm (by decide)
  have h2m0 : 2 * m ≠ 0 := by omega
  have hprim_m := Complex.isPrimitiveRoot_exp m hm0.ne'
  have hprim_2m := Complex.isPrimitiveRoot_exp (2 * m) h2m0
  rw [← (int_cyclotomic_spec (2 * m)).1, map_cyclotomic_int]
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hprim_m,
    cyclotomic_eq_prod_X_sub_primitiveRoots hprim_2m, prod_comp]
  simp only [sub_comp, X_comp, C_comp]
  have hneg :
      ∏ ν ∈ primitiveRoots m ℂ, ((-X - C ν) : ℂ[X]) =
        ∏ ν ∈ primitiveRoots m ℂ, (-(X - C (-ν)) : ℂ[X]) := by
    refine Finset.prod_congr rfl fun ν _ ↦ ?_
    rw [C_neg]
    ring
  rw [hneg, Finset.prod_neg]
  have heven : Even (primitiveRoots m ℂ).card := by
    rw [Complex.card_primitiveRoots]
    exact Nat.totient_even hm2
  rw [heven.neg_one_pow, one_mul]
  refine Finset.prod_bij (fun ν _ ↦ -ν) ?_ ?_ ?_ ?_
  · intro ν hν
    rw [mem_primitiveRoots (by omega)]
    have hν' := (mem_primitiveRoots hm0).mp hν
    exact (isPrimitiveRoot_neg_two_mul_iff hm hm1 ν).mpr hν'
  · intro ν₁ _ ν₂ _ hEq
    exact neg_injective hEq
  · intro μ hμ
    refine ⟨-μ, ?_, neg_neg μ⟩
    rw [mem_primitiveRoots hm0]
    have hμ' := (mem_primitiveRoots (by omega)).mp hμ
    rw [← isPrimitiveRoot_neg_two_mul_iff hm hm1 (-μ), neg_neg]
    exact hμ'
  · intro _ _
    rfl

/-- Sharpness witness for $1 < m$ in `Polynomial.cyclotomic_two_mul_of_odd`: at $m = 1$,
$\Phi_2(X) = X + 1 \neq -X - 1 = \Phi_1(-X)$. -/
theorem cyclotomic_two_ne_cyclotomic_one_comp_neg_X :
    cyclotomic 2 ℤ ≠ (cyclotomic 1 ℤ).comp (-X) := by
  simp only [cyclotomic_two, cyclotomic_one, sub_comp, X_comp, one_comp]
  intro h
  have h0 := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) h
  norm_num at h0

end CyclotomicIdentities

/-! ### Prime-Power Cyclotomic Polynomials and the Coprime Factorization Criterion -/

section PrimePowerAndCriterion

private lemma coeff_sum_X_pow_inj {R ι : Type*} [Ring R] (S : Finset ι) (f : ι → ℕ)
    (hinj : Set.InjOn f S) (k : ℕ) :
    (∑ x ∈ S, (X : R[X]) ^ f x).coeff k = if ∃ x ∈ S, f x = k then 1 else 0 := by
  classical
  rw [finsetSum_coeff]
  simp_rw [coeff_X_pow]
  split_ifs with hk
  · obtain ⟨x₀, hx₀, rfl⟩ := hk
    rw [Finset.sum_eq_single x₀]
    · simp
    · intro y hy hne
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj hy hx₀ h.symm) hne)]
    · intro hx0_not
      exact absurd hx₀ hx0_not
  · refine Finset.sum_eq_zero fun x hx ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨x, hx, h.symm⟩ hk

private lemma isFlat_sum_X_pow_inj {R ι : Type*} [Ring R] [LinearOrder R]
    [IsOrderedAddMonoid R] [ZeroLEOneClass R] (S : Finset ι) (f : ι → ℕ)
    (hinj : Set.InjOn f S) : (∑ x ∈ S, (X : R[X]) ^ f x).IsFlat := by
  intro k
  rw [coeff_sum_X_pow_inj S f hinj k]
  split_ifs
  · exact abs_le.mpr ⟨neg_le_self zero_le_one, le_rfl⟩
  · exact abs_zero_le_one

private lemma hasNonnegCoeffs_sum_X_pow {R ι : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedAddMonoid R] [ZeroLEOneClass R] (S : Finset ι) (f : ι → ℕ) :
    (∑ x ∈ S, (X : R[X]) ^ f x).HasNonnegCoeffs :=
  HasNonnegCoeffs.sum S fun x _ ↦ hasNonnegCoeffs_X_pow (f x)

/-- Every prime-index cyclotomic polynomial $\Phi_p$ is flat. -/
theorem isFlat_cyclotomic_prime {p : ℕ} (hp : p.Prime) (R : Type*) [CommRing R] [LinearOrder R]
    [IsOrderedAddMonoid R] [ZeroLEOneClass R] : (cyclotomic p R).IsFlat := by
  have : Fact p.Prime := ⟨hp⟩
  rw [cyclotomic_prime R p]
  exact isFlat_sum_X_pow_inj (Finset.range p) id fun _ _ _ _ h ↦ h

/-- Every prime-power cyclotomic polynomial $\Phi_{p^k}$ is flat. -/
theorem isFlat_cyclotomic_primePow {p k : ℕ} (hp : p.Prime) (R : Type*) [CommRing R]
    [LinearOrder R] [IsOrderedAddMonoid R] [ZeroLEOneClass R] : (cyclotomic (p ^ k) R).IsFlat := by
  rcases k with _ | m
  · rw [pow_zero, cyclotomic_one]
    have hsub : (X - 1 : R[X]) = X ^ 1 - 1 := by rw [pow_one]
    rw [hsub]
    exact isFlat_X_pow_sub_one 1
  · rw [cyclotomic_prime_pow_eq_geom_sum hp]
    simp_rw [← pow_mul]
    exact isFlat_sum_X_pow_inj (Finset.range p) (fun i ↦ p ^ m * i)
      fun a _ b _ h ↦ mul_left_cancel₀ (pow_ne_zero m hp.ne_zero) h

/-- Every prime-power cyclotomic polynomial $\Phi_{p^k}$ with $k \ge 1$ has nonnegative
coefficients. -/
theorem hasNonnegCoeffs_cyclotomic_primePow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (R : Type*)
    [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R] [ZeroLEOneClass R] :
    (cyclotomic (p ^ k) R).HasNonnegCoeffs := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [cyclotomic_prime_pow_eq_geom_sum hp]
  simp_rw [← pow_mul]
  exact hasNonnegCoeffs_sum_X_pow (Finset.range p) fun i ↦ p ^ m * i

/-- Sharpness witness for $1 \le k$ in `Polynomial.hasNonnegCoeffs_cyclotomic_primePow`:
$\Phi_1(X) = X - 1$ does not have nonnegative coefficients. -/
theorem not_hasNonnegCoeffs_cyclotomic_one : ¬ (cyclotomic 1 ℤ).HasNonnegCoeffs := by
  intro h
  have h0 := h.coeff_nonneg 0
  simp [cyclotomic_one] at h0

private lemma zero_or_one_mul_one_sub_X_isFlat {R : ℤ[X]}
    (hR : ∀ k : ℕ, R.coeff k = 0 ∨ R.coeff k = 1) : ((1 - X) * R).IsFlat := by
  intro k
  rw [sub_mul, one_mul, mul_comm X R, coeff_sub]
  rcases k with _ | m
  · rw [coeff_mul_X_zero, sub_zero]
    rcases hR 0 with h | h <;> simp [h]
  · rw [coeff_mul_X]
    rcases hR (m + 1) with h1 | h1 <;> rcases hR m with h2 | h2 <;> simp [h1, h2]

/-- Coprime factorization flatness criterion: if $u, v > 0$ are coprime and $P \in \mathbb{Z}[X]$
satisfies $\deg(P) < u v$ and $P(X)(1 - X^u)(1 - X^v) = (1 - X)(1 - X^{uv})$, then $P$ is
flat. -/
theorem isFlat_of_mul_one_sub_X_pow_eq {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (huv : u.Coprime v)
    {P : ℤ[X]} (hdeg : P.natDegree < u * v)
    (heq : P * (1 - X ^ u) * (1 - X ^ v) = (1 - X) * (1 - X ^ (u * v))) : P.IsFlat := by
  let S : Finset (ℕ × ℕ) :=
    (Finset.range v ×ˢ Finset.range u).filter fun p ↦ p.1 * u + p.2 * v < u * v
  let R : ℤ[X] := ∑ p ∈ S, X ^ (p.1 * u + p.2 * v)
  have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ p.1 * u + p.2 * v) S := by
    intro p₁ hp₁ p₂ hp₂ hsum
    have hp₁' := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1)
    have hp₂' := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1)
    have hj₁ : p₁.2 < u := Finset.mem_range.mp hp₁'.2
    have hj₂ : p₂.2 < u := Finset.mem_range.mp hp₂'.2
    have haux : ∀ a b : ℕ × ℕ, a.2 < u → b.2 < u → a.2 ≤ b.2 →
        a.1 * u + a.2 * v = b.1 * u + b.2 * v → a = b := by
      intro a b _ hbu hab hEq
      have hmul : (a.1 - b.1) * u = (b.2 - a.2) * v := by
        zify [hab]
        have hle : b.1 ≤ a.1 := by
          have : b.1 * u ≤ a.1 * u := by nlinarith
          exact Nat.le_of_mul_le_mul_right this hu
        zify [hle]
        linarith
      have hdvd : u ∣ b.2 - a.2 := huv.dvd_of_dvd_mul_right ⟨a.1 - b.1, by linarith [hmul]⟩
      have hj_eq : a.2 = b.2 := by
        have hlt : b.2 - a.2 < u := by omega
        have h0 : b.2 - a.2 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
      have hi_eq : a.1 = b.1 := by
        rw [hj_eq] at hEq
        exact mul_right_cancel₀ hu.ne' (Nat.add_right_cancel hEq)
      exact Prod.ext hi_eq hj_eq
    rcases le_total p₁.2 p₂.2 with hle | hle
    · exact haux p₁ p₂ hj₁ hj₂ hle hsum
    · exact (haux p₂ p₁ hj₂ hj₁ hle hsum.symm).symm
  have hR_coeff : ∀ k : ℕ, R.coeff k = 0 ∨ R.coeff k = 1 := by
    intro k
    rw [coeff_sum_X_pow_inj S (fun p ↦ p.1 * u + p.2 * v) hinj k]
    split_ifs <;> simp
  have h1XR_flat : ((1 - X) * R).IsFlat := zero_or_one_mul_one_sub_X_isFlat hR_coeff
  let m : ℕ → ℕ := fun j ↦ ((u - j) * v + u - 1) / u
  have hm_iff : ∀ j ∈ Finset.range u, ∀ i : ℕ, i < m j ↔ i * u + j * v < u * v := by
    intro j hj i
    have hju : j < u := Finset.mem_range.mp hj
    have h1 : 1 ≤ (u - j) * v := Nat.mul_pos (Nat.sub_pos_of_lt hju) hv
    have hsub : (u - j) * v = u * v - j * v := Nat.sub_mul u j v
    have hjv : j * v ≤ u * v := Nat.mul_le_mul_right v hju.le
    dsimp only [m]
    rw [← Nat.add_one_le_iff, Nat.le_div_iff_mul_le hu, add_mul, one_mul]
    omega
  have hm_ge : ∀ j ∈ Finset.range u, u * v ≤ m j * u + j * v := by
    intro j hj
    have hnot : ¬ (m j * u + j * v < u * v) := by
      rw [← hm_iff j hj (m j)]
      exact lt_irrefl _
    exact le_of_not_gt hnot
  have hR_eq : R = ∑ j ∈ Finset.range u, X ^ (j * v) * ∑ i ∈ Finset.range (m j), (X ^ u) ^ i := by
    dsimp only [R, S]
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hfilt :
        (Finset.range v).filter (fun i ↦ i * u + j * v < u * v) = Finset.range (m j) := by
      ext i
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, hm_iff j hj i]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      have : i * u < v * u := by nlinarith
      exact Nat.lt_of_mul_lt_mul_right this
    rw [← Finset.sum_filter, hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [← pow_mul, ← pow_add, add_comm (j * v), mul_comm u i]
  let Q : ℤ[X] := (1 - X ^ v) * ∑ j ∈ Finset.range u, X ^ (m j * u + j * v - u * v)
  have hRQ : R * (1 - X ^ u) * (1 - X ^ v) = (1 - X ^ (u * v)) - X ^ (u * v) * Q := by
    have h1 : R * (1 - X ^ u) = (∑ j ∈ Finset.range u, (X ^ v) ^ j) -
        X ^ (u * v) * ∑ j ∈ Finset.range u, X ^ (m j * u + j * v - u * v) := by
      rw [hR_eq, Finset.sum_mul]
      have hterm :
          (∑ j ∈ Finset.range u,
            ((X : ℤ[X]) ^ (j * v) * ∑ i ∈ Finset.range (m j), (X ^ u) ^ i) * (1 - X ^ u)) =
          (∑ j ∈ Finset.range u, (X ^ v) ^ j) -
            ∑ j ∈ Finset.range u, X ^ (m j * u + j * v) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc, geom_sum_mul_neg, mul_sub, mul_one]
        congr 1
        · rw [mul_comm j v, pow_mul]
        · rw [← pow_mul, ← pow_add, add_comm (j * v), mul_comm u (m j)]
      rw [hterm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← pow_add, add_tsub_cancel_of_le (hm_ge j hj)]
    calc
      R * (1 - X ^ u) * (1 - X ^ v)
          = ((∑ j ∈ Finset.range u, (X ^ v) ^ j) -
              X ^ (u * v) * ∑ j ∈ Finset.range u, X ^ (m j * u + j * v - u * v)) *
            (1 - X ^ v) := by rw [h1]
      _ = (∑ j ∈ Finset.range u, (X ^ v) ^ j) * (1 - X ^ v) -
            X ^ (u * v) * ((1 - X ^ v) * ∑ j ∈ Finset.range u, X ^ (m j * u + j * v - u * v)) := by
          ring
      _ = (1 - X ^ (u * v)) - X ^ (u * v) * Q := by
          rw [geom_sum_mul_neg, ← pow_mul, mul_comm v u]
  let F : ℤ[X] := (1 - X) * R - P
  let G : ℤ[X] := (1 - X ^ u) * (1 - X ^ v)
  have hFG : F * G = X ^ (u * v) * (-(1 - X) * Q) := by
    calc
      F * G = (1 - X) * (R * (1 - X ^ u) * (1 - X ^ v)) - P * (1 - X ^ u) * (1 - X ^ v) := by
          dsimp only [F, G]
          ring
      _ = (1 - X) * ((1 - X ^ (u * v)) - X ^ (u * v) * Q) - (1 - X) * (1 - X ^ (u * v)) := by
          rw [hRQ, heq]
      _ = X ^ (u * v) * (-(1 - X) * Q) := by ring
  have hG0 : G.coeff 0 = 1 := by
    dsimp only [G]
    rw [mul_coeff_zero, coeff_sub, AddMonoidAlgebra.coeff_one_zero, coeff_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hu.ne'),
      coeff_sub, AddMonoidAlgebra.coeff_one_zero, coeff_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hv.ne')]
    ring
  have hF_zero : ∀ k : ℕ, k < u * v → F.coeff k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have h0 : (F * G).coeff k = 0 := by
        rw [hFG, coeff_X_pow_mul']
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hk)
      rw [coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ F.coeff i * G.coeff j),
        Finset.sum_range_succ] at h0
      have hsum0 : (∑ i ∈ Finset.range k, F.coeff i * G.coeff (k - i)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hik : i < k := Finset.mem_range.mp hi
        rw [ih i hik (lt_trans hik hk), zero_mul]
      rw [hsum0, zero_add, Nat.sub_self, hG0, mul_one] at h0
      exact h0
  intro k
  by_cases hk : k < u * v
  · have hFk := hF_zero k hk
    have hPk : P.coeff k = ((1 - X) * R).coeff k := by
      dsimp only [F] at hFk
      rw [coeff_sub] at hFk
      omega
    rw [hPk]
    exact h1XR_flat k
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (not_lt.mp hk))]
    exact abs_zero_le_one

end PrimePowerAndCriterion

/-! ### Migotti's Theorem, Adjacent Products, and Concrete Witnesses -/

section MigottiAndWitnesses

open UniqueFactorizationMonoid

private lemma cyclotomic_prime_mul_prime_mul_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    cyclotomic (p * q) ℤ * (1 - X ^ p) * (1 - X ^ q) = (1 - X) * (1 - X ^ (p * q)) := by
  have hndvd : ¬ q ∣ p := fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  have hexp : expand ℤ q (cyclotomic p ℤ) = cyclotomic (p * q) ℤ * cyclotomic p ℤ :=
    cyclotomic_expand_eq_cyclotomic_mul hq hndvd ℤ
  have hp_fac : cyclotomic p ℤ * (X - 1) = X ^ p - 1 := by
    have : Fact p.Prime := ⟨hp⟩
    exact cyclotomic_prime_mul_X_sub_one ℤ p
  have hq_fac : expand ℤ q (cyclotomic p ℤ) * (X ^ q - 1) = X ^ (p * q) - 1 := by
    have h1 := congr_arg (expand ℤ q) hp_fac
    simpa only [map_mul, map_sub, expand_X, map_one, map_pow, ← pow_mul, mul_comm q p] using h1
  calc
    cyclotomic (p * q) ℤ * (1 - X ^ p) * (1 - X ^ q)
        = cyclotomic (p * q) ℤ * (X ^ p - 1) * (X ^ q - 1) := by ring
    _ = cyclotomic (p * q) ℤ * (cyclotomic p ℤ * (X - 1)) * (X ^ q - 1) := by rw [hp_fac]
    _ = (cyclotomic (p * q) ℤ * cyclotomic p ℤ) * (X ^ q - 1) * (X - 1) := by ring
    _ = expand ℤ q (cyclotomic p ℤ) * (X ^ q - 1) * (X - 1) := by rw [hexp]
    _ = (X ^ (p * q) - 1) * (X - 1) := by rw [hq_fac]
    _ = (1 - X) * (1 - X ^ (p * q)) := by ring

/-- If $n \in \mathbb{N}$ has at most two distinct prime factors, then $\Phi_n$ is flat. -/
theorem isFlat_cyclotomic_of_card_primeFactors_le_two {n : ℕ} (hn : n.primeFactors.card ≤ 2)
    (R : Type*) [CommRing R] [LinearOrder R] [IsOrderedAddMonoid R] [ZeroLEOneClass R] :
    (cyclotomic n R).IsFlat := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [cyclotomic_zero]
    exact isFlat_one
  rw [cyclotomic_eq_expand_radical hn_pos R]
  have hrad_pos : 0 < radical n := Nat.radical_pos n
  have hrad_dvd : radical n ∣ n := radical_dvd_self
  have hquot_pos : 0 < n / radical n := Nat.div_pos (Nat.le_of_dvd hn_pos hrad_dvd) hrad_pos
  refine IsFlat.expand ?_ hquot_pos
  have hrad_eq : radical n = ∏ p ∈ n.primeFactors, p := Nat.radical_eq_prod_primeFactors
  have hcard : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 := by
    omega
  rcases hcard with hc | hc | hc
  · rw [Finset.card_eq_zero] at hc
    rw [hrad_eq, hc, Finset.prod_empty, cyclotomic_one]
    have hsub : (X - 1 : R[X]) = X ^ 1 - 1 := by rw [pow_one]
    rw [hsub]
    exact isFlat_X_pow_sub_one 1
  · obtain ⟨p, hp_set⟩ := Finset.card_eq_one.mp hc
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (hp_set ▸ Finset.mem_singleton_self p)
    rw [hrad_eq, hp_set, Finset.prod_singleton]
    exact isFlat_cyclotomic_prime hp R
  · obtain ⟨p, q, hpq, hpq_set⟩ := Finset.card_eq_two.mp hc
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (hpq_set ▸ Finset.mem_insert_self p {q})
    have hq : q.Prime := Nat.prime_of_mem_primeFactors
      (hpq_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    rw [hrad_eq, hpq_set, Finset.prod_pair hpq, ← map_cyclotomic_int]
    refine IsFlat.map_intCast ?_
    have hcop : p.Coprime q :=
      hp.coprime_iff_not_dvd.mpr fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
    have hdeg : (cyclotomic (p * q) ℤ).natDegree < p * q := by
      rw [natDegree_cyclotomic, Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
      exact mul_lt_mul'' (Nat.sub_lt hp.pos one_pos) (Nat.sub_lt hq.pos one_pos)
        (Nat.zero_le _) (Nat.zero_le _)
    exact isFlat_of_mul_one_sub_X_pow_eq hp.pos hq.pos hcop hdeg
      (cyclotomic_prime_mul_prime_mul_eq hp hq hpq)

/-- **Migotti's theorem**: if $n \in \mathbb{N}$ has at most two distinct odd prime factors, then
$\Phi_n$ is flat. -/
theorem isFlat_cyclotomic_of_card_odd_primeFactors_le_two {n : ℕ}
    (hodd : (n.primeFactors.erase 2).card ≤ 2) (R : Type*) [CommRing R] [LinearOrder R]
    [IsOrderedAddMonoid R] [ZeroLEOneClass R] : (cyclotomic n R).IsFlat := by
  by_cases hn_le : n.primeFactors.card ≤ 2
  · exact isFlat_cyclotomic_of_card_primeFactors_le_two hn_le R
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [cyclotomic_zero]
    exact isFlat_one
  have h2mem : 2 ∈ n.primeFactors := by
    by_contra h2not
    rw [Finset.erase_eq_of_notMem h2not] at hodd
    exact hn_le hodd
  have hcard_erase : (n.primeFactors.erase 2).card = 2 := by
    have := Finset.card_erase_add_one h2mem
    omega
  rw [cyclotomic_eq_expand_radical hn_pos R]
  have hrad_pos : 0 < radical n := Nat.radical_pos n
  have hrad_dvd : radical n ∣ n := radical_dvd_self
  have hquot_pos : 0 < n / radical n := Nat.div_pos (Nat.le_of_dvd hn_pos hrad_dvd) hrad_pos
  refine IsFlat.expand ?_ hquot_pos
  let k : ℕ := ∏ p ∈ n.primeFactors.erase 2, p
  have hrad_eq : radical n = 2 * k := by
    rw [Nat.radical_eq_prod_primeFactors, ← Finset.mul_prod_erase n.primeFactors (fun x ↦ x) h2mem]
  have hk_primeFactors : k.primeFactors = n.primeFactors.erase 2 := by
    refine Nat.primeFactors_prod fun p hp ↦ ?_
    exact Nat.prime_of_mem_primeFactors (Finset.erase_subset 2 _ hp)
  have hk_odd : Odd k := by
    refine Nat.not_even_iff_odd.mp fun heven ↦ ?_
    have hk_ne : k ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
      exact (Nat.prime_of_mem_primeFactors (Finset.erase_subset 2 _ hp)).ne_zero
    have h2mem_k : 2 ∈ k.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp heven, hk_ne⟩
    rw [hk_primeFactors] at h2mem_k
    exact Finset.notMem_erase 2 n.primeFactors h2mem_k
  have hk_gt : 1 < k := by
    by_contra hk_le
    have hk_le1 : k ≤ 1 := Nat.le_of_not_lt hk_le
    have hpf_empty : k.primeFactors = ∅ := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le1 with hk0 | hk1
      · rw [hk0, Nat.primeFactors_zero]
      · rw [hk1, Nat.primeFactors_one]
    rw [← hk_primeFactors, hpf_empty, Finset.card_empty] at hcard_erase
    omega
  rw [hrad_eq, cyclotomic_two_mul_of_odd hk_odd hk_gt R]
  exact (isFlat_cyclotomic_of_card_primeFactors_le_two
    (hk_primeFactors.symm ▸ hcard_erase.le) R).comp_neg_X

/-- If $d > 0$ has at most two distinct prime factors and $p$ is prime, then the product
$\Phi_d \Phi_{dp}$ is flat. -/
theorem isFlat_cyclotomic_mul_prime {d p : ℕ} (hd : 0 < d) (hp : p.Prime)
    (hω : d.primeFactors.card ≤ 2) (R : Type*) [CommRing R] [LinearOrder R]
    [IsOrderedAddMonoid R] [ZeroLEOneClass R] :
    (cyclotomic d R * cyclotomic (d * p) R).IsFlat := by
  by_cases hpd : p ∣ d
  · let r := radical d
    let q := d / r
    have hr_pos : 0 < r := Nat.radical_pos d
    have hr_dvd : r ∣ d := radical_dvd_self
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hd hr_dvd) hr_pos
    have hmul_eq : cyclotomic d R * cyclotomic (d * p) R =
        expand R q (cyclotomic r R * expand R p (cyclotomic r R)) := by
      rw [← cyclotomic_expand_eq_cyclotomic hp hpd R, cyclotomic_eq_expand_radical hd R]
      change expand R q (cyclotomic r R) * expand R p (expand R q (cyclotomic r R)) =
        expand R q (cyclotomic r R * expand R p (cyclotomic r R))
      rw [expand_expand, mul_comm p q, expand_mul, map_mul]
    rw [hmul_eq]
    refine IsFlat.expand ?_ hq_pos
    have hmap : cyclotomic r R * expand R p (cyclotomic r R) =
        (cyclotomic r ℤ * expand ℤ p (cyclotomic r ℤ)).map (Int.castRingHom R) := by
      rw [Polynomial.map_mul, ← map_cyclotomic_int r R, ← map_expand, map_cyclotomic_int]
    rw [hmap]
    refine IsFlat.map_intCast ?_
    have hpmem : p ∈ r.primeFactors := by
      rw [Nat.primeFactors_radical]
      exact Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne'⟩
    have hr_card_pos : 1 ≤ r.primeFactors.card := Finset.card_pos.mpr ⟨p, hpmem⟩
    have hr_card_le : r.primeFactors.card ≤ 2 := by
      rw [Nat.primeFactors_radical]
      exact hω
    have hr_cases : r.primeFactors.card = 1 ∨ r.primeFactors.card = 2 := by omega
    rcases hr_cases with hc1 | hc2
    · obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hc1
      have hsp : p = s := Finset.mem_singleton.mp (hs ▸ hpmem)
      have hrp : r = p := by
        have hrad_p : r = ∏ x ∈ r.primeFactors, x :=
          (Nat.prod_primeFactors_of_squarefree squarefree_radical).symm
        rw [hrad_p, hs, ← hsp, Finset.prod_singleton]
      rw [hrp, cyclotomic_expand_eq_cyclotomic hp dvd_rfl ℤ]
      have hprod_eq : cyclotomic p ℤ * cyclotomic (p * p) ℤ =
          ∑ i ∈ Finset.range (p * p), (X : ℤ[X]) ^ i := by
        have : Fact p.Prime := ⟨hp⟩
        have h1 : cyclotomic p ℤ * (X - 1) = X ^ p - 1 := cyclotomic_prime_mul_X_sub_one ℤ p
        have h2 : cyclotomic (p ^ (1 + 1)) ℤ * (X ^ p ^ 1 - 1) = X ^ p ^ (1 + 1) - 1 :=
          cyclotomic_prime_pow_mul_X_pow_sub_one ℤ p 1
        rw [pow_one, sq] at h2
        have h3 : (cyclotomic p ℤ * cyclotomic (p * p) ℤ) * (X - 1) =
            (∑ i ∈ Finset.range (p * p), (X : ℤ[X]) ^ i) * (X - 1) := by
          calc
            (cyclotomic p ℤ * cyclotomic (p * p) ℤ) * (X - 1)
                = cyclotomic (p * p) ℤ * (cyclotomic p ℤ * (X - 1)) := by ring
            _ = cyclotomic (p * p) ℤ * (X ^ p - 1) := by rw [h1]
            _ = X ^ (p * p) - 1 := h2
            _ = (∑ i ∈ Finset.range (p * p), (X : ℤ[X]) ^ i) * (X - 1) := (geom_sum_mul X _).symm
        exact mul_right_cancel₀ (X_sub_C_ne_zero (1 : ℤ)) h3
      rw [hprod_eq]
      exact isFlat_sum_X_pow_inj (Finset.range (p * p)) id fun _ _ _ _ h ↦ h
    · have herase_card : (r.primeFactors.erase p).card = 1 := by
        have := Finset.card_erase_add_one hpmem
        omega
      obtain ⟨t, ht_eq⟩ := Finset.card_eq_one.mp herase_card
      have ht_mem : t ∈ r.primeFactors.erase p := ht_eq ▸ Finset.mem_singleton_self t
      have htp : t ≠ p := (Finset.mem_erase.mp ht_mem).1
      have ht : t.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp ht_mem).2
      have hr_set : r.primeFactors = insert p {t} := by
        rw [← ht_eq, Finset.insert_erase hpmem]
      have hrt : r = p * t := by
        have hrad_p : r = ∏ x ∈ r.primeFactors, x :=
          (Nat.prod_primeFactors_of_squarefree squarefree_radical).symm
        rw [hrad_p, hr_set, Finset.prod_pair htp.symm]
      have hexp_pt : expand ℤ p (cyclotomic (p * t) ℤ) = cyclotomic (p ^ 2 * t) ℤ := by
        rw [cyclotomic_expand_eq_cyclotomic hp (dvd_mul_right p t) ℤ, sq]
        ring_nf
      rw [hrt, hexp_pt]
      have hcop : p.Coprime t :=
        hp.coprime_iff_not_dvd.mpr fun h ↦ htp.symm ((Nat.prime_dvd_prime_iff_eq hp ht).mp h)
      have hcop2 : (p ^ 2).Coprime t := hcop.pow_left 2
      have hdeg : (cyclotomic (p * t) ℤ * cyclotomic (p ^ 2 * t) ℤ).natDegree < p ^ 2 * t := by
        rw [natDegree_mul (cyclotomic_ne_zero _ ℤ) (cyclotomic_ne_zero _ ℤ),
          natDegree_cyclotomic, natDegree_cyclotomic, Nat.totient_mul hcop,
          Nat.totient_mul hcop2, Nat.totient_prime_pow hp (by omega),
          Nat.totient_prime hp, Nat.totient_prime ht]
        simp only [Nat.add_one_sub_one, pow_one]
        zify [hp.one_lt.le, ht.one_lt.le]
        nlinarith [hp.two_le, ht.two_le]
      have heq_mul : (cyclotomic (p * t) ℤ * cyclotomic (p ^ 2 * t) ℤ) *
          (1 - X ^ (p ^ 2)) * (1 - X ^ t) = (1 - X) * (1 - X ^ (p ^ 2 * t)) := by
        have hpt := cyclotomic_prime_mul_prime_mul_eq hp ht htp.symm
        have hpt_exp : cyclotomic (p ^ 2 * t) ℤ * (1 - X ^ (p ^ 2)) * (1 - X ^ (p * t)) =
            (1 - X ^ p) * (1 - X ^ (p ^ 2 * t)) := by
          have hexp1 := congr_arg (expand ℤ p) hpt
          simp only [map_mul, map_sub, map_one, map_pow, expand_X, ← pow_mul] at hexp1
          rw [hexp_pt, ← sq p] at hexp1
          rw [show p * (p * t) = p ^ 2 * t by ring] at hexp1
          exact hexp1
        have hnz : (1 - X ^ (p * t) : ℤ[X]) ≠ 0 := by
          intro h0
          have hc := congr_arg (fun f : ℤ[X] ↦ f.coeff (p * t)) h0
          have hpos : p * t ≠ 0 := (mul_pos hp.pos ht.pos).ne'
          rw [coeff_zero, coeff_sub, coeff_one, coeff_X_pow,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hpos),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hc
          norm_num at hc
        apply mul_right_cancel₀ hnz
        calc
          (cyclotomic (p * t) ℤ * cyclotomic (p ^ 2 * t) ℤ) * (1 - X ^ (p ^ 2)) * (1 - X ^ t) *
              (1 - X ^ (p * t))
              = (cyclotomic (p * t) ℤ * (1 - X ^ t)) *
                  (cyclotomic (p ^ 2 * t) ℤ * (1 - X ^ (p ^ 2)) * (1 - X ^ (p * t))) := by ring
          _ = (cyclotomic (p * t) ℤ * (1 - X ^ t)) * ((1 - X ^ p) * (1 - X ^ (p ^ 2 * t))) := by
              rw [hpt_exp]
          _ = (cyclotomic (p * t) ℤ * (1 - X ^ p) * (1 - X ^ t)) * (1 - X ^ (p ^ 2 * t)) := by
              ring
          _ = (1 - X) * (1 - X ^ (p * t)) * (1 - X ^ (p ^ 2 * t)) := by rw [hpt]
          _ = (1 - X) * (1 - X ^ (p ^ 2 * t)) * (1 - X ^ (p * t)) := by ring
      exact isFlat_of_mul_one_sub_X_pow_eq (pow_pos hp.pos 2) ht.pos hcop2 hdeg heq_mul
  · rw [mul_comm, ← cyclotomic_expand_eq_cyclotomic_mul hp hpd R]
    exact (isFlat_cyclotomic_of_card_primeFactors_le_two hω R).expand hp.pos

/-- Whenever $n \in \mathbb{N}$ has at least two distinct prime factors,
$\Phi_n(X) \in \mathbb{Z}[X]$ has a strictly negative coefficient. -/
theorem exists_coeff_neg_cyclotomic_of_two_le_primeFactors {n : ℕ}
    (hω : 2 ≤ n.primeFactors.card) : ∃ k : ℕ, (cyclotomic n ℤ).coeff k < 0 := by
  have hn_ne0 : n ≠ 0 := by
    rintro rfl
    simp at hω
  have hn_gt1 : 1 < n := by
    by_contra hle
    have : n = 1 := by omega
    subst this
    simp at hω
  have hnot_pp : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ n := by
    intro p hp k hpk
    have hcard_le : (p ^ k).primeFactors.card ≤ 1 := by
      rcases k with _ | m
      · simp
      · rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero m) hp, Finset.card_singleton]
    rw [hpk] at hcard_le
    omega
  have heval : (cyclotomic n ℤ).eval 1 = 1 := eval_one_cyclotomic_not_prime_pow hnot_pp
  by_contra hnonneg
  push Not at hnonneg
  have hdeg_pos : 0 < (cyclotomic n ℤ).natDegree := by
    rw [natDegree_cyclotomic, Nat.totient_pos]
    exact Nat.zero_lt_of_ne_zero hn_ne0
  have hcoeff0 : (cyclotomic n ℤ).coeff 0 = 1 := cyclotomic_coeff_zero ℤ hn_gt1
  have hcoeff_top : (cyclotomic n ℤ).coeff (cyclotomic n ℤ).natDegree = 1 :=
    (cyclotomic.monic n ℤ).leadingCoeff
  have hsum : (cyclotomic n ℤ).coeff 0 + (cyclotomic n ℤ).coeff (cyclotomic n ℤ).natDegree ≤
      ∑ k ∈ Finset.range ((cyclotomic n ℤ).natDegree + 1), (cyclotomic n ℤ).coeff k := by
    have hsub : {0, (cyclotomic n ℤ).natDegree} ⊆
        Finset.range ((cyclotomic n ℤ).natDegree + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Finset.mem_range]
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hnonneg k
    rwa [Finset.sum_pair hdeg_pos.ne] at hpair
  have heval_sum : (cyclotomic n ℤ).eval 1 =
      ∑ k ∈ Finset.range ((cyclotomic n ℤ).natDegree + 1), (cyclotomic n ℤ).coeff k := by
    rw [eval_eq_sum_range]
    simp only [one_pow, mul_one]
  omega

/-- Whenever $n \in \mathbb{N}$ has at least two distinct prime factors,
$\Phi_n(X) \in \mathbb{Z}[X]$ does not have nonnegative coefficients. -/
theorem not_hasNonnegCoeffs_cyclotomic_of_two_le_primeFactors {n : ℕ}
    (hω : 2 ≤ n.primeFactors.card) : ¬ (cyclotomic n ℤ).HasNonnegCoeffs := by
  intro h
  obtain ⟨k, hk⟩ := exists_coeff_neg_cyclotomic_of_two_le_primeFactors hω
  exact absurd (h.coeff_nonneg k) (not_le_of_gt hk)

private lemma cyclotomic_fifteen :
    cyclotomic 15 ℤ = X ^ 8 - X ^ 7 + X ^ 5 - X ^ 4 + X ^ 3 - X + 1 := by
  have h15 : expand ℤ 5 (cyclotomic 3 ℤ) = cyclotomic 15 ℤ * cyclotomic 3 ℤ :=
    cyclotomic_expand_eq_cyclotomic_mul Nat.prime_five (by decide) ℤ
  have hmul : (X ^ 8 - X ^ 7 + X ^ 5 - X ^ 4 + X ^ 3 - X + 1 : ℤ[X]) * cyclotomic 3 ℤ =
      expand ℤ 5 (cyclotomic 3 ℤ) := by
    rw [cyclotomic_three, map_add, map_add, map_pow, expand_X, map_one]
    ring
  exact mul_right_cancel₀ (cyclotomic_ne_zero 3 ℤ) (hmul.trans h15).symm

/-- Concrete positive flatness witness: $\Phi_{15}$ is flat. -/
theorem isFlat_cyclotomic_15 : (cyclotomic 15 ℤ).IsFlat := by
  have h15 : (15 : ℕ).primeFactors.card ≤ 2 := by
    rw [show (15 : ℕ) = 3 * 5 by rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]
    decide
  exact isFlat_cyclotomic_of_card_primeFactors_le_two h15 ℤ

/-- Concrete coefficient witness: the coefficient of $X^7$ in $\Phi_{105}$ is $-2$. -/
theorem coeff_seven_cyclotomic_105 : (cyclotomic 105 ℤ).coeff 7 = -2 := by
  let Q : ℤ[X] := X ^ 8 - X ^ 7 + X ^ 5 - X ^ 4 + X ^ 3 - X + 1
  have hQ0 : Q.coeff 0 = 1 := by
    simp only [Q, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one]
    decide
  have hQ1 : Q.coeff 1 = -1 := by
    simp only [Q, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one]
    decide
  have hQ2 : Q.coeff 2 = 0 := by
    simp only [Q, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one]
    decide
  have hQ3 : Q.coeff 3 = 1 := by
    simp only [Q, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one]
    decide
  have hQ4 : Q.coeff 4 = -1 := by
    simp only [Q, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one]
    decide
  have hQ5 : Q.coeff 5 = 1 := by
    simp only [Q, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one]
    decide
  have hQ6 : Q.coeff 6 = 0 := by
    simp only [Q, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one]
    decide
  have hQ7 : Q.coeff 7 = -1 := by
    simp only [Q, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one]
    decide
  have h105 : expand ℤ 7 (cyclotomic 15 ℤ) = cyclotomic 105 ℤ * cyclotomic 15 ℤ :=
    cyclotomic_expand_eq_cyclotomic_mul Nat.prime_seven (by decide) ℤ
  have hstep : ∀ k : ℕ, (expand ℤ 7 Q).coeff k =
      ∑ i ∈ Finset.range (k + 1), (cyclotomic 105 ℤ).coeff i * Q.coeff (k - i) := by
    intro k
    rw [← show cyclotomic 15 ℤ = Q from cyclotomic_fifteen, h105, cyclotomic_fifteen, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ (cyclotomic 105 ℤ).coeff i * Q.coeff j)]
  have he0 := hstep 0
  have he1 := hstep 1
  have he2 := hstep 2
  have he3 := hstep 3
  have he4 := hstep 4
  have he5 := hstep 5
  have he6 := hstep 6
  have he7 := hstep 7
  have hc0 : (expand ℤ 7 Q).coeff 0 = 1 := by rw [coeff_expand (by decide) Q 0]; simp [hQ0]
  have hc1 : (expand ℤ 7 Q).coeff 1 = 0 := by rw [coeff_expand (by decide) Q 1]; decide
  have hc2 : (expand ℤ 7 Q).coeff 2 = 0 := by rw [coeff_expand (by decide) Q 2]; decide
  have hc3 : (expand ℤ 7 Q).coeff 3 = 0 := by rw [coeff_expand (by decide) Q 3]; decide
  have hc4 : (expand ℤ 7 Q).coeff 4 = 0 := by rw [coeff_expand (by decide) Q 4]; decide
  have hc5 : (expand ℤ 7 Q).coeff 5 = 0 := by rw [coeff_expand (by decide) Q 5]; decide
  have hc6 : (expand ℤ 7 Q).coeff 6 = 0 := by rw [coeff_expand (by decide) Q 6]; decide
  have hc7 : (expand ℤ 7 Q).coeff 7 = -1 := by rw [coeff_expand (by decide) Q 7]; simp [hQ1]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    at he0 he1 he2 he3 he4 he5 he6 he7
  rw [hc0, hQ0] at he0
  rw [hc1, hQ0, hQ1] at he1
  rw [hc2, hQ0, hQ1, hQ2] at he2
  rw [hc3, hQ0, hQ1, hQ2, hQ3] at he3
  rw [hc4, hQ0, hQ1, hQ2, hQ3, hQ4] at he4
  rw [hc5, hQ0, hQ1, hQ2, hQ3, hQ4, hQ5] at he5
  rw [hc6, hQ0, hQ1, hQ2, hQ3, hQ4, hQ5, hQ6] at he6
  rw [hc7, hQ0, hQ1, hQ2, hQ3, hQ4, hQ5, hQ6, hQ7] at he7
  omega

/-- Concrete non-flatness witness: $\Phi_{105}$ is not flat. -/
theorem not_isFlat_cyclotomic_105 : ¬ (cyclotomic 105 ℤ).IsFlat := by
  intro h
  have h7 := h 7
  rw [coeff_seven_cyclotomic_105] at h7
  norm_num at h7

end MigottiAndWitnesses

end Polynomial
