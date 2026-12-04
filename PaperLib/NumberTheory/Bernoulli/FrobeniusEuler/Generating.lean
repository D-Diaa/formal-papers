module

public import PaperLib.NumberTheory.Bernoulli.FrobeniusEuler.Basic
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Generating Series, Symmetry Identities, and Complex Kernel for Frobenius–Euler Polynomials

Under standard Lean axioms, over a field $F$ of characteristic zero, every factorial $n!$
($n \in \mathbb{N}$) is invertible, allowing the Frobenius–Euler numbers $H_n(u)$, the
Frobenius–Euler polynomial values $H_n(u, x)$, and the alternating $q$-power sums
$S_{k, q}(n) = \sum_{l=0}^n (-1)^l q^l l^k$ to be assembled into formal exponential generating
series in $F\llbracket X \rrbracket$. Whenever $u \neq 1$, $\exp(X) - u$ has nonzero constant term
$1 - u$ and is a unit in $F\llbracket X \rrbracket$; combining its inverse with the finite geometric
generating series of $S_{k, q}(w - 1)$ for odd $w$ yields two-variable algebraic power-sum and
shift symmetry identities across pairs of odd positive integers $(w_1, w_2)$. Over $\mathbb{C}$,
the quotient $(1 - u) (e^z - u)^{-1} e^{x z}$ defines a holomorphic generating kernel around
$z = 0$ whose Taylor series converges absolutely on open discs avoiding the poles $e^z = u$.

## Main definitions

Inside `namespace PaperLib`:

- `PaperLib.PowerSeries.frobeniusEuler`, `PaperLib.PowerSeries.frobeniusEulerPoly`,
  `PaperLib.PowerSeries.alternatingQPowerSumSeries`: formal exponential generating series in
  $F\llbracket X \rrbracket$
- `PaperLib.frobeniusEulerGenKernel`, `PaperLib.frobeniusEulerGenRadius`: complex exponential
  generating kernel $(1 - u) (e^z - u)^{-1} e^{x z}$ and its pole-free convergence radius
  $\log(1 + \frac{1}{2}\|1 - u\|)$

## Main results

Inside `namespace PaperLib`:

- `PaperLib.PowerSeries.frobeniusEulerPoly_eq_frobeniusEuler_mul_rescale_exp`,
  `PaperLib.PowerSeries.frobeniusEulerPoly_add_one_sub`,
  `PaperLib.PowerSeries.exp_sub_C_mul_frobeniusEuler`,
  `PaperLib.PowerSeries.exp_sub_C_mul_frobeniusEulerPoly`,
  `PaperLib.PowerSeries.alternatingQPowerSumSeries_eq_sum`,
  `PaperLib.PowerSeries.one_add_C_mul_exp_mul_alternatingQPowerSumSeries_odd`: formal functional
  equations
- `PaperLib.Polynomial.frobeniusEuler_alternatingQPowerSum_symm`,
  `PaperLib.frobeniusEuler_number_alternatingQPowerSum_symm`,
  `PaperLib.Polynomial.qInt_neg_mul_frobeniusEuler_eq_sum_alternatingQPowerSum`,
  `PaperLib.qInt_neg_mul_frobeniusEuler_sub_pow_mul`,
  `PaperLib.Polynomial.frobeniusEuler_shift_sum_symm`: algebraic power-sum and shift symmetry
  identities and recurrences
- `PaperLib.analyticAt_frobeniusEulerGenKernel`,
  `PaperLib.iteratedDeriv_frobeniusEulerGenKernel_zero`,
  `PaperLib.hasSum_eval_frobeniusEuler_div_factorial_of_norm_lt_radius`,
  `PaperLib.summable_norm_eval_frobeniusEuler_div_factorial_of_norm_lt_radius`,
  `PaperLib.hasSum_eval_frobeniusEuler_div_factorial`,
  `PaperLib.hasSum_frobeniusEuler_div_factorial`,
  `PaperLib.exists_pos_hasSum_eval_frobeniusEuler_div_factorial`: complex kernel analyticity and
  convergent Taylor series

## References

- L. Carlitz, *Eulerian Numbers and Polynomials*, Mathematics Magazine 32 (1959), no. 5, 247–260,
  doi:10.1080/19300980.1959.12467624.
- T. Kim, *Some identities on the $q$-Euler polynomials of higher order and $q$-Stirling numbers by
  the fermionic $p$-adic integral on $\mathbb{Z}_p$*, Russian J. Math. Phys. 16 (2009), no. 4,
  484–491, doi:10.1134/s1061920809040037.
- T. Kim, *An identity of the symmetry for the Frobenius-Euler polynomials associated with the
  Fermionic $p$-adic invariant $q$-integrals on $\mathbb{Z}_p$*, Rocky Mountain J. Math. 41 (2011),
  no. 1, 239–247, doi:10.1216/rmj-2011-41-1-239.
- T. Kim, *Identities involving Frobenius–Euler polynomials arising from non-linear differential
  equations*, J. Number Theory 132 (2012), no. 12, 2854–2865, doi:10.1016/j.jnt.2012.05.033.
- A. M. Robert, *A Course in $p$-adic Analysis*, Springer New York, 2000, ISBN 9781441931504,
  doi:10.1007/978-1-4757-3254-2.
- K. Shiratani and S. Yamamoto, *On a $p$-adic interpolation function for the Euler numbers and its
  derivatives*, Mem. Fac. Sci. Kyushu Univ. Ser. A 39 (1985), no. 1, 113–125,
  doi:10.2206/kyushumfs.39.113.
-/

public section

namespace PaperLib

/-! ### Formal exponential generating series -/

namespace PowerSeries

open _root_.PowerSeries

section BasicAPI

variable {F : Type*} [Field F]

/-- Formal power series $\mathcal{H}(u; X) = \sum_{n=0}^\infty \frac{H_n(u)}{n!} X^n$ of the
Frobenius–Euler numbers in $F\llbracket X \rrbracket$ over a field $F$ (forming their exponential
generating series when $\mathrm{char}(F) = 0$). -/
@[expose] noncomputable def frobeniusEuler (u : F) : F⟦X⟧ :=
  _root_.PowerSeries.mk fun n ↦ PaperLib.frobeniusEuler u n / (n.factorial : F)

/-- Definitional formula for `PaperLib.PowerSeries.frobeniusEuler`. -/
theorem frobeniusEuler_def (u : F) :
    frobeniusEuler u =
      _root_.PowerSeries.mk fun n ↦ PaperLib.frobeniusEuler u n / (n.factorial : F) := rfl

/-- Extracting the $n$-th coefficient of `PaperLib.PowerSeries.frobeniusEuler u` gives
$H_n(u) / n!$. -/
@[simp, grind =] theorem coeff_frobeniusEuler (u : F) (n : ℕ) :
    _root_.PowerSeries.coeff n (frobeniusEuler u) =
      PaperLib.frobeniusEuler u n / (n.factorial : F) :=
  _root_.PowerSeries.coeff_mk n _

/-- Constant term of `PaperLib.PowerSeries.frobeniusEuler u`: $[X^0]\mathcal{H}(u; X) = 1$. -/
@[simp, grind =] theorem constantCoeff_frobeniusEuler (u : F) :
    _root_.PowerSeries.constantCoeff (frobeniusEuler u) = 1 := by
  rw [← _root_.PowerSeries.coeff_zero_eq_constantCoeff, coeff_frobeniusEuler,
    PaperLib.frobeniusEuler_zero, Nat.factorial_zero, Nat.cast_one, div_one]

/-- Formal power series $\mathcal{H}(u, x; X) = \sum_{n=0}^\infty \frac{H_n(u, x)}{n!} X^n$ of the
Frobenius–Euler polynomials evaluated at $x \in F$ over a field $F$ (forming their exponential
generating series when $\mathrm{char}(F) = 0$). -/
@[expose] noncomputable def frobeniusEulerPoly (u x : F) : F⟦X⟧ :=
  _root_.PowerSeries.mk fun n ↦ (Polynomial.frobeniusEuler u n).eval x / (n.factorial : F)

/-- Definitional formula for `PaperLib.PowerSeries.frobeniusEulerPoly`. -/
theorem frobeniusEulerPoly_def (u x : F) :
    frobeniusEulerPoly u x =
      _root_.PowerSeries.mk fun n ↦ (Polynomial.frobeniusEuler u n).eval x / (n.factorial : F) :=
  rfl

/-- Extracting the $n$-th coefficient of `PaperLib.PowerSeries.frobeniusEulerPoly u x` gives
$H_n(u, x) / n!$. -/
@[simp, grind =] theorem coeff_frobeniusEulerPoly (u x : F) (n : ℕ) :
    _root_.PowerSeries.coeff n (frobeniusEulerPoly u x) =
      (Polynomial.frobeniusEuler u n).eval x / (n.factorial : F) :=
  _root_.PowerSeries.coeff_mk n _

/-- Constant term of `PaperLib.PowerSeries.frobeniusEulerPoly u x`:
$[X^0]\mathcal{H}(u, x; X) = 1$. -/
@[simp, grind =] theorem constantCoeff_frobeniusEulerPoly (u x : F) :
    _root_.PowerSeries.constantCoeff (frobeniusEulerPoly u x) = 1 := by
  rw [← _root_.PowerSeries.coeff_zero_eq_constantCoeff, coeff_frobeniusEulerPoly,
    Polynomial.frobeniusEuler_zero_right, _root_.Polynomial.eval_one, Nat.factorial_zero,
    Nat.cast_one, div_one]

/-- Specializing `PaperLib.PowerSeries.frobeniusEulerPoly u x` at $x = 0$ recovers
`PaperLib.PowerSeries.frobeniusEuler u`. -/
@[simp, grind =] theorem frobeniusEulerPoly_zero_right (u : F) :
    frobeniusEulerPoly u 0 = frobeniusEuler u := by
  ext n; rw [coeff_frobeniusEulerPoly, coeff_frobeniusEuler, Polynomial.eval_zero_frobeniusEuler]

/-- Formal power series $\mathcal{S}_q(n; X) = \sum_{k=0}^\infty \frac{S_{k, q}(n)}{k!} X^k$ of the
alternating $q$-power sums in $F\llbracket X \rrbracket$ over a field $F$ (forming their
exponential generating series when $\mathrm{char}(F) = 0$). -/
@[expose] noncomputable def alternatingQPowerSumSeries (q : F) (n : ℕ) : F⟦X⟧ :=
  _root_.PowerSeries.mk fun k ↦ PaperLib.alternatingQPowerSum q k n / (k.factorial : F)

/-- Definitional formula for `PaperLib.PowerSeries.alternatingQPowerSumSeries`. -/
theorem alternatingQPowerSumSeries_def (q : F) (n : ℕ) :
    alternatingQPowerSumSeries q n =
      _root_.PowerSeries.mk fun k ↦ PaperLib.alternatingQPowerSum q k n / (k.factorial : F) := rfl

/-- Extracting the $k$-th coefficient of `PaperLib.PowerSeries.alternatingQPowerSumSeries q n` gives
$S_{k, q}(n) / k!$. -/
@[simp, grind =] theorem coeff_alternatingQPowerSumSeries (q : F) (n k : ℕ) :
    _root_.PowerSeries.coeff k (alternatingQPowerSumSeries q n) =
      PaperLib.alternatingQPowerSum q k n / (k.factorial : F) :=
  _root_.PowerSeries.coeff_mk k _

/-- Constant term of `PaperLib.PowerSeries.alternatingQPowerSumSeries q n`:
$[X^0]\mathcal{S}_q(n; X) = [n + 1]_{-q}$. -/
@[simp, grind =] theorem constantCoeff_alternatingQPowerSumSeries (q : F) (n : ℕ) :
    _root_.PowerSeries.constantCoeff (alternatingQPowerSumSeries q n) =
      QAnalogue.qInt (-q) (n + 1) := by
  rw [← _root_.PowerSeries.coeff_zero_eq_constantCoeff, coeff_alternatingQPowerSumSeries,
    PaperLib.alternatingQPowerSum_zero_left, Nat.factorial_zero, Nat.cast_one, div_one]

end BasicAPI

section Map

variable {F L : Type*} [Field F] [Field L]

/-- Every field homomorphism preserves `PaperLib.PowerSeries.frobeniusEuler`. -/
@[simp, grind =] theorem map_frobeniusEuler (φ : F →+* L) (u : F) :
    _root_.PowerSeries.map φ (frobeniusEuler u) = frobeniusEuler (φ u) := by
  ext n
  rw [coeff_map, coeff_frobeniusEuler, coeff_frobeniusEuler, map_div₀,
    PaperLib.RingHom.map_frobeniusEuler φ, map_natCast]

/-- Every field homomorphism preserves `PaperLib.PowerSeries.frobeniusEulerPoly`. -/
@[simp, grind =] theorem map_frobeniusEulerPoly (φ : F →+* L) (u x : F) :
    _root_.PowerSeries.map φ (frobeniusEulerPoly u x) = frobeniusEulerPoly (φ u) (φ x) := by
  ext n
  rw [coeff_map, coeff_frobeniusEulerPoly, coeff_frobeniusEulerPoly, map_div₀,
    ← _root_.Polynomial.eval_map_apply, Polynomial.map_frobeniusEuler, map_natCast]

/-- Every field homomorphism preserves `PaperLib.PowerSeries.alternatingQPowerSumSeries`. -/
@[simp, grind =] theorem map_alternatingQPowerSumSeries (φ : F →+* L) (q : F) (n : ℕ) :
    _root_.PowerSeries.map φ (alternatingQPowerSumSeries q n) =
      alternatingQPowerSumSeries (φ q) n := by
  ext k
  rw [coeff_map, coeff_alternatingQPowerSumSeries, coeff_alternatingQPowerSumSeries, map_div₀,
    PaperLib.RingHom.map_alternatingQPowerSum φ, map_natCast]

end Map

section FormalIdentities

open Finset

variable {F : Type*} [Field F] [CharZero F]

private lemma coeff_exp_field (n : ℕ) :
    _root_.PowerSeries.coeff n (_root_.PowerSeries.exp F) = 1 / (n.factorial : F) := by
  rw [_root_.PowerSeries.coeff_exp, map_div₀, map_one, map_natCast]

private lemma coeff_rescale_exp_field (c : F) (n : ℕ) :
    _root_.PowerSeries.coeff n (_root_.PowerSeries.rescale c (_root_.PowerSeries.exp F)) =
      c ^ n / (n.factorial : F) := by
  rw [_root_.PowerSeries.coeff_rescale, coeff_exp_field, mul_one_div]

private lemma factorial_mul_coeff_mul (f g : F⟦X⟧) (n : ℕ) :
    (n.factorial : F) * _root_.PowerSeries.coeff n (f * g) =
      ∑ i ∈ range (n + 1),
        (n.choose i : F) * ((i.factorial : F) * _root_.PowerSeries.coeff i f) *
          (((n - i).factorial : F) * _root_.PowerSeries.coeff (n - i) g) := by
  rw [_root_.PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hfac : (n.factorial : F) =
      (n.choose i : F) * (i.factorial : F) * ((n - i).factorial : F) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (mem_range_succ_iff.mp hi)).symm
  rw [hfac]; ring

/-- Exponential factorization of `PaperLib.PowerSeries.frobeniusEulerPoly` in
$F\llbracket X \rrbracket$: $\mathcal{H}(u, x; X) = \mathcal{H}(u; X) \exp(x X)$. -/
theorem frobeniusEulerPoly_eq_frobeniusEuler_mul_rescale_exp (u x : F) :
    frobeniusEulerPoly u x =
      frobeniusEuler u * _root_.PowerSeries.rescale x (_root_.PowerSeries.exp F) := by
  ext n
  have hfn : (n.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hfn
  rw [coeff_frobeniusEulerPoly, mul_div_cancel₀ _ hfn, factorial_mul_coeff_mul,
    Polynomial.eval_frobeniusEuler]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_frobeniusEuler, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)),
    coeff_rescale_exp_field,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i)))]

/-- Translation law for `PaperLib.PowerSeries.frobeniusEulerPoly` in $F\llbracket X \rrbracket$:
$\mathcal{H}(u, x + y; X) = \mathcal{H}(u, x; X) \exp(y X)$. -/
theorem frobeniusEulerPoly_add (u x y : F) :
    frobeniusEulerPoly u (x + y) =
      frobeniusEulerPoly u x * _root_.PowerSeries.rescale y (_root_.PowerSeries.exp F) := by
  rw [frobeniusEulerPoly_eq_frobeniusEuler_mul_rescale_exp u (x + y),
    frobeniusEulerPoly_eq_frobeniusEuler_mul_rescale_exp u x, mul_assoc,
    _root_.PowerSeries.exp_mul_exp_eq_exp_add]

/-- Twisted difference equation for `PaperLib.PowerSeries.frobeniusEulerPoly` when $u \neq 1$:
$\mathcal{H}(u, x + 1; X) - u \mathcal{H}(u, x; X) = (1 - u) \exp(x X)$. -/
theorem frobeniusEulerPoly_add_one_sub {u : F} (hu : u ≠ 1) (x : F) :
    frobeniusEulerPoly u (x + 1) - C u * frobeniusEulerPoly u x =
      C (1 - u) * _root_.PowerSeries.rescale x (_root_.PowerSeries.exp F) := by
  ext n
  rw [map_sub, coeff_frobeniusEulerPoly, coeff_C_mul, coeff_frobeniusEulerPoly, coeff_C_mul,
    coeff_rescale_exp_field, ← mul_div_assoc, ← sub_div,
    Polynomial.eval_frobeniusEuler_add_one_sub hu x n, mul_div_assoc]

/-- Generating functional equation for `PaperLib.PowerSeries.frobeniusEulerPoly` when $u \neq 1$:
$(\exp(X) - u) \mathcal{H}(u, x; X) = (1 - u) \exp(x X)$. -/
theorem exp_sub_C_mul_frobeniusEulerPoly {u : F} (hu : u ≠ 1) (x : F) :
    (_root_.PowerSeries.exp F - C u) * frobeniusEulerPoly u x =
      C (1 - u) * _root_.PowerSeries.rescale x (_root_.PowerSeries.exp F) := by
  have hshift :
      frobeniusEulerPoly u (x + 1) = _root_.PowerSeries.exp F * frobeniusEulerPoly u x := by
    rw [frobeniusEulerPoly_add u x 1, _root_.PowerSeries.rescale_one, RingHom.id_apply, mul_comm]
  rw [sub_mul, ← hshift, frobeniusEulerPoly_add_one_sub hu x]

/-- Generating functional equation for `PaperLib.PowerSeries.frobeniusEuler` when $u \neq 1$:
$(\exp(X) - u) \mathcal{H}(u; X) = 1 - u$. -/
theorem exp_sub_C_mul_frobeniusEuler {u : F} (hu : u ≠ 1) :
    (_root_.PowerSeries.exp F - C u) * frobeniusEuler u = C (1 - u) := by
  simpa [_root_.PowerSeries.rescale_zero_apply] using exp_sub_C_mul_frobeniusEulerPoly hu 0

private lemma constantCoeff_exp_sub_C_ne_zero {u : F} (hu : u ≠ 1) :
    _root_.PowerSeries.constantCoeff (_root_.PowerSeries.exp F - C u) ≠ 0 := by
  rw [map_sub, _root_.PowerSeries.constantCoeff_exp, _root_.PowerSeries.constantCoeff_C]
  exact sub_ne_zero.mpr hu.symm

/-- For $u \neq 1$, the power series $\exp(X) - u$ is a unit in $F\llbracket X \rrbracket$. -/
theorem isUnit_exp_sub_C {u : F} (hu : u ≠ 1) : IsUnit (_root_.PowerSeries.exp F - C u) :=
  _root_.PowerSeries.isUnit_iff_constantCoeff.mpr (constantCoeff_exp_sub_C_ne_zero hu).isUnit

/-- Explicit inverse formula for `PaperLib.PowerSeries.frobeniusEuler` in $F\llbracket X \rrbracket$
when $u \neq 1$: $\mathcal{H}(u; X) = (1 - u) (\exp(X) - u)^{-1}$. -/
theorem frobeniusEuler_eq_C_mul_inv {u : F} (hu : u ≠ 1) :
    frobeniusEuler u = C (1 - u) * (_root_.PowerSeries.exp F - C u)⁻¹ := by
  rw [_root_.PowerSeries.eq_mul_inv_iff_mul_eq (constantCoeff_exp_sub_C_ne_zero hu), mul_comm]
  exact exp_sub_C_mul_frobeniusEuler hu

/-- Explicit inverse formula for `PaperLib.PowerSeries.frobeniusEulerPoly` in
$F\llbracket X \rrbracket$ when $u \neq 1$:
$\mathcal{H}(u, x; X) = (1 - u) (\exp(X) - u)^{-1} \exp(x X)$. -/
theorem frobeniusEulerPoly_eq_C_mul_inv_mul_rescale_exp {u : F} (hu : u ≠ 1) (x : F) :
    frobeniusEulerPoly u x =
      C (1 - u) * (_root_.PowerSeries.exp F - C u)⁻¹ *
        _root_.PowerSeries.rescale x (_root_.PowerSeries.exp F) := by
  rw [frobeniusEulerPoly_eq_frobeniusEuler_mul_rescale_exp, frobeniusEuler_eq_C_mul_inv hu]

/-- Finite exponential-sum expansion of `PaperLib.PowerSeries.alternatingQPowerSumSeries`:
$\mathcal{S}_q(n; X) = \sum_{l=0}^n (-1)^l q^l \exp(l X)$. -/
theorem alternatingQPowerSumSeries_eq_sum (q : F) (n : ℕ) :
    alternatingQPowerSumSeries q n =
      ∑ l ∈ range (n + 1),
        C ((-1 : F) ^ l * q ^ l) * _root_.PowerSeries.rescale (l : F) (_root_.PowerSeries.exp F)
          := by
  ext k
  rw [coeff_alternatingQPowerSumSeries, PaperLib.alternatingQPowerSum_def, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [coeff_C_mul, coeff_rescale_exp_field, mul_div_assoc]

/-- Geometric telescoping identity for `PaperLib.PowerSeries.alternatingQPowerSumSeries` in
$F\llbracket X \rrbracket$:
$(1 + q \exp(X)) \mathcal{S}_q(n; X) = 1 - (-q)^{n+1} \exp((n + 1) X)$. -/
theorem one_add_C_mul_exp_mul_alternatingQPowerSumSeries (q : F) (n : ℕ) :
    (1 + C q * _root_.PowerSeries.exp F) * alternatingQPowerSumSeries q n =
      1 - C ((-q) ^ (n + 1)) *
        _root_.PowerSeries.rescale ((n + 1 : ℕ) : F) (_root_.PowerSeries.exp F) := by
  set Z : F⟦X⟧ := C (-q) * _root_.PowerSeries.exp F
  have hZpow : ∀ l : ℕ,
      Z ^ l = C ((-q) ^ l) * _root_.PowerSeries.rescale (l : F) (_root_.PowerSeries.exp F) :=
    fun l ↦ by
      rw [mul_pow, ← map_pow, _root_.PowerSeries.exp_pow_eq_rescale_exp]
  have hgeom : ∀ m : ℕ, (1 - Z) * ∑ l ∈ range (m + 1), Z ^ l = 1 - Z ^ (m + 1) := fun m ↦ by
    induction m with
    | zero => rw [sum_range_one, pow_zero, pow_one, mul_one]
    | succ m ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
  have hsum : alternatingQPowerSumSeries q n = ∑ l ∈ range (n + 1), Z ^ l := by
    rw [alternatingQPowerSumSeries_eq_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hZpow, ← mul_pow, neg_one_mul]
  have h1Z : 1 + C q * _root_.PowerSeries.exp F = 1 - Z := by
    simp only [Z, map_neg, neg_mul, sub_neg_eq_add]
  rw [h1Z, hsum, hgeom n, hZpow (n + 1)]

/-- Odd-scale telescoping identity for `PaperLib.PowerSeries.alternatingQPowerSumSeries`: for every
odd natural number $w$, $(1 + q \exp(X)) \mathcal{S}_q(w - 1; X) = 1 + q^w \exp(w X)$. -/
theorem one_add_C_mul_exp_mul_alternatingQPowerSumSeries_odd (q : F) {w : ℕ} (hw : Odd w) :
    (1 + C q * _root_.PowerSeries.exp F) * alternatingQPowerSumSeries q (w - 1) =
      1 + C (q ^ w) * _root_.PowerSeries.rescale (w : F) (_root_.PowerSeries.exp F) := by
  have hw1 : w - 1 + 1 = w := by rcases hw with ⟨m, rfl⟩; omega
  rw [one_add_C_mul_exp_mul_alternatingQPowerSumSeries, hw1, hw.neg_pow, map_neg, neg_mul,
    sub_neg_eq_add]

/-- When $1 + q \neq 0$, the power series $1 + q \exp(X)$ is a unit in
$F\llbracket X \rrbracket$. -/
theorem isUnit_one_add_C_mul_exp {q : F} (hq1 : 1 + q ≠ 0) :
    IsUnit (1 + C q * _root_.PowerSeries.exp F) := by
  rw [_root_.PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, map_mul,
    _root_.PowerSeries.constantCoeff_C, _root_.PowerSeries.constantCoeff_exp, mul_one]
  exact hq1.isUnit

/-- Quotient formula for `PaperLib.PowerSeries.alternatingQPowerSumSeries` at odd scale $w$ when
$1 + q \neq 0$: $\mathcal{S}_q(w - 1; X) = (1 + q^w \exp(w X)) (1 + q \exp(X))^{-1}$. -/
theorem alternatingQPowerSumSeries_odd_eq_mul_inv {q : F} (hq1 : 1 + q ≠ 0) {w : ℕ} (hw : Odd w) :
    alternatingQPowerSumSeries q (w - 1) =
      (1 + C (q ^ w) * _root_.PowerSeries.rescale (w : F) (_root_.PowerSeries.exp F)) *
        (1 + C q * _root_.PowerSeries.exp F)⁻¹ := by
  have hcc : _root_.PowerSeries.constantCoeff (1 + C q * _root_.PowerSeries.exp F) ≠ 0 := by
    simpa [_root_.PowerSeries.constantCoeff_exp] using hq1
  rw [_root_.PowerSeries.eq_mul_inv_iff_mul_eq hcc, mul_comm]
  exact one_add_C_mul_exp_mul_alternatingQPowerSumSeries_odd q hw

end FormalIdentities

end PowerSeries

/-! ### Algebraic Frobenius–Euler symmetry and recurrence identities -/

namespace Polynomial

section SymmetryIdentities

open Finset
open scoped _root_.PowerSeries

private lemma rescale_C_eq {R : Type*} [CommSemiring R] (c a : R) :
    _root_.PowerSeries.rescale c (_root_.PowerSeries.C a) = _root_.PowerSeries.C a := by
  ext n
  rw [_root_.PowerSeries.coeff_rescale, _root_.PowerSeries.coeff_C]
  split_ifs with h <;> simp [h]

private lemma neg_inv_ne_one_of_one_add_ne_zero {K : Type*} [Field K] {a : K} (ha0 : a ≠ 0)
    (ha1 : 1 + a ≠ 0) : -a⁻¹ ≠ 1 := fun h ↦ ha1 <| by
  have hmul := congr_arg (a * ·) h
  rw [mul_neg, mul_inv_cancel₀ ha0, mul_one] at hmul
  linear_combination -hmul

variable {F : Type*} [Field F] [CharZero F]

private lemma constantCoeff_rescale_exp (c : F) :
    _root_.PowerSeries.constantCoeff
      (_root_.PowerSeries.rescale c (_root_.PowerSeries.exp F)) = 1 := by
  rw [← _root_.PowerSeries.coeff_zero_eq_constantCoeff, _root_.PowerSeries.coeff_rescale, pow_zero,
    one_mul, _root_.PowerSeries.coeff_zero_eq_constantCoeff, _root_.PowerSeries.constantCoeff_exp]

private lemma mul_symm_series {q : F} (hq0 : q ≠ 0) {w₁ : ℕ} (hw₁ : Odd w₁) (w₂ : ℕ)
    (hqw₁ : 1 + q ^ w₁ ≠ 0) (x : F) :
    ((1 + _root_.PowerSeries.C (q ^ w₁) *
          _root_.PowerSeries.rescale (w₁ : F) (_root_.PowerSeries.exp F)) *
        (1 + _root_.PowerSeries.C (q ^ w₂) *
          _root_.PowerSeries.rescale (w₂ : F) (_root_.PowerSeries.exp F))) *
      (_root_.PowerSeries.C (QAnalogue.qInt (-q) w₂) *
        _root_.PowerSeries.rescale (w₁ : F)
          (PowerSeries.frobeniusEulerPoly (-(q ^ w₁)⁻¹) ((w₂ : F) * x)) *
        _root_.PowerSeries.rescale (w₂ : F)
          (PowerSeries.alternatingQPowerSumSeries (q ^ w₂) (w₁ - 1))) =
      _root_.PowerSeries.C ((1 + q) * QAnalogue.qInt (-q) w₁ * QAnalogue.qInt (-q) w₂) *
        _root_.PowerSeries.rescale ((w₁ : F) * (w₂ : F) * x) (_root_.PowerSeries.exp F) *
        (1 + _root_.PowerSeries.C (q ^ (w₁ * w₂)) *
          _root_.PowerSeries.rescale ((w₁ : F) * (w₂ : F)) (_root_.PowerSeries.exp F)) := by
  have hqw0 : q ^ w₁ ≠ 0 := pow_ne_zero w₁ hq0
  have hu1 : -(q ^ w₁)⁻¹ ≠ 1 := neg_inv_ne_one_of_one_add_ne_zero hqw0 hqw₁
  have hfe := congr_arg
    (_root_.PowerSeries.C (q ^ w₁) * _root_.PowerSeries.rescale (w₁ : F) ·)
    (PowerSeries.exp_sub_C_mul_frobeniusEulerPoly hu1 ((w₂ : F) * x))
  simp only [map_mul, map_sub, rescale_C_eq, _root_.PowerSeries.rescale_rescale] at hfe
  have hlhs : _root_.PowerSeries.C (q ^ w₁) *
      (_root_.PowerSeries.rescale (w₁ : F) (_root_.PowerSeries.exp F) -
        _root_.PowerSeries.C (-(q ^ w₁)⁻¹)) =
      1 + _root_.PowerSeries.C (q ^ w₁) *
        _root_.PowerSeries.rescale (w₁ : F) (_root_.PowerSeries.exp F) := by
    rw [mul_sub, ← map_mul, mul_neg, mul_inv_cancel₀ hqw0, map_neg, map_one, sub_neg_eq_add,
      add_comm]
  have hrhs : _root_.PowerSeries.C (q ^ w₁) *
      (_root_.PowerSeries.C 1 - _root_.PowerSeries.C (-(q ^ w₁)⁻¹)) =
      _root_.PowerSeries.C (1 + q ^ w₁) := by
    rw [← map_sub, ← map_mul]; congr 1; field_simp [hqw0]; ring
  rw [← mul_assoc, hlhs, ← mul_assoc, hrhs,
    show (w₂ : F) * x * (w₁ : F) = (w₁ : F) * (w₂ : F) * x by ring] at hfe
  have halt := congr_arg (_root_.PowerSeries.rescale (w₂ : F))
    (PowerSeries.one_add_C_mul_exp_mul_alternatingQPowerSumSeries_odd (q ^ w₂) hw₁)
  simp only [map_mul, map_add, map_one, rescale_C_eq, _root_.PowerSeries.rescale_rescale,
    ← pow_mul, mul_comm w₂ w₁] at halt
  have hscalar : QAnalogue.qInt (-q) w₂ * (1 + q ^ w₁) =
      (1 + q) * QAnalogue.qInt (-q) w₁ * QAnalogue.qInt (-q) w₂ := by
    rw [← one_add_mul_qInt_neg_odd q hw₁]; ring
  calc
    ((1 + _root_.PowerSeries.C (q ^ w₁) *
          _root_.PowerSeries.rescale (w₁ : F) (_root_.PowerSeries.exp F)) *
        (1 + _root_.PowerSeries.C (q ^ w₂) *
          _root_.PowerSeries.rescale (w₂ : F) (_root_.PowerSeries.exp F))) *
      (_root_.PowerSeries.C (QAnalogue.qInt (-q) w₂) *
        _root_.PowerSeries.rescale (w₁ : F)
          (PowerSeries.frobeniusEulerPoly (-(q ^ w₁)⁻¹) ((w₂ : F) * x)) *
        _root_.PowerSeries.rescale (w₂ : F)
          (PowerSeries.alternatingQPowerSumSeries (q ^ w₂) (w₁ - 1)))
      = _root_.PowerSeries.C (QAnalogue.qInt (-q) w₂) *
          ((1 + _root_.PowerSeries.C (q ^ w₁) *
              _root_.PowerSeries.rescale (w₁ : F) (_root_.PowerSeries.exp F)) *
            _root_.PowerSeries.rescale (w₁ : F)
              (PowerSeries.frobeniusEulerPoly (-(q ^ w₁)⁻¹) ((w₂ : F) * x))) *
          ((1 + _root_.PowerSeries.C (q ^ w₂) *
              _root_.PowerSeries.rescale (w₂ : F) (_root_.PowerSeries.exp F)) *
            _root_.PowerSeries.rescale (w₂ : F)
              (PowerSeries.alternatingQPowerSumSeries (q ^ w₂) (w₁ - 1))) := by ring
    _ = _root_.PowerSeries.C (QAnalogue.qInt (-q) w₂) *
          (_root_.PowerSeries.C (1 + q ^ w₁) *
            _root_.PowerSeries.rescale ((w₁ : F) * (w₂ : F) * x) (_root_.PowerSeries.exp F)) *
          (1 + _root_.PowerSeries.C (q ^ (w₁ * w₂)) *
            _root_.PowerSeries.rescale ((w₁ : F) * (w₂ : F)) (_root_.PowerSeries.exp F)) := by
        rw [hfe, halt]
    _ = _ := by rw [← mul_assoc (_root_.PowerSeries.C _), ← map_mul, hscalar]

private lemma factorial_mul_coeff_symm_series (q : F) (w₁ w₂ : ℕ) (x : F) (n : ℕ) :
    (n.factorial : F) *
        _root_.PowerSeries.coeff n
          (_root_.PowerSeries.C (QAnalogue.qInt (-q) w₂) *
            _root_.PowerSeries.rescale (w₁ : F)
              (PowerSeries.frobeniusEulerPoly (-(q ^ w₁)⁻¹) ((w₂ : F) * x)) *
            _root_.PowerSeries.rescale (w₂ : F)
              (PowerSeries.alternatingQPowerSumSeries (q ^ w₂) (w₁ - 1))) =
      QAnalogue.qInt (-q) w₂ *
        ∑ i ∈ range (n + 1),
          (n.choose i : F) *
            (Polynomial.frobeniusEuler (-(q ^ w₁)⁻¹) i).eval ((w₂ : F) * x) *
            PaperLib.alternatingQPowerSum (q ^ w₂) (n - i) (w₁ - 1) *
            (w₁ : F) ^ i * (w₂ : F) ^ (n - i) := by
  rw [mul_assoc (_root_.PowerSeries.C (QAnalogue.qInt (-q) w₂)), _root_.PowerSeries.coeff_C_mul,
    mul_left_comm (n.factorial : F), _root_.PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hfi : (i.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfni : ((n - i).factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hfac : (n.factorial : F) =
      (n.choose i : F) * (i.factorial : F) * ((n - i).factorial : F) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (mem_range_succ_iff.mp hi)).symm
  rw [_root_.PowerSeries.coeff_rescale, PowerSeries.coeff_frobeniusEulerPoly,
    _root_.PowerSeries.coeff_rescale, PowerSeries.coeff_alternatingQPowerSumSeries, hfac]
  field_simp [hfi, hfni]

/-- Two-variable power-sum symmetry identity for Frobenius–Euler polynomials over a field of
characteristic zero: for $q \neq 0$ and odd positive integers $w_1, w_2$ with
$1 + q^{w_1} \neq 0$ and $1 + q^{w_2} \neq 0$,
$[w_2]_{-q} \sum_{i=0}^n \binom{n}{i} H_i(-q^{-w_1}, w_2 x) S_{n-i, q^{w_2}}(w_1 - 1) w_1^i
w_2^{n-i}$ is symmetric in $(w_1, w_2)$. -/
theorem frobeniusEuler_alternatingQPowerSum_symm {q : F} (hq0 : q ≠ 0) {w₁ w₂ : ℕ}
    (hw₁ : Odd w₁) (hw₂ : Odd w₂) (hqw₁ : 1 + q ^ w₁ ≠ 0) (hqw₂ : 1 + q ^ w₂ ≠ 0)
    (x : F) (n : ℕ) :
    QAnalogue.qInt (-q) w₂ *
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : F) *
            (Polynomial.frobeniusEuler (-(q ^ w₁)⁻¹) i).eval ((w₂ : F) * x) *
            PaperLib.alternatingQPowerSum (q ^ w₂) (n - i) (w₁ - 1) *
            (w₁ : F) ^ i * (w₂ : F) ^ (n - i) =
      QAnalogue.qInt (-q) w₁ *
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : F) *
            (Polynomial.frobeniusEuler (-(q ^ w₂)⁻¹) i).eval ((w₁ : F) * x) *
            PaperLib.alternatingQPowerSum (q ^ w₁) (n - i) (w₂ - 1) *
            (w₂ : F) ^ i * (w₁ : F) ^ (n - i) := by
  set U₁ : F⟦X⟧ :=
    1 + _root_.PowerSeries.C (q ^ w₁) *
      _root_.PowerSeries.rescale (w₁ : F) (_root_.PowerSeries.exp F)
  set U₂ : F⟦X⟧ :=
    1 + _root_.PowerSeries.C (q ^ w₂) *
      _root_.PowerSeries.rescale (w₂ : F) (_root_.PowerSeries.exp F)
  have hunit : IsUnit (U₁ * U₂) := by
    rw [_root_.PowerSeries.isUnit_iff_constantCoeff]
    have hc : _root_.PowerSeries.constantCoeff (U₁ * U₂) = (1 + q ^ w₁) * (1 + q ^ w₂) := by
      simp [U₁, U₂, constantCoeff_rescale_exp]
    exact hc ▸ (mul_ne_zero hqw₁ hqw₂).isUnit
  have hseries := hunit.mul_left_cancel <|
    (mul_symm_series hq0 hw₁ w₂ hqw₁ x).trans <| by
      have hswap := mul_symm_series hq0 hw₂ w₁ hqw₂ x
      rw [mul_comm U₂ U₁, mul_comm (w₂ : F) (w₁ : F), mul_comm w₂ w₁,
        mul_right_comm (1 + q) (QAnalogue.qInt (-q) w₂)] at hswap
      exact hswap.symm
  rw [← factorial_mul_coeff_symm_series q w₁ w₂ x n,
    ← factorial_mul_coeff_symm_series q w₂ w₁ x n]
  exact congr_arg ((n.factorial : F) * _root_.PowerSeries.coeff n ·) hseries

/-- Odd-scale power-sum expansion of $H_n(-q^{-1}, w_1 x)$ obtained at $w_2 = 1$:
$[w_1]_{-q} H_n(-q^{-1}, w_1 x) = \sum_{i=0}^n \binom{n}{i} H_i(-q^{-w_1}, x)
S_{n-i, q}(w_1 - 1) w_1^i$. -/
theorem qInt_neg_mul_frobeniusEuler_eq_sum_alternatingQPowerSum {q : F} (hq0 : q ≠ 0) {w₁ : ℕ}
    (hw₁ : Odd w₁) (hqw₁ : 1 + q ^ w₁ ≠ 0) (x : F) (n : ℕ) :
    QAnalogue.qInt (-q) w₁ * (Polynomial.frobeniusEuler (-q⁻¹) n).eval ((w₁ : F) * x) =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : F) * (Polynomial.frobeniusEuler (-(q ^ w₁)⁻¹) i).eval x *
          PaperLib.alternatingQPowerSum q (n - i) (w₁ - 1) * (w₁ : F) ^ i := by
  have hqw₂ : 1 + q ^ 1 ≠ 0 := by
    rw [pow_one]
    exact fun h ↦ hqw₁ (by rw [← one_add_mul_qInt_neg_odd q hw₁, h, zero_mul])
  have hsymm := (frobeniusEuler_alternatingQPowerSum_symm hq0 hw₁ odd_one hqw₁ hqw₂ x n).symm
  simp only [QAnalogue.qInt_one_right, one_mul, Nat.cast_one, pow_one, one_pow, mul_one,
    Nat.sub_self, PaperLib.alternatingQPowerSum_zero_right] at hsymm
  rw [sum_range_succ] at hsymm
  have hzero : (∑ i ∈ range n,
      (n.choose i : F) * (Polynomial.frobeniusEuler (-q⁻¹) i).eval ((w₁ : F) * x) *
        (0 : F) ^ (n - i) * (w₁ : F) ^ (n - i)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hin : i < n := mem_range.mp hi
      rw [zero_pow (by omega : n - i ≠ 0), mul_zero, zero_mul]
  rw [hzero, zero_add, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
    pow_zero, mul_one] at hsymm
  exact hsymm

/-- Divided form of the odd-scale power-sum expansion of $H_n(-q^{-1}, w_1 x)$:
$H_n(-q^{-1}, w_1 x) = [w_1]_{-q}^{-1} \sum_{i=0}^n \binom{n}{i} H_i(-q^{-w_1}, x)
S_{n-i, q}(w_1 - 1) w_1^i$. -/
theorem eval_frobeniusEuler_eq_inv_qInt_neg_mul_sum_alternatingQPowerSum {q : F} (hq0 : q ≠ 0)
    {w₁ : ℕ} (hw₁ : Odd w₁) (hqw₁ : 1 + q ^ w₁ ≠ 0) (x : F) (n : ℕ) :
    (Polynomial.frobeniusEuler (-q⁻¹) n).eval ((w₁ : F) * x) =
      (QAnalogue.qInt (-q) w₁)⁻¹ *
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : F) * (Polynomial.frobeniusEuler (-(q ^ w₁)⁻¹) i).eval x *
            PaperLib.alternatingQPowerSum q (n - i) (w₁ - 1) * (w₁ : F) ^ i := by
  have hqint : QAnalogue.qInt (-q) w₁ ≠ 0 := fun h ↦
    hqw₁ (by rw [← one_add_mul_qInt_neg_odd q hw₁, h, mul_zero])
  rw [← qInt_neg_mul_frobeniusEuler_eq_sum_alternatingQPowerSum hq0 hw₁ hqw₁ x n,
    inv_mul_cancel_left₀ hqint]

private lemma pow_mul_sum_shift_eval_frobeniusEuler (q : F) {w₁ : ℕ} (hw₁ : Odd w₁) (w₂ : ℕ)
    (x : F) (n : ℕ) :
    (w₁ : F) ^ n *
        ∑ l ∈ range w₁,
          (-1 : F) ^ l * q ^ (w₂ * l) *
            (Polynomial.frobeniusEuler (-(q ^ w₁)⁻¹) n).eval
              ((w₂ : F) * x + (w₂ : F) / (w₁ : F) * (l : F)) =
      ∑ i ∈ range (n + 1),
        (n.choose i : F) *
          (Polynomial.frobeniusEuler (-(q ^ w₁)⁻¹) i).eval ((w₂ : F) * x) *
          PaperLib.alternatingQPowerSum (q ^ w₂) (n - i) (w₁ - 1) *
          (w₁ : F) ^ i * (w₂ : F) ^ (n - i) := by
  have hw₁_pos : 0 < w₁ := by rcases hw₁ with ⟨m, rfl⟩; omega
  have hw₁0 : (w₁ : F) ≠ 0 := Nat.cast_ne_zero.mpr hw₁_pos.ne'
  simp_rw [Polynomial.eval_frobeniusEuler_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := mem_range_succ_iff.mp hi
  rw [PaperLib.alternatingQPowerSum_def, show w₁ - 1 + 1 = w₁ by omega]
  conv_rhs => rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hw_pow : (w₁ : F) ^ n = (w₁ : F) ^ i * (w₁ : F) ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_of_le hin]
  have hdiv_pow : (w₁ : F) ^ (n - i) * ((w₂ : F) / (w₁ : F) * (l : F)) ^ (n - i) =
      (w₂ : F) ^ (n - i) * (l : F) ^ (n - i) := by
    rw [← mul_pow, ← mul_pow]; congr 1; field_simp [hw₁0]
  rw [hw_pow, pow_mul]
  linear_combination
    (-1 : F) ^ l * (q ^ w₂) ^ l * (n.choose i : F) *
      (Polynomial.frobeniusEuler (-(q ^ w₁)⁻¹) i).eval ((w₂ : F) * x) *
      (w₁ : F) ^ i * hdiv_pow

/-- Two-variable shift symmetry identity for Frobenius–Euler polynomials over a field of
characteristic zero: for $q \neq 0$ and odd positive integers $w_1, w_2$ with
$1 + q^{w_1} \neq 0$ and $1 + q^{w_2} \neq 0$,
$[w_2]_{-q} w_1^n \sum_{l=0}^{w_1 - 1} (-1)^l q^{w_2 l}
H_n(-q^{-w_1}, w_2 x + \frac{w_2}{w_1} l)$ is symmetric in $(w_1, w_2)$. -/
theorem frobeniusEuler_shift_sum_symm {q : F} (hq0 : q ≠ 0) {w₁ w₂ : ℕ}
    (hw₁ : Odd w₁) (hw₂ : Odd w₂) (hqw₁ : 1 + q ^ w₁ ≠ 0) (hqw₂ : 1 + q ^ w₂ ≠ 0)
    (x : F) (n : ℕ) :
    QAnalogue.qInt (-q) w₂ * (w₁ : F) ^ n *
        ∑ l ∈ Finset.range w₁,
          (-1 : F) ^ l * q ^ (w₂ * l) *
            (Polynomial.frobeniusEuler (-(q ^ w₁)⁻¹) n).eval
              ((w₂ : F) * x + (w₂ : F) / (w₁ : F) * (l : F)) =
      QAnalogue.qInt (-q) w₁ * (w₂ : F) ^ n *
        ∑ l ∈ Finset.range w₂,
          (-1 : F) ^ l * q ^ (w₁ * l) *
            (Polynomial.frobeniusEuler (-(q ^ w₂)⁻¹) n).eval
              ((w₁ : F) * x + (w₁ : F) / (w₂ : F) * (l : F)) := by
  rw [mul_assoc, pow_mul_sum_shift_eval_frobeniusEuler q hw₁ w₂ x n,
    mul_assoc, pow_mul_sum_shift_eval_frobeniusEuler q hw₂ w₁ x n]
  exact frobeniusEuler_alternatingQPowerSum_symm hq0 hw₁ hw₂ hqw₁ hqw₂ x n

end SymmetryIdentities

end Polynomial

section NumberSymmetryIdentities

variable {F : Type*} [Field F] [CharZero F]

/-- Two-variable power-sum symmetry identity for Frobenius–Euler numbers (specialization of
`PaperLib.Polynomial.frobeniusEuler_alternatingQPowerSum_symm` at $x = 0$):
$[w_2]_{-q} \sum_{i=0}^n \binom{n}{i} H_i(-q^{-w_1}) S_{n-i, q^{w_2}}(w_1 - 1) w_1^i w_2^{n-i}$
is symmetric in $(w_1, w_2)$. -/
theorem frobeniusEuler_number_alternatingQPowerSum_symm {q : F} (hq0 : q ≠ 0) {w₁ w₂ : ℕ}
    (hw₁ : Odd w₁) (hw₂ : Odd w₂) (hqw₁ : 1 + q ^ w₁ ≠ 0) (hqw₂ : 1 + q ^ w₂ ≠ 0) (n : ℕ) :
    QAnalogue.qInt (-q) w₂ *
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : F) * frobeniusEuler (-(q ^ w₁)⁻¹) i *
            alternatingQPowerSum (q ^ w₂) (n - i) (w₁ - 1) *
            (w₁ : F) ^ i * (w₂ : F) ^ (n - i) =
      QAnalogue.qInt (-q) w₁ *
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : F) * frobeniusEuler (-(q ^ w₂)⁻¹) i *
            alternatingQPowerSum (q ^ w₁) (n - i) (w₂ - 1) *
            (w₂ : F) ^ i * (w₁ : F) ^ (n - i) := by
  simpa only [mul_zero, Polynomial.eval_zero_frobeniusEuler] using
    Polynomial.frobeniusEuler_alternatingQPowerSum_symm hq0 hw₁ hw₂ hqw₁ hqw₂ 0 n

/-- Odd-scale power-sum recurrence for Frobenius–Euler numbers: for $q \neq 0$ and odd $w_1$ with
$1 + q^{w_1} \neq 0$,
$[w_1]_{-q} \bigl(H_n(-q^{-1}) - w_1^n H_n(-q^{-w_1})\bigr) =
\sum_{i=0}^{n-1} \binom{n}{i} H_i(-q^{-w_1}) S_{n-i, q}(w_1 - 1) w_1^i$. -/
theorem qInt_neg_mul_frobeniusEuler_sub_pow_mul {q : F} (hq0 : q ≠ 0) {w₁ : ℕ}
    (hw₁ : Odd w₁) (hqw₁ : 1 + q ^ w₁ ≠ 0) (n : ℕ) :
    QAnalogue.qInt (-q) w₁ *
        (frobeniusEuler (-q⁻¹) n - (w₁ : F) ^ n * frobeniusEuler (-(q ^ w₁)⁻¹) n) =
      ∑ i ∈ Finset.range n,
        (n.choose i : F) * frobeniusEuler (-(q ^ w₁)⁻¹) i *
          alternatingQPowerSum q (n - i) (w₁ - 1) * (w₁ : F) ^ i := by
  have h := Polynomial.qInt_neg_mul_frobeniusEuler_eq_sum_alternatingQPowerSum hq0 hw₁ hqw₁ 0 n
  simp only [mul_zero, Polynomial.eval_zero_frobeniusEuler] at h
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
    alternatingQPowerSum_zero_left_pred_odd hw₁] at h
  linear_combination h

end NumberSymmetryIdentities

/-! ### Complex holomorphic generating kernel -/

section ComplexFrobeniusEulerKernel

open Complex Topology
open scoped NNReal ENNReal

/-- The complex exponential generating kernel of the Frobenius–Euler polynomials,
$K(u, x, z) = \frac{1 - u}{e^z - u} e^{x z}$ (evaluating to $0$ when $e^z = u$). -/
@[expose] noncomputable def frobeniusEulerGenKernel (u x z : ℂ) : ℂ :=
  (1 - u) / (Complex.exp z - u) * Complex.exp (x * z)

/-- Definitional formula for `PaperLib.frobeniusEulerGenKernel`. -/
theorem frobeniusEulerGenKernel_def (u x z : ℂ) :
    frobeniusEulerGenKernel u x z = (1 - u) / (Complex.exp z - u) * Complex.exp (x * z) :=
  rfl

/-- At $z = 0$ and $u \neq 1$, `PaperLib.frobeniusEulerGenKernel u x 0` evaluates to $1$. -/
@[simp, grind =]
theorem frobeniusEulerGenKernel_zero_right {u : ℂ} (hu : u ≠ 1) (x : ℂ) :
    frobeniusEulerGenKernel u x 0 = 1 := by
  rw [frobeniusEulerGenKernel_def, Complex.exp_zero, mul_zero, Complex.exp_zero, mul_one,
    div_self (sub_ne_zero.mpr hu.symm)]

/-- At $x = 0$, `PaperLib.frobeniusEulerGenKernel u 0 z` equals $\frac{1 - u}{e^z - u}$. -/
theorem frobeniusEulerGenKernel_zero_left (u z : ℂ) :
    frobeniusEulerGenKernel u 0 z = (1 - u) / (Complex.exp z - u) := by
  rw [frobeniusEulerGenKernel_def, zero_mul, Complex.exp_zero, mul_one]

/-- Multiplicative factorization $K(u, x, z) = K(u, 0, z) e^{x z}$ of
`PaperLib.frobeniusEulerGenKernel`. -/
theorem frobeniusEulerGenKernel_eq_zero_left_mul_exp (u x z : ℂ) :
    frobeniusEulerGenKernel u x z = frobeniusEulerGenKernel u 0 z * Complex.exp (x * z) := by
  rw [frobeniusEulerGenKernel_def, frobeniusEulerGenKernel_zero_left]

/-- Pointwise functional equation $(e^z - u) K(u, x, z) = (1 - u) e^{x z}$ away from $e^z = u$. -/
theorem exp_sub_mul_frobeniusEulerGenKernel (u x : ℂ) {z : ℂ} (hz : Complex.exp z ≠ u) :
    (Complex.exp z - u) * frobeniusEulerGenKernel u x z = (1 - u) * Complex.exp (x * z) := by
  rw [frobeniusEulerGenKernel_def, ← mul_assoc, mul_div_cancel₀ _ (sub_ne_zero.mpr hz)]

/-- Pointwise twisted difference equation $K(u, x + 1, z) - u K(u, x, z) = (1 - u) e^{x z}$
whenever $e^z \neq u$. -/
theorem frobeniusEulerGenKernel_add_one_sub (u x : ℂ) {z : ℂ} (hz : Complex.exp z ≠ u) :
    frobeniusEulerGenKernel u (x + 1) z - u * frobeniusEulerGenKernel u x z =
      (1 - u) * Complex.exp (x * z) := by
  rw [frobeniusEulerGenKernel_def, frobeniusEulerGenKernel_def, add_mul, one_mul, Complex.exp_add]
  calc
    (1 - u) / (Complex.exp z - u) * (Complex.exp (x * z) * Complex.exp z) -
        u * ((1 - u) / (Complex.exp z - u) * Complex.exp (x * z))
      = (Complex.exp z - u) * ((1 - u) / (Complex.exp z - u)) * Complex.exp (x * z) := by ring
    _ = (1 - u) * Complex.exp (x * z) := by rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hz)]

/-- Canonical convergence radius $R_u = \log\bigl(1 + \frac{1}{2}\|1 - u\|\bigr)$ around $0$ on
which $e^z \neq u$ and `PaperLib.frobeniusEulerGenKernel u x` expands into an absolutely convergent
Taylor series. -/
@[expose] noncomputable def frobeniusEulerGenRadius (u : ℂ) : ℝ :=
  Real.log (1 + ‖1 - u‖ / 2)

/-- Definitional formula for `PaperLib.frobeniusEulerGenRadius`. -/
theorem frobeniusEulerGenRadius_def (u : ℂ) :
    frobeniusEulerGenRadius u = Real.log (1 + ‖1 - u‖ / 2) :=
  rfl

/-- Whenever $u \neq 1$, `PaperLib.frobeniusEulerGenRadius u` is strictly positive. -/
theorem frobeniusEulerGenRadius_pos {u : ℂ} (hu : u ≠ 1) : 0 < frobeniusEulerGenRadius u := by
  rw [frobeniusEulerGenRadius_def]
  have hpos : 0 < ‖1 - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu.symm)
  exact Real.log_pos (by linarith)

/-- Whenever $\|e^z - 1\| < \|1 - u\|$, the denominator $e^z - u$ is nonzero. -/
theorem exp_sub_ne_zero_of_norm_exp_sub_one_lt {u z : ℂ} (h : ‖Complex.exp z - 1‖ < ‖1 - u‖) :
    Complex.exp z - u ≠ 0 := fun h0 ↦ by
  rw [sub_eq_zero.mp h0, norm_sub_rev] at h
  exact lt_irrefl _ h

/-- For $u \neq 1$, every $z \in \mathbb{C}$ in the open disc
$\|z\| < \log(1 + \|1 - u\| / 2)$ satisfies $e^z \neq u$. -/
theorem exp_ne_of_norm_lt_frobeniusEulerGenRadius {u : ℂ} (hu : u ≠ 1) {z : ℂ}
    (hz : ‖z‖ < frobeniusEulerGenRadius u) : Complex.exp z ≠ u := by
  have hu_pos : 0 < ‖1 - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu.symm)
  have hexp_lt : Real.exp ‖z‖ < 1 + ‖1 - u‖ / 2 := by
    rw [frobeniusEulerGenRadius_def] at hz
    exact (Real.exp_lt_exp.mpr hz).trans_eq (Real.exp_log (by linarith))
  have hexp_sub : ‖Complex.exp z - 1‖ ≤ Real.exp ‖z‖ - 1 := by
    simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z 1
  exact sub_ne_zero.mp (exp_sub_ne_zero_of_norm_exp_sub_one_lt (by linarith))

/-- For $u \neq 1$, every $z \in \mathbb{C}$ satisfying $\|z\| < \min(1, \|1 - u\| / 4)$ satisfies
$e^z \neq u$. -/
theorem exp_ne_of_norm_lt_min {u : ℂ} (hu : u ≠ 1) {z : ℂ}
    (hz : ‖z‖ < min 1 (‖1 - u‖ / 4)) : Complex.exp z ≠ u := by
  have hu_pos : 0 < ‖1 - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu.symm)
  have hz1 : ‖z‖ ≤ 1 := (lt_of_lt_of_le hz (min_le_left _ _)).le
  have hz2 : ‖z‖ < ‖1 - u‖ / 4 := lt_of_lt_of_le hz (min_le_right _ _)
  have hexp_sub : ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := Complex.norm_exp_sub_one_le hz1
  exact sub_ne_zero.mp (exp_sub_ne_zero_of_norm_exp_sub_one_lt (by linarith))

/-- Away from the poles $e^z = u$, $z \mapsto K(u, x, z)$ is complex differentiable at $z$. -/
theorem differentiableAt_frobeniusEulerGenKernel (u x : ℂ) {z : ℂ} (hz : Complex.exp z ≠ u) :
    DifferentiableAt ℂ (frobeniusEulerGenKernel u x) z :=
  (((differentiableAt_const (1 - u)).fun_div (Complex.differentiableAt_exp.sub_const u)
    (sub_ne_zero.mpr hz)).fun_mul ((differentiableAt_id.const_mul x).cexp))

/-- Away from the poles $e^z = u$, $z \mapsto K(u, x, z)$ is complex analytic at $z$. -/
theorem analyticAt_frobeniusEulerGenKernel_of_exp_ne (u x : ℂ) {z : ℂ} (hz : Complex.exp z ≠ u) :
    AnalyticAt ℂ (frobeniusEulerGenKernel u x) z := by
  have hd : DifferentiableOn ℂ (frobeniusEulerGenKernel u x) {w : ℂ | Complex.exp w ≠ u} :=
    fun _ hw ↦ (differentiableAt_frobeniusEulerGenKernel u x hw).differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_ne.preimage Complex.continuous_exp) z hz

/-- For every $u \in \mathbb{C} \setminus \{1\}$ and $x \in \mathbb{C}$,
`PaperLib.frobeniusEulerGenKernel` is complex analytic at $z = 0$. -/
theorem analyticAt_frobeniusEulerGenKernel {u : ℂ} (hu : u ≠ 1) (x : ℂ) :
    AnalyticAt ℂ (frobeniusEulerGenKernel u x) 0 :=
  analyticAt_frobeniusEulerGenKernel_of_exp_ne u x (by simpa [Complex.exp_zero] using hu.symm)

/-- For $u \neq 1$ and $x \in \mathbb{C}$, `PaperLib.frobeniusEulerGenKernel u x` is complex
differentiable on the open disc $D(0, R_u)$. -/
theorem differentiableOn_frobeniusEulerGenKernel {u : ℂ} (hu : u ≠ 1) (x : ℂ) :
    DifferentiableOn ℂ (frobeniusEulerGenKernel u x)
      (Metric.ball 0 (frobeniusEulerGenRadius u)) := fun z hz ↦
  (differentiableAt_frobeniusEulerGenKernel u x
    (exp_ne_of_norm_lt_frobeniusEulerGenRadius hu
      (by simpa [Metric.mem_ball, dist_zero_right] using hz))).differentiableWithinAt

/-- For $u \neq 1$ and $x \in \mathbb{C}$, `PaperLib.frobeniusEulerGenKernel u x` is complex
analytic on a neighborhood of the open disc $D(0, R_u)$. -/
theorem analyticOnNhd_frobeniusEulerGenKernel {u : ℂ} (hu : u ≠ 1) (x : ℂ) :
    AnalyticOnNhd ℂ (frobeniusEulerGenKernel u x) (Metric.ball 0 (frobeniusEulerGenRadius u)) :=
  (differentiableOn_frobeniusEulerGenKernel hu x).analyticOnNhd Metric.isOpen_ball

private lemma iteratedDeriv_exp_sub_const_zero (u : ℂ) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ ↦ Complex.exp z - u) 0 = if k = 0 then 1 - u else 1 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun z : ℂ ↦ Complex.exp z - u) = Complex.exp := by
      ext z; exact ((Complex.hasDerivAt_exp z).sub_const u).deriv
    rw [hderiv, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]; simp

private lemma iteratedDeriv_exp_const_mul_zero (x : ℂ) (m : ℕ) :
    iteratedDeriv m (fun z : ℂ ↦ Complex.exp (x * z)) 0 = x ^ m := by
  suffices h : ∀ k : ℕ, iteratedDeriv k (fun z : ℂ ↦ Complex.exp (x * z)) =
      fun z : ℂ ↦ x ^ k * Complex.exp (x * z) by rw [h m]; simp
  intro k
  induction k with
  | zero => ext z; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]; ext z
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (x * w)) (Complex.exp (x * z) * x) z := by
      simpa only [mul_one] using ((hasDerivAt_id' z).const_mul x).cexp
    exact (((hexp.const_mul (x ^ k)).congr_deriv (by rw [pow_succ]; ring)).deriv)

/-- At $z = 0$ and $x = 0$, the $n$-th complex derivative of `PaperLib.frobeniusEulerGenKernel u 0`
for $u \neq 1$ equals the Frobenius–Euler number $H_n(u)$. -/
theorem iteratedDeriv_frobeniusEulerGenKernel_zero_left {u : ℂ} (hu : u ≠ 1) (n : ℕ) :
    iteratedDeriv n (frobeniusEulerGenKernel u 0) 0 = frobeniusEuler u n := by
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  cases n with
  | zero => simp [frobeniusEulerGenKernel_zero_right hu]
  | succ m =>
    have hnhds : {z : ℂ | Complex.exp z ≠ u} ∈ 𝓝 (0 : ℂ) :=
      (isOpen_ne.preimage Complex.continuous_exp).mem_nhds
        (by simpa [Complex.exp_zero] using hu.symm)
    have hev : (fun z : ℂ ↦ frobeniusEulerGenKernel u 0 z * (Complex.exp z - u)) =ᶠ[𝓝 (0 : ℂ)]
        fun _ : ℂ ↦ 1 - u :=
      Filter.eventually_of_mem hnhds fun z hz ↦ by
        dsimp only
        rw [mul_comm, exp_sub_mul_frobeniusEulerGenKernel u 0 hz, zero_mul, Complex.exp_zero,
          mul_one]
    have hideriv := hev.iteratedDeriv_eq (m + 1)
    have hcd1 : ContDiffAt ℂ ((m + 1 : ℕ) : WithTop ℕ∞) (frobeniusEulerGenKernel u 0) 0 :=
      (analyticAt_frobeniusEulerGenKernel hu 0).contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℂ ((m + 1 : ℕ) : WithTop ℕ∞) (fun z : ℂ ↦ Complex.exp z - u) 0 :=
      (Complex.contDiff_exp.sub contDiff_const).contDiffAt
    have hmul := iteratedDeriv_mul (x := (0 : ℂ)) hcd1 hcd2
    rw [Pi.mul_def] at hmul
    rw [hmul, iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero m),
      Finset.sum_range_succ] at hideriv
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      iteratedDeriv_exp_sub_const_zero, ↓reduceIte] at hideriv
    have hsum :
        (∑ i ∈ Finset.range (m + 1),
            ((m + 1).choose i : ℂ) * iteratedDeriv i (frobeniusEulerGenKernel u 0) 0 *
              if m + 1 - i = 0 then 1 - u else 1) =
          ∑ i ∈ Finset.range (m + 1), ((m + 1).choose i : ℂ) * frobeniusEuler u i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m + 1 := Finset.mem_range.mp hi
      rw [ite_eq_right (by omega : m + 1 - i ≠ 0), mul_one, ih i him]
    rw [hsum] at hideriv
    have hu' : u - 1 ≠ 0 := sub_ne_zero.mpr hu
    rw [frobeniusEuler_succ]
    apply mul_left_cancel₀ hu'
    rw [← mul_assoc, mul_inv_cancel₀ hu', one_mul]
    linear_combination -hideriv

/-- At $z = 0$, the $n$-th complex derivative of `PaperLib.frobeniusEulerGenKernel u x` for
$u \neq 1$ equals the Frobenius–Euler polynomial evaluation $H_n(u, x)$. -/
theorem iteratedDeriv_frobeniusEulerGenKernel_zero {u : ℂ} (hu : u ≠ 1) (x : ℂ) (n : ℕ) :
    iteratedDeriv n (frobeniusEulerGenKernel u x) 0 = (Polynomial.frobeniusEuler u n).eval x := by
  have hfun : frobeniusEulerGenKernel u x =
      fun z : ℂ ↦ frobeniusEulerGenKernel u 0 z * Complex.exp (x * z) := by
    ext z; exact frobeniusEulerGenKernel_eq_zero_left_mul_exp u x z
  have hcd1 : ContDiffAt ℂ ((n : ℕ) : WithTop ℕ∞) (frobeniusEulerGenKernel u 0) 0 :=
    (analyticAt_frobeniusEulerGenKernel hu 0).contDiffAt.of_le le_top
  have hcd2 : ContDiffAt ℂ ((n : ℕ) : WithTop ℕ∞) (fun z : ℂ ↦ Complex.exp (x * z)) 0 :=
    (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hmul := iteratedDeriv_mul (x := (0 : ℂ)) hcd1 hcd2
  rw [Pi.mul_def] at hmul
  rw [hfun, hmul, Polynomial.eval_frobeniusEuler]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_frobeniusEulerGenKernel_zero_left hu i,
    iteratedDeriv_exp_const_mul_zero x (n - i)]

/-- On any open ball $B(0, r) \subset \mathbb{C}$ on which $e^w \neq u$, the exponential generating
series $\sum_{n=0}^\infty H_n(u, x) \frac{z^n}{n!}$ converges to
`PaperLib.frobeniusEulerGenKernel u x z` whenever $u \neq 1$. -/
theorem hasSum_eval_frobeniusEuler_div_factorial_of_ball {u : ℂ} (hu : u ≠ 1) (x : ℂ) {r : ℝ}
    (hr : ∀ w ∈ Metric.ball (0 : ℂ) r, Complex.exp w ≠ u) {z : ℂ} (hz : ‖z‖ < r) :
    HasSum (fun n : ℕ ↦ (Polynomial.frobeniusEuler u n).eval x * z ^ n / (n.factorial : ℂ))
      (frobeniusEulerGenKernel u x z) := by
  have hd : DifferentiableOn ℂ (frobeniusEulerGenKernel u x) (Metric.ball 0 r) :=
    fun w hw ↦ (differentiableAt_frobeniusEulerGenKernel u x (hr w hw)).differentiableWithinAt
  have hmem : z ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball, dist_zero_right] using hz
  refine (Complex.hasSum_taylorSeries_on_ball hd hmem).congr_fun fun n ↦ ?_
  rw [sub_zero, iteratedDeriv_frobeniusEulerGenKernel_zero hu x n, smul_eq_mul, smul_eq_mul,
    div_eq_mul_inv]
  ring

/-- Convergent Taylor expansion of `PaperLib.frobeniusEulerGenKernel` on the canonical open disc
$\|z\| < R_u = \log(1 + \|1 - u\| / 2)$ for $u \neq 1$:
$\sum_{n=0}^\infty H_n(u, x) \frac{z^n}{n!} = \frac{1 - u}{e^z - u} e^{x z}$. -/
theorem hasSum_eval_frobeniusEuler_div_factorial_of_norm_lt_radius {u : ℂ} (hu : u ≠ 1) (x : ℂ)
    {z : ℂ} (hz : ‖z‖ < frobeniusEulerGenRadius u) :
    HasSum (fun n : ℕ ↦ (Polynomial.frobeniusEuler u n).eval x * z ^ n / (n.factorial : ℂ))
      (frobeniusEulerGenKernel u x z) :=
  hasSum_eval_frobeniusEuler_div_factorial_of_ball hu x
    (fun _ hw ↦ exp_ne_of_norm_lt_frobeniusEulerGenRadius hu
      (by simpa [Metric.mem_ball, dist_zero_right] using hw)) hz

/-- Absolute summability of the Frobenius–Euler polynomial exponential generating series on the
open disc $\|z\| < R_u = \log(1 + \|1 - u\| / 2)$ for $u \neq 1$. -/
theorem summable_norm_eval_frobeniusEuler_div_factorial_of_norm_lt_radius {u : ℂ} (hu : u ≠ 1)
    (x : ℂ) {z : ℂ} (hz : ‖z‖ < frobeniusEulerGenRadius u) :
    Summable
      (fun n : ℕ ↦ ‖(Polynomial.frobeniusEuler u n).eval x * z ^ n / (n.factorial : ℂ)‖) := by
  let p := FormalMultilinearSeries.ofScalars ℂ
    fun n ↦ (Polynomial.frobeniusEuler u n).eval x / (n.factorial : ℂ)
  have hRpos : 0 < frobeniusEulerGenRadius u := frobeniusEulerGenRadius_pos hu
  have hrad : ENNReal.ofReal (frobeniusEulerGenRadius u) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_norm : ‖(r : ℂ)‖ < frobeniusEulerGenRadius u := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg,
        ← ENNReal.ofReal_lt_ofReal_iff hRpos, ENNReal.ofReal_coe_nnreal]
      exact hr
    have hnorm := (hasSum_eval_frobeniusEuler_div_factorial_of_norm_lt_radius hu x
      hr_norm).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at hnorm
    refine p.le_radius_of_tendsto (l := 0) (hnorm.congr fun n ↦ ?_)
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm, norm_div, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg, Complex.norm_natCast, norm_div,
      Complex.norm_natCast]; ring
  have hzmem : z ∈ Metric.eball (0 : ℂ) p.radius := by
    refine Metric.eball_subset_eball hrad ?_
    rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hRpos]
  refine (p.summable_norm_apply hzmem).congr fun n ↦ ?_
  dsimp only [p]
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_div_right_comm]

/-- `tsum` evaluation of the Frobenius–Euler polynomial exponential generating series on the open
disc $\|z\| < R_u = \log(1 + \|1 - u\| / 2)$ for $u \neq 1$. -/
theorem tsum_eval_frobeniusEuler_div_factorial_of_norm_lt_radius {u : ℂ} (hu : u ≠ 1) (x : ℂ)
    {z : ℂ} (hz : ‖z‖ < frobeniusEulerGenRadius u) :
    (∑' n : ℕ, (Polynomial.frobeniusEuler u n).eval x * z ^ n / (n.factorial : ℂ)) =
      frobeniusEulerGenKernel u x z :=
  (hasSum_eval_frobeniusEuler_div_factorial_of_norm_lt_radius hu x hz).tsum_eq

/-- Convergent exponential generating series of the Frobenius–Euler numbers on the open disc
$\|z\| < R_u = \log(1 + \|1 - u\| / 2)$ for $u \neq 1$:
$\sum_{n=0}^\infty H_n(u) \frac{z^n}{n!} = \frac{1 - u}{e^z - u}$. -/
theorem hasSum_frobeniusEuler_div_factorial_of_norm_lt_radius {u : ℂ} (hu : u ≠ 1) {z : ℂ}
    (hz : ‖z‖ < frobeniusEulerGenRadius u) :
    HasSum (fun n : ℕ ↦ frobeniusEuler u n * z ^ n / (n.factorial : ℂ))
      ((1 - u) / (Complex.exp z - u)) := by
  simpa only [Polynomial.eval_zero_frobeniusEuler, frobeniusEulerGenKernel_zero_left] using
    hasSum_eval_frobeniusEuler_div_factorial_of_norm_lt_radius hu 0 hz

/-- Convergent exponential generating series of the Frobenius–Euler polynomials on the explicit
ball $\|z\| < \min(1, \|1 - u\| / 4)$ for $u \neq 1$:
$\sum_{n=0}^\infty H_n(u, x) \frac{z^n}{n!} = \frac{1 - u}{e^z - u} e^{x z}$. -/
theorem hasSum_eval_frobeniusEuler_div_factorial {u : ℂ} (hu : u ≠ 1) (x : ℂ) {z : ℂ}
    (hz : ‖z‖ < min 1 (‖1 - u‖ / 4)) :
    HasSum (fun n : ℕ ↦ (Polynomial.frobeniusEuler u n).eval x * z ^ n / (n.factorial : ℂ))
      (frobeniusEulerGenKernel u x z) :=
  hasSum_eval_frobeniusEuler_div_factorial_of_ball hu x
    (fun _ hw ↦ exp_ne_of_norm_lt_min hu
      (by simpa [Metric.mem_ball, dist_zero_right] using hw)) hz

/-- `tsum` evaluation of the Frobenius–Euler polynomial exponential generating series on
$\|z\| < \min(1, \|1 - u\| / 4)$ for $u \neq 1$. -/
theorem tsum_eval_frobeniusEuler_div_factorial {u : ℂ} (hu : u ≠ 1) (x : ℂ) {z : ℂ}
    (hz : ‖z‖ < min 1 (‖1 - u‖ / 4)) :
    (∑' n : ℕ, (Polynomial.frobeniusEuler u n).eval x * z ^ n / (n.factorial : ℂ)) =
      frobeniusEulerGenKernel u x z :=
  (hasSum_eval_frobeniusEuler_div_factorial hu x hz).tsum_eq

/-- Convergent exponential generating series of the Frobenius–Euler numbers on the explicit ball
$\|z\| < \min(1, \|1 - u\| / 4)$ for $u \neq 1$:
$\sum_{n=0}^\infty H_n(u) \frac{z^n}{n!} = \frac{1 - u}{e^z - u}$. -/
theorem hasSum_frobeniusEuler_div_factorial {u : ℂ} (hu : u ≠ 1) {z : ℂ}
    (hz : ‖z‖ < min 1 (‖1 - u‖ / 4)) :
    HasSum (fun n : ℕ ↦ frobeniusEuler u n * z ^ n / (n.factorial : ℂ))
      ((1 - u) / (Complex.exp z - u)) := by
  simpa only [Polynomial.eval_zero_frobeniusEuler, frobeniusEulerGenKernel_zero_left] using
    hasSum_eval_frobeniusEuler_div_factorial hu 0 hz

/-- Local Taylor convergence of the Frobenius–Euler polynomial exponential generating series around
$z = 0$ for $u \neq 1$. -/
theorem exists_pos_hasSum_eval_frobeniusEuler_div_factorial {u : ℂ} (hu : u ≠ 1) (x : ℂ) :
    ∃ r > 0, ∀ {z : ℂ}, ‖z‖ < r →
      HasSum (fun n : ℕ ↦ (Polynomial.frobeniusEuler u n).eval x * z ^ n / (n.factorial : ℂ))
        (frobeniusEulerGenKernel u x z) :=
  ⟨frobeniusEulerGenRadius u, frobeniusEulerGenRadius_pos hu, fun hz ↦
    hasSum_eval_frobeniusEuler_div_factorial_of_norm_lt_radius hu x hz⟩

end ComplexFrobeniusEulerKernel

end PaperLib
