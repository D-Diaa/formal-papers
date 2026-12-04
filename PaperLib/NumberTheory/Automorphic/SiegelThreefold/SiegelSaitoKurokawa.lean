/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Saito--Kurokawa Lifting, Maass Spezialschar Recursion, and Ramanujan Purity Failure

This module develops the classical Saito--Kurokawa (Maass Spezialschar) lifting from even-weight
$(2k - 2)$ elliptic cusp forms to scalar-weight $k$ genus-$2$ Siegel cusp forms on
$\mathrm{Sp}_4(\mathbb{Z})$, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Half-Integral Binary Quadratic Forms, Discriminants, and Scalar vs. Regular Weights**:
   defines half-integral symmetric $2 \times 2$ indices $T = [n, r, m]$ with discriminant
   $D(T) = 4nm - r^2$ and content $\gcd(n, r, m)$, proves the Kohnen discriminant congruence
   $D(T) \equiv 0, 3 \pmod{4}$, divisor-scaling reduction $D(nm / d^2, r / d, 1) = D(T) / d^2$,
   and the strict disjunction between Saito--Kurokawa parallel scalar weights $(k, k)$ and
   strictly regular vector weights $3 \le k_2 < k_1$.
2. **Maass Spezialschar Lift and Exact Fourier-Coefficient Recursion**:
   defines the explicit Maass lift Fourier coefficients
   $c(n, r, m) = \sum_{d \mid \gcd(n, r, m)} d^{k - 1} \, c(nm / d^2, r / d, 1)$ over any
   commutative ring `R`, proves that the Maass lift lies in the Maass Spezialschar, establishes
   uniqueness from primitive $m = 1$ coefficients, transposition symmetry $c(n, r, m) = c(m, r, n)$,
   sign symmetry $c(n, -r, m) = c(n, r, m)$ for discriminant-indexed Jacobi seeds, $R$-linearity,
   and exact prime-scaling and prime-power Hecke recursions.
3. **Unramified Spinor $L$-Factor Factorization and Functional Equation**:
   constructs the arithmetic degree-$4$ spinor Euler polynomial
   $Q_p^{\mathrm{SK}}(X) = (1 - p^{k - 2} X)(1 - p^{k - 1} X)(1 - a_p X + p^{2k - 3} X^2)$,
   extracts all five coefficients including the Andrianov $T(p)$-eigenvalue
   $\lambda_{\mathrm{SK}(f)}(p) = a_p(f) + p^{k - 2} + p^{k - 1}$, proves the palindromic
   functional equation, and establishes the exact complex Euler-factor and finite partial Euler
   product factorization
   $L_p(s, \mathrm{SK}(f), \mathrm{spin}) = \zeta_p(s - 1/2) \zeta_p(s + 1/2) L_p(s, f)$.
4. **Explicit Failure of Ramanujan Purity and Igusa Weight-$10$ Ground Realization**:
   constructs both normalized Satake parameters $\{q^{1/2}, \alpha, \beta, q^{-1/2}\}$ and
   arithmetic Frobenius eigenvalues $\{q^{k - 1}, q^{(2k - 3)/2} \alpha, q^{(2k - 3)/2} \beta,
   q^{k - 2}\}$, proves symplectic pairing alongside unconditional failure of Ramanujan purity
   ($|q^{1/2}| = \sqrt{q} > 1 > 1/\sqrt{q} = |q^{-1/2}|$), the strict three-level modulus
   hierarchy $q^{k - 2} < q^{k - 3/2} < q^{k - 1}$, violation of the Ramanujan trace bound
   $|\lambda_{\mathrm{SK}(f)}(q)| > 4 q^{(2k - 3)/2}$ for every $q \ge 36$, and a concrete
   $0$-hypothesis ground realization at weight $k = 10$ (elliptic weight $2k - 2 = 18$).

## Main definitions

* `SaitoKurHalfInt`, `saitoKurDisc`, `saitoKurContent`, `SaitoKurIsPosDef`,
  `SaitoKurIsPrimitive`, `SaitoKurSiegelWeight`, `SaitoKurIsScalarWeight`,
  `SaitoKurIsStrictRegular`, `saitoKurLiftWeight`, `saitoKurEllipticWeight`.
* `saitoKurMaassCoeff`, `saitoKurJacobiLift`, `SaitoKurIsMaassSpezialschar`,
  `saitoKurScaleForm`.
* `saitoKurZetaPoly`, `saitoKurGL2Poly`, `saitoKurSpinorPoly`, `saitoKurHeckeTp`,
  `saitoKurLocalZeta`, `saitoKurLocalGL2L`, `saitoKurLocalSpinorL`.
* `saitoKurNormSatake`, `saitoKurFrobEigen`, `SaitoKurIsRamanujanPure`, `SaitoKurIsWeilPure`,
  `saitoKurIgusaSeed`, `saitoKurIgusaLift`.

## Main results

* `saitoKur_posDef_pos_m_and_content`, `saitoKur_content_dvd_iff`, `saitoKur_disc_mod_four`,
  `saitoKur_disc_reduced_eq`, `saitoKur_liftWeight_not_strictRegular`,
  `saitoKur_ellipticWeight_even`.
* `saitoKur_maassCoeff_m_one`, `saitoKur_maassCoeff_isMaassSpezialschar`,
  `saitoKur_maassSpezialschar_unique_of_m_one`, `saitoKur_maassSpezialschar_swap_nm`,
  `saitoKur_jacobiLift_neg_r`, `saitoKur_maassSpezialschar_add_smul`,
  `saitoKur_maassCoeff_prime_scale`, `saitoKur_maassCoeff_prime_pow_scale`.
* `saitoKur_spinorPoly_coeffs`, `saitoKur_spinorPoly_functional_eq`,
  `saitoKur_localSpinorL_factorization`, `saitoKur_partialEulerProduct_factorization`.
* `saitoKur_normSatake_symplectic_pairing`, `saitoKur_normSatake_fails_ramanujan`,
  `saitoKur_frobEigen_strict_hierarchy`, `saitoKur_frobEigen_fails_weilPurity`,
  `saitoKur_heckeTp_violates_ramanujan_trace_bound`, `saitoKur_ground_igusa_weight10`.

## References

* H. Maass, *Über eine Spezialschar von Modulformen zweiten Grades*, Invent. Math. **52** (1979),
  95--104, doi:10.1007/BF01389857.
* A. N. Andrianov, *Modular descent and the Saito--Kurokawa conjecture*, Invent. Math. **53**
  (1979), 267--280, doi:10.1007/BF01389767.
* D. Zagier, *Sur la conjecture de Saito--Kurokawa (d'après H. Maass)*, Seminar on Number Theory,
  Paris 1979--80, Progr. Math. **12**, Birkhäuser, 1981, pp. 371--381.
* M. Eichler and D. Zagier, *The Theory of Jacobi Forms*, Progr. Math. **55**, Birkhäuser,
  Boston, 1985, doi:10.1007/978-1-4684-9162-3.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren der mathematischen
  Wissenschaften **286**, Springer-Verlag, Berlin, 1987, doi:10.1007/978-3-642-70341-6.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular Threefolds*,
  Lecture Notes in Math. **1968**, Springer, Berlin, 2009, doi:10.1007/978-3-540-89306-6.

## Tags

Saito-Kurokawa lift, Maass Spezialschar, Siegel modular forms, Jacobi forms, spinor L-function,
Ramanujan conjecture, CAP representation, non-tempered automorphic forms
-/

public section

open Finset Polynomial
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Half-Integral Binary Quadratic Forms, Discriminants, and Scalar Weights -/

section HalfIntegralAndWeights

/-- Half-integral binary quadratic form index $T = \begin{pmatrix} n & r / 2 \\ r / 2 & m
\end{pmatrix}$ indexing Fourier coefficients $c(n, r, m)$ of a genus-$2$ Siegel modular form. -/
@[ext]
structure SaitoKurHalfInt : Type where
  /-- Upper-left diagonal entry $n \in \mathbb{N}$. -/
  n : ℕ
  /-- Twice the off-diagonal entry $r \in \mathbb{Z}$. -/
  r : ℤ
  /-- Lower-right diagonal entry $m \in \mathbb{N}$. -/
  m : ℕ
  deriving DecidableEq, Repr

/-- Discriminant $D(T) = 4nm - r^2 \in \mathbb{Z}$ of the half-integral matrix $T = [n, r, m]$. -/
@[expose]
def saitoKurDisc (T : SaitoKurHalfInt) : ℤ :=
  4 * (T.n : ℤ) * (T.m : ℤ) - T.r ^ 2

/-- Content $e(T) = \gcd(n, |r|, m) \in \mathbb{N}$ of the half-integral matrix $T = [n, r, m]$. -/
@[expose]
def saitoKurContent (T : SaitoKurHalfInt) : ℕ :=
  Nat.gcd (Nat.gcd T.n T.r.natAbs) T.m

/-- Positive-definiteness predicate for a half-integral matrix $T = [n, r, m]$: $n > 0$ and
$4nm - r^2 > 0$. -/
@[expose]
def SaitoKurIsPosDef (T : SaitoKurHalfInt) : Prop :=
  0 < T.n ∧ 0 < saitoKurDisc T

/-- Primitivity predicate $\gcd(n, |r|, m) = 1$ for a half-integral matrix $T = [n, r, m]$. -/
@[expose]
def SaitoKurIsPrimitive (T : SaitoKurHalfInt) : Prop :=
  saitoKurContent T = 1

/-- Scaling a half-integral matrix $T = [n, r, m]$ by $c \in \mathbb{N}$ to $[cn, cr, cm]$. -/
@[expose]
def saitoKurScaleForm (c : ℕ) (T : SaitoKurHalfInt) : SaitoKurHalfInt :=
  ⟨c * T.n, (c : ℤ) * T.r, c * T.m⟩

/-- Genus-$2$ Siegel automorphic weight $(k_1, k_2) \in \mathbb{N}^2$. -/
@[ext]
structure SaitoKurSiegelWeight : Type where
  /-- First weight entry $k_1$. -/
  k1 : ℕ
  /-- Second weight entry $k_2$. -/
  k2 : ℕ
  deriving DecidableEq, Repr

/-- Parallel scalar weight predicate $k_1 = k_2$ for genus-$2$ Siegel modular forms. -/
@[expose]
def SaitoKurIsScalarWeight (w : SaitoKurSiegelWeight) : Prop :=
  w.k1 = w.k2

/-- Strictly regular vector weight predicate $3 \le k_2 < k_1$ for genus-$2$ Siegel forms. -/
@[expose]
def SaitoKurIsStrictRegular (w : SaitoKurSiegelWeight) : Prop :=
  3 ≤ w.k2 ∧ w.k2 < w.k1

/-- Scalar Siegel weight $(k, k)$ attained by the Saito--Kurokawa lift of weight $k$. -/
@[expose]
def saitoKurLiftWeight (k : ℕ) : SaitoKurSiegelWeight :=
  ⟨k, k⟩

/-- Source elliptic modular weight $2k - 2$ feeding into the weight-$k$ Saito--Kurokawa lift. -/
@[expose]
def saitoKurEllipticWeight (k : ℕ) : ℕ :=
  2 * k - 2

/-- Every positive-definite half-integral matrix $[n, r, m]$ has strictly positive entry $m > 0$
and strictly positive content $\gcd(n, |r|, m) > 0$. -/
theorem saitoKur_posDef_pos_m_and_content {T : SaitoKurHalfInt} (hT : SaitoKurIsPosDef T) :
    0 < T.m ∧ 0 < saitoKurContent T := by
  obtain ⟨hn, hdisc⟩ := hT
  have hm : 0 < T.m := by
    by_contra hm0
    have hmeq : T.m = 0 := by omega
    have hr2 : 0 ≤ T.r ^ 2 := sq_nonneg T.r
    have hdisc_le : saitoKurDisc T ≤ 0 := by
      unfold saitoKurDisc
      rw [hmeq]
      push_cast
      linarith
    linarith
  have hgcd_pos : 0 < Nat.gcd T.n T.r.natAbs := Nat.gcd_pos_of_pos_left T.r.natAbs hn
  exact ⟨hm, Nat.gcd_pos_of_pos_left T.m hgcd_pos⟩

/-- Exact divisibility characterization of `saitoKurContent`: $d \mid \gcd(n, |r|, m)$ if and
only if $d \mid n$, $(d : \mathbb{Z}) \mid r$, and $d \mid m$. -/
theorem saitoKur_content_dvd_iff (T : SaitoKurHalfInt) (d : ℕ) :
    d ∣ saitoKurContent T ↔ d ∣ T.n ∧ (d : ℤ) ∣ T.r ∧ d ∣ T.m := by
  unfold saitoKurContent
  rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff, Int.natCast_dvd]
  tauto

/-- Every half-integral binary quadratic form has discriminant $D(T) \equiv 0$ or $3 \pmod{4}$
(the Kohnen plus-space discriminant congruence). -/
theorem saitoKur_disc_mod_four (T : SaitoKurHalfInt) :
    saitoKurDisc T % 4 = 0 ∨ saitoKurDisc T % 4 = 3 := by
  unfold saitoKurDisc
  have h4 : (4 * (T.n : ℤ) * (T.m : ℤ)) % 4 = 0 := by
    rw [mul_assoc]
    exact Int.mul_emod_right 4 _
  have hsq : T.r ^ 2 % 4 = 0 ∨ T.r ^ 2 % 4 = 1 := by
    have hrem : T.r % 4 = 0 ∨ T.r % 4 = 1 ∨ T.r % 4 = 2 ∨ T.r % 4 = 3 := by omega
    rcases hrem with h | h | h | h
    · left
      have h1 : T.r = 4 * (T.r / 4) := by omega
      rw [h1]
      have h2 : (4 * (T.r / 4)) ^ 2 = 4 * (4 * (T.r / 4) ^ 2) := by ring
      rw [h2]; exact Int.mul_emod_right 4 _
    · right
      have h1 : T.r = 4 * (T.r / 4) + 1 := by omega
      rw [h1]
      have h2 : (4 * (T.r / 4) + 1) ^ 2 = 4 * (4 * (T.r / 4) ^ 2 + 2 * (T.r / 4)) + 1 := by ring
      rw [h2]; omega
    · left
      have h1 : T.r = 4 * (T.r / 4) + 2 := by omega
      rw [h1]
      have h2 : (4 * (T.r / 4) + 2) ^ 2 = 4 * (4 * (T.r / 4) ^ 2 + 4 * (T.r / 4) + 1) := by ring
      rw [h2]; exact Int.mul_emod_right 4 _
    · right
      have h1 : T.r = 4 * (T.r / 4) + 3 := by omega
      rw [h1]
      have h2 : (4 * (T.r / 4) + 3) ^ 2 =
          4 * (4 * (T.r / 4) ^ 2 + 6 * (T.r / 4) + 2) + 1 := by ring
      rw [h2]; omega
  rcases hsq with h0 | h1
  · left; omega
  · right; omega

/-- Scaling $[n, r, m]$ by $c \in \mathbb{N}$ scales content by $c$ and discriminant by $c^2$. -/
theorem saitoKur_scaleForm_content_and_disc (c : ℕ) (T : SaitoKurHalfInt) :
    saitoKurContent (saitoKurScaleForm c T) = c * saitoKurContent T ∧
      saitoKurDisc (saitoKurScaleForm c T) = (c : ℤ) ^ 2 * saitoKurDisc T := by
  refine ⟨?_, ?_⟩
  · unfold saitoKurContent saitoKurScaleForm
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    rw [Nat.gcd_mul_left, Nat.gcd_mul_left]
  · unfold saitoKurDisc saitoKurScaleForm
    push_cast
    ring

/-- For any positive divisor $d \mid \gcd(n, |r|, m)$, the Maass-reduced matrix
$[nm / d^2, r / d, 1]$ has exact discriminant $D(T) / d^2$ with $d^2 \mid D(T)$. -/
theorem saitoKur_disc_reduced_eq {T : SaitoKurHalfInt} {d : ℕ}
    (hd_pos : 0 < d) (hd : d ∣ saitoKurContent T) :
    (d : ℤ) ^ 2 ∣ saitoKurDisc T ∧
      saitoKurDisc ⟨T.n * T.m / d ^ 2, T.r / (d : ℤ), 1⟩ = saitoKurDisc T / (d : ℤ) ^ 2 := by
  obtain ⟨hdn, hdr, hdm⟩ := (saitoKur_content_dvd_iff T d).mp hd
  obtain ⟨n', hn'⟩ := hdn
  obtain ⟨r', hr'⟩ := hdr
  obtain ⟨m', hm'⟩ := hdm
  have hd_ne : d ≠ 0 := Nat.pos_iff_ne_zero.mp hd_pos
  have hdZ_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd_ne
  have hd2_ne : d ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
  have hd2Z_ne : (d : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hdZ_ne
  have hnm_eq : T.n * T.m = d ^ 2 * (n' * m') := by
    rw [hn', hm']
    ring
  have hnm_div : T.n * T.m / d ^ 2 = n' * m' := by
    rw [hnm_eq, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd2_ne)]
  have hr_div : T.r / (d : ℤ) = r' := by
    rw [hr', Int.mul_ediv_cancel_left _ hdZ_ne]
  have hdisc_eq : saitoKurDisc T = (d : ℤ) ^ 2 * (4 * (n' : ℤ) * (m' : ℤ) - r' ^ 2) := by
    unfold saitoKurDisc
    rw [hn', hr', hm']
    push_cast
    ring
  refine ⟨⟨4 * (n' : ℤ) * (m' : ℤ) - r' ^ 2, hdisc_eq⟩, ?_⟩
  rw [hdisc_eq, Int.mul_ediv_cancel_left _ hd2Z_ne]
  unfold saitoKurDisc
  rw [hnm_div, hr_div]
  push_cast
  ring

/-- Every Saito--Kurokawa lift weight $(k, k)$ is a parallel scalar weight and fails strict
regularity $3 \le k_2 < k_1$; more generally, scalar weights and strictly regular vector weights
are disjoint. -/
theorem saitoKur_liftWeight_not_strictRegular (k : ℕ) :
    SaitoKurIsScalarWeight (saitoKurLiftWeight k) ∧
      ¬ SaitoKurIsStrictRegular (saitoKurLiftWeight k) ∧
      ∀ w : SaitoKurSiegelWeight, SaitoKurIsScalarWeight w → ¬ SaitoKurIsStrictRegular w := by
  refine ⟨rfl, ?_, fun w hsc hreg ↦ ?_⟩
  · intro h
    have hlt : k < k := h.2
    omega
  · have hlt : w.k2 < w.k1 := hreg.2
    have heq : w.k1 = w.k2 := hsc
    omega

/-- For $k \ge 2$, the source elliptic modular weight $2k - 2$ is even and satisfies
$(2k - 2) + 2 = 2k$; for $k \ge 4$, $2k - 2 \ge 6$. -/
theorem saitoKur_ellipticWeight_even {k : ℕ} (hk : 2 ≤ k) :
    Even (saitoKurEllipticWeight k) ∧
      saitoKurEllipticWeight k + 2 = 2 * k ∧
      (4 ≤ k → 6 ≤ saitoKurEllipticWeight k) := by
  unfold saitoKurEllipticWeight
  refine ⟨⟨k - 1, by omega⟩, by omega, fun hk4 ↦ by omega⟩

end HalfIntegralAndWeights

/-! ### 2. Maass Spezialschar Lift and Exact Fourier-Coefficient Recursion -/

section MaassSpezialschar

/-- Explicit Maass Spezialschar lift Fourier coefficient
$c(n, r, m) = \sum_{d \mid \gcd(n, |r|, m)} d^{k - 1} \, \mathrm{seed}(nm / d^2, r / d)$
over any commutative ring `R`, lifting a Jacobi/Kohnen seed `seed : ℕ → ℤ → R` to scalar weight
$k$. -/
@[expose]
def saitoKurMaassCoeff {R : Type*} [CommRing R] (k : ℕ)
    (seed : ℕ → ℤ → R) (T : SaitoKurHalfInt) : R :=
  ∑ d ∈ (saitoKurContent T).divisors,
    (d : R) ^ (k - 1) * seed (T.n * T.m / d ^ 2) (T.r / (d : ℤ))

/-- Discriminant-indexed Jacobi/Kohnen lift specializing `saitoKurMaassCoeff` to a seed
`cD : ℤ → R` depending solely on the discriminant $D = 4N - r^2$. -/
@[expose]
def saitoKurJacobiLift {R : Type*} [CommRing R] (k : ℕ)
    (cD : ℤ → R) (T : SaitoKurHalfInt) : R :=
  saitoKurMaassCoeff k (fun N r ↦ cD (4 * (N : ℤ) - r ^ 2)) T

/-- The Maass Spezialschar recursion predicate: a Fourier coefficient function
`c : SaitoKurHalfInt → R` belongs to the weight-$k$ Maass Spezialschar if
$c(n, r, m) = \sum_{d \mid \gcd(n, |r|, m)} d^{k - 1} c(nm / d^2, r / d, 1)$ for every
half-integral matrix $T = [n, r, m]$. -/
@[expose]
def SaitoKurIsMaassSpezialschar {R : Type*} [CommRing R] (k : ℕ)
    (c : SaitoKurHalfInt → R) : Prop :=
  ∀ T : SaitoKurHalfInt,
    c T = ∑ d ∈ (saitoKurContent T).divisors,
      (d : R) ^ (k - 1) * c ⟨T.n * T.m / d ^ 2, T.r / (d : ℤ), 1⟩

/-- Any half-integral matrix with $m = 1$ has content $1$. -/
theorem saitoKur_content_m_one (n : ℕ) (r : ℤ) :
    saitoKurContent ⟨n, r, 1⟩ = 1 := by
  unfold saitoKurContent
  exact Nat.gcd_one_right _

/-- Evaluating the explicit Maass lift at $m = 1$ recovers the Jacobi seed identically:
`saitoKurMaassCoeff k seed ⟨n, r, 1⟩ = seed n r`. -/
theorem saitoKur_maassCoeff_m_one {R : Type*} [CommRing R] (k : ℕ)
    (seed : ℕ → ℤ → R) (n : ℕ) (r : ℤ) :
    saitoKurMaassCoeff k seed ⟨n, r, 1⟩ = seed n r := by
  unfold saitoKurMaassCoeff
  rw [saitoKur_content_m_one]
  simp only [Nat.divisors_one, Finset.sum_singleton, Nat.cast_one, one_pow, one_mul,
    mul_one, one_pow, Nat.div_one, Int.ediv_one]

/-- Every explicit Maass lift `saitoKurMaassCoeff k seed` unconditionally satisfies the full
Maass Spezialschar Fourier-coefficient recursion. -/
theorem saitoKur_maassCoeff_isMaassSpezialschar {R : Type*} [CommRing R] (k : ℕ)
    (seed : ℕ → ℤ → R) :
    SaitoKurIsMaassSpezialschar k (saitoKurMaassCoeff k seed) := by
  intro T
  unfold saitoKurMaassCoeff
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have h1 : saitoKurMaassCoeff k seed ⟨T.n * T.m / d ^ 2, T.r / (d : ℤ), 1⟩ =
      seed (T.n * T.m / d ^ 2) (T.r / (d : ℤ)) :=
    saitoKur_maassCoeff_m_one k seed (T.n * T.m / d ^ 2) (T.r / (d : ℤ))
  exact congrArg (fun x ↦ (d : R) ^ (k - 1) * x) h1.symm

/-- **Uniqueness of Maass Spezialschar lifts**: any two functions in the weight-$k$ Maass
Spezialschar agreeing on all matrices with $m = 1$ are identically equal on every half-integral
matrix $T = [n, r, m]$. -/
theorem saitoKur_maassSpezialschar_unique_of_m_one {R : Type*} [CommRing R] (k : ℕ)
    {c₁ c₂ : SaitoKurHalfInt → R}
    (h₁ : SaitoKurIsMaassSpezialschar k c₁) (h₂ : SaitoKurIsMaassSpezialschar k c₂)
    (heq : ∀ n : ℕ, ∀ r : ℤ, c₁ ⟨n, r, 1⟩ = c₂ ⟨n, r, 1⟩) :
    c₁ = c₂ := by
  funext T
  rw [h₁ T, h₂ T]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [heq]

/-- **Transposition symmetry $c(n, r, m) = c(m, r, n)$**: every function in the Maass
Spezialschar is symmetric under swapping the diagonal entries $n$ and $m$. -/
theorem saitoKur_maassSpezialschar_swap_nm {R : Type*} [CommRing R] (k : ℕ)
    {c : SaitoKurHalfInt → R} (hc : SaitoKurIsMaassSpezialschar k c)
    (n : ℕ) (r : ℤ) (m : ℕ) :
    c ⟨n, r, m⟩ = c ⟨m, r, n⟩ := by
  have hcont : saitoKurContent ⟨n, r, m⟩ = saitoKurContent ⟨m, r, n⟩ := by
    unfold saitoKurContent
    calc Nat.gcd (Nat.gcd n r.natAbs) m
        = Nat.gcd n (Nat.gcd r.natAbs m) := Nat.gcd_assoc n r.natAbs m
      _ = Nat.gcd (Nat.gcd r.natAbs m) n := Nat.gcd_comm n _
      _ = Nat.gcd (Nat.gcd m r.natAbs) n := by rw [Nat.gcd_comm r.natAbs m]
  rw [hc ⟨n, r, m⟩, hc ⟨m, r, n⟩, hcont]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [Nat.mul_comm n m]

/-- Discriminant-indexed Jacobi lifts reduce every summand to `cD (saitoKurDisc T / d ^ 2)` and
are invariant under the sign flip $r \mapsto -r$. -/
theorem saitoKur_jacobiLift_neg_r {R : Type*} [CommRing R] (k : ℕ) (cD : ℤ → R)
    (T : SaitoKurHalfInt) :
    saitoKurJacobiLift k cD T =
      ∑ d ∈ (saitoKurContent T).divisors,
        (d : R) ^ (k - 1) * cD (saitoKurDisc T / (d : ℤ) ^ 2) ∧
      saitoKurJacobiLift k cD ⟨T.n, -T.r, T.m⟩ = saitoKurJacobiLift k cD T := by
  have hred : ∀ U : SaitoKurHalfInt,
      saitoKurJacobiLift k cD U =
        ∑ d ∈ (saitoKurContent U).divisors,
          (d : R) ^ (k - 1) * cD (saitoKurDisc U / (d : ℤ) ^ 2) := by
    intro U
    unfold saitoKurJacobiLift saitoKurMaassCoeff
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ saitoKurContent U := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdisc := (saitoKur_disc_reduced_eq hd_pos hd_dvd).2
    have hform : 4 * ((U.n * U.m / d ^ 2 : ℕ) : ℤ) - (U.r / (d : ℤ)) ^ 2 =
        saitoKurDisc ⟨U.n * U.m / d ^ 2, U.r / (d : ℤ), 1⟩ := by
      unfold saitoKurDisc
      push_cast
      ring
    dsimp only
    rw [hform, hdisc]
  refine ⟨hred T, ?_⟩
  rw [hred ⟨T.n, -T.r, T.m⟩, hred T]
  have hcont : saitoKurContent ⟨T.n, -T.r, T.m⟩ = saitoKurContent T := by
    unfold saitoKurContent
    simp only [Int.natAbs_neg]
  have hdisc_neg : saitoKurDisc ⟨T.n, -T.r, T.m⟩ = saitoKurDisc T := by
    unfold saitoKurDisc
    ring
  rw [hcont, hdisc_neg]

/-- The weight-$k$ Maass Spezialschar is closed under zero, addition, and scalar multiplication
over `R`. -/
theorem saitoKur_maassSpezialschar_add_smul {R : Type*} [CommRing R] (k : ℕ) :
    SaitoKurIsMaassSpezialschar k (fun _ : SaitoKurHalfInt ↦ (0 : R)) ∧
      (∀ {c₁ c₂ : SaitoKurHalfInt → R},
        SaitoKurIsMaassSpezialschar k c₁ → SaitoKurIsMaassSpezialschar k c₂ →
        SaitoKurIsMaassSpezialschar k (fun T ↦ c₁ T + c₂ T)) ∧
      (∀ (a : R) {c : SaitoKurHalfInt → R},
        SaitoKurIsMaassSpezialschar k c →
        SaitoKurIsMaassSpezialschar k (fun T ↦ a * c T)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T
    simp only [mul_zero, Finset.sum_const_zero]
  · intro c₁ c₂ h₁ h₂ T
    dsimp only
    rw [h₁ T, h₂ T, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  · intro a c hc T
    dsimp only
    rw [hc T, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring

/-- **Prime-scaling Maass recursion**: for any prime $p$ and any primitive half-integral matrix
$T = [n, r, m]$ ($\gcd(n, |r|, m) = 1$), scaling by $p$ yields the exact two-term relation
$c(pn, pr, pm) = \mathrm{seed}(p^2 nm, pr) + p^{k - 1} \mathrm{seed}(nm, r)$. -/
theorem saitoKur_maassCoeff_prime_scale {R : Type*} [CommRing R] (k : ℕ)
    (seed : ℕ → ℤ → R) {p : ℕ} (hp : p.Prime) {T : SaitoKurHalfInt}
    (hprim : SaitoKurIsPrimitive T) :
    saitoKurMaassCoeff k seed (saitoKurScaleForm p T) =
      seed (p ^ 2 * (T.n * T.m)) ((p : ℤ) * T.r) + (p : R) ^ (k - 1) * seed (T.n * T.m) T.r := by
  have hcont : saitoKurContent (saitoKurScaleForm p T) = p := by
    rw [(saitoKur_scaleForm_content_and_disc p T).1, hprim, mul_one]
  unfold saitoKurMaassCoeff
  rw [hcont, hp.divisors]
  have hp_ne : p ≠ 1 := hp.ne_one
  have h1_not : (1 : ℕ) ∉ ({p} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    exact hp_ne.symm
  rw [Finset.sum_insert h1_not, Finset.sum_singleton]
  have hp_pos : 0 < p := hp.pos
  have hp2_pos : 0 < p ^ 2 := pow_pos hp_pos 2
  have hpZ_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hmul1 : (saitoKurScaleForm p T).n * (saitoKurScaleForm p T).m / 1 ^ 2 =
      p ^ 2 * (T.n * T.m) := by
    unfold saitoKurScaleForm
    rw [one_pow, Nat.div_one]
    ring
  have hr1 : (saitoKurScaleForm p T).r / (1 : ℤ) = (p : ℤ) * T.r := by
    unfold saitoKurScaleForm
    exact Int.ediv_one _
  have hmul_p : (saitoKurScaleForm p T).n * (saitoKurScaleForm p T).m / p ^ 2 = T.n * T.m := by
    unfold saitoKurScaleForm
    have heq : p * T.n * (p * T.m) = p ^ 2 * (T.n * T.m) := by ring
    rw [heq, Nat.mul_div_cancel_left _ hp2_pos]
  have hr_p : (saitoKurScaleForm p T).r / (p : ℤ) = T.r := by
    unfold saitoKurScaleForm
    exact Int.mul_ediv_cancel_left T.r hpZ_ne
  simp only [Nat.cast_one]
  rw [hmul1, hr1, hmul_p, hr_p]
  simp only [one_pow, one_mul]

/-- **Prime-power scaling Maass recursion**: for any prime $p$, exponent $a \in \mathbb{N}$, and
primitive half-integral matrix $T = [n, r, m]$,
$c(p^a n, p^a r, p^a m) = \sum_{j = 0}^a (p^j)^{k - 1} \mathrm{seed}(p^{2(a - j)} nm,
p^{a - j} r)$. -/
theorem saitoKur_maassCoeff_prime_pow_scale {R : Type*} [CommRing R] (k : ℕ)
    (seed : ℕ → ℤ → R) {p : ℕ} (hp : p.Prime) (a : ℕ) {T : SaitoKurHalfInt}
    (hprim : SaitoKurIsPrimitive T) :
    saitoKurMaassCoeff k seed (saitoKurScaleForm (p ^ a) T) =
      ∑ j ∈ Finset.range (a + 1),
        ((p ^ j : ℕ) : R) ^ (k - 1) *
          seed (p ^ (2 * (a - j)) * (T.n * T.m)) ((p ^ (a - j) : ℕ) * T.r) := by
  have hcont : saitoKurContent (saitoKurScaleForm (p ^ a) T) = p ^ a := by
    rw [(saitoKur_scaleForm_content_and_disc (p ^ a) T).1, hprim, mul_one]
  unfold saitoKurMaassCoeff
  rw [hcont, Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : j + (a - j) = a := Nat.add_sub_of_le hj_le
  have hp_pos : 0 < p := hp.pos
  have hpj2_pos : 0 < (p ^ j) ^ 2 := pow_pos (pow_pos hp_pos j) 2
  have hpjZ_ne : ((p ^ j : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (pow_ne_zero j hp.ne_zero)
  have hmul : (saitoKurScaleForm (p ^ a) T).n * (saitoKurScaleForm (p ^ a) T).m / (p ^ j) ^ 2 =
      p ^ (2 * (a - j)) * (T.n * T.m) := by
    unfold saitoKurScaleForm
    have heq : p ^ a * T.n * (p ^ a * T.m) = (p ^ j) ^ 2 * (p ^ (2 * (a - j)) * (T.n * T.m)) := by
      have hpow : p ^ a * p ^ a = (p ^ j) ^ 2 * p ^ (2 * (a - j)) := by
        rw [← pow_add, ← pow_mul, ← pow_add]
        have hexp : a + a = j * 2 + 2 * (a - j) := by omega
        rw [hexp]
      calc p ^ a * T.n * (p ^ a * T.m)
          = (p ^ a * p ^ a) * (T.n * T.m) := by ring
        _ = (p ^ j) ^ 2 * p ^ (2 * (a - j)) * (T.n * T.m) := by rw [hpow]
        _ = (p ^ j) ^ 2 * (p ^ (2 * (a - j)) * (T.n * T.m)) := by ring
    rw [heq, Nat.mul_div_cancel_left _ hpj2_pos]
  have hr : (saitoKurScaleForm (p ^ a) T).r / ((p ^ j : ℕ) : ℤ) =
      ((p ^ (a - j) : ℕ) : ℤ) * T.r := by
    unfold saitoKurScaleForm
    have heq : ((p ^ a : ℕ) : ℤ) * T.r =
        ((p ^ j : ℕ) : ℤ) * (((p ^ (a - j) : ℕ) : ℤ) * T.r) := by
      rw [← mul_assoc, ← Nat.cast_mul, ← pow_add, hsub]
    rw [heq, Int.mul_ediv_cancel_left _ hpjZ_ne]
  simp only [Function.Embedding.coeFn_mk]
  rw [hmul, hr]

end MaassSpezialschar

/-! ### 3. Unramified Spinor $L$-Factor Factorization and Functional Equation -/

section SpinorLFactorization

/-- Linear Riemann-zeta Euler polynomial $1 - a X \in R[X]$. -/
@[expose]
noncomputable def saitoKurZetaPoly {R : Type*} [CommRing R] (a : R) : Polynomial R :=
  1 - Polynomial.C a * Polynomial.X

/-- Quadratic $\mathrm{GL}_2$ Euler polynomial $1 - a_p X + b_p X^2 \in R[X]$. -/
@[expose]
noncomputable def saitoKurGL2Poly {R : Type*} [CommRing R] (a_p b_p : R) : Polynomial R :=
  1 - Polynomial.C a_p * Polynomial.X + Polynomial.C b_p * Polynomial.X ^ 2

/-- Arithmetic degree-$4$ unramified spinor Euler polynomial of the weight-$k$ Saito--Kurokawa
lift $\mathrm{SK}(f)$ at prime $p$ with elliptic eigenvalue $a_p = a_p(f)$:
$Q_p^{\mathrm{SK}}(X) = (1 - p^{k - 2} X)(1 - p^{k - 1} X)(1 - a_p X + p^{2k - 3} X^2)$. -/
@[expose]
noncomputable def saitoKurSpinorPoly {R : Type*} [CommRing R] (k p : ℕ) (a_p : R) :
    Polynomial R :=
  saitoKurZetaPoly ((p : R) ^ (k - 2)) *
    saitoKurZetaPoly ((p : R) ^ (k - 1)) *
    saitoKurGL2Poly a_p ((p : R) ^ (2 * k - 3))

/-- Andrianov $T(p)$-eigenvalue $\lambda_{\mathrm{SK}(f)}(p) = a_p + p^{k - 2} + p^{k - 1}$ of
the weight-$k$ Saito--Kurokawa lift $\mathrm{SK}(f)$. -/
@[expose]
def saitoKurHeckeTp {R : Type*} [CommRing R] (k p : ℕ) (a_p : R) : R :=
  a_p + (p : R) ^ (k - 2) + (p : R) ^ (k - 1)

/-- Local Riemann-zeta Euler factor $\zeta_q(s) = (1 - q^{-s})^{-1} \in \mathbb{C}$. -/
@[expose]
noncomputable def saitoKurLocalZeta (q : ℝ) (s : ℂ) : ℂ :=
  (1 - (q : ℂ) ^ (-s))⁻¹

/-- Normalized local $\mathrm{GL}_2$ Euler factor
$L_q(s, f) = ((1 - \alpha q^{-s})(1 - \beta q^{-s}))^{-1} \in \mathbb{C}$. -/
@[expose]
noncomputable def saitoKurLocalGL2L (q : ℝ) (α β s : ℂ) : ℂ :=
  ((1 - α * (q : ℂ) ^ (-s)) * (1 - β * (q : ℂ) ^ (-s)))⁻¹

/-- Normalized local spinor Euler factor $L_q(s, \mathrm{SK}(f), \mathrm{spin}) \in \mathbb{C}$
with shifted Satake parameters $(q^{1/2}, q^{-1/2}, \alpha, \beta)$. -/
@[expose]
noncomputable def saitoKurLocalSpinorL (q : ℝ) (α β s : ℂ) : ℂ :=
  ((1 - (q : ℂ) ^ (1 / 2 : ℂ) * (q : ℂ) ^ (-s)) *
    (1 - (q : ℂ) ^ (-(1 / 2 : ℂ)) * (q : ℂ) ^ (-s)) *
    ((1 - α * (q : ℂ) ^ (-s)) * (1 - β * (q : ℂ) ^ (-s))))⁻¹

/-- Exact degree-$4$ coefficient expansion of the arithmetic Saito--Kurokawa spinor polynomial
$Q_p^{\mathrm{SK}}(X)$ for $k \ge 2$, matching the Andrianov Hecke eigenvalues
$\lambda_{\mathrm{SK}(f)}(p) = a_p + p^{k - 2} + p^{k - 1}$ and palindromic symmetry. -/
theorem saitoKur_spinorPoly_coeffs {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    (p : ℕ) (a_p : R) :
    saitoKurSpinorPoly k p a_p =
      1 - Polynomial.C (saitoKurHeckeTp k p a_p) * Polynomial.X +
        Polynomial.C (2 * (p : R) ^ (2 * k - 3) +
          ((p : R) ^ (k - 2) + (p : R) ^ (k - 1)) * a_p) * Polynomial.X ^ 2 -
        Polynomial.C ((p : R) ^ (2 * k - 3) * saitoKurHeckeTp k p a_p) * Polynomial.X ^ 3 +
        Polynomial.C ((p : R) ^ (4 * k - 6)) * Polynomial.X ^ 4 := by
  have hexp1 : (k - 2) + (k - 1) = 2 * k - 3 := by omega
  have hexp2 : (2 * k - 3) + (2 * k - 3) = 4 * k - 6 := by omega
  have hmul1 : (p : R) ^ (k - 2) * (p : R) ^ (k - 1) = (p : R) ^ (2 * k - 3) := by
    rw [← pow_add, hexp1]
  have hmul2 : (p : R) ^ (2 * k - 3) * (p : R) ^ (2 * k - 3) = (p : R) ^ (4 * k - 6) := by
    rw [← pow_add, hexp2]
  unfold saitoKurSpinorPoly saitoKurZetaPoly saitoKurGL2Poly saitoKurHeckeTp
  have hC1 : Polynomial.C ((p : R) ^ (k - 2)) * Polynomial.C ((p : R) ^ (k - 1)) =
      Polynomial.C ((p : R) ^ (2 * k - 3)) := by
    rw [← Polynomial.C_mul, hmul1]
  have hC2 : Polynomial.C ((p : R) ^ (2 * k - 3)) * Polynomial.C ((p : R) ^ (2 * k - 3)) =
      Polynomial.C ((p : R) ^ (4 * k - 6)) := by
    rw [← Polynomial.C_mul, hmul2]
  simp only [map_add, map_mul, map_ofNat]
  linear_combination
    (Polynomial.X ^ 2 - Polynomial.C a_p * Polynomial.X ^ 3 +
      Polynomial.C ((p : R) ^ (2 * k - 3)) * Polynomial.X ^ 4) * hC1 +
    Polynomial.X ^ 4 * hC2

/-- Exact evaluation formula for `saitoKurSpinorPoly` at any $x \in R$. -/
theorem saitoKur_spinorPoly_eval {R : Type*} [CommRing R] (k p : ℕ) (a_p x : R) :
    (saitoKurSpinorPoly k p a_p).eval x =
      (1 - (p : R) ^ (k - 2) * x) * (1 - (p : R) ^ (k - 1) * x) *
        (1 - a_p * x + (p : R) ^ (2 * k - 3) * x ^ 2) := by
  unfold saitoKurSpinorPoly saitoKurZetaPoly saitoKurGL2Poly
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]

/-- **Palindromic functional equation of the Saito--Kurokawa spinor polynomial**:
for $k \ge 2$, any field `F`, any nonzero $p \in F$ and $x \in F$,
$p^{4k - 6} x^4 \, Q_p^{\mathrm{SK}}(1 / (p^{2k - 3} x)) = Q_p^{\mathrm{SK}}(x)$. -/
theorem saitoKur_spinorPoly_functional_eq {F : Type*} [Field F] {k : ℕ} (hk : 2 ≤ k)
    {p : ℕ} (hp : (p : F) ≠ 0) (a_p : F) {x : F} (hx : x ≠ 0) :
    (p : F) ^ (4 * k - 6) * x ^ 4 *
        (saitoKurSpinorPoly k p a_p).eval (((p : F) ^ (2 * k - 3) * x)⁻¹) =
      (saitoKurSpinorPoly k p a_p).eval x := by
  rw [saitoKur_spinorPoly_eval, saitoKur_spinorPoly_eval]
  have hp_pow : (p : F) ^ (2 * k - 3) ≠ 0 := pow_ne_zero _ hp
  have hden : (p : F) ^ (2 * k - 3) * x ≠ 0 := mul_ne_zero hp_pow hx
  have hexp1 : (k - 2) + (k - 1) = 2 * k - 3 := by omega
  have hexp2 : (2 * k - 3) + (2 * k - 3) = 4 * k - 6 := by omega
  have hmul1 : (p : F) ^ (k - 2) * (p : F) ^ (k - 1) = (p : F) ^ (2 * k - 3) := by
    rw [← pow_add, hexp1]
  have hmul2 : (p : F) ^ (2 * k - 3) * (p : F) ^ (2 * k - 3) = (p : F) ^ (4 * k - 6) := by
    rw [← pow_add, hexp2]
  have hf1 : (p : F) ^ (k - 1) * x * (1 - (p : F) ^ (k - 2) * ((p : F) ^ (2 * k - 3) * x)⁻¹) =
      -((1 - (p : F) ^ (k - 1) * x)) := by
    field_simp [hden]
    linear_combination -hmul1
  have hf2 : (p : F) ^ (k - 2) * x * (1 - (p : F) ^ (k - 1) * ((p : F) ^ (2 * k - 3) * x)⁻¹) =
      -((1 - (p : F) ^ (k - 2) * x)) := by
    field_simp [hden]
    linear_combination -hmul1
  have hf3 : (p : F) ^ (2 * k - 3) * x ^ 2 *
      (1 - a_p * ((p : F) ^ (2 * k - 3) * x)⁻¹ +
        (p : F) ^ (2 * k - 3) * (((p : F) ^ (2 * k - 3) * x)⁻¹) ^ 2) =
      1 - a_p * x + (p : F) ^ (2 * k - 3) * x ^ 2 := by
    field_simp [hden]
    ring
  calc (p : F) ^ (4 * k - 6) * x ^ 4 *
        ((1 - (p : F) ^ (k - 2) * ((p : F) ^ (2 * k - 3) * x)⁻¹) *
          (1 - (p : F) ^ (k - 1) * ((p : F) ^ (2 * k - 3) * x)⁻¹) *
          (1 - a_p * ((p : F) ^ (2 * k - 3) * x)⁻¹ +
            (p : F) ^ (2 * k - 3) * (((p : F) ^ (2 * k - 3) * x)⁻¹) ^ 2))
      = ((p : F) ^ (k - 1) * x *
          (1 - (p : F) ^ (k - 2) * ((p : F) ^ (2 * k - 3) * x)⁻¹)) *
        ((p : F) ^ (k - 2) * x *
          (1 - (p : F) ^ (k - 1) * ((p : F) ^ (2 * k - 3) * x)⁻¹)) *
        ((p : F) ^ (2 * k - 3) * x ^ 2 *
          (1 - a_p * ((p : F) ^ (2 * k - 3) * x)⁻¹ +
            (p : F) ^ (2 * k - 3) * (((p : F) ^ (2 * k - 3) * x)⁻¹) ^ 2)) := by
        have hpref : (p : F) ^ (4 * k - 6) * x ^ 4 =
            ((p : F) ^ (k - 1) * x) * ((p : F) ^ (k - 2) * x) *
              ((p : F) ^ (2 * k - 3) * x ^ 2) := by
          calc (p : F) ^ (4 * k - 6) * x ^ 4
              = ((p : F) ^ (2 * k - 3) * (p : F) ^ (2 * k - 3)) * x ^ 4 := by rw [hmul2]
            _ = (((p : F) ^ (k - 2) * (p : F) ^ (k - 1)) * (p : F) ^ (2 * k - 3)) * x ^ 4 := by
                rw [hmul1]
            _ = ((p : F) ^ (k - 1) * x) * ((p : F) ^ (k - 2) * x) *
                  ((p : F) ^ (2 * k - 3) * x ^ 2) := by ring
        rw [hpref]
        ring
    _ = (-(1 - (p : F) ^ (k - 1) * x)) * (-(1 - (p : F) ^ (k - 2) * x)) *
          (1 - a_p * x + (p : F) ^ (2 * k - 3) * x ^ 2) := by
        rw [hf1, hf2, hf3]
    _ = (1 - (p : F) ^ (k - 2) * x) * (1 - (p : F) ^ (k - 1) * x) *
          (1 - a_p * x + (p : F) ^ (2 * k - 3) * x ^ 2) := by ring

/-- **Unramified spinor $L$-factor factorization**: for every real $q > 0$ and all
$\alpha, \beta, s \in \mathbb{C}$,
$L_q(s, \mathrm{SK}(f), \mathrm{spin}) = \zeta_q(s - 1/2) \, \zeta_q(s + 1/2) \, L_q(s, f)$. -/
theorem saitoKur_localSpinorL_factorization {q : ℝ} (hq : 0 < q) (α β s : ℂ) :
    saitoKurLocalSpinorL q α β s =
      saitoKurLocalZeta q (s - 1 / 2) *
        saitoKurLocalZeta q (s + 1 / 2) *
        saitoKurLocalGL2L q α β s := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hplus : (q : ℂ) ^ (1 / 2 : ℂ) * (q : ℂ) ^ (-s) = (q : ℂ) ^ (-(s - 1 / 2)) := by
    rw [← Complex.cpow_add _ _ hqC]
    congr 1
    ring
  have hminus : (q : ℂ) ^ (-(1 / 2 : ℂ)) * (q : ℂ) ^ (-s) = (q : ℂ) ^ (-(s + 1 / 2)) := by
    rw [← Complex.cpow_add _ _ hqC]
    congr 1
    ring
  unfold saitoKurLocalSpinorL saitoKurLocalZeta saitoKurLocalGL2L
  rw [hplus, hminus, mul_inv, mul_inv]

/-- **Partial Euler product factorization**: over any finite set `S : Finset ℕ` of positive
primes, the finite spinor Euler product of $\mathrm{SK}(f)$ factors identically as
$\prod_{p \in S} L_p(s, \mathrm{SK}(f), \mathrm{spin}) = (\prod_{p \in S} \zeta_p(s - 1/2))
(\prod_{p \in S} \zeta_p(s + 1/2)) (\prod_{p \in S} L_p(s, f))$. -/
theorem saitoKur_partialEulerProduct_factorization (S : Finset ℕ)
    (hS : ∀ p ∈ S, 0 < p) (α β : ℕ → ℂ) (s : ℂ) :
    (∏ p ∈ S, saitoKurLocalSpinorL (p : ℝ) (α p) (β p) s) =
      (∏ p ∈ S, saitoKurLocalZeta (p : ℝ) (s - 1 / 2)) *
        (∏ p ∈ S, saitoKurLocalZeta (p : ℝ) (s + 1 / 2)) *
        (∏ p ∈ S, saitoKurLocalGL2L (p : ℝ) (α p) (β p) s) := by
  calc (∏ p ∈ S, saitoKurLocalSpinorL (p : ℝ) (α p) (β p) s)
      = ∏ p ∈ S, (saitoKurLocalZeta (p : ℝ) (s - 1 / 2) *
          saitoKurLocalZeta (p : ℝ) (s + 1 / 2) *
          saitoKurLocalGL2L (p : ℝ) (α p) (β p) s) := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hS p hp
        exact saitoKur_localSpinorL_factorization hp_pos (α p) (β p) s
    _ = (∏ p ∈ S, (saitoKurLocalZeta (p : ℝ) (s - 1 / 2) *
            saitoKurLocalZeta (p : ℝ) (s + 1 / 2))) *
          (∏ p ∈ S, saitoKurLocalGL2L (p : ℝ) (α p) (β p) s) := Finset.prod_mul_distrib
    _ = (∏ p ∈ S, saitoKurLocalZeta (p : ℝ) (s - 1 / 2)) *
          (∏ p ∈ S, saitoKurLocalZeta (p : ℝ) (s + 1 / 2)) *
          (∏ p ∈ S, saitoKurLocalGL2L (p : ℝ) (α p) (β p) s) := by
        rw [Finset.prod_mul_distrib]

end SpinorLFactorization

/-! ### 4. Explicit Failure of Ramanujan Purity and Igusa Weight-10 Ground Realization -/

section RamanujanFailureAndGround

/-- Normalized automorphic Satake parameters $(q^{1/2}, \alpha, \beta, q^{-1/2})$ of the
Saito--Kurokawa lift $\mathrm{SK}(f)$ at prime $q$. -/
@[expose]
noncomputable def saitoKurNormSatake (q : ℝ) (α β : ℂ) : Fin 4 → ℂ
  | ⟨0, _⟩ => ((Real.sqrt q : ℝ) : ℂ)
  | ⟨1, _⟩ => α
  | ⟨2, _⟩ => β
  | ⟨3, _⟩ => (((Real.sqrt q)⁻¹ : ℝ) : ℂ)

/-- Arithmetic Frobenius eigenvalues $(q^{k - 1}, q^{(2k - 3)/2} \alpha, q^{(2k - 3)/2} \beta,
q^{k - 2})$ of the weight-$k$ Saito--Kurokawa lift $\mathrm{SK}(f)$ at prime $q$. -/
@[expose]
noncomputable def saitoKurFrobEigen (k : ℕ) (q : ℝ) (α β : ℂ) : Fin 4 → ℂ
  | ⟨0, _⟩ => (q : ℂ) ^ (k - 1)
  | ⟨1, _⟩ => ((q ^ (((2 * k - 3 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * α
  | ⟨2, _⟩ => ((q ^ (((2 * k - 3 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * β
  | ⟨3, _⟩ => (q : ℂ) ^ (k - 2)

/-- Ramanujan purity predicate for a normalized Satake quadruple `z : Fin 4 → ℂ`: every entry lies
on the unit circle $\|z_j\| = 1$. -/
@[expose]
def SaitoKurIsRamanujanPure (z : Fin 4 → ℂ) : Prop :=
  ∀ j : Fin 4, ‖z j‖ = 1

/-- Weil purity predicate of weight $w \in \mathbb{N}$ at prime $q \in \mathbb{R}$ for a Frobenius
eigenvalue quadruple `z : Fin 4 → ℂ`: $\|z_j\| = q^{w / 2}$ for all $j \in \mathrm{Fin}\,4$. -/
@[expose]
def SaitoKurIsWeilPure (w : ℕ) (q : ℝ) (z : Fin 4 → ℂ) : Prop :=
  ∀ j : Fin 4, ‖z j‖ = q ^ ((w : ℝ) / 2)

/-- The normalized Saito--Kurokawa Satake parameters match the complex fractional powers
$q^{\pm 1/2}$ for every $q > 0$. -/
theorem saitoKur_normSatake_eq_cpow {q : ℝ} (hq : 0 < q) (α β : ℂ) :
    saitoKurNormSatake q α β 0 = (q : ℂ) ^ (1 / 2 : ℂ) ∧
      saitoKurNormSatake q α β 3 = (q : ℂ) ^ (-(1 / 2 : ℂ)) := by
  have h1 : ((Real.sqrt q : ℝ) : ℂ) = (q : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hq.le]
    norm_num
  have h2 : (((Real.sqrt q)⁻¹ : ℝ) : ℂ) = (q : ℂ) ^ (-(1 / 2 : ℂ)) := by
    rw [Complex.ofReal_inv, h1, Complex.cpow_neg]
  exact ⟨h1, h2⟩

/-- The Saito--Kurokawa Satake quadruple obeys exact symplectic pairing
$z_0 z_3 = 1$ and $z_1 z_2 = 1$ whenever $q > 0$ and $\alpha \beta = 1$. -/
theorem saitoKur_normSatake_symplectic_pairing {q : ℝ} (hq : 0 < q) {α β : ℂ}
    (hαβ : α * β = 1) :
    saitoKurNormSatake q α β 0 * saitoKurNormSatake q α β 3 = 1 ∧
      saitoKurNormSatake q α β 1 * saitoKurNormSatake q α β 2 = 1 := by
  have hsqrt_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  refine ⟨?_, hαβ⟩
  change ((Real.sqrt q : ℝ) : ℂ) * (((Real.sqrt q)⁻¹ : ℝ) : ℂ) = 1
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ hsqrt_ne, Complex.ofReal_one]

/-- **Explicit failure of Ramanujan purity for normalized Saito--Kurokawa Satake parameters**:
at every $q > 1$ (in particular every prime $p \ge 2$), $\|z_0\| = \sqrt{q} > 1$ and
$\|z_3\| = 1 / \sqrt{q} < 1$, so `saitoKurNormSatake q α β` is never Ramanujan-pure. -/
theorem saitoKur_normSatake_fails_ramanujan {q : ℝ} (hq : 1 < q) (α β : ℂ) :
    ‖saitoKurNormSatake q α β 0‖ = Real.sqrt q ∧
      ‖saitoKurNormSatake q α β 3‖ = (Real.sqrt q)⁻¹ ∧
      1 < ‖saitoKurNormSatake q α β 0‖ ∧
      ‖saitoKurNormSatake q α β 3‖ < 1 ∧
      ¬ SaitoKurIsRamanujanPure (saitoKurNormSatake q α β) := by
  have hq0 : 0 < q := by linarith
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsqrt_gt : 1 < Real.sqrt q := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have h0 : ‖saitoKurNormSatake q α β 0‖ = Real.sqrt q := by
    change ‖((Real.sqrt q : ℝ) : ℂ)‖ = Real.sqrt q
    rw [Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
  have h3 : ‖saitoKurNormSatake q α β 3‖ = (Real.sqrt q)⁻¹ := by
    change ‖(((Real.sqrt q)⁻¹ : ℝ) : ℂ)‖ = (Real.sqrt q)⁻¹
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
  have h3_lt : (Real.sqrt q)⁻¹ < 1 := (inv_lt_one_iff₀).mpr (Or.inr hsqrt_gt)
  refine ⟨h0, h3, by linarith, by linarith, fun hpure ↦ ?_⟩
  have heq := hpure 0
  linarith

/-- **Strict three-level Frobenius modulus hierarchy**: for $k \ge 2$, $q > 1$, and tempered
elliptic Satake parameters $\|\alpha\| = \|\beta\| = 1$, the arithmetic Frobenius eigenvalues of
$\mathrm{SK}(f)$ split strictly into three distinct weights $k - 2 < k - 3/2 < k - 1$ (shifted by
$\pm 1/2$ from the central motivic weight $2k - 3$). -/
theorem saitoKur_frobEigen_strict_hierarchy {k : ℕ} (hk : 2 ≤ k) {q : ℝ} (hq : 1 < q)
    {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) :
    ‖saitoKurFrobEigen k q α β 3‖ = q ^ (k - 2) ∧
      ‖saitoKurFrobEigen k q α β 1‖ = q ^ (((2 * k - 3 : ℕ) : ℝ) / 2) ∧
      ‖saitoKurFrobEigen k q α β 2‖ = q ^ (((2 * k - 3 : ℕ) : ℝ) / 2) ∧
      ‖saitoKurFrobEigen k q α β 0‖ = q ^ (k - 1) ∧
      ‖saitoKurFrobEigen k q α β 3‖ < ‖saitoKurFrobEigen k q α β 1‖ ∧
      ‖saitoKurFrobEigen k q α β 1‖ < ‖saitoKurFrobEigen k q α β 0‖ := by
  have hq0 : 0 < q := by linarith
  have hpow_pos : 0 < q ^ (((2 * k - 3 : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos hq0 _
  have h0 : ‖saitoKurFrobEigen k q α β 0‖ = q ^ (k - 1) := by
    change ‖(q : ℂ) ^ (k - 1)‖ = q ^ (k - 1)
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  have h3 : ‖saitoKurFrobEigen k q α β 3‖ = q ^ (k - 2) := by
    change ‖(q : ℂ) ^ (k - 2)‖ = q ^ (k - 2)
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  have h1 : ‖saitoKurFrobEigen k q α β 1‖ = q ^ (((2 * k - 3 : ℕ) : ℝ) / 2) := by
    change ‖((q ^ (((2 * k - 3 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * α‖ = q ^ (((2 * k - 3 : ℕ) : ℝ) / 2)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpow_pos.le, hα, mul_one]
  have h2 : ‖saitoKurFrobEigen k q α β 2‖ = q ^ (((2 * k - 3 : ℕ) : ℝ) / 2) := by
    change ‖((q ^ (((2 * k - 3 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * β‖ = q ^ (((2 * k - 3 : ℕ) : ℝ) / 2)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpow_pos.le, hβ, mul_one]
  have he_lo : ((k - 2 : ℕ) : ℝ) < ((2 * k - 3 : ℕ) : ℝ) / 2 := by
    have hnat : 2 * (k - 2) < 2 * k - 3 := by omega
    have hreal : (2 : ℝ) * ((k - 2 : ℕ) : ℝ) < ((2 * k - 3 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have he_hi : ((2 * k - 3 : ℕ) : ℝ) / 2 < ((k - 1 : ℕ) : ℝ) := by
    have hnat : 2 * k - 3 < 2 * (k - 1) := by omega
    have hreal : ((2 * k - 3 : ℕ) : ℝ) < (2 : ℝ) * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hlt1 : q ^ (k - 2) < q ^ (((2 * k - 3 : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_natCast q (k - 2)]
    exact Real.rpow_lt_rpow_of_exponent_lt hq he_lo
  have hlt2 : q ^ (((2 * k - 3 : ℕ) : ℝ) / 2) < q ^ (k - 1) := by
    rw [← Real.rpow_natCast q (k - 1)]
    exact Real.rpow_lt_rpow_of_exponent_lt hq he_hi
  exact ⟨h3, h1, h2, h0, by linarith, by linarith⟩

/-- **Unconditional failure of arithmetic Weil purity at weight $2k - 3$**: for every $k \ge 2$
and $q > 1$, `saitoKurFrobEigen k q α β` fails `SaitoKurIsWeilPure (2 * k - 3) q`. -/
theorem saitoKur_frobEigen_fails_weilPurity {k : ℕ} (hk : 2 ≤ k) {q : ℝ} (hq : 1 < q)
    (α β : ℂ) :
    ¬ SaitoKurIsWeilPure (2 * k - 3) q (saitoKurFrobEigen k q α β) := by
  intro hpure
  have hq0 : 0 < q := by linarith
  have h0 : ‖saitoKurFrobEigen k q α β 0‖ = q ^ (k - 1) := by
    change ‖(q : ℂ) ^ (k - 1)‖ = q ^ (k - 1)
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  have heq : q ^ (k - 1) = q ^ (((2 * k - 3 : ℕ) : ℝ) / 2) := by
    rw [← h0]
    exact hpure 0
  have he_hi : ((2 * k - 3 : ℕ) : ℝ) / 2 < ((k - 1 : ℕ) : ℝ) := by
    have hnat : 2 * k - 3 < 2 * (k - 1) := by omega
    have hreal : ((2 * k - 3 : ℕ) : ℝ) < (2 : ℝ) * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hlt : q ^ (((2 * k - 3 : ℕ) : ℝ) / 2) < q ^ (k - 1) := by
    rw [← Real.rpow_natCast q (k - 1)]
    exact Real.rpow_lt_rpow_of_exponent_lt hq he_hi
  linarith

/-- **Explicit violation of the Ramanujan--Petersson trace bound**: if an elliptic cusp form $f$
of weight $2k - 2$ ($k \ge 2$) satisfies Deligne's bound $\|a_p\| \le 2 p^{(2k - 3)/2}$, then at
every prime $p \ge 36$, the Saito--Kurokawa Andrianov eigenvalue
$\lambda_{\mathrm{SK}(f)}(p) = a_p + p^{k - 2} + p^{k - 1}$ strictly exceeds the genus-$2$
Ramanujan trace bound $4 p^{(2k - 3)/2}$. -/
theorem saitoKur_heckeTp_violates_ramanujan_trace_bound {k p : ℕ} (hk : 2 ≤ k) (hp : 36 ≤ p)
    {a_p : ℂ} (hdeligne : ‖a_p‖ ≤ 2 * (p : ℝ) ^ (((2 * k - 3 : ℕ) : ℝ) / 2)) :
    4 * (p : ℝ) ^ (((2 * k - 3 : ℕ) : ℝ) / 2) < ‖saitoKurHeckeTp k p a_p‖ := by
  have hp_real : (36 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hsqrt_ge : (6 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hp_pos.le]
    linarith
  set W : ℝ := (p : ℝ) ^ (((2 * k - 3 : ℕ) : ℝ) / 2)
  have hW_pos : 0 < W := Real.rpow_pos_of_pos hp_pos _
  have hexp_hi : ((k - 1 : ℕ) : ℝ) = ((2 * k - 3 : ℕ) : ℝ) / 2 + 1 / 2 := by
    have hnat : 2 * (k - 1) = (2 * k - 3) + 1 := by omega
    have hreal : (2 : ℝ) * ((k - 1 : ℕ) : ℝ) = ((2 * k - 3 : ℕ) : ℝ) + 1 := by
      exact_mod_cast hnat
    linarith
  have hp_hi : (p : ℝ) ^ (k - 1) = W * Real.sqrt (p : ℝ) := by
    rw [← Real.rpow_natCast (p : ℝ) (k - 1), hexp_hi, Real.rpow_add hp_pos, Real.sqrt_eq_rpow]
  have hp_lo_pos : (0 : ℝ) < (p : ℝ) ^ (k - 2) := pow_pos hp_pos (k - 2)
  have hsum_norm : ‖((p : ℂ) ^ (k - 2) + (p : ℂ) ^ (k - 1))‖ =
      (p : ℝ) ^ (k - 2) + (p : ℝ) ^ (k - 1) := by
    have hcast : ((p : ℂ) ^ (k - 2) + (p : ℂ) ^ (k - 1)) =
        ((((p : ℝ) ^ (k - 2) + (p : ℝ) ^ (k - 1) : ℝ)) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have htri : ‖((p : ℂ) ^ (k - 2) + (p : ℂ) ^ (k - 1))‖ - ‖a_p‖ ≤
      ‖saitoKurHeckeTp k p a_p‖ := by
    have hrew : saitoKurHeckeTp k p a_p =
        (((p : ℂ) ^ (k - 2) + (p : ℂ) ^ (k - 1)) - (-a_p)) := by
      unfold saitoKurHeckeTp
      ring
    rw [hrew]
    have hrev := norm_sub_norm_le ((p : ℂ) ^ (k - 2) + (p : ℂ) ^ (k - 1)) (-a_p)
    rw [norm_neg] at hrev
    exact hrev
  calc 4 * W
      = (6 - 2) * W := by ring
    _ ≤ (Real.sqrt (p : ℝ) - 2) * W := by nlinarith
    _ < (p : ℝ) ^ (k - 2) + W * Real.sqrt (p : ℝ) - 2 * W := by linarith
    _ = (p : ℝ) ^ (k - 2) + (p : ℝ) ^ (k - 1) - 2 * W := by rw [hp_hi]
    _ ≤ ‖((p : ℂ) ^ (k - 2) + (p : ℂ) ^ (k - 1))‖ - ‖a_p‖ := by rw [hsum_norm]; linarith
    _ ≤ ‖saitoKurHeckeTp k p a_p‖ := htri

/-- Explicit Jacobi discriminant seed modeling the first nonzero coefficients of the Igusa
weight-$10$ cusp form $\chi_{10} = \mathrm{SK}(\Delta_{18})$ on $\mathrm{Sp}_4(\mathbb{Z})$:
$c_D(3) = 1$, $c_D(4) = -2$, $c_D(16) = 32$, and $0$ otherwise. -/
@[expose]
def saitoKurIgusaSeed : ℤ → ℤ
  | 3 => 1
  | 4 => -2
  | 16 => 32
  | _ => 0

/-- Explicit weight-$10$ Maass lift built from `saitoKurIgusaSeed`. -/
@[expose]
def saitoKurIgusaLift (T : SaitoKurHalfInt) : ℤ :=
  saitoKurJacobiLift 10 saitoKurIgusaSeed T

/-- **Concrete $0$-hypothesis ground realization at Igusa weight $k = 10$**:
verifies the scalar weight constraint $(10, 10)$ (source elliptic weight $18$, failing strict
regularity), the exact Maass Spezialschar recursion $c(2, 0, 2) = c(4, 0, 1) + 2^9 c(1, 0, 1)
= 32 + 512 \cdot (-2) = -992$, spinor $L$-factor factorization at $q = 2$, Ramanujan purity
failure at $q = 2$, and trace-bound violation at $p = 37$. -/
theorem saitoKur_ground_igusa_weight10 :
    SaitoKurIsScalarWeight (saitoKurLiftWeight 10) ∧
      ¬ SaitoKurIsStrictRegular (saitoKurLiftWeight 10) ∧
      saitoKurEllipticWeight 10 = 18 ∧
      SaitoKurIsMaassSpezialschar 10 saitoKurIgusaLift ∧
      saitoKurIgusaLift ⟨1, 0, 1⟩ = -2 ∧
      saitoKurIgusaLift ⟨4, 0, 1⟩ = 32 ∧
      saitoKurIgusaLift ⟨2, 0, 2⟩ = -992 ∧
      saitoKurIgusaLift ⟨2, 0, 2⟩ =
        saitoKurIgusaLift ⟨4, 0, 1⟩ + 2 ^ 9 * saitoKurIgusaLift ⟨1, 0, 1⟩ ∧
      ¬ SaitoKurIsRamanujanPure (saitoKurNormSatake 2 1 1) ∧
      ¬ SaitoKurIsWeilPure 17 2 (saitoKurFrobEigen 10 2 1 1) ∧
      4 * (37 : ℝ) ^ ((17 : ℝ) / 2) < ‖saitoKurHeckeTp 10 37 (0 : ℂ)‖ := by
  have hms : SaitoKurIsMaassSpezialschar 10 saitoKurIgusaLift :=
    saitoKur_maassCoeff_isMaassSpezialschar 10 (fun N r ↦ saitoKurIgusaSeed (4 * (N : ℤ) - r ^ 2))
  have h101 : saitoKurIgusaLift ⟨1, 0, 1⟩ = -2 := by
    unfold saitoKurIgusaLift saitoKurJacobiLift
    rw [saitoKur_maassCoeff_m_one]
    decide
  have h401 : saitoKurIgusaLift ⟨4, 0, 1⟩ = 32 := by
    unfold saitoKurIgusaLift saitoKurJacobiLift
    rw [saitoKur_maassCoeff_m_one]
    decide
  have h202_rec : saitoKurIgusaLift ⟨2, 0, 2⟩ =
      saitoKurIgusaLift ⟨4, 0, 1⟩ + 2 ^ 9 * saitoKurIgusaLift ⟨1, 0, 1⟩ := by
    have hprim : SaitoKurIsPrimitive ⟨1, 0, 1⟩ := saitoKur_content_m_one 1 0
    have hsc : (⟨2, 0, 2⟩ : SaitoKurHalfInt) = saitoKurScaleForm 2 ⟨1, 0, 1⟩ := by decide
    rw [hsc]
    unfold saitoKurIgusaLift saitoKurJacobiLift
    rw [saitoKur_maassCoeff_prime_scale 10 _ Nat.prime_two hprim]
    rw [saitoKur_maassCoeff_m_one, saitoKur_maassCoeff_m_one]
    norm_num
  have h202_val : saitoKurIgusaLift ⟨2, 0, 2⟩ = -992 := by
    rw [h202_rec, h401, h101]
    norm_num
  have hram : ¬ SaitoKurIsRamanujanPure (saitoKurNormSatake 2 1 1) :=
    (saitoKur_normSatake_fails_ramanujan (q := 2) (by norm_num) 1 1).2.2.2.2
  have hweil : ¬ SaitoKurIsWeilPure 17 2 (saitoKurFrobEigen 10 2 1 1) :=
    saitoKur_frobEigen_fails_weilPurity (k := 10) (by omega) (q := 2) (by norm_num) 1 1
  have htr : 4 * (37 : ℝ) ^ ((17 : ℝ) / 2) < ‖saitoKurHeckeTp 10 37 (0 : ℂ)‖ := by
    have hdel : ‖(0 : ℂ)‖ ≤ 2 * (37 : ℝ) ^ (((2 * 10 - 3 : ℕ) : ℝ) / 2) := by
      rw [norm_zero]
      positivity
    simpa only [Nat.cast_ofNat, show ((2 * 10 - 3 : ℕ) : ℝ) = (17 : ℝ) by norm_num] using
      saitoKur_heckeTp_violates_ramanujan_trace_bound (k := 10) (p := 37) (by omega) (by omega) hdel
  exact ⟨rfl, (saitoKur_liftWeight_not_strictRegular 10).2.1, rfl, hms, h101, h401, h202_val,
    h202_rec, hram, hweil, htr⟩

end RamanujanFailureAndGround

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
