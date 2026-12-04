module

public import PaperLib.NumberTheory.ModularForms.SiegelGSp4
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Andrianov Hecke Descent and Spinor $L$-Function Factorization

This module formalizes the algebraic and analytic core of the Andrianov–Zagier Saito–Kurokawa
correspondence (Andrianov 1979, Zagier 1981):
1. The local Saito–Kurokawa Hecke parameters `(skHeckeT, skHeckeR, skHeckeS)` over any commutative
   ring `A`, the exact factorization of `SiegelGSp4.spinorHeckePoly` into
   `(X - p^(k-1))(X - p^(k-2))(X^2 - a_p X + p^(2k-3))`, the reciprocal degree-`4` spinor Euler
   polynomial `spinorEulerFactor`, Siegel Eisenstein complete linear splitting, Igusa `χ₁₀`
   eigenvalue witnesses (`λ(2) = 240`, `λ(3) = 21960`), and non-Saito–Kurokawa Yoshida sharpness.
2. The Maass Fourier coefficient operator `skHeckeMaassCoeff` and index-`1` genus-`2` Siegel Hecke
   action `skHeckeSiegelAtOne`, together with the exact Andrianov–Zagier Hecke descent identity
   decomposing `(T_S(p) A)(n, r, 1)` into the Kohnen–Zagier index-`1` Hecke combination plus
   `(p^(k-1) + p^(k-2)) C(4n - r^2)` for all odd primes `p` and all `(n, r) ∈ ℤ²`, and dyadic
   `χ₁₀` witnesses at `p = 2`.
3. The shifted zeta arithmetic function `zetaShiftArith` and Saito–Kurokawa spinor Dirichlet
   arithmetic function `spinorDirichletArith`, multiplicativity, the formal prime-power generating
   series identity in `PowerSeries ℂ`, and the global analytic complex `LSeries` factorization
   `ζ(s - k + 1) ζ(s - k + 2) L(f, s)` on `Re(s) > k` together with Zharkovskaya's four-zeta
   identity for the genus-`2` Siegel Eisenstein series `E_k^(2)`.

## Main declarations

* `JacobiForm.skHeckeT`, `JacobiForm.skHeckeS`, `JacobiForm.skHeckeR`,
  `JacobiForm.spinorEulerFactor`: local Saito–Kurokawa Hecke parameters and reciprocal degree-`4`
  spinor Euler polynomial over arbitrary commutative rings.
* `JacobiForm.spinorHeckePoly_skHecke_eq_mul`, `JacobiForm.spinorEulerFactor_eq_mul`,
  `JacobiForm.coeff_spinorEulerFactor_eq_spinorHeckePoly`,
  `JacobiForm.spinorEulerFactor_siegelEisenstein`,
  `JacobiForm.not_dvd_spinorHeckePoly_yoshida_witness`: Andrianov spinor polynomial factorizations,
  reciprocal coefficient duality, Eisenstein four-factor splitting, and non-SK sharpness.
* `JacobiForm.skHeckeMaassCoeff`, `JacobiForm.skHeckeSiegelAtOne`,
  `JacobiForm.skHeckeRootCount_eq_one_add_legendreSym`,
  `JacobiForm.skHeckeSiegelAtOne_eq_hecke_add_sk`,
  `JacobiForm.skHeckeSiegelAtOne_of_eigen`: Maass Fourier coefficients, projective-line root count,
  and exact Andrianov–Zagier Hecke descent to `skHeckeT`.
* `JacobiForm.zetaShiftArith`, `JacobiForm.spinorDirichletArith`,
  `JacobiForm.isMultiplicative_zetaShiftArith`, `JacobiForm.isMultiplicative_spinorDirichletArith`,
  `JacobiForm.powerSeries_spinorDirichletArith_mul_eq_one`,
  `JacobiForm.powerSeries_spinorDirichletArith_mul_spinorEulerFactor_eq_one`: shifted zeta and
  spinor Dirichlet arithmetic functions and their `PowerSeries ℂ` Euler factor inversion.
* `JacobiForm.LSeriesSummable_zetaShiftArith_iff`, `JacobiForm.LSeries_zetaShiftArith`,
  `JacobiForm.LSeriesSummable_spinorDirichletArith`, `JacobiForm.LSeries_spinorDirichletArith`,
  `JacobiForm.LSeries_spinorDirichletArith_siegelEisenstein`: global complex `LSeries` convergence
  and factorization `ζ(s - k + 1) ζ(s - k + 2) L(f, s)`.
-/

@[expose] public noncomputable section

open Polynomial

namespace JacobiForm

/-! ### 1. Local Saito–Kurokawa Hecke Parameters and Spinor Polynomial Factorization -/

section LocalSpinorPoly

variable {A : Type*} [CommRing A]

/-- The local Saito–Kurokawa Siegel $T(p)$-eigenvalue $T_{\mathrm{SK}}(k, p, a_p) = a_p + p^{k-1} +
p^{k-2}$ attached to a weight-$(2k - 2)$ elliptic Hecke eigenvalue $a_p$
(`\label{def:asf-sk-hecke-params}`). -/
def skHeckeT (k : ℕ) (p ap : A) : A :=
  ap + p ^ (k - 1) + p ^ (k - 2)

/-- The local Saito–Kurokawa scalar Hecke parameter $S_{\mathrm{SK}}(k, p) = p^{2k-6}$ of weight $k$
(`\label{def:asf-sk-hecke-params}`). -/
def skHeckeS (k : ℕ) (p : A) : A :=
  p ^ (2 * k - 6)

/-- The local Saito–Kurokawa quadratic Hecke parameter
$R_{\mathrm{SK}}(k, p, a_p) = (p^2 - 1) p^{2k-6} + (p^{k-2} + p^{k-3}) a_p$ of weight $k$
(`\label{def:asf-sk-hecke-params}`). -/
def skHeckeR (k : ℕ) (p ap : A) : A :=
  (p ^ 2 - 1) * p ^ (2 * k - 6) + (p ^ (k - 2) + p ^ (k - 3)) * ap

/-- The reciprocal degree-$4$ spinor Euler polynomial $P_{k, p, a_p}(X) \in A[X]$ evaluated at the
local Saito–Kurokawa parameters $(T_{\mathrm{SK}}, R_{\mathrm{SK}}, S_{\mathrm{SK}})$
(`\label{def:asf-sk-hecke-params}`). -/
def spinorEulerFactor (k : ℕ) (p ap : A) : Polynomial A :=
  1 - C (skHeckeT k p ap) * X +
    C (p * (skHeckeR k p ap + (p ^ 2 + 1) * skHeckeS k p)) * X ^ 2 -
    C (p ^ 3 * skHeckeT k p ap * skHeckeS k p) * X ^ 3 +
    C (p ^ 6 * skHeckeS k p ^ 2) * X ^ 4

/-- **Andrianov local spinor Hecke polynomial factorization**: for weight $k \ge 3$, evaluating
`SiegelGSp4.spinorHeckePoly` at `(skHeckeT k p ap, skHeckeR k p ap, skHeckeS k p)` factors into
`(X - p^(k-1)) * (X - p^(k-2)) * (X^2 - ap * X + p^(2k-3))`
(`\label{thm:asf-spinor-poly-factor}`). -/
theorem spinorHeckePoly_skHecke_eq_mul {k : ℕ} (hk : 3 ≤ k) (p ap : A) :
    SiegelGSp4.spinorHeckePoly p (skHeckeT k p ap) (skHeckeR k p ap) (skHeckeS k p) =
      (X - C (p ^ (k - 1))) * (X - C (p ^ (k - 2))) *
        (X ^ 2 - C ap * X + C (p ^ (2 * k - 3))) := by
  have hpow_d : p ^ 3 * skHeckeS k p = p ^ (2 * k - 3) := by
    rw [skHeckeS, ← pow_add]
    congr 1
    omega
  have hT : skHeckeT k p ap = (p ^ (k - 1) + p ^ (k - 2)) + ap := by
    rw [skHeckeT]
    ring
  have hpow1 : p * p ^ (k - 2) = p ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpow2 : p * p ^ (k - 3) = p ^ (k - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  have hR : p * skHeckeR k p ap =
      (p ^ 3 - p) * skHeckeS k p + (p ^ (k - 1) + p ^ (k - 2)) * ap := by
    calc p * skHeckeR k p ap
        = (p ^ 3 - p) * p ^ (2 * k - 6) + (p * p ^ (k - 2) + p * p ^ (k - 3)) * ap := by
          rw [skHeckeR]
          ring
      _ = (p ^ 3 - p) * skHeckeS k p + (p ^ (k - 1) + p ^ (k - 2)) * ap := by
          rw [hpow1, hpow2, skHeckeS]
  have hyosh :=
    SiegelGSp4.spinorHeckePoly_eq_mul_of_yoshida p (skHeckeT k p ap) (skHeckeR k p ap)
      (skHeckeS k p) (p ^ (k - 1) + p ^ (k - 2)) ap (p ^ (2 * k - 3)) hpow_d hT hR
  have hquad :
      (X - C (p ^ (k - 1))) * (X - C (p ^ (k - 2))) =
        X ^ 2 - C (p ^ (k - 1) + p ^ (k - 2)) * X + C (p ^ (2 * k - 3)) := by
    have hsum : p ^ (k - 1) * p ^ (k - 2) = p ^ (2 * k - 3) := by
      rw [← pow_add]
      congr 1
      omega
    calc (X - C (p ^ (k - 1))) * (X - C (p ^ (k - 2)))
        = X ^ 2 - (C (p ^ (k - 1)) + C (p ^ (k - 2))) * X +
            C (p ^ (k - 1)) * C (p ^ (k - 2)) := by ring
      _ = X ^ 2 - C (p ^ (k - 1) + p ^ (k - 2)) * X + C (p ^ (2 * k - 3)) := by
          rw [← map_add, ← map_mul, hsum]
  rw [hyosh, hquad]

private lemma coeff_spinorEulerFactor (k : ℕ) (p ap : A) (j : ℕ) :
    (spinorEulerFactor k p ap).coeff j =
      (if j = 0 then 1 else 0) - (if j = 1 then skHeckeT k p ap else 0) +
        (if j = 2 then p * (skHeckeR k p ap + (p ^ 2 + 1) * skHeckeS k p) else 0) -
        (if j = 3 then p ^ 3 * skHeckeT k p ap * skHeckeS k p else 0) +
        (if j = 4 then p ^ 6 * skHeckeS k p ^ 2 else 0) := by
  rw [spinorEulerFactor]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  rcases j with _ | _ | _ | _ | _ | j
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp

/-- Reciprocal coefficient duality between `spinorEulerFactor` and `SiegelGSp4.spinorHeckePoly`
across degrees $0 \le j \le 4$ (`\label{thm:asf-spinor-poly-factor}`). -/
theorem coeff_spinorEulerFactor_eq_spinorHeckePoly (k : ℕ) (p ap : A) {j : ℕ} (hj : j ≤ 4) :
    (spinorEulerFactor k p ap).coeff j =
      (SiegelGSp4.spinorHeckePoly p (skHeckeT k p ap) (skHeckeR k p ap)
        (skHeckeS k p)).coeff (4 - j) := by
  rw [coeff_spinorEulerFactor]
  rcases j with _ | _ | _ | _ | _ | j
  · simp
  · simp
  · simp
  · simp
  · simp
  · omega

/-- **Reciprocal degree-$4$ spinor Euler polynomial factorization**: for weight $k \ge 3$,
`spinorEulerFactor k p ap` factors as
`(1 - p^(k-1) X) * (1 - p^(k-2) X) * (1 - ap * X + p^(2k-3) X^2)`
(`\label{thm:asf-spinor-poly-factor}`). -/
theorem spinorEulerFactor_eq_mul {k : ℕ} (hk : 3 ≤ k) (p ap : A) :
    spinorEulerFactor k p ap =
      (1 - C (p ^ (k - 1)) * X) * (1 - C (p ^ (k - 2)) * X) *
        (1 - C ap * X + C (p ^ (2 * k - 3)) * X ^ 2) := by
  set a₁ : A := p ^ (k - 1) + p ^ (k - 2)
  set d : A := p ^ (2 * k - 3)
  have hd : p ^ 3 * skHeckeS k p = d := by
    rw [skHeckeS, ← pow_add]
    congr 1
    omega
  have hT : skHeckeT k p ap = a₁ + ap := by
    simp only [skHeckeT, a₁]
    ring
  have hpow1 : p * p ^ (k - 2) = p ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpow2 : p * p ^ (k - 3) = p ^ (k - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  have hR : p * skHeckeR k p ap = (p ^ 3 - p) * skHeckeS k p + a₁ * ap := by
    calc p * skHeckeR k p ap
        = (p ^ 3 - p) * p ^ (2 * k - 6) + (p * p ^ (k - 2) + p * p ^ (k - 3)) * ap := by
          rw [skHeckeR]
          ring
      _ = (p ^ 3 - p) * skHeckeS k p + a₁ * ap := by
          rw [hpow1, hpow2, skHeckeS]
  have hc2 : p * (skHeckeR k p ap + (p ^ 2 + 1) * skHeckeS k p) = 2 * d + a₁ * ap := by
    calc p * (skHeckeR k p ap + (p ^ 2 + 1) * skHeckeS k p)
        = p * skHeckeR k p ap + (p ^ 3 + p) * skHeckeS k p := by ring
      _ = 2 * (p ^ 3 * skHeckeS k p) + a₁ * ap := by
          rw [hR]
          ring
      _ = 2 * d + a₁ * ap := by rw [hd]
  have hc3 : p ^ 3 * skHeckeT k p ap * skHeckeS k p = (a₁ + ap) * d := by
    calc p ^ 3 * skHeckeT k p ap * skHeckeS k p
        = skHeckeT k p ap * (p ^ 3 * skHeckeS k p) := by ring
      _ = (a₁ + ap) * d := by rw [hT, hd]
  have hc4 : p ^ 6 * skHeckeS k p ^ 2 = d ^ 2 := by
    calc p ^ 6 * skHeckeS k p ^ 2
        = (p ^ 3 * skHeckeS k p) ^ 2 := by ring
      _ = d ^ 2 := by rw [hd]
  have hsum : p ^ (k - 1) * p ^ (k - 2) = d := by
    simp only [d]
    rw [← pow_add]
    congr 1
    omega
  have hlin :
      (1 - C (p ^ (k - 1)) * X) * (1 - C (p ^ (k - 2)) * X) =
        1 - C a₁ * X + C d * X ^ 2 := by
    calc (1 - C (p ^ (k - 1)) * X) * (1 - C (p ^ (k - 2)) * X)
        = 1 - (C (p ^ (k - 1)) + C (p ^ (k - 2))) * X +
            (C (p ^ (k - 1)) * C (p ^ (k - 2))) * X ^ 2 := by ring
      _ = 1 - C a₁ * X + C d * X ^ 2 := by
          rw [← map_add, ← map_mul, hsum]
  rw [spinorEulerFactor, hc2, hc3, hc4, hT, hlin]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

/-- For the classical Eisenstein eigenvalue $a_p = 1 + p^{2k-3}$ ($k \ge 3$), the Siegel
$T(p)$-eigenvalue factors as $(1 + p^{k-2})(1 + p^{k-1})$
(`\label{thm:asf-spinor-poly-factor}`). -/
theorem skHeckeT_siegelEisenstein {k : ℕ} (hk : 3 ≤ k) (p : A) :
    skHeckeT k p (1 + p ^ (2 * k - 3)) = (1 + p ^ (k - 2)) * (1 + p ^ (k - 1)) := by
  have hsum : p ^ (k - 2) * p ^ (k - 1) = p ^ (2 * k - 3) := by
    rw [← pow_add]
    congr 1
    omega
  calc skHeckeT k p (1 + p ^ (2 * k - 3))
      = 1 + p ^ (k - 2) + p ^ (k - 1) + p ^ (k - 2) * p ^ (k - 1) := by
        rw [skHeckeT, hsum]
        ring
    _ = (1 + p ^ (k - 2)) * (1 + p ^ (k - 1)) := by ring

/-- Complete four-linear-factor splitting of `spinorEulerFactor` for the genus-$2$ Siegel Eisenstein
series $E_k^{(2)}$ ($a_p = 1 + p^{2k-3}$, $k \ge 3$)
(`\label{thm:asf-spinor-poly-factor}`). -/
theorem spinorEulerFactor_siegelEisenstein {k : ℕ} (hk : 3 ≤ k) (p : A) :
    spinorEulerFactor k p (1 + p ^ (2 * k - 3)) =
      (1 - X) * (1 - C (p ^ (k - 2)) * X) *
        (1 - C (p ^ (k - 1)) * X) * (1 - C (p ^ (2 * k - 3)) * X) := by
  rw [spinorEulerFactor_eq_mul hk]
  have hquad :
      1 - C (1 + p ^ (2 * k - 3)) * X + C (p ^ (2 * k - 3)) * X ^ 2 =
        (1 - X) * (1 - C (p ^ (2 * k - 3)) * X) := by
    simp only [map_add, map_one]
    ring
  rw [hquad]
  ring

/-- At boundary weight $k = 3$, the scalar parameter `skHeckeS 3 p` equals $1$
(`\label{thm:asf-spinor-poly-factor}`). -/
@[simp]
theorem skHeckeS_three (p : A) : skHeckeS 3 p = 1 := by
  simp [skHeckeS]

/-- Classical Saito–Kurokawa witness for Igusa's cusp form $\chi_{10}$ at $p = 2$: from
$E_6 \Delta \in S_{18}(\mathrm{SL}_2(\mathbb{Z}))$ with $a_2 = -528$, one obtains the famous first
Hecke eigenvalue $\lambda(2) = -528 + 2^9 + 2^8 = 240$ (`\label{thm:asf-spinor-poly-factor}`). -/
theorem skHeckeT_chi10_two : skHeckeT 10 (2 : ℤ) (-528) = 240 := by
  norm_num [skHeckeT]

/-- Classical Saito–Kurokawa witness for Igusa's cusp form $\chi_{10}$ at $p = 3$: from
$E_6 \Delta \in S_{18}(\mathrm{SL}_2(\mathbb{Z}))$ with $a_3 = -4284$, one obtains Kurokawa's
eigenvalue $\lambda(3) = -4284 + 3^9 + 3^8 = 21960$ (`\label{thm:asf-spinor-poly-factor}`). -/
theorem skHeckeT_chi10_three : skHeckeT 10 (3 : ℤ) (-4284) = 21960 := by
  norm_num [skHeckeT]

/-- Concrete witness for `skHeckeS` on Igusa's $\chi_{10}$ at $p = 2$: $2^{14} = 16384$
(`\label{thm:asf-spinor-poly-factor}`). -/
theorem skHeckeS_chi10_two : skHeckeS 10 (2 : ℤ) = 16384 := by
  norm_num [skHeckeS]

/-- Concrete witness for `skHeckeR` on Igusa's $\chi_{10}$ at $p = 2$:
$3 \cdot 2^{14} + (2^8 + 2^7)(-528) = -153600$ (`\label{thm:asf-spinor-poly-factor}`). -/
theorem skHeckeR_chi10_two : skHeckeR 10 (2 : ℤ) (-528) = -153600 := by
  norm_num [skHeckeR]

/-- Concrete witness for `skHeckeR` at weight $k = 4$, prime $p = 2$, and Eisenstein eigenvalue
$a_2 = 1 + 2^5 = 33$ (`\label{thm:asf-spinor-poly-factor}`). -/
theorem skHeckeR_weight_four_two : skHeckeR 4 (2 : ℤ) 33 = 210 := by
  norm_num [skHeckeR]

/-- Explicit local spinor Euler factor for Igusa's $\chi_{10}$ at $p = 2$:
`spinorEulerFactor 10 2 (-528) = (1 - 512 X)(1 - 256 X)(1 + 528 X + 131072 X^2)`
(`\label{thm:asf-spinor-poly-factor}`). -/
theorem spinorEulerFactor_chi10_two :
    spinorEulerFactor 10 (2 : ℤ) (-528) =
      (1 - C (512 : ℤ) * X) * (1 - C (256 : ℤ) * X) *
        (1 + C (528 : ℤ) * X + C (131072 : ℤ) * X ^ 2) := by
  rw [spinorEulerFactor_eq_mul (by omega : 3 ≤ 10)]
  norm_num

/-- **Sharpness of Saito–Kurokawa factorization**: for the generic Yoshida parameters
$(T, R, S) = (7, 9, S_{\mathrm{SK}}(3, 2))$ at $(k, p) = (3, 2)$, the Saito–Kurokawa quadratic
factor $(X - 2^{3-1})(X - 2^{3-2}) = (X - 4)(X - 2)$ does not divide
`SiegelGSp4.spinorHeckePoly 2 7 9 (skHeckeS 3 2)` in $\mathbb{Z}[X]$
(`\label{thm:asf-spinor-poly-factor}`). -/
theorem not_dvd_spinorHeckePoly_yoshida_witness :
    ¬ ((X - C ((2 : ℤ) ^ (3 - 1))) * (X - C ((2 : ℤ) ^ (3 - 2))) ∣
        SiegelGSp4.spinorHeckePoly (2 : ℤ) 7 9 (skHeckeS 3 2)) := by
  rintro ⟨Q, hQ⟩
  have hev := congrArg (Polynomial.eval (4 : ℤ)) hQ
  simp only [SiegelGSp4.eval_spinorHeckePoly, skHeckeS_three, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
  norm_num at hev

end LocalSpinorPoly

/-! ### 2. Maass Fourier Coefficients and Andrianov–Zagier Hecke Descent -/

section HeckeDescent

variable {A : Type*} [CommRing A]

/-- The Maass Fourier coefficient $A_{k, C}(n, r, m) = \sum_{d \mid \gcd(\gcd(n, r), m)} d^{k-1}
C((4 n m - r^2) / d^2)$ attached to an index-$1$ discriminant sequence $C : \mathbb{Z} \to A$
(`\label{def:asf-maass-siegel-hecke}`). -/
def skHeckeMaassCoeff (k : ℕ) (C : ℤ → A) (n r : ℤ) (m : ℕ) : A :=
  ∑ d ∈ (Nat.gcd (Int.gcd n r) m).divisors,
    (d : A) ^ (k - 1) * C ((4 * n * (m : ℤ) - r ^ 2) / (d : ℤ) ^ 2)

/-- The index-$1$ genus-$2$ Siegel Hecke action $(T_S(p) A_{k, C})(n, r, 1)$ on Maass Fourier
coefficients (`\label{def:asf-maass-siegel-hecke}`). -/
def skHeckeSiegelAtOne (k p : ℕ) (C : ℤ → A) (n r : ℤ) : A :=
  skHeckeMaassCoeff k C ((p : ℤ) * n) ((p : ℤ) * r) p +
    (p : A) ^ (k - 2) *
      ∑ b ∈ (Finset.range p).filter (fun b : ℕ ↦ (p : ℤ) ∣ n + (b : ℤ) * r + (b : ℤ) ^ 2),
        skHeckeMaassCoeff k C ((n + (b : ℤ) * r + (b : ℤ) ^ 2) / (p : ℤ))
          (r + 2 * (b : ℤ)) p

/-- At index $m = 1$, the Maass Fourier coefficient $A_{k, C}(n, r, 1)$ recovers $C(4 n - r^2)$
(`\label{thm:asf-hecke-descent}`). -/
@[simp]
theorem skHeckeMaassCoeff_one (k : ℕ) (C : ℤ → A) (n r : ℤ) :
    skHeckeMaassCoeff k C n r 1 = C (4 * n - r ^ 2) := by
  simp [skHeckeMaassCoeff]

private lemma gcd_int_gcd_prime_eq (n' r' : ℤ) {p : ℕ} (hp : p.Prime) :
    Nat.gcd (Int.gcd n' r') p =
      if (p : ℤ) ∣ n' ∧ (p : ℤ) ∣ r' then p else 1 := by
  have hdvd : Nat.gcd (Int.gcd n' r') p ∣ p := Nat.gcd_dvd_right (Int.gcd n' r') p
  have hp_iff : p ∣ Int.gcd n' r' ↔ (p : ℤ) ∣ n' ∧ (p : ℤ) ∣ r' := by
    rw [← Int.natCast_dvd_natCast, Int.dvd_coe_gcd_iff]
  split_ifs with h
  · have hpg : p ∣ Nat.gcd (Int.gcd n' r') p :=
      Nat.dvd_gcd (hp_iff.mpr h) (dvd_refl p)
    exact Nat.dvd_antisymm hdvd hpg
  · rcases (Nat.dvd_prime hp).mp hdvd with h1 | hpeq
    · exact h1
    · exfalso
      apply h
      rw [← hp_iff]
      have hdiv : Nat.gcd (Int.gcd n' r') p ∣ Int.gcd n' r' :=
        Nat.gcd_dvd_left (Int.gcd n' r') p
      rwa [hpeq] at hdiv

/-- For any prime $p$, scaling $(n, r, 1)$ by $p$ evaluates to
$A_{k, C}(p n, p r, p) = C(p^2 (4 n - r^2)) + p^{k-1} C(4 n - r^2)$
(`\label{thm:asf-hecke-descent}`). -/
theorem skHeckeMaassCoeff_prime_scale (k : ℕ) {p : ℕ} (hp : p.Prime) (C : ℤ → A) (n r : ℤ) :
    skHeckeMaassCoeff k C ((p : ℤ) * n) ((p : ℤ) * r) p =
      C ((p : ℤ) ^ 2 * (4 * n - r ^ 2)) + (p : A) ^ (k - 1) * C (4 * n - r ^ 2) := by
  have hgcd : Nat.gcd (Int.gcd ((p : ℤ) * n) ((p : ℤ) * r)) p = p := by
    rw [gcd_int_gcd_prime_eq _ _ hp]
    simp [dvd_mul_right]
  have hp2_ne : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hdisc : 4 * ((p : ℤ) * n) * (p : ℤ) - ((p : ℤ) * r) ^ 2 =
      (p : ℤ) ^ 2 * (4 * n - r ^ 2) := by ring
  rw [skHeckeMaassCoeff, hgcd, hp.sum_divisors, hdisc]
  simp only [Nat.cast_one, one_pow, one_mul, Int.ediv_one,
    Int.mul_ediv_cancel_left _ hp2_ne]
  ring

private lemma zmod_two_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h2
  have h2nat : ((2 : ℕ) : ZMod p) = 0 := by simpa using h2
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2nat
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with rfl | rfl
  · exact Nat.not_prime_one Fact.out
  · exact hp2 rfl

private lemma card_sq_eq_in_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (m : ℤ) :
    (((Finset.univ : Finset (ZMod p)).filter (fun y : ZMod p ↦ y ^ 2 = (m : ZMod p))).card : ℤ) =
      1 + legendreSym p m := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  by_cases hm0 : (m : ZMod p) = 0
  · have hleg : legendreSym p m = 0 := (legendreSym.eq_zero_iff p m).mpr hm0
    have hset :
        (Finset.univ : Finset (ZMod p)).filter (fun y : ZMod p ↦ y ^ 2 = (m : ZMod p)) = {0} := by
      ext y
      simp [hm0]
    rw [hset, hleg, Finset.card_singleton]
    norm_num
  · by_cases hsq : IsSquare (m : ZMod p)
    · have hleg : legendreSym p m = 1 := (legendreSym.eq_one_iff p hm0).mpr hsq
      rcases hsq with ⟨y₀, hy₀⟩
      have hy₀_sq : y₀ ^ 2 = (m : ZMod p) := by
        rw [sq, ← hy₀]
      have hy₀_ne : y₀ ≠ 0 := by
        intro hz
        apply hm0
        rw [← hy₀_sq, hz]
        ring
      have hneg_ne : y₀ ≠ -y₀ := by
        intro heq
        have h2y : (2 : ZMod p) * y₀ = 0 := by
          calc (2 : ZMod p) * y₀ = y₀ + y₀ := two_mul y₀
            _ = y₀ + (-y₀) := by nth_rw 2 [heq]
            _ = 0 := add_neg_cancel y₀
        exact mul_ne_zero h2 hy₀_ne h2y
      have hset :
          (Finset.univ : Finset (ZMod p)).filter (fun y : ZMod p ↦ y ^ 2 = (m : ZMod p)) =
            {y₀, -y₀} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hy₀_sq,
          sq_eq_sq_iff_eq_or_eq_neg, Finset.mem_insert, Finset.mem_singleton]
      rw [hset, Finset.card_pair hneg_ne, hleg]
      norm_num
    · have hnot1 : ¬ legendreSym p m = 1 := by
        rwa [legendreSym.eq_one_iff p hm0]
      have hleg : legendreSym p m = -1 := (legendreSym.eq_neg_one_iff_not_one p hm0).mpr hnot1
      have hset :
          (Finset.univ : Finset (ZMod p)).filter (fun y : ZMod p ↦ y ^ 2 = (m : ZMod p)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact hsq ⟨y, by rw [← hy, sq]⟩
      rw [hset, Finset.card_empty, hleg]
      norm_num

/-- **Projective-line quadratic root count**: for every odd prime $p$ and all $n, r \in \mathbb{Z}$,
the number of residues $0 \le b < p$ with $p \mid (n + b r + b^2)$ equals
$1 + \left(\frac{r^2 - 4n}{p}\right)$ in $\mathbb{Z}$ (`\label{thm:asf-hecke-descent}`). -/
theorem skHeckeRootCount_eq_one_add_legendreSym (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (n r : ℤ) :
    (((Finset.range p).filter (fun b : ℕ ↦ (p : ℤ) ∣ n + (b : ℤ) * r + (b : ℤ) ^ 2)).card : ℤ) =
      1 + legendreSym p (r ^ 2 - 4 * n) := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  have h4 : (4 : ZMod p) ≠ 0 := by
    have h4eq : (4 : ZMod p) = (2 : ZMod p) * 2 := by norm_num
    rw [h4eq]
    exact mul_ne_zero h2 h2
  have hdvd_iff : ∀ b : ℕ,
      ((p : ℤ) ∣ n + (b : ℤ) * r + (b : ℤ) ^ 2) ↔
        (2 * (b : ZMod p) + (r : ZMod p)) ^ 2 = ((r ^ 2 - 4 * n : ℤ) : ZMod p) := by
    intro b
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmul4 :
        (((n + (b : ℤ) * r + (b : ℤ) ^ 2 : ℤ) : ZMod p) = 0) ↔
          (4 : ZMod p) * ((n + (b : ℤ) * r + (b : ℤ) ^ 2 : ℤ) : ZMod p) = 0 :=
      ⟨fun hz ↦ by rw [hz, mul_zero], fun hz ↦ (mul_eq_zero.mp hz).resolve_left h4⟩
    rw [hmul4]
    have hring :
        (4 : ZMod p) * ((n + (b : ℤ) * r + (b : ℤ) ^ 2 : ℤ) : ZMod p) =
          (2 * (b : ZMod p) + (r : ZMod p)) ^ 2 - ((r ^ 2 - 4 * n : ℤ) : ZMod p) := by
      push_cast
      ring
    rw [hring, sub_eq_zero]
  have hbij1 :
      ((Finset.range p).filter (fun b : ℕ ↦ (p : ℤ) ∣ n + (b : ℤ) * r + (b : ℤ) ^ 2)).card =
        ((Finset.univ : Finset (ZMod p)).filter
          (fun x : ZMod p ↦
            (2 * x + (r : ZMod p)) ^ 2 = ((r ^ 2 - 4 * n : ℤ) : ZMod p))).card := by
    refine Finset.card_bij (fun (b : ℕ) _ ↦ (b : ZMod p)) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range] at hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hdvd_iff b).mp hb.2
    · intro b₁ hb₁ b₂ hb₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hb₁ hb₂
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hb₁.1,
        Nat.mod_eq_of_lt hb₂.1] at hv
      exact hv
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨ZMod.val_lt x, ?_⟩
      rw [hdvd_iff, ZMod.natCast_zmod_val]
      exact hx
  have hbij2 :
      ((Finset.univ : Finset (ZMod p)).filter
        (fun x : ZMod p ↦
          (2 * x + (r : ZMod p)) ^ 2 = ((r ^ 2 - 4 * n : ℤ) : ZMod p))).card =
        ((Finset.univ : Finset (ZMod p)).filter
          (fun y : ZMod p ↦ y ^ 2 = ((r ^ 2 - 4 * n : ℤ) : ZMod p))).card := by
    refine Finset.card_bij (fun (x : ZMod p) _ ↦ 2 * x + (r : ZMod p)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ heq
      have hsub : (2 : ZMod p) * (x₁ - x₂) = 0 := by
        calc (2 : ZMod p) * (x₁ - x₂)
            = (2 * x₁ + (r : ZMod p)) - (2 * x₂ + (r : ZMod p)) := by ring
          _ = 0 := sub_eq_zero.mpr heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left h2)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨(2 : ZMod p)⁻¹ * (y - (r : ZMod p)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul, sub_add_cancel]
        exact hy
      · rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul, sub_add_cancel]
  rw [hbij1, hbij2, card_sq_eq_in_zmod hp2 (r ^ 2 - 4 * n)]

private lemma maass_affine_summand {k p : ℕ} (hp : p.Prime) (C : ℤ → A) (n r : ℤ) {b : ℕ}
    (hb : (p : ℤ) ∣ n + (b : ℤ) * r + (b : ℤ) ^ 2) :
    skHeckeMaassCoeff k C ((n + (b : ℤ) * r + (b : ℤ) ^ 2) / (p : ℤ)) (r + 2 * (b : ℤ)) p =
      C (4 * n - r ^ 2) +
        if (p : ℤ) ∣ (n + (b : ℤ) * r + (b : ℤ) ^ 2) / (p : ℤ) ∧
            (p : ℤ) ∣ r + 2 * (b : ℤ)
          then (p : A) ^ (k - 1) * C ((4 * n - r ^ 2) / (p : ℤ) ^ 2)
          else 0 := by
  set nb : ℤ := (n + (b : ℤ) * r + (b : ℤ) ^ 2) / (p : ℤ)
  have hp_mul : (p : ℤ) * nb = n + (b : ℤ) * r + (b : ℤ) ^ 2 := Int.mul_ediv_cancel' hb
  have hdisc : 4 * nb * (p : ℤ) - (r + 2 * (b : ℤ)) ^ 2 = 4 * n - r ^ 2 := by
    calc 4 * nb * (p : ℤ) - (r + 2 * (b : ℤ)) ^ 2
        = 4 * ((p : ℤ) * nb) - (r + 2 * (b : ℤ)) ^ 2 := by ring
      _ = 4 * (n + (b : ℤ) * r + (b : ℤ) ^ 2) - (r + 2 * (b : ℤ)) ^ 2 := by rw [hp_mul]
      _ = 4 * n - r ^ 2 := by ring
  rw [skHeckeMaassCoeff, gcd_int_gcd_prime_eq _ _ hp]
  split_ifs with hcond
  · rw [hp.sum_divisors, hdisc]
    simp only [Nat.cast_one, one_pow, one_mul, Int.ediv_one]
    ring
  · simp [hdisc]

private lemma odd_prime_sq_ramified_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n r : ℤ) (b : ℕ) :
    ((p : ℤ) ∣ n + (b : ℤ) * r + (b : ℤ) ^ 2 ∧
      (p : ℤ) ∣ (n + (b : ℤ) * r + (b : ℤ) ^ 2) / (p : ℤ) ∧
      (p : ℤ) ∣ r + 2 * (b : ℤ)) ↔
      ((p : ℤ) ^ 2 ∣ 4 * n - r ^ 2 ∧ (p : ℤ) ∣ r + 2 * (b : ℤ)) := by
  set F : ℤ := n + (b : ℤ) * r + (b : ℤ) ^ 2
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hident : 4 * F - (r + 2 * (b : ℤ)) ^ 2 = 4 * n - r ^ 2 := by
    simp only [F]
    ring
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h3⟩
    rcases h2 with ⟨q, hq⟩
    have hF : F = (p : ℤ) ^ 2 * q := by
      calc F = (p : ℤ) * (F / (p : ℤ)) := (Int.mul_ediv_cancel' h1).symm
        _ = (p : ℤ) * ((p : ℤ) * q) := by rw [hq]
        _ = (p : ℤ) ^ 2 * q := by ring
    have hsq1 : (p : ℤ) ^ 2 ∣ 4 * F := by
      refine ⟨4 * q, ?_⟩
      rw [hF]
      ring
    have hsq2 : (p : ℤ) ^ 2 ∣ (r + 2 * (b : ℤ)) ^ 2 := pow_dvd_pow_of_dvd h3 2
    rw [← hident]
    exact dvd_sub hsq1 hsq2
  · rintro ⟨hD, hr⟩
    have h4F : (p : ℤ) ^ 2 ∣ 4 * F := by
      have hsum : 4 * F = (4 * n - r ^ 2) + (r + 2 * (b : ℤ)) ^ 2 := by
        rw [← hident]
        ring
      rw [hsum]
      exact dvd_add hD (pow_dvd_pow_of_dvd hr 2)
    have hcop_p2 : Nat.Coprime p 2 := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with rfl | rfl
      · exact Nat.not_prime_one hp
      · exact hp2 rfl
    have hcop_nat : Nat.Coprime (p ^ 2) 4 := by
      change Nat.Coprime (p ^ 2) (2 ^ 2)
      exact (hcop_p2.pow_left 2).pow_right 2
    have hiscop : IsCoprime ((p : ℤ) ^ 2) (4 : ℤ) := by
      simpa using hcop_nat.isCoprime
    have hF_sq : (p : ℤ) ^ 2 ∣ F := hiscop.dvd_of_dvd_mul_left h4F
    rcases hF_sq with ⟨q, hq⟩
    have h1 : (p : ℤ) ∣ F := by
      refine ⟨(p : ℤ) * q, ?_⟩
      rw [hq]
      ring
    have h2 : (p : ℤ) ∣ F / (p : ℤ) := by
      have heq : F = (p : ℤ) * ((p : ℤ) * q) := by
        rw [hq]
        ring
      rw [heq, Int.mul_ediv_cancel_left _ hp_ne]
      exact dvd_mul_right (p : ℤ) q
    exact ⟨h1, h2, hr⟩

private lemma card_linear_congr_eq_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (r : ℤ) :
    ((Finset.range p).filter (fun b : ℕ ↦ (p : ℤ) ∣ r + 2 * (b : ℤ))).card = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  set x₀ : ZMod p := -((2 : ZMod p)⁻¹ * (r : ZMod p))
  have hset :
      (Finset.range p).filter (fun b : ℕ ↦ (p : ℤ) ∣ r + 2 * (b : ℤ)) = {x₀.val} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hb_lt, hdvd⟩
      have hz : ((r + 2 * (b : ℤ) : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (r + 2 * (b : ℤ)) p).mpr hdvd
      push_cast at hz
      have hbx : (2 : ZMod p) * ((b : ZMod p) - x₀) = 0 := by
        simp only [x₀]
        calc (2 : ZMod p) * ((b : ZMod p) - -((2 : ZMod p)⁻¹ * (r : ZMod p)))
            = 2 * (b : ZMod p) + ((2 : ZMod p) * (2 : ZMod p)⁻¹) * (r : ZMod p) := by ring
          _ = (r : ZMod p) + 2 * (b : ZMod p) := by
              rw [mul_inv_cancel₀ h2, one_mul, add_comm]
          _ = 0 := hz
      have heq : (b : ZMod p) = x₀ :=
        sub_eq_zero.mp ((mul_eq_zero.mp hbx).resolve_left h2)
      have hv := congrArg ZMod.val heq
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hb_lt] at hv
    · rintro rfl
      refine ⟨ZMod.val_lt x₀, ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val]
      simp only [x₀]
      calc (r : ZMod p) + 2 * -((2 : ZMod p)⁻¹ * (r : ZMod p))
          = (r : ZMod p) - ((2 : ZMod p) * (2 : ZMod p)⁻¹) * (r : ZMod p) := by ring
        _ = 0 := by rw [mul_inv_cancel₀ h2, one_mul, sub_self]
  rw [hset, Finset.card_singleton]

/-- **Andrianov–Zagier Hecke descent identity**: for weight $k \ge 2$, every odd prime $p$, every
discriminant sequence $C : \mathbb{Z} \to A$, and all $n, r \in \mathbb{Z}$ ($D = 4 n - r^2$), the
index-$1$ genus-$2$ Siegel Hecke action decomposes into the Kohnen–Zagier index-$1$ Hecke
combination plus $(p^{k-1} + p^{k-2}) C(D)$ (`\label{thm:asf-hecke-descent}`). -/
theorem skHeckeSiegelAtOne_eq_hecke_add_sk {k : ℕ} (hk : 2 ≤ k) (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (C : ℤ → A) (n r : ℤ) :
    skHeckeSiegelAtOne k p C n r =
      (C ((p : ℤ) ^ 2 * (4 * n - r ^ 2)) +
        (legendreSym p (r ^ 2 - 4 * n) : A) * (p : A) ^ (k - 2) * C (4 * n - r ^ 2) +
        (if (p : ℤ) ^ 2 ∣ 4 * n - r ^ 2
          then (p : A) ^ (2 * k - 3) * C ((4 * n - r ^ 2) / (p : ℤ) ^ 2)
          else 0)) +
      ((p : A) ^ (k - 1) + (p : A) ^ (k - 2)) * C (4 * n - r ^ 2) := by
  have hp : p.Prime := Fact.out
  set D : ℤ := 4 * n - r ^ 2
  set S := (Finset.range p).filter (fun b : ℕ ↦ (p : ℤ) ∣ n + (b : ℤ) * r + (b : ℤ) ^ 2)
  have hsum_split :
      ∑ b ∈ S, skHeckeMaassCoeff k C ((n + (b : ℤ) * r + (b : ℤ) ^ 2) / (p : ℤ))
          (r + 2 * (b : ℤ)) p =
        (S.card : A) * C D +
          ∑ b ∈ S,
            (if (p : ℤ) ∣ (n + (b : ℤ) * r + (b : ℤ) ^ 2) / (p : ℤ) ∧
                (p : ℤ) ∣ r + 2 * (b : ℤ)
              then (p : A) ^ (k - 1) * C (D / (p : ℤ) ^ 2)
              else 0) := by
    have hcongr :
        ∑ b ∈ S, skHeckeMaassCoeff k C ((n + (b : ℤ) * r + (b : ℤ) ^ 2) / (p : ℤ))
            (r + 2 * (b : ℤ)) p =
          ∑ b ∈ S,
            (C D +
              if (p : ℤ) ∣ (n + (b : ℤ) * r + (b : ℤ) ^ 2) / (p : ℤ) ∧
                  (p : ℤ) ∣ r + 2 * (b : ℤ)
                then (p : A) ^ (k - 1) * C (D / (p : ℤ) ^ 2)
                else 0) := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      simp only [S, Finset.mem_filter] at hb
      exact maass_affine_summand hp C n r hb.2
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcard : (S.card : A) = 1 + (legendreSym p (r ^ 2 - 4 * n) : A) := by
    have hcard_z : (S.card : ℤ) = 1 + legendreSym p (r ^ 2 - 4 * n) :=
      skHeckeRootCount_eq_one_add_legendreSym p hp2 n r
    have hcast := congrArg (Int.cast : ℤ → A) hcard_z
    simpa using hcast
  have hram :
      (p : A) ^ (k - 2) *
        ∑ b ∈ S,
          (if (p : ℤ) ∣ (n + (b : ℤ) * r + (b : ℤ) ^ 2) / (p : ℤ) ∧
              (p : ℤ) ∣ r + 2 * (b : ℤ)
            then (p : A) ^ (k - 1) * C (D / (p : ℤ) ^ 2)
            else 0) =
        if (p : ℤ) ^ 2 ∣ D
          then (p : A) ^ (2 * k - 3) * C (D / (p : ℤ) ^ 2)
          else 0 := by
    rw [← Finset.sum_filter]
    have hfilter_eq :
        S.filter (fun b : ℕ ↦
          (p : ℤ) ∣ (n + (b : ℤ) * r + (b : ℤ) ^ 2) / (p : ℤ) ∧
            (p : ℤ) ∣ r + 2 * (b : ℤ)) =
          (Finset.range p).filter
            (fun b : ℕ ↦ (p : ℤ) ^ 2 ∣ D ∧ (p : ℤ) ∣ r + 2 * (b : ℤ)) := by
      ext b
      simp only [S, Finset.mem_filter]
      exact ⟨fun ⟨⟨hbr, h1⟩, h2, h3⟩ ↦
          ⟨hbr, (odd_prime_sq_ramified_iff hp hp2 n r b).mp ⟨h1, h2, h3⟩⟩,
        fun ⟨hbr, hD, hr⟩ ↦
          let ⟨h1, h2, h3⟩ := (odd_prime_sq_ramified_iff hp hp2 n r b).mpr ⟨hD, hr⟩
          ⟨⟨hbr, h1⟩, h2, h3⟩⟩
    rw [hfilter_eq, Finset.sum_const, nsmul_eq_mul]
    split_ifs with hD
    · have hsimp_filt :
          (Finset.range p).filter
            (fun b : ℕ ↦ (p : ℤ) ^ 2 ∣ D ∧ (p : ℤ) ∣ r + 2 * (b : ℤ)) =
            (Finset.range p).filter (fun b : ℕ ↦ (p : ℤ) ∣ r + 2 * (b : ℤ)) := by
        ext b
        simp [hD]
      rw [hsimp_filt, card_linear_congr_eq_one p hp2 r, Nat.cast_one, one_mul]
      have hexp : (p : A) ^ (k - 2) * (p : A) ^ (k - 1) = (p : A) ^ (2 * k - 3) := by
        rw [← pow_add]
        congr 1
        omega
      calc (p : A) ^ (k - 2) * ((p : A) ^ (k - 1) * C (D / (p : ℤ) ^ 2))
          = ((p : A) ^ (k - 2) * (p : A) ^ (k - 1)) * C (D / (p : ℤ) ^ 2) := by ring
        _ = (p : A) ^ (2 * k - 3) * C (D / (p : ℤ) ^ 2) := by rw [hexp]
    · have hempty :
          (Finset.range p).filter
            (fun b : ℕ ↦ (p : ℤ) ^ 2 ∣ D ∧ (p : ℤ) ∣ r + 2 * (b : ℤ)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro b hb
        simp only [Finset.mem_filter] at hb
        exact hD hb.2.1
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero]
  rw [skHeckeSiegelAtOne, skHeckeMaassCoeff_prime_scale k hp C n r]
  change C ((p : ℤ) ^ 2 * D) + (p : A) ^ (k - 1) * C D +
      (p : A) ^ (k - 2) *
        ∑ b ∈ S, skHeckeMaassCoeff k C ((n + (b : ℤ) * r + (b : ℤ) ^ 2) / (p : ℤ))
          (r + 2 * (b : ℤ)) p = _
  rw [hsum_split, mul_add, hram, hcard]
  ring

/-- Unramified-square specialization of `skHeckeSiegelAtOne_eq_hecke_add_sk`: when
$p^2 \nmid (4 n - r^2)$ (in particular whenever $p \nmid (4 n - r^2)$), the $p^{2k-3} C(D/p^2)$
term vanishes (`\label{thm:asf-hecke-descent}`). -/
theorem skHeckeSiegelAtOne_of_not_sq_dvd {k : ℕ} (hk : 2 ≤ k) (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (C : ℤ → A) {n r : ℤ} (hndvd : ¬ ((p : ℤ) ^ 2 ∣ 4 * n - r ^ 2)) :
    skHeckeSiegelAtOne k p C n r =
      (C ((p : ℤ) ^ 2 * (4 * n - r ^ 2)) +
        (legendreSym p (r ^ 2 - 4 * n) : A) * (p : A) ^ (k - 2) * C (4 * n - r ^ 2)) +
      ((p : A) ^ (k - 1) + (p : A) ^ (k - 2)) * C (4 * n - r ^ 2) := by
  rw [skHeckeSiegelAtOne_eq_hecke_add_sk hk p hp2 C n r, ite_eq_right hndvd, add_zero]

/-- **Eigenform Hecke descent to `skHeckeT`**: whenever $C$ satisfies the Kohnen–Zagier index-$1$
Hecke eigenrelation at discriminant $D = 4 n - r^2$ with eigenvalue $a_p$, the Maass lift satisfies
$(T_S(p) A_{k, C})(n, r, 1) = T_{\mathrm{SK}}(k, p, a_p)\,A_{k, C}(n, r, 1)$
(`\label{thm:asf-hecke-descent}`). -/
theorem skHeckeSiegelAtOne_of_eigen {k : ℕ} (hk : 2 ≤ k) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (C : ℤ → A) (ap : A) {n r : ℤ}
    (heigen :
      C ((p : ℤ) ^ 2 * (4 * n - r ^ 2)) +
        (legendreSym p (r ^ 2 - 4 * n) : A) * (p : A) ^ (k - 2) * C (4 * n - r ^ 2) +
        (if (p : ℤ) ^ 2 ∣ 4 * n - r ^ 2
          then (p : A) ^ (2 * k - 3) * C ((4 * n - r ^ 2) / (p : ℤ) ^ 2)
          else 0) =
      ap * C (4 * n - r ^ 2)) :
    skHeckeSiegelAtOne k p C n r = skHeckeT k (p : A) ap * skHeckeMaassCoeff k C n r 1 := by
  rw [skHeckeSiegelAtOne_eq_hecke_add_sk hk p hp2 C n r, heigen, skHeckeMaassCoeff_one, skHeckeT]
  ring

/-- Concrete witness for `skHeckeMaassCoeff` at the dyadic prime $p = 2$ on the Eichler–Zagier
$\phi_{10, 1}$ coefficients $C(3) = 1, C(12) = -272$: $A_{10, C}(2, 2, 2) = -272 + 512 = 240$
(`\label{thm:asf-hecke-descent}`). -/
theorem skHeckeMaassCoeff_chi10_two {C : ℤ → ℤ} (h3 : C 3 = 1) (h12 : C 12 = -272) :
    skHeckeMaassCoeff 10 C 2 2 2 = 240 := by
  have hs := skHeckeMaassCoeff_prime_scale 10 Nat.prime_two C 1 1
  norm_num [h3, h12] at hs
  exact hs

/-- Dyadic Hecke descent witness at $p = 2, k = 10$ for Igusa's $\chi_{10}$: on any sequence
$C : \mathbb{Z} \to \mathbb{Z}$ taking the Eichler–Zagier $\phi_{10, 1}$ values
$C(3) = 1, C(4) = -2, C(12) = -272, C(16) = 1056$, one has $(T_S(2) A_{10, C})(1, 1, 1) =
240\,A_{10, C}(1, 1, 1)$ and $(T_S(2) A_{10, C})(1, 0, 1) = 240\,A_{10, C}(1, 0, 1)$
(`\label{thm:asf-hecke-descent}`). -/
theorem skHeckeSiegelAtOne_chi10_two_witness {C : ℤ → ℤ}
    (h3 : C 3 = 1) (h4 : C 4 = -2) (h12 : C 12 = -272) (h16 : C 16 = 1056) :
    skHeckeSiegelAtOne 10 2 C 1 1 = 240 * skHeckeMaassCoeff 10 C 1 1 1 ∧
      skHeckeSiegelAtOne 10 2 C 1 0 = 240 * skHeckeMaassCoeff 10 C 1 0 1 := by
  constructor
  · have hfilt1 :
        (Finset.range 2).filter (fun b : ℕ ↦ (2 : ℤ) ∣ 1 + (b : ℤ) * 1 + (b : ℤ) ^ 2) = ∅ := by
      decide
    rw [skHeckeSiegelAtOne]
    simp only [Nat.cast_ofNat]
    rw [hfilt1, Finset.sum_empty, mul_zero, add_zero]
    simp only [mul_one, skHeckeMaassCoeff_chi10_two h3 h12, skHeckeMaassCoeff_one]
    norm_num [h3]
  · have hfilt0 :
        (Finset.range 2).filter (fun b : ℕ ↦ (2 : ℤ) ∣ 1 + (b : ℤ) * 0 + (b : ℤ) ^ 2) = {1} := by
      decide
    have hscale0 : skHeckeMaassCoeff 10 C 2 0 2 = 32 := by
      have hs := skHeckeMaassCoeff_prime_scale 10 Nat.prime_two C 1 0
      norm_num [h4, h16] at hs
      exact hs
    have haff0 : skHeckeMaassCoeff 10 C 1 2 2 = -2 := by
      have hg : Nat.gcd (Int.gcd 1 2) 2 = 1 := by decide
      simp only [skHeckeMaassCoeff, hg, Nat.divisors_one, Finset.sum_singleton]
      norm_num [h4]
    rw [skHeckeSiegelAtOne]
    simp only [Nat.cast_ofNat]
    rw [hfilt0, Finset.sum_singleton]
    simp only [mul_one, mul_zero, skHeckeMaassCoeff_one]
    norm_num [hscale0, haff0, h4]

end HeckeDescent

/-! ### 3. Spinor Dirichlet Arithmetic Function and Prime-Power Generating Series -/

section SpinorGeneratingSeries

/-- The shifted zeta arithmetic function $\zeta_{[m]} : \mathbb{N} \to \mathbb{C}$ sending
$0 \mapsto 0$ and $n \ge 1 \mapsto n^m$ (`\label{def:asf-spinor-dirichlet-arith}`). -/
def zetaShiftArith (m : ℕ) : ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else (n : ℂ) ^ m
  map_zero' := rfl

/-- On positive integers $n \neq 0$, `zetaShiftArith m n` evaluates to `(n : ℂ) ^ m`
(`\label{def:asf-spinor-dirichlet-arith}`). -/
@[simp]
theorem zetaShiftArith_apply_of_ne_zero (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    zetaShiftArith m n = (n : ℂ) ^ m :=
  ite_eq_right hn

/-- At $n = 1$, `zetaShiftArith m 1` equals $1$ (`\label{def:asf-spinor-dirichlet-arith}`). -/
theorem zetaShiftArith_one (m : ℕ) : zetaShiftArith m 1 = 1 := by
  simp

/-- At shift $m = 0$, `zetaShiftArith 0` coincides with `ArithmeticFunction.zeta` coerced to `ℂ`
(`\label{prop:asf-local-generating-series}`). -/
theorem zetaShiftArith_zero_eq_zeta :
    zetaShiftArith 0 = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

/-- The Saito–Kurokawa spinor Dirichlet arithmetic function
$\mathcal{Z}_{k, f} = \zeta_{[k-1]} * \zeta_{[k-2]} * f$ defined by Dirichlet convolution
(`\label{def:asf-spinor-dirichlet-arith}`). -/
def spinorDirichletArith (k : ℕ) (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  zetaShiftArith (k - 1) * zetaShiftArith (k - 2) * f

/-- For every $m \in \mathbb{N}$, `zetaShiftArith m` is a multiplicative arithmetic function
(`\label{prop:asf-local-generating-series}`). -/
theorem isMultiplicative_zetaShiftArith (m : ℕ) :
    (zetaShiftArith m).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨zetaShiftArith_one m, ?_⟩
  intro a b ha hb _
  rw [zetaShiftArith_apply_of_ne_zero m (mul_ne_zero ha hb),
    zetaShiftArith_apply_of_ne_zero m ha, zetaShiftArith_apply_of_ne_zero m hb,
    Nat.cast_mul, mul_pow]

/-- Whenever `f` is multiplicative, `spinorDirichletArith k f` is multiplicative
(`\label{prop:asf-local-generating-series}`). -/
theorem isMultiplicative_spinorDirichletArith (k : ℕ) {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative) :
    (spinorDirichletArith k f).IsMultiplicative :=
  ((isMultiplicative_zetaShiftArith (k - 1)).mul (isMultiplicative_zetaShiftArith (k - 2))).mul hf

private lemma powerSeries_mk_mul_prime_pow {p : ℕ} (hp : p.Prime)
    (g h : ArithmeticFunction ℂ) :
    PowerSeries.mk (fun e ↦ (g * h) (p ^ e)) =
      PowerSeries.mk (fun e ↦ g (p ^ e)) * PowerSeries.mk (fun e ↦ h (p ^ e)) := by
  ext e
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (PowerSeries.mk fun e ↦ g (p ^ e)) *
        PowerSeries.coeff j (PowerSeries.mk fun e ↦ h (p ^ e))) e,
    ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ g a * h b),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, Nat.pow_div hle hp.pos]

/-- Formal prime-power generating series identity for `zetaShiftArith m` in `PowerSeries ℂ`:
$(\sum_{e \ge 0} \zeta_{[m]}(p^e) X^e)(1 - p^m X) = 1$
(`\label{prop:asf-local-generating-series}`). -/
theorem powerSeries_zetaShiftArith_mul_eq_one (m : ℕ) {p : ℕ} (hp : p.Prime) :
    PowerSeries.mk (fun e ↦ zetaShiftArith m (p ^ e)) *
      (1 - PowerSeries.C ((p : ℂ) ^ m) * PowerSeries.X) = 1 := by
  ext e
  have hval : ∀ d : ℕ, zetaShiftArith m (p ^ d) = ((p : ℂ) ^ m) ^ d := by
    intro d
    rw [zetaShiftArith_apply_of_ne_zero m (pow_ne_zero d hp.ne_zero), Nat.cast_pow,
      ← pow_mul, mul_comm, pow_mul]
  rw [mul_sub, mul_one]
  rcases e with _ | e
  · simp
  · have hshift :
        PowerSeries.coeff (e + 1)
          (PowerSeries.mk (fun d ↦ zetaShiftArith m (p ^ d)) *
            (PowerSeries.C ((p : ℂ) ^ m) * PowerSeries.X)) =
          (p : ℂ) ^ m * zetaShiftArith m (p ^ e) := by
      rw [← mul_assoc, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C,
        PowerSeries.coeff_mk, mul_comm]
    rw [map_sub, PowerSeries.coeff_mk, hshift, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero e), hval (e + 1), hval e, pow_succ']
    ring

private lemma powerSeries_hecke_recurrence_mul_eq_one {k p : ℕ} (f : ArithmeticFunction ℂ)
    (hf1 : f 1 = 1)
    (hrec : ∀ e : ℕ,
      f (p ^ (e + 2)) = f p * f (p ^ (e + 1)) - (p : ℂ) ^ (2 * k - 3) * f (p ^ e)) :
    PowerSeries.mk (fun e ↦ f (p ^ e)) *
      (1 - PowerSeries.C (f p) * PowerSeries.X +
        PowerSeries.C ((p : ℂ) ^ (2 * k - 3)) * PowerSeries.X ^ 2) = 1 := by
  set G : PowerSeries ℂ := PowerSeries.mk (fun e ↦ f (p ^ e))
  have hexp :
      G * (1 - PowerSeries.C (f p) * PowerSeries.X +
          PowerSeries.C ((p : ℂ) ^ (2 * k - 3)) * PowerSeries.X ^ 2) =
        G - G * PowerSeries.C (f p) * PowerSeries.X +
          G * PowerSeries.C ((p : ℂ) ^ (2 * k - 3)) * PowerSeries.X ^ 2 := by
    ring
  rw [hexp]
  ext e
  rcases e with _ | _ | e
  · simp [G, hf1]
  · have hc2 :
        PowerSeries.coeff 1
          (G * PowerSeries.C ((p : ℂ) ^ (2 * k - 3)) * PowerSeries.X ^ 2) = 0 := by
      rw [PowerSeries.coeff_mul_X_pow']
      simp
    rw [map_add, map_sub, hc2, add_zero, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_mul_C, PowerSeries.coeff_one, ite_eq_right (by omega)]
    simp only [G, PowerSeries.coeff_mk, zero_add, pow_zero, pow_one, hf1]
    ring
  · have hc2 :
        PowerSeries.coeff (e + 2)
          (G * PowerSeries.C ((p : ℂ) ^ (2 * k - 3)) * PowerSeries.X ^ 2) =
          f (p ^ e) * (p : ℂ) ^ (2 * k - 3) := by
      rw [PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk]
    rw [map_add, map_sub, hc2, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C,
      PowerSeries.coeff_one, ite_eq_right (by omega)]
    simp only [G, PowerSeries.coeff_mk]
    rw [hrec e]
    ring

/-- **Local prime-power generating series identity**: for any prime $p$ and any arithmetic function
`f` with `f 1 = 1` satisfying the weight-$(2k - 2)$ Hecke prime-power recurrence, the formal power
series $\sum_{e \ge 0} \mathcal{Z}_{k, f}(p^e) X^e \in \mathbb{C}⟦X⟧$ is the multiplicative inverse
of $(1 - p^{k-1} X)(1 - p^{k-2} X)(1 - f(p) X + p^{2k-3} X^2)$
(`\label{prop:asf-local-generating-series}`). -/
theorem powerSeries_spinorDirichletArith_mul_eq_one (k : ℕ) {p : ℕ} (hp : p.Prime)
    (f : ArithmeticFunction ℂ) (hf1 : f 1 = 1)
    (hrec : ∀ e : ℕ,
      f (p ^ (e + 2)) = f p * f (p ^ (e + 1)) - (p : ℂ) ^ (2 * k - 3) * f (p ^ e)) :
    PowerSeries.mk (fun e ↦ spinorDirichletArith k f (p ^ e)) *
      ((1 - PowerSeries.C ((p : ℂ) ^ (k - 1)) * PowerSeries.X) *
        (1 - PowerSeries.C ((p : ℂ) ^ (k - 2)) * PowerSeries.X) *
        (1 - PowerSeries.C (f p) * PowerSeries.X +
          PowerSeries.C ((p : ℂ) ^ (2 * k - 3)) * PowerSeries.X ^ 2)) = 1 := by
  rw [spinorDirichletArith, powerSeries_mk_mul_prime_pow hp, powerSeries_mk_mul_prime_pow hp]
  set G₁ := PowerSeries.mk (fun e ↦ zetaShiftArith (k - 1) (p ^ e))
  set G₂ := PowerSeries.mk (fun e ↦ zetaShiftArith (k - 2) (p ^ e))
  set G₃ := PowerSeries.mk (fun e ↦ f (p ^ e))
  set P₁ : PowerSeries ℂ := 1 - PowerSeries.C ((p : ℂ) ^ (k - 1)) * PowerSeries.X
  set P₂ : PowerSeries ℂ := 1 - PowerSeries.C ((p : ℂ) ^ (k - 2)) * PowerSeries.X
  set P₃ : PowerSeries ℂ :=
    1 - PowerSeries.C (f p) * PowerSeries.X +
      PowerSeries.C ((p : ℂ) ^ (2 * k - 3)) * PowerSeries.X ^ 2
  calc G₁ * G₂ * G₃ * (P₁ * P₂ * P₃)
      = (G₁ * P₁) * (G₂ * P₂) * (G₃ * P₃) := by ring
    _ = 1 * 1 * 1 := by
        rw [powerSeries_zetaShiftArith_mul_eq_one (k - 1) hp,
          powerSeries_zetaShiftArith_mul_eq_one (k - 2) hp,
          powerSeries_hecke_recurrence_mul_eq_one f hf1 hrec]
    _ = 1 := by ring

/-- When $k \ge 3$, the formal prime-power generating series of `spinorDirichletArith k f`
multiplied by `spinorEulerFactor k (p : ℂ) (f p)` (coerced to `PowerSeries ℂ`) equals `1`
(`\label{prop:asf-local-generating-series}`). -/
theorem powerSeries_spinorDirichletArith_mul_spinorEulerFactor_eq_one {k : ℕ} (hk : 3 ≤ k)
    {p : ℕ} (hp : p.Prime) (f : ArithmeticFunction ℂ) (hf1 : f 1 = 1)
    (hrec : ∀ e : ℕ,
      f (p ^ (e + 2)) = f p * f (p ^ (e + 1)) - (p : ℂ) ^ (2 * k - 3) * f (p ^ e)) :
    PowerSeries.mk (fun e ↦ spinorDirichletArith k f (p ^ e)) *
      (spinorEulerFactor k (p : ℂ) (f p) : PowerSeries ℂ) = 1 := by
  rw [spinorEulerFactor_eq_mul hk]
  push_cast
  exact powerSeries_spinorDirichletArith_mul_eq_one k hp f hf1 hrec

end SpinorGeneratingSeries

/-! ### 4. Global Analytic Spinor `LSeries` Factorization -/

section GlobalSpinorLSeries

private lemma term_zetaShiftArith (m : ℕ) (s : ℂ) (n : ℕ) :
    LSeries.term (fun n ↦ zetaShiftArith m n) s n =
      LSeries.term (fun n ↦ (ArithmeticFunction.zeta n : ℂ)) (s - (m : ℂ)) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [LSeries.term_of_ne_zero hn, zetaShiftArith_apply_of_ne_zero m hn,
      ArithmeticFunction.zeta_apply, hn, ↓reduceIte, Nat.cast_one]
    rw [Complex.cpow_sub s (m : ℂ) hn0, Complex.cpow_natCast (n : ℂ) m, one_div_div]

/-- The complex `LSeries` of `zetaShiftArith m` converges absolutely at `s` if and only if
`m + 1 < s.re` (`\label{thm:asf-global-spinor-lseries}`). -/
theorem LSeriesSummable_zetaShiftArith_iff (m : ℕ) (s : ℂ) :
    LSeriesSummable (fun n ↦ zetaShiftArith m n) s ↔ (m : ℝ) + 1 < s.re := by
  have hcongr :
      LSeriesSummable (fun n ↦ zetaShiftArith m n) s ↔
        LSeriesSummable (fun n ↦ (ArithmeticFunction.zeta n : ℂ)) (s - (m : ℂ)) :=
    summable_congr (term_zetaShiftArith m s)
  rw [hcongr, ArithmeticFunction.LSeriesSummable_zeta_iff, Complex.sub_re, Complex.natCast_re]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- On `m + 1 < s.re`, `LSeries (fun n ↦ zetaShiftArith m n) s = riemannZeta (s - m)`
(`\label{thm:asf-global-spinor-lseries}`). -/
theorem LSeries_zetaShiftArith (m : ℕ) {s : ℂ} (hs : (m : ℝ) + 1 < s.re) :
    LSeries (fun n ↦ zetaShiftArith m n) s = riemannZeta (s - (m : ℂ)) := by
  have hs' : 1 < (s - (m : ℂ)).re := by
    rw [Complex.sub_re, Complex.natCast_re]
    linarith
  have htsum :
      LSeries (fun n ↦ zetaShiftArith m n) s =
        LSeries (fun n ↦ (ArithmeticFunction.zeta n : ℂ)) (s - (m : ℂ)) :=
    tsum_congr (term_zetaShiftArith m s)
  rw [htsum, ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs']

/-- For `1 ≤ k` and `(k : ℝ) < s.re`, the shifted zeta factor `zetaShiftArith (k - 1)` has an
absolutely convergent `LSeries` at `s` (`\label{thm:asf-global-spinor-lseries}`). -/
theorem LSeriesSummable_zetaShiftArith_sub_one {k : ℕ} (hk : 1 ≤ k) {s : ℂ}
    (hs : (k : ℝ) < s.re) :
    LSeriesSummable (fun n ↦ zetaShiftArith (k - 1) n) s := by
  rw [LSeriesSummable_zetaShiftArith_iff, Nat.cast_sub hk]
  push_cast
  linarith

/-- For `1 ≤ k` and `(k : ℝ) < s.re`, `LSeries (zetaShiftArith (k - 1)) s = ζ(s - k + 1)`
(`\label{thm:asf-global-spinor-lseries}`). -/
theorem LSeries_zetaShiftArith_sub_one {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : (k : ℝ) < s.re) :
    LSeries (fun n ↦ zetaShiftArith (k - 1) n) s = riemannZeta (s - (k : ℂ) + 1) := by
  have hs1 : (((k - 1 : ℕ) : ℝ) + 1) < s.re := by
    rw [Nat.cast_sub hk]
    push_cast
    linarith
  rw [LSeries_zetaShiftArith (k - 1) hs1, Nat.cast_sub hk]
  push_cast
  congr 1
  ring

/-- For `2 ≤ k` and `(k : ℝ) < s.re`, the shifted zeta factor `zetaShiftArith (k - 2)` has an
absolutely convergent `LSeries` at `s` (`\label{thm:asf-global-spinor-lseries}`). -/
theorem LSeriesSummable_zetaShiftArith_sub_two {k : ℕ} (hk : 2 ≤ k) {s : ℂ}
    (hs : (k : ℝ) < s.re) :
    LSeriesSummable (fun n ↦ zetaShiftArith (k - 2) n) s := by
  rw [LSeriesSummable_zetaShiftArith_iff, Nat.cast_sub hk]
  push_cast
  linarith

/-- For `2 ≤ k` and `(k : ℝ) < s.re`, `LSeries (zetaShiftArith (k - 2)) s = ζ(s - k + 2)`
(`\label{thm:asf-global-spinor-lseries}`). -/
theorem LSeries_zetaShiftArith_sub_two {k : ℕ} (hk : 2 ≤ k) {s : ℂ} (hs : (k : ℝ) < s.re) :
    LSeries (fun n ↦ zetaShiftArith (k - 2) n) s = riemannZeta (s - (k : ℂ) + 2) := by
  have hs2 : (((k - 2 : ℕ) : ℝ) + 1) < s.re := by
    rw [Nat.cast_sub hk]
    push_cast
    linarith
  rw [LSeries_zetaShiftArith (k - 2) hs2, Nat.cast_sub hk]
  push_cast
  congr 1
  ring

/-- For `2 ≤ k`, `(k : ℝ) < s.re`, and `LSeriesSummable (fun n ↦ f n) s`, the Saito–Kurokawa spinor
Dirichlet series `spinorDirichletArith k f` converges absolutely at `s`
(`\label{thm:asf-global-spinor-lseries}`). -/
theorem LSeriesSummable_spinorDirichletArith {k : ℕ} (hk : 2 ≤ k) (f : ArithmeticFunction ℂ)
    {s : ℂ} (hs : (k : ℝ) < s.re) (hf : LSeriesSummable (fun n ↦ f n) s) :
    LSeriesSummable (fun n ↦ spinorDirichletArith k f n) s := by
  have hk1 : 1 ≤ k := by omega
  have h1 : LSeriesSummable (fun n ↦ zetaShiftArith (k - 1) n) s :=
    LSeriesSummable_zetaShiftArith_sub_one hk1 hs
  have h2 : LSeriesSummable (fun n ↦ zetaShiftArith (k - 2) n) s :=
    LSeriesSummable_zetaShiftArith_sub_two hk hs
  exact ArithmeticFunction.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_mul h1 h2) hf

/-- **Global Analytic Andrianov–Zagier Spinor $L$-Theorem**: for weight $k \ge 2$, $\mathrm{Re}(s)
> k$, and any arithmetic function $f$ whose $L$-series converges absolutely at $s$,
`LSeries (spinorDirichletArith k f) s = ζ(s - k + 1) * ζ(s - k + 2) * LSeries f s`
(`\label{thm:asf-global-spinor-lseries}`). -/
theorem LSeries_spinorDirichletArith {k : ℕ} (hk : 2 ≤ k) (f : ArithmeticFunction ℂ)
    {s : ℂ} (hs : (k : ℝ) < s.re) (hf : LSeriesSummable (fun n ↦ f n) s) :
    LSeries (fun n ↦ spinorDirichletArith k f n) s =
      riemannZeta (s - (k : ℂ) + 1) * riemannZeta (s - (k : ℂ) + 2) *
        LSeries (fun n ↦ f n) s := by
  have hk1 : 1 ≤ k := by omega
  have h1 : LSeriesSummable (fun n ↦ zetaShiftArith (k - 1) n) s :=
    LSeriesSummable_zetaShiftArith_sub_one hk1 hs
  have h2 : LSeriesSummable (fun n ↦ zetaShiftArith (k - 2) n) s :=
    LSeriesSummable_zetaShiftArith_sub_two hk hs
  have h12 : LSeriesSummable (fun n ↦ (zetaShiftArith (k - 1) * zetaShiftArith (k - 2)) n) s :=
    ArithmeticFunction.LSeriesSummable_mul h1 h2
  rw [spinorDirichletArith, ArithmeticFunction.LSeries_mul' h12 hf,
    ArithmeticFunction.LSeries_mul' h1 h2, LSeries_zetaShiftArith_sub_one hk1 hs,
    LSeries_zetaShiftArith_sub_two hk hs]

/-- **Zharkovskaya four-zeta witness for $E_k^{(2)}$**: for $k \ge 2$ and $\mathrm{Re}(s) > 2 k -
2$, the spinor $L$-series attached to $\sigma_{2k-3} = \zeta * \zeta_{[2k-3]}$ converges absolutely
and equals $\zeta(s - k + 1)\,\zeta(s - k + 2)\,(\zeta(s)\,\zeta(s - 2k + 3))$
(`\label{thm:asf-global-spinor-lseries}`). -/
theorem LSeries_spinorDirichletArith_siegelEisenstein {k : ℕ} (hk : 2 ≤ k) {s : ℂ}
    (hs : (2 : ℝ) * k - 2 < s.re) :
    LSeriesSummable
        (fun n ↦
          spinorDirichletArith k
            ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * zetaShiftArith (2 * k - 3)) n) s ∧
      LSeries
        (fun n ↦
          spinorDirichletArith k
            ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * zetaShiftArith (2 * k - 3)) n) s =
        riemannZeta (s - (k : ℂ) + 1) * riemannZeta (s - (k : ℂ) + 2) *
          (riemannZeta s * riemannZeta (s - 2 * (k : ℂ) + 3)) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs_gt_k : (k : ℝ) < s.re := by linarith
  have hs_gt_one : 1 < s.re := by linarith
  have h2k3_le : 3 ≤ 2 * k := by omega
  have hs_2k3 : (((2 * k - 3 : ℕ) : ℝ) + 1) < s.re := by
    rw [Nat.cast_sub h2k3_le]
    push_cast
    linarith
  have hzeta_sum :
      LSeriesSummable
        (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) n)) s := by
    simpa using ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs_gt_one
  have hshift_sum : LSeriesSummable (fun n ↦ zetaShiftArith (2 * k - 3) n) s :=
    (LSeriesSummable_zetaShiftArith_iff (2 * k - 3) s).mpr hs_2k3
  have hsig_sum :
      LSeriesSummable
        (fun n ↦
          (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
            zetaShiftArith (2 * k - 3)) n)) s :=
    ArithmeticFunction.LSeriesSummable_mul hzeta_sum hshift_sum
  refine ⟨LSeriesSummable_spinorDirichletArith hk _ hs_gt_k hsig_sum, ?_⟩
  rw [LSeries_spinorDirichletArith hk _ hs_gt_k hsig_sum,
    ArithmeticFunction.LSeries_mul' hzeta_sum hshift_sum]
  have hzeta_val :
      LSeries (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) n)) s =
        riemannZeta s := by
    simpa using ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs_gt_one
  have hshift_val :
      LSeries (fun n ↦ zetaShiftArith (2 * k - 3) n) s =
        riemannZeta (s - 2 * (k : ℂ) + 3) := by
    rw [LSeries_zetaShiftArith (2 * k - 3) hs_2k3, Nat.cast_sub h2k3_le]
    push_cast
    congr 1
    ring
  rw [hzeta_val, hshift_val]

end GlobalSpinorLSeries

end JacobiForm
