module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms

import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic $p$-adic Principal Units and Unconditional $\mathbb{Q}$-Linear Independence

This module constructs explicit quadratic $p$-adic principal units in $\mathbb{Z}_p^\times$ and
proves unconditional rank-$2$ $\mathbb{Q}$- and $\mathbb{Z}$-linearly independent exponent pairs
in $\mathbb{Z}_p$ and $\mathbb{Z}_p^\times$ uniformly for every prime $p \ge 2$ (including $p = 2$),
following Lang (*Cyclotomic Fields I and II*, GTM 121, Ch. 4) and Sinnott (*Invent. Math.* 75
(1984), 273--282, \S1--\S2).

1. **Integer and rational non-square criterion**: for $k \ge 1$, $(2k)^2 < 1 + 4 k^2 < (2k + 1)^2$,
   so $1 + 4 k^2$ (and $1 + 4 p^4$) is not a square in $\mathbb{N}$, $\mathbb{Z}$, or $\mathbb{Q}$.
2. **Uniform Hensel lifting**: for $F_{p, m}(X) = X^2 - (1 + 4 m^2 p^4) \in \mathbb{Z}_p[X]$ at
   $a = 1$, $\|F_{p, m}(1)\|_p \le p^{-4} < p^{-2} \le \|2\|_p^2 = \|F'_{p, m}(1)\|_p^2$ holds for
   all primes $p \ge 2$, yielding $u_p = \mathrm{henselQuadUnit}\,p \in \mathbb{Z}_p^\times$ with
   $u_p^2 = 1 + 4 p^4$, $\|u_p - 1\|_p < \|2\|_p \le 1$, $u_p \equiv 1 \pmod{p}$, and
   $u_p \notin \mathbb{Q}$.
3. **Rank-$2$ linear independence**: $(1, u_p)$ and any nonzero multiple $(c, c u_p)$ in
   $\mathbb{Z}_p$ are $\mathbb{Q}$-linearly independent in $\mathbb{Q}_p$ and $\mathbb{Z}$-linearly
   independent in $\mathbb{Z}_p$.
4. **Witnesses and sharpness**: concrete witnesses at $p = 2, 3$, linear dependence for the
   rational-square discriminant $(1 + 2 p^2)^2$, and failure of $x^2 = 1 + 2$ in $\mathbb{Z}_2$.

## Main declarations

* `Iwasawa.QuadraticPadic.quadDiscNat`, `Iwasawa.QuadraticPadic.padicQuadDiscNat`,
  `Iwasawa.QuadraticPadic.quadDiscNat_strict_bounds`,
  `Iwasawa.QuadraticPadic.not_isSquare_quadDiscNat`,
  `Iwasawa.QuadraticPadic.not_isSquare_quadDiscInt`,
  `Iwasawa.QuadraticPadic.not_isSquare_quadDiscRat`.
* `Iwasawa.QuadraticPadic.henselQuadPoly`, `Iwasawa.QuadraticPadic.padicQuadPoly`,
  `Iwasawa.QuadraticPadic.inv_prime_le_norm_two`, `Iwasawa.QuadraticPadic.henselQuadPoly_norm_lt`,
  `Iwasawa.QuadraticPadic.padicQuadPoly_norm_lt`.
* `Iwasawa.QuadraticPadic.henselQuadFamily`, `Iwasawa.QuadraticPadic.henselQuadUnit`,
  `Iwasawa.QuadraticPadic.henselQuadUnitsElem`, `Iwasawa.QuadraticPadic.henselQuadUnit_sq`,
  `Iwasawa.QuadraticPadic.norm_henselQuadUnit_sub_one_lt`,
  `Iwasawa.QuadraticPadic.toZMod_henselQuadUnit`, `Iwasawa.QuadraticPadic.isUnit_henselQuadUnit`,
  `Iwasawa.QuadraticPadic.henselQuadUnit_notMem_ratRange`.
* `Iwasawa.QuadraticPadic.quadIndepPair`, `Iwasawa.QuadraticPadic.quadIndepUnitPair`,
  `Iwasawa.QuadraticPadic.linearIndependent_rat_quadIndepPair`,
  `Iwasawa.QuadraticPadic.linearIndependent_int_quadIndepPair`,
  `Iwasawa.QuadraticPadic.linearIndependent_rat_mul_quadIndepPair`,
  `Iwasawa.QuadraticPadic.linearIndependent_int_mul_quadIndepPair`,
  `Iwasawa.QuadraticPadic.rationalSquareUnit`,
  `Iwasawa.QuadraticPadic.not_linearIndependent_rat_one_add_two_p_sq`,
  `Iwasawa.QuadraticPadic.not_exists_sq_eq_one_add_two_padicInt_two`.
-/

@[expose] public section

namespace Iwasawa.QuadraticPadic

/-! ### 1. Strict Integer and Rational Non-Square Criterion for $1 + 4 k^2$ -/

/-- The natural-number quadratic discriminant $D(k) = 1 + 4 k^2$. -/
def quadDiscNat (k : ℕ) : ℕ := 1 + 4 * k ^ 2

/-- The $p$-adic quadratic discriminant $D_p = 1 + 4 p^4 = D(p^2)$. -/
def padicQuadDiscNat (p : ℕ) : ℕ := 1 + 4 * p ^ 4

/-- At $k = 0$, the quadratic discriminant $1 + 4 k^2$ equals $1$. -/
@[simp]
theorem quadDiscNat_zero : quadDiscNat 0 = 1 := rfl

/-- Every value $1 + 4 k^2$ is strictly positive. -/
theorem quadDiscNat_pos (k : ℕ) : 0 < quadDiscNat k := Nat.add_pos_left Nat.one_pos _

/-- The $p$-adic quadratic discriminant $1 + 4 p^4$ coincides with `quadDiscNat (p ^ 2)`. -/
theorem padicQuadDiscNat_eq_quadDiscNat (p : ℕ) : padicQuadDiscNat p = quadDiscNat (p ^ 2) := by
  unfold padicQuadDiscNat quadDiscNat
  ring

/-- Lower consecutive-square bound $(2k)^2 < 1 + 4 k^2$ for every $k \in \mathbb{N}$. -/
theorem sq_two_mul_lt_quadDiscNat (k : ℕ) : (2 * k) ^ 2 < quadDiscNat k := by
  unfold quadDiscNat
  nlinarith

/-- Upper consecutive-square bound $1 + 4 k^2 < (2k + 1)^2$ for every $k \ge 1$. -/
theorem quadDiscNat_lt_sq_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    quadDiscNat k < (2 * k + 1) ^ 2 := by
  unfold quadDiscNat
  nlinarith

/-- Strict consecutive-square sandwich $(2k)^2 < 1 + 4 k^2 < (2k + 1)^2$ for every $k \ge 1$. -/
theorem quadDiscNat_strict_bounds {k : ℕ} (hk : 1 ≤ k) :
    (2 * k) ^ 2 < quadDiscNat k ∧ quadDiscNat k < (2 * k + 1) ^ 2 :=
  ⟨sq_two_mul_lt_quadDiscNat k, quadDiscNat_lt_sq_two_mul_add_one hk⟩

/-- For every $k \ge 1$, $1 + 4 k^2$ is not a square in $\mathbb{N}$. -/
theorem not_isSquare_quadDiscNat {k : ℕ} (hk : 1 ≤ k) : ¬ IsSquare (quadDiscNat k) := by
  rintro ⟨m, hm⟩
  have hlo : (2 * k) ^ 2 < m ^ 2 := by
    rw [sq m, ← hm]
    exact sq_two_mul_lt_quadDiscNat k
  have hhi : m ^ 2 < (2 * k + 1) ^ 2 := by
    rw [sq m, ← hm]
    exact quadDiscNat_lt_sq_two_mul_add_one hk
  have hlt_m : 2 * k < m := by
    by_contra hge
    exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2) hlo
  exact not_lt_of_ge (Nat.pow_le_pow_left hlt_m 2) hhi

/-- For every $k \ge 1$, $1 + 4 k^2$ is not a square in $\mathbb{Z}$. -/
theorem not_isSquare_quadDiscInt {k : ℕ} (hk : 1 ≤ k) : ¬ IsSquare ((quadDiscNat k : ℤ)) := by
  rintro ⟨z, hz⟩
  refine not_isSquare_quadDiscNat hk ⟨z.natAbs, Int.ofNat_inj.mp ?_⟩
  rw [Nat.cast_mul, hz]
  rcases Int.natAbs_eq z with h | h
  · rw [← h]
  · conv_lhs => rw [h]
    ring

/-- For every $k \ge 1$, $1 + 4 k^2$ is not a square in $\mathbb{Q}$. -/
theorem not_isSquare_quadDiscRat {k : ℕ} (hk : 1 ≤ k) : ¬ IsSquare ((quadDiscNat k : ℚ)) := by
  rintro ⟨q, hq⟩
  have hclear_rat : (((q.den : ℤ) ^ 2 * (quadDiscNat k : ℤ) : ℤ) : ℚ) = ((q.num ^ 2 : ℤ) : ℚ) := by
    push_cast
    calc
      (q.den : ℚ) ^ 2 * (quadDiscNat k : ℚ) = (q * (q.den : ℚ)) * (q * (q.den : ℚ)) := by
        rw [hq]
        ring
      _ = (q.num : ℚ) ^ 2 := by
        rw [Rat.mul_den_eq_num]
        ring
  have hclear : (q.den : ℤ) ^ 2 * (quadDiscNat k : ℤ) = q.num ^ 2 := Int.cast_injective hclear_rat
  have hunit_sq : IsUnit ((q.den : ℤ) ^ 2) :=
    ((Rat.isCoprime_num_den q).symm.pow).isUnit_of_dvd' dvd_rfl ⟨(quadDiscNat k : ℤ), hclear.symm⟩
  have hden_sq_eq_one : (q.den : ℤ) ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hunit_sq with h1 | hm1
    · exact h1
    · linarith [sq_nonneg (q.den : ℤ)]
  refine not_isSquare_quadDiscInt hk ⟨q.num, ?_⟩
  rw [hden_sq_eq_one, one_mul] at hclear
  rw [hclear, sq]

/-- For every $p \ge 1$, $1 + 4 p^4$ is not a square in $\mathbb{N}$. -/
theorem not_isSquare_padicQuadDiscNat {p : ℕ} (hp : 1 ≤ p) : ¬ IsSquare (padicQuadDiscNat p) := by
  rw [padicQuadDiscNat_eq_quadDiscNat]
  exact not_isSquare_quadDiscNat (by nlinarith)

/-- For every $p \ge 1$, $1 + 4 p^4$ is not a square in $\mathbb{Q}$. -/
theorem not_isSquare_padicQuadDiscRat {p : ℕ} (hp : 1 ≤ p) :
    ¬ IsSquare ((padicQuadDiscNat p : ℚ)) := by
  rw [padicQuadDiscNat_eq_quadDiscNat]
  exact not_isSquare_quadDiscRat (by nlinarith)

/-! ### 2. Uniform Hensel Quadratic Unit for Every Prime $p \ge 2$ -/

/-- Family of quadratic Hensel polynomials $F_{p, m}(X) = X^2 - (1 + 4 (m p^2)^2)$ over
$\mathbb{Z}_p$. -/
noncomputable def henselQuadPoly (p m : ℕ) [Fact p.Prime] : Polynomial ℤ_[p] :=
  Polynomial.X ^ 2 - Polynomial.C ((quadDiscNat (m * p ^ 2) : ℕ) : ℤ_[p])

/-- Canonical quadratic Hensel polynomial $F_p(X) = X^2 - (1 + 4 p^4) \in \mathbb{Z}_p[X]$. -/
noncomputable def padicQuadPoly (p : ℕ) [Fact p.Prime] : Polynomial ℤ_[p] :=
  Polynomial.X ^ 2 - Polynomial.C ((padicQuadDiscNat p : ℕ) : ℤ_[p])

/-- At $m = 1$, `henselQuadPoly p 1` equals `padicQuadPoly p`. -/
theorem padicQuadPoly_eq_henselQuadPoly (p : ℕ) [Fact p.Prime] :
    padicQuadPoly p = henselQuadPoly p 1 := by
  unfold padicQuadPoly henselQuadPoly
  rw [one_mul, padicQuadDiscNat_eq_quadDiscNat]

/-- Evaluation of $F_{p, m}$ at the initial approximation $1 \in \mathbb{Z}_p$. -/
theorem henselQuadPoly_eval_one (p m : ℕ) [Fact p.Prime] :
    (henselQuadPoly p m).eval 1 = -(4 : ℤ_[p]) * (m : ℤ_[p]) ^ 2 * (p : ℤ_[p]) ^ 4 := by
  unfold henselQuadPoly quadDiscNat
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  ring

/-- Evaluation of $F_p$ at $1 \in \mathbb{Z}_p$: $F_p(1) = -4 p^4$. -/
theorem padicQuadPoly_eval_one (p : ℕ) [Fact p.Prime] :
    (padicQuadPoly p).eval 1 = -(4 : ℤ_[p]) * (p : ℤ_[p]) ^ 4 := by
  rw [padicQuadPoly_eq_henselQuadPoly, henselQuadPoly_eval_one]
  ring

/-- Derivative of $F_{p, m}$ evaluated at $1 \in \mathbb{Z}_p$ equals $2$. -/
theorem henselQuadPoly_derivative_eval_one (p m : ℕ) [Fact p.Prime] :
    (henselQuadPoly p m).derivative.eval 1 = 2 := by
  unfold henselQuadPoly
  simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
    sub_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Nat.cast_ofNat]
  ring

/-- Derivative of $F_p$ evaluated at $1 \in \mathbb{Z}_p$ equals $2$. -/
theorem padicQuadPoly_derivative_eval_one (p : ℕ) [Fact p.Prime] :
    (padicQuadPoly p).derivative.eval 1 = 2 := by
  rw [padicQuadPoly_eq_henselQuadPoly, henselQuadPoly_derivative_eval_one]

/-- Uniform lower bound $p^{-1} \le \|2\|_p$ in $\mathbb{Z}_p$ for every prime $p \ge 2$. -/
theorem inv_prime_le_norm_two (p : ℕ) [Fact p.Prime] : (p : ℝ)⁻¹ ≤ ‖(2 : ℤ_[p])‖ := by
  have hp_prime : p.Prime := Fact.out
  rcases eq_or_ne p 2 with rfl | hp_ne_two
  · have htwo : (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := rfl
    rw [htwo, PadicInt.norm_p]
  · have hcop : p.Coprime 2 :=
      (hp_prime.coprime_iff_not_dvd).mpr fun hdvd ↦
        hp_ne_two ((Nat.Prime.dvd_iff_eq Nat.prime_two hp_prime.ne_one).mp hdvd).symm
    have hnorm_one : ‖(2 : ℤ_[p])‖ = 1 :=
      (PadicInt.norm_natCast_eq_one_iff (p := p) (n := 2)).mpr hcop
    rw [hnorm_one]
    exact le_of_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp_prime.one_lt))

/-- Uniform strict Hensel inequality $\|F_{p, m}(1)\|_p < \|F'_{p, m}(1)\|_p^2$ for all primes
$p \ge 2$ (including $p = 2$) and all $m \in \mathbb{N}$. -/
theorem henselQuadPoly_norm_lt (p m : ℕ) [Fact p.Prime] :
    ‖(henselQuadPoly p m).eval 1‖ < ‖(henselQuadPoly p m).derivative.eval 1‖ ^ 2 := by
  have hp_prime : p.Prime := Fact.out
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt_one
  have heval_le : ‖(henselQuadPoly p m).eval 1‖ ≤ ((p : ℝ)⁻¹) ^ 4 := by
    rw [henselQuadPoly_eval_one]
    have hsplit :
        -(4 : ℤ_[p]) * (m : ℤ_[p]) ^ 2 * (p : ℤ_[p]) ^ 4 =
          (-(4 : ℤ_[p]) * (m : ℤ_[p]) ^ 2) * (p : ℤ_[p]) ^ 4 := by ring
    rw [hsplit, norm_mul, norm_pow, PadicInt.norm_p]
    nlinarith [PadicInt.norm_le_one (-(4 : ℤ_[p]) * (m : ℤ_[p]) ^ 2),
      pow_nonneg (le_of_lt hinv_pos) 4]
  have hpow4_lt_pow2 : ((p : ℝ)⁻¹) ^ 4 < ((p : ℝ)⁻¹) ^ 2 := by
    nlinarith [pow_pos hinv_pos 2, pow_lt_one₀ (le_of_lt hinv_pos) hinv_lt_one (by omega : 2 ≠ 0)]
  have hderiv_ge : ((p : ℝ)⁻¹) ^ 2 ≤ ‖(henselQuadPoly p m).derivative.eval 1‖ ^ 2 := by
    rw [henselQuadPoly_derivative_eval_one]
    exact pow_le_pow_left₀ (le_of_lt hinv_pos) (inv_prime_le_norm_two p) 2
  exact lt_of_le_of_lt heval_le (lt_of_lt_of_le hpow4_lt_pow2 hderiv_ge)

/-- `aeval` form of the uniform strict Hensel inequality for `henselQuadPoly p m` at $1$. -/
theorem henselQuadPoly_aeval_norm_lt (p m : ℕ) [Fact p.Prime] :
    ‖(henselQuadPoly p m).aeval (1 : ℤ_[p])‖ <
      ‖(henselQuadPoly p m).derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
  simp only [Polynomial.coe_aeval_eq_eval]
  exact henselQuadPoly_norm_lt p m

/-- Uniform strict Hensel inequality $\|F_p(1)\|_p < \|F'_p(1)\|_p^2$ at every prime $p \ge 2$. -/
theorem padicQuadPoly_norm_lt (p : ℕ) [Fact p.Prime] :
    ‖(padicQuadPoly p).eval 1‖ < ‖(padicQuadPoly p).derivative.eval 1‖ ^ 2 := by
  rw [padicQuadPoly_eq_henselQuadPoly]
  exact henselQuadPoly_norm_lt p 1

/-- Existence and local uniqueness of a root of `henselQuadPoly p m` within $\|z - 1\|_p < \|2\|_p$
for every prime $p \ge 2$ and $m \in \mathbb{N}$. -/
theorem henselQuadFamily_exists (p m : ℕ) [Fact p.Prime] :
    ∃ z : ℤ_[p], (henselQuadPoly p m).eval z = 0 ∧ ‖z - 1‖ < ‖(2 : ℤ_[p])‖ ∧
      ∀ z' : ℤ_[p], (henselQuadPoly p m).eval z' = 0 → ‖z' - 1‖ < ‖(2 : ℤ_[p])‖ → z' = z := by
  obtain ⟨z, hev, hdist, _hderiv, huniq⟩ := hensels_lemma (henselQuadPoly_aeval_norm_lt p m)
  simp only [Polynomial.coe_aeval_eq_eval, henselQuadPoly_derivative_eval_one] at hev hdist huniq
  exact ⟨z, hev, hdist, huniq⟩

/-- Canonical Hensel-lifted family `henselQuadFamily p m : ℤ_[p]` solving
$x^2 = 1 + 4 (m p^2)^2$ with $\|x - 1\|_p < \|2\|_p$. -/
noncomputable def henselQuadFamily (p m : ℕ) [Fact p.Prime] : ℤ_[p] :=
  Classical.choose (henselQuadFamily_exists p m)

/-- Canonical Hensel-lifted quadratic principal unit `henselQuadUnit p : ℤ_[p]` solving
$u_p^2 = 1 + 4 p^4$ with $\|u_p - 1\|_p < \|2\|_p$ for every prime $p \ge 2$. -/
noncomputable def henselQuadUnit (p : ℕ) [Fact p.Prime] : ℤ_[p] := henselQuadFamily p 1

/-- Every `henselQuadFamily p m` satisfies $(u_{p, m})^2 = 1 + 4 (m p^2)^2$ in $\mathbb{Z}_p$. -/
theorem henselQuadFamily_sq (p m : ℕ) [Fact p.Prime] :
    (henselQuadFamily p m) ^ 2 = 1 + 4 * ((m : ℤ_[p]) * (p : ℤ_[p]) ^ 2) ^ 2 := by
  have hev : (henselQuadPoly p m).eval (henselQuadFamily p m) = 0 :=
    (Classical.choose_spec (henselQuadFamily_exists p m)).1
  unfold henselQuadPoly quadDiscNat at hev
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, sub_eq_zero] at hev
  exact hev

/-- Strict proximity $\|u_{p, m} - 1\|_p < \|2\|_p$ to $1$ in $\mathbb{Z}_p$. -/
theorem norm_henselQuadFamily_sub_one_lt (p m : ℕ) [Fact p.Prime] :
    ‖henselQuadFamily p m - 1‖ < ‖(2 : ℤ_[p])‖ :=
  (Classical.choose_spec (henselQuadFamily_exists p m)).2.1

/-- Uniqueness of `henselQuadFamily p m` among roots of $x^2 = 1 + 4 (m p^2)^2$ within
$\|z - 1\|_p < \|2\|_p$. -/
theorem henselQuadFamily_unique (p m : ℕ) [Fact p.Prime] {z : ℤ_[p]}
    (hz : z ^ 2 = 1 + 4 * ((m : ℤ_[p]) * (p : ℤ_[p]) ^ 2) ^ 2)
    (hnorm : ‖z - 1‖ < ‖(2 : ℤ_[p])‖) : z = henselQuadFamily p m := by
  apply (Classical.choose_spec (henselQuadFamily_exists p m)).2.2 z _ hnorm
  unfold henselQuadPoly quadDiscNat
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, sub_eq_zero]
  exact hz

/-- At $m = 0$, `henselQuadFamily p 0` collapses to $1 \in \mathbb{Z}_p$. -/
@[simp]
theorem henselQuadFamily_zero (p : ℕ) [Fact p.Prime] : henselQuadFamily p 0 = 1 := by
  symm
  apply henselQuadFamily_unique p 0
  · simp
  · rw [sub_self, norm_zero]
    have hpos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
    exact lt_of_lt_of_le hpos (inv_prime_le_norm_two p)

/-- At $m = 1$, `henselQuadFamily p 1` is `henselQuadUnit p`. -/
@[simp]
theorem henselQuadFamily_one (p : ℕ) [Fact p.Prime] : henselQuadFamily p 1 = henselQuadUnit p := rfl

/-- Defining quadratic identity `(henselQuadUnit p) ^ 2 = 1 + 4 * p ^ 4` in $\mathbb{Z}_p$. -/
@[simp]
theorem henselQuadUnit_sq (p : ℕ) [Fact p.Prime] :
    (henselQuadUnit p) ^ 2 = 1 + 4 * (p : ℤ_[p]) ^ 4 := by
  unfold henselQuadUnit
  rw [henselQuadFamily_sq]
  ring

/-- Strict $p$-adic norm estimate $\|u_p - 1\|_p < \|2\|_p$ for every prime $p \ge 2$. -/
theorem norm_henselQuadUnit_sub_one_lt (p : ℕ) [Fact p.Prime] :
    ‖henselQuadUnit p - 1‖ < ‖(2 : ℤ_[p])‖ :=
  norm_henselQuadFamily_sub_one_lt p 1

/-- Strict $p$-adic norm estimate $\|u_p - 1\|_p < 1$. -/
theorem norm_henselQuadUnit_sub_one_lt_one (p : ℕ) [Fact p.Prime] :
    ‖henselQuadUnit p - 1‖ < 1 :=
  lt_of_lt_of_le (norm_henselQuadUnit_sub_one_lt p) (PadicInt.norm_le_one 2)

private lemma norm_henselQuadFamily_sub_one_lt_one (p m : ℕ) [Fact p.Prime] :
    ‖henselQuadFamily p m - 1‖ < 1 :=
  lt_of_lt_of_le (norm_henselQuadFamily_sub_one_lt p m) (PadicInt.norm_le_one 2)

/-- Every `henselQuadFamily p m` has unit $p$-adic norm $\|u_{p, m}\|_p = 1$. -/
theorem norm_henselQuadFamily (p m : ℕ) [Fact p.Prime] : ‖henselQuadFamily p m‖ = 1 := by
  have hlt : ‖henselQuadFamily p m - 1‖ < 1 := norm_henselQuadFamily_sub_one_lt_one p m
  have hne : ‖henselQuadFamily p m - 1‖ ≠ ‖(1 : ℤ_[p])‖ := by
    rw [norm_one]
    exact ne_of_lt hlt
  calc
    ‖henselQuadFamily p m‖ = ‖(henselQuadFamily p m - 1) + 1‖ := by ring_nf
    _ = max ‖henselQuadFamily p m - 1‖ ‖(1 : ℤ_[p])‖ := PadicInt.norm_add_eq_max_of_ne hne
    _ = 1 := by
      rw [norm_one]
      exact max_eq_right (le_of_lt hlt)

/-- Every `henselQuadUnit p` has unit $p$-adic norm $\|u_p\|_p = 1$. -/
theorem norm_henselQuadUnit (p : ℕ) [Fact p.Prime] : ‖henselQuadUnit p‖ = 1 :=
  norm_henselQuadFamily p 1

/-- Modulo $p$, every `henselQuadFamily p m` reduces to $1 \in \mathbb{Z}/p\mathbb{Z}$. -/
@[simp]
theorem toZMod_henselQuadFamily (p m : ℕ) [Fact p.Prime] :
    PadicInt.toZMod (henselQuadFamily p m) = 1 := by
  have hmem_max : henselQuadFamily p m - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    exact norm_henselQuadFamily_sub_one_lt_one p m
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hmem_max
  exact hmem_max

/-- Modulo $p$, `henselQuadUnit p` reduces to $1 \in \mathbb{Z}/p\mathbb{Z}$. -/
@[simp]
theorem toZMod_henselQuadUnit (p : ℕ) [Fact p.Prime] :
    PadicInt.toZMod (henselQuadUnit p) = 1 :=
  toZMod_henselQuadFamily p 1

/-- Every `henselQuadFamily p m` is a unit in $\mathbb{Z}_p$. -/
theorem isUnit_henselQuadFamily (p m : ℕ) [Fact p.Prime] : IsUnit (henselQuadFamily p m) :=
  PadicInt.isUnit_iff.mpr (norm_henselQuadFamily p m)

/-- `henselQuadUnit p` is a unit in $\mathbb{Z}_p$ for every prime $p \ge 2$. -/
theorem isUnit_henselQuadUnit (p : ℕ) [Fact p.Prime] : IsUnit (henselQuadUnit p) :=
  isUnit_henselQuadFamily p 1

/-- `henselQuadUnit p` bundled as an element of the unit group $\mathbb{Z}_p^\times$. -/
noncomputable def henselQuadUnitsElem (p : ℕ) [Fact p.Prime] : ℤ_[p]ˣ :=
  (isUnit_henselQuadUnit p).unit

/-- Coercing `henselQuadUnitsElem p` to $\mathbb{Z}_p$ recovers `henselQuadUnit p`. -/
@[simp]
theorem coe_henselQuadUnitsElem (p : ℕ) [Fact p.Prime] :
    ((henselQuadUnitsElem p : ℤ_[p]ˣ) : ℤ_[p]) = henselQuadUnit p :=
  (isUnit_henselQuadUnit p).unit_spec

/-- Irrationality over $\mathbb{Q}$ of every `henselQuadFamily p m` with $m \ge 1$. -/
theorem henselQuadFamily_notMem_ratRange (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) :
    (henselQuadFamily p m : ℚ_[p]) ∉ Set.range (algebraMap ℚ ℚ_[p]) := by
  rintro ⟨q, hq⟩
  have hp_pos : 1 ≤ p := le_of_lt (Fact.out : p.Prime).one_lt
  have hmp_ge : 1 ≤ m * p ^ 2 := by
    have hp2 : 1 ≤ p ^ 2 := by nlinarith
    nlinarith
  apply not_isSquare_quadDiscRat hmp_ge
  refine ⟨q, ?_⟩
  apply (algebraMap ℚ ℚ_[p]).injective
  have hsq_zp :
      (((henselQuadFamily p m) ^ 2 : ℤ_[p]) : ℚ_[p]) =
        (((quadDiscNat (m * p ^ 2) : ℕ) : ℤ_[p]) : ℚ_[p]) := by
    rw [henselQuadFamily_sq]
    unfold quadDiscNat
    push_cast
    ring
  calc
    algebraMap ℚ ℚ_[p] (quadDiscNat (m * p ^ 2) : ℚ) =
        (((quadDiscNat (m * p ^ 2) : ℕ) : ℤ_[p]) : ℚ_[p]) := by simp
    _ = (((henselQuadFamily p m) ^ 2 : ℤ_[p]) : ℚ_[p]) := hsq_zp.symm
    _ = (henselQuadFamily p m : ℚ_[p]) ^ 2 := PadicInt.coe_pow _ 2
    _ = (algebraMap ℚ ℚ_[p] q) ^ 2 := by rw [hq]
    _ = algebraMap ℚ ℚ_[p] (q * q) := by rw [sq, map_mul]

/-- Irrationality over $\mathbb{Q}$ of `henselQuadUnit p` in $\mathbb{Q}_p$. -/
theorem henselQuadUnit_notMem_ratRange (p : ℕ) [Fact p.Prime] :
    (henselQuadUnit p : ℚ_[p]) ∉ Set.range (algebraMap ℚ ℚ_[p]) :=
  henselQuadFamily_notMem_ratRange p le_rfl

/-! ### 3. Unconditional Rank-$2$ $\mathbb{Q}$- and $\mathbb{Z}$-Linear Independence -/

/-- Canonical pair `(1, henselQuadUnit p) : Fin 2 → ℤ_[p]` of $\mathbb{Q}$-independent integers. -/
noncomputable def quadIndepPair (p : ℕ) [Fact p.Prime] : Fin 2 → ℤ_[p] := ![1, henselQuadUnit p]

/-- Canonical pair `(1, henselQuadUnitsElem p) : Fin 2 → ℤ_[p]ˣ` in $\mathbb{Z}_p^\times$. -/
noncomputable def quadIndepUnitPair (p : ℕ) [Fact p.Prime] : Fin 2 → ℤ_[p]ˣ :=
  ![1, henselQuadUnitsElem p]

/-- Zeroth coordinate of `quadIndepPair p` is $1$. -/
@[simp]
theorem quadIndepPair_zero (p : ℕ) [Fact p.Prime] : quadIndepPair p 0 = 1 := rfl

/-- First coordinate of `quadIndepPair p` is `henselQuadUnit p`. -/
@[simp]
theorem quadIndepPair_one (p : ℕ) [Fact p.Prime] : quadIndepPair p 1 = henselQuadUnit p := rfl

/-- Zeroth coordinate of `quadIndepUnitPair p` is $1 \in \mathbb{Z}_p^\times$. -/
@[simp]
theorem quadIndepUnitPair_zero (p : ℕ) [Fact p.Prime] : quadIndepUnitPair p 0 = 1 := rfl

/-- First coordinate of `quadIndepUnitPair p` is `henselQuadUnitsElem p`. -/
@[simp]
theorem quadIndepUnitPair_one (p : ℕ) [Fact p.Prime] :
    quadIndepUnitPair p 1 = henselQuadUnitsElem p := rfl

/-- Coercing `quadIndepUnitPair p` from $\mathbb{Z}_p^\times$ to $\mathbb{Z}_p$ gives
`quadIndepPair p`. -/
@[simp]
theorem coe_quadIndepUnitPair (p : ℕ) [Fact p.Prime] (i : Fin 2) :
    ((quadIndepUnitPair p i : ℤ_[p]ˣ) : ℤ_[p]) = quadIndepPair p i := by
  fin_cases i
  · rfl
  · simp

/-- Both entries of `quadIndepPair p` are units in $\mathbb{Z}_p$. -/
theorem isUnit_quadIndepPair (p : ℕ) [Fact p.Prime] (i : Fin 2) :
    IsUnit (quadIndepPair p i) := by
  fin_cases i
  · exact isUnit_one
  · exact isUnit_henselQuadUnit p

/-- Unconditional $\mathbb{Q}$-linear independence of `(1, henselQuadUnit p)` in $\mathbb{Q}_p$. -/
theorem linearIndependent_rat_quadIndepPair (p : ℕ) [Fact p.Prime] :
    LinearIndependent ℚ (fun i : Fin 2 ↦ (quadIndepPair p i : ℚ_[p])) := by
  rw [linearIndependent_fin2]
  simp only [quadIndepPair_zero, quadIndepPair_one, PadicInt.coe_one]
  refine ⟨?_, ?_⟩
  · intro hzero
    exact henselQuadUnit_notMem_ratRange p ⟨0, by simp [hzero]⟩
  · intro a ha
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at ha
      exact zero_ne_one ha
    have ha_cast_ne : algebraMap ℚ ℚ_[p] a ≠ 0 := fun hc ↦
      ha_ne ((map_eq_zero_iff (algebraMap ℚ ℚ_[p]) (algebraMap ℚ ℚ_[p]).injective).mp hc)
    apply henselQuadUnit_notMem_ratRange p
    refine ⟨a⁻¹, ?_⟩
    rw [Algebra.smul_def] at ha
    apply mul_left_cancel₀ ha_cast_ne
    rw [← map_mul, mul_inv_cancel₀ ha_ne, map_one, ha]

/-- Unconditional $\mathbb{Z}$-linear independence of `quadIndepPair p` in $\mathbb{Z}_p$. -/
theorem linearIndependent_int_quadIndepPair (p : ℕ) [Fact p.Prime] :
    LinearIndependent ℤ (quadIndepPair p) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hrat := (Fintype.linearIndependent_iff.mp (linearIndependent_rat_quadIndepPair p))
    (fun j : Fin 2 ↦ (g j : ℚ))
  have hsum : ∑ j : Fin 2, (g j : ℚ) • (quadIndepPair p j : ℚ_[p]) = 0 := by
    have hcoe : (((∑ j : Fin 2, g j • quadIndepPair p j : ℤ_[p]) : ℚ_[p])) = 0 := by
      rw [hg, PadicInt.coe_zero]
    rw [PadicInt.coe_sum] at hcoe
    refine Eq.trans ?_ hcoe
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def]
    change (g j : ℚ_[p]) * (quadIndepPair p j : ℚ_[p]) =
      ((g j • quadIndepPair p j : ℤ_[p]) : ℚ_[p])
    rw [zsmul_eq_mul, PadicInt.coe_mul, PadicInt.coe_intCast]
  exact Int.cast_injective (α := ℚ) (hrat hsum i)

/-- Unconditional $\mathbb{Q}$-linear independence of `quadIndepUnitPair p` in $\mathbb{Q}_p$. -/
theorem linearIndependent_rat_quadIndepUnitPair (p : ℕ) [Fact p.Prime] :
    LinearIndependent ℚ
      (fun i : Fin 2 ↦ (((quadIndepUnitPair p i : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) := by
  simp only [coe_quadIndepUnitPair]
  exact linearIndependent_rat_quadIndepPair p

/-- Nonzero $c \in \mathbb{Z}_p$ scaling preserves $\mathbb{Q}$-linear independence. -/
theorem linearIndependent_rat_mul_quadIndepPair (p : ℕ) [Fact p.Prime] {c : ℤ_[p]} (hc : c ≠ 0) :
    LinearIndependent ℚ (fun i : Fin 2 ↦ ((c * quadIndepPair p i : ℤ_[p]) : ℚ_[p])) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hc_qp : (c : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hc
  have hmul : (c : ℚ_[p]) * ∑ j : Fin 2, g j • (quadIndepPair p j : ℚ_[p]) = 0 := by
    rw [Finset.mul_sum]
    refine Eq.trans ?_ hg
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PadicInt.coe_mul, Algebra.smul_def, Algebra.smul_def]
    ring
  have hsum : ∑ j : Fin 2, g j • (quadIndepPair p j : ℚ_[p]) = 0 :=
    (mul_eq_zero.mp hmul).resolve_left hc_qp
  exact Fintype.linearIndependent_iff.mp (linearIndependent_rat_quadIndepPair p) g hsum

/-- Nonzero $c \in \mathbb{Z}_p$ scaling preserves $\mathbb{Z}$-linear independence. -/
theorem linearIndependent_int_mul_quadIndepPair (p : ℕ) [Fact p.Prime] {c : ℤ_[p]} (hc : c ≠ 0) :
    LinearIndependent ℤ (fun i : Fin 2 ↦ c * quadIndepPair p i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hmul : c * ∑ j : Fin 2, g j • quadIndepPair p j = 0 := by
    rw [Finset.mul_sum]
    refine Eq.trans ?_ hg
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zsmul_eq_mul, zsmul_eq_mul]
    ring
  have hsum : ∑ j : Fin 2, g j • quadIndepPair p j = 0 :=
    (mul_eq_zero.mp hmul).resolve_left hc
  exact Fintype.linearIndependent_iff.mp (linearIndependent_int_quadIndepPair p) g hsum

/-! ### 4. Concrete Witnesses at $p = 2, 3$ and Sharpness Counterexamples -/

/-- Explicit dyadic witness at $p = 2$: `(henselQuadUnit 2) ^ 2 = 65` in $\mathbb{Z}_2$. -/
theorem henselQuadUnit_two_sq : (henselQuadUnit 2) ^ 2 = 65 := by
  rw [henselQuadUnit_sq]
  norm_num

/-- Explicit unconditional $\mathbb{Q}$-linear independence witness in $\mathbb{Q}_2$. -/
theorem linearIndependent_rat_quadIndepPair_two :
    LinearIndependent ℚ (fun i : Fin 2 ↦ (quadIndepPair 2 i : ℚ_[2])) :=
  linearIndependent_rat_quadIndepPair 2

/-- Explicit $3$-adic witness at $p = 3$: `(henselQuadUnit 3) ^ 2 = 325` in $\mathbb{Z}_3$. -/
theorem henselQuadUnit_three_sq : (henselQuadUnit 3) ^ 2 = 325 := by
  rw [henselQuadUnit_sq]
  norm_num

/-- Explicit unconditional $\mathbb{Q}$-linear independence witness in $\mathbb{Q}_3$. -/
theorem linearIndependent_rat_quadIndepPair_three :
    LinearIndependent ℚ (fun i : Fin 2 ↦ (quadIndepPair 3 i : ℚ_[3])) :=
  linearIndependent_rat_quadIndepPair 3

/-- Principal unit $1 + 2 p^2 \in \mathbb{Z}_p$ with rational square $(1 + 2 p^2)^2$. -/
noncomputable def rationalSquareUnit (p : ℕ) [Fact p.Prime] : ℤ_[p] := 1 + 2 * (p : ℤ_[p]) ^ 2

/-- `rationalSquareUnit p` squares to $1 + 4 p^2 + 4 p^4$ in $\mathbb{Z}_p$. -/
theorem rationalSquareUnit_sq (p : ℕ) [Fact p.Prime] :
    (rationalSquareUnit p) ^ 2 = 1 + 4 * (p : ℤ_[p]) ^ 2 + 4 * (p : ℤ_[p]) ^ 4 := by
  unfold rationalSquareUnit
  ring

/-- Modulo $p$, `rationalSquareUnit p` reduces to $1 \in \mathbb{Z}/p\mathbb{Z}$. -/
@[simp]
theorem toZMod_rationalSquareUnit (p : ℕ) [Fact p.Prime] :
    PadicInt.toZMod (rationalSquareUnit p) = 1 := by
  unfold rationalSquareUnit
  have hp_zero : PadicInt.toZMod (p : ℤ_[p]) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self (p : ℤ_[p])
  simp [hp_zero]

/-- `rationalSquareUnit p` is a unit in $\mathbb{Z}_p$. -/
theorem isUnit_rationalSquareUnit (p : ℕ) [Fact p.Prime] : IsUnit (rationalSquareUnit p) := by
  rw [PadicInt.isUnit_iff]
  unfold rationalSquareUnit
  have hp_lt : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hterm_lt : ‖(2 : ℤ_[p]) * (p : ℤ_[p]) ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow]
    nlinarith [PadicInt.norm_le_one (2 : ℤ_[p]),
      pow_lt_one₀ (norm_nonneg (p : ℤ_[p])) hp_lt (by omega : 2 ≠ 0), norm_nonneg (p : ℤ_[p])]
  have hne : ‖(1 : ℤ_[p])‖ ≠ ‖(2 : ℤ_[p]) * (p : ℤ_[p]) ^ 2‖ := by
    rw [norm_one]
    exact ne_of_gt hterm_lt
  rw [PadicInt.norm_add_eq_max_of_ne hne, norm_one]
  exact max_eq_left (le_of_lt hterm_lt)

/-- Sharpness counterexample 1: `![1, 1 + 2 * (p : ℤ_[p]) ^ 2]` is not $\mathbb{Q}$-linearly
independent in $\mathbb{Q}_p$. -/
theorem not_linearIndependent_rat_one_add_two_p_sq (p : ℕ) [Fact p.Prime] :
    ¬ LinearIndependent ℚ
      (fun i : Fin 2 ↦ ((![1, 1 + 2 * (p : ℤ_[p]) ^ 2] : Fin 2 → ℤ_[p]) i : ℚ_[p])) := by
  intro hli
  have hrel := Fintype.linearIndependent_iff.mp hli ![1 + 2 * (p : ℚ) ^ 2, -1]
  have hcoe : ((1 + 2 * (p : ℤ_[p]) ^ 2 : ℤ_[p]) : ℚ_[p]) = 1 + 2 * (p : ℚ_[p]) ^ 2 := rfl
  have hsum :
      ∑ i : Fin 2, (![1 + 2 * (p : ℚ) ^ 2, -1] i) •
        ((![1, 1 + 2 * (p : ℤ_[p]) ^ 2] : Fin 2 → ℤ_[p]) i : ℚ_[p]) = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      PadicInt.coe_one, hcoe, Algebra.smul_def, map_add, map_one, map_mul, map_ofNat, map_pow,
      map_natCast, map_neg]
    ring
  have h1 : (![1 + 2 * (p : ℚ) ^ 2, -1] : Fin 2 → ℚ) 1 = 0 := hrel hsum 1
  norm_num at h1

private lemma zmod_eight_sq_ne_three : ∀ z : ZMod 8, z ^ 2 ≠ 3 := by decide

/-- Sharpness counterexample 2: $1 + 2 = 3$ has no square root in $\mathbb{Z}_2$, proved via
reduction along `PadicInt.toZModPow 3 : ℤ_[2] →+* ZMod 8`. -/
theorem not_exists_sq_eq_one_add_two_padicInt_two : ¬ ∃ x : ℤ_[2], x ^ 2 = 1 + 2 := by
  rintro ⟨x, hx⟩
  have hmod : (PadicInt.toZModPow 3 x : ZMod (2 ^ 3)) ^ 2 = 3 := by
    rw [← map_pow, hx, map_add, map_one, map_ofNat]
    rfl
  exact zmod_eight_sq_ne_three (PadicInt.toZModPow 3 x) hmod

/-- Equivalent `IsSquare` form of dyadic Hensel failure: $3 \in \mathbb{Z}_2$ is not a square. -/
theorem not_isSquare_three_padicInt_two : ¬ IsSquare (3 : ℤ_[2]) := by
  rintro ⟨x, hx⟩
  refine not_exists_sq_eq_one_add_two_padicInt_two ⟨x, ?_⟩
  rw [sq, ← hx]
  norm_num

end Iwasawa.QuadraticPadic
