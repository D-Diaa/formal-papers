module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Frey–Hellegouarch Weierstrass Curves and the Kraus Local Prime Sieve

Unconditional arithmetic theory of the Frey–Hellegouarch Weierstrass models (`oddFreyCurve` and
`evenFreyCurve`), quadratic-twist invariant scaling, rational ellipticity and $j$-invariants,
semistability and $2 p$-divisible odd-prime valuations, finite-field Frobenius traces (`freyTrace`),
character-sum and twist laws, smooth $2$-torsion parity, the pure-data `KrausPrimeFilter` sieve and
exclusion theorems (Kraus 1998, Siksek 2012, Bennett and Siksek 2023, Sections 5–8), three
pairwise-distinct ground filter producers with unconditional eliminations, and sharpness witnesses.
-/

@[expose] public section

namespace Diophantine.KrausFreySieve

/-! ### 1. Odd-$y$ and Minimal Even-$y$ Frey–Hellegouarch Weierstrass Models -/

section CommRingModels

variable {R : Type*} [CommRing R]

/-- Odd-$y$ Frey–Hellegouarch curve $Y^2 = X^3 + 2 x X^2 + (x^2 + qPow) X$ over $R$. -/
def oddFreyCurve (x qPow : R) : WeierstrassCurve R := ⟨0, 2 * x, 0, x ^ 2 + qPow, 0⟩

/-- Coefficient $a_4 = x^2 + d$ of `oddFreyCurve`. -/
@[scoped simp] theorem oddFreyCurve_a₄ (x d : R) : (oddFreyCurve x d).a₄ = x ^ 2 + d := rfl

/-- Quantity $b_2 = 8 x$ of `oddFreyCurve`. -/
@[scoped simp] theorem oddFreyCurve_b₂ (x d : R) : (oddFreyCurve x d).b₂ = 8 * x := by
  simp only [WeierstrassCurve.b₂, oddFreyCurve]
  ring

/-- Quantity $b_4 = 2 (x^2 + d)$ of `oddFreyCurve`. -/
@[scoped simp] theorem oddFreyCurve_b₄ (x d : R) : (oddFreyCurve x d).b₄ = 2 * (x ^ 2 + d) := by
  simp only [WeierstrassCurve.b₄, oddFreyCurve]
  ring

/-- Quantity $b_6 = 0$ of `oddFreyCurve`. -/
@[scoped simp] theorem oddFreyCurve_b₆ (x d : R) : (oddFreyCurve x d).b₆ = 0 := by
  simp only [WeierstrassCurve.b₆, oddFreyCurve]
  ring

/-- Quantity $b_8 = -(x^2 + d)^2$ of `oddFreyCurve`. -/
@[scoped simp] theorem oddFreyCurve_b₈ (x d : R) : (oddFreyCurve x d).b₈ = -(x ^ 2 + d) ^ 2 := by
  simp only [WeierstrassCurve.b₈, oddFreyCurve]
  ring

/-- Invariant $c_4 = 16 (x^2 - 3 d)$ of `oddFreyCurve`. -/
@[scoped simp]
theorem oddFreyCurve_c₄ (x d : R) : (oddFreyCurve x d).c₄ = 16 * (x ^ 2 - 3 * d) := by
  simp only [WeierstrassCurve.c₄, oddFreyCurve_b₂, oddFreyCurve_b₄]
  ring

/-- Invariant $c_6 = 64 x (x^2 + 9 d)$ of `oddFreyCurve`. -/
@[scoped simp]
theorem oddFreyCurve_c₆ (x d : R) : (oddFreyCurve x d).c₆ = 64 * x * (x ^ 2 + 9 * d) := by
  simp only [WeierstrassCurve.c₆, oddFreyCurve_b₂, oddFreyCurve_b₄, oddFreyCurve_b₆]
  ring

/-- Exact discriminant $\Delta = -64 d (x^2 + d)^2$ of `oddFreyCurve`. -/
@[scoped simp]
theorem oddFreyCurve_Δ (x d : R) : (oddFreyCurve x d).Δ = -64 * d * (x ^ 2 + d) ^ 2 := by
  simp only [WeierstrassCurve.Δ, oddFreyCurve_b₂, oddFreyCurve_b₄, oddFreyCurve_b₆, oddFreyCurve_b₈]
  ring

/-- Sign symmetries of $(c_4, c_6, \Delta)$ for `oddFreyCurve` under $x \mapsto -x$. -/
theorem oddFreyCurve_invariants_neg (x d : R) :
    (oddFreyCurve (-x) d).c₄ = (oddFreyCurve x d).c₄ ∧
      (oddFreyCurve (-x) d).c₆ = -(oddFreyCurve x d).c₆ ∧
      (oddFreyCurve (-x) d).Δ = (oddFreyCurve x d).Δ := by
  simp only [oddFreyCurve_c₄, oddFreyCurve_c₆, oddFreyCurve_Δ]
  exact ⟨by ring, by ring, by ring⟩

/-- Along $x^2 + d = y^p$, $a_4 = y^p$ and $c_6 = -64 x (8 x^2 - 9 y^p)$ for `oddFreyCurve`. -/
theorem oddFreyCurve_a₄_and_c₆_of_sq_add_eq_pow {x d y : R} {p : ℕ} (hsol : x ^ 2 + d = y ^ p) :
    (oddFreyCurve x d).a₄ = y ^ p ∧ (oddFreyCurve x d).c₆ = -64 * x * (8 * x ^ 2 - 9 * y ^ p) := by
  refine ⟨by rw [oddFreyCurve_a₄, hsol], ?_⟩
  rw [oddFreyCurve_c₆]
  linear_combination 576 * x * hsol

/-- Along $x^2 + d = y^p$, the discriminant of `oddFreyCurve` is $-64 d \cdot y^{2 p}$. -/
theorem oddFreyCurve_Δ_of_sq_add_eq_pow {x d y : R} {p : ℕ} (hsol : x ^ 2 + d = y ^ p) :
    (oddFreyCurve x d).Δ = -64 * d * y ^ (2 * p) := by
  rw [oddFreyCurve_Δ, hsol, pow_mul']

/-- Minimal even-$y$ Frey curve $Y^2 + X Y = X^3 + u X^2 + v X$ ($x = 4 u + 1$, $y^p = 64 v$). -/
def evenFreyCurve (u v : R) : WeierstrassCurve R := ⟨1, u, 0, v, 0⟩

/-- Quantity $b_2 = 4 u + 1$ of `evenFreyCurve`. -/
@[scoped simp] theorem evenFreyCurve_b₂ (u v : R) : (evenFreyCurve u v).b₂ = 4 * u + 1 := by
  simp only [WeierstrassCurve.b₂, evenFreyCurve]
  ring

/-- Invariant $c_4 = (4 u + 1)^2 - 48 v$ of `evenFreyCurve`. -/
@[scoped simp]
theorem evenFreyCurve_c₄ (u v : R) : (evenFreyCurve u v).c₄ = (4 * u + 1) ^ 2 - 48 * v := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, evenFreyCurve]
  ring

/-- Invariant $c_6 = -(4 u + 1)((4 u + 1)^2 - 72 v)$ of `evenFreyCurve`. -/
@[scoped simp]
theorem evenFreyCurve_c₆ (u v : R) :
    (evenFreyCurve u v).c₆ = -(4 * u + 1) * ((4 * u + 1) ^ 2 - 72 * v) := by
  simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    evenFreyCurve]
  ring

/-- Exact discriminant $\Delta = v^2 ((4 u + 1)^2 - 64 v)$ of `evenFreyCurve`. -/
@[scoped simp]
theorem evenFreyCurve_Δ (u v : R) : (evenFreyCurve u v).Δ = v ^ 2 * ((4 * u + 1) ^ 2 - 64 * v) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, evenFreyCurve]
  ring

/-- When $(4 u + 1)^2 + d = 64 v$, the discriminant of `evenFreyCurve` equals $-v^2 d$. -/
theorem evenFreyCurve_Δ_of_sq_add_eq {u v d : R} (hrel : (4 * u + 1) ^ 2 + d = 64 * v) :
    (evenFreyCurve u v).Δ = -v ^ 2 * d := by
  rw [evenFreyCurve_Δ]
  linear_combination v ^ 2 * hrel

/-- Quadratic-twist $(2^6, 2^9, 2^{18})$ scaling between `oddFreyCurve` and `evenFreyCurve`. -/
theorem oddFreyCurve_twist_scaling_evenFreyCurve {u v d : R} (hrel : (4 * u + 1) ^ 2 + d = 64 * v) :
    (oddFreyCurve (4 * u + 1) d).c₄ = 64 * (evenFreyCurve u v).c₄ ∧
      (oddFreyCurve (4 * u + 1) d).c₆ = 512 * (evenFreyCurve u v).c₆ ∧
      (oddFreyCurve (4 * u + 1) d).Δ = 262144 * (evenFreyCurve u v).Δ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [oddFreyCurve_c₄, evenFreyCurve_c₄]
    linear_combination -48 * hrel
  · rw [oddFreyCurve_c₆, evenFreyCurve_c₆]
    linear_combination 576 * (4 * u + 1) * hrel
  · rw [evenFreyCurve_Δ_of_sq_add_eq hrel, oddFreyCurve_Δ, hrel]
    ring

end CommRingModels

/-- $2$-adic sign normalization for even $y$: when $x^2 + d = y^p$ in $\mathbb{Z}$ with $y$ even,
$\gcd(x, y) = 1$, and $6 \le p$, some $s \in \{-1, 1\}$ gives $s x = 4 u + 1$ and $y^p = 64 v$. -/
theorem exists_evenFrey_params_of_even {x d y : ℤ} {p : ℕ} (hsol : x ^ 2 + d = y ^ p)
    (hy : Even y) (hcop : IsCoprime x y) (hp : 6 ≤ p) :
    ∃ s u v : ℤ, (s = 1 ∨ s = -1) ∧ s * x = 4 * u + 1 ∧ y ^ p = 64 * v ∧
      (4 * u + 1) ^ 2 + d = 64 * v := by
  rcases hy with ⟨k, rfl⟩
  have hx_odd : Odd x := by
    rcases Int.even_or_odd x with ⟨m, rfl⟩ | hodd
    · rcases hcop with ⟨a, b, hab⟩
      have hdiv : (2 : ℤ) ∣ 1 := ⟨a * m + b * k, by linear_combination -hab⟩
      omega
    · exact hodd
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hp
  have hv_dvd : (64 : ℤ) ∣ (k + k) ^ (6 + e) := by
    rw [show (k + k : ℤ) = 2 * k by ring, mul_pow, pow_add]
    exact ⟨(2 : ℤ) ^ e * k ^ (6 + e), by ring⟩
  rcases hv_dvd with ⟨v, hv⟩
  rcases hx_odd with ⟨m, rfl⟩
  rcases Int.even_or_odd m with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exact ⟨1, u, v, Or.inl rfl, by ring, hv, by linear_combination hsol + hv⟩
  · exact ⟨-1, -(u + 1), v, Or.inr rfl, by ring, hv, by linear_combination hsol + hv⟩

/-! ### 2. Ellipticity, $j$-Invariants, Semistability, and Odd-Prime Valuations -/

/-- Negativity and nonvanishing of $\Delta(E^{\mathrm{odd}})$ when $d > 0$ and $y \neq 0$. -/
theorem oddFreyCurve_Δ_neg_and_ne_zero {x d y : ℤ} {p : ℕ} (hsol : x ^ 2 + d = y ^ p)
    (hd : 0 < d) (hy : y ≠ 0) : (oddFreyCurve x d).Δ < 0 ∧ (oddFreyCurve x d).Δ ≠ 0 := by
  have hlt : (oddFreyCurve x d).Δ < 0 := by
    rw [oddFreyCurve_Δ_of_sq_add_eq_pow hsol, pow_mul]
    have hy2 : 0 < (y ^ 2) ^ p := pow_pos (sq_pos_of_ne_zero hy) p
    nlinarith
  exact ⟨hlt, hlt.ne⟩

/-- Over $\mathbb{Q}$, `oddFreyCurve` is elliptic whenever $d \neq 0$ and $y \neq 0$. -/
theorem isElliptic_oddFreyCurve_rat {x d y : ℤ} {p : ℕ} (hsol : x ^ 2 + d = y ^ p)
    (hd : d ≠ 0) (hy : y ≠ 0) : (oddFreyCurve (x : ℚ) (d : ℚ)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have hQ : (x : ℚ) ^ 2 + (d : ℚ) = (y : ℚ) ^ p := by exact_mod_cast hsol
  rw [oddFreyCurve_Δ_of_sq_add_eq_pow hQ]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hd))
    (pow_ne_zero (2 * p) (Int.cast_ne_zero.mpr hy))

/-- Rational $j$-invariant $j = -64 (x^2 - 3 d)^3 / (d \cdot y^{2 p})$ of `oddFreyCurve`. -/
theorem oddFreyCurve_j_of_sq_add_eq_pow {x d y : ℤ} {p : ℕ} (hsol : x ^ 2 + d = y ^ p)
    [(oddFreyCurve (x : ℚ) (d : ℚ)).IsElliptic] :
    (oddFreyCurve (x : ℚ) (d : ℚ)).j =
      -64 * ((x : ℚ) ^ 2 - 3 * (d : ℚ)) ^ 3 / ((d : ℚ) * (y : ℚ) ^ (2 * p)) := by
  have hQ : (x : ℚ) ^ 2 + (d : ℚ) = (y : ℚ) ^ p := by exact_mod_cast hsol
  have hΔ_ne := (oddFreyCurve (x : ℚ) (d : ℚ)).isUnit_Δ.ne_zero
  rw [oddFreyCurve_Δ_of_sq_add_eq_pow hQ] at hΔ_ne
  have hd_ne : (d : ℚ) ≠ 0 := fun h0 ↦ hΔ_ne (by rw [h0, mul_zero, zero_mul])
  have hyp_ne : (y : ℚ) ^ (2 * p) ≠ 0 := fun h0 ↦ hΔ_ne (by rw [h0, mul_zero])
  rw [WeierstrassCurve.j_eq, oddFreyCurve_Δ_of_sq_add_eq_pow hQ, oddFreyCurve_c₄]
  field_simp
  ring

/-- Over $\mathbb{Q}$, `evenFreyCurve` is elliptic whenever $d \neq 0$ and $v \neq 0$. -/
theorem isElliptic_evenFreyCurve_rat {u v d : ℤ} (hrel : (4 * u + 1) ^ 2 + d = 64 * v)
    (hd : d ≠ 0) (hv : v ≠ 0) : (evenFreyCurve (u : ℚ) (v : ℚ)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have hQ : (4 * (u : ℚ) + 1) ^ 2 + (d : ℚ) = 64 * (v : ℚ) := by exact_mod_cast hrel
  rw [evenFreyCurve_Δ_of_sq_add_eq hQ]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (Int.cast_ne_zero.mpr hv)))
    (Int.cast_ne_zero.mpr hd)

/-- Rational $j$-invariant equality between `oddFreyCurve (4 u + 1) d` and `evenFreyCurve u v`. -/
theorem oddFreyCurve_j_eq_evenFreyCurve_j {u v d : ℤ} (hrel : (4 * u + 1) ^ 2 + d = 64 * v)
    [(oddFreyCurve ((4 * u + 1 : ℤ) : ℚ) (d : ℚ)).IsElliptic]
    [(evenFreyCurve (u : ℚ) (v : ℚ)).IsElliptic] :
    (oddFreyCurve ((4 * u + 1 : ℤ) : ℚ) (d : ℚ)).j = (evenFreyCurve (u : ℚ) (v : ℚ)).j := by
  have hQ : (4 * (u : ℚ) + 1) ^ 2 + (d : ℚ) = 64 * (v : ℚ) := by exact_mod_cast hrel
  have hscale := oddFreyCurve_twist_scaling_evenFreyCurve hQ
  have hcast : ((4 * u + 1 : ℤ) : ℚ) = 4 * (u : ℚ) + 1 := by
    push_cast
    ring
  have hΔ_even := (evenFreyCurve (u : ℚ) (v : ℚ)).isUnit_Δ.ne_zero
  rw [WeierstrassCurve.j_eq, WeierstrassCurve.j_eq, hcast, hscale.1, hscale.2.2]
  field_simp
  ring

/-- Exact integer quotients $c_4 / 16 = x^2 - 3 d$ and $\Delta / 64 = -d (x^2 + d)^2$. -/
theorem oddFreyCurve_c₄_and_Δ_div (x d : ℤ) :
    (oddFreyCurve x d).c₄ / 16 = x ^ 2 - 3 * d ∧
      (oddFreyCurve x d).Δ / 64 = -d * (x ^ 2 + d) ^ 2 := by
  refine ⟨by rw [oddFreyCurve_c₄, Int.mul_ediv_cancel_left _ (by decide)], ?_⟩
  rw [show (oddFreyCurve x d).Δ = 64 * (-d * (x ^ 2 + d) ^ 2) by
    rw [oddFreyCurve_Δ]
    ring, Int.mul_ediv_cancel_left _ (by decide)]

/-- Helper: an odd prime $r \neq 2$ never divides $2^k$ in $\mathbb{Z}$. -/
private lemma not_odd_prime_dvd_two_pow {r : ℕ} (hr : Nat.Prime r) (hr2 : r ≠ 2) (k : ℕ) :
    ¬ (r : ℤ) ∣ (2 : ℤ) ^ k := fun hpow ↦ by
  rcases (Nat.dvd_prime Nat.prime_two).mp
    (Int.ofNat_dvd.mp ((Nat.prime_iff_prime_int.mp hr).dvd_of_dvd_pow hpow)) with rfl | rfl
  · exact Nat.not_prime_one hr
  · exact hr2 rfl

/-- Semistability outside $\{2, q\}$: no odd prime $r \nmid q$ divides both $(c_4 / 16)$ and
$(\Delta / 64)$ for `oddFreyCurve x (q ^ α)`. -/
theorem not_dvd_c₄_div_sixteen_and_Δ_div_sixtyFour_outside_two_q {x : ℤ} {q α r : ℕ}
    (hr : Nat.Prime r) (hr2 : r ≠ 2) (hrq : ¬ (r : ℤ) ∣ (q : ℤ)) :
    ¬ ((r : ℤ) ∣ (oddFreyCurve x ((q : ℤ) ^ α)).c₄ / 16 ∧
        (r : ℤ) ∣ (oddFreyCurve x ((q : ℤ) ^ α)).Δ / 64) := by
  rintro ⟨hc4, hΔ⟩
  rw [(oddFreyCurve_c₄_and_Δ_div x ((q : ℤ) ^ α)).1] at hc4
  rw [(oddFreyCurve_c₄_and_Δ_div x ((q : ℤ) ^ α)).2] at hΔ
  have hr_int : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  have hr_not_qpow : ¬ (r : ℤ) ∣ (q : ℤ) ^ α := fun hqp ↦ hrq (hr_int.dvd_of_dvd_pow hqp)
  have hdvd_neg : (r : ℤ) ∣ (q : ℤ) ^ α * (x ^ 2 + (q : ℤ) ^ α) ^ 2 := by
    simpa [neg_mul] using hΔ.neg_right
  have hdvd_sum : (r : ℤ) ∣ x ^ 2 + (q : ℤ) ^ α :=
    hr_int.dvd_of_dvd_pow ((hr_int.dvd_or_dvd hdvd_neg).resolve_left hr_not_qpow)
  have hdvd_four_q : (r : ℤ) ∣ (2 : ℤ) ^ 2 * (q : ℤ) ^ α := by
    rw [show (2 : ℤ) ^ 2 * (q : ℤ) ^ α = (x ^ 2 + (q : ℤ) ^ α) - (x ^ 2 - 3 * (q : ℤ) ^ α) by ring]
    exact dvd_sub hdvd_sum hc4
  exact not_odd_prime_dvd_two_pow hr hr2 2
    ((hr_int.dvd_or_dvd hdvd_four_q).resolve_right hr_not_qpow)

/-- Full odd-prime semistability for `oddFreyCurve`: if $\gcd(x, q^\alpha) = 1$ and $1 \le \alpha$,
any prime $r$ dividing both $(c_4 / 16)$ and $(\Delta / 64)$ equals $2$. -/
theorem eq_two_of_prime_dvd_c₄_div_sixteen_and_Δ_div_sixtyFour {x : ℤ} {q α r : ℕ}
    (hcop : IsCoprime x ((q : ℤ) ^ α)) (hα : 1 ≤ α) (hr : Nat.Prime r)
    (hc4 : (r : ℤ) ∣ (oddFreyCurve x ((q : ℤ) ^ α)).c₄ / 16)
    (hΔ : (r : ℤ) ∣ (oddFreyCurve x ((q : ℤ) ^ α)).Δ / 64) : r = 2 := by
  by_contra hr2
  by_cases hrq : (r : ℤ) ∣ (q : ℤ)
  · rw [(oddFreyCurve_c₄_and_Δ_div x ((q : ℤ) ^ α)).1] at hc4
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hα
    have hr_qpow : (r : ℤ) ∣ (q : ℤ) ^ (1 + m) :=
      (pow_add (q : ℤ) 1 m).symm ▸ dvd_mul_of_dvd_left (by simpa using hrq) ((q : ℤ) ^ m)
    have hr_x2 : (r : ℤ) ∣ x ^ 2 := by
      rw [show x ^ 2 = (x ^ 2 - 3 * (q : ℤ) ^ (1 + m)) + 3 * (q : ℤ) ^ (1 + m) by ring]
      exact dvd_add hc4 (dvd_mul_of_dvd_right hr_qpow 3)
    rcases hcop with ⟨a, b, hab⟩
    rcases (Nat.prime_iff_prime_int.mp hr).dvd_of_dvd_pow hr_x2 with ⟨cx, rfl⟩
    rcases hr_qpow with ⟨cq, hcq⟩
    rw [hcq] at hab
    have hunit : (r : ℤ) ∣ 1 := ⟨a * cx + b * cq, by linear_combination -hab⟩
    exact hr.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd.mp hunit))
  · exact not_dvd_c₄_div_sixteen_and_Δ_div_sixtyFour_outside_two_q hr hr2 hrq ⟨hc4, hΔ⟩

/-- Global Tate minimality of `evenFreyCurve`: when $(4 u + 1)^2 + q^\alpha = 64 v$,
$\gcd(4 u + 1, q^\alpha) = 1$, and $1 \le \alpha$, $c_4$ and $\Delta$ are coprime over $\mathbb{Z}$.
-/
theorem isCoprime_c₄_Δ_evenFreyCurve {u v : ℤ} {q α : ℕ}
    (hrel : (4 * u + 1) ^ 2 + (q : ℤ) ^ α = 64 * v)
    (hcop : IsCoprime (4 * u + 1) ((q : ℤ) ^ α)) (hα : 1 ≤ α) :
    IsCoprime (evenFreyCurve u v).c₄ (evenFreyCurve u v).Δ := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hscale := oddFreyCurve_twist_scaling_evenFreyCurve hrel
  have hr_c4 : (r : ℤ) ∣ (evenFreyCurve u v).c₄ :=
    (Int.ofNat_dvd_left.mpr hr_dvd).trans (Int.gcd_dvd_left _ _)
  have hr_Δ : (r : ℤ) ∣ (evenFreyCurve u v).Δ :=
    (Int.ofNat_dvd_left.mpr hr_dvd).trans (Int.gcd_dvd_right _ _)
  have hc4_odd : (r : ℤ) ∣ (oddFreyCurve (4 * u + 1) ((q : ℤ) ^ α)).c₄ / 16 := by
    rw [hscale.1, show (64 : ℤ) * (evenFreyCurve u v).c₄ = 16 * (4 * (evenFreyCurve u v).c₄) by
      ring, Int.mul_ediv_cancel_left _ (by decide)]
    exact dvd_mul_of_dvd_right hr_c4 4
  have hΔ_odd : (r : ℤ) ∣ (oddFreyCurve (4 * u + 1) ((q : ℤ) ^ α)).Δ / 64 := by
    rw [hscale.2.2,
      show (262144 : ℤ) * (evenFreyCurve u v).Δ = 64 * (4096 * (evenFreyCurve u v).Δ) by ring,
      Int.mul_ediv_cancel_left _ (by decide)]
    exact dvd_mul_of_dvd_right hr_Δ 4096
  have hr2 := eq_two_of_prime_dvd_c₄_div_sixteen_and_Δ_div_sixtyFour hcop hα hr_prime hc4_odd hΔ_odd
  rw [hr2, evenFreyCurve_c₄] at hr_c4
  rcases hr_c4 with ⟨k, hk⟩
  have hodd_eq : 2 * (8 * (u * u) + 4 * u - 24 * v - k) = -1 := by linear_combination hk
  omega

/-- Helper: `padicValInt` is invariant under negation and scales multiplicatively on powers. -/
private lemma padicValInt_neg_and_pow (r : ℕ) [Fact r.Prime] (z : ℤ) (k : ℕ) :
    padicValInt r (-z) = padicValInt r z ∧ padicValInt r (z ^ k) = k * padicValInt r z := by
  refine ⟨?_, ?_⟩
  · have hrat : padicValRat r (-z : ℚ) = padicValRat r (z : ℚ) := padicValRat.neg (z : ℚ)
    rw [← Int.cast_neg, padicValRat.of_int, padicValRat.of_int] at hrat
    exact Int.ofNat.inj hrat
  · have hrat : padicValRat r ((z : ℚ) ^ k) = k * padicValRat r (z : ℚ) := padicValRat.pow (z : ℚ)
    rw [← Int.cast_pow, padicValRat.of_int, padicValRat.of_int] at hrat
    exact_mod_cast hrat

/-- Exact formula and $p$-divisibility of $v_r(\Delta(E^{\mathrm{odd}}))$ away from $\{2, q\}$. -/
theorem padicValInt_oddFreyCurve_Δ_eq_and_dvd {x y : ℤ} {q α p r : ℕ} [Fact r.Prime]
    (hsol : x ^ 2 + (q : ℤ) ^ α = y ^ p) (hy : y ≠ 0) (hr2 : r ≠ 2)
    (hrq : ¬ (r : ℤ) ∣ (q : ℤ) ^ α) :
    padicValInt r (oddFreyCurve x ((q : ℤ) ^ α)).Δ = 2 * p * padicValInt r y ∧
      p ∣ padicValInt r (oddFreyCurve x ((q : ℤ) ^ α)).Δ := by
  have hr_not_64 : ¬ (r : ℤ) ∣ 64 := by simpa using not_odd_prime_dvd_two_pow Fact.out hr2 6
  have hq_ne : (q : ℤ) ^ α ≠ 0 := fun h0 ↦ hrq (h0 ▸ dvd_zero (r : ℤ))
  have heq : padicValInt r (oddFreyCurve x ((q : ℤ) ^ α)).Δ = 2 * p * padicValInt r y := by
    rw [oddFreyCurve_Δ_of_sq_add_eq_pow hsol,
      show -64 * (q : ℤ) ^ α * y ^ (2 * p) = -(64 * (q : ℤ) ^ α * y ^ (2 * p)) by ring,
      (padicValInt_neg_and_pow r _ 0).1,
      padicValInt.mul (mul_ne_zero (by decide) hq_ne) (pow_ne_zero (2 * p) hy),
      padicValInt.mul (by decide) hq_ne, padicValInt.eq_zero_of_not_dvd hr_not_64,
      padicValInt.eq_zero_of_not_dvd hrq, (padicValInt_neg_and_pow r y (2 * p)).2]
    omega
  exact ⟨heq, heq ▸ ⟨2 * padicValInt r y, by ring⟩⟩

/-- Exact formula and $p$-divisibility of $v_r(\Delta(E^{\mathrm{even}}))$ away from $\{2, q\}$. -/
theorem padicValInt_evenFreyCurve_Δ_eq_and_dvd {u v y : ℤ} {q α p r : ℕ} [Fact r.Prime]
    (hrel : (4 * u + 1) ^ 2 + (q : ℤ) ^ α = 64 * v) (hy_pow : y ^ p = 64 * v) (hy : y ≠ 0)
    (hr2 : r ≠ 2) (hrq : ¬ (r : ℤ) ∣ (q : ℤ) ^ α) :
    padicValInt r (evenFreyCurve u v).Δ = 2 * p * padicValInt r y ∧
      p ∣ padicValInt r (evenFreyCurve u v).Δ := by
  have hr_not_pow18 : ¬ (r : ℤ) ∣ 262144 := by simpa using not_odd_prime_dvd_two_pow Fact.out hr2 18
  have hsol : (4 * u + 1) ^ 2 + (q : ℤ) ^ α = y ^ p := hrel.trans hy_pow.symm
  have hq_ne : (q : ℤ) ^ α ≠ 0 := fun h0 ↦ hrq (h0 ▸ dvd_zero (r : ℤ))
  have hscale := (oddFreyCurve_twist_scaling_evenFreyCurve hrel).2.2
  have hΔ_odd_ne : (oddFreyCurve (4 * u + 1) ((q : ℤ) ^ α)).Δ ≠ 0 := by
    rw [oddFreyCurve_Δ_of_sq_add_eq_pow hsol]
    exact mul_ne_zero (mul_ne_zero (by decide) hq_ne) (pow_ne_zero (2 * p) hy)
  have hΔ_even_ne : (evenFreyCurve u v).Δ ≠ 0 := fun h0 ↦ hΔ_odd_ne (by rw [hscale, h0, mul_zero])
  have hval_odd := (padicValInt_oddFreyCurve_Δ_eq_and_dvd hsol hy hr2 hrq).1
  rw [hscale, padicValInt.mul (by decide) hΔ_even_ne,
    padicValInt.eq_zero_of_not_dvd hr_not_pow18, zero_add] at hval_odd
  exact ⟨hval_odd, hval_odd ▸ ⟨2 * padicValInt r y, by ring⟩⟩

/-- Exact $2$-adic valuation shift $v_2(\Delta(E^{\mathrm{even}})) + 12 = 2 p \cdot v_2(y)$. -/
theorem padicValInt_two_evenFreyCurve_Δ_add_twelve {u v y : ℤ} {q α p : ℕ} (hq : Odd q)
    (hrel : (4 * u + 1) ^ 2 + (q : ℤ) ^ α = 64 * v) (hy_pow : y ^ p = 64 * v) (hy : y ≠ 0) :
    padicValInt 2 (evenFreyCurve u v).Δ + 12 = 2 * p * padicValInt 2 y := by
  have hnot2_q : ¬ (2 : ℤ) ∣ (q : ℤ) ^ α := fun h2q ↦ by
    have h2 : 2 ∣ q := Int.ofNat_dvd.mp (Int.prime_two.dvd_of_dvd_pow h2q)
    rcases hq with ⟨k, rfl⟩
    omega
  have hq_ne : (q : ℤ) ^ α ≠ 0 := fun h0 ↦ hnot2_q (h0 ▸ dvd_zero 2)
  have hv_ne : v ≠ 0 := fun hv0 ↦ pow_ne_zero p hy (by rw [hy_pow, hv0, mul_zero])
  have h2_val : padicValInt 2 2 = 1 := by simpa using padicValInt.self (by decide : 1 < 2)
  have h64_val : padicValInt 2 (4096 : ℤ) = 12 := by
    rw [show (4096 : ℤ) = (2 : ℤ) ^ 12 by decide, (padicValInt_neg_and_pow 2 2 12).2, h2_val,
      mul_one]
  have hid : 4096 * (evenFreyCurve u v).Δ = -((q : ℤ) ^ α * y ^ (2 * p)) := by
    rw [evenFreyCurve_Δ_of_sq_add_eq hrel]
    have hyp2 : (64 * v) ^ 2 = y ^ (2 * p) := by rw [← hy_pow, pow_mul']
    linear_combination -(q : ℤ) ^ α * hyp2
  have hΔ_ne : (evenFreyCurve u v).Δ ≠ 0 := by
    rw [evenFreyCurve_Δ_of_sq_add_eq hrel]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hv_ne)) hq_ne
  have hval := congrArg (padicValInt 2) hid
  rw [padicValInt.mul (by decide) hΔ_ne, h64_val, add_comm, (padicValInt_neg_and_pow 2 _ 0).1,
    padicValInt.mul hq_ne (pow_ne_zero (2 * p) hy), padicValInt.eq_zero_of_not_dvd hnot2_q,
    zero_add, (padicValInt_neg_and_pow 2 y (2 * p)).2] at hval
  exact hval

/-! ### 3. Finite-Field Frobenius Trace, Character Sums, Twists, Singular Fibers, and 2-Torsion -/

/-- Affine $\mathbb{F}_\ell$-rational points on $Y^2 = X^3 + 2 \bar{x} X^2 + \overline{y^p} X$. -/
def freyAffinePoints (l : ℕ) [Fact (Nat.Prime l)] (xBar yPowBar : ZMod l) :
    Finset (ZMod l × ZMod l) :=
  Finset.univ.filter fun P ↦ P.2 ^ 2 = P.1 ^ 3 + 2 * xBar * P.1 ^ 2 + yPowBar * P.1

/-- Membership characterization for `freyAffinePoints`. -/
@[scoped simp]
theorem mem_freyAffinePoints {l : ℕ} [Fact (Nat.Prime l)] {xBar yPowBar : ZMod l}
    {P : ZMod l × ZMod l} :
    P ∈ freyAffinePoints l xBar yPowBar ↔
      P.2 ^ 2 = P.1 ^ 3 + 2 * xBar * P.1 ^ 2 + yPowBar * P.1 := by simp [freyAffinePoints]

/-- The $2$-torsion point $(0, 0)$ belongs to `freyAffinePoints` for all parameters. -/
@[scoped simp]
theorem zero_mem_freyAffinePoints (l : ℕ) [Fact (Nat.Prime l)] (xBar yPowBar : ZMod l) :
    (0, 0) ∈ freyAffinePoints l xBar yPowBar := by simp

/-- Projective $\mathbb{F}_\ell$-rational point count (affine points plus $\infty$). -/
def freyPointCount (l : ℕ) [Fact (Nat.Prime l)] (xBar yPowBar : ZMod l) : ℕ :=
  (freyAffinePoints l xBar yPowBar).card + 1

/-- Exact Frobenius trace $a_\ell = \ell - \# E_{\mathrm{aff}}(\mathbb{F}_\ell)$ over `ZMod l`. -/
def freyTrace (l : ℕ) [Fact (Nat.Prime l)] (xBar yPowBar : ZMod l) : ℤ :=
  (l : ℤ) - (freyAffinePoints l xBar yPowBar).card

/-- Lower bounds $1 \le \# E_{\mathrm{aff}}$ and $2 \le \# E(\mathbb{F}_\ell)$ from $(0, 0)$. -/
theorem one_le_card_and_two_le_freyPointCount (l : ℕ) [Fact (Nat.Prime l)] (xBar yPowBar : ZMod l) :
    1 ≤ (freyAffinePoints l xBar yPowBar).card ∧ 2 ≤ freyPointCount l xBar yPowBar := by
  have h1 : 1 ≤ (freyAffinePoints l xBar yPowBar).card :=
    Finset.card_pos.mpr ⟨(0, 0), zero_mem_freyAffinePoints l xBar yPowBar⟩
  rw [freyPointCount]
  exact ⟨h1, by omega⟩

/-- Fundamental identity $a_\ell + \# E(\mathbb{F}_\ell) = \ell + 1$. -/
@[scoped simp]
theorem freyTrace_add_freyPointCount (l : ℕ) [Fact (Nat.Prime l)] (xBar yPowBar : ZMod l) :
    freyTrace l xBar yPowBar + freyPointCount l xBar yPowBar = (l : ℤ) + 1 := by
  rw [freyTrace, freyPointCount]
  push_cast
  ring

/-- Fiberwise decomposition of `freyAffinePoints` over the $X$-coordinate. -/
private lemma card_freyAffinePoints_eq_sum_fibers (l : ℕ) [Fact (Nat.Prime l)]
    (xBar yPowBar : ZMod l) :
    (freyAffinePoints l xBar yPowBar).card =
      ∑ x : ZMod l,
        (Finset.univ.filter fun y : ZMod l ↦
          y ^ 2 = x ^ 3 + 2 * xBar * x ^ 2 + yPowBar * x).card := by
  have hprod : freyAffinePoints l xBar yPowBar =
      Finset.univ.biUnion fun x : ZMod l ↦
        (Finset.univ.filter fun y : ZMod l ↦
          y ^ 2 = x ^ 3 + 2 * xBar * x ^ 2 + yPowBar * x).map
          ⟨fun y ↦ (x, y), fun y₁ y₂ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨x, y⟩
    simp only [freyAffinePoints, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_map]
    refine ⟨fun h ↦ ⟨x, y, h, rfl⟩, ?_⟩
    rintro ⟨a, b, hb, hab⟩
    cases hab
    exact hb
  rw [hprod, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun x _ ↦ Finset.card_map _
  · intro x₁ _ x₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro P hP₁ hP₂
    rcases Finset.mem_map.mp hP₁ with ⟨y₁, _, rfl⟩
    rcases Finset.mem_map.mp hP₂ with ⟨y₂, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

/-- Elementary upper bound $\# E(\mathbb{F}_\ell) \le 2 \ell$ for every prime $\ell$. -/
theorem freyPointCount_le_two_mul (l : ℕ) [Fact (Nat.Prime l)] (xBar yPowBar : ZMod l) :
    freyPointCount l xBar yPowBar ≤ 2 * l := by
  rw [freyPointCount, card_freyAffinePoints_eq_sum_fibers]
  have hzero_fiber : (Finset.univ.filter fun y : ZMod l ↦
      y ^ 2 = (0 : ZMod l) ^ 3 + 2 * xBar * (0 : ZMod l) ^ 2 + yPowBar * 0) = {0} := by
    ext y
    simp
  have hle_two : ∀ x : ZMod l, (Finset.univ.filter fun y : ZMod l ↦
      y ^ 2 = x ^ 3 + 2 * xBar * x ^ 2 + yPowBar * x).card ≤ 2 := fun x ↦ by
    set S := Finset.univ.filter fun y : ZMod l ↦ y ^ 2 = x ^ 3 + 2 * xBar * x ^ 2 + yPowBar * x
    by_cases hS : S.Nonempty
    · rcases hS with ⟨y₀, hy₀⟩
      have hsub : S ⊆ {y₀, -y₀} := fun y hy ↦ by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp
            (((Finset.mem_filter.mp hy).2).trans (Finset.mem_filter.mp hy₀).2.symm) with rfl | rfl
        · simp
        · simp
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le y₀ {-y₀})
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod l)), hzero_fiber,
    Finset.card_singleton]
  have hsum_le : (∑ x ∈ Finset.univ.erase (0 : ZMod l), (Finset.univ.filter fun y : ZMod l ↦
      y ^ 2 = x ^ 3 + 2 * xBar * x ^ 2 + yPowBar * x).card) ≤
      (Finset.univ.erase (0 : ZMod l)).card * 2 := by
    refine (Finset.sum_le_sum fun x _ ↦ hle_two x).trans ?_
    simp
  have herase_add : (Finset.univ.erase (0 : ZMod l)).card + 1 = l := by
    simpa [ZMod.card] using Finset.card_erase_add_one (Finset.mem_univ (0 : ZMod l))
  omega

/-- Elementary trace bounds $|a_\ell| \le \ell - 1$ and $|a_\ell| \le \ell$ for prime $\ell$. -/
theorem abs_freyTrace_le (l : ℕ) [Fact (Nat.Prime l)] (xBar yPowBar : ZMod l) :
    |freyTrace l xBar yPowBar| ≤ (l : ℤ) - 1 ∧ |freyTrace l xBar yPowBar| ≤ (l : ℤ) := by
  have hlow := (one_le_card_and_two_le_freyPointCount l xBar yPowBar).1
  have hhigh := freyPointCount_le_two_mul l xBar yPowBar
  rw [freyPointCount] at hhigh
  have hsub1 : |freyTrace l xBar yPowBar| ≤ (l : ℤ) - 1 := by
    rw [abs_le, freyTrace]
    exact ⟨by omega, by omega⟩
  exact ⟨hsub1, hsub1.trans (by omega)⟩

/-- Character-sum formula $a_\ell = -\sum_x \chi_\ell(x^3 + 2 \bar{x} x^2 + \overline{y^p} x)$
at any odd prime $\ell \neq 2$. -/
theorem freyTrace_eq_neg_sum_quadraticChar {l : ℕ} [Fact (Nat.Prime l)] (hl : l ≠ 2)
    (xBar yPowBar : ZMod l) :
    freyTrace l xBar yPowBar =
      -∑ x : ZMod l, quadraticChar (ZMod l) (x ^ 3 + 2 * xBar * x ^ 2 + yPowBar * x) := by
  have hchar : ringChar (ZMod l) ≠ 2 := (ZMod.ringChar_zmod_n l).symm ▸ hl
  have hterm : ∀ x : ZMod l, ((Finset.univ.filter fun y : ZMod l ↦
      y ^ 2 = x ^ 3 + 2 * xBar * x ^ 2 + yPowBar * x).card : ℤ) =
      quadraticChar (ZMod l) (x ^ 3 + 2 * xBar * x ^ 2 + yPowBar * x) + 1 := fun x ↦ by
    have hset : (Finset.univ.filter fun y : ZMod l ↦
          y ^ 2 = x ^ 3 + 2 * xBar * x ^ 2 + yPowBar * x) =
        {y : ZMod l | y ^ 2 = x ^ 3 + 2 * xBar * x ^ 2 + yPowBar * x}.toFinset := by
      ext y
      simp
    rw [hset]
    exact quadraticChar_card_sqrts hchar (x ^ 3 + 2 * xBar * x ^ 2 + yPowBar * x)
  rw [freyTrace, card_freyAffinePoints_eq_sum_fibers, Nat.cast_sum,
    Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_add_distrib]
  simp [ZMod.card]

/-- Fast Euler-power representation of `freyTrace` for odd primes $\ell \neq 2$. -/
theorem freyTrace_eq_neg_sum_euler {l : ℕ} [Fact (Nat.Prime l)] (hl : l ≠ 2)
    (xBar yPowBar : ZMod l) :
    freyTrace l xBar yPowBar =
      -∑ x : ZMod l,
        if x ^ 3 + 2 * xBar * x ^ 2 + yPowBar * x = 0 then (0 : ℤ)
        else if (x ^ 3 + 2 * xBar * x ^ 2 + yPowBar * x) ^ (l / 2) = 1 then 1 else -1 := by
  have hchar : ringChar (ZMod l) ≠ 2 := (ZMod.ringChar_zmod_n l).symm ▸ hl
  rw [freyTrace_eq_neg_sum_quadraticChar hl]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  set rhs := x ^ 3 + 2 * xBar * x ^ 2 + yPowBar * x
  by_cases hrhs : rhs = 0
  · simp [hrhs]
  · simp only [hrhs, ↓reduceIte, quadraticChar_eq_pow_of_char_ne_two hchar hrhs, ZMod.card]

/-- General quadratic twist law for `freyTrace` over $\mathbb{F}_\ell$ ($\ell \neq 2$). -/
theorem freyTrace_units_twist {l : ℕ} [Fact (Nat.Prime l)] (hl : l ≠ 2) (d : (ZMod l)ˣ)
    (xBar yPowBar : ZMod l) :
    freyTrace l ((d : ZMod l) * xBar) ((d : ZMod l) ^ 2 * yPowBar) =
      quadraticChar (ZMod l) (d : ZMod l) * freyTrace l xBar yPowBar := by
  rw [freyTrace_eq_neg_sum_quadraticChar hl, freyTrace_eq_neg_sum_quadraticChar hl]
  have hbij : (∑ z : ZMod l, quadraticChar (ZMod l)
        (z ^ 3 + 2 * ((d : ZMod l) * xBar) * z ^ 2 + ((d : ZMod l) ^ 2 * yPowBar) * z)) =
      ∑ x : ZMod l, quadraticChar (ZMod l)
        (((d : ZMod l) * x) ^ 3 + 2 * ((d : ZMod l) * xBar) * ((d : ZMod l) * x) ^ 2 +
          ((d : ZMod l) ^ 2 * yPowBar) * ((d : ZMod l) * x)) :=
    (Equiv.sum_comp (Units.mulLeft d) fun z : ZMod l ↦ quadraticChar (ZMod l)
      (z ^ 3 + 2 * ((d : ZMod l) * xBar) * z ^ 2 + ((d : ZMod l) ^ 2 * yPowBar) * z)).symm
  have hd_cube : quadraticChar (ZMod l) ((d : ZMod l) ^ 3) = quadraticChar (ZMod l) (d : ZMod l) :=
    by rw [show (d : ZMod l) ^ 3 = (d : ZMod l) ^ 2 * (d : ZMod l) by ring, map_mul,
      quadraticChar_sq_one' (Units.ne_zero d), one_mul]
  have hterm : (∑ x : ZMod l, quadraticChar (ZMod l)
        (((d : ZMod l) * x) ^ 3 + 2 * ((d : ZMod l) * xBar) * ((d : ZMod l) * x) ^ 2 +
          ((d : ZMod l) ^ 2 * yPowBar) * ((d : ZMod l) * x))) =
      quadraticChar (ZMod l) (d : ZMod l) *
        ∑ x : ZMod l, quadraticChar (ZMod l) (x ^ 3 + 2 * xBar * x ^ 2 + yPowBar * x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show ((d : ZMod l) * x) ^ 3 + 2 * ((d : ZMod l) * xBar) * ((d : ZMod l) * x) ^ 2 +
          ((d : ZMod l) ^ 2 * yPowBar) * ((d : ZMod l) * x) =
        (d : ZMod l) ^ 3 * (x ^ 3 + 2 * xBar * x ^ 2 + yPowBar * x) by ring, map_mul, hd_cube]
  rw [hbij, hterm]
  ring

/-- Quartic-unit scaling invariance of `freyTrace` for every prime $\ell$. -/
@[scoped simp]
theorem freyTrace_units_sq_pow_four (l : ℕ) [Fact (Nat.Prime l)] (u : (ZMod l)ˣ)
    (xBar yPowBar : ZMod l) :
    freyTrace l ((u : ZMod l) ^ 2 * xBar) ((u : ZMod l) ^ 4 * yPowBar) =
      freyTrace l xBar yPowBar := by
  rcases eq_or_ne l 2 with rfl | hl
  · have hu1 : (u : ZMod 2) = 1 := by simpa using ZMod.pow_card_sub_one_eq_one (Units.ne_zero u)
    rw [hu1, one_pow, one_pow, one_mul, one_mul]
  · have htw := freyTrace_units_twist hl (u ^ 2) xBar yPowBar
    rw [Units.val_pow_eq_pow_val, show ((u : ZMod l) ^ 2) ^ 2 = (u : ZMod l) ^ 4 by ring,
      quadraticChar_sq_one' (Units.ne_zero u), one_mul] at htw
    exact htw

/-- Quartic-unit scaling invariance of `(freyAffinePoints l xBar yPowBar).card`. -/
theorem card_freyAffinePoints_units_sq_pow_four (l : ℕ) [Fact (Nat.Prime l)] (u : (ZMod l)ˣ)
    (xBar yPowBar : ZMod l) :
    (freyAffinePoints l ((u : ZMod l) ^ 2 * xBar) ((u : ZMod l) ^ 4 * yPowBar)).card =
      (freyAffinePoints l xBar yPowBar).card := by
  have htr := freyTrace_units_sq_pow_four l u xBar yPowBar
  unfold freyTrace at htr
  omega

/-- Negation quadratic twist law: negating $\bar{x}$ multiplies `freyTrace` by $\chi_\ell(-1)$. -/
theorem freyTrace_neg_left {l : ℕ} [Fact (Nat.Prime l)] (hl : l ≠ 2) (xBar yPowBar : ZMod l) :
    freyTrace l (-xBar) yPowBar = quadraticChar (ZMod l) (-1) * freyTrace l xBar yPowBar := by
  simpa using freyTrace_units_twist hl (-1 : (ZMod l)ˣ) xBar yPowBar

/-- When $\ell \equiv 1 \pmod 4$, `freyTrace` is invariant under $\bar{x} \mapsto -\bar{x}$. -/
theorem freyTrace_neg_left_of_mod_four_eq_one {l : ℕ} [Fact (Nat.Prime l)] (hl1 : l % 4 = 1)
    (xBar yPowBar : ZMod l) : freyTrace l (-xBar) yPowBar = freyTrace l xBar yPowBar := by
  have hl2 : l ≠ 2 := by omega
  have hsq : IsSquare (-1 : ZMod l) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
    omega
  rw [freyTrace_neg_left hl2,
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hsq, one_mul]

/-- When $\ell \equiv 3 \pmod 4$, `freyTrace` negates under $\bar{x} \mapsto -\bar{x}$. -/
theorem freyTrace_neg_left_of_mod_four_eq_three {l : ℕ} [Fact (Nat.Prime l)] (hl3 : l % 4 = 3)
    (xBar yPowBar : ZMod l) : freyTrace l (-xBar) yPowBar = -freyTrace l xBar yPowBar := by
  have hl2 : l ≠ 2 := by omega
  have hnsq : ¬ IsSquare (-1 : ZMod l) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
    omega
  rw [freyTrace_neg_left hl2, quadraticChar_neg_one_iff_not_isSquare.mpr hnsq, neg_one_mul]

/-- CM trace vanishing: when $\ell \equiv 3 \pmod 4$, `freyTrace l 0 yPowBar = 0`. -/
@[scoped simp]
theorem freyTrace_zero_left_of_mod_four_eq_three {l : ℕ} [Fact (Nat.Prime l)] (hl3 : l % 4 = 3)
    (yPowBar : ZMod l) : freyTrace l 0 yPowBar = 0 := by
  have hneg := freyTrace_neg_left_of_mod_four_eq_three hl3 0 yPowBar
  rw [neg_zero] at hneg
  omega

/-- Evaluates $\sum_x \chi_\ell((x - a)^2 (x + b)) = -\chi_\ell(a + b)$ for $\ell \neq 2$. -/
private lemma sum_quadraticChar_sq_mul_linear {l : ℕ} [Fact (Nat.Prime l)] (hl : l ≠ 2)
    (a b : ZMod l) :
    (∑ x : ZMod l, quadraticChar (ZMod l) ((x - a) ^ 2 * (x + b))) =
      -quadraticChar (ZMod l) (a + b) := by
  have hchar : ringChar (ZMod l) ≠ 2 := (ZMod.ringChar_zmod_n l).symm ▸ hl
  have hcomp :
      (∑ x : ZMod l, quadraticChar (ZMod l) (x + b)) = ∑ x : ZMod l, quadraticChar (ZMod l) x :=
    Equiv.sum_comp (Equiv.addRight b) (quadraticChar (ZMod l))
  have hshift : (∑ x : ZMod l, quadraticChar (ZMod l) (x + b)) = 0 :=
    hcomp.trans (quadraticChar_sum_zero hchar)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  have ha0 : quadraticChar (ZMod l) ((a - a) ^ 2 * (a + b)) = 0 := by simp
  have hrest :
      (∑ x ∈ Finset.univ.erase a, quadraticChar (ZMod l) ((x - a) ^ 2 * (x + b))) =
        ∑ x ∈ Finset.univ.erase a, quadraticChar (ZMod l) (x + b) :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [map_mul, quadraticChar_sq_one' (sub_ne_zero.mpr (Finset.ne_of_mem_erase hx)), one_mul]
  have hsum_a := (Finset.add_sum_erase Finset.univ
    (fun x : ZMod l ↦ quadraticChar (ZMod l) (x + b)) (Finset.mem_univ a)).trans hshift
  rw [ha0, zero_add, hrest]
  omega

/-- Singular fiber trace $a_\ell(\bar{x}, 0) = \chi_\ell(2 \bar{x})$ at $\overline{y^p} = 0$. -/
@[scoped simp]
theorem freyTrace_zero_right {l : ℕ} [Fact (Nat.Prime l)] (hl : l ≠ 2) (xBar : ZMod l) :
    freyTrace l xBar 0 = quadraticChar (ZMod l) (2 * xBar) := by
  rw [freyTrace_eq_neg_sum_quadraticChar hl]
  have hrew : (∑ x : ZMod l, quadraticChar (ZMod l) (x ^ 3 + 2 * xBar * x ^ 2 + 0 * x)) =
      ∑ x : ZMod l, quadraticChar (ZMod l) ((x - 0) ^ 2 * (x + 2 * xBar)) :=
    Finset.sum_congr rfl fun x _ ↦ by
      congr 1
      ring
  rw [hrew, sum_quadraticChar_sq_mul_linear hl 0 (2 * xBar), zero_add, neg_neg]

/-- Singular fiber trace $a_\ell(\bar{x}, \bar{x}^2) = \chi_\ell(-\bar{x})$ at $\bar{x}^2$. -/
@[scoped simp]
theorem freyTrace_sq_right {l : ℕ} [Fact (Nat.Prime l)] (hl : l ≠ 2) (xBar : ZMod l) :
    freyTrace l xBar (xBar ^ 2) = quadraticChar (ZMod l) (-xBar) := by
  rw [freyTrace_eq_neg_sum_quadraticChar hl]
  have hrew : (∑ x : ZMod l, quadraticChar (ZMod l) (x ^ 3 + 2 * xBar * x ^ 2 + xBar ^ 2 * x)) =
      ∑ x : ZMod l, quadraticChar (ZMod l) ((x - -xBar) ^ 2 * (x + 0)) :=
    Finset.sum_congr rfl fun x _ ↦ by
      congr 1
      ring
  rw [hrew, sum_quadraticChar_sq_mul_linear hl (-xBar) 0, add_zero, neg_neg]

/-- $2$-torsion parity theorem: for any smooth reduced Frey curve ($\ell \neq 2$,
$\overline{y^p} \neq 0$, $\bar{x}^2 \neq \overline{y^p}$), both `freyTrace` and `freyPointCount`
are even. -/
theorem even_freyTrace_and_freyPointCount_of_smooth {l : ℕ} [Fact (Nat.Prime l)] (hl : l ≠ 2)
    {xBar yPowBar : ZMod l} (hw : yPowBar ≠ 0) (hsmooth : xBar ^ 2 ≠ yPowBar) :
    Even (freyTrace l xBar yPowBar) ∧ Even (freyPointCount l xBar yPowBar) := by
  have hprime : Nat.Prime l := Fact.out
  have hchar2 : (2 : ZMod l) ≠ 0 := fun h20 ↦ by
    rcases (Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 l).mp h20) with rfl | rfl
    · exact Nat.not_prime_one hprime
    · exact hl rfl
  set R : Finset (ZMod l) :=
    Finset.univ.filter fun x ↦ x ^ 3 + 2 * xBar * x ^ 2 + yPowBar * x = 0
  have hmod_sum : (2 : ℤ) ∣
      (∑ x : ZMod l, quadraticChar (ZMod l) (x ^ 3 + 2 * xBar * x ^ 2 + yPowBar * x)) -
        ((l : ℤ) - (R.card : ℤ)) := by
    have hcard_compl : ((Finset.univ \ R).card : ℤ) = (l : ℤ) - (R.card : ℤ) := by
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R)
      have huniv : (Finset.univ : Finset (ZMod l)).card = l := ZMod.card l
      omega
    have h1_eq : ((Finset.univ \ R).card : ℤ) = ∑ x : ZMod l, if x ∈ R then (0 : ℤ) else 1 := by
      have hfilter : Finset.univ \ R = Finset.univ.filter (fun x ↦ x ∉ R) := by
        ext x
        simp
      rw [hfilter, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ R
      · simp [hx]
      · simp [hx]
    rw [← hcard_compl, h1_eq, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun x _ ↦ ?_
    by_cases hx : x ∈ R
    · simp [hx, (Finset.mem_filter.mp hx).2]
    · have hf_ne : x ^ 3 + 2 * xBar * x ^ 2 + yPowBar * x ≠ 0 := fun h0 ↦
        hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h0⟩)
      simp only [hx, ↓reduceIte]
      rcases quadraticChar_dichotomy hf_ne with h1 | hneg1
      · rw [h1]
        decide
      · rw [hneg1]
        decide
  have hR_odd : Odd R.card := by
    by_cases hsq : IsSquare (xBar ^ 2 - yPowBar)
    · rcases hsq with ⟨d, hd⟩
      have hd_sq : d ^ 2 = xBar ^ 2 - yPowBar := by rw [sq, ← hd]
      have hd_ne : d ≠ 0 := fun hd0 ↦ hsmooth (sub_eq_zero.mp (by rw [← hd_sq, hd0, sq, zero_mul]))
      set r₁ : ZMod l := -xBar + d
      set r₂ : ZMod l := -xBar - d
      have hr₁_ne_0 : r₁ ≠ 0 := fun h0 ↦ hw (by
        have hd_eq : d = xBar := eq_of_sub_eq_zero (by linear_combination h0)
        rw [hd_eq] at hd_sq
        linear_combination hd_sq)
      have hr₂_ne_0 : r₂ ≠ 0 := fun h0 ↦ hw (by
        have hd_eq : d = -xBar := eq_of_sub_eq_zero (by linear_combination -h0)
        rw [hd_eq, neg_sq] at hd_sq
        linear_combination hd_sq)
      have hr₁_ne_r₂ : r₁ ≠ r₂ := fun hEq ↦ hd_ne ((mul_eq_zero.mp (show (2 : ZMod l) * d = 0 by
        simp only [r₁, r₂] at hEq
        linear_combination hEq)).resolve_left hchar2)
      have hR_eq : R = {0, r₁, r₂} := by
        ext x
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [show x ^ 3 + 2 * xBar * x ^ 2 + yPowBar * x = x * (x - r₁) * (x - r₂) by
          simp only [r₁, r₂]
          linear_combination x * hd_sq]
        refine ⟨fun h0 ↦ ?_, ?_⟩
        · rcases mul_eq_zero.mp h0 with h12 | h3
          · exact (mul_eq_zero.mp h12).elim Or.inl fun h2 ↦ Or.inr (Or.inl (sub_eq_zero.mp h2))
          · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
        · rintro (rfl | rfl | rfl)
          · ring
          · ring
          · ring
      rw [hR_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · exact ⟨1, rfl⟩
      · simp [hr₁_ne_r₂]
      · simp [hr₁_ne_0.symm, hr₂_ne_0.symm]
    · have hR_eq : R = {0} := by
        ext x
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun h0 ↦ ?_, ?_⟩
        · by_cases hx0 : x = 0
          · exact hx0
          · exfalso
            have hquad : x ^ 2 + 2 * xBar * x + yPowBar = 0 :=
              mul_right_cancel₀ hx0 (by linear_combination h0)
            exact hsq ⟨x + xBar, by
              rw [← sq]
              linear_combination -hquad⟩
        · rintro rfl
          ring
      rw [hR_eq, Finset.card_singleton]
      exact ⟨0, rfl⟩
  rcases hprime.odd_of_ne_two hl with ⟨kl, hkl⟩
  rcases hR_odd with ⟨kr, hkr⟩
  rcases hmod_sum with ⟨m, hm⟩
  have hl_int : (l : ℤ) = 2 * (kl : ℤ) + 1 := by exact_mod_cast hkl
  have hr_int : (R.card : ℤ) = 2 * (kr : ℤ) + 1 := by exact_mod_cast hkr
  have htr_even : Even (freyTrace l xBar yPowBar) := by
    rw [freyTrace_eq_neg_sum_quadraticChar hl]
    exact ⟨-(m + (kl : ℤ) - (kr : ℤ)), by linarith⟩
  rcases htr_even with ⟨kt, hkt⟩
  have hsum := freyTrace_add_freyPointCount l xBar yPowBar
  have hpc2 : (freyPointCount l xBar yPowBar : ℤ) = 2 * ((kl : ℤ) + 1 - kt) := by linarith
  exact ⟨⟨kt, hkt⟩, ⟨freyPointCount l xBar yPowBar / 2, by omega⟩⟩

/-! ### 4. Kraus Prime Filter Carrier and Main Soundness / Exclusion Theorems -/

/-- Predicate expressing that $n$ is an odd prime ($n$ prime and $n \neq 2$). -/
def IsOddPrime (n : ℕ) : Prop := Nat.Prime n ∧ n ≠ 2

/-- Ground positive and negative witnesses for `IsOddPrime`. -/
theorem isOddPrime_three_and_not_two_nine :
    IsOddPrime 3 ∧ ¬ IsOddPrime 2 ∧ ¬ IsOddPrime 9 := by
  unfold IsOddPrime
  decide

/-- Pure-data carrier for a single auxiliary prime filter in Kraus's local sieve. -/
structure KrausPrimeFilter where
  /-- The odd prime exponent $p$ in $x^2 + q^\alpha = y^p$. -/
  expPrime : ℕ
  /-- The auxiliary prime $\ell = 2 k p + 1$ at which Frobenius traces are compared. -/
  auxPrime : ℕ
  /-- The odd prime base $q$ in $x^2 + q^\alpha = y^p$. -/
  oddPrimeQ : ℕ
  /-- Finite set of candidate modular-form Frobenius traces $c_\ell \in \mathbb{Z}$ at $\ell$. -/
  allowedTraces : Finset ℤ

/-- Extensionality for `KrausPrimeFilter`. -/
@[scoped ext]
theorem KrausPrimeFilter.ext {F₁ F₂ : KrausPrimeFilter} (hexp : F₁.expPrime = F₂.expPrime)
    (haux : F₁.auxPrime = F₂.auxPrime) (hq : F₁.oddPrimeQ = F₂.oddPrimeQ)
    (htr : F₁.allowedTraces = F₂.allowedTraces) : F₁ = F₂ := by
  cases F₁
  cases F₂
  congr

/-- Arithmetic admissibility predicate for `KrausPrimeFilter` ($\ell = 2 (k + 1) p + 1 \neq q$). -/
def KrausPrimeFilter.IsAdmissible (F : KrausPrimeFilter) : Prop :=
  IsOddPrime F.expPrime ∧ Nat.Prime F.auxPrime ∧ IsOddPrime F.oddPrimeQ ∧
    F.auxPrime ≠ F.oddPrimeQ ∧ ∃ k : ℕ, F.auxPrime = 2 * (k + 1) * F.expPrime + 1

/-- Every admissible `KrausPrimeFilter` has $\ell \neq 2$ and $\ell \nmid q$ in $\mathbb{Z}$. -/
theorem KrausPrimeFilter.auxPrime_ne_two_and_not_dvd_oddPrimeQ {F : KrausPrimeFilter}
    (hadm : F.IsAdmissible) : F.auxPrime ≠ 2 ∧ ¬ (F.auxPrime : ℤ) ∣ (F.oddPrimeQ : ℤ) := by
  rcases hadm with ⟨⟨hp_prime, _⟩, hl_prime, ⟨hq_prime, _⟩, hl_ne_q, ⟨k, hlk⟩⟩
  have hp_ge2 : 2 ≤ F.expPrime := hp_prime.two_le
  have hge : 5 ≤ F.auxPrime := by nlinarith
  refine ⟨by omega, fun hdvd ↦ ?_⟩
  rcases (Nat.dvd_prime hq_prime).mp (Int.ofNat_dvd.mp hdvd) with h1 | hEq
  · exact hl_prime.ne_one h1
  · exact hl_ne_q hEq

/-- Finite set of $p$-th power residues $\{z^p : z \in \mathbb{F}_\ell\}$ in `ZMod l`. -/
def pthPowerResidues (l p : ℕ) [Fact (Nat.Prime l)] : Finset (ZMod l) :=
  Finset.univ.image fun z : ZMod l ↦ z ^ p

/-- Membership characterization for `pthPowerResidues`. -/
@[scoped simp]
theorem mem_pthPowerResidues {l p : ℕ} [Fact (Nat.Prime l)] {w : ZMod l} :
    w ∈ pthPowerResidues l p ↔ ∃ z : ZMod l, z ^ p = w := by simp [pthPowerResidues]

/-- Every $p$-th power in `ZMod l` belongs to `pthPowerResidues l p`. -/
@[scoped simp]
theorem pow_mem_pthPowerResidues (l p : ℕ) [Fact (Nat.Prime l)] (z : ZMod l) :
    z ^ p ∈ pthPowerResidues l p :=
  Finset.mem_image_of_mem (fun z : ZMod l ↦ z ^ p) (Finset.mem_univ z)

/-- Sophie Germain $p$-th power collapse: when $\ell = 2 p + 1$ is prime with $p > 0$,
`pthPowerResidues l p = {0, 1, -1}`. -/
theorem pthPowerResidues_eq_of_two_mul_add_one {p l : ℕ} [Fact (Nat.Prime l)] (hp : 0 < p)
    (hl : l = 2 * p + 1) : pthPowerResidues l p = {0, 1, -1} := by
  have hl2 : l ≠ 2 := by omega
  ext w
  simp only [mem_pthPowerResidues, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨z, rfl⟩
    by_cases hz : z = 0
    · exact Or.inl (by rw [hz, zero_pow hp.ne'])
    · have hpow : (z ^ p) ^ 2 = 1 := by
        rw [show (z ^ p) ^ 2 = z ^ (2 * p) by ring, show 2 * p = l - 1 by omega]
        exact ZMod.pow_card_sub_one_eq_one hz
      rcases sq_eq_one_iff.mp hpow with h1 | hneg1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr hneg1)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, zero_pow hp.ne'⟩
    · exact ⟨1, one_pow p⟩
    · have hchar : ringChar (ZMod l) ≠ 2 := (ZMod.ringChar_zmod_n l).symm ▸ hl2
      obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' hchar
      have hu_ne : (u : ZMod l) ≠ 0 := Units.ne_zero u
      have hdiv : l / 2 = p := by omega
      refine ⟨(u : ZMod l), ?_⟩
      rcases FiniteField.pow_dichotomy hchar hu_ne with hpos | hneg
      · exfalso
        rw [quadraticChar_eq_pow_of_char_ne_two hchar hu_ne] at hu
        simp only [hpos, ↓reduceIte] at hu
        norm_num at hu
      · rwa [ZMod.card, hdiv] at hneg

/-- Finite cyclic orbit $\{(q \bmod \ell)^m : 0 \le m < \ell\}$ of powers of $q$ in `ZMod l`. -/
def modPrimePowers (l q : ℕ) [Fact (Nat.Prime l)] : Finset (ZMod l) :=
  (Finset.range l).image fun m ↦ (q : ZMod l) ^ m

/-- Fermat's Little Theorem finitization: when $\ell \nmid q$, $(q \bmod \ell)^\alpha$ belongs to
`modPrimePowers l q` for every $\alpha \in \mathbb{N}$. -/
theorem natCast_pow_mem_modPrimePowers {l q : ℕ} [Fact (Nat.Prime l)] (hq : ¬ (l : ℤ) ∣ (q : ℤ))
    (α : ℕ) : (q : ZMod l) ^ α ∈ modPrimePowers l q := by
  have hl_gt1 : 1 < l := (Fact.out : Nat.Prime l).one_lt
  have hq_ne : (q : ZMod l) ≠ 0 := fun h0 ↦
    hq (Int.ofNat_dvd.mpr ((ZMod.natCast_eq_zero_iff q l).mp h0))
  have hflt : (q : ZMod l) ^ (l - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq_ne
  set r := α % (l - 1)
  have hr_lt : r < l := (Nat.mod_lt α (by omega)).trans (by omega)
  rw [modPrimePowers, Finset.mem_image]
  refine ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
  conv_rhs => rw [← Nat.div_add_mod α (l - 1), pow_add, pow_mul, hflt, one_pow, one_mul]

/-- When $q \equiv 1 \pmod \ell$, `modPrimePowers l q` collapses to $\{1\}$. -/
theorem modPrimePowers_eq_singleton_one {l q : ℕ} [Fact (Nat.Prime l)] (hq1 : (q : ZMod l) = 1) :
    modPrimePowers l q = {1} := by
  ext z
  simp only [modPrimePowers, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
  exact ⟨fun ⟨m, _, hm⟩ ↦ by rw [← hm, hq1, one_pow],
    fun hz ↦ ⟨0, (Fact.out : Nat.Prime l).pos, hz ▸ pow_zero _⟩⟩

/-- Reduced Frey smoothness at $\ell$: for $x^2 + q^\alpha = y^p$ with $\ell \neq 2$,
$\ell \nmid q$, and $\ell \nmid y$, the reduced Frey curve over `ZMod l` is elliptic. -/
theorem isElliptic_reduced_oddFreyCurve_of_sq_add_pow_eq_pow {x y : ℤ} {q α p l : ℕ}
    [Fact (Nat.Prime l)] (hsol : x ^ 2 + (q : ℤ) ^ α = y ^ p) (hl2 : l ≠ 2)
    (hq : ¬ (l : ℤ) ∣ (q : ℤ)) (hy : ¬ (l : ℤ) ∣ y) :
    (oddFreyCurve (x : ZMod l) ((y : ZMod l) ^ p - (x : ZMod l) ^ 2)).Δ ≠ 0 ∧
      (oddFreyCurve (x : ZMod l) ((y : ZMod l) ^ p - (x : ZMod l) ^ 2)).IsElliptic := by
  have hl_prime : Nat.Prime l := Fact.out
  have hmod : (x : ZMod l) ^ 2 + (q : ZMod l) ^ α = (y : ZMod l) ^ p := by
    have hcast := congrArg (Int.cast : ℤ → ZMod l) hsol
    push_cast at hcast
    exact hcast
  have hq_ne : (q : ZMod l) ≠ 0 := fun h0 ↦
    hq (Int.ofNat_dvd.mpr ((ZMod.natCast_eq_zero_iff q l).mp h0))
  have hy_ne : (y : ZMod l) ≠ 0 := fun h0 ↦ hy ((ZMod.intCast_zmod_eq_zero_iff_dvd y l).mp h0)
  have h2_ne : (2 : ZMod l) ≠ 0 := fun h20 ↦ by
    rcases (Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 l).mp h20) with rfl | rfl
    · exact Nat.not_prime_one hl_prime
    · exact hl2 rfl
  have hΔ_ne : (oddFreyCurve (x : ZMod l) ((y : ZMod l) ^ p - (x : ZMod l) ^ 2)).Δ ≠ 0 := by
    rw [oddFreyCurve_Δ, sub_eq_of_eq_add' hmod.symm, hmod,
      show (-64 : ZMod l) = -(2 : ZMod l) ^ 6 by ring]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 6 h2_ne)) (pow_ne_zero α hq_ne))
      (pow_ne_zero 2 (pow_ne_zero p hy_ne))
  exact ⟨hΔ_ne, ⟨isUnit_iff_ne_zero.mpr hΔ_ne⟩⟩

/-- Smooth Kraus candidate pairs $(\bar{x}, w) \in \mathbb{F}_\ell^2$ for $(\ell, p, q)$. -/
def krausSmoothPairs (l p q : ℕ) [Fact (Nat.Prime l)] : Finset (ZMod l × ZMod l) :=
  (Finset.univ ×ˢ pthPowerResidues l p).filter fun P ↦
    P.2 ≠ 0 ∧ P.1 ^ 2 ≠ P.2 ∧ P.2 - P.1 ^ 2 ∈ modPrimePowers l q

/-- Realizable smooth Frobenius traces at $(\ell, p, q)$ in Kraus's sieve. -/
def krausSmoothTraces (l p q : ℕ) [Fact (Nat.Prime l)] : Finset ℤ :=
  (krausSmoothPairs l p q).image fun P ↦ freyTrace l P.1 P.2

/-- Singular $w = 0$ ($\ell \mid y$) residue roots $\bar{x} \in \mathbb{F}_\ell$. -/
def krausZeroRoots (l q : ℕ) [Fact (Nat.Prime l)] : Finset (ZMod l) :=
  Finset.univ.filter fun xBar ↦ -xBar ^ 2 ∈ modPrimePowers l q

/-- Membership characterization for `krausSmoothPairs`. -/
@[scoped simp]
theorem mem_krausSmoothPairs {l p q : ℕ} [Fact (Nat.Prime l)] {P : ZMod l × ZMod l} :
    P ∈ krausSmoothPairs l p q ↔
      P.2 ∈ pthPowerResidues l p ∧ P.2 ≠ 0 ∧ P.1 ^ 2 ≠ P.2 ∧
        P.2 - P.1 ^ 2 ∈ modPrimePowers l q := by simp [krausSmoothPairs]

/-- Direct trace compatibility of $(x, y)$ with a `KrausPrimeFilter` $F$. -/
def KrausPrimeFilter.IsDirectCompatible (F : KrausPrimeFilter) (hl : Nat.Prime F.auxPrime)
    (x y : ℤ) : Prop :=
  @freyTrace F.auxPrime ⟨hl⟩ (x : ZMod F.auxPrime) ((y : ZMod F.auxPrime) ^ F.expPrime) ∈
    F.allowedTraces

/-- Full mod-$p$ Ribet/Kraus local trace compatibility at `F.auxPrime` for coefficient $c$. -/
def KrausPrimeFilter.IsModPCompatible (F : KrausPrimeFilter) (hl : Nat.Prime F.auxPrime)
    (c x y : ℤ) : Prop :=
  ((F.auxPrime : ℤ) ∣ y ∧
      ((F.expPrime : ℤ) ∣ c - ((F.auxPrime : ℤ) + 1) ∨
        (F.expPrime : ℤ) ∣ c + ((F.auxPrime : ℤ) + 1))) ∨
    (¬ (F.auxPrime : ℤ) ∣ y ∧
      (F.expPrime : ℤ) ∣
        @freyTrace F.auxPrime ⟨hl⟩ (x : ZMod F.auxPrime)
          ((y : ZMod F.auxPrime) ^ F.expPrime) - c)

/-- Complete solution-obstruction predicate for `KrausPrimeFilter` across all $\alpha, x, y$. -/
def KrausPrimeFilter.EliminatesAllSolutions (F : KrausPrimeFilter) : Prop :=
  ∃ hl : Nat.Prime F.auxPrime, ∀ α : ℕ, ∀ x y : ℤ,
    x ^ 2 + (F.oddPrimeQ : ℤ) ^ α = y ^ F.expPrime →
      (¬ (F.auxPrime : ℤ) ∣ y → ¬ F.IsDirectCompatible hl x y) ∧
        ∀ c ∈ F.allowedTraces, ¬ F.IsModPCompatible hl c x y

/-- **Kraus Sieve Soundness (Good-Reduction Branch)**: if $x^2 + q^\alpha = y^p$ with $\ell \nmid q$
and $\ell \nmid y$, its reduction belongs to `krausSmoothPairs` and `krausSmoothTraces`. -/
theorem mem_krausSmoothTraces_of_sq_add_pow_eq_pow {x y : ℤ} {q α p l : ℕ}
    [Fact (Nat.Prime l)] (hsol : x ^ 2 + (q : ℤ) ^ α = y ^ p) (hq : ¬ (l : ℤ) ∣ (q : ℤ))
    (hy : ¬ (l : ℤ) ∣ y) :
    ((x : ZMod l), (y : ZMod l) ^ p) ∈ krausSmoothPairs l p q ∧
      freyTrace l (x : ZMod l) ((y : ZMod l) ^ p) ∈ krausSmoothTraces l p q := by
  have hmod : (x : ZMod l) ^ 2 + (q : ZMod l) ^ α = (y : ZMod l) ^ p := by
    have hcast := congrArg (Int.cast : ℤ → ZMod l) hsol
    push_cast at hcast
    exact hcast
  have hq_ne : (q : ZMod l) ≠ 0 := fun h0 ↦
    hq (Int.ofNat_dvd.mpr ((ZMod.natCast_eq_zero_iff q l).mp h0))
  have hy_ne : (y : ZMod l) ≠ 0 := fun h0 ↦ hy ((ZMod.intCast_zmod_eq_zero_iff_dvd y l).mp h0)
  have hpair : ((x : ZMod l), (y : ZMod l) ^ p) ∈ krausSmoothPairs l p q := by
    rw [mem_krausSmoothPairs]
    refine ⟨pow_mem_pthPowerResidues l p (y : ZMod l), pow_ne_zero p hy_ne, ?_, ?_⟩
    · intro hEq
      rw [hEq, add_eq_left] at hmod
      exact pow_ne_zero α hq_ne hmod
    · rw [sub_eq_of_eq_add' hmod.symm]
      exact natCast_pow_mem_modPrimePowers hq α
  exact ⟨hpair, Finset.mem_image.mpr ⟨((x : ZMod l), (y : ZMod l) ^ p), hpair, rfl⟩⟩

/-- **Kraus Sieve Soundness (Multiplicative Branch)**: if $x^2 + q^\alpha = y^p$ with $1 \le p$,
$\ell \nmid q$, and $\ell \mid y$, then $(x \bmod \ell) \in \mathrm{krausZeroRoots}\ \ell\ q$. -/
theorem mem_krausZeroRoots_of_sq_add_pow_eq_pow_of_dvd {x y : ℤ} {q α p l : ℕ}
    [Fact (Nat.Prime l)] (hsol : x ^ 2 + (q : ℤ) ^ α = y ^ p) (hp : 1 ≤ p)
    (hq : ¬ (l : ℤ) ∣ (q : ℤ)) (hy : (l : ℤ) ∣ y) : (x : ZMod l) ∈ krausZeroRoots l q := by
  have hy0 : (y : ZMod l) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd y l).mpr hy
  have hmod : (x : ZMod l) ^ 2 + (q : ZMod l) ^ α = 0 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod l) hsol
    push_cast at hcast
    rw [hy0, zero_pow (by omega : p ≠ 0)] at hcast
    exact hcast
  simp only [krausZeroRoots, Finset.mem_filter, Finset.mem_univ, true_and,
    (eq_neg_of_add_eq_zero_right hmod).symm]
  exact natCast_pow_mem_modPrimePowers hq α

/-- **Kraus Direct Exclusion Theorem**: if `krausSmoothTraces` is disjoint from `F.allowedTraces`
and `krausZeroRoots = ∅`, then no integer solution satisfies `F.IsDirectCompatible hl x y`. -/
theorem kraus_direct_exclusion (F : KrausPrimeFilter) (hl : Nat.Prime F.auxPrime)
    (hp : 1 ≤ F.expPrime) (hq : ¬ (F.auxPrime : ℤ) ∣ (F.oddPrimeQ : ℤ))
    (hzero : @krausZeroRoots F.auxPrime F.oddPrimeQ ⟨hl⟩ = ∅)
    (hdisj : Disjoint (@krausSmoothTraces F.auxPrime F.expPrime F.oddPrimeQ ⟨hl⟩) F.allowedTraces)
    {α : ℕ} {x y : ℤ} (hsol : x ^ 2 + (F.oddPrimeQ : ℤ) ^ α = y ^ F.expPrime) :
    ¬ F.IsDirectCompatible hl x y := by
  let inst : Fact (Nat.Prime F.auxPrime) := ⟨hl⟩
  by_cases hy : (F.auxPrime : ℤ) ∣ y
  · have hmem0 := @mem_krausZeroRoots_of_sq_add_pow_eq_pow_of_dvd x y F.oddPrimeQ α F.expPrime
      F.auxPrime inst hsol hp hq hy
    rw [hzero] at hmem0
    exact False.elim (Finset.notMem_empty _ hmem0)
  · exact fun hcompat ↦ Finset.disjoint_left.mp hdisj
      (@mem_krausSmoothTraces_of_sq_add_pow_eq_pow x y F.oddPrimeQ α F.expPrime F.auxPrime inst
        hsol hq hy).2 hcompat

/-- **Kraus Full Mod-$p$ Exclusion Theorem (Bennett and Siksek 2023, Proposition 6.1)**: excludes
all integer solutions when smooth and multiplicative mod-$p$ congruences fail. -/
theorem kraus_mod_p_exclusion (F : KrausPrimeFilter) (hl : Nat.Prime F.auxPrime)
    (hp : 1 ≤ F.expPrime) (hq : ¬ (F.auxPrime : ℤ) ∣ (F.oddPrimeQ : ℤ)) (c : ℤ)
    (hsmooth : ∀ P ∈ @krausSmoothPairs F.auxPrime F.expPrime F.oddPrimeQ ⟨hl⟩,
      ¬ ((F.expPrime : ℤ) ∣ @freyTrace F.auxPrime ⟨hl⟩ P.1 P.2 - c))
    (hmult : @krausZeroRoots F.auxPrime F.oddPrimeQ ⟨hl⟩ = ∅ ∨
      (¬ ((F.expPrime : ℤ) ∣ c - ((F.auxPrime : ℤ) + 1)) ∧
        ¬ ((F.expPrime : ℤ) ∣ c + ((F.auxPrime : ℤ) + 1))))
    {α : ℕ} {x y : ℤ} (hsol : x ^ 2 + (F.oddPrimeQ : ℤ) ^ α = y ^ F.expPrime) :
    ¬ F.IsModPCompatible hl c x y := by
  let inst : Fact (Nat.Prime F.auxPrime) := ⟨hl⟩
  rintro (⟨hy_dvd, hpm⟩ | ⟨hy_ndvd, hcong⟩)
  · rcases hmult with hempty | ⟨hnot_minus, hnot_plus⟩
    · have hmem0 := @mem_krausZeroRoots_of_sq_add_pow_eq_pow_of_dvd x y F.oddPrimeQ α F.expPrime
        F.auxPrime inst hsol hp hq hy_dvd
      rw [hempty] at hmem0
      exact Finset.notMem_empty _ hmem0
    · exact hpm.elim hnot_minus hnot_plus
  · exact hsmooth _ (@mem_krausSmoothTraces_of_sq_add_pow_eq_pow x y F.oddPrimeQ α F.expPrime
      F.auxPrime inst hsol hq hy_ndvd).1 hcong

/-- Reducible $\pm 2 \pmod p$ specialization for $\ell = 2 k p + 1$ when `F.IsAdmissible`. -/
theorem kraus_mod_p_exclusion_of_isAdmissible (F : KrausPrimeFilter) (hadm : F.IsAdmissible) (c : ℤ)
    (hsmooth : ∀ t ∈ @krausSmoothTraces F.auxPrime F.expPrime F.oddPrimeQ ⟨hadm.2.1⟩,
      ¬ ((F.expPrime : ℤ) ∣ t - c))
    (hmult : @krausZeroRoots F.auxPrime F.oddPrimeQ ⟨hadm.2.1⟩ = ∅ ∨
      (¬ ((F.expPrime : ℤ) ∣ c - 2) ∧ ¬ ((F.expPrime : ℤ) ∣ c + 2)))
    {α : ℕ} {x y : ℤ} (hsol : x ^ 2 + (F.oddPrimeQ : ℤ) ^ α = y ^ F.expPrime) :
    ¬ F.IsModPCompatible hadm.2.1 c x y := by
  have hhq := (F.auxPrime_ne_two_and_not_dvd_oddPrimeQ hadm).2
  have hl : Nat.Prime F.auxPrime := hadm.2.1
  rcases hadm with ⟨⟨hp_prime, _⟩, _, _, _, ⟨k, hlk⟩⟩
  refine kraus_mod_p_exclusion F hl (le_of_lt hp_prime.one_lt) hhq c
    (fun P hP ↦ hsmooth _ (Finset.mem_image.mpr ⟨P, hP, rfl⟩)) ?_ hsol
  rcases hmult with hempty | ⟨hc_m2, hc_p2⟩
  · exact Or.inl hempty
  · refine Or.inr ⟨fun hm ↦ hc_m2 ?_, fun hp_plus ↦ hc_p2 ?_⟩
    · rw [show c - 2 = (c - ((F.auxPrime : ℤ) + 1)) + 2 * ((k : ℤ) + 1) * (F.expPrime : ℤ) by
        rw [hlk]
        push_cast
        ring]
      exact dvd_add hm ⟨2 * ((k : ℤ) + 1), by ring⟩
    · rw [show c + 2 = (c + ((F.auxPrime : ℤ) + 1)) - 2 * ((k : ℤ) + 1) * (F.expPrime : ℤ) by
        rw [hlk]
        push_cast
        ring]
      exact dvd_sub hp_plus ⟨2 * ((k : ℤ) + 1), by ring⟩

/-! ### 5. Closed Ground `KrausPrimeFilter` Producers, Eliminations, and Sharpness -/

/-- Ground Kraus filter for $(p, \ell, q) = (5, 11, 23)$ with candidate traces $\{-2, 2\}$. -/
def quinticElevenFilter : KrausPrimeFilter := ⟨5, 11, 23, {-2, 2}⟩

/-- Ground Kraus filter for $(p, \ell, q) = (7, 29, 59)$ with candidate trace $\{0\}$. -/
def septicTwentyNineFilter : KrausPrimeFilter := ⟨7, 29, 59, {0}⟩

/-- Ground Kraus filter for $(p, \ell, q) = (11, 23, 47)$ with candidate traces $\{-1, 1, 3\}$. -/
def hendecadicTwentyThreeFilter : KrausPrimeFilter := ⟨11, 23, 47, {-1, 1, 3}⟩

/-- Simp projections for `quinticElevenFilter`. -/
@[scoped simp] theorem quinticElevenFilter_fields :
    quinticElevenFilter.expPrime = 5 ∧ quinticElevenFilter.auxPrime = 11 ∧
      quinticElevenFilter.oddPrimeQ = 23 ∧ quinticElevenFilter.allowedTraces = {-2, 2} :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Simp projections for `septicTwentyNineFilter`. -/
@[scoped simp] theorem septicTwentyNineFilter_fields :
    septicTwentyNineFilter.expPrime = 7 ∧ septicTwentyNineFilter.auxPrime = 29 ∧
      septicTwentyNineFilter.oddPrimeQ = 59 ∧ septicTwentyNineFilter.allowedTraces = {0} :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Simp projections for `hendecadicTwentyThreeFilter`. -/
@[scoped simp] theorem hendecadicTwentyThreeFilter_fields :
    hendecadicTwentyThreeFilter.expPrime = 11 ∧ hendecadicTwentyThreeFilter.auxPrime = 23 ∧
      hendecadicTwentyThreeFilter.oddPrimeQ = 47 ∧
      hendecadicTwentyThreeFilter.allowedTraces = {-1, 1, 3} :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- All three ground `KrausPrimeFilter` producers are admissible. -/
theorem groundFilters_isAdmissible :
    quinticElevenFilter.IsAdmissible ∧ septicTwentyNineFilter.IsAdmissible ∧
      hendecadicTwentyThreeFilter.IsAdmissible :=
  ⟨⟨⟨by decide, by decide⟩, by decide, ⟨by decide, by decide⟩, by decide, ⟨0, rfl⟩⟩,
    ⟨⟨by decide, by decide⟩, by decide, ⟨by decide, by decide⟩, by decide, ⟨1, rfl⟩⟩,
    ⟨⟨by decide, by decide⟩, by decide, ⟨by decide, by decide⟩, by decide, ⟨0, rfl⟩⟩⟩

/-- Complete fieldwise distinctness across the three ground `KrausPrimeFilter` producers. -/
theorem groundFilters_pairwise_field_distinct :
    [quinticElevenFilter.expPrime, septicTwentyNineFilter.expPrime,
      hendecadicTwentyThreeFilter.expPrime].Nodup ∧
    [quinticElevenFilter.auxPrime, septicTwentyNineFilter.auxPrime,
      hendecadicTwentyThreeFilter.auxPrime].Nodup ∧
    [quinticElevenFilter.oddPrimeQ, septicTwentyNineFilter.oddPrimeQ,
      hendecadicTwentyThreeFilter.oddPrimeQ].Nodup ∧
    [quinticElevenFilter.allowedTraces, septicTwentyNineFilter.allowedTraces,
      hendecadicTwentyThreeFilter.allowedTraces].Nodup := by
  simp only [quinticElevenFilter_fields, septicTwentyNineFilter_fields,
    hendecadicTwentyThreeFilter_fields]
  decide

/-- Exact smooth trace set $\{-6, 0, 6\}$ and empty zero-root set at $(p, \ell, q) = (5, 11, 23)$.
-/
theorem krausSmoothTraces_eleven_five_twentyThree :
    @krausZeroRoots 11 23 ⟨by decide⟩ = ∅ ∧
      @krausSmoothTraces 11 5 23 ⟨by decide⟩ = {-6, 0, 6} := by
  let inst11 : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hpow23 : modPrimePowers 11 23 = {1} :=
    @modPrimePowers_eq_singleton_one 11 23 inst11 (by decide)
  have hpth11 : pthPowerResidues 11 5 = {0, 1, -1} :=
    @pthPowerResidues_eq_of_two_mul_add_one 5 11 inst11 (by decide) rfl
  have hzero : krausZeroRoots 11 23 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [krausZeroRoots, hpow23, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hx
    revert x hx
    decide
  have hpairs : krausSmoothPairs 11 5 23 = {(0, 1), (3, -1), (8, -1)} := by
    ext ⟨x, w⟩
    simp only [krausSmoothPairs, hpth11, hpow23, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    revert x w
    decide
  have htr0 : freyTrace 11 0 1 = 0 := @freyTrace_zero_left_of_mod_four_eq_three 11 inst11 rfl 1
  have htr3 : freyTrace 11 3 (-1) = 6 := by
    rw [@freyTrace_eq_neg_sum_euler 11 inst11 (by decide)]
    decide
  have htr8 : freyTrace 11 8 (-1) = -6 := by
    rw [show (8 : ZMod 11) = -3 by decide,
      @freyTrace_neg_left_of_mod_four_eq_three 11 inst11 rfl, htr3]
  refine ⟨hzero, ?_⟩
  rw [krausSmoothTraces, hpairs]
  simp only [Finset.image_insert, Finset.image_singleton, htr0, htr3, htr8]
  decide

/-- **Ground Elimination 1 (`quinticElevenFilter`)**: eliminates all solutions to
$x^2 + 23^\alpha = y^5$ across both direct and mod-$5$ compatibility. -/
theorem quinticElevenFilter_eliminatesAllSolutions :
    quinticElevenFilter.EliminatesAllSolutions := by
  have hadm := groundFilters_isAdmissible.1
  obtain ⟨hzero, htraces⟩ := krausSmoothTraces_eleven_five_twentyThree
  have hdisj : Disjoint (@krausSmoothTraces 11 5 23 ⟨hadm.2.1⟩)
      quinticElevenFilter.allowedTraces := by
    rw [htraces, quinticElevenFilter_fields.2.2.2]
    decide
  refine ⟨hadm.2.1, fun α x y hsol ↦ ⟨fun hy_ndvd ↦ kraus_direct_exclusion quinticElevenFilter
    hadm.2.1 (by decide) (by decide) hzero hdisj hsol, fun c hc ↦ ?_⟩⟩
  refine kraus_mod_p_exclusion_of_isAdmissible quinticElevenFilter hadm c ?_ (Or.inl hzero) hsol
  change ∀ t ∈ @krausSmoothTraces 11 5 23 ⟨hadm.2.1⟩, ¬ ((5 : ℤ) ∣ t - c)
  rw [htraces]
  rw [quinticElevenFilter_fields.2.2.2, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · decide
  · decide

/-- Exact smooth trace set $\{-2, 10\}$ for $(p, \ell, q) = (7, 29, 59)$. -/
theorem krausSmoothTraces_twentyNine_seven_fiftyNine :
    @krausSmoothTraces 29 7 59 ⟨by decide⟩ = {-2, 10} := by
  let inst29 : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hpow59 : modPrimePowers 29 59 = {1} :=
    @modPrimePowers_eq_singleton_one 29 59 inst29 (by decide)
  have hpth29 : pthPowerResidues 29 7 = {0, 1, 12, 17, 28} := by
    ext w
    simp only [mem_pthPowerResidues, Finset.mem_insert, Finset.mem_singleton]
    revert w
    decide
  have hpairs : krausSmoothPairs 29 7 59 = {(0, 1), (4, 17), (25, 17)} := by
    ext ⟨x, w⟩
    simp only [krausSmoothPairs, hpth29, hpow59, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hw, hw0, _, hdiff⟩
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hw0
      · refine Or.inl ⟨?_, rfl⟩
        revert x hdiff
        decide
      · exfalso
        revert x hdiff
        decide
      · have hx : x = 4 ∨ x = 25 := by
          revert x hdiff
          decide
        exact hx.elim (fun h4 ↦ Or.inr (Or.inl ⟨h4, rfl⟩)) (fun h25 ↦ Or.inr (Or.inr ⟨h25, rfl⟩))
      · exfalso
        revert x hdiff
        decide
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · decide
      · decide
      · decide
  have htr0 : freyTrace 29 0 1 = 10 := by
    rw [@freyTrace_eq_neg_sum_euler 29 inst29 (by decide)]
    decide
  have htr4 : freyTrace 29 4 17 = -2 := by
    rw [@freyTrace_eq_neg_sum_euler 29 inst29 (by decide)]
    decide
  have htr25 : freyTrace 29 25 17 = -2 := by
    rw [show (25 : ZMod 29) = -4 by decide,
      @freyTrace_neg_left_of_mod_four_eq_one 29 inst29 rfl, htr4]
  rw [krausSmoothTraces, hpairs]
  simp only [Finset.image_insert, Finset.image_singleton, htr0, htr4, htr25]
  decide

/-- **Ground Elimination 2 (`septicTwentyNineFilter`)**: eliminates all solutions to
$x^2 + 59^\alpha = y^7$ across both good-reduction and multiplicative branches. -/
theorem septicTwentyNineFilter_eliminatesAllSolutions :
    septicTwentyNineFilter.EliminatesAllSolutions := by
  have hadm := groundFilters_isAdmissible.2.1
  have htraces := krausSmoothTraces_twentyNine_seven_fiftyNine
  have hdisj : Disjoint (@krausSmoothTraces 29 7 59 ⟨hadm.2.1⟩)
      septicTwentyNineFilter.allowedTraces := by
    rw [htraces, septicTwentyNineFilter_fields.2.2.2]
    decide
  refine ⟨hadm.2.1, fun α x y hsol ↦ ⟨fun hy_ndvd hdir ↦ Finset.disjoint_left.mp hdisj
    (@mem_krausSmoothTraces_of_sq_add_pow_eq_pow x y 59 α 7 29 ⟨hadm.2.1⟩ hsol (by decide)
      hy_ndvd).2 hdir, fun c hc ↦ ?_⟩⟩
  rw [septicTwentyNineFilter_fields.2.2.2, Finset.mem_singleton] at hc
  subst hc
  refine kraus_mod_p_exclusion_of_isAdmissible septicTwentyNineFilter hadm 0 ?_
    (Or.inr ⟨by decide, by decide⟩) hsol
  change ∀ t ∈ @krausSmoothTraces 29 7 59 ⟨hadm.2.1⟩, ¬ ((7 : ℤ) ∣ t - 0)
  rw [htraces]
  decide

/-- Exact smooth trace collapse $\{0\}$ and empty zero-root set at $(p, \ell, q) = (11, 23, 47)$. -/
theorem krausSmoothTraces_twentyThree_eleven_fortySeven :
    @krausZeroRoots 23 47 ⟨by decide⟩ = ∅ ∧
      @krausSmoothTraces 23 11 47 ⟨by decide⟩ = {0} := by
  let inst23 : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hpow47 : modPrimePowers 23 47 = {1} :=
    @modPrimePowers_eq_singleton_one 23 47 inst23 (by decide)
  have hpth23 : pthPowerResidues 23 11 = {0, 1, -1} :=
    @pthPowerResidues_eq_of_two_mul_add_one 11 23 inst23 (by decide) rfl
  have hzero : krausZeroRoots 23 47 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [krausZeroRoots, hpow47, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hx
    revert x hx
    decide
  have hpairs : krausSmoothPairs 23 11 47 = {(0, 1)} := by
    ext ⟨x, w⟩
    simp only [krausSmoothPairs, hpth23, hpow47, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hw, hw0, _, hdiff⟩
      rcases hw with rfl | rfl | rfl
      · exact absurd rfl hw0
      · refine ⟨?_, rfl⟩
        revert x hdiff
        decide
      · exfalso
        revert x hdiff
        decide
    · rintro ⟨rfl, rfl⟩
      decide
  refine ⟨hzero, ?_⟩
  rw [krausSmoothTraces, hpairs, Finset.image_singleton,
    @freyTrace_zero_left_of_mod_four_eq_three 23 inst23 rfl]

/-- **Ground Elimination 3 (`hendecadicTwentyThreeFilter`)**: eliminates all solutions to
$x^2 + 47^\alpha = y^{11}$ across both direct and mod-$11$ compatibility. -/
theorem hendecadicTwentyThreeFilter_eliminatesAllSolutions :
    hendecadicTwentyThreeFilter.EliminatesAllSolutions := by
  have hadm := groundFilters_isAdmissible.2.2
  obtain ⟨hzero, htraces⟩ := krausSmoothTraces_twentyThree_eleven_fortySeven
  have hdisj : Disjoint (@krausSmoothTraces 23 11 47 ⟨hadm.2.1⟩)
      hendecadicTwentyThreeFilter.allowedTraces := by
    rw [htraces, hendecadicTwentyThreeFilter_fields.2.2.2]
    decide
  refine ⟨hadm.2.1, fun α x y hsol ↦ ⟨fun hy_ndvd ↦ kraus_direct_exclusion
    hendecadicTwentyThreeFilter hadm.2.1 (by decide) (by decide) hzero hdisj hsol, fun c hc ↦ ?_⟩⟩
  refine kraus_mod_p_exclusion_of_isAdmissible hendecadicTwentyThreeFilter hadm c ?_
    (Or.inl hzero) hsol
  change ∀ t ∈ @krausSmoothTraces 23 11 47 ⟨hadm.2.1⟩, ¬ ((11 : ℤ) ∣ t - c)
  rw [htraces]
  rw [hendecadicTwentyThreeFilter_fields.2.2.2, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · decide
  · decide
  · decide

/-- **Indispensability of $\ell \equiv 1 \pmod p$**: when $0 < p$ and $\gcd(p, \varphi(\ell)) = 1$,
the $p$-th power map on `ZMod l` is surjective (`pthPowerResidues l p = Finset.univ`). -/
theorem pthPowerResidues_eq_univ_of_coprime_totient {l p : ℕ} [Fact (Nat.Prime l)] (hp : 0 < p)
    (hcop : Nat.Coprime p (Nat.totient l)) : pthPowerResidues l p = Finset.univ := by
  have htot : Nat.totient l = l - 1 := Nat.totient_prime Fact.out
  ext w
  simp only [mem_pthPowerResidues, Finset.mem_univ, iff_true]
  by_cases hw : w = 0
  · subst hw
    exact ⟨0, zero_pow hp.ne'⟩
  · set u : (ZMod l)ˣ := Units.mk0 w hw
    have hu_flt : u ^ (l - 1) = 1 := Units.ext (by
      push_cast
      exact ZMod.pow_card_sub_one_eq_one hw)
    have hbez : (p : ℤ) * Nat.gcdA p (Nat.totient l) +
        (Nat.totient l : ℤ) * Nat.gcdB p (Nat.totient l) = 1 := by
      have hg := Nat.gcd_eq_gcd_ab p (Nat.totient l)
      rw [hcop.gcd_eq_one] at hg
      exact_mod_cast hg.symm
    set z_u : (ZMod l)ˣ := u ^ Nat.gcdA p (Nat.totient l)
    have hz_pow : z_u ^ p = u := by
      calc
        z_u ^ p = u ^ ((p : ℤ) * Nat.gcdA p (Nat.totient l)) *
              (u ^ (l - 1)) ^ Nat.gcdB p (Nat.totient l) := by
          rw [hu_flt, one_zpow, mul_one, ← zpow_natCast, ← zpow_mul, mul_comm]
        _ = u ^ ((p : ℤ) * Nat.gcdA p (Nat.totient l) +
              (Nat.totient l : ℤ) * Nat.gcdB p (Nat.totient l)) := by
          rw [← htot, ← zpow_natCast u (Nat.totient l), ← zpow_mul, ← zpow_add]
        _ = u := by rw [hbez, zpow_one]
    exact ⟨(z_u : ZMod l), by simpa [u, Units.val_pow_eq_pow_val] using congrArg Units.val hz_pow⟩

/-- Concrete sharpness witness for $\ell \equiv 1 \pmod p$: at $(p, \ell) = (5, 7)$ where
$7 \not\equiv 1 \pmod 5$, `pthPowerResidues 7 5` has all $7$ elements of $\mathbb{F}_7$. -/
theorem card_pthPowerResidues_seven_five : (@pthPowerResidues 7 5 ⟨by decide⟩).card = 7 := by
  let inst7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [@pthPowerResidues_eq_univ_of_coprime_totient 7 5 inst7 (by decide)]
  · simp [ZMod.card]
  · rw [Nat.totient_prime (by decide : Nat.Prime 7)]
    decide

/-- **Indispensability of $\ell \neq q$**: when $\ell = q$ and $1 \le \alpha$, any solution
$x^2 + \ell^\alpha = y^p$ gives a singular reduced Frey curve ($\Delta = 0$) with trace
$\chi_\ell(-x \bmod \ell) \in \{-1, 0, 1\}$. -/
theorem reduced_oddFreyCurve_singular_of_auxPrime_eq_oddPrimeQ {x y : ℤ} {l α p : ℕ}
    [Fact (Nat.Prime l)] (hl2 : l ≠ 2) (hα : 1 ≤ α) (hsol : x ^ 2 + (l : ℤ) ^ α = y ^ p) :
    (oddFreyCurve (x : ZMod l) ((y : ZMod l) ^ p - (x : ZMod l) ^ 2)).Δ = 0 ∧
      ¬ (oddFreyCurve (x : ZMod l) ((y : ZMod l) ^ p - (x : ZMod l) ^ 2)).IsElliptic ∧
      freyTrace l (x : ZMod l) ((y : ZMod l) ^ p) = quadraticChar (ZMod l) (-(x : ZMod l)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hα
  have hl0 : (l : ZMod l) ^ (1 + m) = 0 := by rw [pow_add, pow_one, CharP.cast_eq_zero, zero_mul]
  have hmod : (y : ZMod l) ^ p = (x : ZMod l) ^ 2 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod l) hsol
    push_cast at hcast
    rw [hl0, add_zero] at hcast
    exact hcast.symm
  have hΔ0 : (oddFreyCurve (x : ZMod l) ((y : ZMod l) ^ p - (x : ZMod l) ^ 2)).Δ = 0 := by
    rw [sub_eq_zero.mpr hmod, oddFreyCurve_Δ]
    ring
  exact ⟨hΔ0, fun hell ↦ hell.isUnit.ne_zero hΔ0, hmod ▸ freyTrace_sq_right hl2 (x : ZMod l)⟩

/-- Concrete Ramanujan–Nagell sharpness witness at $(p, \ell, q) = (3, 7, 7)$: the solution
$1^2 + 7^1 = 2^3$ violates $\ell \neq q$ and has singular reduced Frey curve ($\Delta = 0$) and odd
nodal trace $-1$ at $\ell = 7$. -/
theorem sharpness_ramanujanNagell_at_auxPrime_eq_seven :
    (1 : ℤ) ^ 2 + (7 : ℤ) ^ 1 = (2 : ℤ) ^ 3 ∧ ¬ (7 : ℤ) ∣ (2 : ℤ) ∧
      (oddFreyCurve (1 : ZMod 7) ((2 : ZMod 7) ^ 3 - (1 : ZMod 7) ^ 2)).Δ = 0 ∧
      @freyTrace 7 ⟨by decide⟩ (1 : ZMod 7) ((2 : ZMod 7) ^ 3) = -1 := by
  let inst7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hsol : (1 : ℤ) ^ 2 + (7 : ℤ) ^ 1 = (2 : ℤ) ^ 3 := by decide
  obtain ⟨hΔ0, _, htr⟩ :=
    @reduced_oddFreyCurve_singular_of_auxPrime_eq_oddPrimeQ 1 2 7 1 3 inst7 (by decide)
      (le_refl 1) hsol
  have htr' : @freyTrace 7 inst7 (1 : ZMod 7) ((2 : ZMod 7) ^ 3) =
      quadraticChar (ZMod 7) (-1) := by simpa using htr
  refine ⟨hsol, by decide, by simpa using hΔ0, ?_⟩
  rw [htr']
  have hnsq : ¬ IsSquare (-1 : ZMod 7) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
    decide
  simpa using quadraticChar_neg_one_iff_not_isSquare.mpr hnsq

/-- Degenerate Ramanujan–Nagell filter $(3, 7, 7, \{-1\})$ is neither admissible nor eliminating. -/
theorem not_isAdmissible_and_not_eliminates_degenerate :
    ¬ (⟨3, 7, 7, {-1}⟩ : KrausPrimeFilter).IsAdmissible ∧
      ¬ (⟨3, 7, 7, {-1}⟩ : KrausPrimeFilter).EliminatesAllSolutions := by
  refine ⟨fun h ↦ h.2.2.2.1 rfl, fun ⟨hl, hall⟩ ↦ ?_⟩
  obtain ⟨hsol, hndvd, _, htr⟩ := sharpness_ramanujanNagell_at_auxPrime_eq_seven
  have heq : @freyTrace 7 ⟨hl⟩ (1 : ZMod 7) ((2 : ZMod 7) ^ 3) =
      @freyTrace 7 ⟨by decide⟩ (1 : ZMod 7) ((2 : ZMod 7) ^ 3) :=
    congrArg (fun inst ↦ @freyTrace 7 inst (1 : ZMod 7) ((2 : ZMod 7) ^ 3))
      (Subsingleton.elim _ _)
  have hmem : @freyTrace 7 ⟨hl⟩ (1 : ZMod 7) ((2 : ZMod 7) ^ 3) ∈ ({-1} : Finset ℤ) := by
    rw [heq, htr]
    decide
  exact (hall 1 1 2 hsol).1 hndvd hmem

end Diophantine.KrausFreySieve
