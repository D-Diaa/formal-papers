module

public import PaperLib.NumberTheory.Zsqrtd.ImaginaryOrder
public import PaperLib.RingTheory.DedekindDomain.HalfFactorial
public import TauCeti.NumberTheory.ClassNumberOne.HeegnerNumbers

import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber

/-!
# Euler–Rabinowitsch Polynomials, Rabinowitsch Criteria, and Heegner–Stark Certificates

This module develops the Euler–Rabinowitsch polynomial $e_d(k) = k^2 + k + \lfloor(1 - d)/4\rfloor$,
Rabinowitsch's necessity criteria for unique factorization and class number one, non-half-factorial
obstructions, and arithmetic certificates for the nine Heegner numbers and eighteen Stark
class-number-two discriminants:

1. **Euler–Rabinowitsch polynomials and `ℤ√d` non-HFD criteria**: `Zsqrtd.eulerRabinowitschPoly`,
   conjugate symmetry $e_d(-k - 1) = e_d(k)$, lower bound $2 \le e_d(k)$ ($d < -3, d \equiv 1
   \pmod 4$), irreducibility of $\langle k, 1 \rangle \in \mathbb{Z}[\sqrt{d}]$, and failure of
   half-factoriality when $k^2 - d = a b c < d^2$ ($a, b, c \ge 2$).
2. **Rabinowitsch necessity and non-HFD criteria in `ImaginaryOrder 1 d` and `QuadraticAlgebra`**:
   agreement of `ImaginaryOrder.normGen` with `Zsqrtd.eulerRabinowitschPoly` for $d \equiv 1
   \pmod 4$, irreducibility of $k + \omega$ and $\overline{k + \omega}$ below the norm-square bound,
   Rabinowitsch's necessity theorem for unique factorization and class number one, congruence
   obstructions ($d \equiv 1 \pmod 8$ for $d < -7$ and $d < -15$), and factorization-length
   witnesses for `IsHalfFactorialMonoid`.
3. **Heegner prime-generating polynomials and Stark class-number-two certificates**: prime values of
   `Zsqrtd.eulerRabinowitschPoly (-d) k` for $d \in \mathrm{TauCeti.heegnerNumbers}$ with $-d \equiv
   1 \pmod 4$ and $0 \le k \le (1 + d)/4 - 2$ (deduced directly from
   `TauCeti.classNumber_eq_one_of_mem_heegnerNumbers`), and the eighteen Stark class-number-two
   radicands `QuadraticAlgebra.starkClassNumberTwoNumbers` with inert-prime UFD obstructions and
   bounded two-prime-factor certificates on $[0, (1 - d)/4 - 2]$.

## Main declarations

- `Zsqrtd.eulerRabinowitschPoly`, `Zsqrtd.two_le_eulerRabinowitschPoly`,
  `Zsqrtd.irreducible_mk_one_of_sq_sub_lt`,
  `Zsqrtd.not_isHalfFactorialMonoid_of_sq_sub_eq_mul_three`.
- `QuadraticAlgebra.ImaginaryOrder.normGen_eq_eulerRabinowitschPoly`,
  `QuadraticAlgebra.ImaginaryOrder.irreducible_mk_one_of_eulerRabinowitschPoly_lt`.
- `QuadraticAlgebra.ImaginaryOrder.not_uniqueFactorizationMonoid_of_prime_dvd_eulerRabinowitschPoly`
  and `QuadraticAlgebra.ImaginaryOrder.prime_eulerRabinowitschPoly_of_uniqueFactorizationMonoid`,
  `QuadraticAlgebra.ImaginaryOrder.prime_eulerRabinowitschPoly_of_uniqueFactorizationMonoid_of_le`,
  `QuadraticAlgebra.ImaginaryOrder.not_uniqueFactorizationMonoid_of_mod_eight_eq_one`,
  `QuadraticAlgebra.ImaginaryOrder.not_uniqueFactorizationMonoid_of_mod_four_ne_one`.
- `QuadraticAlgebra.ImaginaryOrder.two_mem_factorizationLengths_mk_one_mul_star`,
  `QuadraticAlgebra.ImaginaryOrder.exists_three_le_mem_factorizationLengths_mk_one_mul_star`,
  `QuadraticAlgebra.ImaginaryOrder.three_mem_factorizationLengths_mk_one_mul_star_of_prime`,
  `QuadraticAlgebra.ImaginaryOrder.not_isHalfFactorialMonoid_of_eulerRabinowitschPoly_eq_mul_three`,
  `QuadraticAlgebra.ImaginaryOrder.not_isHalfFactorialMonoid_of_mod_eight_eq_one`,
  `QuadraticAlgebra.prime_eulerRabinowitschPoly_of_classNumber_eq_one`,
  `QuadraticAlgebra.prime_eulerRabinowitschPoly_of_classNumber_eq_one_of_le`.
- `Zsqrtd.prime_eulerRabinowitschPoly_neg_of_mem_heegnerNumbers`,
  `QuadraticAlgebra.heegnerRadicands`, `QuadraticAlgebra.starkClassNumberTwoNumbers`,
  `QuadraticAlgebra.disjoint_heegnerRadicands_starkClassNumberTwoNumbers`,
  `QuadraticAlgebra.exists_prime_dvd_eulerRabinowitschPoly_of_mem_starkClassNumberTwoNumbers`,
  `QuadraticAlgebra.ImaginaryOrder.not_uniqueFactorizationMonoid_of_mem_starkClassNumberTwoNumbers`,
  `Zsqrtd.not_eulerRabinowitschPoly_mul_three_of_mem_starkClassNumberTwoNumbers`.
-/

@[expose] public section

section EulerRabinowitschCriteria

private lemma exists_three_le_mem_factorizationLengths_mul_three
    {M₀ : Type*} [CommMonoidWithZero M₀] [IsAtomicMonoid M₀] {a b c : M₀}
    (ha0 : a ≠ 0) (hau : ¬ IsUnit a) (hb0 : b ≠ 0) (hbu : ¬ IsUnit b)
    (hc0 : c ≠ 0) (hcu : ¬ IsUnit c) :
    ∃ n ∈ factorizationLengths (a * b * c), 3 ≤ n := by
  obtain ⟨na, hna⟩ := IsAtomicMonoid.factorizationLengths_nonempty ha0
  obtain ⟨nb, hnb⟩ := IsAtomicMonoid.factorizationLengths_nonempty hb0
  obtain ⟨nc, hnc⟩ := IsAtomicMonoid.factorizationLengths_nonempty hc0
  have := pos_of_mem_factorizationLengths hau hna
  have := pos_of_mem_factorizationLengths hbu hnb
  have := pos_of_mem_factorizationLengths hcu hnc
  exact ⟨na + nb + nc,
    add_mem_factorizationLengths_mul (add_mem_factorizationLengths_mul hna hnb) hnc, by omega⟩

private lemma not_isHalfFactorialMonoid_of_irreducible_mul_eq_mul_three
    {M₀ : Type*} [CommMonoidWithZero M₀] {u v a b c : M₀}
    (hu : Irreducible u) (hv : Irreducible v)
    (ha0 : a ≠ 0) (hau : ¬ IsUnit a) (hb0 : b ≠ 0) (hbu : ¬ IsUnit b)
    (hc0 : c ≠ 0) (hcu : ¬ IsUnit c) (heq : u * v = a * b * c) :
    ¬ IsHalfFactorialMonoid M₀ := by
  intro hHFM
  have h2 : 2 ∈ factorizationLengths (u * v) := by
    simpa using add_mem_factorizationLengths_mul
      (hu.factorizationLengths_eq ▸ Set.mem_singleton 1)
      (hv.factorizationLengths_eq ▸ Set.mem_singleton 1)
  obtain ⟨n, hn, h3⟩ :=
    exists_three_le_mem_factorizationLengths_mul_three ha0 hau hb0 hbu hc0 hcu
  have := IsHalfFactorialMonoid.subsingleton_factorizationLengths (u * v) h2 (heq ▸ hn)
  omega

namespace Zsqrtd

/-- The Euler–Rabinowitsch polynomial $e_d(k) = k^2 + k + \lfloor (1 - d) / 4 \rfloor$. -/
def eulerRabinowitschPoly (d k : ℤ) : ℤ := k ^ 2 + k + (1 - d) / 4

/-- Definitional formula for `Zsqrtd.eulerRabinowitschPoly`. -/
lemma eulerRabinowitschPoly_def (d k : ℤ) :
    eulerRabinowitschPoly d k = k ^ 2 + k + (1 - d) / 4 := rfl

/-- Evaluating `Zsqrtd.eulerRabinowitschPoly` at $k = 0$ yields $\lfloor (1 - d) / 4 \rfloor$. -/
@[simp, grind =] lemma eulerRabinowitschPoly_zero (d : ℤ) :
    eulerRabinowitschPoly d 0 = (1 - d) / 4 := by simp [eulerRabinowitschPoly]

/-- Evaluating `Zsqrtd.eulerRabinowitschPoly` at $k = -1$ yields $\lfloor (1 - d) / 4 \rfloor$. -/
@[simp, grind =] lemma eulerRabinowitschPoly_neg_one (d : ℤ) :
    eulerRabinowitschPoly d (-1) = (1 - d) / 4 := by simp [eulerRabinowitschPoly]

/-- Reflection symmetry $e_d(-k - 1) = e_d(k)$ of `Zsqrtd.eulerRabinowitschPoly`. -/
@[simp] lemma eulerRabinowitschPoly_neg_sub_one (d k : ℤ) :
    eulerRabinowitschPoly d (-k - 1) = eulerRabinowitschPoly d k := by
  rw [eulerRabinowitschPoly_def, eulerRabinowitschPoly_def]; ring

/-- For $d < -3$ with $d \equiv 1 \pmod 4$ and any $k \in \mathbb{Z}$, $2 \le e_d(k)$. -/
theorem two_le_eulerRabinowitschPoly {d : ℤ} (hd3 : d < -3) (hd : d % 4 = 1) (k : ℤ) :
    2 ≤ eulerRabinowitschPoly d k := by
  rw [eulerRabinowitschPoly_def]
  have : 0 ≤ 4 * (k ^ 2 + k) + 1 := by nlinarith [sq_nonneg (2 * k + 1)]
  omega

/-- If $d < 0$ and $1 < k^2 - d < d^2$, $\langle k, 1 \rangle \in \mathbb{Z}[\sqrt{d}]$ is
irreducible. -/
theorem irreducible_mk_one_of_sq_sub_lt {d k : ℤ} (hd0 : d < 0)
    (h1 : 1 < k ^ 2 - d) (hlt : k ^ 2 - d < d ^ 2) : Irreducible (⟨k, 1⟩ : ℤ√d) := by
  have hunit {a b : ℤ√d} (ha : a.im = 0) (hab : (⟨k, 1⟩ : ℤ√d) = a * b) : IsUnit a := by
    have him : a.re * b.im = 1 := by simpa [ha, eq_comm] using congrArg im hab
    refine (norm_eq_one_iff' hd0.le a).mp ?_
    rcases Int.eq_one_or_neg_one_of_mul_eq_one him with hre | hre <;> simp [norm_def, ha, hre]
  refine ⟨by rw [← norm_eq_one_iff' hd0.le, norm_def]; linarith [sq k], fun x y hxy ↦ ?_⟩
  by_cases hx : x.im = 0
  · exact Or.inl (hunit hx hxy)
  · by_cases hy : y.im = 0
    · exact Or.inr (hunit hy (hxy.trans (mul_comm x y)))
    · exfalso
      have hxle := PaperLib.Zsqrtd.neg_le_norm_of_im_ne_zero hd0 hx
      have hyle := PaperLib.Zsqrtd.neg_le_norm_of_im_ne_zero hd0 hy
      have hmul : x.norm * y.norm = k ^ 2 - d := by rw [← norm_mul, ← hxy, norm_def]; ring
      nlinarith [sq d]

/-- For $d < 0$, if $k^2 - d = a b c < d^2$ with $a, b, c \ge 2$, then $\mathbb{Z}[\sqrt{d}]$ is
not half-factorial (`¬ IsHalfFactorialMonoid (ℤ√d)`). -/
theorem not_isHalfFactorialMonoid_of_sq_sub_eq_mul_three {d k a b c : ℤ}
    (hd0 : d < 0) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (heq : k ^ 2 - d = a * b * c) (hlt : k ^ 2 - d < d ^ 2) :
    ¬ IsHalfFactorialMonoid (ℤ√d) := by
  have hab : 4 ≤ a * b := by nlinarith
  have h1 : 1 < k ^ 2 - d := by nlinarith
  have hu : Irreducible (⟨k, 1⟩ : ℤ√d) := irreducible_mk_one_of_sq_sub_lt hd0 h1 hlt
  have hnu {m : ℤ} (hm : 2 ≤ m) : ¬ IsUnit (m : ℤ√d) := by
    rw [← norm_eq_one_iff' hd0.le, norm_intCast]; nlinarith
  exact not_isHalfFactorialMonoid_of_irreducible_mul_eq_mul_three hu
    (show Irreducible (star _) from hu.map starRingAut)
    (Int.cast_ne_zero.mpr (by omega)) (hnu ha)
    (Int.cast_ne_zero.mpr (by omega)) (hnu hb)
    (Int.cast_ne_zero.mpr (by omega)) (hnu hc)
    (by
      rw [← Int.cast_mul, ← Int.cast_mul]; ext
      · simp only [re_mul, re_star, im_star, re_intCast, ← heq]; ring
      · simp)

/-- Non-tautology witness: $\mathbb{Z}[\sqrt{-14}]$ is not half-factorial. -/
theorem not_isHalfFactorialMonoid_neg_fourteen : ¬ IsHalfFactorialMonoid (ℤ√(-14)) :=
  not_isHalfFactorialMonoid_of_sq_sub_eq_mul_three (k := 2) (a := 2) (b := 3) (c := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Zsqrtd

namespace QuadraticAlgebra

namespace ImaginaryOrder

open PaperLib.QuadraticAlgebra (ImaginaryOrder)
open PaperLib.QuadraticAlgebra.ImaginaryOrder

variable {d k p a b c : ℤ}

/-- When $d \equiv 1 \pmod 4$, `normGen d r` agrees with `Zsqrtd.eulerRabinowitschPoly d r`. -/
theorem normGen_eq_eulerRabinowitschPoly (hd : d % 4 = 1) (r : ℤ) :
    normGen d r = Zsqrtd.eulerRabinowitschPoly d r := by
  rw [normGen_def, paramA_of_mod_four_eq_one hd, paramB_of_mod_four_eq_one hd,
    Zsqrtd.eulerRabinowitschPoly_def]
  omega

/-- In `ImaginaryOrder 1 d` ($d \equiv 1 \pmod 4$), $N(\langle k, 1 \rangle) = e_d(k)$. -/
theorem norm_mk_one_eq_eulerRabinowitschPoly (hd : d % 4 = 1) (k : ℤ) :
    (⟨k, 1⟩ : ImaginaryOrder 1 d).norm = Zsqrtd.eulerRabinowitschPoly d k := by
  rw [norm_mk_one_eq_normGen, normGen_eq_eulerRabinowitschPoly hd]

private lemma intCast_add_omega_eq_mk_one (k : ℤ) :
    ((k : ImaginaryOrder 1 d) + ω) = ⟨k, 1⟩ := by ext <;> simp

/-- In `ImaginaryOrder 1 d` ($d \equiv 1 \pmod 4$), $N(k + \omega) = e_d(k)$. -/
theorem norm_intCast_add_omega_eq_eulerRabinowitschPoly (hd : d % 4 = 1) (k : ℤ) :
    ((k : ImaginaryOrder 1 d) + ω).norm = Zsqrtd.eulerRabinowitschPoly d k := by
  rw [intCast_add_omega_eq_mk_one, norm_mk_one_eq_eulerRabinowitschPoly hd]

/-- In `ImaginaryOrder 1 d` ($d \equiv 1 \pmod 4$),
`⟨k, 1⟩ * star ⟨k, 1⟩ = eulerRabinowitschPoly d k`. -/
theorem mk_one_mul_star_eq_eulerRabinowitschPoly (hd : d % 4 = 1) (k : ℤ) :
    (⟨k, 1⟩ : ImaginaryOrder 1 d) * star ⟨k, 1⟩ =
      (Zsqrtd.eulerRabinowitschPoly d k : ImaginaryOrder 1 d) := by
  rw [mk_one_mul_star_mk_one, normGen_eq_eulerRabinowitschPoly hd]

/-- In `ImaginaryOrder 1 d` ($d \equiv 1 \pmod 4$), $(k + \omega)\overline{(k + \omega)} =
e_d(k)$. -/
theorem intCast_add_omega_mul_star_eq_eulerRabinowitschPoly (hd : d % 4 = 1) (k : ℤ) :
    ((k : ImaginaryOrder 1 d) + ω) * star ((k : ImaginaryOrder 1 d) + ω) =
      (Zsqrtd.eulerRabinowitschPoly d k : ImaginaryOrder 1 d) := by
  rw [intCast_add_omega_eq_mk_one, mk_one_mul_star_eq_eulerRabinowitschPoly hd]

private lemma isUnit_of_im_eq_zero_of_dvd {u z : ImaginaryOrder 1 d} (hu : u.im = 0)
    (hz : z.im = 1) (hdvd : u ∣ z) : IsUnit u := by
  rcases hdvd with ⟨v, hv⟩
  have him : u.re * v.im = 1 := by simpa [hu, hz, eq_comm] using congrArg im hv
  have hnorm : u.norm = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one him with hre | hre <;>
      (rw [norm_def, hu, hre]; ring)
  exact isUnit_iff_norm_isUnit.mpr (by rw [hnorm]; exact isUnit_one)

/-- When $d < 0$, $d \equiv 1 \pmod 4$, and $1 < e_d(k) < ((1 - d) / 4)^2$, $\langle k, 1 \rangle$
is irreducible in `ImaginaryOrder 1 d`. -/
theorem irreducible_mk_one_of_eulerRabinowitschPoly_lt (hd0 : d < 0) (hd : d % 4 = 1)
    (h1 : 1 < Zsqrtd.eulerRabinowitschPoly d k)
    (hlt : Zsqrtd.eulerRabinowitschPoly d k < ((1 - d) / 4) ^ 2) :
    Irreducible (⟨k, 1⟩ : ImaginaryOrder 1 d) := by
  refine ⟨by rw [isUnit_iff_norm_eq_one one_ne_zero hd0,
    norm_mk_one_eq_eulerRabinowitschPoly hd]; omega, fun x y hxy ↦ ?_⟩
  by_cases hx : x.im = 0
  · exact Or.inl (isUnit_of_im_eq_zero_of_dvd hx rfl ⟨y, hxy⟩)
  · by_cases hy : y.im = 0
    · exact Or.inr (isUnit_of_im_eq_zero_of_dvd hy rfl ⟨x, hxy.trans (mul_comm x y)⟩)
    · exfalso
      have hxle := ediv_four_le_norm_of_im_ne_zero hd0 hd hx
      have hyle := ediv_four_le_norm_of_im_ne_zero hd0 hd hy
      have hmul : x.norm * y.norm = Zsqrtd.eulerRabinowitschPoly d k := by
        rw [← map_mul, ← hxy, norm_mk_one_eq_eulerRabinowitschPoly hd]
      have hpos : 0 ≤ (1 - d) / 4 := by omega
      nlinarith [sq ((1 - d) / 4)]

/-- When $d < 0$, $d \equiv 1 \pmod 4$, and $1 < e_d(k) < ((1 - d) / 4)^2$,
$\overline{\langle k, 1 \rangle}$ is irreducible in `ImaginaryOrder 1 d`. -/
theorem irreducible_star_mk_one_of_eulerRabinowitschPoly_lt (hd0 : d < 0) (hd : d % 4 = 1)
    (h1 : 1 < Zsqrtd.eulerRabinowitschPoly d k)
    (hlt : Zsqrtd.eulerRabinowitschPoly d k < ((1 - d) / 4) ^ 2) :
    Irreducible (star (⟨k, 1⟩ : ImaginaryOrder 1 d)) :=
  (irreducible_mk_one_of_eulerRabinowitschPoly_lt hd0 hd h1 hlt).map starRingAut

/-- When $d < 0$, $d \equiv 1 \pmod 4$, and $1 < e_d(k) < ((1 - d) / 4)^2$, both $k + \omega$ and
$\overline{k + \omega}$ are irreducible in `ImaginaryOrder 1 d`. -/
theorem irreducible_intCast_add_omega_and_star_of_eulerRabinowitschPoly_lt
    (hd0 : d < 0) (hd : d % 4 = 1) (h1 : 1 < Zsqrtd.eulerRabinowitschPoly d k)
    (hlt : Zsqrtd.eulerRabinowitschPoly d k < ((1 - d) / 4) ^ 2) :
    Irreducible ((k : ImaginaryOrder 1 d) + ω) ∧
      Irreducible (star ((k : ImaginaryOrder 1 d) + ω)) := by
  rw [intCast_add_omega_eq_mk_one]
  exact ⟨irreducible_mk_one_of_eulerRabinowitschPoly_lt hd0 hd h1 hlt,
    irreducible_star_mk_one_of_eulerRabinowitschPoly_lt hd0 hd h1 hlt⟩

private lemma not_intCast_dvd_of_im_eq_one (hp : 2 ≤ p) {z : ImaginaryOrder 1 d}
    (hz : z.im = 1) : ¬ ((p : ImaginaryOrder 1 d) ∣ z) := by
  rintro ⟨u, hu⟩
  have him : p * u.im = 1 := by simpa [hz, eq_comm] using congrArg im hu
  rcases Int.eq_one_or_neg_one_of_mul_eq_one him with h1 | h1 <;> omega

/-- If $p \ge 2$ divides $e_d(k)$ with $d \equiv 1 \pmod 4$, $(p : \mathrm{ImaginaryOrder}\,1\,d)$
is not prime. -/
theorem not_prime_intCast_of_dvd_eulerRabinowitschPoly (hd : d % 4 = 1) (hp : 2 ≤ p)
    (hdvd : p ∣ Zsqrtd.eulerRabinowitschPoly d k) : ¬ Prime (p : ImaginaryOrder 1 d) := by
  intro hprime
  rcases hdvd with ⟨m, hm⟩
  have hprod : (p : ImaginaryOrder 1 d) ∣ (⟨k, 1⟩ : ImaginaryOrder 1 d) * star ⟨k, 1⟩ := by
    rw [mk_one_mul_star_eq_eulerRabinowitschPoly hd, hm, Int.cast_mul]; exact dvd_mul_right _ _
  rcases hprime.dvd_or_dvd hprod with h | h
  · exact not_intCast_dvd_of_im_eq_one hp rfl h
  · exact not_intCast_dvd_of_im_eq_one hp (z := -star ⟨k, 1⟩) (by simp) (dvd_neg.mpr h)

/-- **Inert-prime divisor obstruction**: if $d < 0$, $d \equiv 1 \pmod 4$, and a prime
$0 < p < (1 - d) / 4$ divides $e_d(k)$, then `ImaginaryOrder 1 d` is not a UFD. -/
theorem not_uniqueFactorizationMonoid_of_prime_dvd_eulerRabinowitschPoly
    (hd0 : d < 0) (hd : d % 4 = 1) (hp : Prime p) (hp_pos : 0 < p)
    (hlt : p < (1 - d) / 4) (hdvd : p ∣ Zsqrtd.eulerRabinowitschPoly d k) :
    ¬ UniqueFactorizationMonoid (ImaginaryOrder 1 d) := by
  intro hufm
  have : IsDomain (ImaginaryOrder 1 d) := isDomain one_ne_zero hd0
  have hp2 : 2 ≤ p := by have := (Int.prime_iff_natAbs_prime.mp hp).two_le; omega
  exact not_prime_intCast_of_dvd_eulerRabinowitschPoly hd hp2
    hdvd (UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (irreducible_intCast_of_prime_of_lt hd0 hd hp hp_pos hlt))

/-- **Rabinowitsch necessity theorem**: if $d < -3$ with $d \equiv 1 \pmod 4$ and
`ImaginaryOrder 1 d` is a UFD, then $e_d(k)$ is prime in $\mathbb{Z}$ for every $k \in \mathbb{Z}$
with $e_d(k) < ((1 - d) / 4)^2$. -/
theorem prime_eulerRabinowitschPoly_of_uniqueFactorizationMonoid
    (hd3 : d < -3) (hd : d % 4 = 1) (hufm : UniqueFactorizationMonoid (ImaginaryOrder 1 d))
    {k : ℤ} (hlt : Zsqrtd.eulerRabinowitschPoly d k < ((1 - d) / 4) ^ 2) :
    Prime (Zsqrtd.eulerRabinowitschPoly d k) := by
  have he2 : 2 ≤ Zsqrtd.eulerRabinowitschPoly d k := Zsqrtd.two_le_eulerRabinowitschPoly hd3 hd k
  rw [Int.prime_iff_natAbs_prime]
  by_contra hnotp
  let m := (Zsqrtd.eulerRabinowitschPoly d k).natAbs
  have hmin_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_dvd : (m.minFac : ℤ) ∣ Zsqrtd.eulerRabinowitschPoly d k :=
    Int.natCast_dvd.mpr (Nat.minFac_dvd m)
  have hmin_sq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnotp
  have hmin_lt : (m.minFac : ℤ) < (1 - d) / 4 := by
    have hm_eq : (m : ℤ) = Zsqrtd.eulerRabinowitschPoly d k := Int.natAbs_of_nonneg (by omega)
    have hsq : (m.minFac : ℤ) ^ 2 ≤ Zsqrtd.eulerRabinowitschPoly d k :=
      hm_eq ▸ (by exact_mod_cast hmin_sq : (m.minFac : ℤ) ^ 2 ≤ m)
    have hM : 0 ≤ (1 - d) / 4 := by omega
    nlinarith [Int.natCast_nonneg m.minFac]
  exact not_uniqueFactorizationMonoid_of_prime_dvd_eulerRabinowitschPoly (by omega) hd
    (Nat.prime_iff_prime_int.mp hmin_prime) (by exact_mod_cast hmin_prime.pos) hmin_lt hmin_dvd hufm

/-- **Rabinowitsch necessity on $[0, (1 - d)/4 - 2]$**: if $d \le -7$ with $d \equiv 1 \pmod 4$ and
`ImaginaryOrder 1 d` is a UFD, then $e_d(k)$ is prime for all $0 \le k \le (1 - d) / 4 - 2$. -/
theorem prime_eulerRabinowitschPoly_of_uniqueFactorizationMonoid_of_le
    (hd7 : d ≤ -7) (hd : d % 4 = 1) (hufm : UniqueFactorizationMonoid (ImaginaryOrder 1 d))
    {k : ℤ} (hk0 : 0 ≤ k) (hkm : k ≤ (1 - d) / 4 - 2) :
    Prime (Zsqrtd.eulerRabinowitschPoly d k) := by
  refine prime_eulerRabinowitschPoly_of_uniqueFactorizationMonoid (by omega) hd hufm ?_
  rw [Zsqrtd.eulerRabinowitschPoly_def]
  have hM : 2 ≤ (1 - d) / 4 := by omega
  nlinarith

/-- For every $d < -7$ with $d \equiv 1 \pmod 8$, `ImaginaryOrder 1 d` is not a UFD. -/
theorem not_uniqueFactorizationMonoid_of_mod_eight_eq_one (hd7 : d < -7) (hd8 : d % 8 = 1) :
    ¬ UniqueFactorizationMonoid (ImaginaryOrder 1 d) :=
  not_uniqueFactorizationMonoid_of_prime_dvd_eulerRabinowitschPoly (k := 0) (p := 2)
    (by omega) (by omega) Int.prime_two (by omega) (by omega)
    ⟨(1 - d) / 8, by rw [Zsqrtd.eulerRabinowitschPoly_zero]; omega⟩

/-- For every $d < -2$ with $d \not\equiv 1 \pmod 4$, `ImaginaryOrder 1 d` is not a UFD. -/
theorem not_uniqueFactorizationMonoid_of_mod_four_ne_one (hd2 : d < -2) (hd : d % 4 ≠ 1) :
    ¬ UniqueFactorizationMonoid (ImaginaryOrder 1 d) := fun h ↦
  PaperLib.Zsqrtd.not_uniqueFactorizationMonoid_of_lt_neg_two hd2
    ((equivMaximalZsqrtd hd).toMulEquiv.uniqueFactorizationMonoid h)

/-- When $d < 0$, $d \equiv 1 \pmod 4$, and $1 < e_d(k) < ((1 - d) / 4)^2$, $2$ belongs to
`factorizationLengths (⟨k, 1⟩ * star ⟨k, 1⟩)` in `ImaginaryOrder 1 d`. -/
theorem two_mem_factorizationLengths_mk_one_mul_star
    (hd0 : d < 0) (hd : d % 4 = 1) (h1 : 1 < Zsqrtd.eulerRabinowitschPoly d k)
    (hlt : Zsqrtd.eulerRabinowitschPoly d k < ((1 - d) / 4) ^ 2) :
    2 ∈ factorizationLengths ((⟨k, 1⟩ : ImaginaryOrder 1 d) * star ⟨k, 1⟩) :=
  add_mem_factorizationLengths_mul
    ((irreducible_mk_one_of_eulerRabinowitschPoly_lt hd0 hd h1 hlt).factorizationLengths_eq ▸
      Set.mem_singleton 1)
    ((irreducible_star_mk_one_of_eulerRabinowitschPoly_lt hd0 hd h1 hlt).factorizationLengths_eq ▸
      Set.mem_singleton 1)

/-- When $d < 0$, $d \equiv 1 \pmod 4$, and $e_d(k) = a b c$ with $a, b, c \ge 2$,
`⟨k, 1⟩ * star ⟨k, 1⟩` has an irreducible factorization length $n \ge 3$. -/
theorem exists_three_le_mem_factorizationLengths_mk_one_mul_star
    (hd0 : d < 0) (hd : d % 4 = 1) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (heq : Zsqrtd.eulerRabinowitschPoly d k = a * b * c) :
    ∃ n ∈ factorizationLengths ((⟨k, 1⟩ : ImaginaryOrder 1 d) * star ⟨k, 1⟩), 3 ≤ n := by
  have : WfDvdMonoid (ImaginaryOrder 1 d) := wfDvdMonoid one_ne_zero hd0
  rw [mk_one_mul_star_eq_eulerRabinowitschPoly hd, heq, Int.cast_mul, Int.cast_mul]
  exact exists_three_le_mem_factorizationLengths_mul_three
    (Int.cast_ne_zero.mpr (by omega)) (not_isUnit_intCast_of_two_le hd0 ha)
    (Int.cast_ne_zero.mpr (by omega)) (not_isUnit_intCast_of_two_le hd0 hb)
    (Int.cast_ne_zero.mpr (by omega)) (not_isUnit_intCast_of_two_le hd0 hc)

/-- When $d < 0$, $d \equiv 1 \pmod 4$, and $e_d(k) = a b c$ for primes $0 < a, b, c < (1 - d) / 4$
in $\mathbb{Z}$, $3 \in \mathrm{factorizationLengths}(\langle k, 1 \rangle \overline{\langle k, 1
\rangle})$. -/
theorem three_mem_factorizationLengths_mk_one_mul_star_of_prime
    (hd0 : d < 0) (hd : d % 4 = 1)
    (ha : Prime a) (ha0 : 0 < a) (halt : a < (1 - d) / 4)
    (hb : Prime b) (hb0 : 0 < b) (hblt : b < (1 - d) / 4)
    (hc : Prime c) (hc0 : 0 < c) (hclt : c < (1 - d) / 4)
    (heq : Zsqrtd.eulerRabinowitschPoly d k = a * b * c) :
    3 ∈ factorizationLengths ((⟨k, 1⟩ : ImaginaryOrder 1 d) * star ⟨k, 1⟩) := by
  rw [mk_one_mul_star_eq_eulerRabinowitschPoly hd, heq, Int.cast_mul, Int.cast_mul]
  exact add_mem_factorizationLengths_mul
    (add_mem_factorizationLengths_mul
      ((irreducible_intCast_of_prime_of_lt hd0 hd ha ha0 halt).factorizationLengths_eq ▸
        Set.mem_singleton 1)
      ((irreducible_intCast_of_prime_of_lt hd0 hd hb hb0 hblt).factorizationLengths_eq ▸
        Set.mem_singleton 1))
    ((irreducible_intCast_of_prime_of_lt hd0 hd hc hc0 hclt).factorizationLengths_eq ▸
      Set.mem_singleton 1)

/-- For $d < 0$ with $d \equiv 1 \pmod 4$, if $e_d(k) = a b c < ((1 - d) / 4)^2$ with
$a, b, c \ge 2$, then `¬ IsHalfFactorialMonoid (ImaginaryOrder 1 d)`. -/
theorem not_isHalfFactorialMonoid_of_eulerRabinowitschPoly_eq_mul_three
    (hd0 : d < 0) (hd : d % 4 = 1) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (heq : Zsqrtd.eulerRabinowitschPoly d k = a * b * c)
    (hlt : Zsqrtd.eulerRabinowitschPoly d k < ((1 - d) / 4) ^ 2) :
    ¬ IsHalfFactorialMonoid (ImaginaryOrder 1 d) := by
  intro hHFM
  have hab : 4 ≤ a * b := by nlinarith
  have h1 : 1 < Zsqrtd.eulerRabinowitschPoly d k := by nlinarith
  obtain ⟨n, hn, h3⟩ :=
    exists_three_le_mem_factorizationLengths_mk_one_mul_star hd0 hd ha hb hc heq
  have := IsHalfFactorialMonoid.subsingleton_factorizationLengths _
    (two_mem_factorizationLengths_mk_one_mul_star hd0 hd h1 hlt) hn
  omega

/-- For every $d < -15$ with $d \equiv 1 \pmod 8$,
`¬ IsHalfFactorialMonoid (ImaginaryOrder 1 d)`. -/
theorem not_isHalfFactorialMonoid_of_mod_eight_eq_one (hd15 : d < -15) (hd8 : d % 8 = 1) :
    ¬ IsHalfFactorialMonoid (ImaginaryOrder 1 d) := by
  let c := (1 - d) / 8
  have hc3 : 3 ≤ c := by omega
  have hM : (1 - d) / 4 = 2 * c := by omega
  rcases Int.even_or_odd c with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact not_isHalfFactorialMonoid_of_eulerRabinowitschPoly_eq_mul_three (k := 0) (a := 2)
      (b := 2) (c := m) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [Zsqrtd.eulerRabinowitschPoly_zero]; omega)
      (by rw [Zsqrtd.eulerRabinowitschPoly_zero]; nlinarith)
  · exact not_isHalfFactorialMonoid_of_eulerRabinowitschPoly_eq_mul_three (k := 1) (a := 2)
      (b := 2) (c := m + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [Zsqrtd.eulerRabinowitschPoly_def]; omega)
      (by rw [Zsqrtd.eulerRabinowitschPoly_def]; nlinarith)

/-- For $d < 0$ with $d \not\equiv 1 \pmod 4$, if $k^2 - d = a b c < d^2$ with $a, b, c \ge 2$,
then `¬ IsHalfFactorialMonoid (ImaginaryOrder 1 d)`. -/
theorem not_isHalfFactorialMonoid_of_sq_sub_eq_mul_three
    (hd0 : d < 0) (hd : d % 4 ≠ 1) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (heq : k ^ 2 - d = a * b * c) (hlt : k ^ 2 - d < d ^ 2) :
    ¬ IsHalfFactorialMonoid (ImaginaryOrder 1 d) := by
  rw [(equivMaximalZsqrtd hd).toMulEquiv.isHalfFactorialMonoid_iff]
  exact Zsqrtd.not_isHalfFactorialMonoid_of_sq_sub_eq_mul_three hd0 ha hb hc heq hlt

/-- Non-vacuity witness: at $d = -7$, `ImaginaryOrder 1 (-7)` is a UFD. -/
theorem uniqueFactorizationMonoid_one_neg_seven :
    UniqueFactorizationMonoid (ImaginaryOrder 1 (-7)) := by
  have : Fact (¬ IsSquare (-7 : ℤ)) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]⟩
  have hsf : Squarefree (-7 : ℤ) :=
    Int.squarefree_natAbs.mp (by decide : Nat.Prime 7).squarefree
  exact (classNumber_eq_one_iff_uniqueFactorizationMonoid hsf).mp
    (classNumber_eq_one_of_mod_four_eq_one_of_natAbs_le_nine (by decide) (by decide))

/-- Non-vacuity witness: at $d = -7$, `ImaginaryOrder 1 (-7)` is a half-factorial monoid. -/
theorem isHalfFactorialMonoid_one_neg_seven :
    IsHalfFactorialMonoid (ImaginaryOrder 1 (-7)) := by
  have : IsDomain (ImaginaryOrder 1 (-7)) := isDomain one_ne_zero (by decide)
  have := uniqueFactorizationMonoid_one_neg_seven
  infer_instance

/-- Non-tautology witness: at $d = -23$, `ImaginaryOrder 1 (-23)` is not half-factorial. -/
theorem not_isHalfFactorialMonoid_one_neg_twentyThree :
    ¬ IsHalfFactorialMonoid (ImaginaryOrder 1 (-23)) :=
  not_isHalfFactorialMonoid_of_mod_eight_eq_one (by decide) (by decide)

/-- Non-tautology witness: at $d = -14$, `ImaginaryOrder 1 (-14)` is not half-factorial. -/
theorem not_isHalfFactorialMonoid_one_neg_fourteen :
    ¬ IsHalfFactorialMonoid (ImaginaryOrder 1 (-14)) :=
  not_isHalfFactorialMonoid_of_sq_sub_eq_mul_three (k := 2) (a := 2) (b := 3) (c := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end ImaginaryOrder

section IntegralModelCorollaries

variable {d k p a b c : ℤ}

/-- Inert-prime divisor obstruction on `QuadraticAlgebra ℤ ((d - 1) / 4) 1`. -/
theorem not_uniqueFactorizationMonoid_of_prime_dvd_eulerRabinowitschPoly
    (hd0 : d < 0) (hd : d % 4 = 1) (hp : Prime p) (hp_pos : 0 < p)
    (hlt : p < (1 - d) / 4) (hdvd : p ∣ Zsqrtd.eulerRabinowitschPoly d k) :
    ¬ UniqueFactorizationMonoid (QuadraticAlgebra ℤ ((d - 1) / 4) 1) := fun h ↦
  ImaginaryOrder.not_uniqueFactorizationMonoid_of_prime_dvd_eulerRabinowitschPoly
    hd0 hd hp hp_pos hlt hdvd
    ((PaperLib.QuadraticAlgebra.ImaginaryOrder.equivModelOfModFourEqOne
      hd).symm.toMulEquiv.uniqueFactorizationMonoid h)

/-- Rabinowitsch necessity on `QuadraticAlgebra ℤ ((d - 1) / 4) 1`. -/
theorem prime_eulerRabinowitschPoly_of_uniqueFactorizationMonoid
    (hd3 : d < -3) (hd : d % 4 = 1)
    (hufm : UniqueFactorizationMonoid (QuadraticAlgebra ℤ ((d - 1) / 4) 1))
    (hlt : Zsqrtd.eulerRabinowitschPoly d k < ((1 - d) / 4) ^ 2) :
    Prime (Zsqrtd.eulerRabinowitschPoly d k) :=
  ImaginaryOrder.prime_eulerRabinowitschPoly_of_uniqueFactorizationMonoid hd3 hd
    ((PaperLib.QuadraticAlgebra.ImaginaryOrder.equivModelOfModFourEqOne
      hd).symm.toMulEquiv.uniqueFactorizationMonoid hufm)
    hlt

/-- **Rabinowitsch class-number-one necessity theorem**: for squarefree $d < -3$ with
$d \equiv 1 \pmod 4$, `NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1` implies
`Prime (Zsqrtd.eulerRabinowitschPoly d k)` whenever $e_d(k) < ((1 - d) / 4)^2$. -/
theorem prime_eulerRabinowitschPoly_of_classNumber_eq_one
    [Fact (¬ IsSquare d)] (hsf : Squarefree d) (hd3 : d < -3) (hd : d % 4 = 1)
    (hcl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    (hlt : Zsqrtd.eulerRabinowitschPoly d k < ((1 - d) / 4) ^ 2) :
    Prime (Zsqrtd.eulerRabinowitschPoly d k) :=
  prime_eulerRabinowitschPoly_of_uniqueFactorizationMonoid hd3 hd
    ((classNumber_eq_one_iff_uniqueFactorizationMonoid_of_mod_four_eq_one hsf hd).mp hcl) hlt

/-- **Rabinowitsch class-number-one necessity on $[0, (1 - d) / 4 - 2]$**: for squarefree
$d \le -7$ with $d \equiv 1 \pmod 4$ and class number $1$, $e_d(k)$ is prime for all
$0 \le k \le (1 - d) / 4 - 2$. -/
theorem prime_eulerRabinowitschPoly_of_classNumber_eq_one_of_le
    [Fact (¬ IsSquare d)] (hsf : Squarefree d) (hd7 : d ≤ -7) (hd : d % 4 = 1)
    (hcl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1)
    (hk0 : 0 ≤ k) (hkm : k ≤ (1 - d) / 4 - 2) :
    Prime (Zsqrtd.eulerRabinowitschPoly d k) :=
  ImaginaryOrder.prime_eulerRabinowitschPoly_of_uniqueFactorizationMonoid_of_le hd7 hd
    ((PaperLib.QuadraticAlgebra.ImaginaryOrder.classNumber_eq_one_iff_uniqueFactorizationMonoid
      hsf).mp hcl) hk0 hkm

/-- For every $d < -7$ with $d \equiv 1 \pmod 8$, `QuadraticAlgebra ℤ ((d - 1) / 4) 1` is not a
UFD. -/
theorem not_uniqueFactorizationMonoid_of_mod_eight_eq_one (hd7 : d < -7) (hd8 : d % 8 = 1) :
    ¬ UniqueFactorizationMonoid (QuadraticAlgebra ℤ ((d - 1) / 4) 1) := fun h ↦
  ImaginaryOrder.not_uniqueFactorizationMonoid_of_mod_eight_eq_one hd7 hd8
    ((PaperLib.QuadraticAlgebra.ImaginaryOrder.equivModelOfModFourEqOne
      (by omega)).symm.toMulEquiv.uniqueFactorizationMonoid h)

/-- For $d < 0$ with $d \equiv 1 \pmod 4$, $e_d(k) = a b c < ((1 - d) / 4)^2$ ($a, b, c \ge 2$)
implies `¬ IsHalfFactorialMonoid (QuadraticAlgebra ℤ ((d - 1) / 4) 1)`. -/
theorem not_isHalfFactorialMonoid_of_eulerRabinowitschPoly_eq_mul_three
    (hd0 : d < 0) (hd : d % 4 = 1) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (heq : Zsqrtd.eulerRabinowitschPoly d k = a * b * c)
    (hlt : Zsqrtd.eulerRabinowitschPoly d k < ((1 - d) / 4) ^ 2) :
    ¬ IsHalfFactorialMonoid (QuadraticAlgebra ℤ ((d - 1) / 4) 1) := by
  rw [← (PaperLib.QuadraticAlgebra.ImaginaryOrder.equivModelOfModFourEqOne
    hd).toMulEquiv.isHalfFactorialMonoid_iff]
  exact ImaginaryOrder.not_isHalfFactorialMonoid_of_eulerRabinowitschPoly_eq_mul_three
    hd0 hd ha hb hc heq hlt

/-- For every $d < -15$ with $d \equiv 1 \pmod 8$,
`¬ IsHalfFactorialMonoid (QuadraticAlgebra ℤ ((d - 1) / 4) 1)`. -/
theorem not_isHalfFactorialMonoid_of_mod_eight_eq_one (hd15 : d < -15) (hd8 : d % 8 = 1) :
    ¬ IsHalfFactorialMonoid (QuadraticAlgebra ℤ ((d - 1) / 4) 1) := by
  rw [← (PaperLib.QuadraticAlgebra.ImaginaryOrder.equivModelOfModFourEqOne
    (by omega)).toMulEquiv.isHalfFactorialMonoid_iff]
  exact ImaginaryOrder.not_isHalfFactorialMonoid_of_mod_eight_eq_one hd15 hd8

end IntegralModelCorollaries

end QuadraticAlgebra

end EulerRabinowitschCriteria

section HeegnerAndStarkCertificates

namespace Zsqrtd

/-- **Euler–Rabinowitsch prime-generating theorem for Heegner numbers**: for every Heegner number
$d \in \mathrm{TauCeti.heegnerNumbers}$ with $-d \equiv 1 \pmod 4$ and every integer $k$ with
$0 \le k \le (1 + d) / 4 - 2$, `Zsqrtd.eulerRabinowitschPoly (-d) k` is prime in $\mathbb{Z}$
(including Euler's polynomial $k^2 + k + 41$ for $0 \le k \le 39$ at $d = 163$). -/
theorem prime_eulerRabinowitschPoly_neg_of_mem_heegnerNumbers {d : ℕ} {k : ℤ}
    (hd : d ∈ TauCeti.heegnerNumbers) (hd4 : (-(d : ℤ)) % 4 = 1)
    (hk0 : 0 ≤ k) (hkm : k ≤ (1 + (d : ℤ)) / 4 - 2) :
    Prime (eulerRabinowitschPoly (-(d : ℤ)) k) := by
  have hd7 : 7 ≤ d := by
    have hmem := TauCeti.mem_heegnerNumbers.mp hd
    omega
  have : NeZero d := ⟨by omega⟩
  have : Fact (¬ IsSquare (-(d : ℤ))) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]⟩
  have hsf : Squarefree (-(d : ℤ)) :=
    Int.squarefree_natAbs.mp (by simpa using TauCeti.squarefree_of_mem_heegnerNumbers hd)
  exact QuadraticAlgebra.prime_eulerRabinowitschPoly_of_classNumber_eq_one_of_le
    hsf (by omega) hd4 (TauCeti.classNumber_eq_one_of_mem_heegnerNumbers hd) hk0
    (by simpa [sub_neg_eq_add] using hkm)

end Zsqrtd

namespace QuadraticAlgebra

/-- The $9$ negative Heegner radicands $\mathcal{D}_1 = \{-d \mid d \in
\mathrm{TauCeti.heegnerNumbers}\}$ whose fields $\mathbb{Q}(\sqrt{d_0})$ have class number $1$. -/
def heegnerRadicands : Finset ℤ :=
  TauCeti.heegnerNumbers.map ⟨fun d : ℕ ↦ -(d : ℤ), fun _ _ h ↦ Nat.cast_injective (neg_inj.mp h)⟩

/-- Definitional formula for `QuadraticAlgebra.heegnerRadicands`. -/
lemma heegnerRadicands_def :
    heegnerRadicands = TauCeti.heegnerNumbers.map
      ⟨fun d : ℕ ↦ -(d : ℤ), fun _ _ h ↦ Nat.cast_injective (neg_inj.mp h)⟩ := rfl

/-- Membership in `QuadraticAlgebra.heegnerRadicands` characterizes negated Heegner numbers. -/
@[simp, grind =] lemma mem_heegnerRadicands_iff {d : ℤ} :
    d ∈ heegnerRadicands ↔ ∃ n ∈ TauCeti.heegnerNumbers, -(n : ℤ) = d := Finset.mem_map

/-- Explicit roster $\{-1, -2, -3, -7, -11, -19, -43, -67, -163\}$ of `heegnerRadicands`. -/
theorem heegnerRadicands_eq :
    heegnerRadicands = {-1, -2, -3, -7, -11, -19, -43, -67, -163} := by
  ext x
  simp only [mem_heegnerRadicands_iff, TauCeti.mem_heegnerNumbers, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨fun ⟨_, h, hx⟩ ↦ by omega, fun h ↦ ⟨x.natAbs, by omega, by omega⟩⟩

/-- `QuadraticAlgebra.heegnerRadicands` has cardinality $9$. -/
@[simp] theorem card_heegnerRadicands : heegnerRadicands.card = 9 := by
  rw [heegnerRadicands_eq]; decide

end QuadraticAlgebra

/-- `TauCeti.heegnerNumbers` has cardinality $9$. -/
@[simp] theorem TauCeti.card_heegnerNumbers : TauCeti.heegnerNumbers.card = 9 := by
  have := QuadraticAlgebra.card_heegnerRadicands
  rwa [QuadraticAlgebra.heegnerRadicands_def, Finset.card_map] at this

namespace QuadraticAlgebra

/-- Every $d \in \mathrm{heegnerRadicands}$ is strictly negative. -/
theorem neg_of_mem_heegnerRadicands {d : ℤ} (hd : d ∈ heegnerRadicands) : d < 0 := by
  obtain ⟨n, hn, rfl⟩ := mem_heegnerRadicands_iff.mp hd
  have := TauCeti.mem_heegnerNumbers.mp hn; omega

/-- Every $d \in \mathrm{heegnerRadicands}$ is squarefree in $\mathbb{Z}$. -/
theorem squarefree_of_mem_heegnerRadicands {d : ℤ} (hd : d ∈ heegnerRadicands) : Squarefree d := by
  obtain ⟨n, hn, rfl⟩ := mem_heegnerRadicands_iff.mp hd
  exact Int.squarefree_natAbs.mp (by simpa using TauCeti.squarefree_of_mem_heegnerNumbers hn)

/-- The $18$ negative squarefree integers $d$ for which the ring of integers of
$\mathbb{Q}(\sqrt{d})$ has class number $2$ (Baker–Stark). -/
def starkClassNumberTwoNumbers : Finset ℤ :=
  {-5, -6, -10, -13, -15, -22, -35, -37, -51, -58, -91, -115, -123, -187, -235, -267, -403, -427}

/-- Definitional formula for `QuadraticAlgebra.starkClassNumberTwoNumbers`. -/
lemma starkClassNumberTwoNumbers_def : starkClassNumberTwoNumbers =
    {-5, -6, -10, -13, -15, -22, -35, -37, -51, -58, -91, -115, -123, -187, -235, -267, -403,
      -427} := rfl

/-- `heegnerRadicands` and `starkClassNumberTwoNumbers` are disjoint finite sets. -/
theorem disjoint_heegnerRadicands_starkClassNumberTwoNumbers :
    Disjoint heegnerRadicands starkClassNumberTwoNumbers := by
  rw [heegnerRadicands_eq]; decide

/-- `starkClassNumberTwoNumbers` has cardinality $18$. -/
@[simp] theorem card_starkClassNumberTwoNumbers : starkClassNumberTwoNumbers.card = 18 := by decide

/-- Every $d \in \mathrm{starkClassNumberTwoNumbers}$ is strictly negative. -/
theorem neg_of_mem_starkClassNumberTwoNumbers {d : ℤ} (hd : d ∈ starkClassNumberTwoNumbers) :
    d < 0 := by
  have hall : ∀ x ∈ starkClassNumberTwoNumbers, x < 0 := by decide
  exact hall d hd

/-- Every $d \in \mathrm{starkClassNumberTwoNumbers}$ is squarefree. -/
theorem squarefree_of_mem_starkClassNumberTwoNumbers {d : ℤ}
    (hd : d ∈ starkClassNumberTwoNumbers) : Squarefree d := by
  have hall : ∀ x ∈ starkClassNumberTwoNumbers, Squarefree x.natAbs := by decide +kernel
  exact Int.squarefree_natAbs.mp (hall d hd)

/-- For every $d \in \mathrm{starkClassNumberTwoNumbers}$ with $d \equiv 1 \pmod 4$, there exist
$k \in \{0, 1, 2, 3, 4\}$ and a prime $0 < p < (1 - d) / 4$ dividing
`Zsqrtd.eulerRabinowitschPoly d k`. -/
theorem exists_prime_dvd_eulerRabinowitschPoly_of_mem_starkClassNumberTwoNumbers {d : ℤ}
    (hd : d ∈ starkClassNumberTwoNumbers) (hd4 : d % 4 = 1) :
    ∃ k ∈ ({0, 1, 2, 3, 4} : Finset ℤ), ∃ p ∈ ({2, 3, 5, 7, 11} : Finset ℤ),
      Prime p ∧ 0 < p ∧ p < (1 - d) / 4 ∧ p ∣ Zsqrtd.eulerRabinowitschPoly d k := by
  have hall : ∀ x ∈ starkClassNumberTwoNumbers, x % 4 = 1 →
      ∃ k ∈ ({0, 1, 2, 3, 4} : Finset ℤ), ∃ p ∈ ({2, 3, 5, 7, 11} : Finset ℤ),
        Nat.Prime p.natAbs ∧ 0 < p ∧ p < (1 - x) / 4 ∧
          p ∣ Zsqrtd.eulerRabinowitschPoly x k := by decide
  obtain ⟨k, hk, p, hp, hp_nat, hp0, hlt, hdvd⟩ := hall d hd hd4
  exact ⟨k, hk, p, hp, Int.prime_iff_natAbs_prime.mpr hp_nat, hp0, hlt, hdvd⟩

namespace ImaginaryOrder

open PaperLib.QuadraticAlgebra (ImaginaryOrder)

/-- For every $d \in \mathrm{starkClassNumberTwoNumbers}$, `ImaginaryOrder 1 d` is not a UFD. -/
theorem not_uniqueFactorizationMonoid_of_mem_starkClassNumberTwoNumbers
    {d : ℤ} (hd : d ∈ starkClassNumberTwoNumbers) :
    ¬ UniqueFactorizationMonoid (ImaginaryOrder 1 d) := by
  by_cases hd4 : d % 4 = 1
  · obtain ⟨k, _, p, _, hp, hp_pos, hlt, hdvd⟩ :=
      exists_prime_dvd_eulerRabinowitschPoly_of_mem_starkClassNumberTwoNumbers hd hd4
    exact not_uniqueFactorizationMonoid_of_prime_dvd_eulerRabinowitschPoly
      (neg_of_mem_starkClassNumberTwoNumbers hd) hd4 hp hp_pos hlt hdvd
  · have hlt : ∀ x ∈ starkClassNumberTwoNumbers, x < -2 := by decide
    exact not_uniqueFactorizationMonoid_of_mod_four_ne_one (hlt d hd) hd4

end ImaginaryOrder

end QuadraticAlgebra

private lemma nat_exists_dvd_of_eq_mul_two {q y z C : ℕ} (hy : 2 ≤ y) (hz : 2 ≤ z)
    (hq : q = y * z) (hlt : q < C * C) :
    ∃ w ∈ List.range C, 2 ≤ w ∧ w * w ≤ q ∧ w ∣ q := by
  by_cases hyz : y ≤ z
  · exact ⟨y, List.mem_range.mpr (by nlinarith), hy, hq ▸ Nat.mul_le_mul_left y hyz, ⟨z, hq⟩⟩
  · exact ⟨z, List.mem_range.mpr (by nlinarith), hz, hq ▸ Nat.mul_le_mul_right z (by omega),
      ⟨y, by rw [hq, mul_comm]⟩⟩

private lemma nat_exists_dvd_of_eq_mul_three {n a b c B C : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) (hn : n = a * b * c) (hB : n < B * B * B) (hC : n < 2 * (C * C)) :
    ∃ x ∈ List.range B, 2 ≤ x ∧ x ∣ n ∧
      ∃ w ∈ List.range C, 2 ≤ w ∧ w * w ≤ n / x ∧ w ∣ n / x := by
  have step {x y z : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z) (hxB : x < B)
      (hn' : n = x * (y * z)) :
      ∃ u ∈ List.range B, 2 ≤ u ∧ u ∣ n ∧
        ∃ w ∈ List.range C, 2 ≤ w ∧ w * w ≤ n / u ∧ w ∣ n / u := by
    have hq : n / x = y * z := Nat.div_eq_of_eq_mul_right (by omega) hn'
    exact ⟨x, List.mem_range.mpr hxB, hx, ⟨y * z, hn'⟩,
      nat_exists_dvd_of_eq_mul_two hy hz hq (by rw [hq]; nlinarith)⟩
  have h1 : a < B ∨ b < B ∨ c < B := by
    by_contra! hge; rcases hge with ⟨haB, hbB, hcB⟩; have : B * B ≤ a * b := by nlinarith
    nlinarith
  rcases h1 with haB | hbB | hcB
  · exact step ha hb hc haB (by rw [hn]; ring)
  · exact step hb ha hc hbB (by rw [hn]; ring)
  · exact step hc ha hb hcB (by rw [hn]; ring)

private def hasAtMostTwoFactorsTrialDivBool (n B C : ℕ) : Bool :=
  decide (n < B * B * B) && decide (n < 2 * (C * C)) &&
    (List.range B).all fun x ↦
      decide ¬(2 ≤ x ∧ x ∣ n) ||
        (List.range C).all fun w ↦ decide ¬((2 ≤ w ∧ w * w ≤ n / x) ∧ w ∣ n / x)

private lemma not_eq_mul_three_of_hasAtMostTwoFactorsTrialDivBool {n a b c B C : ℕ}
    (h : hasAtMostTwoFactorsTrialDivBool n B C = true)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) : n ≠ a * b * c := by
  intro hn
  simp only [hasAtMostTwoFactorsTrialDivBool, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨x, hx_mem, hx2, hxdvd, w, hw_mem, hw2, hwle, hwdvd⟩ :=
    nat_exists_dvd_of_eq_mul_three ha hb hc hn h.1.1 h.1.2
  rcases h.2 x hx_mem with hx_not | hw_all
  · exact hx_not ⟨hx2, hxdvd⟩
  · exact hw_all w hw_mem ⟨⟨hw2, hwle⟩, hwdvd⟩

private lemma forall_lt_of_range_all {p : ℕ → Bool} {m : ℕ}
    (h : (List.range m).all p = true) : ∀ k < m, p k = true := by
  intro k hk; rw [List.all_eq_true] at h; exact h k (List.mem_range.mpr hk)

private lemma forall_lt_add_of_range_all {p : ℕ → Bool} {a m : ℕ}
    (h1 : ∀ k < a, p k = true)
    (h2 : ((List.range m).all fun j ↦ p (a + j)) = true) :
    ∀ k < a + m, p k = true := by
  intro k hk
  by_cases hka : k < a
  · exact h1 k hka
  · rw [List.all_eq_true] at h2
    simpa [Nat.add_sub_of_le (by omega : a ≤ k)] using h2 (k - a) (List.mem_range.mpr (by omega))

private lemma trialDiv_stark_of_mem {d : ℤ}
    (hd : d ∈ ([-15, -35, -51, -91, -115, -123, -187, -235, -267, -403, -427] : List ℤ)) :
    ∀ k < ((1 - d) / 4 - 1).toNat,
      hasAtMostTwoFactorsTrialDivBool (Zsqrtd.eulerRabinowitschPoly d k).natAbs 23 75 = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forall_lt_of_range_all (m := 3) (by decide)
  · exact forall_lt_of_range_all (m := 8) (by decide)
  · exact forall_lt_of_range_all (m := 12) (by decide)
  · exact forall_lt_of_range_all (m := 22) (by decide)
  · exact forall_lt_add_of_range_all (a := 20) (m := 8)
      (forall_lt_of_range_all (m := 20) (by decide)) (by decide)
  · exact forall_lt_add_of_range_all (a := 20) (m := 10)
      (forall_lt_of_range_all (m := 20) (by decide)) (by decide)
  · exact forall_lt_add_of_range_all (a := 23) (m := 23)
      (forall_lt_of_range_all (m := 23) (by decide)) (by decide)
  · exact forall_lt_add_of_range_all (a := 40) (m := 18)
      (forall_lt_add_of_range_all (a := 20) (m := 20)
        (forall_lt_of_range_all (m := 20) (by decide)) (by decide)) (by decide)
  · exact forall_lt_add_of_range_all (a := 44) (m := 22)
      (forall_lt_add_of_range_all (a := 22) (m := 22)
        (forall_lt_of_range_all (m := 22) (by decide)) (by decide)) (by decide)
  · exact forall_lt_add_of_range_all (a := 75) (m := 25)
      (forall_lt_add_of_range_all (a := 50) (m := 25)
        (forall_lt_add_of_range_all (a := 25) (m := 25)
          (forall_lt_of_range_all (m := 25) (by decide)) (by decide)) (by decide)) (by decide)
  · exact forall_lt_add_of_range_all (a := 86) (m := 20)
      (forall_lt_add_of_range_all (a := 66) (m := 20)
        (forall_lt_add_of_range_all (a := 44) (m := 22)
          (forall_lt_add_of_range_all (a := 22) (m := 22)
            (forall_lt_of_range_all (m := 22) (by decide)) (by decide)) (by decide))
        (by decide)) (by decide)

namespace Zsqrtd

/-- For every $d \in \mathrm{QuadraticAlgebra.starkClassNumberTwoNumbers}$ with $d \equiv 1 \pmod 4$
and every integer $0 \le k \le (1 - d) / 4 - 2$, `Zsqrtd.eulerRabinowitschPoly d k` cannot be
factored as $a b c$ with $a, b, c \ge 2$. -/
theorem not_eulerRabinowitschPoly_mul_three_of_mem_starkClassNumberTwoNumbers
    {d k a b c : ℤ} (hd : d ∈ QuadraticAlgebra.starkClassNumberTwoNumbers) (hd4 : d % 4 = 1)
    (hk0 : 0 ≤ k) (hkm : k ≤ (1 - d) / 4 - 2) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    eulerRabinowitschPoly d k ≠ a * b * c := by
  intro heq
  have hd0 : d < 0 := QuadraticAlgebra.neg_of_mem_starkClassNumberTwoNumbers hd
  have hd_all : ∀ x ∈ QuadraticAlgebra.starkClassNumberTwoNumbers, x % 4 = 1 →
      x ∈ ([-15, -35, -51, -91, -115, -123, -187, -235, -267, -403, -427] : List ℤ) := by decide
  lift k to ℕ using hk0; lift a to ℕ using (by omega)
  lift b to ℕ using (by omega); lift c to ℕ using (by omega)
  have hcert := trialDiv_stark_of_mem (hd_all d hd hd4) k (by omega)
  have hn_eq : (eulerRabinowitschPoly d k).natAbs = a * b * c := by
    rw [heq, ← Int.natCast_mul, ← Int.natCast_mul, Int.natAbs_natCast]
  exact not_eq_mul_three_of_hasAtMostTwoFactorsTrialDivBool hcert
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hc) hn_eq

end Zsqrtd

end HeegnerAndStarkCertificates
