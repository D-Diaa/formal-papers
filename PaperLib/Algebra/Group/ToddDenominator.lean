module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Nilpotent.Defs

import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Universal Todd Denominators, Factorial Localizations, and Graded Ring Units

This module develops universal prime-exponent Todd denominators, factorial and radical-equivalent
away localizations, and nilpotent-perturbation unit criteria in bounded nonnegatively graded rings:

1. *Universal Todd Denominators*:
   Defines the universal Todd denominator
   $T_m = \prod_{p \le m + 1,\, p \text{ prime}} p^{\lfloor m / (p - 1) \rfloor}$
   (`Nat.toddDenominator`), proves its `finprod` characterization over all prime numbers
   (`Nat.toddDenominator_eq_finprod`), evaluates $T_0 = 1$, $T_1 = 2$, $T_2 = 12$, $T_3 = 24$, and
   establishes positivity and prime divisor bounds ($p \le m + 1$, and $p \le 2d$ for
   $1 \le m \le d$).
2. *Factorial Units and Away Localizations*:
   Proves invertibility of natural-number casts from divisibility and prime-factor invertibility
   (`Nat.isUnit_cast_of_dvd_unit`, `Nat.isUnit_cast_of_prime_dvd`), deduces invertibility of
   $(m! : S)$ ($m \le 2d$) and $(T_m : S)$ ($m \le d$) whenever $((2d)! : S)$ is a unit and inside
   `IsLocalization.Away`, constructs canonical $R$-algebra homomorphisms along factorial away
   localization towers (`IsLocalization.Away.factorialTowerAlgHom`), and establishes the equivalence
   `IsLocalization.Away (24 : R) S ↔ IsLocalization.Away (6 : R)` together with the canonical
   $R$-algebra isomorphism $R[1/24] \simeq_R R[1/6]$ (`IsLocalization.Away.twentyFourAlgEquivSix`).
3. *Bounded Nonnegatively Graded Ring Units*:
   Proves that in an $\mathbb{N}$-graded ring bounded in degree $\le d$, subtracting the degree-$0$
   projection produces an element whose $(d + 1)$-st power vanishes
   (`GradedRing.sub_projZero_pow_succ_eq_zero_of_bdd`), yielding the degree-$0$ unit criterion
   `GradedRing.isUnit_iff_isUnit_projZero_of_bdd` in commutative bounded $\mathbb{N}$-graded rings.

## Main declarations

- `Nat.toddDenominator`, `Nat.toddDenominator_eq_finprod`,
  `Nat.le_add_one_of_prime_dvd_toddDenominator`, `Nat.le_two_mul_of_prime_dvd_toddDenominator`
- `Nat.isUnit_cast_of_dvd_unit`, `Nat.isUnit_cast_of_prime_dvd`,
  `Nat.isUnit_factorial_of_le`, `Nat.isUnit_factorial_of_le_of_isUnit_two_mul`,
  `Nat.isUnit_toddDenominator_of_le_of_isUnit_two_mul`, `Nat.two_mul_one_factorial`,
  `Nat.two_mul_two_factorial`, `Nat.isUnit_twentyFour_iff_isUnit_six`,
  `Nat.not_isUnit_toddDenominator_int`
- `IsLocalization.Away.isUnit_factorial_of_le`,
  `IsLocalization.Away.isUnit_factorial_of_le_two_mul`,
  `IsLocalization.Away.isUnit_toddDenominator_of_le`,
  `IsLocalization.Away.factorialTowerAlgHom`, `IsLocalization.Away.twentyFour_iff_six`,
  `IsLocalization.Away.twentyFourAlgEquivSix`, `IsLocalization.Away.nontrivial_twentyFour_int`
- `GradedRing.sub_projZero_pow_succ_eq_zero_of_bdd`, `GradedRing.isNilpotent_sub_projZero_of_bdd`,
  `GradedRing.isUnit_iff_isUnit_projZero_of_bdd`, `GradedRing.isUnit_of_isUnit_projZero_of_bdd`
-/

@[expose] public section

namespace Nat

/-- For $m \in \mathbb{N}$, `Nat.toddDenominator m` is the universal prime-exponent Todd denominator
$T_m = \prod_{p \le m + 1,\, p \text{ prime}} p^{\lfloor m / (p - 1) \rfloor} \in \mathbb{N}$. -/
def toddDenominator (m : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (m + 2)).filter Nat.Prime, p ^ (m / (p - 1))

/-- Definitional unfolding of `Nat.toddDenominator m` as the finite product over primes
$p \le m + 1$ of $p^{\lfloor m / (p - 1) \rfloor}$. -/
theorem toddDenominator_def (m : ℕ) :
    toddDenominator m = ∏ p ∈ (Finset.range (m + 2)).filter Nat.Prime, p ^ (m / (p - 1)) :=
  rfl

private lemma prime_pow_div_pred_eq_one_of_gt {m p : ℕ} (hp : m + 1 < p) :
    p ^ (m / (p - 1)) = 1 := by
  have hdiv : m / (p - 1) = 0 := Nat.div_eq_of_lt (by omega)
  rw [hdiv, pow_zero]

/-- Characterization of `Nat.toddDenominator m` as the finitely supported product over all prime
numbers $p \in \mathbb{N}$ of $p^{\lfloor m / (p - 1) \rfloor}$. -/
theorem toddDenominator_eq_finprod (m : ℕ) :
    toddDenominator m = ∏ᶠ (p : ℕ) (_ : p.Prime), p ^ (m / (p - 1)) := by
  let f : ℕ → ℕ := fun p ↦ if p.Prime then p ^ (m / (p - 1)) else 1
  have hsupp : Function.mulSupport f ⊆ (Finset.range (m + 2)).filter Nat.Prime := by
    intro p hp
    rw [Function.mem_mulSupport] at hp
    by_cases hpr : p.Prime
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hpr⟩
      by_contra hle
      have hgt : m + 1 < p := by omega
      exact hp (by simp [f, hpr, prime_pow_div_pred_eq_one_of_gt hgt])
    · exact False.elim (hp (by simp [f, hpr]))
  have hfin : ∏ᶠ (p : ℕ) (_ : p.Prime), p ^ (m / (p - 1)) = ∏ᶠ p, f p := by
    refine finprod_congr fun p ↦ ?_
    by_cases hpr : p.Prime <;> simp [f, hpr]
  rw [hfin, finprod_eq_prod_of_mulSupport_subset f hsupp, toddDenominator_def]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  simp [f, hp.2]

/-- The $0$-th universal Todd denominator is $T_0 = 1$. -/
@[simp, grind =]
theorem toddDenominator_zero : toddDenominator 0 = 1 := by decide

/-- The $1$-st universal Todd denominator is $T_1 = 2$. -/
@[simp, grind =]
theorem toddDenominator_one : toddDenominator 1 = 2 := by decide

/-- The $2$-nd universal Todd denominator is $T_2 = 12$. -/
@[simp, grind =]
theorem toddDenominator_two : toddDenominator 2 = 12 := by decide

/-- The $3$-rd universal Todd denominator is $T_3 = 24$. -/
@[simp, grind =]
theorem toddDenominator_three : toddDenominator 3 = 24 := by decide

/-- Every universal Todd denominator $T_m$ is nonzero. -/
theorem toddDenominator_ne_zero (m : ℕ) : toddDenominator m ≠ 0 := by
  rw [toddDenominator_def]
  refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  exact pow_ne_zero _ hp.2.ne_zero

/-- Every universal Todd denominator $T_m$ is strictly positive. -/
theorem toddDenominator_pos (m : ℕ) : 0 < toddDenominator m :=
  Nat.pos_of_ne_zero (toddDenominator_ne_zero m)

/-- `Nat.toddDenominator m` is nonzero for every $m \in \mathbb{N}$. -/
instance instNeZeroToddDenominator (m : ℕ) : NeZero (toddDenominator m) :=
  ⟨toddDenominator_ne_zero m⟩

/-- Every prime divisor $p$ of $T_m$ satisfies $p \le m + 1$. -/
theorem le_add_one_of_prime_dvd_toddDenominator {m p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ toddDenominator m) : p ≤ m + 1 := by
  rw [toddDenominator_def] at hdvd
  obtain ⟨q, hqmem, hqdvd⟩ := hp.prime.exists_mem_finset_dvd hdvd
  rw [Finset.mem_filter, Finset.mem_range] at hqmem
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqmem.2).mp (hp.dvd_of_dvd_pow hqdvd)
  omega

/-- For $1 \le d$ and $m \le d$, every prime divisor $p$ of $T_m$ satisfies $p \le 2d$. -/
theorem le_two_mul_of_prime_dvd_toddDenominator {d m p : ℕ} (hd : 1 ≤ d) (hm : m ≤ d)
    (hp : p.Prime) (hdvd : p ∣ toddDenominator m) : p ≤ 2 * d := by
  have h1 : p ≤ m + 1 := le_add_one_of_prime_dvd_toddDenominator hp hdvd
  omega

/-- In any semiring $S$, if $a \mid b$ in $\mathbb{N}$ and $(b : S)$ is a unit, then $(a : S)$ is a
unit. -/
theorem isUnit_cast_of_dvd_unit {S : Type*} [Semiring S] {a b : ℕ}
    (h : a ∣ b) (hb : IsUnit (b : S)) : IsUnit (a : S) := by
  rcases h with ⟨c, rfl⟩
  rw [Nat.cast_mul] at hb
  exact ((Nat.cast_commute a (c : S)).isUnit_mul_iff.mp hb).1

/-- In any semiring $S$, if $k \ne 0$ in $\mathbb{N}$ and every prime divisor of $k$ casts to a
unit in $S$, then $(k : S)$ is a unit. -/
theorem isUnit_cast_of_prime_dvd {S : Type*} [Semiring S] {k : ℕ}
    (hk : k ≠ 0) (hpr : ∀ p : ℕ, p.Prime → p ∣ k → IsUnit (p : S)) :
    IsUnit (k : S) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      simp
    · obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hk1
      rcases hdvd with ⟨q, rfl⟩
      have hq0 : q ≠ 0 := right_ne_zero_of_mul hk
      have hqlt : q < p * q := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hq0) hp.one_lt
      rw [Nat.cast_mul]
      exact (hpr p hp (dvd_mul_right p q)).mul
        (ih q hqlt hq0 fun r hr hrdvd ↦ hpr r hr (dvd_mul_of_dvd_right hrdvd p))

/-- In any semiring $S$, if $n \le N$ and $(N! : S)$ is a unit, then $(n! : S)$ is a unit. -/
theorem isUnit_factorial_of_le {S : Type*} [Semiring S] {n N : ℕ} (h : n ≤ N)
    (hN : IsUnit ((N.factorial : ℕ) : S)) : IsUnit ((n.factorial : ℕ) : S) :=
  isUnit_cast_of_dvd_unit (Nat.factorial_dvd_factorial h) hN

/-- In any semiring $S$, if $m \le 2d$ and $((2d)! : S)$ is a unit, then $(m! : S)$ is a unit. -/
theorem isUnit_factorial_of_le_of_isUnit_two_mul {S : Type*} [Semiring S] {m d : ℕ}
    (hm : m ≤ 2 * d) (hd : IsUnit (((2 * d).factorial : ℕ) : S)) :
    IsUnit ((m.factorial : ℕ) : S) :=
  isUnit_factorial_of_le hm hd

/-- In any semiring $S$, if $m \le d$ and $((2d)! : S)$ is a unit, then the universal Todd
denominator $(T_m : S)$ is a unit. -/
theorem isUnit_toddDenominator_of_le_of_isUnit_two_mul {S : Type*} [Semiring S] {m d : ℕ}
    (hm : m ≤ d) (hd : IsUnit (((2 * d).factorial : ℕ) : S)) :
    IsUnit ((toddDenominator m : ℕ) : S) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    simp
  · refine isUnit_cast_of_prime_dvd (toddDenominator_ne_zero m) fun p hp hpT ↦ ?_
    have hp2d : p ≤ 2 * d :=
      le_two_mul_of_prime_dvd_toddDenominator (Nat.one_le_iff_ne_zero.mpr hd0) hm hp hpT
    exact isUnit_cast_of_dvd_unit (hp.dvd_factorial.mpr hp2d) hd

/-- In any semiring $S$, $(24 : S)$ is a unit if and only if $(6 : S)$ is a unit. -/
theorem isUnit_twentyFour_iff_isUnit_six {S : Type*} [Semiring S] :
    IsUnit (24 : S) ↔ IsUnit (6 : S) := by
  have h24 : ((24 : ℕ) : S) = (24 : S) := by norm_num
  have h6 : ((6 : ℕ) : S) = (6 : S) := by norm_num
  rw [← h24, ← h6]
  refine ⟨isUnit_cast_of_dvd_unit (by decide : 6 ∣ 24), fun h6u ↦ ?_⟩
  have h6p : (((6 : ℕ) ^ 3 : ℕ) : S) = ((6 : ℕ) : S) ^ 3 := Nat.cast_pow 6 3
  exact isUnit_cast_of_dvd_unit (by decide : 24 ∣ 6 ^ 3) (h6p.symm ▸ h6u.pow 3)

/-- The factorial $(2 \cdot 1)!$ equals $2$. -/
theorem two_mul_one_factorial : (2 * 1).factorial = 2 := by decide

/-- The factorial $(2 \cdot 2)!$ equals $24$. -/
theorem two_mul_two_factorial : (2 * 2).factorial = 24 := by decide

/-- Non-vacuity witness on $\mathbb{Z}$: for every $m \ge 1$, the universal Todd denominator
$(T_m : \mathbb{Z})$ is not a unit in $\mathbb{Z}$. -/
theorem not_isUnit_toddDenominator_int {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsUnit ((toddDenominator m : ℕ) : ℤ) := by
  have hmem : 2 ∈ (Finset.range (m + 2)).filter Nat.Prime := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Nat.prime_two⟩
  have h2dvd : 2 ∣ toddDenominator m := by
    rw [toddDenominator_def]
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem (fun p ↦ p ^ (m / (p - 1))) hmem)
    exact dvd_pow_self 2 (by omega)
  have hpos : 0 < toddDenominator m := toddDenominator_pos m
  have hge2 : 2 ≤ toddDenominator m := Nat.le_of_dvd hpos h2dvd
  intro hu
  rcases Int.isUnit_iff.mp hu with h1 | hm1 <;> omega

end Nat

namespace IsLocalization.Away

section Semiring

variable (R : Type*) [CommSemiring R]

/-- In a localization $S$ of $R$ away from $(N! : R)$, $(n! : S)$ is a unit for every
$n \le N$. -/
theorem isUnit_factorial_of_le (S : Type*) [CommSemiring S] [Algebra R S]
    {n N : ℕ} [IsLocalization.Away (N.factorial : R) S] (h : n ≤ N) :
    IsUnit ((n.factorial : ℕ) : S) := by
  have hN : IsUnit ((N.factorial : ℕ) : S) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := S) (N.factorial : R)
  exact Nat.isUnit_factorial_of_le h hN

/-- In a localization $S$ of $R$ away from $((2d)! : R)$, $(m! : S)$ is a unit for every
$m \le 2d$. -/
theorem isUnit_factorial_of_le_two_mul (S : Type*) [CommSemiring S] [Algebra R S]
    {m d : ℕ} [IsLocalization.Away ((2 * d).factorial : R) S] (hm : m ≤ 2 * d) :
    IsUnit ((m.factorial : ℕ) : S) :=
  isUnit_factorial_of_le R S hm

/-- In a localization $S$ of $R$ away from $((2d)! : R)$, $(T_m : S)$ is a unit for every
$m \le d$. -/
theorem isUnit_toddDenominator_of_le (S : Type*) [CommSemiring S] [Algebra R S]
    {m d : ℕ} [IsLocalization.Away ((2 * d).factorial : R) S] (hm : m ≤ d) :
    IsUnit ((Nat.toddDenominator m : ℕ) : S) := by
  have hd : IsUnit (((2 * d).factorial : ℕ) : S) := by
    simpa only [map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (S := S) ((2 * d).factorial : R)
  exact Nat.isUnit_toddDenominator_of_le_of_isUnit_two_mul hm hd

/-- Canonical $R$-algebra homomorphism between away localizations $S_1 \to_R S_2$ at factorials
$n!$ and $N!$ for $n \le N$. -/
noncomputable def factorialTowerAlgHom {n N : ℕ}
    (S₁ S₂ : Type*) [CommSemiring S₁] [Algebra R S₁] [CommSemiring S₂] [Algebra R S₂]
    [IsLocalization.Away (n.factorial : R) S₁] [IsLocalization.Away (N.factorial : R) S₂]
    (h : n ≤ N) : S₁ →ₐ[R] S₂ :=
  IsLocalization.Away.liftAlgHom (n.factorial : R)
    (f := Algebra.ofId R S₂)
    (map_natCast (Algebra.ofId R S₂) n.factorial ▸ isUnit_factorial_of_le R S₂ h)

/-- Definitional unfolding of `IsLocalization.Away.factorialTowerAlgHom` via
`IsLocalization.Away.liftAlgHom`. -/
theorem factorialTowerAlgHom_def {n N : ℕ}
    (S₁ S₂ : Type*) [CommSemiring S₁] [Algebra R S₁] [CommSemiring S₂] [Algebra R S₂]
    [IsLocalization.Away (n.factorial : R) S₁] [IsLocalization.Away (N.factorial : R) S₂]
    (h : n ≤ N) :
    factorialTowerAlgHom R S₁ S₂ h =
      IsLocalization.Away.liftAlgHom (n.factorial : R) (f := Algebra.ofId R S₂)
        (map_natCast (Algebra.ofId R S₂) n.factorial ▸ isUnit_factorial_of_le R S₂ h) :=
  rfl

/-- `IsLocalization.Away.factorialTowerAlgHom` commutes with `algebraMap` from $R$. -/
@[grind =]
theorem factorialTowerAlgHom_algebraMap {n N : ℕ}
    (S₁ S₂ : Type*) [CommSemiring S₁] [Algebra R S₁] [CommSemiring S₂] [Algebra R S₂]
    [IsLocalization.Away (n.factorial : R) S₁] [IsLocalization.Away (N.factorial : R) S₂]
    (h : n ≤ N) (r : R) :
    factorialTowerAlgHom R S₁ S₂ h (algebraMap R S₁ r) = algebraMap R S₂ r :=
  AlgHom.commutes _ r

/-- An $R$-algebra $S$ is a localization of $R$ away from $(24 : R)$ if and only if it is a
localization of $R$ away from $(6 : R)$. -/
theorem twentyFour_iff_six (S : Type*) [CommSemiring S] [Algebra R S] :
    IsLocalization.Away (24 : R) S ↔ IsLocalization.Away (6 : R) S := by
  refine ⟨fun h24 ↦ ?_, fun h6 ↦ ?_⟩
  · refine IsLocalization.Away.mk (6 : R) ?_ (fun s ↦ ?_) (fun a b hab ↦ ?_)
    · simpa only [map_ofNat] using
        Nat.isUnit_twentyFour_iff_isUnit_six.mp
          (by simpa only [map_ofNat] using IsLocalization.Away.algebraMap_isUnit (S := S) (24 : R))
    · obtain ⟨k, a, hk⟩ := IsLocalization.Away.surj (24 : R) s
      refine ⟨3 * k, a * (3 : R) ^ (2 * k), ?_⟩
      have hpow : (6 : R) ^ (3 * k) = (24 : R) ^ k * (3 : R) ^ (2 * k) := by
        calc
          (6 : R) ^ (3 * k) = ((6 : R) ^ 3) ^ k := pow_mul (6 : R) 3 k
          _ = (24 * (3 : R) ^ 2) ^ k := by norm_num
          _ = (24 : R) ^ k * ((3 : R) ^ 2) ^ k := mul_pow _ _ _
          _ = (24 : R) ^ k * (3 : R) ^ (2 * k) := by rw [← pow_mul]
      calc
        s * algebraMap R S 6 ^ (3 * k) = s * algebraMap R S ((6 : R) ^ (3 * k)) := by rw [map_pow]
        _ = s * (algebraMap R S 24 ^ k * algebraMap R S ((3 : R) ^ (2 * k))) := by
          rw [hpow, map_mul, map_pow]
        _ = (s * algebraMap R S 24 ^ k) * algebraMap R S ((3 : R) ^ (2 * k)) := by rw [mul_assoc]
        _ = algebraMap R S (a * (3 : R) ^ (2 * k)) := by rw [hk, ← map_mul]
    · obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (24 : R) hab
      refine ⟨3 * k, ?_⟩
      have hpow : (6 : R) ^ (3 * k) = (3 : R) ^ (2 * k) * (24 : R) ^ k := by
        calc
          (6 : R) ^ (3 * k) = ((6 : R) ^ 3) ^ k := pow_mul (6 : R) 3 k
          _ = ((3 : R) ^ 2 * 24) ^ k := by norm_num
          _ = ((3 : R) ^ 2) ^ k * (24 : R) ^ k := mul_pow _ _ _
          _ = (3 : R) ^ (2 * k) * (24 : R) ^ k := by rw [← pow_mul]
      rw [hpow, mul_assoc, hk, ← mul_assoc]
  · refine IsLocalization.Away.mk (24 : R) ?_ (fun s ↦ ?_) (fun a b hab ↦ ?_)
    · simpa only [map_ofNat] using
        Nat.isUnit_twentyFour_iff_isUnit_six.mpr
          (by simpa only [map_ofNat] using IsLocalization.Away.algebraMap_isUnit (S := S) (6 : R))
    · obtain ⟨k, a, hk⟩ := IsLocalization.Away.surj (6 : R) s
      refine ⟨k, a * (4 : R) ^ k, ?_⟩
      have hpow : (24 : R) ^ k = (6 : R) ^ k * (4 : R) ^ k := by
        rw [← mul_pow]
        norm_num
      calc
        s * algebraMap R S 24 ^ k = s * algebraMap R S ((24 : R) ^ k) := by rw [map_pow]
        _ = (s * algebraMap R S 6 ^ k) * algebraMap R S ((4 : R) ^ k) := by
          rw [hpow, map_mul, map_pow, mul_assoc]
        _ = algebraMap R S (a * (4 : R) ^ k) := by rw [hk, ← map_mul]
    · obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (6 : R) hab
      refine ⟨k, ?_⟩
      have hpow : (24 : R) ^ k = (4 : R) ^ k * (6 : R) ^ k := by
        rw [← mul_pow]
        norm_num
      rw [hpow, mul_assoc, hk, ← mul_assoc]

/-- Canonical $R$-algebra isomorphism
`Localization.Away (24 : R) ≃ₐ[R] Localization.Away (6 : R)` identifying
$R[1/(2 \cdot 2)!] = R[1/24]$ with $R[1/6]$. -/
noncomputable def twentyFourAlgEquivSix :
    Localization.Away (24 : R) ≃ₐ[R] Localization.Away (6 : R) :=
  have : IsLocalization.Away (6 : R) (Localization.Away (24 : R)) :=
    (twentyFour_iff_six R (Localization.Away (24 : R))).mp inferInstance
  IsLocalization.algEquiv (Submonoid.powers (6 : R))
    (Localization.Away (24 : R)) (Localization.Away (6 : R))

/-- Definitional unfolding of `IsLocalization.Away.twentyFourAlgEquivSix` via
`IsLocalization.algEquiv`. -/
theorem twentyFourAlgEquivSix_def :
    twentyFourAlgEquivSix R =
      (have : IsLocalization.Away (6 : R) (Localization.Away (24 : R)) :=
        (twentyFour_iff_six R (Localization.Away (24 : R))).mp inferInstance
       IsLocalization.algEquiv (Submonoid.powers (6 : R))
         (Localization.Away (24 : R)) (Localization.Away (6 : R))) :=
  rfl

/-- `IsLocalization.Away.twentyFourAlgEquivSix` maps `algebraMap R (Localization.Away 24) r` to
`algebraMap R (Localization.Away 6) r`. -/
@[grind =]
theorem twentyFourAlgEquivSix_algebraMap (r : R) :
    twentyFourAlgEquivSix R (algebraMap R (Localization.Away (24 : R)) r) =
      algebraMap R (Localization.Away (6 : R)) r :=
  AlgEquiv.commutes _ r

/-- `(IsLocalization.Away.twentyFourAlgEquivSix R).symm` maps
`algebraMap R (Localization.Away 6) r` to `algebraMap R (Localization.Away 24) r`. -/
@[grind =]
theorem twentyFourAlgEquivSix_symm_algebraMap (r : R) :
    (twentyFourAlgEquivSix R).symm (algebraMap R (Localization.Away (6 : R)) r) =
      algebraMap R (Localization.Away (24 : R)) r :=
  AlgEquiv.commutes _ r

end Semiring

/-- Active nontriviality witness: $\mathbb{Z}[1/24]$ is a nontrivial commutative ring in which
$24$, $6$, and $T_m$ ($m \le 2$) are units. -/
theorem nontrivial_twentyFour_int : Nontrivial (Localization.Away (24 : ℤ)) := by
  have hle : Submonoid.powers (24 : ℤ) ≤ nonZeroDivisors ℤ := by
    rintro _ ⟨k, rfl⟩
    exact Submonoid.pow_mem _ (mem_nonZeroDivisors_of_ne_zero (by decide)) k
  have hinj : Function.Injective (algebraMap ℤ (Localization.Away (24 : ℤ))) :=
    IsLocalization.injective (Localization.Away (24 : ℤ)) hle
  exact hinj.nontrivial

end IsLocalization.Away

namespace GradedRing

open DirectSum

private lemma decompose_eq_zero_of_lt_pow {A σ : Type*} [Ring A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {x : A}
    (hx0 : (DirectSum.decompose 𝒜 x 0 : A) = 0) :
    ∀ k j : ℕ, j < k → (DirectSum.decompose 𝒜 (x ^ k) j : A) = 0
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, j, hj => by
    classical
    have hsum := DirectSum.sum_support_decompose 𝒜 x
    have hpow : x ^ (k + 1) =
        ∑ i ∈ (DirectSum.decompose 𝒜 x).support,
          ((DirectSum.decompose 𝒜 x i : 𝒜 i) : A) * x ^ k := by
      rw [pow_succ', ← Finset.sum_mul, hsum]
    have hproj : (DirectSum.decompose 𝒜 (x ^ (k + 1)) j : A) =
        GradedRing.proj 𝒜 j (x ^ (k + 1)) := rfl
    rw [hproj, hpow, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [GradedRing.proj_apply]
    by_cases hi0 : i = 0
    · subst hi0
      rw [hx0, zero_mul, DirectSum.decompose_zero, DFinsupp.zero_apply, ZeroMemClass.coe_zero]
    · have hmem : ((DirectSum.decompose 𝒜 x i : 𝒜 i) : A) ∈ 𝒜 i := SetLike.coe_mem _
      by_cases hij : i ≤ j
      · rw [DirectSum.coe_decompose_mul_of_left_mem_of_le 𝒜 hmem hij,
          decompose_eq_zero_of_lt_pow 𝒜 hx0 k (j - i) (by omega), mul_zero]
      · exact DirectSum.coe_decompose_mul_of_left_mem_of_not_le 𝒜 hmem hij

/-- In an $\mathbb{N}$-graded ring $A = \bigoplus_{i \ge 0} \mathcal{A}_i$ whose graded pieces
$\mathcal{A}_i$ vanish above degree $d$, the positive-degree tail $a - \pi_0(a)$ of any $a \in A$
satisfies $(a - \pi_0(a))^{d + 1} = 0$. -/
theorem sub_projZero_pow_succ_eq_zero_of_bdd {A σ : Type*} [Ring A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {d : ℕ}
    (hbdd : ∀ i > d, ∀ y : A, y ∈ 𝒜 i → y = 0) (a : A) :
    (a - projZeroRingHom 𝒜 a) ^ (d + 1) = 0 := by
  classical
  let x : A := a - projZeroRingHom 𝒜 a
  have hx0 : (DirectSum.decompose 𝒜 x 0 : A) = 0 := by
    have hpz_mem : projZeroRingHom 𝒜 a ∈ 𝒜 0 := by
      rw [projZeroRingHom_apply]
      exact SetLike.coe_mem _
    have hsub : DirectSum.decompose 𝒜 x =
        DirectSum.decompose 𝒜 a - DirectSum.decompose 𝒜 (projZeroRingHom 𝒜 a) :=
      DirectSum.decompose_sub 𝒜 a (projZeroRingHom 𝒜 a)
    rw [hsub, DFinsupp.sub_apply, AddSubgroupClass.coe_sub,
      DirectSum.decompose_of_mem_same 𝒜 hpz_mem, projZeroRingHom_apply, sub_self]
  rw [← DirectSum.sum_support_decompose 𝒜 (x ^ (d + 1))]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hjd : j < d + 1
  · exact decompose_eq_zero_of_lt_pow 𝒜 hx0 (d + 1) j hjd
  · exact hbdd j (by omega) _ (SetLike.coe_mem _)

/-- In an $\mathbb{N}$-graded ring $A = \bigoplus_{i \ge 0} \mathcal{A}_i$ whose graded pieces
$\mathcal{A}_i$ vanish above degree $d$, subtracting the degree-$0$ projection yields a nilpotent
element $a - \pi_0(a)$. -/
theorem isNilpotent_sub_projZero_of_bdd {A σ : Type*} [Ring A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {d : ℕ}
    (hbdd : ∀ i > d, ∀ y : A, y ∈ 𝒜 i → y = 0) (a : A) :
    IsNilpotent (a - projZeroRingHom 𝒜 a) :=
  ⟨d + 1, sub_projZero_pow_succ_eq_zero_of_bdd 𝒜 hbdd a⟩

/-- In an $\mathbb{N}$-graded commutative ring $A = \bigoplus_{i = 0}^d \mathcal{A}_i$ bounded in
degree $\le d$, an element $a \in A$ is a unit if and only if its degree-$0$ projection
$\pi_0(a)$ is a unit in $A$. -/
theorem isUnit_iff_isUnit_projZero_of_bdd {A σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {d : ℕ}
    (hbdd : ∀ i > d, ∀ y : A, y ∈ 𝒜 i → y = 0) (a : A) :
    IsUnit a ↔ IsUnit (projZeroRingHom 𝒜 a) := by
  refine ⟨fun ha ↦ ha.map (projZeroRingHom 𝒜), fun ha0 ↦ ?_⟩
  have hnil := isNilpotent_sub_projZero_of_bdd 𝒜 hbdd a
  have hadd : projZeroRingHom 𝒜 a + (a - projZeroRingHom 𝒜 a) = a :=
    add_sub_cancel _ _
  rw [← hadd]
  exact hnil.isUnit_add_left_of_commute ha0 (Commute.all _ _)

/-- In an $\mathbb{N}$-graded commutative ring $A = \bigoplus_{i = 0}^d \mathcal{A}_i$ bounded in
degree $\le d$, any element $a \in A$ whose degree-$0$ component is a unit is itself a unit. -/
theorem isUnit_of_isUnit_projZero_of_bdd {A σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {d : ℕ}
    (hbdd : ∀ i > d, ∀ y : A, y ∈ 𝒜 i → y = 0) {a : A}
    (ha0 : IsUnit (projZeroRingHom 𝒜 a)) : IsUnit a :=
  (isUnit_iff_isUnit_projZero_of_bdd 𝒜 hbdd a).mpr ha0

end GradedRing

