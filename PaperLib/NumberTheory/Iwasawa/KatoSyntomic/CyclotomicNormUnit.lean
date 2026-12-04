module

public import PaperLib.NumberTheory.Iwasawa.RelativeNorm
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Circular Elements, Smoothed Cyclotomic Ratio Units, and Sinnott–Kato Tower Norm Relations

Let `ζ` be a primitive `m`-th root of unity in an integral domain `A`. Following K. Kato,
*Astérisque* **295** (2004), §§1.9, 2.1, W. Sinnott, *Invent. Math.* **62** (1980), 181–234, and
L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed. (1997), Ch. 8, the circular elements
`1 - ζ ^ a` (`m ∤ a`) satisfy universal norm identities along cyclotomic towers, yet fail to be
units integrally at prime-power conductors `m = p ^ k` because their product divides `p`. Smoothing
by an auxiliary integer `c` coprime to `m` replaces `1 - ζ ^ a` by the geometric quotient sum
`cyclotomicGeomSum ζ c a = ∑_{0 ≤ j < c} ζ ^ (j * a)` satisfying
`(1 - ζ ^ a) * cyclotomicGeomSum ζ c a = 1 - ζ ^ (c * a)`. Choosing a Bezout modular inverse `c'`
with `c * c' ≡ 1 (mod m)` gives `cyclotomicGeomSum ζ c a * cyclotomicGeomSum ζ c' (c * a) = 1` in
`A`, constructing an explicit unit `cyclotomicRatioUnit : Aˣ` without division or localization.

## Main declarations

* `circularElem`, `cyclotomicGeomPoly`, `cyclotomicGeomSum`: circular elements and geometric sums.
* `coprimeModInv`, `cyclotomicRatioUnit`, `cyclotomicRatioUnitInv`: Bezout modular inverse `c' < m`
  and explicit `c`-smoothed circular units in `Aˣ`, with cocycle chain rule and Galois equivariance.
* `prod_one_sub_C_pow_mul_X`, `prod_one_sub_C_pow_mul_X_of_prime`, `prod_one_sub_pow_mul_eq`:
  polynomial root-product norm identity `∏_{j < p} (1 - ζ ^ j * X) = 1 - X ^ p` in `A[X]`.
* `prod_circularElem_add_mul_eq`, `prod_cyclotomicRatioUnit_ramified`, `unramifiedFrobIndex`,
  `prod_cyclotomicRatioUnit_unramified_eq_eulerFactor`: Sinnott–Kato ramified (`p ∣ m`) and
  unramified (`Nat.Coprime p m`) tower norm compatibility.
* `eval_pow_sub_one_omegaPoly_eq_neg_circularElem`, `eval_pow_sub_one_nuPoly_eq_cyclotomicGeomSum`,
  `eval_pow_sub_one_nuPoly_eq_cyclotomicRatioUnit`: evaluations of `omegaPoly` and `nuPoly`.
* Concrete producers (`zetaFiveRatUnitTwo`, `eval_one_cyclotomic_fifteen_int`,
  `compositeCircularUnitFifteen`) at `m = 5, 15, 9` and sharpness counterexamples over `ℤ` and `ℚ`.
-/

@[expose] public section

open Polynomial

namespace NumberTheory.Iwasawa.KatoSyntomic.CyclotomicNormUnit

section CircularAndGeometricQuotients

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The circular element `1 - ζ ^ a` associated to `ζ : A` and `a : ℕ`. -/
def circularElem (ζ : A) (a : ℕ) : A := 1 - ζ ^ a

/-- The geometric quotient polynomial `∑_{j < c} X ^ (j * a)` in `R[X]`. -/
noncomputable def cyclotomicGeomPoly (R : Type*) [CommRing R] (c a : ℕ) : R[X] :=
  ∑ j ∈ Finset.range c, Polynomial.X ^ (j * a)

/-- The geometric quotient sum `∑_{j < c} ζ ^ (j * a)` in `A`, representing the ratio
`(1 - ζ ^ (c * a)) / (1 - ζ ^ a)` integrally without division. -/
def cyclotomicGeomSum (ζ : A) (c a : ℕ) : A := ∑ j ∈ Finset.range c, ζ ^ (j * a)

/-- At exponent `0`, `circularElem ζ 0 = 0`. -/
@[scoped simp]
theorem circularElem_zero (ζ : A) : circularElem ζ 0 = 0 := by
  rw [circularElem, pow_zero, sub_self]

/-- At exponent `1`, `circularElem ζ 1 = 1 - ζ`. -/
@[scoped simp]
theorem circularElem_one (ζ : A) : circularElem ζ 1 = 1 - ζ := by
  rw [circularElem, pow_one]

/-- Ring homomorphisms commute with `circularElem`. -/
theorem map_circularElem (f : A →+* B) (ζ : A) (a : ℕ) :
    f (circularElem ζ a) = circularElem (f ζ) a := by
  rw [circularElem, circularElem, map_sub, map_one, map_pow]

/-- The circular element `1 - ζ ^ a` vanishes if and only if `ζ ^ a = 1`. -/
theorem circularElem_eq_zero_iff {ζ : A} {a : ℕ} : circularElem ζ a = 0 ↔ ζ ^ a = 1 := by
  rw [circularElem, sub_eq_zero, eq_comm]

/-- Whenever `ζ ^ m = 1` and `m ∣ a`, `circularElem ζ a` vanishes. -/
theorem circularElem_eq_zero_of_dvd {ζ : A} {m a : ℕ} (hζ : ζ ^ m = 1) (ha : m ∣ a) :
    circularElem ζ a = 0 := by
  obtain ⟨k, rfl⟩ := ha
  rw [circularElem_eq_zero_iff, pow_mul, hζ, one_pow]

/-- For a primitive `m`-th root of unity `ζ` and `¬ m ∣ a`, `circularElem ζ a` is nonzero. -/
theorem circularElem_ne_zero_of_not_dvd {ζ : A} {m a : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (ha : ¬ m ∣ a) : circularElem ζ a ≠ 0 :=
  fun h0 ↦ ha (hζ.dvd_of_pow_eq_one a (circularElem_eq_zero_iff.mp h0))

/-- Periodicity of `circularElem ζ a` under shifting `a` by a multiple of `m`. -/
theorem circularElem_add_mul {ζ : A} {m : ℕ} (hζ : ζ ^ m = 1) (a k : ℕ) :
    circularElem ζ (a + k * m) = circularElem ζ a := by
  rw [circularElem, circularElem, pow_add, mul_comm k m, pow_mul, hζ, one_pow, mul_one]

/-- Reflection symmetry for complementary exponents `a + b = m` when `ζ ^ m = 1`. -/
theorem circularElem_reflection {ζ : A} {m a b : ℕ} (hζ : ζ ^ m = 1) (hab : a + b = m) :
    circularElem ζ b = - ζ ^ b * circularElem ζ a := by
  have hmul : ζ ^ b * ζ ^ a = 1 := by
    rw [← pow_add, add_comm, hab, hζ]
  rw [circularElem, circularElem]
  linear_combination -hmul

/-- Evaluating `cyclotomicGeomPoly A c a` at `ζ ∈ A` produces `cyclotomicGeomSum ζ c a`. -/
theorem eval_cyclotomicGeomPoly (ζ : A) (c a : ℕ) :
    (cyclotomicGeomPoly A c a).eval ζ = cyclotomicGeomSum ζ c a := by
  rw [cyclotomicGeomPoly, cyclotomicGeomSum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_pow, Polynomial.eval_X]

/-- For `c = 0`, `cyclotomicGeomSum ζ 0 a = 0`. -/
@[scoped simp]
theorem cyclotomicGeomSum_zero (ζ : A) (a : ℕ) : cyclotomicGeomSum ζ 0 a = 0 := by
  rw [cyclotomicGeomSum, Finset.range_zero, Finset.sum_empty]

/-- For `c = 1`, `cyclotomicGeomSum ζ 1 a = 1`. -/
@[scoped simp]
theorem cyclotomicGeomSum_one (ζ : A) (a : ℕ) : cyclotomicGeomSum ζ 1 a = 1 := by
  rw [cyclotomicGeomSum, Finset.range_one, Finset.sum_singleton, zero_mul, pow_zero]

/-- Right-step recursion for `cyclotomicGeomSum`. -/
theorem cyclotomicGeomSum_succ (ζ : A) (c a : ℕ) :
    cyclotomicGeomSum ζ (c + 1) a = cyclotomicGeomSum ζ c a + ζ ^ (c * a) := by
  rw [cyclotomicGeomSum, cyclotomicGeomSum, Finset.sum_range_succ]

/-- Explicit two-term expansion `cyclotomicGeomSum ζ 2 a = 1 + ζ ^ a`. -/
theorem cyclotomicGeomSum_two (ζ : A) (a : ℕ) : cyclotomicGeomSum ζ 2 a = 1 + ζ ^ a := by
  rw [cyclotomicGeomSum_succ, cyclotomicGeomSum_one, one_mul]

/-- Explicit three-term expansion `cyclotomicGeomSum ζ 3 a = 1 + ζ ^ a + ζ ^ (2 * a)`. -/
theorem cyclotomicGeomSum_three (ζ : A) (a : ℕ) :
    cyclotomicGeomSum ζ 3 a = 1 + ζ ^ a + ζ ^ (2 * a) := by
  rw [cyclotomicGeomSum_succ, cyclotomicGeomSum_two]

/-- Whenever `ζ ^ m = 1` and `m ∣ a`, `cyclotomicGeomSum ζ c a` collapses to `(c : A)`. -/
theorem cyclotomicGeomSum_of_dvd {ζ : A} {m c a : ℕ} (hζ : ζ ^ m = 1) (ha : m ∣ a) :
    cyclotomicGeomSum ζ c a = (c : A) := by
  obtain ⟨k, rfl⟩ := ha
  rw [cyclotomicGeomSum]
  have h1 : ∀ j ∈ Finset.range c, ζ ^ (j * (m * k)) = (1 : A) := by
    intro j _
    rw [show j * (m * k) = m * (j * k) by ring, pow_mul, hζ, one_pow]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_one]

/-- Ring homomorphisms commute with `cyclotomicGeomSum`. -/
theorem map_cyclotomicGeomSum (f : A →+* B) (ζ : A) (c a : ℕ) :
    f (cyclotomicGeomSum ζ c a) = cyclotomicGeomSum (f ζ) c a := by
  rw [cyclotomicGeomSum, cyclotomicGeomSum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_pow]

/-- Polynomial telescoping `(1 - X ^ a) * cyclotomicGeomPoly R c a = 1 - X ^ (c * a)`. -/
theorem one_sub_X_pow_mul_cyclotomicGeomPoly (R : Type*) [CommRing R] (c a : ℕ) :
    (1 - Polynomial.X ^ a) * cyclotomicGeomPoly R c a = 1 - Polynomial.X ^ (c * a) := by
  rw [cyclotomicGeomPoly]
  have hsum : (∑ j ∈ Finset.range c, (Polynomial.X : R[X]) ^ (j * a)) =
      ∑ j ∈ Finset.range c, ((Polynomial.X : R[X]) ^ a) ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm j a, pow_mul]
  rw [hsum, mul_neg_geom_sum, ← pow_mul, mul_comm a c]

/-- Fundamental telescoping `(1 - ζ ^ a) * cyclotomicGeomSum ζ c a = 1 - ζ ^ (c * a)`. -/
theorem one_sub_pow_mul_cyclotomicGeomSum (ζ : A) (c a : ℕ) :
    (1 - ζ ^ a) * cyclotomicGeomSum ζ c a = 1 - ζ ^ (c * a) := by
  have heval := congrArg (Polynomial.eval ζ) (one_sub_X_pow_mul_cyclotomicGeomPoly A c a)
  simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, eval_cyclotomicGeomPoly] using heval

/-- Circular telescoping `circularElem ζ a * cyclotomicGeomSum ζ c a = circularElem ζ (c * a)`. -/
theorem circularElem_mul_cyclotomicGeomSum (ζ : A) (c a : ℕ) :
    circularElem ζ a * cyclotomicGeomSum ζ c a = circularElem ζ (c * a) :=
  one_sub_pow_mul_cyclotomicGeomSum ζ c a

/-- Multiplicative chain rule for `cyclotomicGeomSum` over any commutative ring `A`. -/
theorem cyclotomicGeomSum_mul_cyclotomicGeomSum (ζ : A) (c₁ c₂ a : ℕ) :
    cyclotomicGeomSum ζ c₁ a * cyclotomicGeomSum ζ c₂ (c₁ * a) =
      cyclotomicGeomSum ζ (c₁ * c₂) a := by
  induction c₂ with
  | zero => rw [cyclotomicGeomSum_zero, mul_zero, Nat.mul_zero, cyclotomicGeomSum_zero]
  | succ c₂ ih =>
    rw [cyclotomicGeomSum_succ, mul_add, ih, Nat.mul_succ]
    conv_rhs => rw [cyclotomicGeomSum, Finset.sum_range_add]
    rw [cyclotomicGeomSum]
    congr 1
    rw [cyclotomicGeomSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_add, show j * a + c₂ * (c₁ * a) = (c₁ * c₂ + j) * a by ring]

end CircularAndGeometricQuotients

section BezoutSmoothedRatioUnits

/-- Canonical computable modular inverse of `c` modulo `m`, returning the least `k < m` with
`c * k % m = 1` when one exists and defaulting to `1` otherwise. -/
def coprimeModInv (c m : ℕ) : ℕ := ((List.range m).find? fun k ↦ c * k % m == 1).getD 1

private lemma exists_find_coprimeModInv {c m : ℕ} (hm : 2 ≤ m) (hc : Nat.Coprime c m) :
    ∃ k < m, (List.range m).find? (fun j ↦ c * j % m == 1) = some k ∧ c * k % m = 1 := by
  obtain ⟨k₀, -, hk₀⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (by omega)
  have hk_lt : k₀ % m < m := Nat.mod_lt k₀ (by omega)
  have hk_mod : c * (k₀ % m) % m = 1 := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hk₀]
  cases hfind : (List.range m).find? (fun j ↦ c * j % m == 1) with
  | none =>
    have hfalse := List.find?_eq_none.mp hfind (k₀ % m) (List.mem_range.mpr hk_lt)
    simp [hk_mod] at hfalse
  | some k =>
    have hsome : (c * k % m == 1) = true :=
      @List.find?_some _ (fun j ↦ c * j % m == 1) _ _ hfind
    exact ⟨k, List.mem_range.mp (List.mem_of_find?_eq_some hfind), rfl, beq_iff_eq.mp hsome⟩

/-- When `2 ≤ m` and `Nat.Coprime c m`, `coprimeModInv c m < m`. -/
theorem coprimeModInv_lt {c m : ℕ} (hm : 2 ≤ m) (hc : Nat.Coprime c m) :
    coprimeModInv c m < m := by
  obtain ⟨k, hk_lt, hfind, -⟩ := exists_find_coprimeModInv hm hc
  rw [coprimeModInv, hfind, Option.getD_some]
  exact hk_lt

/-- Bezout congruence `c * coprimeModInv c m % m = 1` for `2 ≤ m` and `Nat.Coprime c m`. -/
theorem mul_coprimeModInv_mod_eq_one {c m : ℕ} (hm : 2 ≤ m) (hc : Nat.Coprime c m) :
    c * coprimeModInv c m % m = 1 := by
  obtain ⟨k, -, hfind, hk_mod⟩ := exists_find_coprimeModInv hm hc
  rw [coprimeModInv, hfind, Option.getD_some]
  exact hk_mod

/-- Whenever `Nat.Coprime c m`, `coprimeModInv c m` is also coprime to `m`. -/
theorem coprime_coprimeModInv_left {c m : ℕ} (hc : Nat.Coprime c m) :
    Nat.Coprime (coprimeModInv c m) m := by
  rcases m with _ | _ | n
  · rw [Nat.Coprime, Nat.gcd_zero_right] at hc
    subst hc
    rfl
  · exact Nat.coprime_one_right _
  · have hmod := mul_coprimeModInv_mod_eq_one (by omega : 2 ≤ n + 2) hc
    refine Nat.coprime_of_dvd' fun p _ hpk hpm ↦ ?_
    have hdvd1 : p ∣ c * coprimeModInv c (n + 2) % (n + 2) :=
      (Nat.dvd_mod_iff hpm).mpr (dvd_mul_of_dvd_right hpk c)
    rwa [hmod] at hdvd1

/-- If `ζ ^ m = 1`, `2 ≤ m`, and `Nat.Coprime c m`, `ζ ^ (c * coprimeModInv c m) = ζ`. -/
theorem pow_mul_coprimeModInv {A : Type*} [CommRing A] {ζ : A} {c m : ℕ}
    (hζ : ζ ^ m = 1) (hm : 2 ≤ m) (hc : Nat.Coprime c m) :
    ζ ^ (c * coprimeModInv c m) = ζ := by
  conv_lhs => rw [← Nat.mod_add_div (c * coprimeModInv c m) m]
  rw [mul_coprimeModInv_mod_eq_one hm hc, pow_add, pow_one, pow_mul, hζ, one_pow, mul_one]

/-- Coprime scaling preserves non-divisibility by `m`. -/
theorem not_dvd_mul_of_coprime {c m a : ℕ} (hc : Nat.Coprime c m) (ha : ¬ m ∣ a) :
    ¬ m ∣ c * a :=
  fun hdvd ↦ ha (hc.symm.dvd_of_dvd_mul_left hdvd)

variable {A : Type*} [CommRing A] [IsDomain A] {m : ℕ} {ζ : A}

/-- In a domain `A`, if `IsPrimitiveRoot ζ m`, `c % m = 1`, and `¬ m ∣ a`, then
`cyclotomicGeomSum ζ c a = 1`. -/
theorem cyclotomicGeomSum_eq_one_of_mod_eq_one (hζ : IsPrimitiveRoot ζ m) {c a : ℕ}
    (hc : c % m = 1) (ha : ¬ m ∣ a) : cyclotomicGeomSum ζ c a = 1 := by
  refine mul_left_cancel₀ (circularElem_ne_zero_of_not_dvd hζ ha) ?_
  have hc_eq : c = 1 + (c / m) * m := by
    conv_lhs => rw [← Nat.mod_add_div c m]
    rw [hc, mul_comm m (c / m)]
  rw [circularElem_mul_cyclotomicGeomSum, mul_one, hc_eq,
    show (1 + (c / m) * m) * a = a + (c / m * a) * m by ring,
    circularElem_add_mul hζ.pow_eq_one a (c / m * a)]

/-- Bezout inverse cancellation `cyclotomicGeomSum ζ c a * cyclotomicGeomSum ζ c' (c * a) = 1`. -/
theorem cyclotomicGeomSum_mul_coprimeModInv_eq_one (hζ : IsPrimitiveRoot ζ m) {c a : ℕ}
    (hc : Nat.Coprime c m) (ha : ¬ m ∣ a) :
    cyclotomicGeomSum ζ c a * cyclotomicGeomSum ζ (coprimeModInv c m) (c * a) = 1 := by
  rcases m with _ | _ | n
  · rw [Nat.Coprime, Nat.gcd_zero_right] at hc
    subst hc
    have hinv1 : coprimeModInv 1 0 = 1 := rfl
    rw [hinv1, cyclotomicGeomSum_one, cyclotomicGeomSum_one, mul_one]
  · exact absurd (one_dvd a) ha
  · rw [cyclotomicGeomSum_mul_cyclotomicGeomSum]
    exact cyclotomicGeomSum_eq_one_of_mod_eq_one hζ
      (mul_coprimeModInv_mod_eq_one (by omega) hc) ha

/-- The explicit `c`-smoothed circular unit in `Aˣ` for `IsPrimitiveRoot ζ m`, `Nat.Coprime c m`,
and `¬ m ∣ a`, with Bezout inverse `cyclotomicGeomSum ζ (coprimeModInv c m) (c * a)`. -/
def cyclotomicRatioUnit (hζ : IsPrimitiveRoot ζ m) {c a : ℕ}
    (hc : Nat.Coprime c m) (ha : ¬ m ∣ a) : Aˣ where
  val := cyclotomicGeomSum ζ c a
  inv := cyclotomicGeomSum ζ (coprimeModInv c m) (c * a)
  val_inv := cyclotomicGeomSum_mul_coprimeModInv_eq_one hζ hc ha
  inv_val := by
    rw [mul_comm]
    exact cyclotomicGeomSum_mul_coprimeModInv_eq_one hζ hc ha

/-- The explicit inverse unit of `cyclotomicRatioUnit` in `Aˣ`. -/
def cyclotomicRatioUnitInv (hζ : IsPrimitiveRoot ζ m) {c a : ℕ}
    (hc : Nat.Coprime c m) (ha : ¬ m ∣ a) : Aˣ where
  val := cyclotomicGeomSum ζ (coprimeModInv c m) (c * a)
  inv := cyclotomicGeomSum ζ c a
  val_inv := by
    rw [mul_comm]
    exact cyclotomicGeomSum_mul_coprimeModInv_eq_one hζ hc ha
  inv_val := cyclotomicGeomSum_mul_coprimeModInv_eq_one hζ hc ha

/-- Underlying value of `cyclotomicRatioUnit` in `A`. -/
@[scoped simp]
theorem val_cyclotomicRatioUnit (hζ : IsPrimitiveRoot ζ m) {c a : ℕ}
    (hc : Nat.Coprime c m) (ha : ¬ m ∣ a) :
    (cyclotomicRatioUnit hζ hc ha : A) = cyclotomicGeomSum ζ c a := rfl

/-- Underlying value of `cyclotomicRatioUnitInv` in `A`. -/
@[scoped simp]
theorem val_cyclotomicRatioUnitInv (hζ : IsPrimitiveRoot ζ m) {c a : ℕ}
    (hc : Nat.Coprime c m) (ha : ¬ m ∣ a) :
    (cyclotomicRatioUnitInv hζ hc ha : A) = cyclotomicGeomSum ζ (coprimeModInv c m) (c * a) := rfl

/-- In `Aˣ`, `cyclotomicRatioUnit` and `cyclotomicRatioUnitInv` multiply to `1`. -/
theorem cyclotomicRatioUnit_mul_inv_eq_one (hζ : IsPrimitiveRoot ζ m) {c a : ℕ}
    (hc : Nat.Coprime c m) (ha : ¬ m ∣ a) :
    cyclotomicRatioUnit hζ hc ha * cyclotomicRatioUnitInv hζ hc ha = 1 := by
  ext
  exact cyclotomicGeomSum_mul_coprimeModInv_eq_one hζ hc ha

/-- Defining ratio identity `(1 - ζ ^ a) * cyclotomicRatioUnit = 1 - ζ ^ (c * a)` in `A`. -/
theorem circularElem_mul_cyclotomicRatioUnit (hζ : IsPrimitiveRoot ζ m) {c a : ℕ}
    (hc : Nat.Coprime c m) (ha : ¬ m ∣ a) :
    circularElem ζ a * (cyclotomicRatioUnit hζ hc ha : A) = circularElem ζ (c * a) :=
  circularElem_mul_cyclotomicGeomSum ζ c a

/-- For `Nat.Coprime c m` and `¬ m ∣ a`, `circularElem ζ a` and `circularElem ζ (c * a)` are
associated in `A` via `cyclotomicRatioUnit`. -/
theorem associated_circularElem_of_coprime (hζ : IsPrimitiveRoot ζ m) {c a : ℕ}
    (hc : Nat.Coprime c m) (ha : ¬ m ∣ a) :
    Associated (circularElem ζ a) (circularElem ζ (c * a)) :=
  ⟨cyclotomicRatioUnit hζ hc ha, circularElem_mul_cyclotomicRatioUnit hζ hc ha⟩

/-- Multiplicative cocycle rule `u(ζ, c₁, a) * u(ζ, c₂, c₁ * a) = u(ζ, c₁ * c₂, a)` in `Aˣ`. -/
theorem cyclotomicRatioUnit_mul_cocycle (hζ : IsPrimitiveRoot ζ m) {c₁ c₂ a : ℕ}
    (hc₁ : Nat.Coprime c₁ m) (hc₂ : Nat.Coprime c₂ m) (ha : ¬ m ∣ a) :
    cyclotomicRatioUnit hζ hc₁ ha *
        cyclotomicRatioUnit hζ hc₂ (not_dvd_mul_of_coprime hc₁ ha) =
      cyclotomicRatioUnit hζ (hc₁.mul_left hc₂) ha := by
  ext
  exact cyclotomicGeomSum_mul_cyclotomicGeomSum ζ c₁ c₂ a

/-- Naturality of `cyclotomicRatioUnit` along any injective ring homomorphism `f : A →+* B`. -/
theorem map_cyclotomicRatioUnit {B : Type*} [CommRing B] [IsDomain B] {f : A →+* B}
    (hf : Function.Injective f) (hζ : IsPrimitiveRoot ζ m) {c a : ℕ}
    (hc : Nat.Coprime c m) (ha : ¬ m ∣ a) :
    Units.map f.toMonoidHom (cyclotomicRatioUnit hζ hc ha) =
      cyclotomicRatioUnit (hζ.map_of_injective hf) hc ha := by
  ext
  exact map_cyclotomicGeomSum f ζ c a

/-- Galois equivariance of `cyclotomicRatioUnit`: if `σ : A ≃ₐ[R] A` sends `ζ` to `ζ ^ b`
(`Nat.Coprime b m`), then `σ` maps `u(ζ, c, a)` to `u(ζ, c, b * a)`. -/
theorem algEquiv_cyclotomicRatioUnit_of_map_eq_pow {R : Type*} [CommRing R] [Algebra R A]
    (hζ : IsPrimitiveRoot ζ m) (σ : A ≃ₐ[R] A) {b c a : ℕ} (hσ : σ ζ = ζ ^ b)
    (hb : Nat.Coprime b m) (hc : Nat.Coprime c m) (ha : ¬ m ∣ a) :
    Units.map σ.toRingHom.toMonoidHom (cyclotomicRatioUnit hζ hc ha) =
      cyclotomicRatioUnit hζ hc (not_dvd_mul_of_coprime hb ha) := by
  ext
  change σ (cyclotomicGeomSum ζ c a) = cyclotomicGeomSum ζ c (b * a)
  rw [cyclotomicGeomSum, cyclotomicGeomSum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_pow, hσ, ← pow_mul, show b * (j * a) = j * (b * a) by ring]

end BezoutSmoothedRatioUnits

section PolynomialRootProductAndPrimeValuation

variable {A : Type*} [CommRing A] [IsDomain A]

/-- Polynomial root-product norm identity `∏_{j < n} (1 - ζ ^ j * X) = 1 - X ^ n` in `A[X]`. -/
theorem prod_one_sub_C_pow_mul_X {n : ℕ} (hn : 0 < n) {ζ : A} (hζ : IsPrimitiveRoot ζ n) :
    ∏ j ∈ Finset.range n, (1 - Polynomial.C (ζ ^ j) * Polynomial.X) = 1 - Polynomial.X ^ n := by
  have hζC : IsPrimitiveRoot (Polynomial.C ζ : A[X]) n :=
    hζ.map_of_injective Polynomial.C_injective
  have hprod := X_pow_sub_C_eq_prod hζC hn (rfl : (Polynomial.X : A[X]) ^ n = Polynomial.X ^ n)
  have heval := congrArg (Polynomial.eval (1 : A[X])) hprod
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod, one_pow, ← map_pow] at heval
  exact heval.symm

/-- Prime specialization `∏_{j < p} (1 - ζ ^ j * X) = 1 - X ^ p` in `A[X]`. -/
theorem prod_one_sub_C_pow_mul_X_of_prime {p : ℕ} (hp : p.Prime) {ζ : A}
    (hζ : IsPrimitiveRoot ζ p) :
    ∏ j ∈ Finset.range p, (1 - Polynomial.C (ζ ^ j) * Polynomial.X) = 1 - Polynomial.X ^ p :=
  prod_one_sub_C_pow_mul_X hp.pos hζ

/-- Elementwise root-product norm identity `∏_{j < n} (1 - ζ ^ j * y) = 1 - y ^ n` in `A`. -/
theorem prod_one_sub_pow_mul_eq {n : ℕ} (hn : 0 < n) {ζ : A} (hζ : IsPrimitiveRoot ζ n) (y : A) :
    ∏ j ∈ Finset.range n, (1 - ζ ^ j * y) = 1 - y ^ n := by
  have heval := congrArg (Polynomial.eval y) (prod_one_sub_C_pow_mul_X hn hζ)
  simpa only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow] using heval

/-- For `p` prime and `IsPrimitiveRoot ζ p`, `∏_{1 ≤ j < p} (1 - ζ ^ j) = (p : A)`. -/
theorem prod_Ico_circularElem_eq_prime {p : ℕ} (hp : p.Prime) {ζ : A} (hζ : IsPrimitiveRoot ζ p) :
    ∏ j ∈ Finset.Ico 1 p, circularElem ζ j = (p : A) := by
  obtain ⟨d, hd⟩ : ∃ d, p = d + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
  subst hd
  have hIco : ∏ j ∈ Finset.Ico 1 (d + 1), circularElem ζ j =
      ∏ k ∈ Finset.range d, (1 - ζ ^ (k + 1)) := by
    rw [Finset.prod_Ico_eq_prod_range]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [circularElem, add_comm 1 k]
  rw [hIco]
  simpa only [Nat.cast_add, Nat.cast_one] using hζ.prod_one_sub_pow_eq_order

/-- Every index `j ∈ Finset.Ico 1 p` (`p` prime) is coprime to `p`. -/
theorem coprime_of_mem_Ico_prime {p j : ℕ} (hp : p.Prime) (hj : j ∈ Finset.Ico 1 p) :
    Nat.Coprime j p := by
  have hj1 := (Finset.mem_Ico.mp hj).1
  have hj2 := (Finset.mem_Ico.mp hj).2
  exact (Nat.coprime_of_lt_prime (by omega) hj2 hp).symm

/-- Explicit factorization of `(p : A)` into `(1 - ζ) ^ φ(p)` times the `c`-smoothed circular
units `cyclotomicRatioUnit` over `1 ≤ j < p`. -/
theorem circularElem_pow_totient_mul_prod_ratioUnit_eq_prime {p : ℕ} (hp : p.Prime) {ζ : A}
    (hζ : IsPrimitiveRoot ζ p) :
    circularElem ζ 1 ^ p.totient *
        ∏ j ∈ (Finset.Ico 1 p).attach,
          (cyclotomicRatioUnit hζ (coprime_of_mem_Ico_prime hp j.2) hp.not_dvd_one : A) =
      (p : A) := by
  rw [← prod_Ico_circularElem_eq_prime hp hζ, ← Finset.prod_attach (Finset.Ico 1 p)]
  have hcard : (Finset.Ico 1 p).attach.card = p.totient := by
    rw [Finset.card_attach, Nat.card_Ico, Nat.totient_prime hp]
  rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [circularElem_mul_cyclotomicRatioUnit, mul_one]

/-- Connecting `circularElem ζ 1 ^ φ(p)` to `IsPrimitiveRoot.associated_sub_one_pow_prime`:
`(1 - ζ) ^ φ(p)` is associated to `(p : A)`. -/
theorem associated_circularElem_one_pow_totient_prime {p : ℕ} [hp : Fact p.Prime] {ζ : A}
    (hζ : IsPrimitiveRoot ζ p) :
    Associated (circularElem ζ 1 ^ p.totient) (p : A) := by
  have hneg : Associated (circularElem ζ 1 ^ p.totient) ((ζ - 1) ^ (p - 1)) := by
    refine ⟨(-1 : Aˣ) ^ p.totient, ?_⟩
    rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← mul_pow,
      Nat.totient_prime hp.out]
    congr 1
    rw [circularElem_one]
    ring
  exact hneg.trans hζ.associated_sub_one_pow_prime

/-- Valuation identity `v(p) = v(1 - ζ) ^ φ(p)` for any valuation `v ≤ 1` on `A`. -/
theorem valuation_natCast_eq_valuation_circularElem_pow
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {p : ℕ} [hp : Fact p.Prime] {ζ : A}
    (hζ : IsPrimitiveRoot ζ p) (v : Valuation A Γ₀) (hv : ∀ x, v x ≤ 1) :
    v (p : A) = v (circularElem ζ 1) ^ p.totient := by
  rw [Nat.totient_prime hp.out, hζ.valuation_natCast_eq_valuation_sub_one_pow v hv,
    circularElem_one, ← neg_sub ζ 1, Valuation.map_neg]

end PolynomialRootProductAndPrimeValuation

section SinnottKatoTowerNormCompatibility

/-- If `IsPrimitiveRoot ξ (p * m)` (`p > 0`, `m > 0`), then `IsPrimitiveRoot (ξ ^ p) m`. -/
theorem isPrimitiveRoot_pow_prime_left {A : Type*} [CommRing A] {p m : ℕ} (hp : 0 < p)
    (hm : 0 < m) {ξ : A} (hξ : IsPrimitiveRoot ξ (p * m)) : IsPrimitiveRoot (ξ ^ p) m :=
  hξ.pow (Nat.mul_pos hp hm) rfl

/-- If `IsPrimitiveRoot ξ (p * m)` (`p > 0`, `m > 0`), then `IsPrimitiveRoot (ξ ^ m) p`. -/
theorem isPrimitiveRoot_pow_level_right {A : Type*} [CommRing A] {p m : ℕ} (hp : 0 < p)
    (hm : 0 < m) {ξ : A} (hξ : IsPrimitiveRoot ξ (p * m)) : IsPrimitiveRoot (ξ ^ m) p := by
  rw [mul_comm p m] at hξ
  exact hξ.pow (Nat.mul_pos hm hp) rfl

/-- In the ramified step `p ∣ m` (`p` prime), every lift `1 + j * m` is coprime to `p * m`. -/
theorem coprime_one_add_mul_of_dvd {p m : ℕ} (hp : p.Prime) (hpm : p ∣ m) (j : ℕ) :
    Nat.Coprime (1 + j * m) (p * m) := by
  have hcop_m : Nat.Coprime (1 + j * m) m :=
    Nat.coprime_of_dvd' fun _ _ hq1 hqm ↦ (Nat.dvd_add_left (dvd_mul_of_dvd_right hqm j)).mp hq1
  have hcop_p : Nat.Coprime (1 + j * m) p :=
    (hp.coprime_iff_not_dvd.mpr fun hdvd ↦
      hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right hpm j)).mp hdvd)).symm
  exact hcop_p.mul_right hcop_m

/-- Non-divisibility of `a + j * m` by `p * m` whenever `¬ m ∣ a`. -/
theorem not_dvd_add_mul_of_not_dvd {p m a : ℕ} (ha : ¬ m ∣ a) (j : ℕ) :
    ¬ p * m ∣ a + j * m :=
  fun hdvd ↦ ha ((Nat.dvd_add_left (dvd_mul_left m j)).mp ((dvd_mul_left m p).trans hdvd))

variable {A : Type*} [CommRing A] [IsDomain A]

/-- Sinnott–Kato additive-shift norm identity (`0` Euler correction): whenever `ξ ^ p = η` and
`IsPrimitiveRoot (ξ ^ m) p`, `∏_{j < p} (1 - ξ ^ (a + j * m)) = 1 - η ^ a`. -/
theorem prod_circularElem_add_mul_eq {p m : ℕ} (hp : p.Prime) {ξ η : A} (hη : ξ ^ p = η)
    (hζ : IsPrimitiveRoot (ξ ^ m) p) (a : ℕ) :
    ∏ j ∈ Finset.range p, circularElem ξ (a + j * m) = circularElem η a := by
  have hterm : ∀ j ∈ Finset.range p, circularElem ξ (a + j * m) = 1 - (ξ ^ m) ^ j * ξ ^ a := by
    intro j _
    rw [circularElem, pow_add, mul_comm j m, pow_mul, mul_comm (ξ ^ a)]
  rw [Finset.prod_congr rfl hterm, prod_one_sub_pow_mul_eq hp.pos hζ (ξ ^ a),
    ← pow_mul, mul_comm a p, pow_mul, hη, circularElem]

/-- Sinnott–Kato Galois-conjugate norm identity: for `IsPrimitiveRoot ξ (p * m)`, `p` prime,
`0 < m`, and `Nat.Coprime a p`, `∏_{j < p} (1 - ξ ^ ((1 + j * m) * a)) = 1 - (ξ ^ p) ^ a`. -/
theorem prod_circularElem_galoisConj_eq {p m : ℕ} (hp : p.Prime) (hm : 0 < m) {ξ : A}
    (hξ : IsPrimitiveRoot ξ (p * m)) {a : ℕ} (hap : Nat.Coprime a p) :
    ∏ j ∈ Finset.range p, circularElem ξ ((1 + j * m) * a) = circularElem (ξ ^ p) a := by
  have hζa : IsPrimitiveRoot ((ξ ^ m) ^ a) p :=
    (isPrimitiveRoot_pow_level_right hp.pos hm hξ).pow_of_coprime a hap
  have hterm : ∀ j ∈ Finset.range p,
      circularElem ξ ((1 + j * m) * a) = 1 - ((ξ ^ m) ^ a) ^ j * ξ ^ a := by
    intro j _
    rw [circularElem, show (1 + j * m) * a = m * a * j + a by ring, pow_add, pow_mul, pow_mul]
  rw [Finset.prod_congr rfl hterm, prod_one_sub_pow_mul_eq hp.pos hζa (ξ ^ a),
    ← pow_mul, mul_comm a p, pow_mul, circularElem]

/-- Sinnott–Kato ramified tower norm compatibility on `cyclotomicRatioUnit` in `Aˣ` (zero Euler
correction): `∏_{j < p} u_{pm, c}(a + j * m) = u_{m, c}(a)`. -/
theorem prod_cyclotomicRatioUnit_ramified {p m : ℕ} (hp : p.Prime) (hm : 0 < m) {ξ : A}
    (hξ : IsPrimitiveRoot ξ (p * m)) {c a : ℕ} (hc : Nat.Coprime c (p * m)) (ha : ¬ m ∣ a) :
    ∏ j ∈ Finset.range p,
        cyclotomicRatioUnit hξ hc (not_dvd_add_mul_of_not_dvd ha j) =
      cyclotomicRatioUnit (isPrimitiveRoot_pow_prime_left hp.pos hm hξ)
        hc.coprime_mul_left_right ha := by
  have hη : IsPrimitiveRoot (ξ ^ p) m := isPrimitiveRoot_pow_prime_left hp.pos hm hξ
  have hζ : IsPrimitiveRoot (ξ ^ m) p := isPrimitiveRoot_pow_level_right hp.pos hm hξ
  have hζc : IsPrimitiveRoot ((ξ ^ m) ^ c) p := hζ.pow_of_coprime c hc.coprime_mul_right_right
  ext
  rw [← Units.coeHom_apply, map_prod]
  simp only [Units.coeHom_apply, val_cyclotomicRatioUnit]
  refine mul_left_cancel₀ (circularElem_ne_zero_of_not_dvd hη ha) ?_
  rw [circularElem_mul_cyclotomicGeomSum, ← prod_circularElem_add_mul_eq hp rfl hζ a,
    ← Finset.prod_mul_distrib]
  have hfac : ∀ j ∈ Finset.range p,
      circularElem ξ (a + j * m) * cyclotomicGeomSum ξ c (a + j * m) =
        1 - ((ξ ^ m) ^ c) ^ j * ξ ^ (c * a) := by
    intro j _
    rw [circularElem_mul_cyclotomicGeomSum, circularElem,
      show c * (a + j * m) = m * c * j + c * a by ring, pow_add, pow_mul, pow_mul]
  rw [Finset.prod_congr rfl hfac, prod_one_sub_pow_mul_eq hp.pos hζc (ξ ^ (c * a)),
    ← pow_mul, show c * a * p = p * (c * a) by ring, pow_mul, circularElem]

/-- Sinnott–Kato ramified Galois-conjugate norm compatibility on `cyclotomicRatioUnit` in `Aˣ`:
when `p ∣ m` and `Nat.Coprime a p`, `∏_{j < p} u_{pm, c}((1 + j * m) * a) = u_{m, c}(a)`. -/
theorem prod_cyclotomicRatioUnit_galoisConj_ramified {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hpm : p ∣ m) {ξ : A} (hξ : IsPrimitiveRoot ξ (p * m)) {c a : ℕ}
    (hc : Nat.Coprime c (p * m)) (hap : Nat.Coprime a p) (ha : ¬ m ∣ a) :
    ∏ j ∈ Finset.range p,
        cyclotomicRatioUnit hξ hc
          (not_dvd_mul_of_coprime (coprime_one_add_mul_of_dvd hp hpm j)
            (fun hdvd ↦ ha ((dvd_mul_left m p).trans hdvd))) =
      cyclotomicRatioUnit (isPrimitiveRoot_pow_prime_left hp.pos hm hξ)
        hc.coprime_mul_left_right ha := by
  have hη : IsPrimitiveRoot (ξ ^ p) m := isPrimitiveRoot_pow_prime_left hp.pos hm hξ
  ext
  rw [← Units.coeHom_apply, map_prod]
  simp only [Units.coeHom_apply, val_cyclotomicRatioUnit]
  refine mul_left_cancel₀ (circularElem_ne_zero_of_not_dvd hη ha) ?_
  rw [circularElem_mul_cyclotomicGeomSum, ← prod_circularElem_galoisConj_eq hp hm hξ hap,
    ← Finset.prod_mul_distrib]
  have hfac : ∀ j ∈ Finset.range p,
      circularElem ξ ((1 + j * m) * a) * cyclotomicGeomSum ξ c ((1 + j * m) * a) =
        circularElem ξ ((1 + j * m) * (c * a)) := by
    intro j _
    rw [circularElem_mul_cyclotomicGeomSum,
      show c * ((1 + j * m) * a) = (1 + j * m) * (c * a) by ring]
  rw [Finset.prod_congr rfl hfac]
  exact prod_circularElem_galoisConj_eq hp hm hξ (hc.coprime_mul_right_right.mul_left hap)

/-- Canonical computable index `j₀ < p` at an unramified prime `Nat.Coprime p m` for which
`p ∣ 1 + j₀ * m`, corresponding to the Frobenius inverse `Frob_p⁻¹` on `m`-th roots of unity. -/
def unramifiedFrobIndex (p m : ℕ) : ℕ :=
  ((List.range p).find? fun j ↦ (1 + j * m) % p == 0).getD 0

private lemma exists_find_unramifiedFrobIndex {p m : ℕ} (hp : p.Prime) (hpm : Nat.Coprime p m) :
    ∃ j₀ < p, (List.range p).find? (fun j ↦ (1 + j * m) % p == 0) = some j₀ ∧
      (1 + j₀ * m) % p = 0 := by
  set k := coprimeModInv m p
  have hk_lt : k < p := coprimeModInv_lt hp.two_le hpm.symm
  have hk_mod : m * k % p = 1 := mul_coprimeModInv_mod_eq_one hp.two_le hpm.symm
  have hk_ne : k ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, Nat.zero_mod] at hk_mod
    exact Nat.zero_ne_one hk_mod
  obtain ⟨r, hr⟩ : ∃ r, p = k + r := ⟨p - k, (Nat.add_sub_of_le hk_lt.le).symm⟩
  have hr_lt : r < p := by omega
  have hr_mod : (1 + r * m) % p = 0 := by
    have hsum : 1 + r * m + m * k = 1 + m * p :=
      (show 1 + r * m + m * k = 1 + m * (k + r) by ring).trans (by rw [← hr])
    have hmod_sum : (1 + r * m + m * k) % p = 1 := by
      rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.one_lt]
    rw [Nat.add_mod, hk_mod] at hmod_sum
    have hlt : (1 + r * m) % p < p := Nat.mod_lt _ hp.pos
    by_contra hne
    rcases eq_or_lt_of_le (show (1 + r * m) % p + 1 ≤ p by omega) with heq | hlt2
    · rw [heq, Nat.mod_self] at hmod_sum
      exact Nat.zero_ne_one hmod_sum
    · rw [Nat.mod_eq_of_lt hlt2] at hmod_sum
      omega
  cases hfind : (List.range p).find? (fun j ↦ (1 + j * m) % p == 0) with
  | none =>
    have hfalse := List.find?_eq_none.mp hfind r (List.mem_range.mpr hr_lt)
    simp [hr_mod] at hfalse
  | some j₀ =>
    have hsome : ((1 + j₀ * m) % p == 0) = true :=
      @List.find?_some _ (fun j ↦ (1 + j * m) % p == 0) _ _ hfind
    exact ⟨j₀, List.mem_range.mp (List.mem_of_find?_eq_some hfind), rfl, beq_iff_eq.mp hsome⟩

/-- When `p` is prime and `Nat.Coprime p m`, `unramifiedFrobIndex p m < p`. -/
theorem unramifiedFrobIndex_lt {p m : ℕ} (hp : p.Prime) (hpm : Nat.Coprime p m) :
    unramifiedFrobIndex p m < p := by
  obtain ⟨j₀, hj₀_lt, hfind, -⟩ := exists_find_unramifiedFrobIndex hp hpm
  rw [unramifiedFrobIndex, hfind, Option.getD_some]
  exact hj₀_lt

/-- When `p` is prime and `Nat.Coprime p m`, `p` divides `1 + unramifiedFrobIndex p m * m`. -/
theorem prime_dvd_one_add_unramifiedFrobIndex_mul {p m : ℕ} (hp : p.Prime)
    (hpm : Nat.Coprime p m) : p ∣ 1 + unramifiedFrobIndex p m * m := by
  obtain ⟨j₀, -, hfind, hj₀_mod⟩ := exists_find_unramifiedFrobIndex hp hpm
  rw [unramifiedFrobIndex, hfind, Option.getD_some]
  exact Nat.dvd_of_mod_eq_zero hj₀_mod

/-- For every `j ∈ (Finset.range p).erase (unramifiedFrobIndex p m)`, `1 + j * m` is coprime to
`p * m`. -/
theorem coprime_one_add_mul_of_mem_erase_unramifiedFrobIndex {p m j : ℕ} (hp : p.Prime)
    (hpm : Nat.Coprime p m) (hj : j ∈ (Finset.range p).erase (unramifiedFrobIndex p m)) :
    Nat.Coprime (1 + j * m) (p * m) := by
  have hj_ne : j ≠ unramifiedFrobIndex p m := (Finset.mem_erase.mp hj).1
  have hj_lt : j < p := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
  have hj₀_lt : unramifiedFrobIndex p m < p := unramifiedFrobIndex_lt hp hpm
  have hlt_abs : ∀ a b : ℕ, a < b → b < p → p ∣ 1 + a * m → p ∣ 1 + b * m → False := by
    intro a b hab hbp ha hb
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, (Nat.add_sub_of_le hab.le).symm⟩
    rw [show 1 + (a + d) * m = (1 + a * m) + d * m by ring] at hb
    have hd : p ∣ d := hpm.dvd_of_dvd_mul_right ((Nat.dvd_add_right ha).mp hb)
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  have hnot_dvd : ¬ p ∣ 1 + j * m := fun hdvd ↦ by
    have hdvd0 := prime_dvd_one_add_unramifiedFrobIndex_mul hp hpm
    rcases lt_trichotomy j (unramifiedFrobIndex p m) with hlt | rfl | hgt
    · exact hlt_abs j _ hlt hj₀_lt hdvd hdvd0
    · exact hj_ne rfl
    · exact hlt_abs _ j hgt hj_lt hdvd0 hdvd
  have hcop_p : Nat.Coprime (1 + j * m) p := (hp.coprime_iff_not_dvd.mpr hnot_dvd).symm
  have hcop_m : Nat.Coprime (1 + j * m) m :=
    Nat.coprime_of_dvd' fun _ _ hq1 hqm ↦ (Nat.dvd_add_left (dvd_mul_of_dvd_right hqm j)).mp hq1
  exact hcop_p.mul_right hcop_m

/-- At the missing index `j₀ = unramifiedFrobIndex p m`, `ξ ^ ((1 + j₀ * m) * a)` equals the
inverse-Frobenius image `(ξ ^ p) ^ (coprimeModInv p m * a)`. -/
theorem pow_one_add_unramifiedFrobIndex_mul_eq_frobInv {R : Type*} [CommRing R] {p m : ℕ}
    (hp : p.Prime) (hm : 2 ≤ m) (hpm : Nat.Coprime p m) {ξ : R}
    (hξ : IsPrimitiveRoot ξ (p * m)) (a : ℕ) :
    ξ ^ ((1 + unramifiedFrobIndex p m * m) * a) = (ξ ^ p) ^ (coprimeModInv p m * a) := by
  obtain ⟨q, hq⟩ := prime_dvd_one_add_unramifiedFrobIndex_mul hp hpm
  have hη : (ξ ^ p) ^ m = 1 := by rw [← pow_mul, hξ.pow_eq_one]
  have hmod_q : (p * q) % m = 1 := by rw [← hq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
  have hpow_q : (ξ ^ p) ^ q = (ξ ^ p) ^ coprimeModInv p m := by
    calc
      (ξ ^ p) ^ q = (ξ ^ p) ^ ((p * coprimeModInv p m) * q) := by
        rw [pow_mul, pow_mul_coprimeModInv hη hm hpm]
      _ = (ξ ^ p) ^ ((p * q) * coprimeModInv p m) := by
        congr 1
        ring
      _ = (ξ ^ p) ^ coprimeModInv p m := by
        rw [← Nat.mod_add_div (p * q) m, hmod_q,
          show (1 + m * (p * q / m)) * coprimeModInv p m =
            coprimeModInv p m + m * ((p * q / m) * coprimeModInv p m) by ring,
          pow_add, pow_mul, hη, one_pow, mul_one]
  rw [hq, show p * q * a = p * (q * a) by ring, pow_mul, pow_mul, hpow_q, ← pow_mul]

/-- Sinnott–Kato unramified circular norm relation (`Nat.Coprime p m`): multiplying the Galois norm
product over `j ≠ j₀` by `1 - η ^ (p' * a)` (`η = ξ ^ p`, `p' = coprimeModInv p m`) gives
`1 - η ^ a`. -/
theorem prod_circularElem_unramified_mul_frobInv {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (hpm : Nat.Coprime p m) {ξ : A} (hξ : IsPrimitiveRoot ξ (p * m)) {a : ℕ}
    (hap : Nat.Coprime a p) :
    (∏ j ∈ (Finset.range p).erase (unramifiedFrobIndex p m),
        circularElem ξ ((1 + j * m) * a)) *
      circularElem (ξ ^ p) (coprimeModInv p m * a) =
      circularElem (ξ ^ p) a := by
  have hj₀_mem : unramifiedFrobIndex p m ∈ Finset.range p :=
    Finset.mem_range.mpr (unramifiedFrobIndex_lt hp hpm)
  have hfrob : circularElem (ξ ^ p) (coprimeModInv p m * a) =
      circularElem ξ ((1 + unramifiedFrobIndex p m * m) * a) := by
    rw [circularElem, circularElem,
      pow_one_add_unramifiedFrobIndex_mul_eq_frobInv hp hm hpm hξ a]
  rw [hfrob, mul_comm,
    Finset.mul_prod_erase (Finset.range p) (fun j ↦ circularElem ξ ((1 + j * m) * a)) hj₀_mem]
  exact prod_circularElem_galoisConj_eq hp (by omega) hξ hap

private lemma prod_cyclotomicRatioUnit_unramified_mul_frobInv_aux {p m : ℕ} (hp : p.Prime)
    (hm : 2 ≤ m) (hpm : Nat.Coprime p m) {ξ : A} (hξ : IsPrimitiveRoot ξ (p * m)) {c a : ℕ}
    (hc : Nat.Coprime c (p * m)) (hap : Nat.Coprime a p) (ha : ¬ m ∣ a) :
    (∏ j ∈ ((Finset.range p).erase (unramifiedFrobIndex p m)).attach,
        cyclotomicRatioUnit hξ hc
          (not_dvd_mul_of_coprime
            (coprime_one_add_mul_of_mem_erase_unramifiedFrobIndex hp hpm j.2)
            (fun hdvd ↦ ha ((dvd_mul_left m p).trans hdvd)))) *
      cyclotomicRatioUnit (isPrimitiveRoot_pow_prime_left hp.pos (by omega) hξ)
        hc.coprime_mul_left_right
        (not_dvd_mul_of_coprime (coprime_coprimeModInv_left hpm) ha) =
      cyclotomicRatioUnit (isPrimitiveRoot_pow_prime_left hp.pos (by omega) hξ)
        hc.coprime_mul_left_right ha := by
  have hη : IsPrimitiveRoot (ξ ^ p) m := isPrimitiveRoot_pow_prime_left hp.pos (by omega) hξ
  set s := (Finset.range p).erase (unramifiedFrobIndex p m)
  have hprod_mul : (∏ j ∈ s, circularElem ξ ((1 + j * m) * a)) *
      (∏ j ∈ s.attach, cyclotomicGeomSum ξ c ((1 + j.1 * m) * a)) =
      ∏ j ∈ s, circularElem ξ ((1 + j * m) * (c * a)) := by
    rw [← Finset.prod_attach s (fun j ↦ circularElem ξ ((1 + j * m) * a)),
      ← Finset.prod_attach s (fun j ↦ circularElem ξ ((1 + j * m) * (c * a))),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [circularElem_mul_cyclotomicGeomSum,
      show c * ((1 + j.1 * m) * a) = (1 + j.1 * m) * (c * a) by ring]
  have hfrob_mul : circularElem (ξ ^ p) (coprimeModInv p m * a) *
      cyclotomicGeomSum (ξ ^ p) c (coprimeModInv p m * a) =
      circularElem (ξ ^ p) (coprimeModInv p m * (c * a)) := by
    rw [circularElem_mul_cyclotomicGeomSum,
      show c * (coprimeModInv p m * a) = coprimeModInv p m * (c * a) by ring]
  ext
  rw [Units.val_mul, ← Units.coeHom_apply, map_prod]
  simp only [Units.coeHom_apply, val_cyclotomicRatioUnit]
  refine mul_left_cancel₀ (circularElem_ne_zero_of_not_dvd hη ha) ?_
  calc
    circularElem (ξ ^ p) a *
        ((∏ j ∈ s.attach, cyclotomicGeomSum ξ c ((1 + j.1 * m) * a)) *
          cyclotomicGeomSum (ξ ^ p) c (coprimeModInv p m * a)) =
      ((∏ j ∈ s, circularElem ξ ((1 + j * m) * a)) *
          circularElem (ξ ^ p) (coprimeModInv p m * a)) *
        ((∏ j ∈ s.attach, cyclotomicGeomSum ξ c ((1 + j.1 * m) * a)) *
          cyclotomicGeomSum (ξ ^ p) c (coprimeModInv p m * a)) := by
        rw [prod_circularElem_unramified_mul_frobInv hp hm hpm hξ hap]
    _ = ((∏ j ∈ s, circularElem ξ ((1 + j * m) * a)) *
          (∏ j ∈ s.attach, cyclotomicGeomSum ξ c ((1 + j.1 * m) * a))) *
        (circularElem (ξ ^ p) (coprimeModInv p m * a) *
          cyclotomicGeomSum (ξ ^ p) c (coprimeModInv p m * a)) := by ring
    _ = (∏ j ∈ s, circularElem ξ ((1 + j * m) * (c * a))) *
          circularElem (ξ ^ p) (coprimeModInv p m * (c * a)) := by
        rw [hprod_mul, hfrob_mul]
    _ = circularElem (ξ ^ p) (c * a) :=
        prod_circularElem_unramified_mul_frobInv hp hm hpm hξ
          (hc.coprime_mul_right_right.mul_left hap)
    _ = circularElem (ξ ^ p) a * cyclotomicGeomSum (ξ ^ p) c a :=
        (circularElem_mul_cyclotomicGeomSum (ξ ^ p) c a).symm

/-- Sinnott–Kato unramified Euler-factor formula in `Aˣ` via `cyclotomicRatioUnitInv`. -/
theorem prod_cyclotomicRatioUnit_unramified_eq_eulerFactor {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (hpm : Nat.Coprime p m) {ξ : A} (hξ : IsPrimitiveRoot ξ (p * m)) {c a : ℕ}
    (hc : Nat.Coprime c (p * m)) (hap : Nat.Coprime a p) (ha : ¬ m ∣ a) :
    ∏ j ∈ ((Finset.range p).erase (unramifiedFrobIndex p m)).attach,
        cyclotomicRatioUnit hξ hc
          (not_dvd_mul_of_coprime
            (coprime_one_add_mul_of_mem_erase_unramifiedFrobIndex hp hpm j.2)
            (fun hdvd ↦ ha ((dvd_mul_left m p).trans hdvd))) =
      cyclotomicRatioUnit (isPrimitiveRoot_pow_prime_left hp.pos (by omega) hξ)
          hc.coprime_mul_left_right ha *
        cyclotomicRatioUnitInv (isPrimitiveRoot_pow_prime_left hp.pos (by omega) hξ)
          hc.coprime_mul_left_right
          (not_dvd_mul_of_coprime (coprime_coprimeModInv_left hpm) ha) := by
  have hmul := prod_cyclotomicRatioUnit_unramified_mul_frobInv_aux hp hm hpm hξ hc hap ha
  have hinv := cyclotomicRatioUnit_mul_inv_eq_one
    (isPrimitiveRoot_pow_prime_left hp.pos (by omega) hξ)
    hc.coprime_mul_left_right
    (not_dvd_mul_of_coprime (coprime_coprimeModInv_left hpm) ha)
  calc
    _ = (_ * _) * _ := by rw [mul_assoc, hinv, mul_one]
    _ = _ := by rw [hmul]

/-- Additive Galois-module form of Sinnott–Kato unramified norm compatibility in `Additive Aˣ`,
displaying the exact Euler factor `(1 - Frob_p⁻¹) • u_{m, c}(a)`. -/
theorem sum_additive_cyclotomicRatioUnit_unramified {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (hpm : Nat.Coprime p m) {ξ : A} (hξ : IsPrimitiveRoot ξ (p * m)) {c a : ℕ}
    (hc : Nat.Coprime c (p * m)) (hap : Nat.Coprime a p) (ha : ¬ m ∣ a) :
    ∑ j ∈ ((Finset.range p).erase (unramifiedFrobIndex p m)).attach,
        Additive.ofMul (cyclotomicRatioUnit hξ hc
          (not_dvd_mul_of_coprime
            (coprime_one_add_mul_of_mem_erase_unramifiedFrobIndex hp hpm j.2)
            (fun hdvd ↦ ha ((dvd_mul_left m p).trans hdvd)))) =
      Additive.ofMul
          (cyclotomicRatioUnit (isPrimitiveRoot_pow_prime_left hp.pos (by omega) hξ)
            hc.coprime_mul_left_right ha) -
        Additive.ofMul
          (cyclotomicRatioUnit (isPrimitiveRoot_pow_prime_left hp.pos (by omega) hξ)
            hc.coprime_mul_left_right
            (not_dvd_mul_of_coprime (coprime_coprimeModInv_left hpm) ha)) := by
  rw [← ofMul_prod, eq_sub_iff_add_eq, ← ofMul_mul,
    prod_cyclotomicRatioUnit_unramified_mul_frobInv_aux hp hm hpm hξ hc hap ha]

end SinnottKatoTowerNormCompatibility

section IwasawaRelativeNormEvaluation

/-- Evaluating `Iwasawa.omegaPoly p A n` at `(ζ ^ a) - 1` yields `- circularElem ζ (a * p ^ n)`. -/
theorem eval_pow_sub_one_omegaPoly_eq_neg_circularElem (p : ℕ) {A : Type*} [CommRing A]
    (n : ℕ) (ζ : A) (a : ℕ) :
    (Iwasawa.omegaPoly p A n).eval ((ζ ^ a) - 1) = - circularElem ζ (a * p ^ n) := by
  rw [Iwasawa.omegaPoly_def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, add_sub_cancel, ← pow_mul, circularElem, neg_sub]

/-- Whenever `ζ ^ (p ^ n) = 1`, `ζ - 1` is a root of `Iwasawa.omegaPoly p A n`. -/
theorem eval_sub_one_omegaPoly_eq_zero_of_pow_eq_one (p : ℕ) {A : Type*} [CommRing A]
    (n : ℕ) {ζ : A} (hζ : ζ ^ (p ^ n) = 1) :
    (Iwasawa.omegaPoly p A n).eval (ζ - 1) = 0 := by
  have hev := eval_pow_sub_one_omegaPoly_eq_neg_circularElem p n ζ 1
  rw [pow_one, one_mul, circularElem, hζ, sub_self, neg_zero] at hev
  exact hev

/-- Polynomial identification between `Iwasawa.nuPoly p A k (k + d)` and `cyclotomicGeomPoly`
composed with `1 + X`. -/
theorem nuPoly_eq_cyclotomicGeomPoly_comp (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    (k d : ℕ) :
    Iwasawa.nuPoly p A k (k + d) =
      (cyclotomicGeomPoly A (p ^ d) (p ^ k)).comp (1 + Polynomial.X) := by
  rw [Iwasawa.nuPoly_eq_sum_one_add_X_pow p A (Nat.le_add_right k d), Nat.add_sub_cancel_left,
    cyclotomicGeomPoly, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.pow_comp, Polynomial.X_comp]

/-- Evaluating `Iwasawa.nuPoly p A k (k + d)` at `X = (ζ ^ a) - 1` yields
`cyclotomicGeomSum ζ (p ^ d) (a * p ^ k)`. -/
theorem eval_pow_sub_one_nuPoly_eq_cyclotomicGeomSum (p : ℕ) [Fact p.Prime] {A : Type*}
    [CommRing A] (k d : ℕ) (ζ : A) (a : ℕ) :
    (Iwasawa.nuPoly p A k (k + d)).eval ((ζ ^ a) - 1) =
      cyclotomicGeomSum ζ (p ^ d) (a * p ^ k) := by
  rw [nuPoly_eq_cyclotomicGeomPoly_comp, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, add_sub_cancel, eval_cyclotomicGeomPoly,
    cyclotomicGeomSum, cyclotomicGeomSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← pow_mul, show a * (j * p ^ k) = j * (a * p ^ k) by ring]

/-- Inside the `p`-power tower, if `IsPrimitiveRoot ζ (p ^ (k + (d + 1)))` in a domain `A`, then
`ζ - 1` is a root of `Iwasawa.nuPoly p A k (k + (d + 1))`. -/
theorem eval_sub_one_nuPoly_eq_zero_of_isPrimitiveRoot (p : ℕ) [hp : Fact p.Prime] {A : Type*}
    [CommRing A] [IsDomain A] (k d : ℕ) {ζ : A}
    (hζ : IsPrimitiveRoot ζ (p ^ (k + (d + 1)))) :
    (Iwasawa.nuPoly p A k (k + (d + 1))).eval (ζ - 1) = 0 := by
  have hmul := congrArg (Polynomial.eval (ζ - 1))
    (Iwasawa.nuPoly_mul_omegaPoly p A (Nat.le_add_right k (d + 1)))
  rw [Polynomial.eval_mul, eval_sub_one_omegaPoly_eq_zero_of_pow_eq_one p _ hζ.pow_eq_one,
    Iwasawa.omegaPoly_def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, add_sub_cancel] at hmul
  have hne : ζ ^ (p ^ k) - 1 ≠ 0 := by
    intro h0
    have hdvd := hζ.dvd_of_pow_eq_one (p ^ k) (sub_eq_zero.mp h0)
    have hle : k + (d + 1) ≤ k := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hdvd
    omega
  exact (mul_eq_zero.mp hmul).resolve_right hne

/-- At a tame conductor `m` coprime to `p`, evaluating `Iwasawa.nuPoly p A 0 d` at
`X = (ζ ^ a) - 1` (`¬ m ∣ a`) gives `(cyclotomicRatioUnit hζ (hpm.pow_left d) ha : A)`. -/
theorem eval_pow_sub_one_nuPoly_eq_cyclotomicRatioUnit (p : ℕ) [Fact p.Prime] {A : Type*}
    [CommRing A] [IsDomain A] {m : ℕ} {ζ : A} (hζ : IsPrimitiveRoot ζ m)
    (hpm : Nat.Coprime p m) {a : ℕ} (ha : ¬ m ∣ a) (d : ℕ) :
    (Iwasawa.nuPoly p A 0 d).eval ((ζ ^ a) - 1) =
      (cyclotomicRatioUnit hζ (hpm.pow_left d) ha : A) := by
  have hev := eval_pow_sub_one_nuPoly_eq_cyclotomicGeomSum p 0 d ζ a
  rw [zero_add, pow_zero, mul_one] at hev
  rw [hev, val_cyclotomicRatioUnit]

end IwasawaRelativeNormEvaluation

section CompositeConductorsAndConcreteProducers

/-- Sinnott–Washington composite-conductor unit theorem: in any integral domain `A`, if
`IsPrimitiveRoot ζ m` (`0 < m`) and `m` is not a prime power, then `1 - ζ` is already a unit. -/
theorem isUnit_circularElem_of_not_prime_pow {A : Type*} [CommRing A] [IsDomain A] {m : ℕ}
    (hm : 0 < m) (hnp : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ m) {ζ : A}
    (hζ : IsPrimitiveRoot ζ m) : IsUnit (circularElem ζ 1) := by
  have heval : (Polynomial.cyclotomic m ℤ).eval 1 = 1 :=
    Polynomial.eval_one_cyclotomic_not_prime_pow hnp
  have hdvd : (Polynomial.X : ℤ[X]) - 1 ∣ Polynomial.cyclotomic m ℤ - 1 := by
    simpa [heval] using Polynomial.X_sub_C_dvd_sub_C_eval (p := Polynomial.cyclotomic m ℤ) (a := 1)
  obtain ⟨q, hq⟩ := hdvd
  have hpoly : (1 - (Polynomial.X : ℤ[X])) * q = 1 - Polynomial.cyclotomic m ℤ := by
    linear_combination hq
  have haeval := congrArg (Polynomial.aeval ζ) hpoly
  have hroot : Polynomial.aeval ζ (Polynomial.cyclotomic m ℤ) = 0 := by
    have : NeZero m := ⟨hm.ne'⟩
    rw [Polynomial.aeval_def]
    exact hζ.eval₂_cyclotomic (algebraMap ℤ A)
  rw [map_mul, map_sub, map_one, Polynomial.aeval_X, map_sub, map_one, hroot, sub_zero,
    ← circularElem_one] at haeval
  exact IsUnit.of_mul_eq_one _ haeval

private lemma isDomain_adjoinRoot_cyclotomic_int {m : ℕ} (hm : 0 < m) :
    IsDomain (AdjoinRoot (Polynomial.cyclotomic m ℤ)) :=
  AdjoinRoot.isDomain_of_prime
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp (Polynomial.cyclotomic.irreducible hm))

private lemma isDomain_adjoinRoot_cyclotomic_rat {m : ℕ} (hm : 0 < m) :
    IsDomain (AdjoinRoot (Polynomial.cyclotomic m ℚ)) :=
  AdjoinRoot.isDomain_of_prime (Polynomial.cyclotomic.irreducible_rat hm).prime

/-- Over a characteristic-zero ring `R` (`0 < m`) for which `AdjoinRoot (cyclotomic m R)` is a
domain, `AdjoinRoot.root (Polynomial.cyclotomic m R)` is a primitive `m`-th root of unity. -/
theorem isPrimitiveRoot_adjoinRoot_cyclotomic {R : Type*} [CommRing R] [CharZero R] {m : ℕ}
    (hm : 0 < m) (hdom : IsDomain (AdjoinRoot (Polynomial.cyclotomic m R))) :
    IsPrimitiveRoot (AdjoinRoot.root (Polynomial.cyclotomic m R)) m := by
  have hdeg : 0 < (Polynomial.cyclotomic m R).degree := by
    rw [Polynomial.degree_cyclotomic]
    exact WithBot.coe_pos.mpr (Nat.totient_pos.mpr hm)
  have hinj : Function.Injective (AdjoinRoot.of (Polynomial.cyclotomic m R)) :=
    AdjoinRoot.of.injective_of_monic_of_degree_pos (Polynomial.cyclotomic.monic m R) hdeg
  have hnez : NeZero (m : AdjoinRoot (Polynomial.cyclotomic m R)) :=
    ⟨fun h0 ↦ hm.ne' (Nat.cast_eq_zero.mp (hinj (by simpa using h0)))⟩
  have hroot : Polynomial.IsRoot
      (Polynomial.cyclotomic m (AdjoinRoot (Polynomial.cyclotomic m R)))
      (AdjoinRoot.root (Polynomial.cyclotomic m R)) := by
    simpa only [Polynomial.map_cyclotomic] using
      AdjoinRoot.isRoot_root (Polynomial.cyclotomic m R)
  exact (@Polynomial.isRoot_cyclotomic_iff _ _ m hdom hnez _).mp hroot

private lemma mk_cyclotomic_ne_zero_of_eval {R : Type*} [CommRing R] {m : ℕ} {g : R[X]}
    {x : R} (hx : g.eval x ≠ 0) (hdeg : g.degree < (Polynomial.cyclotomic m R).degree) :
    AdjoinRoot.mk (Polynomial.cyclotomic m R) g ≠ 0 := by
  refine AdjoinRoot.mk_ne_zero_of_degree_lt (Polynomial.cyclotomic.monic m R) ?_ hdeg
  intro h0
  rw [h0, Polynomial.eval_zero] at hx
  exact hx rfl

/-- Concrete generator `ζ₅` of `AdjoinRoot (Polynomial.cyclotomic 5 ℚ)` (`deg = 4`, Producer #1). -/
noncomputable def zetaFiveRat : AdjoinRoot (Polynomial.cyclotomic 5 ℚ) :=
  AdjoinRoot.root (Polynomial.cyclotomic 5 ℚ)

/-- The `5`-th cyclotomic polynomial over `ℚ` has exact degree `4`. -/
theorem degree_cyclotomic_five_rat : (Polynomial.cyclotomic 5 ℚ).degree = 4 := by
  rw [Polynomial.degree_cyclotomic]
  decide

/-- `zetaFiveRat` is a primitive `5`-th root of unity in
`AdjoinRoot (Polynomial.cyclotomic 5 ℚ)`. -/
theorem isPrimitiveRoot_zetaFiveRat : IsPrimitiveRoot zetaFiveRat 5 :=
  isPrimitiveRoot_adjoinRoot_cyclotomic (by norm_num)
    (isDomain_adjoinRoot_cyclotomic_rat (by norm_num))

/-- Concrete `c = 2`-smoothed circular unit `1 + ζ₅` in `(AdjoinRoot (cyclotomic 5 ℚ))ˣ`. -/
noncomputable def zetaFiveRatUnitTwo : (AdjoinRoot (Polynomial.cyclotomic 5 ℚ))ˣ :=
  @cyclotomicRatioUnit (AdjoinRoot (Polynomial.cyclotomic 5 ℚ)) _
    (AdjoinRoot.isDomain_of_prime (Polynomial.cyclotomic.irreducible_rat (by norm_num)).prime)
    5 zetaFiveRat isPrimitiveRoot_zetaFiveRat 2 1 (by decide) (by decide)

/-- Concrete `c = 3`-smoothed circular unit `1 + ζ₅ + ζ₅^2` in `(AdjoinRoot (cyclotomic 5 ℚ))ˣ`. -/
noncomputable def zetaFiveRatUnitThree : (AdjoinRoot (Polynomial.cyclotomic 5 ℚ))ˣ :=
  @cyclotomicRatioUnit (AdjoinRoot (Polynomial.cyclotomic 5 ℚ)) _
    (AdjoinRoot.isDomain_of_prime (Polynomial.cyclotomic.irreducible_rat (by norm_num)).prime)
    5 zetaFiveRat isPrimitiveRoot_zetaFiveRat 3 1 (by decide) (by decide)

/-- Explicit value `(zetaFiveRatUnitTwo : AdjoinRoot (cyclotomic 5 ℚ)) = 1 + ζ₅`. -/
theorem val_zetaFiveRatUnitTwo :
    (zetaFiveRatUnitTwo : AdjoinRoot (Polynomial.cyclotomic 5 ℚ)) = 1 + zetaFiveRat := by
  change cyclotomicGeomSum zetaFiveRat 2 1 = 1 + zetaFiveRat
  rw [cyclotomicGeomSum_two, pow_one]

/-- Explicit value `(zetaFiveRatUnitThree : AdjoinRoot (cyclotomic 5 ℚ)) = 1 + ζ₅ + ζ₅ ^ 2`. -/
theorem val_zetaFiveRatUnitThree :
    (zetaFiveRatUnitThree : AdjoinRoot (Polynomial.cyclotomic 5 ℚ)) =
      1 + zetaFiveRat + zetaFiveRat ^ 2 := by
  change cyclotomicGeomSum zetaFiveRat 3 1 = 1 + zetaFiveRat + zetaFiveRat ^ 2
  rw [cyclotomicGeomSum_three, pow_one, mul_one]

/-- Explicit Bezout inverse identity `(1 + ζ₅) * (1 + ζ₅ ^ 2 + ζ₅ ^ 4) = 1`. -/
theorem zetaFiveRat_two_mul_three_inv_eq_one :
    (1 + zetaFiveRat) * (1 + zetaFiveRat ^ 2 + zetaFiveRat ^ 4) = 1 := by
  have h := zetaFiveRatUnitTwo.val_inv
  change cyclotomicGeomSum zetaFiveRat 2 1 *
      cyclotomicGeomSum zetaFiveRat (coprimeModInv 2 5) (2 * 1) = 1 at h
  have hinv : coprimeModInv 2 5 = 3 := rfl
  rw [hinv, cyclotomicGeomSum_two, pow_one, cyclotomicGeomSum_three] at h
  simpa only [mul_one] using h

/-- Non-triviality `zetaFiveRatUnitTwo ≠ 1` and `zetaFiveRatUnitTwo ≠ -1`. -/
theorem zetaFiveRatUnitTwo_ne_one_and_ne_neg_one :
    zetaFiveRatUnitTwo ≠ 1 ∧ zetaFiveRatUnitTwo ≠ -1 := by
  refine ⟨fun h1 ↦ ?_, fun hneg ↦ ?_⟩
  · have hv : 1 + zetaFiveRat = 1 := by simpa [val_zetaFiveRatUnitTwo] using congrArg Units.val h1
    have hmk : AdjoinRoot.mk (Polynomial.cyclotomic 5 ℚ) Polynomial.X = 0 := by
      rw [AdjoinRoot.mk_X, ← zetaFiveRat]
      linear_combination hv
    refine mk_cyclotomic_ne_zero_of_eval (x := (1 : ℚ)) (by norm_num) ?_ hmk
    rw [Polynomial.degree_X, degree_cyclotomic_five_rat]
    decide
  · have hv : 1 + zetaFiveRat = -1 := by
      simpa [val_zetaFiveRatUnitTwo] using congrArg Units.val hneg
    have hmk : AdjoinRoot.mk (Polynomial.cyclotomic 5 ℚ) (Polynomial.X + 2) = 0 := by
      rw [map_add, AdjoinRoot.mk_X, map_ofNat, ← zetaFiveRat]
      linear_combination hv
    refine mk_cyclotomic_ne_zero_of_eval (x := (0 : ℚ)) (by norm_num) ?_ hmk
    rw [degree_cyclotomic_five_rat]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
    rw [Polynomial.degree_X, show (2 : ℚ[X]) = Polynomial.C 2 from rfl,
      Polynomial.degree_C (by norm_num)]
    decide

/-- Non-triviality `zetaFiveRatUnitThree ≠ 1`, `≠ -1`, and `≠ zetaFiveRatUnitTwo`. -/
theorem zetaFiveRatUnitThree_ne_trivial :
    zetaFiveRatUnitThree ≠ 1 ∧ zetaFiveRatUnitThree ≠ -1 ∧
      zetaFiveRatUnitThree ≠ zetaFiveRatUnitTwo := by
  have hdeg_q : (Polynomial.X ^ 2 + Polynomial.X : ℚ[X]).degree < 4 := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
    rw [Polynomial.degree_X_pow, Polynomial.degree_X]
    decide
  refine ⟨fun h1 ↦ ?_, fun hneg ↦ ?_, fun heq ↦ ?_⟩
  · have hv := congrArg Units.val h1
    rw [val_zetaFiveRatUnitThree, Units.val_one] at hv
    have hmk : AdjoinRoot.mk (Polynomial.cyclotomic 5 ℚ) (Polynomial.X ^ 2 + Polynomial.X) = 0 := by
      rw [map_add, map_pow, AdjoinRoot.mk_X, ← zetaFiveRat]
      linear_combination hv
    exact mk_cyclotomic_ne_zero_of_eval (x := (1 : ℚ)) (by norm_num)
      (degree_cyclotomic_five_rat.symm ▸ hdeg_q) hmk
  · have hv := congrArg Units.val hneg
    rw [val_zetaFiveRatUnitThree, Units.val_neg, Units.val_one] at hv
    have hmk : AdjoinRoot.mk (Polynomial.cyclotomic 5 ℚ)
        (Polynomial.X ^ 2 + Polynomial.X + 2) = 0 := by
      rw [map_add, map_add, map_pow, AdjoinRoot.mk_X, map_ofNat, ← zetaFiveRat]
      linear_combination hv
    refine mk_cyclotomic_ne_zero_of_eval (x := (0 : ℚ)) (by norm_num) ?_ hmk
    rw [degree_cyclotomic_five_rat]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hdeg_q ?_)
    rw [show (2 : ℚ[X]) = Polynomial.C 2 from rfl, Polynomial.degree_C (by norm_num)]
    decide
  · have hv := congrArg Units.val heq
    rw [val_zetaFiveRatUnitThree, val_zetaFiveRatUnitTwo] at hv
    have hmk : AdjoinRoot.mk (Polynomial.cyclotomic 5 ℚ) (Polynomial.X ^ 2) = 0 := by
      rw [map_pow, AdjoinRoot.mk_X, ← zetaFiveRat]
      linear_combination hv
    refine mk_cyclotomic_ne_zero_of_eval (x := (1 : ℚ)) (by norm_num) ?_ hmk
    rw [Polynomial.degree_X_pow, degree_cyclotomic_five_rat]
    decide

/-- Full conjugate norm product `(1 - ζ₅)(1 - ζ₅^2)(1 - ζ₅^3)(1 - ζ₅^4) = 5`. -/
theorem prod_circularElem_zetaFiveRat_eq_five :
    circularElem zetaFiveRat 1 * circularElem zetaFiveRat 2 *
      circularElem zetaFiveRat 3 * circularElem zetaFiveRat 4 = 5 := by
  have hprod := @prod_Ico_circularElem_eq_prime _ _
    (isDomain_adjoinRoot_cyclotomic_rat (by norm_num)) 5 (by decide) zetaFiveRat
    isPrimitiveRoot_zetaFiveRat
  rw [(by decide : Finset.Ico 1 5 = ({1, 2, 3, 4} : Finset ℕ))] at hprod
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_insert,
    Finset.prod_singleton, Nat.cast_ofNat] at hprod
  linear_combination hprod

/-- Integral `5`-th root of unity `ζ₅` in `AdjoinRoot (Polynomial.cyclotomic 5 ℤ)`. -/
noncomputable def zetaFiveInt : AdjoinRoot (Polynomial.cyclotomic 5 ℤ) :=
  AdjoinRoot.root (Polynomial.cyclotomic 5 ℤ)

/-- `zetaFiveInt` is a primitive `5`-th root of unity in `AdjoinRoot (cyclotomic 5 ℤ)`. -/
theorem isPrimitiveRoot_zetaFiveInt : IsPrimitiveRoot zetaFiveInt 5 :=
  isPrimitiveRoot_adjoinRoot_cyclotomic (by norm_num)
    (isDomain_adjoinRoot_cyclotomic_int (by norm_num))

/-- Integral `c = 2`-smoothed circular unit `1 + ζ₅` in `(AdjoinRoot (cyclotomic 5 ℤ))ˣ`. -/
noncomputable def zetaFiveIntUnitTwo : (AdjoinRoot (Polynomial.cyclotomic 5 ℤ))ˣ :=
  @cyclotomicRatioUnit (AdjoinRoot (Polynomial.cyclotomic 5 ℤ)) _
    (AdjoinRoot.isDomain_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (Polynomial.cyclotomic.irreducible (by norm_num))))
    5 zetaFiveInt isPrimitiveRoot_zetaFiveInt 2 1 (by decide) (by decide)

/-- Explicit value `(zetaFiveIntUnitTwo : AdjoinRoot (cyclotomic 5 ℤ)) = 1 + ζ₅`. -/
theorem val_zetaFiveIntUnitTwo :
    (zetaFiveIntUnitTwo : AdjoinRoot (Polynomial.cyclotomic 5 ℤ)) = 1 + zetaFiveInt := by
  change cyclotomicGeomSum zetaFiveInt 2 1 = 1 + zetaFiveInt
  rw [cyclotomicGeomSum_two, pow_one]

/-- The composite conductor `15 = 3 * 5` is not a prime power. -/
theorem not_prime_pow_fifteen : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ 15 := by
  intro p hp k hk
  have hp3 : 3 = p := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
    ((by decide : Nat.Prime 3).dvd_of_dvd_pow (hk.symm ▸ (by decide : 3 ∣ 15)))
  have hp5 : 5 = p := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
    ((by decide : Nat.Prime 5).dvd_of_dvd_pow (hk.symm ▸ (by decide : 5 ∣ 15)))
  omega

/-- Evaluating `Polynomial.cyclotomic 15 ℤ` at `1` yields `1`. -/
theorem eval_one_cyclotomic_fifteen_int : (Polynomial.cyclotomic 15 ℤ).eval 1 = 1 :=
  Polynomial.eval_one_cyclotomic_not_prime_pow not_prime_pow_fifteen

/-- The `15`-th cyclotomic polynomial over `ℤ` has exact degree `8`. -/
theorem degree_cyclotomic_fifteen_int : (Polynomial.cyclotomic 15 ℤ).degree = 8 :=
  (Polynomial.degree_cyclotomic 15 ℤ).trans (by decide)

/-- Explicit expansion `Φ₁₅(X) = X^8 - X^7 + X^5 - X^4 + X^3 - X + 1` in `ℤ[X]`. -/
theorem cyclotomic_fifteen_int_eq :
    Polynomial.cyclotomic 15 ℤ =
      Polynomial.X ^ 8 - Polynomial.X ^ 7 + Polynomial.X ^ 5 - Polynomial.X ^ 4 +
        Polynomial.X ^ 3 - Polynomial.X + 1 := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by norm_num : 0 < 15) ℤ
  rw [(by decide : (15 : ℕ).divisors = ({1, 3, 5, 15} : Finset ℕ))] at hprod
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_insert,
    Finset.prod_singleton] at hprod
  have hc3 : Polynomial.cyclotomic 3 ℤ = Polynomial.X ^ 2 + Polynomial.X + 1 := by
    rw [@Polynomial.cyclotomic_prime ℤ _ 3 hp3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have hc5 : Polynomial.cyclotomic 5 ℤ =
      Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 := by
    rw [@Polynomial.cyclotomic_prime ℤ _ 5 hp5]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  rw [Polynomial.cyclotomic_one ℤ, hc3, hc5] at hprod
  have hP : ((Polynomial.X - 1) * Polynomial.cyclotomic 3 ℤ * Polynomial.cyclotomic 5 ℤ).Monic :=
    ((Polynomial.monic_X_sub_C 1).mul (Polynomial.cyclotomic.monic 3 ℤ)).mul
      (Polynomial.cyclotomic.monic 5 ℤ)
  rw [hc3, hc5] at hP
  refine mul_left_cancel₀ hP.ne_zero ?_
  linear_combination hprod

/-- Concrete generator `ζ₁₅` of `AdjoinRoot (cyclotomic 15 ℤ)` (`deg = 8`, Producer #2). -/
noncomputable def zetaFifteenInt : AdjoinRoot (Polynomial.cyclotomic 15 ℤ) :=
  AdjoinRoot.root (Polynomial.cyclotomic 15 ℤ)

/-- `zetaFifteenInt` is a primitive `15`-th root of unity in `AdjoinRoot (cyclotomic 15 ℤ)`. -/
theorem isPrimitiveRoot_zetaFifteenInt : IsPrimitiveRoot zetaFifteenInt 15 :=
  isPrimitiveRoot_adjoinRoot_cyclotomic (by norm_num)
    (isDomain_adjoinRoot_cyclotomic_int (by norm_num))

/-- Explicit inverse identity `(1 - ζ₁₅) * (ζ₁₅^7 + ζ₁₅^4 + ζ₁₅^2 + ζ₁₅) = 1`. -/
theorem one_sub_zetaFifteenInt_mul_inv :
    (1 - zetaFifteenInt) *
      (zetaFifteenInt ^ 7 + zetaFifteenInt ^ 4 + zetaFifteenInt ^ 2 + zetaFifteenInt) = 1 := by
  have hpoly : (1 - (Polynomial.X : ℤ[X])) *
      (Polynomial.X ^ 7 + Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X) =
      1 - Polynomial.cyclotomic 15 ℤ := by
    rw [cyclotomic_fifteen_int_eq]
    ring
  have hmk := congrArg (AdjoinRoot.mk (Polynomial.cyclotomic 15 ℤ)) hpoly
  rw [zetaFifteenInt]
  simpa only [map_mul, map_sub, map_add, map_pow, map_one, AdjoinRoot.mk_X, AdjoinRoot.mk_self,
    sub_zero] using hmk

/-- Explicit unsmoothed unit `1 - ζ₁₅` in `(AdjoinRoot (cyclotomic 15 ℤ))ˣ` (Producer #2). -/
noncomputable def compositeCircularUnitFifteen : (AdjoinRoot (Polynomial.cyclotomic 15 ℤ))ˣ where
  val := 1 - zetaFifteenInt
  inv := zetaFifteenInt ^ 7 + zetaFifteenInt ^ 4 + zetaFifteenInt ^ 2 + zetaFifteenInt
  val_inv := one_sub_zetaFifteenInt_mul_inv
  inv_val := by
    rw [mul_comm]
    exact one_sub_zetaFifteenInt_mul_inv

/-- `1 - ζ₁₅` is already invertible in `AdjoinRoot (cyclotomic 15 ℤ)` and is `≠ ±1`. -/
theorem isUnit_one_sub_zetaFifteenInt_and_ne_pm_one :
    IsUnit (1 - zetaFifteenInt) ∧ compositeCircularUnitFifteen ≠ 1 ∧
      compositeCircularUnitFifteen ≠ -1 := by
  refine ⟨compositeCircularUnitFifteen.isUnit, fun h1 ↦ ?_, fun hneg ↦ ?_⟩
  · have hv : 1 - zetaFifteenInt = 1 := congrArg Units.val h1
    have hmk : AdjoinRoot.mk (Polynomial.cyclotomic 15 ℤ) Polynomial.X = 0 := by
      rw [AdjoinRoot.mk_X, ← zetaFifteenInt]
      linear_combination -hv
    refine mk_cyclotomic_ne_zero_of_eval (x := (1 : ℤ)) (by norm_num) ?_ hmk
    rw [Polynomial.degree_X, degree_cyclotomic_fifteen_int]
    decide
  · have hv := congrArg Units.val hneg
    rw [Units.val_neg, Units.val_one] at hv
    change 1 - zetaFifteenInt = -1 at hv
    have hmk : AdjoinRoot.mk (Polynomial.cyclotomic 15 ℤ) (2 - Polynomial.X) = 0 := by
      rw [map_sub, map_ofNat, AdjoinRoot.mk_X, ← zetaFifteenInt]
      linear_combination hv
    refine mk_cyclotomic_ne_zero_of_eval (x := (0 : ℤ)) (by norm_num) ?_ hmk
    rw [degree_cyclotomic_fifteen_int]
    refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) ?_
    rw [show (2 : ℤ[X]) = Polynomial.C 2 from rfl, Polynomial.degree_C (by norm_num),
      Polynomial.degree_X]
    decide

/-- Concrete unramified Sinnott–Kato norm relation at `15 = 3 * 5 → 5` in
`AdjoinRoot (Polynomial.cyclotomic 15 ℤ)`: `(1 - ζ₁₅)(1 - ζ₁₅^11) * (1 - (ζ₁₅^3)^2) = 1 - ζ₁₅^3`. -/
theorem unramified_norm_zetaFifteenInt :
    (circularElem zetaFifteenInt 1 * circularElem zetaFifteenInt 11) *
      circularElem (zetaFifteenInt ^ 3) 2 = circularElem (zetaFifteenInt ^ 3) 1 := by
  have hnorm := @prod_circularElem_unramified_mul_frobInv _ _
    (isDomain_adjoinRoot_cyclotomic_int (by norm_num)) 3 5
    (by decide) (by decide) (by decide) zetaFifteenInt
    (show IsPrimitiveRoot zetaFifteenInt (3 * 5) from isPrimitiveRoot_zetaFifteenInt)
    1 (by decide)
  have hj₀ : unramifiedFrobIndex 3 5 = 1 := rfl
  have hp' : coprimeModInv 3 5 = 2 := rfl
  rw [hj₀, hp', (by decide : (Finset.range 3).erase 1 = ({0, 2} : Finset ℕ))] at hnorm
  simpa only [Finset.mem_singleton, OfNat.zero_ne_ofNat, not_false_eq_true, Finset.prod_insert,
    Finset.prod_singleton, mul_one] using hnorm

/-- Concrete generator `ζ₉` of `AdjoinRoot (Polynomial.cyclotomic 9 ℤ)` (`deg = 6`, Producer #3). -/
noncomputable def zetaNineInt : AdjoinRoot (Polynomial.cyclotomic 9 ℤ) :=
  AdjoinRoot.root (Polynomial.cyclotomic 9 ℤ)

/-- `zetaNineInt` is a primitive `9`-th root of unity in `AdjoinRoot (cyclotomic 9 ℤ)`. -/
theorem isPrimitiveRoot_zetaNineInt : IsPrimitiveRoot zetaNineInt 9 :=
  isPrimitiveRoot_adjoinRoot_cyclotomic (by norm_num)
    (isDomain_adjoinRoot_cyclotomic_int (by norm_num))

/-- Concrete ramified Sinnott–Kato norm relation at `9 = 3 * 3 → 3` with zero Euler correction:
`(1 - ζ₉)(1 - ζ₉^4)(1 - ζ₉^7) = 1 - ζ₉^3`. -/
theorem ramified_norm_zetaNineInt :
    circularElem zetaNineInt 1 * circularElem zetaNineInt 4 * circularElem zetaNineInt 7 =
      circularElem (zetaNineInt ^ 3) 1 := by
  have hζ3 : IsPrimitiveRoot (zetaNineInt ^ 3) 3 :=
    isPrimitiveRoot_pow_level_right (by norm_num) (by norm_num)
      (show IsPrimitiveRoot zetaNineInt (3 * 3) from isPrimitiveRoot_zetaNineInt)
  have hprod := @prod_circularElem_add_mul_eq _ _
    (isDomain_adjoinRoot_cyclotomic_int (by norm_num)) 3 3 (by decide)
    zetaNineInt (zetaNineInt ^ 3) rfl hζ3 1
  rw [(by decide : Finset.range 3 = ({0, 1, 2} : Finset ℕ))] at hprod
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_insert,
    Finset.prod_singleton] at hprod
  linear_combination hprod

end CompositeConductorsAndConcreteProducers

section SharpnessAndCounterexamples

/-- Sharpness #1 (general prime-power conductor over `ℤ`): `1 - ζ_{p^{k+1}}` is NOT invertible in
`AdjoinRoot (Polynomial.cyclotomic (p ^ (k + 1)) ℤ)` because `Φ_{p^{k+1}}(1) = p ∉ ℤˣ`. -/
theorem not_isUnit_one_sub_root_cyclotomic_prime_pow_int {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    ¬ IsUnit (1 - AdjoinRoot.root (Polynomial.cyclotomic (p ^ (k + 1)) ℤ)) := by
  rintro ⟨u, hu⟩
  obtain ⟨g, hg⟩ : ∃ g : ℤ[X],
      AdjoinRoot.mk (Polynomial.cyclotomic (p ^ (k + 1)) ℤ) g = u.inv :=
    AdjoinRoot.induction_on (Polynomial.cyclotomic (p ^ (k + 1)) ℤ) u.inv fun g ↦ ⟨g, rfl⟩
  have hmul : AdjoinRoot.mk (Polynomial.cyclotomic (p ^ (k + 1)) ℤ) ((1 - Polynomial.X) * g) =
      AdjoinRoot.mk (Polynomial.cyclotomic (p ^ (k + 1)) ℤ) 1 := by
    rw [map_mul, map_sub, map_one, AdjoinRoot.mk_X, ← hu, hg, u.val_inv]
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_mk.mp hmul
  have hev := congrArg (Polynomial.eval 1) hq
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, sub_self, zero_mul, zero_sub, Polynomial.eval_mul,
    Polynomial.eval_one_cyclotomic_prime_pow] at hev
  have hp_unit : IsUnit (p : ℤ) := IsUnit.of_mul_eq_one (-q.eval 1) (by linear_combination hev)
  have hp2 : 2 ≤ p := hp.out.two_le
  rcases Int.isUnit_iff.mp hp_unit with hp1 | hpm1
  · omega
  · omega

/-- Sharpness #1 at `m = 5` over `ℤ`: `1 - ζ₅` is NOT invertible in `AdjoinRoot (cyclotomic 5 ℤ)`,
whereas `c = 2` smoothing `1 + ζ₅` IS invertible (`zetaFiveIntUnitTwo`). -/
theorem not_isUnit_one_sub_zetaFiveInt :
    ¬ IsUnit (1 - zetaFiveInt) ∧ IsUnit (cyclotomicGeomSum zetaFiveInt 2 1) := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨by simpa [zetaFiveInt] using @not_isUnit_one_sub_root_cyclotomic_prime_pow_int 5 hp5 0,
    zetaFiveIntUnitTwo.isUnit⟩

/-- Sharpness #2 (non-coprime vanishing): in a domain `A`, if `IsPrimitiveRoot ζ m`, `m ∣ c * a`,
and `¬ m ∣ a`, then `cyclotomicGeomSum ζ c a = 0`. -/
theorem cyclotomicGeomSum_eq_zero_of_dvd_mul {A : Type*} [CommRing A] [IsDomain A] {m c a : ℕ}
    {ζ : A} (hζ : IsPrimitiveRoot ζ m) (hdvd : m ∣ c * a) (ha : ¬ m ∣ a) :
    cyclotomicGeomSum ζ c a = 0 := by
  have hmul := circularElem_mul_cyclotomicGeomSum ζ c a
  rw [circularElem_eq_zero_of_dvd hζ.pow_eq_one hdvd] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (circularElem_ne_zero_of_not_dvd hζ ha)

/-- Sharpness #2 at `c = m = 5` (`¬ Nat.Coprime 5 5`): `cyclotomicGeomSum ζ 5 1 = 0`. -/
theorem cyclotomicGeomSum_five_one_eq_zero_and_not_isUnit {A : Type*} [CommRing A] [IsDomain A]
    {ζ : A} (hζ : IsPrimitiveRoot ζ 5) :
    ¬ Nat.Coprime 5 5 ∧ cyclotomicGeomSum ζ 5 1 = 0 ∧ ¬ IsUnit (cyclotomicGeomSum ζ 5 1) := by
  have h0 : cyclotomicGeomSum ζ 5 1 = 0 :=
    cyclotomicGeomSum_eq_zero_of_dvd_mul hζ (by decide : 5 ∣ 5 * 1) (by decide : ¬ 5 ∣ 1)
  exact ⟨by decide, h0, h0 ▸ not_isUnit_zero⟩

/-- Concrete realization of Sharpness #2 in `AdjoinRoot (Polynomial.cyclotomic 5 ℚ)`. -/
theorem not_isUnit_cyclotomicGeomSum_zetaFiveRat_five_one :
    cyclotomicGeomSum zetaFiveRat 5 1 = 0 ∧ ¬ IsUnit (cyclotomicGeomSum zetaFiveRat 5 1) := by
  have h := @cyclotomicGeomSum_five_one_eq_zero_and_not_isUnit _ _
    (isDomain_adjoinRoot_cyclotomic_rat (by norm_num)) zetaFiveRat isPrimitiveRoot_zetaFiveRat
  exact ⟨h.2.1, h.2.2⟩

/-- Sharpness #3 (necessity of `¬ m ∣ a` even when `Nat.Coprime c m`): at `c = 2, m = 5, a = 5` in
`AdjoinRoot (Polynomial.cyclotomic 5 ℤ)`, `cyclotomicGeomSum zetaFiveInt 2 5 = 2` is NOT a unit. -/
theorem not_isUnit_cyclotomicGeomSum_zetaFiveInt_two_five :
    Nat.Coprime 2 5 ∧ cyclotomicGeomSum zetaFiveInt 2 5 = 2 ∧
      ¬ IsUnit (cyclotomicGeomSum zetaFiveInt 2 5) := by
  have hsum : cyclotomicGeomSum zetaFiveInt 2 5 = 2 := by
    simpa using
      cyclotomicGeomSum_of_dvd isPrimitiveRoot_zetaFiveInt.pow_eq_one (dvd_refl 5) (c := 2)
  refine ⟨by decide, hsum, ?_⟩
  rw [hsum]
  intro hu
  let π : AdjoinRoot (Polynomial.cyclotomic 5 ℤ) →+*
      AdjoinRoot (Polynomial.cyclotomic 5 (ZMod 2)) :=
    AdjoinRoot.map (Int.castRingHom (ZMod 2)) (Polynomial.cyclotomic 5 ℤ)
      (Polynomial.cyclotomic 5 (ZMod 2)) (by rw [Polynomial.map_cyclotomic])
  have hnt : Nontrivial (AdjoinRoot (Polynomial.cyclotomic 5 (ZMod 2))) := by
    refine (AdjoinRoot.nontrivial_iff_of_monic (Polynomial.cyclotomic.monic 5 (ZMod 2))).mpr ?_
    rw [Polynomial.degree_cyclotomic]
    decide
  have hu2 : IsUnit (π 2) := hu.map π
  have hπ2 : π 2 = 0 := by
    rw [map_ofNat]
    change AdjoinRoot.of (Polynomial.cyclotomic 5 (ZMod 2)) (2 : ZMod 2) = 0
    have h20 : (2 : ZMod 2) = 0 := rfl
    rw [h20, map_zero]
  exact not_isUnit_zero (hπ2 ▸ hu2)

private lemma unramified_partial_prod_ne_base_aux {A : Type*} [CommRing A] [IsDomain A] {ξ : A}
    (hξ : IsPrimitiveRoot ξ (3 * 5))
    (hfull : (circularElem ξ 1 * circularElem ξ 11) * circularElem (ξ ^ 3) 2 =
      circularElem (ξ ^ 3) 1) :
    circularElem ξ 1 * circularElem ξ 11 ≠ circularElem (ξ ^ 3) 1 := by
  intro heq
  have hη : IsPrimitiveRoot (ξ ^ 3) 5 :=
    isPrimitiveRoot_pow_prime_left (by norm_num) (by norm_num) hξ
  have hne : circularElem (ξ ^ 3) 1 ≠ 0 := circularElem_ne_zero_of_not_dvd hη (by decide)
  rw [heq] at hfull
  have heul : circularElem (ξ ^ 3) 2 = 1 := mul_left_cancel₀ hne (hfull.trans (mul_one _).symm)
  rw [circularElem, sub_eq_self] at heul
  have hpow5 : (ξ ^ 3) ^ 5 = 0 := by
    rw [show (5 : ℕ) = 2 + 3 from rfl, pow_add, heul, zero_mul]
  rw [hη.pow_eq_one] at hpow5
  exact one_ne_zero hpow5

/-- Sharpness #4 (necessity of `p ∣ m` for zero Euler correction): at the unramified step
`15 = 3 * 5 → 5`, `(1 - ζ₁₅)(1 - ζ₁₅^11)` WITHOUT the `(1 - Frob_3⁻¹)` factor strictly disagrees
with `1 - ζ₁₅^3`. -/
theorem unramified_partial_prod_zetaFifteenInt_ne_base :
    circularElem zetaFifteenInt 1 * circularElem zetaFifteenInt 11 ≠
      circularElem (zetaFifteenInt ^ 3) 1 :=
  @unramified_partial_prod_ne_base_aux _ _ (isDomain_adjoinRoot_cyclotomic_int (by norm_num))
    zetaFifteenInt isPrimitiveRoot_zetaFifteenInt unramified_norm_zetaFifteenInt

end SharpnessAndCounterexamples

end NumberTheory.Iwasawa.KatoSyntomic.CyclotomicNormUnit
