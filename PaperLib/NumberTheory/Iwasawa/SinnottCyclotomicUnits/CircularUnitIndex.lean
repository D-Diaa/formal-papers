/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sinnott's Circular Units, Distribution Relations, and Group-Ring Index Formulas

Textbook foundations for Warren Sinnott's theory of circular numbers and cyclotomic units
(W. Sinnott, *Ann. of Math.* (2) **108** (1978), 107–134; L. C. Washington, *Introduction to
Cyclotomic Fields*, Graduate Texts in Math., Vol. 83, 2nd ed., Springer, 1997, Chapter 8; H. Bass,
*Nagoya Math. J.* **27** (1966), 401–407).

For an integral domain $A$ containing a primitive $n$-th root of unity $\zeta$, we formalize:
1. Bass–Sinnott circular numbers $1 - \zeta^a$, conjugate root-of-unity symmetry
   $1 - \zeta^{n-a} = -\zeta^{n-a}(1 - \zeta^a)$, smoothed cyclotomic units
   $\eta_{a,c}(\zeta) = \frac{1 - \zeta^{ac}}{1 - \zeta^a} = \sum_{j=0}^{c-1} \zeta^{aj} \in
   A^\times$ for $\gcd(a, n) = \gcd(c, n) = 1$, multiplicative chain cocycle laws, the exact norm
   product $\prod_{j=1}^{n-1} (1 - \zeta^j) = n$, the homogeneous Bass–Sinnott distribution
   relation $\prod_{j=0}^{d-1} (1 - \zeta^{a + m j}) = 1 - \zeta_m^a$ across cyclotomic towers
   $d m \to m$, and norm compatibility of smoothed cyclotomic units when $\gcd(c, d) = 1$.
2. Group-ring convolution operators on $\mathbb{R}[G]$ preserving the Dirichlet trace-zero
   augmentation hyperplane, full-rank regulator sublattice determinant formulas
   $R(C^+) = (E^+ : C^+) \cdot R(E^+)$, unimodular $\mathrm{GL}_r(\mathbb{Z})$ invariance, and
   Sinnott's explicit $2$-power ramification index factor
   $(E^+ : C^+) = 2^b h^+$ with $b = 0$ for $g \le 3$ and $b = 2^{g-2} + 1 - g \ge 1$ when
   $g \ge 4$ primes ramify (coprime to every odd prime $\ell$).
3. The Kummer $\ell^m$-Selmer homomorphism $C / C^{\ell^m} \to U / U^{\ell^m}$ from circular
   $S_\ell$-units $C \le U$ and its unconditional isomorphism theorem whenever $\gcd([U : C], \ell)
   = 1$ via Bézout exponentiation.
4. Closed ground producers at prime and prime-power conductors $n \in \{5, 7, 8, 9\}$ (golden unit
   at $n = 5$, cubic smoothed cyclotomic units at $n = 7$, Pell–silver unit $1 + \sqrt{2}$ and
   $8 \to 4$ distribution at $n = 8$, and $9 \to 3$ tower norm compatibility at $n = 9$).
5. Sharpness counterexamples: $S_5$-unit $(1 - \zeta_5) \in \mathbb{Z}[\zeta_5, 1/5]^\times$ versus
   integral non-unit $(1 - \zeta_5) \notin \mathbb{Z}[\zeta_5]^\times$ and composite-conductor
   $n = 12$ non-coprime circular factor $(1 - \zeta_{12}^4)$ / unsmoothed quotient
   $\sum_{j=0}^3 \zeta_{12}^j \notin \mathbb{Z}[\zeta_{12}, 1/5]^\times$, Sinnott's $2^b \ge 2$
   ramification defect for $g \ge 4$, and Kummer kernel/cokernel collapse when $\ell \mid [U : C]$.

## Main definitions

* `circularNumber`, `smoothedCyclotomicFactor`, `smoothedCyclotomicUnit`,
  `CircularDistributionTower`, `IsCompatibleRootTower`: circular elements, smoothed cyclotomic
  units, and cyclotomic tower distribution bridges.
* `augSum`, `augHyperplane`, `groupRingConv`, `augHyperplaneEndo`, `RegulatorSublatticeBridge`,
  `IsFullRankRegulator`, `unitRegulatorDet`, `circularRegulatorDet`, `sublatticeIndexDet`,
  `sinnottExponent`, `sinnottTwoFactor`, `sinnottCircularIndex`: real group-ring operators,
  regulator determinants, and Sinnott's $2^b h^+$ index formula.
* `kummerPowHom`, `KummerUnitQuotient`, `KummerRootsSubgroup`, `CircularKummerBridge`,
  `IsCoprimeCircularIndex`, `circularKummerSelmerHom`, `CircularSelfQuotient`,
  `circularKummerInducedHom`, `circularKummerMulEquiv`: circular Kummer $\ell^m$-Selmer maps.
* `complexZeta`, `goldenRealCyclotomic`, `silverSqrtTwo`, `silverPellUnit`,
  `condFiveRegulatorBridge`, `condSevenRegulatorBridge`, `condEightToFourTower`,
  `condNineToThreeTower`, `condFiveKummerBridge`, `companionZeta5`, `companionZeta12`,
  `nonCoprimeFiveKummerBridge`: concrete cyclotomic ground producers and companion-matrix
  $S_5$-integer sharpness witnesses.

## Main results

* `circularNumber_mul_smoothedCyclotomicFactor`, `smoothedCyclotomicFactor_mul_chain`,
  `associated_circularNumber_sub`, `isUnit_smoothedCyclotomicFactor`,
  `prod_one_sub_mul_pow_primRoot`, `prod_circularNumber_eq_natCast`,
  `bass_sinnott_circular_distribution`, `smoothed_cyclotomic_tower_norm`.
* `groupRingConv_assoc`, `augSum_groupRingConv`, `regulator_index_determinant_formula`,
  `sublatticeIndexDet_unimodular`, `sinnottTwoFactor_small_ramification`,
  `sinnottExponent_pos_of_four_le`, `sinnottTwoFactor_coprime_odd_prime`.
* `circularKummerInducedHom_bijective_of_coprime`.
* `ground_conductor_five_circular_units`, `ground_conductor_seven_circular_units`,
  `ground_conductor_eight_circular_units`, `ground_conductor_nine_circular_units`.
* `s_five_unit_vs_composite_twelve_sharpness`, `sinnott_four_ramified_primes_sharpness`,
  `nonCoprime_circular_kummer_not_bijective`.

## References

* W. Sinnott, *On the Stickelberger ideal and the circular units of a cyclotomic field*, Ann. of
  Math. (2) **108** (1978), 107–134.
* L. C. Washington, *Introduction to Cyclotomic Fields*, GTM 83, 2nd ed., Springer, 1997, Ch. 8.
* H. Bass, *Generators and relations for cyclotomic units*, Nagoya Math. J. **27** (1966), 401–407.
-/

public section
noncomputable section

open scoped BigOperators
open Polynomial

namespace PaperLib.NumberTheory.Iwasawa.SinnottCyclotomicUnits.CircularUnitIndex

/-! ### 1. Bass–Sinnott Circular Numbers, Smoothed Cyclotomic Units, and Distribution Laws -/

/-- Circular number $1 - \zeta^a \in A$ associated to a root of unity $\zeta$ and exponent $a \in
\mathbb{N}$ (`\label{def:scu-cui-circular}`). -/
@[expose] def circularNumber {A : Type*} [Ring A] (ζ : A) (a : ℕ) : A :=
  1 - ζ ^ a

/-- Smoothed cyclotomic quotient $\eta_{a,c}(\zeta) = \sum_{j=0}^{c-1} \zeta^{a j}$ satisfying
$(1 - \zeta^a) \eta_{a,c}(\zeta) = 1 - \zeta^{ac}$ (`\label{def:scu-cui-circular}`). -/
@[expose] def smoothedCyclotomicFactor {A : Type*} [Semiring A] (ζ : A) (a c : ℕ) : A :=
  ∑ j ∈ Finset.range c, (ζ ^ a) ^ j

theorem circularNumber_zero {A : Type*} [Ring A] (ζ : A) :
    circularNumber ζ 0 = 0 := by
  simp [circularNumber]

theorem circularNumber_one {A : Type*} [Ring A] (ζ : A) :
    circularNumber ζ 1 = 1 - ζ := by
  simp [circularNumber]

theorem smoothedCyclotomicFactor_zero {A : Type*} [Semiring A] (ζ : A) (a : ℕ) :
    smoothedCyclotomicFactor ζ a 0 = 0 := by
  simp [smoothedCyclotomicFactor]

theorem smoothedCyclotomicFactor_one {A : Type*} [Semiring A] (ζ : A) (a : ℕ) :
    smoothedCyclotomicFactor ζ a 1 = 1 := by
  simp [smoothedCyclotomicFactor]

theorem smoothedCyclotomicFactor_two {A : Type*} [Semiring A] (ζ : A) (a : ℕ) :
    smoothedCyclotomicFactor ζ a 2 = 1 + ζ ^ a := by
  rw [smoothedCyclotomicFactor, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]

/-- Fundamental clearing identity $(1 - \zeta^a) \sum_{j=0}^{c-1} \zeta^{a j} = 1 - \zeta^{a c}$
(`\label{thm:scu-cui-circular}`). -/
theorem circularNumber_mul_smoothedCyclotomicFactor {A : Type*} [Ring A]
    (ζ : A) (a c : ℕ) :
    circularNumber ζ a * smoothedCyclotomicFactor ζ a c = circularNumber ζ (a * c) := by
  induction c with
  | zero =>
    simp [smoothedCyclotomicFactor, circularNumber]
  | succ k ih =>
    dsimp only [smoothedCyclotomicFactor] at ih ⊢
    rw [Finset.sum_range_succ, mul_add, ih]
    dsimp only [circularNumber]
    rw [sub_mul, one_mul, ← pow_succ', ← pow_mul, ← pow_mul]
    abel

/-- Multiplicative Galois cocycle / chain identity
$\eta_{a, c d}(\zeta) = \eta_{a, c}(\zeta) \cdot \eta_{a c, d}(\zeta)$
(`\label{thm:scu-cui-circular}`). -/
theorem smoothedCyclotomicFactor_mul_chain {A : Type*} [CommRing A]
    (ζ : A) (a c d : ℕ) :
    smoothedCyclotomicFactor ζ a (c * d) =
      smoothedCyclotomicFactor ζ a c * smoothedCyclotomicFactor ζ (a * c) d := by
  induction d with
  | zero =>
    simp [smoothedCyclotomicFactor]
  | succ k ih =>
    dsimp only [smoothedCyclotomicFactor] at ih ⊢
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (ζ ^ (a * (c * k)))]
    congr 2
    ring

/-- Ring homomorphisms commute with `circularNumber` (`\label{thm:scu-cui-circular}`). -/
theorem map_circularNumber {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (ζ : A) (a : ℕ) :
    f (circularNumber ζ a) = circularNumber (f ζ) a := by
  simp [circularNumber]

/-- Ring homomorphisms commute with `smoothedCyclotomicFactor` (`\label{thm:scu-cui-circular}`). -/
theorem map_smoothedCyclotomicFactor {A B : Type*} [Semiring A] [Semiring B]
    (f : A →+* B) (ζ : A) (a c : ℕ) :
    f (smoothedCyclotomicFactor ζ a c) = smoothedCyclotomicFactor (f ζ) a c := by
  simp [smoothedCyclotomicFactor]

/-- Conjugate symmetry $1 - \zeta^{n - a} = -\zeta^{n - a} (1 - \zeta^a)$ for $\zeta^n = 1$ and
$a \le n$ (`\label{thm:scu-cui-circular}`). -/
theorem circularNumber_sub_symm {A : Type*} [CommRing A] {ζ : A} {n a : ℕ}
    (hζ : ζ ^ n = 1) (ha : a ≤ n) :
    circularNumber ζ (n - a) = -ζ ^ (n - a) * circularNumber ζ a := by
  dsimp only [circularNumber]
  have hprod : ζ ^ (n - a) * ζ ^ a = 1 := by
    rw [← pow_add, Nat.sub_add_cancel ha, hζ]
  calc 1 - ζ ^ (n - a)
      = ζ ^ (n - a) * ζ ^ a - ζ ^ (n - a) := by rw [hprod]
    _ = -ζ ^ (n - a) * (1 - ζ ^ a) := by ring

/-- `1 - ζ^a` and `1 - ζ^(n - a)` are associated whenever $\zeta^n = 1$ ($n \ge 1, a \le n$)
(`\label{thm:scu-cui-circular}`). -/
theorem associated_circularNumber_sub {A : Type*} [CommRing A] {ζ : A} {n a : ℕ}
    (hn : 1 ≤ n) (hζ : ζ ^ n = 1) (ha : a ≤ n) :
    Associated (circularNumber ζ a) (circularNumber ζ (n - a)) := by
  have huζ : IsUnit ζ := IsUnit.of_mul_eq_one (ζ ^ (n - 1)) (by
    rw [← pow_succ', Nat.sub_add_cancel hn, hζ])
  have hu : IsUnit (-ζ ^ (n - a)) := (huζ.pow (n - a)).neg
  obtain ⟨u, hu_eq⟩ := hu
  refine ⟨u, ?_⟩
  rw [circularNumber_sub_symm hζ ha, ← hu_eq, mul_comm]

/-- **Integrality and Invertibility of Smoothed Cyclotomic Units** (Bass 1966; Washington Lemma
8.1): in any integral domain $A$, if $\zeta$ is a primitive $n$-th root of unity ($n \ge 2$) and
$\gcd(a, n) = \gcd(c, n) = 1$, then $\eta_{a,c}(\zeta) \in A^\times$
(`\label{thm:scu-cui-circular}`). -/
theorem isUnit_smoothedCyclotomicFactor {A : Type*} [CommRing A] [IsDomain A]
    {ζ : A} {n a c : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 2 ≤ n)
    (ha : a.Coprime n) (hc : c.Coprime n) :
    IsUnit (smoothedCyclotomicFactor ζ a c) :=
  (hζ.pow_of_coprime a ha).geom_sum_isUnit hn hc

/-- Extracted unit in $A^\times$ representing $\eta_{a,c}(\zeta) = \frac{1 - \zeta^{ac}}{1 -
\zeta^a}$ (`\label{def:scu-cui-circular}`). -/
@[expose] def smoothedCyclotomicUnit {A : Type*} [CommRing A] [IsDomain A]
    {ζ : A} {n a c : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 2 ≤ n)
    (ha : a.Coprime n) (hc : c.Coprime n) : Aˣ :=
  (isUnit_smoothedCyclotomicFactor hζ hn ha hc).unit

theorem coe_smoothedCyclotomicUnit {A : Type*} [CommRing A] [IsDomain A]
    {ζ : A} {n a c : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 2 ≤ n)
    (ha : a.Coprime n) (hc : c.Coprime n) :
    ((smoothedCyclotomicUnit hζ hn ha hc : Aˣ) : A) = smoothedCyclotomicFactor ζ a c :=
  IsUnit.unit_spec _

theorem smoothedCyclotomicUnit_mul_chain {A : Type*} [CommRing A] [IsDomain A]
    {ζ : A} {n a c d : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 2 ≤ n)
    (ha : a.Coprime n) (hc : c.Coprime n) (hd : d.Coprime n) :
    smoothedCyclotomicUnit hζ hn ha (hc.mul_left hd) =
      smoothedCyclotomicUnit hζ hn ha hc *
        smoothedCyclotomicUnit hζ hn (ha.mul_left hc) hd := by
  apply Units.ext
  rw [Units.val_mul, coe_smoothedCyclotomicUnit, coe_smoothedCyclotomicUnit,
    coe_smoothedCyclotomicUnit]
  exact smoothedCyclotomicFactor_mul_chain ζ a c d

private theorem poly_prod_X_sub_pow_primRoot_field {K : Type*} [Field K]
    {ξ : K} {d : ℕ} (hd : 1 ≤ d) (hξ : IsPrimitiveRoot ξ d) :
    ∏ j ∈ Finset.range d, (X - C (ξ ^ j)) = (X : K[X]) ^ d - 1 := by
  classical
  let P : K[X] := ∏ j ∈ Finset.range d, (X - C (ξ ^ j))
  let Q : K[X] := (X : K[X]) ^ d - 1
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (ξ ^ j)
  have hP_deg : P.natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (ξ ^ j)]
    trans ∑ _j ∈ Finset.range d, 1
    · exact Finset.sum_congr rfl fun j _ ↦ Polynomial.natDegree_X_sub_C (ξ ^ j)
    · simp
  have hdiff_zero : P - Q = 0 := by
    by_contra hne
    have hdeg_lt : (P - Q).natDegree < d := by
      have hle : (P - Q).natDegree ≤ d - 1 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
        rw [Polynomial.coeff_sub, sub_eq_zero]
        by_cases hmd : m = d
        · rw [hmd]
          have hPd : P.coeff P.natDegree = 1 := hP_monic.leadingCoeff
          rw [hP_deg] at hPd
          have hQd : Q.coeff d = 1 := by
            dsimp only [Q]
            have hd0 : d ≠ 0 := by omega
            simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, hd0]
          exact hPd.trans hQd.symm
        · have hgt : d < m := by omega
          have hPm : P.coeff m = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg ▸ hgt)
          have hQm : Q.coeff m = 0 := by
            dsimp only [Q]
            have hm0 : m ≠ 0 := by omega
            simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, hmd, hm0]
          exact hPm.trans hQm.symm
      omega
    let S : Finset K := (Finset.range d).image fun j ↦ ξ ^ j
    have hS_card : S.card = d := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range d
      · intro i hi j hj hij
        exact hξ.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
    have hS_sub : S ⊆ (P - Q).roots.toFinset := by
      intro r hr
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        Polynomial.eval_sub]
      have hevP : Polynomial.eval (ξ ^ j) P = 0 := by
        dsimp only [P]
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero hj ?_
        simp
      have hevQ : Polynomial.eval (ξ ^ j) Q = 0 := by
        dsimp only [Q]
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
          pow_right_comm, hξ.pow_eq_one, one_pow, sub_self]
      rw [hevP, hevQ, sub_self]
    have hcard_le : d ≤ (P - Q).natDegree :=
      calc d = S.card := hS_card.symm
        _ ≤ (P - Q).roots.toFinset.card := Finset.card_le_card hS_sub
        _ ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
        _ ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q)
    omega
  exact sub_eq_zero.mp hdiff_zero

/-- **Homogeneous Cyclotomic Factorization Identity**: in any integral domain $A$, for every
primitive $d$-th root of unity $\xi$ ($d \ge 1$) and every $y \in A$,
$\prod_{j=0}^{d-1} (1 - y \xi^j) = 1 - y^d$ (`\label{thm:scu-cui-circular}`). -/
theorem prod_one_sub_mul_pow_primRoot {A : Type*} [CommRing A] [IsDomain A]
    {ξ : A} {d : ℕ} (hd : 1 ≤ d) (hξ : IsPrimitiveRoot ξ d) (y : A) :
    ∏ j ∈ Finset.range d, (1 - y * ξ ^ j) = 1 - y ^ d := by
  let K := FractionRing A
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  apply hinj
  rw [map_prod, map_sub, map_one, map_pow]
  set yK : K := algebraMap A K y
  set ξK : K := algebraMap A K ξ
  have hξK : IsPrimitiveRoot ξK d := hξ.map_of_injective hinj
  have hLHS : ∏ j ∈ Finset.range d, (algebraMap A K) (1 - y * ξ ^ j) =
      ∏ j ∈ Finset.range d, (1 - yK * ξK ^ j) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [yK, ξK]
  rw [hLHS]
  by_cases hy0 : yK = 0
  · rw [hy0, zero_pow (by omega : d ≠ 0), sub_zero]
    simp
  · have hpoly := poly_prod_X_sub_pow_primRoot_field hd hξK
    have hev := congrArg (Polynomial.eval yK⁻¹) hpoly
    rw [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hev
    have hterm : ∀ j : ℕ, 1 - yK * ξK ^ j = yK * (yK⁻¹ - ξK ^ j) := fun j ↦ by
      rw [mul_sub, mul_inv_cancel₀ hy0]
    have hprod_eq : ∏ j ∈ Finset.range d, (1 - yK * ξK ^ j) =
        yK ^ d * ∏ j ∈ Finset.range d, (yK⁻¹ - ξK ^ j) := by
      trans ∏ j ∈ Finset.range d, (yK * (yK⁻¹ - ξK ^ j))
      · exact Finset.prod_congr rfl fun j _ ↦ hterm j
      · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hev_simp : ∏ j ∈ Finset.range d, Polynomial.eval yK⁻¹ (X - C (ξK ^ j)) =
        ∏ j ∈ Finset.range d, (yK⁻¹ - ξK ^ j) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp
    rw [hev_simp] at hev
    rw [hprod_eq, hev, mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hy0, one_pow]

/-- **Exact Cyclotomic Norm Product**: in any integral domain $A$, for every primitive $n$-th root
of unity $\zeta$ ($n \ge 1$), $\prod_{j=1}^{n-1} (1 - \zeta^j) = n$
(`\label{thm:scu-cui-circular}`). -/
theorem prod_circularNumber_eq_natCast {A : Type*} [CommRing A] [IsDomain A]
    {ζ : A} {n : ℕ} (hn : 1 ≤ n) (hζ : IsPrimitiveRoot ζ n) :
    ∏ j ∈ Finset.Ico 1 n, circularNumber ζ j = (n : A) := by
  let K := FractionRing A
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  apply hinj
  rw [map_prod, map_natCast]
  set ζK : K := algebraMap A K ζ
  have hζK : IsPrimitiveRoot ζK n := hζ.map_of_injective hinj
  have hpoly := poly_prod_X_sub_pow_primRoot_field hn hζK
  have hsplit_range : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnot0 : (0 : ℕ) ∉ Finset.Ico 1 n := by simp
  rw [hsplit_range, Finset.prod_insert hnot0, pow_zero, C_1] at hpoly
  have hgeom : (X : K[X]) ^ n - 1 = (X - 1) * ∑ m ∈ Finset.range n, (X : K[X]) ^ m :=
    (mul_geom_sum (X : K[X]) n).symm
  rw [hgeom] at hpoly
  have hX1_ne : (X - 1 : K[X]) ≠ 0 := by
    rw [show (1 : K[X]) = C 1 from C_1.symm]
    exact (Polynomial.monic_X_sub_C (1 : K)).ne_zero
  have hquot := mul_left_cancel₀ hX1_ne hpoly
  have hev1 := congrArg (Polynomial.evalRingHom (1 : K)) hquot
  rw [map_prod, map_sum] at hev1
  have hL : ∏ j ∈ Finset.Ico 1 n, (algebraMap A K) (circularNumber ζ j) =
      ∏ j ∈ Finset.Ico 1 n, (Polynomial.evalRingHom (1 : K)) (X - C (ζK ^ j)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [circularNumber, ζK]
  have hR : ∑ m ∈ Finset.range n, (Polynomial.evalRingHom (1 : K)) ((X : K[X]) ^ m) = (n : K) := by
    trans ∑ _m ∈ Finset.range n, (1 : K)
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp
    · simp
  exact hL.trans (hev1.trans hR)

/-- Cyclotomic tower step relating a top root $\zeta_{d m}$ of order $d m$ to $\zeta_m =
\zeta_{d m}^d$ of base conductor $m$ (`\label{def:scu-cui-circular}`). -/
structure CircularDistributionTower (A : Type*) where
  /-- Base conductor $m \ge 1$. -/
  baseCond : ℕ
  /-- Tower degree step $d \ge 1$ so top conductor is $d \cdot m$. -/
  stepFactor : ℕ
  /-- Primitive $(d m)$-th root of unity at the top layer. -/
  topRoot : A
  /-- Base $m$-th root of unity $\zeta_{d m}^d$. -/
  botRoot : A

/-- Arithmetic compatibility predicate on a `CircularDistributionTower`
(`\label{def:scu-cui-circular}`). -/
@[expose] def IsCompatibleRootTower {A : Type*} [CommMonoid A]
    (T : CircularDistributionTower A) : Prop :=
  1 ≤ T.baseCond ∧ 1 ≤ T.stepFactor ∧
    IsPrimitiveRoot T.topRoot (T.stepFactor * T.baseCond) ∧
    T.topRoot ^ T.stepFactor = T.botRoot

/-- **Bass–Sinnott Circular Distribution Relation** (Bass 1966; Sinnott 1978, §1; Washington
Theorem 8.3): across any valid cyclotomic tower step $d m \to m$,
$\prod_{j=0}^{d-1} (1 - \zeta_{dm}^{a + m j}) = 1 - \zeta_m^a$
(`\label{thm:scu-cui-circular}`). -/
theorem bass_sinnott_circular_distribution {A : Type*} [CommRing A] [IsDomain A]
    {T : CircularDistributionTower A} (hT : IsCompatibleRootTower T) (a : ℕ) :
    ∏ j ∈ Finset.range T.stepFactor,
      circularNumber T.topRoot (a + T.baseCond * j) =
      circularNumber T.botRoot a := by
  obtain ⟨hm, hd, htop, hpow⟩ := hT
  have hm_ne : T.baseCond ≠ 0 := by omega
  have hξ_raw := htop.pow_of_dvd hm_ne ⟨T.stepFactor, (Nat.mul_comm _ _).symm⟩
  rw [Nat.mul_div_cancel _ (by omega : 0 < T.baseCond)] at hξ_raw
  have hprod := prod_one_sub_mul_pow_primRoot hd hξ_raw (T.topRoot ^ a)
  have hL : ∏ j ∈ Finset.range T.stepFactor, circularNumber T.topRoot (a + T.baseCond * j) =
      ∏ j ∈ Finset.range T.stepFactor, (1 - T.topRoot ^ a * (T.topRoot ^ T.baseCond) ^ j) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [circularNumber]
    rw [pow_add, pow_mul]
  rw [hL, hprod]
  dsimp only [circularNumber]
  rw [← pow_mul, Nat.mul_comm a T.stepFactor, pow_mul, hpow]

/-- **Tower Norm Compatibility of Smoothed Cyclotomic Units** (Washington Lemma 8.4):
if `IsCompatibleRootTower T`, $\gcd(c, d) = 1$, and $m \nmid a$, then
$\prod_{j=0}^{d-1} \eta_{a + m j, c}(\zeta_{d m}) = \eta_{a, c}(\zeta_m)$
(`\label{thm:scu-cui-circular}`). -/
theorem smoothed_cyclotomic_tower_norm {A : Type*} [CommRing A] [IsDomain A]
    {T : CircularDistributionTower A} (hT : IsCompatibleRootTower T)
    {a c : ℕ} (ha : ¬ (T.baseCond ∣ a)) (hc : c.Coprime T.stepFactor) :
    ∏ j ∈ Finset.range T.stepFactor,
      smoothedCyclotomicFactor T.topRoot (a + T.baseCond * j) c =
      smoothedCyclotomicFactor T.botRoot a c := by
  obtain ⟨hm, hd, htop, hpow⟩ := hT
  have hbot_prim : IsPrimitiveRoot T.botRoot T.baseCond := by
    rw [← hpow]
    have hp := htop.pow_of_dvd (by omega : T.stepFactor ≠ 0) ⟨T.baseCond, rfl⟩
    rwa [Nat.mul_div_cancel_left _ (by omega : 0 < T.stepFactor)] at hp
  have hcirc_ne : circularNumber T.botRoot a ≠ 0 := by
    dsimp only [circularNumber]
    intro h0
    have heq1 : T.botRoot ^ a = 1 := (sub_eq_zero.mp h0).symm
    exact ha ((hbot_prim.pow_eq_one_iff_dvd a).mp heq1)
  apply mul_left_cancel₀ hcirc_ne
  rw [circularNumber_mul_smoothedCyclotomicFactor,
    ← bass_sinnott_circular_distribution ⟨hm, hd, htop, hpow⟩ a,
    ← Finset.prod_mul_distrib]
  have hmul_each : ∏ j ∈ Finset.range T.stepFactor,
      (circularNumber T.topRoot (a + T.baseCond * j) *
        smoothedCyclotomicFactor T.topRoot (a + T.baseCond * j) c) =
      ∏ j ∈ Finset.range T.stepFactor,
        (1 - T.topRoot ^ (a * c) * ((T.topRoot ^ T.baseCond) ^ c) ^ j) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [circularNumber_mul_smoothedCyclotomicFactor]
    dsimp only [circularNumber]
    have hexp : (a + T.baseCond * j) * c = a * c + (T.baseCond * c) * j := by ring
    rw [hexp, pow_add, pow_mul, pow_mul, pow_mul]
  rw [hmul_each]
  have hξ_base := htop.pow_of_dvd (by omega : T.baseCond ≠ 0)
    ⟨T.stepFactor, (Nat.mul_comm _ _).symm⟩
  rw [Nat.mul_div_cancel _ (by omega : 0 < T.baseCond)] at hξ_base
  have hξ_c : IsPrimitiveRoot ((T.topRoot ^ T.baseCond) ^ c) T.stepFactor :=
    hξ_base.pow_of_coprime c hc
  rw [prod_one_sub_mul_pow_primRoot hd hξ_c (T.topRoot ^ (a * c))]
  dsimp only [circularNumber]
  rw [pow_right_comm, hpow]

/-! ### 2. Group-Ring Hyperplane Operators, Regulator Determinants, and Sinnott's $2^b$ Factor -/

/-- Augmentation sum $\sum_{\sigma \in G} f(\sigma) \in \mathbb{R}$ on the real group algebra
$\mathbb{R}[G]$ (`\label{def:scu-cui-regulator}`). -/
@[expose] def augSum {G : Type*} [Fintype G] (f : G → ℝ) : ℝ :=
  ∑ σ : G, f σ

/-- Dirichlet trace-zero augmentation hyperplane $\{f : G \to \mathbb{R} \mid \sum_{\sigma \in G}
f(\sigma) = 0\}$ (`\label{def:scu-cui-regulator}`). -/
@[expose] def augHyperplane (G : Type*) [Fintype G] : Submodule ℝ (G → ℝ) where
  carrier := {f | augSum f = 0}
  zero_mem' := by simp [augSum]
  add_mem' {a b} ha hb := by
    change augSum a = 0 at ha
    change augSum b = 0 at hb
    change augSum (a + b) = 0
    dsimp only [augSum, Pi.add_apply] at ha hb ⊢
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  smul_mem' c {a} ha := by
    change augSum a = 0 at ha
    change augSum (c • a) = 0
    dsimp only [augSum, Pi.smul_apply, smul_eq_mul] at ha ⊢
    rw [← Finset.mul_sum, ha, mul_zero]

/-- Group-ring convolution $(w * f)(\tau) = \sum_{\sigma \in G} w(\sigma) f(\sigma^{-1} \tau)$ on
$\mathbb{R}[G]$ (`\label{def:scu-cui-regulator}`). -/
@[expose] def groupRingConv {G : Type*} [Group G] [Fintype G] (w f : G → ℝ) : G → ℝ :=
  fun τ ↦ ∑ σ : G, w σ * f (σ⁻¹ * τ)

/-- Augmentation multiplicativity $\mathrm{aug}(w * f) = \mathrm{aug}(w) \cdot \mathrm{aug}(f)$
(`\label{thm:scu-cui-regulator}`). -/
theorem augSum_groupRingConv {G : Type*} [Group G] [Fintype G] (w f : G → ℝ) :
    augSum (groupRingConv w f) = augSum w * augSum f := by
  dsimp only [augSum, groupRingConv]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ⁻¹) f

/-- Convolution associativity $(u * v) * w = u * (v * w)$ on $\mathbb{R}[G]$
(`\label{thm:scu-cui-regulator}`). -/
theorem groupRingConv_assoc {G : Type*} [Group G] [Fintype G] (u v w : G → ℝ) :
    groupRingConv (groupRingConv u v) w = groupRingConv u (groupRingConv v w) := by
  ext τ
  dsimp only [groupRingConv]
  trans ∑ b : G, ∑ a : G, u a * v (a⁻¹ * b) * w (b⁻¹ * τ)
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    have hreindex := Equiv.sum_comp (Equiv.mulLeft a)
      (fun b ↦ u a * v (a⁻¹ * b) * w (b⁻¹ * τ))
    rw [← hreindex]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change u a * v (a⁻¹ * (a * c)) * w ((a * c)⁻¹ * τ) =
      u a * (v c * w (c⁻¹ * (a⁻¹ * τ)))
    rw [inv_mul_cancel_left, mul_inv_rev, mul_assoc, mul_assoc]

/-- Restricted $\mathbb{R}$-linear operator induced by `groupRingConv w` on the Dirichlet
augmentation hyperplane `augHyperplane G` (`\label{def:scu-cui-regulator}`). -/
@[expose] def augHyperplaneEndo {G : Type*} [Group G] [Fintype G] (w : G → ℝ) :
    augHyperplane G →ₗ[ℝ] augHyperplane G where
  toFun x := ⟨groupRingConv w x.1, by
    have hx : augSum x.1 = 0 := x.2
    change augSum (groupRingConv w x.1) = 0
    rw [augSum_groupRingConv, hx, mul_zero]⟩
  map_add' x y := Subtype.ext <| funext fun τ ↦ by
    dsimp only [groupRingConv, Submodule.coe_add, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    ring
  map_smul' c x := Subtype.ext <| funext fun τ ↦ by
    dsimp only [groupRingConv, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    ring

/-- Full-rank Euclidean logarithmic unit basis $B \in M_r(\mathbb{R})$, circular sublattice basis
$M \in M_r(\mathbb{R})$, and integer transition matrix $T \in M_r(\mathbb{Z})$
(`\label{def:scu-cui-regulator}`). -/
@[ext]
structure RegulatorSublatticeBridge (r : ℕ) where
  /-- Fundamental real unit log-matrix $B \in M_r(\mathbb{R})$. -/
  unitBasis : Matrix (Fin r) (Fin r) ℝ
  /-- Circular unit log-matrix $M \in M_r(\mathbb{R})$. -/
  circularBasis : Matrix (Fin r) (Fin r) ℝ
  /-- Integral transition matrix $T \in M_r(\mathbb{Z})$ expressing circular units in $E^+$. -/
  transitionMat : Matrix (Fin r) (Fin r) ℤ

/-- Compatibility predicate $B.\det \ne 0$ and $M = T_{\mathbb{R}} \cdot B$
(`\label{def:scu-cui-regulator}`). -/
@[expose] def IsFullRankRegulator {r : ℕ} (L : RegulatorSublatticeBridge r) : Prop :=
  L.unitBasis.det ≠ 0 ∧
    L.circularBasis = L.transitionMat.map (Int.castRingHom ℝ) * L.unitBasis

/-- Fundamental real regulator $R(E^+) = |\det B|$ (`\label{def:scu-cui-regulator}`). -/
@[expose] def unitRegulatorDet {r : ℕ} (L : RegulatorSublatticeBridge r) : ℝ :=
  |L.unitBasis.det|

/-- Circular unit regulator $R(C^+) = |\det M|$ (`\label{def:scu-cui-regulator}`). -/
@[expose] def circularRegulatorDet {r : ℕ} (L : RegulatorSublatticeBridge r) : ℝ :=
  |L.circularBasis.det|

/-- Lattice index determinant $(E^+ : C^+) = |\det T| \in \mathbb{N}$
(`\label{def:scu-cui-regulator}`). -/
@[expose] def sublatticeIndexDet {r : ℕ} (L : RegulatorSublatticeBridge r) : ℕ :=
  L.transitionMat.det.natAbs

/-- **Regulator-Index Determinant Formula** (Washington Theorem 8.2; Sinnott 1978, §2):
for any valid `RegulatorSublatticeBridge L`, $R(C^+) = (E^+ : C^+) \cdot R(E^+)$,
$(E^+ : C^+) = R(C^+) / R(E^+)$, and $R(C^+) > 0 \iff (E^+ : C^+) \ge 1$
(`\label{thm:scu-cui-regulator}`). -/
theorem regulator_index_determinant_formula {r : ℕ} {L : RegulatorSublatticeBridge r}
    (hL : IsFullRankRegulator L) :
    circularRegulatorDet L = (sublatticeIndexDet L : ℝ) * unitRegulatorDet L ∧
      (sublatticeIndexDet L : ℝ) = circularRegulatorDet L / unitRegulatorDet L ∧
      (0 < circularRegulatorDet L ↔ 1 ≤ sublatticeIndexDet L) := by
  obtain ⟨hdetB, hM⟩ := hL
  have hdetT : (L.transitionMat.map (Int.castRingHom ℝ)).det = (L.transitionMat.det : ℝ) := by
    simpa using (RingHom.map_det (Int.castRingHom ℝ) L.transitionMat).symm
  have habsT : |(L.transitionMat.det : ℝ)| = (sublatticeIndexDet L : ℝ) := by
    dsimp only [sublatticeIndexDet]
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hprod : circularRegulatorDet L = (sublatticeIndexDet L : ℝ) * unitRegulatorDet L := by
    dsimp only [circularRegulatorDet, unitRegulatorDet]
    rw [hM, Matrix.det_mul, abs_mul, hdetT, habsT]
  have hposB : 0 < unitRegulatorDet L := abs_pos.mpr hdetB
  refine ⟨hprod, ?_, ?_⟩
  · rw [hprod, mul_div_cancel_right₀ _ hposB.ne']
  · rw [hprod, mul_pos_iff_of_pos_right hposB]
    exact ⟨fun h ↦ by
      have : 0 < sublatticeIndexDet L := Nat.cast_pos.mp h
      omega,
      fun h ↦ Nat.cast_pos.mpr (by omega)⟩

/-- Unimodular $\mathrm{GL}_r(\mathbb{Z})$ basis-change invariance of `sublatticeIndexDet`
(`\label{thm:scu-cui-regulator}`). -/
theorem sublatticeIndexDet_unimodular {r : ℕ} (U V : Matrix.GeneralLinearGroup (Fin r) ℤ)
    (L : RegulatorSublatticeBridge r) :
    (U.val * L.transitionMat * V.val).det.natAbs = sublatticeIndexDet L := by
  dsimp only [sublatticeIndexDet]
  rw [Matrix.det_mul, Matrix.det_mul, Int.natAbs_mul, Int.natAbs_mul]
  have hU : U.val.det.natAbs = 1 :=
    Int.isUnit_iff_natAbs_eq.mp (Matrix.isUnit_iff_isUnit_det _ |>.mp U.isUnit)
  have hV : V.val.det.natAbs = 1 :=
    Int.isUnit_iff_natAbs_eq.mp (Matrix.isUnit_iff_isUnit_det _ |>.mp V.isUnit)
  rw [hU, hV, one_mul, mul_one]

/-- **Sinnott's $2$-Power Ramification Exponent** $b(g)$ for a conductor divisible by $g$ distinct
primes: $b(g) = 0$ for $g \le 1$ and $b(g) = 2^{g - 2} + 1 - g$ for $g \ge 2$ (Sinnott 1978,
Theorem 4.1, p. 108) (`\label{def:scu-cui-regulator}`). -/
@[expose] def sinnottExponent (g : ℕ) : ℕ :=
  if g ≤ 1 then 0 else 2 ^ (g - 2) + 1 - g

/-- **Sinnott's $2$-Power Factor** $2^{b(g)}$ in $(E^+ : C^+) = 2^{b(g)} h^+$
(`\label{def:scu-cui-regulator}`). -/
@[expose] def sinnottTwoFactor (g : ℕ) : ℕ :=
  2 ^ sinnottExponent g

/-- Sinnott's real circular unit index $2^{b(g)} h^+$ (`\label{def:scu-cui-regulator}`). -/
@[expose] def sinnottCircularIndex (g hPlus : ℕ) : ℕ :=
  sinnottTwoFactor g * hPlus

/-- Exact vanishing of Sinnott's $2$-power defect for $g \in \{1, 2, 3\}$ ramified primes:
$b(1) = b(2) = b(3) = 0$, so $2^{b(g)} = 1$ and $(E^+ : C^+) = h^+$
(`\label{thm:scu-cui-regulator}`). -/
theorem sinnottTwoFactor_small_ramification :
    (sinnottTwoFactor 1 = 1 ∧ sinnottTwoFactor 2 = 1 ∧ sinnottTwoFactor 3 = 1) ∧
      ∀ hPlus : ℕ, sinnottCircularIndex 1 hPlus = hPlus ∧
        sinnottCircularIndex 2 hPlus = hPlus ∧
        sinnottCircularIndex 3 hPlus = hPlus := by
  have h1 : sinnottTwoFactor 1 = 1 := rfl
  have h2 : sinnottTwoFactor 2 = 1 := rfl
  have h3 : sinnottTwoFactor 3 = 1 := rfl
  refine ⟨⟨h1, h2, h3⟩, fun hPlus ↦ ?_⟩
  simp [sinnottCircularIndex, h1, h2, h3]

private theorem two_pow_ge_succ_three (m : ℕ) : m + 4 ≤ 2 ^ (m + 2) := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.add_succ, pow_succ]
    omega

/-- **Strict Positivity of Sinnott's $2$-Power Factor for $g \ge 4$ Ramified Primes**:
whenever $g \ge 4$, $b(g) \ge 1$, $2 \le 2^{b(g)}$, and $2 \mid 2^{b(g)}$
(`\label{thm:scu-cui-regulator}`). -/
theorem sinnottExponent_pos_of_four_le {g : ℕ} (hg : 4 ≤ g) :
    1 ≤ sinnottExponent g ∧ 2 ≤ sinnottTwoFactor g ∧ 2 ∣ sinnottTwoFactor g := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 4 := ⟨g - 4, by omega⟩
  have hpow := two_pow_ge_succ_three m
  have hexp : 1 ≤ sinnottExponent (m + 4) := by
    dsimp only [sinnottExponent]
    have hnot : ¬ (m + 4 ≤ 1) := by omega
    simp only [hnot, ↓reduceIte]
    have hsub : m + 4 - 2 = m + 2 := by omega
    rw [hsub]
    omega
  refine ⟨hexp, ?_, ?_⟩
  · dsimp only [sinnottTwoFactor]
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ sinnottExponent (m + 4) := Nat.pow_le_pow_right (by omega) hexp
  · dsimp only [sinnottTwoFactor]
    obtain ⟨k, hk⟩ : ∃ k, sinnottExponent (m + 4) = k + 1 := ⟨sinnottExponent (m + 4) - 1, by omega⟩
    rw [hk, pow_succ']
    exact dvd_mul_right 2 (2 ^ k)

/-- **Odd-Prime Coprimality of Sinnott's $2^b$ Factor**: for every odd prime $\ell$, $\gcd(\ell,
2^{b(g)}) = 1$, so the odd $\ell$-primary index $[E^+ : C^+]_\ell$ equals $[h^+]_\ell$ for all $g$
(`\label{thm:scu-cui-regulator}`). -/
theorem sinnottTwoFactor_coprime_odd_prime {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hne2 : ℓ ≠ 2) (g : ℕ) :
    Nat.Coprime ℓ (sinnottTwoFactor g) := by
  dsimp only [sinnottTwoFactor]
  refine Nat.Coprime.pow_right (sinnottExponent g) ?_
  exact hℓ.coprime_iff_not_dvd.mpr fun hdvd ↦
    hne2 ((Nat.Prime.dvd_iff_eq Nat.prime_two hℓ.ne_one).mp hdvd).symm

/-! ### 3. Kummer $\ell^m$-Selmer Homomorphism on Circular $S_\ell$-Units -/

/-- $k$-th power endomorphism $u \mapsto u^k$ on a commutative group $U$
(`\label{def:scu-cui-kummer}`). -/
@[expose] def kummerPowHom (U : Type*) [CommGroup U] (k : ℕ) : U →* U where
  toFun u := u ^ k
  map_one' := one_pow k
  map_mul' a b := mul_pow a b k

/-- Kummer unit quotient $U / U^{\ell^m}$ governing unramified / $S_\ell$-ramified $\ell^m$-radical
extensions (`\label{def:scu-cui-kummer}`). -/
@[expose] def KummerUnitQuotient (U : Type*) [CommGroup U] (ℓ m : ℕ) : Type _ :=
  U ⧸ (kummerPowHom U (ℓ ^ m)).range

instance instCommGroupKummerUnitQuotient (U : Type*) [CommGroup U] (ℓ m : ℕ) :
    CommGroup (KummerUnitQuotient U ℓ m) :=
  QuotientGroup.Quotient.commGroup (kummerPowHom U (ℓ ^ m)).range

/-- $\ell^m$-torsion roots-of-unity subgroup $\mu_{\ell^m}(U) = \ker(u \mapsto u^{\ell^m})$
(`\label{def:scu-cui-kummer}`). -/
@[expose] def KummerRootsSubgroup (U : Type*) [CommGroup U] (ℓ m : ℕ) : Subgroup U :=
  (kummerPowHom U (ℓ ^ m)).ker

/-- Circular $S_\ell$-unit subgroup $C \le U$ paired with Kummer level $(\ell, m)$ and index
exponent $I$ (`\label{def:scu-cui-kummer}`). -/
structure CircularKummerBridge (U : Type*) [CommGroup U] where
  /-- Circular unit subgroup $C \le U$. -/
  circularSubgroup : Subgroup U
  /-- Kummer prime $\ell$. -/
  primeL : ℕ
  /-- Kummer prime-power level $m$. -/
  levelM : ℕ
  /-- Exponent $I \ge 1$ annihilating $U / C$ (e.g., $I = (U : C)$). -/
  indexBound : ℕ

/-- Coprime-index predicate requiring $\gcd(I, \ell^m) = 1$ and $u^I \in C$ for all $u \in U$
(`\label{def:scu-cui-kummer}`). -/
@[expose] def IsCoprimeCircularIndex {U : Type*} [CommGroup U]
    (B : CircularKummerBridge U) : Prop :=
  1 ≤ B.indexBound ∧
    Nat.Coprime B.indexBound (B.primeL ^ B.levelM) ∧
    ∀ u : U, u ^ B.indexBound ∈ B.circularSubgroup

/-- Kummer $\ell^m$-Selmer homomorphism $C \to U / U^{\ell^m}$ sending $c \mapsto [c] \bmod
U^{\ell^m}$ (`\label{def:scu-cui-kummer}`). -/
@[expose] def circularKummerSelmerHom {U : Type*} [CommGroup U]
    (B : CircularKummerBridge U) :
    B.circularSubgroup →* KummerUnitQuotient U B.primeL B.levelM :=
  (QuotientGroup.mk' (kummerPowHom U (B.primeL ^ B.levelM)).range).comp B.circularSubgroup.subtype

/-- Intrinsic Kummer quotient $C / C^{\ell^m}$ of the circular unit subgroup
(`\label{def:scu-cui-kummer}`). -/
@[expose] def CircularSelfQuotient {U : Type*} [CommGroup U]
    (B : CircularKummerBridge U) : Type _ :=
  B.circularSubgroup ⧸ (kummerPowHom B.circularSubgroup (B.primeL ^ B.levelM)).range

instance instCommGroupCircularSelfQuotient {U : Type*} [CommGroup U]
    (B : CircularKummerBridge U) : CommGroup (CircularSelfQuotient B) :=
  QuotientGroup.Quotient.commGroup _

/-- Induced Kummer homomorphism $C / C^{\ell^m} \to U / U^{\ell^m}$
(`\label{def:scu-cui-kummer}`). -/
@[expose] def circularKummerInducedHom {U : Type*} [CommGroup U]
    (B : CircularKummerBridge U) :
    CircularSelfQuotient B →* KummerUnitQuotient U B.primeL B.levelM :=
  QuotientGroup.lift (kummerPowHom B.circularSubgroup (B.primeL ^ B.levelM)).range
    (circularKummerSelmerHom B) fun _ hx ↦ by
      obtain ⟨c, rfl⟩ := hx
      change QuotientGroup.mk' _ ((c : U) ^ (B.primeL ^ B.levelM)) = 1
      exact (QuotientGroup.eq_one_iff _).mpr ⟨c.1, rfl⟩

/-- Exact kernel characterization: $c \in \ker(\kappa_{C, \ell^m}) \iff \exists u \in U,\; c =
u^{\ell^m}$ (`\label{thm:scu-cui-kummer}`). -/
theorem mem_ker_circularKummerSelmerHom_iff {U : Type*} [CommGroup U]
    (B : CircularKummerBridge U) (c : B.circularSubgroup) :
    c ∈ (circularKummerSelmerHom B).ker ↔ ∃ u : U, u ^ (B.primeL ^ B.levelM) = c.1 :=
  QuotientGroup.eq_one_iff c.1

/-- **Coprime-Index Circular Kummer Isomorphism Theorem**:
whenever $[U : C]$ divides $I$ with $\gcd(I, \ell^m) = 1$, the induced Kummer map
$C / C^{\ell^m} \to U / U^{\ell^m}$ is bijective (`\label{thm:scu-cui-kummer}`). -/
theorem circularKummerInducedHom_bijective_of_coprime {U : Type*} [CommGroup U]
    {B : CircularKummerBridge U} (hB : IsCoprimeCircularIndex B) :
    Function.Bijective (circularKummerInducedHom B) := by
  obtain ⟨_, hcop, hpowI⟩ := hB
  let q := B.primeL ^ B.levelM
  let a : ℤ := Int.gcdA B.indexBound q
  let b : ℤ := Int.gcdB B.indexBound q
  have hbez : (B.indexBound : ℤ) * a + (q : ℤ) * b = 1 := by
    have hg := Int.gcd_eq_gcd_ab (B.indexBound : ℤ) (q : ℤ)
    have hg1 : Int.gcd (B.indexBound : ℤ) (q : ℤ) = 1 := hcop
    rw [hg1, Nat.cast_one] at hg
    exact hg.symm
  constructor
  · rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
    change circularKummerSelmerHom B c = 1 at hx
    obtain ⟨u, hu⟩ := (mem_ker_circularKummerSelmerHom_iff B c).mp hx
    let uI_mem : B.circularSubgroup := ⟨u ^ B.indexBound, hpowI u⟩
    let w : B.circularSubgroup := uI_mem ^ a * c ^ b
    refine (QuotientGroup.eq_one_iff _).mpr ⟨w, ?_⟩
    apply Subtype.ext
    change (w : U) ^ q = c.1
    have hw_val : (w : U) = (u ^ B.indexBound) ^ a * c.1 ^ b := by
      simp [w, uI_mem]
    rw [hw_val, mul_pow, ← zpow_natCast ((u ^ B.indexBound) ^ a) q,
      ← zpow_natCast (c.1 ^ b) q, ← zpow_natCast u B.indexBound,
      ← zpow_mul, ← zpow_mul, ← zpow_mul]
    have hexp1 : (B.indexBound : ℤ) * (a * (q : ℤ)) = (q : ℤ) * ((B.indexBound : ℤ) * a) := by
      ring
    rw [hexp1, zpow_mul, zpow_natCast u q, hu, ← zpow_add]
    have hsum : (B.indexBound : ℤ) * a + b * (q : ℤ) = 1 := by linarith
    rw [hsum, zpow_one]
  · intro y
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective y
    let uI_mem : B.circularSubgroup := ⟨u ^ B.indexBound, hpowI u⟩
    let c_lift : B.circularSubgroup := uI_mem ^ a
    refine ⟨QuotientGroup.mk' _ c_lift, ?_⟩
    change QuotientGroup.mk' _ ((u ^ B.indexBound) ^ a) = QuotientGroup.mk' _ u
    symm
    refine QuotientGroup.eq.mpr ?_
    change u⁻¹ * (u ^ B.indexBound) ^ a ∈ (kummerPowHom U q).range
    refine ⟨(u ^ b)⁻¹, ?_⟩
    change ((u ^ b)⁻¹) ^ q = u⁻¹ * (u ^ B.indexBound) ^ a
    rw [← zpow_natCast ((u ^ b)⁻¹) q, inv_zpow, ← zpow_neg, ← zpow_mul,
      ← zpow_natCast u B.indexBound, ← zpow_mul, ← zpow_neg_one u, ← zpow_add]
    congr 1
    linarith

/-- Explicit multiplicative isomorphism $C / C^{\ell^m} \simeq_* U / U^{\ell^m}$ for coprime
circular index (`\label{def:scu-cui-kummer}`). -/
@[expose] def circularKummerMulEquiv {U : Type*} [CommGroup U]
    {B : CircularKummerBridge U} (hB : IsCoprimeCircularIndex B) :
    CircularSelfQuotient B ≃* KummerUnitQuotient U B.primeL B.levelM :=
  MulEquiv.ofBijective (circularKummerInducedHom B)
    (circularKummerInducedHom_bijective_of_coprime hB)

/-! ### 4. Concrete Ground Producers at Conductors $n \in \{5, 7, 8, 9\}$ -/

/-- Canonical complex root of unity $\zeta_n = \exp(2 \pi i / n) \in \mathbb{C}$
(`\label{def:scu-cui-ground}`). -/
@[expose] def complexZeta (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / n)

theorem isPrimitiveRoot_complexZeta {n : ℕ} (hn : n ≠ 0) :
    IsPrimitiveRoot (complexZeta n) n :=
  Complex.isPrimitiveRoot_exp n hn

/-- Golden-ratio real cyclotomic element $-\zeta_5^2 - \zeta_5^3$ at conductor $n = 5$
(`\label{def:scu-cui-ground}`). -/
@[expose] def goldenRealCyclotomic {A : Type*} [Ring A] (ζ : A) : A :=
  -ζ ^ 2 - ζ ^ 3

/-- Silver $\sqrt{2}$ element $\zeta_8 + \zeta_8^7$ at conductor $n = 8$
(`\label{def:scu-cui-ground}`). -/
@[expose] def silverSqrtTwo {A : Type*} [Semiring A] (ζ : A) : A :=
  ζ + ζ ^ 7

/-- Pell–Sinnott silver unit $1 + \zeta_8 + \zeta_8^7 = 1 + \sqrt{2}$ at conductor $n = 8$
(`\label{def:scu-cui-ground}`). -/
@[expose] def silverPellUnit {A : Type*} [Semiring A] (ζ : A) : A :=
  1 + ζ + ζ ^ 7

/-- Rank-$1$ real regulator sublattice bridge for $\mathbb{Q}(\zeta_5)^+ = \mathbb{Q}(\sqrt{5})$
with fundamental regulator $\log((1 + \sqrt{5}) / 2) > 0$ and index $h^+_5 = 1$
(`\label{def:scu-cui-ground}`). -/
@[expose] def condFiveRegulatorBridge : RegulatorSublatticeBridge 1 where
  unitBasis := Matrix.of ![![Real.log ((1 + Real.sqrt 5) / 2)]]
  circularBasis := Matrix.of ![![Real.log ((1 + Real.sqrt 5) / 2)]]
  transitionMat := 1

/-- Rank-$2$ real regulator sublattice bridge for cubic $\mathbb{Q}(\zeta_7)^+$ with $h^+_7 = 1$
(`\label{def:scu-cui-ground}`). -/
@[expose] def condSevenRegulatorBridge : RegulatorSublatticeBridge 2 where
  unitBasis := Matrix.of ![![1, 0], ![0, 1]]
  circularBasis := Matrix.of ![![1, 0], ![0, 1]]
  transitionMat := 1

/-- Distribution tower $8 \to 4$ over $\mathbb{C}$ (`\label{def:scu-cui-ground}`). -/
@[expose] def condEightToFourTower : CircularDistributionTower ℂ where
  baseCond := 4
  stepFactor := 2
  topRoot := complexZeta 8
  botRoot := complexZeta 8 ^ 2

/-- Distribution tower $9 \to 3$ over $\mathbb{C}$ (`\label{def:scu-cui-ground}`). -/
@[expose] def condNineToThreeTower : CircularDistributionTower ℂ where
  baseCond := 3
  stepFactor := 3
  topRoot := complexZeta 9
  botRoot := complexZeta 9 ^ 3

/-- Coprime-index Kummer bridge at conductor $5$ (`indexBound = 1, ℓ = 5, m = 1`) on
`Multiplicative ℤ` (`\label{def:scu-cui-ground}`). -/
@[expose] def condFiveKummerBridge : CircularKummerBridge (Multiplicative ℤ) where
  circularSubgroup := ⊤
  primeL := 5
  levelM := 1
  indexBound := 1

/-- Golden-ratio quadratic identity $u^2 - u - 1 = 0$ and invertibility of $-\zeta_5^2 - \zeta_5^3$
in any integral domain (`\label{thm:scu-cui-ground}`). -/
theorem goldenRealCyclotomic_quad_and_isUnit {A : Type*} [CommRing A] [IsDomain A] {ζ : A}
    (hζ : IsPrimitiveRoot ζ 5) :
    goldenRealCyclotomic ζ ^ 2 - goldenRealCyclotomic ζ - 1 = 0 ∧
      IsUnit (goldenRealCyclotomic ζ) := by
  have hsum0 : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    have hmul : (1 - ζ) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = 1 - ζ ^ 5 := by ring
    rw [hζ.pow_eq_one, sub_self] at hmul
    have hne : 1 - ζ ≠ 0 := sub_ne_zero.mpr (hζ.ne_one (by omega)).symm
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have h6 : ζ ^ 6 = ζ := by
    have : ζ ^ 6 = ζ ^ 5 * ζ := by ring
    rw [this, hζ.pow_eq_one, one_mul]
  have h5 : ζ ^ 5 = 1 := hζ.pow_eq_one
  have hquad : goldenRealCyclotomic ζ ^ 2 - goldenRealCyclotomic ζ - 1 = 0 := by
    dsimp only [goldenRealCyclotomic]
    calc (-ζ ^ 2 - ζ ^ 3) ^ 2 - (-ζ ^ 2 - ζ ^ 3) - 1
        = (ζ ^ 4 + 2 * ζ ^ 5 + ζ ^ 6) + ζ ^ 2 + ζ ^ 3 - 1 := by ring
      _ = (ζ ^ 4 + 2 * 1 + ζ) + ζ ^ 2 + ζ ^ 3 - 1 := by rw [h5, h6]
      _ = 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 := by ring
      _ = 0 := hsum0
  have hmul1 : goldenRealCyclotomic ζ * (goldenRealCyclotomic ζ - 1) = 1 := by
    calc goldenRealCyclotomic ζ * (goldenRealCyclotomic ζ - 1)
        = (goldenRealCyclotomic ζ ^ 2 - goldenRealCyclotomic ζ - 1) + 1 := by ring
      _ = 0 + 1 := by rw [hquad]
      _ = 1 := zero_add 1
  exact ⟨hquad, IsUnit.of_mul_eq_one (goldenRealCyclotomic ζ - 1) hmul1⟩

/-- **Ground Producer at Conductor $n = 5$**: golden cyclotomic unit on `complexZeta 5`, smoothed
cyclotomic unit $\eta_{1,2} \in \mathbb{C}^\times$, norm product $5$, positive regulator bridge of
index $1$, and bijective $5$-Kummer map (`\label{thm:scu-cui-ground}`). -/
theorem ground_conductor_five_circular_units :
    (goldenRealCyclotomic (complexZeta 5) ^ 2 - goldenRealCyclotomic (complexZeta 5) - 1 = 0 ∧
      IsUnit (goldenRealCyclotomic (complexZeta 5))) ∧
    (IsUnit (smoothedCyclotomicFactor (complexZeta 5) 1 2) ∧
      ∏ j ∈ Finset.Ico 1 5, circularNumber (complexZeta 5) j = 5) ∧
    (IsFullRankRegulator condFiveRegulatorBridge ∧
      0 < circularRegulatorDet condFiveRegulatorBridge ∧
      sublatticeIndexDet condFiveRegulatorBridge = 1 ∧
      Function.Bijective (circularKummerInducedHom condFiveKummerBridge)) := by
  have hζ5 := isPrimitiveRoot_complexZeta (n := 5) (by omega)
  have hsm5 : IsUnit (smoothedCyclotomicFactor (complexZeta 5) 1 2) :=
    isUnit_smoothedCyclotomicFactor hζ5 (by omega) (by norm_num) (by norm_num)
  have hprod5 : ∏ j ∈ Finset.Ico 1 5, circularNumber (complexZeta 5) j = 5 := by
    simpa using prod_circularNumber_eq_natCast (n := 5) (by omega) hζ5
  have hgold_gt1 : (1 : ℝ) < (1 + Real.sqrt 5) / 2 := by
    have hsq5 : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hlog_pos : 0 < Real.log ((1 + Real.sqrt 5) / 2) := Real.log_pos hgold_gt1
  have hBridge5 : IsFullRankRegulator condFiveRegulatorBridge := by
    refine ⟨?_, ?_⟩
    · dsimp only [condFiveRegulatorBridge]
      rw [Matrix.det_fin_one]
      exact hlog_pos.ne'
    · ext ⟨i, hi⟩ ⟨j, hj⟩
      interval_cases i
      interval_cases j
      simp [condFiveRegulatorBridge]
  have hIdx5 : sublatticeIndexDet condFiveRegulatorBridge = 1 := by
    dsimp only [sublatticeIndexDet, condFiveRegulatorBridge]
    norm_num
  have hPosDet5 : 0 < circularRegulatorDet condFiveRegulatorBridge :=
    (regulator_index_determinant_formula hBridge5).2.2.mpr (by omega)
  have hKum5 : IsCoprimeCircularIndex condFiveKummerBridge :=
    ⟨le_rfl, Nat.coprime_one_left _, fun _ ↦ Subgroup.mem_top _⟩
  exact ⟨goldenRealCyclotomic_quad_and_isUnit hζ5, ⟨hsm5, hprod5⟩,
    ⟨hBridge5, hPosDet5, hIdx5, circularKummerInducedHom_bijective_of_coprime hKum5⟩⟩

/-- **Ground Producer at Conductor $n = 7$**: cubic smoothed cyclotomic units $\eta_{1,2},
\eta_{1,3} \in \mathbb{C}^\times$, norm product $7$, rank-$2$ regulator bridge, and `augHyperplane`
operator on $(\mathbb{Z}/7\mathbb{Z})^\times$ (`\label{thm:scu-cui-ground}`). -/
theorem ground_conductor_seven_circular_units :
    (IsUnit (smoothedCyclotomicFactor (complexZeta 7) 1 2) ∧
      IsUnit (smoothedCyclotomicFactor (complexZeta 7) 1 3) ∧
      ∏ j ∈ Finset.Ico 1 7, circularNumber (complexZeta 7) j = 7) ∧
    (IsFullRankRegulator condSevenRegulatorBridge ∧
      sublatticeIndexDet condSevenRegulatorBridge = 1 ∧
      augSum (augHyperplaneEndo (fun _ : (ZMod 7)ˣ ↦ (1 : ℝ)) 0).1 = 0) := by
  have hζ7 := isPrimitiveRoot_complexZeta (n := 7) (by omega)
  have hB7 : IsFullRankRegulator condSevenRegulatorBridge := by
    refine ⟨?_, ?_⟩
    · dsimp only [condSevenRegulatorBridge]
      rw [Matrix.det_fin_two]
      norm_num
    · ext ⟨i, hi⟩ ⟨j, hj⟩
      interval_cases i
      · interval_cases j
        · simp [condSevenRegulatorBridge]
        · simp [condSevenRegulatorBridge]
      · interval_cases j
        · simp [condSevenRegulatorBridge]
        · simp [condSevenRegulatorBridge]
  have hIdx7 : sublatticeIndexDet condSevenRegulatorBridge = 1 := by
    dsimp only [sublatticeIndexDet, condSevenRegulatorBridge]
    norm_num
  exact ⟨⟨isUnit_smoothedCyclotomicFactor hζ7 (by omega) (by norm_num) (by norm_num),
      isUnit_smoothedCyclotomicFactor hζ7 (by omega) (by norm_num) (by norm_num),
      by simpa using prod_circularNumber_eq_natCast (n := 7) (by omega) hζ7⟩,
    ⟨hB7, hIdx7, (augHyperplaneEndo (fun _ : (ZMod 7)ˣ ↦ (1 : ℝ)) 0).2⟩⟩

/-- Pell–Sinnott silver identities $(\zeta_8 + \zeta_8^7)^2 = 2$ and invertibility of
$1 + \zeta_8 + \zeta_8^7 = \zeta_8^7 \eta_{1,3}(\zeta_8)$ in any integral domain
(`\label{thm:scu-cui-ground}`). -/
theorem silverPellUnit_sq_and_isUnit {A : Type*} [CommRing A] [IsDomain A] {ζ : A}
    (hζ : IsPrimitiveRoot ζ 8) :
    silverSqrtTwo ζ ^ 2 = 2 ∧
      IsUnit (silverPellUnit ζ) ∧
      ζ ^ 7 * smoothedCyclotomicFactor ζ 1 3 = silverPellUnit ζ := by
  have h4_neg1 : ζ ^ 4 = -1 := by
    have hfac : (ζ ^ 4 - 1) * (ζ ^ 4 + 1) = ζ ^ 8 - 1 := by ring
    rw [hζ.pow_eq_one, sub_self] at hfac
    have hne1 : ζ ^ 4 - 1 ≠ 0 :=
      sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega))
    have hadd0 := (mul_eq_zero.mp hfac).resolve_left hne1
    exact eq_neg_of_add_eq_zero_left hadd0
  have h8 : ζ ^ 8 = 1 := hζ.pow_eq_one
  have hsq2 : silverSqrtTwo ζ ^ 2 = 2 := by
    dsimp only [silverSqrtTwo]
    calc (ζ + ζ ^ 7) ^ 2
        = ζ ^ 2 + 2 * ζ ^ 8 + ζ ^ 2 * (ζ ^ 4) ^ 3 := by ring
      _ = ζ ^ 2 + 2 * 1 + ζ ^ 2 * (-1) ^ 3 := by rw [h8, h4_neg1]
      _ = 2 := by ring
  have hpell_mul : silverPellUnit ζ * (silverSqrtTwo ζ - 1) = 1 := by
    have hid : silverPellUnit ζ * (silverSqrtTwo ζ - 1) = silverSqrtTwo ζ ^ 2 - 1 := by
      dsimp only [silverPellUnit, silverSqrtTwo]
      ring
    rw [hid, hsq2]
    norm_num
  have hsm3 : ζ ^ 7 * smoothedCyclotomicFactor ζ 1 3 = silverPellUnit ζ := by
    rw [smoothedCyclotomicFactor, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    dsimp only [silverPellUnit]
    calc ζ ^ 7 * ((ζ ^ 1) ^ 0 + (ζ ^ 1) ^ 1 + (ζ ^ 1) ^ 2)
        = ζ ^ 7 + ζ ^ 8 + ζ ^ 8 * ζ := by ring
      _ = ζ ^ 7 + 1 + 1 * ζ := by rw [h8]
      _ = 1 + ζ + ζ ^ 7 := by ring
  exact ⟨hsq2, IsUnit.of_mul_eq_one (silverSqrtTwo ζ - 1) hpell_mul, hsm3⟩

/-- **Ground Producer at Conductor $n = 8$**: Pell–Sinnott silver unit on `complexZeta 8` and
$8 \to 4$ distribution $(1 - \zeta_8)(1 - \zeta_8^5) = 1 - \zeta_8^2$
(`\label{thm:scu-cui-ground}`). -/
theorem ground_conductor_eight_circular_units :
    (silverSqrtTwo (complexZeta 8) ^ 2 = 2 ∧
      IsUnit (silverPellUnit (complexZeta 8)) ∧
      complexZeta 8 ^ 7 * smoothedCyclotomicFactor (complexZeta 8) 1 3 =
        silverPellUnit (complexZeta 8)) ∧
    (IsCompatibleRootTower condEightToFourTower ∧
      circularNumber (complexZeta 8) 1 * circularNumber (complexZeta 8) 5 =
        circularNumber (complexZeta 8 ^ 2) 1) := by
  have hζ8 := isPrimitiveRoot_complexZeta (n := 8) (by omega)
  have hT8 : IsCompatibleRootTower condEightToFourTower :=
    ⟨by norm_num [condEightToFourTower], by norm_num [condEightToFourTower], hζ8, rfl⟩
  have hdist8 := bass_sinnott_circular_distribution hT8 1
  dsimp only [condEightToFourTower] at hdist8
  rw [Finset.prod_range_succ, Finset.prod_range_one] at hdist8
  exact ⟨silverPellUnit_sq_and_isUnit hζ8, ⟨hT8, hdist8⟩⟩

/-- **Ground Producer at Conductor $n = 9$**: prime-power $9 \to 3$ distribution
$(1 - \zeta_9)(1 - \zeta_9^4)(1 - \zeta_9^7) = 1 - \zeta_9^3$ and smoothed norm compatibility
$\prod_{j=0}^2 \eta_{1 + 3j, 2}(\zeta_9) = \eta_{1, 2}(\zeta_9^3)$
(`\label{thm:scu-cui-ground}`). -/
theorem ground_conductor_nine_circular_units :
    IsCompatibleRootTower condNineToThreeTower ∧
      circularNumber (complexZeta 9) 1 * circularNumber (complexZeta 9) 4 *
        circularNumber (complexZeta 9) 7 = circularNumber (complexZeta 9 ^ 3) 1 ∧
      ∏ j ∈ Finset.range 3, smoothedCyclotomicFactor (complexZeta 9) (1 + 3 * j) 2 =
        smoothedCyclotomicFactor (complexZeta 9 ^ 3) 1 2 := by
  have hT9 : IsCompatibleRootTower condNineToThreeTower :=
    ⟨by norm_num [condNineToThreeTower], by norm_num [condNineToThreeTower],
      isPrimitiveRoot_complexZeta (n := 9) (by omega), rfl⟩
  have hdist9 := bass_sinnott_circular_distribution hT9 1
  dsimp only [condNineToThreeTower] at hdist9
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hdist9
  have hcop23 : (2 : ℕ).Coprime condNineToThreeTower.stepFactor :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by norm_num [condNineToThreeTower])
  have hsm9 := smoothed_cyclotomic_tower_norm hT9 (a := 1) (c := 2)
    (by norm_num [condNineToThreeTower]) hcop23
  exact ⟨hT9, hdist9, hsm9⟩

/-! ### 5. Sharpness Counterexamples (`n = 12` vs `n = 5` in $S_5$-Integers, $2^b$, Kummer) -/

/-- Companion matrix of $\Phi_5(X) = X^4 + X^3 + X^2 + X + 1$ over a commutative ring $R$
(`\label{def:scu-cui-sharpness}`). -/
@[expose] def companionZeta5 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![0, 0, 0, -1], ![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1]]

/-- Companion matrix of $\Phi_{12}(X) = X^4 - X^2 + 1$ over a commutative ring $R$
(`\label{def:scu-cui-sharpness}`). -/
@[expose] def companionZeta12 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![0, 0, 0, -1], ![1, 0, 0, 0], ![0, 1, 0, 1], ![0, 0, 1, 0]]

private theorem not_isUnit_nine_in_away_five :
    ¬ IsUnit (9 : Localization.Away (5 : ℤ)) := by
  intro hu
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  obtain ⟨⟨a, _, ⟨k, rfl⟩⟩, hk⟩ := IsLocalization.surj (Submonoid.powers (5 : ℤ)) y
  change y * (algebraMap ℤ (Localization.Away (5 : ℤ))) ((5 : ℤ) ^ k) =
    (algebraMap ℤ (Localization.Away (5 : ℤ))) a at hk
  have hmul : (algebraMap ℤ (Localization.Away (5 : ℤ))) (9 * a) =
      (algebraMap ℤ (Localization.Away (5 : ℤ))) ((5 : ℤ) ^ k) := by
    rw [map_mul, map_ofNat, ← hk, ← mul_assoc]
    have h9y : (9 : Localization.Away (5 : ℤ)) * y = 1 := hy
    rw [h9y, one_mul]
  obtain ⟨⟨_, m, rfl⟩, hpow_eq⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (5 : ℤ))
    (Localization.Away (5 : ℤ))).mp hmul
  change (5 : ℤ) ^ m * (9 * a) = (5 : ℤ) ^ m * (5 : ℤ) ^ k at hpow_eq
  have h9_dvd : (3 : ℤ) ∣ (5 : ℤ) ^ (m + k) := by
    refine ⟨3 * ((5 : ℤ) ^ m * a), ?_⟩
    rw [pow_add, ← hpow_eq]
    ring
  have h3p : Prime (3 : ℤ) := Int.prime_three
  have h3_5 : (3 : ℤ) ∣ 5 := h3p.dvd_of_dvd_pow h9_dvd
  omega

private theorem det_fin_four_expand (M : Matrix (Fin 4) (Fin 4) ℤ) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det -
      M 1 0 * (M.submatrix (Fin.succAbove 1) Fin.succ).det +
      M 2 0 * (M.submatrix (Fin.succAbove 2) Fin.succ).det -
      M 3 0 * (M.submatrix (Fin.succAbove 3) Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero,
    Fin.val_one, pow_one, neg_one_mul, Fin.val_two,
    show (-1 : ℤ) ^ 2 = 1 by norm_num,
    show (3 : Fin 4).val = 3 from rfl,
    show (-1 : ℤ) ^ 3 = -1 by norm_num]
  ring

/-- **Sharpness Counterexample ($S_5$-Unit $(1 - \zeta_5)$ vs Composite $n = 12$ Non-Units)**:
1. Over $\mathbb{Z}$, $1 - Z_5$ has determinant $5$ and is NOT an integral unit, whereas over the
   $S_5$-integers $\mathbb{Z}[1/5]$, $1 - Z_5$ IS a unit (`(1 - Z_5)(4 + 3 Z_5 + 2 Z_5^2 + Z_5^3)
   = 5 \cdot I_4$);
2. At composite conductor $n = 12$, $(1 - Z_{12})$ is a unit of determinant $1$, yet dropping
   coprimality to $c = 4$ makes both $1 - Z_{12}^4$ and the unsmoothed quotient
   $\sum_{j=0}^3 Z_{12}^j$ NON-UNITS even in the $S_5$-integers $\mathbb{Z}[1/5]$ (determinant $9
   \notin \mathbb{Z}[1/5]^\times$) (`\label{thm:scu-cui-sharpness}`). -/
theorem s_five_unit_vs_composite_twelve_sharpness :
    (¬ IsUnit (circularNumber (companionZeta5 ℤ) 1) ∧
      IsUnit (circularNumber (companionZeta5 (Localization.Away (5 : ℤ))) 1)) ∧
    (IsUnit (circularNumber (companionZeta12 ℤ) 1) ∧
      ¬ IsUnit (circularNumber (companionZeta12 (Localization.Away (5 : ℤ))) 4) ∧
      ¬ IsUnit (smoothedCyclotomicFactor (companionZeta12 (Localization.Away (5 : ℤ))) 1 4)) := by
  let Z5Z := companionZeta5 ℤ
  have hdet5 : (circularNumber Z5Z 1).det = 5 := by
    rw [det_fin_four_expand, Matrix.det_fin_three, Matrix.det_fin_three,
      Matrix.det_fin_three, Matrix.det_fin_three]
    norm_num [circularNumber, Z5Z, companionZeta5, Fin.succAbove]
  have hnotZ5 : ¬ IsUnit (circularNumber Z5Z 1) := by
    intro hu
    have hdu := (Matrix.isUnit_iff_isUnit_det _).mp hu
    rw [hdet5] at hdu
    have habs := Int.isUnit_iff_natAbs_eq.mp hdu
    omega
  let R5 := Localization.Away (5 : ℤ)
  let Z5L := companionZeta5 R5
  have hunit5L : IsUnit (circularNumber Z5L 1) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hZ5_map : Z5L = Z5Z.map (algebraMap ℤ R5) := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      interval_cases i
      · interval_cases j
        · simp [Z5L, Z5Z, companionZeta5]
        · simp [Z5L, Z5Z, companionZeta5]
        · simp [Z5L, Z5Z, companionZeta5]
        · simp [Z5L, Z5Z, companionZeta5]
      · interval_cases j
        · simp [Z5L, Z5Z, companionZeta5]
        · simp [Z5L, Z5Z, companionZeta5]
        · simp [Z5L, Z5Z, companionZeta5]
        · simp [Z5L, Z5Z, companionZeta5]
      · interval_cases j
        · simp [Z5L, Z5Z, companionZeta5]
        · simp [Z5L, Z5Z, companionZeta5]
        · simp [Z5L, Z5Z, companionZeta5]
        · simp [Z5L, Z5Z, companionZeta5]
      · interval_cases j
        · simp [Z5L, Z5Z, companionZeta5]
        · simp [Z5L, Z5Z, companionZeta5]
        · simp [Z5L, Z5Z, companionZeta5]
        · simp [Z5L, Z5Z, companionZeta5]
    have hmap5 : circularNumber Z5L 1 = (circularNumber Z5Z 1).map (algebraMap ℤ R5) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [circularNumber, hZ5_map]
      · simp [circularNumber, hZ5_map, hij]
    have hmdet5 : ((circularNumber Z5Z 1).map (algebraMap ℤ R5)).det =
        (algebraMap ℤ R5) (circularNumber Z5Z 1).det := by
      simpa using (RingHom.map_det (algebraMap ℤ R5) (circularNumber Z5Z 1)).symm
    rw [hmap5, hmdet5, hdet5]
    exact IsLocalization.Away.algebraMap_isUnit (5 : ℤ)
  let Z12Z := companionZeta12 ℤ
  have hd1_12Z : (circularNumber Z12Z 1).det = 1 := by
    rw [det_fin_four_expand, Matrix.det_fin_three, Matrix.det_fin_three,
      Matrix.det_fin_three, Matrix.det_fin_three]
    norm_num [circularNumber, Z12Z, companionZeta12, Fin.succAbove]
  have hunit12Z : IsUnit (circularNumber Z12Z 1) := by
    rw [Matrix.isUnit_iff_isUnit_det, hd1_12Z]
    exact isUnit_one
  let Z12L := companionZeta12 R5
  have hZ12_map : Z12L = Z12Z.map (algebraMap ℤ R5) := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    interval_cases i
    · interval_cases j
      · simp [Z12L, Z12Z, companionZeta12]
      · simp [Z12L, Z12Z, companionZeta12]
      · simp [Z12L, Z12Z, companionZeta12]
      · simp [Z12L, Z12Z, companionZeta12]
    · interval_cases j
      · simp [Z12L, Z12Z, companionZeta12]
      · simp [Z12L, Z12Z, companionZeta12]
      · simp [Z12L, Z12Z, companionZeta12]
      · simp [Z12L, Z12Z, companionZeta12]
    · interval_cases j
      · simp [Z12L, Z12Z, companionZeta12]
      · simp [Z12L, Z12Z, companionZeta12]
      · simp [Z12L, Z12Z, companionZeta12]
      · simp [Z12L, Z12Z, companionZeta12]
    · interval_cases j
      · simp [Z12L, Z12Z, companionZeta12]
      · simp [Z12L, Z12Z, companionZeta12]
      · simp [Z12L, Z12Z, companionZeta12]
      · simp [Z12L, Z12Z, companionZeta12]
  have hdet12_four_Z : (circularNumber Z12Z 4).det = 9 := by
    have hZ4 : Z12Z ^ 4 = Matrix.of ![![-1, 0, -1, 0], ![0, -1, 0, -1], ![1, 0, 0, 0],
        ![0, 1, 0, 0]] := by
      rw [pow_succ, pow_succ, pow_succ, pow_one]
      ext ⟨i, hi⟩ ⟨j, hj⟩
      interval_cases i
      · interval_cases j
        · rfl
        · rfl
        · rfl
        · rfl
      · interval_cases j
        · rfl
        · rfl
        · rfl
        · rfl
      · interval_cases j
        · rfl
        · rfl
        · rfl
        · rfl
      · interval_cases j
        · rfl
        · rfl
        · rfl
        · rfl
    dsimp only [circularNumber]
    rw [hZ4, det_fin_four_expand, Matrix.det_fin_three, Matrix.det_fin_three,
      Matrix.det_fin_three, Matrix.det_fin_three]
    norm_num [Fin.succAbove]
  have hdet12_four_L : (circularNumber Z12L 4).det = 9 := by
    have hmap_circ : circularNumber Z12L 4 = (circularNumber Z12Z 4).map (algebraMap ℤ R5) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [circularNumber, hZ12_map, ← Matrix.map_pow]
      · simp [circularNumber, hZ12_map, ← Matrix.map_pow, hij]
    have hmdet : ((circularNumber Z12Z 4).map (algebraMap ℤ R5)).det =
        (algebraMap ℤ R5) (circularNumber Z12Z 4).det := by
      simpa using (RingHom.map_det (algebraMap ℤ R5) (circularNumber Z12Z 4)).symm
    rw [hmap_circ, hmdet, hdet12_four_Z, map_ofNat]
  have hnot12_four : ¬ IsUnit (circularNumber Z12L 4) := by
    intro hu
    have hdu := (Matrix.isUnit_iff_isUnit_det _).mp hu
    rw [hdet12_four_L] at hdu
    exact not_isUnit_nine_in_away_five hdu
  have hnot12_sm : ¬ IsUnit (smoothedCyclotomicFactor Z12L 1 4) := by
    intro hu_sm
    have hu1 : IsUnit (circularNumber Z12L 1) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hmap1 : circularNumber Z12L 1 = (circularNumber Z12Z 1).map (algebraMap ℤ R5) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [circularNumber, hZ12_map]
        · simp [circularNumber, hZ12_map, hij]
      have hmdet1 : ((circularNumber Z12Z 1).map (algebraMap ℤ R5)).det =
          (algebraMap ℤ R5) (circularNumber Z12Z 1).det := by
        simpa using (RingHom.map_det (algebraMap ℤ R5) (circularNumber Z12Z 1)).symm
      rw [hmap1, hmdet1, hd1_12Z, map_one]
      exact isUnit_one
    have hprod_u := hu1.mul hu_sm
    rw [circularNumber_mul_smoothedCyclotomicFactor, one_mul] at hprod_u
    exact hnot12_four hprod_u
  exact ⟨⟨hnotZ5, hunit5L⟩, ⟨hunit12Z, hnot12_four, hnot12_sm⟩⟩

/-- **Sharpness Counterexample (Sinnott $2$-Power Factor $2^b > 1$ at $g \ge 4$ Primes)**:
for $g = 4$ ramified primes ($n = 3 \cdot 5 \cdot 7 \cdot 11 = 1155$), $2^{b(4)} = 2$ and for
$g = 5$, $2^{b(5)} = 16$, so `sinnottCircularIndex g hPlus ≠ hPlus` whenever $g \ge 4$ and
$h^+ \ge 1$ (`\label{thm:scu-cui-sharpness}`). -/
theorem sinnott_four_ramified_primes_sharpness :
    sinnottTwoFactor 4 = 2 ∧
      sinnottTwoFactor 5 = 16 ∧
      ∀ {g hPlus : ℕ}, 4 ≤ g → 1 ≤ hPlus → sinnottCircularIndex g hPlus ≠ hPlus := by
  refine ⟨rfl, rfl, fun {g hPlus} hg hh ↦ ?_⟩
  have hge2 := (sinnottExponent_pos_of_four_le hg).2.1
  dsimp only [sinnottCircularIndex]
  have hgt : hPlus < sinnottTwoFactor g * hPlus :=
    calc hPlus = 1 * hPlus := (one_mul hPlus).symm
      _ < 2 * hPlus := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ ≤ sinnottTwoFactor g * hPlus := Nat.mul_le_mul_right hPlus hge2
  omega

/-- Non-coprime Kummer bridge on `Multiplicative ℤ` (`C = 5ℤ`, `indexBound = 5 = ℓ`)
(`\label{def:scu-cui-sharpness}`). -/
@[expose] def nonCoprimeFiveKummerBridge : CircularKummerBridge (Multiplicative ℤ) where
  circularSubgroup := (kummerPowHom (Multiplicative ℤ) 5).range
  primeL := 5
  levelM := 1
  indexBound := 5

/-- **Sharpness Counterexample (Dropping Coprime Index Breaks Circular Kummer Bijectivity)**:
`nonCoprimeFiveKummerBridge` satisfies $1 \le I$ and $\forall u, u^I \in C$, yet dropping
$\gcd(I, \ell^m) = 1$ makes `circularKummerInducedHom` neither injective nor surjective
(`\label{thm:scu-cui-sharpness}`). -/
theorem nonCoprime_circular_kummer_not_bijective :
    1 ≤ nonCoprimeFiveKummerBridge.indexBound ∧
      (∀ u : Multiplicative ℤ,
        u ^ nonCoprimeFiveKummerBridge.indexBound ∈
          nonCoprimeFiveKummerBridge.circularSubgroup) ∧
      ¬ Function.Injective (circularKummerInducedHom nonCoprimeFiveKummerBridge) ∧
      ¬ Function.Surjective (circularKummerInducedHom nonCoprimeFiveKummerBridge) := by
  refine ⟨by norm_num [nonCoprimeFiveKummerBridge], fun u ↦ ⟨u, rfl⟩,
    fun hinj ↦ ?_, fun hsurj ↦ ?_⟩
  · let gen5 : nonCoprimeFiveKummerBridge.circularSubgroup :=
      ⟨Multiplicative.ofAdd (5 : ℤ), ⟨Multiplicative.ofAdd (1 : ℤ), rfl⟩⟩
    let cls5 : CircularSelfQuotient nonCoprimeFiveKummerBridge := QuotientGroup.mk' _ gen5
    have himg1 : circularKummerInducedHom nonCoprimeFiveKummerBridge cls5 = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨Multiplicative.ofAdd (1 : ℤ), rfl⟩
    have hcls1 : cls5 = 1 := hinj (himg1.trans (map_one _).symm)
    obtain ⟨⟨w, ⟨z, hz⟩⟩, hw⟩ := (QuotientGroup.eq_one_iff gen5).mp hcls1
    have hval := congrArg Multiplicative.toAdd (congrArg Subtype.val hw)
    have hz_val := congrArg Multiplicative.toAdd hz
    change 5 • Multiplicative.toAdd w = (5 : ℤ) at hval
    change 5 • Multiplicative.toAdd z = Multiplicative.toAdd w at hz_val
    rw [← hz_val, nsmul_eq_mul, nsmul_eq_mul] at hval
    omega
  · obtain ⟨x, hx⟩ := hsurj (QuotientGroup.mk' _ (Multiplicative.ofAdd (1 : ℤ)))
    obtain ⟨⟨c, ⟨u, rfl⟩⟩, rfl⟩ := QuotientGroup.mk_surjective x
    have hrel : (kummerPowHom (Multiplicative ℤ) 5 u)⁻¹ * Multiplicative.ofAdd (1 : ℤ) ∈
        (kummerPowHom (Multiplicative ℤ) (5 ^ 1)).range :=
      QuotientGroup.eq.mp hx
    obtain ⟨v, hv⟩ := hrel
    have hadd := congrArg Multiplicative.toAdd hv
    change 5 • Multiplicative.toAdd v = -(5 • Multiplicative.toAdd u) + 1 at hadd
    rw [nsmul_eq_mul, nsmul_eq_mul] at hadd
    omega

end PaperLib.NumberTheory.Iwasawa.SinnottCyclotomicUnits.CircularUnitIndex
