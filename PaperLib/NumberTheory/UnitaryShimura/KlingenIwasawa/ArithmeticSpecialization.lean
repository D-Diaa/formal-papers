module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.NumberTheory.Padics.PowerSeries

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Arithmetic Weight-Character Specializations and Higher Kummer Congruences

In Skinner and Urban's $\Lambda$-adic specialization theory for ordinary Klingen Eisenstein series
on unitary groups (Skinner and Urban 2014, *Invent. Math.* 195, Sections 12.3--12.5), classical
holomorphic Klingen Eisenstein series of weight $k \in \mathbb{N}$ and finite-order $p$-power
nebentypus twist $\xi \in \mathbb{Z}_p^{\times}$ with $\xi \equiv 1 \pmod{p}$ are recovered from
the formal Iwasawa algebra $\Lambda = \mathbb{Z}_p[[X]]$ via continuous $\mathbb{Z}_p$-algebra
homomorphisms
$$\phi_{k, \xi} : \mathbb{Z}_p[[X]] \to \mathbb{Z}_p, \qquad
  1 + X \longmapsto \xi\,(1 + p)^k.$$

This module develops the complete local-ring, topological-evaluation, unit-reflection, and
higher Kummer congruence calculus of arithmetic weight-character specializations over
$\mathbb{Z}_p$:

1. **Principal units and maximal-ideal arithmetic in $\mathbb{Z}_p$**: characterization of units
   in $\mathbb{Z}_p$ as elements not divisible by $p$ (`isUnit_padicInt_iff_not_dvd`,
   `dvd_padicInt_iff_not_isUnit`, `isUnit_iff_of_dvd_sub`), invertibility of principal units
   $1 + c \in 1 + p\mathbb{Z}_p$ (`isUnit_one_add_of_dvd`, `isUnit_one_add_padic_p`,
   `principalGeneratorUnit`), divisibility $p \mid ((1 + p)^n - 1)$
   (`dvd_one_add_pow_sub_one_of_dvd`, `dvd_one_add_p_pow_sub_one`), and infinite multiplicative
   order of $1 + p$ (`one_add_padic_p_pow_inj`).
2. **Weight-character specialization points and concrete ground families**: the structure
   `WeightCharacterPoint` packaging $(k, \xi)$ with $p \mid (\xi (1 + p)^k - 1)$, equivalence with
   the pro-$p$ character condition $p \mid (\xi - 1)$ (`valid_twist_iff_dvd_twistUnit_sub_one`,
   `mkOfProPTwist`), the concrete ground families `untwistedWeightPoint`, `principalShiftPoint`,
   and `weightZeroPrincipalPoint`, and the multiplicative tensor-product operations `mulPoint` and
   `powPoint`.
3. **Evaluation coordinates and classical weight injectivity**: the $p$-divisible evaluation
   coordinate `evalCoord` ($c(\mathrm{pt}) = \xi (1 + p)^k - 1 \in p\mathbb{Z}_p$), topological
   nilpotence (`hasEval_evalCoord`), and injectivity across classical weights
   (`evalCoord_untwistedWeightPoint_injective`, `evalCoord_untwistedWeightPoint_comp_injective`,
   `evalCoord_principalShiftPoint_injective_left`, `evalCoord_weightZeroPrincipalPoint_injective`).
4. **Continuous $\mathbb{Z}_p$-algebra specialization (`specializeAt`)**: evaluation on $X$,
   constants $C(a)$, group-like powers $(1 + X)^n$ (`specializeAt_X`, `specializeAt_C`,
   `specializeAt_one_add_X`, `specializeAt_one_add_X_pow`), augmentation at weight zero
   (`specializeAt_untwistedWeightPoint_zero`), and naturality on polynomials
   (`specializeAt_coe_polynomial`, `specializeAt_polynomial_aeval`, `specializeAt_int_polynomial`).
5. **Iwasawa unit reflection**: for every weight-character point $\mathrm{pt}$ and formal series
   $F \in \mathbb{Z}_p[[X]]$, $F$ is an Iwasawa unit if and only if $\phi_{\mathrm{pt}}(F) \in
   \mathbb{Z}_p^{\times}$ (`isUnit_iff_isUnit_specializeAt`), yielding simultaneous invertibility
   across all arithmetic specializations (`isUnit_specializeAt_iff_isUnit_specializeAt`) and
   explicit evaluation of formal inverses (`specializeAt_mul_invOfUnit`).
6. **Weierstrass linear division and higher Kummer weight-shift congruences**: specialization
   kernel characterization (`X_sub_C_evalCoord_dvd_iff`), exact Lipschitz difference divisibility
   (`evalCoord_sub_dvd_specializeAt_sub`), binomial $p$-power lifting
   (`dvd_pow_prime_sub_one_of_dvd_sub_one`, `dvd_pow_sub_one_of_pow_p`), and uniform $(p^{m+1})$
   Kummer congruences (`kummer_weight_congruence`, `kummer_twist_weight_congruence`,
   `kummer_principalShift_congruence`).
7. **Isolated-weight zero sharpness and Kummer valuation exactness**: explicit linear series
   (`weightZeroLinearSeries`, `isolated_weight_zero_counterexample`) vanishing at one classical
   weight while remaining nonzero at every other weight, non-strengthenability of the $m = 0$
   Kummer modulus (`not_sq_dvd_kummer_step_weight_one`), exact $(m + 1)$-adic valuation of
   $(1 + p)^{p^m} - 1$ for odd primes (`exists_one_add_p_pow_p_pow_sub_one_eq_mul_isUnit`,
   `not_pow_succ_dvd_one_add_p_pow_p_pow`), and the $p = 2$ dyadic valuation jump
   (`two_cube_dvd_one_add_two_sq_sub_one`).

## Main declarations

* `UnitaryShimura.ArithmeticSpecialization.WeightCharacterPoint`
* `UnitaryShimura.ArithmeticSpecialization.untwistedWeightPoint`
* `UnitaryShimura.ArithmeticSpecialization.principalShiftPoint`
* `UnitaryShimura.ArithmeticSpecialization.weightZeroPrincipalPoint`
* `UnitaryShimura.ArithmeticSpecialization.evalCoord`
* `UnitaryShimura.ArithmeticSpecialization.specializeAt`
* `UnitaryShimura.ArithmeticSpecialization.specializeAt_one_add_X`
* `UnitaryShimura.ArithmeticSpecialization.specializeAt_one_add_X_pow`
* `UnitaryShimura.ArithmeticSpecialization.evalCoord_untwistedWeightPoint_injective`
* `UnitaryShimura.ArithmeticSpecialization.isUnit_iff_isUnit_specializeAt`
* `UnitaryShimura.ArithmeticSpecialization.dvd_pow_sub_one_of_pow_p`
* `UnitaryShimura.ArithmeticSpecialization.kummer_weight_congruence`
* `UnitaryShimura.ArithmeticSpecialization.isolated_weight_zero_counterexample`

## References

* C. Skinner and E. Urban, *The Iwasawa Main Conjectures for $\mathrm{GL}_2$*, Invent. Math. 195
  (2014), no. 1, Sections 12.3--12.5.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics 83,
  Springer, 1997, Sections 5.1 and 7.1.
-/

@[expose] public section

namespace UnitaryShimura.ArithmeticSpecialization

/-! ### 1. Principal Units and Maximal-Ideal Arithmetic in `ℤ_[p]` -/

/-- Membership in the unique maximal ideal of `ℤ_[p]` is divisibility by `(p : ℤ_[p])`. -/
private lemma mem_maximalIdeal_padicInt_iff_dvd {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    x ∈ IsLocalRing.maximalIdeal ℤ_[p] ↔ (p : ℤ_[p]) ∣ x := by
  rw [PadicInt.maximalIdeal_eq_span_p]
  rw [Ideal.mem_span_singleton]

/-- An element of `ℤ_[p]` is a `p`-adic unit if and only if it is not divisible by `p`. -/
theorem isUnit_padicInt_iff_not_dvd {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    IsUnit x ↔ ¬ ((p : ℤ_[p]) ∣ x) := by
  rw [← IsLocalRing.notMem_maximalIdeal]
  rw [mem_maximalIdeal_padicInt_iff_dvd]

/-- An element of `ℤ_[p]` is divisible by `p` if and only if it is not a unit in `ℤ_[p]`. -/
theorem dvd_padicInt_iff_not_isUnit {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    (p : ℤ_[p]) ∣ x ↔ ¬ IsUnit x := by
  rw [isUnit_padicInt_iff_not_dvd]
  exact Classical.not_not.symm

/-- Two `p`-adic integers congruent modulo `p` are simultaneously units or non-units in `ℤ_[p]`. -/
theorem isUnit_iff_of_dvd_sub {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]}
    (h : (p : ℤ_[p]) ∣ (x - y)) :
    IsUnit x ↔ IsUnit y := by
  rw [isUnit_padicInt_iff_not_dvd]
  rw [isUnit_padicInt_iff_not_dvd]
  refine not_congr ⟨?_, ?_⟩
  · intro hx
    have hsub : (p : ℤ_[p]) ∣ (x - (x - y)) := dvd_sub hx h
    rwa [sub_sub_cancel] at hsub
  · intro hy
    have hadd : (p : ℤ_[p]) ∣ ((x - y) + y) := dvd_add h hy
    rwa [sub_add_cancel] at hadd

/-- Every element of the principal pro-`p` coset `1 + p ℤ_[p]` is a unit in `ℤ_[p]`. -/
theorem isUnit_one_add_of_dvd {p : ℕ} [Fact p.Prime] {c : ℤ_[p]}
    (hc : (p : ℤ_[p]) ∣ c) :
    IsUnit (1 + c) := by
  have hsub : (p : ℤ_[p]) ∣ ((1 + c) - 1) := by
    rwa [add_sub_cancel_left]
  exact (isUnit_iff_of_dvd_sub hsub).mpr isUnit_one

/-- The topological diamond generator `1 + p` is a unit in the `p`-adic integers `ℤ_[p]`. -/
theorem isUnit_one_add_padic_p (p : ℕ) [Fact p.Prime] :
    IsUnit (1 + (p : ℤ_[p])) := by
  have hdvd : (p : ℤ_[p]) ∣ (p : ℤ_[p]) := dvd_rfl
  exact isUnit_one_add_of_dvd hdvd

/-- The canonical principal unit `1 + p ∈ ℤ_[p]ˣ` generating the cyclotomic diamond subgroup. -/
noncomputable def principalGeneratorUnit (p : ℕ) [Fact p.Prime] : ℤ_[p]ˣ :=
  (isUnit_one_add_padic_p p).unit

/-- Coercion of `principalGeneratorUnit p` to `ℤ_[p]` recovers `1 + p`. -/
@[scoped simp]
theorem val_principalGeneratorUnit (p : ℕ) [Fact p.Prime] :
    ((principalGeneratorUnit p : ℤ_[p]ˣ) : ℤ_[p]) = 1 + (p : ℤ_[p]) := by
  exact (isUnit_one_add_padic_p p).unit_spec

/-- Coercion of `(principalGeneratorUnit p) ^ r` to `ℤ_[p]` equals `(1 + p) ^ r`. -/
@[scoped simp]
theorem val_principalGeneratorUnit_pow (p : ℕ) [Fact p.Prime] (r : ℕ) :
    (((principalGeneratorUnit p ^ r : ℤ_[p]ˣ) : ℤ_[p])) = (1 + (p : ℤ_[p])) ^ r := by
  rw [Units.val_pow_eq_pow_val]
  rw [val_principalGeneratorUnit]

/-- Raising any principal unit `1 + c` (`p ∣ c`) to a natural power preserves congruence to `1`
modulo `p`. -/
theorem dvd_one_add_pow_sub_one_of_dvd {p : ℕ} [Fact p.Prime] {c : ℤ_[p]}
    (hc : (p : ℤ_[p]) ∣ c) (n : ℕ) :
    (p : ℤ_[p]) ∣ ((1 + c) ^ n - 1) := by
  induction n with
  | zero =>
    rw [pow_zero]
    rw [sub_self]
    exact dvd_zero (p : ℤ_[p])
  | succ n ih =>
    have hstep : (1 + c) ^ (n + 1) - 1 = (1 + c) * ((1 + c) ^ n - 1) + c := by
      ring
    rw [hstep]
    exact dvd_add (dvd_mul_of_dvd_right ih (1 + c)) hc

/-- For every natural exponent `n : ℕ`, `(p : ℤ_[p])` divides `(1 + p) ^ n - 1` in `ℤ_[p]`. -/
theorem dvd_one_add_p_pow_sub_one (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (p : ℤ_[p]) ∣ ((1 + (p : ℤ_[p])) ^ n - 1) := by
  have hdvd : (p : ℤ_[p]) ∣ (p : ℤ_[p]) := dvd_rfl
  exact dvd_one_add_pow_sub_one_of_dvd hdvd n

/-- Natural powers `(1 + p) ^ k` in `ℤ_[p]` determine the exponent `k : ℕ` uniquely. -/
theorem one_add_padic_p_pow_inj (p : ℕ) [Fact p.Prime] {k₁ k₂ : ℕ} :
    (1 + (p : ℤ_[p])) ^ k₁ = (1 + (p : ℤ_[p])) ^ k₂ ↔ k₁ = k₂ := by
  constructor
  · intro hpow
    have hcast₁ : (((1 + p) ^ k₁ : ℕ) : ℤ_[p]) = (1 + (p : ℤ_[p])) ^ k₁ := by
      push_cast
      rfl
    have hcast₂ : (((1 + p) ^ k₂ : ℕ) : ℤ_[p]) = (1 + (p : ℤ_[p])) ^ k₂ := by
      push_cast
      rfl
    have hnat_cast : (((1 + p) ^ k₁ : ℕ) : ℤ_[p]) = (((1 + p) ^ k₂ : ℕ) : ℤ_[p]) := by
      rw [hcast₁]
      rw [hcast₂]
      exact hpow
    have hnat : (1 + p) ^ k₁ = (1 + p) ^ k₂ := Nat.cast_injective hnat_cast
    have hp_ge_two : 2 ≤ 1 + p := by
      have hp_prime_two : 2 ≤ p := (Fact.out : p.Prime).two_le
      omega
    exact Nat.pow_right_injective hp_ge_two hnat
  · intro hk
    rw [hk]

/-! ### 2. Weight-Character Specialization Points and Ground Families -/

/-- An arithmetic **weight-character point** `(k, ξ)` over `ℤ_[p]` consists of a classical
holomorphic weight `weight : ℕ` and a `p`-adic unit nebentypus/character twist `twistUnit : ℤ_[p]ˣ`
satisfying the pro-`p` specialization condition `p ∣ (ξ * (1 + p)^k - 1)` in `ℤ_[p]`. -/
structure WeightCharacterPoint (p : ℕ) [Fact p.Prime] where
  /-- The classical arithmetic weight `k ∈ ℕ`. -/
  weight : ℕ
  /-- The `p`-adic unit character value `ξ ∈ ℤ_[p]ˣ`. -/
  twistUnit : ℤ_[p]ˣ
  /-- Pro-`p` admissibility condition `p ∣ (ξ * (1 + p)^k - 1)` ensuring topological nilpotence of
  the evaluation coordinate. -/
  valid_twist : (p : ℤ_[p]) ∣ ((twistUnit : ℤ_[p]) * (1 + (p : ℤ_[p])) ^ weight - 1)

/-- Two weight-character points are equal whenever their weights and unit twists coincide. -/
theorem WeightCharacterPoint.ext {p : ℕ} [Fact p.Prime]
    {pt₁ pt₂ : WeightCharacterPoint p}
    (hw : pt₁.weight = pt₂.weight)
    (ht : pt₁.twistUnit = pt₂.twistUnit) :
    pt₁ = pt₂ := by
  cases pt₁ with
  | mk w₁ u₁ hv₁ =>
    cases pt₂ with
    | mk w₂ u₂ hv₂ =>
      simp only at hw ht
      subst hw
      subst ht
      rfl

/-- Extensionality characterization of equality in `WeightCharacterPoint p`. -/
theorem WeightCharacterPoint.ext_iff {p : ℕ} [Fact p.Prime]
    (pt₁ pt₂ : WeightCharacterPoint p) :
    pt₁ = pt₂ ↔ pt₁.weight = pt₂.weight ∧ pt₁.twistUnit = pt₂.twistUnit := by
  constructor
  · intro h
    subst h
    exact ⟨rfl, rfl⟩
  · rintro ⟨hw, ht⟩
    exact WeightCharacterPoint.ext hw ht

/-- The pro-`p` weight-character condition `p ∣ (ξ * (1 + p)^k - 1)` holds at weight `k` if and
only if the character value `ξ` lies in the principal unit group `1 + p ℤ_[p]`, independently of
the weight `k`. -/
theorem valid_twist_iff_dvd_twistUnit_sub_one {p : ℕ} [Fact p.Prime]
    (k : ℕ) (u : ℤ_[p]ˣ) :
    (p : ℤ_[p]) ∣ ((u : ℤ_[p]) * (1 + (p : ℤ_[p])) ^ k - 1) ↔
      (p : ℤ_[p]) ∣ ((u : ℤ_[p]) - 1) := by
  have hpow : (p : ℤ_[p]) ∣ ((1 + (p : ℤ_[p])) ^ k - 1) :=
    dvd_one_add_p_pow_sub_one p k
  have hmul : (p : ℤ_[p]) ∣ (u : ℤ_[p]) * ((1 + (p : ℤ_[p])) ^ k - 1) :=
    dvd_mul_of_dvd_right hpow (u : ℤ_[p])
  have hdecomp :
      (u : ℤ_[p]) * (1 + (p : ℤ_[p])) ^ k - 1 =
        (u : ℤ_[p]) * ((1 + (p : ℤ_[p])) ^ k - 1) + ((u : ℤ_[p]) - 1) := by
    ring
  constructor
  · intro hvalid
    have hsub :
        (p : ℤ_[p]) ∣
          (((u : ℤ_[p]) * (1 + (p : ℤ_[p])) ^ k - 1) -
            (u : ℤ_[p]) * ((1 + (p : ℤ_[p])) ^ k - 1)) :=
      dvd_sub hvalid hmul
    have hcancel :
        ((u : ℤ_[p]) * (1 + (p : ℤ_[p])) ^ k - 1) -
            (u : ℤ_[p]) * ((1 + (p : ℤ_[p])) ^ k - 1) =
          (u : ℤ_[p]) - 1 := by
      ring
    rwa [hcancel] at hsub
  · intro hu
    rw [hdecomp]
    exact dvd_add hmul hu

/-- Every `WeightCharacterPoint` has twist unit congruent to `1` modulo `p`. -/
theorem WeightCharacterPoint.dvd_twistUnit_sub_one {p : ℕ} [Fact p.Prime]
    (pt : WeightCharacterPoint p) :
    (p : ℤ_[p]) ∣ ((pt.twistUnit : ℤ_[p]) - 1) := by
  exact (valid_twist_iff_dvd_twistUnit_sub_one pt.weight pt.twistUnit).mp pt.valid_twist

/-- Constructs a `WeightCharacterPoint` of arbitrary weight `k` from any pro-`p` unit `u ∈ ℤ_[p]ˣ`
satisfying `p ∣ (u - 1)`. -/
def mkOfProPTwist {p : ℕ} [Fact p.Prime] (k : ℕ) (u : ℤ_[p]ˣ)
    (hu : (p : ℤ_[p]) ∣ ((u : ℤ_[p]) - 1)) :
    WeightCharacterPoint p where
  weight := k
  twistUnit := u
  valid_twist := (valid_twist_iff_dvd_twistUnit_sub_one k u).mpr hu

/-- Weight projection of `mkOfProPTwist`. -/
@[scoped simp]
theorem weight_mkOfProPTwist {p : ℕ} [Fact p.Prime] (k : ℕ) (u : ℤ_[p]ˣ)
    (hu : (p : ℤ_[p]) ∣ ((u : ℤ_[p]) - 1)) : (mkOfProPTwist k u hu).weight = k := rfl

/-- Twist-unit projection of `mkOfProPTwist`. -/
@[scoped simp]
theorem twistUnit_mkOfProPTwist {p : ℕ} [Fact p.Prime] (k : ℕ) (u : ℤ_[p]ˣ)
    (hu : (p : ℤ_[p]) ∣ ((u : ℤ_[p]) - 1)) : (mkOfProPTwist k u hu).twistUnit = u := rfl

/-- **Ground Producer 1**: the untwisted classical weight point `pt_k = (k, 1)` at weight `k ∈ ℕ`
with trivial nebentypus character `ξ = 1`. -/
noncomputable def untwistedWeightPoint (p : ℕ) [Fact p.Prime] (k : ℕ) :
    WeightCharacterPoint p where
  weight := k
  twistUnit := 1
  valid_twist := by
    rw [Units.val_one]
    rw [one_mul]
    exact dvd_one_add_p_pow_sub_one p k

/-- Weight of `untwistedWeightPoint p k`. -/
@[scoped simp]
theorem weight_untwistedWeightPoint (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (untwistedWeightPoint p k).weight = k := rfl

/-- Twist unit of `untwistedWeightPoint p k`. -/
@[scoped simp]
theorem twistUnit_untwistedWeightPoint (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (untwistedWeightPoint p k).twistUnit = 1 := rfl

/-- **Ground Producer 2**: the principal-unit shifted specialization point `(k, (1 + p)^r)` of
weight `k` twisted by the `r`-th power of the topological diamond generator `1 + p`. -/
noncomputable def principalShiftPoint (p : ℕ) [Fact p.Prime] (k r : ℕ) :
    WeightCharacterPoint p where
  weight := k
  twistUnit := (isUnit_one_add_padic_p p).unit ^ r
  valid_twist := by
    rw [Units.val_pow_eq_pow_val]
    rw [(isUnit_one_add_padic_p p).unit_spec]
    rw [← pow_add]
    exact dvd_one_add_p_pow_sub_one p (r + k)

/-- Weight of `principalShiftPoint p k r`. -/
@[scoped simp]
theorem weight_principalShiftPoint (p : ℕ) [Fact p.Prime] (k r : ℕ) :
    (principalShiftPoint p k r).weight = k := rfl

/-- Twist unit of `principalShiftPoint p k r`. -/
@[scoped simp]
theorem twistUnit_principalShiftPoint (p : ℕ) [Fact p.Prime] (k r : ℕ) :
    (principalShiftPoint p k r).twistUnit = (isUnit_one_add_padic_p p).unit ^ r := rfl

/-- Underlying `ℤ_[p]` value of `(principalShiftPoint p k r).twistUnit`. -/
@[scoped simp]
theorem val_twistUnit_principalShiftPoint (p : ℕ) [Fact p.Prime] (k r : ℕ) :
    (((principalShiftPoint p k r).twistUnit : ℤ_[p]ˣ) : ℤ_[p]) = (1 + (p : ℤ_[p])) ^ r := by
  rw [twistUnit_principalShiftPoint]
  rw [Units.val_pow_eq_pow_val]
  rw [(isUnit_one_add_padic_p p).unit_spec]

/-- At shift `r = 0`, `principalShiftPoint p k 0` coincides with `untwistedWeightPoint p k`. -/
@[scoped simp]
theorem principalShiftPoint_zero_right (p : ℕ) [Fact p.Prime] (k : ℕ) :
    principalShiftPoint p k 0 = untwistedWeightPoint p k := by
  apply WeightCharacterPoint.ext
  · rfl
  · rw [twistUnit_principalShiftPoint]
    rw [twistUnit_untwistedWeightPoint]
    exact pow_zero _

/-- **Ground Producer 3**: the weight-zero principal twist `(0, (1 + p)^s)` isolating pure
cyclotomic principal-unit variation along weight `k = 0`. -/
noncomputable def weightZeroPrincipalPoint (p : ℕ) [Fact p.Prime] (s : ℕ) :
    WeightCharacterPoint p where
  weight := 0
  twistUnit := (isUnit_one_add_padic_p p).unit ^ s
  valid_twist := by
    rw [pow_zero]
    rw [mul_one]
    rw [Units.val_pow_eq_pow_val]
    rw [(isUnit_one_add_padic_p p).unit_spec]
    exact dvd_one_add_p_pow_sub_one p s

/-- Weight of `weightZeroPrincipalPoint p s`. -/
@[scoped simp]
theorem weight_weightZeroPrincipalPoint (p : ℕ) [Fact p.Prime] (s : ℕ) :
    (weightZeroPrincipalPoint p s).weight = 0 := rfl

/-- Twist unit of `weightZeroPrincipalPoint p s`. -/
@[scoped simp]
theorem twistUnit_weightZeroPrincipalPoint (p : ℕ) [Fact p.Prime] (s : ℕ) :
    (weightZeroPrincipalPoint p s).twistUnit = (isUnit_one_add_padic_p p).unit ^ s := rfl

/-- Underlying `ℤ_[p]` value of `(weightZeroPrincipalPoint p s).twistUnit`. -/
@[scoped simp]
theorem val_twistUnit_weightZeroPrincipalPoint (p : ℕ) [Fact p.Prime] (s : ℕ) :
    (((weightZeroPrincipalPoint p s).twistUnit : ℤ_[p]ˣ) : ℤ_[p]) = (1 + (p : ℤ_[p])) ^ s := by
  rw [twistUnit_weightZeroPrincipalPoint]
  rw [Units.val_pow_eq_pow_val]
  rw [(isUnit_one_add_padic_p p).unit_spec]

/-- `weightZeroPrincipalPoint p s` is the weight-zero specialization of `principalShiftPoint`. -/
theorem weightZeroPrincipalPoint_eq_principalShiftPoint (p : ℕ) [Fact p.Prime] (s : ℕ) :
    weightZeroPrincipalPoint p s = principalShiftPoint p 0 s := by
  apply WeightCharacterPoint.ext
  · rfl
  · rfl

/-- At `s = 0`, `weightZeroPrincipalPoint p 0` is the augmentation point `(0, 1)`. -/
@[scoped simp]
theorem weightZeroPrincipalPoint_zero (p : ℕ) [Fact p.Prime] :
    weightZeroPrincipalPoint p 0 = untwistedWeightPoint p 0 := by
  rw [weightZeroPrincipalPoint_eq_principalShiftPoint]
  exact principalShiftPoint_zero_right p 0

/-- Multiplicative composition `(k₁, ξ₁) · (k₂, ξ₂) = (k₁ + k₂, ξ₁ ξ₂)` on weight-character
points, corresponding to the tensor product of `Λ`-adic characters on `1 + p ℤ_[p]`. -/
noncomputable def mulPoint {p : ℕ} [Fact p.Prime]
    (pt₁ pt₂ : WeightCharacterPoint p) : WeightCharacterPoint p where
  weight := pt₁.weight + pt₂.weight
  twistUnit := pt₁.twistUnit * pt₂.twistUnit
  valid_twist := by
    let a₁ : ℤ_[p] := (pt₁.twistUnit : ℤ_[p]) * (1 + (p : ℤ_[p])) ^ pt₁.weight
    let a₂ : ℤ_[p] := (pt₂.twistUnit : ℤ_[p]) * (1 + (p : ℤ_[p])) ^ pt₂.weight
    have hprod : ((pt₁.twistUnit * pt₂.twistUnit : ℤ_[p]ˣ) : ℤ_[p]) *
        (1 + (p : ℤ_[p])) ^ (pt₁.weight + pt₂.weight) - 1 = a₁ * (a₂ - 1) + (a₁ - 1) := by
      dsimp only [a₁, a₂]
      rw [Units.val_mul]
      rw [pow_add]
      ring
    rw [hprod]
    exact dvd_add (dvd_mul_of_dvd_right pt₂.valid_twist a₁) pt₁.valid_twist

/-- Weight of `mulPoint pt₁ pt₂`. -/
@[scoped simp]
theorem weight_mulPoint {p : ℕ} [Fact p.Prime] (pt₁ pt₂ : WeightCharacterPoint p) :
    (mulPoint pt₁ pt₂).weight = pt₁.weight + pt₂.weight := rfl

/-- Twist unit of `mulPoint pt₁ pt₂`. -/
@[scoped simp]
theorem twistUnit_mulPoint {p : ℕ} [Fact p.Prime] (pt₁ pt₂ : WeightCharacterPoint p) :
    (mulPoint pt₁ pt₂).twistUnit = pt₁.twistUnit * pt₂.twistUnit := rfl

/-- `mulPoint` of untwisted classical weights adds weights: `pt_{k₁} · pt_{k₂} = pt_{k₁+k₂}`. -/
@[scoped simp]
theorem mulPoint_untwistedWeightPoint (p : ℕ) [Fact p.Prime] (k₁ k₂ : ℕ) :
    mulPoint (untwistedWeightPoint p k₁) (untwistedWeightPoint p k₂) =
      untwistedWeightPoint p (k₁ + k₂) := by
  apply WeightCharacterPoint.ext
  · rfl
  · rw [twistUnit_mulPoint]
    rw [twistUnit_untwistedWeightPoint]
    rw [twistUnit_untwistedWeightPoint]
    rw [twistUnit_untwistedWeightPoint]
    exact mul_one 1

/-- Every `principalShiftPoint p k r` decomposes as `mulPoint (untwistedWeightPoint p k)
(weightZeroPrincipalPoint p r)`. -/
theorem principalShiftPoint_eq_mulPoint (p : ℕ) [Fact p.Prime] (k r : ℕ) :
    principalShiftPoint p k r =
      mulPoint (untwistedWeightPoint p k) (weightZeroPrincipalPoint p r) := by
  apply WeightCharacterPoint.ext
  · rw [weight_principalShiftPoint]
    rw [weight_mulPoint]
    rw [weight_untwistedWeightPoint]
    rw [weight_weightZeroPrincipalPoint]
    exact (Nat.add_zero k).symm
  · rw [twistUnit_principalShiftPoint]
    rw [twistUnit_mulPoint]
    rw [twistUnit_untwistedWeightPoint]
    rw [twistUnit_weightZeroPrincipalPoint]
    exact (one_mul _).symm

/-- Iterated tensor power `(k, ξ)^n = (k * n, ξ^n)` of a weight-character point. -/
noncomputable def powPoint {p : ℕ} [Fact p.Prime] (pt : WeightCharacterPoint p) (n : ℕ) :
    WeightCharacterPoint p :=
  mkOfProPTwist (pt.weight * n) (pt.twistUnit ^ n) (by
    obtain ⟨c, hc⟩ := pt.dvd_twistUnit_sub_one
    have hu : (pt.twistUnit : ℤ_[p]) = 1 + (p : ℤ_[p]) * c := by
      linear_combination hc
    rw [Units.val_pow_eq_pow_val]
    rw [hu]
    exact dvd_one_add_pow_sub_one_of_dvd (dvd_mul_right (p : ℤ_[p]) c) n)

/-- Weight of `powPoint pt n`. -/
@[scoped simp]
theorem weight_powPoint {p : ℕ} [Fact p.Prime] (pt : WeightCharacterPoint p) (n : ℕ) :
    (powPoint pt n).weight = pt.weight * n := rfl

/-- Twist unit of `powPoint pt n`. -/
@[scoped simp]
theorem twistUnit_powPoint {p : ℕ} [Fact p.Prime] (pt : WeightCharacterPoint p) (n : ℕ) :
    (powPoint pt n).twistUnit = pt.twistUnit ^ n := rfl

/-! ### 3. Evaluation Coordinates, Topological Nilpotence, and Classical Weight Injectivity -/

/-- The `p`-divisible evaluation coordinate `c(pt) = ξ * (1 + p)^k - 1 ∈ p ℤ_[p]` at which formal
Iwasawa power series are specialized. -/
noncomputable def evalCoord {p : ℕ} [Fact p.Prime] (pt : WeightCharacterPoint p) : ℤ_[p] :=
  (pt.twistUnit : ℤ_[p]) * (1 + (p : ℤ_[p])) ^ pt.weight - 1

/-- Adding `1` to `evalCoord pt` recovers the group-like character value `ξ * (1 + p)^k`. -/
@[scoped simp]
theorem one_add_evalCoord {p : ℕ} [Fact p.Prime] (pt : WeightCharacterPoint p) :
    1 + evalCoord pt = (pt.twistUnit : ℤ_[p]) * (1 + (p : ℤ_[p])) ^ pt.weight := by
  rw [evalCoord]
  exact add_sub_cancel 1 _

/-- Divisibility `p ∣ evalCoord pt` in `ℤ_[p]`. -/
theorem dvd_evalCoord {p : ℕ} [Fact p.Prime] (pt : WeightCharacterPoint p) :
    (p : ℤ_[p]) ∣ evalCoord pt :=
  pt.valid_twist

/-- Strict `p`-adic norm bound `‖evalCoord pt‖ < 1` placing `evalCoord pt` in the open unit disc
of `ℤ_[p]`. -/
theorem norm_evalCoord_lt_one {p : ℕ} [Fact p.Prime] (pt : WeightCharacterPoint p) :
    ‖evalCoord pt‖ < 1 := by
  rw [PadicInt.norm_lt_one_iff_dvd]
  exact pt.valid_twist

/-- Topological nilpotence (`PowerSeries.HasEval`) of `evalCoord pt` in `ℤ_[p]`. -/
theorem hasEval_evalCoord {p : ℕ} [Fact p.Prime] (pt : WeightCharacterPoint p) :
    PowerSeries.HasEval (evalCoord pt) :=
  TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr pt.valid_twist

/-- Evaluation coordinate of the untwisted weight-`k` point `untwistedWeightPoint p k`. -/
@[scoped simp]
theorem evalCoord_untwistedWeightPoint (p : ℕ) [Fact p.Prime] (k : ℕ) :
    evalCoord (untwistedWeightPoint p k) = (1 + (p : ℤ_[p])) ^ k - 1 := by
  rw [evalCoord]
  rw [twistUnit_untwistedWeightPoint]
  rw [weight_untwistedWeightPoint]
  rw [Units.val_one]
  rw [one_mul]

/-- At classical weight `k = 0`, `evalCoord (untwistedWeightPoint p 0) = 0`. -/
@[scoped simp]
theorem evalCoord_untwistedWeightPoint_zero (p : ℕ) [Fact p.Prime] :
    evalCoord (untwistedWeightPoint p 0) = 0 := by
  rw [evalCoord_untwistedWeightPoint]
  rw [pow_zero]
  exact sub_self 1

/-- Evaluation coordinate of `principalShiftPoint p k r` equals `(1 + p)^(r + k) - 1`. -/
@[scoped simp]
theorem evalCoord_principalShiftPoint (p : ℕ) [Fact p.Prime] (k r : ℕ) :
    evalCoord (principalShiftPoint p k r) = (1 + (p : ℤ_[p])) ^ (r + k) - 1 := by
  rw [evalCoord]
  rw [val_twistUnit_principalShiftPoint]
  rw [weight_principalShiftPoint]
  rw [← pow_add]

/-- Evaluation coordinate of `weightZeroPrincipalPoint p s` equals `(1 + p)^s - 1`. -/
@[scoped simp]
theorem evalCoord_weightZeroPrincipalPoint (p : ℕ) [Fact p.Prime] (s : ℕ) :
    evalCoord (weightZeroPrincipalPoint p s) = (1 + (p : ℤ_[p])) ^ s - 1 := by
  rw [evalCoord]
  rw [val_twistUnit_weightZeroPrincipalPoint]
  rw [weight_weightZeroPrincipalPoint]
  rw [pow_zero]
  rw [mul_one]

/-- Group-like multiplicativity of `1 + evalCoord` under `mulPoint`. -/
theorem one_add_evalCoord_mulPoint {p : ℕ} [Fact p.Prime]
    (pt₁ pt₂ : WeightCharacterPoint p) :
    1 + evalCoord (mulPoint pt₁ pt₂) = (1 + evalCoord pt₁) * (1 + evalCoord pt₂) := by
  rw [one_add_evalCoord]
  rw [one_add_evalCoord]
  rw [one_add_evalCoord]
  rw [weight_mulPoint]
  rw [twistUnit_mulPoint]
  rw [Units.val_mul]
  rw [pow_add]
  ring

/-- Group-like power law of `1 + evalCoord` under `powPoint`. -/
theorem one_add_evalCoord_powPoint {p : ℕ} [Fact p.Prime]
    (pt : WeightCharacterPoint p) (n : ℕ) :
    1 + evalCoord (powPoint pt n) = (1 + evalCoord pt) ^ n := by
  rw [one_add_evalCoord]
  rw [one_add_evalCoord]
  rw [weight_powPoint]
  rw [twistUnit_powPoint]
  rw [Units.val_pow_eq_pow_val]
  rw [mul_pow]
  rw [← pow_mul]

/-- Two weight-character points sharing the same unit twist `ξ` have equal evaluation coordinates
if and only if they have the same classical weight. -/
theorem evalCoord_eq_iff_weight_eq_of_twistUnit_eq {p : ℕ} [Fact p.Prime]
    {pt₁ pt₂ : WeightCharacterPoint p}
    (ht : pt₁.twistUnit = pt₂.twistUnit) :
    evalCoord pt₁ = evalCoord pt₂ ↔ pt₁.weight = pt₂.weight := by
  constructor
  · intro heval
    have h1 : 1 + evalCoord pt₁ = 1 + evalCoord pt₂ := congrArg (1 + ·) heval
    rw [one_add_evalCoord] at h1
    rw [one_add_evalCoord] at h1
    rw [ht] at h1
    have hunit_ne : ((pt₂.twistUnit : ℤ_[p]ˣ) : ℤ_[p]) ≠ 0 := Units.ne_zero pt₂.twistUnit
    have hpow : (1 + (p : ℤ_[p])) ^ pt₁.weight = (1 + (p : ℤ_[p])) ^ pt₂.weight :=
      mul_left_cancel₀ hunit_ne h1
    exact (one_add_padic_p_pow_inj p).mp hpow
  · intro hw
    have hpt : pt₁ = pt₂ := WeightCharacterPoint.ext hw ht
    rw [hpt]

/-- **Injectivity of Classical Weight Coordinates**: the map `k ↦ evalCoord (untwistedWeightPoint
p k) = (1 + p)^k - 1` from `ℕ` into `ℤ_[p]` is injective. -/
theorem evalCoord_untwistedWeightPoint_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (fun k : ℕ => evalCoord (untwistedWeightPoint p k)) := by
  intro k₁ k₂ heval
  dsimp only at heval
  exact (evalCoord_eq_iff_weight_eq_of_twistUnit_eq
    (pt₁ := untwistedWeightPoint p k₁) (pt₂ := untwistedWeightPoint p k₂) rfl).mp heval

/-- Any injective sequence of classical weights `k : ℕ → ℕ` produces an injective sequence of
`p`-divisible evaluation coordinates in `ℤ_[p]`, providing the exact Zariski-density locus input
for uniqueness of `Λ`-adic Klingen families across classical weights. -/
theorem evalCoord_untwistedWeightPoint_comp_injective (p : ℕ) [Fact p.Prime]
    {k : ℕ → ℕ} (hk : Function.Injective k) :
    Function.Injective (fun n : ℕ => evalCoord (untwistedWeightPoint p (k n))) :=
  (evalCoord_untwistedWeightPoint_injective p).comp hk

/-- For every fixed principal shift `r : ℕ`, `k ↦ evalCoord (principalShiftPoint p k r)` is
injective. -/
theorem evalCoord_principalShiftPoint_injective_left (p : ℕ) [Fact p.Prime] (r : ℕ) :
    Function.Injective (fun k : ℕ => evalCoord (principalShiftPoint p k r)) := by
  intro k₁ k₂ heval
  dsimp only at heval
  exact (evalCoord_eq_iff_weight_eq_of_twistUnit_eq
    (pt₁ := principalShiftPoint p k₁ r) (pt₂ := principalShiftPoint p k₂ r) rfl).mp heval

/-- The weight-zero principal twist map `s ↦ evalCoord (weightZeroPrincipalPoint p s)` is
injective. -/
theorem evalCoord_weightZeroPrincipalPoint_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (fun s : ℕ => evalCoord (weightZeroPrincipalPoint p s)) := by
  intro s₁ s₂ heval
  dsimp only at heval
  rw [evalCoord_weightZeroPrincipalPoint] at heval
  rw [evalCoord_weightZeroPrincipalPoint] at heval
  have hpow : (1 + (p : ℤ_[p])) ^ s₁ = (1 + (p : ℤ_[p])) ^ s₂ := by
    linear_combination heval
  exact (one_add_padic_p_pow_inj p).mp hpow

/-! ### 4. Continuous `ℤ_[p]`-Algebra Specialization Homomorphism (`specializeAt`) -/

/-- The arithmetic specialization `ℤ_[p]`-algebra homomorphism
`φ_{pt} : PowerSeries ℤ_[p] →ₐ[ℤ_[p]] ℤ_[p]` evaluating a formal Iwasawa power series `F(X)` at
`evalCoord pt = ξ * (1 + p)^k - 1 ∈ p ℤ_[p]`. -/
noncomputable def specializeAt {p : ℕ} [Fact p.Prime] (pt : WeightCharacterPoint p) :
    PowerSeries ℤ_[p] →ₐ[ℤ_[p]] ℤ_[p] :=
  PowerSeries.aeval (hasEval_evalCoord pt)

/-- Specialization of the formal indeterminate `X` produces `evalCoord pt`. -/
@[scoped simp]
theorem specializeAt_X {p : ℕ} [Fact p.Prime] (pt : WeightCharacterPoint p) :
    specializeAt pt PowerSeries.X = evalCoord pt := by
  rw [specializeAt]
  exact PowerSeries.aeval_X (hasEval_evalCoord pt)

/-- Specialization of a constant power series `C a` is `a`. -/
@[scoped simp]
theorem specializeAt_C {p : ℕ} [Fact p.Prime] (pt : WeightCharacterPoint p) (a : ℤ_[p]) :
    specializeAt pt (PowerSeries.C a) = a := by
  rw [specializeAt]
  rw [PowerSeries.aeval_C]
  rfl

/-- Specialization of a monomial power `X ^ n` produces `(evalCoord pt) ^ n`. -/
@[scoped simp]
theorem specializeAt_X_pow {p : ℕ} [Fact p.Prime] (pt : WeightCharacterPoint p) (n : ℕ) :
    specializeAt pt (PowerSeries.X ^ n) = evalCoord pt ^ n := by
  rw [map_pow]
  rw [specializeAt_X]

/-- **Group-Like Evaluation on `1 + X`**: `φ_{pt}(1 + X) = ξ * (1 + p)^k`. -/
@[scoped simp]
theorem specializeAt_one_add_X {p : ℕ} [Fact p.Prime] (pt : WeightCharacterPoint p) :
    specializeAt pt (1 + PowerSeries.X) =
      (pt.twistUnit : ℤ_[p]) * (1 + (p : ℤ_[p])) ^ pt.weight := by
  rw [map_add]
  rw [map_one]
  rw [specializeAt_X]
  exact one_add_evalCoord pt

/-- **Group-Like Power Law on `(1 + X)^n`**: `φ_{pt}((1 + X)^n) = (ξ * (1 + p)^k)^n`. -/
@[scoped simp]
theorem specializeAt_one_add_X_pow {p : ℕ} [Fact p.Prime]
    (pt : WeightCharacterPoint p) (n : ℕ) :
    specializeAt pt ((1 + PowerSeries.X) ^ n) =
      ((pt.twistUnit : ℤ_[p]) * (1 + (p : ℤ_[p])) ^ pt.weight) ^ n := by
  rw [map_pow]
  rw [specializeAt_one_add_X]

/-- Expanded character-times-weight form `φ_{pt}((1 + X)^n) = ξ^n * (1 + p)^(k * n)`. -/
theorem specializeAt_one_add_X_pow_mul {p : ℕ} [Fact p.Prime]
    (pt : WeightCharacterPoint p) (n : ℕ) :
    specializeAt pt ((1 + PowerSeries.X) ^ n) =
      (pt.twistUnit : ℤ_[p]) ^ n * (1 + (p : ℤ_[p])) ^ (pt.weight * n) := by
  rw [specializeAt_one_add_X_pow]
  rw [mul_pow]
  rw [← pow_mul]

/-- Untwisted weight-`k` specialization on `1 + X` evaluates to `(1 + p)^k`. -/
@[scoped simp]
theorem specializeAt_untwistedWeightPoint_one_add_X (p : ℕ) [Fact p.Prime] (k : ℕ) :
    specializeAt (untwistedWeightPoint p k) (1 + PowerSeries.X) =
      (1 + (p : ℤ_[p])) ^ k := by
  rw [specializeAt_one_add_X]
  rw [twistUnit_untwistedWeightPoint]
  rw [weight_untwistedWeightPoint]
  rw [Units.val_one]
  rw [one_mul]

/-- Untwisted weight-`k` specialization on `(1 + X)^n` evaluates to `(1 + p)^(k * n)`. -/
@[scoped simp]
theorem specializeAt_untwistedWeightPoint_one_add_X_pow (p : ℕ) [Fact p.Prime] (k n : ℕ) :
    specializeAt (untwistedWeightPoint p k) ((1 + PowerSeries.X) ^ n) =
      (1 + (p : ℤ_[p])) ^ (k * n) := by
  rw [specializeAt_one_add_X_pow_mul]
  rw [twistUnit_untwistedWeightPoint]
  rw [weight_untwistedWeightPoint]
  rw [Units.val_one]
  rw [one_pow]
  rw [one_mul]

/-- Principal-shifted specialization `(k, (1 + p)^r)` on `1 + X` evaluates to `(1 + p)^(r + k)`. -/
@[scoped simp]
theorem specializeAt_principalShiftPoint_one_add_X (p : ℕ) [Fact p.Prime] (k r : ℕ) :
    specializeAt (principalShiftPoint p k r) (1 + PowerSeries.X) =
      (1 + (p : ℤ_[p])) ^ (r + k) := by
  rw [specializeAt_one_add_X]
  rw [val_twistUnit_principalShiftPoint]
  rw [weight_principalShiftPoint]
  rw [← pow_add]

/-- Weight-zero principal twist `(0, (1 + p)^s)` on `1 + X` evaluates to `(1 + p)^s`. -/
@[scoped simp]
theorem specializeAt_weightZeroPrincipalPoint_one_add_X (p : ℕ) [Fact p.Prime] (s : ℕ) :
    specializeAt (weightZeroPrincipalPoint p s) (1 + PowerSeries.X) =
      (1 + (p : ℤ_[p])) ^ s := by
  rw [specializeAt_one_add_X]
  rw [val_twistUnit_weightZeroPrincipalPoint]
  rw [weight_weightZeroPrincipalPoint]
  rw [pow_zero]
  rw [mul_one]

/-- Multiplicativity of `specializeAt · (1 + X)` with respect to `mulPoint`. -/
theorem specializeAt_mulPoint_one_add_X {p : ℕ} [Fact p.Prime]
    (pt₁ pt₂ : WeightCharacterPoint p) :
    specializeAt (mulPoint pt₁ pt₂) (1 + PowerSeries.X) =
      specializeAt pt₁ (1 + PowerSeries.X) * specializeAt pt₂ (1 + PowerSeries.X) := by
  rw [specializeAt_one_add_X]
  rw [specializeAt_one_add_X]
  rw [specializeAt_one_add_X]
  rw [weight_mulPoint]
  rw [twistUnit_mulPoint]
  rw [Units.val_mul]
  rw [pow_add]
  ring

/-- Convergence series expansion: `∑ n, coeff n F * (evalCoord pt)^n` converges in `ℤ_[p]` to
`specializeAt pt F`. -/
theorem hasSum_coeff_mul_evalCoord_pow {p : ℕ} [Fact p.Prime]
    (pt : WeightCharacterPoint p) (F : PowerSeries ℤ_[p]) :
    HasSum (fun n : ℕ => PowerSeries.coeff n F * evalCoord pt ^ n) (specializeAt pt F) := by
  rw [specializeAt]
  have hsum := PowerSeries.hasSum_aeval (hasEval_evalCoord pt) F
  simpa only [smul_eq_mul] using hsum

/-- At the augmentation point `untwistedWeightPoint p 0 = (0, 1)`, `specializeAt` coincides with
the constant-coefficient augmentation homomorphism `PowerSeries.constantCoeff`. -/
@[scoped simp]
theorem specializeAt_untwistedWeightPoint_zero (p : ℕ) [Fact p.Prime]
    (F : PowerSeries ℤ_[p]) :
    specializeAt (untwistedWeightPoint p 0) F = PowerSeries.constantCoeff F := by
  have hdecomp := PowerSeries.sub_const_eq_X_mul_shift F
  have happly := congrArg (specializeAt (untwistedWeightPoint p 0)) hdecomp
  rw [map_sub] at happly
  rw [specializeAt_C] at happly
  rw [map_mul] at happly
  rw [specializeAt_X] at happly
  rw [evalCoord_untwistedWeightPoint_zero] at happly
  rw [zero_mul] at happly
  exact sub_eq_zero.mp happly

/-- On polynomials `P : Polynomial ℤ_[p]` coerced into `PowerSeries ℤ_[p]`, `specializeAt pt`
agrees with `Polynomial.aeval (evalCoord pt)`. -/
theorem specializeAt_coe_polynomial {p : ℕ} [Fact p.Prime]
    (pt : WeightCharacterPoint p) (P : Polynomial ℤ_[p]) :
    specializeAt pt (P : PowerSeries ℤ_[p]) = Polynomial.aeval (evalCoord pt) P := by
  rw [PowerSeries.algHom_coe_eq_aeval]
  rw [specializeAt_X]

/-- Naturality of `specializeAt` on `ℤ_[p]`-polynomial substitutions `P(G)` in `PowerSeries ℤ_[p]`.
-/
theorem specializeAt_polynomial_aeval {p : ℕ} [Fact p.Prime]
    (pt : WeightCharacterPoint p) (P : Polynomial ℤ_[p]) (G : PowerSeries ℤ_[p]) :
    specializeAt pt (Polynomial.aeval G P) = Polynomial.aeval (specializeAt pt G) P := by
  have hcomp :
      (specializeAt pt).comp (Polynomial.aeval G) =
        Polynomial.aeval (specializeAt pt G) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply]
    rw [Polynomial.aeval_X]
    rw [Polynomial.aeval_X]
  exact DFunLike.congr_fun hcomp P

/-- Naturality of `specializeAt` on integer Siegel polynomials `P ∈ ℤ[T]` evaluated at any formal
series `G ∈ PowerSeries ℤ_[p]` (such as a local diamond monomial `ζ^w (1 + X)^e`). -/
theorem specializeAt_int_polynomial {p : ℕ} [Fact p.Prime]
    (pt : WeightCharacterPoint p) (P : Polynomial ℤ) (G : PowerSeries ℤ_[p]) :
    specializeAt pt (Polynomial.aeval G P) = Polynomial.aeval (specializeAt pt G) P := by
  let φZ : PowerSeries ℤ_[p] →ₐ[ℤ] ℤ_[p] := (specializeAt pt).restrictScalars ℤ
  have hcomp : φZ.comp (Polynomial.aeval G) = Polynomial.aeval (specializeAt pt G) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply]
    rw [Polynomial.aeval_X]
    rw [Polynomial.aeval_X]
    rfl
  exact DFunLike.congr_fun hcomp P

/-! ### 5. Iwasawa Unit Reflection and Maximal-Ideal Persistence -/

/-- Exact augmentation remainder divisibility: `evalCoord pt` divides the difference between
`specializeAt pt F` and `PowerSeries.constantCoeff F` in `ℤ_[p]`. -/
theorem evalCoord_dvd_specializeAt_sub_constantCoeff {p : ℕ} [Fact p.Prime]
    (pt : WeightCharacterPoint p) (F : PowerSeries ℤ_[p]) :
    evalCoord pt ∣ (specializeAt pt F - PowerSeries.constantCoeff F) := by
  let shiftSeries : PowerSeries ℤ_[p] :=
    PowerSeries.mk fun n => PowerSeries.coeff (n + 1) F
  have hdecomp : F - PowerSeries.C (PowerSeries.constantCoeff F) =
      PowerSeries.X * shiftSeries :=
    PowerSeries.sub_const_eq_X_mul_shift F
  have happly := congrArg (specializeAt pt) hdecomp
  rw [map_sub] at happly
  rw [specializeAt_C] at happly
  rw [map_mul] at happly
  rw [specializeAt_X] at happly
  exact ⟨specializeAt pt shiftSeries, happly⟩

/-- Every arithmetic specialization `specializeAt pt F` is congruent modulo `p` to the constant
coefficient `PowerSeries.constantCoeff F`. -/
theorem padic_p_dvd_specializeAt_sub_constantCoeff {p : ℕ} [Fact p.Prime]
    (pt : WeightCharacterPoint p) (F : PowerSeries ℤ_[p]) :
    (p : ℤ_[p]) ∣ (specializeAt pt F - PowerSeries.constantCoeff F) :=
  dvd_trans pt.valid_twist (evalCoord_dvd_specializeAt_sub_constantCoeff pt F)

/-- Two specializations of the same Iwasawa series `F` at arbitrary weight-character points `pt₁`
and `pt₂` are congruent modulo `p`. -/
theorem padic_p_dvd_specializeAt_sub_specializeAt {p : ℕ} [Fact p.Prime]
    (pt₁ pt₂ : WeightCharacterPoint p) (F : PowerSeries ℤ_[p]) :
    (p : ℤ_[p]) ∣ (specializeAt pt₁ F - specializeAt pt₂ F) := by
  have h₁ : (p : ℤ_[p]) ∣ (specializeAt pt₁ F - PowerSeries.constantCoeff F) :=
    padic_p_dvd_specializeAt_sub_constantCoeff pt₁ F
  have h₂ : (p : ℤ_[p]) ∣ (specializeAt pt₂ F - PowerSeries.constantCoeff F) :=
    padic_p_dvd_specializeAt_sub_constantCoeff pt₂ F
  have hdiff : (p : ℤ_[p]) ∣
      ((specializeAt pt₁ F - PowerSeries.constantCoeff F) -
        (specializeAt pt₂ F - PowerSeries.constantCoeff F)) :=
    dvd_sub h₁ h₂
  rwa [sub_sub_sub_cancel_right] at hdiff

/-- Divisibility by `p` is invariant between `specializeAt pt F` and `PowerSeries.constantCoeff F`.
-/
theorem padic_p_dvd_specializeAt_iff_dvd_constantCoeff {p : ℕ} [Fact p.Prime]
    (pt : WeightCharacterPoint p) (F : PowerSeries ℤ_[p]) :
    (p : ℤ_[p]) ∣ specializeAt pt F ↔ (p : ℤ_[p]) ∣ PowerSeries.constantCoeff F := by
  rw [dvd_padicInt_iff_not_isUnit]
  rw [dvd_padicInt_iff_not_isUnit]
  exact not_congr (isUnit_iff_of_dvd_sub (padic_p_dvd_specializeAt_sub_constantCoeff pt F))

/-- **Iwasawa Unit Reflection**: a formal power series `F ∈ PowerSeries ℤ_[p]` is an invertible
Iwasawa unit if and only if its arithmetic specialization `specializeAt pt F` at `pt` is a `p`-adic
unit in `ℤ_[p]`. -/
theorem isUnit_iff_isUnit_specializeAt {p : ℕ} [Fact p.Prime]
    (pt : WeightCharacterPoint p) (F : PowerSeries ℤ_[p]) :
    IsUnit F ↔ IsUnit (specializeAt pt F) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  exact (isUnit_iff_of_dvd_sub (padic_p_dvd_specializeAt_sub_constantCoeff pt F)).symm

/-- **Uniform Unit Persistence Across Weight Space**: `specializeAt pt₁ F` is a unit in `ℤ_[p]` if
and only if `specializeAt pt₂ F` is a unit in `ℤ_[p]`. -/
theorem isUnit_specializeAt_iff_isUnit_specializeAt {p : ℕ} [Fact p.Prime]
    (pt₁ pt₂ : WeightCharacterPoint p) (F : PowerSeries ℤ_[p]) :
    IsUnit (specializeAt pt₁ F) ↔ IsUnit (specializeAt pt₂ F) := by
  rw [← isUnit_iff_isUnit_specializeAt pt₁ F]
  rw [← isUnit_iff_isUnit_specializeAt pt₂ F]

/-- Non-invertibility of `F` in the Iwasawa algebra `PowerSeries ℤ_[p]` is equivalent to
`p ∣ specializeAt pt F` at any weight-character point `pt`. -/
theorem not_isUnit_iff_padic_p_dvd_specializeAt {p : ℕ} [Fact p.Prime]
    (pt : WeightCharacterPoint p) (F : PowerSeries ℤ_[p]) :
    ¬ IsUnit F ↔ (p : ℤ_[p]) ∣ specializeAt pt F := by
  rw [isUnit_iff_isUnit_specializeAt pt F]
  exact (dvd_padicInt_iff_not_isUnit (specializeAt pt F)).symm

/-- Explicit inverse specialization: for `F ∈ PowerSeries ℤ_[p]` whose constant coefficient equals
`u : ℤ_[p]ˣ`, specializing `PowerSeries.invOfUnit F u` yields the multiplicative inverse of
`specializeAt pt F` in `ℤ_[p]`. -/
theorem specializeAt_mul_invOfUnit {p : ℕ} [Fact p.Prime]
    (pt : WeightCharacterPoint p) (F : PowerSeries ℤ_[p]) (u : ℤ_[p]ˣ)
    (hu : PowerSeries.constantCoeff F = u) :
    specializeAt pt F * specializeAt pt (PowerSeries.invOfUnit F u) = 1 := by
  rw [← map_mul]
  rw [PowerSeries.mul_invOfUnit F u hu]
  exact map_one (specializeAt pt)

/-! ### 6. Weierstrass Linear Division and Higher Kummer Weight-Shift Congruences -/

/-- **Specialization Kernel Criterion**: a formal series `F ∈ PowerSeries ℤ_[p]` vanishes under
`specializeAt pt` if and only if it is divisible by the linear Weierstrass polynomial
`X - C (evalCoord pt)`. -/
theorem X_sub_C_evalCoord_dvd_iff {p : ℕ} [Fact p.Prime]
    (pt : WeightCharacterPoint p) (F : PowerSeries ℤ_[p]) :
    (PowerSeries.X - PowerSeries.C (evalCoord pt)) ∣ F ↔ specializeAt pt F = 0 :=
  PadicInt.X_sub_C_dvd_iff_aeval_eq_zero pt.valid_twist F

/-- **Exact Lipschitz Difference Divisibility**: for any two weight-character points `pt₁, pt₂` and
every `F ∈ PowerSeries ℤ_[p]`, `evalCoord pt₁ - evalCoord pt₂` divides
`specializeAt pt₁ F - specializeAt pt₂ F` in `ℤ_[p]`. -/
theorem evalCoord_sub_dvd_specializeAt_sub {p : ℕ} [Fact p.Prime]
    (pt₁ pt₂ : WeightCharacterPoint p) (F : PowerSeries ℤ_[p]) :
    (evalCoord pt₁ - evalCoord pt₂) ∣ (specializeAt pt₁ F - specializeAt pt₂ F) := by
  let q₂ : PowerSeries ℤ_[p] := PowerSeries.divXSubC (hasEval_evalCoord pt₂) F
  have hdiv :
      (PowerSeries.X - PowerSeries.C (evalCoord pt₂)) * q₂ +
        PowerSeries.C (specializeAt pt₂ F) = F :=
    PadicInt.X_sub_C_mul_divXSubC_add_C_aeval pt₂.valid_twist F
  have happly := congrArg (specializeAt pt₁) hdiv
  rw [map_add] at happly
  rw [map_mul] at happly
  rw [map_sub] at happly
  rw [specializeAt_X] at happly
  rw [specializeAt_C] at happly
  rw [specializeAt_C] at happly
  refine ⟨specializeAt pt₁ q₂, ?_⟩
  linear_combination -happly

/-- **Binomial `p`-Power Congruence Lifting**: whenever `p^(m + 1) ∣ (x - 1)` in `ℤ_[p]`, raising
`x` to the `p`-th power gains a factor of `p`, giving `p^(m + 2) ∣ (x^p - 1)`. -/
theorem dvd_pow_prime_sub_one_of_dvd_sub_one {p : ℕ} [Fact p.Prime] {m : ℕ} {x : ℤ_[p]}
    (hx : (p : ℤ_[p]) ^ (m + 1) ∣ (x - 1)) :
    (p : ℤ_[p]) ^ (m + 2) ∣ (x ^ p - 1) := by
  rcases hx with ⟨y, hy⟩
  let a : ℤ_[p] := (p : ℤ_[p]) ^ (m + 1) * y
  have hx_eq : x = a + 1 := eq_add_of_sub_eq hy
  rw [hx_eq]
  rw [add_pow a 1 p]
  rw [Finset.sum_range_succ']
  rw [pow_zero]
  rw [Nat.sub_zero]
  rw [one_pow]
  rw [Nat.choose_zero_right]
  rw [Nat.cast_one]
  rw [mul_one]
  rw [mul_one]
  rw [add_sub_cancel_right]
  apply Finset.dvd_sum
  intro i _hi
  rcases i with _ | i'
  · rw [pow_one]
    rw [one_pow]
    rw [mul_one]
    rw [Nat.choose_one_right]
    refine ⟨y, ?_⟩
    dsimp only [a]
    ring
  · rw [one_pow]
    rw [mul_one]
    have ha_pow :
        a ^ (i' + 2) = (p : ℤ_[p]) ^ ((m + 1) * (i' + 2)) * y ^ (i' + 2) := by
      dsimp only [a]
      rw [mul_pow]
      rw [← pow_mul]
    rw [ha_pow]
    have hexp : m + 2 ≤ (m + 1) * (i' + 2) := by
      have htwo : 2 ≤ i' + 2 := Nat.le_add_left 2 i'
      have hmul : (m + 1) * 2 ≤ (m + 1) * (i' + 2) := Nat.mul_le_mul_left (m + 1) htwo
      have hbase : m + 2 ≤ (m + 1) * 2 := by
        omega
      exact le_trans hbase hmul
    have hp_dvd : (p : ℤ_[p]) ^ (m + 2) ∣ (p : ℤ_[p]) ^ ((m + 1) * (i' + 2)) :=
      pow_dvd_pow (p : ℤ_[p]) hexp
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd (y ^ (i' + 2))) _

/-- **Higher Binomial `p`-Power Divisibility**: for all `m, d ∈ ℕ`, `(p : ℤ_[p]) ^ (m + 1)` divides
`(1 + p)^(p^m * d) - 1` in `ℤ_[p]`. -/
theorem dvd_pow_sub_one_of_pow_p (p : ℕ) [Fact p.Prime] (m d : ℕ) :
    (p : ℤ_[p]) ^ (m + 1) ∣ ((1 + (p : ℤ_[p])) ^ (p ^ m * d) - 1) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    rw [pow_one]
    rw [pow_zero]
    rw [one_mul]
    exact dvd_one_add_p_pow_sub_one p d
  | succ m ih =>
    have hexp : p ^ (m + 1) * d = (p ^ m * d) * p := by
      rw [pow_succ]
      ring
    rw [hexp]
    rw [pow_mul]
    exact dvd_pow_prime_sub_one_of_dvd_sub_one ih

/-- Shifting the weight of an arbitrary pro-`p` twisted point by `p^m * d` changes `evalCoord` by
a multiple of `p^(m + 1)`. -/
theorem dvd_evalCoord_mkOfProPTwist_shift_sub {p : ℕ} [Fact p.Prime]
    (m d k : ℕ) (u : ℤ_[p]ˣ) (hu : (p : ℤ_[p]) ∣ ((u : ℤ_[p]) - 1)) :
    (p : ℤ_[p]) ^ (m + 1) ∣
      (evalCoord (mkOfProPTwist (k + p ^ m * d) u hu) -
        evalCoord (mkOfProPTwist k u hu)) := by
  have hdiff :
      evalCoord (mkOfProPTwist (k + p ^ m * d) u hu) -
          evalCoord (mkOfProPTwist k u hu) =
        (u : ℤ_[p]) * (1 + (p : ℤ_[p])) ^ k *
          ((1 + (p : ℤ_[p])) ^ (p ^ m * d) - 1) := by
    rw [evalCoord]
    rw [evalCoord]
    rw [weight_mkOfProPTwist]
    rw [weight_mkOfProPTwist]
    rw [twistUnit_mkOfProPTwist]
    rw [twistUnit_mkOfProPTwist]
    rw [pow_add]
    ring
  rw [hdiff]
  exact dvd_mul_of_dvd_right (dvd_pow_sub_one_of_pow_p p m d) _

/-- Shifting classical untwisted weights `k ↦ k + p^m * d` changes `evalCoord` by a multiple of
`p^(m + 1)`. -/
theorem dvd_evalCoord_untwisted_shift_sub (p : ℕ) [Fact p.Prime] (m d k : ℕ) :
    (p : ℤ_[p]) ^ (m + 1) ∣
      (evalCoord (untwistedWeightPoint p (k + p ^ m * d)) -
        evalCoord (untwistedWeightPoint p k)) := by
  have hdiff :
      evalCoord (untwistedWeightPoint p (k + p ^ m * d)) -
          evalCoord (untwistedWeightPoint p k) =
        (1 + (p : ℤ_[p])) ^ k * ((1 + (p : ℤ_[p])) ^ (p ^ m * d) - 1) := by
    rw [evalCoord_untwistedWeightPoint]
    rw [evalCoord_untwistedWeightPoint]
    rw [pow_add]
    ring
  rw [hdiff]
  exact dvd_mul_of_dvd_right (dvd_pow_sub_one_of_pow_p p m d) _

/-- **Higher Kummer Weight-Shift Congruence**: for every `m, d, k ∈ ℕ` and every formal Iwasawa
series `F ∈ PowerSeries ℤ_[p]`, `(p : ℤ_[p]) ^ (m + 1)` divides the specialized difference
`φ_{pt_{k + p^m d}}(F) - φ_{pt_k}(F)`. -/
theorem kummer_weight_congruence (p : ℕ) [Fact p.Prime] (m d k : ℕ)
    (F : PowerSeries ℤ_[p]) :
    (p : ℤ_[p]) ^ (m + 1) ∣
      (specializeAt (untwistedWeightPoint p (k + p ^ m * d)) F -
        specializeAt (untwistedWeightPoint p k) F) :=
  dvd_trans
    (dvd_evalCoord_untwisted_shift_sub p m d k)
    (evalCoord_sub_dvd_specializeAt_sub
      (untwistedWeightPoint p (k + p ^ m * d))
      (untwistedWeightPoint p k) F)

/-- **Twisted Higher Kummer Weight-Shift Congruence**: for any pro-`p` twist `u ∈ ℤ_[p]ˣ`
(`p ∣ (u - 1)`), shifting weight by `p^m * d` preserves `specializeAt · F` modulo `p^(m + 1)`. -/
theorem kummer_twist_weight_congruence {p : ℕ} [Fact p.Prime] (m d k : ℕ)
    (u : ℤ_[p]ˣ) (hu : (p : ℤ_[p]) ∣ ((u : ℤ_[p]) - 1))
    (F : PowerSeries ℤ_[p]) :
    (p : ℤ_[p]) ^ (m + 1) ∣
      (specializeAt (mkOfProPTwist (k + p ^ m * d) u hu) F -
        specializeAt (mkOfProPTwist k u hu) F) :=
  dvd_trans
    (dvd_evalCoord_mkOfProPTwist_shift_sub m d k u hu)
    (evalCoord_sub_dvd_specializeAt_sub
      (mkOfProPTwist (k + p ^ m * d) u hu)
      (mkOfProPTwist k u hu) F)

/-- **Simultaneous Weight-and-Character Kummer Congruence**: shifting both classical weight
`k ↦ k + p^m * d₁` and principal character exponent `r ↦ r + p^m * d₂` in `principalShiftPoint`
preserves `specializeAt · F` modulo `p^(m + 1)`. -/
theorem kummer_principalShift_congruence (p : ℕ) [Fact p.Prime] (m d₁ d₂ k r : ℕ)
    (F : PowerSeries ℤ_[p]) :
    (p : ℤ_[p]) ^ (m + 1) ∣
      (specializeAt (principalShiftPoint p (k + p ^ m * d₁) (r + p ^ m * d₂)) F -
        specializeAt (principalShiftPoint p k r) F) := by
  have hcoord :
      evalCoord (principalShiftPoint p (k + p ^ m * d₁) (r + p ^ m * d₂)) -
          evalCoord (principalShiftPoint p k r) =
        (1 + (p : ℤ_[p])) ^ (r + k) *
          ((1 + (p : ℤ_[p])) ^ (p ^ m * (d₂ + d₁)) - 1) := by
    rw [evalCoord_principalShiftPoint]
    rw [evalCoord_principalShiftPoint]
    have hexp :
        (r + p ^ m * d₂) + (k + p ^ m * d₁) = (r + k) + p ^ m * (d₂ + d₁) := by
      ring
    rw [hexp]
    rw [pow_add]
    ring
  have hdvd_coord :
      (p : ℤ_[p]) ^ (m + 1) ∣
        (evalCoord (principalShiftPoint p (k + p ^ m * d₁) (r + p ^ m * d₂)) -
          evalCoord (principalShiftPoint p k r)) := by
    rw [hcoord]
    exact dvd_mul_of_dvd_right (dvd_pow_sub_one_of_pow_p p m (d₂ + d₁)) _
  exact dvd_trans hdvd_coord
    (evalCoord_sub_dvd_specializeAt_sub
      (principalShiftPoint p (k + p ^ m * d₁) (r + p ^ m * d₂))
      (principalShiftPoint p k r) F)

/-! ### 7. Isolated-Weight Zero Sharpness and Kummer Valuation Exactness -/

/-- The linear formal Iwasawa series `X - C ((1 + p)^k - 1) ∈ PowerSeries ℤ_[p]` engineered to
vanish at the single untwisted classical weight `k`. -/
noncomputable def weightZeroLinearSeries (p : ℕ) [Fact p.Prime] (k : ℕ) :
    PowerSeries ℤ_[p] :=
  PowerSeries.X - PowerSeries.C ((1 + (p : ℤ_[p])) ^ k - 1)

/-- `weightZeroLinearSeries p k` evaluates under `untwistedWeightPoint p k₁` to
`(1 + p)^{k₁} - (1 + p)^k`. -/
@[scoped simp]
theorem specializeAt_untwisted_weightZeroLinearSeries (p : ℕ) [Fact p.Prime] (k₁ k : ℕ) :
    specializeAt (untwistedWeightPoint p k₁) (weightZeroLinearSeries p k) =
      (1 + (p : ℤ_[p])) ^ k₁ - (1 + (p : ℤ_[p])) ^ k := by
  rw [weightZeroLinearSeries]
  rw [map_sub]
  rw [specializeAt_X]
  rw [specializeAt_C]
  rw [evalCoord_untwistedWeightPoint]
  ring

/-- `weightZeroLinearSeries p k` vanishes identically at its target classical weight `k`. -/
@[scoped simp]
theorem specializeAt_untwisted_weightZeroLinearSeries_self (p : ℕ) [Fact p.Prime] (k : ℕ) :
    specializeAt (untwistedWeightPoint p k) (weightZeroLinearSeries p k) = 0 := by
  rw [specializeAt_untwisted_weightZeroLinearSeries]
  exact sub_self _

/-- At every classical weight `k₁ ≠ k`, `weightZeroLinearSeries p k` has nonzero specialization in
`ℤ_[p]`. -/
theorem specializeAt_untwisted_weightZeroLinearSeries_ne_zero (p : ℕ) [Fact p.Prime]
    {k₁ k : ℕ} (hne : k₁ ≠ k) :
    specializeAt (untwistedWeightPoint p k₁) (weightZeroLinearSeries p k) ≠ 0 := by
  rw [specializeAt_untwisted_weightZeroLinearSeries]
  intro hsub
  have hpow : (1 + (p : ℤ_[p])) ^ k₁ = (1 + (p : ℤ_[p])) ^ k := sub_eq_zero.mp hsub
  exact hne ((one_add_padic_p_pow_inj p).mp hpow)

/-- For every `k : ℕ`, `weightZeroLinearSeries p k` is a nonzero element of `PowerSeries ℤ_[p]`. -/
theorem weightZeroLinearSeries_ne_zero (p : ℕ) [Fact p.Prime] (k : ℕ) :
    weightZeroLinearSeries p k ≠ 0 := by
  intro hzero
  have hspec :
      specializeAt (untwistedWeightPoint p (k + 1)) (weightZeroLinearSeries p k) = 0 := by
    rw [hzero]
    exact map_zero _
  exact specializeAt_untwisted_weightZeroLinearSeries_ne_zero p (Nat.succ_ne_self k) hspec

/-- Exact weight-`1` evaluation of `F₂(X) = X - C ((1 + p)^2 - 1)`:
`φ_{pt_1}(F₂) = -p * (1 + p)`. -/
theorem specializeAt_untwisted_one_weight_two_linear (p : ℕ) [Fact p.Prime] :
    specializeAt (untwistedWeightPoint p 1)
        (PowerSeries.X - PowerSeries.C ((1 + (p : ℤ_[p])) ^ 2 - 1)) =
      -(p : ℤ_[p]) * (1 + (p : ℤ_[p])) := by
  rw [map_sub]
  rw [specializeAt_X]
  rw [specializeAt_C]
  rw [evalCoord_untwistedWeightPoint]
  ring

/-- **Isolated-Weight Zero Sharpness**: a single classical weight specialization cannot detect
global non-vanishing in `PowerSeries ℤ_[p]`. Specifically, for
`F₂ := X - C ((1 + p)^2 - 1)`, `φ_{pt_2}(F₂) = 0` at weight `2`, whereas `φ_{pt_1}(F₂) ≠ 0` at
weight `1`. -/
theorem isolated_weight_zero_counterexample (p : ℕ) [Fact p.Prime] :
    let F₂ : PowerSeries ℤ_[p] :=
      PowerSeries.X - PowerSeries.C ((1 + (p : ℤ_[p])) ^ 2 - 1)
    specializeAt (untwistedWeightPoint p 2) F₂ = 0 ∧
      specializeAt (untwistedWeightPoint p 1) F₂ ≠ 0 := by
  dsimp only
  constructor
  · rw [map_sub]
    rw [specializeAt_X]
    rw [specializeAt_C]
    rw [evalCoord_untwistedWeightPoint]
    exact sub_self _
  · rw [specializeAt_untwisted_one_weight_two_linear]
    have hp_ne : -(p : ℤ_[p]) ≠ 0 :=
      neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hu_ne : (1 + (p : ℤ_[p])) ≠ 0 := (isUnit_one_add_padic_p p).ne_zero
    exact mul_ne_zero hp_ne hu_ne

/-- **Sharpness of the `m = 0` Kummer Modulus**: for `F₂ = X - C ((1 + p)^2 - 1)`,
the weight-step difference `φ_{pt_2}(F₂) - φ_{pt_1}(F₂)` is divisible by `p^1` (by
`kummer_weight_congruence p 0 1 1 F₂`) yet is NOT divisible by `p^2` in `ℤ_[p]`. -/
theorem not_sq_dvd_kummer_step_weight_one (p : ℕ) [Fact p.Prime] :
    let F₂ : PowerSeries ℤ_[p] :=
      PowerSeries.X - PowerSeries.C ((1 + (p : ℤ_[p])) ^ 2 - 1)
    ¬ ((p : ℤ_[p]) ^ 2 ∣
      (specializeAt (untwistedWeightPoint p 2) F₂ -
        specializeAt (untwistedWeightPoint p 1) F₂)) := by
  dsimp only
  obtain ⟨h2, _⟩ := isolated_weight_zero_counterexample p
  rw [h2]
  rw [specializeAt_untwisted_one_weight_two_linear]
  rintro ⟨q, hq⟩
  have heq : (p : ℤ_[p]) * (1 + (p : ℤ_[p])) = (p : ℤ_[p]) * ((p : ℤ_[p]) * q) := by
    linear_combination hq
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hcancel : 1 + (p : ℤ_[p]) = (p : ℤ_[p]) * q := mul_left_cancel₀ hp_ne heq
  have hdvd : (p : ℤ_[p]) ∣ (1 + (p : ℤ_[p])) := ⟨q, hcancel⟩
  exact (isUnit_padicInt_iff_not_dvd (1 + (p : ℤ_[p]))).mp (isUnit_one_add_padic_p p) hdvd

/-- Odd-prime binomial lifting of exact `p`-adic valuation: if `2 < p` and
`x - 1 = p^(m + 1) * u` with `u ∈ ℤ_[p]ˣ`, then `x^p - 1 = p^(m + 2) * v` for a unit `v ∈ ℤ_[p]ˣ`.
-/
private lemma exists_pow_prime_sub_one_eq_mul_isUnit_of_two_lt {p : ℕ} [Fact p.Prime]
    (hp_odd : 2 < p) {m : ℕ} {x u : ℤ_[p]} (hu : IsUnit u)
    (hx : x - 1 = (p : ℤ_[p]) ^ (m + 1) * u) :
    ∃ v : ℤ_[p], IsUnit v ∧ x ^ p - 1 = (p : ℤ_[p]) ^ (m + 2) * v := by
  let a : ℤ_[p] := (p : ℤ_[p]) ^ (m + 1) * u
  let term : ℕ → ℤ_[p] := fun j => a ^ j * 1 ^ (p - j) * (p.choose j : ℤ_[p])
  have hx_eq : x = a + 1 := eq_add_of_sub_eq hx
  let q : ℕ := p - 2
  have hp_split : p + 1 = q + 3 := by
    omega
  have hexpand :
      x ^ p - 1 =
        (∑ i ∈ Finset.range q, term (i + 3)) + term 2 + term 1 := by
    rw [hx_eq]
    rw [add_pow a 1 p]
    change (∑ j ∈ Finset.range (p + 1), term j) - 1 = _
    rw [hp_split]
    rw [Finset.sum_range_succ']
    rw [Finset.sum_range_succ']
    rw [Finset.sum_range_succ']
    have ht0 : term 0 = 1 := by
      dsimp only [term]
      rw [pow_zero]
      rw [Nat.sub_zero]
      rw [one_pow]
      rw [Nat.choose_zero_right]
      rw [Nat.cast_one]
      ring
    rw [ht0]
    ring
  have ht1 : term 1 = (p : ℤ_[p]) ^ (m + 2) * u := by
    dsimp only [term, a]
    rw [pow_one]
    rw [one_pow]
    rw [Nat.choose_one_right]
    ring
  have hchoose2_nat : p ∣ p.choose 2 :=
    Nat.Prime.dvd_choose_self (Fact.out : p.Prime) (by omega) hp_odd
  have hchoose2 : (p : ℤ_[p]) ∣ (p.choose 2 : ℤ_[p]) :=
    Nat.cast_dvd_cast hchoose2_nat
  have ht2_dvd : (p : ℤ_[p]) ^ (m + 3) ∣ term 2 := by
    rcases hchoose2 with ⟨c₂, hc₂⟩
    dsimp only [term, a]
    rw [one_pow]
    rw [hc₂]
    have hexp2 : m + 3 ≤ 2 * m + 3 := by
      omega
    have hrew :
        ((p : ℤ_[p]) ^ (m + 1) * u) ^ 2 * 1 * ((p : ℤ_[p]) * c₂) =
          (p : ℤ_[p]) ^ (2 * m + 3) * (u ^ 2 * c₂) := by
      ring
    rw [hrew]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ_[p]) hexp2) (u ^ 2 * c₂)
  have htail_dvd : (p : ℤ_[p]) ^ (m + 3) ∣ ∑ i ∈ Finset.range q, term (i + 3) := by
    apply Finset.dvd_sum
    intro i _hi
    dsimp only [term, a]
    rw [one_pow]
    rw [mul_one]
    have ha3 :
        ((p : ℤ_[p]) ^ (m + 1) * u) ^ (i + 3) =
          (p : ℤ_[p]) ^ ((m + 1) * (i + 3)) * u ^ (i + 3) := by
      rw [mul_pow]
      rw [← pow_mul]
    rw [ha3]
    have hexp3 : m + 3 ≤ (m + 1) * (i + 3) := by
      have hthree : 3 ≤ i + 3 := Nat.le_add_left 3 i
      have hmul : (m + 1) * 3 ≤ (m + 1) * (i + 3) := Nat.mul_le_mul_left (m + 1) hthree
      have hbase : m + 3 ≤ (m + 1) * 3 := by
        omega
      exact le_trans hbase hmul
    have hp_pow : (p : ℤ_[p]) ^ (m + 3) ∣ (p : ℤ_[p]) ^ ((m + 1) * (i + 3)) :=
      pow_dvd_pow (p : ℤ_[p]) hexp3
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_pow (u ^ (i + 3))) _
  obtain ⟨z, hz⟩ := dvd_add htail_dvd ht2_dvd
  refine ⟨u + (p : ℤ_[p]) * z, ?_, ?_⟩
  · have hsub : (p : ℤ_[p]) ∣ ((u + (p : ℤ_[p]) * z) - u) := by
      refine ⟨z, ?_⟩
      ring
    exact (isUnit_iff_of_dvd_sub hsub).mpr hu
  · rw [hexpand]
    rw [add_assoc _ (term 2) (term 1)]
    have hsum12 :
        (∑ i ∈ Finset.range q, term (i + 3)) + (term 2 + term 1) =
          ((∑ i ∈ Finset.range q, term (i + 3)) + term 2) + term 1 := by
      ring
    rw [hsum12]
    rw [hz]
    rw [ht1]
    ring

/-- **Exact Odd-Prime Kummer Unit Factorization**: for every odd prime `p > 2` and `m : ℕ`,
`(1 + p)^(p^m) - 1 = p^(m + 1) * u_m` for a `p`-adic unit `u_m ∈ ℤ_[p]`. -/
theorem exists_one_add_p_pow_p_pow_sub_one_eq_mul_isUnit {p : ℕ} [Fact p.Prime]
    (hp_odd : 2 < p) (m : ℕ) :
    ∃ u : ℤ_[p], IsUnit u ∧
      (1 + (p : ℤ_[p])) ^ (p ^ m) - 1 = (p : ℤ_[p]) ^ (m + 1) * u := by
  induction m with
  | zero =>
    refine ⟨1, isUnit_one, ?_⟩
    rw [pow_zero]
    rw [pow_one]
    rw [Nat.zero_add]
    rw [pow_one]
    ring
  | succ m ih =>
    rcases ih with ⟨u, hu, hih⟩
    have hpow : (1 + (p : ℤ_[p])) ^ (p ^ (m + 1)) = ((1 + (p : ℤ_[p])) ^ (p ^ m)) ^ p := by
      rw [pow_succ]
      rw [pow_mul]
    rw [hpow]
    exact exists_pow_prime_sub_one_eq_mul_isUnit_of_two_lt hp_odd hu hih

/-- **Exactness of Higher Kummer Exponents for Odd Primes**: for every odd prime `p > 2` and every
level `m : ℕ`, `(p : ℤ_[p]) ^ (m + 2)` does NOT divide `(1 + p)^(p^m) - 1` in `ℤ_[p]`, proving
that the exponent `m + 1` in `dvd_pow_sub_one_of_pow_p` and `kummer_weight_congruence` is best
possible at every level `m`. -/
theorem not_pow_succ_dvd_one_add_p_pow_p_pow {p : ℕ} [Fact p.Prime]
    (hp_odd : 2 < p) (m : ℕ) :
    ¬ ((p : ℤ_[p]) ^ (m + 2) ∣ ((1 + (p : ℤ_[p])) ^ (p ^ m) - 1)) := by
  obtain ⟨u, hu, hfac⟩ := exists_one_add_p_pow_p_pow_sub_one_eq_mul_isUnit hp_odd m
  rw [hfac]
  rintro ⟨w, hw⟩
  have hrew :
      (p : ℤ_[p]) ^ (m + 1) * u = (p : ℤ_[p]) ^ (m + 1) * ((p : ℤ_[p]) * w) := by
    linear_combination hw
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpow_ne : (p : ℤ_[p]) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hp_ne
  have hu_eq : u = (p : ℤ_[p]) * w := mul_left_cancel₀ hpow_ne hrew
  have hdvd_u : (p : ℤ_[p]) ∣ u := ⟨w, hu_eq⟩
  exact (isUnit_padicInt_iff_not_dvd u).mp hu hdvd_u

/-- **Sharpness of `2 < p` at `p = 2`**: at the dyadic prime `p = 2` and `m = 1`,
`(1 + 2)^(2^1) - 1 = 8 = 2^3` IS divisible by `2^(1 + 2)` in `ℤ_[2]`, showing that the odd-prime
hypothesis `2 < p` in `not_pow_succ_dvd_one_add_p_pow_p_pow` cannot be omitted. -/
theorem two_cube_dvd_one_add_two_sq_sub_one :
    ((2 : ℕ) : ℤ_[2]) ^ 3 ∣ ((1 + ((2 : ℕ) : ℤ_[2])) ^ (2 ^ 1) - 1) := by
  refine ⟨1, ?_⟩
  ring

end UnitaryShimura.ArithmeticSpecialization
