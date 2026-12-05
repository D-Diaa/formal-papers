module

public import PaperLib.RepresentationTheory.Padic.CasselmanShalika.RankinSelbergEuler
public import PaperLib.RepresentationTheory.Padic.LocalRankinSelberg.WhittakerAsymptoticGauge
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Local Rankin--Selberg Fractional Ideals, Canonical GCD $L$-Factors, and Kirillov Test Functions

Foundational theory (under standard Lean axioms) of fractional $\mathbb{C}[X, X^{-1}]$-ideals
inside $\mathbb{C}(X)$ (`RatFunc ℂ`) containing $1$, classification of units of
$\mathbb{C}[X, X^{-1}]$ as monomials $c X^f$, existence and uniqueness of the normalized GCD
Euler polynomial $P_I(X) \in \mathbb{C}[X]$ with $P_I(0) = 1$ generating $I = P_I(X)^{-1}
\mathbb{C}[X, X^{-1}]$, divisibility/LCM/product laws for local $L$-factors, and the explicit
smooth Kirillov test-function construction achieving $\Psi(s, W_1, W_2) = 1$ identically for all
$s \in \mathbb{C}$ on $\mathrm{GL}_n(F) \times \mathrm{GL}_{n-1}(F)$ ($n \ge 2$).

## Main declarations

* Laurent subring $\mathbb{C}[X, X^{-1}] \subset \mathbb{C}(X)$ and monomial units:
  `PaperLib.LocalRankinSelberg.laurentToRatFunc`,
  `PaperLib.LocalRankinSelberg.laurentToRatFunc_injective`,
  `PaperLib.LocalRankinSelberg.laurentSubring`,
  `PaperLib.LocalRankinSelberg.mem_laurentSubring_iff`,
  `PaperLib.LocalRankinSelberg.isUnit_laurentPolynomial_iff_monomial`,
  `PaperLib.LocalRankinSelberg.isUnit_laurentSubring_iff_monomial`,
  `PaperLib.LocalRankinSelberg.monomial_ratFunc_eq_iff`.
* Fractional $\mathbb{C}[X, X^{-1}]$-ideals and canonical GCD $L$-factors:
  `PaperLib.LocalRankinSelberg.LaurentFractionalIdeal`,
  `PaperLib.LocalRankinSelberg.existsUnique_normalizedEulerPoly`,
  `PaperLib.LocalRankinSelberg.normalizedEulerPoly`,
  `PaperLib.LocalRankinSelberg.localLFactorRatFunc`,
  `PaperLib.LocalRankinSelberg.localLFactor`,
  `PaperLib.LocalRankinSelberg.principalFractionalIdeal`,
  `PaperLib.LocalRankinSelberg.spanFractionalIdeal`,
  `PaperLib.LocalRankinSelberg.normalizedEulerPoly_dvd_of_le`,
  `PaperLib.LocalRankinSelberg.normalizedEulerPoly_add_dvd_iff`,
  `PaperLib.LocalRankinSelberg.normalizedEulerPoly_mulFractionalIdeal`.
* Smooth Kirillov test-function construction on $\mathrm{GL}_n \times \mathrm{GL}_{n-1}$
  using `CasselmanShalika.embedUpperLeft` and `congruenceWhittakerTest`:
  `PaperLib.LocalRankinSelberg.principalCongruence_mirabolic_collapse`,
  `PaperLib.LocalRankinSelberg.congruenceWhittakerTest_jpss_integrand`,
  `PaperLib.LocalRankinSelberg.exists_kirillovTestWhittaker_jpss_eq_one`.
-/

public section

open Filter Matrix MeasureTheory Polynomial Topology ValuativeRel
open ValueDistribution (evalRatFunc evalRatFunc_def evalRatFunc_zero evalRatFunc_one
  evalRatFunc_algebraMap)
open scoped ENNReal NNReal NNRat Pointwise

namespace PaperLib.LocalRankinSelberg

universe u

/-! ### Section 1: The Laurent subring $\mathbb{C}[X, X^{-1}] \subset \mathbb{C}(X)$ and units -/

section LaurentSubring

/-- Canonical ring embedding $\mathbb{C}[X, X^{-1}] \hookrightarrow \mathbb{C}(X)$. -/
noncomputable def laurentToRatFunc : LaurentPolynomial ℂ →+* RatFunc ℂ :=
  LaurentPolynomial.eval₂ RatFunc.C (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

@[simp, grind =] theorem laurentToRatFunc_C (c : ℂ) :
    laurentToRatFunc (LaurentPolynomial.C c) = RatFunc.C c := by
  simp [laurentToRatFunc]

@[simp, grind =] theorem laurentToRatFunc_T (n : ℤ) :
    laurentToRatFunc (LaurentPolynomial.T n) = (RatFunc.X : RatFunc ℂ) ^ n := by
  rw [laurentToRatFunc, LaurentPolynomial.eval₂_T]
  simp

@[simp, grind =] theorem laurentToRatFunc_toLaurent (p : Polynomial ℂ) :
    laurentToRatFunc p.toLaurent = algebraMap (Polynomial ℂ) (RatFunc ℂ) p := by
  rw [laurentToRatFunc, LaurentPolynomial.eval₂_toLaurent]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X]; rfl

/-- `laurentToRatFunc` is injective. -/
theorem laurentToRatFunc_injective : Function.Injective laurentToRatFunc := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨k, p, hp⟩ := LaurentPolynomial.exists_T_pow f
  have hp0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) p = 0 := by
    rw [← laurentToRatFunc_toLaurent, hp, map_mul, hf, zero_mul]
  have hpz : p = 0 := FaithfulSMul.algebraMap_injective (Polynomial ℂ) (RatFunc ℂ)
    (by simpa using hp0)
  rw [hpz, map_zero] at hp
  have hunit : IsUnit (LaurentPolynomial.T (k : ℤ) : LaurentPolynomial ℂ) :=
    LaurentPolynomial.isUnit_T k
  have hmul : f * LaurentPolynomial.T (k : ℤ) = 0 := hp.symm
  exact (hunit.mul_left_eq_zero.mp hmul)

/-- The Laurent polynomial subring $\mathbb{C}[X, X^{-1}] \subseteq \mathbb{C}(X)$. -/
noncomputable def laurentSubring : Subring (RatFunc ℂ) := laurentToRatFunc.range

@[grind =] theorem mem_laurentSubring_range_iff {f : RatFunc ℂ} :
    f ∈ laurentSubring ↔ ∃ g : LaurentPolynomial ℂ, laurentToRatFunc g = f := Iff.rfl

theorem algebraMap_mem_laurentSubring (p : Polynomial ℂ) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) p ∈ laurentSubring :=
  ⟨p.toLaurent, laurentToRatFunc_toLaurent p⟩

theorem ratFuncC_mem_laurentSubring (c : ℂ) : RatFunc.C c ∈ laurentSubring :=
  ⟨LaurentPolynomial.C c, laurentToRatFunc_C c⟩

theorem ratFuncX_zpow_mem_laurentSubring (n : ℤ) :
    (RatFunc.X : RatFunc ℂ) ^ n ∈ laurentSubring :=
  ⟨LaurentPolynomial.T n, laurentToRatFunc_T n⟩

/-- Membership criterion in $\mathbb{C}[X, X^{-1}] \subset \mathbb{C}(X)$:
$f \in \mathbb{C}[X, X^{-1}]$ iff $X^k f \in \mathbb{C}[X]$ for some $k \in \mathbb{N}$. -/
theorem mem_laurentSubring_iff {f : RatFunc ℂ} :
    f ∈ laurentSubring ↔
      ∃ (k : ℕ) (p : Polynomial ℂ),
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ k) * f =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) p := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨k, p, hp⟩ := LaurentPolynomial.exists_T_pow g
    refine ⟨k, p, ?_⟩
    rw [← laurentToRatFunc_toLaurent p, hp, map_mul, laurentToRatFunc_T, map_pow,
      RatFunc.algebraMap_X, zpow_natCast, mul_comm]
  · rintro ⟨k, p, hp⟩
    refine ⟨p.toLaurent * LaurentPolynomial.T (-(k : ℤ)), ?_⟩
    rw [map_mul, laurentToRatFunc_toLaurent, laurentToRatFunc_T, ← hp, map_pow,
      RatFunc.algebraMap_X, mul_comm ((RatFunc.X : RatFunc ℂ) ^ k), mul_assoc, ← zpow_natCast,
      ← zpow_add₀ RatFunc.X_ne_zero, add_neg_cancel, zpow_zero, mul_one]

theorem mul_X_zpow_mem_laurentSubring_iff {f : RatFunc ℂ} (n : ℤ) :
    (RatFunc.X : RatFunc ℂ) ^ n * f ∈ laurentSubring ↔ f ∈ laurentSubring := by
  constructor
  · intro h
    have hinv := laurentSubring.mul_mem (ratFuncX_zpow_mem_laurentSubring (-n)) h
    rwa [← mul_assoc, ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, one_mul] at hinv
  · exact laurentSubring.mul_mem (ratFuncX_zpow_mem_laurentSubring n)

/-- Every unit of $\mathbb{C}[X, X^{-1}]$ is a Laurent monomial $c \cdot T^f$ with
$c \in \mathbb{C}^\times$ and $f \in \mathbb{Z}$. -/
theorem isUnit_laurentPolynomial_iff_monomial (u : LaurentPolynomial ℂ) :
    IsUnit u ↔ ∃ (c : ℂˣ) (f : ℤ), u = LaurentPolynomial.C (c : ℂ) * LaurentPolynomial.T f := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    obtain ⟨k, p, hp⟩ := LaurentPolynomial.exists_T_pow u
    obtain ⟨m, q, hq⟩ := LaurentPolynomial.exists_T_pow v
    have hpq : p * q = Polynomial.X ^ (k + m) := by
      apply Polynomial.toLaurent_injective
      rw [map_mul, hp, hq, map_pow, Polynomial.toLaurent_X, LaurentPolynomial.T_pow]
      calc
        u * LaurentPolynomial.T (k : ℤ) * (v * LaurentPolynomial.T (m : ℤ))
          = (u * v) * (LaurentPolynomial.T (k : ℤ) * LaurentPolynomial.T (m : ℤ)) := by ring
        _ = 1 * LaurentPolynomial.T ((k : ℤ) + (m : ℤ)) := by
            rw [huv, ← LaurentPolynomial.T_add]
        _ = LaurentPolynomial.T (((k + m : ℕ) : ℤ) * 1) := by push_cast; simp
    have hp0 : p ≠ 0 := fun h ↦ by
      rw [h, zero_mul] at hpq
      exact pow_ne_zero (k + m) Polynomial.X_ne_zero hpq.symm
    have hq0 : q ≠ 0 := fun h ↦ by
      rw [h, mul_zero] at hpq
      exact pow_ne_zero (k + m) Polynomial.X_ne_zero hpq.symm
    have hdeg : p.natDegree + q.natDegree = k + m := by
      rw [← Polynomial.natDegree_mul hp0 hq0, hpq, Polynomial.natDegree_X_pow]
    have htr : p.natTrailingDegree + q.natTrailingDegree = k + m := by
      rw [← Polynomial.natTrailingDegree_mul hp0 hq0, hpq, Polynomial.natTrailingDegree_X_pow]
    have hple : p.natTrailingDegree ≤ p.natDegree := Polynomial.natTrailingDegree_le_natDegree p
    have hqle : q.natTrailingDegree ≤ q.natDegree := Polynomial.natTrailingDegree_le_natDegree q
    have hpeq : p.natTrailingDegree = p.natDegree := by omega
    -- Hence p has only a single nonzero term at degree d = p.natDegree.
    let d : ℕ := p.natDegree
    have hlc : p.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    have hp_mono : p = Polynomial.C (p.coeff d) * Polynomial.X ^ d := by
      ext j
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hj : j = d
      · subst hj; simp
      · simp only [hj, ↓reduceIte, mul_zero]
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hpeq ▸ hlt)
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt
    refine ⟨Units.mk0 (p.coeff d) hlc, (d : ℤ) - (k : ℤ), ?_⟩
    have hu_eq : u = p.toLaurent * LaurentPolynomial.T (-(k : ℤ)) := by
      rw [hp, mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
        mul_one]
    have hu_eq2 : u = (Polynomial.C (p.coeff d) * Polynomial.X ^ d).toLaurent *
        LaurentPolynomial.T (-(k : ℤ)) := by rw [← hp_mono]; exact hu_eq
    change u = _
    rw [hu_eq2, Polynomial.toLaurent_C_mul_X_pow, mul_assoc, ← LaurentPolynomial.T_add]
    simp [sub_eq_add_neg]
  · rintro ⟨c, f, rfl⟩
    exact (IsUnit.map LaurentPolynomial.C c.isUnit).mul (LaurentPolynomial.isUnit_T f)

/-- Unit characterization inside `laurentSubring`: $u \in \mathbb{C}[X, X^{-1}]^\times$ iff
$u = c X^f$ for some $c \in \mathbb{C}^\times$ and $f \in \mathbb{Z}$. -/
theorem isUnit_laurentSubring_iff_monomial {u : RatFunc ℂ} :
    (u ∈ laurentSubring ∧ u⁻¹ ∈ laurentSubring ∧ u ≠ 0) ↔
      ∃ (c : ℂˣ) (f : ℤ), u = RatFunc.C (c : ℂ) * (RatFunc.X : RatFunc ℂ) ^ f := by
  constructor
  · rintro ⟨⟨g, rfl⟩, ⟨h, hh⟩, hne⟩
    have hgh : g * h = 1 := laurentToRatFunc_injective (by
      rw [map_mul, map_one, hh, mul_inv_cancel₀ hne])
    have hu : IsUnit g := ⟨⟨g, h, hgh, mul_comm g h ▸ hgh⟩, rfl⟩
    obtain ⟨c, f, rfl⟩ := (isUnit_laurentPolynomial_iff_monomial g).mp hu
    exact ⟨c, f, by simp⟩
  · rintro ⟨c, f, rfl⟩
    have hc_ne : RatFunc.C (c : ℂ) ≠ 0 := by
      rw [← RatFunc.algebraMap_C]
      exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr c.ne_zero)
    have hne : RatFunc.C (c : ℂ) * (RatFunc.X : RatFunc ℂ) ^ f ≠ 0 :=
      mul_ne_zero hc_ne (zpow_ne_zero f RatFunc.X_ne_zero)
    refine ⟨laurentSubring.mul_mem (ratFuncC_mem_laurentSubring c)
      (ratFuncX_zpow_mem_laurentSubring f), ?_, hne⟩
    have hinv : (RatFunc.C (c : ℂ) * (RatFunc.X : RatFunc ℂ) ^ f)⁻¹ =
        RatFunc.C ((c⁻¹ : ℂˣ) : ℂ) * (RatFunc.X : RatFunc ℂ) ^ (-f) := by
      rw [mul_inv, ← _root_.zpow_neg, Units.val_inv_eq_inv_val, map_inv₀ RatFunc.C]
    rw [hinv]
    exact laurentSubring.mul_mem (ratFuncC_mem_laurentSubring ((c⁻¹ : ℂˣ) : ℂ))
      (ratFuncX_zpow_mem_laurentSubring (-f))

/-- Uniqueness of the scalar and exponent in a Laurent monomial $c X^f \in \mathbb{C}(X)$. -/
theorem monomial_ratFunc_eq_iff {c₁ c₂ : ℂˣ} {f₁ f₂ : ℤ} :
    RatFunc.C (c₁ : ℂ) * (RatFunc.X : RatFunc ℂ) ^ f₁ =
      RatFunc.C (c₂ : ℂ) * (RatFunc.X : RatFunc ℂ) ^ f₂ ↔ c₁ = c₂ ∧ f₁ = f₂ := by
  constructor
  · intro h
    have hlp : LaurentPolynomial.C (c₁ : ℂ) * LaurentPolynomial.T f₁ =
        LaurentPolynomial.C (c₂ : ℂ) * LaurentPolynomial.T f₂ :=
      laurentToRatFunc_injective (by simpa using h)
    have hsupp := congrArg (fun g : LaurentPolynomial ℂ ↦ g.coeff.support) hlp
    rw [LaurentPolynomial.support_coeff_C_mul_T_of_ne_zero c₁.ne_zero f₁,
      LaurentPolynomial.support_coeff_C_mul_T_of_ne_zero c₂.ne_zero f₂] at hsupp
    have hf : f₁ = f₂ := Finset.singleton_inj.mp hsupp
    subst hf
    have hc := congrArg (fun g : LaurentPolynomial ℂ ↦ g.coeff f₁) hlp
    have hc' : (c₁ : ℂ) = (c₂ : ℂ) := by simpa [← LaurentPolynomial.single_eq_C_mul_T] using hc
    exact ⟨Units.ext hc', rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Any two polynomials $P_1, P_2 \in \mathbb{C}[X]$ with $P_1(0) = P_2(0) = 1$ whose ratio lies
in $\mathbb{C}[X, X^{-1}]$ satisfy $P_2 \mid P_1$ in $\mathbb{C}[X]$. -/
theorem dvd_of_div_mem_laurentSubring {P₁ P₂ : Polynomial ℂ}
    (hP₂ : P₂.eval 0 ≠ 0)
    (hmem : algebraMap (Polynomial ℂ) (RatFunc ℂ) P₁ /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) P₂ ∈ laurentSubring) :
    P₂ ∣ P₁ := by
  have hP₂_ne : P₂ ≠ 0 := fun h ↦ hP₂ (by simp [h])
  obtain ⟨k, q, hq⟩ := mem_laurentSubring_iff.mp hmem
  have heq : Polynomial.X ^ k * P₁ = q * P₂ := by
    apply FaithfulSMul.algebraMap_injective (Polynomial ℂ) (RatFunc ℂ)
    rw [map_mul, map_mul]
    have hne := RatFunc.algebraMap_ne_zero hP₂_ne
    have h1 := congrArg (· * algebraMap (Polynomial ℂ) (RatFunc ℂ) P₂) hq
    rw [mul_assoc, div_mul_cancel₀ _ hne] at h1
    exact h1
  have hcop : IsCoprime P₂ (Polynomial.X ^ k) := by
    refine IsCoprime.pow_right ?_
    set c : ℂ := P₂.eval 0
    have hc : c ≠ 0 := hP₂
    have hdiv : Polynomial.X ∣ (P₂ - Polynomial.C c) := by
      rw [Polynomial.X_dvd_iff]; simp [c, Polynomial.coeff_zero_eq_eval_zero]
    rcases hdiv with ⟨R, hR⟩
    refine ⟨Polynomial.C c⁻¹, -Polynomial.C c⁻¹ * R, ?_⟩
    have hP₂_eq : P₂ = Polynomial.C c + Polynomial.X * R := eq_add_of_sub_eq' hR
    have hinv : Polynomial.C c⁻¹ * Polynomial.C c = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    calc
      Polynomial.C c⁻¹ * P₂ + -Polynomial.C c⁻¹ * R * Polynomial.X
        = Polynomial.C c⁻¹ * Polynomial.C c +
            (Polynomial.C c⁻¹ * (Polynomial.X * R) -
              Polynomial.C c⁻¹ * R * Polynomial.X) := by rw [hP₂_eq]; ring
      _ = 1 := by rw [hinv]; ring
  have hdvd : P₂ ∣ Polynomial.X ^ k * P₁ := ⟨q, by rw [heq, mul_comm]⟩
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Two normalized polynomials $P_1, P_2 \in \mathbb{C}[X]$ ($P_1(0) = P_2(0) = 1$) that divide
each other are equal. -/
theorem eq_of_dvd_of_eval_zero_eq_one {P₁ P₂ : Polynomial ℂ}
    (h₁ : P₁.eval 0 = 1) (h₂ : P₂.eval 0 = 1) (h12 : P₁ ∣ P₂) (h21 : P₂ ∣ P₁) : P₁ = P₂ := by
  rcases h12 with ⟨a, ha⟩
  rcases h21 with ⟨b, hb⟩
  have hP₁_ne : P₁ ≠ 0 := fun h ↦ by simp [h] at h₁
  have hab : a * b = 1 := by
    have h1 : P₁ * (a * b) = P₁ * 1 := by rw [← mul_assoc, ← ha, ← hb, mul_one]
    exact mul_left_cancel₀ hP₁_ne h1
  have ha_deg : a.natDegree = 0 := by
    have ha0 : a ≠ 0 := fun h ↦ by rw [h, zero_mul] at hab; exact zero_ne_one hab
    have hb0 : b ≠ 0 := fun h ↦ by rw [h, mul_zero] at hab; exact zero_ne_one hab
    have h := Polynomial.natDegree_mul ha0 hb0
    rw [hab, Polynomial.natDegree_one] at h; omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg] at ha
  have hev := congrArg (Polynomial.eval 0) ha
  simp only [Polynomial.eval_mul, Polynomial.eval_C, h₁, h₂, one_mul] at hev
  rw [← hev, map_one, mul_one] at ha
  exact ha.symm

end LaurentSubring

/-! ### Section 2: Fractional $\mathbb{C}[X, X^{-1}]$-ideals and canonical GCD $L$-factors -/

section FractionalIdeals

/-- A **fractional $\mathbb{C}[X, X^{-1}]$-ideal containing $1$** inside $\mathbb{C}(X)$:
a `laurentSubring`-submodule of `RatFunc ℂ` containing $1$ with a uniform polynomial denominator. -/
structure LaurentFractionalIdeal where
  /-- Underlying subset of $\mathbb{C}(X)$. -/
  carrier : Set (RatFunc ℂ)
  /-- Contains $0$. -/
  zero_mem' : (0 : RatFunc ℂ) ∈ carrier
  /-- Closed under addition. -/
  add_mem' : ∀ {f g}, f ∈ carrier → g ∈ carrier → f + g ∈ carrier
  /-- Closed under multiplication by $\mathbb{C}[X, X^{-1}]$. -/
  laurent_mul_mem' : ∀ {a f}, a ∈ laurentSubring → f ∈ carrier → a * f ∈ carrier
  /-- Uniform bounded denominator in $\mathbb{C}[X] \setminus \{0\}$. -/
  exists_denom : ∃ D : Polynomial ℂ, D ≠ 0 ∧
    ∀ f ∈ carrier, algebraMap (Polynomial ℂ) (RatFunc ℂ) D * f ∈ laurentSubring
  /-- Contains the constant function $1$. -/
  one_mem : (1 : RatFunc ℂ) ∈ carrier

namespace LaurentFractionalIdeal

instance instSetLike : SetLike LaurentFractionalIdeal (RatFunc ℂ) where
  coe I := I.carrier
  coe_injective I J h := by cases I; cases J; congr

instance instLE : LE LaurentFractionalIdeal := ⟨fun I J ↦ ∀ ⦃f⦄, f ∈ I → f ∈ J⟩

@[ext] theorem ext {I J : LaurentFractionalIdeal} (h : ∀ f, f ∈ I ↔ f ∈ J) : I = J :=
  SetLike.ext h

theorem zero_mem (I : LaurentFractionalIdeal) : (0 : RatFunc ℂ) ∈ I := I.zero_mem'

theorem add_mem (I : LaurentFractionalIdeal) {f g : RatFunc ℂ} (hf : f ∈ I) (hg : g ∈ I) :
    f + g ∈ I := I.add_mem' hf hg

theorem laurent_mul_mem (I : LaurentFractionalIdeal) {a f : RatFunc ℂ}
    (ha : a ∈ laurentSubring) (hf : f ∈ I) : a * f ∈ I := I.laurent_mul_mem' ha hf

theorem neg_mem (I : LaurentFractionalIdeal) {f : RatFunc ℂ} (hf : f ∈ I) : -f ∈ I := by
  simpa using I.laurent_mul_mem (laurentSubring.neg_mem laurentSubring.one_mem) hf

theorem sub_mem (I : LaurentFractionalIdeal) {f g : RatFunc ℂ} (hf : f ∈ I) (hg : g ∈ I) :
    f - g ∈ I := by rw [sub_eq_add_neg]; exact I.add_mem hf (I.neg_mem hg)

theorem smul_mem (I : LaurentFractionalIdeal) (c : ℂ) {f : RatFunc ℂ} (hf : f ∈ I) :
    RatFunc.C c * f ∈ I := I.laurent_mul_mem (ratFuncC_mem_laurentSubring c) hf

theorem laurentSubring_subset (I : LaurentFractionalIdeal) {a : RatFunc ℂ}
    (ha : a ∈ laurentSubring) : a ∈ I := by
  simpa using I.laurent_mul_mem ha I.one_mem

/-- Every nonzero denominator polynomial can be normalized to satisfy $D_0(0) = 1$. -/
theorem exists_normalized_denom (I : LaurentFractionalIdeal) :
    ∃ D : Polynomial ℂ, D.eval 0 = 1 ∧
      ∀ f ∈ I, algebraMap (Polynomial ℂ) (RatFunc ℂ) D * f ∈ laurentSubring := by
  obtain ⟨D, hD0, hD⟩ := I.exists_denom
  -- Factor out X^m where m = D.natTrailingDegree
  let m : ℕ := D.natTrailingDegree
  have hX_dvd : Polynomial.X ^ m ∣ D := Polynomial.X_pow_dvd_iff.mpr fun j hj ↦
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj
  rcases hX_dvd with ⟨D₁, hD₁⟩
  have hD₁_0 : D₁.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    have hc : D.coeff m = D₁.coeff 0 := by
      rw [hD₁, Polynomial.coeff_X_pow_mul']
      simp
    rw [← hc]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hD0
  let D₀ : Polynomial ℂ := Polynomial.C (D₁.eval 0)⁻¹ * D₁
  refine ⟨D₀, by simp [D₀, inv_mul_cancel₀ hD₁_0], fun f hf ↦ ?_⟩
  have hmem := hD f hf
  rw [hD₁, map_mul, map_pow, RatFunc.algebraMap_X, ← zpow_natCast, mul_assoc,
    mul_X_zpow_mem_laurentSubring_iff] at hmem
  rw [show algebraMap (Polynomial ℂ) (RatFunc ℂ) D₀ * f =
      RatFunc.C (D₁.eval 0)⁻¹ * (algebraMap (Polynomial ℂ) (RatFunc ℂ) D₁ * f) by
    simp only [D₀, map_mul, RatFunc.algebraMap_C, mul_assoc]]
  exact laurentSubring.mul_mem (ratFuncC_mem_laurentSubring _) hmem

/-- **Fractional Ideal Principal-Generator Theorem (JPSS 1983, Theorem 2.7 algebraic core)**:
Every fractional $\mathbb{C}[X, X^{-1}]$-ideal $I \subset \mathbb{C}(X)$ containing $1$ admits a
**unique** normalized Euler polynomial $P \in \mathbb{C}[X]$ with $P(0) = 1$ such that
$I = P(X)^{-1} \cdot \mathbb{C}[X, X^{-1}]$. -/
theorem existsUnique_normalizedEulerPoly (I : LaurentFractionalIdeal) :
    ∃! P : Polynomial ℂ, P.eval 0 = 1 ∧
      ∀ f : RatFunc ℂ, f ∈ I ↔
        algebraMap (Polynomial ℂ) (RatFunc ℂ) P * f ∈ laurentSubring := by
  obtain ⟨D, hD0, hD⟩ := I.exists_normalized_denom
  have hD_ne : D ≠ 0 := fun h ↦ by simp [h] at hD0
  have hD_rf_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) D ≠ 0 := RatFunc.algebraMap_ne_zero hD_ne
  -- Define the ideal J = {p ∈ ℂ[X] | p / D ∈ I} of the PID ℂ[X].
  let J : Ideal (Polynomial ℂ) :=
    { carrier := {p : Polynomial ℂ |
        algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) D ∈ I}
      zero_mem' := by simp [I.zero_mem]
      add_mem' := fun {p q} hp hq ↦ by
        change algebraMap _ _ (p + q) / algebraMap _ _ D ∈ I
        rw [map_add, add_div]; exact I.add_mem hp hq
      smul_mem' := fun a {p} hp ↦ by
        change algebraMap _ _ (a * p) / algebraMap _ _ D ∈ I
        rw [map_mul, mul_div_assoc]
        exact I.laurent_mul_mem (algebraMap_mem_laurentSubring a) hp }
  have hD_mem : D ∈ J := by
    change algebraMap _ _ D / algebraMap _ _ D ∈ I
    rw [div_self hD_rf_ne]; exact I.one_mem
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal J
  have hD_span : D ∈ Ideal.span ({g} : Set (Polynomial ℂ)) := by
    rw [← Ideal.submodule_span_eq, ← hg]; exact hD_mem
  have hg_dvd : g ∣ D := Ideal.mem_span_singleton.mp hD_span
  rcases hg_dvd with ⟨P₀, hP₀⟩
  have hP₀_0 : P₀.eval 0 ≠ 0 := fun h ↦ by
    have := congrArg (Polynomial.eval 0) hP₀
    rw [hD0, Polynomial.eval_mul, h, mul_zero] at this
    exact one_ne_zero this
  let P : Polynomial ℂ := Polynomial.C (P₀.eval 0)⁻¹ * P₀
  have hP_eval0 : P.eval 0 = 1 := by simp [P, inv_mul_cancel₀ hP₀_0]
  have hP_ne : P ≠ 0 := fun h ↦ by simp [h] at hP_eval0
  have hP_rf_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) P ≠ 0 := RatFunc.algebraMap_ne_zero hP_ne
  have hinv_mem : (algebraMap (Polynomial ℂ) (RatFunc ℂ) P)⁻¹ ∈ I := by
    have hg_mem : g ∈ J := by rw [hg]; exact Ideal.subset_span (Set.mem_singleton g)
    have hP₀_inv : (algebraMap (Polynomial ℂ) (RatFunc ℂ) P₀)⁻¹ =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) g / algebraMap (Polynomial ℂ) (RatFunc ℂ) D := by
      have hg_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) g ≠ 0 := RatFunc.algebraMap_ne_zero
        (fun h ↦ hD_ne (by rw [hP₀, h, zero_mul]))
      rw [hP₀, map_mul, div_mul_eq_div_div, div_self hg_ne, one_div]
    have hP_inv : (algebraMap (Polynomial ℂ) (RatFunc ℂ) P)⁻¹ =
        RatFunc.C (P₀.eval 0) * (algebraMap (Polynomial ℂ) (RatFunc ℂ) P₀)⁻¹ := by
      rw [show algebraMap (Polynomial ℂ) (RatFunc ℂ) P =
          RatFunc.C (P₀.eval 0)⁻¹ * algebraMap (Polynomial ℂ) (RatFunc ℂ) P₀ by
        simp [P, map_mul, RatFunc.algebraMap_C]]
      rw [mul_inv, ← map_inv₀ RatFunc.C, inv_inv]
    rw [hP_inv, hP₀_inv]
    exact I.smul_mem (P₀.eval 0) hg_mem
  have hP_clears : ∀ f ∈ I, algebraMap (Polynomial ℂ) (RatFunc ℂ) P * f ∈ laurentSubring := by
    intro f hf
    obtain ⟨k, q, hq⟩ := mem_laurentSubring_iff.mp (hD f hf)
    have hq_mem : q ∈ J := by
      change algebraMap _ _ q / algebraMap _ _ D ∈ I
      have heq : algebraMap (Polynomial ℂ) (RatFunc ℂ) q /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) D =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ k) * f := by
        rw [div_eq_iff hD_rf_ne, ← hq]; ring
      rw [heq]; exact I.laurent_mul_mem (algebraMap_mem_laurentSubring _) hf
    have hq_span : q ∈ Ideal.span ({g} : Set (Polynomial ℂ)) := by
      rw [← Ideal.submodule_span_eq, ← hg]; exact hq_mem
    obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp hq_span
    rw [mem_laurentSubring_iff]
    refine ⟨k, Polynomial.C (P₀.eval 0)⁻¹ * h, ?_⟩
    have hg_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) g ≠ 0 := RatFunc.algebraMap_ne_zero
      (fun h0 ↦ hD_ne (by rw [hP₀, h0, zero_mul]))
    have h1 : algebraMap (Polynomial ℂ) (RatFunc ℂ) D *
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ k) * f) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) g * algebraMap (Polynomial ℂ) (RatFunc ℂ) h := by
      rw [← map_mul, ← hh, ← hq]; ring
    rw [hP₀, map_mul] at h1
    have h2 : algebraMap (Polynomial ℂ) (RatFunc ℂ) P₀ *
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ k) * f) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) h :=
      mul_left_cancel₀ hg_ne (by rw [← mul_assoc]; exact h1)
    rw [show algebraMap (Polynomial ℂ) (RatFunc ℂ) P =
        RatFunc.C (P₀.eval 0)⁻¹ * algebraMap (Polynomial ℂ) (RatFunc ℂ) P₀ by
      simp [P, map_mul, RatFunc.algebraMap_C], map_mul, RatFunc.algebraMap_C]
    calc
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ k) *
          (RatFunc.C (P₀.eval 0)⁻¹ * algebraMap (Polynomial ℂ) (RatFunc ℂ) P₀ * f)
        = RatFunc.C (P₀.eval 0)⁻¹ *
            (algebraMap (Polynomial ℂ) (RatFunc ℂ) P₀ *
              (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ k) * f)) := by ring
      _ = RatFunc.C (P₀.eval 0)⁻¹ * algebraMap (Polynomial ℂ) (RatFunc ℂ) h := by rw [h2]
  refine ⟨P, ⟨hP_eval0, fun f ↦ ⟨hP_clears f, fun hf ↦ ?_⟩⟩, ?_⟩
  · have heq : f = (algebraMap (Polynomial ℂ) (RatFunc ℂ) P * f) *
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) P)⁻¹ := by field_simp [hP_rf_ne]
    rw [heq]; exact I.laurent_mul_mem hf hinv_mem
  · rintro Q ⟨hQ0, hQ⟩
    have hQ_ne : Q ≠ 0 := fun h ↦ by simp [h] at hQ0
    have hQ_inv_mem : (algebraMap (Polynomial ℂ) (RatFunc ℂ) Q)⁻¹ ∈ I := by
      rw [hQ, mul_inv_cancel₀ (RatFunc.algebraMap_ne_zero hQ_ne)]; exact laurentSubring.one_mem
    have hP_dvd_Q : P ∣ Q := dvd_of_div_mem_laurentSubring (by rw [hP_eval0]; exact one_ne_zero)
      (by simpa [div_eq_mul_inv] using (hQ _).mp hinv_mem)
    have hQ_dvd_P : Q ∣ P := dvd_of_div_mem_laurentSubring (by rw [hQ0]; exact one_ne_zero)
      (by simpa [div_eq_mul_inv] using hP_clears _ hQ_inv_mem)
    exact eq_of_dvd_of_eval_zero_eq_one hQ0 hP_eval0 hQ_dvd_P hP_dvd_Q

end LaurentFractionalIdeal

/-- The unique normalized Euler polynomial $P_I(X) \in \mathbb{C}[X]$ ($P_I(0) = 1$) generating
a fractional $\mathbb{C}[X, X^{-1}]$-ideal $I \ni 1$. -/
noncomputable def normalizedEulerPoly (I : LaurentFractionalIdeal) : Polynomial ℂ :=
  (I.existsUnique_normalizedEulerPoly).choose

@[simp, grind =] theorem eval_zero_normalizedEulerPoly (I : LaurentFractionalIdeal) :
    (normalizedEulerPoly I).eval 0 = 1 :=
  (I.existsUnique_normalizedEulerPoly).choose_spec.1.1

theorem normalizedEulerPoly_ne_zero (I : LaurentFractionalIdeal) :
    normalizedEulerPoly I ≠ 0 := fun h ↦ by
  have := eval_zero_normalizedEulerPoly I; simp [h] at this

theorem mem_iff_mul_normalizedEulerPoly (I : LaurentFractionalIdeal) (f : RatFunc ℂ) :
    f ∈ I ↔
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (normalizedEulerPoly I) * f ∈ laurentSubring :=
  (I.existsUnique_normalizedEulerPoly).choose_spec.1.2 f

theorem normalizedEulerPoly_eq_of_spec (I : LaurentFractionalIdeal) {P : Polynomial ℂ}
    (hP0 : P.eval 0 = 1)
    (hP : ∀ f : RatFunc ℂ, f ∈ I ↔
      algebraMap (Polynomial ℂ) (RatFunc ℂ) P * f ∈ laurentSubring) :
    normalizedEulerPoly I = P :=
  ((I.existsUnique_normalizedEulerPoly).choose_spec.2 P ⟨hP0, hP⟩).symm

/-- The canonical GCD local $L$-factor as a rational function $P_I(X)^{-1} \in \mathbb{C}(X)$. -/
@[expose] noncomputable def localLFactorRatFunc (I : LaurentFractionalIdeal) : RatFunc ℂ :=
  (algebraMap (Polynomial ℂ) (RatFunc ℂ) (normalizedEulerPoly I))⁻¹

theorem localLFactorRatFunc_def (I : LaurentFractionalIdeal) :
    localLFactorRatFunc I =
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) (normalizedEulerPoly I))⁻¹ := rfl

/-- The canonical GCD local $L$-factor evaluated at $s \in \mathbb{C}$:
$L(s, I) = P_I(q^{-s})^{-1}$. -/
@[expose] noncomputable def localLFactor (q : ℝ) (I : LaurentFractionalIdeal) (s : ℂ) : ℂ :=
  ((normalizedEulerPoly I).eval ((q : ℂ) ^ (-s)))⁻¹

theorem localLFactor_def (q : ℝ) (I : LaurentFractionalIdeal) (s : ℂ) :
    localLFactor q I s = ((normalizedEulerPoly I).eval ((q : ℂ) ^ (-s)))⁻¹ := rfl

theorem localLFactorRatFunc_mem (I : LaurentFractionalIdeal) :
    localLFactorRatFunc I ∈ I := by
  rw [mem_iff_mul_normalizedEulerPoly, localLFactorRatFunc_def,
    mul_inv_cancel₀ (RatFunc.algebraMap_ne_zero (normalizedEulerPoly_ne_zero I))]
  exact laurentSubring.one_mem

theorem evalRatFunc_localLFactorRatFunc {q : ℝ} (I : LaurentFractionalIdeal) {s : ℂ}
    (hne : (normalizedEulerPoly I).eval ((q : ℂ) ^ (-s)) ≠ 0) :
    evalRatFunc (localLFactorRatFunc I) ((q : ℂ) ^ (-s)) = localLFactor q I s := by
  rw [localLFactorRatFunc_def, ← one_div, ← map_one (algebraMap (Polynomial ℂ) (RatFunc ℂ)),
    evalRatFunc_div_algebraMap hne, Polynomial.eval_one, one_div, localLFactor_def]

/-- Monotonicity: $I_1 \subseteq I_2 \implies P_{I_1} \mid P_{I_2}$. -/
theorem normalizedEulerPoly_dvd_of_le {I₁ I₂ : LaurentFractionalIdeal} (hle : I₁ ≤ I₂) :
    normalizedEulerPoly I₁ ∣ normalizedEulerPoly I₂ := by
  refine dvd_of_div_mem_laurentSubring (by simp) ?_
  have hmem : localLFactorRatFunc I₁ ∈ I₂ := hle (localLFactorRatFunc_mem I₁)
  rw [mem_iff_mul_normalizedEulerPoly] at hmem
  simpa [localLFactorRatFunc_def, div_eq_mul_inv] using hmem

/-- Two fractional ideals are equal iff they have the same normalized Euler polynomial. -/
theorem eq_iff_normalizedEulerPoly_eq (I₁ I₂ : LaurentFractionalIdeal) :
    I₁ = I₂ ↔ normalizedEulerPoly I₁ = normalizedEulerPoly I₂ := by
  constructor
  · rintro rfl; rfl
  · intro h; ext f
    rw [mem_iff_mul_normalizedEulerPoly, mem_iff_mul_normalizedEulerPoly, h]

/-- Principal fractional ideal $P(X)^{-1} \mathbb{C}[X, X^{-1}]$ for any polynomial $P$ with
$P(0) = 1$. -/
noncomputable def principalFractionalIdeal (P : Polynomial ℂ) (hP : P.eval 0 = 1) :
    LaurentFractionalIdeal where
  carrier := {f : RatFunc ℂ | algebraMap (Polynomial ℂ) (RatFunc ℂ) P * f ∈ laurentSubring}
  zero_mem' := by
    change algebraMap (Polynomial ℂ) (RatFunc ℂ) P * 0 ∈ laurentSubring
    rw [mul_zero]; exact laurentSubring.zero_mem
  add_mem' := fun hf hg ↦ by
    change algebraMap _ _ P * (_ + _) ∈ laurentSubring
    rw [mul_add]; exact laurentSubring.add_mem hf hg
  laurent_mul_mem' := fun ha hf ↦ by
    change algebraMap _ _ P * (_ * _) ∈ laurentSubring
    rw [mul_left_comm]; exact laurentSubring.mul_mem ha hf
  exists_denom := ⟨P, fun h ↦ by simp [h] at hP, fun _ hf ↦ hf⟩
  one_mem := by
    change algebraMap (Polynomial ℂ) (RatFunc ℂ) P * 1 ∈ laurentSubring
    rw [mul_one]; exact algebraMap_mem_laurentSubring P

@[simp, grind =] theorem normalizedEulerPoly_principalFractionalIdeal (P : Polynomial ℂ)
    (hP : P.eval 0 = 1) :
    normalizedEulerPoly (principalFractionalIdeal P hP) = P :=
  normalizedEulerPoly_eq_of_spec _ hP (fun _ ↦ Iff.rfl)

/-- Sum of two fractional ideals $I_1 + I_2$ (encoding the GCD property of $L$-factors). -/
noncomputable def addFractionalIdeal (I₁ I₂ : LaurentFractionalIdeal) : LaurentFractionalIdeal where
  carrier := {f : RatFunc ℂ | ∃ f₁ ∈ I₁, ∃ f₂ ∈ I₂, f = f₁ + f₂}
  zero_mem' := ⟨0, I₁.zero_mem, 0, I₂.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, ha₁, a₂, ha₂, rfl⟩ ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    exact ⟨a₁ + b₁, I₁.add_mem ha₁ hb₁, a₂ + b₂, I₂.add_mem ha₂ hb₂, by ring⟩
  laurent_mul_mem' := by
    rintro a _ ha ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    exact ⟨a * f₁, I₁.laurent_mul_mem ha hf₁, a * f₂, I₂.laurent_mul_mem ha hf₂, mul_add a f₁ f₂⟩
  exists_denom := by
    obtain ⟨D₁, hD₁, h1⟩ := I₁.exists_denom
    obtain ⟨D₂, hD₂, h2⟩ := I₂.exists_denom
    refine ⟨D₁ * D₂, mul_ne_zero hD₁ hD₂, ?_⟩
    rintro _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    rw [map_mul, mul_add]
    refine laurentSubring.add_mem ?_ ?_
    · rw [mul_comm (algebraMap _ _ D₁), mul_assoc]
      exact laurentSubring.mul_mem (algebraMap_mem_laurentSubring D₂) (h1 f₁ hf₁)
    · rw [mul_assoc]
      exact laurentSubring.mul_mem (algebraMap_mem_laurentSubring D₁) (h2 f₂ hf₂)
  one_mem := ⟨1, I₁.one_mem, 0, I₂.zero_mem, by simp⟩

/-- **GCD / LCM Property of $L$-Factors**:
The normalized Euler polynomial of $I_1 + I_2$ is the normalized least common multiple of
$P_{I_1}$ and $P_{I_2}$. -/
theorem normalizedEulerPoly_add_dvd_iff (I₁ I₂ : LaurentFractionalIdeal) {Q : Polynomial ℂ}
    (hQ : Q.eval 0 = 1) :
    normalizedEulerPoly (addFractionalIdeal I₁ I₂) ∣ Q ↔
      normalizedEulerPoly I₁ ∣ Q ∧ normalizedEulerPoly I₂ ∣ Q := by
  constructor
  · intro hdvd
    have hle₁ : I₁ ≤ addFractionalIdeal I₁ I₂ := fun f hf ↦ ⟨f, hf, 0, I₂.zero_mem, by simp⟩
    have hle₂ : I₂ ≤ addFractionalIdeal I₁ I₂ := fun f hf ↦ ⟨0, I₁.zero_mem, f, hf, by simp⟩
    exact ⟨(normalizedEulerPoly_dvd_of_le hle₁).trans hdvd,
      (normalizedEulerPoly_dvd_of_le hle₂).trans hdvd⟩
  · rintro ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩
    have hle : addFractionalIdeal I₁ I₂ ≤ principalFractionalIdeal Q hQ := by
      rintro _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩
      change algebraMap _ _ Q * (f₁ + f₂) ∈ laurentSubring
      rw [mul_add]
      refine laurentSubring.add_mem ?_ ?_
      · rw [ha₁, map_mul, mul_comm (algebraMap _ _ (normalizedEulerPoly I₁)), mul_assoc]
        exact laurentSubring.mul_mem (algebraMap_mem_laurentSubring a₁)
          ((mem_iff_mul_normalizedEulerPoly I₁ f₁).mp hf₁)
      · rw [ha₂, map_mul, mul_comm (algebraMap _ _ (normalizedEulerPoly I₂)), mul_assoc]
        exact laurentSubring.mul_mem (algebraMap_mem_laurentSubring a₂)
          ((mem_iff_mul_normalizedEulerPoly I₂ f₂).mp hf₂)
    simpa only [normalizedEulerPoly_principalFractionalIdeal] using
      normalizedEulerPoly_dvd_of_le hle

/-- Product of two fractional ideals
$I_1 \cdot I_2 = (P_{I_1} P_{I_2})^{-1} \mathbb{C}[X, X^{-1}]$. -/
noncomputable def mulFractionalIdeal (I₁ I₂ : LaurentFractionalIdeal) : LaurentFractionalIdeal :=
  principalFractionalIdeal (normalizedEulerPoly I₁ * normalizedEulerPoly I₂) (by simp)

theorem mul_mem_mulFractionalIdeal {I₁ I₂ : LaurentFractionalIdeal} {f₁ f₂ : RatFunc ℂ}
    (hf₁ : f₁ ∈ I₁) (hf₂ : f₂ ∈ I₂) : f₁ * f₂ ∈ mulFractionalIdeal I₁ I₂ := by
  change algebraMap _ _ (normalizedEulerPoly I₁ * normalizedEulerPoly I₂) * (f₁ * f₂) ∈
    laurentSubring
  rw [map_mul, show algebraMap (Polynomial ℂ) (RatFunc ℂ) (normalizedEulerPoly I₁) *
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (normalizedEulerPoly I₂) * (f₁ * f₂) =
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) (normalizedEulerPoly I₁) * f₁) *
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) (normalizedEulerPoly I₂) * f₂) by ring]
  exact laurentSubring.mul_mem ((mem_iff_mul_normalizedEulerPoly I₁ f₁).mp hf₁)
    ((mem_iff_mul_normalizedEulerPoly I₂ f₂).mp hf₂)

@[simp, grind =] theorem normalizedEulerPoly_mulFractionalIdeal (I₁ I₂ : LaurentFractionalIdeal) :
    normalizedEulerPoly (mulFractionalIdeal I₁ I₂) =
      normalizedEulerPoly I₁ * normalizedEulerPoly I₂ :=
  normalizedEulerPoly_principalFractionalIdeal _ _

/-- Fractional $\mathbb{C}[X, X^{-1}]$-ideal generated by an arbitrary family $S \subseteq
\mathbb{C}(X)$ with uniform polynomial denominator $D \neq 0$ and containing $1$. -/
noncomputable def spanFractionalIdeal (S : Set (RatFunc ℂ))
    (h1 : (1 : RatFunc ℂ) ∈ S)
    (hD : ∃ D : Polynomial ℂ, D ≠ 0 ∧
      ∀ f ∈ S, algebraMap (Polynomial ℂ) (RatFunc ℂ) D * f ∈ laurentSubring) :
    LaurentFractionalIdeal where
  carrier := (Submodule.span laurentSubring S : Set (RatFunc ℂ))
  zero_mem' := Submodule.zero_mem _
  add_mem' := fun hf hg ↦ Submodule.add_mem _ hf hg
  laurent_mul_mem' := fun {a f} ha hf ↦
    Submodule.smul_mem _ ⟨a, ha⟩ hf
  exists_denom := by
    obtain ⟨D, hD0, hDS⟩ := hD
    refine ⟨D, hD0, fun f hf ↦ ?_⟩
    change f ∈ Submodule.span laurentSubring S at hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hDS x hx
    | zero => simp [laurentSubring.zero_mem]
    | add x y _ _ ihx ihy => rw [mul_add]; exact laurentSubring.add_mem ihx ihy
    | smul a x _ ihx =>
      change algebraMap _ _ D * (a.1 * x) ∈ laurentSubring
      rw [mul_left_comm]; exact laurentSubring.mul_mem a.2 ihx
  one_mem := Submodule.subset_span h1

/-- **Universal GCD Property of `spanFractionalIdeal`**:
For any normalized polynomial $Q \in \mathbb{C}[X]$ ($Q(0) = 1$), $P_{\mathrm{span}(S)} \mid Q$
iff $Q(X) \cdot f \in \mathbb{C}[X, X^{-1}]$ for every generator $f \in S$. -/
theorem normalizedEulerPoly_span_dvd_iff {S : Set (RatFunc ℂ)}
    (h1 : (1 : RatFunc ℂ) ∈ S)
    (hD : ∃ D : Polynomial ℂ, D ≠ 0 ∧
      ∀ f ∈ S, algebraMap (Polynomial ℂ) (RatFunc ℂ) D * f ∈ laurentSubring)
    {Q : Polynomial ℂ} (hQ : Q.eval 0 = 1) :
    normalizedEulerPoly (spanFractionalIdeal S h1 hD) ∣ Q ↔
      ∀ f ∈ S, algebraMap (Polynomial ℂ) (RatFunc ℂ) Q * f ∈ laurentSubring := by
  constructor
  · rintro ⟨R, hR⟩ f hf
    have hmem : f ∈ spanFractionalIdeal S h1 hD := Submodule.subset_span hf
    rw [mem_iff_mul_normalizedEulerPoly] at hmem
    rw [hR, map_mul, mul_comm (algebraMap _ _ (normalizedEulerPoly _)), mul_assoc]
    exact laurentSubring.mul_mem (algebraMap_mem_laurentSubring R) hmem
  · intro hQ_all
    have hle : spanFractionalIdeal S h1 hD ≤ principalFractionalIdeal Q hQ := by
      intro f hf
      change f ∈ Submodule.span laurentSubring S at hf
      induction hf using Submodule.span_induction with
      | mem x hx => exact hQ_all x hx
      | zero => exact (principalFractionalIdeal Q hQ).zero_mem
      | add x y _ _ ihx ihy => exact (principalFractionalIdeal Q hQ).add_mem ihx ihy
      | smul a x _ ihx => exact (principalFractionalIdeal Q hQ).laurent_mul_mem a.2 ihx
    simpa only [normalizedEulerPoly_principalFractionalIdeal] using
      normalizedEulerPoly_dvd_of_le hle

/-- Holomorphy criterion on $\mathrm{Re}(s) > 0$: if every root $\rho$ of `normalizedEulerPoly I`
satisfies $\|\rho\| \ge 1$, then $P_I(q^{-s}) \neq 0$ (hence $L(s, I) \neq 0$ and has no pole)
for all $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 0$. -/
theorem eval_normalizedEulerPoly_ne_zero_of_roots_ge_one {q : ℝ} (hq : 1 < q)
    (I : LaurentFractionalIdeal)
    (hroots : ∀ ρ : ℂ, (normalizedEulerPoly I).eval ρ = 0 → 1 ≤ ‖ρ‖)
    {s : ℂ} (hs : 0 < s.re) :
    (normalizedEulerPoly I).eval ((q : ℂ) ^ (-s)) ≠ 0 := by
  intro h0
  have hge := hroots ((q : ℂ) ^ (-s)) h0
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0 (-s), Complex.neg_re] at hge
  linarith [Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs)]

end FractionalIdeals


/-! ### Section 3: Smooth Principal-Congruence Kirillov Test-Function Theorem -/

section KirillovTestFunction

private lemma embedUpperLeft_mem_principalCongruenceSubgroup {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {m n : ℕ} (hmn : m ≤ n) {N : ℤ} (hN : 1 ≤ N) {h : GL (Fin m) F}
    (hh : h ∈ principalCongruenceSubgroup F m N hN) :
    CasselmanShalika.embedUpperLeft hmn h ∈ principalCongruenceSubgroup F n N hN := by
  have hh' := mem_principalCongruenceSubgroup_iff.mp hh
  refine mem_principalCongruenceSubgroup_iff.mpr ⟨?_, fun i j ↦ ?_⟩
  · have hmem := PaperLib.ZelevinskyLanglands.mem_glIntCompactSubgroup_iff.mp hh'.1
    refine PaperLib.ZelevinskyLanglands.mem_glIntCompactSubgroup_iff.mpr
      ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [CasselmanShalika.embedUpperLeft_apply]
      split_ifs
      · exact hmem.1 _ _
      · exact zero_mem _
      · exact one_mem _
      · exact zero_mem _
    · change ((CasselmanShalika.embedUpperLeft hmn h)⁻¹).val i j ∈ 𝒪[F]
      rw [← map_inv, CasselmanShalika.embedUpperLeft_apply]
      split_ifs
      · exact hmem.2 _ _
      · exact zero_mem _
      · exact one_mem _
      · exact zero_mem _
  · rw [CasselmanShalika.embedUpperLeft_apply]
    by_cases hi : i.1 < m
    · by_cases hj : j.1 < m
      · simp only [hi, hj, ↓reduceDIte]
        have h1 : (1 : Matrix (Fin n) (Fin n) F) i j =
            (1 : Matrix (Fin m) (Fin m) F) ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
          simp only [Matrix.one_apply, Fin.ext_iff]
        rw [h1]
        exact hh'.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩
      · simp only [hi, hj, ↓reduceDIte]
        have hne : i ≠ j := fun heq ↦ hj (heq ▸ hi)
        rw [Matrix.one_apply_ne hne, sub_zero]
        exact ZelevinskyLanglands.zero_mem_valBall N
    · simp only [hi, ↓reduceDIte]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]

private lemma mem_maxUnipotentSubgroup_of_embedUpperLeft {R : Type*} [CommRing R]
    {m n : ℕ} (hmn : m ≤ n) {h : GL (Fin m) R}
    (hu : CasselmanShalika.embedUpperLeft hmn h ∈ AutomorphicForm.maxUnipotentSubgroup R n) :
    h ∈ AutomorphicForm.maxUnipotentSubgroup R m := by
  rw [AutomorphicForm.maxUnipotentSubgroup_def, AutomorphicForm.mem_blockUnipotentSubgroup_iff]
    at hu ⊢
  rcases hu with ⟨hd, hl, hdi, hli⟩
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · have hij' : i = j := hij; subst hij'
    have h1 := hd ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ rfl
    simpa [CasselmanShalika.embedUpperLeft_apply, i.2, Matrix.one_apply, Fin.ext_iff] using h1
  · have h1 := hl ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ ⟨j.1, lt_of_lt_of_le j.2 hmn⟩ hij
    simpa [CasselmanShalika.embedUpperLeft_apply, i.2, j.2] using h1
  · have hij' : i = j := hij; subst hij'
    have h1 := hdi ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ rfl
    have hinv : ((CasselmanShalika.embedUpperLeft hmn h)⁻¹).val
        ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ = h.inv i i := by
      rw [← map_inv, CasselmanShalika.embedUpperLeft_apply]; simp [i.2]
    change h.inv i i = (1 : Matrix (Fin m) (Fin m) R) i i
    rw [← hinv]
    simpa [Matrix.one_apply, Fin.ext_iff] using h1
  · have h1 := hli ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ ⟨j.1, lt_of_lt_of_le j.2 hmn⟩ hij
    have hinv : ((CasselmanShalika.embedUpperLeft hmn h)⁻¹).val
        ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ ⟨j.1, lt_of_lt_of_le j.2 hmn⟩ = h.inv i j := by
      rw [← map_inv, CasselmanShalika.embedUpperLeft_apply]; simp [i.2, j.2]
    change h.inv i j = 0
    rwa [← hinv]

/-- **Mirabolic Collapse for Principal Congruence Subgroups**:
if $\iota_{n-1,n}(h) = u \cdot k$ with $u \in N_n(F)$ and $k \in K_n(N)$ ($n \ge 2$, $N \ge 1$),
then $h$ factors as $h = u' \cdot k'$ with $u' \in N_{n-1}(F)$ and $k' \in K_{n-1}(N)$, and for
any additive character $\psi$ trivial on $\varpi^c \mathcal{O}_F$ with $c \le N$,
$\psi_n(u) = \psi_{n-1}(u')$. -/
theorem principalCongruence_mirabolic_collapse {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} (hn : 2 ≤ n)
    {N : ℤ} (hN : 1 ≤ N) {h : GL (Fin (n - 1)) F}
    {u : AutomorphicForm.maxUnipotentSubgroup F n}
    {k : principalCongruenceSubgroup F n N hN}
    (heq : CasselmanShalika.embedUpperLeft (by omega : n - 1 ≤ n) h =
      (u : GL (Fin n) F) * k.1) :
    ∃ (u' : AutomorphicForm.maxUnipotentSubgroup F (n - 1))
      (k' : principalCongruenceSubgroup F (n - 1) N hN),
      h = (u' : GL (Fin (n - 1)) F) * k'.1 ∧
      ∀ {ψ : AddChar F ℂ} {c : ℤ}, c ≤ N →
        (∀ x ∈ ZelevinskyLanglands.valBall F c, ψ x = 1) →
        PaperLib.ZelevinskyLanglands.genericUnipotentChar F n ψ u =
          PaperLib.ZelevinskyLanglands.genericUnipotentChar F (n - 1) ψ u' := by
  let last : Fin n := ⟨n - 1, by omega⟩
  let u1 : GL (Fin n) F := u.1
  have hu_mem : u1 ∈ AutomorphicForm.maxUnipotentSubgroup F n := u.2
  rw [AutomorphicForm.maxUnipotentSubgroup_def, AutomorphicForm.mem_blockUnipotentSubgroup_iff]
    at hu_mem
  have hu_last : ∀ t : Fin n, (u : GL (Fin n) F).val last t = if t = last then 1 else 0 := by
    intro t
    by_cases ht : t = last
    · subst ht; simpa only [↓reduceIte, Matrix.one_apply_eq] using hu_mem.1 last last rfl
    · have hlt : t < last := lt_of_le_of_ne (by change t.1 ≤ n - 1; omega) ht
      rw [ite_eq_right ht]
      exact hu_mem.2.1 last t hlt
  have hk_last : ∀ j : Fin n, k.1.val last j = if j = last then 1 else 0 := by
    intro j
    have hent := congrArg (fun g : GL (Fin n) F ↦ g.val last j) heq
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single last] at hent
    · rw [hu_last last] at hent
      simp only [↓reduceIte, one_mul, CasselmanShalika.embedUpperLeft_apply] at hent
      have hnot : ¬ last.1 < n - 1 := by simp [last]
      simpa only [hnot, ↓reduceDIte, eq_comm] using hent.symm
    · intro t _ htl; rw [hu_last t, ite_eq_right htl, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ last) hmem
  have hkinv_last : ∀ j : Fin n, k.1.inv last j = if j = last then 1 else 0 := by
    intro j
    have h1 : (k.1.val * k.1.inv) last j = (1 : Matrix (Fin n) (Fin n) F) last j := by
      rw [k.1.val_inv]
    rw [Matrix.mul_apply, Finset.sum_eq_single last] at h1
    · rw [hk_last last] at h1
      simpa only [↓reduceIte, one_mul, Matrix.one_apply, eq_comm] using h1
    · intro t _ htl; rw [hk_last t, ite_eq_right htl, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ last) hmem
  let A : Matrix (Fin (n - 1)) (Fin (n - 1)) F :=
    Matrix.of fun i j ↦ k.1.val ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  let B : Matrix (Fin (n - 1)) (Fin (n - 1)) F :=
    Matrix.of fun i j ↦ k.1.inv ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  have hsum_drop : ∀ (f : Fin n → F), f last = 0 →
      ∑ t : Fin n, f t = ∑ t : Fin (n - 1), f ⟨t.1, by omega⟩ := fun f hfl ↦ by
    have hsub : (Finset.univ : Finset (Fin n)) =
        insert last (Finset.univ.image (Fin.castLE (by omega : n - 1 ≤ n))) := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
      by_cases hx : x = last
      · exact Or.inl hx
      · have hxval : x.1 ≠ n - 1 := fun hval ↦ hx (Fin.ext hval)
        right; exact ⟨⟨x.1, by omega⟩, Fin.ext rfl⟩
    have hnot : last ∉ Finset.univ.image (Fin.castLE (by omega : n - 1 ≤ n)) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro x hx; have := congrArg Fin.val hx; simp [last] at this; omega
    rw [hsub, Finset.sum_insert hnot, hfl, zero_add,
      Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective _ hab)]
    rfl
  have hAB : A * B = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have h1 : (k.1.val * k.1.inv) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ =
        (1 : Matrix (Fin n) (Fin n) F) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by rw [k.1.val_inv]
    have hne : (⟨j.1, by omega⟩ : Fin n) ≠ last := fun heq ↦ by
      have := congrArg Fin.val heq; simp [last] at this; omega
    rw [Matrix.mul_apply, hsum_drop _ (by
      rw [hkinv_last ⟨j.1, by omega⟩, ite_eq_right hne, mul_zero])] at h1
    simpa only [A, B, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff] using h1
  have hBA : B * A = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have h1 : (k.1.inv * k.1.val) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ =
        (1 : Matrix (Fin n) (Fin n) F) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by rw [k.1.inv_val]
    have hne : (⟨j.1, by omega⟩ : Fin n) ≠ last := fun heq ↦ by
      have := congrArg Fin.val heq; simp [last] at this; omega
    rw [Matrix.mul_apply, hsum_drop _ (by
      rw [hk_last ⟨j.1, by omega⟩, ite_eq_right hne, mul_zero])] at h1
    simpa only [A, B, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff] using h1
  let k0 : GL (Fin (n - 1)) F := ⟨A, B, hAB, hBA⟩
  have hk_prop := mem_principalCongruenceSubgroup_iff.mp k.2
  have hk0_mem : k0 ∈ principalCongruenceSubgroup F (n - 1) N hN := by
    have hkint := PaperLib.ZelevinskyLanglands.mem_glIntCompactSubgroup_iff.mp hk_prop.1
    refine mem_principalCongruenceSubgroup_iff.mpr
      ⟨PaperLib.ZelevinskyLanglands.mem_glIntCompactSubgroup_iff.mpr
        ⟨fun i j ↦ hkint.1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩,
         fun i j ↦ hkint.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩⟩, fun i j ↦ ?_⟩
    have h1 : (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) F) i j =
        (1 : Matrix (Fin n) (Fin n) F) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by
      simp only [Matrix.one_apply, Fin.ext_iff]
    rw [h1]
    exact hk_prop.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  let k' : principalCongruenceSubgroup F (n - 1) N hN := ⟨k0, hk0_mem⟩
  let w : GL (Fin n) F := k.1 * (CasselmanShalika.embedUpperLeft (by omega : n - 1 ≤ n) k0)⁻¹
  have hw_cong : w ∈ principalCongruenceSubgroup F n N hN :=
    (principalCongruenceSubgroup F n N hN).mul_mem k.2
      ((principalCongruenceSubgroup F n N hN).inv_mem
        (embedUpperLeft_mem_principalCongruenceSubgroup (by omega) hN hk0_mem))
  have hw_entry : ∀ i j : Fin n, i.1 < n - 1 → j.1 < n - 1 →
      w.val i j = if i = j then 1 else 0 := fun i j hi hj ↦ by
    change (k.1.val * ((CasselmanShalika.embedUpperLeft (by omega : n - 1 ≤ n) k0)⁻¹).val) i j = _
    have hne : last ≠ j := fun heq ↦ by have := congrArg Fin.val heq; simp [last] at this; omega
    rw [← map_inv, Matrix.mul_apply, hsum_drop _ (by
      rw [CasselmanShalika.embedUpperLeft_apply]
      simp [last, hne])]
    have hconv : ∑ t : Fin (n - 1),
        k.1.val i ⟨t.1, by omega⟩ *
          (CasselmanShalika.embedUpperLeft (by omega : n - 1 ≤ n) k0⁻¹).val
            ⟨t.1, by omega⟩ j = (A * B) ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [CasselmanShalika.embedUpperLeft_apply]
      simp only [t.2, hj, ↓reduceDIte, A, B, Matrix.of_apply]; rfl
    rw [hconv, hAB]; simp only [Matrix.one_apply, Fin.ext_iff]
  have hw_last : ∀ j : Fin n, w.val last j = if j = last then 1 else 0 := fun j ↦ by
    change (k.1.val *
      ((CasselmanShalika.embedUpperLeft (by omega : n - 1 ≤ n) k0)⁻¹).val) last j = _
    rw [← map_inv, Matrix.mul_apply, Finset.sum_eq_single last]
    · rw [hk_last last]
      simp only [↓reduceIte, one_mul, CasselmanShalika.embedUpperLeft_apply]
      have hnot : ¬ last.1 < n - 1 := by simp [last]
      simp only [hnot, ↓reduceDIte, eq_comm]
    · intro t _ htl; rw [hk_last t, ite_eq_right htl, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ last) hmem
  have hwinv_entry : ∀ i j : Fin n, i.1 < n - 1 → j.1 < n - 1 →
      w.inv i j = if i = j then 1 else 0 := fun i j hi hj ↦ by
    change ((CasselmanShalika.embedUpperLeft (by omega : n - 1 ≤ n) k0).val * k.1.inv) i j = _
    have hne : last ≠ i := fun heq ↦ by have := congrArg Fin.val heq; simp [last] at this; omega
    rw [Matrix.mul_apply, hsum_drop _ (by
      rw [CasselmanShalika.embedUpperLeft_apply]
      have hnot : ¬ last.1 < n - 1 := by simp [last]
      simp [hi, hnot])]
    have hconv : ∑ t : Fin (n - 1),
        (CasselmanShalika.embedUpperLeft (by omega : n - 1 ≤ n) k0).val i ⟨t.1, by omega⟩ *
          k.1.inv ⟨t.1, by omega⟩ j = (A * B) ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [CasselmanShalika.embedUpperLeft_apply]
      simp only [hi, t.2, ↓reduceDIte, A, B, Matrix.of_apply]; rfl
    rw [hconv, hAB]; simp only [Matrix.one_apply, Fin.ext_iff]
  have hwinv_last : ∀ j : Fin n, w.inv last j = if j = last then 1 else 0 := fun j ↦ by
    change ((CasselmanShalika.embedUpperLeft (by omega : n - 1 ≤ n) k0).val * k.1.inv) last j = _
    rw [Matrix.mul_apply, Finset.sum_eq_single last]
    · rw [CasselmanShalika.embedUpperLeft_apply]
      have hnot : ¬ last.1 < n - 1 := by simp [last]
      simp only [hnot, ↓reduceDIte, ↓reduceIte, one_mul, hkinv_last j]
    · intro t _ htl
      rw [CasselmanShalika.embedUpperLeft_apply]
      have hnot : ¬ last.1 < n - 1 := by simp [last]
      simp only [hnot, ↓reduceDIte, ite_eq_right (Ne.symm htl), zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ last) hmem
  have hw_unip : w ∈ AutomorphicForm.maxUnipotentSubgroup F n := by
    rw [AutomorphicForm.maxUnipotentSubgroup_def, AutomorphicForm.mem_blockUnipotentSubgroup_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · have hij' : i = j := hij; subst hij'
      by_cases hi : i.1 < n - 1
      · rw [hw_entry i i hi hi]; simp
      · have hil : i = last := by ext; simp [last]; omega
        rw [hil, hw_last last]; simp
    · have hij' : j < i := hij
      by_cases hi : i.1 < n - 1
      · have hj : j.1 < n - 1 := lt_trans hij' hi
        rw [hw_entry i j hi hj, ite_eq_right (ne_of_gt hij')]
      · have hil : i = last := by ext; simp [last]; omega
        rw [hil, hw_last j, ite_eq_right (ne_of_lt (hil ▸ hij'))]
    · have hij' : i = j := hij; subst hij'
      by_cases hi : i.1 < n - 1
      · change w.inv i i = (1 : Matrix (Fin n) (Fin n) F) i i
        rw [hwinv_entry i i hi hi]; simp
      · have hil : i = last := by ext; simp [last]; omega
        change w.inv i i = (1 : Matrix (Fin n) (Fin n) F) i i
        rw [hil, hwinv_last last]; simp
    · have hij' : j < i := hij
      by_cases hi : i.1 < n - 1
      · have hj : j.1 < n - 1 := lt_trans hij' hi
        change w.inv i j = 0; rw [hwinv_entry i j hi hj, ite_eq_right (ne_of_gt hij')]
      · have hil : i = last := by ext; simp [last]; omega
        change w.inv i j = 0; rw [hil, hwinv_last j, ite_eq_right (ne_of_lt (hil ▸ hij'))]
  have huw_eq : CasselmanShalika.embedUpperLeft (by omega : n - 1 ≤ n) (h * k0⁻¹) =
      (u : GL (Fin n) F) * w := by
    rw [map_mul, map_inv, heq, mul_assoc]
  have hu'_mem : h * k0⁻¹ ∈ AutomorphicForm.maxUnipotentSubgroup F (n - 1) := by
    apply mem_maxUnipotentSubgroup_of_embedUpperLeft (by omega : n - 1 ≤ n)
    rw [huw_eq]
    exact Subgroup.mul_mem _ u.2 hw_unip
  let u' : AutomorphicForm.maxUnipotentSubgroup F (n - 1) := ⟨h * k0⁻¹, hu'_mem⟩
  refine ⟨u', k', by simp [u', k'], fun {ψ c} hcN hc_triv ↦ ?_⟩
  have hw1 : PaperLib.ZelevinskyLanglands.genericUnipotentChar F n ψ ⟨w, hw_unip⟩ = 1 :=
    genericUnipotentChar_eq_one_of_mem_principalCongruenceSubgroup hN hcN hc_triv hw_cong
  have hchar_emb : PaperLib.ZelevinskyLanglands.genericUnipotentChar F n ψ
      ⟨(u : GL (Fin n) F) * w, Subgroup.mul_mem _ u.2 hw_unip⟩ =
      PaperLib.ZelevinskyLanglands.genericUnipotentChar F (n - 1) ψ u' := by
    have hu'_ut : (u' : GL (Fin (n - 1)) F) ∈ TauCeti.upperUnitriangularGroup (Fin (n - 1)) F := by
      rw [← CasselmanShalika.maxUnipotentSubgroup_eq_upperUnitriangularGroup]; exact u'.2
    have hcs := CasselmanShalika.genericUnipotentChar_embedUpperLeft (by omega : n - 1 ≤ n) ψ
      ⟨u'.1, hu'_ut⟩
    have hval : (⟨(u : GL (Fin n) F) * w, Subgroup.mul_mem _ u.2 hw_unip⟩ :
        AutomorphicForm.maxUnipotentSubgroup F n).1 =
        CasselmanShalika.embedUpperLeft (by omega : n - 1 ≤ n) u'.1 := huw_eq.symm
    rw [PaperLib.ZelevinskyLanglands.genericUnipotentChar_apply,
      PaperLib.ZelevinskyLanglands.genericUnipotentChar_apply, hval]
    simpa [CasselmanShalika.genericUnipotentChar_apply] using hcs
  have hmul_char : PaperLib.ZelevinskyLanglands.genericUnipotentChar F n ψ
      ⟨(u : GL (Fin n) F) * w, Subgroup.mul_mem _ u.2 hw_unip⟩ =
      PaperLib.ZelevinskyLanglands.genericUnipotentChar F n ψ u *
        PaperLib.ZelevinskyLanglands.genericUnipotentChar F n ψ ⟨w, hw_unip⟩ :=
    map_mul (PaperLib.ZelevinskyLanglands.genericUnipotentChar F n ψ) u ⟨w, hw_unip⟩
  rw [hmul_char, hw1, mul_one] at hchar_emb
  exact hchar_emb

/-- **Pointwise Collapse of the JPSS Integrand for `congruenceWhittakerTest`**:
for $n \ge 2$, $N \ge \max(1, c)$, and
$W_1 = \mathrm{congruenceWhittakerTest}(n, \psi, K_n(N), c_0)$,
the $\mathrm{GL}_n \times \mathrm{GL}_{n-1}$ JPSS integrand on $\mathrm{GL}_{n-1}(F)$ equals the
$s$-independent constant $c_0 W_2(1)$ on $N_{n-1}(F) \cdot K_{n-1}(N)$ and $0$ outside. -/
theorem congruenceWhittakerTest_jpss_integrand {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} (hn : 2 ≤ n)
    {ψ : AddChar F ℂ} (hψ : ZelevinskyLanglands.IsSmoothUnitaryChar ψ)
    {c N : ℤ} (hN : 1 ≤ N) (hcN : c ≤ N)
    (hc_triv : ∀ x ∈ ZelevinskyLanglands.valBall F c, ψ x = 1)
    {W₂ : GL (Fin (n - 1)) F → ℂ}
    (hW₂_L : ∀ (u : AutomorphicForm.maxUnipotentSubgroup F (n - 1)) (h : GL (Fin (n - 1)) F),
      W₂ ((u : GL (Fin (n - 1)) F) * h) =
        (PaperLib.ZelevinskyLanglands.genericUnipotentChar F (n - 1) ψ u)⁻¹ * W₂ h)
    (hW₂_R : ∀ k ∈ principalCongruenceSubgroup F (n - 1) N hN,
      ∀ h : GL (Fin (n - 1)) F, W₂ (h * k) = W₂ h)
    (c₀ : ℂ) (h : GL (Fin (n - 1)) F) (s : ℂ) :
    ((∃ (u : AutomorphicForm.maxUnipotentSubgroup F (n - 1))
        (k : principalCongruenceSubgroup F (n - 1) N hN),
        h = (u : GL (Fin (n - 1)) F) * k.1) →
      congruenceWhittakerTest n ψ (principalCongruenceSubgroup F n N hN) c₀
          (CasselmanShalika.embedUpperLeft (by omega : n - 1 ≤ n) h) * W₂ h *
        (PaperLib.ZelevinskyLanglands.nuComplexChar F (n - 1) (s - 1 / 2) h : ℂ) = c₀ * W₂ 1) ∧
    ((¬ ∃ (u : AutomorphicForm.maxUnipotentSubgroup F (n - 1))
        (k : principalCongruenceSubgroup F (n - 1) N hN),
        h = (u : GL (Fin (n - 1)) F) * k.1) →
      congruenceWhittakerTest n ψ (principalCongruenceSubgroup F n N hN) c₀
          (CasselmanShalika.embedUpperLeft (by omega : n - 1 ≤ n) h) * W₂ h *
        (PaperLib.ZelevinskyLanglands.nuComplexChar F (n - 1) (s - 1 / 2) h : ℂ) = 0) := by
  have hψK : ∀ u : AutomorphicForm.maxUnipotentSubgroup F n,
      (u : GL (Fin n) F) ∈ principalCongruenceSubgroup F n N hN →
      PaperLib.ZelevinskyLanglands.genericUnipotentChar F n ψ u = 1 :=
    fun _ hu ↦ genericUnipotentChar_eq_one_of_mem_principalCongruenceSubgroup hN hcN hc_triv hu
  have hdet_one_unip : ∀ u : AutomorphicForm.maxUnipotentSubgroup F (n - 1),
      PaperLib.ZelevinskyLanglands.nuChar F (n - 1) (u : GL (Fin (n - 1)) F) = 1 := fun u ↦ by
    have hu_ut : (u : GL (Fin (n - 1)) F) ∈ TauCeti.upperUnitriangularGroup (Fin (n - 1)) F := by
      rw [← CasselmanShalika.maxUnipotentSubgroup_eq_upperUnitriangularGroup]; exact u.2
    have hdet : ((u : GL (Fin (n - 1)) F).det : F) = 1 := by
      change (⟨u.1, hu_ut⟩ : TauCeti.upperUnitriangularGroup (Fin (n - 1)) F).1.val.det = 1
      rw [Matrix.det_of_isUpperTriangular
        (TauCeti.UpperUnitriangularGroup.isUpperTriangular ⟨u.1, hu_ut⟩)]
      exact Finset.prod_eq_one fun i _ ↦ TauCeti.UpperUnitriangularGroup.apply_diag ⟨u.1, hu_ut⟩ i
    rw [PaperLib.ZelevinskyLanglands.nuChar_apply, hdet, map_one]; exact NNRat.cast_one
  have hdet_one_K : ∀ k : principalCongruenceSubgroup F (n - 1) N hN,
      PaperLib.ZelevinskyLanglands.nuChar F (n - 1) k.1 = 1 := fun k ↦ by
    have hmem := PaperLib.ZelevinskyLanglands.mem_glIntCompactSubgroup_iff.mp
      (mem_principalCongruenceSubgroup_iff.mp k.2).1
    have hdet_int : ((k.1).det : F) ∈ 𝒪[F] := by
      change (k.1.val).det ∈ 𝒪[F]
      rw [Matrix.det_apply]
      exact sum_mem fun σ _ ↦ zsmul_mem (prod_mem fun i _ ↦ hmem.1 (σ i) i) _
    have hdet_inv : ((k.1)⁻¹.det : F) ∈ 𝒪[F] := by
      change (k.1.inv).det ∈ 𝒪[F]
      rw [Matrix.det_apply]
      exact sum_mem fun σ _ ↦ zsmul_mem (prod_mem fun i _ ↦ hmem.2 (σ i) i) _
    have hval1 : TauCeti.normalizedAbsoluteValue F ((k.1).det : F) = 1 := by
      have hle_of_int : ∀ x : F, x ∈ 𝒪[F] → TauCeti.normalizedAbsoluteValue F x ≤ 1 := fun x hx ↦ by
        have hx0 : x ∈ ZelevinskyLanglands.valBall F 0 := by
          rwa [ZelevinskyLanglands.valBall_zero]
        simpa using (ZelevinskyLanglands.mem_valBall_iff_normalizedAbsoluteValue_le (F := F)).mp hx0
      have hle1 : TauCeti.normalizedAbsoluteValue F ((k.1).det : F) ≤ 1 := hle_of_int _ hdet_int
      have hle2 : TauCeti.normalizedAbsoluteValue F ((k.1)⁻¹.det : F) ≤ 1 := hle_of_int _ hdet_inv
      have hmul : TauCeti.normalizedAbsoluteValue F ((k.1).det : F) *
          TauCeti.normalizedAbsoluteValue F ((k.1)⁻¹.det : F) = 1 := by
        rw [← map_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, map_one]
      have hge1 : 1 ≤ TauCeti.normalizedAbsoluteValue F ((k.1).det : F) := by
        have h := mul_le_mul_of_nonneg_left hle2
          (show (0 : ℚ≥0) ≤ TauCeti.normalizedAbsoluteValue F ((k.1).det : F) from by positivity)
        rwa [hmul, mul_one] at h
      exact le_antisymm hle1 hge1
    rw [PaperLib.ZelevinskyLanglands.nuChar_apply, hval1]; exact NNRat.cast_one
  constructor
  · rintro ⟨u, k, rfl⟩
    have hu_ut : (u : GL (Fin (n - 1)) F) ∈ TauCeti.upperUnitriangularGroup (Fin (n - 1)) F := by
      rw [← CasselmanShalika.maxUnipotentSubgroup_eq_upperUnitriangularGroup]; exact u.2
    have hu_emb_unip : CasselmanShalika.embedUpperLeft (by omega : n - 1 ≤ n)
        (u : GL (Fin (n - 1)) F) ∈ AutomorphicForm.maxUnipotentSubgroup F n := by
      rw [CasselmanShalika.maxUnipotentSubgroup_eq_upperUnitriangularGroup]
      exact CasselmanShalika.embedUpperLeft_mem_upperUnitriangular _ ⟨u.1, hu_ut⟩
    have hk_emb : CasselmanShalika.embedUpperLeft (by omega : n - 1 ≤ n) k.1 ∈
        principalCongruenceSubgroup F n N hN :=
      embedUpperLeft_mem_principalCongruenceSubgroup (by omega) hN k.2
    have hW1 : congruenceWhittakerTest n ψ (principalCongruenceSubgroup F n N hN) c₀
          (CasselmanShalika.embedUpperLeft (by omega : n - 1 ≤ n)
            ((u : GL (Fin (n - 1)) F) * k.1)) =
        c₀ * PaperLib.ZelevinskyLanglands.genericUnipotentChar F (n - 1) ψ u := by
      rw [map_mul]
      change congruenceWhittakerTest n ψ (principalCongruenceSubgroup F n N hN) c₀
        ((⟨_, hu_emb_unip⟩ : AutomorphicForm.maxUnipotentSubgroup F n).1 *
          (⟨_, hk_emb⟩ : principalCongruenceSubgroup F n N hN).1) = _
      rw [congruenceWhittakerTest_apply_mul hψK]
      congr 1
      simpa [PaperLib.ZelevinskyLanglands.genericUnipotentChar_apply,
        CasselmanShalika.genericUnipotentChar_apply] using
        CasselmanShalika.genericUnipotentChar_embedUpperLeft (by omega : n - 1 ≤ n) ψ ⟨u.1, hu_ut⟩
    have hW2 : W₂ ((u : GL (Fin (n - 1)) F) * k.1) =
        (PaperLib.ZelevinskyLanglands.genericUnipotentChar F (n - 1) ψ u)⁻¹ * W₂ 1 := by
      rw [hW₂_L u k.1, ← one_mul k.1, hW₂_R k.1 k.2 1]
    have hnu : (PaperLib.ZelevinskyLanglands.nuComplexChar F (n - 1) (s - 1 / 2)
        ((u : GL (Fin (n - 1)) F) * k.1) : ℂ) = 1 := by
      rw [PaperLib.ZelevinskyLanglands.coe_nuComplexChar, map_mul, hdet_one_unip u,
        hdet_one_K k, mul_one, NNReal.coe_one, Complex.ofReal_one, Complex.one_cpow]
    have hne : PaperLib.ZelevinskyLanglands.genericUnipotentChar F (n - 1) ψ u ≠ 0 := by
      rw [PaperLib.ZelevinskyLanglands.genericUnipotentChar_apply]
      have hunit : ‖ψ (AutomorphicForm.superdiagSum u.1.val)‖ = 1 :=
        ((ZelevinskyLanglands.isSmoothUnitaryChar_def ψ).mp hψ).2.1 _
      exact norm_pos_iff.mp (by rw [hunit]; norm_num)
    rw [hW1, hW2, hnu, mul_one]
    field_simp [hne]
  · intro hnot
    have hnot' : ¬ ∃ (u : AutomorphicForm.maxUnipotentSubgroup F n)
        (k : principalCongruenceSubgroup F n N hN),
        CasselmanShalika.embedUpperLeft (by omega : n - 1 ≤ n) h = (u : GL (Fin n) F) * k.1 := by
      rintro ⟨u, k, heq⟩
      obtain ⟨u', k', hh, _⟩ := principalCongruence_mirabolic_collapse hn hN heq
      exact hnot ⟨u', k', hh⟩
    rw [congruenceWhittakerTest_eq_zero c₀ hnot', zero_mul, zero_mul]

/-- **Explicit Smooth Kirillov Test-Function Theorem on $\mathrm{GL}_n \times \mathrm{GL}_{n-1}$
($n \ge 2$)**: given any nontrivial smooth unitary additive character $\psi$, any smooth
$(N_{n-1}, \psi_{n-1}^{-1})$-Whittaker function $W_2$ on $\mathrm{GL}_{n-1}(F)$ with
$W_2(1) \neq 0$, and any measure $\mu$ on $N_{n-1} \backslash \mathrm{GL}_{n-1}(F)$ assigning
positive finite volume to the image of every compact open subgroup of $\mathrm{GL}_{n-1}(F)$,
there exist compact open principal congruence subgroups $K_n \le \mathrm{GL}_n(\mathcal{O}_F)$
and $K' \le \mathrm{GL}_{n-1}(\mathcal{O}_F)$ and a genuinely smooth $(N_n, \psi_n)$-Whittaker
function $W_1 \colon \mathrm{GL}_n(F) \to \mathbb{C}$ supported on $N_n(F) \cdot K_n$ such that
the unequal-rank JPSS integral of $(W_1, W_2)$ equals $1$ identically for all $s \in \mathbb{C}$. -/
theorem exists_kirillovTestWhittaker_jpss_eq_one {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} (hn : 2 ≤ n)
    {ψ : AddChar F ℂ} (hψ : ZelevinskyLanglands.IsSmoothUnitaryChar ψ)
    {W₂ : GL (Fin (n - 1)) F → ℂ}
    (hW₂_L : ∀ (u : AutomorphicForm.maxUnipotentSubgroup F (n - 1)) (h : GL (Fin (n - 1)) F),
      W₂ ((u : GL (Fin (n - 1)) F) * h) =
        (PaperLib.ZelevinskyLanglands.genericUnipotentChar F (n - 1) ψ u)⁻¹ * W₂ h)
    (hW₂_R : ∃ K : OpenSubgroup (GL (Fin (n - 1)) F), IsCompact (K : Set (GL (Fin (n - 1)) F)) ∧
      ∀ k ∈ K, ∀ h : GL (Fin (n - 1)) F, W₂ (h * k) = W₂ h)
    (hW₂_one : W₂ 1 ≠ 0)
    [MeasurableSpace (AutomorphicForm.RightCosetQuotient
      (AutomorphicForm.maxUnipotentSubgroup F (n - 1)))]
    (μ : Measure (AutomorphicForm.RightCosetQuotient
      (AutomorphicForm.maxUnipotentSubgroup F (n - 1))))
    (hμ_open : ∀ K' : OpenSubgroup (GL (Fin (n - 1)) F),
      IsCompact (K' : Set (GL (Fin (n - 1)) F)) →
      let S := Quotient.mk (QuotientGroup.rightRel
        (AutomorphicForm.maxUnipotentSubgroup F (n - 1))) '' (K' : Set (GL (Fin (n - 1)) F))
      MeasurableSet S ∧ 0 < μ S ∧ μ S < ⊤) :
    ∃ (K_n : OpenSubgroup (GL (Fin n) F)) (K' : OpenSubgroup (GL (Fin (n - 1)) F))
      (W₁ : GL (Fin n) F → ℂ),
      IsCompact (K_n : Set (GL (Fin n) F)) ∧
      K_n.toSubgroup ≤ PaperLib.ZelevinskyLanglands.glIntCompactSubgroup F n ∧
      IsCompact (K' : Set (GL (Fin (n - 1)) F)) ∧
      K'.toSubgroup ≤ PaperLib.ZelevinskyLanglands.glIntCompactSubgroup F (n - 1) ∧
      IsSmoothWhittaker F n ψ W₁ ∧
      (∀ g : GL (Fin n) F, W₁ g ≠ 0 →
        ∃ (u : AutomorphicForm.maxUnipotentSubgroup F n) (k : K_n),
          g = (u : GL (Fin n) F) * k.1) ∧
      ∀ s : ℂ,
        ∫ z : AutomorphicForm.RightCosetQuotient
            (AutomorphicForm.maxUnipotentSubgroup F (n - 1)),
          AutomorphicForm.leftCosetEval (AutomorphicForm.maxUnipotentSubgroup F (n - 1))
            (fun h ↦ W₁ (CasselmanShalika.embedUpperLeft (by omega : n - 1 ≤ n) h) * W₂ h *
              (PaperLib.ZelevinskyLanglands.nuComplexChar F (n - 1) (s - 1 / 2) h : ℂ))
            z ∂μ = 1 := by
  classical
  obtain ⟨K, _, hKR⟩ := hW₂_R
  obtain ⟨c, hc_triv, _⟩ := ZelevinskyLanglands.exists_conductor hψ
  obtain ⟨N₀, hN₀, hKN₀⟩ := exists_principalCongruenceSubgroup_le K
  let N : ℤ := max N₀ c
  have hN : 1 ≤ N := le_trans hN₀ (le_max_left _ _)
  have hcN : c ≤ N := le_max_right _ _
  have hN₀N : N₀ ≤ N := le_max_left _ _
  let K_n : OpenSubgroup (GL (Fin n) F) := principalCongruenceSubgroup F n N hN
  let K' : OpenSubgroup (GL (Fin (n - 1)) F) := principalCongruenceSubgroup F (n - 1) N hN
  have hK'_le_K : K' ≤ K := fun g hg ↦ by
    have hg' := mem_principalCongruenceSubgroup_iff.mp hg
    exact hKN₀ (mem_principalCongruenceSubgroup_iff.mpr ⟨hg'.1, fun i j ↦
      ZelevinskyLanglands.valBall_antitone hN₀N (hg'.2 i j)⟩)
  have hK_n_comp : IsCompact (K_n : Set (GL (Fin n) F)) :=
    isCompact_principalCongruenceSubgroup n N hN
  have hK'_comp : IsCompact (K' : Set (GL (Fin (n - 1)) F)) :=
    isCompact_principalCongruenceSubgroup (n - 1) N hN
  let S : Set (AutomorphicForm.RightCosetQuotient
      (AutomorphicForm.maxUnipotentSubgroup F (n - 1))) :=
    Quotient.mk (QuotientGroup.rightRel (AutomorphicForm.maxUnipotentSubgroup F (n - 1))) ''
      (K' : Set (GL (Fin (n - 1)) F))
  obtain ⟨hS_meas, hS_pos, hS_lt⟩ := hμ_open K' hK'_comp
  have hμ_ne : ((μ.real S : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Measure.real]
    exact ENNReal.toReal_ne_zero.mpr ⟨hS_pos.ne', hS_lt.ne⟩
  let c₀ : ℂ := (W₂ 1 * ((μ.real S : ℝ) : ℂ))⁻¹
  let W₁ : GL (Fin n) F → ℂ := congruenceWhittakerTest n ψ K_n c₀
  have hψK : ∀ u : AutomorphicForm.maxUnipotentSubgroup F n,
      (u : GL (Fin n) F) ∈ K_n →
        PaperLib.ZelevinskyLanglands.genericUnipotentChar F n ψ u = 1 :=
    fun _ hu ↦ genericUnipotentChar_eq_one_of_mem_principalCongruenceSubgroup hN hcN hc_triv hu
  refine ⟨K_n, K', W₁, hK_n_comp, principalCongruenceSubgroup_le_glInt n N hN, hK'_comp,
    principalCongruenceSubgroup_le_glInt (n - 1) N hN,
    isSmoothWhittaker_congruenceWhittakerTest hK_n_comp hψK c₀,
    fun g hg ↦ by_contra fun hnot ↦ hg (congruenceWhittakerTest_eq_zero c₀ hnot), fun s ↦ ?_⟩
  let F_int : GL (Fin (n - 1)) F → ℂ := fun h ↦
    W₁ (CasselmanShalika.embedUpperLeft (by omega : n - 1 ≤ n) h) * W₂ h *
      (PaperLib.ZelevinskyLanglands.nuComplexChar F (n - 1) (s - 1 / 2) h : ℂ)
  have hF_eval : ∀ h : GL (Fin (n - 1)) F,
      F_int h = if ∃ (u : AutomorphicForm.maxUnipotentSubgroup F (n - 1)) (k : K'),
          h = (u : GL (Fin (n - 1)) F) * k.1 then c₀ * W₂ 1 else 0 := fun h ↦ by
    have hpair := congruenceWhittakerTest_jpss_integrand hn hψ hN hcN hc_triv hW₂_L
      (fun k hk g ↦ hKR k (hK'_le_K hk) g) c₀ h s
    by_cases hex : ∃ (u : AutomorphicForm.maxUnipotentSubgroup F (n - 1)) (k : K'),
        h = (u : GL (Fin (n - 1)) F) * k.1
    · simp only [hex, ↓reduceIte]; exact hpair.1 hex
    · simp only [hex, ↓reduceIte]; exact hpair.2 hex
  have hF_inv : AutomorphicForm.IsLeftSubgroupInvariant
      (AutomorphicForm.maxUnipotentSubgroup F (n - 1)) F_int := by
    intro u hu h
    rw [hF_eval (u * h), hF_eval h]
    have hiff :
        (∃ (u₁ : AutomorphicForm.maxUnipotentSubgroup F (n - 1)) (k : K'),
          u * h = (u₁ : GL (Fin (n - 1)) F) * k.1) ↔
        (∃ (u₁ : AutomorphicForm.maxUnipotentSubgroup F (n - 1)) (k : K'),
          h = (u₁ : GL (Fin (n - 1)) F) * k.1) := by
      constructor
      · rintro ⟨u₁, k, heq⟩
        refine ⟨⟨u, hu⟩⁻¹ * u₁, k, ?_⟩
        have := congrArg (fun x ↦ u⁻¹ * x) heq
        simpa [mul_assoc] using this
      · rintro ⟨u₁, k, heq⟩
        exact ⟨⟨u, hu⟩ * u₁, k, by simp [heq, mul_assoc]⟩
    simp only [hiff]
  have hcoset_eq : ∀ z : AutomorphicForm.RightCosetQuotient
      (AutomorphicForm.maxUnipotentSubgroup F (n - 1)),
      AutomorphicForm.leftCosetEval (AutomorphicForm.maxUnipotentSubgroup F (n - 1)) F_int z =
        S.indicator (fun _ ↦ c₀ * W₂ 1) z := by
    intro z
    induction z using Quotient.inductionOn with
    | h h =>
      rw [AutomorphicForm.leftCosetEval_mk hF_inv h, hF_eval h]
      have hmem_S : Quotient.mk (QuotientGroup.rightRel
            (AutomorphicForm.maxUnipotentSubgroup F (n - 1))) h ∈ S ↔
          ∃ (u : AutomorphicForm.maxUnipotentSubgroup F (n - 1)) (k : K'),
            h = (u : GL (Fin (n - 1)) F) * k.1 := by
        constructor
        · rintro ⟨k, hk, hq⟩
          have hrel : QuotientGroup.rightRel (AutomorphicForm.maxUnipotentSubgroup F (n - 1)) k h :=
            Quotient.exact hq
          rw [QuotientGroup.rightRel_apply] at hrel
          exact ⟨⟨h * k⁻¹, hrel⟩, ⟨k, hk⟩, by simp [mul_assoc]⟩
        · rintro ⟨u, k, rfl⟩
          refine ⟨k.1, k.2, Quotient.sound ?_⟩
          change QuotientGroup.rightRel (AutomorphicForm.maxUnipotentSubgroup F (n - 1)) k.1
            ((u : GL (Fin (n - 1)) F) * k.1)
          rw [QuotientGroup.rightRel_apply]
          have : (u : GL (Fin (n - 1)) F) * k.1 * k.1⁻¹ = u.1 := by simp [mul_assoc]
          rw [this]; exact u.2
      by_cases hm : Quotient.mk (QuotientGroup.rightRel
          (AutomorphicForm.maxUnipotentSubgroup F (n - 1))) h ∈ S
      · rw [Set.indicator_of_mem hm]; simp only [hmem_S.mp hm, ↓reduceIte]
      · rw [Set.indicator_of_notMem hm]; simp only [mt hmem_S.mpr hm, ↓reduceIte]
  change ∫ z, AutomorphicForm.leftCosetEval
    (AutomorphicForm.maxUnipotentSubgroup F (n - 1)) F_int z ∂μ = 1
  simp_rw [hcoset_eq]
  rw [MeasureTheory.integral_indicator hS_meas, MeasureTheory.setIntegral_const, Complex.real_smul]
  dsimp only [c₀]
  field_simp [hW₂_one, hμ_ne]
  rfl

end KirillovTestFunction

end PaperLib.LocalRankinSelberg
