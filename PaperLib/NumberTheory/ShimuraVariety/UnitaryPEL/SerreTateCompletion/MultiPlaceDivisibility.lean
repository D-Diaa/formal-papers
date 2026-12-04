/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.UnitaryShimura.HasseJetCore.LogTorusDeriv
public import PaperLib.NumberTheory.UnitaryShimura.SerreTateCompletion.HasseDivisibility
public import PaperLib.NumberTheory.UnitaryShimura.SerreTateCompletion.PrimitiveSeriesNorm
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Norm.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Place Supersingular Lubin--Tate and Unramified PEL Serre--Tate Jet Divisibility

Formalizes the local-to-global divisibility theory for Serre--Tate and Lubin--Tate formal-group
Taylor jets across finite sets of supersingular inert primes and ordinary split places of a
number field `E`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Height-$h$ Lubin--Tate formal logarithms and compositional inversion**:
   Constructs the canonical Honda height-$h$ Lubin--Tate logarithm `lubinTateLog K p h`, purely
   algebraic formal power-series composition `formalCompose`, and the exact compositional inverse
   `formalInverseSeries` via finite-degree truncations `formalInverseTrunc`. Proves the
   unconditional $v$-adic formal-inversion valuation bound
   `v(coeff n G) ≤ v(p) ^ (-⌊(n - 1) / (p^h - 1)⌋)` and exact attainment `coeff (p^h) G = -1 / p`.
2. **Height-$2$ Weierstrass Cartier jumps and ordinary Serre--Tate integrality bridges**:
   Proves the Weierstrass distinguished-series valuation staircase `w - ⌊k / d⌋` for powers of a
   degree-$d$ Lubin--Tate $[p]$-endomorphism, and connects ordinary split-place integrality to
   Katz--Serre--Tate invariant derivations (`LogTorusDeriv`), ordinary Hasse formal division
   (`HasseDivisibility`), and prime-primitive content conservation (`PrimitiveSeriesNorm`).
3. **Data-only `MultiPlaceJetProfile` and global inert-prime vanishing ideal**:
   Defines the data-only profile `MultiPlaceJetProfile`, standalone predicates
   `HasLocalLubinTateCartierJump` and `HasSplitPlaceIntegralExpansion`, and the global integral
   vanishing ideal `globalSerreTateIdeal`, establishing
   `multiPlace_inertPrime_vanishingIdeal_exists`, its exact norm formula, matrix extension, and
   unconditional defect-cleared divisibility.

## Main definitions

* `lubinTateDefectExp`, `supersingularDefectExp`, `cartierJumpLower`
* `lubinTateLog`, `formalComposeCoeff`, `formalCompose`
* `IsFormalInverseSeries`, `formalInverseTrunc`, `formalInverseSeries`
* `HasLubinTateLogBound`, `IsWeierstrassDistinguishedAt`
* `MultiPlaceJetBundle`, `MultiPlaceJetProfile`, `netCartierExp`, `globalSerreTateIdeal`
* `HasLocalLubinTateCartierJump`, `HasSplitPlaceIntegralExpansion`

## Main results

* `isFormalInverseSeries_formalInverseSeries`, `coeff_pow_formalInverseSeries_lubinTateLog`
* `valuation_coeff_formalInverse_le`, `valuation_coeff_formalInverseSeries_le`
* `valuation_formalComposeCoeff_le_of_lubinTate`
* `valuation_coeff_pow_le_of_isWeierstrassDistinguishedAt`
* `valuation_originEval_serreTateMultiDeriv_le_one`
* `coeff_hasseFormalDiv_mem_prime_of_primitive_mul`
* `multiPlace_inertPrime_vanishingIdeal_exists`
* `multiPlace_inertPrime_matrix_vanishingIdeal_exists`
* `multiPlace_inertPrime_scaled_mem_cartierIdeal`

## References

* N. M. Katz, *Serre--Tate local moduli*, in *Surfaces Algébriques*, Lecture Notes in Mathematics
  **868**, Springer, 1981, pp. 138--202 (MR0638599).
* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. (2) **81**
  (1965), 380--387 (MR0172878).
* J.-P. Serre and J. Tate, *Good reduction of abelian varieties*, Ann. of Math. (2) **88**
  (1968), 492--517 (MR0236190).
* B. H. Gross and M. J. Hopkins, *Equivariant vector bundles on the Lubin--Tate moduli space*,
  Contemp. Math. **158** (1994), 23--88 (MR1263712).
-/

public section
noncomputable section

open Finset Ideal IsDedekindDomain NumberField PowerSeries
open NumberTheory.UnitaryShimura.HasseJetTransversality
open UnitaryShimura.SerreTateCompletion.HasseDivisibility
open UnitaryShimura.SerreTateCompletion.PrimitiveSeriesNorm
open scoped BigOperators nonZeroDivisors

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.SerreTateCompletion

/-! ### 1. Height-$h$ Lubin--Tate Formal Logarithms and Compositional Inversion -/

section LubinTateFormalInversion

/-- The height-$h$ Lubin--Tate formal-inversion valuation defect exponent
$\lfloor (a - 1) / (p^h - 1) \rfloor$ at derivative order `a` and prime `p`. -/
@[expose] def lubinTateDefectExp (h a p : ℕ) : ℕ :=
  (a - 1) / (p ^ h - 1)

/-- The supersingular (height-$2$) Lubin--Tate formal-inversion valuation defect exponent
$\lfloor (a - 1) / (p^2 - 1) \rfloor$ at derivative order `a` and inert prime `p`. -/
@[expose] def supersingularDefectExp (a p : ℕ) : ℕ :=
  lubinTateDefectExp 2 a p

/-- The discrete height-$2$ Cartier jump exponent $w - \lfloor a / p^2 \rfloor$ associated to a
jet threshold `w`, derivative order `a`, and inert prime `p`. -/
@[expose] def cartierJumpLower (w a p : ℕ) : ℕ :=
  w - a / p ^ 2

/-- Explicit formula for `lubinTateDefectExp`. -/
theorem lubinTateDefectExp_eq (h a p : ℕ) :
    lubinTateDefectExp h a p = (a - 1) / (p ^ h - 1) := rfl

/-- Explicit formula for `supersingularDefectExp`. -/
theorem supersingularDefectExp_eq (a p : ℕ) :
    supersingularDefectExp a p = (a - 1) / (p ^ 2 - 1) := rfl

/-- Explicit formula for `cartierJumpLower`. -/
theorem cartierJumpLower_eq (w a p : ℕ) :
    cartierJumpLower w a p = w - a / p ^ 2 := rfl

/-- For jet order `a = 0`, the Lubin--Tate formal-inversion defect exponent vanishes. -/
@[simp] theorem lubinTateDefectExp_zero (h p : ℕ) :
    lubinTateDefectExp h 0 p = 0 := by
  simp [lubinTateDefectExp]

/-- For jet order `a = 1`, the Lubin--Tate formal-inversion defect exponent vanishes. -/
@[simp] theorem lubinTateDefectExp_one (h p : ℕ) :
    lubinTateDefectExp h 1 p = 0 := by
  simp [lubinTateDefectExp]

/-- For `a < p ^ h`, the height-$h$ Lubin--Tate formal-inversion defect vanishes. -/
theorem lubinTateDefectExp_eq_zero_of_lt_pow {h a p : ℕ} (ha : a < p ^ h) :
    lubinTateDefectExp h a p = 0 := by
  unfold lubinTateDefectExp
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · exact Nat.div_eq_of_lt (by omega)

/-- For `a < p ^ 2`, the supersingular height-$2$ formal-inversion defect vanishes identically. -/
theorem supersingularDefectExp_eq_zero_of_lt_sq {a p : ℕ} (ha : a < p ^ 2) :
    supersingularDefectExp a p = 0 :=
  lubinTateDefectExp_eq_zero_of_lt_pow ha

/-- At the critical order `a = p ^ h` (`2 ≤ p`, `1 ≤ h`), the height-$h$ defect equals `1`. -/
theorem lubinTateDefectExp_pow {h p : ℕ} (hp : 2 ≤ p) (hh : 1 ≤ h) :
    lubinTateDefectExp h (p ^ h) p = 1 := by
  have hpow : 2 ≤ p ^ h :=
    hp.trans ((pow_one p).symm.trans_le (Nat.pow_le_pow_right (by omega) hh))
  unfold lubinTateDefectExp
  exact Nat.div_self (by omega)

/-- At `a = p ^ 2` (`2 ≤ p`), the supersingular height-$2$ formal-inversion defect equals `1`. -/
theorem supersingularDefectExp_sq {p : ℕ} (hp : 2 ≤ p) :
    supersingularDefectExp (p ^ 2) p = 1 :=
  lubinTateDefectExp_pow hp (by omega)

/-- Monotonicity of `lubinTateDefectExp` in the jet order `a`. -/
@[gcongr] theorem lubinTateDefectExp_mono {h p a₁ a₂ : ℕ} (hle : a₁ ≤ a₂) :
    lubinTateDefectExp h a₁ p ≤ lubinTateDefectExp h a₂ p :=
  Nat.div_le_div_right (Nat.sub_le_sub_right hle 1)

private lemma nat_div_add_div_le (a b d : ℕ) : a / d + b / d ≤ (a + b) / d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd), Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self a d) (Nat.div_mul_le_self b d)

private lemma mul_sub_one_le_pow_sub_one {q : ℕ} (hq : 2 ≤ q) :
    ∀ k : ℕ, k * (q - 1) ≤ q ^ k - 1
  | 0 => by simp
  | k + 1 => by
    have ih := mul_sub_one_le_pow_sub_one hq k
    have h1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
    have h2 : q - 1 ≤ q ^ k * (q - 1) := Nat.le_mul_of_pos_left (q - 1) h1
    have h3 : q ^ k * q = q ^ (k + 1) := by rw [pow_succ]
    zify [h1, Nat.one_le_pow (k + 1) q (by omega), show 1 ≤ q by omega] at ih h2 ⊢
    nlinarith

private lemma coeff_monomial_of_ne {R : Type*} [Semiring R] {n m : ℕ} (h : n ≠ m) (a : R) :
    PowerSeries.coeff n (PowerSeries.monomial m a) = 0 := by
  rw [PowerSeries.coeff_monomial, ite_eq_right]
  intro heq
  exact absurd heq h

/-- The canonical Honda-type height-$h$ Lubin--Tate formal logarithm
$\log_{\mathcal{G}}(T) = \sum_{k = 0}^\infty p^{-k} T^{p^{hk}} \in K[\![T]\!]$. -/
@[expose] def lubinTateLog (K : Type*) [Field K] (p h : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n =>
    if 2 ≤ p ∧ 1 ≤ h ∧ (p ^ h) ^ Nat.log (p ^ h) n = n then
      ((p : K) ^ Nat.log (p ^ h) n)⁻¹
    else 0

/-- The constant coefficient of `lubinTateLog K p h` is `0`. -/
@[simp] theorem coeff_zero_lubinTateLog (K : Type*) [Field K] (p h : ℕ) :
    PowerSeries.coeff 0 (lubinTateLog K p h) = 0 := by
  classical
  rw [lubinTateLog, PowerSeries.coeff_mk, ite_eq_right]
  intro hcond
  have hlog : Nat.log (p ^ h) 0 = 0 := Nat.log_zero_right _
  rw [hlog, pow_zero] at hcond
  omega

/-- The linear coefficient of `lubinTateLog K p h` is `1` whenever `2 ≤ p` and `1 ≤ h`. -/
theorem coeff_one_lubinTateLog (K : Type*) [Field K] {p h : ℕ} (hp : 2 ≤ p) (hh : 1 ≤ h) :
    PowerSeries.coeff 1 (lubinTateLog K p h) = 1 := by
  classical
  have hcond : 2 ≤ p ∧ 1 ≤ h ∧ (p ^ h) ^ Nat.log (p ^ h) 1 = 1 :=
    ⟨hp, hh, by simp [Nat.log_one_right]⟩
  simp [lubinTateLog, hcond, Nat.log_one_right]

/-- Exact coefficient of `lubinTateLog K p h` at the Frobenius power `n = (p ^ h) ^ k`. -/
theorem coeff_pow_lubinTateLog (K : Type*) [Field K] {p h : ℕ} (hp : 2 ≤ p) (hh : 1 ≤ h)
    (k : ℕ) :
    PowerSeries.coeff ((p ^ h) ^ k) (lubinTateLog K p h) = ((p : K) ^ k)⁻¹ := by
  classical
  have hq : 1 < p ^ h :=
    lt_of_lt_of_le (by omega : 1 < 2)
      (hp.trans ((pow_one p).symm.trans_le (Nat.pow_le_pow_right (by omega) hh)))
  have hlog : Nat.log (p ^ h) ((p ^ h) ^ k) = k := Nat.log_pow hq k
  rw [lubinTateLog, PowerSeries.coeff_mk, hlog]
  simp [hp, hh]

/-- Every intermediate coefficient of `lubinTateLog K p h` for `2 ≤ n < p ^ h` vanishes. -/
theorem coeff_lubinTateLog_eq_zero_of_lt (K : Type*) [Field K] {p h n : ℕ}
    (hn1 : 2 ≤ n) (hn2 : n < p ^ h) :
    PowerSeries.coeff n (lubinTateLog K p h) = 0 := by
  classical
  rw [lubinTateLog, PowerSeries.coeff_mk, ite_eq_right]
  intro hcond
  have hlog : Nat.log (p ^ h) n = 0 := Nat.log_of_lt hn2
  rw [hlog, pow_zero] at hcond
  omega

/-- Purely algebraic $n$-th coefficient of the formal composition $F(G(z))$ for formal power
series with $G(0) = 0$: $\sum_{k=0}^n \mathrm{coeff}_k(F) \cdot \mathrm{coeff}_n(G^k)$. -/
@[expose] def formalComposeCoeff {R : Type*} [CommRing R] (F G : PowerSeries R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k F * PowerSeries.coeff n (G ^ k)

/-- Explicit sum formula for `formalComposeCoeff`. -/
theorem formalComposeCoeff_eq {R : Type*} [CommRing R] (F G : PowerSeries R) (n : ℕ) :
    formalComposeCoeff F G n =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k F * PowerSeries.coeff n (G ^ k) := rfl

/-- Purely algebraic formal composition $F \circ G \in R[\![z]\!]$ defined coefficientwise by
`formalComposeCoeff`. -/
@[expose] def formalCompose {R : Type*} [CommRing R] (F G : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk (formalComposeCoeff F G)

/-- Coefficient extraction for `formalCompose`. -/
@[simp] theorem coeff_formalCompose {R : Type*} [CommRing R] (F G : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (formalCompose F G) = formalComposeCoeff F G n := by
  simp [formalCompose]

/-- Constant coefficient of `formalCompose F G` equals `constantCoeff F`. -/
@[simp] theorem formalComposeCoeff_zero {R : Type*} [CommRing R] (F G : PowerSeries R) :
    formalComposeCoeff F G 0 = PowerSeries.constantCoeff F := by
  simp [formalComposeCoeff, PowerSeries.coeff_zero_eq_constantCoeff]

/-- Composition on the right with `PowerSeries.X` recovers `F`. -/
theorem formalCompose_X_right {R : Type*} [CommRing R] (F : PowerSeries R) :
    formalCompose F PowerSeries.X = F := by
  ext n
  rw [coeff_formalCompose, formalComposeCoeff, Finset.sum_eq_single n]
  · simp [PowerSeries.X_pow_eq]
  · intro k _ hkn
    rw [PowerSeries.X_pow_eq, coeff_monomial_of_ne (Ne.symm hkn), mul_zero]
  · intro hn
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

/-- Predicate asserting that `G` is a right formal compositional inverse of `L` with zero
constant terms (`L(0) = 0`, `G(0) = 0`, and `L ∘ G = X`). -/
@[expose] def IsFormalInverseSeries {R : Type*} [CommRing R] (L G : PowerSeries R) : Prop :=
  PowerSeries.constantCoeff L = 0 ∧
  PowerSeries.constantCoeff G = 0 ∧
  formalCompose L G = PowerSeries.X

/-- Degree-$N$ formal compositional inverse truncation `formalInverseTrunc L N` constructed by
plain structural recursion on `N`. -/
@[expose] def formalInverseTrunc {R : Type*} [CommRing R] (L : PowerSeries R) :
    ℕ → PowerSeries R
  | 0 => 0
  | 1 => PowerSeries.X
  | n + 1 =>
    let G := formalInverseTrunc L n
    G - PowerSeries.monomial (n + 1) (formalComposeCoeff L G (n + 1))

/-- Exact formal compositional inverse series `formalInverseSeries L` of a normalized formal
series `L` (`constantCoeff L = 0`, `coeff 1 L = 1`). -/
@[expose] def formalInverseSeries {R : Type*} [CommRing R] (L : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => PowerSeries.coeff n (formalInverseTrunc L n)

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {G : PowerSeries R}
    (hG0 : PowerSeries.constantCoeff G = 0) :
    ∀ k n : ℕ, n < k → PowerSeries.coeff n (G ^ k) = 0
  | 0, _, hlt => by omega
  | k + 1, n, hlt => by
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    rcases eq_or_ne x.2 0 with hx2 | hx2
    · rw [hx2, PowerSeries.coeff_zero_eq_constantCoeff, hG0, mul_zero]
    · rw [coeff_pow_eq_zero_of_lt hG0 k x.1 (by omega), zero_mul]

private lemma coeff_pow_congr_of_le {R : Type*} [CommRing R] {G₁ G₂ : PowerSeries R} {m : ℕ}
    (h : ∀ j ≤ m, PowerSeries.coeff j G₁ = PowerSeries.coeff j G₂) :
    ∀ k n : ℕ, n ≤ m → PowerSeries.coeff n (G₁ ^ k) = PowerSeries.coeff n (G₂ ^ k)
  | 0, _, _ => rfl
  | k + 1, n, hn => by
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [coeff_pow_congr_of_le h k x.1 (by omega), h x.2 (by omega)]

private lemma coeff_pow_add_monomial_eq {R : Type*} [CommRing R] {G : PowerSeries R}
    (hG0 : PowerSeries.constantCoeff G = 0) (m : ℕ) (hm : 1 ≤ m) (c : R) :
    ∀ k n : ℕ, 2 ≤ k → n ≤ m →
      PowerSeries.coeff n ((G + PowerSeries.monomial m c) ^ k) = PowerSeries.coeff n (G ^ k) := by
  intro k
  induction k with
  | zero => intro _ hk; omega
  | succ k ih =>
    intro n hk hn
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hmon : PowerSeries.constantCoeff (G + PowerSeries.monomial m c) = 0 := by
      rw [map_add, hG0, zero_add, ← PowerSeries.coeff_zero_eq_constantCoeff,
        coeff_monomial_of_ne (by omega)]
    rcases eq_or_ne x.2 m with hx2m | hx2ne
    · have hx1 : x.1 = 0 := by omega
      rw [hx1, coeff_pow_eq_zero_of_lt hmon k 0 (by omega),
        coeff_pow_eq_zero_of_lt hG0 k 0 (by omega), zero_mul, zero_mul]
    · rw [map_add, coeff_monomial_of_ne hx2ne, add_zero]
      by_cases hk2 : 2 ≤ k
      · rw [ih x.1 hk2 (by omega)]
      · have hk1 : k = 1 := by omega
        subst hk1
        rw [pow_one, pow_one]
        rcases eq_or_ne x.1 m with hx1m | hx1ne
        · have hx20 : x.2 = 0 := by omega
          rw [hx20, PowerSeries.coeff_zero_eq_constantCoeff, hG0, mul_zero, mul_zero]
        · rw [map_add, coeff_monomial_of_ne hx1ne, add_zero]

private lemma constantCoeff_formalInverseTrunc {R : Type*} [CommRing R] (L : PowerSeries R) :
    ∀ N : ℕ, PowerSeries.constantCoeff (formalInverseTrunc L N) = 0
  | 0 => by simp [formalInverseTrunc]
  | 1 => by simp [formalInverseTrunc]
  | n + 2 => by
    change PowerSeries.constantCoeff
      (formalInverseTrunc L (n + 1) -
        PowerSeries.monomial (n + 2) (formalComposeCoeff L (formalInverseTrunc L (n + 1)) (n + 2)))
      = 0
    rw [map_sub, constantCoeff_formalInverseTrunc L (n + 1),
      ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_monomial_of_ne (by omega), sub_zero]

private lemma coeff_formalInverseTrunc_eq_zero_of_gt {R : Type*} [CommRing R]
    (L : PowerSeries R) :
    ∀ N j : ℕ, N < j → PowerSeries.coeff j (formalInverseTrunc L N) = 0
  | 0, _, _ => by simp [formalInverseTrunc]
  | 1, j, hj => by
    simp only [formalInverseTrunc, PowerSeries.coeff_X]
    exact ite_eq_right fun h => by omega
  | n + 2, j, hj => by
    change PowerSeries.coeff j
      (formalInverseTrunc L (n + 1) -
        PowerSeries.monomial (n + 2) (formalComposeCoeff L (formalInverseTrunc L (n + 1)) (n + 2)))
      = 0
    rw [map_sub, coeff_formalInverseTrunc_eq_zero_of_gt L (n + 1) j (by omega),
      coeff_monomial_of_ne (by omega), sub_zero]

private lemma coeff_formalInverseTrunc_stable {R : Type*} [CommRing R] (L : PowerSeries R) :
    ∀ N M j : ℕ, j ≤ N → N ≤ M →
      PowerSeries.coeff j (formalInverseTrunc L M) =
        PowerSeries.coeff j (formalInverseTrunc L N) := by
  intro N M
  induction M with
  | zero =>
    intro j hj hNM
    obtain rfl : N = 0 := by omega
    rfl
  | succ m ih =>
    intro j hj hNM
    rcases eq_or_lt_of_le hNM with rfl | hlt
    · rfl
    · cases m with
      | zero =>
        obtain rfl : N = 0 := by omega
        obtain rfl : j = 0 := by omega
        simp [formalInverseTrunc]
      | succ k =>
        change PowerSeries.coeff j
          (formalInverseTrunc L (k + 1) -
            PowerSeries.monomial (k + 2)
              (formalComposeCoeff L (formalInverseTrunc L (k + 1)) (k + 2))) = _
        rw [map_sub, coeff_monomial_of_ne (by omega), sub_zero]
        exact ih j hj (by omega)

private lemma formalComposeCoeff_formalInverseTrunc {R : Type*} [CommRing R]
    {L : PowerSeries R} (hL0 : PowerSeries.constantCoeff L = 0)
    (hL1 : PowerSeries.coeff 1 L = 1) :
    ∀ N m : ℕ, m ≤ N →
      formalComposeCoeff L (formalInverseTrunc L N) m = if m = 1 then 1 else 0
  | 0, m, hm => by
    obtain rfl : m = 0 := by omega
    simp [hL0]
  | 1, m, hm => by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [hL0]
    · obtain rfl : m = 1 := by omega
      simp [formalInverseTrunc, formalComposeCoeff, hL1]
  | n + 2, m, hm => by
    set G := formalInverseTrunc L (n + 1)
    set c := -formalComposeCoeff L G (n + 2)
    have hstep : formalInverseTrunc L (n + 2) = G + PowerSeries.monomial (n + 2) c := by
      simp [formalInverseTrunc, G, c, sub_eq_add_neg, map_neg]
    have hG0 : PowerSeries.constantCoeff G = 0 := constantCoeff_formalInverseTrunc L (n + 1)
    rw [hstep]
    rcases lt_or_eq_of_le hm with hlt | rfl
    · have hcongr : ∀ j ≤ m,
          PowerSeries.coeff j (G + PowerSeries.monomial (n + 2) c) = PowerSeries.coeff j G := by
        intro j hj
        rw [map_add, coeff_monomial_of_ne (by omega), add_zero]
      have hcomp : formalComposeCoeff L (G + PowerSeries.monomial (n + 2) c) m =
          formalComposeCoeff L G m :=
        Finset.sum_congr rfl fun k _ => by rw [coeff_pow_congr_of_le hcongr k m le_rfl]
      rw [hcomp]
      exact formalComposeCoeff_formalInverseTrunc hL0 hL1 (n + 1) m (by omega)
    · rw [ite_eq_right (fun h => by omega)]
      unfold formalComposeCoeff
      have hGn2 : PowerSeries.coeff (n + 2) G = 0 :=
        coeff_formalInverseTrunc_eq_zero_of_gt L (n + 1) (n + 2) (by omega)
      have hdiff :
          (∑ k ∈ Finset.range (n + 3),
            PowerSeries.coeff k L *
              PowerSeries.coeff (n + 2) ((G + PowerSeries.monomial (n + 2) c) ^ k)) -
          (∑ k ∈ Finset.range (n + 3),
            PowerSeries.coeff k L * PowerSeries.coeff (n + 2) (G ^ k)) = c := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
        · rw [pow_one, pow_one, hL1, one_mul, one_mul, map_add, PowerSeries.coeff_monomial_same]
          ring
        · intro k _ hk1
          rcases eq_or_ne k 0 with rfl | hk0
          · rw [PowerSeries.coeff_zero_eq_constantCoeff, hL0, zero_mul, zero_mul, sub_self]
          · rw [coeff_pow_add_monomial_eq hG0 (n + 2) (by omega) c k (n + 2) (by omega) le_rfl,
              sub_self]
        · intro h1
          exact absurd (Finset.mem_range.mpr (by omega)) h1
      have hc : c = -∑ k ∈ Finset.range (n + 3),
          PowerSeries.coeff k L * PowerSeries.coeff (n + 2) (G ^ k) := rfl
      linear_combination hdiff + hc

/-- **Existence of the formal compositional inverse**: for any normalized series `L`
(`constantCoeff L = 0`, `coeff 1 L = 1`), `formalInverseSeries L` is an exact formal
compositional inverse of `L`. -/
theorem isFormalInverseSeries_formalInverseSeries {R : Type*} [CommRing R] {L : PowerSeries R}
    (hL0 : PowerSeries.constantCoeff L = 0) (hL1 : PowerSeries.coeff 1 L = 1) :
    IsFormalInverseSeries L (formalInverseSeries L) := by
  refine ⟨hL0, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, formalInverseSeries, PowerSeries.coeff_mk]
    simp [formalInverseTrunc]
  · ext n
    rw [coeff_formalCompose, PowerSeries.coeff_X]
    have hcongr : ∀ j ≤ n,
        PowerSeries.coeff j (formalInverseSeries L) =
          PowerSeries.coeff j (formalInverseTrunc L n) := fun j hj => by
      rw [formalInverseSeries, PowerSeries.coeff_mk]
      exact (coeff_formalInverseTrunc_stable L j n j le_rfl hj).symm
    have hcomp : formalComposeCoeff L (formalInverseSeries L) n =
        formalComposeCoeff L (formalInverseTrunc L n) n :=
      Finset.sum_congr rfl fun k _ => by rw [coeff_pow_congr_of_le hcongr k n le_rfl]
    rw [hcomp, formalComposeCoeff_formalInverseTrunc hL0 hL1 n n le_rfl]

/-- Linear coefficient of `formalInverseSeries L` equals `1`. -/
@[simp] theorem coeff_one_formalInverseSeries {R : Type*} [CommRing R] (L : PowerSeries R) :
    PowerSeries.coeff 1 (formalInverseSeries L) = 1 := by
  simp [formalInverseSeries, formalInverseTrunc]

/-- Constant coefficient of `formalInverseSeries L` equals `0`. -/
@[simp] theorem coeff_zero_formalInverseSeries {R : Type*} [CommRing R] (L : PowerSeries R) :
    PowerSeries.coeff 0 (formalInverseSeries L) = 0 := by
  simp [formalInverseSeries, formalInverseTrunc]

private lemma formalInverseTrunc_lubinTateLog_eq_X (K : Type*) [Field K] {p h : ℕ}
    (hp : 2 ≤ p) (hh : 1 ≤ h) :
    ∀ n : ℕ, 1 ≤ n → n < p ^ h → formalInverseTrunc (lubinTateLog K p h) n = PowerSeries.X
  | 0, h1, _ => by omega
  | 1, _, _ => rfl
  | n + 2, _, hlt => by
    have ih := formalInverseTrunc_lubinTateLog_eq_X K hp hh (n + 1) (by omega) (by omega)
    change formalInverseTrunc (lubinTateLog K p h) (n + 1) -
      PowerSeries.monomial (n + 2)
        (formalComposeCoeff (lubinTateLog K p h)
          (formalInverseTrunc (lubinTateLog K p h) (n + 1)) (n + 2)) = PowerSeries.X
    rw [ih]
    have hX := congrArg (PowerSeries.coeff (n + 2)) (formalCompose_X_right (lubinTateLog K p h))
    rw [coeff_formalCompose] at hX
    rw [hX, coeff_lubinTateLog_eq_zero_of_lt K (by omega) hlt, map_zero, sub_zero]

/-- All coefficients of `formalInverseSeries (lubinTateLog K p h)` vanish for `2 ≤ n < p ^ h`. -/
theorem coeff_formalInverseSeries_lubinTateLog_eq_zero_of_lt (K : Type*) [Field K] {p h n : ℕ}
    (hp : 2 ≤ p) (hh : 1 ≤ h) (hn1 : 2 ≤ n) (hn2 : n < p ^ h) :
    PowerSeries.coeff n (formalInverseSeries (lubinTateLog K p h)) = 0 := by
  rw [formalInverseSeries, PowerSeries.coeff_mk,
    formalInverseTrunc_lubinTateLog_eq_X K hp hh n (by omega) hn2, PowerSeries.coeff_X,
    ite_eq_right (fun h => by omega)]

/-- **Exact first formal-inversion pole of `lubinTateLog`**: at the critical order `n = p ^ h`,
the formal inverse series of `lubinTateLog K p h` has exact coefficient `-(p : K)⁻¹`, showing
that `lubinTateDefectExp h (p ^ h) p = 1` is sharply attained. -/
theorem coeff_pow_formalInverseSeries_lubinTateLog (K : Type*) [Field K] {p h : ℕ}
    (hp : 2 ≤ p) (hh : 1 ≤ h) :
    PowerSeries.coeff (p ^ h) (formalInverseSeries (lubinTateLog K p h)) = -(p : K)⁻¹ := by
  have hq : 2 ≤ p ^ h :=
    hp.trans ((pow_one p).symm.trans_le (Nat.pow_le_pow_right (by omega) hh))
  obtain ⟨m, hm⟩ : ∃ m, p ^ h = m + 2 := ⟨p ^ h - 2, by omega⟩
  rw [formalInverseSeries, PowerSeries.coeff_mk, hm]
  have hprev : formalInverseTrunc (lubinTateLog K p h) (m + 1) = PowerSeries.X :=
    formalInverseTrunc_lubinTateLog_eq_X K hp hh (m + 1) (by omega) (by omega)
  change PowerSeries.coeff (m + 2)
    (formalInverseTrunc (lubinTateLog K p h) (m + 1) -
      PowerSeries.monomial (m + 2)
        (formalComposeCoeff (lubinTateLog K p h)
          (formalInverseTrunc (lubinTateLog K p h) (m + 1)) (m + 2))) = -(p : K)⁻¹
  rw [hprev, map_sub, PowerSeries.coeff_X, ite_eq_right (fun h => by omega), zero_sub,
    PowerSeries.coeff_monomial_same]
  have hX := congrArg (PowerSeries.coeff (m + 2)) (formalCompose_X_right (lubinTateLog K p h))
  rw [coeff_formalCompose] at hX
  rw [hX, ← hm]
  have h1 := coeff_pow_lubinTateLog K hp hh 1
  simp only [pow_one] at h1
  rw [h1]

private lemma zpow_le_zpow_of_le_one {u : WithZero (Multiplicative ℤ)} (hu0 : u ≠ 0)
    (hu1 : u ≤ 1) {a b : ℤ} (hab : a ≤ b) : u ^ b ≤ u ^ a := by
  have hk_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  lift b - a to ℕ using hk_nn with n hn
  have hba : b = a + (n : ℤ) := by omega
  rw [hba, zpow_add₀ hu0, zpow_natCast]
  calc
    u ^ a * u ^ n ≤ u ^ a * 1 := mul_le_mul_right (pow_le_one₀ zero_le hu1) (u ^ a)
    _ = u ^ a := mul_one _

private lemma algebraMap_natCast_ringOfIntegers {E : Type*} [Field E] (n : ℕ) :
    algebraMap (𝓞 E) E (n : 𝓞 E) = (n : E) :=
  map_natCast (algebraMap (𝓞 E) E) n

private lemma valuation_prime_ne_zero_and_le_one {E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) {p : ℕ} (hp : p.Prime) :
    v.valuation E (p : E) ≠ 0 ∧ v.valuation E (p : E) ≤ 1 := by
  refine ⟨fun h0 => hp.ne_zero (Nat.cast_eq_zero.mp ((Valuation.zero_iff _).mp h0)), ?_⟩
  rw [← algebraMap_natCast_ringOfIntegers (E := E) p, v.valuation_of_algebraMap]
  exact v.intValuation_le_one (p : 𝓞 E)

/-- The canonical Lubin--Tate logarithm `lubinTateLog E p h` satisfies the height-$h$ valuation
growth bound `v(coeff n L) ≤ v(p) ^ (-lubinTateDefectExp h n p)` at every finite place `v`. -/
theorem valuation_coeff_lubinTateLog_le {E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) {p h : ℕ} (hp : p.Prime) (hh : 1 ≤ h) (n : ℕ) :
    v.valuation E (PowerSeries.coeff n (lubinTateLog E p h)) ≤
      (v.valuation E (p : E)) ^ (-(lubinTateDefectExp h n p : ℤ)) := by
  classical
  have ⟨hvp0, hvp1⟩ := valuation_prime_ne_zero_and_le_one v hp
  simp only [lubinTateLog, PowerSeries.coeff_mk]
  split_ifs with hcond
  · rcases hcond with ⟨hp2, _, heq⟩
    set k := Nat.log (p ^ h) n
    have hq : 2 ≤ p ^ h :=
      hp2.trans ((pow_one p).symm.trans_le (Nat.pow_le_pow_right (by omega) hh))
    have hk_le : k ≤ lubinTateDefectExp h n p := by
      unfold lubinTateDefectExp
      rw [Nat.le_div_iff_mul_le (by omega), ← heq]
      exact mul_sub_one_le_pow_sub_one hq k
    rw [map_inv₀, map_pow, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_of_le_one hvp0 hvp1 (by omega)
  · simp

/-- Predicate asserting that a formal power series `L : PowerSeries E` satisfies the height-$h$
Lubin--Tate logarithm valuation growth bound at a finite place `v` over `p`. -/
@[expose] def HasLubinTateLogBound {E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) (h p : ℕ) (L : PowerSeries E) : Prop :=
  PowerSeries.constantCoeff L = 0 ∧
  PowerSeries.coeff 1 L = 1 ∧
  ∀ n : ℕ, 1 ≤ n →
    v.valuation E (PowerSeries.coeff n L) ≤
      (v.valuation E (p : E)) ^ (-(lubinTateDefectExp h n p : ℤ))

/-- `lubinTateLog E p h` unconditionally inhabits `HasLubinTateLogBound v h p`. -/
theorem hasLubinTateLogBound_lubinTateLog {E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) {p h : ℕ} (hp : p.Prime) (hh : 1 ≤ h) :
    HasLubinTateLogBound v h p (lubinTateLog E p h) :=
  ⟨by rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_lubinTateLog],
    coeff_one_lubinTateLog E hp.two_le hh,
    fun n _ => valuation_coeff_lubinTateLog_le v hp hh n⟩

private lemma valuation_coeff_pow_le_of_bound {E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) {p h N : ℕ} (hp : p.Prime) {G : PowerSeries E}
    (hG0 : PowerSeries.constantCoeff G = 0)
    (hG : ∀ j : ℕ, 1 ≤ j → j ≤ N →
      v.valuation E (PowerSeries.coeff j G) ≤
        (v.valuation E (p : E)) ^ (-(lubinTateDefectExp h j p : ℤ))) :
    ∀ k n : ℕ, 1 ≤ k → k ≤ n → n - k + 1 ≤ N →
      v.valuation E (PowerSeries.coeff n (G ^ k)) ≤
        (v.valuation E (p : E)) ^ (-(((n - k) / (p ^ h - 1) : ℕ) : ℤ)) := by
  have ⟨hvp0, hvp1⟩ := valuation_prime_ne_zero_and_le_one v hp
  intro k
  induction k with
  | zero => intro _ hk; omega
  | succ k ih =>
    intro n _ hkn hnkN
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa [pow_one, lubinTateDefectExp] using hG n (by omega) (by omega)
    · rw [pow_succ, PowerSeries.coeff_mul]
      refine Valuation.map_sum_le (v.valuation E) fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx2 : x.2 = 0
      · rw [hx2, PowerSeries.coeff_zero_eq_constantCoeff, hG0, mul_zero, map_zero]; exact zero_le
      · by_cases hx1 : x.1 < k
        · rw [coeff_pow_eq_zero_of_lt hG0 k x.1 hx1, zero_mul, map_zero]; exact zero_le
        · rw [map_mul]
          have h1 := ih x.1 (by omega) (by omega) (by omega)
          have h2 := hG x.2 (by omega) (by omega)
          have hexp : (x.1 - k) / (p ^ h - 1) + lubinTateDefectExp h x.2 p ≤
              (n - (k + 1)) / (p ^ h - 1) := by
            unfold lubinTateDefectExp
            have hsum : (x.1 - k) + (x.2 - 1) = n - (k + 1) := by omega
            rw [← hsum]
            exact nat_div_add_div_le (x.1 - k) (x.2 - 1) (p ^ h - 1)
          refine (mul_le_mul' h1 h2).trans ?_
          rw [← zpow_add₀ hvp0]
          exact zpow_le_zpow_of_le_one hvp0 hvp1 (by omega)

/-- **Lubin--Tate Formal-Inversion Valuation Theorem**: for any height-$h$ Lubin--Tate logarithm
`L` (`HasLubinTateLogBound v h p L`) at a finite place `v` over a prime `p`, every formal
compositional inverse `G` (`IsFormalInverseSeries L G`) obeys
`v(coeff n G) ≤ v(p) ^ (-⌊(n - 1) / (p^h - 1)⌋)` for all `n ≥ 1`. -/
theorem valuation_coeff_formalInverse_le {E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) {p h : ℕ} (hp : p.Prime) {L G : PowerSeries E}
    (hL : HasLubinTateLogBound v h p L) (hinv : IsFormalInverseSeries L G) :
    ∀ n : ℕ, 1 ≤ n →
      v.valuation E (PowerSeries.coeff n G) ≤
        (v.valuation E (p : E)) ^ (-(lubinTateDefectExp h n p : ℤ)) := by
  have ⟨hvp0, hvp1⟩ := valuation_prime_ne_zero_and_le_one v hp
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn1
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · have h1 := congrArg (PowerSeries.coeff 1) hinv.2.2
      rw [coeff_formalCompose, PowerSeries.coeff_X] at h1
      simp only [↓reduceIte, formalComposeCoeff, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, pow_zero, pow_one, PowerSeries.coeff_zero_eq_constantCoeff,
        hL.1, zero_mul, hL.2.1, one_mul] at h1
      rw [h1, lubinTateDefectExp_one]
      simp
    · have hcomp := congrArg (PowerSeries.coeff n) hinv.2.2
      rw [coeff_formalCompose, PowerSeries.coeff_X, ite_eq_right (fun h => by omega)] at hcomp
      have hG_eq : PowerSeries.coeff n G =
          -∑ k ∈ Finset.Icc 2 n, PowerSeries.coeff k L * PowerSeries.coeff n (G ^ k) := by
        have hrange : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        have hsplit : formalComposeCoeff L G n =
            PowerSeries.coeff 0 L * PowerSeries.coeff n (G ^ 0) +
            PowerSeries.coeff 1 L * PowerSeries.coeff n (G ^ 1) +
            ∑ k ∈ Finset.Icc 2 n, PowerSeries.coeff k L * PowerSeries.coeff n (G ^ k) := by
          unfold formalComposeCoeff
          rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp), add_assoc]
        rw [hsplit, PowerSeries.coeff_zero_eq_constantCoeff, hL.1, zero_mul, zero_add,
          hL.2.1, pow_one, one_mul] at hcomp
        exact eq_neg_of_add_eq_zero_left hcomp
      rw [hG_eq, Valuation.map_neg]
      refine Valuation.map_sum_le (v.valuation E) fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      rw [map_mul]
      have hLk := hL.2.2 k (by omega)
      have hGk := valuation_coeff_pow_le_of_bound v hp (N := n - 1) hinv.2.1
        (fun j hj1 hjlt => ih j (by omega) hj1) k n (by omega) hk.2 (by omega)
      have htot : lubinTateDefectExp h k p + (n - k) / (p ^ h - 1) ≤
          lubinTateDefectExp h n p := by
        unfold lubinTateDefectExp
        have hsum : (k - 1) + (n - k) = n - 1 := by omega
        rw [← hsum]
        exact nat_div_add_div_le (k - 1) (n - k) (p ^ h - 1)
      refine (mul_le_mul' hLk hGk).trans ?_
      rw [← zpow_add₀ hvp0]
      exact zpow_le_zpow_of_le_one hvp0 hvp1 (by omega)

/-- Specialization of `valuation_coeff_formalInverse_le` to `formalInverseSeries L`. -/
theorem valuation_coeff_formalInverseSeries_le {E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) {p h : ℕ} (hp : p.Prime) {L : PowerSeries E}
    (hL : HasLubinTateLogBound v h p L) :
    ∀ n : ℕ, 1 ≤ n →
      v.valuation E (PowerSeries.coeff n (formalInverseSeries L)) ≤
        (v.valuation E (p : E)) ^ (-(lubinTateDefectExp h n p : ℤ)) :=
  valuation_coeff_formalInverse_le v hp hL
    (isFormalInverseSeries_formalInverseSeries hL.1 hL.2.1)

/-- **Local Lubin--Tate Cartier-Jump Composition Theorem**: if `f : PowerSeries E` has
Cartier-jump valuation `v(coeff k f) ≤ v(p) ^ m₀` for every `k ≤ a` and `G` is the formal
inverse of a height-$h$ Lubin--Tate logarithm `L` at `v`, then `formalComposeCoeff f G a` has
valuation at most `v(p) ^ ((m₀ : ℤ) - (lubinTateDefectExp h a p : ℤ))`. -/
theorem valuation_formalComposeCoeff_le_of_lubinTate {E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) {p h a m₀ : ℕ} (hp : p.Prime) {L G f : PowerSeries E}
    (hL : HasLubinTateLogBound v h p L) (hinv : IsFormalInverseSeries L G)
    (hf : ∀ k ≤ a, v.valuation E (PowerSeries.coeff k f) ≤ (v.valuation E (p : E)) ^ (m₀ : ℤ)) :
    v.valuation E (formalComposeCoeff f G a) ≤
      (v.valuation E (p : E)) ^ ((m₀ : ℤ) - (lubinTateDefectExp h a p : ℤ)) := by
  have ⟨hvp0, hvp1⟩ := valuation_prime_ne_zero_and_le_one v hp
  have hGbound := valuation_coeff_formalInverse_le v hp hL hinv
  unfold formalComposeCoeff
  refine Valuation.map_sum_le (v.valuation E) fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [map_mul]
  rcases eq_or_ne k 0 with rfl | hk0
  · rcases eq_or_ne a 0 with rfl | ha0
    · rw [pow_zero, PowerSeries.coeff_one]
      simp only [↓reduceIte, map_one, mul_one, lubinTateDefectExp_zero, Nat.cast_zero, sub_zero]
      exact hf 0 le_rfl
    · rw [pow_zero, PowerSeries.coeff_one, ite_eq_right (fun h => ha0 h), map_zero, mul_zero]
      exact zero_le
  · have hfk := hf k (by omega)
    have hGk := valuation_coeff_pow_le_of_bound v hp (N := a) hinv.2.1
      (fun j hj1 _ => hGbound j hj1) k a (by omega) (by omega) (by omega)
    have hexp : (a - k) / (p ^ h - 1) ≤ lubinTateDefectExp h a p :=
      Nat.div_le_div_right (by omega)
    refine (mul_le_mul' hfk hGk).trans ?_
    rw [← zpow_add₀ hvp0, ← sub_eq_add_neg]
    exact zpow_le_zpow_of_le_one hvp0 hvp1 (by omega)

end LubinTateFormalInversion

/-! ### 2. Weierstrass Cartier-Jump Divisors and Ordinary Serre--Tate Integrality Bridges -/

section WeierstrassAndSerreTateBridges

/-- Predicate asserting that `W : PowerSeries E` is a `v`-integral Weierstrass distinguished
series of degree `d` over `p`: every coefficient is `v`-integral, and every coefficient of degree
`< d` has `v`-adic valuation at most `v(p)`. -/
@[expose] def IsWeierstrassDistinguishedAt {E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) (p d : ℕ) (W : PowerSeries E) : Prop :=
  (∀ j : ℕ, v.valuation E (PowerSeries.coeff j W) ≤ 1) ∧
  (∀ j < d, v.valuation E (PowerSeries.coeff j W) ≤ v.valuation E (p : E))

/-- The canonical height-$2$ Lubin--Tate $[p]$-multiplication polynomial $p T + T^{p^2}$ is
Weierstrass distinguished of degree $p^2$ at every finite place `v` over a prime `p`. -/
theorem isWeierstrassDistinguishedAt_lubinTateEnd {E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) {p : ℕ} (hp : p.Prime) :
    IsWeierstrassDistinguishedAt v p (p ^ 2)
      (PowerSeries.C (p : E) * PowerSeries.X + PowerSeries.X ^ (p ^ 2)) := by
  have ⟨_, hvp1⟩ := valuation_prime_ne_zero_and_le_one v hp
  refine ⟨fun j => ?_, fun j hj => ?_⟩
  · rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.X_pow_eq, PowerSeries.coeff_monomial]
    refine ((v.valuation E).map_add _ _).trans (max_le ?_ ?_)
    · rw [PowerSeries.coeff_X]
      split_ifs <;> simp [hvp1]
    · split_ifs <;> simp
  · rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.X_pow_eq,
      coeff_monomial_of_ne (by omega), add_zero, PowerSeries.coeff_X]
    split_ifs <;> simp

/-- **Weierstrass Distinguished Power Valuation Staircase**: for any `W` satisfying
`IsWeierstrassDistinguishedAt v p d W` (`1 ≤ d`), the `k`-th coefficient of `W ^ r` has
`v`-adic valuation at most `v(p) ^ (r - k / d)`. -/
theorem valuation_coeff_pow_le_of_isWeierstrassDistinguishedAt {E : Type*} [Field E]
    [NumberField E] (v : HeightOneSpectrum (𝓞 E)) {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    {W : PowerSeries E} (hW : IsWeierstrassDistinguishedAt v p d W) :
    ∀ r k : ℕ,
      v.valuation E (PowerSeries.coeff k (W ^ r)) ≤
        (v.valuation E (p : E)) ^ ((r - k / d : ℕ) : ℤ) := by
  have ⟨hvp0, hvp1⟩ := valuation_prime_ne_zero_and_le_one v hp
  intro r
  induction r with
  | zero =>
    intro k
    simp only [pow_zero, Nat.zero_sub, Nat.cast_zero, zpow_zero, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ r ih =>
    intro k
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Valuation.map_sum_le (v.valuation E) fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [map_mul]
    by_cases hlt : x.2 < d
    · have hdiv : x.1 / d ≤ k / d := Nat.div_le_div_right (by omega)
      refine (mul_le_mul' (ih x.1) (hW.2 x.2 hlt)).trans ?_
      rw [← zpow_add_one₀ hvp0]
      exact zpow_le_zpow_of_le_one hvp0 hvp1 (by omega)
    · have hdiv : x.1 / d + 1 ≤ k / d :=
        (Nat.add_div_right x.1 (by omega)).symm.trans_le (Nat.div_le_div_right (by omega))
      refine (mul_le_mul' (ih x.1) (hW.1 x.2)).trans ?_
      rw [mul_one]
      exact zpow_le_zpow_of_le_one hvp0 hvp1 (by omega)

/-- Multiplying a Weierstrass distinguished power `W ^ w` by any `v`-integral series `q` yields
the height-$2$ Cartier jump exponent `cartierJumpLower w a p` on all jet orders `k ≤ a`. -/
theorem valuation_coeff_mul_le_cartierJumpLower {E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) {p w a : ℕ} (hp : p.Prime) {W q : PowerSeries E}
    (hW : IsWeierstrassDistinguishedAt v p (p ^ 2) W)
    (hq : ∀ j : ℕ, v.valuation E (PowerSeries.coeff j q) ≤ 1) :
    ∀ k ≤ a,
      v.valuation E (PowerSeries.coeff k (W ^ w * q)) ≤
        (v.valuation E (p : E)) ^ (cartierJumpLower w a p : ℤ) := by
  have ⟨hvp0, hvp1⟩ := valuation_prime_ne_zero_and_le_one v hp
  have hd : 1 ≤ p ^ 2 := by nlinarith [hp.two_le]
  intro k hk
  rw [PowerSeries.coeff_mul]
  refine Valuation.map_sum_le (v.valuation E) fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  rw [map_mul]
  have h1 := valuation_coeff_pow_le_of_isWeierstrassDistinguishedAt v hp hd hW w x.1
  have hdiv : x.1 / p ^ 2 ≤ a / p ^ 2 := Nat.div_le_div_right (by omega)
  refine (mul_le_mul' h1 (hq x.2)).trans ?_
  rw [mul_one]
  exact zpow_le_zpow_of_le_one hvp0 hvp1 (by unfold cartierJumpLower; omega)

private lemma valuation_mul_natCast_le {E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) (x : E) (n : ℕ) :
    v.valuation E (x * (n : E)) ≤ v.valuation E x := by
  rw [map_mul]
  have hn : v.valuation E (n : E) ≤ 1 := by
    rw [← algebraMap_natCast_ringOfIntegers (E := E) n, v.valuation_of_algebraMap]
    exact v.intValuation_le_one (n : 𝓞 E)
  exact (mul_le_mul_right hn (v.valuation E x)).trans_eq (mul_one _)

/-- **Katz--Serre--Tate Ordinary Torus Derivation Integrality**: the invariant formal torus
derivation `serreTateDeriv i = (1 + X_i) ∂_{X_i}` from `HasseJetCore.LogTorusDeriv` preserves
`v`-integrality of all Taylor coefficients of `F : MvPowerSeries σ E`. -/
theorem valuation_coeff_serreTateDeriv_le_one {σ E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) (i : σ) {F : MvPowerSeries σ E}
    (hF : ∀ d : σ →₀ ℕ, v.valuation E (MvPowerSeries.coeff d F) ≤ 1) :
    ∀ d : σ →₀ ℕ, v.valuation E (MvPowerSeries.coeff d (serreTateDeriv i F)) ≤ 1 := by
  intro d
  rw [coeff_serreTateDeriv]
  refine ((v.valuation E).map_add _ _).trans (max_le ?_ ?_)
  · have hcast : ((d i : E) + 1) = ((d i + 1 : ℕ) : E) := by push_cast; rfl
    rw [hcast]
    exact (valuation_mul_natCast_le v _ (d i + 1)).trans (hF _)
  · exact (valuation_mul_natCast_le v _ (d i)).trans (hF _)

/-- Iterated Katz--Serre--Tate torus multi-derivations `serreTateMultiDeriv α` preserve
`v`-integrality of formal torus series at every finite place `v`, hence yield `v`-integral origin
evaluations. -/
theorem valuation_originEval_serreTateMultiDeriv_le_one {σ E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) (α : σ →₀ ℕ) {F : MvPowerSeries σ E}
    (hF : ∀ d : σ →₀ ℕ, v.valuation E (MvPowerSeries.coeff d F) ≤ 1) :
    v.valuation E (MvPowerSeries.constantCoeff (serreTateMultiDeriv α F)) ≤ 1 := by
  have hsingle : ∀ (i : σ) (m : ℕ) (H : MvPowerSeries σ E),
      (∀ e : σ →₀ ℕ, v.valuation E (MvPowerSeries.coeff e H) ≤ 1) →
      ∀ e : σ →₀ ℕ,
        v.valuation E (MvPowerSeries.coeff e (serreTateMultiDeriv (Finsupp.single i m) H)) ≤ 1 := by
    intro i m
    induction m with
    | zero =>
      intro H hH e
      simpa [serreTateMultiDeriv_zero] using hH e
    | succ m ihm =>
      intro H hH e
      have h1 : Finsupp.single i (m + 1) = Finsupp.single i 1 + Finsupp.single i m := by
        rw [← Finsupp.single_add, add_comm]
      rw [h1, serreTateMultiDeriv_add]
      change v.valuation E
        (MvPowerSeries.coeff e
          (serreTateMultiDeriv (Finsupp.single i 1)
            (serreTateMultiDeriv (Finsupp.single i m) H))) ≤ 1
      rw [serreTateMultiDeriv_single_one]
      exact valuation_coeff_serreTateDeriv_le_one v i (ihm H hH) e
  have hiter : ∀ (β : σ →₀ ℕ) (G : MvPowerSeries σ E),
      (∀ d : σ →₀ ℕ, v.valuation E (MvPowerSeries.coeff d G) ≤ 1) →
      ∀ d : σ →₀ ℕ, v.valuation E (MvPowerSeries.coeff d (serreTateMultiDeriv β G)) ≤ 1 := by
    intro β
    induction β using Finsupp.induction with
    | zero =>
      intro G hG d
      simpa [serreTateMultiDeriv_zero] using hG d
    | single_add i k β' _ _ ih =>
      intro G hG d
      rw [serreTateMultiDeriv_add]
      exact hsingle i k (serreTateMultiDeriv β' G) (ih G hG) d
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact hiter α F hF 0

/-- **Ordinary Hasse Formal Quotient and Prime-Primitive Conservation Bridge**: over `𝓞 E`,
if `H_st` is an ordinary Hasse series (`HasseDivisibility.IsOrdinaryHasseSeries`) and `h` is
`v.asIdeal`-primitive (`PrimitiveSeriesNorm.IsPrimePrimitiveSeries`), then membership of all
coefficients of `h * F` in `v.asIdeal` reflects to `F` and is preserved by `hasseFormalDiv`. -/
theorem coeff_hasseFormalDiv_mem_prime_of_primitive_mul {σ E : Type*} [Field E]
    (v : HeightOneSpectrum (𝓞 E)) {H_st h F : MvPowerSeries σ (𝓞 E)}
    (h_ord : IsOrdinaryHasseSeries H_st) (h_prim : IsPrimePrimitiveSeries v.asIdeal h)
    (m : ℕ) (hmem : ∀ d : σ →₀ ℕ, MvPowerSeries.coeff d (h * F) ∈ v.asIdeal) :
    ∀ d : σ →₀ ℕ, MvPowerSeries.coeff d (hasseFormalDiv H_st h_ord m F) ∈ v.asIdeal := by
  have : v.asIdeal.IsPrime := v.isPrime
  have hF : ∀ d : σ →₀ ℕ, MvPowerSeries.coeff d F ∈ v.asIdeal :=
    (forall_coeff_mul_mem_iff h_prim F).mp hmem
  intro d
  have hsub :
      MvPowerSeries.coeff d (hasseFormalDiv H_st h_ord m F) -
        MvPowerSeries.coeff d (hasseFormalDiv H_st h_ord m 0) ∈ v.asIdeal :=
    (coeff_sub_mem_ideal_iff_hasseFormalDiv H_st h_ord v.asIdeal m F 0).mp
      (fun e => by simpa using hF e) d
  simpa [hasseFormalDiv_zero_right] using hsub

end WeierstrassAndSerreTateBridges

/-! ### 3. Data-Only `MultiPlaceJetProfile` and Global Inert-Prime Vanishing Ideal -/

section MultiPlaceDivisibilityCore

/-- Data-only multi-place supersingular Lubin--Tate and unramified PEL Serre--Tate jet bundle
over a base / CM field `K` and coefficient number field `E`:
- `pInert`: finite set of rational primes inert in the CM base;
- `a`: order of the flat / logarithmic Serre--Tate derivative jet;
- `w`: jet threshold profile `p ↦ w(p)`;
- `vP`: local Lubin--Tate Cartier jump exponent `p ↦ vP(p)`;
- `eP`: local formal-inversion valuation defect `p ↦ eP(p)`;
- `ltLog`: formal Lubin--Tate logarithm series over `K` at each prime `p`;
- `localSeries`: local formal Serre--Tate $T$-expansion over `E` at each prime `p`. -/
@[ext]
structure MultiPlaceJetBundle (K E : Type*) [Field K] [Field E] [NumberField E] where
  /-- Finite set of inert rational primes. -/
  pInert : Finset ℕ
  /-- Holomorphic jet order `a`. -/
  a : ℕ
  /-- Jet threshold profile `p ↦ w(p)`. -/
  w : ℕ → ℕ
  /-- Local Lubin-Tate Cartier jump exponent profile. -/
  vP : ℕ → ℕ
  /-- Local formal-inversion valuation defect profile. -/
  eP : ℕ → ℕ
  /-- Formal Lubin-Tate logarithm series over `K` at each prime `p`. -/
  ltLog : ℕ → PowerSeries K
  /-- Local formal Serre-Tate expansion over `E` at each prime `p`. -/
  localSeries : ℕ → PowerSeries E

/-- Canonical multi-place Serre--Tate jet profile alias for `MultiPlaceJetBundle K E`. -/
abbrev MultiPlaceJetProfile (K E : Type*) [Field K] [Field E] [NumberField E] :=
  MultiPlaceJetBundle K E

/-- Net nonnegative Cartier vanishing exponent `vP(p) - eP(p)` at prime `p` after subtracting
the Lubin--Tate formal-inversion defect. -/
@[expose] def netCartierExp {K E : Type*} [Field K] [Field E] [NumberField E]
    (prof : MultiPlaceJetProfile K E) (p : ℕ) : ℕ :=
  prof.vP p - prof.eP p

/-- Explicit formula for `netCartierExp`. -/
theorem netCartierExp_eq {K E : Type*} [Field K] [Field E] [NumberField E]
    (prof : MultiPlaceJetProfile K E) (p : ℕ) :
    netCartierExp prof p = prof.vP p - prof.eP p := rfl

/-- The global integral Serre--Tate vanishing ideal
$J(\mathrm{prof}) = \prod_{p \in P_{\mathrm{inert}}} (p\,\mathcal{O}_E)^{vP(p) - eP(p)}$ in
$\mathcal{O}_E$. -/
@[expose] def globalSerreTateIdeal {K E : Type*} [Field K] [Field E] [NumberField E]
    (prof : MultiPlaceJetProfile K E) : Ideal (𝓞 E) :=
  ∏ p ∈ prof.pInert, (Ideal.span {(p : 𝓞 E)}) ^ netCartierExp prof p

/-- Standalone predicate asserting that at every inert prime `p ∈ prof.pInert` and every finite
place `v` of `E` lying over `p`, `(prof.ltLog p).map ι` satisfies the height-$2$ Lubin--Tate
logarithm bound, `supersingularDefectExp prof.a p ≤ prof.eP p`, `prof.localSeries p` has
Cartier-jump valuation `≤ v(p) ^ (prof.vP p)` through degree `prof.a`, and `x` equals its
`prof.a`-th formal-inversion Taylor coefficient. -/
@[expose] def HasLocalLubinTateCartierJump {K E : Type*} [Field K] [Field E] [NumberField E]
    (prof : MultiPlaceJetProfile K E) (ι : K →+* E) (x : E) : Prop :=
  ∀ p ∈ prof.pInert,
    supersingularDefectExp prof.a p ≤ prof.eP p ∧
    ∀ v : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ v.asIdeal →
      HasLubinTateLogBound v 2 p ((prof.ltLog p).map ι) ∧
      (∀ k ≤ prof.a,
        v.valuation E (PowerSeries.coeff k (prof.localSeries p)) ≤
          (v.valuation E (p : E)) ^ (prof.vP p : ℤ)) ∧
      x = formalComposeCoeff (prof.localSeries p)
            (formalInverseSeries ((prof.ltLog p).map ι)) prof.a

/-- Standalone predicate asserting that at every finite place `v` of `E` not lying over any
inert prime in `prof.pInert` (the ordinary / split places), `x` is `v`-integral. -/
@[expose] def HasSplitPlaceIntegralExpansion {K E : Type*} [Field K] [Field E] [NumberField E]
    (prof : MultiPlaceJetProfile K E) (x : E) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 E), (∀ p ∈ prof.pInert, (p : 𝓞 E) ∉ v.asIdeal) →
    v.valuation E x ≤ 1

/-- Producer for `HasSplitPlaceIntegralExpansion` from `v`-integral Katz--Serre--Tate formal
torus expansions differentiated by `serreTateMultiDeriv`. -/
theorem hasSplitPlaceIntegralExpansion_of_serreTateMultiDeriv {σ K E : Type*} [Field K]
    [Field E] [NumberField E] (prof : MultiPlaceJetProfile K E) (x : E)
    (h : ∀ v : HeightOneSpectrum (𝓞 E), (∀ p ∈ prof.pInert, (p : 𝓞 E) ∉ v.asIdeal) →
      ∃ (α : σ →₀ ℕ) (F : MvPowerSeries σ E),
        (∀ d : σ →₀ ℕ, v.valuation E (MvPowerSeries.coeff d F) ≤ 1) ∧
        x = MvPowerSeries.constantCoeff (serreTateMultiDeriv α F)) :
    HasSplitPlaceIntegralExpansion prof x := by
  intro v hv
  obtain ⟨α, F, hF, rfl⟩ := h v hv
  exact valuation_originEval_serreTateMultiDeriv_le_one v α hF

/-- Any element lifting from `𝓞 E` unconditionally satisfies `HasSplitPlaceIntegralExpansion`. -/
theorem hasSplitPlaceIntegralExpansion_of_mem_ringOfIntegers {K E : Type*} [Field K] [Field E]
    [NumberField E] (prof : MultiPlaceJetProfile K E) (r : 𝓞 E) :
    HasSplitPlaceIntegralExpansion prof (algebraMap (𝓞 E) E r) := by
  intro v _
  rw [v.valuation_of_algebraMap]
  exact v.intValuation_le_one r

/-- Producer for `HasLocalLubinTateCartierJump` from height-$2$ Lubin--Tate Weierstrass
distinguished divisors `W_p` of multiplicity `prof.w p` and canonical logarithms
`lubinTateLog K p 2`. -/
theorem hasLocalLubinTateCartierJump_of_weierstrass {K E : Type*} [Field K] [Field E]
    [NumberField E] (prof : MultiPlaceJetProfile K E) (ι : K →+* E) (x : E)
    (hP : ∀ p ∈ prof.pInert, p.Prime)
    (hlog : ∀ p ∈ prof.pInert, (prof.ltLog p).map ι = lubinTateLog E p 2)
    (hdef : ∀ p ∈ prof.pInert, supersingularDefectExp prof.a p ≤ prof.eP p)
    (hv : ∀ p ∈ prof.pInert, prof.vP p ≤ cartierJumpLower (prof.w p) prof.a p)
    (hfac : ∀ p ∈ prof.pInert, ∀ v : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ v.asIdeal →
      ∃ W q : PowerSeries E,
        prof.localSeries p = W ^ prof.w p * q ∧
        IsWeierstrassDistinguishedAt v p (p ^ 2) W ∧
        ∀ j : ℕ, v.valuation E (PowerSeries.coeff j q) ≤ 1)
    (hx : ∀ p ∈ prof.pInert,
      x = formalComposeCoeff (prof.localSeries p)
            (formalInverseSeries ((prof.ltLog p).map ι)) prof.a) :
    HasLocalLubinTateCartierJump prof ι x := by
  intro p hp
  refine ⟨hdef p hp, fun v hv_mem => ?_⟩
  have hp' := hP p hp
  have ⟨hvp0, hvp1⟩ := valuation_prime_ne_zero_and_le_one v hp'
  refine ⟨by rw [hlog p hp]; exact hasLubinTateLogBound_lubinTateLog v hp' (by omega), ?_,
    hx p hp⟩
  obtain ⟨W, q, hser, hW, hq⟩ := hfac p hp v hv_mem
  intro k hk
  rw [hser]
  exact (valuation_coeff_mul_le_cartierJumpLower v hp' hW hq k hk).trans
    (zpow_le_zpow_of_le_one hvp0 hvp1 (by exact_mod_cast hv p hp))

/-- Exact absolute norm of a rational-integer principal ideal `(n : 𝓞 E)` in any number field `E`:
`Ideal.absNorm (Ideal.span {(n : 𝓞 E)}) = n ^ Module.finrank ℚ E`. -/
theorem absNorm_span_natCast {E : Type*} [Field E] [NumberField E] (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 E)}) = n ^ Module.finrank ℚ E := by
  rw [Ideal.absNorm_span_singleton]
  have hcast : (n : 𝓞 E) = algebraMap ℤ (𝓞 E) (n : ℤ) := by simp
  rw [hcast, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank]
  simp [Int.natAbs_pow]

/-- Exact absolute norm of `globalSerreTateIdeal prof`. -/
theorem absNorm_globalSerreTateIdeal {K E : Type*} [Field K] [Field E] [NumberField E]
    (prof : MultiPlaceJetProfile K E) :
    Ideal.absNorm (globalSerreTateIdeal prof) =
      ∏ p ∈ prof.pInert, p ^ (Module.finrank ℚ E * netCartierExp prof p) := by
  unfold globalSerreTateIdeal
  rw [map_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [map_pow, absNorm_span_natCast, ← pow_mul]

/-- Whenever every `p ∈ prof.pInert` is prime, `globalSerreTateIdeal prof` is nonzero. -/
theorem globalSerreTateIdeal_ne_bot {K E : Type*} [Field K] [Field E] [NumberField E]
    (prof : MultiPlaceJetProfile K E) (hP : ∀ p ∈ prof.pInert, p.Prime) :
    globalSerreTateIdeal prof ≠ ⊥ := by
  intro hbot
  have h0 := congrArg Ideal.absNorm hbot
  rw [absNorm_globalSerreTateIdeal, Ideal.absNorm_bot] at h0
  exact (Finset.prod_pos fun p hp => pow_pos (hP p hp).pos _).ne' h0

private lemma pairwise_isCoprime_span_prime_pow {E : Type*} [Field E]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (e : ℕ → ℕ) :
    (P : Set ℕ).Pairwise
      (Function.onFun IsCoprime fun p : ℕ => (Ideal.span {(p : 𝓞 E)}) ^ e p) := by
  intro p hp q hq hne
  have hcopNat : Nat.Coprime p q := (hP p hp).coprime_iff_not_dvd.mpr fun hdvd =>
    hne ((Nat.prime_dvd_prime_iff_eq (hP p hp) (hP q hq)).mp hdvd)
  have hcopO : IsCoprime (p : 𝓞 E) (q : 𝓞 E) := by
    simpa using (Nat.isCoprime_iff_coprime.mpr hcopNat).map (algebraMap ℤ (𝓞 E))
  exact ((Ideal.isCoprime_span_singleton_iff (p : 𝓞 E) (q : 𝓞 E)).mpr hcopO).pow_left.pow_right

/-- Membership in `globalSerreTateIdeal prof` reduces to per-prime membership when `prof.pInert`
consists of primes. -/
theorem mem_globalSerreTateIdeal_iff {K E : Type*} [Field K] [Field E] [NumberField E]
    (prof : MultiPlaceJetProfile K E) (hP : ∀ p ∈ prof.pInert, p.Prime) (r : 𝓞 E) :
    r ∈ globalSerreTateIdeal prof ↔
      ∀ p ∈ prof.pInert, r ∈ (Ideal.span {(p : 𝓞 E)}) ^ netCartierExp prof p := by
  unfold globalSerreTateIdeal
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime
    (pairwise_isCoprime_span_prime_pow prof.pInert hP (netCartierExp prof))]
  simp only [Submodule.mem_iInf]

/-- Local valuation consequence of `HasLocalLubinTateCartierJump` at every finite place `v` over
an inert prime `p ∈ prof.pInert`. -/
theorem valuation_le_of_hasLocalLubinTateCartierJump {K E : Type*} [Field K] [Field E]
    [NumberField E] {prof : MultiPlaceJetProfile K E} {ι : K →+* E} {x : E}
    (hP : ∀ p ∈ prof.pInert, p.Prime)
    (hLT : HasLocalLubinTateCartierJump prof ι x)
    {p : ℕ} (hp : p ∈ prof.pInert) {v : HeightOneSpectrum (𝓞 E)} (hv : (p : 𝓞 E) ∈ v.asIdeal) :
    v.valuation E x ≤ (v.valuation E (p : E)) ^ ((prof.vP p : ℤ) - (prof.eP p : ℤ)) := by
  obtain ⟨hEp, hloc⟩ := hLT p hp
  obtain ⟨hL, hf, hx⟩ := hloc v hv
  have hp' := hP p hp
  have ⟨hvp0, hvp1⟩ := valuation_prime_ne_zero_and_le_one v hp'
  rw [hx]
  have hcomp := valuation_formalComposeCoeff_le_of_lubinTate v hp' hL
    (isFormalInverseSeries_formalInverseSeries hL.1 hL.2.1) hf
  exact hcomp.trans (zpow_le_zpow_of_le_one hvp0 hvp1 (by
    have hle : (supersingularDefectExp prof.a p : ℤ) ≤ (prof.eP p : ℤ) := by exact_mod_cast hEp
    unfold supersingularDefectExp at hle
    omega))

/-- **Valuation-to-Principal-Ideal Criterion**: an algebraic integer `r : 𝓞 E` belongs to
`(Ideal.span {(p : 𝓞 E)}) ^ m` (for a prime `p`) whenever `v(r) ≤ v(p)^m` at every finite place
`v` lying over `p`. -/
theorem mem_span_prime_pow_of_forall_valuation_le {E : Type*} [Field E] [NumberField E]
    {p m : ℕ} (hp : p.Prime) (r : 𝓞 E)
    (h : ∀ v : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ v.asIdeal →
      v.valuation E (algebraMap (𝓞 E) E r) ≤ (v.valuation E (p : E)) ^ (m : ℤ)) :
    r ∈ (Ideal.span {(p : 𝓞 E)}) ^ m := by
  have hdiv_le : ∀ v : HeightOneSpectrum (𝓞 E),
      v.valuation E (algebraMap (𝓞 E) E r / ((p : E) ^ m)) ≤ 1 := by
    intro v
    have ⟨hvp0, _⟩ := valuation_prime_ne_zero_and_le_one v hp
    have hpow0 : v.valuation E ((p : E) ^ m) ≠ 0 := by rw [map_pow]; exact pow_ne_zero m hvp0
    rw [map_div₀, div_le_one₀ (lt_of_le_of_ne zero_le (Ne.symm hpow0))]
    by_cases hv : (p : 𝓞 E) ∈ v.asIdeal
    · simpa [map_pow, zpow_natCast] using h v hv
    · have hvp_eq : v.valuation E (p : E) = 1 := by
        rw [← algebraMap_natCast_ringOfIntegers (E := E) p, v.valuation_of_algebraMap]
        exact v.intValuation_eq_one_iff.mpr hv
      rw [map_pow, hvp_eq, one_pow, v.valuation_of_algebraMap]
      exact v.intValuation_le_one r
  obtain ⟨q, hq⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (K := E) _ hdiv_le
  have hpE0 : (p : E) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hmul : ((p : 𝓞 E) ^ m) * q = r :=
    (IsFractionRing.injective (𝓞 E) E) (by
      rw [map_mul, map_pow, algebraMap_natCast_ringOfIntegers, hq, mul_div_cancel₀ _ hpE0])
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact ⟨q, hmul.symm⟩

/-- **Multi-Place Inert-Prime Vanishing Ideal Existence**: given a data-only jet profile `prof`
over a number field `E` whose inert prime set `prof.pInert` consists of rational primes with
`prof.eP p ≤ prof.vP p`, any `x : E` satisfying `HasLocalLubinTateCartierJump prof ι x` and
`HasSplitPlaceIntegralExpansion prof x` lifts to an algebraic integer `x_int : 𝓞 E` lying in the
nonzero global vanishing ideal `J = globalSerreTateIdeal prof` of exact norm
`∏ p ∈ prof.pInert, p ^ ([E : ℚ] * (vP p - eP p))`. -/
theorem multiPlace_inertPrime_vanishingIdeal_exists {K E : Type*} [Field K] [Field E]
    [NumberField E] (prof : MultiPlaceJetProfile K E) (ι : K →+* E) (x : E)
    (hP : ∀ p ∈ prof.pInert, p.Prime)
    (hDom : ∀ p ∈ prof.pInert, prof.eP p ≤ prof.vP p)
    (hLT : HasLocalLubinTateCartierJump prof ι x)
    (hSplit : HasSplitPlaceIntegralExpansion prof x) :
    ∃ (J : Ideal (𝓞 E)) (x_int : 𝓞 E),
      J = globalSerreTateIdeal prof ∧
      J ≠ ⊥ ∧
      algebraMap (𝓞 E) E x_int = x ∧
      x_int ∈ J ∧
      Ideal.absNorm J =
        ∏ p ∈ prof.pInert, p ^ (Module.finrank ℚ E * netCartierExp prof p) := by
  have hall_le_one : ∀ v : HeightOneSpectrum (𝓞 E), v.valuation E x ≤ 1 := by
    intro v
    by_cases hmem : ∃ p ∈ prof.pInert, (p : 𝓞 E) ∈ v.asIdeal
    · obtain ⟨p, hp, hv⟩ := hmem
      have ⟨hvp0, hvp1⟩ := valuation_prime_ne_zero_and_le_one v (hP p hp)
      have hnn : (0 : ℤ) ≤ (prof.vP p : ℤ) - (prof.eP p : ℤ) := by
        have := hDom p hp; omega
      exact (valuation_le_of_hasLocalLubinTateCartierJump hP hLT hp hv).trans
        (by simpa using zpow_le_zpow_of_le_one hvp0 hvp1 hnn)
    · push Not at hmem
      exact hSplit v hmem
  obtain ⟨x_int, hx_int⟩ :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one (K := E) x hall_le_one
  refine ⟨globalSerreTateIdeal prof, x_int, rfl, globalSerreTateIdeal_ne_bot prof hP,
    hx_int, ?_, absNorm_globalSerreTateIdeal prof⟩
  rw [mem_globalSerreTateIdeal_iff prof hP x_int]
  intro p hp
  apply mem_span_prime_pow_of_forall_valuation_le (hP p hp) x_int
  intro v hv
  rw [hx_int]
  have hcast : (netCartierExp prof p : ℤ) = (prof.vP p : ℤ) - (prof.eP p : ℤ) :=
    Int.ofNat_sub (hDom p hp)
  simpa [← hcast] using valuation_le_of_hasLocalLubinTateCartierJump hP hLT hp hv

/-- **Matrix-Entry Multi-Place Vanishing Ideal Lift**: if each entry `(i₂, i₁)` of
`A : Matrix I₂ I₁ E` carries its own local formal Serre--Tate expansion `localSeries i₂ i₁`
satisfying `HasLocalLubinTateCartierJump { prof with localSeries := localSeries i₂ i₁ } ι (A i₂ i₁)`
and `HasSplitPlaceIntegralExpansion prof (A i₂ i₁)`, then `A` lifts to an integral matrix over
`𝓞 E` all of whose entries lie in `J = globalSerreTateIdeal prof`. -/
theorem multiPlace_inertPrime_matrix_vanishingIdeal_exists {I₁ I₂ K E : Type*} [Field K]
    [Field E] [NumberField E] (prof : MultiPlaceJetProfile K E) (ι : K →+* E)
    (A : Matrix I₂ I₁ E) (localSeries : I₂ → I₁ → ℕ → PowerSeries E)
    (hP : ∀ p ∈ prof.pInert, p.Prime)
    (hDom : ∀ p ∈ prof.pInert, prof.eP p ≤ prof.vP p)
    (hLT : ∀ i₂ i₁,
      HasLocalLubinTateCartierJump { prof with localSeries := localSeries i₂ i₁ } ι (A i₂ i₁))
    (hSplit : ∀ i₂ i₁, HasSplitPlaceIntegralExpansion prof (A i₂ i₁)) :
    ∃ (J : Ideal (𝓞 E)) (A_int : Matrix I₂ I₁ (𝓞 E)),
      J = globalSerreTateIdeal prof ∧
      J ≠ ⊥ ∧
      (∀ i₂ i₁, algebraMap (𝓞 E) E (A_int i₂ i₁) = A i₂ i₁) ∧
      (∀ i₂ i₁, A_int i₂ i₁ ∈ J) := by
  have hex : ∀ i₂ i₁, ∃ r : 𝓞 E,
      algebraMap (𝓞 E) E r = A i₂ i₁ ∧ r ∈ globalSerreTateIdeal prof := fun i₂ i₁ => by
    obtain ⟨J, r, hJ, _, hr, hmem, _⟩ :=
      multiPlace_inertPrime_vanishingIdeal_exists
        { prof with localSeries := localSeries i₂ i₁ } ι (A i₂ i₁) hP hDom (hLT i₂ i₁)
        (hSplit i₂ i₁)
    exact ⟨r, hr, hJ ▸ hmem⟩
  choose A_int hA_eq hA_mem using hex
  exact ⟨globalSerreTateIdeal prof, A_int, rfl, globalSerreTateIdeal_ne_bot prof hP, hA_eq, hA_mem⟩

/-- **Unconditional Defect-Cleared Divisibility**: without assuming `prof.eP p ≤ prof.vP p`,
multiplying `x` by the formal-inversion defect product `∏ p ∈ pInert, p ^ eP(p)` lifts into the
integral Cartier ideal `∏ p ∈ pInert, (p 𝓞 E) ^ vP(p)`. -/
theorem multiPlace_inertPrime_scaled_mem_cartierIdeal {K E : Type*} [Field K] [Field E]
    [NumberField E] (prof : MultiPlaceJetProfile K E) (ι : K →+* E) (x : E)
    (hP : ∀ p ∈ prof.pInert, p.Prime)
    (hLT : HasLocalLubinTateCartierJump prof ι x)
    (hSplit : HasSplitPlaceIntegralExpansion prof x) :
    ∃ y_int : 𝓞 E,
      algebraMap (𝓞 E) E y_int = (∏ p ∈ prof.pInert, (p : E) ^ prof.eP p) * x ∧
      y_int ∈ ∏ p ∈ prof.pInert, (Ideal.span {(p : 𝓞 E)}) ^ prof.vP p := by
  set D : E := ∏ p ∈ prof.pInert, (p : E) ^ prof.eP p
  have hvalD_le : ∀ v : HeightOneSpectrum (𝓞 E), v.valuation E D ≤ 1 := fun v => by
    have hD_int : D = algebraMap (𝓞 E) E (∏ p ∈ prof.pInert, (p : 𝓞 E) ^ prof.eP p) := by
      simp [D]
    rw [hD_int, v.valuation_of_algebraMap]
    exact v.intValuation_le_one _
  have hvalD_at : ∀ v : HeightOneSpectrum (𝓞 E), ∀ p ∈ prof.pInert,
      v.valuation E D ≤ (v.valuation E (p : E)) ^ (prof.eP p : ℤ) := by
    intro v p hp
    have hsplit : D = (p : E) ^ prof.eP p *
        ∏ q ∈ prof.pInert.erase p, (q : E) ^ prof.eP q :=
      (Finset.mul_prod_erase prof.pInert (fun q => (q : E) ^ prof.eP q) hp).symm
    have hrest : v.valuation E (∏ q ∈ prof.pInert.erase p, (q : E) ^ prof.eP q) ≤ 1 := by
      have hr : (∏ q ∈ prof.pInert.erase p, (q : E) ^ prof.eP q) =
          algebraMap (𝓞 E) E (∏ q ∈ prof.pInert.erase p, (q : 𝓞 E) ^ prof.eP q) := by simp
      rw [hr, v.valuation_of_algebraMap]
      exact v.intValuation_le_one _
    rw [hsplit, map_mul, map_pow, zpow_natCast]
    exact (mul_le_mul_right hrest _).trans_eq (mul_one _)
  have hval_Dx_at : ∀ p ∈ prof.pInert, ∀ v : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ v.asIdeal →
      v.valuation E (D * x) ≤ (v.valuation E (p : E)) ^ (prof.vP p : ℤ) := by
    intro p hp v hv
    have ⟨hvp0, _⟩ := valuation_prime_ne_zero_and_le_one v (hP p hp)
    rw [map_mul]
    refine (mul_le_mul' (hvalD_at v p hp)
      (valuation_le_of_hasLocalLubinTateCartierJump hP hLT hp hv)).trans_eq ?_
    rw [← zpow_add₀ hvp0]
    congr 1
    ring
  have hall_le_one : ∀ v : HeightOneSpectrum (𝓞 E), v.valuation E (D * x) ≤ 1 := by
    intro v
    by_cases hmem : ∃ p ∈ prof.pInert, (p : 𝓞 E) ∈ v.asIdeal
    · obtain ⟨p, hp, hv⟩ := hmem
      have ⟨hvp0, hvp1⟩ := valuation_prime_ne_zero_and_le_one v (hP p hp)
      exact (hval_Dx_at p hp v hv).trans (by
        simpa using zpow_le_zpow_of_le_one hvp0 hvp1 (Int.natCast_nonneg (prof.vP p)))
    · push Not at hmem
      rw [map_mul]
      exact (mul_le_mul' (hvalD_le v) (hSplit v hmem)).trans_eq (one_mul 1)
  obtain ⟨y_int, hy_int⟩ :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one (K := E) (D * x) hall_le_one
  refine ⟨y_int, hy_int, ?_⟩
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime
    (pairwise_isCoprime_span_prime_pow prof.pInert hP prof.vP)]
  simp only [Submodule.mem_iInf]
  intro p hp
  apply mem_span_prime_pow_of_forall_valuation_le (hP p hp) y_int
  intro v hv
  rw [hy_int]
  exact hval_Dx_at p hp v hv

end MultiPlaceDivisibilityCore

end PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.SerreTateCompletion

end
end
