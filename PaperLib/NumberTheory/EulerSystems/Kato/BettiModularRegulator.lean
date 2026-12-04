/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import PaperLib.NumberTheory.EulerSystems.Kato.EisensteinKroneckerValue
public import PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods
public import PaperLib.NumberTheory.ModularityLifting.SerreModularity.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Betti Modular-Symbol Periods, Hecke–Euler Norm Compatibility, and Shimura Towers

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) the explicit
quadratic Hecke–Euler polynomial multipliers over $K_f$, multiplicative norm recursion across
coprime conductors, cyclotomic Galois-trace transformation of norm-compatible systems over
$(\mathbb{Z}/m\mathbb{Z})^\times \cong \mathrm{Gal}(\mathbb{Q}(\zeta_m)/\mathbb{Q})$, and concrete
Betti geodesic modular-symbol period synthesis with Shimura sign periods and Birch primitive-twist
unfolding (K. Kato, *Astérisque* **295** (2004), §§3.7, 5.6 & Thm. 6.6; G. Shimura, *Comm. Pure
Appl. Math.* **29** (1976), 783–804):

1. **Quadratic Hecke–Euler Polynomials and Local Multipliers (`heckeEulerPoly`,
   `heckeEulerFactor`, `localHeckeFactor`)**: defines $P_{f, p}(X) = 1 - a_p(f) X +
   \chi_f(p) p^{k - 1} X^2 \in K_f[X]$ for $p \nmid N$ and proves $P_{f, p}(p^{-j}) =
   \mathrm{heckeEulerFactor}(f, j, p)$ together with its complex subfield embedding.
2. **Coprime Conductor Norm Recursion (`heckeEulerFactorProduct`, `heckeTowerAlg`)**: defines the
   multiplicative Euler-factor product across prime divisors, proving coprime multiplicativity
   `heckeEulerFactorProduct_mul_coprime` and prime-step recursion `heckeTowerAlg_mul_prime`.
3. **Cyclotomic Galois-Trace Norm Compatibility (`IsHeckeNormCompatibleSystem`,
   `cyclotomicCharEval_mul_prime_of_normCompatible`, `canonicalHeckeNormSystem`)**: proves that any
   Hecke norm-compatible period system over $(\mathbb{Z}/m\mathbb{Z})^\times$ transforms under
   Galois fiber trace by $P_{f, \ell}(\psi(\ell) \ell^{-j})$, and constructs an explicit
   equidistributed witness via Chinese remainder fiber counting.
4. **Concrete Betti Geodesic Period Tower and Shimura–Birch Synthesis (`bettiGeodesicPeriod`,
   `concreteBeilinsonPeriodTower`, `exists_shimura_bettiHeckeTower`,
   `delta_betti_hecke_two_eleven`)**: combines Shimura period algebraicity
   (`ShimuraPeriods.exists_shimuraPeriods_algebraicLValue`)
   and `EisensteinKroneckerValue.birch_primitiveTwist_period_eq_LValue` with zero uninterpreted
   callbacks, calibrated on Ramanujan's $\Delta$ ($2073 / 2048$ at $\ell = 2, j = 11$).

## Main declarations

In `namespace PaperLib.NumberTheory.EulerSystems.Kato.BettiModularRegulator`:

* `heckeEulerPoly`, `heckeEulerPoly_eval_zero`, `heckeEulerFactor`, `heckeEulerPoly_eval_inv_pow`.
* `coe_heckeEulerFactor`, `localHeckeFactor`, `localHeckeFactor_of_prime`.
* `heckeEulerFactorProduct`, `heckeEulerFactorProduct_one`, `heckeEulerFactorProduct_mul_prime`,
  `heckeEulerFactorProduct_mul_coprime`.
* `heckeTowerAlg`, `heckeTowerAlg_eq_prod_mul`, `heckeTowerAlg_one`, `heckeTowerAlg_mul_prime`.
* `cyclotomicFiberTrace`, `cyclotomicCharEval`, `IsHeckeNormCompatibleSystem`,
  `cyclotomicCharEval_mul_prime_of_normCompatible`,
  `untwistedTrace_eq_heckeTowerAlg_of_normCompatible`, `canonicalHeckeNormSystem`,
  `isHeckeNormCompatible_canonicalHeckeNormSystem`.
* `bettiGeodesicPeriod`, `concreteBeilinsonPeriodTower`,
  `bettiGeodesicPeriod_eq_archimedeanL_and_birch`, `concreteBeilinsonPeriodTower_mul_prime`,
  `exists_shimura_bettiHeckeTower`.
* `delta_betti_hecke_two_eleven`, `heckeTowerAlg_mul_prime_zero_counterexample`.
-/

public section

noncomputable section

open CongruenceSubgroup HeckeRing.GL2 Matrix.GeneralLinearGroup ModularForm NumberField OnePoint
open Polynomial TauCeti
open _root_.UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm NumberField ZMod

namespace PaperLib.NumberTheory.EulerSystems.Kato.BettiModularRegulator

/-! ### 1. Explicit Quadratic Hecke–Euler Polynomials and Local Factors over $K_f$ -/

/-- Explicit degree-two Hecke–Euler polynomial
$P_{f, p}(X) = 1 - a_p(f) X + \chi_f(p) p^{k - 1} X^2 \in K_f[X]$ of a weight-$k$ cuspidal newform
$f \in \mathrm{Newform}(N, k)$ at a good prime $p \nmid N$. -/
@[expose] def heckeEulerPoly {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (p : ℕ)
    (hp : p.Prime) (hpN : ¬ (p ∣ N)) : Polynomial (TauCeti.CoefficientField f) :=
  1 - Polynomial.C (Matrix.GeneralLinearGroup.newformCoeffInt f hk p :
        TauCeti.CoefficientField f) * Polynomial.X +
    Polynomial.C ((Matrix.GeneralLinearGroup.newformCharInt f
        (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hpN)) : TauCeti.CoefficientField f) *
      (p : TauCeti.CoefficientField f) ^ (k - 1)) * Polynomial.X ^ 2

/-- Constant-term normalization $P_{f, p}(0) = 1$. -/
@[simp]
theorem heckeEulerPoly_eval_zero {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (p : ℕ)
    (hp : p.Prime) (hpN : ¬ (p ∣ N)) :
    (heckeEulerPoly f hk p hp hpN).eval 0 = 1 := by
  simp [heckeEulerPoly]

/-- Algebraic Hecke Euler factor $1 - a_p(f) p^{-j} + \chi_f(p) p^{k - 1} (p^{2j})^{-1} \in K_f$
of a weight-$k$ cuspidal newform $f \in \mathrm{Newform}(N, k)$ at a prime $p \nmid N$ and twist
integer $j$. -/
@[expose] def heckeEulerFactor {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (j p : ℕ)
    (hp : p.Prime) (hpN : ¬ (p ∣ N)) : TauCeti.CoefficientField f :=
  1 - (Matrix.GeneralLinearGroup.newformCoeffInt f hk p : TauCeti.CoefficientField f) *
      ((p : TauCeti.CoefficientField f) ^ j)⁻¹ +
    (Matrix.GeneralLinearGroup.newformCharInt f
      (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hpN)) : TauCeti.CoefficientField f) *
      (p : TauCeti.CoefficientField f) ^ (k - 1) *
      ((p : TauCeti.CoefficientField f) ^ (2 * j))⁻¹

/-- Evaluating `heckeEulerPoly` at $X = (p^j)^{-1}$ recovers `heckeEulerFactor`. -/
theorem heckeEulerPoly_eval_inv_pow {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (j p : ℕ)
    (hp : p.Prime) (hpN : ¬ (p ∣ N)) :
    (heckeEulerPoly f hk p hp hpN).eval (((p : TauCeti.CoefficientField f) ^ j)⁻¹) =
      heckeEulerFactor f hk j p hp hpN := by
  simp only [heckeEulerPoly, heckeEulerFactor, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X]
  rw [inv_pow, ← pow_mul, mul_comm j 2]

/-- Complex subfield embedding of `heckeEulerFactor` into `ℂ`. -/
@[simp]
theorem coe_heckeEulerFactor {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (j p : ℕ)
    (hp : p.Prime) (hpN : ¬ (p ∣ N)) :
    ((heckeEulerFactor f hk j p hp hpN : TauCeti.CoefficientField f) : ℂ) =
      1 - ((Matrix.GeneralLinearGroup.newformCoeffInt f hk p :
          TauCeti.CoefficientField f) : ℂ) * ((p : ℂ) ^ j)⁻¹ +
        ((Matrix.GeneralLinearGroup.newformCharInt f
          (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hpN)) :
          TauCeti.CoefficientField f) : ℂ) * (p : ℂ) ^ (k - 1) * ((p : ℂ) ^ (2 * j))⁻¹ := by
  rw [heckeEulerFactor]
  push_cast
  rfl

/-- Totalized local Hecke Euler factor on `ℕ`, equal to `heckeEulerFactor` at primes $p \nmid N$
and `1` otherwise. -/
@[expose] def localHeckeFactor {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (j p : ℕ) :
    TauCeti.CoefficientField f :=
  if hp : p.Prime then
    if hpN : ¬ (p ∣ N) then
      heckeEulerFactor f hk j p hp hpN
    else 1
  else 1

/-- At any prime $p \nmid N$, `localHeckeFactor` agrees with `heckeEulerFactor`. -/
@[simp]
theorem localHeckeFactor_of_prime {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (j : ℕ) {p : ℕ}
    (hp : p.Prime) (hpN : ¬ (p ∣ N)) :
    localHeckeFactor f hk j p = heckeEulerFactor f hk j p hp hpN := by
  simp only [localHeckeFactor, hp, hpN, not_false_eq_true, ↓reduceDIte]

/-! ### 2. Multiplicative Coprime Norm Recursion and Algebraic Hecke Towers -/

/-- Product of local Hecke–Euler factors $\prod_{p \mid m} \mathrm{localHeckeFactor}(f, j, p) \in
K_f$ across the prime divisors of a conductor $m$. -/
@[expose] def heckeEulerFactorProduct {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (j m : ℕ) :
    TauCeti.CoefficientField f :=
  ∏ p ∈ m.primeFactors, localHeckeFactor f hk j p

/-- At conductor $m = 1$, `heckeEulerFactorProduct` equals `1`. -/
@[simp]
theorem heckeEulerFactorProduct_one {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (j : ℕ) :
    heckeEulerFactorProduct f hk j 1 = 1 := by
  rw [heckeEulerFactorProduct, Nat.primeFactors_one, Finset.prod_empty]

/-- Prime-step recursion for `heckeEulerFactorProduct` at primes $\ell \nmid N m$ with $m \ge 1$. -/
theorem heckeEulerFactorProduct_mul_prime {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (j : ℕ)
    {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : ℓ.Prime) (hndvd : ¬ (ℓ ∣ N * m)) :
    heckeEulerFactorProduct f hk j (m * ℓ) =
      heckeEulerFactor f hk j ℓ hℓ (fun h ↦ hndvd (dvd_mul_of_dvd_left h m)) *
        heckeEulerFactorProduct f hk j m := by
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  have hℓN : ¬ (ℓ ∣ N) := fun h ↦ hndvd (dvd_mul_of_dvd_left h m)
  have hℓm : ¬ (ℓ ∣ m) := fun h ↦ hndvd (dvd_mul_of_dvd_right h N)
  have hnotmem : ℓ ∉ m.primeFactors := fun hmem ↦ hℓm (Nat.dvd_of_mem_primeFactors hmem)
  have hpf : (m * ℓ).primeFactors = insert ℓ m.primeFactors := by
    rw [Nat.primeFactors_mul hm0 hℓ.ne_zero, hℓ.primeFactors, Finset.union_comm,
      Finset.singleton_union]
  rw [heckeEulerFactorProduct, heckeEulerFactorProduct, hpf, Finset.prod_insert hnotmem,
    localHeckeFactor_of_prime f hk j hℓ hℓN]

/-- **Multiplicative Norm Recursion Across Coprime Conductors**: for any $m_1, m_2 \ge 1$ with
$\gcd(m_1, m_2) = 1$, `heckeEulerFactorProduct` factors multiplicatively. -/
theorem heckeEulerFactorProduct_mul_coprime {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (j : ℕ)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hcop : Nat.Coprime m₁ m₂) :
    heckeEulerFactorProduct f hk j (m₁ * m₂) =
      heckeEulerFactorProduct f hk j m₁ * heckeEulerFactorProduct f hk j m₂ := by
  have hm₁0 : m₁ ≠ 0 := Nat.one_le_iff_ne_zero.mp hm₁
  have hm₂0 : m₂ ≠ 0 := Nat.one_le_iff_ne_zero.mp hm₂
  have hdisj : Disjoint m₁.primeFactors m₂.primeFactors :=
    Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      (Nat.prime_of_mem_primeFactors hp₁).not_dvd_one
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd
          (Nat.dvd_of_mem_primeFactors hp₁) (Nat.dvd_of_mem_primeFactors hp₂))
  rw [heckeEulerFactorProduct, Nat.primeFactors_mul hm₁0 hm₂0, Finset.prod_union hdisj,
    ← heckeEulerFactorProduct, ← heckeEulerFactorProduct]

/-- Algebraic $K_f$-valued Hecke Euler tower scaling `l_alg` by `heckeEulerFactorProduct`. -/
@[expose] def heckeTowerAlg {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (j : ℕ)
    (l_alg : TauCeti.CoefficientField f) (m : ℕ) : TauCeti.CoefficientField f :=
  (∏ p ∈ m.primeFactors, localHeckeFactor f hk j p) * l_alg

/-- Factorization `heckeTowerAlg f hk j l_alg m = heckeEulerFactorProduct f hk j m * l_alg`. -/
theorem heckeTowerAlg_eq_prod_mul {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (j : ℕ)
    (l_alg : TauCeti.CoefficientField f) (m : ℕ) :
    heckeTowerAlg f hk j l_alg m = heckeEulerFactorProduct f hk j m * l_alg :=
  rfl

/-- At conductor $m = 1$, `heckeTowerAlg` evaluates to the base algebraic $L$-ratio `l_alg`. -/
@[simp]
theorem heckeTowerAlg_one {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (j : ℕ)
    (l_alg : TauCeti.CoefficientField f) :
    heckeTowerAlg f hk j l_alg 1 = l_alg := by
  rw [heckeTowerAlg_eq_prod_mul, heckeEulerFactorProduct_one, one_mul]

/-- Multiplicative prime-step recursion for `heckeTowerAlg` at primes $\ell \nmid N m$ with
$m \ge 1$. -/
theorem heckeTowerAlg_mul_prime {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (j : ℕ)
    (l_alg : TauCeti.CoefficientField f) {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : ℓ.Prime)
    (hndvd : ¬ (ℓ ∣ N * m)) :
    heckeTowerAlg f hk j l_alg (m * ℓ) =
      heckeEulerFactor f hk j ℓ hℓ (fun h ↦ hndvd (dvd_mul_of_dvd_left h m)) *
        heckeTowerAlg f hk j l_alg m := by
  rw [heckeTowerAlg_eq_prod_mul, heckeTowerAlg_eq_prod_mul,
    heckeEulerFactorProduct_mul_prime f hk j hm hℓ hndvd, mul_assoc]

/-! ### 3. Cyclotomic Galois-Trace Norm Compatibility over $(\mathbb{Z}/m\mathbb{Z})^\times$ -/

/-- Cyclotomic Galois fiber trace along the canonical projection
$\pi_{m, \ell} : (\mathbb{Z}/(m\ell)\mathbb{Z})^\times \to (\mathbb{Z}/m\mathbb{Z})^\times$. -/
@[expose] def cyclotomicFiberTrace {K : Type*} [AddCommMonoid K] {m ℓ : ℕ}
    [NeZero m] [NeZero ℓ] (z_top : (ZMod (m * ℓ))ˣ → K) (u : (ZMod m)ˣ) : K :=
  ∑ w ∈ Finset.univ.filter (fun w ↦ ZMod.unitsMap (dvd_mul_right m ℓ) w = u), z_top w

/-- Character-weighted period pairing $\sum_{u \in (\mathbb{Z}/m\mathbb{Z})^\times} \psi(u) z_m(u)$
over $\mathrm{Gal}(\mathbb{Q}(\zeta_m)/\mathbb{Q}) \cong (\mathbb{Z}/m\mathbb{Z})^\times$. -/
@[expose] def cyclotomicCharEval {K : Type*} [CommRing K]
    (z : (m : ℕ) → (ZMod m)ˣ → K) (m : ℕ) [NeZero m] (ψ : (ZMod m)ˣ →* K) : K :=
  ∑ u : (ZMod m)ˣ, ψ u * z m u

/-- **Hecke–Euler Norm Compatibility** for a Galois-indexed modular-symbol / period system
$z : (m : \mathbb{N}) \to (\mathbb{Z}/m\mathbb{Z})^\times \to K_f$ (Kato, *Astérisque* **295**,
Thm. 5.6 & Thm. 6.6): for every $m \ge 1$ and prime $\ell \nmid N m$, the Galois fiber trace from
level $m\ell$ to level $m$ acts by $1 - a_\ell(f) \ell^{-j} \mathrm{Frob}_\ell^{-1} +
\chi_f(\ell) \ell^{k-1} (\ell^{2j})^{-1} \mathrm{Frob}_\ell^{-2}$. -/
@[expose]
def IsHeckeNormCompatibleSystem {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (j : ℕ)
    (z : (m : ℕ) → (ZMod m)ˣ → TauCeti.CoefficientField f) : Prop :=
  ∀ ⦃m ℓ : ℕ⦄ [NeZero m] [NeZero ℓ], (hℓ : ℓ.Prime) → (hndvd : ¬ (ℓ ∣ N * m)) →
    let uℓ : (ZMod m)ˣ :=
      ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr (fun h ↦ hndvd (dvd_mul_of_dvd_right h N)))
    let vℓ : (ZMod N)ˣ :=
      ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr (fun h ↦ hndvd (dvd_mul_of_dvd_left h m)))
    ∀ u : (ZMod m)ˣ,
      cyclotomicFiberTrace (z (m * ℓ)) u =
        z m u -
          (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) *
            ((ℓ : TauCeti.CoefficientField f) ^ j)⁻¹ * z m (uℓ⁻¹ * u) +
          (Matrix.GeneralLinearGroup.newformCharInt f vℓ : TauCeti.CoefficientField f) *
            (ℓ : TauCeti.CoefficientField f) ^ (k - 1) *
            ((ℓ : TauCeti.CoefficientField f) ^ (2 * j))⁻¹ * z m ((uℓ ^ 2)⁻¹ * u)

/-- **Character-Twisted Galois-Trace Transformation Law**: for any `IsHeckeNormCompatibleSystem`
$z$, pulling a character $\psi : (\mathbb{Z}/m\mathbb{Z})^\times \to K_f$ back along
$\pi_{m, \ell}$ multiplies `cyclotomicCharEval` by the exact Hecke polynomial value
$P_{f, \ell}(\psi(u_\ell) \cdot (\ell^j)^{-1})$. -/
theorem cyclotomicCharEval_mul_prime_of_normCompatible {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (j : ℕ)
    {z : (m : ℕ) → (ZMod m)ˣ → TauCeti.CoefficientField f}
    (hz : IsHeckeNormCompatibleSystem f hk j z)
    {m ℓ : ℕ} [NeZero m] [NeZero ℓ] (hℓ : ℓ.Prime) (hndvd : ¬ (ℓ ∣ N * m))
    (ψ : (ZMod m)ˣ →* TauCeti.CoefficientField f) :
    let uℓ : (ZMod m)ˣ :=
      ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr (fun h ↦ hndvd (dvd_mul_of_dvd_right h N)))
    cyclotomicCharEval z (m * ℓ) (ψ.comp (ZMod.unitsMap (dvd_mul_right m ℓ))) =
      (heckeEulerPoly f hk ℓ hℓ (fun h ↦ hndvd (dvd_mul_of_dvd_left h m))).eval
        (ψ uℓ * ((ℓ : TauCeti.CoefficientField f) ^ j)⁻¹) *
        cyclotomicCharEval z m ψ := by
  intro uℓ
  have hℓN : ¬ (ℓ ∣ N) := fun h ↦ hndvd (dvd_mul_of_dvd_left h m)
  let π := ZMod.unitsMap (dvd_mul_right m ℓ)
  have hfib : cyclotomicCharEval z (m * ℓ) (ψ.comp π) =
      ∑ u : (ZMod m)ˣ, ψ u * cyclotomicFiberTrace (z (m * ℓ)) u := by
    rw [cyclotomicCharEval, ← Finset.sum_fiberwise_of_maps_to
      (g := π) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [cyclotomicFiberTrace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [MonoidHom.comp_apply, (Finset.mem_filter.mp hw).2]
  have hshift₁ (g : (ZMod m)ˣ) :
      (∑ u : (ZMod m)ˣ, ψ u * z m (g⁻¹ * u)) = ψ g * cyclotomicCharEval z m ψ := by
    rw [← Equiv.sum_comp (Equiv.mulLeft g), cyclotomicCharEval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change ψ (g * u) * z m (g⁻¹ * (g * u)) = ψ g * (ψ u * z m u)
    rw [map_mul, inv_mul_cancel_left]
    ring
  rw [hfib]
  have hnorm_sum :
      (∑ u : (ZMod m)ˣ, ψ u * cyclotomicFiberTrace (z (m * ℓ)) u) =
        cyclotomicCharEval z m ψ -
          (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) *
            ((ℓ : TauCeti.CoefficientField f) ^ j)⁻¹ *
            (∑ u : (ZMod m)ˣ, ψ u * z m (uℓ⁻¹ * u)) +
          (Matrix.GeneralLinearGroup.newformCharInt f
              (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
              TauCeti.CoefficientField f) *
            (ℓ : TauCeti.CoefficientField f) ^ (k - 1) *
            ((ℓ : TauCeti.CoefficientField f) ^ (2 * j))⁻¹ *
            (∑ u : (ZMod m)ˣ, ψ u * z m ((uℓ ^ 2)⁻¹ * u)) := by
    simp_rw [hz hℓ hndvd, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum, cyclotomicCharEval]
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl ?_) ?_ <;>
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        ring
  rw [hnorm_sum, hshift₁ uℓ, hshift₁ (uℓ ^ 2), map_pow]
  simp only [heckeEulerPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  rw [mul_pow, inv_pow, ← pow_mul, mul_comm j 2]
  ring

private theorem sum_zmod_units_congr {K : Type*} [AddCommMonoid K]
    (z : (m : ℕ) → (ZMod m)ˣ → K) {a b : ℕ} [inst₁ : NeZero a] [inst₂ : NeZero b] (h : a = b) :
    (∑ u : (ZMod a)ˣ, z a u) = ∑ u : (ZMod b)ˣ, z b u := by
  subst h
  have : inst₁ = inst₂ := Subsingleton.elim _ _
  subst this
  rfl

/-- **Squarefree Galois-Trace Descent**: for any `IsHeckeNormCompatibleSystem` $z$ and any
squarefree conductor $m$ coprime to $N$, the Galois trace over $(\mathbb{Z}/m\mathbb{Z})^\times$
equals `heckeTowerAlg f hk j (∑ u, z 1 u) m`. -/
theorem untwistedTrace_eq_heckeTowerAlg_of_normCompatible {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (j : ℕ)
    {z : (m : ℕ) → (ZMod m)ˣ → TauCeti.CoefficientField f}
    (hz : IsHeckeNormCompatibleSystem f hk j z)
    {m : ℕ} [inst : NeZero m] (hm_sq : Squarefree m) (hm_cop : Nat.Coprime m N) :
    (∑ u : (ZMod m)ˣ, z m u) = heckeTowerAlg f hk j (∑ u : (ZMod 1)ˣ, z 1 u) m := by
  revert inst hm_sq hm_cop
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro inst hm_sq hm_cop
    have hm0 : m ≠ 0 := inst.ne
    rcases eq_or_ne m 1 with rfl | hm1
    · rw [heckeTowerAlg_one]
    · let ℓ : ℕ := m.minFac
      have hℓ : ℓ.Prime := Nat.minFac_prime hm1
      have : NeZero ℓ := ⟨hℓ.ne_zero⟩
      have hdvd : ℓ ∣ m := Nat.minFac_dvd m
      let m₀ : ℕ := m / ℓ
      have hm_eq : m₀ * ℓ = m := Nat.div_mul_cancel hdvd
      have hm₀_ne : m₀ ≠ 0 := fun h0 ↦ hm0 (by rw [← hm_eq, h0, zero_mul])
      have : NeZero m₀ := ⟨hm₀_ne⟩
      have hm₀_ge : 1 ≤ m₀ := Nat.one_le_iff_ne_zero.mpr hm₀_ne
      have hm₀_lt : m₀ < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hℓ.one_lt
      have hm_sq' : Squarefree (m₀ * ℓ) := hm_eq.symm ▸ hm_sq
      have hm_cop' : Nat.Coprime (m₀ * ℓ) N := hm_eq.symm ▸ hm_cop
      have hℓ_ndvd_N : ¬ (ℓ ∣ N) := hℓ.coprime_iff_not_dvd.mp hm_cop'.coprime_mul_left
      have hℓ_ndvd_m₀ : ¬ (ℓ ∣ m₀) := fun h ↦
        hℓ.not_isUnit (hm_sq' ℓ (mul_dvd_mul_right h ℓ))
      have hndvd : ¬ (ℓ ∣ N * m₀) := by
        rw [hℓ.dvd_mul, not_or]
        exact ⟨hℓ_ndvd_N, hℓ_ndvd_m₀⟩
      have htriv := cyclotomicCharEval_mul_prime_of_normCompatible f hk j hz
        (m := m₀) (ℓ := ℓ) hℓ hndvd 1
      dsimp only at htriv
      simp only [cyclotomicCharEval, MonoidHom.comp_apply, MonoidHom.one_apply, one_mul,
        heckeEulerPoly_eval_inv_pow] at htriv
      rw [sum_zmod_units_congr z hm_eq.symm, htriv,
        ih m₀ hm₀_lt hm_sq'.of_mul_left hm_cop'.coprime_mul_right,
        ← hm_eq, ← heckeTowerAlg_mul_prime f hk j _ hm₀_ge hℓ hndvd]

private theorem card_fiber_unitsMap_mul_coprime {m ℓ : ℕ} [NeZero m] [NeZero ℓ]
    (hcop : m.Coprime ℓ) (u : (ZMod m)ˣ) :
    (Finset.univ.filter (fun w : (ZMod (m * ℓ))ˣ ↦
      ZMod.unitsMap (dvd_mul_right m ℓ) w = u)).card = ℓ.totient := by
  have : NeZero (m * ℓ) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne ℓ)⟩
  let e : (ZMod (m * ℓ))ˣ ≃* (ZMod m)ˣ × (ZMod ℓ)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  have hproj : ∀ w : (ZMod (m * ℓ))ˣ, (e w).1 = ZMod.unitsMap (dvd_mul_right m ℓ) w := by
    intro w
    apply Units.ext
    have hrh : (RingHom.fst (ZMod m) (ZMod ℓ)).comp (ZMod.chineseRemainder hcop).toRingHom =
        ZMod.castHom (dvd_mul_right m ℓ) (ZMod m) := Subsingleton.elim _ _
    exact RingHom.congr_fun hrh (w : ZMod (m * ℓ))
  have hcard :
      (Finset.univ.filter (fun w : (ZMod (m * ℓ))ˣ ↦
        ZMod.unitsMap (dvd_mul_right m ℓ) w = u)).card =
      (Finset.univ : Finset (ZMod ℓ)ˣ).card := by
    refine Finset.card_bij (fun w _ ↦ (e w).2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro w₁ hw₁ w₂ hw₂ h2
      apply e.injective
      refine Prod.ext ?_ h2
      rw [hproj, (Finset.mem_filter.mp hw₁).2, hproj, (Finset.mem_filter.mp hw₂).2]
    · intro v _
      refine ⟨e.symm (u, v), ?_, by simp⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [← hproj, e.apply_symm_apply]⟩
  rw [hcard, Finset.card_univ, ZMod.card_units_eq_totient]

/-- **Canonical Equidistributed Hecke System** over $(\mathbb{Z}/m\mathbb{Z})^\times$
with base class $c_0 \in K_f$. -/
@[expose] def canonicalHeckeNormSystem {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (j : ℕ)
    (c₀ : TauCeti.CoefficientField f) (m : ℕ) (_u : (ZMod m)ˣ) :
    TauCeti.CoefficientField f :=
  ((m.totient : TauCeti.CoefficientField f))⁻¹ * heckeTowerAlg f hk j c₀ m

/-- **Unconditional Non-Vacuity of `IsHeckeNormCompatibleSystem`**: `canonicalHeckeNormSystem`
satisfies `IsHeckeNormCompatibleSystem` for every $c_0 \in K_f$ and normalizes to $c_0$ at $m = 1$.
-/
theorem isHeckeNormCompatible_canonicalHeckeNormSystem {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (j : ℕ)
    (c₀ : TauCeti.CoefficientField f) :
    IsHeckeNormCompatibleSystem f hk j (canonicalHeckeNormSystem f hk j c₀) ∧
      (∑ u : (ZMod 1)ˣ, canonicalHeckeNormSystem f hk j c₀ 1 u) = c₀ := by
  refine ⟨fun m ℓ _ _ hℓ hndvd ↦ ?_, ?_⟩
  · intro uℓ vℓ u
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
    have hcop_mℓ : m.Coprime ℓ :=
      (hℓ.coprime_iff_not_dvd.mpr (fun h ↦ hndvd (dvd_mul_of_dvd_right h N))).symm
    have hφℓ_ne : (ℓ.totient : TauCeti.CoefficientField f) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hℓ.pos).ne'
    rw [cyclotomicFiberTrace]
    simp only [canonicalHeckeNormSystem, Finset.sum_const, nsmul_eq_mul,
      card_fiber_unitsMap_mul_coprime hcop_mℓ u, Nat.totient_mul hcop_mℓ, Nat.cast_mul,
      mul_inv_rev, heckeTowerAlg_mul_prime f hk j c₀ hm hℓ hndvd]
    have hcancel :
        (ℓ.totient : TauCeti.CoefficientField f) *
          (((ℓ.totient : TauCeti.CoefficientField f))⁻¹ *
            ((m.totient : TauCeti.CoefficientField f))⁻¹) =
          ((m.totient : TauCeti.CoefficientField f))⁻¹ := by
      rw [← mul_assoc, mul_inv_cancel₀ hφℓ_ne, one_mul]
    rw [← mul_assoc (ℓ.totient : TauCeti.CoefficientField f), hcancel, heckeEulerFactor]
    ring
  · rw [Finset.univ_unique, Finset.sum_singleton, canonicalHeckeNormSystem, Nat.totient_one,
      Nat.cast_one, inv_one, one_mul, heckeTowerAlg_one]

/-! ### 4. Concrete Betti Modular-Symbol Periods and Shimura–Birch Synthesis -/

/-- **Concrete Geodesic Modular-Symbol Period** $\int_0^{i\infty} f(\tau) \tau^{j - 1}\,d\tau$
of a cuspidal newform $f \in \mathrm{Newform}(N, k)$ at twist integer $j$. -/
@[expose] def bettiGeodesicPeriod {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (j : ℕ) : ℂ :=
  TauCeti.cuspIntegral (fun τ : ℍ ↦ f.toCuspForm τ * (τ : ℂ) ^ (j - 1)) ((0 : ℚ) : OnePoint ℚ) ∞

/-- **Concrete Archimedean Hecke–Euler Period Tower** scaling `bettiGeodesicPeriod f j` by
`heckeEulerFactorProduct f hk j m`. -/
@[expose] def concreteBeilinsonPeriodTower {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (m j : ℕ) : ℂ :=
  ((heckeEulerFactorProduct f hk j m : TauCeti.CoefficientField f) : ℂ) * bettiGeodesicPeriod f j

/-- **Concrete Untwisted Mellin–Birch Unfolding**: for every $k > 0$ and $j \ge 1$,
`bettiGeodesicPeriod f j` equals both `ShimuraPeriods.criticalArchimedeanPeriod f hk0 j` and the
conductor-$1$ additive-twist Birch period sum from `EisensteinKroneckerValue`. -/
theorem bettiGeodesicPeriod_eq_archimedeanL_and_birch {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk0 : 0 < (k : ℤ)) {j : ℕ} (hj_lo : 1 ≤ j) :
    bettiGeodesicPeriod f j = ShimuraPeriods.criticalArchimedeanPeriod f hk0 j ∧
      bettiGeodesicPeriod f j =
        EisensteinKroneckerValue.additiveTwistPeriodSum f.toCuspForm
          (1 : DirichletCharacter ℂ 1) j ∧
      bettiGeodesicPeriod f j =
        gaussSum (1 : DirichletCharacter ℂ 1)⁻¹ ZMod.stdAddChar *
          (Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j) *
          ModularForm.L hk0
            (CuspForm.twist (1 : DirichletCharacter ℂ 1)
              (⟨1, by ring⟩ : N * 1 ∣ N * (1 * 1))
              (dvd_mul_left (1 * 1) N) f.toCuspForm) (j : ℂ) := by
  have hj_nat : j - 1 + 1 = j := Nat.sub_add_cancel hj_lo
  have hj_cast : ((j - 1 : ℕ) + 1 : ℂ) = (j : ℂ) := by exact_mod_cast hj_nat
  have harch : bettiGeodesicPeriod f j = ShimuraPeriods.criticalArchimedeanPeriod f hk0 j := by
    rw [bettiGeodesicPeriod, TauCeti.cuspIntegral_mul_pow_zero_infty_eq_L hk0, hj_nat,
      ← Complex.Gamma_nat_eq_factorial, hj_cast, ShimuraPeriods.criticalArchimedeanPeriod_def]
  have hadd1 : bettiGeodesicPeriod f j =
      EisensteinKroneckerValue.additiveTwistPeriodSum f.toCuspForm
        (1 : DirichletCharacter ℂ 1) j := by
    rw [EisensteinKroneckerValue.additiveTwistPeriodSum_def, Finset.univ_unique,
      Finset.sum_singleton, inv_one, MulChar.one_apply (isUnit_of_subsingleton _), one_mul]
    have hval : ∀ x : ZMod 1, ((x.val : ℝ) / ((1 : ℕ) : ℝ)) = 0 := fun x ↦ by
      have hx : x.val = 0 := Nat.lt_one_iff.mp (ZMod.val_lt x)
      simp [hx]
    simp_rw [hval, zero_vadd, bettiGeodesicPeriod]
  have hprim1 : (1 : DirichletCharacter ℂ 1).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    exact DirichletCharacter.eq_one_iff_conductor_eq_one.mp rfl
  refine ⟨harch, hadd1, hadd1.trans ?_⟩
  rw [EisensteinKroneckerValue.additiveTwistPeriodSum_def]
  exact EisensteinKroneckerValue.birch_primitiveTwist_period_eq_LValue f hk0 hj_lo hprim1

/-- Prime-step Euler recursion on `concreteBeilinsonPeriodTower` for $m \ge 1$ and $\ell \nmid N m$.
-/
theorem concreteBeilinsonPeriodTower_mul_prime {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (j : ℕ)
    {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : ℓ.Prime) (hndvd : ¬ (ℓ ∣ N * m)) :
    concreteBeilinsonPeriodTower f hk (m * ℓ) j =
      ((heckeEulerFactor f hk j ℓ hℓ (fun h ↦ hndvd (dvd_mul_of_dvd_left h m)) :
          TauCeti.CoefficientField f) : ℂ) *
        concreteBeilinsonPeriodTower f hk m j := by
  rw [concreteBeilinsonPeriodTower, concreteBeilinsonPeriodTower,
    heckeEulerFactorProduct_mul_prime f hk j hm hℓ hndvd, IntermediateField.coe_mul, mul_assoc]

/-- **BettiModularRegulator Main Theorem**: unconditional synthesis of concrete nonzero Shimura sign
periods $(\Omega_+, \Omega_-)$ (simultaneous across all critical integers $1 \le j \le k - 1$),
algebraic critical $L$-ratios $l_{\mathrm{alg}}(j) \in K_f$, norm-compatible cyclotomic systems over
$(\mathbb{Z}/m\mathbb{Z})^\times$, and Birch primitive-twist period unfolding (`0` callbacks). -/
theorem exists_shimura_bettiHeckeTower {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (hk0 : 0 < (k : ℤ))
    [NumberField (TauCeti.CoefficientField f)] :
    ∃ (Ω_plus Ω_minus : ℂ),
      Ω_plus ≠ 0 ∧ Ω_minus ≠ 0 ∧
      ∀ {j : ℕ}, 1 ≤ j → j ≤ k - 1 →
        ∃ (l_alg : TauCeti.CoefficientField f)
          (z : (m : ℕ) → (ZMod m)ˣ → TauCeti.CoefficientField f),
          IsHeckeNormCompatibleSystem f hk j z ∧
          ((l_alg : ℂ) * (if Even j then Ω_plus else Ω_minus) = bettiGeodesicPeriod f j) ∧
          (∀ m : ℕ,
            ((heckeTowerAlg f hk j l_alg m : TauCeti.CoefficientField f) : ℂ) *
              (if Even j then Ω_plus else Ω_minus) =
              concreteBeilinsonPeriodTower f hk m j) ∧
          (∀ {m : ℕ} [NeZero m], Squarefree m → Nat.Coprime m N →
            ((∑ u : (ZMod m)ˣ, z m u : TauCeti.CoefficientField f) : ℂ) *
              (if Even j then Ω_plus else Ω_minus) =
              concreteBeilinsonPeriodTower f hk m j) ∧
          (∀ {L : ℕ} [NeZero L] {χ : DirichletCharacter ℂ L}, χ.IsPrimitive →
            EisensteinKroneckerValue.additiveTwistPeriodSum f.toCuspForm χ j =
              gaussSum χ⁻¹ ZMod.stdAddChar *
                (Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j) *
                ModularForm.L hk0
                  (CuspForm.twist χ (⟨L, by ring⟩ : N * L ∣ N * (L * L))
                    (dvd_mul_left (L * L) N) f.toCuspForm) (j : ℂ)) := by
  obtain ⟨Ω_plus, Ω_minus, hplus, hminus, hshim⟩ :=
    ShimuraPeriods.exists_shimuraPeriods_algebraicLValue f hk hk0
  refine ⟨Ω_plus, Ω_minus, hplus, hminus, fun {j} hj_lo hj_hi ↦ ?_⟩
  have hΩ_ne : (if Even j then Ω_plus else Ω_minus) ≠ 0 := by
    split_ifs <;> assumption
  have hmem : bettiGeodesicPeriod f j / (if Even j then Ω_plus else Ω_minus) ∈
      TauCeti.CoefficientField f := by
    rw [(bettiGeodesicPeriod_eq_archimedeanL_and_birch f hk0 hj_lo).1,
      ShimuraPeriods.criticalArchimedeanPeriod_def]
    exact hshim hj_lo hj_hi
  let l_alg : TauCeti.CoefficientField f :=
    ⟨bettiGeodesicPeriod f j / (if Even j then Ω_plus else Ω_minus), hmem⟩
  have hl_eq : (l_alg : ℂ) * (if Even j then Ω_plus else Ω_minus) = bettiGeodesicPeriod f j :=
    div_mul_cancel₀ _ hΩ_ne
  obtain ⟨hz_norm, hz_one⟩ := isHeckeNormCompatible_canonicalHeckeNormSystem f hk j l_alg
  have htower_eq : ∀ m : ℕ,
      ((heckeTowerAlg f hk j l_alg m : TauCeti.CoefficientField f) : ℂ) *
        (if Even j then Ω_plus else Ω_minus) =
        concreteBeilinsonPeriodTower f hk m j := fun m ↦ by
    rw [heckeTowerAlg_eq_prod_mul, IntermediateField.coe_mul, mul_assoc, hl_eq,
      concreteBeilinsonPeriodTower]
  refine ⟨l_alg, canonicalHeckeNormSystem f hk j l_alg, hz_norm, hl_eq, htower_eq,
    fun {m} _ hm_sq hm_cop ↦ ?_, fun {L} _ {χ} hprim ↦ ?_⟩
  · rw [untwistedTrace_eq_heckeTowerAlg_of_normCompatible f hk j hz_norm hm_sq hm_cop, hz_one,
      htower_eq m]
  · rw [EisensteinKroneckerValue.additiveTwistPeriodSum_def]
    exact EisensteinKroneckerValue.birch_primitiveTwist_period_eq_LValue f hk0 hj_lo hprim

/-! ### 5. Ramanujan $\Delta$ Ground Witness and Conductor-$0$ Sharpness -/

/-- **Closed Ground Witness on Ramanujan's $\Delta$ ($N = 1, k = 12, p = 2, j = 11$)**: the
algebraic Hecke–Euler factor at $p = 2, j = 11$ equals $2073 / 2048$, and both
`bettiGeodesicPeriod` and `concreteBeilinsonPeriodTower` at $m = 2, j = 11$ are strictly nonzero. -/
theorem delta_betti_hecke_two_eleven :
    ((heckeEulerFactor EisensteinKroneckerValue.ramanujanDeltaNewform (by norm_num) 11 2
        Nat.prime_two (by norm_num) :
        TauCeti.CoefficientField EisensteinKroneckerValue.ramanujanDeltaNewform) : ℂ) =
      2073 / 2048 ∧
      bettiGeodesicPeriod EisensteinKroneckerValue.ramanujanDeltaNewform 11 ≠ 0 ∧
      concreteBeilinsonPeriodTower EisensteinKroneckerValue.ramanujanDeltaNewform
        (by norm_num) 2 11 ≠ 0 := by
  let Δ := EisensteinKroneckerValue.ramanujanDeltaNewform
  have hfac : ((heckeEulerFactor Δ (by norm_num) 11 2 Nat.prime_two (by norm_num) :
      TauCeti.CoefficientField Δ) : ℂ) = 2073 / 2048 := by
    rw [coe_heckeEulerFactor, Matrix.GeneralLinearGroup.coe_newformCoeffInt,
      Matrix.GeneralLinearGroup.coe_newformCharInt]
    have hτ2 : (qExpansion 1 Δ.toCuspForm).coeff 2 = -24 := by
      rw [EisensteinKroneckerValue.ramanujanDeltaNewform_toCuspForm,
        TauCeti.coe_discriminantEigenform]
      exact TauCeti.ModularForm.discriminant_qExpansion_coeff_two
    have hχ2 : (Δ.χ (ZMod.unitOfCoprime 2 (by decide)) : ℂ) = 1 := by
      have hχ1 : Δ.χ = 1 := TauCeti.discriminantEigenform_χ
      rw [hχ1]
      simp
    rw [hτ2, hχ2]
    norm_num
  have hγ_ne : Complex.Gamma ((11 : ℕ) : ℂ) / (-2 * Real.pi * Complex.I) ^ 11 ≠ 0 := by
    refine div_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by norm_num))
      (pow_ne_zero 11 (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero))
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hL_ne : ModularForm.L (by norm_num : (0 : ℤ) < (12 : ℕ)) Δ.toCuspForm ((11 : ℕ) : ℂ) ≠ 0 :=
    Δ.L_ne_zero_of_lt_re (by norm_num) (by norm_num)
  have hbetti_ne : bettiGeodesicPeriod Δ 11 ≠ 0 := by
    rw [(bettiGeodesicPeriod_eq_archimedeanL_and_birch Δ (by norm_num) (by norm_num)).1,
      ShimuraPeriods.criticalArchimedeanPeriod_def]
    exact mul_ne_zero hγ_ne hL_ne
  refine ⟨hfac, hbetti_ne, ?_⟩
  have hprod2 : heckeEulerFactorProduct Δ (by norm_num) 11 2 =
      heckeEulerFactor Δ (by norm_num) 11 2 Nat.prime_two (by norm_num) := by
    simpa using heckeEulerFactorProduct_mul_prime Δ (by norm_num) 11
      (m := 1) (ℓ := 2) (by norm_num) Nat.prime_two (by norm_num)
  rw [concreteBeilinsonPeriodTower, hprod2, hfac]
  exact mul_ne_zero (by norm_num) hbetti_ne

/-- **Hypothesis Sharpness (`hm : 1 ≤ m` in `heckeTowerAlg_mul_prime`)**: dropping $1 \le m$ at
$m = 0, \ell = 2, j = 11$ for Ramanujan's $\Delta$ strictly falsifies the prime-step recursion. -/
theorem heckeTowerAlg_mul_prime_zero_counterexample :
    heckeTowerAlg EisensteinKroneckerValue.ramanujanDeltaNewform (by norm_num) 11 1 (0 * 2) ≠
      heckeEulerFactor EisensteinKroneckerValue.ramanujanDeltaNewform (by norm_num) 11 2
        Nat.prime_two (by norm_num) *
        heckeTowerAlg EisensteinKroneckerValue.ramanujanDeltaNewform (by norm_num) 11 1 0 := by
  intro heq
  have hcoe := congrArg (TauCeti.CoefficientField
    EisensteinKroneckerValue.ramanujanDeltaNewform).subtype heq
  have hz0 : heckeTowerAlg EisensteinKroneckerValue.ramanujanDeltaNewform
      (by norm_num) 11 1 0 = 1 := by
    rw [heckeTowerAlg, Nat.primeFactors_zero, Finset.prod_empty, one_mul]
  rw [zero_mul, hz0, map_mul, map_one, mul_one] at hcoe
  change (1 : ℂ) = ((heckeEulerFactor EisensteinKroneckerValue.ramanujanDeltaNewform
    (by norm_num) 11 2 Nat.prime_two (by norm_num) : _) : ℂ) at hcoe
  rw [delta_betti_hecke_two_eleven.1] at hcoe
  norm_num at hcoe

end PaperLib.NumberTheory.EulerSystems.Kato.BettiModularRegulator

end
