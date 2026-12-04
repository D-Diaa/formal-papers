module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.Padics.PadicIntegers

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Split-Prime Ordinary $U_p$-Stabilization and Non-Vanishing Euler Multipliers

At a prime $p$ that splits as $p = \mathfrak{p}\overline{\mathfrak{p}}$ in an imaginary quadratic
field, unstabilized local Siegel and Klingen factors carry $p$-adic denominators obstruction terms
that prevent direct $\Lambda$-adic interpolation across weights and levels. Following Skinner and
Urban (2014, *Inventiones Mathematicae* 195, Sections 9.3--9.5 and 10.2), constructing a
$\Lambda$-adic Klingen Eisenstein family requires replacing an unstabilized Satake parameter pair
$(\alpha, \beta) \in \mathbb{Z}_p \times \mathbb{Z}_p$ by its ordinary $U_p$-eigenprojection.

This module develops the complete $p$-adic algebraic and topological theory of ordinary Satake root
pairs, $U_p$-stabilized Hecke--Siegel coefficient sequences, dual companion slope projections,
quadratic Hecke generating-function telescoping, local-ring unit invertibility of ordinary and
rank-$r$ Klingen doubling Euler multipliers, Dwork--Hida trace congruences, Hida's ordinarity
criterion, and supersingular slope decay.

## Mathematical overview

1. **Ordinary Satake root pairs and local-ring geometry**: `OrdinarySatakeRoot p` packages a pair
   $(\alpha, \beta) \in \mathbb{Z}_p \times \mathbb{Z}_p$ with $\alpha \in \mathbb{Z}_p^\times$ a
   $p$-adic unit and $p \mid \beta$ in $\mathbb{Z}_p$. Because $\alpha$ has $p$-adic norm $1$ while
   $\beta$ lies in the maximal ideal $p\mathbb{Z}_p$ of norm strictly less than $1$, the two Satake
   roots are automatically distinct ($\alpha \neq \beta$).
2. **Ground families, unit twists, and Adams base-change powers**: we construct three concrete
   unconditional families (`canonicalEisensteinSatake`, `twistedUnitSatake`,
   `principalShiftSatake`), together with unit-character twists `twistByUnitSatake` and Adams /
   base-change powers `powOrdinarySatake`.
3. **Unstabilized Hecke--Siegel sequences and three-term recurrence**: for any
   $\alpha, \beta \in \mathbb{Z}_p$, the complete homogeneous symmetric sequence
   $a_m(\alpha, \beta) = \sum_{j=0}^m \alpha^{m-j}\beta^j$ satisfies symmetry, left/right Horner
   recursions, the Binet identity $(\alpha - \beta)a_m = \alpha^{m+1} - \beta^{m+1}$, and the
   three-term Hecke recurrence $a_{m+2} = (\alpha + \beta)a_{m+1} - \alpha\beta a_m$.
4. **Ordinary $U_p$-stabilization vs. companion slope projection**: the ordinary stabilization
   $a_m^{\mathrm{ord}}(\alpha, \beta) = a_{m+1}(\alpha, \beta) - \beta a_m(\alpha, \beta)$ equals
   $\alpha^{m+1}$, hence satisfies $a_{m+1}^{\mathrm{ord}} = \alpha a_m^{\mathrm{ord}}$ and remains
   a unit in $\mathbb{Z}_p^\times$ for all $m \ge 0$. Dually, the companion projection
   $a_m^{\mathrm{comp}}(\alpha, \beta) = a_{m+1}(\alpha, \beta) - \alpha a_m(\alpha, \beta)$ equals
   $\beta^{m+1} \in p^{m+1}\mathbb{Z}_p$ and converges $p$-adically to $0$ as $m \to \infty$.
5. **Hecke polynomials and generating-function telescoping**: over $\mathbb{Z}_p[X]$, both the
   linear stabilization factor $(1 - \beta X)$ and the reciprocal Hecke quadratic polynomial
   $(1 - \alpha X)(1 - \beta X) = 1 - (\alpha + \beta)X + \alpha\beta X^2$ telescope the truncated
   Hecke generating polynomial $\sum_{m=0}^N a_m(\alpha, \beta) X^m$ into closed boundary terms.
6. **Unit invertibility of ordinary and Klingen Euler multipliers**: using the maximal ideal
   $\mathfrak{m} = p\mathbb{Z}_p$ of the local ring $\mathbb{Z}_p$, the Euler stabilization factor
   $\mathcal{E}_p^{\mathrm{ord}}(\alpha, \beta) = 1 - \beta\alpha^{-1}$ is proved to be a unit in
   $\mathbb{Z}_p^\times$, so no $p$-stabilization trivial zero occurs. Normalized $U_p$-iterates
   $\alpha^{-m} a_m(\alpha, \beta)$ converge in $\mathbb{Z}_p$ to
   $\mathcal{E}_p^{\mathrm{ord}}(\alpha, \beta)^{-1}$, and arbitrary rank-$r$ diagonal and
   rank-$(r, s)$ Klingen doubling Euler products remain $p$-adic units.
7. **Dwork--Hida congruences, Hida's ordinarity criterion, and supersingular decay**: we prove
   $p \mid (\alpha + \beta)^n - \alpha^n$ for all $n \in \mathbb{N}$, higher Teichmüller /
   Dwork--Hida congruences modulo $p^{k+1}$ at exponent $p^k$, Hida's equivalence between
   $\alpha \in \mathbb{Z}_p^\times$ and $a_1(\alpha, \beta) \in \mathbb{Z}_p^\times$ when
   $p \mid \beta$, and the sharpness theorem `supersingular_non_unit_decay` showing that at the
   supersingular locus $(\alpha, \beta) = (p, p)$, $a_m(p, p) = (m + 1)p^m$ is divisible by $p^m$
   and non-invertible in $\mathbb{Z}_p$ for every $m \ge 1$.

## Main declarations

* `UnitaryShimura.OrdinaryStabilization.OrdinarySatakeRoot`,
  `UnitaryShimura.OrdinaryStabilization.canonicalEisensteinSatake`,
  `UnitaryShimura.OrdinaryStabilization.twistedUnitSatake`,
  `UnitaryShimura.OrdinaryStabilization.principalShiftSatake`,
  `UnitaryShimura.OrdinaryStabilization.powOrdinarySatake`,
  `UnitaryShimura.OrdinaryStabilization.twistByUnitSatake`
* `UnitaryShimura.OrdinaryStabilization.unstabilizedHeckeCoeff`,
  `UnitaryShimura.OrdinaryStabilization.ordinaryStabilizedCoeff`,
  `UnitaryShimura.OrdinaryStabilization.companionStabilizedCoeff`,
  `UnitaryShimura.OrdinaryStabilization.ordinaryStabilizedCoeff_eq_pow`,
  `UnitaryShimura.OrdinaryStabilization.ordinaryStabilizedCoeff_succ`,
  `UnitaryShimura.OrdinaryStabilization.isUnit_ordinaryStabilizedCoeff`,
  `UnitaryShimura.OrdinaryStabilization.unstabilizedHeckeCoeff_recurrence`
* `UnitaryShimura.OrdinaryStabilization.heckeQuadraticPoly`,
  `UnitaryShimura.OrdinaryStabilization.reciprocalHeckePoly`,
  `UnitaryShimura.OrdinaryStabilization.truncatedHeckeGenPoly`,
  `UnitaryShimura.OrdinaryStabilization.reciprocalHeckePoly_mul_truncatedHeckeGenPoly`
* `UnitaryShimura.OrdinaryStabilization.ordinaryEulerMultiplier`,
  `UnitaryShimura.OrdinaryStabilization.isUnit_ordinaryEulerMultiplier`,
  `UnitaryShimura.OrdinaryStabilization.crossEulerMultiplier`,
  `UnitaryShimura.OrdinaryStabilization.rankProductEulerMultiplier`,
  `UnitaryShimura.OrdinaryStabilization.klingenDoublingEulerMultiplier`
* `UnitaryShimura.OrdinaryStabilization.dvd_trace_pow_sub_alpha_pow`,
  `UnitaryShimura.OrdinaryStabilization.pow_p_succ_dvd_trace_pow_p_pow_sub_alpha_pow`,
  `UnitaryShimura.OrdinaryStabilization.supersingular_non_unit_decay`

*
  (`\label{sec:us-ki-ord}`):
  * `\label{def:us-ki-ord-satake}`: `OrdinarySatakeRoot`, `canonicalEisensteinSatake`,
    `twistedUnitSatake`, `principalShiftSatake`, `unstabilizedHeckeCoeff`,
    `ordinaryStabilizedCoeff`, `ordinaryEulerMultiplier`.
  * `\label{prop:us-ki-ord-eigen}`: `ordinaryStabilizedCoeff_eq_pow`,
    `ordinaryStabilizedCoeff_succ`, `isUnit_ordinaryStabilizedCoeff`,
    `unstabilizedHeckeCoeff_recurrence`.
  * `\label{thm:us-ki-ord-unit}`: `isUnit_ordinaryEulerMultiplier`,
    `dvd_trace_pow_sub_alpha_pow`, `supersingular_non_unit_decay`.
-/

@[expose] public section

namespace UnitaryShimura.OrdinaryStabilization

open Finset Polynomial

/-! ### 1. Ordinary Satake root pairs and local-ring unit geometry -/

/-- An ordinary Satake root pair $(\alpha, \beta) \in \mathbb{Z}_p \times \mathbb{Z}_p$ at a prime
$p$: the ordinary root $\alpha$ is a unit in $\mathbb{Z}_p^\times$, while the positive-slope root
$\beta$ lies in the maximal ideal $p\mathbb{Z}_p$. -/
structure OrdinarySatakeRoot (p : ℕ) [Fact p.Prime] where
  /-- The unit-slope (ordinary) Satake parameter $\alpha \in \mathbb{Z}_p$. -/
  alpha : ℤ_[p]
  /-- The positive-slope Satake parameter $\beta \in p\mathbb{Z}_p$. -/
  beta : ℤ_[p]
  /-- Ordinarity witness: $\alpha \in \mathbb{Z}_p^\times$. -/
  isUnit_alpha : IsUnit alpha
  /-- Positive-slope divisibility witness: $(p : \mathbb{Z}_p) \mid \beta$. -/
  topological_beta : (p : ℤ_[p]) ∣ beta

/-- Two ordinary Satake root pairs are equal when their `alpha` and `beta` coordinates agree. -/
theorem OrdinarySatakeRoot.ext {p : ℕ} [Fact p.Prime] {S₁ S₂ : OrdinarySatakeRoot p}
    (hα : S₁.alpha = S₂.alpha) (hβ : S₁.beta = S₂.beta) : S₁ = S₂ := by
  cases S₁
  cases S₂
  cases hα
  cases hβ
  rfl

/-- Coordinatewise equality characterization for `OrdinarySatakeRoot`. -/
theorem OrdinarySatakeRoot.ext_iff {p : ℕ} [Fact p.Prime] {S₁ S₂ : OrdinarySatakeRoot p} :
    S₁ = S₂ ↔ S₁.alpha = S₂.alpha ∧ S₁.beta = S₂.beta := by
  constructor
  · intro h
    subst h
    exact ⟨rfl, rfl⟩
  · rintro ⟨hα, hβ⟩
    exact OrdinarySatakeRoot.ext hα hβ

/-- The ordinary Satake root $\alpha$ extracted as an explicit unit in $\mathbb{Z}_p^\times$. -/
noncomputable def alphaUnit {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p) : ℤ_[p]ˣ :=
  S.isUnit_alpha.unit

/-- Coercing `alphaUnit S` back to $\mathbb{Z}_p$ recovers `S.alpha`. -/
@[scoped simp]
theorem coe_alphaUnit {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p) :
    ((alphaUnit S : ℤ_[p]ˣ) : ℤ_[p]) = S.alpha :=
  IsUnit.unit_spec S.isUnit_alpha

/-- Right inverse cancellation `S.alpha * (alphaUnit S)⁻¹ = 1` in $\mathbb{Z}_p$. -/
theorem alpha_mul_alphaUnit_inv {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p) :
    S.alpha * (((alphaUnit S)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
  rw [alphaUnit]
  exact IsUnit.mul_val_inv S.isUnit_alpha

/-- Left inverse cancellation `(alphaUnit S)⁻¹ * S.alpha = 1` in $\mathbb{Z}_p$. -/
theorem alphaUnit_inv_mul_alpha {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p) :
    (((alphaUnit S)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * S.alpha = 1 := by
  rw [alphaUnit]
  exact IsUnit.val_inv_mul S.isUnit_alpha

/-- The ordinary root `S.alpha` of an `OrdinarySatakeRoot` is nonzero in $\mathbb{Z}_p$. -/
theorem alpha_ne_zero {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p) :
    S.alpha ≠ 0 :=
  S.isUnit_alpha.ne_zero

/-- The ordinary root `S.alpha` has $p$-adic norm equal to $1$. -/
theorem norm_alpha {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p) :
    ‖S.alpha‖ = 1 :=
  PadicInt.isUnit_iff.mp S.isUnit_alpha

/-- The positive-slope root `S.beta` belongs to the maximal ideal of the local ring
$\mathbb{Z}_p$. -/
theorem beta_mem_maximalIdeal {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p) :
    S.beta ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
  rw [PadicInt.maximalIdeal_eq_span_p]
  rw [Ideal.mem_span_singleton]
  exact S.topological_beta

/-- The positive-slope root `S.beta` has $p$-adic norm strictly less than $1$. -/
theorem norm_beta_lt_one {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p) :
    ‖S.beta‖ < 1 :=
  (PadicInt.norm_lt_one_iff_dvd S.beta).mpr S.topological_beta

/-- The positive-slope root `S.beta` is never a unit in $\mathbb{Z}_p$. -/
theorem not_isUnit_beta {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p) :
    ¬ IsUnit S.beta :=
  PadicInt.not_isUnit_iff_dvd.mpr S.topological_beta

/-- Automatic regularity at ordinary split primes: `S.alpha ≠ S.beta`, since `S.alpha` is a unit
whereas `S.beta` lies in the maximal ideal $p\mathbb{Z}_p$. -/
theorem alpha_ne_beta {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p) :
    S.alpha ≠ S.beta := by
  intro hEq
  apply not_isUnit_beta S
  rw [← hEq]
  exact S.isUnit_alpha

/-! ### 2. Concrete ground families, unit twists, and Adams base-change powers -/

/-- The canonical weight-$(k + 1)$ Eisenstein Satake root pair $(1, p^k)$ over $\mathbb{Z}_p$ for
$k \ge 1$. -/
noncomputable def canonicalEisensteinSatake (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) :
    OrdinarySatakeRoot p where
  alpha := 1
  beta := (p : ℤ_[p]) ^ k
  isUnit_alpha := isUnit_one
  topological_beta := dvd_pow_self (p : ℤ_[p]) (by omega)

/-- Ordinary root projection of `canonicalEisensteinSatake`. -/
@[scoped simp]
theorem canonicalEisensteinSatake_alpha (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) :
    (canonicalEisensteinSatake p k hk).alpha = 1 :=
  rfl

/-- Positive-slope root projection of `canonicalEisensteinSatake`. -/
@[scoped simp]
theorem canonicalEisensteinSatake_beta (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) :
    (canonicalEisensteinSatake p k hk).beta = (p : ℤ_[p]) ^ k :=
  rfl

/-- The unit-twisted Satake root pair $(u, p u^{-1})$ over $\mathbb{Z}_p$ of determinant $p$,
parametrized by $u \in \mathbb{Z}_p^\times$. -/
noncomputable def twistedUnitSatake (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) :
    OrdinarySatakeRoot p where
  alpha := (u : ℤ_[p])
  beta := (p : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  isUnit_alpha := u.isUnit
  topological_beta := dvd_mul_right (p : ℤ_[p]) ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])

/-- Ordinary root projection of `twistedUnitSatake`. -/
@[scoped simp]
theorem twistedUnitSatake_alpha (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) :
    (twistedUnitSatake p u).alpha = (u : ℤ_[p]) :=
  rfl

/-- Positive-slope root projection of `twistedUnitSatake`. -/
@[scoped simp]
theorem twistedUnitSatake_beta (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) :
    (twistedUnitSatake p u).beta = (p : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) :=
  rfl

/-- Exact Satake determinant of `twistedUnitSatake`: $\alpha \beta = p$ in $\mathbb{Z}_p$. -/
theorem twistedUnitSatake_mul_eq_p (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) :
    (twistedUnitSatake p u).alpha * (twistedUnitSatake p u).beta = (p : ℤ_[p]) := by
  rw [twistedUnitSatake_alpha]
  rw [twistedUnitSatake_beta]
  calc
    (u : ℤ_[p]) * ((p : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) =
        (p : ℤ_[p]) * ((u : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) := by ring
    _ = (p : ℤ_[p]) * 1 := by rw [Units.mul_inv]
    _ = (p : ℤ_[p]) := mul_one _

/-- The principal-unit shifted Satake root pair $(1 + p, p)$ over $\mathbb{Z}_p$, whose ordinary
root $1 + p$ lies in the principal unit group $1 + p\mathbb{Z}_p \subset \mathbb{Z}_p^\times$. -/
noncomputable def principalShiftSatake (p : ℕ) [Fact p.Prime] :
    OrdinarySatakeRoot p where
  alpha := 1 + (p : ℤ_[p])
  beta := (p : ℤ_[p])
  isUnit_alpha := PadicInt.isUnit_one_add_of_dvd dvd_rfl
  topological_beta := dvd_rfl

/-- Ordinary root projection of `principalShiftSatake`. -/
@[scoped simp]
theorem principalShiftSatake_alpha (p : ℕ) [Fact p.Prime] :
    (principalShiftSatake p).alpha = 1 + (p : ℤ_[p]) :=
  rfl

/-- Positive-slope root projection of `principalShiftSatake`. -/
@[scoped simp]
theorem principalShiftSatake_beta (p : ℕ) [Fact p.Prime] :
    (principalShiftSatake p).beta = (p : ℤ_[p]) :=
  rfl

/-- Adams / cyclic base-change power $(\alpha^n, \beta^n)$ of an ordinary Satake root pair for
$n \ge 1$. -/
noncomputable def powOrdinarySatake {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p)
    (n : ℕ) (hn : 1 ≤ n) :
    OrdinarySatakeRoot p where
  alpha := S.alpha ^ n
  beta := S.beta ^ n
  isUnit_alpha := S.isUnit_alpha.pow n
  topological_beta := dvd_trans S.topological_beta (dvd_pow_self S.beta (by omega))

/-- Ordinary root projection of `powOrdinarySatake`. -/
@[scoped simp]
theorem powOrdinarySatake_alpha {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p)
    (n : ℕ) (hn : 1 ≤ n) :
    (powOrdinarySatake S n hn).alpha = S.alpha ^ n :=
  rfl

/-- Positive-slope root projection of `powOrdinarySatake`. -/
@[scoped simp]
theorem powOrdinarySatake_beta {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p)
    (n : ℕ) (hn : 1 ≤ n) :
    (powOrdinarySatake S n hn).beta = S.beta ^ n :=
  rfl

/-- Base-change power at $n = 1$ acts as the identity on `OrdinarySatakeRoot`. -/
theorem powOrdinarySatake_one {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p) :
    powOrdinarySatake S 1 le_rfl = S := by
  apply OrdinarySatakeRoot.ext
  · simp [powOrdinarySatake]
  · simp [powOrdinarySatake]

/-- Iterated base-change power law: raising an ordinary Satake pair to $m$ and then $n$ agrees with
raising to $m n$. -/
theorem powOrdinarySatake_mul {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    powOrdinarySatake (powOrdinarySatake S m hm) n hn =
      powOrdinarySatake S (m * n) (Nat.mul_pos hm hn) := by
  apply OrdinarySatakeRoot.ext
  · simp only [powOrdinarySatake_alpha]
    rw [← pow_mul]
  · simp only [powOrdinarySatake_beta]
    rw [← pow_mul]

/-- Character-twist action of $u \in \mathbb{Z}_p^\times$ scaling both Satake parameters
$(\alpha, \beta) \mapsto (u\alpha, u\beta)$. -/
noncomputable def twistByUnitSatake {p : ℕ} [Fact p.Prime] (u : ℤ_[p]ˣ) (S : OrdinarySatakeRoot p) :
    OrdinarySatakeRoot p where
  alpha := (u : ℤ_[p]) * S.alpha
  beta := (u : ℤ_[p]) * S.beta
  isUnit_alpha := u.isUnit.mul S.isUnit_alpha
  topological_beta := dvd_mul_of_dvd_right S.topological_beta (u : ℤ_[p])

/-- Ordinary root projection of `twistByUnitSatake`. -/
@[scoped simp]
theorem twistByUnitSatake_alpha {p : ℕ} [Fact p.Prime] (u : ℤ_[p]ˣ) (S : OrdinarySatakeRoot p) :
    (twistByUnitSatake u S).alpha = (u : ℤ_[p]) * S.alpha :=
  rfl

/-- Positive-slope root projection of `twistByUnitSatake`. -/
@[scoped simp]
theorem twistByUnitSatake_beta {p : ℕ} [Fact p.Prime] (u : ℤ_[p]ˣ) (S : OrdinarySatakeRoot p) :
    (twistByUnitSatake u S).beta = (u : ℤ_[p]) * S.beta :=
  rfl

/-! ### 3. Unstabilized Hecke--Siegel sequences, symmetry, and three-term recurrence -/

/-- The unstabilized degree-$m$ Hecke--Siegel coefficient
$a_m(\alpha, \beta) := \sum_{j = 0}^m \alpha^{m - j} \beta^j \in \mathbb{Z}_p$. -/
noncomputable def unstabilizedHeckeCoeff {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) (m : ℕ) : ℤ_[p] :=
  ∑ j ∈ range (m + 1), α ^ (m - j) * β ^ j

/-- At $m = 0$, the unstabilized Hecke--Siegel coefficient is $a_0(\alpha, \beta) = 1$. -/
@[scoped simp]
theorem unstabilizedHeckeCoeff_zero {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) :
    unstabilizedHeckeCoeff α β 0 = 1 := by
  simp [unstabilizedHeckeCoeff]

/-- At $m = 1$, $a_1(\alpha, \beta) = \alpha + \beta$ is the Satake trace. -/
theorem unstabilizedHeckeCoeff_one {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) :
    unstabilizedHeckeCoeff α β 1 = α + β := by
  rw [unstabilizedHeckeCoeff]
  rw [sum_range_succ]
  rw [sum_range_one]
  simp

/-- At $m = 2$, $a_2(\alpha, \beta) = \alpha^2 + \alpha\beta + \beta^2$. -/
theorem unstabilizedHeckeCoeff_two {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) :
    unstabilizedHeckeCoeff α β 2 = α ^ 2 + α * β + β ^ 2 := by
  rw [unstabilizedHeckeCoeff]
  rw [sum_range_succ]
  rw [sum_range_succ]
  rw [sum_range_one]
  simp only [Nat.sub_zero, pow_zero, mul_one, Nat.reduceSub, pow_one, Nat.sub_self, one_mul]

/-- Symmetry of the unstabilized Hecke--Siegel sequence:
$a_m(\alpha, \beta) = a_m(\beta, \alpha)$ for all $m \in \mathbb{N}$. -/
theorem unstabilizedHeckeCoeff_comm {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) (m : ℕ) :
    unstabilizedHeckeCoeff α β m = unstabilizedHeckeCoeff β α m := by
  rw [unstabilizedHeckeCoeff]
  rw [unstabilizedHeckeCoeff]
  rw [← sum_range_reflect (fun j ↦ α ^ (m - j) * β ^ j) (m + 1)]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hsub1 : m + 1 - 1 - j = m - j := by omega
  have hsub2 : m - (m - j) = j := by omega
  rw [hsub1]
  rw [hsub2]
  exact mul_comm _ _

/-- Right Horner recursion for `unstabilizedHeckeCoeff`:
$a_{m + 1}(\alpha, \beta) = \alpha^{m + 1} + \beta\,a_m(\alpha, \beta)$. -/
theorem unstabilizedHeckeCoeff_succ_right {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) (m : ℕ) :
    unstabilizedHeckeCoeff α β (m + 1) = α ^ (m + 1) + β * unstabilizedHeckeCoeff α β m := by
  rw [unstabilizedHeckeCoeff]
  rw [sum_range_succ']
  rw [Nat.sub_zero]
  rw [pow_zero]
  rw [mul_one]
  rw [add_comm]
  congr 1
  rw [unstabilizedHeckeCoeff]
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Nat.succ_sub_succ_eq_sub]
  rw [pow_succ']
  ring

/-- Left Horner recursion for `unstabilizedHeckeCoeff`:
$a_{m + 1}(\alpha, \beta) = \alpha\,a_m(\alpha, \beta) + \beta^{m + 1}$. -/
theorem unstabilizedHeckeCoeff_succ_left {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) (m : ℕ) :
    unstabilizedHeckeCoeff α β (m + 1) = α * unstabilizedHeckeCoeff α β m + β ^ (m + 1) := by
  rw [unstabilizedHeckeCoeff_comm α β (m + 1)]
  rw [unstabilizedHeckeCoeff_succ_right β α m]
  rw [unstabilizedHeckeCoeff_comm β α m]
  ring

/-- Complete homogeneous Binet identity:
$(\alpha - \beta)\,a_m(\alpha, \beta) = \alpha^{m + 1} - \beta^{m + 1}$. -/
theorem sub_mul_unstabilizedHeckeCoeff {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) (m : ℕ) :
    (α - β) * unstabilizedHeckeCoeff α β m = α ^ (m + 1) - β ^ (m + 1) := by
  have hR := unstabilizedHeckeCoeff_succ_right α β m
  have hL := unstabilizedHeckeCoeff_succ_left α β m
  linear_combination hR - hL

/-- Degree-$m$ homogeneity under scalar multiplication:
$a_m(c\alpha, c\beta) = c^m\,a_m(\alpha, \beta)$ for all $c, \alpha, \beta \in \mathbb{Z}_p$. -/
theorem unstabilizedHeckeCoeff_scale {p : ℕ} [Fact p.Prime] (c α β : ℤ_[p]) (m : ℕ) :
    unstabilizedHeckeCoeff (c * α) (c * β) m = c ^ m * unstabilizedHeckeCoeff α β m := by
  rw [unstabilizedHeckeCoeff]
  rw [unstabilizedHeckeCoeff]
  rw [mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [mul_pow]
  rw [mul_pow]
  calc
    c ^ (m - j) * α ^ (m - j) * (c ^ j * β ^ j) =
        (c ^ (m - j) * c ^ j) * (α ^ (m - j) * β ^ j) := by ring
    _ = c ^ (m - j + j) * (α ^ (m - j) * β ^ j) := by rw [← pow_add]
    _ = c ^ m * (α ^ (m - j) * β ^ j) := by rw [Nat.sub_add_cancel hj_le]

/-- Three-term Hecke recurrence for the unstabilized sequence:
$a_{m + 2}(\alpha, \beta) = (\alpha + \beta)\,a_{m + 1}(\alpha, \beta) -
\alpha\beta\,a_m(\alpha, \beta)$. -/
theorem unstabilizedHeckeCoeff_recurrence {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) (m : ℕ) :
    unstabilizedHeckeCoeff α β (m + 2) =
      (α + β) * unstabilizedHeckeCoeff α β (m + 1) - α * β * unstabilizedHeckeCoeff α β m := by
  have h1 := unstabilizedHeckeCoeff_succ_right α β (m + 1)
  have h0 := unstabilizedHeckeCoeff_succ_right α β m
  have hpow : α ^ (m + 2) = α * α ^ (m + 1) := by
    rw [pow_succ']
  linear_combination h1 + hpow - α * h0

/-! ### 4. Ordinary $U_p$-stabilization and dual companion slope projection -/

/-- The ordinary $p$-stabilized Hecke--Siegel sequence
$a_m^{\mathrm{ord}}(\alpha, \beta) := a_{m + 1}(\alpha, \beta) - \beta\,a_m(\alpha, \beta)$. -/
noncomputable def ordinaryStabilizedCoeff {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) (m : ℕ) : ℤ_[p] :=
  unstabilizedHeckeCoeff α β (m + 1) - β * unstabilizedHeckeCoeff α β m

/-- Exact $U_p$-eigenvalue power law: for every $\alpha, \beta \in \mathbb{Z}_p$ and $m \in
\mathbb{N}$, $a_m^{\mathrm{ord}}(\alpha, \beta) = \alpha^{m + 1}$. -/
theorem ordinaryStabilizedCoeff_eq_pow {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) (m : ℕ) :
    ordinaryStabilizedCoeff α β m = α ^ (m + 1) := by
  rw [ordinaryStabilizedCoeff]
  rw [unstabilizedHeckeCoeff_succ_right]
  ring

/-- At $m = 0$, $a_0^{\mathrm{ord}}(\alpha, \beta) = \alpha$. -/
@[scoped simp]
theorem ordinaryStabilizedCoeff_zero {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) :
    ordinaryStabilizedCoeff α β 0 = α := by
  rw [ordinaryStabilizedCoeff_eq_pow]
  exact pow_one α

/-- Multiplicative $U_p$-eigenvalue step:
$a_{m + 1}^{\mathrm{ord}}(\alpha, \beta) = \alpha\,a_m^{\mathrm{ord}}(\alpha, \beta)$. -/
theorem ordinaryStabilizedCoeff_succ {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) (m : ℕ) :
    ordinaryStabilizedCoeff α β (m + 1) = α * ordinaryStabilizedCoeff α β m := by
  rw [ordinaryStabilizedCoeff_eq_pow]
  rw [ordinaryStabilizedCoeff_eq_pow]
  exact pow_succ' α (m + 1)

/-- For every ordinary Satake root pair $S = (\alpha, \beta)$ and every $m \in \mathbb{N}$, the
ordinary stabilized coefficient $a_m^{\mathrm{ord}}(\alpha, \beta)$ is a unit in
$\mathbb{Z}_p^\times$. -/
theorem isUnit_ordinaryStabilizedCoeff {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p)
    (m : ℕ) :
    IsUnit (ordinaryStabilizedCoeff S.alpha S.beta m) := by
  rw [ordinaryStabilizedCoeff_eq_pow]
  exact S.isUnit_alpha.pow (m + 1)

/-- Constant unit $p$-adic norm of ordinary stabilized coefficients:
$\|a_m^{\mathrm{ord}}(S.\alpha, S.\beta)\| = 1$ for all $m \in \mathbb{N}$. -/
theorem norm_ordinaryStabilizedCoeff {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p)
    (m : ℕ) :
    ‖ordinaryStabilizedCoeff S.alpha S.beta m‖ = 1 :=
  PadicInt.isUnit_iff.mp (isUnit_ordinaryStabilizedCoeff S m)

/-- The dual companion (positive-slope) $p$-stabilization
$a_m^{\mathrm{comp}}(\alpha, \beta) := a_{m + 1}(\alpha, \beta) - \alpha\,a_m(\alpha, \beta)$,
projecting onto the non-ordinary eigenvalue $\beta$. -/
noncomputable def companionStabilizedCoeff {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) (m : ℕ) : ℤ_[p] :=
  unstabilizedHeckeCoeff α β (m + 1) - α * unstabilizedHeckeCoeff α β m

/-- Exact eigenvalue formula for the companion $p$-stabilization:
$a_m^{\mathrm{comp}}(\alpha, \beta) = \beta^{m + 1}$. -/
theorem companionStabilizedCoeff_eq_pow {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) (m : ℕ) :
    companionStabilizedCoeff α β m = β ^ (m + 1) := by
  rw [companionStabilizedCoeff]
  rw [unstabilizedHeckeCoeff_succ_left]
  ring

/-- At $m = 0$, $a_0^{\mathrm{comp}}(\alpha, \beta) = \beta$. -/
@[scoped simp]
theorem companionStabilizedCoeff_zero {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) :
    companionStabilizedCoeff α β 0 = β := by
  rw [companionStabilizedCoeff_eq_pow]
  exact pow_one β

/-- Multiplicative step for the companion stabilization:
$a_{m + 1}^{\mathrm{comp}}(\alpha, \beta) = \beta\,a_m^{\mathrm{comp}}(\alpha, \beta)$. -/
theorem companionStabilizedCoeff_succ {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) (m : ℕ) :
    companionStabilizedCoeff α β (m + 1) = β * companionStabilizedCoeff α β m := by
  rw [companionStabilizedCoeff_eq_pow]
  rw [companionStabilizedCoeff_eq_pow]
  exact pow_succ' β (m + 1)

/-- Spectral decomposition of the unstabilized Hecke--Siegel sequence into its ordinary and
companion projections:
$a_m^{\mathrm{ord}}(\alpha, \beta) - a_m^{\mathrm{comp}}(\alpha, \beta) =
(\alpha - \beta)\,a_m(\alpha, \beta)$. -/
theorem ordinaryStabilizedCoeff_sub_companionStabilizedCoeff {p : ℕ} [Fact p.Prime]
    (α β : ℤ_[p]) (m : ℕ) :
    ordinaryStabilizedCoeff α β m - companionStabilizedCoeff α β m =
      (α - β) * unstabilizedHeckeCoeff α β m := by
  rw [ordinaryStabilizedCoeff]
  rw [companionStabilizedCoeff]
  ring

/-- Positive-slope divisibility of the companion projection: for an ordinary Satake root pair $S$,
$(p : \mathbb{Z}_p)^{m + 1}$ divides $a_m^{\mathrm{comp}}(S.\alpha, S.\beta)$. -/
theorem pow_p_dvd_companionStabilizedCoeff {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p)
    (m : ℕ) :
    (p : ℤ_[p]) ^ (m + 1) ∣ companionStabilizedCoeff S.alpha S.beta m := by
  rw [companionStabilizedCoeff_eq_pow]
  exact pow_dvd_pow_of_dvd S.topological_beta (m + 1)

/-- The companion stabilization $a_m^{\mathrm{comp}}(S.\alpha, S.\beta)$ is never a $p$-adic unit
for any $m \in \mathbb{N}$. -/
theorem not_isUnit_companionStabilizedCoeff {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p)
    (m : ℕ) :
    ¬ IsUnit (companionStabilizedCoeff S.alpha S.beta m) := by
  rw [PadicInt.not_isUnit_iff_dvd]
  have hdvd_pow := pow_p_dvd_companionStabilizedCoeff S m
  exact dvd_trans (dvd_pow_self (p : ℤ_[p]) (Nat.succ_ne_zero m)) hdvd_pow

/-- Topological vanishing of the companion projection under Hida iteration:
$\lim_{m \to \infty} a_m^{\mathrm{comp}}(S.\alpha, S.\beta) = 0$ in $\mathbb{Z}_p$. -/
theorem tendsto_companionStabilizedCoeff_zero {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p) :
    Filter.Tendsto (fun m : ℕ ↦ companionStabilizedCoeff S.alpha S.beta m)
      Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun m : ℕ ↦ S.beta ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_beta_lt_one S)
  have hshift : Filter.Tendsto (fun m : ℕ ↦ S.beta ^ (m + 1)) Filter.atTop (nhds 0) :=
    hpow.comp (Filter.tendsto_add_atTop_nat 1)
  refine hshift.congr fun m ↦ ?_
  exact (companionStabilizedCoeff_eq_pow S.alpha S.beta m).symm

/-! ### 5. Quadratic Hecke polynomials and generating-function telescoping -/

/-- The monic quadratic Hecke polynomial
$H_{\alpha, \beta}(X) := X^2 - (\alpha + \beta) X + \alpha\beta \in \mathbb{Z}_p[X]$. -/
noncomputable def heckeQuadraticPoly {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) : Polynomial ℤ_[p] :=
  X ^ 2 - C (α + β) * X + C (α * β)

/-- Exact Satake linear factorization of the quadratic Hecke polynomial:
$(X - \alpha)(X - \beta) = X^2 - (\alpha + \beta) X + \alpha\beta$ in $\mathbb{Z}_p[X]$. -/
theorem heckeQuadraticPoly_factorization {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) :
    (X - C α) * (X - C β) = heckeQuadraticPoly α β := by
  rw [heckeQuadraticPoly]
  rw [map_add]
  rw [map_mul]
  ring

/-- Both Satake parameters $\alpha$ and $\beta$ are roots of `heckeQuadraticPoly α β`. -/
theorem isRoot_heckeQuadraticPoly {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) :
    (heckeQuadraticPoly α β).IsRoot α ∧ (heckeQuadraticPoly α β).IsRoot β := by
  rw [← heckeQuadraticPoly_factorization]
  constructor
  · simp [Polynomial.IsRoot]
  · simp [Polynomial.IsRoot]

/-- The reciprocal Euler Hecke polynomial
$Q_{\alpha, \beta}(X) := (1 - \alpha X)(1 - \beta X) \in \mathbb{Z}_p[X]$, denominator of the local
degree-$2$ Euler factor. -/
noncomputable def reciprocalHeckePoly {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) : Polynomial ℤ_[p] :=
  (1 - C α * X) * (1 - C β * X)

/-- Expanded trace-determinant form of the reciprocal Hecke polynomial:
$(1 - \alpha X)(1 - \beta X) = 1 - (\alpha + \beta) X + \alpha\beta X^2$. -/
theorem reciprocalHeckePoly_eq {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) :
    reciprocalHeckePoly α β = 1 - C (α + β) * X + C (α * β) * X ^ 2 := by
  rw [reciprocalHeckePoly]
  rw [map_add]
  rw [map_mul]
  ring

/-- The degree-$N$ truncated Hecke--Siegel generating polynomial
$G_N(\alpha, \beta, X) := \sum_{m = 0}^N a_m(\alpha, \beta)\,X^m \in \mathbb{Z}_p[X]$. -/
noncomputable def truncatedHeckeGenPoly {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) (N : ℕ) :
    Polynomial ℤ_[p] :=
  ∑ m ∈ range (N + 1), C (unstabilizedHeckeCoeff α β m) * X ^ m

/-- At $N = 0$, the truncated Hecke generating polynomial is $1$. -/
@[scoped simp]
theorem truncatedHeckeGenPoly_zero {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) :
    truncatedHeckeGenPoly α β 0 = 1 := by
  simp [truncatedHeckeGenPoly]

/-- Single-step step expansion of `truncatedHeckeGenPoly`. -/
theorem truncatedHeckeGenPoly_succ {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) (N : ℕ) :
    truncatedHeckeGenPoly α β (N + 1) =
      truncatedHeckeGenPoly α β N + C (unstabilizedHeckeCoeff α β (N + 1)) * X ^ (N + 1) := by
  rw [truncatedHeckeGenPoly]
  rw [sum_range_succ]
  rw [truncatedHeckeGenPoly]

/-- Ordinary stabilization generating-function identity: multiplying the truncated Hecke generating
polynomial by $(1 - \beta X)$ cancels the positive-slope factor and leaves the geometric ordinary
sum $\sum_{m=0}^N \alpha^m X^m$ minus the single boundary term $\beta a_N X^{N + 1}$. -/
theorem one_sub_beta_mul_truncatedHeckeGenPoly {p : ℕ} [Fact p.Prime] (α β : ℤ_[p]) (N : ℕ) :
    (1 - C β * X) * truncatedHeckeGenPoly α β N =
      (∑ m ∈ range (N + 1), C (α ^ m) * X ^ m) -
        C (β * unstabilizedHeckeCoeff α β N) * X ^ (N + 1) := by
  induction N with
  | zero =>
    simp [truncatedHeckeGenPoly_zero]
  | succ N ih =>
    have hrhs_sum : ∑ m ∈ range (N + 2), C (α ^ m) * (X : Polynomial ℤ_[p]) ^ m =
        (∑ m ∈ range (N + 1), C (α ^ m) * X ^ m) + C (α ^ (N + 1)) * X ^ (N + 1) :=
      sum_range_succ (fun m ↦ C (α ^ m) * (X : Polynomial ℤ_[p]) ^ m) (N + 1)
    have hβ_mul : C (β * unstabilizedHeckeCoeff α β (N + 1)) =
        C β * C (unstabilizedHeckeCoeff α β (N + 1)) :=
      map_mul C β (unstabilizedHeckeCoeff α β (N + 1))
    have hβ_prev : C (β * unstabilizedHeckeCoeff α β N) =
        C β * C (unstabilizedHeckeCoeff α β N) :=
      map_mul C β (unstabilizedHeckeCoeff α β N)
    have hrec : C (unstabilizedHeckeCoeff α β (N + 1)) =
        C (α ^ (N + 1)) + C β * C (unstabilizedHeckeCoeff α β N) := by
      rw [unstabilizedHeckeCoeff_succ_right]
      rw [map_add]
      rw [map_mul]
    have hpow : (X : Polynomial ℤ_[p]) ^ (N + 2) = X * X ^ (N + 1) :=
      pow_succ' X (N + 1)
    rw [truncatedHeckeGenPoly_succ]
    rw [mul_add]
    rw [ih]
    rw [hrhs_sum]
    rw [hβ_mul]
    rw [hβ_prev]
    rw [hrec]
    rw [hpow]
    ring

/-- Full quadratic Hecke generating-function telescoping:
$(1 - \alpha X)(1 - \beta X) \sum_{m=0}^N a_m(\alpha, \beta) X^m =
1 - a_{N + 1}(\alpha, \beta) X^{N + 1} + \alpha\beta\,a_N(\alpha, \beta) X^{N + 2}$. -/
theorem reciprocalHeckePoly_mul_truncatedHeckeGenPoly {p : ℕ} [Fact p.Prime]
    (α β : ℤ_[p]) (N : ℕ) :
    reciprocalHeckePoly α β * truncatedHeckeGenPoly α β N =
      1 - C (unstabilizedHeckeCoeff α β (N + 1)) * X ^ (N + 1) +
        C (α * β * unstabilizedHeckeCoeff α β N) * X ^ (N + 2) := by
  have hgeom : ∀ M : ℕ,
      (1 - C α * X) * (∑ m ∈ range (M + 1), C (α ^ m) * X ^ m) =
        1 - C (α ^ (M + 1)) * X ^ (M + 1) := by
    intro M
    induction M with
    | zero =>
      rw [sum_range_one]
      simp
    | succ M ihM =>
      rw [sum_range_succ]
      rw [mul_add]
      rw [ihM]
      have hαpow : C (α ^ (M + 2)) = C α * C (α ^ (M + 1)) := by
        rw [pow_succ']
        rw [map_mul]
      have hXpow : (X : Polynomial ℤ_[p]) ^ (M + 2) = X * X ^ (M + 1) := by
        rw [pow_succ']
      rw [hαpow]
      rw [hXpow]
      ring
  rw [reciprocalHeckePoly]
  rw [mul_assoc]
  rw [one_sub_beta_mul_truncatedHeckeGenPoly]
  rw [mul_sub]
  rw [hgeom N]
  have hsucc : C (unstabilizedHeckeCoeff α β (N + 1)) =
      C (α ^ (N + 1)) + C (β * unstabilizedHeckeCoeff α β N) := by
    rw [unstabilizedHeckeCoeff_succ_right]
    rw [map_add]
  rw [hsucc]
  have hCmul : C (α * β * unstabilizedHeckeCoeff α β N) =
      C α * C (β * unstabilizedHeckeCoeff α β N) := by
    rw [← map_mul]
    rw [mul_assoc]
  rw [hCmul]
  have hX : (X : Polynomial ℤ_[p]) ^ (N + 2) = X * X ^ (N + 1) := by
    rw [pow_succ']
  rw [hX]
  ring

/-! ### 6. Unit invertibility of ordinary, cross, and rank-$r$ Klingen Euler multipliers -/

/-- The Satake slope ratio $z(S) := \beta \alpha^{-1} \in p\mathbb{Z}_p$ of an ordinary Satake root
pair $S = (\alpha, \beta)$. -/
noncomputable def satakeRatio {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p) : ℤ_[p] :=
  S.beta * ((S.isUnit_alpha.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])

/-- The Satake slope ratio $\beta \alpha^{-1}$ is divisible by $p$ in $\mathbb{Z}_p$. -/
theorem dvd_satakeRatio {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p) :
    (p : ℤ_[p]) ∣ satakeRatio S := by
  rw [satakeRatio]
  exact dvd_mul_of_dvd_left S.topological_beta _

/-- The Satake slope ratio $\beta \alpha^{-1}$ belongs to the maximal ideal of the local ring
$\mathbb{Z}_p$. -/
theorem satakeRatio_mem_maximalIdeal {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p) :
    satakeRatio S ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
  rw [PadicInt.maximalIdeal_eq_span_p]
  rw [Ideal.mem_span_singleton]
  exact dvd_satakeRatio S

/-- The Satake slope ratio $\beta \alpha^{-1}$ has $p$-adic norm strictly less than $1$. -/
theorem norm_satakeRatio_lt_one {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p) :
    ‖satakeRatio S‖ < 1 :=
  (PadicInt.norm_lt_one_iff_dvd (satakeRatio S)).mpr (dvd_satakeRatio S)

/-- The ordinary $p$-stabilization Euler multiplier
$\mathcal{E}_p^{\mathrm{ord}}(\alpha, \beta) := 1 - \beta \alpha^{-1} \in \mathbb{Z}_p$. -/
noncomputable def ordinaryEulerMultiplier {p : ℕ} [Fact p.Prime]
    (S : OrdinarySatakeRoot p) : ℤ_[p] :=
  1 - S.beta * ((S.isUnit_alpha.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])

/-- Relation between `ordinaryEulerMultiplier` and `satakeRatio`:
$\mathcal{E}_p^{\mathrm{ord}}(S) = 1 - z(S)$. -/
theorem ordinaryEulerMultiplier_eq_one_sub_satakeRatio {p : ℕ} [Fact p.Prime]
    (S : OrdinarySatakeRoot p) :
    ordinaryEulerMultiplier S = 1 - satakeRatio S :=
  rfl

/-- Multiplying the ordinary Euler multiplier $\mathcal{E}_p^{\mathrm{ord}}(S)$ by `S.alpha` gives
the Satake root difference `S.alpha - S.beta`. -/
theorem alpha_mul_ordinaryEulerMultiplier {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p) :
    S.alpha * ordinaryEulerMultiplier S = S.alpha - S.beta := by
  rw [ordinaryEulerMultiplier]
  rw [mul_sub]
  rw [mul_one]
  congr 1
  calc
    S.alpha * (S.beta * ((S.isUnit_alpha.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) =
        S.beta * (S.alpha * ((S.isUnit_alpha.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) := by ring
    _ = S.beta * 1 := by rw [IsUnit.mul_val_inv S.isUnit_alpha]
    _ = S.beta := mul_one _

/-- **Unit invertibility of the ordinary Euler multiplier**: for every ordinary Satake root pair
$S = (\alpha, \beta)$ over $\mathbb{Z}_p$, $\mathcal{E}_p^{\mathrm{ord}}(S) = 1 - \beta\alpha^{-1}$
is a unit in $\mathbb{Z}_p^\times$ (no $p$-stabilization zero occurs).

Proved directly from the maximal-ideal structure of `IsLocalRing ℤ_[p]`: if $1 - z$ were not a unit,
both $z = \beta\alpha^{-1}$ and $1 - z$ would belong to `IsLocalRing.maximalIdeal ℤ_[p]`, forcing
$1 = z + (1 - z)$ into the proper maximal ideal. -/
theorem isUnit_ordinaryEulerMultiplier {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p) :
    IsUnit (ordinaryEulerMultiplier S) := by
  rw [ordinaryEulerMultiplier_eq_one_sub_satakeRatio]
  by_contra hnotUnit
  have hz_mem : satakeRatio S ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
    satakeRatio_mem_maximalIdeal S
  have hsub_mem : 1 - satakeRatio S ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hone_mem : (1 : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    have hsum := Ideal.add_mem (IsLocalRing.maximalIdeal ℤ_[p]) hz_mem hsub_mem
    rwa [add_sub_cancel] at hsum
  exact (IsLocalRing.notMem_maximalIdeal.mpr isUnit_one) hone_mem

/-- The Satake root difference $S.\alpha - S.\beta$ of an ordinary Satake root pair is a unit in
$\mathbb{Z}_p^\times$. -/
theorem isUnit_alpha_sub_beta {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p) :
    IsUnit (S.alpha - S.beta) := by
  rw [← alpha_mul_ordinaryEulerMultiplier S]
  exact S.isUnit_alpha.mul (isUnit_ordinaryEulerMultiplier S)

/-- Explicit evaluation of `ordinaryEulerMultiplier` on `canonicalEisensteinSatake`:
$\mathcal{E}_p^{\mathrm{ord}}(1, p^k) = 1 - p^k$. -/
theorem ordinaryEulerMultiplier_canonicalEisensteinSatake (p : ℕ) [Fact p.Prime]
    (k : ℕ) (hk : 1 ≤ k) :
    ordinaryEulerMultiplier (canonicalEisensteinSatake p k hk) = 1 - (p : ℤ_[p]) ^ k := by
  rw [ordinaryEulerMultiplier]
  have hinv :
      (((canonicalEisensteinSatake p k hk).isUnit_alpha.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    simp [canonicalEisensteinSatake_alpha]
  rw [canonicalEisensteinSatake_beta]
  rw [hinv]
  rw [mul_one]

/-- Explicit evaluation of `ordinaryEulerMultiplier` on `twistedUnitSatake`:
$\mathcal{E}_p^{\mathrm{ord}}(u, p u^{-1}) = 1 - p u^{-2}$. -/
theorem ordinaryEulerMultiplier_twistedUnitSatake (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) :
    ordinaryEulerMultiplier (twistedUnitSatake p u) =
      1 - (p : ℤ_[p]) * (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ 2) := by
  rw [ordinaryEulerMultiplier]
  have hunit_eq : (twistedUnitSatake p u).isUnit_alpha.unit = u := by
    apply Units.ext
    exact IsUnit.unit_spec (twistedUnitSatake p u).isUnit_alpha
  rw [twistedUnitSatake_beta]
  rw [hunit_eq]
  ring

/-- Exact reciprocal identity for `principalShiftSatake`:
$(1 + p)\,\mathcal{E}_p^{\mathrm{ord}}(1 + p, p) = 1$ in $\mathbb{Z}_p$. -/
theorem mul_ordinaryEulerMultiplier_principalShiftSatake (p : ℕ) [Fact p.Prime] :
    (1 + (p : ℤ_[p])) * ordinaryEulerMultiplier (principalShiftSatake p) = 1 := by
  have h := alpha_mul_ordinaryEulerMultiplier (principalShiftSatake p)
  rw [principalShiftSatake_alpha] at h
  rw [principalShiftSatake_beta] at h
  rw [add_sub_cancel_right] at h
  exact h

/-- Twist invariance of the ordinary Euler multiplier: scaling both Satake parameters by a unit
$u \in \mathbb{Z}_p^\times$ leaves $\mathcal{E}_p^{\mathrm{ord}}$ unchanged. -/
theorem ordinaryEulerMultiplier_twistByUnitSatake {p : ℕ} [Fact p.Prime]
    (u : ℤ_[p]ˣ) (S : OrdinarySatakeRoot p) :
    ordinaryEulerMultiplier (twistByUnitSatake u S) = ordinaryEulerMultiplier S := by
  have hmul : (twistByUnitSatake u S).alpha *
      ordinaryEulerMultiplier (twistByUnitSatake u S) =
      (twistByUnitSatake u S).alpha * ordinaryEulerMultiplier S := by
    rw [alpha_mul_ordinaryEulerMultiplier]
    rw [twistByUnitSatake_alpha]
    rw [twistByUnitSatake_beta]
    calc
      (u : ℤ_[p]) * S.alpha - (u : ℤ_[p]) * S.beta =
          (u : ℤ_[p]) * (S.alpha - S.beta) := by ring
      _ = (u : ℤ_[p]) * (S.alpha * ordinaryEulerMultiplier S) := by
          rw [alpha_mul_ordinaryEulerMultiplier]
      _ = ((u : ℤ_[p]) * S.alpha) * ordinaryEulerMultiplier S := by ring
  exact (twistByUnitSatake u S).isUnit_alpha.mul_left_cancel hmul

/-- Finite-step Hida ordinary projector identity: normalizing $a_m(S.\alpha, S.\beta)$ by
$\alpha^{-m}$ and multiplying by $\mathcal{E}_p^{\mathrm{ord}}(S)$ yields
$1 - (\beta\alpha^{-1})^{m + 1}$. -/
theorem ordinaryEulerMultiplier_mul_normalizedHecke {p : ℕ} [Fact p.Prime]
    (S : OrdinarySatakeRoot p) (m : ℕ) :
    ordinaryEulerMultiplier S *
        (unstabilizedHeckeCoeff S.alpha S.beta m *
          ((((alphaUnit S) ^ m)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) =
      1 - satakeRatio S ^ (m + 1) := by
  have hα_cancel : S.alpha ^ (m + 1) *
      (ordinaryEulerMultiplier S *
        (unstabilizedHeckeCoeff S.alpha S.beta m *
          ((((alphaUnit S) ^ m)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))) =
      S.alpha ^ (m + 1) * (1 - satakeRatio S ^ (m + 1)) := by
    have hpow_inv : S.alpha ^ m * ((((alphaUnit S) ^ m)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
      have hcoe : (((alphaUnit S) ^ m : ℤ_[p]ˣ) : ℤ_[p]) = S.alpha ^ m := by
        rw [Units.val_pow_eq_pow_val]
        rw [coe_alphaUnit]
      rw [← hcoe]
      exact Units.mul_inv ((alphaUnit S) ^ m)
    have hratio_pow : S.alpha ^ (m + 1) * satakeRatio S ^ (m + 1) = S.beta ^ (m + 1) := by
      rw [← mul_pow]
      congr 1
      rw [satakeRatio]
      calc
        S.alpha * (S.beta * ((S.isUnit_alpha.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) =
            S.beta * (S.alpha * ((S.isUnit_alpha.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) := by ring
        _ = S.beta * 1 := by rw [IsUnit.mul_val_inv S.isUnit_alpha]
        _ = S.beta := mul_one _
    calc
      S.alpha ^ (m + 1) *
          (ordinaryEulerMultiplier S *
            (unstabilizedHeckeCoeff S.alpha S.beta m *
              ((((alphaUnit S) ^ m)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))) =
          (S.alpha * ordinaryEulerMultiplier S) * unstabilizedHeckeCoeff S.alpha S.beta m *
            (S.alpha ^ m * ((((alphaUnit S) ^ m)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) := by
          rw [pow_succ']
          ring
      _ = (S.alpha - S.beta) * unstabilizedHeckeCoeff S.alpha S.beta m * 1 := by
          rw [alpha_mul_ordinaryEulerMultiplier]
          rw [hpow_inv]
      _ = S.alpha ^ (m + 1) - S.beta ^ (m + 1) := by
          rw [mul_one]
          exact sub_mul_unstabilizedHeckeCoeff S.alpha S.beta m
      _ = S.alpha ^ (m + 1) * (1 - satakeRatio S ^ (m + 1)) := by
          rw [mul_sub]
          rw [mul_one]
          rw [hratio_pow]
  exact (S.isUnit_alpha.pow (m + 1)).mul_left_cancel hα_cancel

/-- **Hida projector limit on normalized Hecke coefficients**: as $m \to \infty$, the normalized
unstabilized Hecke--Siegel sequence $\alpha^{-m}\,a_m(S.\alpha, S.\beta)$ converges in the $p$-adic
topology on $\mathbb{Z}_p$ to the inverse unit $\mathcal{E}_p^{\mathrm{ord}}(S)^{-1}$. -/
theorem tendsto_normalized_unstabilizedHeckeCoeff {p : ℕ} [Fact p.Prime]
    (S : OrdinarySatakeRoot p) :
    Filter.Tendsto
      (fun m : ℕ ↦ unstabilizedHeckeCoeff S.alpha S.beta m *
        ((((alphaUnit S) ^ m)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
      Filter.atTop
      (nhds ((((isUnit_ordinaryEulerMultiplier S).unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))) := by
  set Einv : ℤ_[p] := (((isUnit_ordinaryEulerMultiplier S).unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  have hpow : Filter.Tendsto (fun m : ℕ ↦ satakeRatio S ^ (m + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_satakeRatio_lt_one S)).comp
      (Filter.tendsto_add_atTop_nat 1)
  have hdiff : Filter.Tendsto (fun m : ℕ ↦ (1 : ℤ_[p]) - satakeRatio S ^ (m + 1))
      Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hpow
  rw [sub_zero] at hdiff
  have hmul_lim : Filter.Tendsto
      (fun m : ℕ ↦ Einv * (1 - satakeRatio S ^ (m + 1)))
      Filter.atTop (nhds (Einv * 1)) :=
    tendsto_const_nhds.mul hdiff
  rw [mul_one] at hmul_lim
  refine hmul_lim.congr fun m ↦ ?_
  rw [← ordinaryEulerMultiplier_mul_normalizedHecke S m]
  calc
    Einv * (ordinaryEulerMultiplier S *
        (unstabilizedHeckeCoeff S.alpha S.beta m *
          ((((alphaUnit S) ^ m)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))) =
        (Einv * ordinaryEulerMultiplier S) *
          (unstabilizedHeckeCoeff S.alpha S.beta m *
            ((((alphaUnit S) ^ m)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) := by ring
    _ = 1 * (unstabilizedHeckeCoeff S.alpha S.beta m *
          ((((alphaUnit S) ^ m)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) := by
        rw [IsUnit.val_inv_mul (isUnit_ordinaryEulerMultiplier S)]
    _ = unstabilizedHeckeCoeff S.alpha S.beta m *
          ((((alphaUnit S) ^ m)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := one_mul _

/-- Cross-pair ordinary Euler stabilization factor
$\mathcal{E}_p^{\mathrm{cross}}(S_1, S_2) := 1 - \beta_1 \alpha_2^{-1} \in \mathbb{Z}_p$ appearing
in Rankin--Selberg and Klingen doubling local factors (Skinner--Urban §§9.5, 10.2). -/
noncomputable def crossEulerMultiplier {p : ℕ} [Fact p.Prime]
    (S₁ S₂ : OrdinarySatakeRoot p) : ℤ_[p] :=
  1 - S₁.beta * ((S₂.isUnit_alpha.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])

/-- On the diagonal $S_1 = S_2 = S$, `crossEulerMultiplier S S` coincides with
`ordinaryEulerMultiplier S`. -/
@[scoped simp]
theorem crossEulerMultiplier_self {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p) :
    crossEulerMultiplier S S = ordinaryEulerMultiplier S :=
  rfl

/-- Unit invertibility of the cross-pair Euler factor $1 - \beta_1 \alpha_2^{-1} \in
\mathbb{Z}_p^\times$ for any two ordinary Satake root pairs $S_1, S_2$. -/
theorem isUnit_crossEulerMultiplier {p : ℕ} [Fact p.Prime]
    (S₁ S₂ : OrdinarySatakeRoot p) :
    IsUnit (crossEulerMultiplier S₁ S₂) := by
  let Smix : OrdinarySatakeRoot p :=
    { alpha := S₂.alpha
      beta := S₁.beta
      isUnit_alpha := S₂.isUnit_alpha
      topological_beta := S₁.topological_beta }
  exact isUnit_ordinaryEulerMultiplier Smix

private lemma isUnit_prod_univ {R ι : Type*} [CommMonoid R] [Fintype ι]
    {f : ι → R} (hf : ∀ i : ι, IsUnit (f i)) :
    IsUnit (∏ i : ι, f i) := by
  classical
  suffices h : ∀ s : Finset ι, IsUnit (∏ i ∈ s, f i) from h univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    exact isUnit_one
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (hf a).mul ih

/-- Diagonal rank-$r$ ordinary stabilization Euler multiplier
$\prod_{i \in \mathrm{Fin}\,r} \mathcal{E}_p^{\mathrm{ord}}(F_i) \in \mathbb{Z}_p$. -/
noncomputable def rankProductEulerMultiplier {p : ℕ} [Fact p.Prime] {r : ℕ}
    (F : Fin r → OrdinarySatakeRoot p) : ℤ_[p] :=
  ∏ i : Fin r, ordinaryEulerMultiplier (F i)

/-- Every rank-$r$ diagonal product of ordinary Euler multipliers is a unit in
$\mathbb{Z}_p^\times$. -/
theorem isUnit_rankProductEulerMultiplier {p : ℕ} [Fact p.Prime] {r : ℕ}
    (F : Fin r → OrdinarySatakeRoot p) :
    IsUnit (rankProductEulerMultiplier F) := by
  rw [rankProductEulerMultiplier]
  exact isUnit_prod_univ fun i ↦ isUnit_ordinaryEulerMultiplier (F i)

/-- The rank-$(r, s)$ Klingen doubling $p$-stabilization Euler multiplier
$\prod_{i \in \mathrm{Fin}\,r} \prod_{j \in \mathrm{Fin}\,s} (1 - \beta_i \alpha'_j{}^{-1}) \in
\mathbb{Z}_p$ governing split-prime pullback along $\mathrm{GU}(r, r) \times \mathrm{GU}(s, s)$
(Skinner--Urban §10.2). -/
noncomputable def klingenDoublingEulerMultiplier {p : ℕ} [Fact p.Prime] {r s : ℕ}
    (F : Fin r → OrdinarySatakeRoot p) (G : Fin s → OrdinarySatakeRoot p) : ℤ_[p] :=
  ∏ i : Fin r, ∏ j : Fin s, crossEulerMultiplier (F i) (G j)

/-- Unit invertibility of the rank-$(r, s)$ Klingen doubling Euler multiplier in
$\mathbb{Z}_p^\times$. -/
theorem isUnit_klingenDoublingEulerMultiplier {p : ℕ} [Fact p.Prime] {r s : ℕ}
    (F : Fin r → OrdinarySatakeRoot p) (G : Fin s → OrdinarySatakeRoot p) :
    IsUnit (klingenDoublingEulerMultiplier F G) := by
  rw [klingenDoublingEulerMultiplier]
  exact isUnit_prod_univ fun i ↦
    isUnit_prod_univ fun j ↦ isUnit_crossEulerMultiplier (F i) (G j)

/-! ### 7. Dwork--Hida trace congruences, Hida's ordinarity criterion, and supersingular decay -/

/-- Mod-$p$ Satake trace-power congruence: for every ordinary Satake root pair $S = (\alpha, \beta)$
and every exponent $n \in \mathbb{N}$, $(p : \mathbb{Z}_p)$ divides
$(\alpha + \beta)^n - \alpha^n$. -/
theorem dvd_trace_pow_sub_alpha_pow {p : ℕ} [Fact p.Prime] (S : OrdinarySatakeRoot p) (n : ℕ) :
    (p : ℤ_[p]) ∣ ((S.alpha + S.beta) ^ n - S.alpha ^ n) := by
  have hsub : (S.alpha + S.beta) - S.alpha ∣ (S.alpha + S.beta) ^ n - S.alpha ^ n :=
    sub_dvd_pow_sub_pow (S.alpha + S.beta) S.alpha n
  rw [add_sub_cancel_left] at hsub
  exact dvd_trans S.topological_beta hsub

private lemma succ_le_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    k + 1 ≤ p ^ k := by
  have hp_two : 2 ≤ p := hp.two_le
  induction k with
  | zero =>
    simp
  | succ k ih =>
    calc
      k + 1 + 1 ≤ p ^ k + p ^ k := by omega
      _ = 2 * p ^ k := by ring
      _ ≤ p * p ^ k := Nat.mul_le_mul_right (p ^ k) hp_two
      _ = p ^ (k + 1) := (pow_succ' p k).symm

/-- Higher Adams-trace congruence: for every ordinary Satake root pair $S = (\alpha, \beta)$ and
every $k \in \mathbb{N}$, $(p : \mathbb{Z}_p)^{k + 1}$ divides
$(\alpha^{p^k} + \beta^{p^k}) - \alpha^{p^k}$. -/
theorem pow_p_succ_dvd_adams_trace_sub_alpha_pow {p : ℕ} [Fact p.Prime]
    (S : OrdinarySatakeRoot p) (k : ℕ) :
    (p : ℤ_[p]) ^ (k + 1) ∣ ((S.alpha ^ (p ^ k) + S.beta ^ (p ^ k)) - S.alpha ^ (p ^ k)) := by
  rw [add_sub_cancel_left]
  have hpow : (p : ℤ_[p]) ^ (p ^ k) ∣ S.beta ^ (p ^ k) :=
    pow_dvd_pow_of_dvd S.topological_beta (p ^ k)
  have hle : k + 1 ≤ p ^ k := succ_le_prime_pow Fact.out k
  exact dvd_trans (pow_dvd_pow (p : ℤ_[p]) hle) hpow

private lemma pow_p_lifting_step {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]} {r : ℕ} (hr : 1 ≤ r)
    (hxy : (p : ℤ_[p]) ^ r ∣ x - y) :
    (p : ℤ_[p]) ^ (r + 1) ∣ x ^ p - y ^ p := by
  obtain ⟨c, hc⟩ := hxy
  have hx : x = (p : ℤ_[p]) ^ r * c + y := by
    linear_combination hc
  rw [hx]
  rw [add_pow]
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 1 ≤ p := hp_prime.pos
  rw [sum_range_succ]
  rw [Nat.sub_self]
  rw [pow_zero]
  rw [Nat.choose_self]
  simp only [Nat.cast_one, mul_one]
  let f : ℕ → ℤ_[p] := fun m ↦ ((p : ℤ_[p]) ^ r * c) ^ m * y ^ (p - m) * (p.choose m : ℤ_[p])
  change (p : ℤ_[p]) ^ (r + 1) ∣ (∑ m ∈ range p, f m + ((p : ℤ_[p]) ^ r * c) ^ p) - y ^ p
  have hcancel :
      (∑ m ∈ range p, f m + ((p : ℤ_[p]) ^ r * c) ^ p) - y ^ p =
        (∑ m ∈ range p, f m - y ^ p) + ((p : ℤ_[p]) ^ r * c) ^ p := by
    ring
  rw [hcancel]
  refine dvd_add ?_ ?_
  · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hp_pos
    have hq' : p = q + 1 := by omega
    have hrange : ∑ m ∈ range p, f m = ∑ j ∈ range q, f (j + 1) + f 0 := by
      rw [congrArg range hq']
      exact sum_range_succ' f q
    have hf0 : f 0 = y ^ p := by
      simp [f]
    rw [hrange]
    rw [hf0]
    rw [add_sub_cancel_right]
    refine dvd_sum fun j hj ↦ ?_
    dsimp only [f]
    have hj_lt : j + 1 < p := by
      have hj_q : j < q := mem_range.mp hj
      omega
    have hchoose_nat : p ∣ p.choose (j + 1) :=
      hp_prime.dvd_choose_self (Nat.succ_ne_zero j) hj_lt
    obtain ⟨d, hd⟩ := hchoose_nat
    have hchoose_padic : (p : ℤ_[p]) ∣ ((p.choose (j + 1) : ℕ) : ℤ_[p]) :=
      ⟨(d : ℤ_[p]), by exact_mod_cast hd⟩
    have hterm_pow : (p : ℤ_[p]) ^ r ∣ ((p : ℤ_[p]) ^ r * c) ^ (j + 1) := by
      rw [pow_succ']
      exact dvd_mul_of_dvd_left (dvd_mul_right ((p : ℤ_[p]) ^ r) c) _
    have hprod_dvd : (p : ℤ_[p]) ^ r * (p : ℤ_[p]) ∣
        (((p : ℤ_[p]) ^ r * c) ^ (j + 1) * y ^ (p - (j + 1))) *
          ((p.choose (j + 1) : ℕ) : ℤ_[p]) :=
      mul_dvd_mul (dvd_mul_of_dvd_left hterm_pow _) hchoose_padic
    rwa [← pow_succ] at hprod_dvd
  · rw [mul_pow]
    rw [← pow_mul]
    have hrp : r + 1 ≤ r * p := by
      have hp_two : 2 ≤ p := hp_prime.two_le
      calc
        r + 1 ≤ r + r := Nat.add_le_add_left hr r
        _ = r * 2 := by ring
        _ ≤ r * p := Nat.mul_le_mul_left r hp_two
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ_[p]) hrp) (c ^ p)

/-- **Higher Dwork--Hida trace-power congruence**: for every ordinary Satake root pair
$S = (\alpha, \beta)$ and every $k \in \mathbb{N}$, $(p : \mathbb{Z}_p)^{k + 1}$ divides
$(\alpha + \beta)^{p^k} - \alpha^{p^k}$. -/
theorem pow_p_succ_dvd_trace_pow_p_pow_sub_alpha_pow {p : ℕ} [Fact p.Prime]
    (S : OrdinarySatakeRoot p) (k : ℕ) :
    (p : ℤ_[p]) ^ (k + 1) ∣ ((S.alpha + S.beta) ^ (p ^ k) - S.alpha ^ (p ^ k)) := by
  induction k with
  | zero =>
    rw [pow_zero]
    rw [pow_one]
    rw [pow_one]
    rw [pow_one]
    rw [add_sub_cancel_left]
    exact S.topological_beta
  | succ k ih =>
    have hexp : p ^ (k + 1) = p ^ k * p := pow_succ p k
    rw [hexp]
    rw [pow_mul]
    rw [pow_mul]
    exact pow_p_lifting_step (Nat.succ_pos k) ih

/-- Mod-$p$ congruence between unstabilized Hecke--Siegel coefficients and ordinary powers:
$(p : \mathbb{Z}_p) \mid (a_m(S.\alpha, S.\beta) - S.\alpha^m)$ for all $m \in \mathbb{N}$. -/
theorem dvd_unstabilizedHeckeCoeff_sub_alpha_pow {p : ℕ} [Fact p.Prime]
    (S : OrdinarySatakeRoot p) (m : ℕ) :
    (p : ℤ_[p]) ∣ (unstabilizedHeckeCoeff S.alpha S.beta m - S.alpha ^ m) := by
  induction m with
  | zero =>
    simp
  | succ m _ =>
    rw [unstabilizedHeckeCoeff_succ_right]
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left S.topological_beta _

/-- Every unstabilized Hecke--Siegel coefficient $a_m(S.\alpha, S.\beta)$ of an ordinary Satake root
pair is itself a $p$-adic unit in $\mathbb{Z}_p^\times$. -/
theorem isUnit_unstabilizedHeckeCoeff {p : ℕ} [Fact p.Prime]
    (S : OrdinarySatakeRoot p) (m : ℕ) :
    IsUnit (unstabilizedHeckeCoeff S.alpha S.beta m) := by
  by_contra hnot
  have hdvd_a : (p : ℤ_[p]) ∣ unstabilizedHeckeCoeff S.alpha S.beta m :=
    PadicInt.not_isUnit_iff_dvd.mp hnot
  have hdvd_diff : (p : ℤ_[p]) ∣ (unstabilizedHeckeCoeff S.alpha S.beta m - S.alpha ^ m) :=
    dvd_unstabilizedHeckeCoeff_sub_alpha_pow S m
  have hdvd_pow : (p : ℤ_[p]) ∣ S.alpha ^ m := by
    have hsub := dvd_sub hdvd_a hdvd_diff
    have heq : unstabilizedHeckeCoeff S.alpha S.beta m -
        (unstabilizedHeckeCoeff S.alpha S.beta m - S.alpha ^ m) = S.alpha ^ m := by
      ring
    rwa [heq] at hsub
  exact (PadicInt.not_isUnit_iff_dvd.mpr hdvd_pow) (S.isUnit_alpha.pow m)

/-- **Hida's ordinarity criterion**: when $(p : \mathbb{Z}_p) \mid \beta$, the Satake root $\alpha$
is a $p$-adic unit if and only if the degree-$1$ Hecke trace $a_1(\alpha, \beta) = \alpha + \beta$
is a $p$-adic unit, if and only if every $a_m(\alpha, \beta)$ ($m \in \mathbb{N}$) is a $p$-adic
unit. -/
theorem isUnit_alpha_iff_isUnit_heckeTrace_of_dvd {p : ℕ} [Fact p.Prime]
    {α β : ℤ_[p]} (hβ : (p : ℤ_[p]) ∣ β) :
    (IsUnit α ↔ IsUnit (unstabilizedHeckeCoeff α β 1)) ∧
      (IsUnit α ↔ ∀ m : ℕ, IsUnit (unstabilizedHeckeCoeff α β m)) := by
  have h1 : IsUnit α → ∀ m : ℕ, IsUnit (unstabilizedHeckeCoeff α β m) := by
    intro hα m
    exact isUnit_unstabilizedHeckeCoeff ⟨α, β, hα, hβ⟩ m
  have h2 : IsUnit (unstabilizedHeckeCoeff α β 1) → IsUnit α := by
    intro htrace
    rw [unstabilizedHeckeCoeff_one] at htrace
    by_contra hnotα
    have hdvdα : (p : ℤ_[p]) ∣ α := PadicInt.not_isUnit_iff_dvd.mp hnotα
    have hdvd_sum : (p : ℤ_[p]) ∣ α + β := dvd_add hdvdα hβ
    exact (PadicInt.not_isUnit_iff_dvd.mpr hdvd_sum) htrace
  exact ⟨⟨fun hα ↦ h1 hα 1, h2⟩, ⟨h1, fun hall ↦ h2 (hall 1)⟩⟩

/-- Prime-ideal Hensel root dichotomy on $\mathbb{Z}_p$: whenever $p \mid \alpha\beta$ in
$\mathbb{Z}_p$, the Hecke trace $\alpha + \beta$ is a unit in $\mathbb{Z}_p^\times$ if and only if
either $(\alpha, \beta)$ or $(\beta, \alpha)$ is an ordinary Satake root pair. -/
theorem isUnit_add_iff_ordinary_dichotomy {p : ℕ} [Fact p.Prime]
    {α β : ℤ_[p]} (hdet : (p : ℤ_[p]) ∣ α * β) :
    IsUnit (α + β) ↔
      (IsUnit α ∧ (p : ℤ_[p]) ∣ β) ∨ (IsUnit β ∧ (p : ℤ_[p]) ∣ α) := by
  constructor
  · intro hsum
    rcases PadicInt.prime_p.dvd_or_dvd hdet with hα_dvd | hβ_dvd
    · right
      refine ⟨?_, hα_dvd⟩
      by_contra hnotβ
      have hβ_dvd' : (p : ℤ_[p]) ∣ β := PadicInt.not_isUnit_iff_dvd.mp hnotβ
      exact (PadicInt.not_isUnit_iff_dvd.mpr (dvd_add hα_dvd hβ_dvd')) hsum
    · left
      refine ⟨?_, hβ_dvd⟩
      by_contra hnotα
      have hα_dvd' : (p : ℤ_[p]) ∣ α := PadicInt.not_isUnit_iff_dvd.mp hnotα
      exact (PadicInt.not_isUnit_iff_dvd.mpr (dvd_add hα_dvd' hβ_dvd)) hsum
  · rintro (⟨hα, hβ_dvd⟩ | ⟨hβ, hα_dvd⟩)
    · rw [← unstabilizedHeckeCoeff_one]
      exact isUnit_unstabilizedHeckeCoeff ⟨α, β, hα, hβ_dvd⟩ 1
    · rw [add_comm]
      rw [← unstabilizedHeckeCoeff_one]
      exact isUnit_unstabilizedHeckeCoeff ⟨β, α, hβ, hα_dvd⟩ 1

/-- Coincident-root evaluation: when $\alpha = \beta$, every unstabilized Hecke--Siegel coefficient
evaluates to $a_m(\alpha, \alpha) = (m + 1)\,\alpha^m$. -/
theorem unstabilizedHeckeCoeff_self {p : ℕ} [Fact p.Prime] (α : ℤ_[p]) (m : ℕ) :
    unstabilizedHeckeCoeff α α m = (m + 1 : ℤ_[p]) * α ^ m := by
  rw [unstabilizedHeckeCoeff]
  have hcongr : ∑ j ∈ range (m + 1), α ^ (m - j) * α ^ j = ∑ _j ∈ range (m + 1), α ^ m := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [← pow_add]
    rw [Nat.sub_add_cancel hj_le]
  rw [hcongr]
  rw [sum_const]
  rw [card_range]
  rw [nsmul_eq_mul]
  rw [Nat.cast_add]
  rw [Nat.cast_one]

/-- General supersingular slope decay: whenever $(p : \mathbb{Z}_p)$ divides both $\alpha$ and
$\beta$, $(p : \mathbb{Z}_p)^m$ divides $a_m(\alpha, \beta)$ for every $m \in \mathbb{N}$. -/
theorem pow_p_dvd_unstabilizedHeckeCoeff_of_dvd {p : ℕ} [Fact p.Prime]
    {α β : ℤ_[p]} (hα : (p : ℤ_[p]) ∣ α) (hβ : (p : ℤ_[p]) ∣ β) (m : ℕ) :
    (p : ℤ_[p]) ^ m ∣ unstabilizedHeckeCoeff α β m := by
  rw [unstabilizedHeckeCoeff]
  refine dvd_sum fun j hj ↦ ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have h1 : (p : ℤ_[p]) ^ (m - j) ∣ α ^ (m - j) := pow_dvd_pow_of_dvd hα (m - j)
  have h2 : (p : ℤ_[p]) ^ j ∣ β ^ j := pow_dvd_pow_of_dvd hβ j
  have hmul : (p : ℤ_[p]) ^ (m - j) * (p : ℤ_[p]) ^ j ∣ α ^ (m - j) * β ^ j :=
    mul_dvd_mul h1 h2
  rw [← pow_add, Nat.sub_add_cancel hj_le] at hmul
  exact hmul

/-- Non-unit decay on the general supersingular locus: if $p \mid \alpha$ and $p \mid \beta$, then
$a_m(\alpha, \beta)$ fails to be a unit in $\mathbb{Z}_p$ for every $m \ge 1$. -/
theorem not_isUnit_unstabilizedHeckeCoeff_of_dvd {p : ℕ} [Fact p.Prime]
    {α β : ℤ_[p]} (hα : (p : ℤ_[p]) ∣ α) (hβ : (p : ℤ_[p]) ∣ β) {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsUnit (unstabilizedHeckeCoeff α β m) := by
  rw [PadicInt.not_isUnit_iff_dvd]
  have hm_ne : m ≠ 0 := by omega
  exact dvd_trans (dvd_pow_self (p : ℤ_[p]) hm_ne)
    (pow_p_dvd_unstabilizedHeckeCoeff_of_dvd hα hβ m)

/-- Even after formal stabilization $a_m^{\mathrm{ord}}(\alpha, \beta) = a_{m+1} - \beta a_m$, if
$(p : \mathbb{Z}_p) \mid \alpha$, then $a_m^{\mathrm{ord}}(\alpha, \beta)$ is divisible by
$p^{m + 1}$ and fails to be a unit in $\mathbb{Z}_p$ for all $m \in \mathbb{N}$. -/
theorem not_isUnit_ordinaryStabilizedCoeff_of_dvd {p : ℕ} [Fact p.Prime]
    {α : ℤ_[p]} (hα : (p : ℤ_[p]) ∣ α) (β : ℤ_[p]) (m : ℕ) :
    (p : ℤ_[p]) ^ (m + 1) ∣ ordinaryStabilizedCoeff α β m ∧
      ¬ IsUnit (ordinaryStabilizedCoeff α β m) := by
  rw [ordinaryStabilizedCoeff_eq_pow]
  have hdvd : (p : ℤ_[p]) ^ (m + 1) ∣ α ^ (m + 1) := pow_dvd_pow_of_dvd hα (m + 1)
  refine ⟨hdvd, ?_⟩
  rw [PadicInt.not_isUnit_iff_dvd]
  exact dvd_trans (dvd_pow_self (p : ℤ_[p]) (Nat.succ_ne_zero m)) hdvd

/-- Topological decay to zero on the general supersingular locus: if $p \mid \alpha$ and
$p \mid \beta$, then $\lim_{m \to \infty} a_m(\alpha, \beta) = 0$ in $\mathbb{Z}_p$. -/
theorem tendsto_unstabilizedHeckeCoeff_zero_of_dvd {p : ℕ} [Fact p.Prime]
    {α β : ℤ_[p]} (hα : (p : ℤ_[p]) ∣ α) (hβ : (p : ℤ_[p]) ∣ β) :
    Filter.Tendsto (fun m : ℕ ↦ unstabilizedHeckeCoeff α β m) Filter.atTop (nhds 0) := by
  have hbound : ∀ m : ℕ, ‖unstabilizedHeckeCoeff α β m‖ ≤ ‖(p : ℤ_[p])‖ ^ m := by
    intro m
    obtain ⟨c, hc⟩ := pow_p_dvd_unstabilizedHeckeCoeff_of_dvd hα hβ m
    rw [hc]
    rw [norm_mul]
    rw [norm_pow]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one c)
  exact squeeze_zero_norm hbound
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) PadicInt.norm_p_lt_one)

/-- **Supersingular non-unit slope decay (hypothesis sharpness)**: at the non-ordinary
(supersingular) Satake pair $(\alpha, \beta) = (p, p)$ where $p \mid \alpha$, every coefficient
$a_m(p, p) = (m + 1)\,p^m$ is divisible by $p^m$ and fails to be a $p$-adic unit for all $m \ge 1$.
-/
theorem supersingular_non_unit_decay {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) :
    unstabilizedHeckeCoeff (p : ℤ_[p]) (p : ℤ_[p]) m =
        (m + 1 : ℤ_[p]) * (p : ℤ_[p]) ^ m ∧
      (p : ℤ_[p]) ^ m ∣ unstabilizedHeckeCoeff (p : ℤ_[p]) (p : ℤ_[p]) m ∧
      ¬ IsUnit (unstabilizedHeckeCoeff (p : ℤ_[p]) (p : ℤ_[p]) m) := by
  have heq : unstabilizedHeckeCoeff (p : ℤ_[p]) (p : ℤ_[p]) m =
      (m + 1 : ℤ_[p]) * (p : ℤ_[p]) ^ m :=
    unstabilizedHeckeCoeff_self (p : ℤ_[p]) m
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    exact dvd_mul_left ((p : ℤ_[p]) ^ m) (m + 1 : ℤ_[p])
  · exact not_isUnit_unstabilizedHeckeCoeff_of_dvd dvd_rfl dvd_rfl hm

end UnitaryShimura.OrdinaryStabilization
