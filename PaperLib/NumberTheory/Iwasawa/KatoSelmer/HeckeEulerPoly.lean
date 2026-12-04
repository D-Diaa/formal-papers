/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.NumberTheory.ModularForms.LFunction.Basic
public import TauCeti.NumberTheory.ModularForms.LFunction.EulerProduct
public import TauCeti.NumberTheory.ModularForms.LevelOne.DiscriminantEigenform
public import TauCeti.NumberTheory.ModularForms.Newforms.Eigenform
public import TauCeti.NumberTheory.ModularForms.Twist.Basic
public import TauCeti.NumberTheory.ModularForms.Twist.Hecke

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.NumberTheory.ModularForms.HeckeSlash.BadPrime.Eigenvector
import TauCeti.Topology.Algebra.InfiniteSum.LinearRecurrence

/-!
# Hecke Euler Polynomials and Imprimitive Twisted $L$-Factors

For a full Hecke eigenform $f \in S_k(\Gamma_1(N), \chi_f)$ and a prime $\ell$, the local Euler
polynomial
$$P_\ell(f; X) = 1 - a_\ell(f) X + \chi_f(\ell) \ell^{k - 1} X^2 \in \mathbb{C}[X]$$
(with $\chi_f(\ell) = 0$ whenever $\ell \mid N$) governs both the formal prime-power generating
series of Hecke eigenvalues and the removal of local Euler factors from $S$-depleted twisted
Dirichlet $L$-series $L_{(m)}(f, \chi, s)$. Evaluated at $X = \chi(\ell) \ell^{-j}$ via the
Tate-shifted polynomial $P_\ell(f; \ell^{-j} X)$, it yields the exact scalar multiplier appearing
in Kato's horizontal Euler-system norm compatibility across cyclotomic levels.

## Main declarations

* `NumberTheory.Iwasawa.KatoSelmer.abstractHeckePoly`: abstract quadratic Hecke polynomial
  `1 - a_ell X + (eps_ell * ell_pow) X^2` over any commutative ring `R`.
* `NumberTheory.Iwasawa.KatoSelmer.heckeEulerPoly`: local Hecke Euler polynomial `P_ℓ(f; X)` of a
  full Hecke eigenform `f : HeckeRing.GL2.Eigenform N k`.
* `NumberTheory.Iwasawa.KatoSelmer.twistedHeckePoly`: Tate-shifted Hecke polynomial
  `P_ℓ(f; ℓ^{-j} X)` for `j : ℕ`.
* `NumberTheory.Iwasawa.KatoSelmer.heckeEulerPoly_powerSeries_generating_eq_one`: formal
  power-series generating identity `P_ℓ(f; X) · (∑_{r ≥ 0} λ_{ℓ^r}(f) X^r) = 1` in
  `PowerSeries ℂ`, uniform across good (`ℓ ∤ N`) and bad (`ℓ ∣ N`) primes.
* `NumberTheory.Iwasawa.KatoSelmer.imprimitiveTwistedLSeries`: the `m`-depleted twisted Dirichlet
  `L`-series `L_{(m)}(f, χ, s)` summing over positive indices coprime to `m`.
* `NumberTheory.Iwasawa.KatoSelmer.imprimitiveTwistedLSeries_mul_prime`: Euler-factor removal
  identity `L_{(mℓ)}(f, χ, s) = P_ℓ(f; χ(ℓ) ℓ^{-s}) · L_{(m)}(f, χ, s)` for `ℓ ∤ m * N` on
  `Re(s) > (k + 1) / 2`.
* `NumberTheory.Iwasawa.KatoSelmer.twistedModularL`: entire twisted modular `L`-function via
  `ModularForm.L` on `CuspForm.twist`, with entire continuation and half-plane Dirichlet-series
  identification.
* `NumberTheory.Iwasawa.KatoSelmer.imprimitiveTwistedLSeries_discriminant_trivial_witness`,
  `NumberTheory.Iwasawa.KatoSelmer.imprimitiveTwistedLSeries_discriminant_quadratic_witness`,
  `NumberTheory.Iwasawa.KatoSelmer.heckeEulerPolyTwoDepletedDiscriminant`,
  `NumberTheory.Iwasawa.KatoSelmer.imprimitiveTwistedLSeries_depleted_prime_sharpness`, and
  `NumberTheory.Iwasawa.KatoSelmer.imprimitiveTwistedLSeries_bad_prime_naive_sharpness`:
  concrete unconditional witnesses on Ramanujan's discriminant eigenform `Δ` (at `ℓ = 2, 3, 5`
  with trivial and quadratic characters and level-`4` `2`-depletion) and sharpness theorems.

## References

* K. Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*, Astérisque
  **295** (2004), 117–290, §§13–14.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, §3.5–3.6.
-/

public section

open Complex CongruenceSubgroup Filter HeckeRing.GL2 LSeries Matrix.SpecialLinearGroup
open ModularForm Polynomial TauCeti UpperHalfPlane
open scoped MatrixGroups PowerSeries Topology

namespace PaperLib.NumberTheory.Iwasawa.KatoSelmer

/-! ### Section 1: Abstract and Modular Hecke Euler Polynomials -/

/-- Abstract quadratic Hecke Euler polynomial `1 - a_ell * X + (eps_ell * ell_pow) * X^2` over any
commutative ring `R` (`def:abstract-hecke-poly`). -/
@[expose] noncomputable def abstractHeckePoly (R : Type*) [CommRing R] (a_ell eps_ell : R)
    (ell_pow : R) : Polynomial R :=
  1 - Polynomial.C a_ell * Polynomial.X +
    Polynomial.C (eps_ell * ell_pow) * Polynomial.X ^ 2

/-- Evaluating `abstractHeckePoly` at `0` yields `1` (`def:abstract-hecke-poly`). -/
@[simp]
theorem abstractHeckePoly_eval_zero (R : Type*) [CommRing R] (a_ell eps_ell ell_pow : R) :
    (abstractHeckePoly R a_ell eps_ell ell_pow).eval 0 = 1 := by
  simp [abstractHeckePoly]

/-- The constant coefficient of `abstractHeckePoly` is `1` (`def:abstract-hecke-poly`). -/
@[simp]
theorem abstractHeckePoly_coeff_zero (R : Type*) [CommRing R] (a_ell eps_ell ell_pow : R) :
    (abstractHeckePoly R a_ell eps_ell ell_pow).coeff 0 = 1 := by
  simp only [abstractHeckePoly, coeff_add, coeff_sub, AddMonoidAlgebra.coeff_one_zero, coeff_C_mul,
    coeff_X_zero,
    mul_zero, sub_zero, coeff_X_pow]
  simp

/-- The linear coefficient of `abstractHeckePoly` is `-a_ell` (`def:abstract-hecke-poly`). -/
@[simp]
theorem abstractHeckePoly_coeff_one (R : Type*) [CommRing R] (a_ell eps_ell ell_pow : R) :
    (abstractHeckePoly R a_ell eps_ell ell_pow).coeff 1 = -a_ell := by
  simp only [abstractHeckePoly, coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X_one,
    mul_one, coeff_X_pow]
  simp

/-- The quadratic coefficient of `abstractHeckePoly` is `eps_ell * ell_pow`
(`def:abstract-hecke-poly`). -/
@[simp]
theorem abstractHeckePoly_coeff_two (R : Type*) [CommRing R] (a_ell eps_ell ell_pow : R) :
    (abstractHeckePoly R a_ell eps_ell ell_pow).coeff 2 = eps_ell * ell_pow := by
  simp only [abstractHeckePoly, coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X,
    coeff_X_pow]
  simp

/-- Every coefficient of `abstractHeckePoly` above degree `2` vanishes
(`def:abstract-hecke-poly`). -/
@[simp]
theorem abstractHeckePoly_coeff_of_two_lt (R : Type*) [CommRing R]
    (a_ell eps_ell ell_pow : R) {n : ℕ} (hn : 2 < n) :
    (abstractHeckePoly R a_ell eps_ell ell_pow).coeff n = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : 1 ≠ n := by omega
  have hn2 : n ≠ 2 := by omega
  simp only [abstractHeckePoly, coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X,
    coeff_X_pow]
  simp [hn0, hn1, hn2]

/-- Pointwise evaluation formula for `abstractHeckePoly` at an arbitrary element `x : R`
(`def:abstract-hecke-poly`). -/
theorem abstractHeckePoly_eval (R : Type*) [CommRing R]
    (a_ell eps_ell ell_pow x : R) :
    (abstractHeckePoly R a_ell eps_ell ell_pow).eval x =
      1 - a_ell * x + eps_ell * ell_pow * x ^ 2 := by
  simp [abstractHeckePoly]

/-- Ring-homomorphism naturality of `abstractHeckePoly` (`def:abstract-hecke-poly`). -/
theorem abstractHeckePoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a_ell eps_ell ell_pow : R) :
    (abstractHeckePoly R a_ell eps_ell ell_pow).map φ =
      abstractHeckePoly S (φ a_ell) (φ eps_ell) (φ ell_pow) := by
  simp [abstractHeckePoly, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow]

/-- Local Hecke Euler polynomial `P_ℓ(f; X) = 1 - a_ℓ(f) X + χ_f(ℓ) ℓ^{k - 1} X^2` attached to a
full Hecke eigenform `f : HeckeRing.GL2.Eigenform N k` at a natural index `ℓ`
(`def:hecke-euler-poly`). Here `χ_f` is read via `MulChar.ofUnitHom f.χ`, which vanishes whenever
`ℓ` shares a prime factor with the level `N`. -/
@[expose] noncomputable def heckeEulerPoly {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) (ℓ : ℕ) : Polynomial ℂ :=
  abstractHeckePoly ℂ
    (if hℓ : 0 < ℓ then f.eigenvalue ⟨ℓ, hℓ⟩ else 0)
    ((MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) ℓ)
    ((ℓ : ℂ) ^ (k - 1))

/-- Tate-shifted Hecke Euler polynomial `P_ℓ(f; ℓ^{-j} X)` obtained by substituting `ℓ^{-j} X`
into `heckeEulerPoly f ℓ` (`def:hecke-euler-poly`). -/
@[expose] noncomputable def twistedHeckePoly {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) (j : ℕ) (ℓ : ℕ) : Polynomial ℂ :=
  (heckeEulerPoly f ℓ).comp (Polynomial.C (((ℓ : ℂ) ^ j)⁻¹) * Polynomial.X)

/-- Evaluating `heckeEulerPoly f ℓ` at `0` yields `1` (`lem:hecke-euler-poly-basic`). -/
@[simp]
theorem heckeEulerPoly_eval_zero {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) (ℓ : ℕ) :
    (heckeEulerPoly f ℓ).eval 0 = 1 := by
  simp [heckeEulerPoly]

/-- Evaluating `twistedHeckePoly f j ℓ` at `z` evaluates `heckeEulerPoly f ℓ` at
`((ℓ : ℂ) ^ j)⁻¹ * z` (`lem:hecke-euler-poly-basic`). -/
@[simp]
theorem twistedHeckePoly_eval {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) (j : ℕ) (ℓ : ℕ) (z : ℂ) :
    (twistedHeckePoly f j ℓ).eval z =
      (heckeEulerPoly f ℓ).eval (((ℓ : ℂ) ^ j)⁻¹ * z) := by
  simp [twistedHeckePoly, Polynomial.eval_comp]

/-- Complex-power rewrite of `twistedHeckePoly_eval`: for every `j, ℓ : ℕ` and `z : ℂ`,
`((ℓ : ℂ) ^ j)⁻¹ * z = z * (ℓ : ℂ) ^ (-(j : ℂ))` (`lem:hecke-euler-poly-basic`). -/
theorem twistedHeckePoly_eval_cpow {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) (j : ℕ) (ℓ : ℕ) (z : ℂ) :
    (twistedHeckePoly f j ℓ).eval z =
      (heckeEulerPoly f ℓ).eval (z * (ℓ : ℂ) ^ (-(j : ℂ))) := by
  rw [twistedHeckePoly_eval]
  congr 1
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · rcases eq_or_ne ℓ 0 with rfl | _
    · have hneg : (-(j : ℂ)) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hj)
      rw [Nat.cast_zero, zero_pow hj, inv_zero, zero_mul, Complex.zero_cpow hneg, mul_zero]
    · rw [Complex.cpow_neg, Complex.cpow_natCast, mul_comm]

/-- Explicit polynomial expansion of `heckeEulerPoly f ℓ` for positive `ℓ`
(`lem:hecke-euler-poly-basic`). -/
theorem heckeEulerPoly_of_pos {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    heckeEulerPoly f ℓ =
      1 - Polynomial.C (f.eigenvalue ⟨ℓ, hℓ⟩) * Polynomial.X +
        Polynomial.C
          ((MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) ℓ * (ℓ : ℂ) ^ (k - 1)) *
          Polynomial.X ^ 2 := by
  dsimp only [heckeEulerPoly, abstractHeckePoly]
  split_ifs
  rfl

/-- Explicit evaluation formula for `heckeEulerPoly f ℓ` at `z : ℂ` when `0 < ℓ`
(`lem:hecke-euler-poly-basic`). -/
theorem heckeEulerPoly_eval_of_pos {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) {ℓ : ℕ} (hℓ : 0 < ℓ) (z : ℂ) :
    (heckeEulerPoly f ℓ).eval z =
      1 - f.eigenvalue ⟨ℓ, hℓ⟩ * z +
        (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) ℓ * (ℓ : ℂ) ^ (k - 1) * z ^ 2 := by
  rw [heckeEulerPoly_of_pos f hℓ]
  simp

/-- At an index `ℓ > 0` coprime to the level `N`, `heckeEulerPoly f ℓ` uses the unit nebentypus
value `f.χ (ZMod.unitOfCoprime ℓ hcop)` (`lem:hecke-euler-poly-basic`). -/
theorem heckeEulerPoly_of_coprime {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) {ℓ : ℕ} (hℓ : 0 < ℓ) (hcop : Nat.Coprime ℓ N) :
    heckeEulerPoly f ℓ =
      1 - Polynomial.C (f.eigenvalue ⟨ℓ, hℓ⟩) * Polynomial.X +
        Polynomial.C
          ((f.χ (ZMod.unitOfCoprime ℓ hcop) : ℂ) * (ℓ : ℂ) ^ (k - 1)) *
          Polynomial.X ^ 2 := by
  rw [heckeEulerPoly_of_pos f hℓ]
  have hunit : ((ℓ : ℕ) : ZMod N) = (ZMod.unitOfCoprime ℓ hcop : ZMod N) := by
    simp
  rw [hunit, MulChar.ofUnitHom_coe]

/-- At a bad prime `ℓ ∣ N`, the nebentypus extension vanishes and `heckeEulerPoly f ℓ` degenerates
to the linear polynomial `1 - a_ℓ(f) X` (`lem:hecke-euler-poly-basic`). -/
theorem heckeEulerPoly_of_dvd_level {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) {ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ N) :
    heckeEulerPoly f ℓ =
      1 - Polynomial.C (f.eigenvalue ⟨ℓ, hℓ.pos⟩) * Polynomial.X := by
  rw [heckeEulerPoly_of_pos f hℓ.pos]
  have hnotcop : ¬ Nat.Coprime ℓ N := by
    rwa [hℓ.coprime_iff_not_dvd, not_not]
  have hχ : (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) ℓ = 0 := by
    refine MulChar.map_nonunit _ ?_
    rwa [ZMod.isUnit_iff_coprime]
  rw [hχ, zero_mul, map_zero, zero_mul, add_zero]

/-- The first Fourier coefficient of every full Hecke eigenform is nonzero: otherwise every
positive-index Fourier coefficient `λ_n · a_1(f)` would vanish, forcing `f = 0`
(`lem:hecke-euler-poly-basic`). -/
theorem heckeEulerPoly_qExpansion_coeff_one_ne_zero {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) :
    (qExpansion 1 f.toCuspForm).coeff 1 ≠ 0 := by
  intro h₁
  apply f.ne_zero
  let fm : ModularForm ((Gamma1 N).map (mapGL ℝ)) k :=
    ModularFormClass.modularForm f.toCuspForm
  have hq :
      qExpansion 1 fm =
        qExpansion 1 (0 : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := by
    ext n
    rw [FunLike.coe_zero, qExpansion_zero, map_zero]
    dsimp only [fm]
    rw [ModularFormClass.coe_modularForm]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact CuspFormClass.qExpansion_coeff_zero f.toCuspForm one_pos
        (TauCeti.one_mem_strictPeriods_Gamma1_map N)
    · have hmul := f.qExpansion_coeff_eq_eigenvalue_mul_coeff_one ⟨n, hn⟩
      simpa [h₁] using hmul
  have hmod :=
    (ModularForm.qExpansion_inj one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N)).mp hq
  ext τ
  have hτ := DFunLike.congr_fun hmod τ
  dsimp only [fm] at hτ
  rwa [ModularFormClass.coe_modularForm] at hτ

/-! ### Section 2: Formal Power-Series Generating Identity -/

/-- Helper identifying `⟨ℓ ^ j, _⟩ : ℕ+` with `p ^ j` when `(p : ℕ) = ℓ`. -/
private theorem pnat_pow_of_eq {ℓ : ℕ} (hℓ : 0 < ℓ) {p : ℕ+} (hp : (p : ℕ) = ℓ) (j : ℕ) :
    (⟨ℓ ^ j, pow_pos hℓ j⟩ : ℕ+) = p ^ j := by
  apply PNat.eq
  change ℓ ^ j = ((p ^ j : ℕ+) : ℕ)
  rw [PNat.pow_coe, hp]

/-- Over any commutative ring `R`, if `u : ℕ → R` satisfies `u 0 = 1`, `u 1 = a_ell`, and the
three-term linear recurrence `u (r + 2) = a_ell * u (r + 1) - eps_ell * ell_pow * u r`, then the
product of `abstractHeckePoly R a_ell eps_ell ell_pow` with `PowerSeries.mk u` in `PowerSeries R`
is identically `1` (`thm:hecke-power-series-identity`). -/
theorem abstractHeckePoly_mul_powerSeries_eq_one (R : Type*) [CommRing R]
    (a_ell eps_ell ell_pow : R) (u : ℕ → R) (hu0 : u 0 = 1) (hu1 : u 1 = a_ell)
    (hrec : ∀ r : ℕ, u (r + 2) = a_ell * u (r + 1) - eps_ell * ell_pow * u r) :
    ((abstractHeckePoly R a_ell eps_ell ell_pow : Polynomial R) : PowerSeries R) *
      PowerSeries.mk u = 1 := by
  have hcoe :
      ((abstractHeckePoly R a_ell eps_ell ell_pow : Polynomial R) : PowerSeries R) =
        1 - PowerSeries.C a_ell * PowerSeries.X +
          PowerSeries.C (eps_ell * ell_pow) * PowerSeries.X ^ 2 := by
    simp only [abstractHeckePoly, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
  rw [hcoe]
  ext n
  rw [add_mul, sub_mul, one_mul, map_add, map_sub, PowerSeries.coeff_mk]
  rcases n with _ | _ | r
  · simp [hu0, pow_two, PowerSeries.coeff_zero_eq_constantCoeff]
  · have hc1 :
        (PowerSeries.C a_ell * PowerSeries.X * PowerSeries.mk u).coeff 1 = a_ell * u 0 := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    have hc2 :
        (PowerSeries.C (eps_ell * ell_pow) * PowerSeries.X ^ 2 *
            PowerSeries.mk u).coeff 1 = 0 := by
      rw [pow_two, mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_X_mul, mul_zero]
    have hone : (1 : PowerSeries R).coeff 1 = 0 := by
      rw [PowerSeries.coeff_one]
      simp
    rw [hc1, hc2, hone, hu0, hu1]
    ring
  · have hc1 :
        (PowerSeries.C a_ell * PowerSeries.X * PowerSeries.mk u).coeff (r + 2) =
          a_ell * u (r + 1) := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    have hc2 :
        (PowerSeries.C (eps_ell * ell_pow) * PowerSeries.X ^ 2 *
            PowerSeries.mk u).coeff (r + 2) =
          eps_ell * ell_pow * u r := by
      rw [pow_two, mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    have hone : (1 : PowerSeries R).coeff (r + 2) = 0 := by
      rw [PowerSeries.coeff_one]
      simp
    rw [hc1, hc2, hone, hrec r]
    ring

/-- At a bad prime `ℓ ∣ N`, the prime-power Hecke eigenvalues of `f` are pure powers:
`λ_{ℓ^r}(f) = λ_ℓ(f)^r` for every `r : ℕ` (`thm:hecke-power-series-identity`). -/
theorem heckeEulerPoly_bad_prime_eigenvalue_pow {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) {ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ N) (r : ℕ) :
    f.eigenvalue ⟨ℓ ^ r, pow_pos hℓ.pos r⟩ = (f.eigenvalue ⟨ℓ, hℓ.pos⟩) ^ r := by
  obtain ⟨p, hp_val⟩ : ∃ p : ℕ+, (p : ℕ) = ℓ := ⟨⟨ℓ, hℓ.pos⟩, rfl⟩
  have hp_one : (⟨ℓ, hℓ.pos⟩ : ℕ+) = p := PNat.eq hp_val.symm
  have hnotcop : ¬ Nat.Coprime ℓ N := by
    rwa [hℓ.coprime_iff_not_dvd, not_not]
  have hχ : (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) ℓ = 0 := by
    refine MulChar.map_nonunit _ ?_
    rwa [ZMod.isUnit_iff_coprime]
  rw [pnat_pow_of_eq hℓ.pos hp_val r, hp_one]
  induction r using Nat.twoStepInduction with
  | zero =>
      rw [pow_zero, pow_zero, f.eigenvalue_one]
  | one =>
      rw [pow_one, pow_one]
  | more m _ ih1 =>
      have hp_prime : (p : ℕ).Prime := by
        rwa [hp_val]
      rw [f.eigenvalue_prime_pow_add_two hp_prime m, hp_val, hχ, ih1]
      ring

/-- Formal power-series generating identity (`thm:hecke-power-series-identity`, Kato 2004, §13;
Shimura 1971, §3.5): for every full Hecke eigenform `f` and every prime `ℓ` (whether `ℓ ∤ N` or
`ℓ ∣ N`), multiplying the coerced Hecke Euler polynomial `P_ℓ(f; X)` by `∑_{r ≥ 0} λ_{ℓ^r}(f) X^r`
in `PowerSeries ℂ` gives `1`. -/
theorem heckeEulerPoly_mul_powerSeries_eq_one {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ((heckeEulerPoly f ℓ : Polynomial ℂ) : PowerSeries ℂ) *
      PowerSeries.mk (fun r : ℕ => f.eigenvalue ⟨ℓ ^ r, pow_pos hℓ.pos r⟩) = 1 := by
  obtain ⟨p, hp_val⟩ : ∃ p : ℕ+, (p : ℕ) = ℓ := ⟨⟨ℓ, hℓ.pos⟩, rfl⟩
  have hp_one : (⟨ℓ, hℓ.pos⟩ : ℕ+) = p := PNat.eq hp_val.symm
  have hpoly :
      heckeEulerPoly f ℓ =
        abstractHeckePoly ℂ (f.eigenvalue p)
          ((MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) ℓ) ((ℓ : ℂ) ^ (k - 1)) := by
    dsimp only [heckeEulerPoly]
    split_ifs with hpos
    · rw [hp_one]
    · exact (hpos hℓ.pos).elim
  have hmk :
      (fun r : ℕ => f.eigenvalue ⟨ℓ ^ r, pow_pos hℓ.pos r⟩) =
        fun r : ℕ => f.eigenvalue (p ^ r) := by
    ext r
    exact congrArg f.eigenvalue (pnat_pow_of_eq hℓ.pos hp_val r)
  rw [hpoly, hmk]
  refine abstractHeckePoly_mul_powerSeries_eq_one ℂ
    (f.eigenvalue p)
    ((MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) ℓ)
    ((ℓ : ℂ) ^ (k - 1))
    (fun r : ℕ => f.eigenvalue (p ^ r)) ?_ ?_ ?_
  · rw [pow_zero, f.eigenvalue_one]
  · rw [pow_one]
  · intro r
    have hp_prime : (p : ℕ).Prime := by
      rwa [hp_val]
    have hrec := f.eigenvalue_prime_pow_add_two hp_prime r
    rwa [hp_val] at hrec

/-- Expanded formal power-series generating identity in `PowerSeries ℂ` for every prime `ℓ`
(`thm:hecke-power-series-identity`). -/
theorem heckeEulerPoly_powerSeries_generating_eq_one {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (1 - PowerSeries.C (f.eigenvalue ⟨ℓ, hℓ.pos⟩) * PowerSeries.X +
        PowerSeries.C
          ((MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) ℓ * (ℓ : ℂ) ^ (k - 1)) *
          PowerSeries.X ^ 2) *
      PowerSeries.mk (fun r : ℕ => f.eigenvalue ⟨ℓ ^ r, pow_pos hℓ.pos r⟩) = 1 := by
  have h := heckeEulerPoly_mul_powerSeries_eq_one f hℓ
  rw [heckeEulerPoly_of_pos f hℓ.pos] at h
  simpa only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow] using h

/-- Good-prime (`ℓ ∤ N`, i.e. `Nat.Coprime ℓ N`) specialization of the formal power-series
generating identity with explicit unit character value `f.χ (ZMod.unitOfCoprime ℓ hcop)`
(`thm:hecke-power-series-identity`). -/
theorem heckeEulerPoly_good_prime_powerSeries_eq_one {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) {ℓ : ℕ} (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ N) :
    (1 - PowerSeries.C (f.eigenvalue ⟨ℓ, hℓ.pos⟩) * PowerSeries.X +
        PowerSeries.C
          ((f.χ (ZMod.unitOfCoprime ℓ hcop) : ℂ) * (ℓ : ℂ) ^ (k - 1)) *
          PowerSeries.X ^ 2) *
      PowerSeries.mk (fun r : ℕ => f.eigenvalue ⟨ℓ ^ r, pow_pos hℓ.pos r⟩) = 1 := by
  have h := heckeEulerPoly_mul_powerSeries_eq_one f hℓ
  rw [heckeEulerPoly_of_coprime f hℓ.pos hcop] at h
  simpa only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow] using h

/-- Bad-prime (`ℓ ∣ N`) specialization of the formal power-series generating identity: the
generating series `∑_{r ≥ 0} a_ℓ^r X^r` is inverted by the linear factor `1 - a_ℓ(f) X`
(`thm:hecke-power-series-identity`). -/
theorem heckeEulerPoly_bad_prime_powerSeries_eq_one {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) {ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ N) :
    (1 - PowerSeries.C (f.eigenvalue ⟨ℓ, hℓ.pos⟩) * PowerSeries.X) *
      PowerSeries.mk (fun r : ℕ => f.eigenvalue ⟨ℓ ^ r, pow_pos hℓ.pos r⟩) = 1 := by
  have h := heckeEulerPoly_mul_powerSeries_eq_one f hℓ
  rw [heckeEulerPoly_of_dvd_level f hℓ hdvd] at h
  simpa only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_X] using h

/-! ### Section 3: Imprimitive Twisted $L$-Series and Twisted Modular $L$-Functions -/

/-- The `m`-depleted (imprimitive) `χ`-twisted Dirichlet `L`-series of a full Hecke eigenform `f`,
summing `χ(n) a_n(f) n^{-s}` over positive integers `n` coprime to `m`
(`def:imprimitive-twisted-lseries`). -/
@[expose] noncomputable def imprimitiveTwistedLSeries {N d : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) (m : ℕ) (χ : DirichletCharacter ℂ d) (s : ℂ) : ℂ :=
  LSeries
    (fun n : ℕ =>
      if Nat.Coprime n m then χ n * (qExpansion 1 f.toCuspForm).coeff n else 0)
    s

/-- The entire `χ`-twisted modular `L`-function attached to a positive-weight full Hecke eigenform
`f : HeckeRing.GL2.Eigenform N k` and a Dirichlet character `χ` modulo `d` (`[NeZero d]`), defined
via `ModularForm.L` applied to `CuspForm.twist` at level `N * (d * d)`
(`def:imprimitive-twisted-lseries`). -/
@[expose] noncomputable def twistedModularL {N d : ℕ} [NeZero N] [NeZero d] {k : ℤ} (hk : 0 < k)
    (f : HeckeRing.GL2.Eigenform N k) (χ : DirichletCharacter ℂ d) (s : ℂ) : ℂ :=
  ModularForm.L hk
    (CuspForm.twist (⇑χ) (L := N * (d * d)) ⟨d, by ring⟩ (dvd_mul_left (d * d) N)
      f.toCuspForm)
    s

/-- At depletion modulus `m = 1`, `imprimitiveTwistedLSeries f 1 χ s` coincides with the full
`χ`-twisted coefficient `L`-series (`thm:imprimitive-euler-removal`). -/
@[simp]
theorem imprimitiveTwistedLSeries_one {N d : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) (χ : DirichletCharacter ℂ d) (s : ℂ) :
    imprimitiveTwistedLSeries f 1 χ s =
      LSeries (fun n : ℕ => χ n * (qExpansion 1 f.toCuspForm).coeff n) s := by
  simp [imprimitiveTwistedLSeries]

/-- Absolute convergence of the `m`-depleted `χ`-twisted coefficient `L`-series on the half-plane
`((k : ℝ) + 1) / 2 < s.re` (`thm:imprimitive-euler-removal`). -/
theorem imprimitiveTwistedLSeries_summable {N d : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) (m : ℕ) (χ : DirichletCharacter ℂ d) {s : ℂ}
    (hs : ((k : ℝ) + 1) / 2 < s.re) :
    LSeriesSummable
      (fun n : ℕ =>
        if Nat.Coprime n m then χ n * (qExpansion 1 f.toCuspForm).coeff n else 0)
      s := by
  have hbase := CuspForm.LSeriesSummable_qExpansion_coeff f.toCuspForm hs
  rw [strictWidthInfty_Gamma1] at hbase
  refine Summable.of_norm_bounded hbase.norm ?_
  intro n
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with hn0 hcop
  · exact le_rfl
  · refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) s.re)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one n)
  · rw [norm_zero, zero_div]
    exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) s.re)

/-- Decomposition of any nonzero natural number `n` into a prime-to-`ℓ` cofactor and a power of a
prime `ℓ`. -/
private theorem exists_not_dvd_mul_prime_pow {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∀ {n : ℕ}, n ≠ 0 → ∃ u r : ℕ, ¬ ℓ ∣ u ∧ n = u * ℓ ^ r := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hn0
      by_cases hdiv : ℓ ∣ n
      · rcases hdiv with ⟨m, rfl⟩
        have hm0 : m ≠ 0 := right_ne_zero_of_mul hn0
        have hlt : m < ℓ * m := by
          nlinarith [hℓ.two_le, Nat.pos_of_ne_zero hm0]
        obtain ⟨u, r, hu, rfl⟩ := ih m hlt hm0
        refine ⟨u, r + 1, hu, ?_⟩
        ring
      · exact ⟨n, 0, hdiv, by simp⟩

/-- Injectivity of `(u, r) ↦ u * ℓ ^ r` on pairs with `¬ ℓ ∣ u`. -/
private theorem mul_prime_pow_injective {ℓ : ℕ} (hℓ : ℓ.Prime) :
    Function.Injective (fun q : {u : ℕ // ¬ ℓ ∣ u} × ℕ => q.1.val * ℓ ^ q.2) := by
  rintro ⟨⟨u₁, hu₁⟩, r₁⟩ ⟨⟨u₂, hu₂⟩, r₂⟩ heq
  dsimp only at heq
  have hr : r₁ = r₂ := by
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have hpow : u₁ * ℓ ^ r₁ = (u₂ * ℓ ^ t * ℓ) * ℓ ^ r₁ := by
        calc
          u₁ * ℓ ^ r₁ = u₂ * ℓ ^ (r₁ + t + 1) := heq
          _ = (u₂ * ℓ ^ t * ℓ) * ℓ ^ r₁ := by ring
      have hu1_eq : u₁ = u₂ * ℓ ^ t * ℓ :=
        Nat.eq_of_mul_eq_mul_right (pow_pos hℓ.pos r₁) hpow
      exact (hu₁ ⟨u₂ * ℓ ^ t, by linear_combination hu1_eq⟩).elim
    · rfl
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hgt
      have hpow : (u₁ * ℓ ^ t * ℓ) * ℓ ^ r₂ = u₂ * ℓ ^ r₂ := by
        calc
          (u₁ * ℓ ^ t * ℓ) * ℓ ^ r₂ = u₁ * ℓ ^ (r₂ + t + 1) := by ring
          _ = u₂ * ℓ ^ r₂ := heq
      have hu2_eq : u₁ * ℓ ^ t * ℓ = u₂ :=
        Nat.eq_of_mul_eq_mul_right (pow_pos hℓ.pos r₂) hpow
      exact (hu₂ ⟨u₁ * ℓ ^ t, by linear_combination -hu2_eq⟩).elim
  subst hr
  have hu_eq : u₁ = u₂ := Nat.eq_of_mul_eq_mul_right (pow_pos hℓ.pos r₁) heq
  exact Prod.ext (Subtype.ext hu_eq) rfl

/-- Summability and closed-form reciprocal evaluation of the local Hecke prime-power series at
`z = χ ℓ * (ℓ : ℂ) ^ (-s)` on `((k : ℝ) + 1) / 2 < s.re`. -/
private theorem localHeckeSeries_summable_and_mul_eq_one {N d : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : ((k : ℝ) + 1) / 2 < s.re) :
    Summable
        (fun r : ℕ =>
          ‖f.eigenvalue ⟨ℓ ^ r, pow_pos hℓ.pos r⟩ * (χ ℓ * (ℓ : ℂ) ^ (-s)) ^ r‖) ∧
      (heckeEulerPoly f ℓ).eval (χ ℓ * (ℓ : ℂ) ^ (-s)) *
        (∑' r : ℕ,
          f.eigenvalue ⟨ℓ ^ r, pow_pos hℓ.pos r⟩ * (χ ℓ * (ℓ : ℂ) ^ (-s)) ^ r) = 1 := by
  obtain ⟨p, hp_val⟩ : ∃ p : ℕ+, (p : ℕ) = ℓ := ⟨⟨ℓ, hℓ.pos⟩, rfl⟩
  have hp_one : (⟨ℓ, hℓ.pos⟩ : ℕ+) = p := PNat.eq hp_val.symm
  let z : ℂ := χ ℓ * (ℓ : ℂ) ^ (-s)
  let g : ℕ → ℂ := fun r => f.eigenvalue (p ^ r) * z ^ r
  have hg_eq :
      (fun r : ℕ => f.eigenvalue ⟨ℓ ^ r, pow_pos hℓ.pos r⟩ * z ^ r) = g := by
    ext r
    exact congrArg (· * z ^ r)
      (congrArg f.eigenvalue (pnat_pow_of_eq hℓ.pos hp_val r))
  have hc₁ : (qExpansion 1 f.toCuspForm).coeff 1 ≠ 0 :=
    heckeEulerPoly_qExpansion_coeff_one_ne_zero f
  have hbase := CuspForm.LSeriesSummable_qExpansion_coeff f.toCuspForm hs
  rw [strictWidthInfty_Gamma1] at hbase
  have hpow_sum :
      Summable
        (fun r : ℕ =>
          ‖LSeries.term (fun n => (qExpansion 1 f.toCuspForm).coeff n) s (ℓ ^ r)‖) :=
    hbase.norm.comp_injective (Nat.pow_right_injective hℓ.two_le)
  have hcg_norm : Summable (fun r : ℕ => ‖(qExpansion 1 f.toCuspForm).coeff 1 * g r‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hpow_sum
    intro r
    have hcoeff :
        (qExpansion 1 f.toCuspForm).coeff 1 * f.eigenvalue (p ^ r) =
          (qExpansion 1 f.toCuspForm).coeff (ℓ ^ r) := by
      rw [← pnat_pow_of_eq hℓ.pos hp_val r, mul_comm]
      exact (f.qExpansion_coeff_eq_eigenvalue_mul_coeff_one
        ⟨ℓ ^ r, pow_pos hℓ.pos r⟩).symm
    have hterm :=
      TauCeti.LSeries.term_pow (a := fun n => (qExpansion 1 f.toCuspForm).coeff n)
        (s := s) ℓ hℓ.ne_zero r
    have hrew :
        (qExpansion 1 f.toCuspForm).coeff 1 * g r =
          (χ ℓ) ^ r *
            LSeries.term (fun n => (qExpansion 1 f.toCuspForm).coeff n) s (ℓ ^ r) := by
      dsimp only [g, z]
      rw [mul_pow, ← mul_assoc, hcoeff, hterm]
      ring
    rw [hrew, norm_mul, norm_pow]
    have hχr : ‖χ ℓ‖ ^ r ≤ 1 := pow_le_one₀ (norm_nonneg _) (χ.norm_le_one ℓ)
    exact mul_le_of_le_one_left (norm_nonneg _) hχr
  have hg_norm : Summable (fun r : ℕ => ‖g r‖) := by
    have hsc := hcg_norm.mul_left ‖((qExpansion 1 f.toCuspForm).coeff 1)⁻¹‖
    refine hsc.congr fun r => ?_
    rw [← norm_mul, inv_mul_cancel_left₀ hc₁]
  have hg_norm' :
      Summable (fun r : ℕ => ‖f.eigenvalue ⟨ℓ ^ r, pow_pos hℓ.pos r⟩ * z ^ r‖) :=
    hg_norm.congr fun r => congrArg norm (congrFun hg_eq.symm r)
  refine ⟨hg_norm', ?_⟩
  have htsum :
      (∑' r : ℕ, f.eigenvalue ⟨ℓ ^ r, pow_pos hℓ.pos r⟩ * z ^ r) = ∑' r : ℕ, g r :=
    congrArg tsum hg_eq
  refine Eq.trans (congrArg ((heckeEulerPoly f ℓ).eval z * ·) htsum) ?_
  have hg_hasSum : HasSum g (∑' r : ℕ, g r) := hg_norm.of_norm.hasSum
  have hp_prime : (p : ℕ).Prime := by
    rwa [hp_val]
  have hrec_g :
      ∀ r : ℕ,
        g (r + 2) =
          (f.eigenvalue p * z) * g (r + 1) -
            ((MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) ℓ *
                (ℓ : ℂ) ^ (k - 1) * z ^ 2) *
              g r := by
    intro r
    dsimp only [g]
    have hrec_p := f.eigenvalue_prime_pow_add_two hp_prime r
    rw [hp_val] at hrec_p
    rw [hrec_p]
    ring
  have key :=
    hg_hasSum.one_sub_add_mul_eq_of_linearRec₂
      (D := f.eigenvalue p * z)
      (S := (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) ℓ * (ℓ : ℂ) ^ (k - 1) * z ^ 2)
      hrec_g
  have hg0 : g 0 = 1 := by
    dsimp only [g]
    rw [pow_zero, f.eigenvalue_one, pow_zero, mul_one]
  have hg1 : g 1 = f.eigenvalue p * z := by
    dsimp only [g]
    rw [pow_one, pow_one]
  rw [hg0, hg1, mul_one, sub_self, add_zero] at key
  rw [heckeEulerPoly_eval_of_pos f hℓ.pos z, hp_one]
  exact key

/-- General Euler-factor removal identity (`thm:imprimitive-euler-removal`): for any prime `ℓ` not
dividing `m` (whether `ℓ` divides `N` or not) and any `s` in the half-plane of absolute convergence
`((k : ℝ) + 1) / 2 < s.re`, depleting the prime `ℓ` multiplies `imprimitiveTwistedLSeries` by
`(heckeEulerPoly f ℓ).eval (χ ℓ * (ℓ : ℂ) ^ (-s))`. -/
theorem imprimitiveTwistedLSeries_mul_prime_of_not_dvd {N d : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) {m ℓ : ℕ} (hℓ : ℓ.Prime) (hmℓ : ¬ ℓ ∣ m)
    (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : ((k : ℝ) + 1) / 2 < s.re) :
    imprimitiveTwistedLSeries f (m * ℓ) χ s =
      (heckeEulerPoly f ℓ).eval (χ ℓ * (ℓ : ℂ) ^ (-s)) *
        imprimitiveTwistedLSeries f m χ s := by
  let b : ℕ → ℂ := fun n =>
    if Nat.Coprime n m then χ n * (qExpansion 1 f.toCuspForm).coeff n else 0
  let b' : ℕ → ℂ := fun n =>
    if Nat.Coprime n (m * ℓ) then χ n * (qExpansion 1 f.toCuspForm).coeff n else 0
  let z : ℂ := χ ℓ * (ℓ : ℂ) ^ (-s)
  let g : ℕ → ℂ := fun r => f.eigenvalue ⟨ℓ ^ r, pow_pos hℓ.pos r⟩ * z ^ r
  obtain ⟨hg_norm, heval_mul⟩ := localHeckeSeries_summable_and_mul_eq_one f hℓ χ hs
  have hb'_sum : LSeriesSummable b' s := imprimitiveTwistedLSeries_summable f (m * ℓ) χ hs
  let ι₁ : {u : ℕ // ¬ ℓ ∣ u} × ℕ → ℕ × ℕ := fun q => (q.1.val, q.2)
  have hι₁ : Function.Injective ι₁ := by
    rintro ⟨u₁, r₁⟩ ⟨u₂, r₂⟩ h
    injection h with hu hr
    exact Prod.ext (Subtype.ext hu) hr
  let ι₂ : {u : ℕ // ¬ ℓ ∣ u} × ℕ → ℕ := fun q => q.1.val * ℓ ^ q.2
  have hι₂ : Function.Injective ι₂ := mul_prime_pow_injective hℓ
  have hterm_eq :
      ∀ q : {u : ℕ // ¬ ℓ ∣ u} × ℕ,
        LSeries.term b' s q.1.val * g q.2 = LSeries.term b s (ι₂ q) := by
    rintro ⟨⟨u, hu⟩, r⟩
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hu (dvd_zero ℓ)
    have hu_pos : 0 < u := Nat.pos_of_ne_zero hu0
    have hcop_uℓ : Nat.Coprime u ℓ := (hℓ.coprime_iff_not_dvd.mpr hu).symm
    have hcop_ℓm : Nat.Coprime ℓ m := hℓ.coprime_iff_not_dvd.mpr hmℓ
    have hcop_umℓ : Nat.Coprime u (m * ℓ) ↔ Nat.Coprime u m := by
      rw [Nat.coprime_mul_iff_right]
      exact and_iff_left hcop_uℓ
    have hcop_uℓr_m : Nat.Coprime (u * ℓ ^ r) m ↔ Nat.Coprime u m := by
      rw [Nat.coprime_mul_iff_left]
      exact and_iff_left (hcop_ℓm.pow_left r)
    have hb'_u : b' u = b u := by
      simp only [b', b, hcop_umℓ]
    have hprod_ne : u * ℓ ^ r ≠ 0 := mul_ne_zero hu0 (pow_ne_zero r hℓ.ne_zero)
    obtain ⟨u_pnat, hu_val⟩ : ∃ q : ℕ+, (q : ℕ) = u := ⟨⟨u, hu_pos⟩, rfl⟩
    obtain ⟨p_pow, hp_pow_val⟩ : ∃ q : ℕ+, (q : ℕ) = ℓ ^ r := ⟨⟨ℓ ^ r, pow_pos hℓ.pos r⟩, rfl⟩
    have hp_pow_eq : (⟨ℓ ^ r, pow_pos hℓ.pos r⟩ : ℕ+) = p_pow := PNat.eq hp_pow_val.symm
    have hb_mul :
        b (u * ℓ ^ r) = b u * ((χ ℓ) ^ r * f.eigenvalue p_pow) := by
      dsimp only [b]
      simp only [hcop_uℓr_m]
      split_ifs with hcum
      · have hχ_mul : χ (u * ℓ ^ r : ℕ) = χ u * (χ ℓ) ^ r := by
          push_cast
          rw [map_mul, map_pow]
        have hcop_up : Nat.Coprime u_pnat p_pow := by
          rw [hu_val, hp_pow_val]
          exact hcop_uℓ.pow_right r
        have hq_mul :
            (qExpansion 1 f.toCuspForm).coeff (u * ℓ ^ r) =
              (qExpansion 1 f.toCuspForm).coeff u * f.eigenvalue p_pow := by
          have h1 := f.qExpansion_coeff_eq_eigenvalue_mul_coeff_one (u_pnat * p_pow)
          have h2 := f.qExpansion_coeff_eq_eigenvalue_mul_coeff_one u_pnat
          have h3 := f.eigenvalue_mul hcop_up
          rw [PNat.mul_coe, hu_val, hp_pow_val] at h1
          rw [hu_val] at h2
          rw [h1, h3]
          linear_combination -f.eigenvalue p_pow * h2
        rw [hχ_mul, hq_mul]
        ring
      · simp
    have hpow_cpow : ((ℓ : ℂ) ^ (-s)) ^ r = ((ℓ ^ r : ℕ) : ℂ) ^ (-s) := by
      rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
    have hg_r : g r = f.eigenvalue p_pow * z ^ r :=
      congrArg (· * z ^ r) (congrArg f.eigenvalue hp_pow_eq)
    rw [hg_r, LSeries.term_of_ne_zero hu0, LSeries.term_of_ne_zero hprod_ne, hb'_u, hb_mul]
    dsimp only [z]
    rw [mul_pow, hpow_cpow, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Complex.cpow_neg,
      div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hprod : LSeries b' s * (∑' r : ℕ, g r) = LSeries b s := by
    have hmul_tsum := tsum_mul_tsum_of_summable_norm hb'_sum.norm hg_norm
    change (∑' u : ℕ, LSeries.term b' s u) * (∑' r : ℕ, g r) =
      ∑' p : ℕ × ℕ, LSeries.term b' s p.1 * g p.2 at hmul_tsum
    rw [LSeries, LSeries, hmul_tsum]
    let F : ℕ × ℕ → ℂ := fun p => LSeries.term b' s p.1 * g p.2
    have hleft :
        (∑' p : ℕ × ℕ, F p) =
          ∑' q : {u : ℕ // ¬ ℓ ∣ u} × ℕ, F (ι₁ q) := by
      symm
      refine Function.Injective.tsum_eq hι₁ ?_
      rintro ⟨u, r⟩ hne
      by_cases hu : ℓ ∣ u
      · exfalso
        apply hne
        have hnotcop : ¬ Nat.Coprime u (m * ℓ) := by
          rw [Nat.coprime_mul_iff_right]
          intro hpair
          have hcop_ℓu : Nat.Coprime ℓ u := hpair.2.symm
          exact (hℓ.coprime_iff_not_dvd.mp hcop_ℓu) hu
        have hb'0 : b' u = 0 := by
          simp [b', hnotcop]
        dsimp only [F]
        simp [LSeries.term_def, hb'0]
      · exact ⟨(⟨u, hu⟩, r), rfl⟩
    have hright :
        (∑' n : ℕ, LSeries.term b s n) =
          ∑' q : {u : ℕ // ¬ ℓ ∣ u} × ℕ, LSeries.term b s (ι₂ q) := by
      symm
      refine Function.Injective.tsum_eq hι₂ ?_
      intro n hne
      have hn0 : n ≠ 0 := by
        rintro rfl
        exact hne (by simp)
      obtain ⟨u, r, hu, rfl⟩ := exists_not_dvd_mul_prime_pow hℓ hn0
      exact ⟨(⟨u, hu⟩, r), rfl⟩
    change (∑' p : ℕ × ℕ, F p) = ∑' n : ℕ, LSeries.term b s n
    rw [hleft, hright]
    exact tsum_congr hterm_eq
  change LSeries b' s = (heckeEulerPoly f ℓ).eval z * LSeries b s
  calc
    LSeries b' s = LSeries b' s * ((heckeEulerPoly f ℓ).eval z * (∑' r : ℕ, g r)) := by
      rw [heval_mul, mul_one]
    _ = (heckeEulerPoly f ℓ).eval z * (LSeries b' s * (∑' r : ℕ, g r)) := by
      ring
    _ = (heckeEulerPoly f ℓ).eval z * LSeries b s := by
      rw [hprod]

/-- Unramified Euler-factor removal identity (`thm:imprimitive-euler-removal`, Kato 2004, §13–14):
for any prime `ℓ ∤ m * N` and any `s` with `((k : ℝ) + 1) / 2 < s.re`,
`L_{(mℓ)}(f, χ, s) = P_ℓ(f; χ(ℓ) ℓ^{-s}) · L_{(m)}(f, χ, s)`. -/
theorem imprimitiveTwistedLSeries_mul_prime {N d : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) {m ℓ : ℕ} (hℓ : ℓ.Prime) (hnotdvd : ¬ ℓ ∣ m * N)
    (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : ((k : ℝ) + 1) / 2 < s.re) :
    imprimitiveTwistedLSeries f (m * ℓ) χ s =
      (heckeEulerPoly f ℓ).eval (χ ℓ * (ℓ : ℂ) ^ (-s)) *
        imprimitiveTwistedLSeries f m χ s := by
  have hmℓ : ¬ ℓ ∣ m := fun hm => hnotdvd (dvd_mul_of_dvd_left hm N)
  exact imprimitiveTwistedLSeries_mul_prime_of_not_dvd f hℓ hmℓ χ hs

/-- Integer Tate-shift specialization (`thm:imprimitive-euler-removal`): at `s = (j : ℂ)` inside
the half-plane of absolute convergence `((k : ℝ) + 1) / 2 < (j : ℝ)` with `ℓ ∤ m * N`, removing
the Euler factor at `ℓ` multiplies `L_{(m)}(f, χ, j)` by `(twistedHeckePoly f j ℓ).eval (χ ℓ)`. -/
theorem imprimitiveTwistedLSeries_mul_prime_natCast {N d : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) {m ℓ : ℕ} (j : ℕ) (hℓ : ℓ.Prime)
    (hnotdvd : ¬ ℓ ∣ m * N) (χ : DirichletCharacter ℂ d)
    (hj : ((k : ℝ) + 1) / 2 < (j : ℝ)) :
    imprimitiveTwistedLSeries f (m * ℓ) χ (j : ℂ) =
      (twistedHeckePoly f j ℓ).eval (χ ℓ) *
        imprimitiveTwistedLSeries f m χ (j : ℂ) := by
  have hs : ((k : ℝ) + 1) / 2 < ((j : ℂ)).re := by
    simpa using hj
  rw [imprimitiveTwistedLSeries_mul_prime f hℓ hnotdvd χ hs, twistedHeckePoly_eval_cpow]

/-- A prime `p` not belonging to a finite set of primes `T` does not divide `∏ ℓ ∈ T, ℓ`. -/
private theorem prime_not_dvd_prod_of_notMem {p : ℕ} (hp : p.Prime) {T : Finset ℕ}
    (hT : ∀ ℓ ∈ T, ℓ.Prime) (hpT : p ∉ T) : ¬ p ∣ ∏ ℓ ∈ T, ℓ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty]
      exact hp.not_dvd_one
  | @insert q U hqU ih =>
      rw [Finset.prod_insert hqU]
      intro hdvd
      have hq : q.Prime := hT q (Finset.mem_insert_self q U)
      have hU : ∀ ℓ ∈ U, ℓ.Prime := fun ℓ hℓ => hT ℓ (Finset.mem_insert_of_mem hℓ)
      have hp_ne_q : p ≠ q := fun heq => hpT (heq ▸ Finset.mem_insert_self q U)
      have hpU : p ∉ U := fun hmem => hpT (Finset.mem_insert_of_mem hmem)
      rcases hp.dvd_mul.mp hdvd with hpq | hp_prod
      · exact hp_ne_q ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq)
      · exact ih hU hpU hp_prod

/-- For any finite set of primes `S`, depleting by `∏ ℓ ∈ S, ℓ` multiplies `L_{(1)}(f, χ, s)` by
`∏ ℓ ∈ S, P_ℓ(f; χ(ℓ) ℓ^{-s})` on `((k : ℝ) + 1) / 2 < s.re`. -/
private theorem imprimitiveTwistedLSeries_prod_primes {N d : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
    (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : ((k : ℝ) + 1) / 2 < s.re) :
    imprimitiveTwistedLSeries f (∏ ℓ ∈ S, ℓ) χ s =
      (∏ ℓ ∈ S, (heckeEulerPoly f ℓ).eval (χ ℓ * (ℓ : ℂ) ^ (-s))) *
        imprimitiveTwistedLSeries f 1 χ s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp
  | @insert p T hpT ih =>
      have hp : p.Prime := hS p (Finset.mem_insert_self p T)
      have hT : ∀ ℓ ∈ T, ℓ.Prime := fun ℓ hℓ => hS ℓ (Finset.mem_insert_of_mem hℓ)
      have hnotdvd : ¬ p ∣ ∏ ℓ ∈ T, ℓ := prime_not_dvd_prod_of_notMem hp hT hpT
      rw [Finset.prod_insert hpT, Finset.prod_insert hpT, mul_comm p (∏ ℓ ∈ T, ℓ),
        imprimitiveTwistedLSeries_mul_prime_of_not_dvd f hp hnotdvd χ hs, ih hT, mul_assoc]

/-- Finite prime-factor product formula (`thm:imprimitive-euler-removal`): for every nonzero
modulus `m ≠ 0` and `((k : ℝ) + 1) / 2 < s.re`, `L_{(m)}(f, χ, s)` equals the finite product of
`P_ℓ(f; χ(ℓ) ℓ^{-s})` over `ℓ ∈ m.primeFactors` times the undepleted series `L_{(1)}(f, χ, s)`. -/
theorem imprimitiveTwistedLSeries_eq_prod_primeFactors {N d : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) {m : ℕ} (hm : m ≠ 0)
    (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : ((k : ℝ) + 1) / 2 < s.re) :
    imprimitiveTwistedLSeries f m χ s =
      (∏ ℓ ∈ m.primeFactors, (heckeEulerPoly f ℓ).eval (χ ℓ * (ℓ : ℂ) ^ (-s))) *
        imprimitiveTwistedLSeries f 1 χ s := by
  have hrad :
      imprimitiveTwistedLSeries f m χ s =
        imprimitiveTwistedLSeries f (∏ ℓ ∈ m.primeFactors, ℓ) χ s := by
    dsimp only [imprimitiveTwistedLSeries]
    congr 1
    ext n
    have hcop : Nat.Coprime n m ↔ Nat.Coprime n (∏ ℓ ∈ m.primeFactors, ℓ) := by
      rw [Nat.coprime_prod_right_iff]
      constructor
      · intro hnm ℓ hℓmem
        obtain ⟨_, hℓdvd, _⟩ := Nat.mem_primeFactors.mp hℓmem
        exact hnm.coprime_dvd_right hℓdvd
      · intro hall
        refine Nat.coprime_of_dvd fun p hp hpn hpm => ?_
        have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩
        have hcp : Nat.Coprime n p := hall p hmem
        exact (hp.coprime_iff_not_dvd.mp hcp.symm) hpn
    simp [hcop]
  rw [hrad]
  exact imprimitiveTwistedLSeries_prod_primes f
    (fun ℓ hℓ => (Nat.mem_primeFactors.mp hℓ).1) χ hs

/-- Entire holomorphy of `twistedModularL` across the whole complex plane
(`thm:twisted-modular-l-continuation`). -/
theorem twistedModularL_differentiable {N d : ℕ} [NeZero N] [NeZero d] {k : ℤ} (hk : 0 < k)
    (f : HeckeRing.GL2.Eigenform N k) (χ : DirichletCharacter ℂ d) :
    Differentiable ℂ (twistedModularL hk f χ) :=
  CuspForm.differentiable_L hk _

/-- The `χ`-twisted Fourier coefficient sequence of a positive-weight full Hecke eigenform admits a
unique entire analytic continuation (`thm:twisted-modular-l-continuation`). -/
theorem twistedModularL_hasEntireExtension {N d : ℕ} [NeZero N] [NeZero d] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) (χ : DirichletCharacter ℂ d) :
    LSeries.HasEntireExtension
      (fun n : ℕ => χ n * (qExpansion 1 f.toCuspForm).coeff n) := by
  let F :=
    CuspForm.twist (⇑χ) (L := N * (d * d)) ⟨d, by ring⟩ (dvd_mul_left (d * d) N)
      f.toCuspForm
  have h := CuspForm.hasEntireExtension_qExpansion_coeff F
  rw [strictWidthInfty_Gamma1] at h
  have hfun :
      (fun n : ℕ => (qExpansion 1 F).coeff n) =
        fun n : ℕ => χ n * (qExpansion 1 f.toCuspForm).coeff n := by
    ext n
    exact CuspForm.qExpansion_twist_coeff (⇑χ) ⟨d, by ring⟩ (dvd_mul_left (d * d) N)
      f.toCuspForm n
  rwa [hfun] at h

/-- On the half-plane `(k : ℝ) / 2 + 1 < s.re`, the entire function `twistedModularL hk f χ` agrees
with the Dirichlet `L`-series of the twisted Fourier coefficients
(`thm:twisted-modular-l-continuation`). -/
theorem twistedModularL_eq_LSeries {N d : ℕ} [NeZero N] [NeZero d] {k : ℤ} (hk : 0 < k)
    (f : HeckeRing.GL2.Eigenform N k) (χ : DirichletCharacter ℂ d) {s : ℂ}
    (hs : (k : ℝ) / 2 + 1 < s.re) :
    twistedModularL hk f χ s =
      LSeries (fun n : ℕ => χ n * (qExpansion 1 f.toCuspForm).coeff n) s := by
  let F :=
    CuspForm.twist (⇑χ) (L := N * (d * d)) ⟨d, by ring⟩ (dvd_mul_left (d * d) N)
      f.toCuspForm
  have hL : LSeries (fun n : ℕ => (qExpansion 1 F).coeff n) s = ModularForm.L hk F s := by
    simpa using CuspForm.LSeries_qExpansion_coeff_eq hk F hs
  have hfun :
      (fun n : ℕ => (qExpansion 1 F).coeff n) =
        fun n : ℕ => χ n * (qExpansion 1 f.toCuspForm).coeff n := by
    ext n
    exact CuspForm.qExpansion_twist_coeff (⇑χ) ⟨d, by ring⟩ (dvd_mul_left (d * d) N)
      f.toCuspForm n
  rw [hfun] at hL
  exact hL.symm

/-- On `(k : ℝ) / 2 + 1 < s.re`, `twistedModularL hk f χ s` agrees with the undepleted series
`imprimitiveTwistedLSeries f 1 χ s` (`thm:twisted-modular-l-continuation`). -/
theorem twistedModularL_eq_imprimitiveTwistedLSeries_one {N d : ℕ} [NeZero N] [NeZero d]
    {k : ℤ} (hk : 0 < k) (f : HeckeRing.GL2.Eigenform N k) (χ : DirichletCharacter ℂ d)
    {s : ℂ} (hs : (k : ℝ) / 2 + 1 < s.re) :
    twistedModularL hk f χ s = imprimitiveTwistedLSeries f 1 χ s := by
  rw [imprimitiveTwistedLSeries_one, twistedModularL_eq_LSeries hk f χ hs]

/-- On `(k : ℝ) / 2 + 1 < s.re` and for `m ≠ 0`, `imprimitiveTwistedLSeries f m χ s` equals the
entire function `(∏ ℓ ∈ m.primeFactors, P_ℓ(f; χ(ℓ) ℓ^{-s})) · twistedModularL hk f χ s`
(`thm:twisted-modular-l-continuation`). -/
theorem imprimitiveTwistedLSeries_eq_prod_mul_twistedModularL {N d : ℕ} [NeZero N] [NeZero d]
    {k : ℤ} (hk : 0 < k) (f : HeckeRing.GL2.Eigenform N k) {m : ℕ} (hm : m ≠ 0)
    (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : (k : ℝ) / 2 + 1 < s.re) :
    imprimitiveTwistedLSeries f m χ s =
      (∏ ℓ ∈ m.primeFactors, (heckeEulerPoly f ℓ).eval (χ ℓ * (ℓ : ℂ) ^ (-s))) *
        twistedModularL hk f χ s := by
  have hs' : ((k : ℝ) + 1) / 2 < s.re := by linarith
  rw [imprimitiveTwistedLSeries_eq_prod_primeFactors f hm χ hs',
    twistedModularL_eq_imprimitiveTwistedLSeries_one hk f χ hs]

/-- Differentiability of a finite product of `ℂ`-differentiable scalar functions. -/
private theorem differentiable_finset_prod {S : Finset ℕ} {G : ℕ → ℂ → ℂ}
    (hG : ∀ ℓ ∈ S, Differentiable ℂ (G ℓ)) :
    Differentiable ℂ (fun s : ℂ => ∏ ℓ ∈ S, G ℓ s) := by
  induction S using Finset.cons_induction with
  | empty =>
      simp
  | cons a u ha ih =>
      have hstep :
          (fun s : ℂ => ∏ ℓ ∈ Finset.cons a u ha, G ℓ s) =
            fun s : ℂ => G a s * ∏ ℓ ∈ u, G ℓ s := by
        ext s
        exact Finset.prod_cons ha
      rw [hstep]
      exact (hG a (Finset.mem_cons_self a u)).mul
        (ih fun b hb => hG b (Finset.mem_cons_of_mem hb))

/-- Entire analytic continuation of the `m`-depleted `χ`-twisted coefficient sequence for every
`m : ℕ`, positive weight `hk : 0 < k`, and `[NeZero d]`
(`thm:twisted-modular-l-continuation`). -/
theorem imprimitiveTwistedLSeries_hasEntireExtension {N d : ℕ} [NeZero N] [NeZero d] {k : ℤ}
    (hk : 0 < k) (f : HeckeRing.GL2.Eigenform N k) (m : ℕ) (χ : DirichletCharacter ℂ d) :
    LSeries.HasEntireExtension
      (fun n : ℕ =>
        if Nat.Coprime n m then χ n * (qExpansion 1 f.toCuspForm).coeff n else 0) := by
  rcases eq_or_ne m 0 with rfl | hm
  · refine LSeries.hasEntireExtension_of_support_finite ?_
    refine (Set.finite_singleton 1).subset ?_
    intro n hn
    rw [Function.mem_support] at hn
    rw [Set.mem_singleton_iff]
    by_contra hn1
    have hnotcop : ¬ Nat.Coprime n 0 := by
      rwa [Nat.coprime_zero_right]
    exact hn (by simp [hnotcop])
  · have hfin :
        abscissaOfAbsConv
          (fun n : ℕ =>
            if Nat.Coprime n m then χ n * (qExpansion 1 f.toCuspForm).coeff n else 0) < ⊤ := by
      refine lt_of_le_of_lt
        (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
          (x := ((k : ℝ) + 1) / 2) ?_)
        (EReal.coe_lt_top _)
      intro y hy
      refine imprimitiveTwistedLSeries_summable f m χ ?_
      simpa using hy
    refine LSeries.HasEntireExtension.of_extension_of_eq_on_lt_re
      (F := fun s : ℂ =>
        (∏ ℓ ∈ m.primeFactors, (heckeEulerPoly f ℓ).eval (χ ℓ * (ℓ : ℂ) ^ (-s))) *
          twistedModularL hk f χ s)
      (c := (k : ℝ) / 2 + 1) hfin ?_ ?_
    · refine Differentiable.mul (differentiable_finset_prod ?_)
        (twistedModularL_differentiable hk f χ)
      intro ℓ hℓmem
      have hℓp : ℓ.Prime := (Nat.mem_primeFactors.mp hℓmem).1
      have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓp.ne_zero
      have hcpow : Differentiable ℂ (fun s : ℂ => (ℓ : ℂ) ^ (-s)) :=
        Differentiable.const_cpow differentiable_neg (Or.inl hℓ0)
      have harg : Differentiable ℂ (fun s : ℂ => χ ℓ * (ℓ : ℂ) ^ (-s)) :=
        hcpow.const_mul (χ ℓ)
      have heval_eq :
          (fun s : ℂ => (heckeEulerPoly f ℓ).eval (χ ℓ * (ℓ : ℂ) ^ (-s))) =
            fun s : ℂ =>
              1 - f.eigenvalue ⟨ℓ, hℓp.pos⟩ * (χ ℓ * (ℓ : ℂ) ^ (-s)) +
                (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) ℓ * (ℓ : ℂ) ^ (k - 1) *
                  (χ ℓ * (ℓ : ℂ) ^ (-s)) ^ 2 := by
        ext s
        exact heckeEulerPoly_eval_of_pos f hℓp.pos _
      rw [heval_eq]
      exact ((differentiable_const 1).sub (harg.const_mul _)).add
        ((harg.pow 2).const_mul _)
    · intro s hs
      exact (imprimitiveTwistedLSeries_eq_prod_mul_twistedModularL hk f hm χ hs).symm

/-! ### Section 4: Concrete Ramanujan Discriminant Witnesses and Sharpness -/

/-- Non-vanishing of `imprimitiveTwistedLSeries f 1 1 s` for a normalized full eigenform on
`((k : ℝ) + 1) / 2 < s.re`. -/
private theorem imprimitiveTwistedLSeries_one_triv_ne_zero {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k)
    {s : ℂ} (hs : ((k : ℝ) + 1) / 2 < s.re) :
    imprimitiveTwistedLSeries f 1 (1 : DirichletCharacter ℂ 1) s ≠ 0 := by
  rw [imprimitiveTwistedLSeries_one]
  have htriv :
      (fun n : ℕ =>
          (1 : DirichletCharacter ℂ 1) n * (qExpansion 1 f.toCuspForm).coeff n) =
        fun n : ℕ => (qExpansion 1 f.toCuspForm).coeff n := by
    ext n
    rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul]
  rw [htriv]
  exact f.LSeries_ne_zero_of_lt_re hs

/-- Explicit local Hecke Euler polynomial of Ramanujan's level-`1` weight-`12` discriminant
eigenform `Δ` at `ℓ = 2`: since `T_2 Δ = -24 Δ` and `2^{11} = 2048`,
`P_2(Δ; X) = 1 + 24 X + 2048 X^2` (`thm:ramanujan-discriminant-witnesses`,
`ex:ramanujan-discriminant-concrete`). -/
theorem heckeEulerPoly_discriminant_two :
    heckeEulerPoly TauCeti.discriminantEigenform 2 =
      1 + 24 * Polynomial.X + 2048 * Polynomial.X ^ 2 := by
  rw [heckeEulerPoly_of_pos TauCeti.discriminantEigenform (by omega : 0 < 2)]
  have heig :
      TauCeti.discriminantEigenform.eigenvalue ⟨2, by omega⟩ = -24 := by
    change TauCeti.discriminantEigenform.eigenvalue (2 : ℕ+) = -24
    rw [TauCeti.discriminantEigenform_eigenvalue_eq_qExpansion_coeff]
    exact TauCeti.ModularForm.discriminant_qExpansion_coeff_two
  have hχ :
      (MulChar.ofUnitHom TauCeti.discriminantEigenform.χ : DirichletCharacter ℂ 1)
        ((2 : ℕ) : ZMod 1) = 1 := by
    have hu : ((2 : ℕ) : ZMod 1) = ↑(1 : (ZMod 1)ˣ) := Subsingleton.elim _ _
    rw [hu, MulChar.ofUnitHom_coe, map_one, Units.val_one]
  rw [heig, hχ]
  have hc1 : Polynomial.C (-24 : ℂ) = -(24 : Polynomial ℂ) := by
    rw [Polynomial.C_neg, map_ofNat Polynomial.C 24]
  have hc2 : Polynomial.C ((1 : ℂ) * ((2 : ℕ) : ℂ) ^ ((12 : ℤ) - 1)) = (2048 : Polynomial ℂ) := by
    have hnum : (1 : ℂ) * ((2 : ℕ) : ℂ) ^ ((12 : ℤ) - 1) = 2048 := by norm_num
    rw [hnum]
    exact map_ofNat Polynomial.C 2048
  rw [hc1, hc2]
  ring

/-- Explicit local Hecke Euler polynomial of `Δ` at `ℓ = 3`: since `τ(3) = 252` and
`3^{11} = 177147`, `P_3(Δ; X) = 1 - 252 X + 177147 X^2`
(`thm:ramanujan-discriminant-witnesses`, `ex:ramanujan-discriminant-concrete`). -/
theorem heckeEulerPoly_discriminant_three :
    heckeEulerPoly TauCeti.discriminantEigenform 3 =
      1 - 252 * Polynomial.X + 177147 * Polynomial.X ^ 2 := by
  rw [heckeEulerPoly_of_pos TauCeti.discriminantEigenform (by omega : 0 < 3)]
  have heig :
      TauCeti.discriminantEigenform.eigenvalue ⟨3, by omega⟩ = 252 := by
    change TauCeti.discriminantEigenform.eigenvalue (3 : ℕ+) = 252
    rw [TauCeti.discriminantEigenform_eigenvalue_eq_qExpansion_coeff]
    exact TauCeti.ModularForm.discriminant_qExpansion_coeff_three
  have hχ :
      (MulChar.ofUnitHom TauCeti.discriminantEigenform.χ : DirichletCharacter ℂ 1)
        ((3 : ℕ) : ZMod 1) = 1 := by
    have hu : ((3 : ℕ) : ZMod 1) = ↑(1 : (ZMod 1)ˣ) := Subsingleton.elim _ _
    rw [hu, MulChar.ofUnitHom_coe, map_one, Units.val_one]
  rw [heig, hχ]
  have hc1 : Polynomial.C (252 : ℂ) = (252 : Polynomial ℂ) := map_ofNat Polynomial.C 252
  have hc2 :
      Polynomial.C ((1 : ℂ) * ((3 : ℕ) : ℂ) ^ ((12 : ℤ) - 1)) = (177147 : Polynomial ℂ) := by
    have hnum : (1 : ℂ) * ((3 : ℕ) : ℂ) ^ ((12 : ℤ) - 1) = 177147 := by norm_num
    rw [hnum]
    exact map_ofNat Polynomial.C 177147
  rw [hc1, hc2]

/-- Explicit Tate-shifted Hecke polynomial `P_2(Δ; 2^{-1} X) = 1 + 12 X + 512 X^2`
(`thm:ramanujan-discriminant-witnesses`, `ex:ramanujan-discriminant-concrete`). -/
theorem twistedHeckePoly_discriminant_one_two :
    twistedHeckePoly TauCeti.discriminantEigenform 1 2 =
      1 + 12 * Polynomial.X + 512 * Polynomial.X ^ 2 := by
  dsimp only [twistedHeckePoly]
  rw [heckeEulerPoly_discriminant_two]
  have h24 : (24 : Polynomial ℂ) = Polynomial.C 24 := (map_ofNat Polynomial.C 24).symm
  have h2048 : (2048 : Polynomial ℂ) = Polynomial.C 2048 := (map_ofNat Polynomial.C 2048).symm
  have h12 : (12 : Polynomial ℂ) = Polynomial.C 12 := (map_ofNat Polynomial.C 12).symm
  have h512 : (512 : Polynomial ℂ) = Polynomial.C 512 := (map_ofNat Polynomial.C 512).symm
  rw [h24, h2048, h12, h512]
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.one_comp,
    Polynomial.C_comp, Polynomial.X_comp, mul_pow, ← mul_assoc, ← Polynomial.C_pow,
    ← Polynomial.C_mul]
  have hc1 : (24 : ℂ) * (((2 : ℕ) : ℂ) ^ 1)⁻¹ = 12 := by norm_num
  have hc2 : (2048 : ℂ) * ((((2 : ℕ) : ℂ) ^ 1)⁻¹) ^ 2 = 512 := by norm_num
  rw [hc1, hc2]

/-- Concrete unconditional Producer 1 (`thm:ramanujan-discriminant-witnesses`): Ramanujan's
discriminant eigenform `Δ` with trivial Dirichlet character modulo `1` at primes `ℓ = 2, 3, 5`
and point `s = 12` simultaneously inhabits the `T_2 = -24` eigenrelation, formal power-series
invertibility, non-vanishing modular `L`-value, and sequential Euler-factor depletion across
moduli `1 → 2 → 6 → 30`. -/
private theorem imprimitiveTwistedLSeries_discriminant_trivial_witness :
    heckeTCuspNat 12 2 TauCeti.discriminantEigenform.toCuspForm =
        (-24 : ℂ) • TauCeti.discriminantEigenform.toCuspForm ∧
      ((heckeEulerPoly TauCeti.discriminantEigenform 5 : Polynomial ℂ) : PowerSeries ℂ) *
          PowerSeries.mk
            (fun r : ℕ =>
              TauCeti.discriminantEigenform.eigenvalue
                ⟨5 ^ r, pow_pos Nat.prime_five.pos r⟩) = 1 ∧
      twistedModularL (by omega : (0 : ℤ) < 12) TauCeti.discriminantEigenform
          (1 : DirichletCharacter ℂ 1) 12 ≠ 0 ∧
      imprimitiveTwistedLSeries TauCeti.discriminantEigenform 30
          (1 : DirichletCharacter ℂ 1) 12 =
        (twistedHeckePoly TauCeti.discriminantEigenform 12 5).eval 1 *
          ((twistedHeckePoly TauCeti.discriminantEigenform 12 3).eval 1 *
            ((twistedHeckePoly TauCeti.discriminantEigenform 12 2).eval 1 *
              twistedModularL (by omega : (0 : ℤ) < 12) TauCeti.discriminantEigenform
                (1 : DirichletCharacter ℂ 1) 12)) := by
  refine ⟨TauCeti.heckeTCuspNat_discriminant_two, ?_, ?_, ?_⟩
  · exact heckeEulerPoly_mul_powerSeries_eq_one TauCeti.discriminantEigenform Nat.prime_five
  · have hmod :=
      twistedModularL_eq_imprimitiveTwistedLSeries_one (by omega : (0 : ℤ) < 12)
        TauCeti.discriminantEigenform (1 : DirichletCharacter ℂ 1) (s := 12) (by norm_num)
    rw [hmod]
    exact imprimitiveTwistedLSeries_one_triv_ne_zero TauCeti.discriminantEigenform
      (s := 12) (by norm_num)
  · have h30 :=
      imprimitiveTwistedLSeries_mul_prime_natCast TauCeti.discriminantEigenform 12
        Nat.prime_five (by omega : ¬ 5 ∣ 6 * 1) (1 : DirichletCharacter ℂ 1) (by norm_num)
    have h6 :=
      imprimitiveTwistedLSeries_mul_prime_natCast TauCeti.discriminantEigenform 12
        Nat.prime_three (by omega : ¬ 3 ∣ 2 * 1) (1 : DirichletCharacter ℂ 1) (by norm_num)
    have h2 :=
      imprimitiveTwistedLSeries_mul_prime_natCast TauCeti.discriminantEigenform 12
        Nat.prime_two (by omega : ¬ 2 ∣ 1 * 1) (1 : DirichletCharacter ℂ 1) (by norm_num)
    have hmod :=
      twistedModularL_eq_imprimitiveTwistedLSeries_one (by omega : (0 : ℤ) < 12)
        TauCeti.discriminantEigenform (1 : DirichletCharacter ℂ 1) (s := (12 : ℕ)) (by norm_num)
    have hc5 : (1 : DirichletCharacter ℂ 1) (5 : ZMod 1) = 1 :=
      MulChar.one_apply (isUnit_of_subsingleton _)
    have hc3 : (1 : DirichletCharacter ℂ 1) (3 : ZMod 1) = 1 :=
      MulChar.one_apply (isUnit_of_subsingleton _)
    have hc2 : (1 : DirichletCharacter ℂ 1) (2 : ZMod 1) = 1 :=
      MulChar.one_apply (isUnit_of_subsingleton _)
    change imprimitiveTwistedLSeries _ 30 _ _ = _ at h30
    change imprimitiveTwistedLSeries _ 6 _ _ = _ at h6
    change imprimitiveTwistedLSeries _ 2 _ _ = _ at h2
    simp only [Nat.cast_ofNat] at h30 h6 h2 hmod
    rw [h30, h6, h2, ← hmod, hc5, hc3, hc2]

/-- The unique non-trivial quadratic Dirichlet character modulo `3` with values in `ℂ`, sending
`1 ↦ 1`, `2 ↦ -1`, and `0 ↦ 0` (`thm:ramanujan-discriminant-witnesses`). -/
@[expose] noncomputable def heckeEulerPolyQuadCharModThree : DirichletCharacter ℂ 3 :=
  (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

/-- Explicit values of `heckeEulerPolyQuadCharModThree` at `1, 2, 3, 5`
(`thm:ramanujan-discriminant-witnesses`). -/
theorem heckeEulerPolyQuadCharModThree_values :
    heckeEulerPolyQuadCharModThree 1 = 1 ∧
      heckeEulerPolyQuadCharModThree 2 = -1 ∧
      heckeEulerPolyQuadCharModThree 3 = 0 ∧
      heckeEulerPolyQuadCharModThree 5 = -1 := by
  have h1 : quadraticChar (ZMod 3) 1 = 1 := map_one _
  have h2 : quadraticChar (ZMod 3) 2 = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare]
    rintro ⟨x, hx⟩
    fin_cases x
    · exact absurd (show (2 : ℕ) = 0 from congrArg ZMod.val hx) (by omega)
    · exact absurd (show (2 : ℕ) = 1 from congrArg ZMod.val hx) (by omega)
    · exact absurd (show (2 : ℕ) = 1 from congrArg ZMod.val hx) (by omega)
  have h3 : quadraticChar (ZMod 3) 3 = 0 := by
    have hz : (3 : ZMod 3) = 0 := rfl
    rw [hz, quadraticChar_zero]
  have h5 : quadraticChar (ZMod 3) 5 = -1 := by
    have hz : (5 : ZMod 3) = 2 := rfl
    rw [hz, h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((quadraticChar (ZMod 3) 1 : ℤ) : ℂ) = 1
    rw [h1, Int.cast_one]
  · change ((quadraticChar (ZMod 3) 2 : ℤ) : ℂ) = -1
    rw [h2, Int.cast_neg, Int.cast_one]
  · change ((quadraticChar (ZMod 3) 3 : ℤ) : ℂ) = 0
    rw [h3, Int.cast_zero]
  · change ((quadraticChar (ZMod 3) 5 : ℤ) : ℂ) = -1
    rw [h5, Int.cast_neg, Int.cast_one]

/-- Concrete unconditional Producer 2 (`thm:ramanujan-discriminant-witnesses`): twisting Ramanujan's
`Δ` by the non-trivial quadratic Dirichlet character `heckeEulerPolyQuadCharModThree` modulo `3`
produces a non-zero entire twisted `L`-function satisfying the quadratic-character Euler-factor
depletion laws at `ℓ = 2`, `ℓ = 3`, and `ℓ = 5`. -/
private theorem imprimitiveTwistedLSeries_discriminant_quadratic_witness :
    heckeEulerPolyQuadCharModThree ≠ 1 ∧
      twistedModularL (by omega : (0 : ℤ) < 12) TauCeti.discriminantEigenform
          heckeEulerPolyQuadCharModThree ≠ 0 ∧
      imprimitiveTwistedLSeries TauCeti.discriminantEigenform 3
          heckeEulerPolyQuadCharModThree 12 =
        twistedModularL (by omega : (0 : ℤ) < 12) TauCeti.discriminantEigenform
          heckeEulerPolyQuadCharModThree 12 ∧
      imprimitiveTwistedLSeries TauCeti.discriminantEigenform 30
          heckeEulerPolyQuadCharModThree 12 =
        (twistedHeckePoly TauCeti.discriminantEigenform 12 5).eval (-1) *
          ((twistedHeckePoly TauCeti.discriminantEigenform 12 2).eval (-1) *
            twistedModularL (by omega : (0 : ℤ) < 12) TauCeti.discriminantEigenform
              heckeEulerPolyQuadCharModThree 12) := by
  obtain ⟨hv1, hv2, hv3, hv5⟩ := heckeEulerPolyQuadCharModThree_values
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have h2one : (1 : DirichletCharacter ℂ 3) 2 = 1 := by
      have hu : IsUnit (2 : ZMod 3) := isUnit_iff_exists_inv.mpr ⟨2, rfl⟩
      exact MulChar.one_apply hu
    rw [heq, h2one] at hv2
    norm_num at hv2
  · let F :=
      CuspForm.twist (⇑heckeEulerPolyQuadCharModThree) (L := 1 * (3 * 3)) ⟨3, by ring⟩
        (dvd_mul_left (3 * 3) 1) TauCeti.discriminantEigenform.toCuspForm
    refine CuspForm.L_ne_zero_of_qExpansion_coeff_ne_zero F (by omega : (0 : ℤ) < 12)
      (n := 1) ?_
    rw [strictWidthInfty_Gamma1,
      CuspForm.qExpansion_twist_coeff (⇑heckeEulerPolyQuadCharModThree) ⟨3, by ring⟩
        (dvd_mul_left (3 * 3) 1) TauCeti.discriminantEigenform.toCuspForm 1]
    have hτ1 : (qExpansion 1 TauCeti.discriminantEigenform.toCuspForm).coeff 1 = 1 := by
      simpa using ModularForm.discriminant_qExpansion_coeff_one
    rw [Nat.cast_one, hv1, hτ1, mul_one]
    exact one_ne_zero
  · have h3 :=
      imprimitiveTwistedLSeries_mul_prime_natCast TauCeti.discriminantEigenform 12
        Nat.prime_three (by omega : ¬ 3 ∣ 1 * 1) heckeEulerPolyQuadCharModThree (by norm_num)
    have hmod :=
      twistedModularL_eq_imprimitiveTwistedLSeries_one (by omega : (0 : ℤ) < 12)
        TauCeti.discriminantEigenform heckeEulerPolyQuadCharModThree (s := (12 : ℕ)) (by norm_num)
    change imprimitiveTwistedLSeries _ 3 _ _ = _ at h3
    simp only [Nat.cast_ofNat] at h3 hmod
    rw [h3, hv3, twistedHeckePoly_eval, mul_zero, heckeEulerPoly_eval_zero, one_mul, ← hmod]
  · have h30 :=
      imprimitiveTwistedLSeries_mul_prime_natCast TauCeti.discriminantEigenform 12
        Nat.prime_five (by omega : ¬ 5 ∣ 6 * 1) heckeEulerPolyQuadCharModThree (by norm_num)
    have h6 :=
      imprimitiveTwistedLSeries_mul_prime_natCast TauCeti.discriminantEigenform 12
        Nat.prime_three (by omega : ¬ 3 ∣ 2 * 1) heckeEulerPolyQuadCharModThree (by norm_num)
    have h2 :=
      imprimitiveTwistedLSeries_mul_prime_natCast TauCeti.discriminantEigenform 12
        Nat.prime_two (by omega : ¬ 2 ∣ 1 * 1) heckeEulerPolyQuadCharModThree (by norm_num)
    have hmod :=
      twistedModularL_eq_imprimitiveTwistedLSeries_one (by omega : (0 : ℤ) < 12)
        TauCeti.discriminantEigenform heckeEulerPolyQuadCharModThree (s := (12 : ℕ)) (by norm_num)
    change imprimitiveTwistedLSeries _ 30 _ _ = _ at h30
    change imprimitiveTwistedLSeries _ 6 _ _ = _ at h6
    change imprimitiveTwistedLSeries _ 2 _ _ = _ at h2
    simp only [Nat.cast_ofNat] at h30 h6 h2 hmod
    rw [h30, h6, h2, hv5, hv3, hv2,
      twistedHeckePoly_eval TauCeti.discriminantEigenform 12 3 0, mul_zero,
      heckeEulerPoly_eval_zero, one_mul, ← hmod]

/-- Concrete unconditional Producer 3 (`thm:ramanujan-discriminant-witnesses`): the `2`-depleted
discriminant `Δ ⊗ 1_{mod 2}` bundled as a normalized full Hecke eigenform of ramified level `N = 4`
and weight `12`, with bad-prime eigenvalue `a_2 = 0` (`2 ∣ 4`) and odd-prime eigenvalues `τ(p)`. -/
@[expose]
noncomputable def heckeEulerPolyTwoDepletedDiscriminant : HeckeRing.GL2.Eigenform 4 12 := by
  let ψ₀ : DirichletCharacter ℂ 2 := 1
  let F : CuspForm ((Gamma1 4).map (mapGL ℝ)) 12 :=
    CuspForm.twist (⇑ψ₀) (L := 4) ⟨2, by ring⟩ (by omega : 2 * 2 ∣ 4)
      TauCeti.discriminantEigenform.toCuspForm
  let χ₄ :=
    TauCeti.discriminantEigenform.χ.comp (ZMod.unitsMap (by omega : 1 ∣ 4)) *
      (ψ₀.toUnitHom.comp (ZMod.unitsMap (by omega : 2 ∣ 4))) ^ 2
  have hmem : F ∈ cuspFormCharSpace 12 χ₄ :=
    CuspForm.twist_mem_cuspFormCharSpace ψ₀ ⟨2, by ring⟩ (by omega : 2 * 2 ∣ 4)
      TauCeti.discriminantEigenform.mem_charSpace
  have hcoeff1 : (qExpansion 1 F).coeff 1 = 1 := by
    rw [CuspForm.qExpansion_twist_coeff (⇑ψ₀) ⟨2, by ring⟩ (by omega : 2 * 2 ∣ 4)
      TauCeti.discriminantEigenform.toCuspForm 1]
    have hψ1 : ψ₀ 1 = 1 := by simp [ψ₀]
    have hτ1 : (qExpansion 1 TauCeti.discriminantEigenform.toCuspForm).coeff 1 = 1 := by
      simpa using ModularForm.discriminant_qExpansion_coeff_one
    rw [Nat.cast_one, hψ1, hτ1, mul_one]
  have hne : F ≠ 0 := by
    intro h0
    rw [h0, FunLike.coe_zero, qExpansion_zero, map_zero] at hcoeff1
    exact zero_ne_one hcoeff1
  refine HeckeRing.GL2.Eigenform.ofForallPrime hmem hne ?_
  intro p hp
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨0, Subtype.ext ?_⟩
    rw [coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 12 χ₄ Nat.prime_two ⟨F, hmem⟩]
    change heckeTCuspNat 12 2 F = (0 : ℂ) • F
    rw [← heckeUCuspNat_eq_heckeTCuspNat 12 Nat.prime_two (by omega : 2 ∣ 4),
      heckeUCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul 12 Nat.prime_two
        (by omega : 2 ∣ 4) 0]
    intro m
    rw [zero_mul, CuspForm.qExpansion_twist_coeff (⇑ψ₀) ⟨2, by ring⟩ (by omega : 2 * 2 ∣ 4)
      TauCeti.discriminantEigenform.toCuspForm (2 * m)]
    have hnonunit : ¬ IsUnit (((2 * m : ℕ) : ZMod 2)) := by
      rw [Nat.cast_mul]
      have hz2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
      rw [hz2, zero_mul]
      exact not_isUnit_zero
    rw [ψ₀.map_nonunit hnonunit, zero_mul]
  · have hp4 : p.Coprime 4 := by
      have hp_not_dvd : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      have hcop2 : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr hp_not_dvd
      simpa using hcop2.mul_right hcop2
    refine ⟨ψ₀ p * TauCeti.discriminantEigenform.eigenvalue ⟨p, hp.pos⟩, Subtype.ext ?_⟩
    rw [coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 12 χ₄ hp ⟨F, hmem⟩]
    exact CuspForm.heckeTCuspNat_twist_eq_smul ψ₀ ⟨2, by ring⟩ (by omega : 2 * 2 ∣ 4)
      TauCeti.discriminantEigenform.mem_charSpace hp hp4
      (TauCeti.discriminantEigenform.heckeTCuspNat_eq_eigenvalue_smul hp)

/-- At the ramified prime `2 ∣ 4`, `heckeEulerPolyTwoDepletedDiscriminant` has first Fourier
coefficient `1`, eigenvalue `0` at `2`, and constant Hecke Euler polynomial `P_2 = 1`
(`thm:ramanujan-discriminant-witnesses`). -/
theorem heckeEulerPoly_twoDepletedDiscriminant_two :
    (qExpansion 1 heckeEulerPolyTwoDepletedDiscriminant.toCuspForm).coeff 1 = 1 ∧
      heckeEulerPolyTwoDepletedDiscriminant.eigenvalue ⟨2, by omega⟩ = 0 ∧
      heckeEulerPoly heckeEulerPolyTwoDepletedDiscriminant 2 = 1 := by
  have h1 : (qExpansion 1 heckeEulerPolyTwoDepletedDiscriminant.toCuspForm).coeff 1 = 1 := by
    dsimp only [heckeEulerPolyTwoDepletedDiscriminant]
    rw [Eigenform.ofForallPrime_toCuspForm,
      CuspForm.qExpansion_twist_coeff (⇑(1 : DirichletCharacter ℂ 2)) ⟨2, by ring⟩
        (by omega : 2 * 2 ∣ 4) TauCeti.discriminantEigenform.toCuspForm 1,
      TauCeti.coe_discriminantEigenform, Nat.cast_one, map_one,
      ModularForm.discriminant_qExpansion_coeff_one, mul_one]
  have h2coeff : (qExpansion 1 heckeEulerPolyTwoDepletedDiscriminant.toCuspForm).coeff 2 = 0 := by
    dsimp only [heckeEulerPolyTwoDepletedDiscriminant]
    rw [Eigenform.ofForallPrime_toCuspForm,
      CuspForm.qExpansion_twist_coeff (⇑(1 : DirichletCharacter ℂ 2)) ⟨2, by ring⟩
        (by omega : 2 * 2 ∣ 4) TauCeti.discriminantEigenform.toCuspForm 2]
    have hnonunit : ¬ IsUnit (((2 : ℕ) : ZMod 2)) := by
      have hz2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
      rw [hz2]
      exact not_isUnit_zero
    rw [(1 : DirichletCharacter ℂ 2).map_nonunit hnonunit, zero_mul]
  have heig2 : heckeEulerPolyTwoDepletedDiscriminant.eigenvalue ⟨2, by omega⟩ = 0 := by
    rw [← heckeEulerPolyTwoDepletedDiscriminant.qExpansion_coeff_eq_eigenvalue h1
      ⟨2, by omega⟩]
    exact h2coeff
  refine ⟨h1, heig2, ?_⟩
  rw [heckeEulerPoly_of_dvd_level heckeEulerPolyTwoDepletedDiscriminant Nat.prime_two
    (by omega : 2 ∣ 4), heig2]
  simp

/-- When a prime `ℓ` already divides the depletion modulus `m`, multiplying `m` by `ℓ` leaves
`imprimitiveTwistedLSeries` unchanged (`prop:imprimitive-euler-sharpness`). -/
theorem imprimitiveTwistedLSeries_mul_prime_of_dvd {N d : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Eigenform N k) {m ℓ : ℕ} (hdvd : ℓ ∣ m)
    (χ : DirichletCharacter ℂ d) (s : ℂ) :
    imprimitiveTwistedLSeries f (m * ℓ) χ s = imprimitiveTwistedLSeries f m χ s := by
  dsimp only [imprimitiveTwistedLSeries]
  congr 1
  ext n
  have hcop : Nat.Coprime n (m * ℓ) ↔ Nat.Coprime n m := by
    rw [Nat.coprime_mul_iff_right]
    exact and_iff_left_of_imp fun hnm => hnm.coprime_dvd_right hdvd
  simp [hcop]

/-- Sharpness of `ℓ ∤ m` in Euler-factor removal (`prop:imprimitive-euler-sharpness`): at `m = 2`,
`ℓ = 2` (`2 ∣ 2`) on Ramanujan's `Δ` with `χ = 1` and `s = 12`, `L_{(4)}(Δ, 1, 12)` does NOT equal
`P_2(Δ; 2^{-12}) · L_{(2)}(Δ, 1, 12)`. -/
theorem imprimitiveTwistedLSeries_depleted_prime_sharpness :
    imprimitiveTwistedLSeries TauCeti.discriminantEigenform (2 * 2)
        (1 : DirichletCharacter ℂ 1) 12 ≠
      (heckeEulerPoly TauCeti.discriminantEigenform 2).eval
          ((1 : DirichletCharacter ℂ 1) 2 * (2 : ℂ) ^ (-(12 : ℂ))) *
        imprimitiveTwistedLSeries TauCeti.discriminantEigenform 2
          (1 : DirichletCharacter ℂ 1) 12 := by
  intro hbad
  have hidem :=
    imprimitiveTwistedLSeries_mul_prime_of_dvd TauCeti.discriminantEigenform (dvd_refl 2)
      (1 : DirichletCharacter ℂ 1) 12
  have hrem :=
    imprimitiveTwistedLSeries_mul_prime TauCeti.discriminantEigenform Nat.prime_two
      (by omega : ¬ 2 ∣ 1 * 1) (1 : DirichletCharacter ℂ 1) (s := 12) (by norm_num)
  change imprimitiveTwistedLSeries TauCeti.discriminantEigenform 2 _ 12 = _ at hrem
  simp only [Nat.cast_ofNat] at hrem
  have hc2 : (1 : DirichletCharacter ℂ 1) (2 : ZMod 1) = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  have hcpow : (2 : ℂ) ^ (-(12 : ℂ)) = ((4096 : ℂ))⁻¹ := by
    rw [Complex.cpow_neg]
    have hnat : (2 : ℂ) ^ (12 : ℂ) = (2 : ℂ) ^ (12 : ℕ) := Complex.cpow_natCast 2 12
    rw [hnat]
    norm_num
  have heval :
      (heckeEulerPoly TauCeti.discriminantEigenform 2).eval
          ((1 : DirichletCharacter ℂ 1) 2 * (2 : ℂ) ^ (-(12 : ℂ))) =
        (8241 / 8192 : ℂ) := by
    rw [heckeEulerPoly_discriminant_two, hc2, one_mul, hcpow]
    norm_num [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
  have hL1_ne :=
    imprimitiveTwistedLSeries_one_triv_ne_zero TauCeti.discriminantEigenform
      (s := 12) (by norm_num)
  rw [hidem, hrem, heval] at hbad
  apply hL1_ne
  linear_combination (-8192 / 49 : ℂ) * (8192 / 8241 : ℂ) * hbad

/-- Sharpness at a ramified prime `ℓ ∣ N` (`prop:imprimitive-euler-sharpness`): for the level-`4`
weight-`12` eigenform `heckeEulerPolyTwoDepletedDiscriminant` at `ℓ = 2` (`2 ∣ 4`), inserting the
unramified quadratic term `2^{12 - 1} X^2` naively into the Euler factor violates the depletion
identity at `s = 12`. -/
theorem imprimitiveTwistedLSeries_bad_prime_naive_sharpness :
    imprimitiveTwistedLSeries heckeEulerPolyTwoDepletedDiscriminant (1 * 2)
        (1 : DirichletCharacter ℂ 1) 12 ≠
      (1 -
          heckeEulerPolyTwoDepletedDiscriminant.eigenvalue ⟨2, by omega⟩ *
            (2 : ℂ) ^ (-(12 : ℂ)) +
          (2 : ℂ) ^ (11 : ℕ) * ((2 : ℂ) ^ (-(12 : ℂ))) ^ 2) *
        imprimitiveTwistedLSeries heckeEulerPolyTwoDepletedDiscriminant 1
          (1 : DirichletCharacter ℂ 1) 12 := by
  obtain ⟨_, heig2, hpoly2⟩ := heckeEulerPoly_twoDepletedDiscriminant_two
  intro hnaive
  have htrue :=
    imprimitiveTwistedLSeries_mul_prime_of_not_dvd heckeEulerPolyTwoDepletedDiscriminant
      Nat.prime_two (by omega : ¬ 2 ∣ 1) (1 : DirichletCharacter ℂ 1) (s := 12) (by norm_num)
  rw [hpoly2, Polynomial.eval_one, one_mul] at htrue
  have hcpow : (2 : ℂ) ^ (-(12 : ℂ)) = ((4096 : ℂ))⁻¹ := by
    rw [Complex.cpow_neg]
    have hnat : (2 : ℂ) ^ (12 : ℂ) = (2 : ℂ) ^ (12 : ℕ) := Complex.cpow_natCast 2 12
    rw [hnat]
    norm_num
  have hL1_ne :=
    imprimitiveTwistedLSeries_one_triv_ne_zero heckeEulerPolyTwoDepletedDiscriminant
      (s := 12) (by norm_num)
  rw [htrue, heig2, zero_mul, sub_zero, hcpow] at hnaive
  apply hL1_ne
  linear_combination (-8192 : ℂ) * hnaive

end PaperLib.NumberTheory.Iwasawa.KatoSelmer

end
