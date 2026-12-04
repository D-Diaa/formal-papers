/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import TauCeti.NumberTheory.ModularForms.LFunction.EulerProduct
public import TauCeti.NumberTheory.ModularForms.LFunction.Period
public import TauCeti.NumberTheory.ModularForms.LevelOne.DiscriminantEigenform
public import TauCeti.NumberTheory.ModularForms.LevelOne.LFunction
public import TauCeti.NumberTheory.ModularForms.Twist.Basic

/-!
# Birch Modular Symbols, Shimura Periods, and Rohrlich Galois Orbits

This module develops the analytic-to-algebraic bridge between modular geodesic period integrals,
Gauss-sum-normalized twisted critical $L$-values, Shimura's Galois-equivariant modular symbols,
and D. E. Rohrlich's Galois-orbit lower bound for primitive cyclotomic twists of conductor $p^n$.

## Main definitions and results

* `NumberTheory.Iwasawa.KatoSelmer.twistLevel`,
  `NumberTheory.Iwasawa.KatoSelmer.twistedCuspForm`,
  `NumberTheory.Iwasawa.KatoSelmer.criticalTwistPeriod`,
  `NumberTheory.Iwasawa.KatoSelmer.criticalGammaFactor`:
  canonical $\Gamma_1(N m^2)$ character twists and geodesic cusp integrals
  $\int_0^{i\infty} (f \otimes \chi)(\tau)\,\tau^{j-1}\,d\tau$.
* `NumberTheory.Iwasawa.KatoSelmer.birchModular_criticalTwistPeriod_eq_L`,
  `NumberTheory.Iwasawa.KatoSelmer.birchModular_criticalTwistPeriod_eq_zero_iff`:
  exact period-to-$L$-value identity with archimedean factor $\Gamma(j)/(-2\pi i)^j \neq 0$.
* `NumberTheory.Iwasawa.KatoSelmer.birchModular_gaussSum_mul_inv_eq_card`,
  `NumberTheory.Iwasawa.KatoSelmer.birchModular_gaussSum_ne_zero`,
  `NumberTheory.Iwasawa.KatoSelmer.birchModular_gaussSum_stdAddChar_ne_zero`,
  `NumberTheory.Iwasawa.KatoSelmer.birchModular_twistedCuspForm_primitive_apply`:
  composite-modulus primitive Gauss-sum norm identity, nonvanishing, and Birch's translate formula.
* `NumberTheory.Iwasawa.KatoSelmer.shimuraSignPeriod`,
  `NumberTheory.Iwasawa.KatoSelmer.algebraicTwistedLValue`,
  `NumberTheory.Iwasawa.KatoSelmer.birchModular_algebraicTwistedLValue_eq_zero_iff`:
  Shimura's sign-period and Gauss-sum normalization preserving critical $L$-value nonvanishing.
* `NumberTheory.Iwasawa.KatoSelmer.ShimuraModularSymbol`,
  `NumberTheory.Iwasawa.KatoSelmer.ShimuraPeriodDatum`,
  `NumberTheory.Iwasawa.KatoSelmer.rohrlichGaloisOrbit`,
  `NumberTheory.Iwasawa.KatoSelmer.rohrlichOrbit_algSymbol_eq_zero_iff`:
  conclusion-free Shimura period data and $\mathrm{Gal}(\overline{\mathbb{Q}}/K_f)$ zero-invariance.
* `NumberTheory.Iwasawa.KatoSelmer.primitivePrimePowerChars`,
  `NumberTheory.Iwasawa.KatoSelmer.card_primitivePrimePowerChars`,
  `NumberTheory.Iwasawa.KatoSelmer.rohrlichGaloisOrbitLowerBound`,
  `NumberTheory.Iwasawa.KatoSelmer.rohrlichOrbit_algSymbol_ne_zero_of_bound`,
  `NumberTheory.Iwasawa.KatoSelmer.rohrlichOrbit_twistedL_ne_zero_of_bound`:
  exact primitive character count $\varphi(p^n) - \varphi(p^{n-1}) = p^{n-2}(p - 1)^2$,
  Rohrlich's orbit bound $\varphi(p^{n-1}) / [K_f : \mathbb{Q}]$, and eventual nonvanishing.
* `NumberTheory.Iwasawa.KatoSelmer.discriminantShimuraDatum`,
  `NumberTheory.Iwasawa.KatoSelmer.quadraticShimuraDatum`,
  `NumberTheory.Iwasawa.KatoSelmer.cyclotomicPrimePowerTower`,
  `NumberTheory.Iwasawa.KatoSelmer.rohrlichSharpness_singleton_orbit`,
  `NumberTheory.Iwasawa.KatoSelmer.rohrlichSharpness_uniform_threshold_fails`:
  unconditional $d = 1$ ($\Delta$ at $j = 11$) and $d = 2$ ($\mathbb{Q}(\zeta_4)$) producers,
  plus sharpness of finite Hecke field degree over $K_\infty = \mathbb{Q}(\mu_{p^\infty})$.

## References

* D. E. Rohrlich, *On $L$-functions of elliptic curves and cyclotomic towers*,
  Invent. Math. **75** (1984), 409–423, §§1–2.
* G. Shimura, *The special values of the zeta functions associated with cusp forms*,
  Comm. Pure Appl. Math. **29** (1976), 783–804.
* G. Shimura, *On the periods of modular forms*, Math. Ann. **229** (1977), 211–221.
* Y. I. Manin, *Periods of parabolic forms and $p$-adic Hecke series*,
  Mat. Sb. **92** (1973), 378–401.
-/

public section

open UpperHalfPlane hiding I
open Complex CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm OnePoint
open scoped MatrixGroups ModularForm Nat Real ZMod

namespace PaperLib.NumberTheory.Iwasawa.KatoSelmer

/-! ### 1. Twisted Cusp Forms and Critical Modular Period Integrals -/

/-- Canonical composite level `N * (m * m)` hosting the twist of a `Γ₁(N)` modular form by a
character modulo `m` (`def:critical-twist-period`). -/
abbrev twistLevel (N m : ℕ) : ℕ :=
  N * (m * m)

/-- Definitional expansion of `twistLevel` (`def:critical-twist-period`). -/
@[simp]
theorem twistLevel_eq (N m : ℕ) : twistLevel N m = N * (m * m) :=
  rfl

/-- First level-divisibility condition `N * m ∣ twistLevel N m` (`def:critical-twist-period`). -/
theorem dvd_twistLevel_left (N m : ℕ) : N * m ∣ twistLevel N m :=
  ⟨m, by ring⟩

/-- Second level-divisibility condition `m * m ∣ twistLevel N m` (`def:critical-twist-period`). -/
theorem dvd_twistLevel_right (N m : ℕ) : m * m ∣ twistLevel N m :=
  dvd_mul_left (m * m) N

/-- Twist `f ⊗ χ` of a `Γ₁(N)` cusp form `f` by a Dirichlet character `χ` modulo `m`, packaged at
level `Γ₁(twistLevel N m)` via `CuspForm.twist` (`def:critical-twist-period`). -/
@[expose] noncomputable def twistedCuspForm {N m : ℕ} [NeZero m] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (χ : DirichletCharacter ℂ m) :
    CuspForm ((Gamma1 (twistLevel N m)).map (mapGL ℝ)) k :=
  CuspForm.twist χ (dvd_twistLevel_left N m) (dvd_twistLevel_right N m) f

/-- Pointwise Fourier-translate expansion of `twistedCuspForm` (`def:critical-twist-period`). -/
@[simp]
theorem coe_twistedCuspForm_apply {N m : ℕ} [NeZero m] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (χ : DirichletCharacter ℂ m) (τ : ℍ) :
    twistedCuspForm f χ τ =
      (m : ℂ)⁻¹ * ∑ a : ZMod m, 𝓕 χ a * f (((a.val : ℝ) / m) +ᵥ τ) :=
  CuspForm.twist_apply χ (dvd_twistLevel_left N m) (dvd_twistLevel_right N m) f τ

/-- The `n`-th Fourier coefficient of `twistedCuspForm f χ` equals `χ(n) aₙ(f)`
(`def:critical-twist-period`). -/
@[simp]
theorem qExpansion_twistedCuspForm_coeff {N m : ℕ} [NeZero m] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (χ : DirichletCharacter ℂ m) (n : ℕ) :
    (qExpansion 1 (twistedCuspForm f χ)).coeff n = χ n * (qExpansion 1 f).coeff n :=
  CuspForm.qExpansion_twist_coeff χ (dvd_twistLevel_left N m) (dvd_twistLevel_right N m) f n

/-- Critical modular period integral `∫₀^{i∞} (f ⊗ χ)(τ) τ^{j - 1} dτ` at a positive integer `j`
(`def:critical-twist-period`). For `1 ≤ j ≤ k - 1`, these are the critical periods of `f ⊗ χ`. -/
@[expose] noncomputable def criticalTwistPeriod {N m : ℕ} [NeZero m] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (χ : DirichletCharacter ℂ m) (j : ℕ) : ℂ :=
  TauCeti.cuspIntegral (fun τ ↦ twistedCuspForm f χ τ * (τ : ℂ) ^ (j - 1))
    ((0 : ℚ) : OnePoint ℚ) ∞

/-- Definitional unfolding of `criticalTwistPeriod` (`def:critical-twist-period`). -/
theorem criticalTwistPeriod_def {N m : ℕ} [NeZero m] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (χ : DirichletCharacter ℂ m) (j : ℕ) :
    criticalTwistPeriod f χ j =
      TauCeti.cuspIntegral (fun τ ↦ twistedCuspForm f χ τ * (τ : ℂ) ^ (j - 1))
        ((0 : ℚ) : OnePoint ℚ) ∞ :=
  rfl

/-- Archimedean Gamma-period prefactor `Γ(j) / (-2πi)^j` appearing in the Mellin-cusp integral
formula at positive integer `j` (`def:critical-twist-period`). -/
@[expose] noncomputable def criticalGammaFactor (j : ℕ) : ℂ :=
  Complex.Gamma (j : ℂ) / (-2 * Real.pi * I) ^ j

/-- Definitional expansion of `criticalGammaFactor` (`def:critical-twist-period`). -/
theorem criticalGammaFactor_def (j : ℕ) :
    criticalGammaFactor j = Complex.Gamma (j : ℂ) / (-2 * Real.pi * I) ^ j :=
  rfl

/-- Explicit `(2π)^j` and `(-i)^j` factorization of `criticalGammaFactor j` for `1 ≤ j`
(`thm:birch-period-l-formula`). -/
theorem birchModular_criticalGammaFactor_eq_factorial {j : ℕ} (hj : 1 ≤ j) :
    criticalGammaFactor j =
      ((j - 1).factorial : ℂ) / ((2 * Real.pi : ℂ) ^ j * (-I) ^ j) := by
  have hj1 : ((j - 1 : ℕ) + 1 : ℂ) = (j : ℂ) := by
    exact_mod_cast Nat.sub_add_cancel hj
  rw [criticalGammaFactor_def, ← hj1, Complex.Gamma_nat_eq_factorial]
  have hpi : (-2 * Real.pi * I : ℂ) = (2 * Real.pi : ℂ) * (-I) := by
    ring
  rw [hpi, mul_pow]

/-- Nonvanishing of the archimedean Gamma-period prefactor `Γ(j) / (-2πi)^j` for every `j ≥ 1`
(`thm:birch-period-l-formula`). -/
theorem birchModular_criticalGammaFactor_ne_zero {j : ℕ} (hj : 1 ≤ j) :
    criticalGammaFactor j ≠ 0 := by
  rw [birchModular_criticalGammaFactor_eq_factorial hj]
  refine div_ne_zero ?_ (mul_ne_zero ?_ ?_)
  · exact_mod_cast (j - 1).factorial_ne_zero
  · exact pow_ne_zero j (by exact_mod_cast Real.two_pi_pos.ne')
  · exact pow_ne_zero j (neg_ne_zero.mpr I_ne_zero)

/-- **Period-to-`L`-value identity**: for `k > 0` and `j ≥ 1`, `criticalTwistPeriod f χ j` equals
`Γ(j) / (-2πi)^j` times `L(f ⊗ χ, j)` (`thm:birch-period-l-formula`). -/
theorem birchModular_criticalTwistPeriod_eq_L {N m : ℕ} [NeZero N] [NeZero m] {k : ℤ}
    (hk : 0 < k) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (χ : DirichletCharacter ℂ m) {j : ℕ} (hj : 1 ≤ j) :
    criticalTwistPeriod f χ j =
      criticalGammaFactor j * ModularForm.L hk (twistedCuspForm f χ) (j : ℂ) := by
  rw [criticalTwistPeriod_def, TauCeti.cuspIntegral_mul_pow_zero_infty_eq_L hk]
  have hj_nat : j - 1 + 1 = j := Nat.sub_add_cancel hj
  have hj_cast : ((j - 1 : ℕ) + 1 : ℂ) = (j : ℂ) := by
    exact_mod_cast hj_nat
  rw [hj_nat, hj_cast, criticalGammaFactor_def, ← hj_cast, Complex.Gamma_nat_eq_factorial]

/-- Inverse `L`-value-from-period formula expressing `L(f ⊗ χ, j)` as `(-2πi)^j / Γ(j)` times
`criticalTwistPeriod f χ j` (`thm:birch-period-l-formula`). -/
theorem birchModular_twistedL_eq_criticalTwistPeriod {N m : ℕ} [NeZero N] [NeZero m] {k : ℤ}
    (hk : 0 < k) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (χ : DirichletCharacter ℂ m) {j : ℕ} (hj : 1 ≤ j) :
    ModularForm.L hk (twistedCuspForm f χ) (j : ℂ) =
      (-2 * Real.pi * I) ^ j / Complex.Gamma (j : ℂ) * criticalTwistPeriod f χ j := by
  have hfac : criticalGammaFactor j ≠ 0 := birchModular_criticalGammaFactor_ne_zero hj
  rw [birchModular_criticalTwistPeriod_eq_L hk f χ hj, criticalGammaFactor_def]
  have hGamma : Complex.Gamma (j : ℂ) ≠ 0 := by
    intro h0
    apply hfac
    rw [criticalGammaFactor_def, h0, zero_div]
  have : (-2 * Real.pi * I : ℂ) ^ j ≠ 0 := by
    refine pow_ne_zero j ?_
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      I_ne_zero
  field_simp

/-- At any integer `j ≥ 1`, `criticalTwistPeriod f χ j` vanishes if and only if the twisted
`L`-value `L(f ⊗ χ, j)` vanishes (`thm:birch-period-l-formula`). -/
theorem birchModular_criticalTwistPeriod_eq_zero_iff {N m : ℕ} [NeZero N] [NeZero m] {k : ℤ}
    (hk : 0 < k) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (χ : DirichletCharacter ℂ m) {j : ℕ} (hj : 1 ≤ j) :
    criticalTwistPeriod f χ j = 0 ↔
      ModularForm.L hk (twistedCuspForm f χ) (j : ℂ) = 0 := by
  rw [birchModular_criticalTwistPeriod_eq_L hk f χ hj, mul_eq_zero]
  exact or_iff_right (birchModular_criticalGammaFactor_ne_zero hj)

/-- Critical-strip specialization (`1 ≤ j` and `(j : ℤ) ≤ k - 1`) of the period-to-`L`-value
vanishing equivalence (`thm:birch-period-l-formula`). -/
theorem birchModular_criticalStrip_period_eq_zero_iff {N m : ℕ} [NeZero N] [NeZero m] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (χ : DirichletCharacter ℂ m)
    {j : ℕ} (hj_low : 1 ≤ j) (hj_high : (j : ℤ) ≤ k - 1) :
    criticalTwistPeriod f χ j = 0 ↔
      ModularForm.L (by omega : 0 < k) (twistedCuspForm f χ) (j : ℂ) = 0 :=
  birchModular_criticalTwistPeriod_eq_zero_iff (by omega) f χ hj_low

/-! ### 2. Primitive Gauss Sums, Birch's Lemma, and Shimura Normalization -/

/-- **Composite-modulus primitive Gauss-sum product identity**: for any integral domain `R`,
modulus `m ≠ 0`, primitive Dirichlet character `χ` mod `m`, and primitive additive character `e`
on `ZMod m`, one has `τ(χ, e) · τ(χ⁻¹, e⁻¹) = m` (`prop:primitive-gauss-sum-nonvanishing`). -/
theorem birchModular_gaussSum_mul_inv_eq_card {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} [NeZero m] {χ : DirichletCharacter R m} (hχ : χ.IsPrimitive)
    {e : AddChar (ZMod m) R} (he : e.IsPrimitive) :
    gaussSum χ e * gaussSum χ⁻¹ e⁻¹ = (m : R) := by
  classical
  have hshift :
      ∑ k : ZMod m, gaussSum χ (e.mulShift k) * e (-k) =
        gaussSum χ e * gaussSum χ⁻¹ e⁻¹ := by
    calc
      ∑ k : ZMod m, gaussSum χ (e.mulShift k) * e (-k) =
          ∑ k : ZMod m, gaussSum χ e * (χ⁻¹ k * e⁻¹ k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [gaussSum_mulShift_of_isPrimitive e hχ k, AddChar.inv_apply]
        ring
      _ = gaussSum χ e * gaussSum χ⁻¹ e⁻¹ := by
        rw [← Finset.mul_sum]
        rfl
  rw [← hshift]
  calc
    ∑ k : ZMod m, gaussSum χ (e.mulShift k) * e (-k) =
        ∑ k : ZMod m, ∑ j : ZMod m, χ j * (e (k * j) * e (-k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [gaussSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [AddChar.mulShift_apply, mul_assoc]
    _ = ∑ j : ZMod m, χ j * ∑ k : ZMod m, (e.mulShift (j - 1)) k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← AddChar.map_add_eq_mul, AddChar.mulShift_apply]
      have harg : k * j + -k = (j - 1) * k := by ring
      rw [harg]
    _ = ∑ j : ZMod m, if j = 1 then (m : R) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · subst hj
        simp [ZMod.card]
      · rw [AddChar.sum_eq_zero_of_ne_one (he (sub_ne_zero.mpr hj)), mul_zero]
    _ = (m : R) := by simp

/-- Over `ℂ`, the Gauss sum of a primitive Dirichlet character modulo `m` and a primitive additive
character satisfies `τ(χ, e) · conj(τ(χ, e)) = m` (`prop:primitive-gauss-sum-nonvanishing`). -/
theorem birchModular_gaussSum_mul_star_eq_card {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive)
    {e : AddChar (ZMod m) ℂ} (he : e.IsPrimitive) :
    gaussSum χ e * star (gaussSum χ e) = (m : ℂ) := by
  rw [star_gaussSum_eq]
  exact birchModular_gaussSum_mul_inv_eq_card hχ he

/-- **Gauss-sum nonvanishing** for primitive Dirichlet characters over any integral domain in which
the modulus `m` is nonzero (`prop:primitive-gauss-sum-nonvanishing`). -/
theorem birchModular_gaussSum_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} [NeZero m] (hm : (m : R) ≠ 0) {χ : DirichletCharacter R m} (hχ : χ.IsPrimitive)
    {e : AddChar (ZMod m) R} (he : e.IsPrimitive) :
    gaussSum χ e ≠ 0 := by
  intro hzero
  have hprod := birchModular_gaussSum_mul_inv_eq_card hχ he
  rw [hzero, zero_mul] at hprod
  exact hm hprod.symm

/-- Nonvanishing of `gaussSum χ ZMod.stdAddChar` over `ℂ` for every primitive Dirichlet character
`χ` modulo `m` (`prop:primitive-gauss-sum-nonvanishing`). -/
theorem birchModular_gaussSum_stdAddChar_ne_zero {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) :
    gaussSum χ ZMod.stdAddChar ≠ 0 :=
  birchModular_gaussSum_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne m)) hχ
    (ZMod.isPrimitive_stdAddChar m)

/-- Nonvanishing of the inverse-character Gauss sum `τ(χ⁻¹) = gaussSum χ⁻¹ ZMod.stdAddChar` for
every primitive Dirichlet character `χ` modulo `m` (`prop:primitive-gauss-sum-nonvanishing`). -/
theorem birchModular_gaussSum_inv_stdAddChar_ne_zero {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) :
    gaussSum χ⁻¹ ZMod.stdAddChar ≠ 0 :=
  birchModular_gaussSum_stdAddChar_ne_zero hχ.inv

/-- **Birch's Gauss-sum twist identity**: for a primitive Dirichlet character `χ` modulo `m`,
`(f ⊗ χ)(τ) = τ(χ⁻¹)⁻¹ ∑_{a mod m} χ⁻¹(a) f(τ + a/m)` (`prop:primitive-gauss-sum-nonvanishing`). -/
theorem birchModular_twistedCuspForm_primitive_apply {N m : ℕ} [NeZero m] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (τ : ℍ) :
    twistedCuspForm f χ τ =
      (gaussSum χ⁻¹ ZMod.stdAddChar)⁻¹ *
        ∑ a : ZMod m, χ⁻¹ a * f (((a.val : ℝ) / m) +ᵥ τ) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hτinv : gaussSum χ⁻¹ ZMod.stdAddChar ≠ 0 :=
    birchModular_gaussSum_inv_stdAddChar_ne_zero hχ
  have hprod := birchModular_gaussSum_mul_inv_eq_card hχ (ZMod.isPrimitive_stdAddChar m)
  rw [gaussSum_inv_right] at hprod
  have : χ (-1) * χ⁻¹ (-1) = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply isUnit_neg_one]
  rw [coe_twistedCuspForm_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hχ.fourierTransform_eq_inv_mul_gaussSum]
  have ha : χ⁻¹ (-a) = χ⁻¹ (-1) * χ⁻¹ a := by
    rw [← map_mul, neg_one_mul]
  rw [ha]
  field_simp
  linear_combination (χ⁻¹ a * f (((a.val : ℝ) / m) +ᵥ τ)) * hprod

/-- Sign-matched Shimura period selector choosing `Ω_plus` when `χ(-1) = (-1)^j` and `Ω_minus`
otherwise (`def:shimura-algebraic-l-value`). -/
@[expose] noncomputable def shimuraSignPeriod {m : ℕ} (Ω_plus Ω_minus : ℂ)
    (χ : DirichletCharacter ℂ m) (j : ℕ) : ℂ :=
  if χ (-1) = (-1 : ℂ) ^ j then Ω_plus else Ω_minus

/-- When `χ(-1) = (-1)^j`, `shimuraSignPeriod` selects `Ω_plus`
(`def:shimura-algebraic-l-value`). -/
@[simp]
theorem shimuraSignPeriod_of_eq {m : ℕ} (Ω_plus Ω_minus : ℂ)
    {χ : DirichletCharacter ℂ m} {j : ℕ} (h : χ (-1) = (-1 : ℂ) ^ j) :
    shimuraSignPeriod Ω_plus Ω_minus χ j = Ω_plus := by
  simp [shimuraSignPeriod, h]

/-- Nonvanishing of `shimuraSignPeriod Ω_plus Ω_minus χ j` whenever both periods are nonzero
(`def:shimura-algebraic-l-value`). -/
theorem shimuraSignPeriod_ne_zero {m : ℕ} {Ω_plus Ω_minus : ℂ}
    (hplus : Ω_plus ≠ 0) (hminus : Ω_minus ≠ 0) (χ : DirichletCharacter ℂ m) (j : ℕ) :
    shimuraSignPeriod Ω_plus Ω_minus χ j ≠ 0 := by
  unfold shimuraSignPeriod
  split_ifs
  · exact hplus
  · exact hminus

/-- **Shimura's normalized algebraic twisted `L`-value**
`τ(χ⁻¹) · ∫₀^{i∞} (f ⊗ χ)(τ) τ^{j-1} dτ / Ω_±` (`def:shimura-algebraic-l-value`). -/
@[expose] noncomputable def algebraicTwistedLValue {N m : ℕ} [NeZero m]
    (Ω_plus Ω_minus : ℂ) {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (χ : DirichletCharacter ℂ m) (j : ℕ) : ℂ :=
  gaussSum χ⁻¹ ZMod.stdAddChar * criticalTwistPeriod f χ j /
    shimuraSignPeriod Ω_plus Ω_minus χ j

/-- Explicit formula relating `algebraicTwistedLValue` to `ModularForm.L` of `f ⊗ χ` at `j ≥ 1`
(`def:shimura-algebraic-l-value`). -/
theorem birchModular_algebraicTwistedLValue_eq_L {N m : ℕ} [NeZero N] [NeZero m]
    (Ω_plus Ω_minus : ℂ) {k : ℤ} (hk : 0 < k)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (χ : DirichletCharacter ℂ m)
    {j : ℕ} (hj : 1 ≤ j) :
    algebraicTwistedLValue Ω_plus Ω_minus f χ j =
      gaussSum χ⁻¹ ZMod.stdAddChar * criticalGammaFactor j /
        shimuraSignPeriod Ω_plus Ω_minus χ j *
        ModularForm.L hk (twistedCuspForm f χ) (j : ℂ) := by
  rw [algebraicTwistedLValue, birchModular_criticalTwistPeriod_eq_L hk f χ hj]
  ring

/-- For a primitive Dirichlet character `χ` and nonzero Shimura periods `(Ω_plus, Ω_minus)`,
`algebraicTwistedLValue` vanishes at `j ≥ 1` if and only if `L(f ⊗ χ, j) = 0`
(`def:shimura-algebraic-l-value`). -/
theorem birchModular_algebraicTwistedLValue_eq_zero_iff {N m : ℕ} [NeZero N] [NeZero m]
    {Ω_plus Ω_minus : ℂ} (hplus : Ω_plus ≠ 0) (hminus : Ω_minus ≠ 0) {k : ℤ} (hk : 0 < k)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) {j : ℕ} (hj : 1 ≤ j) :
    algebraicTwistedLValue Ω_plus Ω_minus f χ j = 0 ↔
      ModularForm.L hk (twistedCuspForm f χ) (j : ℂ) = 0 := by
  rw [birchModular_algebraicTwistedLValue_eq_L Ω_plus Ω_minus hk f χ hj, mul_eq_zero]
  refine or_iff_right (div_ne_zero (mul_ne_zero ?_ ?_) ?_)
  · exact birchModular_gaussSum_inv_stdAddChar_ne_zero hχ
  · exact birchModular_criticalGammaFactor_ne_zero hj
  · exact shimuraSignPeriod_ne_zero hplus hminus χ j

/-! ### 3. Shimura Period Data and Galois Zero-Invariance -/

/-- **Shimura period and Galois-equivariant modular symbol structure** over a finite-degree Hecke
coefficient field `coeffField ⊆ ℚ̄`, recording nonzero complex periods `(Ω_plus, Ω_minus)`, the
field degree `heckeDegree = [coeffField : ℚ] ≥ 1`, and a `Gal(ℚ̄ / coeffField)`-equivariant
evaluation on `ℚ̄`-valued Dirichlet characters with zero nonvanishing assumptions baked in
(`def:shimura-period-datum`). -/
structure ShimuraModularSymbol where
  /-- Nonzero complex plus-period `Ω₊`. -/
  omegaPlus : ℂ
  /-- Nonzero complex minus-period `Ω₋`. -/
  omegaMinus : ℂ
  /-- Nonvanishing of `Ω₊`. -/
  omegaPlus_ne_zero : omegaPlus ≠ 0
  /-- Nonvanishing of `Ω₋`. -/
  omegaMinus_ne_zero : omegaMinus ≠ 0
  /-- Finite-degree Hecke coefficient subfield `K_f ⊆ ℚ̄`. -/
  coeffField : IntermediateField ℚ (AlgebraicClosure ℚ)
  /-- Extension degree `d = [K_f : ℚ]`. -/
  heckeDegree : ℕ
  /-- Positivity `1 ≤ d` of the Hecke field degree. -/
  heckeDegree_pos : 1 ≤ heckeDegree
  /-- Exact `ℚ`-vector space rank `dim_ℚ K_f = d`. -/
  rank_coeffField : Module.rank ℚ coeffField = (heckeDegree : Cardinal)
  /-- Algebraic twisted `L`-symbol `χ ↦ L_alg(f, χ, j) ∈ ℚ̄` across moduli `m`. -/
  algSymbol : ∀ {m : ℕ}, DirichletCharacter (AlgebraicClosure ℚ) m → AlgebraicClosure ℚ
  /-- Shimura's Galois-equivariance law `L_alg(χ^σ) = σ(L_alg(χ))` for `σ ∈ Gal(ℚ̄ / K_f)`. -/
  galois_equivariant :
    ∀ {m : ℕ} (χ : DirichletCharacter (AlgebraicClosure ℚ) m)
      (σ : AlgebraicClosure ℚ ≃ₐ[coeffField] AlgebraicClosure ℚ),
      algSymbol (χ.ringHomComp σ.toRingHom) = σ (algSymbol χ)

/-- Canonical alias `ShimuraPeriodDatum` for `ShimuraModularSymbol`
(`def:shimura-period-datum`). -/
abbrev ShimuraPeriodDatum := ShimuraModularSymbol

/-- Finite Birch-type character sum constructor: any modular symbol table valued in `coeffField`
canonically induces a `Gal(ℚ̄ / coeffField)`-equivariant `ShimuraPeriodDatum`
(`def:shimura-period-datum`). -/
@[expose] noncomputable def birchSumModularSymbol (omegaPlus omegaMinus : ℂ) (hplus : omegaPlus ≠ 0)
    (hminus : omegaMinus ≠ 0) (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    (d : ℕ) (hd : 1 ≤ d) (hrank : Module.rank ℚ K = (d : Cardinal))
    (c : ∀ m : ℕ, ZMod m → K) : ShimuraPeriodDatum where
  omegaPlus := omegaPlus
  omegaMinus := omegaMinus
  omegaPlus_ne_zero := hplus
  omegaMinus_ne_zero := hminus
  coeffField := K
  heckeDegree := d
  heckeDegree_pos := hd
  rank_coeffField := hrank
  algSymbol {m} χ :=
    if hm : m = 0 then (c m 1 : AlgebraicClosure ℚ) * χ 1
    else
      have : NeZero m := ⟨hm⟩
      ∑ a : ZMod m, (c m a : AlgebraicClosure ℚ) * χ a
  galois_equivariant {m} χ σ := by
    split_ifs with hm
    · rw [map_mul, MulChar.ringHomComp_apply]
      have hfix : σ (c m 1 : AlgebraicClosure ℚ) = (c m 1 : AlgebraicClosure ℚ) :=
        σ.commutes (c m 1)
      rw [hfix]
      rfl
    · have : NeZero m := ⟨hm⟩
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_mul, MulChar.ringHomComp_apply]
      have hfix : σ (c m a : AlgebraicClosure ℚ) = (c m a : AlgebraicClosure ℚ) :=
        σ.commutes (c m a)
      rw [hfix]
      rfl

/-- Finite `Gal(ℚ̄ / K)`-orbit of a Dirichlet character `χ : DirichletCharacter ℚ̄ m` under
post-composition `χ ↦ χ^σ = χ.ringHomComp σ.toRingHom` (`prop:galois-zero-invariance`). -/
@[expose] noncomputable def rohrlichGaloisOrbit (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    {m : ℕ} (χ : DirichletCharacter (AlgebraicClosure ℚ) m) :
    Finset (DirichletCharacter (AlgebraicClosure ℚ) m) := by
  classical
  exact Finset.univ.filter fun ψ ↦
    ∃ σ : AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ, ψ = χ.ringHomComp σ.toRingHom

/-- Membership in `rohrlichGaloisOrbit K χ` holds iff `ψ = χ^σ` for some `σ ∈ Gal(ℚ̄ / K)`
(`prop:galois-zero-invariance`). -/
theorem mem_rohrlichGaloisOrbit_iff {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    {m : ℕ} {χ ψ : DirichletCharacter (AlgebraicClosure ℚ) m} :
    ψ ∈ rohrlichGaloisOrbit K χ ↔
      ∃ σ : AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ, ψ = χ.ringHomComp σ.toRingHom := by
  simp only [rohrlichGaloisOrbit, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every character belongs to its own `Gal(ℚ̄ / K)`-orbit (`prop:galois-zero-invariance`). -/
theorem self_mem_rohrlichGaloisOrbit (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    {m : ℕ} (χ : DirichletCharacter (AlgebraicClosure ℚ) m) :
    χ ∈ rohrlichGaloisOrbit K χ := by
  rw [mem_rohrlichGaloisOrbit_iff]
  refine ⟨AlgEquiv.refl, ?_⟩
  ext a
  rfl

/-- Every `rohrlichGaloisOrbit K χ` is nonempty (`prop:galois-zero-invariance`). -/
theorem rohrlichGaloisOrbit_nonempty (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    {m : ℕ} (χ : DirichletCharacter (AlgebraicClosure ℚ) m) :
    (rohrlichGaloisOrbit K χ).Nonempty :=
  ⟨χ, self_mem_rohrlichGaloisOrbit K χ⟩

private lemma ringHomComp_trans_algEquiv {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    {m : ℕ} (χ : DirichletCharacter (AlgebraicClosure ℚ) m)
    (σ τ : AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ) :
    (χ.ringHomComp σ.toRingHom).ringHomComp τ.toRingHom =
      χ.ringHomComp (σ.trans τ).toRingHom := by
  ext a
  rfl

/-- Two `Gal(ℚ̄ / K)`-orbits of Dirichlet characters modulo `m` are either identical or disjoint
(`prop:galois-zero-invariance`). -/
theorem rohrlichOrbit_eq_or_disjoint (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    {m : ℕ} (χ₁ χ₂ : DirichletCharacter (AlgebraicClosure ℚ) m) :
    rohrlichGaloisOrbit K χ₁ = rohrlichGaloisOrbit K χ₂ ∨
      Disjoint (rohrlichGaloisOrbit K χ₁) (rohrlichGaloisOrbit K χ₂) := by
  classical
  by_cases hdisj : Disjoint (rohrlichGaloisOrbit K χ₁) (rohrlichGaloisOrbit K χ₂)
  · exact Or.inr hdisj
  · left
    rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨ψ, hψ₁, hψ₂⟩ := hdisj
    obtain ⟨σ₁, rfl⟩ := mem_rohrlichGaloisOrbit_iff.mp hψ₁
    obtain ⟨σ₂, hσ⟩ := mem_rohrlichGaloisOrbit_iff.mp hψ₂
    have hχ₁ : χ₁ = χ₂.ringHomComp (σ₂.trans σ₁.symm).toRingHom := by
      have hsub := congrArg (fun χ' ↦ χ'.ringHomComp σ₁.symm.toRingHom) hσ
      rw [ringHomComp_trans_algEquiv, ringHomComp_trans_algEquiv] at hsub
      ext a
      have ha := DFunLike.congr_fun hsub (a : ZMod m)
      simpa [AlgEquiv.self_trans_symm] using ha
    ext χ'
    simp only [mem_rohrlichGaloisOrbit_iff]
    constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨(σ₂.trans σ₁.symm).trans τ, by rw [hχ₁, ringHomComp_trans_algEquiv]⟩
    · rintro ⟨τ, rfl⟩
      refine ⟨(σ₁.trans σ₂.symm).trans τ, ?_⟩
      rw [hχ₁, ringHomComp_trans_algEquiv]
      ext a
      simp

private lemma factorsThrough_ringHomComp {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {m d : ℕ} {χ : DirichletCharacter R m} (h : χ.FactorsThrough d) :
    DirichletCharacter.FactorsThrough (χ.ringHomComp f) d := by
  rcases h with ⟨hd, ψ₀, rfl⟩
  refine ⟨hd, ψ₀.ringHomComp f, ?_⟩
  ext u
  simp [DirichletCharacter.changeLevel_eq_cast_of_dvd]

/-- Post-composing a Dirichlet character with a ring equivalence preserves `FactorsThrough d`
(`prop:galois-zero-invariance`). -/
@[simp]
theorem rohrlichOrbit_factorsThrough_iff {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {m d : ℕ} (χ : DirichletCharacter R m) :
    DirichletCharacter.FactorsThrough (χ.ringHomComp (e : R →+* S)) d ↔ χ.FactorsThrough d := by
  refine ⟨fun h ↦ ?_, factorsThrough_ringHomComp (e : R →+* S)⟩
  have hback := factorsThrough_ringHomComp (e.symm : S →+* R) h
  have hcomp : (χ.ringHomComp (e : R →+* S)).ringHomComp (e.symm : S →+* R) = χ := by
    ext u
    simp
  rwa [hcomp] at hback

/-- Post-composing a Dirichlet character with a ring equivalence preserves its conductor and
primitivity (`prop:galois-zero-invariance`). -/
@[simp]
theorem rohrlichOrbit_isPrimitive_iff {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {m : ℕ} (χ : DirichletCharacter R m) :
    DirichletCharacter.IsPrimitive (χ.ringHomComp (e : R →+* S)) ↔ χ.IsPrimitive := by
  have hset :
      DirichletCharacter.conductorSet (χ.ringHomComp (e : R →+* S)) = χ.conductorSet := by
    ext d
    exact rohrlichOrbit_factorsThrough_iff e χ
  simp only [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor]
  rw [hset]

/-- **Galois zero-invariance**: for any `ShimuraPeriodDatum` `S` and `σ ∈ Gal(ℚ̄ / S.coeffField)`,
`S.algSymbol (χ^σ) = 0 ↔ S.algSymbol χ = 0` (`prop:galois-zero-invariance`). -/
theorem rohrlichOrbit_algSymbol_eq_zero_iff (S : ShimuraPeriodDatum) {m : ℕ}
    (χ : DirichletCharacter (AlgebraicClosure ℚ) m)
    (σ : AlgebraicClosure ℚ ≃ₐ[S.coeffField] AlgebraicClosure ℚ) :
    S.algSymbol (χ.ringHomComp σ.toRingHom) = 0 ↔ S.algSymbol χ = 0 := by
  rw [S.galois_equivariant, map_eq_zero]

/-! ### 4. Primitive `p^n`-Conductor Character Count and Orbit Decomposition -/

/-- Finite set of `R`-valued Dirichlet characters modulo `p^n` that do not factor through
`ZMod (p ^ (n - 1))` (`prop:primitive-prime-power-char-count`). -/
@[expose] noncomputable def primitivePrimePowerChars (R : Type*) [CommRing R] [IsDomain R]
    (p n : ℕ) : Finset (DirichletCharacter R (p ^ n)) := by
  classical
  exact Finset.univ.filter fun χ ↦ ¬ χ.FactorsThrough (p ^ (n - 1))

/-- Membership characterization for `primitivePrimePowerChars`
(`prop:primitive-prime-power-char-count`). -/
@[simp]
theorem mem_primitivePrimePowerChars_iff {R : Type*} [CommRing R] [IsDomain R]
    {p n : ℕ} {χ : DirichletCharacter R (p ^ n)} :
    χ ∈ primitivePrimePowerChars R p n ↔ ¬ χ.FactorsThrough (p ^ (n - 1)) := by
  simp only [primitivePrimePowerChars, Finset.mem_filter, Finset.mem_univ, true_and]

/-- For prime `p` and `n ≥ 1`, a Dirichlet character modulo `p^n` belongs to
`primitivePrimePowerChars R p n` if and only if it is primitive of conductor `p^n`
(`prop:primitive-prime-power-char-count`). -/
theorem mem_primitivePrimePowerChars_iff_isPrimitive {R : Type*} [CommRing R] [IsDomain R]
    {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) {χ : DirichletCharacter R (p ^ n)} :
    χ ∈ primitivePrimePowerChars R p n ↔ χ.IsPrimitive := by
  have hpn_ne : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  rw [mem_primitivePrimePowerChars_iff, DirichletCharacter.isPrimitive_def]
  constructor
  · intro hnot
    obtain ⟨k, hkn, hcond⟩ := (Nat.dvd_prime_pow hp).mp χ.conductor_dvd_level
    rcases lt_or_eq_of_le hkn with hlt | rfl
    · exfalso
      apply hnot
      have hkle : k ≤ n - 1 := by omega
      have hdvd : χ.conductor ∣ p ^ (n - 1) := hcond ▸ pow_dvd_pow p hkle
      exact (DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ
        (pow_dvd_pow p (Nat.sub_le n 1))).mpr hdvd
    · exact hcond
  · intro hcond hfac
    have hle : χ.conductor ≤ p ^ (n - 1) := Nat.sInf_le hfac
    rw [hcond] at hle
    have hlt : p ^ (n - 1) < p ^ n := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega

/-- Exact cardinality `(p ^ n).totient - (p ^ (n - 1)).totient` of `primitivePrimePowerChars R p n`
over any algebraically closed field `R` of characteristic zero (`ℂ` or `ℚ̄`)
(`prop:primitive-prime-power-char-count`). -/
theorem card_primitivePrimePowerChars_eq_totient_sub (R : Type*) [Field R] [IsAlgClosed R]
    [CharZero R] {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (primitivePrimePowerChars R p n).card = (p ^ n).totient - (p ^ (n - 1)).totient := by
  classical
  have hpn_ne : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hpn1_ne : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero (n - 1) hp.ne_zero⟩
  have hexp_n : NeZero ((Monoid.exponent (ZMod (p ^ n))ˣ : ℕ) : R) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have hexp_n1 : NeZero ((Monoid.exponent (ZMod (p ^ (n - 1)))ˣ : ℕ) : R) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have hd : p ^ (n - 1) ∣ p ^ n := pow_dvd_pow p (Nat.sub_le n 1)
  let im : Finset (DirichletCharacter R (p ^ n)) :=
    Finset.univ.image (DirichletCharacter.changeLevel (R := R) hd)
  have hcompl : primitivePrimePowerChars R p n = Finset.univ \ im := by
    ext χ
    simp only [mem_primitivePrimePowerChars_iff, Finset.mem_sdiff, Finset.mem_univ, true_and, im,
      Finset.mem_image, DirichletCharacter.FactorsThrough]
    constructor
    · rintro hnot ⟨χ₀, rfl⟩
      exact hnot ⟨hd, χ₀, rfl⟩
    · rintro hnot ⟨_, χ₀, rfl⟩
      exact hnot ⟨χ₀, rfl⟩
  rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ im)]
  have him_card : im.card = (p ^ (n - 1)).totient := by
    rw [Finset.card_image_of_injective _ (DirichletCharacter.changeLevel_injective hd),
      Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity R (p ^ (n - 1))
  have huniv_card : (Finset.univ : Finset (DirichletCharacter R (p ^ n))).card =
      (p ^ n).totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity R (p ^ n)
  rw [huniv_card, him_card]

/-- **Exact primitive prime-power character count**: for prime `p` and `n ≥ 2`, there are
`p ^ (n - 2) * (p - 1) ^ 2` primitive Dirichlet characters of conductor `p^n` over any
algebraically closed field `R` of characteristic zero (`prop:primitive-prime-power-char-count`). -/
theorem card_primitivePrimePowerChars (R : Type*) [Field R] [IsAlgClosed R] [CharZero R]
    {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    (primitivePrimePowerChars R p n).card = p ^ (n - 2) * (p - 1) ^ 2 := by
  rw [card_primitivePrimePowerChars_eq_totient_sub R hp n,
    Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp (by omega)]
  have hn1 : n - 1 = (n - 2) + 1 := by omega
  have hn2 : n - 1 - 1 = n - 2 := by omega
  have hlhs : p ^ ((n - 2) + 1) * (p - 1) - p ^ (n - 2) * (p - 1) =
      (p ^ (n - 2) * (p - 1)) * p - (p ^ (n - 2) * (p - 1)) * 1 := by
    have ha : p ^ ((n - 2) + 1) * (p - 1) = (p ^ (n - 2) * (p - 1)) * p := by ring
    rw [ha]
    exact congrArg ((p ^ (n - 2) * (p - 1)) * p - ·) (mul_one _).symm
  rw [hn2, hn1, hlhs, ← Nat.mul_sub_left_distrib, mul_assoc, ← sq]

/-- Subset of primitive characters modulo `p^n` at which `S.algSymbol` vanishes
(`prop:primitive-prime-power-char-count`). -/
@[expose] noncomputable def vanishingPrimitiveChars (S : ShimuraPeriodDatum) (p n : ℕ) :
    Finset (DirichletCharacter (AlgebraicClosure ℚ) (p ^ n)) := by
  classical
  exact (primitivePrimePowerChars (AlgebraicClosure ℚ) p n).filter fun χ ↦ S.algSymbol χ = 0

/-- Membership characterization for `vanishingPrimitiveChars`
(`prop:primitive-prime-power-char-count`). -/
@[simp]
theorem mem_vanishingPrimitiveChars_iff {S : ShimuraPeriodDatum} {p n : ℕ}
    {χ : DirichletCharacter (AlgebraicClosure ℚ) (p ^ n)} :
    χ ∈ vanishingPrimitiveChars S p n ↔
      χ ∈ primitivePrimePowerChars (AlgebraicClosure ℚ) p n ∧ S.algSymbol χ = 0 := by
  simp only [vanishingPrimitiveChars, Finset.mem_filter]

/-- Every `Gal(ℚ̄ / S.coeffField)`-orbit meeting `vanishingPrimitiveChars S p n` lies entirely
inside `vanishingPrimitiveChars S p n` (`prop:primitive-prime-power-char-count`). -/
theorem rohrlichOrbit_subset_vanishingPrimitiveChars (S : ShimuraPeriodDatum) {p n : ℕ}
    {χ : DirichletCharacter (AlgebraicClosure ℚ) (p ^ n)}
    (hχ : χ ∈ vanishingPrimitiveChars S p n) :
    rohrlichGaloisOrbit S.coeffField χ ⊆ vanishingPrimitiveChars S p n := by
  obtain ⟨hprim, hzero⟩ := mem_vanishingPrimitiveChars_iff.mp hχ
  intro ψ hψ
  obtain ⟨σ, rfl⟩ := mem_rohrlichGaloisOrbit_iff.mp hψ
  rw [mem_vanishingPrimitiveChars_iff]
  refine ⟨?_, (rohrlichOrbit_algSymbol_eq_zero_iff S χ σ).mpr hzero⟩
  rw [mem_primitivePrimePowerChars_iff] at hprim ⊢
  intro hfac
  apply hprim
  have hback := factorsThrough_ringHomComp σ.symm.toRingHom hfac
  have hcomp : (χ.ringHomComp σ.toRingHom).ringHomComp σ.symm.toRingHom = χ := by
    ext u
    simp
  rwa [hcomp] at hback

/-- The vanishing locus `vanishingPrimitiveChars S p n` decomposes as the union of the
`Gal(ℚ̄ / S.coeffField)`-orbits of its members (`prop:primitive-prime-power-char-count`). -/
theorem vanishingPrimitiveChars_eq_biUnion_orbits (S : ShimuraPeriodDatum) (p n : ℕ) :
    by
      classical
      exact vanishingPrimitiveChars S p n =
        (vanishingPrimitiveChars S p n).biUnion (rohrlichGaloisOrbit S.coeffField) := by
  classical
  ext ψ
  simp only [Finset.mem_biUnion]
  constructor
  · intro hψ
    exact ⟨ψ, hψ, self_mem_rohrlichGaloisOrbit S.coeffField ψ⟩
  · rintro ⟨χ, hχ, hψ⟩
    exact rohrlichOrbit_subset_vanishingPrimitiveChars S hχ hψ

/-! ### 5. Rohrlich's Galois-Orbit Lower Bound and Uniform Eventual Nonvanishing -/

/-- **Primitive root extraction**: for an odd prime `p ≥ 3`, `n ≥ 2`, and any Dirichlet character
`χ` modulo `p^n` not factoring through `ZMod (p ^ (n - 1))`, there is a unit `v ∈ (ℤ / p^n ℤ)ˣ`
such that `χ(v)` is a primitive `p^{n-1}`-th root of unity
(`lem:primitive-char-contains-root-of-unity`). -/
theorem rohrlichOrbit_exists_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R]
    {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 2 ≤ n)
    {χ : DirichletCharacter R (p ^ n)} (hχ : χ ∈ primitivePrimePowerChars R p n) :
    ∃ v : (ZMod (p ^ n))ˣ, IsPrimitiveRoot (χ v) (p ^ (n - 1)) := by
  have hpn_ne : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hpn1_ne : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero (n - 1) hp.ne_zero⟩
  have hp2 : p ≠ 2 := by omega
  have hcyc : IsCyclic (ZMod (p ^ n))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 n
  obtain ⟨u, hu_gen⟩ := hcyc.exists_generator
  have hu_ord : orderOf u = (p ^ n).totient := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu_gen, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
  set v : (ZMod (p ^ n))ˣ := u ^ (p - 1)
  refine ⟨v, ?_⟩
  have hd : p ^ (n - 1) ∣ p ^ n := pow_dvd_pow p (Nat.sub_le n 1)
  have hubar_gen : ∀ y : (ZMod (p ^ (n - 1)))ˣ, y ∈ Subgroup.zpowers (ZMod.unitsMap hd u) := by
    intro y
    obtain ⟨x, rfl⟩ := ZMod.unitsMap_surjective hd y
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hu_gen x)
    exact ⟨m, by simp [map_zpow]⟩
  have hu_bar_ord : orderOf (ZMod.unitsMap hd u) = (p ^ (n - 1)).totient := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hubar_gen, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
  set w : (ZMod (p ^ n))ˣ := v ^ (p ^ (n - 2))
  have hn2 : n - 1 - 1 = n - 2 := by omega
  have hw_eq : w = u ^ (p ^ (n - 1)).totient := by
    dsimp only [w, v]
    rw [← pow_mul, Nat.totient_prime_pow hp (by omega), hn2, mul_comm]
  have hχw_ne : χ w ≠ 1 := by
    intro hχw
    apply mem_primitivePrimePowerChars_iff.mp hχ
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hu_gen x)
    have hpow_bar : (ZMod.unitsMap hd u) ^ m = 1 := by simpa [map_zpow] using hx
    have hdvd_m : ((p ^ (n - 1)).totient : ℤ) ∣ m := by
      rw [← hu_bar_ord]
      exact orderOf_dvd_iff_zpow_eq_one.mpr hpow_bar
    obtain ⟨q, rfl⟩ := hdvd_m
    rw [zpow_mul, zpow_natCast, ← hw_eq, map_zpow]
    have hw_unit : χ.toUnitHom w = 1 := by
      ext
      exact hχw
    rw [hw_unit, one_zpow]
  have hv_pow_eq : (χ v) ^ (p ^ (n - 1)) = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val]
    have hv_top : v ^ (p ^ (n - 1)) = 1 := by
      dsimp only [v]
      rw [← pow_mul, mul_comm, ← Nat.totient_prime_pow hp (by omega), ← hu_ord,
        pow_orderOf_eq_one]
    rw [hv_top, Units.val_one, map_one]
  have hv_pow_ne : (χ v) ^ (p ^ (n - 2)) ≠ 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val]
    exact hχw_ne
  obtain ⟨i, hi_le, hi_eq⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hv_pow_eq)
  have hi_eq_top : i = n - 1 := by
    by_contra hne
    apply hv_pow_ne
    rw [← orderOf_dvd_iff_pow_eq_one, hi_eq]
    exact pow_dvd_pow p (by omega : i ≤ n - 2)
  rw [IsPrimitiveRoot.iff_orderOf, hi_eq, hi_eq_top]

/-- Multiplicative form of **Rohrlich's Galois-orbit size bound** (Rohrlich 1984, §2): for any odd
prime `p ≥ 3`, `n ≥ 2`, finite-degree subfield `K ⊆ ℚ̄` of degree `d = [K : ℚ] ≥ 1`, and primitive
character `χ` of conductor `p^n`, one has `φ(p^{n-1}) ≤ d · |Gal(ℚ̄ / K) · χ|`
(`thm:rohrlich-galois-orbit-lower-bound`). -/
theorem rohrlichOrbit_totient_le_mul_card {p n d : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 2 ≤ n)
    (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    (hK : Module.rank ℚ K = (d : Cardinal))
    {χ : DirichletCharacter (AlgebraicClosure ℚ) (p ^ n)}
    (hχ : χ ∈ primitivePrimePowerChars (AlgebraicClosure ℚ) p n) :
    (p ^ (n - 1)).totient ≤ d * (rohrlichGaloisOrbit K χ).card := by
  classical
  have hfin_K : Module.Finite ℚ K := Module.finite_of_rank_eq_nat hK
  have hfinrank_K : Module.finrank ℚ K = d :=
    Nat.cast_injective ((Module.finrank_eq_rank ℚ K).trans hK)
  obtain ⟨v, hζ⟩ := rohrlichOrbit_exists_isPrimitiveRoot hp hp3 hn hχ
  set ζ : AlgebraicClosure ℚ := χ v
  have hpn1_pos : 0 < p ^ (n - 1) := pow_pos hp.pos (n - 1)
  have hpn1_ne : NeZero (p ^ (n - 1)) := ⟨hpn1_pos.ne'⟩
  have hζ_int_Q : IsIntegral ℚ ζ := Algebra.IsIntegral.isIntegral ζ
  have hζ_int_K : IsIntegral K ζ := IsIntegral.tower_top hζ_int_Q
  let Qζ : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ {ζ}
  let Kζ : IntermediateField K (AlgebraicClosure ℚ) := IntermediateField.adjoin K {ζ}
  have : FiniteDimensional ℚ Qζ := IntermediateField.adjoin.finiteDimensional hζ_int_Q
  have hfin_Kζ : FiniteDimensional K Kζ := IntermediateField.adjoin.finiteDimensional hζ_int_K
  have hmin_Q : minpoly ℚ ζ = Polynomial.cyclotomic (p ^ (n - 1)) ℚ :=
    (hζ.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hpn1_pos)).symm
  have hdeg_Qζ : Module.finrank ℚ Qζ = (p ^ (n - 1)).totient := by
    rw [IntermediateField.adjoin.finrank hζ_int_Q, hmin_Q, Polynomial.natDegree_cyclotomic]
  let Kζ_Q : IntermediateField ℚ (AlgebraicClosure ℚ) := Kζ.restrictScalars ℚ
  have hQζ_le : Qζ ≤ Kζ_Q := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.mem_adjoin_simple_self K ζ
  have hfin_Kζ_Q : FiniteDimensional ℚ Kζ_Q := by
    change FiniteDimensional ℚ Kζ
    exact Module.Finite.trans K Kζ
  have hdeg_le : Module.finrank ℚ Qζ ≤ Module.finrank ℚ Kζ_Q :=
    IntermediateField.finrank_le_of_le_right hQζ_le
  have htower : Module.finrank ℚ K * Module.finrank K Kζ = Module.finrank ℚ Kζ_Q :=
    Module.finrank_mul_finrank ℚ K Kζ
  have hnorm : Normal K (AlgebraicClosure ℚ) :=
    Normal.tower_top_of_normal ℚ K (AlgebraicClosure ℚ)
  have hcard_emb : Nat.card (Kζ →ₐ[K] AlgebraicClosure ℚ) = Module.finrank K Kζ := by
    rw [IntermediateField.adjoin.finrank hζ_int_K]
    exact IntermediateField.card_algHom_adjoin_integral K hζ_int_K
      (Algebra.IsSeparable.isSeparable K ζ) (IsAlgClosed.splits _)
  let liftAut : (Kζ →ₐ[K] AlgebraicClosure ℚ) → (AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ) :=
    fun ϕ ↦ AlgEquiv.ofBijective (ϕ.liftNormal (AlgebraicClosure ℚ))
      (AlgHom.normal_bijective K (AlgebraicClosure ℚ) (AlgebraicClosure ℚ) _)
  let toChar : (Kζ →ₐ[K] AlgebraicClosure ℚ) → DirichletCharacter (AlgebraicClosure ℚ) (p ^ n) :=
    fun ϕ ↦ χ.ringHomComp (liftAut ϕ).toRingHom
  have hinj : Function.Injective toChar := by
    intro ϕ₁ ϕ₂ hchar
    have heval : toChar ϕ₁ v = toChar ϕ₂ v := congrArg (fun ψ ↦ ψ v) hchar
    change (liftAut ϕ₁) ζ = (liftAut ϕ₂) ζ at heval
    let gen : Kζ := IntermediateField.AdjoinSimple.gen K ζ
    have hcomm₁ : liftAut ϕ₁ ζ = ϕ₁ gen := ϕ₁.liftNormal_commutes (AlgebraicClosure ℚ) gen
    have hcomm₂ : liftAut ϕ₂ ζ = ϕ₂ gen := ϕ₂.liftNormal_commutes (AlgebraicClosure ℚ) gen
    rw [hcomm₁, hcomm₂] at heval
    exact (IntermediateField.adjoin.powerBasis hζ_int_K).algHom_ext heval
  let fintypeEmb : Fintype (Kζ →ₐ[K] AlgebraicClosure ℚ) :=
    IntermediateField.fintypeOfAlgHomAdjoinIntegral K hζ_int_K
  have himg_sub : Finset.univ.image toChar ⊆ rohrlichGaloisOrbit K χ := by
    intro ψ hψ
    obtain ⟨ϕ, -, rfl⟩ := Finset.mem_image.mp hψ
    exact mem_rohrlichGaloisOrbit_iff.mpr ⟨liftAut ϕ, rfl⟩
  have hcard_le_orb : Module.finrank K Kζ ≤ (rohrlichGaloisOrbit K χ).card := by
    calc
      Module.finrank K Kζ = Nat.card (Kζ →ₐ[K] AlgebraicClosure ℚ) := hcard_emb.symm
      _ = Fintype.card (Kζ →ₐ[K] AlgebraicClosure ℚ) := Nat.card_eq_fintype_card
      _ = (Finset.univ.image toChar).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (rohrlichGaloisOrbit K χ).card := Finset.card_le_card himg_sub
  calc
    (p ^ (n - 1)).totient = Module.finrank ℚ Qζ := hdeg_Qζ.symm
    _ ≤ Module.finrank ℚ Kζ_Q := hdeg_le
    _ = d * Module.finrank K Kζ := by rw [← htower, hfinrank_K]
    _ ≤ d * (rohrlichGaloisOrbit K χ).card := Nat.mul_le_mul_left d hcard_le_orb

/-- **Rohrlich's Galois-orbit lower bound theorem** (Rohrlich 1984, §2): any `Gal(ℚ̄ / K)`-orbit
of primitive Dirichlet characters of conductor `p^n` (`p ≥ 3` prime, `n ≥ 2`) has cardinality at
least `φ(p^{n-1}) / [K : ℚ]` (`thm:rohrlich-galois-orbit-lower-bound`). -/
theorem rohrlichGaloisOrbitLowerBound {p n d : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 2 ≤ n)
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (hd : 1 ≤ d)
    (hK : Module.rank ℚ K = (d : Cardinal))
    {χ : DirichletCharacter (AlgebraicClosure ℚ) (p ^ n)}
    (hχ : χ ∈ primitivePrimePowerChars (AlgebraicClosure ℚ) p n) :
    (p ^ (n - 1)).totient / d ≤ (rohrlichGaloisOrbit K χ).card := by
  rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < d)]
  have hle := rohrlichOrbit_totient_le_mul_card hp hp3 hn K hK hχ
  omega

/-- Rohrlich's orbit-size lower bound `φ(p^{n-1}) / d` tends to `+∞` as `n → ∞` for every odd
prime `p ≥ 3` and fixed degree `d ≥ 1` (`thm:rohrlich-galois-orbit-lower-bound`). -/
theorem rohrlichOrbit_tendsto_atTop {p d : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hd : 1 ≤ d) :
    Filter.Tendsto (fun n ↦ (p ^ (n - 1)).totient / d) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨(M + 1) * d + 2, fun n hn ↦ ?_⟩
  rw [Nat.totient_prime_pow hp (by omega), show n - 1 - 1 = n - 2 by omega]
  have hlt : n - 2 < p ^ (n - 2) := Nat.lt_pow_self (by omega : 1 < p)
  have hprod : M * d ≤ p ^ (n - 2) * (p - 1) := by
    calc
      M * d ≤ (M + 1) * d := Nat.mul_le_mul_right d (Nat.le_succ M)
      _ ≤ n - 2 := by omega
      _ ≤ p ^ (n - 2) * 1 := by omega
      _ ≤ p ^ (n - 2) * (p - 1) := Nat.mul_le_mul_left _ (by omega)
  exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr hprod

/-- **Rohrlich's eventual nonvanishing criterion**: if `(vanishingPrimitiveChars S p n).card ≤ B`,
then for every level `n ≥ 2` with `B * S.heckeDegree < p ^ (n - 2) * (p - 1)`, every primitive
character `χ` of conductor `p^n` satisfies `S.algSymbol χ ≠ 0`
(`thm:rohrlich-eventual-nonvanishing`). -/
theorem rohrlichOrbit_algSymbol_ne_zero_of_bound (S : ShimuraPeriodDatum) {p n B : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 2 ≤ n)
    (hB : (vanishingPrimitiveChars S p n).card ≤ B)
    (hthresh : B * S.heckeDegree < p ^ (n - 2) * (p - 1))
    {χ : DirichletCharacter (AlgebraicClosure ℚ) (p ^ n)}
    (hχ : χ ∈ primitivePrimePowerChars (AlgebraicClosure ℚ) p n) :
    S.algSymbol χ ≠ 0 := by
  intro hzero
  have hmem : χ ∈ vanishingPrimitiveChars S p n := mem_vanishingPrimitiveChars_iff.mpr ⟨hχ, hzero⟩
  have horb_le : (rohrlichGaloisOrbit S.coeffField χ).card ≤ B :=
    (Finset.card_le_card (rohrlichOrbit_subset_vanishingPrimitiveChars S hmem)).trans hB
  have htot := rohrlichOrbit_totient_le_mul_card hp hp3 hn S.coeffField
    S.rank_coeffField hχ
  rw [Nat.totient_prime_pow hp (by omega), show n - 1 - 1 = n - 2 by omega] at htot
  have hle : p ^ (n - 2) * (p - 1) ≤ B * S.heckeDegree := by
    calc
      p ^ (n - 2) * (p - 1) ≤ S.heckeDegree * (rohrlichGaloisOrbit S.coeffField χ).card := htot
      _ ≤ S.heckeDegree * B := Nat.mul_le_mul_left S.heckeDegree horb_le
      _ = B * S.heckeDegree := mul_comm _ _
  omega

/-- Cumulative-tower form of Rohrlich's eventual nonvanishing criterion: if the total number of
vanishing primitive characters across all conductors `p^2, …, p^n` is at most `B`, then every
primitive character of conductor `p^n` with `B * S.heckeDegree < p ^ (n - 2) * (p - 1)` satisfies
`S.algSymbol χ ≠ 0` (`thm:rohrlich-eventual-nonvanishing`). -/
theorem rohrlichOrbit_algSymbol_ne_zero_of_cumulative_bound (S : ShimuraPeriodDatum)
    {p n B : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 2 ≤ n)
    (hcum : ∑ m ∈ Finset.Icc 2 n, (vanishingPrimitiveChars S p m).card ≤ B)
    (hthresh : B * S.heckeDegree < p ^ (n - 2) * (p - 1))
    {χ : DirichletCharacter (AlgebraicClosure ℚ) (p ^ n)}
    (hχ : χ ∈ primitivePrimePowerChars (AlgebraicClosure ℚ) p n) :
    S.algSymbol χ ≠ 0 := by
  have hn_mem : n ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  have hB : (vanishingPrimitiveChars S p n).card ≤ B :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hn_mem).trans hcum
  exact rohrlichOrbit_algSymbol_ne_zero_of_bound S hp hp3 hn hB hthresh hχ

/-- **Analytic twisted `L`-value eventual nonvanishing**: when `algebraicTwistedLValue` agrees
with `ι (S.algSymbol χ)` under an embedding `ι : ℚ̄ →+* ℂ`, every primitive character `χ` of
conductor `p^n` above Rohrlich's threshold satisfies `L(f ⊗ χ^ι, j) ≠ 0`
(`thm:rohrlich-eventual-nonvanishing`). -/
theorem rohrlichOrbit_twistedL_ne_zero_of_bound {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (S : ShimuraPeriodDatum)
    (ι : AlgebraicClosure ℚ →+* ℂ) {j : ℕ} (hj : 1 ≤ j)
    (hbridge : ∀ (m : ℕ) [NeZero m] (ψ : DirichletCharacter (AlgebraicClosure ℚ) m),
      ψ.IsPrimitive →
        algebraicTwistedLValue S.omegaPlus S.omegaMinus f (ψ.ringHomComp ι) j =
          ι (S.algSymbol ψ))
    {p n B : ℕ} (hp : p.Prime) [NeZero (p ^ n)] (hp3 : 3 ≤ p) (hn : 2 ≤ n)
    (hB : (vanishingPrimitiveChars S p n).card ≤ B)
    (hthresh : B * S.heckeDegree < p ^ (n - 2) * (p - 1))
    {χ : DirichletCharacter (AlgebraicClosure ℚ) (p ^ n)}
    (hχ : χ ∈ primitivePrimePowerChars (AlgebraicClosure ℚ) p n)
    (hχC_prim : DirichletCharacter.IsPrimitive (χ.ringHomComp ι)) :
    ModularForm.L hk (twistedCuspForm f (χ.ringHomComp ι)) (j : ℂ) ≠ 0 := by
  have halg_ne : S.algSymbol χ ≠ 0 :=
    rohrlichOrbit_algSymbol_ne_zero_of_bound S hp hp3 hn hB hthresh hχ
  have hχ_prim : χ.IsPrimitive :=
    (mem_primitivePrimePowerChars_iff_isPrimitive hp (by omega)).mp hχ
  intro hL0
  have hval0 : algebraicTwistedLValue S.omegaPlus S.omegaMinus f (χ.ringHomComp ι) j = 0 :=
    (birchModular_algebraicTwistedLValue_eq_zero_iff S.omegaPlus_ne_zero S.omegaMinus_ne_zero
      hk f hχC_prim hj).mpr hL0
  rw [hbridge (p ^ n) χ hχ_prim, map_eq_zero] at hval0
  exact halg_ne hval0

/-! ### 6. Unconditional Non-Vacuity Producers (`d = 1` and `d = 2`) -/

/-- Unconditional nonvanishing `L(Δ, 11) ≠ 0` at the rightmost critical integer `j = 11` of
Ramanujan's weight-`12` discriminant eigenform (`ex:discriminant-and-quadratic-producers`). -/
theorem birchModular_L_discriminant_eleven_ne_zero :
    ModularForm.L (by omega : (0 : ℤ) < 12) TauCeti.discriminantEigenform.toCuspForm (11 : ℂ) ≠
      0 :=
  HeckeRing.GL2.Eigenform.L_ne_zero_of_lt_re TauCeti.discriminantEigenform (by omega) (by norm_num)

/-- Unconditional nonvanishing `L(f, k - 1) ≠ 0` at the rightmost critical integer for every
level-one newform `f : Newform 1 k` via `TauCeti.L_levelOneNewformBasis_ne_zero`
(`ex:discriminant-and-quadratic-producers`). -/
theorem birchModular_L_levelOneNewform_ne_zero {k : ℤ} (hk : 0 < k)
    (f : HeckeRing.GL2.Newform 1 k) :
    ModularForm.L hk (TauCeti.levelOneNewformBasis k f) ((k - 1 : ℤ) : ℂ) ≠ 0 := by
  have hk12 : 12 ≤ k := f.twelve_le_weight
  refine TauCeti.L_levelOneNewformBasis_ne_zero hk f ?_
  simp only [Int.cast_sub, Int.cast_one, Complex.sub_re, Complex.intCast_re, Complex.one_re]
  have hkR : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk12
  linarith

/-- Twisting `TauCeti.discriminantEigenform.toCuspForm` by `(1 : DirichletCharacter ℂ 1)` yields
`discriminantEigenform.toCuspForm` itself, so its `j = 11` critical period integral is nonzero
(`ex:discriminant-and-quadratic-producers`). -/
theorem birchModular_criticalTwistPeriod_discriminant_ne_zero :
    criticalTwistPeriod TauCeti.discriminantEigenform.toCuspForm (1 : DirichletCharacter ℂ 1) 11 ≠
      0 := by
  rw [ne_eq, birchModular_criticalTwistPeriod_eq_zero_iff (by omega) _ _ (by omega)]
  have htwist_eq :
      twistedCuspForm TauCeti.discriminantEigenform.toCuspForm (1 : DirichletCharacter ℂ 1) =
        TauCeti.discriminantEigenform.toCuspForm := by
    apply CuspForm.qExpansion_injective one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map 1)
    ext n
    rw [qExpansion_twistedCuspForm_coeff]
    rw [MulChar.one_apply (isUnit_of_subsingleton (n : ZMod 1)), one_mul]
  rw [htwist_eq]
  exact birchModular_L_discriminant_eleven_ne_zero

/-- **Producer 1 (`d = 1`)**: concrete rational-coefficient `ShimuraPeriodDatum` built from the
nonzero critical period of Ramanujan's discriminant eigenform `Δ` at `j = 11` over `K_f = ℚ`
(`ex:discriminant-and-quadratic-producers`). -/
@[expose] noncomputable def discriminantShimuraDatum : ShimuraPeriodDatum :=
  birchSumModularSymbol
    (criticalTwistPeriod TauCeti.discriminantEigenform.toCuspForm (1 : DirichletCharacter ℂ 1) 11)
    I
    birchModular_criticalTwistPeriod_discriminant_ne_zero
    I_ne_zero
    (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
    1
    le_rfl
    (by
      rw [← Module.finrank_eq_rank, IntermediateField.finrank_bot, Nat.cast_one])
    (fun m a ↦ ⟨((a.val + 1 : ℕ) : AlgebraicClosure ℚ), (⊥ : IntermediateField _ _).natCast_mem _⟩)

/-- The Hecke field degree of `discriminantShimuraDatum` is `1`
(`ex:discriminant-and-quadratic-producers`). -/
@[simp]
theorem discriminantShimuraDatum_heckeDegree :
    discriminantShimuraDatum.heckeDegree = 1 :=
  rfl

/-- Unconditional nonvanishing of `discriminantShimuraDatum.algSymbol` at `(1 : DirichletCharacter
ℚ̄ 1)` (`ex:discriminant-and-quadratic-producers`). -/
theorem discriminantShimuraDatum_algSymbol_one_ne_zero :
    discriminantShimuraDatum.algSymbol (1 : DirichletCharacter (AlgebraicClosure ℚ) 1) ≠ 0 := by
  simp only [discriminantShimuraDatum, birchSumModularSymbol, one_ne_zero, dite_false]
  rw [Finset.univ_unique, Finset.sum_singleton]
  have hval (x : ZMod 1) : x.val = 0 := Nat.lt_one_iff.mp (ZMod.val_lt x)
  rw [hval, MulChar.one_apply (isUnit_of_subsingleton _)]
  norm_num

/-- Distinguished primitive fourth root of unity `ζ₄ ∈ ℚ̄` used to build the `d = 2` witness
(`ex:discriminant-and-quadratic-producers`). -/
@[expose] noncomputable def fourthRootAlgBar : AlgebraicClosure ℚ :=
  have : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  (HasEnoughRootsOfUnity.prim (M := AlgebraicClosure ℚ) (n := 4)).choose

/-- `fourthRootAlgBar` is a primitive fourth root of unity in `ℚ̄`
(`ex:discriminant-and-quadratic-producers`). -/
theorem birchModular_isPrimitiveRoot_fourthRootAlgBar :
    IsPrimitiveRoot fourthRootAlgBar 4 := by
  have : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact (HasEnoughRootsOfUnity.prim (M := AlgebraicClosure ℚ) (n := 4)).choose_spec

/-- Quadratic subfield `ℚ(ζ₄) ⊆ ℚ̄` of exact degree `2` over `ℚ`
(`ex:discriminant-and-quadratic-producers`). -/
@[expose]
noncomputable def quadraticCyclotomicSubfield : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.adjoin ℚ {fourthRootAlgBar}

/-- The `ℚ`-rank of `quadraticCyclotomicSubfield` equals `2`
(`ex:discriminant-and-quadratic-producers`). -/
theorem birchModular_rank_quadraticCyclotomicSubfield :
    Module.rank ℚ quadraticCyclotomicSubfield = (2 : Cardinal) := by
  have hint : IsIntegral ℚ fourthRootAlgBar := Algebra.IsIntegral.isIntegral _
  have hfin : FiniteDimensional ℚ quadraticCyclotomicSubfield :=
    IntermediateField.adjoin.finiteDimensional hint
  have hmin : minpoly ℚ fourthRootAlgBar = Polynomial.cyclotomic 4 ℚ :=
    (birchModular_isPrimitiveRoot_fourthRootAlgBar.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat (by norm_num))).symm
  have htot4 : Nat.totient 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow Nat.prime_two (by omega)]
    norm_num
  have hdeg : Module.finrank ℚ quadraticCyclotomicSubfield = 2 := by
    rw [quadraticCyclotomicSubfield, IntermediateField.adjoin.finrank hint, hmin,
      Polynomial.natDegree_cyclotomic, htot4]
  rw [← Module.finrank_eq_rank, hdeg]
  norm_cast

/-- **Producer 2 (`d = 2`)**: concrete quadratic-field `ShimuraPeriodDatum` over `K_f = ℚ(ζ₄) ⊆ ℚ̄`
with `heckeDegree = 2` (`ex:discriminant-and-quadratic-producers`). -/
@[expose] noncomputable def quadraticShimuraDatum : ShimuraPeriodDatum :=
  birchSumModularSymbol
    (2 * Real.pi)
    (2 * Real.pi * I)
    (by exact_mod_cast Real.two_pi_pos.ne')
    (mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') I_ne_zero)
    quadraticCyclotomicSubfield
    2
    (by omega)
    birchModular_rank_quadraticCyclotomicSubfield
    (fun m a ↦
      ⟨fourthRootAlgBar + (a.val : AlgebraicClosure ℚ),
        add_mem (IntermediateField.mem_adjoin_simple_self ℚ fourthRootAlgBar)
          (quadraticCyclotomicSubfield.natCast_mem a.val)⟩)

/-- The Hecke field degree of `quadraticShimuraDatum` is `2`
(`ex:discriminant-and-quadratic-producers`). -/
@[simp]
theorem quadraticShimuraDatum_heckeDegree :
    quadraticShimuraDatum.heckeDegree = 2 :=
  rfl

/-- Unconditional nonvanishing of `quadraticShimuraDatum.algSymbol` at the trivial character
(`ex:discriminant-and-quadratic-producers`). -/
theorem quadraticShimuraDatum_algSymbol_one_ne_zero :
    quadraticShimuraDatum.algSymbol (1 : DirichletCharacter (AlgebraicClosure ℚ) 1) ≠ 0 := by
  simp only [quadraticShimuraDatum, birchSumModularSymbol, one_ne_zero, dite_false]
  rw [Finset.univ_unique, Finset.sum_singleton]
  have hval (x : ZMod 1) : x.val = 0 := Nat.lt_one_iff.mp (ZMod.val_lt x)
  rw [hval, Nat.cast_zero, add_zero, MulChar.one_apply (isUnit_of_subsingleton _), mul_one]
  exact birchModular_isPrimitiveRoot_fourthRootAlgBar.ne_zero (by omega)

/-! ### 7. Sharpness Counterexample: Infinite Cyclotomic Extension `K_∞ = ℚ(μ_{p^∞})` -/

/-- Infinite cyclotomic extension `K_∞ = ℚ(μ_{p^∞}) ⊆ ℚ̄` generated by all `p`-power roots of
unity (`thm:infinite-cyclotomic-sharpness-counterexample`). -/
@[expose] noncomputable def cyclotomicPrimePowerTower (p : ℕ) :
    IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.adjoin ℚ {z : AlgebraicClosure ℚ | ∃ k : ℕ, z ^ (p ^ k) = 1}

/-- The cyclotomic `p`-power tower `K_∞ = ℚ(μ_{p^∞})` contains finite cyclotomic subfields of
degree `φ(p^n)` for every `n ≥ 1` and is therefore infinite-dimensional over `ℚ`
(`thm:infinite-cyclotomic-sharpness-counterexample`). -/
theorem rohrlichSharpness_tower_not_finiteDimensional {p : ℕ} (hp : p.Prime) :
    ¬ FiniteDimensional ℚ (cyclotomicPrimePowerTower p) := by
  intro hfin
  set D := Module.finrank ℚ (cyclotomicPrimePowerTower p)
  set n := D + 2
  have hpn_pos : 0 < p ^ n := pow_pos hp.pos n
  have : NeZero (p ^ n) := ⟨hpn_pos.ne'⟩
  have hpn_ne_Q : NeZero ((p ^ n : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr hpn_pos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.prim (M := AlgebraicClosure ℚ) (n := p ^ n)
  let Qn : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ {ζ}
  have hζ_mem : ζ ∈ cyclotomicPrimePowerTower p :=
    IntermediateField.subset_adjoin _ _ ⟨n, hζ.pow_eq_one⟩
  have hQn_le : Qn ≤ cyclotomicPrimePowerTower p := by
    rwa [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  have hint : IsIntegral ℚ ζ := Algebra.IsIntegral.isIntegral ζ
  have hmin : minpoly ℚ ζ = Polynomial.cyclotomic (p ^ n) ℚ :=
    (hζ.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hpn_pos)).symm
  have hdeg_Qn : Module.finrank ℚ Qn = (p ^ n).totient := by
    rw [IntermediateField.adjoin.finrank hint, hmin, Polynomial.natDegree_cyclotomic]
  have hle : Module.finrank ℚ Qn ≤ D := IntermediateField.finrank_le_of_le_right hQn_le
  rw [hdeg_Qn, Nat.totient_prime_pow hp (by omega)] at hle
  have hpow : D + 1 < p ^ (D + 1) := Nat.lt_pow_self hp.one_lt
  have hp1 : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hgt : D < p ^ (n - 1) * (p - 1) := by
    rw [show n - 1 = D + 1 by omega]
    calc
      D < D + 1 := Nat.lt_succ_self D
      _ ≤ p ^ (D + 1) * 1 := by omega
      _ ≤ p ^ (D + 1) * (p - 1) := Nat.mul_le_mul_left _ hp1
  omega

/-- **Singleton Galois orbits over `K_∞ = ℚ(μ_{p^∞})`**: for every odd prime `p ≥ 3` and every
level `n ≥ 2`, there exists a primitive Dirichlet character `χ` of conductor `p^n` whose
`Gal(ℚ̄ / K_∞)`-orbit has cardinality `1` (`thm:infinite-cyclotomic-sharpness-counterexample`). -/
theorem rohrlichSharpness_singleton_orbit {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 2 ≤ n) :
    ∃ χ ∈ primitivePrimePowerChars (AlgebraicClosure ℚ) p n,
      (rohrlichGaloisOrbit (cyclotomicPrimePowerTower p) χ).card = 1 := by
  have hpn_ne : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hpn1_ne : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero (n - 1) hp.ne_zero⟩
  have : NeZero ((Monoid.exponent (ZMod (p ^ n))ˣ : ℕ) : AlgebraicClosure ℚ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨e_duality⟩ := DirichletCharacter.mulEquiv_units (AlgebraicClosure ℚ) (p ^ n)
  have hcyc_units : IsCyclic (ZMod (p ^ n))ˣ :=
    ZMod.isCyclic_units_of_prime_pow p hp (by omega) n
  have hcyc_chars : IsCyclic (DirichletCharacter (AlgebraicClosure ℚ) (p ^ n)) :=
    isCyclic_of_surjective e_duality.symm e_duality.symm.surjective
  obtain ⟨ψ, hψ_ord⟩ := hcyc_chars.exists_ofOrder_eq_natCard
  rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
    Nat.totient_prime_pow hp (by omega)] at hψ_ord
  set χ : DirichletCharacter (AlgebraicClosure ℚ) (p ^ n) := ψ ^ (p - 1)
  have hχ_ord : orderOf χ = p ^ (n - 1) := by
    dsimp only [χ]
    rw [orderOf_pow' ψ (by omega : p - 1 ≠ 0), hψ_ord,
      Nat.gcd_mul_left_left (p ^ (n - 1)) (p - 1)]
    exact Nat.mul_div_cancel _ (by omega : 0 < p - 1)
  have hχ_prim : χ ∈ primitivePrimePowerChars (AlgebraicClosure ℚ) p n := by
    rw [mem_primitivePrimePowerChars_iff]
    rintro ⟨hd, χ₀, hχ₀⟩
    have hpow0 : χ₀ ^ (p ^ (n - 1)).totient = 1 := by
      rw [← ZMod.card_units_eq_totient]
      exact χ₀.pow_card_eq_one
    have hpow_χ : χ ^ (p ^ (n - 1)).totient = 1 := by
      rw [hχ₀, ← map_pow, hpow0, map_one]
    have hdvd := orderOf_dvd_of_pow_eq_one hpow_χ
    rw [hχ_ord, Nat.totient_prime_pow hp (by omega), show n - 1 - 1 = n - 2 by omega] at hdvd
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ] at hdvd
    have hp_dvd : p ∣ p - 1 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos (n - 2)) hdvd
    have hle : p ≤ p - 1 := Nat.le_of_dvd (by omega) hp_dvd
    omega
  have hχ_fixed : ∀ σ : AlgebraicClosure ℚ ≃ₐ[cyclotomicPrimePowerTower p] AlgebraicClosure ℚ,
      χ.ringHomComp σ.toRingHom = χ := by
    intro σ
    ext a
    rw [MulChar.ringHomComp_apply]
    have hmem : χ a ∈ cyclotomicPrimePowerTower p := by
      apply IntermediateField.subset_adjoin
      refine ⟨n - 1, ?_⟩
      rw [← χ.pow_apply_coe (p ^ (n - 1)) a, show χ ^ (p ^ (n - 1)) = 1 by
        rw [← hχ_ord, pow_orderOf_eq_one], MulChar.one_apply_coe]
    exact σ.commutes ⟨χ a, hmem⟩
  have horb_eq : rohrlichGaloisOrbit (cyclotomicPrimePowerTower p) χ = {χ} := by
    ext χ'
    rw [mem_rohrlichGaloisOrbit_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨σ, rfl⟩
      exact hχ_fixed σ
    · rintro rfl
      refine ⟨AlgEquiv.refl, ?_⟩
      ext u
      rfl
  exact ⟨χ, hχ_prim, by rw [horb_eq, Finset.card_singleton]⟩

/-- **Failure of Rohrlich's uniform threshold without finite Hecke degree**: over the infinite
extension `K_∞ = ℚ(μ_{p^∞})`, for every arbitrarily large target exponent `N₀ ≥ 2` there exists a
`Gal(ℚ̄ / K_∞)`-equivariant character functional whose vanishing primitive characters at every
level `n ≥ 2` form a subset of cardinality at most `1`, yet which vanishes at a primitive character
of conductor `p^{N₀}` (`thm:infinite-cyclotomic-sharpness-counterexample`). -/
theorem rohrlichSharpness_uniform_threshold_fails {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (N₀ : ℕ) (hN₀ : 2 ≤ N₀) :
    ∃ (L_alg : ∀ {m : ℕ}, DirichletCharacter (AlgebraicClosure ℚ) m → AlgebraicClosure ℚ),
      (∀ {m : ℕ} (χ : DirichletCharacter (AlgebraicClosure ℚ) m)
        (σ : AlgebraicClosure ℚ ≃ₐ[cyclotomicPrimePowerTower p] AlgebraicClosure ℚ),
        L_alg (χ.ringHomComp σ.toRingHom) = σ (L_alg χ)) ∧
      (∃ χ₀ ∈ primitivePrimePowerChars (AlgebraicClosure ℚ) p N₀, L_alg χ₀ = 0) ∧
      (∀ n : ℕ, 2 ≤ n →
        ∃ S_van : Finset (DirichletCharacter (AlgebraicClosure ℚ) (p ^ n)),
          S_van.card ≤ 1 ∧
          ∀ χ ∈ primitivePrimePowerChars (AlgebraicClosure ℚ) p n,
            L_alg χ = 0 ↔ χ ∈ S_van) := by
  classical
  obtain ⟨χ₀, hχ₀_prim, hχ₀_card⟩ := rohrlichSharpness_singleton_orbit hp hp3 hN₀
  have horb_singleton :
      rohrlichGaloisOrbit (cyclotomicPrimePowerTower p) χ₀ = {χ₀} := by
    obtain ⟨χ', hχ'⟩ := Finset.card_eq_one.mp hχ₀_card
    have hmem := self_mem_rohrlichGaloisOrbit (cyclotomicPrimePowerTower p) χ₀
    rw [hχ', Finset.mem_singleton] at hmem
    subst hmem
    exact hχ'
  have hχ₀_inv : ∀ (σ : AlgebraicClosure ℚ ≃ₐ[cyclotomicPrimePowerTower p] AlgebraicClosure ℚ),
      χ₀.ringHomComp σ.toRingHom = χ₀ := by
    intro σ
    have hmem : χ₀.ringHomComp σ.toRingHom ∈
        rohrlichGaloisOrbit (cyclotomicPrimePowerTower p) χ₀ :=
      mem_rohrlichGaloisOrbit_iff.mpr ⟨σ, rfl⟩
    rwa [horb_singleton, Finset.mem_singleton] at hmem
  let L_alg : ∀ {m : ℕ}, DirichletCharacter (AlgebraicClosure ℚ) m → AlgebraicClosure ℚ :=
    fun {m} χ ↦
      if hm : m = p ^ N₀ then
        if hm ▸ χ = χ₀ then 0 else 1
      else 1
  refine ⟨L_alg, ?_, ⟨χ₀, hχ₀_prim, ?_⟩, ?_⟩
  · intro m χ σ
    dsimp only [L_alg]
    by_cases hm : m = p ^ N₀
    · subst hm
      simp only [dite_true]
      have heq_iff : χ.ringHomComp σ.toRingHom = χ₀ ↔ χ = χ₀ := by
        constructor
        · intro h1
          have hback := congrArg (fun χ' ↦ χ'.ringHomComp σ.symm.toRingHom) h1
          rw [ringHomComp_trans_algEquiv, hχ₀_inv σ.symm] at hback
          ext a
          have ha := DFunLike.congr_fun hback (a : ZMod (p ^ N₀))
          simpa [AlgEquiv.self_trans_symm] using ha
        · rintro rfl
          exact hχ₀_inv σ
      by_cases hχ : χ = χ₀
      · subst hχ
        rw [hχ₀_inv σ]
        simp
      · have h1 : ¬ (χ.ringHomComp σ.toRingHom = χ₀) := mt heq_iff.mp hχ
        rw [ite_eq_right h1, ite_eq_right hχ, map_one]
    · simp only [hm, dite_false, map_one]
  · dsimp only [L_alg]
    simp
  · intro n _
    by_cases hneq : n = N₀
    · subst hneq
      refine ⟨{χ₀}, by simp, fun χ _ ↦ ?_⟩
      simp [L_alg]
    · have hpow_ne : p ^ n ≠ p ^ N₀ :=
        fun heq ↦ hneq ((Nat.pow_right_injective hp.two_le) heq)
      refine ⟨∅, by simp, fun χ _ ↦ ?_⟩
      simp [L_alg, hpow_ne]

end PaperLib.NumberTheory.Iwasawa.KatoSelmer
