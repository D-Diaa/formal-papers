/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Modular
public import PaperLib.NumberTheory.Iwasawa.KatoSelmer.HeckeEulerPoly
public import PaperLib.NumberTheory.ModularityLifting.SerreModularity.Defs
public import PaperLib.NumberTheory.ModularForms.ModularSymbols.RationalPeriodDescent
public import TauCeti.NumberTheory.ModularForms.Degeneracy
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Degeneracy
public import TauCeti.NumberTheory.ModularForms.LFunction.Period
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Hecke
public import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
public import TauCeti.NumberTheory.ModularForms.Newforms.NumberField
public import TauCeti.NumberTheory.ModularForms.Newforms.Satake

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis
import TauCeti.NumberTheory.ModularForms.LevelOne.LFunction

/-!
# Horizontal Modular-Symbol Degeneracy Pushforwards and Hecke Euler Factorization

Formalizes the integral modular-symbol degeneracy pushforwards $\pi_{1,*}$ and $\pi_{d,*}$ along
$Y_1(L) \to Y_1(M)$, their exact period-map adjointness with the level-raising operators $V_1$ and
$V_d$, the Birch–Manin winding-symbol Mellin–Gamma period formula across $1 \le j \le k - 1$, and
the integral Hecke–degeneracy correspondence pushforward matching K. Kato's algebraic Euler factor
(*Astérisque* **295**, 2004, §1.9, Prop. 2.4, Thm. 4.6, and Thm. 5.6).

## Main declarations

* Siegel cusp smoothing arithmetic: `smoothingFactorTwelve`, `canonicalAuxModulus`,
  `canonicalSmoothingInt`, `canonicalSmoothingInt_and_ground_values`.
* Winding symbols, diamond & Hecke period actions: `towerWindingMonomial`, `towerWindingSymbol`,
  `untwistedBasePeriod`, `periodMap_heckeTSymbol_towerWindingSymbol`,
  `periodMap_diamondSymbol_newform`, `periodMap_hecke_sub_one_sub_diamond`.
* Algebraic $K_f$-valued, Satake, and radical Euler polynomials: `newformCharAlg`,
  `newformHeckePolyAlg`, `localPushforwardFactorAlg`, `localPushforwardFactor`,
  `localPushforwardFactor_eq_satake_prod`, `radicalPushforwardFactorAlg`,
  `radicalPushforwardFactor`.
* Integral modular-symbol degeneracy & Hecke correspondence pushforwards:
  `naturalDegeneracySymbol`, `twistedDegeneracySymbol`,
  `periodMap_levelRaise_one_eq_naturalDegeneracySymbol`,
  `periodMap_levelRaise_eq_twistedDegeneracySymbol`, `degeneracySymbol_towerWindingSymbol`,
  `periodMap_levelRaise_towerWindingSymbol`, `heckeDegeneracyPushforwardSymbol`,
  `badHeckeDegeneracyPushforwardSymbol`, `heckeDegeneracyPushforward_period_eq_eulerFactor`.
* Closed ground arithmetic producers & sharpness counterexamples on $\Delta$:
  `discriminant_localPushforwardFactor_two_three`, `twistedDegeneracySymbol_exponent_sharpness`,
  `ramified_prime_radical_counterexample`, `zero_conductor_radical_counterexample`,
  `bad_level_quadratic_term_counterexample`.
-/

public section

noncomputable section

open CongruenceSubgroup DoubleCoset Filter HeckeRing.GL2 HeckeRing.GLn Ideal IsDedekindDomain
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup ModularForm MulOpposite
open MvPolynomial NumberField OnePoint Polynomial Representation Submodule TauCeti TensorProduct
open _root_.UpperHalfPlane hiding I
open PaperLib PaperLib.NumberTheory.Iwasawa
open scoped Matrix MatrixGroups ModularForm NumberField Pointwise PowerSeries Topology ZMod

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularTowerPushforward

/-! ### 1. Twelve-Fold Siegel Cusp Smoothing Parameters -/

section ParabolicCuspSmoothing

/-- Cusp smoothing factor $(c^2 - 1) / 12$ (`\label{esk-mtp:def-smoothing-factor}`). -/
def smoothingFactorTwelve (c : ℕ) : ℂ := ((c : ℂ) ^ 2 - 1) / 12

/-- Unfolding identity for `smoothingFactorTwelve` (`\label{esk-mtp:def-smoothing-factor}`). -/
theorem smoothingFactorTwelve_def (c : ℕ) :
    smoothingFactorTwelve c = ((c : ℂ) ^ 2 - 1) / 12 := by rfl

/-- Non-vanishing for $c \ge 2$ (`\label{esk-mtp:thm-smoothing-factor-props}`). -/
theorem smoothingFactorTwelve_ne_zero {c : ℕ} (hc : 2 ≤ c) : smoothingFactorTwelve c ≠ 0 := by
  rw [smoothingFactorTwelve_def]
  have hc_real : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hpos : (0 : ℝ) < ((c : ℝ) ^ 2 - 1) / 12 := by nlinarith
  have hcast : (((((c : ℝ) ^ 2 - 1) / 12 : ℝ)) : ℂ) = ((c : ℂ) ^ 2 - 1) / 12 := by
    push_cast
    ring
  rw [← hcast]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-- Evaluation at $6 M + 1$ (`\label{esk-mtp:thm-smoothing-factor-props}`). -/
theorem smoothingFactorTwelve_six_mul_add_one (M : ℕ) :
    smoothingFactorTwelve (6 * M + 1) = (M : ℂ) * (3 * (M : ℂ) + 1) := by
  rw [smoothingFactorTwelve_def]
  push_cast
  ring

/-- Canonical auxiliary modulus $\max(n, 2) \ge 2$ (`\label{esk-mtp:def-smoothing-factor}`). -/
def canonicalAuxModulus (n : ℕ) : ℕ := max n 2

/-- Lower bound $2 \le \max(n, 2)$ (`\label{esk-mtp:thm-smoothing-factor-props}`). -/
theorem two_le_canonicalAuxModulus (n : ℕ) : 2 ≤ canonicalAuxModulus n := le_max_right n 2

/-- Canonical coprime smoothing integer $6 M + 1$ (`\label{esk-mtp:def-smoothing-factor}`). -/
def canonicalSmoothingInt (M : ℕ) : ℕ := 6 * M + 1

/-- Coprimality, positivity, and ground values (`\label{esk-mtp:thm-smoothing-factor-props}`). -/
theorem canonicalSmoothingInt_and_ground_values (M : ℕ) :
    Nat.Coprime (canonicalSmoothingInt M) (6 * M) ∧
      (1 ≤ M → 2 ≤ canonicalSmoothingInt M ∧
        smoothingFactorTwelve (canonicalSmoothingInt M) ≠ 0) ∧
      smoothingFactorTwelve 5 = 2 ∧ smoothingFactorTwelve 7 = 4 ∧
      smoothingFactorTwelve (canonicalSmoothingInt (canonicalAuxModulus 1)) = 14 := by
  have hcop : Nat.Coprime (canonicalSmoothingInt M) (6 * M) := by
    rw [canonicalSmoothingInt]
    exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (6 * M))).symm
  have hle : 1 ≤ M → 2 ≤ canonicalSmoothingInt M := fun hM ↦ by
    rw [canonicalSmoothingInt]
    omega
  refine ⟨hcop, fun hM ↦ ⟨hle hM, smoothingFactorTwelve_ne_zero (hle hM)⟩, ?_, ?_, ?_⟩
  · rw [smoothingFactorTwelve_def]
    norm_num
  · rw [smoothingFactorTwelve_def]
    norm_num
  · have hmod : canonicalAuxModulus 1 = 2 := by
      rw [canonicalAuxModulus]
      omega
    rw [hmod, canonicalSmoothingInt, smoothingFactorTwelve_six_mul_add_one]
    norm_num

end ParabolicCuspSmoothing

/-! ### 2. Birch–Manin Critical Winding Modular Symbols and Hecke–Diamond Period Actions -/

section CriticalWindingPeriod

/-- Homogeneous degree-$(k - 2)$ monomial $X_0^{j - 1} X_1^{k - 1 - j}$
(`\label{esk-mtp:def-winding-symbol}`). -/
def towerWindingMonomial (k j : ℕ) (hj_lo : 1 ≤ j) (hj_hi : j ≤ k - 1) :
    homogeneousSubmodule (Fin 2) ℤ (k - 2) :=
  ⟨(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ (j - 1) *
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ (k - 1 - j), by
    rw [mem_homogeneousSubmodule]
    have h0 := (isHomogeneous_X ℤ (0 : Fin 2)).pow (j - 1)
    have h1 := (isHomogeneous_X ℤ (1 : Fin 2)).pow (k - 1 - j)
    have hdeg : 1 * (j - 1) + 1 * (k - 1 - j) = k - 2 := by omega
    exact hdeg ▸ h0.mul h1⟩

/-- Coercion of `towerWindingMonomial` (`\label{esk-mtp:def-winding-symbol}`). -/
@[simp] theorem coe_towerWindingMonomial (k j : ℕ) (hj_lo : 1 ≤ j) (hj_hi : j ≤ k - 1) :
    ((towerWindingMonomial k j hj_lo hj_hi : homogeneousSubmodule (Fin 2) ℤ (k - 2)) :
      MvPolynomial (Fin 2) ℤ) =
      (MvPolynomial.X (0 : Fin 2)) ^ (j - 1) * (MvPolynomial.X (1 : Fin 2)) ^ (k - 1 - j) := by
  rfl

/-- Non-vanishing of `towerWindingMonomial` (`\label{esk-mtp:thm-winding-period}`). -/
theorem towerWindingMonomial_ne_zero {k j : ℕ} (hj_lo : 1 ≤ j) (hj_hi : j ≤ k - 1) :
    towerWindingMonomial k j hj_lo hj_hi ≠ 0 := fun h0 ↦ by
  have heval : MvPolynomial.aeval (![(1 : ℂ), 1])
      ((towerWindingMonomial k j hj_lo hj_hi :
        homogeneousSubmodule (Fin 2) ℤ (k - 2)) : MvPolynomial (Fin 2) ℤ) = 0 := by
    rw [h0, Submodule.coe_zero, map_zero]
  rw [coe_towerWindingMonomial] at heval
  simp only [map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_pow, mul_one] at heval
  exact one_ne_zero heval

/-- Integral winding symbol $\{\infty, 0\} \otimes X_0^{j - 1} X_1^{k - 1 - j}$
(`\label{esk-mtp:def-winding-symbol}`). -/
def towerWindingSymbol (N : ℕ) {k j : ℕ} (hj_lo : 1 ≤ j) (hj_hi : j ≤ k - 1) :
    ModularSymbols ℤ (Gamma1 N) (k - 2) :=
  ModularSymbols.symbol (Gamma1 N) ∞ ((0 : ℚ) : OnePoint ℚ) (towerWindingMonomial k j hj_lo hj_hi)

/-- Unfolding identity for `towerWindingSymbol` (`\label{esk-mtp:def-winding-symbol}`). -/
theorem towerWindingSymbol_def (N : ℕ) {k j : ℕ} (hj_lo : 1 ≤ j) (hj_hi : j ≤ k - 1) :
    towerWindingSymbol N hj_lo hj_hi =
      ModularSymbols.symbol (Gamma1 N) ∞ ((0 : ℚ) : OnePoint ℚ)
        (towerWindingMonomial k j hj_lo hj_hi) := by rfl

/-- Untwisted geodesic cusp period (`\label{esk-mtp:def-winding-symbol}`). -/
def untwistedBasePeriod {N : ℕ} {k : ℤ} (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (j : ℕ) : ℂ :=
  TauCeti.cuspIntegral (fun τ : ℍ ↦ g τ * (τ : ℂ) ^ (j - 1)) ((0 : ℚ) : OnePoint ℚ) ∞

/-- Unfolding identity for `untwistedBasePeriod` (`\label{esk-mtp:def-winding-symbol}`). -/
theorem untwistedBasePeriod_def {N : ℕ} {k : ℤ}
    (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (j : ℕ) :
    untwistedBasePeriod g j =
      TauCeti.cuspIntegral (fun τ : ℍ ↦ g τ * (τ : ℂ) ^ (j - 1)) ((0 : ℚ) : OnePoint ℚ) ∞ := by
  rfl

/-- Period integrand on `towerWindingMonomial` (`\label{esk-mtp:thm-winding-period}`). -/
theorem periodIntegrand_towerWindingMonomial (g : ℍ → ℂ) {k j : ℕ}
    (hj_lo : 1 ≤ j) (hj_hi : j ≤ k - 1) (τ : ℍ) :
    ModularSymbols.periodIntegrand g (towerWindingMonomial k j hj_lo hj_hi) τ =
      g τ * (τ : ℂ) ^ (j - 1) := by
  rw [ModularSymbols.periodIntegrand_apply, coe_towerWindingMonomial]
  simp only [map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_pow, mul_one]

/-- Pairing `towerWindingSymbol` via `periodMap` (`\label{esk-mtp:thm-winding-period}`). -/
theorem periodMap_towerWindingSymbol_eq_untwistedBasePeriod {N : ℕ} [NeZero N] {k : ℕ} (hk : 2 ≤ k)
    (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {j : ℕ} (hj_lo : 1 ≤ j) (hj_hi : j ≤ k - 1) :
    ModularSymbols.periodMap ℤ (Gamma1 N) (by omega : (k : ℤ) = (k - 2 : ℕ) + 2) g
        (towerWindingSymbol N hj_lo hj_hi) = untwistedBasePeriod g j := by
  rw [towerWindingSymbol_def, ModularSymbols.periodMap_symbol, untwistedBasePeriod_def,
    funext (periodIntegrand_towerWindingMonomial g hj_lo hj_hi)]

private theorem neg_two_pi_I_pow_ne_zero (j : ℕ) : (-2 * Real.pi * Complex.I) ^ j ≠ 0 := by
  refine pow_ne_zero j (mul_ne_zero (mul_ne_zero ?_ ?_) Complex.I_ne_zero)
  · norm_num
  · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

/-- **Exact Mellin–Gamma Base Period Formula** (`\label{esk-mtp:thm-winding-period}`). -/
theorem untwistedBasePeriod_eq_gamma_div_mul_L {N : ℕ} [NeZero N] {k : ℤ} (hk0 : 0 < k)
    (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) {j : ℕ} (hj_lo : 1 ≤ j) :
    untwistedBasePeriod g j =
      Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j * ModularForm.L hk0 g (j : ℂ) := by
  rw [untwistedBasePeriod_def, TauCeti.cuspIntegral_mul_pow_zero_infty_eq_L hk0 g (j - 1)]
  have hj_nat : j - 1 + 1 = j := Nat.sub_add_cancel hj_lo
  have hj_cast : ((j - 1 : ℕ) + 1 : ℂ) = (j : ℂ) := by exact_mod_cast hj_nat
  rw [hj_nat, hj_cast, ← hj_cast, Complex.Gamma_nat_eq_factorial]

/-- Non-vanishing iff $L(g, j) \ne 0$ (`\label{esk-mtp:thm-winding-period}`). -/
theorem untwistedBasePeriod_ne_zero_iff {N : ℕ} [NeZero N] {k : ℤ} (hk0 : 0 < k)
    (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) {j : ℕ} (hj_lo : 1 ≤ j) :
    untwistedBasePeriod g j ≠ 0 ↔ ModularForm.L hk0 g (j : ℂ) ≠ 0 := by
  rw [untwistedBasePeriod_eq_gamma_div_mul_L hk0 g hj_lo]
  have hgam : Complex.Gamma (j : ℂ) ≠ 0 := by
    have hj_cast : (j : ℂ) = ((j - 1 : ℕ) : ℂ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hj_lo).symm
    rw [hj_cast, Complex.Gamma_nat_eq_factorial (j - 1)]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - 1))
  exact mul_ne_zero_iff_left (div_ne_zero hgam (neg_two_pi_I_pow_ne_zero j))

/-- **Modular-Symbol Period and $T_\ell$ Action** (`\label{esk-mtp:thm-winding-period}`). -/
theorem periodMap_heckeTSymbol_towerWindingSymbol {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (hk0 : 0 < (k : ℤ))
    {j : ℕ} (hj_lo : 1 ≤ j) (hj_hi : j ≤ k - 1) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
    ModularSymbols.periodMap ℤ (Gamma1 N) (by omega : (k : ℤ) = (k - 2 : ℕ) + 2) f.toCuspForm
        (towerWindingSymbol N hj_lo hj_hi) =
      Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j *
        ModularForm.L hk0 f.toCuspForm (j : ℂ) ∧
    ModularSymbols.periodMap ℤ (Gamma1 N) (by omega : (k : ℤ) = (k - 2 : ℕ) + 2) f.toCuspForm
        (ModularSymbols.heckeTSymbol ℤ (k - 2) N ℓ (towerWindingSymbol N hj_lo hj_hi)) =
      ((Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) : ℂ) *
        untwistedBasePeriod f.toCuspForm j := by
  intro _
  refine ⟨?_, ?_⟩
  · rw [periodMap_towerWindingSymbol_eq_untwistedBasePeriod hk f.toCuspForm hj_lo hj_hi,
      untwistedBasePeriod_eq_gamma_div_mul_L hk0 f.toCuspForm hj_lo]
  · have hcomm := ModularSymbols.periodMap_heckeTCuspNat (R := ℤ) N ℓ
      (by omega : (k : ℤ) = (k - 2 : ℕ) + 2) f.toCuspForm
    have happ := LinearMap.congr_fun hcomm (towerWindingSymbol N hj_lo hj_hi)
    rw [LinearMap.comp_apply] at happ
    rw [← happ, f.heckeTCuspNat_eq_qExpansion_coeff_smul hℓ, LinearMap.map_smul,
      LinearMap.smul_apply, smul_eq_mul, Matrix.GeneralLinearGroup.coe_newformCoeffInt,
      periodMap_towerWindingSymbol_eq_untwistedBasePeriod hk f.toCuspForm hj_lo hj_hi]

/-- **Diamond Operator Period Eigenvalue Identity**: for any newform $f \in \mathrm{Newform}(N, k)$
($k \ge 2$), unit $d \in (\mathbb{Z} / N \mathbb{Z})^\times$, and symbol
$x \in \mathbb{M}_{k - 2}(\Gamma_1(N); \mathbb{Z})$, `periodMap` evaluates $\langle d \rangle x$ to
$\chi_f(d) \Phi_f(x)$ (`\label{esk-mtp:thm-winding-period}`). -/
theorem periodMap_diamondSymbol_newform {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (d : (ZMod N)ˣ)
    (x : ModularSymbols ℤ (Gamma1 N) (k - 2)) :
    ModularSymbols.periodMap ℤ (Gamma1 N) (by omega : (k : ℤ) = (k - 2 : ℕ) + 2) f.toCuspForm
        (ModularSymbols.diamondSymbol ℤ (k - 2) N d x) =
      ((Matrix.GeneralLinearGroup.newformCharInt f d : TauCeti.CoefficientField f) : ℂ) *
        ModularSymbols.periodMap ℤ (Gamma1 N) (by omega : (k : ℤ) = (k - 2 : ℕ) + 2)
          f.toCuspForm x := by
  have hcomm := ModularSymbols.periodMap_diamondOpCusp (R := ℤ) N d
    (by omega : (k : ℤ) = (k - 2 : ℕ) + 2) f.toCuspForm
  have happ := LinearMap.congr_fun hcomm x
  rw [LinearMap.comp_apply] at happ
  rw [← happ, diamondOpCusp_apply_of_mem_cuspFormCharSpace (k : ℤ) f.χ d f.mem_charSpace,
    LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul,
    Matrix.GeneralLinearGroup.coe_newformCharInt]

/-- **Kato Prop. 2.4 Integral Hecke–Diamond Operator Identity**: for any prime $\ell \nmid N$ and
modular symbol $x \in \mathbb{M}_{k - 2}(\Gamma_1(N); \mathbb{Z})$, the integral operator
$T_\ell - 1 - \ell^{k - 1} \langle \ell \rangle$ acts under $\Phi_f$ by the algebraic eigenvalue
$a_\ell(f) - 1 - \chi_f(\ell) \ell^{k - 1}$ (`\label{esk-mtp:thm-winding-period}`). -/
theorem periodMap_hecke_sub_one_sub_diamond {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hcop : Nat.Coprime ℓ N) (x : ModularSymbols ℤ (Gamma1 N) (k - 2)) :
    let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
    ModularSymbols.periodMap ℤ (Gamma1 N) (by omega : (k : ℤ) = (k - 2 : ℕ) + 2) f.toCuspForm
        (ModularSymbols.heckeTSymbol ℤ (k - 2) N ℓ x - x -
          (ℓ : ℤ) ^ (k - 1) • ModularSymbols.diamondSymbol ℤ (k - 2) N
            (ZMod.unitOfCoprime ℓ hcop) x) =
      (((Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) : ℂ) - 1 -
        ((Matrix.GeneralLinearGroup.newformCharInt f (ZMod.unitOfCoprime ℓ hcop) :
          TauCeti.CoefficientField f) : ℂ) * (ℓ : ℂ) ^ (k - 1)) *
        ModularSymbols.periodMap ℤ (Gamma1 N) (by omega : (k : ℤ) = (k - 2 : ℕ) + 2)
          f.toCuspForm x := by
  intro _
  have hcomm := ModularSymbols.periodMap_heckeTCuspNat (R := ℤ) N ℓ
    (by omega : (k : ℤ) = (k - 2 : ℕ) + 2) f.toCuspForm
  have happ := LinearMap.congr_fun hcomm x
  rw [LinearMap.comp_apply] at happ
  rw [map_sub, map_sub, map_zsmul, ← happ, f.heckeTCuspNat_eq_qExpansion_coeff_smul hℓ,
    LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul,
    Matrix.GeneralLinearGroup.coe_newformCoeffInt,
    periodMap_diamondSymbol_newform f hk (ZMod.unitOfCoprime ℓ hcop) x, zsmul_eq_mul]
  push_cast
  ring

end CriticalWindingPeriod

/-! ### 3. Algebraic $K_f$-Valued, Satake, and Radical Hecke Pushforward Polynomials -/

section HeckePushforwardPolynomials

/-- Algebraic nebentypus (`\label{esk-mtp:def-hecke-pushforward-poly}`). -/
def newformCharAlg {N : ℕ} [NeZero N] {k : ℤ} (f : HeckeRing.GL2.Newform N k) (ℓ : ℕ) :
    TauCeti.CoefficientField f :=
  if hcop : Nat.Coprime ℓ N then
    (Matrix.GeneralLinearGroup.newformCharInt f (ZMod.unitOfCoprime ℓ hcop) :
      TauCeti.CoefficientField f)
  else 0

/-- Evaluation at $\gcd(\ell, N) = 1$ (`\label{esk-mtp:thm-hecke-poly-factorization}`). -/
theorem newformCharAlg_of_coprime {N : ℕ} [NeZero N] {k : ℤ} (f : HeckeRing.GL2.Newform N k)
    {ℓ : ℕ} (hcop : Nat.Coprime ℓ N) :
    newformCharAlg f ℓ =
      (Matrix.GeneralLinearGroup.newformCharInt f (ZMod.unitOfCoprime ℓ hcop) :
        TauCeti.CoefficientField f) := by
  rw [newformCharAlg]
  split_ifs
  rfl

private theorem newformCharAlg_of_not_coprime {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) {ℓ : ℕ} (hncop : ¬ Nat.Coprime ℓ N) :
    newformCharAlg f ℓ = 0 := by simp only [newformCharAlg, hncop, ↓reduceDIte]

/-- Complex coercion of `newformCharAlg` (`\label{esk-mtp:thm-hecke-poly-factorization}`). -/
@[simp] theorem coe_newformCharAlg_eq_dirichletLift {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (ℓ : ℕ) :
    ((newformCharAlg f ℓ : TauCeti.CoefficientField f) : ℂ) = f.dirichletLift ℓ := by
  by_cases hcop : Nat.Coprime ℓ N
  · rw [newformCharAlg_of_coprime f hcop, Matrix.GeneralLinearGroup.coe_newformCharInt,
      f.dirichletLift_apply_of_coprime hcop]
  · rw [newformCharAlg_of_not_coprime f hcop, ZeroMemClass.coe_zero,
      f.dirichletLift_apply_eq_zero ℓ hcop]

/-- Quadratic Hecke polynomial in $K_f[X]$ (`\label{esk-mtp:def-hecke-pushforward-poly}`). -/
def newformHeckePolyAlg {N : ℕ} [NeZero N] {k : ℕ} (f : HeckeRing.GL2.Newform N (k : ℤ))
    (hk : 2 ≤ k) (ℓ : ℕ) : Polynomial (TauCeti.CoefficientField f) :=
  KatoSelmer.abstractHeckePoly (TauCeti.CoefficientField f)
    (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f)
    (newformCharAlg f ℓ) ((ℓ : TauCeti.CoefficientField f) ^ (k - 1))

/-- Constant evaluation at $0$ (`\label{esk-mtp:thm-hecke-poly-factorization}`). -/
@[simp] theorem newformHeckePolyAlg_eval_zero {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (ℓ : ℕ) :
    (newformHeckePolyAlg f hk ℓ).eval 0 = 1 :=
  KatoSelmer.abstractHeckePoly_eval_zero _ _ _ _

private theorem abstractHeckePoly_eq_quadratic (a b c : ℂ) :
    KatoSelmer.abstractHeckePoly ℂ a b c =
      1 - Polynomial.C a * Polynomial.X + Polynomial.C (b * c) * Polynomial.X ^ 2 :=
  Polynomial.funext fun x ↦ by
    rw [KatoSelmer.abstractHeckePoly_eval]
    simp

/-- Base change to $\mathbb{C}[X]$ (`\label{esk-mtp:thm-hecke-poly-factorization}`). -/
theorem map_newformHeckePolyAlg_eq_heckeEulerPoly {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (newformHeckePolyAlg f hk ℓ).map (algebraMap (TauCeti.CoefficientField f) ℂ) =
      KatoSelmer.heckeEulerPoly f.toEigenform ℓ := by
  rw [newformHeckePolyAlg,
    KatoSelmer.abstractHeckePoly_map (algebraMap (TauCeti.CoefficientField f) ℂ),
    abstractHeckePoly_eq_quadratic, KatoSelmer.heckeEulerPoly_of_pos f.toEigenform hℓ]
  have h1 : algebraMap (TauCeti.CoefficientField f) ℂ
      (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) =
      f.toEigenform.eigenvalue ⟨ℓ, hℓ⟩ := by
    change ((Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) : ℂ) = _
    rw [Matrix.GeneralLinearGroup.coe_newformCoeffInt]
    have hq := f.toEigenform.qExpansion_coeff_eq_eigenvalue_mul_coeff_one ⟨ℓ, hℓ⟩
    rwa [f.toEigenform_qExpansion_coeff_one, mul_one, f.toEigenform_toCuspForm] at hq
  have h2 : algebraMap (TauCeti.CoefficientField f) ℂ (newformCharAlg f ℓ) =
      (MulChar.ofUnitHom f.toEigenform.χ : DirichletCharacter ℂ N) ℓ := by
    change ((newformCharAlg f ℓ : TauCeti.CoefficientField f) : ℂ) = _
    rw [coe_newformCharAlg_eq_dirichletLift, f.toEigenform_χ, f.dirichletLift_def]
  have h3 : algebraMap (TauCeti.CoefficientField f) ℂ
      ((ℓ : TauCeti.CoefficientField f) ^ (k - 1)) = (ℓ : ℂ) ^ ((k : ℤ) - 1) := by
    have hk_sub : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [← hk_sub, zpow_natCast]
    simp
  rw [h1, h2, h3]

/-- Algebraic local factor in $K_f$ (`\label{esk-mtp:def-hecke-pushforward-poly}`). -/
def localPushforwardFactorAlg {N : ℕ} [NeZero N] {k : ℕ} (f : HeckeRing.GL2.Newform N (k : ℤ))
    (hk : 2 ≤ k) (ℓ j : ℕ) : TauCeti.CoefficientField f :=
  (newformHeckePolyAlg f hk ℓ).eval (((ℓ : TauCeti.CoefficientField f) ^ j)⁻¹)

/-- Complex local factor in $\mathbb{C}$ (`\label{esk-mtp:def-hecke-pushforward-poly}`). -/
def localPushforwardFactor {N : ℕ} [NeZero N] {k : ℕ} (f : HeckeRing.GL2.Newform N (k : ℤ))
    (hk : 2 ≤ k) (ℓ j : ℕ) : ℂ :=
  ((localPushforwardFactorAlg f hk ℓ j : TauCeti.CoefficientField f) : ℂ)

/-- Coercion of `localPushforwardFactorAlg` (`\label{esk-mtp:def-hecke-pushforward-poly}`). -/
@[simp] theorem coe_localPushforwardFactorAlg {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (ℓ j : ℕ) :
    ((localPushforwardFactorAlg f hk ℓ j : TauCeti.CoefficientField f) : ℂ) =
      localPushforwardFactor f hk ℓ j := by rfl

/-- Complex expansion at $\gcd(\ell, N) = 1$ (`\label{esk-mtp:thm-hecke-poly-factorization}`). -/
theorem localPushforwardFactor_of_coprime {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) {ℓ : ℕ} (hcop : Nat.Coprime ℓ N) (j : ℕ) :
    localPushforwardFactor f hk ℓ j =
      1 - ((Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) : ℂ) *
          ((ℓ : ℂ) ^ j)⁻¹ +
        ((Matrix.GeneralLinearGroup.newformCharInt f (ZMod.unitOfCoprime ℓ hcop) :
            TauCeti.CoefficientField f) : ℂ) * (ℓ : ℂ) ^ (k - 1) * ((ℓ : ℂ) ^ (2 * j))⁻¹ := by
  rw [← coe_localPushforwardFactorAlg, localPushforwardFactorAlg, newformHeckePolyAlg,
    KatoSelmer.abstractHeckePoly_eval, newformCharAlg_of_coprime f hcop]
  have hpow : (((ℓ : TauCeti.CoefficientField f) ^ j)⁻¹) ^ 2 =
      ((ℓ : TauCeti.CoefficientField f) ^ (2 * j))⁻¹ := by
    rw [inv_pow, ← pow_mul, mul_comm j 2]
  rw [hpow]
  push_cast
  rfl

/-- Linear reduction at $\ell \mid N$ (`\label{esk-mtp:thm-hecke-poly-factorization}`). -/
theorem localPushforwardFactor_of_dvd_level {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) {ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ N)
    (j : ℕ) :
    localPushforwardFactor f hk ℓ j =
      1 - ((Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) : ℂ) *
        ((ℓ : ℂ) ^ j)⁻¹ := by
  have hncop : ¬ Nat.Coprime ℓ N := fun hc ↦ hℓ.not_dvd_one (hc ▸ Nat.dvd_gcd dvd_rfl hdvd)
  rw [← coe_localPushforwardFactorAlg, localPushforwardFactorAlg, newformHeckePolyAlg,
    KatoSelmer.abstractHeckePoly_eval, newformCharAlg_of_not_coprime f hncop, zero_mul, zero_mul,
    add_zero]
  push_cast
  rfl

/-- **Satake Linear Factorization** (`\label{esk-mtp:thm-hecke-poly-factorization}`). -/
theorem localPushforwardFactor_eq_satake_prod {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (ℓ j : ℕ) :
    localPushforwardFactor f hk ℓ j =
      ((f.satakeParameters ℓ).map fun α ↦ 1 - α * ((ℓ : ℂ) ^ j)⁻¹).prod := by
  rw [f.prod_map_one_sub_mul_satakeParameters ℓ (((ℓ : ℂ) ^ j)⁻¹),
    ← coe_localPushforwardFactorAlg, localPushforwardFactorAlg, newformHeckePolyAlg,
    KatoSelmer.abstractHeckePoly_eval]
  have hk_sub : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  push_cast
  rw [Matrix.GeneralLinearGroup.coe_newformCoeffInt, coe_newformCharAlg_eq_dirichletLift,
    ← hk_sub, zpow_natCast]

/-- Agreement with `twistedHeckePoly` at $1$ (`\label{esk-mtp:thm-hecke-poly-factorization}`). -/
theorem localPushforwardFactor_eq_twistedHeckePoly_eval_one {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) {ℓ : ℕ} (hℓ : 0 < ℓ) (j : ℕ) :
    localPushforwardFactor f hk ℓ j = (KatoSelmer.twistedHeckePoly f.toEigenform j ℓ).eval 1 := by
  rw [KatoSelmer.twistedHeckePoly_eval, mul_one,
    ← map_newformHeckePolyAlg_eq_heckeEulerPoly f hk hℓ, ← coe_localPushforwardFactorAlg,
    localPushforwardFactorAlg]
  change algebraMap (TauCeti.CoefficientField f) ℂ
      ((newformHeckePolyAlg f hk ℓ).eval (((ℓ : TauCeti.CoefficientField f) ^ j)⁻¹)) = _
  rw [← Polynomial.eval_map_apply (algebraMap (TauCeti.CoefficientField f) ℂ)]
  simp

/-- **Satake Non-Vanishing Criterion** (`\label{esk-mtp:thm-hecke-poly-factorization}`). -/
theorem localPushforwardFactor_ne_zero_iff {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) {ℓ : ℕ} (hℓ0 : ℓ ≠ 0) (j : ℕ) :
    localPushforwardFactor f hk ℓ j ≠ 0 ↔ (ℓ : ℂ) ^ j ∉ f.satakeParameters ℓ := by
  have hpow_ne : (ℓ : ℂ) ^ j ≠ 0 := pow_ne_zero j (Nat.cast_ne_zero.mpr hℓ0)
  rw [localPushforwardFactor_eq_satake_prod, ne_eq, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  refine not_congr ⟨?_, fun hmem ↦ ⟨(ℓ : ℂ) ^ j, hmem, by rw [mul_inv_cancel₀ hpow_ne, sub_self]⟩⟩
  rintro ⟨α, hmem, hsub⟩
  have hmul : α * ((ℓ : ℂ) ^ j)⁻¹ = 1 := (sub_eq_zero.mp hsub).symm
  have heq : α = (ℓ : ℂ) ^ j := by
    have h1 := congrArg (· * (ℓ : ℂ) ^ j) hmul
    rwa [mul_assoc, inv_mul_cancel₀ hpow_ne, mul_one, one_mul] at h1
  rwa [← heq]

/-- **Prime-Power Generating Identity** (`\label{esk-mtp:thm-hecke-poly-factorization}`). -/
theorem newformHeckePolyAlg_powerSeries_generating_eq_one {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (((newformHeckePolyAlg f hk ℓ).map (algebraMap (TauCeti.CoefficientField f) ℂ) :
        Polynomial ℂ) : PowerSeries ℂ) *
      PowerSeries.mk (fun r ↦ (qExpansion 1 f.toCuspForm).coeff (ℓ ^ r)) = 1 := by
  rw [map_newformHeckePolyAlg_eq_heckeEulerPoly f hk hℓ.pos]
  have hser : (fun r : ℕ ↦ (qExpansion 1 f.toCuspForm).coeff (ℓ ^ r)) =
      fun r : ℕ ↦ f.toEigenform.eigenvalue ⟨ℓ ^ r, pow_pos hℓ.pos r⟩ := funext fun r ↦ by
    have hq := f.toEigenform.qExpansion_coeff_eq_eigenvalue_mul_coeff_one ⟨ℓ ^ r, pow_pos hℓ.pos r⟩
    rwa [f.toEigenform_qExpansion_coeff_one, mul_one, f.toEigenform_toCuspForm] at hq
  rw [hser]
  exact KatoSelmer.heckeEulerPoly_mul_powerSeries_eq_one f.toEigenform hℓ

/-- Algebraic radical multiplier over `m.primeFactors` (`\label{esk-mtp:def-radical-tower}`). -/
def radicalPushforwardFactorAlg {N : ℕ} [NeZero N] {k : ℕ} (f : HeckeRing.GL2.Newform N (k : ℤ))
    (hk : 2 ≤ k) (m j : ℕ) : TauCeti.CoefficientField f :=
  ∏ q ∈ m.primeFactors, localPushforwardFactorAlg f hk q j

/-- Complex radical multiplier over `m.primeFactors` (`\label{esk-mtp:def-radical-tower}`). -/
def radicalPushforwardFactor {N : ℕ} [NeZero N] {k : ℕ} (f : HeckeRing.GL2.Newform N (k : ℤ))
    (hk : 2 ≤ k) (m j : ℕ) : ℂ :=
  ∏ q ∈ m.primeFactors, localPushforwardFactor f hk q j

/-- Coercion of `radicalPushforwardFactorAlg` (`\label{esk-mtp:thm-radical-multiplicative}`). -/
@[simp] theorem coe_radicalPushforwardFactorAlg {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (m j : ℕ) :
    ((radicalPushforwardFactorAlg f hk m j : TauCeti.CoefficientField f) : ℂ) =
      radicalPushforwardFactor f hk m j := by
  rw [radicalPushforwardFactorAlg, radicalPushforwardFactor]
  change (TauCeti.CoefficientField f).subtype
      (∏ q ∈ m.primeFactors, localPushforwardFactorAlg f hk q j) = _
  rw [map_prod]
  rfl

/-- Base normalization at $m = 1$ (`\label{esk-mtp:thm-radical-multiplicative}`). -/
@[simp] theorem radicalPushforwardFactor_one {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (j : ℕ) :
    radicalPushforwardFactor f hk 1 j = 1 := by
  rw [radicalPushforwardFactor, Nat.primeFactors_one, Finset.prod_empty]

/-- Prime evaluation at $m = \ell$ (`\label{esk-mtp:thm-radical-multiplicative}`). -/
theorem radicalPushforwardFactor_prime {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) {ℓ : ℕ} (hℓ : ℓ.Prime) (j : ℕ) :
    radicalPushforwardFactor f hk ℓ j = localPushforwardFactor f hk ℓ j := by
  rw [radicalPushforwardFactor, hℓ.primeFactors, Finset.prod_singleton]

/-- **Tame Prime Step ($\ell \nmid m$)** (`\label{esk-mtp:thm-radical-multiplicative}`). -/
theorem radicalPushforwardFactor_mul_prime_of_not_dvd {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : ℓ.Prime)
    (hndvd : ¬ (ℓ ∣ m)) (j : ℕ) :
    radicalPushforwardFactorAlg f hk (m * ℓ) j =
        localPushforwardFactorAlg f hk ℓ j * radicalPushforwardFactorAlg f hk m j ∧
      radicalPushforwardFactor f hk (m * ℓ) j =
        localPushforwardFactor f hk ℓ j * radicalPushforwardFactor f hk m j := by
  have hm0 : m ≠ 0 := by omega
  have hmem : ℓ ∉ m.primeFactors := fun h ↦ hndvd (Nat.dvd_of_mem_primeFactors h)
  have halg : radicalPushforwardFactorAlg f hk (m * ℓ) j =
      localPushforwardFactorAlg f hk ℓ j * radicalPushforwardFactorAlg f hk m j := by
    rw [radicalPushforwardFactorAlg, radicalPushforwardFactorAlg,
      Nat.primeFactors_mul hm0 hℓ.ne_zero, hℓ.primeFactors, Finset.union_comm,
      Finset.singleton_union, Finset.prod_insert hmem]
  refine ⟨halg, ?_⟩
  rw [← coe_radicalPushforwardFactorAlg, ← coe_radicalPushforwardFactorAlg,
    ← coe_localPushforwardFactorAlg, halg, MulMemClass.coe_mul]

/-- **Wild Invariance ($\ell \mid m$)** (`\label{esk-mtp:thm-radical-multiplicative}`). -/
theorem radicalPushforwardFactor_mul_prime_of_dvd {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : ℓ.Prime)
    (hdvd : ℓ ∣ m) (j : ℕ) :
    radicalPushforwardFactor f hk (m * ℓ) j = radicalPushforwardFactor f hk m j := by
  have hm0 : m ≠ 0 := by omega
  have hmem : ℓ ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ, hdvd, hm0⟩
  have hunion : m.primeFactors ∪ {ℓ} = m.primeFactors :=
    Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hmem)
  rw [radicalPushforwardFactor, radicalPushforwardFactor, Nat.primeFactors_mul hm0 hℓ.ne_zero,
    hℓ.primeFactors, hunion]

/-- **GCD–Product & Coprime Law** (`\label{esk-mtp:thm-radical-multiplicative}`). -/
theorem radicalPushforwardFactor_gcd_and_coprime {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (m n j : ℕ) :
    radicalPushforwardFactor f hk (Nat.gcd m n) j * radicalPushforwardFactor f hk (m * n) j =
        radicalPushforwardFactor f hk m j * radicalPushforwardFactor f hk n j ∧
      (Nat.Coprime m n → radicalPushforwardFactor f hk (m * n) j =
        radicalPushforwardFactor f hk m j * radicalPushforwardFactor f hk n j) := by
  have hrel := Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul m n
    (fun q ↦ localPushforwardFactor f hk q j)
  refine ⟨hrel, fun hcop ↦ ?_⟩
  change radicalPushforwardFactor f hk (Nat.gcd m n) j *
      radicalPushforwardFactor f hk (m * n) j = _ at hrel
  rwa [hcop.gcd_eq_one, radicalPushforwardFactor_one, one_mul] at hrel

end HeckePushforwardPolynomials

/-! ### 4. Integral Modular-Symbol Degeneracy and Hecke Correspondence Pushforwards -/

section DegeneracyAndHeckePushforward

/-- Natural $R$-linear modular-symbol pushforward $\pi_{1,*} : \mathbb{M}_w(\Gamma_1(L); R) \to_R
\mathbb{M}_w(\Gamma_1(M); R)$ along $Y_1(L) \to Y_1(M)$ ($\tau \mapsto \tau$) for $M \mid L$
(`\label{esk-mtp:def-degeneracy-pushforwards}`). -/
def naturalDegeneracySymbol (R : Type*) [CommRing R] (w : ℕ) {M L : ℕ} (hdvd : M ∣ L) :
    ModularSymbols R (Gamma1 L) w →ₗ[R] ModularSymbols R (Gamma1 M) w :=
  let mkM : ModularSymbols.degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
      ModularSymbols R (Gamma1 M) w := Coinvariants.mk _
  Coinvariants.lift _ mkM fun γ ↦ LinearMap.ext fun x ↦
    Coinvariants.mk_self_apply _ (⟨γ.1, Gamma1_le_Gamma1_of_dvd hdvd γ.2⟩ : ↥(Gamma1 M)) x

/-- Evaluation of `naturalDegeneracySymbol` on $\{\alpha, \beta\} \otimes P$
(`\label{esk-mtp:def-degeneracy-pushforwards}`). -/
theorem naturalDegeneracySymbol_symbol (R : Type*) [CommRing R] (w : ℕ) {M L : ℕ} (hdvd : M ∣ L)
    (α β : OnePoint ℚ) (P : homogeneousSubmodule (Fin 2) R w) :
    naturalDegeneracySymbol R w hdvd (ModularSymbols.symbol (Gamma1 L) α β P) =
      ModularSymbols.symbol (Gamma1 M) α β P := by
  rw [ModularSymbols.symbol_apply, naturalDegeneracySymbol, Coinvariants.lift_mk,
    ModularSymbols.symbol_apply]

private theorem scaleRep_mem_intEntries (d : ℕ) [NeZero d] :
    (scaleRep d : GL (Fin 2) ℚ) ∈ intEntries 2 := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [mem_intEntries, hasIntEntries_iff]
  refine ⟨!![(d : ℤ), 0; 0, 1], ?_⟩
  ext i j
  rw [scaleRep_def, natDiagGL_coe 2 ![d, 1] (fun r ↦ by fin_cases r <;> simp [hd])]
  fin_cases i <;> fin_cases j <;> simp

private theorem scaleRep_mul_mapGL_eq {M d L : ℕ} [NeZero d] (hdvd : d * M ∣ L)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 L) :
    ∃ γ' ∈ Gamma1 M,
      (⟨scaleRep d, scaleRep_mem_intEntries d⟩ : ↥(intEntries 2)) *
        ⟨mapGL ℚ γ, mapGL_mem_intEntries 2 γ⟩ =
      ⟨mapGL ℚ γ', mapGL_mem_intEntries 2 γ'⟩ *
        ⟨scaleRep d, scaleRep_mem_intEntries d⟩ := by
  obtain ⟨c, hc, hm, -⟩ :=
    exists_conjScale_mem_Gamma0_of_dvd d M L hdvd ⟨γ, Gamma1_in_Gamma0 L hγ⟩
  have hγ' : conjScale d γ c hc ∈ Gamma1 M := by
    rw [mem_Gamma1_iff]
    refine ⟨hm, ?_⟩
    rw [conjScale_apply_one_one]
    exact (mem_Gamma1_iff.mp (Gamma1_le_Gamma1_of_dvd
      ((Nat.dvd_mul_left M d).trans hdvd) hγ)).2
  refine ⟨conjScale d γ c hc, hγ', Subtype.ext (Units.ext ?_)⟩
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hc' : ((γ 1 0 : ℤ) : ℚ) = (d : ℚ) * (c : ℚ) := by exact_mod_cast hc
  ext i j
  simp only [Submonoid.coe_mul, Units.val_mul, scaleRep_def,
    natDiagGL_coe 2 ![d, 1] (fun r ↦ by fin_cases r <;> simp [hd])]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hc', mul_comm]

/-- Twisted $R$-linear modular-symbol degeneracy pushforward $\pi_{d,*} :
\mathbb{M}_w(\Gamma_1(L); R) \to_R \mathbb{M}_w(\Gamma_1(M); R)$ along $\tau \mapsto d \tau$ for
$d M \mid L$ (`\label{esk-mtp:def-degeneracy-pushforwards}`). -/
def twistedDegeneracySymbol (R : Type*) [CommRing R] (w : ℕ) (d : ℕ) [NeZero d]
    {M L : ℕ} (hdvd : d * M ∣ L) :
    ModularSymbols R (Gamma1 L) w →ₗ[R] ModularSymbols R (Gamma1 M) w :=
  let δ : ↥(intEntries 2) := ⟨scaleRep d, scaleRep_mem_intEntries d⟩
  let mkM : ModularSymbols.degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
      ModularSymbols R (Gamma1 M) w := Coinvariants.mk _
  Coinvariants.lift _ (mkM ∘ₗ ModularSymbols.symbolIntRep R w δ) fun γ ↦ by
    obtain ⟨γ', hγ', hcomm⟩ := scaleRep_mul_mapGL_eq hdvd γ.2
    refine LinearMap.ext fun x ↦ ?_
    change mkM (ModularSymbols.symbolIntRep R w δ (ModularSymbols.symbolRep R w γ.1 x)) =
      mkM (ModularSymbols.symbolIntRep R w δ x)
    rw [← ModularSymbols.symbolIntRep_mapGL, ← mul_apply_eq_comp, ← map_mul, hcomm,
      map_mul, mul_apply_eq_comp, ModularSymbols.symbolIntRep_mapGL]
    exact Coinvariants.mk_self_apply _ (⟨γ', hγ'⟩ : ↥(Gamma1 M)) _

/-- Explicit formula for `twistedDegeneracySymbol` on $\{\alpha, \beta\} \otimes P$ via
$\mathrm{adj}\,\mathrm{diag}(d, 1) = \mathrm{diag}(1, d)$
(`\label{esk-mtp:def-degeneracy-pushforwards}`). -/
theorem twistedDegeneracySymbol_symbol (R : Type*) [CommRing R] (w : ℕ) (d : ℕ) [NeZero d]
    {M L : ℕ} (hdvd : d * M ∣ L) (α β : OnePoint ℚ) (P : homogeneousSubmodule (Fin 2) R w) :
    twistedDegeneracySymbol R w d hdvd (ModularSymbols.symbol (Gamma1 L) α β P) =
      ModularSymbols.symbol (Gamma1 M) (scaleRep d • α) (scaleRep d • β)
        (binaryFormRep R w (op !![1, 0; 0, (d : ℤ)]) P) := by
  let δ : ↥(intEntries 2) := ⟨scaleRep d, scaleRep_mem_intEntries d⟩
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hint : intMatrix 2 δ = !![(d : ℤ), 0; 0, 1] := by
    apply Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
    dsimp only
    rw [map_intMatrix]
    ext i j
    change (scaleRep d : Matrix (Fin 2) (Fin 2) ℚ) i j = _
    rw [scaleRep_def, natDiagGL_coe 2 ![d, 1] (fun r ↦ by fin_cases r <;> simp [hd])]
    fin_cases i <;> fin_cases j <;> simp
  have hadj : adjugate (intMatrix 2 δ) = !![1, 0; 0, (d : ℤ)] := by
    rw [hint]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  rw [ModularSymbols.symbol_apply, twistedDegeneracySymbol, Coinvariants.lift_mk,
    LinearMap.comp_apply, ModularSymbols.mk_symbolIntRep_tmul, hadj]

/-- **Period-Map Adjointness of $\pi_{1,*}$ and $V_1$**: for every $g \in S_k(\Gamma_1(M))$ and
$x \in \mathbb{M}_{k - 2}(\Gamma_1(L); R)$ ($M \mid L$), $\Phi_{V_1 g}(x) = \Phi_g(\pi_{1,*}(x))$
(`\label{esk-mtp:thm-degeneracy-adjointness}`). -/
theorem periodMap_levelRaise_one_eq_naturalDegeneracySymbol {R : Type*} [CommRing R] [Algebra R ℂ]
    {M L : ℕ} [NeZero M] [NeZero L] (hdvd : M ∣ L) {k : ℤ} {w : ℕ} (hk : k = w + 2)
    (g : CuspForm ((Gamma1 M).map (mapGL ℝ)) k) (x : ModularSymbols R (Gamma1 L) w) :
    ModularSymbols.periodMap R (Gamma1 L) hk
        (CuspForm.levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd (by simpa using hdvd)) g) x =
      ModularSymbols.periodMap R (Gamma1 M) hk g (naturalDegeneracySymbol R w hdvd x) := by
  have heq : ModularSymbols.periodMap R (Gamma1 L) hk
      (CuspForm.levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd (by simpa using hdvd)) g) =
      ModularSymbols.periodMap R (Gamma1 M) hk g ∘ₗ naturalDegeneracySymbol R w hdvd := by
    refine Coinvariants.hom_ext (ModularSymbols.hom_ext_unimodular fun γ P ↦ ?_)
    simp only [LinearMap.comp_apply, ← ModularSymbols.symbol_apply, naturalDegeneracySymbol_symbol,
      ModularSymbols.periodMap_symbol]
    have hfun : ⇑(CuspForm.levelRaise 1
        (Gamma1_map_le_conjAct_scaleGL_of_dvd (by simpa using hdvd)) g) = ⇑g := by
      ext τ
      exact CuspForm.levelRaise_one_apply _ g τ
    rw [hfun]
  exact LinearMap.congr_fun heq x

/-- **Period-Map Adjointness of $\pi_{d,*}$ and $V_d$**: for every $g \in S_k(\Gamma_1(M))$ and
$x \in \mathbb{M}_{k - 2}(\Gamma_1(L); \mathbb{Z})$ ($d M \mid L$),
$d^{k - 1} \Phi_{V_d g}(x) = \Phi_g(\pi_{d,*}(x))$
(`\label{esk-mtp:thm-degeneracy-adjointness}`). -/
theorem periodMap_levelRaise_eq_twistedDegeneracySymbol
    {M d L : ℕ} [NeZero M] [NeZero d] [NeZero L] (hdvd : d * M ∣ L) {k : ℤ} {w : ℕ}
    (hk : k = w + 2) (g : CuspForm ((Gamma1 M).map (mapGL ℝ)) k)
    (x : ModularSymbols ℤ (Gamma1 L) w) :
    (d : ℂ) ^ (k - 1) * ModularSymbols.periodMap ℤ (Gamma1 L) hk
        (CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) g) x =
      ModularSymbols.periodMap ℤ (Gamma1 M) hk g (twistedDegeneracySymbol ℤ w d hdvd x) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hA : ((scaleRep d : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      (!![(d : ℤ), 0; 0, 1]).map (Int.cast : ℤ → ℚ) := by
    ext i j
    rw [scaleRep_def, natDiagGL_coe 2 ![d, 1] (fun r ↦ by fin_cases r <;> simp [hd_pos])]
    fin_cases i <;> fin_cases j <;> simp
  have hdet : 0 < ((scaleRep d : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det := by
    have hdq : ((scaleRep d : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det = (d : ℚ) := by
      rw [hA]
      simp [Matrix.det_fin_two]
    rw [hdq]
    exact_mod_cast hd_pos
  have hadj : adjugate (!![(d : ℤ), 0; 0, 1]) = !![1, 0; 0, (d : ℤ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  let g_sc : CuspForm ((Gamma1 L).map (mapGL ℝ)) k :=
    (d : ℂ) ^ (k - 1) • CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) g
  have heq : ModularSymbols.periodMap ℤ (Gamma1 L) hk g_sc =
      ModularSymbols.periodMap ℤ (Gamma1 M) hk g ∘ₗ twistedDegeneracySymbol ℤ w d hdvd := by
    refine Coinvariants.hom_ext (ModularSymbols.hom_ext_unimodular fun γ P ↦ ?_)
    simp only [LinearMap.comp_apply, ← ModularSymbols.symbol_apply,
      twistedDegeneracySymbol_symbol, ModularSymbols.periodMap_symbol]
    have hslash_eq : ⇑g_sc = (⇑g ∣[k] (scaleRep d : GL (Fin 2) ℚ)) := by
      funext τ
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, CuspForm.levelRaise_apply,
        ModularForm.rat_slash, scaleRep_def, map_natDiagGL_d_one_eq_scaleGL, slash_scaleGL_apply]
    rw [hslash_eq, ModularSymbols.cuspIntegral_periodIntegrand_slash hk g P hA hdet, hadj]
  have happ := LinearMap.congr_fun heq x
  rw [LinearMap.comp_apply] at happ
  have hlhs : ModularSymbols.periodMap ℤ (Gamma1 L) hk g_sc x =
      (d : ℂ) ^ (k - 1) * ModularSymbols.periodMap ℤ (Gamma1 L) hk
        (CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) g) x := by
    dsimp only [g_sc]
    rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact hlhs.symm.trans happ

/-- **Exact Action of $\pi_{1,*}$ and $\pi_{d,*}$ on `towerWindingSymbol`**: across $1 \le j \le
k - 1$, $\pi_{1,*}(\xi_{L, k, j}) = \xi_{M, k, j}$ and $\pi_{d,*}(\xi_{L, k, j}) = d^{k - 1 - j}
\xi_{M, k, j}$ (`\label{esk-mtp:thm-degeneracy-adjointness}`). -/
theorem degeneracySymbol_towerWindingSymbol {M d L : ℕ} [NeZero d] (hdvd : d * M ∣ L)
    {k j : ℕ} (hj_lo : 1 ≤ j) (hj_hi : j ≤ k - 1) :
    naturalDegeneracySymbol ℤ (k - 2) ((Nat.dvd_mul_left M d).trans hdvd)
        (towerWindingSymbol L hj_lo hj_hi) = towerWindingSymbol M hj_lo hj_hi ∧
      twistedDegeneracySymbol ℤ (k - 2) d hdvd (towerWindingSymbol L hj_lo hj_hi) =
        (d : ℤ) ^ (k - 1 - j) • towerWindingSymbol M hj_lo hj_hi := by
  refine ⟨naturalDegeneracySymbol_symbol ℤ (k - 2) _ ∞ ((0 : ℚ) : OnePoint ℚ) _, ?_⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [towerWindingSymbol, twistedDegeneracySymbol_symbol]
  have hinf : scaleRep d • (∞ : OnePoint ℚ) = ∞ := by
    rw [scaleRep_def, smul_infty_eq_ite]
    simp [natDiagGL_coe 2 ![d, 1] (fun r ↦ by fin_cases r <;> simp [hd_pos])]
  have hzero : scaleRep d • ((0 : ℚ) : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
    rw [scaleRep_def, smul_some_eq_ite]
    simp [natDiagGL_coe 2 ![d, 1] (fun r ↦ by fin_cases r <;> simp [hd_pos])]
  have hpoly : binaryFormRep ℤ (k - 2) (op !![1, 0; 0, (d : ℤ)])
      (towerWindingMonomial k j hj_lo hj_hi) =
      (d : ℤ) ^ (k - 1 - j) • towerWindingMonomial k j hj_lo hj_hi := by
    apply Subtype.ext
    rw [Submodule.coe_smul, coe_binaryFormRep_apply, coe_towerWindingMonomial]
    suffices MvPolynomial.X (R := ℤ) 0 ^ (j - 1) *
          ((d : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1) ^ (k - 1 - j) =
        (d : MvPolynomial (Fin 2) ℤ) ^ (k - 1 - j) *
          (MvPolynomial.X 0 ^ (j - 1) * MvPolynomial.X 1 ^ (k - 1 - j)) by
      convert this using 2
      · simp [Fin.sum_univ_two, linearSubst_X]
      · simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [mul_pow]
    ring
  rw [hinf, hzero, hpoly, LinearMap.map_smul]
  rfl

/-- **Level-Raised Winding Period Scaling**: for every $g \in S_k(\Gamma_1(M))$ ($k \ge 2$),
$d M \mid L$, and $1 \le j \le k - 1$, $\Phi_{V_d g}(\xi_{L, k, j}) = d^{-j} I_0^\infty(g, j)$
(`\label{esk-mtp:thm-degeneracy-adjointness}`). -/
theorem periodMap_levelRaise_towerWindingSymbol {M d L : ℕ} [NeZero M] [NeZero d] [NeZero L]
    (hdvd : d * M ∣ L) {k : ℕ} (hk : 2 ≤ k) (g : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ))
    {j : ℕ} (hj_lo : 1 ≤ j) (hj_hi : j ≤ k - 1) :
    ModularSymbols.periodMap ℤ (Gamma1 L) (by omega : (k : ℤ) = (k - 2 : ℕ) + 2)
        (CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) g)
        (towerWindingSymbol L hj_lo hj_hi) =
      ((d : ℂ) ^ j)⁻¹ * untwistedBasePeriod g j := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hadj := periodMap_levelRaise_eq_twistedDegeneracySymbol hdvd
    (by omega : (k : ℤ) = (k - 2 : ℕ) + 2) g (towerWindingSymbol L hj_lo hj_hi)
  rw [(degeneracySymbol_towerWindingSymbol hdvd hj_lo hj_hi).2, map_zsmul, zsmul_eq_mul,
    periodMap_towerWindingSymbol_eq_untwistedBasePeriod hk g hj_lo hj_hi] at hadj
  have hk1 : (d : ℂ) ^ ((k : ℤ) - 1) = (d : ℂ) ^ (k - 1) := by
    have hsub : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
    rw [hsub, zpow_natCast]
  rw [hk1] at hadj
  have hpow : (d : ℂ) ^ (k - 1) * ((d : ℂ) ^ j)⁻¹ = ((d : ℤ) ^ (k - 1 - j) : ℤ) := by
    have hsplit : (d : ℂ) ^ (k - 1) = (d : ℂ) ^ (k - 1 - j) * (d : ℂ) ^ j := by
      rw [← pow_add, show k - 1 - j + j = k - 1 by omega]
    rw [hsplit, mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hd_ne), mul_one]
    push_cast
    rfl
  refine mul_left_cancel₀ (pow_ne_zero (k - 1) hd_ne) ?_
  rw [hadj, ← mul_assoc, hpow]

/-- Integral Hecke–degeneracy correspondence pushforward $\mathcal{P}_{N, \ell, j} = \ell^{2 j}
\pi_{1,*} - \ell^j (T_\ell \circ \pi_{1,*}) + \ell^j (\langle \ell \rangle \circ \pi_{2,*}) :
\mathbb{M}_{k - 2}(\Gamma_1(\ell N); \mathbb{Z}) \to_{\mathbb{Z}} \mathbb{M}_{k - 2}(\Gamma_1(N);
\mathbb{Z})$ at a good prime $\ell \nmid N$ (`\label{esk-mtp:def-hecke-pushforward-op}`). -/
def heckeDegeneracyPushforwardSymbol {N : ℕ} [NeZero N] (k : ℕ) {ℓ : ℕ} [NeZero ℓ]
    (hcop : Nat.Coprime ℓ N) (j : ℕ) :
    ModularSymbols ℤ (Gamma1 (ℓ * N)) (k - 2) →ₗ[ℤ] ModularSymbols ℤ (Gamma1 N) (k - 2) :=
  let π₁ := naturalDegeneracySymbol ℤ (k - 2) (Nat.dvd_mul_left N ℓ)
  let π₂ := twistedDegeneracySymbol ℤ (k - 2) ℓ (dvd_rfl : ℓ * N ∣ ℓ * N)
  ((ℓ : ℤ) ^ (2 * j)) • π₁ -
    ((ℓ : ℤ) ^ j) • (ModularSymbols.heckeTSymbol ℤ (k - 2) N ℓ ∘ₗ π₁) +
    ((ℓ : ℤ) ^ j) • (ModularSymbols.diamondSymbol ℤ (k - 2) N (ZMod.unitOfCoprime ℓ hcop) ∘ₗ π₂)

/-- Integral bad-prime Hecke–degeneracy pushforward $\mathcal{P}^{\mathrm{bad}}_{N, \ell, j} =
\ell^j \pi_{1,*} - T_\ell \circ \pi_{1,*}$ on $\mathbb{M}_{k - 2}(\Gamma_1(\ell N); \mathbb{Z})
\to_{\mathbb{Z}} \mathbb{M}_{k - 2}(\Gamma_1(N); \mathbb{Z})$
(`\label{esk-mtp:def-hecke-pushforward-op}`). -/
def badHeckeDegeneracyPushforwardSymbol {N : ℕ} [NeZero N] (k : ℕ) (ℓ : ℕ) [NeZero ℓ] (j : ℕ) :
    ModularSymbols ℤ (Gamma1 (ℓ * N)) (k - 2) →ₗ[ℤ] ModularSymbols ℤ (Gamma1 N) (k - 2) :=
  let π₁ := naturalDegeneracySymbol ℤ (k - 2) (Nat.dvd_mul_left N ℓ)
  ((ℓ : ℤ) ^ j) • π₁ - (ModularSymbols.heckeTSymbol ℤ (k - 2) N ℓ ∘ₗ π₁)

private theorem heckeDegeneracyPushforwardSymbol_apply {N : ℕ} [NeZero N] (k : ℕ) {ℓ : ℕ}
    [NeZero ℓ] (hcop : Nat.Coprime ℓ N) (j : ℕ)
    (x : ModularSymbols ℤ (Gamma1 (ℓ * N)) (k - 2)) :
    heckeDegeneracyPushforwardSymbol k hcop j x =
      ((ℓ : ℤ) ^ (2 * j)) • naturalDegeneracySymbol ℤ (k - 2) (Nat.dvd_mul_left N ℓ) x -
        ((ℓ : ℤ) ^ j) • ModularSymbols.heckeTSymbol ℤ (k - 2) N ℓ
          (naturalDegeneracySymbol ℤ (k - 2) (Nat.dvd_mul_left N ℓ) x) +
        ((ℓ : ℤ) ^ j) •
          ModularSymbols.diamondSymbol ℤ (k - 2) N (ZMod.unitOfCoprime ℓ hcop)
            (twistedDegeneracySymbol ℤ (k - 2) ℓ (dvd_rfl : ℓ * N ∣ ℓ * N) x) :=
  rfl

private theorem badHeckeDegeneracyPushforwardSymbol_apply {N : ℕ} [NeZero N] (k : ℕ) (ℓ : ℕ)
    [NeZero ℓ] (j : ℕ) (x : ModularSymbols ℤ (Gamma1 (ℓ * N)) (k - 2)) :
    badHeckeDegeneracyPushforwardSymbol k ℓ j x =
      ((ℓ : ℤ) ^ j) • naturalDegeneracySymbol ℤ (k - 2) (Nat.dvd_mul_left N ℓ) x -
        ModularSymbols.heckeTSymbol ℤ (k - 2) N ℓ
          (naturalDegeneracySymbol ℤ (k - 2) (Nat.dvd_mul_left N ℓ) x) :=
  rfl

/-- **ModularTowerPushforward Main Theorem**: exact algebraic Hecke–degeneracy correspondence
pushforward identity on modular-symbol periods across prime levels $Y_1(\ell N) \to Y_1(N)$ for
both good primes $\ell \nmid N$ and bad primes $\ell \mid N$ (K. Kato, *Astérisque* **295**, 2004,
Prop. 2.4, Thm. 4.6, and Thm. 5.6, `\label{esk-mtp:thm-main-pushforward}`). -/
theorem heckeDegeneracyPushforward_period_eq_eulerFactor {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (hk0 : 0 < (k : ℤ))
    {j : ℕ} (hj_lo : 1 ≤ j) (hj_hi : j ≤ k - 1) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
    (∀ hcop : Nat.Coprime ℓ N,
      ((ℓ : ℂ) ^ (2 * j))⁻¹ *
          ModularSymbols.periodMap ℤ (Gamma1 N) (by omega : (k : ℤ) = (k - 2 : ℕ) + 2)
            f.toCuspForm
            (heckeDegeneracyPushforwardSymbol k hcop j
              (towerWindingSymbol (ℓ * N) hj_lo hj_hi)) =
        localPushforwardFactor f hk ℓ j *
          (Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j *
            ModularForm.L hk0 f.toCuspForm (j : ℂ))) ∧
    (ℓ ∣ N →
      ((ℓ : ℂ) ^ j)⁻¹ *
          ModularSymbols.periodMap ℤ (Gamma1 N) (by omega : (k : ℤ) = (k - 2 : ℕ) + 2)
            f.toCuspForm
            (badHeckeDegeneracyPushforwardSymbol k ℓ j
              (towerWindingSymbol (ℓ * N) hj_lo hj_hi)) =
        localPushforwardFactor f hk ℓ j *
          (Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j *
            ModularForm.L hk0 f.toCuspForm (j : ℂ))) := by
  let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hℓ_ne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  obtain ⟨hπ1, hπ2⟩ := degeneracySymbol_towerWindingSymbol (dvd_rfl : ℓ * N ∣ ℓ * N) hj_lo hj_hi
  obtain ⟨_, hT⟩ := periodMap_heckeTSymbol_towerWindingSymbol f hk hk0 hj_lo hj_hi hℓ
  let Φ := ModularSymbols.periodMap ℤ (Gamma1 N) (by omega : (k : ℤ) = (k - 2 : ℕ) + 2)
    f.toCuspForm
  have hbase : Φ (towerWindingSymbol N hj_lo hj_hi) = untwistedBasePeriod f.toCuspForm j :=
    periodMap_towerWindingSymbol_eq_untwistedBasePeriod hk f.toCuspForm hj_lo hj_hi
  refine ⟨fun hcop ↦ ?_, fun hdvd ↦ ?_⟩
  · change ((ℓ : ℂ) ^ (2 * j))⁻¹ * Φ (heckeDegeneracyPushforwardSymbol k hcop j
      (towerWindingSymbol (ℓ * N) hj_lo hj_hi)) = _
    rw [heckeDegeneracyPushforwardSymbol_apply, hπ1, hπ2, map_add, map_sub,
      map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    dsimp only [Φ]
    rw [periodMap_diamondSymbol_newform f hk (ZMod.unitOfCoprime ℓ hcop), hT, hbase,
      localPushforwardFactor_of_coprime f hk hcop j, ← untwistedBasePeriod_eq_gamma_div_mul_L hk0
      f.toCuspForm hj_lo, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    have hpow_k : (ℓ : ℂ) ^ j * (ℓ : ℂ) ^ (k - 1 - j) = (ℓ : ℂ) ^ (k - 1) := by
      rw [← pow_add, show j + (k - 1 - j) = k - 1 by omega]
    have hpow_2j : ((ℓ : ℂ) ^ (2 * j))⁻¹ * (ℓ : ℂ) ^ (2 * j) = 1 :=
      inv_mul_cancel₀ (pow_ne_zero (2 * j) hℓ_ne)
    have hpow_j : ((ℓ : ℂ) ^ (2 * j))⁻¹ * (ℓ : ℂ) ^ j = ((ℓ : ℂ) ^ j)⁻¹ := by
      have h2 : (ℓ : ℂ) ^ (2 * j) = (ℓ : ℂ) ^ j * (ℓ : ℂ) ^ j := by rw [two_mul, pow_add]
      rw [h2, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero j hℓ_ne), mul_one]
    push_cast
    calc ((ℓ : ℂ) ^ (2 * j))⁻¹ *
          ((ℓ : ℂ) ^ (2 * j) * untwistedBasePeriod f.toCuspForm j -
            (ℓ : ℂ) ^ j *
              (((Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ :
                  TauCeti.CoefficientField f) : ℂ) * untwistedBasePeriod f.toCuspForm j) +
            (ℓ : ℂ) ^ j *
              ((ℓ : ℂ) ^ (k - 1 - j) *
                (((Matrix.GeneralLinearGroup.newformCharInt f (ZMod.unitOfCoprime ℓ hcop) :
                    TauCeti.CoefficientField f) : ℂ) * untwistedBasePeriod f.toCuspForm j)))
        = (((ℓ : ℂ) ^ (2 * j))⁻¹ * (ℓ : ℂ) ^ (2 * j) -
            ((Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ :
              TauCeti.CoefficientField f) : ℂ) * (((ℓ : ℂ) ^ (2 * j))⁻¹ * (ℓ : ℂ) ^ j) +
            ((Matrix.GeneralLinearGroup.newformCharInt f (ZMod.unitOfCoprime ℓ hcop) :
              TauCeti.CoefficientField f) : ℂ) * ((ℓ : ℂ) ^ j * (ℓ : ℂ) ^ (k - 1 - j)) *
              ((ℓ : ℂ) ^ (2 * j))⁻¹) * untwistedBasePeriod f.toCuspForm j := by ring
      _ = _ := by rw [hpow_2j, hpow_j, hpow_k]
  · change ((ℓ : ℂ) ^ j)⁻¹ * Φ (badHeckeDegeneracyPushforwardSymbol k ℓ j
      (towerWindingSymbol (ℓ * N) hj_lo hj_hi)) = _
    rw [badHeckeDegeneracyPushforwardSymbol_apply, hπ1, map_sub, map_zsmul]
    dsimp only [Φ]
    rw [hT, hbase, localPushforwardFactor_of_dvd_level f hk hℓ hdvd j,
      ← untwistedBasePeriod_eq_gamma_div_mul_L hk0 f.toCuspForm hj_lo, zsmul_eq_mul]
    have hpow_j : ((ℓ : ℂ) ^ j)⁻¹ * (ℓ : ℂ) ^ j = 1 := inv_mul_cancel₀ (pow_ne_zero j hℓ_ne)
    push_cast
    calc ((ℓ : ℂ) ^ j)⁻¹ *
          ((ℓ : ℂ) ^ j * untwistedBasePeriod f.toCuspForm j -
            ((Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ :
                TauCeti.CoefficientField f) : ℂ) * untwistedBasePeriod f.toCuspForm j)
        = (((ℓ : ℂ) ^ j)⁻¹ * (ℓ : ℂ) ^ j -
            ((Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ :
                TauCeti.CoefficientField f) : ℂ) * ((ℓ : ℂ) ^ j)⁻¹) *
            untwistedBasePeriod f.toCuspForm j := by ring
      _ = _ := by rw [hpow_j]

end DegeneracyAndHeckePushforward

/-! ### 5. Closed Ground Arithmetic Producers and Sharpness Counterexamples -/

section GroundProducersAndSharpness

private theorem discriminant_newformCharAlg_eq_one (ℓ : ℕ) :
    ((newformCharAlg ModularSymbol.discriminantNewform ℓ :
      TauCeti.CoefficientField ModularSymbol.discriminantNewform) : ℂ) = 1 := by
  have hcop : Nat.Coprime ℓ 1 := Nat.coprime_one_right ℓ
  rw [newformCharAlg_of_coprime ModularSymbol.discriminantNewform hcop,
    Matrix.GeneralLinearGroup.coe_newformCharInt, ModularSymbol.discriminantNewform_nebentypus]
  simp

/-- **Ground Pushforward Producer on $\Delta$** (`\label{esk-mtp:thm-discriminant-producers}`). -/
theorem discriminant_localPushforwardFactor_two_three :
    let hk : 2 ≤ 12 := by omega
    localPushforwardFactor ModularSymbol.discriminantNewform hk 2 1 = 525 ∧
      localPushforwardFactor ModularSymbol.discriminantNewform hk 3 1 = 19600 ∧
      radicalPushforwardFactor ModularSymbol.discriminantNewform hk 6 1 = 10290000 ∧
      localPushforwardFactor ModularSymbol.discriminantNewform hk 2 11 = 2073 / 2048 ∧
      localPushforwardFactor ModularSymbol.discriminantNewform hk 3 11 = 176896 / 177147 := by
  intro hk
  let Δ := ModularSymbol.discriminantNewform
  have hcop (n : ℕ) : Nat.Coprime n 1 := Nat.coprime_one_right n
  have hch (n : ℕ) : ((Matrix.GeneralLinearGroup.newformCharInt Δ
      (ZMod.unitOfCoprime n (hcop n)) : TauCeti.CoefficientField Δ) : ℂ) = 1 := by
    rw [← newformCharAlg_of_coprime Δ (hcop n)]
    exact discriminant_newformCharAlg_eq_one n
  have hc2 : ((Matrix.GeneralLinearGroup.newformCoeffInt Δ hk 2 :
      TauCeti.CoefficientField Δ) : ℂ) = -24 := by
    rw [Matrix.GeneralLinearGroup.coe_newformCoeffInt, ModularSymbol.discriminantNewform_coeff_two]
  have hc3 : ((Matrix.GeneralLinearGroup.newformCoeffInt Δ hk 3 :
      TauCeti.CoefficientField Δ) : ℂ) = 252 := by
    rw [Matrix.GeneralLinearGroup.coe_newformCoeffInt, ModularSymbol.discriminantNewform_coe,
      TauCeti.ModularForm.discriminant_qExpansion_coeff_three]
  have hf2_1 : localPushforwardFactor Δ hk 2 1 = 525 := by
    rw [localPushforwardFactor_of_coprime Δ hk (hcop 2) 1, hc2, hch 2]
    norm_num
  have hf3_1 : localPushforwardFactor Δ hk 3 1 = 19600 := by
    rw [localPushforwardFactor_of_coprime Δ hk (hcop 3) 1, hc3, hch 3]
    norm_num
  have hf6_1 : radicalPushforwardFactor Δ hk 6 1 = 10290000 := by
    rw [(by norm_num : (6 : ℕ) = 2 * 3),
      (radicalPushforwardFactor_gcd_and_coprime Δ hk 2 3 1).2 (by norm_num),
      radicalPushforwardFactor_prime Δ hk (by norm_num) 1,
      radicalPushforwardFactor_prime Δ hk (by norm_num) 1, hf2_1, hf3_1]
    norm_num
  have hf2_11 : localPushforwardFactor Δ hk 2 11 = 2073 / 2048 := by
    rw [localPushforwardFactor_of_coprime Δ hk (hcop 2) 11, hc2, hch 2]
    norm_num
  have hf3_11 : localPushforwardFactor Δ hk 3 11 = 176896 / 177147 := by
    rw [localPushforwardFactor_of_coprime Δ hk (hcop 3) 11, hc3, hch 3]
    norm_num
  exact ⟨hf2_1, hf3_1, hf6_1, hf2_11, hf3_11⟩

private theorem discriminant_L_eleven_ne_zero :
    ModularForm.L (by norm_num : (0 : ℤ) < 12)
      ModularSymbol.discriminantNewform.toCuspForm ((11 : ℕ) : ℂ) ≠ 0 := by
  let f := ModularSymbol.discriminantNewform
  have hk0 : (0 : ℤ) < 12 := by norm_num
  have hs : ((12 : ℝ) + 1) / 2 < (((11 : ℕ) : ℂ)).re := by norm_num
  obtain ⟨F, hF_diff, hFa⟩ :=
    (CuspForm.hasEntireExtension_qExpansion_coeff f.toCuspForm).exists_extension
  have hF_eq := CuspForm.eq_strictWidthInfty_cpow_mul_L f.toCuspForm hk0 hF_diff fun {z} hz ↦
    hFa ((CuspForm.abscissaOfAbsConv_qExpansion_coeff_le f.toCuspForm).trans_lt
      (EReal.coe_lt_coe_iff.mpr (by linarith : ((12 : ℝ) + 1) / 2 < z.re)))
  have hval := (congrFun hF_eq ((11 : ℕ) : ℂ)).symm.trans (hFa
    ((CuspForm.abscissaOfAbsConv_qExpansion_coeff_le f.toCuspForm).trans_lt
      (EReal.coe_lt_coe_iff.mpr hs)))
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at hval
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at hval
  rw [hval]
  exact f.LSeries_ne_zero_of_lt_re hs

/-- **Ground Pushforward Non-Vanishing Check ($N = 1, k = 12, j = 11$)**. -/
private theorem discriminant_pushforward_ground_witness :
    let hj_lo : 1 ≤ 11 := by omega
    let hj_hi : 11 ≤ 12 - 1 := by omega
    towerWindingSymbol 1 hj_lo hj_hi ≠ 0 ∧
      untwistedBasePeriod ModularSymbol.discriminantNewform.toCuspForm 11 ≠ 0 ∧
      twistedDegeneracySymbol ℤ (12 - 2) 2 (dvd_rfl : 2 * 1 ∣ 2 * 1)
          (towerWindingSymbol (2 * 1) hj_lo hj_hi) =
        towerWindingSymbol 1 hj_lo hj_hi ∧
      ModularSymbols.periodMap ℤ (Gamma1 1) (by omega : (12 : ℤ) = (12 - 2 : ℕ) + 2)
          ModularSymbol.discriminantNewform.toCuspForm
          (heckeDegeneracyPushforwardSymbol 12 (Nat.coprime_one_right 2) 11
            (towerWindingSymbol (2 * 1) hj_lo hj_hi)) ≠ 0 ∧
      ModularSymbols.periodMap ℤ (Gamma1 1) (by omega : (12 : ℤ) = (12 - 2 : ℕ) + 2)
          ModularSymbol.discriminantNewform.toCuspForm
          (heckeDegeneracyPushforwardSymbol 12 (Nat.coprime_one_right 3) 11
            (towerWindingSymbol (3 * 1) hj_lo hj_hi)) ≠ 0 := by
  intro hj_lo hj_hi
  have hk : 2 ≤ 12 := by omega
  let Δ := ModularSymbol.discriminantNewform
  have hbase_ne : untwistedBasePeriod Δ.toCuspForm 11 ≠ 0 :=
    (untwistedBasePeriod_ne_zero_iff (by norm_num) Δ.toCuspForm hj_lo).mpr
      discriminant_L_eleven_ne_zero
  have hsym_ne : towerWindingSymbol 1 hj_lo hj_hi ≠ 0 := fun h0 ↦ by
    have hper := periodMap_towerWindingSymbol_eq_untwistedBasePeriod hk Δ.toCuspForm hj_lo hj_hi
    rw [h0, map_zero] at hper
    exact hbase_ne hper.symm
  have hπ2 : twistedDegeneracySymbol ℤ (12 - 2) 2 (dvd_rfl : 2 * 1 ∣ 2 * 1)
      (towerWindingSymbol (2 * 1) hj_lo hj_hi) = towerWindingSymbol 1 hj_lo hj_hi := by
    rw [(degeneracySymbol_towerWindingSymbol (dvd_rfl : 2 * 1 ∣ 2 * 1) hj_lo hj_hi).2,
      show 12 - 1 - 11 = 0 by rfl, pow_zero, one_smul]
  obtain ⟨_, _, _, hf2_11, hf3_11⟩ := discriminant_localPushforwardFactor_two_three
  have hp2_ne : ModularSymbols.periodMap ℤ (Gamma1 1) (by omega : (12 : ℤ) = (12 - 2 : ℕ) + 2)
      Δ.toCuspForm (heckeDegeneracyPushforwardSymbol 12 (Nat.coprime_one_right 2) 11
        (towerWindingSymbol (2 * 1) hj_lo hj_hi)) ≠ 0 := fun h0 ↦ by
    have heq := (heckeDegeneracyPushforward_period_eq_eulerFactor Δ hk (by norm_num) hj_lo hj_hi
      Nat.prime_two).1 (Nat.coprime_one_right 2)
    rw [h0, mul_zero, ← untwistedBasePeriod_eq_gamma_div_mul_L (by norm_num) Δ.toCuspForm hj_lo,
      hf2_11] at heq
    exact mul_ne_zero (by norm_num) hbase_ne heq.symm
  have hp3_ne : ModularSymbols.periodMap ℤ (Gamma1 1) (by omega : (12 : ℤ) = (12 - 2 : ℕ) + 2)
      Δ.toCuspForm (heckeDegeneracyPushforwardSymbol 12 (Nat.coprime_one_right 3) 11
        (towerWindingSymbol (3 * 1) hj_lo hj_hi)) ≠ 0 := fun h0 ↦ by
    have heq := (heckeDegeneracyPushforward_period_eq_eulerFactor Δ hk (by norm_num) hj_lo hj_hi
      Nat.prime_three).1 (Nat.coprime_one_right 3)
    rw [h0, mul_zero, ← untwistedBasePeriod_eq_gamma_div_mul_L (by norm_num) Δ.toCuspForm hj_lo,
      hf3_11] at heq
    exact mul_ne_zero (by norm_num) hbase_ne heq.symm
  exact ⟨hsym_ne, hbase_ne, hπ2, hp2_ne, hp3_ne⟩

/-- **Sharpness 1 (`d ^ (k - 1 - j)` Exponent in $\pi_{d,*}$)**
(`\label{esk-mtp:thm-sharpness-counterexamples}`). -/
theorem twistedDegeneracySymbol_exponent_sharpness :
    let hj_lo : 1 ≤ 11 := by omega
    let hj_hi : 11 ≤ 12 - 1 := by omega
    let hj1_lo : 1 ≤ 1 := by omega
    let hj1_hi : 1 ≤ 12 - 1 := by omega
    twistedDegeneracySymbol ℤ (12 - 2) 2 (dvd_rfl : 2 * 1 ∣ 2 * 1)
        (towerWindingSymbol (2 * 1) hj1_lo hj1_hi) =
      (1024 : ℤ) • towerWindingSymbol 1 hj1_lo hj1_hi ∧
    ModularSymbols.periodMap ℤ (Gamma1 (2 * 1)) (by omega : (12 : ℤ) = (12 - 2 : ℕ) + 2)
        (CuspForm.levelRaise 2 (Gamma1_map_le_conjAct_scaleGL_of_dvd (dvd_rfl : 2 * 1 ∣ 2 * 1))
          ModularSymbol.discriminantNewform.toCuspForm)
        (towerWindingSymbol (2 * 1) hj_lo hj_hi) ≠
      untwistedBasePeriod ModularSymbol.discriminantNewform.toCuspForm 11 := by
  intro hj_lo hj_hi hj1_lo hj1_hi
  refine ⟨?_, ?_⟩
  · rw [(degeneracySymbol_towerWindingSymbol (dvd_rfl : 2 * 1 ∣ 2 * 1) hj1_lo hj1_hi).2,
      show ((2 : ℕ) : ℤ) ^ (12 - 1 - 1) = (1024 : ℤ) by norm_num]
  · rw [periodMap_levelRaise_towerWindingSymbol (k := 12) (dvd_rfl : 2 * 1 ∣ 2 * 1) (by omega)
      ModularSymbol.discriminantNewform.toCuspForm hj_lo hj_hi]
    intro heq
    have h1 : (((2 : ℂ) ^ 11)⁻¹ - 1) *
        untwistedBasePeriod ModularSymbol.discriminantNewform.toCuspForm 11 = 0 := by
      linear_combination heq
    rcases mul_eq_zero.mp h1 with hcoef | hper
    · norm_num at hcoef
    · exact discriminant_pushforward_ground_witness.2.1 hper

/-- **Sharpness 2 (`¬ (ℓ ∣ m)` in Radical Pushforward)**
(`\label{esk-mtp:thm-sharpness-counterexamples}`). -/
theorem ramified_prime_radical_counterexample :
    let hk : 2 ≤ 12 := by omega
    radicalPushforwardFactor ModularSymbol.discriminantNewform hk (2 * 2) 11 ≠
      localPushforwardFactor ModularSymbol.discriminantNewform hk 2 11 *
        radicalPushforwardFactor ModularSymbol.discriminantNewform hk 2 11 := by
  intro hk
  let Δ := ModularSymbol.discriminantNewform
  rw [radicalPushforwardFactor_mul_prime_of_dvd Δ hk (by omega) Nat.prime_two dvd_rfl 11,
    radicalPushforwardFactor_prime Δ hk Nat.prime_two 11,
    discriminant_localPushforwardFactor_two_three.2.2.2.1]
  norm_num

/-- **Sharpness 3 (`1 ≤ m` in Radical Pushforward)**
(`\label{esk-mtp:thm-sharpness-counterexamples}`). -/
theorem zero_conductor_radical_counterexample :
    let hk : 2 ≤ 12 := by omega
    radicalPushforwardFactor ModularSymbol.discriminantNewform hk (0 * 2) 11 ≠
      localPushforwardFactor ModularSymbol.discriminantNewform hk 2 11 *
        radicalPushforwardFactor ModularSymbol.discriminantNewform hk 0 11 := by
  intro hk
  rw [zero_mul, radicalPushforwardFactor, Nat.primeFactors_zero, Finset.prod_empty,
    discriminant_localPushforwardFactor_two_three.2.2.2.1]
  norm_num

/-- **Sharpness 4 (`¬ (ℓ ∣ N)` Quadratic Term)**
(`\label{esk-mtp:thm-sharpness-counterexamples}`). -/
theorem bad_level_quadratic_term_counterexample :
    (KatoSelmer.twistedHeckePoly KatoSelmer.heckeEulerPolyTwoDepletedDiscriminant 1 2).eval 1 ≠
      1 - (qExpansion 1 KatoSelmer.heckeEulerPolyTwoDepletedDiscriminant.toCuspForm).coeff 2 *
          ((2 : ℂ) ^ 1)⁻¹ +
        (2 : ℂ) ^ (12 - 1) * ((2 : ℂ) ^ (2 * 1))⁻¹ := by
  let g := KatoSelmer.heckeEulerPolyTwoDepletedDiscriminant
  obtain ⟨hc1, heig2, hpoly2⟩ := KatoSelmer.heckeEulerPoly_twoDepletedDiscriminant_two
  have hcoeff2 : (qExpansion 1 g.toCuspForm).coeff 2 = 0 := by
    have hq := g.qExpansion_coeff_eq_eigenvalue_mul_coeff_one ⟨2, by omega⟩
    rw [heig2, hc1, zero_mul] at hq
    exact hq
  rw [KatoSelmer.twistedHeckePoly_eval, hpoly2, Polynomial.eval_one, hcoeff2]
  norm_num

end GroundProducersAndSharpness

end PaperLib.NumberTheory.EulerSystems.Kato.ModularTowerPushforward

end
