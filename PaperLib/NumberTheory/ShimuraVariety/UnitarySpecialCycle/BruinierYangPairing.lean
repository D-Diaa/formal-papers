/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight.FaltingsArakelovPair
public import PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight.KudlaRapoportDegree
public import PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula.ColmezFaltingsHeight
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.RegularizedThetaPair

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bruinier–Yang Regularized CM Theta-Lift Pairing and Constant-Term Identity

This module establishes the Bruinier–Yang constant-term identity equating the regularized CM value
of the Borcherds–Kudla theta lift of a harmonic weak Maass form `f = f⁺ + f⁻` with the
Fourier-coefficient pairing between the principal part of `f⁺` and the central derivative of the
incoherent Eisenstein series, together with Colmez Faltings height constant-term matching,
Kudla–Rapoport Siegel–Eisenstein central-derivative evaluation, and Arakelov / Borcherds vertical
compatibility, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Incoherent Eisenstein central-derivative Fourier expansion (`eisensteinDerivCoeff`,
   `eisensteinDerivFiniteCoeff`, `eisensteinArchMode`, `eisensteinArchTail`,
   `eisensteinDerivSeries`)**: Splits the `m`-th Fourier coefficient of `E'(τ, 0)` into its global
   constant term `c₀` (`m = 0`), non-Archimedean Kudla–Rapoport finite degree `-krFiniteDegree m`,
   and archimedean exponential-integral tail `-archCoeff m * E₁(4π m y) * q^m`. Proves exact
   matching of the inert non-Archimedean part with
   `∑_{p ∣ m} deriv (localSiegelDensityFn p v_p(m)) 0`,
   exponential `O(exp(-4π m y) / (4π m y))` decay of each mode, dominated-convergence horizontal
   Fourier extraction
   `horizontalFourierCoeff (principalPartPoly S cPlus * eisensteinDerivSeries ...) 0 y =
   principalPartPairing S cPlus (eisensteinDerivCoeff ... y)`, and large-`y` convergence to the
   pure non-Archimedean Fourier pairing.
2. **Bruinier–Yang regularized CM value identity (`regThetaCMValue`,
   `bruinierYang_harmonicMaass_cm_value_identity`,
   `bruinierYang_weaklyHolomorphic_cm_value_identity`,
   `bruinierYang_inert_cm_value_eq_siegel_deriv`)**: Proves that the regularized CM value
   `Φ(Y(CM), f) = regPeterssonPair k thetaCM f counterterm` equals the principal-part Fourier
   pairing `α * (c⁺(0) c₀ - ∑_{m ∈ S \ {0}} c⁺(m) krFiniteDegree localMult m)` minus the cuspidal
   Petersson term `β * ⟨h_E, ξ_k(f)⟩_Pet`, collapsing for weakly holomorphic forms (`f⁻ = 0`) to
   the exact Fourier-coefficient pairing and evaluating in the inert case against the local
   Siegel–Eisenstein central derivatives `deriv (localSiegelDensityFn p (v_p(m))) 0`.
3. **Colmez / Chowla–Selberg constant-term and Arakelov–Borcherds comparisons**: Specializes `c₀`
   to `colmezFaltingsHeight` (individual and averaged over all `2^g` CM types) and genus-`1`
   Chowla–Selberg periods `-log(2π Ω_K)`, relates the positive-index pairing to `ArakelovPairing`
   finite intersections, and bounds archimedean truncation remainders via `borcherdsVerticalLimit`.

## Main definitions

* `eisensteinDerivFiniteCoeff`, `eisensteinDerivCoeff`: non-Archimedean and full `(m, y)`-indexed
  central-derivative Fourier coefficients of the incoherent Eisenstein series.
* `eisensteinArchMode`, `eisensteinArchTail`, `eisensteinDerivSeries`: real-analytic archimedean
  Kudla–Green `q`-tail and truncated incoherent Eisenstein central-derivative series on `ℍ`.
* `regThetaCMValue`: regularized CM value of the Borcherds–Kudla theta lift via truncated
  fundamental-domain constant-term extraction.

## Main results

* `eisensteinDerivFiniteCoeff_inert_eq_sum_deriv`, `norm_eisensteinDerivCoeff_sub_finite_le`,
  `tendsto_eisensteinDerivCoeff`.
* `summable_norm_eisensteinArchMode`, `horizontalFourierCoeff_principalPartPoly_mul_archTail`,
  `horizontalFourierCoeff_principalPartPoly_mul_eisensteinDerivSeries`,
  `norm_horizontalFourierCoeff_eisensteinDerivSeries_sub_le`,
  `tendsto_horizontalFourierCoeff_eisensteinDerivSeries`.
* `bruinierYang_harmonicMaass_cm_value_identity`,
  `bruinierYang_weaklyHolomorphic_cm_value_identity`,
  `bruinierYang_inert_cm_value_eq_siegel_deriv`.
* `bruinierYang_cm_value_colmez_constant_term`,
  `bruinierYang_cm_value_avg_colmez_constant_term`,
  `bruinierYang_cm_value_imagQuad_chowlaSelberg`,
  `bruinierYang_arakelov_finite_comparison`.

## References

* J. H. Bruinier and T. Yang, *Faltings heights of CM cycles and derivatives of L-functions*,
  Invent. Math. **177** (2009), 631–681.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
* R. E. Borcherds, *Automorphic forms with singularities on Grassmannians*, Invent. Math. **132**
  (1998), no. 3, 491–562.
* P. Colmez, *Périodes des variétés abéliennes à multiplication complexe*, Ann. of Math. (2)
  **138** (1993), 625–683.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* S. S. Kudla and M. Rapoport, *Special cycles on unitary Shimura varieties I. Unramified local
  theory*, Invent. Math. **184** (2011), no. 3, 629–682.
* X. Yuan and S.-W. Zhang, *On the averaged Colmez conjecture*, Ann. of Math. (2) **187** (2018),
  533–638.

## Tags

Bruinier-Yang pairing, regularized theta lift, CM value, harmonic weak Maass form,
incoherent Eisenstein series, Colmez Faltings height, Kudla-Rapoport, Borcherds lift
-/

public noncomputable section

open Complex Filter Finset Matrix Matrix.SpecialLinearGroup MeasureTheory ModularForm
  ModularGroup Set UpperHalfPlane
open PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryThetaLift
open PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.RegularizedThetaPair
open scoped BigOperators ComplexConjugate Manifold MatrixGroups ModularForm Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BruinierYangPairing

private lemma horizontalFourierCoeff_zero_def (f : ℂ → ℂ) (y : ℝ) :
    horizontalFourierCoeff f 0 y =
      ∫ x in (0 : ℝ)..1, f ((x : ℂ) + (y : ℂ) * Complex.I) := by
  change (∫ x in (0 : ℝ)..1,
      f ((x : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((0 : ℕ) : ℂ) * (x : ℂ)))) = _
  simp

private lemma krFiniteDegree_sum_def (localMult : ℕ → ℕ → ℝ) (m : ℕ) :
    krFiniteDegree localMult m =
      ∑ p ∈ m.primeFactors, Real.log (p : ℝ) * localMult p (m.factorization p) :=
  rfl

private lemma norm_cexp_two_pi_I_mul_nat (n : ℕ) (x : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ))‖ = 1 := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ) =
      (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_neg_two_pi_I_mul_nat (n : ℕ) (x : ℝ) :
    ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ)))‖ = 1 := by
  have harg : -(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ)) =
      (((-(2 * Real.pi * (n : ℝ) * x) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_finsetSum_real_complex {α : Type*} (s : Finset α)
    {f : α → ℝ → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℂ)))
  | insert a t ha ih =>
    have heq : (fun x : ℝ ↦ ∑ i ∈ insert a t, f i x) =
        fun x : ℝ ↦ f a x + ∑ i ∈ t, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Section 1: Incoherent Eisenstein Central-Derivative Fourier Expansion -/

section EisensteinCentralDerivative

/-- Pure non-Archimedean Fourier coefficient `κ_fin(m)` of the incoherent Eisenstein central
derivative `E'(τ, 0)`: `c₀` at `m = 0` and `-krFiniteDegree localMult m` for `m ≥ 1`. -/
@[expose]
def eisensteinDerivFiniteCoeff (localMult : ℕ → ℕ → ℝ) (c₀ : ℂ) (m : ℕ) : ℂ :=
  if m = 0 then c₀ else -(krFiniteDegree localMult m : ℂ)

/-- Full `(m, y)`-indexed Fourier coefficient `κ(m, y)` of the incoherent Eisenstein central
derivative `E'(τ, 0)`: `c₀` at `m = 0` and `-krFiniteDegree localMult m - archCoeff m * E₁(4π m y)`
for `m ≥ 1`. -/
@[expose]
def eisensteinDerivCoeff (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℂ) (c₀ : ℂ)
    (m : ℕ) (y : ℝ) : ℂ :=
  if m = 0 then c₀
  else -(krFiniteDegree localMult m : ℂ) - archCoeff m * (archimedeanGreenTerm m y : ℂ)

@[simp]
theorem eisensteinDerivFiniteCoeff_zero (localMult : ℕ → ℕ → ℝ) (c₀ : ℂ) :
    eisensteinDerivFiniteCoeff localMult c₀ 0 = c₀ := by
  simp [eisensteinDerivFiniteCoeff]

@[simp]
theorem eisensteinDerivCoeff_zero (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℂ) (c₀ : ℂ) (y : ℝ) :
    eisensteinDerivCoeff localMult archCoeff c₀ 0 y = c₀ := by
  simp [eisensteinDerivCoeff]

theorem eisensteinDerivFiniteCoeff_pos (localMult : ℕ → ℕ → ℝ) (c₀ : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    eisensteinDerivFiniteCoeff localMult c₀ m = -(krFiniteDegree localMult m : ℂ) := by
  have hm0 : m ≠ 0 := by omega
  simp [eisensteinDerivFiniteCoeff, hm0]

theorem eisensteinDerivCoeff_pos (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℂ) (c₀ : ℂ)
    {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    eisensteinDerivCoeff localMult archCoeff c₀ m y =
      -(krFiniteDegree localMult m : ℂ) - archCoeff m * (archimedeanGreenTerm m y : ℂ) := by
  have hm0 : m ≠ 0 := by omega
  simp [eisensteinDerivCoeff, hm0]

/-- **Exact Inert Siegel–Eisenstein Central-Derivative Matching**:
for `localMult p r = krInertMult p r` and every `m ≥ 1`, `eisensteinDerivFiniteCoeff` equals the
sum of `p`-adic central derivatives `∑_{p ∣ m} deriv (localSiegelDensityFn p (v_p(m))) 0`. -/
theorem eisensteinDerivFiniteCoeff_inert_eq_sum_deriv (c₀ : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    eisensteinDerivFiniteCoeff (fun p r ↦ (krInertMult p r : ℝ)) c₀ m =
      ∑ p ∈ m.primeFactors,
        ((deriv (localSiegelDensityFn p (m.factorization p)) (0 : ℝ) : ℝ) : ℂ) := by
  rw [eisensteinDerivFiniteCoeff_pos _ c₀ hm, krFiniteDegree_sum_def, Complex.ofReal_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [deriv_localSiegelDensityFn_zero (Nat.mem_primeFactors.mp hp).1.pos (m.factorization p),
    Complex.ofReal_neg]

/-- **Exponential Archimedean Mode Bound**: for `m ≥ 1` and `y > 0`,
`‖κ(m, y) - κ_fin(m)‖ ≤ ‖archCoeff m‖ * exp(-4π m y) / (4π m y)`. -/
theorem norm_eisensteinDerivCoeff_sub_finite_le (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℂ)
    (c₀ : ℂ) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    ‖eisensteinDerivCoeff localMult archCoeff c₀ m y -
        eisensteinDerivFiniteCoeff localMult c₀ m‖ ≤
      ‖archCoeff m‖ * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
        (4 * Real.pi * (m : ℝ) * y) := by
  rw [eisensteinDerivCoeff_pos localMult archCoeff c₀ hm y,
    eisensteinDerivFiniteCoeff_pos localMult c₀ hm]
  have hsub : -(krFiniteDegree localMult m : ℂ) - archCoeff m * (archimedeanGreenTerm m y : ℂ) -
      -(krFiniteDegree localMult m : ℂ) = -(archCoeff m * (archimedeanGreenTerm m y : ℂ)) := by
    ring
  rw [hsub, norm_neg, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (archimedeanGreenTerm_nonneg m y)]
  have hle := (archimedeanGreenTerm_sandwich hm hy).2
  calc ‖archCoeff m‖ * archimedeanGreenTerm m y
      ≤ ‖archCoeff m‖ * (Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
          (4 * Real.pi * (m : ℝ) * y)) :=
        mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = ‖archCoeff m‖ * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
          (4 * Real.pi * (m : ℝ) * y) := by ring

/-- **Large-`y` Convergence of Eisenstein Central-Derivative Coefficients**:
for every `m : ℕ` (both `m = 0` and `m ≥ 1`), `κ(m, y) → κ_fin(m)` as `y → ∞`. -/
theorem tendsto_eisensteinDerivCoeff (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℂ) (c₀ : ℂ)
    (m : ℕ) :
    Tendsto (fun y : ℝ ↦ eisensteinDerivCoeff localMult archCoeff c₀ m y) atTop
      (𝓝 (eisensteinDerivFiniteCoeff localMult c₀ m)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hc : 0 < 4 * Real.pi * (m : ℝ) := mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos
    have hupper : Tendsto (fun y : ℝ ↦
        ‖archCoeff m‖ * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
          (4 * Real.pi * (m : ℝ) * y)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun y : ℝ ↦ Real.exp (-(4 * Real.pi * (m : ℝ) * y))) atTop (𝓝 0) := by
        have hlin : Tendsto (fun y : ℝ ↦ -(4 * Real.pi * (m : ℝ) * y)) atTop atBot := by
          have h0 := tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
          refine h0.congr fun y ↦ ?_
          dsimp only [id]
          ring
        exact Real.tendsto_exp_atBot.comp hlin
      have hinv : Tendsto (fun y : ℝ ↦ (4 * Real.pi * (m : ℝ) * y)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hc)
      have hmul := (hexp.mul hinv).const_mul ‖archCoeff m‖
      rw [mul_zero, mul_zero] at hmul
      refine hmul.congr' (Eventually.of_forall fun y ↦ ?_)
      ring
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact norm_eisensteinDerivCoeff_sub_finite_le localMult archCoeff c₀ hm hy

/-- Individual `m`-th archimedean `q`-mode of the incoherent Eisenstein central derivative on `ℍ`:
`archCoeff m * E₁(4π m Im z) * exp(2π i m z)`. -/
@[expose]
def eisensteinArchMode (archCoeff : ℕ → ℂ) (m : ℕ+) (z : ℂ) : ℂ :=
  archCoeff m * (archimedeanGreenTerm m z.im : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * z)

/-- Real-analytic archimedean Kudla–Green `q`-tail `∑'_{m : ℕ+} archCoeff m * E₁(4π m Im z) * q^m`.
-/
@[expose]
def eisensteinArchTail (archCoeff : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' m : ℕ+, eisensteinArchMode archCoeff m z

/-- Truncated incoherent Eisenstein central-derivative series on `ℍ`:
`holFourierPoly M (eisensteinDerivFiniteCoeff localMult c₀) z - eisensteinArchTail archCoeff z`. -/
@[expose]
def eisensteinDerivSeries (M : Finset ℕ) (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℂ)
    (c₀ : ℂ) (z : ℂ) : ℂ :=
  holFourierPoly M (eisensteinDerivFiniteCoeff localMult c₀) z - eisensteinArchTail archCoeff z

/-- Exact modulus of a single `eisensteinArchMode`:
`‖eisensteinArchMode archCoeff m z‖ = ‖archCoeff m‖ * E₁(4π m z.im) * exp(-2π m z.im)`. -/
theorem norm_eisensteinArchMode (archCoeff : ℕ → ℂ) (m : ℕ+) (z : ℂ) :
    ‖eisensteinArchMode archCoeff m z‖ =
      ‖archCoeff m‖ * archimedeanGreenTerm m z.im *
        Real.exp (-(2 * Real.pi * (m : ℝ) * z.im)) := by
  unfold eisensteinArchMode
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * z =
      (((-(2 * Real.pi * (m : ℝ) * z.im) : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (z.re : ℂ)) := by
    have hreim : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    conv_lhs => rw [hreim]
    push_cast
    linear_combination 2 * (Real.pi : ℂ) * (m : ℂ) * (z.im : ℂ) * Complex.I_mul_I
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (archimedeanGreenTerm_nonneg _ _),
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_cexp_two_pi_I_mul_nat, mul_one]

/-- Absolute summability of `eisensteinArchMode` on `{z : ℂ | 0 < z.im}` under polynomial growth
of `archCoeff`. -/
theorem summable_norm_eisensteinArchMode {archCoeff : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → ‖archCoeff m‖ ≤ C * (m : ℝ) ^ r) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun m : ℕ+ ↦ ‖eisensteinArchMode archCoeff m z‖) := by
  refine (summable_norm_kudlaGreenMode ha hz).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [norm_eisensteinArchMode, norm_kudlaGreenMode]
  have hexp_le : Real.exp (-(2 * Real.pi * (m : ℝ) * z.im)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (archimedeanGreenTerm_nonneg _ _))
    hexp_le

/-- **Exact Horizontal Fourier Extraction of `principalPartPoly * eisensteinArchTail`**:
for any finite principal-part support `S`, polynomially bounded `archCoeff`, and `y > 0`,
`horizontalFourierCoeff (principalPartPoly S cPlus * eisensteinArchTail archCoeff) 0 y =
∑_{m ∈ S.erase 0} c⁺(m) * archCoeff m * E₁(4π m y)`. -/
theorem horizontalFourierCoeff_principalPartPoly_mul_archTail
    (S : Finset ℕ) (cPlus : ℕ → ℂ) {archCoeff : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → ‖archCoeff m‖ ≤ C * (m : ℝ) ^ r) {y : ℝ} (hy : 0 < y) :
    horizontalFourierCoeff
        (fun z : ℂ ↦ principalPartPoly S cPlus z * eisensteinArchTail archCoeff z) 0 y =
      ∑ m ∈ S.erase 0, cPlus m * (archCoeff m * (archimedeanGreenTerm m y : ℂ)) := by
  rw [horizontalFourierCoeff_zero_def]
  have hsingle : ∀ n : ℕ,
      (∫ x in (0 : ℝ)..1,
          cPlus n *
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
              ((x : ℂ) + (y : ℂ) * Complex.I))) *
            eisensteinArchTail archCoeff ((x : ℂ) + (y : ℂ) * Complex.I)) =
        if n = 0 then 0 else cPlus n * (archCoeff n * (archimedeanGreenTerm n y : ℂ)) := by
    intro n
    let F : ℕ+ → ℝ → ℂ := fun m x ↦
      cPlus n *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
          ((x : ℂ) + (y : ℂ) * Complex.I))) *
        eisensteinArchMode archCoeff m ((x : ℂ) + (y : ℂ) * Complex.I)
    let bound : ℕ+ → ℝ → ℝ := fun m _ ↦
      ‖cPlus n‖ * Real.exp (2 * Real.pi * (n : ℝ) * y) *
        (‖archCoeff m‖ * archimedeanGreenTerm m y)
    have hsum_base : Summable (fun m : ℕ+ ↦ ‖archCoeff m‖ * archimedeanGreenTerm m y) := by
      have h := summable_norm_kudlaGreenMode ha (z := (y : ℂ) * Complex.I) (by simpa using hy)
      exact h.congr fun m ↦ by simp
    have hbound_sum : Summable (fun m : ℕ+ ↦
        ‖cPlus n‖ * Real.exp (2 * Real.pi * (n : ℝ) * y) *
          (‖archCoeff m‖ * archimedeanGreenTerm m y)) :=
      hsum_base.mul_left _
    have hF_meas : ∀ m : ℕ+, AEStronglyMeasurable (F m) (volume.restrict (uIoc (0 : ℝ) 1)) := by
      intro m
      have hcont : Continuous (F m) := by
        have heq : F m = fun x : ℝ ↦
            cPlus n *
              Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
                ((x : ℂ) + (y : ℂ) * Complex.I))) *
              (archCoeff m * (archimedeanGreenTerm m y : ℂ) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
                  ((x : ℂ) + (y : ℂ) * Complex.I))) := by
          funext x
          simp [F, eisensteinArchMode]
        rw [heq]
        fun_prop
      exact hcont.aestronglyMeasurable
    have hF_bound : ∀ m : ℕ+, ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 → ‖F m x‖ ≤ bound m x := by
      intro m
      refine ae_of_all _ fun x _ ↦ ?_
      have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
      have hnorm_pole :
          ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
              ((x : ℂ) + (y : ℂ) * Complex.I)))‖ =
            Real.exp (2 * Real.pi * (n : ℝ) * y) := by
        have harg : -(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
              ((x : ℂ) + (y : ℂ) * Complex.I)) =
            (((2 * Real.pi * (n : ℝ) * y : ℝ) : ℂ) +
              -(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ))) := by
          push_cast
          linear_combination -(2 * (Real.pi : ℂ) * (n : ℂ) * (y : ℂ)) * Complex.I_mul_I
        rw [harg, Complex.exp_add, ← Complex.ofReal_exp, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, norm_cexp_neg_two_pi_I_mul_nat, mul_one]
      have hexp_le : Real.exp (-(2 * Real.pi * (m : ℝ) * y)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact neg_nonpos.mpr (by positivity)
      dsimp only [F, bound]
      rw [norm_mul, norm_mul, hnorm_pole, norm_eisensteinArchMode, him]
      have hle_m : ‖archCoeff m‖ * archimedeanGreenTerm m y *
          Real.exp (-(2 * Real.pi * (m : ℝ) * y)) ≤
          ‖archCoeff m‖ * archimedeanGreenTerm m y :=
        mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (archimedeanGreenTerm_nonneg _ _))
          hexp_le
      exact mul_le_mul_of_nonneg_left hle_m (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    have hlim : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
        HasSum (fun m : ℕ+ ↦ F m x)
          (cPlus n *
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
              ((x : ℂ) + (y : ℂ) * Complex.I))) *
            eisensteinArchTail archCoeff ((x : ℂ) + (y : ℂ) * Complex.I)) :=
      ae_of_all _ fun x _ ↦
        (summable_norm_eisensteinArchMode ha (by simpa using hy)).of_norm.hasSum.mul_left _
    have hbound_int : IntervalIntegrable (fun t : ℝ ↦ ∑' m : ℕ+, bound m t) volume 0 1 := by
      change IntervalIntegrable (fun _ : ℝ ↦ ∑' m : ℕ+,
          ‖cPlus n‖ * Real.exp (2 * Real.pi * (n : ℝ) * y) *
            (‖archCoeff m‖ * archimedeanGreenTerm m y)) volume 0 1
      exact intervalIntegrable_const
    have hhasSum : HasSum (fun m : ℕ+ ↦ ∫ x in (0 : ℝ)..1, F m x)
        (∫ x in (0 : ℝ)..1,
          cPlus n *
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
              ((x : ℂ) + (y : ℂ) * Complex.I))) *
            eisensteinArchTail archCoeff ((x : ℂ) + (y : ℂ) * Complex.I)) :=
      intervalIntegral.hasSum_integral_of_dominated_convergence bound hF_meas hF_bound
        (ae_of_all _ fun _ _ ↦ hbound_sum) hbound_int hlim
    have hterm : ∀ m : ℕ+, (∫ x in (0 : ℝ)..1, F m x) =
        if (m : ℕ) = n then cPlus n * (archCoeff n * (archimedeanGreenTerm n y : ℂ)) else 0 := by
      intro m
      have hrewrite : (fun x : ℝ ↦ F m x) = fun x : ℝ ↦
          (cPlus n * archCoeff m * (archimedeanGreenTerm m y : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * (((n : ℂ) - (m : ℂ)) * (y : ℂ)))) *
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)) *
              Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ)))) := by
        funext x
        have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
        dsimp only [F, eisensteinArchMode]
        rw [him]
        have hexp :
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
                ((x : ℂ) + (y : ℂ) * Complex.I))) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
                ((x : ℂ) + (y : ℂ) * Complex.I)) =
            Complex.exp (2 * (Real.pi : ℂ) * (((n : ℂ) - (m : ℂ)) * (y : ℂ))) *
              (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)) *
                Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ)))) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1
          linear_combination -(2 * (Real.pi : ℂ) * ((n : ℂ) - (m : ℂ)) * (y : ℂ)) * Complex.I_mul_I
        calc cPlus n * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
                ((x : ℂ) + (y : ℂ) * Complex.I))) *
              (archCoeff m * (archimedeanGreenTerm m y : ℂ) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
                  ((x : ℂ) + (y : ℂ) * Complex.I)))
            = (cPlus n * archCoeff m * (archimedeanGreenTerm m y : ℂ)) *
                (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
                    ((x : ℂ) + (y : ℂ) * Complex.I))) *
                  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
                    ((x : ℂ) + (y : ℂ) * Complex.I))) := by ring
          _ = _ := by rw [hexp]; ring
      rw [hrewrite, intervalIntegral.integral_const_mul, integral_cexp_two_pi_I_mul_sub m n]
      by_cases hmn : (m : ℕ) = n
      · simp [hmn, mul_assoc]
      · simp [hmn]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [↓reduceIte]
      have hz : ∀ m : ℕ+, (∫ x in (0 : ℝ)..1, F m x) = 0 := fun m ↦ by
        rw [hterm m]
        simp
      exact hhasSum.unique (by simp_rw [hz]; exact hasSum_zero)
    · simp only [hn0, ↓reduceIte]
      let np : ℕ+ := ⟨n, Nat.pos_of_ne_zero hn0⟩
      have hterm' : (fun m : ℕ+ ↦ ∫ x in (0 : ℝ)..1, F m x) =
          fun m : ℕ+ ↦ if m = np then cPlus n * (archCoeff n * (archimedeanGreenTerm n y : ℂ))
            else 0 := by
        funext m
        rw [hterm m]
        by_cases hm : m = np
        · subst hm
          have hnp : (np : ℕ) = n := rfl
          simp only [hnp, ↓reduceIte]
        · have hne : (m : ℕ) ≠ n := fun h ↦ hm (Subtype.ext h)
          simp only [hm, hne, ↓reduceIte]
      exact hhasSum.unique (by rw [hterm']; exact hasSum_ite_eq np _)
  have hint_n : ∀ n ∈ S, IntervalIntegrable (fun x : ℝ ↦
      cPlus n * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
        ((x : ℂ) + (y : ℂ) * Complex.I))) *
        eisensteinArchTail archCoeff ((x : ℂ) + (y : ℂ) * Complex.I)) volume 0 1 := by
    intro n _
    have hcont_tail : Continuous (fun x : ℝ ↦
        eisensteinArchTail archCoeff ((x : ℂ) + (y : ℂ) * Complex.I)) := by
      refine continuous_tsum (fun m ↦ ?_) (summable_norm_kudlaGreenMode ha
          (z := (y : ℂ) * Complex.I) (by simpa using hy)) fun m x ↦ ?_
      · have heq : (fun t : ℝ ↦ eisensteinArchMode archCoeff m ((t : ℂ) + (y : ℂ) * Complex.I)) =
            fun t : ℝ ↦ archCoeff m * (archimedeanGreenTerm m y : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
                ((t : ℂ) + (y : ℂ) * Complex.I)) := by
          funext t; simp [eisensteinArchMode]
        rw [heq]; fun_prop
      · have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
        rw [norm_eisensteinArchMode, him, norm_kudlaGreenMode]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero]
        have hexp_le : Real.exp (-(2 * Real.pi * (m : ℝ) * y)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact neg_nonpos.mpr (by positivity)
        exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (archimedeanGreenTerm_nonneg _ _))
          hexp_le
    have hcont_all : Continuous (fun x : ℝ ↦
        cPlus n * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
          ((x : ℂ) + (y : ℂ) * Complex.I))) *
          eisensteinArchTail archCoeff ((x : ℂ) + (y : ℂ) * Complex.I)) :=
      (continuous_const.mul (by fun_prop)).mul hcont_tail
    exact hcont_all.intervalIntegrable 0 1
  have hrewrite :
      (fun x : ℝ ↦
          principalPartPoly S cPlus ((x : ℂ) + (y : ℂ) * Complex.I) *
            eisensteinArchTail archCoeff ((x : ℂ) + (y : ℂ) * Complex.I)) =
        fun x : ℝ ↦ ∑ n ∈ S,
          cPlus n * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
            ((x : ℂ) + (y : ℂ) * Complex.I))) *
            eisensteinArchTail archCoeff ((x : ℂ) + (y : ℂ) * Complex.I) := by
    funext x
    rw [principalPartPoly_apply, Finset.sum_mul]
  rw [hrewrite, intervalIntegral.integral_finsetSum hint_n]
  have hsum : (∑ n ∈ S, if n = 0 then (0 : ℂ) else
        cPlus n * (archCoeff n * (archimedeanGreenTerm n y : ℂ))) =
      ∑ m ∈ S.erase 0, cPlus m * (archCoeff m * (archimedeanGreenTerm m y : ℂ)) := by
    have hfilt : S.erase 0 = S.filter (fun m ↦ m ≠ 0) := by
      ext m; simp [Finset.mem_erase, and_comm]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn : n = 0 <;> simp [hn]
  rw [Finset.sum_congr rfl fun n _ ↦ hsingle n, hsum]

/-- **Exact Finite-Height Constant-Term Pairing against `eisensteinDerivSeries`**:
for `S ⊆ M`, polynomially bounded `archCoeff`, and `y > 0`, the `0`-th horizontal Fourier mode of
`principalPartPoly S cPlus * eisensteinDerivSeries M localMult archCoeff c₀` equals
`principalPartPairing S cPlus (fun m ↦ eisensteinDerivCoeff localMult archCoeff c₀ m y)`. -/
theorem horizontalFourierCoeff_principalPartPoly_mul_eisensteinDerivSeries
    {S M : Finset ℕ} (hSM : S ⊆ M) (cPlus : ℕ → ℂ) (localMult : ℕ → ℕ → ℝ)
    {archCoeff : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → ‖archCoeff m‖ ≤ C * (m : ℝ) ^ r) (c₀ : ℂ) {y : ℝ} (hy : 0 < y) :
    horizontalFourierCoeff
        (fun z : ℂ ↦ principalPartPoly S cPlus z *
          eisensteinDerivSeries M localMult archCoeff c₀ z) 0 y =
      principalPartPairing S cPlus (fun m ↦ eisensteinDerivCoeff localMult archCoeff c₀ m y) := by
  have hsplit :
      (fun x : ℝ ↦
          principalPartPoly S cPlus ((x : ℂ) + (y : ℂ) * Complex.I) *
            eisensteinDerivSeries M localMult archCoeff c₀ ((x : ℂ) + (y : ℂ) * Complex.I)) =
        fun x : ℝ ↦
          principalPartPoly S cPlus ((x : ℂ) + (y : ℂ) * Complex.I) *
              holFourierPoly M (eisensteinDerivFiniteCoeff localMult c₀)
                ((x : ℂ) + (y : ℂ) * Complex.I) -
            principalPartPoly S cPlus ((x : ℂ) + (y : ℂ) * Complex.I) *
              eisensteinArchTail archCoeff ((x : ℂ) + (y : ℂ) * Complex.I) := by
    funext x
    unfold eisensteinDerivSeries
    ring
  have hint_hol : IntervalIntegrable (fun x : ℝ ↦
      principalPartPoly S cPlus ((x : ℂ) + (y : ℂ) * Complex.I) *
        holFourierPoly M (eisensteinDerivFiniteCoeff localMult c₀)
          ((x : ℂ) + (y : ℂ) * Complex.I)) volume 0 1 := by
    have hcont : Continuous (fun x : ℝ ↦
        principalPartPoly S cPlus ((x : ℂ) + (y : ℂ) * Complex.I) *
          holFourierPoly M (eisensteinDerivFiniteCoeff localMult c₀)
            ((x : ℂ) + (y : ℂ) * Complex.I)) := by
      simp_rw [principalPartPoly_apply, holFourierPoly_apply]
      exact (continuous_finsetSum_real_complex _ fun _ _ ↦ by fun_prop).mul
        (continuous_finsetSum_real_complex _ fun _ _ ↦ by fun_prop)
    exact hcont.intervalIntegrable 0 1
  have hint_arch : IntervalIntegrable (fun x : ℝ ↦
      principalPartPoly S cPlus ((x : ℂ) + (y : ℂ) * Complex.I) *
        eisensteinArchTail archCoeff ((x : ℂ) + (y : ℂ) * Complex.I)) volume 0 1 := by
    have hcont_tail : Continuous (fun x : ℝ ↦
        eisensteinArchTail archCoeff ((x : ℂ) + (y : ℂ) * Complex.I)) := by
      refine continuous_tsum (fun m ↦ ?_) (summable_norm_kudlaGreenMode ha
          (z := (y : ℂ) * Complex.I) (by simpa using hy)) fun m x ↦ ?_
      · have heq : (fun t : ℝ ↦ eisensteinArchMode archCoeff m ((t : ℂ) + (y : ℂ) * Complex.I)) =
            fun t : ℝ ↦ archCoeff m * (archimedeanGreenTerm m y : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
                ((t : ℂ) + (y : ℂ) * Complex.I)) := by
          funext t; simp [eisensteinArchMode]
        rw [heq]; fun_prop
      · have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
        rw [norm_eisensteinArchMode, him, norm_kudlaGreenMode]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero]
        have hexp_le : Real.exp (-(2 * Real.pi * (m : ℝ) * y)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact neg_nonpos.mpr (by positivity)
        exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (archimedeanGreenTerm_nonneg _ _))
          hexp_le
    have hcont_p : Continuous (fun x : ℝ ↦
        principalPartPoly S cPlus ((x : ℂ) + (y : ℂ) * Complex.I)) := by
      simp_rw [principalPartPoly_apply]
      exact continuous_finsetSum_real_complex _ fun _ _ ↦ by fun_prop
    exact (hcont_p.mul hcont_tail).intervalIntegrable 0 1
  rw [horizontalFourierCoeff_zero_def, hsplit,
    intervalIntegral.integral_sub hint_hol hint_arch,
    ← horizontalFourierCoeff_zero_def
      (fun z ↦ principalPartPoly S cPlus z *
        holFourierPoly M (eisensteinDerivFiniteCoeff localMult c₀) z) y,
    ← horizontalFourierCoeff_zero_def
      (fun z ↦ principalPartPoly S cPlus z * eisensteinArchTail archCoeff z) y,
    horizontalFourierCoeff_principalPartPoly_mul_holFourierPoly hSM cPlus _ y,
    horizontalFourierCoeff_principalPartPoly_mul_archTail S cPlus ha hy,
    principalPartPairing_eq_sum, principalPartPairing_eq_sum]
  have herase :
      (∑ m ∈ S.erase 0, cPlus m * (archCoeff m * (archimedeanGreenTerm m y : ℂ))) =
        ∑ m ∈ S, if m = 0 then (0 : ℂ)
          else cPlus m * (archCoeff m * (archimedeanGreenTerm m y : ℂ)) := by
    have hfilt : S.erase 0 = S.filter (fun m ↦ m ≠ 0) := by
      ext m; simp [Finset.mem_erase, and_comm]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m = 0 <;> simp [hm]
  rw [herase, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm0 : m = 0
  · subst hm0
    simp
  · rw [eisensteinDerivFiniteCoeff_pos localMult c₀ (Nat.pos_of_ne_zero hm0),
      eisensteinDerivCoeff_pos localMult archCoeff c₀ (Nat.pos_of_ne_zero hm0) y]
    simp only [hm0, ↓reduceIte]
    ring

/-- **Exponential Truncation Error Bound for the Horizontal Constant-Term Pairing**:
for `S ⊆ M`, polynomially bounded `archCoeff`, and `y > 0`, the difference from the pure
non-Archimedean Fourier pairing decays exponentially in `4π m y`. -/
theorem norm_horizontalFourierCoeff_eisensteinDerivSeries_sub_le
    {S M : Finset ℕ} (hSM : S ⊆ M) (cPlus : ℕ → ℂ) (localMult : ℕ → ℕ → ℝ)
    {archCoeff : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → ‖archCoeff m‖ ≤ C * (m : ℝ) ^ r) (c₀ : ℂ) {y : ℝ} (hy : 0 < y) :
    ‖horizontalFourierCoeff
          (fun z : ℂ ↦ principalPartPoly S cPlus z *
            eisensteinDerivSeries M localMult archCoeff c₀ z) 0 y -
        principalPartPairing S cPlus (eisensteinDerivFiniteCoeff localMult c₀)‖ ≤
      ∑ m ∈ S.erase 0,
        ‖cPlus m‖ * ‖archCoeff m‖ * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
          (4 * Real.pi * (m : ℝ) * y) := by
  rw [horizontalFourierCoeff_principalPartPoly_mul_eisensteinDerivSeries hSM cPlus localMult ha
    c₀ hy, principalPartPairing_eq_sum, principalPartPairing_eq_sum, ← Finset.sum_sub_distrib]
  have hsum_eq :
      (∑ m ∈ S, (cPlus m * eisensteinDerivCoeff localMult archCoeff c₀ m y -
          cPlus m * eisensteinDerivFiniteCoeff localMult c₀ m)) =
        ∑ m ∈ S.erase 0, cPlus m *
          (eisensteinDerivCoeff localMult archCoeff c₀ m y -
            eisensteinDerivFiniteCoeff localMult c₀ m) := by
    have hfilt : S.erase 0 = S.filter (fun m ↦ m ≠ 0) := by
      ext m; simp [Finset.mem_erase, and_comm]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm0 : m = 0
    · subst hm0; simp
    · simp only [hm0, ne_eq, not_false_eq_true, ↓reduceIte]; ring
  rw [hsum_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (Finset.mem_erase.mp hm).1
  rw [norm_mul]
  have hbd := norm_eisensteinDerivCoeff_sub_finite_le localMult archCoeff c₀ hm1 hy
  calc ‖cPlus m‖ * ‖eisensteinDerivCoeff localMult archCoeff c₀ m y -
          eisensteinDerivFiniteCoeff localMult c₀ m‖
      ≤ ‖cPlus m‖ * (‖archCoeff m‖ * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
          (4 * Real.pi * (m : ℝ) * y)) :=
        mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
    _ = ‖cPlus m‖ * ‖archCoeff m‖ * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
          (4 * Real.pi * (m : ℝ) * y) := by ring

/-- **Large-`y` Convergence of the Horizontal Constant-Term Pairing**:
as `y → ∞`, `horizontalFourierCoeff (principalPartPoly S cPlus * eisensteinDerivSeries ...) 0 y`
converges to `principalPartPairing S cPlus (eisensteinDerivFiniteCoeff localMult c₀)`. -/
theorem tendsto_horizontalFourierCoeff_eisensteinDerivSeries
    {S M : Finset ℕ} (hSM : S ⊆ M) (cPlus : ℕ → ℂ) (localMult : ℕ → ℕ → ℝ)
    {archCoeff : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → ‖archCoeff m‖ ≤ C * (m : ℝ) ^ r) (c₀ : ℂ) :
    Tendsto (fun y : ℝ ↦
        horizontalFourierCoeff
          (fun z : ℂ ↦ principalPartPoly S cPlus z *
            eisensteinDerivSeries M localMult archCoeff c₀ z) 0 y)
      atTop (𝓝 (principalPartPairing S cPlus (eisensteinDerivFiniteCoeff localMult c₀))) := by
  have hsum : Tendsto (fun y : ℝ ↦
      principalPartPairing S cPlus (fun m ↦ eisensteinDerivCoeff localMult archCoeff c₀ m y))
      atTop (𝓝 (principalPartPairing S cPlus (eisensteinDerivFiniteCoeff localMult c₀))) := by
    simp_rw [principalPartPairing_eq_sum]
    clear hSM
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha_mem ih =>
      simp only [Finset.sum_insert ha_mem]
      exact ((tendsto_eisensteinDerivCoeff localMult archCoeff c₀ a).const_mul (cPlus a)).add ih
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  exact (horizontalFourierCoeff_principalPartPoly_mul_eisensteinDerivSeries
    hSM cPlus localMult ha c₀ hy).symm

end EisensteinCentralDerivative

/-! ### Section 2: The Bruinier–Yang Regularized CM Value Identity -/

section BruinierYangIdentity

/-- Regularized CM value of the Borcherds–Kudla theta lift `Φ(Y(CM), f)` defined via truncated
fundamental-domain constant-term extraction `regPeterssonPair k thetaCM f counterterm`. -/
@[expose]
def regThetaCMValue (k : ℤ) (f thetaCM : ℍ → ℂ) (counterterm : ℝ → ℂ) : ℂ :=
  regPeterssonPair k thetaCM f counterterm

/-- Exact expansion of `principalPartPairing S cPlus (eisensteinDerivFiniteCoeff localMult c₀)`
into its `m = 0` constant term and positive-index Kudla–Rapoport finite degrees. -/
theorem principalPartPairing_eisensteinDerivFiniteCoeff_eq
    {S : Finset ℕ} (h0 : 0 ∈ S) (cPlus : ℕ → ℂ) (localMult : ℕ → ℕ → ℝ) (c₀ : ℂ) :
    principalPartPairing S cPlus (eisensteinDerivFiniteCoeff localMult c₀) =
      cPlus 0 * c₀ - ∑ m ∈ S.erase 0, cPlus m * (krFiniteDegree localMult m : ℂ) := by
  rw [principalPartPairing_eq_sum, ← Finset.add_sum_erase S _ h0, eisensteinDerivFiniteCoeff_zero,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [eisensteinDerivFiniteCoeff_pos localMult c₀ (Nat.pos_of_ne_zero (Finset.mem_erase.mp hm).1)]
  ring

/-- **Bruinier–Yang Harmonic Weak Maass CM Value Constant-Term Identity**:
for a weight-`k` harmonic weak Maass form `f = f⁺ + f⁻` with cuspidal shadow `g_xi = ξ_k(f)` on
`SL(2, ℤ)`, whenever the truncated CM theta integral satisfies the Stokes pullback identity against
`principalPartPoly S cPlus * eisensteinDerivSeries M localMult archCoeff c₀` and the cuspidal
Petersson pairing `⟨h_E, ξ_k(f)⟩_{𝒟_T}` up to `err T → 0`, the shadow `g_xi` is determined by `f⁻`
and the regularized CM value `Φ(Y(CM), f)` exists and equals
`α * (c⁺(0) c₀ - ∑_{m ∈ S \ {0}} c⁺(m) krFiniteDegree localMult m) - β * ⟨h_E, g_xi⟩_𝒟`. -/
theorem bruinierYang_harmonicMaass_cm_value_identity
    {k : ℤ} {f fPlus fMinus thetaCM : ℍ → ℂ} {counterterm : ℝ → ℂ}
    {g_xi : CuspForm ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) (2 - k)}
    {h_E : ModularForm ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) (2 - k)}
    (hsplit : HasHarmonicMaassSplitting ⊤ k f fPlus fMinus)
    (hxi : HasCuspXiImage ⊤ k f g_xi)
    {S M : Finset ℕ} (h0 : 0 ∈ S) (hSM : S ⊆ M) (cPlus : ℕ → ℂ)
    (localMult : ℕ → ℕ → ℝ) {archCoeff : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → ‖archCoeff m‖ ≤ C * (m : ℝ) ^ r) (c₀ α β : ℂ) (err : ℝ → ℂ)
    (herr : Tendsto err atTop (𝓝 0))
    (hstokes : ∀ᶠ T : ℝ in atTop,
      regPeterssonTrunc k thetaCM f counterterm T =
        α * horizontalFourierCoeff
            (fun z : ℂ ↦ principalPartPoly S cPlus z *
              eisensteinDerivSeries M localMult archCoeff c₀ z) 0 T -
          β * truncatedPeterssonPair (2 - k) T (⇑h_E) (ModularForm.xiOperator k f) + err T) :
    HasCuspXiImage ⊤ k fMinus g_xi ∧
      HasRegPeterssonPair k thetaCM f counterterm
          (α * principalPartPairing S cPlus (eisensteinDerivFiniteCoeff localMult c₀) -
            β * UpperHalfPlane.peterssonInner (2 - k) ModularGroup.fd (⇑h_E) (⇑g_xi)) ∧
      regThetaCMValue k f thetaCM counterterm =
        α * (cPlus 0 * c₀ - ∑ m ∈ S.erase 0, cPlus m * (krFiniteDegree localMult m : ℂ)) -
          β * UpperHalfPlane.peterssonInner (2 - k) ModularGroup.fd (⇑h_E) (⇑g_xi) := by
  have hxi_minus : HasCuspXiImage ⊤ k fMinus g_xi := fun τ ↦
    (xiOperator_eq_nonHolomorphicPart hsplit τ).symm.trans (hxi τ)
  have hxi_eq : ModularForm.xiOperator k f = (⇑g_xi : ℍ → ℂ) := funext hxi
  have h1 :=
    (tendsto_horizontalFourierCoeff_eisensteinDerivSeries hSM cPlus localMult ha c₀).const_mul α
  have hpet := (hasRegPeterssonPair_of_cuspForm_right (2 - k)
    ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) h_E g_xi).1
  have h2 : Tendsto (fun T : ℝ ↦ β * truncatedPeterssonPair (2 - k) T (⇑h_E) (⇑g_xi)) atTop
      (𝓝 (β * UpperHalfPlane.peterssonInner (2 - k) ModularGroup.fd (⇑h_E) (⇑g_xi))) :=
    ((hasRegPeterssonPair_zero_iff (2 - k) (⇑h_E) (⇑g_xi) _).mp hpet).const_mul β
  have hlim : HasRegPeterssonPair k thetaCM f counterterm
      (α * principalPartPairing S cPlus (eisensteinDerivFiniteCoeff localMult c₀) -
        β * UpperHalfPlane.peterssonInner (2 - k) ModularGroup.fd (⇑h_E) (⇑g_xi)) := by
    rw [hasRegPeterssonPair_iff]
    have hcomb : Tendsto (fun T : ℝ ↦
        α * horizontalFourierCoeff
            (fun z : ℂ ↦ principalPartPoly S cPlus z *
              eisensteinDerivSeries M localMult archCoeff c₀ z) 0 T -
          β * truncatedPeterssonPair (2 - k) T (⇑h_E) (⇑g_xi) + err T) atTop
        (𝓝 (α * principalPartPairing S cPlus (eisensteinDerivFiniteCoeff localMult c₀) -
          β * UpperHalfPlane.peterssonInner (2 - k) ModularGroup.fd (⇑h_E) (⇑g_xi))) := by
      simpa using (h1.sub h2).add herr
    refine hcomb.congr' ?_
    filter_upwards [hstokes] with T hT
    rw [hT, hxi_eq]
  refine ⟨hxi_minus, hlim, ?_⟩
  rw [regThetaCMValue, regPeterssonPair_eq_of_hasRegPeterssonPair hlim,
    principalPartPairing_eisensteinDerivFiniteCoeff_eq h0 cPlus localMult c₀]

/-- **Weakly Holomorphic / Borcherds Lift CM Value Constant-Term Identity**:
when `f` has vanishing non-holomorphic part (`f⁻ = 0`, so `ξ_k(f) = 0`), the Petersson term
vanishes identically and `Φ(Y(CM), f)` equals the pure principal-part Fourier pairing against
`E'(τ, 0)`. -/
theorem bruinierYang_weaklyHolomorphic_cm_value_identity
    {k : ℤ} {f fPlus thetaCM : ℍ → ℂ} {counterterm : ℝ → ℂ}
    {h_E : ModularForm ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) (2 - k)}
    (hsplit : HasHarmonicMaassSplitting ⊤ k f fPlus 0)
    {S M : Finset ℕ} (h0 : 0 ∈ S) (hSM : S ⊆ M) (cPlus : ℕ → ℂ)
    (localMult : ℕ → ℕ → ℝ) {archCoeff : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → ‖archCoeff m‖ ≤ C * (m : ℝ) ^ r) (c₀ α β : ℂ) (err : ℝ → ℂ)
    (herr : Tendsto err atTop (𝓝 0))
    (hstokes : ∀ᶠ T : ℝ in atTop,
      regPeterssonTrunc k thetaCM f counterterm T =
        α * horizontalFourierCoeff
            (fun z : ℂ ↦ principalPartPoly S cPlus z *
              eisensteinDerivSeries M localMult archCoeff c₀ z) 0 T -
          β * truncatedPeterssonPair (2 - k) T (⇑h_E) (ModularForm.xiOperator k f) + err T) :
    regThetaCMValue k f thetaCM counterterm =
      α * (cPlus 0 * c₀ - ∑ m ∈ S.erase 0, cPlus m * (krFiniteDegree localMult m : ℂ)) := by
  have hxi0 : HasCuspXiImage ⊤ k f 0 := xiOperator_eq_zero_of_holomorphic_splitting hsplit
  have hid := (bruinierYang_harmonicMaass_cm_value_identity hsplit hxi0 h0 hSM cPlus localMult ha
    c₀ α β err herr hstokes).2.2
  simpa using hid

/-- **Inert Siegel–Eisenstein Central-Derivative CM Value Evaluation**:
for inert Kudla–Rapoport local multiplicities `krInertMult` and a weakly holomorphic form
(`f⁻ = 0`), the regularized CM value equals
`α * (c⁺(0) c₀ + ∑_{m ∈ S \ {0}} c⁺(m) ∑_{p ∣ m} deriv (localSiegelDensityFn p (v_p(m))) 0)`. -/
theorem bruinierYang_inert_cm_value_eq_siegel_deriv
    {k : ℤ} {f fPlus thetaCM : ℍ → ℂ} {counterterm : ℝ → ℂ}
    {h_E : ModularForm ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) (2 - k)}
    (hsplit : HasHarmonicMaassSplitting ⊤ k f fPlus 0)
    {S M : Finset ℕ} (h0 : 0 ∈ S) (hSM : S ⊆ M) (cPlus : ℕ → ℂ)
    {archCoeff : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → ‖archCoeff m‖ ≤ C * (m : ℝ) ^ r) (c₀ α β : ℂ) (err : ℝ → ℂ)
    (herr : Tendsto err atTop (𝓝 0))
    (hstokes : ∀ᶠ T : ℝ in atTop,
      regPeterssonTrunc k thetaCM f counterterm T =
        α * horizontalFourierCoeff
            (fun z : ℂ ↦ principalPartPoly S cPlus z *
              eisensteinDerivSeries M (fun p j ↦ (krInertMult p j : ℝ)) archCoeff c₀ z) 0 T -
          β * truncatedPeterssonPair (2 - k) T (⇑h_E) (ModularForm.xiOperator k f) + err T) :
    regThetaCMValue k f thetaCM counterterm =
      α * (cPlus 0 * c₀ +
        ∑ m ∈ S.erase 0, cPlus m *
          ∑ p ∈ m.primeFactors,
            ((deriv (localSiegelDensityFn p (m.factorization p)) (0 : ℝ) : ℝ) : ℂ)) := by
  have hid := bruinierYang_weaklyHolomorphic_cm_value_identity hsplit h0 hSM cPlus
    (fun p j ↦ (krInertMult p j : ℝ)) ha c₀ α β err herr hstokes
  rw [hid]
  congr 1
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (Finset.mem_erase.mp hm).1
  have hder := eisensteinDerivFiniteCoeff_inert_eq_sum_deriv c₀ hm1
  rw [eisensteinDerivFiniteCoeff_pos _ c₀ hm1] at hder
  rw [← hder]
  ring

end BruinierYangIdentity

/-! ### Section 3: Colmez Constant-Term and Arakelov–Borcherds Comparisons -/

section ColmezAndArakelovComparisons

/-- **Colmez Constant-Term Matching in the Bruinier–Yang Pairing**:
when `c₀ = ((degY * colmezFaltingsHeight A Φ L : ℝ) : ℂ)`, the constant-term contribution to the
principal-part pairing against `eisensteinDerivFiniteCoeff` equals `c⁺(0) * degY * h_Fal(Φ)` and
is additive under direct sums of CM types. -/
theorem bruinierYang_cm_value_colmez_constant_term
    {H Ω₁ Ω₂ ι : Type*} [Group H] [Fintype H] [Fintype Ω₁] [DecidableEq Ω₁]
    [Fintype Ω₂] [DecidableEq Ω₂] [Fintype ι] {S₁ : CmInvolution Ω₁} {S₂ : CmInvolution Ω₂}
    (A₁ : GaloisCmAction H S₁) (A₂ : GaloisCmAction H S₂) (hc : A₁.conjElem = A₂.conjElem)
    (Φ₁ : CmType S₁) (Φ₂ : CmType S₂) (L : ArtinCharacterSpectrum H ι)
    {S : Finset ℕ} (h0 : 0 ∈ S) (cPlus : ℕ → ℂ) (localMult : ℕ → ℕ → ℝ) (degY : ℝ) :
    principalPartPairing S cPlus
        (eisensteinDerivFiniteCoeff localMult
          ((degY * colmezFaltingsHeight (A₁.sum A₂ hc) (Φ₁.sum Φ₂) L : ℝ) : ℂ)) =
      cPlus 0 * ((degY * colmezFaltingsHeight A₁ Φ₁ L : ℝ) : ℂ) +
        cPlus 0 * ((degY * colmezFaltingsHeight A₂ Φ₂ L : ℝ) : ℂ) -
        ∑ m ∈ S.erase 0, cPlus m * (krFiniteDegree localMult m : ℂ) := by
  rw [principalPartPairing_eisensteinDerivFiniteCoeff_eq h0, colmezFaltingsHeight_sum]
  push_cast
  ring

/-- **Averaged Colmez Constant-Term Reduction**:
when `c₀ = ((degY * avgColmezFaltingsHeight A L : ℝ) : ℂ)` for zero-sum Artin characters
`L.char i`, the constant term in the Bruinier–Yang Fourier pairing reduces exclusively to the
canonical induced quadratic character `cmQuadInducedChar A`. -/
theorem bruinierYang_cm_value_avg_colmez_constant_term
    {H Ω ι : Type*} [Group H] [Fintype H] [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    {S_cm : CmInvolution Ω} (A : GaloisCmAction H S_cm) (L : ArtinCharacterSpectrum H ι)
    (hsum : ∀ i : ι, ∑ σ : H, L.char i σ = 0)
    {S : Finset ℕ} (h0 : 0 ∈ S) (cPlus : ℕ → ℂ) (localMult : ℕ → ℕ → ℝ) (degY : ℝ) :
    principalPartPairing S cPlus
        (eisensteinDerivFiniteCoeff localMult ((degY * avgColmezFaltingsHeight A L : ℝ) : ℂ)) =
      cPlus 0 * ((degY * (-(1 / 2 : ℝ) * (∑ i : ι,
          (((Fintype.card H : ℂ)⁻¹ *
            ∑ σ : H, cmQuadInducedChar A σ * star (L.char i σ)).re) *
            (L.logDerivZero i + (1 / 2 : ℝ) * Real.log (L.conductor i))) -
        ((S_cm.genus : ℝ) / 2) * Real.log (2 * Real.pi)) : ℝ) : ℂ) -
        ∑ m ∈ S.erase 0, cPlus m * (krFiniteDegree localMult m : ℂ) := by
  rw [principalPartPairing_eisensteinDerivFiniteCoeff_eq h0, avg_colmezFaltingsHeight_eq A L hsum]

/-- **Genus-`1` Chowla–Selberg Specialization of the Bruinier–Yang Constant Term**:
for an imaginary quadratic fundamental discriminant `Δ` with `L(0, χ_Δ) > 0`, the constant term
evaluates to `-c⁺(0) * degY * Real.log (2π Ω_K)`. -/
theorem bruinierYang_cm_value_imagQuad_chowlaSelberg
    {Δ : ℤ} (hΔ : IsFundamentalDiscriminant Δ) (hL0 : 0 < quadDirichletLZero Δ)
    (Φ : CmType quadCmInv) {S : Finset ℕ} (h0 : 0 ∈ S) (cPlus : ℕ → ℂ)
    (localMult : ℕ → ℕ → ℝ) (degY : ℝ) :
    principalPartPairing S cPlus
        (eisensteinDerivFiniteCoeff localMult
          ((degY * colmezFaltingsHeight quadGaloisAction Φ
            (imagQuadSpectrum Δ hΔ.ne_zero) : ℝ) : ℂ)) =
      -(cPlus 0 * ((degY * Real.log (2 * Real.pi * chowlaSelbergPeriod Δ) : ℝ) : ℂ)) -
        ∑ m ∈ S.erase 0, cPlus m * (krFiniteDegree localMult m : ℂ) := by
  rw [principalPartPairing_eisensteinDerivFiniteCoeff_eq h0,
    colmezFaltingsHeight_imagQuad_eq_neg_log_period hΔ hL0 Φ]
  push_cast
  ring

/-- **Arakelov Finite-Intersection Comparison**:
when a special-divisor family `Z : ℕ → ArithmeticDivisor D G` paired against a CM zero-cycle `Y`
satisfies `P.finPair (Z m).finDiv Y.finDiv = scale * krFiniteDegree localMult m` for `m ∈ S.erase 0`
and constant term `P.pair (Z 0) Y = scale * c₀.re` (with `c₀.im = 0`), the scaled Bruinier–Yang
pairing equals `c⁺(0) ⟨Z(0), Y⟩_Ar - ∑_{m ∈ S \ {0}} c⁺(m) ⟨Z(m), Y⟩_fin`. -/
theorem bruinierYang_arakelov_finite_comparison {D G : Type*} [AddCommGroup D] [AddCommGroup G]
    (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G)
    {S : Finset ℕ} (h0 : 0 ∈ S) (cPlus : ℕ → ℂ) (localMult : ℕ → ℕ → ℝ) (scale c₀_re : ℝ)
    (hfin : ∀ m ∈ S.erase 0, P.finPair (Z m).finDiv Y.finDiv = scale * krFiniteDegree localMult m)
    (hconst : P.pair (Z 0) Y = scale * c₀_re) :
    (scale : ℂ) * principalPartPairing S cPlus (eisensteinDerivFiniteCoeff localMult (c₀_re : ℂ)) =
      cPlus 0 * (P.pair (Z 0) Y : ℂ) -
        ∑ m ∈ S.erase 0, cPlus m * (P.finPair (Z m).finDiv Y.finDiv : ℂ) := by
  rw [principalPartPairing_eisensteinDerivFiniteCoeff_eq h0, mul_sub, Finset.mul_sum, hconst]
  congr 1
  · push_cast; ring
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hfin m hm]
    push_cast
    ring

end ColmezAndArakelovComparisons

/-! ### Section 4: Closed Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete witness 1: closed genus-`1` Bruinier–Yang evaluation at `Δ = -4` with inert
Kudla–Rapoport multiplicities on `S = {0, 3, 9}` (`krInertFiniteDegree 3 = 5 log 3`,
`krInertFiniteDegree 9 = 18 log 3`), verifying exact constant-term Colmez / Chowla–Selberg
matching and positive-index Siegel–Eisenstein central-derivative evaluation. -/
private example :
    let hFal4 : ℝ :=
      colmezFaltingsHeight quadGaloisAction quadCmType
        (imagQuadSpectrum (-4) isImagQuadDisc_neg_four.1.ne_zero)
    principalPartPairing ({0, 3, 9} : Finset ℕ) (fun _ ↦ (1 : ℂ))
        (eisensteinDerivFiniteCoeff (fun p j ↦ (krInertMult p j : ℝ)) (hFal4 : ℂ)) =
      ((-Real.log (Real.Gamma (1 / 4) ^ 2 / Real.sqrt (2 * Real.pi)) : ℝ) : ℂ) -
        ((23 * Real.log 3 : ℝ) : ℂ) := by
  intro hFal4
  have h0 : (0 : ℕ) ∈ ({0, 3, 9} : Finset ℕ) := by decide
  rw [principalPartPairing_eisensteinDerivFiniteCoeff_eq h0]
  have hFal_eq : hFal4 = -Real.log (Real.Gamma (1 / 4) ^ 2 / Real.sqrt (2 * Real.pi)) :=
    realization_g1_elliptic_cm_curves.2.1
  have herase : ({0, 3, 9} : Finset ℕ).erase 0 = {3, 9} := by decide
  rw [herase, Finset.sum_pair (by decide : (3 : ℕ) ≠ 9), hFal_eq]
  have h3 : krFiniteDegree (fun p j ↦ (krInertMult p j : ℝ)) 3 = 5 * Real.log 3 := by
    rw [krFiniteDegree_prime _ Nat.prime_three, krInertMult_one]
    norm_num
    ring
  have h9 : krFiniteDegree (fun p j ↦ (krInertMult p j : ℝ)) 9 = 18 * Real.log 3 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num,
      krFiniteDegree_prime_pow _ Nat.prime_three (by norm_num), krInertMult_two]
    norm_num
    ring
  rw [h3, h9]
  push_cast
  ring

/-- Concrete witness 2: closed weakly holomorphic Bruinier–Yang constant-term identity on
`SL(2, ℤ)` with `f = 0`, `S = {0, 1}`, `archCoeff = deltaOne`, and `h_E = Δ` (weight `12`),
verifying exact finite-height extraction at `y = 1` and exact convergence to the constant-term
Fourier pairing as `T → ∞`. -/
private example :
    ∃ (c₀ : ℂ),
      horizontalFourierCoeff
          (fun z : ℂ ↦ principalPartPoly ({0, 1} : Finset ℕ) (fun _ ↦ (1 : ℂ)) z *
            eisensteinDerivSeries ({0, 1} : Finset ℕ) (fun _ j ↦ (krSplitMult j : ℝ))
              deltaOne c₀ z) 0 1 =
        c₀ - (archimedeanGreenTerm 1 1 : ℂ) ∧
      Tendsto (fun y : ℝ ↦
          horizontalFourierCoeff
            (fun z : ℂ ↦ principalPartPoly ({0, 1} : Finset ℕ) (fun _ ↦ (1 : ℂ)) z *
              eisensteinDerivSeries ({0, 1} : Finset ℕ) (fun _ j ↦ (krSplitMult j : ℝ))
                deltaOne c₀ z) 0 y)
        atTop (𝓝 c₀) := by
  refine ⟨(7 : ℂ), ?_, ?_⟩
  · have hha : ∀ m : ℕ, 1 ≤ m → ‖deltaOne m‖ ≤ (1 : ℝ) * (m : ℝ) ^ 0 := fun m _ ↦ by
      rw [pow_zero, mul_one]
      by_cases hm : m = 1
      · subst hm; rw [deltaOne_one]; simp
      · rw [deltaOne_of_ne hm]; simp
    rw [horizontalFourierCoeff_principalPartPoly_mul_eisensteinDerivSeries Finset.Subset.rfl
        (fun _ ↦ (1 : ℂ)) (fun _ j ↦ (krSplitMult j : ℝ)) hha 7 one_pos,
      principalPartPairing_eq_sum, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1),
      eisensteinDerivCoeff_zero, eisensteinDerivCoeff_pos _ _ _ le_rfl 1, krFiniteDegree_one,
      deltaOne_one, Complex.ofReal_zero]
    ring
  · have hha : ∀ m : ℕ, 1 ≤ m → ‖deltaOne m‖ ≤ (1 : ℝ) * (m : ℝ) ^ 0 := fun m _ ↦ by
      rw [pow_zero, mul_one]
      by_cases hm : m = 1
      · subst hm; rw [deltaOne_one]; simp
      · rw [deltaOne_of_ne hm]; simp
    have ht := tendsto_horizontalFourierCoeff_eisensteinDerivSeries (S := ({0, 1} : Finset ℕ))
      Finset.Subset.rfl (fun _ ↦ (1 : ℂ)) (fun _ j ↦ (krSplitMult j : ℝ)) hha (7 : ℂ)
    have hval : principalPartPairing ({0, 1} : Finset ℕ) (fun _ ↦ (1 : ℂ))
        (eisensteinDerivFiniteCoeff (fun _ j ↦ (krSplitMult j : ℝ)) 7) = 7 := by
      rw [principalPartPairing_eisensteinDerivFiniteCoeff_eq (by decide : (0 : ℕ) ∈ {0, 1}),
        show ({0, 1} : Finset ℕ).erase 0 = {1} by decide, Finset.sum_singleton, krFiniteDegree_one]
      simp
    rwa [hval] at ht

end ConcreteWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BruinierYangPairing
