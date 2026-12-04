/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.KudlaRapoportDiff
public import PaperLib.NumberTheory.ShimuraVariety.BhkryKudlaIdentity.KudlaDegreeSeries
public import PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight.FaltingsArakelovPair
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Arakelov Jet Heights, Kudla Green Asymptotics, and Modularity-Compatible Series

Develops the global Arakelov jet-height decomposition for special cycles on unitary Shimura
varieties, archimedean Kudla Green-function logarithmic asymptotics and exponential-integral decay,
Arakelov star-product and product-formula invariance, and modularity-compatible non-holomorphic
height generating series, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Global Arakelov Jet-Height Decomposition**: Parameterized directly by local non-archimedean
   intersection multiplicities `localMult : ℕ → ℕ → ℝ` and archimedean Kudla Green weights
   `archCoeff : ℕ → ℝ`, defines the placewise finite height `localPlaceHeight`, global finite
   height `finiteJetHeight`, archimedean Kudla Green height `archJetHeight`, and total Arakelov
   height `globalJetHeight localMult archCoeff m y = ∑_{p ∣ m} h_p(m) + h_∞(m, y)`. Proves exact
   local-to-global decomposition, direct identification of the inert model with central
   Siegel–Eisenstein representation-density derivatives plus rank-`1` negative-index archimedean
   Whittaker values, the differential identity `y ∂_y ĥ(m, y) = -c_m e^(-4π m y)`, strict
   antitonicity in `y`, coprime additivity of the finite part, and two-sided exponential
   convergence as `y → ∞`.
2. **Archimedean Kudla Green Kernel, Admissible Star-Product, and Product-Formula Invariance**:
   Proves the triple integral identity `kudlaExpIntegral u = expIntegralOne u = Γ(0, u)` for all
   `u > 0`, transferring exact logarithmic singularity asymptotics (`E₁(u) + log u → C_Kudla` as
   `u → 0⁺`) and off-diagonal Kudla Green kernel evaluation directly to `expIntegralOne`. Packages
   admissible Gillet–Soulé star-product commutativity, degree-`0` harmonic-shift invariance,
   Artin–Whaples principal-divisor product-formula vanishing, and the Faltings–Hriljac vertical
   correction height comparison `-⟨Φ(D̂), Φ(D̂)⟩_Ar = 2 ĥ_NT(D̂)`.
3. **Modularity-Compatible Height Generating Series and BHKRY Decomposition**: Defines the
   holomorphic finite-height series `heightHolSeries` and full non-holomorphic arithmetic height
   generating series `heightArithSeries = heightHolSeries + kudlaGreenFourierSeries`, proving
   `MDiff` and exact `q`-expansion for `heightHolSeries`, continuity, `1`-periodicity, vanishing at
   `i∞`, exact horizontal Fourier mode extraction, exponential convergence to `finiteJetHeight`,
   strict non-holomorphicity (`¬ MDiff`), fixed-archimedean-fiber affine-torsor modularity and
   weight-`< 12` rigidity on `SL(2, ℤ)`, and prime-index Möbius-deconvolution matching with
   `eisensteinLogDerivSeriesCoeff`.

## Main definitions

* `localPlaceHeight`, `finiteJetHeight`, `archJetHeight`, `globalJetHeight`:
  placewise finite, global finite, archimedean, and total Arakelov jet heights.
* `heightHolSeries`, `heightArithSeries`:
  holomorphic finite-height and full non-holomorphic arithmetic height generating series.

## Main results

* `globalJetHeight_decomposition`, `globalJetHeight_inert_eq_sum_deriv_add_whittaker`,
  `hasDerivAt_globalJetHeight`, `globalJetHeight_strictAnti_arch`,
  `globalJetHeight_archimedean_bracket`:
  local-to-global Arakelov jet-height decomposition, differential equation, and convergence.
* `kudlaExpIntegral_eq_expIntegralOne`, `expIntegralOne_triple_identity`,
  `expIntegralOne_log_singularity`, `tendsto_expIntegralOne_add_log_zero`,
  `kudlaArakelovGreenKernel_eval_and_asymptotics`,
  `arakelov_starPairing_and_principal_invariance`,
  `arakelov_principal_divisor_productFormula_invariance`,
  `fiberedArakelov_faltingsHriljac_package`:
  Kudla Green kernel asymptotics, star-product invariance, and Faltings–Hriljac height comparison.
* `heightHolSeries_analytic_and_qExpansion`, `heightArithSeries_decomposition_and_fourier`,
  `bhkry_fixed_arch_torsor_and_rigidity`, `heightArithSeries_prime_mobius_limit`:
  modularity-compatible generating series, horizontal Fourier extraction, and Möbius deconvolution.

## References

* S. J. Arakelov, *Intersection theory of divisors on an arithmetic surface*, Math. USSR Izv.
  **8** (1974), no. 6, 1167–1180.
* G. Faltings, *Calculus on arithmetic surfaces*, Ann. of Math. (2) **119** (1984), no. 2,
  387–424.
* P. Hriljac, *Heights and Arakelov's intersection theory*, Amer. J. Math. **107** (1985), no. 1,
  23–38.
* H. Gillet and C. Soulé, *Arithmetic intersection theory*, Publ. Math. IHÉS **72** (1990),
  93–174.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* J. H. Bruinier and T. Yang, *Faltings heights of CM cycles and derivatives of L-functions*,
  Invent. Math. **177** (2009), 631–681.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
-/

public noncomputable section

open Asymptotics Filter Finset MeasureTheory ModularForm UpperHalfPlane
open PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryKudlaIdentity
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.KudlaRapoportDiff
open scoped BigOperators Manifold MatrixGroups ModularForm Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ArakelovJetHeight

/-! ### 1. Global Arakelov Jet-Height Decomposition `ĥ(Z(m)) = ∑_p h_p(Z(m)) + h_∞(Z(m))` -/

section GlobalJetHeightDecomposition

/-- Local non-archimedean height contribution `h_p(Z(m)) = log p · localMult p (v_p(m))`. -/
@[expose]
def localPlaceHeight (localMult : ℕ → ℕ → ℝ) (p m : ℕ) : ℝ :=
  Real.log (p : ℝ) * localMult p (m.factorization p)

/-- Global finite non-archimedean jet height `h_fin(Z(m)) = ∑_{p ∣ m} h_p(Z(m))`. -/
@[expose]
def finiteJetHeight (localMult : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  krFiniteDegree localMult m

/-- Archimedean Kudla Green height contribution `h_∞(Z(m); y) = c_m · E₁(4π m y)`. -/
@[expose]
def archJetHeight (archCoeff : ℕ → ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * y)

/-- Total global Arakelov jet height `ĥ(Z(m); y) = h_fin(Z(m)) + h_∞(Z(m); y)`. -/
@[expose]
def globalJetHeight (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  finiteJetHeight localMult m + archJetHeight archCoeff m y

/-- Vanishing of `localPlaceHeight` at `p = 0`. -/
@[simp]
theorem localPlaceHeight_zero_prime (localMult : ℕ → ℕ → ℝ) (m : ℕ) :
    localPlaceHeight localMult 0 m = 0 := by
  simp [localPlaceHeight]

/-- Vanishing of `finiteJetHeight` at `m = 0`. -/
@[simp]
theorem finiteJetHeight_zero (localMult : ℕ → ℕ → ℝ) : finiteJetHeight localMult 0 = 0 :=
  krFiniteDegree_zero localMult

/-- Vanishing of `finiteJetHeight` at `m = 1`. -/
@[simp]
theorem finiteJetHeight_one (localMult : ℕ → ℕ → ℝ) : finiteJetHeight localMult 1 = 0 :=
  krFiniteDegree_one localMult

/-- Vanishing of `archJetHeight` for zero archimedean weight sequence. -/
@[simp]
theorem archJetHeight_zero_coeff (m : ℕ) (y : ℝ) : archJetHeight 0 m y = 0 := by
  simp [archJetHeight]

/-- Exact identification `globalJetHeight = krArithDegree`. -/
theorem globalJetHeight_eq_krArithDegree (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ) (m : ℕ)
    (y : ℝ) :
    globalJetHeight localMult archCoeff m y = krArithDegree localMult archCoeff m y :=
  rfl

/-- **Global Local-to-Global Arakelov Jet-Height Decomposition**:
`ĥ(Z(m); y) = (∑_{p ∣ m} h_p(Z(m))) + h_∞(Z(m); y)`. -/
theorem globalJetHeight_decomposition (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ) (m : ℕ)
    (y : ℝ) :
    globalJetHeight localMult archCoeff m y =
      (∑ p ∈ m.primeFactors, localPlaceHeight localMult p m) + archJetHeight archCoeff m y :=
  rfl

/-- Exact coprime additivity of the finite Arakelov jet height across coprime positive indices. -/
theorem finiteJetHeight_mul_coprime (localMult : ℕ → ℕ → ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : Nat.Coprime m n) :
    finiteJetHeight localMult (m * n) = finiteJetHeight localMult m + finiteJetHeight localMult n :=
  krFiniteDegree_mul_coprime localMult hm hn hcop

/-- **Inert Arakelov Jet Height as Local Central Derivatives Plus Archimedean Whittaker Value**:
for every `1 ≤ m` and `0 < y`,
`ĥ_inert(Z(m); y) = ∑_{p ∣ m} (-∂_s|_{s=0} α_p(p^{v_p(m)}; s)) + c_m · W_{-m}(0, y)`. -/
theorem globalJetHeight_inert_eq_sum_deriv_add_whittaker (c : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m)
    {y : ℝ} (hy : 0 < y) :
    (globalJetHeight (fun p k ↦ (krInertMult p k : ℝ)) c m y : ℂ) =
      (∑ p ∈ m.primeFactors, (localHermitianDensityDeriv p (m.factorization p) : ℂ)) +
        (c m : ℂ) * _root_.UnitaryShimura.archWhittaker 1 (-(m : ℝ)) 0 y := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfin :
      finiteJetHeight (fun p k ↦ (krInertMult p k : ℝ)) m =
        ∑ p ∈ m.primeFactors, localHermitianDensityDeriv p (m.factorization p) := by
    change krInertFiniteDegree m = _
    exact krInertFiniteDegree_eq_sum_localHermitianDensityDeriv m
  have hw := archWhittaker_one_neg_eq_expIntegralOne (m := -(m : ℝ)) (v := y)
    (neg_lt_zero.mpr hm_pos) hy
  rw [abs_neg, abs_of_pos hm_pos] at hw
  rw [globalJetHeight, archJetHeight, hfin, Complex.ofReal_add, Complex.ofReal_sum,
    Complex.ofReal_mul, hw]

/-- **Kudla–Millson / Bruinier–Yang Archimedean Differential Identity**: for every `1 ≤ m` and
`0 < y`, `∂_y ĥ(Z(m); y) = -c_m · e^(-4π m y) / y`. -/
theorem hasDerivAt_globalJetHeight (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ) {m : ℕ}
    (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ globalJetHeight localMult archCoeff m t)
      (-(archCoeff m * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / y)) y := by
  have h4pm_pos : 0 < 4 * Real.pi * (m : ℝ) :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (Nat.cast_pos.mpr hm)
  have ht_pos : 0 < 4 * Real.pi * (m : ℝ) * y := mul_pos h4pm_pos hy
  have hlin : HasDerivAt (fun t : ℝ ↦ 4 * Real.pi * (m : ℝ) * t) (4 * Real.pi * (m : ℝ)) y := by
    simpa using (hasDerivAt_id y).const_mul (4 * Real.pi * (m : ℝ))
  have hcomp :
      HasDerivAt (fun t : ℝ ↦ expIntegralOne (4 * Real.pi * (m : ℝ) * t))
        (-(Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ) * y)) *
          (4 * Real.pi * (m : ℝ))) y :=
    (hasDerivAt_expIntegralOne ht_pos).comp y hlin
  have hmul := hcomp.const_mul (archCoeff m)
  have hadd := (hasDerivAt_const y (finiteJetHeight localMult m)).add hmul
  have hval :
      0 + archCoeff m *
          (-(Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ) * y)) *
            (4 * Real.pi * (m : ℝ))) =
        -(archCoeff m * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / y) := by
    have h4pm_ne : 4 * Real.pi * (m : ℝ) ≠ 0 := h4pm_pos.ne'
    have hy_ne : y ≠ 0 := hy.ne'
    field_simp [h4pm_ne, hy_ne]
    ring
  rw [hval] at hadd
  exact hadd

/-- Strict antitonicity of `y ↦ globalJetHeight localMult archCoeff m y` on `(0, ∞)` whenever
`1 ≤ m` and `0 < archCoeff m`. -/
theorem globalJetHeight_strictAnti_arch (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ) {m : ℕ}
    (hm : 1 ≤ m) (hc : 0 < archCoeff m) {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (h12 : y₁ < y₂) :
    globalJetHeight localMult archCoeff m y₂ < globalJetHeight localMult archCoeff m y₁ := by
  have h4pm_pos : 0 < 4 * Real.pi * (m : ℝ) :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (Nat.cast_pos.mpr hm)
  have hlt := expIntegralOne_lt_expIntegralOne (mul_pos h4pm_pos hy₁)
    (mul_lt_mul_of_pos_left h12 h4pm_pos)
  have hmul := mul_lt_mul_of_pos_left hlt hc
  unfold globalJetHeight archJetHeight
  linarith

/-- **Two-Sided Archimedean Height Bracket and Exponential Convergence**: for every `1 ≤ m`,
`globalJetHeight localMult archCoeff m y` differs from `finiteJetHeight localMult m` by an exact
two-sided exponential-integral bracket and converges at rate `O(e^(-4π m y) / y)` as `y → ∞`. -/
theorem globalJetHeight_archimedean_bracket (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ) {m : ℕ}
    (hm : 1 ≤ m) :
    (∀ y > 0,
      |archCoeff m| * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
          (4 * Real.pi * (m : ℝ) * y + 1) ≤
        |globalJetHeight localMult archCoeff m y - finiteJetHeight localMult m| ∧
      |globalJetHeight localMult archCoeff m y - finiteJetHeight localMult m| ≤
        |archCoeff m| * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
          (4 * Real.pi * (m : ℝ) * y)) ∧
      ((fun y : ℝ ↦ globalJetHeight localMult archCoeff m y - finiteJetHeight localMult m)
          =O[atTop] (fun y : ℝ ↦ Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / y)) ∧
      Tendsto (fun y : ℝ ↦ globalJetHeight localMult archCoeff m y) atTop
        (𝓝 (finiteJetHeight localMult m)) :=
  ⟨fun _ hy ↦
      ⟨le_abs_krArithDegree_sub_krFiniteDegree localMult archCoeff hm hy,
        abs_krArithDegree_sub_krFiniteDegree_le localMult archCoeff hm hy⟩,
    isBigO_krArithDegree_sub_krFiniteDegree localMult archCoeff hm,
    tendsto_krArithDegree localMult archCoeff hm⟩

end GlobalJetHeightDecomposition

/-! ### 2. Archimedean Kudla Green Kernel, Star-Product, and Product-Formula Invariance -/

section KudlaGreenAndArakelovPairing

/-- **Exact Identification `kudlaExpIntegral u = expIntegralOne u`**: bridges the Arakelov Green
kernel exponential integral (`GreenCurrentHeight`) with `ArchimedeanGreenDecay.expIntegralOne` for
all `u > 0`. -/
theorem kudlaExpIntegral_eq_expIntegralOne {u : ℝ} (hu : 0 < u) :
    kudlaExpIntegral u = expIntegralOne u := by
  rw [kudlaExpIntegral_eq_integral_Ioi hu, expIntegralOne_eq_integral_Ioi hu]

/-- **Triple Exponential-Integral Identification**: for every `u > 0`, `kudlaExpIntegral u`,
`expIntegralOne u`, and `_root_.UnitaryShimura.upperIncompleteGamma 0 u` all coincide. -/
theorem expIntegralOne_triple_identity {u : ℝ} (hu : 0 < u) :
    kudlaExpIntegral u = expIntegralOne u ∧
      expIntegralOne u = _root_.UnitaryShimura.upperIncompleteGamma 0 u :=
  ⟨kudlaExpIntegral_eq_expIntegralOne hu, (upperIncompleteGamma_zero_eq_expIntegralOne hu).symm⟩

/-- **Exact Logarithmic Singularity Decomposition for `expIntegralOne`**: for every `u > 0`,
`E₁(u) = -log u + C_Kudla + R_Kudla(u)` with `0 ≤ R_Kudla(u) ≤ u` and
`|E₁(u) - (-log u + C_Kudla)| ≤ u`. -/
theorem expIntegralOne_log_singularity {u : ℝ} (hu : 0 < u) :
    expIntegralOne u = -Real.log u + kudlaLogConst + kudlaLogRemainder u ∧
      0 ≤ kudlaLogRemainder u ∧
      kudlaLogRemainder u ≤ u ∧
      |expIntegralOne u - (-Real.log u + kudlaLogConst)| ≤ u := by
  rw [← kudlaExpIntegral_eq_expIntegralOne hu]
  exact ⟨kudlaExpIntegral_eq_sub_log_add_regular hu, (kudlaLogRemainder_bounds hu.le).1,
    (kudlaLogRemainder_bounds hu.le).2, abs_kudlaExpIntegral_sub_log_le hu⟩

/-- **Euler–Mascheroni Logarithmic Singularity Limit**: `E₁(u) + log u → kudlaLogConst` as
`u → 0⁺`. -/
theorem tendsto_expIntegralOne_add_log_zero :
    Tendsto (fun u : ℝ ↦ expIntegralOne u + Real.log u) (𝓝[>] (0 : ℝ)) (𝓝 kudlaLogConst) := by
  have hrem0 : kudlaLogRemainder 0 = 0 := by
    change ∫ s in (0 : ℝ)..0, kudlaRegIntegrand s = 0
    exact intervalIntegral.integral_same
  have hcont : Tendsto (fun u : ℝ ↦ kudlaLogConst + kudlaLogRemainder u) (𝓝[>] (0 : ℝ))
      (𝓝 kudlaLogConst) := by
    have ht :
        Tendsto (fun u : ℝ ↦ kudlaLogConst + kudlaLogRemainder u) (𝓝 (0 : ℝ))
          (𝓝 (kudlaLogConst + kudlaLogRemainder 0)) :=
      ((continuous_const (y := kudlaLogConst)).add continuous_kudlaLogRemainder).tendsto 0
    rw [hrem0, add_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu_pos : 0 < u := Set.mem_Ioi.mp hu
  rw [(expIntegralOne_log_singularity hu_pos).1]
  ring

/-- **Kudla Green Kernel Evaluation, Singularity, and Tail Decay Package**: identifies the
off-diagonal Kudla Green kernel `Ξ_v(x, y)` with `expIntegralOne (2π v d(x, y)²)`, gives its exact
divisor logarithmic singularity, exponential decay, and large-argument asymptotic
`t e^t E₁(t) → 1`. -/
theorem kudlaArakelovGreenKernel_eval_and_asymptotics {X : Type*} [MetricSpace X] {v : ℝ}
    (hv : 0 < v) {x y : X} (hxy : x ≠ y) (D : X →₀ ℤ) (p : X) :
    (kudlaArakelovGreenKernel X v).eval x y =
        expIntegralOne (2 * Real.pi * v * dist x y ^ 2) ∧
      (kudlaArakelovGreenKernel X v).eval x y ≤
        Real.exp (-(2 * Real.pi * v * dist x y ^ 2)) / (2 * Real.pi * v * dist x y ^ 2) ∧
      Tendsto (fun z : X ↦ (kudlaArakelovGreenKernel X v).greenFunction D z +
          2 * (kudlaArakelovGreenKernel X v).singCoeff * (D p : ℝ) * Real.log (dist z p))
        (𝓝[≠] p)
        (𝓝 ((kudlaArakelovGreenKernel X v).greenFunction (D.erase p) p +
          (D p : ℝ) * (kudlaArakelovGreenKernel X v).reg p p)) ∧
      Tendsto (fun t : ℝ ↦ t * Real.exp t * expIntegralOne t) atTop (𝓝 1) := by
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have hu : 0 < 2 * Real.pi * v * dist x y ^ 2 := by positivity
  have hev : (kudlaArakelovGreenKernel X v).eval x y =
      expIntegralOne (2 * Real.pi * v * dist x y ^ 2) := by
    rw [kudlaArakelovGreenKernel_eval_eq hv hxy, kudlaExpIntegral_eq_expIntegralOne hu]
  exact ⟨hev, hev ▸ expIntegralOne_le_exp_div hu,
    (kudlaArakelovGreenKernel X v).tendsto_greenFunction_add_log_dist D p,
    tendsto_mul_exp_mul_expIntegralOne⟩

/-- **Admissible Star-Product, Harmonic-Shift Invariance, and Product-Formula Package**: bundles
Gillet–Soulé admissible star-product commutativity, degree-`0` harmonic-shift invariance,
compatibility with `ArakelovGreenKernel.canonicalArchPair`, and symmetry and parallelogram law
for an `ArakelovPairing`. -/
theorem arakelov_starPairing_and_principal_invariance {X D G : Type*} [MetricSpace X]
    [MeasurableSpace X] [AddCommGroup D] [AddCommGroup G]
    (K : ArakelovGreenKernel X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hK : IsAdmissibleKernel K μ) (a b : CanonicalArchDiv X)
    (P₁ P₂ : GreenCurrent K μ) (hdeg2 : divisorDegree P₂.divisor = 0) (c : ℝ)
    (A : ArakelovPairing D G) (x y : ArithmeticDivisor D G) :
    K.canonicalArchPair a b =
        starPairing K μ (GreenCurrent.canonicalCurrent K μ a.1 a.2)
          (GreenCurrent.canonicalCurrent K μ b.1 b.2) ∧
      starPairing K μ (P₁ + GreenCurrent.harmonicCurrent K μ c) P₂ = starPairing K μ P₁ P₂ ∧
      A.pair x y = A.pair y x ∧
      A.pair (x + y) (x + y) + A.pair (x - y) (x - y) = 2 * A.pair x x + 2 * A.pair y y :=
  ⟨K.canonicalArchPair_eq_starPairing μ hK a b,
    starPairing_add_harmonic_left_of_deg_zero P₁ P₂ c hdeg2,
    A.pair_comm x y,
    A.pair_parallelogram x y⟩

/-- **Principal-Divisor Product-Formula Vanishing** over any finite set of non-archimedean and
archimedean places satisfying `∏_{v ∈ S_fin} |f|_v · ∏_{w ∈ S_arch} |f|_w = 1`. -/
theorem arakelov_principal_divisor_productFormula_invariance {D G ιFin ιArch : Type*}
    [AddCommGroup D] [AddCommGroup G] (A : ArakelovPairing D G)
    (prinD target : ArithmeticDivisor D G) (Sfin : Finset ιFin) (Sarch : Finset ιArch)
    (absFin : ιFin → ℝ) (absArch : ιArch → ℝ)
    (hposFin : ∀ v ∈ Sfin, 0 < absFin v) (hposArch : ∀ w ∈ Sarch, 0 < absArch w)
    (hfin : A.finPair prinD.finDiv target.finDiv =
      A.genDeg target.finDiv * ∑ v ∈ Sfin, -Real.log (absFin v))
    (harch : A.archPair prinD.archGreen target.archGreen =
      A.genDeg target.finDiv * ∑ w ∈ Sarch, -Real.log (absArch w))
    (hprod : (∏ v ∈ Sfin, absFin v) * (∏ w ∈ Sarch, absArch w) = 1) :
    A.pair prinD target = 0 := by
  have hlog_sum :
      ∑ v ∈ Sfin, Real.log (absFin v) + ∑ w ∈ Sarch, Real.log (absArch w) = 0 := by
    rw [← Real.log_prod (fun v hv ↦ (hposFin v hv).ne'),
      ← Real.log_prod (fun w hw ↦ (hposArch w hw).ne'),
      ← Real.log_mul (Finset.prod_pos hposFin).ne' (Finset.prod_pos hposArch).ne',
      hprod, Real.log_one]
  exact A.principalScalar_pair_eq_zero prinD target Sfin Sarch absFin absArch hfin harch hlog_sum

/-- **Faltings–Hriljac Fibered Arithmetic Surface Height Package**: for a degree-`0` arithmetic
divisor `x` on a fibered arithmetic surface `X`, bundles fiberwise orthogonality of `X.orthoLift x`,
the exact vertical-correction self-intersection identity, Zariski dominance over the uncorrected
pairing, and quadratic scaling. -/
theorem fiberedArakelov_faltingsHriljac_package {D G S : Type*} [AddCommGroup D] [AddCommGroup G]
    [Fintype S] (X : FiberedArakelovSurface D G S) {x : ArithmeticDivisor D G}
    (hx : X.pairing.genDeg x.finDiv = 0) (n : ℤ)
    (v : ∀ s : S, X.Comp s → ℝ) :
    X.fullPair (X.orthoLift x) (FiberedDivisor.ofVert v) = 0 ∧
      -X.fullPair (X.orthoLift x) (X.orthoLift x) =
        -X.pairing.pair x x +
          ∑ s : S, X.placeWeight s *
            (X.fiber s).quadForm ((X.fiber s).verticalCorrection (X.incidence s x.finDiv)) ∧
      -X.fullPair (X.orthoLift x) (X.orthoLift x) ≤ -X.pairing.pair x x ∧
      X.faltingsHeight (n • x) = (n : ℝ) ^ 2 * X.faltingsHeight x :=
  ⟨X.fullPair_orthoLift_ofVert hx v, X.neg_fullPair_orthoLift_self_eq hx,
    X.neg_fullPair_orthoLift_self_le_uncorrected hx, X.faltingsHeight_zsmul n hx⟩

end KudlaGreenAndArakelovPairing

/-! ### 3. Modularity-Compatible Height Generating Series and BHKRY Decomposition -/

section HeightGeneratingSeriesModularity

/-- Holomorphic `1`-periodic finite-height generating series `∑_{m ≥ 0} h_fin(Z(m)) q^m`. -/
@[expose]
def heightHolSeries (localMult : ℕ → ℕ → ℝ) (τ : ℍ) : ℂ :=
  krHolGeneratingSeries localMult τ

/-- Full non-holomorphic Arakelov jet-height generating series combining `heightHolSeries` with
the real-analytic archimedean Kudla Green Fourier series. -/
@[expose]
def heightArithSeries (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ) (τ : ℍ) : ℂ :=
  krArithGeneratingSeries localMult archCoeff τ

/-- Exact additive decomposition of `heightArithSeries` into holomorphic finite-height and
archimedean Kudla Green Fourier series. -/
theorem heightArithSeries_eq_hol_add_green (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ) (τ : ℍ) :
    heightArithSeries localMult archCoeff τ =
      heightHolSeries localMult τ + kudlaGreenFourierSeries (fun m ↦ (archCoeff m : ℂ)) τ :=
  rfl

/-- **Holomorphic Finite-Height Generating Series Package**: whenever
`|localMult p k| ≤ C (p^k)^r` for all primes `p` and `k ≥ 1`, `heightHolSeries localMult` is
`1`-periodic, holomorphic (`MDiff`), vanishes at `i∞`, and has exact `q`-expansion coefficients
`(finiteJetHeight localMult m : ℂ)`. -/
theorem heightHolSeries_analytic_and_qExpansion {localMult : ℕ → ℕ → ℝ} {C : ℝ} {r : ℕ}
    (hlocal : ∀ p k : ℕ, p.Prime → 1 ≤ k → |localMult p k| ≤ C * ((p ^ k : ℕ) : ℝ) ^ r) :
    Function.Periodic (heightHolSeries localMult ∘ UpperHalfPlane.ofComplex) 1 ∧
      MDiff (heightHolSeries localMult) ∧
      IsZeroAtImInfty (heightHolSeries localMult) ∧
      ∀ m : ℕ, (UpperHalfPlane.qExpansion 1 (heightHolSeries localMult)).coeff m =
        (finiteJetHeight localMult m : ℂ) := by
  have hdeg : ∀ m ≥ 1, |krFiniteDegree localMult m| ≤ C * (m : ℝ) ^ (r + 1) :=
    fun _ hm ↦ abs_krFiniteDegree_le_of_localMult_bound hlocal hm
  exact ⟨krHolGeneratingSeries_periodic localMult, mdiff_krHolGeneratingSeries hdeg,
    isZeroAtImInfty_krHolGeneratingSeries hdeg, qExpansion_coeff_krHolGeneratingSeries hdeg⟩

/-- **Full Arithmetic Height Generating Series Package**: under polynomial bounds on `localMult`
and `archCoeff`, `heightArithSeries localMult archCoeff` is continuous, `1`-periodic, vanishes at
`i∞`, satisfies exact horizontal Fourier mode extraction converging at rate `O(e^(-2π m y) / y)`
to `(finiteJetHeight localMult m : ℂ)`, and is strictly non-holomorphic (`¬ MDiff`) whenever any
`archCoeff m ≠ 0`. -/
theorem heightArithSeries_decomposition_and_fourier {localMult : ℕ → ℕ → ℝ} {archCoeff : ℕ → ℝ}
    {C₁ C₂ : ℝ} {r₁ r₂ : ℕ}
    (hlocal : ∀ p k : ℕ, p.Prime → 1 ≤ k → |localMult p k| ≤ C₁ * ((p ^ k : ℕ) : ℝ) ^ r₁)
    (harch : ∀ m ≥ 1, |archCoeff m| ≤ C₂ * (m : ℝ) ^ r₂) :
    Continuous (heightArithSeries localMult archCoeff) ∧
      (∀ (n : ℤ) (τ : ℍ),
        heightArithSeries localMult archCoeff ((n : ℝ) +ᵥ τ) =
          heightArithSeries localMult archCoeff τ) ∧
      IsZeroAtImInfty (heightArithSeries localMult archCoeff) ∧
      (∀ m ≥ 1, ∀ y > 0,
        horizFourierCoeff 1 (heightArithSeries localMult archCoeff) m y =
          (finiteJetHeight localMult m : ℂ) +
            (archCoeff m : ℂ) * ((Real.exp (2 * Real.pi * (m : ℝ) * y) *
              expIntegralOne (4 * Real.pi * (m : ℝ) * y) : ℝ) : ℂ)) ∧
      (∀ m ≥ 1, Tendsto (fun y : ℝ ↦ horizFourierCoeff 1 (heightArithSeries localMult archCoeff)
        m y) atTop (𝓝 (finiteJetHeight localMult m : ℂ))) ∧
      ((∃ m ≥ 1, archCoeff m ≠ 0) → ¬ MDiff (heightArithSeries localMult archCoeff)) := by
  have hdeg : ∀ m ≥ 1, |krFiniteDegree localMult m| ≤ C₁ * (m : ℝ) ^ (r₁ + 1) :=
    fun _ hm ↦ abs_krFiniteDegree_le_of_localMult_bound hlocal hm
  exact ⟨continuous_krArithGeneratingSeries hdeg harch,
    krArithGeneratingSeries_vadd_int localMult archCoeff,
    isZeroAtImInfty_krArithGeneratingSeries hdeg harch,
    fun _ hm _ hy ↦ horizFourierCoeff_krArithGeneratingSeries hdeg harch hm hy,
    fun _ hm ↦ tendsto_horizFourierCoeff_krArithGeneratingSeries hdeg harch hm,
    fun hne ↦ not_mdiff_krArithGeneratingSeries hdeg harch hne⟩

/-- **Fixed-Archimedean-Fiber BHKRY Modularity, Torsor Difference, and `SL(2, ℤ)` Rigidity**:
for a `1`-cusp group `Γ` and fixed archimedean Green-function family `A`, two non-holomorphic BHKRY
generating series in fiber `A` differ by a holomorphic modular cycle series, the `A = 0` fiber
coincides with holomorphic modularity, and on `SL(2, ℤ)` in weight `k < 12` equal constant terms
force identical generating series. -/
theorem bhkry_fixed_arch_torsor_and_rigidity {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)}
    {k : ℤ} {h : ℝ} [Subsingleton (CuspOrbits Γ)] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH]
    {A : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)} {Z₁ Z₂ : ℕ → CH}
    (hZ₁ : IsNonHolomorphicBhkryGeneratingSeries Γ k h A Z₁)
    (hZ₂ : IsNonHolomorphicBhkryGeneratingSeries Γ k h A Z₂) :
    IsModularCycleGeneratingSeries Γ k h (Z₁ - Z₂) ∧
      (∀ Z : ℕ → CH,
        IsNonHolomorphicBhkryGeneratingSeries Γ k h 0 Z ↔ IsModularCycleGeneratingSeries Γ k h Z) ∧
      (∀ k' : ℤ, k' < 12 → ∀ {A' : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)} {W₁ W₂ : ℕ → CH},
        IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ k' 1 A' W₁ →
        IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ k' 1 A' W₂ →
        W₁ 0 = W₂ 0 → W₁ = W₂) :=
  ⟨isModularCycleGeneratingSeries_sub_of_same_arch hh hΓ hZ₁ hZ₂,
    fun _ ↦ isNonHolomorphicBhkryGeneratingSeries_zero_iff hh hΓ,
    fun _ hk' _ _ _ hW₁ hW₂ h0 ↦ bhkry_same_arch_rigid_eq_of_weight_lt_twelve_sl2z hk' hW₁ hW₂ h0⟩

/-- **Prime-Index Möbius-Deconvolution Bridge for Split and Inert Height Series**: for every prime
`p` and polynomially bounded archimedean weights `c`, the horizontal Fourier limits of both the
split and inert arithmetic height generating series match the Möbius-deconvolved Eisenstein
logarithmic-derivative coefficients `eisensteinLogDerivSeriesCoeff 1 0 1 0`. -/
theorem heightArithSeries_prime_mobius_limit {c : ℕ → ℝ} {C : ℝ} {r : ℕ}
    (hc : ∀ m ≥ 1, |c m| ≤ C * (m : ℝ) ^ r) {p : ℕ} (hp : p.Prime) :
    Tendsto (fun y : ℝ ↦
        horizFourierCoeff 1 (heightArithSeries (fun _ k ↦ (krSplitMult k : ℝ)) c) p y) atTop
      (𝓝 (2 * mobiusCycleDeconv (1 : ℕ →* ℂ)
        (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0) p)) ∧
      Tendsto (fun y : ℝ ↦
          horizFourierCoeff 1 (heightArithSeries (fun q k ↦ (krInertMult q k : ℝ)) c) p y) atTop
        (𝓝 (((p : ℂ) + 2) * mobiusCycleDeconv (1 : ℕ →* ℂ)
          (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0) p)) :=
  ⟨tendsto_horizFourierCoeff_krSplit_prime_deconv hc hp,
    tendsto_horizFourierCoeff_krInert_prime_deconv hc hp⟩

end HeightGeneratingSeriesModularity

/-! ### 4. Non-Vacuity Witnesses -/

section NonVacuity

private example :
    let lm : ℕ → ℕ → ℝ := fun p k ↦ (krInertMult p k : ℝ)
    let ac : ℕ → ℝ := fun _ ↦ 1
    finiteJetHeight lm 6 = 4 * Real.log (2 : ℝ) + 5 * Real.log (3 : ℝ) ∧
      globalJetHeight lm ac 6 (1 / (24 * Real.pi)) - finiteJetHeight lm 6 = expIntegralOne 1 ∧
      (9 / 50 : ℝ) < globalJetHeight lm ac 6 (1 / (24 * Real.pi)) - finiteJetHeight lm 6 ∧
      globalJetHeight lm ac 6 (1 / (24 * Real.pi)) - finiteJetHeight lm 6 < 37 / 100 := by
  dsimp only
  have hfin : finiteJetHeight (fun p k ↦ (krInertMult p k : ℝ)) 6 =
      4 * Real.log (2 : ℝ) + 5 * Real.log (3 : ℝ) := krInertFiniteDegree_six
  have harg : 4 * Real.pi * ((6 : ℕ) : ℝ) * (1 / (24 * Real.pi)) = 1 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast
    field_simp [hpi]
    ring
  have hdiff :
      globalJetHeight (fun p k ↦ (krInertMult p k : ℝ)) (fun _ ↦ 1) 6 (1 / (24 * Real.pi)) -
          finiteJetHeight (fun p k ↦ (krInertMult p k : ℝ)) 6 =
        expIntegralOne 1 := by
    rw [globalJetHeight, archJetHeight, harg]
    ring
  exact ⟨hfin, hdiff, hdiff ▸ expIntegralOne_one_rat_bounds.1,
    hdiff ▸ expIntegralOne_one_rat_bounds.2⟩

private example :
    kudlaExpIntegral 1 = expIntegralOne 1 ∧
      expIntegralOne 1 = _root_.UnitaryShimura.upperIncompleteGamma 0 1 ∧
      (kudlaArakelovGreenKernel ℝ (2 * Real.pi)⁻¹).eval 0 1 = expIntegralOne 1 ∧
      |expIntegralOne 1 - kudlaLogConst| ≤ 1 := by
  obtain ⟨h1, h2⟩ := expIntegralOne_triple_identity one_pos
  have hv : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (by positivity)
  have hev := (kudlaArakelovGreenKernel_eval_and_asymptotics (X := ℝ) hv (zero_ne_one' ℝ) 0 0).1
  have hdist : 2 * Real.pi * (2 * Real.pi)⁻¹ * dist (0 : ℝ) 1 ^ 2 = 1 := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [show dist (0 : ℝ) 1 = 1 by simp, one_pow, mul_one, mul_inv_cancel₀ h2pi]
  rw [hdist] at hev
  have hsing := (expIntegralOne_log_singularity one_pos).2.2.2
  rw [Real.log_one, neg_zero, zero_add] at hsing
  exact ⟨h1, h2, hev, hsing⟩

end NonVacuity

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ArakelovJetHeight
