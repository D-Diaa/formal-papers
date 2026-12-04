/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight.FaltingsArakelovPair
public import PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight.KudlaRapoportDegree
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BruinierYangPairing
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.CMHeightFormula
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.SpecialCycleDegree

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic Special-Cycle Degrees Against the Tautological Line Bundle and Eisenstein Volumes

This module formalizes arithmetic degree pairings of special cycles against the metrized
tautological / Hodge line bundle `ω̂` on unitary Shimura varieties, relating arithmetic volumes
and normalized special-cycle heights to special values and central derivatives of coherent and
incoherent Siegel–Eisenstein series, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Arithmetic degree pairings against the tautological Hermitian line bundle `ω̂`
   (`arithBundleDegree`, `arithBundleFinDegree`, `arithBundleArchDegree`, `arithHodgeVolume`,
   `arithNormalizedHeight`)**: Defines the Arakelov pairing `d̂eg(Ẑ) = ⟨Ẑ, ω̂^d⟩_Ar` and its
   finite/archimedean splitting, proves additivity, principal-divisor invariance under the global
   product formula, Hodge-bundle normalization `Ẑ(0) = -ω̂`, scaling invariance of the normalized
   Faltings height `h_ω̂(Ẑ) = d̂eg(Ẑ) / deg_ℂ(Z)`, and exact weighted averaging over cycle sums.
2. **Arithmetic Siegel–Weil Leibniz formula and coherent/incoherent local density derivatives
   (`eisensteinCoeffAt`, `inertAlternatingDensity`)**: Proves the global-plus-local height
   splitting `h_ω̂(Ẑ(m)) = h_ω̂(ℳ) + a'_m(0) / a_m(0)` from the Leibniz rule on
   `E_m(s) = Φ(s) · a_m(s)`, proves the general finite-product derivative formula with its
   coherent logarithmic-derivative expansion, incoherent single-place collapse, and incoherent
   two-place vanishing criterion, evaluates the coherent product of `localSiegelDensityFn` against
   `krInertMult`, and evaluates the incoherent alternating density `∑_{j=0}^k (-1)^j p^{-j s}`
   (giving `1` for even `k`, `0` for odd `k`, exact derivative `((r + 1) : ℝ) * log p` at
   `k = 2 r + 1`, and vanishing whenever two distinct inert primes have odd valuation).
3. **Colmez arithmetic volume bridge, square-divisor transfer, and generating series
   (`arithCycleDegreeSeries`)**: Connects `arithHodgeVolume` to `cmAvgFaltingsHeight` and
   `ramificationLogTerm`, matches `arithCycleDegreeSeries` to `kmCycleGeneratingSeries` and
   `siegelEisensteinCoeff`, transfers degree identities across `sqDivConv`, and bridges to
   `BruinierYangPairing.principalPartPairing`.

## Main definitions

* `arithBundleDegree`, `arithBundleFinDegree`, `arithBundleArchDegree`: Arakelov, finite, and
  archimedean degree pairings against a tautological bundle power `ω̂^d`.
* `arithHodgeVolume`: arithmetic self-intersection volume `⟨ω̂, ω̂^d⟩_Ar`.
* `arithNormalizedHeight`: normalized Faltings height `d̂eg(Ẑ) / deg_ℂ(Z)`.
* `eisensteinCoeffAt`: analytic `s`-dependent Eisenstein Fourier coefficient `Φ(s) · a_m(s)`.
* `inertAlternatingDensity`: local incoherent inert-prime representation density
  `∑_{j=0}^k (-1)^j p^{-j s}`.
* `arithCycleDegreeSeries`: arithmetic special-cycle degree generating series against `ω̂^d`.

## Main results

* `arithBundleDegree_add_principal`, `arithNormalizedHeight_zsmul`,
  `arithNormalizedHeight_add_weighted`.
* `arithNormalizedHeight_eq_volume_add_logDeriv`, `hasDerivAt_finset_prod`,
  `deriv_finset_prod_div_eq_sum`, `deriv_finset_prod_single_zero`,
  `deriv_finset_prod_two_zeros`.
* `deriv_prod_localSiegelDensityFn_div_eq`, `inertAlternatingDensity_eval_zero_even`,
  `inertAlternatingDensity_eval_zero_odd`, `deriv_inertAlternatingDensity_odd_zero`,
  `deriv_prod_inertAlternatingDensity_single_odd`, `deriv_prod_inertAlternatingDensity_two_odd`.
* `arithHodgeVolume_colmez_ramification`, `arithCycleDegreeSeries_eq_mul_siegelEisenstein`,
  `sqDivConv_arithBundleDegree_match`, `arithCycleDegree_bruinierYang_pairing`.

## References

* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* S. S. Kudla, M. Rapoport, and T. Yang, *Modular Forms and Special Cycles on Shimura Curves*,
  Annals of Mathematics Studies **161**, Princeton University Press (2006).
* B. Howard, *Complex multiplication cycles and Kudla–Rapoport divisors*, Ann. of Math. (2)
  **176** (2012), no. 2, 1097–1171; *Complex multiplication cycles and Kudla–Rapoport divisors II*,
  Amer. J. Math. **137** (2015), no. 3, 639–698.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.

## Tags

arithmetic degree, tautological line bundle, Hodge bundle volume, arithmetic Siegel-Weil,
Eisenstein derivative, local representation density, special cycle, unitary Shimura variety
-/

public noncomputable section

open Complex Filter Finset Topology
open PaperLib.SpecialCycleDegree
open PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BruinierYangPairing
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.CMHeightFormula
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.RegularizedThetaPair
open scoped BigOperators Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ArithmeticCycleDegree

private lemma arakelovPair_eq {D G : Type*} [AddCommGroup D] [AddCommGroup G]
    (P : ArakelovPairing D G) (x y : ArithmeticDivisor D G) :
    P.pair x y = P.finPair x.finDiv y.finDiv + P.archPair x.archGreen y.archGreen :=
  rfl

private lemma kmCycleGeneratingSeries_eq (vol : ℝ) (cycleVol : ℕ → ℝ) (u y : ℝ) :
    kmCycleGeneratingSeries vol cycleVol u y =
      -(vol : ℂ) + ∑' m : ℕ,
        (cycleVol (m + 1) : ℂ) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * ((u : ℂ) + Complex.I * (y : ℂ)) *
            ((m + 1 : ℕ) : ℂ)) :=
  rfl

/-! ### 1. Arithmetic Degree Pairings Against the Tautological Hermitian Line Bundle `ω̂` -/

section TautologicalBundleDegree

variable {D G : Type*} [AddCommGroup D] [AddCommGroup G]

/-- Full Arakelov arithmetic degree pairing `d̂eg(Ẑ) = ⟨Ẑ, ω̂^d⟩_Ar` of an arithmetic special
divisor `Z` against a power `ω_pow` of the metrized tautological/Hodge line bundle `ω̂`. -/
@[expose]
def arithBundleDegree (P : ArakelovPairing D G) (ω_pow Z : ArithmeticDivisor D G) : ℝ :=
  P.pair Z ω_pow

/-- Finite-place contribution `⟨Z_fin, ω^d⟩_fin` to `arithBundleDegree`. -/
@[expose]
def arithBundleFinDegree (P : ArakelovPairing D G) (ω_pow Z : ArithmeticDivisor D G) : ℝ :=
  P.finPair Z.finDiv ω_pow.finDiv

/-- Archimedean Green contribution `⟨g_Z, g_{ω^d}⟩_arch` to `arithBundleDegree`. -/
@[expose]
def arithBundleArchDegree (P : ArakelovPairing D G) (ω_pow Z : ArithmeticDivisor D G) : ℝ :=
  P.archPair Z.archGreen ω_pow.archGreen

/-- Defining formula for `arithBundleDegree`. -/
theorem arithBundleDegree_def (P : ArakelovPairing D G) (ω_pow Z : ArithmeticDivisor D G) :
    arithBundleDegree P ω_pow Z = P.pair Z ω_pow :=
  rfl

/-- Exact finite-plus-archimedean decomposition of `arithBundleDegree`. -/
theorem arithBundleDegree_eq_fin_add_arch (P : ArakelovPairing D G)
    (ω_pow Z : ArithmeticDivisor D G) :
    arithBundleDegree P ω_pow Z =
      arithBundleFinDegree P ω_pow Z + arithBundleArchDegree P ω_pow Z :=
  arakelovPair_eq P Z ω_pow

/-- Vanishing of `arithBundleDegree` on the zero divisor. -/
@[simp]
theorem arithBundleDegree_zero (P : ArakelovPairing D G) (ω_pow : ArithmeticDivisor D G) :
    arithBundleDegree P ω_pow 0 = 0 := by
  rw [arithBundleDegree_eq_fin_add_arch, arithBundleFinDegree, arithBundleArchDegree,
    ArithmeticDivisor.zero_finDiv, ArithmeticDivisor.zero_archGreen, map_zero, map_zero,
    AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, add_zero]

/-- Vanishing of `arithBundleFinDegree` on the zero divisor. -/
@[simp]
theorem arithBundleFinDegree_zero (P : ArakelovPairing D G) (ω_pow : ArithmeticDivisor D G) :
    arithBundleFinDegree P ω_pow 0 = 0 := by
  simp [arithBundleFinDegree]

/-- Vanishing of `arithBundleArchDegree` on the zero divisor. -/
@[simp]
theorem arithBundleArchDegree_zero (P : ArakelovPairing D G) (ω_pow : ArithmeticDivisor D G) :
    arithBundleArchDegree P ω_pow 0 = 0 := by
  simp [arithBundleArchDegree]

/-- Additivity of `arithBundleDegree` in the special divisor `Z`. -/
theorem arithBundleDegree_add (P : ArakelovPairing D G) (ω_pow Z₁ Z₂ : ArithmeticDivisor D G) :
    arithBundleDegree P ω_pow (Z₁ + Z₂) =
      arithBundleDegree P ω_pow Z₁ + arithBundleDegree P ω_pow Z₂ := by
  rw [arithBundleDegree_eq_fin_add_arch, arithBundleDegree_eq_fin_add_arch,
    arithBundleDegree_eq_fin_add_arch, arithBundleFinDegree, arithBundleFinDegree,
    arithBundleFinDegree, arithBundleArchDegree, arithBundleArchDegree, arithBundleArchDegree,
    ArithmeticDivisor.add_finDiv, ArithmeticDivisor.add_archGreen, map_add, map_add,
    AddMonoidHom.add_apply, AddMonoidHom.add_apply]
  ring

/-- Negation law for `arithBundleDegree`. -/
theorem arithBundleDegree_neg (P : ArakelovPairing D G) (ω_pow Z : ArithmeticDivisor D G) :
    arithBundleDegree P ω_pow (-Z) = -arithBundleDegree P ω_pow Z := by
  rw [arithBundleDegree_eq_fin_add_arch, arithBundleDegree_eq_fin_add_arch,
    arithBundleFinDegree, arithBundleFinDegree, arithBundleArchDegree, arithBundleArchDegree,
    ArithmeticDivisor.neg_finDiv, ArithmeticDivisor.neg_archGreen, map_neg, map_neg,
    AddMonoidHom.neg_apply, AddMonoidHom.neg_apply]
  ring

/-- Subtraction law for `arithBundleDegree`. -/
theorem arithBundleDegree_sub (P : ArakelovPairing D G) (ω_pow Z₁ Z₂ : ArithmeticDivisor D G) :
    arithBundleDegree P ω_pow (Z₁ - Z₂) =
      arithBundleDegree P ω_pow Z₁ - arithBundleDegree P ω_pow Z₂ := by
  rw [sub_eq_add_neg, arithBundleDegree_add, arithBundleDegree_neg, sub_eq_add_neg]

/-- Integer scaling law for `arithBundleDegree`. -/
theorem arithBundleDegree_zsmul (P : ArakelovPairing D G) (ω_pow Z : ArithmeticDivisor D G)
    (n : ℤ) :
    arithBundleDegree P ω_pow (n • Z) = (n : ℝ) * arithBundleDegree P ω_pow Z := by
  rw [arithBundleDegree_eq_fin_add_arch, arithBundleDegree_eq_fin_add_arch,
    arithBundleFinDegree, arithBundleFinDegree, arithBundleArchDegree, arithBundleArchDegree,
    ArithmeticDivisor.zsmul_finDiv, ArithmeticDivisor.zsmul_archGreen, map_zsmul, map_zsmul,
    AddMonoidHom.zsmul_apply, AddMonoidHom.zsmul_apply, zsmul_eq_mul, zsmul_eq_mul]
  ring

/-- **Principal-Divisor Invariance of `arithBundleDegree`**: adding a principal arithmetic divisor
`Φ_prin` satisfying the global product formula `P.pair Φ_prin ω_pow = 0` leaves
`arithBundleDegree P ω_pow Z` unchanged. -/
theorem arithBundleDegree_add_principal (P : ArakelovPairing D G)
    (ω_pow Z Φ_prin : ArithmeticDivisor D G) (hprin : P.pair Φ_prin ω_pow = 0) :
    arithBundleDegree P ω_pow (Z + Φ_prin) = arithBundleDegree P ω_pow Z := by
  rw [arithBundleDegree_add, arithBundleDegree_def P ω_pow Φ_prin, hprin, add_zero]

/-- Arithmetic self-intersection volume `vol_Ar(ω̂) = ⟨ω̂, ω̂^d⟩_Ar` of the metrized tautological /
Hodge line bundle `ω̂`. -/
@[expose]
def arithHodgeVolume (P : ArakelovPairing D G) (ω ω_pow : ArithmeticDivisor D G) : ℝ :=
  arithBundleDegree P ω_pow ω

/-- Defining formula for `arithHodgeVolume`. -/
theorem arithHodgeVolume_def (P : ArakelovPairing D G) (ω ω_pow : ArithmeticDivisor D G) :
    arithHodgeVolume P ω ω_pow = arithBundleDegree P ω_pow ω :=
  rfl

/-- Vanishing of `arithHodgeVolume` for the trivial bundle `0`. -/
@[simp]
theorem arithHodgeVolume_zero (P : ArakelovPairing D G) (ω_pow : ArithmeticDivisor D G) :
    arithHodgeVolume P 0 ω_pow = 0 :=
  arithBundleDegree_zero P ω_pow

/-- Constant-term normalization `Ẑ(0) = -ω̂`: `arithBundleDegree P ω_pow (-ω) = -vol_Ar(ω̂)`. -/
theorem arithBundleDegree_neg_hodge (P : ArakelovPairing D G) (ω ω_pow : ArithmeticDivisor D G) :
    arithBundleDegree P ω_pow (-ω) = -arithHodgeVolume P ω ω_pow :=
  arithBundleDegree_neg P ω_pow ω

/-- Normalized Faltings height `h_ω̂(Ẑ) = d̂eg(Ẑ) / deg_ℂ(Z)` of a special cycle `Ẑ` with respect
to the metrized tautological bundle `ω̂`. -/
@[expose]
def arithNormalizedHeight (P : ArakelovPairing D G) (ω_pow Z : ArithmeticDivisor D G) : ℝ :=
  arithBundleDegree P ω_pow Z / P.genDeg Z.finDiv

/-- Defining formula for `arithNormalizedHeight`. -/
theorem arithNormalizedHeight_def (P : ArakelovPairing D G) (ω_pow Z : ArithmeticDivisor D G) :
    arithNormalizedHeight P ω_pow Z = arithBundleDegree P ω_pow Z / P.genDeg Z.finDiv :=
  rfl

/-- Zero-divisor evaluation `arithNormalizedHeight P ω_pow 0 = 0`. -/
@[simp]
theorem arithNormalizedHeight_zero (P : ArakelovPairing D G) (ω_pow : ArithmeticDivisor D G) :
    arithNormalizedHeight P ω_pow 0 = 0 := by
  simp [arithNormalizedHeight]

/-- **Scaling Invariance of `arithNormalizedHeight`**: for any nonzero integer multiplicity `n`,
`h_ω̂(n • Ẑ) = h_ω̂(Ẑ)`. -/
theorem arithNormalizedHeight_zsmul (P : ArakelovPairing D G) (ω_pow Z : ArithmeticDivisor D G)
    {n : ℤ} (hn : n ≠ 0) :
    arithNormalizedHeight P ω_pow (n • Z) = arithNormalizedHeight P ω_pow Z := by
  have hnr : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  rw [arithNormalizedHeight_def, arithNormalizedHeight_def, arithBundleDegree_zsmul,
    ArithmeticDivisor.zsmul_finDiv, map_zsmul, zsmul_eq_mul, mul_div_mul_left _ _ hnr]

/-- **Weighted-Average Formula for `arithNormalizedHeight` on Cycle Sums**:
the normalized height of `Z₁ + Z₂` is the generic-degree-weighted average of `h_ω̂(Z₁)` and
`h_ω̂(Z₂)`. -/
theorem arithNormalizedHeight_add_weighted (P : ArakelovPairing D G)
    (ω_pow Z₁ Z₂ : ArithmeticDivisor D G)
    (hd₁ : P.genDeg Z₁.finDiv ≠ 0) (hd₂ : P.genDeg Z₂.finDiv ≠ 0) :
    arithNormalizedHeight P ω_pow (Z₁ + Z₂) =
      (P.genDeg Z₁.finDiv * arithNormalizedHeight P ω_pow Z₁ +
        P.genDeg Z₂.finDiv * arithNormalizedHeight P ω_pow Z₂) /
        (P.genDeg Z₁.finDiv + P.genDeg Z₂.finDiv) := by
  rw [arithNormalizedHeight_def, arithNormalizedHeight_def, arithNormalizedHeight_def,
    arithBundleDegree_add, ArithmeticDivisor.add_finDiv, map_add,
    mul_div_cancel₀ _ hd₁, mul_div_cancel₀ _ hd₂]

end TautologicalBundleDegree

/-! ### 2. Arithmetic Siegel–Weil Leibniz Formula & Coherent/Incoherent Local Densities -/

section ArithmeticSiegelWeilAndLocalDensities

/-- Analytic `s`-dependent `m`-th Fourier coefficient `E_m(s) = Φ(s) · a_m(s)` of a normalized
Siegel–Eisenstein series separating the global normalizing factor `Φ(s)` from the local density
product `a_m(s)`. -/
@[expose]
def eisensteinCoeffAt (Φ : ℝ → ℝ) (a : ℕ → ℝ → ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  Φ s * a m s

/-- Defining formula for `eisensteinCoeffAt`. -/
theorem eisensteinCoeffAt_def (Φ : ℝ → ℝ) (a : ℕ → ℝ → ℝ) (m : ℕ) (s : ℝ) :
    eisensteinCoeffAt Φ a m s = Φ s * a m s :=
  rfl

/-- Evaluation when the normalizing factor vanishes. -/
@[simp]
theorem eisensteinCoeffAt_zero_left (a : ℕ → ℝ → ℝ) (m : ℕ) (s : ℝ) :
    eisensteinCoeffAt 0 a m s = 0 := by
  simp [eisensteinCoeffAt]

/-- Evaluation at the constant-term factor `a 0 = 1`. -/
@[simp]
theorem eisensteinCoeffAt_one_right (Φ : ℝ → ℝ) (m : ℕ) (s : ℝ) :
    eisensteinCoeffAt Φ (fun _ _ ↦ 1) m s = Φ s := by
  simp [eisensteinCoeffAt]

/-- Leibniz derivative formula for `eisensteinCoeffAt Φ a m` at `s = 0`. -/
theorem hasDerivAt_eisensteinCoeffAt {Φ : ℝ → ℝ} {a : ℕ → ℝ → ℝ} {m : ℕ} {Φ' a' : ℝ}
    (hΦ : HasDerivAt Φ Φ' 0) (ha : HasDerivAt (a m) a' 0) :
    HasDerivAt (eisensteinCoeffAt Φ a m) (Φ' * a m 0 + Φ 0 * a') 0 := by
  have hmul : HasDerivAt (fun s : ℝ ↦ Φ s * a m s) (Φ' * a m 0 + Φ 0 * a') 0 := hΦ.mul ha
  exact hmul

/-- Logarithmic-derivative splitting `E'_m(0) / E_m(0) = Φ'(0) / Φ(0) + a'_m(0) / a_m(0)`. -/
theorem deriv_eisensteinCoeffAt_div_val {Φ : ℝ → ℝ} {a : ℕ → ℝ → ℝ} {m : ℕ}
    (hΦ_diff : DifferentiableAt ℝ Φ 0) (ha_diff : DifferentiableAt ℝ (a m) 0)
    (hΦ0 : Φ 0 ≠ 0) (ha0 : a m 0 ≠ 0) :
    deriv (eisensteinCoeffAt Φ a m) 0 / eisensteinCoeffAt Φ a m 0 =
      deriv Φ 0 / Φ 0 + deriv (a m) 0 / a m 0 := by
  have hd := (hasDerivAt_eisensteinCoeffAt hΦ_diff.hasDerivAt ha_diff.hasDerivAt).deriv
  rw [hd, eisensteinCoeffAt_def]
  field_simp [hΦ0, ha0]

/-- **Arithmetic Siegel–Weil Normalized Height Formula for Special Cycles**:
when the geometric degree of `Z m` satisfies `deg_ℂ(Z m) = vol_geom * a m 0`, the arithmetic
degree matches `-E'_m(0)` for `E_m(s) = Φ(s) * a m s` with `Φ(0) = -vol_geom` and
`Φ'(0) = -arithHodgeVolume P ω ω_pow`, the normalized Faltings height of `Z m` splits cleanly
into the global Shimura-variety arithmetic volume ratio plus the local logarithmic derivative:
`h_ω̂(Ẑ(m)) = vol_Ar(ω̂) / vol_geom + a'_m(0) / a_m(0)`. -/
theorem arithNormalizedHeight_eq_volume_add_logDeriv {D G : Type*} [AddCommGroup D] [AddCommGroup G]
    (P : ArakelovPairing D G) (ω ω_pow : ArithmeticDivisor D G) (Z : ℕ → ArithmeticDivisor D G)
    (Φ : ℝ → ℝ) (a : ℕ → ℝ → ℝ) (vol_geom : ℝ) {m : ℕ}
    (hvol : vol_geom ≠ 0) (ha0 : a m 0 ≠ 0)
    (hΦ_diff : DifferentiableAt ℝ Φ 0) (ha_diff : DifferentiableAt ℝ (a m) 0)
    (hΦ0 : Φ 0 = -vol_geom) (hΦ' : deriv Φ 0 = -arithHodgeVolume P ω ω_pow)
    (hgeom : P.genDeg (Z m).finDiv = vol_geom * a m 0)
    (harith : arithBundleDegree P ω_pow (Z m) = -deriv (eisensteinCoeffAt Φ a m) 0) :
    arithNormalizedHeight P ω_pow (Z m) =
      arithHodgeVolume P ω ω_pow / vol_geom + deriv (a m) 0 / a m 0 := by
  have hΦ_ne : Φ 0 ≠ 0 := by rw [hΦ0]; exact neg_ne_zero.mpr hvol
  have hlog := deriv_eisensteinCoeffAt_div_val hΦ_diff ha_diff hΦ_ne ha0
  have hval : eisensteinCoeffAt Φ a m 0 = -(vol_geom * a m 0) := by
    rw [eisensteinCoeffAt_def, hΦ0]; ring
  rw [arithNormalizedHeight_def, harith, hgeom]
  have hrew : -deriv (eisensteinCoeffAt Φ a m) 0 / (vol_geom * a m 0) =
      deriv (eisensteinCoeffAt Φ a m) 0 / eisensteinCoeffAt Φ a m 0 := by
    rw [hval, div_neg, neg_div]
  rw [hrew, hlog, hΦ', hΦ0, neg_div_neg_eq]

/-- **General Finite-Product Derivative Formula** at `s = 0`:
`(∏_{p ∈ S} W_p)'(0) = ∑_{p ∈ S} W'_p(0) · ∏_{q ∈ S \ {p}} W_q(0)`. -/
theorem hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (S : Finset ι) (W : ι → ℝ → ℝ)
    (W' : ι → ℝ) (hW : ∀ p ∈ S, HasDerivAt (W p) (W' p) 0) :
    HasDerivAt (fun s : ℝ ↦ ∏ p ∈ S, W p s)
      (∑ p ∈ S, W' p * ∏ q ∈ S.erase p, W q 0) 0 := by
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, Finset.sum_empty] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | @insert a s ha ih =>
    have hprod_eq : (fun s_var : ℝ ↦ ∏ p ∈ insert a s, W p s_var) =
        fun s_var : ℝ ↦ W a s_var * ∏ p ∈ s, W p s_var := by
      funext x; exact Finset.prod_insert ha
    rw [hprod_eq]
    have hda := hW a (Finset.mem_insert_self a s)
    have hds := ih fun p hp ↦ hW p (Finset.mem_insert_of_mem hp)
    refine (hda.mul hds).congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpa : p ≠ a := fun h ↦ ha (h ▸ hp)
    rw [Finset.erase_insert_of_ne hpa.symm, Finset.prod_insert (by simp [ha])]
    ring

/-- **Coherent Euler-Product Logarithmic Derivative**: whenever every local factor `W p` is
differentiable and nonzero at `s = 0`,
`(∏_{p ∈ S} W_p)'(0) / ∏_{p ∈ S} W_p(0) = ∑_{p ∈ S} W'_p(0) / W_p(0)`. -/
theorem deriv_finset_prod_div_eq_sum {ι : Type*} (S : Finset ι) (W : ι → ℝ → ℝ)
    (hdiff : ∀ p ∈ S, DifferentiableAt ℝ (W p) 0) (hne : ∀ p ∈ S, W p 0 ≠ 0) :
    deriv (fun s : ℝ ↦ ∏ p ∈ S, W p s) 0 / (∏ p ∈ S, W p 0) =
      ∑ p ∈ S, deriv (W p) 0 / W p 0 := by
  classical
  have hd := (hasDerivAt_finset_prod S W (fun p ↦ deriv (W p) 0)
    fun p hp ↦ (hdiff p hp).hasDerivAt).deriv
  rw [hd, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hprod_split : (∏ q ∈ S, W q 0) = W p 0 * ∏ q ∈ S.erase p, W q 0 :=
    (Finset.mul_prod_erase S (fun q ↦ W q 0) hp).symm
  have herase_ne : (∏ q ∈ S.erase p, W q 0) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq ↦ hne q (Finset.mem_of_mem_erase hq)
  rw [hprod_split]
  field_simp [hne p hp, herase_ne]

/-- **Incoherent Single-Place Derivative Collapse**: when a unique place `p₀ ∈ S` has vanishing
local factor `W p₀ 0 = 0`, the central derivative collapses to a single term
`(∏_{p ∈ S} W_p)'(0) = W'_{p₀}(0) · ∏_{q ∈ S \ {p₀}} W_q(0)`. -/
theorem deriv_finset_prod_single_zero {ι : Type*} [DecidableEq ι] (S : Finset ι) (W : ι → ℝ → ℝ)
    (hdiff : ∀ p ∈ S, DifferentiableAt ℝ (W p) 0) {p₀ : ι} (hp₀ : p₀ ∈ S) (hz : W p₀ 0 = 0) :
    deriv (fun s : ℝ ↦ ∏ p ∈ S, W p s) 0 =
      deriv (W p₀) 0 * ∏ q ∈ S.erase p₀, W q 0 := by
  have hd := (hasDerivAt_finset_prod S W (fun p ↦ deriv (W p) 0)
    fun p hp ↦ (hdiff p hp).hasDerivAt).deriv
  rw [hd]
  refine Finset.sum_eq_single p₀ (fun p _ hne ↦ ?_) (fun h ↦ absurd hp₀ h)
  have hmem : p₀ ∈ S.erase p := Finset.mem_erase.mpr ⟨hne.symm, hp₀⟩
  rw [Finset.prod_eq_zero hmem hz, mul_zero]

/-- **Kudla's Incoherent Two-Place Vanishing Criterion**: if two distinct places `p₁ ≠ p₂` in `S`
both satisfy `W p₁ 0 = 0` and `W p₂ 0 = 0`, then the central derivative of `∏_{p ∈ S} W_p`
vanishes identically at `s = 0`. -/
theorem deriv_finset_prod_two_zeros {ι : Type*} (S : Finset ι) (W : ι → ℝ → ℝ)
    (hdiff : ∀ p ∈ S, DifferentiableAt ℝ (W p) 0)
    {p₁ p₂ : ι} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hne : p₁ ≠ p₂)
    (hz₁ : W p₁ 0 = 0) (hz₂ : W p₂ 0 = 0) :
    deriv (fun s : ℝ ↦ ∏ p ∈ S, W p s) 0 = 0 := by
  classical
  rw [deriv_finset_prod_single_zero S W hdiff hp₁ hz₁]
  have hmem : p₂ ∈ S.erase p₁ := Finset.mem_erase.mpr ⟨hne.symm, hp₂⟩
  rw [Finset.prod_eq_zero hmem hz₂, mul_zero]

/-- **Coherent Kudla–Rapoport Local Siegel-Density Product Derivative**:
for any finite set `S` of positive integers `p` and valuations `k : ℕ → ℕ`, the logarithmic
derivative at `s = 0` of `∏_{p ∈ S} localSiegelDensityFn p (k p) s` equals
`-∑_{p ∈ S} log p * krInertMult p (k p) / (∑_{j=0}^{k p} p^j)`. -/
theorem deriv_prod_localSiegelDensityFn_div_eq (S : Finset ℕ) (k : ℕ → ℕ)
    (hpos : ∀ p ∈ S, 0 < p) :
    deriv (fun s : ℝ ↦ ∏ p ∈ S, localSiegelDensityFn p (k p) s) 0 /
        (∏ p ∈ S, localSiegelDensityFn p (k p) 0) =
      -∑ p ∈ S, Real.log (p : ℝ) * (krInertMult p (k p) : ℝ) /
        (∑ j ∈ Finset.range (k p + 1), (p : ℝ) ^ j) := by
  have hdiff : ∀ p ∈ S, DifferentiableAt ℝ (localSiegelDensityFn p (k p)) 0 := fun p hp ↦
    (hasDerivAt_localSiegelDensityFn_zero (hpos p hp) (k p)).differentiableAt
  have hne : ∀ p ∈ S, localSiegelDensityFn p (k p) 0 ≠ 0 := fun p _ ↦ by
    rw [localSiegelDensityFn_zero]
    have hge : (1 : ℝ) ≤ ∑ j ∈ Finset.range (k p + 1), (p : ℝ) ^ j := by
      have h0 : 0 ∈ Finset.range (k p + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      have hle := Finset.single_le_sum (f := fun j ↦ (p : ℝ) ^ j)
        (fun j _ ↦ pow_nonneg (Nat.cast_nonneg p) j) h0
      simpa using hle
    linarith
  rw [deriv_finset_prod_div_eq_sum S (fun p ↦ localSiegelDensityFn p (k p)) hdiff hne,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [deriv_localSiegelDensityFn_zero (hpos p hp) (k p), localSiegelDensityFn_zero, neg_div]

/-- Local incoherent inert-prime alternating representation density
`W_p^{inc}(k; s) = ∑_{j=0}^k (-1)^j p^{-j s}` governing central derivatives at inert primes of
odd valuation. -/
@[expose]
def inertAlternatingDensity (p k : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (p : ℝ) ^ (-((j : ℝ) * s))

/-- Defining formula for `inertAlternatingDensity`. -/
theorem inertAlternatingDensity_def (p k : ℕ) (s : ℝ) :
    inertAlternatingDensity p k s =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (p : ℝ) ^ (-((j : ℝ) * s)) :=
  rfl

/-- Unit valuation-`0` evaluation `inertAlternatingDensity p 0 s = 1`. -/
@[simp]
theorem inertAlternatingDensity_zero_val (p : ℕ) (s : ℝ) :
    inertAlternatingDensity p 0 s = 1 := by
  simp [inertAlternatingDensity]

/-- Value of `inertAlternatingDensity p k` at `s = 0` for even valuation `k`: equals `1`. -/
theorem inertAlternatingDensity_eval_zero_even (p : ℕ) {k : ℕ} (hk : Even k) :
    inertAlternatingDensity p k 0 = 1 := by
  obtain ⟨r, rfl⟩ := hk
  rw [inertAlternatingDensity_def]
  simp only [mul_zero, neg_zero, Real.rpow_zero, mul_one]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show r + 1 + (r + 1) + 1 = (r + r + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hodd : (-1 : ℝ) ^ (r + r + 1) = -1 := by
      rw [← two_mul, pow_succ, pow_mul]; norm_num
    have heven : (-1 : ℝ) ^ (r + r + 1 + 1) = 1 := by
      rw [show r + r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
    rw [hodd, heven]
    ring

/-- Value of `inertAlternatingDensity p k` at `s = 0` for odd valuation `k`: vanishes identically.
-/
theorem inertAlternatingDensity_eval_zero_odd (p : ℕ) {k : ℕ} (hk : Odd k) :
    inertAlternatingDensity p k 0 = 0 := by
  obtain ⟨r, rfl⟩ := hk
  rw [inertAlternatingDensity_def]
  simp only [mul_zero, neg_zero, Real.rpow_zero, mul_one]
  rw [Finset.sum_range_succ]
  have heven : ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℝ) ^ j = 1 := by
    have h := inertAlternatingDensity_eval_zero_even p (even_two_mul r)
    rw [inertAlternatingDensity_def] at h
    simpa only [mul_zero, neg_zero, Real.rpow_zero, mul_one] using h
  have hodd : (-1 : ℝ) ^ (2 * r + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [heven, hodd]
  ring

/-- Exact `s`-derivative of `inertAlternatingDensity p k` at `s = 0`. -/
theorem hasDerivAt_inertAlternatingDensity_zero {p : ℕ} (hp : 0 < p) (k : ℕ) :
    HasDerivAt (inertAlternatingDensity p k)
      (-Real.log (p : ℝ) * ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (j : ℝ)) 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hterm : ∀ j ∈ Finset.range (k + 1),
      HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) ^ j * (p : ℝ) ^ (-((j : ℝ) * s)))
        ((-1 : ℝ) ^ j * (-((j : ℝ) * Real.log (p : ℝ)))) 0 := fun j _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -((j : ℝ) * s)) (-(j : ℝ)) 0 := by
      simpa [neg_mul, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (-(j : ℝ))
    have hrpow := HasDerivAt.const_rpow (a := (p : ℝ)) hp_pos hlin
    refine (hrpow.const_mul ((-1 : ℝ) ^ j)).congr_deriv ?_
    simp only [mul_zero, neg_zero, Real.rpow_zero, mul_one]
    ring
  have hsum : HasDerivAt (fun s : ℝ ↦
        ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (p : ℝ) ^ (-((j : ℝ) * s)))
      (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (-((j : ℝ) * Real.log (p : ℝ)))) 0 :=
    HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Exact Odd-Valuation Central Derivative of `inertAlternatingDensity`**:
for `p > 0` and odd valuation `k = 2 r + 1`,
`deriv (inertAlternatingDensity p (2 r + 1)) 0 = (r + 1) * log p`, recovering the Gross–Zagier /
Kudla–Rapoport–Yang inert intersection weight `((v_p(m) + 1) / 2) * log p`. -/
theorem deriv_inertAlternatingDensity_odd_zero {p : ℕ} (hp : 0 < p) (r : ℕ) :
    deriv (inertAlternatingDensity p (2 * r + 1)) 0 = ((r + 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
  rw [(hasDerivAt_inertAlternatingDensity_zero hp (2 * r + 1)).deriv]
  have hsum : ∑ j ∈ Finset.range (2 * r + 1 + 1), (-1 : ℝ) ^ j * (j : ℝ) = -((r + 1 : ℕ) : ℝ)
      := by
    induction r with
    | zero => simp [Finset.sum_range_succ]
    | succ r ih =>
      rw [show 2 * (r + 1) + 1 + 1 = (2 * r + 1 + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have heven : (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 := by
        rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
      have hodd : (-1 : ℝ) ^ (2 * r + 1 + 1 + 1) = -1 := by
        rw [show 2 * r + 1 + 1 + 1 = 2 * (r + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
      rw [heven, hodd]
      push_cast
      ring
  rw [hsum]
  ring

/-- **Incoherent Single-Odd-Prime Arithmetic Degree Isolation**:
when `p₀ ∈ S` has odd valuation `k p₀ = 2 r + 1` and every other prime `q ∈ S \ {p₀}` has even
valuation, the central derivative of `∏_{p ∈ S} inertAlternatingDensity p (k p) s` equals
`(r + 1) * log p₀`. -/
theorem deriv_prod_inertAlternatingDensity_single_odd (S : Finset ℕ) (k : ℕ → ℕ)
    (hpos : ∀ p ∈ S, 0 < p) {p₀ r : ℕ} (hp₀ : p₀ ∈ S) (hodd : k p₀ = 2 * r + 1)
    (heven : ∀ q ∈ S.erase p₀, Even (k q)) :
    deriv (fun s : ℝ ↦ ∏ p ∈ S, inertAlternatingDensity p (k p) s) 0 =
      ((r + 1 : ℕ) : ℝ) * Real.log (p₀ : ℝ) := by
  have hdiff : ∀ p ∈ S, DifferentiableAt ℝ (inertAlternatingDensity p (k p)) 0 := fun p hp ↦
    (hasDerivAt_inertAlternatingDensity_zero (hpos p hp) (k p)).differentiableAt
  have hz : inertAlternatingDensity p₀ (k p₀) 0 = 0 :=
    inertAlternatingDensity_eval_zero_odd p₀ ⟨r, hodd⟩
  rw [deriv_finset_prod_single_zero S (fun p ↦ inertAlternatingDensity p (k p)) hdiff hp₀ hz]
  have hprod1 : ∏ q ∈ S.erase p₀, inertAlternatingDensity q (k q) 0 = 1 :=
    Finset.prod_eq_one fun q hq ↦ inertAlternatingDensity_eval_zero_even q (heven q hq)
  rw [hprod1, mul_one, hodd, deriv_inertAlternatingDensity_odd_zero (hpos p₀ hp₀) r]

/-- **Incoherent Two-Odd-Prime Vanishing**:
if two distinct primes `p₁ ≠ p₂` in `S` both have odd valuations, the central derivative of
`∏_{p ∈ S} inertAlternatingDensity p (k p) s` vanishes identically at `s = 0`. -/
theorem deriv_prod_inertAlternatingDensity_two_odd (S : Finset ℕ) (k : ℕ → ℕ)
    (hpos : ∀ p ∈ S, 0 < p) {p₁ p₂ : ℕ} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hne : p₁ ≠ p₂)
    (hodd₁ : Odd (k p₁)) (hodd₂ : Odd (k p₂)) :
    deriv (fun s : ℝ ↦ ∏ p ∈ S, inertAlternatingDensity p (k p) s) 0 = 0 := by
  have hdiff : ∀ p ∈ S, DifferentiableAt ℝ (inertAlternatingDensity p (k p)) 0 := fun p hp ↦
    (hasDerivAt_inertAlternatingDensity_zero (hpos p hp) (k p)).differentiableAt
  exact deriv_finset_prod_two_zeros S (fun p ↦ inertAlternatingDensity p (k p)) hdiff hp₁ hp₂ hne
    (inertAlternatingDensity_eval_zero_odd p₁ hodd₁)
    (inertAlternatingDensity_eval_zero_odd p₂ hodd₂)

end ArithmeticSiegelWeilAndLocalDensities

/-! ### 3. Colmez Arithmetic Volume Bridge, Divisor Convolutions, and Generating Series -/

section ColmezVolumeAndGeneratingSeries

variable {D G : Type*} [AddCommGroup D] [AddCommGroup G]

/-- **Colmez Ramification Decomposition of `arithHodgeVolume`**:
when the arithmetic volume of `ω̂` satisfies the Howard / Colmez / BHKRY relation
`vol_Ar(ω̂) = vol_geom * (-2 * cmAvgFaltingsHeight g l dE dEplus + c_arch)`, it decomposes
explicitly into the `L`-logarithmic derivative, discriminant ramification logarithm, and
`g log(2π)` archimedean period. -/
theorem arithHodgeVolume_colmez_ramification (P : ArakelovPairing D G)
    (ω ω_pow : ArithmeticDivisor D G) (g : ℕ) (vol_geom l c_arch : ℝ) (dE dEplus : ℕ)
    (hvol : arithHodgeVolume P ω ω_pow =
      vol_geom * (-2 * cmAvgFaltingsHeight g l dE dEplus + c_arch)) :
    arithHodgeVolume P ω ω_pow =
      vol_geom * (l + 2 * ramificationLogTerm dE dEplus +
        (g : ℝ) * Real.log (2 * Real.pi) + c_arch) := by
  rw [hvol, cmAvgFaltingsHeight_eq_sub_ramificationLogTerm]
  ring

/-- Arithmetic special-cycle degree generating series against the tautological bundle `ω̂^d`:
`-vol_Ar(ω̂) + ∑'_{m ≥ 1} (d̂eg_fin(Z(m)) + archCoeff m y) * exp(π i m (u + i y))`. -/
@[expose]
def arithCycleDegreeSeries (P : ArakelovPairing D G) (ω ω_pow : ArithmeticDivisor D G)
    (Z : ℕ → ArithmeticDivisor D G) (archCoeff : ℕ → ℝ → ℝ) (u y : ℝ) : ℂ :=
  -(arithHodgeVolume P ω ω_pow : ℂ) +
    ∑' m : ℕ,
      ((arithBundleFinDegree P ω_pow (Z (m + 1)) + archCoeff (m + 1) y : ℝ) : ℂ) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * ((u : ℂ) + Complex.I * (y : ℂ)) *
          ((m + 1 : ℕ) : ℂ))

/-- Defining formula for `arithCycleDegreeSeries`. -/
theorem arithCycleDegreeSeries_def (P : ArakelovPairing D G) (ω ω_pow : ArithmeticDivisor D G)
    (Z : ℕ → ArithmeticDivisor D G) (archCoeff : ℕ → ℝ → ℝ) (u y : ℝ) :
    arithCycleDegreeSeries P ω ω_pow Z archCoeff u y =
      -(arithHodgeVolume P ω ω_pow : ℂ) +
        ∑' m : ℕ,
          ((arithBundleFinDegree P ω_pow (Z (m + 1)) + archCoeff (m + 1) y : ℝ) : ℂ) *
            Complex.exp ((Real.pi : ℂ) * Complex.I * ((u : ℂ) + Complex.I * (y : ℂ)) *
              ((m + 1 : ℕ) : ℂ)) :=
  rfl

/-- Zero-cycle evaluation `arithCycleDegreeSeries P 0 ω_pow 0 0 u y = 0`. -/
@[simp]
theorem arithCycleDegreeSeries_zero (P : ArakelovPairing D G) (ω_pow : ArithmeticDivisor D G)
    (u y : ℝ) :
    arithCycleDegreeSeries P 0 ω_pow 0 0 u y = 0 := by
  simp [arithCycleDegreeSeries]

/-- Exact match between `arithCycleDegreeSeries` (with zero archimedean tail) and
`SpecialCycleDegree.kmCycleGeneratingSeries`. -/
theorem arithCycleDegreeSeries_eq_kmCycleGeneratingSeries (P : ArakelovPairing D G)
    (ω ω_pow : ArithmeticDivisor D G) (Z : ℕ → ArithmeticDivisor D G) (u y : ℝ) :
    arithCycleDegreeSeries P ω ω_pow Z 0 u y =
      kmCycleGeneratingSeries (arithHodgeVolume P ω ω_pow)
        (fun m ↦ arithBundleFinDegree P ω_pow (Z m)) u y := by
  rw [arithCycleDegreeSeries_def, kmCycleGeneratingSeries_eq]
  simp

/-- **Twisted Siegel–Eisenstein Proportionality for `arithCycleDegreeSeries`**:
whenever `-vol_Ar(ω̂) = c * a0` and `arithBundleFinDegree P ω_pow (Z m) = c * a_E(m)` for all
`m ≥ 1`, `arithCycleDegreeSeries` factors cleanly as `c` times the twisted Siegel–Eisenstein
series. -/
theorem arithCycleDegreeSeries_eq_mul_siegelEisenstein (P : ArakelovPairing D G)
    (ω ω_pow : ArithmeticDivisor D G) (Z : ℕ → ArithmeticDivisor D G)
    {a0 c : ℝ} {χ : ℕ →* ℤ} {r : ℕ}
    (hconst : -arithHodgeVolume P ω ω_pow = c * a0)
    (hmatch : ∀ m : ℕ, 1 ≤ m →
      arithBundleFinDegree P ω_pow (Z m) = c * (siegelEisensteinCoeff χ r m : ℝ))
    (u y : ℝ) :
    arithCycleDegreeSeries P ω ω_pow Z 0 u y =
      (c : ℂ) * ((a0 : ℂ) + ∑' m : ℕ,
        ((siegelEisensteinCoeff χ r (m + 1) : ℝ) : ℂ) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * ((u : ℂ) + Complex.I * (y : ℂ)) *
            ((m + 1 : ℕ) : ℂ))) := by
  rw [arithCycleDegreeSeries_eq_kmCycleGeneratingSeries,
    kmCycleGeneratingSeries_eq_mul_siegelEisenstein hconst hmatch]

/-- **Square-Divisor Primitive-to-Total Transfer for `arithBundleFinDegree`**:
a proportional Siegel–Eisenstein degree identity transfers identically under `sqDivConv`. -/
theorem sqDivConv_arithBundleDegree_match (P : ArakelovPairing D G) (ω_pow : ArithmeticDivisor D G)
    (Z : ℕ → ArithmeticDivisor D G) {c : ℝ} {χ : ℕ →* ℤ} {r : ℕ}
    (hmatch : ∀ m : ℕ, 1 ≤ m →
      arithBundleFinDegree P ω_pow (Z m) = c * (siegelEisensteinCoeff χ r m : ℝ)) (m : ℕ) :
    sqDivConv (fun k ↦ arithBundleFinDegree P ω_pow (Z k)) m =
      c * sqDivConv (fun k ↦ (siegelEisensteinCoeff χ r k : ℝ)) m :=
  sqDivConv_degree_match hmatch m

/-- **Bruinier–Yang Principal-Part Pairing Against `arithBundleDegree`**:
bridges tautological-bundle special-cycle degrees to `BruinierYangPairing.principalPartPairing`
against `eisensteinDerivFiniteCoeff`. -/
theorem arithCycleDegree_bruinierYang_pairing (P : ArakelovPairing D G)
    (ω_pow : ArithmeticDivisor D G) (Z : ℕ → ArithmeticDivisor D G)
    {S : Finset ℕ} (h0 : 0 ∈ S) (cPlus : ℕ → ℂ) (localMult : ℕ → ℕ → ℝ) (scale c₀_re : ℝ)
    (hfin : ∀ m ∈ S.erase 0,
      arithBundleFinDegree P ω_pow (Z m) = scale * krFiniteDegree localMult m)
    (hconst : arithBundleDegree P ω_pow (Z 0) = scale * c₀_re) :
    (scale : ℂ) * principalPartPairing S cPlus (eisensteinDerivFiniteCoeff localMult (c₀_re : ℂ)) =
      cPlus 0 * (arithBundleDegree P ω_pow (Z 0) : ℂ) -
        ∑ m ∈ S.erase 0, cPlus m * (arithBundleFinDegree P ω_pow (Z m) : ℂ) :=
  bruinierYang_arakelov_finite_comparison P Z ω_pow h0 cPlus localMult scale c₀_re hfin hconst

end ColmezVolumeAndGeneratingSeries

/-! ### 4. Closed Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete witness certifying an explicit `ArakelovPairing ℤ ℝ` tautological-bundle model,
exact `arithHodgeVolume` and `arithNormalizedHeight`, coherent `localSiegelDensityFn` product
logarithmic derivative at `p = 3` (`-5 log 3 / 4`), incoherent single-odd-prime isolation at
`p = 3` (`log 3` and `2 log 3`), and incoherent two-odd-prime vanishing at `{3, 7}`. -/
private example :
    let P : ArakelovPairing ℤ ℝ :=
      { finPair :=
          { toFun := fun a ↦
              { toFun := fun b ↦ (a : ℝ) * (b : ℝ)
                map_zero' := by simp
                map_add' := fun b₁ b₂ ↦ by push_cast; ring }
            map_zero' := by ext; simp
            map_add' := fun a₁ a₂ ↦ by ext; simp }
        finPair_symm := fun a b ↦ by simp [mul_comm]
        archPair :=
          { toFun := fun x ↦
              { toFun := fun y ↦ x * y
                map_zero' := by simp
                map_add' := fun y₁ y₂ ↦ by ring }
            map_zero' := by ext y; simp
            map_add' := fun x₁ x₂ ↦ by ext y; simp; ring }
        archPair_symm := fun x y ↦ by simp [mul_comm]
        genDeg :=
          { toFun := fun a ↦ (a : ℝ)
            map_zero' := by simp
            map_add' := fun a₁ a₂ ↦ by push_cast; ring } }
    let ω : ArithmeticDivisor ℤ ℝ := ⟨2, 3⟩
    let Z1 : ArithmeticDivisor ℤ ℝ := ⟨4, 1⟩
    arithHodgeVolume P ω ω = 13 ∧
    arithNormalizedHeight P ω Z1 = 11 / 4 ∧
    deriv (fun s : ℝ ↦ ∏ p ∈ ({3} : Finset ℕ), localSiegelDensityFn p 1 s) 0 /
        (∏ p ∈ ({3} : Finset ℕ), localSiegelDensityFn p 1 0) = -(5 * Real.log 3 / 4) ∧
    deriv (fun s : ℝ ↦ ∏ p ∈ ({3, 7} : Finset ℕ),
        inertAlternatingDensity p (if p = 3 then 1 else 2) s) 0 = Real.log 3 ∧
    deriv (fun s : ℝ ↦ ∏ p ∈ ({3, 7} : Finset ℕ),
        inertAlternatingDensity p (if p = 3 then 3 else 2) s) 0 = 2 * Real.log 3 ∧
    deriv (fun s : ℝ ↦ ∏ p ∈ ({3, 7} : Finset ℕ), inertAlternatingDensity p 1 s) 0 = 0 := by
  intro P ω Z1
  have hvol : arithHodgeVolume P ω ω = 13 := by
    rw [arithHodgeVolume_def, arithBundleDegree_eq_fin_add_arch, arithBundleFinDegree,
      arithBundleArchDegree]
    dsimp [P, ω]
    norm_num
  have hht : arithNormalizedHeight P ω Z1 = 11 / 4 := by
    rw [arithNormalizedHeight_def, arithBundleDegree_eq_fin_add_arch, arithBundleFinDegree,
      arithBundleArchDegree]
    dsimp [P, ω, Z1]
    norm_num
  have hcoh :
      deriv (fun s : ℝ ↦ ∏ p ∈ ({3} : Finset ℕ), localSiegelDensityFn p 1 s) 0 /
          (∏ p ∈ ({3} : Finset ℕ), localSiegelDensityFn p 1 0) = -(5 * Real.log 3 / 4) := by
    have h := deriv_prod_localSiegelDensityFn_div_eq ({3} : Finset ℕ) (fun _ ↦ 1) (by decide)
    simp only [Finset.sum_singleton, krInertMult_one, Finset.sum_range_succ, Finset.range_one,
      pow_zero, pow_one] at h
    rw [h]
    norm_num
    ring
  have hinc1 :
      deriv (fun s : ℝ ↦ ∏ p ∈ ({3, 7} : Finset ℕ),
          inertAlternatingDensity p (if p = 3 then 1 else 2) s) 0 = Real.log 3 := by
    have h := deriv_prod_inertAlternatingDensity_single_odd ({3, 7} : Finset ℕ)
      (fun p ↦ if p = 3 then 1 else 2) (by decide) (by decide : (3 : ℕ) ∈ {3, 7})
      (r := 0) (by decide) (fun q hq ↦ by
        have hq7 : q = 7 := by
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hq
          omega
        subst hq7
        exact ⟨1, by decide⟩)
    simpa using h
  have hinc3 :
      deriv (fun s : ℝ ↦ ∏ p ∈ ({3, 7} : Finset ℕ),
          inertAlternatingDensity p (if p = 3 then 3 else 2) s) 0 = 2 * Real.log 3 := by
    have h := deriv_prod_inertAlternatingDensity_single_odd ({3, 7} : Finset ℕ)
      (fun p ↦ if p = 3 then 3 else 2) (by decide) (by decide : (3 : ℕ) ∈ {3, 7})
      (r := 1) (by decide) (fun q hq ↦ by
        have hq7 : q = 7 := by
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hq
          omega
        subst hq7
        exact ⟨1, by decide⟩)
    simpa only [Nat.cast_add, Nat.cast_one, one_add_one_eq_two, Nat.cast_ofNat] using h
  have hinc0 :
      deriv (fun s : ℝ ↦ ∏ p ∈ ({3, 7} : Finset ℕ), inertAlternatingDensity p 1 s) 0 = 0 :=
    deriv_prod_inertAlternatingDensity_two_odd ({3, 7} : Finset ℕ) (fun _ ↦ 1) (by decide)
      (by decide : (3 : ℕ) ∈ {3, 7}) (by decide : (7 : ℕ) ∈ {3, 7}) (by decide)
      ⟨0, rfl⟩ ⟨0, rfl⟩
  exact ⟨hvol, hht, hcoh, hinc1, hinc3, hinc0⟩

end ConcreteWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ArithmeticCycleDegree
