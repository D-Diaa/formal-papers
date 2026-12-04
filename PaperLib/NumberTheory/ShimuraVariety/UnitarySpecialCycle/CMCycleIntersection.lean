/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight.FaltingsArakelovPair
public import PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula.ColmezFaltingsHeight
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.CycleHeightDeconvolution
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.LocalWhittakerInversion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CM Zero-Cycle Arithmetic Intersections, Eisenstein Central Derivatives, and Colmez Comparison

This module develops the arithmetic intersection theory of special divisor families `Z(m)` against
CM zero-cycles `Y(CM)` on unitary Shimura varieties and arithmetic surfaces, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **CM zero-cycle Arakelov intersection pairings (`cmCycleArithPairing`, `cmCycleFinPairing`,
   `cmCycleArchPairing`, `cmCycleOrthoPairing`)**: Direct pairing `⟨Z(m), Y⟩_Ar` on canonical
   `ArakelovPairing` and `FiberedArakelovSurface` carriers, finite/archimedean splitting,
   additivity and scalar homogeneity in the CM cycle `Y`, principal-divisor invariance via the
   global product formula, and fiberwise-orthogonal vertical invariance on degenerate fibers.
2. **Divisor-convolved CM intersections and Eisenstein central-derivative matching
   (`convolvedCMArithPairing`, `convolvedCMFinPairing`, `convolvedCMArchPairing`)**: Weight-`k`
   character-twisted divisor convolution and exact Möbius deconvolution back to primitive pairings,
   exact matching of finite and arithmetic CM intersections with local Siegel–Eisenstein central
   derivatives `ĥ(Z(m)) = -c · E'_m(0)` via `deriv (localSiegelDensityFn p r) 0`, and explicit
   exponential archimedean error bounds with large-`y` convergence.
3. **Local prime-power intersection jumps**: Exact two-term prime-power deconvolution and double
   Möbius deconvolution isolating `c · log p · (localMult p (r + 2) - localMult p (r + 1))`,
   strict positivity for inert Kudla–Rapoport multiplicities, and exact representation as the
   central-derivative jump `c · (E'_{p, r+1}(0) - E'_{p, r+2}(0))`.
4. **CM Faltings height comparison (Colmez / Chowla–Selberg / Averaged Colmez)**: Constant-term
   (`m = 0`) Hodge-bundle intersection comparison `⟨ω̂, Y(Φ)⟩_Ar = α · h_Fal(Φ)` with direct-sum
   additivity, conjugate-type invariance, exact averaging over all `2^g` CM types reducing to the
   induced quadratic character `cmQuadInducedChar A`, and genus-`1` Chowla–Selberg period matching.

## Main definitions

* `cmCycleFinPairing`, `cmCycleArchPairing`, `cmCycleArithPairing`: finite, archimedean, and
  total Arakelov intersection pairings `⟨Z(m), Y⟩_Ar`.
* `cmCycleOrthoPairing`: fiberwise-orthogonal Arakelov intersection pairing on a
  `FiberedArakelovSurface`.
* `convolvedCMFinPairing`, `convolvedCMArchPairing`, `convolvedCMArithPairing`: weight-`k`
  character-twisted divisor-convolved finite, archimedean, and total CM intersection heights.
* `siegelCentralDerivSum`: summed local Siegel–Eisenstein central derivative
  `∑_{p ∣ m} deriv (localSiegelDensityFn p (v_p(m))) 0`.

## Main results

* `cmCycleArithPairing_eq_add`, `cmCycleArithPairing_add_right`,
  `cmCycleArithPairing_zsmul_right`, `cmCycleArithPairing_add_principal`: finite/archimedean
  splitting, additivity, scaling, and product-formula principal invariance.
* `cmCycleOrthoPairing_eq_sub`, `cmCycleOrthoPairing_add_vert`: Faltings–Hriljac vertical
  correction and invariance under arbitrary vertical divisors.
* `weightedMobiusDeconv_convolvedCMArithPairing`, `convolvedCMArithPairing_eq_iff_primitive`:
  exact Möbius deconvolution for convolved CM intersection heights.
* `siegelCentralDerivSum_eq_neg_krInertFiniteDegree`,
  `cmCycleArithPairing_eq_neg_mul_eisensteinDeriv`,
  `abs_cmCycleArithPairing_sub_neg_siegelDeriv_le`,
  `tendsto_cmCycleArithPairing_neg_siegelDeriv`: exact matching `ĥ(Z(m)) = -c · E'_m(0)` and
  large-`y` convergence to the non-Archimedean central derivative.
* `double_deconv_convolvedCMFinPairing_nonPrimePow`,
  `double_deconv_convolvedCMFinPairing_prime_pow_succ`,
  `double_deconv_convolvedCMFinPairing_inert_eq_deriv_jump`,
  `double_deconv_convolvedCMFinPairing_inert_pos`: prime-power local intersection jumps.
* `cmCycleConstantTerm_sum_colmez`, `cmCycleConstantTerm_avg_colmez`,
  `cmCycleConstantTerm_imagQuad_chowlaSelberg`: Colmez, averaged Colmez, and Chowla–Selberg
  constant-term Faltings height comparisons.

## References

* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
* J. H. Bruinier and T. Yang, *Faltings heights of CM cycles and derivatives of L-functions*,
  Invent. Math. **177** (2009), 631–681.
* P. Colmez, *Périodes des variétés abéliennes à multiplication complexe*, Ann. of Math. (2)
  **138** (1993), 625–683.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* S. S. Kudla and M. Rapoport, *Special cycles on unitary Shimura varieties I. Unramified local
  theory*, Invent. Math. **184** (2011), no. 3, 629–682.
* X. Yuan and S.-W. Zhang, *On the averaged Colmez conjecture*, Ann. of Math. (2) **187** (2018),
  533–638.

## Tags

CM cycle, Arakelov intersection, Eisenstein central derivative, Kudla-Rapoport, Colmez formula,
Chowla-Selberg, Faltings height, unitary Shimura variety
-/

public noncomputable section

open Filter Finset
open PaperLib.LocalWhittakerInversion
open PaperLib.CycleHeightDeconvolution
open PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula
open scoped BigOperators Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.CMCycleIntersection

private lemma krInertFiniteDegree_def (m : ℕ) :
    krInertFiniteDegree m = krFiniteDegree (fun p k ↦ (krInertMult p k : ℝ)) m :=
  rfl

private lemma avgColmezFaltingsHeight_def {G Ω ι : Type*} [Group G] [Fintype G]
    [Fintype Ω] [DecidableEq Ω] [Fintype ι] {S : CmInvolution Ω}
    (A : GaloisCmAction G S) (L : ArtinCharacterSpectrum G ι) :
    avgColmezFaltingsHeight A L =
      ((2 ^ S.genus : ℝ)⁻¹) * ∑ Φ : CmType S, colmezFaltingsHeight A Φ L :=
  rfl

private lemma abs_kudlaGreenKernel_le {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    |kudlaGreenKernel m y| ≤
      Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ) * y) := by
  have h := abs_krArithDegree_sub_krFiniteDegree_le (fun _ _ ↦ 0) (fun _ ↦ 1) hm hy
  rw [krArithDegree_eq_add, add_sub_cancel_left, one_mul, abs_one, one_mul] at h
  exact h

private lemma tendsto_kudlaGreenKernel_atTop {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (kudlaGreenKernel m) atTop (𝓝 0) := by
  have h := tendsto_krArithDegree (fun _ _ ↦ 0) (fun _ ↦ 1) hm
  have hfin : krFiniteDegree (fun _ _ ↦ 0) m = 0 := by
    rw [krFiniteDegree_eq_sum_primeFactors _ (by omega)]
    simp
  have hfun : (fun y : ℝ ↦ krArithDegree (fun _ _ ↦ 0) (fun _ ↦ 1) m y) = kudlaGreenKernel m := by
    ext y
    rw [krArithDegree_eq_add, hfin, zero_add, one_mul]
  rw [hfun, hfin] at h
  exact h

/-! ### Section 1: CM Zero-Cycle Arakelov Intersection Pairings -/

section CMArakelovPairing

variable {D G : Type*} [AddCommGroup D] [AddCommGroup G]

/-- Non-Archimedean (finite-place) Arakelov intersection pairing `⟨Z(m), Y⟩_fin` between a special
divisor family `Z : ℕ → ArithmeticDivisor D G` and a CM zero-cycle `Y`. -/
@[expose]
def cmCycleFinPairing (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y : ArithmeticDivisor D G) (m : ℕ) : ℝ :=
  P.finPair (Z m).finDiv Y.finDiv

/-- Archimedean Green-current pairing `⟨Z(m), Y⟩_arch` between a special divisor family `Z` and a
CM zero-cycle `Y`. -/
@[expose]
def cmCycleArchPairing (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y : ArithmeticDivisor D G) (m : ℕ) : ℝ :=
  P.archPair (Z m).archGreen Y.archGreen

/-- Total Arakelov arithmetic intersection pairing `⟨Z(m), Y⟩_Ar = ⟨Z(m), Y⟩_fin + ⟨Z(m), Y⟩_arch`
between a special divisor family `Z` and a CM zero-cycle `Y`. -/
@[expose]
def cmCycleArithPairing (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y : ArithmeticDivisor D G) (m : ℕ) : ℝ :=
  P.pair (Z m) Y

/-- Exact finite/archimedean splitting `⟨Z(m), Y⟩_Ar = ⟨Z(m), Y⟩_fin + ⟨Z(m), Y⟩_arch`. -/
theorem cmCycleArithPairing_eq_add (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y : ArithmeticDivisor D G) (m : ℕ) :
    cmCycleArithPairing P Z Y m =
      cmCycleFinPairing P Z Y m + cmCycleArchPairing P Z Y m :=
  rfl

@[simp]
theorem cmCycleFinPairing_zero_right (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (m : ℕ) : cmCycleFinPairing P Z 0 m = 0 := by
  simp [cmCycleFinPairing]

@[simp]
theorem cmCycleArchPairing_zero_right (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (m : ℕ) : cmCycleArchPairing P Z 0 m = 0 := by
  simp [cmCycleArchPairing]

@[simp]
theorem cmCycleArithPairing_zero_right (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (m : ℕ) : cmCycleArithPairing P Z 0 m = 0 := by
  simp [cmCycleArithPairing]

/-- Additivity of `cmCycleArithPairing` in the CM zero-cycle `Y`. -/
theorem cmCycleArithPairing_add_right (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y₁ Y₂ : ArithmeticDivisor D G) (m : ℕ) :
    cmCycleArithPairing P Z (Y₁ + Y₂) m =
      cmCycleArithPairing P Z Y₁ m + cmCycleArithPairing P Z Y₂ m :=
  P.pair_add_right (Z m) Y₁ Y₂

/-- Additivity of `cmCycleArithPairing` in the special divisor family `Z`. -/
theorem cmCycleArithPairing_add_left (P : ArakelovPairing D G)
    (Z₁ Z₂ : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) (m : ℕ) :
    cmCycleArithPairing P (fun n ↦ Z₁ n + Z₂ n) Y m =
      cmCycleArithPairing P Z₁ Y m + cmCycleArithPairing P Z₂ Y m :=
  P.pair_add_left (Z₁ m) (Z₂ m) Y

/-- Integer scalar homogeneity of `cmCycleArithPairing` in the CM zero-cycle `Y`. -/
theorem cmCycleArithPairing_zsmul_right (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (n : ℤ) (Y : ArithmeticDivisor D G) (m : ℕ) :
    cmCycleArithPairing P Z (n • Y) m = (n : ℝ) * cmCycleArithPairing P Z Y m :=
  P.pair_zsmul_right n (Z m) Y

/-- Finite-sum additivity of `cmCycleArithPairing` over a family of CM zero-cycles `Y : ι → _`. -/
theorem cmCycleArithPairing_sum_right {ι : Type*} (P : ArakelovPairing D G)
    (Z : ℕ → ArithmeticDivisor D G) (s : Finset ι) (Y : ι → ArithmeticDivisor D G) (m : ℕ) :
    cmCycleArithPairing P Z (∑ i ∈ s, Y i) m = ∑ i ∈ s, cmCycleArithPairing P Z (Y i) m :=
  map_sum (P.pairBilin (Z m)) Y s

/-- **Principal-Divisor Invariance of CM Zero-Cycle Intersections**: adding a principal arithmetic
divisor `prinD` satisfying the multiplicative product formula `∏_v |f|_v = 1` leaves `⟨Z(m), Y⟩_Ar`
unchanged. -/
theorem cmCycleArithPairing_add_principal {V_fin V_arch : Type*} (P : ArakelovPairing D G)
    (Z : ℕ → ArithmeticDivisor D G) (Y prinD : ArithmeticDivisor D G) (m : ℕ)
    (S_fin : Finset V_fin) (S_arch : Finset V_arch)
    (absFin : V_fin → ℝ) (absArch : V_arch → ℝ)
    (hpos_fin : ∀ v ∈ S_fin, 0 < absFin v) (hpos_arch : ∀ v ∈ S_arch, 0 < absArch v)
    (hfin : P.finPair prinD.finDiv Y.finDiv = ∑ v ∈ S_fin, -Real.log (absFin v))
    (harch : P.archPair prinD.archGreen Y.archGreen = ∑ v ∈ S_arch, -Real.log (absArch v))
    (hprod : (∏ v ∈ S_fin, absFin v) * (∏ v ∈ S_arch, absArch v) = 1) :
    cmCycleArithPairing P (fun n ↦ Z n + prinD) Y m = cmCycleArithPairing P Z Y m := by
  rw [cmCycleArithPairing_add_left]
  have hzero : cmCycleArithPairing P (fun _ ↦ prinD) Y m = 0 :=
    P.principalDivisor_pair_eq_zero_of_productFormula prinD Y S_fin S_arch absFin absArch
      hpos_fin hpos_arch hfin harch hprod
  rw [hzero, add_zero]

/-- Fiberwise-orthogonal Arakelov intersection pairing `⟨Φ(Z(m)), Φ(Y)⟩_Ar` on a
`FiberedArakelovSurface`. -/
@[expose]
def cmCycleOrthoPairing {S : Type*} [Fintype S] (X : FiberedArakelovSurface D G S)
    (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) (m : ℕ) : ℝ :=
  X.fullPair (X.orthoLift (Z m)) (X.orthoLift Y)

/-- **Faltings–Hriljac Vertical-Correction Decomposition for Degree-`0` CM Pairings**:
`⟨Φ(Z(m)), Φ(Y)⟩_Ar = ⟨Z(m), Y⟩_Ar - ∑_s w_s · B_s(Φ_s(Z(m)), Φ_s(Y))`. -/
theorem cmCycleOrthoPairing_eq_sub {S : Type*} [Fintype S] (X : FiberedArakelovSurface D G S)
    (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) (m : ℕ)
    (hZ : X.pairing.genDeg (Z m).finDiv = 0) (hY : X.pairing.genDeg Y.finDiv = 0) :
    cmCycleOrthoPairing X Z Y m =
      cmCycleArithPairing X.pairing Z Y m -
        ∑ s : S, X.placeWeight s * (X.fiber s).bilinear
          ((X.fiber s).verticalCorrection (X.incidence s (Z m).finDiv))
          ((X.fiber s).verticalCorrection (X.incidence s Y.finDiv)) :=
  X.fullPair_orthoLift_eq hZ hY

/-- **Vertical Invariance of Orthogonal CM Pairings**: shifting the orthogonal lift of `Y` by any
vertical fibral divisor `v` does not change its intersection against `Φ(Z(m))`. -/
theorem cmCycleOrthoPairing_add_vert {S : Type*} [Fintype S] (X : FiberedArakelovSurface D G S)
    (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) (m : ℕ)
    (hZ : X.pairing.genDeg (Z m).finDiv = 0) (v : ∀ s : S, X.Comp s → ℝ) :
    X.fullPair (X.orthoLift (Z m)) (X.orthoLift Y + FiberedDivisor.ofVert v) =
      cmCycleOrthoPairing X Z Y m := by
  rw [X.fullPair_add_right, X.fullPair_orthoLift_ofVert hZ v, add_zero]
  rfl

end CMArakelovPairing

/-! ### Section 2: Divisor-Convolved CM Heights and Eisenstein Central-Derivative Matching -/

section DivisorConvolvedAndEisenstein

variable {D G : Type*} [AddCommGroup D] [AddCommGroup G]

/-- Weight-`k` character-twisted divisor-convolved finite CM intersection height
`∑_{d ∣ m} χ(d) d^k ⟨Z(m / d), Y⟩_fin`. -/
@[expose]
def convolvedCMFinPairing (P : ArakelovPairing D G) (χ : ℕ →* ℝ) (k : ℕ)
    (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) (m : ℕ) : ℝ :=
  weightedDivisorConv χ k (cmCycleFinPairing P Z Y) m

/-- Weight-`k` character-twisted divisor-convolved archimedean CM intersection height
`∑_{d ∣ m} χ(d) d^k ⟨Z(m / d), Y⟩_arch`. -/
@[expose]
def convolvedCMArchPairing (P : ArakelovPairing D G) (χ : ℕ →* ℝ) (k : ℕ)
    (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) (m : ℕ) : ℝ :=
  weightedDivisorConv χ k (cmCycleArchPairing P Z Y) m

/-- Weight-`k` character-twisted divisor-convolved total CM arithmetic intersection height
`∑_{d ∣ m} χ(d) d^k ⟨Z(m / d), Y⟩_Ar`. -/
@[expose]
def convolvedCMArithPairing (P : ArakelovPairing D G) (χ : ℕ →* ℝ) (k : ℕ)
    (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) (m : ℕ) : ℝ :=
  weightedDivisorConv χ k (cmCycleArithPairing P Z Y) m

@[simp]
theorem convolvedCMArithPairing_zero (P : ArakelovPairing D G) (χ : ℕ →* ℝ) (k : ℕ)
    (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) :
    convolvedCMArithPairing P χ k Z Y 0 = 0 :=
  weightedDivisorConv_zero χ k _

/-- Exact finite/archimedean splitting of the divisor-convolved CM arithmetic intersection
height. -/
theorem convolvedCMArithPairing_eq_add (P : ArakelovPairing D G) (χ : ℕ →* ℝ) (k : ℕ)
    (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) (m : ℕ) :
    convolvedCMArithPairing P χ k Z Y m =
      convolvedCMFinPairing P χ k Z Y m + convolvedCMArchPairing P χ k Z Y m := by
  have hfun : cmCycleArithPairing P Z Y =
      cmCycleFinPairing P Z Y + cmCycleArchPairing P Z Y := by
    ext n
    exact cmCycleArithPairing_eq_add P Z Y n
  rw [convolvedCMArithPairing, hfun, weightedDivisorConv_add]
  rfl

/-- Exact weight-`k` Möbius deconvolution recovers the primitive CM arithmetic intersection
`⟨Z(m), Y⟩_Ar` from `convolvedCMArithPairing` for every `m > 0`. -/
theorem weightedMobiusDeconv_convolvedCMArithPairing (P : ArakelovPairing D G) (χ : ℕ →* ℝ)
    (k : ℕ) (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) {m : ℕ} (hm : 0 < m) :
    weightedMobiusDeconv χ k (convolvedCMArithPairing P χ k Z Y) m =
      cmCycleArithPairing P Z Y m :=
  weightedMobiusDeconv_weightedDivisorConv χ k (cmCycleArithPairing P Z Y) hm

/-- **Divisor-Convolved vs. Primitive Eisenstein Central-Derivative Matching Equivalence**:
for any scaling constant `c : ℝ` and Eisenstein central-derivative profile `E' : ℕ → ℝ`, the
convolved CM intersection equals `-c · (weightedDivisorConv χ k E')` on all `m > 0` if and only if
the primitive CM intersection satisfies `⟨Z(m), Y⟩_Ar = -c · E'(m)` on all `m > 0`. -/
theorem convolvedCMArithPairing_eq_iff_primitive (P : ArakelovPairing D G) (χ : ℕ →* ℝ) (k : ℕ)
    (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) (c : ℝ) (E' : ℕ → ℝ) :
    (∀ m > 0, convolvedCMArithPairing P χ k Z Y m = -c * weightedDivisorConv χ k E' m) ↔
      (∀ m > 0, cmCycleArithPairing P Z Y m = -c * E' m) := by
  have hscaled : ∀ m : ℕ, -c * weightedDivisorConv χ k E' m =
      weightedDivisorConv χ k (fun n ↦ -c * E' n) m := by
    intro m
    have hfun : (fun n ↦ -c * E' n) = (-c) • E' := rfl
    rw [hfun, weightedDivisorConv_smul, smul_eq_mul]
  constructor
  · intro h m hm
    have hEq : ∀ n > 0, convolvedCMArithPairing P χ k Z Y n =
        weightedDivisorConv χ k (fun t ↦ -c * E' t) n := fun n hn ↦ (h n hn).trans (hscaled n)
    have hdeconv := (eq_weightedDivisorConv_iff_eq_weightedMobiusDeconv χ k
      (convolvedCMArithPairing P χ k Z Y) (fun t ↦ -c * E' t)).mp hEq m hm
    rw [weightedMobiusDeconv_convolvedCMArithPairing P χ k Z Y hm] at hdeconv
    exact hdeconv.symm
  · intro h m hm
    rw [hscaled m]
    have hdeconv : ∀ n > 0,
        -c * E' n = weightedMobiusDeconv χ k (convolvedCMArithPairing P χ k Z Y) n := by
      intro n hn
      rw [weightedMobiusDeconv_convolvedCMArithPairing P χ k Z Y hn, h n hn]
    exact (eq_weightedDivisorConv_iff_eq_weightedMobiusDeconv χ k
      (convolvedCMArithPairing P χ k Z Y) (fun t ↦ -c * E' t)).mpr hdeconv m hm

/-- Summed local Siegel–Eisenstein central derivative at `s = 0`:
`E'_{fin, m}(0) = ∑_{p ∣ m} (d/ds)|_{s=0} localSiegelDensityFn p (v_p(m)) s`. -/
@[expose]
def siegelCentralDerivSum (m : ℕ) : ℝ :=
  ∑ p ∈ m.primeFactors, deriv (localSiegelDensityFn p (m.factorization p)) 0

@[simp]
theorem siegelCentralDerivSum_zero : siegelCentralDerivSum 0 = 0 := by
  simp [siegelCentralDerivSum]

@[simp]
theorem siegelCentralDerivSum_one : siegelCentralDerivSum 1 = 0 := by
  simp [siegelCentralDerivSum]

/-- **Exact Matching of `siegelCentralDerivSum` with `-krInertFiniteDegree`**:
for every `m : ℕ`, `∑_{p ∣ m} deriv (localSiegelDensityFn p (v_p(m))) 0 = -krInertFiniteDegree m`.
-/
theorem siegelCentralDerivSum_eq_neg_krInertFiniteDegree (m : ℕ) :
    siegelCentralDerivSum m = -krInertFiniteDegree m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [krInertFiniteDegree_def]
  · rw [siegelCentralDerivSum, krInertFiniteDegree_def,
      krFiniteDegree_eq_sum_primeFactors _ hm0, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    exact deriv_localSiegelDensityFn_zero (Nat.mem_primeFactors.mp hp).1.pos (m.factorization p)

/-- Evaluation of `siegelCentralDerivSum` at a prime power `p ^ k` (`k ≠ 0`). -/
theorem siegelCentralDerivSum_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    siegelCentralDerivSum (p ^ k) = deriv (localSiegelDensityFn p k) 0 := by
  rw [siegelCentralDerivSum_eq_neg_krInertFiniteDegree, krInertFiniteDegree_def,
    krFiniteDegree_prime_pow _ hp hk, deriv_localSiegelDensityFn_zero hp.pos k]

/-- **Kudla–BHKRY Arithmetic Eisenstein Central-Derivative Matching (`ĥ(Z(m)) = -c · E'_m(0)`)**:
when the finite and archimedean CM pairings match the Kudla–Rapoport inert degree and Kudla Green
kernel with scale `c`, the total arithmetic intersection satisfies
`⟨Z(m), Y⟩_Ar = -c · (siegelCentralDerivSum m - archCoeff m * kudlaGreenKernel m y)`. -/
theorem cmCycleArithPairing_eq_neg_mul_eisensteinDeriv (P : ArakelovPairing D G)
    (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G)
    (c : ℝ) (archCoeff : ℕ → ℝ) (y : ℝ) {m : ℕ}
    (hfin : cmCycleFinPairing P Z Y m = c * krInertFiniteDegree m)
    (harch : cmCycleArchPairing P Z Y m = c * (archCoeff m * kudlaGreenKernel m y)) :
    cmCycleArithPairing P Z Y m =
      -c * (siegelCentralDerivSum m - archCoeff m * kudlaGreenKernel m y) := by
  rw [cmCycleArithPairing_eq_add, hfin, harch, siegelCentralDerivSum_eq_neg_krInertFiniteDegree]
  ring

/-- **Exponential Archimedean Error Bound Against the Non-Archimedean Central Derivative**:
for `m ≥ 1` and `y > 0`, `|⟨Z(m), Y⟩_Ar - (-c * siegelCentralDerivSum m)|` decays exponentially in
`4π m y`. -/
theorem abs_cmCycleArithPairing_sub_neg_siegelDeriv_le (P : ArakelovPairing D G)
    (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G)
    (c : ℝ) (archCoeff : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y)
    (hfin : cmCycleFinPairing P Z Y m = c * krInertFiniteDegree m)
    (harch : cmCycleArchPairing P Z Y m = c * (archCoeff m * kudlaGreenKernel m y)) :
    |cmCycleArithPairing P Z Y m - (-c * siegelCentralDerivSum m)| ≤
      |c| * |archCoeff m| * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
        (4 * Real.pi * (m : ℝ) * y) := by
  rw [cmCycleArithPairing_eq_neg_mul_eisensteinDeriv P Z Y c archCoeff y hfin harch]
  have hsub : -c * (siegelCentralDerivSum m - archCoeff m * kudlaGreenKernel m y) -
      -c * siegelCentralDerivSum m = c * archCoeff m * kudlaGreenKernel m y := by ring
  rw [hsub, abs_mul, abs_mul]
  have hkd := abs_kudlaGreenKernel_le hm hy
  calc |c| * |archCoeff m| * |kudlaGreenKernel m y|
      ≤ |c| * |archCoeff m| *
          (Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ) * y)) :=
        mul_le_mul_of_nonneg_left hkd (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = |c| * |archCoeff m| * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
          (4 * Real.pi * (m : ℝ) * y) := by ring

/-- **Large-`y` Convergence of the CM Arithmetic Intersection to `-c · E'_{fin, m}(0)`**:
as `y → ∞`, the archimedean Green term vanishes and `⟨Z_y(m), Y⟩_Ar → -c · siegelCentralDerivSum m`.
-/
theorem tendsto_cmCycleArithPairing_neg_siegelDeriv (P : ArakelovPairing D G)
    (Z : ℝ → ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G)
    (c : ℝ) (archCoeff : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hfin : ∀ y : ℝ, cmCycleFinPairing P (Z y) Y m = c * krInertFiniteDegree m)
    (harch : ∀ y : ℝ, cmCycleArchPairing P (Z y) Y m = c * (archCoeff m * kudlaGreenKernel m y)) :
    Tendsto (fun y : ℝ ↦ cmCycleArithPairing P (Z y) Y m)
      atTop (𝓝 (-c * siegelCentralDerivSum m)) := by
  have hfun : (fun y : ℝ ↦ cmCycleArithPairing P (Z y) Y m) =
      fun y : ℝ ↦ -c * siegelCentralDerivSum m + (c * archCoeff m) * kudlaGreenKernel m y := by
    ext y
    rw [cmCycleArithPairing_eq_neg_mul_eisensteinDeriv P (Z y) Y c archCoeff y (hfin y) (harch y)]
    ring
  rw [hfun]
  simpa using
    tendsto_const_nhds.add ((tendsto_kudlaGreenKernel_atTop hm).const_mul (c * archCoeff m))

end DivisorConvolvedAndEisenstein

/-! ### Section 3: Local Prime-Power Intersection Jumps -/

section PrimePowerJumps

variable {D G : Type*} [AddCommGroup D] [AddCommGroup G]

/-- **Two-Term Prime-Power Deconvolution of Convolved CM Intersections**:
`H(p^{r+1}) - χ(p) p^k H(p^r) = ⟨Z(p^{r+1}), Y⟩_fin + ⟨Z(p^{r+1}), Y⟩_arch`. -/
theorem convolvedCMArithPairing_prime_pow_deconv (P : ArakelovPairing D G) (χ : ℕ →* ℝ) (k : ℕ)
    (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    convolvedCMArithPairing P χ k Z Y (p ^ (r + 1)) -
        (χ p * (p : ℝ) ^ k) * convolvedCMArithPairing P χ k Z Y (p ^ r) =
      cmCycleFinPairing P Z Y (p ^ (r + 1)) + cmCycleArchPairing P Z Y (p ^ (r + 1)) := by
  have h1 := weightedMobiusDeconv_prime_pow_succ χ k (convolvedCMArithPairing P χ k Z Y) hp r
  rw [weightedMobiusDeconv_convolvedCMArithPairing P χ k Z Y (pow_pos hp.pos (r + 1)),
    cmCycleArithPairing_eq_add, smul_eq_mul] at h1
  exact h1.symm

/-- **Double-Deconvolution Vanishing on Non-Prime-Powers (Finite CM Intersections)**:
whenever `⟨Z(n), Y⟩_fin = c * krFiniteDegree localMult n` for all `n > 0`, double Möbius
deconvolution annihilates `convolvedCMFinPairing` on every non-prime-power `m`. -/
theorem double_deconv_convolvedCMFinPairing_nonPrimePow (P : ArakelovPairing D G) (χ : ℕ →* ℝ)
    (k : ℕ) (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G)
    (c : ℝ) (localMult : ℕ → ℕ → ℝ)
    (hfin : ∀ n > 0, cmCycleFinPairing P Z Y n = c * krFiniteDegree localMult n)
    {m : ℕ} (hm : ¬ IsPrimePow m) :
    weightedMobiusDeconv (1 : ℕ →* ℝ) 0
      (weightedMobiusDeconv χ k (convolvedCMFinPairing P χ k Z Y)) m = 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hcongr :
        weightedMobiusDeconv (1 : ℕ →* ℝ) 0
            (weightedMobiusDeconv χ k (convolvedCMFinPairing P χ k Z Y)) m =
          c * weightedMobiusDeconv (1 : ℕ →* ℝ) 0
            (weightedMobiusDeconv χ k (convolvedFiniteHeight χ k localMult)) m := by
      rw [weightedMobiusDeconv_eq_sum, weightedMobiusDeconv_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hpos : 0 < m / d :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_divisors hd))
          (Nat.pos_of_mem_divisors hd)
      have hinner : weightedMobiusDeconv χ k (convolvedCMFinPairing P χ k Z Y) (m / d) =
          c * weightedMobiusDeconv χ k (convolvedFiniteHeight χ k localMult) (m / d) := by
        have hfin_deconv : weightedMobiusDeconv χ k (convolvedCMFinPairing P χ k Z Y) (m / d) =
            cmCycleFinPairing P Z Y (m / d) :=
          weightedMobiusDeconv_weightedDivisorConv χ k (cmCycleFinPairing P Z Y) hpos
        rw [hfin_deconv, weightedMobiusDeconv_convolvedFiniteHeight χ k localMult hpos,
          hfin (m / d) hpos]
      rw [hinner, smul_eq_mul, smul_eq_mul]
      ring
    rw [hcongr, double_deconv_convolvedFiniteHeight_eq_zero_of_not_isPrimePow χ k localMult hm,
      mul_zero]

/-- **Double-Deconvolution Prime-Power Jump Isolation (Finite CM Intersections)**:
at `p ^ (r + 2)`, double Möbius deconvolution extracts the exact local intersection jump
`c * (Real.log p * (localMult p (r + 2) - localMult p (r + 1)))`. -/
theorem double_deconv_convolvedCMFinPairing_prime_pow_succ (P : ArakelovPairing D G) (χ : ℕ →* ℝ)
    (k : ℕ) (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G)
    (c : ℝ) (localMult : ℕ → ℕ → ℝ)
    (hfin : ∀ n > 0, cmCycleFinPairing P Z Y n = c * krFiniteDegree localMult n)
    {p : ℕ} (hp : p.Prime) (r : ℕ) :
    weightedMobiusDeconv (1 : ℕ →* ℝ) 0
        (weightedMobiusDeconv χ k (convolvedCMFinPairing P χ k Z Y)) (p ^ (r + 2)) =
      c * (Real.log (p : ℝ) * (localMult p (r + 2) - localMult p (r + 1))) := by
  have h2 : weightedMobiusDeconv χ k (convolvedCMFinPairing P χ k Z Y) (p ^ (r + 2)) =
      cmCycleFinPairing P Z Y (p ^ (r + 2)) :=
    weightedMobiusDeconv_weightedDivisorConv χ k (cmCycleFinPairing P Z Y) (pow_pos hp.pos _)
  have h1 : weightedMobiusDeconv χ k (convolvedCMFinPairing P χ k Z Y) (p ^ (r + 1)) =
      cmCycleFinPairing P Z Y (p ^ (r + 1)) :=
    weightedMobiusDeconv_weightedDivisorConv χ k (cmCycleFinPairing P Z Y) (pow_pos hp.pos _)
  rw [show r + 2 = (r + 1) + 1 from rfl,
    mobiusDeconv_additive_prime_pow_succ _ hp (r + 1), h2, h1,
    hfin (p ^ (r + 2)) (pow_pos hp.pos _),
    hfin (p ^ (r + 1)) (pow_pos hp.pos _),
    krFiniteDegree_prime_pow localMult hp (Nat.succ_ne_zero _),
    krFiniteDegree_prime_pow localMult hp (Nat.succ_ne_zero _)]
  ring

/-- **Local Prime-Power Jump as a Siegel–Eisenstein Central-Derivative Difference**:
for inert Kudla–Rapoport finite CM pairings (`⟨Z(n), Y⟩_fin = c * krInertFiniteDegree n`), the
double-deconvolved local intersection jump at `p ^ (r + 2)` equals
`c * (deriv (localSiegelDensityFn p (r + 1)) 0 - deriv (localSiegelDensityFn p (r + 2)) 0)`. -/
theorem double_deconv_convolvedCMFinPairing_inert_eq_deriv_jump (P : ArakelovPairing D G)
    (χ : ℕ →* ℝ) (k : ℕ) (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) (c : ℝ)
    (hfin : ∀ n > 0, cmCycleFinPairing P Z Y n = c * krInertFiniteDegree n)
    {p : ℕ} (hp : p.Prime) (r : ℕ) :
    weightedMobiusDeconv (1 : ℕ →* ℝ) 0
        (weightedMobiusDeconv χ k (convolvedCMFinPairing P χ k Z Y)) (p ^ (r + 2)) =
      c * (deriv (localSiegelDensityFn p (r + 1)) 0 -
        deriv (localSiegelDensityFn p (r + 2)) 0) := by
  have hfin' : ∀ n > 0, cmCycleFinPairing P Z Y n =
      c * krFiniteDegree (fun q j ↦ (krInertMult q j : ℝ)) n := fun n hn ↦ by
    rw [hfin n hn, krInertFiniteDegree_def]
  rw [double_deconv_convolvedCMFinPairing_prime_pow_succ P χ k Z Y c _ hfin' hp r,
    deriv_localSiegelDensityFn_zero hp.pos (r + 1),
    deriv_localSiegelDensityFn_zero hp.pos (r + 2)]
  ring

/-- **Strict Positivity of Inert Local CM Intersection Jumps on Every Prime Power**:
for `c > 0`, the double-deconvolved inert finite CM intersection is strictly positive at
`p ^ (r + 1)` for every prime `p` and `r : ℕ`. -/
theorem double_deconv_convolvedCMFinPairing_inert_pos (P : ArakelovPairing D G)
    (χ : ℕ →* ℝ) (k : ℕ) (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G)
    {c : ℝ} (hc : 0 < c)
    (hfin : ∀ n > 0, cmCycleFinPairing P Z Y n = c * krInertFiniteDegree n)
    {p : ℕ} (hp : p.Prime) (r : ℕ) :
    0 < weightedMobiusDeconv (1 : ℕ →* ℝ) 0
      (weightedMobiusDeconv χ k (convolvedCMFinPairing P χ k Z Y)) (p ^ (r + 1)) := by
  cases r with
  | zero =>
    have hp_deconv : weightedMobiusDeconv χ k (convolvedCMFinPairing P χ k Z Y) p =
        cmCycleFinPairing P Z Y p :=
      weightedMobiusDeconv_weightedDivisorConv χ k (cmCycleFinPairing P Z Y) hp.pos
    have h1_deconv : weightedMobiusDeconv χ k (convolvedCMFinPairing P χ k Z Y) 1 =
        cmCycleFinPairing P Z Y 1 :=
      weightedMobiusDeconv_weightedDivisorConv χ k (cmCycleFinPairing P Z Y) Nat.zero_lt_one
    rw [pow_one, weightedMobiusDeconv_prime (1 : ℕ →* ℝ) 0 _ hp, hp_deconv, h1_deconv,
      hfin p hp.pos, hfin 1 Nat.zero_lt_one, krInertFiniteDegree_def, krInertFiniteDegree_def,
      krFiniteDegree_prime _ hp, krFiniteDegree_one]
    simp only [MonoidHom.one_apply, pow_zero, mul_one, mul_zero, smul_eq_mul, sub_zero]
    exact mul_pos hc (mul_pos (Real.log_pos (by exact_mod_cast hp.one_lt))
      (by exact_mod_cast krInertMult_pos p 1))
  | succ r =>
    have hfin' : ∀ n > 0, cmCycleFinPairing P Z Y n =
        c * krFiniteDegree (fun q j ↦ (krInertMult q j : ℝ)) n := fun n hn ↦ by
      rw [hfin n hn, krInertFiniteDegree_def]
    rw [double_deconv_convolvedCMFinPairing_prime_pow_succ P χ k Z Y c _ hfin' hp r]
    exact mul_pos hc (mul_pos (Real.log_pos (by exact_mod_cast hp.one_lt))
      (krInertMult_jump_pos hp.pos (r + 1)))

end PrimePowerJumps

/-! ### Section 4: CM Faltings Height Comparison (Colmez and Chowla–Selberg) -/

section ColmezComparison

variable {D G : Type*} [AddCommGroup D] [AddCommGroup G]

/-- **Direct-Sum Additivity of Constant-Term CM Cycle Heights (Colmez Formula)**:
if the constant-term (`m = 0`) Hodge-bundle intersections of CM cycles `Y₁, Y₂` match
`α * colmezFaltingsHeight` for `(A₁, Φ₁)` and `(A₂, Φ₂)`, then the intersection against `Y₁ + Y₂`
matches `α * colmezFaltingsHeight` for the direct-sum CM type `(A₁.sum A₂ hc, Φ₁.sum Φ₂)`. -/
theorem cmCycleConstantTerm_sum_colmez {H Ω₁ Ω₂ ι : Type*} [Group H] [Fintype H]
    [Fintype Ω₁] [DecidableEq Ω₁] [Fintype Ω₂] [DecidableEq Ω₂] [Fintype ι]
    {S₁ : CmInvolution Ω₁} {S₂ : CmInvolution Ω₂}
    (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y₁ Y₂ : ArithmeticDivisor D G) (α : ℝ)
    (A₁ : GaloisCmAction H S₁) (A₂ : GaloisCmAction H S₂) (hc : A₁.conjElem = A₂.conjElem)
    (Φ₁ : CmType S₁) (Φ₂ : CmType S₂) (L : ArtinCharacterSpectrum H ι)
    (h1 : cmCycleArithPairing P Z Y₁ 0 = α * colmezFaltingsHeight A₁ Φ₁ L)
    (h2 : cmCycleArithPairing P Z Y₂ 0 = α * colmezFaltingsHeight A₂ Φ₂ L) :
    cmCycleArithPairing P Z (Y₁ + Y₂) 0 =
      α * colmezFaltingsHeight (A₁.sum A₂ hc) (Φ₁.sum Φ₂) L := by
  rw [cmCycleArithPairing_add_right, h1, h2, colmezFaltingsHeight_sum, mul_add]

/-- **Conjugate-Type Invariance of Constant-Term CM Cycle Heights**:
passing from a CM type `Φ` to its complex conjugate `Φ.conjType` preserves the Colmez constant-term
intersection value. -/
theorem cmCycleConstantTerm_conjType_colmez {H Ω ι : Type*} [Group H] [Fintype H]
    [Fintype Ω] [DecidableEq Ω] [Fintype ι] {S : CmInvolution Ω}
    (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y Y' : ArithmeticDivisor D G) (α : ℝ)
    (A : GaloisCmAction H S) (Φ : CmType S) (L : ArtinCharacterSpectrum H ι)
    (hY : cmCycleArithPairing P Z Y 0 = α * colmezFaltingsHeight A Φ L)
    (hY' : cmCycleArithPairing P Z Y' 0 = α * colmezFaltingsHeight A Φ.conjType L) :
    cmCycleArithPairing P Z Y' 0 = cmCycleArithPairing P Z Y 0 := by
  rw [hY', colmezFaltingsHeight_conjType, hY]

/-- **Averaged Colmez Constant-Term CM Cycle Intersection Theorem** (Yuan–Zhang 2018;
Andreatta–Goren–Howard–Madapusi Pera 2018): averaging the constant-term intersection against a
family of CM cycles `Y : CmType S → ArithmeticDivisor D G` over all `2^g` CM types reduces to
`α * avgColmezFaltingsHeight A L`, and for zero-sum Artin characters `L.char i` evaluates
exclusively against the canonical induced quadratic character `cmQuadInducedChar A`. -/
theorem cmCycleConstantTerm_avg_colmez {H Ω ι : Type*} [Group H] [Fintype H]
    [Fintype Ω] [DecidableEq Ω] [Fintype ι] {S : CmInvolution Ω}
    (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y : CmType S → ArithmeticDivisor D G) (α : ℝ)
    (A : GaloisCmAction H S) (L : ArtinCharacterSpectrum H ι)
    (hY : ∀ Φ : CmType S, cmCycleArithPairing P Z (Y Φ) 0 = α * colmezFaltingsHeight A Φ L)
    (hsum : ∀ i : ι, ∑ σ : H, L.char i σ = 0) :
    ((2 ^ S.genus : ℝ)⁻¹) * cmCycleArithPairing P Z (∑ Φ : CmType S, Y Φ) 0 =
      α * (-(1 / 2 : ℝ) * (∑ i : ι,
          (((Fintype.card H : ℂ)⁻¹ *
            ∑ σ : H, cmQuadInducedChar A σ * star (L.char i σ)).re) *
            (L.logDerivZero i + (1 / 2 : ℝ) * Real.log (L.conductor i))) -
        ((S.genus : ℝ) / 2) * Real.log (2 * Real.pi)) := by
  rw [cmCycleArithPairing_sum_right]
  have hrewrite : ∑ Φ : CmType S, cmCycleArithPairing P Z (Y Φ) 0 =
      α * ∑ Φ : CmType S, colmezFaltingsHeight A Φ L := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun Φ _ ↦ hY Φ
  rw [hrewrite, mul_left_comm, ← avgColmezFaltingsHeight_def A L,
    avg_colmezFaltingsHeight_eq A L hsum]

/-- **Genus-`1` Chowla–Selberg Constant-Term CM Cycle Comparison**:
for an imaginary quadratic fundamental discriminant `Δ` with `L(0, χ_Δ) > 0`, a CM cycle whose
constant-term intersection matches `α * colmezFaltingsHeight` at `imagQuadSpectrum Δ` satisfies
both the `L'(0, χ_Δ) / L(0, χ_Δ)` expansion and `-α * Real.log (2π Ω_K)`. -/
theorem cmCycleConstantTerm_imagQuad_chowlaSelberg (P : ArakelovPairing D G)
    (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) (α : ℝ)
    {Δ : ℤ} (hΔ : IsFundamentalDiscriminant Δ) (hL0 : 0 < quadDirichletLZero Δ)
    (Φ : CmType quadCmInv)
    (hY : cmCycleArithPairing P Z Y 0 =
      α * colmezFaltingsHeight quadGaloisAction Φ (imagQuadSpectrum Δ hΔ.ne_zero)) :
    cmCycleArithPairing P Z Y 0 = -α * Real.log (2 * Real.pi * chowlaSelbergPeriod Δ) ∧
      cmCycleArithPairing P Z Y 0 =
        α * (-(1 / 2 : ℝ) * quadLogDerivZero Δ - (1 / 4 : ℝ) * Real.log (Δ.natAbs : ℝ) -
          (1 / 2 : ℝ) * Real.log (2 * Real.pi)) := by
  refine ⟨?_, ?_⟩
  · rw [hY, colmezFaltingsHeight_imagQuad_eq_neg_log_period hΔ hL0 Φ]
    ring
  · rw [hY, colmezFaltingsHeight_imagQuad Δ hΔ.ne_zero Φ]

end ColmezComparison

/-! ### Section 5: Closed Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete witness 1: closed `ArakelovPairing ℝ ℝ` realization at `p = 3`, `k = 1`, `χ = 1`,
`c = 1`, verifying exact Siegel–Eisenstein central-derivative matching at `m = 9`
(`-(deriv (localSiegelDensityFn 3 2) 0) = 18 * log 3`), strict positivity of the double-deconvolved
local jump at `p ^ 2 = 9`, and exact vanishing at composite `m = 6`. -/
private example :
    ∃ (P : ArakelovPairing ℝ ℝ) (Z : ℕ → ArithmeticDivisor ℝ ℝ) (Y : ArithmeticDivisor ℝ ℝ),
      cmCycleArithPairing P Z Y 9 = -siegelCentralDerivSum 9 ∧
      -siegelCentralDerivSum 9 = 18 * Real.log 3 ∧
      0 < weightedMobiusDeconv (1 : ℕ →* ℝ) 0
        (weightedMobiusDeconv (1 : ℕ →* ℝ) 1 (convolvedCMFinPairing P (1 : ℕ →* ℝ) 1 Z Y)) 9 ∧
      weightedMobiusDeconv (1 : ℕ →* ℝ) 0
        (weightedMobiusDeconv (1 : ℕ →* ℝ) 1 (convolvedCMFinPairing P (1 : ℕ →* ℝ) 1 Z Y)) 6 =
        0 := by
  let mulHom : ℝ →+ ℝ →+ ℝ :=
    { toFun := fun a ↦
        { toFun := fun b ↦ a * b
          map_zero' := mul_zero a
          map_add' := mul_add a }
      map_zero' := by ext b; exact zero_mul b
      map_add' := fun a₁ a₂ ↦ by ext b; exact add_mul a₁ a₂ b }
  let P : ArakelovPairing ℝ ℝ :=
    { finPair := mulHom
      finPair_symm := fun a b ↦ mul_comm a b
      archPair := mulHom
      archPair_symm := fun a b ↦ mul_comm a b
      genDeg := AddMonoidHom.id ℝ }
  let Z : ℕ → ArithmeticDivisor ℝ ℝ := fun m ↦ ⟨krInertFiniteDegree m, 0⟩
  let Y : ArithmeticDivisor ℝ ℝ := ⟨1, 1⟩
  have hfin : ∀ n > 0, cmCycleFinPairing P Z Y n = 1 * krInertFiniteDegree n := fun n _ ↦ by
    change krInertFiniteDegree n * 1 = 1 * krInertFiniteDegree n
    ring
  have harch : ∀ n : ℕ, cmCycleArchPairing P Z Y n = 0 := fun n ↦ by
    change (0 : ℝ) * 1 = 0
    ring
  have h9_match : cmCycleArithPairing P Z Y 9 = -siegelCentralDerivSum 9 := by
    rw [cmCycleArithPairing_eq_add, hfin 9 (by norm_num), harch 9,
      siegelCentralDerivSum_eq_neg_krInertFiniteDegree]
    ring
  have h9_val : -siegelCentralDerivSum 9 = 18 * Real.log 3 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num,
      siegelCentralDerivSum_prime_pow Nat.prime_three (by norm_num),
      deriv_localSiegelDensityFn_zero Nat.prime_three.pos 2, krInertMult_two]
    norm_num
    ring
  have h9_pos : 0 < weightedMobiusDeconv (1 : ℕ →* ℝ) 0
      (weightedMobiusDeconv (1 : ℕ →* ℝ) 1 (convolvedCMFinPairing P (1 : ℕ →* ℝ) 1 Z Y)) 9 := by
    simpa [show (3 : ℕ) ^ 2 = 9 by norm_num] using
      double_deconv_convolvedCMFinPairing_inert_pos P (1 : ℕ →* ℝ) 1 Z Y one_pos hfin
        Nat.prime_three 1
  have h6_zero : weightedMobiusDeconv (1 : ℕ →* ℝ) 0
      (weightedMobiusDeconv (1 : ℕ →* ℝ) 1 (convolvedCMFinPairing P (1 : ℕ →* ℝ) 1 Z Y)) 6 = 0 :=
    double_deconv_convolvedCMFinPairing_nonPrimePow P (1 : ℕ →* ℝ) 1 Z Y 1
      (fun q j ↦ (krInertMult q j : ℝ)) (fun n hn ↦ hfin n hn) (by decide : ¬ IsPrimePow 6)
  exact ⟨P, Z, Y, h9_match, h9_val, h9_pos, h6_zero⟩

/-- Concrete witness 2: closed genus-`1` Colmez / Chowla–Selberg constant-term CM intersection
realization at `Δ = -4` (`h_Fal(ℚ(i)) = -log (Γ(1/4)² / √(2π))`) together with principal-divisor
invariance via the Artin–Whaples product formula at `q = 2 / 3`. -/
private example :
    ∃ (P : ArakelovPairing ℝ ℝ) (Z : ℕ → ArithmeticDivisor ℝ ℝ) (Y prinD : ArithmeticDivisor ℝ ℝ),
      cmCycleArithPairing P Z Y 0 =
        -Real.log (Real.Gamma (1 / 4) ^ 2 / Real.sqrt (2 * Real.pi)) ∧
      cmCycleArithPairing P (fun n ↦ Z n + prinD) Y 0 = cmCycleArithPairing P Z Y 0 := by
  let mulHom : ℝ →+ ℝ →+ ℝ :=
    { toFun := fun a ↦
        { toFun := fun b ↦ a * b
          map_zero' := mul_zero a
          map_add' := mul_add a }
      map_zero' := by ext b; exact zero_mul b
      map_add' := fun a₁ a₂ ↦ by ext b; exact add_mul a₁ a₂ b }
  let P : ArakelovPairing ℝ ℝ :=
    { finPair := mulHom
      finPair_symm := fun a b ↦ mul_comm a b
      archPair := mulHom
      archPair_symm := fun a b ↦ mul_comm a b
      genDeg := AddMonoidHom.id ℝ }
  let hFal4 : ℝ :=
    colmezFaltingsHeight quadGaloisAction quadCmType
      (imagQuadSpectrum (-4) isImagQuadDisc_neg_four.1.ne_zero)
  let Z : ℕ → ArithmeticDivisor ℝ ℝ := fun _ ↦ ⟨hFal4, 0⟩
  let Y : ArithmeticDivisor ℝ ℝ := ⟨1, 1⟩
  let S_fin : Finset ℕ := {2, 3}
  let q : ℚ := 2 / 3
  let prinD : ArithmeticDivisor ℝ ℝ :=
    ⟨∑ p ∈ S_fin, -Real.log (ratPadicAbs q p), -Real.log |(q : ℝ)|⟩
  have hY0 : cmCycleArithPairing P Z Y 0 =
      -Real.log (Real.Gamma (1 / 4) ^ 2 / Real.sqrt (2 * Real.pi)) := by
    have h1 : cmCycleArithPairing P Z Y 0 = hFal4 := by
      change hFal4 * 1 + 0 * 1 = hFal4
      ring
    rw [h1]
    exact realization_g1_elliptic_cm_curves.2.1
  have hq_ne : q ≠ 0 := by norm_num [q]
  have hSpos : ∀ p ∈ S_fin, 0 < p := by decide
  have hnum : q.num.natAbs.factorization.support ⊆ S_fin := by
    intro p hp
    have h2 : q.num.natAbs = 2 := by norm_num [q]
    rw [h2, Nat.support_factorization, Nat.prime_two.primeFactors] at hp
    simp only [Finset.mem_singleton] at hp
    subst hp
    decide
  have hden : q.den.factorization.support ⊆ S_fin := by
    intro p hp
    have h3 : q.den = 3 := by norm_num [q]
    rw [h3, Nat.support_factorization, Nat.prime_three.primeFactors] at hp
    simp only [Finset.mem_singleton] at hp
    subst hp
    decide
  have hprod : (∏ p ∈ S_fin, ratPadicAbs q p) * (∏ _u ∈ ({()} : Finset Unit), |(q : ℝ)|) = 1 := by
    simpa using rat_productFormula_prod_eq_one hq_ne hSpos hnum hden
  have hinv := cmCycleArithPairing_add_principal P Z Y prinD 0 S_fin {()}
    (ratPadicAbs q) (fun _ ↦ |(q : ℝ)|)
    (fun p hp ↦ zpow_pos (Nat.cast_pos.mpr (hSpos p hp)) _)
    (fun _ _ ↦ abs_pos.mpr (Rat.cast_ne_zero.mpr hq_ne))
    (by change (∑ p ∈ S_fin, -Real.log (ratPadicAbs q p)) * 1 = _; rw [mul_one])
    (by change (-Real.log |(q : ℝ)|) * 1 = ∑ _u ∈ ({()} : Finset Unit), -Real.log |(q : ℝ)|
        simp)
    hprod
  exact ⟨P, Z, Y, prinD, hY0, hinv⟩

end ConcreteWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.CMCycleIntersection
