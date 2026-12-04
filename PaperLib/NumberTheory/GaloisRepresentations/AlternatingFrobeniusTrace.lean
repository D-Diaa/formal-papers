/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
public import PaperLib.NumberTheory.GaloisRepresentations.PelPointOrbital
public import PaperLib.NumberTheory.GaloisRepresentations.PelShimura.GrothendieckFujiwaraTrace
public import PaperLib.NumberTheory.GaloisRepresentations.PelShimura.PolarizedSatakeMultiplicity

import PaperLib.LinearAlgebra.Matrix.Diagonalizable.SimultaneousSimilarity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Algebraic Trace Stabilization, Vandermonde Trace Rigidity, and Middle-Degree Galois Pairing

This module develops the elementary finite-sum, Fourier-averaging, linear-algebraic Vandermonde,
and polarized conjugate-self-dual pairing identities connecting graded Hecke–Frobenius cohomology
traces with character-filtered PEL point-count expressions and discrete Satake spectra. All results
are proved under standard Lean axioms.

1. **Degree-`r` invariance and finite Fourier-averaging corollaries**:
   simultaneous adelic-crystalline gauge invariance and Hecke cocenter vanishing on degree-`r`
   Frobenius-iterated PEL orbital sums (`kottwitzPelPointTrace_atDegreeWithTest_gauge_invariant`,
   `kappaEndoscopicOrbitalSum_atDegreeWithTest_gauge_invariant`,
   `kottwitzPelPointTrace_atDegreeWithTest_heckeCommutator_eq_zero`), basis-change and gauge
   compatibility (`alternatingHeckeFrobTrace_conj_eq_kottwitzPelPointTrace_gauge`), and elementary
   Fourier-averaging spectral expansions given assumed comparison and mode-stabilization
   equations (`alternatingHeckeFrobTrace_eq_endoscopic_satakeSum`,
   `alternatingHeckeFrobTrace_eq_dominant_add_elliptic_satakeSum`).
2. **Middle-degree sign cancellation and idempotent isolation corollaries**:
   cancelling `(-1)^d * (-1)^d = 1` over arbitrary commutative rings under `C.IsMiddleConcentrated`
   (`degreeHeckeFrobTrace_middle_eq_of_alternating_eq`), and specializing with Satake spectral
   sums and away-from-`p` Hecke idempotents (`middleCohomologyTrace_eq_satakeSpectralSum`,
   `middleCohomologyTrace_eq_multiplicity_mul_satake`, `middleHeckeRank_eq_multiplicity_mul_dim`,
   `satakePowerTrace_eq_middleCohomologyTrace_div`).
3. **Basis-free Vandermonde trace rigidity and middle-degree Galois pairing**:
   Horn–Johnson simultaneous diagonalization combined with fiberwise Vandermonde power-sum
   uniqueness to extend high-power trace identities (`r ≥ r₀`) for commuting diagonalizable
   matrices and finite-dimensional linear endomorphisms to all `r : ℕ`
   (`trace_mul_pow_eq_of_high_power_comm_diagonalizable`,
   `linearMap_trace_mul_pow_eq_of_high_power_comm_diagonalizable`), scalar operator rigidity under
   characteristic-polynomial matching (`eq_smul_one_of_high_power_trace_comm_diagonalizable`),
   basis-free Fujiwara extension on middle cohomology
   (`middleTrace_eq_for_all_degrees_of_high_power_stabilization`,
   `middleHeckeOp_eq_smul_one_of_high_power_stabilization`), and polarized conjugate-self-dual
   trace, Poincaré contragredient, characteristic polynomial, and determinant pairings
   (`middleCohomologyTrace_polarized_duality`,
   `middleCohomologyTrace_polarized_poincare_compat`, `middleGaloisCharpoly_polarized_eq`).

## Main results

Inside `namespace PaperLib.NumberTheory.GaloisRepresentations`:

* `kottwitzPelPointTrace_atDegreeWithTest_gauge_invariant`
* `kappaEndoscopicOrbitalSum_atDegreeWithTest_gauge_invariant`
* `kottwitzPelPointTrace_atDegreeWithTest_heckeCommutator_eq_zero`
* `alternatingHeckeFrobTrace_conj_eq_kottwitzPelPointTrace_gauge`
* `alternatingHeckeFrobTrace_eq_endoscopic_satakeSum`
* `alternatingHeckeFrobTrace_eq_dominant_add_elliptic_satakeSum`
* `degreeHeckeFrobTrace_middle_eq_of_alternating_eq`
* `middleCohomologyTrace_eq_satakeSpectralSum`
* `middleCohomologyTrace_eq_multiplicity_mul_satake`
* `middleHeckeRank_eq_multiplicity_mul_dim`
* `satakePowerTrace_eq_middleCohomologyTrace_div`
* `trace_mul_pow_eq_of_high_power_comm_diagonalizable`
* `linearMap_trace_mul_pow_eq_of_high_power_comm_diagonalizable`
* `eq_smul_one_of_high_power_trace_comm_diagonalizable`
* `middleTrace_eq_for_all_degrees_of_high_power_stabilization`
* `middleHeckeOp_eq_smul_one_of_high_power_stabilization`
* `middleCohomologyTrace_polarized_duality`
* `middleCohomologyTrace_polarized_poincare_compat`
* `middleGaloisCharpoly_polarized_eq`

## References

* R. E. Kottwitz (1992), *Points on some Shimura varieties over finite fields*,
  J. Amer. Math. Soc. **5**, 373–444, doi:10.1090/S0894-0347-1992-1124982-1.
* S. W. Shin (2011), *Galois representations arising from some compact Shimura varieties*,
  Ann. of Math. (2) **173**, 1645–1741, doi:10.4007/annals.2011.173.3.9.
* K. Fujiwara (1997), *Rigid geometry, Lefschetz-Verdier trace formula and Deligne's conjecture*,
  Invent. Math. **127**, 489–530, doi:10.1007/s002220050129.
* J. Arthur and L. Clozel (1989), *Simple Algebras, Base Change, and the Advanced Theory of the
  Trace Formula*, Annals of Mathematics Studies, vol. 120, Princeton University Press,
  doi:10.1515/9781400882403.
* J. S. Milne (1980), *Étale Cohomology*, Princeton Mathematical Series, vol. 33,
  Princeton University Press, doi:10.1515/9781400883981.
* R. A. Horn and C. R. Johnson (2012), *Matrix Analysis*, 2nd ed., Cambridge University Press,
  doi:10.1017/CBO9781139020411.
-/

namespace PaperLib.NumberTheory.GaloisRepresentations

open _root_.NumberTheory.KottwitzShinTrace PaperLib.Matrix
open scoped _root_.Matrix

/-! ### 1. Degree-`r` Invariance and Finite Fourier-Averaging Corollaries -/

private lemma neg_one_pow_mul_self {E : Type*} [CommRing E] (d : ℕ) :
    (-1 : E) ^ d * (-1 : E) ^ d = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma eq_of_neg_one_pow_mul_eq {E : Type*} [CommRing E] {d : ℕ} {x y : E}
    (h : (-1 : E) ^ d * x = (-1 : E) ^ d * y) : x = y := by
  calc
    x = ((-1 : E) ^ d * (-1 : E) ^ d) * x := by
      rw [neg_one_pow_mul_self d, one_mul]
    _ = (-1 : E) ^ d * ((-1 : E) ^ d * x) := by
      rw [mul_assoc]
    _ = (-1 : E) ^ d * ((-1 : E) ^ d * y) := by
      rw [h]
    _ = y := by
      rw [← mul_assoc, neg_one_pow_mul_self d, one_mul]

/-- Simultaneous adelic-crystalline gauge invariance of the degree-`r` Frobenius-iterated PEL
point-count trace under an arbitrary degree-`r` twisted test function `φ` at `p`. -/
public theorem kottwitzPelPointTrace_atDegreeWithTest_gauge_invariant
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) [NeZero m] (ζ : ℂ) (P : PelOrbitalFactor G H) {ι : Type*}
    (s : Finset ι) (fam : ι → PelKottwitzTripleEntry R L G H n m)
    (hMat : ι → (Matrix (Fin n) (Fin n) R)ˣ) (gMat : ι → (Matrix (Fin n) (Fin n) L)ˣ)
    (hGrp : ι → G) (gGrp : ι → H) (r : ℕ) (φ : H → ℂ) :
    kottwitzPelPointTrace m ζ (P.atDegreeWithTest r φ) s
      (fun i ↦ ((fam i).gaugeTransform P.sigmaAtP (hMat i) (gMat i) (hGrp i) (gGrp i)).frobIterate
        P.sigmaAtP r) =
      kottwitzPelPointTrace m ζ (P.atDegreeWithTest r φ) s
        (fun i ↦ (fam i).frobIterate P.sigmaAtP r) := by
  have hfun :
      (fun i ↦ ((fam i).gaugeTransform P.sigmaAtP (hMat i) (gMat i) (hGrp i) (gGrp i)).frobIterate
        P.sigmaAtP r) =
      (fun i ↦ ((fam i).frobIterate P.sigmaAtP r).gaugeTransform
        (P.atDegreeWithTest r φ).sigmaAtP (hMat i) (gMat i) (hGrp i) (gGrp i)) := by
    funext i
    exact (fam i).frobIterate_gaugeTransform P (hMat i) (gMat i) (hGrp i) (gGrp i) r
  rw [hfun]
  exact kottwitzPelPointTrace_gauge_invariant m ζ (P.atDegreeWithTest r φ) s
    (fun i ↦ (fam i).frobIterate P.sigmaAtP r) hMat gMat hGrp gGrp

/-- Simultaneous adelic-crystalline gauge invariance of every endoscopic `κ`-orbital mode `k` at
Frobenius iterate `r` with degree-`r` twisted test function `φ` at `p`. -/
public theorem kappaEndoscopicOrbitalSum_atDegreeWithTest_gauge_invariant
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) (ζ : ℂ) (P : PelOrbitalFactor G H) {ι : Type*}
    (s : Finset ι) (fam : ι → PelKottwitzTripleEntry R L G H n m)
    (hMat : ι → (Matrix (Fin n) (Fin n) R)ˣ) (gMat : ι → (Matrix (Fin n) (Fin n) L)ˣ)
    (hGrp : ι → G) (gGrp : ι → H) (r : ℕ) (φ : H → ℂ) (k : ZMod m) :
    kappaEndoscopicOrbitalSum m ζ (P.atDegreeWithTest r φ) s
      (fun i ↦ ((fam i).gaugeTransform P.sigmaAtP (hMat i) (gMat i) (hGrp i) (gGrp i)).frobIterate
        P.sigmaAtP r) k =
      kappaEndoscopicOrbitalSum m ζ (P.atDegreeWithTest r φ) s
        (fun i ↦ (fam i).frobIterate P.sigmaAtP r) k := by
  have hfun :
      (fun i ↦ ((fam i).gaugeTransform P.sigmaAtP (hMat i) (gMat i) (hGrp i) (gGrp i)).frobIterate
        P.sigmaAtP r) =
      (fun i ↦ ((fam i).frobIterate P.sigmaAtP r).gaugeTransform
        (P.atDegreeWithTest r φ).sigmaAtP (hMat i) (gMat i) (hGrp i) (gGrp i)) := by
    funext i
    exact (fam i).frobIterate_gaugeTransform P (hMat i) (gMat i) (hGrp i) (gGrp i) r
  rw [hfun]
  exact kappaEndoscopicOrbitalSum_gauge_invariant m ζ (P.atDegreeWithTest r φ) s
    (fun i ↦ (fam i).frobIterate P.sigmaAtP r) hMat gMat hGrp gGrp k

/-- Away-from-`p` Hecke cocenter vanishing on the degree-`r` Frobenius-iterated PEL point-count
trace: replacing `P.heckeAwayP` by any convolution commutator `heckeConv f₁ f₂ - heckeConv f₂ f₁`
yields `0`. -/
public theorem kottwitzPelPointTrace_atDegreeWithTest_heckeCommutator_eq_zero
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) [NeZero m] (ζ : ℂ) (P : PelOrbitalFactor G H)
    (f₁ f₂ : G → ℂ) {ι : Type*} (s : Finset ι)
    (fam : ι → PelKottwitzTripleEntry R L G H n m) (r : ℕ) (φ : H → ℂ) :
    kottwitzPelPointTrace m ζ
      (({ P with heckeAwayP := heckeConv f₁ f₂ - heckeConv f₂ f₁ }).atDegreeWithTest r φ) s
      (fun i ↦ (fam i).frobIterate P.sigmaAtP r) = 0 := by
  have hFactor :
      ({ P with heckeAwayP := heckeConv f₁ f₂ - heckeConv f₂ f₁ }).atDegreeWithTest r φ =
        { P.atDegreeWithTest r φ with heckeAwayP := heckeConv f₁ f₂ - heckeConv f₂ f₁ } := by
    cases P
    rfl
  rw [hFactor]
  exact kottwitzPelPointTrace_heckeCommutator_eq_zero m ζ (P.atDegreeWithTest r φ) f₁ f₂ s
    (fun i ↦ (fam i).frobIterate P.sigmaAtP r)

/-- Simultaneous cohomological basis-change and adelic-crystalline gauge compatibility: given an
assumed trace comparison identity `hLef` at degree `r` with twisted test function `φ`, conjugating
`C` by `B` matches gauge-transforming the Frobenius-iterated triple family `fam`. -/
public theorem alternatingHeckeFrobTrace_conj_eq_kottwitzPelPointTrace_gauge
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {d n : ℕ} (C : GradedCohomologyRep ℂ d)
    (m : ℕ) [NeZero m] (ζ : ℂ) (P : PelOrbitalFactor G H) (φ : H → ℂ)
    {ι : Type*} (s : Finset ι) (fam : ι → PelKottwitzTripleEntry R L G H n m) (r : ℕ)
    (B : ∀ q : Fin (2 * d + 1), (Matrix (Fin (C.rankAt q)) (Fin (C.rankAt q)) ℂ)ˣ)
    (hMat : ι → (Matrix (Fin n) (Fin n) R)ˣ) (gMat : ι → (Matrix (Fin n) (Fin n) L)ˣ)
    (hGrp : ι → G) (gGrp : ι → H)
    (hLef :
      alternatingHeckeFrobTrace C r =
        kottwitzPelPointTrace m ζ (P.atDegreeWithTest r φ) s
          (fun i ↦ (fam i).frobIterate P.sigmaAtP r)) :
    alternatingHeckeFrobTrace (C.conj B) r =
      kottwitzPelPointTrace m ζ (P.atDegreeWithTest r φ) s
        (fun i ↦
          ((fam i).gaugeTransform P.sigmaAtP (hMat i) (gMat i) (hGrp i) (gGrp i)).frobIterate
            P.sigmaAtP r) := by
  rw [alternatingHeckeFrobTrace_conj C B r, hLef,
    kottwitzPelPointTrace_atDegreeWithTest_gauge_invariant m ζ P s fam hMat gMat hGrp gGrp r φ]

/-- Elementary Fourier-averaging corollary: given an assumed trace comparison identity `hLef`
equating `alternatingHeckeFrobTrace C r` with `kottwitzPelPointTrace` and assumed mode
stabilization equations `hStab` for each `k : ZMod m`, finite Fourier averaging over `ZMod m`
expresses `alternatingHeckeFrobTrace C r` as
`(-1)^d * (m : ℂ)⁻¹ * ∑ k, transferSign k * satakeSpectralSum (specAtMode k) r`. -/
public theorem alternatingHeckeFrobTrace_eq_endoscopic_satakeSum
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {d n kSpec : ℕ} (C : GradedCohomologyRep ℂ d)
    (m : ℕ) [NeZero m] (ζ : ℂ) (P : PelOrbitalFactor G H) (phiAtR : ℕ → H → ℂ)
    {ι : Type*} (s : Finset ι) (fam : ι → PelKottwitzTripleEntry R L G H n m)
    (transferSign : ZMod m → ℂ)
    (specAtMode : ZMod m → Fin kSpec → DiscreteSpectralConstituent ℂ n) (r : ℕ)
    (hLef :
      alternatingHeckeFrobTrace C r =
        kottwitzPelPointTrace m ζ (P.atDegreeWithTest r (phiAtR r)) s
          (fun i ↦ (fam i).frobIterate P.sigmaAtP r))
    (hStab : ∀ k : ZMod m,
      kappaEndoscopicOrbitalSum m ζ (P.atDegreeWithTest r (phiAtR r)) s
        (fun i ↦ (fam i).frobIterate P.sigmaAtP r) k =
        (-1 : ℂ) ^ d * transferSign k * satakeSpectralSum (specAtMode k) r) :
    alternatingHeckeFrobTrace C r =
      (-1 : ℂ) ^ d * (m : ℂ)⁻¹ *
        ∑ k : ZMod m, transferSign k * satakeSpectralSum (specAtMode k) r := by
  rw [hLef, kottwitzPelPointTrace_eq_endoscopic_sum]
  have hSum :
      (∑ k : ZMod m,
        kappaEndoscopicOrbitalSum m ζ (P.atDegreeWithTest r (phiAtR r)) s
          (fun i ↦ (fam i).frobIterate P.sigmaAtP r) k) =
        (-1 : ℂ) ^ d *
          ∑ k : ZMod m, transferSign k * satakeSpectralSum (specAtMode k) r := by
    calc
      (∑ k : ZMod m,
        kappaEndoscopicOrbitalSum m ζ (P.atDegreeWithTest r (phiAtR r)) s
          (fun i ↦ (fam i).frobIterate P.sigmaAtP r) k)
        = ∑ k : ZMod m,
            (-1 : ℂ) ^ d * (transferSign k * satakeSpectralSum (specAtMode k) r) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hStab k, mul_assoc]
      _ = (-1 : ℂ) ^ d *
            ∑ k : ZMod m, transferSign k * satakeSpectralSum (specAtMode k) r := by
              rw [← Finset.mul_sum]
  rw [hSum]
  ring

/-- Elementary finite-sum splitting corollary: under the assumed comparison and mode-stabilization
identities `hLef` and `hStab` together with `transferSign 0 = 1`, splitting the sum over `ZMod m`
at `k = 0` separates the `k = 0` term from the `k ≠ 0` terms. -/
public theorem alternatingHeckeFrobTrace_eq_dominant_add_elliptic_satakeSum
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {d n kSpec : ℕ} (C : GradedCohomologyRep ℂ d)
    (m : ℕ) [NeZero m] (ζ : ℂ) (P : PelOrbitalFactor G H) (phiAtR : ℕ → H → ℂ)
    {ι : Type*} (s : Finset ι) (fam : ι → PelKottwitzTripleEntry R L G H n m)
    (transferSign : ZMod m → ℂ) (hSignZero : transferSign 0 = 1)
    (specAtMode : ZMod m → Fin kSpec → DiscreteSpectralConstituent ℂ n) (r : ℕ)
    (hLef :
      alternatingHeckeFrobTrace C r =
        kottwitzPelPointTrace m ζ (P.atDegreeWithTest r (phiAtR r)) s
          (fun i ↦ (fam i).frobIterate P.sigmaAtP r))
    (hStab : ∀ k : ZMod m,
      kappaEndoscopicOrbitalSum m ζ (P.atDegreeWithTest r (phiAtR r)) s
        (fun i ↦ (fam i).frobIterate P.sigmaAtP r) k =
        (-1 : ℂ) ^ d * transferSign k * satakeSpectralSum (specAtMode k) r) :
    alternatingHeckeFrobTrace C r =
      (-1 : ℂ) ^ d * (m : ℂ)⁻¹ * satakeSpectralSum (specAtMode 0) r +
        (-1 : ℂ) ^ d * (m : ℂ)⁻¹ *
          ∑ k ∈ Finset.univ.filter (· ≠ (0 : ZMod m)),
            transferSign k * satakeSpectralSum (specAtMode k) r := by
  have hMain := alternatingHeckeFrobTrace_eq_endoscopic_satakeSum C m ζ P phiAtR s fam
    transferSign specAtMode r hLef hStab
  rw [hMain]
  have hSplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (ZMod m)) (fun k : ZMod m ↦ k = 0)
    (fun k : ZMod m ↦ transferSign k * satakeSpectralSum (specAtMode k) r)
  have hZero :
      (∑ k ∈ Finset.univ.filter (fun k : ZMod m ↦ k = 0),
        transferSign k * satakeSpectralSum (specAtMode k) r) =
        satakeSpectralSum (specAtMode 0) r := by
    rw [Finset.sum_eq_single 0]
    · rw [hSignZero, one_mul]
    · intro k hk hne
      exact False.elim (hne (Finset.mem_filter.mp hk).right)
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩))
  rw [← hSplit, hZero, mul_add]

/-! ### 2. Middle-Degree Sign Cancellation and Idempotent Isolation Corollaries -/

/-- Sign-cancellation lemma over an arbitrary commutative ring `E`: when `C` is
middle-concentrated (`C.IsMiddleConcentrated`) and `alternatingHeckeFrobTrace C r` equals
`(-1)^d * x`, multiplying by `(-1)^d` (`(-1)^d * (-1)^d = 1`) isolates
`degreeHeckeFrobTrace C (middleIndex d) r = x`. -/
public theorem degreeHeckeFrobTrace_middle_eq_of_alternating_eq
    {E : Type*} [CommRing E] {d : ℕ}
    (C : GradedCohomologyRep E d) (hMid : C.IsMiddleConcentrated) (r : ℕ) (x : E)
    (hAlt : alternatingHeckeFrobTrace C r = (-1 : E) ^ d * x) :
    degreeHeckeFrobTrace C (middleIndex d) r = x := by
  have hSigned :
      (-1 : E) ^ d * degreeHeckeFrobTrace C (middleIndex d) r = (-1 : E) ^ d * x := by
    rw [← alternatingHeckeFrobTrace_eq_middle C hMid r, hAlt]
  exact eq_of_neg_one_pow_mul_eq hSigned

/-- Sign-cancellation corollary for discrete Satake spectral sums: given `C.IsMiddleConcentrated`
and an assumed trace identity `alternatingHeckeFrobTrace C r = (-1)^d * satakeSpectralSum spec r`,
cancelling `(-1)^d * (-1)^d = 1` yields
`degreeHeckeFrobTrace C (middleIndex d) r = satakeSpectralSum spec r`. -/
public theorem middleCohomologyTrace_eq_satakeSpectralSum
    {E : Type*} [Field E] {d n k : ℕ}
    (C : GradedCohomologyRep E d) (hMid : C.IsMiddleConcentrated)
    (spec : Fin k → DiscreteSpectralConstituent E n) (r : ℕ)
    (hAlt : alternatingHeckeFrobTrace C r = (-1 : E) ^ d * satakeSpectralSum spec r) :
    degreeHeckeFrobTrace C (middleIndex d) r = satakeSpectralSum spec r :=
  degreeHeckeFrobTrace_middle_eq_of_alternating_eq C hMid r (satakeSpectralSum spec r) hAlt

/-- Sign-cancellation and idempotent-isolation corollary: given `C.IsMiddleConcentrated`, an
assumed trace identity `hAlt`, and an away-from-`p` Hecke idempotent isolating constituent `j₀`,
the middle cohomology trace equals
`((spec j₀).multiplicity : E) * (spec j₀).satakeParam.satakePowerTrace r`. -/
public theorem middleCohomologyTrace_eq_multiplicity_mul_satake
    {E : Type*} [Field E] {d n k : ℕ}
    (C : GradedCohomologyRep E d) (hMid : C.IsMiddleConcentrated)
    (spec : Fin k → DiscreteSpectralConstituent E n) (j₀ : Fin k)
    (hj₀ : (spec j₀).heckeAwayTrace = 1)
    (hOther : ∀ j : Fin k, j ≠ j₀ → (spec j).heckeAwayTrace = 0) (r : ℕ)
    (hAlt : alternatingHeckeFrobTrace C r = (-1 : E) ^ d * satakeSpectralSum spec r) :
    degreeHeckeFrobTrace C (middleIndex d) r =
      ((spec j₀).multiplicity : E) * (spec j₀).satakeParam.satakePowerTrace r := by
  rw [middleCohomologyTrace_eq_satakeSpectralSum C hMid spec r hAlt,
    satakeSpectralSum_eq_single_of_idempotent spec j₀ hj₀ hOther r]

/-- Degree-zero specialization and idempotent-isolation corollary: over a characteristic-zero field
`E`, given `C.IsMiddleConcentrated`, idempotent isolation onto `j₀`, `0 < (spec j₀).multiplicity`,
`0 < n`, and `hAltZero` at `r = 0`, `(C.heckeOp (middleIndex d)).trace` equals
`((spec j₀).multiplicity * n : E)` and is nonzero. -/
public theorem middleHeckeRank_eq_multiplicity_mul_dim
    {E : Type*} [Field E] [CharZero E] {d n k : ℕ}
    (C : GradedCohomologyRep E d) (hMid : C.IsMiddleConcentrated)
    (spec : Fin k → DiscreteSpectralConstituent E n) (j₀ : Fin k)
    (hj₀ : (spec j₀).heckeAwayTrace = 1)
    (hOther : ∀ j : Fin k, j ≠ j₀ → (spec j).heckeAwayTrace = 0)
    (hm : 0 < (spec j₀).multiplicity) (hn : 0 < n)
    (hAltZero : alternatingHeckeFrobTrace C 0 = (-1 : E) ^ d * satakeSpectralSum spec 0) :
    (C.heckeOp (middleIndex d)).trace = ((spec j₀).multiplicity * n : E) ∧
      (C.heckeOp (middleIndex d)).trace ≠ 0 := by
  have hZero :
      (C.heckeOp (middleIndex d)).trace = satakeSpectralSum spec 0 := by
    rw [← degreeHeckeFrobTrace_zero C (middleIndex d),
      middleCohomologyTrace_eq_satakeSpectralSum C hMid spec 0 hAltZero]
  refine ⟨?_, ?_⟩
  · rw [hZero, satakeSpectralSum_zero_of_idempotent spec j₀ hj₀ hOther]
  · rw [hZero]
    exact satakeSpectralSum_zero_ne_zero_of_idempotent spec j₀ hj₀ hOther hm hn

/-- Normalized Satake trace recovery corollary: over a characteristic-zero field `E`, given
`C.IsMiddleConcentrated`, idempotent isolation onto `j₀` with `0 < (spec j₀).multiplicity`, and
`hAlt`, dividing `degreeHeckeFrobTrace C (middleIndex d) r` by `((spec j₀).multiplicity : E)`
recovers `(spec j₀).satakeParam.satakePowerTrace r`. -/
public theorem satakePowerTrace_eq_middleCohomologyTrace_div
    {E : Type*} [Field E] [CharZero E] {d n k : ℕ}
    (C : GradedCohomologyRep E d) (hMid : C.IsMiddleConcentrated)
    (spec : Fin k → DiscreteSpectralConstituent E n) (j₀ : Fin k)
    (hj₀ : (spec j₀).heckeAwayTrace = 1)
    (hOther : ∀ j : Fin k, j ≠ j₀ → (spec j).heckeAwayTrace = 0)
    (hm : 0 < (spec j₀).multiplicity) (r : ℕ)
    (hAlt : alternatingHeckeFrobTrace C r = (-1 : E) ^ d * satakeSpectralSum spec r) :
    (spec j₀).satakeParam.satakePowerTrace r =
      degreeHeckeFrobTrace C (middleIndex d) r / ((spec j₀).multiplicity : E) := by
  rw [middleCohomologyTrace_eq_satakeSpectralSum C hMid spec r hAlt]
  exact satakePowerTrace_eq_div_of_idempotent spec j₀ hj₀ hOther hm r

/-! ### 3. Basis-Free Vandermonde Trace Rigidity and Middle-Degree Galois Pairing -/

private lemma unit_inv_conj_pow {E : Type*} [CommRing E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : (Matrix ι ι E)ˣ) (M : Matrix ι ι E) (r : ℕ) :
    ((↑P⁻¹ : Matrix ι ι E) * M * (P : Matrix ι ι E)) ^ r =
      (↑P⁻¹ : Matrix ι ι E) * M ^ r * (P : Matrix ι ι E) := by
  induction r with
  | zero =>
    simp only [pow_zero, mul_one, Units.inv_mul]
  | succ r ih =>
    rw [pow_succ, pow_succ, ih]
    calc
      ((↑P⁻¹ : Matrix ι ι E) * M ^ r * (P : Matrix ι ι E)) *
          ((↑P⁻¹ : Matrix ι ι E) * M * (P : Matrix ι ι E))
        = (↑P⁻¹ : Matrix ι ι E) * M ^ r *
            (((P : Matrix ι ι E) * (↑P⁻¹ : Matrix ι ι E)) * M * (P : Matrix ι ι E)) := by
          simp only [Matrix.mul_assoc]
      _ = (↑P⁻¹ : Matrix ι ι E) * (M ^ r * M) * (P : Matrix ι ι E) := by
          rw [Units.mul_inv, one_mul]
          simp only [Matrix.mul_assoc]

private lemma trace_unit_inv_conj {E : Type*} [CommRing E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : (Matrix ι ι E)ˣ) (M : Matrix ι ι E) :
    ((↑P⁻¹ : Matrix ι ι E) * M * (P : Matrix ι ι E)).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, one_mul]

private lemma det_unit_inv_conj {E : Type*} [CommRing E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : (Matrix ι ι E)ˣ) (M : Matrix ι ι E) :
    ((↑P⁻¹ : Matrix ι ι E) * M * (P : Matrix ι ι E)).det = M.det := by
  calc
    ((↑P⁻¹ : Matrix ι ι E) * M * (P : Matrix ι ι E)).det
      = (↑P⁻¹ : Matrix ι ι E).det * M.det * (P : Matrix ι ι E).det := by
        rw [Matrix.det_mul, Matrix.det_mul]
    _ = ((↑P⁻¹ : Matrix ι ι E).det * (P : Matrix ι ι E).det) * M.det := by
        ring
    _ = ((↑P⁻¹ : Matrix ι ι E) * (P : Matrix ι ι E)).det * M.det := by
        rw [← Matrix.det_mul]
    _ = M.det := by
        rw [Units.inv_mul, Matrix.det_one, one_mul]

private lemma charpoly_unit_inv_conj {E : Type*} [CommRing E] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (P : (Matrix ι ι E)ˣ) (M : Matrix ι ι E) :
    ((↑P⁻¹ : Matrix ι ι E) * M * (P : Matrix ι ι E)).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, one_mul]

private lemma trace_mul_pow_of_sim_diag {E : Type*} [CommRing E] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (T Φ : Matrix ι ι E) (P : (Matrix ι ι E)ˣ) (w β : ι → E)
    (hPT : (↑P⁻¹ : Matrix ι ι E) * T * (P : Matrix ι ι E) = Matrix.diagonal w)
    (hPΦ : (↑P⁻¹ : Matrix ι ι E) * Φ * (P : Matrix ι ι E) = Matrix.diagonal β) (r : ℕ) :
    (T * Φ ^ r).trace = ∑ u : ι, w u * (β u) ^ r := by
  rw [← trace_unit_inv_conj P (T * Φ ^ r)]
  have hProd :
      (↑P⁻¹ : Matrix ι ι E) * (T * Φ ^ r) * (P : Matrix ι ι E) =
        ((↑P⁻¹ : Matrix ι ι E) * T * (P : Matrix ι ι E)) *
          ((↑P⁻¹ : Matrix ι ι E) * Φ * (P : Matrix ι ι E)) ^ r := by
    rw [unit_inv_conj_pow]
    calc
      (↑P⁻¹ : Matrix ι ι E) * (T * Φ ^ r) * (P : Matrix ι ι E)
        = (↑P⁻¹ : Matrix ι ι E) * T *
            (((P : Matrix ι ι E) * (↑P⁻¹ : Matrix ι ι E)) * Φ ^ r * (P : Matrix ι ι E)) := by
          rw [Units.mul_inv, one_mul]
          simp only [Matrix.mul_assoc]
      _ = ((↑P⁻¹ : Matrix ι ι E) * T * (P : Matrix ι ι E)) *
            ((↑P⁻¹ : Matrix ι ι E) * Φ ^ r * (P : Matrix ι ι E)) := by
          simp only [Matrix.mul_assoc]
  rw [hProd, hPT, hPΦ, Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  rfl

private lemma powerSum_fiberwise_eq {E ι : Type*} [CommRing E] [DecidableEq E]
    [Fintype ι] (β : ι → E) (w : ι → E) (S : Finset E)
    (hMaps : ∀ u : ι, β u ∈ S) (r : ℕ) :
    (∑ u : ι, w u * (β u) ^ r) =
      ∑ x ∈ S, (∑ u ∈ (Finset.univ : Finset ι).filter (fun u ↦ β u = x), w u) * x ^ r := by
  have hFib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι)) (t := S)
    (g := β) (fun u _ ↦ hMaps u) (fun u ↦ w u * (β u) ^ r)
  rw [← hFib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [(Finset.mem_filter.mp hu).right]

private lemma powerSum_image_eq {E : Type*} [CommRing E] [DecidableEq E] {k : ℕ}
    (α a : Fin k → E) (hInj : Function.Injective α) (S : Finset E)
    (hSub : Finset.univ.image α ⊆ S) (r : ℕ) :
    let rhsW : E → E := fun y ↦ if h : ∃ j : Fin k, α j = y then a h.choose else 0
    (∑ j : Fin k, a j * (α j) ^ r) = ∑ x ∈ S, rhsW x * x ^ r := by
  classical
  intro rhsW
  have hZero : ∀ x ∈ S, x ∉ Finset.univ.image α → rhsW x * x ^ r = 0 := by
    intro x _ hx
    have hNo : ¬ ∃ j : Fin k, α j = x := by
      rintro ⟨j, hj⟩
      exact hx (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
    simp only [rhsW, dite_eq_right hNo, zero_mul]
  rw [← Finset.sum_subset hSub hZero,
    Finset.sum_image (fun j₁ _ j₂ _ h ↦ hInj h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hex : ∃ j' : Fin k, α j' = α j := ⟨j, rfl⟩
  have hch : hex.choose = j := hInj hex.choose_spec
  simp only [rhsW, dite_eq_left hex, hch]

private lemma fiber_weights_eq_of_high_power {E : Type*} [Field E] [DecidableEq E]
    {ι : Type*} [Fintype ι] {k : ℕ} (β w : ι → E) (α a : Fin k → E)
    (hβNe : ∀ u : ι, β u ≠ 0) (hαInj : Function.Injective α) (hαNe : ∀ j : Fin k, α j ≠ 0)
    (r₀ : ℕ)
    (hHigh : ∀ r : ℕ, r₀ ≤ r → ∑ u : ι, w u * (β u) ^ r = ∑ j : Fin k, a j * (α j) ^ r) :
    ∀ x ∈ Finset.univ.image β ∪ Finset.univ.image α,
      (∑ u ∈ (Finset.univ : Finset ι).filter (fun u ↦ β u = x), w u) =
        if h : ∃ j : Fin k, α j = x then a h.choose else 0 := by
  classical
  intro x hx
  let S : Finset E := Finset.univ.image β ∪ Finset.univ.image α
  have hMapsβ : ∀ u : ι, β u ∈ S := fun u ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem β (Finset.mem_univ u))
  have hSubα : Finset.univ.image α ⊆ S := Finset.subset_union_right
  have hSNe : ∀ y ∈ S, y ≠ 0 := by
    intro y hy
    rcases Finset.mem_union.mp hy with hyβ | hyα
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hyβ
      exact hβNe u
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyα
      exact hαNe j
  let eS : Fin S.card ≃ S := (S.equivFin).symm
  let γ : Fin S.card → E := fun t ↦ (eS t).val
  let lhsW : E → E := fun y ↦ ∑ u ∈ (Finset.univ : Finset ι).filter (fun u ↦ β u = y), w u
  let rhsW : E → E := fun y ↦ if h : ∃ j : Fin k, α j = y then a h.choose else 0
  have hγInj : Function.Injective γ := Subtype.coe_injective.comp eS.injective
  have hγNe : ∀ t : Fin S.card, γ t ≠ 0 := fun t ↦ hSNe (eS t).val (eS t).property
  have hAsymp : ∀ r : ℕ, r₀ ≤ r →
      ∑ t : Fin S.card, lhsW (γ t) * (γ t) ^ r =
        ∑ t : Fin S.card, rhsW (γ t) * (γ t) ^ r := by
    intro r hr
    have hL : (∑ t : Fin S.card, lhsW (γ t) * (γ t) ^ r) = ∑ u : ι, w u * (β u) ^ r := by
      calc
        (∑ t : Fin S.card, lhsW (γ t) * (γ t) ^ r)
          = ∑ y : S, lhsW y.val * y.val ^ r :=
              Equiv.sum_comp eS (fun y : S ↦ lhsW y.val * y.val ^ r)
        _ = ∑ y ∈ S, lhsW y * y ^ r := Finset.sum_coe_sort S (fun y ↦ lhsW y * y ^ r)
        _ = ∑ u : ι, w u * (β u) ^ r := (powerSum_fiberwise_eq β w S hMapsβ r).symm
    have hR : (∑ t : Fin S.card, rhsW (γ t) * (γ t) ^ r) = ∑ j : Fin k, a j * (α j) ^ r := by
      calc
        (∑ t : Fin S.card, rhsW (γ t) * (γ t) ^ r)
          = ∑ y : S, rhsW y.val * y.val ^ r :=
              Equiv.sum_comp eS (fun y : S ↦ rhsW y.val * y.val ^ r)
        _ = ∑ y ∈ S, rhsW y * y ^ r := Finset.sum_coe_sort S (fun y ↦ rhsW y * y ^ r)
        _ = ∑ j : Fin k, a j * (α j) ^ r := (powerSum_image_eq α a hαInj S hSubα r).symm
    rw [hL, hR, hHigh r hr]
  have hEqFun := powerSum_weights_unique hγInj hγNe r₀ hAsymp
  have hAt : lhsW (γ (S.equivFin ⟨x, hx⟩)) = rhsW (γ (S.equivFin ⟨x, hx⟩)) :=
    congrFun hEqFun (S.equivFin ⟨x, hx⟩)
  simpa only [γ, eS, Equiv.symm_apply_apply] using hAt

private lemma finset_prod_X_sub_C_roots {E ι : Type*} [Field E] [Fintype ι] (β : ι → E) :
    (∏ u : ι, (Polynomial.X - Polynomial.C (β u))).roots = Finset.univ.val.map β := by
  have hProd :
      (∏ u : ι, (Polynomial.X - Polynomial.C (β u))) =
        ((Finset.univ.val.map β).map (fun x : E ↦ Polynomial.X - Polynomial.C x)).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [hProd]
  exact Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map β)

/-- High-power Vandermonde trace rigidity for commuting diagonalizable matrices: if `T` and `Φ`
are diagonalizable matrices over a field `E` with `T * Φ = Φ * T` and `Φ.det ≠ 0`, and if
`(T * Φ ^ r).trace` matches `∑ j, a j * (α j) ^ r` (for distinct nonzero `α`) for all `r ≥ r₀`,
then the trace equality holds for every `r : ℕ`. -/
public theorem trace_mul_pow_eq_of_high_power_comm_diagonalizable
    {E : Type*} [Field E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T Φ : Matrix ι ι E)
    (hT : PaperLib.Matrix.IsDiagonalizable T)
    (hΦ : PaperLib.Matrix.IsDiagonalizable Φ)
    (hComm : T * Φ = Φ * T)
    (hDet : Φ.det ≠ 0)
    {k : ℕ} {α : Fin k → E}
    (hInj : Function.Injective α)
    (hNe : ∀ j : Fin k, α j ≠ 0)
    (a : Fin k → E) (r₀ : ℕ)
    (hHigh : ∀ r : ℕ, r₀ ≤ r → (T * Φ ^ r).trace = ∑ j : Fin k, a j * (α j) ^ r) :
    ∀ r : ℕ, (T * Φ ^ r).trace = ∑ j : Fin k, a j * (α j) ^ r := by
  classical
  let M : Fin 2 → Matrix ι ι E := fun j ↦ if j = 0 then T else Φ
  have hSim : IsSimultaneouslyDiagonalizable M := by
    rw [isSimultaneouslyDiagonalizable_iff_forall_isDiagonalizable_and_commute]
    refine ⟨fun j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases j
      · exact hT
      · exact hΦ
    · fin_cases i <;> fin_cases j
      · rfl
      · exact hComm
      · exact hComm.symm
      · rfl
  rw [isSimultaneouslyDiagonalizable_iff] at hSim
  rcases hSim with ⟨P, d, hP⟩
  let w : ι → E := d 0
  let β : ι → E := d 1
  have hPT : (↑P⁻¹ : Matrix ι ι E) * T * (P : Matrix ι ι E) = Matrix.diagonal w := by
    simpa [M] using hP 0
  have hPΦ : (↑P⁻¹ : Matrix ι ι E) * Φ * (P : Matrix ι ι E) = Matrix.diagonal β := by
    simpa [M] using hP 1
  have hβNe : ∀ u : ι, β u ≠ 0 := by
    have hProdNe : (∏ u : ι, β u) ≠ 0 := by
      rw [← Matrix.det_diagonal, ← hPΦ, det_unit_inv_conj]
      exact hDet
    exact fun u ↦ Finset.prod_ne_zero_iff.mp hProdNe u (Finset.mem_univ u)
  let S : Finset E := Finset.univ.image β ∪ Finset.univ.image α
  have hMapsβ : ∀ u : ι, β u ∈ S := fun u ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem β (Finset.mem_univ u))
  have hSubα : Finset.univ.image α ⊆ S := Finset.subset_union_right
  have hHighSum : ∀ r : ℕ, r₀ ≤ r →
      ∑ u : ι, w u * (β u) ^ r = ∑ j : Fin k, a j * (α j) ^ r := by
    intro r hr
    rw [← trace_mul_pow_of_sim_diag T Φ P w β hPT hPΦ r]
    exact hHigh r hr
  have hFibEq := fiber_weights_eq_of_high_power β w α a hβNe hInj hNe r₀ hHighSum
  intro r
  rw [trace_mul_pow_of_sim_diag T Φ P w β hPT hPΦ r,
    powerSum_fiberwise_eq β w S hMapsβ r,
    powerSum_image_eq α a hInj S hSubα r]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [hFibEq x hx]

private lemma iSup_eigenspace_eq_top_conj {E V W : Type*} [Field E] [AddCommGroup V] [Module E V]
    [AddCommGroup W] [Module E W] (e : V ≃ₗ[E] W) (T : Module.End E V)
    (hT : (⨆ μ : E, T.eigenspace μ) = ⊤) :
    (⨆ μ : E, (e.conj T).eigenspace μ) = ⊤ := by
  have hMap : ∀ μ : E, (T.eigenspace μ).map e.toLinearMap = (e.conj T).eigenspace μ := by
    intro μ
    ext w
    simp only [Submodule.mem_map, Module.End.mem_eigenspace_iff, LinearEquiv.coe_coe,
      LinearEquiv.conj_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      rw [hv, map_smul]
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      have hw' : e (T (e.symm w)) = e (μ • e.symm w) := by
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul,
          LinearEquiv.apply_symm_apply] using hw
      exact e.injective hw'
  calc
    (⨆ μ : E, (e.conj T).eigenspace μ)
      = ⨆ μ : E, (T.eigenspace μ).map e.toLinearMap := by
        refine iSup_congr fun μ ↦ (hMap μ).symm
    _ = (⨆ μ : E, T.eigenspace μ).map e.toLinearMap := (Submodule.map_iSup _ _).symm
    _ = (⊤ : Submodule E V).map e.toLinearMap := by rw [hT]
    _ = ⊤ := by rw [Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]

/-- Basis-free linear-endomorphism version of high-power Vandermonde trace rigidity: if commuting
endomorphisms `T` and `Φ` of a finite-dimensional `E`-vector space `V` have spanning eigenspaces
and `Φ` is bijective, and if `LinearMap.trace E V (T * Φ ^ r)` matches `∑ j, a j * (α j) ^ r`
(for distinct nonzero `α`) for all `r ≥ r₀`, then the trace equality holds for every `r : ℕ`. -/
public theorem linearMap_trace_mul_pow_eq_of_high_power_comm_diagonalizable
    {E V : Type*} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (T Φ : Module.End E V)
    (hT : (⨆ μ : E, T.eigenspace μ) = ⊤)
    (hΦ : (⨆ μ : E, Φ.eigenspace μ) = ⊤)
    (hComm : T * Φ = Φ * T)
    (hBij : Function.Bijective Φ)
    {k : ℕ} {α : Fin k → E}
    (hInj : Function.Injective α)
    (hNe : ∀ j : Fin k, α j ≠ 0)
    (a : Fin k → E) (r₀ : ℕ)
    (hHigh : ∀ r : ℕ, r₀ ≤ r → LinearMap.trace E V (T * Φ ^ r) = ∑ j : Fin k, a j * (α j) ^ r) :
    ∀ r : ℕ, LinearMap.trace E V (T * Φ ^ r) = ∑ j : Fin k, a j * (α j) ^ r := by
  let b := Module.finBasis E V
  let e : Module.End E V ≃ₐ[E] Matrix (Fin (Module.finrank E V)) (Fin (Module.finrank E V)) E :=
    LinearMap.toMatrixAlgEquiv b
  let TM := e T
  let ΦM := e Φ
  have hConjLin : ∀ f : Module.End E V, (e f).mulVecLin = b.equivFun.conj f := by
    intro f
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    have hMatEq : e f = LinearMap.toMatrix b b f := by
      ext a c
      rw [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
    have hRep := congrFun (LinearMap.toMatrix_mulVec_repr b b f (b.equivFun.symm v)) i
    rw [← hMatEq, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply] at hRep
    simpa only [Matrix.mulVecLin_apply, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Module.Basis.equivFun_apply] using hRep
  have hTM : PaperLib.Matrix.IsDiagonalizable TM := by
    rw [isDiagonalizable_iff_iSup_eigenspace_eq_top, hConjLin T]
    exact iSup_eigenspace_eq_top_conj b.equivFun T hT
  have hΦM : PaperLib.Matrix.IsDiagonalizable ΦM := by
    rw [isDiagonalizable_iff_iSup_eigenspace_eq_top, hConjLin Φ]
    exact iSup_eigenspace_eq_top_conj b.equivFun Φ hΦ
  have hCommM : TM * ΦM = ΦM * TM := by
    dsimp [TM, ΦM]
    rw [← map_mul e, hComm, map_mul e]
  have hDetM : ΦM.det ≠ 0 := by
    let ΦEq : V ≃ₗ[E] V := LinearEquiv.ofBijective Φ hBij
    have hInv : e (ΦEq.symm.toLinearMap) * ΦM = 1 := by
      dsimp [ΦM]
      rw [← map_mul e]
      have hComp : ΦEq.symm.toLinearMap * Φ = 1 := by
        ext v
        exact ΦEq.symm_apply_apply v
      rw [hComp, map_one e]
    have hDetMul : (e (ΦEq.symm.toLinearMap)).det * ΦM.det = 1 := by
      rw [← Matrix.det_mul, hInv, Matrix.det_one]
    intro hZero
    rw [hZero, mul_zero] at hDetMul
    exact zero_ne_one hDetMul
  have hTraceEq : ∀ r : ℕ, LinearMap.trace E V (T * Φ ^ r) = (TM * ΦM ^ r).trace := by
    intro r
    have hMat : e (T * Φ ^ r) = TM * ΦM ^ r := by
      dsimp [TM, ΦM]
      rw [map_mul, map_pow]
    rw [← hMat, LinearMap.trace_eq_matrix_trace E b (T * Φ ^ r)]
    rfl
  have hHighM : ∀ r : ℕ, r₀ ≤ r → (TM * ΦM ^ r).trace = ∑ j : Fin k, a j * (α j) ^ r := by
    intro r hr
    rw [← hTraceEq r]
    exact hHigh r hr
  have hAll := trace_mul_pow_eq_of_high_power_comm_diagonalizable TM ΦM hTM hΦM hCommM hDetM
    hInj hNe a r₀ hHighM
  intro r
  rw [hTraceEq r]
  exact hAll r

/-- Scalar operator rigidity from high-power trace and characteristic-polynomial matching: if `T`
and `Φ` are commuting diagonalizable matrices over `E`, `Φ.charpoly` matches
`∏ j : Fin k, (Polynomial.X - Polynomial.C (α j))` for distinct nonzero `α`, and
`(T * Φ ^ r).trace = ∑ j, c * (α j) ^ r` for all `r ≥ r₀`, then `T = c • 1` and the trace identity
holds for all `r : ℕ`. -/
public theorem eq_smul_one_of_high_power_trace_comm_diagonalizable
    {E : Type*} [Field E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T Φ : Matrix ι ι E)
    (hT : PaperLib.Matrix.IsDiagonalizable T)
    (hΦ : PaperLib.Matrix.IsDiagonalizable Φ)
    (hComm : T * Φ = Φ * T)
    {k : ℕ} {α : Fin k → E}
    (hInj : Function.Injective α)
    (hNe : ∀ j : Fin k, α j ≠ 0)
    (hChar : Φ.charpoly = ∏ j : Fin k, (Polynomial.X - Polynomial.C (α j)))
    (c : E) (r₀ : ℕ)
    (hHigh : ∀ r : ℕ, r₀ ≤ r → (T * Φ ^ r).trace = ∑ j : Fin k, c * (α j) ^ r) :
    T = c • (1 : Matrix ι ι E) ∧ ∀ r : ℕ, (T * Φ ^ r).trace = ∑ j : Fin k, c * (α j) ^ r := by
  classical
  let M : Fin 2 → Matrix ι ι E := fun j ↦ if j = 0 then T else Φ
  have hSim : IsSimultaneouslyDiagonalizable M := by
    rw [isSimultaneouslyDiagonalizable_iff_forall_isDiagonalizable_and_commute]
    refine ⟨fun j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases j
      · exact hT
      · exact hΦ
    · fin_cases i <;> fin_cases j
      · rfl
      · exact hComm
      · exact hComm.symm
      · rfl
  rw [isSimultaneouslyDiagonalizable_iff] at hSim
  rcases hSim with ⟨P, d, hP⟩
  let w : ι → E := d 0
  let β : ι → E := d 1
  have hPT : (↑P⁻¹ : Matrix ι ι E) * T * (P : Matrix ι ι E) = Matrix.diagonal w := by
    simpa [M] using hP 0
  have hPΦ : (↑P⁻¹ : Matrix ι ι E) * Φ * (P : Matrix ι ι E) = Matrix.diagonal β := by
    simpa [M] using hP 1
  have hPolyEq :
      (∏ u : ι, (Polynomial.X - Polynomial.C (β u))) =
        ∏ j : Fin k, (Polynomial.X - Polynomial.C (α j)) := by
    rw [← Matrix.charpoly_diagonal, ← hPΦ, charpoly_unit_inv_conj, hChar]
  have hRoots : Finset.univ.val.map β = Finset.univ.val.map α := by
    rw [← finset_prod_X_sub_C_roots β, ← finset_prod_X_sub_C_roots α, hPolyEq]
  have hβMemα : ∀ u : ι, ∃ j : Fin k, α j = β u := by
    intro u
    have hu : β u ∈ Finset.univ.val.map α := by
      rw [← hRoots]
      exact Multiset.mem_map_of_mem β (Finset.mem_univ u)
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hu
    exact ⟨j, hj⟩
  have hβNe : ∀ u : ι, β u ≠ 0 := by
    intro u
    obtain ⟨j, hj⟩ := hβMemα u
    rw [← hj]
    exact hNe j
  have hβInj : Function.Injective β := by
    have hNodupα : (Finset.univ.val.map α).Nodup :=
      Finset.univ.nodup.map_on (fun x _ y _ h ↦ hInj h)
    have hNodupβ : (Finset.univ.val.map β).Nodup := by
      rw [hRoots]
      exact hNodupα
    exact fun x y hxy ↦
      (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mp hNodupβ x (Finset.mem_univ x) y
        (Finset.mem_univ y) hxy
  have hDetΦ : Φ.det ≠ 0 := by
    rw [← det_unit_inv_conj P Φ, hPΦ, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun u _ ↦ hβNe u
  have hHighSum : ∀ r : ℕ, r₀ ≤ r →
      ∑ u : ι, w u * (β u) ^ r = ∑ j : Fin k, c * (α j) ^ r := by
    intro r hr
    rw [← trace_mul_pow_of_sim_diag T Φ P w β hPT hPΦ r]
    exact hHigh r hr
  have hFibEq := fiber_weights_eq_of_high_power β w α (fun _ ↦ c) hβNe hInj hNe r₀ hHighSum
  have hwConst : w = fun _ ↦ c := by
    ext u
    have huMem : β u ∈ Finset.univ.image β ∪ Finset.univ.image α :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem β (Finset.mem_univ u))
    have hEq := hFibEq (β u) huMem
    have hFilterβ : (Finset.univ : Finset ι).filter (fun u' ↦ β u' = β u) = {u} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩,
        fun u' hu' ↦ hβInj (Finset.mem_filter.mp hu').right⟩
    obtain ⟨j₀, hj₀⟩ := hβMemα u
    rw [hFilterβ, Finset.sum_singleton, dite_eq_left ⟨j₀, hj₀⟩] at hEq
    exact hEq
  have hTConst : T = c • (1 : Matrix ι ι E) := by
    have hDiag : (↑P⁻¹ : Matrix ι ι E) * T * (P : Matrix ι ι E) = c • (1 : Matrix ι ι E) := by
      rw [hPT, hwConst, ← Matrix.smul_one_eq_diagonal]
    calc
      T = (P : Matrix ι ι E) * ((↑P⁻¹ : Matrix ι ι E) * T * (P : Matrix ι ι E)) *
            (↑P⁻¹ : Matrix ι ι E) := by
          simp only [Matrix.mul_assoc, Units.mul_inv, mul_one]
          rw [← Matrix.mul_assoc, Units.mul_inv, one_mul]
      _ = (P : Matrix ι ι E) * (c • (1 : Matrix ι ι E)) * (↑P⁻¹ : Matrix ι ι E) := by
          rw [hDiag]
      _ = c • (1 : Matrix ι ι E) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, Units.mul_inv]
  exact ⟨hTConst, trace_mul_pow_eq_of_high_power_comm_diagonalizable T Φ hT hΦ hComm hDetΦ
    hInj hNe (fun _ ↦ c) r₀ hHigh⟩

/-- Basis-free Fujiwara high-power stabilization on middle cohomology: if `C` is
middle-concentrated with diagonalizable middle Hecke and Frobenius operators and invertible
middle Frobenius (`(C.frobOp (middleIndex d)).det ≠ 0`), if `(spec j₀).satakeParam.alpha` is
injective under away-from-`p` Hecke isolation onto `j₀`, and if `alternatingHeckeFrobTrace C r`
agrees with `(-1)^d * satakeSpectralSum spec r` for `r ≥ r₀`, then both the middle-degree and
alternating trace identities extend to all `r : ℕ`. -/
public theorem middleTrace_eq_for_all_degrees_of_high_power_stabilization
    {E : Type*} [Field E] {d n k : ℕ}
    (C : GradedCohomologyRep E d) (hMid : C.IsMiddleConcentrated)
    (spec : Fin k → DiscreteSpectralConstituent E n) (j₀ : Fin k)
    (hj₀ : (spec j₀).heckeAwayTrace = 1)
    (hOther : ∀ j : Fin k, j ≠ j₀ → (spec j).heckeAwayTrace = 0)
    (hHeckeDiag : PaperLib.Matrix.IsDiagonalizable (C.heckeOp (middleIndex d)))
    (hFrobDiag : PaperLib.Matrix.IsDiagonalizable (C.frobOp (middleIndex d)))
    (hFrobDet : (C.frobOp (middleIndex d)).det ≠ 0)
    (hInj : Function.Injective (spec j₀).satakeParam.alpha)
    (r₀ : ℕ)
    (hHigh : ∀ r : ℕ, r₀ ≤ r →
      alternatingHeckeFrobTrace C r = (-1 : E) ^ d * satakeSpectralSum spec r) :
    (∀ r : ℕ,
      degreeHeckeFrobTrace C (middleIndex d) r =
        ((spec j₀).multiplicity : E) * (spec j₀).satakeParam.satakePowerTrace r) ∧
      (∀ r : ℕ,
        alternatingHeckeFrobTrace C r = (-1 : E) ^ d * satakeSpectralSum spec r) := by
  have hHighMid : ∀ r : ℕ, r₀ ≤ r →
      (C.heckeOp (middleIndex d) * C.frobOp (middleIndex d) ^ r).trace =
        ∑ j : Fin n, ((spec j₀).multiplicity : E) * ((spec j₀).satakeParam.alpha j) ^ r := by
    intro r hr
    have hMidEq := middleCohomologyTrace_eq_multiplicity_mul_satake C hMid spec j₀ hj₀ hOther r
      (hHigh r hr)
    rw [degreeHeckeFrobTrace, UnramifiedSatakeParam.satakePowerTrace, Finset.mul_sum] at hMidEq
    exact hMidEq
  have hAllMid := trace_mul_pow_eq_of_high_power_comm_diagonalizable
    (C.heckeOp (middleIndex d)) (C.frobOp (middleIndex d))
    hHeckeDiag hFrobDiag (C.comm_hecke_frob (middleIndex d)) hFrobDet
    hInj (spec j₀).satakeParam.alpha_ne_zero (fun _ ↦ ((spec j₀).multiplicity : E)) r₀ hHighMid
  have hMidSat : ∀ r : ℕ,
      degreeHeckeFrobTrace C (middleIndex d) r =
        ((spec j₀).multiplicity : E) * (spec j₀).satakeParam.satakePowerTrace r := by
    intro r
    rw [degreeHeckeFrobTrace, hAllMid r, UnramifiedSatakeParam.satakePowerTrace, Finset.mul_sum]
  refine ⟨hMidSat, fun r ↦ ?_⟩
  rw [alternatingHeckeFrobTrace_eq_middle C hMid r, hMidSat r,
    ← satakeSpectralSum_eq_single_of_idempotent spec j₀ hj₀ hOther r]

/-- Basis-free scalar Hecke operator identification under high-power Fujiwara stabilization: when
`C.frobOp (middleIndex d)` is diagonalizable with the same characteristic polynomial as
`(spec j₀).satakeParam.frobDiagMatrix`, high-power stabilization forces `C.heckeOp (middleIndex d)`
to equal scalar multiplication `((spec j₀).multiplicity : E) • 1` in addition to all-degree middle
and alternating trace identities. -/
public theorem middleHeckeOp_eq_smul_one_of_high_power_stabilization
    {E : Type*} [Field E] {d n k : ℕ}
    (C : GradedCohomologyRep E d) (hMid : C.IsMiddleConcentrated)
    (spec : Fin k → DiscreteSpectralConstituent E n) (j₀ : Fin k)
    (hj₀ : (spec j₀).heckeAwayTrace = 1)
    (hOther : ∀ j : Fin k, j ≠ j₀ → (spec j).heckeAwayTrace = 0)
    (hHeckeDiag : PaperLib.Matrix.IsDiagonalizable (C.heckeOp (middleIndex d)))
    (hFrobDiag : PaperLib.Matrix.IsDiagonalizable (C.frobOp (middleIndex d)))
    (hChar :
      (C.frobOp (middleIndex d)).charpoly = (spec j₀).satakeParam.frobDiagMatrix.charpoly)
    (hInj : Function.Injective (spec j₀).satakeParam.alpha)
    (r₀ : ℕ)
    (hHigh : ∀ r : ℕ, r₀ ≤ r →
      alternatingHeckeFrobTrace C r = (-1 : E) ^ d * satakeSpectralSum spec r) :
    C.heckeOp (middleIndex d) = ((spec j₀).multiplicity : E) • 1 ∧
      (∀ r : ℕ,
        degreeHeckeFrobTrace C (middleIndex d) r =
          ((spec j₀).multiplicity : E) * (spec j₀).satakeParam.satakePowerTrace r) ∧
      (∀ r : ℕ,
        alternatingHeckeFrobTrace C r = (-1 : E) ^ d * satakeSpectralSum spec r) := by
  have hCharProd :
      (C.frobOp (middleIndex d)).charpoly =
        ∏ j : Fin n, (Polynomial.X - Polynomial.C ((spec j₀).satakeParam.alpha j)) := by
    rw [hChar]
    exact Matrix.charpoly_diagonal (spec j₀).satakeParam.alpha
  have hHighMid : ∀ r : ℕ, r₀ ≤ r →
      (C.heckeOp (middleIndex d) * C.frobOp (middleIndex d) ^ r).trace =
        ∑ j : Fin n, ((spec j₀).multiplicity : E) * ((spec j₀).satakeParam.alpha j) ^ r := by
    intro r hr
    have hMidEq := middleCohomologyTrace_eq_multiplicity_mul_satake C hMid spec j₀ hj₀ hOther r
      (hHigh r hr)
    rw [degreeHeckeFrobTrace, UnramifiedSatakeParam.satakePowerTrace, Finset.mul_sum] at hMidEq
    exact hMidEq
  obtain ⟨hOp, hAllMid⟩ := eq_smul_one_of_high_power_trace_comm_diagonalizable
    (C.heckeOp (middleIndex d)) (C.frobOp (middleIndex d))
    hHeckeDiag hFrobDiag (C.comm_hecke_frob (middleIndex d))
    hInj (spec j₀).satakeParam.alpha_ne_zero hCharProd ((spec j₀).multiplicity : E) r₀ hHighMid
  have hMidSat : ∀ r : ℕ,
      degreeHeckeFrobTrace C (middleIndex d) r =
        ((spec j₀).multiplicity : E) * (spec j₀).satakeParam.satakePowerTrace r := by
    intro r
    rw [degreeHeckeFrobTrace, hAllMid r, UnramifiedSatakeParam.satakePowerTrace, Finset.mul_sum]
  refine ⟨hOp, hMidSat, fun r ↦ ?_⟩
  rw [alternatingHeckeFrobTrace_eq_middle C hMid r, hMidSat r,
    ← satakeSpectralSum_eq_single_of_idempotent spec j₀ hj₀ hOther r]

private lemma charpoly_unit_conj {E : Type*} [CommRing E] {n : ℕ}
    (P : (Matrix (Fin n) (Fin n) E)ˣ) (M : Matrix (Fin n) (Fin n) E) :
    (P.val * M * (P⁻¹).val).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

private lemma det_unit_conj {E : Type*} [CommRing E] {n : ℕ}
    (P : (Matrix (Fin n) (Fin n) E)ˣ) (M : Matrix (Fin n) (Fin n) E) :
    (P.val * M * (P⁻¹).val).det = M.det := by
  calc
    (P.val * M * (P⁻¹).val).det
      = P.val.det * M.det * (P⁻¹).val.det := by
        rw [Matrix.det_mul, Matrix.det_mul]
    _ = (P.val.det * (P⁻¹).val.det) * M.det := by
        ring
    _ = (P.val * (P⁻¹).val).det * M.det := by
        rw [← Matrix.det_mul]
    _ = M.det := by
        rw [Units.mul_inv, Matrix.det_one, one_mul]

/-- Polarized conjugate-self-dual Galois trace pairing on middle cohomology: when
`(spec j₀).satakeParam` and `(spec_conj j₀).satakeParam` are polarized conjugate-self-dual of
weight `qWeight` with matching multiplicities and idempotent isolation onto `j₀`, the middle trace
of `C_conj` equals `qWeight ^ r * ((spec j₀).multiplicity : E)` times the contragredient Satake
power trace of `spec j₀`. -/
public theorem middleCohomologyTrace_polarized_duality
    {E : Type*} [Field E] {d n k : ℕ}
    (C_conj : GradedCohomologyRep E d) (hMid_conj : C_conj.IsMiddleConcentrated)
    (spec spec_conj : Fin k → DiscreteSpectralConstituent E n) (j₀ : Fin k)
    (qWeight : E)
    (hMult : (spec_conj j₀).multiplicity = (spec j₀).multiplicity)
    (hj₀_conj : (spec_conj j₀).heckeAwayTrace = 1)
    (hOther_conj : ∀ j : Fin k, j ≠ j₀ → (spec_conj j).heckeAwayTrace = 0)
    (hPol : IsPolarizedConjugateSelfDual (spec j₀).satakeParam (spec_conj j₀).satakeParam qWeight)
    (r : ℕ)
    (hAlt_conj :
      alternatingHeckeFrobTrace C_conj r = (-1 : E) ^ d * satakeSpectralSum spec_conj r) :
    degreeHeckeFrobTrace C_conj (middleIndex d) r =
      qWeight ^ r * ((spec j₀).multiplicity : E) *
        (spec j₀).satakeParam.contragredient.satakePowerTrace r := by
  rw [middleCohomologyTrace_eq_multiplicity_mul_satake C_conj hMid_conj spec_conj j₀
    hj₀_conj hOther_conj r hAlt_conj,
    hMult, satakePowerTrace_eq_of_isPolarizedConjugateSelfDual hPol r]
  ring

/-- Basis-free compatibility of polarized conjugate-self-dual middle trace duality with Poincaré
contragredient duality `C.contragredient` at weight `qWeight = qPow ^ d`. -/
public theorem middleCohomologyTrace_polarized_poincare_compat
    {E : Type*} [Field E] {d n k : ℕ}
    (C C_conj : GradedCohomologyRep E d) (hMid_conj : C_conj.IsMiddleConcentrated)
    (spec spec_conj : Fin k → DiscreteSpectralConstituent E n) (j₀ : Fin k)
    (qPow : E)
    (frobUnit : ∀ i : Fin (2 * d + 1), (Matrix (Fin (C.rankAt i)) (Fin (C.rankAt i)) E)ˣ)
    (hFrob : ∀ i : Fin (2 * d + 1), (frobUnit i).val = C.frobOp i)
    (hFrobDiag : PaperLib.Matrix.IsDiagonalizable (C.frobOp (middleIndex d)))
    (hChar :
      (C.frobOp (middleIndex d)).charpoly = (spec j₀).satakeParam.frobDiagMatrix.charpoly)
    (hHecke : C.heckeOp (middleIndex d) = ((spec j₀).multiplicity : E) • 1)
    (hMult : (spec_conj j₀).multiplicity = (spec j₀).multiplicity)
    (hj₀_conj : (spec_conj j₀).heckeAwayTrace = 1)
    (hOther_conj : ∀ j : Fin k, j ≠ j₀ → (spec_conj j).heckeAwayTrace = 0)
    (hPol :
      IsPolarizedConjugateSelfDual (spec j₀).satakeParam (spec_conj j₀).satakeParam (qPow ^ d))
    (r : ℕ)
    (hAlt_conj :
      alternatingHeckeFrobTrace C_conj r = (-1 : E) ^ d * satakeSpectralSum spec_conj r) :
    degreeHeckeFrobTrace C_conj (middleIndex d) r =
      qPow ^ (r * d) *
        degreeHeckeFrobTrace (C.contragredient frobUnit hFrob) (middleIndex d) r := by
  classical
  rw [isDiagonalizable_iff] at hFrobDiag
  rcases hFrobDiag with ⟨P, β, hP⟩
  have hRoots : Finset.univ.val.map β = Finset.univ.val.map (spec j₀).satakeParam.alpha := by
    have hPolyEq :
        (∏ u : Fin (C.rankAt (middleIndex d)), (Polynomial.X - Polynomial.C (β u))) =
          ∏ j : Fin n, (Polynomial.X - Polynomial.C ((spec j₀).satakeParam.alpha j)) := by
      rw [← Matrix.charpoly_diagonal, ← hP, charpoly_unit_inv_conj, hChar]
      exact Matrix.charpoly_diagonal (spec j₀).satakeParam.alpha
    rw [← finset_prod_X_sub_C_roots β, ← finset_prod_X_sub_C_roots (spec j₀).satakeParam.alpha,
      hPolyEq]
  have hβNe : ∀ u : Fin (C.rankAt (middleIndex d)), β u ≠ 0 := by
    intro u
    have hu : β u ∈ Finset.univ.val.map (spec j₀).satakeParam.alpha := by
      rw [← hRoots]
      exact Multiset.mem_map_of_mem β (Finset.mem_univ u)
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hu
    rw [← hj]
    exact (spec j₀).satakeParam.alpha_ne_zero j
  have hPInv :
      (↑P⁻¹ : Matrix _ _ E) * ((frobUnit (middleIndex d))⁻¹).val * (P : Matrix _ _ E) =
        Matrix.diagonal (fun u ↦ (β u)⁻¹) := by
    have hMul :
        ((↑P⁻¹ : Matrix _ _ E) * ((frobUnit (middleIndex d))⁻¹).val * (P : Matrix _ _ E)) *
          Matrix.diagonal β = 1 := by
      rw [← hP, ← hFrob (middleIndex d)]
      calc
        ((↑P⁻¹ : Matrix _ _ E) * ((frobUnit (middleIndex d))⁻¹).val * (P : Matrix _ _ E)) *
            ((↑P⁻¹ : Matrix _ _ E) * (frobUnit (middleIndex d)).val * (P : Matrix _ _ E))
          = (↑P⁻¹ : Matrix _ _ E) * ((frobUnit (middleIndex d))⁻¹).val *
              (((P : Matrix _ _ E) * (↑P⁻¹ : Matrix _ _ E)) *
                (frobUnit (middleIndex d)).val * (P : Matrix _ _ E)) := by
            simp only [Matrix.mul_assoc]
        _ = (↑P⁻¹ : Matrix _ _ E) *
              (((frobUnit (middleIndex d))⁻¹).val * (frobUnit (middleIndex d)).val) *
              (P : Matrix _ _ E) := by
            rw [Units.mul_inv, one_mul]
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Units.inv_mul, mul_one, Units.inv_mul]
    have hDiagInv : Matrix.diagonal β * Matrix.diagonal (fun u ↦ (β u)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext a b
      by_cases hab : a = b
      · subst hab
        simp [mul_inv_cancel₀ (hβNe a)]
      · simp [hab]
    calc
      (↑P⁻¹ : Matrix _ _ E) * ((frobUnit (middleIndex d))⁻¹).val * (P : Matrix _ _ E)
        = ((↑P⁻¹ : Matrix _ _ E) * ((frobUnit (middleIndex d))⁻¹).val * (P : Matrix _ _ E)) *
            (Matrix.diagonal β * Matrix.diagonal (fun u ↦ (β u)⁻¹)) := by
          rw [hDiagInv, mul_one]
      _ = (((↑P⁻¹ : Matrix _ _ E) * ((frobUnit (middleIndex d))⁻¹).val * (P : Matrix _ _ E)) *
            Matrix.diagonal β) * Matrix.diagonal (fun u ↦ (β u)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun u ↦ (β u)⁻¹) := by
          rw [hMul, one_mul]
  have hContraTr :
      degreeHeckeFrobTrace (C.contragredient frobUnit hFrob) (middleIndex d) r =
        ((spec j₀).multiplicity : E) * (spec j₀).satakeParam.contragredient.satakePowerTrace r := by
    change (C.heckeOp (middleIndex d) * (((frobUnit (middleIndex d))⁻¹).val) ^ r).trace = _
    rw [hHecke, Matrix.smul_mul, one_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    rw [← trace_unit_inv_conj P (((frobUnit (middleIndex d))⁻¹).val ^ r),
      ← unit_inv_conj_pow, hPInv, Matrix.diagonal_pow, Matrix.trace_diagonal]
    have hMapSum := congrArg (fun m : Multiset E ↦ (m.map (fun x : E ↦ (x⁻¹) ^ r)).sum) hRoots
    simp only [Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum] at hMapSum
    exact hMapSum
  rw [middleCohomologyTrace_polarized_duality C_conj hMid_conj spec spec_conj j₀ (qPow ^ d)
    hMult hj₀_conj hOther_conj hPol r hAlt_conj, hContraTr, ← pow_mul, mul_comm d r, mul_assoc]

/-- Polarized Galois characteristic polynomial and determinant identity: when `qWeight ≠ 0` and
`(spec j₀, spec_conj j₀)` is polarized of weight `qWeight`, and when the middle cohomology
Frobenius operators of `C` and `C_conj` are basis-conjugate to `frobDiagMatrix`, their
characteristic polynomials coincide with `((spec j₀).satakeParam.contragredient.twistBy qWeight
hq).frobDiagMatrix.charpoly` and their determinant product equals `qWeight ^ n`. -/
public theorem middleGaloisCharpoly_polarized_eq
    {E : Type*} [Field E] {d n k : ℕ}
    (C C_conj : GradedCohomologyRep E d)
    (spec spec_conj : Fin k → DiscreteSpectralConstituent E n) (j₀ : Fin k)
    {qWeight : E} (hq : qWeight ≠ 0)
    (hPol : IsPolarizedConjugateSelfDual (spec j₀).satakeParam (spec_conj j₀).satakeParam qWeight)
    (e : Fin (C.rankAt (middleIndex d)) ≃ Fin n)
    (e_conj : Fin (C_conj.rankAt (middleIndex d)) ≃ Fin n)
    (P P_conj : (Matrix (Fin n) (Fin n) E)ˣ)
    (hSim :
      Matrix.reindex e e (C.frobOp (middleIndex d)) =
        P.val * (spec j₀).satakeParam.frobDiagMatrix * (P⁻¹).val)
    (hSim_conj :
      Matrix.reindex e_conj e_conj (C_conj.frobOp (middleIndex d)) =
        P_conj.val * (spec_conj j₀).satakeParam.frobDiagMatrix * (P_conj⁻¹).val) :
    (spec_conj j₀).satakeParam.frobDiagMatrix.charpoly =
        (((spec j₀).satakeParam.contragredient.twistBy qWeight hq).frobDiagMatrix).charpoly ∧
      (C_conj.frobOp (middleIndex d)).charpoly =
        (((spec j₀).satakeParam.contragredient.twistBy qWeight hq).frobDiagMatrix).charpoly ∧
      (spec_conj j₀).satakeParam.frobDiagMatrix.det *
        (spec j₀).satakeParam.frobDiagMatrix.det = qWeight ^ n ∧
      (C_conj.frobOp (middleIndex d)).det * (C.frobOp (middleIndex d)).det = qWeight ^ n := by
  have hSatChar := charpoly_frobDiagMatrix_eq_of_isPolarized hq hPol
  have hSatDet := det_frobDiagMatrix_mul_eq_of_isPolarized hPol
  have hCohChar :
      (C_conj.frobOp (middleIndex d)).charpoly =
        (spec_conj j₀).satakeParam.frobDiagMatrix.charpoly := by
    rw [← Matrix.charpoly_reindex e_conj (C_conj.frobOp (middleIndex d)), hSim_conj,
      charpoly_unit_conj]
  have hDetC :
      (C.frobOp (middleIndex d)).det = (spec j₀).satakeParam.frobDiagMatrix.det := by
    rw [← Matrix.det_reindex_self e (C.frobOp (middleIndex d)), hSim, det_unit_conj]
  have hDetConj :
      (C_conj.frobOp (middleIndex d)).det =
        (spec_conj j₀).satakeParam.frobDiagMatrix.det := by
    rw [← Matrix.det_reindex_self e_conj (C_conj.frobOp (middleIndex d)), hSim_conj,
      det_unit_conj]
  refine ⟨hSatChar, ?_, hSatDet, ?_⟩
  · rw [hCohChar, hSatChar]
  · rw [hDetConj, hDetC, hSatDet]

end PaperLib.NumberTheory.GaloisRepresentations
