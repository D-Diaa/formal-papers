/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentations.AlternatingFrobeniusTrace

import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Galois Cohomology Trace Examples and Sharpness Counterexamples

This module constructs explicit finite-dimensional graded Hecke–Frobenius cohomology
representations, unramified Satake spectra, and PEL point-count realizations illustrating the
stabilization, basis-free Fujiwara rigidity, polarized conjugate-self-dual pairing, and sharpness
results of `PaperLib.NumberTheory.GaloisRepresentations.AlternatingFrobeniusTrace` under standard
Lean axioms:

1. **Compact unitary Shimura surface and `S₃` PEL point-count realization**:
   `rankTwoCompactUnitaryCohomology` (`d = 2`, rank profile `(1, 0, 2, 0, 1)`, middle eigenvalues
   `![1, 3]`) and `rankTwoCompactUnitarySpectrum`, verifying middle concentration, matching with
   `splitSymmThreePelFamily` at `r = 1` (`= 4`), middle trace `1 + 3^r` for all `r : ℕ`, and
   weight-`3` polarized self-duality with determinant square `9`
   (`rankTwoCompactUnitary_stabilization_and_selfDuality`).
2. **Asymmetric rank-`3` multiplicity-`2` Fujiwara rigidity and polarized duality**:
   `rankThreeAsymmetricPelCohomology` (`![1, 2, 6]`), `rankThreeAsymmetricConjCohomology`
   (`![1, 3, 6]`), and the weighted family `rankThreeWeightedPelCohomology w`, verifying via the
   basis-free `middleHeckeOp_eq_smul_one_of_high_power_stabilization` that `r ≥ 7` trace
   agreement forces `w = ![2, 2, 2]`, extends middle traces down to `6` (`r = 0`) and `18`
   (`r = 1`), and pairs via weight-`6` polarized conjugate-self-duality with conjugate middle
   trace `20` at `r = 1` (`rankThreeAsymmetric_fujiwara_rigidity_and_duality`).
3. **Non-diagonal shear-conjugated Fujiwara rigidity**:
   `rankThreeShearPelCohomology` and `rankThreeShearWeightedCohomology w`, obtained by conjugating
   in middle degree by the explicit upper-triangular unipotent shear `rankThreeShearUnit`, proving
   without a diagonalization bijection that `middleHeckeOp_eq_smul_one_of_high_power_stabilization`
   recovers `heckeOp (middleIndex 2) = (2 : ℂ) • 1` and low-power traces `6` (`r = 0`) and `18`
   (`r = 1`) from `r ≥ 7` agreement even though the middle Frobenius matrix is non-diagonal
   (`rankThreeShear_fujiwara_rigidity`).
4. **Sharpness counterexamples**:
   `nonConcentratedCurveComplexCohomology` showing failure of middle-degree trace isolation without
   `IsMiddleConcentrated` (`exists_nonConcentrated_middleCohomology_ne_satake`), and
   `obstructedEndoscopicCohomology` paired with `skewEndoscopicSwapPelFamily` showing failure of
   naive unfiltered and dominant orbital sums under nonzero Kottwitz obstructions
   (`exists_endoscopicObstruction_dominant_ne_alternating`).

## Main definitions

* `PaperLib.NumberTheory.GaloisRepresentation.rankTwoCompactUnitaryCohomology`
* `PaperLib.NumberTheory.GaloisRepresentation.rankTwoCompactUnitarySatake`
* `PaperLib.NumberTheory.GaloisRepresentation.rankTwoCompactUnitarySpectrum`
* `PaperLib.NumberTheory.GaloisRepresentation.rankThreeAsymmetricLeftComplex`
* `PaperLib.NumberTheory.GaloisRepresentation.rankThreeAsymmetricRightComplex`
* `PaperLib.NumberTheory.GaloisRepresentation.rankThreeAsymmetricComplexSpectrum`
* `PaperLib.NumberTheory.GaloisRepresentation.rankThreeMiddleSurfaceRank`
* `PaperLib.NumberTheory.GaloisRepresentation.rankThreeWeightedPelCohomology`
* `PaperLib.NumberTheory.GaloisRepresentation.rankThreeAsymmetricPelCohomology`
* `PaperLib.NumberTheory.GaloisRepresentation.rankThreeAsymmetricConjCohomology`
* `PaperLib.NumberTheory.GaloisRepresentation.rankThreeShearUnit`
* `PaperLib.NumberTheory.GaloisRepresentation.rankThreeShearWeightedCohomology`
* `PaperLib.NumberTheory.GaloisRepresentation.rankThreeShearPelCohomology`
* `PaperLib.NumberTheory.GaloisRepresentation.nonConcentratedCurveComplexCohomology`
* `PaperLib.NumberTheory.GaloisRepresentation.obstructedEndoscopicCohomology`

## Main results

* `PaperLib.NumberTheory.GaloisRepresentation.rankTwoCompactUnitaryCohomology_middleRank`
* `PaperLib.NumberTheory.GaloisRepresentation.rankTwoCompactUnitary_stabilization_and_selfDuality`
* `PaperLib.NumberTheory.GaloisRepresentation.rankThreeAsymmetricComplexSpectrum_zero_hecke`
* `PaperLib.NumberTheory.GaloisRepresentation.rankThreeMiddleSurfaceRank_middle`
* `PaperLib.NumberTheory.GaloisRepresentation.rankThreeAsymmetric_fujiwara_rigidity_and_duality`
* `PaperLib.NumberTheory.GaloisRepresentation.rankThreeShear_fujiwara_rigidity`
* `PaperLib.NumberTheory.GaloisRepresentation.exists_nonConcentrated_middleCohomology_ne_satake`
* `PaperLib.NumberTheory.GaloisRepresentation.exists_endoscopicObstruction_dominant_ne_alternating`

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
-/

namespace PaperLib.NumberTheory.GaloisRepresentation

open scoped _root_.Matrix
open _root_.NumberTheory.KottwitzShinTrace
open PaperLib.NumberTheory.GaloisRepresentations
open PaperLib.Matrix

/-! ### 1. Compact Unitary Shimura Surface and `S₃` PEL Point-Count Realization -/

/-- Complex middle-concentrated compact unitary Shimura surface cohomology (`d = 2`, rank profile
`![1, 0, 2, 0, 1]`) with cuspidal projector `0` in boundary degrees `0, 4` and `I_2` in middle
degree `2` carrying Frobenius eigenvalues `![1, 3]`. -/
@[expose] public def rankTwoCompactUnitaryCohomology : GradedCohomologyRep ℂ 2 where
  rankAt := cuspidalMiddleSurfaceRank
  heckeOp
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => 0
  frobOp
    | ⟨0, _⟩ => Matrix.diagonal (fun _ ↦ 1)
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => Matrix.diagonal ![1, 3]
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => Matrix.diagonal (fun _ ↦ 3)
  comm_hecke_frob i := by
    rcases i with ⟨_ | _ | _ | _ | _ | k, hi⟩
    · simp only [zero_mul, mul_zero]
    · rfl
    · simp only [one_mul, mul_one]
    · rfl
    · simp only [zero_mul, mul_zero]
    · omega

/-- Middle cohomology rank of `rankTwoCompactUnitaryCohomology` equals `2`. -/
@[scoped simp] public theorem rankTwoCompactUnitaryCohomology_middleRank :
    rankTwoCompactUnitaryCohomology.rankAt (middleIndex 2) = 2 :=
  rfl

/-- Unramified rank-`2` complex Satake parameter `![1, 3]`, polarized conjugate-self-dual of
weight `3`. -/
@[expose] public def rankTwoCompactUnitarySatake : UnramifiedSatakeParam ℂ 2 where
  alpha := ![1, 3]
  alpha_ne_zero i := by
    fin_cases i
    all_goals norm_num

/-- Two-constituent `ℂ`-valued rank-`2` discrete Satake spectrum isolating
`rankTwoCompactUnitarySatake` (`multiplicity = 1`, `heckeAwayTrace = 1`) and annihilating a
background constituent (`multiplicity = 3`, `heckeAwayTrace = 0`, `![1, 5]`). -/
@[expose] public def rankTwoCompactUnitarySpectrum : Fin 2 → DiscreteSpectralConstituent ℂ 2 :=
  ![{ multiplicity := 1, heckeAwayTrace := 1, satakeParam := rankTwoCompactUnitarySatake },
    { multiplicity := 3, heckeAwayTrace := 0
      satakeParam :=
        { alpha := ![1, 5]
          alpha_ne_zero := fun i ↦ by
            fin_cases i
            all_goals norm_num } }]

/-- End-to-end verification of `rankTwoCompactUnitaryCohomology` and
`rankTwoCompactUnitarySpectrum`: middle concentration with `rankAt = ![1, 0, 2, 0, 1]`, degree-`1`
point-count matching against `splitSymmThreePelFamily` (`= 4`), middle-degree trace `1 + 3^r`, and
weight-`3` polarized self-duality with determinant square `9`. -/
public theorem rankTwoCompactUnitary_stabilization_and_selfDuality :
    rankTwoCompactUnitaryCohomology.rankAt = ![1, 0, 2, 0, 1] ∧
      rankTwoCompactUnitaryCohomology.IsMiddleConcentrated ∧
      alternatingHeckeFrobTrace rankTwoCompactUnitaryCohomology 1 =
        kottwitzPelPointTrace 1 1
          (symmThreeOrbitalFactor.atDegreeWithTest 1
            ((4 : ℂ) • symmThreeOrbitalFactor.twistedTestAtP))
          Finset.univ
          (fun i ↦ (splitSymmThreePelFamily i).frobIterate symmThreeOrbitalFactor.sigmaAtP 1) ∧
      (∀ r : ℕ,
        alternatingHeckeFrobTrace rankTwoCompactUnitaryCohomology r =
          (-1 : ℂ) ^ 2 * satakeSpectralSum rankTwoCompactUnitarySpectrum r) ∧
      (∀ r : ℕ,
        degreeHeckeFrobTrace rankTwoCompactUnitaryCohomology (middleIndex 2) r =
          1 + (3 : ℂ) ^ r) ∧
      IsPolarizedConjugateSelfDual rankTwoCompactUnitarySatake rankTwoCompactUnitarySatake 3 ∧
      rankTwoCompactUnitarySatake.frobDiagMatrix.det *
        rankTwoCompactUnitarySatake.frobDiagMatrix.det = 9 := by
  have hRank : rankTwoCompactUnitaryCohomology.rankAt = ![1, 0, 2, 0, 1] := by
    funext i
    fin_cases i
    all_goals rfl
  have hMid : rankTwoCompactUnitaryCohomology.IsMiddleConcentrated := by
    intro i hi
    rcases i with ⟨_ | _ | _ | _ | _ | k, hlt⟩
    · rfl
    · rfl
    · exact absurd rfl hi
    · rfl
    · rfl
    · omega
  have hj₀ : (rankTwoCompactUnitarySpectrum 0).heckeAwayTrace = 1 := rfl
  have hOther : ∀ j : Fin 2, j ≠ 0 → (rankTwoCompactUnitarySpectrum j).heckeAwayTrace = 0 := by
    intro j hj
    fin_cases j
    · exact False.elim (hj rfl)
    · rfl
  have hHecke :
      rankTwoCompactUnitaryCohomology.heckeOp (middleIndex 2) =
        Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℂ)) := by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℂ))
    exact Matrix.diagonal_one.symm
  have hFrob :
      rankTwoCompactUnitaryCohomology.frobOp (middleIndex 2) =
        Matrix.diagonal ![1, 3] :=
    rfl
  have hAltPow : ∀ r : ℕ,
      alternatingHeckeFrobTrace rankTwoCompactUnitaryCohomology r = 1 + (3 : ℂ) ^ r := by
    intro r
    rw [alternatingHeckeFrobTrace_eq_middle_sum_pow rankTwoCompactUnitaryCohomology hMid
      (fun _ ↦ 1) ![1, 3] hHecke hFrob r]
    change (-1 : ℂ) ^ 2 * ∑ j : Fin 2, (1 : ℂ) * (![(1 : ℂ), 3] j) ^ r = 1 + (3 : ℂ) ^ r
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, one_pow]
    ring
  have hAltSpec : ∀ r : ℕ,
      alternatingHeckeFrobTrace rankTwoCompactUnitaryCohomology r =
        (-1 : ℂ) ^ 2 * satakeSpectralSum rankTwoCompactUnitarySpectrum r := by
    intro r
    rw [hAltPow r,
      satakeSpectralSum_eq_single_of_idempotent rankTwoCompactUnitarySpectrum 0 hj₀ hOther r]
    change 1 + (3 : ℂ) ^ r =
      (-1 : ℂ) ^ 2 * ((1 : ℕ) * ∑ i : Fin 2, (![(1 : ℂ), 3] i) ^ r)
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow]
    ring
  have hPol :
      IsPolarizedConjugateSelfDual rankTwoCompactUnitarySatake rankTwoCompactUnitarySatake 3 := by
    refine ⟨Equiv.swap (0 : Fin 2) (1 : Fin 2), fun i ↦ ?_⟩
    fin_cases i
    · change (1 : ℂ) = 3 * (3 : ℂ)⁻¹
      norm_num
    · change (3 : ℂ) = 3 * (1 : ℂ)⁻¹
      norm_num
  refine ⟨hRank, hMid, ?_, hAltSpec, ?_, hPol, ?_⟩
  · have hFactor :
        symmThreeOrbitalFactor.atDegreeWithTest 1
          ((4 : ℂ) • symmThreeOrbitalFactor.twistedTestAtP) =
          { symmThreeOrbitalFactor with
            twistedTestAtP := (4 : ℂ) • symmThreeOrbitalFactor.twistedTestAtP } := by
      change { symmThreeOrbitalFactor with
          sigmaAtP := monoidHomIterate symmThreeOrbitalFactor.sigmaAtP 1
          twistedTestAtP := (4 : ℂ) • symmThreeOrbitalFactor.twistedTestAtP } = _
      rw [monoidHomIterate_one]
    have hFam :
        (fun i ↦ (splitSymmThreePelFamily i).frobIterate symmThreeOrbitalFactor.sigmaAtP 1) =
          splitSymmThreePelFamily := by
      funext i
      exact (splitSymmThreePelFamily i).frobIterate_one symmThreeOrbitalFactor.sigmaAtP
    rw [hAltPow 1, hFactor, hFam, kottwitzPelPointTrace_smul_twistedTest,
      kottwitzPelPointTrace_splitSymmThreePelFamily]
    norm_num
  · intro r
    rw [middleCohomologyTrace_eq_satakeSpectralSum rankTwoCompactUnitaryCohomology hMid
      rankTwoCompactUnitarySpectrum r (hAltSpec r),
      satakeSpectralSum_eq_single_of_idempotent rankTwoCompactUnitarySpectrum 0 hj₀ hOther r]
    change ((1 : ℕ) : ℂ) * (∑ i : Fin 2, (![(1 : ℂ), 3] i) ^ r) = 1 + (3 : ℂ) ^ r
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow]
    ring
  · have hDet := det_frobDiagMatrix_mul_eq_of_isPolarized hPol
    norm_num at hDet ⊢
    exact hDet

/-! ### 2. Asymmetric Rank-`3` Multiplicity-`2` Fujiwara Rigidity and Polarized Duality -/

/-- Left member `![1, 2, 6]` over `ℂ` of the asymmetric rank-`3` polarized unitary Satake pair at
weight `qWeight = 6`. -/
@[expose] public def rankThreeAsymmetricLeftComplex : UnramifiedSatakeParam ℂ 3 where
  alpha := ![1, 2, 6]
  alpha_ne_zero i := by
    fin_cases i
    all_goals norm_num

/-- Right member `![1, 3, 6]` over `ℂ` of the asymmetric rank-`3` polarized unitary Satake pair at
weight `qWeight = 6`. -/
@[expose] public def rankThreeAsymmetricRightComplex : UnramifiedSatakeParam ℂ 3 where
  alpha := ![1, 3, 6]
  alpha_ne_zero i := by
    fin_cases i
    all_goals norm_num

/-- Two-constituent `ℂ`-valued rank-`3` Satake spectrum where away-from-`p` Hecke isolation selects
multiplicity `2` on `![1, 2, 6]` and annihilates multiplicity `5` on `![1, 3, 6]`. -/
@[expose] public def rankThreeAsymmetricComplexSpectrum :
    Fin 2 → DiscreteSpectralConstituent ℂ 3 :=
  ![{ multiplicity := 2, heckeAwayTrace := 1, satakeParam := rankThreeAsymmetricLeftComplex },
    { multiplicity := 5, heckeAwayTrace := 0, satakeParam := rankThreeAsymmetricRightComplex }]

/-- Away-from-`p` Hecke trace of constituent `0` in `rankThreeAsymmetricComplexSpectrum` is `1`. -/
@[scoped simp] public theorem rankThreeAsymmetricComplexSpectrum_zero_hecke :
    (rankThreeAsymmetricComplexSpectrum 0).heckeAwayTrace = 1 :=
  rfl

/-- Cohomological rank profile `(1, 0, 3, 0, 1)` of a compact Shimura surface (`d = 2`) with a
`3`-dimensional middle cut-out Galois representation on `H^2`. -/
@[expose] public def rankThreeMiddleSurfaceRank : Fin (2 * 2 + 1) → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1

/-- Middle cohomology rank of `rankThreeMiddleSurfaceRank` equals `3`. -/
@[scoped simp] public theorem rankThreeMiddleSurfaceRank_middle :
    rankThreeMiddleSurfaceRank (middleIndex 2) = 3 :=
  rfl

/-- Family of `d = 2`, `n = 3` (`ℂ`-valued) middle-concentrated representations with middle Hecke
weights `w : Fin 3 → ℂ` and Frobenius eigenvalues `![1, 2, 6]`. -/
@[expose] public def rankThreeWeightedPelCohomology (w : Fin 3 → ℂ) : GradedCohomologyRep ℂ 2 where
  rankAt := rankThreeMiddleSurfaceRank
  heckeOp
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => Matrix.diagonal w
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => 0
  frobOp
    | ⟨0, _⟩ => Matrix.diagonal (fun _ ↦ 1)
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => Matrix.diagonal ![1, 2, 6]
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => Matrix.diagonal (fun _ ↦ 12)
  comm_hecke_frob i := by
    rcases i with ⟨_ | _ | _ | _ | _ | k, hi⟩
    · simp only [zero_mul, mul_zero]
    · rfl
    · change Matrix.diagonal w * Matrix.diagonal ![(1 : ℂ), 2, 6] =
        Matrix.diagonal ![(1 : ℂ), 2, 6] * Matrix.diagonal w
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext j
      ring
    · rfl
    · simp only [zero_mul, mul_zero]
    · omega

/-- Multiplicity-`2` middle-concentrated `d = 2`, `n = 3` representation over `ℂ` with middle
Hecke weights `![2, 2, 2]` and eigenvalues `![1, 2, 6]`. -/
@[expose] public def rankThreeAsymmetricPelCohomology : GradedCohomologyRep ℂ 2 :=
  rankThreeWeightedPelCohomology ![2, 2, 2]

/-- Conjugate multiplicity-`2` middle-concentrated `d = 2`, `n = 3` representation over `ℂ` with
eigenvalues `![1, 3, 6]` polarized against `rankThreeAsymmetricPelCohomology` at `qWeight = 6`. -/
@[expose] public def rankThreeAsymmetricConjCohomology : GradedCohomologyRep ℂ 2 where
  rankAt := rankThreeMiddleSurfaceRank
  heckeOp
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => Matrix.diagonal ![2, 2, 2]
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => 0
  frobOp
    | ⟨0, _⟩ => Matrix.diagonal (fun _ ↦ 1)
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => Matrix.diagonal ![1, 3, 6]
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => Matrix.diagonal (fun _ ↦ 18)
  comm_hecke_frob i := by
    rcases i with ⟨_ | _ | _ | _ | _ | k, hi⟩
    · simp only [zero_mul, mul_zero]
    · rfl
    · change Matrix.diagonal ![(2 : ℂ), 2, 2] * Matrix.diagonal ![(1 : ℂ), 3, 6] =
        Matrix.diagonal ![(1 : ℂ), 3, 6] * Matrix.diagonal ![(2 : ℂ), 2, 2]
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext j
      ring
    · rfl
    · simp only [zero_mul, mul_zero]
    · omega

private lemma rankThreeMiddleSurface_isMiddleConcentrated
    (w : Fin 3 → ℂ) : (rankThreeWeightedPelCohomology w).IsMiddleConcentrated := by
  intro i hi
  rcases i with ⟨_ | _ | _ | _ | _ | k, hlt⟩
  · rfl
  · rfl
  · exact absurd rfl hi
  · rfl
  · rfl
  · omega

private lemma rankThreeAsymmetricLeft_injective :
    Function.Injective (rankThreeAsymmetricComplexSpectrum 0).satakeParam.alpha := by
  intro i j hij
  change (![(1 : ℂ), 2, 6] i) = (![(1 : ℂ), 2, 6] j) at hij
  fin_cases i
  · fin_cases j
    · rfl
    · norm_num at hij
    · norm_num at hij
  · fin_cases j
    · norm_num at hij
    · rfl
    · norm_num at hij
  · fin_cases j
    · norm_num at hij
    · norm_num at hij
    · rfl

private lemma rankThreeAsymmetric_other_hecke :
    ∀ j : Fin 2, j ≠ 0 → (rankThreeAsymmetricComplexSpectrum j).heckeAwayTrace = 0 := by
  intro j hj
  fin_cases j
  · exact False.elim (hj rfl)
  · rfl

private lemma diagonal_eq_smul_one_to_vec {n : ℕ} (w : Fin n → ℂ) (c : ℂ)
    (hDiag : Matrix.diagonal w = c • (1 : Matrix (Fin n) (Fin n) ℂ)) (i : Fin n) :
    w i = c := by
  have hEntry := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i i) hDiag
  simpa only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] using hEntry

/-- End-to-end Fujiwara high-power (`r ≥ 7`) multiplicity rigidity and weight-`6` polarized duality
for `rankThreeAsymmetricPelCohomology` and `rankThreeAsymmetricComplexSpectrum`: high-power trace
agreement for `r ≥ 7` uniquely forces middle weights `![2, 2, 2]` and low-power traces `6` at
`r = 0` and `18` at `r = 1`, while conjugate duality gives trace `20` at `r = 1`. -/
public theorem rankThreeAsymmetric_fujiwara_rigidity_and_duality :
    (∀ r : ℕ, 7 ≤ r →
      alternatingHeckeFrobTrace rankThreeAsymmetricPelCohomology r =
        (-1 : ℂ) ^ 2 * satakeSpectralSum rankThreeAsymmetricComplexSpectrum r) ∧
      (∀ w : Fin 3 → ℂ,
        (∀ r : ℕ, 7 ≤ r →
          alternatingHeckeFrobTrace (rankThreeWeightedPelCohomology w) r =
            (-1 : ℂ) ^ 2 * satakeSpectralSum rankThreeAsymmetricComplexSpectrum r) →
        w = ![2, 2, 2] ∧
          degreeHeckeFrobTrace (rankThreeWeightedPelCohomology w) (middleIndex 2) 0 = 6 ∧
          degreeHeckeFrobTrace (rankThreeWeightedPelCohomology w) (middleIndex 2) 1 = 18) ∧
      degreeHeckeFrobTrace rankThreeAsymmetricPelCohomology (middleIndex 2) 0 = 6 ∧
      degreeHeckeFrobTrace rankThreeAsymmetricPelCohomology (middleIndex 2) 1 = 18 ∧
      IsPolarizedConjugateSelfDual
        rankThreeAsymmetricLeftComplex rankThreeAsymmetricRightComplex 6 ∧
      degreeHeckeFrobTrace rankThreeAsymmetricConjCohomology (middleIndex 2) 1 = 20 := by
  have hj₀ : (rankThreeAsymmetricComplexSpectrum 0).heckeAwayTrace = 1 := rfl
  have hAllBase : ∀ r : ℕ,
      alternatingHeckeFrobTrace rankThreeAsymmetricPelCohomology r =
        (-1 : ℂ) ^ 2 * satakeSpectralSum rankThreeAsymmetricComplexSpectrum r := by
    intro r
    rw [alternatingHeckeFrobTrace_eq_middle_sum_pow rankThreeAsymmetricPelCohomology
      (rankThreeMiddleSurface_isMiddleConcentrated ![2, 2, 2]) ![2, 2, 2] ![1, 2, 6] rfl rfl r,
      satakeSpectralSum_eq_single_of_idempotent rankThreeAsymmetricComplexSpectrum 0 hj₀
        rankThreeAsymmetric_other_hecke r]
    change (-1 : ℂ) ^ 2 * ∑ j : Fin 3, (![(2 : ℂ), 2, 2] j) * (![(1 : ℂ), 2, 6] j) ^ r =
      (-1 : ℂ) ^ 2 * ((2 : ℕ) * ∑ i : Fin 3, (![(1 : ℂ), 2, 6] i) ^ r)
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have hv2 : ![(2 : ℂ), 2, 2] 2 = 2 := rfl
    have ha2 : ![(1 : ℂ), 2, 6] 2 = 6 := rfl
    rw [hv2, ha2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow]
    ring
  have hRig : ∀ w : Fin 3 → ℂ,
      (∀ r : ℕ, 7 ≤ r →
        alternatingHeckeFrobTrace (rankThreeWeightedPelCohomology w) r =
          (-1 : ℂ) ^ 2 * satakeSpectralSum rankThreeAsymmetricComplexSpectrum r) →
      w = ![2, 2, 2] ∧
        degreeHeckeFrobTrace (rankThreeWeightedPelCohomology w) (middleIndex 2) 0 = 6 ∧
        degreeHeckeFrobTrace (rankThreeWeightedPelCohomology w) (middleIndex 2) 1 = 18 := by
    intro w hHigh
    obtain ⟨hOp, hMidAll, _⟩ := middleHeckeOp_eq_smul_one_of_high_power_stabilization
      (rankThreeWeightedPelCohomology w) (rankThreeMiddleSurface_isMiddleConcentrated w)
      rankThreeAsymmetricComplexSpectrum 0 hj₀ rankThreeAsymmetric_other_hecke
      (isDiagonalizable_diagonal w) (isDiagonalizable_diagonal ![(1 : ℂ), 2, 6])
      (rfl : ((rankThreeWeightedPelCohomology w).frobOp (middleIndex 2)).charpoly =
        (rankThreeAsymmetricComplexSpectrum 0).satakeParam.frobDiagMatrix.charpoly)
      rankThreeAsymmetricLeft_injective 7 hHigh
    have hwVec : w = ![2, 2, 2] := by
      have hMult : ((rankThreeAsymmetricComplexSpectrum 0).multiplicity : ℂ) = 2 := by
        change ((2 : ℕ) : ℂ) = 2
        norm_num
      have hDiag : Matrix.diagonal w = (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        rw [hMult] at hOp
        exact hOp
      ext i
      have hi : w i = 2 := diagonal_eq_smul_one_to_vec w 2 hDiag i
      fin_cases i
      all_goals exact hi
    have h0 : degreeHeckeFrobTrace (rankThreeWeightedPelCohomology w) (middleIndex 2) 0 = 6 := by
      rw [hMidAll 0, satakePowerTrace_zero]
      change ((2 : ℕ) : ℂ) * (3 : ℂ) = 6
      norm_num
    have h1 : degreeHeckeFrobTrace (rankThreeWeightedPelCohomology w) (middleIndex 2) 1 = 18 := by
      rw [hMidAll 1]
      change ((2 : ℕ) : ℂ) * (∑ i : Fin 3, (![(1 : ℂ), 2, 6] i) ^ 1) = 18
      rw [Fin.sum_univ_three]
      norm_num
    exact ⟨hwVec, h0, h1⟩
  have hBaseEval := hRig ![2, 2, 2] (fun r _ ↦ hAllBase r)
  have hPol :
      IsPolarizedConjugateSelfDual
        rankThreeAsymmetricLeftComplex rankThreeAsymmetricRightComplex 6 := by
    refine ⟨Equiv.swap (0 : Fin 3) (2 : Fin 3), fun i ↦ ?_⟩
    fin_cases i
    · change (1 : ℂ) = 6 * (6 : ℂ)⁻¹
      norm_num
    · change (3 : ℂ) = 6 * (2 : ℂ)⁻¹
      norm_num
    · change (6 : ℂ) = 6 * (1 : ℂ)⁻¹
      norm_num
  have hConj1 :
      degreeHeckeFrobTrace rankThreeAsymmetricConjCohomology (middleIndex 2) 1 = 20 := by
    rw [degreeHeckeFrobTrace_of_diagonal rankThreeAsymmetricConjCohomology (middleIndex 2)
      ![2, 2, 2] ![1, 3, 6] rfl rfl 1]
    change (∑ j : Fin 3, (![(2 : ℂ), 2, 2] j) * (![(1 : ℂ), 3, 6] j) ^ 1) = 20
    rw [Fin.sum_univ_three]
    norm_num
  exact ⟨fun r _ ↦ hAllBase r, hRig, hBaseEval.2.1, hBaseEval.2.2, hPol, hConj1⟩

/-! ### 3. Non-Diagonal Shear-Conjugated Fujiwara Rigidity -/

/-- Explicit invertible upper-triangular unipotent shear matrix in `(Matrix (Fin 3) (Fin 3) ℂ)ˣ`
with matrix `![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]]`. -/
@[expose] public def rankThreeShearUnit : (Matrix (Fin 3) (Fin 3) ℂ)ˣ where
  val := Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]]
  inv := Matrix.of ![![1, -1, 1], ![0, 1, -1], ![0, 0, 1]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Shear-conjugated family of `d = 2`, `n = 3` complex middle-concentrated cohomology
representations obtained by conjugating `rankThreeWeightedPelCohomology w` in middle degree `2` by
`rankThreeShearUnit`. -/
@[expose] public def rankThreeShearWeightedCohomology (w : Fin 3 → ℂ) : GradedCohomologyRep ℂ 2 :=
  (rankThreeWeightedPelCohomology w).conj fun
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => rankThreeShearUnit
    | ⟨3, _⟩ => 1
    | ⟨4, _⟩ => 1

/-- Non-diagonal shear-conjugated multiplicity-`2` representation obtained by conjugating
`rankThreeAsymmetricPelCohomology` in middle degree `2` by `rankThreeShearUnit`. -/
@[expose] public def rankThreeShearPelCohomology : GradedCohomologyRep ℂ 2 :=
  rankThreeShearWeightedCohomology ![2, 2, 2]

/-- Basis-free Fujiwara rigidity on non-diagonal shear-conjugated operators: without any
diagonalization bijection `e`, `middleHeckeOp_eq_smul_one_of_high_power_stabilization` recovers
`heckeOp (middleIndex 2) = (2 : ℂ) • 1` and low-power traces `6` (at `r = 0`) and `18`
(at `r = 1`) from `r ≥ 7` trace agreement for both `rankThreeShearPelCohomology` (whose middle
Frobenius matrix is genuinely non-diagonal) and every weighted shear representation
`rankThreeShearWeightedCohomology w`. -/
public theorem rankThreeShear_fujiwara_rigidity :
    rankThreeShearPelCohomology.IsMiddleConcentrated ∧
      ¬ (rankThreeShearPelCohomology.frobOp (middleIndex 2)).IsDiag ∧
      (∀ r : ℕ, 7 ≤ r →
        alternatingHeckeFrobTrace rankThreeShearPelCohomology r =
          (-1 : ℂ) ^ 2 * satakeSpectralSum rankThreeAsymmetricComplexSpectrum r) ∧
      rankThreeShearPelCohomology.heckeOp (middleIndex 2) = (2 : ℂ) • 1 ∧
      degreeHeckeFrobTrace rankThreeShearPelCohomology (middleIndex 2) 0 = 6 ∧
      degreeHeckeFrobTrace rankThreeShearPelCohomology (middleIndex 2) 1 = 18 ∧
      (∀ w : Fin 3 → ℂ,
        (∀ r : ℕ, 7 ≤ r →
          alternatingHeckeFrobTrace (rankThreeShearWeightedCohomology w) r =
            (-1 : ℂ) ^ 2 * satakeSpectralSum rankThreeAsymmetricComplexSpectrum r) →
        (rankThreeShearWeightedCohomology w).heckeOp (middleIndex 2) = (2 : ℂ) • 1 ∧
          w = ![2, 2, 2] ∧
          degreeHeckeFrobTrace (rankThreeShearWeightedCohomology w) (middleIndex 2) 0 = 6 ∧
          degreeHeckeFrobTrace (rankThreeShearWeightedCohomology w) (middleIndex 2) 1 = 18) := by
  have hj₀ : (rankThreeAsymmetricComplexSpectrum 0).heckeAwayTrace = 1 := rfl
  have hMidW : ∀ w : Fin 3 → ℂ, (rankThreeShearWeightedCohomology w).IsMiddleConcentrated := by
    intro w i hi
    change _ * (rankThreeWeightedPelCohomology w).heckeOp i * _ = 0
    rw [rankThreeMiddleSurface_isMiddleConcentrated w i hi, mul_zero, zero_mul]
  have hNotDiag : ¬ (rankThreeShearPelCohomology.frobOp (middleIndex 2)).IsDiag := by
    change ¬ (rankThreeShearUnit.val * Matrix.diagonal ![(1 : ℂ), 2, 6] *
      (rankThreeShearUnit⁻¹).val).IsDiag
    intro hDiag
    have hEntryZero :
        (rankThreeShearUnit.val * Matrix.diagonal ![(1 : ℂ), 2, 6] *
          (rankThreeShearUnit⁻¹).val) 0 1 = 0 :=
      hDiag (by decide)
    have hEntryOne :
        (rankThreeShearUnit.val * Matrix.diagonal ![(1 : ℂ), 2, 6] *
          (rankThreeShearUnit⁻¹).val) 0 1 = 1 := by
      simp only [rankThreeShearUnit, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Fin.isValue]
      norm_num
    rw [hEntryOne] at hEntryZero
    norm_num at hEntryZero
  have hRig : ∀ w : Fin 3 → ℂ,
      (∀ r : ℕ, 7 ≤ r →
        alternatingHeckeFrobTrace (rankThreeShearWeightedCohomology w) r =
          (-1 : ℂ) ^ 2 * satakeSpectralSum rankThreeAsymmetricComplexSpectrum r) →
      (rankThreeShearWeightedCohomology w).heckeOp (middleIndex 2) = (2 : ℂ) • 1 ∧
        w = ![2, 2, 2] ∧
        degreeHeckeFrobTrace (rankThreeShearWeightedCohomology w) (middleIndex 2) 0 = 6 ∧
        degreeHeckeFrobTrace (rankThreeShearWeightedCohomology w) (middleIndex 2) 1 = 18 := by
    intro w hHigh
    have hHeckeDiag :
        IsDiagonalizable ((rankThreeShearWeightedCohomology w).heckeOp (middleIndex 2)) := by
      have hConj := (isDiagonalizable_diagonal w).conj rankThreeShearUnit⁻¹
      have hEq :
          ((↑(rankThreeShearUnit⁻¹)⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) *
              Matrix.diagonal w *
              ((rankThreeShearUnit⁻¹ : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) :
                Matrix (Fin 3) (Fin 3) ℂ)) =
            (rankThreeShearWeightedCohomology w).heckeOp (middleIndex 2) := by
        rw [inv_inv]
        rfl
      rw [← hEq]
      exact hConj
    have hFrobDiag :
        IsDiagonalizable ((rankThreeShearWeightedCohomology w).frobOp (middleIndex 2)) := by
      have hConj := (isDiagonalizable_diagonal ![(1 : ℂ), 2, 6]).conj rankThreeShearUnit⁻¹
      have hEq :
          ((↑(rankThreeShearUnit⁻¹)⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) *
              Matrix.diagonal ![(1 : ℂ), 2, 6] *
              ((rankThreeShearUnit⁻¹ : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) :
                Matrix (Fin 3) (Fin 3) ℂ)) =
            (rankThreeShearWeightedCohomology w).frobOp (middleIndex 2) := by
        rw [inv_inv]
        rfl
      rw [← hEq]
      exact hConj
    have hChar :
        ((rankThreeShearWeightedCohomology w).frobOp (middleIndex 2)).charpoly =
          (rankThreeAsymmetricComplexSpectrum 0).satakeParam.frobDiagMatrix.charpoly := by
      change (rankThreeShearUnit.val * Matrix.diagonal ![(1 : ℂ), 2, 6] *
        (rankThreeShearUnit⁻¹).val).charpoly =
        (Matrix.diagonal ![(1 : ℂ), 2, 6]).charpoly
      rw [Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
    obtain ⟨hOp, hMidAll, _⟩ := middleHeckeOp_eq_smul_one_of_high_power_stabilization
      (rankThreeShearWeightedCohomology w) (hMidW w)
      rankThreeAsymmetricComplexSpectrum 0 hj₀ rankThreeAsymmetric_other_hecke
      hHeckeDiag hFrobDiag hChar rankThreeAsymmetricLeft_injective 7 hHigh
    have hMult : ((rankThreeAsymmetricComplexSpectrum 0).multiplicity : ℂ) = 2 := by
      change ((2 : ℕ) : ℂ) = 2
      norm_num
    have hOpCast : (rankThreeShearWeightedCohomology w).heckeOp (middleIndex 2) = (2 : ℂ) • 1 := by
      rw [hMult] at hOp
      exact hOp
    have hwVec : w = ![2, 2, 2] := by
      have hConj := congrArg
        (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦
          (rankThreeShearUnit⁻¹).val * M * rankThreeShearUnit.val) hOpCast
      have hDiag : Matrix.diagonal w = (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        change (rankThreeShearUnit⁻¹).val *
            ((rankThreeShearUnit.val * Matrix.diagonal w) * (rankThreeShearUnit⁻¹).val) *
            rankThreeShearUnit.val =
          (rankThreeShearUnit⁻¹).val * ((2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
            rankThreeShearUnit.val at hConj
        simp only [mul_assoc, Units.inv_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul] at hConj
        rw [← mul_assoc, Units.inv_mul, one_mul] at hConj
        exact hConj
      ext i
      have hi : w i = 2 := diagonal_eq_smul_one_to_vec w 2 hDiag i
      fin_cases i
      all_goals exact hi
    have h0 :
        degreeHeckeFrobTrace (rankThreeShearWeightedCohomology w) (middleIndex 2) 0 = 6 := by
      rw [hMidAll 0, satakePowerTrace_zero]
      change ((2 : ℕ) : ℂ) * (3 : ℂ) = 6
      norm_num
    have h1 :
        degreeHeckeFrobTrace (rankThreeShearWeightedCohomology w) (middleIndex 2) 1 = 18 := by
      rw [hMidAll 1]
      change ((2 : ℕ) : ℂ) * (∑ i : Fin 3, (![(1 : ℂ), 2, 6] i) ^ 1) = 18
      rw [Fin.sum_univ_three]
      norm_num
    exact ⟨hOpCast, hwVec, h0, h1⟩
  have hHighBase : ∀ r : ℕ, 7 ≤ r →
      alternatingHeckeFrobTrace rankThreeShearPelCohomology r =
        (-1 : ℂ) ^ 2 * satakeSpectralSum rankThreeAsymmetricComplexSpectrum r := by
    intro r hr
    change alternatingHeckeFrobTrace (rankThreeShearWeightedCohomology ![2, 2, 2]) r =
      (-1 : ℂ) ^ 2 * satakeSpectralSum rankThreeAsymmetricComplexSpectrum r
    rw [rankThreeShearWeightedCohomology, alternatingHeckeFrobTrace_conj]
    exact rankThreeAsymmetric_fujiwara_rigidity_and_duality.1 r hr
  have hBase := hRig ![2, 2, 2] hHighBase
  exact ⟨hMidW ![2, 2, 2], hNotDiag, hHighBase, hBase.1, hBase.2.2.1, hBase.2.2.2, hRig⟩

/-! ### 4. Sharpness Counterexamples -/

/-- Concrete non-middle-concentrated `d = 1` curve cohomology over `ℂ` (`rankAt` `(1, 0, 1)`,
identity Hecke operators, Frobenius eigenvalues `1` in degree `0` and `2` in degree `2`). -/
@[expose] public def nonConcentratedCurveComplexCohomology : GradedCohomologyRep ℂ 1 where
  rankAt := projectiveLineRank
  heckeOp _ := 1
  frobOp
    | ⟨0, _⟩ => Matrix.diagonal (fun _ ↦ 1)
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => Matrix.diagonal (fun _ ↦ 2)
  comm_hecke_frob _ := by
    simp only [one_mul, mul_one]

/-- Sharpness counterexample for `IsMiddleConcentrated`: without middle concentration,
`nonConcentratedCurveComplexCohomology` (`d = 1` curve with non-vanishing `H^0, H^2`) has
alternating trace `(-1)^0 * satakePowerTrace r = 1 + 2^r` for every `r : ℕ`, yet its middle-degree
trace vanishes (`0 ≠ 1 + 2^r`). -/
public theorem exists_nonConcentrated_middleCohomology_ne_satake :
    ∃ (C : GradedCohomologyRep ℂ 1) (S : UnramifiedSatakeParam ℂ 2),
      C.rankAt 0 = 1 ∧
        C.rankAt 2 = 1 ∧
        ¬ C.IsMiddleConcentrated ∧
        (∀ r : ℕ, alternatingHeckeFrobTrace C r = (-1 : ℂ) ^ 0 * S.satakePowerTrace r) ∧
        (∀ r : ℕ, S.satakePowerTrace r = 1 + (2 : ℂ) ^ r) ∧
        (∀ r : ℕ, degreeHeckeFrobTrace C (middleIndex 1) r = 0) ∧
        (∀ r : ℕ, degreeHeckeFrobTrace C (middleIndex 1) r ≠ S.satakePowerTrace r) := by
  let S : UnramifiedSatakeParam ℂ 2 :=
    { alpha := ![1, 2]
      alpha_ne_zero := fun i ↦ by
        fin_cases i
        all_goals norm_num }
  have hSat : ∀ r : ℕ, S.satakePowerTrace r = 1 + (2 : ℂ) ^ r := by
    intro r
    change (∑ i : Fin 2, (S.alpha i) ^ r) = 1 + (2 : ℂ) ^ r
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, S]
  have hMidZero : ∀ r : ℕ,
      degreeHeckeFrobTrace nonConcentratedCurveComplexCohomology (middleIndex 1) r = 0 := by
    intro r
    change ((1 : Matrix (Fin 0) (Fin 0) ℂ) * (0 : Matrix (Fin 0) (Fin 0) ℂ) ^ r).trace = 0
    simp only [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty]
  refine ⟨nonConcentratedCurveComplexCohomology, S, rfl, rfl, ?_, ?_, hSat, hMidZero, ?_⟩
  · intro hMid
    have h0Ne : (0 : Fin (2 * 1 + 1)) ≠ middleIndex 1 := by
      intro hEq
      have hVal : (0 : ℕ) = 1 := congrArg Fin.val hEq
      omega
    have hZeroMat : nonConcentratedCurveComplexCohomology.heckeOp 0 = 0 := hMid 0 h0Ne
    change (1 : Matrix (Fin 1) (Fin 1) ℂ) = 0 at hZeroMat
    have hEntry : (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by
      rw [hZeroMat]
    norm_num at hEntry
  · intro r
    rw [hSat r]
    change (∑ i : Fin (2 * 1 + 1),
      (-1 : ℂ) ^ (i : ℕ) * degreeHeckeFrobTrace nonConcentratedCurveComplexCohomology i r) =
      (-1 : ℂ) ^ 0 * (1 + (2 : ℂ) ^ r)
    rw [Fin.sum_univ_three]
    have h0 : degreeHeckeFrobTrace nonConcentratedCurveComplexCohomology 0 r = 1 := by
      change ((1 : Matrix (Fin 1) (Fin 1) ℂ) *
        (Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℂ))) ^ r).trace = 1
      rw [one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal, Finset.univ_unique,
        Finset.sum_singleton, Pi.pow_apply, one_pow]
    have h1 : degreeHeckeFrobTrace nonConcentratedCurveComplexCohomology 1 r = 0 := hMidZero r
    have h2 : degreeHeckeFrobTrace nonConcentratedCurveComplexCohomology 2 r = (2 : ℂ) ^ r := by
      change ((1 : Matrix (Fin 1) (Fin 1) ℂ) *
        (Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℂ))) ^ r).trace = (2 : ℂ) ^ r
      rw [one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal, Finset.univ_unique,
        Finset.sum_singleton, Pi.pow_apply]
    rw [h0, h1, h2]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  · intro r
    rw [hMidZero r, hSat r]
    intro hEq
    have hNatCast : ((1 + 2 ^ r : ℕ) : ℂ) = 0 := by
      push_cast
      exact hEq.symm
    have hPos : 1 + 2 ^ r ≠ 0 := by positivity
    exact Nat.cast_ne_zero.mpr hPos hNatCast

/-- Concrete middle-concentrated `d = 2` cohomology representation over `ℂ` whose degree-`1`
alternating trace equals `2`, matching `kottwitzPelPointTrace` of `skewEndoscopicSwapPelFamily`. -/
@[expose] public def obstructedEndoscopicCohomology : GradedCohomologyRep ℂ 2 where
  rankAt := cuspidalMiddleSurfaceRank
  heckeOp
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => 0
  frobOp
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => 1
  comm_hecke_frob i := by
    rcases i with ⟨_ | _ | _ | _ | _ | k, hi⟩
    · simp only [zero_mul, mul_zero]
    · rfl
    · rfl
    · rfl
    · simp only [zero_mul, mul_zero]
    · omega

/-- Sharpness counterexample for vanishing Kottwitz obstructions: pairing the `m = 2` obstructed
PEL family `skewEndoscopicSwapPelFamily` (`ζ = -1`) with `obstructedEndoscopicCohomology` satisfies
`alternatingHeckeFrobTrace C 1 = kottwitzPelPointTrace = 2`, whereas both the normalized dominant
`k = 0` orbital term (`3 / 2`) and the unfiltered Hasse-principle sum (`3`) strictly fail to match
`alternatingHeckeFrobTrace C 1`. -/
public theorem exists_endoscopicObstruction_dominant_ne_alternating :
    ∃ (C : GradedCohomologyRep ℂ 2)
      (fam : Fin 2 →
        PelKottwitzTripleEntry ℤ (ℤ × ℤ)
          (Multiplicative (ZMod 3)) (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) 2 2),
      (fam 1).obstruction ≠ 0 ∧
        alternatingHeckeFrobTrace C 1 = 2 ∧
        alternatingHeckeFrobTrace C 1 =
          kottwitzPelPointTrace 2 (-1)
            (swapProductOrbitalFactor.atDegreeWithTest 1 swapProductOrbitalFactor.twistedTestAtP)
            Finset.univ
            (fun i ↦ (fam i).frobIterate swapProductOrbitalFactor.sigmaAtP 1) ∧
        (2 : ℂ)⁻¹ *
          kappaEndoscopicOrbitalSum 2 (-1) swapProductOrbitalFactor Finset.univ fam 0 = 3 / 2 ∧
        (∑ i ∈ (Finset.univ : Finset (Fin 2)),
          pelIsogenyContribution swapProductOrbitalFactor (fam i)) = 3 ∧
        alternatingHeckeFrobTrace C 1 ≠
          (2 : ℂ)⁻¹ *
            kappaEndoscopicOrbitalSum 2 (-1) swapProductOrbitalFactor Finset.univ fam 0 ∧
        alternatingHeckeFrobTrace C 1 ≠
          ∑ i ∈ (Finset.univ : Finset (Fin 2)),
            pelIsogenyContribution swapProductOrbitalFactor (fam i) := by
  have hMid : obstructedEndoscopicCohomology.IsMiddleConcentrated := by
    intro i hi
    rcases i with ⟨_ | _ | _ | _ | _ | k, hlt⟩
    · rfl
    · rfl
    · exact absurd rfl hi
    · rfl
    · rfl
    · omega
  have hAlt : alternatingHeckeFrobTrace obstructedEndoscopicCohomology 1 = 2 := by
    rw [alternatingHeckeFrobTrace_eq_middle obstructedEndoscopicCohomology hMid 1,
      degreeHeckeFrobTrace_of_diagonal obstructedEndoscopicCohomology (middleIndex 2)
        (fun _ ↦ 1) (fun _ ↦ 1) Matrix.diagonal_one.symm Matrix.diagonal_one.symm 1]
    change (-1 : ℂ) ^ 2 * (∑ _j : Fin 2, (1 : ℂ) * (1 : ℂ) ^ 1) = 2
    norm_num
  have hc0 :
      pelIsogenyContribution swapProductOrbitalFactor (skewEndoscopicSwapPelFamily 0) = 2 := by
    have hVol : (skewEndoscopicSwapPelFamily 0).centralizerVol =
        2 * (endoscopicSwapPelFamily 0).centralizerVol := by
      change (4 : ℂ) = 2 * 2
      norm_num
    have hAway : (skewEndoscopicSwapPelFamily 0).awayElem =
        (endoscopicSwapPelFamily 0).awayElem := rfl
    have hCryst : (skewEndoscopicSwapPelFamily 0).crystElem =
        (endoscopicSwapPelFamily 0).crystElem := rfl
    have hlin :
        pelIsogenyContribution swapProductOrbitalFactor (skewEndoscopicSwapPelFamily 0) =
          2 * pelIsogenyContribution swapProductOrbitalFactor (endoscopicSwapPelFamily 0) := by
      rw [(pelIsogenyContribution_eq_div_prod swapProductOrbitalFactor
            (skewEndoscopicSwapPelFamily 0)).1,
        (pelIsogenyContribution_eq_div_prod swapProductOrbitalFactor
          (endoscopicSwapPelFamily 0)).1, hVol, hAway, hCryst]
      ring
    rw [hlin, endoscopicSwapPelFamily_contrib 0, mul_one]
  have hc1 :
      pelIsogenyContribution swapProductOrbitalFactor (skewEndoscopicSwapPelFamily 1) = 1 :=
    endoscopicSwapPelFamily_contrib 1
  have hNaive :
      (∑ i ∈ (Finset.univ : Finset (Fin 2)),
        pelIsogenyContribution swapProductOrbitalFactor (skewEndoscopicSwapPelFamily i)) = 3 := by
    rw [Fin.sum_univ_two, hc0, hc1]
    norm_num
  have hk0 :
      kappaEndoscopicOrbitalSum 2 (-1) swapProductOrbitalFactor
        Finset.univ skewEndoscopicSwapPelFamily 0 = 3 := by
    rw [kappaEndoscopicOrbitalSum_zero, hNaive]
  have hPelTrace :
      kottwitzPelPointTrace 2 (-1) swapProductOrbitalFactor
        Finset.univ skewEndoscopicSwapPelFamily = 2 := by
    rw [kottwitzPelPointTrace_eq_sum_filter 2 isPrimitiveRoot_neg_one_complex,
      Finset.sum_filter, Fin.sum_univ_two, hc0, hc1]
    have hob0 : (skewEndoscopicSwapPelFamily 0).obstruction = 0 := rfl
    have hob1 : (skewEndoscopicSwapPelFamily 1).obstruction ≠ 0 := by decide
    simp [hob0, hob1]
  have hFamIter :
      (fun i ↦ (skewEndoscopicSwapPelFamily i).frobIterate swapProductOrbitalFactor.sigmaAtP 1) =
        skewEndoscopicSwapPelFamily := by
    funext i
    exact (skewEndoscopicSwapPelFamily i).frobIterate_one swapProductOrbitalFactor.sigmaAtP
  refine ⟨obstructedEndoscopicCohomology, skewEndoscopicSwapPelFamily, by decide, hAlt, ?_, ?_,
    hNaive, ?_, ?_⟩
  · rw [swapProductOrbitalFactor.atDegreeWithTest_one, hFamIter, hAlt, hPelTrace]
  · rw [hk0]
    norm_num
  · rw [hAlt, hk0]
    norm_num
  · rw [hAlt, hNaive]
    norm_num

end PaperLib.NumberTheory.GaloisRepresentation
