/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.Renyi.Coincidence
public import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
public import PaperLib.LinearAlgebra.QuantumInformation.MutuallyUnbiasedBases

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Trace

/-!
# Ballester–Wehner Complete-MUB Rényi-2 Uncertainty and BBRV Prime-Dimension MUBs

This module develops two foundational components of mutually unbiased basis (MUB) theory in
finite-dimensional complex Hilbert spaces:

1. **Unitary column orthonormal bases and outcome coincidence probabilities**
   (`QuantumInformation.orthonormalBasisOfUnitary`, `QuantumInformation.basisOutcomePMF`,
   `QuantumInformation.basisSetCoincidenceProb`, `QuantumInformation.basisSetCoincidenceEntropy`),
   bridging unitary matrices, `OrthonormalBasis`, `Set`-based `IsOrthonormalBasisSet`, and base-2
   Rényi-2 coincidence entropy.
2. **The Ballester–Wehner complete-MUB Rényi-2 uncertainty relation**: for any complete family of
   `d + 1` pairwise mutually unbiased bases in a `d`-dimensional complex Hilbert space `E` (`d ≥ 1`)
   and any normalized state `ψ : E`, the total coincidence probability satisfies the exact identity
   `∑ m, ∑ k, ‖⟪b m k, ψ⟫_ℂ‖ ^ 4 = 2`, yielding the tight entropy lower bound
   `∑ m, H₂(pₘ) ≥ (d + 1) log₂((d + 1) / 2)` with equality iff every basis distribution has
   coincidence probability `2 / (d + 1)`.
3. **The Bandyopadhyay–Boykin–Roychowdhury–Vatan (BBRV) Weyl–Heisenberg MUB construction**:
   discrete Fourier matrices `Matrix.dftZMod`, quadratic chirp phases `Matrix.bbrvPhase`, and the
   unitary eigenvector bases `Matrix.bbrvUnitary` of `X Z^k` on `EuclideanSpace ℂ (ZMod p)`,
   forming a complete MUB set of `p + 1` bases whenever `p` is prime, together with the general
   biunimodular property of `Matrix.bbrvPhase d 1` against `Matrix.dftZMod d` for all `d ≥ 1`.

## Main declarations

- `QuantumInformation.orthonormalBasisOfUnitary`,
  `QuantumInformation.orthonormalBasisOfUnitary_apply`,
  `QuantumInformation.inner_orthonormalBasisOfUnitary`,
  `QuantumInformation.isOrthonormalBasisSet_range_orthonormalBasisOfUnitary`,
  `QuantumInformation.areMutuallyUnbiased_orthonormalBasisOfUnitary_iff`.
- `QuantumInformation.basisOutcomePMF`, `QuantumInformation.basisOutcomePMF_def`,
  `QuantumInformation.basisOutcomePMF_apply`, `QuantumInformation.toReal_basisOutcomePMF_apply`,
  `QuantumInformation.pmfCoincidenceProb_basisOutcomePMF`,
  `QuantumInformation.pmfCoincidenceEntropy_basisOutcomePMF`,
  `QuantumInformation.basisSetCoincidenceProb`, `QuantumInformation.basisSetCoincidenceProb_def`,
  `QuantumInformation.basisSetCoincidenceProb_range`,
  `QuantumInformation.basisSetCoincidenceProb_pos`,
  `QuantumInformation.basisSetCoincidenceProb_le_one`,
  `QuantumInformation.inv_finrank_le_basisSetCoincidenceProb`,
  `QuantumInformation.basisSetCoincidenceEntropy`,
  `QuantumInformation.basisSetCoincidenceEntropy_def`,
  `QuantumInformation.basisSetCoincidenceEntropy_range`,
  `QuantumInformation.basisSetCoincidenceEntropy_nonneg`.
- `QuantumInformation.sum_sum_norm_inner_pow_four_of_pairwise_areMutuallyUnbiased`,
  `QuantumInformation.ballesterWehner_renyi_two_ineq`,
  `QuantumInformation.ballesterWehner_renyi_two_eq_iff`,
  `QuantumInformation.sum_basisSetCoincidenceProb_of_isCompleteMUBSet`,
  `QuantumInformation.isCompleteMUBSet_ballesterWehner_ineq`,
  `QuantumInformation.isCompleteMUBSet_ballesterWehner_eq_iff`.
- `Matrix.dftZMod`, `Matrix.dftZMod_def`, `Matrix.dftZMod_apply`,
  `Matrix.dftZMod_conjTranspose_mul_self`, `Matrix.dftZMod_mul_conjTranspose_self`,
  `Matrix.dftZMod_mem_unitaryGroup`, `Matrix.bbrvPhase`, `Matrix.bbrvPhase_def`,
  `Matrix.bbrvPhase_apply`, `Matrix.norm_bbrvPhase`, `Matrix.star_mul_bbrvPhase_add_one`,
  `Matrix.bbrvUnitary`, `Matrix.bbrvUnitary_def`, `Matrix.bbrvUnitary_apply`,
  `Matrix.bbrvUnitary_zero`, `Matrix.bbrvUnitary_mem_unitaryGroup`,
  `Matrix.weylHeisenberg_mul_bbrvUnitary`,
  `Matrix.norm_conjTranspose_bbrvUnitary_mul_bbrvUnitary_of_isUnit`,
  `Matrix.norm_dftZMod_conjTranspose_mulVec_bbrvPhase`,
  `Matrix.norm_dftZMod_mulVec_star_bbrvPhase`,
  `QuantumInformation.bbrvBasis`, `QuantumInformation.bbrvBasis_none`,
  `QuantumInformation.bbrvBasis_some`, `QuantumInformation.pairwise_areMutuallyUnbiased_bbrvBasis`,
  `QuantumInformation.isCompleteMUBSet_bbrvBasis`.
-/

public section

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

/-! ### 1. Orthonormal bases from unitaries and quantum outcome coincidence distributions -/

namespace QuantumInformation

section UnitaryOrthonormalBases

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma unitary_col_orthonormal (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Orthonormal ℂ (fun j : ι ↦ WithLp.toLp 2 (fun i : ι ↦ U i j)) := by
  have hUm : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  rw [orthonormal_iff_ite]
  intro j k
  have hjk := congrFun (congrFun hUm j) k
  rw [Matrix.mul_apply, Matrix.one_apply] at hjk
  simpa [PiLp.inner_apply, Matrix.conjTranspose_apply, mul_comm] using hjk

private lemma unitary_col_span_top (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ⊤ ≤ Submodule.span ℂ (Set.range (fun j : ι ↦ WithLp.toLp 2 (fun i : ι ↦ U i j))) := by
  have hli : LinearIndependent ℂ (fun j : ι ↦ WithLp.toLp 2 (fun i : ι ↦ U i j)) :=
    (unitary_col_orthonormal U hU).linearIndependent
  have hcard : Fintype.card ι = Module.finrank ℂ (EuclideanSpace ℂ ι) := by
    rw [finrank_euclideanSpace]
  exact (hli.span_eq_top_of_card_eq_finrank' hcard).ge

/-- The `OrthonormalBasis` of `EuclideanSpace ℂ ι` formed by the columns of a unitary matrix
`U ∈ Matrix.unitaryGroup ι ℂ`. -/
noncomputable def orthonormalBasisOfUnitary (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) :=
  OrthonormalBasis.mk (unitary_col_orthonormal U hU) (unitary_col_span_top U hU)

/-- Coordinate evaluation of column `j` of `QuantumInformation.orthonormalBasisOfUnitary`. -/
@[simp, grind =]
theorem orthonormalBasisOfUnitary_apply (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (j i : ι) :
    (orthonormalBasisOfUnitary U hU j) i = U i j := by
  simp [orthonormalBasisOfUnitary]

/-- Inner product between columns of two unitary column bases equals `(U₁ᴴ * U₂) j k`. -/
theorem inner_orthonormalBasisOfUnitary (U₁ U₂ : Matrix ι ι ℂ)
    (h₁ : U₁ ∈ Matrix.unitaryGroup ι ℂ) (h₂ : U₂ ∈ Matrix.unitaryGroup ι ℂ) (j k : ι) :
    ⟪orthonormalBasisOfUnitary U₁ h₁ j, orthonormalBasisOfUnitary U₂ h₂ k⟫_ℂ = (U₁ᴴ * U₂) j k := by
  simp [PiLp.inner_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]

/-- The range of `QuantumInformation.orthonormalBasisOfUnitary U hU` is an orthonormal basis set
of `EuclideanSpace ℂ ι`. -/
theorem isOrthonormalBasisSet_range_orthonormalBasisOfUnitary (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    IsOrthonormalBasisSet (EuclideanSpace ℂ ι) (Set.range (orthonormalBasisOfUnitary U hU)) :=
  isOrthonormalBasisSet_range_orthonormalBasis (orthonormalBasisOfUnitary U hU)

/-- Unitary column bases of `U₁` and `U₂` are mutually unbiased if and only if `ι` is nonempty and
every entry of `U₁ᴴ * U₂` has norm `(Real.sqrt (Fintype.card ι))⁻¹`. -/
theorem areMutuallyUnbiased_orthonormalBasisOfUnitary_iff (U₁ U₂ : Matrix ι ι ℂ)
    (h₁ : U₁ ∈ Matrix.unitaryGroup ι ℂ) (h₂ : U₂ ∈ Matrix.unitaryGroup ι ℂ) :
    AreMutuallyUnbiased (EuclideanSpace ℂ ι)
      (Set.range (orthonormalBasisOfUnitary U₁ h₁))
      (Set.range (orthonormalBasisOfUnitary U₂ h₂)) ↔
      Nonempty ι ∧ ∀ j k : ι, ‖(U₁ᴴ * U₂) j k‖ = (Real.sqrt (Fintype.card ι))⁻¹ := by
  rw [areMutuallyUnbiased_iff, finrank_euclideanSpace, Fintype.card_pos_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [iff_true_intro (isOrthonormalBasisSet_range_orthonormalBasisOfUnitary U₁ h₁),
    iff_true_intro (isOrthonormalBasisSet_range_orthonormalBasisOfUnitary U₂ h₂),
    true_and, true_and]
  constructor
  · intro h j k
    simpa only [inner_orthonormalBasisOfUnitary] using
      h _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
  · rintro h _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
    simpa only [inner_orthonormalBasisOfUnitary] using h j k

end UnitaryOrthonormalBases

section QuantumOutcomePMF

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Born-rule measurement probability distribution on `ι` induced by measuring a normalized state
`ψ : E` (`‖ψ‖ = 1`) in an orthonormal basis `b : OrthonormalBasis ι ℂ E`. -/
noncomputable def basisOutcomePMF [Fintype ι] (b : OrthonormalBasis ι ℂ E) {ψ : E}
    (hψ : IsNormalizedState ψ) : PMF ι :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (‖⟪b i, ψ⟫_ℂ‖ ^ 2)) <| by
    have hsum_real : ∑ i : ι, ‖⟪b i, ψ⟫_ℂ‖ ^ 2 = 1 := by
      have h := b.sum_sq_norm_inner_right ψ
      rw [hψ, one_pow] at h
      exact h
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), hsum_real, ENNReal.ofReal_one]

/-- Definitional equation for `QuantumInformation.basisOutcomePMF`. -/
theorem basisOutcomePMF_def [Fintype ι] (b : OrthonormalBasis ι ℂ E) {ψ : E}
    (hψ : IsNormalizedState ψ) :
    basisOutcomePMF b hψ = PMF.ofFintype (fun i ↦ ENNReal.ofReal (‖⟪b i, ψ⟫_ℂ‖ ^ 2)) (by
      have hsum_real : ∑ i : ι, ‖⟪b i, ψ⟫_ℂ‖ ^ 2 = 1 := by
        have h := b.sum_sq_norm_inner_right ψ
        rw [hψ, one_pow] at h
        exact h
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), hsum_real,
        ENNReal.ofReal_one]) := by
  rfl

/-- Outcome probability at basis element `i` under `QuantumInformation.basisOutcomePMF`. -/
@[simp, grind =]
theorem basisOutcomePMF_apply [Fintype ι] (b : OrthonormalBasis ι ℂ E) {ψ : E}
    (hψ : IsNormalizedState ψ) (i : ι) :
    basisOutcomePMF b hψ i = ENNReal.ofReal (‖⟪b i, ψ⟫_ℂ‖ ^ 2) := by
  rfl

/-- Real-valued Born probability `(basisOutcomePMF b hψ i).toReal = ‖⟪b i, ψ⟫_ℂ‖ ^ 2`. -/
theorem toReal_basisOutcomePMF_apply [Fintype ι] (b : OrthonormalBasis ι ℂ E) {ψ : E}
    (hψ : IsNormalizedState ψ) (i : ι) :
    (basisOutcomePMF b hψ i).toReal = ‖⟪b i, ψ⟫_ℂ‖ ^ 2 := by
  rw [basisOutcomePMF_apply, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Coincidence probability of `basisOutcomePMF b hψ` equals `∑ i, ‖⟪b i, ψ⟫_ℂ‖ ^ 4`. -/
theorem pmfCoincidenceProb_basisOutcomePMF [Fintype ι] (b : OrthonormalBasis ι ℂ E) {ψ : E}
    (hψ : IsNormalizedState ψ) :
    InformationTheory.pmfCoincidenceProb (basisOutcomePMF b hψ) =
      ∑ i : ι, ‖⟪b i, ψ⟫_ℂ‖ ^ 4 := by
  rw [InformationTheory.pmfCoincidenceProb_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toReal_basisOutcomePMF_apply]
  ring

/-- Base-2 Rényi-2 coincidence entropy of `basisOutcomePMF b hψ`. -/
theorem pmfCoincidenceEntropy_basisOutcomePMF [Fintype ι] (b : OrthonormalBasis ι ℂ E) {ψ : E}
    (hψ : IsNormalizedState ψ) :
    InformationTheory.pmfCoincidenceEntropy (basisOutcomePMF b hψ) =
      -Real.logb 2 (∑ i : ι, ‖⟪b i, ψ⟫_ℂ‖ ^ 4) := by
  rw [InformationTheory.pmfCoincidenceEntropy_def, pmfCoincidenceProb_basisOutcomePMF]

/-- Measurement coincidence probability `∑' u : M, ‖⟪(u : E), ψ⟫_ℂ‖ ^ 4` of a state `ψ : E` with
respect to an orthonormal basis set `M : Set E`. -/
noncomputable def basisSetCoincidenceProb (M : Set E) (ψ : E) : ℝ :=
  ∑' u : M, ‖⟪(u : E), ψ⟫_ℂ‖ ^ 4

/-- Definitional unfolding of `QuantumInformation.basisSetCoincidenceProb`. -/
theorem basisSetCoincidenceProb_def (M : Set E) (ψ : E) :
    basisSetCoincidenceProb M ψ = ∑' u : M, ‖⟪(u : E), ψ⟫_ℂ‖ ^ 4 := by
  rfl

/-- When `M = Set.range b` for a finite `OrthonormalBasis ι ℂ E`, `basisSetCoincidenceProb M ψ`
reduces to `∑ i, ‖⟪b i, ψ⟫_ℂ‖ ^ 4` and coincides with `pmfCoincidenceProb (basisOutcomePMF b hψ)`.
-/
theorem basisSetCoincidenceProb_range [Fintype ι] (b : OrthonormalBasis ι ℂ E) (ψ : E) :
    basisSetCoincidenceProb (Set.range b) ψ = ∑ i : ι, ‖⟪b i, ψ⟫_ℂ‖ ^ 4 := by
  rw [basisSetCoincidenceProb_def]
  let e : ι ≃ Set.range b :=
    Equiv.ofBijective (fun i ↦ ⟨b i, ⟨i, rfl⟩⟩) ⟨fun i j hij ↦ by
      exact b.toBasis.linearIndependent.injective (congrArg Subtype.val hij),
      fun ⟨u, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
  calc ∑' u : Set.range b, ‖⟪(u : E), ψ⟫_ℂ‖ ^ 4
      = ∑' i : ι, ‖⟪b i, ψ⟫_ℂ‖ ^ 4 :=
          (e.tsum_eq (fun u : Set.range b ↦ ‖⟪(u : E), ψ⟫_ℂ‖ ^ 4)).symm
    _ = ∑ i : ι, ‖⟪b i, ψ⟫_ℂ‖ ^ 4 := tsum_fintype _

/-- Base-2 Rényi-2 coincidence entropy `-log₂(basisSetCoincidenceProb M ψ)` of a state `ψ` in an
orthonormal basis set `M`. -/
noncomputable def basisSetCoincidenceEntropy (M : Set E) (ψ : E) : ℝ :=
  -Real.logb 2 (basisSetCoincidenceProb M ψ)

/-- Definitional unfolding of `QuantumInformation.basisSetCoincidenceEntropy`. -/
theorem basisSetCoincidenceEntropy_def (M : Set E) (ψ : E) :
    basisSetCoincidenceEntropy M ψ = -Real.logb 2 (basisSetCoincidenceProb M ψ) := by
  rfl

/-- When `M = Set.range b` for a normalized state `ψ`, `basisSetCoincidenceEntropy M ψ` equals
`pmfCoincidenceEntropy (basisOutcomePMF b hψ)`. -/
theorem basisSetCoincidenceEntropy_range [Fintype ι] (b : OrthonormalBasis ι ℂ E) {ψ : E}
    (hψ : IsNormalizedState ψ) :
    basisSetCoincidenceEntropy (Set.range b) ψ =
      InformationTheory.pmfCoincidenceEntropy (basisOutcomePMF b hψ) := by
  rw [basisSetCoincidenceEntropy_def, basisSetCoincidenceProb_range,
    pmfCoincidenceEntropy_basisOutcomePMF]

section CoincidenceBounds

variable [FiniteDimensional ℂ E]

/-- On an orthonormal basis set `M` of a finite-dimensional complex inner product space, the
coincidence probability of any normalized state `ψ` is strictly positive. -/
theorem basisSetCoincidenceProb_pos {M : Set E} (hM : IsOrthonormalBasisSet E M)
    {ψ : E} (hψ : IsNormalizedState ψ) :
    0 < basisSetCoincidenceProb M ψ := by
  obtain ⟨b, rfl⟩ := (isOrthonormalBasisSet_iff_exists_orthonormalBasis M).mp hM
  rw [basisSetCoincidenceProb_range, ← pmfCoincidenceProb_basisOutcomePMF b hψ]
  exact InformationTheory.pmfCoincidenceProb_pos (basisOutcomePMF b hψ)

/-- On an orthonormal basis set `M`, the coincidence probability of a normalized state is at most
`1`. -/
theorem basisSetCoincidenceProb_le_one {M : Set E} (hM : IsOrthonormalBasisSet E M)
    {ψ : E} (hψ : IsNormalizedState ψ) :
    basisSetCoincidenceProb M ψ ≤ 1 := by
  obtain ⟨b, rfl⟩ := (isOrthonormalBasisSet_iff_exists_orthonormalBasis M).mp hM
  rw [basisSetCoincidenceProb_range, ← pmfCoincidenceProb_basisOutcomePMF b hψ]
  exact InformationTheory.pmfCoincidenceProb_le_one (basisOutcomePMF b hψ)

/-- Cauchy–Schwarz lower bound on `basisSetCoincidenceProb M ψ` for a normalized state `ψ` when
`0 < Module.finrank ℂ E`. -/
theorem inv_finrank_le_basisSetCoincidenceProb (hd : 0 < Module.finrank ℂ E) {M : Set E}
    (hM : IsOrthonormalBasisSet E M) {ψ : E} (hψ : IsNormalizedState ψ) :
    (Module.finrank ℂ E : ℝ)⁻¹ ≤ basisSetCoincidenceProb M ψ := by
  obtain ⟨b, rfl⟩ := (isOrthonormalBasisSet_iff_exists_orthonormalBasis M).mp hM
  have : Nonempty (Fin (Module.finrank ℂ E)) := ⟨⟨0, hd⟩⟩
  rw [basisSetCoincidenceProb_range, ← pmfCoincidenceProb_basisOutcomePMF b hψ]
  simpa [Fintype.card_fin] using
    InformationTheory.inv_card_le_pmfCoincidenceProb (basisOutcomePMF b hψ)

/-- Base-2 Rényi-2 coincidence entropy of a normalized state in an orthonormal basis set is
nonnegative. -/
theorem basisSetCoincidenceEntropy_nonneg {M : Set E} (hM : IsOrthonormalBasisSet E M)
    {ψ : E} (hψ : IsNormalizedState ψ) :
    0 ≤ basisSetCoincidenceEntropy M ψ := by
  obtain ⟨b, rfl⟩ := (isOrthonormalBasisSet_iff_exists_orthonormalBasis M).mp hM
  rw [basisSetCoincidenceEntropy_range b hψ]
  exact InformationTheory.pmfCoincidenceEntropy_nonneg (basisOutcomePMF b hψ)

end CoincidenceBounds

end QuantumOutcomePMF

/-! ### 2. Ballester–Wehner complete-MUB Rényi-2 uncertainty relation -/

section BallesterWehner

private noncomputable def tracelessProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : E) : E →ₗ[ℂ] E :=
  (InnerProductSpace.rankOne ℂ u u).toLinearMap -
    ((Module.finrank ℂ E : ℂ)⁻¹) • (LinearMap.id : E →ₗ[ℂ] E)

private lemma trace_tracelessProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (hd : 0 < Module.finrank ℂ E) {u : E} (hu : ‖u‖ = 1) :
    (tracelessProj u).trace ℂ E = 0 := by
  have hdC : (Module.finrank ℂ E : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [tracelessProj, map_sub, LinearMap.map_smul, InnerProductSpace.trace_rankOne,
    LinearMap.trace_id, inner_self_eq_norm_sq_to_K, hu]
  simp [hdC]

private lemma trace_tracelessProj_comp_tracelessProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (hd : 0 < Module.finrank ℂ E)
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (tracelessProj u ∘ₗ tracelessProj v).trace ℂ E =
      ((‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) - (Module.finrank ℂ E : ℂ)⁻¹ := by
  have hdC : (Module.finrank ℂ E : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let Pu := (InnerProductSpace.rankOne ℂ u u).toLinearMap
  let Pv := (InnerProductSpace.rankOne ℂ v v).toLinearMap
  let c : ℂ := (Module.finrank ℂ E : ℂ)⁻¹
  have hPu_tr : Pu.trace ℂ E = 1 := by
    rw [show Pu = (InnerProductSpace.rankOne ℂ u u).toLinearMap from rfl,
      InnerProductSpace.trace_rankOne, inner_self_eq_norm_sq_to_K, hu]
    simp
  have hPv_tr : Pv.trace ℂ E = 1 := by
    rw [show Pv = (InnerProductSpace.rankOne ℂ v v).toLinearMap from rfl,
      InnerProductSpace.trace_rankOne, inner_self_eq_norm_sq_to_K, hv]
    simp
  have hPuPv_comp : Pu ∘ₗ Pv = ⟪u, v⟫_ℂ • (InnerProductSpace.rankOne ℂ u v).toLinearMap := by
    ext x
    simp [Pu, Pv, smul_smul, mul_comm]
  have hPuPv_tr : (Pu ∘ₗ Pv).trace ℂ E = ((‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hPuPv_comp, LinearMap.map_smul, InnerProductSpace.trace_rankOne, smul_eq_mul,
      ← inner_conj_symm v u, RCLike.mul_conj]
    push_cast; rfl
  have hcomp : tracelessProj u ∘ₗ tracelessProj v =
      Pu ∘ₗ Pv - c • Pu - c • Pv + (c * c) • (LinearMap.id : E →ₗ[ℂ] E) := by
    ext x
    have htr (w : E) :
        tracelessProj w = (InnerProductSpace.rankOne ℂ w w).toLinearMap - c • LinearMap.id := rfl
    rw [LinearMap.comp_apply, htr u, htr v]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.comp_apply, map_sub, map_smul]
    dsimp only [Pu, Pv]
    module
  rw [hcomp, map_add, map_sub, map_sub, LinearMap.map_smul, LinearMap.map_smul,
    LinearMap.map_smul, LinearMap.trace_id, hPuPv_tr, hPu_tr, hPv_tr]
  simp only [smul_eq_mul, mul_one, c]
  have hcancel : (Module.finrank ℂ E : ℂ)⁻¹ * (Module.finrank ℂ E : ℂ)⁻¹ *
      (Module.finrank ℂ E : ℂ) = (Module.finrank ℂ E : ℂ)⁻¹ := by
    field_simp [hdC]
  linear_combination hcancel

private lemma linearMap_comp_sum {R E ι : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]
    (A : E →ₗ[R] E) (s : Finset ι) (f : ι → E →ₗ[R] E) :
    A ∘ₗ (∑ i ∈ s, f i) = ∑ i ∈ s, A ∘ₗ f i := by
  ext x; simp [LinearMap.sum_apply, map_sum]

private lemma linearMap_sum_comp {R E ι : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]
    (s : Finset ι) (f : ι → E →ₗ[R] E) (B : E →ₗ[R] E) :
    (∑ i ∈ s, f i) ∘ₗ B = ∑ i ∈ s, f i ∘ₗ B := by
  ext x; simp [LinearMap.sum_apply]

/-- **Ballester–Wehner total coincidence identity**: for any complete family of `d + 1` pairwise
mutually unbiased orthonormal bases `b : α → OrthonormalBasis ι ℂ E` in a `d`-dimensional complex
inner product space `E` and any normalized state `ψ : E`, the sum of all squared outcome
probabilities equals `2`. -/
theorem sum_sum_norm_inner_pow_four_of_pairwise_areMutuallyUnbiased
    {E α ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype α] [Fintype ι] (b : α → OrthonormalBasis ι ℂ E)
    (hcard : Fintype.card α = Module.finrank ℂ E + 1)
    (hpair : Pairwise fun m m' ↦ AreMutuallyUnbiased E (Set.range (b m)) (Set.range (b m')))
    {ψ : E} (hψ : IsNormalizedState ψ) :
    ∑ m : α, ∑ k : ι, ‖⟪b m k, ψ⟫_ℂ‖ ^ 4 = 2 := by
  classical
  have hα_pos : 0 < Fintype.card α := by omega
  obtain ⟨m₀⟩ := Fintype.card_pos_iff.mp hα_pos
  have hd_pos : 0 < Module.finrank ℂ E := by
    have hα_nontriv : Nontrivial α := by
      rw [← Fintype.one_lt_card_iff_nontrivial]
      by_contra hle
      have hd0 : Module.finrank ℂ E = 0 := by omega
      have hψ_sub : Subsingleton E := Module.finrank_zero_iff.mp hd0
      have hψ0 : ψ = 0 := Subsingleton.elim ψ 0
      rw [isNormalizedState_iff, hψ0, norm_zero] at hψ
      exact zero_ne_one hψ
    obtain ⟨m₁, m₂, hm₁₂⟩ := exists_pair_ne α
    exact (hpair hm₁₂).finrank_pos
  have hι_card : Fintype.card ι = Module.finrank ℂ E := by
    rw [← Module.finrank_eq_card_basis (b m₀).toBasis]
  obtain ⟨k₀⟩ := Fintype.card_pos_iff.mp (hι_card ▸ hd_pos)
  let d : ℝ := Module.finrank ℂ E
  have hdR_pos : 0 < d := Nat.cast_pos.mpr hd_pos
  have hdC : (Module.finrank ℂ E : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let Q : α → ι → (E →ₗ[ℂ] E) := fun m k ↦ tracelessProj (b m k)
  let A : E →ₗ[ℂ] E := tracelessProj ψ
  have hQ_ker (m : α) (k : ι) : Q m k ∈ LinearMap.ker (LinearMap.trace ℂ E) :=
    trace_tracelessProj hd_pos ((b m).orthonormal.norm_eq_one k)
  have hA_ker : A ∈ LinearMap.ker (LinearMap.trace ℂ E) :=
    trace_tracelessProj hd_pos hψ
  have hQQ (m m' : α) (k k' : ι) :
      (Q m k ∘ₗ Q m' k').trace ℂ E =
        if m = m' then (if k = k' then 1 else 0) - (Module.finrank ℂ E : ℂ)⁻¹ else 0 := by
    rw [show Q m k = tracelessProj (b m k) from rfl,
      show Q m' k' = tracelessProj (b m' k') from rfl,
      trace_tracelessProj_comp_tracelessProj hd_pos ((b m).orthonormal.norm_eq_one k)
        ((b m').orthonormal.norm_eq_one k')]
    by_cases hmm' : m = m'
    · subst hmm'
      simp only [↓reduceIte]
      by_cases hkk' : k = k'
      · subst hkk'
        rw [inner_self_eq_norm_sq_to_K, (b m).orthonormal.norm_eq_one k]
        simp
      · rw [(b m).orthonormal.inner_eq_zero hkk']
        simp [hkk']
    · simp only [hmm', ↓reduceIte]
      have hnorm_sq : ‖⟪b m k, b m' k'⟫_ℂ‖ ^ 2 = (Module.finrank ℂ E : ℝ)⁻¹ := by
        have hmu := (areMutuallyUnbiased_iff_norm_sq _ _).mp (hpair hmm')
        exact hmu.2.2.2 _ ⟨k, rfl⟩ _ ⟨k', rfl⟩
      rw [hnorm_sq]
      simp
  let idx := α × { k : ι // k ≠ k₀ }
  let Qsub : idx → (E →ₗ[ℂ] E) := fun p ↦ Q p.1 p.2.1
  have hli : LinearIndependent ℂ Qsub := by
    rw [Fintype.linearIndependent_iff]
    intro f hf p
    have htr_eq (m' : α) (k' : ι) :
        ∑ p' : idx, f p' * (Q m' k' ∘ₗ Qsub p').trace ℂ E = 0 := by
      have h0 : (Q m' k' ∘ₗ ∑ p' : idx, f p' • Qsub p').trace ℂ E = 0 := by
        rw [hf, LinearMap.comp_zero, map_zero]
      rwa [linearMap_comp_sum, map_sum,
        Finset.sum_congr rfl (fun p' _ ↦ by
          rw [LinearMap.comp_smul, LinearMap.map_smul, smul_eq_mul])] at h0
    have hsum_k (m' : α) (k' : ι) :
        (∑ k : { k : ι // k ≠ k₀ }, f (m', k) *
          ((if k' = k.1 then (1 : ℂ) else 0) - (Module.finrank ℂ E : ℂ)⁻¹)) = 0 := by
      have htr := htr_eq m' k'
      rw [Fintype.sum_prod_type] at htr
      have hm_zero (m : α) (hm : m ≠ m') :
          (∑ k : { k : ι // k ≠ k₀ }, f (m, k) * (Q m' k' ∘ₗ Q m k.1).trace ℂ E) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [hQQ m' m k' k.1, hm.symm]
      rw [Finset.sum_eq_single m' (fun m _ hm ↦ hm_zero m hm)
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)] at htr
      simpa [Qsub, hQQ] using htr
    have h0 := hsum_k p.1 k₀
    have hsum_f : ∑ k : { k : ι // k ≠ k₀ }, f (p.1, k) = 0 := by
      have hsimp : ∑ k : { k : ι // k ≠ k₀ }, f (p.1, k) *
          ((if k₀ = k.1 then (1 : ℂ) else 0) - (Module.finrank ℂ E : ℂ)⁻¹) =
          -((Module.finrank ℂ E : ℂ)⁻¹ * ∑ k : { k : ι // k ≠ k₀ }, f (p.1, k)) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [k.2.symm, mul_comm]
      rw [hsimp, neg_eq_zero, mul_eq_zero] at h0
      exact h0.resolve_left (inv_ne_zero hdC)
    have hp := hsum_k p.1 p.2.1
    have hsplit : ∑ k : { k : ι // k ≠ k₀ }, f (p.1, k) *
        ((if p.2.1 = k.1 then (1 : ℂ) else 0) - (Module.finrank ℂ E : ℂ)⁻¹) =
        f p - (Module.finrank ℂ E : ℂ)⁻¹ * ∑ k : { k : ι // k ≠ k₀ }, f (p.1, k) := by
      have hterm (k : { k : ι // k ≠ k₀ }) : f (p.1, k) *
          ((if p.2.1 = k.1 then (1 : ℂ) else 0) - (Module.finrank ℂ E : ℂ)⁻¹) =
          (if k = p.2 then f p else 0) - (Module.finrank ℂ E : ℂ)⁻¹ * f (p.1, k) := by
        by_cases hkp : k = p.2
        · subst hkp; simp [mul_sub, mul_comm]
        · have hne : p.2.1 ≠ k.1 := fun h ↦ hkp (Subtype.ext h.symm)
          simp [hne, hkp, mul_comm]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', ← Finset.mul_sum]
      simp
    rw [hsplit, hsum_f, mul_zero, sub_zero] at hp
    exact hp
  let S : Submodule ℂ (E →ₗ[ℂ] E) := Submodule.span ℂ (Set.range Qsub)
  have hS_le : S ≤ LinearMap.ker (LinearMap.trace ℂ E) := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact hQ_ker p.1 p.2.1
  have hS_fin : Module.finrank ℂ S = Fintype.card idx := by
    rw [finrank_span_eq_card hli]
  have hidx_card : Fintype.card idx = Module.finrank ℂ E ^ 2 - 1 := by
    rw [Fintype.card_prod, hcard, Fintype.card_subtype_compl,
      show Fintype.card { x : ι // x = k₀ } = 1 from Fintype.card_unique, hι_card]
    have h1 : 1 ≤ Module.finrank ℂ E := hd_pos
    zify [h1, show 1 ≤ Module.finrank ℂ E ^ 2 from Nat.one_le_pow 2 _ hd_pos]
    ring
  have hker_fin : Module.finrank ℂ (LinearMap.ker (LinearMap.trace ℂ E)) =
      Module.finrank ℂ E ^ 2 - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (LinearMap.trace ℂ E)
    have htr_surj : LinearMap.range (LinearMap.trace ℂ E) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro z
      refine ⟨(z * (Module.finrank ℂ E : ℂ)⁻¹) • LinearMap.id, ?_⟩
      rw [LinearMap.map_smul, LinearMap.trace_id, smul_eq_mul, mul_assoc,
        inv_mul_cancel₀ hdC, mul_one]
    rw [htr_surj, finrank_top, Module.finrank_self, Module.finrank_linearMap, ← sq] at hrn
    omega
  have hS_eq : S = LinearMap.ker (LinearMap.trace ℂ E) :=
    Submodule.eq_of_le_of_finrank_le hS_le (by rw [hS_fin, hidx_card, hker_fin])
  have hA_mem : A ∈ S := hS_eq ▸ hA_ker
  rw [Submodule.mem_span_range_iff_exists_fun] at hA_mem
  obtain ⟨β, hβ⟩ := hA_mem
  let c : α → ι → ℂ := fun m k ↦ (A ∘ₗ Q m k).trace ℂ E
  have hc_val (m : α) (k : ι) :
      c m k = ((‖⟪ψ, b m k⟫_ℂ‖ ^ 2 - (Module.finrank ℂ E : ℝ)⁻¹ : ℝ) : ℂ) := by
    dsimp [c, A, Q]
    rw [trace_tracelessProj_comp_tracelessProj hd_pos hψ ((b m).orthonormal.norm_eq_one k)]
    push_cast; rfl
  have hc_sum (m : α) : ∑ k : ι, c m k = 0 := by
    have htr_sum : ∑ k : ι, (A ∘ₗ Q m k).trace ℂ E = (A ∘ₗ ∑ k : ι, Q m k).trace ℂ E := by
      rw [linearMap_comp_sum, map_sum]
    have hQ_sum : ∑ k : ι, Q m k = 0 := by
      simp only [Q, tracelessProj, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        hι_card]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hdC, one_smul]
      ext x
      have hsum_rank :
          ∑ k : ι, (InnerProductSpace.rankOne ℂ (b m k) (b m k)).toLinearMap x = x := by
        simpa using (b m).sum_repr' x
      simp only [LinearMap.sub_apply, LinearMap.zero_apply, LinearMap.id_apply,
        LinearMap.coe_sum, Finset.sum_apply, hsum_rank, sub_self]
    rw [show (∑ k : ι, c m k) = ∑ k : ι, (A ∘ₗ Q m k).trace ℂ E from rfl, htr_sum, hQ_sum,
      LinearMap.comp_zero, map_zero]
  let B : E →ₗ[ℂ] E := ∑ m : α, ∑ k : ι, c m k • Q m k
  have hBQ (m' : α) (k' : ι) : (B ∘ₗ Q m' k').trace ℂ E = c m' k' := by
    have h1 : B ∘ₗ Q m' k' = ∑ m : α, ∑ k : ι, c m k • (Q m k ∘ₗ Q m' k') := by
      simp only [B, linearMap_sum_comp, LinearMap.smul_comp]
    rw [h1, map_sum]
    simp_rw [map_sum, LinearMap.map_smul, smul_eq_mul, hQQ]
    have hm_zero (m : α) (hm : m ≠ m') :
        (∑ k : ι, c m k * if m = m' then (if k = k' then (1 : ℂ) else 0) -
          (Module.finrank ℂ E : ℂ)⁻¹ else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [hm]
    rw [Finset.sum_eq_single m' (fun m _ hm ↦ hm_zero m hm)
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hc_sum m', zero_mul, sub_zero]
    rw [Finset.sum_eq_single k' (fun k _ hk ↦ by simp [hk])
      (fun hk ↦ (hk (Finset.mem_univ _)).elim)]
    simp
  have hBA : (B ∘ₗ A).trace ℂ E = (A ∘ₗ A).trace ℂ E := by
    have hB_exp : (B ∘ₗ ∑ p : idx, β p • Qsub p).trace ℂ E =
        ∑ p : idx, β p * (B ∘ₗ Qsub p).trace ℂ E := by
      rw [linearMap_comp_sum, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by
        rw [LinearMap.comp_smul, LinearMap.map_smul, smul_eq_mul]
    have hA_exp : (A ∘ₗ ∑ p : idx, β p • Qsub p).trace ℂ E =
        ∑ p : idx, β p * (A ∘ₗ Qsub p).trace ℂ E := by
      rw [linearMap_comp_sum, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by
        rw [LinearMap.comp_smul, LinearMap.map_smul, smul_eq_mul]
    calc (B ∘ₗ A).trace ℂ E
        = (B ∘ₗ ∑ p : idx, β p • Qsub p).trace ℂ E := by rw [← hβ]
      _ = ∑ p : idx, β p * (B ∘ₗ Qsub p).trace ℂ E := hB_exp
      _ = ∑ p : idx, β p * (A ∘ₗ Qsub p).trace ℂ E := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          dsimp only [Qsub]
          rw [hBQ p.1 p.2.1]
      _ = (A ∘ₗ ∑ p : idx, β p • Qsub p).trace ℂ E := hA_exp.symm
      _ = (A ∘ₗ A).trace ℂ E := by rw [hβ]
  have hAB : (A ∘ₗ B).trace ℂ E = ∑ m : α, ∑ k : ι, c m k ^ 2 := by
    have h1 : A ∘ₗ B = ∑ m : α, ∑ k : ι, c m k • (A ∘ₗ Q m k) := by
      simp only [B, linearMap_comp_sum, LinearMap.comp_smul]
    rw [h1, map_sum]
    simp_rw [map_sum, LinearMap.map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (A ∘ₗ Q m k).trace ℂ E = c m k from rfl, sq]
  have hAA : (A ∘ₗ A).trace ℂ E = ((1 - (Module.finrank ℂ E : ℝ)⁻¹ : ℝ) : ℂ) := by
    dsimp [A]
    rw [trace_tracelessProj_comp_tracelessProj hd_pos hψ hψ, inner_self_eq_norm_sq_to_K, hψ]
    push_cast
    simp
  have hsum_c_eq : ∑ m : α, ∑ k : ι, c m k ^ 2 =
      ((1 - (Module.finrank ℂ E : ℝ)⁻¹ : ℝ) : ℂ) := by
    have hcomm : (A ∘ₗ B).trace ℂ E = (B ∘ₗ A).trace ℂ E := LinearMap.trace_mul_comm ℂ A B
    rw [← hAB, hcomm, hBA, hAA]
  have hsum_real : ∑ m : α, ∑ k : ι,
      (‖⟪b m k, ψ⟫_ℂ‖ ^ 2 - (Module.finrank ℂ E : ℝ)⁻¹) ^ 2 =
      1 - (Module.finrank ℂ E : ℝ)⁻¹ := by
    have hcast : (((∑ m : α, ∑ k : ι,
        (‖⟪b m k, ψ⟫_ℂ‖ ^ 2 - (Module.finrank ℂ E : ℝ)⁻¹) ^ 2 : ℝ)) : ℂ) =
        ((1 - (Module.finrank ℂ E : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [← hsum_c_eq]
      push_cast
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hc_val m k, ← inner_conj_symm ψ (b m k), Complex.norm_conj]
      push_cast; rfl
    exact Complex.ofReal_inj.mp hcast
  have hsq_exp : ∑ m : α, ∑ k : ι,
      (‖⟪b m k, ψ⟫_ℂ‖ ^ 2 - (Module.finrank ℂ E : ℝ)⁻¹) ^ 2 =
      (∑ m : α, ∑ k : ι, ‖⟪b m k, ψ⟫_ℂ‖ ^ 4) -
        2 * (Module.finrank ℂ E : ℝ)⁻¹ * ∑ m : α, (∑ k : ι, ‖⟪b m k, ψ⟫_ℂ‖ ^ 2) +
        ((Module.finrank ℂ E : ℝ)⁻¹ ^ 2) * (Fintype.card α : ℝ) * (Fintype.card ι : ℝ) := by
    have hexp (m : α) (k : ι) :
        (‖⟪b m k, ψ⟫_ℂ‖ ^ 2 - d⁻¹) ^ 2 =
          ‖⟪b m k, ψ⟫_ℂ‖ ^ 4 - 2 * d⁻¹ * ‖⟪b m k, ψ⟫_ℂ‖ ^ 2 + d⁻¹ ^ 2 := by ring
    simp_rw [show (Module.finrank ℂ E : ℝ) = d from rfl, hexp, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hparseval (m : α) : ∑ k : ι, ‖⟪b m k, ψ⟫_ℂ‖ ^ 2 = 1 := by
    have h := (b m).sum_sq_norm_inner_right ψ
    rw [hψ, one_pow] at h
    exact h
  rw [hsq_exp] at hsum_real
  simp_rw [hparseval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    hcard, hι_card] at hsum_real
  push_cast at hsum_real
  have hinv_cancel : (Module.finrank ℂ E : ℝ)⁻¹ * (Module.finrank ℂ E : ℝ) = 1 :=
    inv_mul_cancel₀ hdR_pos.ne'
  have hinv_sq : (Module.finrank ℂ E : ℝ)⁻¹ ^ 2 *
      ((Module.finrank ℂ E : ℝ) + 1) * (Module.finrank ℂ E : ℝ) =
      1 + (Module.finrank ℂ E : ℝ)⁻¹ := by
    calc (Module.finrank ℂ E : ℝ)⁻¹ ^ 2 * ((Module.finrank ℂ E : ℝ) + 1) *
          (Module.finrank ℂ E : ℝ)
        = ((Module.finrank ℂ E : ℝ)⁻¹ * (Module.finrank ℂ E : ℝ)) *
            ((Module.finrank ℂ E : ℝ)⁻¹ * ((Module.finrank ℂ E : ℝ) + 1)) := by ring
      _ = 1 + (Module.finrank ℂ E : ℝ)⁻¹ := by
          rw [hinv_cancel, one_mul, mul_add, hinv_cancel, mul_one]
  linarith

/-- **Ballester–Wehner complete-MUB Rényi-2 uncertainty inequality**: for any complete family of
`d + 1` pairwise mutually unbiased bases `b : α → OrthonormalBasis ι ℂ E` and normalized state
`ψ : E`, the sum of base-2 Rényi-2 coincidence entropies satisfies
`∑ m, H₂(pₘ) ≥ (d + 1) log₂((d + 1) / 2)`. -/
theorem ballesterWehner_renyi_two_ineq
    {E α ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype α] [Fintype ι] (b : α → OrthonormalBasis ι ℂ E)
    (hcard : Fintype.card α = Module.finrank ℂ E + 1)
    (hpair : Pairwise fun m m' ↦ AreMutuallyUnbiased E (Set.range (b m)) (Set.range (b m')))
    {ψ : E} (hψ : IsNormalizedState ψ) :
    (Fintype.card α : ℝ) * Real.logb 2 ((Fintype.card α : ℝ) / 2) ≤
      ∑ m : α, InformationTheory.pmfCoincidenceEntropy (basisOutcomePMF (b m) hψ) := by
  have hα_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast (show 0 < Fintype.card α by omega)
  let w : α → ℝ := fun _ ↦ (Fintype.card α : ℝ)⁻¹
  let C : α → ℝ := fun m ↦ InformationTheory.pmfCoincidenceProb (basisOutcomePMF (b m) hψ)
  have hw_pos : ∀ m ∈ (Finset.univ : Finset α), 0 < w m := fun _ _ ↦ inv_pos.mpr hα_pos
  have hw_sum : ∑ m : α, w m = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hα_pos.ne'
  have hC_pos : ∀ m : α, 0 < C m := fun m ↦
    InformationTheory.pmfCoincidenceProb_pos (basisOutcomePMF (b m) hψ)
  have hC_sum : ∑ m : α, C m = 2 := by
    have hbw := sum_sum_norm_inner_pow_four_of_pairwise_areMutuallyUnbiased b hcard hpair hψ
    simpa only [C, pmfCoincidenceProb_basisOutcomePMF] using hbw
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w C
    (fun m hm ↦ (hw_pos m hm).le) hw_sum (fun m _ ↦ (hC_pos m).le)
  have harith : ∑ m : α, w m * C m = 2 / (Fintype.card α : ℝ) := by
    rw [← Finset.mul_sum, hC_sum]
    ring
  have hprod_pos : 0 < ∏ m : α, C m ^ w m :=
    Finset.prod_pos fun m _ ↦ Real.rpow_pos_of_pos (hC_pos m) _
  rw [harith] at hamgm
  have hlog := (Real.logb_le_logb (b := 2) (by norm_num) hprod_pos (by positivity)).mpr hamgm
  have hlog_prod : Real.logb 2 (∏ m : α, C m ^ w m) =
      (Fintype.card α : ℝ)⁻¹ * ∑ m : α, Real.logb 2 (C m) := by
    rw [Real.logb_prod _ _ (fun m _ ↦ (Real.rpow_pos_of_pos (hC_pos m) _).ne')]
    rw [Finset.sum_congr rfl fun m _ ↦ Real.logb_rpow_eq_mul_logb_of_pos (hC_pos m)]
    simp_rw [w, ← Finset.mul_sum]
  rw [hlog_prod, Real.logb_div (by norm_num) hα_pos.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hα_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul] at hmul
  have hdiv : (Fintype.card α : ℝ) * (Real.logb 2 2 - Real.logb 2 (Fintype.card α)) =
      -((Fintype.card α : ℝ) * Real.logb 2 ((Fintype.card α : ℝ) / 2)) := by
    rw [Real.logb_div hα_pos.ne' (by norm_num)]
    ring
  rw [hdiv] at hmul
  have hent_sum : ∑ m : α, InformationTheory.pmfCoincidenceEntropy (basisOutcomePMF (b m) hψ) =
      -(∑ m : α, Real.logb 2 (C m)) := by
    simp only [InformationTheory.pmfCoincidenceEntropy_def, C, Finset.sum_neg_distrib]
  linarith

/-- **Ballester–Wehner minimum-uncertainty characterization**: a normalized state `ψ` saturates
the Ballester–Wehner bound across `d + 1` pairwise MUBs if and only if every basis measurement has
coincidence probability `2 / (d + 1)`. -/
theorem ballesterWehner_renyi_two_eq_iff
    {E α ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype α] [Fintype ι] (b : α → OrthonormalBasis ι ℂ E)
    (hcard : Fintype.card α = Module.finrank ℂ E + 1)
    (hpair : Pairwise fun m m' ↦ AreMutuallyUnbiased E (Set.range (b m)) (Set.range (b m')))
    {ψ : E} (hψ : IsNormalizedState ψ) :
    (∑ m : α, InformationTheory.pmfCoincidenceEntropy (basisOutcomePMF (b m) hψ) =
      (Fintype.card α : ℝ) * Real.logb 2 ((Fintype.card α : ℝ) / 2)) ↔
      ∀ m : α, InformationTheory.pmfCoincidenceProb (basisOutcomePMF (b m) hψ) =
        2 / (Fintype.card α : ℝ) := by
  have hα_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast (show 0 < Fintype.card α by omega)
  let w : α → ℝ := fun _ ↦ (Fintype.card α : ℝ)⁻¹
  let C : α → ℝ := fun m ↦ InformationTheory.pmfCoincidenceProb (basisOutcomePMF (b m) hψ)
  have hw_pos : ∀ m ∈ (Finset.univ : Finset α), 0 < w m := fun _ _ ↦ inv_pos.mpr hα_pos
  have hw_sum : ∑ m : α, w m = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hα_pos.ne'
  have hC_pos : ∀ m : α, 0 < C m := fun m ↦
    InformationTheory.pmfCoincidenceProb_pos (basisOutcomePMF (b m) hψ)
  have hC_sum : ∑ m : α, C m = 2 := by
    have hbw := sum_sum_norm_inner_pow_four_of_pairwise_areMutuallyUnbiased b hcard hpair hψ
    simpa only [C, pmfCoincidenceProb_basisOutcomePMF] using hbw
  have harith : ∑ m : α, w m * C m = 2 / (Fintype.card α : ℝ) := by
    rw [← Finset.mul_sum, hC_sum]
    ring
  have hprod_pos : 0 < ∏ m : α, C m ^ w m :=
    Finset.prod_pos fun m _ ↦ Real.rpow_pos_of_pos (hC_pos m) _
  have hlog_prod : Real.logb 2 (∏ m : α, C m ^ w m) =
      (Fintype.card α : ℝ)⁻¹ * ∑ m : α, Real.logb 2 (C m) := by
    rw [Real.logb_prod _ _ (fun m _ ↦ (Real.rpow_pos_of_pos (hC_pos m) _).ne')]
    rw [Finset.sum_congr rfl fun m _ ↦ Real.logb_rpow_eq_mul_logb_of_pos (hC_pos m)]
    simp_rw [w, ← Finset.mul_sum]
  have ham_iff := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' Finset.univ w C
    hw_pos hw_sum (fun m _ ↦ (hC_pos m).le)
  rw [harith] at ham_iff
  have hent_sum : ∑ m : α, InformationTheory.pmfCoincidenceEntropy (basisOutcomePMF (b m) hψ) =
      -(∑ m : α, Real.logb 2 (C m)) := by
    simp only [InformationTheory.pmfCoincidenceEntropy_def, C, Finset.sum_neg_distrib]
  have hlog_eq_iff :
      (∑ m : α, InformationTheory.pmfCoincidenceEntropy (basisOutcomePMF (b m) hψ) =
        (Fintype.card α : ℝ) * Real.logb 2 ((Fintype.card α : ℝ) / 2)) ↔
        Real.logb 2 (∏ m : α, C m ^ w m) = Real.logb 2 (2 / (Fintype.card α : ℝ)) := by
    rw [hent_sum, hlog_prod, Real.logb_div (by norm_num) hα_pos.ne',
      Real.logb_div hα_pos.ne' (by norm_num)]
    constructor <;> intro h
    · have h' := congrArg (fun x ↦ (Fintype.card α : ℝ)⁻¹ * (-x)) h
      field_simp [hα_pos.ne'] at h' ⊢
      linarith
    · have h' := congrArg (fun x ↦ -(Fintype.card α : ℝ) * x) h
      field_simp [hα_pos.ne'] at h' ⊢
      linarith
  have hinj_iff : Real.logb 2 (∏ m : α, C m ^ w m) = Real.logb 2 (2 / (Fintype.card α : ℝ)) ↔
      ∏ m : α, C m ^ w m = 2 / (Fintype.card α : ℝ) := by
    constructor
    · exact fun h ↦ Real.logb_injOn_pos (by norm_num) hprod_pos (div_pos (by norm_num) hα_pos) h
    · exact fun h ↦ congrArg (Real.logb 2) h
  rw [hlog_eq_iff, hinj_iff, ham_iff]
  simp only [Finset.mem_univ, forall_true_left, C]

private noncomputable def completeMUBBasisFamily
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ℬ : Set (Set E)} (hℬ : IsCompleteMUBSet E ℬ) :
    ℬ → OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E :=
  have := hℬ.finiteDimensional
  fun M ↦ Classical.choose <|
    (isOrthonormalBasisSet_iff_exists_orthonormalBasis M.1).mp (hℬ.isOrthonormalBasisSet M.2)

private lemma range_completeMUBBasisFamily
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ℬ : Set (Set E)} (hℬ : IsCompleteMUBSet E ℬ) (M : ℬ) :
    Set.range (completeMUBBasisFamily hℬ M) = M.1 :=
  have := hℬ.finiteDimensional
  Classical.choose_spec <|
    (isOrthonormalBasisSet_iff_exists_orthonormalBasis M.1).mp (hℬ.isOrthonormalBasisSet M.2)

private lemma card_completeMUB
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ℬ : Set (Set E)} (hℬ : IsCompleteMUBSet E ℬ) [Fintype ℬ] :
    Fintype.card ℬ = Module.finrank ℂ E + 1 := by
  rw [Set.fintypeCard_eq_ncard, hℬ.ncard_eq]

private lemma pairwise_completeMUBBasisFamily
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ℬ : Set (Set E)} (hℬ : IsCompleteMUBSet E ℬ) :
    Pairwise fun M₁ M₂ : ℬ ↦
      AreMutuallyUnbiased E (Set.range (completeMUBBasisFamily hℬ M₁))
        (Set.range (completeMUBBasisFamily hℬ M₂)) := fun M₁ M₂ hne ↦ by
  dsimp only
  rw [range_completeMUBBasisFamily hℬ M₁, range_completeMUBBasisFamily hℬ M₂]
  exact hℬ.pairwise M₁.2 M₂.2 (fun heq ↦ hne (Subtype.ext heq))

private lemma sum_completeMUB_entropy
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ℬ : Set (Set E)} (hℬ : IsCompleteMUBSet E ℬ) [Fintype ℬ]
    {ψ : E} (hψ : IsNormalizedState ψ) :
    (∑ M : ℬ, InformationTheory.pmfCoincidenceEntropy
        (basisOutcomePMF (completeMUBBasisFamily hℬ M) hψ)) =
      ∑ M ∈ hℬ.finite.toFinset, basisSetCoincidenceEntropy M ψ := by
  have := hℬ.finiteDimensional
  have h1 : ∀ M : ℬ, InformationTheory.pmfCoincidenceEntropy
      (basisOutcomePMF (completeMUBBasisFamily hℬ M) hψ) =
      basisSetCoincidenceEntropy M.1 ψ := fun M ↦ by
    rw [← basisSetCoincidenceEntropy_range (completeMUBBasisFamily hℬ M) hψ,
      range_completeMUBBasisFamily hℬ M]
  simp_rw [h1]
  exact (Finset.sum_subtype hℬ.finite.toFinset (fun _ ↦ hℬ.finite.mem_toFinset)
    (fun M ↦ basisSetCoincidenceEntropy M ψ)).symm

/-- Set-based Ballester–Wehner coincidence probability sum `∑ M ∈ ℬ, p_C(M, ψ) = 2` for any
`IsCompleteMUBSet E ℬ` and normalized state `ψ : E`. -/
theorem sum_basisSetCoincidenceProb_of_isCompleteMUBSet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ℬ : Set (Set E)} (hℬ : IsCompleteMUBSet E ℬ) {ψ : E} (hψ : IsNormalizedState ψ) :
    ∑ M ∈ hℬ.finite.toFinset, basisSetCoincidenceProb M ψ = 2 := by
  have := hℬ.finiteDimensional
  have := hℬ.finite.fintype
  have hsum := sum_sum_norm_inner_pow_four_of_pairwise_areMutuallyUnbiased
    (completeMUBBasisFamily hℬ) (card_completeMUB hℬ) (pairwise_completeMUBBasisFamily hℬ) hψ
  have h1 : ∀ M : ℬ, (∑ k : Fin (Module.finrank ℂ E),
      ‖⟪completeMUBBasisFamily hℬ M k, ψ⟫_ℂ‖ ^ 4) =
      basisSetCoincidenceProb M.1 ψ := fun M ↦ by
    rw [← basisSetCoincidenceProb_range (completeMUBBasisFamily hℬ M) ψ,
      range_completeMUBBasisFamily hℬ M]
  simp_rw [h1] at hsum
  exact (Finset.sum_subtype hℬ.finite.toFinset (fun _ ↦ hℬ.finite.mem_toFinset)
    (fun M ↦ basisSetCoincidenceProb M ψ)).trans hsum

/-- Set-based **Ballester–Wehner Rényi-2 uncertainty inequality** for any `IsCompleteMUBSet E ℬ`.
-/
theorem isCompleteMUBSet_ballesterWehner_ineq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ℬ : Set (Set E)} (hℬ : IsCompleteMUBSet E ℬ) {ψ : E} (hψ : IsNormalizedState ψ) :
    ((Module.finrank ℂ E : ℝ) + 1) * Real.logb 2 (((Module.finrank ℂ E : ℝ) + 1) / 2) ≤
      ∑ M ∈ hℬ.finite.toFinset, basisSetCoincidenceEntropy M ψ := by
  have := hℬ.finiteDimensional
  have := hℬ.finite.fintype
  have hcard := card_completeMUB hℬ
  have hineq := ballesterWehner_renyi_two_ineq (completeMUBBasisFamily hℬ) hcard
    (pairwise_completeMUBBasisFamily hℬ) hψ
  rw [sum_completeMUB_entropy hℬ hψ, hcard] at hineq
  push_cast at hineq
  exact hineq

/-- Set-based **Ballester–Wehner minimum-uncertainty characterization** for any
`IsCompleteMUBSet E ℬ`. -/
theorem isCompleteMUBSet_ballesterWehner_eq_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ℬ : Set (Set E)} (hℬ : IsCompleteMUBSet E ℬ) {ψ : E} (hψ : IsNormalizedState ψ) :
    (∑ M ∈ hℬ.finite.toFinset, basisSetCoincidenceEntropy M ψ =
      ((Module.finrank ℂ E : ℝ) + 1) * Real.logb 2 (((Module.finrank ℂ E : ℝ) + 1) / 2)) ↔
      ∀ M ∈ ℬ, basisSetCoincidenceProb M ψ = 2 / ((Module.finrank ℂ E : ℝ) + 1) := by
  have := hℬ.finiteDimensional
  have := hℬ.finite.fintype
  have hcard := card_completeMUB hℬ
  have heq_iff := ballesterWehner_renyi_two_eq_iff (completeMUBBasisFamily hℬ) hcard
    (pairwise_completeMUBBasisFamily hℬ) hψ
  rw [sum_completeMUB_entropy hℬ hψ, hcard] at heq_iff
  push_cast at heq_iff
  rw [heq_iff]
  constructor
  · intro h M hM
    have h1 := h ⟨M, hM⟩
    rw [pmfCoincidenceProb_basisOutcomePMF,
      ← basisSetCoincidenceProb_range (completeMUBBasisFamily hℬ ⟨M, hM⟩) ψ,
      range_completeMUBBasisFamily hℬ ⟨M, hM⟩] at h1
    exact h1
  · intro h M
    rw [pmfCoincidenceProb_basisOutcomePMF,
      ← basisSetCoincidenceProb_range (completeMUBBasisFamily hℬ M) ψ,
      range_completeMUBBasisFamily hℬ M]
    exact h M.1 M.2

end BallesterWehner

end QuantumInformation

/-! ### 3. BBRV Weyl–Heisenberg MUB construction on `ZMod p` -/

namespace Matrix

section DFTZMod

/-- Unitary discrete Fourier transform matrix on `ZMod d` with entries
`dftZMod d j r = (Real.sqrt d : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (-(j * r))`. -/
noncomputable def dftZMod (d : ℕ) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.of fun j r ↦ (Real.sqrt d : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (-(j * r))

/-- Definitional unfolding of `Matrix.dftZMod`. -/
theorem dftZMod_def (d : ℕ) :
    dftZMod d = Matrix.of fun j r ↦
      (Real.sqrt d : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (-(j * r)) := by
  rfl

/-- Entrywise evaluation of `Matrix.dftZMod`. -/
@[simp, grind =]
theorem dftZMod_apply (d : ℕ) (j r : ZMod d) :
    dftZMod d j r = (Real.sqrt d : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (-(j * r)) := by
  rfl

private lemma sum_rootOfUnity_zmod (d : ℕ) [NeZero d] (a : ZMod d) :
    ∑ j : ZMod d, WeylHeisenberg.rootOfUnity (j * a) = if a = 0 then (d : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha; simp [ZMod.card d]
  · simp only [ha, ↓reduceIte]
    have hshift : WeylHeisenberg.rootOfUnity a *
        ∑ j : ZMod d, WeylHeisenberg.rootOfUnity (j * a) =
        ∑ j : ZMod d, WeylHeisenberg.rootOfUnity (j * a) := by
      calc WeylHeisenberg.rootOfUnity a * ∑ j : ZMod d, WeylHeisenberg.rootOfUnity (j * a)
          = ∑ j : ZMod d, WeylHeisenberg.rootOfUnity ((j + 1) * a) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← WeylHeisenberg.rootOfUnity_add]; congr 1; ring
        _ = ∑ j : ZMod d, WeylHeisenberg.rootOfUnity (j * a) :=
            Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
    have hne : WeylHeisenberg.rootOfUnity a - 1 ≠ 0 :=
      sub_ne_zero.mpr (mt (WeylHeisenberg.rootOfUnity_eq_one_iff a).mp ha)
    exact (mul_eq_zero.mp (by linear_combination hshift :
      (WeylHeisenberg.rootOfUnity a - 1) * _ = 0)).resolve_left hne

/-- Left unitarity of `Matrix.dftZMod`: `(dftZMod d)ᴴ * dftZMod d = 1` for nonzero `d`. -/
@[simp]
theorem dftZMod_conjTranspose_mul_self (d : ℕ) [NeZero d] :
    (dftZMod d)ᴴ * dftZMod d = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hsq : ((Real.sqrt d : ℂ)⁻¹) * ((Real.sqrt d : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le, Complex.ofReal_natCast]
  ext r s
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (j : ZMod d) : (dftZMod d)ᴴ r j * dftZMod d j s =
      (d : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (j * (r - s)) := by
    rw [Matrix.conjTranspose_apply, dftZMod_apply, dftZMod_apply, star_mul', star_inv₀,
      Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, WeylHeisenberg.rootOfUnity_star]
    calc (Real.sqrt d : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (-(-(j * r))) *
          ((Real.sqrt d : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (-(j * s)))
        = ((Real.sqrt d : ℂ)⁻¹ * (Real.sqrt d : ℂ)⁻¹) *
            (WeylHeisenberg.rootOfUnity (-(-(j * r))) * WeylHeisenberg.rootOfUnity (-(j * s))) := by
            ring
      _ = (d : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (j * (r - s)) := by
            rw [hsq, ← WeylHeisenberg.rootOfUnity_add]
            congr 2; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_rootOfUnity_zmod]
  by_cases hrs : r = s
  · subst hrs; simp [inv_mul_cancel₀ hdC]
  · simp [hrs, sub_eq_zero.not.mpr hrs]

/-- Right unitarity of `Matrix.dftZMod`: `dftZMod d * (dftZMod d)ᴴ = 1` for nonzero `d`. -/
@[simp]
theorem dftZMod_mul_conjTranspose_self (d : ℕ) [NeZero d] :
    dftZMod d * (dftZMod d)ᴴ = 1 :=
  mul_eq_one_comm.mp (dftZMod_conjTranspose_mul_self d)

/-- Every `Matrix.dftZMod d` for nonzero `d` lies in `Matrix.unitaryGroup (ZMod d) ℂ`. -/
theorem dftZMod_mem_unitaryGroup (d : ℕ) [NeZero d] :
    dftZMod d ∈ Matrix.unitaryGroup (ZMod d) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (dftZMod_mul_conjTranspose_self d)

end DFTZMod

section BBRVPhaseAndUnitary

/-- Quadratic chirp phase factor of Bandyopadhyay–Boykin–Roychowdhury–Vatan (BBRV):
`(-1)^(k.val * j.val) * exp(π * I * k.val * j.val ^ 2 / d)`. -/
noncomputable def bbrvPhase (d : ℕ) (k j : ZMod d) : ℂ :=
  (-1 : ℂ) ^ (k.val * j.val) *
    Complex.exp (Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) ^ 2 / (d : ℂ))

/-- Definitional unfolding of `Matrix.bbrvPhase`. -/
theorem bbrvPhase_def (d : ℕ) (k j : ZMod d) :
    bbrvPhase d k j = (-1 : ℂ) ^ (k.val * j.val) *
      Complex.exp (Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) ^ 2 / (d : ℂ)) := by
  rfl

/-- Evaluation lemma for `Matrix.bbrvPhase`. -/
@[simp, grind =]
theorem bbrvPhase_apply (d : ℕ) (k j : ZMod d) :
    bbrvPhase d k j = (-1 : ℂ) ^ (k.val * j.val) *
      Complex.exp (Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) ^ 2 / (d : ℂ)) := by
  rfl

private lemma norm_bbrvShiftPhase (d : ℕ) (k : ZMod d) :
    ‖(-1 : ℂ) ^ k.val * Complex.exp (Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ))‖ = 1 := by
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have harg : Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ) =
      ((Real.pi * (k.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Every BBRV phase factor has unit complex norm (`‖bbrvPhase d k j‖ = 1`). -/
theorem norm_bbrvPhase (d : ℕ) (k j : ZMod d) : ‖bbrvPhase d k j‖ = 1 := by
  rw [bbrvPhase_def, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have harg : Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) ^ 2 / (d : ℂ) =
      ((Real.pi * (k.val : ℝ) * (j.val : ℝ) ^ 2 / (d : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma star_bbrvPhase_mul_self (d : ℕ) (k j : ZMod d) :
    star (bbrvPhase d k j) * bbrvPhase d k j = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, norm_bbrvPhase]
  norm_num

/-- **Discrete quadratic phase-shift law**: for any `d ≥ 1` (`[NeZero d]`) and `k, j : ZMod d`,
`star (bbrvPhase d k j) * bbrvPhase d k (j + 1) =
  (-1) ^ k.val * exp(π * I * k.val / d) * rootOfUnity (k * j)`. -/
theorem star_mul_bbrvPhase_add_one (d : ℕ) [NeZero d] (k j : ZMod d) :
    star (bbrvPhase d k j) * bbrvPhase d k (j + 1) =
      (-1 : ℂ) ^ k.val * Complex.exp (Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ)) *
        WeylHeisenberg.rootOfUnity (k * j) := by
  have hd_pos : 0 < d := NeZero.pos d
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  let m : ℕ := (j + 1).val
  let q : ℕ := (j.val + (1 : ZMod d).val) / d
  have hq_div : j.val + (1 : ZMod d).val = m + q * d := by
    dsimp only [m, q]
    rw [ZMod.val_add, mul_comm (_ / d) d]
    exact (Nat.mod_add_div _ _).symm
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with h1d | hd2
  · obtain rfl : d = 1 := h1d.symm
    have hk0 : k = 0 := Subsingleton.elim k 0
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hk0 hj0; simp
  · have : Fact (1 < d) := ⟨hd2⟩
    rw [ZMod.val_one d] at hq_div
    have hm_int : (m : ℤ) = (j.val : ℤ) + 1 - (q : ℤ) * (d : ℤ) := by
      have h : m + q * d = j.val + 1 := hq_div.symm
      omega
    have hsign_int : (-1 : ℂ) ^ (k.val * j.val) * (-1 : ℂ) ^ (k.val * m) =
        (-1 : ℂ) ^ k.val * (-1 : ℂ) ^ (k.val * q * d) := by
      rw [← pow_add, ← pow_add, ← zpow_natCast (-1 : ℂ) (k.val * j.val + k.val * m),
        ← zpow_natCast (-1 : ℂ) (k.val + k.val * q * d)]
      push_cast
      rw [hm_int]
      have hexp : ((k.val : ℤ) * (j.val : ℤ) +
          (k.val : ℤ) * ((j.val : ℤ) + 1 - (q : ℤ) * (d : ℤ))) =
          ((k.val : ℤ) + (k.val : ℤ) * (q : ℤ) * (d : ℤ)) +
            ((k.val : ℤ) * (j.val : ℤ) - (k.val : ℤ) * (q : ℤ) * (d : ℤ)) * 2 := by ring
      have h2 : (-1 : ℂ) ^
          (((k.val : ℤ) * (j.val : ℤ) - (k.val : ℤ) * (q : ℤ) * (d : ℤ)) * 2) = 1 := by
        rw [mul_two, zpow_add₀ (by norm_num), ← mul_zpow]
        norm_num
      rw [hexp, zpow_add₀ (by norm_num), h2, mul_one]
    have hparity_q : (-1 : ℂ) ^ (k.val * q * d) * (-1 : ℂ) ^ (k.val * q ^ 2 * d) = 1 := by
      obtain ⟨r, hr⟩ := Nat.even_mul_succ_self q
      have hq_even : k.val * q * d + k.val * q ^ 2 * d = 2 * (k.val * r * d) := by
        have hq : q * (q + 1) = q + q ^ 2 := by ring
        rw [show k.val * q * d + k.val * q ^ 2 * d = k.val * (q + q ^ 2) * d by ring, ← hq, hr]
        ring
      rw [← pow_add, hq_even, pow_mul]
      norm_num
    have hquad_exp :
        (Complex.exp (Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) ^ 2 / (d : ℂ)))⁻¹ *
          Complex.exp (Real.pi * Complex.I * (k.val : ℂ) * (m : ℂ) ^ 2 / (d : ℂ)) =
          (-1 : ℂ) ^ (k.val * q ^ 2 * d) *
            Complex.exp (Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ)) *
            WeylHeisenberg.rootOfUnity (k * j) := by
      have hmC : (m : ℂ) = (j.val : ℂ) + 1 - (q : ℂ) * (d : ℂ) := by exact_mod_cast hm_int
      have hsq_diff : ((m : ℂ) ^ 2 - (j.val : ℂ) ^ 2) =
          (2 * (j.val : ℂ) + 1) - 2 * (q : ℂ) * (d : ℂ) * ((j.val : ℂ) + 1) +
            (q : ℂ) ^ 2 * (d : ℂ) ^ 2 := by rw [hmC]; ring
      rw [← Complex.exp_neg, ← Complex.exp_add]
      have hpow_neg1 : ((-1 : ℂ) ^ (k.val * q ^ 2 * d)) =
          Complex.exp (((k.val * q ^ 2 * d : ℕ) : ℂ) * (Real.pi * Complex.I)) := by
        rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      have hroot : WeylHeisenberg.rootOfUnity (k * j) =
          Complex.exp (2 * Real.pi * Complex.I * ((k.val * j.val : ℕ) : ℂ) / (d : ℂ)) := by
        rw [WeylHeisenberg.rootOfUnity_def, Complex.exp_eq_exp_iff_exists_int]
        let t : ℕ := (k.val * j.val) / d
        refine ⟨-(t : ℤ), ?_⟩
        have hkm : (k * j).val + t * d = k.val * j.val := by
          rw [ZMod.val_mul, mul_comm t d]; exact Nat.mod_add_div _ _
        have hkmC : ((k * j).val : ℂ) = (k.val : ℂ) * (j.val : ℂ) - (t : ℂ) * (d : ℂ) := by
          exact_mod_cast (show ((k * j).val : ℤ) = k.val * j.val - t * d by linarith)
        rw [hkmC]; push_cast; field_simp [hdC]; ring
      rw [hpow_neg1, hroot, ← Complex.exp_add, ← Complex.exp_add,
        Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-((k.val : ℤ) * (q : ℤ) * ((j.val : ℤ) + 1)), ?_⟩
      have harg_eq : -(Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) ^ 2 / (d : ℂ)) +
          Real.pi * Complex.I * (k.val : ℂ) * (m : ℂ) ^ 2 / (d : ℂ) =
          Real.pi * Complex.I * (k.val : ℂ) * ((m : ℂ) ^ 2 - (j.val : ℂ) ^ 2) / (d : ℂ) := by
        ring
      rw [harg_eq, hsq_diff]; push_cast; field_simp [hdC]; ring
    have hstar : star (bbrvPhase d k j) =
        (-1 : ℂ) ^ (k.val * j.val) *
          (Complex.exp (Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) ^ 2 / (d : ℂ)))⁻¹ := by
      rw [bbrvPhase_def, star_mul', Complex.star_def, map_pow, map_neg, map_one,
        ← Complex.exp_conj, ← Complex.exp_neg]
      congr 2
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_pow, map_natCast]
      ring
    rw [hstar, bbrvPhase_def]
    calc (-1 : ℂ) ^ (k.val * j.val) *
          (Complex.exp (Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) ^ 2 / (d : ℂ)))⁻¹ *
          ((-1 : ℂ) ^ (k.val * m) *
            Complex.exp (Real.pi * Complex.I * (k.val : ℂ) * (m : ℂ) ^ 2 / (d : ℂ)))
        = ((-1 : ℂ) ^ (k.val * j.val) * (-1 : ℂ) ^ (k.val * m)) *
            ((Complex.exp (Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) ^ 2 / (d : ℂ)))⁻¹ *
              Complex.exp (Real.pi * Complex.I * (k.val : ℂ) * (m : ℂ) ^ 2 / (d : ℂ))) := by ring
      _ = ((-1 : ℂ) ^ k.val * (-1 : ℂ) ^ (k.val * q * d)) *
            ((-1 : ℂ) ^ (k.val * q ^ 2 * d) *
              Complex.exp (Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ)) *
              WeylHeisenberg.rootOfUnity (k * j)) := by rw [hsign_int, hquad_exp]
      _ = (-1 : ℂ) ^ k.val * ((-1 : ℂ) ^ (k.val * q * d) * (-1 : ℂ) ^ (k.val * q ^ 2 * d)) *
            Complex.exp (Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ)) *
            WeylHeisenberg.rootOfUnity (k * j) := by ring
      _ = (-1 : ℂ) ^ k.val * Complex.exp (Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ)) *
            WeylHeisenberg.rootOfUnity (k * j) := by rw [hparity_q, mul_one]

private lemma bbrvPhase_add_one (d : ℕ) [NeZero d] (k j : ZMod d) :
    bbrvPhase d k (j + 1) =
      (-1 : ℂ) ^ k.val * Complex.exp (Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ)) *
        WeylHeisenberg.rootOfUnity (k * j) * bbrvPhase d k j := by
  have h := congrArg (· * bbrvPhase d k j) (star_mul_bbrvPhase_add_one d k j)
  calc bbrvPhase d k (j + 1)
      = bbrvPhase d k (j + 1) * (star (bbrvPhase d k j) * bbrvPhase d k j) := by
          rw [star_bbrvPhase_mul_self, mul_one]
    _ = (star (bbrvPhase d k j) * bbrvPhase d k (j + 1)) * bbrvPhase d k j := by ring
    _ = _ := h

/-- The unitary BBRV basis matrix `diagonal (bbrvPhase d k) * dftZMod d` on `ZMod d`. -/
noncomputable def bbrvUnitary (d : ℕ) [NeZero d] (k : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.diagonal (bbrvPhase d k) * dftZMod d

/-- Definitional unfolding of `Matrix.bbrvUnitary`. -/
theorem bbrvUnitary_def (d : ℕ) [NeZero d] (k : ZMod d) :
    bbrvUnitary d k = Matrix.diagonal (bbrvPhase d k) * dftZMod d := by
  rfl

/-- Entrywise evaluation of `Matrix.bbrvUnitary`. -/
@[simp, grind =]
theorem bbrvUnitary_apply (d : ℕ) [NeZero d] (k j r : ZMod d) :
    bbrvUnitary d k j r =
      (Real.sqrt d : ℂ)⁻¹ * bbrvPhase d k j * WeylHeisenberg.rootOfUnity (-(j * r)) := by
  rw [bbrvUnitary_def, Matrix.diagonal_mul, dftZMod_apply]
  ring

/-- At `k = 0`, `Matrix.bbrvUnitary d 0` coincides with `Matrix.dftZMod d`. -/
@[simp]
theorem bbrvUnitary_zero (d : ℕ) [NeZero d] : bbrvUnitary d 0 = dftZMod d := by
  ext j r
  simp [bbrvUnitary_apply, bbrvPhase_apply]

/-- Every BBRV matrix `bbrvUnitary d k` (`[NeZero d]`) lies in `Matrix.unitaryGroup (ZMod d) ℂ`. -/
theorem bbrvUnitary_mem_unitaryGroup (d : ℕ) [NeZero d] (k : ZMod d) :
    bbrvUnitary d k ∈ Matrix.unitaryGroup (ZMod d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, bbrvUnitary_def,
    Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hdiag : (Matrix.diagonal (bbrvPhase d k) * dftZMod d) *
      ((dftZMod d)ᴴ * Matrix.diagonal (star (bbrvPhase d k))) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (dftZMod d), dftZMod_mul_conjTranspose_self,
      Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    ext j r
    by_cases hjr : j = r
    · subst hjr
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [Pi.star_apply, mul_comm, star_bbrvPhase_mul_self]
    · simp [hjr]
  simpa [Matrix.mul_assoc] using hdiag

private lemma weylHeisenberg_one_mul_apply (d : ℕ) [NeZero d] (k j x : ZMod d) :
    Matrix.weylHeisenberg (1 : ZMod d) k j x =
      if j = x + 1 then WeylHeisenberg.rootOfUnity (k * x) else 0 := by
  simp

/-- **BBRV eigenbasis diagonalization**: the columns of `Matrix.bbrvUnitary d k` are eigenvectors
of `Matrix.weylHeisenberg (1 : ZMod d) k` (`X Z^k`). -/
theorem weylHeisenberg_mul_bbrvUnitary (d : ℕ) [NeZero d] (k : ZMod d) :
    Matrix.weylHeisenberg (1 : ZMod d) k * bbrvUnitary d k =
      bbrvUnitary d k * Matrix.diagonal fun r : ZMod d ↦
        (-1 : ℂ) ^ k.val * Complex.exp (-Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ)) *
          WeylHeisenberg.rootOfUnity r := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  ext j r
  rw [Matrix.mul_apply, Matrix.mul_diagonal, Finset.sum_eq_single (j - 1)]
  · simp only [weylHeisenberg_one_mul_apply, sub_add_cancel, ↓reduceIte, bbrvUnitary_apply]
    have hphase_shift :
        bbrvPhase d k (j - 1) * WeylHeisenberg.rootOfUnity (k * (j - 1)) =
          bbrvPhase d k j * (-1 : ℂ) ^ k.val *
            Complex.exp (-Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ)) := by
      have h1 := bbrvPhase_add_one d k (j - 1)
      rw [sub_add_cancel] at h1
      have hmul := congrArg (· *
        ((-1 : ℂ) ^ k.val * Complex.exp (-Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ)))) h1
      have hpow2 : (-1 : ℂ) ^ k.val * (-1 : ℂ) ^ k.val = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hexp0 : Complex.exp (Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ)) *
          Complex.exp (-Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ)) = 1 := by
        rw [← Complex.exp_add, show Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ) +
          -Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ) = 0 by ring, Complex.exp_zero]
      calc bbrvPhase d k (j - 1) * WeylHeisenberg.rootOfUnity (k * (j - 1))
          = (bbrvPhase d k (j - 1) * WeylHeisenberg.rootOfUnity (k * (j - 1))) *
              (((-1 : ℂ) ^ k.val * (-1 : ℂ) ^ k.val) *
                (Complex.exp (Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ)) *
                  Complex.exp (-Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ)))) := by
              rw [hpow2, hexp0, mul_one, mul_one]
        _ = ((-1 : ℂ) ^ k.val * Complex.exp (Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ)) *
              WeylHeisenberg.rootOfUnity (k * (j - 1)) * bbrvPhase d k (j - 1)) *
              ((-1 : ℂ) ^ k.val * Complex.exp (-Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ))) := by
              ring
        _ = bbrvPhase d k j * (-1 : ℂ) ^ k.val *
              Complex.exp (-Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ)) := by
              rw [← hmul]; ring
    have hroot : WeylHeisenberg.rootOfUnity (-((j - 1) * r)) =
        WeylHeisenberg.rootOfUnity (-(j * r)) * WeylHeisenberg.rootOfUnity r := by
      rw [← WeylHeisenberg.rootOfUnity_add]; congr 1; ring
    calc WeylHeisenberg.rootOfUnity (k * (j - 1)) *
          ((Real.sqrt d : ℂ)⁻¹ * bbrvPhase d k (j - 1) *
            WeylHeisenberg.rootOfUnity (-((j - 1) * r)))
        = (Real.sqrt d : ℂ)⁻¹ * (bbrvPhase d k (j - 1) *
            WeylHeisenberg.rootOfUnity (k * (j - 1))) *
            WeylHeisenberg.rootOfUnity (-((j - 1) * r)) := by ring
      _ = (Real.sqrt d : ℂ)⁻¹ * (bbrvPhase d k j * (-1 : ℂ) ^ k.val *
            Complex.exp (-Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ))) *
            (WeylHeisenberg.rootOfUnity (-(j * r)) * WeylHeisenberg.rootOfUnity r) := by
          rw [hphase_shift, hroot]
      _ = (Real.sqrt d : ℂ)⁻¹ * bbrvPhase d k j * WeylHeisenberg.rootOfUnity (-(j * r)) *
            ((-1 : ℂ) ^ k.val * Complex.exp (-Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ)) *
              WeylHeisenberg.rootOfUnity r) := by ring
  · intro x _ hx; simp [show j ≠ x + 1 from fun h ↦ hx (by linear_combination -h)]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **BBRV overlap amplitude identity**: whenever `k₂ - k₁` is a unit in `ZMod d` (in particular
for any distinct `k₁ ≠ k₂` when `d` is prime, or for `k₂ - k₁ = 1` in any dimension `d ≥ 1`), every
entry of `(bbrvUnitary d k₁)ᴴ * bbrvUnitary d k₂` has norm `(Real.sqrt d)⁻¹`. -/
theorem norm_conjTranspose_bbrvUnitary_mul_bbrvUnitary_of_isUnit (d : ℕ) [NeZero d]
    {k₁ k₂ : ZMod d} (hunit : IsUnit (k₂ - k₁)) (r s : ZMod d) :
    ‖((bbrvUnitary d k₁)ᴴ * bbrvUnitary d k₂) r s‖ = (Real.sqrt d)⁻¹ := by
  let M : Matrix (ZMod d) (ZMod d) ℂ := (bbrvUnitary d k₁)ᴴ * bbrvUnitary d k₂
  let c₁ : ℂ := (-1 : ℂ) ^ k₁.val * Complex.exp (Real.pi * Complex.I * (k₁.val : ℂ) / (d : ℂ))
  let c₂ : ℂ := (-1 : ℂ) ^ k₂.val * Complex.exp (Real.pi * Complex.I * (k₂.val : ℂ) / (d : ℂ))
  have hc₁ : ‖c₁‖ = 1 := norm_bbrvShiftPhase d k₁
  have hc₂ : ‖c₂‖ = 1 := norm_bbrvShiftPhase d k₂
  have hM_mul_conj : M * Mᴴ = 1 := by
    have h1 : (bbrvUnitary d k₁)ᴴ * bbrvUnitary d k₁ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff').mp (bbrvUnitary_mem_unitaryGroup d k₁)
    have h2 : bbrvUnitary d k₂ * (bbrvUnitary d k₂)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff).mp (bbrvUnitary_mem_unitaryGroup d k₂)
    calc M * Mᴴ = (bbrvUnitary d k₁)ᴴ * (bbrvUnitary d k₂ * (bbrvUnitary d k₂)ᴴ) *
          bbrvUnitary d k₁ := by
          simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = (bbrvUnitary d k₁)ᴴ * bbrvUnitary d k₁ := by rw [h2, Matrix.mul_one]
      _ = 1 := h1
  have hM_shift (x : ZMod d) : ‖M r x‖ = ‖M r (x - (k₂ - k₁))‖ := by
    have hM_sum (a : ZMod d) : M r a = (d : ℂ)⁻¹ *
        ∑ j : ZMod d, star (bbrvPhase d k₁ j) * bbrvPhase d k₂ j *
          WeylHeisenberg.rootOfUnity (j * (r - a)) := by
      rw [show M = (bbrvUnitary d k₁)ᴴ * bbrvUnitary d k₂ from rfl, Matrix.mul_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.conjTranspose_apply, bbrvUnitary_apply, bbrvUnitary_apply, star_mul', star_mul',
        star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
        WeylHeisenberg.rootOfUnity_star]
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
      have hsq : ((Real.sqrt d : ℂ)⁻¹) * ((Real.sqrt d : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le, Complex.ofReal_natCast]
      calc (Real.sqrt d : ℂ)⁻¹ * star (bbrvPhase d k₁ j) *
            WeylHeisenberg.rootOfUnity (-(-(j * r))) *
            ((Real.sqrt d : ℂ)⁻¹ * bbrvPhase d k₂ j * WeylHeisenberg.rootOfUnity (-(j * a)))
          = ((Real.sqrt d : ℂ)⁻¹ * (Real.sqrt d : ℂ)⁻¹) *
              (star (bbrvPhase d k₁ j) * bbrvPhase d k₂ j *
                (WeylHeisenberg.rootOfUnity (-(-(j * r))) *
                  WeylHeisenberg.rootOfUnity (-(j * a)))) := by ring
        _ = (d : ℂ)⁻¹ * (star (bbrvPhase d k₁ j) * bbrvPhase d k₂ j *
              WeylHeisenberg.rootOfUnity (j * (r - a))) := by
              rw [hsq, ← WeylHeisenberg.rootOfUnity_add]; congr 3; ring
    have hshift_eq : M r x =
        (star c₁ * c₂ * WeylHeisenberg.rootOfUnity (r - x)) * M r (x - (k₂ - k₁)) := by
      rw [hM_sum x, hM_sum (x - (k₂ - k₁))]
      have hreidx : ∑ j : ZMod d, star (bbrvPhase d k₁ j) * bbrvPhase d k₂ j *
            WeylHeisenberg.rootOfUnity (j * (r - x)) =
          ∑ j : ZMod d, star (bbrvPhase d k₁ (j + 1)) * bbrvPhase d k₂ (j + 1) *
            WeylHeisenberg.rootOfUnity ((j + 1) * (r - x)) :=
        (Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl).symm
      rw [hreidx]
      have hfactor : ∀ j : ZMod d,
          star (bbrvPhase d k₁ (j + 1)) * bbrvPhase d k₂ (j + 1) *
            WeylHeisenberg.rootOfUnity ((j + 1) * (r - x)) =
          (star c₁ * c₂ * WeylHeisenberg.rootOfUnity (r - x)) *
            (star (bbrvPhase d k₁ j) * bbrvPhase d k₂ j *
              WeylHeisenberg.rootOfUnity (j * (r - (x - (k₂ - k₁))))) := fun j ↦ by
        have h1 : star (bbrvPhase d k₁ (j + 1)) =
            star c₁ * WeylHeisenberg.rootOfUnity (-(k₁ * j)) * star (bbrvPhase d k₁ j) := by
          have hb := congrArg star (bbrvPhase_add_one d k₁ j)
          rw [star_mul', star_mul', star_mul', WeylHeisenberg.rootOfUnity_star] at hb
          rw [hb, show star ((-1 : ℂ) ^ k₁.val) *
              star (Complex.exp (Real.pi * Complex.I * (k₁.val : ℂ) / (d : ℂ))) = star c₁ from
            (star_mul' _ _).symm]
        have h2 : bbrvPhase d k₂ (j + 1) =
            c₂ * WeylHeisenberg.rootOfUnity (k₂ * j) * bbrvPhase d k₂ j :=
          bbrvPhase_add_one d k₂ j
        have h3 : WeylHeisenberg.rootOfUnity ((j + 1) * (r - x)) =
            WeylHeisenberg.rootOfUnity (r - x) * WeylHeisenberg.rootOfUnity (j * (r - x)) := by
          rw [← WeylHeisenberg.rootOfUnity_add]; congr 1; ring
        have h4 : WeylHeisenberg.rootOfUnity (-(k₁ * j)) * WeylHeisenberg.rootOfUnity (k₂ * j) *
            WeylHeisenberg.rootOfUnity (j * (r - x)) =
            WeylHeisenberg.rootOfUnity (j * (r - (x - (k₂ - k₁)))) := by
          rw [← WeylHeisenberg.rootOfUnity_add, ← WeylHeisenberg.rootOfUnity_add]; congr 1; ring
        calc star (bbrvPhase d k₁ (j + 1)) * bbrvPhase d k₂ (j + 1) *
              WeylHeisenberg.rootOfUnity ((j + 1) * (r - x))
            = (star c₁ * c₂ * WeylHeisenberg.rootOfUnity (r - x)) *
                (star (bbrvPhase d k₁ j) * bbrvPhase d k₂ j *
                  (WeylHeisenberg.rootOfUnity (-(k₁ * j)) * WeylHeisenberg.rootOfUnity (k₂ * j) *
                    WeylHeisenberg.rootOfUnity (j * (r - x)))) := by rw [h1, h2, h3]; ring
          _ = _ := by rw [h4]
      simp_rw [hfactor, ← Finset.mul_sum]; ring
    have hnorm_pref : ‖star c₁ * c₂ * WeylHeisenberg.rootOfUnity (r - x)‖ = 1 := by
      have hroot_norm : ‖WeylHeisenberg.rootOfUnity (r - x)‖ = 1 := by
        rw [WeylHeisenberg.rootOfUnity_def]
        have harg : 2 * Real.pi * Complex.I * ((r - x).val : ℂ) / (d : ℂ) =
            ((2 * Real.pi * ((r - x).val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, norm_star, hc₁, hc₂, hroot_norm, one_mul, one_mul]
    rw [hshift_eq, norm_mul, hnorm_pref, one_mul]
  have hM_nat (n : ℕ) (x : ZMod d) : ‖M r (x - (n : ZMod d) * (k₂ - k₁))‖ = ‖M r x‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih, show x - ((n + 1 : ℕ) : ZMod d) * (k₂ - k₁) =
        (x - (n : ZMod d) * (k₂ - k₁)) - (k₂ - k₁) by push_cast; ring]
      exact (hM_shift (x - (n : ZMod d) * (k₂ - k₁))).symm
  have hM_const (x : ZMod d) : ‖M r x‖ = ‖M r 0‖ := by
    obtain ⟨u, hu⟩ := hunit
    let t : ZMod d := x * (u⁻¹ : (ZMod d)ˣ)
    have ht : (t.val : ZMod d) * (k₂ - k₁) = x := by
      rw [ZMod.natCast_zmod_val, ← hu]
      calc x * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * (u : ZMod d)
          = x * (((u⁻¹ * u : (ZMod d)ˣ) : ZMod d)) := by push_cast; ring
        _ = x := by simp
    have h0 := hM_nat t.val x
    rw [ht, sub_self] at h0
    exact h0.symm
  have hrow_sum : ∑ x : ZMod d, ‖M r x‖ ^ 2 = 1 := by
    have hrr := congrFun (congrFun hM_mul_conj r) r
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hrr
    have hterm (x : ZMod d) : M r x * Mᴴ x r = ((‖M r x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    simp_rw [hterm, ← Complex.ofReal_sum] at hrr
    exact Complex.ofReal_inj.mp (hrr.trans Complex.ofReal_one.symm)
  have hsum_const : ∑ _x : ZMod d, ‖M r 0‖ ^ 2 = 1 := by
    calc ∑ _x : ZMod d, ‖M r 0‖ ^ 2 = ∑ x : ZMod d, ‖M r x‖ ^ 2 :=
          Finset.sum_congr rfl fun x _ ↦ by rw [hM_const x]
      _ = 1 := hrow_sum
  rw [Finset.sum_const, Finset.card_univ, ZMod.card d, nsmul_eq_mul] at hsum_const
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hsq : ‖M r s‖ ^ 2 = ((Real.sqrt d)⁻¹) ^ 2 := by
    rw [hM_const s, inv_pow, Real.sq_sqrt hd_pos.le]
    exact eq_inv_of_mul_eq_one_right (by linarith)
  exact (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg d))).mp hsq

/-- For any `d ≥ 1` (`[NeZero d]`), the inverse DFT `(dftZMod d)ᴴ` maps `bbrvPhase d 1` to a
vector whose entries all have unit modulus. -/
theorem norm_dftZMod_conjTranspose_mulVec_bbrvPhase (d : ℕ) [NeZero d] (r : ZMod d) :
    ‖((dftZMod d)ᴴ *ᵥ bbrvPhase d 1) r‖ = 1 := by
  have hnorm := norm_conjTranspose_bbrvUnitary_mul_bbrvUnitary_of_isUnit d
    (k₁ := 0) (k₂ := 1) (by simp) r 0
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hsq_pos : (Real.sqrt d)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hd_pos).ne'
  have hent : ((bbrvUnitary d 0)ᴴ * bbrvUnitary d 1) r 0 =
      ((Real.sqrt d : ℂ)⁻¹) * ((dftZMod d)ᴴ *ᵥ bbrvPhase d 1) r := by
    rw [bbrvUnitary_zero, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [bbrvUnitary_apply]
    simp only [WeylHeisenberg.rootOfUnity_zero, mul_zero, neg_zero, mul_one]
    ring
  rw [hent, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_eq_left₀ hsq_pos] at hnorm
  exact hnorm

/-- For any `d ≥ 1` (`[NeZero d]`), `dftZMod d` maps `fun j ↦ star (bbrvPhase d 1 j)` to a
vector whose entries all have unit modulus (`F†` biunimodularity in arbitrary dimension). -/
theorem norm_dftZMod_mulVec_star_bbrvPhase (d : ℕ) [NeZero d] (r : ZMod d) :
    ‖(dftZMod d *ᵥ (fun j ↦ star (bbrvPhase d 1 j))) r‖ = 1 := by
  have hstar : (dftZMod d *ᵥ (fun j ↦ star (bbrvPhase d 1 j))) r =
      star (((dftZMod d)ᴴ *ᵥ bbrvPhase d 1) r) := by
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Matrix.conjTranspose_apply,
      star_star]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym : dftZMod d r j = dftZMod d j r := by simp [dftZMod_apply, mul_comm]
    rw [hsym, mul_comm]
  rw [hstar, norm_star]
  exact norm_dftZMod_conjTranspose_mulVec_bbrvPhase d r

end BBRVPhaseAndUnitary

end Matrix

namespace QuantumInformation

section BBRVMUB

/-- The canonical `(p + 1)`-element BBRV basis family on `EuclideanSpace ℂ (ZMod p)` indexed by
`Option (ZMod p)`: `none` gives the computational (`Z`) basis and `some k` gives the column basis
of `Matrix.bbrvUnitary p k` (eigenbasis of `X Z^k`). -/
noncomputable def bbrvBasis (p : ℕ) [NeZero p] :
    Option (ZMod p) → OrthonormalBasis (ZMod p) ℂ (EuclideanSpace ℂ (ZMod p))
  | none => EuclideanSpace.basisFun (ZMod p) ℂ
  | some k => orthonormalBasisOfUnitary (Matrix.bbrvUnitary p k)
      (Matrix.bbrvUnitary_mem_unitaryGroup p k)

/-- At `none`, `QuantumInformation.bbrvBasis` is the standard basis `EuclideanSpace.basisFun`. -/
@[simp]
theorem bbrvBasis_none (p : ℕ) [NeZero p] :
    bbrvBasis p none = EuclideanSpace.basisFun (ZMod p) ℂ := by
  rfl

/-- At `some k`, `QuantumInformation.bbrvBasis` is `orthonormalBasisOfUnitary (bbrvUnitary p k)`. -/
@[simp]
theorem bbrvBasis_some (p : ℕ) [NeZero p] (k : ZMod p) :
    bbrvBasis p (some k) = orthonormalBasisOfUnitary (Matrix.bbrvUnitary p k)
      (Matrix.bbrvUnitary_mem_unitaryGroup p k) := by
  rfl

/-- Distinct bases in `QuantumInformation.bbrvBasis p` are pairwise mutually unbiased whenever `p`
is prime (`[Fact p.Prime]`). -/
theorem pairwise_areMutuallyUnbiased_bbrvBasis (p : ℕ) [Fact p.Prime] :
    Pairwise fun a b : Option (ZMod p) ↦
      AreMutuallyUnbiased (EuclideanSpace ℂ (ZMod p))
        (Set.range (bbrvBasis p a)) (Set.range (bbrvBasis p b)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Nonempty (ZMod p) := ⟨0⟩
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (ZMod p)) = p := by
    rw [finrank_euclideanSpace, ZMod.card p]
  have h_none_some (k : ZMod p) :
      AreMutuallyUnbiased (EuclideanSpace ℂ (ZMod p))
        (Set.range (bbrvBasis p none)) (Set.range (bbrvBasis p (some k))) := by
    rw [areMutuallyUnbiased_iff, hfin]
    refine ⟨(Fact.out : p.Prime).pos, isOrthonormalBasisSet_range_orthonormalBasis _,
      isOrthonormalBasisSet_range_orthonormalBasis _, ?_⟩
    rintro _ ⟨j, rfl⟩ _ ⟨r, rfl⟩
    have heval : ⟪bbrvBasis p none j, bbrvBasis p (some k) r⟫_ℂ =
        Matrix.bbrvUnitary p k j r := by
      rw [bbrvBasis_none, EuclideanSpace.basisFun_inner, bbrvBasis_some]
      simp [orthonormalBasisOfUnitary_apply]
    rw [heval, Matrix.bbrvUnitary_apply, norm_mul, norm_mul, Matrix.norm_bbrvPhase, mul_one]
    have hroot : ‖WeylHeisenberg.rootOfUnity (-(j * r))‖ = 1 := by
      rw [WeylHeisenberg.rootOfUnity_def]
      have harg : 2 * Real.pi * Complex.I * ((-(j * r)).val : ℂ) / (p : ℂ) =
          ((2 * Real.pi * ((-(j * r)).val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hroot, mul_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => exact (hab rfl).elim
    | some k => exact h_none_some k
  | some k₁ =>
    cases b with
    | none => exact (h_none_some k₁).symm
    | some k₂ =>
      have hne : k₁ ≠ k₂ := fun h ↦ hab (congrArg some h)
      have hunit : IsUnit (k₂ - k₁) := Ne.isUnit (sub_ne_zero.mpr hne.symm)
      rw [bbrvBasis_some, bbrvBasis_some, areMutuallyUnbiased_orthonormalBasisOfUnitary_iff,
        ZMod.card p]
      exact ⟨⟨0⟩, fun r s ↦
        Matrix.norm_conjTranspose_bbrvUnitary_mul_bbrvUnitary_of_isUnit p hunit r s⟩

/-- For every prime `p` (`[Fact p.Prime]`), the `p + 1` bases of `QuantumInformation.bbrvBasis p`
form a complete MUB set on `EuclideanSpace ℂ (ZMod p)`. -/
theorem isCompleteMUBSet_bbrvBasis (p : ℕ) [Fact p.Prime] :
    IsCompleteMUBSet (EuclideanSpace ℂ (ZMod p))
      (Set.range fun a : Option (ZMod p) ↦ Set.range (bbrvBasis p a)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine isCompleteMUBSet_range_of_pairwise ?_ ?_ (fun a ↦ Set.range (bbrvBasis p a))
    (fun a ↦ isOrthonormalBasisSet_range_orthonormalBasis (bbrvBasis p a)) ?_
  · rw [Fintype.card_option, ZMod.card p, finrank_euclideanSpace, ZMod.card p]
  · rw [finrank_euclideanSpace, ZMod.card p]
    exact (Fact.out : p.Prime).two_le
  · intro a b hab
    exact pairwise_areMutuallyUnbiased_bbrvBasis p hab

end BBRVMUB

end QuantumInformation
