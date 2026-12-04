/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.ReducedChannel
public import PaperLib.LinearAlgebra.QuantumInformation.SingleQubitStabilizer
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Randomized Pauli Measurement Distributions and Classical Shadow Datasets

This module constructs the discrete probability distributions arising from randomized local Pauli
measurements (classical shadows) on an arbitrary finite qubit index set `V`, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- the single-shot state measurement distribution `PaperLib.QuantumInformation.stateShadowProb` and
  `PaperLib.QuantumInformation.stateShadowPMF` over multi-qubit product stabilizer outcomes,
  together with exact classical shadow unbiasedness for Hermitian matrices and observable
  expectations;
- the single-shot channel and unitary measurement distributions
  `PaperLib.QuantumInformation.channelShadowProb`, `PaperLib.QuantumInformation.channelShadowPMF`,
  and `PaperLib.QuantumInformation.unitaryShadowPMF` over pairs of uniformly prepared product
  stabilizer inputs and randomized Pauli measurement outcomes, together with input-conditional and
  full process shadow unbiasedness;
- the i.i.d. `N`-sample product distribution `PaperLib.QuantumInformation.iidPMF` and its
  specializations `PaperLib.QuantumInformation.stateShadowDatasetPMF` and
  `PaperLib.QuantumInformation.channelShadowDatasetPMF` to shadow datasets of size `N`.

## Main definitions

- `PaperLib.QuantumInformation.StateShadowSample`, `PaperLib.QuantumInformation.stateShadowProb`,
  `PaperLib.QuantumInformation.stateShadowPMF`: single-shot randomized Pauli measurement sample
  space, Born-rule probabilities, and probability mass function for a quantum state.
- `PaperLib.QuantumInformation.ChannelShadowSample`,
  `PaperLib.QuantumInformation.channelShadowProb`, `PaperLib.QuantumInformation.channelShadowPMF`,
  `PaperLib.QuantumInformation.unitaryShadowPMF`: single-shot sample space, joint probabilities, and
  probability mass functions for CPTP channels and unitary conjugation channels.
- `PaperLib.QuantumInformation.StateShadowDataset`,
  `PaperLib.QuantumInformation.ChannelShadowDataset`, `PaperLib.QuantumInformation.iidPMF`,
  `PaperLib.QuantumInformation.stateShadowDatasetPMF`,
  `PaperLib.QuantumInformation.channelShadowDatasetPMF`: `N`-sample i.i.d. product distributions and
  state/channel classical shadow datasets.

## Main results

- `PaperLib.QuantumInformation.stateShadowProb_nonneg`,
  `PaperLib.QuantumInformation.sum_stateShadowProb_eq_re_trace`,
  `PaperLib.QuantumInformation.sum_stateShadowProb`,
  `PaperLib.QuantumInformation.stateShadowProb_le_one`,
  `PaperLib.QuantumInformation.stateShadowPMF_apply`: positivity, unit normalization, and mass
  evaluation for state shadow measurements.
- `PaperLib.QuantumInformation.sum_stateShadowProb_smul_prodSnapshot`,
  `PaperLib.QuantumInformation.sum_stateShadowProb_smul_trace_snapshot`,
  `PaperLib.QuantumInformation.sum_stateShadowProb_mul_trace_snapshot`,
  `PaperLib.QuantumInformation.multiQubit_shadow_inversion_dual`: classical shadow unbiasedness and
  dual shadow inversion for Hermitian states, operators, and observables.
- `PaperLib.QuantumInformation.channelShadowProb_nonneg`,
  `PaperLib.QuantumInformation.sum_channelShadowProb_snd`,
  `PaperLib.QuantumInformation.sum_channelShadowProb`,
  `PaperLib.QuantumInformation.channelShadowProb_le_one`,
  `PaperLib.QuantumInformation.channelShadowPMF_apply`,
  `PaperLib.QuantumInformation.unitaryShadowPMF_apply`: positivity, input marginal, and unit
  normalization for channel and unitary shadow measurements.
- `PaperLib.QuantumInformation.sum_channelShadowProb_smul_prodSnapshot_snd`,
  `PaperLib.QuantumInformation.sum_channelShadowProb_process_unbiased`: input-conditional and full
  process shadow unbiasedness for CPTP channels.
- `PaperLib.QuantumInformation.iidPMF_apply`, `PaperLib.QuantumInformation.iidPMF_apply_toReal`,
  `PaperLib.QuantumInformation.iidPMF_zero`, `PaperLib.QuantumInformation.iidPMF_map_eval`,
  `PaperLib.QuantumInformation.stateShadowDatasetPMF_apply`,
  `PaperLib.QuantumInformation.stateShadowDatasetPMF_apply_toReal`,
  `PaperLib.QuantumInformation.channelShadowDatasetPMF_apply`,
  `PaperLib.QuantumInformation.channelShadowDatasetPMF_apply_toReal`: product evaluation, zero-shot
  base case, and single-coordinate marginals for i.i.d. shadow datasets.

## References

- H.-Y. Huang, R. Kueng, and J. Preskill, "Predicting many properties of a quantum system from very
  few measurements", *Nature Physics* **16** (2020), no. 10, 1050–1057,
  `doi:10.1038/s41567-020-0932-7`.
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  `doi:10.1017/9781316848142`, ISBN 978-1-107-18056-7.
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th anniversary
  ed., Cambridge University Press, 2010, ISBN 978-1-107-00217-3.

## Tags

classical shadows, randomized Pauli measurements, quantum channels, probability mass function
-/

public section

open scoped Matrix MatrixGroups ENNReal ComplexOrder
open QuantumInformation PaperLib.QuantumChannel

namespace PaperLib.QuantumInformation

/-! ### Section 1: Randomized Pauli Measurement Distribution for a Quantum State -/

section StateShadow

variable {V : Type*}

/-- A single-shot classical shadow outcome on a qubit register `V`: a single-qubit stabilizer
eigenstate recorded at each qubit site. -/
abbrev StateShadowSample (V : Type*) : Type _ := V → SingleQubitStabilizer

/-- Born-rule probability of obtaining the product stabilizer outcome `φ` when measuring each
qubit of a state `ρ` independently in a uniformly random Pauli basis ($X$, $Y$, or $Z$):
$p_\rho(\varphi) = 3^{-|V|} \mathrm{Re}\,\mathrm{tr}(\rho\,\rho_\varphi)$. -/
noncomputable def stateShadowProb [Fintype V] [DecidableEq V]
    (ρ : Matrix (V → Bool) (V → Bool) ℂ) (φ : StateShadowSample V) : ℝ :=
  ((3 : ℝ) ^ Fintype.card V)⁻¹ *
    RCLike.re (ρ * SingleQubitStabilizer.prodDensity φ).trace

/-- Definitional expansion of `stateShadowProb`. -/
theorem stateShadowProb_def [Fintype V] [DecidableEq V]
    (ρ : Matrix (V → Bool) (V → Bool) ℂ) (φ : StateShadowSample V) :
    stateShadowProb ρ φ =
      ((3 : ℝ) ^ Fintype.card V)⁻¹ *
        RCLike.re (ρ * SingleQubitStabilizer.prodDensity φ).trace := by rfl

private lemma trace_mul_pureVecDensity {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) (v : n → ℂ) :
    (A * Matrix.pureVecDensity v).trace = star v ⬝ᵥ (A *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.pureVecDensity_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

private lemma trace_mul_isHermitian_eq_ofReal {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((RCLike.re (A * B).trace : ℝ) : ℂ) = (A * B).trace := by
  have hstar : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  have him : (A * B).trace.im = 0 := by
    have hconj : starRingEnd ℂ (A * B).trace = (A * B).trace := by
      simpa [Complex.star_def] using hstar
    exact Complex.conj_eq_iff_im.mp hconj
  exact Complex.ext (by simp) (by simp [him])

/-- `stateShadowProb` vanishes on the zero matrix. -/
@[simp] theorem stateShadowProb_zero [Fintype V] [DecidableEq V] (φ : StateShadowSample V) :
    stateShadowProb (0 : Matrix (V → Bool) (V → Bool) ℂ) φ = 0 := by
  simp [stateShadowProb_def]

/-- `stateShadowProb` is additive in the matrix argument. -/
theorem stateShadowProb_add [Fintype V] [DecidableEq V]
    (ρ σ : Matrix (V → Bool) (V → Bool) ℂ) (φ : StateShadowSample V) :
    stateShadowProb (ρ + σ) φ = stateShadowProb ρ φ + stateShadowProb σ φ := by
  simp [stateShadowProb_def, add_mul, Matrix.trace_add, map_add, mul_add]

/-- `stateShadowProb` is homogeneous with respect to real scalar multiplication. -/
theorem stateShadowProb_smul_real [Fintype V] [DecidableEq V]
    (r : ℝ) (ρ : Matrix (V → Bool) (V → Bool) ℂ) (φ : StateShadowSample V) :
    stateShadowProb (r • ρ) φ = r * stateShadowProb ρ φ := by
  rw [stateShadowProb_def, stateShadowProb_def, Matrix.smul_mul, Matrix.trace_smul,
    RCLike.smul_re]
  ring

/-- For every positive semidefinite matrix `ρ`, `stateShadowProb ρ φ` is nonnegative. -/
theorem stateShadowProb_nonneg [Fintype V] [DecidableEq V]
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : ρ.PosSemidef) (φ : StateShadowSample V) :
    0 ≤ stateShadowProb ρ φ := by
  rw [stateShadowProb_def]
  refine mul_nonneg (by positivity) ?_
  rw [SingleQubitStabilizer.prodDensity_eq_pureVecDensity, trace_mul_pureVecDensity]
  exact (Complex.nonneg_iff.mp
    (hρ.dotProduct_mulVec_nonneg (SingleQubitStabilizer.prodVec φ))).1

/-- Summing `stateShadowProb ρ φ` over all product stabilizer outcomes recovers
$\mathrm{Re}\,\mathrm{tr}(\rho)$. -/
theorem sum_stateShadowProb_eq_re_trace [Fintype V] [DecidableEq V]
    (ρ : Matrix (V → Bool) (V → Bool) ℂ) :
    ∑ φ : StateShadowSample V, stateShadowProb ρ φ = RCLike.re ρ.trace := by
  simp_rw [stateShadowProb_def]
  rw [← Finset.mul_sum, ← map_sum, ← Matrix.trace_sum, ← Finset.mul_sum, sum_prodDensity,
    Matrix.mul_smul, mul_one, Matrix.trace_smul, smul_eq_mul]
  have h3cast : ((3 : ℂ) ^ Fintype.card V) = (((3 : ℝ) ^ Fintype.card V : ℝ) : ℂ) := by
    push_cast; rfl
  rw [h3cast]
  change ((3 : ℝ) ^ Fintype.card V)⁻¹ * ((((3 : ℝ) ^ Fintype.card V : ℝ) : ℂ) * ρ.trace).re =
    ρ.trace.re
  rw [Complex.re_ofReal_mul, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0)), one_mul]

/-- For every density matrix `ρ`, the randomized Pauli measurement probabilities sum to $1$. -/
theorem sum_stateShadowProb [Fintype V] [DecidableEq V]
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∑ φ : StateShadowSample V, stateShadowProb ρ φ = 1 := by
  rw [sum_stateShadowProb_eq_re_trace, hρ.re_trace]

/-- Every randomized Pauli measurement probability of a density matrix is at most $1$. -/
theorem stateShadowProb_le_one [Fintype V] [DecidableEq V]
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : ρ.IsDensityMatrix) (φ : StateShadowSample V) :
    stateShadowProb ρ φ ≤ 1 := by
  calc stateShadowProb ρ φ
      ≤ ∑ ψ : StateShadowSample V, stateShadowProb ρ ψ :=
        Finset.single_le_sum (fun ψ _ ↦ stateShadowProb_nonneg hρ.posSemidef ψ)
          (Finset.mem_univ φ)
    _ = 1 := sum_stateShadowProb hρ

/-- Single-shot randomized Pauli measurement probability mass function for a density matrix `ρ`. -/
noncomputable def stateShadowPMF [Fintype V] [DecidableEq V]
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : ρ.IsDensityMatrix) :
    PMF (StateShadowSample V) :=
  PMF.ofFintype (fun φ ↦ ENNReal.ofReal (stateShadowProb ρ φ)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun φ _ ↦ stateShadowProb_nonneg hρ.posSemidef φ,
      sum_stateShadowProb hρ, ENNReal.ofReal_one]

/-- Definitional expansion of `stateShadowPMF`. -/
theorem stateShadowPMF_def [Fintype V] [DecidableEq V]
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : ρ.IsDensityMatrix) :
    stateShadowPMF hρ =
      PMF.ofFintype (fun φ ↦ ENNReal.ofReal (stateShadowProb ρ φ)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun φ _ ↦ stateShadowProb_nonneg hρ.posSemidef φ,
          sum_stateShadowProb hρ, ENNReal.ofReal_one]) := by rfl

/-- Evaluation of `stateShadowPMF` in `ℝ≥0∞`. -/
theorem stateShadowPMF_eval [Fintype V] [DecidableEq V]
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : ρ.IsDensityMatrix) (φ : StateShadowSample V) :
    stateShadowPMF hρ φ = ENNReal.ofReal (stateShadowProb ρ φ) := by
  rw [stateShadowPMF_def, PMF.ofFintype_apply]

/-- The real-valued mass of `stateShadowPMF hρ` at `φ` equals `stateShadowProb ρ φ`. -/
@[simp] theorem stateShadowPMF_apply [Fintype V] [DecidableEq V]
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : ρ.IsDensityMatrix) (φ : StateShadowSample V) :
    (stateShadowPMF hρ φ).toReal = stateShadowProb ρ φ := by
  rw [stateShadowPMF_eval, ENNReal.toReal_ofReal (stateShadowProb_nonneg hρ.posSemidef φ)]

/-- Every point mass of `stateShadowPMF` is finite. -/
theorem stateShadowPMF_apply_ne_top [Fintype V] [DecidableEq V]
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : ρ.IsDensityMatrix) (φ : StateShadowSample V) :
    stateShadowPMF hρ φ ≠ ⊤ := by
  rw [stateShadowPMF_eval]
  exact ENNReal.ofReal_ne_top

/-- Classical shadow unbiasedness for Hermitian matrices: the `stateShadowProb ρ`-weighted average
of the inverted product snapshots $\hat{\rho}_\varphi$ recovers $\rho$ exactly. -/
theorem sum_stateShadowProb_smul_prodSnapshot [Fintype V] [DecidableEq V]
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : ρ.IsHermitian) :
    ∑ φ : StateShadowSample V,
      stateShadowProb ρ φ • SingleQubitStabilizer.prodSnapshot φ = ρ := by
  have hterm : ∀ φ : StateShadowSample V,
      stateShadowProb ρ φ • SingleQubitStabilizer.prodSnapshot φ =
        ((3 : ℂ) ^ Fintype.card V)⁻¹ •
          ((ρ * SingleQubitStabilizer.prodDensity φ).trace •
            SingleQubitStabilizer.prodSnapshot φ) := fun φ ↦ by
    rw [stateShadowProb_def, ← algebraMap_smul ℂ, Complex.coe_algebraMap]
    push_cast
    rw [trace_mul_isHermitian_eq_ofReal hρ
      (SingleQubitStabilizer.isDensityMatrix_prodDensity φ).isHermitian, mul_smul]
  simp_rw [hterm]
  rw [← Finset.smul_sum]
  exact multiQubit_shadow_inversion ρ

/-- Complex-valued observable expectation unbiasedness for classical shadows: for any Hermitian
matrix `ρ` and any matrix `O`, the `stateShadowProb ρ`-weighted average of
$\mathrm{tr}(O\hat{\rho}_\varphi)$ equals $\mathrm{tr}(O\rho)$. -/
theorem sum_stateShadowProb_smul_trace_snapshot [Fintype V] [DecidableEq V]
    {ρ O : Matrix (V → Bool) (V → Bool) ℂ} (hρ : ρ.IsHermitian) :
    ∑ φ : StateShadowSample V,
      stateShadowProb ρ φ • (O * SingleQubitStabilizer.prodSnapshot φ).trace =
        (O * ρ).trace := by
  calc ∑ φ : StateShadowSample V,
        stateShadowProb ρ φ • (O * SingleQubitStabilizer.prodSnapshot φ).trace
      = (∑ φ : StateShadowSample V,
          stateShadowProb ρ φ • (O * SingleQubitStabilizer.prodSnapshot φ)).trace := by
        rw [Matrix.trace_sum]
        exact Finset.sum_congr rfl fun φ _ ↦ (Matrix.trace_smul _ _).symm
    _ = (O * ∑ φ : StateShadowSample V,
          stateShadowProb ρ φ • SingleQubitStabilizer.prodSnapshot φ).trace := by
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun φ _ ↦ (Matrix.mul_smul _ _ _).symm
    _ = (O * ρ).trace := by
        rw [sum_stateShadowProb_smul_prodSnapshot hρ]

/-- Real-part observable expectation unbiasedness for classical shadows: for any Hermitian
matrix `ρ` and any matrix `O`,
$\sum_\varphi p_\rho(\varphi)\,\mathrm{Re}\,\mathrm{tr}(O\hat{\rho}_\varphi) =
\mathrm{Re}\,\mathrm{tr}(O\rho)$. -/
theorem sum_stateShadowProb_mul_trace_snapshot [Fintype V] [DecidableEq V]
    {ρ O : Matrix (V → Bool) (V → Bool) ℂ} (hρ : ρ.IsHermitian) :
    ∑ φ : StateShadowSample V,
      stateShadowProb ρ φ * RCLike.re (O * SingleQubitStabilizer.prodSnapshot φ).trace =
        RCLike.re (O * ρ).trace := by
  have h := congrArg (RCLike.re (K := ℂ)) (sum_stateShadowProb_smul_trace_snapshot (O := O) hρ)
  simpa only [map_sum, RCLike.smul_re] using h

/-- Dual multi-qubit classical shadow inversion identity: for any matrix
$A \in \mathrm{Mat}_{(V \to \mathrm{Bool}) \times (V \to \mathrm{Bool})}(\mathbb{C})$,
$3^{-|V|} \sum_{\varphi : V \to \mathcal{S}_1} \mathrm{tr}(A\hat{\rho}_\varphi)\,\rho_\varphi = A$.
-/
theorem multiQubit_shadow_inversion_dual [Fintype V] [DecidableEq V]
    (A : Matrix (V → Bool) (V → Bool) ℂ) :
    ((3 : ℂ) ^ Fintype.card V)⁻¹ •
        ∑ φ : StateShadowSample V,
          (A * SingleQubitStabilizer.prodSnapshot φ).trace •
            SingleQubitStabilizer.prodDensity φ = A := by
  have htr : ∀ B : Matrix (V → Bool) (V → Bool) ℂ,
      (B * (((3 : ℂ) ^ Fintype.card V)⁻¹ •
        ∑ φ : StateShadowSample V,
          (A * SingleQubitStabilizer.prodSnapshot φ).trace •
            SingleQubitStabilizer.prodDensity φ)).trace = (B * A).trace := fun B ↦ by
    rw [Matrix.mul_smul, Matrix.trace_smul, Finset.mul_sum, Matrix.trace_sum]
    calc ((3 : ℂ) ^ Fintype.card V)⁻¹ •
          ∑ φ : StateShadowSample V,
            (B * ((A * SingleQubitStabilizer.prodSnapshot φ).trace •
              SingleQubitStabilizer.prodDensity φ)).trace
        = ((3 : ℂ) ^ Fintype.card V)⁻¹ •
            ∑ φ : StateShadowSample V,
              (A * ((B * SingleQubitStabilizer.prodDensity φ).trace •
                SingleQubitStabilizer.prodSnapshot φ)).trace := by
          congr 1
          refine Finset.sum_congr rfl fun φ _ ↦ ?_
          rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul,
            smul_eq_mul, smul_eq_mul, mul_comm]
      _ = (A * (((3 : ℂ) ^ Fintype.card V)⁻¹ •
            ∑ φ : StateShadowSample V,
              (B * SingleQubitStabilizer.prodDensity φ).trace •
                SingleQubitStabilizer.prodSnapshot φ)).trace := by
          rw [Matrix.mul_smul, Matrix.trace_smul, Finset.mul_sum, Matrix.trace_sum]
      _ = (A * B).trace := by rw [multiQubit_shadow_inversion B]
      _ = (B * A).trace := Matrix.trace_mul_comm A B
  ext x y
  have hxy := htr (Matrix.single y x (1 : ℂ))
  have hsingle : ∀ M : Matrix (V → Bool) (V → Bool) ℂ,
      (Matrix.single y x (1 : ℂ) * M).trace = M x y := fun M ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simpa only [hsingle] using hxy

end StateShadow

/-! ### Section 2: Randomized Measurement Distribution for a Quantum Channel or Unitary -/

section ChannelShadow

variable {V : Type*}

/-- A single-shot classical shadow outcome for an unknown quantum channel on `V`: a pair
`(φ₁, φ₂)` consisting of a prepared product stabilizer input state `φ₁` and a randomized Pauli
measurement outcome `φ₂`. -/
abbrev ChannelShadowSample (V : Type*) : Type _ :=
  (V → SingleQubitStabilizer) × (V → SingleQubitStabilizer)

/-- Joint probability of uniformly preparing the product stabilizer input state `s.1`, applying
the linear map `Φ`, and measuring the randomized Pauli outcome `s.2`:
$p_\Phi(\varphi_1, \varphi_2) = 6^{-|V|} p_{\Phi(\rho_{\varphi_1})}(\varphi_2)$. -/
noncomputable def channelShadowProb [Fintype V] [DecidableEq V]
    (Φ : Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix (V → Bool) (V → Bool) ℂ)
    (s : ChannelShadowSample V) : ℝ :=
  ((6 : ℝ) ^ Fintype.card V)⁻¹ * stateShadowProb (Φ (SingleQubitStabilizer.prodDensity s.1)) s.2

/-- Definitional expansion of `channelShadowProb`. -/
theorem channelShadowProb_def [Fintype V] [DecidableEq V]
    (Φ : Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix (V → Bool) (V → Bool) ℂ)
    (s : ChannelShadowSample V) :
    channelShadowProb Φ s =
      ((6 : ℝ) ^ Fintype.card V)⁻¹ *
        stateShadowProb (Φ (SingleQubitStabilizer.prodDensity s.1)) s.2 := by rfl

private lemma isDensityMatrix_map_of_isCPTP {A B : Type*} [Fintype A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : PaperLib.QuantumChannel.IsCPTP Φ)
    {ρ : Matrix A A ℂ} (hρ : ρ.IsDensityMatrix) :
    (Φ ρ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  exact ⟨hΦ.posSemidef hρ.posSemidef, (hΦ.isTracePreserving.apply ρ).trans hρ.trace⟩

/-- Explicit evaluation of `channelShadowProb` for a unitary conjugation channel. -/
theorem channelShadowProb_unitaryMap [Fintype V] [DecidableEq V]
    (U : Matrix (V → Bool) (V → Bool) ℂ) (s : ChannelShadowSample V) :
    channelShadowProb (PaperLib.QuantumChannel.unitaryMap U) s =
      ((6 : ℝ) ^ Fintype.card V)⁻¹ *
        stateShadowProb (U * SingleQubitStabilizer.prodDensity s.1 * Uᴴ) s.2 := by
  rw [channelShadowProb_def, PaperLib.QuantumChannel.unitaryMap_apply]

/-- For every CPTP channel `Φ`, `channelShadowProb Φ s` is nonnegative. -/
theorem channelShadowProb_nonneg [Fintype V] [DecidableEq V]
    {Φ : Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix (V → Bool) (V → Bool) ℂ}
    (hΦ : PaperLib.QuantumChannel.IsCPTP Φ) (s : ChannelShadowSample V) :
    0 ≤ channelShadowProb Φ s := by
  rw [channelShadowProb_def]
  exact mul_nonneg (by positivity)
    (stateShadowProb_nonneg
      (hΦ.posSemidef (SingleQubitStabilizer.isDensityMatrix_prodDensity s.1).posSemidef) s.2)

/-- Summing `channelShadowProb Φ (φ₁, φ₂)` over the measurement outcome `φ₂` recovers the
uniform input probability $6^{-|V|}$. -/
theorem sum_channelShadowProb_snd [Fintype V] [DecidableEq V]
    {Φ : Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix (V → Bool) (V → Bool) ℂ}
    (hΦ : PaperLib.QuantumChannel.IsCPTP Φ) (φ₁ : StateShadowSample V) :
    ∑ φ₂ : StateShadowSample V, channelShadowProb Φ (φ₁, φ₂) =
      ((6 : ℝ) ^ Fintype.card V)⁻¹ := by
  simp_rw [channelShadowProb_def]
  rw [← Finset.mul_sum,
    sum_stateShadowProb
      (isDensityMatrix_map_of_isCPTP hΦ (SingleQubitStabilizer.isDensityMatrix_prodDensity φ₁)),
    mul_one]

/-- For every CPTP channel `Φ`, the randomized channel measurement probabilities sum to $1$. -/
theorem sum_channelShadowProb [Fintype V] [DecidableEq V]
    {Φ : Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix (V → Bool) (V → Bool) ℂ}
    (hΦ : PaperLib.QuantumChannel.IsCPTP Φ) :
    ∑ s : ChannelShadowSample V, channelShadowProb Φ s = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_channelShadowProb_snd hΦ]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
    card_singleQubitStabilizer, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (6 : ℝ) ≠ 0))

/-- Every randomized channel measurement probability of a CPTP channel is at most $1$. -/
theorem channelShadowProb_le_one [Fintype V] [DecidableEq V]
    {Φ : Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix (V → Bool) (V → Bool) ℂ}
    (hΦ : PaperLib.QuantumChannel.IsCPTP Φ) (s : ChannelShadowSample V) :
    channelShadowProb Φ s ≤ 1 := by
  calc channelShadowProb Φ s
      ≤ ∑ t : ChannelShadowSample V, channelShadowProb Φ t :=
        Finset.single_le_sum (fun t _ ↦ channelShadowProb_nonneg hΦ t) (Finset.mem_univ s)
    _ = 1 := sum_channelShadowProb hΦ

/-- Single-shot randomized measurement probability mass function for a CPTP channel `Φ`. -/
noncomputable def channelShadowPMF [Fintype V] [DecidableEq V]
    {Φ : Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix (V → Bool) (V → Bool) ℂ}
    (hΦ : PaperLib.QuantumChannel.IsCPTP Φ) : PMF (ChannelShadowSample V) :=
  PMF.ofFintype (fun s ↦ ENNReal.ofReal (channelShadowProb Φ s)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ channelShadowProb_nonneg hΦ s,
      sum_channelShadowProb hΦ, ENNReal.ofReal_one]

/-- Definitional expansion of `channelShadowPMF`. -/
theorem channelShadowPMF_def [Fintype V] [DecidableEq V]
    {Φ : Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix (V → Bool) (V → Bool) ℂ}
    (hΦ : PaperLib.QuantumChannel.IsCPTP Φ) :
    channelShadowPMF hΦ =
      PMF.ofFintype (fun s ↦ ENNReal.ofReal (channelShadowProb Φ s)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ channelShadowProb_nonneg hΦ s,
          sum_channelShadowProb hΦ, ENNReal.ofReal_one]) := by rfl

/-- Evaluation of `channelShadowPMF` in `ℝ≥0∞`. -/
theorem channelShadowPMF_eval [Fintype V] [DecidableEq V]
    {Φ : Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix (V → Bool) (V → Bool) ℂ}
    (hΦ : PaperLib.QuantumChannel.IsCPTP Φ) (s : ChannelShadowSample V) :
    channelShadowPMF hΦ s = ENNReal.ofReal (channelShadowProb Φ s) := by
  rw [channelShadowPMF_def, PMF.ofFintype_apply]

/-- The real-valued mass of `channelShadowPMF hΦ` at `s` equals `channelShadowProb Φ s`. -/
@[simp] theorem channelShadowPMF_apply [Fintype V] [DecidableEq V]
    {Φ : Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix (V → Bool) (V → Bool) ℂ}
    (hΦ : PaperLib.QuantumChannel.IsCPTP Φ) (s : ChannelShadowSample V) :
    (channelShadowPMF hΦ s).toReal = channelShadowProb Φ s := by
  rw [channelShadowPMF_eval, ENNReal.toReal_ofReal (channelShadowProb_nonneg hΦ s)]

/-- Every point mass of `channelShadowPMF` is finite. -/
theorem channelShadowPMF_apply_ne_top [Fintype V] [DecidableEq V]
    {Φ : Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix (V → Bool) (V → Bool) ℂ}
    (hΦ : PaperLib.QuantumChannel.IsCPTP Φ) (s : ChannelShadowSample V) :
    channelShadowPMF hΦ s ≠ ⊤ := by
  rw [channelShadowPMF_eval]
  exact ENNReal.ofReal_ne_top

/-- Single-shot randomized measurement probability mass function for a unitary channel
`X ↦ U X Uᴴ`. -/
noncomputable def unitaryShadowPMF [Fintype V] [DecidableEq V]
    {U : Matrix (V → Bool) (V → Bool) ℂ} (hU : U ∈ Matrix.unitaryGroup (V → Bool) ℂ) :
    PMF (ChannelShadowSample V) :=
  channelShadowPMF (PaperLib.QuantumChannel.isCPTP_unitaryMap hU)

/-- Definitional expansion of `unitaryShadowPMF`. -/
theorem unitaryShadowPMF_def [Fintype V] [DecidableEq V]
    {U : Matrix (V → Bool) (V → Bool) ℂ} (hU : U ∈ Matrix.unitaryGroup (V → Bool) ℂ) :
    unitaryShadowPMF hU = channelShadowPMF (PaperLib.QuantumChannel.isCPTP_unitaryMap hU) := by rfl

/-- Evaluation of `unitaryShadowPMF` in `ℝ≥0∞`. -/
theorem unitaryShadowPMF_eval [Fintype V] [DecidableEq V]
    {U : Matrix (V → Bool) (V → Bool) ℂ} (hU : U ∈ Matrix.unitaryGroup (V → Bool) ℂ)
    (s : ChannelShadowSample V) :
    unitaryShadowPMF hU s =
      ENNReal.ofReal (channelShadowProb (PaperLib.QuantumChannel.unitaryMap U) s) := by
  rw [unitaryShadowPMF_def, channelShadowPMF_eval]

/-- The real-valued mass of `unitaryShadowPMF hU` at `s` equals
`channelShadowProb (PaperLib.QuantumChannel.unitaryMap U) s`. -/
@[simp] theorem unitaryShadowPMF_apply [Fintype V] [DecidableEq V]
    {U : Matrix (V → Bool) (V → Bool) ℂ} (hU : U ∈ Matrix.unitaryGroup (V → Bool) ℂ)
    (s : ChannelShadowSample V) :
    (unitaryShadowPMF hU s).toReal =
      channelShadowProb (PaperLib.QuantumChannel.unitaryMap U) s := by
  rw [unitaryShadowPMF_def, channelShadowPMF_apply]

/-- Conditional classical shadow unbiasedness for a CPTP channel `Φ` on a fixed product stabilizer
input `φ₁`: summing `6^{|V|} p_Φ(φ₁, φ₂) \hat{\rho}_{φ₂}` over `φ₂` recovers `Φ(ρ_{φ₁})`. -/
theorem sum_channelShadowProb_smul_prodSnapshot_snd [Fintype V] [DecidableEq V]
    {Φ : Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix (V → Bool) (V → Bool) ℂ}
    (hΦ : PaperLib.QuantumChannel.IsCPTP Φ) (φ₁ : StateShadowSample V) :
    ((6 : ℝ) ^ Fintype.card V) •
        ∑ φ₂ : StateShadowSample V,
          channelShadowProb Φ (φ₁, φ₂) • SingleQubitStabilizer.prodSnapshot φ₂ =
      Φ (SingleQubitStabilizer.prodDensity φ₁) := by
  rw [Finset.smul_sum]
  have hterm : ∀ φ₂ : StateShadowSample V,
      ((6 : ℝ) ^ Fintype.card V) •
          (channelShadowProb Φ (φ₁, φ₂) • SingleQubitStabilizer.prodSnapshot φ₂) =
        stateShadowProb (Φ (SingleQubitStabilizer.prodDensity φ₁)) φ₂ •
          SingleQubitStabilizer.prodSnapshot φ₂ := fun φ₂ ↦ by
    rw [channelShadowProb_def, smul_smul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (6 : ℝ) ≠ 0)), one_mul]
  simp_rw [hterm]
  exact sum_stateShadowProb_smul_prodSnapshot
    (isDensityMatrix_map_of_isCPTP hΦ
      (SingleQubitStabilizer.isDensityMatrix_prodDensity φ₁)).isHermitian

private lemma sum_channelShadowProb_process_inner [Fintype V] [DecidableEq V]
    {Φ : Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix (V → Bool) (V → Bool) ℂ}
    (hΦ : PaperLib.QuantumChannel.IsCPTP Φ)
    (ρ O : Matrix (V → Bool) (V → Bool) ℂ) (φ₁ : StateShadowSample V) :
    ∑ φ₂ : StateShadowSample V,
        channelShadowProb Φ (φ₁, φ₂) *
          (((2 : ℝ) ^ Fintype.card V) *
            RCLike.re (ρ * SingleQubitStabilizer.prodSnapshot φ₁).trace *
            RCLike.re (O * SingleQubitStabilizer.prodSnapshot φ₂).trace) =
      ((3 : ℝ) ^ Fintype.card V)⁻¹ *
        RCLike.re (ρ * SingleQubitStabilizer.prodSnapshot φ₁).trace *
        RCLike.re (O * Φ (SingleQubitStabilizer.prodDensity φ₁)).trace := by
  have hcoeff : ((6 : ℝ) ^ Fintype.card V)⁻¹ * ((2 : ℝ) ^ Fintype.card V) =
      ((3 : ℝ) ^ Fintype.card V)⁻¹ := by
    have h6 : (6 : ℝ) ^ Fintype.card V = (2 : ℝ) ^ Fintype.card V * (3 : ℝ) ^ Fintype.card V := by
      rw [← mul_pow]; norm_num
    rw [h6, mul_inv, mul_comm ((2 : ℝ) ^ Fintype.card V)⁻¹, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), mul_one]
  have hrearr : ∀ φ₂ : StateShadowSample V,
      channelShadowProb Φ (φ₁, φ₂) *
          (((2 : ℝ) ^ Fintype.card V) *
            RCLike.re (ρ * SingleQubitStabilizer.prodSnapshot φ₁).trace *
            RCLike.re (O * SingleQubitStabilizer.prodSnapshot φ₂).trace) =
        (((3 : ℝ) ^ Fintype.card V)⁻¹ *
          RCLike.re (ρ * SingleQubitStabilizer.prodSnapshot φ₁).trace) *
          (stateShadowProb (Φ (SingleQubitStabilizer.prodDensity φ₁)) φ₂ *
            RCLike.re (O * SingleQubitStabilizer.prodSnapshot φ₂).trace) := fun φ₂ ↦ by
    rw [channelShadowProb_def]
    calc ((6 : ℝ) ^ Fintype.card V)⁻¹ *
            stateShadowProb (Φ (SingleQubitStabilizer.prodDensity φ₁)) φ₂ *
            ((2 : ℝ) ^ Fintype.card V *
              RCLike.re (ρ * SingleQubitStabilizer.prodSnapshot φ₁).trace *
              RCLike.re (O * SingleQubitStabilizer.prodSnapshot φ₂).trace)
        = (((6 : ℝ) ^ Fintype.card V)⁻¹ * (2 : ℝ) ^ Fintype.card V *
            RCLike.re (ρ * SingleQubitStabilizer.prodSnapshot φ₁).trace) *
            (stateShadowProb (Φ (SingleQubitStabilizer.prodDensity φ₁)) φ₂ *
              RCLike.re (O * SingleQubitStabilizer.prodSnapshot φ₂).trace) := by ring
      _ = _ := by rw [hcoeff]
  simp_rw [hrearr]
  rw [← Finset.mul_sum,
    sum_stateShadowProb_mul_trace_snapshot (O := O)
      (isDensityMatrix_map_of_isCPTP hΦ
        (SingleQubitStabilizer.isDensityMatrix_prodDensity φ₁)).isHermitian]

private lemma sum_prodDensity_re_trace_prodSnapshot [Fintype V] [DecidableEq V]
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : ρ.IsHermitian) :
    ∑ φ₁ : StateShadowSample V,
      (((3 : ℝ) ^ Fintype.card V)⁻¹ *
        RCLike.re (ρ * SingleQubitStabilizer.prodSnapshot φ₁).trace) •
        SingleQubitStabilizer.prodDensity φ₁ = ρ := by
  have hterm : ∀ φ₁ : StateShadowSample V,
      (((3 : ℝ) ^ Fintype.card V)⁻¹ *
        RCLike.re (ρ * SingleQubitStabilizer.prodSnapshot φ₁).trace) •
        SingleQubitStabilizer.prodDensity φ₁ =
      ((3 : ℂ) ^ Fintype.card V)⁻¹ •
        ((ρ * SingleQubitStabilizer.prodSnapshot φ₁).trace •
          SingleQubitStabilizer.prodDensity φ₁) := fun φ₁ ↦ by
    rw [← algebraMap_smul ℂ, Complex.coe_algebraMap]
    push_cast
    rw [trace_mul_isHermitian_eq_ofReal hρ
      (SingleQubitStabilizer.isHermitian_prodSnapshot φ₁), mul_smul]
  simp_rw [hterm]
  rw [← Finset.smul_sum]
  exact multiQubit_shadow_inversion_dual ρ

/-- Full process shadow unbiasedness for a CPTP channel `Φ`: for any Hermitian input matrix `ρ`
and any matrix `O`, weighting `tr(ρ \hat{\rho}_{s.1}) * tr(O \hat{\rho}_{s.2})` by
$2^{|V|} p_\Phi(s)$ recovers $\mathrm{Re}\,\mathrm{tr}(O\,\Phi(\rho))$. -/
theorem sum_channelShadowProb_process_unbiased [Fintype V] [DecidableEq V]
    {Φ : Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix (V → Bool) (V → Bool) ℂ}
    (hΦ : PaperLib.QuantumChannel.IsCPTP Φ)
    {ρ O : Matrix (V → Bool) (V → Bool) ℂ} (hρ : ρ.IsHermitian) :
    ∑ s : ChannelShadowSample V,
      channelShadowProb Φ s *
        (((2 : ℝ) ^ Fintype.card V) *
          RCLike.re (ρ * SingleQubitStabilizer.prodSnapshot s.1).trace *
          RCLike.re (O * SingleQubitStabilizer.prodSnapshot s.2).trace) =
      RCLike.re (O * Φ ρ).trace := by
  -- Step 1: Sum over the measurement outcome `φ₂` via state shadow unbiasedness.
  rw [Fintype.sum_prod_type]
  simp_rw [sum_channelShadowProb_process_inner hΦ ρ O]
  -- Step 2: Reconstruct `Φ ρ` from the dual inversion expansion of `ρ` by `ℝ`-linearity.
  have hΦsum :
      Φ ρ = ∑ φ₁ : StateShadowSample V,
        (((3 : ℝ) ^ Fintype.card V)⁻¹ *
          RCLike.re (ρ * SingleQubitStabilizer.prodSnapshot φ₁).trace) •
          Φ (SingleQubitStabilizer.prodDensity φ₁) := by
    conv_lhs => rw [← sum_prodDensity_re_trace_prodSnapshot hρ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun φ₁ _ ↦ ?_
    rw [← algebraMap_smul ℂ _ (SingleQubitStabilizer.prodDensity φ₁),
      ← algebraMap_smul ℂ _ (Φ (SingleQubitStabilizer.prodDensity φ₁)), map_smul]
  conv_rhs => rw [hΦsum]
  rw [Finset.mul_sum, Matrix.trace_sum, map_sum]
  refine Finset.sum_congr rfl fun φ₁ _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, RCLike.smul_re]

end ChannelShadow

/-! ### Section 3: i.i.d. Datasets of Size `N` and Non-Vacuity Witness -/

section Datasets

/-- An `N`-sample dataset of single-shot randomized Pauli state measurements on qubit register
`V`. -/
abbrev StateShadowDataset (V : Type*) (N : ℕ) : Type _ := Fin N → StateShadowSample V

/-- An `N`-sample dataset of single-shot randomized channel measurements on qubit register `V`. -/
abbrev ChannelShadowDataset (V : Type*) (N : ℕ) : Type _ := Fin N → ChannelShadowSample V

/-- The `N`-fold i.i.d. product probability mass function on `Fin N → α` associated to a discrete
distribution `p : PMF α` on a finite type `α`. -/
noncomputable def iidPMF {α : Type*} [Fintype α] (p : PMF α) (N : ℕ) : PMF (Fin N → α) :=
  PMF.ofFintype (fun f : Fin N → α ↦ ∏ k : Fin N, p (f k)) <| by
    rw [← Fintype.prod_sum fun (_ : Fin N) (a : α) ↦ p a]
    simp [(hasSum_fintype p).unique p.hasSum_coe_one]

/-- Definitional expansion of `iidPMF`. -/
theorem iidPMF_def {α : Type*} [Fintype α] (p : PMF α) (N : ℕ) :
    iidPMF p N =
      PMF.ofFintype (fun f : Fin N → α ↦ ∏ k : Fin N, p (f k)) (by
        rw [← Fintype.prod_sum fun (_ : Fin N) (a : α) ↦ p a]
        simp [(hasSum_fintype p).unique p.hasSum_coe_one]) := by rfl

/-- Pointwise evaluation of `iidPMF`: the probability of a tuple `f` is the product of the
coordinate probabilities. -/
@[simp, grind =] theorem iidPMF_apply {α : Type*} [Fintype α] (p : PMF α) (N : ℕ)
    (f : Fin N → α) : iidPMF p N f = ∏ k : Fin N, p (f k) := by
  rw [iidPMF_def, PMF.ofFintype_apply]

/-- Every point mass of `iidPMF` is finite. -/
theorem iidPMF_apply_ne_top {α : Type*} [Fintype α] (p : PMF α) (N : ℕ) (f : Fin N → α) :
    iidPMF p N f ≠ ⊤ := by
  rw [iidPMF_apply]
  exact ENNReal.prod_ne_top fun k _ ↦ p.apply_ne_top (f k)

/-- Real-valued pointwise evaluation of `iidPMF`. -/
theorem iidPMF_apply_toReal {α : Type*} [Fintype α] (p : PMF α) (N : ℕ) (f : Fin N → α) :
    (iidPMF p N f).toReal = ∏ k : Fin N, (p (f k)).toReal := by
  rw [iidPMF_apply, ENNReal.toReal_prod]

/-- A zero-sample i.i.d. product distribution is the Dirac mass at `Fin.elim0`. -/
@[simp] theorem iidPMF_zero {α : Type*} [Fintype α] (p : PMF α) :
    iidPMF p 0 = PMF.pure Fin.elim0 := by
  ext f
  have hf : f = Fin.elim0 := Subsingleton.elim f Fin.elim0
  subst hf
  simp

/-- Every single-coordinate marginal of `iidPMF p N` equals `p`. -/
theorem iidPMF_map_eval {α : Type*} [Fintype α] (p : PMF α) {N : ℕ} (k : Fin N) :
    (iidPMF p N).map (fun f ↦ f k) = p := by
  classical
  ext a
  rw [PMF.map_apply, tsum_fintype]
  -- Step 1: Split `Fin N → α` at coordinate `k` to isolate the `k`-th factor `p a`.
  have hsum :
      ∑ f : Fin N → α, (if a = f k then iidPMF p N f else 0) =
        ∑ g : {j : Fin N // j ≠ k} → α,
          p a * ∏ j : {j : Fin N // j ≠ k}, p (g j) := by
    let e : (Fin N → α) ≃ α × ({j : Fin N // j ≠ k} → α) :=
      Equiv.piSplitAt k (fun _ : Fin N ↦ α)
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hk : e.symm (a, g) k = a := by simp [e]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hk.symm).elim, iidPMF_apply,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), hk]
      congr 1
      refine Finset.prod_bij (fun (j : Fin N) (hj : j ∈ Finset.univ.erase k) ↦
          ⟨j, (Finset.mem_erase.mp hj).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ h ↦ congrArg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
        (fun j hj ↦ ?_)
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      simp [e, hjk]
    · intro b _ hba
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      have hk : e.symm (b, g) k = b := by simp [e]
      exact ite_eq_right_iff.mpr fun h ↦ (hba (h.trans hk).symm).elim
    · intro hmem; exact (hmem (Finset.mem_univ a)).elim
  -- Step 2: Sum the product of remaining coordinates to `1` via normalization of `p`.
  rw [hsum, ← Finset.mul_sum, ← Fintype.prod_sum fun (_ : {j : Fin N // j ≠ k}) (x : α) ↦ p x]
  simp [(hasSum_fintype p).unique p.hasSum_coe_one]

/-- Probability mass function of an `N`-sample i.i.d. state classical shadow dataset for a density
matrix `ρ`. -/
noncomputable def stateShadowDatasetPMF {V : Type*} [Fintype V] [DecidableEq V]
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : ρ.IsDensityMatrix) (N : ℕ) :
    PMF (StateShadowDataset V N) :=
  iidPMF (stateShadowPMF hρ) N

/-- Definitional expansion of `stateShadowDatasetPMF`. -/
theorem stateShadowDatasetPMF_def {V : Type*} [Fintype V] [DecidableEq V]
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : ρ.IsDensityMatrix) (N : ℕ) :
    stateShadowDatasetPMF hρ N = iidPMF (stateShadowPMF hρ) N := by rfl

/-- Pointwise evaluation of `stateShadowDatasetPMF` in `ℝ≥0∞`. -/
@[simp, grind =] theorem stateShadowDatasetPMF_apply {V : Type*} [Fintype V] [DecidableEq V]
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : ρ.IsDensityMatrix) (N : ℕ)
    (D : StateShadowDataset V N) :
    stateShadowDatasetPMF hρ N D = ∏ k : Fin N, stateShadowPMF hρ (D k) := by
  rw [stateShadowDatasetPMF_def, iidPMF_apply]

/-- Real-valued pointwise evaluation of `stateShadowDatasetPMF`. -/
theorem stateShadowDatasetPMF_apply_toReal {V : Type*} [Fintype V] [DecidableEq V]
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : ρ.IsDensityMatrix) (N : ℕ)
    (D : StateShadowDataset V N) :
    (stateShadowDatasetPMF hρ N D).toReal = ∏ k : Fin N, stateShadowProb ρ (D k) := by
  rw [stateShadowDatasetPMF_def, iidPMF_apply_toReal]
  simp

/-- Probability mass function of an `N`-sample i.i.d. channel classical shadow dataset for a CPTP
channel `Φ`. -/
noncomputable def channelShadowDatasetPMF {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix (V → Bool) (V → Bool) ℂ}
    (hΦ : PaperLib.QuantumChannel.IsCPTP Φ) (N : ℕ) : PMF (ChannelShadowDataset V N) :=
  iidPMF (channelShadowPMF hΦ) N

/-- Definitional expansion of `channelShadowDatasetPMF`. -/
theorem channelShadowDatasetPMF_def {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix (V → Bool) (V → Bool) ℂ}
    (hΦ : PaperLib.QuantumChannel.IsCPTP Φ) (N : ℕ) :
    channelShadowDatasetPMF hΦ N = iidPMF (channelShadowPMF hΦ) N := by rfl

/-- Pointwise evaluation of `channelShadowDatasetPMF` in `ℝ≥0∞`. -/
@[simp, grind =] theorem channelShadowDatasetPMF_apply {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix (V → Bool) (V → Bool) ℂ}
    (hΦ : PaperLib.QuantumChannel.IsCPTP Φ) (N : ℕ) (D : ChannelShadowDataset V N) :
    channelShadowDatasetPMF hΦ N D = ∏ k : Fin N, channelShadowPMF hΦ (D k) := by
  rw [channelShadowDatasetPMF_def, iidPMF_apply]

/-- Real-valued pointwise evaluation of `channelShadowDatasetPMF`. -/
theorem channelShadowDatasetPMF_apply_toReal {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix (V → Bool) (V → Bool) ℂ}
    (hΦ : PaperLib.QuantumChannel.IsCPTP Φ) (N : ℕ) (D : ChannelShadowDataset V N) :
    (channelShadowDatasetPMF hΦ N D).toReal = ∏ k : Fin N, channelShadowProb Φ (D k) := by
  rw [channelShadowDatasetPMF_def, iidPMF_apply_toReal]
  simp

private theorem exists_singleQubit_randomizedMeasurement_witness :
    ∃ (ρ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (hρ : ρ.IsDensityMatrix)
      (Φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ →ₗ[ℂ]
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (hΦ : PaperLib.QuantumChannel.IsCPTP Φ),
      let φ0 : StateShadowSample (Fin 1) := fun _ ↦ SingleQubitStabilizer.ket0
      let φ1 : StateShadowSample (Fin 1) := fun _ ↦ SingleQubitStabilizer.ket1
      let φp : StateShadowSample (Fin 1) := fun _ ↦ SingleQubitStabilizer.ketPlus
      stateShadowProb ρ φ0 = 1 / 3 ∧
      stateShadowProb ρ φ1 = 0 ∧
      stateShadowProb ρ φp = 1 / 6 ∧
      channelShadowProb Φ (φ0, φ0) = 1 / 18 ∧
      (stateShadowDatasetPMF hρ 2 fun _ ↦ φ0).toReal = 1 / 9 ∧
      (channelShadowDatasetPMF hΦ 2 fun _ ↦ (φ0, φ0)).toReal = 1 / 324 := by
  let φ0 : StateShadowSample (Fin 1) := fun _ ↦ SingleQubitStabilizer.ket0
  let φ1 : StateShadowSample (Fin 1) := fun _ ↦ SingleQubitStabilizer.ket1
  let φp : StateShadowSample (Fin 1) := fun _ ↦ SingleQubitStabilizer.ketPlus
  let ρ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := SingleQubitStabilizer.prodDensity φ0
  have hρ : ρ.IsDensityMatrix := SingleQubitStabilizer.isDensityMatrix_prodDensity φ0
  let Φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := LinearMap.id
  have hΦ : PaperLib.QuantumChannel.IsCPTP Φ := PaperLib.QuantumChannel.isCPTP_id
  have htr : ∀ s : SingleQubitStabilizer,
      (ρ * SingleQubitStabilizer.prodDensity (fun _ : Fin 1 ↦ s)).trace =
        (SingleQubitStabilizer.ket0.density * s.density).trace := fun s ↦ by
    dsimp only [ρ]
    rw [SingleQubitStabilizer.prodDensity_def, SingleQubitStabilizer.prodDensity_def,
      Matrix.piKronecker_mul, Matrix.trace_piKronecker]
    simp [φ0]
  have h0 : stateShadowProb ρ φ0 = 1 / 3 := by
    rw [stateShadowProb_def, htr .ket0]
    simp [Matrix.trace, Matrix.mul_apply]
  have h1 : stateShadowProb ρ φ1 = 0 := by
    rw [stateShadowProb_def, htr .ket1]
    simp [Matrix.trace, Matrix.mul_apply]
  have hp : stateShadowProb ρ φp = 1 / 6 := by
    rw [stateShadowProb_def, htr .ketPlus]
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]
      norm_num
    simp [Matrix.trace, Matrix.mul_apply, hsq]
    norm_num
  have hch : channelShadowProb Φ (φ0, φ0) = 1 / 18 := by
    rw [channelShadowProb_def]
    change ((6 : ℝ) ^ Fintype.card (Fin 1))⁻¹ * stateShadowProb ρ φ0 = 1 / 18
    rw [h0]
    norm_num
  refine ⟨ρ, hρ, Φ, hΦ, h0, h1, hp, hch, ?_, ?_⟩
  · rw [stateShadowDatasetPMF_apply_toReal]
    change (∏ _ : Fin 2, stateShadowProb ρ φ0) = 1 / 9
    rw [h0]
    norm_num
  · rw [channelShadowDatasetPMF_apply_toReal]
    change (∏ _ : Fin 2, channelShadowProb Φ (φ0, φ0)) = 1 / 324
    rw [hch]
    norm_num

end Datasets

end PaperLib.QuantumInformation
