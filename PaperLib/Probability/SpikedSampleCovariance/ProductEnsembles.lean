module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.SpikedSampleCovariance.SilversteinEdge

import PaperLib.Probability.SpikedSampleCovariance.SilversteinResolventProof
import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SpikedOutlier
import Mathlib.Probability.Independence.InfinitePi

/-!
# Independent Random PSD Product Sample Covariance Ensembles and Spectral Phase Transitions

This module formalizes empirical spectral distribution convergence and outlier-versus-bulk sample
eigenvalue phase transitions for symmetrized independent random positive-semidefinite product
sample covariance matrices
`B_k^{sym}(ω) = Matrix.anisotropicSampleCovariance (T k ω) (Z k ω) = T_k(ω)^{1/2} (n_k⁻¹ Z_k(ω)
Z_k(ω)ᵀ) T_k(ω)^{1/2}`, where `T_k(ω)` is a random positive-semidefinite matrix sequence
independent of the standardized fourth-moment array `Z_k(ω)` (Pan, 2010; Nadakuditi–Silverstein,
2010; Yao–Zheng–Bai, 2015, Chapter 11; Hung–Huang, 2024, Lemma A.1).

## Main declarations

- `ProbabilityTheory.IsIndependentPSDProduct`, `ProbabilityTheory.IsSpikedIndependentPSDProduct`:
  proved under standard Lean axioms, predicates characterizing independent random PSD product
  ensembles and their rank-`r`
  spiked specializations, with `_iff` equivalences, projections, and positive/negative witnesses on
  `ProbabilityTheory.RademacherArraySpace`.
- `ProbabilityTheory.independentPSDProduct_hasLimitingSpectralDistributionInProb`: canonical
  missing-pillar `megatheorem` (Pan, 2010; Nadakuditi–Silverstein, 2010; Hung–Huang, 2024) for
  in-probability convergence of the empirical spectral distribution of `B_k^{sym}` to
  `generalizedMarchenkoPasturMeasure c H`.
- `ProbabilityTheory.spiked_independentPSDProduct_phaseTransition_inProb`: canonical missing-pillar
  `megatheorem` (Pan, 2010; Nadakuditi–Silverstein, 2010; Yao–Zheng–Bai, 2015; Hung–Huang, 2024)
  for the rank-`r` spiked outlier-versus-bulk eigenvalue phase transition in probability.
- Standard `@[megatheorem_corollary]` consequences:
  `ProbabilityTheory.spiked_independentPSDProduct_hasLimitingSpectralDistributionInProb`,
  `ProbabilityTheory.spiked_independentPSDProduct_tendstoInMeasure_supercritical`,
  `ProbabilityTheory.spiked_independentPSDProduct_tendstoInMeasure_supercritical_le`,
  `ProbabilityTheory.spiked_independentPSDProduct_tendstoInMeasure_subcritical`,
  `ProbabilityTheory.spiked_independentPSDProduct_tendstoInMeasure_bulk`, and the square-root
  (singular-value) transfers
  `ProbabilityTheory.spiked_independentPSDProduct_tendstoInMeasure_sqrt_supercritical`,
  `ProbabilityTheory.spiked_independentPSDProduct_tendstoInMeasure_sqrt_subcritical`,
  `ProbabilityTheory.spiked_independentPSDProduct_tendstoInMeasure_sqrt_bulk`.
- Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples
  (unmarked, zero megatheorem
  dependencies):
  - Zero-factor base case (`T_k = 0`, `H = δ₀`, `r = 0`):
    `ProbabilityTheory.isSpikedIndependentPSDProduct_zero_dirac_zero`,
    `ProbabilityTheory.independentPSDProduct_zero_lsd_baseCase`,
    `ProbabilityTheory.spiked_independentPSDProduct_zero_phaseTransition_baseCase`.
  - Genuinely random rank-one PSD base case (`T_k` independent of `Z_k`, `H = δ₀`, `r = 1`):
    `ProbabilityTheory.isSpikedIndependentPSDProduct_randomRankOne`,
    `ProbabilityTheory.independentPSDProduct_randomRankOne_lsd_baseCase`,
    `ProbabilityTheory.spiked_independentPSDProduct_randomRankOne_phaseTransition_baseCase`.
  - Hypothesis-sharpness counterexamples dropping entry independence
    (`ProbabilityTheory.independentPSDProduct_sharpness_drop_entryIndep`), dropping `IndepFun T Z`
    (`ProbabilityTheory.spiked_independentPSDProduct_sharpness_drop_indepFun`), and dropping the
    upper bulk tail bound
    (`ProbabilityTheory.spiked_independentPSDProduct_sharpness_drop_bulkTailBound`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix MatrixOrder ENNReal

namespace ProbabilityTheory

/-! ### Independent random PSD product ensemble predicates -/

section ProductPredicates

/-- Predicate asserting that `(T, Z)` on `(Ω, P)` is an independent random positive-semidefinite
product sample covariance ensemble in the Marchenko–Pastur regime `(p, n, c)` with limiting bulk
spectral law `H` and uniform fourth-moment bound `M₄`. -/
def IsIndependentPSDProduct {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    (T : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ)
    (c : ℝ) (H : Measure ℝ) (M₄ : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ IsMarchenkoPasturSchedule p n c ∧ IsCompactNonnegProbMeasure H ∧
    0 < M₄ ∧ (∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) ∧
    (∀ k, AEMeasurable (T k) P) ∧ (∀ k, IndepFun (T k) (Z k) P) ∧
    ∃ hT : ∀ k ω, (T k ω).PosSemidef,
      HasLimitingSpectralDistributionInProb P (fun k ω ↦ (hT k ω).isHermitian) H

/-- Unfolding characterization of `IsIndependentPSDProduct`. -/
@[simp, grind =]
theorem isIndependentPSDProduct_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    (T : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ)
    (c : ℝ) (H : Measure ℝ) (M₄ : ℝ) :
    IsIndependentPSDProduct P T Z c H M₄ ↔
      IsProbabilityMeasure P ∧ IsMarchenkoPasturSchedule p n c ∧ IsCompactNonnegProbMeasure H ∧
        0 < M₄ ∧ (∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) ∧
        (∀ k, AEMeasurable (T k) P) ∧ (∀ k, IndepFun (T k) (Z k) P) ∧
        ∃ hT : ∀ k ω, (T k ω).PosSemidef,
          HasLimitingSpectralDistributionInProb P (fun k ω ↦ (hT k ω).isHermitian) H := Iff.rfl

section IndependentProjections

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
  {T : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
  {c : ℝ} {H : Measure ℝ} {M₄ : ℝ}

/-- The ambient measure `P` of an independent PSD product ensemble is a probability measure. -/
theorem IsIndependentPSDProduct.isProbabilityMeasure
    (hM : IsIndependentPSDProduct P T Z c H M₄) : IsProbabilityMeasure P := hM.1

/-- The dimension schedule `(p, n, c)` satisfies `IsMarchenkoPasturSchedule`. -/
theorem IsIndependentPSDProduct.isMarchenkoPasturSchedule
    (hM : IsIndependentPSDProduct P T Z c H M₄) : IsMarchenkoPasturSchedule p n c := hM.2.1

/-- The limiting spectral law `H` of the PSD factor is compactly supported on `[0, ∞)`. -/
theorem IsIndependentPSDProduct.isCompactNonnegProbMeasure
    (hM : IsIndependentPSDProduct P T Z c H M₄) : IsCompactNonnegProbMeasure H := hM.2.2.1

/-- The uniform fourth-moment bound `M₄` is strictly positive. -/
theorem IsIndependentPSDProduct.fourthMomentBound_pos
    (hM : IsIndependentPSDProduct P T Z c H M₄) : 0 < M₄ := hM.2.2.2.1

/-- Each data matrix `Z k` is a standardized fourth-moment array with bound `M₄`. -/
theorem IsIndependentPSDProduct.isStandardizedFourthMomentMatrix
    (hM : IsIndependentPSDProduct P T Z c H M₄) (k : ℕ) :
    IsStandardizedFourthMomentMatrix (Z k) P M₄ := hM.2.2.2.2.1 k

/-- Each random PSD factor `T k` is a.e.-measurable under `P`. -/
theorem IsIndependentPSDProduct.aemeasurable_psdFactor
    (hM : IsIndependentPSDProduct P T Z c H M₄) (k : ℕ) :
    AEMeasurable (T k) P := hM.2.2.2.2.2.1 k

/-- Each random PSD factor `T k` is independent of the standardized data matrix `Z k`. -/
theorem IsIndependentPSDProduct.indepFun_psdFactor_stdData
    (hM : IsIndependentPSDProduct P T Z c H M₄) (k : ℕ) :
    IndepFun (T k) (Z k) P := hM.2.2.2.2.2.2.1 k

/-- Unpacks positive-semidefiniteness and in-probability ESD convergence of `T k` to `H`. -/
theorem IsIndependentPSDProduct.exists_posSemidef_lsd
    (hM : IsIndependentPSDProduct P T Z c H M₄) :
    ∃ hT : ∀ k ω, (T k ω).PosSemidef,
      HasLimitingSpectralDistributionInProb P (fun k ω ↦ (hT k ω).isHermitian) H :=
  hM.2.2.2.2.2.2.2

end IndependentProjections

/-- Rank-`r` spiked specialization of `IsIndependentPSDProduct` with uniform fourth-moment
integrability (Lindeberg-4 condition precluding heavy-tail `O(√n_k)` entry spikes), antitone spikes
`α₀ ≥ … ≥ α_{r-1} > bMax ≥ upperSupportEdge H`, top-`r` eigenvalue convergence in probability
`λᵢ(T_k) → αᵢ`, and asymptotic upper bulk tail bound `P {bMax + ε < λ_r(T_k)} → 0`. -/
def IsSpikedIndependentPSDProduct {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    (T : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ)
    (c : ℝ) (H : Measure ℝ) (M₄ : ℝ) {r : ℕ} (α : Fin r → ℝ) (bMax : ℝ) : Prop :=
  IsIndependentPSDProduct P T Z c H M₄ ∧ HasUniformFourthMomentIntegrability Z P ∧
    upperSupportEdge H ≤ bMax ∧ Antitone α ∧ (∀ i : Fin r, bMax < α i) ∧
    ∃ hT : ∀ k ω, (T k ω).PosSemidef,
      HasLimitingSpectralDistributionInProb P (fun k ω ↦ (hT k ω).isHermitian) H ∧
      (∀ i : Fin r, TendstoInMeasure P
        (fun k ω ↦ (hT k ω).isHermitian.nthEigenvalue i.val) atTop (fun _ ↦ α i)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto
        (fun k : ℕ ↦ P {ω : Ω | bMax + ε < (hT k ω).isHermitian.nthEigenvalue r}) atTop (𝓝 0))

/-- Unfolding characterization of `IsSpikedIndependentPSDProduct`. -/
@[simp, grind =]
theorem isSpikedIndependentPSDProduct_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    (T : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ)
    (c : ℝ) (H : Measure ℝ) (M₄ : ℝ) {r : ℕ} (α : Fin r → ℝ) (bMax : ℝ) :
    IsSpikedIndependentPSDProduct P T Z c H M₄ α bMax ↔
      IsIndependentPSDProduct P T Z c H M₄ ∧ HasUniformFourthMomentIntegrability Z P ∧
        upperSupportEdge H ≤ bMax ∧ Antitone α ∧ (∀ i : Fin r, bMax < α i) ∧
        ∃ hT : ∀ k ω, (T k ω).PosSemidef,
          HasLimitingSpectralDistributionInProb P (fun k ω ↦ (hT k ω).isHermitian) H ∧
          (∀ i : Fin r, TendstoInMeasure P
            (fun k ω ↦ (hT k ω).isHermitian.nthEigenvalue i.val) atTop (fun _ ↦ α i)) ∧
          (∀ ε : ℝ, 0 < ε → Tendsto
            (fun k : ℕ ↦ P {ω : Ω | bMax + ε < (hT k ω).isHermitian.nthEigenvalue r})
            atTop (𝓝 0)) := Iff.rfl

section SpikedProjections

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
  {T : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
  {c : ℝ} {H : Measure ℝ} {M₄ : ℝ} {r : ℕ} {α : Fin r → ℝ} {bMax : ℝ}

/-- Every spiked independent PSD product ensemble satisfies `IsIndependentPSDProduct`. -/
theorem IsSpikedIndependentPSDProduct.isIndependentPSDProduct
    (hM : IsSpikedIndependentPSDProduct P T Z c H M₄ α bMax) :
    IsIndependentPSDProduct P T Z c H M₄ := hM.1

/-- The standardized data matrices `Z` satisfy `HasUniformFourthMomentIntegrability`. -/
theorem IsSpikedIndependentPSDProduct.hasUniformFourthMomentIntegrability
    (hM : IsSpikedIndependentPSDProduct P T Z c H M₄ α bMax) :
    HasUniformFourthMomentIntegrability Z P := hM.2.1

/-- The bulk upper bound `bMax` dominates `upperSupportEdge H`. -/
theorem IsSpikedIndependentPSDProduct.upperSupportEdge_le_bMax
    (hM : IsSpikedIndependentPSDProduct P T Z c H M₄ α bMax) :
    upperSupportEdge H ≤ bMax := hM.2.2.1

/-- The limiting spike eigenvalues `α` are nonincreasing. -/
theorem IsSpikedIndependentPSDProduct.antitone_spike
    (hM : IsSpikedIndependentPSDProduct P T Z c H M₄ α bMax) : Antitone α := hM.2.2.2.1

/-- Every limiting spike eigenvalue `α i` lies strictly above `bMax`. -/
theorem IsSpikedIndependentPSDProduct.bMax_lt_spike
    (hM : IsSpikedIndependentPSDProduct P T Z c H M₄ α bMax) (i : Fin r) :
    bMax < α i := hM.2.2.2.2.1 i

/-- Unpacks positive-semidefiniteness, in-probability ESD convergence, top-`r` spike convergence,
and the upper bulk tail bound for `T k`. -/
theorem IsSpikedIndependentPSDProduct.exists_posSemidef_spiked
    (hM : IsSpikedIndependentPSDProduct P T Z c H M₄ α bMax) :
    ∃ hT : ∀ k ω, (T k ω).PosSemidef,
      HasLimitingSpectralDistributionInProb P (fun k ω ↦ (hT k ω).isHermitian) H ∧
      (∀ i : Fin r, TendstoInMeasure P
        (fun k ω ↦ (hT k ω).isHermitian.nthEigenvalue i.val) atTop (fun _ ↦ α i)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto
        (fun k : ℕ ↦ P {ω : Ω | bMax + ε < (hT k ω).isHermitian.nthEigenvalue r})
        atTop (𝓝 0)) := hM.2.2.2.2.2

end SpikedProjections

end ProductPredicates

/-! ### Canonical missing-pillar megatheorems -/

section Megatheorems

/-- **Independent Random PSD Product Bulk Spectral Convergence** (Pan, 2010;
Nadakuditi–Silverstein, 2010; Hung–Huang, 2024): for any independent random PSD product ensemble
`IsIndependentPSDProduct P T Z c H M₄`, the empirical spectral distribution of
`Matrix.anisotropicSampleCovariance (T k ω) (Z k ω)` converges weakly in probability to
`generalizedMarchenkoPasturMeasure c H`. -/
theorem independentPSDProduct_hasLimitingSpectralDistributionInProb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    {T : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    {c M₄ : ℝ} {H : Measure ℝ}
    (hM : IsIndependentPSDProduct P T Z c H M₄) :
    HasLimitingSpectralDistributionInProb P
      (fun k ω ↦ Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω))
      (generalizedMarchenkoPasturMeasure c H) := by
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  obtain ⟨hT_psd, hT_lsd⟩ := hM.exists_posSemidef_lsd
  exact independentPSDProduct_hasLimitingSpectralDistributionInProb_proof
    hM.isMarchenkoPasturSchedule hM.isCompactNonnegProbMeasure hM.fourthMomentBound_pos
    hM.isStandardizedFourthMomentMatrix hM.aemeasurable_psdFactor
    hM.indepFun_psdFactor_stdData hT_psd hT_lsd

/-- **Rank-`r` Spiked Independent PSD Product Eigenvalue Phase Transition** (Pan, 2010;
Nadakuditi–Silverstein, 2010; Yao–Zheng–Bai, 2015, Chapter 11; Hung–Huang, 2024): for any spiked
independent random PSD product ensemble `IsSpikedIndependentPSDProduct P T Z c H M₄ α bMax`
(which includes uniform fourth-moment integrability / Lindeberg-4 on `Z`, precluding heavy-tail
`O(√n_k)` entry spikes), supercritical spikes `α i > max bMax (silversteinSpikeThreshold c H)`
separate in probability to `silversteinPsi c H (α i)`, while whenever
`bMax ≤ silversteinSpikeThreshold c H`, subcritical and critical spikes
`α i ≤ silversteinSpikeThreshold c H` as well as the top non-spiked eigenvalue `λ_r` converge in
probability to `generalizedMPBulkEdge c H`. -/
theorem spiked_independentPSDProduct_phaseTransition_inProb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    {T : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    {c M₄ : ℝ} {H : Measure ℝ} {r : ℕ} {α : Fin r → ℝ} {bMax : ℝ}
    (hM : IsSpikedIndependentPSDProduct P T Z c H M₄ α bMax) :
    (∀ i : Fin r, max bMax (silversteinSpikeThreshold c H) < α i →
      TendstoInMeasure P
        (fun k ω ↦
          (Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω)).nthEigenvalue i.val)
        atTop (fun _ ↦ silversteinPsi c H (α i))) ∧
    (bMax ≤ silversteinSpikeThreshold c H →
      (∀ i : Fin r, α i ≤ silversteinSpikeThreshold c H →
        TendstoInMeasure P
          (fun k ω ↦
            (Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω)).nthEigenvalue i.val)
          atTop (fun _ ↦ generalizedMPBulkEdge c H)) ∧
      TendstoInMeasure P
        (fun k ω ↦ (Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω)).nthEigenvalue r)
        atTop (fun _ ↦ generalizedMPBulkEdge c H)) := by
  have _ : IsProbabilityMeasure P := hM.isIndependentPSDProduct.isProbabilityMeasure
  obtain ⟨hT_psd, hT_lsd, hT_spikes, hT_bulk⟩ := hM.exists_posSemidef_spiked
  exact spiked_independentPSDProduct_phaseTransition_inProb_proof
    hM.isIndependentPSDProduct.isMarchenkoPasturSchedule
    hM.isIndependentPSDProduct.isCompactNonnegProbMeasure
    hM.isIndependentPSDProduct.isStandardizedFourthMomentMatrix
    hM.hasUniformFourthMomentIntegrability
    hT_psd
    hM.isIndependentPSDProduct.aemeasurable_psdFactor
    hM.isIndependentPSDProduct.indepFun_psdFactor_stdData
    hT_lsd
    hM.upperSupportEdge_le_bMax
    hM.antitone_spike
    hM.bMax_lt_spike
    hT_spikes
    hT_bulk

end Megatheorems

/-! ### Standard megatheorem corollaries -/

section Corollaries

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
  {T : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
  {c M₄ : ℝ} {H : Measure ℝ} {r : ℕ} {α : Fin r → ℝ} {bMax : ℝ}

/-- Bulk empirical spectral distribution convergence for a spiked independent PSD product. -/
theorem spiked_independentPSDProduct_hasLimitingSpectralDistributionInProb
    (hM : IsSpikedIndependentPSDProduct P T Z c H M₄ α bMax) :
    HasLimitingSpectralDistributionInProb P
      (fun k ω ↦ Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω))
      (generalizedMarchenkoPasturMeasure c H) :=
  independentPSDProduct_hasLimitingSpectralDistributionInProb hM.isIndependentPSDProduct

/-- Supercritical outlier convergence `λᵢ(B_k^{sym}) → ψ_{c, H}(αᵢ)` in probability when
`max bMax (silversteinSpikeThreshold c H) < α i`. -/
theorem spiked_independentPSDProduct_tendstoInMeasure_supercritical
    (hM : IsSpikedIndependentPSDProduct P T Z c H M₄ α bMax) (i : Fin r)
    (hi : max bMax (silversteinSpikeThreshold c H) < α i) :
    TendstoInMeasure P
      (fun k ω ↦
        (Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω)).nthEigenvalue i.val)
      atTop (fun _ ↦ silversteinPsi c H (α i)) :=
  (spiked_independentPSDProduct_phaseTransition_inProb hM).1 i hi

/-- Supercritical outlier convergence `λᵢ(B_k^{sym}) → ψ_{c, H}(αᵢ)` in probability when
`bMax ≤ silversteinSpikeThreshold c H` and `silversteinSpikeThreshold c H < α i`. -/
theorem spiked_independentPSDProduct_tendstoInMeasure_supercritical_le
    (hM : IsSpikedIndependentPSDProduct P T Z c H M₄ α bMax)
    (hb : bMax ≤ silversteinSpikeThreshold c H) (i : Fin r)
    (hi : silversteinSpikeThreshold c H < α i) :
    TendstoInMeasure P
      (fun k ω ↦
        (Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω)).nthEigenvalue i.val)
      atTop (fun _ ↦ silversteinPsi c H (α i)) :=
  spiked_independentPSDProduct_tendstoInMeasure_supercritical hM i
    (max_lt (lt_of_le_of_lt hb hi) hi)

/-- Subcritical/critical eigenvalue sticking `λᵢ(B_k^{sym}) → b_{c, H}` in probability when
`bMax ≤ silversteinSpikeThreshold c H` and `α i ≤ silversteinSpikeThreshold c H`. -/
theorem spiked_independentPSDProduct_tendstoInMeasure_subcritical
    (hM : IsSpikedIndependentPSDProduct P T Z c H M₄ α bMax)
    (hb : bMax ≤ silversteinSpikeThreshold c H) (i : Fin r)
    (hi : α i ≤ silversteinSpikeThreshold c H) :
    TendstoInMeasure P
      (fun k ω ↦
        (Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω)).nthEigenvalue i.val)
      atTop (fun _ ↦ generalizedMPBulkEdge c H) :=
  ((spiked_independentPSDProduct_phaseTransition_inProb hM).2 hb).1 i hi

/-- Top non-spiked bulk eigenvalue convergence `λ_r(B_k^{sym}) → b_{c, H}` in probability when
`bMax ≤ silversteinSpikeThreshold c H`. -/
theorem spiked_independentPSDProduct_tendstoInMeasure_bulk
    (hM : IsSpikedIndependentPSDProduct P T Z c H M₄ α bMax)
    (hb : bMax ≤ silversteinSpikeThreshold c H) :
    TendstoInMeasure P
      (fun k ω ↦ (Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω)).nthEigenvalue r)
      atTop (fun _ ↦ generalizedMPBulkEdge c H) :=
  ((spiked_independentPSDProduct_phaseTransition_inProb hM).2 hb).2

/-- Square-root (singular-value) supercritical outlier convergence in probability. -/
theorem spiked_independentPSDProduct_tendstoInMeasure_sqrt_supercritical
    (hM : IsSpikedIndependentPSDProduct P T Z c H M₄ α bMax) (i : Fin r)
    (hi : max bMax (silversteinSpikeThreshold c H) < α i) :
    TendstoInMeasure P
      (fun k ω ↦ Real.sqrt
        ((Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω)).nthEigenvalue i.val))
      atTop (fun _ ↦ Real.sqrt (silversteinPsi c H (α i))) :=
  tendstoInMeasure_sqrt_of_nonneg
    (fun k ↦ ae_of_all _ fun ω ↦
      (Matrix.posSemidef_anisotropicSampleCovariance (T k ω) (Z k ω)).nthEigenvalue_nonneg i.val)
    (ae_of_all _ fun _ ↦
      (silversteinPsi_pos_of_gt_spikeThreshold
        hM.isIndependentPSDProduct.isCompactNonnegProbMeasure
        hM.isIndependentPSDProduct.isMarchenkoPasturSchedule.aspectRatio_pos.le
        (lt_of_le_of_lt (le_max_right _ _) hi)).le)
    (spiked_independentPSDProduct_tendstoInMeasure_supercritical hM i hi)

/-- Square-root (singular-value) subcritical/critical sticking in probability. -/
theorem spiked_independentPSDProduct_tendstoInMeasure_sqrt_subcritical
    (hM : IsSpikedIndependentPSDProduct P T Z c H M₄ α bMax)
    (hb : bMax ≤ silversteinSpikeThreshold c H) (i : Fin r)
    (hi : α i ≤ silversteinSpikeThreshold c H) :
    TendstoInMeasure P
      (fun k ω ↦ Real.sqrt
        ((Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω)).nthEigenvalue i.val))
      atTop (fun _ ↦ Real.sqrt (generalizedMPBulkEdge c H)) :=
  tendstoInMeasure_sqrt_of_nonneg
    (fun k ↦ ae_of_all _ fun ω ↦
      (Matrix.posSemidef_anisotropicSampleCovariance (T k ω) (Z k ω)).nthEigenvalue_nonneg i.val)
    (ae_of_all _ fun _ ↦
      generalizedMPBulkEdge_nonneg hM.isIndependentPSDProduct.isCompactNonnegProbMeasure
        hM.isIndependentPSDProduct.isMarchenkoPasturSchedule.aspectRatio_pos.le)
    (spiked_independentPSDProduct_tendstoInMeasure_subcritical hM hb i hi)

/-- Square-root (singular-value) top bulk convergence in probability. -/
theorem spiked_independentPSDProduct_tendstoInMeasure_sqrt_bulk
    (hM : IsSpikedIndependentPSDProduct P T Z c H M₄ α bMax)
    (hb : bMax ≤ silversteinSpikeThreshold c H) :
    TendstoInMeasure P
      (fun k ω ↦ Real.sqrt
        ((Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω)).nthEigenvalue r))
      atTop (fun _ ↦ Real.sqrt (generalizedMPBulkEdge c H)) :=
  tendstoInMeasure_sqrt_of_nonneg
    (fun k ↦ ae_of_all _ fun ω ↦
      (Matrix.posSemidef_anisotropicSampleCovariance (T k ω) (Z k ω)).nthEigenvalue_nonneg r)
    (ae_of_all _ fun _ ↦
      generalizedMPBulkEdge_nonneg hM.isIndependentPSDProduct.isCompactNonnegProbMeasure
        hM.isIndependentPSDProduct.isMarchenkoPasturSchedule.aspectRatio_pos.le)
    (spiked_independentPSDProduct_tendstoInMeasure_bulk hM hb)

end Corollaries

/-! ### Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples -/

section StandardAxiomsWitnesses

private abbrev rankOneDiag (m : ℕ) (a : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i ↦ if i.val = 0 then a else 0

private lemma rankOneDiag_zero (m : ℕ) :
    rankOneDiag m 0 = (0 : Matrix (Fin m) (Fin m) ℝ) := by
  ext i j; simp [rankOneDiag]

private lemma posSemidef_rankOneDiag {m : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    (rankOneDiag m a).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by by_cases hi : i.val = 0 <;> simp [hi, ha]

private lemma charpoly_rankOneDiag {m : ℕ} (hm : 0 < m) (a : ℝ) :
    (rankOneDiag m a).charpoly = (Polynomial.X - Polynomial.C a) * Polynomial.X ^ (m - 1) := by
  rw [rankOneDiag, Matrix.charpoly_diagonal,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hm⟩ : Fin m))]
  simp only [↓reduceIte]
  have hprod : ∏ x ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
      (Polynomial.X - Polynomial.C (if x.val = 0 then a else 0)) =
      ∏ _x ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), (Polynomial.X : Polynomial ℝ) :=
    Finset.prod_congr rfl fun i hi ↦ by
      simp [show i.val ≠ 0 from fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)]
  rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

private lemma charpoly_smul_vecMulVec {m : ℕ} (hm : 0 < m) (s : ℝ) (v : Fin m → ℝ) :
    (s • Matrix.vecMulVec v v).charpoly =
      (Polynomial.X - Polynomial.C (s * (v ⬝ᵥ v))) * Polynomial.X ^ (m - 1) := by
  let C : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun i _ ↦ s * v i
  let R : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ j ↦ v j
  have hfac : s • Matrix.vecMulVec v v = C * R := by
    ext i j; simp [C, R, Matrix.vecMulVec_apply, Matrix.mul_apply, mul_assoc]
  rw [hfac, Matrix.charpoly_mul_comm_of_le C R (by simpa using Nat.succ_le_of_lt hm),
    Fintype.card_fin, Fintype.card_fin, mul_comm]
  congr 1
  have h1 : R * C = Matrix.diagonal (fun _ : Fin 1 ↦ s * (v ⬝ᵥ v)) := by
    ext i j; fin_cases i; fin_cases j
    simp only [R, C, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply_eq, dotProduct,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, Matrix.charpoly_diagonal, Fin.prod_univ_one]

private lemma eigenvalues₀_of_charpoly_rankOne {m : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) {a : ℝ} (ha : 0 ≤ a)
    (hchar : A.charpoly = (Polynomial.X - Polynomial.C a) * Polynomial.X ^ (m - 1)) :
    hA.eigenvalues₀ = fun i : Fin (Fintype.card (Fin m)) ↦ if i.val = 0 then a else 0 := by
  have hroots : A.charpoly.roots = a ::ₘ Multiset.replicate (m - 1) (0 : ℝ) := by
    rw [hchar, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (pow_ne_zero _ Polynomial.X_ne_zero)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_pow, Multiset.nsmul_singleton,
      Multiset.singleton_add]
  have hfn : List.ofFn (fun i : Fin (Fintype.card (Fin m)) ↦ if i.val = 0 then a else 0) =
      a :: List.replicate (m - 1) (0 : ℝ) := by
    cases m with
    | zero => exact absurd hm (lt_irrefl 0)
    | succ m' =>
      have h1 : ∀ (k : ℕ), k = m' + 1 →
          List.ofFn (fun i : Fin k ↦ if i.val = 0 then a else 0) =
            a :: List.replicate m' (0 : ℝ) := by
        rintro _ rfl; simp [List.ofFn_succ, List.ofFn_const]
      rw [Nat.add_sub_cancel]
      exact h1 (Fintype.card (Fin (m' + 1))) (Fintype.card_fin _)
  have hanti : Antitone (fun i : Fin (Fintype.card (Fin m)) ↦ if i.val = 0 then a else 0) := by
    intro i j hij
    by_cases hj : j.val = 0
    · have hi : i.val = 0 := Nat.eq_zero_of_le_zero (hj ▸ Fin.le_iff_val_le_val.mp hij)
      simp [hi, hj]
    · by_cases hi : i.val = 0 <;> simp [hi, hj, ha]
  have hsort : List.ofFn hA.eigenvalues₀ =
      List.ofFn (fun i : Fin (Fintype.card (Fin m)) ↦ if i.val = 0 then a else 0) := by
    rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, hroots]
    have hcoe : (a ::ₘ Multiset.replicate (m - 1) (0 : ℝ)).map RCLike.re =
        ↑(List.ofFn (fun i : Fin (Fintype.card (Fin m)) ↦ if i.val = 0 then a else 0)) := by
      rw [hfn, ← Multiset.coe_replicate]; simp
    rw [hcoe, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hanti.sortedGE_ofFn
  exact List.ofFn_inj.mp hsort

private lemma nthEigenvalue_zero_of_charpoly_rankOne {m : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) {a : ℝ} (ha : 0 ≤ a)
    (hchar : A.charpoly = (Polynomial.X - Polynomial.C a) * Polynomial.X ^ (m - 1)) :
    hA.nthEigenvalue 0 = a := by
  rw [hA.nthEigenvalue_of_lt (by simpa using hm), eigenvalues₀_of_charpoly_rankOne hm hA ha hchar]
  simp

private lemma nthEigenvalue_pos_of_charpoly_rankOne {m : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) {a : ℝ} (ha : 0 ≤ a)
    (hchar : A.charpoly = (Polynomial.X - Polynomial.C a) * Polynomial.X ^ (m - 1))
    {j : ℕ} (hj : 0 < j) : hA.nthEigenvalue j = 0 := by
  by_cases hlt : j < Fintype.card (Fin m)
  · rw [hA.nthEigenvalue_of_lt hlt, eigenvalues₀_of_charpoly_rankOne hm hA ha hchar]
    simp [hj.ne']
  · exact hA.nthEigenvalue_of_le (not_lt.mp hlt)

private lemma one_sub_inv_le_cdf_of_charpoly_rankOne {m : ℕ} [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) {a : ℝ} (ha : 0 ≤ a)
    (hchar : A.charpoly = (Polynomial.X - Polynomial.C a) * Polynomial.X ^ (m - 1))
    {x : ℝ} (hx : 0 ≤ x) :
    1 - (m : ℝ)⁻¹ ≤ cdf (A.spectralMeasure hA : Measure ℝ) x := by
  classical
  have hm : 0 < m := Fintype.card_fin m ▸ Fintype.card_pos (α := Fin m)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden : (Fintype.card (Fin m) : ℝ) = (m : ℝ) := by simp
  rw [cdf_eq_real, hA.spectralMeasure_real_Iic x, eigenvalues₀_of_charpoly_rankOne hm hA ha hchar,
    hden]
  let i₀ : Fin (Fintype.card (Fin m)) := ⟨0, by simpa using hm⟩
  have hsub : Finset.univ.erase i₀ ⊆
      Finset.univ.filter fun i : Fin (Fintype.card (Fin m)) ↦
        (if i.val = 0 then a else 0) ≤ x := fun i hi ↦ by
    have hne : i.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [hne, ↓reduceIte]; exact hx⟩
  have hcard : m - 1 ≤
      (Finset.univ.filter fun i : Fin (Fintype.card (Fin m)) ↦
        (if i.val = 0 then a else 0) ≤ x).card :=
    calc m - 1 = (Finset.univ.erase i₀).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
            Fintype.card_fin]
      _ ≤ _ := Finset.card_le_card hsub
  calc 1 - (m : ℝ)⁻¹ = ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one]; field_simp [hm_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) hm_pos.le

private lemma dist_cdf_dirac_zero_le_of_charpoly_rankOne {m : ℕ} [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) {a : ℝ} (ha : 0 ≤ a)
    (hchar : A.charpoly = (Polynomial.X - Polynomial.C a) * Polynomial.X ^ (m - 1))
    {x : ℝ} (hx : x ≠ 0) :
    dist (cdf (A.spectralMeasure hA : Measure ℝ) x) (cdf (Measure.dirac (0 : ℝ)) x) ≤
      (m : ℝ)⁻¹ := by
  classical
  have hm : 0 < m := Fintype.card_fin m ▸ Fintype.card_pos (α := Fin m)
  have hcdf0 : cdf (Measure.dirac (0 : ℝ)) x = if (0 : ℝ) ≤ x then 1 else 0 := by
    rw [cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
    by_cases h0 : (0 : ℝ) ≤ x <;> simp [h0]
  rw [Real.dist_eq, hcdf0]
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hzero : cdf (A.spectralMeasure hA : Measure ℝ) x = 0 := by
      rw [cdf_eq_real, hA.spectralMeasure_real_Iic x,
        eigenvalues₀_of_charpoly_rankOne hm hA ha hchar]
      have hemp : (Finset.univ.filter fun i : Fin (Fintype.card (Fin m)) ↦
          (if i.val = 0 then a else 0) ≤ x) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ ↦ not_le.mpr (by
          by_cases hi : i.val = 0 <;> simp only [hi, ↓reduceIte] <;> linarith)
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    simp only [not_le.mpr hneg, ↓reduceIte, hzero, sub_zero, abs_zero]
    positivity
  · simp only [hpos.le, ↓reduceIte]
    have hlb := one_sub_inv_le_cdf_of_charpoly_rankOne hA ha hchar hpos.le
    rw [abs_of_nonpos (sub_nonpos.mpr (cdf_le_one _ x))]
    linarith

private lemma hasLimitingSpectralDistributionInProb_dirac_zero_of_ae_charpoly_rankOne
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    [∀ k, Nonempty (Fin (p k))] {A : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ}
    (hA : ∀ k ω, (A k ω).IsHermitian)
    (hchar : ∀ k, ∀ᵐ ω ∂P, ∃ a ≥ 0,
      (A k ω).charpoly = (Polynomial.X - Polynomial.C a) * Polynomial.X ^ (p k - 1)) :
    HasLimitingSpectralDistributionInProb P hA (Measure.dirac 0) := by
  rw [hasLimitingSpectralDistributionInProb_iff]
  refine ⟨inferInstance, fun x hx ↦ tendstoInMeasure_iff_dist.mpr fun ε hε ↦ ?_⟩
  have hx0 : x ≠ 0 := fun h0 ↦ by
    subst h0
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0), Set.indicator_of_mem rfl] at hx
    exact one_ne_zero hx
  have hev : ∀ᶠ k in atTop, ((p k : ℝ))⁻¹ < ε :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hp)).eventually (gt_mem_nhds hε)
  refine tendsto_const_nhds.congr' (hev.mono fun k hk ↦ ?_)
  symm
  refine measure_mono_null
    (t := {ω : Ω | ¬ ∃ a ≥ 0,
      (A k ω).charpoly = (Polynomial.X - Polynomial.C a) * Polynomial.X ^ (p k - 1)})
    (fun ω hω ⟨a, ha, hch⟩ ↦ not_lt_of_ge hω
      ((dist_cdf_dirac_zero_le_of_charpoly_rankOne (hA k ω) ha hch hx0).trans_lt hk))
    (ae_iff.mp (hchar k))

private lemma anisotropicSampleCovariance_rankOneDiag {m n : ℕ} (hm : 0 < m)
    {a : ℝ} (ha : 0 ≤ a) (Z : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.anisotropicSampleCovariance (rankOneDiag m a) Z =
      rankOneDiag m (a * Matrix.sampleCovariance Z ⟨0, hm⟩ ⟨0, hm⟩) := by
  have hsqrt : CFC.sqrt (rankOneDiag m a) = rankOneDiag m (Real.sqrt a) := by
    rw [CFC.sqrt_eq_iff (rankOneDiag m a) (rankOneDiag m (Real.sqrt a))
      (posSemidef_rankOneDiag ha).nonneg (posSemidef_rankOneDiag (Real.sqrt_nonneg a)).nonneg,
      rankOneDiag, rankOneDiag, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; by_cases hi : i.val = 0 <;> simp [hi, Real.mul_self_sqrt ha]
  rw [Matrix.anisotropicSampleCovariance_def, hsqrt, rankOneDiag, rankOneDiag]
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply]
  by_cases hi : i.val = 0
  · by_cases hj : j.val = 0
    · have hi0 : i = ⟨0, hm⟩ := Fin.ext hi
      have hj0 : j = ⟨0, hm⟩ := Fin.ext hj
      subst hi0; subst hj0; simp only [↓reduceIte]
      calc Real.sqrt a * Matrix.sampleCovariance Z ⟨0, hm⟩ ⟨0, hm⟩ * Real.sqrt a
          = (Real.sqrt a * Real.sqrt a) * Matrix.sampleCovariance Z ⟨0, hm⟩ ⟨0, hm⟩ := by ring
        _ = a * Matrix.sampleCovariance Z ⟨0, hm⟩ ⟨0, hm⟩ := by rw [Real.mul_self_sqrt ha]
    · simp [hi, hj, show i ≠ j from fun h ↦ hj (h ▸ hi)]
  · by_cases hij : i = j
    · subst hij; simp [hi]
    · simp [hi, hij]

private lemma ae_sampleCovariance_rademacherMatrixSlice_diag (s m n : ℕ) (hn : 0 < n) (i : Fin m) :
    ∀ᵐ ω ∂rademacherArrayMeasure,
      Matrix.sampleCovariance (rademacherMatrixSlice s m n ω) i i = 1 := by
  filter_upwards [ae_all_iff.mpr fun j : Fin n ↦ ae_sq_rademacherMatrixSlice_eq_one s m n i j]
    with ω hω
  rw [Matrix.sampleCovariance_apply, Fintype.card_fin, smul_eq_mul]
  have hterm : ∀ j : Fin n,
      rademacherMatrixSlice s m n ω i j * star (rademacherMatrixSlice s m n ω i j) = 1 :=
    fun j ↦ by rw [star_trivial, ← sq]; exact hω j
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]

private lemma tendstoInMeasure_const_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c : ℝ) : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) ↦ c) atTop (fun _ ↦ c) :=
  tendstoInMeasure_iff_dist.mpr fun _ hε ↦ by simp [not_le_of_gt hε]

private lemma not_tendstoInMeasure_of_ae_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hae : ∀ᶠ k in atTop, ∀ᵐ ω ∂P, ε ≤ dist (f k ω) (g ω)) :
    ¬ TendstoInMeasure P f atTop g := by
  intro ht
  have hlim := tendstoInMeasure_iff_dist.mp ht ε hε
  have h1 : ∀ᶠ k in atTop, P {ω : Ω | ε ≤ dist (f k ω) (g ω)} = 1 := by
    filter_upwards [hae] with k hk
    have hcompl : P {ω : Ω | ε ≤ dist (f k ω) (g ω)}ᶜ = 0 := by
      simpa only [Set.compl_ofPred] using ae_iff.mp hk
    have hge : (1 : ℝ≥0∞) ≤ P {ω : Ω | ε ≤ dist (f k ω) (g ω)} := by
      have hu := measure_union_le (μ := P) {ω : Ω | ε ≤ dist (f k ω) (g ω)}
        {ω : Ω | ε ≤ dist (f k ω) (g ω)}ᶜ
      rwa [Set.union_compl_self, measure_univ, hcompl, add_zero] at hu
    exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) hge
  exact one_ne_zero
    (tendsto_nhds_unique (tendsto_const_nhds.congr' (h1.mono fun _ h ↦ h.symm)) hlim)

/-! #### Predicate witnesses and zero-factor base case (Base Case 1) -/

/-- Positive witness for `IsSpikedIndependentPSDProduct` (and Base Case 1): zero PSD factor
`T_k = 0`, i.i.d. Rademacher `Z_k`, `H = Measure.dirac 0`, `r = 0`, `bMax = 0`, `c = 1`. -/
theorem isSpikedIndependentPSDProduct_zero_dirac_zero :
    IsSpikedIndependentPSDProduct rademacherArrayMeasure
      (p := fun k ↦ k + 2) (n := fun k ↦ k + 2)
      (fun k _ ↦ (0 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ))
      (fun k ↦ rademacherMatrixSlice k (k + 2) (k + 2))
      1 (Measure.dirac 0) 1 (Fin.elim0 : Fin 0 → ℝ) 0 := by
  have hlsd : HasLimitingSpectralDistributionInProb rademacherArrayMeasure
      (p := fun k ↦ k + 2)
      (A := fun k _ ↦ (0 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ))
      (fun k _ ↦ (Matrix.PosSemidef.zero (n := Fin (k + 2)) (R := ℝ)).isHermitian)
      (Measure.dirac 0) :=
    hasLimitingSpectralDistributionInProb_dirac_zero_of_ae_charpoly_rankOne
      (tendsto_add_atTop_nat 2) _ fun k ↦ ae_of_all _ fun _ ↦
        ⟨0, le_rfl, by rw [← rankOneDiag_zero, charpoly_rankOneDiag (Nat.succ_pos _)]⟩
  refine ⟨⟨inferInstance, isMarchenkoPasturSchedule_add_two,
      isCompactNonnegProbMeasure_dirac le_rfl, zero_lt_one,
      fun k ↦ isStandardizedFourthMomentMatrix_rademacherMatrixSlice k (k + 2) (k + 2),
      fun _ ↦ aemeasurable_const, fun k ↦ indepFun_const_left _ _,
      fun _ _ ↦ Matrix.PosSemidef.zero, hlsd⟩,
    hasUniformFourthMomentIntegrability_rademacherMatrixSlice id (fun k ↦ k + 2) (fun k ↦ k + 2),
    by rw [upperSupportEdge_dirac], fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    fun _ _ ↦ Matrix.PosSemidef.zero, hlsd, fun i ↦ Fin.elim0 i, fun ε hε ↦ ?_⟩
  have hzero : (fun k : ℕ ↦ rademacherArrayMeasure
      {ω : RademacherArraySpace | 0 + ε <
        (Matrix.PosSemidef.zero (n := Fin (k + 2)) (R := ℝ)).isHermitian.nthEigenvalue 0}) =
      fun _ ↦ 0 := funext fun k ↦ by
    have hev : (Matrix.PosSemidef.zero (n := Fin (k + 2)) (R := ℝ)).isHermitian.nthEigenvalue 0 =
        0 := nthEigenvalue_zero_of_charpoly_rankOne (Nat.succ_pos _) _ le_rfl
          (by rw [← rankOneDiag_zero, charpoly_rankOneDiag (Nat.succ_pos _)])
    rw [hev]; simp [not_lt_of_ge hε.le]
  rw [hzero]
  exact tendsto_const_nhds

/-- Positive witness for `IsIndependentPSDProduct` on `RademacherArraySpace`. -/
theorem isIndependentPSDProduct_zero_dirac_zero :
    IsIndependentPSDProduct rademacherArrayMeasure
      (p := fun k ↦ k + 2) (n := fun k ↦ k + 2)
      (fun k _ ↦ (0 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ))
      (fun k ↦ rademacherMatrixSlice k (k + 2) (k + 2))
      1 (Measure.dirac 0) 1 :=
  isSpikedIndependentPSDProduct_zero_dirac_zero.isIndependentPSDProduct

/-- Negative witness for `IsIndependentPSDProduct` on `RademacherArraySpace`: `M₄ = 0` fails
`0 < M₄`. -/
theorem not_isIndependentPSDProduct_zero_bound :
    ¬ IsIndependentPSDProduct rademacherArrayMeasure
      (p := fun k ↦ k + 2) (n := fun k ↦ k + 2)
      (fun k _ ↦ (0 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ))
      (fun k ↦ rademacherMatrixSlice k (k + 2) (k + 2))
      1 (Measure.dirac 0) 0 :=
  fun h ↦ lt_irrefl 0 h.fourthMomentBound_pos

/-- Negative witness for `IsSpikedIndependentPSDProduct` on `RademacherArraySpace`: `M₄ = 0` fails
`0 < M₄`. -/
theorem not_isSpikedIndependentPSDProduct_zero_bound :
    ¬ IsSpikedIndependentPSDProduct rademacherArrayMeasure
      (p := fun k ↦ k + 2) (n := fun k ↦ k + 2)
      (fun k _ ↦ (0 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ))
      (fun k ↦ rademacherMatrixSlice k (k + 2) (k + 2))
      1 (Measure.dirac 0) 0 (Fin.elim0 : Fin 0 → ℝ) 0 :=
  fun h ↦ not_isIndependentPSDProduct_zero_bound h.isIndependentPSDProduct

/-- **Base Case (under standard Lean axioms) 1 (Megatheorem 3)**: when `T_k = 0`, the anisotropic
sample covariance
vanishes identically and converges in empirical spectral distribution in probability to
`generalizedMarchenkoPasturMeasure 1 (Measure.dirac 0) = Measure.dirac 0`. -/
theorem independentPSDProduct_zero_lsd_baseCase :
    HasLimitingSpectralDistributionInProb rademacherArrayMeasure
      (p := fun k ↦ k + 2)
      (fun k ω ↦ Matrix.isHermitian_anisotropicSampleCovariance
        (0 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
        (rademacherMatrixSlice k (k + 2) (k + 2) ω))
      (generalizedMarchenkoPasturMeasure 1 (Measure.dirac 0)) := by
  rw [generalizedMarchenkoPasturMeasure_dirac_zero zero_lt_one]
  refine hasLimitingSpectralDistributionInProb_dirac_zero_of_ae_charpoly_rankOne
    (tendsto_add_atTop_nat 2) _ fun k ↦ ae_of_all _ fun _ ↦ ⟨0, le_rfl, ?_⟩
  rw [Matrix.anisotropicSampleCovariance_zero_left, ← rankOneDiag_zero,
    charpoly_rankOneDiag (Nat.succ_pos _)]

/-- **Base Case (under standard Lean axioms) 1 (Megatheorem 4)**: when `T_k = 0`, `r = 0`, `bMax =
0`, `H = δ₀`, and
`c = 1`, the full rank-0 phase-transition conclusion holds unconditionally in Lean with standard
axioms. -/
theorem spiked_independentPSDProduct_zero_phaseTransition_baseCase :
    (∀ i : Fin 0, max (0 : ℝ) (silversteinSpikeThreshold 1 (Measure.dirac 0)) < Fin.elim0 i →
      TendstoInMeasure rademacherArrayMeasure
        (fun k ω ↦ (Matrix.isHermitian_anisotropicSampleCovariance
          (0 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
          (rademacherMatrixSlice k (k + 2) (k + 2) ω)).nthEigenvalue i.val)
        atTop (fun _ ↦ silversteinPsi 1 (Measure.dirac 0) (Fin.elim0 i))) ∧
    ((0 : ℝ) ≤ silversteinSpikeThreshold 1 (Measure.dirac 0) →
      (∀ i : Fin 0, Fin.elim0 i ≤ silversteinSpikeThreshold 1 (Measure.dirac 0) →
        TendstoInMeasure rademacherArrayMeasure
          (fun k ω ↦ (Matrix.isHermitian_anisotropicSampleCovariance
            (0 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
            (rademacherMatrixSlice k (k + 2) (k + 2) ω)).nthEigenvalue i.val)
          atTop (fun _ ↦ generalizedMPBulkEdge 1 (Measure.dirac 0))) ∧
      TendstoInMeasure rademacherArrayMeasure
        (fun k ω ↦ (Matrix.isHermitian_anisotropicSampleCovariance
          (0 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
          (rademacherMatrixSlice k (k + 2) (k + 2) ω)).nthEigenvalue 0)
        atTop (fun _ ↦ generalizedMPBulkEdge 1 (Measure.dirac 0))) := by
  refine ⟨fun i ↦ Fin.elim0 i, fun _ ↦ ⟨fun i ↦ Fin.elim0 i, ?_⟩⟩
  rw [generalizedMPBulkEdge_dirac_zero]
  refine (tendstoInMeasure_const_self rademacherArrayMeasure 0).congr_left fun k ↦
    ae_of_all _ fun ω ↦ (nthEigenvalue_zero_of_charpoly_rankOne (Nat.succ_pos _) _ le_rfl (by
      rw [Matrix.anisotropicSampleCovariance_zero_left, ← rankOneDiag_zero,
        charpoly_rankOneDiag (Nat.succ_pos _)])).symm

/-! #### Genuinely random rank-one PSD base case (Base Case 2) -/

private lemma measurable_rankOneDiag_of_measurable {α : Type*} [MeasurableSpace α] {m : ℕ}
    {f : α → ℝ} (hf : Measurable f) : Measurable (fun x ↦ rankOneDiag m (f x)) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val = 0
    · simpa only [rankOneDiag, Matrix.diagonal_apply_eq, hi, ↓reduceIte] using hf
    · simp only [rankOneDiag, Matrix.diagonal_apply_eq, hi, ↓reduceIte]; exact measurable_const
  · simp only [rankOneDiag, Matrix.diagonal_apply_ne _ hij]; exact measurable_const

private lemma indepFun_randomRankOne_rademacherSlice (α₀ : ℝ) (k : ℕ) :
    IndepFun
      (fun ω : RademacherArraySpace ↦
        rankOneDiag (k + 2) (α₀ * max 0 (1 + ω (2 * k + 1, 0, 0) / (k + 2 : ℝ))))
      (rademacherMatrixSlice (2 * k) (k + 2) (k + 2)) rademacherArrayMeasure := by
  have hindAll : iIndepFun (fun idx (ω : RademacherArraySpace) ↦ ω idx) rademacherArrayMeasure := by
    rw [rademacherArrayMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  let S : Finset (ℕ × ℕ × ℕ) := {(2 * k + 1, 0, 0)}
  let U : Finset (ℕ × ℕ × ℕ) :=
    (Finset.univ : Finset (Fin (k + 2) × Fin (k + 2))).image
      fun ij ↦ (2 * k, ij.1.val, ij.2.val)
  have hSU : Disjoint S U := by
    rw [Finset.disjoint_singleton_left]
    rintro hmem
    rcases Finset.mem_image.mp hmem with ⟨_, _, heq⟩
    have := congrArg Prod.fst heq; omega
  have hind := hindAll.indepFun_finset S U hSU (fun idx ↦ measurable_pi_apply idx)
  let φ : (S → ℝ) → Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := fun v ↦
    rankOneDiag (k + 2)
      (α₀ * max 0 (1 + v ⟨(2 * k + 1, 0, 0), Finset.mem_singleton_self _⟩ / (k + 2 : ℝ)))
  let ψ : (U → ℝ) → Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := fun v ↦
    Matrix.of fun i j ↦
      v ⟨(2 * k, i.val, j.val), Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩
  have hφ : Measurable φ := measurable_rankOneDiag_of_measurable <|
    measurable_const.mul (measurable_const.max
      (measurable_const.add ((measurable_pi_apply _).div_const _)))
  have hψ : Measurable ψ :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hψ_eq : (ψ ∘ fun (ω : RademacherArraySpace) (i : U) ↦ ω i.1) =
      rademacherMatrixSlice (2 * k) (k + 2) (k + 2) := funext fun ω ↦ by
    rw [rademacherMatrixSlice_def]; rfl
  rw [← hψ_eq]
  exact hind.comp hφ hψ

private lemma ae_randomRankOne_coeff_dist_le {α₀ : ℝ} (hα : 0 < α₀) (k : ℕ) :
    ∀ᵐ ω ∂rademacherArrayMeasure,
      dist (α₀ * max 0 (1 + ω (2 * k + 1, 0, 0) / (k + 2 : ℝ))) α₀ ≤ α₀ / (k + 2 : ℝ) := by
  have hsq : ∀ᵐ ω ∂rademacherArrayMeasure, (ω (2 * k + 1, 0, 0)) ^ 2 = 1 := by
    simpa [rademacherMatrixSlice_apply] using
      ae_sq_rademacherMatrixSlice_eq_one (2 * k + 1) 1 1 0 0
  filter_upwards [hsq] with ω hω
  have hk2 : (2 : ℝ) ≤ (k + 2 : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
  have hkpos : (0 : ℝ) < (k + 2 : ℝ) := by linarith
  have habs : |ω (2 * k + 1, 0, 0)| = 1 :=
    (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, hω, one_pow])
  have hge : 0 ≤ 1 + ω (2 * k + 1, 0, 0) / (k + 2 : ℝ) := by
    have hdiv : -1 / (k + 2 : ℝ) ≤ ω (2 * k + 1, 0, 0) / (k + 2 : ℝ) :=
      div_le_div_of_nonneg_right (abs_le.mp habs.le).1 hkpos.le
    have hhalf : -(1 : ℝ) ≤ -1 / (k + 2 : ℝ) := by
      rw [neg_div, neg_le_neg_iff, div_le_one hkpos]; linarith
    linarith
  rw [max_eq_right hge, Real.dist_eq,
    show α₀ * (1 + ω (2 * k + 1, 0, 0) / (k + 2 : ℝ)) - α₀ =
      α₀ * (ω (2 * k + 1, 0, 0) / (k + 2 : ℝ)) by ring,
    abs_mul, abs_div, abs_of_pos hα, habs, abs_of_pos hkpos, mul_one_div]

private lemma tendstoInMeasure_randomRankOne_coeff {α₀ : ℝ} (hα : 0 < α₀) :
    TendstoInMeasure rademacherArrayMeasure
      (fun (k : ℕ) (ω : RademacherArraySpace) ↦
        α₀ * max 0 (1 + ω (2 * k + 1, 0, 0) / (k + 2 : ℝ)))
      atTop (fun _ ↦ α₀) := by
  refine tendstoInMeasure_iff_dist.mpr fun ε hε ↦ ?_
  have hlim : Tendsto (fun k : ℕ ↦ α₀ / (k + 2 : ℝ)) atTop (𝓝 0) := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_const_nhds (x := α₀)).div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  refine tendsto_const_nhds.congr' ((hlim.eventually (gt_mem_nhds hε)).mono fun k hk ↦ ?_)
  symm
  exact measure_mono_null
    (t := {ω : RademacherArraySpace | ¬ dist
      (α₀ * max 0 (1 + ω (2 * k + 1, 0, 0) / (k + 2 : ℝ))) α₀ ≤ α₀ / (k + 2 : ℝ)})
    (fun _ hω hle ↦ not_lt_of_ge hω (hle.trans_lt hk))
    (ae_iff.mp (ae_randomRankOne_coeff_dist_le hα k))

/-- **Base Case (under standard Lean axioms) 2 (Ensemble Predicate)**: for every `α₀ > 0`, the
genuinely random
rank-one PSD matrix `T_k(ω) = diag(α₀ · max(0, 1 + ω(2k+1, 0, 0)/(k+2)), 0, …, 0)` paired with the
independent Rademacher slice `Z_k(ω) = rademacherMatrixSlice (2k) (k+2) (k+2) ω` satisfies
`IsSpikedIndependentPSDProduct` with `c = 1`, `H = Measure.dirac 0`, `M₄ = 1`, `r = 1`, `α _ = α₀`,
and `bMax = 0`. -/
theorem isSpikedIndependentPSDProduct_randomRankOne {α₀ : ℝ} (hα : 0 < α₀) :
    IsSpikedIndependentPSDProduct rademacherArrayMeasure
      (p := fun k ↦ k + 2) (n := fun k ↦ k + 2)
      (fun k ω ↦ Matrix.diagonal fun i : Fin (k + 2) ↦
        if i.val = 0 then α₀ * max 0 (1 + ω (2 * k + 1, 0, 0) / (k + 2 : ℝ)) else 0)
      (fun k ↦ rademacherMatrixSlice (2 * k) (k + 2) (k + 2))
      1 (Measure.dirac 0) 1 (fun _ : Fin 1 ↦ α₀) 0 := by
  have hcoeff_nn : ∀ (k : ℕ) (ω : RademacherArraySpace),
      0 ≤ α₀ * max 0 (1 + ω (2 * k + 1, 0, 0) / (k + 2 : ℝ)) :=
    fun _ _ ↦ mul_nonneg hα.le (le_max_left 0 _)
  have hT_psd : ∀ (k : ℕ) (ω : RademacherArraySpace),
      (rankOneDiag (k + 2) (α₀ * max 0 (1 + ω (2 * k + 1, 0, 0) / (k + 2 : ℝ)))).PosSemidef :=
    fun k ω ↦ posSemidef_rankOneDiag (hcoeff_nn k ω)
  have hlsd : HasLimitingSpectralDistributionInProb rademacherArrayMeasure
      (p := fun k ↦ k + 2)
      (A := fun k ω ↦ rankOneDiag (k + 2) (α₀ * max 0 (1 + ω (2 * k + 1, 0, 0) / (k + 2 : ℝ))))
      (fun k ω ↦ (hT_psd k ω).isHermitian) (Measure.dirac 0) :=
    hasLimitingSpectralDistributionInProb_dirac_zero_of_ae_charpoly_rankOne
      (tendsto_add_atTop_nat 2) _ fun k ↦ ae_of_all _ fun ω ↦
        ⟨_, hcoeff_nn k ω, charpoly_rankOneDiag (Nat.succ_pos _) _⟩
  have hmeas : ∀ k, AEMeasurable
      (fun ω : RademacherArraySpace ↦
        rankOneDiag (k + 2) (α₀ * max 0 (1 + ω (2 * k + 1, 0, 0) / (k + 2 : ℝ))))
      rademacherArrayMeasure := fun k ↦
    (measurable_rankOneDiag_of_measurable <| measurable_const.mul
      (measurable_const.max
        (measurable_const.add ((measurable_pi_apply _).div_const _)))).aemeasurable
  refine ⟨⟨inferInstance, isMarchenkoPasturSchedule_add_two,
      isCompactNonnegProbMeasure_dirac le_rfl, zero_lt_one,
      fun k ↦ isStandardizedFourthMomentMatrix_rademacherMatrixSlice (2 * k) (k + 2) (k + 2),
      hmeas, fun k ↦ indepFun_randomRankOne_rademacherSlice α₀ k, hT_psd, hlsd⟩,
    hasUniformFourthMomentIntegrability_rademacherMatrixSlice
      (fun k ↦ 2 * k) (fun k ↦ k + 2) (fun k ↦ k + 2),
    by rw [upperSupportEdge_dirac], fun _ _ _ ↦ le_rfl, fun _ ↦ hα, hT_psd, hlsd, ?_, ?_⟩
  · intro i
    have hi0 : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)
    have hfun : (fun (k : ℕ) (ω : RademacherArraySpace) ↦
          (hT_psd k ω).isHermitian.nthEigenvalue i.val) =
        fun (k : ℕ) (ω : RademacherArraySpace) ↦
          α₀ * max 0 (1 + ω (2 * k + 1, 0, 0) / (k + 2 : ℝ)) := funext fun k ↦ funext fun ω ↦ by
      rw [hi0]
      exact nthEigenvalue_zero_of_charpoly_rankOne (Nat.succ_pos _) _ (hcoeff_nn k ω)
        (charpoly_rankOneDiag (Nat.succ_pos _) _)
    rw [hfun]
    exact tendstoInMeasure_randomRankOne_coeff hα
  · intro ε hε
    have hzero : (fun k : ℕ ↦ rademacherArrayMeasure
        {ω : RademacherArraySpace | 0 + ε < (hT_psd k ω).isHermitian.nthEigenvalue 1}) =
        fun _ ↦ 0 := funext fun k ↦ by
      have hev : ∀ ω, (hT_psd k ω).isHermitian.nthEigenvalue 1 = 0 := fun ω ↦
        nthEigenvalue_pos_of_charpoly_rankOne (Nat.succ_pos _) _ (hcoeff_nn k ω)
          (charpoly_rankOneDiag (Nat.succ_pos _) _) zero_lt_one
      simp_rw [hev]; simp [not_lt_of_ge hε.le]
    rw [hzero]
    exact tendsto_const_nhds

/-- Positive non-degenerate witness for `IsIndependentPSDProduct` on `RademacherArraySpace`:
the genuinely random rank-one PSD ensemble from `isSpikedIndependentPSDProduct_randomRankOne`
satisfies `IsIndependentPSDProduct`. -/
theorem isIndependentPSDProduct_randomRankOne {α₀ : ℝ} (hα : 0 < α₀) :
    IsIndependentPSDProduct rademacherArrayMeasure
      (p := fun k ↦ k + 2) (n := fun k ↦ k + 2)
      (fun k ω ↦ Matrix.diagonal fun i : Fin (k + 2) ↦
        if i.val = 0 then α₀ * max 0 (1 + ω (2 * k + 1, 0, 0) / (k + 2 : ℝ)) else 0)
      (fun k ↦ rademacherMatrixSlice (2 * k) (k + 2) (k + 2))
      1 (Measure.dirac 0) 1 :=
  (isSpikedIndependentPSDProduct_randomRankOne hα).isIndependentPSDProduct

/-- **Base Case (under standard Lean axioms) 2 (Megatheorem 3)**: for the genuinely random rank-one
PSD ensemble of
`isSpikedIndependentPSDProduct_randomRankOne`, the empirical spectral distribution of the
symmetrized product converges in probability to
`generalizedMarchenkoPasturMeasure 1 (Measure.dirac 0) = Measure.dirac 0`. -/
theorem independentPSDProduct_randomRankOne_lsd_baseCase {α₀ : ℝ} (hα : 0 < α₀) :
    HasLimitingSpectralDistributionInProb rademacherArrayMeasure
      (p := fun k ↦ k + 2)
      (fun k ω ↦ Matrix.isHermitian_anisotropicSampleCovariance
        (Matrix.diagonal fun i : Fin (k + 2) ↦
          if i.val = 0 then α₀ * max 0 (1 + ω (2 * k + 1, 0, 0) / (k + 2 : ℝ)) else 0)
        (rademacherMatrixSlice (2 * k) (k + 2) (k + 2) ω))
      (generalizedMarchenkoPasturMeasure 1 (Measure.dirac 0)) := by
  rw [generalizedMarchenkoPasturMeasure_dirac_zero zero_lt_one]
  refine hasLimitingSpectralDistributionInProb_dirac_zero_of_ae_charpoly_rankOne
    (tendsto_add_atTop_nat 2) _ fun k ↦ ?_
  filter_upwards [ae_sampleCovariance_rademacherMatrixSlice_diag (2 * k) (k + 2) (k + 2)
    (Nat.succ_pos _) ⟨0, Nat.succ_pos _⟩] with ω hdiag
  have hnn : 0 ≤ α₀ * max 0 (1 + ω (2 * k + 1, 0, 0) / (k + 2 : ℝ)) :=
    mul_nonneg hα.le (le_max_left 0 _)
  refine ⟨_, hnn, ?_⟩
  change (Matrix.anisotropicSampleCovariance (rankOneDiag (k + 2) _) _).charpoly = _
  rw [anisotropicSampleCovariance_rankOneDiag (Nat.succ_pos _) hnn, hdiag, mul_one,
    charpoly_rankOneDiag (Nat.succ_pos _)]

/-- **Base Case (under standard Lean axioms) 2 (Megatheorem 4)**: for the genuinely random rank-one
PSD ensemble with
`α₀ > 0`, `λ₀(B_k^{sym}) → α₀ = ψ_{1, δ₀}(α₀)` and `λ₁(B_k^{sym}) → 0 = b_{1, δ₀}` in probability,
verifying the full conclusion of `spiked_independentPSDProduct_phaseTransition_inProb` in Lean with
standard axioms.
-/
theorem spiked_independentPSDProduct_randomRankOne_phaseTransition_baseCase
    {α₀ : ℝ} (hα : 0 < α₀) :
    (∀ i : Fin 1, max (0 : ℝ) (silversteinSpikeThreshold 1 (Measure.dirac 0)) < α₀ →
      TendstoInMeasure rademacherArrayMeasure
        (fun k ω ↦ (Matrix.isHermitian_anisotropicSampleCovariance
          (Matrix.diagonal fun j : Fin (k + 2) ↦
            if j.val = 0 then α₀ * max 0 (1 + ω (2 * k + 1, 0, 0) / (k + 2 : ℝ)) else 0)
          (rademacherMatrixSlice (2 * k) (k + 2) (k + 2) ω)).nthEigenvalue i.val)
        atTop (fun _ ↦ silversteinPsi 1 (Measure.dirac 0) α₀)) ∧
    ((0 : ℝ) ≤ silversteinSpikeThreshold 1 (Measure.dirac 0) →
      (∀ i : Fin 1, α₀ ≤ silversteinSpikeThreshold 1 (Measure.dirac 0) →
        TendstoInMeasure rademacherArrayMeasure
          (fun k ω ↦ (Matrix.isHermitian_anisotropicSampleCovariance
            (Matrix.diagonal fun j : Fin (k + 2) ↦
              if j.val = 0 then α₀ * max 0 (1 + ω (2 * k + 1, 0, 0) / (k + 2 : ℝ)) else 0)
            (rademacherMatrixSlice (2 * k) (k + 2) (k + 2) ω)).nthEigenvalue i.val)
          atTop (fun _ ↦ generalizedMPBulkEdge 1 (Measure.dirac 0))) ∧
      TendstoInMeasure rademacherArrayMeasure
        (fun k ω ↦ (Matrix.isHermitian_anisotropicSampleCovariance
          (Matrix.diagonal fun j : Fin (k + 2) ↦
            if j.val = 0 then α₀ * max 0 (1 + ω (2 * k + 1, 0, 0) / (k + 2 : ℝ)) else 0)
          (rademacherMatrixSlice (2 * k) (k + 2) (k + 2) ω)).nthEigenvalue 1)
        atTop (fun _ ↦ generalizedMPBulkEdge 1 (Measure.dirac 0))) := by
  have hae_eq : ∀ k, ∀ᵐ ω ∂rademacherArrayMeasure,
      Matrix.anisotropicSampleCovariance
        (rankOneDiag (k + 2) (α₀ * max 0 (1 + ω (2 * k + 1, 0, 0) / (k + 2 : ℝ))))
        (rademacherMatrixSlice (2 * k) (k + 2) (k + 2) ω) =
      rankOneDiag (k + 2) (α₀ * max 0 (1 + ω (2 * k + 1, 0, 0) / (k + 2 : ℝ))) := fun k ↦ by
    filter_upwards [ae_sampleCovariance_rademacherMatrixSlice_diag (2 * k) (k + 2) (k + 2)
      (Nat.succ_pos _) ⟨0, Nat.succ_pos _⟩] with ω hdiag
    have hnn : 0 ≤ α₀ * max 0 (1 + ω (2 * k + 1, 0, 0) / (k + 2 : ℝ)) :=
      mul_nonneg hα.le (le_max_left 0 _)
    rw [anisotropicSampleCovariance_rankOneDiag (Nat.succ_pos _) hnn, hdiag, mul_one]
  refine ⟨fun i _ ↦ ?_, fun _ ↦ ⟨fun _ hle ↦ ?_, ?_⟩⟩
  · rw [silversteinPsi_dirac_zero, Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)]
    refine (tendstoInMeasure_randomRankOne_coeff hα).congr_left fun k ↦
      (hae_eq k).mono fun ω hω ↦ (nthEigenvalue_zero_of_charpoly_rankOne (Nat.succ_pos _) _
        (mul_nonneg hα.le (le_max_left 0 _)) (by
          change (Matrix.anisotropicSampleCovariance (rankOneDiag (k + 2) _) _).charpoly = _
          rw [hω, charpoly_rankOneDiag (Nat.succ_pos _)])).symm
  · rw [silversteinSpikeThreshold_dirac_zero] at hle
    exact absurd hα (not_lt_of_ge hle)
  · rw [generalizedMPBulkEdge_dirac_zero]
    refine (tendstoInMeasure_const_self rademacherArrayMeasure 0).congr_left fun k ↦
      (hae_eq k).mono fun ω hω ↦ (nthEigenvalue_pos_of_charpoly_rankOne (Nat.succ_pos _) _
        (mul_nonneg hα.le (le_max_left 0 _)) (by
          change (Matrix.anisotropicSampleCovariance (rankOneDiag (k + 2) _) _).charpoly = _
          rw [hω, charpoly_rankOneDiag (Nat.succ_pos _)]) zero_lt_one).symm

/-! #### Hypothesis-sharpness counterexamples -/

/-- **Sharpness Counterexample 1 (Megatheorem 3 — dropping entry independence)**: with `T_k = 1`,
`H = Measure.dirac 1`, `c = 1`, and correlated Rademacher array `Z_k(ω)_{i, j} = ω(0, 0, 0)`, every
entry is standardized with fourth moment `1`, yet the anisotropic sample covariance has rank at most
`1` and fails in-probability spectral convergence to `generalizedMarchenkoPasturMeasure 1 δ₁`. -/
theorem independentPSDProduct_sharpness_drop_entryIndep :
    let Z : ∀ k, RademacherArraySpace → Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
      fun k ω ↦ Matrix.of fun (_ : Fin (k + 2)) (_ : Fin (k + 2)) ↦ ω (0, 0, 0)
    (∀ k (i j : Fin (k + 2)),
      Integrable (fun ω ↦ Z k ω i j) rademacherArrayMeasure ∧
      ∫ ω, Z k ω i j ∂rademacherArrayMeasure = 0 ∧
      ∫ ω, (Z k ω i j) ^ 2 ∂rademacherArrayMeasure = 1 ∧
      Integrable (fun ω ↦ (Z k ω i j) ^ 4) rademacherArrayMeasure ∧
      ∫ ω, (Z k ω i j) ^ 4 ∂rademacherArrayMeasure ≤ 1) ∧
    ¬ HasLimitingSpectralDistributionInProb rademacherArrayMeasure
      (p := fun k ↦ k + 2)
      (fun k ω ↦ Matrix.isHermitian_anisotropicSampleCovariance
        (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) (Z k ω))
      (generalizedMarchenkoPasturMeasure 1 (Measure.dirac 1)) := by
  intro Z
  have hrad := isStandardizedFourthMomentMatrix_rademacherMatrixSlice 0 1 1
  refine ⟨fun _ _ _ ↦ ⟨by simpa [Z, rademacherMatrixSlice_apply] using hrad.integrable_entry 0 0,
      by simpa [Z, rademacherMatrixSlice_apply] using hrad.integral_entry 0 0,
      by simpa [Z, rademacherMatrixSlice_apply] using hrad.integral_sq_entry 0 0,
      by simpa [Z, rademacherMatrixSlice_apply] using hrad.integrable_pow_four_entry 0 0,
      by simpa [Z, rademacherMatrixSlice_apply] using hrad.integral_pow_four_entry_le 0 0⟩,
    fun hlsd ↦ ?_⟩
  have hcdf_lt := cdf_generalizedMarchenkoPasturMeasure_one_dirac_one_half_lt_one
  set δ : ℝ := (1 - cdf (generalizedMarchenkoPasturMeasure 1 (Measure.dirac 1)) (1 / 2)) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hcdf_lt)
  have hlim := ((hasLimitingSpectralDistributionInProb_iff ..).mp hlsd).2 (1 / 2)
    (generalizedMarchenkoPasturMeasure_one_dirac_one_singleton (1 / 2))
  have hinv : Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  refine not_tendstoInMeasure_of_ae_ge hδ ?_ hlim
  filter_upwards [hinv.eventually (gt_mem_nhds hδ)] with k hk
  have hsq : ∀ᵐ ω ∂rademacherArrayMeasure, (ω (0, 0, 0)) ^ 2 = 1 := by
    simpa [rademacherMatrixSlice_apply] using ae_sq_rademacherMatrixSlice_eq_one 0 1 1 0 0
  filter_upwards [hsq] with ω hω
  have hmat : Matrix.anisotropicSampleCovariance
      (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
      (Matrix.of fun (_ : Fin (k + 2)) (_ : Fin (k + 2)) ↦ ω (0, 0, 0)) =
      (1 : ℝ) • Matrix.vecMulVec (fun _ : Fin (k + 2) ↦ (1 : ℝ)) (fun _ ↦ 1) := by
    rw [Matrix.anisotropicSampleCovariance_def, CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one,
      one_smul]
    ext i j
    simp only [Matrix.sampleCovariance_apply, Fintype.card_fin, Matrix.of_apply, star_trivial,
      smul_eq_mul, Matrix.vecMulVec_apply, mul_one]
    have hterm : ω (0, 0, 0) * ω (0, 0, 0) = 1 := by rw [← sq, hω]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      one_div]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  have hchar : (Matrix.anisotropicSampleCovariance
      (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
      (Matrix.of fun (_ : Fin (k + 2)) (_ : Fin (k + 2)) ↦ ω (0, 0, 0))).charpoly =
      (Polynomial.X - Polynomial.C ((k + 2 : ℕ) : ℝ)) * Polynomial.X ^ (k + 2 - 1) := by
    have hdot : (fun _ : Fin (k + 2) ↦ (1 : ℝ)) ⬝ᵥ (fun _ ↦ 1) = ((k + 2 : ℕ) : ℝ) := by
      simp [dotProduct]
    rw [hmat, charpoly_smul_vecMulVec (Nat.succ_pos _), hdot, one_mul]
  have hlb := one_sub_inv_le_cdf_of_charpoly_rankOne
    (Matrix.isHermitian_anisotropicSampleCovariance _ _) (Nat.cast_nonneg (k + 2)) hchar
    (x := 1 / 2) (by norm_num)
  rw [Real.dist_eq]
  exact (show δ ≤ cdf _ (1 / 2) -
      cdf (generalizedMarchenkoPasturMeasure 1 (Measure.dirac 1)) (1 / 2) by
    dsimp [δ] at hk ⊢; linarith).trans (le_abs_self _)

private lemma vecMulVec_mul_mul_vecMulVec {m : ℕ} (v : Fin m → ℝ) (W : Matrix (Fin m) (Fin m) ℝ) :
    Matrix.vecMulVec v v * W * Matrix.vecMulVec v v =
      (v ⬝ᵥ W *ᵥ v) • Matrix.vecMulVec v v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_sampleCovariance_mulVec {m n : ℕ} (v : Fin m → ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) :
    v ⬝ᵥ Matrix.sampleCovariance Z *ᵥ v =
      (1 / (n : ℝ)) * ∑ j : Fin n, (∑ i : Fin m, v i * Z i j) ^ 2 := by
  have hrhs : ∀ j : Fin n,
      (∑ i : Fin m, v i * Z i j) ^ 2 = ∑ a : Fin m, ∑ b : Fin m, v a * (Z a j * Z b j) * v b :=
    fun j ↦ by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc v ⬝ᵥ Matrix.sampleCovariance Z *ᵥ v
      = ∑ a : Fin m, ∑ b : Fin m, v a * (Matrix.sampleCovariance Z a b * v b) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ = ∑ a : Fin m, ∑ b : Fin m, ∑ j : Fin n, (1 / (n : ℝ)) * (v a * (Z a j * Z b j) * v b) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Matrix.sampleCovariance_apply, Fintype.card_fin, smul_eq_mul,
            Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_trivial]; ring
    _ = ∑ a : Fin m, ∑ j : Fin n, ∑ b : Fin m, (1 / (n : ℝ)) * (v a * (Z a j * Z b j) * v b) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j : Fin n, ∑ a : Fin m, ∑ b : Fin m, (1 / (n : ℝ)) * (v a * (Z a j * Z b j) * v b) :=
          Finset.sum_comm
    _ = (1 / (n : ℝ)) * ∑ j : Fin n, (∑ i : Fin m, v i * Z i j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hrhs j, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm

/-- **Sharpness Counterexample 2 (Megatheorem 4 — dropping `IndepFun (T k) (Z k) P`)**: with
`p_k = 2(k+2)`, `n_k = k+2`, `c = 2`, i.i.d. Rademacher `Z_k`, and the data-dependent rank-one
projection `T_k(ω) = v_k(ω) v_k(ω)ᵀ` aligned with the first column of `Z_k(ω)`, EVERY hypothesis of
`IsSpikedIndependentPSDProduct` holds (`H = δ₀`, `r = 1`, `α₀ = 1`, `bMax = 0`) EXCEPT independence
of `T_k` and `Z_k`, yet `λ₀(B_k^{sym}) ≥ 2` almost surely for all `k`, refuting convergence in
probability to `ψ_{2, δ₀}(1) = 1`. -/
theorem spiked_independentPSDProduct_sharpness_drop_indepFun :
    let p : ℕ → ℕ := fun k ↦ 2 * (k + 2)
    let n : ℕ → ℕ := fun k ↦ k + 2
    let Z : ∀ k, RademacherArraySpace → Matrix (Fin (p k)) (Fin (n k)) ℝ :=
      fun k ↦ rademacherMatrixSlice k (p k) (n k)
    let v : ∀ k, RademacherArraySpace → Fin (p k) → ℝ :=
      fun k ω i ↦ Z k ω i ⟨0, Nat.succ_pos _⟩ / Real.sqrt (p k : ℝ)
    let T : ∀ k, RademacherArraySpace → Matrix (Fin (p k)) (Fin (p k)) ℝ :=
      fun k ω ↦ Matrix.vecMulVec (v k ω) (v k ω)
    (IsMarchenkoPasturSchedule p n 2 ∧ IsCompactNonnegProbMeasure (Measure.dirac 0) ∧
      (∀ k, IsStandardizedFourthMomentMatrix (Z k) rademacherArrayMeasure 1) ∧
      HasUniformFourthMomentIntegrability Z rademacherArrayMeasure ∧
      (∀ k, AEMeasurable (T k) rademacherArrayMeasure) ∧
      ∃ hT : ∀ k ω, (T k ω).PosSemidef,
        HasLimitingSpectralDistributionInProb rademacherArrayMeasure
          (fun k ω ↦ (hT k ω).isHermitian) (Measure.dirac 0) ∧
        (∀ i : Fin 1, TendstoInMeasure rademacherArrayMeasure
          (fun k ω ↦ (hT k ω).isHermitian.nthEigenvalue i.val) atTop (fun _ ↦ (1 : ℝ))) ∧
        (∀ ε : ℝ, 0 < ε → Tendsto
          (fun k : ℕ ↦ rademacherArrayMeasure
            {ω | (0 : ℝ) + ε < (hT k ω).isHermitian.nthEigenvalue 1}) atTop (𝓝 0))) ∧
    ¬ TendstoInMeasure rademacherArrayMeasure
      (fun k ω ↦ (Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω)).nthEigenvalue 0)
      atTop (fun _ ↦ silversteinPsi 2 (Measure.dirac 0) 1) := by
  intro p n Z v T
  have hp_pos : ∀ k, 0 < p k := fun k ↦ Nat.mul_pos two_pos (Nat.succ_pos _)
  have hp_top : Tendsto p atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by dsimp [p]; omega⟩
  have hsched : IsMarchenkoPasturSchedule p n 2 := by
    rw [isMarchenkoPasturSchedule_iff]
    refine ⟨hp_pos, fun _ ↦ Nat.succ_pos _, tendsto_add_atTop_nat 2, two_pos, ?_⟩
    have hconst : (fun k ↦ (p k : ℝ) / (n k : ℝ)) = fun _ ↦ (2 : ℝ) := funext fun k ↦ by
      dsimp [p, n]; push_cast; exact mul_div_cancel_right₀ (2 : ℝ) (by positivity)
    rw [hconst]; exact tendsto_const_nhds
  have hT_psd : ∀ k ω, (T k ω).PosSemidef := fun k ω ↦ by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (v k ω)
  have hT_meas : ∀ k, AEMeasurable (T k) rademacherArrayMeasure := fun k ↦ by
    refine (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_).aemeasurable
    have hent : (fun ω : RademacherArraySpace ↦ T k ω i j) =
        fun ω ↦ (ω (k, i.val, 0) / Real.sqrt (p k : ℝ)) *
          (ω (k, j.val, 0) / Real.sqrt (p k : ℝ)) := funext fun ω ↦ by
      simp only [T, v, Z, Matrix.vecMulVec_apply, rademacherMatrixSlice_apply]
    rw [hent]
    exact ((measurable_pi_apply _).div_const _).mul ((measurable_pi_apply _).div_const _)
  have hae_norm : ∀ k, ∀ᵐ ω ∂rademacherArrayMeasure, v k ω ⬝ᵥ v k ω = 1 := fun k ↦ by
    filter_upwards [ae_all_iff.mpr fun i : Fin (p k) ↦
      ae_sq_rademacherMatrixSlice_eq_one k (p k) (n k) i ⟨0, Nat.succ_pos _⟩] with ω hω
    have hpk_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (hp_pos k)
    simp only [dotProduct, v, Z]
    have hterm : ∀ i : Fin (p k),
        rademacherMatrixSlice k (p k) (n k) ω i ⟨0, Nat.succ_pos _⟩ / Real.sqrt (p k : ℝ) *
          (rademacherMatrixSlice k (p k) (n k) ω i ⟨0, Nat.succ_pos _⟩ / Real.sqrt (p k : ℝ)) =
        (p k : ℝ)⁻¹ := fun i ↦ by
      rw [div_mul_div_comm, ← sq, hω i, Real.mul_self_sqrt hpk_pos.le, one_div]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hpk_pos.ne']
  have hae_T_char : ∀ k, ∀ᵐ ω ∂rademacherArrayMeasure,
      (T k ω).charpoly = (Polynomial.X - Polynomial.C (1 : ℝ)) * Polynomial.X ^ (p k - 1) :=
    fun k ↦ (hae_norm k).mono fun ω hω ↦ by
      simpa [T, hω] using charpoly_smul_vecMulVec (hp_pos k) 1 (v k ω)
  refine ⟨⟨hsched, isCompactNonnegProbMeasure_dirac le_rfl,
      fun k ↦ isStandardizedFourthMomentMatrix_rademacherMatrixSlice k (p k) (n k),
      hasUniformFourthMomentIntegrability_rademacherMatrixSlice id p n,
      hT_meas, hT_psd,
      hasLimitingSpectralDistributionInProb_dirac_zero_of_ae_charpoly_rankOne hp_top _
        (fun k ↦ (hae_T_char k).mono fun ω hω ↦ ⟨1, zero_le_one, hω⟩),
      fun i ↦ ?_, fun ε hε ↦ ?_⟩, ?_⟩
  · rw [Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)]
    refine (tendstoInMeasure_const_self rademacherArrayMeasure 1).congr_left fun k ↦
      (hae_T_char k).mono fun ω hω ↦
        (nthEigenvalue_zero_of_charpoly_rankOne (hp_pos k) _ zero_le_one hω).symm
  · have hzero : (fun k : ℕ ↦ rademacherArrayMeasure
        {ω | (0 : ℝ) + ε < (hT_psd k ω).isHermitian.nthEigenvalue 1}) = fun _ ↦ 0 := funext fun k ↦
      measure_mono_null (t := {ω | ¬ (T k ω).charpoly =
          (Polynomial.X - Polynomial.C (1 : ℝ)) * Polynomial.X ^ (p k - 1)})
        (fun ω hω hch ↦ by
          have hev := nthEigenvalue_pos_of_charpoly_rankOne (hp_pos k) (hT_psd k ω).isHermitian
            zero_le_one hch zero_lt_one
          exact not_lt_of_ge hε.le (by simpa [hev] using hω))
        (ae_iff.mp (hae_T_char k))
    rw [hzero]
    exact tendsto_const_nhds
  · rw [silversteinPsi_dirac_zero]
    refine not_tendstoInMeasure_of_ae_ge zero_lt_one (Eventually.of_forall fun k ↦ ?_)
    filter_upwards [ae_all_iff.mpr fun i : Fin (p k) ↦
      ae_sq_rademacherMatrixSlice_eq_one k (p k) (n k) i ⟨0, Nat.succ_pos _⟩, hae_norm k]
      with ω hsq hnorm
    have hpk_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (hp_pos k)
    have hnk_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hsqrt : CFC.sqrt (T k ω) = T k ω := by
      rw [CFC.sqrt_eq_iff (T k ω) (T k ω) (hT_psd k ω).nonneg (hT_psd k ω).nonneg]
      dsimp [T]; rw [Matrix.vecMulVec_mul_vecMulVec, hnorm, one_smul]
    set s : ℝ := v k ω ⬝ᵥ Matrix.sampleCovariance (Z k ω) *ᵥ v k ω
    have hs_ge : 2 ≤ s := by
      dsimp only [s]; rw [dotProduct_sampleCovariance_mulVec]
      have hsingle : (∑ i : Fin (p k), v k ω i * Z k ω i ⟨0, Nat.succ_pos _⟩) ^ 2 ≤
          ∑ j : Fin (n k), (∑ i : Fin (p k), v k ω i * Z k ω i j) ^ 2 :=
        Finset.single_le_sum
          (f := fun j : Fin (n k) ↦ (∑ i : Fin (p k), v k ω i * Z k ω i j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, Nat.succ_pos _⟩ : Fin (n k)))
      have hcol0 : ∑ i : Fin (p k), v k ω i * Z k ω i ⟨0, Nat.succ_pos _⟩ =
          Real.sqrt (p k : ℝ) := by
        have hterm : ∀ i : Fin (p k),
            v k ω i * Z k ω i ⟨0, Nat.succ_pos _⟩ = (Real.sqrt (p k : ℝ))⁻¹ := fun i ↦ by
          have hsqi : (Z k ω i ⟨0, Nat.succ_pos _⟩) ^ 2 = 1 := hsq i
          change (Z k ω i ⟨0, Nat.succ_pos _⟩ / Real.sqrt (p k : ℝ)) *
              Z k ω i ⟨0, Nat.succ_pos _⟩ = (Real.sqrt (p k : ℝ))⁻¹
          rw [div_mul_eq_mul_div, ← sq, hsqi, one_div]
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul,
          mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hpk_pos).ne', Real.mul_self_sqrt hpk_pos.le]
      have hlb : (1 / (n k : ℝ)) * (p k : ℝ) ≤
          (1 / (n k : ℝ)) * ∑ j : Fin (n k), (∑ i : Fin (p k), v k ω i * Z k ω i j) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.sq_sqrt hpk_pos.le, ← hcol0]
        exact hsingle
      have hratio : (1 / (n k : ℝ)) * (p k : ℝ) = 2 := by
        dsimp [p, n]; push_cast; field_simp [hnk_pos.ne']
      linarith
    have hB_char : (Matrix.anisotropicSampleCovariance (T k ω) (Z k ω)).charpoly =
        (Polynomial.X - Polynomial.C s) * Polynomial.X ^ (p k - 1) := by
      rw [Matrix.anisotropicSampleCovariance_def, hsqrt,
        vecMulVec_mul_mul_vecMulVec (v k ω) (Matrix.sampleCovariance (Z k ω))]
      simpa [T, hnorm] using charpoly_smul_vecMulVec (hp_pos k) s (v k ω)
    have hev : (Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω)).nthEigenvalue 0 =
        s := nthEigenvalue_zero_of_charpoly_rankOne (hp_pos k) _ (by linarith) hB_char
    rw [hev, Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith

/-- **Sharpness Counterexample 3 (Megatheorem 4 — dropping the upper bulk tail bound)**: with
`T_k = diag(10, 0, …, 0)`, `Z_k = rademacherMatrixSlice k (k+2) (k+2)`, `H = Measure.dirac 0`,
`r = 0`, `bMax = 0`, and `c = 1`, both `IsIndependentPSDProduct` and
`HasUniformFourthMomentIntegrability` hold, yet `λ₀(B_k^{sym}) = 10` almost surely, refuting
convergence in probability to `generalizedMPBulkEdge 1 (Measure.dirac 0) = 0`. -/
theorem spiked_independentPSDProduct_sharpness_drop_bulkTailBound :
    IsIndependentPSDProduct rademacherArrayMeasure
      (p := fun k ↦ k + 2) (n := fun k ↦ k + 2)
      (fun k _ ↦ Matrix.diagonal fun i : Fin (k + 2) ↦ if i.val = 0 then (10 : ℝ) else 0)
      (fun k ↦ rademacherMatrixSlice k (k + 2) (k + 2))
      1 (Measure.dirac 0) 1 ∧
    HasUniformFourthMomentIntegrability
      (fun k ↦ rademacherMatrixSlice k (k + 2) (k + 2)) rademacherArrayMeasure ∧
    ¬ TendstoInMeasure rademacherArrayMeasure
      (fun k ω ↦ (Matrix.isHermitian_anisotropicSampleCovariance
        (Matrix.diagonal fun i : Fin (k + 2) ↦ if i.val = 0 then (10 : ℝ) else 0)
        (rademacherMatrixSlice k (k + 2) (k + 2) ω)).nthEigenvalue 0)
      atTop (fun _ ↦ generalizedMPBulkEdge 1 (Measure.dirac 0)) := by
  have hT_psd : ∀ k (_ : RademacherArraySpace), (rankOneDiag (k + 2) 10).PosSemidef :=
    fun _ _ ↦ posSemidef_rankOneDiag (by norm_num)
  have hlsd : HasLimitingSpectralDistributionInProb rademacherArrayMeasure
      (p := fun k ↦ k + 2) (A := fun k _ ↦ rankOneDiag (k + 2) 10)
      (fun k ω ↦ (hT_psd k ω).isHermitian) (Measure.dirac 0) :=
    hasLimitingSpectralDistributionInProb_dirac_zero_of_ae_charpoly_rankOne
      (tendsto_add_atTop_nat 2) _ fun k ↦ ae_of_all _ fun _ ↦
        ⟨10, by norm_num, charpoly_rankOneDiag (Nat.succ_pos _) 10⟩
  refine ⟨⟨inferInstance, isMarchenkoPasturSchedule_add_two,
      isCompactNonnegProbMeasure_dirac le_rfl, zero_lt_one,
      fun k ↦ isStandardizedFourthMomentMatrix_rademacherMatrixSlice k (k + 2) (k + 2),
      fun _ ↦ aemeasurable_const, fun k ↦ indepFun_const_left _ _, hT_psd, hlsd⟩,
    hasUniformFourthMomentIntegrability_rademacherMatrixSlice id (fun k ↦ k + 2) (fun k ↦ k + 2),
    ?_⟩
  rw [generalizedMPBulkEdge_dirac_zero]
  refine not_tendstoInMeasure_of_ae_ge (show (0 : ℝ) < 10 by norm_num)
    (Eventually.of_forall fun k ↦ ?_)
  filter_upwards [ae_sampleCovariance_rademacherMatrixSlice_diag k (k + 2) (k + 2)
    (Nat.succ_pos _) ⟨0, Nat.succ_pos _⟩] with ω hdiag
  have hchar : (Matrix.anisotropicSampleCovariance (rankOneDiag (k + 2) 10)
      (rademacherMatrixSlice k (k + 2) (k + 2) ω)).charpoly =
      (Polynomial.X - Polynomial.C (10 : ℝ)) * Polynomial.X ^ (k + 2 - 1) := by
    rw [anisotropicSampleCovariance_rankOneDiag (Nat.succ_pos _) (by norm_num), hdiag, mul_one,
      charpoly_rankOneDiag (Nat.succ_pos _) 10]
  have hev : (Matrix.isHermitian_anisotropicSampleCovariance (rankOneDiag (k + 2) 10)
      (rademacherMatrixSlice k (k + 2) (k + 2) ω)).nthEigenvalue 0 = 10 :=
    nthEigenvalue_zero_of_charpoly_rankOne (Nat.succ_pos _) _ (by norm_num) hchar
  change 10 ≤ dist
    ((Matrix.isHermitian_anisotropicSampleCovariance (rankOneDiag (k + 2) 10) _).nthEigenvalue 0) 0
  rw [hev, Real.dist_eq, sub_zero, abs_of_nonneg (by norm_num)]

end StandardAxiomsWitnesses

end ProbabilityTheory
