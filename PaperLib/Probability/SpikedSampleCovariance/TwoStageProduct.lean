module

public import PaperLib.Probability.SpikedSampleCovariance.AsymptoticLimits
public import PaperLib.Probability.SpikedSampleCovariance.ProductEnsembles

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Two-Stage Split-Sample Spiked Covariance Products and Deterministic Product Embeddings

This module connects the deterministic anisotropic and spiked sample covariance theory of
`AsymptoticLimits` with the independent random positive-semidefinite product theory of
`ProductEnsembles`, and establishes the two-stage split-sample Product-PCA (PPCA) composition
theorems (Hung–Huang, 2024, Section 2.1 and Appendix A):

1. **Under standard Lean axioms, deterministic embeddings into independent PSD products**
   (unmarked):
   every `IsAnisotropicPopulation` embeds into `IsIndependentPSDProduct`, and every
   `IsSpikedPopulation` paired with uniformly fourth-moment integrable arrays embeds into
   `IsSpikedIndependentPSDProduct` at bulk ceiling `bMax = upperSupportEdge H`, witnessed
   concretely on `RademacherArraySpace`.
2. **standard Lean axioms Stage-1 squaring bridge and two-stage split-sample predicate**
   (unmarked):
   every `IsSpikedPopulation A α H` has strictly positive spikes `0 < α i` and squares cleanly
   to `IsSpikedPopulation (fun k ↦ A k ^ 2) (fun i ↦ α i ^ 2) (H.map (· ^ 2))`; the Stage-1
   auxiliary matrix `stage1AuxMatrix A Z = A * S(Z₁) * A` coincides with
   `Matrix.anisotropicSampleCovariance (A ^ 2) (splitFirstHalf Z)` for positive-semidefinite `A`;
   and `IsTwoStageSplitSpiked` packages the full `p k × (2 * m k)` split-sample ensemble (with
   uniform fourth-moment integrability) together with positive and negative witnesses.
3. **Standard `@[megatheorem_corollary]` two-stage composition theorems**:
   Stage-2 `IsIndependentPSDProduct` validity, global limiting spectral distribution convergence
   `F^{W_{2, k}} → F_{c₁, F_{c₁, sq_* H}}` in probability, Stage-1-supercritical specialization to
   rank-`r` `IsSpikedIndependentPSDProduct`, mixed-cutoff supercritical outlier detachment to
   `(ψ_{c₁, sq_* H}(α i ^ 2) / α i) ^ 2` (and square-root singular-value limit
   `ψ_{c₁, sq_* H}(α i ^ 2) / α i`), subcritical/critical sticking and top non-spiked bulk-edge
   convergence to `b_{c₁, F_{c₁, sq_* H}}` (and its square root), plus concrete Rademacher
   evaluations (`4096 / 225` and `64 / 15`).

## Main declarations

- `ProbabilityTheory.IsAnisotropicPopulation.isIndependentPSDProduct`,
  `ProbabilityTheory.IsSpikedPopulation.isSpikedIndependentPSDProduct`,
  `ProbabilityTheory.isSpikedIndependentPSDProduct_canonicalSpikedDiag`: proved in Lean with
  standard axioms, deterministic
  embeddings into independent PSD product ensembles.
- `ProbabilityTheory.IsSpikedPopulation.spike_pos`, `ProbabilityTheory.IsSpikedPopulation.sq`,
  `ProbabilityTheory.stage1AuxMatrix`, `ProbabilityTheory.twoStageProductMatrix`,
  `ProbabilityTheory.IsTwoStageSplitSpiked`,
  `ProbabilityTheory.isTwoStageSplitSpiked_canonicalRademacher`,
  `ProbabilityTheory.not_isTwoStageSplitSpiked_zero`: proved under standard Lean axioms, Stage-1
  squaring bridge, two-stage
  matrix operators, split-sample predicate, and non-vacuity witnesses.
- `ProbabilityTheory.IsTwoStageSplitSpiked.isIndependentPSDProduct_stage2`,
  `ProbabilityTheory.IsTwoStageSplitSpiked.isSpikedIndependentPSDProduct_stage2_of_stage1Super`,
  `ProbabilityTheory.twoStage_hasLimitingSpectralDistributionInProb`,
  `ProbabilityTheory.twoStage_tendstoInMeasure_supercritical`,
  `ProbabilityTheory.twoStage_tendstoInMeasure_sqrt_supercritical`,
  `ProbabilityTheory.twoStage_tendstoInMeasure_subcritical`,
  `ProbabilityTheory.twoStage_tendstoInMeasure_sqrt_subcritical`,
  `ProbabilityTheory.twoStage_tendstoInMeasure_bulk`,
  `ProbabilityTheory.twoStage_tendstoInMeasure_sqrt_bulk`: two-stage split-sample spectral and
  phase-transition theorems.
- `ProbabilityTheory.rademacher_canonicalTwoStage_hasLimitingSpectralDistributionInProb`,
  `ProbabilityTheory.rademacher_canonicalTwoStage_tendstoInMeasure_topEigenvalue`,
  `ProbabilityTheory.rademacher_canonicalTwoStage_tendstoInMeasure_sqrt_topEigenvalue`,
  `ProbabilityTheory.rademacher_canonicalTwoStage_tendstoInMeasure_bulk`: concrete canonical
  Rademacher two-stage evaluations.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix MatrixOrder

namespace ProbabilityTheory

/-! ### Under standard Lean axioms, deterministic embeddings into independent PSD products -/

section DeterministicEmbeddings

/-- Every anisotropic deterministic population covariance sequence `A` paired with a
Marchenko–Pastur schedule and standardized fourth-moment arrays `Z` satisfies
`IsIndependentPSDProduct`. -/
theorem IsAnisotropicPopulation.isIndependentPSDProduct
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} {H : Measure ℝ}
    (hA : IsAnisotropicPopulation A H)
    (hS : IsMarchenkoPasturSchedule p n c) (hM₄ : 0 < M₄)
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) :
    IsIndependentPSDProduct P (fun k _ ↦ A k) Z c H M₄ := by
  have hH := hA.isCompactNonnegProbMeasure
  have := hH.isProbabilityMeasure
  obtain ⟨hpsd, hspec⟩ := hA.exists_posSemidef_tendsto_spectralMeasure
  have hlsd : HasLimitingSpectralDistributionInProb P
      (A := fun k (_ : Ω) ↦ A k) (fun k _ ↦ (hpsd k).isHermitian) H :=
    hasLimitingSpectralDistributionInProb_of_tendsto_const P
      (fun k ↦ (hpsd k).isHermitian) hH.isProbabilityMeasure fun x hx ↦
        ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hspec
          ((Measure.continuousAt_cdf_iff H x).2 hx)
  exact isIndependentPSDProduct_iff .. |>.mpr ⟨inferInstance, hS, hH, hM₄, hZ,
    fun _ ↦ aemeasurable_const, fun k ↦ indepFun_const_left (A k) (Z k),
    fun k _ ↦ hpsd k, hlsd⟩

/-- Every generalized spiked deterministic population covariance sequence `A` paired with a
Marchenko–Pastur schedule and uniformly fourth-moment integrable standardized arrays `Z` satisfies
`IsSpikedIndependentPSDProduct` with bulk ceiling `bMax = upperSupportEdge H`. -/
theorem IsSpikedPopulation.isSpikedIndependentPSDProduct
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} {r : ℕ} {α : Fin r → ℝ} {H : Measure ℝ}
    (hA : IsSpikedPopulation A α H)
    (hS : IsMarchenkoPasturSchedule p n c) (hM₄ : 0 < M₄)
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    (hUI : HasUniformFourthMomentIntegrability Z P) :
    IsSpikedIndependentPSDProduct P (fun k _ ↦ A k) Z c H M₄ α (upperSupportEdge H) := by
  have hH := hA.isCompactNonnegProbMeasure
  have := hH.isProbabilityMeasure
  have hvalid := hA.isAnisotropicPopulation.isIndependentPSDProduct hS hM₄ hZ
  obtain ⟨hpsd, hspec, htop, hbulk⟩ := hA.exists_posSemidef_spiked
  have hlsd : HasLimitingSpectralDistributionInProb P
      (A := fun k (_ : Ω) ↦ A k) (fun k _ ↦ (hpsd k).isHermitian) H :=
    hasLimitingSpectralDistributionInProb_of_tendsto_const P
      (fun k ↦ (hpsd k).isHermitian) hH.isProbabilityMeasure fun x hx ↦
        ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hspec
          ((Measure.continuousAt_cdf_iff H x).2 hx)
  rw [isSpikedIndependentPSDProduct_iff]
  refine ⟨hvalid, hUI, le_rfl, hA.antitone_spike, hA.upperSupportEdge_lt_spike,
    fun k _ ↦ hpsd k, hlsd, fun i ↦ ?_, fun ε hε ↦ ?_⟩
  · rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine tendsto_const_nhds.congr' (htop.mono fun k ⟨_, hsp⟩ ↦ ?_)
    have hempty : {ω : Ω | ε ≤ dist ((hpsd k).isHermitian.nthEigenvalue i.val) (α i)} = ∅ := by
      ext _; simp [hsp i, not_le_of_gt hε]
    dsimp only; rw [hempty, measure_empty]
  · refine tendsto_const_nhds.congr' ((Metric.tendsto_nhds.mp hbulk ε hε).mono fun k hk ↦ ?_)
    rw [Real.dist_eq] at hk
    have hle : (hpsd k).isHermitian.nthEigenvalue r ≤ upperSupportEdge H + ε := by
      linarith [le_abs_self ((hpsd k).isHermitian.nthEigenvalue r - upperSupportEdge H)]
    have hempty :
        {ω : Ω | upperSupportEdge H + ε < (hpsd k).isHermitian.nthEigenvalue r} = ∅ := by
      ext _; simp [not_lt_of_ge hle]
    dsimp only; rw [hempty, measure_empty]

/-- Positive witness on `RademacherArraySpace`: the canonical rank-one spiked diagonal covariance
sequence embeds into `IsSpikedIndependentPSDProduct` with spike `4` and bulk ceiling `1`. -/
theorem isSpikedIndependentPSDProduct_canonicalSpikedDiag :
    IsSpikedIndependentPSDProduct rademacherArrayMeasure
      (p := fun k ↦ k + 2) (n := fun k ↦ k + 2)
      (fun k _ ↦ Matrix.diagonal (canonicalSpikedDiagVec k))
      (fun k ↦ rademacherMatrixSlice k (k + 2) (k + 2))
      1 (Measure.dirac 1) 1 (fun _ : Fin 1 ↦ (4 : ℝ)) 1 := by
  simpa only [upperSupportEdge_dirac] using
    isSpikedPopulation_canonicalSpikedDiag.isSpikedIndependentPSDProduct
      isMarchenkoPasturSchedule_add_two zero_lt_one
      (fun k ↦ isStandardizedFourthMomentMatrix_rademacherMatrixSlice k (k + 2) (k + 2))
      (hasUniformFourthMomentIntegrability_rademacherMatrixSlice
        (fun k ↦ k) (fun k ↦ k + 2) (fun k ↦ k + 2))

end DeterministicEmbeddings

/-! ### standard Lean axioms Stage-1 squaring bridge and two-stage split-sample predicate -/

section Stage1SquaringAndTwoStagePredicate

/-- Every spike eigenvalue of a generalized spiked population is strictly positive
(`0 ≤ upperSupportEdge H < α i`). -/
theorem IsSpikedPopulation.spike_pos {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} {r : ℕ} {α : Fin r → ℝ} {H : Measure ℝ}
    (hA : IsSpikedPopulation A α H) (i : Fin r) : 0 < α i :=
  lt_of_le_of_lt hA.isCompactNonnegProbMeasure.upperSupportEdge_nonneg
    (hA.upperSupportEdge_lt_spike i)

private theorem spectralMeasure_sq_of_posSemidef {q : Type*} [Fintype q] [DecidableEq q]
    [Nonempty q] {A : Matrix q q ℝ} (hA : A.PosSemidef) :
    (A ^ 2).spectralMeasure (hA.pow 2).isHermitian =
      (A.spectralMeasure hA.isHermitian).map (fun t : ℝ ↦ t ^ 2) := by
  rw [Matrix.spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀,
    Matrix.spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀,
    TauCeti.Probability.map_empiricalMeasureOfFintype (continuous_pow 2).measurable]
  congr 1; funext j
  have hsq := hA.nthEigenvalue_sq j.val
  rwa [(hA.isHermitian.pow 2).nthEigenvalue_of_lt j.isLt,
    hA.isHermitian.nthEigenvalue_of_lt j.isLt] at hsq

/-- **standard Lean axioms Stage-1 Squaring Bridge**: squaring every matrix `A k` and spike `α
i` of a
generalized spiked population yields a generalized spiked population with squared bulk law
`Measure.map (fun t : ℝ ↦ t ^ 2) H`. -/
theorem IsSpikedPopulation.sq {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} {r : ℕ} {α : Fin r → ℝ} {H : Measure ℝ}
    (hA : IsSpikedPopulation A α H) :
    IsSpikedPopulation (fun k ↦ A k ^ 2) (fun i ↦ α i ^ 2)
      (Measure.map (fun t : ℝ ↦ t ^ 2) H) := by
  have hH := hA.isCompactNonnegProbMeasure
  have hH₂ := hH.map_sq
  obtain ⟨hpsd, hspec, htop, hbulk⟩ := hA.exists_posSemidef_spiked
  have hanti : Antitone (fun i : Fin r ↦ α i ^ 2) := fun _ i₂ hij ↦
    pow_le_pow_left₀ (hA.spike_pos i₂).le (hA.antitone_spike hij) 2
  have hgt : ∀ i : Fin r, upperSupportEdge (Measure.map (fun t : ℝ ↦ t ^ 2) H) < α i ^ 2 :=
    fun i ↦ by
      rw [hH.upperSupportEdge_map_sq]
      exact pow_lt_pow_left₀ (hA.upperSupportEdge_lt_spike i) hH.upperSupportEdge_nonneg two_ne_zero
  have hmap_lim : Tendsto
      (fun k ↦ (A k ^ 2).spectralMeasure ((hpsd k).pow 2).isHermitian)
      atTop (𝓝 ⟨Measure.map (fun t : ℝ ↦ t ^ 2) H, hH₂.isProbabilityMeasure⟩) := by
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _
      ⟨H, hH.isProbabilityMeasure⟩ hspec (continuous_pow 2)
    have htarget :
        ProbabilityMeasure.map (⟨H, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)
            (fun t : ℝ ↦ t ^ 2) =
          ⟨Measure.map (fun t : ℝ ↦ t ^ 2) H, hH₂.isProbabilityMeasure⟩ :=
      ProbabilityMeasure.toMeasure_injective <|
        ProbabilityMeasure.toMeasure_map (⟨H, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)
    rw [htarget] at h1
    exact h1.congr fun k ↦ (spectralMeasure_sq_of_posSemidef (hpsd k)).symm
  rw [isSpikedPopulation_iff]
  refine ⟨hH₂, hanti, hgt, fun k ↦ (hpsd k).pow 2, hmap_lim, ?_, ?_⟩
  · filter_upwards [htop] with k ⟨hr_lt, hsp⟩
    exact ⟨hr_lt, fun i ↦ by rw [(hpsd k).nthEigenvalue_sq i.val, hsp i]⟩
  · rw [hH.upperSupportEdge_map_sq]
    exact (hbulk.pow 2).congr fun k ↦ ((hpsd k).nthEigenvalue_sq r).symm

/-- Stage-1 auxiliary matrix `W₁(A, Z) = A * S(Z₁) * A` formed from a population covariance matrix
`A` and the first half of the columns `splitFirstHalf Z`. -/
noncomputable def stage1AuxMatrix {p n : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  A * Matrix.sampleCovariance (splitFirstHalf Z) * A

/-- Definitional formula for `stage1AuxMatrix`. -/
theorem stage1AuxMatrix_def {p n : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    stage1AuxMatrix A Z = A * Matrix.sampleCovariance (splitFirstHalf Z) * A := by rfl

/-- For positive-semidefinite `A`, `stage1AuxMatrix A Z` coincides with the anisotropic sample
covariance `Matrix.anisotropicSampleCovariance (A ^ 2) (splitFirstHalf Z)`. -/
theorem stage1AuxMatrix_eq_anisotropicSampleCovariance_sq {p n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (Z : Matrix (Fin p) (Fin n) ℝ) :
    stage1AuxMatrix A Z = Matrix.anisotropicSampleCovariance (A ^ 2) (splitFirstHalf Z) := by
  have hsqrt : CFC.sqrt (A ^ 2) = A := by
    rw [CFC.sqrt_eq_iff (A ^ 2) A (hA.pow 2).nonneg hA.nonneg, sq]
  rw [stage1AuxMatrix_def, Matrix.anisotropicSampleCovariance_def, hsqrt]

/-- For positive-semidefinite `A`, `stage1AuxMatrix A Z` is positive semidefinite. -/
theorem posSemidef_stage1AuxMatrix {p n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (Z : Matrix (Fin p) (Fin n) ℝ) :
    (stage1AuxMatrix A Z).PosSemidef := by
  rw [stage1AuxMatrix_eq_anisotropicSampleCovariance_sq hA]
  exact Matrix.posSemidef_anisotropicSampleCovariance (A ^ 2) (splitFirstHalf Z)

/-- Two-stage split-sample product covariance matrix
`W₂(A, Z) = W₁(A, Z)^{1/2} S(Z₂) W₁(A, Z)^{1/2}`. -/
noncomputable def twoStageProductMatrix {p n : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.anisotropicSampleCovariance (stage1AuxMatrix A Z) (splitSecondHalf Z)

/-- Definitional formula for `twoStageProductMatrix`. -/
theorem twoStageProductMatrix_def {p n : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    twoStageProductMatrix A Z =
      Matrix.anisotropicSampleCovariance (stage1AuxMatrix A Z) (splitSecondHalf Z) := by rfl

/-- `twoStageProductMatrix A Z` is positive semidefinite. -/
theorem posSemidef_twoStageProductMatrix {p n : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    (twoStageProductMatrix A Z).PosSemidef :=
  Matrix.posSemidef_anisotropicSampleCovariance (stage1AuxMatrix A Z) (splitSecondHalf Z)

/-- `twoStageProductMatrix A Z` is Hermitian. -/
theorem isHermitian_twoStageProductMatrix {p n : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    (twoStageProductMatrix A Z).IsHermitian :=
  Matrix.isHermitian_anisotropicSampleCovariance (stage1AuxMatrix A Z) (splitSecondHalf Z)

/-- Predicate asserting that `(A, Z)` on `(Ω, P)` is a two-stage split-sample spiked covariance
ensemble with half-sample Marchenko–Pastur schedule `(p, m, c₁)`, generalized spiked population
`IsSpikedPopulation A α H`, uniform fourth-moment bound `M₄ > 0`, and uniformly fourth-moment
integrable full `p k × (2 * m k)` standardized arrays `Z k`. -/
def IsTwoStageSplitSpiked {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p m : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    (A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (2 * m k)) ℝ)
    (c₁ : ℝ) (H : Measure ℝ) (M₄ : ℝ) {r : ℕ} (α : Fin r → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ IsMarchenkoPasturSchedule p m c₁ ∧ IsSpikedPopulation A α H ∧
    0 < M₄ ∧ (∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) ∧
    HasUniformFourthMomentIntegrability Z P

/-- Definitional equivalence characterizing `IsTwoStageSplitSpiked`. -/
@[simp, grind =]
theorem isTwoStageSplitSpiked_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p m : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    (A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (2 * m k)) ℝ)
    (c₁ : ℝ) (H : Measure ℝ) (M₄ : ℝ) {r : ℕ} (α : Fin r → ℝ) :
    IsTwoStageSplitSpiked P A Z c₁ H M₄ α ↔
      IsProbabilityMeasure P ∧ IsMarchenkoPasturSchedule p m c₁ ∧ IsSpikedPopulation A α H ∧
        0 < M₄ ∧ (∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) ∧
        HasUniformFourthMomentIntegrability Z P := Iff.rfl

section TwoStageProjections

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {p m : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
  {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (2 * m k)) ℝ}
  {c₁ : ℝ} {H : Measure ℝ} {M₄ : ℝ} {r : ℕ} {α : Fin r → ℝ}

/-- The ambient measure `P` of a two-stage split-sample ensemble is a probability measure. -/
theorem IsTwoStageSplitSpiked.isProbabilityMeasure
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α) : IsProbabilityMeasure P := hQ.1

/-- The half-sample dimensions `(p, m)` satisfy `IsMarchenkoPasturSchedule p m c₁`. -/
theorem IsTwoStageSplitSpiked.isMarchenkoPasturSchedule
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α) : IsMarchenkoPasturSchedule p m c₁ := hQ.2.1

/-- The population covariance sequence satisfies `IsSpikedPopulation A α H`. -/
theorem IsTwoStageSplitSpiked.isSpikedPopulation
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α) : IsSpikedPopulation A α H := hQ.2.2.1

/-- The uniform fourth-moment bound `M₄` is strictly positive. -/
theorem IsTwoStageSplitSpiked.fourthMomentBound_pos
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α) : 0 < M₄ := hQ.2.2.2.1

/-- Every full-sample array `Z k` is a standardized fourth-moment matrix with bound `M₄`. -/
theorem IsTwoStageSplitSpiked.isStandardizedFourthMomentMatrix
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α) (k : ℕ) :
    IsStandardizedFourthMomentMatrix (Z k) P M₄ := hQ.2.2.2.2.1 k

/-- The full-sample arrays `Z` satisfy uniform fourth-moment integrability under `P`. -/
theorem IsTwoStageSplitSpiked.hasUniformFourthMomentIntegrability
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α) :
    HasUniformFourthMomentIntegrability Z P := hQ.2.2.2.2.2

/-- The limiting population bulk law `H` is compactly supported on `[0, ∞)`. -/
theorem IsTwoStageSplitSpiked.isCompactNonnegProbMeasure
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α) : IsCompactNonnegProbMeasure H :=
  hQ.isSpikedPopulation.isCompactNonnegProbMeasure

/-- Every population spike eigenvalue `α i` is strictly positive. -/
theorem IsTwoStageSplitSpiked.spike_pos
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α) (i : Fin r) : 0 < α i :=
  hQ.isSpikedPopulation.spike_pos i

/-- The squared population covariance sequence `(A k ^ 2, α i ^ 2, H.map (· ^ 2))` satisfies
`IsSpikedPopulation`. -/
theorem IsTwoStageSplitSpiked.isSpikedPopulation_sq
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α) :
    IsSpikedPopulation (fun k ↦ A k ^ 2) (fun i ↦ α i ^ 2)
      (Measure.map (fun t : ℝ ↦ t ^ 2) H) :=
  hQ.isSpikedPopulation.sq

end TwoStageProjections

/-- Positive witness for `IsTwoStageSplitSpiked` on `RademacherArraySpace`: canonical rank-one
spiked diagonal covariance (`α₀ = 4`, `H = Measure.dirac 1`, `c₁ = 1`, `M₄ = 1`) with i.i.d.
Rademacher full-sample arrays of width `2 * (k + 2)`. -/
theorem isTwoStageSplitSpiked_canonicalRademacher :
    IsTwoStageSplitSpiked rademacherArrayMeasure
      (p := fun k ↦ k + 2) (m := fun k ↦ k + 2)
      (fun k ↦ Matrix.diagonal (canonicalSpikedDiagVec k))
      (fun k ↦ rademacherMatrixSlice k (k + 2) (2 * (k + 2)))
      1 (Measure.dirac 1) 1 (fun _ : Fin 1 ↦ (4 : ℝ)) :=
  ⟨inferInstance, isMarchenkoPasturSchedule_add_two, isSpikedPopulation_canonicalSpikedDiag,
    zero_lt_one,
    fun k ↦ isStandardizedFourthMomentMatrix_rademacherMatrixSlice k (k + 2) (2 * (k + 2)),
    hasUniformFourthMomentIntegrability_rademacherMatrixSlice
      (fun k ↦ k) (fun k ↦ k + 2) (fun k ↦ 2 * (k + 2))⟩

/-- Negative witness for `IsTwoStageSplitSpiked`: zero fourth-moment bound `M₄ = 0` fails
`IsTwoStageSplitSpiked`. -/
theorem not_isTwoStageSplitSpiked_zero :
    ¬ IsTwoStageSplitSpiked rademacherArrayMeasure
      (p := fun k ↦ k + 2) (m := fun k ↦ k + 2)
      (fun k ↦ (0 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ))
      (fun k _ ↦ (0 : Matrix (Fin (k + 2)) (Fin (2 * (k + 2))) ℝ))
      1 (Measure.dirac 1) 0 (fun _ : Fin 1 ↦ (4 : ℝ)) :=
  fun h ↦ lt_irrefl 0 h.fourthMomentBound_pos

end Stage1SquaringAndTwoStagePredicate

/-! ### Standard `@[megatheorem_corollary]` two-stage split-sample PPCA theorems -/

section TwoStageCompositionCorollaries

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {p m : ℕ → ℕ}
  {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (2 * m k)) ℝ}
  {c₁ : ℝ} {H : Measure ℝ} {M₄ : ℝ} {r : ℕ} {α : Fin r → ℝ}

private theorem isMarchenkoPasturSchedule_two_mul_div_two
    (hS : IsMarchenkoPasturSchedule p m c₁) :
    IsMarchenkoPasturSchedule p (fun k ↦ (2 * m k) / 2) c₁ := by
  have heq : (fun k ↦ (2 * m k) / 2) = m := funext fun k ↦ by omega
  rwa [heq]

private theorem isMarchenkoPasturSchedule_two_mul_sub_div_two
    (hS : IsMarchenkoPasturSchedule p m c₁) :
    IsMarchenkoPasturSchedule p (fun k ↦ 2 * m k - (2 * m k) / 2) c₁ := by
  have heq : (fun k ↦ 2 * m k - (2 * m k) / 2) = m := funext fun k ↦ by omega
  rwa [heq]

private theorem antitone_gt_iff_val_lt {r : ℕ} {f : Fin r → ℝ} (hf : Antitone f) (θ : ℝ) :
    (Finset.univ.filter fun j : Fin r ↦ θ < f j).card ≤ r ∧
      ∀ j : Fin r, (θ < f j ↔ j.val < (Finset.univ.filter fun q : Fin r ↦ θ < f q).card) := by
  set s : ℕ := (Finset.univ.filter fun j : Fin r ↦ θ < f j).card
  have hs_le : s ≤ r := (Finset.card_le_univ _).trans_eq (Fintype.card_fin r)
  refine ⟨hs_le, fun j ↦ ⟨fun hj_gt ↦ ?_, fun hj_lt ↦ ?_⟩⟩
  · have hsub : Finset.Iic j ⊆ Finset.univ.filter (fun k : Fin r ↦ θ < f k) := fun k hk ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_gt.trans_le (hf (Finset.mem_Iic.mp hk))⟩
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard; omega
  · by_contra! hj_le
    have hsub : Finset.univ.filter (fun k : Fin r ↦ θ < f k) ⊆ Finset.Iio j := by
      intro k hk
      have hfk : θ < f k := (Finset.mem_filter.mp hk).2
      rw [Finset.mem_Iio]
      by_contra! hjk
      linarith [hf hjk]
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard; omega

private noncomputable def stage1SuperCount (c₁ : ℝ) (H : Measure ℝ) {r : ℕ} (α : Fin r → ℝ) : ℕ :=
  (Finset.univ.filter fun j : Fin r ↦
    silversteinSpikeThreshold c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H) < α j ^ 2).card

private theorem tendstoInMeasure_sqrt_twoStage_of_sq
    {j : ℕ} {v : ℝ} (hv : 0 ≤ v)
    (hlim : TendstoInMeasure P
      (fun k ω ↦ (isHermitian_twoStageProductMatrix (A k) (Z k ω)).nthEigenvalue j)
      atTop (fun _ ↦ v ^ 2)) :
    TendstoInMeasure P
      (fun k ω ↦ Real.sqrt ((isHermitian_twoStageProductMatrix (A k) (Z k ω)).nthEigenvalue j))
      atTop (fun _ ↦ v) := by
  have hsqrt := tendstoInMeasure_sqrt_of_nonneg
    (fun k ↦ ae_of_all _ fun ω ↦
      (posSemidef_twoStageProductMatrix (A k) (Z k ω)).nthEigenvalue_nonneg j)
    (ae_of_all _ fun _ ↦ sq_nonneg v) hlim
  rwa [Real.sqrt_sq hv] at hsqrt

variable [∀ k, Nonempty (Fin (p k))]

private theorem tendstoInMeasure_sqrt_twoStage_bulkEdge
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α) {j : ℕ}
    (hlim : TendstoInMeasure P
      (fun k ω ↦ (isHermitian_twoStageProductMatrix (A k) (Z k ω)).nthEigenvalue j)
      atTop (fun _ ↦ generalizedMPBulkEdge c₁
        (generalizedMarchenkoPasturMeasure c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H)))) :
    TendstoInMeasure P
      (fun k ω ↦ Real.sqrt ((isHermitian_twoStageProductMatrix (A k) (Z k ω)).nthEigenvalue j))
      atTop (fun _ ↦ Real.sqrt (generalizedMPBulkEdge c₁
        (generalizedMarchenkoPasturMeasure c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H)))) := by
  have hc₁ := hQ.isMarchenkoPasturSchedule.aspectRatio_pos
  have hF₁ := isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hc₁
    hQ.isCompactNonnegProbMeasure.map_sq
  exact tendstoInMeasure_sqrt_of_nonneg
    (fun k ↦ ae_of_all _ fun ω ↦
      (posSemidef_twoStageProductMatrix (A k) (Z k ω)).nthEigenvalue_nonneg j)
    (ae_of_all _ fun _ ↦ generalizedMPBulkEdge_nonneg hF₁ hc₁.le) hlim

private theorem isSpikedIndependentPSDProduct_stage1
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α) :
    IsSpikedIndependentPSDProduct P
      (fun k _ ↦ A k ^ 2)
      (fun k ω ↦ splitFirstHalf (Z k ω))
      c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H) M₄
      (fun i : Fin r ↦ α i ^ 2)
      (upperSupportEdge (Measure.map (fun t : ℝ ↦ t ^ 2) H)) := by
  have := hQ.isProbabilityMeasure
  exact hQ.isSpikedPopulation_sq.isSpikedIndependentPSDProduct
    (isMarchenkoPasturSchedule_two_mul_div_two hQ.isMarchenkoPasturSchedule)
    hQ.fourthMomentBound_pos
    (fun k ↦ isStandardizedFourthMomentMatrix_splitFirstHalf
      (hQ.isStandardizedFourthMomentMatrix k))
    (hasUniformFourthMomentIntegrability_splitFirstHalf
      hQ.hasUniformFourthMomentIntegrability)

/-- **Stage-2 Product Validity**: for every two-stage split-sample spiked ensemble, the pair
`(stage1AuxMatrix (A k) (Z k ω), splitSecondHalf (Z k ω))` satisfies `IsIndependentPSDProduct`
with limiting Stage-1 spectral law `generalizedMarchenkoPasturMeasure c₁ (H.map (· ^ 2))`. -/
theorem IsTwoStageSplitSpiked.isIndependentPSDProduct_stage2
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α) :
    IsIndependentPSDProduct P
      (fun k ω ↦ stage1AuxMatrix (A k) (Z k ω))
      (fun k ω ↦ splitSecondHalf (Z k ω))
      c₁ (generalizedMarchenkoPasturMeasure c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H)) M₄ := by
  have := hQ.isProbabilityMeasure
  have hS := hQ.isMarchenkoPasturSchedule
  have hS₁ := isMarchenkoPasturSchedule_two_mul_div_two hS
  have hS₂ := isMarchenkoPasturSchedule_two_mul_sub_div_two hS
  obtain ⟨hpsd, _, _, _⟩ := hQ.isSpikedPopulation.exists_posSemidef_spiked
  have hF₁ := isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure
    hS.aspectRatio_pos hQ.isCompactNonnegProbMeasure.map_sq
  have hmat : ∀ k ω, stage1AuxMatrix (A k) (Z k ω) =
      Matrix.anisotropicSampleCovariance (A k ^ 2) (splitFirstHalf (Z k ω)) :=
    fun k ω ↦ stage1AuxMatrix_eq_anisotropicSampleCovariance_sq (hpsd k) (Z k ω)
  have hlsd₁ := independentPSDProduct_hasLimitingSpectralDistributionInProb
    (hQ.isSpikedPopulation_sq.isAnisotropicPopulation.isIndependentPSDProduct
      hS₁ hQ.fourthMomentBound_pos
      (fun k ↦ isStandardizedFourthMomentMatrix_splitFirstHalf
        (hQ.isStandardizedFourthMomentMatrix k)))
  have hlsd₂ : HasLimitingSpectralDistributionInProb P
      (fun k ω ↦ (posSemidef_stage1AuxMatrix (hpsd k) (Z k ω)).isHermitian)
      (generalizedMarchenkoPasturMeasure c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H)) :=
    hlsd₁.congr fun k ↦ ae_of_all _ fun ω ↦ (hmat k ω).symm
  rw [isIndependentPSDProduct_iff]
  refine ⟨hQ.isProbabilityMeasure, hS₂, hF₁, hQ.fourthMomentBound_pos,
    fun k ↦ isStandardizedFourthMomentMatrix_splitSecondHalf
      (hQ.isStandardizedFourthMomentMatrix k),
    fun k ↦ ?_, fun k ↦ ?_,
    fun k ω ↦ posSemidef_stage1AuxMatrix (hpsd k) (Z k ω), hlsd₂⟩
  · rw [show (fun ω ↦ stage1AuxMatrix (A k) (Z k ω)) =
        fun ω ↦ Matrix.anisotropicSampleCovariance (A k ^ 2) (splitFirstHalf (Z k ω)) from
      funext (hmat k)]
    exact aemeasurable_stage1AuxMatrix (hQ.isStandardizedFourthMomentMatrix k)
      (Matrix.measurable_anisotropicSampleCovariance (A k ^ 2))
  · rw [show (fun ω ↦ stage1AuxMatrix (A k) (Z k ω)) =
        fun ω ↦ Matrix.anisotropicSampleCovariance (A k ^ 2) (splitFirstHalf (Z k ω)) from
      funext (hmat k)]
    exact indepFun_stage1AuxMatrix_secondHalf (hQ.isStandardizedFourthMomentMatrix k)
      (Matrix.measurable_anisotropicSampleCovariance (A k ^ 2))

/-- **Two-Stage Split-Sample Global Bulk ESD Law**: the empirical spectral distribution of
`twoStageProductMatrix (A k) (Z k ω)` converges weakly in probability to the iterated generalized
Marchenko–Pastur law `F_{c₁, F_{c₁, sq_* H}}`. -/
theorem twoStage_hasLimitingSpectralDistributionInProb
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α) :
    HasLimitingSpectralDistributionInProb P
      (fun k ω ↦ isHermitian_twoStageProductMatrix (A k) (Z k ω))
      (generalizedMarchenkoPasturMeasure c₁
        (generalizedMarchenkoPasturMeasure c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H))) :=
  independentPSDProduct_hasLimitingSpectralDistributionInProb hQ.isIndependentPSDProduct_stage2

@[megatheorem_corollary]
private theorem isSpikedIndependentPSDProduct_stage2_of_cutoff
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α) {s : ℕ} (hs_le : s ≤ r)
    (hsup₁ : ∀ j : Fin s,
      silversteinSpikeThreshold c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H) <
        α ⟨j.val, lt_of_lt_of_le j.isLt hs_le⟩ ^ 2)
    (hlim_s : TendstoInMeasure P
      (fun k ω ↦
        (Matrix.isHermitian_anisotropicSampleCovariance (A k ^ 2)
          (splitFirstHalf (Z k ω))).nthEigenvalue s)
      atTop
      (fun _ ↦ generalizedMPBulkEdge c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H))) :
    IsSpikedIndependentPSDProduct P
      (fun k ω ↦ stage1AuxMatrix (A k) (Z k ω))
      (fun k ω ↦ splitSecondHalf (Z k ω))
      c₁ (generalizedMarchenkoPasturMeasure c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H)) M₄
      (fun j : Fin s ↦ silversteinPsi c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H)
        (α ⟨j.val, lt_of_lt_of_le j.isLt hs_le⟩ ^ 2))
      (generalizedMPBulkEdge c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H)) := by
  have hvalid₂ := hQ.isIndependentPSDProduct_stage2
  have hc₁ := hQ.isMarchenkoPasturSchedule.aspectRatio_pos
  let H₂ := Measure.map (fun t : ℝ ↦ t ^ 2) H
  have hH₂ : IsCompactNonnegProbMeasure H₂ := hQ.isCompactNonnegProbMeasure.map_sq
  have hb₁_ge : upperSupportEdge (generalizedMarchenkoPasturMeasure c₁ H₂) ≤
      generalizedMPBulkEdge c₁ H₂ := upperSupportEdge_le_generalizedMPBulkEdge hH₂ hc₁
  have hanti : Antitone (fun j : Fin s ↦ silversteinPsi c₁ H₂
      (α ⟨j.val, lt_of_lt_of_le j.isLt hs_le⟩ ^ 2)) := by
    intro j₁ j₂ hj
    have hle₁ := hQ.isSpikedPopulation_sq.antitone_spike
      (show (⟨j₁.val, lt_of_lt_of_le j₁.isLt hs_le⟩ : Fin r) ≤
        ⟨j₂.val, lt_of_lt_of_le j₂.isLt hs_le⟩ from hj)
    rcases eq_or_lt_of_le hle₁ with heq | hlt
    · dsimp only at heq ⊢; rw [heq]
    · exact (strictMonoOn_silversteinPsi_Ioi_spikeThreshold hH₂ hc₁.le
        (hsup₁ j₂) (hsup₁ j₁) hlt).le
  have hgt_b₁ : ∀ j : Fin s, generalizedMPBulkEdge c₁ H₂ <
      silversteinPsi c₁ H₂ (α ⟨j.val, lt_of_lt_of_le j.isLt hs_le⟩ ^ 2) :=
    fun j ↦ generalizedMPBulkEdge_lt_silversteinPsi hH₂ hc₁.le (hsup₁ j)
  obtain ⟨hpsd, _, _, _⟩ := hQ.isSpikedPopulation.exists_posSemidef_spiked
  obtain ⟨hT₂, hlsd₂⟩ := hvalid₂.exists_posSemidef_lsd
  have heig_eq : ∀ k j ω, (hT₂ k ω).isHermitian.nthEigenvalue j =
      (Matrix.isHermitian_anisotropicSampleCovariance (A k ^ 2)
        (splitFirstHalf (Z k ω))).nthEigenvalue j := fun k j ω ↦
    Matrix.IsHermitian.nthEigenvalue_eq_of_charpoly_eq _ _
      (congrArg Matrix.charpoly (stage1AuxMatrix_eq_anisotropicSampleCovariance_sq (hpsd k) _)) j
  rw [isSpikedIndependentPSDProduct_iff]
  refine ⟨hvalid₂,
    hasUniformFourthMomentIntegrability_splitSecondHalf hQ.hasUniformFourthMomentIntegrability,
    hb₁_ge, hanti, hgt_b₁, hT₂, hlsd₂, fun j ↦ ?_, fun ε hε ↦ ?_⟩
  · exact TendstoInMeasure.congr
      (fun k ↦ Eventually.of_forall fun ω ↦ (heig_eq k j.val ω).symm)
      (Eventually.of_forall fun _ ↦ rfl)
      (spiked_independentPSDProduct_tendstoInMeasure_supercritical_le
        (isSpikedIndependentPSDProduct_stage1 hQ)
        (upperSupportEdge_le_silversteinSpikeThreshold hH₂ c₁)
        ⟨j.val, lt_of_lt_of_le j.isLt hs_le⟩ (hsup₁ j))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendstoInMeasure_iff_norm.mp hlim_s) ε hε)
      (fun _ ↦ bot_le) fun k ↦ measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, heig_eq k s ω] at hω ⊢
    linarith [le_abs_self
      ((Matrix.isHermitian_anisotropicSampleCovariance (A k ^ 2)
        (splitFirstHalf (Z k ω))).nthEigenvalue s - generalizedMPBulkEdge c₁ H₂)]

/-- **Stage-1-Supercritical Specialization**: when all `r` population spikes are Stage-1
supercritical (`silversteinSpikeThreshold c₁ (H.map (· ^ 2)) < α j ^ 2` for every `j : Fin r`),
the Stage-2 pair `(stage1AuxMatrix (A k) (Z k ω), splitSecondHalf (Z k ω))` directly satisfies
`IsSpikedIndependentPSDProduct` at fixed rank `r` with spike profile
`j ↦ silversteinPsi c₁ (H.map (· ^ 2)) (α j ^ 2)` and bulk ceiling
`generalizedMPBulkEdge c₁ (H.map (· ^ 2))`. -/
@[megatheorem_corollary]
theorem IsTwoStageSplitSpiked.isSpikedIndependentPSDProduct_stage2_of_stage1Super
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α)
    (hsup₁ : ∀ j : Fin r,
      silversteinSpikeThreshold c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H) < α j ^ 2) :
    IsSpikedIndependentPSDProduct P
      (fun k ω ↦ stage1AuxMatrix (A k) (Z k ω))
      (fun k ω ↦ splitSecondHalf (Z k ω))
      c₁ (generalizedMarchenkoPasturMeasure c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H)) M₄
      (fun j : Fin r ↦
        silversteinPsi c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H) (α j ^ 2))
      (generalizedMPBulkEdge c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H)) :=
  isSpikedIndependentPSDProduct_stage2_of_cutoff hQ le_rfl hsup₁
    (spiked_independentPSDProduct_tendstoInMeasure_bulk
      (isSpikedIndependentPSDProduct_stage1 hQ)
      (upperSupportEdge_le_silversteinSpikeThreshold hQ.isCompactNonnegProbMeasure.map_sq c₁))

@[megatheorem_corollary]
private theorem isSpikedIndependentPSDProduct_stage2_stage1SuperCount
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α) :
    ∃ hs_le : stage1SuperCount c₁ H α ≤ r,
      (∀ j : Fin r,
        (silversteinSpikeThreshold c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H) < α j ^ 2 ↔
          j.val < stage1SuperCount c₁ H α)) ∧
      IsSpikedIndependentPSDProduct P
        (fun k ω ↦ stage1AuxMatrix (A k) (Z k ω))
        (fun k ω ↦ splitSecondHalf (Z k ω))
        c₁ (generalizedMarchenkoPasturMeasure c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H)) M₄
        (fun j : Fin (stage1SuperCount c₁ H α) ↦
          silversteinPsi c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H)
            (α ⟨j.val, lt_of_lt_of_le j.isLt hs_le⟩ ^ 2))
        (generalizedMPBulkEdge c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H)) := by
  obtain ⟨hs_le, hs_iff⟩ := antitone_gt_iff_val_lt hQ.isSpikedPopulation_sq.antitone_spike
    (silversteinSpikeThreshold c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H))
  change stage1SuperCount c₁ H α ≤ r at hs_le
  change ∀ j : Fin r,
    (silversteinSpikeThreshold c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H) < α j ^ 2 ↔
      j.val < stage1SuperCount c₁ H α) at hs_iff
  have hsup₁_s : ∀ j : Fin (stage1SuperCount c₁ H α),
      silversteinSpikeThreshold c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H) <
        α ⟨j.val, lt_of_lt_of_le j.isLt hs_le⟩ ^ 2 :=
    fun j ↦ (hs_iff ⟨j.val, lt_of_lt_of_le j.isLt hs_le⟩).mpr j.isLt
  have hstage1 := isSpikedIndependentPSDProduct_stage1 hQ
  have hb₁_le :=
    upperSupportEdge_le_silversteinSpikeThreshold hQ.isCompactNonnegProbMeasure.map_sq c₁
  have hlim_s : TendstoInMeasure P
      (fun k ω ↦
        (Matrix.isHermitian_anisotropicSampleCovariance (A k ^ 2)
          (splitFirstHalf (Z k ω))).nthEigenvalue (stage1SuperCount c₁ H α))
      atTop (fun _ ↦ generalizedMPBulkEdge c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H)) := by
    rcases lt_or_eq_of_le hs_le with hs_lt | hs_eq
    · refine spiked_independentPSDProduct_tendstoInMeasure_subcritical
        hstage1 hb₁_le ⟨stage1SuperCount c₁ H α, hs_lt⟩ ?_
      by_contra! hgt
      exact Nat.lt_irrefl _ ((hs_iff ⟨stage1SuperCount c₁ H α, hs_lt⟩).mp hgt)
    · rw [hs_eq]
      exact spiked_independentPSDProduct_tendstoInMeasure_bulk hstage1 hb₁_le
  exact ⟨hs_le, hs_iff, isSpikedIndependentPSDProduct_stage2_of_cutoff hQ hs_le hsup₁_s hlim_s⟩

@[megatheorem_corollary]
private theorem twoStage_tendstoInMeasure_ge_stage1SuperCount
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α) {j : ℕ}
    (hj : stage1SuperCount c₁ H α ≤ j) :
    TendstoInMeasure P
      (fun k ω ↦ (isHermitian_twoStageProductMatrix (A k) (Z k ω)).nthEigenvalue j)
      atTop
      (fun _ ↦ generalizedMPBulkEdge c₁
        (generalizedMarchenkoPasturMeasure c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H))) := by
  obtain ⟨_, _, hspiked₂⟩ := isSpikedIndependentPSDProduct_stage2_stage1SuperCount hQ
  let H₂ := Measure.map (fun t : ℝ ↦ t ^ 2) H
  let F₁ := generalizedMarchenkoPasturMeasure c₁ H₂
  have hc₁ := hQ.isMarchenkoPasturSchedule.aspectRatio_pos
  have hH₂ : IsCompactNonnegProbMeasure H₂ := hQ.isCompactNonnegProbMeasure.map_sq
  have hF₁ : IsCompactNonnegProbMeasure F₁ :=
    isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hc₁ hH₂
  have hF₂ : IsCompactNonnegProbMeasure (generalizedMarchenkoPasturMeasure c₁ F₁) :=
    isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hc₁ hF₁
  have hb₂_eq : upperSupportEdge (generalizedMarchenkoPasturMeasure c₁ F₁) =
      generalizedMPBulkEdge c₁ F₁ :=
    upperSupportEdge_generalizedMarchenkoPasturMeasure_eq_generalizedMPBulkEdge hF₁ hc₁
  have hb₁_le_th₂ : generalizedMPBulkEdge c₁ H₂ ≤ silversteinSpikeThreshold c₁ F₁ :=
    generalizedMPBulkEdge_le_silversteinSpikeThreshold_generalizedMP hH₂ hc₁ c₁
  have hbulk₂_s := spiked_independentPSDProduct_tendstoInMeasure_bulk hspiked₂ hb₁_le_th₂
  exact (twoStage_hasLimitingSpectralDistributionInProb hQ).tendstoInMeasure_nthEigenvalue_of_ge
    hQ.isMarchenkoPasturSchedule.tendsto_featureDim_atTop hF₂ hb₂_eq hj hbulk₂_s

/-- **Doubly Supercritical Eigenvalue Limit in Two-Stage Split-Sample Products**: for every
`i : Fin r` satisfying `λ*(c₁, sq_* H) < α i ^ 2` and
`λ*(c₁, F_{c₁, sq_* H}) < ψ_{c₁, sq_* H}(α i ^ 2)`, the `i`-th eigenvalue of
`twoStageProductMatrix (A k) (Z k ω)` converges in probability to
`(ψ_{c₁, sq_* H}(α i ^ 2) / α i) ^ 2`. -/
@[megatheorem_corollary]
theorem twoStage_tendstoInMeasure_supercritical
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α) (i : Fin r)
    (hsup₁ : silversteinSpikeThreshold c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H) < α i ^ 2)
    (hsup₂ : silversteinSpikeThreshold c₁
        (generalizedMarchenkoPasturMeasure c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H)) <
      silversteinPsi c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H) (α i ^ 2)) :
    TendstoInMeasure P
      (fun k ω ↦ (isHermitian_twoStageProductMatrix (A k) (Z k ω)).nthEigenvalue i.val)
      atTop
      (fun _ ↦ (silversteinPsi c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H) (α i ^ 2) / α i) ^ 2) := by
  obtain ⟨_, hs_iff, hspiked₂⟩ := isSpikedIndependentPSDProduct_stage2_stage1SuperCount hQ
  let j : Fin (stage1SuperCount c₁ H α) := ⟨i.val, (hs_iff i).mp hsup₁⟩
  have hc₁ := hQ.isMarchenkoPasturSchedule.aspectRatio_pos
  have hH₂ := hQ.isCompactNonnegProbMeasure.map_sq
  have hb₁_le_th₂ := generalizedMPBulkEdge_le_silversteinSpikeThreshold_generalizedMP hH₂ hc₁ c₁
  have hraw := spiked_independentPSDProduct_tendstoInMeasure_supercritical_le
    hspiked₂ hb₁_le_th₂ j (by simpa [j] using hsup₂)
  have hself := silversteinPsi_generalizedMarchenkoPasturMeasure_self hH₂ hc₁ hsup₁
  have hlim_eq :
      silversteinPsi c₁
        (generalizedMarchenkoPasturMeasure c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H))
        (silversteinPsi c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H) (α i ^ 2)) =
      (silversteinPsi c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H) (α i ^ 2) / α i) ^ 2 := by
    rw [hself, ← div_pow]
  dsimp only [j] at hraw
  rwa [hlim_eq] at hraw

/-- **Doubly Supercritical Singular-Value Limit in Two-Stage Split-Sample Products**: for every
doubly supercritical spike `i : Fin r`, `√(λ_i(W_{2, k}))` converges in probability to
`ψ_{c₁, sq_* H}(α i ^ 2) / α i`. -/
@[megatheorem_corollary]
theorem twoStage_tendstoInMeasure_sqrt_supercritical
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α) (i : Fin r)
    (hsup₁ : silversteinSpikeThreshold c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H) < α i ^ 2)
    (hsup₂ : silversteinSpikeThreshold c₁
        (generalizedMarchenkoPasturMeasure c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H)) <
      silversteinPsi c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H) (α i ^ 2)) :
    TendstoInMeasure P
      (fun k ω ↦ Real.sqrt
        ((isHermitian_twoStageProductMatrix (A k) (Z k ω)).nthEigenvalue i.val))
      atTop
      (fun _ ↦ silversteinPsi c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H) (α i ^ 2) / α i) := by
  have hpsi_pos : 0 < silversteinPsi c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H) (α i ^ 2) :=
    silversteinPsi_pos_of_gt_spikeThreshold hQ.isCompactNonnegProbMeasure.map_sq
      hQ.isMarchenkoPasturSchedule.aspectRatio_pos.le hsup₁
  exact tendstoInMeasure_sqrt_twoStage_of_sq (div_nonneg hpsi_pos.le (hQ.spike_pos i).le)
    (twoStage_tendstoInMeasure_supercritical hQ i hsup₁ hsup₂)

/-- **Subcritical and Critical Eigenvalue Sticking in Two-Stage Split-Sample Products**: for every
`i : Fin r` failing either Stage-1 or Stage-2 supercriticality, `λ_i(W_{2, k})` converges in
probability to `generalizedMPBulkEdge c₁ (generalizedMarchenkoPasturMeasure c₁ (H.map (· ^ 2)))`. -/
@[megatheorem_corollary]
theorem twoStage_tendstoInMeasure_subcritical
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α) (i : Fin r)
    (hsub : α i ^ 2 ≤ silversteinSpikeThreshold c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H) ∨
      silversteinPsi c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H) (α i ^ 2) ≤
        silversteinSpikeThreshold c₁
          (generalizedMarchenkoPasturMeasure c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H))) :
    TendstoInMeasure P
      (fun k ω ↦ (isHermitian_twoStageProductMatrix (A k) (Z k ω)).nthEigenvalue i.val)
      atTop
      (fun _ ↦ generalizedMPBulkEdge c₁
        (generalizedMarchenkoPasturMeasure c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H))) := by
  obtain ⟨_, hs_iff, hspiked₂⟩ := isSpikedIndependentPSDProduct_stage2_stage1SuperCount hQ
  by_cases hi_lt_s : i.val < stage1SuperCount c₁ H α
  · let j : Fin (stage1SuperCount c₁ H α) := ⟨i.val, hi_lt_s⟩
    have hc₁ := hQ.isMarchenkoPasturSchedule.aspectRatio_pos
    have hH₂ := hQ.isCompactNonnegProbMeasure.map_sq
    have hb₁_le_th₂ := generalizedMPBulkEdge_le_silversteinSpikeThreshold_generalizedMP hH₂ hc₁ c₁
    have hsub₂ := hsub.resolve_left (not_le_of_gt ((hs_iff i).mpr hi_lt_s))
    exact spiked_independentPSDProduct_tendstoInMeasure_subcritical
      hspiked₂ hb₁_le_th₂ j (by simpa [j] using hsub₂)
  · exact twoStage_tendstoInMeasure_ge_stage1SuperCount hQ (le_of_not_gt hi_lt_s)

/-- **Subcritical and Critical Singular-Value Sticking in Two-Stage Split-Sample Products**: for
every `i : Fin r` failing either Stage-1 or Stage-2 supercriticality, `√(λ_i(W_{2, k}))` converges
in probability to `√(b_{c₁, F_{c₁, sq_* H}})`. -/
@[megatheorem_corollary]
theorem twoStage_tendstoInMeasure_sqrt_subcritical
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α) (i : Fin r)
    (hsub : α i ^ 2 ≤ silversteinSpikeThreshold c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H) ∨
      silversteinPsi c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H) (α i ^ 2) ≤
        silversteinSpikeThreshold c₁
          (generalizedMarchenkoPasturMeasure c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H))) :
    TendstoInMeasure P
      (fun k ω ↦ Real.sqrt
        ((isHermitian_twoStageProductMatrix (A k) (Z k ω)).nthEigenvalue i.val))
      atTop
      (fun _ ↦ Real.sqrt (generalizedMPBulkEdge c₁
        (generalizedMarchenkoPasturMeasure c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H)))) :=
  tendstoInMeasure_sqrt_twoStage_bulkEdge hQ (twoStage_tendstoInMeasure_subcritical hQ i hsub)

/-- **Top Non-Spiked Bulk Eigenvalue Limit in Two-Stage Split-Sample Products**: `λ_r(W_{2, k})`
converges in probability to `b_{c₁, F_{c₁, sq_* H}}`. -/
@[megatheorem_corollary]
theorem twoStage_tendstoInMeasure_bulk
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α) :
    TendstoInMeasure P
      (fun k ω ↦ (isHermitian_twoStageProductMatrix (A k) (Z k ω)).nthEigenvalue r)
      atTop
      (fun _ ↦ generalizedMPBulkEdge c₁
        (generalizedMarchenkoPasturMeasure c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H))) := by
  obtain ⟨hs_le, _, _⟩ := isSpikedIndependentPSDProduct_stage2_stage1SuperCount hQ
  exact twoStage_tendstoInMeasure_ge_stage1SuperCount hQ hs_le

/-- **Top Non-Spiked Bulk Singular-Value Limit in Two-Stage Split-Sample Products**:
`√(λ_r(W_{2, k}))` converges in probability to `√(b_{c₁, F_{c₁, sq_* H}})`. -/
@[megatheorem_corollary]
theorem twoStage_tendstoInMeasure_sqrt_bulk
    (hQ : IsTwoStageSplitSpiked P A Z c₁ H M₄ α) :
    TendstoInMeasure P
      (fun k ω ↦ Real.sqrt
        ((isHermitian_twoStageProductMatrix (A k) (Z k ω)).nthEigenvalue r))
      atTop
      (fun _ ↦ Real.sqrt (generalizedMPBulkEdge c₁
        (generalizedMarchenkoPasturMeasure c₁ (Measure.map (fun t : ℝ ↦ t ^ 2) H)))) :=
  tendstoInMeasure_sqrt_twoStage_bulkEdge hQ (twoStage_tendstoInMeasure_bulk hQ)

end TwoStageCompositionCorollaries

/-! ### Concrete canonical Rademacher two-stage evaluations -/

section CanonicalRademacherTwoStage

private theorem map_sq_dirac_one :
    Measure.map (fun t : ℝ ↦ t ^ 2) (Measure.dirac 1) = Measure.dirac 1 := by
  rw [Measure.map_dirac' (continuous_pow 2).measurable]; norm_num

/-- Concrete canonical Rademacher two-stage global bulk ESD convergence to the iterated
standard Marchenko–Pastur law `F_{1, F_{1, δ₁}}`. -/
theorem rademacher_canonicalTwoStage_hasLimitingSpectralDistributionInProb :
    HasLimitingSpectralDistributionInProb rademacherArrayMeasure
      (p := fun k ↦ k + 2)
      (fun k ω ↦ isHermitian_twoStageProductMatrix
        (Matrix.diagonal (canonicalSpikedDiagVec k))
        (rademacherMatrixSlice k (k + 2) (2 * (k + 2)) ω))
      (generalizedMarchenkoPasturMeasure 1
        (generalizedMarchenkoPasturMeasure 1 (Measure.dirac 1))) := by
  simpa only [map_sq_dirac_one] using
    twoStage_hasLimitingSpectralDistributionInProb isTwoStageSplitSpiked_canonicalRademacher

/-- Concrete canonical Rademacher two-stage doubly supercritical top eigenvalue limit
`λ_0(W_{2, k}) → 4096 / 225` in probability (`α₀ = 4`, `c₁ = 1`, `H = δ₁`). -/
@[megatheorem_corollary]
theorem rademacher_canonicalTwoStage_tendstoInMeasure_topEigenvalue :
    TendstoInMeasure rademacherArrayMeasure
      (fun k ω ↦ (isHermitian_twoStageProductMatrix
        (Matrix.diagonal (canonicalSpikedDiagVec k))
        (rademacherMatrixSlice k (k + 2) (2 * (k + 2)) ω)).nthEigenvalue 0)
      atTop (fun _ ↦ (4096 / 225 : ℝ)) := by
  have hsup₁ :
      silversteinSpikeThreshold 1 (Measure.map (fun t : ℝ ↦ t ^ 2) (Measure.dirac 1)) <
        (4 : ℝ) ^ 2 := by
    rw [map_sq_dirac_one, silversteinSpikeThreshold_dirac zero_le_one zero_le_one]
    norm_num
  have hF₁ := isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure
    zero_lt_one isCompactNonnegProbMeasure_dirac_one
  have hth₂_le :
      silversteinSpikeThreshold 1 (generalizedMarchenkoPasturMeasure 1 (Measure.dirac 1)) ≤ 8 := by
    calc silversteinSpikeThreshold 1 (generalizedMarchenkoPasturMeasure 1 (Measure.dirac 1))
        ≤ upperSupportEdge (generalizedMarchenkoPasturMeasure 1 (Measure.dirac 1)) *
            (1 + Real.sqrt 1) :=
          silversteinSpikeThreshold_le_mul_one_add_sqrt hF₁ zero_le_one
      _ = 8 := by
          rw [upperSupportEdge_generalizedMarchenkoPasturMeasure_eq_generalizedMPBulkEdge
              isCompactNonnegProbMeasure_dirac_one zero_lt_one,
            generalizedMPBulkEdge_one_dirac_one]
          norm_num
  have hsup₂ :
      silversteinSpikeThreshold 1
          (generalizedMarchenkoPasturMeasure 1
            (Measure.map (fun t : ℝ ↦ t ^ 2) (Measure.dirac 1))) <
        silversteinPsi 1 (Measure.map (fun t : ℝ ↦ t ^ 2) (Measure.dirac 1)) ((4 : ℝ) ^ 2) := by
    rw [map_sq_dirac_one, silversteinPsi_dirac]
    linarith [show (4 : ℝ) ^ 2 * (1 + 1 * 1 / ((4 : ℝ) ^ 2 - 1)) = 256 / 15 by norm_num]
  have h := twoStage_tendstoInMeasure_supercritical
    isTwoStageSplitSpiked_canonicalRademacher (0 : Fin 1) hsup₁ hsup₂
  have hval :
      (silversteinPsi 1 (Measure.map (fun t : ℝ ↦ t ^ 2) (Measure.dirac 1)) ((4 : ℝ) ^ 2) / 4) ^ 2 =
        (4096 / 225 : ℝ) := by
    rw [map_sq_dirac_one, silversteinPsi_dirac]; norm_num
  simpa only [Fin.val_zero, hval] using h

/-- Concrete canonical Rademacher two-stage doubly supercritical top singular-value limit
`√(λ_0(W_{2, k})) → 64 / 15` in probability (`α₀ = 4`, `c₁ = 1`, `H = δ₁`). -/
@[megatheorem_corollary]
theorem rademacher_canonicalTwoStage_tendstoInMeasure_sqrt_topEigenvalue :
    TendstoInMeasure rademacherArrayMeasure
      (fun k ω ↦ Real.sqrt ((isHermitian_twoStageProductMatrix
        (Matrix.diagonal (canonicalSpikedDiagVec k))
        (rademacherMatrixSlice k (k + 2) (2 * (k + 2)) ω)).nthEigenvalue 0))
      atTop (fun _ ↦ (64 / 15 : ℝ)) := by
  refine tendstoInMeasure_sqrt_twoStage_of_sq (by norm_num : (0 : ℝ) ≤ 64 / 15) ?_
  simpa only [show (64 / 15 : ℝ) ^ 2 = 4096 / 225 by norm_num] using
    rademacher_canonicalTwoStage_tendstoInMeasure_topEigenvalue

/-- Concrete canonical Rademacher two-stage top bulk eigenvalue limit
`λ_1(W_{2, k}) → generalizedMPBulkEdge 1 (generalizedMarchenkoPasturMeasure 1 (Measure.dirac 1))`
in probability. -/
@[megatheorem_corollary]
theorem rademacher_canonicalTwoStage_tendstoInMeasure_bulk :
    TendstoInMeasure rademacherArrayMeasure
      (fun k ω ↦ (isHermitian_twoStageProductMatrix
        (Matrix.diagonal (canonicalSpikedDiagVec k))
        (rademacherMatrixSlice k (k + 2) (2 * (k + 2)) ω)).nthEigenvalue 1)
      atTop
      (fun _ ↦ generalizedMPBulkEdge 1
        (generalizedMarchenkoPasturMeasure 1 (Measure.dirac 1))) := by
  simpa only [map_sq_dirac_one] using
    twoStage_tendstoInMeasure_bulk isTwoStageSplitSpiked_canonicalRademacher

end CanonicalRademacherTwoStage

end ProbabilityTheory
