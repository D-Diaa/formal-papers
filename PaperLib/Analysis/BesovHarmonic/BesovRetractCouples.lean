module

public import PaperLib.Analysis.BesovHarmonic.DistributionsFourierMult
public import PaperLib.Analysis.BesovHarmonic.DomainBesov
public import TauCeti.Analysis.Normed.Interpolation.WeightedSequence

import PaperLib.Analysis.FunctionalSpaces.BesselLift
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Compatible Couples and Littlewood–Paley Analysis–Synthesis Retracts for Besov Scales

Let `E` be a finite-dimensional real inner product space with Lebesgue measure, `F` be a complex
Banach space, and `φ : ContDiffBump (0 : E)` be a radial bump generating the inhomogeneous
Littlewood–Paley partition `(Δ_j)_{j ≥ 0}` and inhomogeneous Besov spaces `B^s_{p, q}(E; F)`. This
module constructs the compatible Banach couples and Littlewood–Paley sequence retracts underlying
both real and complex interpolation of Besov, Bessel-potential, and open-domain Besov scales under
standard Lean axioms:

1. **Compatible Banach couples (`besovCouple`, `besselPotentialCouple`, `domainBesovCouple`)**:
   continuous injective distributional realizations assemble `(B^{s₀}_{p₀, q₀}, B^{s₁}_{p₁, q₁})`
   and `(H^{s₀, p₀}, H^{s₁, p₁})` as compatible couples in `𝓢'(E, F)`, and
   `(B^{s₀}_{p₀, q₀}(Ω), B^{s₁}_{p₁, q₁}(Ω))` as a compatible couple in the pointwise-convergence
   distribution space `𝓓(Ω, ℝ) →Lₚₜ[ℝ] F` via `BesovSpaceOn.toDistrOnPointwiseCLM`.
2. **Littlewood–Paley analysis–synthesis retract (`besovEnlargedBlock`, `besovAnalysisCLM`,
   `besovSynthesisCLM`)**: isometric analysis `u ↦ (2^{sj} Δ_j u)_j` and enlarged-cutoff dyadic
   synthesis `b ↦ ∑_k Δ̃_k (2^{-sk} b_k)` with operator norm bounded uniformly in `(p, q)`,
   satisfying `besovSynthesisCLM ∘L besovAnalysisCLM = id`, cross-parameter compatibility on
   tempered distributions, and compatible couple sum-space retracts `besovSumToWeightedLp` /
   `weightedLpToBesovSum`.
3. **Non-degenerate couple and retract witness (`exists_ne_zero_besovCouple_inter_and_retract`)**:
   nonzero Schwartz functions inhabit the intersection `(B^{s₀}_{p, q₀} ∩ B^{s₁}_{p, q₁})` with
   strictly positive analysis norm and exact synthesis reconstruction.

## Main declarations

* `HarmonicAnalysis.BesovSpaceOn.toDistrOnPointwiseCLM`,
  `HarmonicAnalysis.besovCouple`, `HarmonicAnalysis.besselPotentialCouple`,
  `HarmonicAnalysis.domainBesovCouple`.
* `HarmonicAnalysis.besovEnlargedBlock`,
  `HarmonicAnalysis.besovEnlargedBlock_littlewoodPaleyBlock`,
  `HarmonicAnalysis.besovAnalysisCLM`, `HarmonicAnalysis.besovSynthesisCLM`,
  `HarmonicAnalysis.tendsto_sum_besovEnlargedBlock_besovSynthesisCLM`,
  `HarmonicAnalysis.exists_norm_besovSynthesisCLM_le`,
  `HarmonicAnalysis.toDistr_besovSynthesisCLM_eq_of_eq`,
  `HarmonicAnalysis.besovSynthesisCLM_besovAnalysisCLM`,
  `HarmonicAnalysis.besovSynthesisCLM_comp_besovAnalysisCLM`.
* `HarmonicAnalysis.besovSumToWeightedLp`,
  `HarmonicAnalysis.coe_sumSpaceEmbed_besovSumToWeightedLp`,
  `HarmonicAnalysis.weightedLpToBesovSum`, `HarmonicAnalysis.leftInverse_weightedLpToBesovSum`.
* `HarmonicAnalysis.exists_ne_zero_besovCouple_inter_and_retract`.
-/

public section

noncomputable section

open Complex Filter FourierTransform MeasureTheory Metric Set TemperedDistribution TopologicalSpace
  Topology
open scoped BesselPotentialSpace ContDiff Distributions ENNReal NNReal SchwartzMap

namespace HarmonicAnalysis

open TauCeti

/-! ### 1. Compatible Couples of Besov, Bessel-Potential, and Open-Domain Besov Spaces -/

section CompatibleCouples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace BesovSpaceOn

variable (φ : ContDiffBump (0 : E)) (Ω : Opens E) (s : ℝ) (p q : ℝ≥0∞)
  [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Continuous `ℂ`-linear realization of an open-domain Besov space `B^s_{p, q}(Ω; F)` into the
pointwise-convergence distribution space `𝓓(Ω, ℝ) →Lₚₜ[ℝ] F`. -/
def toDistrOnPointwiseCLM : BesovSpaceOn F φ Ω s p q →L[ℂ] (𝓓(Ω, ℝ) →Lₚₜ[ℝ] F) :=
  (vanishingSubmodule F φ Ω s p q).liftQL
    ((TemperedDistribution.toDistributionOnPointwiseCLM (E := E) (F := F) Ω).comp
      (BesovSpace.toDistrCLM F φ s p q))
    fun u hu ↦ by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        BesovSpace.toDistrCLM_apply]
      ext ψ
      rw [TemperedDistribution.toDistributionOnPointwiseCLM_def,
        mem_vanishingSubmodule_iff.1 hu]
      rfl

/-- Definitional quotient-lift formula for `BesovSpaceOn.toDistrOnPointwiseCLM`. -/
theorem toDistrOnPointwiseCLM_def :
    toDistrOnPointwiseCLM F φ Ω s p q =
      (vanishingSubmodule F φ Ω s p q).liftQL
        ((TemperedDistribution.toDistributionOnPointwiseCLM (E := E) (F := F) Ω).comp
          (BesovSpace.toDistrCLM F φ s p q))
        (fun u hu ↦ by
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
            BesovSpace.toDistrCLM_apply]
          ext ψ
          rw [TemperedDistribution.toDistributionOnPointwiseCLM_def,
            mem_vanishingSubmodule_iff.1 hu]
          rfl) := by
  rfl

variable {F φ Ω s p q}

/-- Applying `toDistrOnPointwiseCLM` on a quotient class `quotientCLM u` restricts `u.toDistr` to
`Ω`. -/
@[simp, grind =]
theorem toDistrOnPointwiseCLM_quotientCLM (u : BesovSpace F φ s p q) :
    toDistrOnPointwiseCLM F φ Ω s p q (quotientCLM F φ Ω s p q u) =
      TemperedDistribution.toDistributionOnPointwiseCLM Ω u.toDistr := by
  rw [toDistrOnPointwiseCLM_def, quotientCLM_apply, Submodule.liftQL_apply, Submodule.liftQ_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, BesovSpace.toDistrCLM_apply]

/-- Pointwise evaluation of `toDistrOnPointwiseCLM` agrees with `BesovSpaceOn.toDistrOnLM`. -/
@[simp, grind =]
theorem toDistrOnPointwiseCLM_apply (v : BesovSpaceOn F φ Ω s p q) (ψ : 𝓓(Ω, ℝ)) :
    toDistrOnPointwiseCLM F φ Ω s p q v ψ = toDistrOnLM F φ Ω s p q v ψ := by
  obtain ⟨u, rfl⟩ := quotientCLM_surjective v
  rw [toDistrOnPointwiseCLM_quotientCLM, TemperedDistribution.toDistributionOnPointwiseCLM_def,
    toDistrOnLM_quotientCLM]

variable (F φ Ω s p q)

/-- The continuous open-domain distributional realization `toDistrOnPointwiseCLM` is injective. -/
theorem toDistrOnPointwiseCLM_injective :
    Function.Injective (toDistrOnPointwiseCLM F φ Ω s p q) := by
  intro v₁ v₂ h
  refine toDistrOnLM_injective F φ Ω s p q ?_
  ext ψ
  have hψ := congrArg (fun T : 𝓓(Ω, ℝ) →Lₚₜ[ℝ] F ↦ T ψ) h
  simpa only [toDistrOnPointwiseCLM_apply] using hψ

end BesovSpaceOn

/-- **Compatible Banach couple of global inhomogeneous Besov spaces**
`(B^{s₀}_{p₀, q₀}(E; F), B^{s₁}_{p₁, q₁}(E; F))` inside `𝓢'(E, F)`
(`\label{def:brc-function-space-couples}`). -/
def besovCouple (φ : ContDiffBump (0 : E)) (s₀ s₁ : ℝ) (p₀ p₁ q₀ q₁ : ℝ≥0∞)
    [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] :
    CompatibleCouple ℂ (BesovSpace F φ s₀ p₀ q₀) (BesovSpace F φ s₁ p₁ q₁) 𝓢'(E, F) where
  embed₀ := BesovSpace.toDistrCLM F φ s₀ p₀ q₀
  embed₁ := BesovSpace.toDistrCLM F φ s₁ p₁ q₁
  embed₀_injective := BesovSpace.toDistrCLM_injective F φ s₀ p₀ q₀
  embed₁_injective := BesovSpace.toDistrCLM_injective F φ s₁ p₁ q₁

/-- Definitional formula for `HarmonicAnalysis.besovCouple`. -/
theorem besovCouple_def (φ : ContDiffBump (0 : E)) (s₀ s₁ : ℝ) (p₀ p₁ q₀ q₁ : ℝ≥0∞)
    [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] :
    besovCouple F φ s₀ s₁ p₀ p₁ q₀ q₁ =
      ⟨BesovSpace.toDistrCLM F φ s₀ p₀ q₀, BesovSpace.toDistrCLM F φ s₁ p₁ q₁,
        BesovSpace.toDistrCLM_injective F φ s₀ p₀ q₀,
        BesovSpace.toDistrCLM_injective F φ s₁ p₁ q₁⟩ := by
  rfl

@[simp, grind =]
theorem besovCouple_embed₀_apply (φ : ContDiffBump (0 : E)) (s₀ s₁ : ℝ) (p₀ p₁ q₀ q₁ : ℝ≥0∞)
    [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    (u : BesovSpace F φ s₀ p₀ q₀) :
    (besovCouple F φ s₀ s₁ p₀ p₁ q₀ q₁).embed₀ u = u.toDistr :=
  BesovSpace.toDistrCLM_apply u

@[simp, grind =]
theorem besovCouple_embed₁_apply (φ : ContDiffBump (0 : E)) (s₀ s₁ : ℝ) (p₀ p₁ q₀ q₁ : ℝ≥0∞)
    [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    (u : BesovSpace F φ s₁ p₁ q₁) :
    (besovCouple F φ s₀ s₁ p₀ p₁ q₀ q₁).embed₁ u = u.toDistr :=
  BesovSpace.toDistrCLM_apply u

variable (E) in
/-- **Compatible Banach couple of Bessel-potential Sobolev spaces**
`(H^{s₀, p₀}(E, F), H^{s₁, p₁}(E, F))` inside `𝓢'(E, F)`
(`\label{def:brc-function-space-couples}`). -/
def besselPotentialCouple (s₀ s₁ : ℝ) (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] :
    CompatibleCouple ℂ H^{s₀, p₀}(E, F) H^{s₁, p₁}(E, F) 𝓢'(E, F) where
  embed₀ := BesselPotentialSpace.toDistrCLM E F s₀ p₀
  embed₁ := BesselPotentialSpace.toDistrCLM E F s₁ p₁
  embed₀_injective := BesselPotentialSpace.toDistrCLM_injective
  embed₁_injective := BesselPotentialSpace.toDistrCLM_injective

variable (E) in
/-- Definitional formula for `HarmonicAnalysis.besselPotentialCouple`. -/
theorem besselPotentialCouple_def (s₀ s₁ : ℝ) (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] :
    besselPotentialCouple E F s₀ s₁ p₀ p₁ =
      ⟨BesselPotentialSpace.toDistrCLM E F s₀ p₀, BesselPotentialSpace.toDistrCLM E F s₁ p₁,
        BesselPotentialSpace.toDistrCLM_injective,
        BesselPotentialSpace.toDistrCLM_injective⟩ := by
  rfl

@[simp, grind =]
theorem besselPotentialCouple_embed₀_apply (s₀ s₁ : ℝ) (p₀ p₁ : ℝ≥0∞)
    [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] (u : H^{s₀, p₀}(E, F)) :
    (besselPotentialCouple E F s₀ s₁ p₀ p₁).embed₀ u = u.toDistr :=
  BesselPotentialSpace.toDistrCLM_apply u

@[simp, grind =]
theorem besselPotentialCouple_embed₁_apply (s₀ s₁ : ℝ) (p₀ p₁ : ℝ≥0∞)
    [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] (u : H^{s₁, p₁}(E, F)) :
    (besselPotentialCouple E F s₀ s₁ p₀ p₁).embed₁ u = u.toDistr :=
  BesselPotentialSpace.toDistrCLM_apply u

/-- **Compatible Banach couple of open-domain Besov spaces**
`(B^{s₀}_{p₀, q₀}(Ω; F), B^{s₁}_{p₁, q₁}(Ω; F))` inside `𝓓(Ω, ℝ) →Lₚₜ[ℝ] F`
(`\label{def:brc-function-space-couples}`). -/
def domainBesovCouple (φ : ContDiffBump (0 : E)) (Ω : Opens E) (s₀ s₁ : ℝ) (p₀ p₁ q₀ q₁ : ℝ≥0∞)
    [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] :
    CompatibleCouple ℂ (BesovSpaceOn F φ Ω s₀ p₀ q₀) (BesovSpaceOn F φ Ω s₁ p₁ q₁)
      (𝓓(Ω, ℝ) →Lₚₜ[ℝ] F) where
  embed₀ := BesovSpaceOn.toDistrOnPointwiseCLM F φ Ω s₀ p₀ q₀
  embed₁ := BesovSpaceOn.toDistrOnPointwiseCLM F φ Ω s₁ p₁ q₁
  embed₀_injective := BesovSpaceOn.toDistrOnPointwiseCLM_injective F φ Ω s₀ p₀ q₀
  embed₁_injective := BesovSpaceOn.toDistrOnPointwiseCLM_injective F φ Ω s₁ p₁ q₁

/-- Definitional formula for `HarmonicAnalysis.domainBesovCouple`. -/
theorem domainBesovCouple_def (φ : ContDiffBump (0 : E)) (Ω : Opens E) (s₀ s₁ : ℝ)
    (p₀ p₁ q₀ q₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] :
    domainBesovCouple F φ Ω s₀ s₁ p₀ p₁ q₀ q₁ =
      ⟨BesovSpaceOn.toDistrOnPointwiseCLM F φ Ω s₀ p₀ q₀,
        BesovSpaceOn.toDistrOnPointwiseCLM F φ Ω s₁ p₁ q₁,
        BesovSpaceOn.toDistrOnPointwiseCLM_injective F φ Ω s₀ p₀ q₀,
        BesovSpaceOn.toDistrOnPointwiseCLM_injective F φ Ω s₁ p₁ q₁⟩ := by
  rfl

@[simp, grind =]
theorem domainBesovCouple_embed₀_apply (φ : ContDiffBump (0 : E)) (Ω : Opens E) (s₀ s₁ : ℝ)
    (p₀ p₁ q₀ q₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    (v : BesovSpaceOn F φ Ω s₀ p₀ q₀) :
    (domainBesovCouple F φ Ω s₀ s₁ p₀ p₁ q₀ q₁).embed₀ v =
      BesovSpaceOn.toDistrOnPointwiseCLM F φ Ω s₀ p₀ q₀ v := by
  rfl

@[simp, grind =]
theorem domainBesovCouple_embed₁_apply (φ : ContDiffBump (0 : E)) (Ω : Opens E) (s₀ s₁ : ℝ)
    (p₀ p₁ q₀ q₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    (v : BesovSpaceOn F φ Ω s₁ p₁ q₁) :
    (domainBesovCouple F φ Ω s₀ s₁ p₀ p₁ q₀ q₁).embed₁ v =
      BesovSpaceOn.toDistrOnPointwiseCLM F φ Ω s₁ p₁ q₁ v := by
  rfl

end CompatibleCouples

/-! ### 2. Littlewood–Paley Analysis–Synthesis Retract (`\label{thm:brc-besov-sequence-retract}`) -/

section OverlapRadius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def lpOverlap (φ : ContDiffBump (0 : E)) : ℕ :=
  (φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ).choose + 1

private theorem one_le_lpOverlap (φ : ContDiffBump (0 : E)) : 1 ≤ lpOverlap φ :=
  Nat.succ_le_succ (Nat.zero_le _)

private theorem inhomogeneousLittlewoodPaley_mul_eq_zero_of_lpOverlap (φ : ContDiffBump (0 : E))
    {j k : ℕ} (hjk : j + lpOverlap φ ≤ k) (ξ : E) :
    φ.inhomogeneousLittlewoodPaley j ξ * φ.inhomogeneousLittlewoodPaley k ξ = 0 := by
  have hle : j + (φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ).choose ≤ k := by
    dsimp only [lpOverlap] at hjk
    omega
  exact (φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ).choose_spec j k hle ξ

end OverlapRadius

section AnalysisSynthesisRetract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem littlewoodPaleyBlock_comp_eq_zero_of_lpOverlap (φ : ContDiffBump (0 : E))
    {j k : ℕ} (hjk : j + lpOverlap φ ≤ k ∨ k + lpOverlap φ ≤ j) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j (littlewoodPaleyBlock F φ k u) = 0 := by
  have hmul : ∀ ξ : E,
      ((φ.inhomogeneousLittlewoodPaley j ξ * φ.inhomogeneousLittlewoodPaley k ξ : ℝ) : ℂ) = 0 := by
    intro ξ
    rcases hjk with h | h
    · simp [inhomogeneousLittlewoodPaley_mul_eq_zero_of_lpOverlap φ h ξ]
    · rw [mul_comm]
      simp [inhomogeneousLittlewoodPaley_mul_eq_zero_of_lpOverlap φ h ξ]
  rw [← ContinuousLinearMap.comp_apply, littlewoodPaleyBlock_compL_littlewoodPaleyBlock]
  simp_rw [hmul]
  rw [fourierMultiplierCLM_const, zero_smul, zero_apply]

/-- **Enlarged Littlewood–Paley dyadic block**
`Δ̃_k = ∑_{m ∈ [k + 1 - L, k + L)} Δ_m : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F)`, where `L ≥ 1` is the finite
frequency-band overlap radius of `φ` (`\label{thm:brc-besov-sequence-retract}`). -/
def besovEnlargedBlock (φ : ContDiffBump (0 : E)) (k : ℕ) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  ∑ m ∈ Finset.Ico (k + 1 - lpOverlap φ) (k + lpOverlap φ), littlewoodPaleyBlock F φ m

private theorem besovEnlargedBlock_apply_sum (φ : ContDiffBump (0 : E)) (k : ℕ) (u : 𝓢'(E, F)) :
    besovEnlargedBlock F φ k u =
      ∑ m ∈ Finset.Ico (k + 1 - lpOverlap φ) (k + lpOverlap φ),
        littlewoodPaleyBlock F φ m u := by
  simp [besovEnlargedBlock]

/-- **Reproducing identity for enlarged dyadic blocks (`\label{thm:brc-besov-sequence-retract}`):**
`Δ̃_k (Δ_k u) = Δ_k u` for every `k : ℕ` and `u ∈ 𝓢'(E, F)`. -/
@[simp, grind =]
theorem besovEnlargedBlock_littlewoodPaleyBlock (φ : ContDiffBump (0 : E)) (k : ℕ)
    (u : 𝓢'(E, F)) :
    besovEnlargedBlock F φ k (littlewoodPaleyBlock F φ k u) = littlewoodPaleyBlock F φ k u := by
  have hlim := tendsto_sum_littlewoodPaleyBlock φ (littlewoodPaleyBlock F φ k u)
  have hev : ∀ᶠ N in atTop,
      ∑ m ∈ Finset.range N, littlewoodPaleyBlock F φ m (littlewoodPaleyBlock F φ k u) =
        besovEnlargedBlock F φ k (littlewoodPaleyBlock F φ k u) := by
    filter_upwards [eventually_ge_atTop (k + lpOverlap φ)] with N hN
    rw [besovEnlargedBlock_apply_sum]
    refine (Finset.sum_subset (fun m hm ↦ Finset.mem_range.2 ((Finset.mem_Ico.1 hm).2.trans_le hN))
      fun m _ hm ↦ ?_).symm
    have hdisj : m + lpOverlap φ ≤ k ∨ k + lpOverlap φ ≤ m := by
      rw [Finset.mem_Ico] at hm
      have hL := one_le_lpOverlap φ
      omega
    exact littlewoodPaleyBlock_comp_eq_zero_of_lpOverlap F φ hdisj u
  exact (tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))).symm

private theorem littlewoodPaleyBlock_besovEnlargedBlock_eq_zero (φ : ContDiffBump (0 : E))
    {j k : ℕ} (hjk : k ∉ Finset.Ico (j - 2 * lpOverlap φ) (j + 2 * lpOverlap φ))
    (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j (besovEnlargedBlock F φ k u) = 0 := by
  rw [besovEnlargedBlock_apply_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Finset.mem_Ico] at hm hjk
  have hL := one_le_lpOverlap φ
  refine littlewoodPaleyBlock_comp_eq_zero_of_lpOverlap F φ ?_ u
  omega

variable [CompleteSpace F]

private def lpBlockBound (φ : ContDiffBump (0 : E)) : ℝ :=
  max (exists_littlewoodPaleyBlock_eq_and_norm_le (E := E) (F := F) φ).choose 0

private theorem lpBlockBound_nonneg (φ : ContDiffBump (0 : E)) : 0 ≤ lpBlockBound F φ :=
  le_max_right _ _

private theorem exists_littlewoodPaleyBlock_eq_and_norm_le_bound (φ : ContDiffBump (0 : E))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp F p (volume : Measure E)) :
    ∃ g : Lp F p (volume : Measure E),
      littlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ lpBlockBound F φ * ‖f‖ := by
  obtain ⟨g, hg, hle⟩ :=
    (exists_littlewoodPaleyBlock_eq_and_norm_le (E := E) (F := F) φ).choose_spec j f
  exact ⟨g, hg, hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f))⟩

private theorem exists_besovEnlargedBlock_eq_and_norm_le (φ : ContDiffBump (0 : E))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (j k : ℕ) (f : Lp F p (volume : Measure E)) :
    ∃ g : Lp F p (volume : Measure E),
      littlewoodPaleyBlock F φ j (besovEnlargedBlock F φ k (f : 𝓢'(E, F))) = g ∧
        ‖g‖ ≤ (2 * lpOverlap φ : ℝ) * (lpBlockBound F φ) ^ 2 * ‖f‖ := by
  choose h₁ hh₁ hle₁ using fun m ↦ exists_littlewoodPaleyBlock_eq_and_norm_le_bound F φ m f
  choose h₂ hh₂ hle₂ using fun m ↦ exists_littlewoodPaleyBlock_eq_and_norm_le_bound F φ j (h₁ m)
  refine ⟨∑ m ∈ Finset.Ico (k + 1 - lpOverlap φ) (k + lpOverlap φ), h₂ m, ?_, ?_⟩
  · rw [besovEnlargedBlock_apply_sum, map_sum, Lp.toTemperedDistribution_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hh₁ m, hh₂ m]
  · have hC0 := lpBlockBound_nonneg F φ
    have hcard : ((Finset.Ico (k + 1 - lpOverlap φ) (k + lpOverlap φ)).card : ℝ) ≤
        2 * lpOverlap φ := by
      rw [Nat.card_Ico]
      have hL := one_le_lpOverlap φ
      exact_mod_cast (by omega : k + lpOverlap φ - (k + 1 - lpOverlap φ) ≤ 2 * lpOverlap φ)
    calc ‖∑ m ∈ Finset.Ico (k + 1 - lpOverlap φ) (k + lpOverlap φ), h₂ m‖
        ≤ ∑ m ∈ Finset.Ico (k + 1 - lpOverlap φ) (k + lpOverlap φ), ‖h₂ m‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Ico (k + 1 - lpOverlap φ) (k + lpOverlap φ),
            (lpBlockBound F φ) ^ 2 * ‖f‖ := by
          refine Finset.sum_le_sum fun m _ ↦ (hle₂ m).trans ?_
          rw [sq, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hle₁ m) hC0
      _ = ((Finset.Ico (k + 1 - lpOverlap φ) (k + lpOverlap φ)).card : ℝ) *
            ((lpBlockBound F φ) ^ 2 * ‖f‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * lpOverlap φ : ℝ) * ((lpBlockBound F φ) ^ 2 * ‖f‖) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 * lpOverlap φ : ℝ) * (lpBlockBound F φ) ^ 2 * ‖f‖ := by ring

private theorem exists_besovSynthesis_distr (φ : ContDiffBump (0 : E)) (s : ℝ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (b : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q) :
    ∃ u : 𝓢'(E, F),
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
        besovEnlargedBlock F φ k ((((2 : ℝ) ^ (s * k) : ℝ) : ℂ)⁻¹ • (b k : 𝓢'(E, F))))
        atTop (𝓝 u) := by
  obtain ⟨C_J, hC_J, hJ⟩ :=
    exists_besselPotential_littlewoodPaleyBlock_eq_and_norm_le (E := E) (F := F) φ (s - 1)
  have hC0 := lpBlockBound_nonneg F φ
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  set a : ℕ → Lp F p (volume : Measure E) :=
    fun k ↦ (((2 : ℝ) ^ (s * k) : ℝ) : ℂ)⁻¹ • b k
  have ha_norm (k : ℕ) : ‖a k‖ ≤ (2 : ℝ) ^ (-(s * k)) * ‖b‖ := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← Real.rpow_neg two_pos.le]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm hq0 b k) (by positivity)
  have hterm (k : ℕ) : ∃ G : Lp F p (volume : Measure E),
      besselPotential E F (s - 1) (besovEnlargedBlock F φ k (a k : 𝓢'(E, F))) = G ∧
        ‖G‖ ≤ ((2 * lpOverlap φ : ℝ) * C_J * lpBlockBound F φ *
          (2 : ℝ) ^ (|s - 1| * lpOverlap φ) * ‖b‖) * (2⁻¹ : ℝ) ^ k := by
    choose f hf hfle using fun m ↦ exists_littlewoodPaleyBlock_eq_and_norm_le_bound F φ m (a k)
    choose g hg hgle using fun m ↦ hJ m (a k : 𝓢'(E, F)) (f m) (hf m)
    refine ⟨∑ m ∈ Finset.Ico (k + 1 - lpOverlap φ) (k + lpOverlap φ), g m, ?_, ?_⟩
    · rw [besovEnlargedBlock_apply_sum, map_sum, Lp.toTemperedDistribution_sum]
      exact Finset.sum_congr rfl fun m _ ↦ hg m
    · have hL := one_le_lpOverlap φ
      have hcard : ((Finset.Ico (k + 1 - lpOverlap φ) (k + lpOverlap φ)).card : ℝ) ≤
          2 * lpOverlap φ := by
        rw [Nat.card_Ico]
        exact_mod_cast (by omega : k + lpOverlap φ - (k + 1 - lpOverlap φ) ≤ 2 * lpOverlap φ)
      calc ‖∑ m ∈ Finset.Ico (k + 1 - lpOverlap φ) (k + lpOverlap φ), g m‖
          ≤ ∑ m ∈ Finset.Ico (k + 1 - lpOverlap φ) (k + lpOverlap φ), ‖g m‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ Finset.Ico (k + 1 - lpOverlap φ) (k + lpOverlap φ),
              (C_J * lpBlockBound F φ * (2 : ℝ) ^ (|s - 1| * lpOverlap φ) * ‖b‖) *
                (2⁻¹ : ℝ) ^ k := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [Finset.mem_Ico] at hm
            have hdiff : |(m : ℝ) - k| ≤ lpOverlap φ := by
              rw [abs_le]
              constructor
              · have h1 : (k : ℝ) ≤ (m : ℝ) + lpOverlap φ := by
                  exact_mod_cast (by omega : k ≤ m + lpOverlap φ)
                linarith
              · have h1 : (m : ℝ) ≤ (k : ℝ) + lpOverlap φ := by
                  exact_mod_cast (by omega : m ≤ k + lpOverlap φ)
                linarith
            have hexp : (2 : ℝ) ^ ((s - 1) * m) * (2 : ℝ) ^ (-(s * k)) ≤
                (2 : ℝ) ^ (|s - 1| * lpOverlap φ) * (2⁻¹ : ℝ) ^ k := by
              rw [← Real.rpow_add two_pos, inv_pow, ← Real.rpow_natCast,
                ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos]
              refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
              have hprod : (s - 1) * ((m : ℝ) - k) ≤ |s - 1| * lpOverlap φ :=
                (le_abs_self _).trans <| by
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
              linarith
            calc ‖g m‖ ≤ C_J * (2 : ℝ) ^ ((s - 1) * m) * ‖f m‖ := hgle m
              _ ≤ C_J * (2 : ℝ) ^ ((s - 1) * m) * (lpBlockBound F φ * ‖a k‖) :=
                  mul_le_mul_of_nonneg_left (hfle m) (by positivity)
              _ ≤ C_J * (2 : ℝ) ^ ((s - 1) * m) *
                    (lpBlockBound F φ * ((2 : ℝ) ^ (-(s * k)) * ‖b‖)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha_norm k) hC0)
                    (by positivity)
              _ = C_J * lpBlockBound F φ *
                    ((2 : ℝ) ^ ((s - 1) * m) * (2 : ℝ) ^ (-(s * k))) * ‖b‖ := by ring
              _ ≤ C_J * lpBlockBound F φ *
                    ((2 : ℝ) ^ (|s - 1| * lpOverlap φ) * (2⁻¹ : ℝ) ^ k) * ‖b‖ := by
                  gcongr
              _ = (C_J * lpBlockBound F φ * (2 : ℝ) ^ (|s - 1| * lpOverlap φ) * ‖b‖) *
                    (2⁻¹ : ℝ) ^ k := by ring
        _ = ((Finset.Ico (k + 1 - lpOverlap φ) (k + lpOverlap φ)).card : ℝ) *
              ((C_J * lpBlockBound F φ * (2 : ℝ) ^ (|s - 1| * lpOverlap φ) * ‖b‖) *
                (2⁻¹ : ℝ) ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * lpOverlap φ : ℝ) *
              ((C_J * lpBlockBound F φ * (2 : ℝ) ^ (|s - 1| * lpOverlap φ) * ‖b‖) *
                (2⁻¹ : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = ((2 * lpOverlap φ : ℝ) * C_J * lpBlockBound F φ *
              (2 : ℝ) ^ (|s - 1| * lpOverlap φ) * ‖b‖) * (2⁻¹ : ℝ) ^ k := by ring
  choose G hG hGnorm using hterm
  have hGsum : Summable G :=
    Summable.of_norm_bounded
      ((summable_geometric_two).mul_left
        ((2 * lpOverlap φ : ℝ) * C_J * lpBlockBound F φ * (2 : ℝ) ^ (|s - 1| * lpOverlap φ) *
          ‖b‖))
      (by simpa only [one_div] using hGnorm)
  let Lmap : Lp F p (volume : Measure E) →L[ℂ] 𝓢'(E, F) :=
    (besselPotential E F (-(s - 1))).comp (Lp.toTemperedDistributionCLM F volume p)
  refine ⟨Lmap (∑' k, G k), ?_⟩
  have hlim := (hGsum.hasSum.map Lmap Lmap.continuous).tendsto_sum_nat
  refine hlim.congr fun N ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  change besselPotential E F (-(s - 1)) (G k : 𝓢'(E, F)) = _
  rw [← hG k, besselPotential_besselPotential_apply, add_neg_cancel, besselPotential_zero,
    ContinuousLinearMap.id_apply, Lp.toTemperedDistribution_smul]

private def besovSynthesisConst (φ : ContDiffBump (0 : E)) (s : ℝ) : ℝ :=
  (4 * lpOverlap φ : ℝ) *
    ((2 * lpOverlap φ : ℝ) * (lpBlockBound F φ) ^ 2 * (2 : ℝ) ^ (|s| * (2 * lpOverlap φ)))

private theorem besovSynthesisConst_nonneg (φ : ContDiffBump (0 : E)) (s : ℝ) :
    0 ≤ besovSynthesisConst F φ s := by
  unfold besovSynthesisConst
  have hC0 := lpBlockBound_nonneg F φ
  positivity

private theorem besovSynthesis_memBesov_and_norm_le (φ : ContDiffBump (0 : E)) (s : ℝ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (b : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q)
    {u : 𝓢'(E, F)}
    (hu : Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
      besovEnlargedBlock F φ k ((((2 : ℝ) ^ (s * k) : ℝ) : ℂ)⁻¹ • (b k : 𝓢'(E, F))))
      atTop (𝓝 u)) :
    ∃ v : BesovSpace F φ s p q,
      v.toDistr = u ∧ ‖v‖ ≤ besovSynthesisConst F φ s * ‖b‖ := by
  set L := lpOverlap φ
  have hL : 1 ≤ L := one_le_lpOverlap φ
  have hC0 := lpBlockBound_nonneg F φ
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  set K : ℝ := (2 * L : ℝ) * (lpBlockBound F φ) ^ 2 * (2 : ℝ) ^ (|s| * (2 * L))
  have hK : 0 ≤ K := by positivity
  set a : ℕ → Lp F p (volume : Measure E) :=
    fun k ↦ (((2 : ℝ) ^ (s * k) : ℝ) : ℂ)⁻¹ • b k
  choose H hH hHle using fun j k ↦ exists_besovEnlargedBlock_eq_and_norm_le F φ j k (a k)
  set f : ℕ → Lp F p (volume : Measure E) :=
    fun j ↦ ∑ k ∈ Finset.Ico (j - 2 * L) (j + 2 * L), H j k
  have hf_block (j : ℕ) : littlewoodPaleyBlock F φ j u = (f j : 𝓢'(E, F)) := by
    have hlim₁ : Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
        littlewoodPaleyBlock F φ j
          (besovEnlargedBlock F φ k ((((2 : ℝ) ^ (s * k) : ℝ) : ℂ)⁻¹ • (b k : 𝓢'(E, F)))))
        atTop (𝓝 (littlewoodPaleyBlock F φ j u)) := by
      simpa only [Function.comp_def, map_sum] using
        ((littlewoodPaleyBlock F φ j).continuous.tendsto u).comp hu
    have hev : ∀ᶠ N in atTop,
        ∑ k ∈ Finset.range N,
          littlewoodPaleyBlock F φ j
            (besovEnlargedBlock F φ k
              ((((2 : ℝ) ^ (s * k) : ℝ) : ℂ)⁻¹ • (b k : 𝓢'(E, F)))) =
          (f j : 𝓢'(E, F)) := by
      filter_upwards [eventually_ge_atTop (j + 2 * L)] with N hN
      rw [Lp.toTemperedDistribution_sum]
      refine (Finset.sum_subset
        (fun k hk ↦ Finset.mem_range.2 ((Finset.mem_Ico.1 hk).2.trans_le hN))
        fun k _ hk ↦ littlewoodPaleyBlock_besovEnlargedBlock_eq_zero F φ hk _).symm.trans ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Lp.toTemperedDistribution_smul, hH j k]
    exact tendsto_nhds_unique hlim₁ (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hf_norm (j : ℕ) :
      (2 : ℝ) ^ (s * j) * ‖f j‖ ≤ K * ∑ k ∈ Finset.Ico (j - 2 * L) (j + 2 * L), ‖b k‖ := by
    calc (2 : ℝ) ^ (s * j) * ‖f j‖
        ≤ (2 : ℝ) ^ (s * j) * ∑ k ∈ Finset.Ico (j - 2 * L) (j + 2 * L), ‖H j k‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = ∑ k ∈ Finset.Ico (j - 2 * L) (j + 2 * L), (2 : ℝ) ^ (s * j) * ‖H j k‖ := by
          rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.Ico (j - 2 * L) (j + 2 * L), K * ‖b k‖ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Ico] at hk
          have hdiff : |(j : ℝ) - k| ≤ 2 * L := by
            rw [abs_le]
            constructor
            · have h1 : (k : ℝ) ≤ (j : ℝ) + 2 * L := by exact_mod_cast (by omega : k ≤ j + 2 * L)
              linarith
            · have h1 : (j : ℝ) ≤ (k : ℝ) + 2 * L := by exact_mod_cast (by omega : j ≤ k + 2 * L)
              linarith
          have hexp : (2 : ℝ) ^ (s * j) * (2 : ℝ) ^ (-(s * k)) ≤ (2 : ℝ) ^ (|s| * (2 * L)) := by
            rw [← Real.rpow_add two_pos]
            refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
            have hprod : s * ((j : ℝ) - k) ≤ |s| * (2 * L) :=
              (le_abs_self _).trans <| by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
            linarith
          have hak : ‖a k‖ = (2 : ℝ) ^ (-(s * k)) * ‖b k‖ := by
            rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
              ← Real.rpow_neg two_pos.le]
          calc (2 : ℝ) ^ (s * j) * ‖H j k‖
              ≤ (2 : ℝ) ^ (s * j) * ((2 * L : ℝ) * (lpBlockBound F φ) ^ 2 * ‖a k‖) :=
                mul_le_mul_of_nonneg_left (hHle j k) (by positivity)
            _ = (2 * L : ℝ) * (lpBlockBound F φ) ^ 2 *
                  ((2 : ℝ) ^ (s * j) * (2 : ℝ) ^ (-(s * k))) * ‖b k‖ := by
                rw [hak]; ring
            _ ≤ (2 * L : ℝ) * (lpBlockBound F φ) ^ 2 * (2 : ℝ) ^ (|s| * (2 * L)) * ‖b k‖ := by
                gcongr
            _ = K * ‖b k‖ := rfl
      _ = K * ∑ k ∈ Finset.Ico (j - 2 * L) (j + 2 * L), ‖b k‖ := by rw [← Finset.mul_sum]
  set bNorm : lp (fun _ : ℕ ↦ ℝ) q := ⟨fun k ↦ ‖b k‖, (lp.memℓp b).norm⟩
  set wSeq : lp (fun _ : ℕ ↦ ℝ) q :=
    ⟨fun j ↦ ∑ k ∈ Finset.Ico (j - 2 * L) (j + 2 * L), bNorm k,
      (lp.memℓp bNorm).sum_Ico_sub_add (2 * L)⟩
  have hmem : u.MemBesov φ s p q := by
    refine memBesov_iff.2 ⟨f, hf_block, ((lp.memℓp wSeq).const_mul K).mono fun j ↦ ?_⟩
    rw [Real.norm_of_nonneg (by positivity)]
    exact hf_norm j
  refine ⟨hmem.toBesovSpace, MemBesov.toDistr_toBesovSpace hmem, ?_⟩
  have hblk (j : ℕ) : hmem.toBesovSpace.block j = f j :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        BesovSpace.coe_block, MemBesov.toDistr_toBesovSpace, hf_block j]
  have hbNorm_le : ‖bNorm‖ ≤ ‖b‖ := lp.norm_mono hq0 fun k ↦ (norm_norm _).le
  have hwSeq_le : ‖wSeq‖ ≤ 2 * (2 * L : ℝ) * ‖bNorm‖ := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using
      lp.norm_le_of_forall_eq_sum_Ico_sub_add (f := bNorm) (f' := wSeq) (2 * L) fun _ ↦ rfl
  calc ‖hmem.toBesovSpace‖ ≤ ‖K • wSeq‖ := by
        rw [← BesovSpace.norm_weightedBlocks]
        refine lp.norm_mono hq0 fun j ↦ ?_
        rw [BesovSpace.norm_weightedBlocks_apply, hblk j, lp.coeFn_smul, Pi.smul_apply, norm_smul,
          Real.norm_of_nonneg hK, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
        exact hf_norm j
    _ = K * ‖wSeq‖ := by rw [norm_smul, Real.norm_of_nonneg hK]
    _ ≤ K * (2 * (2 * L : ℝ) * ‖bNorm‖) := mul_le_mul_of_nonneg_left hwSeq_le hK
    _ ≤ K * (2 * (2 * L : ℝ) * ‖b‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbNorm_le (by positivity)) hK
    _ = besovSynthesisConst F φ s * ‖b‖ := by unfold besovSynthesisConst; ring

/-- **Littlewood–Paley analysis operator** `ℐ_{s, p, q} : B^s_{p, q}(E; F) →L[ℂ] ℓ^q(ℕ; L^p(E; F))`
sending `u` to its weighted block sequence `(2^{sj} Δ_j u)_j`
(`\label{thm:brc-besov-sequence-retract}`). -/
def besovAnalysisCLM (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    BesovSpace F φ s p q →L[ℂ] lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q :=
  (BesovSpace.weightedBlocksₗᵢ F φ s p q).toContinuousLinearMap

/-- Definitional formula for `HarmonicAnalysis.besovAnalysisCLM`. -/
theorem besovAnalysisCLM_def (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    besovAnalysisCLM F φ s p q =
      (BesovSpace.weightedBlocksₗᵢ F φ s p q).toContinuousLinearMap := by
  rfl

@[simp, grind =]
theorem besovAnalysisCLM_apply (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace F φ s p q) :
    besovAnalysisCLM F φ s p q u = u.weightedBlocks :=
  BesovSpace.weightedBlocksₗᵢ_apply u

/-- `besovAnalysisCLM` is a linear isometry into `ℓ^q(ℕ; L^p(E; F))`. -/
theorem norm_besovAnalysisCLM_apply (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace F φ s p q) :
    ‖besovAnalysisCLM F φ s p q u‖ = ‖u‖ :=
  BesovSpace.norm_weightedBlocksₗᵢ u

/-- **Littlewood–Paley dyadic synthesis operator**
`𝒫_{s, p, q} : ℓ^q(ℕ; L^p(E; F)) →L[ℂ] B^s_{p, q}(E; F)` sending a weighted sequence `b` to
`∑_{k = 0}^∞ Δ̃_k (2^{-sk} b_k)` (`\label{thm:brc-besov-sequence-retract}`). -/
def besovSynthesisCLM (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q →L[ℂ] BesovSpace F φ s p q :=
  let toFun (b : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q) : BesovSpace F φ s p q :=
    (besovSynthesis_memBesov_and_norm_le F φ s b
      (exists_besovSynthesis_distr F φ s b).choose_spec).choose
  have hlim (b) : Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
      besovEnlargedBlock F φ k ((((2 : ℝ) ^ (s * k) : ℝ) : ℂ)⁻¹ • (b k : 𝓢'(E, F))))
      atTop (𝓝 (toFun b).toDistr) := by
    rw [(besovSynthesis_memBesov_and_norm_le F φ s b
      (exists_besovSynthesis_distr F φ s b).choose_spec).choose_spec.1]
    exact (exists_besovSynthesis_distr F φ s b).choose_spec
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' b₁ b₂ := BesovSpace.ext <| by
        have hadd : Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
            besovEnlargedBlock F φ k
              ((((2 : ℝ) ^ (s * k) : ℝ) : ℂ)⁻¹ • ((b₁ + b₂) k : 𝓢'(E, F))))
            atTop (𝓝 ((toFun b₁).toDistr + (toFun b₂).toDistr)) := by
          refine ((hlim b₁).add (hlim b₂)).congr fun N ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← map_add, ← smul_add, ← Lp.toTemperedDistribution_add, lp.coeFn_add, Pi.add_apply]
        exact tendsto_nhds_unique (hlim (b₁ + b₂)) hadd
      map_smul' c b := BesovSpace.ext <| by
        have hsmul : Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
            besovEnlargedBlock F φ k
              ((((2 : ℝ) ^ (s * k) : ℝ) : ℂ)⁻¹ • ((c • b) k : 𝓢'(E, F))))
            atTop (𝓝 (c • (toFun b).toDistr)) := by
          refine ((continuous_const_smul c).tendsto _ |>.comp (hlim b)).congr fun N ↦ ?_
          rw [Function.comp_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← map_smul, smul_comm, ← Lp.toTemperedDistribution_smul, lp.coeFn_smul, Pi.smul_apply]
        exact tendsto_nhds_unique (hlim (c • b)) hsmul }
    (besovSynthesisConst F φ s)
    (fun b ↦ (besovSynthesis_memBesov_and_norm_le F φ s b
      (exists_besovSynthesis_distr F φ s b).choose_spec).choose_spec.2)

/-- **Distributional series characterization of `besovSynthesisCLM`
(`\label{thm:brc-besov-sequence-retract}`):** the partial sums
`∑_{k < N} Δ̃_k (2^{-sk} b_k)` converge in `𝓢'(E, F)` to `(besovSynthesisCLM F φ s p q b).toDistr`.
-/
theorem tendsto_sum_besovEnlargedBlock_besovSynthesisCLM (φ : ContDiffBump (0 : E)) (s : ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (b : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
      besovEnlargedBlock F φ k ((((2 : ℝ) ^ (s * k) : ℝ) : ℂ)⁻¹ • (b k : 𝓢'(E, F))))
      atTop (𝓝 (besovSynthesisCLM F φ s p q b).toDistr) := by
  change Tendsto _ atTop (𝓝 ((besovSynthesis_memBesov_and_norm_le F φ s b
    (exists_besovSynthesis_distr F φ s b).choose_spec).choose).toDistr)
  rw [(besovSynthesis_memBesov_and_norm_le F φ s b
    (exists_besovSynthesis_distr F φ s b).choose_spec).choose_spec.1]
  exact (exists_besovSynthesis_distr F φ s b).choose_spec

/-- **Uniform operator norm bound for dyadic synthesis
(`\label{thm:brc-besov-sequence-retract}`(i)):** for fixed `(φ, s)`, the operator norm
`‖besovSynthesisCLM F φ s p q‖` is bounded uniformly across all exponents `1 ≤ p, q ≤ ∞`. -/
theorem exists_norm_besovSynthesisCLM_le (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)],
      ‖besovSynthesisCLM F φ s p q‖ ≤ C :=
  ⟨besovSynthesisConst F φ s, besovSynthesisConst_nonneg F φ s, fun _ _ _ _ ↦
    ContinuousLinearMap.opNorm_le_bound _ (besovSynthesisConst_nonneg F φ s) fun b ↦
      (besovSynthesis_memBesov_and_norm_le F φ s b
        (exists_besovSynthesis_distr F φ s b).choose_spec).choose_spec.2⟩

/-- **Cross-parameter compatibility of dyadic synthesis
(`\label{thm:brc-besov-sequence-retract}`(ii)):** if two weighted sequences represent the same
unweighted sequence of tempered distributions, their dyadic syntheses agree in `𝓢'(E, F)` across
arbitrary `(s₀, p₀, q₀)` and `(s₁, p₁, q₁)`. -/
theorem toDistr_besovSynthesisCLM_eq_of_eq (φ : ContDiffBump (0 : E))
    {s₀ s₁ : ℝ} {p₀ p₁ q₀ q₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]
    [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    {b₀ : lp (fun _ : ℕ ↦ Lp F p₀ (volume : Measure E)) q₀}
    {b₁ : lp (fun _ : ℕ ↦ Lp F p₁ (volume : Measure E)) q₁}
    (hb : ∀ k : ℕ,
      (((2 : ℝ) ^ (s₀ * k) : ℝ) : ℂ)⁻¹ • (b₀ k : 𝓢'(E, F)) =
        (((2 : ℝ) ^ (s₁ * k) : ℝ) : ℂ)⁻¹ • (b₁ k : 𝓢'(E, F))) :
    (besovSynthesisCLM F φ s₀ p₀ q₀ b₀).toDistr =
      (besovSynthesisCLM F φ s₁ p₁ q₁ b₁).toDistr := by
  have h₀ := tendsto_sum_besovEnlargedBlock_besovSynthesisCLM F φ s₀ p₀ q₀ b₀
  have h₁ := tendsto_sum_besovEnlargedBlock_besovSynthesisCLM F φ s₁ p₁ q₁ b₁
  simp_rw [hb] at h₀
  exact tendsto_nhds_unique h₀ h₁

/-- Applying dyadic synthesis directly to `u.weightedBlocks` recovers `u` (the simp-normal form of
the left-inverse retract identity). -/
@[simp, grind =]
theorem besovSynthesisCLM_weightedBlocks (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace F φ s p q) :
    besovSynthesisCLM F φ s p q u.weightedBlocks = u := by
  refine BesovSpace.ext ?_
  have hlim := tendsto_sum_besovEnlargedBlock_besovSynthesisCLM F φ s p q u.weightedBlocks
  have hterm (k : ℕ) :
      besovEnlargedBlock F φ k ((((2 : ℝ) ^ (s * k) : ℝ) : ℂ)⁻¹ •
        ((u.weightedBlocks k : Lp F p (volume : Measure E)) : 𝓢'(E, F))) =
        littlewoodPaleyBlock F φ k u.toDistr := by
    rw [u.coe_weightedBlocks_apply k, smul_smul]
    have hne : (((2 : ℝ) ^ (s * k) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos two_pos _).ne'
    rw [inv_mul_cancel₀ hne, one_smul, besovEnlargedBlock_littlewoodPaleyBlock]
  simp_rw [hterm] at hlim
  exact tendsto_nhds_unique hlim (tendsto_sum_littlewoodPaleyBlock φ u.toDistr)

/-- **Left-inverse retract identity (`\label{thm:brc-besov-sequence-retract}`(ii)):**
`𝒫_{s, p, q} (ℐ_{s, p, q} u) = u` for every `u ∈ B^s_{p, q}(E; F)`. -/
theorem besovSynthesisCLM_besovAnalysisCLM (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace F φ s p q) :
    besovSynthesisCLM F φ s p q (besovAnalysisCLM F φ s p q u) = u := by
  rw [besovAnalysisCLM_apply, besovSynthesisCLM_weightedBlocks]

/-- Operator-composition form of the analysis–synthesis retract identity:
`besovSynthesisCLM ∘L besovAnalysisCLM = id`. -/
@[simp]
theorem besovSynthesisCLM_comp_besovAnalysisCLM (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    (besovSynthesisCLM F φ s p q).comp (besovAnalysisCLM F φ s p q) =
      ContinuousLinearMap.id ℂ _ := by
  ext1 u
  exact besovSynthesisCLM_besovAnalysisCLM F φ s p q u

/-- Compatible sum-space analysis map from `B^{s₀}_{p, q₀} + B^{s₁}_{p, q₁}` into the sum space of
the weighted sequence couple `(ℓ^{q₀}_{s₀}(L^p), ℓ^{q₁}_{s₁}(L^p))`. -/
def besovSumToWeightedLp (φ : ContDiffBump (0 : E)) (s₀ s₁ : ℝ) (p q₀ q₁ : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] :
    (besovCouple F φ s₀ s₁ p p q₀ q₁).SumSpace →L[ℂ]
      (CompatibleCouple.weightedLp ℂ (Lp F p (volume : Measure E)) q₀ q₁ s₀ s₁).SumSpace :=
  (besovCouple F φ s₀ s₁ p p q₀ q₁).sumLift
    ((CompatibleCouple.weightedLp ℂ (Lp F p (volume : Measure E)) q₀ q₁ s₀ s₁).fstToSum.comp
      (besovAnalysisCLM F φ s₀ p q₀))
    ((CompatibleCouple.weightedLp ℂ (Lp F p (volume : Measure E)) q₀ q₁ s₀ s₁).sndToSum.comp
      (besovAnalysisCLM F φ s₁ p q₁))
    fun x ↦ CompatibleCouple.sumSpace_ext _ <| funext fun j ↦ by
      simp only [ContinuousLinearMap.comp_apply, CompatibleCouple.sumSpaceEmbed_fstToSum,
        CompatibleCouple.sumSpaceEmbed_sndToSum, CompatibleCouple.weightedLp_embed₀_apply,
        CompatibleCouple.weightedLp_embed₁_apply, besovAnalysisCLM_apply,
        BesovSpace.weightedBlocks_apply, smul_smul, Complex.coe_algebraMap]
      have hne₀ : (((2 : ℝ) ^ (s₀ * j) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos two_pos _).ne'
      have hne₁ : (((2 : ℝ) ^ (s₁ * j) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos two_pos _).ne'
      rw [inv_mul_cancel₀ hne₀, inv_mul_cancel₀ hne₁, one_smul, one_smul]
      have hx := (besovCouple F φ s₀ s₁ p p q₀ q₁).embed₀_interFst x
      rw [besovCouple_embed₀_apply, besovCouple_embed₁_apply] at hx
      exact BesovSpace.block_eq_of_toDistr_eq hx j

@[simp, grind =]
theorem besovSumToWeightedLp_fstToSum (φ : ContDiffBump (0 : E)) (s₀ s₁ : ℝ) (p q₀ q₁ : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] (u : BesovSpace F φ s₀ p q₀) :
    besovSumToWeightedLp F φ s₀ s₁ p q₀ q₁
        ((besovCouple F φ s₀ s₁ p p q₀ q₁).fstToSum u) =
      (CompatibleCouple.weightedLp ℂ (Lp F p (volume : Measure E)) q₀ q₁ s₀ s₁).fstToSum
        (besovAnalysisCLM F φ s₀ p q₀ u) :=
  (besovCouple F φ s₀ s₁ p p q₀ q₁).sumLift_fstToSum _ _ _ u

@[simp, grind =]
theorem besovSumToWeightedLp_sndToSum (φ : ContDiffBump (0 : E)) (s₀ s₁ : ℝ) (p q₀ q₁ : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] (u : BesovSpace F φ s₁ p q₁) :
    besovSumToWeightedLp F φ s₀ s₁ p q₀ q₁
        ((besovCouple F φ s₀ s₁ p p q₀ q₁).sndToSum u) =
      (CompatibleCouple.weightedLp ℂ (Lp F p (volume : Measure E)) q₀ q₁ s₀ s₁).sndToSum
        (besovAnalysisCLM F φ s₁ p q₁ u) :=
  (besovCouple F φ s₀ s₁ p p q₀ q₁).sumLift_sndToSum _ _ _ u

/-- **Distributional block compatibility of `besovSumToWeightedLp`
(`\label{thm:brc-besov-sequence-retract}`):** the `j`-th coordinate of the embedded sequence
associated to `z ∈ B^{s₀}_{p, q₀} + B^{s₁}_{p, q₁}` equals the `j`-th Littlewood–Paley block of
the underlying tempered distribution of `z`. -/
theorem coe_sumSpaceEmbed_besovSumToWeightedLp (φ : ContDiffBump (0 : E))
    {s₀ s₁ : ℝ} {p q₀ q₁ : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    (z : (besovCouple F φ s₀ s₁ p p q₀ q₁).SumSpace) (j : ℕ) :
    (((CompatibleCouple.weightedLp ℂ (Lp F p (volume : Measure E)) q₀ q₁ s₀ s₁).sumSpaceEmbed
        (besovSumToWeightedLp F φ s₀ s₁ p q₀ q₁ z) j : Lp F p (volume : Measure E)) : 𝓢'(E, F)) =
      littlewoodPaleyBlock F φ j ((besovCouple F φ s₀ s₁ p p q₀ q₁).sumSpaceEmbed z) := by
  obtain ⟨u₀, u₁, rfl⟩ :=
    (besovCouple F φ s₀ s₁ p p q₀ q₁).exists_fstToSum_add_sndToSum_eq z
  simp only [map_add, besovSumToWeightedLp_fstToSum, besovSumToWeightedLp_sndToSum,
    CompatibleCouple.sumSpaceEmbed_fstToSum, CompatibleCouple.sumSpaceEmbed_sndToSum,
    Pi.add_apply, CompatibleCouple.weightedLp_embed₀_apply,
    CompatibleCouple.weightedLp_embed₁_apply, besovAnalysisCLM_apply,
    BesovSpace.weightedBlocks_apply, smul_smul, besovCouple_embed₀_apply,
    besovCouple_embed₁_apply, Complex.coe_algebraMap]
  have hne₀ : (((2 : ℝ) ^ (s₀ * j) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos two_pos _).ne'
  have hne₁ : (((2 : ℝ) ^ (s₁ * j) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos two_pos _).ne'
  rw [inv_mul_cancel₀ hne₀, inv_mul_cancel₀ hne₁, one_smul, one_smul,
    Lp.toTemperedDistribution_add, BesovSpace.coe_block, BesovSpace.coe_block]

/-- Compatible sum-space synthesis map from `(ℓ^{q₀}_{s₀}(L^p), ℓ^{q₁}_{s₁}(L^p))` back into
`B^{s₀}_{p, q₀} + B^{s₁}_{p, q₁}`. -/
def weightedLpToBesovSum (φ : ContDiffBump (0 : E)) (s₀ s₁ : ℝ) (p q₀ q₁ : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] :
    (CompatibleCouple.weightedLp ℂ (Lp F p (volume : Measure E)) q₀ q₁ s₀ s₁).SumSpace →L[ℂ]
      (besovCouple F φ s₀ s₁ p p q₀ q₁).SumSpace :=
  (CompatibleCouple.weightedLp ℂ (Lp F p (volume : Measure E)) q₀ q₁ s₀ s₁).sumLift
    ((besovCouple F φ s₀ s₁ p p q₀ q₁).fstToSum.comp (besovSynthesisCLM F φ s₀ p q₀))
    ((besovCouple F φ s₀ s₁ p p q₀ q₁).sndToSum.comp (besovSynthesisCLM F φ s₁ p q₁))
    fun x ↦ CompatibleCouple.sumSpace_ext _ <| by
      simp only [ContinuousLinearMap.comp_apply, CompatibleCouple.sumSpaceEmbed_fstToSum,
        CompatibleCouple.sumSpaceEmbed_sndToSum, besovCouple_embed₀_apply, besovCouple_embed₁_apply]
      refine toDistr_besovSynthesisCLM_eq_of_eq F φ fun k ↦ ?_
      have hx := congrFun
        ((CompatibleCouple.weightedLp ℂ (Lp F p (volume : Measure E)) q₀ q₁ s₀ s₁).embed₀_interFst
          x) k
      simp only [CompatibleCouple.weightedLp_embed₀_apply,
        CompatibleCouple.weightedLp_embed₁_apply, Complex.coe_algebraMap] at hx
      rw [← Lp.toTemperedDistribution_smul, ← Lp.toTemperedDistribution_smul]
      exact congrArg Lp.toTemperedDistribution hx

@[simp, grind =]
theorem weightedLpToBesovSum_fstToSum (φ : ContDiffBump (0 : E)) (s₀ s₁ : ℝ) (p q₀ q₁ : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    (b : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q₀) :
    weightedLpToBesovSum F φ s₀ s₁ p q₀ q₁
        ((CompatibleCouple.weightedLp ℂ (Lp F p (volume : Measure E)) q₀ q₁ s₀ s₁).fstToSum b) =
      (besovCouple F φ s₀ s₁ p p q₀ q₁).fstToSum (besovSynthesisCLM F φ s₀ p q₀ b) :=
  (CompatibleCouple.weightedLp ℂ (Lp F p (volume : Measure E)) q₀ q₁ s₀ s₁).sumLift_fstToSum
    _ _ _ b

@[simp, grind =]
theorem weightedLpToBesovSum_sndToSum (φ : ContDiffBump (0 : E)) (s₀ s₁ : ℝ) (p q₀ q₁ : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    (b : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q₁) :
    weightedLpToBesovSum F φ s₀ s₁ p q₀ q₁
        ((CompatibleCouple.weightedLp ℂ (Lp F p (volume : Measure E)) q₀ q₁ s₀ s₁).sndToSum b) =
      (besovCouple F φ s₀ s₁ p p q₀ q₁).sndToSum (besovSynthesisCLM F φ s₁ p q₁ b) :=
  (CompatibleCouple.weightedLp ℂ (Lp F p (volume : Measure E)) q₀ q₁ s₀ s₁).sumLift_sndToSum
    _ _ _ b

/-- `weightedLpToBesovSum` is a left inverse of `besovSumToWeightedLp` on the sum space. -/
theorem leftInverse_weightedLpToBesovSum (φ : ContDiffBump (0 : E)) (s₀ s₁ : ℝ) (p q₀ q₁ : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] :
    Function.LeftInverse
      (weightedLpToBesovSum F φ s₀ s₁ p q₀ q₁)
      (besovSumToWeightedLp F φ s₀ s₁ p q₀ q₁) :=
  CompatibleCouple.leftInverse_of_leftInverse
    (I := (besovSumToWeightedLp F φ s₀ s₁ p q₀ q₁).toLinearMap)
    (P := (weightedLpToBesovSum F φ s₀ s₁ p q₀ q₁).toLinearMap)
    (besovSumToWeightedLp_fstToSum F φ s₀ s₁ p q₀ q₁)
    (besovSumToWeightedLp_sndToSum F φ s₀ s₁ p q₀ q₁)
    (weightedLpToBesovSum_fstToSum F φ s₀ s₁ p q₀ q₁)
    (weightedLpToBesovSum_sndToSum F φ s₀ s₁ p q₀ q₁)
    (besovSynthesisCLM_besovAnalysisCLM F φ s₀ p q₀)
    (besovSynthesisCLM_besovAnalysisCLM F φ s₁ p q₁)

end AnalysisSynthesisRetract

/-! ### 3. Non-Degenerate Couple and Retract Witness (`\label{prop:brc-retract-witness}`) -/

section RetractWitnesses

/-- **Non-degenerate couple and analysis–synthesis retract witness
(`\label{prop:brc-retract-witness}`):** for any radial bump `φ : ContDiffBump (0 : ℝ)`, any
regularities `s₀, s₁ : ℝ`, and any exponents `1 ≤ p, q₀, q₁ ≤ ∞`, there exists a nonzero Schwartz
function `f ∈ 𝓢(ℝ, ℂ)` realizing an element `x` of the intersection space
`B^{s₀}_{p, q₀}(ℝ; ℂ) ∩ B^{s₁}_{p, q₁}(ℝ; ℂ)` with strictly positive intersection norm, strictly
positive analysis image, and exact synthesis reconstruction on the sum space. -/
theorem exists_ne_zero_besovCouple_inter_and_retract (φ : ContDiffBump (0 : ℝ))
    (s₀ s₁ : ℝ) (p q₀ q₁ : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] :
    ∃ (f : 𝓢(ℝ, ℂ)) (x : (besovCouple ℂ φ s₀ s₁ p p q₀ q₁).inter),
      (besovCouple ℂ φ s₀ s₁ p p q₀ q₁).embed₀
          ((besovCouple ℂ φ s₀ s₁ p p q₀ q₁).interFst x) = (f : 𝓢'(ℝ, ℂ)) ∧
        0 < ‖x‖ ∧
        0 < ‖besovAnalysisCLM ℂ φ s₀ p q₀ ((besovCouple ℂ φ s₀ s₁ p p q₀ q₁).interFst x)‖ ∧
        weightedLpToBesovSum ℂ φ s₀ s₁ p q₀ q₁
          (besovSumToWeightedLp ℂ φ s₀ s₁ p q₀ q₁
            ((besovCouple ℂ φ s₀ s₁ p p q₀ q₁).fstToSum
              ((besovCouple ℂ φ s₀ s₁ p p q₀ q₁).interFst x))) =
          (besovCouple ℂ φ s₀ s₁ p p q₀ q₁).fstToSum
            ((besovCouple ℂ φ s₀ s₁ p p q₀ q₁).interFst x) := by
  let C := besovCouple ℂ φ s₀ s₁ p p q₀ q₁
  obtain ⟨f, hf⟩ := BesovSpace.exists_ne_zero_real_complex φ s₀ p q₀
  let u₀ : BesovSpace ℂ φ s₀ p q₀ := SchwartzMap.toBesovSpaceCLM ℂ φ s₀ p q₀ f
  let u₁ : BesovSpace ℂ φ s₁ p q₁ := SchwartzMap.toBesovSpaceCLM ℂ φ s₁ p q₁ f
  have hmem : (u₀, u₁) ∈ C.inter := by
    rw [CompatibleCouple.mem_inter_iff, besovCouple_embed₀_apply, besovCouple_embed₁_apply,
      SchwartzMap.toDistr_toBesovSpaceCLM, SchwartzMap.toDistr_toBesovSpaceCLM]
  let x : C.inter := ⟨(u₀, u₁), hmem⟩
  refine ⟨f, x, ?_, ?_, ?_, ?_⟩
  · simp [C, x, u₀]
  · have hle : ‖u₀‖ ≤ ‖x‖ := by
      simpa only [CompatibleCouple.interFst_apply] using C.norm_interFst_le x
    exact hf.trans_le hle
  · simpa only [norm_besovAnalysisCLM_apply, CompatibleCouple.interFst_apply] using hf
  · exact leftInverse_weightedLpToBesovSum ℂ φ s₀ s₁ p q₀ q₁ _

end RetractWitnesses

end HarmonicAnalysis
