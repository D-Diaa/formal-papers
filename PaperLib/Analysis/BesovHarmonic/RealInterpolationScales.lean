module

public import PaperLib.Analysis.BesovHarmonic.BesovRetractCouples
public import PaperLib.Analysis.FunctionalSpaces.BesselLift

import PaperLib.Analysis.Interpolation.Reiteration
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Real Interpolation Scales for Besov, Bessel-Potential, and Open-Domain Besov Spaces

Let `E` be a finite-dimensional real inner product space with Lebesgue measure, `F` be a complex
Banach space, and `φ : ContDiffBump (0 : E)` be a radial bump generating the inhomogeneous
Littlewood–Paley partition `(Δ_j)_{j ≥ 0}` and Besov spaces `B^s_{p, q}(E; F)`. Building on the
compatible couples and Littlewood–Paley analysis–synthesis retract in
`PaperLib.Analysis.BesovHarmonic.BesovRetractCouples`, this module establishes Peetre's real
`K`-method interpolation theory across Besov, Bessel-potential Sobolev, and open-domain Besov
scales unconditionally under standard Lean axioms:

1. **Peetre real `K`-method interpolation of Besov spaces (`besovKMethodEquiv`)**: for `s₀ ≠ s₁`,
   `θ ∈ (0, 1)`, and `1 ≤ p, q₀, q₁, q ≤ ∞`,
   `(B^{s₀}_{p, q₀}(E; F), B^{s₁}_{p, q₁}(E; F))_{θ, q} ≃L[ℂ] B^{(1 - θ)s₀ + θ s₁}_{p, q}(E; F)`
   preserving underlying tempered distributions.
2. **Peetre real `K`-method interpolation of Bessel-potential Sobolev spaces
   (`besselPotentialKMethodEquiv`, `hilbertSobolevKMethodEquiv`)**: Lions–Peetre reiteration on
   the ambient Besov couple yields
   `(H^{s₀, p}(E, F), H^{s₁, p}(E, F))_{θ, q} ≃L[ℂ] B^{(1 - θ)s₀ + θ s₁}_{p, q}(E; F)`, and at
   `p = q = 2` for complex Hilbert `F` gives
   `(H^{s₀}(E, F), H^{s₁}(E, F))_{θ, 2} ≃L[ℂ] H^{(1 - θ)s₀ + θ s₁}(E, F)`.
3. **Open-domain Besov real interpolation under extension retracts (`domainBesovKMethodEquiv`)**:
   compatible endpoint extension operators `ℰ₀, ℰ₁` right-inverse to `BesovSpaceOn.quotientCLM`
   induce `(B^{s₀}_{p, q₀}(Ω; F), B^{s₁}_{p, q₁}(Ω; F))_{θ, q} ≃L[ℂ]
   B^{(1 - θ)s₀ + θ s₁}_{p, q}(Ω; F)` preserving open-domain distributions.
4. **Real interpolation scale witnesses**: nontrivial Schwartz witness in
   `(H^0(ℝ, ℂ), H^2(ℝ, ℂ))_{1/2, 2} ≃L[ℂ] H^1(ℝ, ℂ)`, and a lacunary dyadic strictness witness
   showing `(H^0(ℝ, ℂ), H^2(ℝ, ℂ))_{1/2, 1} ≃L[ℂ] B^1_{2, 1}(ℝ; ℂ)` embeds strictly into
   `H^1(ℝ, ℂ)`.

## Main declarations

* `HarmonicAnalysis.besovKMethodEquiv`, `HarmonicAnalysis.toDistr_besovKMethodEquiv`,
  `HarmonicAnalysis.sumSpaceEmbed_toSumₗ_besovKMethodEquiv_symm`.
* `HarmonicAnalysis.besselPotentialKMethodEquiv`,
  `HarmonicAnalysis.toDistr_besselPotentialKMethodEquiv`,
  `HarmonicAnalysis.sumSpaceEmbed_toSumₗ_besselPotentialKMethodEquiv_symm`,
  `HarmonicAnalysis.hilbertSobolevKMethodEquiv`,
  `HarmonicAnalysis.toDistr_hilbertSobolevKMethodEquiv`,
  `HarmonicAnalysis.sumSpaceEmbed_toSumₗ_hilbertSobolevKMethodEquiv_symm`.
* `HarmonicAnalysis.domainBesovKMethodEquiv`,
  `HarmonicAnalysis.toDistrOnPointwiseCLM_domainBesovKMethodEquiv`,
  `HarmonicAnalysis.sumSpaceEmbed_toSumₗ_domainBesovKMethodEquiv_symm`.
* `HarmonicAnalysis.exists_ne_zero_hilbertSobolevKMethod_witness`,
  `HarmonicAnalysis.exists_hilbertSobolev_not_mem_besselPotentialKMethod_one`,
  `HarmonicAnalysis.not_surjective_besselPotentialKMethod_one_to_hilbert`.
-/

public section

noncomputable section

open Complex Filter FourierTransform MeasureTheory Metric Set TemperedDistribution TopologicalSpace
  Topology
open scoped BesselPotentialSpace ContDiff Distributions ENNReal NNReal SchwartzMap

namespace HarmonicAnalysis

open TauCeti

/-! ### 1. Peetre Real `K`-Method Interpolation of Besov Spaces
(`\label{thm:ris-real-interp-besov}`) -/

section BesovRealInterpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private def besovKMethodAnalysis (φ : ContDiffBump (0 : E)) (s₀ s₁ θ : ℝ) (p q₀ q₁ q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q)] :
    (besovCouple F φ s₀ s₁ p p q₀ q₁).KMethodSpace θ q →L[ℂ]
      (CompatibleCouple.weightedLp ℂ (Lp F p (volume : Measure E)) q₀ q₁ s₀ s₁).KMethodSpace θ q :=
  CompatibleCouple.KMethodSpace.map (besovSumToWeightedLp F φ s₀ s₁ p q₀ q₁).toLinearMap
    (besovSumToWeightedLp_fstToSum F φ s₀ s₁ p q₀ q₁)
    (besovSumToWeightedLp_sndToSum F φ s₀ s₁ p q₀ q₁)

private def besovKMethodSynthesis (φ : ContDiffBump (0 : E)) (s₀ s₁ θ : ℝ) (p q₀ q₁ q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q)] :
    (CompatibleCouple.weightedLp ℂ (Lp F p (volume : Measure E)) q₀ q₁ s₀ s₁).KMethodSpace θ q →L[ℂ]
      (besovCouple F φ s₀ s₁ p p q₀ q₁).KMethodSpace θ q :=
  CompatibleCouple.KMethodSpace.map (weightedLpToBesovSum F φ s₀ s₁ p q₀ q₁).toLinearMap
    (weightedLpToBesovSum_fstToSum F φ s₀ s₁ p q₀ q₁)
    (weightedLpToBesovSum_sndToSum F φ s₀ s₁ p q₀ q₁)

private theorem leftInverse_besovKMethodSynthesis (φ : ContDiffBump (0 : E)) (s₀ s₁ θ : ℝ)
    (p q₀ q₁ q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q)] :
    Function.LeftInverse
      (besovKMethodSynthesis F φ s₀ s₁ θ p q₀ q₁ q)
      (besovKMethodAnalysis F φ s₀ s₁ θ p q₀ q₁ q) :=
  CompatibleCouple.KMethodSpace.leftInverse_map _ _ _ _ _ _
    (leftInverse_weightedLpToBesovSum F φ s₀ s₁ p q₀ q₁)

private def besovKMethodToSpace (φ : ContDiffBump (0 : E)) {s₀ s₁ : ℝ} (hs : s₀ ≠ s₁)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (p q₀ q₁ q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q)] :
    (besovCouple F φ s₀ s₁ p p q₀ q₁).KMethodSpace θ q →L[ℂ]
      BesovSpace F φ ((1 - θ) * s₀ + θ * s₁) p q :=
  let e_seq :=
    CompatibleCouple.weightedLpKMethodEquiv (𝕜 := ℂ) (A := Lp F p (volume : Measure E))
      (q₀ := q₀) (q₁ := q₁) (q := q) hs hθ
  LinearMap.mkContinuous
    { toFun x :=
        ⟨(besovCouple F φ s₀ s₁ p p q₀ q₁).sumSpaceEmbed (CompatibleCouple.KMethodSpace.toSumₗ x),
          e_seq (besovKMethodAnalysis F φ s₀ s₁ θ p q₀ q₁ q x), fun j ↦ by
            rw [CompatibleCouple.weightedLpKMethodEquiv_apply hs hθ,
              Lp.toTemperedDistribution_smul]
            congr 1
            simpa only [besovKMethodAnalysis, CompatibleCouple.KMethodSpace.toSumₗ_map,
              ContinuousLinearMap.coe_coe] using
              coe_sumSpaceEmbed_besovSumToWeightedLp F φ
                (CompatibleCouple.KMethodSpace.toSumₗ x) j⟩
      map_add' _ _ := BesovSpace.ext (by simp)
      map_smul' _ _ := BesovSpace.ext (by simp) }
    ‖e_seq.toContinuousLinearMap.comp (besovKMethodAnalysis F φ s₀ s₁ θ p q₀ q₁ q)‖
    fun x ↦ by
      rw [← BesovSpace.norm_weightedBlocks]
      exact (e_seq.toContinuousLinearMap.comp
        (besovKMethodAnalysis F φ s₀ s₁ θ p q₀ q₁ q)).le_opNorm x

private def besovKMethodFromSpace (φ : ContDiffBump (0 : E)) {s₀ s₁ : ℝ} (hs : s₀ ≠ s₁)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (p q₀ q₁ q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q)] :
    BesovSpace F φ ((1 - θ) * s₀ + θ * s₁) p q →L[ℂ]
      (besovCouple F φ s₀ s₁ p p q₀ q₁).KMethodSpace θ q :=
  (besovKMethodSynthesis F φ s₀ s₁ θ p q₀ q₁ q).comp
    ((CompatibleCouple.weightedLpKMethodEquiv (𝕜 := ℂ) (A := Lp F p (volume : Measure E))
        (q₀ := q₀) (q₁ := q₁) (q := q) hs hθ).symm.toContinuousLinearMap.comp
      (besovAnalysisCLM F φ ((1 - θ) * s₀ + θ * s₁) p q))

private theorem besovKMethodFromSpace_toSpace (φ : ContDiffBump (0 : E)) {s₀ s₁ : ℝ} (hs : s₀ ≠ s₁)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (p q₀ q₁ q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q)]
    (x : (besovCouple F φ s₀ s₁ p p q₀ q₁).KMethodSpace θ q) :
    besovKMethodFromSpace F φ hs hθ p q₀ q₁ q (besovKMethodToSpace F φ hs hθ p q₀ q₁ q x) = x := by
  simp only [besovKMethodFromSpace, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    besovAnalysisCLM_apply]
  have hwb : (besovKMethodToSpace F φ hs hθ p q₀ q₁ q x).weightedBlocks =
      CompatibleCouple.weightedLpKMethodEquiv hs hθ
        (besovKMethodAnalysis F φ s₀ s₁ θ p q₀ q₁ q x) := rfl
  rw [hwb, ContinuousLinearEquiv.symm_apply_apply]
  exact leftInverse_besovKMethodSynthesis F φ s₀ s₁ θ p q₀ q₁ q x

private theorem besovKMethodToSpace_fromSpace (φ : ContDiffBump (0 : E)) {s₀ s₁ : ℝ} (hs : s₀ ≠ s₁)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (p q₀ q₁ q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q)]
    (u : BesovSpace F φ ((1 - θ) * s₀ + θ * s₁) p q) :
    besovKMethodToSpace F φ hs hθ p q₀ q₁ q (besovKMethodFromSpace F φ hs hθ p q₀ q₁ q u) = u := by
  let C := besovCouple F φ s₀ s₁ p p q₀ q₁
  let D := CompatibleCouple.weightedLp ℂ (Lp F p (volume : Measure E)) q₀ q₁ s₀ s₁
  refine BesovSpace.ext ?_
  change C.sumSpaceEmbed
    (CompatibleCouple.KMethodSpace.toSumₗ (besovKMethodFromSpace F φ hs hθ p q₀ q₁ q u)) = u.toDistr
  set w : D.SumSpace := CompatibleCouple.KMethodSpace.toSumₗ
    ((CompatibleCouple.weightedLpKMethodEquiv (𝕜 := ℂ) (A := Lp F p (volume : Measure E))
      (q₀ := q₀) (q₁ := q₁) (q := q) hs hθ).symm (besovAnalysisCLM F φ _ p q u))
  have hP : C.sumSpaceEmbed
      (CompatibleCouple.KMethodSpace.toSumₗ (besovKMethodFromSpace F φ hs hθ p q₀ q₁ q u)) =
      C.sumSpaceEmbed (weightedLpToBesovSum F φ s₀ s₁ p q₀ q₁ w) := by
    simp only [besovKMethodFromSpace, ContinuousLinearMap.comp_apply, besovKMethodSynthesis,
      CompatibleCouple.KMethodSpace.toSumₗ_map, ContinuousLinearMap.coe_coe,
      ContinuousLinearEquiv.coe_coe, w]
  rw [hP]
  obtain ⟨b₀, b₁, hwb⟩ := D.exists_fstToSum_add_sndToSum_eq w
  have hlim₀ := tendsto_sum_besovEnlargedBlock_besovSynthesisCLM F φ s₀ p q₀ b₀
  have hlim₁ := tendsto_sum_besovEnlargedBlock_besovSynthesisCLM F φ s₁ p q₁ b₁
  have hsum_lim : Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
      littlewoodPaleyBlock F φ k u.toDistr) atTop
      (𝓝 (C.sumSpaceEmbed (weightedLpToBesovSum F φ s₀ s₁ p q₀ q₁ w))) := by
    have hPw : C.sumSpaceEmbed (weightedLpToBesovSum F φ s₀ s₁ p q₀ q₁ w) =
        (besovSynthesisCLM F φ s₀ p q₀ b₀).toDistr +
          (besovSynthesisCLM F φ s₁ p q₁ b₁).toDistr := by
      rw [← hwb, map_add, weightedLpToBesovSum_fstToSum, weightedLpToBesovSum_sndToSum,
        map_add, C.sumSpaceEmbed_fstToSum, C.sumSpaceEmbed_sndToSum,
        besovCouple_embed₀_apply, besovCouple_embed₁_apply]
    rw [hPw]
    refine (hlim₀.add hlim₁).congr fun N ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← map_add, ← Lp.toTemperedDistribution_smul, ← Lp.toTemperedDistribution_smul,
      ← Lp.toTemperedDistribution_add]
    have hwk : D.sumSpaceEmbed w k = u.block k := by
      have h1 := CompatibleCouple.sumSpaceEmbed_toSumₗ_weightedLpKMethodEquiv_symm_apply
        (𝕜 := ℂ) (A := Lp F p (volume : Measure E)) (q₀ := q₀) (q₁ := q₁) (q := q)
        hs hθ (besovAnalysisCLM F φ _ p q u) k
      simp only [besovAnalysisCLM_apply, BesovSpace.weightedBlocks_apply, Complex.coe_algebraMap,
        smul_smul] at h1
      have hne : (((2 : ℝ) ^ (((1 - θ) * s₀ + θ * s₁) * k) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos two_pos _).ne'
      rw [inv_mul_cancel₀ hne, one_smul] at h1
      simpa only [w, D, besovAnalysisCLM_apply] using h1
    have hdecomp :
        (((2 : ℝ) ^ (s₀ * k) : ℝ) : ℂ)⁻¹ • b₀ k +
          (((2 : ℝ) ^ (s₁ * k) : ℝ) : ℂ)⁻¹ • b₁ k = u.block k := by
      rw [← hwk, ← hwb, map_add, D.sumSpaceEmbed_fstToSum, D.sumSpaceEmbed_sndToSum,
        Pi.add_apply, CompatibleCouple.weightedLp_embed₀_apply,
        CompatibleCouple.weightedLp_embed₁_apply]
      simp only [Complex.coe_algebraMap]
    rw [hdecomp, BesovSpace.coe_block, besovEnlargedBlock_littlewoodPaleyBlock]
  exact tendsto_nhds_unique hsum_lim (tendsto_sum_littlewoodPaleyBlock φ u.toDistr)

/-- **Peetre real `K`-method interpolation of Besov spaces (`\label{thm:ris-real-interp-besov}`):**
for `s₀ ≠ s₁`, `θ ∈ (0, 1)`, and `1 ≤ p, q₀, q₁, q ≤ ∞`,
`(B^{s₀}_{p, q₀}(E; F), B^{s₁}_{p, q₁}(E; F))_{θ, q} ≃L[ℂ] B^{(1 - θ)s₀ + θ s₁}_{p, q}(E; F)`
preserving the underlying tempered distribution. -/
def besovKMethodEquiv (φ : ContDiffBump (0 : E)) {s₀ s₁ : ℝ} (hs : s₀ ≠ s₁)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (p q₀ q₁ q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q)] :
    (besovCouple F φ s₀ s₁ p p q₀ q₁).KMethodSpace θ q ≃L[ℂ]
      BesovSpace F φ ((1 - θ) * s₀ + θ * s₁) p q :=
  ContinuousLinearEquiv.equivOfInverse
    (besovKMethodToSpace F φ hs hθ p q₀ q₁ q)
    (besovKMethodFromSpace F φ hs hθ p q₀ q₁ q)
    (besovKMethodFromSpace_toSpace F φ hs hθ p q₀ q₁ q)
    (besovKMethodToSpace_fromSpace F φ hs hθ p q₀ q₁ q)

/-- `besovKMethodEquiv` preserves the underlying tempered distribution. -/
@[simp, grind =]
theorem toDistr_besovKMethodEquiv (φ : ContDiffBump (0 : E)) {s₀ s₁ : ℝ} (hs : s₀ ≠ s₁)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (p q₀ q₁ q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q)]
    (x : (besovCouple F φ s₀ s₁ p p q₀ q₁).KMethodSpace θ q) :
    (besovKMethodEquiv F φ hs hθ p q₀ q₁ q x).toDistr =
      (besovCouple F φ s₀ s₁ p p q₀ q₁).sumSpaceEmbed (CompatibleCouple.KMethodSpace.toSumₗ x) := by
  rw [besovKMethodEquiv, ContinuousLinearEquiv.equivOfInverse_apply]
  rfl

/-- The inverse of `besovKMethodEquiv` preserves the underlying tempered distribution. -/
@[simp, grind =]
theorem sumSpaceEmbed_toSumₗ_besovKMethodEquiv_symm (φ : ContDiffBump (0 : E))
    {s₀ s₁ : ℝ} (hs : s₀ ≠ s₁) {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (p q₀ q₁ q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q)]
    (u : BesovSpace F φ ((1 - θ) * s₀ + θ * s₁) p q) :
    (besovCouple F φ s₀ s₁ p p q₀ q₁).sumSpaceEmbed
        (CompatibleCouple.KMethodSpace.toSumₗ
          ((besovKMethodEquiv F φ hs hθ p q₀ q₁ q).symm u)) = u.toDistr := by
  have h := congrArg BesovSpace.toDistr
    ((besovKMethodEquiv F φ hs hθ p q₀ q₁ q).apply_symm_apply u)
  rwa [toDistr_besovKMethodEquiv] at h

end BesovRealInterpolation

/-! ### 2. Peetre Real `K`-Method Interpolation of Bessel-Potential Spaces
(`\label{thm:ris-real-interp-sobolev}`) -/

section BesselPotentialRealInterpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section BanachRange

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private def besselToBesovSum (φ : ContDiffBump (0 : E)) {σ₀ σ₁ s : ℝ} (hσ : σ₀ ≠ σ₁)
    {α : ℝ} (hα : α ∈ Ioo 0 1) (hs : (1 - α) * σ₀ + α * σ₁ = s) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    H^{s, p}(E, F) →L[ℂ] (besovCouple F φ σ₀ σ₁ p p 1 1).SumSpace :=
  CompatibleCouple.KMethodSpace.toSum.comp <|
    (besovKMethodEquiv F φ hσ hα p 1 1 ∞).symm.toContinuousLinearMap.comp <|
      (BesovSpace.copyEquiv F φ p ∞ hs.symm).toContinuousLinearEquiv.toContinuousLinearMap.comp <|
        BesselPotentialSpace.toBesovSpace φ

private theorem sumSpaceEmbed_besselToBesovSum (φ : ContDiffBump (0 : E)) {σ₀ σ₁ s : ℝ}
    (hσ : σ₀ ≠ σ₁) {α : ℝ} (hα : α ∈ Ioo 0 1) (hs : (1 - α) * σ₀ + α * σ₁ = s)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : H^{s, p}(E, F)) :
    (besovCouple F φ σ₀ σ₁ p p 1 1).sumSpaceEmbed
        (besselToBesovSum F φ hσ hα hs p u) = u.toDistr := by
  simp only [besselToBesovSum, ContinuousLinearMap.comp_apply,
    CompatibleCouple.KMethodSpace.toSum_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    sumSpaceEmbed_toSumₗ_besovKMethodEquiv_symm, BesovSpace.toDistr_copyEquiv,
    BesselPotentialSpace.toDistr_toBesovSpace]

private theorem besselToBesovSum_injective (φ : ContDiffBump (0 : E)) {σ₀ σ₁ s : ℝ}
    (hσ : σ₀ ≠ σ₁) {α : ℝ} (hα : α ∈ Ioo 0 1) (hs : (1 - α) * σ₀ + α * σ₁ = s)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (besselToBesovSum F φ hσ hα hs p) := by
  intro u₁ u₂ h
  refine BesselPotentialSpace.toDistrCLM_injective (E := E) (F := F) (s := s) (p := p) ?_
  rw [BesselPotentialSpace.toDistrCLM_apply, BesselPotentialSpace.toDistrCLM_apply,
    ← sumSpaceEmbed_besselToBesovSum F φ hσ hα hs p u₁,
    ← sumSpaceEmbed_besselToBesovSum F φ hσ hα hs p u₂, h]

private theorem isClassC_besselToBesovSum (φ : ContDiffBump (0 : E)) {σ₀ σ₁ s : ℝ}
    (hσ : σ₀ ≠ σ₁) {α : ℝ} (hα : α ∈ Ioo 0 1) (hs : (1 - α) * σ₀ + α * σ₁ = s)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (besovCouple F φ σ₀ σ₁ p p 1 1).IsClassC α (besselToBesovSum F φ hσ hα hs p) := by
  let C := besovCouple F φ σ₀ σ₁ p p 1 1
  have hinj := besselToBesovSum_injective F φ hσ hα hs p
  refine C.isClassC_iff.2 ⟨?_, ?_⟩
  · refine C.isClassCK_iff_exists_toKMethodSpaceTop.2
      ⟨hinj,
        (besovKMethodEquiv F φ hσ hα p 1 1 ∞).symm.toContinuousLinearMap.comp <|
          (BesovSpace.copyEquiv F φ p ∞
            hs.symm).toContinuousLinearEquiv.toContinuousLinearMap.comp <|
            BesselPotentialSpace.toBesovSpace φ,
        fun u ↦ by simp only [besselToBesovSum, ContinuousLinearMap.comp_apply]⟩
  · refine (C.isClassCJ_iff_exists_ofKMethodSpaceOne hα).2 ⟨hinj, ?_, fun w ↦ ?_⟩
    · exact BesovSpace.toBesselPotentialSpace.comp <|
        (BesovSpace.copyEquiv F φ p 1 hs).toContinuousLinearEquiv.toContinuousLinearMap.comp <|
          (besovKMethodEquiv F φ hσ hα p 1 1 1).toContinuousLinearMap
    · refine C.sumSpace_ext ?_
      rw [sumSpaceEmbed_besselToBesovSum, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, BesovSpace.toDistr_toBesselPotentialSpace,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        BesovSpace.toDistr_copyEquiv, ContinuousLinearEquiv.coe_coe, toDistr_besovKMethodEquiv,
        CompatibleCouple.KMethodSpace.toSum_apply]

private abbrev besselInBesovCouple (φ : ContDiffBump (0 : E)) {s₀ s₁ σ₀ σ₁ θ₀ θ₁ : ℝ}
    (hσ : σ₀ ≠ σ₁) (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1)
    (hs₀ : (1 - θ₀) * σ₀ + θ₀ * σ₁ = s₀) (hs₁ : (1 - θ₁) * σ₀ + θ₁ * σ₁ = s₁)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompatibleCouple ℂ H^{s₀, p}(E, F) H^{s₁, p}(E, F) (besovCouple F φ σ₀ σ₁ p p 1 1).SumSpace :=
  ⟨besselToBesovSum F φ hσ hθ₀ hs₀ p, besselToBesovSum F φ hσ hθ₁ hs₁ p,
    besselToBesovSum_injective F φ hσ hθ₀ hs₀ p,
    besselToBesovSum_injective F φ hσ hθ₁ hs₁ p⟩

private def besselSumEquivInBesov (φ : ContDiffBump (0 : E)) {s₀ s₁ σ₀ σ₁ θ₀ θ₁ : ℝ}
    (hσ : σ₀ ≠ σ₁) (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1)
    (hs₀ : (1 - θ₀) * σ₀ + θ₀ * σ₁ = s₀) (hs₁ : (1 - θ₁) * σ₀ + θ₁ * σ₁ = s₁)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (besselPotentialCouple E F s₀ s₁ p p).SumSpace ≃ₗ[ℂ]
      (besselInBesovCouple F φ hσ hθ₀ hθ₁ hs₀ hs₁ p).SumSpace :=
  let C := besovCouple F φ σ₀ σ₁ p p 1 1
  let D := besselInBesovCouple F φ hσ hθ₀ hθ₁ hs₀ hs₁ p
  let S := besselPotentialCouple E F s₀ s₁ p p
  let toDSum : S.SumSpace →L[ℂ] D.SumSpace :=
    S.sumLift D.fstToSum D.sndToSum fun x ↦ D.sumSpace_ext <| C.sumSpace_ext <| by
      rw [D.sumSpaceEmbed_fstToSum, D.sumSpaceEmbed_sndToSum]
      change C.sumSpaceEmbed (besselToBesovSum F φ hσ hθ₀ hs₀ p (S.interFst x)) =
        C.sumSpaceEmbed (besselToBesovSum F φ hσ hθ₁ hs₁ p (S.interSnd x))
      rw [sumSpaceEmbed_besselToBesovSum, sumSpaceEmbed_besselToBesovSum]
      simpa only [S, besselPotentialCouple_embed₀_apply, besselPotentialCouple_embed₁_apply] using
        S.embed₀_interFst x
  let fromDSum : D.SumSpace →L[ℂ] S.SumSpace :=
    D.sumLift S.fstToSum S.sndToSum fun x ↦ S.sumSpace_ext <| by
      rw [S.sumSpaceEmbed_fstToSum, S.sumSpaceEmbed_sndToSum,
        besselPotentialCouple_embed₀_apply, besselPotentialCouple_embed₁_apply]
      have hx := congrArg C.sumSpaceEmbed (D.embed₀_interFst x)
      change C.sumSpaceEmbed (besselToBesovSum F φ hσ hθ₀ hs₀ p (D.interFst x)) =
        C.sumSpaceEmbed (besselToBesovSum F φ hσ hθ₁ hs₁ p (D.interSnd x)) at hx
      rwa [sumSpaceEmbed_besselToBesovSum, sumSpaceEmbed_besselToBesovSum] at hx
  LinearEquiv.ofLinearMap toDSum.toLinearMap fromDSum.toLinearMap
    (LinearMap.ext fun w ↦ by
      obtain ⟨u₀, u₁, rfl⟩ := D.exists_fstToSum_add_sndToSum_eq w
      simp [toDSum, fromDSum])
    (LinearMap.ext fun w ↦ by
      obtain ⟨u₀, u₁, rfl⟩ := S.exists_fstToSum_add_sndToSum_eq w
      simp [toDSum, fromDSum])

private theorem besselSumEquivInBesov_fstToSum (φ : ContDiffBump (0 : E)) {s₀ s₁ σ₀ σ₁ θ₀ θ₁ : ℝ}
    (hσ : σ₀ ≠ σ₁) (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1)
    (hs₀ : (1 - θ₀) * σ₀ + θ₀ * σ₁ = s₀) (hs₁ : (1 - θ₁) * σ₀ + θ₁ * σ₁ = s₁)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u₀ : H^{s₀, p}(E, F)) :
    besselSumEquivInBesov F φ hσ hθ₀ hθ₁ hs₀ hs₁ p
        ((besselPotentialCouple E F s₀ s₁ p p).fstToSum u₀) =
      (besselInBesovCouple F φ hσ hθ₀ hθ₁ hs₀ hs₁ p).fstToSum
        (ContinuousLinearEquiv.refl ℂ H^{s₀, p}(E, F) u₀) := by
  simp only [besselSumEquivInBesov, LinearEquiv.coe_ofLinearMap, ContinuousLinearMap.coe_coe,
    ContinuousLinearEquiv.refl_apply, CompatibleCouple.sumLift_fstToSum]

private theorem besselSumEquivInBesov_sndToSum (φ : ContDiffBump (0 : E)) {s₀ s₁ σ₀ σ₁ θ₀ θ₁ : ℝ}
    (hσ : σ₀ ≠ σ₁) (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1)
    (hs₀ : (1 - θ₀) * σ₀ + θ₀ * σ₁ = s₀) (hs₁ : (1 - θ₁) * σ₀ + θ₁ * σ₁ = s₁)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u₁ : H^{s₁, p}(E, F)) :
    besselSumEquivInBesov F φ hσ hθ₀ hθ₁ hs₀ hs₁ p
        ((besselPotentialCouple E F s₀ s₁ p p).sndToSum u₁) =
      (besselInBesovCouple F φ hσ hθ₀ hθ₁ hs₀ hs₁ p).sndToSum
        (ContinuousLinearEquiv.refl ℂ H^{s₁, p}(E, F) u₁) := by
  simp only [besselSumEquivInBesov, LinearEquiv.coe_ofLinearMap, ContinuousLinearMap.coe_coe,
    ContinuousLinearEquiv.refl_apply, CompatibleCouple.sumLift_sndToSum]

private def besselPotentialKMethodEquivAux (φ : ContDiffBump (0 : E))
    {s₀ s₁ σ₀ σ₁ θ₀ θ₁ θ : ℝ} (hσ : σ₀ ≠ σ₁)
    (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1) (hθne : θ₀ ≠ θ₁) (hθ : θ ∈ Ioo 0 1)
    (hθ_comb : (1 - θ) * θ₀ + θ * θ₁ ∈ Ioo 0 1)
    (hs₀ : (1 - θ₀) * σ₀ + θ₀ * σ₁ = s₀) (hs₁ : (1 - θ₁) * σ₀ + θ₁ * σ₁ = s₁)
    (hsθ : (1 - ((1 - θ) * θ₀ + θ * θ₁)) * σ₀ + ((1 - θ) * θ₀ + θ * θ₁) * σ₁ =
      (1 - θ) * s₀ + θ * s₁)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    (besselPotentialCouple E F s₀ s₁ p p).KMethodSpace θ q ≃L[ℂ]
      BesovSpace F φ ((1 - θ) * s₀ + θ * s₁) p q :=
  (CompatibleCouple.KMethodSpace.mapEquiv (besselSumEquivInBesov F φ hσ hθ₀ hθ₁ hs₀ hs₁ p)
    (besselSumEquivInBesov_fstToSum F φ hσ hθ₀ hθ₁ hs₀ hs₁ p)
    (besselSumEquivInBesov_sndToSum F φ hσ hθ₀ hθ₁ hs₀ hs₁ p)).trans <|
    (CompatibleCouple.reiterateEquivOfClassC (besovCouple F φ σ₀ σ₁ p p 1 1)
      (besselInBesovCouple F φ hσ hθ₀ hθ₁ hs₀ hs₁ p)
      (Ioo_subset_Icc_self hθ₀) (Ioo_subset_Icc_self hθ₁) hθne hθ
      (isClassC_besselToBesovSum F φ hσ hθ₀ hs₀ p)
      (isClassC_besselToBesovSum F φ hσ hθ₁ hs₁ p)).trans <|
    (besovKMethodEquiv F φ hσ hθ_comb p 1 1 q).trans
      (BesovSpace.copyEquiv F φ p q hsθ).toContinuousLinearEquiv

private theorem toDistr_besselPotentialKMethodEquivAux (φ : ContDiffBump (0 : E))
    {s₀ s₁ σ₀ σ₁ θ₀ θ₁ θ : ℝ} (hσ : σ₀ ≠ σ₁)
    (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1) (hθne : θ₀ ≠ θ₁) (hθ : θ ∈ Ioo 0 1)
    (hθ_comb : (1 - θ) * θ₀ + θ * θ₁ ∈ Ioo 0 1)
    (hs₀ : (1 - θ₀) * σ₀ + θ₀ * σ₁ = s₀) (hs₁ : (1 - θ₁) * σ₀ + θ₁ * σ₁ = s₁)
    (hsθ : (1 - ((1 - θ) * θ₀ + θ * θ₁)) * σ₀ + ((1 - θ) * θ₀ + θ * θ₁) * σ₁ =
      (1 - θ) * s₀ + θ * s₁)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (w : (besselPotentialCouple E F s₀ s₁ p p).KMethodSpace θ q) :
    (besselPotentialKMethodEquivAux F φ hσ hθ₀ hθ₁ hθne hθ hθ_comb hs₀ hs₁ hsθ p q w).toDistr =
      (besselPotentialCouple E F s₀ s₁ p p).sumSpaceEmbed
        (CompatibleCouple.KMethodSpace.toSumₗ w) := by
  rw [besselPotentialKMethodEquivAux, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, BesovSpace.toDistr_copyEquiv,
    toDistr_besovKMethodEquiv, CompatibleCouple.toSumₗ_reiterateEquivOfClassC,
    CompatibleCouple.KMethodSpace.toSumₗ_mapEquiv]
  set z := CompatibleCouple.KMethodSpace.toSumₗ w
  obtain ⟨u₀, u₁, hz⟩ :=
    (besselPotentialCouple E F s₀ s₁ p p).exists_fstToSum_add_sndToSum_eq z
  rw [← hz, map_add, besselSumEquivInBesov_fstToSum, besselSumEquivInBesov_sndToSum, map_add,
    map_add, map_add, CompatibleCouple.sumSpaceEmbed_fstToSum,
    CompatibleCouple.sumSpaceEmbed_sndToSum, ContinuousLinearEquiv.refl_apply,
    ContinuousLinearEquiv.refl_apply, CompatibleCouple.sumSpaceEmbed_fstToSum,
    CompatibleCouple.sumSpaceEmbed_sndToSum, besselPotentialCouple_embed₀_apply,
    besselPotentialCouple_embed₁_apply]
  exact congrArg₂ (· + ·) (sumSpaceEmbed_besselToBesovSum F φ hσ hθ₀ hs₀ p u₀)
    (sumSpaceEmbed_besselToBesovSum F φ hσ hθ₁ hs₁ p u₁)

/-- **Peetre real `K`-method interpolation of Bessel-potential Sobolev spaces
(`\label{thm:ris-real-interp-sobolev}`):** for `s₀ ≠ s₁`, `θ ∈ (0, 1)`, and `1 ≤ p, q ≤ ∞`,
`(H^{s₀, p}(E, F), H^{s₁, p}(E, F))_{θ, q} ≃L[ℂ] B^{(1 - θ)s₀ + θ s₁}_{p, q}(E; F)`
preserving the underlying tempered distribution. -/
def besselPotentialKMethodEquiv (φ : ContDiffBump (0 : E)) {s₀ s₁ : ℝ} (hs : s₀ ≠ s₁)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    (besselPotentialCouple E F s₀ s₁ p p).KMethodSpace θ q ≃L[ℂ]
      BesovSpace F φ ((1 - θ) * s₀ + θ * s₁) p q :=
  let σ₀ : ℝ := min s₀ s₁ - 1
  let σ₁ : ℝ := max s₀ s₁ + 1
  have hσ_lt : σ₀ < σ₁ := by linarith [(min_le_left s₀ s₁).trans (le_max_left s₀ s₁)]
  have hσ_pos : 0 < σ₁ - σ₀ := sub_pos.2 hσ_lt
  let θ₀ : ℝ := (s₀ - σ₀) / (σ₁ - σ₀)
  let θ₁ : ℝ := (s₁ - σ₀) / (σ₁ - σ₀)
  have hθ₀ : θ₀ ∈ Ioo 0 1 :=
    ⟨div_pos (by linarith [min_le_left s₀ s₁]) hσ_pos,
      (div_lt_one hσ_pos).2 (by linarith [le_max_left s₀ s₁])⟩
  have hθ₁ : θ₁ ∈ Ioo 0 1 :=
    ⟨div_pos (by linarith [min_le_right s₀ s₁]) hσ_pos,
      (div_lt_one hσ_pos).2 (by linarith [le_max_right s₀ s₁])⟩
  have hθne : θ₀ ≠ θ₁ := fun h ↦ hs <| by
    have hmul := congrArg (· * (σ₁ - σ₀)) h
    rw [div_mul_cancel₀ _ hσ_pos.ne', div_mul_cancel₀ _ hσ_pos.ne'] at hmul
    linarith
  have hs₀ : (1 - θ₀) * σ₀ + θ₀ * σ₁ = s₀ := by dsimp only [θ₀]; field_simp [hσ_pos.ne']; ring
  have hs₁ : (1 - θ₁) * σ₀ + θ₁ * σ₁ = s₁ := by dsimp only [θ₁]; field_simp [hσ_pos.ne']; ring
  have hsθ : (1 - ((1 - θ) * θ₀ + θ * θ₁)) * σ₀ + ((1 - θ) * θ₀ + θ * θ₁) * σ₁ =
      (1 - θ) * s₀ + θ * s₁ := by dsimp only [θ₀, θ₁]; field_simp [hσ_pos.ne']; ring
  have hθ_comb : (1 - θ) * θ₀ + θ * θ₁ ∈ Ioo 0 1 :=
    ⟨by nlinarith [hθ.1, hθ.2, hθ₀.1, hθ₁.1], by nlinarith [hθ.1, hθ.2, hθ₀.2, hθ₁.2]⟩
  besselPotentialKMethodEquivAux F φ hσ_lt.ne hθ₀ hθ₁ hθne hθ hθ_comb hs₀ hs₁ hsθ p q

/-- `besselPotentialKMethodEquiv` preserves the underlying tempered distribution. -/
@[simp, grind =]
theorem toDistr_besselPotentialKMethodEquiv (φ : ContDiffBump (0 : E)) {s₀ s₁ : ℝ} (hs : s₀ ≠ s₁)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (w : (besselPotentialCouple E F s₀ s₁ p p).KMethodSpace θ q) :
    (besselPotentialKMethodEquiv F φ hs hθ p q w).toDistr =
      (besselPotentialCouple E F s₀ s₁ p p).sumSpaceEmbed
        (CompatibleCouple.KMethodSpace.toSumₗ w) := by
  dsimp only [besselPotentialKMethodEquiv]
  exact toDistr_besselPotentialKMethodEquivAux F φ _ _ _ _ _ _ _ _ _ p q w

/-- The inverse of `besselPotentialKMethodEquiv` preserves the underlying tempered distribution. -/
@[simp, grind =]
theorem sumSpaceEmbed_toSumₗ_besselPotentialKMethodEquiv_symm (φ : ContDiffBump (0 : E))
    {s₀ s₁ : ℝ} (hs : s₀ ≠ s₁) {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : BesovSpace F φ ((1 - θ) * s₀ + θ * s₁) p q) :
    (besselPotentialCouple E F s₀ s₁ p p).sumSpaceEmbed
        (CompatibleCouple.KMethodSpace.toSumₗ
          ((besselPotentialKMethodEquiv F φ hs hθ p q).symm u)) = u.toDistr := by
  have h := congrArg BesovSpace.toDistr
    ((besselPotentialKMethodEquiv F φ hs hθ p q).apply_symm_apply u)
  rwa [toDistr_besselPotentialKMethodEquiv] at h

end BanachRange

section HilbertRange

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Hilbert-space real interpolation of Sobolev scales (`\label{thm:ris-real-interp-sobolev}`):**
when `F` is a complex Hilbert space, `s₀ ≠ s₁`, and `θ ∈ (0, 1)`,
`(H^{s₀}(E, F), H^{s₁}(E, F))_{θ, 2} ≃L[ℂ] H^{(1 - θ)s₀ + θ s₁}(E, F)` preserving the underlying
tempered distribution. -/
def hilbertSobolevKMethodEquiv {s₀ s₁ : ℝ} (hs : s₀ ≠ s₁) {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    (besselPotentialCouple E F s₀ s₁ 2 2).KMethodSpace θ 2 ≃L[ℂ]
      H^{(1 - θ) * s₀ + θ * s₁}(E, F) :=
  let φ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  (besselPotentialKMethodEquiv F φ hs hθ 2 2).trans
    (BesovSpace.equivBesselPotentialSpace F φ ((1 - θ) * s₀ + θ * s₁))

/-- `hilbertSobolevKMethodEquiv` preserves the underlying tempered distribution. -/
@[simp, grind =]
theorem toDistr_hilbertSobolevKMethodEquiv {s₀ s₁ : ℝ} (hs : s₀ ≠ s₁)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (w : (besselPotentialCouple E F s₀ s₁ 2 2).KMethodSpace θ 2) :
    (hilbertSobolevKMethodEquiv F hs hθ w).toDistr =
      (besselPotentialCouple E F s₀ s₁ 2 2).sumSpaceEmbed
        (CompatibleCouple.KMethodSpace.toSumₗ w) := by
  unfold hilbertSobolevKMethodEquiv
  dsimp only [ContinuousLinearEquiv.trans_apply]
  rw [BesovSpace.toDistr_equivBesselPotentialSpace, toDistr_besselPotentialKMethodEquiv]

/-- The inverse of `hilbertSobolevKMethodEquiv` preserves the underlying tempered distribution. -/
@[simp, grind =]
theorem sumSpaceEmbed_toSumₗ_hilbertSobolevKMethodEquiv_symm {s₀ s₁ : ℝ} (hs : s₀ ≠ s₁)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (u : H^{(1 - θ) * s₀ + θ * s₁}(E, F)) :
    (besselPotentialCouple E F s₀ s₁ 2 2).sumSpaceEmbed
        (CompatibleCouple.KMethodSpace.toSumₗ
          ((hilbertSobolevKMethodEquiv F hs hθ).symm u)) = u.toDistr := by
  have h := congrArg BesselPotentialSpace.toDistr
    ((hilbertSobolevKMethodEquiv F hs hθ).apply_symm_apply u)
  rwa [toDistr_hilbertSobolevKMethodEquiv] at h

end HilbertRange

end BesselPotentialRealInterpolation

/-! ### 3. Domain Besov Real Interpolation under Extension Retracts
(`\label{cor:ris-real-interp-domain}`) -/

section DomainBesovRealInterpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

section DomainHelpers

variable (φ : ContDiffBump (0 : E)) (Ω : Opens E) {s₀ s₁ : ℝ} (p q₀ q₁ : ℝ≥0∞)
  [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]

private def domainQuotientSum (s₀ s₁ : ℝ) :
    (besovCouple F φ s₀ s₁ p p q₀ q₁).SumSpace →L[ℂ]
      (domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).SumSpace :=
  (besovCouple F φ s₀ s₁ p p q₀ q₁).sumLift
    ((domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).fstToSum.comp
      (BesovSpaceOn.quotientCLM F φ Ω s₀ p q₀))
    ((domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).sndToSum.comp
      (BesovSpaceOn.quotientCLM F φ Ω s₁ p q₁))
    fun x ↦ (domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).sumSpace_ext <| by
      simp only [ContinuousLinearMap.comp_apply, CompatibleCouple.sumSpaceEmbed_fstToSum,
        CompatibleCouple.sumSpaceEmbed_sndToSum, domainBesovCouple_embed₀_apply,
        domainBesovCouple_embed₁_apply, BesovSpaceOn.toDistrOnPointwiseCLM_quotientCLM]
      have hx := (besovCouple F φ s₀ s₁ p p q₀ q₁).embed₀_interFst x
      rw [besovCouple_embed₀_apply, besovCouple_embed₁_apply] at hx
      exact congrArg (TemperedDistribution.toDistributionOnPointwiseCLM Ω) hx

private theorem domainQuotientSum_fstToSum (s₀ s₁ : ℝ) (u : BesovSpace F φ s₀ p q₀) :
    domainQuotientSum F φ Ω p q₀ q₁ s₀ s₁ ((besovCouple F φ s₀ s₁ p p q₀ q₁).fstToSum u) =
      (domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).fstToSum
        (BesovSpaceOn.quotientCLM F φ Ω s₀ p q₀ u) :=
  (besovCouple F φ s₀ s₁ p p q₀ q₁).sumLift_fstToSum _ _ _ u

private theorem domainQuotientSum_sndToSum (s₀ s₁ : ℝ) (u : BesovSpace F φ s₁ p q₁) :
    domainQuotientSum F φ Ω p q₀ q₁ s₀ s₁ ((besovCouple F φ s₀ s₁ p p q₀ q₁).sndToSum u) =
      (domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).sndToSum
        (BesovSpaceOn.quotientCLM F φ Ω s₁ p q₁ u) :=
  (besovCouple F φ s₀ s₁ p p q₀ q₁).sumLift_sndToSum _ _ _ u

private theorem sumSpaceEmbed_domainQuotientSum (s₀ s₁ : ℝ)
    (w : (besovCouple F φ s₀ s₁ p p q₀ q₁).SumSpace) :
    (domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).sumSpaceEmbed
        (domainQuotientSum F φ Ω p q₀ q₁ s₀ s₁ w) =
      TemperedDistribution.toDistributionOnPointwiseCLM Ω
        ((besovCouple F φ s₀ s₁ p p q₀ q₁).sumSpaceEmbed w) := by
  obtain ⟨u₀, u₁, rfl⟩ := (besovCouple F φ s₀ s₁ p p q₀ q₁).exists_fstToSum_add_sndToSum_eq w
  simp only [map_add, domainQuotientSum_fstToSum, domainQuotientSum_sndToSum,
    CompatibleCouple.sumSpaceEmbed_fstToSum, CompatibleCouple.sumSpaceEmbed_sndToSum,
    domainBesovCouple_embed₀_apply, domainBesovCouple_embed₁_apply,
    BesovSpaceOn.toDistrOnPointwiseCLM_quotientCLM, besovCouple_embed₀_apply,
    besovCouple_embed₁_apply]

private def domainQuotientK (s₀ s₁ θ : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    (besovCouple F φ s₀ s₁ p p q₀ q₁).KMethodSpace θ q →L[ℂ]
      (domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).KMethodSpace θ q :=
  CompatibleCouple.KMethodSpace.map (domainQuotientSum F φ Ω p q₀ q₁ s₀ s₁).toLinearMap
    (domainQuotientSum_fstToSum F φ Ω p q₀ q₁ s₀ s₁)
    (domainQuotientSum_sndToSum F φ Ω p q₀ q₁ s₀ s₁)

private def domainBesovFromQuotient (hs : s₀ ≠ s₁) {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    BesovSpaceOn F φ Ω ((1 - θ) * s₀ + θ * s₁) p q →L[ℂ]
      (domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).KMethodSpace θ q :=
  (vanishingSubmodule F φ Ω ((1 - θ) * s₀ + θ * s₁) p q).liftQL
    ((domainQuotientK F φ Ω p q₀ q₁ s₀ s₁ θ q).comp
      (besovKMethodEquiv F φ hs hθ p q₀ q₁ q).symm.toContinuousLinearMap)
    fun u hu ↦ by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      refine CompatibleCouple.KMethodSpace.ext
        ((domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).sumSpace_ext ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, domainQuotientK,
        CompatibleCouple.KMethodSpace.toSumₗ_map, ContinuousLinearMap.coe_coe,
        sumSpaceEmbed_domainQuotientSum, sumSpaceEmbed_toSumₗ_besovKMethodEquiv_symm, map_zero]
      ext ψ
      rw [TemperedDistribution.toDistributionOnPointwiseCLM_def,
        mem_vanishingSubmodule_iff.1 hu]
      rfl

private theorem domainBesovFromQuotient_quotientCLM (hs : s₀ ≠ s₁) {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (u : BesovSpace F φ ((1 - θ) * s₀ + θ * s₁) p q) :
    domainBesovFromQuotient F φ Ω p q₀ q₁ hs hθ q
        (BesovSpaceOn.quotientCLM F φ Ω ((1 - θ) * s₀ + θ * s₁) p q u) =
      domainQuotientK F φ Ω p q₀ q₁ s₀ s₁ θ q
        ((besovKMethodEquiv F φ hs hθ p q₀ q₁ q).symm u) := by
  rw [domainBesovFromQuotient, BesovSpaceOn.quotientCLM_apply, Submodule.liftQL_apply,
    Submodule.liftQ_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]

variable (ℰ₀ : BesovSpaceOn F φ Ω s₀ p q₀ →L[ℂ] BesovSpace F φ s₀ p q₀)
  (ℰ₁ : BesovSpaceOn F φ Ω s₁ p q₁ →L[ℂ] BesovSpace F φ s₁ p q₁)
  (hcompat : ∀ (v₀ : BesovSpaceOn F φ Ω s₀ p q₀) (v₁ : BesovSpaceOn F φ Ω s₁ p q₁),
    BesovSpaceOn.toDistrOnLM F φ Ω s₀ p q₀ v₀ = BesovSpaceOn.toDistrOnLM F φ Ω s₁ p q₁ v₁ →
      (ℰ₀ v₀).toDistr = (ℰ₁ v₁).toDistr)

private def domainExtendSum :
    (domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).SumSpace →L[ℂ]
      (besovCouple F φ s₀ s₁ p p q₀ q₁).SumSpace :=
  (domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).sumLift
    ((besovCouple F φ s₀ s₁ p p q₀ q₁).fstToSum.comp ℰ₀)
    ((besovCouple F φ s₀ s₁ p p q₀ q₁).sndToSum.comp ℰ₁)
    fun x ↦ (besovCouple F φ s₀ s₁ p p q₀ q₁).sumSpace_ext <| by
      simp only [ContinuousLinearMap.comp_apply, CompatibleCouple.sumSpaceEmbed_fstToSum,
        CompatibleCouple.sumSpaceEmbed_sndToSum, besovCouple_embed₀_apply, besovCouple_embed₁_apply]
      refine hcompat _ _ ?_
      ext ψ
      have hx := congrArg (fun T : 𝓓(Ω, ℝ) →Lₚₜ[ℝ] F ↦ T ψ)
        ((domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).embed₀_interFst x)
      simpa only [domainBesovCouple_embed₀_apply, domainBesovCouple_embed₁_apply,
        BesovSpaceOn.toDistrOnPointwiseCLM_apply] using hx

private theorem domainExtendSum_fstToSum (v : BesovSpaceOn F φ Ω s₀ p q₀) :
    domainExtendSum F φ Ω p q₀ q₁ ℰ₀ ℰ₁ hcompat
        ((domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).fstToSum v) =
      (besovCouple F φ s₀ s₁ p p q₀ q₁).fstToSum (ℰ₀ v) :=
  (domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).sumLift_fstToSum _ _ _ v

private theorem domainExtendSum_sndToSum (v : BesovSpaceOn F φ Ω s₁ p q₁) :
    domainExtendSum F φ Ω p q₀ q₁ ℰ₀ ℰ₁ hcompat
        ((domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).sndToSum v) =
      (besovCouple F φ s₀ s₁ p p q₀ q₁).sndToSum (ℰ₁ v) :=
  (domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).sumLift_sndToSum _ _ _ v

private def domainExtendK (θ : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    (domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).KMethodSpace θ q →L[ℂ]
      (besovCouple F φ s₀ s₁ p p q₀ q₁).KMethodSpace θ q :=
  CompatibleCouple.KMethodSpace.map (domainExtendSum F φ Ω p q₀ q₁ ℰ₀ ℰ₁ hcompat).toLinearMap
    (domainExtendSum_fstToSum F φ Ω p q₀ q₁ ℰ₀ ℰ₁ hcompat)
    (domainExtendSum_sndToSum F φ Ω p q₀ q₁ ℰ₀ ℰ₁ hcompat)

private theorem leftInverse_domainQuotientK_domainExtendK (θ : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hℰ₀ : (BesovSpaceOn.quotientCLM F φ Ω s₀ p q₀).comp ℰ₀ = ContinuousLinearMap.id ℂ _)
    (hℰ₁ : (BesovSpaceOn.quotientCLM F φ Ω s₁ p q₁).comp ℰ₁ = ContinuousLinearMap.id ℂ _) :
    Function.LeftInverse
      (domainQuotientK F φ Ω p q₀ q₁ s₀ s₁ θ q)
      (domainExtendK F φ Ω p q₀ q₁ ℰ₀ ℰ₁ hcompat θ q) :=
  CompatibleCouple.KMethodSpace.leftInverse_map _ _ _ _ _ _ <|
    CompatibleCouple.leftInverse_of_leftInverse
      (I := (domainExtendSum F φ Ω p q₀ q₁ ℰ₀ ℰ₁ hcompat).toLinearMap)
      (P := (domainQuotientSum F φ Ω p q₀ q₁ s₀ s₁).toLinearMap)
      (domainExtendSum_fstToSum F φ Ω p q₀ q₁ ℰ₀ ℰ₁ hcompat)
      (domainExtendSum_sndToSum F φ Ω p q₀ q₁ ℰ₀ ℰ₁ hcompat)
      (domainQuotientSum_fstToSum F φ Ω p q₀ q₁ s₀ s₁)
      (domainQuotientSum_sndToSum F φ Ω p q₀ q₁ s₀ s₁)
      (fun v₀ ↦ congrArg (fun T ↦ T v₀) hℰ₀)
      (fun v₁ ↦ congrArg (fun T ↦ T v₁) hℰ₁)

private def domainBesovToQuotient (hs : s₀ ≠ s₁) {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    (domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).KMethodSpace θ q →L[ℂ]
      BesovSpaceOn F φ Ω ((1 - θ) * s₀ + θ * s₁) p q :=
  (BesovSpaceOn.quotientCLM F φ Ω ((1 - θ) * s₀ + θ * s₁) p q).comp
    ((besovKMethodEquiv F φ hs hθ p q₀ q₁ q).toContinuousLinearMap.comp
      (domainExtendK F φ Ω p q₀ q₁ ℰ₀ ℰ₁ hcompat θ q))

private theorem toDistrOnPointwiseCLM_domainBesovToQuotient (hs : s₀ ≠ s₁)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hℰ₀ : (BesovSpaceOn.quotientCLM F φ Ω s₀ p q₀).comp ℰ₀ = ContinuousLinearMap.id ℂ _)
    (hℰ₁ : (BesovSpaceOn.quotientCLM F φ Ω s₁ p q₁).comp ℰ₁ = ContinuousLinearMap.id ℂ _)
    (v : (domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).KMethodSpace θ q) :
    BesovSpaceOn.toDistrOnPointwiseCLM F φ Ω ((1 - θ) * s₀ + θ * s₁) p q
        (domainBesovToQuotient F φ Ω p q₀ q₁ ℰ₀ ℰ₁ hcompat hs hθ q v) =
      (domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).sumSpaceEmbed
        (CompatibleCouple.KMethodSpace.toSumₗ v) := by
  simp only [domainBesovToQuotient, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, BesovSpaceOn.toDistrOnPointwiseCLM_quotientCLM,
    toDistr_besovKMethodEquiv]
  rw [← sumSpaceEmbed_domainQuotientSum]
  have hq : domainQuotientSum F φ Ω p q₀ q₁ s₀ s₁
      (CompatibleCouple.KMethodSpace.toSumₗ
        (domainExtendK F φ Ω p q₀ q₁ ℰ₀ ℰ₁ hcompat θ q v)) =
      CompatibleCouple.KMethodSpace.toSumₗ
        (domainQuotientK F φ Ω p q₀ q₁ s₀ s₁ θ q
          (domainExtendK F φ Ω p q₀ q₁ ℰ₀ ℰ₁ hcompat θ q v)) :=
    (CompatibleCouple.KMethodSpace.toSumₗ_map _ _ _ _).symm
  rw [hq, leftInverse_domainQuotientK_domainExtendK F φ Ω p q₀ q₁ ℰ₀ ℰ₁ hcompat θ q hℰ₀ hℰ₁ v]

end DomainHelpers

/-- **Open-domain Besov real interpolation under compatible extension retracts
(`\label{cor:ris-real-interp-domain}`):** if continuous linear extension operators `ℰ₀, ℰ₁` right-
inverse to `BesovSpaceOn.quotientCLM` at `(s₀, p, q₀)` and `(s₁, p, q₁)` agree as tempered
distributions on the intersection of `B^{s₀}_{p, q₀}(Ω; F)` and `B^{s₁}_{p, q₁}(Ω; F)`, then for
`s₀ ≠ s₁`, `θ ∈ (0, 1)`, and `1 ≤ p, q₀, q₁, q ≤ ∞`,
`(B^{s₀}_{p, q₀}(Ω; F), B^{s₁}_{p, q₁}(Ω; F))_{θ, q} ≃L[ℂ]
B^{(1 - θ)s₀ + θ s₁}_{p, q}(Ω; F)` preserving open-domain distributions. -/
def domainBesovKMethodEquiv (φ : ContDiffBump (0 : E)) (Ω : Opens E)
    {s₀ s₁ : ℝ} (hs : s₀ ≠ s₁) {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (p q₀ q₁ q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q)]
    (ℰ₀ : BesovSpaceOn F φ Ω s₀ p q₀ →L[ℂ] BesovSpace F φ s₀ p q₀)
    (ℰ₁ : BesovSpaceOn F φ Ω s₁ p q₁ →L[ℂ] BesovSpace F φ s₁ p q₁)
    (hℰ₀ : (BesovSpaceOn.quotientCLM F φ Ω s₀ p q₀).comp ℰ₀ = ContinuousLinearMap.id ℂ _)
    (hℰ₁ : (BesovSpaceOn.quotientCLM F φ Ω s₁ p q₁).comp ℰ₁ = ContinuousLinearMap.id ℂ _)
    (hcompat : ∀ (v₀ : BesovSpaceOn F φ Ω s₀ p q₀) (v₁ : BesovSpaceOn F φ Ω s₁ p q₁),
      BesovSpaceOn.toDistrOnLM F φ Ω s₀ p q₀ v₀ = BesovSpaceOn.toDistrOnLM F φ Ω s₁ p q₁ v₁ →
        (ℰ₀ v₀).toDistr = (ℰ₁ v₁).toDistr) :
    (domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).KMethodSpace θ q ≃L[ℂ]
      BesovSpaceOn F φ Ω ((1 - θ) * s₀ + θ * s₁) p q :=
  ContinuousLinearEquiv.equivOfInverse
    (domainBesovToQuotient F φ Ω p q₀ q₁ ℰ₀ ℰ₁ hcompat hs hθ q)
    (domainBesovFromQuotient F φ Ω p q₀ q₁ hs hθ q)
    (fun v ↦ by
      simp only [domainBesovToQuotient, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, domainBesovFromQuotient_quotientCLM,
        ContinuousLinearEquiv.symm_apply_apply]
      exact leftInverse_domainQuotientK_domainExtendK F φ Ω p q₀ q₁ ℰ₀ ℰ₁ hcompat θ q hℰ₀ hℰ₁ v)
    (fun w ↦ by
      obtain ⟨u, rfl⟩ := BesovSpaceOn.quotientCLM_surjective w
      refine BesovSpaceOn.toDistrOnPointwiseCLM_injective F φ Ω _ p q ?_
      rw [toDistrOnPointwiseCLM_domainBesovToQuotient F φ Ω p q₀ q₁ ℰ₀ ℰ₁ hcompat hs hθ q hℰ₀ hℰ₁,
        BesovSpaceOn.toDistrOnPointwiseCLM_quotientCLM, domainBesovFromQuotient_quotientCLM]
      simp only [domainQuotientK, CompatibleCouple.KMethodSpace.toSumₗ_map,
        ContinuousLinearMap.coe_coe, sumSpaceEmbed_domainQuotientSum,
        sumSpaceEmbed_toSumₗ_besovKMethodEquiv_symm])

/-- `domainBesovKMethodEquiv` preserves the underlying open-domain distribution in
`𝓓(Ω, ℝ) →Lₚₜ[ℝ] F`. -/
@[simp, grind =]
theorem toDistrOnPointwiseCLM_domainBesovKMethodEquiv (φ : ContDiffBump (0 : E)) (Ω : Opens E)
    {s₀ s₁ : ℝ} (hs : s₀ ≠ s₁) {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (p q₀ q₁ q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q)]
    (ℰ₀ : BesovSpaceOn F φ Ω s₀ p q₀ →L[ℂ] BesovSpace F φ s₀ p q₀)
    (ℰ₁ : BesovSpaceOn F φ Ω s₁ p q₁ →L[ℂ] BesovSpace F φ s₁ p q₁)
    (hℰ₀ : (BesovSpaceOn.quotientCLM F φ Ω s₀ p q₀).comp ℰ₀ = ContinuousLinearMap.id ℂ _)
    (hℰ₁ : (BesovSpaceOn.quotientCLM F φ Ω s₁ p q₁).comp ℰ₁ = ContinuousLinearMap.id ℂ _)
    (hcompat : ∀ (v₀ : BesovSpaceOn F φ Ω s₀ p q₀) (v₁ : BesovSpaceOn F φ Ω s₁ p q₁),
      BesovSpaceOn.toDistrOnLM F φ Ω s₀ p q₀ v₀ = BesovSpaceOn.toDistrOnLM F φ Ω s₁ p q₁ v₁ →
        (ℰ₀ v₀).toDistr = (ℰ₁ v₁).toDistr)
    (v : (domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).KMethodSpace θ q) :
    BesovSpaceOn.toDistrOnPointwiseCLM F φ Ω ((1 - θ) * s₀ + θ * s₁) p q
        (domainBesovKMethodEquiv F φ Ω hs hθ p q₀ q₁ q ℰ₀ ℰ₁ hℰ₀ hℰ₁ hcompat v) =
      (domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).sumSpaceEmbed
        (CompatibleCouple.KMethodSpace.toSumₗ v) := by
  rw [domainBesovKMethodEquiv, ContinuousLinearEquiv.equivOfInverse_apply]
  exact toDistrOnPointwiseCLM_domainBesovToQuotient F φ Ω p q₀ q₁ ℰ₀ ℰ₁ hcompat hs hθ q hℰ₀ hℰ₁ v

/-- The inverse of `domainBesovKMethodEquiv` preserves the underlying open-domain distribution. -/
@[simp, grind =]
theorem sumSpaceEmbed_toSumₗ_domainBesovKMethodEquiv_symm (φ : ContDiffBump (0 : E)) (Ω : Opens E)
    {s₀ s₁ : ℝ} (hs : s₀ ≠ s₁) {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (p q₀ q₁ q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q)]
    (ℰ₀ : BesovSpaceOn F φ Ω s₀ p q₀ →L[ℂ] BesovSpace F φ s₀ p q₀)
    (ℰ₁ : BesovSpaceOn F φ Ω s₁ p q₁ →L[ℂ] BesovSpace F φ s₁ p q₁)
    (hℰ₀ : (BesovSpaceOn.quotientCLM F φ Ω s₀ p q₀).comp ℰ₀ = ContinuousLinearMap.id ℂ _)
    (hℰ₁ : (BesovSpaceOn.quotientCLM F φ Ω s₁ p q₁).comp ℰ₁ = ContinuousLinearMap.id ℂ _)
    (hcompat : ∀ (v₀ : BesovSpaceOn F φ Ω s₀ p q₀) (v₁ : BesovSpaceOn F φ Ω s₁ p q₁),
      BesovSpaceOn.toDistrOnLM F φ Ω s₀ p q₀ v₀ = BesovSpaceOn.toDistrOnLM F φ Ω s₁ p q₁ v₁ →
        (ℰ₀ v₀).toDistr = (ℰ₁ v₁).toDistr)
    (w : BesovSpaceOn F φ Ω ((1 - θ) * s₀ + θ * s₁) p q) :
    (domainBesovCouple F φ Ω s₀ s₁ p p q₀ q₁).sumSpaceEmbed
        (CompatibleCouple.KMethodSpace.toSumₗ
          ((domainBesovKMethodEquiv F φ Ω hs hθ p q₀ q₁ q ℰ₀ ℰ₁ hℰ₀ hℰ₁ hcompat).symm w)) =
      BesovSpaceOn.toDistrOnPointwiseCLM F φ Ω ((1 - θ) * s₀ + θ * s₁) p q w := by
  have h := congrArg
    (BesovSpaceOn.toDistrOnPointwiseCLM F φ Ω ((1 - θ) * s₀ + θ * s₁) p q)
    ((domainBesovKMethodEquiv F φ Ω hs hθ p q₀ q₁ q ℰ₀ ℰ₁ hℰ₀ hℰ₁ hcompat).apply_symm_apply w)
  rwa [toDistrOnPointwiseCLM_domainBesovKMethodEquiv] at h

end DomainBesovRealInterpolation

/-! ### 4. Real Interpolation Scale Witnesses (`\label{prop:ris-real-interp-witnesses}`) -/

section RealInterpolationWitnesses

/-- **Nontrivial real-interpolation witness (`\label{prop:ris-real-interp-witnesses}`):** at
`s₀ = 0`, `s₁ = 2`, `θ = 1 / 2`, there exists a nonzero Schwartz function `f ∈ 𝓢(ℝ, ℂ)` realized
in `(H^0(ℝ, ℂ), H^2(ℝ, ℂ))_{1/2, 2} ≃L[ℂ] H^1(ℝ, ℂ)` with strictly positive interpolation norm. -/
theorem exists_ne_zero_hilbertSobolevKMethod_witness :
    ∃ (f : 𝓢(ℝ, ℂ))
      (u : (besselPotentialCouple ℝ ℂ 0 2 2 2).KMethodSpace (1 / 2) 2),
      (besselPotentialCouple ℝ ℂ 0 2 2 2).sumSpaceEmbed
          (CompatibleCouple.KMethodSpace.toSumₗ u) = (f : 𝓢'(ℝ, ℂ)) ∧
        0 < ‖u‖ := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hs : (0 : ℝ) ≠ 2 := by norm_num
  have hθ : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  obtain ⟨f, hf⟩ := BesovSpace.exists_ne_zero_real_complex φ ((1 - 1 / 2 : ℝ) * 0 + 1 / 2 * 2) 2 2
  let e := hilbertSobolevKMethodEquiv (E := ℝ) ℂ hs hθ
  let w : H^{(1 - 1 / 2 : ℝ) * 0 + 1 / 2 * 2}(ℝ, ℂ) :=
    BesovSpace.equivBesselPotentialSpace ℂ φ _ (SchwartzMap.toBesovSpaceCLM ℂ φ _ 2 2 f)
  refine ⟨f, e.symm w, ?_, norm_pos_iff.2 fun hu0 ↦ ?_⟩
  · rw [sumSpaceEmbed_toSumₗ_hilbertSobolevKMethodEquiv_symm]
    simp [w]
  · have hw0 : w = 0 := by simpa using congrArg (⇑e) hu0
    have hbf0 : SchwartzMap.toBesovSpaceCLM ℂ φ ((1 - 1 / 2 : ℝ) * 0 + 1 / 2 * 2) 2 2 f = 0 :=
      (BesovSpace.equivBesselPotentialSpace ℂ φ _).injective (by simpa [w] using hw0)
    rw [hbf0, norm_zero] at hf
    exact lt_irrefl 0 hf

private def lacunaryBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 3 / 2, by norm_num, by norm_num⟩

private def lacunaryFreqBump : ContDiffBump (7 / 4 : ℝ) :=
  ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

private def lacunarySchwartz (j : ℕ) : 𝓢(ℝ, ℂ) :=
  let g : 𝓢(ℝ, ℂ) :=
    ((lacunaryFreqBump.hasCompactSupport.comp_homeomorph
        (Homeomorph.mulLeft₀ (((2 : ℝ) ^ j)⁻¹) (inv_ne_zero (by positivity)))).comp_left
        Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp
        (lacunaryFreqBump.contDiff.comp (contDiff_const.mul contDiff_id)))
  𝓕⁻ g

private theorem fourier_lacunarySchwartz_apply (j : ℕ) (ξ : ℝ) :
    𝓕 (lacunarySchwartz j) ξ = (lacunaryFreqBump (((2 : ℝ) ^ j)⁻¹ * ξ) : ℂ) := by
  unfold lacunarySchwartz
  rw [FourierTransform.fourier_fourierInv_eq]
  exact HasCompactSupport.toSchwartzMap_toFun _ _ ξ

private theorem lacunarySchwartz_lp_eq_ite (j : ℕ) :
    ∀ k ξ, 𝓕 (lacunarySchwartz j) ξ ≠ 0 →
      lacunaryBump.inhomogeneousLittlewoodPaley k ξ = if k = j + 1 then 1 else 0 := by
  intro k ξ hξ
  rw [fourier_lacunarySchwartz_apply, ne_eq, Complex.ofReal_eq_zero] at hξ
  have hdist : dist (((2 : ℝ) ^ j)⁻¹ * ξ) (7 / 4 : ℝ) < 1 / 8 := by
    by_contra hge
    exact hξ (lacunaryFreqBump.zero_of_le_dist (not_lt.1 hge))
  rw [Real.dist_eq, abs_lt] at hdist
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hξ_lo : (13 / 8 : ℝ) * (2 : ℝ) ^ j < ξ := by
    have h1 : (13 / 8 : ℝ) < ((2 : ℝ) ^ j)⁻¹ * ξ := by linarith
    have h2 := mul_lt_mul_of_pos_right h1 h2pos
    rwa [inv_mul_eq_div, div_mul_cancel₀ _ h2pos.ne'] at h2
  have hξ_hi : ξ < (15 / 8 : ℝ) * (2 : ℝ) ^ j := by
    have h1 : ((2 : ℝ) ^ j)⁻¹ * ξ < (15 / 8 : ℝ) := by linarith
    have h2 := mul_lt_mul_of_pos_right h1 h2pos
    rwa [inv_mul_eq_div, div_mul_cancel₀ _ h2pos.ne'] at h2
  have hξ_pos : 0 < ξ := (mul_pos (by norm_num) h2pos).trans hξ_lo
  have hnorm : ‖ξ‖ = ξ := by rw [Real.norm_eq_abs, abs_of_pos hξ_pos]
  split_ifs with hk
  · subst hk
    rw [lacunaryBump.inhomogeneousLittlewoodPaley_succ_apply]
    have h1 : lacunaryBump (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) = 1 := by
      refine lacunaryBump.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 (by positivity)), hnorm, pow_succ]
      change ((2 : ℝ) ^ j * 2)⁻¹ * ξ ≤ (1 : ℝ)
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    have h0 : lacunaryBump (((2 : ℝ) ^ j)⁻¹ • ξ) = 0 := by
      refine lacunaryBump.zero_of_le_dist ?_
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 h2pos.le), hnorm]
      change (3 / 2 : ℝ) ≤ ((2 : ℝ) ^ j)⁻¹ * ξ
      rw [le_inv_mul_iff₀ h2pos]
      linarith
    rw [h1, h0, sub_zero]
  · rcases lt_or_gt_of_ne hk with hlt | hgt
    · refine lacunaryBump.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm ?_
      rw [hnorm]
      have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ j :=
        pow_le_pow_right₀ one_le_two (Nat.lt_succ_iff.1 hlt)
      change (2 : ℝ) ^ k * (3 / 2 : ℝ) ≤ ξ
      nlinarith
    · rcases k with _ | m
      · exact (Nat.not_lt_zero _ hgt).elim
      · refine lacunaryBump.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le ?_
        rw [hnorm]
        have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ m :=
          pow_le_pow_right₀ one_le_two (Nat.succ_lt_succ_iff.1 hgt)
        change ξ ≤ (2 : ℝ) ^ m * (1 : ℝ)
        rw [pow_succ] at hpow
        linarith

private theorem norm_lacunarySchwartz_toLp_pos (j : ℕ) :
    0 < ‖(lacunarySchwartz j).toLp 2‖ := by
  refine norm_pos_iff.2 fun h0 ↦ ?_
  have hae : (lacunarySchwartz j : ℝ → ℂ) =ᵐ[volume] 0 := by
    have h1 := (SchwartzMap.coeFn_toLp (lacunarySchwartz j) (p := 2) (μ := volume)).symm
    have h2 : ((0 : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 0 := Lp.coeFn_zero _ _ _
    rw [h0] at h1
    exact h1.trans h2
  have hfun : (lacunarySchwartz j : ℝ → ℂ) = 0 :=
    (lacunarySchwartz j).continuous.ae_eq_iff_eq volume continuous_const |>.1 hae
  have hsch : lacunarySchwartz j = 0 := by ext x; exact congrFun hfun x
  have hval := fourier_lacunarySchwartz_apply j ((2 : ℝ) ^ j * (7 / 4 : ℝ))
  rw [hsch, FourierTransform.fourier_zero, zero_apply, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul] at hval
  have hone : lacunaryFreqBump (7 / 4 : ℝ) = 1 :=
    lacunaryFreqBump.one_of_mem_closedBall (mem_closedBall_self lacunaryFreqBump.rIn_pos.le)
  rw [hone, Complex.ofReal_one] at hval
  exact one_ne_zero hval.symm

/-- **Strictness witness for the real interpolation scale
(`\label{prop:ris-real-interp-witnesses}`):** there exists a lacunary element `w ∈ H^1(ℝ, ℂ)`
(with dyadic `L^2` block norms `(1 + j)⁻¹ ∈ ℓ² \ ℓ¹`) whose tempered distribution does not lie in
`(H^0(ℝ, ℂ), H^2(ℝ, ℂ))_{1/2, 1} ≃L[ℂ] B^1_{2, 1}(ℝ; ℂ)`. -/
theorem exists_hilbertSobolev_not_mem_besselPotentialKMethod_one :
    ∃ w : H^{(1 : ℝ)}(ℝ, ℂ),
      ∀ u : (besselPotentialCouple ℝ ℂ 0 2 2 2).KMethodSpace (1 / 2) 1,
        (besselPotentialCouple ℝ ℂ 0 2 2 2).sumSpaceEmbed
            (CompatibleCouple.KMethodSpace.toSumₗ u) ≠ w.toDistr := by
  let v : ℕ → Lp ℂ 2 (volume : Measure ℝ) :=
    fun j ↦ (‖(lacunarySchwartz j).toLp 2‖ : ℂ)⁻¹ • (lacunarySchwartz j).toLp 2
  have hv_norm (j : ℕ) : ‖v j‖ = 1 := by
    have hpos := norm_lacunarySchwartz_toLp_pos j
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      inv_mul_cancel₀ hpos.ne']
  have hv_lp (j k : ℕ) :
      littlewoodPaleyBlock ℂ lacunaryBump k (v j : 𝓢'(ℝ, ℂ)) =
        if k = j + 1 then (v j : 𝓢'(ℝ, ℂ)) else 0 := by
    rw [Lp.toTemperedDistribution_smul, map_smul, Lp.toTemperedDistribution_toLp_eq,
      littlewoodPaleyBlock_toTemperedDistributionCLM_eq_ite lacunaryBump
        (lacunarySchwartz_lp_eq_ite j) k]
    split_ifs <;> simp
  have hv_enlarged (j : ℕ) :
      besovEnlargedBlock ℂ lacunaryBump (j + 1) (v j : 𝓢'(ℝ, ℂ)) = (v j : 𝓢'(ℝ, ℂ)) := by
    have hself : (v j : 𝓢'(ℝ, ℂ)) =
        littlewoodPaleyBlock ℂ lacunaryBump (j + 1) (v j : 𝓢'(ℝ, ℂ)) := by
      simp [hv_lp]
    conv_lhs => rw [hself]
    rw [besovEnlargedBlock_littlewoodPaleyBlock, ← hself]
  let bFun : ℕ → Lp ℂ 2 (volume : Measure ℝ)
    | 0 => 0
    | j + 1 => (((j + 1 : ℕ) : ℝ) : ℂ)⁻¹ • v j
  have hb_norm_succ (j : ℕ) : ‖bFun (j + 1)‖ = ((j + 1 : ℕ) : ℝ)⁻¹ := by
    simp only [bFun, norm_smul, norm_inv, Complex.norm_real, Real.norm_natCast,
      hv_norm j, mul_one]
  have hb_mem : Memℓp bFun 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹) :=
      Real.summable_nat_pow_inv.2 one_lt_two
    refine (summable_nat_add_iff 1).1 ?_
    refine ((summable_nat_add_iff 1).2 hsum).congr fun j ↦ ?_
    rw [hb_norm_succ, ENNReal.toReal_ofNat, Real.rpow_two, inv_pow]
  let b : lp (fun _ : ℕ ↦ Lp ℂ 2 (volume : Measure ℝ)) 2 := ⟨bFun, hb_mem⟩
  let uBesov : BesovSpace ℂ lacunaryBump 1 2 2 := besovSynthesisCLM ℂ lacunaryBump 1 2 2 b
  have hu_block_norm (j : ℕ) : ‖uBesov.weightedBlocks (j + 1)‖ = ((j + 1 : ℕ) : ℝ)⁻¹ := by
    have hlim := tendsto_sum_besovEnlargedBlock_besovSynthesisCLM ℂ lacunaryBump 1 2 2 b
    have hlim_blk : Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
        littlewoodPaleyBlock ℂ lacunaryBump (j + 1)
          (besovEnlargedBlock ℂ lacunaryBump k
            ((((2 : ℝ) ^ ((1 : ℝ) * k) : ℝ) : ℂ)⁻¹ • (b k : 𝓢'(ℝ, ℂ)))))
        atTop (𝓝 (littlewoodPaleyBlock ℂ lacunaryBump (j + 1) uBesov.toDistr)) := by
      simpa only [Function.comp_def, map_sum] using
        ((littlewoodPaleyBlock ℂ lacunaryBump (j + 1)).continuous.tendsto _).comp hlim
    have hterm (k : ℕ) :
        littlewoodPaleyBlock ℂ lacunaryBump (j + 1)
          (besovEnlargedBlock ℂ lacunaryBump k
            ((((2 : ℝ) ^ ((1 : ℝ) * k) : ℝ) : ℂ)⁻¹ • (b k : 𝓢'(ℝ, ℂ)))) =
          if k = j + 1 then
            (((2 : ℝ) ^ ((1 : ℝ) * (j + 1 : ℕ)) : ℝ) : ℂ)⁻¹ • (b (j + 1) : 𝓢'(ℝ, ℂ))
          else 0 := by
      rcases k with _ | m
      · change littlewoodPaleyBlock ℂ lacunaryBump (j + 1)
          (besovEnlargedBlock ℂ lacunaryBump 0
            (_ • ((0 : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)))) = _
        simp [Lp.toTemperedDistribution_zero]
      · change littlewoodPaleyBlock ℂ lacunaryBump (j + 1)
          (besovEnlargedBlock ℂ lacunaryBump (m + 1)
            (_ • (((((m + 1 : ℕ) : ℝ) : ℂ)⁻¹ • v m : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)))) = _
        rw [Lp.toTemperedDistribution_smul, map_smul, map_smul, map_smul, map_smul,
          hv_enlarged m, hv_lp m (j + 1)]
        by_cases hjm : m = j
        · subst hjm
          simp only [↓reduceIte, b, bFun, Lp.toTemperedDistribution_smul]
        · simp [hjm, Ne.symm hjm]
    have hblk_eq : littlewoodPaleyBlock ℂ lacunaryBump (j + 1) uBesov.toDistr =
        (((2 : ℝ) ^ ((1 : ℝ) * (j + 1 : ℕ)) : ℝ) : ℂ)⁻¹ • (b (j + 1) : 𝓢'(ℝ, ℂ)) := by
      simp_rw [hterm] at hlim_blk
      have hev : ∀ᶠ N in atTop,
          (∑ k ∈ Finset.range N,
            if k = j + 1 then
              (((2 : ℝ) ^ ((1 : ℝ) * (j + 1 : ℕ)) : ℝ) : ℂ)⁻¹ • (b (j + 1) : 𝓢'(ℝ, ℂ))
            else 0) =
            (((2 : ℝ) ^ ((1 : ℝ) * (j + 1 : ℕ)) : ℝ) : ℂ)⁻¹ • (b (j + 1) : 𝓢'(ℝ, ℂ)) := by
        filter_upwards [eventually_ge_atTop (j + 2)] with N hN
        have hmem : j + 1 ∈ Finset.range N := Finset.mem_range.2 (by omega)
        simp [Finset.sum_ite_eq', hmem]
      exact tendsto_nhds_unique hlim_blk (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    have hwb : uBesov.weightedBlocks (j + 1) = b (j + 1) := by
      refine LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        uBesov.coe_weightedBlocks_apply, hblk_eq, smul_smul]
      have hne : (((2 : ℝ) ^ ((1 : ℝ) * (j + 1 : ℕ)) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos two_pos _).ne'
      rw [mul_inv_cancel₀ hne, one_smul]
    rw [hwb]
    exact hb_norm_succ j
  refine ⟨BesovSpace.equivBesselPotentialSpace ℂ lacunaryBump 1 uBesov, fun x hx ↦ ?_⟩
  have hs : (0 : ℝ) ≠ 2 := by norm_num
  have hθ : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hs1 : (1 - 1 / 2 : ℝ) * 0 + 1 / 2 * 2 = 1 := by norm_num
  let u₁ : BesovSpace ℂ lacunaryBump 1 2 1 :=
    BesovSpace.copyEquiv ℂ lacunaryBump 2 1 hs1
      (besselPotentialKMethodEquiv ℂ lacunaryBump hs hθ 2 1 x)
  have hu₁_distr : u₁.toDistr = uBesov.toDistr := by
    simp only [u₁, BesovSpace.toDistr_copyEquiv, toDistr_besselPotentialKMethodEquiv, hx,
      BesovSpace.toDistr_equivBesselPotentialSpace]
  have hu₁_norm (j : ℕ) : ‖u₁.weightedBlocks (j + 1)‖ = ((j + 1 : ℕ) : ℝ)⁻¹ := by
    rw [BesovSpace.norm_weightedBlocks_apply,
      BesovSpace.block_eq_of_toDistr_eq hu₁_distr (j + 1),
      ← BesovSpace.norm_weightedBlocks_apply, hu_block_norm j]
  have hsum_all : Summable (fun k : ℕ ↦ ‖u₁.weightedBlocks k‖) :=
    (lp.hasSum_norm_one u₁.weightedBlocks).summable
  have hsum_inv : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    refine (summable_nat_add_iff 1).1 ?_
    exact ((summable_nat_add_iff 1).2 hsum_all).congr fun j ↦ by
      simpa only [Nat.cast_add, Nat.cast_one] using hu₁_norm j
  exact Real.not_summable_natCast_inv hsum_inv

/-- **Non-surjectivity of `(H^0(ℝ, ℂ), H^2(ℝ, ℂ))_{1/2, 1} →L[ℂ] H^1(ℝ, ℂ)`
(`\label{prop:ris-real-interp-witnesses}`):** for any radial bump `φ : ContDiffBump (0 : ℝ)`, the
canonical real-interpolation embedding from `(H^0(ℝ, ℂ), H^2(ℝ, ℂ))_{1/2, 1}` into
`H^{(1 - 1/2) * 0 + (1/2) * 2}(ℝ, ℂ)` is not surjective. -/
theorem not_surjective_besselPotentialKMethod_one_to_hilbert (φ : ContDiffBump (0 : ℝ)) :
    ¬ Function.Surjective
      ((BesovSpace.equivBesselPotentialSpace ℂ φ
          ((1 - 1 / 2 : ℝ) * 0 + 1 / 2 * 2)).toContinuousLinearMap.comp
        ((BesovSpace.inclusion ℂ φ 2 le_rfl (by norm_num : (1 : ℝ≥0∞) ≤ 2)).comp
          (besselPotentialKMethodEquiv ℂ φ (by norm_num : (0 : ℝ) ≠ 2)
            (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) 2 1).toContinuousLinearMap)) := by
  intro hsurj
  obtain ⟨w, hw⟩ := exists_hilbertSobolev_not_mem_besselPotentialKMethod_one
  have hs1 : (1 - 1 / 2 : ℝ) * 0 + 1 / 2 * 2 = 1 := by norm_num
  let w' : H^{(1 - 1 / 2 : ℝ) * 0 + 1 / 2 * 2}(ℝ, ℂ) := hs1.symm ▸ w
  have hw'_distr : w'.toDistr = w.toDistr := by
    have hcast : ∀ {s : ℝ} (h : s = 1), (h.symm ▸ w : H^{s}(ℝ, ℂ)).toDistr = w.toDistr := by
      rintro _ rfl
      rfl
    exact hcast hs1
  obtain ⟨u, hu⟩ := hsurj w'
  refine hw u ?_
  have hd := congrArg BesselPotentialSpace.toDistr hu
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    BesovSpace.toDistr_equivBesselPotentialSpace, BesovSpace.toDistr_inclusion,
    toDistr_besselPotentialKMethodEquiv, hw'_distr] at hd
  exact hd

end RealInterpolationWitnesses

end HarmonicAnalysis
