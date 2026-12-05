/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.ProbabilisticProof.UniqueGames
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Probability.Distributions.BivariateGaussian
public import PaperLib.Probability.Distributions.StdNormal.Basic
public import PaperLib.Probability.Cdf.ERealQuantile
public import PaperLib.Meta.Megatheorem
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.PolynomialTime.Basic

/-!
# Austrin--Khot--Safra Unique Games Hardness of Independent Set

Formalizes the Gaussian noise stability profile $\Gamma_\rho(\mu)$, internal edge counts and
Austrin--Khot--Safra Independent Set promise sets on finite simple graphs `SimpleGraph.FinGraph`,
unconditional promise disjointness and concrete $K_2$ / $K_N$ non-vacuity witnesses, hypothesis
sharpness counterexamples under standard Lean axioms, and the Austrin--Khot--Safra (2011) Unique
Games hardness `megatheorem` together with its unrestricted, $3$-SAT reduction, constant-factor
Independent Set / Vertex Cover gap, and $\mathrm{P} = \mathrm{NP}$ separator-collapse
corollaries.

## Main definitions

- **Gaussian noise stability profile**: `PaperLib.Computability.gaussianNoiseStability`.
- **Internal edge counts and AKS promise sets**: `PaperLib.Computability.internalEdgeCount`,
  `PaperLib.Computability.aksYesSet`, `PaperLib.Computability.aksNoSet`,
  `PaperLib.Computability.aksYesUnrestrictedSet`,
  `PaperLib.Computability.aksNoUnrestrictedSet`.

## Main results

- **Gaussian stability properties (standard Lean axioms)**:
  `PaperLib.Computability.gaussianNoiseStability_eq_bivariateStdGaussianCdfEReal`,
  `PaperLib.Computability.gaussianNoiseStability_nonneg`,
  `PaperLib.Computability.gaussianNoiseStability_le_one`,
  `PaperLib.Computability.gaussianNoiseStability_zero`,
  `PaperLib.Computability.gaussianNoiseStability_one`,
  `PaperLib.Computability.gaussianNoiseStability_neg_one`,
  `PaperLib.Computability.monotone_gaussianNoiseStability`,
  `PaperLib.Computability.gaussianNoiseStability_pos`,
  `PaperLib.Computability.strictMonoOn_gaussianNoiseStability_corr`,
  `PaperLib.Computability.max_two_mul_sub_one_le_gaussianNoiseStability`,
  `PaperLib.Computability.gaussianNoiseStability_le_sq`.
- **Internal edge counts, disjointness, witnesses, & sharpness (standard Lean axioms)**:
  `PaperLib.Computability.internalEdgeCount_le_natCard_edgeSet`,
  `PaperLib.Computability.isIndepSet_iff_internalEdgeCount_eq_zero`,
  `PaperLib.Computability.disjoint_aksYesSet_aksNoSet`,
  `PaperLib.Computability.k2_mem_aksYesSet`,
  `PaperLib.Computability.completeGraph_mem_aksNoSet`,
  `PaperLib.Computability.isPromiseNPHard_aksUnrestricted`,
  `PaperLib.Computability.not_isPromiseNPHard_aks_of_nonpos`,
  `PaperLib.Computability.k2_mem_aksYesSet_inter_aksNoSet_half`,
  `PaperLib.Computability.aksNoSet_subset_aksYesSet_of_nonpos`,
  `PaperLib.Computability.not_posSemidef_bivariateCorrMatrix_of_half_lt_lt_one`.
- **Austrin--Khot--Safra hardness pillar & `@[megatheorem_corollary]` consequences**:
  `PaperLib.Computability.austrin_khot_safra_independentSet_hardness`,
  `PaperLib.Computability.aks_unrestricted_isPromiseNPHard`,
  `PaperLib.Computability.aks_threeSAT_gap_reduction`,
  `PaperLib.Computability.aks_indepSet_gap_isPromiseNPHard`,
  `PaperLib.Computability.aks_vertexCover_gap_isPromiseNPHard`,
  `PaperLib.Computability.aks_inP_of_separator`,
  `PaperLib.Computability.aks_threeSAT_inP_of_separator`.

## References

- P. Austrin, S. Khot, and M. Safra, "Inapproximability of Vertex Cover and Independent Set in
  Bounded Degree Graphs", *Theory of Computing* **7** (2011), Article 3, pp. 27--43
  (DOI: 10.4086/toc.2011.v007a003), Theorem 1.1.
- R. L. Plackett, "A reduction formula for normal multivariate integrals", *Biometrika* **41**
  (1954), 351--360.
- S. Khot, "On the power of unique 2-prover 1-round games", *Proc. 34th Annual ACM Symposium on
  Theory of Computing (STOC 2002)*, pp. 767--775.
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014.
-/

public section

namespace PaperLib.Computability

open _root_.Computability

/-! ### Section 1: Bivariate Gaussian Stability Profile $\Gamma_\rho(\mu)$ -/

/-- The Gaussian noise stability profile $\Gamma_\rho(\mu) \in \mathbb{R}$, equal to `0` for
`μ ≤ 0`, `1` for `1 ≤ μ`, and the diagonal bivariate standard normal CDF
`Φ₂(Φ⁻¹(μ), Φ⁻¹(μ); ρ)` for `0 < μ < 1`. -/
noncomputable def gaussianNoiseStability (ρ μ : ℝ) : ℝ :=
  if μ ≤ 0 then 0
  else if 1 ≤ μ then 1
  else ProbabilityTheory.bivariateStdGaussianCdf ρ
    (ProbabilityTheory.stdNormalQuantile μ)
    (ProbabilityTheory.stdNormalQuantile μ)

/-- Definitional unfolding of `PaperLib.Computability.gaussianNoiseStability`. -/
theorem gaussianNoiseStability_def (ρ μ : ℝ) :
    gaussianNoiseStability ρ μ =
      (if μ ≤ 0 then 0
      else if 1 ≤ μ then 1
      else ProbabilityTheory.bivariateStdGaussianCdf ρ
        (ProbabilityTheory.stdNormalQuantile μ)
        (ProbabilityTheory.stdNormalQuantile μ)) := by
  rfl

/-- At nonpositive volume `μ ≤ 0`, `gaussianNoiseStability ρ μ = 0`. -/
@[simp, grind =]
theorem gaussianNoiseStability_of_nonpos (ρ : ℝ) {μ : ℝ} (hμ : μ ≤ 0) :
    gaussianNoiseStability ρ μ = 0 := by
  simp [gaussianNoiseStability_def, hμ]

/-- Above unit volume `1 ≤ μ`, `gaussianNoiseStability ρ μ = 1`. -/
@[simp, grind =]
theorem gaussianNoiseStability_of_one_le (ρ : ℝ) {μ : ℝ} (hμ : 1 ≤ μ) :
    gaussianNoiseStability ρ μ = 1 := by
  rw [gaussianNoiseStability_def, ite_eq_right (by linarith), ite_eq_left hμ]

/-- On the open unit interval `μ ∈ (0, 1)`, `gaussianNoiseStability ρ μ` evaluates to the diagonal
bivariate standard normal CDF at `stdNormalQuantile μ`. -/
theorem gaussianNoiseStability_of_mem_Ioo (ρ : ℝ) {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) :
    gaussianNoiseStability ρ μ =
      ProbabilityTheory.bivariateStdGaussianCdf ρ
        (ProbabilityTheory.stdNormalQuantile μ)
        (ProbabilityTheory.stdNormalQuantile μ) := by
  rw [gaussianNoiseStability_def, ite_eq_right (not_le.mpr hμ.1), ite_eq_right (not_le.mpr hμ.2)]

private lemma erealLowerQuantile_stdNormal_eq_top_of_one_le {μ : ℝ} (hμ : 1 ≤ μ) :
    ProbabilityTheory.erealLowerQuantile (ProbabilityTheory.gaussianReal 0 1) μ = ⊤ := by
  rcases eq_or_lt_of_le hμ with rfl | hlt
  · rw [ProbabilityTheory.erealLowerQuantile_of_pos _ one_pos]
    have hempty : {x : ℝ | 1 ≤ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x} =
        ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [← ProbabilityTheory.stdNormalCDF_def x]
      exact ProbabilityTheory.stdNormalCDF_lt_one x
    rw [hempty, Set.image_empty, sInf_empty]
  · exact ProbabilityTheory.erealLowerQuantile_of_one_lt _ hlt

/-- Extended-real equivalence for `gaussianNoiseStability`: for all `ρ, μ : ℝ`,
`gaussianNoiseStability ρ μ` equals `bivariateStdGaussianCdfEReal` evaluated at the extended
standard normal quantile `erealLowerQuantile (gaussianReal 0 1) μ`. -/
theorem gaussianNoiseStability_eq_bivariateStdGaussianCdfEReal (ρ μ : ℝ) :
    gaussianNoiseStability ρ μ =
      ProbabilityTheory.bivariateStdGaussianCdfEReal ρ
        (ProbabilityTheory.erealLowerQuantile (ProbabilityTheory.gaussianReal 0 1) μ)
        (ProbabilityTheory.erealLowerQuantile (ProbabilityTheory.gaussianReal 0 1) μ) := by
  by_cases h0 : μ ≤ 0
  · rw [gaussianNoiseStability_of_nonpos ρ h0,
      ProbabilityTheory.erealLowerQuantile_of_nonpos _ h0,
      ProbabilityTheory.bivariateStdGaussianCdfEReal_bot_left]
  · by_cases h1 : 1 ≤ μ
    · rw [gaussianNoiseStability_of_one_le ρ h1,
        erealLowerQuantile_stdNormal_eq_top_of_one_le h1,
        ProbabilityTheory.bivariateStdGaussianCdfEReal_top_top]
    · have hμ : μ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge h0, lt_of_not_ge h1⟩
      rw [gaussianNoiseStability_of_mem_Ioo ρ hμ,
        ProbabilityTheory.erealLowerQuantile_eq_quantile _ hμ.1 hμ.2,
        ← ProbabilityTheory.stdNormalQuantile_eq_quantile,
        ProbabilityTheory.bivariateStdGaussianCdfEReal_coe_coe]

/-- `gaussianNoiseStability ρ μ` is nonnegative everywhere. -/
theorem gaussianNoiseStability_nonneg (ρ μ : ℝ) : 0 ≤ gaussianNoiseStability ρ μ := by
  rw [gaussianNoiseStability_def]
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact ProbabilityTheory.bivariateStdGaussianCdf_nonneg _ _ _

/-- `gaussianNoiseStability ρ μ` is at most `1` everywhere. -/
theorem gaussianNoiseStability_le_one (ρ μ : ℝ) : gaussianNoiseStability ρ μ ≤ 1 := by
  rw [gaussianNoiseStability_def]
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact ProbabilityTheory.bivariateStdGaussianCdf_le_one _ _ _

/-- At zero correlation `ρ = 0`, `gaussianNoiseStability 0 μ = μ ^ 2` for `μ ∈ [0, 1]`. -/
@[simp, grind =]
theorem gaussianNoiseStability_zero {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    gaussianNoiseStability 0 μ = μ ^ 2 := by
  rcases eq_or_lt_of_le hμ.1 with rfl | h0
  · norm_num [gaussianNoiseStability_of_nonpos]
  · rcases eq_or_lt_of_le hμ.2 with rfl | h1
    · norm_num [gaussianNoiseStability_of_one_le]
    · rw [gaussianNoiseStability_of_mem_Ioo 0 ⟨h0, h1⟩,
        ProbabilityTheory.bivariateStdGaussianCdf_zero,
        ProbabilityTheory.cdf_gaussianReal_stdNormalQuantile h0 h1]
      ring

/-- At correlation `ρ = 1`, `gaussianNoiseStability 1 μ = μ` for `μ ∈ [0, 1]`. -/
@[simp, grind =]
theorem gaussianNoiseStability_one {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    gaussianNoiseStability 1 μ = μ := by
  rcases eq_or_lt_of_le hμ.1 with rfl | h0
  · simp [gaussianNoiseStability_of_nonpos]
  · rcases eq_or_lt_of_le hμ.2 with rfl | h1
    · simp [gaussianNoiseStability_of_one_le]
    · rw [gaussianNoiseStability_of_mem_Ioo 1 ⟨h0, h1⟩,
        ProbabilityTheory.bivariateStdGaussianCdf_one,
        ProbabilityTheory.cdf_gaussianReal_stdNormalQuantile h0 h1, min_self]

/-- At correlation `ρ = -1`, `gaussianNoiseStability (-1) μ = max (2 * μ - 1) 0` for
`μ ∈ [0, 1]`. -/
@[simp, grind =]
theorem gaussianNoiseStability_neg_one {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    gaussianNoiseStability (-1) μ = max (2 * μ - 1) 0 := by
  rcases eq_or_lt_of_le hμ.1 with rfl | h0
  · norm_num [gaussianNoiseStability_of_nonpos]
  · rcases eq_or_lt_of_le hμ.2 with rfl | h1
    · norm_num [gaussianNoiseStability_of_one_le]
    · rw [gaussianNoiseStability_of_mem_Ioo (-1) ⟨h0, h1⟩,
        ProbabilityTheory.bivariateStdGaussianCdf_neg_one,
        ProbabilityTheory.cdf_gaussianReal_stdNormalQuantile h0 h1, max_comm]
      ring_nf

/-- For every fixed `ρ : ℝ`, `μ ↦ gaussianNoiseStability ρ μ` is nondecreasing on `ℝ`. -/
theorem monotone_gaussianNoiseStability (ρ : ℝ) : Monotone (gaussianNoiseStability ρ) := by
  intro μ₁ μ₂ hμ
  by_cases h1 : μ₁ ≤ 0
  · rw [gaussianNoiseStability_of_nonpos ρ h1]
    exact gaussianNoiseStability_nonneg ρ μ₂
  · by_cases h2 : 1 ≤ μ₂
    · rw [gaussianNoiseStability_of_one_le ρ h2]
      exact gaussianNoiseStability_le_one ρ μ₁
    · have hμ₁ : μ₁ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_not_ge h1, lt_of_le_of_lt hμ (lt_of_not_ge h2)⟩
      have hμ₂ : μ₂ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le (lt_of_not_ge h1) hμ, lt_of_not_ge h2⟩
      rw [gaussianNoiseStability_of_mem_Ioo ρ hμ₁, gaussianNoiseStability_of_mem_Ioo ρ hμ₂,
        ProbabilityTheory.bivariateStdGaussianCdf_def,
        ProbabilityTheory.bivariateStdGaussianCdf_def,
        ProbabilityTheory.jointCdf_def, ProbabilityTheory.jointCdf_def]
      have hq : ProbabilityTheory.stdNormalQuantile μ₁ ≤
          ProbabilityTheory.stdNormalQuantile μ₂ :=
        ProbabilityTheory.strictMonoOn_stdNormalQuantile.monotoneOn hμ₁ hμ₂ hμ
      exact MeasureTheory.measureReal_mono
        (Set.prod_mono (Set.Iic_subset_Iic.mpr hq) (Set.Iic_subset_Iic.mpr hq))

/-- Strict positivity: whenever `|ρ| < 1` and `0 < μ`, one has `0 < gaussianNoiseStability ρ μ`.
-/
theorem gaussianNoiseStability_pos {ρ μ : ℝ} (hρ : |ρ| < 1) (hμ : 0 < μ) :
    0 < gaussianNoiseStability ρ μ := by
  by_cases h1 : 1 ≤ μ
  · rw [gaussianNoiseStability_of_one_le ρ h1]
    exact zero_lt_one
  · have hμ_mem : μ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hμ, lt_of_not_ge h1⟩
    rw [gaussianNoiseStability_of_mem_Ioo ρ hμ_mem,
      ProbabilityTheory.bivariateStdGaussianCdf_def, ProbabilityTheory.jointCdf_def]
    set t := ProbabilityTheory.stdNormalQuantile μ
    have hpos := ProbabilityTheory.bivariateStdGaussian_preimage_Ioo_pos
      (ρ := ρ) (abs_lt.mp hρ)
      (a₁ := ((t - 1 : ℝ) : EReal)) (a₂ := (t : EReal))
      (b₁ := ((t - 1 : ℝ) : EReal)) (b₂ := (t : EReal))
      (EReal.coe_lt_coe_iff.mpr (by linarith))
      (EReal.coe_lt_coe_iff.mpr (by linarith))
    have hsub : Real.toEReal ⁻¹' Set.Ioo ((t - 1 : ℝ) : EReal) (t : EReal) ⊆ Set.Iic t := by
      intro x hx
      exact (EReal.coe_lt_coe_iff.mp hx.2).le
    exact hpos.trans_le (MeasureTheory.measureReal_mono (Set.prod_mono hsub hsub))

/-- For fixed `μ ∈ (0, 1)`, the correlation map `ρ ↦ gaussianNoiseStability ρ μ` is strictly
increasing on `[-1, 1]`. -/
theorem strictMonoOn_gaussianNoiseStability_corr {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun ρ ↦ gaussianNoiseStability ρ μ) (Set.Icc (-1 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hr
  simp only [gaussianNoiseStability_of_mem_Ioo _ hμ]
  set t := ProbabilityTheory.stdNormalQuantile μ
  let f : ℝ → ℝ := fun r ↦ ProbabilityTheory.bivariateStdGaussianCdf r t t
  have hcont : ContinuousOn f (Set.Icc (-1 : ℝ) 1) :=
    ProbabilityTheory.continuousOn_bivariateStdGaussianCdf_corr t t
  have hstrict : StrictMonoOn f (Set.Ioo (-1 : ℝ) 1) :=
    ProbabilityTheory.strictMonoOn_bivariateStdGaussianCdf_corr t t
  let m₁ : ℝ := (2 * r₁ + r₂) / 3
  let m₂ : ℝ := (r₁ + 2 * r₂) / 3
  have hr₁_le : -1 ≤ r₁ := hr₁.1
  have hr₂_le : r₂ ≤ 1 := hr₂.2
  have hm₁_mem : m₁ ∈ Set.Ioo (-1 : ℝ) 1 := by
    dsimp [m₁]
    exact ⟨by linarith, by linarith⟩
  have hm₂_mem : m₂ ∈ Set.Ioo (-1 : ℝ) 1 := by
    dsimp [m₂]
    exact ⟨by linarith, by linarith⟩
  have hm₁₂ : m₁ < m₂ := by dsimp [m₁, m₂]; linarith
  have hr₁_lt_m₁ : r₁ < m₁ := by dsimp [m₁]; linarith
  have hm₂_lt_r₂ : m₂ < r₂ := by dsimp [m₂]; linarith
  have hr₁_le_m₁ : f r₁ ≤ f m₁ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hmem⟩ := Metric.continuousWithinAt_iff.mp (hcont r₁ hr₁) ε hε
    let d : ℝ := min ((m₁ - r₁) / 2) (δ / 2)
    have hd_pos : 0 < d := lt_min (half_pos (sub_pos.mpr hr₁_lt_m₁)) (half_pos hδ)
    have hd_lt_δ : d < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    let x : ℝ := r₁ + d
    have hx_dist : dist x r₁ < δ := by
      rw [Real.dist_eq, show x - r₁ = d by dsimp [x]; ring, abs_of_pos hd_pos]
      exact hd_lt_δ
    have hx_gt : r₁ < x := by dsimp [x]; linarith
    have hx_lt : x < m₁ := by
      have hd_le : d ≤ (m₁ - r₁) / 2 := min_le_left _ _
      dsimp [x]
      linarith
    have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hr₁_le.trans_lt hx_gt, hx_lt.trans hm₁_mem.2⟩
    have hx_Icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩
    have hfx_dist : dist (f x) (f r₁) < ε := hmem hx_Icc hx_dist
    have hfr_le : f r₁ ≤ f x + ε := by
      rw [Real.dist_eq] at hfx_dist
      linarith [(abs_sub_lt_iff.mp hfx_dist).2]
    exact hfr_le.trans (by linarith [(hstrict hx_Ioo hm₁_mem hx_lt).le])
  have hm₂_le_r₂ : f m₂ ≤ f r₂ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hmem⟩ := Metric.continuousWithinAt_iff.mp (hcont r₂ hr₂) ε hε
    let d : ℝ := min ((r₂ - m₂) / 2) (δ / 2)
    have hd_pos : 0 < d := lt_min (half_pos (sub_pos.mpr hm₂_lt_r₂)) (half_pos hδ)
    have hd_lt_δ : d < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    let x : ℝ := r₂ - d
    have hx_dist : dist x r₂ < δ := by
      rw [Real.dist_eq, show x - r₂ = -d by dsimp [x]; ring, abs_neg, abs_of_pos hd_pos]
      exact hd_lt_δ
    have hx_gt : m₂ < x := by
      have hd_le : d ≤ (r₂ - m₂) / 2 := min_le_left _ _
      dsimp [x]
      linarith
    have hx_lt : x < r₂ := by dsimp [x]; linarith
    have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hm₂_mem.1.trans hx_gt, hx_lt.trans_le hr₂_le⟩
    have hx_Icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩
    have hfx_dist : dist (f x) (f r₂) < ε := hmem hx_Icc hx_dist
    have hfx_le : f x ≤ f r₂ + ε := by
      rw [Real.dist_eq] at hfx_dist
      linarith [(abs_sub_lt_iff.mp hfx_dist).1]
    exact (hstrict hm₂_mem hx_Ioo hx_gt).le.trans hfx_le
  exact lt_of_le_of_lt hr₁_le_m₁ (lt_of_lt_of_le (hstrict hm₁_mem hm₂_mem hm₁₂) hm₂_le_r₂)

/-- Lower Fréchet--Hoeffding bound for nonpositive correlations: for `ρ ∈ [-1, 0]` and `μ ∈ [0, 1]`,
`max (2 * μ - 1) 0 ≤ gaussianNoiseStability ρ μ`. -/
theorem max_two_mul_sub_one_le_gaussianNoiseStability {ρ μ : ℝ}
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 0) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    max (2 * μ - 1) 0 ≤ gaussianNoiseStability ρ μ := by
  rw [← gaussianNoiseStability_neg_one hμ]
  rcases eq_or_lt_of_le hμ.1 with rfl | h0
  · simp [gaussianNoiseStability_of_nonpos]
  · rcases eq_or_lt_of_le hμ.2 with rfl | h1
    · simp [gaussianNoiseStability_of_one_le]
    · exact (strictMonoOn_gaussianNoiseStability_corr ⟨h0, h1⟩).monotoneOn
        ⟨le_rfl, by norm_num⟩ ⟨hρ.1, hρ.2.trans zero_le_one⟩ hρ.1

/-- Quadratic upper bound for nonpositive correlations: for `ρ ∈ [-1, 0]` and `μ ∈ [0, 1]`,
`gaussianNoiseStability ρ μ ≤ μ ^ 2`. -/
theorem gaussianNoiseStability_le_sq {ρ μ : ℝ}
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 0) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    gaussianNoiseStability ρ μ ≤ μ ^ 2 := by
  rw [← gaussianNoiseStability_zero hμ]
  rcases eq_or_lt_of_le hμ.1 with rfl | h0
  · simp [gaussianNoiseStability_of_nonpos]
  · rcases eq_or_lt_of_le hμ.2 with rfl | h1
    · simp [gaussianNoiseStability_of_one_le]
    · exact (strictMonoOn_gaussianNoiseStability_corr ⟨h0, h1⟩).monotoneOn
        ⟨hρ.1, hρ.2.trans zero_le_one⟩ ⟨by norm_num, zero_le_one⟩ hρ.2

/-! ### Section 2: Internal Edge Counts, Promise Sets, Disjointness, and Sharpness -/

/-- The internal edge count $e_G(T) = |E(G[T])|$ of a vertex subset `T : Finset (Fin n)` in a
finite simple graph `G : SimpleGraph (Fin n)`. -/
noncomputable def internalEdgeCount {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : ℕ :=
  Nat.card (G.induce (T : Set (Fin n))).edgeSet

/-- Definitional unfolding of `PaperLib.Computability.internalEdgeCount`. -/
theorem internalEdgeCount_def {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :
    internalEdgeCount G T = Nat.card (G.induce (T : Set (Fin n))).edgeSet := by
  rfl

/-- When `[DecidableRel G.Adj]` is available, `internalEdgeCount G T` equals
`(G.induce (T : Set (Fin n))).edgeFinset.card`. -/
theorem internalEdgeCount_eq_card_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (T : Finset (Fin n)) :
    internalEdgeCount G T = (G.induce (T : Set (Fin n))).edgeFinset.card := by
  rw [internalEdgeCount_def, Nat.card_eq_fintype_card,
    ← Fintype.card_coe (G.induce (T : Set (Fin n))).edgeFinset]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun e ↦ ?_)
  exact SimpleGraph.mem_edgeFinset.symm

/-- The internal edge count of any subset `T` is at most the total edge count `Nat.card G.edgeSet`.
-/
theorem internalEdgeCount_le_natCard_edgeSet {n : ℕ} (G : SimpleGraph (Fin n))
    (T : Finset (Fin n)) :
    internalEdgeCount G T ≤ Nat.card G.edgeSet := by
  classical
  let f : (G.induce (T : Set (Fin n))).edgeSet → G.edgeSet :=
    fun e ↦ ⟨e.1.map Subtype.val, by
      rcases e with ⟨⟨u, v⟩, he⟩
      simpa [SimpleGraph.mem_edgeSet] using he⟩
  have hf : Function.Injective f := by
    intro e₁ e₂ h
    ext1
    have h' : e₁.1.map Subtype.val = e₂.1.map Subtype.val := congrArg Subtype.val h
    exact Sym2.map.injective Subtype.val_injective h'
  exact Nat.card_le_card_of_injective f hf

/-- The empty vertex set spans `0` internal edges. -/
@[simp, grind =]
theorem internalEdgeCount_empty {n : ℕ} (G : SimpleGraph (Fin n)) :
    internalEdgeCount G ∅ = 0 := by
  rw [internalEdgeCount_def]
  have hemp : IsEmpty (G.induce ((∅ : Finset (Fin n)) : Set (Fin n))).edgeSet := by
    refine ⟨fun ⟨e, he⟩ ↦ ?_⟩
    rcases e with ⟨⟨u, hu⟩, ⟨v, _⟩⟩
    simp at hu
  exact Nat.card_of_isEmpty

/-- The full vertex set `Finset.univ` spans all edges of `G`. -/
@[simp, grind =]
theorem internalEdgeCount_univ {n : ℕ} (G : SimpleGraph (Fin n)) :
    internalEdgeCount G Finset.univ = Nat.card G.edgeSet := by
  rw [internalEdgeCount_def]
  refine Nat.card_congr ?_
  exact
    { toFun := fun ⟨e, he⟩ ↦ ⟨e.map Subtype.val, by
        rcases e with ⟨⟨u, _⟩, ⟨v, _⟩⟩
        simpa [SimpleGraph.mem_edgeSet] using he⟩
      invFun := fun ⟨e, he⟩ ↦ ⟨e.map (fun x ↦ ⟨x, by simp⟩), by
        rcases e with ⟨u, v⟩
        simpa [SimpleGraph.mem_edgeSet] using he⟩
      left_inv := fun ⟨e, _⟩ ↦ by
        ext1
        rcases e with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        simp
      right_inv := fun ⟨e, _⟩ ↦ by
        ext1
        rcases e with ⟨u, v⟩
        simp }

/-- A vertex subset `T : Finset (Fin n)` is independent in `G` if and only if
`internalEdgeCount G T = 0`. -/
theorem isIndepSet_iff_internalEdgeCount_eq_zero {n : ℕ} (G : SimpleGraph (Fin n))
    (T : Finset (Fin n)) :
    G.IsIndepSet (T : Set (Fin n)) ↔ internalEdgeCount G T = 0 := by
  classical
  let _ : Finite (G.induce (T : Set (Fin n))).edgeSet := (Set.toFinite _).to_subtype
  rw [internalEdgeCount_def, Nat.card_eq_zero,
    or_iff_left (Finite.not_infinite inferInstance), Set.isEmpty_coe_sort]
  constructor
  · intro hT
    ext e
    rcases e with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj, Set.mem_empty_iff_false, iff_false]
    exact fun hadj ↦ hT hu hv (G.ne_of_adj hadj) hadj
  · intro hemp u hu v hv huv adj
    have hmem : s(⟨u, hu⟩, ⟨v, hv⟩) ∈ (G.induce (T : Set (Fin n))).edgeSet := adj
    rw [hemp] at hmem
    exact hmem

/-- Every graph with `G.edgeSet.Nonempty` has at least `1` edge. -/
theorem one_le_natCard_edgeSet_of_edgeSet_nonempty {n : ℕ} {G : SimpleGraph (Fin n)}
    (hE : G.edgeSet.Nonempty) : 1 ≤ Nat.card G.edgeSet := by
  let _ : Nonempty G.edgeSet := hE.to_subtype
  exact Nat.card_pos

/-- Every graph with `G.edgeSet.Nonempty` has at least `2` vertices. -/
theorem two_le_of_edgeSet_nonempty {n : ℕ} {G : SimpleGraph (Fin n)}
    (hE : G.edgeSet.Nonempty) : 2 ≤ n := by
  obtain ⟨e, he⟩ := hE
  rcases e with ⟨u, v⟩
  have hne : u ≠ v := G.ne_of_adj (by simpa [SimpleGraph.mem_edgeSet] using he)
  have hu : u.1 < n := u.isLt
  have hv : v.1 < n := v.isLt
  have hval : u.1 ≠ v.1 := fun h ↦ hne (Fin.ext h)
  omega

/-- On the complete graph `⊤ : SimpleGraph (Fin n)`, the internal edge count of `T` equals
`T.card.choose 2`. -/
theorem internalEdgeCount_top {n : ℕ} (T : Finset (Fin n)) :
    internalEdgeCount (⊤ : SimpleGraph (Fin n)) T = T.card.choose 2 := by
  classical
  rw [internalEdgeCount_def]
  have hind : ((⊤ : SimpleGraph (Fin n)).induce (T : Set (Fin n))) = ⊤ := by
    ext ⟨u, _⟩ ⟨v, _⟩
    simp [SimpleGraph.top_adj]
  rw [hind, Nat.card_eq_fintype_card, ← Fintype.card_coe T,
    ← SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    ← Fintype.card_coe (⊤ : SimpleGraph (T : Set (Fin n))).edgeFinset]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun e ↦ ?_)
  exact SimpleGraph.mem_edgeFinset.symm

/-- On the complete graph `⊤ : SimpleGraph (Fin n)`, the total edge count equals `n.choose 2`. -/
theorem natCard_edgeSet_top (n : ℕ) :
    Nat.card (⊤ : SimpleGraph (Fin n)).edgeSet = n.choose 2 := by
  rw [← internalEdgeCount_univ, internalEdgeCount_top, Finset.card_univ, Fintype.card_fin]

/-- The Austrin--Khot--Safra yes-promise set $\mathrm{Yes}_{\mathrm{AKS}}(q)$: nonempty-edge
finite simple graphs `⟨n, G⟩ : SimpleGraph.FinGraph` admitting an independent set of size at least
`q * n`. -/
def aksYesSet (q : ℚ) : Set SimpleGraph.FinGraph :=
  {I | I.2.edgeSet.Nonempty ∧
    ∃ S : Finset (Fin I.1),
      I.2.IsIndepSet (S : Set (Fin I.1)) ∧ (q : ℝ) * (I.1 : ℝ) ≤ (S.card : ℝ)}

/-- Definitional unfolding of `PaperLib.Computability.aksYesSet`. -/
theorem aksYesSet_def (q : ℚ) :
    aksYesSet q =
      {I : SimpleGraph.FinGraph | I.2.edgeSet.Nonempty ∧
        ∃ S : Finset (Fin I.1),
          I.2.IsIndepSet (S : Set (Fin I.1)) ∧ (q : ℝ) * (I.1 : ℝ) ≤ (S.card : ℝ)} := by
  rfl

/-- Membership characterization for `PaperLib.Computability.aksYesSet`. -/
lemma mem_aksYesSet_iff {q : ℚ} {I : SimpleGraph.FinGraph} :
    I ∈ aksYesSet q ↔
      I.2.edgeSet.Nonempty ∧
        ∃ S : Finset (Fin I.1),
          I.2.IsIndepSet (S : Set (Fin I.1)) ∧ (q : ℝ) * (I.1 : ℝ) ≤ (S.card : ℝ) := Iff.rfl

/-- The Austrin--Khot--Safra no-promise set $\mathrm{No}_{\mathrm{AKS}}(q, \varepsilon)$:
nonempty-edge finite simple graphs `⟨n, G⟩ : SimpleGraph.FinGraph` in which every vertex subset
`T ⊆ Fin n` spans at least `|E(G)| * (Γ_{-q/(1 - q)}(|T| / n) - ε)` internal edges. -/
noncomputable def aksNoSet (q : ℚ) (ε : ℝ) : Set SimpleGraph.FinGraph :=
  {I | I.2.edgeSet.Nonempty ∧
    ∀ T : Finset (Fin I.1),
      (Nat.card I.2.edgeSet : ℝ) *
        (gaussianNoiseStability (-(q : ℝ) / (1 - (q : ℝ))) ((T.card : ℝ) / (I.1 : ℝ)) - ε) ≤
        (internalEdgeCount I.2 T : ℝ)}

/-- Definitional unfolding of `PaperLib.Computability.aksNoSet`. -/
theorem aksNoSet_def (q : ℚ) (ε : ℝ) :
    aksNoSet q ε =
      {I : SimpleGraph.FinGraph | I.2.edgeSet.Nonempty ∧
        ∀ T : Finset (Fin I.1),
          (Nat.card I.2.edgeSet : ℝ) *
            (gaussianNoiseStability (-(q : ℝ) / (1 - (q : ℝ)))
              ((T.card : ℝ) / (I.1 : ℝ)) - ε) ≤
            (internalEdgeCount I.2 T : ℝ)} := by
  rfl

/-- Membership characterization for `PaperLib.Computability.aksNoSet`. -/
lemma mem_aksNoSet_iff {q : ℚ} {ε : ℝ} {I : SimpleGraph.FinGraph} :
    I ∈ aksNoSet q ε ↔
      I.2.edgeSet.Nonempty ∧
        ∀ T : Finset (Fin I.1),
          (Nat.card I.2.edgeSet : ℝ) *
            (gaussianNoiseStability (-(q : ℝ) / (1 - (q : ℝ)))
              ((T.card : ℝ) / (I.1 : ℝ)) - ε) ≤
            (internalEdgeCount I.2 T : ℝ) := Iff.rfl

/-- The edge-unrestricted Austrin--Khot--Safra yes-promise set
$\widetilde{\mathrm{Yes}}_{\mathrm{AKS}}(q)$, omitting the nonempty-edge requirement. -/
def aksYesUnrestrictedSet (q : ℚ) : Set SimpleGraph.FinGraph :=
  {I | ∃ S : Finset (Fin I.1),
    I.2.IsIndepSet (S : Set (Fin I.1)) ∧ (q : ℝ) * (I.1 : ℝ) ≤ (S.card : ℝ)}

/-- The edge-unrestricted Austrin--Khot--Safra no-promise set
$\widetilde{\mathrm{No}}_{\mathrm{AKS}}(q, \varepsilon)$, omitting the nonempty-edge requirement.
-/
noncomputable def aksNoUnrestrictedSet (q : ℚ) (ε : ℝ) : Set SimpleGraph.FinGraph :=
  {I | ∀ T : Finset (Fin I.1),
    (Nat.card I.2.edgeSet : ℝ) *
      (gaussianNoiseStability (-(q : ℝ) / (1 - (q : ℝ))) ((T.card : ℝ) / (I.1 : ℝ)) - ε) ≤
      (internalEdgeCount I.2 T : ℝ)}

/-- `aksYesSet q` is contained in `aksYesUnrestrictedSet q`. -/
theorem aksYesSet_subset_aksYesUnrestrictedSet (q : ℚ) :
    aksYesSet q ⊆ aksYesUnrestrictedSet q := fun _ hI ↦ hI.2

/-- `aksNoSet q ε` is contained in `aksNoUnrestrictedSet q ε`. -/
theorem aksNoSet_subset_aksNoUnrestrictedSet (q : ℚ) (ε : ℝ) :
    aksNoSet q ε ⊆ aksNoUnrestrictedSet q ε := fun _ hI ↦ hI.2

/-- **Unconditional promise disjointness**: whenever `0 < q < 1/2` and
`ε < gaussianNoiseStability (-(q : ℝ) / (1 - (q : ℝ))) (q : ℝ)`, the promise sets `aksYesSet q`
and `aksNoSet q ε` are disjoint. -/
theorem disjoint_aksYesSet_aksNoSet {q : ℚ} (_hq0 : 0 < q) (_hq1 : q < 1 / 2) {ε : ℝ}
    (hε : ε < gaussianNoiseStability (-(q : ℝ) / (1 - (q : ℝ))) (q : ℝ)) :
    Disjoint (aksYesSet q) (aksNoSet q ε) := by
  rw [Set.disjoint_left]
  rintro ⟨n, G⟩ ⟨hE, S, hS_ind, hS_card⟩ ⟨_, hNo⟩
  have hn2 : 2 ≤ n := two_le_of_edgeSet_nonempty hE
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hE_pos : (0 : ℝ) < (Nat.card G.edgeSet : ℝ) := by
    exact_mod_cast one_le_natCard_edgeSet_of_edgeSet_nonempty hE
  have hratio : (q : ℝ) ≤ (S.card : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hS_card
  have hmono := monotone_gaussianNoiseStability (-(q : ℝ) / (1 - (q : ℝ))) hratio
  have hbound := hNo S
  have heS : internalEdgeCount G S = 0 :=
    (isIndepSet_iff_internalEdgeCount_eq_zero G S).mp hS_ind
  rw [heS, Nat.cast_zero] at hbound
  have hpos : 0 < (Nat.card G.edgeSet : ℝ) *
      (gaussianNoiseStability (-(q : ℝ) / (1 - (q : ℝ))) ((S.card : ℝ) / (n : ℝ)) - ε) := by
    refine mul_pos hE_pos ?_
    linarith
  linarith

/-- **Positive non-vacuity witness**: for every rational `q ∈ (0, 1/2)`, the `2`-vertex complete
graph `⟨2, ⊤⟩ : SimpleGraph.FinGraph` belongs to `aksYesSet q`. -/
theorem k2_mem_aksYesSet {q : ℚ} (_hq0 : 0 < q) (hq1 : q < 1 / 2) :
    (⟨2, (⊤ : SimpleGraph (Fin 2))⟩ : SimpleGraph.FinGraph) ∈ aksYesSet q := by
  refine ⟨⟨s(0, 1), by simp⟩, {0}, ?_, ?_⟩
  · intro u hu v hv huv
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
    exact False.elim (huv (hu.trans hv.symm))
  · have hqR : (q : ℝ) < 1 / 2 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hq1
    simp only [Finset.card_singleton, Nat.cast_one, Nat.cast_ofNat]
    linarith

/-- **Soundness non-vacuity witness**: for every `q ∈ (0, 1/2)`, every `ε > 0`, and every integer
`N ≥ 2` with `4 * (N - 1) * ε ≥ 1`, the complete graph `⟨N, ⊤⟩` belongs to `aksNoSet q ε`. -/
theorem completeGraph_mem_aksNoSet {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1 / 2) {ε : ℝ}
    (_hε : 0 < ε) {N : ℕ} (hN : 2 ≤ N) (hNε : 1 ≤ 4 * ((N : ℝ) - 1) * ε) :
    (⟨N, (⊤ : SimpleGraph (Fin N))⟩ : SimpleGraph.FinGraph) ∈ aksNoSet q ε := by
  have hE : (⊤ : SimpleGraph (Fin N)).edgeSet.Nonempty := by
    refine ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp [Fin.ext_iff]
  refine ⟨hE, fun T ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hT_le : T.card ≤ N := by simpa using Finset.card_le_univ T
  have hT_leR : (T.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hT_le
  have hμ : (T.card : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hN_pos).mpr hT_leR⟩
  have hq0R : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hq1R : (q : ℝ) < 1 / 2 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hq1
  have hρ_mem : -(q : ℝ) / (1 - (q : ℝ)) ∈ Set.Icc (-1 : ℝ) 0 := by
    have hden : 0 < 1 - (q : ℝ) := by linarith
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hden]
      linarith
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  have hGamma_le : gaussianNoiseStability (-(q : ℝ) / (1 - (q : ℝ)))
      ((T.card : ℝ) / (N : ℝ)) ≤ ((T.card : ℝ) / (N : ℝ)) ^ 2 :=
    gaussianNoiseStability_le_sq hρ_mem hμ
  have hE_eq : (Nat.card (⊤ : SimpleGraph (Fin N)).edgeSet : ℝ) =
      (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    rw [natCard_edgeSet_top, Nat.choose_two_right]
    have hmul : N * (N - 1) = 2 * (N * (N - 1) / 2) :=
      (Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd).symm
    have hcast : ((N * (N - 1) : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hcast2 : ((N * (N - 1) : ℕ) : ℝ) = 2 * ((N * (N - 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hmul
    linarith
  have heT_eq : (internalEdgeCount (⊤ : SimpleGraph (Fin N)) T : ℝ) =
      (T.card : ℝ) * ((T.card : ℝ) - 1) / 2 := by
    rw [internalEdgeCount_top, Nat.choose_two_right]
    rcases Nat.eq_zero_or_pos T.card with h0 | hpos
    · simp [h0]
    · have hmul : T.card * (T.card - 1) = 2 * (T.card * (T.card - 1) / 2) :=
        (Nat.mul_div_cancel' (Nat.even_mul_pred_self T.card).two_dvd).symm
      have hcast : ((T.card * (T.card - 1) : ℕ) : ℝ) = (T.card : ℝ) * ((T.card : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      have hcast2 : ((T.card * (T.card - 1) : ℕ) : ℝ) =
          2 * ((T.card * (T.card - 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast hmul
      linarith
  have hE_pos : 0 < (Nat.card (⊤ : SimpleGraph (Fin N)).edgeSet : ℝ) := by
    rw [hE_eq]
    positivity
  have hε_lower : 1 / (4 * ((N : ℝ) - 1)) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hquad : ((T.card : ℝ) / (N : ℝ)) ^ 2 - 1 / (4 * ((N : ℝ) - 1)) ≤
      (T.card : ℝ) * ((T.card : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) := by
    have hsq_nonneg : 0 ≤ ((N : ℝ) - 2 * (T.card : ℝ)) ^ 2 := sq_nonneg _
    have hdiff : (T.card : ℝ) * ((T.card : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) -
        (((T.card : ℝ) / (N : ℝ)) ^ 2 - 1 / (4 * ((N : ℝ) - 1))) =
        ((N : ℝ) - 2 * (T.card : ℝ)) ^ 2 / (4 * (N : ℝ) ^ 2 * ((N : ℝ) - 1)) := by
      field_simp [hN_pos.ne', hNm1_pos.ne']
      ring
    have hden_pos : 0 < 4 * (N : ℝ) ^ 2 * ((N : ℝ) - 1) := by positivity
    linarith [div_nonneg hsq_nonneg hden_pos.le]
  have hcomb : gaussianNoiseStability (-(q : ℝ) / (1 - (q : ℝ))) ((T.card : ℝ) / (N : ℝ)) - ε ≤
      (T.card : ℝ) * ((T.card : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) := by
    linarith
  have hmul_le := mul_le_mul_of_nonneg_left hcomb hE_pos.le
  refine hmul_le.trans_eq ?_
  rw [hE_eq, heT_eq]
  field_simp [hN_pos.ne', hNm1_pos.ne']

/-- Concrete witness index `N = ⌈1 / (4ε)⌉₊ + 2` placing `⟨N, K_N⟩` in `aksNoSet q ε` for
every `q ∈ (0, 1/2)` and `ε > 0`. -/
theorem completeGraph_ceil_mem_aksNoSet {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1 / 2) {ε : ℝ}
    (hε : 0 < ε) :
    (⟨Nat.ceil (1 / (4 * ε)) + 2,
      (⊤ : SimpleGraph (Fin (Nat.ceil (1 / (4 * ε)) + 2)))⟩ : SimpleGraph.FinGraph) ∈
      aksNoSet q ε := by
  refine completeGraph_mem_aksNoSet hq0 hq1 hε (by omega) ?_
  have hceil : 1 / (4 * ε) ≤ (Nat.ceil (1 / (4 * ε)) : ℝ) := Nat.le_ceil _
  have hle : 1 / (4 * ε) ≤ ((Nat.ceil (1 / (4 * ε)) + 2 : ℕ) : ℝ) - 1 := by
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 4 * ε)
  have hne : 4 * ε ≠ 0 := by positivity
  rw [one_div_mul_cancel hne] at this
  linarith

/-- **Sharpness (1a): necessity of $E(G) \neq \emptyset$ for disjointness**: the `1`-vertex
edgeless graph `⟨1, ⊥⟩` belongs to both `aksYesUnrestrictedSet q` and `aksNoUnrestrictedSet q ε` for
every `q ∈ (0, 1)` and `ε : ℝ`. -/
theorem k1Bot_mem_aksYesUnrestrictedSet_inter_aksNoUnrestrictedSet {q : ℚ} (_hq0 : 0 < q)
    (hq1 : q < 1) (ε : ℝ) :
    (⟨1, (⊥ : SimpleGraph (Fin 1))⟩ : SimpleGraph.FinGraph) ∈
      aksYesUnrestrictedSet q ∩ aksNoUnrestrictedSet q ε := by
  refine ⟨⟨{0}, ?_, ?_⟩, fun T ↦ ?_⟩
  · intro u _ v _ _ hbot
    exact hbot
  · have hqR : (q : ℝ) ≤ 1 := by exact_mod_cast hq1.le
    simpa using hqR
  · have hemp : (⊥ : SimpleGraph (Fin 1)).edgeSet = ∅ := by
      ext e
      rcases e with ⟨u, v⟩
      simp
    simp [hemp]

/-- **Sharpness (1b): unconditional $\mathrm{NP}$-hardness of the edge-unrestricted promise
problem**: for every `q ∈ (0, 1)` and `ε : ℝ`, `(aksYesUnrestrictedSet q,
aksNoUnrestrictedSet q ε)` is unconditionally promise $\mathrm{NP}$-hard via the constant
reduction to `⟨1, ⊥⟩`. -/
theorem isPromiseNPHard_aksUnrestricted {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) (ε : ℝ) :
    IsPromiseNPHard SimpleGraph.encodeFinGraph
      (aksYesUnrestrictedSet q) (aksNoUnrestrictedSet q ε) := by
  intro α αΓ _ ea L _
  let bot1 : SimpleGraph.FinGraph := ⟨1, ⊥⟩
  refine ⟨fun _ ↦ bot1, computableInPolyTime_const ea SimpleGraph.encodeFinGraph bot1, ?_, ?_⟩
  · intro _ _
    exact (k1Bot_mem_aksYesUnrestrictedSet_inter_aksNoUnrestrictedSet hq0 hq1 ε).1
  · intro _ _
    exact (k1Bot_mem_aksYesUnrestrictedSet_inter_aksNoUnrestrictedSet hq0 hq1 ε).2

/-- **Sharpness (2a): emptiness of `aksNoSet q ε` for `ε ≤ 0`**: whenever `q ∈ (0, 1/2)` and
`ε ≤ 0`, `aksNoSet q ε = ∅`. -/
theorem aksNoSet_eq_empty_of_nonpos {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1 / 2) {ε : ℝ}
    (hε : ε ≤ 0) : aksNoSet q ε = ∅ := by
  ext ⟨n, G⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hE, hNo⟩
  have hn2 : 2 ≤ n := two_le_of_edgeSet_nonempty hE
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hE_pos : (0 : ℝ) < (Nat.card G.edgeSet : ℝ) := by
    exact_mod_cast one_le_natCard_edgeSet_of_edgeSet_nonempty hE
  let T : Finset (Fin n) := {⟨0, by omega⟩}
  have hbound := hNo T
  have heT : internalEdgeCount G T = 0 := by
    rw [← isIndepSet_iff_internalEdgeCount_eq_zero]
    intro u hu v hv huv
    simp only [T, Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
    exact False.elim (huv (hu.trans hv.symm))
  rw [heT, Nat.cast_zero] at hbound
  have hq0R : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hq1R : (q : ℝ) < 1 / 2 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hq1
  have hρ_abs : |-(q : ℝ) / (1 - (q : ℝ))| < 1 := by
    have hden : 0 < 1 - (q : ℝ) := by linarith
    rw [abs_lt]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hden]
      linarith
    · exact (div_neg_of_neg_of_pos (by linarith) hden).trans zero_lt_one
  have hT_pos : (0 : ℝ) < (T.card : ℝ) / (n : ℝ) := by
    simp only [T, Finset.card_singleton, Nat.cast_one]
    positivity
  have hGamma_pos : 0 < gaussianNoiseStability (-(q : ℝ) / (1 - (q : ℝ)))
      ((T.card : ℝ) / (n : ℝ)) :=
    gaussianNoiseStability_pos hρ_abs hT_pos
  have hpos : 0 < (Nat.card G.edgeSet : ℝ) *
      (gaussianNoiseStability (-(q : ℝ) / (1 - (q : ℝ))) ((T.card : ℝ) / (n : ℝ)) - ε) :=
    mul_pos hE_pos (by linarith)
  linarith

/-- **Sharpness (2b): failure of promise $\mathrm{NP}$-hardness for `ε ≤ 0`**: whenever
`q ∈ (0, 1/2)` and `ε ≤ 0`, `(aksYesSet q, aksNoSet q ε)` is not `IsPromiseNPHard`. -/
theorem not_isPromiseNPHard_aks_of_nonpos {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1 / 2) {ε : ℝ}
    (hε : ε ≤ 0) : ¬ IsPromiseNPHard SimpleGraph.encodeFinGraph (aksYesSet q) (aksNoSet q ε) := by
  intro hHard
  obtain ⟨f, _, _, hfNo⟩ := hHard encodeThreeSAT threeSATLanguage threeSATLanguage_inNP
  have hmem := hfNo unsatWitnessThreeSAT unsatWitnessThreeSAT_not_mem
  rw [aksNoSet_eq_empty_of_nonpos hq0 hq1 hε] at hmem
  exact hmem

/-- **Sharpness (3a): promise overlap at $q = 1/2$**: for every `ε > 0`, `⟨2, K₂⟩` belongs to
`aksYesSet (1 / 2) ∩ aksNoSet (1 / 2) ε`. -/
theorem k2_mem_aksYesSet_inter_aksNoSet_half {ε : ℝ} (hε : 0 < ε) :
    (⟨2, (⊤ : SimpleGraph (Fin 2))⟩ : SimpleGraph.FinGraph) ∈
      aksYesSet (1 / 2) ∩ aksNoSet (1 / 2) ε := by
  have hE : (⊤ : SimpleGraph (Fin 2)).edgeSet.Nonempty := ⟨s(0, 1), by simp⟩
  refine ⟨⟨hE, {0}, ?_, ?_⟩, ⟨hE, fun T ↦ ?_⟩⟩
  · intro u hu v hv huv
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
    exact False.elim (huv (hu.trans hv.symm))
  · norm_num
  · have hρ : -((1 / 2 : ℚ) : ℝ) / (1 - ((1 / 2 : ℚ) : ℝ)) = -1 := by norm_num
    have hE_eq : (Nat.card (⊤ : SimpleGraph (Fin 2)).edgeSet : ℝ) = 1 := by
      rw [natCard_edgeSet_top]
      norm_num
    have hT_le : T.card ≤ 2 := by simpa using Finset.card_le_univ T
    rw [hρ, hE_eq, one_mul, internalEdgeCount_top]
    interval_cases hcard : T.card
    · norm_num [gaussianNoiseStability_of_nonpos]
      linarith
    · have hGamma : gaussianNoiseStability (-1) (1 / 2) = 0 := by
        rw [gaussianNoiseStability_neg_one ⟨by norm_num, by norm_num⟩]
        norm_num
      norm_num [hGamma]
      linarith
    · norm_num [gaussianNoiseStability_of_one_le]
      linarith

/-- **Sharpness (3b): triviality for $q \le 0$**: whenever `q ≤ 0`, every nonempty-edge graph lies
in `aksYesSet q`, so `aksNoSet q ε ⊆ aksYesSet q` for every `ε : ℝ`. -/
theorem aksNoSet_subset_aksYesSet_of_nonpos {q : ℚ} (hq : q ≤ 0) (ε : ℝ) :
    aksNoSet q ε ⊆ aksYesSet q := by
  rintro ⟨n, G⟩ ⟨hE, _⟩
  refine ⟨hE, ∅, ?_, ?_⟩
  · simp [SimpleGraph.IsIndepSet]
  · have hqR : (q : ℝ) ≤ 0 := by exact_mod_cast hq
    rw [Finset.card_empty, Nat.cast_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hqR (Nat.cast_nonneg n)

/-- **Sharpness (3b, concrete $q = 0$ overlap)**: for `ε > 0` and `N ≥ 2` with
`4 * (N - 1) * ε ≥ 1`, `⟨N, K_N⟩ ∈ aksYesSet 0 ∩ aksNoSet 0 ε`. -/
theorem completeGraph_mem_aksYesSet_inter_aksNoSet_zero {ε : ℝ} (_hε : 0 < ε) {N : ℕ}
    (hN : 2 ≤ N) (hNε : 1 ≤ 4 * ((N : ℝ) - 1) * ε) :
    (⟨N, (⊤ : SimpleGraph (Fin N))⟩ : SimpleGraph.FinGraph) ∈ aksYesSet 0 ∩ aksNoSet 0 ε := by
  have hE : (⊤ : SimpleGraph (Fin N)).edgeSet.Nonempty := by
    refine ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp [Fin.ext_iff]
  have hNo : (⟨N, (⊤ : SimpleGraph (Fin N))⟩ : SimpleGraph.FinGraph) ∈ aksNoSet 0 ε := by
    refine ⟨hE, fun T ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hT_le : T.card ≤ N := by simpa using Finset.card_le_univ T
    have hμ : (T.card : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hT_le)⟩
    have hρ0 : -((0 : ℚ) : ℝ) / (1 - ((0 : ℚ) : ℝ)) = 0 := by norm_num
    rw [hρ0, gaussianNoiseStability_zero hμ]
    have hE_eq : (Nat.card (⊤ : SimpleGraph (Fin N)).edgeSet : ℝ) =
        (N : ℝ) * ((N : ℝ) - 1) / 2 := by
      rw [natCard_edgeSet_top, Nat.choose_two_right]
      have hmul : N * (N - 1) = 2 * (N * (N - 1) / 2) :=
        (Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd).symm
      have hcast : ((N * (N - 1) : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      have hcast2 : ((N * (N - 1) : ℕ) : ℝ) = 2 * ((N * (N - 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast hmul
      linarith
    have heT_eq : (internalEdgeCount (⊤ : SimpleGraph (Fin N)) T : ℝ) =
        (T.card : ℝ) * ((T.card : ℝ) - 1) / 2 := by
      rw [internalEdgeCount_top, Nat.choose_two_right]
      rcases Nat.eq_zero_or_pos T.card with h0 | hpos
      · simp [h0]
      · have hmul : T.card * (T.card - 1) = 2 * (T.card * (T.card - 1) / 2) :=
          (Nat.mul_div_cancel' (Nat.even_mul_pred_self T.card).two_dvd).symm
        have hcast : ((T.card * (T.card - 1) : ℕ) : ℝ) = (T.card : ℝ) * ((T.card : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
        have hcast2 : ((T.card * (T.card - 1) : ℕ) : ℝ) =
            2 * ((T.card * (T.card - 1) / 2 : ℕ) : ℝ) := by
          exact_mod_cast hmul
        linarith
    have hE_pos : 0 < (Nat.card (⊤ : SimpleGraph (Fin N)).edgeSet : ℝ) := by
      rw [hE_eq]
      positivity
    have hε_lower : 1 / (4 * ((N : ℝ) - 1)) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hquad : ((T.card : ℝ) / (N : ℝ)) ^ 2 - ε ≤
        (T.card : ℝ) * ((T.card : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) := by
      have hsq_nonneg : 0 ≤ ((N : ℝ) - 2 * (T.card : ℝ)) ^ 2 := sq_nonneg _
      have hdiff : (T.card : ℝ) * ((T.card : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) -
          (((T.card : ℝ) / (N : ℝ)) ^ 2 - 1 / (4 * ((N : ℝ) - 1))) =
          ((N : ℝ) - 2 * (T.card : ℝ)) ^ 2 / (4 * (N : ℝ) ^ 2 * ((N : ℝ) - 1)) := by
        field_simp [hN_pos.ne', hNm1_pos.ne']
        ring
      have hden_pos : 0 < 4 * (N : ℝ) ^ 2 * ((N : ℝ) - 1) := by positivity
      linarith [div_nonneg hsq_nonneg hden_pos.le]
    have hmul_le := mul_le_mul_of_nonneg_left hquad hE_pos.le
    refine hmul_le.trans_eq ?_
    rw [hE_eq, heT_eq]
    field_simp [hN_pos.ne', hNm1_pos.ne']
  exact ⟨aksNoSet_subset_aksYesSet_of_nonpos le_rfl ε hNo, hNo⟩

/-- **Sharpness (3c): failure of positive semidefiniteness for $1/2 < q < 1$**: when
`1 / 2 < q` and `q < 1`, the correlation `ρ := -q / (1 - q)` satisfies `ρ < -1`,
`det (bivariateCorrMatrix ρ) < 0`, and `¬ (bivariateCorrMatrix ρ).PosSemidef`. -/
theorem not_posSemidef_bivariateCorrMatrix_of_half_lt_lt_one {q : ℚ} (hq0 : 1 / 2 < q)
    (hq1 : q < 1) :
    let ρ : ℝ := -(q : ℝ) / (1 - (q : ℝ))
    ρ < -1 ∧
      (ProbabilityTheory.bivariateCorrMatrix ρ).det < 0 ∧
      ¬ (ProbabilityTheory.bivariateCorrMatrix ρ).PosSemidef := by
  have hq0R : 1 / 2 < (q : ℝ) := by simpa using (Rat.cast_lt (K := ℝ)).mpr hq0
  have hq1R : (q : ℝ) < 1 := by exact_mod_cast hq1
  have hden : 0 < 1 - (q : ℝ) := by linarith
  have hρ_lt : -(q : ℝ) / (1 - (q : ℝ)) < -1 := by
    rw [div_lt_iff₀ hden]
    linarith
  have hdet : (ProbabilityTheory.bivariateCorrMatrix (-(q : ℝ) / (1 - (q : ℝ)))).det < 0 := by
    rw [ProbabilityTheory.det_bivariateCorrMatrix]
    nlinarith
  have hnot_psd :
      ¬ (ProbabilityTheory.bivariateCorrMatrix (-(q : ℝ) / (1 - (q : ℝ)))).PosSemidef := by
    rw [ProbabilityTheory.posSemidef_bivariateCorrMatrix_iff]
    rintro ⟨h1, _⟩
    linarith
  exact ⟨hρ_lt, hdet, hnot_psd⟩

/-! ### Section 3: Austrin--Khot--Safra Hardness Pillar and Corollaries -/

/-- **Austrin--Khot--Safra Unique Games Hardness of Independent Set**:
assuming Khot's Unique Games Conjecture (`Computability.UniqueGamesConjecture`), for every
rational `q ∈ (0, 1/2)` and every `ε > 0`, the promise problem `(aksYesSet q, aksNoSet q ε)` on
`SimpleGraph.FinGraph` is promise $\mathrm{NP}$-hard with respect to the canonical row-major
adjacency-matrix bit-string encoding `SimpleGraph.encodeFinGraph`.

Reference: P. Austrin, S. Khot, and M. Safra, "Inapproximability of Vertex Cover and Independent
Set in Bounded Degree Graphs", *Theory of Computing* **7** (2011), Article 3, pp. 27--43
(`doi:10.4086/toc.2011.v007a003`), Theorem 1.1. -/
megatheorem austrin_khot_safra_independentSet_hardness :
    UniqueGamesConjecture →
      ∀ {q : ℚ}, 0 < q → q < 1 / 2 →
      ∀ {ε : ℝ}, 0 < ε →
        IsPromiseNPHard SimpleGraph.encodeFinGraph (aksYesSet q) (aksNoSet q ε)

/-- **Edge-unrestricted Austrin--Khot--Safra promise $\mathrm{NP}$-hardness**: assuming
`UniqueGamesConjecture`, for `q ∈ (0, 1/2)` and `ε > 0`, the unrestricted promise problem
`(aksYesUnrestrictedSet q, aksNoUnrestrictedSet q ε)` is promise $\mathrm{NP}$-hard with respect to
`SimpleGraph.encodeFinGraph`. -/
@[megatheorem_corollary]
theorem aks_unrestricted_isPromiseNPHard (hUGC : UniqueGamesConjecture)
    {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    IsPromiseNPHard SimpleGraph.encodeFinGraph
      (aksYesUnrestrictedSet q) (aksNoUnrestrictedSet q ε) :=
  IsPromiseNPHard.mono (austrin_khot_safra_independentSet_hardness hUGC hq0 hq1 hε)
    (aksYesSet_subset_aksYesUnrestrictedSet q)
    (aksNoSet_subset_aksNoUnrestrictedSet q ε)

/-- **Polynomial-time $3$-SAT gap reduction form**: assuming `UniqueGamesConjecture`, for every
`q ∈ (0, 1/2)` and `ε > 0`, there is a polynomial-time reduction `ThreeSATInstance → FinGraph`
mapping `threeSATLanguage` into `aksYesSet q` and its complement into `aksNoSet q ε`. -/
@[megatheorem_corollary]
theorem aks_threeSAT_gap_reduction (hUGC : UniqueGamesConjecture)
    {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ThreeSATInstance → SimpleGraph.FinGraph,
      ComputableInPolyTime encodeThreeSAT SimpleGraph.encodeFinGraph f ∧
      (∀ Φ, Φ ∈ threeSATLanguage → f Φ ∈ aksYesSet q) ∧
      (∀ Φ, Φ ∉ threeSATLanguage → f Φ ∈ aksNoSet q ε) :=
  isPromiseNPHard_iff_threeSAT_reducible.mp
    (austrin_khot_safra_independentSet_hardness hUGC hq0 hq1 hε)

/-- **Constant-factor gap hardness of Independent Set**: assuming `UniqueGamesConjecture`, for
every `q ∈ (0, 1/2)` and every `δ > 0`, it is promise $\mathrm{NP}$-hard to distinguish
nonempty-edge finite simple graphs admitting an independent set of size at least `q * n` from
nonempty-edge finite simple graphs in which every independent set has size strictly less than
`δ * n`. -/
@[megatheorem_corollary]
theorem aks_indepSet_gap_isPromiseNPHard (hUGC : UniqueGamesConjecture)
    {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1 / 2) {δ : ℝ} (hδ : 0 < δ) :
    IsPromiseNPHard SimpleGraph.encodeFinGraph
      (aksYesSet q)
      {I | I.2.edgeSet.Nonempty ∧
        ∀ T : Finset (Fin I.1),
          I.2.IsIndepSet (T : Set (Fin I.1)) → (T.card : ℝ) < δ * (I.1 : ℝ)} := by
  let μ : ℝ := min δ (1 / 2)
  have hμ_pos : 0 < μ := lt_min hδ (by norm_num)
  have hq0R : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hq1R : (q : ℝ) < 1 / 2 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hq1
  have hρ_abs : |-(q : ℝ) / (1 - (q : ℝ))| < 1 := by
    have hden : 0 < 1 - (q : ℝ) := by linarith
    rw [abs_lt]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hden]
      linarith
    · exact (div_neg_of_neg_of_pos (by linarith) hden).trans zero_lt_one
  have hGamma_pos : 0 < gaussianNoiseStability (-(q : ℝ) / (1 - (q : ℝ))) μ :=
    gaussianNoiseStability_pos hρ_abs hμ_pos
  let ε : ℝ := gaussianNoiseStability (-(q : ℝ) / (1 - (q : ℝ))) μ / 2
  have hε_pos : 0 < ε := half_pos hGamma_pos
  have hHard : IsPromiseNPHard SimpleGraph.encodeFinGraph (aksYesSet q) (aksNoSet q ε) :=
    austrin_khot_safra_independentSet_hardness hUGC hq0 hq1 hε_pos
  have hNo_sub : aksNoSet q ε ⊆
      {I : SimpleGraph.FinGraph | I.2.edgeSet.Nonempty ∧
        ∀ T : Finset (Fin I.1),
          I.2.IsIndepSet (T : Set (Fin I.1)) → (T.card : ℝ) < δ * (I.1 : ℝ)} := by
    rintro ⟨n, G⟩ ⟨hE, hNo⟩
    refine ⟨hE, fun T hT_ind ↦ ?_⟩
    by_contra hge
    push Not at hge
    have hn2 : 2 ≤ n := two_le_of_edgeSet_nonempty hE
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hE_pos : (0 : ℝ) < (Nat.card G.edgeSet : ℝ) := by
      exact_mod_cast one_le_natCard_edgeSet_of_edgeSet_nonempty hE
    have hμ_le_δ : μ ≤ δ := min_le_left _ _
    have hratio : μ ≤ (T.card : ℝ) / (n : ℝ) :=
      hμ_le_δ.trans ((le_div_iff₀ hn_pos).mpr hge)
    have hmono := monotone_gaussianNoiseStability (-(q : ℝ) / (1 - (q : ℝ))) hratio
    have hbound := hNo T
    have heT : internalEdgeCount G T = 0 :=
      (isIndepSet_iff_internalEdgeCount_eq_zero G T).mp hT_ind
    rw [heT, Nat.cast_zero] at hbound
    have hpos : 0 < (Nat.card G.edgeSet : ℝ) *
        (gaussianNoiseStability (-(q : ℝ) / (1 - (q : ℝ))) ((T.card : ℝ) / (n : ℝ)) - ε) := by
      refine mul_pos hE_pos ?_
      dsimp [ε]
      linarith
    linarith
  intro α αΓ _ ea L hL
  obtain ⟨f, hfP, hfY, hfN⟩ := hHard ea L hL
  exact ⟨f, hfP, hfY, fun x hx ↦ hNo_sub (hfN x hx)⟩

/-- **Constant-factor gap hardness of Vertex Cover**: assuming `UniqueGamesConjecture`, for every
`q ∈ (0, 1/2)` and every `δ > 0`, it is promise $\mathrm{NP}$-hard to distinguish nonempty-edge
finite simple graphs having a vertex cover of size at most `(1 - q) * n` from nonempty-edge finite
simple graphs in which every vertex cover has size strictly greater than `(1 - δ) * n`. -/
@[megatheorem_corollary]
theorem aks_vertexCover_gap_isPromiseNPHard (hUGC : UniqueGamesConjecture)
    {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1 / 2) {δ : ℝ} (hδ : 0 < δ) :
    IsPromiseNPHard SimpleGraph.encodeFinGraph
      {I | I.2.edgeSet.Nonempty ∧
        ∃ C : Finset (Fin I.1),
          I.2.IsVertexCover (C : Set (Fin I.1)) ∧ (C.card : ℝ) ≤ (1 - (q : ℝ)) * (I.1 : ℝ)}
      {I | I.2.edgeSet.Nonempty ∧
        ∀ C : Finset (Fin I.1),
          I.2.IsVertexCover (C : Set (Fin I.1)) → (1 - δ) * (I.1 : ℝ) < (C.card : ℝ)} := by
  refine IsPromiseNPHard.mono (aks_indepSet_gap_isPromiseNPHard hUGC hq0 hq1 hδ) ?_ ?_
  · rintro ⟨n, G⟩ ⟨hE, S, hS_ind, hS_card⟩
    refine ⟨hE, Sᶜ, ?_, ?_⟩
    · rw [Finset.coe_compl]
      exact G.isVertexCover_compl.mpr hS_ind
    · have hsum : (S.card : ℝ) + ((Sᶜ).card : ℝ) = (n : ℝ) := by
        exact_mod_cast (by rw [Finset.card_add_card_compl, Fintype.card_fin])
      linarith
  · rintro ⟨n, G⟩ ⟨hE, hNo⟩
    refine ⟨hE, fun C hC_cov ↦ ?_⟩
    have hS_ind : G.IsIndepSet ((Cᶜ : Finset (Fin n)) : Set (Fin n)) := by
      rw [Finset.coe_compl]
      exact G.isIndepSet_compl_iff_isVertexCover.mpr hC_cov
    have hS_lt := hNo Cᶜ hS_ind
    have hsum : (C.card : ℝ) + ((Cᶜ).card : ℝ) = (n : ℝ) := by
      exact_mod_cast (by rw [Finset.card_add_card_compl, Fintype.card_fin])
    linarith

/-- **$\mathrm{P} = \mathrm{NP}$ collapse from polynomial-time separation**: assuming
`UniqueGamesConjecture`, if for some `q ∈ (0, 1/2)` and some `ε ∈ (0, Γ_{-q/(1 - q)}(q))` there
exists a polynomial-time decidable set `S : Set SimpleGraph.FinGraph` separating `aksYesSet q`
from `aksNoSet q ε`, then every $\mathrm{NP}$ language over a finite alphabet belongs to
$\mathrm{P}$. -/
@[megatheorem_corollary]
theorem aks_inP_of_separator (hUGC : UniqueGamesConjecture)
    {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1 / 2) {ε : ℝ} (hε0 : 0 < ε)
    (hε_lt : ε < gaussianNoiseStability (-(q : ℝ) / (1 - (q : ℝ))) (q : ℝ))
    {S : Set SimpleGraph.FinGraph} (hS : InP SimpleGraph.encodeFinGraph S)
    (hY : aksYesSet q ⊆ S) (hN : Disjoint (aksNoSet q ε) S)
    {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {L : Set α} (hL : InNP ea L) :
    InP ea L := by
  have _hdisj := disjoint_aksYesSet_aksNoSet hq0 hq1 hε_lt
  exact inP_of_isPromiseNPHard_separator
    (austrin_khot_safra_independentSet_hardness hUGC hq0 hq1 hε0) hS hY hN hL

/-- Specialization of `PaperLib.Computability.aks_inP_of_separator` placing canonical
`threeSATLanguage` into `InP encodeThreeSAT`. -/
@[megatheorem_corollary]
theorem aks_threeSAT_inP_of_separator (hUGC : UniqueGamesConjecture)
    {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1 / 2) {ε : ℝ} (hε0 : 0 < ε)
    (hε_lt : ε < gaussianNoiseStability (-(q : ℝ) / (1 - (q : ℝ))) (q : ℝ))
    {S : Set SimpleGraph.FinGraph} (hS : InP SimpleGraph.encodeFinGraph S)
    (hY : aksYesSet q ⊆ S) (hN : Disjoint (aksNoSet q ε) S) :
    InP encodeThreeSAT threeSATLanguage :=
  aks_inP_of_separator hUGC hq0 hq1 hε0 hε_lt hS hY hN threeSATLanguage_inNP

end PaperLib.Computability
