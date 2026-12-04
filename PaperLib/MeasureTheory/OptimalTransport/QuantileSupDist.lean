/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Cdf.QuantileConvergence
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Supremum Quantile Distance, CDF-to-Quantile Bounds, and the Annular Poisson Angle Law

For Borel probability measures $\mu, \nu$ on $\mathbb{R}$, the one-dimensional supremum quantile
($W_\infty$) extended distance is
`MeasureTheory.quantileSupEDist μ ν = ⨆ t ∈ Set.Ioo (0 : ℝ) 1, edist (μ.quantile t) (ν.quantile t)`
with real-valued counterpart `MeasureTheory.quantileSupDist μ ν = (quantileSupEDist μ ν).toReal`.

This module develops:
1. **Metric and bounded-support API**: symmetry, triangle inequality, boundedness by `b - a` on
   measures supported in `Set.Icc a b`, agreement with the real supremum over `Set.Ioo 0 1`, and
   exact evaluation on Dirac pairs.
2. **Lipschitz integral domination**: for any `K`-Lipschitz observable `h : ℝ → ℝ` (and in
   particular `Real.cos` without integrability side-conditions),
   `|(∫ x, h x ∂μ) - (∫ x, h x ∂ν)| ≤ K * quantileSupDist μ ν`.
3. **Bobkov–Ledoux CDF-to-quantile comparison and quantile Lipschitz regularity**: when `μ` is
   supported on `Set.Icc a b` with cumulative growth lower bound `(y - x) / c ≤ cdf μ y - cdf μ x`
   for `a ≤ x ≤ y ≤ b` (`0 < c`), every probability measure `ν` supported on `Set.Icc a b` obeys
   `quantileSupDist ν μ ≤ c * ProbabilityTheory.kolmogorovSmirnovDist ν μ`, and `μ.quantile` is
   `c`-Lipschitz on `Set.Ioo 0 1`.
4. **Planar annular Poisson angle law**: for concentric radii `0 ≤ r₁ < r₀`, the Poisson kernel
   density `MeasureTheory.poissonAnnulusDensity r₀ r₁` on `Set.Icc (-Real.pi) Real.pi` integrates
   to `1`, defines a probability measure `MeasureTheory.poissonAnnulusMeasure r₀ r₁` with uniform
   positive density lower bound `(r₀ - r₁) / (2 * Real.pi * (r₀ + r₁))` and first cosine moment
   `r₁ / r₀`, and satisfies the Bobkov–Ledoux CDF-to-quantile hypothesis.

## Main definitions

* `MeasureTheory.quantileSupEDist`, `MeasureTheory.quantileSupDist`: extended and real supremum
  quantile ($W_\infty$) distances on `Measure ℝ`.
* `MeasureTheory.poissonAnnulusDensity`, `MeasureTheory.poissonAnnulusMeasure`: normalized planar
  annular Poisson kernel density and associated Borel measure on `Set.Icc (-Real.pi) Real.pi`.

## Main results

* `MeasureTheory.quantileSupEDist_triangle`, `MeasureTheory.quantileSupDist_triangle`,
  `MeasureTheory.quantileSupEDist_le_ofReal_sub_of_support_Icc`,
  `MeasureTheory.quantileSupDist_eq_sSup_Ioo`, `MeasureTheory.quantileSupDist_dirac_pair`:
  pseudometric laws, compact-interval finiteness, real-supremum representation, and exact Dirac
  evaluation.
* `MeasureTheory.abs_integral_sub_le_mul_quantileSupDist`,
  `MeasureTheory.abs_integral_cos_sub_le_quantileSupDist`: Lipschitz dual bounds via quantile
  pushforward representation.
* `MeasureTheory.abs_quantile_sub_le_mul_of_cdf_sub_ge`,
  `MeasureTheory.quantileSupDist_le_mul_kolmogorovSmirnovDist`: Bobkov–Ledoux quantile-Lipschitz
  regularity and Kolmogorov–Smirnov comparison bounds.
* `MeasureTheory.integral_poissonAnnulusDensity_Icc`,
  `MeasureTheory.isProbabilityMeasure_poissonAnnulusMeasure`,
  `MeasureTheory.integral_cos_poissonAnnulusMeasure`,
  `MeasureTheory.cdf_sub_ge_poissonAnnulusMeasure`,
  `MeasureTheory.quantileSupDist_poissonAnnulusMeasure_le`: annular Poisson normalization, first
  cosine moment, and $W_\infty$-to-KS stability.

## References

* T. Champion, L. De Pascale, and P. Juutinen, *The $\infty$-Wasserstein distance: local solutions
  and existence of optimal transport maps*, SIAM J. Math. Anal. 40 (2008), 1–20,
  doi:10.1137/07069938x.
* S. Bobkov and M. Ledoux, *One-dimensional empirical measures, order statistics, and Kantorovich
  transport distances*, Mem. Amer. Math. Soc. 261 (2019), no. 1259, doi:10.1090/memo/1259.
* C. Villani, *Topics in Optimal Transportation* (2003), Graduate Studies in Mathematics 58,
  American Mathematical Society, Providence, RI, doi:10.1090/gsm/058.
* C. Villani, *Optimal Transport: Old and New* (2009), Grundlehren der mathematischen Wissenschaften
  338, Springer-Verlag, Berlin, doi:10.1007/978-3-540-71050-9.
* F. Santambrogio, *Optimal Transport for Applied Mathematicians* (2015), Progress in Nonlinear
  Differential Equations and Their Applications 87, Birkhäuser, Cham,
  doi:10.1007/978-3-319-20828-2.

## Tags

optimal transport, Wasserstein distance, supremum quantile distance, Bobkov-Ledoux,
Kolmogorov-Smirnov distance, Poisson kernel
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Extended and Real Supremum Quantile Distances -/

section QuantileSupDefs

/-- Extended supremum quantile ($W_\infty$) distance between real measures `μ` and `ν`, defined as
the supremum over interior probability levels `t ∈ Set.Ioo (0 : ℝ) 1` of
`edist (μ.quantile t) (ν.quantile t)`. -/
def quantileSupEDist (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ Set.Ioo (0 : ℝ) 1, edist (μ.quantile t) (ν.quantile t)

/-- Real-valued supremum quantile ($W_\infty$) distance between real measures `μ` and `ν`, defined
as `(quantileSupEDist μ ν).toReal`. -/
def quantileSupDist (μ ν : Measure ℝ) : ℝ :=
  (quantileSupEDist μ ν).toReal

/-- Definitional unfolding of `MeasureTheory.quantileSupEDist`. -/
theorem quantileSupEDist_def (μ ν : Measure ℝ) :
    quantileSupEDist μ ν = ⨆ t ∈ Set.Ioo (0 : ℝ) 1, edist (μ.quantile t) (ν.quantile t) := by
  rfl

/-- Definitional unfolding of `MeasureTheory.quantileSupDist`. -/
theorem quantileSupDist_def (μ ν : Measure ℝ) :
    quantileSupDist μ ν = (quantileSupEDist μ ν).toReal := by
  rfl

/-- `quantileSupEDist` vanishes on identical measures. -/
@[simp]
theorem quantileSupEDist_self (μ : Measure ℝ) : quantileSupEDist μ μ = 0 := by
  simp [quantileSupEDist_def]

/-- `quantileSupDist` vanishes on identical measures. -/
@[simp]
theorem quantileSupDist_self (μ : Measure ℝ) : quantileSupDist μ μ = 0 := by
  simp [quantileSupDist_def]

/-- `quantileSupEDist` is symmetric in its two arguments. -/
theorem quantileSupEDist_comm (μ ν : Measure ℝ) :
    quantileSupEDist μ ν = quantileSupEDist ν μ := by
  simp only [quantileSupEDist_def, edist_comm]

/-- `quantileSupDist` is symmetric in its two arguments. -/
theorem quantileSupDist_comm (μ ν : Measure ℝ) :
    quantileSupDist μ ν = quantileSupDist ν μ := by
  rw [quantileSupDist_def, quantileSupDist_def, quantileSupEDist_comm]

/-- `quantileSupDist` is always nonnegative. -/
theorem quantileSupDist_nonneg (μ ν : Measure ℝ) : 0 ≤ quantileSupDist μ ν :=
  ENNReal.toReal_nonneg

/-- Pointwise upper bound on `edist (μ.quantile t) (ν.quantile t)` for `t ∈ Set.Ioo 0 1`. -/
theorem edist_quantile_le_quantileSupEDist (μ ν : Measure ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    edist (μ.quantile t) (ν.quantile t) ≤ quantileSupEDist μ ν :=
  le_biSup (fun s ↦ edist (μ.quantile s) (ν.quantile s)) ht

/-- Least-upper-bound characterization of `quantileSupEDist μ ν ≤ r`. -/
theorem quantileSupEDist_le_iff {μ ν : Measure ℝ} {r : ℝ≥0∞} :
    quantileSupEDist μ ν ≤ r ↔
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, edist (μ.quantile t) (ν.quantile t) ≤ r :=
  iSup₂_le_iff

/-- Extended triangle inequality for `quantileSupEDist`. -/
theorem quantileSupEDist_triangle (μ ρ ν : Measure ℝ) :
    quantileSupEDist μ ν ≤ quantileSupEDist μ ρ + quantileSupEDist ρ ν := by
  refine quantileSupEDist_le_iff.mpr fun t ht ↦ ?_
  exact (edist_triangle (μ.quantile t) (ρ.quantile t) (ν.quantile t)).trans
    (add_le_add (edist_quantile_le_quantileSupEDist μ ρ ht)
      (edist_quantile_le_quantileSupEDist ρ ν ht))

/-- Real triangle inequality for `quantileSupDist` when the intermediate extended distances are
finite. -/
theorem quantileSupDist_triangle {μ ρ ν : Measure ℝ}
    (hμρ : quantileSupEDist μ ρ ≠ ⊤) (hρν : quantileSupEDist ρ ν ≠ ⊤) :
    quantileSupDist μ ν ≤ quantileSupDist μ ρ + quantileSupDist ρ ν := by
  rw [quantileSupDist_def, quantileSupDist_def, quantileSupDist_def,
    ← ENNReal.toReal_add hμρ hρν]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hμρ, hρν⟩)
    (quantileSupEDist_triangle μ ρ ν)

/-- Pointwise bound `|μ.quantile t - ν.quantile t| ≤ quantileSupDist μ ν` for `t ∈ Set.Ioo 0 1`
whenever `quantileSupEDist μ ν ≠ ⊤`. -/
theorem abs_quantile_sub_le_quantileSupDist {μ ν : Measure ℝ}
    (hfin : quantileSupEDist μ ν ≠ ⊤) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    |μ.quantile t - ν.quantile t| ≤ quantileSupDist μ ν := by
  have hed : ENNReal.ofReal |μ.quantile t - ν.quantile t| ≤ quantileSupEDist μ ν := by
    simpa only [edist_dist, Real.dist_eq] using edist_quantile_le_quantileSupEDist μ ν ht
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hed

/-- When `quantileSupEDist μ ν ≠ ⊤`, `quantileSupDist μ ν` equals the real supremum of
`|μ.quantile t - ν.quantile t|` over `t ∈ Set.Ioo 0 1`. -/
theorem quantileSupDist_eq_sSup_Ioo {μ ν : Measure ℝ} (hfin : quantileSupEDist μ ν ≠ ⊤) :
    quantileSupDist μ ν =
      sSup ((fun t : ℝ ↦ |μ.quantile t - ν.quantile t|) '' Set.Ioo (0 : ℝ) 1) := by
  have hne : ((fun t : ℝ ↦ |μ.quantile t - ν.quantile t|) '' Set.Ioo (0 : ℝ) 1).Nonempty :=
    ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hbdd : BddAbove ((fun t : ℝ ↦ |μ.quantile t - ν.quantile t|) '' Set.Ioo (0 : ℝ) 1) := by
    refine ⟨quantileSupDist μ ν, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact abs_quantile_sub_le_quantileSupDist hfin ht
  refine le_antisymm ?_ (csSup_le hne ?_)
  · have hle : quantileSupEDist μ ν ≤
        ENNReal.ofReal
          (sSup ((fun t : ℝ ↦ |μ.quantile t - ν.quantile t|) '' Set.Ioo (0 : ℝ) 1)) := by
      refine quantileSupEDist_le_iff.mpr fun t ht ↦ ?_
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨t, ht, rfl⟩)
    have hnn : 0 ≤ sSup ((fun t : ℝ ↦ |μ.quantile t - ν.quantile t|) '' Set.Ioo (0 : ℝ) 1) :=
      Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; exact abs_nonneg _)
    exact ENNReal.toReal_le_of_le_ofReal hnn hle
  · rintro _ ⟨t, ht, rfl⟩
    exact abs_quantile_sub_le_quantileSupDist hfin ht

/-- If two probability measures `μ` and `ν` are supported on `Set.Icc a b`, then
`quantileSupEDist μ ν ≤ ENNReal.ofReal (b - a)` (so `quantileSupEDist μ ν ≠ ⊤`). -/
theorem quantileSupEDist_le_ofReal_sub_of_support_Icc {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a b : ℝ}
    (hμ : μ (Set.Icc a b)ᶜ = 0) (hν : ν (Set.Icc a b)ᶜ = 0) :
    quantileSupEDist μ ν ≤ ENNReal.ofReal (b - a) := by
  refine quantileSupEDist_le_iff.mpr fun t ht ↦ ?_
  have hqμ : μ.quantile t ∈ Set.Icc a b :=
    Set.ordConnected_Icc.quantile_mem (ae_iff.mpr hμ) ht.1 ht.2
  have hqν : ν.quantile t ∈ Set.Icc a b :=
    Set.ordConnected_Icc.quantile_mem (ae_iff.mpr hν) ht.1 ht.2
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨by linarith [hqμ.2, hqν.1], ?_⟩)
  linarith [hqν.2, hqμ.1]

/-- Finiteness of `quantileSupEDist μ ν` for probability measures supported on `Set.Icc a b`. -/
theorem quantileSupEDist_ne_top_of_support_Icc {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a b : ℝ}
    (hμ : μ (Set.Icc a b)ᶜ = 0) (hν : ν (Set.Icc a b)ᶜ = 0) :
    quantileSupEDist μ ν ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (quantileSupEDist_le_ofReal_sub_of_support_Icc hμ hν)

/-- The supremum quantile distance between Dirac measures `Measure.dirac x` and `Measure.dirac y`
equals `|x - y|`. -/
theorem quantileSupDist_dirac_pair (x y : ℝ) :
    quantileSupDist (Measure.dirac x) (Measure.dirac y) = |x - y| := by
  have hq : ∀ z : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) 1, (Measure.dirac z).quantile t = z := by
    intro z t ht
    refine le_antisymm ?_ ?_
    · rw [Measure.quantile_le_iff _ ht.1 ht.2, cdf_eq_real]
      have : (Measure.dirac z).real (Set.Iic z) = 1 := by simp [measureReal_def]
      linarith [ht.2]
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      suffices z - ε < (Measure.dirac z).quantile t by linarith
      rw [Measure.lt_quantile_iff _ ht.1 ht.2, cdf_eq_real]
      have hnot : z ∉ Set.Iic (z - ε) := by simp [hε]
      simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, hnot, ht.1]
  have hed : quantileSupEDist (Measure.dirac x) (Measure.dirac y) = ENNReal.ofReal |x - y| := by
    refine le_antisymm (quantileSupEDist_le_iff.mpr fun t ht ↦ ?_) ?_
    · rw [hq x t ht, hq y t ht, edist_dist, Real.dist_eq]
    · have ht : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      calc ENNReal.ofReal |x - y|
          = edist ((Measure.dirac x).quantile (1 / 2)) ((Measure.dirac y).quantile (1 / 2)) := by
            rw [hq x _ ht, hq y _ ht, edist_dist, Real.dist_eq]
        _ ≤ quantileSupEDist (Measure.dirac x) (Measure.dirac y) :=
            edist_quantile_le_quantileSupEDist _ _ ht
  rw [quantileSupDist_def, hed, ENNReal.toReal_ofReal (abs_nonneg _)]

end QuantileSupDefs

/-! ### 2. Lipschitz Integral Domination by `quantileSupDist` -/

section LipschitzDomination

/-- For probability measures `μ` and `ν` on `ℝ` with `quantileSupEDist μ ν ≠ ⊤` and any
`K`-Lipschitz function `h : ℝ → ℝ` integrable under both `μ` and `ν`,
`|(∫ x, h x ∂μ) - (∫ x, h x ∂ν)| ≤ K * quantileSupDist μ ν`. -/
theorem abs_integral_sub_le_mul_quantileSupDist {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : quantileSupEDist μ ν ≠ ⊤) {K : ℝ≥0} {h : ℝ → ℝ} (hLip : LipschitzWith K h)
    (hμ : Integrable h μ) (hν : Integrable h ν) :
    |(∫ x, h x ∂μ) - (∫ x, h x ∂ν)| ≤ (K : ℝ) * quantileSupDist μ ν := by
  let m₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hprob₀ : IsProbabilityMeasure m₀ := ⟨by simp [m₀]⟩
  have hrep (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : Integrable h ρ) :
      Integrable (fun t ↦ h (ρ.quantile t)) m₀ ∧ ∫ x, h x ∂ρ = ∫ t, h (ρ.quantile t) ∂m₀ := by
    have hmap : m₀.map ρ.quantile = ρ := Measure.map_quantile_volume_Ioo ρ
    have hmeas : AEMeasurable ρ.quantile m₀ := (Measure.measurable_quantile ρ).aemeasurable
    refine ⟨?_, ?_⟩
    · rw [← hmap] at hρ
      exact (integrable_map_measure hρ.aestronglyMeasurable hmeas).mp hρ
    · conv_lhs => rw [← hmap]
      exact integral_map hmeas (by rw [hmap]; exact hρ.aestronglyMeasurable)
  obtain ⟨hint_μ, heq_μ⟩ := hrep μ hμ
  obtain ⟨hint_ν, heq_ν⟩ := hrep ν hν
  have hae : ∀ᵐ t ∂m₀, |h (μ.quantile t) - h (ν.quantile t)| ≤ (K : ℝ) * quantileSupDist μ ν := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
    calc |h (μ.quantile t) - h (ν.quantile t)|
        ≤ (K : ℝ) * |μ.quantile t - ν.quantile t| := by
          simpa only [Real.dist_eq] using hLip.dist_le_mul (μ.quantile t) (ν.quantile t)
      _ ≤ (K : ℝ) * quantileSupDist μ ν :=
          mul_le_mul_of_nonneg_left (abs_quantile_sub_le_quantileSupDist hfin ht) K.coe_nonneg
  calc |(∫ x, h x ∂μ) - (∫ x, h x ∂ν)|
      = |∫ t, (h (μ.quantile t) - h (ν.quantile t)) ∂m₀| := by
        rw [heq_μ, heq_ν, ← integral_sub hint_μ hint_ν]
    _ ≤ ∫ t, |h (μ.quantile t) - h (ν.quantile t)| ∂m₀ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _, (K : ℝ) * quantileSupDist μ ν ∂m₀ :=
        integral_mono_ae (hint_μ.sub hint_ν).abs (integrable_const _) hae
    _ = (K : ℝ) * quantileSupDist μ ν := by simp

/-- Cosine integral difference bound: for any probability measures `μ` and `ν` on `ℝ` with
`quantileSupEDist μ ν ≠ ⊤`, `|(∫ θ, Real.cos θ ∂μ) - (∫ θ, Real.cos θ ∂ν)| ≤ quantileSupDist μ ν`.
-/
theorem abs_integral_cos_sub_le_quantileSupDist {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : quantileSupEDist μ ν ≠ ⊤) :
    |(∫ θ, Real.cos θ ∂μ) - (∫ θ, Real.cos θ ∂ν)| ≤ quantileSupDist μ ν := by
  have hcos_int (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Integrable Real.cos ρ :=
    (integrable_const (1 : ℝ)).mono' Real.continuous_cos.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ ↦ by simp [Real.abs_cos_le_one θ])
  simpa using abs_integral_sub_le_mul_quantileSupDist hfin Real.lipschitzWith_cos
    (hcos_int μ) (hcos_int ν)

end LipschitzDomination

/-! ### 3. Bobkov–Ledoux CDF-to-Quantile Comparison and Quantile Lipschitz Regularity -/

section BobkovLedoux

/-- **Quantile Lipschitz regularity from CDF lower growth**: if a probability measure `μ` supported
on `Set.Icc a b` satisfies `(y - x) / c ≤ cdf μ y - cdf μ x` for all `a ≤ x ≤ y ≤ b`
with `0 < c`, then `|μ.quantile t - μ.quantile s| ≤ c * |t - s|` for all `s, t ∈ Set.Ioo 0 1`. -/
theorem abs_quantile_sub_le_mul_of_cdf_sub_ge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b c : ℝ} (hc : 0 < c) (hμ : μ (Set.Icc a b)ᶜ = 0)
    (hgrowth : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b → (y - x) / c ≤ cdf μ y - cdf μ x)
    {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    |μ.quantile t - μ.quantile s| ≤ c * |t - s| := by
  have hmono : ∀ u v : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → v ∈ Set.Ioo (0 : ℝ) 1 → u ≤ v →
      0 ≤ μ.quantile v - μ.quantile u ∧ μ.quantile v - μ.quantile u ≤ c * (v - u) := by
    intro u v hu hv huv
    have hqu : μ.quantile u ∈ Set.Icc a b :=
      Set.ordConnected_Icc.quantile_mem (ae_iff.mpr hμ) hu.1 hu.2
    have hqv : μ.quantile v ∈ Set.Icc a b :=
      Set.ordConnected_Icc.quantile_mem (ae_iff.mpr hμ) hv.1 hv.2
    refine ⟨sub_nonneg.mpr (Measure.monotoneOn_quantile μ hu hv huv), ?_⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let y : ℝ := μ.quantile v - ε
    by_cases hxy : y ≤ μ.quantile u
    · have : μ.quantile v - μ.quantile u ≤ ε := by dsimp [y] at hxy; linarith
      have hnn : 0 ≤ c * (v - u) := mul_nonneg hc.le (sub_nonneg.mpr huv)
      linarith
    · push Not at hxy
      have hy_lt : y < μ.quantile v := by dsimp [y]; linarith
      have hcdf_y : cdf μ y < v := (Measure.lt_quantile_iff μ hv.1 hv.2).mp hy_lt
      have hcdf_u : u ≤ cdf μ (μ.quantile u) := Measure.le_cdf_quantile μ hu.2
      have hgr := hgrowth (μ.quantile u) y hqu.1 hxy.le (hy_lt.le.trans hqv.2)
      have hdiv : (y - μ.quantile u) / c < v - u := by linarith
      have hmul : y - μ.quantile u < (v - u) * c := (div_lt_iff₀ hc).mp hdiv
      dsimp [y] at hmul
      linarith
  rcases le_total s t with hst | hts
  · obtain ⟨h0, h1⟩ := hmono s t hs ht hst
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact h1
  · obtain ⟨h0, h1⟩ := hmono t s ht hs hts
    rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact h1

/-- **Bobkov–Ledoux CDF-to-quantile comparison**: if `μ` and `ν` are probability measures supported
on `Set.Icc a b` and `μ` satisfies `(y - x) / c ≤ cdf μ y - cdf μ x` on `Set.Icc a b` for
some `c > 0`, then `quantileSupDist ν μ ≤ c * kolmogorovSmirnovDist ν μ`. -/
theorem quantileSupDist_le_mul_kolmogorovSmirnovDist {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a b c : ℝ} (hc : 0 < c)
    (hμ : μ (Set.Icc a b)ᶜ = 0) (hν : ν (Set.Icc a b)ᶜ = 0)
    (hgrowth : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b → (y - x) / c ≤ cdf μ y - cdf μ x) :
    quantileSupDist ν μ ≤ c * kolmogorovSmirnovDist ν μ := by
  -- Step 1: Extract the CDF discrepancy `δ = kolmogorovSmirnovDist ν μ` and `h = c * δ`.
  let δ : ℝ := kolmogorovSmirnovDist ν μ
  have hbdd : BddAbove (Set.range fun x : ℝ ↦ |cdf ν x - cdf μ x|) :=
    bddAbove_range_abs_sub_of_Icc
      (fun x ↦ ⟨cdf_nonneg ν x, cdf_le_one ν x⟩)
      (fun x ↦ ⟨cdf_nonneg μ x, cdf_le_one μ x⟩)
  have hδ_abs : ∀ x : ℝ, |cdf ν x - cdf μ x| ≤ δ := by
    intro x
    rw [show δ = kolmogorovCdfDist (cdf ν) (cdf μ) from (kolmogorovCdfDist_cdf ν μ).symm]
    exact abs_sub_le_kolmogorovCdfDist hbdd x
  have hδ_nn : 0 ≤ δ := (abs_nonneg (cdf ν 0 - cdf μ 0)).trans (hδ_abs 0)
  let h : ℝ := c * δ
  have hh_nn : 0 ≤ h := mul_nonneg hc.le hδ_nn
  -- Step 2: Prove pointwise quantile deviation `|ν.quantile t - μ.quantile t| ≤ h` on `(0, 1)`.
  have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |ν.quantile t - μ.quantile t| ≤ h := by
    intro t ht
    have hqμ : μ.quantile t ∈ Set.Icc a b :=
      Set.ordConnected_Icc.quantile_mem (ae_iff.mpr hμ) ht.1 ht.2
    have hqν : ν.quantile t ∈ Set.Icc a b :=
      Set.ordConnected_Icc.quantile_mem (ae_iff.mpr hν) ht.1 ht.2
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · -- Upper bound: `ν.quantile t - μ.quantile t ≤ h`
      suffices ν.quantile t ≤ μ.quantile t + h by linarith
      by_cases htop : b ≤ μ.quantile t + h
      · exact hqν.2.trans htop
      · push Not at htop
        rw [Measure.quantile_le_iff ν ht.1 ht.2]
        have hgr := hgrowth (μ.quantile t) (μ.quantile t + h) hqμ.1
          (by linarith) htop.le
        have hdiv : (μ.quantile t + h - μ.quantile t) / c = δ := by
          dsimp [h]; field_simp [hc.ne']; ring
        rw [hdiv] at hgr
        have ht_le : t ≤ cdf μ (μ.quantile t) := Measure.le_cdf_quantile μ ht.2
        have hks := (abs_sub_le_iff.mp (hδ_abs (μ.quantile t + h))).2
        linarith
    · -- Lower bound: `μ.quantile t - ν.quantile t ≤ h`
      suffices μ.quantile t - h ≤ ν.quantile t by linarith
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let x : ℝ := μ.quantile t - h - ε
      suffices x ≤ ν.quantile t by dsimp [x] at this; linarith
      by_cases hbot : x < a
      · exact hbot.le.trans hqν.1
      · push Not at hbot
        let y : ℝ := μ.quantile t - ε / 2
        have hxy : x ≤ y := by dsimp [x, y]; linarith
        have hy_lt : y < μ.quantile t := by dsimp [y]; linarith
        have hcdf_y : cdf μ y < t := (Measure.lt_quantile_iff μ ht.1 ht.2).mp hy_lt
        have hgr := hgrowth x y hbot hxy (hy_lt.le.trans hqμ.2)
        have hdiv : (y - x) / c = δ + ε / (2 * c) := by
          dsimp [x, y, h]
          field_simp [hc.ne']
          ring
        rw [hdiv] at hgr
        have hpos_ec : 0 < ε / (2 * c) := div_pos hε (mul_pos zero_lt_two hc)
        have hks := (abs_sub_le_iff.mp (hδ_abs x)).1
        have hcdf_ν : cdf ν x < t := by linarith
        exact ((Measure.lt_quantile_iff ν ht.1 ht.2).mpr hcdf_ν).le
  -- Step 3: Take the supremum over `t ∈ Set.Ioo 0 1`.
  have hfin := quantileSupEDist_ne_top_of_support_Icc hν hμ
  rw [quantileSupDist_eq_sSup_Ioo hfin]
  refine csSup_le ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hpt t ht

end BobkovLedoux

/-! ### 4. Planar Annular Poisson Angle Law -/

section PoissonAnnulus

/-- Normalized planar annular Poisson kernel density on `[-π, π]` for concentric radii `r₁, r₀`:
`(1 / (2 * π)) * ((r₀ ^ 2 - r₁ ^ 2) / (r₀ ^ 2 - 2 * r₀ * r₁ * cos θ + r₁ ^ 2))`. -/
def poissonAnnulusDensity (r₀ r₁ θ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ((r₀ ^ 2 - r₁ ^ 2) / (r₀ ^ 2 - 2 * r₀ * r₁ * Real.cos θ + r₁ ^ 2))

/-- Definitional unfolding of `MeasureTheory.poissonAnnulusDensity`. -/
theorem poissonAnnulusDensity_def (r₀ r₁ θ : ℝ) :
    poissonAnnulusDensity r₀ r₁ θ =
      (1 / (2 * Real.pi)) *
        ((r₀ ^ 2 - r₁ ^ 2) / (r₀ ^ 2 - 2 * r₀ * r₁ * Real.cos θ + r₁ ^ 2)) := by
  rfl

/-- Planar annular Poisson angle measure on `Set.Icc (-π) π` with Lebesgue density
`poissonAnnulusDensity r₀ r₁`. -/
def poissonAnnulusMeasure (r₀ r₁ : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc (-Real.pi) Real.pi)).withDensity
    (fun θ ↦ ENNReal.ofReal (poissonAnnulusDensity r₀ r₁ θ))

/-- Definitional unfolding of `MeasureTheory.poissonAnnulusMeasure`. -/
theorem poissonAnnulusMeasure_def (r₀ r₁ : ℝ) :
    poissonAnnulusMeasure r₀ r₁ =
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)).withDensity
        (fun θ ↦ ENNReal.ofReal (poissonAnnulusDensity r₀ r₁ θ)) := by
  rfl

private lemma denom_poissonAnnulus_ge {r₀ r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₀) (θ : ℝ) :
    (r₀ - r₁) ^ 2 ≤ r₀ ^ 2 - 2 * r₀ * r₁ * Real.cos θ + r₁ ^ 2 := by
  have hr₀ : 0 < r₀ := hr₁.trans_lt hr
  nlinarith [mul_nonneg hr₀.le hr₁, Real.cos_le_one θ]

private lemma denom_poissonAnnulus_le {r₀ r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₀) (θ : ℝ) :
    r₀ ^ 2 - 2 * r₀ * r₁ * Real.cos θ + r₁ ^ 2 ≤ (r₀ + r₁) ^ 2 := by
  have hr₀ : 0 < r₀ := hr₁.trans_lt hr
  nlinarith [mul_nonneg hr₀.le hr₁, Real.neg_one_le_cos θ]

private lemma denom_poissonAnnulus_pos {r₀ r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₀) (θ : ℝ) :
    0 < r₀ ^ 2 - 2 * r₀ * r₁ * Real.cos θ + r₁ ^ 2 :=
  (sq_pos_of_pos (sub_pos.mpr hr)).trans_le (denom_poissonAnnulus_ge hr₁ hr θ)

/-- Uniform positive lower bound on `poissonAnnulusDensity r₀ r₁ θ` when `0 ≤ r₁ < r₀`. -/
theorem poissonAnnulusDensity_ge {r₀ r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₀) (θ : ℝ) :
    (r₀ - r₁) / (2 * Real.pi * (r₀ + r₁)) ≤ poissonAnnulusDensity r₀ r₁ θ := by
  have hr₀ : 0 < r₀ := hr₁.trans_lt hr
  have hsum : 0 < r₀ + r₁ := by linarith
  have hden := denom_poissonAnnulus_pos hr₁ hr θ
  have hden_le := denom_poissonAnnulus_le hr₁ hr θ
  rw [poissonAnnulusDensity_def, one_div_mul_eq_div]
  have hfrac : (r₀ - r₁) / (r₀ + r₁) ≤
      (r₀ ^ 2 - r₁ ^ 2) / (r₀ ^ 2 - 2 * r₀ * r₁ * Real.cos θ + r₁ ^ 2) := by
    rw [div_le_div_iff₀ hsum hden]
    have hsq : (r₀ - r₁) * (r₀ ^ 2 - 2 * r₀ * r₁ * Real.cos θ + r₁ ^ 2) ≤
        (r₀ - r₁) * (r₀ + r₁) ^ 2 :=
      mul_le_mul_of_nonneg_left hden_le (sub_pos.mpr hr).le
    calc (r₀ - r₁) * (r₀ ^ 2 - 2 * r₀ * r₁ * Real.cos θ + r₁ ^ 2)
        ≤ (r₀ - r₁) * (r₀ + r₁) ^ 2 := hsq
      _ = (r₀ ^ 2 - r₁ ^ 2) * (r₀ + r₁) := by ring
  calc (r₀ - r₁) / (2 * Real.pi * (r₀ + r₁))
      = ((r₀ - r₁) / (r₀ + r₁)) / (2 * Real.pi) := by rw [div_div, mul_comm (r₀ + r₁)]
    _ ≤ ((r₀ ^ 2 - r₁ ^ 2) / (r₀ ^ 2 - 2 * r₀ * r₁ * Real.cos θ + r₁ ^ 2)) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hfrac (by positivity)

/-- Uniform upper bound on `poissonAnnulusDensity r₀ r₁ θ` when `0 ≤ r₁ < r₀`. -/
theorem poissonAnnulusDensity_le {r₀ r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₀) (θ : ℝ) :
    poissonAnnulusDensity r₀ r₁ θ ≤ (r₀ + r₁) / (2 * Real.pi * (r₀ - r₁)) := by
  have hdiff : 0 < r₀ - r₁ := sub_pos.mpr hr
  have hden := denom_poissonAnnulus_pos hr₁ hr θ
  have hden_ge := denom_poissonAnnulus_ge hr₁ hr θ
  rw [poissonAnnulusDensity_def, one_div_mul_eq_div]
  have hfrac : (r₀ ^ 2 - r₁ ^ 2) / (r₀ ^ 2 - 2 * r₀ * r₁ * Real.cos θ + r₁ ^ 2) ≤
      (r₀ + r₁) / (r₀ - r₁) := by
    rw [div_le_div_iff₀ hden hdiff]
    have hsum : 0 ≤ r₀ + r₁ := by linarith
    calc (r₀ ^ 2 - r₁ ^ 2) * (r₀ - r₁)
        = (r₀ + r₁) * (r₀ - r₁) ^ 2 := by ring
      _ ≤ (r₀ + r₁) * (r₀ ^ 2 - 2 * r₀ * r₁ * Real.cos θ + r₁ ^ 2) :=
          mul_le_mul_of_nonneg_left hden_ge hsum
  calc ((r₀ ^ 2 - r₁ ^ 2) / (r₀ ^ 2 - 2 * r₀ * r₁ * Real.cos θ + r₁ ^ 2)) / (2 * Real.pi)
      ≤ ((r₀ + r₁) / (r₀ - r₁)) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hfrac (by positivity)
    _ = (r₀ + r₁) / (2 * Real.pi * (r₀ - r₁)) := by rw [div_div, mul_comm (r₀ - r₁)]

/-- `poissonAnnulusDensity r₀ r₁` is continuous on `ℝ` whenever `0 ≤ r₁ < r₀`. -/
@[fun_prop]
theorem continuous_poissonAnnulusDensity {r₀ r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₀) :
    Continuous (poissonAnnulusDensity r₀ r₁) := by
  unfold poissonAnnulusDensity
  refine continuous_const.mul
    (continuous_const.div ?_ fun θ ↦ (denom_poissonAnnulus_pos hr₁ hr θ).ne')
  fun_prop

private lemma poissonAnnulusDensity_nonneg {r₀ r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₀) (θ : ℝ) :
    0 ≤ poissonAnnulusDensity r₀ r₁ θ :=
  (div_nonneg (sub_pos.mpr hr).le (by positivity [hr₁.trans_lt hr])).trans
    (poissonAnnulusDensity_ge hr₁ hr θ)

/-- Bridge between `poissonAnnulusDensity` and Mathlib's complex `poissonKernel` along
`circleMap 0 r₀`. -/
private lemma poissonKernel_circleMap_eq {r₀ r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₀) (θ : ℝ) :
    poissonKernel 0 (r₁ : ℂ) (circleMap 0 r₀ θ) = 2 * Real.pi * poissonAnnulusDensity r₀ r₁ θ := by
  have hr₀ : 0 < r₀ := hr₁.trans_lt hr
  rw [poissonKernel_def, poissonAnnulusDensity_def]
  have hnorm_z : ‖circleMap 0 r₀ θ - 0‖ ^ 2 = r₀ ^ 2 := by
    simp [circleMap, abs_of_pos hr₀]
  have hnorm_w : ‖(r₁ : ℂ) - 0‖ ^ 2 = r₁ ^ 2 := by
    simp [abs_of_nonneg hr₁]
  have hdiff : ‖circleMap 0 r₀ θ - 0 - ((r₁ : ℂ) - 0)‖ ^ 2 =
      r₀ ^ 2 - 2 * r₀ * r₁ * Real.cos θ + r₁ ^ 2 := by
    rw [sub_zero, sub_zero, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [circleMap, zero_add, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul,
      sub_zero, Complex.sub_im, Complex.mul_im, add_zero]
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination r₀ ^ 2 * hsc
  rw [hnorm_z, hnorm_w, hdiff]
  field_simp [Real.pi_ne_zero]

/-- `poissonAnnulusDensity r₀ r₁` is `2 * π`-periodic. -/
theorem periodic_poissonAnnulusDensity (r₀ r₁ : ℝ) :
    Function.Periodic (poissonAnnulusDensity r₀ r₁) (2 * Real.pi) := fun θ ↦ by
  simp only [poissonAnnulusDensity_def, Real.cos_periodic θ]

private lemma continuousOn_poissonKernel_sphere {r₀ r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₀) :
    ContinuousOn (poissonKernel 0 (r₁ : ℂ)) (Metric.sphere (0 : ℂ) r₀) := by
  have hr₀ : 0 < r₀ := hr₁.trans_lt hr
  have hw_sp : (r₁ : ℂ) ∉ Metric.sphere (0 : ℂ) |r₀| := by
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr₁,
      abs_of_pos hr₀]
    exact hr.ne
  have hcont : ContinuousOn (poissonKernel 0 (r₁ : ℂ)) (Metric.sphere (0 : ℂ) |r₀|) := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    exact Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hw_sp)
  rwa [abs_of_pos hr₀] at hcont

private lemma setIntegral_Icc_neg_pi_pi_eq_intervalIntegral {g : ℝ → ℝ}
    (hg : Function.Periodic g (2 * Real.pi)) :
    ∫ θ in Set.Icc (-Real.pi) Real.pi, g θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hshift := hg.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
  exact hshift

private lemma integral_poissonAnnulusDensity_mul_re {r₀ r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₀)
    {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) r₀))
    (hf_sp : ContinuousOn f (Metric.sphere (0 : ℂ) r₀)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonAnnulusDensity r₀ r₁ θ * (f (circleMap 0 r₀ θ)).re =
      (f (r₁ : ℂ)).re := by
  have hr₀ : 0 < r₀ := hr₁.trans_lt hr
  have hw : (r₁ : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr₁]
    exact hr
  have hci : CircleIntegrable (poissonKernel 0 (r₁ : ℂ) • f) 0 r₀ :=
    ((continuousOn_poissonKernel_sphere hr₁ hr).smul hf_sp).circleIntegrable hr₀.le
  have hp := congr_arg Complex.reCLM (hf.circleAverage_poissonKernel_smul hw)
  rw [← Complex.reCLM.circleAverage_comp_comm hci, Real.circleAverage_def,
    Complex.reCLM_apply] at hp
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Complex.reCLM ∘ (poissonKernel 0 (r₁ : ℂ) • f)) (circleMap 0 r₀ θ)) =
      2 * Real.pi * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        poissonAnnulusDensity r₀ r₁ θ * (f (circleMap 0 r₀ θ)).re := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    change (poissonKernel 0 (r₁ : ℂ) (circleMap 0 r₀ θ) • f (circleMap 0 r₀ θ)).re =
      2 * Real.pi * (poissonAnnulusDensity r₀ r₁ θ * (f (circleMap 0 r₀ θ)).re)
    rw [poissonKernel_circleMap_eq hr₁ hr θ, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_assoc]
  rw [smul_eq_mul, hcongr] at hp
  have hsimp : (2 * Real.pi)⁻¹ * (2 * Real.pi *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonAnnulusDensity r₀ r₁ θ * (f (circleMap 0 r₀ θ)).re) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonAnnulusDensity r₀ r₁ θ * (f (circleMap 0 r₀ θ)).re := by
    field_simp [Real.pi_ne_zero]
  linarith

/-- The integral of `poissonAnnulusDensity r₀ r₁` over `[-π, π]` equals `1` when `0 ≤ r₁ < r₀`. -/
theorem integral_poissonAnnulusDensity_Icc {r₀ r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₀) :
    ∫ θ in Set.Icc (-Real.pi) Real.pi, poissonAnnulusDensity r₀ r₁ θ = 1 := by
  rw [setIntegral_Icc_neg_pi_pi_eq_intervalIntegral (periodic_poissonAnnulusDensity r₀ r₁)]
  simpa using integral_poissonAnnulusDensity_mul_re hr₁ hr
    (f := fun _ : ℂ ↦ (1 : ℂ)) diffContOnCl_const continuousOn_const

/-- `poissonAnnulusMeasure r₀ r₁` is supported on `Set.Icc (-Real.pi) Real.pi`. -/
@[simp]
theorem poissonAnnulusMeasure_compl_Icc (r₀ r₁ : ℝ) :
    poissonAnnulusMeasure r₀ r₁ (Set.Icc (-Real.pi) Real.pi)ᶜ = 0 := by
  rw [poissonAnnulusMeasure_def, withDensity_apply _ measurableSet_Icc.compl,
    Measure.restrict_restrict measurableSet_Icc.compl, Set.compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

/-- For `0 ≤ r₁ < r₀`, `poissonAnnulusMeasure r₀ r₁` is a probability measure. -/
theorem isProbabilityMeasure_poissonAnnulusMeasure {r₀ r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₀) :
    IsProbabilityMeasure (poissonAnnulusMeasure r₀ r₁) := by
  constructor
  have hint : IntegrableOn (poissonAnnulusDensity r₀ r₁) (Set.Icc (-Real.pi) Real.pi) volume :=
    (continuous_poissonAnnulusDensity hr₁ hr).continuousOn.integrableOn_compact isCompact_Icc
  rw [poissonAnnulusMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall (poissonAnnulusDensity_nonneg hr₁ hr)),
    integral_poissonAnnulusDensity_Icc hr₁ hr, ENNReal.ofReal_one]

/-- First cosine moment of the planar annular Poisson angle law:
`∫ θ, Real.cos θ ∂(poissonAnnulusMeasure r₀ r₁) = r₁ / r₀` for `0 ≤ r₁ < r₀`. -/
theorem integral_cos_poissonAnnulusMeasure {r₀ r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₀) :
    ∫ θ, Real.cos θ ∂(poissonAnnulusMeasure r₀ r₁) = r₁ / r₀ := by
  have hr₀ : 0 < r₀ := hr₁.trans_lt hr
  have hp := integral_poissonAnnulusDensity_mul_re hr₁ hr
    (f := (id : ℂ → ℂ)) differentiable_id.diffContOnCl continuousOn_id
  have hcos_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      poissonAnnulusDensity r₀ r₁ θ * (circleMap 0 r₀ θ).re =
      r₀ * ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonAnnulusDensity r₀ r₁ θ * Real.cos θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [circleMap, zero_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
    ring
  rw [id_eq, Complex.ofReal_re] at hp
  have hp' : r₀ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      poissonAnnulusDensity r₀ r₁ θ * Real.cos θ = r₁ := by
    simpa only [id_eq, hcos_eq] using hp
  have hper : Function.Periodic
      (fun θ ↦ poissonAnnulusDensity r₀ r₁ θ * Real.cos θ) (2 * Real.pi) := fun θ ↦ by
    simp only [periodic_poissonAnnulusDensity r₀ r₁ θ, Real.cos_periodic θ]
  have hmeas_d : AEMeasurable (fun θ ↦ ENNReal.ofReal (poissonAnnulusDensity r₀ r₁ θ))
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    ((continuous_poissonAnnulusDensity hr₁ hr).measurable.ennreal_ofReal).aemeasurable
  have hlt_top : ∀ᵐ θ ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
      ENNReal.ofReal (poissonAnnulusDensity r₀ r₁ θ) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [poissonAnnulusMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hmeas_d hlt_top]
  have hcongr_int : (∫ θ in Set.Icc (-Real.pi) Real.pi,
      (ENNReal.ofReal (poissonAnnulusDensity r₀ r₁ θ)).toReal • Real.cos θ) =
      ∫ θ in Set.Icc (-Real.pi) Real.pi, poissonAnnulusDensity r₀ r₁ θ * Real.cos θ := by
    refine setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
    rw [ENNReal.toReal_ofReal (poissonAnnulusDensity_nonneg hr₁ hr θ), smul_eq_mul]
  rw [hcongr_int, setIntegral_Icc_neg_pi_pi_eq_intervalIntegral hper]
  exact (eq_div_iff hr₀.ne').mpr (by linarith)

/-- Cumulative distribution growth lower bound for `poissonAnnulusMeasure r₀ r₁` on
`Set.Icc (-Real.pi) Real.pi`: for `-π ≤ x ≤ y ≤ π`,
`(y - x) / (2 * π * (r₀ + r₁) / (r₀ - r₁)) ≤
  cdf (poissonAnnulusMeasure r₀ r₁) y - cdf (poissonAnnulusMeasure r₀ r₁) x`. -/
theorem cdf_sub_ge_poissonAnnulusMeasure {r₀ r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₀)
    {x y : ℝ} (hx : -Real.pi ≤ x) (hxy : x ≤ y) (hy : y ≤ Real.pi) :
    (y - x) / (2 * Real.pi * (r₀ + r₁) / (r₀ - r₁)) ≤
      cdf (poissonAnnulusMeasure r₀ r₁) y - cdf (poissonAnnulusMeasure r₀ r₁) x := by
  let μ := poissonAnnulusMeasure r₀ r₁
  have : IsProbabilityMeasure μ := isProbabilityMeasure_poissonAnnulusMeasure hr₁ hr
  have hunion : Set.Iic x ∪ Set.Ioc x y = Set.Iic y := Set.Iic_union_Ioc_eq_Iic hxy
  have hdisj : Disjoint (Set.Iic x) (Set.Ioc x y) := Set.Iic_disjoint_Ioc le_rfl
  have hcdf_diff : cdf μ y - cdf μ x = μ.real (Set.Ioc x y) := by
    rw [cdf_eq_real, cdf_eq_real, ← hunion,
      measureReal_union hdisj measurableSet_Ioc]
    ring
  rw [hcdf_diff]
  have hsub_Icc : Set.Ioc x y ⊆ Set.Icc (-Real.pi) Real.pi := fun z hz ↦
    ⟨hx.trans hz.1.le, hz.2.trans hy⟩
  have hμ_Ioc : μ (Set.Ioc x y) =
      ∫⁻ θ in Set.Ioc x y, ENNReal.ofReal (poissonAnnulusDensity r₀ r₁ θ) := by
    dsimp [μ]
    rw [poissonAnnulusMeasure_def, withDensity_apply _ measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr hsub_Icc]
  let c_low : ℝ := (r₀ - r₁) / (2 * Real.pi * (r₀ + r₁))
  have hc_low_pos : 0 < c_low := by
    dsimp [c_low]
    exact div_pos (sub_pos.mpr hr) (by positivity [hr₁.trans_lt hr])
  have hlin : ENNReal.ofReal (c_low * (y - x)) ≤ μ (Set.Ioc x y) := by
    rw [hμ_Ioc]
    calc ENNReal.ofReal (c_low * (y - x))
        = ENNReal.ofReal c_low * ENNReal.ofReal (y - x) :=
          ENNReal.ofReal_mul hc_low_pos.le
      _ = ∫⁻ _ in Set.Ioc x y, ENNReal.ofReal c_low := by
          simp [Real.volume_Ioc, mul_comm]
      _ ≤ ∫⁻ θ in Set.Ioc x y, ENNReal.ofReal (poissonAnnulusDensity r₀ r₁ θ) :=
          lintegral_mono fun θ ↦ ENNReal.ofReal_le_ofReal (poissonAnnulusDensity_ge hr₁ hr θ)
  have hreal : c_low * (y - x) ≤ μ.real (Set.Ioc x y) := by
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp hlin
  have hrew : (y - x) / (2 * Real.pi * (r₀ + r₁) / (r₀ - r₁)) = c_low * (y - x) := by
    dsimp [c_low]
    have h1 : r₀ - r₁ ≠ 0 := (sub_pos.mpr hr).ne'
    have h2 : r₀ + r₁ ≠ 0 := (by linarith [hr₁.trans_lt hr] : 0 < r₀ + r₁).ne'
    field_simp [h1, h2, Real.pi_ne_zero]
  linarith

/-- Bobkov–Ledoux $W_\infty$-to-KS bound specialized to the planar annular Poisson angle law:
for any `0 ≤ r₁ < r₀` and any probability measure `ν` supported on `Set.Icc (-Real.pi) Real.pi`,
`quantileSupDist ν (poissonAnnulusMeasure r₀ r₁) ≤
  (2 * Real.pi * (r₀ + r₁) / (r₀ - r₁)) * kolmogorovSmirnovDist ν (poissonAnnulusMeasure r₀ r₁)`.
-/
theorem quantileSupDist_poissonAnnulusMeasure_le {r₀ r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₀)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ν (Set.Icc (-Real.pi) Real.pi)ᶜ = 0) :
    quantileSupDist ν (poissonAnnulusMeasure r₀ r₁) ≤
      (2 * Real.pi * (r₀ + r₁) / (r₀ - r₁)) *
        kolmogorovSmirnovDist ν (poissonAnnulusMeasure r₀ r₁) := by
  have : IsProbabilityMeasure (poissonAnnulusMeasure r₀ r₁) :=
    isProbabilityMeasure_poissonAnnulusMeasure hr₁ hr
  have hc : 0 < 2 * Real.pi * (r₀ + r₁) / (r₀ - r₁) :=
    div_pos (by positivity [hr₁.trans_lt hr]) (sub_pos.mpr hr)
  exact quantileSupDist_le_mul_kolmogorovSmirnovDist hc
    (poissonAnnulusMeasure_compl_Icc r₀ r₁) hν
    (fun x y hx hxy hy ↦ cdf_sub_ge_poissonAnnulusMeasure hr₁ hr hx hxy hy)

end PoissonAnnulus

end MeasureTheory
