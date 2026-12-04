module

public import TauCeti.Analysis.BoundedVariation.ReducedBoundary

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.BlowUp
import TauCeti.Analysis.BoundedVariation.Isoperimetric
import TauCeti.Analysis.BoundedVariation.RelativeIsoperimetric
import TauCeti.MeasureTheory.Measure.Haar.HalfSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Global Sharp Isoperimetry and Multi-Phase Caccioppoli Partitions

This module establishes the sharp global Euclidean isoperimetric inequality without finite-volume
assumptions in dimension $n \ge 2$ together with the interface and grain-volume structure theory for
countable Caccioppoli partitions of open domains and Euclidean spaces:

1. Letting the ball radius tend to infinity in the scale-invariant relative isoperimetric inequality
   and combining with the sharp finite-volume Euclidean isoperimetric inequality yields
   $n^n \omega_n \min(\mathrm{volume}(s), \mathrm{volume}(s^c))^{n - 1} \le P(s; E)^n$
   (`MeasureTheory.finrank_pow_mul_volume_ball_mul_min_volume_pow_le_perimeter_pow`) and the
   dichotomy (`MeasureTheory.volume_ne_top_or_volume_compl_ne_top_of_perimeter_ne_top`), contrasted
   with $P((0, \infty); \mathbb{R}) = 1$
   (`MeasureTheory.measurableSet_and_perimeter_eq_one_and_volume_Ioi_eq_top`).
2. We define $\mu$-measurable partitions (`MeasureTheory.IsMeasurePartitionOn`) and Caccioppoli
   partitions (`MeasureTheory.IsCaccioppoliPartition`) of open sets $\Omega \subseteq E$, with
   `@[simp, grind =]` iff characterizations, reindexing equivalences, and open-set monotonicity.
3. Against an additive Haar measure $\mu$ on $E$ ($n \ge 2$), De Giorgi's reduced-boundary density
   and half-space blow-up theorems rule out reduced-boundary triple junctions
   (`MeasureTheory.reducedBoundary_inter_three_eq_empty`,
   `MeasureTheory.reducedBoundary_inter_three_eq_empty_of_pairwise`) and force anti-parallel outward
   unit normals $\nu_{A_j}(x) = -\nu_{A_i}(x)$ along two-grain interfaces
   (`MeasureTheory.outerNormal_eq_neg_of_mem_reducedBoundary_inter`,
   `MeasureTheory.outerNormal_eq_neg_of_pairwise`).
4. Every countable Caccioppoli partition of $E$ ($n \ge 2$) with respect to Lebesgue measure has a
   unique infinite-volume grain (`MeasureTheory.IsCaccioppoliPartition.existsUnique_volume_eq_top`)
   and satisfies $\sum_{\mathrm{volume}(A_j) < \infty} \mathrm{volume}(A_j)^{1 - 1/n} < \infty$
   (`MeasureTheory.IsCaccioppoliPartition.tsum_volume_rpow_ne_top`), illustrated by unit-ball and
   half-space witnesses (`MeasureTheory.isCaccioppoliPartition_ball_compl`,
   `MeasureTheory.isMeasurePartitionOn_and_not_isCaccioppoliPartition_halfSpace`).

## Main declarations

- `MeasureTheory.finrank_pow_mul_volume_ball_mul_min_volume_pow_le_perimeter_pow`
- `MeasureTheory.volume_ne_top_or_volume_compl_ne_top_of_perimeter_ne_top`
- `MeasureTheory.perimeter_Ioi_real`,
  `MeasureTheory.measurableSet_and_perimeter_eq_one_and_volume_Ioi_eq_top`
- `MeasureTheory.IsMeasurePartitionOn`, `MeasureTheory.IsCaccioppoliPartition`
- `MeasureTheory.reducedBoundary_inter_three_eq_empty`,
  `MeasureTheory.reducedBoundary_inter_three_eq_empty_of_pairwise`
- `MeasureTheory.outerNormal_eq_neg_of_mem_reducedBoundary_inter`,
  `MeasureTheory.outerNormal_eq_neg_of_pairwise`
- `MeasureTheory.IsCaccioppoliPartition.tsum_volume_rpow_ne_top`,
  `MeasureTheory.IsCaccioppoliPartition.existsUnique_volume_eq_top`,
  `MeasureTheory.IsCaccioppoliPartition.existsUnique_volume_eq_top_and_tsum_rpow_ne_top`,
  `MeasureTheory.IsCaccioppoliPartition.infiniteGrain`
- `MeasureTheory.isCaccioppoliPartition_ball_compl`,
  `MeasureTheory.isMeasurePartitionOn_and_not_isCaccioppoliPartition_halfSpace`

## Source correspondence

- Subsection (`\label{subsec:caccioppoli-partitions-and-isoperimetry}`):
  - Theorem (`\label{thm:sharp-global-isoperimetric-dichotomy}`):
    `MeasureTheory.finrank_pow_mul_volume_ball_mul_min_volume_pow_le_perimeter_pow`,
    `MeasureTheory.volume_ne_top_or_volume_compl_ne_top_of_perimeter_ne_top`,
    `MeasureTheory.perimeter_Ioi_real`,
    `MeasureTheory.measurableSet_and_perimeter_eq_one_and_volume_Ioi_eq_top`
  - Definition (`\label{def:caccioppoli-partition}`):
    `MeasureTheory.IsMeasurePartitionOn`, `MeasureTheory.isMeasurePartitionOn_def`,
    `MeasureTheory.isMeasurePartitionOn_iff`, `MeasureTheory.IsCaccioppoliPartition`,
    `MeasureTheory.isCaccioppoliPartition_def`, `MeasureTheory.isCaccioppoliPartition_iff`
  - Theorem (`\label{thm:caccioppoli-triple-junction-and-normals}`):
    `MeasureTheory.reducedBoundary_inter_three_eq_empty`,
    `MeasureTheory.reducedBoundary_inter_three_eq_empty_of_pairwise`,
    `MeasureTheory.IsMeasurePartitionOn.reducedBoundary_inter_three_eq_empty`,
    `MeasureTheory.outerNormal_eq_neg_of_mem_reducedBoundary_inter`,
    `MeasureTheory.outerNormal_eq_neg_of_pairwise`,
    `MeasureTheory.IsMeasurePartitionOn.outerNormal_eq_neg`
  - Theorem (`\label{thm:caccioppoli-unique-infinite-grain}`):
    `MeasureTheory.IsCaccioppoliPartition.tsum_volume_rpow_ne_top`,
    `MeasureTheory.IsCaccioppoliPartition.existsUnique_volume_eq_top`,
    `MeasureTheory.IsCaccioppoliPartition.existsUnique_volume_eq_top_and_tsum_rpow_ne_top`,
    `MeasureTheory.IsCaccioppoliPartition.infiniteGrain`,
    `MeasureTheory.IsCaccioppoliPartition.volume_infiniteGrain_eq_top`,
    `MeasureTheory.IsCaccioppoliPartition.volume_eq_top_iff`,
    `MeasureTheory.IsCaccioppoliPartition.tsum_volume_rpow_ne_top_of_ne_infiniteGrain`,
    `MeasureTheory.isCaccioppoliPartition_ball_compl`,
    `MeasureTheory.volume_ball_compl_fin_two_eq_top_iff`,
    `MeasureTheory.isMeasurePartitionOn_and_not_isCaccioppoliPartition_halfSpace`,
    `MeasureTheory.exists_isCaccioppoliPartition_and_not_isCaccioppoliPartition`
-/

@[expose] public section

namespace MeasureTheory

open Filter Function Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology Distributions RealInnerProductSpace symmDiff

/-! ### Sharp global Euclidean isoperimetry and one-dimensional sharpness -/

section GlobalIsoperimetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma min_volume_rpow_le_perimeter (hn : 2 ≤ finrank ℝ E) {s : Set E}
    (hs : NullMeasurableSet s volume) :
    min (volume s) (volume sᶜ) ^ (1 - (finrank ℝ E : ℝ)⁻¹) ≤
      ENNReal.ofReal (2 ^ (finrank ℝ E + 1) / volume.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹) *
        TauCeti.perimeter volume ⊤ s := by
  have hcov : (⋃ m : ℕ, ball (0 : E) (m + 1 : ℝ)) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨⌊‖x‖⌋₊, mem_ball_zero_iff.2 (Nat.lt_floor_add_one ‖x‖)⟩
  have hmono_inter : Monotone (fun m : ℕ ↦ s ∩ ball (0 : E) (m + 1 : ℝ)) := fun _ _ hij ↦
    inter_subset_inter_right s (ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hij 1))
  have hmono_sdiff : Monotone (fun m : ℕ ↦ ball (0 : E) (m + 1 : ℝ) \ s) := fun _ _ hij ↦
    sdiff_subset_sdiff (ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hij 1)) subset_rfl
  have hu_inter : (⋃ m : ℕ, s ∩ ball (0 : E) (m + 1 : ℝ)) = s := by
    rw [← inter_iUnion, hcov, inter_univ]
  have hu_sdiff : (⋃ m : ℕ, ball (0 : E) (m + 1 : ℝ) \ s) = sᶜ := by
    ext x
    simp only [mem_iUnion, Set.mem_sdiff, mem_compl_iff]
    exact ⟨fun ⟨_, _, hxs⟩ ↦ hxs, fun hxs ↦
      let ⟨m, hm⟩ := mem_iUnion.1 (hcov ▸ mem_univ x); ⟨m, hm, hxs⟩⟩
  have ht_inter : Tendsto (fun m : ℕ ↦ volume (s ∩ ball (0 : E) (m + 1 : ℝ)))
      atTop (𝓝 (volume s)) := by
    simpa only [Function.comp_def, hu_inter] using
      tendsto_measure_iUnion_atTop (μ := volume) hmono_inter
  have ht_sdiff : Tendsto (fun m : ℕ ↦ volume (ball (0 : E) (m + 1 : ℝ) \ s))
      atTop (𝓝 (volume sᶜ)) := by
    simpa only [Function.comp_def, hu_sdiff] using
      tendsto_measure_iUnion_atTop (μ := volume) hmono_sdiff
  have ht_rpow := ((ENNReal.continuous_rpow_const (y := 1 - (finrank ℝ E : ℝ)⁻¹)).tendsto _).comp
    (ht_inter.min ht_sdiff)
  exact le_of_tendsto' ht_rpow fun _ ↦
    TauCeti.min_measure_inter_measure_sdiff_rpow_le_perimeter hn
      (hs.mono Measure.restrict_le_self) (subset_univ _)

/-- **Finite-volume dichotomy for sets of finite global perimeter.** In dimension
$\mathrm{finrank}_{\mathbb{R}} E \ge 2$, every Lebesgue null-measurable set $s \subseteq E$ of
finite perimeter in $E$ has either finite volume or finite-volume complement. -/
theorem volume_ne_top_or_volume_compl_ne_top_of_perimeter_ne_top (hn : 2 ≤ finrank ℝ E)
    {s : Set E} (hs : NullMeasurableSet s volume) (hP : TauCeti.perimeter volume ⊤ s ≠ ⊤) :
    volume s ≠ ⊤ ∨ volume sᶜ ≠ ⊤ := by
  have hexp : 0 < 1 - (finrank ℝ E : ℝ)⁻¹ :=
    sub_pos.2 (inv_lt_one_of_one_lt₀ (by exact_mod_cast hn))
  have hle := min_volume_rpow_le_perimeter hn hs
  have hrhs := ENNReal.mul_ne_top
    (a := ENNReal.ofReal
      (2 ^ (finrank ℝ E + 1) / volume.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹))
    ENNReal.ofReal_ne_top hP
  have hmin : min (volume s) (volume sᶜ) ≠ ⊤ := fun htop ↦
    hrhs (top_le_iff.1 ((ENNReal.top_rpow_of_pos hexp).symm.trans_le (htop ▸ hle)))
  by_contra! hboth
  exact hmin (by simp [hboth.1, hboth.2])

/-- **Sharp global Euclidean isoperimetric inequality.** In dimension
$n = \mathrm{finrank}_{\mathbb{R}} E \ge 2$, every Lebesgue null-measurable set $s \subseteq E$
satisfies $n^n \mathrm{volume}(B(0, 1)) \min(\mathrm{volume}(s), \mathrm{volume}(s^c))^{n - 1}
\le P(s; E)^n$. -/
theorem finrank_pow_mul_volume_ball_mul_min_volume_pow_le_perimeter_pow (hn : 2 ≤ finrank ℝ E)
    {s : Set E} (hs : NullMeasurableSet s volume) :
    (finrank ℝ E : ℝ≥0∞) ^ finrank ℝ E * volume (ball (0 : E) 1) *
        min (volume s) (volume sᶜ) ^ (finrank ℝ E - 1) ≤
      TauCeti.perimeter volume ⊤ s ^ finrank ℝ E := by
  rcases eq_or_ne (TauCeti.perimeter volume ⊤ s) ⊤ with hP | hP
  · simp [hP, ENNReal.top_pow (by omega : finrank ℝ E ≠ 0)]
  rcases volume_ne_top_or_volume_compl_ne_top_of_perimeter_ne_top hn hs hP with hfin | hfin
  · calc (finrank ℝ E : ℝ≥0∞) ^ finrank ℝ E * volume (ball (0 : E) 1) *
          min (volume s) (volume sᶜ) ^ (finrank ℝ E - 1)
        ≤ (finrank ℝ E : ℝ≥0∞) ^ finrank ℝ E * volume (ball (0 : E) 1) *
            volume s ^ (finrank ℝ E - 1) := by gcongr; exact min_le_left _ _
      _ ≤ TauCeti.perimeter volume ⊤ s ^ finrank ℝ E :=
          hs.finrank_pow_mul_volume_ball_mul_volume_pow_le_perimeter_pow_of_two_le hfin hn
  · calc (finrank ℝ E : ℝ≥0∞) ^ finrank ℝ E * volume (ball (0 : E) 1) *
          min (volume s) (volume sᶜ) ^ (finrank ℝ E - 1)
        ≤ (finrank ℝ E : ℝ≥0∞) ^ finrank ℝ E * volume (ball (0 : E) 1) *
            volume sᶜ ^ (finrank ℝ E - 1) := by gcongr; exact min_le_right _ _
      _ ≤ TauCeti.perimeter volume ⊤ sᶜ ^ finrank ℝ E :=
          hs.compl.finrank_pow_mul_volume_ball_mul_volume_pow_le_perimeter_pow_of_two_le hfin hn
      _ = TauCeti.perimeter volume ⊤ s ^ finrank ℝ E := by rw [TauCeti.perimeter_compl]

end GlobalIsoperimetric

section OneDimensionalSharpness

private lemma integral_divergenceCLM_mul_indicator_Ioi (a : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ x, TestFunction.divergenceCLM φ x * (Ioi a).indicator 1 x = -φ a := by
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  set R := max (a + 1) (|M| + 1)
  have haR : a < R := lt_of_lt_of_le (lt_add_one a) (le_max_left _ _)
  have hout {x : ℝ} (hx : R ≤ x) : x ∉ tsupport (φ : ℝ → ℝ) := fun hxK ↦ by
    have hxM : |x| ≤ M := by
      simpa [Real.closedBall_eq_Icc] using mem_closedBall_zero_iff.1 (hM hxK)
    linarith [(le_max_right (a + 1) (|M| + 1)).trans hx, le_abs_self x, le_abs_self M]
  have hφR : φ R = 0 := image_eq_zero_of_notMem_tsupport (hout le_rfl)
  have hpt : (fun x ↦ TestFunction.divergenceCLM φ x * (Ioi a).indicator 1 x) =
      fun x ↦ TestFunction.divergenceCLM φ x * (Ioo a R).indicator 1 x := by
    ext x
    rw [TestFunction.divergenceCLM_apply_eq_deriv]
    by_cases hxa : a < x
    · by_cases hxR : x < R
      · simp [hxa, show x ∈ Ioo a R from ⟨hxa, hxR⟩]
      · simp [hxa, show x ∉ Ioo a R from fun h ↦ hxR h.2,
          deriv_of_notMem_tsupport (hout (not_lt.1 hxR))]
    · simp [hxa, show x ∉ Ioo a R from fun h ↦ hxa h.1]
  have hdiff : Differentiable ℝ φ := φ.contDiff.differentiable (by simp)
  rw [hpt]
  simp_rw [TestFunction.divergenceCLM_apply_eq_deriv, ← indicator_mul_right, Pi.one_apply, mul_one]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le haR.le,
    intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hdiff x)
      ((φ.contDiff.continuous_deriv (by simp)).intervalIntegrable _ _), hφR, zero_sub]

/-- Every open ray $(a, \infty) \subseteq \mathbb{R}$ has global De Giorgi perimeter $1$. -/
theorem perimeter_Ioi_real (a : ℝ) : TauCeti.perimeter volume ⊤ (Ioi a) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.perimeter_def, TauCeti.totalVariationOn_le_iff]
    intro φ hφ
    rw [integral_divergenceCLM_mul_indicator_Ioi, ← ENNReal.ofReal_one]
    have ha := hφ a
    rw [Real.norm_eq_abs, abs_le] at ha
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · let θ : ContDiffBump a := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let φ : 𝓓((⊤ : Opens ℝ), ℝ) :=
      ⟨fun x ↦ -θ x, θ.contDiff.neg, θ.hasCompactSupport.neg, subset_univ _⟩
    have hφ (x : ℝ) : ‖φ x‖ ≤ 1 := by
      change |-θ x| ≤ 1
      rw [abs_neg, abs_of_nonneg θ.nonneg]
      exact θ.le_one
    have hθa : θ a = 1 := θ.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
    have h1 : (1 : ℝ≥0∞) =
        ENNReal.ofReal (∫ x, TestFunction.divergenceCLM φ x * (Ioi a).indicator 1 x) := by
      rw [integral_divergenceCLM_mul_indicator_Ioi]
      change (1 : ℝ≥0∞) = ENNReal.ofReal (-(-θ a))
      simp [hθa]
    rw [TauCeti.perimeter_def, h1]
    exact TauCeti.ofReal_integral_le_totalVariationOn φ hφ

/-- **Sharpness of dimension $n \ge 2$ for the global isoperimetric dichotomy.** On $\mathbb{R}$,
$(0, \infty)$ is Borel measurable with global perimeter $1$, whereas both $(0, \infty)$ and
$(-\infty, 0]$ have infinite Lebesgue measure. -/
theorem measurableSet_and_perimeter_eq_one_and_volume_Ioi_eq_top :
    MeasurableSet (Ioi (0 : ℝ)) ∧ TauCeti.perimeter volume ⊤ (Ioi (0 : ℝ)) = 1 ∧
      volume (Ioi (0 : ℝ)) = ⊤ ∧ volume (Ioi (0 : ℝ))ᶜ = ⊤ :=
  ⟨measurableSet_Ioi, perimeter_Ioi_real 0, Real.volume_Ioi,
    by rw [compl_Ioi]; exact Real.volume_Iic⟩

end OneDimensionalSharpness

/-! ### Measurable partitions and Caccioppoli partitions -/

section MeasurePartition

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]

/-- An indexed family $A : \iota \to \mathrm{Set}\, E$ is a **$\mu$-measurable partition** of an
open set $\Omega \subseteq E$ if every grain $A_i$ is $\mu \llcorner \Omega$-null-measurable,
distinct grains have $\mu$-null overlap inside $\Omega$, and the grains cover $\mu$-almost all of
$\Omega$. -/
def IsMeasurePartitionOn (μ : Measure E) (Ω : Opens E) {ι : Type*} (A : ι → Set E) : Prop :=
  (∀ i, NullMeasurableSet (A i) (μ.restrict Ω)) ∧
    Pairwise (fun i j ↦ μ (A i ∩ A j ∩ Ω) = 0) ∧ μ ((Ω : Set E) \ ⋃ i, A i) = 0

/-- Definitional unfolding of `MeasureTheory.IsMeasurePartitionOn`. -/
theorem isMeasurePartitionOn_def (μ : Measure E) (Ω : Opens E) {ι : Type*} (A : ι → Set E) :
    IsMeasurePartitionOn μ Ω A = ((∀ i, NullMeasurableSet (A i) (μ.restrict Ω)) ∧
      Pairwise (fun i j ↦ μ (A i ∩ A j ∩ Ω) = 0) ∧ μ ((Ω : Set E) \ ⋃ i, A i) = 0) := rfl

/-- Characterization of `MeasureTheory.IsMeasurePartitionOn` by grain measurability, pairwise
$\mu$-null overlaps, and almost-everywhere covering of $\Omega$. -/
@[simp, grind =]
theorem isMeasurePartitionOn_iff {μ : Measure E} {Ω : Opens E} {ι : Type*} {A : ι → Set E} :
    IsMeasurePartitionOn μ Ω A ↔ (∀ i, NullMeasurableSet (A i) (μ.restrict Ω)) ∧
      Pairwise (fun i j ↦ μ (A i ∩ A j ∩ Ω) = 0) ∧ μ ((Ω : Set E) \ ⋃ i, A i) = 0 := Iff.rfl

/-- Explicit two-grain $\mu$-null overlap inside $\Omega$ for distinct indices. -/
theorem IsMeasurePartitionOn.measure_inter_eq_zero {μ : Measure E} {Ω : Opens E} {ι : Type*}
    {A : ι → Set E} (h : IsMeasurePartitionOn μ Ω A) {i j : ι} (hij : i ≠ j) :
    μ (A i ∩ A j ∩ Ω) = 0 := h.2.1 hij

/-- Reindexing a $\mu$-measurable partition along a bijection preserves `IsMeasurePartitionOn`. -/
theorem isMeasurePartitionOn_comp_equiv {μ : Measure E} {Ω : Opens E} {ι κ : Type*}
    (e : κ ≃ ι) {A : ι → Set E} :
    IsMeasurePartitionOn μ Ω (A ∘ e) ↔ IsMeasurePartitionOn μ Ω A := by
  have hu : (⋃ k, A (e k)) = ⋃ i, A i := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩⟩
  simp only [isMeasurePartitionOn_iff, comp_apply, hu]
  exact ⟨fun ⟨hm, hp, hc⟩ ↦ ⟨fun i ↦ by simpa using hm (e.symm i),
      fun _ _ hij ↦ by simpa using hp (e.symm.injective.ne hij), hc⟩,
    fun ⟨hm, hp, hc⟩ ↦ ⟨fun k ↦ hm (e k), fun _ _ hk ↦ hp (e.injective.ne hk), hc⟩⟩

/-- Restricting a $\mu$-measurable partition to $\Omega' \le \Omega$ preserves it. -/
theorem IsMeasurePartitionOn.mono_opens {μ : Measure E} {Ω Ω' : Opens E} (hΩ : Ω' ≤ Ω) {ι : Type*}
    {A : ι → Set E} (h : IsMeasurePartitionOn μ Ω A) : IsMeasurePartitionOn μ Ω' A :=
  ⟨fun i ↦ (h.1 i).mono (Measure.restrict_mono hΩ le_rfl),
    fun _ _ hij ↦ measure_mono_null (inter_subset_inter_right _ hΩ) (h.2.1 hij),
    measure_mono_null (sdiff_subset_sdiff hΩ subset_rfl) h.2.2⟩

/-- A $\mu \llcorner \Omega$-null-measurable set $s$ and its complement $s^c$ form a two-grain
$\mu$-measurable partition of $\Omega$. -/
theorem isMeasurePartitionOn_fin_two_compl {μ : Measure E} {Ω : Opens E} {s : Set E}
    (hs : NullMeasurableSet s (μ.restrict Ω)) : IsMeasurePartitionOn μ Ω ![s, sᶜ] := by
  refine ⟨fun i ↦ by fin_cases i; exacts [hs, hs.compl], fun i j hij ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp
    · simp [inter_comm sᶜ s]
    · exact absurd rfl hij
  · have hu : (⋃ i : Fin 2, ![s, sᶜ] i) = univ := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hxs : x ∈ s
      · exact ⟨0, hxs⟩
      · exact ⟨1, hxs⟩
    simp [hu]

end MeasurePartition

section CaccioppoliPartition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- An indexed family $A : \iota \to \mathrm{Set}\, E$ is a **Caccioppoli partition** of an open
set $\Omega \subseteq E$ with respect to $\mu$ if it is a $\mu$-measurable partition of $\Omega$
and the sum of the perimeters of its grains in $\Omega$ is finite. -/
def IsCaccioppoliPartition (μ : Measure E) (Ω : Opens E) {ι : Type*}
    (A : ι → Set E) : Prop :=
  IsMeasurePartitionOn μ Ω A ∧ (∑' i, TauCeti.perimeter μ Ω (A i)) ≠ ⊤

/-- Definitional unfolding of `MeasureTheory.IsCaccioppoliPartition`. -/
theorem isCaccioppoliPartition_def (μ : Measure E) (Ω : Opens E) {ι : Type*}
    (A : ι → Set E) : IsCaccioppoliPartition μ Ω A =
      (IsMeasurePartitionOn μ Ω A ∧ (∑' i, TauCeti.perimeter μ Ω (A i)) ≠ ⊤) := rfl

/-- Characterization of `MeasureTheory.IsCaccioppoliPartition` as a $\mu$-measurable partition with
finite total grain perimeter. -/
@[simp, grind =]
theorem isCaccioppoliPartition_iff {μ : Measure E} {Ω : Opens E} {ι : Type*}
    {A : ι → Set E} : IsCaccioppoliPartition μ Ω A ↔
      IsMeasurePartitionOn μ Ω A ∧ (∑' i, TauCeti.perimeter μ Ω (A i)) ≠ ⊤ := Iff.rfl

/-- Every grain of a Caccioppoli partition has finite perimeter in $\Omega$. -/
theorem IsCaccioppoliPartition.perimeter_ne_top {μ : Measure E} {Ω : Opens E} {ι : Type*}
    {A : ι → Set E} (h : IsCaccioppoliPartition μ Ω A) (i : ι) :
    TauCeti.perimeter μ Ω (A i) ≠ ⊤ :=
  ne_top_of_tsum_ne_top h.2 i

/-- Reindexing a family along an equivalence preserves `IsCaccioppoliPartition`. -/
theorem isCaccioppoliPartition_comp_equiv {μ : Measure E} {Ω : Opens E} {ι κ : Type*}
    (e : κ ≃ ι) {A : ι → Set E} :
    IsCaccioppoliPartition μ Ω (A ∘ e) ↔ IsCaccioppoliPartition μ Ω A := by
  simp only [isCaccioppoliPartition_iff, isMeasurePartitionOn_comp_equiv e, comp_apply,
    e.tsum_eq (fun i ↦ TauCeti.perimeter μ Ω (A i))]

/-- Restricting a Caccioppoli partition to $\Omega' \le \Omega$ preserves it. -/
theorem IsCaccioppoliPartition.mono_opens {μ : Measure E} {Ω Ω' : Opens E} (hΩ : Ω' ≤ Ω)
    {ι : Type*} {A : ι → Set E} (h : IsCaccioppoliPartition μ Ω A) :
    IsCaccioppoliPartition μ Ω' A :=
  ⟨h.1.mono_opens hΩ,
    ne_top_of_le_ne_top h.2 (tsum_le_tsum fun _ ↦ TauCeti.perimeter_mono hΩ)⟩

end CaccioppoliPartition

/-! ### Absence of reduced-boundary triple junctions and anti-parallel interface normals -/

section InterfaceStructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- **Absence of reduced-boundary triple junctions.** Against an additive Haar measure $\mu$ on $E$
($\mathrm{finrank}_{\mathbb{R}} E \ge 2$), any three subsets $s_1, s_2, s_3 \subseteq E$ with
$\mu$-null pairwise intersections in $\Omega$ satisfy
$\partial^* s_1 \cap \partial^* s_2 \cap \partial^* s_3 = \emptyset$. -/
theorem reducedBoundary_inter_three_eq_empty (hn : 2 ≤ finrank ℝ E) {s₁ s₂ s₃ : Set E}
    (h₁₂ : μ (s₁ ∩ s₂ ∩ Ω) = 0) (h₁₃ : μ (s₁ ∩ s₃ ∩ Ω) = 0) (h₂₃ : μ (s₂ ∩ s₃ ∩ Ω) = 0) :
    TauCeti.reducedBoundary μ Ω s₁ ∩ TauCeti.reducedBoundary μ Ω s₂ ∩
        TauCeti.reducedBoundary μ Ω s₃ = ∅ := by
  refine eq_empty_of_forall_notMem fun x ⟨⟨hx₁, hx₂⟩, hx₃⟩ ↦ ?_
  obtain ⟨r₀, hr₀, hr₀Ω⟩ :=
    nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds (TauCeti.reducedBoundary_subset hx₁))
  have hd₁ := TauCeti.hasDensityAt_iff.1 (TauCeti.hasDensityAt_of_mem_reducedBoundary hn hx₁)
  have hd₂ := TauCeti.hasDensityAt_iff.1 (TauCeti.hasDensityAt_of_mem_reducedBoundary hn hx₂)
  have hd₃ := TauCeti.hasDensityAt_iff.1 (TauCeti.hasDensityAt_of_mem_reducedBoundary hn hx₃)
  have hlim := (hd₁.add hd₂).add hd₃
  have hm₂ := TauCeti.nullMeasurableSet_inter_of_mem_reducedBoundary hx₂
  have hm₃ := TauCeti.nullMeasurableSet_inter_of_mem_reducedBoundary hx₃
  have hle : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      μ (s₁ ∩ closedBall x r) / μ (closedBall x r) +
        μ (s₂ ∩ closedBall x r) / μ (closedBall x r) +
        μ (s₃ ∩ closedBall x r) / μ (closedBall x r) ≤ 1 := by
    filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr
    set B := closedBall x r
    have hBΩ : B ⊆ Ω := (closedBall_subset_closedBall hr.2).trans hr₀Ω
    have hBm : NullMeasurableSet B μ := measurableSet_closedBall.nullMeasurableSet
    have h2m : NullMeasurableSet (s₂ ∩ B) μ := by
      have heq : s₂ ∩ B = (s₂ ∩ Ω) ∩ B := by rw [inter_assoc, inter_eq_right.2 hBΩ]
      exact heq ▸ hm₂.inter hBm
    have h3m : NullMeasurableSet (s₃ ∩ B) μ := by
      have heq : s₃ ∩ B = (s₃ ∩ Ω) ∩ B := by rw [inter_assoc, inter_eq_right.2 hBΩ]
      exact heq ▸ hm₃.inter hBm
    have hsub12 : (s₁ ∩ B) ∩ (s₂ ∩ B) ⊆ s₁ ∩ s₂ ∩ Ω := fun _ hy ↦ ⟨⟨hy.1.1, hy.2.1⟩, hBΩ hy.1.2⟩
    have hsub13 : (s₁ ∩ B) ∩ (s₃ ∩ B) ⊆ s₁ ∩ s₃ ∩ Ω := fun _ hy ↦ ⟨⟨hy.1.1, hy.2.1⟩, hBΩ hy.1.2⟩
    have hsub23 : (s₂ ∩ B) ∩ (s₃ ∩ B) ⊆ s₂ ∩ s₃ ∩ Ω := fun _ hy ↦ ⟨⟨hy.1.1, hy.2.1⟩, hBΩ hy.1.2⟩
    have hd12 : AEDisjoint μ (s₁ ∩ B) (s₂ ∩ B) := measure_mono_null hsub12 h₁₂
    have hd12_3 : AEDisjoint μ (s₁ ∩ B ∪ s₂ ∩ B) (s₃ ∩ B) := by
      change μ ((s₁ ∩ B ∪ s₂ ∩ B) ∩ (s₃ ∩ B)) = 0
      rw [union_inter_distrib_right]
      exact measure_union_null (measure_mono_null hsub13 h₁₃) (measure_mono_null hsub23 h₂₃)
    rw [← ENNReal.add_div, ← ENNReal.add_div, ← measure_union₀ h2m hd12,
      ← measure_union₀ h3m hd12_3]
    exact (ENNReal.div_le_div_right (measure_mono
      (union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right))
      _).trans ENNReal.div_self_le_one
  have hbad := ENNReal.toReal_mono ENNReal.one_ne_top (le_of_tendsto hlim hle)
  rw [ENNReal.toReal_add (by norm_num) (by norm_num),
    ENNReal.toReal_add (by norm_num) (by norm_num)] at hbad
  norm_num at hbad

/-- **Absence of reduced-boundary triple junctions for pairwise almost-disjoint families.** -/
theorem reducedBoundary_inter_three_eq_empty_of_pairwise (hn : 2 ≤ finrank ℝ E) {ι : Type*}
    {A : ι → Set E} (hA : Pairwise (fun i j ↦ μ (A i ∩ A j ∩ Ω) = 0)) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    TauCeti.reducedBoundary μ Ω (A i) ∩ TauCeti.reducedBoundary μ Ω (A j) ∩
        TauCeti.reducedBoundary μ Ω (A k) = ∅ :=
  reducedBoundary_inter_three_eq_empty hn (hA hij) (hA hik) (hA hjk)

/-- Any three distinct grains of a $\mu$-measurable partition of $\Omega$ have empty triple
reduced-boundary intersection in dimension $n \ge 2$. -/
theorem IsMeasurePartitionOn.reducedBoundary_inter_three_eq_empty (hn : 2 ≤ finrank ℝ E)
    {ι : Type*} {A : ι → Set E} (h : IsMeasurePartitionOn μ Ω A) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    TauCeti.reducedBoundary μ Ω (A i) ∩ TauCeti.reducedBoundary μ Ω (A j) ∩
        TauCeti.reducedBoundary μ Ω (A k) = ∅ :=
  reducedBoundary_inter_three_eq_empty_of_pairwise hn h.2.1 hij hik hjk

/-- **Anti-parallel outer unit normals along a two-grain reduced-boundary interface.** Against an
additive Haar measure $\mu$ on $E$ ($\mathrm{finrank}_{\mathbb{R}} E \ge 2$), if
$\mu(s \cap t \cap \Omega) = 0$ and $x \in \partial^* s \cap \partial^* t$, then
$\nu_t(x) = -\nu_s(x)$. -/
theorem outerNormal_eq_neg_of_mem_reducedBoundary_inter (hn : 2 ≤ finrank ℝ E) {s t : Set E}
    (hst : μ (s ∩ t ∩ Ω) = 0) {x : E}
    (hx : x ∈ TauCeti.reducedBoundary μ Ω s ∩ TauCeti.reducedBoundary μ Ω t) :
    TauCeti.outerNormal μ Ω t x = -TauCeti.outerNormal μ Ω s x := by
  obtain ⟨hxs, hxt⟩ := hx
  set ν₁ := TauCeti.outerNormal μ Ω s x
  set ν₂ := TauCeti.outerNormal μ Ω t x
  have hν₁ : ‖ν₁‖ = 1 := TauCeti.norm_outerNormal hxs
  have hν₂ : ‖ν₂‖ = 1 := TauCeti.norm_outerNormal hxt
  set K := closedBall (0 : E) 1
  set H₁ := {y : E | ⟪y, ν₁⟫ < 0}
  set H₂ := {y : E | ⟪y, ν₂⟫ < 0}
  set S₁ : ℝ → Set E := fun r ↦ (fun y ↦ x + r • y) ⁻¹' s
  set S₂ : ℝ → Set E := fun r ↦ (fun y ↦ x + r • y) ⁻¹' t
  have hΔ₁ := TauCeti.tendsto_measure_preimage_add_smul_symmDiff_setOf_inner_lt_inter hn hxs
    (isCompact_closedBall (0 : E) 1)
  have hΔ₂ := TauCeti.tendsto_measure_preimage_add_smul_symmDiff_setOf_inner_lt_inter hn hxt
    (isCompact_closedBall (0 : E) 1)
  obtain ⟨r₀, hr₀, hr₀Ω⟩ :=
    nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds (TauCeti.reducedBoundary_subset hxs))
  have hHK_le : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      μ (H₁ ∩ H₂ ∩ K) ≤ μ ((S₁ r ∆ H₁) ∩ K) + μ ((S₂ r ∆ H₂) ∩ K) := by
    filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr
    have hr0 : 0 < r := hr.1
    have hnull : μ (S₁ r ∩ S₂ r ∩ K) = 0 := by
      refine measure_mono_null ?_ ((μ.quasiMeasurePreserving_add_smul x hr0.ne').preimage_null hst)
      rintro y ⟨⟨hys, hyt⟩, hyK⟩
      refine ⟨⟨hys, hyt⟩, hr₀Ω ?_⟩
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le]
      nlinarith [mem_closedBall_zero_iff.1 hyK, hr.2]
    have hsub : H₁ ∩ H₂ ∩ K ⊆ (S₁ r ∩ S₂ r ∩ K) ∪ ((S₁ r ∆ H₁) ∩ K) ∪ ((S₂ r ∆ H₂) ∩ K) := by
      rintro y ⟨⟨hy₁, hy₂⟩, hyK⟩
      by_cases h1 : y ∈ S₁ r
      · by_cases h2 : y ∈ S₂ r
        · exact .inl (.inl ⟨⟨h1, h2⟩, hyK⟩)
        · exact .inr ⟨.inr ⟨hy₂, h2⟩, hyK⟩
      · exact .inl (.inr ⟨.inr ⟨hy₁, h1⟩, hyK⟩)
    calc μ (H₁ ∩ H₂ ∩ K)
        ≤ μ ((S₁ r ∩ S₂ r ∩ K) ∪ ((S₁ r ∆ H₁) ∩ K) ∪ ((S₂ r ∆ H₂) ∩ K)) := measure_mono hsub
      _ ≤ μ (S₁ r ∩ S₂ r ∩ K) + μ ((S₁ r ∆ H₁) ∩ K) + μ ((S₂ r ∆ H₂) ∩ K) :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ = μ ((S₁ r ∆ H₁) ∩ K) + μ ((S₂ r ∆ H₂) ∩ K) := by rw [hnull, zero_add]
  have hlim0 : Tendsto (fun r ↦ μ ((S₁ r ∆ H₁) ∩ K) + μ ((S₂ r ∆ H₂) ∩ K)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hΔ₁.add hΔ₂
  have hHK0 : μ (H₁ ∩ H₂ ∩ K) = 0 := nonpos_iff_eq_zero.1 (ge_of_tendsto hlim0 hHK_le)
  have hU_open : IsOpen (H₁ ∩ H₂ ∩ ball (0 : E) 1) :=
    ((isOpen_lt (continuous_id.inner continuous_const) continuous_const).inter
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const)).inter isOpen_ball
  have hU0 : μ (H₁ ∩ H₂ ∩ ball (0 : E) 1) = 0 :=
    measure_mono_null (inter_subset_inter_right _ ball_subset_closedBall) hHK0
  by_contra hne
  have hw : ν₁ + ν₂ ≠ 0 := fun h0 ↦ hne (eq_neg_of_add_eq_zero_right h0)
  have hw_pos : 0 < ‖ν₁ + ν₂‖ := norm_pos_iff.2 hw
  have h11 : ⟪ν₁, ν₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν₁, one_pow]
  have h22 : ⟪ν₂, ν₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν₂, one_pow]
  have h12_pos : 0 < 1 + ⟪ν₁, ν₂⟫ := by
    have hww : 0 < ⟪ν₁ + ν₂, ν₁ + ν₂⟫ := real_inner_self_pos.2 hw
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm ν₁ ν₂, h11, h22] at hww
    linarith
  set c : ℝ := (2 * ‖ν₁ + ν₂‖)⁻¹
  have hc_pos : 0 < c := inv_pos.2 (mul_pos zero_lt_two hw_pos)
  let y₀ : E := (-c) • (ν₁ + ν₂)
  have hy₀_ball : y₀ ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff]
    have hnorm : ‖y₀‖ = c * ‖ν₁ + ν₂‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc_pos]
    have hc_val : c * ‖ν₁ + ν₂‖ = 1 / 2 := by dsimp only [c]; field_simp
    linarith
  have hy₀_1 : y₀ ∈ H₁ := by
    change ⟪(-c) • (ν₁ + ν₂), ν₁⟫ < 0
    rw [real_inner_smul_left, inner_add_left, h11, real_inner_comm ν₁ ν₂]
    nlinarith
  have hy₀_2 : y₀ ∈ H₂ := by
    change ⟪(-c) • (ν₁ + ν₂), ν₂⟫ < 0
    rw [real_inner_smul_left, inner_add_left, h22]
    nlinarith
  exact hU_open.measure_ne_zero μ ⟨y₀, ⟨hy₀_1, hy₀_2⟩, hy₀_ball⟩ hU0

/-- **Anti-parallel outer unit normals for pairwise almost-disjoint families.** -/
theorem outerNormal_eq_neg_of_pairwise (hn : 2 ≤ finrank ℝ E) {ι : Type*} {A : ι → Set E}
    (hA : Pairwise (fun i j ↦ μ (A i ∩ A j ∩ Ω) = 0)) {i j : ι} (hij : i ≠ j) {x : E}
    (hx : x ∈ TauCeti.reducedBoundary μ Ω (A i) ∩ TauCeti.reducedBoundary μ Ω (A j)) :
    TauCeti.outerNormal μ Ω (A j) x = -TauCeti.outerNormal μ Ω (A i) x :=
  outerNormal_eq_neg_of_mem_reducedBoundary_inter hn (hA hij) hx

/-- At any reduced-boundary interface point between distinct grains $A_i, A_j$ of a
$\mu$-measurable partition of $\Omega$ in dimension $n \ge 2$, $\nu_{A_j}(x) = -\nu_{A_i}(x)$. -/
theorem IsMeasurePartitionOn.outerNormal_eq_neg (hn : 2 ≤ finrank ℝ E) {ι : Type*}
    {A : ι → Set E} (h : IsMeasurePartitionOn μ Ω A) {i j : ι} (hij : i ≠ j) {x : E}
    (hx : x ∈ TauCeti.reducedBoundary μ Ω (A i) ∩ TauCeti.reducedBoundary μ Ω (A j)) :
    TauCeti.outerNormal μ Ω (A j) x = -TauCeti.outerNormal μ Ω (A i) x :=
  outerNormal_eq_neg_of_pairwise hn h.2.1 hij hx

end InterfaceStructure

/-! ### Unique infinite-volume grain and canonical Euclidean witnesses -/

section InfiniteGrain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma finrank_mul_volume_ball_rpow_mul_volume_rpow_le_perimeter (hn : 2 ≤ finrank ℝ E)
    {s : Set E} (hs : NullMeasurableSet s volume) (hμs : volume s ≠ ⊤) :
    ((finrank ℝ E : ℝ≥0∞) * volume (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹) *
        volume s ^ (1 - (finrank ℝ E : ℝ)⁻¹) ≤ TauCeti.perimeter volume ⊤ s := by
  set n := finrank ℝ E
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hinv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  have hpow := ENNReal.rpow_le_rpow
    (hs.finrank_pow_mul_volume_ball_mul_volume_pow_le_perimeter_pow_of_two_le hμs hn) hinv
  have hlhs : (((n : ℝ≥0∞) ^ n * volume (ball (0 : E) 1) * volume s ^ (n - 1)) ^ (n : ℝ)⁻¹) =
      ((n : ℝ≥0∞) * volume (ball (0 : E) 1) ^ (n : ℝ)⁻¹) * volume s ^ (1 - (n : ℝ)⁻¹) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hinv, ENNReal.mul_rpow_of_nonneg _ _ hinv,
      ← ENNReal.rpow_natCast (n : ℝ≥0∞) n, ← ENNReal.rpow_mul, mul_inv_cancel₀ hn0,
      ENNReal.rpow_one, ← ENNReal.rpow_natCast (volume s) (n - 1), ← ENNReal.rpow_mul]
    congr 2
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_mul, one_mul, mul_inv_cancel₀ hn0]
  have hrhs : (TauCeti.perimeter volume ⊤ s ^ n) ^ (n : ℝ)⁻¹ = TauCeti.perimeter volume ⊤ s := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_inv_cancel₀ hn0, ENNReal.rpow_one]
  rwa [hlhs, hrhs] at hpow

/-- **Summability of $(1 - 1/n)$-power volumes of finite-volume grains.** For every Caccioppoli
partition $A : \iota \to \mathrm{Set}\, E$ of $E$ ($\mathrm{finrank}_{\mathbb{R}} E \ge 2$) with
respect to Lebesgue measure,
$\sum_{j : \mathrm{volume}(A_j) \ne \top} \mathrm{volume}(A_j)^{1 - 1/n} \ne \top$. -/
theorem IsCaccioppoliPartition.tsum_volume_rpow_ne_top (hn : 2 ≤ finrank ℝ E) {ι : Type*}
    {A : ι → Set E} (hA : IsCaccioppoliPartition volume ⊤ A) :
    (∑' j : {j : ι // volume (A j) ≠ ⊤}, volume (A j) ^ (1 - (finrank ℝ E : ℝ)⁻¹)) ≠ ⊤ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set n := finrank ℝ E
  set c : ℝ≥0∞ := (n : ℝ≥0∞) * volume (ball (0 : E) 1) ^ (n : ℝ)⁻¹
  have hc0 : c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (by omega))
    (ENNReal.rpow_pos (measure_ball_pos volume 0 one_pos) measure_ball_lt_top.ne).ne'
  have hm (i : ι) : NullMeasurableSet (A i) volume := by
    simpa [Measure.restrict_univ] using hA.1.1 i
  have hle : c * (∑' j : {j : ι // volume (A j) ≠ ⊤}, volume (A j) ^ (1 - (n : ℝ)⁻¹)) ≤
      ∑' i : ι, TauCeti.perimeter volume ⊤ (A i) := by
    rw [← ENNReal.tsum_mul_left]
    exact (tsum_le_tsum fun j : {j : ι // volume (A j) ≠ ⊤} ↦
      finrank_mul_volume_ball_rpow_mul_volume_rpow_le_perimeter hn (hm j) j.2).trans
      (tsum_comp_le_tsum_of_injective Subtype.val_injective
        (fun i ↦ TauCeti.perimeter volume ⊤ (A i)))
  exact fun htop ↦ hA.2 (top_le_iff.1 ((ENNReal.mul_top hc0).symm.trans_le (htop ▸ hle)))

/-- **Existence and uniqueness of the infinite-volume grain.** In dimension
$\mathrm{finrank}_{\mathbb{R}} E \ge 2$, every countable Caccioppoli partition $A : \iota \to
\mathrm{Set}\, E$ of $E$ with respect to Lebesgue measure possesses a unique index $i \in \iota$
with $\mathrm{volume}(A_i) = \top$. -/
theorem IsCaccioppoliPartition.existsUnique_volume_eq_top (hn : 2 ≤ finrank ℝ E) {ι : Type*}
    [Countable ι] {A : ι → Set E} (hA : IsCaccioppoliPartition volume ⊤ A) :
    ∃! i : ι, volume (A i) = ⊤ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hm (i : ι) : NullMeasurableSet (A i) volume := by
    simpa [Measure.restrict_univ] using hA.1.1 i
  have huniq : ∀ i j : ι, volume (A i) = ⊤ → volume (A j) = ⊤ → i = j := by
    intro i j hi hj
    by_contra hij
    have hdisj : volume (A i ∩ A j) = 0 := by simpa using hA.1.2.1 hij
    have hj_le : volume (A j) ≤ volume (A i)ᶜ + volume (A i ∩ A j) := by
      calc volume (A j) ≤ volume ((A j \ A i) ∪ (A i ∩ A j)) :=
            measure_mono fun x hx ↦ by
              by_cases hxi : x ∈ A i
              · exact .inr ⟨hxi, hx⟩
              · exact .inl ⟨hx, hxi⟩
        _ ≤ volume (A j \ A i) + volume (A i ∩ A j) := measure_union_le _ _
        _ ≤ volume (A i)ᶜ + volume (A i ∩ A j) :=
            add_le_add (measure_mono fun _ (hx : _ ∈ A j \ A i) ↦ hx.2) le_rfl
    rw [hj, hdisj, add_zero, top_le_iff] at hj_le
    exact (volume_ne_top_or_volume_compl_ne_top_of_perimeter_ne_top hn (hm i)
      (hA.perimeter_ne_top i)).elim (fun h1 ↦ h1 hi) (fun h2 ↦ h2 hj_le)
  suffices hex : ∃ i : ι, volume (A i) = ⊤ from
    let ⟨i, hi⟩ := hex; ⟨i, hi, fun j hj ↦ huniq j i hj hi⟩
  by_contra! hfin
  set p : ℝ := 1 - (finrank ℝ E : ℝ)⁻¹
  have hp_pos : 0 < p := sub_pos.2 (inv_lt_one_of_one_lt₀ (by exact_mod_cast hn))
  have hp_le : p ≤ 1 := sub_le_self 1 (inv_nonneg.2 (Nat.cast_nonneg _))
  set f : ι → ℝ≥0∞ := fun i ↦ volume (A i) ^ p
  have hf_sum : (∑' i : ι, f i) ≠ ⊤ :=
    (Equiv.subtypeUnivEquiv hfin).tsum_eq f ▸ hA.tsum_volume_rpow_ne_top hn
  have hfin_set : {i : ι | 1 < volume (A i)}.Finite := by
    have hev : ∀ᶠ i in cofinite, (f i).toReal < 1 :=
      (ENNReal.summable_toReal hf_sum).tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)
    refine (eventually_cofinite.1 hev).subset fun i (hgt : 1 < volume (A i)) ↦ not_lt.2 ?_
    have h1le : (1 : ℝ≥0∞) ≤ f i := by simpa [f] using ENNReal.rpow_le_rpow hgt.le hp_pos.le
    simpa using ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hp_pos.le (hfin i)) h1le
  let F : Finset ι := hfin_set.toFinset
  have hpt (i : ι) : volume (A i) ≤ (F : Set ι).indicator (fun j ↦ volume (A j)) i + f i := by
    by_cases hi : i ∈ (F : Set ι)
    · simp [hi]
    · simp only [indicator_of_notMem hi, zero_add]
      have hle1 : volume (A i) ≤ 1 :=
        not_lt.1 fun hgt ↦ hi (Finset.mem_coe.2 (hfin_set.mem_toFinset.2 hgt))
      simpa [f] using ENNReal.rpow_le_rpow_of_exponent_ge hle1 hp_le
  have htsum_vol : (∑' i : ι, volume (A i)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hpt)
    rw [tsum_add, ← sum_eq_tsum_indicator]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun i _ ↦ hfin i, hf_sum⟩
  have hcov0 : volume ((univ : Set E) \ ⋃ i, A i) = 0 := by simpa using hA.1.2.2
  have huniv_le : volume (univ : Set E) ≤ ∑' i : ι, volume (A i) := by
    calc volume (univ : Set E)
        ≤ volume (((univ : Set E) \ ⋃ i, A i) ∪ ⋃ i, A i) :=
          measure_mono fun x _ ↦ by
            by_cases hx : x ∈ ⋃ i, A i
            · exact .inr hx
            · exact .inl ⟨mem_univ x, hx⟩
      _ ≤ volume ((univ : Set E) \ ⋃ i, A i) + volume (⋃ i, A i) := measure_union_le _ _
      _ = volume (⋃ i, A i) := by rw [hcov0, zero_add]
      _ ≤ ∑' i : ι, volume (A i) := measure_iUnion_le A
  rw [measure_univ_of_isAddLeftInvariant volume] at huniv_le
  exact htsum_vol (top_le_iff.1 huniv_le)

/-- **Combined infinite-grain uniqueness and finite-grain $(1 - 1/n)$-power summability.** -/
theorem IsCaccioppoliPartition.existsUnique_volume_eq_top_and_tsum_rpow_ne_top
    (hn : 2 ≤ finrank ℝ E) {ι : Type*} [Countable ι] {A : ι → Set E}
    (hA : IsCaccioppoliPartition volume ⊤ A) :
    (∃! i : ι, volume (A i) = ⊤) ∧
      (∑' j : {j : ι // volume (A j) ≠ ⊤}, volume (A j) ^ (1 - (finrank ℝ E : ℝ)⁻¹)) ≠ ⊤ :=
  ⟨hA.existsUnique_volume_eq_top hn, hA.tsum_volume_rpow_ne_top hn⟩

/-- The unique index $i_\infty \in \iota$ of infinite Lebesgue measure in a countable Caccioppoli
partition of $E$ ($\mathrm{finrank}_{\mathbb{R}} E \ge 2$). -/
noncomputable def IsCaccioppoliPartition.infiniteGrain (hn : 2 ≤ finrank ℝ E) {ι : Type*}
    [Countable ι] {A : ι → Set E} (hA : IsCaccioppoliPartition volume ⊤ A) : ι :=
  (hA.existsUnique_volume_eq_top hn).choose

/-- The grain indexed by `IsCaccioppoliPartition.infiniteGrain` has infinite volume. -/
@[simp]
theorem IsCaccioppoliPartition.volume_infiniteGrain_eq_top (hn : 2 ≤ finrank ℝ E) {ι : Type*}
    [Countable ι] {A : ι → Set E} (hA : IsCaccioppoliPartition volume ⊤ A) :
    volume (A (hA.infiniteGrain hn)) = ⊤ :=
  (hA.existsUnique_volume_eq_top hn).choose_spec.1

/-- An index $i \in \iota$ has $\mathrm{volume}(A_i) = \top$ iff it equals `infiniteGrain`. -/
theorem IsCaccioppoliPartition.volume_eq_top_iff (hn : 2 ≤ finrank ℝ E) {ι : Type*}
    [Countable ι] {A : ι → Set E} (hA : IsCaccioppoliPartition volume ⊤ A) {i : ι} :
    volume (A i) = ⊤ ↔ i = hA.infiniteGrain hn :=
  ⟨(hA.existsUnique_volume_eq_top hn).choose_spec.2 i,
    fun h ↦ h ▸ hA.volume_infiniteGrain_eq_top hn⟩

/-- Summability of $\mathrm{volume}(A_j)^{1 - 1/n}$ over all indices $j \ne \mathrm{infiniteGrain}$.
-/
theorem IsCaccioppoliPartition.tsum_volume_rpow_ne_top_of_ne_infiniteGrain (hn : 2 ≤ finrank ℝ E)
    {ι : Type*} [Countable ι] {A : ι → Set E} (hA : IsCaccioppoliPartition volume ⊤ A) :
    (∑' j : {j : ι // j ≠ hA.infiniteGrain hn}, volume (A j) ^ (1 - (finrank ℝ E : ℝ)⁻¹)) ≠ ⊤ := by
  let e : {j : ι // j ≠ hA.infiniteGrain hn} ≃ {j : ι // volume (A j) ≠ ⊤} :=
    Equiv.subtypeEquivRight fun _ ↦ not_congr (hA.volume_eq_top_iff hn).symm
  have heq := e.tsum_eq
    (fun j : {j : ι // volume (A j) ≠ ⊤} ↦ volume (A j.1) ^ (1 - (finrank ℝ E : ℝ)⁻¹))
  dsimp only [e, Equiv.subtypeEquivRight_apply_coe] at heq
  exact heq.symm ▸ hA.tsum_volume_rpow_ne_top hn

/-- **Positive Caccioppoli partition witness:** $(B(0, 1), E \setminus B(0, 1))$ is a Caccioppoli
partition of $E$. -/
theorem isCaccioppoliPartition_ball_compl :
    IsCaccioppoliPartition volume (⊤ : Opens E) ![ball (0 : E) 1, (ball (0 : E) 1)ᶜ] := by
  refine ⟨isMeasurePartitionOn_fin_two_compl (measurableSet_ball.nullMeasurableSet.mono
    Measure.restrict_le_self), ?_⟩
  rw [tsum_fintype, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.perimeter_compl]
  have hball : TauCeti.perimeter volume ⊤ (ball (0 : E) 1) ≠ ⊤ := by
    rw [TauCeti.perimeter_ball one_pos]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) measure_ball_lt_top.ne
  exact ENNReal.add_ne_top.2 ⟨hball, hball⟩

/-- On any nontrivial finite-dimensional real inner product space $E$, the unique infinite-volume
grain of $(B(0, 1), E \setminus B(0, 1))$ is index $1$. -/
theorem volume_ball_compl_fin_two_eq_top_iff [Nontrivial E] (i : Fin 2) :
    volume (![ball (0 : E) 1, (ball (0 : E) 1)ᶜ] i) = ⊤ ↔ i = 1 := by
  fin_cases i
  · simp [measure_ball_lt_top.ne]
  · simp only [Fin.mk_one, Matrix.cons_val_one, iff_true]
    by_contra hlt
    refine ne_top_of_le_ne_top
      (ENNReal.add_ne_top.2 ⟨(measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := 1)).ne, hlt⟩)
      ?_ (measure_univ_of_isAddLeftInvariant (volume : Measure E))
    simpa [union_compl_self] using measure_union_le (μ := volume) (ball (0 : E) 1) (ball (0 : E) 1)ᶜ

private lemma volume_setOf_inner_lt_zero_eq_top [Nontrivial E] {ν : E} (hν : ν ≠ 0) :
    volume {y : E | ⟪y, ν⟫ < 0} = ⊤ := by
  by_contra hfin
  have hcov : (⋃ m : ℕ, closedBall (0 : E) m) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨⌈‖x‖⌉₊, mem_closedBall_zero_iff.2 (Nat.le_ceil ‖x‖)⟩
  have hmono : Monotone (fun m : ℕ ↦ closedBall (0 : E) m) :=
    fun _ _ hij ↦ closedBall_subset_closedBall (Nat.cast_le.2 hij)
  have hbound (m : ℕ) : volume (closedBall (0 : E) m) ≤ 2 * volume {y : E | ⟪y, ν⟫ < 0} := by
    have hhalf := Measure.addHaar_setOf_inner_lt_inter_closedBall (volume : Measure E)
      (x := 0) (c := 0) (r := m) hν (inner_zero_left ν)
    have h2 : volume (closedBall (0 : E) m) =
        2 * volume ({y : E | ⟪y, ν⟫ < 0} ∩ closedBall 0 m) := by
      rw [hhalf, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    rw [h2]
    gcongr
    exact inter_subset_left
  have huniv_le : volume (univ : Set E) ≤ 2 * volume {y : E | ⟪y, ν⟫ < 0} := by
    rw [← hcov, hmono.measure_iUnion]
    exact iSup_le hbound
  rw [measure_univ_of_isAddLeftInvariant volume] at huniv_le
  exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin (top_le_iff.1 huniv_le)

/-- **Negative Caccioppoli partition witness:** in dimension $\mathrm{finrank}_{\mathbb{R}} E \ge
2$, for every unit vector $e_0 \in E$, the complementary half-spaces $\{x : 0 < \langle x, e_0
\rangle\}$ and $\{x : \langle x, e_0 \rangle \le 0\}$ form a measurable partition of $E$ that is
*not* a Caccioppoli partition of $E$. -/
theorem isMeasurePartitionOn_and_not_isCaccioppoliPartition_halfSpace (hn : 2 ≤ finrank ℝ E)
    {e₀ : E} (he₀ : ‖e₀‖ = 1) :
    IsMeasurePartitionOn volume (⊤ : Opens E)
        ![{x : E | 0 < inner ℝ x e₀}, {x : E | inner ℝ x e₀ ≤ 0}] ∧
      ¬ IsCaccioppoliPartition volume (⊤ : Opens E)
        ![{x : E | 0 < inner ℝ x e₀}, {x : E | inner ℝ x e₀ ≤ 0}] := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.1 (he₀ ▸ one_ne_zero)
  set Hpos : Set E := {x : E | 0 < inner ℝ x e₀}
  have hcompl : Hposᶜ = {x : E | inner ℝ x e₀ ≤ 0} := by ext x; simp [Hpos]
  have hmeas : MeasurableSet Hpos :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const) |>.measurableSet
  have hpart : IsMeasurePartitionOn volume (⊤ : Opens E)
      ![Hpos, {x : E | inner ℝ x e₀ ≤ 0}] :=
    hcompl ▸ isMeasurePartitionOn_fin_two_compl
      (hmeas.nullMeasurableSet.mono Measure.restrict_le_self)
  refine ⟨hpart, fun hcacc ↦ ?_⟩
  have hv0 : volume Hpos = ⊤ := by
    have heq : Hpos = {x : E | ⟪x, -e₀⟫ < 0} := by ext x; simp [Hpos, inner_neg_right]
    exact heq ▸ volume_setOf_inner_lt_zero_eq_top (neg_ne_zero.2 he₀_ne)
  have hv1 : volume {x : E | inner ℝ x e₀ ≤ 0} = ⊤ :=
    top_le_iff.1 ((volume_setOf_inner_lt_zero_eq_top he₀_ne) ▸
      measure_mono fun _ (hx : ⟪_, e₀⟫ < 0) ↦ hx.le)
  obtain ⟨i, _, huniq⟩ := hcacc.existsUnique_volume_eq_top hn
  exact Fin.zero_ne_one ((huniq 0 hv0).trans (huniq 1 hv1).symm)

/-- **Combined positive and negative Euclidean partition witnesses** in dimension $n \ge 2$. -/
theorem exists_isCaccioppoliPartition_and_not_isCaccioppoliPartition (hn : 2 ≤ finrank ℝ E) :
    (∃ A : Fin 2 → Set E, IsCaccioppoliPartition volume (⊤ : Opens E) A ∧
        ∀ i : Fin 2, volume (A i) = ⊤ ↔ i = 1) ∧
    (∃ B : Fin 2 → Set E, IsMeasurePartitionOn volume (⊤ : Opens E) B ∧
        ¬ IsCaccioppoliPartition volume (⊤ : Opens E) B) ∧
    (∃ C : Fin 2 → Set E, ¬ IsMeasurePartitionOn volume (⊤ : Opens E) C) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let b := stdOrthonormalBasis ℝ E
  let e₀ : E := b ⟨0, by omega⟩
  have he₀ : ‖e₀‖ = 1 := b.orthonormal.1 ⟨0, by omega⟩
  refine ⟨⟨![ball (0 : E) 1, (ball (0 : E) 1)ᶜ], isCaccioppoliPartition_ball_compl,
      volume_ball_compl_fin_two_eq_top_iff⟩,
    ⟨![{x : E | 0 < inner ℝ x e₀}, {x : E | inner ℝ x e₀ ≤ 0}],
      isMeasurePartitionOn_and_not_isCaccioppoliPartition_halfSpace hn he₀⟩,
    ⟨fun _ ↦ ∅, fun h ↦ ?_⟩⟩
  have h0 := h.2.2
  simp only [Opens.coe_top, iUnion_empty, sdiff_empty,
    measure_univ_of_isAddLeftInvariant volume] at h0
  exact ENNReal.top_ne_zero h0

end InfiniteGrain

end MeasureTheory

end
