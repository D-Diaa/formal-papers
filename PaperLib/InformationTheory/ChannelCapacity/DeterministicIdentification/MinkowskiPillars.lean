module

public import PaperLib.InformationTheory.ChannelCapacity.DeterministicIdentification.Converse
public import PaperLib.Topology.MetricSpace.BoxDimension

import PaperLib.Topology.MetricSpace.ProductBoxDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Minkowski-Dimension Converses and Rate-Reliability Bounds for Deterministic Identification

This module develops the single-letter channel image geometry and Hellinger/Minkowski-dimension
converse bounds for deterministic identification (DI) over continuous-input channels with finite
output alphabets, proved under standard Lean axioms:

- **Channel images in $\mathbb{R}^Y$**: the probability mass vector `channelPMFVector W x` and
  channel image `channelImage W`, together with the square-root (Hellinger) mass vector
  `channelSqrtPMFVector W x : y ↦ Real.sqrt ((W x).real {y})` and square-root channel image
  `channelSqrtImage W`. We establish metric boundedness (`isBounded_channelImage`,
  `isBounded_channelSqrtImage`), vanishing upper box-counting dimension on finite channel images
  (`upperBoxDim_channelImage_eq_zero_of_finite`,
  `upperBoxDim_channelSqrtImage_eq_zero_of_finite`), Lipschitz comparison on the interior of the
  probability simplex (`upperBoxDim_channelSqrtImage_le_of_uniform_pos`), and exact unit upper
  box-counting dimension on the restricted and full Bernoulli channels
  (`upperBoxDim_channelImage_bernoulliRestricted`, `upperBoxDim_channelImage_bernoulli`,
  `upperBoxDim_channelSqrtImage_bernoulliRestricted`, `upperBoxDim_channelSqrtImage_bernoulli`).
- **Hellinger-affinity covering and Minkowski-dimension DI capacity converse**: combining internal
  $\varepsilon$-covers of `channelSqrtImage W` with `card_le_pow_of_hellingerAffinity_partition`
  yields `isAchievableLinearithmicDIRate_le_half_of_upperBoxDim_sqrt_le` ($\dot{R} \le d / 2$
  whenever $\overline{\dim}_{\mathrm{B}}(\sqrt{W}(X)) \le d$), together with capacity corollaries
  (`linearithmicDICapacity_le_half_of_upperBoxDim_sqrt_le`,
  `linearithmicDICapacity_le_half_of_upperBoxDim_sqrt_eq_one`, and
  `linearithmicDICapacity_le_half_of_upperBoxDim_le_of_uniform_pos`).
- **Rate-reliability converse for $d_M = 1$ channels**: when
  $\overline{\dim}_{\mathrm{B}}(\sqrt{Q}(X)) = 1$ and $\eta > 0$, for sufficiently small positive
  exponent $E(n)$ with $n E(n) \to \infty$ and error thresholds $2^{-n E_1(n)}, 2^{-n E_2(n)}$
  ($E_1(n), E_2(n) \ge E(n)$), `rate_le_of_upperBoxDim_sqrt_eq_one_of_error_exponent` establishes
  $\log N(n) / n \le (1 + \eta)\, \log\bigl(2 / \sqrt{1 - e^{-E(n)/2}}\bigr)$ eventually, along
  with its small-exponent expansion `rate_le_half_log_eight_div_add_of_upperBoxDim_sqrt_eq_one`
  and $O(1 / n)$ Type-I slack corollary `rate_le_half_log_inv_add_const_of_slack`.
- **Sharpness witnesses**: `exists_infinite_output_linearithmicDIRate_gt_half` and
  `exists_bernoulli_slow_exponent_linear_log_card` demonstrate sharpness of the finite-alphabet
  hypothesis and the sub-exponential decay rate $n E(n) \to \infty$.

## Main declarations

- `PaperLib.InformationTheory.channelPMFVector`, `PaperLib.InformationTheory.channelImage`,
  `PaperLib.InformationTheory.isBounded_channelImage`,
  `PaperLib.InformationTheory.upperBoxDim_channelImage_eq_zero_of_finite`,
  `PaperLib.InformationTheory.upperBoxDim_channelImage_bernoulliRestricted`,
  `PaperLib.InformationTheory.upperBoxDim_channelImage_bernoulli`: probability mass vector image in
  $\mathbb{R}^Y$ and its box-counting dimension on finite-image and Bernoulli channels.
- `PaperLib.InformationTheory.channelSqrtPMFVector`,
  `PaperLib.InformationTheory.channelSqrtImage`,
  `PaperLib.InformationTheory.isBounded_channelSqrtImage`,
  `PaperLib.InformationTheory.upperBoxDim_channelSqrtImage_eq_zero_of_finite`,
  `PaperLib.InformationTheory.upperBoxDim_channelSqrtImage_le_of_uniform_pos`,
  `PaperLib.InformationTheory.upperBoxDim_channelSqrtImage_bernoulliRestricted`,
  `PaperLib.InformationTheory.upperBoxDim_channelSqrtImage_bernoulli`: square-root (Hellinger)
  channel image in $\mathbb{R}^Y$, interior-simplex comparison, and exact unit dimension on
  Bernoulli channels.
- `PaperLib.InformationTheory.one_sub_hellingerAffinity_le_card_mul_dist_sq`,
  `PaperLib.InformationTheory.exists_hellingerAffinity_partition_of_hasBoxScaling`:
  Hellinger-affinity quadratic distortion bound and finite-cover partition extraction.
- `PaperLib.InformationTheory.isAchievableLinearithmicDIRate_le_half_of_upperBoxDim_sqrt_le`,
  `PaperLib.InformationTheory.linearithmicDICapacity_le_half_of_upperBoxDim_sqrt_le`,
  `PaperLib.InformationTheory.linearithmicDICapacity_le_half_of_upperBoxDim_sqrt_eq_one`,
  `PaperLib.InformationTheory.linearithmicDICapacity_le_half_of_upperBoxDim_le_of_uniform_pos`:
  Minkowski-dimension DI capacity converse bounds.
- `PaperLib.InformationTheory.rate_le_of_upperBoxDim_sqrt_eq_one_of_error_exponent`,
  `PaperLib.InformationTheory.rate_le_half_log_eight_div_add_of_upperBoxDim_sqrt_eq_one`,
  `PaperLib.InformationTheory.rate_le_half_log_inv_add_const_of_slack`: rate-reliability converse
  and small-exponent asymptotic expansions.
- `PaperLib.InformationTheory.exists_infinite_output_linearithmicDIRate_gt_half`,
  `PaperLib.InformationTheory.exists_bernoulli_slow_exponent_linear_log_card`: sharpness witnesses.

## References

- Pau Colomer, Christian Deppe, Holger Boche, and Andreas Winter, *Deterministic Identification
  Over Channels With Finite Output: A Dimensional Perspective on Superlinear Rates*, IEEE Trans.
  Inform. Theory (2025), DOI `10.1109/tit.2025.3531301`.
- Imre Csiszár and János Körner, *Information Theory: Coding Theorems for Discrete Memoryless
  Systems*, 2nd ed., Cambridge University Press, 2011, ISBN `978-0-521-19681-9`.
- J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999, DOI `10.1007/978-1-4757-6568-7`.
-/

public section

open scoped Topology ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set _root_.InformationTheory

namespace PaperLib.InformationTheory

/-! ### Channel Images and Exact Box-Counting Dimensions -/

section ChannelImage

/-- Single-letter probability mass vector $y \mapsto W(\{y\} \mid x) \in \mathbb{R}^Y$ associated
to input symbol $x \in X$ of a channel `W : ProbabilityTheory.Kernel X Y`. -/
noncomputable def channelPMFVector {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (W : ProbabilityTheory.Kernel X Y) (x : X) : Y → ℝ :=
  fun y ↦ (W x).real {y}

/-- Definitional unfolding of `channelPMFVector`. -/
theorem channelPMFVector_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : ProbabilityTheory.Kernel X Y) (x : X) :
    channelPMFVector W x = fun y ↦ (W x).real {y} := by
  rfl

/-- Pointwise evaluation of `channelPMFVector`. -/
@[simp]
theorem channelPMFVector_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : ProbabilityTheory.Kernel X Y) (x : X) (y : Y) :
    channelPMFVector W x y = (W x).real {y} := by
  rfl

/-- The channel image $\{y \mapsto W(\{y\} \mid x) : x \in X\} \subseteq \mathbb{R}^Y$ of a
channel `W : ProbabilityTheory.Kernel X Y`. -/
noncomputable def channelImage {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : ProbabilityTheory.Kernel X Y) : Set (Y → ℝ) :=
  Set.range (channelPMFVector W)

/-- Definitional unfolding of `channelImage`. -/
theorem channelImage_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : ProbabilityTheory.Kernel X Y) :
    channelImage W = Set.range (channelPMFVector W) := by
  rfl

/-- Membership characterization for `channelImage`. -/
@[grind =]
theorem mem_channelImage_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : ProbabilityTheory.Kernel X Y) (p : Y → ℝ) :
    p ∈ channelImage W ↔ ∃ x : X, channelPMFVector W x = p := by
  rfl

/-- Single-letter square-root (Hellinger) probability mass vector
$y \mapsto \sqrt{W(\{y\} \mid x)} \in \mathbb{R}^Y$ associated to input symbol $x \in X$ of a
channel `W : ProbabilityTheory.Kernel X Y`. -/
noncomputable def channelSqrtPMFVector {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (W : ProbabilityTheory.Kernel X Y) (x : X) : Y → ℝ :=
  fun y ↦ Real.sqrt ((W x).real {y})

/-- Definitional unfolding of `channelSqrtPMFVector`. -/
theorem channelSqrtPMFVector_def {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (W : ProbabilityTheory.Kernel X Y) (x : X) :
    channelSqrtPMFVector W x = fun y ↦ Real.sqrt ((W x).real {y}) := by
  rfl

/-- Pointwise evaluation of `channelSqrtPMFVector`. -/
@[simp]
theorem channelSqrtPMFVector_apply {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (W : ProbabilityTheory.Kernel X Y) (x : X) (y : Y) :
    channelSqrtPMFVector W x y = Real.sqrt ((W x).real {y}) := by
  rfl

/-- The square-root (Hellinger) channel image
$\{y \mapsto \sqrt{W(\{y\} \mid x)} : x \in X\} \subseteq \mathbb{R}^Y$ of a channel
`W : ProbabilityTheory.Kernel X Y`. -/
noncomputable def channelSqrtImage {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (W : ProbabilityTheory.Kernel X Y) : Set (Y → ℝ) :=
  Set.range (channelSqrtPMFVector W)

/-- Definitional unfolding of `channelSqrtImage`. -/
theorem channelSqrtImage_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : ProbabilityTheory.Kernel X Y) :
    channelSqrtImage W = Set.range (channelSqrtPMFVector W) := by
  rfl

/-- Membership characterization for `channelSqrtImage`. -/
@[grind =]
theorem mem_channelSqrtImage_iff {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (W : ProbabilityTheory.Kernel X Y) (p : Y → ℝ) :
    p ∈ channelSqrtImage W ↔ ∃ x : X, channelSqrtPMFVector W x = p := by
  rfl

private lemma measureReal_singleton_le_one {Y : Type*} [MeasurableSpace Y]
    (μ : MeasureTheory.Measure Y) [MeasureTheory.IsProbabilityMeasure μ] (y : Y) :
    μ.real {y} ≤ 1 := by
  rw [MeasureTheory.measureReal_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top
    ((measure_mono (μ := μ) (Set.subset_univ {y})).trans_eq measure_univ)

/-- For any Markov kernel `W`, the channel image `channelImage W` is metrically bounded in
`Y → ℝ`. -/
theorem isBounded_channelImage {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel W] :
    Bornology.IsBounded (channelImage W) := by
  refine (Bornology.IsBounded.pi fun _ : Y ↦ Metric.isBounded_Icc (0 : ℝ) 1).subset ?_
  rintro _ ⟨x, rfl⟩ y _
  exact ⟨MeasureTheory.measureReal_nonneg, measureReal_singleton_le_one (W x) y⟩

/-- For any Markov kernel `W`, the square-root channel image `channelSqrtImage W` is metrically
bounded in `Y → ℝ`. -/
theorem isBounded_channelSqrtImage {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (W : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel W] :
    Bornology.IsBounded (channelSqrtImage W) := by
  refine (Bornology.IsBounded.pi fun _ : Y ↦ Metric.isBounded_Icc (0 : ℝ) 1).subset ?_
  rintro _ ⟨x, rfl⟩ y _
  exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (measureReal_singleton_le_one (W x) y)⟩

/-- If a channel `W` has a finite channel image `channelImage W`, then its upper box-counting
dimension in `Y → ℝ` is `0`. -/
theorem upperBoxDim_channelImage_eq_zero_of_finite {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    [MeasurableSpace Y] {W : ProbabilityTheory.Kernel X Y} (hfin : (channelImage W).Finite) :
    Metric.upperBoxDim (channelImage W) = 0 :=
  hfin.upperBoxDim_eq_zero

/-- If a channel `W` has a finite square-root channel image `channelSqrtImage W`, then its upper
box-counting dimension in `Y → ℝ` is `0`. -/
theorem upperBoxDim_channelSqrtImage_eq_zero_of_finite {X Y : Type*} [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] {W : ProbabilityTheory.Kernel X Y}
    (hfin : (channelSqrtImage W).Finite) :
    Metric.upperBoxDim (channelSqrtImage W) = 0 :=
  hfin.upperBoxDim_eq_zero

private lemma upperBoxDim_image_le_of_lipschitzOnWith {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {K : ℝ≥0} {f : E → F} {A : Set E}
    (hf : LipschitzOnWith K f A) (hfA : Bornology.IsBounded (f '' A)) :
    Metric.upperBoxDim (f '' A) ≤ Metric.upperBoxDim A := by
  let L : ℝ≥0 := max K 1
  have hL_one : (1 : ℝ≥0) ≤ L := le_max_right K 1
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_one
  have hfL : LipschitzOnWith L f A :=
    fun x hx y hy ↦ (hf hx hy).trans
      (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (le_max_left K 1)) zero_le)
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  refine Metric.upperBoxDim_le_of_hasBoxScaling (C := C * L ^ (s : ℝ))
    ⟨hfA, fun ε hε0 hε1 ↦ ?_⟩
  let ε' : ℝ≥0 := ε / L
  have hε'_pos : 0 < ε' := div_pos hε0 hL_pos
  have hε'_le : ε' ≤ 1 := (div_le_self zero_le hL_one).trans hε1
  have hε_eq : ε = L * ε' := by
    dsimp [ε']
    ext
    have hL_ne : (L : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hL_pos).ne'
    push_cast
    field_simp [hL_ne]
  have hcov : Metric.coveringNumber ε (f '' A) ≤ Metric.coveringNumber ε' A := by
    rw [hε_eq]
    exact Metric.coveringNumber_image_le_of_lipschitzOnWith hfL
  have hscale : C * ε'⁻¹ ^ (s : ℝ) = (C * L ^ (s : ℝ)) * ε⁻¹ ^ (s : ℝ) := by
    dsimp [ε']
    rw [inv_div, div_eq_mul_inv, NNReal.mul_rpow, ← mul_assoc]
  exact (ENat.toENNReal_mono hcov).trans
    ((hC.2 hε'_pos hε'_le).trans_eq (congrArg ENNReal.ofNNReal hscale))

/-- On the interior of the probability simplex (where `(W x).real {y} ≥ c > 0` uniformly in `x`
and `y`), the square-root map is Lipschitz on `channelImage W`, so
`upperBoxDim (channelSqrtImage W) ≤ upperBoxDim (channelImage W)`. -/
theorem upperBoxDim_channelSqrtImage_le_of_uniform_pos {X Y : Type*} [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] (W : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel W]
    {c : ℝ} (hc : 0 < c) (hpos : ∀ (x : X) (y : Y), c ≤ (W x).real {y}) :
    Metric.upperBoxDim (channelSqrtImage W) ≤ Metric.upperBoxDim (channelImage W) := by
  let K : ℝ≥0 := ⟨(2 * Real.sqrt c)⁻¹, by positivity⟩
  let Φ : (Y → ℝ) → (Y → ℝ) := fun p y ↦ Real.sqrt (p y)
  have himg : Φ '' channelImage W = channelSqrtImage W := by
    ext q
    simp only [Set.mem_image, mem_channelImage_iff, mem_channelSqrtImage_iff]
    constructor
    · rintro ⟨p, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨channelPMFVector W x, ⟨x, rfl⟩, rfl⟩
  have hlip : LipschitzOnWith K Φ (channelImage W) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
    rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩
    rw [dist_pi_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)]
    intro y
    have h1 : c ≤ (W x₁).real {y} := hpos x₁ y
    have h2 : c ≤ (W x₂).real {y} := hpos x₂ y
    have hs1 : Real.sqrt c ≤ Real.sqrt ((W x₁).real {y}) := Real.sqrt_le_sqrt h1
    have hs2 : Real.sqrt c ≤ Real.sqrt ((W x₂).real {y}) := Real.sqrt_le_sqrt h2
    have hsum_pos : 0 < Real.sqrt ((W x₁).real {y}) + Real.sqrt ((W x₂).real {y}) := by
      linarith [Real.sqrt_pos.mpr hc]
    have hdiff :
        |Real.sqrt ((W x₁).real {y}) - Real.sqrt ((W x₂).real {y})| *
          (Real.sqrt ((W x₁).real {y}) + Real.sqrt ((W x₂).real {y})) =
        |(W x₁).real {y} - (W x₂).real {y}| := by
      rw [← abs_of_pos hsum_pos, ← abs_mul]
      congr 1
      nlinarith [Real.sq_sqrt (hc.le.trans h1), Real.sq_sqrt (hc.le.trans h2)]
    have hcoord :
        |(W x₁).real {y} - (W x₂).real {y}| ≤
          dist (channelPMFVector W x₁) (channelPMFVector W x₂) := by
      simpa [Real.dist_eq] using
        dist_le_pi_dist (channelPMFVector W x₁) (channelPMFVector W x₂) y
    have h2c : 2 * Real.sqrt c ≤ Real.sqrt ((W x₁).real {y}) + Real.sqrt ((W x₂).real {y}) := by
      linarith
    rw [Real.dist_eq]
    change |Real.sqrt ((W x₁).real {y}) - Real.sqrt ((W x₂).real {y})| ≤
      (2 * Real.sqrt c)⁻¹ * dist (channelPMFVector W x₁) (channelPMFVector W x₂)
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc |Real.sqrt ((W x₁).real {y}) - Real.sqrt ((W x₂).real {y})| * (2 * Real.sqrt c)
        ≤ |Real.sqrt ((W x₁).real {y}) - Real.sqrt ((W x₂).real {y})| *
            (Real.sqrt ((W x₁).real {y}) + Real.sqrt ((W x₂).real {y})) :=
          mul_le_mul_of_nonneg_left h2c (abs_nonneg _)
      _ = |(W x₁).real {y} - (W x₂).real {y}| := hdiff
      _ ≤ dist (channelPMFVector W x₁) (channelPMFVector W x₂) := hcoord
  rw [← himg]
  exact upperBoxDim_image_le_of_lipschitzOnWith hlip (himg ▸ isBounded_channelSqrtImage W)

private lemma upperBoxDim_Icc {a b : ℝ} (hab : a < b) :
    Metric.upperBoxDim (Set.Icc a b) = 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let c : ℝ≥0 := ⟨b - a, hba.le⟩
  have hc_pos : 0 < c := by exact_mod_cast hba
  let g : ℝ → ℝ := fun t ↦ a + (b - a) * t
  have hg_img : g '' Set.Icc (0 : ℝ) 1 = Set.Icc a b := by
    ext y
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hya, hyb⟩
      refine ⟨(y - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hya) hba.le,
        (div_le_one hba).mpr (by linarith)⟩, ?_⟩
      dsimp [g]
      field_simp [hba.ne']
      ring
  have hg_bilip : BiLipschitzOnWith c⁻¹ c g (Set.Icc (0 : ℝ) 1) := by
    refine biLipschitzOnWith_iff_dist.mpr fun t₁ _ t₂ _ ↦ ?_
    have hdist : dist (g t₁) (g t₂) = (c : ℝ) * dist t₁ t₂ := by
      rw [Real.dist_eq, Real.dist_eq]
      change |(a + (b - a) * t₁) - (a + (b - a) * t₂)| = (b - a) * |t₁ - t₂|
      rw [show a + (b - a) * t₁ - (a + (b - a) * t₂) = (b - a) * (t₁ - t₂) by ring,
        abs_mul, abs_of_pos hba]
    refine ⟨?_, ?_⟩
    · rw [NNReal.coe_inv, hdist, inv_mul_cancel_left₀ (NNReal.coe_pos.mpr hc_pos).ne']
    · exact hdist.le
  rw [← hg_img, hg_bilip.upperBoxDim_image, Metric.upperBoxDim_Icc_zero_one]

private lemma isometry_bernoulliPMF :
    Isometry (fun p : ℝ ↦ (fun y : Fin 2 ↦ if y = 0 then 1 - p else p)) := by
  refine isometry_iff_dist_eq.mpr fun p q ↦ le_antisymm ?_ ?_
  · rw [dist_pi_le_iff dist_nonneg]
    intro y
    fin_cases y
    · rw [Real.dist_eq, Real.dist_eq]
      change |(1 - p) - (1 - q)| ≤ |p - q|
      rw [show (1 - p) - (1 - q) = -(p - q) by ring, abs_neg]
    · rw [Real.dist_eq, Real.dist_eq]
      rfl
  · exact dist_le_pi_dist (fun y : Fin 2 ↦ if y = 0 then 1 - p else p)
      (fun y : Fin 2 ↦ if y = 0 then 1 - q else q) (1 : Fin 2)

/-- For any $0 \le a < b \le 1$, the channel image of the restricted Bernoulli kernel
`bernoulliRestrictedKernel a b` has upper box-counting dimension `1`. -/
theorem upperBoxDim_channelImage_bernoulliRestricted {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) :
    Metric.upperBoxDim (channelImage (bernoulliRestrictedKernel a b)) = 1 := by
  let f : ℝ → (Fin 2 → ℝ) := fun p y ↦ if y = 0 then 1 - p else p
  have himg : channelImage (bernoulliRestrictedKernel a b) = f '' Set.Icc a b := by
    ext q
    simp only [mem_channelImage_iff, Set.mem_image]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x.1, x.2, ?_⟩
      ext y
      fin_cases y
      · simp [f, channelPMFVector_apply, bernoulliRestrictedKernel_apply,
          bernoulliMeasure_real_singleton_zero (x.2.2.trans hb)]
      · simp [f, channelPMFVector_apply, bernoulliRestrictedKernel_apply,
          bernoulliMeasure_real_singleton_one (ha.trans x.2.1)]
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨p, hp⟩, ?_⟩
      ext y
      fin_cases y
      · simp [f, channelPMFVector_apply, bernoulliRestrictedKernel_apply,
          bernoulliMeasure_real_singleton_zero (hp.2.trans hb)]
      · simp [f, channelPMFVector_apply, bernoulliRestrictedKernel_apply,
          bernoulliMeasure_real_singleton_one (ha.trans hp.1)]
  rw [himg, isometry_bernoulliPMF.biLipschitzOnWith.upperBoxDim_image, upperBoxDim_Icc hab]

/-- The channel image of the full Bernoulli kernel `bernoulliKernel` has upper box-counting
dimension `1`. -/
theorem upperBoxDim_channelImage_bernoulli :
    Metric.upperBoxDim (channelImage bernoulliKernel) = 1 := by
  rw [bernoulliKernel_def]
  exact upperBoxDim_channelImage_bernoulliRestricted le_rfl zero_lt_one le_rfl

private lemma biLipschitzOnWith_cos_sin_Icc :
    BiLipschitzOnWith ⟨Real.pi, Real.pi_pos.le⟩ 1
      (fun θ : ℝ ↦ (fun y : Fin 2 ↦ if y = 0 then Real.cos θ else Real.sin θ))
      (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
  refine biLipschitzOnWith_iff_dist.mpr fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_
  let g : ℝ → (Fin 2 → ℝ) := fun θ y ↦ if y = 0 then Real.cos θ else Real.sin θ
  have hup : dist (g θ₁) (g θ₂) ≤ (1 : ℝ≥0) * dist θ₁ θ₂ := by
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro y
    fin_cases y
    · simpa [g, Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul θ₁ θ₂
    · simpa [g, Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul θ₁ θ₂
  refine ⟨?_, hup⟩
  have hcos_le : |Real.cos θ₁ - Real.cos θ₂| ≤ dist (g θ₁) (g θ₂) := by
    simpa [g, Real.dist_eq] using dist_le_pi_dist (g θ₁) (g θ₂) (0 : Fin 2)
  have hsin_le : |Real.sin θ₁ - Real.sin θ₂| ≤ dist (g θ₁) (g θ₂) := by
    simpa [g, Real.dist_eq] using dist_le_pi_dist (g θ₁) (g θ₂) (1 : Fin 2)
  have htrig :
      (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 =
        4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
    let m : ℝ := (θ₁ + θ₂) / 2
    let δ : ℝ := (θ₁ - θ₂) / 2
    have h1 : θ₁ = m + δ := by dsimp [m, δ]; ring
    have h2 : θ₂ = m - δ := by dsimp [m, δ]; ring
    conv_lhs => rw [h1, h2, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
    have hpyth := Real.sin_sq_add_cos_sq m
    calc ((Real.cos m * Real.cos δ - Real.sin m * Real.sin δ) -
            (Real.cos m * Real.cos δ + Real.sin m * Real.sin δ)) ^ 2 +
          ((Real.sin m * Real.cos δ + Real.cos m * Real.sin δ) -
            (Real.sin m * Real.cos δ - Real.cos m * Real.sin δ)) ^ 2
        = 4 * (Real.sin m ^ 2 + Real.cos m ^ 2) * Real.sin δ ^ 2 := by ring
      _ = 4 * Real.sin δ ^ 2 := by rw [hpyth, mul_one]
  have hhalf_abs : |(θ₁ - θ₂) / 2| ≤ Real.pi / 2 := by
    rw [abs_le]
    constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2, Real.pi_pos]
  have hjordan : (1 / Real.pi) * |θ₁ - θ₂| ≤ |Real.sin ((θ₁ - θ₂) / 2)| := by
    have h := Real.mul_abs_le_abs_sin hhalf_abs
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h
    convert h using 1
    ring
  have hsq_low : ((1 / Real.pi) * |θ₁ - θ₂|) ^ 2 ≤ dist (g θ₁) (g θ₂) ^ 2 := by
    have h1 : ((1 / Real.pi) * |θ₁ - θ₂|) ^ 2 ≤ Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      rw [← sq_abs (Real.sin _)]
      exact pow_le_pow_left₀ (by positivity) hjordan 2
    have h2 : 4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 ≤ 2 * dist (g θ₁) (g θ₂) ^ 2 := by
      have hc : (Real.cos θ₁ - Real.cos θ₂) ^ 2 ≤ dist (g θ₁) (g θ₂) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hcos_le 2
      have hs : (Real.sin θ₁ - Real.sin θ₂) ^ 2 ≤ dist (g θ₁) (g θ₂) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      linarith
    nlinarith [sq_nonneg (Real.sin ((θ₁ - θ₂) / 2))]
  have : 0 ≤ (1 / Real.pi) * |θ₁ - θ₂| := by positivity
  have habs_le : (1 / Real.pi) * |θ₁ - θ₂| ≤ dist (g θ₁) (g θ₂) := by
    nlinarith [dist_nonneg (x := g θ₁) (y := g θ₂)]
  change |θ₁ - θ₂| ≤ Real.pi * dist (g θ₁) (g θ₂)
  rw [one_div, inv_mul_eq_div, div_le_iff₀ Real.pi_pos] at habs_le
  linarith

/-- For any $0 \le a < b \le 1$, the square-root channel image of the restricted Bernoulli kernel
`bernoulliRestrictedKernel a b` has upper box-counting dimension `1`. -/
theorem upperBoxDim_channelSqrtImage_bernoulliRestricted {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) :
    Metric.upperBoxDim (channelSqrtImage (bernoulliRestrictedKernel a b)) = 1 := by
  let θa : ℝ := Real.arcsin (Real.sqrt a)
  let θb : ℝ := Real.arcsin (Real.sqrt b)
  have hθa_nonneg : 0 ≤ θa := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg a)
  have hθb_le : θb ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two (Real.sqrt b)
  have hθ_lt : θa < θb := by
    refine Real.arcsin_lt_arcsin ?_ (Real.sqrt_lt_sqrt ha hab) ?_
    · linarith [Real.sqrt_nonneg a]
    · exact Real.sqrt_le_one.mpr hb
  let g : ℝ → (Fin 2 → ℝ) := fun θ y ↦ if y = 0 then Real.cos θ else Real.sin θ
  have himg : channelSqrtImage (bernoulliRestrictedKernel a b) = g '' Set.Icc θa θb := by
    ext q
    simp only [mem_channelSqrtImage_iff, Set.mem_image]
    constructor
    · rintro ⟨x, rfl⟩
      have hx0 : 0 ≤ x.1 := ha.trans x.2.1
      have hx1 : x.1 ≤ 1 := x.2.2.trans hb
      refine ⟨Real.arcsin (Real.sqrt x.1),
        ⟨Real.arcsin_le_arcsin (Real.sqrt_le_sqrt x.2.1),
         Real.arcsin_le_arcsin (Real.sqrt_le_sqrt x.2.2)⟩, ?_⟩
      ext y
      fin_cases y
      · simp [g, channelSqrtPMFVector_apply, bernoulliRestrictedKernel_apply,
          bernoulliMeasure_real_singleton_zero hx1, Real.cos_arcsin, Real.sq_sqrt hx0]
      · simp [g, channelSqrtPMFVector_apply, bernoulliRestrictedKernel_apply,
          bernoulliMeasure_real_singleton_one hx0,
          Real.sin_arcsin (by linarith [Real.sqrt_nonneg x.1]) (Real.sqrt_le_one.mpr hx1)]
    · rintro ⟨θ, hθ, rfl⟩
      have hθ0 : 0 ≤ θ := hθa_nonneg.trans hθ.1
      have hθpi : θ ≤ Real.pi / 2 := hθ.2.trans hθb_le
      have hsin_nonneg : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
      have hcos_nonneg : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθpi⟩
      have hsin_ge_a : a ≤ Real.sin θ ^ 2 := by
        have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos]) hθpi hθ.1
        rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg a])
          (Real.sqrt_le_one.mpr (hab.le.trans hb))] at h1
        calc a = Real.sqrt a ^ 2 := (Real.sq_sqrt ha).symm
          _ ≤ Real.sin θ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg a) h1 2
      have hsin_le_b : Real.sin θ ^ 2 ≤ b := by
        have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos]) hθb_le hθ.2
        rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg b]) (Real.sqrt_le_one.mpr hb)] at h1
        calc Real.sin θ ^ 2 ≤ Real.sqrt b ^ 2 := pow_le_pow_left₀ hsin_nonneg h1 2
          _ = b := Real.sq_sqrt (ha.trans hab.le)
      have hsin_le_one : Real.sin θ ^ 2 ≤ 1 := hsin_le_b.trans hb
      refine ⟨⟨Real.sin θ ^ 2, hsin_ge_a, hsin_le_b⟩, ?_⟩
      ext y
      fin_cases y
      · have hpyth : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq θ]
        simp [g, channelSqrtPMFVector_apply, bernoulliRestrictedKernel_apply,
          bernoulliMeasure_real_singleton_zero hsin_le_one, hpyth, Real.sqrt_sq hcos_nonneg]
      · simp [g, channelSqrtPMFVector_apply, bernoulliRestrictedKernel_apply,
          bernoulliMeasure_real_singleton_one (sq_nonneg _), Real.sqrt_sq hsin_nonneg]
  have hsub : Set.Icc θa θb ⊆ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    Set.Icc_subset_Icc hθa_nonneg hθb_le
  rw [himg, (biLipschitzOnWith_cos_sin_Icc.mono hsub).upperBoxDim_image, upperBoxDim_Icc hθ_lt]

/-- The square-root channel image of the full Bernoulli kernel `bernoulliKernel` has upper
box-counting dimension `1`. -/
theorem upperBoxDim_channelSqrtImage_bernoulli :
    Metric.upperBoxDim (channelSqrtImage bernoulliKernel) = 1 := by
  rw [bernoulliKernel_def]
  exact upperBoxDim_channelSqrtImage_bernoulliRestricted le_rfl zero_lt_one le_rfl

end ChannelImage

/-! ### Hellinger-Affinity Covering and Minkowski-Dimension Capacity Converse -/

section MinkowskiConverse

private lemma hellingerAffinity_eq_sum_mul_sqrt {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ ν : MeasureTheory.Measure Y)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] :
    hellingerAffinity μ ν = ∑ y : Y, Real.sqrt (μ.real {y}) * Real.sqrt (ν.real {y}) := by
  apply (ENNReal.ofReal_eq_ofReal_iff (hellingerAffinity_nonneg μ ν)
    (Finset.sum_nonneg fun y _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [← ehellingerAffinity_eq_ofReal_hellingerAffinity, ehellingerAffinity_def,
    hellingerIntegral_fintype μ (by norm_num) (by norm_num),
    ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  have hμy : μ {y} = ENNReal.ofReal (μ.real {y}) :=
    (ENNReal.ofReal_toReal (measure_ne_top μ {y})).symm
  have hνy : ν {y} = ENNReal.ofReal (ν.real {y}) :=
    (ENNReal.ofReal_toReal (measure_ne_top ν {y})).symm
  rw [h12, hμy, hνy,
    ENNReal.ofReal_rpow_of_nonneg MeasureTheory.measureReal_nonneg (by positivity),
    ENNReal.ofReal_rpow_of_nonneg MeasureTheory.measureReal_nonneg (by positivity),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

private lemma sum_measureReal_singleton_univ {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ : MeasureTheory.Measure Y)
    [MeasureTheory.IsProbabilityMeasure μ] :
    ∑ y : Y, μ.real {y} = 1 := by
  have huniv : (⋃ y ∈ (Finset.univ : Finset Y), ({y} : Set Y)) = Set.univ := by
    ext y
    simp
  have hdisj :
      (↑(Finset.univ : Finset Y) : Set Y).PairwiseDisjoint (fun y : Y ↦ ({y} : Set Y)) :=
    fun x _ y _ hxy ↦ disjoint_singleton.mpr hxy
  have hsum : ∑ y : Y, μ {y} = 1 := by
    rw [← measure_biUnion_finset hdisj (fun y _ ↦ measurableSet_singleton y), huniv, measure_univ]
  simp_rw [MeasureTheory.measureReal_def]
  rw [← ENNReal.toReal_sum fun y _ ↦ measure_ne_top μ {y}, hsum, ENNReal.toReal_one]

/-- Quadratic Hellinger-affinity distortion bound in terms of the supremum distance between
square-root probability mass vectors:
$1 - H_{1/2}(W(\cdot \mid x) \Vert W(\cdot \mid x')) \le \frac{|Y|}{2}
\|\sqrt{W(\cdot \mid x)} - \sqrt{W(\cdot \mid x')}\|_\infty^2$. -/
theorem one_sub_hellingerAffinity_le_card_mul_dist_sq {X Y : Type*} [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (W : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel W] (x x' : X) :
    1 - hellingerAffinity (W x) (W x') ≤
      ((Fintype.card Y : ℝ) / 2) *
        dist (channelSqrtPMFVector W x) (channelSqrtPMFVector W x') ^ 2 := by
  have hsx : ∑ y : Y, (W x).real {y} = 1 := sum_measureReal_singleton_univ (W x)
  have hsx' : ∑ y : Y, (W x').real {y} = 1 := sum_measureReal_singleton_univ (W x')
  have haff := hellingerAffinity_eq_sum_mul_sqrt (W x) (W x')
  have hsum_sq :
      ∑ y : Y, (Real.sqrt ((W x).real {y}) - Real.sqrt ((W x').real {y})) ^ 2 =
        2 - 2 * hellingerAffinity (W x) (W x') := by
    rw [haff, Finset.mul_sum]
    have h1 :
        ∑ y : Y, (Real.sqrt ((W x).real {y}) - Real.sqrt ((W x').real {y})) ^ 2 =
          (∑ y : Y, (W x).real {y}) + (∑ y : Y, (W x').real {y}) -
            ∑ y : Y, 2 * (Real.sqrt ((W x).real {y}) * Real.sqrt ((W x').real {y})) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hx0 : 0 ≤ (W x).real {y} := MeasureTheory.measureReal_nonneg
      have hx'0 : 0 ≤ (W x').real {y} := MeasureTheory.measureReal_nonneg
      nlinarith [Real.sq_sqrt hx0, Real.sq_sqrt hx'0]
    rw [h1, hsx, hsx']
    ring
  have hterm :
      ∑ y : Y, (Real.sqrt ((W x).real {y}) - Real.sqrt ((W x').real {y})) ^ 2 ≤
        (Fintype.card Y : ℝ) * dist (channelSqrtPMFVector W x) (channelSqrtPMFVector W x') ^ 2 := by
    calc ∑ y : Y, (Real.sqrt ((W x).real {y}) - Real.sqrt ((W x').real {y})) ^ 2
        ≤ ∑ _y : Y, dist (channelSqrtPMFVector W x) (channelSqrtPMFVector W x') ^ 2 := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          rw [← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          simpa [Real.dist_eq] using
            dist_le_pi_dist (channelSqrtPMFVector W x) (channelSqrtPMFVector W x') y
      _ = (Fintype.card Y : ℝ) *
            dist (channelSqrtPMFVector W x) (channelSqrtPMFVector W x') ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Finite-cover Hellinger-affinity partition extraction: if `channelSqrtImage W` satisfies
`(C, s)`-box scaling and `0 < ε ≤ 1`, then `X` admits a finite partition `β : X → Fin M` with
$1 \le M \le C \varepsilon^{-s}$ such that any two inputs in the same cell satisfy
$H_{1/2}(W(\cdot \mid x) \Vert W(\cdot \mid x')) \ge 1 - 2 |Y| \varepsilon^2$. -/
theorem exists_hellingerAffinity_partition_of_hasBoxScaling {X Y : Type*} [MeasurableSpace X]
    [Nonempty X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (W : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel W]
    {C s ε : ℝ≥0} (hCs : Metric.HasBoxScaling C s (channelSqrtImage W))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (M : ℕ) (β : X → Fin M),
      1 ≤ M ∧
      (M : ℝ) ≤ (C : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ) ∧
      ∀ x x' : X, β x = β x' →
        1 - 2 * (Fintype.card Y : ℝ) * (ε : ℝ) ^ 2 ≤ hellingerAffinity (W x) (W x') := by
  classical
  have hcov_le : (Metric.coveringNumber ε (channelSqrtImage W) : ℝ≥0∞) ≤
      ↑(C * ε⁻¹ ^ (s : ℝ)) := hCs.2 hε0 hε1
  have hcov_ne_top : Metric.coveringNumber ε (channelSqrtImage W) ≠ ⊤ := by
    intro htop
    simp [htop, ENNReal.mul_eq_top] at hcov_le
  let D : Finset (Y → ℝ) :=
    (Metric.finite_minimalCover (ε := ε) (A := channelSqrtImage W)).toFinset
  have hD_cov : Metric.IsCover ε (channelSqrtImage W) (D : Set (Y → ℝ)) := by
    simpa [D] using Metric.isCover_minimalCover hcov_ne_top
  have hx₀ : X := Classical.arbitrary X
  have hD_ne : D.Nonempty := by
    obtain ⟨c, hcD, _⟩ := hD_cov ⟨hx₀, rfl⟩
    exact ⟨c, hcD⟩
  have hD_card_le : (D.card : ℝ) ≤ (C : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ) := by
    have henc : (D.card : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) := by
      have h1 : (D : Set (Y → ℝ)).encard = Metric.coveringNumber ε (channelSqrtImage W) := by
        simpa [D] using Metric.encard_minimalCover hcov_ne_top
      have h2 : ((D : Set (Y → ℝ)).encard : ℝ≥0∞) = (D.card : ℝ≥0∞) := by
        rw [Set.encard_coe_eq_coe_finsetCard]
        norm_cast
      rw [← h2, h1]
      exact hcov_le
    exact_mod_cast henc
  have hchoose : ∀ x : X, ∃ c : D, dist (channelSqrtPMFVector W x) c.1 ≤ (ε : ℝ) := fun x ↦ by
    obtain ⟨c, hcD, hcdist⟩ := hD_cov ⟨x, rfl⟩
    refine ⟨⟨c, hcD⟩, ?_⟩
    simp only [Set.mem_ofPred_eq, edist_dist, ← ENNReal.ofReal_coe_nnreal] at hcdist
    change dist (channelSqrtPMFVector W x) c ≤ (ε : ℝ)
    exact (ENNReal.ofReal_le_ofReal_iff ε.coe_nonneg).mp hcdist
  let β : X → Fin D.card := fun x ↦ D.equivFin (Classical.choose (hchoose x))
  refine ⟨D.card, β, hD_ne.card_pos, hD_card_le, fun x x' hβ ↦ ?_⟩
  have hceq : Classical.choose (hchoose x) = Classical.choose (hchoose x') :=
    D.equivFin.injective hβ
  have hx_dist : dist (channelSqrtPMFVector W x) (Classical.choose (hchoose x)).1 ≤ (ε : ℝ) :=
    Classical.choose_spec (hchoose x)
  have hx'_dist :
      dist (channelSqrtPMFVector W x') (Classical.choose (hchoose x)).1 ≤ (ε : ℝ) := by
    have hspec := Classical.choose_spec (hchoose x')
    rwa [← hceq] at hspec
  have hdist_le : dist (channelSqrtPMFVector W x) (channelSqrtPMFVector W x') ≤ 2 * (ε : ℝ) := by
    calc dist (channelSqrtPMFVector W x) (channelSqrtPMFVector W x')
        ≤ dist (channelSqrtPMFVector W x) (Classical.choose (hchoose x)).1 +
            dist (Classical.choose (hchoose x)).1 (channelSqrtPMFVector W x') :=
          dist_triangle _ _ _
      _ = dist (channelSqrtPMFVector W x) (Classical.choose (hchoose x)).1 +
            dist (channelSqrtPMFVector W x') (Classical.choose (hchoose x)).1 := by
          rw [dist_comm (Classical.choose (hchoose x)).1]
      _ ≤ (ε : ℝ) + (ε : ℝ) := add_le_add hx_dist hx'_dist
      _ = 2 * (ε : ℝ) := (two_mul _).symm
  have hdist_sq :
      dist (channelSqrtPMFVector W x) (channelSqrtPMFVector W x') ^ 2 ≤ (2 * (ε : ℝ)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hdist_le 2
  have hbound := one_sub_hellingerAffinity_le_card_mul_dist_sq W x x'
  have hcard_nn : (0 : ℝ) ≤ (Fintype.card Y : ℝ) / 2 := by positivity
  calc 1 - 2 * (Fintype.card Y : ℝ) * (ε : ℝ) ^ 2
      = 1 - ((Fintype.card Y : ℝ) / 2) * (2 * (ε : ℝ)) ^ 2 := by ring
    _ ≤ 1 - ((Fintype.card Y : ℝ) / 2) *
          dist (channelSqrtPMFVector W x) (channelSqrtPMFVector W x') ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hdist_sq hcard_nn]
    _ ≤ hellingerAffinity (W x) (W x') := by linarith

private lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1 : 1 ≤ (1 - u) * (2 * u + 1) := by nlinarith
  have h2 : (1 - u) * (2 * u + 1) ≤ (1 - u) * Real.exp (2 * u) :=
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * u)) (by linarith)
  have h3 : 1 ≤ (1 - u) * Real.exp (2 * u) := h1.trans h2
  calc Real.exp (-2 * u)
      ≤ ((1 - u) * Real.exp (2 * u)) * Real.exp (-2 * u) :=
        le_mul_of_one_le_left (Real.exp_nonneg _) h3
    _ = (1 - u) * Real.exp (2 * u + (-2 * u)) := by rw [mul_assoc, ← Real.exp_add]
    _ = 1 - u := by rw [show 2 * u + (-2 * u) = 0 by ring, Real.exp_zero, mul_one]

/-- **Minkowski-Dimension Deterministic Identification Capacity Converse**
(Colomer–Deppe–Boche–Winter 2025): let $(X, \mathcal{F}_X)$ and $(Y, \mathcal{F}_Y)$ be measurable
spaces with $Y$ finite and all singletons in $Y$ measurable, and let $W : X \to \mathcal{P}(Y)$ be
a Markov kernel whose square-root (Hellinger) channel image
$\sqrt{W}(X) = \{y \mapsto \sqrt{W(\{y\} \mid x)} : x \in X\} \subseteq \mathbb{R}^Y$ satisfies
$\overline{\dim}_{\mathrm{B}}(\sqrt{W}(X)) \le d$ for some $d \ge 0$. Then every achievable
linearithmic deterministic identification rate $\dot{R}$ for $W$ satisfies $\dot{R} \le d / 2$. -/
theorem isAchievableLinearithmicDIRate_le_half_of_upperBoxDim_sqrt_le
    {X Y : Type*} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y]
    (W : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel W]
    {d : ℝ} (hd : 0 ≤ d)
    (hdim : Metric.upperBoxDim (channelSqrtImage W) ≤ ENNReal.ofReal d)
    {R : ℝ} (hR : IsAchievableLinearithmicDIRate W R) :
    R ≤ d / 2 := by
  obtain ⟨N, lam₁, lam₂, C_code, hN, hlam₁, hlam₂, hC, hlim₁, hlim₂, hlimR⟩ :=
    (isAchievableLinearithmicDIRate_iff _ _).mp hR
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hN
  let x₀ : X := (C_code (n₀ + 1)).codeword
    ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (hn₀ (n₀ + 1) (Nat.le_succ n₀))⟩
    ⟨0, Nat.zero_lt_succ n₀⟩
  let _ : Nonempty X := ⟨x₀⟩
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hd_lt : Metric.upperBoxDim (channelSqrtImage W) < ENNReal.ofReal (d + δ) :=
    hdim.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith))
  obtain ⟨s, hs_lt, C_box, hCs⟩ := Metric.exists_hasBoxScaling_of_upperBoxDim_lt hd_lt
  have hs_real_lt : (s : ℝ) < d + δ := by
    have h1 : ENNReal.ofReal (s : ℝ) < ENNReal.ofReal (d + δ) := by simpa using hs_lt
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp h1
  let C' : ℝ≥0 := max 1 C_box
  have : (1 : ℝ) ≤ (C' : ℝ) := by exact_mod_cast le_max_left 1 C_box
  have hC's : Metric.HasBoxScaling C' s (channelSqrtImage W) :=
    hCs.mono_const (le_max_right 1 C_box)
  let K : ℕ := max 1 (Fintype.card Y)
  have hK1 : 1 ≤ K := le_max_left 1 _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hK1
  let c : ℝ := 1 / Real.sqrt (4 * (K : ℝ))
  have hc_pos : 0 < c := by positivity
  have hc_le1 : c ≤ 1 := by
    dsimp [c]
    rw [div_le_one (by positivity)]
    have hK_real1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have h4 : (1 : ℝ) ≤ 4 * (K : ℝ) := by linarith
    simpa using Real.sqrt_le_sqrt h4
  have hsum_lim : Filter.Tendsto (fun n ↦ lam₁ n + lam₂ n) Filter.atTop (nhds 0) := by
    simpa using hlim₁.add hlim₂
  have hsep_ev : ∀ᶠ n : ℕ in Filter.atTop,
      1 < (1 - lam₁ n - lam₂ n) ^ 2 + Real.exp (-2) ∧ lam₁ n + lam₂ n ≤ 1 := by
    have hev1 : ∀ᶠ n : ℕ in Filter.atTop,
        1 - Real.exp (-2) / 2 < (1 - lam₁ n - lam₂ n) ^ 2 := by
      have hsq_lim : Filter.Tendsto (fun n ↦ (1 - lam₁ n - lam₂ n) ^ 2)
          Filter.atTop (nhds 1) := by
        have : Filter.Tendsto (fun n ↦ (1 - (lam₁ n + lam₂ n)) ^ 2)
            Filter.atTop (nhds ((1 - 0) ^ 2)) :=
          (tendsto_const_nhds.sub hsum_lim).pow 2
        simpa [sub_sub] using this
      exact hsq_lim.eventually (Ioi_mem_nhds (by linarith [Real.exp_pos (-2)]))
    filter_upwards [hev1, hsum_lim.eventually (Iio_mem_nhds zero_lt_one)] with n hn1 hn2
    have hexp2 : 0 < Real.exp (-2) := Real.exp_pos (-2)
    exact ⟨by linarith, hn2.le⟩
  have hlog_top : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hconst_lim :
      Filter.Tendsto (fun n : ℕ ↦ (Real.log (C' : ℝ) - (s : ℝ) * Real.log c) / Real.log (n : ℝ))
        Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hrhs_lim :
      Filter.Tendsto
        (fun n : ℕ ↦ (Real.log (C' : ℝ) - (s : ℝ) * Real.log c) / Real.log (n : ℝ) + (s : ℝ) / 2)
        Filter.atTop (nhds ((s : ℝ) / 2)) := by
    simpa using hconst_lim.add tendsto_const_nhds
  have hR_le_s : R ≤ (s : ℝ) / 2 := by
    refine le_of_tendsto_of_tendsto hlimR hrhs_lim ?_
    filter_upwards [hN, hsep_ev, eventually_ge_atTop 2] with n hNn ⟨hsep_n, hsum_n⟩ hn2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hn2
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by simpa using Real.sqrt_le_sqrt hn1
    let ε_n : ℝ≥0 := ⟨c / Real.sqrt (n : ℝ), by positivity⟩
    have hε_pos : 0 < ε_n := by
      change 0 < c / Real.sqrt (n : ℝ)
      positivity
    have hε_le1 : ε_n ≤ 1 := by
      change c / Real.sqrt (n : ℝ) ≤ 1
      rw [div_le_one (by positivity)]
      exact hc_le1.trans hsqrt_ge1
    obtain ⟨M_n, β_n, hM_pos, hM_le, hβ_aff⟩ :=
      exists_hellingerAffinity_partition_of_hasBoxScaling W hC's hε_pos hε_le1
    let η_n : ℝ := Real.exp (-1 / (n : ℝ))
    have hη₀ : 0 < η_n := Real.exp_pos _
    have hη_pow : η_n ^ (2 * n) = Real.exp (-2) := by
      dsimp [η_n]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp [hn_pos.ne']
    have hβ_n : ∀ x x' : X, β_n x = β_n x' → η_n ≤ hellingerAffinity (W x) (W x') :=
      fun x x' hxx' ↦ by
        have h1 := hβ_aff x x' hxx'
        have hu_le : 2 * (Fintype.card Y : ℝ) * (ε_n : ℝ) ^ 2 ≤ 1 / (2 * (n : ℝ)) := by
          have hcard_le : (Fintype.card Y : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 1 _
          have hsq : (ε_n : ℝ) ^ 2 = 1 / (4 * (K : ℝ) * (n : ℝ)) := by
            change (c / Real.sqrt (n : ℝ)) ^ 2 = 1 / (4 * (K : ℝ) * (n : ℝ))
            dsimp [c]
            rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn_pos.le]
            ring
          rw [hsq]
          calc 2 * (Fintype.card Y : ℝ) * (1 / (4 * (K : ℝ) * (n : ℝ)))
              ≤ 2 * (K : ℝ) * (1 / (4 * (K : ℝ) * (n : ℝ))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_le zero_le_two)
                  (by positivity)
            _ = 1 / (2 * (n : ℝ)) := by field_simp [hK_pos.ne', hn_pos.ne']; ring
        have h2n_le : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) two_pos]
          linarith
        calc η_n
            = Real.exp (-2 * (1 / (2 * (n : ℝ)))) := by
              dsimp [η_n]; congr 1; field_simp [hn_pos.ne']
          _ ≤ 1 - 1 / (2 * (n : ℝ)) := exp_neg_two_mul_le_one_sub (by positivity) h2n_le
          _ ≤ 1 - 2 * (Fintype.card Y : ℝ) * (ε_n : ℝ) ^ 2 := by linarith
          _ ≤ hellingerAffinity (W x) (W x') := h1
    have hcard : N n ≤ M_n ^ n :=
      card_le_pow_of_hellingerAffinity_partition W (hC n) (hlam₁ n).le (hlam₂ n).le
        hsum_n hM_pos hη₀ β_n hβ_n (hη_pow ▸ hsep_n)
    have hNn_pos : (0 : ℝ) < N n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hNn
    have hM_real_pos : (0 : ℝ) < M_n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hM_pos
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hn2)
    have hε_inv_eq : (ε_n : ℝ)⁻¹ = c⁻¹ * Real.sqrt (n : ℝ) := by
      change (c / Real.sqrt (n : ℝ))⁻¹ = c⁻¹ * Real.sqrt (n : ℝ)
      rw [inv_div, div_eq_mul_inv, mul_comm]
    have hlogM :
        Real.log (M_n : ℝ) ≤
          Real.log (C' : ℝ) - (s : ℝ) * Real.log c + ((s : ℝ) / 2) * Real.log (n : ℝ) := by
      have h1 : Real.log (M_n : ℝ) ≤ Real.log ((C' : ℝ) * (ε_n : ℝ)⁻¹ ^ (s : ℝ)) :=
        Real.log_le_log hM_real_pos hM_le
      have hε_inv_pos : 0 < (ε_n : ℝ)⁻¹ := inv_pos.mpr hε_pos
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hε_inv_pos _).ne',
        Real.log_rpow hε_inv_pos, hε_inv_eq,
        Real.log_mul (inv_pos.mpr hc_pos).ne' (Real.sqrt_pos.mpr hn_pos).ne',
        Real.log_inv, Real.log_sqrt hn_pos.le] at h1
      linarith
    have hlogN : Real.log (N n : ℝ) ≤ (n : ℝ) * Real.log (M_n : ℝ) := by
      calc Real.log (N n : ℝ)
          ≤ Real.log ((M_n : ℝ) ^ n) := Real.log_le_log hNn_pos (by exact_mod_cast hcard)
        _ = (n : ℝ) * Real.log (M_n : ℝ) := Real.log_pow _ n
    rw [linearithmicDIRate_def, div_le_iff₀ (mul_pos hn_pos hlog_pos)]
    have hmul :
        (n : ℝ) * Real.log (M_n : ℝ) ≤
          ((Real.log (C' : ℝ) - (s : ℝ) * Real.log c) / Real.log (n : ℝ) + (s : ℝ) / 2) *
            ((n : ℝ) * Real.log (n : ℝ)) := by
      have hrew :
          ((Real.log (C' : ℝ) - (s : ℝ) * Real.log c) / Real.log (n : ℝ) + (s : ℝ) / 2) *
            ((n : ℝ) * Real.log (n : ℝ)) =
          (n : ℝ) * (Real.log (C' : ℝ) - (s : ℝ) * Real.log c +
            ((s : ℝ) / 2) * Real.log (n : ℝ)) := by
        field_simp [hlog_pos.ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hlogM hn_pos.le
    exact hlogN.trans hmul
  linarith

/-- Linearithmic DI capacity upper bound $\dot{C}_{\mathrm{DI}}(W) \le d / 2$ for any Markov
kernel $W$ into a finite measurable space $Y$ with $\overline{\dim}_{\mathrm{B}}(\sqrt{W}(X)) \le d$
($d \ge 0$). -/
theorem linearithmicDICapacity_le_half_of_upperBoxDim_sqrt_le
    {X Y : Type*} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y]
    (W : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel W]
    {d : ℝ} (hd : 0 ≤ d)
    (hdim : Metric.upperBoxDim (channelSqrtImage W) ≤ ENNReal.ofReal d) :
    linearithmicDICapacity W ≤ d / 2 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have hemp : { R : ℝ | IsAchievableLinearithmicDIRate W R } = ∅ := by
      ext R
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hR
      obtain ⟨N, _, _, C, hN, _, _, _, _, _, _⟩ :=
        (isAchievableLinearithmicDIRate_iff _ _).mp hR
      obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hN
      exact hX.false ((C (n₀ + 1)).codeword
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (hn₀ (n₀ + 1) (Nat.le_succ n₀))⟩
        ⟨0, Nat.zero_lt_succ n₀⟩)
    rw [linearithmicDICapacity_def, hemp, Real.sSup_empty]
    exact div_nonneg hd zero_le_two
  · exact linearithmicDICapacity_le W fun R hR ↦
      isAchievableLinearithmicDIRate_le_half_of_upperBoxDim_sqrt_le W hd hdim hR

/-- Linearithmic DI capacity upper bound $\dot{C}_{\mathrm{DI}}(Q) \le 1 / 2$ for any Markov
kernel $Q$ into a finite measurable space $Y$ with
$\overline{\dim}_{\mathrm{B}}(\sqrt{Q}(X)) = 1$. -/
theorem linearithmicDICapacity_le_half_of_upperBoxDim_sqrt_eq_one
    {X Y : Type*} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y]
    (Q : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel Q]
    (hdim : Metric.upperBoxDim (channelSqrtImage Q) = 1) :
    linearithmicDICapacity Q ≤ 1 / 2 :=
  linearithmicDICapacity_le_half_of_upperBoxDim_sqrt_le Q zero_le_one
    (hdim.le.trans_eq ENNReal.ofReal_one.symm)

/-- Interior-simplex Minkowski-dimension DI capacity converse: when `(W x).real {y} ≥ c > 0`
uniformly in `x` and `y` and $\overline{\dim}_{\mathrm{B}}(W(X)) \le d$ ($d \ge 0$),
$\dot{C}_{\mathrm{DI}}(W) \le d / 2$. -/
theorem linearithmicDICapacity_le_half_of_upperBoxDim_le_of_uniform_pos
    {X Y : Type*} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y]
    (W : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel W]
    {c d : ℝ} (hc : 0 < c) (hpos : ∀ (x : X) (y : Y), c ≤ (W x).real {y})
    (hd : 0 ≤ d) (hdim : Metric.upperBoxDim (channelImage W) ≤ ENNReal.ofReal d) :
    linearithmicDICapacity W ≤ d / 2 :=
  linearithmicDICapacity_le_half_of_upperBoxDim_sqrt_le W hd
    ((upperBoxDim_channelSqrtImage_le_of_uniform_pos W hc hpos).trans hdim)

end MinkowskiConverse

/-! ### Rate-Reliability Converse for Unit-Dimension Channels -/

section RateReliabilityConverse

private lemma log_two_div_sqrt_one_sub_exp_ge {x : ℝ} (hx : 0 < x) :
    (1 / 2) * Real.log (1 / x) ≤ Real.log (2 / Real.sqrt (1 - Real.exp (-x / 2))) := by
  have hexp_ge : -x / 2 + 1 ≤ Real.exp (-x / 2) := Real.add_one_le_exp (-x / 2)
  have hsub_le : 1 - Real.exp (-x / 2) ≤ x / 2 := by linarith
  have hsub_pos : 0 < 1 - Real.exp (-x / 2) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hsq_ge : 1 / x ≤ (2 / Real.sqrt (1 - Real.exp (-x / 2))) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hsub_pos.le]
    have h4 : (4 : ℝ) / (x / 2) ≤ (2 : ℝ) ^ 2 / (1 - Real.exp (-x / 2)) := by
      norm_num
      exact div_le_div_of_nonneg_left (by norm_num) hsub_pos hsub_le
    have h1 : 1 / x ≤ 4 / (x / 2) := by
      rw [div_le_div_iff₀ hx (by positivity)]
      linarith
    exact h1.trans h4
  have hlog :
      Real.log (1 / x) ≤ 2 * Real.log (2 / Real.sqrt (1 - Real.exp (-x / 2))) := by
    calc Real.log (1 / x)
        ≤ Real.log ((2 / Real.sqrt (1 - Real.exp (-x / 2))) ^ 2) :=
          Real.log_le_log (by positivity) hsq_ge
      _ = 2 * Real.log (2 / Real.sqrt (1 - Real.exp (-x / 2))) := Real.log_pow _ 2
  linarith

/-- **Rate-Reliability Converse for Unit-Minkowski-Dimension Channels**
(Colomer–Deppe–Boche–Winter 2025): let $(X, \mathcal{F}_X)$ and $(Y, \mathcal{F}_Y)$ be measurable
spaces with $Y$ finite and all singletons in $Y$ measurable, and let $Q : X \to \mathcal{P}(Y)$ be
a Markov kernel satisfying $\overline{\dim}_{\mathrm{B}}(\sqrt{Q}(X)) = 1$. Then for every
$\eta > 0$, there exists $E_0 > 0$ such that for all
$E, E_1, E_2 : \mathbb{N} \to \mathbb{R}$ and $N : \mathbb{N} \to \mathbb{N}$ with $E(n) > 0$
eventually, $n E(n) \to \infty$, $E(n) \le E_0$ eventually, and $E_1(n), E_2(n) \ge E(n)$
eventually, any sequence of
$(n, N(n), 2^{-n E_1(n)}, 2^{-n E_2(n)})$ deterministic identification codes for $Q$ satisfies
$\log N(n) / n \le (1 + \eta)\, \log\bigl(2 / \sqrt{1 - e^{-E(n)/2}}\bigr)$ for all sufficiently
large $n$. -/
theorem rate_le_of_upperBoxDim_sqrt_eq_one_of_error_exponent
    {X Y : Type*} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y]
    (Q : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel Q]
    (hdim : Metric.upperBoxDim (channelSqrtImage Q) = 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ E₀ > 0, ∀ (E E₁ E₂ : ℕ → ℝ) (N : ℕ → ℕ) (C : ∀ n, DICode X Y n (N n)),
      (∀ᶠ n in Filter.atTop, 0 < E n) →
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * E n) Filter.atTop Filter.atTop →
      (∀ᶠ n in Filter.atTop, E n ≤ E₀) →
      (∀ᶠ n in Filter.atTop, E n ≤ E₁ n) →
      (∀ᶠ n in Filter.atTop, E n ≤ E₂ n) →
      (∀ᶠ n in Filter.atTop,
        IsDICode Q (C n) ((2 : ℝ) ^ (-(n : ℝ) * E₁ n)) ((2 : ℝ) ^ (-(n : ℝ) * E₂ n))) →
      ∀ᶠ n in Filter.atTop,
        Real.log (N n : ℝ) / (n : ℝ) ≤
          (1 + η) * Real.log (2 / Real.sqrt (1 - Real.exp (-E n / 2))) := by
  have hdim_lt : Metric.upperBoxDim (channelSqrtImage Q) < ENNReal.ofReal (1 + η / 2) := by
    rw [hdim, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨s, hs_lt, C_box, hCs⟩ := Metric.exists_hasBoxScaling_of_upperBoxDim_lt hdim_lt
  have hs_real_lt : (s : ℝ) < 1 + η / 2 := by
    have h1 : ENNReal.ofReal (s : ℝ) < ENNReal.ofReal (1 + η / 2) := by simpa using hs_lt
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp h1
  let C' : ℝ≥0 := max 1 C_box
  have : (1 : ℝ) ≤ (C' : ℝ) := by exact_mod_cast le_max_left 1 C_box
  have hC's : Metric.HasBoxScaling C' s (channelSqrtImage Q) :=
    hCs.mono_const (le_max_right 1 C_box)
  let K : ℕ := max 1 (Fintype.card Y)
  have hK1 : 1 ≤ K := le_max_left 1 _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hK1
  have : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c : ℝ := Real.sqrt (Real.log 2 / (16 * (K : ℝ)))
  have hc_pos : 0 < c := by positivity
  let B : ℝ := Real.log (C' : ℝ) - (s : ℝ) * Real.log c
  let E₀ : ℝ := min 1 (min (1 / (2 * c ^ 2)) (Real.exp (-4 * |B| / η)))
  have hE₀_pos : 0 < E₀ := lt_min zero_lt_one (lt_min (by positivity) (Real.exp_pos _))
  refine ⟨E₀, hE₀_pos, fun E E₁ E₂ N C hE_pos hnE hE_le hE₁ hE₂ hC ↦ ?_⟩
  filter_upwards [eventually_ge_atTop 1, hE_pos,
    hnE.eventually (eventually_ge_atTop (5 : ℝ)), hE_le, hE₁, hE₂, hC] with
    n hn hEn hnEn hEnE₀ hE₁n hE₂n hCn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hexp_pos : 0 < Real.exp (-E n / 2) := Real.exp_pos _
  have hexp_lt1 : Real.exp (-E n / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlog_rhs_pos : 0 < Real.log (2 / Real.sqrt (1 - Real.exp (-E n / 2))) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]
    have hsqrt_le : Real.sqrt (1 - Real.exp (-E n / 2)) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    linarith
  rcases Nat.eq_zero_or_pos (N n) with hN0 | hN_pos
  · rw [hN0, Nat.cast_zero, Real.log_zero, zero_div]
    exact mul_nonneg (by linarith) hlog_rhs_pos.le
  · let x₀ : X := (C n).codeword ⟨0, hN_pos⟩ ⟨0, by omega⟩
    let _ : Nonempty X := ⟨x₀⟩
    have hEn_one : E n ≤ 1 := hEnE₀.trans (min_le_left _ _)
    have hEn_c : E n ≤ 1 / (2 * c ^ 2) := hEnE₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hEn_exp : E n ≤ Real.exp (-4 * |B| / η) :=
      hEnE₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hc_sqrt_le1 : c * Real.sqrt (E n) ≤ 1 := by
      have hsq : (c * Real.sqrt (E n)) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hEn.le, one_pow]
        have h1 : c ^ 2 * E n ≤ c ^ 2 * (1 / (2 * c ^ 2)) :=
          mul_le_mul_of_nonneg_left hEn_c (sq_nonneg c)
        have h2 : c ^ 2 * (1 / (2 * c ^ 2)) = 1 / 2 := by field_simp [hc_pos.ne']
        linarith
      nlinarith [mul_nonneg hc_pos.le (Real.sqrt_nonneg (E n))]
    let ε_n : ℝ≥0 := ⟨c * Real.sqrt (E n), by positivity⟩
    have hε_pos : 0 < ε_n := by
      change 0 < c * Real.sqrt (E n)
      positivity
    obtain ⟨M_n, β_n, hM_pos, hM_le, hβ_aff⟩ :=
      exists_hellingerAffinity_partition_of_hasBoxScaling Q hC's hε_pos hc_sqrt_le1
    let u : ℝ := 2 * (Fintype.card Y : ℝ) * (ε_n : ℝ) ^ 2
    have hu_nonneg : 0 ≤ u := by positivity
    have hu_le_log : u ≤ (Real.log 2 / 8) * E n := by
      have hcard_le : (Fintype.card Y : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 1 _
      have hsq : (ε_n : ℝ) ^ 2 = (Real.log 2 / (16 * (K : ℝ))) * E n := by
        change (c * Real.sqrt (E n)) ^ 2 = (Real.log 2 / (16 * (K : ℝ))) * E n
        dsimp [c]
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hEn.le]
      dsimp [u]
      rw [hsq]
      calc 2 * (Fintype.card Y : ℝ) * ((Real.log 2 / (16 * (K : ℝ))) * E n)
          ≤ 2 * (K : ℝ) * ((Real.log 2 / (16 * (K : ℝ))) * E n) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_le zero_le_two)
              (by positivity)
        _ = (Real.log 2 / 8) * E n := by field_simp [hK_pos.ne']; ring
    have hu_le_half : u ≤ 1 / 2 := by
      have hlog2_lt1 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
      calc u ≤ (Real.log 2 / 8) * E n := hu_le_log
        _ ≤ (1 / 8) * 1 := mul_le_mul (by linarith) hEn_one hEn.le (by norm_num)
        _ ≤ 1 / 2 := by norm_num
    let η_n : ℝ := Real.exp (-2 * u)
    have hη₀ : 0 < η_n := Real.exp_pos _
    have hβ_n : ∀ x x' : X, β_n x = β_n x' → η_n ≤ hellingerAffinity (Q x) (Q x') :=
      fun x x' hxx' ↦
        (exp_neg_two_mul_le_one_sub hu_nonneg hu_le_half).trans (hβ_aff x x' hxx')
    let p : ℝ := (2 : ℝ) ^ (-(n : ℝ) * E n)
    have hp_pos : 0 < p := Real.rpow_pos_of_pos two_pos _
    have hp_le : p ≤ 1 / 32 := by
      dsimp [p]
      rw [show -(n : ℝ) * E n = -((n : ℝ) * E n) by ring, Real.rpow_neg two_pos.le]
      calc ((2 : ℝ) ^ ((n : ℝ) * E n))⁻¹
          ≤ ((2 : ℝ) ^ (5 : ℝ))⁻¹ :=
            inv_anti₀ (by norm_num) (Real.rpow_le_rpow_of_exponent_le one_le_two hnEn)
        _ = 1 / 32 := by norm_num
    have hlam₁_le : (2 : ℝ) ^ (-(n : ℝ) * E₁ n) ≤ p :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    have hlam₂_le : (2 : ℝ) ^ (-(n : ℝ) * E₂ n) ≤ p :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    have hsum_le1 :
        (2 : ℝ) ^ (-(n : ℝ) * E₁ n) + (2 : ℝ) ^ (-(n : ℝ) * E₂ n) ≤ 1 := by
      linarith
    have hη_pow_ge : Real.sqrt p ≤ η_n ^ (2 * n) := by
      have hp_exp : Real.sqrt p = Real.exp (-((Real.log 2 / 2) * ((n : ℝ) * E n))) := by
        dsimp [p]
        rw [Real.rpow_def_of_pos two_pos, Real.sqrt_eq_rpow, ← Real.exp_mul]
        congr 1
        ring
      rw [hp_exp]
      dsimp [η_n]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hmul_u : ((2 * n : ℕ) : ℝ) * (-2 * u) = -4 * (n : ℝ) * u := by
        push_cast
        ring
      rw [hmul_u]
      have h4nu : 4 * (n : ℝ) * u ≤ (Real.log 2 / 2) * ((n : ℝ) * E n) := by
        calc 4 * (n : ℝ) * u
            ≤ 4 * (n : ℝ) * ((Real.log 2 / 8) * E n) :=
              mul_le_mul_of_nonneg_left hu_le_log (by positivity)
          _ = (Real.log 2 / 2) * ((n : ℝ) * E n) := by ring
      linarith
    have hsep_n :
        1 < (1 - (2 : ℝ) ^ (-(n : ℝ) * E₁ n) - (2 : ℝ) ^ (-(n : ℝ) * E₂ n)) ^ 2 +
          η_n ^ (2 * n) := by
      have h1 : 1 - 2 * p ≤ 1 - (2 : ℝ) ^ (-(n : ℝ) * E₁ n) - (2 : ℝ) ^ (-(n : ℝ) * E₂ n) := by
        linarith
      have hsq :
          1 - 4 * p ≤ (1 - (2 : ℝ) ^ (-(n : ℝ) * E₁ n) - (2 : ℝ) ^ (-(n : ℝ) * E₂ n)) ^ 2 := by
        have hpos1 : 0 ≤ 1 - 2 * p := by linarith
        calc 1 - 4 * p ≤ (1 - 2 * p) ^ 2 := by nlinarith [sq_nonneg p]
          _ ≤ (1 - (2 : ℝ) ^ (-(n : ℝ) * E₁ n) - (2 : ℝ) ^ (-(n : ℝ) * E₂ n)) ^ 2 :=
            pow_le_pow_left₀ hpos1 h1 2
      have hsqrt_gt : 4 * p < Real.sqrt p := by
        have hsq_lt : (4 * p) ^ 2 < Real.sqrt p ^ 2 := by
          rw [Real.sq_sqrt hp_pos.le]
          nlinarith only [hp_pos, hp_le]
        nlinarith only [hp_pos, Real.sqrt_nonneg p, hsq_lt]
      linarith only [hsq, hsqrt_gt, hη_pow_ge]
    have hcard : N n ≤ M_n ^ n :=
      card_le_pow_of_hellingerAffinity_partition Q hCn
        (Real.rpow_pos_of_pos two_pos _).le (Real.rpow_pos_of_pos two_pos _).le
        hsum_le1 hM_pos hη₀ β_n hβ_n hsep_n
    have hNn_pos : (0 : ℝ) < N n := by exact_mod_cast hN_pos
    have hM_real_pos : (0 : ℝ) < M_n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hM_pos
    have hε_inv_pos : 0 < (ε_n : ℝ)⁻¹ := inv_pos.mpr hε_pos
    have hlog_ε_inv : Real.log ((ε_n : ℝ)⁻¹) = -Real.log c + (1 / 2) * Real.log (1 / E n) := by
      have h1 : (ε_n : ℝ)⁻¹ = c⁻¹ * (1 / E n) ^ (1 / 2 : ℝ) := by
        change (c * Real.sqrt (E n))⁻¹ = c⁻¹ * (1 / E n) ^ (1 / 2 : ℝ)
        rw [mul_inv, one_div, Real.inv_rpow hEn.le, Real.sqrt_eq_rpow]
      rw [h1, Real.log_mul (inv_pos.mpr hc_pos).ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
        Real.log_inv, Real.log_rpow (by positivity)]
    have hlogM : Real.log (M_n : ℝ) ≤ B + ((s : ℝ) / 2) * Real.log (1 / E n) := by
      have h1 : Real.log (M_n : ℝ) ≤ Real.log ((C' : ℝ) * (ε_n : ℝ)⁻¹ ^ (s : ℝ)) :=
        Real.log_le_log hM_real_pos hM_le
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hε_inv_pos _).ne',
        Real.log_rpow hε_inv_pos, hlog_ε_inv] at h1
      dsimp [B]
      linarith
    have hB_le : B ≤ (η / 4) * Real.log (1 / E n) := by
      have hlog_ge : 4 * |B| / η ≤ Real.log (1 / E n) := by
        have h1 : Real.exp (4 * |B| / η) ≤ 1 / E n := by
          rw [le_div_iff₀ hEn]
          calc Real.exp (4 * |B| / η) * E n
              ≤ Real.exp (4 * |B| / η) * Real.exp (-4 * |B| / η) :=
                mul_le_mul_of_nonneg_left hEn_exp (Real.exp_nonneg _)
            _ = Real.exp (4 * |B| / η + -4 * |B| / η) := (Real.exp_add _ _).symm
            _ = 1 := by ring_nf; exact Real.exp_zero
        calc 4 * |B| / η = Real.log (Real.exp (4 * |B| / η)) := (Real.log_exp _).symm
          _ ≤ Real.log (1 / E n) := Real.log_le_log (Real.exp_pos _) h1
      have hmul : |B| ≤ (η / 4) * Real.log (1 / E n) := by
        have h2 := mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ η / 4)
        have h3 : (η / 4) * (4 * |B| / η) = |B| := by field_simp [hη.ne']
        linarith
      exact (le_abs_self B).trans hmul
    have hlog_inv_nonneg : 0 ≤ Real.log (1 / E n) :=
      Real.log_nonneg ((one_le_div hEn).mpr hEn_one)
    have hM_le_rhs : Real.log (M_n : ℝ) ≤ ((1 + η) / 2) * Real.log (1 / E n) := by
      have hs_diff : (s : ℝ) / 2 + η / 4 ≤ (1 + η) / 2 := by linarith
      calc Real.log (M_n : ℝ)
          ≤ B + ((s : ℝ) / 2) * Real.log (1 / E n) := hlogM
        _ ≤ (η / 4) * Real.log (1 / E n) + ((s : ℝ) / 2) * Real.log (1 / E n) :=
            add_le_add hB_le le_rfl
        _ = ((s : ℝ) / 2 + η / 4) * Real.log (1 / E n) := by ring
        _ ≤ ((1 + η) / 2) * Real.log (1 / E n) :=
            mul_le_mul_of_nonneg_right hs_diff hlog_inv_nonneg
    have hlogN : Real.log (N n : ℝ) / (n : ℝ) ≤ Real.log (M_n : ℝ) := by
      rw [div_le_iff₀ hn_pos]
      calc Real.log (N n : ℝ)
          ≤ Real.log ((M_n : ℝ) ^ n) := Real.log_le_log hNn_pos (by exact_mod_cast hcard)
        _ = (n : ℝ) * Real.log (M_n : ℝ) := Real.log_pow _ n
        _ = Real.log (M_n : ℝ) * (n : ℝ) := mul_comm _ _
    have htrig := log_two_div_sqrt_one_sub_exp_ge hEn
    calc Real.log (N n : ℝ) / (n : ℝ)
        ≤ Real.log (M_n : ℝ) := hlogN
      _ ≤ ((1 + η) / 2) * Real.log (1 / E n) := hM_le_rhs
      _ = (1 + η) * ((1 / 2) * Real.log (1 / E n)) := by ring
      _ ≤ (1 + η) * Real.log (2 / Real.sqrt (1 - Real.exp (-E n / 2))) :=
          mul_le_mul_of_nonneg_left htrig (by linarith)

private lemma log_two_div_sqrt_one_sub_exp_le {x : ℝ} (hx : 0 < x) :
    Real.log (2 / Real.sqrt (1 - Real.exp (-x / 2))) ≤
      (1 / 2) * Real.log (8 / x) + (1 / 2) * x := by
  have hexp_ge : x / 2 + 1 ≤ Real.exp (x / 2) := Real.add_one_le_exp (x / 2)
  have hexp_neg_le : Real.exp (-x / 2) ≤ (x / 2 + 1)⁻¹ := by
    rw [show -x / 2 = -(x / 2) by ring, Real.exp_neg]
    exact inv_anti₀ (by linarith) hexp_ge
  let s : ℝ := 1 - Real.exp (-x / 2)
  have hs_ge : (x / 2) / (x / 2 + 1) ≤ s := by
    dsimp [s]
    have h1 : 1 - (x / 2 + 1)⁻¹ = (x / 2) / (x / 2 + 1) := by
      have hne : x / 2 + 1 ≠ 0 := by linarith
      field_simp [hne]
      ring
    linarith
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_ge
  have hsq_le : (2 / Real.sqrt s) ^ 2 ≤ (8 / x) * Real.exp x := by
    rw [div_pow, Real.sq_sqrt hs_pos.le]
    have h4 : (2 : ℝ) ^ 2 / s ≤ 4 / ((x / 2) / (x / 2 + 1)) := by
      norm_num
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hs_ge
    have h4_eq : 4 / ((x / 2) / (x / 2 + 1)) = (8 / x) * (x / 2 + 1) := by
      have hx_ne : x ≠ 0 := hx.ne'
      have hden_ne : x / 2 + 1 ≠ 0 := by linarith
      field_simp [hx_ne, hden_ne]
      ring
    have hexp_half : (8 / x) * (x / 2 + 1) ≤ (8 / x) * Real.exp (x / 2) :=
      mul_le_mul_of_nonneg_left hexp_ge (by positivity)
    have hexp_full : (8 / x) * Real.exp (x / 2) ≤ (8 / x) * Real.exp x :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    exact h4.trans (h4_eq.le.trans (hexp_half.trans hexp_full))
  have hlog :
      2 * Real.log (2 / Real.sqrt s) ≤ Real.log (8 / x) + x := by
    calc 2 * Real.log (2 / Real.sqrt s)
        = Real.log ((2 / Real.sqrt s) ^ 2) := (Real.log_pow _ 2).symm
      _ ≤ Real.log ((8 / x) * Real.exp x) := Real.log_le_log (by positivity) hsq_le
      _ = Real.log (8 / x) + Real.log (Real.exp x) :=
          Real.log_mul (by positivity) (Real.exp_ne_zero x)
      _ = Real.log (8 / x) + x := by rw [Real.log_exp]
  change Real.log (2 / Real.sqrt s) ≤ _
  linarith

/-- Small-exponent asymptotic expansion for channels of unit square-root box-counting dimension:
when $\overline{\dim}_{\mathrm{B}}(\sqrt{Q}(X)) = 1$, $E(n) \to 0$ with $E(n) > 0$ eventually, and
$n E(n) \to \infty$, any sequence of $(n, N(n), 2^{-n E_1(n)}, 2^{-n E_2(n)})$ DI codes with
$E_1(n), E_2(n) \ge E(n)$ eventually satisfies
$\log N(n) / n \le \frac{1 + \eta}{2} \log(8 / E(n)) + C E(n)$ eventually for some constant $C > 0$.
-/
theorem rate_le_half_log_eight_div_add_of_upperBoxDim_sqrt_eq_one
    {X Y : Type*} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y]
    (Q : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel Q]
    (hdim : Metric.upperBoxDim (channelSqrtImage Q) = 1)
    {η : ℝ} (hη : 0 < η)
    (E E₁ E₂ : ℕ → ℝ) (N : ℕ → ℕ) (C : ∀ n, DICode X Y n (N n))
    (hE_pos : ∀ᶠ n in Filter.atTop, 0 < E n)
    (hnE : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * E n) Filter.atTop Filter.atTop)
    (hE_zero : Filter.Tendsto E Filter.atTop (nhds 0))
    (hE₁ : ∀ᶠ n in Filter.atTop, E n ≤ E₁ n)
    (hE₂ : ∀ᶠ n in Filter.atTop, E n ≤ E₂ n)
    (hC : ∀ᶠ n in Filter.atTop,
      IsDICode Q (C n) ((2 : ℝ) ^ (-(n : ℝ) * E₁ n)) ((2 : ℝ) ^ (-(n : ℝ) * E₂ n))) :
    ∃ C_const > 0, ∀ᶠ n in Filter.atTop,
      Real.log (N n : ℝ) / (n : ℝ) ≤ ((1 + η) / 2) * Real.log (8 / E n) + C_const * E n := by
  obtain ⟨E₀, hE₀, hmain⟩ := rate_le_of_upperBoxDim_sqrt_eq_one_of_error_exponent Q hdim hη
  have hE_le : ∀ᶠ n in Filter.atTop, E n ≤ E₀ :=
    (hE_zero.eventually (gt_mem_nhds hE₀)).mono fun _ h ↦ h.le
  have hbound := hmain E E₁ E₂ N C hE_pos hnE hE_le hE₁ hE₂ hC
  refine ⟨(1 + η) / 2, by linarith, ?_⟩
  filter_upwards [hE_pos, hbound] with n hEn hbn
  have hlog := log_two_div_sqrt_one_sub_exp_le hEn
  have hmul : (1 + η) * Real.log (2 / Real.sqrt (1 - Real.exp (-E n / 2))) ≤
      (1 + η) * ((1 / 2) * Real.log (8 / E n) + (1 / 2) * E n) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  linarith

/-- Rate-reliability converse under $O(1 / n)$ Type-I error-exponent slack: if
$\overline{\dim}_{\mathrm{B}}(\sqrt{Q}(X)) = 1$, $\eta > 0$, $c \ge 0$, $E(n) > 0$ eventually,
$n E(n) \to \infty$, $E(n) \to 0$, and $C_n$ is an
$(n, N(n), 2^{-n (E(n) - c / n)}, 2^{-n E(n)})$ DI code eventually, then there exists a constant
$C > 0$ such that $\log N(n) / n \le \frac{1 + \eta}{2} \log(1 / E(n)) + C$ eventually. -/
theorem rate_le_half_log_inv_add_const_of_slack
    {X Y : Type*} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y]
    (Q : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel Q]
    (hdim : Metric.upperBoxDim (channelSqrtImage Q) = 1)
    {η : ℝ} (hη : 0 < η) {c : ℝ} (hc : 0 ≤ c)
    (E : ℕ → ℝ) (N : ℕ → ℕ) (C : ∀ n, DICode X Y n (N n))
    (hE_pos : ∀ᶠ n in Filter.atTop, 0 < E n)
    (hnE : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * E n) Filter.atTop Filter.atTop)
    (hE_zero : Filter.Tendsto E Filter.atTop (nhds 0))
    (hC : ∀ᶠ n in Filter.atTop,
      IsDICode Q (C n) ((2 : ℝ) ^ (-(n : ℝ) * (E n - c / (n : ℝ))))
        ((2 : ℝ) ^ (-(n : ℝ) * E n))) :
    ∃ C_const > 0, ∀ᶠ n in Filter.atTop,
      Real.log (N n : ℝ) / (n : ℝ) ≤ ((1 + η) / 2) * Real.log (1 / E n) + C_const := by
  let E' : ℕ → ℝ := fun n ↦ E n - c / (n : ℝ)
  have hnE'_eq : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) * E n - c = (n : ℝ) * E' n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [E']
    rw [mul_sub, mul_div_cancel₀ c hn_ne]
  have hnE' : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * E' n) Filter.atTop Filter.atTop :=
    (Filter.tendsto_atTop_add_const_right Filter.atTop (-c) hnE).congr' hnE'_eq
  have hE'_pos : ∀ᶠ n in Filter.atTop, 0 < E' n := by
    filter_upwards [eventually_ge_atTop 1, hnE'.eventually (eventually_gt_atTop (0 : ℝ))] with
      n _ hpos
    exact pos_of_mul_pos_right hpos (Nat.cast_nonneg n)
  have hc_div_zero : Filter.Tendsto (fun n : ℕ ↦ c / (n : ℝ)) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
  have hE'_zero : Filter.Tendsto E' Filter.atTop (nhds 0) := by
    simpa [E'] using hE_zero.sub hc_div_zero
  have hE'_le_E : ∀ᶠ n in Filter.atTop, E' n ≤ E n :=
    Filter.Eventually.of_forall fun n ↦ sub_le_self (E n) (div_nonneg hc (Nat.cast_nonneg n))
  obtain ⟨C₁, hC₁, hbound⟩ :=
    rate_le_half_log_eight_div_add_of_upperBoxDim_sqrt_eq_one Q hdim hη E' E' E N C
      hE'_pos hnE' hE'_zero (Filter.Eventually.of_forall fun _ ↦ le_rfl) hE'_le_E hC
  let C_const : ℝ := ((1 + η) / 2) * Real.log 16 + C₁
  have hC_pos : 0 < C_const := by
    have : 0 < Real.log 16 := Real.log_pos (by norm_num)
    positivity
  refine ⟨C_const, hC_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hE_pos, hE'_pos,
    hnE.eventually (eventually_ge_atTop (2 * c)),
    hE_zero.eventually (gt_mem_nhds zero_lt_one), hbound] with
    n hn hEn hE'n hnEn hnEn1 hbn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc_le : c / (n : ℝ) ≤ E n / 2 := by
    rw [div_le_div_iff₀ hn_pos two_pos]
    linarith
  have hE'_ge : E n / 2 ≤ E' n := by
    dsimp [E']
    linarith
  have h8_le : 8 / E' n ≤ 16 * (1 / E n) := by
    have h1 : 8 / E' n ≤ 8 / (E n / 2) :=
      div_le_div_of_nonneg_left (by norm_num) (half_pos hEn) hE'_ge
    have h2 : 8 / (E n / 2) = 16 * (1 / E n) := by
      have hne : E n ≠ 0 := hEn.ne'
      field_simp [hne]
      norm_num
    exact h1.trans_eq h2
  have hlog_le : Real.log (8 / E' n) ≤ Real.log 16 + Real.log (1 / E n) := by
    calc Real.log (8 / E' n)
        ≤ Real.log (16 * (1 / E n)) := Real.log_le_log (by positivity) h8_le
      _ = Real.log 16 + Real.log (1 / E n) := Real.log_mul (by norm_num) (by positivity)
  have hE'_le1 : E' n ≤ 1 :=
    (sub_le_self (E n) (div_nonneg hc hn_pos.le)).trans hnEn1.le
  have hC₁_le : C₁ * E' n ≤ C₁ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hE'_le1 hC₁.le
  have hη_half : 0 < (1 + η) / 2 := by linarith
  calc Real.log (N n : ℝ) / (n : ℝ)
      ≤ ((1 + η) / 2) * Real.log (8 / E' n) + C₁ * E' n := hbn
    _ ≤ ((1 + η) / 2) * (Real.log 16 + Real.log (1 / E n)) + C₁ :=
        add_le_add (mul_le_mul_of_nonneg_left hlog_le hη_half.le) hC₁_le
    _ = ((1 + η) / 2) * Real.log (1 / E n) + C_const := by
        dsimp [C_const]
        ring

end RateReliabilityConverse

/-! ### Sharpness Witnesses -/

section Sharpness

/-- Sharpness of the finite-output-alphabet hypothesis in
`isAchievableLinearithmicDIRate_le_half_of_upperBoxDim_sqrt_le`: on the countably infinite alphabet
`ℕ`, the noiseless identity kernel `ProbabilityTheory.Kernel.deterministic id measurable_id`
achieves linearithmic DI rate `1 > 1 / 2`. -/
theorem exists_infinite_output_linearithmicDIRate_gt_half :
    ∃ R > 1 / 2,
      IsAchievableLinearithmicDIRate
        (ProbabilityTheory.Kernel.deterministic id measurable_id : ProbabilityTheory.Kernel ℕ ℕ)
        R :=
  ⟨1, by norm_num, isAchievableLinearithmicDIRate_dirac_nat_one⟩

/-- Sharpness of the sub-exponential decay rate $n E(n) \to \infty$ in
`rate_le_of_upperBoxDim_sqrt_eq_one_of_error_exponent`: for the full Bernoulli channel
`bernoulliKernel` (whose square-root channel image has upper box-counting dimension `1`) and
$E(n) = 1 / (2 n) \to 0$, there exist $(n, 2^{n^2}, 2^{-n E(n)}, 2^{-n E(n)})$ DI codes for all
$n \ge 1$, so $\log N(n) / n = n \log 2$ grows linearly rather than logarithmically in
$1 / E(n)$. -/
theorem exists_bernoulli_slow_exponent_linear_log_card :
    let E : ℕ → ℝ := fun n ↦ 1 / (2 * (n : ℝ))
    Filter.Tendsto E Filter.atTop (nhds 0) ∧
      (∀ n ≥ 1, 0 < E n) ∧
      ∃ (N : ℕ → ℕ) (C : ∀ n, DICode (Set.Icc (0 : ℝ) 1) (Fin 2) n (N n)),
        (∀ n ≥ 1,
          IsDICode bernoulliKernel (C n)
            ((2 : ℝ) ^ (-(n : ℝ) * E n)) ((2 : ℝ) ^ (-(n : ℝ) * E n))) ∧
        (∀ n ≥ 1, Real.log (N n : ℝ) / (n : ℝ) = (n : ℝ) * Real.log 2) := by
  let E : ℕ → ℝ := fun n ↦ 1 / (2 * (n : ℝ))
  have hE_zero : Filter.Tendsto E Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hmul : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (n : ℝ)⁻¹) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hinv
    refine hmul.congr fun n ↦ ?_
    dsimp [E]
    ring
  have hE_pos : ∀ n ≥ 1, 0 < E n := fun n hn ↦ by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    dsimp [E]
    positivity
  let xHalf : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let N : ℕ → ℕ := fun n ↦ 2 ^ (n ^ 2)
  let C : ∀ n, DICode (Set.Icc (0 : ℝ) 1) (Fin 2) n (N n) := fun n ↦
    { codeword := fun _ _ ↦ xHalf
      region := fun _ ↦ if hn : 0 < n then {y : Fin n → Fin 2 | y ⟨0, hn⟩ = 1} else ∅ }
  have hprob : ∀ {n : ℕ} (hn : 0 < n),
      (diKernelProduct bernoulliKernel n (fun _ ↦ xHalf)).real
        {y : Fin n → Fin 2 | y ⟨0, hn⟩ = 1} = 1 / 2 := by
    intro n hn
    let S : Fin n → Set (Fin 2) := fun t ↦ if t = ⟨0, hn⟩ then {1} else Set.univ
    have hset : {y : Fin n → Fin 2 | y ⟨0, hn⟩ = 1} = Set.univ.pi S := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, S]
      constructor
      · intro hy t
        split_ifs with ht
        · subst ht; exact hy
        · exact Set.mem_univ _
      · intro h
        simpa using h ⟨0, hn⟩
    have hber : bernoulliKernel xHalf = PaperLib.InformationTheory.bernoulliMeasure (1 / 2) :=
      bernoulliKernel_apply xHalf
    have hprob_ber :
        MeasureTheory.IsProbabilityMeasure
          (PaperLib.InformationTheory.bernoulliMeasure (1 / 2)) :=
      isProbabilityMeasure_bernoulliMeasure (by norm_num)
    have : ∀ _ : Fin n,
        MeasureTheory.SigmaFinite (PaperLib.InformationTheory.bernoulliMeasure (1 / 2)) :=
      fun _ ↦ inferInstance
    rw [hset, diKernelProduct_def]
    simp_rw [hber]
    rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.pi_pi]
    have hprod :
        (∏ t : Fin n, PaperLib.InformationTheory.bernoulliMeasure (1 / 2) (S t)) =
          ENNReal.ofReal (1 / 2) := by
      rw [Finset.prod_eq_single ⟨0, hn⟩]
      · simp only [S, ↓reduceIte, bernoulliMeasure_singleton_one]
      · intro t _ ht
        simp only [S, ht, ↓reduceIte]
        exact hprob_ber.measure_univ
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hprod, ENNReal.toReal_ofReal (by norm_num)]
  have hC : ∀ n ≥ 1,
      IsDICode bernoulliKernel (C n)
        ((2 : ℝ) ^ (-(n : ℝ) * E n)) ((2 : ℝ) ^ (-(n : ℝ) * E n)) := by
    intro n hn
    have hn_pos : 0 < n := by omega
    have hreg : ∀ i : Fin (N n), (C n).region i = {y : Fin n → Fin 2 | y ⟨0, hn_pos⟩ = 1} := by
      intro i
      dsimp [C]
      split_ifs
      rfl
    have hexp_eq : -(n : ℝ) * E n = -(1 / 2 : ℝ) := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [E]
      field_simp [hn_ne]
    have hpow_ge : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc (1 / 2 : ℝ)
          = (2 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
        _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    rw [isDICode_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j _ ↦ ?_⟩
    · rw [hreg i]
      exact measurable_pi_apply (⟨0, hn_pos⟩ : Fin n) (measurableSet_singleton 1)
    · rw [hreg i]
      change 1 - (2 : ℝ) ^ (-(n : ℝ) * E n) ≤
        (diKernelProduct bernoulliKernel n (fun _ ↦ xHalf)).real
          {y : Fin n → Fin 2 | y ⟨0, hn_pos⟩ = 1}
      rw [hprob hn_pos, hexp_eq]
      linarith
    · rw [hreg j]
      change (diKernelProduct bernoulliKernel n (fun _ ↦ xHalf)).real
        {y : Fin n → Fin 2 | y ⟨0, hn_pos⟩ = 1} ≤ (2 : ℝ) ^ (-(n : ℝ) * E n)
      rw [hprob hn_pos, hexp_eq]
      exact hpow_ge
  have hlog : ∀ n ≥ 1, Real.log (N n : ℝ) / (n : ℝ) = (n : ℝ) * Real.log 2 := by
    intro n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [N]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow, sq]
    field_simp [hn_ne]
  exact ⟨hE_zero, hE_pos, N, C, hC, hlog⟩

end Sharpness

end PaperLib.InformationTheory
