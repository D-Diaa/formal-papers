module

public import PaperLib.Optimization.Stochastic.KernelDRO.Basic
public import Mathlib.Probability.Kernel.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding

import PaperLib.Analysis.CompletelyMonotone.Schoenberg
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Maximum Mean Discrepancy and Characteristic Kernels

For a real positive-semidefinite kernel `k : X → X → ℝ` with Kolmogorov Hilbert space
`hk.KolmogorovSpace`, feature map `hk.kolmogorovFeature`, and kernel mean embedding
`hk.kernelMeanEmbedding μ = ∫ x, hk.kolmogorovFeature x ∂μ`, the *maximum mean discrepancy* (MMD)
between `μ, ν : Measure X` is `‖hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν‖`, and `k` is
*characteristic* when vanishing MMD separates all mean-embeddable probability measures.

## Main declarations

* `Matrix.PosSemidef.secondCountableTopology_kolmogorovSpace`,
  `Matrix.PosSemidef.stronglyMeasurable_kolmogorovFeature`,
  `Matrix.PosSemidef.stronglyMeasurable_kolmogorovFeature_of_continuous_rclike`,
  `Matrix.PosSemidef.IsMeanEmbeddable`, `Matrix.PosSemidef.isMeanEmbeddable_of_bounded`,
  `Matrix.PosSemidef.stronglyMeasurable_kernelMeanEmbedding_comp`
* `Matrix.PosSemidef.mmdSq`, `Matrix.PosSemidef.eMmd`,
  `Matrix.PosSemidef.IsCharacteristicKernel`, `Matrix.PosSemidef.mmdSq_eq_integral`,
  `Matrix.PosSemidef.mmdSq_empiricalMeasureOfFintype`,
  `Matrix.PosSemidef.isCharacteristicKernel_of_isUniversalKernel`
* `Matrix.PosSemidef.mmd_map_le_of_lipschitz`,
  `Matrix.PosSemidef.hasBoundedDifferences_mmd_empiricalMeasureOfFintype`,
  `Matrix.PosSemidef.integral_mmdSq_empiricalMeasureOfFintype_le`,
  `Matrix.PosSemidef.measureReal_mmd_empiricalMeasureOfFintype_ge_le`
* `Matrix.gaussianRbfKernel`, `Matrix.posSemidef_gaussianRbfKernel`,
  `Matrix.norm_kolmogorovFeature_posSemidef_gaussianRbfKernel_sub_le`,
  `Matrix.mmdSq_posSemidef_gaussianRbfKernel_dirac_zero_one_pos`,
  `Matrix.not_isCharacteristicKernel_posSemidef_const_one_bool`

## References

* A. Gretton, K. M. Borgwardt, M. J. Rasch, B. Schölkopf, and A. Smola, *A kernel two-sample
  test*, J. Mach. Learn. Res. 13 (2012), 723–773.
* B. K. Sriperumbudur, A. Gretton, K. Fukumizu, B. Schölkopf, and G. R. G. Lanckriet,
  *Hilbert space embeddings and metrics on probability measures*, J. Mach. Learn. Res. 11 (2010),
  1517–1561.
-/
public section
noncomputable section

open MeasureTheory Filter Set Function ProbabilityTheory TauCeti.Probability
open PaperLib.Matrix.PosSemidef
open scoped ENNReal NNReal InnerProductSpace Topology ComplexOrder

namespace Matrix.PosSemidef

/-! ### 1. Separability and Bochner Measurability of Canonical Feature Maps -/

/-- On a second-countable space `X`, the Kolmogorov Hilbert space of a jointly continuous
positive-semidefinite kernel `k : X → X → 𝕜` is second-countable. -/
theorem secondCountableTopology_kolmogorovSpace {𝕜 X : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [SecondCountableTopology X] {k : X → X → 𝕜}
    (hk : Matrix.PosSemidef k) (hkc : Continuous (uncurry k)) :
    SecondCountableTopology hk.KolmogorovSpace := by
  suffices TopologicalSpace.SeparableSpace hk.KolmogorovSpace from
    UniformSpace.secondCountable_of_separable hk.KolmogorovSpace
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have hcl : closure (Submodule.span 𝕜 (range hk.kolmogorovFeature) : Set hk.KolmogorovSpace) =
      univ := by
    change ((Submodule.span 𝕜 (range hk.kolmogorovFeature)).topologicalClosure :
      Set hk.KolmogorovSpace) = (⊤ : Submodule 𝕜 hk.KolmogorovSpace)
    rw [hk.kolmogorovFeature_dense]
  simpa only [hcl] using ((TopologicalSpace.isSeparable_range
    (hk.continuous_kolmogorovFeature hkc)).span (R := 𝕜)).closure

private lemma stronglyMeasurable_of_measurable_inner_on_denseSpan
    {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SecondCountableTopology H] {S : Set H}
    (hdense : (Submodule.span ℝ S).topologicalClosure = ⊤) {g : Y → H}
    (hg : ∀ s ∈ S, Measurable (fun y ↦ ⟪s, g y⟫_ℝ)) : StronglyMeasurable g := by
  have hspan : ∀ v ∈ Submodule.span ℝ S, Measurable (fun y ↦ ⟪v, g y⟫_ℝ) := fun v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem s hs => exact hg s hs
    | zero => simpa only [inner_zero_left] using measurable_const
    | add u w _ _ hu hw => simp_rw [inner_add_left]; exact hu.add hw
    | smul c u _ hu => simpa only [real_inner_smul_left] using hu.const_mul c
  have hall : ∀ v : H, Measurable (fun y ↦ ⟪v, g y⟫_ℝ) := fun v ↦ by
    obtain ⟨u, huS, huv⟩ := mem_closure_iff_seq_limit.mp
      (show v ∈ (Submodule.span ℝ S).topologicalClosure by rw [hdense]; trivial)
    exact measurable_of_tendsto_metrizable (fun n ↦ hspan (u n) (huS n))
      (tendsto_pi_nhds.mpr fun y ↦ huv.inner tendsto_const_nhds)
  let B₁ : Set H := Metric.closedBall 0 1
  have : Nonempty B₁ := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  let d₀ : ℕ → B₁ := TopologicalSpace.denseSeq B₁
  have hd₀ : DenseRange d₀ := TopologicalSpace.denseRange_denseSeq B₁
  have hd_le : ∀ n, ‖(d₀ n).1‖ ≤ 1 := fun n ↦ by
    simpa only [B₁, Metric.mem_closedBall, dist_zero_right] using (d₀ n).2
  have hcball : ∀ (c : H) {r : ℝ}, 0 ≤ r →
      g ⁻¹' Metric.closedBall c r = ⋂ n : ℕ, {y | ⟪(d₀ n).1, g y⟫_ℝ - ⟪(d₀ n).1, c⟫_ℝ ≤ r} :=
    fun c r hr ↦ Set.ext fun y ↦ by
      simp only [mem_preimage, Metric.mem_closedBall, dist_eq_norm, mem_iInter, mem_ofPred_eq,
        ← inner_sub_right]
      refine ⟨fun hy n ↦ (real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hd_le n)).trans hy), fun hy ↦ ?_⟩
      by_contra! hlt
      have hxpos : 0 < ‖g y - c‖ := hr.trans_lt hlt
      let w : H := ‖g y - c‖⁻¹ • (g y - c)
      obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hd₀
        ⟨w, by simp [B₁, w, norm_smul, inv_mul_cancel₀ hxpos.ne']⟩
        ((‖g y - c‖ - r) / ‖g y - c‖) (div_pos (sub_pos.mpr hlt) hxpos)
      have hdist : ‖w - (d₀ n).1‖ < (‖g y - c‖ - r) / ‖g y - c‖ := by
        simpa [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hn
      have hwx : ⟪w, g y - c⟫_ℝ = ‖g y - c‖ := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hxpos.ne']
      have hdiff : ⟪w - (d₀ n).1, g y - c⟫_ℝ < ‖g y - c‖ - r := (real_inner_le_norm _ _).trans_lt
        ((mul_lt_mul_of_pos_right hdist hxpos).trans_eq (div_mul_cancel₀ _ hxpos.ne'))
      have hsplit : ⟪w, g y - c⟫_ℝ = ⟪(d₀ n).1, g y - c⟫_ℝ + ⟪w - (d₀ n).1, g y - c⟫_ℝ := by
        rw [← inner_add_left, add_sub_cancel]
      linarith [hy n]
  let mH : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have hbasis : TopologicalSpace.IsTopologicalBasis
      {U : Set H | ∃ (c : H) (r : ℝ), U = Metric.ball c r} :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (by rintro _ ⟨c, r, rfl⟩; exact Metric.isOpen_ball) fun x u hxu hu ↦ by
        obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hu x hxu
        exact ⟨Metric.ball x r, ⟨x, r, rfl⟩, Metric.mem_ball_self hr, hsub⟩
  refine Measurable.stronglyMeasurable ?_
  rw [show mH = MeasurableSpace.generateFrom _ from hbasis.borel_eq_generateFrom]
  refine measurable_generateFrom fun _ ⟨c, r, hU⟩ ↦ hU ▸ ?_
  have hball : Metric.ball c r = ⋃ k : ℕ, Metric.closedBall c (r - 1 / (k + 1 : ℝ)) :=
    Set.ext fun z ↦ ⟨fun hz ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
      mem_iUnion.mpr ⟨k, by simp only [Metric.mem_closedBall]; linarith⟩,
      fun hz ↦ let ⟨k, hk⟩ := mem_iUnion.mp hz; lt_of_le_of_lt hk (sub_lt_self r (by positivity))⟩
  rw [hball, preimage_iUnion]
  refine MeasurableSet.iUnion fun k ↦ ?_
  by_cases hrk : 0 ≤ r - 1 / (k + 1 : ℝ)
  · rw [hcball c hrk]
    exact MeasurableSet.iInter fun n ↦ measurableSet_le ((hall (d₀ n).1).sub measurable_const)
      measurable_const
  · rw [Metric.closedBall_eq_empty.mpr (not_le.mp hrk), preimage_empty]; exact MeasurableSet.empty

/-- When `hk.KolmogorovSpace` is second-countable and every section `x ↦ k x y` is measurable,
the canonical feature map `hk.kolmogorovFeature` is Bochner strongly measurable. -/
theorem stronglyMeasurable_kolmogorovFeature {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) [SecondCountableTopology hk.KolmogorovSpace]
    (hm : ∀ y, Measurable (fun x ↦ k x y)) : StronglyMeasurable hk.kolmogorovFeature := by
  refine stronglyMeasurable_of_measurable_inner_on_denseSpan hk.kolmogorovFeature_dense ?_
  rintro _ ⟨y, rfl⟩
  have heq : (fun x ↦ ⟪hk.kolmogorovFeature y, hk.kolmogorovFeature x⟫_ℝ) = fun x ↦ k x y := by
    ext x; rw [hk.inner_kolmogorovFeature]; simpa using (hk.isHermitian.apply y x).symm
  exact heq ▸ hm y

/-- On a second-countable space with `[OpensMeasurableSpace X]`, the canonical feature map of any
jointly continuous `𝕜`-valued positive-semidefinite kernel is strongly measurable. -/
theorem stronglyMeasurable_kolmogorovFeature_of_continuous_rclike {𝕜 X : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {k : X → X → 𝕜} (hk : Matrix.PosSemidef k) (hkc : Continuous (uncurry k)) :
    StronglyMeasurable hk.kolmogorovFeature := by
  have : SecondCountableTopology hk.KolmogorovSpace :=
    hk.secondCountableTopology_kolmogorovSpace hkc
  let mH : MeasurableSpace hk.KolmogorovSpace := borel hk.KolmogorovSpace
  have : BorelSpace hk.KolmogorovSpace := ⟨rfl⟩
  exact (hk.continuous_kolmogorovFeature hkc).measurable.stronglyMeasurable

private lemma norm_kolmogorovFeature_le_of_diag_le_sq {X : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ x, k x x ≤ B ^ 2) (x : X) :
    ‖hk.kolmogorovFeature x‖ ≤ B := by
  nlinarith [norm_nonneg (hk.kolmogorovFeature x),
    show ‖hk.kolmogorovFeature x‖ ^ 2 ≤ B ^ 2 by simpa [hk.norm_kolmogorovFeature_sq] using hbdd x]

section RealKernel

variable {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}

/-- A measure `μ` on `X` is *mean-embeddable* when `hk.kolmogorovFeature` is `μ`-integrable. -/
def IsMeanEmbeddable (hk : Matrix.PosSemidef k) (μ : Measure X) : Prop :=
  Integrable hk.kolmogorovFeature μ

theorem isMeanEmbeddable_def (hk : Matrix.PosSemidef k) (μ : Measure X) :
    hk.IsMeanEmbeddable μ = Integrable hk.kolmogorovFeature μ := by rfl

@[simp, grind =] theorem isMeanEmbeddable_iff (hk : Matrix.PosSemidef k) {μ : Measure X} :
    hk.IsMeanEmbeddable μ ↔ Integrable hk.kolmogorovFeature μ := by rfl

theorem isMeanEmbeddable_dirac [MeasurableSingletonClass X] (hk : Matrix.PosSemidef k) (x : X) :
    hk.IsMeanEmbeddable (Measure.dirac x) := integrable_dirac (by simp)

theorem isMeanEmbeddable_empiricalMeasureOfFintype {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSingletonClass X] (hk : Matrix.PosSemidef k) (x : ι → X) :
    hk.IsMeanEmbeddable (empiricalMeasureOfFintype x : Measure X) := by
  rw [isMeanEmbeddable_iff, empiricalMeasureOfFintype_toMeasure]
  exact integrable_finsetSum_measure.mpr fun i _ ↦
    (integrable_dirac (by simp)).smul_measure (by simp)

/-- A finite measure `μ` is mean-embeddable whenever `hk.kolmogorovFeature` is `μ`-a.e. strongly
measurable and the kernel diagonal is bounded by `B ^ 2`. -/
theorem isMeanEmbeddable_of_bounded (hk : Matrix.PosSemidef k) {μ : Measure X} [IsFiniteMeasure μ]
    (hsm : AEStronglyMeasurable hk.kolmogorovFeature μ) {B : ℝ} (hbdd : ∀ x, k x x ≤ B ^ 2) :
    hk.IsMeanEmbeddable μ :=
  Integrable.of_bound hsm |B| (Filter.Eventually.of_forall fun x ↦
    hk.norm_kolmogorovFeature_le_of_diag_le_sq (abs_nonneg B)
      (fun y ↦ (hbdd y).trans_eq (sq_abs B).symm) x)

/-- For a probability measure `μ` and kernel diagonal bounded by `B ^ 2` (`0 ≤ B`),
`‖hk.kernelMeanEmbedding μ‖ ≤ B`. -/
theorem norm_kernelMeanEmbedding_le_of_bounded (hk : Matrix.PosSemidef k) (μ : Measure X)
    [IsProbabilityMeasure μ] {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ x, k x x ≤ B ^ 2) :
    ‖hk.kernelMeanEmbedding μ‖ ≤ B := by
  rw [hk.kernelMeanEmbedding_def]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (C := B)
    (Filter.Eventually.of_forall (hk.norm_kolmogorovFeature_le_of_diag_le_sq hB hbdd))

/-- When `hk.KolmogorovSpace` is second-countable and every section `x ↦ k x x'` is measurable,
`y ↦ hk.kernelMeanEmbedding (κ y)` is strongly measurable for any `κ : Kernel Y X`. -/
theorem stronglyMeasurable_kernelMeanEmbedding_comp {Y : Type*} [MeasurableSpace Y]
    (hk : Matrix.PosSemidef k) [SecondCountableTopology hk.KolmogorovSpace]
    (hm : ∀ x', Measurable (fun x ↦ k x x')) (κ : Kernel Y X) :
    StronglyMeasurable (fun y ↦ hk.kernelMeanEmbedding (κ y)) := by
  simp_rw [hk.kernelMeanEmbedding_def]
  exact (hk.stronglyMeasurable_kolmogorovFeature hm).integral_kernel

/-- On a second-countable space `X` with `[OpensMeasurableSpace X]`, composing the mean embedding
of a jointly continuous positive-semidefinite kernel with `κ` is strongly measurable. -/
theorem stronglyMeasurable_kernelMeanEmbedding_comp_of_continuous
    {Y : Type*} [MeasurableSpace Y] [TopologicalSpace X] [SecondCountableTopology X]
    [OpensMeasurableSpace X] (hk : Matrix.PosSemidef k) (hkc : Continuous (uncurry k))
    (κ : Kernel Y X) : StronglyMeasurable (fun y ↦ hk.kernelMeanEmbedding (κ y)) := by
  simp_rw [hk.kernelMeanEmbedding_def]
  exact (stronglyMeasurable_kolmogorovFeature_of_continuous hk hkc).integral_kernel

/-! ### 2. Squared, Extended Maximum Mean Discrepancy, and Characteristic Kernels -/

/-- The *squared maximum mean discrepancy*
`‖hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν‖ ^ 2`. -/
def mmdSq (hk : Matrix.PosSemidef k) (μ ν : Measure X) : ℝ :=
  ‖hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν‖ ^ 2

/-- The *extended maximum mean discrepancy* in `ℝ≥0∞`, equal to `ENNReal.ofReal (mmd hk μ ν)`
when both `μ` and `ν` are mean-embeddable and `⊤` otherwise. -/
def eMmd (hk : Matrix.PosSemidef k) (μ ν : Measure X) : ℝ≥0∞ := by
  classical
  exact if hk.IsMeanEmbeddable μ ∧ hk.IsMeanEmbeddable ν then ENNReal.ofReal (mmd hk μ ν) else ⊤

/-- A real positive-semidefinite kernel `k` is *characteristic* if `mmd hk μ ν = 0` implies
`μ = ν` for every pair of mean-embeddable probability measures `μ` and `ν` on `X`. -/
def IsCharacteristicKernel (hk : Matrix.PosSemidef k) : Prop :=
  ∀ ⦃μ ν : Measure X⦄ [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    hk.IsMeanEmbeddable μ → hk.IsMeanEmbeddable ν → mmd hk μ ν = 0 → μ = ν

theorem mmdSq_def (hk : Matrix.PosSemidef k) (μ ν : Measure X) :
    hk.mmdSq μ ν = ‖hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν‖ ^ 2 := by rfl

theorem eMmd_def (hk : Matrix.PosSemidef k) (μ ν : Measure X) :
    hk.eMmd μ ν = by
      classical exact if hk.IsMeanEmbeddable μ ∧ hk.IsMeanEmbeddable ν then
        ENNReal.ofReal (mmd hk μ ν) else ⊤ := by rfl

theorem isCharacteristicKernel_def (hk : Matrix.PosSemidef k) :
    hk.IsCharacteristicKernel = ∀ ⦃μ ν : Measure X⦄ [IsProbabilityMeasure μ]
      [IsProbabilityMeasure ν], hk.IsMeanEmbeddable μ → hk.IsMeanEmbeddable ν →
        mmd hk μ ν = 0 → μ = ν := by rfl

@[simp, grind =] theorem isCharacteristicKernel_iff (hk : Matrix.PosSemidef k) :
    hk.IsCharacteristicKernel ↔ ∀ ⦃μ ν : Measure X⦄ [IsProbabilityMeasure μ]
      [IsProbabilityMeasure ν], hk.IsMeanEmbeddable μ → hk.IsMeanEmbeddable ν →
        mmd hk μ ν = 0 → μ = ν := by rfl

theorem mmdSq_eq_sq (hk : Matrix.PosSemidef k) (μ ν : Measure X) :
    hk.mmdSq μ ν = mmd hk μ ν ^ 2 := by rw [mmdSq_def, mmd_def]

theorem mmdSq_nonneg (hk : Matrix.PosSemidef k) (μ ν : Measure X) : 0 ≤ hk.mmdSq μ ν := sq_nonneg _

theorem mmd_eq_sqrt_mmdSq (hk : Matrix.PosSemidef k) (μ ν : Measure X) :
    mmd hk μ ν = √(hk.mmdSq μ ν) := by rw [mmdSq_eq_sq, Real.sqrt_sq (mmd_nonneg hk μ ν)]

@[simp] theorem mmdSq_self (hk : Matrix.PosSemidef k) (μ : Measure X) : hk.mmdSq μ μ = 0 := by
  simp [mmdSq]

theorem mmdSq_comm (hk : Matrix.PosSemidef k) (μ ν : Measure X) : hk.mmdSq μ ν = hk.mmdSq ν μ := by
  rw [mmdSq_eq_sq, mmdSq_eq_sq, mmd_comm hk]

/-- Reverse triangle inequality for maximum mean discrepancy. -/
theorem abs_mmd_sub_mmd_le (hk : Matrix.PosSemidef k) (μ ν ρ : Measure X) :
    |mmd hk μ ν - mmd hk μ ρ| ≤ mmd hk ν ρ :=
  abs_sub_le_iff.mpr ⟨by linarith [mmd_triangle hk μ ρ ν, mmd_comm hk ρ ν],
    by linarith [mmd_triangle hk μ ν ρ]⟩

theorem mmd_eq_zero_iff (hk : Matrix.PosSemidef k) {μ ν : Measure X} :
    mmd hk μ ν = 0 ↔ hk.kernelMeanEmbedding μ = hk.kernelMeanEmbedding ν := by
  rw [mmd_def]; exact norm_sub_eq_zero_iff

theorem mmdSq_eq_zero_iff (hk : Matrix.PosSemidef k) {μ ν : Measure X} :
    hk.mmdSq μ ν = 0 ↔ mmd hk μ ν = 0 := by rw [mmdSq_eq_sq, sq_eq_zero_iff]

theorem eMmd_of_isMeanEmbeddable (hk : Matrix.PosSemidef k) {μ ν : Measure X}
    (hμ : hk.IsMeanEmbeddable μ) (hν : hk.IsMeanEmbeddable ν) :
    hk.eMmd μ ν = ENNReal.ofReal (mmd hk μ ν) := by
  classical rw [eMmd_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hμ, hν⟩ h]

theorem eMmd_of_not_left (hk : Matrix.PosSemidef k) {μ ν : Measure X}
    (hμ : ¬ hk.IsMeanEmbeddable μ) : hk.eMmd μ ν = ⊤ := by
  classical rw [eMmd_def, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hμ]

theorem eMmd_of_not_right (hk : Matrix.PosSemidef k) {μ ν : Measure X}
    (hν : ¬ hk.IsMeanEmbeddable ν) : hk.eMmd μ ν = ⊤ := by
  classical rw [eMmd_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hν]

/-- Unconditional extended-pseudometric triangle inequality for `hk.eMmd` on all measures. -/
theorem eMmd_triangle (hk : Matrix.PosSemidef k) (μ ν ρ : Measure X) :
    hk.eMmd μ ρ ≤ hk.eMmd μ ν + hk.eMmd ν ρ := by
  by_cases hν : hk.IsMeanEmbeddable ν
  · by_cases hμ : hk.IsMeanEmbeddable μ
    · by_cases hρ : hk.IsMeanEmbeddable ρ
      · rw [hk.eMmd_of_isMeanEmbeddable hμ hρ, hk.eMmd_of_isMeanEmbeddable hμ hν,
          hk.eMmd_of_isMeanEmbeddable hν hρ,
          ← ENNReal.ofReal_add (mmd_nonneg hk μ ν) (mmd_nonneg hk ν ρ)]
        exact ENNReal.ofReal_le_ofReal (mmd_triangle hk μ ν ρ)
      · rw [hk.eMmd_of_not_right (μ := ν) hρ, add_top]; exact le_top
    · rw [hk.eMmd_of_not_left (ν := ν) hμ, top_add]; exact le_top
  · rw [hk.eMmd_of_not_right (μ := μ) hν, top_add]; exact le_top

/-- **Double-integral representation of squared MMD** for mean-embeddable measures. -/
theorem mmdSq_eq_integral (hk : Matrix.PosSemidef k) {μ ν : Measure X}
    (hμ : hk.IsMeanEmbeddable μ) (hν : hk.IsMeanEmbeddable ν) :
    hk.mmdSq μ ν =
      ∫ y, ∫ x, k x y ∂μ ∂μ - 2 * ∫ y, ∫ x, k x y ∂μ ∂ν + ∫ y, ∫ x, k x y ∂ν ∂ν :=
  hk.norm_kernelMeanEmbedding_sub_sq hμ hν

/-- Squared MMD between two Dirac measures equals `k x x - 2 * k x y + k y y`. -/
theorem mmdSq_dirac [MeasurableSingletonClass X] (hk : Matrix.PosSemidef k) (x y : X) :
    hk.mmdSq (Measure.dirac x) (Measure.dirac y) = k x x - 2 * k x y + k y y := by simp [mmdSq]

/-- Mean embedding of a finite empirical measure under `[MeasurableSingletonClass X]`. -/
theorem kernelMeanEmbedding_empiricalMeasureOfFintype {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSingletonClass X] (hk : Matrix.PosSemidef k) (x : ι → X) :
    hk.kernelMeanEmbedding (empiricalMeasureOfFintype x : Measure X) =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i, hk.kolmogorovFeature (x i) := by
  rw [hk.kernelMeanEmbedding_def, empiricalMeasureOfFintype_toMeasure,
    ← empiricalFiniteMeasure_toMeasure]
  exact integral_empiricalFiniteMeasure_of_measurableSingletonClass hk.kolmogorovFeature

/-- Mean embedding of a finite empirical probability measure when `hk.kolmogorovFeature` is
strongly measurable. -/
theorem kernelMeanEmbedding_empiricalMeasureOfFintype_of_stronglyMeasurable
    {ι : Type*} [Fintype ι] [Nonempty ι] (hk : Matrix.PosSemidef k)
    (hsm : StronglyMeasurable hk.kolmogorovFeature) (x : ι → X) :
    hk.kernelMeanEmbedding (empiricalMeasureOfFintype x : Measure X) =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i, hk.kolmogorovFeature (x i) := by
  rw [hk.kernelMeanEmbedding_def]; exact integral_empiricalMeasureOfFintype hsm

end RealKernel

private lemma inner_sum_kolmogorovFeature {X α β : Type*} [Fintype α] [Fintype β]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (u : α → X) (v : β → X) :
    ⟪∑ a, hk.kolmogorovFeature (u a), ∑ b, hk.kolmogorovFeature (v b)⟫_ℝ =
      ∑ a, ∑ b, k (u a) (v b) := by
  rw [sum_inner]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [inner_sum]; exact Finset.sum_congr rfl fun b _ ↦ hk.inner_kolmogorovFeature (u a) (v b)

section EmpiricalAndUniversal

variable {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}

/-- **Biased two-sample V-statistic formula for squared empirical MMD** under
`[MeasurableSingletonClass X]`. -/
theorem mmdSq_empiricalMeasureOfFintype {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] [MeasurableSingletonClass X] (hk : Matrix.PosSemidef k)
    (x : ι → X) (y : κ → X) :
    hk.mmdSq (empiricalMeasureOfFintype x : Measure X) (empiricalMeasureOfFintype y : Measure X) =
      ((Fintype.card ι : ℝ) ^ 2)⁻¹ * (∑ i, ∑ i', k (x i) (x i')) -
        2 * ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))⁻¹ * (∑ i, ∑ j, k (x i) (y j)) +
        ((Fintype.card κ : ℝ) ^ 2)⁻¹ * (∑ j, ∑ j', k (y j) (y j')) := by
  rw [mmdSq_def, hk.kernelMeanEmbedding_empiricalMeasureOfFintype,
    hk.kernelMeanEmbedding_empiricalMeasureOfFintype, norm_sub_sq_real,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_sum_kolmogorovFeature]; ring

/-- For a characteristic kernel, `mmd hk μ ν = 0 ↔ μ = ν` on mean-embeddable probability
measures. -/
theorem mmd_eq_zero_iff_eq_of_isCharacteristicKernel {hk : Matrix.PosSemidef k}
    (hc : hk.IsCharacteristicKernel) {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : hk.IsMeanEmbeddable μ) (hν : hk.IsMeanEmbeddable ν) :
    mmd hk μ ν = 0 ↔ μ = ν := ⟨hc hμ hν, fun h ↦ h ▸ mmd_self hk μ⟩

/-- **Every continuous universal positive-semidefinite kernel on a compact metrizable Borel space
is characteristic.** -/
theorem isCharacteristicKernel_of_isUniversalKernel [TopologicalSpace X] [CompactSpace X]
    [BorelSpace X] [HasOuterApproxClosed X] (hk : Matrix.PosSemidef k)
    (hkc : Continuous (uncurry k)) (hku : TauCeti.IsUniversalKernel k) :
    hk.IsCharacteristicKernel := fun _ _ _ _ _ _ hmmd ↦
  (hk.kernelMeanEmbedding_inj hkc hku).mp (hk.mmd_eq_zero_iff.mp hmmd)

/-! ### 3. Lipschitz Pushforward Stability and Empirical McDiarmid Concentration -/

/-- Coupling upper bound on the MMD between pushforward measures `η.map f` and `η.map g`. -/
theorem norm_kernelMeanEmbedding_map_sub_le {V : Type*} [MeasurableSpace V]
    (hk : Matrix.PosSemidef k) {η : Measure V} {f g : V → X} (hf : AEMeasurable f η)
    (hg : AEMeasurable g η) (hIf : hk.IsMeanEmbeddable (η.map f))
    (hIg : hk.IsMeanEmbeddable (η.map g)) :
    mmd hk (η.map f) (η.map g) ≤
      ∫ v, ‖hk.kolmogorovFeature (f v) - hk.kolmogorovFeature (g v)‖ ∂η := by
  have hcf : Integrable (fun v ↦ hk.kolmogorovFeature (f v)) η :=
    (integrable_map_measure hIf.aestronglyMeasurable hf).mp hIf
  have hcg : Integrable (fun v ↦ hk.kolmogorovFeature (g v)) η :=
    (integrable_map_measure hIg.aestronglyMeasurable hg).mp hIg
  rw [mmd_def, hk.kernelMeanEmbedding_def, hk.kernelMeanEmbedding_def,
    integral_map hf hIf.aestronglyMeasurable, integral_map hg hIg.aestronglyMeasurable,
    ← integral_sub hcf hcg]
  exact norm_integral_le_integral_norm _

end EmpiricalAndUniversal

/-- **Lipschitz pushforward stability of MMD** on a seminormed space `X`. -/
theorem mmd_map_le_of_lipschitz {V X : Type*} [MeasurableSpace V] [SeminormedAddCommGroup X]
    [MeasurableSpace X] {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {η : Measure V}
    {f g : V → X} (hf : AEMeasurable f η) (hg : AEMeasurable g η)
    (hIf : hk.IsMeanEmbeddable (η.map f)) (hIg : hk.IsMeanEmbeddable (η.map g))
    {L : ℝ} (hlip : ∀ u u', ‖hk.kolmogorovFeature u - hk.kolmogorovFeature u'‖ ≤ L * ‖u - u'‖)
    (hInt : Integrable (fun v ↦ ‖f v - g v‖) η) :
    mmd hk (η.map f) (η.map g) ≤ L * ∫ v, ‖f v - g v‖ ∂η := by
  have hcf : Integrable (fun v ↦ hk.kolmogorovFeature (f v)) η :=
    (integrable_map_measure hIf.aestronglyMeasurable hf).mp hIf
  have hcg : Integrable (fun v ↦ hk.kolmogorovFeature (g v)) η :=
    (integrable_map_measure hIg.aestronglyMeasurable hg).mp hIg
  exact (hk.norm_kernelMeanEmbedding_map_sub_le hf hg hIf hIg).trans
    ((integral_mono (hcf.sub hcg).norm (hInt.const_mul L) fun v ↦ hlip (f v) (g v)).trans_eq
      (integral_const_mul L _))

section EmpiricalConcentration

variable {X ι : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype ι] [Nonempty ι] {k : X → X → ℝ}

/-- Coordinatewise `2 * B / |ι|` bounded differences of empirical MMD under
`[MeasurableSingletonClass X]`. -/
theorem hasBoundedDifferences_mmd_empiricalMeasureOfFintype
    (hk : Matrix.PosSemidef k) (P : Measure X) {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ x, k x x ≤ B ^ 2) :
    HasBoundedDifferences (fun ω : ι → X ↦ mmd hk P (empiricalMeasureOfFintype ω : Measure X))
      (fun _ ↦ 2 * B / (Fintype.card ι : ℝ)) := by
  rw [hasBoundedDifferences_iff]; intro i ω ω' hω
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine (hk.abs_mmd_sub_mmd_le P _ _).trans ?_
  rw [mmd_def, hk.kernelMeanEmbedding_empiricalMeasureOfFintype,
    hk.kernelMeanEmbedding_empiricalMeasureOfFintype, ← smul_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i (fun j _ hji ↦ by rw [hω j hji, sub_self])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hn_pos)]
  have hnorm : ‖hk.kolmogorovFeature (ω i) - hk.kolmogorovFeature (ω' i)‖ ≤ 2 * B := by
    linarith [norm_sub_le (hk.kolmogorovFeature (ω i)) (hk.kolmogorovFeature (ω' i)),
      hk.norm_kolmogorovFeature_le_of_diag_le_sq hB hbdd (ω i),
      hk.norm_kolmogorovFeature_le_of_diag_le_sq hB hbdd (ω' i)]
  exact (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hn_pos.le)).trans_eq (by ring)

private lemma integrable_and_integral_mmdSq_emp_le (hk : Matrix.PosSemidef k) (P : Measure X)
    [IsProbabilityMeasure P] (hP : hk.IsMeanEmbeddable P) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ x, k x x ≤ B ^ 2) :
    Integrable (fun ω : ι → X ↦ hk.mmdSq P (empiricalMeasureOfFintype ω : Measure X))
      (Measure.pi fun _ : ι ↦ P) ∧
      ∫ ω, hk.mmdSq P (empiricalMeasureOfFintype ω : Measure X) ∂Measure.pi (fun _ : ι ↦ P) ≤
        B ^ 2 / (Fintype.card ι : ℝ) := by
  classical
  set πP : Measure (ι → X) := Measure.pi (fun _ : ι ↦ P)
  set μP : hk.KolmogorovSpace := hk.kernelMeanEmbedding P
  set Z : ι → (ι → X) → hk.KolmogorovSpace := fun i ω ↦ hk.kolmogorovFeature (ω i) - μP
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hdiff_le : ∀ x, ‖hk.kolmogorovFeature x - μP‖ ≤ 2 * B := fun x ↦ by
    linarith [norm_sub_le (hk.kolmogorovFeature x) μP,
      hk.norm_kolmogorovFeature_le_of_diag_le_sq hB hbdd x,
      hk.norm_kernelMeanEmbedding_le_of_bounded P hB hbdd]
  have hZ_int : ∀ i, Integrable (Z i) πP := fun i ↦
    ((measurePreserving_eval (fun _ : ι ↦ P) i).integrable_comp_of_integrable hP).sub
      (integrable_const μP)
  have hZZ_int : ∀ i j, Integrable (fun ω ↦ ⟪Z i ω, Z j ω⟫_ℝ) πP := fun i j ↦
    Integrable.of_bound ((hZ_int i).aestronglyMeasurable.inner (hZ_int j).aestronglyMeasurable)
      (4 * B ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hdiff_le (ω i)) (hdiff_le (ω j))
          (norm_nonneg _) (by positivity)).trans_eq (by ring)))
  have hsq_eq : ∀ ω, hk.mmdSq P (empiricalMeasureOfFintype ω : Measure X) =
      ((Fintype.card ι : ℝ)⁻¹) ^ 2 * ∑ i, ∑ j, ⟪Z i ω, Z j ω⟫_ℝ := fun ω ↦ by
    have havg : μP - (Fintype.card ι : ℝ)⁻¹ • ∑ i, hk.kolmogorovFeature (ω i) =
        -((Fintype.card ι : ℝ)⁻¹ • ∑ i, Z i ω) := by
      rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]; abel
    rw [mmdSq_def, hk.kernelMeanEmbedding_empiricalMeasureOfFintype, havg, norm_neg, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  simp_rw [hsq_eq]
  refine ⟨(integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hZZ_int i j).const_mul
    _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hZZ_int i j]
  have h_off : ∀ i j : ι, i ≠ j → ∫ ω, ⟪Z i ω, Z j ω⟫_ℝ ∂πP = 0 := fun i j hij ↦ by
    rw [← TauCeti.integral_integral_update_pi (fun _ : ι ↦ P) i (hZZ_int i j)]
    have hzero : ∀ ω : ι → X, ∫ y, ⟪Z i (update ω i y), Z j (update ω i y)⟫_ℝ ∂P = 0 := fun ω ↦ by
      have hupd : (fun y ↦ ⟪Z i (update ω i y), Z j (update ω i y)⟫_ℝ) =
          fun y ↦ ⟪Z j ω, hk.kolmogorovFeature y - μP⟫_ℝ := by
        ext y; simp [Z, update_of_ne hij.symm, real_inner_comm]
      have hint := integral_inner (𝕜 := ℝ) (c := Z j ω) (hP.sub (integrable_const μP))
      dsimp only [Pi.sub_apply] at hint
      rw [hupd, hint, integral_sub hP (integrable_const μP)]; simp [μP, hk.kernelMeanEmbedding_def]
    simp [hzero]
  have h_diag : ∀ i : ι, ∫ ω, ⟪Z i ω, Z i ω⟫_ℝ ∂πP ≤ B ^ 2 := fun i ↦ by
    rw [← TauCeti.integral_integral_update_pi (fun _ : ι ↦ P) i (hZZ_int i i)]
    simp only [Z, update_self, real_inner_self_eq_norm_sq, integral_const, probReal_univ, one_smul]
    have hnorm_sq : Integrable (fun x ↦ ‖hk.kolmogorovFeature x - μP‖ ^ 2) P :=
      Integrable.of_bound ((hP.sub (integrable_const μP)).aestronglyMeasurable.norm.pow 2)
        (4 * B ^ 2) (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [hdiff_le x, norm_nonneg (hk.kolmogorovFeature x - μP)])
    have hle := integral_mono hnorm_sq
      ((integrable_const _).sub ((hP.const_inner μP).const_mul 2)) fun x ↦
        show ‖hk.kolmogorovFeature x - μP‖ ^ 2 ≤
          B ^ 2 + ‖μP‖ ^ 2 - 2 * ⟪μP, hk.kolmogorovFeature x⟫_ℝ by
            rw [norm_sub_sq_real, real_inner_comm]
            linarith [show ‖hk.kolmogorovFeature x‖ ^ 2 ≤ B ^ 2 by
              simpa [hk.norm_kolmogorovFeature_sq] using hbdd x]
    dsimp only [Pi.sub_apply] at hle
    rw [integral_sub (integrable_const (B ^ 2 + ‖μP‖ ^ 2)) ((hP.const_inner μP).const_mul 2),
      integral_const_mul, integral_inner hP, ← hk.kernelMeanEmbedding_def,
      real_inner_self_eq_norm_sq] at hle
    simp only [integral_const, probReal_univ, one_smul] at hle
    linarith [sq_nonneg ‖μP‖]
  have hsum_le : ∑ i : ι, ∫ ω, (∑ j : ι, ⟪Z i ω, Z j ω⟫_ℝ) ∂πP ≤ (Fintype.card ι : ℝ) * B ^ 2 := by
    refine (Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hZZ_int i j).trans
      (Finset.sum_eq_single i (fun j _ hji ↦ h_off i j hji.symm)
        fun hi ↦ absurd (Finset.mem_univ i) hi)).trans_le ?_
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h_diag i
  exact (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)).trans_eq (by field_simp [hn_ne])

/-- **Expected squared empirical MMD bound** `𝔼[MMD²(P, P̂)] ≤ B² / |ι|`. -/
theorem integral_mmdSq_empiricalMeasureOfFintype_le
    (hk : Matrix.PosSemidef k) (P : Measure X) [IsProbabilityMeasure P]
    (hP : hk.IsMeanEmbeddable P) {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ x, k x x ≤ B ^ 2) :
    ∫ ω, hk.mmdSq P (empiricalMeasureOfFintype ω : Measure X) ∂Measure.pi (fun _ : ι ↦ P) ≤
      B ^ 2 / (Fintype.card ι : ℝ) :=
  (hk.integrable_and_integral_mmdSq_emp_le P hP hB hbdd).2

/-- **Expected empirical MMD bound** `𝔼[MMD(P, P̂)] ≤ B / √|ι|`. -/
theorem integral_mmd_empiricalMeasureOfFintype_le
    (hk : Matrix.PosSemidef k) (P : Measure X) [IsProbabilityMeasure P]
    (hP : hk.IsMeanEmbeddable P) {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ x, k x x ≤ B ^ 2) :
    ∫ ω, mmd hk P (empiricalMeasureOfFintype ω : Measure X) ∂Measure.pi (fun _ : ι ↦ P) ≤
      B / √(Fintype.card ι : ℝ) := by
  have hsq := hk.integrable_and_integral_mmdSq_emp_le (ι := ι) P hP hB hbdd
  set πP : Measure (ι → X) := Measure.pi (fun _ : ι ↦ P)
  set f : (ι → X) → ℝ := fun ω ↦ mmd hk P (empiricalMeasureOfFintype ω : Measure X)
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hf : Integrable f πP
  · have hbound : ∀ c : ℝ, 0 < c → 2 * c * ∫ ω, f ω ∂πP ≤ B ^ 2 / (Fintype.card ι : ℝ) + c ^ 2 :=
      fun c _ ↦ by
        have hmono := integral_mono ((hf.const_mul (2 * c)).sub (integrable_const (c ^ 2))) hsq.1
          fun ω ↦ show 2 * c * f ω - c ^ 2 ≤ hk.mmdSq P _ by
            rw [hk.mmdSq_eq_sq]; nlinarith [sq_nonneg (f ω - c)]
        dsimp only [Pi.sub_apply] at hmono
        rw [integral_sub (hf.const_mul (2 * c)) (integrable_const (c ^ 2)), integral_const_mul,
          integral_const, probReal_univ, one_smul] at hmono
        linarith [hsq.2]
    rcases eq_or_lt_of_le hB with rfl | hBpos
    · rw [zero_div]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h := hbound (2 * ε) (by positivity)
      rw [zero_pow two_ne_zero, zero_div, zero_add] at h
      exact (zero_add ε).symm ▸
        (mul_le_mul_iff_of_pos_left (by positivity : 0 < 4 * ε)).mp (by linarith)
    · set c : ℝ := B / √(Fintype.card ι : ℝ)
      have hc_pos : 0 < c := div_pos hBpos (Real.sqrt_pos.mpr hn_pos)
      have hc_sq : c ^ 2 = B ^ 2 / (Fintype.card ι : ℝ) := by rw [div_pow, Real.sq_sqrt hn_pos.le]
      nlinarith [hbound c hc_pos]
  · rw [integral_undef hf]; positivity

private lemma measurable_mmd_emp_of_measurable_uncurry
    (hk : Matrix.PosSemidef k) (hmk : Measurable (uncurry k)) (P : Measure X)
    [IsProbabilityMeasure P] (hP : hk.IsMeanEmbeddable P) :
    Measurable (fun ω : ι → X ↦ mmd hk P (empiricalMeasureOfFintype ω : Measure X)) := by
  have hsec : Measurable (fun y : X ↦ ∫ x, k x y ∂P) :=
    (hmk.stronglyMeasurable.comp_measurable measurable_swap).integral_prod_right'.measurable
  have havg : ∀ (ω : ι → X) (g : X → ℝ),
      ∫ y, g y ∂(empiricalMeasureOfFintype ω : Measure X) =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, g (ω i) := fun ω g ↦ by
    rw [empiricalMeasureOfFintype_toMeasure, ← empiricalFiniteMeasure_toMeasure]
    simpa [smul_eq_mul] using integral_empiricalFiniteMeasure_of_measurableSingletonClass g
  have hsq_eq : (fun ω : ι → X ↦ hk.mmdSq P (empiricalMeasureOfFintype ω : Measure X)) =
      fun ω ↦ (∫ y, ∫ x, k x y ∂P ∂P) - 2 * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ∫ x, k x (ω i) ∂P) +
        (((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, k (ω i) (ω j)) := funext fun ω ↦ by
    rw [hk.mmdSq_eq_integral hP (hk.isMeanEmbeddable_empiricalMeasureOfFintype ω),
      havg ω (fun y ↦ ∫ x, k x y ∂P)]
    congr 1; simp_rw [havg ω (fun x ↦ k x _)]
    rw [havg ω (fun y ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i, k (ω i) y), ← Finset.mul_sum,
      Finset.sum_comm]; ring
  have hsq_meas : Measurable (fun ω : ι → X ↦
      hk.mmdSq P (empiricalMeasureOfFintype ω : Measure X)) :=
    hsq_eq ▸ (measurable_const.sub (measurable_const.mul (measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦ hsec.comp (measurable_pi_apply i))))).add
      (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
        hmk.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j) :
          Measurable fun ω : ι → X ↦ (ω i, ω j))))
  exact (funext fun ω ↦ (hk.mmd_eq_sqrt_mmdSq P _).symm) ▸
    Real.continuous_sqrt.measurable.comp hsq_meas

/-- **Exponential McDiarmid tail bound for empirical MMD** (`t ≥ 0`). -/
theorem measureReal_mmd_empiricalMeasureOfFintype_ge_le_exp
    (hk : Matrix.PosSemidef k) (hmk : Measurable (uncurry k)) (P : Measure X)
    [IsProbabilityMeasure P] (hP : hk.IsMeanEmbeddable P) {B : ℝ} (hB : 0 < B)
    (hbdd : ∀ x, k x x ≤ B ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι ↦ P).real
        {ω | B / √(Fintype.card ι : ℝ) + √(2 * B ^ 2 * t / (Fintype.card ι : ℝ)) ≤
          mmd hk P (empiricalMeasureOfFintype ω : Measure X)} ≤ Real.exp (-t) := by
  set ε : ℝ := √(2 * B ^ 2 * t / (Fintype.card ι : ℝ))
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hE := hk.integral_mmd_empiricalMeasureOfFintype_le (ι := ι) P hP hB.le hbdd
  have hsub : {ω : ι → X | B / √(Fintype.card ι : ℝ) + ε ≤
        mmd hk P (empiricalMeasureOfFintype ω : Measure X)} ⊆
      {ω : ι → X | ε ≤ mmd hk P (empiricalMeasureOfFintype ω : Measure X) -
        ∫ y, mmd hk P (empiricalMeasureOfFintype y : Measure X)
          ∂Measure.pi (fun _ : ι ↦ P)} := fun _ hω ↦ by
    simp only [mem_ofPred_eq] at hω ⊢; linarith [hE]
  have hmc := (hk.hasBoundedDifferences_mmd_empiricalMeasureOfFintype (ι := ι) P hB.le hbdd)
    |>.measureReal_sub_integral_ge_le (fun _ : ι ↦ P)
      (hk.measurable_mmd_emp_of_measurable_uncurry hmk P hP) (ε := ε) (Real.sqrt_nonneg _)
  have hexp_eq : -2 * ε ^ 2 / (∑ _ : ι, (2 * B / (Fintype.card ι : ℝ)) ^ 2) = -t := by
    rw [Real.sq_sqrt (by positivity), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hn_pos.ne', hB.ne']
  exact (measureReal_mono hsub).trans (hmc.trans_eq (congrArg Real.exp hexp_eq))

/-- **High-probability empirical MMD concentration bound** (`δ ∈ (0, 1)`). -/
theorem measureReal_mmd_empiricalMeasureOfFintype_ge_le
    (hk : Matrix.PosSemidef k) (hmk : Measurable (uncurry k)) (P : Measure X)
    [IsProbabilityMeasure P] (hP : hk.IsMeanEmbeddable P) {B : ℝ} (hB : 0 < B)
    (hbdd : ∀ x, k x x ≤ B ^ 2) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    (Measure.pi fun _ : ι ↦ P).real
        {ω | √(2 * B ^ 2 / (Fintype.card ι : ℝ)) * (1 + √(Real.log (1 / δ))) ≤
          mmd hk P (empiricalMeasureOfFintype ω : Measure X)} ≤ δ := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ.1).mpr hδ.2.le)
  have hsub : {ω : ι → X | √(2 * B ^ 2 / (Fintype.card ι : ℝ)) * (1 + √(Real.log (1 / δ))) ≤
        mmd hk P (empiricalMeasureOfFintype ω : Measure X)} ⊆
      {ω : ι → X | B / √(Fintype.card ι : ℝ) +
        √(2 * B ^ 2 * Real.log (1 / δ) / (Fintype.card ι : ℝ)) ≤
        mmd hk P (empiricalMeasureOfFintype ω : Measure X)} := fun _ hω ↦ by
    have h1 : B / √(Fintype.card ι : ℝ) ≤ √(2 * B ^ 2 / (Fintype.card ι : ℝ)) := by
      rw [show B / √(Fintype.card ι : ℝ) = √(B ^ 2 / (Fintype.card ι : ℝ)) by
        rw [Real.sqrt_div (sq_nonneg B), Real.sqrt_sq hB.le]]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith [sq_nonneg B]) hn_pos.le)
    have h2 : √(2 * B ^ 2 * Real.log (1 / δ) / (Fintype.card ι : ℝ)) =
        √(2 * B ^ 2 / (Fintype.card ι : ℝ)) * √(Real.log (1 / δ)) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    exact (by linarith : B / √(Fintype.card ι : ℝ) + _ ≤ _).trans hω
  have hexp : Real.exp (-Real.log (1 / δ)) = δ := by
    rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ.1), one_div, inv_inv]
  exact (measureReal_mono hsub).trans
    ((hk.measureReal_mmd_empiricalMeasureOfFintype_ge_le_exp hmk P hP hB hbdd hlog).trans_eq hexp)

end EmpiricalConcentration

end Matrix.PosSemidef

namespace Matrix

/-! ### 4. Gaussian RBF Kernel on Real Inner Product Spaces and Separation Witnesses -/

section GaussianRbf

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The *Gaussian radial basis function (RBF) kernel* `exp (- ‖x - y‖ ^ 2 / (2 * σ ^ 2))` of
bandwidth `σ : ℝ` on a seminormed group `E`. -/
def gaussianRbfKernel (σ : ℝ) (x y : E) : ℝ := Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))

theorem gaussianRbfKernel_def (σ : ℝ) :
    gaussianRbfKernel (E := E) σ = fun x y ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) := by rfl

@[grind =] theorem gaussianRbfKernel_apply (σ : ℝ) (x y : E) :
    gaussianRbfKernel σ x y = Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) := by rfl

@[simp] theorem gaussianRbfKernel_self (σ : ℝ) (x : E) : gaussianRbfKernel σ x x = 1 := by
  simp [gaussianRbfKernel]

theorem gaussianRbfKernel_comm (σ : ℝ) (x y : E) :
    gaussianRbfKernel σ x y = gaussianRbfKernel σ y x := by simp [gaussianRbfKernel, norm_sub_rev]

theorem gaussianRbfKernel_pos (σ : ℝ) (x y : E) : 0 < gaussianRbfKernel σ x y := Real.exp_pos _

theorem gaussianRbfKernel_le_one (σ : ℝ) (x y : E) : gaussianRbfKernel σ x y ≤ 1 :=
  (gaussianRbfKernel_apply σ x y).symm ▸ Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

/-- Joint continuity of `Matrix.gaussianRbfKernel σ` on `E × E`. -/
theorem continuous_uncurry_gaussianRbfKernel (σ : ℝ) :
    Continuous (uncurry (gaussianRbfKernel (E := E) σ)) :=
  Real.continuous_exp.comp
    ((((continuous_fst.sub continuous_snd).norm.pow 2).neg).div_const (2 * σ ^ 2))

/-- **Positive semidefiniteness of the Gaussian RBF kernel** on any real inner product space for
bandwidth `0 < σ`. -/
theorem posSemidef_gaussianRbfKernel [InnerProductSpace ℝ E] {σ : ℝ} (hσ : 0 < σ) :
    Matrix.PosSemidef (gaussianRbfKernel (E := E) σ) := by
  have ht : 0 ≤ (2 * σ ^ 2)⁻¹ := (inv_pos.mpr (mul_pos zero_lt_two (sq_pos_of_pos hσ))).le
  have hpsd := (TauCeti.isConditionallyNegDef_norm_sub_sq (V := E)).posSemidef_real_exp_of_nonneg ht
  have heq : (fun x y : E ↦ Real.exp (-((2 * σ ^ 2)⁻¹ * ‖x - y‖ ^ 2))) =
      gaussianRbfKernel (E := E) σ := by ext x y; rw [gaussianRbfKernel_apply]; ring_nf
  exact heq ▸ hpsd

/-- **Canonical feature Lipschitz bound for the Gaussian RBF kernel** with constant `1 / σ`. -/
theorem norm_kolmogorovFeature_posSemidef_gaussianRbfKernel_sub_le [InnerProductSpace ℝ E]
    {σ : ℝ} (hσ : 0 < σ) (x y : E) :
    ‖(posSemidef_gaussianRbfKernel hσ).kolmogorovFeature x -
        (posSemidef_gaussianRbfKernel hσ).kolmogorovFeature y‖ ≤ (1 / σ) * ‖x - y‖ := by
  have hsq : ‖(posSemidef_gaussianRbfKernel hσ).kolmogorovFeature x -
        (posSemidef_gaussianRbfKernel hσ).kolmogorovFeature y‖ ^ 2 ≤ ((1 / σ) * ‖x - y‖) ^ 2 := by
    rw [(posSemidef_gaussianRbfKernel hσ).norm_kolmogorovFeature_sub_sq]
    simp only [RCLike.re_to_real, gaussianRbfKernel_self, gaussianRbfKernel_apply, neg_div]
    have hexp := Real.add_one_le_exp (-(‖x - y‖ ^ 2 / (2 * σ ^ 2)))
    have hring : 2 * (‖x - y‖ ^ 2 / (2 * σ ^ 2)) = ((1 / σ) * ‖x - y‖) ^ 2 := by
      field_simp [hσ.ne']
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt

end GaussianRbf

/-- **Positive separation witness.** On `ℝ`, the unit-bandwidth Gaussian RBF kernel assigns
strictly positive squared MMD to `Measure.dirac 0` and `Measure.dirac 1`. -/
theorem mmdSq_posSemidef_gaussianRbfKernel_dirac_zero_one_pos :
    0 < (posSemidef_gaussianRbfKernel (E := ℝ) one_pos).mmdSq
      (Measure.dirac (0 : ℝ)) (Measure.dirac 1) := by
  rw [(posSemidef_gaussianRbfKernel (E := ℝ) one_pos).mmdSq_dirac]
  simp only [gaussianRbfKernel_self, gaussianRbfKernel_apply, zero_sub, norm_neg, norm_one,
    one_pow, mul_one]
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) / 2 < 0)]

/-- The constant kernel `(x, y) ↦ 1` is positive semidefinite on any type `X`. -/
theorem posSemidef_const_one (X : Type*) : Matrix.PosSemidef (fun _ _ : X ↦ (1 : ℝ)) := by
  refine ⟨show (Matrix.of fun _ _ : X ↦ (1 : ℝ)).IsHermitian by ext x y; simp, fun v ↦ ?_⟩
  have hsum : (v.sum fun _ a ↦ v.sum fun _ b ↦ star a * (1 : ℝ) * b) =
      (v.sum fun _ a ↦ a) ^ 2 := by
    simp only [star_trivial, mul_one, ← Finsupp.mul_sum, ← Finsupp.sum_mul, sq]
  exact hsum ▸ sq_nonneg _

/-- For the constant-one positive-semidefinite kernel, every pair of probability measures has
zero MMD. -/
theorem mmd_posSemidef_const_one_eq_zero {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    mmd (posSemidef_const_one X) μ ν = 0 := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hconst : (posSemidef_const_one X).kolmogorovFeature =
      fun _ ↦ (posSemidef_const_one X).kolmogorovFeature x₀ := funext fun x ↦ by
    have hsq : ‖(posSemidef_const_one X).kolmogorovFeature x -
        (posSemidef_const_one X).kolmogorovFeature x₀‖ ^ 2 = 0 := by
      rw [(posSemidef_const_one X).norm_kolmogorovFeature_sub_sq]; norm_num
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  rw [mmd_def, PosSemidef.kernelMeanEmbedding_def,
    PosSemidef.kernelMeanEmbedding_def, hconst]; simp

/-- **Sharpness witness (`¬ IsCharacteristicKernel`).** On `Bool`, the constant-one kernel is
positive semidefinite and bounded, yet fails to be characteristic. -/
theorem not_isCharacteristicKernel_posSemidef_const_one_bool :
    ¬ (posSemidef_const_one Bool).IsCharacteristicKernel := fun hc ↦ by
  have heq : (Measure.dirac true : Measure Bool) = Measure.dirac false :=
    hc ((posSemidef_const_one Bool).isMeanEmbeddable_dirac true)
      ((posSemidef_const_one Bool).isMeanEmbeddable_dirac false)
      (mmd_posSemidef_const_one_eq_zero _ _)
  have hval := congrArg (fun m : Measure Bool ↦ m {true}) heq
  simp at hval

end Matrix

end
