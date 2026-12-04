module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# One-Dimensional Half-Line, Bulk, and Boundary Spatial Moments

This module develops, under standard Lean axioms, the one-dimensional calculus of normalized
half-line, full-line bulk, and boundary-layer spatial moments of measurable kernels `K : ℝ → ℝ`,
together with explicit closed-form evaluations for symmetric exponential kernels.

## Main declarations

* `Distribution.halfLineMoment`, `Distribution.bulkMoment`, `Distribution.boundaryMoment`:
  normalized half-line, full-line bulk, and boundary-layer spatial moments of order `n` for a
  kernel `K : ℝ → ℝ`, with `_def` and `@[simp, grind =]` evaluation lemmas
  (`Distribution.halfLineMoment_of_pos`, `Distribution.halfLineMoment_of_nonpos`,
  `Distribution.halfLineMoment_zero_left`, `Distribution.bulkMoment_zero_left`,
  `Distribution.bulkMoment_zero`, `Distribution.boundaryMoment_of_pos`,
  `Distribution.boundaryMoment_of_nonpos`, `Distribution.boundaryMoment_zero_left`).
* `Distribution.halfLineMoment_eq_bulkMoment_sub_boundaryMoment`: bulk–boundary decomposition
  `halfLineMoment K n z = bulkMoment K n - boundaryMoment K n z` for `z > 0`.
* `Distribution.bulkMoment_eq_zero_of_even_of_odd`: parity vanishing of odd-order bulk moments for
  even kernels.
* `Distribution.tendsto_boundaryMoment_atTop`, `Distribution.tendsto_halfLineMoment_atTop`:
  far-field decay of `boundaryMoment K n z` and convergence of `halfLineMoment K n z` to
  `bulkMoment K n` as `z → +∞`.
* `Distribution.tendsto_boundaryMoment_nhdsGT_zero_eq_Ioi`,
  `Distribution.tendsto_boundaryMoment_nhdsGT_zero`: boundary limit of `boundaryMoment K n z` as
  `z → 0⁺` for even kernels.
* `Distribution.expKernel`: symmetric exponential kernel `(A / ℓ) * Real.exp (-|Z| / ℓ)` with
  parity, positivity, global polynomial-moment integrability, and exact moment evaluations
  (`Distribution.integral_Ioi_pow_mul_expKernel`, `Distribution.bulkMoment_expKernel_of_even`,
  `Distribution.bulkMoment_expKernel_zero`, `Distribution.bulkMoment_expKernel_of_odd`,
  `Distribution.boundaryMoment_expKernel_zero`, `Distribution.boundaryMoment_expKernel_one`,
  `Distribution.halfLineMoment_expKernel_zero`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Distribution

/-! ### Section 1: Half-line, bulk, and boundary spatial moments -/

/-- Normalized half-line spatial moment of order `n` at depth `z > 0` for a kernel `K : ℝ → ℝ`:
`(1 / n!) * ∫ Z in Ici (-z), Z ^ n * K Z` for `z > 0`, and `0` for `z ≤ 0`. -/
def halfLineMoment (K : ℝ → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  if 0 < z then (1 / (n.factorial : ℝ)) * ∫ Z in Ici (-z), Z ^ n * K Z else 0

/-- Normalized full-line bulk spatial moment of order `n` for a kernel `K : ℝ → ℝ`:
`(1 / n!) * ∫ Z : ℝ, Z ^ n * K Z`. -/
def bulkMoment (K : ℝ → ℝ) (n : ℕ) : ℝ :=
  (1 / (n.factorial : ℝ)) * ∫ Z : ℝ, Z ^ n * K Z

/-- Normalized boundary-layer spatial moment of order `n` at depth `z > 0` for a kernel
`K : ℝ → ℝ`: `(1 / n!) * ∫ Z in Iic (-z), Z ^ n * K Z` for `z > 0`, and `0` for `z ≤ 0`. -/
def boundaryMoment (K : ℝ → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  if 0 < z then (1 / (n.factorial : ℝ)) * ∫ Z in Iic (-z), Z ^ n * K Z else 0

/-- Definitional unfolding of `Distribution.halfLineMoment`. -/
theorem halfLineMoment_def (K : ℝ → ℝ) (n : ℕ) (z : ℝ) :
    halfLineMoment K n z =
      if 0 < z then (1 / (n.factorial : ℝ)) * ∫ Z in Ici (-z), Z ^ n * K Z else 0 := by
  rfl

/-- Definitional unfolding of `Distribution.bulkMoment`. -/
theorem bulkMoment_def (K : ℝ → ℝ) (n : ℕ) :
    bulkMoment K n = (1 / (n.factorial : ℝ)) * ∫ Z : ℝ, Z ^ n * K Z := by
  rfl

/-- Definitional unfolding of `Distribution.boundaryMoment`. -/
theorem boundaryMoment_def (K : ℝ → ℝ) (n : ℕ) (z : ℝ) :
    boundaryMoment K n z =
      if 0 < z then (1 / (n.factorial : ℝ)) * ∫ Z in Iic (-z), Z ^ n * K Z else 0 := by
  rfl

@[simp, grind =]
theorem halfLineMoment_of_pos (K : ℝ → ℝ) (n : ℕ) {z : ℝ} (hz : 0 < z) :
    halfLineMoment K n z = (1 / (n.factorial : ℝ)) * ∫ Z in Ici (-z), Z ^ n * K Z := by
  simp [halfLineMoment, hz]

@[simp, grind =]
theorem halfLineMoment_of_nonpos (K : ℝ → ℝ) (n : ℕ) {z : ℝ} (hz : z ≤ 0) :
    halfLineMoment K n z = 0 := by
  simp [halfLineMoment, hz]

@[simp, grind =]
theorem halfLineMoment_zero_left (n : ℕ) (z : ℝ) :
    halfLineMoment (fun _ ↦ 0) n z = 0 := by
  simp [halfLineMoment]

@[simp, grind =]
theorem bulkMoment_zero_left (n : ℕ) :
    bulkMoment (fun _ ↦ 0) n = 0 := by
  simp [bulkMoment]

/-- Zeroth bulk moment equals the unweighted full-line integral `∫ Z : ℝ, K Z`. -/
@[simp, grind =]
theorem bulkMoment_zero (K : ℝ → ℝ) :
    bulkMoment K 0 = ∫ Z : ℝ, K Z := by
  simp [bulkMoment]

/-- Second bulk moment equals `(1 / 2) * ∫ Z : ℝ, Z ^ 2 * K Z`. -/
theorem bulkMoment_two (K : ℝ → ℝ) :
    bulkMoment K 2 = (1 / 2 : ℝ) * ∫ Z : ℝ, Z ^ 2 * K Z := by
  rw [bulkMoment_def]
  norm_num

@[simp, grind =]
theorem boundaryMoment_of_pos (K : ℝ → ℝ) (n : ℕ) {z : ℝ} (hz : 0 < z) :
    boundaryMoment K n z = (1 / (n.factorial : ℝ)) * ∫ Z in Iic (-z), Z ^ n * K Z := by
  simp [boundaryMoment, hz]

@[simp, grind =]
theorem boundaryMoment_of_nonpos (K : ℝ → ℝ) (n : ℕ) {z : ℝ} (hz : z ≤ 0) :
    boundaryMoment K n z = 0 := by
  simp [boundaryMoment, hz]

@[simp, grind =]
theorem boundaryMoment_zero_left (n : ℕ) (z : ℝ) :
    boundaryMoment (fun _ ↦ 0) n z = 0 := by
  simp [boundaryMoment]

/-- Bulk–boundary decomposition: for `z > 0` and integrable `Z ↦ Z ^ n * K Z`,
`halfLineMoment K n z = bulkMoment K n - boundaryMoment K n z`. -/
theorem halfLineMoment_eq_bulkMoment_sub_boundaryMoment (K : ℝ → ℝ) (n : ℕ) {z : ℝ} (hz : 0 < z)
    (hK : Integrable (fun Z ↦ Z ^ n * K Z)) :
    halfLineMoment K n z = bulkMoment K n - boundaryMoment K n z := by
  rw [halfLineMoment_of_pos K n hz, bulkMoment_def, boundaryMoment_of_pos K n hz]
  have hsplit : (∫ Z in Iic (-z), Z ^ n * K Z) + ∫ Z in Ioi (-z), Z ^ n * K Z =
      ∫ Z : ℝ, Z ^ n * K Z := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hK.integrableOn hK.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
  rw [← integral_Ici_eq_integral_Ioi] at hsplit
  change (∫ Z in Iic (-z), Z ^ n * K Z) + ∫ Z in Ici (-z), Z ^ n * K Z =
      ∫ Z : ℝ, Z ^ n * K Z at hsplit
  rw [← hsplit]
  ring

private theorem even_apply_abs {K : ℝ → ℝ} (hK : Function.Even K) (Z : ℝ) : K |Z| = K Z := by
  rcases le_total 0 Z with hZ | hZ
  · rw [abs_of_nonneg hZ]
  · rw [abs_of_nonpos hZ, hK Z]

/-- Parity vanishing: if `K` is even and `n` is odd, then `bulkMoment K n = 0`. -/
theorem bulkMoment_eq_zero_of_even_of_odd {K : ℝ → ℝ} (hK : Function.Even K)
    {n : ℕ} (hn : Odd n) :
    bulkMoment K n = 0 := by
  rw [bulkMoment_def]
  have hneg : (∫ Z : ℝ, (-Z) ^ n * K (-Z)) = ∫ Z : ℝ, Z ^ n * K Z := by
    have hmap := (Homeomorph.neg ℝ).measurableEmbedding.integral_map
      (μ := (volume : Measure ℝ)) (fun Z : ℝ ↦ Z ^ n * K Z)
    change (∫ y : ℝ, y ^ n * K y ∂Measure.map Neg.neg volume) = _ at hmap
    rw [Measure.map_neg_eq_self] at hmap
    exact hmap.symm
  have hodd : (fun Z : ℝ ↦ (-Z) ^ n * K (-Z)) = fun Z : ℝ ↦ -(Z ^ n * K Z) := by
    ext Z
    rw [hn.neg_pow, hK Z, neg_mul]
  rw [hodd, integral_neg] at hneg
  have hint : (∫ Z : ℝ, Z ^ n * K Z) = 0 := by linarith
  rw [hint, mul_zero]

/-- Far-field decay: `boundaryMoment K n z → 0` as `z → +∞`. -/
theorem tendsto_boundaryMoment_atTop (K : ℝ → ℝ) (n : ℕ) :
    Tendsto (boundaryMoment K n) atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun Z ↦ Z ^ n * K Z
  by_cases h : ∃ z₀ : ℝ, 0 < z₀ ∧ IntegrableOn f (Iic (-z₀))
  · obtain ⟨z₀, hz₀, hint⟩ := h
    let F : ℝ → ℝ → ℝ := fun z Z ↦ (Iic (-z)).indicator f Z
    have hmeas : ∀ᶠ z in atTop, AEStronglyMeasurable (F z) (volume.restrict (Iic (-z₀))) := by
      filter_upwards [eventually_ge_atTop z₀] with z _
      exact hint.aestronglyMeasurable.indicator measurableSet_Iic
    have hbound : ∀ z : ℝ, ∀ᵐ Z ∂(volume.restrict (Iic (-z₀))), ‖F z Z‖ ≤ ‖f Z‖ :=
      fun z ↦ ae_of_all _ fun Z ↦ norm_indicator_le_norm_self f Z
    have hlim : ∀ᵐ Z ∂(volume.restrict (Iic (-z₀))),
        Tendsto (fun z ↦ F z Z) atTop (𝓝 0) := by
      refine ae_of_all _ fun Z ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (-Z)] with z hz
      have hnot : Z ∉ Iic (-z) := by simp [mem_Iic]; linarith
      simp [F, indicator_of_notMem hnot]
    have htend := tendsto_integral_filter_of_dominated_convergence
      (fun Z ↦ ‖f Z‖) hmeas (Filter.Eventually.of_forall hbound) hint.norm hlim
    simp only [integral_zero] at htend
    have hmul : Tendsto (fun z ↦ (1 / (n.factorial : ℝ)) * ∫ Z in Iic (-z₀), F z Z)
        atTop (𝓝 0) := by
      simpa using htend.const_mul (1 / (n.factorial : ℝ))
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop z₀] with z hz
    have hz_pos : 0 < z := hz₀.trans_le hz
    rw [boundaryMoment_of_pos K n hz_pos]
    congr 1
    simp only [F]
    rw [setIntegral_indicator measurableSet_Iic,
      inter_eq_self_of_subset_right (Iic_subset_Iic.mpr (neg_le_neg hz))]
  · push Not at h
    have hzero : boundaryMoment K n = fun _ ↦ 0 := by
      ext z
      rcases le_or_gt z 0 with hz | hz
      · exact boundaryMoment_of_nonpos K n hz
      · rw [boundaryMoment_of_pos K n hz, integral_undef (h z hz), mul_zero]
    rw [hzero]
    exact tendsto_const_nhds

/-- Far-field bulk convergence: when `Z ↦ Z ^ n * K Z` is integrable on `ℝ`,
`halfLineMoment K n z → bulkMoment K n` as `z → +∞`. -/
theorem tendsto_halfLineMoment_atTop (K : ℝ → ℝ) (n : ℕ)
    (hK : Integrable (fun Z ↦ Z ^ n * K Z)) :
    Tendsto (halfLineMoment K n) atTop (𝓝 (bulkMoment K n)) := by
  have hsub : Tendsto (fun z ↦ bulkMoment K n - boundaryMoment K n z)
      atTop (𝓝 (bulkMoment K n - 0)) :=
    tendsto_const_nhds.sub (tendsto_boundaryMoment_atTop K n)
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  exact (halfLineMoment_eq_bulkMoment_sub_boundaryMoment K n hz hK).symm

/-- Boundary limit of `boundaryMoment K n z` as `z → 0⁺` for an even kernel `K` and any `n : ℕ`,
expressed in terms of the positive half-line moment. -/
theorem tendsto_boundaryMoment_nhdsGT_zero_eq_Ioi {K : ℝ → ℝ} (hK : Function.Even K) (n : ℕ)
    (hint : Integrable (fun Z ↦ Z ^ n * K Z)) :
    Tendsto (boundaryMoment K n) (𝓝[>] 0)
      (𝓝 (((-1 : ℝ) ^ n / (n.factorial : ℝ)) * ∫ Z in Ioi (0 : ℝ), Z ^ n * K Z)) := by
  let f : ℝ → ℝ := fun Z ↦ Z ^ n * K Z
  let F : ℝ → ℝ → ℝ := fun z Z ↦ (Iic (-z)).indicator f Z
  have hmeas : ∀ᶠ z in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F z) (volume.restrict (Iic 0)) :=
    Filter.Eventually.of_forall fun _ ↦
      hint.integrableOn.aestronglyMeasurable.indicator measurableSet_Iic
  have hbound : ∀ z : ℝ, ∀ᵐ Z ∂(volume.restrict (Iic 0)), ‖F z Z‖ ≤ ‖f Z‖ :=
    fun z ↦ ae_of_all _ fun Z ↦ norm_indicator_le_norm_self f Z
  have hlim : ∀ᵐ Z ∂(volume.restrict (Iic 0)),
      Tendsto (fun z ↦ F z Z) (𝓝[>] 0) (𝓝 (f Z)) := by
    have hae : ∀ᵐ Z ∂(volume.restrict (Iic (0 : ℝ))), Z < 0 := by
      rw [← Measure.restrict_congr_set Iio_ae_eq_Iic]
      exact ae_restrict_mem measurableSet_Iio
    filter_upwards [hae] with Z hZ
    refine tendsto_const_nhds.congr' ?_
    have hmem : Iio (-Z) ∈ 𝓝[>] (0 : ℝ) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (neg_pos.mpr hZ))
    filter_upwards [hmem] with z (hz : z < -Z)
    have hZmem : Z ∈ Iic (-z) := by simp [mem_Iic]; linarith
    simp [F, indicator_of_mem hZmem]
  have htend := tendsto_integral_filter_of_dominated_convergence
    (fun Z ↦ ‖f Z‖) hmeas (Filter.Eventually.of_forall hbound) hint.integrableOn.norm hlim
  have hIic : (∫ Z in Iic (0 : ℝ), f Z) = (-1 : ℝ) ^ n * ∫ Z in Ioi (0 : ℝ), f Z := by
    have hcomp : (∫ Z in Iic (0 : ℝ), f (-Z)) = ∫ Z in Ioi (0 : ℝ), f Z := by
      simpa only [neg_zero] using integral_comp_neg_Iic (0 : ℝ) f
    have hcongr : (∫ Z in Iic (0 : ℝ), f Z) = (-1 : ℝ) ^ n * ∫ Z in Iic (0 : ℝ), f (-Z) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Iic fun Z _ ↦ ?_
      dsimp only [f]
      rw [neg_pow Z n, hK Z]
      calc
        Z ^ n * K Z = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (Z ^ n * K Z) := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
        _ = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * Z ^ n * K Z) := by ring
    rw [hcongr, hcomp]
  rw [hIic] at htend
  have hmul : Tendsto (fun z ↦ (1 / (n.factorial : ℝ)) * ∫ Z in Iic (0 : ℝ), F z Z)
      (𝓝[>] 0) (𝓝 (((-1 : ℝ) ^ n / (n.factorial : ℝ)) * ∫ Z in Ioi (0 : ℝ), f Z)) := by
    convert htend.const_mul (1 / (n.factorial : ℝ)) using 2
    ring
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  rw [boundaryMoment_of_pos K n hz]
  congr 1
  simp only [F]
  rw [setIntegral_indicator measurableSet_Iic,
    inter_eq_self_of_subset_right (Iic_subset_Iic.mpr (neg_nonpos.mpr hz.le))]

/-- Boundary limit of `boundaryMoment K n z` as `z → 0⁺` for an even kernel `K` and even `n`. -/
theorem tendsto_boundaryMoment_nhdsGT_zero {K : ℝ → ℝ} (hK : Function.Even K)
    {n : ℕ} (hn : Even n) (hint : Integrable (fun Z ↦ Z ^ n * K Z)) :
    Tendsto (boundaryMoment K n) (𝓝[>] 0) (𝓝 (((-1 : ℝ) ^ n / 2) * bulkMoment K n)) := by
  have htend := tendsto_boundaryMoment_nhdsGT_zero_eq_Ioi hK n hint
  have heq : ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * ∫ Z in Ioi (0 : ℝ), Z ^ n * K Z =
      ((-1 : ℝ) ^ n / 2) * bulkMoment K n := by
    have habs : (∫ Z : ℝ, Z ^ n * K Z) = 2 * ∫ Z in Ioi (0 : ℝ), Z ^ n * K Z := by
      have hcongr : (fun Z : ℝ ↦ |Z| ^ n * K |Z|) = fun Z : ℝ ↦ Z ^ n * K Z := by
        ext Z
        rw [hn.pow_abs, even_apply_abs hK Z]
      simpa [hcongr] using integral_comp_abs (f := fun Z : ℝ ↦ Z ^ n * K Z)
    rw [bulkMoment_def, habs, hn.neg_one_pow]
    ring
  rwa [← heq]

/-! ### Section 2: Symmetric exponential kernel and closed-form spatial moments -/

/-- Symmetric exponential kernel `expKernel A ℓ Z = (A / ℓ) * Real.exp (-|Z| / ℓ)` with amplitude
`A` and decay scale `ℓ`. -/
def expKernel (A ℓ Z : ℝ) : ℝ :=
  (A / ℓ) * Real.exp (-|Z| / ℓ)

/-- Definitional unfolding of `Distribution.expKernel`. -/
theorem expKernel_def (A ℓ Z : ℝ) :
    expKernel A ℓ Z = (A / ℓ) * Real.exp (-|Z| / ℓ) := by
  rfl

/-- Parity of `expKernel A ℓ`. -/
theorem even_expKernel (A ℓ : ℝ) : Function.Even (expKernel A ℓ) := by
  intro Z
  simp [expKernel_def]

@[simp, grind =]
theorem expKernel_neg (A ℓ Z : ℝ) :
    expKernel A ℓ (-Z) = expKernel A ℓ Z :=
  even_expKernel A ℓ Z

@[simp, grind =]
theorem expKernel_zero_left (ℓ Z : ℝ) :
    expKernel 0 ℓ Z = 0 := by
  simp [expKernel_def]

@[simp, grind =]
theorem expKernel_zero (A ℓ : ℝ) :
    expKernel A ℓ 0 = A / ℓ := by
  simp [expKernel_def]

/-- Radial invariance of `expKernel A ℓ` under `|·|`. -/
@[simp, grind =]
theorem expKernel_abs (A ℓ Z : ℝ) :
    expKernel A ℓ |Z| = expKernel A ℓ Z :=
  even_apply_abs (even_expKernel A ℓ) Z

/-- Nonnegativity of `expKernel A ℓ Z` when `0 ≤ A` and `0 ≤ ℓ`. -/
theorem expKernel_nonneg {A ℓ : ℝ} (hA : 0 ≤ A) (hℓ : 0 ≤ ℓ) (Z : ℝ) :
    0 ≤ expKernel A ℓ Z := by
  exact mul_nonneg (div_nonneg hA hℓ) (Real.exp_pos _).le

/-- Strict positivity of `expKernel A ℓ Z` when `0 < A` and `0 < ℓ`. -/
theorem expKernel_pos {A ℓ : ℝ} (hA : 0 < A) (hℓ : 0 < ℓ) (Z : ℝ) :
    0 < expKernel A ℓ Z := by
  exact mul_pos (div_pos hA hℓ) (Real.exp_pos _)

private theorem setIntegral_Iic_neg_eq_Ici (g : ℝ → ℝ) (u : ℝ) :
    (∫ Z in Iic (-u), g Z) = ∫ Z in Ici u, g (-Z) := by
  have hcomp : (∫ Z in Iic (-u), g (-(-Z))) = ∫ Z in Ioi u, g (-Z) := by
    simp
  have hcongr : (∫ Z in Iic (-u), g Z) = ∫ Z in Iic (-u), g (-(-Z)) :=
    setIntegral_congr_fun measurableSet_Iic fun Z _ ↦ by rw [neg_neg]
  rw [hcongr, hcomp, integral_Ici_eq_integral_Ioi]

/-- Exact positive half-line moment evaluation for `expKernel A ℓ` (`ℓ > 0`). -/
theorem integral_Ioi_pow_mul_expKernel (A : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (m : ℕ) :
    (∫ Z in Ioi (0 : ℝ), Z ^ m * expKernel A ℓ Z) = A * (m.factorial : ℝ) * ℓ ^ m := by
  have hderiv : ∀ Z ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun Z : ℝ ↦ ℓ⁻¹ * Z) ℓ⁻¹ (Ioi 0) Z :=
    fun Z _ ↦ by simpa using ((hasDerivAt_id Z).const_mul ℓ⁻¹).hasDerivWithinAt
  have hinj : InjOn (fun Z : ℝ ↦ ℓ⁻¹ * Z) (Ioi 0) :=
    fun Z₁ _ Z₂ _ h ↦ mul_left_cancel₀ (inv_ne_zero hℓ.ne') h
  have himg : (fun Z : ℝ ↦ ℓ⁻¹ * Z) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      exact mul_pos (inv_pos.mpr hℓ) hZ
    · intro hx
      refine ⟨ℓ * x, mul_pos hℓ hx, ?_⟩
      field_simp [hℓ.ne']
  let g : ℝ → ℝ := fun x ↦ Real.exp (-x) * x ^ (((m + 1 : ℕ) : ℝ) - 1)
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
  rw [himg] at hcov
  have hGamma : (∫ x in Ioi (0 : ℝ), g x) = (m.factorial : ℝ) := by
    have hpos : (0 : ℝ) < ((m : ℝ) + 1) := by positivity
    have hG := Real.Gamma_eq_integral hpos
    rw [Real.Gamma_nat_eq_factorial] at hG
    simpa [g] using hG.symm
  have hcongr : (∫ Z in Ioi (0 : ℝ), Z ^ m * expKernel A ℓ Z) =
      (A * ℓ ^ m) * ∫ Z in Ioi (0 : ℝ), |ℓ⁻¹| • g (ℓ⁻¹ * Z) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun Z (hZ : 0 < Z) ↦ ?_
    simp only [g, smul_eq_mul, abs_of_pos (inv_pos.mpr hℓ), expKernel_def, abs_of_pos hZ]
    have hpow : (ℓ⁻¹ * Z) ^ (((m + 1 : ℕ) : ℝ) - 1) = (ℓ⁻¹ * Z) ^ m := by
      push_cast
      rw [add_sub_cancel_right, Real.rpow_natCast]
    rw [hpow, mul_pow, inv_pow, show -Z / ℓ = -(ℓ⁻¹ * Z) by ring]
    have hℓ_ne : ℓ ≠ 0 := hℓ.ne'
    field_simp [hℓ_ne]
  rw [hcongr, ← hcov, hGamma]
  ring

/-- Integrability of all polynomial moments `Z ^ m * expKernel A ℓ Z` on `(0, ∞)`. -/
theorem integrableOn_pow_mul_expKernel_Ioi (A : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (m : ℕ) :
    IntegrableOn (fun Z ↦ Z ^ m * expKernel A ℓ Z) (Ioi 0) := by
  have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hG : IntegrableOn
      (fun x : ℝ ↦ Real.exp (-x) * x ^ (((m + 1 : ℕ) : ℝ) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hpos
  have hcomp : IntegrableOn
      (fun Z : ℝ ↦ Real.exp (-(ℓ⁻¹ * Z)) * (ℓ⁻¹ * Z) ^ (((m + 1 : ℕ) : ℝ) - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ Real.exp (-x) * x ^ (((m + 1 : ℕ) : ℝ) - 1)) 0 (inv_pos.mpr hℓ)).mpr
      (by simpa using hG)
  refine IntegrableOn.congr_fun (hcomp.const_mul (A * ℓ ^ m / ℓ)) ?_ measurableSet_Ioi
  intro Z (hZ : 0 < Z)
  dsimp only
  have hpow : (ℓ⁻¹ * Z) ^ (((m + 1 : ℕ) : ℝ) - 1) = (ℓ⁻¹ * Z) ^ m := by
    push_cast
    rw [add_sub_cancel_right, Real.rpow_natCast]
  rw [hpow, mul_pow, inv_pow, expKernel_def, abs_of_pos hZ,
    show -Z / ℓ = -(ℓ⁻¹ * Z) by ring]
  have hℓ_ne : ℓ ≠ 0 := hℓ.ne'
  field_simp [hℓ_ne]

/-- Integrability of `|Z| ^ m * |expKernel A ℓ Z|` on `(0, ∞)`. -/
theorem integrableOn_abs_pow_mul_abs_expKernel_Ioi (A : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (m : ℕ) :
    IntegrableOn (fun Z ↦ |Z| ^ m * |expKernel A ℓ Z|) (Ioi 0) := by
  refine IntegrableOn.congr_fun (integrableOn_pow_mul_expKernel_Ioi A hℓ m).norm ?_
    measurableSet_Ioi
  intro Z _
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_pow]

/-- Global integrability of all polynomial moments `Z ^ m * expKernel A ℓ Z` on `ℝ`. -/
theorem integrable_pow_mul_expKernel (A : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (m : ℕ) :
    Integrable (fun Z ↦ Z ^ m * expKernel A ℓ Z) := by
  have hIoi : IntegrableOn (fun Z ↦ Z ^ m * expKernel A ℓ Z) (Ioi 0) :=
    integrableOn_pow_mul_expKernel_Ioi A hℓ m
  have hIic : IntegrableOn (fun Z ↦ Z ^ m * expKernel A ℓ Z) (Iic 0) := by
    have hneg : IntegrableOn (fun Z ↦ (-Z) ^ m * expKernel A ℓ (-Z)) (Iic 0) := by
      rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
      let emb : MeasurableEmbedding fun Z : ℝ ↦ -Z := (Homeomorph.neg ℝ).measurableEmbedding
      rw [emb.integrableOn_map_iff]
      simp only [Function.comp_def, neg_neg, neg_preimage, neg_Iic, neg_zero]
      exact hIoi.congr_set_ae Ioi_ae_eq_Ici.symm
    refine IntegrableOn.congr_fun (hneg.const_mul ((-1 : ℝ) ^ m)) ?_ measurableSet_Iic
    intro Z _
    dsimp only
    rw [neg_pow Z m, even_expKernel A ℓ Z]
    calc
      (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * Z ^ m * expKernel A ℓ Z)
        = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (Z ^ m * expKernel A ℓ Z) := by ring
      _ = Z ^ m * expKernel A ℓ Z := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact hIic.union hIoi

/-- Explicit even-order bulk moment of `expKernel A ℓ`:
`bulkMoment (expKernel A ℓ) n = 2 * A * ℓ ^ n` for `Even n` and `ℓ > 0`. -/
theorem bulkMoment_expKernel_of_even (A : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) {n : ℕ} (hn : Even n) :
    bulkMoment (expKernel A ℓ) n = 2 * A * ℓ ^ n := by
  rw [bulkMoment_def]
  have habs : (∫ Z : ℝ, Z ^ n * expKernel A ℓ Z) =
      2 * ∫ Z in Ioi (0 : ℝ), Z ^ n * expKernel A ℓ Z := by
    have hcongr : (fun Z : ℝ ↦ |Z| ^ n * expKernel A ℓ |Z|) =
        fun Z : ℝ ↦ Z ^ n * expKernel A ℓ Z := by
      ext Z
      rw [hn.pow_abs, expKernel_abs]
    have h := integral_comp_abs (f := fun Z : ℝ ↦ Z ^ n * expKernel A ℓ Z)
    simpa only [hcongr] using h
  rw [habs, integral_Ioi_pow_mul_expKernel A hℓ n]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac]

/-- Explicit zeroth bulk moment of `expKernel A ℓ`: `bulkMoment (expKernel A ℓ) 0 = 2 * A`. -/
theorem bulkMoment_expKernel_zero (A : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    bulkMoment (expKernel A ℓ) 0 = 2 * A := by
  simpa using bulkMoment_expKernel_of_even A hℓ Even.zero

/-- Explicit odd-order bulk moment of `expKernel A ℓ`: `bulkMoment (expKernel A ℓ) n = 0` for
`Odd n`. -/
theorem bulkMoment_expKernel_of_odd (A ℓ : ℝ) {n : ℕ} (hn : Odd n) :
    bulkMoment (expKernel A ℓ) n = 0 :=
  bulkMoment_eq_zero_of_even_of_odd (even_expKernel A ℓ) hn

/-- Explicit zeroth boundary moment of `expKernel A ℓ`:
`boundaryMoment (expKernel A ℓ) 0 z = A * Real.exp (-z / ℓ)` for `z > 0`, `ℓ > 0`. -/
theorem boundaryMoment_expKernel_zero (A : ℝ) {ℓ z : ℝ} (hℓ : 0 < ℓ) (hz : 0 < z) :
    boundaryMoment (expKernel A ℓ) 0 z = A * Real.exp (-z / ℓ) := by
  rw [boundaryMoment_of_pos (expKernel A ℓ) 0 hz]
  simp only [Nat.factorial_zero, Nat.cast_one, one_div, inv_one, one_mul]
  have hcongr : (∫ Z in Iic (-z), Z ^ 0 * expKernel A ℓ Z) =
      (A / ℓ) * ∫ Z in Iic (-z), Real.exp (ℓ⁻¹ * Z) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun Z (hZ : Z ≤ -z) ↦ ?_
    have hZ_neg : Z < 0 := lt_of_le_of_lt hZ (neg_lt_zero.mpr hz)
    simp only [pow_zero, one_mul, expKernel_def, abs_of_neg hZ_neg, neg_neg]
    rw [show Z / ℓ = ℓ⁻¹ * Z by ring]
  rw [hcongr, integral_exp_mul_Iic (inv_pos.mpr hℓ) (-z), show ℓ⁻¹ * (-z) = -z / ℓ by ring]
  have hℓ_ne : ℓ ≠ 0 := hℓ.ne'
  field_simp [hℓ_ne]

/-- Explicit first-order boundary moment of `expKernel A ℓ`:
`boundaryMoment (expKernel A ℓ) 1 z = -A * (z + ℓ) * Real.exp (-z / ℓ)` for `z > 0`, `ℓ > 0`. -/
theorem boundaryMoment_expKernel_one (A : ℝ) {ℓ z : ℝ} (hℓ : 0 < ℓ) (hz : 0 < z) :
    boundaryMoment (expKernel A ℓ) 1 z = -A * (z + ℓ) * Real.exp (-z / ℓ) := by
  rw [boundaryMoment_of_pos (expKernel A ℓ) 1 hz, setIntegral_Iic_neg_eq_Ici,
    integral_Ici_eq_integral_Ioi]
  have hneg_pull : (∫ Z in Ioi z, (-Z) ^ 1 * expKernel A ℓ (-Z)) =
      - ∫ Z in Ioi z, Z ^ 1 * expKernel A ℓ Z := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun Z _ ↦ ?_
    rw [pow_one, pow_one, even_expKernel A ℓ Z, neg_mul]
  let F : ℝ → ℝ := fun Z ↦ -A * (Z + ℓ) * Real.exp (-Z / ℓ)
  have hderiv : ∀ Z ∈ Ici z, HasDerivAt F (Z ^ 1 * expKernel A ℓ Z) Z := by
    intro Z hZ
    have hZ_pos : 0 < Z := lt_of_lt_of_le hz hZ
    have h1 : HasDerivAt (fun Z : ℝ ↦ -A * (Z + ℓ)) (-A) Z := by
      simpa using ((hasDerivAt_id Z).add_const ℓ).const_mul (-A)
    have hlin : HasDerivAt (fun Z : ℝ ↦ -Z / ℓ) (-ℓ⁻¹) Z := by
      simpa [div_eq_mul_inv, neg_mul, mul_comm] using (hasDerivAt_id Z).const_mul (-ℓ⁻¹)
    have h2 : HasDerivAt (fun Z : ℝ ↦ Real.exp (-Z / ℓ))
        ((-ℓ⁻¹) * Real.exp (-Z / ℓ)) Z := by
      simpa [mul_comm] using hlin.exp
    convert h1.mul h2 using 1
    rw [expKernel_def, abs_of_pos hZ_pos, pow_one]
    have hℓ_ne : ℓ ≠ 0 := hℓ.ne'
    field_simp [hℓ_ne]
    ring
  have hint : IntegrableOn (fun Z ↦ Z ^ 1 * expKernel A ℓ Z) (Ioi z) :=
    (integrableOn_pow_mul_expKernel_Ioi A hℓ 1).mono_set (Ioi_subset_Ioi hz.le)
  have htend : Tendsto F atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ x ^ 1 * Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hlin : Tendsto (fun Z : ℝ ↦ ℓ⁻¹ * Z) atTop atTop :=
      Tendsto.const_mul_atTop (inv_pos.mpr hℓ) tendsto_id
    have hexp0 : Tendsto (fun Z : ℝ ↦ Real.exp (-Z / ℓ)) atTop (𝓝 0) := by
      convert Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin using 1
      ext Z
      simp [div_eq_mul_inv, mul_comm]
    have hmul0 : Tendsto (fun Z : ℝ ↦ (ℓ⁻¹ * Z) * Real.exp (-Z / ℓ)) atTop (𝓝 0) := by
      convert hpow.comp hlin using 1
      ext Z
      simp [div_eq_mul_inv, mul_comm]
    have hcomb : Tendsto (fun Z : ℝ ↦ (-A * ℓ) * ((ℓ⁻¹ * Z) * Real.exp (-Z / ℓ)) +
        (-A * ℓ) * Real.exp (-Z / ℓ)) atTop (𝓝 0) := by
      simpa using (hmul0.const_mul (-A * ℓ)).add (hexp0.const_mul (-A * ℓ))
    refine hcomb.congr' (Filter.Eventually.of_forall fun Z ↦ ?_)
    have hℓ_ne : ℓ ≠ 0 := hℓ.ne'
    simp only [F]
    field_simp [hℓ_ne]
    ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [hneg_pull, hftc]
  simp only [F, zero_sub]
  ring

/-- Explicit zeroth half-line moment of `expKernel A ℓ`:
`halfLineMoment (expKernel A ℓ) 0 z = A * (2 - Real.exp (-z / ℓ))` for `z > 0`, `ℓ > 0`. -/
theorem halfLineMoment_expKernel_zero (A : ℝ) {ℓ z : ℝ} (hℓ : 0 < ℓ) (hz : 0 < z) :
    halfLineMoment (expKernel A ℓ) 0 z = A * (2 - Real.exp (-z / ℓ)) := by
  rw [halfLineMoment_eq_bulkMoment_sub_boundaryMoment (expKernel A ℓ) 0 hz
      (integrable_pow_mul_expKernel A hℓ 0),
    bulkMoment_expKernel_zero A hℓ, boundaryMoment_expKernel_zero A hℓ hz]
  ring

end Distribution
