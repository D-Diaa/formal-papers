module

public import PaperLib.Probability.FreeConvolution.VoiculescuTransform
public import PaperLib.Probability.Moments.CarlemanWeakConvergence

/-!
# Stolz Cones, Cauchy Transform Analyticity, Atom Detection, and Compact Determinacy

This module develops foundational analytic properties of the Cauchy transform
`G_μ(z) = ∫ t, (z - t)⁻¹ ∂μ` on the complex plane and upper half-plane Stolz cones
`Γ_α(r) = {z : ℂ | 0 < z.im ∧ |z.re - r| < α * z.im}`, together with a compact-support
moment-determinacy bridge:

1. **Upper half-plane Stolz cones** (`ProbabilityTheory.uhpStolzCone`): openness, convexity,
   nonemptiness for positive aperture, emptiness for nonpositive aperture, and identification at
   `r = 0` with `ProbabilityTheory.uhpTruncCone α 0`.
2. **Topological support and off-support analyticity**: characterization of `μ.support` as the
   complement of the union of all `μ`-null open sets, and holomorphy (`DifferentiableOn` and
   `AnalyticOnNhd`) of `cauchyTransform μ` on `((↑) '' μ.support)ᶜ` for every finite Borel
   measure `μ`.
3. **Half-plane mapping**: `cauchyTransform μ` maps `ℂ⁺` into `ℂ⁻` and `ℂ⁻` into `ℂ⁺` for
   every nonzero finite measure `μ`.
4. **Non-tangential limit at infinity**: `ξ * cauchyTransform μ ξ → 1` along `uhpStolzCone α 0`
   both with respect to `Filter.cocompact ℂ ⊓ 𝓟 (uhpStolzCone α 0)` and
   `Filter.comap Complex.im atTop ⊓ 𝓟 (uhpStolzCone α 0)`.
5. **Stolz-cone atom detection**: for every finite Borel measure `μ` on `ℝ`, every `α > 0`, and
   every `r : ℝ`, `(ξ - r) * cauchyTransform μ ξ → μ.real {r}` as `ξ → r` within
   `uhpStolzCone α r`, proved via dominated convergence with kernel bound `√(α ^ 2 + 1)`.
6. **Compact-support moment determinacy**: convenience bridges linking `IsCompact μ.support` (and
   compact concentration `μ Kᶜ = 0`) to `ProbabilityTheory.IsMomentDeterminate`.

## Main declarations

* `ProbabilityTheory.uhpStolzCone`, `ProbabilityTheory.uhpStolzCone_def`,
  `ProbabilityTheory.mem_uhpStolzCone_iff`,
  `ProbabilityTheory.uhpStolzCone_subset_upperHalfPlaneSet`,
  `ProbabilityTheory.isOpen_uhpStolzCone`, `ProbabilityTheory.convex_uhpStolzCone`,
  `ProbabilityTheory.uhpStolzCone_nonempty`, `ProbabilityTheory.uhpStolzCone_eq_empty_of_nonpos`,
  `ProbabilityTheory.uhpStolzCone_zero_eq_uhpTruncCone`
* `ProbabilityTheory.support_eq_compl_sUnion_open_measure_zero`,
  `ProbabilityTheory.differentiableOn_cauchyTransform_compl_support`,
  `ProbabilityTheory.analyticOnNhd_cauchyTransform_compl_support`
* `ProbabilityTheory.im_cauchyTransform_pos_of_neg`,
  `ProbabilityTheory.cauchyTransform_ne_zero_of_im_lt_zero`,
  `ProbabilityTheory.cauchyTransform_ne_zero_of_im_ne_zero`,
  `ProbabilityTheory.mapsTo_cauchyTransform_upperHalfPlaneSet`,
  `ProbabilityTheory.mapsTo_cauchyTransform_lowerHalfPlane`
* `ProbabilityTheory.tendsto_mul_cauchyTransform_uhpStolzCone`,
  `ProbabilityTheory.tendsto_mul_cauchyTransform_uhpStolzCone_im_atTop`
* `ProbabilityTheory.tendsto_sub_mul_cauchyTransform_uhpStolzCone`,
  `ProbabilityTheory.norm_sub_div_sub_le_of_mem_uhpStolzCone`
* `ProbabilityTheory.integrable_pow_of_isCompact_support`,
  `ProbabilityTheory.integrable_pow_of_isCompact_measureSupport`,
  `ProbabilityTheory.isMomentDeterminate_mk_of_isCompact_support`,
  `ProbabilityTheory.isMomentDeterminate_of_isCompact_measureSupport`,
  `ProbabilityTheory.eq_of_forall_integral_pow_eq_of_isCompact_support`
-/

public section

noncomputable section

open MeasureTheory Complex Filter Metric Set PaperLib.ProbabilityTheory
open scoped Topology ComplexConjugate ENNReal

namespace ProbabilityTheory

/-! ### Upper half-plane Stolz cones -/

/-- The upper half-plane Stolz cone `Γ_α(r) = {z : ℂ | 0 < z.im ∧ |z.re - r| < α * z.im}`
at boundary point `r : ℝ` with aperture `α : ℝ`. -/
def uhpStolzCone (α r : ℝ) : Set ℂ :=
  {z : ℂ | 0 < z.im ∧ |z.re - r| < α * z.im}

/-- Definitional unfolding of `ProbabilityTheory.uhpStolzCone`. -/
theorem uhpStolzCone_def (α r : ℝ) :
    uhpStolzCone α r = {z : ℂ | 0 < z.im ∧ |z.re - r| < α * z.im} := by
  rw [uhpStolzCone]

/-- Membership characterization for `ProbabilityTheory.uhpStolzCone`. -/
@[simp, grind =]
theorem mem_uhpStolzCone_iff {α r : ℝ} {z : ℂ} :
    z ∈ uhpStolzCone α r ↔ 0 < z.im ∧ |z.re - r| < α * z.im := by
  rw [uhpStolzCone]
  rfl

/-- Every Stolz cone `uhpStolzCone α r` lies inside the open upper half-plane. -/
theorem uhpStolzCone_subset_upperHalfPlaneSet (α r : ℝ) :
    uhpStolzCone α r ⊆ UpperHalfPlane.upperHalfPlaneSet :=
  fun _ hz ↦ (mem_uhpStolzCone_iff.mp hz).1

/-- Monotonicity of `uhpStolzCone` in the aperture parameter `α`. -/
theorem uhpStolzCone_mono {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (r : ℝ) :
    uhpStolzCone α₁ r ⊆ uhpStolzCone α₂ r := fun _ hz ↦ by
  rw [mem_uhpStolzCone_iff] at hz ⊢
  exact ⟨hz.1, hz.2.trans_le (mul_le_mul_of_nonneg_right hα hz.1.le)⟩

/-- Every Stolz cone `uhpStolzCone α r` is open in `ℂ`. -/
theorem isOpen_uhpStolzCone (α r : ℝ) : IsOpen (uhpStolzCone α r) := by
  rw [uhpStolzCone_def]
  exact (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt (Complex.continuous_re.sub continuous_const).abs
      (continuous_const.mul Complex.continuous_im))

/-- Every Stolz cone `uhpStolzCone α r` is convex over `ℝ`. -/
theorem convex_uhpStolzCone (α r : ℝ) : Convex ℝ (uhpStolzCone α r) := by
  intro z hz w hw a b ha hb hab
  simp only [mem_uhpStolzCone_iff, Complex.real_smul, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero] at hz hw ⊢
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; simp [hab, hw.1]
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · simp only [add_zero] at hab; simp [hab, hz.1]
      · nlinarith [hz.1, hw.1]
  · calc |a * z.re + b * w.re - r|
        = |a * (z.re - r) + b * (w.re - r)| := by
            congr 1; linear_combination r * hab
      _ ≤ |a * (z.re - r)| + |b * (w.re - r)| := abs_add_le _ _
      _ = a * |z.re - r| + b * |w.re - r| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < α * (a * z.im + b * w.im) := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · simp only [zero_add] at hab; simpa [hab, mul_add] using hw.2
          · rcases eq_or_lt_of_le hb with rfl | hb'
            · simp only [add_zero] at hab; simpa [hab, mul_add] using hz.2
            · nlinarith [hz.2, hw.2]

/-- Vertical rays `(r : ℂ) + (η : ℂ) * I` (`η > 0`) lie in `uhpStolzCone α r` for `α > 0`. -/
theorem add_mul_I_mem_uhpStolzCone {α : ℝ} (hα : 0 < α) (r : ℝ) {η : ℝ} (hη : 0 < η) :
    (r : ℂ) + (η : ℂ) * I ∈ uhpStolzCone α r := by
  rw [mem_uhpStolzCone_iff]
  refine ⟨by simpa using hη, ?_⟩
  simpa [sub_self, abs_zero] using mul_pos hα hη

/-- Every Stolz cone `uhpStolzCone α r` with positive aperture `0 < α` is nonempty. -/
theorem uhpStolzCone_nonempty {α : ℝ} (hα : 0 < α) (r : ℝ) : (uhpStolzCone α r).Nonempty :=
  ⟨(r : ℂ) + (1 : ℝ) * I, add_mul_I_mem_uhpStolzCone hα r one_pos⟩

/-- When `α ≤ 0`, the Stolz cone `uhpStolzCone α r` is empty. -/
@[simp]
theorem uhpStolzCone_eq_empty_of_nonpos {α : ℝ} (hα : α ≤ 0) (r : ℝ) :
    uhpStolzCone α r = ∅ := by
  ext z
  simp only [mem_uhpStolzCone_iff, mem_empty_iff_false, iff_false, not_and]
  intro hz
  exact not_lt_of_ge ((mul_nonpos_of_nonpos_of_nonneg hα hz.le).trans (abs_nonneg _))

/-- At `r = 0`, the Stolz cone `uhpStolzCone α 0` coincides with `uhpTruncCone α 0`. -/
theorem uhpStolzCone_zero_eq_uhpTruncCone (α : ℝ) :
    uhpStolzCone α 0 = uhpTruncCone α 0 := by
  ext z
  simp [mem_uhpStolzCone_iff, mem_uhpTruncCone_iff]

/-! ### Support characterization and off-support analyticity -/

/-- The support of a Borel measure on `ℝ` equals the complement of the union of all open
`μ`-null sets. -/
theorem support_eq_compl_sUnion_open_measure_zero (μ : Measure ℝ) :
    μ.support = (⋃₀ {U : Set ℝ | IsOpen U ∧ μ U = 0})ᶜ := by
  rw [← Measure.compl_support_eq_sUnion, compl_compl]

/-- The real embedding of `μ.support` into `ℂ` is closed, so its complement is open. -/
theorem isOpen_compl_image_support (μ : Measure ℝ) :
    IsOpen (Complex.ofReal '' μ.support)ᶜ :=
  ((Topology.IsClosedEmbedding.isClosed_iff_image_isClosed
    Complex.isometry_ofReal.isClosedEmbedding).mp Measure.isClosed_support).isOpen_compl

/-- For `z ∉ Complex.ofReal '' μ.support`, the Cauchy kernel `x ↦ (z - x)⁻¹` is `μ`-integrable
for any finite Borel measure `μ`. -/
theorem integrable_inv_sub_of_notMem_support {μ : Measure ℝ} [IsFiniteMeasure μ] {z : ℂ}
    (hz : z ∉ Complex.ofReal '' μ.support) :
    Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) μ := by
  have hz' : z ∉ algebraMap ℝ ℂ '' μ.support := by
    simpa [Complex.coe_algebraMap] using hz
  refine (integrable_resolvent hz').neg.congr (ae_of_all μ fun x ↦ ?_)
  simp [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, ← inv_neg, neg_sub]

/-- Off `Complex.ofReal '' μ.support`, `cauchyTransform μ` is complex-differentiable with
derivative `-∫ x, (z - x)⁻¹ ^ 2 ∂μ`. -/
theorem hasDerivAt_cauchyTransform_of_notMem_support {μ : Measure ℝ} [IsFiniteMeasure μ]
    {z : ℂ} (hz : z ∉ Complex.ofReal '' μ.support) :
    HasDerivAt (cauchyTransform μ) (-∫ x : ℝ, (z - (x : ℂ))⁻¹ ^ 2 ∂μ) z := by
  have hz' : z ∉ algebraMap ℝ ℂ '' μ.support := by
    simpa [Complex.coe_algebraMap] using hz
  have hd := (hasDerivAt_resolventTransform z hz').neg
  have hfun : -resolventTransform μ = cauchyTransform μ := by
    ext w
    rw [Pi.neg_apply, cauchyTransform_def]
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  congr 2
  ext x
  simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap]
  rw [show (x : ℂ) - z = -(z - (x : ℂ)) by ring, inv_neg, neg_sq]

/-- For every finite Borel measure `μ` on `ℝ`, `cauchyTransform μ` is complex-differentiable on
`((↑) '' μ.support)ᶜ`. -/
theorem differentiableOn_cauchyTransform_compl_support (μ : Measure ℝ) [IsFiniteMeasure μ] :
    DifferentiableOn ℂ (cauchyTransform μ) (Complex.ofReal '' μ.support)ᶜ :=
  fun _ hz ↦
    (hasDerivAt_cauchyTransform_of_notMem_support hz).differentiableAt.differentiableWithinAt

/-- For every finite Borel measure `μ` on `ℝ`, `cauchyTransform μ` is complex-analytic on
`((↑) '' μ.support)ᶜ`. -/
theorem analyticOnNhd_cauchyTransform_compl_support (μ : Measure ℝ) [IsFiniteMeasure μ] :
    AnalyticOnNhd ℂ (cauchyTransform μ) (Complex.ofReal '' μ.support)ᶜ :=
  (differentiableOn_cauchyTransform_compl_support μ).analyticOnNhd
    (isOpen_compl_image_support μ)

/-! ### Half-plane mapping -/

/-- For a nonzero finite measure `μ` and `z ∈ ℂ⁻`, `0 < Im G_μ(z)`. -/
theorem im_cauchyTransform_pos_of_neg {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {z : ℂ} (hz : z.im < 0) :
    0 < (cauchyTransform μ z).im := by
  have hconj_im : 0 < (conj z).im := by simpa using neg_pos.mpr hz
  have hneg := im_cauchyTransform_neg hμ hconj_im
  rw [cauchyTransform_conj, Complex.conj_im] at hneg
  linarith

/-- For a nonzero finite measure `μ` and `z ∈ ℂ⁻`, `G_μ(z) ≠ 0`. -/
theorem cauchyTransform_ne_zero_of_im_lt_zero {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {z : ℂ} (hz : z.im < 0) :
    cauchyTransform μ z ≠ 0 := by
  intro h0
  have hpos := im_cauchyTransform_pos_of_neg hμ hz
  rw [h0, Complex.zero_im] at hpos
  exact lt_irrefl 0 hpos

/-- For a nonzero finite measure `μ` and any `z` with `z.im ≠ 0`, `G_μ(z) ≠ 0`. -/
theorem cauchyTransform_ne_zero_of_im_ne_zero {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {z : ℂ} (hz : z.im ≠ 0) :
    cauchyTransform μ z ≠ 0 := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · exact cauchyTransform_ne_zero_of_im_lt_zero hμ hneg
  · exact cauchyTransform_ne_zero hμ hpos

/-- For a nonzero finite measure `μ`, `cauchyTransform μ` maps `ℂ⁺` into `ℂ⁻`. -/
theorem mapsTo_cauchyTransform_upperHalfPlaneSet {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) :
    Set.MapsTo (cauchyTransform μ) UpperHalfPlane.upperHalfPlaneSet {z : ℂ | z.im < 0} :=
  fun _ hz ↦ im_cauchyTransform_neg hμ hz

/-- For a nonzero finite measure `μ`, `cauchyTransform μ` maps `ℂ⁻` into `ℂ⁺`. -/
theorem mapsTo_cauchyTransform_lowerHalfPlane {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) :
    Set.MapsTo (cauchyTransform μ) {z : ℂ | z.im < 0} UpperHalfPlane.upperHalfPlaneSet :=
  fun _ hz ↦ im_cauchyTransform_pos_of_neg hμ hz

/-- Nonpositive imaginary part on `ℂ⁺` for every finite measure `μ` (including `μ = 0`). -/
theorem im_cauchyTransform_nonpos_of_im_pos {μ : Measure ℝ} [IsFiniteMeasure μ]
    {z : ℂ} (hz : 0 < z.im) :
    (cauchyTransform μ z).im ≤ 0 := by
  by_cases hμ : μ = 0
  · subst hμ
    simp [cauchyTransform_def]
  · exact (im_cauchyTransform_neg hμ hz).le

/-- Nonnegative imaginary part on `ℂ⁻` for every finite measure `μ` (including `μ = 0`). -/
theorem im_cauchyTransform_nonneg_of_im_lt_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    {z : ℂ} (hz : z.im < 0) :
    0 ≤ (cauchyTransform μ z).im := by
  by_cases hμ : μ = 0
  · subst hμ
    simp [cauchyTransform_def]
  · exact (im_cauchyTransform_pos_of_neg hμ hz).le

/-! ### Non-tangential limit at infinity -/

/-- Along any Stolz cone `Γ_α(0)` (`α > 0`), `cocompact ℂ ⊓ 𝓟 (uhpStolzCone α 0)` coincides
with `comap Complex.im atTop ⊓ 𝓟 (uhpStolzCone α 0)`. -/
theorem cocompact_inf_uhpStolzCone_eq_comap_im {α : ℝ} (hα : 0 < α) :
    Filter.cocompact ℂ ⊓ 𝓟 (uhpStolzCone α 0) =
      Filter.comap Complex.im atTop ⊓ 𝓟 (uhpStolzCone α 0) := by
  refine le_antisymm ?_ ?_
  · rw [le_inf_iff]
    refine ⟨?_, inf_le_right⟩
    intro s hs
    rw [Filter.mem_comap] at hs
    rcases hs with ⟨t, ht, hsub⟩
    rw [Filter.mem_atTop_sets] at ht
    rcases ht with ⟨M, hM⟩
    let R : ℝ := (α + 1) * max M 0
    have hmem_cocomp : (Metric.closedBall (0 : ℂ) R)ᶜ ∈ Filter.cocompact ℂ :=
      isCompact_closedBall (0 : ℂ) R |>.compl_mem_cocompact
    rw [Filter.mem_inf_principal]
    filter_upwards [hmem_cocomp] with z hz hzc
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
    rw [uhpStolzCone_zero_eq_uhpTruncCone] at hzc
    have hnorm : ‖z‖ < (α + 1) * z.im := norm_lt_of_mem_uhpTruncCone le_rfl hzc
    have hmz : max M 0 < z.im := by
      have hpos : 0 < α + 1 := by linarith
      nlinarith
    exact hsub (hM z.im ((le_max_left M 0).trans hmz.le))
  · rw [le_inf_iff]
    refine ⟨?_, inf_le_right⟩
    intro s hs
    rw [Filter.mem_cocompact] at hs
    rcases hs with ⟨K, hKc, hKsub⟩
    obtain ⟨r, hr⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
    rw [Filter.mem_inf_principal]
    refine Filter.mem_comap.mpr ⟨Set.Ici (max r 0 + 1), Filter.Ici_mem_atTop _, fun z hz hzc ↦ ?_⟩
    have him : max r 0 + 1 ≤ z.im := hz
    have hnot : z ∉ K := fun hzK ↦ by
      have hbd : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hr hzK
      have hzim : z.im ≤ ‖z‖ := by
        simpa [abs_of_pos (mem_uhpStolzCone_iff.mp hzc).1] using Complex.abs_im_le_norm z
      linarith [le_max_left r 0]
    exact hKsub hnot

/-- Along `uhpStolzCone α 0` (`0 < α`), `ξ * cauchyTransform μ ξ → 1` as `ξ.im → +∞`. -/
theorem tendsto_mul_cauchyTransform_uhpStolzCone_im_atTop (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun ξ : ℂ ↦ ξ * cauchyTransform μ ξ)
      (Filter.comap Complex.im atTop ⊓ 𝓟 (uhpStolzCone α 0)) (𝓝 (1 : ℂ)) := by
  rw [uhpStolzCone_zero_eq_uhpTruncCone]
  exact tendsto_mul_cauchyTransform_uhpTruncCone μ hα

/-- Along `uhpStolzCone α 0` (`0 < α`), `ξ * cauchyTransform μ ξ → 1` as `ξ → ∞` in `ℂ`. -/
theorem tendsto_mul_cauchyTransform_uhpStolzCone (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun ξ : ℂ ↦ ξ * cauchyTransform μ ξ)
      (Filter.cocompact ℂ ⊓ 𝓟 (uhpStolzCone α 0)) (𝓝 (1 : ℂ)) := by
  rw [cocompact_inf_uhpStolzCone_eq_comap_im hα]
  exact tendsto_mul_cauchyTransform_uhpStolzCone_im_atTop μ hα

/-! ### Stolz-cone atom detection -/

/-- For `α > 0` and `r : ℝ`, the Stolz-cone approach filter `nhdsWithin (r : ℂ) (uhpStolzCone α r)`
is nontrivial. -/
theorem neBot_nhdsWithin_uhpStolzCone {α : ℝ} (hα : 0 < α) (r : ℝ) :
    (𝓝[uhpStolzCone α r] (r : ℂ)).NeBot := by
  have ht : Tendsto (fun η : ℝ ↦ (r : ℂ) + (η : ℂ) * I)
      (𝓝[>] (0 : ℝ)) (𝓝[uhpStolzCone α r] (r : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hη : Tendsto (fun η : ℝ ↦ (η : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.add (hη.mul tendsto_const_nhds)
    · exact eventually_nhdsWithin_of_forall fun _ hη ↦ add_mul_I_mem_uhpStolzCone hα r hη
  exact ht.neBot

/-- Uniform Stolz-cone kernel bound: for `ξ ∈ uhpStolzCone α r` and any `t : ℝ`,
`‖(ξ - r) / (ξ - t)‖ ≤ √(α ^ 2 + 1)`. -/
theorem norm_sub_div_sub_le_of_mem_uhpStolzCone {α r : ℝ} {ξ : ℂ}
    (hξ : ξ ∈ uhpStolzCone α r) (t : ℝ) :
    ‖(ξ - (r : ℂ)) / (ξ - (t : ℂ))‖ ≤ Real.sqrt (α ^ 2 + 1) := by
  rw [mem_uhpStolzCone_iff] at hξ
  have him : 0 < ξ.im := hξ.1
  have hnum_sq : ‖ξ - (r : ℂ)‖ ^ 2 ≤ (Real.sqrt (α ^ 2 + 1) * ξ.im) ^ 2 := by
    have hre_sq : (ξ.re - r) ^ 2 ≤ (α * ξ.im) ^ 2 := by
      rw [← sq_abs (ξ.re - r)]
      exact pow_le_pow_left₀ (abs_nonneg _) hξ.2.le 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hnum : ‖ξ - (r : ℂ)‖ ≤ Real.sqrt (α ^ 2 + 1) * ξ.im := by
    nlinarith [norm_nonneg (ξ - (r : ℂ)), mul_nonneg (Real.sqrt_nonneg (α ^ 2 + 1)) him.le]
  have hden : ξ.im ≤ ‖ξ - (t : ℂ)‖ := by
    simpa [abs_of_pos him] using Complex.abs_im_le_norm (ξ - (t : ℂ))
  rw [norm_div, div_le_iff₀ (lt_of_lt_of_le him hden)]
  exact hnum.trans (mul_le_mul_of_nonneg_left hden (Real.sqrt_nonneg _))

/-- **Stolz-cone atom detection**: for any finite Borel measure `μ` on `ℝ`, any `α > 0`, and any
`r : ℝ`, `(ξ - r) * cauchyTransform μ ξ → μ.real {r}` as `ξ → r` within `uhpStolzCone α r`. -/
theorem tendsto_sub_mul_cauchyTransform_uhpStolzCone (μ : Measure ℝ) [IsFiniteMeasure μ]
    {α : ℝ} (_hα : 0 < α) (r : ℝ) :
    Tendsto (fun ξ : ℂ ↦ (ξ - (r : ℂ)) * cauchyTransform μ ξ)
      (𝓝[uhpStolzCone α r] (r : ℂ)) (𝓝 ((μ.real {r} : ℝ) : ℂ)) := by
  have hker_lim (t : ℝ) :
      Tendsto (fun ξ : ℂ ↦ (ξ - (r : ℂ)) / (ξ - (t : ℂ)))
        (𝓝[uhpStolzCone α r] (r : ℂ)) (𝓝 (Set.indicator {r} (fun _ : ℝ ↦ (1 : ℂ)) t)) := by
    by_cases htr : t = r
    · subst htr
      rw [Set.indicator_of_mem (Set.mem_singleton t)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ξ hξ
      have him : 0 < ξ.im := (mem_uhpStolzCone_iff.mp hξ).1
      have hne : ξ - (t : ℂ) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0
        simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at this
        linarith
      exact (div_self hne).symm
    · rw [Set.indicator_of_notMem (by simpa using htr)]
      have hnum : Tendsto (fun ξ : ℂ ↦ ξ - (r : ℂ))
          (𝓝[uhpStolzCone α r] (r : ℂ)) (𝓝 (0 : ℂ)) := by
        have hid : Tendsto (fun ξ : ℂ ↦ ξ) (𝓝[uhpStolzCone α r] (r : ℂ)) (𝓝 (r : ℂ)) :=
          nhdsWithin_le_nhds
        simpa [sub_self] using hid.sub (tendsto_const_nhds (x := (r : ℂ)))
      have hden : Tendsto (fun ξ : ℂ ↦ ξ - (t : ℂ))
          (𝓝[uhpStolzCone α r] (r : ℂ)) (𝓝 ((r : ℂ) - (t : ℂ))) := by
        have hid : Tendsto (fun ξ : ℂ ↦ ξ) (𝓝[uhpStolzCone α r] (r : ℂ)) (𝓝 (r : ℂ)) :=
          nhdsWithin_le_nhds
        exact hid.sub (tendsto_const_nhds (x := (t : ℂ)))
      have hne : (r : ℂ) - (t : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne (Ne.symm htr))
      convert hnum.div hden hne using 1
      rw [zero_div]
  have hmeas : ∀ᶠ ξ in 𝓝[uhpStolzCone α r] (r : ℂ),
      AEStronglyMeasurable (fun t : ℝ ↦ (ξ - (r : ℂ)) / (ξ - (t : ℂ))) μ := by
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    have him : 0 < ξ.im := (mem_uhpStolzCone_iff.mp hξ).1
    have hcont : Continuous (fun t : ℝ ↦ (ξ - (r : ℂ)) / (ξ - (t : ℂ))) := by
      refine continuous_const.div (continuous_const.sub Complex.continuous_ofReal) fun t h0 ↦ ?_
      have := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at this
      linarith
    exact hcont.aestronglyMeasurable
  have hbound : ∀ᶠ ξ in 𝓝[uhpStolzCone α r] (r : ℂ),
      ∀ᵐ (t : ℝ) ∂μ, ‖(ξ - (r : ℂ)) / (ξ - (t : ℂ))‖ ≤ Real.sqrt (α ^ 2 + 1) := by
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    exact ae_of_all μ fun t ↦ norm_sub_div_sub_le_of_mem_uhpStolzCone hξ t
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ ↦ Real.sqrt (α ^ 2 + 1)) hmeas hbound (integrable_const _) (ae_of_all μ hker_lim)
  have hint_ind : (∫ t : ℝ, Set.indicator {r} (fun _ : ℝ ↦ (1 : ℂ)) t ∂μ) =
      ((μ.real {r} : ℝ) : ℂ) := by
    rw [integral_indicator (measurableSet_singleton r), setIntegral_const, Complex.real_smul,
      mul_one]
  rw [hint_ind] at hlim
  have hcongr :
      (fun ξ : ℂ ↦ ∫ t : ℝ, (ξ - (r : ℂ)) / (ξ - (t : ℂ)) ∂μ) =ᶠ[𝓝[uhpStolzCone α r] (r : ℂ)]
        fun ξ : ℂ ↦ (ξ - (r : ℂ)) * cauchyTransform μ ξ := by
    filter_upwards [self_mem_nhdsWithin] with ξ _
    rw [cauchyTransform_eq_integral, ← integral_const_mul]
    simp_rw [div_eq_mul_inv]
  exact hlim.congr' hcongr

/-! ### Compact-support moment determinacy -/

/-- Every polynomial monomial `x ↦ x ^ k` is `μ`-integrable when `μ` is a finite measure
concentrated on a compact set `K ⊆ ℝ`. -/
theorem integrable_pow_of_isCompact_support {μ : Measure ℝ} [IsFiniteMeasure μ] {K : Set ℝ}
    (hK : IsCompact K) (hμK : μ Kᶜ = 0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) μ := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  set R := max R₀ 0
  have hae : ∀ᵐ x ∂μ, |x| ≤ R := by
    filter_upwards [ae_iff.mpr hμK] with x hx
    exact (hR₀ x hx).trans (le_max_left _ _)
  refine (integrable_const (R ^ k)).mono' (continuous_id.pow k).aestronglyMeasurable
    (hae.mono fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg x) hx k

/-- Every polynomial monomial `x ↦ x ^ k` is `μ`-integrable when `μ` is a finite measure with
compact support `IsCompact μ.support`. -/
theorem integrable_pow_of_isCompact_measureSupport {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : IsCompact μ.support) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) μ :=
  integrable_pow_of_isCompact_support hμ Measure.measure_compl_support k

/-- Convenience bridge: any Borel probability measure `μ` on `ℝ` concentrated on a compact set
`K ⊆ ℝ` (`μ Kᶜ = 0`) is moment-determinate (`ProbabilityTheory.IsMomentDeterminate`). -/
theorem isMomentDeterminate_mk_of_isCompact_support (μ : Measure ℝ) [hμ : IsProbabilityMeasure μ]
    {K : Set ℝ} (hK : IsCompact K) (hμK : μ Kᶜ = 0) :
    IsMomentDeterminate ⟨μ, hμ⟩ :=
  isMomentDeterminate_of_isCompact_support hK hμK

/-- Convenience bridge: any Borel probability measure `μ` on `ℝ` with compact support
`IsCompact μ.support` is moment-determinate (`ProbabilityTheory.IsMomentDeterminate`). -/
theorem isMomentDeterminate_of_isCompact_measureSupport (μ : Measure ℝ)
    [hμ : IsProbabilityMeasure μ] (hsupp : IsCompact μ.support) :
    IsMomentDeterminate ⟨μ, hμ⟩ :=
  isMomentDeterminate_of_isCompact_support hsupp Measure.measure_compl_support

/-- Uniqueness from moments for compactly supported probability measures on `ℝ`: if `μ` has
compact support and `ν` is a probability measure with all finite moments matching those of `μ`,
then `ν = μ`. -/
theorem eq_of_forall_integral_pow_eq_of_isCompact_support {μ ν : Measure ℝ}
    [hμ : IsProbabilityMeasure μ] [hν : IsProbabilityMeasure ν] (hsupp : IsCompact μ.support)
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν ∧ ∫ x : ℝ, x ^ k ∂ν = ∫ x : ℝ, x ^ k ∂μ) :
    ν = μ :=
  congrArg ProbabilityMeasure.toMeasure
    ((isMomentDeterminate_of_isCompact_measureSupport μ hsupp).eq_of_forall_integral_pow_eq
      (ν := ⟨ν, hν⟩) hmom)

end ProbabilityTheory

end
