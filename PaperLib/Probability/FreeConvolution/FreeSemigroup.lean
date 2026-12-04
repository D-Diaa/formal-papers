module

public import PaperLib.Probability.FreeConvolution.LevyKhintchine
public import Mathlib.Probability.Moments.Variance

/-!
# Free Additive Convolution Semigroups, Second Moments, and Scaling

This module develops the unique embedding of `⊞`-infinitely divisible probability measures on `ℝ`
into weakly continuous free additive convolution semigroups `(μ_t)_{t ≥ 0}`, the second-moment
equivalence `m_2(μ) < ∞ ↔ m_2(σ_μ) < ∞ ↔ m_2(ρ_μ) < ∞`, mean and variance formulas, and
convolution and positive-dilation formulas for `(γ_μ, σ_μ)`.

## Main declarations

* `ProbabilityTheory.freeConvSemigroup`, `ProbabilityTheory.isProbabilityMeasure_freeConvSemigroup`,
  `ProbabilityTheory.freeConvSemigroup_of_nonpos`, `ProbabilityTheory.freeConvSemigroup_zero`,
  `ProbabilityTheory.voiculescuTransform_freeConvSemigroup`,
  `ProbabilityTheory.isFreeInfDiv_freeConvSemigroup`,
  `ProbabilityTheory.freeDrift_freeConvSemigroup`,
  `ProbabilityTheory.freeLevyMeasure_freeConvSemigroup`,
  `ProbabilityTheory.freeConvSemigroup_one`, `ProbabilityTheory.freeConvSemigroup_add`,
  `ProbabilityTheory.tendsto_freeConvSemigroup_nhdsGT_zero`,
  `ProbabilityTheory.isFreeConvSemigroup_freeConvSemigroup`,
  `ProbabilityTheory.isFreeInfDiv_of_isFreeConvSemigroup`,
  `ProbabilityTheory.eq_freeConvSemigroup_of_isFreeConvSemigroup`: unique semigroup embedding.
* `ProbabilityTheory.integrable_sq_iff_integrable_sq_recipNevanlinnaMeasure`,
  `ProbabilityTheory.variance_eq_recipNevanlinnaMeasure`,
  `ProbabilityTheory.integrable_sq_tfae_of_isFreeInfDiv`,
  `ProbabilityTheory.integral_id_of_isFreeInfDiv`,
  `ProbabilityTheory.variance_of_isFreeInfDiv`: second-moment equivalence, mean, and variance.
* `ProbabilityTheory.isFreeInfDiv_freeAddConv`, `ProbabilityTheory.freeDrift_freeAddConv`,
  `ProbabilityTheory.freeLevyMeasure_freeAddConv`, `ProbabilityTheory.isFreeInfDiv_freeAddConvPow`,
  `ProbabilityTheory.freeDrift_freeAddConvPow`, `ProbabilityTheory.freeLevyMeasure_freeAddConvPow`,
  `ProbabilityTheory.isFreeInfDiv_map_mul`, `ProbabilityTheory.freeLevyMeasure_map_mul`,
  `ProbabilityTheory.freeDrift_map_mul`: convolution, power, and positive-dilation formulas.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Metric Set
open PaperLib.ProbabilityTheory
open scoped Topology ComplexConjugate ENNReal NNReal

namespace ProbabilityTheory

/-! ### Section 4: Unique Free Additive Convolution Semigroup Embedding -/

private lemma freePhi_eq_nevanlinnaDifference_sub (γ : ℝ) (σ : Measure ℝ) (z : ℂ) :
    (γ : ℂ) + ∫ s, (1 + (s : ℂ) * z) / (z - (s : ℂ)) ∂σ =
      nevanlinnaDifference γ 1 σ z - z := by
  rw [nevanlinnaDifference_eq_add_integral, Complex.ofReal_one, one_mul]; ring

private lemma poissonNevanlinnaIntegral_nonneg (ρ : Measure ℝ) (x y : ℝ) :
    0 ≤ poissonNevanlinnaIntegral ρ x y := by
  rw [poissonNevanlinnaIntegral_def]; exact integral_nonneg fun _ ↦ by positivity

private lemma integrable_nevanlinnaKernel_sub {u : ℂ} (hu : 0 < u.im) (ρ : Measure ℝ)
    [IsFiniteMeasure ρ] : Integrable (fun s : ℝ ↦ (1 + (s : ℂ) * u) / (u - (s : ℂ))) ρ :=
  (TauCeti.integrable_nevanlinnaKernel hu ρ).neg.congr (ae_of_all _ fun s ↦ by
    rw [Pi.neg_apply, TauCeti.nevanlinnaKernel_def, ← div_neg, neg_sub])

private lemma exists_freeConvSemigroup_pos (μ : Measure ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ τ : Measure ℝ, IsProbabilityMeasure τ ∧
      ∀ {α : ℝ}, 0 < α → ∃ β > 0, ∀ z ∈ uhpTruncCone α β,
        voiculescuTransform τ z = (t : ℂ) * freePhi μ z := by
  let σt : Measure ℝ := ENNReal.ofReal t • freeLevyMeasure μ
  have : IsFiniteMeasure σt := ⟨by
    dsimp only [σt]; rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ univ)⟩
  obtain ⟨τ, hτ_id, hτ_γ, hτ_σ⟩ :=
    exists_isFreeInfDiv_with_freeLevyKhintchine (t * freeDrift μ) (σ := σt)
  refine ⟨τ, hτ_id.isProbabilityMeasure, fun {α} hα ↦ ?_⟩
  obtain ⟨β, hβ, hrep⟩ := voiculescuTransform_eq_freePhi hτ_id hα
  refine ⟨β, hβ, fun z hz ↦ ?_⟩
  rw [hrep z hz, freePhi_def, hτ_γ, hτ_σ, freePhi_def]
  dsimp only [σt]
  rw [integral_smul_measure, ENNReal.toReal_ofReal ht.le, Complex.real_smul]; push_cast; ring

/-- The unique weakly continuous free additive convolution semigroup `(μ_t)_{t ≥ 0}` with
`μ_1 = μ` for `IsFreeInfDiv μ` (returning `Measure.dirac 0` when `t ≤ 0` or `¬ IsFreeInfDiv μ`). -/
def freeConvSemigroup (μ : Measure ℝ) (t : ℝ) : Measure ℝ :=
  @dite _ (IsFreeInfDiv μ ∧ 0 < t) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_freeConvSemigroup_pos μ h.2))
    (fun _ ↦ Measure.dirac 0)

/-- Every `freeConvSemigroup μ t` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_freeConvSemigroup (μ : Measure ℝ) (t : ℝ) :
    IsProbabilityMeasure (freeConvSemigroup μ t) := by
  dsimp only [freeConvSemigroup]
  by_cases h : IsFreeInfDiv μ ∧ 0 < t
  · rw [dite_eq_left h]; exact (Classical.choose_spec (exists_freeConvSemigroup_pos μ h.2)).1
  · rw [dite_eq_right h]; infer_instance

/-- Default value of `freeConvSemigroup μ t` for `t ≤ 0`. -/
theorem freeConvSemigroup_of_nonpos (μ : Measure ℝ) {t : ℝ} (ht : t ≤ 0) :
    freeConvSemigroup μ t = Measure.dirac 0 := by
  dsimp only [freeConvSemigroup]; rw [dite_eq_right (fun h ↦ ht.not_gt h.2)]

/-- At `t = 0`, `freeConvSemigroup μ 0 = Measure.dirac 0`. -/
@[simp]
theorem freeConvSemigroup_zero (μ : Measure ℝ) : freeConvSemigroup μ 0 = Measure.dirac 0 :=
  freeConvSemigroup_of_nonpos μ le_rfl

/-- Voiculescu transform of `freeConvSemigroup μ t` (`t ≥ 0`): `φ_{μ_t}(z) = t φ_μ(z)` on
truncated Stolz cones. -/
theorem voiculescuTransform_freeConvSemigroup {μ : Measure ℝ} (hμ : IsFreeInfDiv μ)
    {t : ℝ} (ht : 0 ≤ t) {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ z ∈ uhpTruncCone α β,
      voiculescuTransform (freeConvSemigroup μ t) z = (t : ℂ) * freePhi μ z := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact ⟨1, one_pos, fun z _ ↦ by simp⟩
  · dsimp only [freeConvSemigroup]; rw [dite_eq_left ⟨hμ, ht_pos⟩]
    exact (Classical.choose_spec (exists_freeConvSemigroup_pos μ ht_pos)).2 hα

/-- Every member `freeConvSemigroup μ t` (`t ≥ 0`) of a `⊞`-infinitely divisible semigroup is
itself `⊞`-infinitely divisible. -/
theorem isFreeInfDiv_freeConvSemigroup {μ : Measure ℝ} (hμ : IsFreeInfDiv μ)
    {t : ℝ} (ht : 0 ≤ t) : IsFreeInfDiv (freeConvSemigroup μ t) := by
  obtain ⟨β, hβ, hrep⟩ := voiculescuTransform_freeConvSemigroup hμ ht one_pos
  have : IsFiniteMeasure (ENNReal.ofReal t • freeLevyMeasure μ) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ univ)⟩
  refine (isFreeInfDiv_iff_exists_freeLevyKhintchine (freeConvSemigroup μ t)).mpr
    ⟨t * freeDrift μ, ENNReal.ofReal t • freeLevyMeasure μ, inferInstance, 1, one_pos, β, hβ,
      fun z hz ↦ ?_⟩
  rw [hrep z hz, freePhi_def, integral_smul_measure, ENNReal.toReal_ofReal ht, Complex.real_smul]
  push_cast; ring

private lemma freeDrift_and_freeLevyMeasure_freeConvSemigroup {μ : Measure ℝ} (hμ : IsFreeInfDiv μ)
    {t : ℝ} (ht : 0 ≤ t) :
    t * freeDrift μ = freeDrift (freeConvSemigroup μ t) ∧
      ENNReal.ofReal t • freeLevyMeasure μ = freeLevyMeasure (freeConvSemigroup μ t) := by
  obtain ⟨β, hβ, hrep⟩ := voiculescuTransform_freeConvSemigroup hμ ht one_pos
  have : IsFiniteMeasure (ENNReal.ofReal t • freeLevyMeasure μ) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ univ)⟩
  exact eq_freeDrift_and_freeLevyMeasure_of_voiculescuTransform_eq one_pos hβ fun z hz ↦ by
    rw [hrep z hz, freePhi_def, integral_smul_measure, ENNReal.toReal_ofReal ht, Complex.real_smul]
    push_cast; ring

/-- Free drift of `freeConvSemigroup μ t` (`t ≥ 0`): `γ_{μ_t} = t γ_μ`. -/
theorem freeDrift_freeConvSemigroup {μ : Measure ℝ} (hμ : IsFreeInfDiv μ)
    {t : ℝ} (ht : 0 ≤ t) : freeDrift (freeConvSemigroup μ t) = t * freeDrift μ :=
  (freeDrift_and_freeLevyMeasure_freeConvSemigroup hμ ht).1.symm

/-- Free Lévy measure of `freeConvSemigroup μ t` (`t ≥ 0`): `σ_{μ_t} = t σ_μ`. -/
theorem freeLevyMeasure_freeConvSemigroup {μ : Measure ℝ} (hμ : IsFreeInfDiv μ)
    {t : ℝ} (ht : 0 ≤ t) :
    freeLevyMeasure (freeConvSemigroup μ t) = ENNReal.ofReal t • freeLevyMeasure μ :=
  (freeDrift_and_freeLevyMeasure_freeConvSemigroup hμ ht).2.symm

/-- At `t = 1`, `freeConvSemigroup μ 1 = μ`. -/
@[simp]
theorem freeConvSemigroup_one {μ : Measure ℝ} (hμ : IsFreeInfDiv μ) :
    freeConvSemigroup μ 1 = μ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  obtain ⟨β₁, _, h1⟩ := voiculescuTransform_freeConvSemigroup hμ zero_le_one one_pos
  obtain ⟨β₂, _, h2⟩ := voiculescuTransform_eq_freePhi hμ one_pos
  refine Measure.ext_of_voiculescuTransform_imag (β := max (max β₁ β₂) 0) fun y hy ↦ ?_
  have hy0 : 0 < y := lt_of_le_of_lt (le_max_right _ _) hy
  rw [h1 _ (mul_I_mem_uhpTruncCone one_pos hy0 (lt_of_le_of_lt (le_trans (le_max_left _ _)
      (le_max_left _ _)) hy)),
    h2 _ (mul_I_mem_uhpTruncCone one_pos hy0 (lt_of_le_of_lt (le_trans (le_max_right _ _)
      (le_max_left _ _)) hy)), Complex.ofReal_one, one_mul]

/-- Semigroup property `freeConvSemigroup μ (s + t) = freeConvSemigroup μ s ⊞ freeConvSemigroup μ t`
for `s, t ≥ 0`. -/
theorem freeConvSemigroup_add {μ : Measure ℝ} (hμ : IsFreeInfDiv μ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    freeConvSemigroup μ (s + t) = freeAddConv (freeConvSemigroup μ s) (freeConvSemigroup μ t) := by
  obtain ⟨β₁, _, hst⟩ := voiculescuTransform_freeConvSemigroup hμ (add_nonneg hs ht) one_pos
  obtain ⟨β₂, _, hadd⟩ :=
    voiculescuTransform_freeAddConv (freeConvSemigroup μ s) (freeConvSemigroup μ t) one_pos
  obtain ⟨β₃, _, hs_eq⟩ := voiculescuTransform_freeConvSemigroup hμ hs one_pos
  obtain ⟨β₄, _, ht_eq⟩ := voiculescuTransform_freeConvSemigroup hμ ht one_pos
  refine Measure.ext_of_voiculescuTransform_imag
    (β := max (max β₁ β₂) (max β₃ (max β₄ 0))) fun y hy ↦ ?_
  have hy0 : 0 < y := lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hy
  rw [hst _ (mul_I_mem_uhpTruncCone one_pos hy0
      (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hy)),
    hadd _ (mul_I_mem_uhpTruncCone one_pos hy0
      (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hy)),
    hs_eq _ (mul_I_mem_uhpTruncCone one_pos hy0
      (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hy)),
    ht_eq _ (mul_I_mem_uhpTruncCone one_pos hy0
      (lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_max_right _ _)) hy))]
  push_cast; ring

/-- Weak continuity at `0⁺`: `freeConvSemigroup μ t → δ_0` weakly as `t → 0⁺`. -/
theorem tendsto_freeConvSemigroup_nhdsGT_zero {μ : Measure ℝ} (hμ : IsFreeInfDiv μ) :
    Tendsto (fun t : ℝ ↦ (freeConvSemigroup μ t).toProbabilityMeasure) (𝓝[>] 0)
      (𝓝 (Measure.dirac 0).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform]; intro z hz
  have hz_uhp : z ∈ UpperHalfPlane.upperHalfPlaneSet := hz
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hF_lim : Tendsto (fun t : ℝ ↦ recipCauchyTransform (freeConvSemigroup μ t) z)
      (𝓝[>] 0) (𝓝 z) := by
    let γ := freeDrift μ; let σ := freeLevyMeasure μ
    obtain ⟨Y, hY0, hY_le⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((tendsto_poissonNevanlinnaIntegral_atTop σ 0).eventually
        (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
    have hY_uhp : (Y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa using hY0
    have hint_sq : ∀ (u : ℂ), 0 < u.im →
        Integrable (fun s : ℝ ↦ (1 + s ^ 2) / ‖u - (s : ℂ)‖ ^ 2) σ := fun u hu ↦ by
      refine Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable
        (2 * (1 + u.re ^ 2) / u.im ^ 2 + 2) (ae_of_all _ fun s ↦ ?_)
      have hnsq : ‖u - (s : ℂ)‖ ^ 2 = (s - u.re) ^ 2 + u.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hnsq, div_le_iff₀ (by positivity)]
      have h1 : 1 + s ^ 2 ≤ 2 * (1 + u.re ^ 2) + 2 * ((s - u.re) ^ 2 + u.im ^ 2) := by
        nlinarith [sq_nonneg (s - 2 * u.re), sq_nonneg u.im]
      have h2 :
          2 * (1 + u.re ^ 2) ≤ (2 * (1 + u.re ^ 2) / u.im ^ 2) * ((s - u.re) ^ 2 + u.im ^ 2) :=
        calc 2 * (1 + u.re ^ 2) = (2 * (1 + u.re ^ 2) / u.im ^ 2) * u.im ^ 2 := by
              field_simp [hu.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (s - u.re)]) (by positivity)
      rw [add_mul]; linarith
    let R : ℝ := Y + (8 / 3) * (‖z‖ + Y + |γ| + ‖∫ s, (1 + (s : ℂ) * ((Y : ℂ) * I)) /
      (((Y : ℂ) * I) - (s : ℂ)) ∂σ‖)
    have hY_norm : ‖(Y : ℂ) * I‖ = Y := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY0, Complex.norm_I, mul_one]
    have hphi_t : ∀ {t : ℝ}, 0 ≤ t → ∀ u : ℂ,
        freePhi (freeConvSemigroup μ t) u = (t : ℂ) * freePhi μ u := fun ht u ↦ by
      rw [freePhi_def, freePhi_def, freeDrift_freeConvSemigroup hμ ht,
        freeLevyMeasure_freeConvSemigroup hμ ht, integral_smul_measure,
        ENNReal.toReal_ofReal ht, Complex.real_smul]; push_cast; ring
    have hbd_R : ∀ t ∈ Ioc (0 : ℝ) 1, ‖recipCauchyTransform (freeConvSemigroup μ t) z‖ ≤ R := by
      intro t ⟨ht0, ht1⟩
      let w := recipCauchyTransform (freeConvSemigroup μ t) z
      have hw_pos : 0 < w.im := hz.trans_le (im_recipCauchyTransform_ge hz_uhp)
      have hHz : w + (t : ℂ) * freePhi μ w = z := by
        have hsub_id := recipCauchyTransform_add_freePhi_of_isFreeInfDiv
          (isFreeInfDiv_freeConvSemigroup hμ ht0.le) hz_uhp
        rwa [show recipCauchyTransform (freeConvSemigroup μ t) z = w from rfl, hphi_t ht0.le]
          at hsub_id
      have hPt : t * poissonNevanlinnaIntegral σ w.re w.im < 1 := by
        have him_z := congrArg Complex.im hHz
        rw [freePhi_def, freePhi_eq_nevanlinnaDifference_sub, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im] at him_z
        have hnim := im_nevanlinnaDifference γ 1 σ w.re hw_pos
        rw [Complex.re_add_im w] at hnim; rw [hnim] at him_z
        have h1 : 0 < w.im * (1 - t * poissonNevanlinnaIntegral σ w.re w.im) := by
          change 0 < z.im at hz; linarith
        nlinarith [mul_pos_iff.mp h1]
      have hdiff_H : z - ((Y : ℂ) * I + (t : ℂ) * freePhi μ ((Y : ℂ) * I)) =
          (w - (Y : ℂ) * I) * (1 - (t : ℂ) * ∫ s, ((1 + s ^ 2 : ℝ) : ℂ) /
            ((w - (s : ℂ)) * ((Y : ℂ) * I - (s : ℂ))) ∂σ) := by
        rw [← hHz, freePhi_def, freePhi_def]
        have heq_int : (∫ s, (1 + (s : ℂ) * w) / (w - (s : ℂ)) ∂σ) -
            (∫ s, (1 + (s : ℂ) * ((Y : ℂ) * I)) / ((Y : ℂ) * I - (s : ℂ)) ∂σ) =
            -(w - (Y : ℂ) * I) * ∫ s, ((1 + s ^ 2 : ℝ) : ℂ) /
              ((w - (s : ℂ)) * ((Y : ℂ) * I - (s : ℂ))) ∂σ := by
          rw [← integral_sub (integrable_nevanlinnaKernel_sub hw_pos σ)
              (integrable_nevanlinnaKernel_sub hY_uhp σ), ← integral_const_mul]
          congr 1; ext s
          have hws : w - (s : ℂ) ≠ 0 := fun h0 ↦ by
            have := congrArg Complex.im h0; simp at this; linarith
          have hYs : (Y : ℂ) * I - (s : ℂ) ≠ 0 := fun h0 ↦ by
            have := congrArg Complex.im h0; simp at this; linarith
          push_cast; field_simp [hws, hYs]; ring
        linear_combination (t : ℂ) * heq_int
      have hnorm_c : ‖(t : ℂ) * ∫ s, ((1 + s ^ 2 : ℝ) : ℂ) /
          ((w - (s : ℂ)) * ((Y : ℂ) * I - (s : ℂ))) ∂σ‖ ≤ 5 / 8 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        have hrw : (1 / 2) * (poissonNevanlinnaIntegral σ w.re w.im +
            poissonNevanlinnaIntegral σ 0 Y) =
            ∫ s, (1 / 2) * ((1 + s ^ 2) / ‖w - (s : ℂ)‖ ^ 2 +
              (1 + s ^ 2) / ‖(Y : ℂ) * I - (s : ℂ)‖ ^ 2) ∂σ := by
          rw [integral_const_mul, integral_add (hint_sq w hw_pos) (hint_sq ((Y : ℂ) * I) hY_uhp)]
          congr 2 <;> [rw [poissonNevanlinnaIntegral_def]; rw [poissonNevanlinnaIntegral_def]] <;>
            congr 1 <;> ext s <;> rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] <;>
            simp <;> ring
        have hint_le : ‖∫ s, ((1 + s ^ 2 : ℝ) : ℂ) /
            ((w - (s : ℂ)) * ((Y : ℂ) * I - (s : ℂ))) ∂σ‖ ≤
            (1 / 2) * (poissonNevanlinnaIntegral σ w.re w.im +
              poissonNevanlinnaIntegral σ 0 Y) := by
          rw [hrw]
          refine norm_integral_le_of_norm_le
            (((hint_sq w hw_pos).add (hint_sq ((Y : ℂ) * I) hY_uhp)).const_mul (1 / 2))
            (ae_of_all _ fun s ↦ ?_)
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
            norm_mul]
          have hcomb : 1 / (‖w - (s : ℂ)‖ * ‖(Y : ℂ) * I - (s : ℂ)‖) ≤
              (1 / 2) * (1 / ‖w - (s : ℂ)‖ ^ 2 + 1 / ‖(Y : ℂ) * I - (s : ℂ)‖ ^ 2) := by
            rw [← sub_nonneg, show (1 / 2) * (1 / ‖w - (s : ℂ)‖ ^ 2 +
                1 / ‖(Y : ℂ) * I - (s : ℂ)‖ ^ 2) - 1 / (‖w - (s : ℂ)‖ * ‖(Y : ℂ) * I - (s : ℂ)‖) =
                (1 / 2) * (1 / ‖w - (s : ℂ)‖ - 1 / ‖(Y : ℂ) * I - (s : ℂ)‖) ^ 2 by ring]
            positivity
          calc (1 + s ^ 2) / (‖w - (s : ℂ)‖ * ‖(Y : ℂ) * I - (s : ℂ)‖)
              = (1 + s ^ 2) * (1 / (‖w - (s : ℂ)‖ * ‖(Y : ℂ) * I - (s : ℂ)‖)) := by ring
            _ ≤ (1 + s ^ 2) * ((1 / 2) * (1 / ‖w - (s : ℂ)‖ ^ 2 +
                  1 / ‖(Y : ℂ) * I - (s : ℂ)‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hcomb (by positivity)
            _ = (1 / 2) * ((1 + s ^ 2) / ‖w - (s : ℂ)‖ ^ 2 +
                  (1 + s ^ 2) / ‖(Y : ℂ) * I - (s : ℂ)‖ ^ 2) := by ring
        nlinarith [mul_le_mul_of_nonneg_left hint_le ht0.le, hPt, hY_le,
          poissonNevanlinnaIntegral_nonneg σ 0 Y]
      have hfac_lb : 3 / 8 ≤ ‖1 - (t : ℂ) * ∫ s, ((1 + s ^ 2 : ℝ) : ℂ) /
          ((w - (s : ℂ)) * ((Y : ℂ) * I - (s : ℂ))) ∂σ‖ := by
        have := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * ∫ s, ((1 + s ^ 2 : ℝ) : ℂ) /
          ((w - (s : ℂ)) * ((Y : ℂ) * I - (s : ℂ))) ∂σ)
        rw [norm_one] at this; linarith
      have hdiff_ub : ‖z - ((Y : ℂ) * I + (t : ℂ) * freePhi μ ((Y : ℂ) * I))‖ ≤
          ‖z‖ + Y + |γ| + ‖∫ s, (1 + (s : ℂ) * ((Y : ℂ) * I)) / (((Y : ℂ) * I) - (s : ℂ)) ∂σ‖ := by
        rw [freePhi_def]
        have hbd1 : ‖(Y : ℂ) * I + (t : ℂ) * ((γ : ℂ) +
            ∫ s, (1 + (s : ℂ) * ((Y : ℂ) * I)) / (((Y : ℂ) * I) - (s : ℂ)) ∂σ)‖ ≤
            Y + 1 * (|γ| + ‖∫ s, (1 + (s : ℂ) * ((Y : ℂ) * I)) /
              (((Y : ℂ) * I) - (s : ℂ)) ∂σ‖) := by
          refine (norm_add_le _ _).trans (add_le_add hY_norm.le ?_)
          rw [norm_mul]
          exact mul_le_mul (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact ht1)
            ((norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs]))
            (norm_nonneg _) zero_le_one
        linarith [norm_sub_le z ((Y : ℂ) * I + (t : ℂ) * ((γ : ℂ) +
          ∫ s, (1 + (s : ℂ) * ((Y : ℂ) * I)) / (((Y : ℂ) * I) - (s : ℂ)) ∂σ))]
      have hwy_le : ‖w - (Y : ℂ) * I‖ ≤ (8 / 3) * (‖z‖ + Y + |γ| +
          ‖∫ s, (1 + (s : ℂ) * ((Y : ℂ) * I)) / (((Y : ℂ) * I) - (s : ℂ)) ∂σ‖) := by
        have h1 := congrArg Norm.norm hdiff_H; rw [norm_mul] at h1
        have h2 := mul_le_mul_of_nonneg_left hfac_lb (norm_nonneg (w - (Y : ℂ) * I))
        rw [mul_comm] at h2; linarith
      calc ‖w‖ ≤ ‖(Y : ℂ) * I‖ + ‖w - (Y : ℂ) * I‖ := by
            simpa [sub_add_cancel] using norm_add_le ((Y : ℂ) * I) (w - (Y : ℂ) * I)
        _ ≤ R := by dsimp only [R]; rw [hY_norm]; linarith
    let B : ℝ := |γ| + σ.real Set.univ * ((1 + R ^ 2) / z.im + R)
    have hF_sub : ∀ t ∈ Ioc (0 : ℝ) 1, ‖recipCauchyTransform (freeConvSemigroup μ t) z - z‖ ≤
        t * B := fun t ht ↦ by
      let w := recipCauchyTransform (freeConvSemigroup μ t) z
      have hw_im : z.im ≤ w.im := im_recipCauchyTransform_ge hz_uhp
      have hwR : ‖w‖ ≤ R := hbd_R t ht
      have hR0 : 0 ≤ R := (norm_nonneg w).trans hwR
      have hsub_id := recipCauchyTransform_add_freePhi_of_isFreeInfDiv
        (isFreeInfDiv_freeConvSemigroup hμ ht.1.le) hz_uhp
      rw [show recipCauchyTransform (freeConvSemigroup μ t) z = w from rfl,
        hphi_t ht.1.le] at hsub_id
      rw [show recipCauchyTransform (freeConvSemigroup μ t) z - z = -((t : ℂ) * freePhi μ w) from by
          linear_combination hsub_id,
        norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      refine mul_le_mul_of_nonneg_left ?_ ht.1.le
      rw [freePhi_def]; refine (norm_add_le _ _).trans ?_; rw [Complex.norm_real, Real.norm_eq_abs]
      have hint_w : ‖∫ s, (1 + (s : ℂ) * w) / (w - (s : ℂ)) ∂σ‖ ≤
          σ.real Set.univ * ((1 + R ^ 2) / z.im + R) := by
        refine (norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun s ↦ ?_)).trans_eq
          (by rw [integral_const, smul_eq_mul])
        have hws : w - (s : ℂ) ≠ 0 := fun h0 ↦ by
          have := congrArg Complex.im h0; simp at this; linarith [hz.trans_le hw_im]
        rw [show (1 + (s : ℂ) * w) / (w - (s : ℂ)) = (1 + w ^ 2) / (w - (s : ℂ)) - w by
          field_simp [hws]; ring]
        have hden : z.im ≤ ‖w - (s : ℂ)‖ := hw_im.trans (by
          simpa [abs_of_pos (hz.trans_le hw_im)] using Complex.abs_im_le_norm (w - (s : ℂ)))
        have h1 : ‖(1 + w ^ 2) / (w - (s : ℂ))‖ ≤ (1 + R ^ 2) / z.im := by
          rw [norm_div]; refine div_le_div₀ (by positivity) ?_ hz hden
          exact (norm_add_le 1 (w ^ 2)).trans (by rw [norm_one, norm_pow]; gcongr)
        exact (norm_sub_le _ _).trans (add_le_add h1 hwR)
      dsimp only [B]; linarith
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (mem_of_superset (Ioo_mem_nhdsGT one_pos) fun t ⟨ht0, ht1⟩ ↦ hF_sub t ⟨ht0, ht1.le⟩)
      (by simpa using ((continuous_id.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul_const B)
  have hG_lim : Tendsto (fun t : ℝ ↦ cauchyTransform (freeConvSemigroup μ t) z)
      (𝓝[>] 0) (𝓝 (cauchyTransform (Measure.dirac 0) z)) := by
    simpa [recipCauchyTransform_def, cauchyTransform_dirac] using hF_lim.inv₀ hz0
  simpa [cauchyTransform_def] using hG_lim.neg

/-- `freeConvSemigroup μ` is a weakly continuous free additive convolution semigroup. -/
theorem isFreeConvSemigroup_freeConvSemigroup {μ : Measure ℝ} (hμ : IsFreeInfDiv μ) :
    IsFreeConvSemigroup (freeConvSemigroup μ) :=
  (isFreeConvSemigroup_iff (freeConvSemigroup μ)).mpr
    ⟨freeConvSemigroup_zero μ, fun _ hs _ ht ↦ freeConvSemigroup_add hμ hs ht,
      tendsto_freeConvSemigroup_nhdsGT_zero hμ⟩

/-- Every member `ν t` (`t ≥ 0`) of a free additive convolution semigroup is `⊞`-infinitely
divisible. -/
theorem isFreeInfDiv_of_isFreeConvSemigroup {ν : ℝ → Measure ℝ} (hν : IsFreeConvSemigroup ν)
    {t : ℝ} (ht : 0 ≤ t) : IsFreeInfDiv (ν t) := by
  rw [isFreeConvSemigroup_def] at hν; rcases hν with ⟨hν_prob, hν0, hνadd, _⟩; rw [isFreeInfDiv_def]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [hν0]; exact (isFreeInfDiv_def _).mp (isFreeInfDiv_dirac 0)
  · refine ⟨hν_prob t ht, fun n hn ↦ ⟨ν (t / n), hν_prob (t / n) (by positivity), ?_⟩⟩
    have : IsProbabilityMeasure (ν (t / n)) := hν_prob (t / n) (by positivity)
    have hpow : ∀ k : ℕ, 1 ≤ k →
        freeAddConvPow (ν (t / n)) k = ν ((k : ℝ) * (t / n)) := fun k hk ↦ by
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ m _ ih =>
          rw [freeAddConvPow_succ, ih, ← hνadd _ (by positivity) _ (by positivity)]
          congr 1; push_cast; ring
    rw [hpow n hn, mul_div_cancel₀ t (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn))]

/-- Uniqueness of semigroup embedding: any weakly continuous free additive convolution semigroup
with `ν 1 = μ` coincides with `freeConvSemigroup μ` on `[0, ∞)`. -/
theorem eq_freeConvSemigroup_of_isFreeConvSemigroup {μ : Measure ℝ} (hμ : IsFreeInfDiv μ)
    {ν : ℝ → Measure ℝ} (hν : IsFreeConvSemigroup ν) (h1 : ν 1 = μ)
    {t : ℝ} (ht : 0 ≤ t) : ν t = freeConvSemigroup μ t := by
  rw [isFreeConvSemigroup_def] at hν; rcases hν with ⟨hν_prob, hν0, hνadd, hν_tend⟩
  have hsg := isFreeConvSemigroup_freeConvSemigroup hμ
  rw [isFreeConvSemigroup_def] at hsg; rcases hsg with ⟨hsg_prob, hsg0, hsg_add, _⟩
  have hsem_nat : ∀ {τ : ℝ → Measure ℝ}, (τ 0 = Measure.dirac 0) →
      (∀ s ≥ 0, ∀ r ≥ 0, τ (s + r) = freeAddConv (τ s) (τ r)) → τ 1 = μ →
      ∀ k : ℕ, τ (k : ℝ) = freeAddConvPow μ k := fun {τ} hτ0 hτadd hτ1 k ↦ by
    induction k with
    | zero => simp [hτ0]
    | succ m ih =>
        rw [Nat.cast_succ, hτadd _ (Nat.cast_nonneg m) _ zero_le_one, ih, hτ1, freeAddConvPow_succ]
  have hrat : ∀ p q : ℕ, 1 ≤ q → ν ((p : ℝ) / q) = freeConvSemigroup μ ((p : ℝ) / q) :=
      fun p q hq ↦ by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hpq_nn : 0 ≤ (p : ℝ) / q := by positivity
    have hpow_eq : ∀ {τ : ℝ → Measure ℝ}, (τ 0 = Measure.dirac 0) →
        (∀ s ≥ 0, ∀ r ≥ 0, τ (s + r) = freeAddConv (τ s) (τ r)) →
        ∀ k : ℕ, freeAddConvPow (τ ((p : ℝ) / q)) k = τ ((k : ℝ) * ((p : ℝ) / q)) :=
      fun {τ} hτ0 hτadd k ↦ by
        induction k with
        | zero => simp [hτ0]
        | succ m ih =>
            rw [freeAddConvPow_succ, ih, ← hτadd _ (by positivity) _ hpq_nn]
            congr 1; push_cast; ring
    have : IsProbabilityMeasure (ν ((p : ℝ) / q)) := hν_prob _ hpq_nn
    obtain ⟨β₁, _, hφ₁⟩ := voiculescuTransform_freeAddConvPow (ν ((p : ℝ) / q)) q one_pos
    obtain ⟨β₂, _, hφ₂⟩ :=
      voiculescuTransform_freeAddConvPow (freeConvSemigroup μ ((p : ℝ) / q)) q one_pos
    refine Measure.ext_of_voiculescuTransform_imag (β := max (max β₁ β₂) 0) fun y hy ↦ ?_
    have hy0 : 0 < y := lt_of_le_of_lt (le_max_right _ _) hy
    have h1y := hφ₁ _ (mul_I_mem_uhpTruncCone one_pos hy0
      (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hy))
    have h2y := hφ₂ _ (mul_I_mem_uhpTruncCone one_pos hy0
      (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hy))
    have heq_pow : freeAddConvPow (ν ((p : ℝ) / q)) q =
        freeAddConvPow (freeConvSemigroup μ ((p : ℝ) / q)) q := by
      rw [hpow_eq hν0 hνadd q, hpow_eq hsg0 hsg_add q, mul_div_cancel₀ _ hq_pos.ne',
        hsem_nat hν0 hνadd h1 p, hsem_nat hsg0 hsg_add (freeConvSemigroup_one hμ) p]
    rw [heq_pow] at h1y
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq)) (h1y.symm.trans h2y)
  let q : ℕ → ℝ := fun n ↦ ((Nat.floor (t * ((n : ℝ) + 1)) + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)
  have hq_gt : ∀ n : ℕ, t < q n := fun n ↦ by
    dsimp [q]; rw [lt_div_iff₀ (by positivity)]; push_cast
    linarith [Nat.lt_floor_add_one (t * ((n : ℝ) + 1))]
  have hq_tend : Tendsto (fun n : ℕ ↦ q n - t) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ sub_pos.mpr (hq_gt n)⟩
    refine squeeze_zero (fun n ↦ (sub_pos.mpr (hq_gt n)).le) (fun n ↦ ?_)
      (tendsto_const_nhds (x := (1 : ℝ)).div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    dsimp [q]; rw [div_sub' (by positivity), div_le_div_iff_of_pos_right (by positivity)]
    push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ t * ((n : ℝ) + 1))]
  let νp : ℝ → ProbabilityMeasure ℝ := fun s ↦
    if hs : 0 ≤ s then @Measure.toProbabilityMeasure ℝ _ (ν s) (hν_prob s hs)
    else (Measure.dirac (0 : ℝ)).toProbabilityMeasure
  have hL_tend : Tendsto (fun n : ℕ ↦ νp (q n)) atTop (𝓝 (νp t)) := by
    have hconv := tendsto_freeAddConv_of_tendsto (tendsto_const_nhds (x := νp t))
      (((hν_tend hν_prob).congr fun _ ↦ rfl).comp hq_tend)
    rw [show (freeAddConv (νp t : Measure ℝ)
        ((Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ)).toProbabilityMeasure = νp t from
      ProbabilityMeasure.toMeasure_injective (by
        simp only [νp, dite_eq_left ht, Measure.coe_toProbabilityMeasure]
        have : IsProbabilityMeasure (ν t) := hν_prob t ht
        exact freeAddConv_dirac_zero_right (ν t))]
      at hconv
    refine hconv.congr' (Eventually.of_forall fun n ↦ ProbabilityMeasure.toMeasure_injective ?_)
    have hqt := (sub_pos.mpr (hq_gt n)).le
    simp only [Function.comp_apply, νp, dite_eq_left ht, dite_eq_left hqt,
      dite_eq_left (ht.trans (hq_gt n).le), Measure.coe_toProbabilityMeasure]
    rw [← hνadd t ht (q n - t) hqt]; congr 1; ring
  have hR_tend : Tendsto (fun n : ℕ ↦ (freeConvSemigroup μ (q n)).toProbabilityMeasure) atTop
      (𝓝 (freeConvSemigroup μ t).toProbabilityMeasure) := by
    have hconv := tendsto_freeAddConv_of_tendsto
      (tendsto_const_nhds (x := (freeConvSemigroup μ t).toProbabilityMeasure))
      ((tendsto_freeConvSemigroup_nhdsGT_zero hμ).comp hq_tend)
    rw [show (freeAddConv ((freeConvSemigroup μ t).toProbabilityMeasure : Measure ℝ)
        ((Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ)).toProbabilityMeasure =
        (freeConvSemigroup μ t).toProbabilityMeasure from
      ProbabilityMeasure.toMeasure_injective (by simp)] at hconv
    refine hconv.congr' (Eventually.of_forall fun n ↦ ProbabilityMeasure.toMeasure_injective ?_)
    simp only [Function.comp_apply, Measure.coe_toProbabilityMeasure]
    rw [← freeConvSemigroup_add hμ ht (sub_pos.mpr (hq_gt n)).le]; congr 1; ring
  have h_eq_seq : (fun n : ℕ ↦ νp (q n)) =
      (fun n : ℕ ↦ (freeConvSemigroup μ (q n)).toProbabilityMeasure) := funext fun n ↦
    ProbabilityMeasure.toMeasure_injective <| by
      simp only [νp, dite_eq_left (ht.trans (hq_gt n).le), Measure.coe_toProbabilityMeasure]
      dsimp only [q]; rw [← Nat.cast_add_one n]; exact hrat _ (n + 1) (Nat.succ_pos n)
  rw [h_eq_seq] at hL_tend
  simpa [νp, ht] using congrArg (fun p : ProbabilityMeasure ℝ ↦ (p : Measure ℝ))
    (tendsto_nhds_unique hL_tend hR_tend)

/-! ### Section 5: Second Moments, Mean, Variance, Convolution, and Positive Dilation -/

private lemma im_recipCauchyTransform_mul_I_ge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {y : ℝ} (hy : 0 < y) : y ≤ (recipCauchyTransform μ ((y : ℂ) * I)).im := by
  simpa using im_recipCauchyTransform_ge (μ := μ) (z := (y : ℂ) * I) (by simpa using hy)

private lemma mul_im_div_normSq_le_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {y : ℝ} (hy : 0 < y) (s : ℝ) :
    y * (recipCauchyTransform μ ((y : ℂ) * I)).im /
      Complex.normSq (recipCauchyTransform μ ((y : ℂ) * I) - (s : ℂ)) ≤ 1 := by
  have hw_im := im_recipCauchyTransform_mul_I_ge (μ := μ) hy
  have hw_pos : 0 < (recipCauchyTransform μ ((y : ℂ) * I)).im := hy.trans_le hw_im
  have hnsq : (recipCauchyTransform μ ((y : ℂ) * I)).im ^ 2 ≤
      Complex.normSq (recipCauchyTransform μ ((y : ℂ) * I) - (s : ℂ)) := by
    rw [Complex.normSq_apply]; simp
    nlinarith [sq_nonneg ((recipCauchyTransform μ ((y : ℂ) * I)).re - s)]
  rw [div_le_one (lt_of_lt_of_le (sq_pos_of_pos hw_pos) hnsq)]; nlinarith

private lemma integrable_of_bound_mul_div_sq_add (ρ : Measure ℝ)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ s, 0 ≤ f s) {C : ℝ}
    (hint : ∀ n : ℕ, Integrable (fun s : ℝ ↦
      ((n : ℝ) + 1) ^ 2 * f s / (s ^ 2 + ((n : ℝ) + 1) ^ 2)) ρ)
    (hbd : ∀ n : ℕ, ∫ s : ℝ, ((n : ℝ) + 1) ^ 2 * f s / (s ^ 2 + ((n : ℝ) + 1) ^ 2) ∂ρ ≤ C) :
    Integrable f ρ := by
  let g : ℕ → ℝ → ℝ≥0∞ := fun n s ↦
    ENNReal.ofReal (((n : ℝ) + 1) ^ 2 * f s / (s ^ 2 + ((n : ℝ) + 1) ^ 2))
  have hg_mono : Monotone g := fun m n hmn s ↦ ENNReal.ofReal_le_ofReal <| by
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    have hsq : ((m : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    rw [mul_div_right_comm, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith [sq_nonneg s])) (hf_nn s)
  have hg_tend : ∀ s : ℝ, Tendsto (fun n ↦ g n s) atTop (𝓝 (ENNReal.ofReal (f s))) := fun s ↦ by
    refine ENNReal.tendsto_ofReal ?_
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + s ^ 2 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero).comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))))
    have hq : Tendsto (fun n : ℕ ↦ f s * (1 + s ^ 2 / ((n : ℝ) + 1) ^ 2)⁻¹)
        atTop (𝓝 (f s * 1⁻¹)) := (tendsto_const_nhds (x := f s)).mul (hinv.inv₀ one_ne_zero)
    rw [inv_one, mul_one] at hq
    exact hq.congr fun n ↦ by
      rw [← div_eq_mul_inv]; field_simp [show ((n : ℝ) + 1) ^ 2 ≠ 0 by positivity]; ring
  have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := ρ)
    (fun n ↦ (show Measurable (g n) from
      ((measurable_const.mul hf_meas).div (by fun_prop)).ennreal_ofReal).aemeasurable)
    (ae_of_all _ fun s _ _ h ↦ hg_mono h s) (ae_of_all _ hg_tend)
  have hle : ∫⁻ s, ENNReal.ofReal (f s) ∂ρ ≤ ENNReal.ofReal C :=
    le_of_tendsto hlim (Eventually.of_forall fun n ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (ae_of_all _ fun s ↦
        div_nonneg (mul_nonneg (sq_nonneg _) (hf_nn s)) (by positivity))]
      exact ENNReal.ofReal_le_ofReal (hbd n))
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, show ∫⁻ s, ‖f s‖ₑ ∂ρ = ∫⁻ s, ENNReal.ofReal (f s) ∂ρ from by
    congr 1; ext s; rw [Real.eNorm_of_nonneg (hf_nn s)]]
  exact hle.trans_lt ENNReal.ofReal_lt_top

private lemma tendsto_mul_I_sub_mul_I_of_integrable_sq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) ν) :
    Tendsto (fun y : ℝ ↦ ((y : ℂ) * I) *
        (recipCauchyTransform ν ((y : ℂ) * I) - (y : ℂ) * I + ((∫ x : ℝ, x ∂ν : ℝ) : ℂ)))
      atTop (𝓝 (-(variance id ν : ℂ))) := by
  have hvar : variance id ν = (∫ x : ℝ, x ^ 2 ∂ν) - (∫ x : ℝ, x ∂ν) ^ 2 := by
    rw [variance_eq_sub ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h2)]; rfl
  set m₁ : ℝ := ∫ x : ℝ, x ∂ν; set m₂ : ℝ := ∫ x : ℝ, x ^ 2 ∂ν
  have hE : Tendsto (fun y : ℝ ↦ ((y : ℂ) * I) ^ 3 *
      (resolventTransform ν ((y : ℂ) * I) +
        ((y : ℂ) * I)⁻¹ + (m₁ : ℂ) * ((y : ℂ) * I)⁻¹ ^ 2)) atTop (𝓝 (-(m₂ : ℂ))) := by
    simpa [Finset.sum_range_succ, m₁, m₂, add_assoc] using
      tendsto_mul_I_pow_mul_resolventTransform_add_sum (μ := ν) (r := 2) h2
  have hzR : Tendsto (fun y : ℝ ↦ (y : ℂ) * I * resolventTransform ν ((y : ℂ) * I))
      atTop (𝓝 (-1)) := by simpa using tendsto_mul_I_mul_resolventTransform (μ := ν)
  have hinv_z : Tendsto (fun y : ℝ ↦ ((y : ℂ) * I)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    simpa [Function.comp_def, mul_inv, mul_comm] using
      ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).mul_const I⁻¹
  have hlim : Tendsto (fun y : ℝ ↦
      ((y : ℂ) * I * resolventTransform ν ((y : ℂ) * I))⁻¹ *
        (-(((m₁ : ℂ) ^ 2 + ((y : ℂ) * I) ^ 3 * (resolventTransform ν ((y : ℂ) * I) +
            ((y : ℂ) * I)⁻¹ + (m₁ : ℂ) * ((y : ℂ) * I)⁻¹ ^ 2))) +
          (m₁ : ℂ) * (((y : ℂ) * I) ^ 3 * (resolventTransform ν ((y : ℂ) * I) +
            ((y : ℂ) * I)⁻¹ + (m₁ : ℂ) * ((y : ℂ) * I)⁻¹ ^ 2)) * ((y : ℂ) * I)⁻¹))
      atTop (𝓝 (-(variance id ν : ℂ))) := by
    have h0 := (hzR.inv₀ (by norm_num)).mul
      (((((tendsto_const_nhds (x := (m₁ : ℂ) ^ 2)).add hE).neg)).add
        (((tendsto_const_nhds (x := (m₁ : ℂ))).mul hE).mul hinv_z))
    rwa [show (-1 : ℂ)⁻¹ * (-((m₁ : ℂ) ^ 2 + -(m₂ : ℂ)) + (m₁ : ℂ) * -(m₂ : ℂ) * 0) =
        -(variance id ν : ℂ) by rw [hvar]; push_cast; ring] at h0
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
  dsimp only
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  have hG0 : cauchyTransform ν ((y : ℂ) * I) ≠ 0 :=
    cauchyTransform_ne_zero (IsProbabilityMeasure.ne_zero ν) (by simpa using hy)
  have hR0 : resolventTransform ν ((y : ℂ) * I) ≠ 0 := by
    rw [cauchyTransform_def] at hG0; exact neg_ne_zero.mp hG0
  rw [show recipCauchyTransform ν ((y : ℂ) * I) = -(resolventTransform ν ((y : ℂ) * I))⁻¹ from by
    rw [recipCauchyTransform_def, cauchyTransform_def, inv_neg]]
  field_simp [hy0, I_ne_zero, hR0]; ring

private lemma tendsto_recipCauchyTransform_sub_mul_I_of_integrable_sq (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (h2 : Integrable (fun x : ℝ ↦ x ^ 2) ν) :
    Tendsto (fun y : ℝ ↦ recipCauchyTransform ν ((y : ℂ) * I) - (y : ℂ) * I)
      atTop (𝓝 (-((∫ x : ℝ, x ∂ν : ℝ) : ℂ))) := by
  have hinv_z : Tendsto (fun y : ℝ ↦ ((y : ℂ) * I)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    simpa [Function.comp_def, mul_inv, mul_comm] using
      ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).mul_const I⁻¹
  have hsub : Tendsto (fun y : ℝ ↦
      ((y : ℂ) * I)⁻¹ * (((y : ℂ) * I) *
        (recipCauchyTransform ν ((y : ℂ) * I) - (y : ℂ) * I + ((∫ x : ℝ, x ∂ν : ℝ) : ℂ))) -
        ((∫ x : ℝ, x ∂ν : ℝ) : ℂ)) atTop (𝓝 (-((∫ x : ℝ, x ∂ν : ℝ) : ℂ))) := by
    simpa using (hinv_z.mul (tendsto_mul_I_sub_mul_I_of_integrable_sq ν h2)).sub
      (tendsto_const_nhds (x := ((∫ x : ℝ, x ∂ν : ℝ) : ℂ)))
  refine hsub.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
  field_simp [Complex.ofReal_ne_zero.2 hy.ne', I_ne_zero]; ring

private lemma tendsto_mul_im_recipCauchyTransform_sub_of_integrable_sq (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (h2 : Integrable (fun x : ℝ ↦ x ^ 2) ν) :
    Tendsto (fun y : ℝ ↦ y * ((recipCauchyTransform ν ((y : ℂ) * I)).im - y))
      atTop (𝓝 (variance id ν)) := by
  have him := Complex.continuous_im.continuousAt.tendsto.comp
    ((tendsto_mul_I_sub_mul_I_of_integrable_sq ν h2).mul_const (-I))
  rw [show (-(variance id ν : ℂ) * -I).im = variance id ν by simp] at him
  refine him.congr fun y ↦ ?_
  dsimp only [Function.comp_def]
  rw [show (((y : ℂ) * I) * (recipCauchyTransform ν ((y : ℂ) * I) - (y : ℂ) * I +
        ((∫ x : ℝ, x ∂ν : ℝ) : ℂ))) * (-I) =
      (y : ℂ) * (recipCauchyTransform ν ((y : ℂ) * I) - (y : ℂ) * I +
        ((∫ x : ℝ, x ∂ν : ℝ) : ℂ)) from by
    calc _ = (y : ℂ) * (recipCauchyTransform ν ((y : ℂ) * I) - (y : ℂ) * I +
          ((∫ x : ℝ, x ∂ν : ℝ) : ℂ)) * (-(I * I)) := by ring
      _ = _ := by rw [I_mul_I]; ring, Complex.im_ofReal_mul]
  simp

private lemma mul_im_recipCauchyTransform_sub_eq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {y : ℝ} (hy : 0 < y) :
    y * ((recipCauchyTransform ν ((y : ℂ) * I)).im - y) =
      ∫ s : ℝ, y ^ 2 * (1 + s ^ 2) / (s ^ 2 + y ^ 2) ∂(recipNevanlinnaMeasure ν) := by
  have hy_uhp : (y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa using hy
  have hswap : (∫ s, TauCeti.nevanlinnaKernel ((y : ℂ) * I) s ∂(recipNevanlinnaMeasure ν)).im =
      ∫ s, (TauCeti.nevanlinnaKernel ((y : ℂ) * I) s).im ∂(recipNevanlinnaMeasure ν) := by
    simpa using (Complex.imCLM.integral_comp_comm
      (TauCeti.integrable_nevanlinnaKernel hy_uhp (recipNevanlinnaMeasure ν))).symm
  have him := congrArg Complex.im (recipCauchyTransform_eq_nevanlinna ν hy_uhp)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him
  rw [hswap] at him
  rw [show (recipCauchyTransform ν ((y : ℂ) * I)).im - y =
      ∫ s, (TauCeti.nevanlinnaKernel ((y : ℂ) * I) s).im ∂(recipNevanlinnaMeasure ν) by linarith,
    ← integral_const_mul]
  congr 1; ext s; rw [TauCeti.nevanlinnaKernel_im]
  have hnsq : Complex.normSq ((s : ℂ) - (y : ℂ) * I) = s ^ 2 + y ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  simp [hnsq]; ring

private lemma integrable_mul_div_sq_add (ρ : Measure ℝ) [IsFiniteMeasure ρ] {y : ℝ} (hy : 0 < y) :
    Integrable (fun s : ℝ ↦ y ^ 2 * (1 + s ^ 2) / (s ^ 2 + y ^ 2)) ρ := by
  refine Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable
    (max (y ^ 2) 1) (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have h1 : y ^ 2 ≤ max (y ^ 2) 1 := le_max_left _ _
  have h2 : y ^ 2 * s ^ 2 ≤ max (y ^ 2) 1 * s ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have h3 : y ^ 2 ≤ max (y ^ 2) 1 * y ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (le_max_right _ _)
  nlinarith

/-- **Second-moment equivalence with the $F$-representing measure**: a probability measure `ν`
has finite second moment iff its $F$-representing measure `recipNevanlinnaMeasure ν` does. -/
theorem integrable_sq_iff_integrable_sq_recipNevanlinnaMeasure (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    Integrable (fun x : ℝ ↦ x ^ 2) ν ↔
      Integrable (fun x : ℝ ↦ x ^ 2) (recipNevanlinnaMeasure ν) := by
  constructor
  · intro hν
    obtain ⟨C, hC⟩ := ((tendsto_mul_im_recipCauchyTransform_sub_of_integrable_sq ν hν).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ))))).bddAbove_range
    have h1s : Integrable (fun s : ℝ ↦ 1 + s ^ 2) (recipNevanlinnaMeasure ν) := by
      refine integrable_of_bound_mul_div_sq_add (recipNevanlinnaMeasure ν) (by fun_prop)
        (fun s ↦ by positivity) (C := C) (fun n ↦ integrable_mul_div_sq_add _ (by positivity))
        (fun n ↦ ?_)
      have hn := hC ⟨n, rfl⟩
      rwa [Function.comp_apply, mul_im_recipCauchyTransform_sub_eq ν (by positivity)] at hn
    exact (h1s.sub (integrable_const (1 : ℝ))).congr (ae_of_all _ fun s ↦ by simp)
  · intro hρ
    let ρ := recipNevanlinnaMeasure ν
    have hρ_abs : Integrable (fun s : ℝ ↦ |s|) ρ :=
      ((integrable_const (1 : ℝ)).add hρ).mono' (by fun_prop : Measurable _).aestronglyMeasurable
        (ae_of_all _ fun s ↦ by
          change ‖|s|‖ ≤ 1 + s ^ 2
          rw [Real.norm_eq_abs, abs_abs]; nlinarith [sq_nonneg (|s| - 1), sq_abs s])
    let C : ℝ := |recipShift ν| + ∫ s : ℝ, |s| ∂ρ
    let V : ℝ := ρ.real Set.univ + ∫ s : ℝ, s ^ 2 ∂ρ
    have hV : ∫ s : ℝ, (1 + s ^ 2) ∂ρ = V := by
      rw [integral_add (integrable_const 1) hρ, integral_const, smul_eq_mul, mul_one]
    refine integrable_of_bound_mul_div_sq_add ν (by fun_prop) (fun s ↦ sq_nonneg s)
      (C := C ^ 2 + V) (fun n ↦
        Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable
        (((n : ℝ) + 1) ^ 2) (ae_of_all _ fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg ((n : ℝ) + 1), sq_nonneg s])) (fun n ↦ ?_)
    set y : ℝ := (n : ℝ) + 1
    have hy0 : 0 < y := by positivity
    have hy_uhp : (y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa using hy0
    let u : ℝ := (recipCauchyTransform ν ((y : ℂ) * I)).re
    let v : ℝ := (recipCauchyTransform ν ((y : ℂ) * I)).im
    have hv_ge : y ≤ v := im_recipCauchyTransform_mul_I_ge hy0
    have hv0 : 0 < v := hy0.trans_le hv_ge
    have hu_bd : |u| ≤ C := by
      have hre := congrArg Complex.re (recipCauchyTransform_eq_nevanlinna ν hy_uhp)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hre
      rw [show (∫ s, TauCeti.nevanlinnaKernel ((y : ℂ) * I) s ∂ρ).re =
          ∫ s, (TauCeti.nevanlinnaKernel ((y : ℂ) * I) s).re ∂ρ from by
        simpa using (Complex.reCLM.integral_comp_comm
          (TauCeti.integrable_nevanlinnaKernel hy_uhp ρ)).symm] at hre
      have hint_le : ‖∫ s, (TauCeti.nevanlinnaKernel ((y : ℂ) * I) s).re ∂ρ‖ ≤ ∫ s, |s| ∂ρ := by
        refine norm_integral_le_of_norm_le hρ_abs (ae_of_all _ fun s ↦ ?_)
        have hker_re : (TauCeti.nevanlinnaKernel ((y : ℂ) * I) s).re =
            s * (1 - y ^ 2) / (s ^ 2 + y ^ 2) := by
          rw [TauCeti.nevanlinnaKernel_def, Complex.div_re, Complex.normSq_apply]
          simp; field_simp; ring
        rw [hker_re, Real.norm_eq_abs, abs_div, abs_mul,
          abs_of_pos (by positivity : 0 < s ^ 2 + y ^ 2),
          div_le_iff₀ (by positivity)]
        have hy1 : 1 ≤ y := by dsimp [y]; linarith [Nat.cast_nonneg (α := ℝ) n]
        have h1y2 : |1 - y ^ 2| ≤ y ^ 2 := by rw [abs_of_nonpos (by nlinarith)]; nlinarith
        nlinarith [abs_nonneg s, sq_nonneg s]
      rw [show u = recipShift ν + ∫ s, (TauCeti.nevanlinnaKernel ((y : ℂ) * I) s).re ∂ρ from hre]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (by simpa [Real.norm_eq_abs] using hint_le))
    have hv_bd : y * (v - y) ≤ V := by
      rw [← hV, show y * (v - y) = y * ((recipCauchyTransform ν ((y : ℂ) * I)).im - y) from rfl,
        mul_im_recipCauchyTransform_sub_eq ν hy0]
      refine integral_mono (integrable_mul_div_sq_add ρ hy0)
        ((integrable_const (1 : ℝ)).add hρ) fun s ↦ ?_
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg s, sq_nonneg y]
    have hint_lhs : ∫ s : ℝ, y ^ 2 * s ^ 2 / (s ^ 2 + y ^ 2) ∂ν =
        y ^ 2 * (1 + y * (cauchyTransform ν ((y : ℂ) * I)).im) := by
      have hint_div : Integrable (fun s : ℝ ↦ y ^ 2 / (s ^ 2 + y ^ 2)) ν :=
        Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1
          (ae_of_all _ fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
          linarith [sq_nonneg s])
      rw [show ∫ s : ℝ, y ^ 2 * s ^ 2 / (s ^ 2 + y ^ 2) ∂ν =
            ∫ s : ℝ, (y ^ 2 - y ^ 2 * (y ^ 2 / (s ^ 2 + y ^ 2))) ∂ν from
          integral_congr_ae (ae_of_all _ fun s ↦ by
            field_simp [show s ^ 2 + y ^ 2 ≠ 0 by positivity]; ring),
        integral_sub (integrable_const _) (hint_div.const_mul _), integral_const, probReal_univ,
        one_smul, integral_const_mul,
        show (cauchyTransform ν ((y : ℂ) * I)).im = -∫ s : ℝ, y / (s ^ 2 + y ^ 2) ∂ν from by
          simpa using im_cauchyTransform (μ := ν) ((y : ℂ) * I),
        show y * -∫ s : ℝ, y / (s ^ 2 + y ^ 2) ∂ν = -∫ s : ℝ, y ^ 2 / (s ^ 2 + y ^ 2) ∂ν from by
          rw [mul_neg, ← integral_const_mul]; congr 2; ext s; ring]
      ring
    have hGim_uv : (cauchyTransform ν ((y : ℂ) * I)).im = -v / (u ^ 2 + v ^ 2) := by
      rw [show cauchyTransform ν ((y : ℂ) * I) = (recipCauchyTransform ν ((y : ℂ) * I))⁻¹ from by
        rw [recipCauchyTransform_def, inv_inv], Complex.inv_im, Complex.normSq_apply]
      dsimp [u, v]; ring
    rw [hint_lhs, hGim_uv]
    have hden : 0 < u ^ 2 + v ^ 2 := by positivity
    rw [show y ^ 2 * (1 + y * (-v / (u ^ 2 + v ^ 2))) =
        (y ^ 2 / (u ^ 2 + v ^ 2)) * u ^ 2 + (y / v) * (v ^ 2 / (u ^ 2 + v ^ 2)) * (y * (v - y)) by
      field_simp [hden.ne', hv0.ne']; ring]
    refine (add_le_add
      (mul_le_mul (by rw [div_le_one hden]; nlinarith [sq_nonneg u, hv_ge])
        (sq_abs u ▸ pow_le_pow_left₀ (abs_nonneg u) hu_bd 2 : u ^ 2 ≤ C ^ 2)
        (sq_nonneg u) zero_le_one)
      (mul_le_mul (mul_le_mul ((div_le_one hv0).2 hv_ge)
          (by rw [div_le_one hden]; linarith [sq_nonneg u]) (by positivity) zero_le_one) hv_bd
        (mul_nonneg hy0.le (sub_nonneg.mpr hv_ge)) (by norm_num))).trans_eq (by ring)

/-- **Variance formula in terms of the $F$-representing measure**: if `ν` is a probability
`ℝ` with finite second moment, then `Var(ν) = ρ_ν(ℝ) + ∫ s^2 dρ_ν(s)`. -/
theorem variance_eq_recipNevanlinnaMeasure {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun x : ℝ ↦ x ^ 2) ν) :
    variance id ν =
      (recipNevanlinnaMeasure ν).real Set.univ + ∫ x : ℝ, x ^ 2 ∂recipNevanlinnaMeasure ν := by
  have hρ_int_sq := (integrable_sq_iff_integrable_sq_recipNevanlinnaMeasure ν).1 hν
  have hdom : Tendsto (fun y : ℝ ↦
      ∫ s : ℝ, y ^ 2 * (1 + s ^ 2) / (s ^ 2 + y ^ 2) ∂(recipNevanlinnaMeasure ν))
      atTop (𝓝 (∫ s : ℝ, (1 + s ^ 2) ∂(recipNevanlinnaMeasure ν))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ 1 + s ^ 2)
      (Eventually.of_forall fun _ ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
      ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg s, sq_nonneg y])
      ((integrable_const (1 : ℝ)).add hρ_int_sq) (ae_of_all _ fun s ↦ ?_)
    have hinv : Tendsto (fun y : ℝ ↦ (1 : ℝ) + s ^ 2 / y ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
    have hq : Tendsto (fun y : ℝ ↦ (1 + s ^ 2) * (1 + s ^ 2 / y ^ 2)⁻¹)
        atTop (𝓝 ((1 + s ^ 2) * 1⁻¹)) :=
      (tendsto_const_nhds (x := 1 + s ^ 2)).mul (hinv.inv₀ one_ne_zero)
    rw [inv_one, mul_one] at hq
    exact hq.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ by
      rw [← div_eq_mul_inv]; field_simp [hy.ne']; ring)
  have hlim' : Tendsto (fun y : ℝ ↦
      ∫ s : ℝ, y ^ 2 * (1 + s ^ 2) / (s ^ 2 + y ^ 2) ∂(recipNevanlinnaMeasure ν))
      atTop (𝓝 (variance id ν)) :=
    (tendsto_mul_im_recipCauchyTransform_sub_of_integrable_sq ν hν).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ mul_im_recipCauchyTransform_sub_eq ν hy)
  rw [tendsto_nhds_unique hlim' hdom, integral_add (integrable_const 1) hρ_int_sq,
    integral_const, smul_eq_mul, mul_one]

private lemma mul_im_recipCauchyTransform_sub_eq_freeLevy {μ : Measure ℝ} (hμ : IsFreeInfDiv μ)
    {y : ℝ} (hy : 0 < y) :
    y * ((recipCauchyTransform μ ((y : ℂ) * I)).im - y) =
      ∫ s : ℝ, y * (recipCauchyTransform μ ((y : ℂ) * I)).im /
        Complex.normSq (recipCauchyTransform μ ((y : ℂ) * I) - (s : ℂ)) * (1 + s ^ 2)
        ∂(freeLevyMeasure μ) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let w := recipCauchyTransform μ ((y : ℂ) * I)
  have hw_uhp : w ∈ UpperHalfPlane.upperHalfPlaneSet :=
    hy.trans_le (im_recipCauchyTransform_mul_I_ge hy)
  have hsub := recipCauchyTransform_add_freePhi_of_isFreeInfDiv hμ
    (z := (y : ℂ) * I) (by simpa using hy)
  have hw_eq : w - (y : ℂ) * I =
      -(freeDrift μ : ℂ) + ∫ s, TauCeti.nevanlinnaKernel w s ∂(freeLevyMeasure μ) := by
    have h1 : w + freePhi μ w = (y : ℂ) * I := hsub
    rw [freePhi_def] at h1
    have hneg : ∫ s, (1 + (s : ℂ) * w) / (w - (s : ℂ)) ∂(freeLevyMeasure μ) =
        -∫ s, TauCeti.nevanlinnaKernel w s ∂(freeLevyMeasure μ) := by
      rw [← integral_neg]; congr 1; ext s
      rw [TauCeti.nevanlinnaKernel_def, ← div_neg, neg_sub]
    rw [hneg] at h1; linear_combination h1
  have him := congrArg Complex.im hw_eq
  have hswap : (∫ s, TauCeti.nevanlinnaKernel w s ∂(freeLevyMeasure μ)).im =
      ∫ s, (TauCeti.nevanlinnaKernel w s).im ∂(freeLevyMeasure μ) := by
    simpa using (Complex.imCLM.integral_comp_comm
      (TauCeti.integrable_nevanlinnaKernel hw_uhp (freeLevyMeasure μ))).symm
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.add_im, Complex.neg_im,
    neg_zero, zero_add] at him
  rw [hswap] at him
  rw [show (recipCauchyTransform μ ((y : ℂ) * I)).im - y = w.im - y from rfl, him,
    ← integral_const_mul]
  congr 1; ext s
  rw [TauCeti.nevanlinnaKernel_im,
    show Complex.normSq ((s : ℂ) - w) = Complex.normSq (w - (s : ℂ)) from by
      rw [← Complex.normSq_neg, neg_sub]]
  ring

private lemma integrable_freeLevy_kernel_im {μ : Measure ℝ} (hμ : IsFreeInfDiv μ)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun s : ℝ ↦
      y * (recipCauchyTransform μ ((y : ℂ) * I)).im /
        Complex.normSq (recipCauchyTransform μ ((y : ℂ) * I) - (s : ℂ)) * (1 + s ^ 2))
      (freeLevyMeasure μ) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hw_uhp : recipCauchyTransform μ ((y : ℂ) * I) ∈ UpperHalfPlane.upperHalfPlaneSet :=
    hy.trans_le (im_recipCauchyTransform_mul_I_ge hy)
  refine ((TauCeti.integrable_nevanlinnaKernel hw_uhp (freeLevyMeasure μ)).im.const_mul y).congr
    (ae_of_all _ fun s ↦ ?_)
  change y * (TauCeti.nevanlinnaKernel (recipCauchyTransform μ ((y : ℂ) * I)) s).im = _
  rw [TauCeti.nevanlinnaKernel_im,
    show Complex.normSq ((s : ℂ) - recipCauchyTransform μ ((y : ℂ) * I)) =
      Complex.normSq (recipCauchyTransform μ ((y : ℂ) * I) - (s : ℂ)) from by
      rw [← Complex.normSq_neg, neg_sub]]
  ring

private lemma tendsto_mul_im_div_normSq (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    Tendsto (fun y : ℝ ↦ y * (recipCauchyTransform μ ((y : ℂ) * I)).im /
        Complex.normSq (recipCauchyTransform μ ((y : ℂ) * I) - (s : ℂ))) atTop (𝓝 1) := by
  have hratio : Tendsto (fun y : ℝ ↦ recipCauchyTransform μ ((y : ℂ) * I) / ((y : ℂ) * I))
      atTop (𝓝 1) := tendsto_recipCauchyTransform_div_mul_I
  have h_im_div : Tendsto (fun y : ℝ ↦ (recipCauchyTransform μ ((y : ℂ) * I)).im / y)
      atTop (𝓝 1) := by
    refine (Complex.continuous_re.continuousAt.tendsto.comp hratio).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
    dsimp only [Function.comp_def]
    rw [Complex.div_re, Complex.normSq_apply]; simp; field_simp [hy.ne']
  have h_den : Tendsto (fun y : ℝ ↦
      ‖(recipCauchyTransform μ ((y : ℂ) * I) - (s : ℂ)) / ((y : ℂ) * I)‖ ^ 2) atTop (𝓝 1) := by
    have hs0 : Tendsto (fun y : ℝ ↦ (s : ℂ) / ((y : ℂ) * I)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine ((tendsto_const_nhds (x := |s|)).div_atTop tendsto_id).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
    have hsub_div : Tendsto (fun y : ℝ ↦
        (recipCauchyTransform μ ((y : ℂ) * I) - (s : ℂ)) / ((y : ℂ) * I)) atTop (𝓝 1) := by
      simpa [sub_div] using hratio.sub hs0
    simpa using (hsub_div.norm).pow 2
  have h1 : Tendsto (fun y : ℝ ↦ ((recipCauchyTransform μ ((y : ℂ) * I)).im / y) /
      ‖(recipCauchyTransform μ ((y : ℂ) * I) - (s : ℂ)) / ((y : ℂ) * I)‖ ^ 2) atTop (𝓝 1) :=
    ((h_im_div.mul (h_den.inv₀ one_ne_zero)).congr (fun _ ↦ (div_eq_mul_inv _ _).symm)).trans_eq
      (by simp)
  refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
  dsimp only
  rw [norm_div, div_pow, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hy, Complex.norm_I, mul_one]
  field_simp [hy.ne']

/-- **Second-moment equivalence (`TFAE`)** for `⊞`-infinitely divisible laws: `m_2(μ) < ∞`,
`m_2(σ_μ) < ∞`, and `m_2(ρ_μ) < ∞` are equivalent. -/
theorem integrable_sq_tfae_of_isFreeInfDiv {μ : Measure ℝ} (hμ : IsFreeInfDiv μ) :
    List.TFAE
      [Integrable (fun x : ℝ ↦ x ^ 2) μ,
       Integrable (fun x : ℝ ↦ x ^ 2) (freeLevyMeasure μ),
       Integrable (fun x : ℝ ↦ x ^ 2) (recipNevanlinnaMeasure μ)] := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  tfae_have 1 ↔ 3 := integrable_sq_iff_integrable_sq_recipNevanlinnaMeasure μ
  tfae_have 3 → 2 := fun hρ ↦ by
    have hlim := tendsto_mul_im_recipCauchyTransform_sub_of_integrable_sq μ
      ((integrable_sq_iff_integrable_sq_recipNevanlinnaMeasure μ).2 hρ)
    let g : ℕ → ℝ → ℝ≥0∞ := fun n s ↦
      ENNReal.ofReal (((n : ℝ) + 1) * (recipCauchyTransform μ ((((n : ℝ) + 1 : ℝ) : ℂ) * I)).im /
        Complex.normSq (recipCauchyTransform μ ((((n : ℝ) + 1 : ℝ) : ℂ) * I) - (s : ℂ)) *
        (1 + s ^ 2))
    have hpt : ∀ s : ℝ, Tendsto (fun n : ℕ ↦ g n s) atTop (𝓝 (ENNReal.ofReal (1 + s ^ 2))) :=
      fun s ↦ ENNReal.tendsto_ofReal <| by
        simpa [Function.comp_def] using ((tendsto_mul_im_div_normSq μ s).mul_const (1 + s ^ 2)).comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hliminf : ∫⁻ s, ENNReal.ofReal (1 + s ^ 2) ∂(freeLevyMeasure μ) ≤
        ENNReal.ofReal (variance id μ) := by
      refine (lintegral_mono_ae (ae_of_all _ fun s ↦ (hpt s).liminf_eq.symm.le)).trans
        ((lintegral_liminf_le' fun n : ℕ ↦ ((integrable_freeLevy_kernel_im hμ
          (by positivity : (0 : ℝ) < (n : ℝ) + 1)).aestronglyMeasurable.aemeasurable
          ).ennreal_ofReal).trans
          ?_)
      refine (Tendsto.liminf_eq ((ENNReal.tendsto_ofReal (hlim.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
          (tendsto_const_nhds (x := (1 : ℝ)))))).congr fun n ↦ ?_)).le
      have hnn : 0 ≤ᵐ[freeLevyMeasure μ] fun s : ℝ ↦
          ((n : ℝ) + 1) * (recipCauchyTransform μ ((((n : ℝ) + 1 : ℝ) : ℂ) * I)).im /
            Complex.normSq (recipCauchyTransform μ ((((n : ℝ) + 1 : ℝ) : ℂ) * I) - (s : ℂ)) *
            (1 + s ^ 2) := ae_of_all _ fun s ↦ by
        have hw_pos := (by positivity : (0 : ℝ) < (n : ℝ) + 1).trans_le
          (im_recipCauchyTransform_mul_I_ge (μ := μ) (by positivity))
        exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) hw_pos.le)
          (Complex.normSq_nonneg _)) (by positivity)
      dsimp only [Function.comp_def]
      rw [mul_im_recipCauchyTransform_sub_eq_freeLevy hμ (by positivity : (0 : ℝ) < (n : ℝ) + 1),
        ofReal_integral_eq_lintegral_ofReal
          (integrable_freeLevy_kernel_im hμ (by positivity : (0 : ℝ) < (n : ℝ) + 1)) hnn]
    have h1s : Integrable (fun s : ℝ ↦ 1 + s ^ 2) (freeLevyMeasure μ) := by
      refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, show ∫⁻ s, ‖1 + s ^ 2‖ₑ ∂(freeLevyMeasure μ) =
        ∫⁻ s, ENNReal.ofReal (1 + s ^ 2) ∂(freeLevyMeasure μ) from by
        congr 1; ext s; rw [Real.eNorm_of_nonneg (by positivity)]]
      exact hliminf.trans_lt ENNReal.ofReal_lt_top
    exact (h1s.sub (integrable_const (1 : ℝ))).congr (ae_of_all _ fun s ↦ by simp)
  tfae_have 2 → 3 := fun hσ ↦ by
    have hρ_1s : Integrable (fun s : ℝ ↦ 1 + s ^ 2) (recipNevanlinnaMeasure μ) := by
      refine integrable_of_bound_mul_div_sq_add (recipNevanlinnaMeasure μ) (by fun_prop)
        (fun s ↦ by positivity) (C := ∫ s : ℝ, (1 + s ^ 2) ∂(freeLevyMeasure μ))
        (fun n ↦ integrable_mul_div_sq_add _ (by positivity)) (fun n ↦ ?_)
      rw [← mul_im_recipCauchyTransform_sub_eq μ (by positivity),
        mul_im_recipCauchyTransform_sub_eq_freeLevy hμ (by positivity)]
      refine integral_mono (integrable_freeLevy_kernel_im hμ (by positivity))
        ((integrable_const (1 : ℝ)).add hσ) fun s ↦ ?_
      simpa using mul_le_mul_of_nonneg_right
        (mul_im_div_normSq_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1) s)
        (by positivity : 0 ≤ 1 + s ^ 2)
    exact (hρ_1s.sub (integrable_const (1 : ℝ))).congr (ae_of_all _ fun s ↦ by simp)
  tfae_finish

/-- **Mean formula for `⊞`-infinitely divisible laws with finite second moment**:
`∫ x dμ(x) = freeDrift μ + ∫ s dσ_μ(s)`. -/
theorem integral_id_of_isFreeInfDiv {μ : Measure ℝ} (hμ : IsFreeInfDiv μ)
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    ∫ x : ℝ, x ∂μ = freeDrift μ + ∫ x : ℝ, x ∂freeLevyMeasure μ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hσ2 : Integrable (fun s : ℝ ↦ s ^ 2) (freeLevyMeasure μ) :=
    ((integrable_sq_tfae_of_isFreeInfDiv hμ).out 1 2).mp h2
  have hσ1 : Integrable (fun s : ℝ ↦ s) (freeLevyMeasure μ) :=
    ((memLp_two_iff_integrable_sq (by fun_prop)).2 hσ2).integrable one_le_two
  have hlim1 := tendsto_recipCauchyTransform_sub_mul_I_of_integrable_sq μ h2
  have hlim_int : Tendsto (fun y : ℝ ↦
      ∫ s : ℝ, (1 + (s : ℂ) * recipCauchyTransform μ ((y : ℂ) * I)) /
        (recipCauchyTransform μ ((y : ℂ) * I) - (s : ℂ)) ∂(freeLevyMeasure μ))
      atTop (𝓝 (∫ s : ℝ, (s : ℂ) ∂(freeLevyMeasure μ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ |s| + (1 + s ^ 2))
      (Eventually.of_forall fun _ ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
      ((eventually_ge_atTop (1 : ℝ)).mono fun y hy ↦ ae_of_all _ fun s ↦ ?_)
      (hσ1.abs.add ((integrable_const (1 : ℝ)).add hσ2)) (ae_of_all _ fun s ↦ ?_)
    · have hw1 : 1 ≤ ‖recipCauchyTransform μ ((y : ℂ) * I) - (s : ℂ)‖ :=
        hy.trans ((im_recipCauchyTransform_mul_I_ge (μ := μ) (zero_lt_one.trans_le hy)).trans (by
          simpa [abs_of_pos ((zero_lt_one.trans_le hy).trans_le
            (im_recipCauchyTransform_mul_I_ge (μ := μ) (zero_lt_one.trans_le hy)))] using
            Complex.abs_im_le_norm (recipCauchyTransform μ ((y : ℂ) * I) - (s : ℂ))))
      have hws0 : recipCauchyTransform μ ((y : ℂ) * I) - (s : ℂ) ≠ 0 :=
        norm_pos_iff.mp (zero_lt_one.trans_le hw1)
      rw [show (1 + (s : ℂ) * recipCauchyTransform μ ((y : ℂ) * I)) /
          (recipCauchyTransform μ ((y : ℂ) * I) - (s : ℂ)) =
          (s : ℂ) + (1 + (s : ℂ) ^ 2) / (recipCauchyTransform μ ((y : ℂ) * I) - (s : ℂ)) by
        field_simp [hws0]; ring]
      refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
      rw [norm_div, div_le_iff₀ (zero_lt_one.trans_le hw1)]
      have hnorm_num : ‖(1 : ℂ) + (s : ℂ) ^ 2‖ ≤ 1 + s ^ 2 :=
        (norm_add_le (1 : ℂ) ((s : ℂ) ^ 2)).trans (by simp)
      nlinarith [show 0 ≤ 1 + s ^ 2 by positivity]
    · have hnorm_top : Tendsto (fun y : ℝ ↦ ‖recipCauchyTransform μ ((y : ℂ) * I) - (s : ℂ)‖)
          atTop atTop :=
        tendsto_atTop_mono' atTop ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦
          (im_recipCauchyTransform_mul_I_ge (μ := μ) hy).trans (by
            simpa [abs_of_pos (hy.trans_le (im_recipCauchyTransform_mul_I_ge (μ := μ) hy))] using
              Complex.abs_im_le_norm (recipCauchyTransform μ ((y : ℂ) * I) - (s : ℂ)))) tendsto_id
      have hdiv0 : Tendsto (fun y : ℝ ↦
          (1 + (s : ℂ) ^ 2) / (recipCauchyTransform μ ((y : ℂ) * I) - (s : ℂ))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [norm_div, div_eq_mul_inv]
        simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hnorm_top)
      refine (by simpa using (tendsto_const_nhds (x := (s : ℂ))).add hdiv0 :
        Tendsto (fun y : ℝ ↦ (s : ℂ) + (1 + (s : ℂ) ^ 2) /
          (recipCauchyTransform μ ((y : ℂ) * I) - (s : ℂ))) atTop (𝓝 (s : ℂ))).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
      have hw_im := im_recipCauchyTransform_mul_I_ge (μ := μ) hy
      have hws0 : recipCauchyTransform μ ((y : ℂ) * I) - (s : ℂ) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp at this; linarith
      field_simp [hws0]; ring
  have hlim2 : Tendsto (fun y : ℝ ↦ recipCauchyTransform μ ((y : ℂ) * I) - (y : ℂ) * I)
      atTop (𝓝 (-((freeDrift μ + ∫ s : ℝ, s ∂freeLevyMeasure μ : ℝ) : ℂ))) := by
    have hphi_lim := ((tendsto_const_nhds (x := (freeDrift μ : ℂ))).add hlim_int).neg
    rw [show ∫ s : ℝ, (s : ℂ) ∂(freeLevyMeasure μ) =
        ((∫ s : ℝ, s ∂freeLevyMeasure μ : ℝ) : ℂ) from integral_complex_ofReal] at hphi_lim
    push_cast; refine hphi_lim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
    have hsub := recipCauchyTransform_add_freePhi_of_isFreeInfDiv hμ
      (z := (y : ℂ) * I) (by simpa using hy)
    rw [freePhi_def] at hsub; linear_combination -hsub
  exact Complex.ofReal_injective (neg_inj.mp (tendsto_nhds_unique hlim1 hlim2))

/-- **Variance formula for `⊞`-infinitely divisible laws with finite second moment**:
`Var(μ) = σ_μ(ℝ) + ∫ s^2 dσ_μ(s)`. -/
theorem variance_of_isFreeInfDiv {μ : Measure ℝ} (hμ : IsFreeInfDiv μ)
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    variance id μ = (freeLevyMeasure μ).real Set.univ + ∫ x : ℝ, x ^ 2 ∂freeLevyMeasure μ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hσ2 : Integrable (fun s : ℝ ↦ s ^ 2) (freeLevyMeasure μ) :=
    ((integrable_sq_tfae_of_isFreeInfDiv hμ).out 1 2).mp h2
  have hlim1 := tendsto_mul_im_recipCauchyTransform_sub_of_integrable_sq μ h2
  have hlim2 : Tendsto (fun y : ℝ ↦ y * ((recipCauchyTransform μ ((y : ℂ) * I)).im - y))
      atTop (𝓝 (∫ s : ℝ, (1 + s ^ 2) ∂(freeLevyMeasure μ))) := by
    have hdom : Tendsto (fun y : ℝ ↦
        ∫ s : ℝ, y * (recipCauchyTransform μ ((y : ℂ) * I)).im /
          Complex.normSq (recipCauchyTransform μ ((y : ℂ) * I) - (s : ℂ)) * (1 + s ^ 2)
          ∂(freeLevyMeasure μ)) atTop (𝓝 (∫ s : ℝ, (1 + s ^ 2) ∂(freeLevyMeasure μ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ 1 + s ^ 2)
        (Eventually.of_forall fun y ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
        ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ae_of_all _ fun s ↦ ?_)
        ((integrable_const (1 : ℝ)).add hσ2) (ae_of_all _ fun s ↦ ?_)
      · have hw_pos : 0 < (recipCauchyTransform μ ((y : ℂ) * I)).im :=
          hy.trans_le (im_recipCauchyTransform_mul_I_ge hy)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg hy.le hw_pos.le)
          (Complex.normSq_nonneg _)) (by positivity))]
        simpa using mul_le_mul_of_nonneg_right (mul_im_div_normSq_le_one hy s)
          (by positivity : 0 ≤ 1 + s ^ 2)
      · simpa using (tendsto_mul_im_div_normSq μ s).mul_const (1 + s ^ 2)
    exact hdom.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦
      (mul_im_recipCauchyTransform_sub_eq_freeLevy hμ hy).symm)
  rw [tendsto_nhds_unique hlim1 hlim2, integral_add (integrable_const 1) hσ2,
    integral_const, smul_eq_mul, mul_one]

private lemma freeLevyKhintchine_freeAddConv {μ₁ μ₂ : Measure ℝ}
    (h₁ : IsFreeInfDiv μ₁) (h₂ : IsFreeInfDiv μ₂) :
    ∃ β > 0, ∀ z ∈ uhpTruncCone 1 β,
      voiculescuTransform (freeAddConv μ₁ μ₂) z =
        ((freeDrift μ₁ + freeDrift μ₂ : ℝ) : ℂ) +
          ∫ s, (1 + (s : ℂ) * z) / (z - (s : ℂ)) ∂(freeLevyMeasure μ₁ + freeLevyMeasure μ₂) := by
  have : IsProbabilityMeasure μ₁ := h₁.isProbabilityMeasure
  have : IsProbabilityMeasure μ₂ := h₂.isProbabilityMeasure
  obtain ⟨β₁, _, hrep₁⟩ := voiculescuTransform_eq_freeLevyKhintchine h₁ one_pos
  obtain ⟨β₂, _, hrep₂⟩ := voiculescuTransform_eq_freeLevyKhintchine h₂ one_pos
  obtain ⟨β₃, hβ₃, hadd⟩ := voiculescuTransform_freeAddConv μ₁ μ₂ one_pos
  let β := max (max β₁ β₂) β₃
  have hβ : 0 < β := lt_of_lt_of_le hβ₃ (le_max_right _ _)
  refine ⟨β, hβ, fun z hz ↦ ?_⟩
  have hzm := uhpTruncCone_subset_upperHalfPlaneSet hβ.le hz
  rw [hadd z (uhpTruncCone_mono le_rfl (le_max_right _ _) hβ.le hz),
    hrep₁ z (uhpTruncCone_mono le_rfl ((le_max_left _ _).trans (le_max_left _ _)) hβ.le hz),
    hrep₂ z (uhpTruncCone_mono le_rfl ((le_max_right _ _).trans (le_max_left _ _)) hβ.le hz),
    integral_add_measure (integrable_nevanlinnaKernel_sub hzm (freeLevyMeasure μ₁))
      (integrable_nevanlinnaKernel_sub hzm (freeLevyMeasure μ₂))]
  push_cast; ring

/-- Free additive convolution preserves `⊞`-infinite divisibility. -/
theorem isFreeInfDiv_freeAddConv {μ₁ μ₂ : Measure ℝ}
    (h₁ : IsFreeInfDiv μ₁) (h₂ : IsFreeInfDiv μ₂) :
    IsFreeInfDiv (freeAddConv μ₁ μ₂) := by
  have := h₁.isProbabilityMeasure; have := h₂.isProbabilityMeasure
  obtain ⟨β, hβ, hrep⟩ := freeLevyKhintchine_freeAddConv h₁ h₂
  exact (isFreeInfDiv_iff_exists_freeLevyKhintchine _).mpr
    ⟨freeDrift μ₁ + freeDrift μ₂, freeLevyMeasure μ₁ + freeLevyMeasure μ₂,
      inferInstance, 1, one_pos, β, hβ, hrep⟩

/-- Additivity of the free drift under free additive convolution:
`freeDrift (μ₁ ⊞ μ₂) = freeDrift μ₁ + freeDrift μ₂`. -/
theorem freeDrift_freeAddConv {μ₁ μ₂ : Measure ℝ}
    (h₁ : IsFreeInfDiv μ₁) (h₂ : IsFreeInfDiv μ₂) :
    freeDrift (freeAddConv μ₁ μ₂) = freeDrift μ₁ + freeDrift μ₂ := by
  have := h₁.isProbabilityMeasure; have := h₂.isProbabilityMeasure
  obtain ⟨β, hβ, hrep⟩ := freeLevyKhintchine_freeAddConv h₁ h₂
  exact (eq_freeDrift_and_freeLevyMeasure_of_voiculescuTransform_eq one_pos hβ hrep).1.symm

/-- Additivity of the free Lévy measure under free additive convolution:
`freeLevyMeasure (μ₁ ⊞ μ₂) = freeLevyMeasure μ₁ + freeLevyMeasure μ₂`. -/
theorem freeLevyMeasure_freeAddConv {μ₁ μ₂ : Measure ℝ}
    (h₁ : IsFreeInfDiv μ₁) (h₂ : IsFreeInfDiv μ₂) :
    freeLevyMeasure (freeAddConv μ₁ μ₂) = freeLevyMeasure μ₁ + freeLevyMeasure μ₂ := by
  have := h₁.isProbabilityMeasure; have := h₂.isProbabilityMeasure
  obtain ⟨β, hβ, hrep⟩ := freeLevyKhintchine_freeAddConv h₁ h₂
  exact (eq_freeDrift_and_freeLevyMeasure_of_voiculescuTransform_eq one_pos hβ hrep).2.symm

/-- Free additive convolution powers preserve `⊞`-infinite divisibility. -/
theorem isFreeInfDiv_freeAddConvPow {μ : Measure ℝ} (hμ : IsFreeInfDiv μ) :
    ∀ n : ℕ, IsFreeInfDiv (freeAddConvPow μ n)
  | 0 => by simp [isFreeInfDiv_dirac]
  | k + 1 => by
      rw [freeAddConvPow_succ]
      exact isFreeInfDiv_freeAddConv (isFreeInfDiv_freeAddConvPow hμ k) hμ

/-- Free drift of a free additive convolution power: `γ_{μ^{⊞ n}} = n γ_μ`. -/
theorem freeDrift_freeAddConvPow {μ : Measure ℝ} (hμ : IsFreeInfDiv μ) :
    ∀ n : ℕ, freeDrift (freeAddConvPow μ n) = (n : ℝ) * freeDrift μ
  | 0 => by simp
  | k + 1 => by
      rw [freeAddConvPow_succ, freeDrift_freeAddConv (isFreeInfDiv_freeAddConvPow hμ k) hμ,
        freeDrift_freeAddConvPow hμ k]
      push_cast; ring

/-- Free Lévy measure of a free additive convolution power: `σ_{μ^{⊞ n}} = n σ_μ`. -/
theorem freeLevyMeasure_freeAddConvPow {μ : Measure ℝ} (hμ : IsFreeInfDiv μ) :
    ∀ n : ℕ, freeLevyMeasure (freeAddConvPow μ n) = n • freeLevyMeasure μ
  | 0 => by simp
  | k + 1 => by
      rw [freeAddConvPow_succ, freeLevyMeasure_freeAddConv (isFreeInfDiv_freeAddConvPow hμ k) hμ,
        freeLevyMeasure_freeAddConvPow hμ k, succ_nsmul]

private lemma freeLevyKhintchine_map_mul {μ : Measure ℝ} (hμ : IsFreeInfDiv μ)
    {c : ℝ} (hc : 0 < c) :
    let Dσ := Measure.map (fun x : ℝ ↦ c * x) (freeLevyMeasure μ)
    let σ' := Dσ.withDensity (fun s : ℝ ↦ ENNReal.ofReal ((c ^ 2 + s ^ 2) / (1 + s ^ 2)))
    IsProbabilityMeasure (μ.map (fun x : ℝ ↦ c * x)) ∧ IsFiniteMeasure σ' ∧
      ∃ β > 0, ∀ z ∈ uhpTruncCone 1 β,
        voiculescuTransform (μ.map (fun x : ℝ ↦ c * x)) z =
          ((c * freeDrift μ + (1 - c ^ 2) * ∫ s : ℝ, s / (1 + s ^ 2) ∂Dσ : ℝ) : ℂ) +
            ∫ s, (1 + (s : ℂ) * z) / (z - (s : ℂ)) ∂σ' := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const_mul c
  have hprob_map : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ c * x)) :=
    ⟨by rw [Measure.map_apply hm .univ]; simp⟩
  let Dσ : Measure ℝ := Measure.map (fun x : ℝ ↦ c * x) (freeLevyMeasure μ)
  let w : ℝ → ℝ := fun s ↦ (c ^ 2 + s ^ 2) / (1 + s ^ 2)
  let σ' : Measure ℝ := Dσ.withDensity (fun s : ℝ ↦ ENNReal.ofReal (w s))
  have hw_nn : ∀ s : ℝ, 0 ≤ w s := fun s ↦ by dsimp [w]; positivity
  have hw_le : ∀ s : ℝ, w s ≤ max (c ^ 2) 1 := fun s ↦ by
    dsimp [w]; rw [div_le_iff₀ (by positivity)]
    have := le_mul_of_one_le_left (sq_nonneg s) (le_max_right (c ^ 2) 1)
    linarith [le_max_left (c ^ 2) 1]
  have hσ'_fin : IsFiniteMeasure σ' := ⟨by
    dsimp only [σ']; rw [withDensity_apply _ .univ]
    calc ∫⁻ s in Set.univ, ENNReal.ofReal (w s) ∂Dσ
        ≤ ∫⁻ _ in Set.univ, ENNReal.ofReal (max (c ^ 2) 1) ∂Dσ :=
          setLIntegral_mono_ae (by fun_prop)
            (ae_of_all _ fun s _ ↦ ENNReal.ofReal_le_ofReal (hw_le s))
      _ = ENNReal.ofReal (max (c ^ 2) 1) * Dσ Set.univ := by simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top Dσ Set.univ)⟩
  obtain ⟨β₁, hβ₁, hmap⟩ := voiculescuTransform_map_mul_pos μ hc one_pos
  obtain ⟨β₂, _, hphi⟩ := voiculescuTransform_eq_freeLevyKhintchine hμ one_pos
  let β := max β₁ (c * β₂); have hβ : 0 < β := lt_of_lt_of_le hβ₁ (le_max_left _ _)
  refine ⟨hprob_map, hσ'_fin, β, hβ, fun z hz ↦ ?_⟩
  have hzm := uhpTruncCone_subset_upperHalfPlaneSet hβ.le hz
  have hzc_im : (z / (c : ℂ)).im = z.im / c := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]; ring
  have hzc_re : (z / (c : ℂ)).re = z.re / c := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]; ring
  have hzc_cone : z / c ∈ uhpTruncCone 1 β₂ := mem_uhpTruncCone_iff.mpr
    ⟨by rw [hzc_im, lt_div_iff₀ hc]
        linarith [(le_max_right β₁ (c * β₂)).trans_lt (mem_uhpTruncCone_iff.mp hz).1],
     by rw [hzc_re, hzc_im, abs_div, abs_of_pos hc, one_mul, div_lt_div_iff_of_pos_right hc]
        simpa using (mem_uhpTruncCone_iff.mp hz).2⟩
  have h1' : Integrable (fun s : ℝ ↦ ((w s : ℝ) : ℂ) * ((1 + (s : ℂ) * z) / (z - (s : ℂ)))) Dσ := by
    refine ((integrable_nevanlinnaKernel_sub hzm Dσ).norm.const_mul (max (c ^ 2) 1)).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn s)]
    exact mul_le_mul_of_nonneg_right (hw_le s) (norm_nonneg _)
  have h2_real : Integrable (fun s : ℝ ↦ s * (1 - c ^ 2) / (1 + s ^ 2)) Dσ := by
    refine Integrable.of_bound
      ((measurable_id.mul measurable_const).div (by fun_prop)).aestronglyMeasurable
      (|1 - c ^ 2| / 2) (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 1 + s ^ 2),
      div_le_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [sq_nonneg (|s| - 1), sq_abs s, abs_nonneg (1 - c ^ 2)]
  have h2 : Integrable (fun s : ℝ ↦ ((s * (1 - c ^ 2) / (1 + s ^ 2) : ℝ) : ℂ)) Dσ :=
    h2_real.ofReal (𝕜 := ℂ)
  have hsplit_fun : (fun s : ℝ ↦ ((c ^ 2 : ℝ) + (s : ℂ) * z) / (z - (s : ℂ))) =
      fun s : ℝ ↦ ((w s : ℝ) : ℂ) * ((1 + (s : ℂ) * z) / (z - (s : ℂ))) +
        ((s * (1 - c ^ 2) / (1 + s ^ 2) : ℝ) : ℂ) := by
    ext s
    have hzs : z - (s : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.im h0; simp at this; linarith [show 0 < z.im from hzm]
    have hs1 : (1 + s ^ 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + s ^ 2).ne'
    dsimp only [w]; push_cast; field_simp [hzs, hs1]; ring
  have hwd : ∫ s, (1 + (s : ℂ) * z) / (z - (s : ℂ)) ∂σ' =
      ∫ s, ((w s : ℝ) : ℂ) * ((1 + (s : ℂ) * z) / (z - (s : ℂ))) ∂Dσ := by
    dsimp only [σ']
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop : Measurable _)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1; ext s; rw [ENNReal.toReal_ofReal (hw_nn s), Complex.real_smul]
  have hsplit_int : ∫ s, ((c ^ 2 : ℝ) + (s : ℂ) * z) / (z - (s : ℂ)) ∂Dσ =
      ((1 - c ^ 2 : ℝ) : ℂ) * ((∫ s : ℝ, s / (1 + s ^ 2) ∂Dσ : ℝ) : ℂ) +
        ∫ s, (1 + (s : ℂ) * z) / (z - (s : ℂ)) ∂σ' := by
    rw [hsplit_fun, integral_add h1' h2, hwd, add_comm]; congr 1
    rw [show (∫ s : ℝ, ((s * (1 - c ^ 2) / (1 + s ^ 2) : ℝ) : ℂ) ∂Dσ) =
        ((∫ s : ℝ, s * (1 - c ^ 2) / (1 + s ^ 2) ∂Dσ : ℝ) : ℂ) from integral_complex_ofReal,
      show ∫ s : ℝ, s * (1 - c ^ 2) / (1 + s ^ 2) ∂Dσ =
        (1 - c ^ 2) * ∫ s : ℝ, s / (1 + s ^ 2) ∂Dσ by
          rw [← integral_const_mul]; congr 1; ext s; ring]
    push_cast; rfl
  rw [hmap z (uhpTruncCone_mono le_rfl (le_max_left _ _) hβ.le hz), hphi _ hzc_cone, mul_add,
    ← integral_const_mul]
  have hmap_int : ∫ t, (c : ℂ) * ((1 + (t : ℂ) * (z / (c : ℂ))) / (z / (c : ℂ) - (t : ℂ)))
      ∂(freeLevyMeasure μ) = ∫ s, ((c ^ 2 : ℝ) + (s : ℂ) * z) / (z - (s : ℂ)) ∂Dσ := by
    dsimp only [Dσ]
    rw [integral_map hm.aemeasurable (by rw [hsplit_fun]; exact (h1'.add h2).aestronglyMeasurable)]
    congr 1; ext t
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    have hzt : z - (c : ℂ) * (t : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.im h0; simp at this; linarith [show 0 < z.im from hzm]
    have hzct : z / (c : ℂ) - (t : ℂ) ≠ 0 := fun h0 ↦ hzt <| by
      have : z - (c : ℂ) * (t : ℂ) = (c : ℂ) * (z / (c : ℂ) - (t : ℂ)) := by field_simp [hc0]
      rw [h0, mul_zero] at this; exact this
    push_cast; field_simp [hc0, hzt, hzct]
  rw [hmap_int, hsplit_int]; push_cast; ring

/-- Positive dilation `x ↦ c * x` (`c > 0`) preserves `⊞`-infinite divisibility. -/
theorem isFreeInfDiv_map_mul {μ : Measure ℝ} (hμ : IsFreeInfDiv μ) {c : ℝ} (hc : 0 < c) :
    IsFreeInfDiv (μ.map (fun x : ℝ ↦ c * x)) := by
  obtain ⟨hprob, hfin, β, hβ, hrep⟩ := freeLevyKhintchine_map_mul hμ hc
  exact (isFreeInfDiv_iff_exists_freeLevyKhintchine _).mpr ⟨_, _, hfin, 1, one_pos, β, hβ, hrep⟩

/-- Free Lévy measure of a positive dilation `μ.map (c * ·)` (`c > 0`):
`σ_{D_c μ}(ds) = ((c^2 + s^2) / (1 + s^2)) d(D_c σ_μ)(s)`. -/
theorem freeLevyMeasure_map_mul {μ : Measure ℝ} (hμ : IsFreeInfDiv μ) {c : ℝ} (hc : 0 < c) :
    freeLevyMeasure (μ.map (fun x : ℝ ↦ c * x)) =
      (Measure.map (fun x : ℝ ↦ c * x) (freeLevyMeasure μ)).withDensity
        (fun s : ℝ ↦ ENNReal.ofReal ((c ^ 2 + s ^ 2) / (1 + s ^ 2))) := by
  obtain ⟨hprob, hfin, β, hβ, hrep⟩ := freeLevyKhintchine_map_mul hμ hc
  exact (eq_freeDrift_and_freeLevyMeasure_of_voiculescuTransform_eq one_pos hβ hrep).2.symm

/-- Free drift of a positive dilation `μ.map (c * ·)` (`c > 0`):
`γ_{D_c μ} = c γ_μ + (1 - c^2) ∫ s / (1 + s^2) d(D_c σ_μ)(s)`. -/
theorem freeDrift_map_mul {μ : Measure ℝ} (hμ : IsFreeInfDiv μ) {c : ℝ} (hc : 0 < c) :
    freeDrift (μ.map (fun x : ℝ ↦ c * x)) =
      c * freeDrift μ + (1 - c ^ 2) *
        ∫ s : ℝ, s / (1 + s ^ 2) ∂(Measure.map (fun x : ℝ ↦ c * x) (freeLevyMeasure μ)) := by
  obtain ⟨hprob, hfin, β, hβ, hrep⟩ := freeLevyKhintchine_map_mul hμ hc
  exact (eq_freeDrift_and_freeLevyMeasure_of_voiculescuTransform_eq one_pos hβ hrep).1.symm

end ProbabilityTheory

end
