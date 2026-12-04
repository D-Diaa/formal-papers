module

public import PaperLib.Probability.FreeConvolution.JuliaCaratheodory
public import PaperLib.Probability.FreeConvolution.NevanlinnaMeasure

/-!
# Non-Tangential Atom Limits and Angular Derivatives of Cauchy and Nevanlinna Transforms

This module develops the non-tangential atom limit formula and Proposition 2.1 / Corollary 2.3
angular-derivative criteria for Cauchy transforms `cauchyTransform ν` and Nevanlinna forms.

## Main declarations

* `ProbabilityTheory.tendsto_sub_mul_cauchyTransform_nontangential`: `(z - s) G_μ(z) → μ({s})`.
* `ProbabilityTheory.liminf_lintegral_inv_norm_sq_eq`,
  `ProbabilityTheory.tendsto_lintegral_inv_norm_sq_nontangential`.
* `ProbabilityTheory.cauchyTransform_angularDeriv_iff`,
  `ProbabilityTheory.nevanlinna_angularDeriv_iff`,
  `ProbabilityTheory.singleton_pos_iff_recipCauchyTransform`,
  `ProbabilityTheory.recipNevanlinnaMeasure_singleton_pos_iff`.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set Metric PaperLib.ProbabilityTheory
open scoped Topology ComplexConjugate ENNReal Real

namespace Complex

private lemma sub_ofReal_ne_zero_of_im_pos {z : ℂ} (hz : 0 < z.im) (α : ℝ) :
    z - (α : ℂ) ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this; linarith

private lemma abs_sub_le_mul_norm_sub_of_mem_uhpCone {α δ : ℝ} {z : ℂ}
    (hδ : 0 ≤ δ) (hz : z ∈ uhpCone α δ) (s : ℝ) :
    |α - s| ≤ (δ + 1) * ‖z - (s : ℂ)‖ := by
  have ⟨hz_im, hz_re⟩ := mem_uhpCone_iff.mp hz
  have hre : |z.re - s| ≤ ‖z - (s : ℂ)‖ := by simpa using abs_re_le_norm (z - (s : ℂ))
  have him : z.im ≤ ‖z - (s : ℂ)‖ := by
    simpa [abs_of_pos hz_im] using abs_im_le_norm (z - (s : ℂ))
  calc |α - s| = |(α - z.re) + (z.re - s)| := by ring_nf
    _ ≤ |z.re - α| + |z.re - s| := (abs_add_le _ _).trans_eq (by rw [abs_sub_comm])
    _ ≤ δ * ‖z - (s : ℂ)‖ + ‖z - (s : ℂ)‖ :=
        add_le_add (hz_re.le.trans (mul_le_mul_of_nonneg_left him hδ)) hre
    _ = (δ + 1) * ‖z - (s : ℂ)‖ := by ring

private lemma re_div_mul_I (z : ℂ) (L : ℝ) {η : ℝ} (hη : η ≠ 0) :
    ((z - (L : ℂ)) / ((η : ℂ) * I)).re = z.im / η := by
  rw [div_eq_mul_inv, mul_inv, inv_I, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.ofReal_im, sub_zero,
    ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im]
  simp [div_eq_mul_inv, hη]

private lemma tendsto_add_mul_I_uhpCone (α δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun η : ℝ ↦ (α : ℂ) + (η : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝[uhpCone α δ] (α : ℂ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    have hη : Tendsto (fun η : ℝ ↦ (η : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.add (hη.mul tendsto_const_nhds),
    eventually_nhdsWithin_of_forall fun _ hη ↦ add_mul_I_mem_uhpCone hδ hη⟩

private lemma nhdsWithin_uhpCone_neBot {α δ : ℝ} (hδ : 0 < δ) :
    (𝓝[uhpCone α δ] (α : ℂ)).NeBot := (tendsto_add_mul_I_uhpCone α δ hδ).neBot

private lemma measurable_inv_ofReal_norm_sq (z : ℂ) :
    Measurable (fun s : ℝ ↦ (ENNReal.ofReal (‖z - (s : ℂ)‖ ^ 2))⁻¹) :=
  ((continuous_const.sub Complex.continuous_ofReal).norm.pow 2).measurable.ennreal_ofReal.inv

private lemma measurable_inv_ofReal_sub_sq (α : ℝ) :
    Measurable (fun s : ℝ ↦ (ENNReal.ofReal ((α - s) ^ 2))⁻¹) :=
  ((continuous_const.sub continuous_id).pow 2).measurable.ennreal_ofReal.inv

private lemma tendsto_inv_ofReal_norm_sq {α s : ℝ} {l : Filter ℂ} (hl : l ≤ 𝓝 (α : ℂ)) :
    Tendsto (fun z : ℂ ↦ (ENNReal.ofReal (‖z - (s : ℂ)‖ ^ 2))⁻¹) l
      (𝓝 ((ENNReal.ofReal ((α - s) ^ 2))⁻¹)) := by
  have h1 : Tendsto (fun z : ℂ ↦ ‖z - (s : ℂ)‖ ^ 2) l (𝓝 ((α - s) ^ 2)) := by
    refine ((((continuousAt_id (x := (α : ℂ))).sub
      (continuousAt_const (y := (s : ℂ)))).norm.tendsto.mono_left hl).pow 2).trans_eq ?_
    change 𝓝 (‖(α : ℂ) - (s : ℂ)‖ ^ 2) = 𝓝 ((α - s) ^ 2)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact (continuous_inv.tendsto _).comp ((ENNReal.continuous_ofReal.tendsto _).comp h1)

private lemma lintegral_inv_norm_sq_le_liminf (ν : Measure ℝ) (α : ℝ) {l : Filter ℂ}
    [l.NeBot] [l.IsCountablyGenerated] (hl : l ≤ 𝓝 (α : ℂ)) :
    ∫⁻ s : ℝ, (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν ≤
      Filter.liminf (fun z : ℂ ↦ ∫⁻ s : ℝ, (ENNReal.ofReal (‖z - (s : ℂ)‖ ^ 2))⁻¹ ∂ν) l := by
  have hlim (s : ℝ) : Filter.liminf (fun z : ℂ ↦ (ENNReal.ofReal (‖z - (s : ℂ)‖ ^ 2))⁻¹) l =
      (ENNReal.ofReal ((α - s) ^ 2))⁻¹ := (tendsto_inv_ofReal_norm_sq hl).liminf_eq
  simp_rw [← hlim]
  exact lintegral_liminf_le measurable_inv_ofReal_norm_sq

private lemma lintegral_inv_norm_sq_liminf_and_nontangential (ν : Measure ℝ) (α : ℝ) :
    Filter.liminf (fun z : ℂ ↦ ∫⁻ s : ℝ, (ENNReal.ofReal (‖z - (s : ℂ)‖ ^ 2))⁻¹ ∂ν)
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] (α : ℂ)) =
      ∫⁻ s : ℝ, (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν ∧
    Tendsto (fun z : ℂ ↦ ∫⁻ s : ℝ, (ENNReal.ofReal (‖z - (s : ℂ)‖ ^ 2))⁻¹ ∂ν)
      (uhpNontangentialFilter α) (𝓝 (∫⁻ s : ℝ, (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν)) := by
  let J : ℂ → ℝ≥0∞ := fun z ↦ ∫⁻ s : ℝ, (ENNReal.ofReal (‖z - (s : ℂ)‖ ^ 2))⁻¹ ∂ν
  let c : ℝ≥0∞ := ∫⁻ s : ℝ, (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν
  have hneBot : (𝓝[UpperHalfPlane.upperHalfPlaneSet] (α : ℂ)).NeBot :=
    (uhpNontangentialFilter α).neBot_of_le
      (uhpNontangentialFilter_le_nhdsWithin_upperHalfPlaneSet α)
  have hlo := lintegral_inv_norm_sq_le_liminf ν α
    (nhdsWithin_le_nhds (s := UpperHalfPlane.upperHalfPlaneSet))
  have hhi : Filter.liminf J (𝓝[UpperHalfPlane.upperHalfPlaneSet] (α : ℂ)) ≤ c := by
    refine liminf_le_of_frequently_le ?_ (by isBoundedDefault)
    have hvert : Tendsto (fun η : ℝ ↦ (α : ℂ) + (η : ℂ) * I) (𝓝[>] (0 : ℝ))
        (𝓝[UpperHalfPlane.upperHalfPlaneSet] (α : ℂ)) :=
      (tendsto_add_mul_I_uhpCone α 1 one_pos).mono_right
        (nhdsWithin_mono _ (uhpCone_subset_upperHalfPlaneSet α 1))
    rw [frequently_iff]; intro U hU
    obtain ⟨η, hηU, -⟩ := ((hvert.eventually hU).and eventually_mem_nhdsWithin).exists
    refine ⟨(α : ℂ) + (η : ℂ) * I, hηU, lintegral_mono fun s ↦
      ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal ?_)⟩
    have hnorm : ‖((α : ℂ) + (η : ℂ) * I) - (s : ℂ)‖ ^ 2 = (α - s) ^ 2 + η ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [Complex.sub_re, Complex.sub_im]; ring
    rw [hnorm]; linarith [sq_nonneg η]
  refine ⟨le_antisymm hhi hlo, tendsto_uhpNontangentialFilter_iff.mpr fun δ hδ ↦ ?_⟩
  have := nhdsWithin_uhpCone_neBot (α := α) hδ
  by_cases hc : c = ⊤
  · have htop : Filter.liminf J (𝓝[uhpCone α δ] (α : ℂ)) = ⊤ :=
      top_le_iff.mp (hc ▸ lintegral_inv_norm_sq_le_liminf ν α nhdsWithin_le_nhds)
    change Tendsto J (𝓝[uhpCone α δ] (α : ℂ)) (𝓝 c); rw [hc]
    exact tendsto_order.mpr ⟨fun b hb ↦ eventually_lt_of_lt_liminf (by rwa [htop]),
      fun _ hb ↦ absurd hb not_top_lt⟩
  · have hα : ν {α} = 0 := by
      by_contra hne
      exact hc (top_le_iff.mp <| calc
        ⊤ = (ENNReal.ofReal ((α - α) ^ 2))⁻¹ * ν {α} := by simp [ENNReal.top_mul hne]
        _ = ∫⁻ s in ({α} : Set ℝ), (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν :=
            (lintegral_singleton (fun s : ℝ ↦ (ENNReal.ofReal ((α - s) ^ 2))⁻¹) α).symm
        _ ≤ c := setLIntegral_le_lintegral _ _)
    have hae : ∀ᵐ s : ℝ ∂ν, s ≠ α := mem_ae_iff.mpr (by rw [Set.compl_ofPred]; simpa using hα)
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun s ↦ ENNReal.ofReal ((δ + 1) ^ 2) * (ENNReal.ofReal ((α - s) ^ 2))⁻¹)
      (Eventually.of_forall measurable_inv_ofReal_norm_sq) ?_ ?_
      (hae.mono fun s _ ↦ tendsto_inv_ofReal_norm_sq (nhdsWithin_le_nhds (s := uhpCone α δ)))
    · filter_upwards [eventually_mem_nhdsWithin] with z hz
      have ⟨hz_im, _⟩ := mem_uhpCone_iff.mp hz
      have htri := abs_sub_le_mul_norm_sub_of_mem_uhpCone hδ.le hz
      filter_upwards [hae] with s (hs : s ≠ α)
      have hsq : (α - s) ^ 2 ≤ (δ + 1) ^ 2 * ‖z - (s : ℂ)‖ ^ 2 := by
        simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (htri s) 2
      have hpos_s : 0 < (α - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hs))
      have hpos_z : 0 < ‖z - (s : ℂ)‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ofReal_ne_zero_of_im_pos hz_im s))
      rw [← ENNReal.ofReal_inv_of_pos hpos_z, ← ENNReal.ofReal_inv_of_pos hpos_s,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_le_iff_one_le_mul₀ hpos_z, ← div_eq_mul_inv, div_mul_eq_mul_div, one_le_div hpos_s]
      linarith
    · rw [lintegral_const_mul _ (measurable_inv_ofReal_sub_sq α)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc

end Complex

namespace ProbabilityTheory

private lemma cauchyTransform_im_neg_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (x η : ℝ) :
    -(cauchyTransform μ ((x : ℂ) + (η : ℂ) * I)).im = ∫ s, η / ((s - x) ^ 2 + η ^ 2) ∂μ := by
  rw [im_cauchyTransform, neg_neg]; simp

/-- Non-tangential atom limit for the Cauchy transform: for a finite Borel measure `μ` on `ℝ` and
`s : ℝ`, `(z - s) * cauchyTransform μ z → μ.real {s}` along `Complex.uhpNontangentialFilter s`. -/
theorem tendsto_sub_mul_cauchyTransform_nontangential (μ : Measure ℝ) [IsFiniteMeasure μ]
    (s : ℝ) :
    Tendsto (fun z : ℂ ↦ (z - (s : ℂ)) * cauchyTransform μ z)
      (Complex.uhpNontangentialFilter s) (𝓝 (μ.real {s} : ℂ)) := by
  rw [Complex.tendsto_uhpNontangentialFilter_iff]
  intro δ hδ
  have hmeas (z : ℂ) : AEStronglyMeasurable (fun x : ℝ ↦ (z - (s : ℂ)) / (z - (x : ℂ))) μ :=
    (measurable_const.div
      (measurable_const.sub Complex.continuous_ofReal.measurable)).aestronglyMeasurable
  have hlim : Tendsto (fun z : ℂ ↦ ∫ x : ℝ, (z - (s : ℂ)) / (z - (x : ℂ)) ∂μ)
      (𝓝[Complex.uhpCone s δ] (s : ℂ))
      (𝓝 (∫ x : ℝ, Set.indicator {s} (fun _ ↦ (1 : ℂ)) x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ δ + 1)
      (Eventually.of_forall hmeas) ?_ (integrable_const _) (ae_of_all _ fun x ↦ ?_)
    · filter_upwards [eventually_mem_nhdsWithin] with z hz
      have ⟨hz_im, hz_re⟩ := Complex.mem_uhpCone_iff.mp hz
      refine ae_of_all _ fun x ↦ ?_
      have hnum : ‖z - (s : ℂ)‖ ≤ (δ + 1) * z.im := by
        have htri : ‖z - (s : ℂ)‖ ≤ |z.re - s| + |z.im| := by
          have h1 := norm_add_le ((z.re - s : ℝ) : ℂ) ((z.im : ℝ) * I)
          have h2 : z - (s : ℂ) = ((z.re - s : ℝ) : ℂ) + (z.im : ℂ) * I := by
            apply Complex.ext <;> simp
          rw [← h2, Complex.norm_real] at h1; simpa [norm_mul, Complex.norm_I] using h1
        rw [abs_of_pos hz_im] at htri; linarith
      have hden : z.im ≤ ‖z - (x : ℂ)‖ := by
        simpa [abs_of_pos hz_im] using abs_im_le_norm (z - (x : ℂ))
      rw [norm_div, div_le_iff₀ (lt_of_lt_of_le hz_im hden)]
      exact hnum.trans (mul_le_mul_of_nonneg_left hden (by positivity))
    · by_cases hx : x = s
      · subst hx; simp only [Set.indicator_of_mem (Set.mem_singleton x)]
        refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
        have hz_im : 0 < z.im := (Complex.mem_uhpCone_iff.mp hz).1
        exact (div_self (Complex.sub_ofReal_ne_zero_of_im_pos hz_im x)).symm
      · rw [Set.indicator_of_notMem (by simpa using hx)]
        have hne : (s : ℂ) - (x : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hx).symm
        have hid : Tendsto (fun z : ℂ ↦ z) (𝓝[Complex.uhpCone s δ] (s : ℂ)) (𝓝 (s : ℂ)) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        rw [← zero_div ((s : ℂ) - (x : ℂ)), ← sub_self (s : ℂ)]
        exact (hid.sub tendsto_const_nhds).div (hid.sub tendsto_const_nhds) hne
  have heq_int : ∫ x : ℝ, Set.indicator {s} (fun _ ↦ (1 : ℂ)) x ∂μ = (μ.real {s} : ℂ) := by
    rw [integral_indicator (measurableSet_singleton s), setIntegral_const, Complex.real_smul,
      mul_one, measureReal_def]
  rw [heq_int] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun z _ ↦ ?_)
  dsimp only
  rw [cauchyTransform_eq_integral, ← integral_const_mul]; simp_rw [div_eq_mul_inv]

/-! ### Section 5: Angular Derivatives of Cauchy Transforms and Nevanlinna Forms -/

/-- Lower dilation limit formula for the singular integral `∫ |z - s|⁻² dν(s)`. -/
theorem liminf_lintegral_inv_norm_sq_eq (ν : Measure ℝ) (α : ℝ) :
    Filter.liminf (fun z : ℂ ↦ ∫⁻ s : ℝ, (ENNReal.ofReal (‖z - (s : ℂ)‖ ^ 2))⁻¹ ∂ν)
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] (α : ℂ)) =
      ∫⁻ s : ℝ, (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν :=
  (Complex.lintegral_inv_norm_sq_liminf_and_nontangential ν α).1

/-- Non-tangential convergence of `∫ |z - s|⁻² dν(s)` to `∫ (α - s)⁻² dν(s)` as `z →_{∠} α`. -/
theorem tendsto_lintegral_inv_norm_sq_nontangential (ν : Measure ℝ) (α : ℝ) :
    Tendsto (fun z : ℂ ↦ ∫⁻ s : ℝ, (ENNReal.ofReal (‖z - (s : ℂ)‖ ^ 2))⁻¹ ∂ν)
      (Complex.uhpNontangentialFilter α)
      (𝓝 (∫⁻ s : ℝ, (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν)) :=
  (Complex.lintegral_inv_norm_sq_liminf_and_nontangential ν α).2

/-- Strict positivity of the singular integral `∫ (α - s)⁻² dν(s)` for any nonzero measure `ν`. -/
theorem lintegral_inv_sq_pos (ν : Measure ℝ) (hν : ν ≠ 0) (α : ℝ) :
    0 < ∫⁻ s : ℝ, (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν := by
  rw [lintegral_pos_iff_support (Complex.measurable_inv_ofReal_sub_sq α)]
  convert Measure.measure_univ_pos.mpr hν; ext s; simp

private lemma singleton_eq_zero_of_lintegral_inv_sq_lt_top (ν : Measure ℝ) (α : ℝ)
    (hfin : ∫⁻ s : ℝ, (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν < ⊤) : ν {α} = 0 := by
  by_contra hne
  exact hfin.ne (top_le_iff.mp <| calc
    ⊤ = (ENNReal.ofReal ((α - α) ^ 2))⁻¹ * ν {α} := by simp [ENNReal.top_mul hne]
    _ = ∫⁻ s in ({α} : Set ℝ), (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν :=
        (lintegral_singleton (fun s : ℝ ↦ (ENNReal.ofReal ((α - s) ^ 2))⁻¹) α).symm
    _ ≤ ∫⁻ s : ℝ, (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν := setLIntegral_le_lintegral _ _)

/-- Integrability of `(α - s)⁻²` when `∫⁻ (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν < ⊤`. -/
theorem integrable_inv_sub_sq_of_lintegral_inv_sq_lt_top (ν : Measure ℝ) (α : ℝ)
    (hfin : ∫⁻ s : ℝ, (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν < ⊤) :
    Integrable (fun s : ℝ ↦ ((α - s) ^ 2)⁻¹) ν := by
  have hα := singleton_eq_zero_of_lintegral_inv_sq_lt_top ν α hfin
  refine ⟨by fun_prop, ?_⟩
  rw [HasFiniteIntegral]
  have hae_ne : ∀ᵐ s : ℝ ∂ν, s ≠ α := mem_ae_iff.mpr (by
    rw [Set.compl_ofPred]; simpa using hα)
  have hae : (fun s : ℝ ↦ ‖((α - s) ^ 2)⁻¹‖ₑ) =ᵐ[ν]
      fun s : ℝ ↦ (ENNReal.ofReal ((α - s) ^ 2))⁻¹ :=
    hae_ne.mono fun s hs ↦ by
      dsimp only
      rw [Real.eNorm_of_nonneg (by positivity),
        ENNReal.ofReal_inv_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hs.symm))]
  rwa [lintegral_congr_ae hae]

/-- Integrability of `(α - s)⁻¹` for a finite measure `ν` when
`∫⁻ (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν < ⊤`. -/
theorem integrable_inv_sub_of_lintegral_inv_sq_lt_top (ν : Measure ℝ) [IsFiniteMeasure ν] (α : ℝ)
    (hfin : ∫⁻ s : ℝ, (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν < ⊤) :
    Integrable (fun s : ℝ ↦ (α - s)⁻¹) ν := by
  refine ((integrable_const (1 : ℝ)).add
    (integrable_inv_sub_sq_of_lintegral_inv_sq_lt_top ν α hfin)).mono' (by fun_prop)
    (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_inv]; dsimp only [Pi.add_apply]
  rcases eq_or_ne s α with rfl | hs
  · simp
  · have hpos : 0 < |α - s| := abs_pos.mpr (sub_ne_zero.mpr hs.symm)
    by_cases h1 : 1 ≤ |α - s|
    · linarith [inv_le_one_of_one_le₀ h1, inv_nonneg.mpr (sq_nonneg (α - s))]
    · push Not at h1
      have : |α - s|⁻¹ ≤ ((α - s) ^ 2)⁻¹ := by
        simpa [sq_abs] using inv_anti₀ (sq_pos_of_pos hpos) (by nlinarith : |α - s| ^ 2 ≤ |α - s|)
      linarith

/-- Explicit angular derivative of `cauchyTransform ν` when `∫ (α - s)⁻² dν(s) < ∞`. -/
theorem cauchyTransform_hasUHPAngularDerivAt (ν : Measure ℝ) [IsFiniteMeasure ν] (α : ℝ)
    (hfin : ∫⁻ s : ℝ, (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν < ⊤) :
    Complex.HasUHPAngularDerivAt (cauchyTransform ν) α
      (∫ s : ℝ, (α - s)⁻¹ ∂ν) ((-(∫ s : ℝ, ((α - s) ^ 2)⁻¹ ∂ν : ℝ)) : ℂ) := by
  have hae : ∀ᵐ s : ℝ ∂ν, s ≠ α := mem_ae_iff.mpr (by
    rw [Set.compl_ofPred]; simpa using singleton_eq_zero_of_lintegral_inv_sq_lt_top ν α hfin)
  have hint1 := integrable_inv_sub_of_lintegral_inv_sq_lt_top ν α hfin
  have hint2 := integrable_inv_sub_sq_of_lintegral_inv_sq_lt_top ν α hfin
  rw [Complex.hasUHPAngularDerivAt_iff, Complex.tendsto_uhpNontangentialFilter_iff]
  intro δ hδ
  have hdom : Tendsto (fun z : ℂ ↦ ∫ s : ℝ, -((z - (s : ℂ)) * ((α : ℂ) - (s : ℂ)))⁻¹ ∂ν)
      (𝓝[Complex.uhpCone α δ] (α : ℂ)) (𝓝 (∫ s : ℝ, -((((α : ℂ) - (s : ℂ)) ^ 2)⁻¹) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ ↦ (δ + 1) * ((α - s) ^ 2)⁻¹)
      (Eventually.of_forall fun _ ↦ by fun_prop) ?_ (hint2.const_mul (δ + 1)) ?_
    · filter_upwards [eventually_mem_nhdsWithin] with z hz
      have hz_im : 0 < z.im := (Complex.mem_uhpCone_iff.mp hz).1
      have htri := Complex.abs_sub_le_mul_norm_sub_of_mem_uhpCone hδ.le hz
      filter_upwards [hae] with s (hs : s ≠ α)
      have hpos_a : 0 < |α - s| := abs_pos.mpr (sub_ne_zero.mpr hs.symm)
      have hpos_z : 0 < ‖z - (s : ℂ)‖ :=
        norm_pos_iff.mpr (Complex.sub_ofReal_ne_zero_of_im_pos hz_im s)
      rw [norm_neg, norm_inv, norm_mul, show ‖(α : ℂ) - (s : ℂ)‖ = |α - s| by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs],
        inv_le_iff_one_le_mul₀ (mul_pos hpos_z hpos_a)]
      have hmul := mul_le_mul_of_nonneg_left (htri s) hpos_a.le
      rw [← sq, sq_abs] at hmul
      calc 1 = (α - s) ^ 2 * ((α - s) ^ 2)⁻¹ :=
            (mul_inv_cancel₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hs.symm)).ne').symm
        _ ≤ ((δ + 1) * (‖z - (s : ℂ)‖ * |α - s|)) * ((α - s) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (δ + 1) * ((α - s) ^ 2)⁻¹ * (‖z - (s : ℂ)‖ * |α - s|) := by ring
    · filter_upwards [hae] with s (hs : s ≠ α)
      have hne : (α : ℂ) - (s : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hs.symm)
      have hid : Tendsto (fun z : ℂ ↦ z) (𝓝[Complex.uhpCone α δ] (α : ℂ)) (𝓝 (α : ℂ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa [sq] using (((hid.sub tendsto_const_nhds).mul tendsto_const_nhds).inv₀
        (mul_ne_zero hne hne)).neg
  have hlim_eq : (∫ s : ℝ, -((((α : ℂ) - (s : ℂ)) ^ 2)⁻¹) ∂ν) =
      ((-(∫ s : ℝ, ((α - s) ^ 2)⁻¹ ∂ν : ℝ)) : ℂ) := by
    rw [integral_neg, show (fun s : ℝ ↦ (((α : ℂ) - (s : ℂ)) ^ 2)⁻¹) =
      fun s : ℝ ↦ ((((α - s) ^ 2)⁻¹ : ℝ) : ℂ) from funext fun s ↦ by push_cast; rfl]
    exact congrArg Neg.neg (Complex.ofRealCLM.integral_comp_comm hint2)
  rw [hlim_eq] at hdom
  refine hdom.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
  have hz_im : 0 < z.im := (Complex.mem_uhpCone_iff.mp hz).1
  have hza_ne : z - (α : ℂ) ≠ 0 := Complex.sub_ofReal_ne_zero_of_im_pos hz_im α
  have hint_z : Integrable (fun s : ℝ ↦ (z - (s : ℂ))⁻¹) ν :=
    (integrable_resolvent_of_im_ne_zero (μ := ν) hz_im.ne').neg.congr (ae_of_all _ fun s ↦ by
      simp only [Pi.neg_apply, resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, ← inv_neg,
        neg_sub])
  have hint1_c : Integrable (fun s : ℝ ↦ ((α : ℂ) - (s : ℂ))⁻¹) ν :=
    hint1.ofReal.congr (ae_of_all _ fun s ↦ by push_cast; rfl)
  have hint1_eq : (↑(∫ s : ℝ, (α - s)⁻¹ ∂ν) : ℂ) = ∫ s : ℝ, ((α : ℂ) - (s : ℂ))⁻¹ ∂ν := by
    rw [show (fun s : ℝ ↦ ((α : ℂ) - (s : ℂ))⁻¹) =
      fun s : ℝ ↦ (((α - s)⁻¹ : ℝ) : ℂ) from funext fun s ↦ by push_cast; rfl]
    exact (Complex.ofRealCLM.integral_comp_comm hint1).symm
  dsimp only
  rw [cauchyTransform_eq_integral, hint1_eq, ← integral_sub hint_z hint1_c, ← integral_div]
  refine integral_congr_ae (hae.mono fun s (hs : s ≠ α) ↦ ?_)
  have hzs : z - (s : ℂ) ≠ 0 := Complex.sub_ofReal_ne_zero_of_im_pos hz_im s
  have has : (α : ℂ) - (s : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hs.symm)
  dsimp only [Function.comp_apply]; field_simp [hzs, has, hza_ne]; ring

/-- For a finite Borel measure `ν` on `ℝ` and `α : ℝ`, `∫ (α - s)⁻² dν(s) < ∞` iff
`cauchyTransform ν` has an angular derivative at `α`. -/
theorem cauchyTransform_angularDeriv_iff (ν : Measure ℝ) [IsFiniteMeasure ν] (α : ℝ) :
    ∫⁻ s : ℝ, (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν < ⊤ ↔
      ∃ (L : ℝ) (c : ℂ), Complex.HasUHPAngularDerivAt (cauchyTransform ν) α L c := by
  refine ⟨fun hfin ↦ ⟨_, _, cauchyTransform_hasUHPAngularDerivAt ν α hfin⟩, ?_⟩
  rintro ⟨L, c, hang⟩
  have hvert := ((Complex.continuous_re.tendsto c).comp
    (Complex.hasUHPAngularDerivAt_iff.mp hang).uhpVertical).neg
  have hlim_int : Tendsto (fun η : ℝ ↦ ∫ s : ℝ, ((α - s) ^ 2 + η ^ 2)⁻¹ ∂ν)
      (𝓝[>] (0 : ℝ)) (𝓝 (-c.re)) := by
    refine hvert.congr' (eventually_nhdsWithin_of_forall fun η (hη0 : 0 < η) ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [add_sub_cancel_left, Complex.re_div_mul_I _ L hη0.ne', ← neg_div, cauchyTransform_im_neg_eq,
      show ∫ s : ℝ, η / ((s - α) ^ 2 + η ^ 2) ∂ν = η * ∫ s : ℝ, ((α - s) ^ 2 + η ^ 2)⁻¹ ∂ν by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun s ↦ by
          dsimp only; rw [div_eq_mul_inv, show (s - α) ^ 2 = (α - s) ^ 2 by ring]),
      mul_div_cancel_left₀ _ hη0.ne']
  have henn_eq : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (∫ s : ℝ, ((α - s) ^ 2 + η ^ 2)⁻¹ ∂ν) =
        ∫⁻ s : ℝ, (ENNReal.ofReal (‖((α : ℂ) + (η : ℂ) * I) - (s : ℂ)‖ ^ 2))⁻¹ ∂ν := by
    filter_upwards [eventually_mem_nhdsWithin] with η (hη0 : 0 < η)
    have hint : Integrable (fun s : ℝ ↦ ((α - s) ^ 2 + η ^ 2)⁻¹) ν :=
      Integrable.of_bound (by fun_prop) (η ^ 2)⁻¹ (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact inv_anti₀ (by positivity) (by linarith [sq_nonneg (α - s)]))
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]
    refine lintegral_congr fun s ↦ ?_
    have hnorm : ‖((α : ℂ) + (η : ℂ) * I) - (s : ℂ)‖ ^ 2 = (α - s) ^ 2 + η ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [Complex.sub_re, Complex.sub_im]; ring
    rw [hnorm, ENNReal.ofReal_inv_of_pos (by positivity)]
  have h1 := ((ENNReal.continuous_ofReal.tendsto (-c.re)).comp hlim_int).congr' henn_eq
  rw [tendsto_nhds_unique (tendsto_lintegral_inv_norm_sq_nontangential ν α).uhpVertical h1]
  exact ENNReal.ofReal_lt_top

private lemma lintegral_one_add_sq_div_sub_sq_lt_top_iff (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (α : ℝ) :
    ∫⁻ s : ℝ, ENNReal.ofReal (1 + s ^ 2) / ENNReal.ofReal ((α - s) ^ 2) ∂ρ < ⊤ ↔
      ∫⁻ s : ℝ, (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ρ < ⊤ := by
  constructor
  · exact fun h ↦ lt_of_le_of_lt (lintegral_mono fun s ↦ by
      rw [div_eq_mul_inv]
      exact le_mul_of_one_le_left bot_le (ENNReal.one_le_ofReal.mpr (by linarith [sq_nonneg s]))) h
  · intro h
    have hle : ∫⁻ s : ℝ, ENNReal.ofReal (1 + s ^ 2) / ENNReal.ofReal ((α - s) ^ 2) ∂ρ ≤
        ENNReal.ofReal (1 + 2 * α ^ 2) * ∫⁻ s : ℝ, (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ρ +
          2 * ρ Set.univ := by
      have h_add :
          (∫⁻ a : ℝ, ENNReal.ofReal (1 + 2 * α ^ 2) * (ENNReal.ofReal ((α - a) ^ 2))⁻¹ ∂ρ) +
            ∫⁻ _ : ℝ, (2 : ℝ≥0∞) ∂ρ =
          ∫⁻ a : ℝ, ENNReal.ofReal (1 + 2 * α ^ 2) * (ENNReal.ofReal ((α - a) ^ 2))⁻¹ + 2 ∂ρ :=
        (lintegral_add_left (measurable_const.mul (Complex.measurable_inv_ofReal_sub_sq α)) _).symm
      rw [← lintegral_const_mul _ (Complex.measurable_inv_ofReal_sub_sq α),
        show (2 : ℝ≥0∞) * ρ Set.univ = ∫⁻ _ : ℝ, (2 : ℝ≥0∞) ∂ρ by rw [lintegral_const], h_add]
      refine lintegral_mono fun s ↦ ?_; rw [div_eq_mul_inv]
      by_cases hs : s = α
      · subst hs
        have h1 : (0 : ℝ≥0∞) < ENNReal.ofReal (1 + s ^ 2) := ENNReal.ofReal_pos.mpr (by positivity)
        have h2 : (0 : ℝ≥0∞) < ENNReal.ofReal (1 + 2 * s ^ 2) :=
          ENNReal.ofReal_pos.mpr (by positivity)
        simp [ENNReal.mul_top h1.ne', ENNReal.mul_top h2.ne']
      · have hpos : 0 < (α - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hs))
        have h_real : (1 + s ^ 2) * ((α - s) ^ 2)⁻¹ ≤
            (1 + 2 * α ^ 2) * ((α - s) ^ 2)⁻¹ + 2 := by
          rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ hpos, add_mul,
            div_mul_cancel₀ _ hpos.ne']
          nlinarith [sq_nonneg (s - 2 * α)]
        rw [← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal h_real
    exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top h,
      ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)⟩)

private lemma one_add_sq_ne_zero_of_im_lt {z : ℂ} (h0 : 0 < z.im) (h1 : z.im < 1) :
    (1 : ℂ) + z ^ 2 ≠ 0 := fun h ↦ by
  rcases mul_eq_zero.mp (by linear_combination h - I_mul_I : (z - I) * (z + I) = 0) with h' | h' <;>
    have := congrArg Complex.im h' <;> simp at this <;> linarith

private lemma eventually_im_lt_half_of_le {l : Filter ℂ} {α : ℝ} (hl : l ≤ 𝓝 (α : ℂ)) :
    ∀ᶠ z : ℂ in l, z.im < 1 / 2 :=
  ((Complex.continuous_im.tendsto (α : ℂ)).mono_left hl).eventually
    (by simpa only [Complex.ofReal_im] using gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))

private lemma eventually_mem_uhp_nontangential (α : ℝ) :
    ∀ᶠ z : ℂ in Complex.uhpNontangentialFilter α, z ∈ UpperHalfPlane.upperHalfPlaneSet :=
  eventually_mem_nhdsWithin.filter_mono
    (Complex.uhpNontangentialFilter_le_nhdsWithin_upperHalfPlaneSet α)

private lemma nevanlinna_hasUHPAngularDerivAt_of_cauchy {F : ℂ → ℂ} {a b : ℝ} {ρ : Measure ℝ}
    [IsFiniteMeasure ρ]
    (hrep : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F z = (a : ℂ) + (b : ℂ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ)
    {α L_G : ℝ} {c_G : ℂ}
    (hang_G : Complex.HasUHPAngularDerivAt (cauchyTransform ρ) α L_G c_G) :
    Complex.HasUHPAngularDerivAt F α
      (a + (b + ρ.real Set.univ) * α - (1 + α ^ 2) * L_G)
      (((b + ρ.real Set.univ : ℝ) : ℂ) - (1 + (α : ℂ) ^ 2) * c_G -
        2 * (α : ℂ) * (L_G : ℂ)) := by
  rw [Complex.hasUHPAngularDerivAt_iff, Complex.tendsto_uhpNontangentialFilter_iff]
  intro δ hδ
  have hG_q := Complex.tendsto_uhpNontangentialFilter_iff.mp
    (Complex.hasUHPAngularDerivAt_iff.mp hang_G) δ hδ
  have hz_lim : Tendsto (fun z : ℂ ↦ z) (𝓝[Complex.uhpCone α δ] (α : ℂ)) (𝓝 (α : ℂ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 := ((tendsto_const_nhds (x := (1 : ℂ))).add (hz_lim.pow 2)).mul hG_q
  have h2 := ((hz_lim.add (tendsto_const_nhds (x := (α : ℂ)))).mul
    (tendsto_const_nhds (x := (L_G : ℂ)))).trans_eq
    (congrArg 𝓝 (by ring : ((α : ℂ) + (α : ℂ)) * (L_G : ℂ) = 2 * (α : ℂ) * (L_G : ℂ)))
  refine (((tendsto_const_nhds (x := ((b + ρ.real Set.univ : ℝ) : ℂ))).sub h1).sub h2).congr'
    (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
  have hz_uhp : z ∈ UpperHalfPlane.upperHalfPlaneSet :=
    Complex.uhpCone_subset_upperHalfPlaneSet α δ hz
  have hza : z - (α : ℂ) ≠ 0 := Complex.sub_ofReal_ne_zero_of_im_pos hz_uhp α
  dsimp only
  rw [hrep z hz_uhp, nevanlinna_eq_sub_cauchyTransform ρ hz_uhp a b]
  push_cast; field_simp [hza]; ring

/-- For a Nevanlinna form `F z = a + b z + ∫ nevanlinnaKernel z s ∂ρ` on `ℂ⁺`
(`[IsFiniteMeasure ρ]`), `∫ (1 + s^2) / (α - s)^2 dρ(s) < ∞` iff `F` has a UHP angular
derivative at `α`. -/
theorem nevanlinna_angularDeriv_iff {F : ℂ → ℂ} {a b : ℝ} {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hrep : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F z = (a : ℂ) + (b : ℂ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ) (α : ℝ) :
    ∫⁻ s : ℝ, ENNReal.ofReal (1 + s ^ 2) / ENNReal.ofReal ((α - s) ^ 2) ∂ρ < ⊤ ↔
      ∃ (L : ℝ) (c : ℂ), Complex.HasUHPAngularDerivAt F α L c := by
  rw [lintegral_one_add_sq_div_sub_sq_lt_top_iff ρ α, cauchyTransform_angularDeriv_iff ρ α]
  have h1α : (1 : ℂ) + (α : ℂ) ^ 2 ≠ 0 := by
    have : ((1 + α ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    simpa using this
  constructor
  · rintro ⟨L_G, c_G, hang_G⟩; exact ⟨_, _, nevanlinna_hasUHPAngularDerivAt_of_cauchy hrep hang_G⟩
  · rintro ⟨L, c, hang⟩
    let L_G : ℝ := (a + (b + ρ.real Set.univ) * α - L) / (1 + α ^ 2)
    refine ⟨L_G, (((b + ρ.real Set.univ : ℝ) : ℂ) - c - 2 * (α : ℂ) * (L_G : ℂ)) /
        (1 + (α : ℂ) ^ 2), ?_⟩
    rw [Complex.hasUHPAngularDerivAt_iff, Complex.tendsto_uhpNontangentialFilter_iff]
    intro δ hδ
    have hF_q := Complex.tendsto_uhpNontangentialFilter_iff.mp
      (Complex.hasUHPAngularDerivAt_iff.mp hang) δ hδ
    have hz_lim : Tendsto (fun z : ℂ ↦ z) (𝓝[Complex.uhpCone α δ] (α : ℂ)) (𝓝 (α : ℂ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hlim := ((((tendsto_const_nhds (x := ((b + ρ.real Set.univ : ℝ) : ℂ))).sub hF_q).sub
      (((hz_lim.add (tendsto_const_nhds (x := (α : ℂ)))).mul
        (tendsto_const_nhds (x := (L_G : ℂ)))).trans_eq
        (congrArg 𝓝 (by ring : ((α : ℂ) + (α : ℂ)) * (L_G : ℂ) =
          2 * (α : ℂ) * (L_G : ℂ))))).div
      ((tendsto_const_nhds (x := (1 : ℂ))).add (hz_lim.pow 2)) h1α)
    refine hlim.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin, eventually_im_lt_half_of_le nhdsWithin_le_nhds]
      with z hz hzim_lt
    have hz_uhp : z ∈ UpperHalfPlane.upperHalfPlaneSet :=
      Complex.uhpCone_subset_upperHalfPlaneSet α δ hz
    have hza : z - (α : ℂ) ≠ 0 := Complex.sub_ofReal_ne_zero_of_im_pos hz_uhp α
    have h1z2 := one_add_sq_ne_zero_of_im_lt hz_uhp (by linarith)
    dsimp only [Pi.div_apply, Pi.sub_apply]
    rw [hrep z hz_uhp, nevanlinna_eq_sub_cauchyTransform ρ hz_uhp a b]
    have hL_G_eq : (1 + (α : ℂ) ^ 2) * (L_G : ℂ) =
        ((a : ℂ) + ((b + ρ.real Set.univ : ℝ) : ℂ) * (α : ℂ) - (L : ℂ)) := by
      dsimp only [L_G]; push_cast; field_simp [show (1 : ℝ) + α ^ 2 ≠ 0 by positivity]
    have hG : (cauchyTransform ρ z - (L_G : ℂ)) / (z - (α : ℂ)) =
        (((b + ρ.real Set.univ : ℝ) : ℂ) - (((a : ℂ) + ((b + ρ.real Set.univ : ℝ) : ℂ) * z -
            (1 + z ^ 2) * cauchyTransform ρ z - (L : ℂ)) / (z - (α : ℂ))) -
          (z + (α : ℂ)) * (L_G : ℂ)) / (1 + z ^ 2) := by
      field_simp [hza, h1z2]; linear_combination -hL_G_eq
    exact hG.symm

/-- Explicit boundary limit and angular derivative formula for a Nevanlinna form when
`∫ (1 + s^2) / (α - s)^2 dρ(s) < ∞`. -/
theorem nevanlinna_hasUHPAngularDerivAt {F : ℂ → ℂ} {a b : ℝ} {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hrep : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F z = (a : ℂ) + (b : ℂ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ) (α : ℝ)
    (hfin : ∫⁻ s : ℝ, ENNReal.ofReal (1 + s ^ 2) / ENNReal.ofReal ((α - s) ^ 2) ∂ρ < ⊤) :
    Integrable (fun s : ℝ ↦ (1 + s * α) / (s - α)) ρ ∧
      Integrable (fun s : ℝ ↦ (1 + s ^ 2) / (s - α) ^ 2) ρ ∧
      Complex.HasUHPAngularDerivAt F α
        (a + b * α + ∫ s : ℝ, (1 + s * α) / (s - α) ∂ρ)
        (((b + ∫ s : ℝ, (1 + s ^ 2) / (s - α) ^ 2 ∂ρ : ℝ)) : ℂ) := by
  have hfin_G := (lintegral_one_add_sq_div_sub_sq_lt_top_iff ρ α).mp hfin
  have hae : ∀ᵐ s : ℝ ∂ρ, s ≠ α := mem_ae_iff.mpr (by
    rw [Set.compl_ofPred]; simpa using singleton_eq_zero_of_lintegral_inv_sq_lt_top ρ α hfin_G)
  have hint1 := integrable_inv_sub_of_lintegral_inv_sq_lt_top ρ α hfin_G
  have hint2 := integrable_inv_sub_sq_of_lintegral_inv_sq_lt_top ρ α hfin_G
  have h1_ae : (fun s : ℝ ↦ (1 + s * α) / (s - α)) =ᵐ[ρ]
      fun s : ℝ ↦ α - (1 + α ^ 2) * (α - s)⁻¹ := hae.mono fun s (hs : s ≠ α) ↦ by
    field_simp [sub_ne_zero.mpr hs, sub_ne_zero.mpr hs.symm]; ring
  have h2_ae : (fun s : ℝ ↦ (1 + s ^ 2) / (s - α) ^ 2) =ᵐ[ρ]
      fun s : ℝ ↦ (1 : ℝ) + (1 + α ^ 2) * ((α - s) ^ 2)⁻¹ - 2 * α * (α - s)⁻¹ :=
    hae.mono fun s (hs : s ≠ α) ↦ by
      field_simp [sub_ne_zero.mpr hs, sub_ne_zero.mpr hs.symm]; ring
  have hL_eq : a + (b + ρ.real Set.univ) * α - (1 + α ^ 2) * ∫ s : ℝ, (α - s)⁻¹ ∂ρ =
      a + b * α + ∫ s : ℝ, (1 + s * α) / (s - α) ∂ρ := by
    rw [integral_congr_ae h1_ae, integral_sub (integrable_const α) (hint1.const_mul _),
      integral_const, smul_eq_mul, integral_const_mul]; ring
  have hc_eq : ((b + ρ.real Set.univ : ℝ) : ℂ) -
      (1 + (α : ℂ) ^ 2) * ((-(∫ s : ℝ, ((α - s) ^ 2)⁻¹ ∂ρ : ℝ)) : ℂ) -
      2 * (α : ℂ) * ((∫ s : ℝ, (α - s)⁻¹ ∂ρ : ℝ) : ℂ) =
      (((b + ∫ s : ℝ, (1 + s ^ 2) / (s - α) ^ 2 ∂ρ : ℝ)) : ℂ) := by
    rw [integral_congr_ae h2_ae,
      integral_sub (f := fun s : ℝ ↦ (1 : ℝ) + (1 + α ^ 2) * ((α - s) ^ 2)⁻¹)
        (g := fun s : ℝ ↦ 2 * α * (α - s)⁻¹)
        ((integrable_const (1 : ℝ)).add (hint2.const_mul _)) (hint1.const_mul _),
      integral_add (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun s : ℝ ↦ (1 + α ^ 2) * ((α - s) ^ 2)⁻¹)
        (integrable_const (1 : ℝ)) (hint2.const_mul _),
      integral_const, smul_eq_mul, mul_one, integral_const_mul, integral_const_mul]
    push_cast; ring
  refine ⟨((integrable_const α).sub (hint1.const_mul (1 + α ^ 2))).congr h1_ae.symm,
    (((integrable_const (1 : ℝ)).add (hint2.const_mul (1 + α ^ 2))).sub
      (hint1.const_mul (2 * α))).congr h2_ae.symm, ?_⟩
  rw [← hL_eq, ← hc_eq]
  exact nevanlinna_hasUHPAngularDerivAt_of_cauchy hrep
    (cauchyTransform_hasUHPAngularDerivAt ρ α hfin_G)

private lemma hasUHPAngularDerivAt_recip_zero_of_atom (ν : Measure ℝ) [IsFiniteMeasure ν]
    {α : ℝ} (hpos : 0 < ν.real {α}) :
    Complex.HasUHPAngularDerivAt (recipCauchyTransform ν) α 0 (((ν.real {α})⁻¹ : ℝ) : ℂ) := by
  have h := (tendsto_sub_mul_cauchyTransform_nontangential ν α).inv₀
    (Complex.ofReal_ne_zero.mpr hpos.ne')
  rw [← Complex.ofReal_inv] at h
  refine Complex.hasUHPAngularDerivAt_iff.mpr (h.congr' ((eventually_mem_uhp_nontangential α).mono
    fun z _ ↦ by simp [recipCauchyTransform_def, div_eq_mul_inv, mul_comm]))

private lemma tendsto_sub_mul_recip_of_nevanlinna (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (α : ℝ) :
    Tendsto (fun z : ℂ ↦ (z - (α : ℂ)) * recipCauchyTransform ν z)
      (Complex.uhpNontangentialFilter α)
      (𝓝 (-(((1 + α ^ 2) * (recipNevanlinnaMeasure ν).real {α} : ℝ) : ℂ))) := by
  set ρ := recipNevanlinnaMeasure ν
  have hz_lim : Tendsto (fun z : ℂ ↦ z) (Complex.uhpNontangentialFilter α) (𝓝 (α : ℂ)) :=
    (tendsto_id (x := 𝓝 (α : ℂ))).mono_left
      ((Complex.uhpNontangentialFilter_le_nhdsWithin_upperHalfPlaneSet α).trans nhdsWithin_le_nhds)
  have h0 : Tendsto (fun z : ℂ ↦ (z - (α : ℂ)) * ((recipShift ν : ℂ) +
      ((1 + ρ.real Set.univ : ℝ) : ℂ) * z)) (Complex.uhpNontangentialFilter α) (𝓝 0) := by
    simpa [sub_self] using (hz_lim.sub (tendsto_const_nhds (x := (α : ℂ)))).mul
      ((tendsto_const_nhds (x := (recipShift ν : ℂ))).add
        ((tendsto_const_nhds (x := ((1 + ρ.real Set.univ : ℝ) : ℂ))).mul hz_lim))
  have h1 := h0.sub (((tendsto_const_nhds (x := (1 : ℂ))).add (hz_lim.pow 2)).mul
    (tendsto_sub_mul_cauchyTransform_nontangential ρ α))
  have hval : 0 - (1 + (α : ℂ) ^ 2) * (ρ.real {α} : ℂ) =
      -(((1 + α ^ 2) * ρ.real {α} : ℝ) : ℂ) := by push_cast; ring
  exact (hval ▸ h1).congr' ((eventually_mem_uhp_nontangential α).mono fun z hz ↦ by
    dsimp only; rw [recipCauchyTransform_eq_sub_cauchyTransform ν hz]; ring)

private lemma hasUHPAngularDerivAt_cauchy_zero_of_nevanlinna_atom (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {α : ℝ} (hpos : 0 < (recipNevanlinnaMeasure ν).real {α}) :
    Complex.HasUHPAngularDerivAt (cauchyTransform ν) α 0
      ((-(((1 + α ^ 2) * (recipNevanlinnaMeasure ν).real {α})⁻¹ : ℝ)) : ℂ) := by
  have hne : -(((1 + α ^ 2) * (recipNevanlinnaMeasure ν).real {α} : ℝ) : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (mul_pos (by positivity) hpos).ne')
  have h := (tendsto_sub_mul_recip_of_nevanlinna ν α).inv₀ hne
  rw [inv_neg, ← Complex.ofReal_inv] at h
  refine Complex.hasUHPAngularDerivAt_iff.mpr (h.congr' ((eventually_mem_uhp_nontangential α).mono
    fun z _ ↦ by simp [recipCauchyTransform_def, div_eq_mul_inv, mul_comm]))

/-- For a Borel probability measure `ν` on `ℝ` with `F`-representing measure
`ρ_ν = recipNevanlinnaMeasure ν`, `ν {α} > 0` iff `F_ν(z) →_{∠} 0` and
`I₁ = ∫ (1 + s^2) / (α - s)^2 dρ_ν(s) < ∞`, in which case `(1 + I₁) * ν.real {α} = 1`. -/
theorem singleton_pos_iff_recipCauchyTransform (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (α : ℝ) :
    (0 < ν {α} ↔
      Tendsto (recipCauchyTransform ν) (Complex.uhpNontangentialFilter α) (𝓝 0) ∧
        ∫⁻ s : ℝ, ENNReal.ofReal (1 + s ^ 2) / ENNReal.ofReal ((α - s) ^ 2)
          ∂(recipNevanlinnaMeasure ν) < ⊤) ∧
      (0 < ν {α} →
        (1 + ∫ s : ℝ, (1 + s ^ 2) / (s - α) ^ 2 ∂(recipNevanlinnaMeasure ν)) *
          ν.real {α} = 1) := by
  set ρ := recipNevanlinnaMeasure ν
  have hrep : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      recipCauchyTransform ν z =
        (recipShift ν : ℂ) + (1 : ℝ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ := fun z hz ↦ by
    simpa [one_mul] using recipCauchyTransform_eq_nevanlinna ν hz
  have hF_diff := differentiableOn_recipCauchyTransform (IsProbabilityMeasure.ne_zero ν)
  have hF_maps : MapsTo (recipCauchyTransform ν) UpperHalfPlane.upperHalfPlaneSet
      UpperHalfPlane.upperHalfPlaneSet :=
    fun z hz ↦ lt_of_lt_of_le hz (im_recipCauchyTransform_ge hz)
  have hiff : 0 < ν {α} ↔
      Tendsto (recipCauchyTransform ν) (Complex.uhpNontangentialFilter α) (𝓝 0) ∧
        ∫⁻ s : ℝ, ENNReal.ofReal (1 + s ^ 2) / ENNReal.ofReal ((α - s) ^ 2) ∂ρ < ⊤ := by
    constructor
    · intro hpos
      have hang := hasUHPAngularDerivAt_recip_zero_of_atom ν
        (ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _))
      exact ⟨by simpa using hang.tendsto_nontangential,
        (nevanlinna_angularDeriv_iff hrep α).mpr ⟨_, _, hang⟩⟩
    · rintro ⟨hlim0, hfin⟩
      obtain ⟨_, _, hang_F⟩ := nevanlinna_hasUHPAngularDerivAt hrep α hfin
      have hL0 : recipShift ν + 1 * α + ∫ s : ℝ, (1 + s * α) / (s - α) ∂ρ = 0 := by
        exact_mod_cast tendsto_nhds_unique hang_F.tendsto_nontangential hlim0
      rw [hL0] at hang_F
      obtain ⟨c₀, hc₀_pos, hc₀_eq, _, _⟩ := hang_F.eq_uhpLowerDilation hF_diff hF_maps
      have hprod : Tendsto (fun z : ℂ ↦ (z - (α : ℂ)) * cauchyTransform ν z)
          (Complex.uhpNontangentialFilter α) (𝓝 (c₀⁻¹ : ℂ)) := by
        have hq := (Complex.hasUHPAngularDerivAt_iff.mp hang_F).inv₀
          (hc₀_eq ▸ Complex.ofReal_ne_zero.mpr hc₀_pos.ne')
        rw [hc₀_eq] at hq
        exact hq.congr' ((eventually_mem_uhp_nontangential α).mono fun z _ ↦ by
          simp [recipCauchyTransform_def, div_eq_mul_inv, mul_comm])
      have hν_r : ν.real {α} = c₀⁻¹ := by
        exact_mod_cast tendsto_nhds_unique (tendsto_sub_mul_cauchyTransform_nontangential ν α) hprod
      have hpos_r : 0 < ν.real {α} := by rw [hν_r]; positivity
      exact (ENNReal.toReal_pos_iff.mp (by simpa [measureReal_def] using hpos_r)).1
  refine ⟨hiff, fun hpos ↦ ?_⟩
  obtain ⟨hlim0, hfin⟩ := hiff.mp hpos
  obtain ⟨_, _, hang_F⟩ := nevanlinna_hasUHPAngularDerivAt hrep α hfin
  have hL0 : recipShift ν + 1 * α + ∫ s : ℝ, (1 + s * α) / (s - α) ∂ρ = 0 := by
    exact_mod_cast tendsto_nhds_unique hang_F.tendsto_nontangential hlim0
  rw [hL0] at hang_F
  have hpos_r : 0 < ν.real {α} := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have heq_c : (1 + ∫ s : ℝ, (1 + s ^ 2) / (s - α) ^ 2 ∂ρ) = (ν.real {α})⁻¹ := by
    exact_mod_cast hang_F.unique_deriv (hasUHPAngularDerivAt_recip_zero_of_atom ν hpos_r)
  rw [heq_c, inv_mul_cancel₀ hpos_r.ne']

/-- For a Borel probability measure `ν` on `ℝ` with `F`-representing measure
`ρ_ν = recipNevanlinnaMeasure ν`, `ρ_ν {α} > 0` iff `G_ν(z) →_{∠} 0` and
`I₂ = ∫ (α - s)⁻² dν(s) < ∞`, in which case `I₂ * (1 + α^2) * ρ_ν.real {α} = 1`. -/
theorem recipNevanlinnaMeasure_singleton_pos_iff (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (α : ℝ) :
    (0 < recipNevanlinnaMeasure ν {α} ↔
      Tendsto (cauchyTransform ν) (Complex.uhpNontangentialFilter α) (𝓝 0) ∧
        ∫⁻ s : ℝ, (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν < ⊤) ∧
      (0 < recipNevanlinnaMeasure ν {α} →
        (∫ s : ℝ, ((α - s) ^ 2)⁻¹ ∂ν) * (1 + α ^ 2) * (recipNevanlinnaMeasure ν).real {α} = 1) := by
  set ρ := recipNevanlinnaMeasure ν
  have h1α : (1 : ℝ) + α ^ 2 ≠ 0 := by positivity
  have hiff : 0 < ρ {α} ↔
      Tendsto (cauchyTransform ν) (Complex.uhpNontangentialFilter α) (𝓝 0) ∧
        ∫⁻ s : ℝ, (ENNReal.ofReal ((α - s) ^ 2))⁻¹ ∂ν < ⊤ := by
    constructor
    · intro hpos
      have hang_G := hasUHPAngularDerivAt_cauchy_zero_of_nevanlinna_atom ν
        (ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _))
      exact ⟨by simpa using hang_G.tendsto_nontangential,
        (cauchyTransform_angularDeriv_iff ν α).mpr ⟨_, _, hang_G⟩⟩
    · rintro ⟨hlim0, hfin⟩
      have hang_G := cauchyTransform_hasUHPAngularDerivAt ν α hfin
      have hL0 : ∫ s : ℝ, (α - s)⁻¹ ∂ν = 0 := by
        exact_mod_cast tendsto_nhds_unique hang_G.tendsto_nontangential hlim0
      rw [hL0] at hang_G
      have hpos_I2 : 0 < ∫ s : ℝ, ((α - s) ^ 2)⁻¹ ∂ν := by
        have hpos_enn := lintegral_inv_sq_pos ν (IsProbabilityMeasure.ne_zero ν) α
        have hae_ne : ∀ᵐ s : ℝ ∂ν, s ≠ α := mem_ae_iff.mpr (by
          rw [Set.compl_ofPred]; simpa using singleton_eq_zero_of_lintegral_inv_sq_lt_top ν α hfin)
        have hae : (fun s : ℝ ↦ (ENNReal.ofReal ((α - s) ^ 2))⁻¹) =ᵐ[ν]
            fun s : ℝ ↦ ENNReal.ofReal (((α - s) ^ 2)⁻¹) :=
          hae_ne.mono fun s hs ↦
            (ENNReal.ofReal_inv_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hs.symm))).symm
        rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal
          (integrable_inv_sub_sq_of_lintegral_inv_sq_lt_top ν α hfin)
          (ae_of_all _ fun _ ↦ by positivity)] at hpos_enn
        exact ENNReal.ofReal_pos.mp hpos_enn
      have hlim_F : Tendsto (fun z : ℂ ↦ (z - (α : ℂ)) * recipCauchyTransform ν z)
          (Complex.uhpNontangentialFilter α)
          (𝓝 (-(((∫ s : ℝ, ((α - s) ^ 2)⁻¹ ∂ν)⁻¹ : ℝ) : ℂ))) := by
        have hne : ((-(∫ s : ℝ, ((α - s) ^ 2)⁻¹ ∂ν : ℝ)) : ℂ) ≠ 0 :=
          neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hpos_I2.ne')
        have h := (Complex.hasUHPAngularDerivAt_iff.mp hang_G).inv₀ hne
        rw [inv_neg, ← Complex.ofReal_inv] at h
        exact h.congr' ((eventually_mem_uhp_nontangential α).mono fun z _ ↦ by
          simp [recipCauchyTransform_def, div_eq_mul_inv, mul_comm])
      have hlim_Gρ : Tendsto (fun z : ℂ ↦ (z - (α : ℂ)) * cauchyTransform ρ z)
          (Complex.uhpNontangentialFilter α)
          (𝓝 ((((1 + α ^ 2) * ∫ s : ℝ, ((α - s) ^ 2)⁻¹ ∂ν)⁻¹ : ℝ) : ℂ)) := by
        have hz_lim : Tendsto (fun z : ℂ ↦ z) (Complex.uhpNontangentialFilter α) (𝓝 (α : ℂ)) :=
          (tendsto_id (x := 𝓝 (α : ℂ))).mono_left
            ((Complex.uhpNontangentialFilter_le_nhdsWithin_upperHalfPlaneSet α).trans
              nhdsWithin_le_nhds)
        have h0 : Tendsto (fun z : ℂ ↦ (z - (α : ℂ)) * ((recipShift ν : ℂ) +
            ((1 + ρ.real Set.univ : ℝ) : ℂ) * z)) (Complex.uhpNontangentialFilter α) (𝓝 0) := by
          simpa [sub_self] using (hz_lim.sub (tendsto_const_nhds (x := (α : ℂ)))).mul
            ((tendsto_const_nhds (x := (recipShift ν : ℂ))).add
              ((tendsto_const_nhds (x := ((1 + ρ.real Set.univ : ℝ) : ℂ))).mul hz_lim))
        have h1 := (h0.sub hlim_F).div
          ((tendsto_const_nhds (x := (1 : ℂ))).add (hz_lim.pow 2)) (by
            have : ((1 + α ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1α
            simpa using this)
        have hval : (0 - -(((∫ s : ℝ, ((α - s) ^ 2)⁻¹ ∂ν)⁻¹ : ℝ) : ℂ)) / (1 + (α : ℂ) ^ 2) =
            ((((1 + α ^ 2) * ∫ s : ℝ, ((α - s) ^ 2)⁻¹ ∂ν)⁻¹ : ℝ) : ℂ) := by
          push_cast; field_simp [h1α, hpos_I2.ne']; ring
        refine (hval ▸ h1).congr' ?_
        filter_upwards [eventually_mem_uhp_nontangential α,
          eventually_im_lt_half_of_le
            ((Complex.uhpNontangentialFilter_le_nhdsWithin_upperHalfPlaneSet α).trans
              nhdsWithin_le_nhds)] with z hz hzim_lt
        have h1z2 := one_add_sq_ne_zero_of_im_lt hz (by linarith)
        dsimp only [Pi.div_apply, Pi.sub_apply]
        rw [recipCauchyTransform_eq_sub_cauchyTransform ν hz]; field_simp [h1z2]; ring
      have hρ_r : ρ.real {α} = ((1 + α ^ 2) * ∫ s : ℝ, ((α - s) ^ 2)⁻¹ ∂ν)⁻¹ := by
        exact_mod_cast tendsto_nhds_unique
          (tendsto_sub_mul_cauchyTransform_nontangential ρ α) hlim_Gρ
      have hpos_r : 0 < ρ.real {α} := by rw [hρ_r]; positivity
      exact (ENNReal.toReal_pos_iff.mp (by simpa [measureReal_def] using hpos_r)).1
  refine ⟨hiff, fun hpos ↦ ?_⟩
  obtain ⟨hlim0, hfin⟩ := hiff.mp hpos
  have hang_G := cauchyTransform_hasUHPAngularDerivAt ν α hfin
  have hL0 : ∫ s : ℝ, (α - s)⁻¹ ∂ν = 0 := by
    exact_mod_cast tendsto_nhds_unique hang_G.tendsto_nontangential hlim0
  rw [hL0] at hang_G
  have hpos_r : 0 < ρ.real {α} := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have heq : ∫ s : ℝ, ((α - s) ^ 2)⁻¹ ∂ν = ((1 + α ^ 2) * ρ.real {α})⁻¹ := by
    have h1 : -(∫ s : ℝ, ((α - s) ^ 2)⁻¹ ∂ν) = -((1 + α ^ 2) * ρ.real {α})⁻¹ := by
      exact_mod_cast hang_G.unique_deriv
        (hasUHPAngularDerivAt_cauchy_zero_of_nevanlinna_atom ν hpos_r)
    linarith
  rw [heq, mul_assoc, inv_mul_cancel₀ (mul_pos (by positivity) hpos_r).ne']

end ProbabilityTheory

end
