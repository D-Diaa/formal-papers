module

public import PaperLib.Analysis.Distribution.HalfLineMoments
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Distributional Thin-Layer Asymptotic Expansions on the Half-Line

This module develops rescaled approximate-identity convergence on `ℝ` and full `O(η ^ (N + 1))`
Taylor distributional asymptotic expansions for rescaled half-line boundary-layer moments as the
thickness parameter `η → 0⁺`, together with explicit specializations to symmetric exponential
kernels.

## Main declarations

* `Distribution.tendsto_rescaled_integral_nhdsGT_zero_of_bounded`,
  `Distribution.tendsto_rescaled_integral_nhdsGT_zero`: general `L¹(ℝ)` rescaled Dirac
  approximate-identity convergence `(1 / η) * f (z / η)` against continuous bounded or compactly
  supported test functions as `η → 0⁺`.
* `Distribution.tailProfile`, `Distribution.thinLayerPair`, `Distribution.thinLayerCoeff`:
  kernel tail profile, rescaled thin-layer distributional pairing, and asymptotic moment
  coefficients, with `_def` and `@[simp, grind =]` evaluation lemmas.
* `Distribution.boundaryMoment_zero_of_pos`,
  `Distribution.thinLayerPair_eq_integral_tailProfile`,
  `Distribution.integral_Ioi_pow_mul_tailProfile`: rescaling change of variables and Fubini moment
  identity relating `∫ u in Ioi 0, u ^ k * tailProfile K u` to `thinLayerCoeff K k`.
* `Distribution.tendsto_thinLayerPair_nhdsGT_zero`,
  `Distribution.tendsto_thinLayerPair_nhdsGT_zero_of_bounded`,
  `Distribution.tendsto_boundaryMoment_rescaled_nhdsGT_zero`,
  `Distribution.tendsto_boundaryMoment_rescaled_nhdsGT_zero_of_bounded`: leading-order and
  higher-order rescaled boundary-moment convergence as `η → 0⁺`.
* `Distribution.exists_thinLayerPair_taylor_expansion`,
  `Distribution.exists_thinLayerPair_taylor_expansion_of_integrableOn`: full `O(η ^ (N + 1))`
  Taylor distributional asymptotic expansion for `ContDiff ℝ (N + 1)` compactly supported test
  functions.
* `Distribution.tailProfile_expKernel`, `Distribution.thinLayerCoeff_expKernel`,
  `Distribution.thinLayerCoeff_expKernel_zero`,
  `Distribution.tendsto_thinLayerPair_expKernel_nhdsGT_zero`,
  `Distribution.exists_thinLayerPair_taylor_expansion_expKernel`: closed-form thin-layer
  coefficients and Taylor expansion for `Distribution.expKernel`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

namespace Distribution

/-! ### Section 1: General `L¹(ℝ)` rescaled Dirac approximate-identity limit -/

private theorem exists_bound_of_continuous_hasCompactSupport {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    ∃ M : ℝ, ∀ x : ℝ, |φ x| ≤ M := by
  obtain ⟨M, hM⟩ := hsupp.isCompact.exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨max M 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport φ
  · exact (Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left M 0)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    exact le_max_right M 0

private theorem integral_univ_rescaled_mul (f φ : ℝ → ℝ) {η : ℝ} (hη : 0 < η) :
    (∫ z : ℝ, (1 / η) * f (z / η) * φ z) = ∫ u : ℝ, f u * φ (η * u) := by
  let g : ℝ → ℝ := fun u ↦ f u * φ (η * u)
  have hderiv : ∀ z ∈ (univ : Set ℝ), HasDerivWithinAt (fun z : ℝ ↦ η⁻¹ * z) η⁻¹ univ z :=
    fun z _ ↦ ((by simpa using (hasDerivAt_id z).const_mul η⁻¹ :
      HasDerivAt (fun z : ℝ ↦ η⁻¹ * z) η⁻¹ z)).hasDerivWithinAt
  have hinj : InjOn (fun z : ℝ ↦ η⁻¹ * z) univ :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ (inv_ne_zero hη.ne') h
  have himg : (fun z : ℝ ↦ η⁻¹ * z) '' (univ : Set ℝ) = univ := by
    ext u
    simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨η * u, by field_simp [hη.ne']⟩
  have hcov := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj g
  rw [himg, setIntegral_univ, setIntegral_univ] at hcov
  rw [hcov]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [g]
  simp [smul_eq_mul, abs_of_pos (inv_pos.mpr hη),
    show η * (η⁻¹ * z) = z by field_simp [hη.ne'],
    show z / η = η⁻¹ * z by ring]
  ring

/-- General `L¹(ℝ)` rescaled Dirac approximate-identity limit against a bounded continuous test
function: as `η → 0⁺`, `∫ z : ℝ, (1 / η) * f (z / η) * φ z → (∫ u : ℝ, f u) * φ 0`. -/
theorem tendsto_rescaled_integral_nhdsGT_zero_of_bounded
    {f : ℝ → ℝ} (hf : Integrable f)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hbd : ∃ M : ℝ, ∀ x : ℝ, |φ x| ≤ M) :
    Tendsto (fun η : ℝ ↦ ∫ z : ℝ, (1 / η) * f (z / η) * φ z)
      (𝓝[>] 0) (𝓝 ((∫ u : ℝ, f u) * φ 0)) := by
  obtain ⟨M, hM⟩ := hbd
  let F : ℝ → ℝ → ℝ := fun η u ↦ f u * φ (η * u)
  have hmeas : ∀ᶠ η in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F η) volume :=
    Filter.Eventually.of_forall fun _ ↦
      hf.aestronglyMeasurable.mul
        (hφ.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hbound : ∀ η : ℝ, ∀ᵐ u ∂volume, ‖F η u‖ ≤ ‖f u‖ * M := fun η ↦
    ae_of_all _ fun u ↦ by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM (η * u)) (abs_nonneg (f u))
  have hlim : ∀ᵐ u ∂volume, Tendsto (fun η : ℝ ↦ F η u) (𝓝[>] 0) (𝓝 (f u * φ 0)) :=
    ae_of_all _ fun u ↦ by
      have hmul : Tendsto (fun η : ℝ ↦ η * u) (𝓝[>] 0) (𝓝 (0 * u)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const u
      rw [zero_mul] at hmul
      exact tendsto_const_nhds.mul ((hφ.tendsto 0).comp hmul)
  have htend := tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ ‖f u‖ * M) hmeas (Filter.Eventually.of_forall hbound) (hf.norm.mul_const M) hlim
  have htend' : Tendsto (fun η : ℝ ↦ ∫ u : ℝ, F η u) (𝓝[>] 0) (𝓝 ((∫ u : ℝ, f u) * φ 0)) := by
    simpa [F, integral_mul_const] using htend
  refine htend'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  exact (integral_univ_rescaled_mul f φ hη).symm

/-- General `L¹(ℝ)` rescaled Dirac approximate-identity limit against a continuous compactly
supported test function: as `η → 0⁺`,
`∫ z : ℝ, (1 / η) * f (z / η) * φ z → (∫ u : ℝ, f u) * φ 0`. -/
theorem tendsto_rescaled_integral_nhdsGT_zero
    {f : ℝ → ℝ} (hf : Integrable f)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    Tendsto (fun η : ℝ ↦ ∫ z : ℝ, (1 / η) * f (z / η) * φ z)
      (𝓝[>] 0) (𝓝 ((∫ u : ℝ, f u) * φ 0)) :=
  tendsto_rescaled_integral_nhdsGT_zero_of_bounded hf hφ
    (exists_bound_of_continuous_hasCompactSupport hφ hsupp)

/-! ### Section 2: Tail profile, thin-layer pairing, and Fubini moment identity -/

/-- Tail profile of a kernel `K : ℝ → ℝ` at depth `u`: `∫ Z in Iic (-u), K Z`. -/
def tailProfile (K : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ Z in Iic (-u), K Z

/-- Rescaled thin-layer distributional pairing of kernel `K` at scale `η` against test function
`φ`: `∫ z in Ioi (0 : ℝ), (1 / η) * boundaryMoment K 0 (z / η) * φ z`. -/
def thinLayerPair (K : ℝ → ℝ) (η : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∫ z in Ioi (0 : ℝ), (1 / η) * boundaryMoment K 0 (z / η) * φ z

/-- Asymptotic thin-layer expansion coefficient of order `k` for an even kernel `K`,
expressed via the positive half-line moment:
`((-1 : ℝ) ^ k / (k + 1)!) * ∫ Z in Ioi (0 : ℝ), Z ^ (k + 1) * K Z`. -/
def thinLayerCoeff (K : ℝ → ℝ) (k : ℕ) : ℝ :=
  ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) * ∫ Z in Ioi (0 : ℝ), Z ^ (k + 1) * K Z

/-- Definitional unfolding of `Distribution.tailProfile`. -/
theorem tailProfile_def (K : ℝ → ℝ) (u : ℝ) :
    tailProfile K u = ∫ Z in Iic (-u), K Z := by
  rfl

/-- Definitional unfolding of `Distribution.thinLayerPair`. -/
theorem thinLayerPair_def (K : ℝ → ℝ) (η : ℝ) (φ : ℝ → ℝ) :
    thinLayerPair K η φ = ∫ z in Ioi (0 : ℝ), (1 / η) * boundaryMoment K 0 (z / η) * φ z := by
  rfl

/-- Definitional unfolding of `Distribution.thinLayerCoeff`. -/
theorem thinLayerCoeff_def (K : ℝ → ℝ) (k : ℕ) :
    thinLayerCoeff K k =
      ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) * ∫ Z in Ioi (0 : ℝ), Z ^ (k + 1) * K Z := by
  rfl

@[simp, grind =]
theorem tailProfile_zero_left (u : ℝ) :
    tailProfile (fun _ ↦ 0) u = 0 := by
  simp [tailProfile]

@[simp, grind =]
theorem thinLayerPair_zero_left (η : ℝ) (φ : ℝ → ℝ) :
    thinLayerPair (fun _ ↦ 0) η φ = 0 := by
  simp [thinLayerPair]

@[simp, grind =]
theorem thinLayerPair_zero_right (K : ℝ → ℝ) (η : ℝ) :
    thinLayerPair K η (fun _ ↦ 0) = 0 := by
  simp [thinLayerPair]

@[simp, grind =]
theorem thinLayerCoeff_zero_left (k : ℕ) :
    thinLayerCoeff (fun _ ↦ 0) k = 0 := by
  simp [thinLayerCoeff]

/-- Leading thin-layer coefficient equals the first positive half-line moment
`∫ Z in Ioi (0 : ℝ), Z * K Z`. -/
theorem thinLayerCoeff_zero (K : ℝ → ℝ) :
    thinLayerCoeff K 0 = ∫ Z in Ioi (0 : ℝ), Z * K Z := by
  simp [thinLayerCoeff]

/-- For `u > 0`, the zeroth boundary moment `boundaryMoment K 0 u` coincides with
`tailProfile K u`. -/
theorem boundaryMoment_zero_of_pos (K : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    boundaryMoment K 0 u = tailProfile K u := by
  rw [boundaryMoment_of_pos K 0 hu, tailProfile_def]
  simp

private theorem integral_Ioi_rescaled_mul (f φ : ℝ → ℝ) {η : ℝ} (hη : 0 < η) :
    (∫ z in Ioi (0 : ℝ), (1 / η) * f (z / η) * φ z) =
      ∫ u in Ioi (0 : ℝ), f u * φ (η * u) := by
  let g : ℝ → ℝ := fun u ↦ f u * φ (η * u)
  have hderiv : ∀ z ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun z : ℝ ↦ η⁻¹ * z) η⁻¹ (Ioi 0) z :=
    fun z _ ↦ by simpa using ((hasDerivAt_id z).const_mul η⁻¹).hasDerivWithinAt
  have hinj : InjOn (fun z : ℝ ↦ η⁻¹ * z) (Ioi 0) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ (inv_ne_zero hη.ne') h
  have himg : (fun z : ℝ ↦ η⁻¹ * z) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact mul_pos (inv_pos.mpr hη) hz
    · intro hu
      refine ⟨η * u, mul_pos hη hu, ?_⟩
      field_simp [hη.ne']
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
  rw [himg] at hcov
  rw [hcov]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  dsimp only [g]
  simp [smul_eq_mul, abs_of_pos (inv_pos.mpr hη),
    show η * (η⁻¹ * z) = z by field_simp [hη.ne'],
    show z / η = η⁻¹ * z by ring]
  ring

/-- Rescaling change-of-variables identity for `thinLayerPair`. -/
theorem thinLayerPair_eq_integral_tailProfile (K : ℝ → ℝ) {η : ℝ} (hη : 0 < η) (φ : ℝ → ℝ) :
    thinLayerPair K η φ = ∫ u in Ioi (0 : ℝ), tailProfile K u * φ (η * u) := by
  rw [thinLayerPair_def, ← integral_Ioi_rescaled_mul (tailProfile K) φ hη]
  refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
  rw [boundaryMoment_zero_of_pos K (div_pos hz hη)]

private theorem aestronglyMeasurable_Ioi_of_pow_mul {K : ℝ → ℝ} (m : ℕ)
    (hint : IntegrableOn (fun Z ↦ Z ^ m * K Z) (Ioi 0)) :
    AEStronglyMeasurable K (volume.restrict (Ioi 0)) := by
  have hm : AEStronglyMeasurable (fun Z : ℝ ↦ (Z ^ m)⁻¹) (volume.restrict (Ioi 0)) :=
    (measurable_id.pow_const m).inv.aestronglyMeasurable
  refine (hm.mul hint.aestronglyMeasurable).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with Z (hZ : 0 < Z)
  exact inv_mul_cancel_left₀ (pow_ne_zero m hZ.ne') (K Z)

private theorem setIntegral_Iic_neg_eq_Ici (g : ℝ → ℝ) (u : ℝ) :
    (∫ Z in Iic (-u), g Z) = ∫ Z in Ici u, g (-Z) := by
  have hcomp : (∫ Z in Iic (-u), g (-(-Z))) = ∫ Z in Ioi u, g (-Z) := by
    simp
  have hcongr : (∫ Z in Iic (-u), g Z) = ∫ Z in Iic (-u), g (-(-Z)) :=
    setIntegral_congr_fun measurableSet_Iic fun Z _ ↦ by rw [neg_neg]
  rw [hcongr, hcomp, integral_Ici_eq_integral_Ioi]

private theorem integral_Ioi_mul_setIntegral_Ici {f g : ℝ → ℝ}
    (hf : Measurable f) (hf_loc : ∀ Z > 0, IntegrableOn f (Ioc 0 Z))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hint : IntegrableOn (fun Z ↦ (∫ u in Ioc (0 : ℝ) Z, |f u|) * |g Z|) (Ioi 0)) :
    IntegrableOn (fun u ↦ f u * ∫ Z in Ici u, g Z) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), f u * ∫ Z in Ici u, g Z) =
        ∫ Z in Ioi (0 : ℝ), (∫ u in Ioc (0 : ℝ) Z, f u) * g Z := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  have hS : MeasurableSet S := (isClosed_le continuous_fst continuous_snd).measurableSet
  let F : ℝ × ℝ → ℝ := S.indicator (fun p ↦ f p.1 * g p.2)
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) :=
    (hf.aestronglyMeasurable.comp_fst.mul hg.comp_snd).indicator hS
  have hslice_int : ∀ᵐ Z ∂μ, Integrable (fun u ↦ F (u, Z)) μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with Z (hZ : 0 < Z)
    have hcongr : (fun u ↦ F (u, Z)) =ᵐ[μ] (Ioc 0 Z).indicator (fun u ↦ f u * g Z) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      by_cases huZ : u ≤ Z
      · have h1 : (u, Z) ∈ S := huZ
        have h2 : u ∈ Ioc 0 Z := ⟨hu, huZ⟩
        simp [F, indicator_of_mem h1, indicator_of_mem h2]
      · have h1 : (u, Z) ∉ S := huZ
        have h2 : u ∉ Ioc 0 Z := fun h ↦ huZ h.2
        simp [F, indicator_of_notMem h1, indicator_of_notMem h2]
    rw [integrable_congr hcongr, integrable_indicator_iff measurableSet_Ioc]
    dsimp only [IntegrableOn, μ]
    rw [Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
    exact (hf_loc Z hZ).mul_const (g Z)
  have hnorm_int : Integrable (fun Z ↦ ∫ u, ‖F (u, Z)‖ ∂μ) μ := by
    refine IntegrableOn.congr_fun hint ?_ measurableSet_Ioi
    intro Z (_ : 0 < Z)
    dsimp only
    have hcongr : (fun u ↦ ‖F (u, Z)‖) =ᵐ[μ] (Ioc 0 Z).indicator (fun u ↦ |f u| * |g Z|) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      by_cases huZ : u ≤ Z
      · have h1 : (u, Z) ∈ S := huZ
        have h2 : u ∈ Ioc 0 Z := ⟨hu, huZ⟩
        simp [F, indicator_of_mem h1, indicator_of_mem h2]
      · have h1 : (u, Z) ∉ S := huZ
        have h2 : u ∉ Ioc 0 Z := fun h ↦ huZ h.2
        simp [F, indicator_of_notMem h1, indicator_of_notMem h2]
    rw [integral_congr_ae hcongr, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right Ioc_subset_Ioi_self, integral_mul_const]
  have hF_int : Integrable F (μ.prod μ) :=
    (integrable_prod_iff' hF_meas).2 ⟨hslice_int, hnorm_int⟩
  have hleft_eq : (fun u ↦ ∫ Z, F (u, Z) ∂μ) =ᵐ[μ] (fun u ↦ f u * ∫ Z in Ici u, g Z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hcongr : (fun Z ↦ F (u, Z)) =ᵐ[μ] (Ici u).indicator (fun Z ↦ f u * g Z) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with Z _
      by_cases huZ : u ≤ Z
      · have h1 : (u, Z) ∈ S := huZ
        have h2 : Z ∈ Ici u := huZ
        simp [F, indicator_of_mem h1, indicator_of_mem h2]
      · have h1 : (u, Z) ∉ S := huZ
        have h2 : Z ∉ Ici u := huZ
        simp [F, indicator_of_notMem h1, indicator_of_notMem h2]
    rw [integral_congr_ae hcongr, setIntegral_indicator measurableSet_Ici,
      inter_eq_self_of_subset_right (Ici_subset_Ioi.mpr hu), integral_const_mul]
  have hright_eq : (fun Z ↦ ∫ u, F (u, Z) ∂μ) =ᵐ[μ]
      (fun Z ↦ (∫ u in Ioc (0 : ℝ) Z, f u) * g Z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with Z _
    have hcongr : (fun u ↦ F (u, Z)) =ᵐ[μ] (Ioc 0 Z).indicator (fun u ↦ f u * g Z) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      by_cases huZ : u ≤ Z
      · have h1 : (u, Z) ∈ S := huZ
        have h2 : u ∈ Ioc 0 Z := ⟨hu, huZ⟩
        simp [F, indicator_of_mem h1, indicator_of_mem h2]
      · have h1 : (u, Z) ∉ S := huZ
        have h2 : u ∉ Ioc 0 Z := fun h ↦ huZ h.2
        simp [F, indicator_of_notMem h1, indicator_of_notMem h2]
    rw [integral_congr_ae hcongr, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right Ioc_subset_Ioi_self, integral_mul_const]
  refine ⟨hF_int.integral_prod_left.congr hleft_eq, ?_⟩
  calc
    (∫ u in Ioi (0 : ℝ), f u * ∫ Z in Ici u, g Z)
      = ∫ u, ∫ Z, F (u, Z) ∂μ ∂μ := (integral_congr_ae hleft_eq).symm
    _ = ∫ p, F p ∂(μ.prod μ) := (integral_prod F hF_int).symm
    _ = ∫ Z, ∫ u, F (u, Z) ∂μ ∂μ := integral_prod_symm F hF_int
    _ = ∫ Z in Ioi (0 : ℝ), (∫ u in Ioc (0 : ℝ) Z, f u) * g Z := integral_congr_ae hright_eq

private theorem integrableOn_and_integral_Ioi_pow_mul_tailProfile
    {K : ℝ → ℝ} (hK : Function.Even K) (k : ℕ)
    (hint : IntegrableOn (fun Z ↦ Z ^ (k + 1) * K Z) (Ioi 0)) :
    IntegrableOn (fun u ↦ u ^ k * tailProfile K u) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), u ^ k * tailProfile K u) =
        (1 / (k + 1 : ℝ)) * ∫ Z in Ioi (0 : ℝ), Z ^ (k + 1) * K Z := by
  have htail : ∀ u : ℝ, tailProfile K u = ∫ Z in Ici u, K Z := by
    intro u
    rw [tailProfile_def, setIntegral_Iic_neg_eq_Ici]
    exact setIntegral_congr_fun measurableSet_Ici fun Z _ ↦ hK Z
  have hf : Measurable (fun u : ℝ ↦ u ^ k) := measurable_id.pow_const k
  have hf_loc : ∀ Z > 0, IntegrableOn (fun u : ℝ ↦ u ^ k) (Ioc 0 Z) :=
    fun Z _ ↦ (continuous_id.pow k).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hg : AEStronglyMeasurable K (volume.restrict (Ioi 0)) :=
    aestronglyMeasurable_Ioi_of_pow_mul (k + 1) hint
  have hIoc_pow : ∀ Z > 0, (∫ u in Ioc (0 : ℝ) Z, u ^ k) = Z ^ (k + 1) / (k + 1 : ℝ) := by
    intro Z hZ
    rw [← intervalIntegral.integral_of_le hZ.le, integral_pow, zero_pow (Nat.succ_ne_zero k),
      sub_zero]
  have hint_fub : IntegrableOn (fun Z ↦ (∫ u in Ioc (0 : ℝ) Z, |u ^ k|) * |K Z|) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hint.norm.const_mul (1 / (k + 1 : ℝ))) ?_ measurableSet_Ioi
    intro Z (hZ : 0 < Z)
    dsimp only
    have habs : (∫ u in Ioc (0 : ℝ) Z, |u ^ k|) = ∫ u in Ioc (0 : ℝ) Z, u ^ k := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      exact abs_of_nonneg (pow_nonneg hu.1.le k)
    rw [habs, hIoc_pow Z hZ, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (pow_pos hZ (k + 1))]
    ring
  obtain ⟨hInt, hEq⟩ := integral_Ioi_mul_setIntegral_Ici hf hf_loc hg hint_fub
  simp_rw [← htail] at hInt hEq
  refine ⟨hInt, ?_⟩
  rw [hEq, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun Z (hZ : 0 < Z) ↦ ?_
  rw [hIoc_pow Z hZ]
  ring

/-- Fubini moment identity relating `∫ u in Ioi 0, u ^ k * tailProfile K u` to
`thinLayerCoeff K k`. -/
theorem integral_Ioi_pow_mul_tailProfile {K : ℝ → ℝ} (hK : Function.Even K) (k : ℕ)
    (hint : IntegrableOn (fun Z ↦ Z ^ (k + 1) * K Z) (Ioi 0)) :
    ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * ∫ u in Ioi (0 : ℝ), u ^ k * tailProfile K u =
      thinLayerCoeff K k := by
  obtain ⟨_, hEq⟩ := integrableOn_and_integral_Ioi_pow_mul_tailProfile hK k hint
  rw [hEq, thinLayerCoeff_def, ← mul_assoc]
  congr 1
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k + 1 : ℝ) ≠ 0 := Nat.cast_add_one_ne_zero k
  rw [Nat.factorial_succ]
  push_cast
  field_simp [hfac, hk1]

/-! ### Section 3: Leading-order, higher-order, and full Taylor thin-layer expansions -/

private theorem tendsto_integral_Ioi_mul_comp_mul_nhdsGT_zero {H φ : ℝ → ℝ}
    (hH : IntegrableOn H (Ioi 0)) (hφ : Continuous φ) (hbd : ∃ M : ℝ, ∀ x : ℝ, |φ x| ≤ M) :
    Tendsto (fun η : ℝ ↦ ∫ u in Ioi (0 : ℝ), H u * φ (η * u))
      (𝓝[>] 0) (𝓝 ((∫ u in Ioi (0 : ℝ), H u) * φ 0)) := by
  obtain ⟨M, hM⟩ := hbd
  let F : ℝ → ℝ → ℝ := fun η u ↦ H u * φ (η * u)
  have hmeas : ∀ᶠ η in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F η) (volume.restrict (Ioi 0)) := by
    refine Filter.Eventually.of_forall fun _ ↦ ?_
    exact hH.aestronglyMeasurable.mul
      (hφ.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hbound : ∀ η : ℝ, ∀ᵐ u ∂(volume.restrict (Ioi 0)), ‖F η u‖ ≤ ‖H u‖ * M := by
    intro η
    refine ae_of_all _ fun u ↦ ?_
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM (η * u)) (abs_nonneg (H u))
  have hlim : ∀ᵐ u ∂(volume.restrict (Ioi 0)),
      Tendsto (fun η : ℝ ↦ F η u) (𝓝[>] 0) (𝓝 (H u * φ 0)) := by
    refine ae_of_all _ fun u ↦ ?_
    have hmul : Tendsto (fun η : ℝ ↦ η * u) (𝓝[>] 0) (𝓝 (0 * u)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const u
    rw [zero_mul] at hmul
    exact tendsto_const_nhds.mul ((hφ.tendsto 0).comp hmul)
  have htend := tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ ‖H u‖ * M) hmeas (Filter.Eventually.of_forall hbound) (hH.norm.mul_const M) hlim
  simpa [F, integral_mul_const] using htend

/-- Higher-order rescaled boundary-moment limit as `η → 0⁺` for bounded continuous test
functions. -/
theorem tendsto_boundaryMoment_rescaled_nhdsGT_zero_of_bounded
    {K : ℝ → ℝ} (hK : Function.Even K) (n : ℕ)
    (hint : IntegrableOn (fun Z ↦ Z ^ (n + 1) * K Z) (Ioi 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hbd : ∃ M : ℝ, ∀ x : ℝ, |φ x| ≤ M) :
    Tendsto (fun η : ℝ ↦ ∫ z in Ioi (0 : ℝ), (1 / η) * boundaryMoment K n (z / η) * φ z)
      (𝓝[>] 0)
      (𝓝 (((-1 : ℝ) ^ n / (n.factorial : ℝ)) *
        (∫ Z in Ioi (0 : ℝ), Z ^ (n + 1) * K Z) * φ 0)) := by
  have hf : Measurable (fun _ : ℝ ↦ (1 : ℝ)) := measurable_const
  have hf_loc : ∀ Z > 0, IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 Z) :=
    fun _ _ ↦ integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hg : AEStronglyMeasurable (fun Z : ℝ ↦ Z ^ n * K Z) (volume.restrict (Ioi 0)) := by
    have hm : AEStronglyMeasurable (fun Z : ℝ ↦ Z⁻¹) (volume.restrict (Ioi 0)) :=
      measurable_inv.aestronglyMeasurable
    refine (hm.mul hint.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with Z (hZ : 0 < Z)
    dsimp only [Pi.mul_apply]
    rw [pow_succ']
    field_simp [hZ.ne']
  have hIoc_one : ∀ Z > 0, (∫ _ in Ioc (0 : ℝ) Z, (1 : ℝ)) = Z := by
    intro Z hZ
    simp [hZ.le]
  have hint_fub : IntegrableOn
      (fun Z ↦ (∫ _ in Ioc (0 : ℝ) Z, |(1 : ℝ)|) * |Z ^ n * K Z|) (Ioi 0) := by
    refine IntegrableOn.congr_fun hint.norm ?_ measurableSet_Ioi
    intro Z (hZ : 0 < Z)
    dsimp only
    simp only [abs_one]
    rw [hIoc_one Z hZ, Real.norm_eq_abs, pow_succ', mul_assoc, abs_mul, abs_of_pos hZ]
  obtain ⟨hInt_set, hEq_set⟩ := integral_Ioi_mul_setIntegral_Ici hf hf_loc hg hint_fub
  have hbdry_eq : ∀ u > 0, boundaryMoment K n u =
      ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * ∫ Z in Ici u, Z ^ n * K Z := by
    intro u hu
    rw [boundaryMoment_of_pos K n hu, setIntegral_Iic_neg_eq_Ici]
    have hcongr : (∫ Z in Ici u, (-Z) ^ n * K (-Z)) =
        (-1 : ℝ) ^ n * ∫ Z in Ici u, Z ^ n * K Z := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ici fun Z _ ↦ ?_
      rw [neg_pow, hK Z]
      ring
    rw [hcongr]
    ring
  have hInt_bdry : IntegrableOn (boundaryMoment K n) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hInt_set.const_mul ((-1 : ℝ) ^ n / (n.factorial : ℝ)))
      ?_ measurableSet_Ioi
    intro u (hu : 0 < u)
    simpa using (hbdry_eq u hu).symm
  have hEq_bdry : (∫ u in Ioi (0 : ℝ), boundaryMoment K n u) =
      ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * ∫ Z in Ioi (0 : ℝ), Z ^ (n + 1) * K Z := by
    have hcongr : (∫ u in Ioi (0 : ℝ), boundaryMoment K n u) =
        ((-1 : ℝ) ^ n / (n.factorial : ℝ)) *
          ∫ u in Ioi (0 : ℝ), (1 : ℝ) * ∫ Z in Ici u, Z ^ n * K Z := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      simp [hbdry_eq u hu]
    rw [hcongr, hEq_set]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun Z (hZ : 0 < Z) ↦ ?_
    rw [hIoc_one Z hZ, ← mul_assoc, ← pow_succ']
  have htend := tendsto_integral_Ioi_mul_comp_mul_nhdsGT_zero hInt_bdry hφ hbd
  rw [hEq_bdry] at htend
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  exact (integral_Ioi_rescaled_mul (boundaryMoment K n) φ hη).symm

/-- Higher-order rescaled boundary-moment limit as `η → 0⁺` for compactly supported continuous
test functions. -/
theorem tendsto_boundaryMoment_rescaled_nhdsGT_zero
    {K : ℝ → ℝ} (hK : Function.Even K) (n : ℕ)
    (hint : IntegrableOn (fun Z ↦ Z ^ (n + 1) * K Z) (Ioi 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    Tendsto (fun η : ℝ ↦ ∫ z in Ioi (0 : ℝ), (1 / η) * boundaryMoment K n (z / η) * φ z)
      (𝓝[>] 0)
      (𝓝 (((-1 : ℝ) ^ n / (n.factorial : ℝ)) *
        (∫ Z in Ioi (0 : ℝ), Z ^ (n + 1) * K Z) * φ 0)) :=
  tendsto_boundaryMoment_rescaled_nhdsGT_zero_of_bounded hK n hint hφ
    (exists_bound_of_continuous_hasCompactSupport hφ hsupp)

/-- Leading-order distributional convergence `thinLayerPair K η φ → thinLayerCoeff K 0 * φ 0` as
`η → 0⁺` for bounded continuous test functions. -/
theorem tendsto_thinLayerPair_nhdsGT_zero_of_bounded
    {K : ℝ → ℝ} (hK : Function.Even K)
    (hint : IntegrableOn (fun Z ↦ Z * K Z) (Ioi 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hbd : ∃ M : ℝ, ∀ x : ℝ, |φ x| ≤ M) :
    Tendsto (fun η : ℝ ↦ thinLayerPair K η φ) (𝓝[>] 0) (𝓝 (thinLayerCoeff K 0 * φ 0)) := by
  have hint1 : IntegrableOn (fun Z ↦ Z ^ (0 + 1) * K Z) (Ioi 0) := by
    simpa using hint
  have htend := tendsto_boundaryMoment_rescaled_nhdsGT_zero_of_bounded hK 0 hint1 hφ hbd
  have hcoeff : ((-1 : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ)) *
      (∫ Z in Ioi (0 : ℝ), Z ^ (0 + 1) * K Z) = thinLayerCoeff K 0 := by
    rw [thinLayerCoeff_def]
    simp
  rw [hcoeff] at htend
  exact htend

/-- Leading-order distributional convergence `thinLayerPair K η φ → thinLayerCoeff K 0 * φ 0` as
`η → 0⁺` for compactly supported continuous test functions. -/
theorem tendsto_thinLayerPair_nhdsGT_zero
    {K : ℝ → ℝ} (hK : Function.Even K)
    (hint : IntegrableOn (fun Z ↦ Z * K Z) (Ioi 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    Tendsto (fun η : ℝ ↦ thinLayerPair K η φ) (𝓝[>] 0) (𝓝 (thinLayerCoeff K 0 * φ 0)) :=
  tendsto_thinLayerPair_nhdsGT_zero_of_bounded hK hint hφ
    (exists_bound_of_continuous_hasCompactSupport hφ hsupp)

private theorem tsupport_iteratedDeriv_subset_self (n : ℕ) (φ : ℝ → ℝ) :
    tsupport (iteratedDeriv n φ) ⊆ tsupport φ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact (closure_minimal support_deriv_subset isClosed_closure).trans ih

private theorem exists_taylor_remainder_bound_nonneg {φ : ℝ → ℝ} (N : ℕ)
    (hφ : ContDiff ℝ (N + 1) φ) (hsupp : HasCompactSupport φ) :
    ∃ M ≥ 0, ∀ x : ℝ, 0 ≤ x →
      |φ x - ∑ k ∈ Finset.range (N + 1),
        ((k.factorial : ℝ)⁻¹ * x ^ k) * iteratedDeriv k φ 0| ≤ M * x ^ (N + 1) := by
  have hcont_d : Continuous (iteratedDeriv (N + 1) φ) :=
    hφ.continuous_iteratedDeriv (N + 1) le_rfl
  have hsupp_d : HasCompactSupport (iteratedDeriv (N + 1) φ) :=
    hsupp.mono' ((subset_tsupport _).trans (tsupport_iteratedDeriv_subset_self (N + 1) φ))
  obtain ⟨M₀, hM₀⟩ := exists_bound_of_continuous_hasCompactSupport hcont_d hsupp_d
  let M : ℝ := max M₀ 0 / ((N + 1).factorial : ℝ)
  refine ⟨M, div_nonneg (le_max_right M₀ 0) (Nat.cast_nonneg _), fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Finset.sum_range_succ']
  · obtain ⟨x', _, hx'⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (x := x) (x₀ := 0) hx_pos.ne hφ.contDiffOn
    have htay : taylorWithinEval φ N (uIcc 0 x) 0 x =
        ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℝ)⁻¹ * x ^ k) * iteratedDeriv k φ 0 := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hcd : ContDiffAt ℝ k φ 0 :=
        hφ.contDiffAt.of_le (by exact_mod_cast hk_le.trans (Nat.le_succ N))
      have hid : iteratedDerivWithin k φ (uIcc 0 x) 0 = iteratedDeriv k φ 0 := by
        rw [uIcc_of_le hx]
        exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx_pos) hcd
          (left_mem_Icc.mpr hx)
      rw [hid, sub_zero, smul_eq_mul]
    rw [htay, sub_zero] at hx'
    have hfac_pos : (0 : ℝ) < ((N + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (N + 1))
    rw [hx', abs_div, abs_mul, abs_pow, abs_of_pos hx_pos, abs_of_pos hfac_pos]
    have hbd : |iteratedDeriv (N + 1) φ x'| ≤ max M₀ 0 :=
      (hM₀ x').trans (le_max_left M₀ 0)
    calc
      |iteratedDeriv (N + 1) φ x'| * x ^ (N + 1) / ((N + 1).factorial : ℝ)
        ≤ max M₀ 0 * x ^ (N + 1) / ((N + 1).factorial : ℝ) := by
          gcongr
      _ = M * x ^ (N + 1) := by
          simp only [M]
          ring

/-- Full Taylor distributional asymptotic expansion of order `N + 1` for `thinLayerPair K η φ`
as `η → 0⁺`, assuming `K` is even and measurable on `(0, ∞)` with finite moments up to order
`N + 2`. -/
theorem exists_thinLayerPair_taylor_expansion
    {K : ℝ → ℝ} (hK : Function.Even K)
    (hKm : AEStronglyMeasurable K (volume.restrict (Ioi 0))) (N : ℕ)
    (hint : ∀ m ≤ N + 1, IntegrableOn (fun Z ↦ |Z| ^ (m + 1) * |K Z|) (Ioi 0))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (N + 1) φ) (hsupp : HasCompactSupport φ) :
    ∃ C ≥ 0, ∃ η₀ > 0, ∀ η ∈ Ioo (0 : ℝ) η₀,
      |thinLayerPair K η φ -
        ∑ k ∈ Finset.range (N + 1),
          η ^ k * (-1 : ℝ) ^ k * thinLayerCoeff K k * iteratedDeriv k φ 0| ≤
        C * η ^ (N + 1) := by
  have hint_signed : ∀ m ≤ N + 1, IntegrableOn (fun Z ↦ Z ^ (m + 1) * K Z) (Ioi 0) := by
    intro m hm
    refine (hint m hm).mono' ((measurable_id.pow_const (m + 1)).aestronglyMeasurable.mul hKm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with Z _
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hint_abs : ∀ m ≤ N + 1, IntegrableOn (fun Z ↦ Z ^ (m + 1) * |K Z|) (Ioi 0) := by
    intro m hm
    refine IntegrableOn.congr_fun (hint m hm) ?_ measurableSet_Ioi
    intro Z (hZ : 0 < Z)
    dsimp only
    rw [abs_of_pos hZ]
  have hmom_signed : ∀ k ≤ N,
      IntegrableOn (fun u ↦ u ^ k * tailProfile K u) (Ioi 0) ∧
        (∫ u in Ioi (0 : ℝ), u ^ k * tailProfile K u) =
          (k.factorial : ℝ) * (-1 : ℝ) ^ k * thinLayerCoeff K k := by
    intro k hk
    obtain ⟨hInt, _⟩ := integrableOn_and_integral_Ioi_pow_mul_tailProfile hK k
      (hint_signed k (hk.trans (Nat.le_succ N)))
    have hId := integral_Ioi_pow_mul_tailProfile hK k (hint_signed k (hk.trans (Nat.le_succ N)))
    refine ⟨hInt, ?_⟩
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmul : (k.factorial : ℝ) * (-1 : ℝ) ^ k *
        (((-1 : ℝ) ^ k / (k.factorial : ℝ)) * ∫ u in Ioi (0 : ℝ), u ^ k * tailProfile K u) =
        (k.factorial : ℝ) * (-1 : ℝ) ^ k * thinLayerCoeff K k := by
      rw [hId]
    have hcancel : (k.factorial : ℝ) * (-1 : ℝ) ^ k *
        (((-1 : ℝ) ^ k / (k.factorial : ℝ)) * ∫ u in Ioi (0 : ℝ), u ^ k * tailProfile K u) =
        ∫ u in Ioi (0 : ℝ), u ^ k * tailProfile K u := by
      calc
        (k.factorial : ℝ) * (-1 : ℝ) ^ k *
            (((-1 : ℝ) ^ k / (k.factorial : ℝ)) * ∫ u in Ioi (0 : ℝ), u ^ k * tailProfile K u)
          = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
              ((k.factorial : ℝ) / (k.factorial : ℝ)) *
              ∫ u in Ioi (0 : ℝ), u ^ k * tailProfile K u := by ring
        _ = ∫ u in Ioi (0 : ℝ), u ^ k * tailProfile K u := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, div_self hfac, one_mul,
              one_mul]
    exact hcancel.symm.trans hmul
  obtain ⟨htail_int0, _⟩ := hmom_signed 0 (Nat.zero_le N)
  have htail_int : IntegrableOn (tailProfile K) (Ioi 0) := by
    simpa using htail_int0
  have hK_abs_even : Function.Even (fun Z ↦ |K Z|) := fun Z ↦ by simp [hK Z]
  obtain ⟨htail_abs_int, _⟩ :=
    integrableOn_and_integral_Ioi_pow_mul_tailProfile hK_abs_even (N + 1)
      (hint_abs (N + 1) le_rfl)
  obtain ⟨Mφ, hMφ⟩ := exists_bound_of_continuous_hasCompactSupport hφ.continuous hsupp
  obtain ⟨M, hM_nonneg, hM_rem⟩ := exists_taylor_remainder_bound_nonneg N hφ hsupp
  let C : ℝ := M * ∫ u in Ioi (0 : ℝ), u ^ (N + 1) * tailProfile (fun Z ↦ |K Z|) u
  have htail_abs_nonneg : ∀ u > 0, 0 ≤ tailProfile (fun Z ↦ |K Z|) u := by
    intro u _
    rw [tailProfile_def]
    exact setIntegral_nonneg measurableSet_Iic fun Z _ ↦ abs_nonneg (K Z)
  have hC_nonneg : 0 ≤ C := by
    refine mul_nonneg hM_nonneg (setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_)
    exact mul_nonneg (pow_nonneg hu.le (N + 1)) (htail_abs_nonneg u hu)
  refine ⟨C, hC_nonneg, 1, zero_lt_one, fun η ⟨hη_pos, _⟩ ↦ ?_⟩
  rw [thinLayerPair_eq_integral_tailProfile K hη_pos φ]
  let P : ℝ → ℝ := fun x ↦
    ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℝ)⁻¹ * x ^ k) * iteratedDeriv k φ 0
  have hP_int_eval : IntegrableOn (fun u ↦ tailProfile K u * P (η * u)) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), tailProfile K u * P (η * u)) =
        ∑ k ∈ Finset.range (N + 1),
          η ^ k * (-1 : ℝ) ^ k * thinLayerCoeff K k * iteratedDeriv k φ 0 := by
    let term : ℕ → ℝ → ℝ := fun k u ↦
      ((k.factorial : ℝ)⁻¹ * η ^ k * iteratedDeriv k φ 0) * (u ^ k * tailProfile K u)
    have hsum_eq : ∀ s : Finset ℕ,
        (fun u ↦ tailProfile K u * ∑ k ∈ s, ((k.factorial : ℝ)⁻¹ * (η * u) ^ k) *
          iteratedDeriv k φ 0) = fun u ↦ ∑ k ∈ s, term k u := by
      intro s
      ext u
      simp only [term, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow]
      ring
    suffices h : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ N) →
        IntegrableOn (fun u ↦ ∑ k ∈ s, term k u) (Ioi 0) ∧
          (∫ u in Ioi (0 : ℝ), ∑ k ∈ s, term k u) =
            ∑ k ∈ s, η ^ k * (-1 : ℝ) ^ k * thinLayerCoeff K k * iteratedDeriv k φ 0 by
      obtain ⟨hInt, hEq⟩ := h (Finset.range (N + 1)) fun k hk ↦
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine ⟨?_, ?_⟩
      · convert hInt using 1
        exact hsum_eq (Finset.range (N + 1))
      · convert hEq using 1
        congr 1
        exact hsum_eq (Finset.range (N + 1))
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.forall_mem_insert] at hs
      obtain ⟨hInt_s, hEq_s⟩ := ih hs.2
      have hInt_k : IntegrableOn (term k) (Ioi 0) :=
        (hmom_signed k hs.1).1.const_mul _
      simp only [Finset.sum_insert hk]
      refine ⟨hInt_k.add hInt_s, ?_⟩
      rw [integral_add hInt_k hInt_s, hEq_s]
      congr 1
      simp only [term, integral_const_mul, (hmom_signed k hs.1).2]
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hfac]
  obtain ⟨hP_int, hP_eval⟩ := hP_int_eval
  have hφ_int : IntegrableOn (fun u ↦ tailProfile K u * φ (η * u)) (Ioi 0) := by
    refine htail_int.norm.mul_const Mφ |>.mono'
      (htail_int.aestronglyMeasurable.mul
        (hφ.continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hMφ (η * u)) (abs_nonneg (tailProfile K u))
  rw [← hP_eval, ← integral_sub hφ_int hP_int]
  have htail_le : ∀ u > 0, |tailProfile K u| ≤ tailProfile (fun Z ↦ |K Z|) u := by
    intro u _
    rw [tailProfile_def, tailProfile_def, setIntegral_Iic_neg_eq_Ici, setIntegral_Iic_neg_eq_Ici]
    have hcongr1 : (∫ Z in Ici u, K (-Z)) = ∫ Z in Ici u, K Z :=
      setIntegral_congr_fun measurableSet_Ici fun Z _ ↦ hK Z
    have hcongr2 : (∫ Z in Ici u, |K (-Z)|) = ∫ Z in Ici u, |K Z| :=
      setIntegral_congr_fun measurableSet_Ici fun Z _ ↦ by rw [hK Z]
    rw [hcongr1, hcongr2]
    exact norm_integral_le_integral_norm K
  have hpt : ∀ u ∈ Ioi (0 : ℝ),
      ‖tailProfile K u * φ (η * u) - tailProfile K u * P (η * u)‖ ≤
        (M * η ^ (N + 1)) * (u ^ (N + 1) * tailProfile (fun Z ↦ |K Z|) u) := by
    intro u (hu : 0 < u)
    rw [← mul_sub, norm_mul, Real.norm_eq_abs]
    have h1 : |tailProfile K u| ≤ tailProfile (fun Z ↦ |K Z|) u := htail_le u hu
    have h2 : ‖φ (η * u) - P (η * u)‖ ≤ M * (η * u) ^ (N + 1) :=
      Real.norm_eq_abs _ ▸ hM_rem (η * u) (mul_pos hη_pos hu).le
    calc
      |tailProfile K u| * ‖φ (η * u) - P (η * u)‖
        ≤ tailProfile (fun Z ↦ |K Z|) u * (M * (η * u) ^ (N + 1)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (htail_abs_nonneg u hu)
      _ = (M * η ^ (N + 1)) * (u ^ (N + 1) * tailProfile (fun Z ↦ |K Z|) u) := by
          rw [mul_pow]
          ring
  calc
    |(∫ u in Ioi (0 : ℝ), tailProfile K u * φ (η * u) - tailProfile K u * P (η * u))|
      = ‖∫ u in Ioi (0 : ℝ), tailProfile K u * φ (η * u) - tailProfile K u * P (η * u)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ u in Ioi (0 : ℝ), ‖tailProfile K u * φ (η * u) - tailProfile K u * P (η * u)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi (0 : ℝ),
          (M * η ^ (N + 1)) * (u ^ (N + 1) * tailProfile (fun Z ↦ |K Z|) u) :=
        setIntegral_mono_on (hφ_int.sub hP_int).norm (htail_abs_int.const_mul _)
          measurableSet_Ioi hpt
    _ = C * η ^ (N + 1) := by
        rw [integral_const_mul]
        simp only [C]
        ring

/-- Full Taylor distributional asymptotic expansion of order `N + 1` for `thinLayerPair K η φ`
as `η → 0⁺` from signed moment integrability on `(0, ∞)`. -/
theorem exists_thinLayerPair_taylor_expansion_of_integrableOn
    {K : ℝ → ℝ} (hK : Function.Even K) (N : ℕ)
    (hint : ∀ m ≤ N + 1, IntegrableOn (fun Z ↦ Z ^ (m + 1) * K Z) (Ioi 0))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (N + 1) φ) (hsupp : HasCompactSupport φ) :
    ∃ C ≥ 0, ∃ η₀ > 0, ∀ η ∈ Ioo (0 : ℝ) η₀,
      |thinLayerPair K η φ -
        ∑ k ∈ Finset.range (N + 1),
          η ^ k * (-1 : ℝ) ^ k * thinLayerCoeff K k * iteratedDeriv k φ 0| ≤
        C * η ^ (N + 1) := by
  have hKm : AEStronglyMeasurable K (volume.restrict (Ioi 0)) :=
    aestronglyMeasurable_Ioi_of_pow_mul 1 (hint 0 (Nat.zero_le (N + 1)))
  have hint_abs : ∀ m ≤ N + 1, IntegrableOn (fun Z ↦ |Z| ^ (m + 1) * |K Z|) (Ioi 0) := by
    intro m hm
    refine IntegrableOn.congr_fun (hint m hm).norm ?_ measurableSet_Ioi
    intro Z _
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact exists_thinLayerPair_taylor_expansion hK hKm N hint_abs hφ hsupp

/-! ### Section 4: Thin-layer asymptotics for the symmetric exponential kernel -/

/-- Explicit tail profile of `expKernel A ℓ`:
`tailProfile (expKernel A ℓ) u = A * Real.exp (-u / ℓ)` for `u ≥ 0`, `ℓ > 0`. -/
theorem tailProfile_expKernel (A : ℝ) {ℓ u : ℝ} (hℓ : 0 < ℓ) (hu : 0 ≤ u) :
    tailProfile (expKernel A ℓ) u = A * Real.exp (-u / ℓ) := by
  rw [tailProfile_def, setIntegral_Iic_neg_eq_Ici, integral_Ici_eq_integral_Ioi]
  have hcongr : (∫ Z in Ioi u, expKernel A ℓ (-Z)) =
      (A / ℓ) * ∫ Z in Ioi u, Real.exp ((-ℓ⁻¹) * Z) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun Z (hZ : u < Z) ↦ ?_
    have hZ_pos : 0 < Z := lt_of_le_of_lt hu hZ
    rw [even_expKernel A ℓ Z, expKernel_def, abs_of_pos hZ_pos,
      show -Z / ℓ = (-ℓ⁻¹) * Z by ring]
  rw [hcongr, integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hℓ)) u,
    show (-ℓ⁻¹) * u = -u / ℓ by ring]
  have hℓ_ne : ℓ ≠ 0 := hℓ.ne'
  field_simp [hℓ_ne]

/-- Explicit thin-layer expansion coefficients of `expKernel A ℓ`:
`thinLayerCoeff (expKernel A ℓ) k = (-1 : ℝ) ^ k * A * ℓ ^ (k + 1)` for all `k : ℕ`. -/
theorem thinLayerCoeff_expKernel (A : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (k : ℕ) :
    thinLayerCoeff (expKernel A ℓ) k = (-1 : ℝ) ^ k * A * ℓ ^ (k + 1) := by
  rw [thinLayerCoeff_def, integral_Ioi_pow_mul_expKernel A hℓ (k + 1)]
  have hfac : ((k + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
  field_simp [hfac]

/-- Explicit leading-order thin-layer coefficient of `expKernel A ℓ`:
`thinLayerCoeff (expKernel A ℓ) 0 = A * ℓ`. -/
theorem thinLayerCoeff_expKernel_zero (A : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    thinLayerCoeff (expKernel A ℓ) 0 = A * ℓ := by
  simpa using thinLayerCoeff_expKernel A hℓ 0

/-- Leading-order thin-layer convergence for `expKernel A ℓ`. -/
theorem tendsto_thinLayerPair_expKernel_nhdsGT_zero (A : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    Tendsto (fun η : ℝ ↦ thinLayerPair (expKernel A ℓ) η φ) (𝓝[>] 0) (𝓝 (A * ℓ * φ 0)) := by
  have hint : IntegrableOn (fun Z ↦ Z * expKernel A ℓ Z) (Ioi 0) := by
    simpa using integrableOn_pow_mul_expKernel_Ioi A hℓ 1
  simpa [thinLayerCoeff_expKernel_zero A hℓ] using
    tendsto_thinLayerPair_nhdsGT_zero (even_expKernel A ℓ) hint hφ hsupp

/-- Full Taylor distributional asymptotic expansion for `expKernel A ℓ`. -/
theorem exists_thinLayerPair_taylor_expansion_expKernel (A : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (N : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ (N + 1) φ) (hsupp : HasCompactSupport φ) :
    ∃ C ≥ 0, ∃ η₀ > 0, ∀ η ∈ Ioo (0 : ℝ) η₀,
      |thinLayerPair (expKernel A ℓ) η φ -
        ∑ k ∈ Finset.range (N + 1),
          η ^ k * A * ℓ ^ (k + 1) * iteratedDeriv k φ 0| ≤
        C * η ^ (N + 1) := by
  obtain ⟨C, hC, η₀, hη₀, hbound⟩ := exists_thinLayerPair_taylor_expansion_of_integrableOn
    (even_expKernel A ℓ) N (fun m _ ↦ integrableOn_pow_mul_expKernel_Ioi A hℓ (m + 1)) hφ hsupp
  refine ⟨C, hC, η₀, hη₀, fun η hη ↦ ?_⟩
  have hterm : (∑ k ∈ Finset.range (N + 1),
      η ^ k * (-1 : ℝ) ^ k * thinLayerCoeff (expKernel A ℓ) k * iteratedDeriv k φ 0) =
      ∑ k ∈ Finset.range (N + 1), η ^ k * A * ℓ ^ (k + 1) * iteratedDeriv k φ 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [thinLayerCoeff_expKernel A hℓ k]
    calc
      η ^ k * (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * A * ℓ ^ (k + 1)) * iteratedDeriv k φ 0
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (η ^ k * A * ℓ ^ (k + 1) * iteratedDeriv k φ 0) := by
          ring
      _ = η ^ k * A * ℓ ^ (k + 1) * iteratedDeriv k φ 0 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [← hterm]
  exact hbound η hη

end Distribution
