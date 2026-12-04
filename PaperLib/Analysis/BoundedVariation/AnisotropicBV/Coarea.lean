module

public import PaperLib.Analysis.BoundedVariation.AnisotropicBV.ReshetnyakRepresentation
public import PaperLib.Analysis.BoundedVariation.TruncationLebesgue

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Analysis.BoundedVariation.Truncation
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Subtype
import TauCeti.Topology.MetricSpace.ProperSpace
import TauCeti.Topology.Sets.Opens

/-!
# Anisotropic Fleming–Rishel Coarea, Submodularity, and Stampacchia Splitting

This module establishes the anisotropic Fleming–Rishel coarea formula on open subsets `Ω` of
finite-dimensional real inner-product spaces `E`, almost-everywhere level-set polar alignment,
submodularity of anisotropic perimeter, Stampacchia truncation splitting into absolutely continuous
and singular parts, and explicit two-dimensional non-isotropic perimeter witnesses.

## Main declarations

* `PaperLib.AnisotropicBV.polarDensity_comp_inclusion`,
  `PaperLib.AnisotropicBV.ae_polarDensity_indicator_setOf_lt_eq_of_ne_top`,
  `PaperLib.AnisotropicBV.ae_polarDensity_indicator_setOf_lt_eq`,
  `PaperLib.AnisotropicBV.anisotropicTotalVariationOn_eq_lintegral_anisotropicPerimeter`,
  `PaperLib.AnisotropicBV.ae_anisotropicPerimeter_setOf_lt_lt_top`,
  `PaperLib.AnisotropicBV.anisotropicPerimeter_union_add_inter_le`:
  restriction compatibility of polar density, measure-level polar alignment of superlevel sets,
  the anisotropic Fleming–Rishel coarea formula on `L¹_loc(Ω)`, almost-everywhere level finiteness,
  and submodularity of anisotropic perimeter.
* `PaperLib.AnisotropicBV.setLIntegral_acDerivativeDensity_max_const_anisotropic`,
  `PaperLib.AnisotropicBV.lintegral_acDerivativeDensity_max_const_anisotropic`,
  `PaperLib.AnisotropicBV.setLIntegral_acDerivativeDensity_max_min_const_anisotropic`,
  `PaperLib.AnisotropicBV.polarDensity_max_const_ae`,
  `PaperLib.AnisotropicBV.anisotropicSingularVariationOn_max_const_antitone`,
  `PaperLib.AnisotropicBV.anisotropicSingularVariationOn_max_const_le`,
  `PaperLib.AnisotropicBV.anisotropicTotalVariationOn_max_const_eq_setLIntegral_add_singular`,
  `PaperLib.AnisotropicBV.setLIntegral_band_anisotropic_le_sub`,
  `PaperLib.AnisotropicBV.exists_anisotropicPerimeter_ne_perimeter_fin_two`:
  Stampacchia truncation splitting, singular monotonicity, level-band gradient bounds, and
  explicit two-dimensional directional anisotropy witnesses for
  `HypersurfaceRigidity.anisotropicEllipsoidNorm`.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Filter TestFunction Set Metric Module
open scoped ENNReal NNReal Distributions Topology RealInnerProductSpace Pointwise symmDiff

namespace PaperLib.AnisotropicBV

open TauCeti

/-! ### Section 1: Anisotropic Fleming–Rishel Coarea and Submodularity -/

section AnisotropicCoarea

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {H : E → ℝ} {μ : Measure E} {Ω : Opens E} {u : E → ℝ} {F F' : Set E}

section BorelHaar

variable [BorelSpace E]

/-- Restriction of `polarDensity` along an open inclusion `U ≤ Ω` for locally BV `u`. -/
theorem polarDensity_comp_inclusion {U : Opens E} (hU : U ≤ Ω) (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ W : Opens E, K ⊆ (W : Set E) ∧ totalVariationOn μ W u ≠ ∞) :
    (fun y : U ↦ polarDensity μ Ω u (inclusion (SetLike.coe_subset_coe.mpr hU) y)) =ᵐ[
      variationMeasure μ U u] polarDensity μ U u := by
  have := U.isOpen.locallyCompactSpace; have := Ω.isOpen.locallyCompactSpace
  let ι : U → Ω := inclusion (SetLike.coe_subset_coe.mpr hU)
  let τ : U → E := fun y ↦ polarDensity μ Ω u (ι y)
  have huU : LocallyIntegrableOn u U μ := hu.mono_set hU
  have hfinU : ∀ K, IsCompact K → K ⊆ U →
      ∃ W : Opens E, K ⊆ (W : Set E) ∧ totalVariationOn μ W u ≠ ∞ :=
    fun K hK hKU ↦ hfin K hK (hKU.trans hU)
  have hmap := map_inclusion_variationMeasure hu hfin hU
  have hτ1 : ∀ᵐ y ∂variationMeasure μ U u, ‖τ y‖ = 1 := by
    rw [ae_iff, show {y : U | ¬‖τ y‖ = 1} = ι ⁻¹' {z : Ω | ‖polarDensity μ Ω u z‖ = 1}ᶜ from rfl,
      ← Measure.map_apply (continuous_inclusion _).measurable
        (measurableSet_eq_fun measurable_polarDensity.norm measurable_const).compl,
      hmap, Measure.restrict_apply' (U.isOpen.preimage continuous_subtype_val).measurableSet]
    exact measure_mono_null inter_subset_left (ae_iff.mp (ae_norm_polarDensity_eq_one hu hfin))
  have hτ_loc : LocallyIntegrable τ (variationMeasure μ U u) :=
    locallyIntegrable_iff.2 fun K hK ↦ Measure.integrableOn_of_bounded hK.measure_lt_top.ne
      (measurable_polarDensity.comp (continuous_inclusion _).measurable).aestronglyMeasurable
      (M := 1) (ae_restrict_of_ae (hτ1.mono fun _ hy ↦ hy.le))
  refine ae_eq_polarDensity huU hfinU hτ_loc fun φ ↦ ?_
  let φΩ : 𝓓(Ω, E) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hU⟩
  have hdiv (x : E) : divergenceCLM φ x = divergenceCLM φΩ x := by simp [φΩ]
  simp_rw [hdiv]
  rw [integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hu hfin φΩ]; congr 1
  have hsupp : ∫ z : Ω, ⟪φΩ z, polarDensity μ Ω u z⟫ ∂variationMeasure μ Ω u =
      ∫ z in ((↑) : Ω → E) ⁻¹' (U : Set E), ⟪φ z, polarDensity μ Ω u z⟫
        ∂variationMeasure μ Ω u :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      have h0 : (φ : E → E) (z : E) = 0 :=
        image_eq_zero_of_notMem_tsupport fun ht ↦ hz (φ.tsupport_subset ht)
      simp [φΩ, h0]).symm
  have hincl : AEMeasurable ι (variationMeasure μ U u) := (continuous_inclusion _).aemeasurable
  rw [hsupp, ← hmap, integral_map hincl
    (f := fun z : Ω ↦ ⟪(φ : E → E) z, polarDensity μ Ω u z⟫)
    (continuous_inner.measurable.comp
      ((by fun_prop : Continuous fun z : Ω ↦ (φ : E → E) z).measurable.prodMk
        measurable_polarDensity)).aestronglyMeasurable]

private lemma integrable_integral_divergenceCLM_indicator [μ.IsAddHaarMeasure]
    (hu : LocallyIntegrableOn u Ω μ) (φ : 𝓓(Ω, E)) :
    Integrable
      (fun t : ℝ ↦ ∫ x : E, divergenceCLM φ x * {x | t < u x}.indicator 1 x ∂μ) volume := by
  have hu_m : AEMeasurable u (μ.restrict Ω) := hu.aestronglyMeasurable.aemeasurable
  have hf_int : Integrable (divergenceCLM φ) (μ.restrict Ω) :=
    ((divergenceCLM φ).integrable ((locallyIntegrable_const 1).locallyIntegrableOn _)).integrableOn
  have hrestrict (w : E → ℝ) :
      ∫ x, divergenceCLM φ x * w x ∂μ = ∫ x in Ω, divergenceCLM φ x * w x ∂μ := by
    simpa only [smul_eq_mul] using (setIntegral_smul_eq_integral_smul (μ := μ) (w := w)
      (divergenceCLM φ)).symm
  have hf0 : ∫ x in Ω, divergenceCLM φ x ∂μ = 0 := by
    simpa using (hrestrict 1).symm.trans (by simpa using integral_divergenceCLM_eq_zero (μ := μ) φ)
  let G : E × ℝ → ℝ := fun p ↦
    divergenceCLM φ p.1 * ((Iio (u p.1)).indicator 1 p.2 - (Iio 0).indicator 1 p.2)
  have hlt : NullMeasurableSet {p : E × ℝ | p.2 < u p.1} ((μ.restrict Ω).prod volume) :=
    nullMeasurableSet_lt measurable_snd.aemeasurable
      (hu_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have hGm : AEStronglyMeasurable G ((μ.restrict Ω).prod volume) :=
    (((divergenceCLM φ).continuous.comp continuous_fst).aestronglyMeasurable.mul
      (((aestronglyMeasurable_const (b := (1 : ℝ))).indicator₀ hlt).sub
        (((measurable_const (a := (1 : ℝ))).indicator (measurableSet_Iio (a := (0 : ℝ)))).comp
          measurable_snd).aestronglyMeasurable)).congr
      (.of_forall fun p ↦ by simp [G, indicator_apply])
  have hG : Integrable G ((μ.restrict Ω).prod volume) := by
    rw [integrable_prod_iff hGm]
    refine ⟨.of_forall fun x ↦
      (integrable_indicator_Iio_sub_indicator_Iio_zero (u x)).const_mul (divergenceCLM φ x), ?_⟩
    simp only [G, norm_mul, integral_const_mul, Real.norm_eq_abs,
      integral_abs_indicator_Iio_sub_indicator_Iio_zero]
    simpa using (TestFunction.integrable_smul (divergenceCLM φ) hu).integrableOn.norm
  refine hG.integral_prod_right.congr (.of_forall fun t ↦ ?_)
  have hA : Integrable (fun x ↦ divergenceCLM φ x * {x | t < u x}.indicator 1 x)
      (μ.restrict Ω) := hf_int.mul_bdd (c := 1)
    (aestronglyMeasurable_const.indicator₀ (nullMeasurableSet_lt aemeasurable_const hu_m))
    (.of_forall fun x ↦ by by_cases hx : t < u x <;> simp [hx])
  simp only [G, mul_sub]
  rw [hrestrict, integral_sub (by simpa [indicator_apply] using hA) (hf_int.mul_const _),
    integral_mul_const, hf0]
  simp [indicator_apply]

/-- **Measure-level polar alignment** for functions of finite variation on `Ω`: for almost every
level `t : ℝ`, `polarDensity μ Ω ({x | t < u x}.indicator 1) = polarDensity μ Ω u` holds
`|D1_{t < u}|`-almost everywhere on `Ω`. -/
theorem ae_polarDensity_indicator_setOf_lt_eq_of_ne_top [μ.IsAddHaarMeasure]
    (hu : LocallyIntegrableOn u Ω μ) (hvar : totalVariationOn μ Ω u ≠ ∞) :
    ∀ᵐ t : ℝ, polarDensity μ Ω ({x | t < u x}.indicator 1) =ᵐ[
      variationMeasure μ Ω ({x | t < u x}.indicator 1)] polarDensity μ Ω u := by
  have := Ω.isOpen.locallyCompactSpace
  have hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞ := fun _ _ hKΩ ↦ ⟨Ω, hKΩ, hvar⟩
  set lam := variationMeasure μ Ω u
  have : IsFiniteMeasure lam := ⟨by rw [variationMeasure_univ hu hfin]; exact hvar.lt_top⟩
  set σ := polarDensity μ Ω u
  have hσ1 : ∀ᵐ x ∂lam, ‖σ x‖ = 1 := ae_norm_polarDensity_eq_one hu hfin
  have hσ_memLp : MemLp σ 1 lam :=
    MemLp.of_bound measurable_polarDensity.aestronglyMeasurable 1 (hσ1.mono fun _ hx ↦ hx.le)
  have hd_lp := TestFunction.denseRange_toLp (Ω := Ω) (p := 1) (μ := lam) (n := ⊤) (F := E)
    ENNReal.one_ne_top
  choose ψ hψ_dist using fun k : ℕ ↦
    hd_lp.exists_dist_lt (hσ_memLp.toLp σ) (by positivity : 0 < (2⁻¹ : ℝ) ^ k)
  have hdiff_int0 (k : ℕ) : Integrable (fun x : Ω ↦ σ x - ψ k x) lam :=
    (hσ_memLp.integrable le_rfl).sub
      (((ψ k).memLp_subtype (p := 1) (μ := lam)).integrable le_rfl)
  have hψ_err (k : ℕ) : ∫ x : Ω, ‖σ x - ψ k x‖ ∂lam ≤ (2⁻¹ : ℝ) ^ k := by
    have hcoe : ((hσ_memLp.toLp σ - TestFunction.toLp 1 lam (ψ k) : Lp E 1 lam) : Ω → E) =ᵐ[lam]
        fun x : Ω ↦ σ x - ψ k x :=
      (Lp.coeFn_sub _ _).trans (hσ_memLp.coeFn_toLp.sub (ψ k).coeFn_toLp)
    have hnorm := (hψ_dist k).le
    rw [dist_eq_norm, Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      lintegral_congr_ae (hcoe.mono fun x hx ↦ by rw [hx]),
      ← ofReal_integral_norm_eq_lintegral_eNorm (hdiff_int0 k),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at hnorm
    exact hnorm
  set lam_t : ℝ → Measure Ω := fun t ↦ variationMeasure μ Ω ({x | t < u x}.indicator 1)
  set σ_t : ℝ → Ω → E := fun t ↦ polarDensity μ Ω ({x | t < u x}.indicator 1)
  have hum_Ω : AEMeasurable u (μ.restrict Ω) := hu.aestronglyMeasurable.aemeasurable
  have hlam_meas : Measurable lam_t := measurable_variationMeasure_indicator_setOf_lt hum_Ω
  have hbind : lam = volume.bind lam_t := variationMeasure_eq_bind hu hfin
  have hli_t (t : ℝ) : LocallyIntegrableOn ({x | t < u x}.indicator (1 : E → ℝ)) Ω μ :=
    locallyIntegrableOn_indicator_const (nullMeasurableSet_lt aemeasurable_const hum_Ω) 1
  have hfin_t {t : ℝ} (ht : perimeter μ Ω {x | t < u x} < ∞) : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U ({x | t < u x}.indicator 1) ≠ ∞ :=
    fun _ _ hKΩ ↦ ⟨Ω, hKΩ, by rw [← perimeter_def]; exact ht.ne⟩
  have hper_lt : ∀ᵐ t : ℝ, perimeter μ Ω {x | t < u x} < ∞ := ae_perimeter_setOf_lt_lt_top hu hvar
  have hσ1_t : ∀ᵐ t : ℝ, ∀ᵐ x : Ω ∂lam_t t, ‖σ x‖ = 1 := by
    have hN₀m : MeasurableSet {x : Ω | ¬‖σ x‖ = 1} :=
      (measurableSet_eq_fun measurable_polarDensity.norm measurable_const).compl
    have h0 : ∫⁻ t : ℝ, lam_t t {x : Ω | ¬‖σ x‖ = 1} = 0 := by
      rw [← variationMeasure_apply_eq_lintegral hu hfin hN₀m]; exact ae_iff.mp hσ1
    exact ((lintegral_eq_zero_iff ((Measure.measurable_coe hN₀m).comp hlam_meas)).mp h0).mono
      fun _ ht ↦ ae_iff.mpr ht
  have hdiff_bind (k : ℕ) : (∀ᵐ t : ℝ, Integrable (fun x : Ω ↦ ‖σ x - ψ k x‖) (lam_t t)) ∧
      Integrable (fun t : ℝ ↦ ∫ x : Ω, ‖σ x - ψ k x‖ ∂lam_t t) volume := by
    have h := (hdiff_int0 k).norm; rw [hbind] at h
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
      (Measure.integrable_bind_iff hlam_meas h.aestronglyMeasurable).mp h
  have hmass_int : Integrable (fun t : ℝ ↦ (lam_t t).real univ) volume := by
    have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) (volume.bind lam_t) := hbind ▸ integrable_const 1
    simpa [integral_const] using Measure.integrable_integral_bind hlam_meas h1
  have hdiv_eq (k : ℕ) : ∀ᵐ t : ℝ,
      ∫ x : E, divergenceCLM (ψ k) x * {x | t < u x}.indicator 1 x ∂μ =
        -∫ x : Ω, ⟪ψ k x, σ_t t x⟫ ∂lam_t t :=
    hper_lt.mono fun t ht ↦
      integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity (hli_t t) (hfin_t ht) (ψ k)
  have hdiv_int (k : ℕ) :
      Integrable (fun t : ℝ ↦ ∫ x : E, divergenceCLM (ψ k) x * {x | t < u x}.indicator 1 x ∂μ)
        volume := integrable_integral_divergenceCLM_indicator hu (ψ k)
  let G : ℕ → ℝ → ℝ := fun k t ↦ (lam_t t).real univ +
    (∫ x : E, divergenceCLM (ψ k) x * {x | t < u x}.indicator 1 x ∂μ) +
      ∫ x : Ω, ‖σ x - ψ k x‖ ∂lam_t t
  have hG_int (k : ℕ) : Integrable (G k) volume :=
    (hmass_int.add (hdiv_int k)).add (hdiff_bind k).2
  let D : ℝ → ℝ := fun t ↦ ∫ x : Ω, (1 - ⟪σ x, σ_t t x⟫) ∂lam_t t
  have hD_le : ∀ᵐ t : ℝ, 0 ≤ D t ∧ (∀ k : ℕ, D t ≤ G k t) ∧
      (D t = 0 → σ_t t =ᵐ[lam_t t] σ) := by
    filter_upwards [hper_lt, hσ1_t, ae_all_iff.mpr fun k ↦ (hdiff_bind k).1,
        ae_all_iff.mpr hdiv_eq] with t hpt hσ1_x hdiff_x hdiv_t
    have : IsFiniteMeasure (lam_t t) :=
      ⟨by rw [variationMeasure_univ (hli_t t) (hfin_t hpt), ← perimeter_def]; exact hpt⟩
    have hσt1 : ∀ᵐ x ∂lam_t t, ‖σ_t t x‖ = 1 := ae_norm_polarDensity_eq_one (hli_t t) (hfin_t hpt)
    have hsq : (fun x : Ω ↦ 1 - ⟪σ x, σ_t t x⟫) =ᵐ[lam_t t]
        fun x : Ω ↦ (1 / 2 : ℝ) * ‖σ x - σ_t t x‖ ^ 2 :=
      (hσ1_x.and hσt1).mono fun x ⟨hx1, hx2⟩ ↦ by
        dsimp only; rw [norm_sub_sq_real, hx1, hx2]; ring
    have h1_int : Integrable (fun x : Ω ↦ 1 - ⟪σ x, σ_t t x⟫) (lam_t t) :=
      integrableOn_univ.mp <| Measure.integrableOn_of_bounded (measure_ne_top _ _)
        (measurable_const.sub (continuous_inner.measurable.comp
          (measurable_polarDensity.prodMk measurable_polarDensity))).aestronglyMeasurable (M := 2)
        (ae_restrict_of_ae ((hσ1_x.and hσt1).mono fun x ⟨hx1, hx2⟩ ↦ by
          rw [Real.norm_eq_abs, abs_le]
          have hcs := abs_real_inner_le_norm (σ x) (σ_t t x)
          rw [hx1, hx2, mul_one] at hcs
          exact ⟨by linarith [(abs_le.mp hcs).2], by linarith [(abs_le.mp hcs).1]⟩))
    refine ⟨by dsimp [D]; rw [integral_congr_ae hsq]; exact integral_nonneg fun _ ↦ by positivity,
      fun k ↦ ?_, fun hD0 ↦ ?_⟩
    · have hψ_int : Integrable (fun x : Ω ↦ ⟪ψ k x, σ_t t x⟫) (lam_t t) :=
        (ψ k).integrable_inner_subtype locallyIntegrable_polarDensity
      have h1ψ_int : Integrable (fun x : Ω ↦ 1 - ⟪ψ k x, σ_t t x⟫) (lam_t t) :=
        (integrable_const (1 : ℝ)).sub hψ_int
      have hG_eq : G k t =
          ∫ x : Ω, ((1 - ⟪ψ k x, σ_t t x⟫) + ‖σ x - ψ k x‖) ∂lam_t t := by
        dsimp [G]
        rw [hdiv_t k, show (lam_t t).real univ = ∫ _ : Ω, (1 : ℝ) ∂lam_t t by
            simp [integral_const], ← sub_eq_add_neg,
          ← integral_sub (integrable_const (1 : ℝ)) hψ_int,
          ← integral_add h1ψ_int (hdiff_x k)]
      rw [hG_eq]
      exact integral_mono_ae h1_int (((integrable_const 1).sub hψ_int).add (hdiff_x k))
        (hσt1.mono fun x hx2 ↦ by
          dsimp only
          have hsub : 1 - ⟪σ x, σ_t t x⟫ =
              (1 - ⟪ψ k x, σ_t t x⟫) + ⟪ψ k x - σ x, σ_t t x⟫ := by
            rw [inner_sub_left]; ring
          rw [hsub]; gcongr
          exact (real_inner_le_norm _ _).trans_eq (by rw [hx2, mul_one, norm_sub_rev]))
    · have hsq0 : ∫ x : Ω, (1 / 2 : ℝ) * ‖σ x - σ_t t x‖ ^ 2 ∂lam_t t = 0 := by
        rw [← integral_congr_ae hsq]; exact hD0
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae
        (.of_forall fun _ ↦ by positivity) (h1_int.congr hsq)).mp hsq0
      exact hae0.mono fun x hx ↦ by
        simp only [Pi.zero_apply] at hx
        have hn : ‖σ x - σ_t t x‖ = 0 := by nlinarith [norm_nonneg (σ x - σ_t t x)]
        exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
  have hG_int_le (k : ℕ) : ∫ t : ℝ, G k t ≤ 2 * (2⁻¹ : ℝ) ^ k := by
    have hadd1 := integral_add (hmass_int.add (hdiv_int k)) (hdiff_bind k).2
    have hadd2 := integral_add hmass_int (hdiv_int k)
    dsimp only [Pi.add_apply] at hadd1 hadd2
    dsimp [G]; rw [hadd1, hadd2]
    have hm_eq : ∫ t : ℝ, (lam_t t).real univ = lam.real univ := by
      simpa [hbind] using (Measure.bind_apply_real hlam_meas.aemeasurable MeasurableSet.univ
        (hper_lt.mono fun t ht ↦ by
          rw [variationMeasure_univ (hli_t t) (hfin_t ht), ← perimeter_def]; exact ht.ne)).symm
    have hd_eq : ∫ t : ℝ, (∫ x : E, divergenceCLM (ψ k) x * {x | t < u x}.indicator 1 x ∂μ) =
        -∫ x : Ω, ⟪ψ k x, σ x⟫ ∂lam :=
      (integral_divergenceCLM_mul_eq_integral_integral_indicator hu (ψ k)).symm.trans
        (integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hu hfin (ψ k))
    have hb_eq : ∫ t : ℝ, (∫ x : Ω, ‖σ x - ψ k x‖ ∂lam_t t) = ∫ x : Ω, ‖σ x - ψ k x‖ ∂lam := by
      have h := (hdiff_int0 k).norm; rw [hbind] at h
      exact (Measure.integral_bind hlam_meas.aemeasurable h).symm.trans (by rw [← hbind])
    rw [hm_eq, hd_eq, hb_eq]
    have h1_σ : lam.real univ = ∫ x : Ω, ⟪σ x, σ x⟫ ∂lam := by
      rw [show lam.real univ = ∫ _ : Ω, (1 : ℝ) ∂lam by simp [integral_const]]
      exact integral_congr_ae (hσ1.mono fun x hx ↦ by
        dsimp only; rw [real_inner_self_eq_norm_sq, hx, one_pow])
    have hsub_le : lam.real univ + -∫ x : Ω, ⟪ψ k x, σ x⟫ ∂lam ≤ ∫ x : Ω, ‖σ x - ψ k x‖ ∂lam := by
      have hσ_int : Integrable (fun x : Ω ↦ ⟪σ x, σ x⟫) lam :=
        (integrable_const (1 : ℝ)).congr (hσ1.mono fun x hx ↦ by
          dsimp only; rw [real_inner_self_eq_norm_sq, hx, one_pow])
      have hψσ_int : Integrable (fun x : Ω ↦ ⟪ψ k x, σ x⟫) lam :=
        (ψ k).integrable_inner_subtype locallyIntegrable_polarDensity
      rw [h1_σ, ← sub_eq_add_neg, ← integral_sub hσ_int hψσ_int]
      exact integral_mono_ae (hσ_int.sub hψσ_int) (hdiff_int0 k).norm (hσ1.mono fun x hx ↦ by
        dsimp only; rw [← inner_sub_left]
        exact (real_inner_le_norm _ _).trans_eq (by rw [hx, mul_one]))
    linarith [hψ_err k]
  let H_inf : ℝ → ℝ≥0∞ := fun t ↦ ⨅ k : ℕ, ENNReal.ofReal (G k t)
  have hH_aem : AEMeasurable H_inf volume :=
    AEMeasurable.iInf fun k ↦ (hG_int k).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hH_le (k : ℕ) : ∫⁻ t : ℝ, H_inf t ≤ ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ k) := by
    calc ∫⁻ t : ℝ, H_inf t ≤ ∫⁻ t : ℝ, ENNReal.ofReal (G k t) :=
          lintegral_mono fun t ↦ iInf_le _ k
      _ = ENNReal.ofReal (∫ t : ℝ, G k t) :=
          (ofReal_integral_eq_lintegral_ofReal (hG_int k)
            (hD_le.mono fun t ht ↦ ht.1.trans (ht.2.1 k))).symm
      _ ≤ ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ k) := ENNReal.ofReal_le_ofReal (hG_int_le k)
  have hlim0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ k)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul 2)
  have hH0 : H_inf =ᵐ[volume] 0 :=
    (lintegral_eq_zero_iff' hH_aem).mp (le_antisymm
      (le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 (Eventually.of_forall hH_le)) zero_le)
  filter_upwards [hD_le, hH0] with t ⟨hDnn, hDG, hDeq⟩ hHt0
  apply hDeq
  have hof0 : ENNReal.ofReal (D t) ≤ 0 :=
    (le_iInf fun k ↦ ENNReal.ofReal_le_ofReal (hDG k)).trans_eq hHt0
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm hof0 zero_le)) hDnn

/-- **Measure-level polar alignment** for locally BV functions on `Ω`: for almost every `t : ℝ`,
`polarDensity μ Ω ({x | t < u x}.indicator 1) = polarDensity μ Ω u` holds `|D1_{t < u}|`-a.e. -/
theorem ae_polarDensity_indicator_setOf_lt_eq [μ.IsAddHaarMeasure]
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞) :
    ∀ᵐ t : ℝ, polarDensity μ Ω ({x | t < u x}.indicator 1) =ᵐ[
      variationMeasure μ Ω ({x | t < u x}.indicator 1)] polarDensity μ Ω u := by
  obtain ⟨V, hVc, hVΩ, hVmono, hVU, hcover⟩ := Ω.exists_monotone_isCompact_closure_iUnion_eq
  have hVsub (j : ℕ) : V j ≤ Ω := subset_closure.trans (hVΩ j)
  have hVfin (j : ℕ) : totalVariationOn μ (V j) u ≠ ∞ :=
    ((forall_isCompact_exists_totalVariationOn_ne_top_iff hVc hVΩ hVmono hVU).1 hfin) j
  let ι (j : ℕ) : V j → Ω := inclusion (SetLike.coe_subset_coe.mpr (hVsub j))
  have hNu_ae (j : ℕ) : ∀ᵐ t : ℝ, (fun y : V j ↦ polarDensity μ Ω u (ι j y)) =ᵐ[
      variationMeasure μ (V j) ({x | t < u x}.indicator 1)] polarDensity μ (V j) u := by
    let N_j : Set (V j) := {y : V j | polarDensity μ Ω u (ι j y) ≠ polarDensity μ (V j) u y}
    have hNjm : MeasurableSet N_j :=
      (measurableSet_eq_fun (measurable_polarDensity.comp (continuous_inclusion _).measurable)
        measurable_polarDensity).compl
    have h0 : ∫⁻ t : ℝ, variationMeasure μ (V j) ({x | t < u x}.indicator 1) N_j = 0 := by
      rw [← variationMeasure_apply_eq_lintegral (hu.mono_set (hVsub j))
        (fun _ _ hKV ↦ ⟨V j, hKV, hVfin j⟩) hNjm]
      exact ae_iff.mp (polarDensity_comp_inclusion (hVsub j) hu hfin)
    exact ((lintegral_eq_zero_iff
      ((Measure.measurable_coe hNjm).comp
        (measurable_variationMeasure_indicator_setOf_lt
          (hu.mono_set (hVsub j)).aestronglyMeasurable.aemeasurable))).mp h0).mono
            fun _ ht ↦ ae_iff.mpr ht
  filter_upwards [ae_exists_perimeter_setOf_lt_ne_top hu hfin,
    ae_all_iff.mpr fun j ↦ ae_polarDensity_indicator_setOf_lt_eq_of_ne_top
      (hu.mono_set (hVsub j)) (hVfin j),
    ae_all_iff.mpr hNu_ae] with t hfin_t hpol_V hNu_t
  let w : E → ℝ := {x | t < u x}.indicator 1
  have hw_li : LocallyIntegrableOn w Ω μ :=
    locallyIntegrableOn_indicator_const
      (nullMeasurableSet_lt aemeasurable_const hu.aestronglyMeasurable.aemeasurable) 1
  have hw_fin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U w ≠ ∞ := fun K hK hKΩ ↦ by
    obtain ⟨U, hKU, hU⟩ := hfin_t K hK hKΩ
    exact ⟨U, hKU, by rw [← perimeter_def]; exact hU⟩
  let S : Set Ω := {z : Ω | polarDensity μ Ω w z ≠ polarDensity μ Ω u z}
  have hSm : MeasurableSet S :=
    (measurableSet_eq_fun measurable_polarDensity measurable_polarDensity).compl
  rw [Filter.EventuallyEq, ae_iff]
  have hcov_S : S = ⋃ j : ℕ, S ∩ ((↑) : Ω → E) ⁻¹' (V j : Set E) := by
    rw [← inter_iUnion, hcover, inter_univ]
  rw [show {z : Ω | ¬polarDensity μ Ω w z = polarDensity μ Ω u z} = S from rfl, hcov_S,
    measure_iUnion_null_iff]
  intro j
  rw [← Measure.restrict_apply hSm, ← map_inclusion_variationMeasure hw_li hw_fin (hVsub j),
    Measure.map_apply (continuous_inclusion _).measurable hSm]
  exact ae_iff.mp (((polarDensity_comp_inclusion (hVsub j) hw_li hw_fin).trans
    (hpol_V j)).trans (hNu_t j).symm)

/-- **Anisotropic Fleming–Rishel coarea formula.** For any symmetric anisotropic norm `H` and any
locally integrable function `u` on `Ω` against an additive Haar measure `μ`,
`|Du|_H(Ω) = ∫⁻ t : ℝ, anisotropicPerimeter H μ Ω {x | t < u x}`. -/
theorem anisotropicTotalVariationOn_eq_lintegral_anisotropicPerimeter [μ.IsAddHaarMeasure]
    (hH : IsSymmetricAnisotropicNorm H) (hu : LocallyIntegrableOn u Ω μ) :
    anisotropicTotalVariationOn H μ Ω u =
      ∫⁻ t : ℝ, anisotropicPerimeter H μ Ω {x | t < u x} := by
  by_cases hvar : totalVariationOn μ Ω u = ∞
  · obtain ⟨α, _, hα, _, hb⟩ := hH.toIsAnisotropicNorm.exists_bounds
    have hc0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
    have hL : anisotropicTotalVariationOn H μ Ω u = ∞ := top_unique <| by
      have hle := mul_totalVariationOn_le_anisotropicTotalVariationOn
        (μ := μ) (Ω := Ω) (u := u) hH.toIsAnisotropicNorm hα (fun v ↦ (hb v).1)
      simpa [hvar, ENNReal.mul_top hc0] using hle
    have hR : (∫⁻ t : ℝ, anisotropicPerimeter H μ Ω {x | t < u x}) = ∞ := top_unique <| by
      have hle : ENNReal.ofReal α * (∫⁻ t : ℝ, perimeter μ Ω {x | t < u x}) ≤
          ∫⁻ t : ℝ, anisotropicPerimeter H μ Ω {x | t < u x} := by
        rw [← lintegral_const_mul'' _
          (measurable_perimeter_setOf_lt hu.aestronglyMeasurable.aemeasurable).aemeasurable]
        exact lintegral_mono fun t ↦
          mul_perimeter_le_anisotropicPerimeter hH.toIsAnisotropicNorm hα (fun v ↦ (hb v).1)
      simpa [← totalVariationOn_eq_lintegral_perimeter hu, hvar, ENNReal.mul_top hc0] using hle
    rw [hL, hR]
  · have hfin : ∀ K, IsCompact K → K ⊆ Ω →
        ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞ :=
      fun _ _ hKΩ ↦ ⟨Ω, hKΩ, hvar⟩
    rw [anisotropicTotalVariationOn_eq_lintegral_polarDensity hH hu hfin,
      lintegral_variationMeasure_eq_lintegral_lintegral hu hfin
        (f := fun x : Ω ↦ ENNReal.ofReal (H (polarDensity μ Ω u x)))
        (ENNReal.measurable_ofReal.comp
          (hH.toIsAnisotropicNorm.continuous.measurable.comp
            measurable_polarDensity)).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_perimeter_setOf_lt_lt_top hu hvar,
      ae_polarDensity_indicator_setOf_lt_eq_of_ne_top hu hvar] with t hpt hpol
    symm
    rw [anisotropicPerimeter_def, anisotropicTotalVariationOn_eq_lintegral_polarDensity
      (u := ({x | t < u x}.indicator 1)) hH
      (locallyIntegrableOn_indicator_const
        (nullMeasurableSet_lt aemeasurable_const hu.aestronglyMeasurable.aemeasurable) 1)
      (fun _ _ hKΩ ↦ ⟨Ω, hKΩ, by rw [← perimeter_def]; exact hpt.ne⟩)]
    exact lintegral_congr_ae (hpol.mono fun x hx ↦ by dsimp only; rw [hx])

/-- If `anisotropicTotalVariationOn H μ Ω u < ∞`, then `anisotropicPerimeter H μ Ω {x | t < u x}`
is finite for almost every `t : ℝ`. -/
theorem ae_anisotropicPerimeter_setOf_lt_lt_top [μ.IsAddHaarMeasure]
    (hH : IsSymmetricAnisotropicNorm H) (hu : LocallyIntegrableOn u Ω μ)
    (hvar : anisotropicTotalVariationOn H μ Ω u ≠ ∞) :
    ∀ᵐ t : ℝ, anisotropicPerimeter H μ Ω {x | t < u x} < ∞ :=
  ae_lt_top (measurable_anisotropicPerimeter_setOf_lt hu.aestronglyMeasurable.aemeasurable)
    ((anisotropicTotalVariationOn_eq_lintegral_anisotropicPerimeter hH hu) ▸ hvar)

/-- **Submodularity of anisotropic perimeter** (`P_H(F ∪ F'; Ω) + P_H(F ∩ F'; Ω) ≤
P_H(F; Ω) + P_H(F'; Ω)`), proved directly from the anisotropic Fleming–Rishel coarea formula
applied to `1_F + 1_{F'}`. -/
theorem anisotropicPerimeter_union_add_inter_le [μ.IsAddHaarMeasure]
    (hH : IsSymmetricAnisotropicNorm H) (hF : NullMeasurableSet F (μ.restrict Ω))
    (hF' : NullMeasurableSet F' (μ.restrict Ω)) :
    anisotropicPerimeter H μ Ω (F ∪ F') + anisotropicPerimeter H μ Ω (F ∩ F') ≤
      anisotropicPerimeter H μ Ω F + anisotropicPerimeter H μ Ω F' := by
  let w : E → ℝ := F.indicator 1 + F'.indicator 1
  have hw_li : LocallyIntegrableOn w Ω μ :=
    (locallyIntegrableOn_indicator_const hF 1).add (locallyIntegrableOn_indicator_const hF' 1)
  have hI01 : ∀ t ∈ Ico (0 : ℝ) 1, {x : E | t < w x} = F ∪ F' := fun t ⟨ht0, ht1⟩ ↦ by
    ext x; dsimp [w]; by_cases hxF : x ∈ F <;> by_cases hxF' : x ∈ F' <;>
      simp [hxF, hxF'] <;> linarith
  have hI12 : ∀ t ∈ Ico (1 : ℝ) 2, {x : E | t < w x} = F ∩ F' := fun t ⟨ht1, ht2⟩ ↦ by
    ext x; dsimp [w]; by_cases hxF : x ∈ F <;> by_cases hxF' : x ∈ F' <;>
      simp [hxF, hxF'] <;> linarith
  have h1 : (∫⁻ t in Ico (0 : ℝ) 1, anisotropicPerimeter H μ Ω {x | t < w x}) =
      anisotropicPerimeter H μ Ω (F ∪ F') := by
    rw [setLIntegral_congr_fun measurableSet_Ico (fun t ht ↦ by rw [hI01 t ht]),
      setLIntegral_const, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one]
  have h2 : (∫⁻ t in Ico (1 : ℝ) 2, anisotropicPerimeter H μ Ω {x | t < w x}) =
      anisotropicPerimeter H μ Ω (F ∩ F') := by
    rw [setLIntegral_congr_fun measurableSet_Ico (fun t ht ↦ by rw [hI12 t ht]),
      setLIntegral_const, Real.volume_Ico, show (2 : ℝ) - 1 = 1 by ring,
      ENNReal.ofReal_one, mul_one]
  have hdisj : Disjoint (Ico (0 : ℝ) 1) (Ico 1 2) :=
    disjoint_left.mpr fun _ ⟨_, ht1⟩ ⟨ht1', _⟩ ↦ not_lt_of_ge ht1' ht1
  calc anisotropicPerimeter H μ Ω (F ∪ F') + anisotropicPerimeter H μ Ω (F ∩ F')
      = ∫⁻ t in Ico (0 : ℝ) 1 ∪ Ico 1 2, anisotropicPerimeter H μ Ω {x | t < w x} := by
        rw [lintegral_union measurableSet_Ico hdisj, h1, h2]
    _ ≤ ∫⁻ t : ℝ, anisotropicPerimeter H μ Ω {x | t < w x} := setLIntegral_le_lintegral _ _
    _ = anisotropicTotalVariationOn H μ Ω w :=
        (anisotropicTotalVariationOn_eq_lintegral_anisotropicPerimeter hH hw_li).symm
    _ ≤ anisotropicPerimeter H μ Ω F + anisotropicPerimeter H μ Ω F' :=
        anisotropicTotalVariationOn_add_le (locallyIntegrableOn_indicator_const hF 1)

end BorelHaar

end AnisotropicCoarea

/-! ### Section 2: Stampacchia Truncation Splitting and Two-Dimensional Non-Isotropic Witnesses -/

section StampacchiaAndWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {u : E → ℝ}

omit [μ.IsAddHaarMeasure] in
private lemma setLIntegral_ofReal_anisotropic_of_ae_indicator (hH0 : H 0 = 0) {f : E → ℝ}
    {p s : Set Ω} (hp : NullMeasurableSet p ((μ.comap Subtype.val).restrict s))
    (hae : acDerivativeDensity μ Ω f (μ.comap Subtype.val) =ᵐ[μ.comap Subtype.val]
      p.indicator (acDerivativeDensity μ Ω u (μ.comap Subtype.val))) :
    ∫⁻ x in s, ENNReal.ofReal (H (acDerivativeDensity μ Ω f (μ.comap Subtype.val) x))
        ∂μ.comap Subtype.val =
      ∫⁻ x in s ∩ p, ENNReal.ofReal (H (acDerivativeDensity μ Ω u (μ.comap Subtype.val) x))
        ∂μ.comap Subtype.val := by
  have hae' : (fun x : Ω ↦ ENNReal.ofReal
      (H (acDerivativeDensity μ Ω f (μ.comap Subtype.val) x))) =ᵐ[
        (μ.comap Subtype.val).restrict s]
      p.indicator fun y ↦ ENNReal.ofReal
        (H (acDerivativeDensity μ Ω u (μ.comap Subtype.val) y)) :=
    (ae_restrict_of_ae hae).mono fun x hx ↦ by
      dsimp only; rw [hx]; by_cases hxp : x ∈ p <;> simp [hxp, hH0]
  rw [lintegral_congr_ae hae', setLIntegral_indicator₀ _ hp, inter_comm]

private lemma exists_tv_max_const_ne_top (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞)
    (t : ℝ) : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (fun x ↦ max (u x) t) ≠ ∞ :=
  fun K hK hKΩ ↦ by
    obtain ⟨U, hKU, hU⟩ := hfin K hK hKΩ
    refine ⟨U ⊓ Ω, subset_inter hKU hKΩ, ne_top_of_le_ne_top
      (ne_top_of_le_ne_top hU (totalVariationOn_mono (inf_le_left : U ⊓ Ω ≤ U))) ?_⟩
    exact le_add_self.trans_eq (totalVariationOn_min_const_add_max_const
      (hu.mono_set (SetLike.coe_subset_coe.mpr inf_le_right)) t)

/-- **Set-integral Stampacchia truncation formula for `H(acDerivativeDensity)` (`max u t`).** -/
theorem setLIntegral_acDerivativeDensity_max_const_anisotropic (hH0 : H 0 = 0)
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞) (t : ℝ) (s : Set Ω) :
    ∫⁻ x in s, ENNReal.ofReal
        (H (acDerivativeDensity μ Ω (fun y ↦ max (u y) t) (μ.comap Subtype.val) x))
          ∂μ.comap Subtype.val =
      ∫⁻ x in s ∩ {x : Ω | t < u x},
        ENNReal.ofReal (H (acDerivativeDensity μ Ω u (μ.comap Subtype.val) x))
          ∂μ.comap Subtype.val := by
  have hum : AEMeasurable (fun x : Ω ↦ u x) (μ.comap Subtype.val) := by
    have h := hu.aestronglyMeasurable.aemeasurable
    rw [← map_comap_subtype_coe Ω.isOpen.measurableSet] at h
    exact (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet).aemeasurable_map_iff.mp h
  exact setLIntegral_ofReal_anisotropic_of_ae_indicator hH0
    (nullMeasurableSet_lt aemeasurable_const hum.restrict)
    (acDerivativeDensity_max_const_ae hu hfin t)

/-- **Full-domain Stampacchia truncation formula for `H(acDerivativeDensity)` (`max u t`).** -/
theorem lintegral_acDerivativeDensity_max_const_anisotropic (hH0 : H 0 = 0)
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞) (t : ℝ) :
    ∫⁻ x : Ω, ENNReal.ofReal
        (H (acDerivativeDensity μ Ω (fun y ↦ max (u y) t) (μ.comap Subtype.val) x))
          ∂μ.comap Subtype.val =
      ∫⁻ x in {x : Ω | t < u x},
        ENNReal.ofReal (H (acDerivativeDensity μ Ω u (μ.comap Subtype.val) x))
          ∂μ.comap Subtype.val := by
  simpa using setLIntegral_acDerivativeDensity_max_const_anisotropic hH0 hu hfin t univ

/-- **Set-integral band formula for `H(acDerivativeDensity)` (`max (min u t₂) t₁`).** -/
theorem setLIntegral_acDerivativeDensity_max_min_const_anisotropic (hH0 : H 0 = 0)
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞) (t₁ t₂ : ℝ) (s : Set Ω) :
    ∫⁻ x in s, ENNReal.ofReal
        (H (acDerivativeDensity μ Ω (fun y ↦ max (min (u y) t₂) t₁) (μ.comap Subtype.val) x))
          ∂μ.comap Subtype.val =
      ∫⁻ x in s ∩ {x : Ω | t₁ < u x ∧ u x ≤ t₂},
        ENNReal.ofReal (H (acDerivativeDensity μ Ω u (μ.comap Subtype.val) x))
          ∂μ.comap Subtype.val := by
  have hum : AEMeasurable (fun x : Ω ↦ u x) (μ.comap Subtype.val) := by
    have h := hu.aestronglyMeasurable.aemeasurable
    rw [← map_comap_subtype_coe Ω.isOpen.measurableSet] at h
    exact (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet).aemeasurable_map_iff.mp h
  exact setLIntegral_ofReal_anisotropic_of_ae_indicator hH0
    ((nullMeasurableSet_lt aemeasurable_const hum.restrict).inter
      (nullMeasurableSet_le hum.restrict aemeasurable_const))
    (acDerivativeDensity_max_min_const_ae hu hfin t₁ t₂)

/-- **Polar alignment for Stampacchia truncations:** for locally BV `u` and every threshold `t : ℝ`,
`polarDensity μ Ω (fun y ↦ max (u y) t) = polarDensity μ Ω u` holds `|D max(u, t)|`-a.e. -/
theorem polarDensity_max_const_ae (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞) (t : ℝ) :
    polarDensity μ Ω (fun y ↦ max (u y) t) =ᵐ[variationMeasure μ Ω (fun y ↦ max (u y) t)]
      polarDensity μ Ω u := by
  have := Ω.isOpen.locallyCompactSpace
  let ut : E → ℝ := fun y ↦ max (u y) t
  have hut_li : LocallyIntegrableOn ut Ω μ :=
    by simpa [ut, Pi.sup_def] using hu.sup ((locallyIntegrable_const t).locallyIntegrableOn _)
  have hut_fin := exists_tv_max_const_ne_top hu hfin t
  set lam_t : ℝ → Measure Ω := fun ξ ↦ variationMeasure μ Ω ({x | ξ < u x}.indicator 1)
  have hlam_meas : Measurable lam_t :=
    measurable_variationMeasure_indicator_setOf_lt hu.aestronglyMeasurable.aemeasurable
  have hle_var : variationMeasure μ Ω ut ≤ variationMeasure μ Ω u :=
    variationMeasure_max_const_le hu hfin t
  have hσ1_ut : ∀ᵐ x ∂variationMeasure μ Ω ut, ‖polarDensity μ Ω u x‖ = 1 :=
    Filter.Eventually.filter_mono (ae_mono hle_var) (ae_norm_polarDensity_eq_one hu hfin)
  have hσ_loc : LocallyIntegrable (polarDensity μ Ω u) (variationMeasure μ Ω ut) :=
    locallyIntegrable_iff.2 fun K hK ↦ Measure.integrableOn_of_bounded hK.measure_lt_top.ne
      measurable_polarDensity.aestronglyMeasurable (M := 1)
      (ae_restrict_of_ae (hσ1_ut.mono fun _ hx ↦ hx.le))
  symm
  refine ae_eq_polarDensity hut_li hut_fin hσ_loc fun φ ↦ ?_
  have hint_φ : Integrable (fun x : Ω ↦ ⟪φ x, polarDensity μ Ω u x⟫) (variationMeasure μ Ω ut) :=
    φ.integrable_inner_subtype hσ_loc
  have hbind_ut : variationMeasure μ Ω ut = (volume.restrict (Ici t)).bind lam_t :=
    variationMeasure_max_const_eq_restrict_bind hu hfin t
  have hpair_ut : ∫ x : E, divergenceCLM φ x * ut x ∂μ =
      ∫ ξ in Ici t, ∫ x : E, divergenceCLM φ x * {x | ξ < u x}.indicator 1 x ∂μ := by
    rw [integral_divergenceCLM_mul_eq_integral_integral_indicator hut_li φ,
      ← integral_indicator measurableSet_Ici]
    congr 1; ext ξ
    by_cases hξ : ξ ∈ Ici t
    · rw [indicator_of_mem hξ]
      congr 2 with x
      have hset : ({x | ξ < ut x} : Set E) = {x | ξ < u x} := by
        ext y; simp only [ut, mem_ofPred_eq, lt_max_iff]
        exact ⟨fun h ↦ h.elim id fun hlt ↦ (not_lt_of_ge hξ hlt).elim, Or.inl⟩
      rw [hset]
    · rw [indicator_of_notMem hξ]
      have hlt : ξ < t := not_le.mp hξ
      have huniv : ({x | ξ < ut x} : Set E) = univ := by
        ext y; simp [ut, hlt]
      rw [huniv, indicator_univ]
      simpa using integral_divergenceCLM_eq_zero (μ := μ) φ
  rw [hpair_ut, hbind_ut,
    Measure.integral_bind hlam_meas.aemeasurable (hbind_ut ▸ hint_φ), ← integral_neg]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_exists_perimeter_setOf_lt_ne_top hu hfin,
    ae_polarDensity_indicator_setOf_lt_eq hu hfin] with ξ hfin_ξ hpol_ξ
  dsimp only [lam_t]
  rw [integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity
    (u := ({x | ξ < u x}.indicator 1))
    (locallyIntegrableOn_indicator_const
      (nullMeasurableSet_lt aemeasurable_const hu.aestronglyMeasurable.aemeasurable) 1)
    (fun K hK hKΩ ↦ by
      obtain ⟨U, hKU, hU⟩ := hfin_ξ K hK hKΩ
      exact ⟨U, hKU, by rw [← perimeter_def]; exact hU⟩) φ]
  congr 1
  exact integral_congr_ae (hpol_ξ.mono fun x hx ↦ by dsimp only; rw [hx])

/-- **Singular monotonicity under Stampacchia truncations:** for any gauge `H` and locally BV `u`,
`t ↦ anisotropicSingularVariationOn H μ Ω (max u t) (μ.comap Subtype.val)` is antitone on `ℝ`. -/
theorem anisotropicSingularVariationOn_max_const_antitone
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞) :
    Antitone fun t : ℝ ↦
      anisotropicSingularVariationOn H μ Ω (fun y ↦ max (u y) t) (μ.comap Subtype.val) := by
  have := Ω.isOpen.locallyCompactSpace
  intro t₁ t₂ ht
  set ν := μ.comap (Subtype.val : Ω → E)
  have hle_sing : (variationMeasure μ Ω (fun y ↦ max (u y) t₂)).singularPart ν ≤
      (variationMeasure μ Ω (fun y ↦ max (u y) t₁)).singularPart ν :=
    singularPart_variationMeasure_max_const_antitone hu hfin ν ht
  have hae (t : ℝ) :
      (fun x : Ω ↦ ENNReal.ofReal (H (polarDensity μ Ω (fun y ↦ max (u y) t) x))) =ᵐ[
        (variationMeasure μ Ω (fun y ↦ max (u y) t)).singularPart ν]
      fun x : Ω ↦ ENNReal.ofReal (H (polarDensity μ Ω u x)) :=
    Filter.Eventually.filter_mono (ae_mono (Measure.singularPart_le _ _))
      ((polarDensity_max_const_ae hu hfin t).mono fun x hx ↦ by dsimp only; rw [hx])
  dsimp only
  rw [anisotropicSingularVariationOn_def, anisotropicSingularVariationOn_def,
    lintegral_congr_ae (hae t₂), lintegral_congr_ae (hae t₁)]
  exact lintegral_mono' hle_sing le_rfl

/-- Singular anisotropic variation of `max u t` is bounded above by that of `u`. -/
theorem anisotropicSingularVariationOn_max_const_le
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞) (t : ℝ) :
    anisotropicSingularVariationOn H μ Ω (fun y ↦ max (u y) t) (μ.comap Subtype.val) ≤
      anisotropicSingularVariationOn H μ Ω u (μ.comap Subtype.val) := by
  have := Ω.isOpen.locallyCompactSpace
  set ν := μ.comap (Subtype.val : Ω → E)
  have hle_sing : (variationMeasure μ Ω (fun y ↦ max (u y) t)).singularPart ν ≤
      (variationMeasure μ Ω u).singularPart ν :=
    singularPart_variationMeasure_max_const_le hu hfin ν t
  have hae : (fun x : Ω ↦ ENNReal.ofReal (H (polarDensity μ Ω (fun y ↦ max (u y) t) x))) =ᵐ[
      (variationMeasure μ Ω (fun y ↦ max (u y) t)).singularPart ν]
      fun x : Ω ↦ ENNReal.ofReal (H (polarDensity μ Ω u x)) :=
    Filter.Eventually.filter_mono (ae_mono (Measure.singularPart_le _ _))
      ((polarDensity_max_const_ae hu hfin t).mono fun x hx ↦ by dsimp only; rw [hx])
  rw [anisotropicSingularVariationOn_def, anisotropicSingularVariationOn_def,
    lintegral_congr_ae hae]
  exact lintegral_mono' hle_sing le_rfl

/-- **Exact anisotropic Stampacchia truncation splitting:** for any symmetric anisotropic norm `H`,
locally BV `u`, and threshold `t : ℝ`,
`|D max(u, t)|_H(Ω) = ∫_{t < u} H(∇^a u) + anisotropicSingularVariationOn(max u t)`. -/
theorem anisotropicTotalVariationOn_max_const_eq_setLIntegral_add_singular
    (hH : IsSymmetricAnisotropicNorm H) (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞) (t : ℝ) :
    anisotropicTotalVariationOn H μ Ω (fun y ↦ max (u y) t) =
      (∫⁻ x in {x : Ω | t < u x},
          ENNReal.ofReal (H (acDerivativeDensity μ Ω u (μ.comap Subtype.val) x))
            ∂μ.comap Subtype.val) +
        anisotropicSingularVariationOn H μ Ω (fun y ↦ max (u y) t) (μ.comap Subtype.val) := by
  have := Ω.isOpen.locallyCompactSpace
  rw [anisotropicTotalVariationOn_eq_lintegral_acDerivativeDensity_add_singular hH
      (by simpa [Pi.sup_def] using hu.sup ((locallyIntegrable_const t).locallyIntegrableOn _))
      (exists_tv_max_const_ne_top hu hfin t) (μ.comap Subtype.val),
    lintegral_acDerivativeDensity_max_const_anisotropic hH.toIsAnisotropicNorm.map_zero hu hfin t]

/-- **Anisotropic AC band inequality (`t₁ ≤ t₂`):** for locally BV `u` with
`anisotropicTotalVariationOn H μ Ω (max u t₂) ≠ ∞`, the anisotropic AC gradient integral over the
level band `{t₁ < u ≤ t₂}` is bounded above by `|D max(u, t₁)|_H(Ω) - |D max(u, t₂)|_H(Ω)`. -/
theorem setLIntegral_band_anisotropic_le_sub (hH : IsSymmetricAnisotropicNorm H)
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hfin₂ : anisotropicTotalVariationOn H μ Ω (fun y ↦ max (u y) t₂) ≠ ∞) :
    ∫⁻ x in {x : Ω | t₁ < u x ∧ u x ≤ t₂},
        ENNReal.ofReal (H (acDerivativeDensity μ Ω u (μ.comap Subtype.val) x))
          ∂μ.comap Subtype.val ≤
      anisotropicTotalVariationOn H μ Ω (fun y ↦ max (u y) t₁) -
        anisotropicTotalVariationOn H μ Ω (fun y ↦ max (u y) t₂) := by
  have := Ω.isOpen.locallyCompactSpace
  set ν := μ.comap (Subtype.val : Ω → E)
  set fH : Ω → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (H (acDerivativeDensity μ Ω u ν x))
  have hum : AEMeasurable (fun x : Ω ↦ u x) ν := by
    have h := hu.aestronglyMeasurable.aemeasurable
    rw [← map_comap_subtype_coe Ω.isOpen.measurableSet] at h
    exact (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet).aemeasurable_map_iff.mp h
  have hS₂ : NullMeasurableSet {x : Ω | t₂ < u x} ν :=
    nullMeasurableSet_lt aemeasurable_const hum
  have hunion : {x : Ω | t₁ < u x ∧ u x ≤ t₂} ∪ {x : Ω | t₂ < u x} = {x : Ω | t₁ < u x} := by
    ext x; simp only [mem_union, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim (·.1) (ht.trans_lt ·),
      fun h₁ ↦ (le_or_gt (u x) t₂).imp (⟨h₁, ·⟩) id⟩
  have hdisj : Disjoint {x : Ω | t₁ < u x ∧ u x ≤ t₂} {x : Ω | t₂ < u x} :=
    disjoint_left.mpr fun _ ⟨_, hle⟩ hgt ↦ not_lt_of_ge hle hgt
  have hsplit_ac : (∫⁻ x in {x : Ω | t₁ < u x ∧ u x ≤ t₂}, fH x ∂ν) +
      (∫⁻ x in {x : Ω | t₂ < u x}, fH x ∂ν) = ∫⁻ x in {x : Ω | t₁ < u x}, fH x ∂ν := by
    rw [← hunion, Measure.restrict_union₀ hdisj.aedisjoint hS₂, lintegral_add_measure]
  refine ENNReal.le_sub_of_add_le_right hfin₂ ?_
  rw [anisotropicTotalVariationOn_max_const_eq_setLIntegral_add_singular hH hu hfin t₁,
    anisotropicTotalVariationOn_max_const_eq_setLIntegral_add_singular hH hu hfin t₂,
    ← add_assoc, hsplit_ac]
  gcongr
  exact anisotropicSingularVariationOn_max_const_antitone hu hfin ht

/-! #### Explicit Two-Dimensional Non-Isotropic Witnesses -/

/-- **Explicit two-dimensional directional anisotropy witness:** on the unit open disk
`B₁ ⊂ EuclideanSpace ℝ (Fin 2)` with the genuinely non-Euclidean norm
`HypersurfaceRigidity.anisotropicEllipsoidNorm` (`H(v₀, v₁) = √(v₀² + 4 v₁²)`), the vertical and
horizontal coordinate half-spaces have equal positive finite Euclidean perimeters in `B₁`, whereas
the horizontal half-space `{x | x 1 < 0}` has strictly larger `anisotropicPerimeter` (`2` times its
Euclidean perimeter) than `{x | x 0 < 0}`. -/
theorem exists_anisotropicPerimeter_ne_perimeter_fin_two :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let B₁ : Opens E₂ := ⟨ball 0 1, isOpen_ball⟩
    let H₂ := HypersurfaceRigidity.anisotropicEllipsoidNorm
    let F₀ : Set E₂ := {x | x 0 < 0}
    let F₁ : Set E₂ := {x | x 1 < 0}
    perimeter volume B₁ F₀ = perimeter volume B₁ F₁ ∧
      0 < perimeter volume B₁ F₁ ∧ perimeter volume B₁ F₁ < ∞ ∧
      anisotropicPerimeter H₂ volume B₁ F₀ = perimeter volume B₁ F₀ ∧
      anisotropicPerimeter H₂ volume B₁ F₁ = 2 * perimeter volume B₁ F₁ ∧
      anisotropicPerimeter H₂ volume B₁ F₀ < anisotropicPerimeter H₂ volume B₁ F₁ := by
  dsimp only
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let e₀ : E₂ := EuclideanSpace.single 0 1
  let e₁ : E₂ := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by dsimp only [e₀]; rw [PiLp.norm_single, norm_one]
  have he₁ : ‖e₁‖ = 1 := by dsimp only [e₁]; rw [PiLp.norm_single, norm_one]
  have hF₀ : ({x : E₂ | x 0 < 0}) = {x | ⟪x, e₀⟫ < 0} := by
    ext x
    have hi : ⟪x, e₀⟫ = x 0 := by
      simpa [e₀] using EuclideanSpace.inner_single_right (0 : Fin 2) (1 : ℝ) x
    simp only [mem_ofPred_eq, hi]
  have hF₁ : ({x : E₂ | x 1 < 0}) = {x | ⟪x, e₁⟫ < 0} := by
    ext x
    have hi : ⟪x, e₁⟫ = x 1 := by
      simpa [e₁] using EuclideanSpace.inner_single_right (1 : Fin 2) (1 : ℝ) x
    simp only [mem_ofPred_eq, hi]
  have hH := isSymmetricAnisotropicNorm_anisotropicEllipsoidNorm.toIsAnisotropicNorm
  have hHe₀ : HypersurfaceRigidity.anisotropicEllipsoidNorm e₀ = 1 := by
    rw [HypersurfaceRigidity.anisotropicEllipsoidNorm_def]; simp [e₀]
  have hHe₁ : HypersurfaceRigidity.anisotropicEllipsoidNorm e₁ = 2 := by
    rw [HypersurfaceRigidity.anisotropicEllipsoidNorm_def]
    have h0 : e₁ 0 = 0 := by simp [e₁]
    have h1 : e₁ 1 = 1 := by simp [e₁]
    rw [h0, h1, show (0 : ℝ) ^ 2 + 4 * 1 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let B₁ : Opens E₂ := ⟨ball 0 1, isOpen_ball⟩
  have hP₀ := perimeter_ball_setOf_inner_lt he₀ (0 : E₂) zero_lt_one
  have hP₁ := perimeter_ball_setOf_inner_lt he₁ (0 : E₂) zero_lt_one
  simp only [inner_zero_left] at hP₀ hP₁
  have hv_pos : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E₂ - 1))) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hv_lt : volume (ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E₂ - 1))) 1) < ∞ :=
    measure_ball_lt_top
  have hP_eq : perimeter volume B₁ {x | ⟪x, e₀⟫ < 0} = perimeter volume B₁ {x | ⟪x, e₁⟫ < 0} :=
    hP₀.trans hP₁.symm
  have hP₁_pos : 0 < perimeter volume B₁ {x | ⟪x, e₁⟫ < 0} := by rw [hP₁]; simpa using hv_pos
  have hP₁_lt : perimeter volume B₁ {x | ⟪x, e₁⟫ < 0} < ∞ := by rw [hP₁]; simpa using hv_lt
  have hA₀ : anisotropicPerimeter HypersurfaceRigidity.anisotropicEllipsoidNorm volume B₁
      {x | ⟪x, e₀⟫ < 0} = perimeter volume B₁ {x | ⟪x, e₀⟫ < 0} := by
    rw [anisotropicPerimeter_setOf_inner_lt hH he₀ 0 B₁, hHe₀, ENNReal.ofReal_one, one_mul,
      perimeter_setOf_inner_lt he₀ 0 B₁]
  have hA₁ : anisotropicPerimeter HypersurfaceRigidity.anisotropicEllipsoidNorm volume B₁
      {x | ⟪x, e₁⟫ < 0} = 2 * perimeter volume B₁ {x | ⟪x, e₁⟫ < 0} := by
    rw [anisotropicPerimeter_setOf_inner_lt hH he₁ 0 B₁, hHe₁, ENNReal.ofReal_ofNat,
      perimeter_setOf_inner_lt he₁ 0 B₁]
  rw [hF₀, hF₁]
  refine ⟨hP_eq, hP₁_pos, hP₁_lt, hA₀, hA₁, ?_⟩
  rw [hA₀, hP_eq, hA₁, two_mul]
  exact ENNReal.lt_add_right hP₁_lt.ne hP₁_pos.ne'

end StampacchiaAndWitnesses

end PaperLib.AnisotropicBV
