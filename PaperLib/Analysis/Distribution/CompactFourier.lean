module

public import PaperLib.Analysis.Distribution.TemperedSupport
public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.TwoSided
public import TauCeti.Analysis.Distribution.Support
public import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Distribution.Order

/-!
# Compactly Supported Tempered Distributions, Fourier--Laplace Transforms, and Paley--Wiener

Fourier--Laplace transforms, unit pairing, affine scaling-translation `[f(a · - k)]`, and the
Paley--Wiener distributional support theorem on `[0, N]` for `u : 𝓢'(ℝ, ℂ)`.

## Main declarations

* `PaperLib.TemperedDistribution.pairingOne`, `PaperLib.TemperedDistribution.pairingOne_def`,
  `PaperLib.TemperedDistribution.pairingOne_eq_apply`,
  `PaperLib.TemperedDistribution.pairingOne_delta`,
  `PaperLib.TemperedDistribution.pairingOne_measure`,
  `PaperLib.TemperedDistribution.pairingOne_add`,
  `PaperLib.TemperedDistribution.pairingOne_smul`,
  `PaperLib.TemperedDistribution.indicatorIccDistribution`,
  `PaperLib.TemperedDistribution.pairingOne_indicator_Icc_zero_one`
* `PaperLib.TemperedDistribution.cutoffExpSchwartz`,
  `PaperLib.TemperedDistribution.cutoffExpSchwartz_apply`,
  `PaperLib.TemperedDistribution.fourierLaplace`,
  `PaperLib.TemperedDistribution.fourierLaplace_eq_apply`,
  `PaperLib.TemperedDistribution.fourierLaplace_zero_eq_pairingOne`,
  `PaperLib.TemperedDistribution.fourierLaplace_add`,
  `PaperLib.TemperedDistribution.fourierLaplace_smul`,
  `PaperLib.TemperedDistribution.fourierLaplace_delta`,
  `PaperLib.TemperedDistribution.fourierLaplace_measure`,
  `PaperLib.TemperedDistribution.fourierLaplace_measure_ofReal`,
  `PaperLib.TemperedDistribution.differentiable_fourierLaplace`,
  `PaperLib.TemperedDistribution.exists_poly_bound_fourierLaplace_real`,
  `PaperLib.TemperedDistribution.integrable_fourierLaplace_mul`,
  `PaperLib.TemperedDistribution.fourier_apply_eq_integral_fourierLaplace`,
  `PaperLib.TemperedDistribution.eq_of_dsupport_isCompact_of_fourierLaplace_eq`
* `PaperLib.TemperedDistribution.scaleTranslateSchwartz`,
  `PaperLib.TemperedDistribution.scaleTranslateCLM`,
  `PaperLib.TemperedDistribution.scaleTranslateCLM_apply_apply`,
  `PaperLib.TemperedDistribution.scaleTranslateCLM_delta`,
  `PaperLib.TemperedDistribution.scaleTranslateCLM_comp`,
  `PaperLib.TemperedDistribution.dsupport_scaleTranslateCLM_subset`,
  `PaperLib.TemperedDistribution.pairingOne_scaleTranslateCLM`,
  `PaperLib.TemperedDistribution.fourierLaplace_scaleTranslateCLM`,
  `PaperLib.TemperedDistribution.scaleTranslateCLM_measure`,
  `PaperLib.TemperedDistribution.scaleTranslateCLM_indicator_Icc`
* `PaperLib.TemperedDistribution.exists_temperedDistribution_dsupport_subset_Icc_of_polyGrowth`
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TemperedDistribution TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal FourierTransform SchwartzMap
  Topology

namespace PaperLib.TemperedDistribution

section PairingOne

/-- Pairing a compactly supported tempered distribution `u : 𝓢'(ℝ, ℂ)` with `1`. -/
def pairingOne (u : 𝓢'(ℝ, ℂ)) : ℂ := Distribution.augmentation (toDistributionLM u) (1 : ℝ)

/-- Definitional unfolding of `PaperLib.TemperedDistribution.pairingOne`. -/
theorem pairingOne_def (u : 𝓢'(ℝ, ℂ)) :
    pairingOne u = Distribution.augmentation (toDistributionLM u) (1 : ℝ) := by rfl

private lemma isCompact_dsupport_of_exists_eventually_eq_one {u : 𝓢'(ℝ, ℂ)}
    (h : ∃ χ : 𝓓((⊤ : Opens ℝ), ℝ), ∀ᶠ x in 𝓝ˢ (Distribution.dsupport u), χ x = 1) :
    IsCompact (Distribution.dsupport u) :=
  let ⟨χ, hχ⟩ := h
  χ.hasCompactSupport.isCompact.of_isClosed_subset Distribution.isClosed_dsupport fun x hx ↦
    subset_tsupport _ (by simp [hχ.self_of_nhdsSet x hx])

/-- If `χ` equals `1` near `dsupport u`, then `pairingOne u = u (TestFunction.toSchwartzCLM χ)`. -/
theorem pairingOne_eq_apply {u : 𝓢'(ℝ, ℂ)} {χ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hχ : ∀ᶠ x in 𝓝ˢ (Distribution.dsupport u), χ x = 1) :
    pairingOne u = u (TestFunction.toSchwartzCLM χ) := by
  have hχ' : ∀ᶠ x in 𝓝ˢ (Distribution.dsupport (toDistributionLM u)), χ x = 1 := by
    rwa [← dsupport_eq_dsupport_toDistributionLM]
  rw [pairingOne_def, Distribution.augmentation_eq (toDistributionLM u) hχ' (1 : ℝ),
    toDistributionLM_apply]
  congr 1; ext x; simp

/-- Outside compactly supported tempered distributions, `pairingOne` defaults to `0`. -/
theorem pairingOne_of_not_isCompact {u : 𝓢'(ℝ, ℂ)}
    (h : ¬ IsCompact (Distribution.dsupport u)) : pairingOne u = 0 := by
  rw [pairingOne_def]
  refine Distribution.augmentation_of_not_exists (fun hex ↦ h ?_) (1 : ℝ)
  rw [← dsupport_eq_dsupport_toDistributionLM] at hex
  exact isCompact_dsupport_of_exists_eventually_eq_one hex

@[simp] theorem pairingOne_zero : pairingOne (0 : 𝓢'(ℝ, ℂ)) = 0 := by
  have h0 : Distribution.dsupport (0 : 𝓢'(ℝ, ℂ)) = ∅ := (dsupport_eq_empty_iff 0).mpr rfl
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one
    (n := ⊤) (Ω := (⊤ : Opens ℝ)) isCompact_empty (subset_univ _)
  rw [pairingOne_eq_apply (h0 ▸ hχ), zero_apply]

@[simp] theorem pairingOne_delta (a : ℝ) : pairingOne (delta a : 𝓢'(ℝ, ℂ)) = 1 := by
  have ha : IsCompact (Distribution.dsupport (delta a : 𝓢'(ℝ, ℂ))) := by
    rw [Distribution.TemperedDistribution.dsupport_delta]; exact isCompact_singleton
  obtain ⟨χ, hχ, -⟩ :=
    TestFunction.exists_eventually_eq_one (n := ⊤) (Ω := (⊤ : Opens ℝ)) ha (subset_univ _)
  rw [pairingOne_eq_apply hχ, delta_apply, TestFunction.toSchwartzCLM_apply,
    hχ.self_of_nhdsSet a (by rw [Distribution.TemperedDistribution.dsupport_delta]; rfl),
    Complex.ofReal_one]

/-- A finite measure supported on `[a, b]` has distributional support in `[a, b]`. -/
theorem dsupport_measure_subset_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hμ : μ (Set.Icc a b)ᶜ = 0) :
    Distribution.dsupport μ.toTemperedDistribution ⊆ Set.Icc a b := by
  have hvan : Distribution.IsVanishingOn μ.toTemperedDistribution (Set.Icc a b)ᶜ := fun φ hφ ↦ by
    rw [Measure.toTemperedDistribution_apply μ φ]
    exact integral_eq_zero_of_ae ((ae_iff.mpr hμ).mono fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hφ hmem hx)
  exact fun x hx ↦
    (Distribution.mem_dsupport_iff x).mp hx (Set.Icc a b) (by simpa using hvan) isClosed_Icc

/-- A finite measure vanishing outside a compact interval has compact distributional support. -/
theorem isCompact_dsupport_measure {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∃ a b : ℝ, μ (Set.Icc a b)ᶜ = 0) :
    IsCompact (Distribution.dsupport μ.toTemperedDistribution) :=
  let ⟨_, _, hab⟩ := hμ
  isCompact_Icc.of_isClosed_subset Distribution.isClosed_dsupport (dsupport_measure_subset_Icc hab)

/-- Pairing `1` with a compactly supported finite measure yields its total mass. -/
theorem pairingOne_measure {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∃ a b : ℝ, μ (Set.Icc a b)ᶜ = 0) :
    pairingOne μ.toTemperedDistribution = ((μ Set.univ).toReal : ℂ) := by
  obtain ⟨a, b, hab⟩ := hμ
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one
    (n := ⊤) (Ω := (⊤ : Opens ℝ)) isCompact_Icc (subset_univ _)
  rw [pairingOne_eq_apply (hχ.filter_mono (nhdsSet_mono (dsupport_measure_subset_Icc hab))),
    Measure.toTemperedDistribution_apply μ, integral_congr_ae (g := fun _ ↦ (1 : ℂ))
      ((ae_iff.mpr hab).mono fun x hx ↦ by simp [hχ.self_of_nhdsSet x hx]), integral_const]
  simp [Measure.real_def]

/-- Additivity of `pairingOne` on compactly supported tempered distributions. -/
theorem pairingOne_add {u v : 𝓢'(ℝ, ℂ)} (hu : IsCompact (Distribution.dsupport u))
    (hv : IsCompact (Distribution.dsupport v)) :
    pairingOne (u + v) = pairingOne u + pairingOne v := by
  have hu' : IsCompact (Distribution.dsupport (toDistributionLM u)) := by
    rwa [← dsupport_eq_dsupport_toDistributionLM]
  have hv' : IsCompact (Distribution.dsupport (toDistributionLM v)) := by
    rwa [← dsupport_eq_dsupport_toDistributionLM]
  rw [pairingOne_def, pairingOne_def, pairingOne_def,
    show ⇑(toDistributionLM (u + v)) = ⇑(toDistributionLM u) + ⇑(toDistributionLM v) from by
      ext φ; simp]
  exact Distribution.augmentation_add (toDistributionLM u) (toDistributionLM v) hu' (subset_univ _)
    hv' (subset_univ _) (1 : ℝ)

/-- Complex homogeneity of `pairingOne`. -/
theorem pairingOne_smul (c : ℂ) (u : 𝓢'(ℝ, ℂ)) : pairingOne (c • u) = c * pairingOne u := by
  rw [pairingOne_def, pairingOne_def,
    show ⇑(toDistributionLM (c • u)) = c • ⇑(toDistributionLM u) from by ext φ; simp]
  exact Distribution.augmentation_smul (⇑(toDistributionLM u)) c (1 : ℝ)

/-- The canonical tempered distribution associated to the indicator function `1_{[a, b]}`. -/
def indicatorIccDistribution (a b : ℝ) : 𝓢'(ℝ, ℂ) :=
  @Measure.toTemperedDistribution ℝ _ _ _ _ _ (volume.restrict (Set.Icc a b))
    (@MeasureTheory.IsFiniteMeasure.instHasTemperateGrowth _ _ _ _ ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact measure_Icc_lt_top⟩)

/-- Definitional unfolding of `PaperLib.TemperedDistribution.indicatorIccDistribution`. -/
theorem indicatorIccDistribution_def (a b : ℝ) :
    indicatorIccDistribution a b =
      @Measure.toTemperedDistribution ℝ _ _ _ _ _ (volume.restrict (Set.Icc a b))
        (@MeasureTheory.IsFiniteMeasure.instHasTemperateGrowth _ _ _ _ ⟨by
          rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
          exact measure_Icc_lt_top⟩) := by
  rfl

@[simp, grind =] theorem indicatorIccDistribution_apply (a b : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    indicatorIccDistribution a b ψ = ∫ t in Set.Icc a b, ψ t := by
  rw [indicatorIccDistribution_def]
  exact @Measure.toTemperedDistribution_apply ℝ _ _ _ _ _ (volume.restrict (Set.Icc a b)) _ ψ

/-- Evaluating `indicatorIccDistribution a b` as a full-line integral against `1_{[a, b]}`. -/
theorem indicatorIccDistribution_apply_eq_indicator (a b : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    indicatorIccDistribution a b ψ =
      ∫ t : ℝ, Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℂ)) t * ψ t := by
  rw [indicatorIccDistribution_apply, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Icc a b <;> simp [ht]

@[simp] theorem pairingOne_indicator_Icc_zero_one :
    pairingOne (indicatorIccDistribution 0 1) = 1 := by
  let _ : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact measure_Icc_lt_top⟩
  rw [indicatorIccDistribution_def, pairingOne_measure (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
    ⟨0, 1, by rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]⟩,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
  norm_num

end PairingOne

section FourierLaplace

/-- Smoothness of `x ↦ (χ x : ℂ) * exp (-2πi x ζ)`. -/
lemma contDiff_cutoffExp (χ : 𝓓((⊤ : Opens ℝ), ℝ)) (ζ : ℂ) :
    ContDiff ℝ ∞ fun x : ℝ ↦ (χ x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x * ζ) :=
  (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul ((Complex.contDiff_exp (𝕜 := ℝ)).comp
    (((contDiff_const (𝕜 := ℝ) (E := ℝ) (c := (-2 * (Real.pi : ℂ) * Complex.I : ℂ))).mul
      Complex.ofRealCLM.contDiff).mul (contDiff_const (𝕜 := ℝ) (E := ℝ) (c := ζ))))

/-- The Schwartz function `x ↦ (χ x : ℂ) * exp (-2πi x ζ)`. -/
def cutoffExpSchwartz (χ : 𝓓((⊤ : Opens ℝ), ℝ)) (ζ : ℂ) : 𝓢(ℝ, ℂ) :=
  ((χ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right).toSchwartzMap
    (contDiff_cutoffExp χ ζ)

/-- Definitional unfolding of `PaperLib.TemperedDistribution.cutoffExpSchwartz`. -/
theorem cutoffExpSchwartz_def (χ : 𝓓((⊤ : Opens ℝ), ℝ)) (ζ : ℂ) :
    cutoffExpSchwartz χ ζ =
      ((χ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right).toSchwartzMap
        (contDiff_cutoffExp χ ζ) := by rfl

@[simp, grind =] theorem cutoffExpSchwartz_apply (χ : 𝓓((⊤ : Opens ℝ), ℝ)) (ζ : ℂ) (x : ℝ) :
    cutoffExpSchwartz χ ζ x = (χ x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x * ζ) := by rfl

@[simp] theorem cutoffExpSchwartz_zero (χ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    cutoffExpSchwartz χ 0 = TestFunction.toSchwartzCLM χ := by ext x; simp

/-- The Fourier--Laplace transform `ζ ↦ u (cutoffExpSchwartz χ ζ)` on compactly supported `u`. -/
def fourierLaplace (u : 𝓢'(ℝ, ℂ)) (ζ : ℂ) : ℂ :=
  @dite ℂ (IsCompact (Distribution.dsupport u)) (Classical.propDecidable _)
    (fun h ↦ u (cutoffExpSchwartz (TestFunction.exists_eventually_eq_one
      (n := ⊤) (Ω := (⊤ : Opens ℝ)) h (Set.subset_univ (Distribution.dsupport u))).choose ζ))
    (fun _ ↦ 0)

/-- Definitional unfolding of `PaperLib.TemperedDistribution.fourierLaplace`. -/
theorem fourierLaplace_def (u : 𝓢'(ℝ, ℂ)) (ζ : ℂ) :
    fourierLaplace u ζ = @dite ℂ (IsCompact (Distribution.dsupport u)) (Classical.propDecidable _)
      (fun h ↦ u (cutoffExpSchwartz (TestFunction.exists_eventually_eq_one
        (n := ⊤) (Ω := (⊤ : Opens ℝ)) h (Set.subset_univ (Distribution.dsupport u))).choose ζ))
      (fun _ ↦ 0) := by rfl

/-- Outside compactly supported tempered distributions, `fourierLaplace` defaults to `0`. -/
theorem fourierLaplace_of_not_isCompact {u : 𝓢'(ℝ, ℂ)}
    (h : ¬ IsCompact (Distribution.dsupport u)) (ζ : ℂ) : fourierLaplace u ζ = 0 := by
  rw [fourierLaplace_def, dite_eq_right h]

/-- Independence of cutoff for `fourierLaplace`. -/
theorem fourierLaplace_eq_apply {u : 𝓢'(ℝ, ℂ)} {χ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hχ : ∀ᶠ x in 𝓝ˢ (Distribution.dsupport u), χ x = 1) (ζ : ℂ) :
    fourierLaplace u ζ = u (cutoffExpSchwartz χ ζ) := by
  have hu := isCompact_dsupport_of_exists_eventually_eq_one ⟨χ, hχ⟩
  rw [fourierLaplace_def, dite_eq_left hu]
  refine apply_eq_apply_of_eventuallyEq ?_
  filter_upwards [(TestFunction.exists_eventually_eq_one (n := ⊤) (Ω := (⊤ : Opens ℝ)) hu
    (Set.subset_univ (Distribution.dsupport u))).choose_spec.1, hχ] with x hx1 hx2
  rw [cutoffExpSchwartz_apply, cutoffExpSchwartz_apply, hx2, hx1]

@[simp] theorem fourierLaplace_zero_eq_pairingOne (u : 𝓢'(ℝ, ℂ)) :
    fourierLaplace u 0 = pairingOne u := by
  by_cases hu : IsCompact (Distribution.dsupport u)
  · obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one
      (n := ⊤) (Ω := (⊤ : Opens ℝ)) hu (Set.subset_univ _)
    rw [fourierLaplace_eq_apply hχ, cutoffExpSchwartz_zero, pairingOne_eq_apply hχ]
  · rw [fourierLaplace_of_not_isCompact hu, pairingOne_of_not_isCompact hu]

@[simp] theorem fourierLaplace_zero_left (ζ : ℂ) : fourierLaplace (0 : 𝓢'(ℝ, ℂ)) ζ = 0 := by
  have h0 : Distribution.dsupport (0 : 𝓢'(ℝ, ℂ)) = ∅ := (dsupport_eq_empty_iff 0).mpr rfl
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one
    (n := ⊤) (Ω := (⊤ : Opens ℝ)) isCompact_empty (subset_univ _)
  rw [fourierLaplace_eq_apply (h0 ▸ hχ), zero_apply]

/-- Additivity of `fourierLaplace` on compactly supported tempered distributions. -/
theorem fourierLaplace_add {u v : 𝓢'(ℝ, ℂ)} (hu : IsCompact (Distribution.dsupport u))
    (hv : IsCompact (Distribution.dsupport v)) (ζ : ℂ) :
    fourierLaplace (u + v) ζ = fourierLaplace u ζ + fourierLaplace v ζ := by
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one
    (n := ⊤) (Ω := (⊤ : Opens ℝ)) (hu.union hv) (subset_univ _)
  have hsub :
      Distribution.dsupport (u + v) ⊆ Distribution.dsupport u ∪ Distribution.dsupport v := by
    rw [dsupport_eq_dsupport_toDistributionLM, dsupport_eq_dsupport_toDistributionLM,
      dsupport_eq_dsupport_toDistributionLM,
      show ⇑(toDistributionLM (u + v)) = ⇑(toDistributionLM u) + ⇑(toDistributionLM v) from by
        ext φ; simp]
    exact Distribution.dsupport_add_subset ⇑(toDistributionLM u) ⇑(toDistributionLM v)
  rw [fourierLaplace_eq_apply (hχ.filter_mono (nhdsSet_mono hsub)),
    fourierLaplace_eq_apply (hχ.filter_mono (nhdsSet_mono subset_union_left)),
    fourierLaplace_eq_apply (hχ.filter_mono (nhdsSet_mono subset_union_right)), add_apply]

/-- Complex homogeneity of `fourierLaplace`. -/
theorem fourierLaplace_smul (c : ℂ) (u : 𝓢'(ℝ, ℂ)) (ζ : ℂ) :
    fourierLaplace (c • u) ζ = c * fourierLaplace u ζ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hds : Distribution.dsupport (c • u) = Distribution.dsupport u := subset_antisymm
      (Distribution.dsupport_subset_dsupport fun _ _ hs φ hφ ↦ by simp [hs φ hφ])
      (Distribution.dsupport_subset_dsupport fun _ _ hs φ hφ ↦
        (mul_eq_zero.mp (hs φ hφ)).resolve_left hc)
    by_cases hu : IsCompact (Distribution.dsupport u)
    · obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one
        (n := ⊤) (Ω := (⊤ : Opens ℝ)) hu (subset_univ _)
      rw [fourierLaplace_eq_apply (by rwa [hds]), fourierLaplace_eq_apply hχ,
        smul_apply, smul_eq_mul]
    · have hcu : ¬ IsCompact (Distribution.dsupport (c • u)) := by rwa [hds]
      rw [fourierLaplace_of_not_isCompact hcu, fourierLaplace_of_not_isCompact hu, mul_zero]

@[simp] theorem fourierLaplace_delta (a : ℝ) (ζ : ℂ) :
    fourierLaplace (delta a : 𝓢'(ℝ, ℂ)) ζ = Complex.exp (-2 * Real.pi * Complex.I * a * ζ) := by
  have ha : IsCompact (Distribution.dsupport (delta a : 𝓢'(ℝ, ℂ))) := by
    rw [Distribution.TemperedDistribution.dsupport_delta]; exact isCompact_singleton
  obtain ⟨χ, hχ, -⟩ :=
    TestFunction.exists_eventually_eq_one (n := ⊤) (Ω := (⊤ : Opens ℝ)) ha (subset_univ _)
  rw [fourierLaplace_eq_apply hχ, delta_apply, cutoffExpSchwartz_apply,
    hχ.self_of_nhdsSet a (by rw [Distribution.TemperedDistribution.dsupport_delta]; rfl),
    Complex.ofReal_one, one_mul]

/-- Fourier--Laplace transform of a compactly supported finite measure. -/
theorem fourierLaplace_measure {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∃ a b : ℝ, μ (Set.Icc a b)ᶜ = 0) (ζ : ℂ) :
    fourierLaplace μ.toTemperedDistribution ζ =
      ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * x * ζ) ∂μ := by
  obtain ⟨a, b, hab⟩ := hμ
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one
    (n := ⊤) (Ω := (⊤ : Opens ℝ)) isCompact_Icc (subset_univ _)
  rw [fourierLaplace_eq_apply (hχ.filter_mono (nhdsSet_mono (dsupport_measure_subset_Icc hab))),
    Measure.toTemperedDistribution_apply μ]
  refine integral_congr_ae ((ae_iff.mpr hab).mono fun x hx ↦ ?_)
  rw [cutoffExpSchwartz_apply, hχ.self_of_nhdsSet x hx, Complex.ofReal_one, one_mul]

/-- Along `ℝ`, `fourierLaplace μ.toTemperedDistribution ξ` equals
`∫ x, Real.fourierChar (-(x * ξ)) ∂μ`. -/
theorem fourierLaplace_measure_ofReal {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∃ a b : ℝ, μ (Set.Icc a b)ᶜ = 0) (ξ : ℝ) :
    fourierLaplace μ.toTemperedDistribution (ξ : ℂ) =
      ∫ x : ℝ, (Real.fourierChar (-(x * ξ)) : ℂ) ∂μ := by
  rw [fourierLaplace_measure hμ]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [Real.fourierChar_apply]; congr 1; push_cast; ring

private noncomputable def cutoffExpTest (χ : 𝓓((⊤ : Opens ℝ), ℝ)) (ζ : ℂ) :
    𝓓((⊤ : Opens ℝ), ℂ) :=
  ⟨fun x : ℝ ↦ (χ x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x * ζ),
    contDiff_cutoffExp χ ζ, (χ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right,
    fun _ _ ↦ trivial⟩

private lemma cutoffExpTest_apply (χ : 𝓓((⊤ : Opens ℝ), ℝ)) (ζ : ℂ) (x : ℝ) :
    cutoffExpTest χ ζ x = (χ x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x * ζ) := rfl

private lemma toSchwartzMapCLM_cutoffExpTest (χ : 𝓓((⊤ : Opens ℝ), ℝ)) (ζ : ℂ) :
    TestFunction.toSchwartzMapCLMOneDimDistribution (cutoffExpTest χ ζ) =
      cutoffExpSchwartz χ ζ := by
  ext x; simp [cutoffExpTest]

private lemma norm_neg_two_pi_I_mul_ofReal (x : ℝ) :
    ‖-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)‖ = 2 * Real.pi * |x| := by
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

private lemma iteratedDeriv_cexp_const_mul (w : ℂ) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ Complex.exp (w * (s : ℂ))) t =
      w ^ m * Complex.exp (w * (t : ℂ)) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have hd : deriv (fun s : ℝ ↦ Complex.exp (w * (s : ℂ))) =
        fun s : ℝ ↦ w * Complex.exp (w * (s : ℂ)) := funext fun s ↦
      (((Complex.hasDerivAt_exp (w * (s : ℂ))).comp s
        (by simpa using Complex.ofRealCLM.hasDerivAt.const_mul w)).congr_deriv (by ring)).deriv
    rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field, ih t, pow_succ']; ring

private lemma iteratedDeriv_cutoffExpTest_eq (χ : 𝓓((⊤ : Opens ℝ), ℝ)) (ζ : ℂ) (i : ℕ) (x : ℝ) :
    iteratedDeriv i (cutoffExpTest χ ζ : ℝ → ℂ) x =
      ∑ j ∈ Finset.range (i + 1), (i.choose j : ℂ) * iteratedDeriv j (fun t : ℝ ↦ (χ t : ℂ)) x *
        ((-2 * Real.pi * Complex.I * ζ) ^ (i - j) *
          Complex.exp (-2 * Real.pi * Complex.I * x * ζ)) := by
  have hce : (cutoffExpTest χ ζ : ℝ → ℂ) =
      (fun t : ℝ ↦ (χ t : ℂ)) * (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * ζ * t)) :=
    funext fun t ↦ by simp only [Pi.mul_apply, cutoffExpTest_apply]; ring_nf
  have hcd1 : ContDiffAt ℝ i (fun t : ℝ ↦ (χ t : ℂ)) x :=
    (Complex.ofRealCLM.contDiff.comp χ.contDiff).contDiffAt.of_le (by simp)
  have hcd2 : ContDiffAt ℝ i (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * ζ * t)) x :=
    ((Complex.contDiff_exp (𝕜 := ℝ)).comp ((contDiff_const (𝕜 := ℝ) (E := ℝ)
      (c := (-2 * (Real.pi : ℂ) * Complex.I * ζ : ℂ))).mul
      Complex.ofRealCLM.contDiff)).contDiffAt.of_le (mod_cast le_top)
  rw [hce, iteratedDeriv_mul hcd1 hcd2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [iteratedDeriv_cexp_const_mul]; ring_nf

private lemma exists_bound_iteratedDeriv_of_hasCompactSupport {f : ℝ → ℂ}
    (hfc : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f) (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j ≤ N, ∀ x : ℝ, ‖iteratedDeriv j f x‖ ≤ M := by
  have hb : ∀ j : ℕ, ∃ C : ℝ, ∀ x : ℝ, ‖iteratedDeriv j f x‖ ≤ C := fun j ↦ by
    have hcs : HasCompactSupport (fun x : ℝ ↦ ‖iteratedDeriv j f x‖) :=
      HasCompactSupport.of_support_subset_isCompact hfc.isCompact fun x hx ↦ by
        rw [Function.mem_support, norm_ne_zero_iff] at hx
        exact tsupport_iteratedFDeriv_subset (𝕜 := ℝ) j (subset_tsupport (iteratedFDeriv ℝ j f)
          fun h0 ↦ hx (by simp [iteratedDeriv_eq_iteratedFDeriv, h0]))
    obtain ⟨C, hC⟩ :=
      ((hfs.continuous_iteratedDeriv j (by simp)).norm).bddAbove_range_of_hasCompactSupport hcs
    exact ⟨C, fun x ↦ hC (mem_range_self x)⟩
  choose B hB using hb
  refine ⟨∑ j ∈ Finset.range (N + 1), max (B j) 0,
    Finset.sum_nonneg fun j _ ↦ le_max_right _ _, fun j hj x ↦
      (hB j x).trans ((le_max_left (B j) 0).trans (Finset.single_le_sum
        (fun m _ ↦ le_max_right (B m) 0) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))⟩

private lemma exists_clm_complexPairing_factor (u : 𝓢'(ℝ, ℂ)) (K : Compacts ℝ) :
    ∃ (N : ℕ) (L : (Fin (N + 1) → (ℝ →ᵇ ℂ)) →L[ℂ] ℂ)
      (J : 𝓓((⊤ : Opens ℝ), ℂ) →ₗ[ℂ] (Fin (N + 1) → (ℝ →ᵇ ℂ))),
      (∀ φ i x, J φ i x = iteratedDeriv i.1 (φ : ℝ → ℂ) x) ∧
      ∀ φ : 𝓓((⊤ : Opens ℝ), ℂ), tsupport (φ : ℝ → ℂ) ⊆ K →
        (toDistributionLM u).complexPairing φ = L (J φ) := by
  obtain ⟨N, C, hC, hP⟩ :=
    Distribution.exists_norm_complexPairing_le (toDistributionLM u) (Set.subset_univ (K : Set ℝ))
  let J : 𝓓((⊤ : Opens ℝ), ℂ) →ₗ[ℂ] (Fin (N + 1) → (ℝ →ᵇ ℂ)) :=
    { toFun φ i := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x : ℝ ↦ iteratedDeriv i.1 (φ : ℝ → ℂ) x)
        (φ.contDiff.continuous_iteratedDeriv i.1 (by simp))
        (Classical.choose (exists_bound_iteratedDeriv_of_hasCompactSupport
          φ.hasCompactSupport φ.contDiff N))
        fun x ↦ (Classical.choose_spec (exists_bound_iteratedDeriv_of_hasCompactSupport
          φ.hasCompactSupport φ.contDiff N)).2 i.1 (Nat.lt_succ_iff.mp i.2) x
      map_add' φ₁ φ₂ := by
        ext i x; change iteratedDeriv i.1 (⇑φ₁ + ⇑φ₂) x = _
        exact iteratedDeriv_add (φ₁.contDiff.contDiffAt.of_le (by simp))
          (φ₂.contDiff.contDiffAt.of_le (by simp))
      map_smul' c φ := by
        ext i x; change iteratedDeriv i.1 (c • ⇑φ) x = c * iteratedDeriv i.1 (⇑φ) x
        rw [iteratedDeriv_const_smul_field]; rfl }
  let SK : Submodule ℂ 𝓓((⊤ : Opens ℝ), ℂ) :=
    { carrier := {φ | tsupport (φ : ℝ → ℂ) ⊆ K}
      add_mem' h₁ h₂ := (tsupport_add _ _).trans (union_subset h₁ h₂)
      zero_mem' := by simp
      smul_mem' c φ hφ := by
        rw [Set.mem_ofPred_eq] at hφ ⊢; rw [show (⇑(c • φ) : ℝ → ℂ) = fun x ↦ c • φ x from rfl]
        exact (tsupport_smul_subset_right (fun _ : ℝ ↦ c) (φ : ℝ → ℂ)).trans hφ }
  have hle : ∀ φ ∈ SK, ‖(toDistributionLM u).complexPairing φ‖ ≤ C * ‖J φ‖ := fun φ hφ ↦
    hP φ hφ ‖J φ‖ (norm_nonneg _) fun i hi x ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact (BoundedContinuousFunction.norm_coe_le_norm (J φ ⟨i, Nat.lt_succ_of_le hi⟩) x).trans
        (norm_le_pi_norm (J φ) _)
  have hinj : ∀ φ₁ ∈ SK, ∀ φ₂ ∈ SK, J φ₁ = J φ₂ →
      (toDistributionLM u).complexPairing φ₁ = (toDistributionLM u).complexPairing φ₂ :=
    fun φ₁ h₁ φ₂ h₂ hJ ↦ by
      have hsub := hle (φ₁ - φ₂) (SK.sub_mem h₁ h₂)
      rw [map_sub, map_sub, hJ, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero]
        at hsub; exact hsub
  classical
  let L₀ : SK.map J →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun y := (toDistributionLM u).complexPairing y.2.choose
      map_add' y₁ y₂ := by
        rw [hinj (y₁ + y₂).2.choose (y₁ + y₂).2.choose_spec.1 (y₁.2.choose + y₂.2.choose)
          (SK.add_mem y₁.2.choose_spec.1 y₂.2.choose_spec.1)
          (by rw [map_add, y₁.2.choose_spec.2, y₂.2.choose_spec.2, (y₁ + y₂).2.choose_spec.2]; rfl),
          map_add]
      map_smul' c y := by
        rw [hinj (c • y).2.choose (c • y).2.choose_spec.1 (c • y.2.choose)
          (SK.smul_mem c y.2.choose_spec.1)
          (by rw [map_smul, y.2.choose_spec.2, (c • y).2.choose_spec.2]; rfl), map_smul,
          RingHom.id_apply, smul_eq_mul] }
    C fun y ↦ (hle _ y.2.choose_spec.1).trans_eq (by rw [y.2.choose_spec.2]; rfl)
  obtain ⟨L, hL_ext, -⟩ := exists_extension_norm_eq (SK.map J) L₀
  refine ⟨N, L, J, fun _ _ _ ↦ rfl, fun φ hφ ↦ ?_⟩
  have hy : J φ ∈ SK.map J := ⟨φ, hφ, rfl⟩
  change (toDistributionLM u).complexPairing φ = L (⟨J φ, hy⟩ : SK.map J)
  rw [hL_ext ⟨J φ, hy⟩]
  exact (hinj _ (⟨J φ, hy⟩ : SK.map J).2.choose_spec.1 φ hφ
    (⟨J φ, hy⟩ : SK.map J).2.choose_spec.2).symm

private lemma norm_cexp_two_pi_I_le {B x : ℝ} (hx : |x| ≤ B) (ζ : ℂ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * x * ζ)‖ ≤ Real.exp (2 * Real.pi * B * |ζ.im|) := by
  rw [Complex.norm_exp, show (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * ζ).re =
    2 * Real.pi * x * ζ.im from by simp [Complex.mul_re, Complex.mul_im]]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]; gcongr

private noncomputable def bcfMulCexp (f : ℝ → ℂ) (hf_cont : Continuous f) {B M : ℝ} (hM : 0 ≤ M)
    (hf0 : ∀ x, B < |x| → f x = 0) (hfM : ∀ x, ‖f x‖ ≤ M) (ζ : ℂ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ f x * Complex.exp (-2 * Real.pi * Complex.I * x * ζ))
    (hf_cont.mul (by fun_prop)) (M * Real.exp (2 * Real.pi * max B 0 * |ζ.im|)) fun x ↦ by
      by_cases hxB : |x| ≤ max B 0
      · rw [norm_mul]; exact mul_le_mul (hfM x) (norm_cexp_two_pi_I_le hxB ζ) (norm_nonneg _) hM
      · rw [hf0 x ((le_max_left B 0).trans_lt (not_le.mp hxB)), zero_mul, norm_zero]; positivity

private lemma differentiable_bcfMulCexp (f : ℝ → ℂ) (hf_cont : Continuous f) {B M : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hf0 : ∀ x, B < |x| → f x = 0) (hfM : ∀ x, ‖f x‖ ≤ M) :
    Differentiable ℂ (bcfMulCexp f hf_cont hM hf0 hfM) := fun ζ₀ ↦ by
  let D₀ : ℝ →ᵇ ℂ := bcfMulCexp (fun x ↦ f x * (-2 * Real.pi * Complex.I * x))
    (hf_cont.mul (by fun_prop)) (B := B) (M := M * (2 * Real.pi * B)) (by positivity)
    (fun x hx ↦ by rw [hf0 x hx, zero_mul]) (fun x ↦ by
      by_cases hx : |x| ≤ B
      · rw [norm_mul, norm_neg_two_pi_I_mul_ofReal]
        exact mul_le_mul (hfM x) (mul_le_mul_of_nonneg_left hx Real.two_pi_pos.le)
          (by positivity) hM
      · rw [hf0 x (not_le.mp hx), zero_mul, norm_zero]; positivity) ζ₀
  have hder : HasDerivAt (bcfMulCexp f hf_cont hM hf0 hfM) D₀ ζ₀ := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
    let C₀ : ℝ := M * Real.exp (2 * Real.pi * B * |ζ₀.im|) * (2 * Real.pi * B) ^ 2
    have hball : ∀ᶠ h : ℂ in 𝓝 0, ‖h‖ ≤ min (2 * Real.pi * B + 1)⁻¹ (ε / (C₀ + 1)) :=
      continuous_norm.continuousAt.tendsto.eventually (ge_mem_nhds (by
        simpa only [norm_zero] using lt_min (by positivity : (0 : ℝ) < (2 * Real.pi * B + 1)⁻¹)
          (div_pos hε (by positivity : 0 < C₀ + 1))))
    filter_upwards [hball] with h hh
    have hh1 : 2 * Real.pi * B * ‖h‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hh.trans (min_le_left _ _)) (by positivity)).trans
        ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq
          (mul_inv_cancel₀ (by positivity)))
    have hh2 : C₀ * ‖h‖ ≤ ε :=
      (mul_le_mul_of_nonneg_left (hh.trans (min_le_right _ _)) (by positivity)).trans
        ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq
          (mul_div_cancel₀ ε (by positivity)))
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦ ?_
    change ‖bcfMulCexp f hf_cont hM hf0 hfM (ζ₀ + h) x -
        bcfMulCexp f hf_cont hM hf0 hfM ζ₀ x - h * D₀ x‖ ≤ ε * ‖h‖
    by_cases hxB : |x| ≤ B
    · have hfac : bcfMulCexp f hf_cont hM hf0 hfM (ζ₀ + h) x -
          bcfMulCexp f hf_cont hM hf0 hfM ζ₀ x - h * D₀ x =
          f x * Complex.exp (-2 * Real.pi * Complex.I * x * ζ₀) *
            (Complex.exp (-2 * Real.pi * Complex.I * x * h) - 1 -
              (-2 * Real.pi * Complex.I * x * h)) := by
        change f x * Complex.exp (-2 * Real.pi * Complex.I * x * (ζ₀ + h)) -
            f x * Complex.exp (-2 * Real.pi * Complex.I * x * ζ₀) - h * (f x *
              (-2 * Real.pi * Complex.I * x) * Complex.exp (-2 * Real.pi * Complex.I * x * ζ₀)) = _
        rw [show Complex.exp (-2 * Real.pi * Complex.I * x * (ζ₀ + h)) =
          Complex.exp (-2 * Real.pi * Complex.I * x * ζ₀) *
            Complex.exp (-2 * Real.pi * Complex.I * x * h) from by
          rw [← Complex.exp_add]; congr 1; ring]; ring
      have harg : ‖-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * h‖ ≤ 1 := by
        rw [norm_mul, norm_neg_two_pi_I_mul_ofReal]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxB Real.two_pi_pos.le)
          (norm_nonneg h)).trans hh1
      have hrem : ‖Complex.exp (-2 * Real.pi * Complex.I * x * h) - 1 -
            (-2 * Real.pi * Complex.I * x * h)‖ ≤ (2 * Real.pi * B) ^ 2 * ‖h‖ ^ 2 :=
        (Complex.norm_exp_sub_one_sub_id_le harg).trans (by
          rw [norm_mul, norm_neg_two_pi_I_mul_ofReal, mul_pow]; gcongr)
      rw [hfac, norm_mul, norm_mul]
      calc ‖f x‖ * ‖Complex.exp (-2 * Real.pi * Complex.I * x * ζ₀)‖ *
            ‖Complex.exp (-2 * Real.pi * Complex.I * x * h) - 1 -
              (-2 * Real.pi * Complex.I * x * h)‖
          ≤ M * Real.exp (2 * Real.pi * B * |ζ₀.im|) * ((2 * Real.pi * B) ^ 2 * ‖h‖ ^ 2) :=
            mul_le_mul (mul_le_mul (hfM x) (norm_cexp_two_pi_I_le hxB ζ₀) (norm_nonneg _) hM)
              hrem (norm_nonneg _) (by positivity)
        _ = (C₀ * ‖h‖) * ‖h‖ := by dsimp [C₀]; ring
        _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hh2 (norm_nonneg h)
    · have hx0 : f x = 0 := hf0 x (not_le.mp hxB)
      change ‖f x * _ - f x * _ - h * (f x * _ * _)‖ ≤ ε * ‖h‖
      simp only [hx0, zero_mul, sub_self, mul_zero, norm_zero]; positivity
  exact hder.differentiableAt

private lemma differentiable_cutoffExp_jetBCF (χ : 𝓓((⊤ : Opens ℝ), ℝ)) (N : ℕ)
    (J : 𝓓((⊤ : Opens ℝ), ℂ) →ₗ[ℂ] (Fin (N + 1) → (ℝ →ᵇ ℂ)))
    (hJ : ∀ φ i x, J φ i x = iteratedDeriv i.1 (φ : ℝ → ℂ) x) :
    Differentiable ℂ (fun ζ : ℂ ↦ J (cutoffExpTest χ ζ)) := by
  obtain ⟨B, hB⟩ := χ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let B' : ℝ := max B 0
  have hsupp_χ : ∀ j : ℕ, ∀ x : ℝ, B' < |x| →
      iteratedDeriv j (fun t : ℝ ↦ (χ t : ℂ)) x = 0 := fun j x hx ↦ by
    have h0 : (fun t : ℝ ↦ (χ t : ℂ)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hy.not_ge
        ((by simpa [Metric.mem_closedBall, Real.dist_eq] using hB hm : |y| ≤ B).trans
          (le_max_left _ _))]
    rw [h0.iteratedDeriv_eq j]; simp
  obtain ⟨Mχ, hMχ, hχ_bd⟩ := exists_bound_iteratedDeriv_of_hasCompactSupport
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp χ.contDiff) N
  let M : ℕ → ℂ → (ℝ →ᵇ ℂ) := fun j ζ ↦
    if hj : j ≤ N then bcfMulCexp (iteratedDeriv j (fun t : ℝ ↦ (χ t : ℂ)))
      ((Complex.ofRealCLM.contDiff.comp χ.contDiff).continuous_iteratedDeriv j (by simp))
      hMχ (hsupp_χ j) (hχ_bd j hj) ζ else 0
  have hM_diff : ∀ j : ℕ, Differentiable ℂ (M j) := fun j ↦ by
    by_cases hj : j ≤ N
    · simpa only [M, dite_eq_left hj] using
        differentiable_bcfMulCexp _ _ (le_max_right B 0) hMχ (hsupp_χ j) (hχ_bd j hj)
    · simpa only [M, dite_eq_right hj] using (differentiable_const (0 : ℝ →ᵇ ℂ))
  rw [differentiable_pi]; intro i
  rw [show (fun ζ : ℂ ↦ J (cutoffExpTest χ ζ) i) = fun ζ : ℂ ↦
      ∑ j ∈ Finset.range (i.1 + 1),
        ((i.1.choose j : ℂ) * (-2 * Real.pi * Complex.I * ζ) ^ (i.1 - j)) • M j ζ from by
    ext ζ x; rw [hJ, iteratedDeriv_cutoffExpTest_eq, sum_apply]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j ≤ N :=
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (Nat.lt_succ_iff.mp i.2)
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      show M j ζ x = iteratedDeriv j (fun t : ℝ ↦ (χ t : ℂ)) x *
        Complex.exp (-2 * Real.pi * Complex.I * x * ζ) from by simp only [M, dite_eq_left hjN]; rfl]
    ring]
  exact Differentiable.fun_sum fun j _ ↦ ((by fun_prop : Differentiable ℂ fun ζ : ℂ ↦
    (i.1.choose j : ℂ) * (-2 * Real.pi * Complex.I * ζ) ^ (i.1 - j)).smul (hM_diff j))

/-- **Entirety of the Fourier--Laplace transform.** -/
theorem differentiable_fourierLaplace {u : 𝓢'(ℝ, ℂ)} (hu : IsCompact (Distribution.dsupport u)) :
    Differentiable ℂ (fourierLaplace u) := by
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one
    (n := ⊤) (Ω := (⊤ : Opens ℝ)) hu (Set.subset_univ _)
  obtain ⟨N, L, J, hJ, hL⟩ :=
    exists_clm_complexPairing_factor u ⟨tsupport (χ : ℝ → ℝ), χ.hasCompactSupport⟩
  rw [show fourierLaplace u = fun ζ ↦ L (J (cutoffExpTest χ ζ)) from funext fun ζ ↦ by
    rw [fourierLaplace_eq_apply hχ, ← toSchwartzMapCLM_cutoffExpTest,
      ← complexPairing_toDistributionLM]
    exact hL (cutoffExpTest χ ζ) (closure_minimal (fun x hx ↦ by
      by_contra hxK; apply hx; rw [cutoffExpTest_apply, image_eq_zero_of_notMem_tsupport hxK,
        Complex.ofReal_zero, zero_mul]) (isClosed_tsupport _))]
  exact L.differentiable.comp (differentiable_cutoffExp_jetBCF χ N J hJ)

private lemma norm_iteratedDeriv_cutoffExp_le (χ : 𝓓((⊤ : Opens ℝ), ℝ)) {Mχ : ℝ}
    (hMχ : 0 ≤ Mχ) {N : ℕ}
    (hχ_bd : ∀ j ≤ N, ∀ x : ℝ, ‖iteratedDeriv j (fun t : ℝ ↦ (χ t : ℂ)) x‖ ≤ Mχ)
    {i : ℕ} (hi : i ≤ N) (ξ x : ℝ) :
    ‖iteratedDeriv i (cutoffExpTest χ (ξ : ℂ) : ℝ → ℂ) x‖ ≤
      (2 : ℝ) ^ N * Mχ * (2 * Real.pi + 1) ^ N * (1 + |ξ|) ^ N := by
  rw [iteratedDeriv_cutoffExpTest_eq]
  calc ‖∑ j ∈ Finset.range (i + 1), (i.choose j : ℂ) * iteratedDeriv j (fun t : ℝ ↦ (χ t : ℂ)) x *
          ((-2 * Real.pi * Complex.I * (ξ : ℂ)) ^ (i - j) *
            Complex.exp (-2 * Real.pi * Complex.I * x * ξ))‖
      ≤ ∑ j ∈ Finset.range (i + 1),
          (i.choose j : ℝ) * Mχ * ((2 * Real.pi + 1) ^ N * (1 + |ξ|) ^ N) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_exp,
            show (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ξ : ℂ)).re = 0 by simp,
            Real.exp_zero, mul_one, norm_neg_two_pi_I_mul_ofReal, mul_pow]
          have hjle : j ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hi
          have hij : i - j ≤ N := (Nat.sub_le i j).trans hi
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hχ_bd j hjle x) (Nat.cast_nonneg _))
            ?_ (by positivity) (by positivity)
          calc (2 * Real.pi) ^ (i - j) * |ξ| ^ (i - j)
              ≤ (2 * Real.pi + 1) ^ (i - j) * (1 + |ξ|) ^ (i - j) := by
                gcongr <;> linarith [Real.pi_pos]
            _ ≤ (2 * Real.pi + 1) ^ N * (1 + |ξ|) ^ N := by
                gcongr <;> linarith [Real.pi_pos, abs_nonneg ξ])
    _ = (2 : ℝ) ^ i * Mχ * ((2 * Real.pi + 1) ^ N * (1 + |ξ|) ^ N) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]; norm_cast; rw [Nat.sum_range_choose]
    _ ≤ (2 : ℝ) ^ N * Mχ * (2 * Real.pi + 1) ^ N * (1 + |ξ|) ^ N := by
        rw [← mul_assoc]; gcongr; exact one_le_two

/-- **Polynomial growth on `ℝ`.** -/
theorem exists_poly_bound_fourierLaplace_real {u : 𝓢'(ℝ, ℂ)}
    (hu : IsCompact (Distribution.dsupport u)) :
    ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ξ : ℝ, ‖fourierLaplace u (ξ : ℂ)‖ ≤ C * (1 + |ξ|) ^ M := by
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one
    (n := ⊤) (Ω := (⊤ : Opens ℝ)) hu (Set.subset_univ _)
  let K : Compacts ℝ := ⟨tsupport (χ : ℝ → ℝ), χ.hasCompactSupport⟩
  obtain ⟨N, C, hC, hP⟩ :=
    Distribution.exists_norm_complexPairing_le (toDistributionLM u) (Set.subset_univ (K : Set ℝ))
  obtain ⟨Mχ, hMχ, hχ_bd⟩ := exists_bound_iteratedDeriv_of_hasCompactSupport
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp χ.contDiff) N
  refine ⟨N, C * (2 ^ N * Mχ * (2 * Real.pi + 1) ^ N), by positivity, fun ξ ↦ ?_⟩
  rw [fourierLaplace_eq_apply hχ, ← toSchwartzMapCLM_cutoffExpTest,
    ← complexPairing_toDistributionLM]
  refine (hP (cutoffExpTest χ (ξ : ℂ)) (closure_minimal (fun x hx ↦ by
      by_contra hxK; apply hx; rw [cutoffExpTest_apply, image_eq_zero_of_notMem_tsupport hxK,
        Complex.ofReal_zero, zero_mul]) (isClosed_tsupport _))
    (2 ^ N * Mχ * (2 * Real.pi + 1) ^ N * (1 + |ξ|) ^ N) (by positivity) fun i hi x ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact norm_iteratedDeriv_cutoffExp_le χ hMχ hχ_bd hi ξ x).trans_eq (by ring)

private lemma integrable_of_polyGrowth_mul_norm_schwartz {E : Type*} [NormedAddCommGroup E]
    (g : 𝓢(ℝ, ℂ)) {C : ℝ} (hC : 0 ≤ C) (M : ℕ) {f : ℝ → E}
    (hf_meas : AEStronglyMeasurable f volume)
    (hbd : ∀ ξ : ℝ, ‖f ξ‖ ≤ C * (1 + |ξ|) ^ M * ‖g ξ‖) : Integrable f volume := by
  have hpow : ∀ ξ : ℝ, (1 + |ξ|) ^ M ≤ (2 : ℝ) ^ M * (1 + ‖ξ‖ ^ M) := fun ξ ↦ by
    have hmax : 1 + |ξ| ≤ 2 * max 1 |ξ| := by linarith [le_max_left 1 |ξ|, le_max_right 1 |ξ|]
    calc (1 + |ξ|) ^ M ≤ (2 * max 1 |ξ|) ^ M := pow_le_pow_left₀ (by positivity) hmax M
      _ = (2 : ℝ) ^ M * (max 1 |ξ|) ^ M := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ M * (1 + ‖ξ‖ ^ M) := mul_le_mul_of_nonneg_left (by
          rcases max_cases (1 : ℝ) |ξ| with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm, one_pow]; exact le_add_of_nonneg_right (by positivity)
          · rw [hm, Real.norm_eq_abs]; exact le_add_of_nonneg_left zero_le_one) (by positivity)
  refine (((g.integrable (μ := volume)).norm.add (g.integrable_pow_mul volume M)).const_mul
    (C * 2 ^ M)).mono hf_meas (Eventually.of_forall fun ξ ↦ ?_)
  calc ‖f ξ‖ ≤ C * (1 + |ξ|) ^ M * ‖g ξ‖ := hbd ξ
    _ ≤ C * (2 ^ M * (1 + ‖ξ‖ ^ M)) * ‖g ξ‖ := by gcongr; exact hpow ξ
    _ = C * 2 ^ M * ((fun a ↦ ‖g a‖) ξ + (fun x ↦ ‖x‖ ^ M * ‖g x‖) ξ) := by ring
    _ ≤ ‖C * 2 ^ M * ((fun a ↦ ‖g a‖) + fun x ↦ ‖x‖ ^ M * ‖g x‖) ξ‖ := by
        rw [Real.norm_eq_abs]; exact le_abs_self _

/-- Integrability of `ξ ↦ fourierLaplace u ξ * g ξ` for `g : 𝓢(ℝ, ℂ)`. -/
theorem integrable_fourierLaplace_mul {u : 𝓢'(ℝ, ℂ)} (hu : IsCompact (Distribution.dsupport u))
    (g : 𝓢(ℝ, ℂ)) : Integrable (fun ξ : ℝ ↦ fourierLaplace u (ξ : ℂ) * g ξ) := by
  obtain ⟨M, C, hC, hbd⟩ := exists_poly_bound_fourierLaplace_real hu
  refine integrable_of_polyGrowth_mul_norm_schwartz g hC M
    (((differentiable_fourierLaplace hu).continuous.comp Complex.continuous_ofReal).mul
      g.continuous).aestronglyMeasurable fun ξ ↦ ?_
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbd ξ) (norm_nonneg _)

private lemma iteratedDeriv_fourier_apply (g : 𝓢(ℝ, ℂ)) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (𝓕 g : 𝓢(ℝ, ℂ)) x =
      ∫ ξ : ℝ, (-2 * Real.pi * Complex.I * (ξ : ℂ)) ^ m *
        Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * g ξ := by
  induction m generalizing g with
  | zero =>
    rw [iteratedDeriv_zero, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [pow_zero, one_mul, smul_eq_mul]; congr 1; congr 1; push_cast; ring
  | succ m ih =>
    let g' : 𝓢(ℝ, ℂ) :=
      -(2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ x) g
    have hder : deriv (𝓕 g : 𝓢(ℝ, ℂ)) = ⇑(𝓕 g' : 𝓢(ℝ, ℂ)) := funext fun t ↦ by
      have hld := congrArg (fun ψ : 𝓢(ℝ, ℂ) ↦ ψ t) (SchwartzMap.lineDerivOp_fourier_eq g (1 : ℝ))
      rw [show (inner ℝ · (1 : ℝ) : ℝ → ℝ) = fun x : ℝ ↦ x from funext fun x ↦ by simp] at hld
      simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv, g'] using hld
    rw [iteratedDeriv_succ', hder, ih g']
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    have hsm : g' ξ = -(2 * Real.pi * Complex.I) * (ξ * g ξ) := by
      have hinn : (fun x : ℝ ↦ x).HasTemperateGrowth := by fun_prop
      simp [g', SchwartzMap.smulLeftCLM_apply_apply hinn, Complex.real_smul]
    dsimp only; rw [hsm, pow_succ']; ring

/-- **Distributional Fourier representation.** For compactly supported `u : 𝓢'(ℝ, ℂ)` and
`g : 𝓢(ℝ, ℂ)`, `(𝓕 u) g = ∫ ξ : ℝ, fourierLaplace u ξ * g ξ`. -/
theorem fourier_apply_eq_integral_fourierLaplace {u : 𝓢'(ℝ, ℂ)}
    (hu : IsCompact (Distribution.dsupport u)) (g : 𝓢(ℝ, ℂ)) :
    (𝓕 u) g = ∫ ξ : ℝ, fourierLaplace u (ξ : ℂ) * g ξ := by
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one
    (n := ⊤) (Ω := (⊤ : Opens ℝ)) hu (Set.subset_univ _)
  let K : Compacts ℝ := ⟨tsupport (χ : ℝ → ℝ), χ.hasCompactSupport⟩
  obtain ⟨N, L, J, hJ, hL⟩ := exists_clm_complexPairing_factor u K
  obtain ⟨Mχ, hMχ, hχ_bd⟩ := exists_bound_iteratedDeriv_of_hasCompactSupport
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp χ.contDiff) N
  have hint_J : Integrable (fun ξ : ℝ ↦ g ξ • J (cutoffExpTest χ (ξ : ℂ))) volume := by
    let C₂ : ℝ := (2 : ℝ) ^ N * Mχ * (2 * Real.pi + 1) ^ N
    have hC₂ : 0 ≤ C₂ := by positivity
    refine integrable_of_polyGrowth_mul_norm_schwartz g hC₂ N (g.continuous.smul
      ((differentiable_cutoffExp_jetBCF χ N J hJ).continuous.comp
        Complex.continuous_ofReal)).aestronglyMeasurable fun ξ ↦ ?_
    rw [norm_smul, mul_comm (C₂ * (1 + |ξ|) ^ N)]
    refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (mul_nonneg hC₂
      (by positivity))).mpr fun i ↦ (BoundedContinuousFunction.norm_le (mul_nonneg hC₂
      (by positivity))).mpr fun x ↦ ?_) (norm_nonneg _)
    rw [hJ]; exact norm_iteratedDeriv_cutoffExp_le χ hMχ hχ_bd (Nat.lt_succ_iff.mp i.2) ξ x
  let χFg_test : 𝓓((⊤ : Opens ℝ), ℂ) := SchwartzMap.smulCutoffToTestFunctionCLM χ (𝓕 g)
  have hS_eq : (∫ ξ : ℝ, g ξ • J (cutoffExpTest χ (ξ : ℂ))) = J χFg_test := by
    ext i x
    let ev : (Fin (N + 1) → (ℝ →ᵇ ℂ)) →L[ℂ] ℂ :=
      (BoundedContinuousFunction.evalCLM ℂ x).comp (ContinuousLinearMap.proj i)
    change ev (∫ ξ : ℝ, g ξ • J (cutoffExpTest χ (ξ : ℂ))) = J χFg_test i x
    rw [← ev.integral_comp_comm hint_J, hJ]
    simp_rw [show ∀ ξ : ℝ, ev (g ξ • J (cutoffExpTest χ (ξ : ℂ))) =
        g ξ * iteratedDeriv i.1 (cutoffExpTest χ (ξ : ℂ) : ℝ → ℂ) x from fun ξ ↦ by simp [ev, hJ]]
    have hcd1 : ContDiffAt ℝ i.1 (fun t : ℝ ↦ (χ t : ℂ)) x :=
      (Complex.ofRealCLM.contDiff.comp χ.contDiff).contDiffAt.of_le (by simp)
    have hcd2 : ContDiffAt ℝ i.1 (⇑(𝓕 g : 𝓢(ℝ, ℂ))) x := ((𝓕 g).smooth ⊤).contDiffAt.of_le (by simp)
    rw [show (χFg_test : ℝ → ℂ) = (fun t : ℝ ↦ (χ t : ℂ)) * ⇑(𝓕 g : 𝓢(ℝ, ℂ)) from
        funext fun t ↦ SchwartzMap.smulCutoffToTestFunctionCLM_apply χ (𝓕 g) t,
      iteratedDeriv_mul hcd1 hcd2]
    simp_rw [show ∀ ξ : ℝ, g ξ * iteratedDeriv i.1 (cutoffExpTest χ (ξ : ℂ) : ℝ → ℂ) x =
        ∑ j ∈ Finset.range (i.1 + 1), ((i.1.choose j : ℂ) *
          iteratedDeriv j (fun t : ℝ ↦ (χ t : ℂ)) x) *
          ((-2 * Real.pi * Complex.I * (ξ : ℂ)) ^ (i.1 - j) *
            Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * g ξ) from fun ξ ↦ by
      rw [iteratedDeriv_cutoffExpTest_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring]
    rw [integral_finsetSum _ fun j hj ↦ by
      refine (((g.integrable_pow_mul volume (i.1 - j)).const_mul ((2 * Real.pi) ^ (i.1 - j) *
        ‖(i.1.choose j : ℂ) * iteratedDeriv j (fun t : ℝ ↦ (χ t : ℂ)) x‖))).mono
        (by fun_prop) (Eventually.of_forall fun ξ ↦ ?_)
      have hre : (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ξ : ℂ)).re = 0 := by simp
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_exp, hre, Real.exp_zero,
        mul_one, norm_neg_two_pi_I_mul_ofReal, mul_pow, Complex.norm_natCast]
      calc (i.1.choose j : ℝ) * ‖iteratedDeriv j (fun t : ℝ ↦ (χ t : ℂ)) x‖ *
            ((2 * Real.pi) ^ (i.1 - j) * |ξ| ^ (i.1 - j) * ‖g ξ‖)
          = (2 * Real.pi) ^ (i.1 - j) *
              ((i.1.choose j : ℝ) * ‖iteratedDeriv j (fun t : ℝ ↦ (χ t : ℂ)) x‖) *
              (‖ξ‖ ^ (i.1 - j) * ‖g ξ‖) := by rw [Real.norm_eq_abs]; ring
        _ ≤ _ := by rw [Real.norm_eq_abs]; exact le_abs_self _]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, iteratedDeriv_fourier_apply]
  have hrepro : (𝓕 u) g = (toDistributionLM u).complexPairing χFg_test := by
    rw [TemperedDistribution.fourier_apply, complexPairing_toDistributionLM]
    refine apply_eq_apply_of_eventuallyEq ?_
    filter_upwards [hχ.eventually_nhdsSet] with x hx
    simp [χFg_test, hx.self_of_nhds]
  have hts : ∀ (ψ : 𝓓((⊤ : Opens ℝ), ℂ)), (∀ x ∉ (K : Set ℝ), ψ x = 0) →
      tsupport (ψ : ℝ → ℂ) ⊆ (K : Set ℝ) := fun ψ hψ ↦
    closure_minimal (fun x hx ↦ by by_contra hxK; exact hx (hψ x hxK)) (isClosed_tsupport _)
  rw [hrepro, hL χFg_test (hts _ fun x hx ↦ by
      simp [χFg_test, image_eq_zero_of_notMem_tsupport hx]), ← hS_eq,
    ← L.integral_comp_comm hint_J]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [map_smul, smul_eq_mul, ← hL (cutoffExpTest χ (ξ : ℂ)) (hts _ fun x hx ↦ by
    rw [cutoffExpTest_apply, image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, zero_mul]),
    complexPairing_toDistributionLM, toSchwartzMapCLM_cutoffExpTest,
    ← fourierLaplace_eq_apply hχ, mul_comm]

/-- **Fourier--Laplace uniqueness on `ℝ`.** -/
theorem eq_of_dsupport_isCompact_of_fourierLaplace_ofReal_eq {u v : 𝓢'(ℝ, ℂ)}
    (hu : IsCompact (Distribution.dsupport u)) (hv : IsCompact (Distribution.dsupport v))
    (h : ∀ ξ : ℝ, fourierLaplace u (ξ : ℂ) = fourierLaplace v (ξ : ℂ)) : u = v := by
  have hF : 𝓕 u = 𝓕 v := by
    ext g
    rw [fourier_apply_eq_integral_fourierLaplace hu, fourier_apply_eq_integral_fourierLaplace hv]
    exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by dsimp only; rw [h ξ])
  calc u = 𝓕⁻ (𝓕 u) := (FourierTransform.fourierInv_fourier_eq u).symm
    _ = 𝓕⁻ (𝓕 v) := by rw [hF]
    _ = v := FourierTransform.fourierInv_fourier_eq v

/-- **Fourier--Laplace uniqueness on `ℂ`.** -/
theorem eq_of_dsupport_isCompact_of_fourierLaplace_eq {u v : 𝓢'(ℝ, ℂ)}
    (hu : IsCompact (Distribution.dsupport u)) (hv : IsCompact (Distribution.dsupport v))
    (h : ∀ ζ : ℂ, fourierLaplace u ζ = fourierLaplace v ζ) : u = v :=
  eq_of_dsupport_isCompact_of_fourierLaplace_ofReal_eq hu hv fun ξ ↦ h (ξ : ℂ)

end FourierLaplace

section ScaleTranslate

/-- Temperate growth of the affine precomposition map `u ↦ (u + k) / a`. -/
lemma hasTemperateGrowth_scaleTranslate (a k : ℝ) :
    (fun u : ℝ ↦ (u + k) / a).HasTemperateGrowth := by
  rw [show (fun u : ℝ ↦ (u + k) / a) = (⇑(a⁻¹ • ContinuousLinearMap.id ℝ ℝ) + fun _ ↦ k / a) from by
    ext u; simp [div_eq_inv_mul]; ring]
  exact (a⁻¹ • ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth.add
    (Function.HasTemperateGrowth.const (k / a))

/-- Antilipschitz bound for `u ↦ (u + k) / a` when `a ≠ 0`. -/
lemma antilipschitzWith_scaleTranslate {a : ℝ} (ha : a ≠ 0) (k : ℝ) :
    AntilipschitzWith ‖a‖₊ (fun u : ℝ ↦ (u + k) / a) := fun x y ↦ by
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ENNReal.coe_nnreal_eq, coe_nnNorm,
    ← ENNReal.ofReal_mul (norm_nonneg a)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.norm_eq_abs, show (x + k) / a - (y + k) / a = (x - y) / a from by ring, abs_div,
    mul_div_cancel₀ _ (abs_ne_zero.mpr ha)]

/-- Continuous `ℂ`-linear precomposition `ψ ↦ |a|⁻¹ • (u ↦ ψ ((u + k) / a))` on `𝓢(ℝ, ℂ)`. -/
def scaleTranslateSchwartz (a : ℝ) (ha : a ≠ 0) (k : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((|a|⁻¹ : ℝ) : ℂ) • SchwartzMap.compCLMOfAntilipschitz ℂ
    (hasTemperateGrowth_scaleTranslate a k) (antilipschitzWith_scaleTranslate ha k)

/-- Definitional unfolding of `PaperLib.TemperedDistribution.scaleTranslateSchwartz`. -/
theorem scaleTranslateSchwartz_def (a : ℝ) (ha : a ≠ 0) (k : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    scaleTranslateSchwartz a ha k ψ = ((|a|⁻¹ : ℝ) : ℂ) • SchwartzMap.compCLMOfAntilipschitz ℂ
      (hasTemperateGrowth_scaleTranslate a k) (antilipschitzWith_scaleTranslate ha k) ψ := by rfl

@[simp, grind =] theorem scaleTranslateSchwartz_apply (a : ℝ) (ha : a ≠ 0) (k : ℝ)
    (ψ : 𝓢(ℝ, ℂ)) (u : ℝ) :
    scaleTranslateSchwartz a ha k ψ u = ((|a|⁻¹ : ℝ) : ℂ) * ψ ((u + k) / a) := by rfl

/-- Continuous `ℂ`-linear scaling-translation operator `scaleTranslateCLM a ha k` on `𝓢'(ℝ, ℂ)`. -/
def scaleTranslateCLM (a : ℝ) (ha : a ≠ 0) (k : ℝ) : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (scaleTranslateSchwartz a ha k)

/-- Definitional unfolding of `PaperLib.TemperedDistribution.scaleTranslateCLM`. -/
theorem scaleTranslateCLM_def (a : ℝ) (ha : a ≠ 0) (k : ℝ) :
    scaleTranslateCLM a ha k =
      PointwiseConvergenceCLM.precomp ℂ (scaleTranslateSchwartz a ha k) := by
  rfl

@[simp, grind =] theorem scaleTranslateCLM_apply_apply (a : ℝ) (ha : a ≠ 0) (k : ℝ)
    (u : 𝓢'(ℝ, ℂ)) (ψ : 𝓢(ℝ, ℂ)) :
    scaleTranslateCLM a ha k u ψ = u (scaleTranslateSchwartz a ha k ψ) := by rfl

@[simp] theorem scaleTranslateCLM_delta (a : ℝ) (ha : a ≠ 0) (k x : ℝ) :
    scaleTranslateCLM a ha k (delta x) = ((|a|⁻¹ : ℝ) : ℂ) • delta ((x + k) / a) := by ext ψ; simp

@[simp] theorem scaleTranslateCLM_one_zero (u : 𝓢'(ℝ, ℂ)) :
    scaleTranslateCLM 1 one_ne_zero 0 u = u := by
  ext ψ; rw [scaleTranslateCLM_apply_apply]; congr 1; ext x; simp

/-- Composition law for `scaleTranslateCLM`. -/
theorem scaleTranslateCLM_comp (a₁ : ℝ) (ha₁ : a₁ ≠ 0) (k₁ : ℝ) (a₂ : ℝ) (ha₂ : a₂ ≠ 0) (k₂ : ℝ)
    (u : 𝓢'(ℝ, ℂ)) :
    scaleTranslateCLM a₁ ha₁ k₁ (scaleTranslateCLM a₂ ha₂ k₂ u) =
      scaleTranslateCLM (a₂ * a₁) (mul_ne_zero ha₂ ha₁) (a₂ * k₁ + k₂) u := by
  ext ψ; simp only [scaleTranslateCLM_apply_apply]; congr 1; ext x
  simp only [scaleTranslateSchwartz_apply]
  rw [show ((x + k₂) / a₂ + k₁) / a₁ = (x + (a₂ * k₁ + k₂)) / (a₂ * a₁) from by
    field_simp [ha₁, ha₂]; ring, abs_mul, mul_inv, Complex.ofReal_mul]; ring

/-- Distributional support of `scaleTranslateCLM a ha k u`. -/
theorem dsupport_scaleTranslateCLM_subset (a : ℝ) (ha : a ≠ 0) (k : ℝ) (u : 𝓢'(ℝ, ℂ)) :
    Distribution.dsupport (scaleTranslateCLM a ha k u) ⊆
      (fun t : ℝ ↦ a * t - k) ⁻¹' Distribution.dsupport u := by
  intro t₀ ht₀; by_contra ht₀_not
  obtain ⟨s, hs_van, hs_open, hts⟩ := (Distribution.notMem_dsupport_iff _).mp ht₀_not
  refine (Distribution.notMem_dsupport_iff (f := scaleTranslateCLM a ha k u) t₀).mpr
    ⟨(fun t : ℝ ↦ a * t - k) ⁻¹' s, fun ψ hψ ↦ ?_, hs_open.preimage (by fun_prop), hts⟩ ht₀
  rw [scaleTranslateCLM_apply_apply]
  refine hs_van (scaleTranslateSchwartz a ha k ψ) ?_
  rw [show (scaleTranslateSchwartz a ha k ψ : ℝ → ℂ) =
      (fun _ : ℝ ↦ ((|a|⁻¹ : ℝ) : ℂ)) * (fun x : ℝ ↦ ψ ((x + k) / a)) from
    funext (scaleTranslateSchwartz_apply a ha k ψ)]
  exact Set.Subset.trans tsupport_mul_subset_right (Set.Subset.trans
    (tsupport_comp_subset_preimage ψ (by fun_prop : Continuous fun x : ℝ ↦ (x + k) / a))
    fun x hx ↦ by simpa [mul_div_cancel₀ _ ha] using hψ hx)

/-- Compactness of distributional support is preserved by `scaleTranslateCLM`. -/
theorem isCompact_dsupport_scaleTranslateCLM (a : ℝ) (ha : a ≠ 0) (k : ℝ) {u : 𝓢'(ℝ, ℂ)}
    (hu : IsCompact (Distribution.dsupport u)) :
    IsCompact (Distribution.dsupport (scaleTranslateCLM a ha k u)) := by
  have him : (fun t : ℝ ↦ a * t - k) ⁻¹' Distribution.dsupport u =
      (fun x : ℝ ↦ (x + k) / a) '' Distribution.dsupport u := by
    ext t; simp only [mem_preimage, mem_image]
    exact ⟨fun ht ↦ ⟨a * t - k, ht, by field_simp [ha]; ring⟩,
      fun ⟨x, hx, heq⟩ ↦ by subst heq; simpa [mul_div_cancel₀ _ ha] using hx⟩
  refine (hu.image (by fun_prop : Continuous fun x : ℝ ↦ (x + k) / a)).of_isClosed_subset
    Distribution.isClosed_dsupport ?_
  rw [← him]; exact dsupport_scaleTranslateCLM_subset a ha k u

private noncomputable def affineCutoffTest (a : ℝ) (ha : a ≠ 0) (k : ℝ)
    (χ : 𝓓((⊤ : Opens ℝ), ℝ)) : 𝓓((⊤ : Opens ℝ), ℝ) :=
  ⟨fun t : ℝ ↦ χ (a * t - k), χ.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const),
    HasCompactSupport.intro (χ.hasCompactSupport.isCompact.image (by fun_prop :
        Continuous fun x : ℝ ↦ (x + k) / a)) fun t ht ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ ht ⟨a * t - k, hm, by field_simp [ha]; ring⟩,
    fun _ _ ↦ trivial⟩

private lemma affineCutoffTest_eventually_eq_one (a : ℝ) (ha : a ≠ 0) (k : ℝ)
    {u : 𝓢'(ℝ, ℂ)} {χ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hχ : ∀ᶠ x in 𝓝ˢ (Distribution.dsupport u), χ x = 1) :
    ∀ᶠ t in 𝓝ˢ (Distribution.dsupport (scaleTranslateCLM a ha k u)),
      affineCutoffTest a ha k χ t = 1 := by
  obtain ⟨U, hU_open, huU, hU1⟩ := mem_nhdsSet_iff_exists.mp hχ
  exact mem_nhdsSet_iff_exists.mpr ⟨(fun t : ℝ ↦ a * t - k) ⁻¹' U, hU_open.preimage (by fun_prop),
    (dsupport_scaleTranslateCLM_subset a ha k u).trans (preimage_mono huU), fun t ht ↦ hU1 ht⟩

/-- Action of `scaleTranslateCLM` on `pairingOne`. -/
theorem pairingOne_scaleTranslateCLM (a : ℝ) (ha : a ≠ 0) (k : ℝ) {u : 𝓢'(ℝ, ℂ)}
    (hu : IsCompact (Distribution.dsupport u)) :
    pairingOne (scaleTranslateCLM a ha k u) = ((|a|⁻¹ : ℝ) : ℂ) * pairingOne u := by
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one
    (n := ⊤) (Ω := (⊤ : Opens ℝ)) hu (Set.subset_univ _)
  rw [pairingOne_eq_apply (affineCutoffTest_eventually_eq_one a ha k hχ), pairingOne_eq_apply hχ,
    scaleTranslateCLM_apply_apply]
  have heq :
      scaleTranslateSchwartz a ha k (TestFunction.toSchwartzCLM (affineCutoffTest a ha k χ)) =
      ((|a|⁻¹ : ℝ) : ℂ) • TestFunction.toSchwartzCLM χ := by
    ext x; rw [scaleTranslateSchwartz_apply, TestFunction.toSchwartzCLM_apply,
      show affineCutoffTest a ha k χ ((x + k) / a) = χ x from by
        change χ (a * ((x + k) / a) - k) = χ x; rw [mul_div_cancel₀ _ ha, add_sub_cancel_right],
      smul_apply, smul_eq_mul, TestFunction.toSchwartzCLM_apply]
  rw [heq, map_smul, smul_eq_mul]

/-- Action of `scaleTranslateCLM` on `fourierLaplace` for `0 < a`. -/
theorem fourierLaplace_scaleTranslateCLM {a : ℝ} (ha : 0 < a) (k : ℝ) {u : 𝓢'(ℝ, ℂ)}
    (hu : IsCompact (Distribution.dsupport u)) (ζ : ℂ) :
    fourierLaplace (scaleTranslateCLM a ha.ne' k u) ζ =
      (a⁻¹ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((k / a : ℝ) : ℂ) * ζ) *
        fourierLaplace u (ζ / (a : ℂ)) := by
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one
    (n := ⊤) (Ω := (⊤ : Opens ℝ)) hu (Set.subset_univ _)
  rw [fourierLaplace_eq_apply (affineCutoffTest_eventually_eq_one a ha.ne' k hχ),
    fourierLaplace_eq_apply hχ, scaleTranslateCLM_apply_apply]
  have heq : scaleTranslateSchwartz a ha.ne' k
      (cutoffExpSchwartz (affineCutoffTest a ha.ne' k χ) ζ) =
      ((a⁻¹ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((k / a : ℝ) : ℂ) * ζ)) •
        cutoffExpSchwartz χ (ζ / (a : ℂ)) := by
    ext x
    rw [scaleTranslateSchwartz_apply, cutoffExpSchwartz_apply, smul_apply, smul_eq_mul,
      cutoffExpSchwartz_apply, abs_of_pos ha,
      show affineCutoffTest a ha.ne' k χ ((x + k) / a) = χ x from by
        change χ (a * ((x + k) / a) - k) = χ x
        rw [mul_div_cancel₀ _ ha.ne', add_sub_cancel_right],
      show Complex.exp (-2 * Real.pi * Complex.I * (((x + k) / a : ℝ) : ℂ) * ζ) =
        Complex.exp (-2 * Real.pi * Complex.I * ((k / a : ℝ) : ℂ) * ζ) *
          Complex.exp (-2 * Real.pi * Complex.I * x * (ζ / a)) from by
        rw [← Complex.exp_add]; congr 1; push_cast; field_simp [ha.ne']; ring]
    push_cast; ring
  rw [heq, map_smul, smul_eq_mul]

/-- Action of `scaleTranslateCLM` on a finite measure `μ` for `0 < a`. -/
theorem scaleTranslateCLM_measure {a : ℝ} (ha : 0 < a) (k : ℝ) (μ : Measure ℝ)
    [IsFiniteMeasure μ] :
    scaleTranslateCLM a ha.ne' k μ.toTemperedDistribution =
      (a⁻¹ : ℂ) • (Measure.map (fun x : ℝ ↦ (x + k) / a) μ).toTemperedDistribution := by
  ext ψ
  rw [scaleTranslateCLM_apply_apply, smul_apply, Measure.toTemperedDistribution_apply μ,
    Measure.toTemperedDistribution_apply (Measure.map (fun x : ℝ ↦ (x + k) / a) μ), smul_eq_mul,
    integral_map (by fun_prop : Measurable fun x : ℝ ↦ (x + k) / a).aemeasurable
      ψ.continuous.aestronglyMeasurable]
  simp_rw [scaleTranslateSchwartz_apply, abs_of_pos ha, Complex.ofReal_inv]; rw [integral_const_mul]

/-- Action of `scaleTranslateCLM` on `1_{[0, 1]}` for `0 < a`. -/
theorem scaleTranslateCLM_indicator_Icc {a : ℝ} (ha : 0 < a) (k : ℝ) :
    scaleTranslateCLM a ha.ne' k (indicatorIccDistribution 0 1) =
      indicatorIccDistribution (k / a) ((k + 1) / a) := by
  ext ψ
  rw [scaleTranslateCLM_apply_apply, indicatorIccDistribution_apply, indicatorIccDistribution_apply]
  simp_rw [scaleTranslateSchwartz_apply, abs_of_pos ha, Complex.ofReal_inv]
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ ψ (u / a)) k,
    intervalIntegral.integral_comp_div (fun t : ℝ ↦ ψ t) ha.ne', zero_add, add_comm 1 k,
    Complex.real_smul, intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (by linarith)
      ha.le), ← integral_Icc_eq_integral_Ioc, ← mul_assoc, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne', Complex.ofReal_one, one_mul]

end ScaleTranslate

section PaleyWienerSupport

private lemma norm_fourierInv_test_shifted_le (f : 𝓓((⊤ : Opens ℝ), ℝ)) {a b : ℝ} (hab : a ≤ b)
    (hf : tsupport (f : ℝ → ℝ) ⊆ Set.Icc a b) (K : ℕ) :
    ∃ (G : ℂ → ℂ) (D : ℝ), 0 ≤ D ∧ Differentiable ℂ G ∧
      (∀ ξ : ℝ, G (ξ : ℂ) = 𝓕⁻ (TestFunction.toSchwartzCLM f : ℝ → ℂ) ξ) ∧
      ∀ ζ : ℂ, (1 + ‖ζ‖) ^ K * ‖G ζ‖ ≤
        D * Real.exp (-2 * Real.pi * ((a + b) / 2) * ζ.im +
          2 * Real.pi * ((b - a) / 2) * |ζ.im|) := by
  let c : ℝ := (a + b) / 2; let r : ℝ := (b - a) / 2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  let fsh : ℝ → ℂ := fun t ↦ (f (t + c) : ℂ)
  have hfsh_supp : PaleyWiener.IsSupportedInIcc r fsh := fun t ht ↦ by
    have hnot : t + c ∉ Set.Icc a b := fun ⟨h1, h2⟩ ↦
      ht.not_ge (abs_le.mpr ⟨by dsimp [c, r] at *; linarith, by dsimp [c, r] at *; linarith⟩)
    simp [fsh, image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hf hm)]
  let G : ℂ → ℂ := fun ζ ↦
    Complex.exp (2 * Real.pi * Complex.I * c * ζ) * PaleyWiener.fourierLaplaceInterval r fsh (-ζ)
  have hG_real : ∀ ξ : ℝ, G (ξ : ℂ) = 𝓕⁻ (TestFunction.toSchwartzCLM f : ℝ → ℂ) ξ := fun ξ ↦ by
    have hfl := PaleyWiener.fourierLaplaceInterval_eq_integral hfsh_supp (-(ξ : ℂ))
    rw [show G (ξ : ℂ) = ∫ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * c * ξ) *
        (fsh t * PaleyWiener.fourierLaplacePhase (-(ξ : ℂ)) t) from by
      change Complex.exp _ * PaleyWiener.fourierLaplaceInterval r fsh (-(ξ : ℂ)) = _
      rw [hfl, integral_const_mul], Real.fourierInv_eq_fourier_neg,
      Real.fourier_real_eq_integral_exp_smul, ← integral_add_right_eq_self (fun t : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * t * -ξ) * Complex.I) • (TestFunction.toSchwartzCLM f t)) c]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [fsh, PaleyWiener.fourierLaplacePhase_apply, TestFunction.toSchwartzCLM_apply,
      smul_eq_mul]
    rw [mul_comm (Complex.exp (2 * Real.pi * Complex.I * c * ξ)), mul_assoc,
      ← Complex.exp_add, mul_comm (f (t + c) : ℂ)]
    congr 2; push_cast; ring
  let D : ℝ := (2 : ℝ) ^ K * ((∫ t in Set.Icc (-r) r, ‖iteratedDeriv 0 fsh t‖) +
    (2 * Real.pi)⁻¹ ^ K * ∫ t in Set.Icc (-r) r, ‖iteratedDeriv K fsh t‖)
  have hD : 0 ≤ D := mul_nonneg (by positivity) (add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)))
  refine ⟨G, D, hD, (by fun_prop : Differentiable ℂ fun ζ ↦
      Complex.exp (2 * Real.pi * Complex.I * c * ζ)).mul
      ((PaleyWiener.differentiable_fourierLaplaceInterval r fsh).comp differentiable_neg),
    hG_real, fun ζ ↦ ?_⟩
  have hibp := PaleyWiener.one_add_norm_pow_mul_fourierLaplaceInterval_le hr hfsh_supp
    ((Complex.ofRealCLM.contDiff.comp (f.contDiff.comp (contDiff_id.add contDiff_const))).of_le
      (by simp) : ContDiff ℝ K fsh) (-ζ)
  simp only [norm_neg, Complex.neg_im, abs_neg] at hibp
  have hexp_c : ‖Complex.exp (2 * Real.pi * Complex.I * c * ζ)‖ =
      Real.exp (-2 * Real.pi * c * ζ.im) := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
  calc (1 + ‖ζ‖) ^ K * ‖G ζ‖ = Real.exp (-2 * Real.pi * c * ζ.im) *
        ((1 + ‖ζ‖) ^ K * ‖PaleyWiener.fourierLaplaceInterval r fsh (-ζ)‖) := by
        dsimp [G]; rw [norm_mul, hexp_c]; ring
    _ ≤ Real.exp (-2 * Real.pi * c * ζ.im) * (D * Real.exp (2 * Real.pi * r * |ζ.im|)) :=
        mul_le_mul_of_nonneg_left hibp (Real.exp_nonneg _)
    _ = D * Real.exp (-2 * Real.pi * c * ζ.im + 2 * Real.pi * r * |ζ.im|) := by
        rw [Real.exp_add]; ring

private lemma norm_polyGrowth_mul_schwartz_le {F : ℂ → ℂ} {M : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hF_real : ∀ ξ : ℝ, ‖F (ξ : ℂ)‖ ≤ C * (1 + |ξ|) ^ M) (g : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    ‖F (ξ : ℂ) * g ξ‖ ≤ (C * 2 ^ (M + 2) *
      (Finset.Iic (M + 2, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) g) * (1 + ξ ^ 2)⁻¹ := by
  have h1 : 1 + ξ ^ 2 ≤ (1 + |ξ|) ^ 2 := by nlinarith [abs_nonneg ξ, sq_abs ξ]
  have h2 := g.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (M + 2, 0))
    (k := M + 2) (n := 0) le_rfl le_rfl ξ
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs,
    ← SchwartzMap.schwartzSeminormFamily_apply] at h2
  rw [norm_mul]
  calc ‖F (ξ : ℂ)‖ * ‖g ξ‖ ≤ C * (1 + |ξ|) ^ M * ‖g ξ‖ :=
        mul_le_mul_of_nonneg_right (hF_real ξ) (norm_nonneg _)
    _ = C * ((1 + |ξ|) ^ 2)⁻¹ * ((1 + |ξ|) ^ (M + 2) * ‖g ξ‖) := by
        rw [pow_add]; field_simp [show (1 + |ξ| : ℝ) ≠ 0 by positivity]
    _ ≤ C * (1 + ξ ^ 2)⁻¹ * (2 ^ (M + 2) *
          (Finset.Iic (M + 2, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) g) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1) hC) h2
          (by positivity) (by positivity)
    _ = _ := by ring

private lemma integrable_polyGrowth_mul_schwartz {F : ℂ → ℂ} (hF : Continuous F) {M : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hF_real : ∀ ξ : ℝ, ‖F (ξ : ℂ)‖ ≤ C * (1 + |ξ|) ^ M) (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun ξ : ℝ ↦ F (ξ : ℂ) * g ξ) volume :=
  (integrable_inv_one_add_sq.const_mul _).mono
    ((hF.comp Complex.continuous_ofReal).mul g.continuous).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ (norm_polyGrowth_mul_schwartz_le hC hF_real g ξ).trans_eq
      (Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC (by positivity))
        (apply_nonneg _ _)) (by positivity))).symm)

private noncomputable def polyGrowthFourierDistribution {F : ℂ → ℂ} (hF : Continuous F) {M : ℕ}
    {C : ℝ} (hC : 0 ≤ C) (hF_real : ∀ ξ : ℝ, ‖F (ξ : ℂ)‖ ≤ C * (1 + |ξ|) ^ M) : 𝓢'(ℝ, ℂ) :=
  let K_int : ℝ := ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹
  have hK_int : 0 ≤ K_int := integral_nonneg fun ξ ↦ by positivity
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(ℝ, ℂ) ℂ
    (SchwartzMap.mkCLMtoNormedSpace (fun g ↦ ∫ ξ : ℝ, F (ξ : ℂ) * g ξ)
      (fun g₁ g₂ ↦ by
        simp_rw [add_apply, mul_add]
        exact integral_add (integrable_polyGrowth_mul_schwartz hF hC hF_real g₁)
          (integrable_polyGrowth_mul_schwartz hF hC hF_real g₂))
      (fun c g ↦ by
        simp_rw [smul_apply, smul_eq_mul,
          show ∀ ξ : ℝ, F (ξ : ℂ) * (c * g ξ) = c * (F (ξ : ℂ) * g ξ) from fun _ ↦ by ring]
        exact integral_const_mul c _)
      ⟨Finset.Iic (M + 2, 0), C * 2 ^ (M + 2) * K_int, by positivity, fun g ↦
        (norm_integral_le_integral_norm _).trans ((integral_mono
          (integrable_polyGrowth_mul_schwartz hF hC hF_real g).norm
          (integrable_inv_one_add_sq.const_mul _)
          (norm_polyGrowth_mul_schwartz_le hC hF_real g)).trans_eq
          (by rw [integral_const_mul]; dsimp [K_int]; ring))⟩)

private lemma isVanishingOn_Iio_or_Ioi_of_polyGrowth {N : ℝ} {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {M : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hlower : ∀ ζ : ℂ, ζ.im ≤ 0 → ‖F ζ‖ ≤ C * (1 + ‖ζ‖) ^ M)
    (hupper : ∀ ζ : ℂ, 0 ≤ ζ.im → ‖F ζ‖ ≤ C * (1 + ‖ζ‖) ^ M * Real.exp (2 * Real.pi * N * ζ.im)) :
    let Ψ := polyGrowthFourierDistribution hF.continuous hC fun ξ ↦ by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hlower (ξ : ℂ) (by simp)
    Distribution.IsVanishingOn (toDistributionLM (𝓕⁻ Ψ)) (Set.Iio (0 : ℝ)) ∧
      Distribution.IsVanishingOn (toDistributionLM (𝓕⁻ Ψ)) (Set.Ioi N) := by
  intro Ψ
  have hF_real : ∀ ξ : ℝ, ‖F (ξ : ℂ)‖ ≤ C * (1 + |ξ|) ^ M := fun ξ ↦ by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hlower (ξ : ℂ) (by simp)
  have hvan_aux : ∀ (f : 𝓓((⊤ : Opens ℝ), ℝ)) (s : ℝ) (hs : s = 1 ∨ s = -1)
      (hbd : ∀ (a b : ℝ), a ∈ tsupport (f : ℝ → ℝ) → b ∈ tsupport (f : ℝ → ℝ) → a ≤ b →
        ∀ ζ : ℂ, ζ.im ≤ 0 → ‖F (s • ζ)‖ * Real.exp (-2 * Real.pi * ((a + b) / 2) * (s • ζ).im +
          2 * Real.pi * ((b - a) / 2) * |(s • ζ).im|) ≤ C * (1 + ‖ζ‖) ^ M),
      toDistributionLM (𝓕⁻ Ψ) f = 0 := fun f s hs hbd ↦ by
    rw [toDistributionLM_apply]
    rcases (tsupport (f : ℝ → ℝ)).eq_empty_or_nonempty with hemp | hne
    · have hf0 : f = 0 := TestFunction.ext fun x ↦ by
        by_contra hx; have hm := subset_tsupport (f : ℝ → ℝ) hx; rw [hemp] at hm; exact hm
      simp [hf0]
    · let a := sInf (tsupport (f : ℝ → ℝ)); let b := sSup (tsupport (f : ℝ → ℝ))
      have ha_mem := f.hasCompactSupport.isCompact.sInf_mem hne
      have hb_mem := f.hasCompactSupport.isCompact.sSup_mem hne
      have hab : a ≤ b := csInf_le f.hasCompactSupport.isCompact.bddBelow hb_mem
      obtain ⟨G, D, hD, hG_diff, hG_real, hG_bd⟩ := norm_fourierInv_test_shifted_le f hab
        (fun x hx ↦ ⟨csInf_le f.hasCompactSupport.isCompact.bddBelow hx,
          le_csSup f.hasCompactSupport.isCompact.bddAbove hx⟩) (M + 2)
      change ∫ ξ : ℝ, F (ξ : ℂ) * (𝓕⁻ (TestFunction.toSchwartzCLM f)) ξ = 0
      have hG_real' : ∀ ξ : ℝ, (𝓕⁻ (TestFunction.toSchwartzCLM f)) ξ = G (ξ : ℂ) := fun ξ ↦ by
        rw [SchwartzMap.fourierInv_coe, hG_real]
      have hint_FG : Integrable (fun ξ : ℝ ↦ F (ξ : ℂ) * G (ξ : ℂ)) volume := by
        simpa [← hG_real'] using integrable_polyGrowth_mul_schwartz hF.continuous hC hF_real
          (𝓕⁻ (TestFunction.toSchwartzCLM f))
      simp_rw [hG_real']
      rw [show (∫ ξ : ℝ, F (ξ : ℂ) * G (ξ : ℂ)) =
          ∫ ξ : ℝ, F (s • (ξ : ℂ)) * G (s • (ξ : ℂ)) from by
        rcases hs with rfl | rfl
        · simp
        · rw [← integral_neg_eq_self (fun ξ : ℝ ↦ F (ξ : ℂ) * G (ξ : ℂ))]
          exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by simp)]
      refine PaleyWiener.integral_real_eq_zero_of_lowerHalfPlane_bound
        (g := fun ζ : ℂ ↦ F (s • ζ) * G (s • ζ)) (by positivity : 0 ≤ C * D)
        (fun ζ _ ↦ (hF.comp (differentiable_id.const_smul s) ζ).mul
          (hG_diff.comp (differentiable_id.const_smul s) ζ))
        (by rcases hs with rfl | rfl
            · simpa using hint_FG
            · simpa [Complex.real_smul] using hint_FG.comp_neg)
        fun ζ hζ ↦ ?_
      have hsnorm : ‖s • ζ‖ = ‖ζ‖ := by rcases hs with rfl | rfl <;> simp
      have hGζ := hG_bd (s • ζ)
      rw [hsnorm, ← le_div_iff₀' (by positivity : 0 < (1 + ‖ζ‖) ^ (M + 2)),
        div_eq_mul_inv] at hGζ
      rw [norm_mul]
      calc ‖F (s • ζ)‖ * ‖G (s • ζ)‖
          ≤ (‖F (s • ζ)‖ * Real.exp (-2 * Real.pi * ((a + b) / 2) * (s • ζ).im +
              2 * Real.pi * ((b - a) / 2) * |(s • ζ).im|)) *
              (D * ((1 + ‖ζ‖) ^ (M + 2))⁻¹) :=
            (mul_le_mul_of_nonneg_left hGζ (norm_nonneg _)).trans_eq (by ring)
        _ ≤ (C * (1 + ‖ζ‖) ^ M) * (D * ((1 + ‖ζ‖) ^ (M + 2))⁻¹) :=
            mul_le_mul_of_nonneg_right (hbd a b ha_mem hb_mem hab ζ hζ) (by positivity)
        _ = C * D * ((1 + ‖ζ‖) ^ 2)⁻¹ := by
            rw [pow_add]; field_simp [show (1 + ‖ζ‖ : ℝ) ≠ 0 by positivity]
  refine ⟨fun f hf ↦ hvan_aux f 1 (Or.inl rfl) fun a b _ hb_mem _ ζ hζ ↦ ?_,
    fun f hf ↦ hvan_aux f (-1) (Or.inr rfl) fun a b ha_mem _ _ ζ hζ ↦ ?_⟩
  · have hexp_le : Real.exp (-2 * Real.pi * ((a + b) / 2) * ((1 : ℝ) • ζ).im +
        2 * Real.pi * ((b - a) / 2) * |((1 : ℝ) • ζ).im|) ≤ 1 := by
      rw [one_smul, abs_of_nonpos hζ, Real.exp_le_one_iff,
        show -2 * Real.pi * ((a + b) / 2) * ζ.im + 2 * Real.pi * ((b - a) / 2) * -ζ.im =
          (-2 * Real.pi * b) * ζ.im from by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith [Real.pi_pos, (hf hb_mem).le]) hζ
    rw [one_smul] at hexp_le ⊢
    exact (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)).trans
      (by rw [mul_one]; exact hlower ζ hζ)
  · have hζ' : 0 ≤ ((-1 : ℝ) • ζ).im := by simp [hζ]
    have hexp_le : Real.exp (2 * Real.pi * N * ((-1 : ℝ) • ζ).im) *
        Real.exp (-2 * Real.pi * ((a + b) / 2) * ((-1 : ℝ) • ζ).im +
          2 * Real.pi * ((b - a) / 2) * |((-1 : ℝ) • ζ).im|) ≤ 1 := by
      rw [abs_of_nonneg hζ', ← Real.exp_add, Real.exp_le_one_iff,
        show 2 * Real.pi * N * ((-1 : ℝ) • ζ).im + (-2 * Real.pi * ((a + b) / 2) *
          ((-1 : ℝ) • ζ).im + 2 * Real.pi * ((b - a) / 2) * ((-1 : ℝ) • ζ).im) =
          (2 * Real.pi * (N - a)) * ((-1 : ℝ) • ζ).im from by ring]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le (sub_nonpos.mpr (hf ha_mem).le)) hζ'
    have hFζ := hupper ((-1 : ℝ) • ζ) hζ'
    simp only [neg_smul, one_smul, norm_neg] at hFζ hexp_le ⊢
    calc ‖F (-ζ)‖ * Real.exp _
        ≤ C * (1 + ‖ζ‖) ^ M * (Real.exp (2 * Real.pi * N * (-ζ).im) * Real.exp _) :=
          (mul_le_mul_of_nonneg_right hFζ (Real.exp_nonneg _)).trans_eq (by ring)
      _ ≤ C * (1 + ‖ζ‖) ^ M * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = C * (1 + ‖ζ‖) ^ M := mul_one _

/-- **Paley--Wiener distributional support existence theorem.** -/
theorem exists_temperedDistribution_dsupport_subset_Icc_of_polyGrowth
    (N : ℝ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hgrowth : ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧
      (∀ ζ : ℂ, ζ.im ≤ 0 → ‖F ζ‖ ≤ C * (1 + ‖ζ‖) ^ M) ∧
      (∀ ζ : ℂ, 0 ≤ ζ.im → ‖F ζ‖ ≤ C * (1 + ‖ζ‖) ^ M * Real.exp (2 * Real.pi * N * ζ.im))) :
    ∃ φ : 𝓢'(ℝ, ℂ),
      Distribution.dsupport φ ⊆ Set.Icc 0 N ∧
      (∀ g : 𝓢(ℝ, ℂ), (𝓕 φ) g = ∫ ξ : ℝ, F (ξ : ℂ) * g ξ) ∧
      ∀ ζ : ℂ, fourierLaplace φ ζ = F ζ := by
  obtain ⟨M, C, hC, hlower, hupper⟩ := hgrowth
  have hF_real : ∀ ξ : ℝ, ‖F (ξ : ℂ)‖ ≤ C * (1 + |ξ|) ^ M := fun ξ ↦ by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hlower (ξ : ℂ) (by simp)
  let Ψ := polyGrowthFourierDistribution hF.continuous hC hF_real
  let φ : 𝓢'(ℝ, ℂ) := 𝓕⁻ Ψ
  have hfour : ∀ g : 𝓢(ℝ, ℂ), (𝓕 φ) g = ∫ ξ : ℝ, F (ξ : ℂ) * g ξ := fun g ↦ by
    change (𝓕 (𝓕⁻ Ψ)) g = _; rw [FourierTransform.fourier_fourierInv_eq]; rfl
  obtain ⟨hvan_left, hvan_right⟩ := isVanishingOn_Iio_or_Ioi_of_polyGrowth hF hC hlower hupper
  have hvan_compl : Distribution.IsVanishingOn φ (Set.Icc 0 N)ᶜ := by
    rw [isVanishingOn_iff_toDistributionLM, show (Set.Icc 0 N)ᶜ = ⋃₀ {Set.Iio (0 : ℝ), Set.Ioi N}
      from by
        ext x; simp only [mem_compl_iff, mem_Icc, not_and, not_le, mem_sUnion, mem_insert_iff,
          mem_singleton_iff, exists_eq_or_imp, exists_eq_left, mem_Iio, mem_Ioi]
        exact ⟨fun h ↦ (lt_or_ge x 0).imp_right fun hx ↦ h hx,
          fun h hx0 ↦ h.elim (fun hx ↦ absurd hx (not_lt.mpr hx0)) id⟩]
    refine Distribution.isVanishingOn_sUnion (toDistributionLM φ) ?_
    rintro s (rfl | rfl); exacts [⟨isOpen_Iio, hvan_left⟩, ⟨isOpen_Ioi, hvan_right⟩]
  have hsupp : Distribution.dsupport φ ⊆ Set.Icc 0 N := fun x hx ↦
    (Distribution.mem_dsupport_iff x).mp hx (Set.Icc 0 N) (by simpa using hvan_compl) isClosed_Icc
  have hcomp : IsCompact (Distribution.dsupport φ) :=
    isCompact_Icc.of_isClosed_subset Distribution.isClosed_dsupport hsupp
  refine ⟨φ, hsupp, hfour, fun ζ ↦ ?_⟩
  have hreal_eq : ∀ ξ : ℝ, fourierLaplace φ (ξ : ℂ) = F (ξ : ℂ) := by
    have hcont : Continuous fun ξ : ℝ ↦ fourierLaplace φ (ξ : ℂ) - F (ξ : ℂ) :=
      ((differentiable_fourierLaplace hcomp).continuous.comp Complex.continuous_ofReal).sub
        (hF.continuous.comp Complex.continuous_ofReal)
    have hae : (fun ξ : ℝ ↦ fourierLaplace φ (ξ : ℂ) - F (ξ : ℂ)) =ᵐ[volume] 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hcont.locallyIntegrable fun g hg hc ↦ ?_
      let gC : 𝓢(ℝ, ℂ) := (hc.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hg)
      have hsub : (fun ξ : ℝ ↦ g ξ • (fourierLaplace φ (ξ : ℂ) - F (ξ : ℂ))) =
          fun ξ : ℝ ↦ fourierLaplace φ (ξ : ℂ) * gC ξ - F (ξ : ℂ) * gC ξ := funext fun ξ ↦ by
        rw [Complex.real_smul]; change (g ξ : ℂ) * _ = _ * (g ξ : ℂ) - _ * (g ξ : ℂ); ring
      rw [hsub, integral_sub (integrable_fourierLaplace_mul hcomp gC)
        (integrable_polyGrowth_mul_schwartz hF.continuous hC hF_real gC),
        (fourier_apply_eq_integral_fourierLaplace hcomp gC).symm.trans (hfour gC), sub_self]
    intro ξ; exact sub_eq_zero.mp (congrFun (Measure.eq_of_ae_eq hae hcont continuous_const) ξ)
  exact congrFun ((differentiable_fourierLaplace hcomp).eq_of_ofReal_eq hF hreal_eq) ζ

end PaleyWienerSupport

section Witnesses

/-- Concrete witness for `delta 0`. -/
private theorem delta_zero_compactFourier_witness :
    Distribution.dsupport (delta (0 : ℝ)) = {0} ∧
      pairingOne (delta (0 : ℝ)) = 1 ∧
      (∀ ζ : ℂ, fourierLaplace (delta (0 : ℝ)) ζ = 1) ∧
      scaleTranslateCLM 2 two_ne_zero 1 (delta (0 : ℝ)) =
        (((2 : ℝ)⁻¹ : ℝ) : ℂ) • delta (1 / 2 : ℝ) := by
  refine ⟨Distribution.TemperedDistribution.dsupport_delta 0, pairingOne_delta 0, fun ζ ↦ by simp,
    ?_⟩
  rw [scaleTranslateCLM_delta, abs_of_pos (zero_lt_two' ℝ), zero_add]

/-- Concrete witness for `1_{[0, 1]}`. -/
private theorem indicator_Icc_zero_one_compactFourier_witness :
    Distribution.dsupport (indicatorIccDistribution 0 1) ⊆ Set.Icc 0 1 ∧
      pairingOne (indicatorIccDistribution 0 1) = 1 ∧
      fourierLaplace (indicatorIccDistribution 0 1) 0 = 1 ∧
      scaleTranslateCLM 2 two_ne_zero 1 (indicatorIccDistribution 0 1) =
        indicatorIccDistribution (1 / 2) 1 ∧
      pairingOne (scaleTranslateCLM 2 two_ne_zero 1 (indicatorIccDistribution 0 1)) =
        (2 : ℂ)⁻¹ := by
  let _ : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact measure_Icc_lt_top⟩
  have hsupp := dsupport_measure_subset_Icc (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) (by
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty])
  have hcomp : IsCompact (Distribution.dsupport (indicatorIccDistribution 0 1)) :=
    isCompact_Icc.of_isClosed_subset Distribution.isClosed_dsupport hsupp
  refine ⟨hsupp, pairingOne_indicator_Icc_zero_one, by simp,
    by simpa [show (1 + 1 : ℝ) / 2 = 1 by norm_num] using
      scaleTranslateCLM_indicator_Icc (zero_lt_two' ℝ) 1, ?_⟩
  rw [pairingOne_scaleTranslateCLM 2 two_ne_zero 1 hcomp, pairingOne_indicator_Icc_zero_one,
    abs_of_pos (zero_lt_two' ℝ), mul_one, Complex.ofReal_inv, Complex.ofReal_ofNat]

/-- Concrete Paley--Wiener existence witness for `F(ζ) = exp (-2πi ζ)` at `N = 1`. -/
private theorem paleyWiener_exp_one_witness :
    ∃ φ : 𝓢'(ℝ, ℂ),
      Distribution.dsupport φ ⊆ Set.Icc 0 1 ∧
      (∀ ζ : ℂ, fourierLaplace φ ζ = Complex.exp (-2 * Real.pi * Complex.I * ζ)) ∧
      φ = delta (1 : ℝ) := by
  let F : ℂ → ℂ := fun ζ ↦ Complex.exp (-2 * Real.pi * Complex.I * ζ)
  have hF : Differentiable ℂ F := by fun_prop
  have hnorm : ∀ ζ : ℂ, ‖F ζ‖ = Real.exp (2 * Real.pi * ζ.im) := fun ζ ↦ by
    dsimp [F]; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
  have hgrowth : ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧
      (∀ ζ : ℂ, ζ.im ≤ 0 → ‖F ζ‖ ≤ C * (1 + ‖ζ‖) ^ M) ∧
      (∀ ζ : ℂ, 0 ≤ ζ.im → ‖F ζ‖ ≤ C * (1 + ‖ζ‖) ^ M * Real.exp (2 * Real.pi * 1 * ζ.im)) :=
    ⟨0, 1, zero_le_one,
      fun ζ hζ ↦ by
        rw [hnorm]; simpa using Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le hζ),
      fun ζ _ ↦ by rw [hnorm]; simp⟩
  obtain ⟨φ, hsupp, -, hfl⟩ :=
    exists_temperedDistribution_dsupport_subset_Icc_of_polyGrowth 1 F hF hgrowth
  have hcomp : IsCompact (Distribution.dsupport φ) :=
    isCompact_Icc.of_isClosed_subset Distribution.isClosed_dsupport hsupp
  have hdelta_comp : IsCompact (Distribution.dsupport (delta (1 : ℝ))) := by
    rw [Distribution.TemperedDistribution.dsupport_delta]; exact isCompact_singleton
  exact ⟨φ, hsupp, hfl, eq_of_dsupport_isCompact_of_fourierLaplace_eq hcomp hdelta_comp fun ζ ↦ by
    rw [hfl ζ, fourierLaplace_delta]; simp [F]⟩

end Witnesses

end PaperLib.TemperedDistribution
