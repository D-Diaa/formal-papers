/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.MultivariateStable.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Densities and Uniform Perturbation Bounds for Multivariate Symmetric Stable Laws

Lebesgue densities, exact origin values, elliptic nondegeneracy criteria, radial Gamma identities,
and Nolan's uniform `L^∞` density perturbation inequalities for multivariate symmetric `α`-stable
probability measures on finite-dimensional real inner product spaces.

## Main declarations

* `ProbabilityTheory.minSpectralScalePow`,
  `ProbabilityTheory.minSpectralScalePow_nonneg`,
  `ProbabilityTheory.minSpectralScalePow_le_spectralScalePow`,
  `ProbabilityTheory.minSpectralScalePow_mul_norm_rpow_le_spectralScalePow`,
  `ProbabilityTheory.exists_mem_sphere_spectralScalePow_eq_minSpectralScalePow`,
  `ProbabilityTheory.minSpectralScalePow_pos_iff_forall_sphere_pos`,
  `ProbabilityTheory.minSpectralScalePow_pos_iff_span_support`,
  `ProbabilityTheory.minSpectralScalePow_sum_symmSpectralAtom_pos_iff`,
  `ProbabilityTheory.minSpectralScalePow_sum_symmSpectralAtom_pos`: minimum directional scale power
  on the unit sphere and support-span nondegeneracy criteria.
* `ProbabilityTheory.integrableOn_Ioi_pow_mul_exp_neg_mul_rpow`,
  `ProbabilityTheory.integral_Ioi_pow_mul_exp_neg_mul_rpow`,
  `ProbabilityTheory.integral_Ioi_pow_mul_exp_neg_rpow_mul`,
  `ProbabilityTheory.integral_Ioi_pow_mul_abs_exp_sub_exp`,
  `ProbabilityTheory.integral_Ioi_pow_mul_abs_exp_neg_mul_rpow_sub`: radial stretched-exponential
  Gamma identities and absolute difference formulas.
* `ProbabilityTheory.multivariateSymmStablePDFReal`,
  `ProbabilityTheory.multivariateSymmStablePDFReal_eq_integral`,
  `ProbabilityTheory.multivariateSymmStablePDFReal_eq_integral_cos`,
  `ProbabilityTheory.integrable_charFun_multivariateSymmStable`,
  `ProbabilityTheory.multivariateSymmStable_eq_withDensity`,
  `ProbabilityTheory.absolutelyContinuous_multivariateSymmStable`,
  `ProbabilityTheory.multivariateSymmStablePDFReal_nonneg`,
  `ProbabilityTheory.continuous_multivariateSymmStablePDFReal`,
  `ProbabilityTheory.uniformContinuous_multivariateSymmStablePDFReal`,
  `ProbabilityTheory.integrable_multivariateSymmStablePDFReal`,
  `ProbabilityTheory.multivariateSymmStablePDFReal_le_zero`,
  `ProbabilityTheory.multivariateSymmStablePDFReal_zero`: Fourier-inversion density, regularity,
  absolute continuity, and closed-form value at the origin.
* `ProbabilityTheory.abs_multivariateSymmStablePDFReal_sub_le`,
  `ProbabilityTheory.ae_eq_multivariateSymmStablePDFReal_of_withDensity`,
  `ProbabilityTheory.eLpNorm_sub_le_of_isDensity_multivariateSymmStable`,
  `ProbabilityTheory.abs_multivariateSymmStablePDFReal_sub_le_scalePow`,
  `ProbabilityTheory.eLpNorm_sub_le_scalePow_of_isDensity_multivariateSymmStable`,
  `ProbabilityTheory.abs_spectralScale_sub_le_scalePow`,
  `ProbabilityTheory.exists_pos_abs_multivariateSymmStablePDFReal_sub_le_scalePow`,
  `ProbabilityTheory.tendstoUniformly_multivariateSymmStablePDFReal`,
  `ProbabilityTheory.not_nolan_unscaled_denom_exponent`: Nolan's uniform perturbation bounds in
  directional scales and scale powers, uniform convergence of densities, and exponent sharpness.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal FourierTransform InnerProductSpace NNReal Real Topology

namespace ProbabilityTheory

private lemma isFiniteMeasure_finset_sum {X : Type*} [MeasurableSpace X] {ι : Type*}
    (s : Finset ι) (Γ : ι → Measure X) [∀ i, IsFiniteMeasure (Γ i)] :
    IsFiniteMeasure (∑ i ∈ s, Γ i) where
  measure_univ_lt_top := by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, FunLike.coe_add, Pi.add_apply]
      exact ENNReal.add_lt_top.mpr ⟨measure_lt_top (Γ i) univ, ih⟩

private lemma inv_norm_smul_mem_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E} (hh : h ≠ 0) : ‖h‖⁻¹ • h ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh)]

private lemma nonempty_unit_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : Nonempty (sphere (0 : E) 1) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨⟨‖v‖⁻¹ • v, inv_norm_smul_mem_sphere hv⟩⟩

private lemma integrable_sphere_of_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ]
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) : Integrable f μ := by
  have _ : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma toSphere_real_univ_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    0 < (volume : Measure E).toSphere.real univ := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)) (measure_ne_top _ _)

/-! ### Section 1: Minimum Directional Scale Power & Span Nondegeneracy -/

section MinSpectralScaleBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Infimum of the directional scale power `spectralScalePow α Γ` over the unit sphere in `E`. -/
def minSpectralScalePow (α : ℝ) (Γ : Measure (sphere (0 : E) 1)) : ℝ :=
  ⨅ u : sphere (0 : E) 1, spectralScalePow α Γ (u : E)

theorem minSpectralScalePow_def (α : ℝ) (Γ : Measure (sphere (0 : E) 1)) :
    minSpectralScalePow α Γ = ⨅ u : sphere (0 : E) 1, spectralScalePow α Γ (u : E) := by
  rfl

private lemma bddBelow_range_spectralScalePow_sphere (α : ℝ) (Γ : Measure (sphere (0 : E) 1)) :
    BddBelow (range fun u : sphere (0 : E) 1 ↦ spectralScalePow α Γ (u : E)) :=
  ⟨0, by rintro _ ⟨u, rfl⟩; exact spectralScalePow_nonneg α Γ (u : E)⟩

/-- `minSpectralScalePow` is nonnegative for all exponents and spectral measures. -/
theorem minSpectralScalePow_nonneg (α : ℝ) (Γ : Measure (sphere (0 : E) 1)) :
    0 ≤ minSpectralScalePow α Γ :=
  Real.iInf_nonneg fun u ↦ spectralScalePow_nonneg α Γ (u : E)

@[simp, grind =] theorem minSpectralScalePow_zero_measure (α : ℝ) :
    minSpectralScalePow α (0 : Measure (sphere (0 : E) 1)) = 0 := by
  simp [minSpectralScalePow_def]

/-- `minSpectralScalePow α Γ` bounds `spectralScalePow α Γ` below at every unit vector `u`. -/
theorem minSpectralScalePow_le_spectralScalePow (α : ℝ) (Γ : Measure (sphere (0 : E) 1))
    (u : sphere (0 : E) 1) : minSpectralScalePow α Γ ≤ spectralScalePow α Γ (u : E) :=
  ciInf_le (bddBelow_range_spectralScalePow_sphere α Γ) u

/-- Global homogeneous lower bound `minSpectralScalePow α Γ * ‖t‖ ^ α ≤ spectralScalePow α Γ t`
for `0 < α` and all `t : E`. -/
theorem minSpectralScalePow_mul_norm_rpow_le_spectralScalePow {α : ℝ} (hα : 0 < α)
    (Γ : Measure (sphere (0 : E) 1)) (t : E) :
    minSpectralScalePow α Γ * ‖t‖ ^ α ≤ spectralScalePow α Γ t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow hα.ne', spectralScalePow_zero_right hα]
  · let u : sphere (0 : E) 1 := ⟨‖t‖⁻¹ • t, inv_norm_smul_mem_sphere ht⟩
    have ht_eq : t = ‖t‖ • (u : E) := (smul_inv_smul₀ (norm_ne_zero_iff.mpr ht) t).symm
    conv_rhs => rw [ht_eq]
    rw [spectralScalePow_smul_right α Γ ‖t‖ (u : E), abs_norm, mul_comm]
    exact mul_le_mul_of_nonneg_left (minSpectralScalePow_le_spectralScalePow α Γ u)
      (Real.rpow_nonneg (norm_nonneg t) α)

end MinSpectralScaleBasic

section MinSpectralScaleSpan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On a nontrivial finite-dimensional space, `spectralScalePow α Γ` attains its minimum
`minSpectralScalePow α Γ` on the compact unit sphere (`0 < α`, finite `Γ`). -/
theorem exists_mem_sphere_spectralScalePow_eq_minSpectralScalePow [Nontrivial E] {α : ℝ}
    (hα : 0 < α) (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] :
    ∃ u : sphere (0 : E) 1, spectralScalePow α Γ (u : E) = minSpectralScalePow α Γ := by
  have _ : Nonempty (sphere (0 : E) 1) := nonempty_unit_sphere
  have _ : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hcont : Continuous (fun u : sphere (0 : E) 1 ↦ spectralScalePow α Γ (u : E)) :=
    (continuous_spectralScalePow hα Γ).comp continuous_subtype_val
  obtain ⟨u₀, -, hu₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont.continuousOn
  exact ⟨u₀, le_antisymm (le_ciInf fun u ↦ hu₀ (mem_univ u))
    (minSpectralScalePow_le_spectralScalePow α Γ u₀)⟩

/-- Strict positivity of `minSpectralScalePow α Γ` is equivalent to strict positivity of
`spectralScalePow α Γ` at every point of the unit sphere (`[Nontrivial E]`, `0 < α`). -/
theorem minSpectralScalePow_pos_iff_forall_sphere_pos [Nontrivial E] {α : ℝ} (hα : 0 < α)
    (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] :
    0 < minSpectralScalePow α Γ ↔ ∀ u : sphere (0 : E) 1, 0 < spectralScalePow α Γ (u : E) := by
  refine ⟨fun h u ↦ h.trans_le (minSpectralScalePow_le_spectralScalePow α Γ u), fun h ↦ ?_⟩
  obtain ⟨u₀, hu₀⟩ := exists_mem_sphere_spectralScalePow_eq_minSpectralScalePow hα Γ
  exact hu₀ ▸ h u₀

/-- Elliptic nondegeneracy `0 < minSpectralScalePow α Γ` holds if and only if the topological
support of `Γ` on the unit sphere spans `E` over `ℝ` (`[Nontrivial E]`, `0 < α`, finite `Γ`). -/
theorem minSpectralScalePow_pos_iff_span_support [Nontrivial E] {α : ℝ} (hα : 0 < α)
    (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] :
    0 < minSpectralScalePow α Γ ↔
      Submodule.span ℝ ((Subtype.val : sphere (0 : E) 1 → E) '' Γ.support) = ⊤ := by
  rw [minSpectralScalePow_pos_iff_forall_sphere_pos hα Γ]
  set S : Submodule ℝ E := Submodule.span ℝ ((Subtype.val : sphere (0 : E) 1 → E) '' Γ.support)
  refine ⟨fun hpos ↦ ?_, fun hspan u ↦ ?_⟩
  · by_contra hne
    obtain ⟨v, hv_mem, hv_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (mt S.orthogonal_eq_bot_iff.mp hne)
    let u₀ : sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, inv_norm_smul_mem_sphere hv_ne⟩
    have hu₀_orth : (u₀ : E) ∈ Sᗮ := Sᗮ.smul_mem ‖v‖⁻¹ hv_mem
    have hae_zero : (fun w : sphere (0 : E) 1 ↦ |⟪(w : E), (u₀ : E)⟫_ℝ| ^ α) =ᵐ[Γ]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [Γ.support_mem_ae] with w hw
      rw [Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (mem_image_of_mem Subtype.val hw)) hu₀_orth,
        abs_zero, Real.zero_rpow hα.ne']
    have hzero : spectralScalePow α Γ (u₀ : E) = 0 := by
      rw [spectralScalePow_def, integral_congr_ae hae_zero]
      simp
    exact (hpos u₀).ne' hzero
  · refine lt_of_le_of_ne (spectralScalePow_nonneg α Γ (u : E)) fun hzero ↦ ?_
    rw [spectralScalePow_def] at hzero
    have hf_int : Integrable (fun w : sphere (0 : E) 1 ↦ |⟪(w : E), (u : E)⟫_ℝ| ^ α) Γ :=
      integrable_sphere_of_continuous Γ
        (((continuous_subtype_val.inner continuous_const).abs).rpow_const fun _ ↦ Or.inr hα.le)
    have hae : ∀ᵐ w : sphere (0 : E) 1 ∂Γ, |⟪(w : E), (u : E)⟫_ℝ| ^ α = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) α) hf_int).mp hzero.symm
    let U : Set (sphere (0 : E) 1) := {w : sphere (0 : E) 1 | ⟪(w : E), (u : E)⟫_ℝ ≠ 0}
    have hU_open : IsOpen U :=
      isOpen_ne_fun (continuous_subtype_val.inner continuous_const) continuous_const
    have hΓU : Γ U = 0 :=
      measure_mono_null (fun w (hw : ⟪(w : E), (u : E)⟫_ℝ ≠ 0) ↦
        (Real.rpow_pos_of_pos (abs_pos.mpr hw) α).ne') (ae_iff.mp hae)
    have hsub : U ⊆ Γ.supportᶜ := Measure.subset_compl_support_of_isOpen hU_open hΓU
    have hle : S ≤ LinearMap.ker (innerSL ℝ (u : E)).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, hw, rfl⟩
      have hwu : ⟪(w : E), (u : E)⟫_ℝ = 0 := not_not.mp fun hwU ↦ hsub hwU hw
      simpa [LinearMap.mem_ker, real_inner_comm] using hwu
    have hu_ker : (u : E) ∈ LinearMap.ker (innerSL ℝ (u : E)).toLinearMap :=
      hle (hspan.symm ▸ Submodule.mem_top)
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow] at hu_ker
    exact one_ne_zero hu_ker

/-- For a finite family `v : ι → E`, the discrete spectral mixture
`∑ i, symmSpectralAtom α (v i)` has strictly positive `minSpectralScalePow` if and only if
`Set.range v` spans `E` (`[Nontrivial E]`, `0 < α`). -/
theorem minSpectralScalePow_sum_symmSpectralAtom_pos_iff {ι : Type*} [Fintype ι] [Nontrivial E]
    {α : ℝ} (hα : 0 < α) (v : ι → E) :
    0 < minSpectralScalePow α (∑ i : ι, symmSpectralAtom α (v i)) ↔
      Submodule.span ℝ (range v) = ⊤ := by
  let _ : IsFiniteMeasure (∑ i : ι, symmSpectralAtom α (v i)) :=
    isFiniteMeasure_finset_sum Finset.univ fun i ↦ symmSpectralAtom α (v i)
  rw [minSpectralScalePow_pos_iff_forall_sphere_pos hα]
  set S : Submodule ℝ E := Submodule.span ℝ (range v)
  refine ⟨fun hpos ↦ ?_, fun hspan u ↦ ?_⟩
  · by_contra hne
    obtain ⟨w, hw_mem, hw_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (mt S.orthogonal_eq_bot_iff.mp hne)
    let u₀ : sphere (0 : E) 1 := ⟨‖w‖⁻¹ • w, inv_norm_smul_mem_sphere hw_ne⟩
    have hu₀_orth : (u₀ : E) ∈ Sᗮ := Sᗮ.smul_mem ‖w‖⁻¹ hw_mem
    have hzero : spectralScalePow α (∑ i : ι, symmSpectralAtom α (v i)) (u₀ : E) = 0 := by
      rw [spectralScalePow_finset_sum hα]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [spectralScalePow_symmSpectralAtom hα,
        Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_range_self i)) hu₀_orth,
        abs_zero, Real.zero_rpow hα.ne']
    exact (hpos u₀).ne' hzero
  · refine lt_of_le_of_ne (spectralScalePow_nonneg α _ (u : E)) fun hzero ↦ ?_
    rw [spectralScalePow_finset_sum hα] at hzero
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      spectralScalePow_nonneg α (symmSpectralAtom α (v i)) (u : E)).mp hzero.symm
    have hle : S ≤ LinearMap.ker (innerSL ℝ (u : E)).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      have hi := hall i (Finset.mem_univ i)
      rw [spectralScalePow_symmSpectralAtom hα,
        Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg _), abs_eq_zero] at hi
      simpa [LinearMap.mem_ker, real_inner_comm] using hi.1
    have hu_ker : (u : E) ∈ LinearMap.ker (innerSL ℝ (u : E)).toLinearMap :=
      hle (hspan.symm ▸ Submodule.mem_top)
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow] at hu_ker
    exact one_ne_zero hu_ker

/-- Sufficient condition: if `Set.range v` spans `E`, then `∑ i, symmSpectralAtom α (v i)` has
strictly positive `minSpectralScalePow` (`[Nontrivial E]`, `0 < α`). -/
theorem minSpectralScalePow_sum_symmSpectralAtom_pos {ι : Type*} [Fintype ι] [Nontrivial E]
    {α : ℝ} (hα : 0 < α) {v : ι → E} (hspan : Submodule.span ℝ (range v) = ⊤) :
    0 < minSpectralScalePow α (∑ i : ι, symmSpectralAtom α (v i)) :=
  (minSpectralScalePow_sum_symmSpectralAtom_pos_iff hα v).mpr hspan

end MinSpectralScaleSpan

/-! ### Section 2: Radial Stretched-Exponential Gamma Identities -/

section RadialGamma

/-- Integrability of `r ↦ r ^ (d - 1) * Real.exp (-c * r ^ α)` on `(0, ∞)` for `0 < α`, `0 < c`. -/
theorem integrableOn_Ioi_pow_mul_exp_neg_mul_rpow (d : ℕ) {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) * Real.exp (-c * r ^ α)) (Ioi 0) := by
  have hs : (-1 : ℝ) < ((d - 1 : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (d - 1)]
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow hs hα hc).congr_fun (fun r _ ↦ ?_)
    measurableSet_Ioi
  dsimp only
  rw [Real.rpow_natCast]

/-- Exact Gamma integral
`∫_{0}^{∞} r ^ (d - 1) * exp (-c * r ^ α) dr = Γ(d / α) / (α * c ^ (d / α))`
for `1 ≤ d`, `0 < α`, and `0 < c`. -/
theorem integral_Ioi_pow_mul_exp_neg_mul_rpow {d : ℕ} (hd : 1 ≤ d) {α c : ℝ}
    (hα : 0 < α) (hc : 0 < c) :
    ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * Real.exp (-c * r ^ α) =
      Real.Gamma ((d : ℝ) / α) / (α * c ^ ((d : ℝ) / α)) := by
  have hs : (-1 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (d - 1)]
  have hd_eq : (((d - 1 : ℕ) : ℝ) + 1) = (d : ℝ) := by exact_mod_cast Nat.sub_add_cancel hd
  calc ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * Real.exp (-c * r ^ α)
      = ∫ r in Ioi (0 : ℝ), r ^ ((d - 1 : ℕ) : ℝ) * Real.exp (-c * r ^ α) :=
        setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by rw [Real.rpow_natCast]
    _ = c ^ (-(((d - 1 : ℕ) : ℝ) + 1) / α) * (1 / α) *
          Real.Gamma ((((d - 1 : ℕ) : ℝ) + 1) / α) :=
        integral_rpow_mul_exp_neg_mul_rpow hα hs hc
    _ = Real.Gamma ((d : ℝ) / α) / (α * c ^ ((d : ℝ) / α)) := by
        rw [hd_eq, neg_div, Real.rpow_neg hc.le]
        field_simp

/-- Scale-parametrized radial Gamma identity
`∫_{0}^{∞} r ^ (d - 1) * exp (-(a * r) ^ α) dr = (Γ(d / α) / α) * a ^ (-d)`
for `1 ≤ d`, `0 < α`, and `0 < a`. -/
theorem integral_Ioi_pow_mul_exp_neg_rpow_mul {d : ℕ} (hd : 1 ≤ d) {α a : ℝ}
    (hα : 0 < α) (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * Real.exp (-(a * r) ^ α) =
      (Real.Gamma ((d : ℝ) / α) / α) * a ^ (-(d : ℝ)) := by
  have hcongr : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * Real.exp (-(a * r) ^ α) =
      ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * Real.exp (-(a ^ α) * r ^ α) :=
    setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by
      rw [Real.mul_rpow ha.le hr.le, neg_mul]
  rw [hcongr, integral_Ioi_pow_mul_exp_neg_mul_rpow hd hα (Real.rpow_pos_of_pos ha α),
    ← Real.rpow_mul ha.le, mul_div_cancel₀ _ hα.ne', Real.rpow_neg ha.le]
  field_simp

/-- Exact radial `L^1` difference identity in scale parameters (`1 ≤ d`, `0 < α`, `0 < a₁, a₂`):
`∫_{0}^{∞} r ^ (d - 1) * |exp (-(a₁ * r) ^ α) - exp (-(a₂ * r) ^ α)| dr`
`= (Γ(d / α) / α) * |a₁ ^ (-d) - a₂ ^ (-d)|`. -/
theorem integral_Ioi_pow_mul_abs_exp_sub_exp {d : ℕ} (hd : 1 ≤ d) {α a₁ a₂ : ℝ}
    (hα : 0 < α) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    ∫ r in Ioi (0 : ℝ),
        r ^ (d - 1) * |Real.exp (-(a₁ * r) ^ α) - Real.exp (-(a₂ * r) ^ α)| =
      (Real.Gamma ((d : ℝ) / α) / α) * |a₁ ^ (-(d : ℝ)) - a₂ ^ (-(d : ℝ))| := by
  wlog hle : a₁ ≤ a₂ generalizing a₁ a₂
  · simp_rw [abs_sub_comm (Real.exp (-(a₁ * _) ^ α)), abs_sub_comm (a₁ ^ (-(d : ℝ)))]
    exact this ha₂ ha₁ (le_of_not_ge hle)
  have hint (a : ℝ) (ha : 0 < a) :
      IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) * Real.exp (-(a * r) ^ α)) (Ioi 0) :=
    (integrableOn_Ioi_pow_mul_exp_neg_mul_rpow d hα (Real.rpow_pos_of_pos ha α)).congr_fun
      (fun r (hr : 0 < r) ↦ by dsimp only; rw [Real.mul_rpow ha.le hr.le, neg_mul])
      measurableSet_Ioi
  have hpoint : ∫ r in Ioi (0 : ℝ),
        r ^ (d - 1) * |Real.exp (-(a₁ * r) ^ α) - Real.exp (-(a₂ * r) ^ α)| =
      ∫ r in Ioi (0 : ℝ),
        (r ^ (d - 1) * Real.exp (-(a₁ * r) ^ α) - r ^ (d - 1) * Real.exp (-(a₂ * r) ^ α)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hpow : (a₁ * r) ^ α ≤ (a₂ * r) ^ α :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hle hr.le) hα.le
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hpow))), mul_sub]
  have hrpow_ge : a₂ ^ (-(d : ℝ)) ≤ a₁ ^ (-(d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos ha₁ hle (neg_nonpos.mpr (Nat.cast_nonneg d))
  rw [hpoint, integral_sub (hint a₁ ha₁) (hint a₂ ha₂),
    integral_Ioi_pow_mul_exp_neg_rpow_mul hd hα ha₁,
    integral_Ioi_pow_mul_exp_neg_rpow_mul hd hα ha₂, ← mul_sub,
    abs_of_nonneg (sub_nonneg.mpr hrpow_ge)]

/-- Exact radial `L^1` difference identity in scale-power parameters (`1 ≤ d`, `0 < α, c₁, c₂`). -/
theorem integral_Ioi_pow_mul_abs_exp_neg_mul_rpow_sub {d : ℕ} (hd : 1 ≤ d) {α c₁ c₂ : ℝ}
    (hα : 0 < α) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * |Real.exp (-c₁ * r ^ α) - Real.exp (-c₂ * r ^ α)| =
      (Real.Gamma ((d : ℝ) / α) / α) * |c₁ ^ (-(d : ℝ) / α) - c₂ ^ (-(d : ℝ) / α)| := by
  have ha₁ : 0 < c₁ ^ (1 / α) := Real.rpow_pos_of_pos hc₁ _
  have ha₂ : 0 < c₂ ^ (1 / α) := Real.rpow_pos_of_pos hc₂ _
  have hcongr : ∫ r in Ioi (0 : ℝ),
        r ^ (d - 1) * |Real.exp (-c₁ * r ^ α) - Real.exp (-c₂ * r ^ α)| =
      ∫ r in Ioi (0 : ℝ),
        r ^ (d - 1) * |Real.exp (-((c₁ ^ (1 / α)) * r) ^ α) -
          Real.exp (-((c₂ ^ (1 / α)) * r) ^ α)| := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [Real.mul_rpow ha₁.le hr.le, Real.mul_rpow ha₂.le hr.le,
      ← Real.rpow_mul hc₁.le, ← Real.rpow_mul hc₂.le]
    simp only [one_div_mul_cancel hα.ne', Real.rpow_one, neg_mul]
  rw [hcongr, integral_Ioi_pow_mul_abs_exp_sub_exp hd hα ha₁ ha₂,
    ← Real.rpow_mul hc₁.le, ← Real.rpow_mul hc₂.le]
  ring_nf

end RadialGamma

/-! ### Section 3: Fourier-Inversion Density, Regularity & Value at the Origin -/

section Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Real-valued Fourier-inversion density of `multivariateSymmStable α Γ` on `E` in Mathlib's
`2π` Fourier convention. -/
def multivariateSymmStablePDFReal (α : ℝ) (Γ : Measure (sphere (0 : E) 1)) (x : E) : ℝ :=
  (𝓕⁻ (fun v : E ↦ charFun (multivariateSymmStable α Γ) ((-2 * Real.pi) • v)) x).re

theorem multivariateSymmStablePDFReal_def (α : ℝ) (Γ : Measure (sphere (0 : E) 1)) (x : E) :
    multivariateSymmStablePDFReal α Γ x =
      (𝓕⁻ (fun v : E ↦ charFun (multivariateSymmStable α Γ) ((-2 * Real.pi) • v)) x).re := by
  rfl

/-- Outside `0 < α ≤ 2` or for infinite `Γ`, `multivariateSymmStablePDFReal` is `0`. -/
@[simp, grind =] theorem multivariateSymmStablePDFReal_of_invalid {α : ℝ}
    {Γ : Measure (sphere (0 : E) 1)} (h : α ≤ 0 ∨ 2 < α ∨ ¬ IsFiniteMeasure Γ) (x : E) :
    multivariateSymmStablePDFReal α Γ x = 0 := by
  simp [multivariateSymmStablePDFReal_def, Real.fourierInv_eq,
    multivariateSymmStable_of_invalid h, charFun_zero_measure]

/-- Symmetry `multivariateSymmStablePDFReal α Γ (-x) = multivariateSymmStablePDFReal α Γ x`. -/
@[simp, grind =] theorem multivariateSymmStablePDFReal_neg (α : ℝ)
    (Γ : Measure (sphere (0 : E) 1)) (x : E) :
    multivariateSymmStablePDFReal α Γ (-x) = multivariateSymmStablePDFReal α Γ x := by
  by_cases hv : α ∈ Ioc 0 2 ∧ IsFiniteMeasure Γ
  · obtain ⟨hα, _⟩ := hv
    have heven : (fun v : E ↦ charFun (multivariateSymmStable α Γ) ((-2 * Real.pi) • (-v))) =
        fun v : E ↦ charFun (multivariateSymmStable α Γ) ((-2 * Real.pi) • v) := by
      ext v
      rw [smul_neg, charFun_multivariateSymmStable hα, charFun_multivariateSymmStable hα,
        show -((-2 * Real.pi) • v) = (-1 : ℝ) • ((-2 * Real.pi) • v) by simp,
        spectralScalePow_smul_right]
      simp
    rw [multivariateSymmStablePDFReal_def, Real.fourierInv_eq_fourier_neg, neg_neg,
      multivariateSymmStablePDFReal_def, Real.fourierInv_eq_fourier_comp_neg, heven]
  · have hinv : α ≤ 0 ∨ 2 < α ∨ ¬ IsFiniteMeasure Γ := by
      simpa only [mem_Ioc, not_and_or, not_lt, not_le, or_assoc] using hv
    simp [multivariateSymmStablePDFReal_of_invalid hinv]

/-- Explicit `(2 * π) ^ (-finrank)` Fourier-inversion integral formula for
`multivariateSymmStablePDFReal`. -/
theorem multivariateSymmStablePDFReal_eq_integral (α : ℝ) (Γ : Measure (sphere (0 : E) 1))
    (x : E) :
    multivariateSymmStablePDFReal α Γ x =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℤ)) *
        (∫ t : E, Complex.exp (-((⟪t, x⟫_ℝ : ℝ) * Complex.I)) *
          charFun (multivariateSymmStable α Γ) t).re := by
  let g : E → ℂ := fun t ↦
    Complex.exp (-((⟪t, x⟫_ℝ : ℝ) * Complex.I)) * charFun (multivariateSymmStable α Γ) t
  have hsmul := Measure.integral_comp_smul (volume : Measure E) g (-2 * Real.pi)
  have habs : |((-2 * Real.pi) ^ Module.finrank ℝ E)⁻¹| =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℤ)) := by
    rw [abs_inv, abs_pow, show |-2 * Real.pi| = 2 * Real.pi by
      rw [show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, abs_neg,
        abs_of_pos Real.two_pi_pos], zpow_neg, zpow_natCast]
  have hint_eq : ∫ v : E, Complex.exp ((2 * Real.pi * ⟪v, x⟫_ℝ : ℝ) * Complex.I) •
        charFun (multivariateSymmStable α Γ) ((-2 * Real.pi) • v) =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℤ)) • ∫ t : E, g t := by
    rw [← habs, ← hsmul]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only [g]
    rw [real_inner_smul_left, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [multivariateSymmStablePDFReal_def, Real.fourierInv_eq', hint_eq, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma norm_exp_inner_mul_charFun (α : ℝ) (Γ : Measure (sphere (0 : E) 1)) (x t : E) :
    ‖Complex.exp (-((⟪t, x⟫_ℝ : ℝ) * Complex.I)) * charFun (multivariateSymmStable α Γ) t‖ =
      ‖charFun (multivariateSymmStable α Γ) t‖ := by
  rw [norm_mul, show -((⟪t, x⟫_ℝ : ℂ) * Complex.I) = ((-⟪t, x⟫_ℝ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma integrable_exp_inner_mul_charFun_iff (α : ℝ) (Γ : Measure (sphere (0 : E) 1))
    (x : E) :
    Integrable (fun t : E ↦ Complex.exp (-((⟪t, x⟫_ℝ : ℝ) * Complex.I)) *
      charFun (multivariateSymmStable α Γ) t) (volume : Measure E) ↔
      Integrable (charFun (multivariateSymmStable α Γ)) (volume : Measure E) :=
  integrable_congr'
    (((by fun_prop : Continuous fun t : E ↦
      Complex.exp (-((⟪t, x⟫_ℝ : ℝ) * Complex.I))).mul continuous_charFun).aestronglyMeasurable)
    continuous_charFun.aestronglyMeasurable
    (Eventually.of_forall (norm_exp_inner_mul_charFun α Γ x))

/-- `multivariateSymmStablePDFReal` is nonnegative everywhere for all parameters. -/
theorem multivariateSymmStablePDFReal_nonneg (α : ℝ) (Γ : Measure (sphere (0 : E) 1)) (x : E) :
    0 ≤ multivariateSymmStablePDFReal α Γ x :=
  TauCeti.fourierInv_re_nonneg_of_posSemidef _
    TauCeti.posSemidef_charFun_neg_two_pi_smul_sub
    (continuous_charFun.comp (continuous_const_smul _)) x

/-- `multivariateSymmStablePDFReal` is continuous on `E` for all parameters. -/
@[fun_prop]
theorem continuous_multivariateSymmStablePDFReal (α : ℝ) (Γ : Measure (sphere (0 : E) 1)) :
    Continuous (multivariateSymmStablePDFReal α Γ) := by
  set F : E → ℂ := fun v ↦ charFun (multivariateSymmStable α Γ) ((-2 * Real.pi) • v)
  by_cases hF : Integrable F (volume : Measure E)
  · exact Complex.continuous_re.comp hF.continuous_fourierInv
  · have hzero : multivariateSymmStablePDFReal α Γ = fun _ ↦ 0 := by
      ext x
      have hnot : ¬ Integrable (charFun (multivariateSymmStable α Γ)) (volume : Measure E) :=
        fun hc ↦ hF (hc.comp_smul TauCeti.neg_two_pi_ne_zero)
      rw [multivariateSymmStablePDFReal_eq_integral,
        integral_undef ((integrable_exp_inner_mul_charFun_iff α Γ x).not.mpr hnot),
        Complex.zero_re, mul_zero]
    rw [hzero]
    exact continuous_const

@[fun_prop]
theorem measurable_multivariateSymmStablePDFReal (α : ℝ) (Γ : Measure (sphere (0 : E) 1)) :
    Measurable (multivariateSymmStablePDFReal α Γ) :=
  (continuous_multivariateSymmStablePDFReal α Γ).measurable

/-- Global peak bound `multivariateSymmStablePDFReal α Γ x ≤ multivariateSymmStablePDFReal α Γ 0`
at the origin for all parameters and points `x : E`. -/
theorem multivariateSymmStablePDFReal_le_zero (α : ℝ) (Γ : Measure (sphere (0 : E) 1)) (x : E) :
    multivariateSymmStablePDFReal α Γ x ≤ multivariateSymmStablePDFReal α Γ 0 := by
  by_cases hv : α ∈ Ioc 0 2 ∧ IsFiniteMeasure Γ
  · obtain ⟨hα, _⟩ := hv
    by_cases hint : Integrable (charFun (multivariateSymmStable α Γ)) (volume : Measure E)
    · rw [multivariateSymmStablePDFReal_eq_integral, multivariateSymmStablePDFReal_eq_integral]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hzero_int : (∫ t : E, Complex.exp (-((⟪t, (0 : E)⟫_ℝ : ℝ) * Complex.I)) *
            charFun (multivariateSymmStable α Γ) t).re =
          ∫ t : E, ‖charFun (multivariateSymmStable α Γ) t‖ := by
        have hint0 := (integrable_exp_inner_mul_charFun_iff α Γ 0).mpr hint
        rw [← RCLike.re_to_complex, ← integral_re hint0]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [RCLike.re_to_complex, inner_zero_right, Complex.ofReal_zero, zero_mul, neg_zero,
          Complex.exp_zero, one_mul, charFun_multivariateSymmStable hα Γ t, Complex.norm_exp,
          ← Complex.ofReal_neg, Complex.exp_ofReal_re, Complex.ofReal_re]
      rw [hzero_int]
      calc (∫ t : E, Complex.exp (-((⟪t, x⟫_ℝ : ℝ) * Complex.I)) *
              charFun (multivariateSymmStable α Γ) t).re
          ≤ ‖∫ t : E, Complex.exp (-((⟪t, x⟫_ℝ : ℝ) * Complex.I)) *
              charFun (multivariateSymmStable α Γ) t‖ := Complex.re_le_norm _
        _ ≤ ∫ t : E, ‖Complex.exp (-((⟪t, x⟫_ℝ : ℝ) * Complex.I)) *
              charFun (multivariateSymmStable α Γ) t‖ := norm_integral_le_integral_norm _
        _ = ∫ t : E, ‖charFun (multivariateSymmStable α Γ) t‖ := by
              simp_rw [norm_exp_inner_mul_charFun]
    · rw [multivariateSymmStablePDFReal_eq_integral, multivariateSymmStablePDFReal_eq_integral,
        integral_undef ((integrable_exp_inner_mul_charFun_iff α Γ x).not.mpr hint),
        integral_undef ((integrable_exp_inner_mul_charFun_iff α Γ 0).not.mpr hint)]
  · have hinv : α ≤ 0 ∨ 2 < α ∨ ¬ IsFiniteMeasure Γ := by
      simpa only [mem_Ioc, not_and_or, not_lt, not_le, or_assoc] using hv
    simp [multivariateSymmStablePDFReal_of_invalid hinv]

/-- At the zero spectral measure on a nontrivial space, `multivariateSymmStablePDFReal` vanishes. -/
@[simp, grind =] theorem multivariateSymmStablePDFReal_zero_measure [Nontrivial E] (α : ℝ)
    (x : E) : multivariateSymmStablePDFReal (E := E) α 0 x = 0 := by
  by_cases hα : α ∈ Ioc 0 2
  · have hnot : ¬ Integrable (charFun (multivariateSymmStable (E := E) α 0))
        (volume : Measure E) := by
      intro hint
      have h1 : Integrable (fun _ : E ↦ (1 : ℝ)) (volume : Measure E) :=
        hint.norm.congr (Eventually.of_forall fun t ↦ by
          simp [charFun_multivariateSymmStable hα])
      rcases integrable_const_iff.mp h1 with hfalse | hlt
      · exact one_ne_zero hfalse
      · exact absurd (measure_univ_of_isAddLeftInvariant (volume : Measure E))
          hlt.measure_univ_lt_top.ne
    rw [multivariateSymmStablePDFReal_eq_integral,
      integral_undef ((integrable_exp_inner_mul_charFun_iff α 0 x).not.mpr hnot),
      Complex.zero_re, mul_zero]
  · have hinv : α ≤ 0 ∨ 2 < α ∨ ¬ IsFiniteMeasure (0 : Measure (sphere (0 : E) 1)) := by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hα
      exact hα.elim Or.inl (Or.inr ∘ Or.inl)
    exact multivariateSymmStablePDFReal_of_invalid hinv x

/-- Under elliptic nondegeneracy `0 < minSpectralScalePow α Γ`, the characteristic function of
`multivariateSymmStable α Γ` is Lebesgue integrable on `E` (`[Nontrivial E]`, `α ∈ (0, 2]`). -/
theorem integrable_charFun_multivariateSymmStable [Nontrivial E] {α : ℝ} (hα : α ∈ Ioc 0 2)
    {Γ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure Γ] (hγ : 0 < minSpectralScalePow α Γ) :
    Integrable (charFun (multivariateSymmStable α Γ)) (volume : Measure E) := by
  have hrad : Integrable (fun t : E ↦ Real.exp (-minSpectralScalePow α Γ * ‖t‖ ^ α))
      (volume : Measure E) := by
    rw [integrable_fun_norm_addHaar (volume : Measure E)
      (f := fun r : ℝ ↦ Real.exp (-minSpectralScalePow α Γ * r ^ α))]
    simpa only [smul_eq_mul] using integrableOn_Ioi_pow_mul_exp_neg_mul_rpow
      (Module.finrank ℝ E) hα.1 hγ
  refine hrad.mono' continuous_charFun.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [charFun_multivariateSymmStable hα Γ t, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
    neg_mul]
  exact Real.exp_le_exp.mpr
    (neg_le_neg (minSpectralScalePow_mul_norm_rpow_le_spectralScalePow hα.1 Γ t))

/-- Real-cosine integral representation of `multivariateSymmStablePDFReal` under elliptic
nondegeneracy `0 < minSpectralScalePow α Γ`. -/
theorem multivariateSymmStablePDFReal_eq_integral_cos [Nontrivial E] {α : ℝ} (hα : α ∈ Ioc 0 2)
    {Γ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure Γ] (hγ : 0 < minSpectralScalePow α Γ)
    (x : E) :
    multivariateSymmStablePDFReal α Γ x =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℤ)) *
        ∫ t : E, Real.cos ⟪t, x⟫_ℝ * Real.exp (-spectralScalePow α Γ t) := by
  have hint := (integrable_exp_inner_mul_charFun_iff α Γ x).mpr
    (integrable_charFun_multivariateSymmStable hα hγ)
  rw [multivariateSymmStablePDFReal_eq_integral]
  congr 1
  rw [← RCLike.re_to_complex, ← integral_re hint]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [RCLike.re_to_complex, charFun_multivariateSymmStable hα Γ t, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    show -((⟪t, x⟫_ℝ : ℂ) * Complex.I) = ((-⟪t, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- Under elliptic nondegeneracy `0 < minSpectralScalePow α Γ`, `multivariateSymmStable α Γ` has
Lebesgue density `multivariateSymmStablePDFReal α Γ`. -/
theorem multivariateSymmStable_eq_withDensity [Nontrivial E] {α : ℝ} (hα : α ∈ Ioc 0 2)
    {Γ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure Γ] (hγ : 0 < minSpectralScalePow α Γ) :
    multivariateSymmStable α Γ =
      (volume : Measure E).withDensity
        (fun x ↦ ENNReal.ofReal (multivariateSymmStablePDFReal α Γ x)) :=
  Measure.eq_withDensity_re_fourierInv_charFun (integrable_charFun_multivariateSymmStable hα hγ)

/-- Under elliptic nondegeneracy `0 < minSpectralScalePow α Γ`, `multivariateSymmStable α Γ` is
absolutely continuous with respect to Lebesgue measure on `E`. -/
theorem absolutelyContinuous_multivariateSymmStable [Nontrivial E] {α : ℝ} (hα : α ∈ Ioc 0 2)
    {Γ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure Γ] (hγ : 0 < minSpectralScalePow α Γ) :
    Measure.AbsolutelyContinuous (multivariateSymmStable α Γ) (volume : Measure E) := by
  rw [multivariateSymmStable_eq_withDensity hα hγ]
  exact withDensity_absolutelyContinuous _ _

/-- Under elliptic nondegeneracy `0 < minSpectralScalePow α Γ`, `multivariateSymmStablePDFReal α Γ`
is Lebesgue integrable on `E`. -/
theorem integrable_multivariateSymmStablePDFReal [Nontrivial E] {α : ℝ} (hα : α ∈ Ioc 0 2)
    {Γ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure Γ] (hγ : 0 < minSpectralScalePow α Γ) :
    Integrable (multivariateSymmStablePDFReal α Γ) (volume : Measure E) :=
  TauCeti.Probability.integrable_of_eq_withDensity (multivariateSymmStable_eq_withDensity hα hγ)
    (measurable_multivariateSymmStablePDFReal α Γ).aemeasurable
    (Eventually.of_forall (multivariateSymmStablePDFReal_nonneg α Γ))

/-- `multivariateSymmStablePDFReal α Γ` is uniformly continuous on `E` for all parameters. -/
theorem uniformContinuous_multivariateSymmStablePDFReal (α : ℝ)
    (Γ : Measure (sphere (0 : E) 1)) :
    UniformContinuous (multivariateSymmStablePDFReal α Γ) := by
  by_cases hint : Integrable (charFun (multivariateSymmStable α Γ)) (volume : Measure E)
  · rw [Metric.uniformContinuous_iff]
    intro ε hε
    let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℤ))
    have hc : 0 < c := by positivity
    have htend : Tendsto (fun h : E ↦
        c * ∫ t : E, ‖Complex.exp (-((⟪t, h⟫_ℝ : ℝ) * Complex.I)) - 1‖ *
          ‖charFun (multivariateSymmStable α Γ) t‖) (𝓝 0) (𝓝 0) := by
      have hdom : Tendsto (fun h : E ↦
          ∫ t : E, ‖Complex.exp (-((⟪t, h⟫_ℝ : ℝ) * Complex.I)) - 1‖ *
            ‖charFun (multivariateSymmStable α Γ) t‖) (𝓝 0) (𝓝 0) := by
        simpa only [integral_zero] using
          tendsto_integral_filter_of_dominated_convergence
            (μ := (volume : Measure E))
            (F := fun (h t : E) ↦ ‖Complex.exp (-((⟪t, h⟫_ℝ : ℝ) * Complex.I)) - 1‖ *
              ‖charFun (multivariateSymmStable α Γ) t‖)
            (f := fun _ : E ↦ (0 : ℝ))
            (fun t ↦ 2 * ‖charFun (multivariateSymmStable α Γ) t‖)
            (Eventually.of_forall fun h ↦
              ((by fun_prop : Continuous fun t : E ↦
                ‖Complex.exp (-((⟪t, h⟫_ℝ : ℝ) * Complex.I)) - 1‖).mul
                  (continuous_norm.comp continuous_charFun)).aestronglyMeasurable)
            (Eventually.of_forall fun h ↦ Eventually.of_forall fun t ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              calc ‖Complex.exp (-((⟪t, h⟫_ℝ : ℝ) * Complex.I)) - 1‖
                  ≤ ‖Complex.exp (-((⟪t, h⟫_ℝ : ℝ) * Complex.I))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                _ = 2 := by
                    rw [show -((⟪t, h⟫_ℝ : ℂ) * Complex.I) =
                      ((-⟪t, h⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                      Complex.norm_exp_ofReal_mul_I, norm_one]
                    norm_num)
            (hint.norm.const_mul 2)
            (Eventually.of_forall fun t ↦ by
              have hcont : Continuous (fun h : E ↦
                  ‖Complex.exp (-((⟪t, h⟫_ℝ : ℝ) * Complex.I)) - 1‖ *
                    ‖charFun (multivariateSymmStable α Γ) t‖) := by fun_prop
              simpa only [inner_zero_right, Complex.ofReal_zero, zero_mul, neg_zero,
                Complex.exp_zero, sub_self, norm_zero] using hcont.tendsto 0)
      simpa only [mul_zero] using hdom.const_mul c
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp htend ε hε
    refine ⟨δ, hδ, fun {x y} hxy ↦ ?_⟩
    have hyx : dist (x - y) 0 < δ := by rwa [dist_zero_right, ← dist_eq_norm]
    have hbd := hball hyx
    rw [Real.dist_0_eq_abs, abs_of_nonneg
      (mul_nonneg hc.le (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
      at hbd
    have hx := (integrable_exp_inner_mul_charFun_iff α Γ x).mpr hint
    have hy := (integrable_exp_inner_mul_charFun_iff α Γ y).mpr hint
    rw [Real.dist_eq, multivariateSymmStablePDFReal_eq_integral,
      multivariateSymmStablePDFReal_eq_integral, ← mul_sub, ← Complex.sub_re,
      ← integral_sub hx hy, abs_mul, abs_of_pos hc]
    refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
      (norm_integral_le_integral_norm _)) hc.le).trans_lt (lt_of_le_of_lt (le_of_eq ?_) hbd)
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    have hexp : Complex.exp (-((⟪t, x⟫_ℝ : ℝ) * Complex.I)) *
          charFun (multivariateSymmStable α Γ) t -
        Complex.exp (-((⟪t, y⟫_ℝ : ℝ) * Complex.I)) *
          charFun (multivariateSymmStable α Γ) t =
      (Complex.exp (-((⟪t, x - y⟫_ℝ : ℝ) * Complex.I)) - 1) *
        (Complex.exp (-((⟪t, y⟫_ℝ : ℝ) * Complex.I)) *
          charFun (multivariateSymmStable α Γ) t) := by
      have hadd : -((⟪t, x⟫_ℝ : ℂ) * Complex.I) =
          -((⟪t, x - y⟫_ℝ : ℂ) * Complex.I) + -((⟪t, y⟫_ℝ : ℂ) * Complex.I) := by
        rw [inner_sub_right]
        push_cast
        ring
      rw [hadd, Complex.exp_add]
      ring
    rw [hexp, norm_mul, norm_exp_inner_mul_charFun]
  · have hzero : multivariateSymmStablePDFReal α Γ = fun _ ↦ 0 := by
      ext x
      rw [multivariateSymmStablePDFReal_eq_integral,
        integral_undef ((integrable_exp_inner_mul_charFun_iff α Γ x).not.mpr hint),
        Complex.zero_re, mul_zero]
    rw [hzero]
    exact uniformContinuous_const

private lemma integrable_exp_neg_spectralScalePow [Nontrivial E] {α : ℝ} (hα : α ∈ Ioc 0 2)
    {Γ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure Γ] (hγ : 0 < minSpectralScalePow α Γ) :
    Integrable (fun t : E ↦ Real.exp (-spectralScalePow α Γ t)) (volume : Measure E) :=
  (integrable_charFun_multivariateSymmStable hα hγ).norm.congr (Eventually.of_forall fun t ↦ by
    dsimp only
    rw [charFun_multivariateSymmStable hα Γ t, Complex.norm_exp, Complex.neg_re,
      Complex.ofReal_re])

/-- Exact closed-form value of `multivariateSymmStablePDFReal` at the origin under elliptic
nondegeneracy `0 < minSpectralScalePow α Γ`. -/
theorem multivariateSymmStablePDFReal_zero [Nontrivial E] {α : ℝ} (hα : α ∈ Ioc 0 2)
    {Γ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure Γ] (hγ : 0 < minSpectralScalePow α Γ) :
    multivariateSymmStablePDFReal α Γ 0 =
      (Real.Gamma ((Module.finrank ℝ E : ℝ) / α) /
        (α * (2 * Real.pi) ^ Module.finrank ℝ E)) *
        ∫ u : sphere (0 : E) 1,
          (spectralScalePow α Γ (u : E)) ^ (-(Module.finrank ℝ E : ℝ) / α)
            ∂(volume : Measure E).toSphere := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hα_pos : 0 < α := hα.1
  rw [multivariateSymmStablePDFReal_eq_integral_cos hα hγ 0]
  simp only [inner_zero_right, Real.cos_zero, one_mul]
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _
    (integrable_exp_neg_spectralScalePow hα hγ)]
  have hray (u : sphere (0 : E) 1) :
      ∫ r in Ioi (0 : ℝ), r ^ (d - 1) • Real.exp (-spectralScalePow α Γ (r • (u : E))) =
        (Real.Gamma ((d : ℝ) / α) / α) * (spectralScalePow α Γ (u : E)) ^ (-(d : ℝ) / α) := by
    have hu_pos : 0 < spectralScalePow α Γ (u : E) :=
      hγ.trans_le (minSpectralScalePow_le_spectralScalePow α Γ u)
    have hcongr : ∫ r in Ioi (0 : ℝ),
          r ^ (d - 1) • Real.exp (-spectralScalePow α Γ (r • (u : E))) =
        ∫ r in Ioi (0 : ℝ),
          r ^ (d - 1) * Real.exp (-spectralScalePow α Γ (u : E) * r ^ α) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      rw [smul_eq_mul, spectralScalePow_smul_right, abs_of_pos hr]
      ring_nf
    rw [hcongr, integral_Ioi_pow_mul_exp_neg_mul_rpow hd hα_pos hu_pos, neg_div,
      Real.rpow_neg hu_pos.le]
    field_simp
  rw [integral_congr_ae (Eventually.of_forall hray), integral_const_mul, zpow_neg, zpow_natCast]
  dsimp only [d]
  field_simp

end Density

/-! ### Section 4: Nolan's Uniform Density Perturbation Inequalities & Sharpness -/

section NolanPerturbation

private lemma abs_rpow_neg_sub_rpow_neg_le {p s₀ a b : ℝ} (hp : 0 < p) (hs₀ : 0 < s₀)
    (ha : s₀ ≤ a) (hb : s₀ ≤ b) :
    |a ^ (-p) - b ^ (-p)| ≤ p * s₀ ^ (-(p + 1)) * |a - b| := by
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm (a ^ (-p)), abs_sub_comm a]
    exact this hb ha (le_of_not_ge hba)
  rcases hba.eq_or_lt with rfl | hlt
  · simp
  have hb_pos : 0 < b := hs₀.trans_le hb
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-p)) (Icc b a) :=
    ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hb_pos.trans_le ht.1).ne'
  have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ t ^ (-p)) (Ioo b a) := fun t ht ↦
    (Real.differentiableAt_rpow_const_of_ne (-p) (hb_pos.trans ht.1).ne').differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ (-p)) hlt hcont hdiff
  have hc_pos : 0 < c := hb_pos.trans hc.1
  have hderiv : deriv (fun t : ℝ ↦ t ^ (-p)) c = -p * c ^ (-(p + 1)) := by
    have hd := (Real.hasDerivAt_rpow_const (x := c) (p := -p) (Or.inl hc_pos.ne')).deriv
    simpa only [show -p - 1 = -(p + 1) by ring] using hd
  rw [hderiv, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
  have hc_le : c ^ (-(p + 1)) ≤ s₀ ^ (-(p + 1)) :=
    Real.rpow_le_rpow_of_nonpos hs₀ (hb.trans hc.1.le) (by linarith)
  calc |a ^ (-p) - b ^ (-p)|
      = |-p * c ^ (-(p + 1)) * (a - b)| := by rw [hslope]
    _ = p * c ^ (-(p + 1)) * |a - b| := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hp, abs_of_pos (Real.rpow_pos_of_pos hc_pos _)]
    _ ≤ p * s₀ ^ (-(p + 1)) * |a - b| := by gcongr

private lemma abs_rpow_one_div_sub_le {α γ_min γ_max a b : ℝ} (hα : 0 < α) (hγ_min : 0 < γ_min)
    (hmin_a : γ_min ≤ a) (hmin_b : γ_min ≤ b) (hmax_a : a ≤ γ_max) (hmax_b : b ≤ γ_max) :
    |a ^ (1 / α) - b ^ (1 / α)| ≤
      (1 / α) * max (γ_min ^ (1 / α - 1)) (γ_max ^ (1 / α - 1)) * |a - b| := by
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm (a ^ (1 / α)), abs_sub_comm a]
    exact this hmin_b hmin_a hmax_b hmax_a (le_of_not_ge hba)
  rcases hba.eq_or_lt with rfl | hlt
  · simp
  have hb_pos : 0 < b := hγ_min.trans_le hmin_b
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 / α)) (Icc b a) :=
    ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hb_pos.trans_le ht.1).ne'
  have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ t ^ (1 / α)) (Ioo b a) := fun t ht ↦
    (Real.differentiableAt_rpow_const_of_ne (1 / α)
      (hb_pos.trans ht.1).ne').differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ (1 / α)) hlt hcont hdiff
  have hc_pos : 0 < c := hb_pos.trans hc.1
  have hderiv : deriv (fun t : ℝ ↦ t ^ (1 / α)) c = (1 / α) * c ^ (1 / α - 1) := by
    simpa using (Real.hasDerivAt_rpow_const (x := c) (p := 1 / α) (Or.inl hc_pos.ne')).deriv
  rw [hderiv, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
  have hc_le : c ^ (1 / α - 1) ≤ max (γ_min ^ (1 / α - 1)) (γ_max ^ (1 / α - 1)) := by
    rcases le_or_gt 0 (1 / α - 1) with hexp | hexp
    · exact (Real.rpow_le_rpow hc_pos.le (hc.2.le.trans hmax_a) hexp).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hγ_min (hmin_b.trans hc.1.le) hexp.le).trans
        (le_max_left _ _)
  calc |a ^ (1 / α) - b ^ (1 / α)|
      = |(1 / α) * c ^ (1 / α - 1) * (a - b)| := by rw [hslope]
    _ = (1 / α) * c ^ (1 / α - 1) * |a - b| := by
        rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hα),
          abs_of_pos (Real.rpow_pos_of_pos hc_pos _)]
    _ ≤ (1 / α) * max (γ_min ^ (1 / α - 1)) (γ_max ^ (1 / α - 1)) * |a - b| := by gcongr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma abs_multivariateSymmStablePDFReal_sub_le_inv_scale_pow [Nontrivial E] {α : ℝ}
    (hα : α ∈ Ioc 0 2) {Γ₁ Γ₂ : Measure (sphere (0 : E) 1)}
    [IsFiniteMeasure Γ₁] [IsFiniteMeasure Γ₂]
    (hγ₁ : 0 < minSpectralScalePow α Γ₁) (hγ₂ : 0 < minSpectralScalePow α Γ₂) (x : E) :
    |multivariateSymmStablePDFReal α Γ₁ x - multivariateSymmStablePDFReal α Γ₂ x| ≤
      (Real.Gamma ((Module.finrank ℝ E : ℝ) / α) /
        (α * (2 * Real.pi) ^ Module.finrank ℝ E)) *
        ∫ u : sphere (0 : E) 1,
          |(spectralScale α Γ₁ (u : E) : ℝ) ^ (-(Module.finrank ℝ E : ℝ)) -
            (spectralScale α Γ₂ (u : E) : ℝ) ^ (-(Module.finrank ℝ E : ℝ))|
            ∂(volume : Measure E).toSphere := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hα_pos : 0 < α := hα.1
  have hint₁ := (integrable_exp_inner_mul_charFun_iff α Γ₁ x).mpr
    (integrable_charFun_multivariateSymmStable hα hγ₁)
  have hint₂ := (integrable_exp_inner_mul_charFun_iff α Γ₂ x).mpr
    (integrable_charFun_multivariateSymmStable hα hγ₂)
  have hdiff_int : Integrable (fun t : E ↦
      |Real.exp (-spectralScalePow α Γ₁ t) - Real.exp (-spectralScalePow α Γ₂ t)|)
      (volume : Measure E) :=
    ((integrable_exp_neg_spectralScalePow hα hγ₁).sub
      (integrable_exp_neg_spectralScalePow hα hγ₂)).abs
  rw [multivariateSymmStablePDFReal_eq_integral, multivariateSymmStablePDFReal_eq_integral,
    ← mul_sub, ← Complex.sub_re, ← integral_sub hint₁ hint₂, abs_mul,
    abs_of_pos (by positivity : 0 < (2 * Real.pi) ^ (-(d : ℤ)))]
  have hnorm_le :
      |(∫ t : E, (Complex.exp (-((⟪t, x⟫_ℝ : ℝ) * Complex.I)) *
          charFun (multivariateSymmStable α Γ₁) t -
        Complex.exp (-((⟪t, x⟫_ℝ : ℝ) * Complex.I)) *
          charFun (multivariateSymmStable α Γ₂) t)).re| ≤
      ∫ t : E, |Real.exp (-spectralScalePow α Γ₁ t) - Real.exp (-spectralScalePow α Γ₂ t)| := by
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [← mul_sub, norm_mul,
      show -((⟪t, x⟫_ℝ : ℂ) * Complex.I) = ((-⟪t, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, charFun_multivariateSymmStable hα Γ₁ t,
      charFun_multivariateSymmStable hα Γ₂ t, ← Complex.ofReal_neg, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  have hpolar : ∫ t : E,
        |Real.exp (-spectralScalePow α Γ₁ t) - Real.exp (-spectralScalePow α Γ₂ t)| =
      (Real.Gamma ((d : ℝ) / α) / α) * ∫ u : sphere (0 : E) 1,
        |(spectralScale α Γ₁ (u : E) : ℝ) ^ (-(d : ℝ)) -
          (spectralScale α Γ₂ (u : E) : ℝ) ^ (-(d : ℝ))| ∂(volume : Measure E).toSphere := by
    rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hdiff_int]
    have hray (u : sphere (0 : E) 1) :
        ∫ r in Ioi (0 : ℝ), r ^ (d - 1) •
          |Real.exp (-spectralScalePow α Γ₁ (r • (u : E))) -
            Real.exp (-spectralScalePow α Γ₂ (r • (u : E)))| =
        (Real.Gamma ((d : ℝ) / α) / α) *
          |(spectralScale α Γ₁ (u : E) : ℝ) ^ (-(d : ℝ)) -
            (spectralScale α Γ₂ (u : E) : ℝ) ^ (-(d : ℝ))| := by
      have ha₁ : 0 < (spectralScale α Γ₁ (u : E) : ℝ) := by
        rw [coe_spectralScale]
        exact Real.rpow_pos_of_pos (hγ₁.trans_le (minSpectralScalePow_le_spectralScalePow α Γ₁ u)) _
      have ha₂ : 0 < (spectralScale α Γ₂ (u : E) : ℝ) := by
        rw [coe_spectralScale]
        exact Real.rpow_pos_of_pos (hγ₂.trans_le (minSpectralScalePow_le_spectralScalePow α Γ₂ u)) _
      have hcongr : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) •
            |Real.exp (-spectralScalePow α Γ₁ (r • (u : E))) -
              Real.exp (-spectralScalePow α Γ₂ (r • (u : E)))| =
          ∫ r in Ioi (0 : ℝ), r ^ (d - 1) *
            |Real.exp (-((spectralScale α Γ₁ (u : E) : ℝ) * r) ^ α) -
              Real.exp (-((spectralScale α Γ₂ (u : E) : ℝ) * r) ^ α)| := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
        rw [smul_eq_mul, spectralScalePow_smul_right, spectralScalePow_smul_right,
          abs_of_pos hr, Real.mul_rpow ha₁.le hr.le, Real.mul_rpow ha₂.le hr.le,
          spectralScale_rpow hα_pos, spectralScale_rpow hα_pos, mul_comm (r ^ α),
          mul_comm (r ^ α)]
      rw [hcongr, integral_Ioi_pow_mul_abs_exp_sub_exp hd hα_pos ha₁ ha₂]
    rw [integral_congr_ae (Eventually.of_forall hray), integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hnorm_le (by positivity)).trans_eq ?_
  rw [hpolar, zpow_neg, zpow_natCast]
  field_simp

/-- **Nolan's Uniform Density Perturbation Inequality** (pointwise form): for `α ∈ (0, 2]` and
finite spectral measures `Γ₁, Γ₂` with `0 < γ_min ≤ minSpectralScalePow α Γ_j`, the uniform
difference of their Fourier-inversion densities is bounded by the spherical `L^1` distance between
their directional scale functions. -/
theorem abs_multivariateSymmStablePDFReal_sub_le [Nontrivial E] {α γ_min : ℝ}
    (hα : α ∈ Ioc 0 2) {Γ₁ Γ₂ : Measure (sphere (0 : E) 1)}
    [IsFiniteMeasure Γ₁] [IsFiniteMeasure Γ₂]
    (hγ_min : 0 < γ_min) (hγ₁ : γ_min ≤ minSpectralScalePow α Γ₁)
    (hγ₂ : γ_min ≤ minSpectralScalePow α Γ₂) (x : E) :
    |multivariateSymmStablePDFReal α Γ₁ x - multivariateSymmStablePDFReal α Γ₂ x| ≤
      ((Module.finrank ℝ E : ℝ) * Real.Gamma ((Module.finrank ℝ E : ℝ) / α) /
        (α * (2 * Real.pi) ^ Module.finrank ℝ E *
          γ_min ^ (((Module.finrank ℝ E : ℝ) + 1) / α))) *
        ∫ u : sphere (0 : E) 1,
          |(spectralScale α Γ₁ (u : E) : ℝ) - (spectralScale α Γ₂ (u : E) : ℝ)|
            ∂(volume : Measure E).toSphere := by
  set d := Module.finrank ℝ E
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hα_pos : 0 < α := hα.1
  have hpos₁ : 0 < minSpectralScalePow α Γ₁ := hγ_min.trans_le hγ₁
  have hpos₂ : 0 < minSpectralScalePow α Γ₂ := hγ_min.trans_le hγ₂
  have hs₀ : 0 < γ_min ^ (1 / α) := Real.rpow_pos_of_pos hγ_min _
  have hint_lhs : Integrable (fun u : sphere (0 : E) 1 ↦
      |(spectralScale α Γ₁ (u : E) : ℝ) ^ (-(d : ℝ)) -
        (spectralScale α Γ₂ (u : E) : ℝ) ^ (-(d : ℝ))|) (volume : Measure E).toSphere := by
    have hc₁ : Continuous (fun u : sphere (0 : E) 1 ↦
        (spectralScale α Γ₁ (u : E) : ℝ) ^ (-(d : ℝ))) :=
      ((NNReal.continuous_coe.comp (continuous_spectralScale hα_pos Γ₁)).comp
        continuous_subtype_val).rpow_const fun u ↦ Or.inl (by
          rw [Function.comp_apply, Function.comp_apply, coe_spectralScale]
          exact (Real.rpow_pos_of_pos
            (hpos₁.trans_le (minSpectralScalePow_le_spectralScalePow α Γ₁ u)) _).ne')
    have hc₂ : Continuous (fun u : sphere (0 : E) 1 ↦
        (spectralScale α Γ₂ (u : E) : ℝ) ^ (-(d : ℝ))) :=
      ((NNReal.continuous_coe.comp (continuous_spectralScale hα_pos Γ₂)).comp
        continuous_subtype_val).rpow_const fun u ↦ Or.inl (by
          rw [Function.comp_apply, Function.comp_apply, coe_spectralScale]
          exact (Real.rpow_pos_of_pos
            (hpos₂.trans_le (minSpectralScalePow_le_spectralScalePow α Γ₂ u)) _).ne')
    exact integrable_sphere_of_continuous _ (hc₁.sub hc₂).abs
  have hint_rhs : Integrable (fun u : sphere (0 : E) 1 ↦
      |(spectralScale α Γ₁ (u : E) : ℝ) - (spectralScale α Γ₂ (u : E) : ℝ)|)
      (volume : Measure E).toSphere :=
    integrable_sphere_of_continuous _
      (((NNReal.continuous_coe.comp (continuous_spectralScale hα_pos Γ₁)).comp
        continuous_subtype_val).sub
          ((NNReal.continuous_coe.comp (continuous_spectralScale hα_pos Γ₂)).comp
            continuous_subtype_val)).abs
  refine (abs_multivariateSymmStablePDFReal_sub_le_inv_scale_pow hα hpos₁ hpos₂ x).trans ?_
  have hmono : ∫ u : sphere (0 : E) 1,
        |(spectralScale α Γ₁ (u : E) : ℝ) ^ (-(d : ℝ)) -
          (spectralScale α Γ₂ (u : E) : ℝ) ^ (-(d : ℝ))| ∂(volume : Measure E).toSphere ≤
      ((d : ℝ) * (γ_min ^ (1 / α)) ^ (-((d : ℝ) + 1))) * ∫ u : sphere (0 : E) 1,
        |(spectralScale α Γ₁ (u : E) : ℝ) - (spectralScale α Γ₂ (u : E) : ℝ)|
          ∂(volume : Measure E).toSphere := by
    rw [← integral_const_mul]
    refine integral_mono hint_lhs (hint_rhs.const_mul _) fun u ↦ ?_
    have ha : γ_min ^ (1 / α) ≤ (spectralScale α Γ₁ (u : E) : ℝ) := by
      rw [coe_spectralScale]
      exact Real.rpow_le_rpow hγ_min.le
        (hγ₁.trans (minSpectralScalePow_le_spectralScalePow α Γ₁ u)) (by positivity)
    have hb : γ_min ^ (1 / α) ≤ (spectralScale α Γ₂ (u : E) : ℝ) := by
      rw [coe_spectralScale]
      exact Real.rpow_le_rpow hγ_min.le
        (hγ₂.trans (minSpectralScalePow_le_spectralScalePow α Γ₂ u)) (by positivity)
    exact abs_rpow_neg_sub_rpow_neg_le hd_pos hs₀ ha hb
  have hc_pos : 0 ≤ Real.Gamma ((d : ℝ) / α) / (α * (2 * Real.pi) ^ d) :=
    div_nonneg (Real.Gamma_pos_of_pos (div_pos hd_pos hα_pos)).le (by positivity)
  refine (mul_le_mul_of_nonneg_left hmono hc_pos).trans_eq ?_
  rw [← Real.rpow_mul hγ_min.le, show (1 / α) * -((d : ℝ) + 1) = -(((d : ℝ) + 1) / α) by ring,
    Real.rpow_neg hγ_min.le]
  field_simp

/-- Almost-everywhere uniqueness bridge: any a.e.-measurable, a.e.-nonnegative Lebesgue density
version `g` of `multivariateSymmStable α Γ` equals `multivariateSymmStablePDFReal α Γ` a.e. -/
theorem ae_eq_multivariateSymmStablePDFReal_of_withDensity [Nontrivial E] {α : ℝ}
    (hα : α ∈ Ioc 0 2) {Γ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure Γ]
    (hγ : 0 < minSpectralScalePow α Γ) {g : E → ℝ}
    (hg_meas : AEMeasurable g (volume : Measure E))
    (hg_nn : 0 ≤ᵐ[volume] g)
    (hg_eq : multivariateSymmStable α Γ =
      (volume : Measure E).withDensity (fun x ↦ ENNReal.ofReal (g x))) :
    g =ᵐ[volume] multivariateSymmStablePDFReal α Γ := by
  have hwd : (volume : Measure E).withDensity (fun x ↦ ENNReal.ofReal (g x)) =
      (volume : Measure E).withDensity
        (fun x ↦ ENNReal.ofReal (multivariateSymmStablePDFReal α Γ x)) :=
    hg_eq.symm.trans (multivariateSymmStable_eq_withDensity hα hγ)
  have hae_enn := (withDensity_eq_iff_of_sigmaFinite hg_meas.ennreal_ofReal
    (measurable_multivariateSymmStablePDFReal α Γ).ennreal_ofReal.aemeasurable).mp hwd
  filter_upwards [hae_enn, hg_nn] with x hx hnn
  have htr := congrArg ENNReal.toReal hx
  rwa [ENNReal.toReal_ofReal hnn,
    ENNReal.toReal_ofReal (multivariateSymmStablePDFReal_nonneg α Γ x)] at htr

private lemma eLpNorm_sub_le_of_pointwise {α B : ℝ} {Γ₁ Γ₂ : Measure (sphere (0 : E) 1)}
    {g₁ g₂ : E → ℝ} (hg₁ : g₁ =ᵐ[volume] multivariateSymmStablePDFReal α Γ₁)
    (hg₂ : g₂ =ᵐ[volume] multivariateSymmStablePDFReal α Γ₂)
    (hB : ∀ x : E,
      |multivariateSymmStablePDFReal α Γ₁ x - multivariateSymmStablePDFReal α Γ₂ x| ≤ B) :
    eLpNorm (g₁ - g₂) ⊤ (volume : Measure E) ≤ ENNReal.ofReal B := by
  have haesm : AEStronglyMeasurable
      (multivariateSymmStablePDFReal α Γ₁ - multivariateSymmStablePDFReal α Γ₂)
      (volume : Measure E) :=
    ((continuous_multivariateSymmStablePDFReal α Γ₁).sub
      (continuous_multivariateSymmStablePDFReal α Γ₂)).aestronglyMeasurable
  rw [eLpNorm_congr_ae (hg₁.sub hg₂), eLpNorm_exponent_top haesm]
  refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x ↦ ?_)
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact hB x

/-- **Nolan's Uniform Density Perturbation Inequality** (`L^∞` essential-supremum form) for
arbitrary a.e. density versions `g₁, g₂` of `multivariateSymmStable α Γ₁` and
`multivariateSymmStable α Γ₂`. -/
theorem eLpNorm_sub_le_of_isDensity_multivariateSymmStable [Nontrivial E] {α γ_min : ℝ}
    (hα : α ∈ Ioc 0 2) {Γ₁ Γ₂ : Measure (sphere (0 : E) 1)}
    [IsFiniteMeasure Γ₁] [IsFiniteMeasure Γ₂]
    (hγ_min : 0 < γ_min) (hγ₁ : γ_min ≤ minSpectralScalePow α Γ₁)
    (hγ₂ : γ_min ≤ minSpectralScalePow α Γ₂) {g₁ g₂ : E → ℝ}
    (hg₁ : g₁ =ᵐ[volume] multivariateSymmStablePDFReal α Γ₁)
    (hg₂ : g₂ =ᵐ[volume] multivariateSymmStablePDFReal α Γ₂) :
    eLpNorm (g₁ - g₂) ⊤ (volume : Measure E) ≤
      ENNReal.ofReal (((Module.finrank ℝ E : ℝ) * Real.Gamma ((Module.finrank ℝ E : ℝ) / α) /
        (α * (2 * Real.pi) ^ Module.finrank ℝ E *
          γ_min ^ (((Module.finrank ℝ E : ℝ) + 1) / α))) *
        ∫ u : sphere (0 : E) 1,
          |(spectralScale α Γ₁ (u : E) : ℝ) - (spectralScale α Γ₂ (u : E) : ℝ)|
            ∂(volume : Measure E).toSphere) :=
  eLpNorm_sub_le_of_pointwise hg₁ hg₂ (abs_multivariateSymmStablePDFReal_sub_le hα hγ_min hγ₁ hγ₂)

/-- Uniform density perturbation inequality directly in directional scale powers
`spectralScalePow α Γ_j` across all `α ∈ (0, 2]`. -/
theorem abs_multivariateSymmStablePDFReal_sub_le_scalePow [Nontrivial E] {α γ_min : ℝ}
    (hα : α ∈ Ioc 0 2) {Γ₁ Γ₂ : Measure (sphere (0 : E) 1)}
    [IsFiniteMeasure Γ₁] [IsFiniteMeasure Γ₂]
    (hγ_min : 0 < γ_min) (hγ₁ : γ_min ≤ minSpectralScalePow α Γ₁)
    (hγ₂ : γ_min ≤ minSpectralScalePow α Γ₂) (x : E) :
    |multivariateSymmStablePDFReal α Γ₁ x - multivariateSymmStablePDFReal α Γ₂ x| ≤
      ((Module.finrank ℝ E : ℝ) * Real.Gamma ((Module.finrank ℝ E : ℝ) / α) /
        (α ^ 2 * (2 * Real.pi) ^ Module.finrank ℝ E *
          γ_min ^ ((Module.finrank ℝ E : ℝ) / α + 1))) *
        ∫ u : sphere (0 : E) 1,
          |spectralScalePow α Γ₁ (u : E) - spectralScalePow α Γ₂ (u : E)|
            ∂(volume : Measure E).toSphere := by
  set d := Module.finrank ℝ E
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hα_pos : 0 < α := hα.1
  have hp_pos : 0 < (d : ℝ) / α := div_pos hd_pos hα_pos
  have hpos₁ : 0 < minSpectralScalePow α Γ₁ := hγ_min.trans_le hγ₁
  have hpos₂ : 0 < minSpectralScalePow α Γ₂ := hγ_min.trans_le hγ₂
  have hscale_eq (Γ : Measure (sphere (0 : E) 1)) (u : sphere (0 : E) 1) :
      (spectralScale α Γ (u : E) : ℝ) ^ (-(d : ℝ)) =
        (spectralScalePow α Γ (u : E)) ^ (-((d : ℝ) / α)) := by
    rw [coe_spectralScale, ← Real.rpow_mul (spectralScalePow_nonneg α Γ (u : E)),
      show (1 / α) * -(d : ℝ) = -((d : ℝ) / α) by ring]
  have hint_lhs : Integrable (fun u : sphere (0 : E) 1 ↦
      |(spectralScalePow α Γ₁ (u : E)) ^ (-((d : ℝ) / α)) -
        (spectralScalePow α Γ₂ (u : E)) ^ (-((d : ℝ) / α))|)
      (volume : Measure E).toSphere := by
    have hc₁ : Continuous (fun u : sphere (0 : E) 1 ↦
        (spectralScalePow α Γ₁ (u : E)) ^ (-((d : ℝ) / α))) :=
      ((continuous_spectralScalePow hα_pos Γ₁).comp continuous_subtype_val).rpow_const fun u ↦
        Or.inl (hpos₁.trans_le (minSpectralScalePow_le_spectralScalePow α Γ₁ u)).ne'
    have hc₂ : Continuous (fun u : sphere (0 : E) 1 ↦
        (spectralScalePow α Γ₂ (u : E)) ^ (-((d : ℝ) / α))) :=
      ((continuous_spectralScalePow hα_pos Γ₂).comp continuous_subtype_val).rpow_const fun u ↦
        Or.inl (hpos₂.trans_le (minSpectralScalePow_le_spectralScalePow α Γ₂ u)).ne'
    exact integrable_sphere_of_continuous _ (hc₁.sub hc₂).abs
  have hint_rhs : Integrable (fun u : sphere (0 : E) 1 ↦
      |spectralScalePow α Γ₁ (u : E) - spectralScalePow α Γ₂ (u : E)|)
      (volume : Measure E).toSphere :=
    integrable_sphere_of_continuous _
      (((continuous_spectralScalePow hα_pos Γ₁).comp continuous_subtype_val).sub
        ((continuous_spectralScalePow hα_pos Γ₂).comp continuous_subtype_val)).abs
  refine (abs_multivariateSymmStablePDFReal_sub_le_inv_scale_pow hα hpos₁ hpos₂ x).trans ?_
  have hcongr_lhs : ∫ u : sphere (0 : E) 1,
        |(spectralScale α Γ₁ (u : E) : ℝ) ^ (-(d : ℝ)) -
          (spectralScale α Γ₂ (u : E) : ℝ) ^ (-(d : ℝ))| ∂(volume : Measure E).toSphere =
      ∫ u : sphere (0 : E) 1,
        |(spectralScalePow α Γ₁ (u : E)) ^ (-((d : ℝ) / α)) -
          (spectralScalePow α Γ₂ (u : E)) ^ (-((d : ℝ) / α))|
          ∂(volume : Measure E).toSphere :=
    integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp only; rw [hscale_eq, hscale_eq])
  rw [hcongr_lhs]
  have hmono : ∫ u : sphere (0 : E) 1,
        |(spectralScalePow α Γ₁ (u : E)) ^ (-((d : ℝ) / α)) -
          (spectralScalePow α Γ₂ (u : E)) ^ (-((d : ℝ) / α))| ∂(volume : Measure E).toSphere ≤
      (((d : ℝ) / α) * γ_min ^ (-((d : ℝ) / α + 1))) * ∫ u : sphere (0 : E) 1,
        |spectralScalePow α Γ₁ (u : E) - spectralScalePow α Γ₂ (u : E)|
          ∂(volume : Measure E).toSphere := by
    rw [← integral_const_mul]
    refine integral_mono hint_lhs (hint_rhs.const_mul _) fun u ↦
      abs_rpow_neg_sub_rpow_neg_le hp_pos hγ_min
        (hγ₁.trans (minSpectralScalePow_le_spectralScalePow α Γ₁ u))
        (hγ₂.trans (minSpectralScalePow_le_spectralScalePow α Γ₂ u))
  have hc_pos : 0 ≤ Real.Gamma ((d : ℝ) / α) / (α * (2 * Real.pi) ^ d) :=
    div_nonneg (Real.Gamma_pos_of_pos hp_pos).le (by positivity)
  refine (mul_le_mul_of_nonneg_left hmono hc_pos).trans_eq ?_
  rw [Real.rpow_neg hγ_min.le]
  field_simp

/-- Essential-supremum `eLpNorm` version of the scale-power perturbation bound for arbitrary
a.e. density versions `g₁, g₂`. -/
theorem eLpNorm_sub_le_scalePow_of_isDensity_multivariateSymmStable [Nontrivial E] {α γ_min : ℝ}
    (hα : α ∈ Ioc 0 2) {Γ₁ Γ₂ : Measure (sphere (0 : E) 1)}
    [IsFiniteMeasure Γ₁] [IsFiniteMeasure Γ₂]
    (hγ_min : 0 < γ_min) (hγ₁ : γ_min ≤ minSpectralScalePow α Γ₁)
    (hγ₂ : γ_min ≤ minSpectralScalePow α Γ₂) {g₁ g₂ : E → ℝ}
    (hg₁ : g₁ =ᵐ[volume] multivariateSymmStablePDFReal α Γ₁)
    (hg₂ : g₂ =ᵐ[volume] multivariateSymmStablePDFReal α Γ₂) :
    eLpNorm (g₁ - g₂) ⊤ (volume : Measure E) ≤
      ENNReal.ofReal (((Module.finrank ℝ E : ℝ) * Real.Gamma ((Module.finrank ℝ E : ℝ) / α) /
        (α ^ 2 * (2 * Real.pi) ^ Module.finrank ℝ E *
          γ_min ^ ((Module.finrank ℝ E : ℝ) / α + 1))) *
        ∫ u : sphere (0 : E) 1,
          |spectralScalePow α Γ₁ (u : E) - spectralScalePow α Γ₂ (u : E)|
            ∂(volume : Measure E).toSphere) :=
  eLpNorm_sub_le_of_pointwise hg₁ hg₂
    (abs_multivariateSymmStablePDFReal_sub_le_scalePow hα hγ_min hγ₁ hγ₂)

/-- Uniform scale-power density perturbation bound with an explicit positive constant `C > 0`
depending only on `E`, `α`, and `γ_min`. -/
theorem exists_pos_abs_multivariateSymmStablePDFReal_sub_le_scalePow [Nontrivial E]
    {α γ_min : ℝ} (hα : α ∈ Ioc 0 2) (hγ_min : 0 < γ_min) :
    ∃ C > 0, ∀ (Γ₁ Γ₂ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ₁] [IsFiniteMeasure Γ₂],
      γ_min ≤ minSpectralScalePow α Γ₁ → γ_min ≤ minSpectralScalePow α Γ₂ → ∀ x : E,
        |multivariateSymmStablePDFReal α Γ₁ x - multivariateSymmStablePDFReal α Γ₂ x| ≤
          C * ∫ u : sphere (0 : E) 1,
            |spectralScalePow α Γ₁ (u : E) - spectralScalePow α Γ₂ (u : E)|
              ∂(volume : Measure E).toSphere := by
  have hd_pos : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hα_pos : 0 < α := hα.1
  refine ⟨(Module.finrank ℝ E : ℝ) * Real.Gamma ((Module.finrank ℝ E : ℝ) / α) /
    (α ^ 2 * (2 * Real.pi) ^ Module.finrank ℝ E *
      γ_min ^ ((Module.finrank ℝ E : ℝ) / α + 1)), ?_, fun Γ₁ Γ₂ _ _ hγ₁ hγ₂ x ↦
    abs_multivariateSymmStablePDFReal_sub_le_scalePow hα hγ_min hγ₁ hγ₂ x⟩
  exact div_pos (mul_pos hd_pos (Real.Gamma_pos_of_pos (div_pos hd_pos hα_pos)))
    (mul_pos (by positivity) (Real.rpow_pos_of_pos hγ_min _))

/-- Pointwise convergence of `spectralScalePow` on the unit sphere with uniform lower scale floor
and bounded total spectral mass implies uniform convergence of `multivariateSymmStablePDFReal`. -/
theorem tendstoUniformly_multivariateSymmStablePDFReal [Nontrivial E] {α γ_min M : ℝ}
    (hα : α ∈ Ioc 0 2) (Γ_seq : ℕ → Measure (sphere (0 : E) 1)) [∀ n, IsFiniteMeasure (Γ_seq n)]
    (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ]
    (hγ_min : 0 < γ_min) (hγ : γ_min ≤ minSpectralScalePow α Γ)
    (hγ_seq : ∀ᶠ n in atTop, γ_min ≤ minSpectralScalePow α (Γ_seq n))
    (hM : ∀ n, (Γ_seq n).real univ ≤ M)
    (htend : ∀ u : sphere (0 : E) 1,
      Tendsto (fun n ↦ spectralScalePow α (Γ_seq n) (u : E)) atTop
        (𝓝 (spectralScalePow α Γ (u : E)))) :
    TendstoUniformly (fun n ↦ multivariateSymmStablePDFReal α (Γ_seq n))
      (multivariateSymmStablePDFReal α Γ) atTop := by
  obtain ⟨C, _, hC⟩ := exists_pos_abs_multivariateSymmStablePDFReal_sub_le_scalePow
    (E := E) hα hγ_min
  have hdom : Tendsto (fun n : ℕ ↦ ∫ u : sphere (0 : E) 1,
      |spectralScalePow α (Γ_seq n) (u : E) - spectralScalePow α Γ (u : E)|
        ∂(volume : Measure E).toSphere) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure E).toSphere)
      (F := fun n (u : sphere (0 : E) 1) ↦
        |spectralScalePow α (Γ_seq n) (u : E) - spectralScalePow α Γ (u : E)|)
      (f := fun _ : sphere (0 : E) 1 ↦ (0 : ℝ))
      (fun _ : sphere (0 : E) 1 ↦ M + Γ.real univ)
      (Eventually.of_forall fun n ↦
        (((continuous_spectralScalePow hα.1 (Γ_seq n)).comp continuous_subtype_val).sub
          ((continuous_spectralScalePow hα.1 Γ).comp continuous_subtype_val)).abs
            |>.aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        have h₁ : spectralScalePow α (Γ_seq n) (u : E) ≤ M := by
          have hb := spectralScalePow_le_measureReal_univ_mul_norm_rpow hα.1 (Γ_seq n) (u : E)
          rw [norm_eq_of_mem_sphere u, Real.one_rpow, mul_one] at hb
          exact hb.trans (hM n)
        have h₂ : spectralScalePow α Γ (u : E) ≤ Γ.real univ := by
          have hb := spectralScalePow_le_measureReal_univ_mul_norm_rpow hα.1 Γ (u : E)
          rwa [norm_eq_of_mem_sphere u, Real.one_rpow, mul_one] at hb
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (spectralScalePow_nonneg α (Γ_seq n) (u : E)),
          abs_of_nonneg (spectralScalePow_nonneg α Γ (u : E))]
        exact add_le_add h₁ h₂)
      (integrable_const _)
      (Eventually.of_forall fun u ↦ by
        simpa only [sub_self, abs_zero] using
          ((htend u).sub_const (spectralScalePow α Γ (u : E))).abs)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hmul : Tendsto (fun n : ℕ ↦ C * ∫ u : sphere (0 : E) 1,
      |spectralScalePow α (Γ_seq n) (u : E) - spectralScalePow α Γ (u : E)|
        ∂(volume : Measure E).toSphere) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdom.const_mul C
  filter_upwards [hγ_seq, hmul.eventually (gt_mem_nhds hε)] with n hn hlt x
  rw [Real.dist_eq, abs_sub_comm]
  exact (hC (Γ_seq n) Γ hn hγ x).trans_lt hlt

end NolanPerturbation

section SpectralScalePowComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Pointwise Lipschitz bound comparing `spectralScale` to `spectralScalePow` on `[γ_min, γ_max]`
across all `0 < α`. -/
theorem abs_spectralScale_sub_le_scalePow {α γ_min γ_max : ℝ} (hα : 0 < α)
    (hγ_min : 0 < γ_min) {Γ₁ Γ₂ : Measure (sphere (0 : E) 1)} (u : sphere (0 : E) 1)
    (hmin₁ : γ_min ≤ spectralScalePow α Γ₁ (u : E))
    (hmin₂ : γ_min ≤ spectralScalePow α Γ₂ (u : E))
    (hmax₁ : spectralScalePow α Γ₁ (u : E) ≤ γ_max)
    (hmax₂ : spectralScalePow α Γ₂ (u : E) ≤ γ_max) :
    |(spectralScale α Γ₁ (u : E) : ℝ) - (spectralScale α Γ₂ (u : E) : ℝ)| ≤
      (1 / α) * max (γ_min ^ (1 / α - 1)) (γ_max ^ (1 / α - 1)) *
        |spectralScalePow α Γ₁ (u : E) - spectralScalePow α Γ₂ (u : E)| := by
  rw [coe_spectralScale, coe_spectralScale]
  exact abs_rpow_one_div_sub_le hα hγ_min hmin₁ hmin₂ hmax₁ hmax₂

end SpectralScalePowComparison

/-! ### Section 5: Non-Vacuity & Sharpness Witnesses -/

section Witnesses

/-- Sharpness of the denominator exponent `γ_min ^ ((d + 1) / α)` in Nolan's perturbation bound:
on `EuclideanSpace ℝ (Fin 1)` at `α = 1 / 2`, replacing `γ_min ^ ((d + 1) / α)` by the unscaled
power `γ_min ^ (d + 1)` violates the inequality at the origin. -/
theorem not_nolan_unscaled_denom_exponent :
    ∃ (Γ₁ Γ₂ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) (γ_min : ℝ),
      IsFiniteMeasure Γ₁ ∧ IsFiniteMeasure Γ₂ ∧ 0 < γ_min ∧
        γ_min ≤ minSpectralScalePow (1 / 2) Γ₁ ∧ γ_min ≤ minSpectralScalePow (1 / 2) Γ₂ ∧
        ¬ (|multivariateSymmStablePDFReal (1 / 2) Γ₁ 0 -
              multivariateSymmStablePDFReal (1 / 2) Γ₂ 0| ≤
            ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) *
              Real.Gamma ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / (1 / 2)) /
              ((1 / 2 : ℝ) * (2 * Real.pi) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) *
                γ_min ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) + 1))) *
              ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
                |(spectralScale (1 / 2) Γ₁ (u : EuclideanSpace ℝ (Fin 1)) : ℝ) -
                  (spectralScale (1 / 2) Γ₂ (u : EuclideanSpace ℝ (Fin 1)) : ℝ)|
                  ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hα : (1 / 2 : ℝ) ∈ Ioc 0 2 := by constructor <;> norm_num
  have hatom_one (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
      |⟪e₀, (u : EuclideanSpace ℝ (Fin 1))⟫_ℝ| = 1 := by
    have hu_norm : ‖(u : EuclideanSpace ℝ (Fin 1))‖ = 1 := norm_eq_of_mem_sphere u
    rw [PiLp.norm_eq_of_L2] at hu_norm
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hu_norm
    have hsq : |(u : EuclideanSpace ℝ (Fin 1)).ofLp 0| ^ 2 = 1 := by
      rw [sq_abs]
      exact Real.sqrt_eq_one.mp hu_norm
    have habs : |(u : EuclideanSpace ℝ (Fin 1)).ofLp 0| = 1 := by
      nlinarith [abs_nonneg ((u : EuclideanSpace ℝ (Fin 1)).ofLp 0)]
    simpa [e₀, EuclideanSpace.inner_single_left] using habs
  let Γ₁ := symmSpectralAtom (1 / 2) ((1 / 16 : ℝ) • e₀)
  let Γ₂ := symmSpectralAtom (1 / 2) ((1 / 4 : ℝ) • e₀)
  have hpow₁ (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
      spectralScalePow (1 / 2) Γ₁ (u : EuclideanSpace ℝ (Fin 1)) = 1 / 4 := by
    rw [spectralScalePow_symmSpectralAtom hα.1, real_inner_smul_left, abs_mul, hatom_one u, mul_one]
    norm_num
  have hpow₂ (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
      spectralScalePow (1 / 2) Γ₂ (u : EuclideanSpace ℝ (Fin 1)) = 1 / 2 := by
    rw [spectralScalePow_symmSpectralAtom hα.1, real_inner_smul_left, abs_mul, hatom_one u, mul_one]
    norm_num
  have _ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) := nonempty_unit_sphere
  have hmin₁ : minSpectralScalePow (1 / 2) Γ₁ = 1 / 4 := by
    simp_rw [minSpectralScalePow_def, hpow₁, ciInf_const]
  have hmin₂ : minSpectralScalePow (1 / 2) Γ₂ = 1 / 2 := by
    simp_rw [minSpectralScalePow_def, hpow₂, ciInf_const]
  refine ⟨Γ₁, Γ₂, 1 / 4, inferInstance, inferInstance, by norm_num, by linarith, by linarith, ?_⟩
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hS_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere.real univ :=
    toSphere_real_univ_pos
  have hpdf₁ : multivariateSymmStablePDFReal (1 / 2) Γ₁ 0 =
      (Real.Gamma 2 / Real.pi) * 16 *
        (volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere.real univ := by
    rw [multivariateSymmStablePDFReal_zero hα (by linarith : 0 < minSpectralScalePow (1 / 2) Γ₁)]
    simp_rw [hfin, Nat.cast_one, show (1 : ℝ) / (1 / 2) = 2 by norm_num,
      show -(1 : ℝ) / (1 / 2) = -2 by norm_num, hpow₁,
      show (1 / 4 : ℝ) ^ (-2 : ℝ) = 16 by norm_num]
    rw [integral_const, smul_eq_mul, pow_one]
    ring
  have hpdf₂ : multivariateSymmStablePDFReal (1 / 2) Γ₂ 0 =
      (Real.Gamma 2 / Real.pi) * 4 *
        (volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere.real univ := by
    rw [multivariateSymmStablePDFReal_zero hα (by linarith : 0 < minSpectralScalePow (1 / 2) Γ₂)]
    simp_rw [hfin, Nat.cast_one, show (1 : ℝ) / (1 / 2) = 2 by norm_num,
      show -(1 : ℝ) / (1 / 2) = -2 by norm_num, hpow₂,
      show (1 / 2 : ℝ) ^ (-2 : ℝ) = 4 by norm_num]
    rw [integral_const, smul_eq_mul, pow_one]
    ring
  have hscale_diff (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
      |(spectralScale (1 / 2) Γ₁ (u : EuclideanSpace ℝ (Fin 1)) : ℝ) -
          (spectralScale (1 / 2) Γ₂ (u : EuclideanSpace ℝ (Fin 1)) : ℝ)| = 3 / 16 := by
    rw [coe_spectralScale, coe_spectralScale, hpow₁ u, hpow₂ u]
    norm_num
  simp_rw [hscale_diff]
  rw [hpdf₁, hpdf₂, hfin, Nat.cast_one, show (1 : ℝ) / (1 / 2) = 2 by norm_num,
    integral_const, smul_eq_mul, pow_one]
  set S := (volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere.real univ
  have hfac_pos : 0 < (Real.Gamma 2 / Real.pi) * S :=
    mul_pos (div_pos (Real.Gamma_pos_of_pos two_pos) Real.pi_pos) hS_pos
  have hlhs : |(Real.Gamma 2 / Real.pi) * 16 * S - (Real.Gamma 2 / Real.pi) * 4 * S| =
      12 * ((Real.Gamma 2 / Real.pi) * S) := by
    rw [show (Real.Gamma 2 / Real.pi) * 16 * S - (Real.Gamma 2 / Real.pi) * 4 * S =
      12 * ((Real.Gamma 2 / Real.pi) * S) by ring, abs_of_pos (mul_pos (by norm_num) hfac_pos)]
  have hrhs : (1 * Real.Gamma 2 / ((1 / 2 : ℝ) * (2 * Real.pi) * (1 / 4 : ℝ) ^ (1 + 1))) *
        (S * (3 / 16)) = 3 * ((Real.Gamma 2 / Real.pi) * S) := by
    field_simp
    ring
  rw [hlhs, hrhs, not_le]
  linarith

/-- Positive `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`: the sum of the two coordinate
directional atoms has strictly positive `minSpectralScalePow`, an integrable characteristic
function, and a strictly positive continuous Lebesgue density at the origin. -/
theorem exists_minSpectralScalePow_pos_euclidean2 {α : ℝ} (hα : α ∈ Ioc 0 2) :
    ∃ Γ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      IsFiniteMeasure Γ ∧ 0 < minSpectralScalePow α Γ ∧
        Integrable (charFun (multivariateSymmStable α Γ))
          (volume : Measure (EuclideanSpace ℝ (Fin 2))) ∧
        0 < multivariateSymmStablePDFReal α Γ 0 := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
  let Γ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := ∑ i : Fin 2, symmSpectralAtom α (v i)
  let _ : IsFiniteMeasure Γ :=
    isFiniteMeasure_finset_sum Finset.univ fun i ↦ symmSpectralAtom α (v i)
  have hα_pos : 0 < α := hα.1
  have hspan : Submodule.span ℝ (range v) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr x]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_⟩)
    simp [v]
  have hγ : 0 < minSpectralScalePow α Γ := minSpectralScalePow_sum_symmSpectralAtom_pos hα_pos hspan
  refine ⟨Γ, inferInstance, hγ, integrable_charFun_multivariateSymmStable hα hγ, ?_⟩
  rw [multivariateSymmStablePDFReal_zero hα hγ]
  set d := Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hc_pos : 0 < Real.Gamma ((d : ℝ) / α) / (α * (2 * Real.pi) ^ d) :=
    div_pos (Real.Gamma_pos_of_pos (div_pos hd_pos hα_pos)) (by positivity)
  have hupper (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      (Γ.real univ) ^ (-(d : ℝ) / α) ≤
        (spectralScalePow α Γ (u : EuclideanSpace ℝ (Fin 2))) ^ (-(d : ℝ) / α) := by
    have hu_pos : 0 < spectralScalePow α Γ (u : EuclideanSpace ℝ (Fin 2)) :=
      hγ.trans_le (minSpectralScalePow_le_spectralScalePow α Γ u)
    have hu_le : spectralScalePow α Γ (u : EuclideanSpace ℝ (Fin 2)) ≤ Γ.real univ := by
      have hb := spectralScalePow_le_measureReal_univ_mul_norm_rpow hα_pos Γ u
      rwa [norm_eq_of_mem_sphere u, Real.one_rpow, mul_one] at hb
    exact Real.rpow_le_rpow_of_nonpos hu_pos hu_le
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd_pos.le) hα_pos.le)
  have hΓ_pos : 0 < Γ.real univ := by
    obtain ⟨u₀⟩ := nonempty_unit_sphere (E := EuclideanSpace ℝ (Fin 2))
    have hb := spectralScalePow_le_measureReal_univ_mul_norm_rpow hα_pos Γ u₀
    rw [norm_eq_of_mem_sphere u₀, Real.one_rpow, mul_one] at hb
    exact (hγ.trans_le (minSpectralScalePow_le_spectralScalePow α Γ u₀)).trans_le hb
  have hint : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (spectralScalePow α Γ (u : EuclideanSpace ℝ (Fin 2))) ^ (-(d : ℝ) / α))
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere :=
    integrable_sphere_of_continuous _
      (((continuous_spectralScalePow hα_pos Γ).comp continuous_subtype_val).rpow_const fun u ↦
        Or.inl (hγ.trans_le (minSpectralScalePow_le_spectralScalePow α Γ u)).ne')
  have hlow : (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real univ *
      (Γ.real univ) ^ (-(d : ℝ) / α) ≤
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (spectralScalePow α Γ (u : EuclideanSpace ℝ (Fin 2))) ^ (-(d : ℝ) / α)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
    rw [← smul_eq_mul, ← integral_const]
    exact integral_mono (integrable_const _) hint hupper
  exact mul_pos hc_pos (lt_of_lt_of_le
    (mul_pos toSphere_real_univ_pos (Real.rpow_pos_of_pos hΓ_pos _)) hlow)

/-- Negative `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`: a single directional atom has
strictly positive total mass on the sphere yet `minSpectralScalePow α Γ = 0`. -/
theorem exists_minSpectralScalePow_eq_zero_pos_mass_euclidean2 {α : ℝ} (hα : 0 < α) :
    ∃ Γ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      IsFiniteMeasure Γ ∧ 0 < Γ.real univ ∧ minSpectralScalePow α Γ = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_mem : e₁ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp [e₁]
  let Γ := symmSpectralAtom α e₀
  refine ⟨Γ, inferInstance, ?_, ?_⟩
  · rw [symmSpectralAtom_real_univ hα, he₀_norm, Real.one_rpow]
    exact zero_lt_one
  · refine le_antisymm ?_ (minSpectralScalePow_nonneg α Γ)
    refine (minSpectralScalePow_le_spectralScalePow α Γ ⟨e₁, he₁_mem⟩).trans_eq ?_
    rw [spectralScalePow_symmSpectralAtom hα]
    have horth : ⟪e₀, e₁⟫_ℝ = 0 := by
      simp [e₀, e₁, EuclideanSpace.inner_single_left]
    rw [horth, abs_zero, Real.zero_rpow hα.ne']

end Witnesses

end ProbabilityTheory
