module

public import PaperLib.Analysis.Sobolev.HDiv
public import TauCeti.Analysis.Sobolev.Leibniz
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Distributional Weak Divergence and Bridge to $H(\mathrm{div}; \Omega)$

This module defines the pointwise distributional weak divergence predicate
`VectorSobolev.HasWeakDivOn μ Ω u d` on an open domain `Ω : Opens E` in a finite-dimensional real
inner product space `E` with measure `μ`, proves its linearity, almost-everywhere congruence,
almost-everywhere uniqueness, compatibility with `TauCeti.HasWeakFDerivOn`, and weak product rules
for smooth and $C^1$ scalar multipliers, and bridges `HasWeakDivOn` into the canonical Hilbert space
`SobolevDiv.HDiv μ Ω` via `SobolevDiv.HDiv.mkOfHasWeakDivOn`.

## Main declarations

- `VectorSobolev.HasWeakDivOn`, `VectorSobolev.hasWeakDivOn_def`,
  `VectorSobolev.hasWeakDivOn_iff`, `VectorSobolev.HasWeakDivOn.locallyIntegrableOn`,
  `VectorSobolev.HasWeakDivOn.locallyIntegrableOn_div`,
  `VectorSobolev.HasWeakDivOn.integral_inner_gradient_eq_neg_integral_mul`,
  `VectorSobolev.HasWeakDivOn.zero`, `VectorSobolev.HasWeakDivOn.smul`,
  `VectorSobolev.HasWeakDivOn.neg`, `VectorSobolev.HasWeakDivOn.congr_ae`,
  `VectorSobolev.HasWeakDivOn.congr_ae_div`, `VectorSobolev.HasWeakDivOn.add`,
  `VectorSobolev.HasWeakDivOn.sub`, `VectorSobolev.HasWeakDivOn.ae_eq`,
  `VectorSobolev.hasWeakDivOn_of_hasWeakFDerivOn`, `VectorSobolev.HasWeakDivOn.contDiffOn_smul`,
  `VectorSobolev.hasWeakDivOn_contDiffOn_smul_of_hasWeakFDerivOn`.
- `VectorSobolev.HDiv.ofHasWeakDivOn`, `VectorSobolev.HDiv.field_ofHasWeakDivOn`,
  `VectorSobolev.HDiv.div_ofHasWeakDivOn`, `VectorSobolev.hasWeakDivOn_of_hdiv`.
-/

public section

namespace VectorSobolev

open TauCeti MeasureTheory TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace

section WeakDivBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} {Ω : Opens E}

/-- `HasWeakDivOn μ Ω u d` states that `u : E → E` and `d : E → ℝ` are locally integrable on `Ω`
and satisfy `∫ x, ⟪∇ (φ : E → ℝ) x, u x⟫_ℝ ∂μ = -∫ x, (φ : E → ℝ) x * d x ∂μ` for every
`φ : 𝓓(Ω, ℝ)`. -/
def HasWeakDivOn (μ : Measure E) (Ω : Opens E) (u : E → E) (d : E → ℝ) : Prop :=
  LocallyIntegrableOn u Ω μ ∧ LocallyIntegrableOn d Ω μ ∧
    ∀ φ : 𝓓(Ω, ℝ), ∫ x, ⟪∇ (φ : E → ℝ) x, u x⟫_ℝ ∂μ = -∫ x, (φ : E → ℝ) x * d x ∂μ

/-- Definitional unfolding of `VectorSobolev.HasWeakDivOn`. -/
theorem hasWeakDivOn_def (μ : Measure E) (Ω : Opens E) (u : E → E) (d : E → ℝ) :
    HasWeakDivOn μ Ω u d =
      (LocallyIntegrableOn u Ω μ ∧ LocallyIntegrableOn d Ω μ ∧
        ∀ φ : 𝓓(Ω, ℝ), ∫ x, ⟪∇ (φ : E → ℝ) x, u x⟫_ℝ ∂μ = -∫ x, (φ : E → ℝ) x * d x ∂μ) := by
  rfl

/-- Characterization of `VectorSobolev.HasWeakDivOn` in terms of local integrability and
distributional integration by parts against test functions `φ : 𝓓(Ω, ℝ)`. -/
@[simp, grind =]
theorem hasWeakDivOn_iff {u : E → E} {d : E → ℝ} :
    HasWeakDivOn μ Ω u d ↔
      LocallyIntegrableOn u Ω μ ∧ LocallyIntegrableOn d Ω μ ∧
        ∀ φ : 𝓓(Ω, ℝ), ∫ x, ⟪∇ (φ : E → ℝ) x, u x⟫_ℝ ∂μ = -∫ x, (φ : E → ℝ) x * d x ∂μ := by
  rfl

/-- The vector field `u` is locally integrable on `Ω` whenever `HasWeakDivOn μ Ω u d`. -/
theorem HasWeakDivOn.locallyIntegrableOn {u : E → E} {d : E → ℝ} (h : HasWeakDivOn μ Ω u d) :
    LocallyIntegrableOn u Ω μ := h.1

/-- The divergence `d` is locally integrable on `Ω` whenever `HasWeakDivOn μ Ω u d`. -/
theorem HasWeakDivOn.locallyIntegrableOn_div {u : E → E} {d : E → ℝ} (h : HasWeakDivOn μ Ω u d) :
    LocallyIntegrableOn d Ω μ := h.2.1

/-- Distributional integration-by-parts identity extracted from `HasWeakDivOn μ Ω u d`. -/
theorem HasWeakDivOn.integral_inner_gradient_eq_neg_integral_mul {u : E → E} {d : E → ℝ}
    (h : HasWeakDivOn μ Ω u d) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, ⟪∇ (φ : E → ℝ) x, u x⟫_ℝ ∂μ = -∫ x, (φ : E → ℝ) x * d x ∂μ := h.2.2 φ

/-- The zero vector field has weak divergence `0` on `Ω`. -/
theorem HasWeakDivOn.zero : HasWeakDivOn μ Ω (0 : E → E) (0 : E → ℝ) :=
  ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun _ ↦ by simp⟩

/-- Weak divergence commutes with real scalar multiplication. -/
theorem HasWeakDivOn.smul {u : E → E} {d : E → ℝ} (h : HasWeakDivOn μ Ω u d) (c : ℝ) :
    HasWeakDivOn μ Ω (c • u) (c • d) := by
  refine ⟨h.locallyIntegrableOn.smul c, h.locallyIntegrableOn_div.smul c, fun φ ↦ ?_⟩
  have hL : ∫ x, ⟪∇ (φ : E → ℝ) x, (c • u) x⟫_ℝ ∂μ =
      c * ∫ x, ⟪∇ (φ : E → ℝ) x, u x⟫_ℝ ∂μ := by
    simp only [Pi.smul_apply, real_inner_smul_right, integral_const_mul]
  have hR : ∫ x, (φ : E → ℝ) x * (c • d) x ∂μ = c * ∫ x, (φ : E → ℝ) x * d x ∂μ := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]
  rw [hL, hR, h.integral_inner_gradient_eq_neg_integral_mul φ, mul_neg]

/-- Weak divergence commutes with negation. -/
theorem HasWeakDivOn.neg {u : E → E} {d : E → ℝ} (h : HasWeakDivOn μ Ω u d) :
    HasWeakDivOn μ Ω (-u) (-d) := by
  simpa using h.smul (-1)

/-- Replacing `u` by an almost-everywhere equal vector field on `Ω` preserves `HasWeakDivOn`. -/
theorem HasWeakDivOn.congr_ae {u w : E → E} {d : E → ℝ} (h : HasWeakDivOn μ Ω u d)
    (hw : u =ᵐ[μ.restrict Ω] w) : HasWeakDivOn μ Ω w d := by
  refine ⟨h.locallyIntegrableOn.congr hw, h.locallyIntegrableOn_div, fun φ ↦ ?_⟩
  rw [← h.integral_inner_gradient_eq_neg_integral_mul φ]
  refine integral_congr_ae ?_
  filter_upwards [ae_imp_of_ae_restrict hw] with x hx
  by_cases hxΩ : x ∈ (Ω : Set E)
  · rw [hx hxΩ]
  · rw [gradient_of_notMem_tsupport (fun h' ↦ hxΩ (φ.tsupport_subset h')), inner_zero_left,
      inner_zero_left]

/-- Replacing `d` by an almost-everywhere equal scalar field on `Ω` preserves `HasWeakDivOn`. -/
theorem HasWeakDivOn.congr_ae_div {u : E → E} {d e : E → ℝ} (h : HasWeakDivOn μ Ω u d)
    (he : d =ᵐ[μ.restrict Ω] e) : HasWeakDivOn μ Ω u e := by
  refine ⟨h.locallyIntegrableOn, h.locallyIntegrableOn_div.congr he, fun φ ↦ ?_⟩
  rw [h.integral_inner_gradient_eq_neg_integral_mul φ]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_imp_of_ae_restrict he] with x hx
  by_cases hxΩ : x ∈ (Ω : Set E)
  · rw [hx hxΩ]
  · rw [image_eq_zero_of_notMem_tsupport (fun h' ↦ hxΩ (φ.tsupport_subset h')), zero_mul, zero_mul]

end WeakDivBasic

section WeakDivBorel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E}

private lemma integrable_inner_gradient_of_locallyIntegrableOn {u : E → E}
    (hu : LocallyIntegrableOn u Ω μ) (φ : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ ⟪∇ (φ : E → ℝ) x, u x⟫_ℝ) μ := by
  have hts : tsupport (fun x ↦ ∇ (φ : E → ℝ) x) ⊆ tsupport (φ : E → ℝ) :=
    closure_minimal
      ((Function.support_comp_subset (map_zero (InnerProductSpace.toDual ℝ E).symm) _).trans
        ((subset_tsupport _).trans (tsupport_fderiv_subset ℝ)))
      (isClosed_tsupport _)
  have hK : IsCompact (tsupport (fun x ↦ ∇ (φ : E → ℝ) x)) := φ.hasCompactSupport.gradient.isCompact
  have hgrad_cont : Continuous (fun x ↦ ∇ (φ : E → ℝ) x) := continuous_gradient_testFunction φ
  have hind : (tsupport (fun x ↦ ∇ (φ : E → ℝ) x)).indicator
      (fun x ↦ ⟪∇ (φ : E → ℝ) x, u x⟫_ℝ) = fun x ↦ ⟪∇ (φ : E → ℝ) x, u x⟫_ℝ :=
    Set.indicator_eq_self.2 <| Function.support_subset_iff'.2 fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx]
  rw [← hind, integrable_indicator_iff (isClosed_tsupport _).measurableSet]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hgrad_cont.continuousOn
  have huK := hu.integrableOn_compact_subset (hts.trans φ.tsupport_subset) hK
  refine Integrable.mono' (huK.norm.const_mul C)
    (continuous_inner.comp_aestronglyMeasurable₂
      hgrad_cont.aestronglyMeasurable.restrict huK.aestronglyMeasurable)
    ((ae_restrict_iff' (isClosed_tsupport _).measurableSet).2 (ae_of_all _ fun x hx ↦ ?_))
  calc ‖⟪∇ (φ : E → ℝ) x, u x⟫_ℝ‖ ≤ ‖∇ (φ : E → ℝ) x‖ * ‖u x‖ := norm_inner_le_norm _ _
    _ ≤ C * ‖u x‖ := mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

/-- Weak divergence is additive. -/
theorem HasWeakDivOn.add {u₁ u₂ : E → E} {d₁ d₂ : E → ℝ}
    (h₁ : HasWeakDivOn μ Ω u₁ d₁) (h₂ : HasWeakDivOn μ Ω u₂ d₂) :
    HasWeakDivOn μ Ω (u₁ + u₂) (d₁ + d₂) := by
  refine ⟨h₁.locallyIntegrableOn.add h₂.locallyIntegrableOn,
    h₁.locallyIntegrableOn_div.add h₂.locallyIntegrableOn_div, fun φ ↦ ?_⟩
  have hL : ∫ x, ⟪∇ (φ : E → ℝ) x, (u₁ + u₂) x⟫_ℝ ∂μ =
      (∫ x, ⟪∇ (φ : E → ℝ) x, u₁ x⟫_ℝ ∂μ) + ∫ x, ⟪∇ (φ : E → ℝ) x, u₂ x⟫_ℝ ∂μ := by
    simp only [Pi.add_apply, inner_add_right]
    exact integral_add
      (integrable_inner_gradient_of_locallyIntegrableOn h₁.locallyIntegrableOn φ)
      (integrable_inner_gradient_of_locallyIntegrableOn h₂.locallyIntegrableOn φ)
  have hR : ∫ x, (φ : E → ℝ) x * (d₁ + d₂) x ∂μ =
      (∫ x, (φ : E → ℝ) x * d₁ x ∂μ) + ∫ x, (φ : E → ℝ) x * d₂ x ∂μ := by
    simp only [Pi.add_apply, mul_add]
    exact integral_add
      (by simpa only [smul_eq_mul] using φ.integrable_smul h₁.locallyIntegrableOn_div)
      (by simpa only [smul_eq_mul] using φ.integrable_smul h₂.locallyIntegrableOn_div)
  rw [hL, hR, h₁.integral_inner_gradient_eq_neg_integral_mul φ,
    h₂.integral_inner_gradient_eq_neg_integral_mul φ, neg_add]

/-- Weak divergence commutes with subtraction. -/
theorem HasWeakDivOn.sub {u₁ u₂ : E → E} {d₁ d₂ : E → ℝ}
    (h₁ : HasWeakDivOn μ Ω u₁ d₁) (h₂ : HasWeakDivOn μ Ω u₂ d₂) :
    HasWeakDivOn μ Ω (u₁ - u₂) (d₁ - d₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- **Almost-everywhere uniqueness of the weak divergence.** Two weak divergences of the same
vector field `u` on `Ω` agree almost everywhere on `Ω`. -/
theorem HasWeakDivOn.ae_eq {u : E → E} {d₁ d₂ : E → ℝ}
    (h₁ : HasWeakDivOn μ Ω u d₁) (h₂ : HasWeakDivOn μ Ω u d₂) :
    d₁ =ᵐ[μ.restrict Ω] d₂ := by
  have key : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ (Ω : Set E) →
      ∫ x, φ x • (d₁ - d₂) x ∂μ = 0 := by
    intro φ hφ hφc hφs
    let Φ : 𝓓(Ω, ℝ) := ⟨φ, hφ, hφc, hφs⟩
    have hΦcoe : ∀ x, (Φ : E → ℝ) x = φ x := fun _ ↦ rfl
    have hi₁ : Integrable (fun x ↦ (Φ : E → ℝ) x * d₁ x) μ := by
      simpa only [smul_eq_mul] using Φ.integrable_smul h₁.locallyIntegrableOn_div
    have hi₂ : Integrable (fun x ↦ (Φ : E → ℝ) x * d₂ x) μ := by
      simpa only [smul_eq_mul] using Φ.integrable_smul h₂.locallyIntegrableOn_div
    have hsame : ∫ x, (Φ : E → ℝ) x * d₁ x ∂μ = ∫ x, (Φ : E → ℝ) x * d₂ x ∂μ :=
      neg_injective ((h₁.integral_inner_gradient_eq_neg_integral_mul Φ).symm.trans
        (h₂.integral_inner_gradient_eq_neg_integral_mul Φ))
    have hsub : ∫ x, (Φ : E → ℝ) x * (d₁ - d₂) x ∂μ = 0 := by
      simp only [Pi.sub_apply, mul_sub]
      rw [integral_sub hi₁ hi₂, hsame, sub_self]
    simpa only [hΦcoe, smul_eq_mul] using hsub
  have hzero := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (h₁.locallyIntegrableOn_div.sub h₂.locallyIntegrableOn_div) key
  rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [hzero] with x hx hxΩ
  simpa [sub_eq_zero] using hx hxΩ

/-- **Compatibility of weak divergence with weak Fréchet derivatives.** If `u` has weak Fréchet
derivative `U` on `Ω`, then its weak divergence is `fun x ↦ LinearMap.trace ℝ E (U x)`. -/
theorem hasWeakDivOn_of_hasWeakFDerivOn {u : E → E} {U : E → E →L[ℝ] E}
    (h : HasWeakFDerivOn μ Ω u U) :
    HasWeakDivOn μ Ω u (fun x ↦ LinearMap.trace ℝ E (U x : E →ₗ[ℝ] E)) := by
  have htr : LocallyIntegrableOn (fun x ↦ LinearMap.trace ℝ E (U x : E →ₗ[ℝ] E)) Ω μ := by
    simpa [Function.comp_def] using
      (traceCLM ℝ E).locallyIntegrableOn_comp h.locallyIntegrableOn_deriv
  refine ⟨h.locallyIntegrableOn, htr, fun φ ↦ ?_⟩
  simpa only [smul_eq_mul] using h.integral_inner_gradient_eq_neg_integral_smul_trace φ

omit [MeasurableSpace E] [BorelSpace E] in
private lemma gradient_fun_mul_of_differentiableOn {ψ : E → ℝ} (hψ : DifferentiableOn ℝ ψ Ω)
    (φ : 𝓓(Ω, ℝ)) (x : E) :
    ∇ (fun y ↦ ψ y * (φ : E → ℝ) y) x = ψ x • ∇ (φ : E → ℝ) x + (φ : E → ℝ) x • ∇ ψ x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  ext v
  have hφx : DifferentiableAt ℝ (φ : E → ℝ) x := φ.contDiff.differentiable (by simp) x
  have hprod_diff : DifferentiableAt ℝ (fun y ↦ ψ y * (φ : E → ℝ) y) x := by
    by_cases hx : x ∈ tsupport (φ : E → ℝ)
    · exact (hψ.differentiableAt (Ω.isOpen.mem_nhds (φ.tsupport_subset hx))).mul hφx
    · refine (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport (φ : E → ℝ)).isOpen_compl.mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  simp only [map_add, map_smul, toDual_gradient, add_apply, smul_apply, smul_eq_mul]
  rw [← hprod_diff.lineDeriv_eq_fderiv, ← hφx.lineDeriv_eq_fderiv]
  simpa only [smul_eq_mul, mul_comm ((φ : E → ℝ) x)] using
    TestFunction.lineDeriv_fun_smul_of_differentiableOn hψ φ x v

/-- **Product rule for weak divergence with a smooth scalar factor.** If `u` has weak divergence
`d` on `Ω` and `ψ` is smooth on `Ω`, then `ψ • u` has weak divergence
`fun x ↦ ψ x * d x + ⟪∇ ψ x, u x⟫_ℝ` on `Ω`. -/
theorem HasWeakDivOn.contDiffOn_smul {u : E → E} {d ψ : E → ℝ} (h : HasWeakDivOn μ Ω u d)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) :
    HasWeakDivOn μ Ω (fun x ↦ ψ x • u x) (fun x ↦ ψ x * d x + ⟪∇ ψ x, u x⟫_ℝ) := by
  have hgradψ_cd : ContDiffOn ℝ ∞ (fun x ↦ ∇ ψ x) Ω :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffOn.comp
      (hψ.fderiv_of_isOpen Ω.isOpen (by simp)) (Set.mapsTo_univ _ _)
  have hgradψ_cont : ContinuousOn (fun x ↦ innerSL ℝ (∇ ψ x)) Ω :=
    (innerSL ℝ (E := E)).continuous.comp_continuousOn hgradψ_cd.continuousOn
  have huψ : LocallyIntegrableOn (fun x ↦ ψ x • u x) Ω μ :=
    h.locallyIntegrableOn.continuousOn_smul_of_isOpen Ω.isOpen hψ.continuousOn
  have hdψ : LocallyIntegrableOn (fun x ↦ ψ x * d x) Ω μ := by
    simpa only [smul_eq_mul] using
      h.locallyIntegrableOn_div.continuousOn_smul_of_isOpen Ω.isOpen hψ.continuousOn
  have hinner : LocallyIntegrableOn (fun x ↦ ⟪∇ ψ x, u x⟫_ℝ) Ω μ := by
    simpa only [innerSL_apply_apply] using
      h.locallyIntegrableOn.continuousOn_clm_apply Ω.isOpen.isLocallyClosed hgradψ_cont
  refine ⟨huψ, hdψ.add hinner, fun φ ↦ ?_⟩
  obtain ⟨Φ, hΦ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn hψ φ
  have hΦmul : (Φ : E → ℝ) = fun x ↦ ψ x * (φ : E → ℝ) x :=
    funext fun x ↦ by simpa only [smul_eq_mul] using congrFun hΦ x
  have hint1 := integrable_inner_gradient_of_locallyIntegrableOn h.locallyIntegrableOn Φ
  have hint2 : Integrable (fun x ↦ (φ : E → ℝ) x * ⟪∇ ψ x, u x⟫_ℝ) μ := by
    simpa only [smul_eq_mul] using φ.integrable_smul hinner
  have hint3 : Integrable (fun x ↦ (φ : E → ℝ) x * (ψ x * d x)) μ := by
    simpa only [smul_eq_mul] using φ.integrable_smul hdψ
  have hgradΦ : ∀ x, ∇ (Φ : E → ℝ) x = ψ x • ∇ (φ : E → ℝ) x + (φ : E → ℝ) x • ∇ ψ x := fun x ↦ by
    rw [hΦmul]; exact gradient_fun_mul_of_differentiableOn (hψ.differentiableOn (by simp)) φ x
  have hsplit : ∫ x, (φ : E → ℝ) x * (ψ x * d x + ⟪∇ ψ x, u x⟫_ℝ) ∂μ =
      (∫ x, (Φ : E → ℝ) x * d x ∂μ) + ∫ x, (φ : E → ℝ) x * ⟪∇ ψ x, u x⟫_ℝ ∂μ := by
    simp_rw [mul_add]; rw [integral_add hint3 hint2]
    congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ by rw [hΦmul]; ring)
  calc ∫ x, ⟪∇ (φ : E → ℝ) x, ψ x • u x⟫_ℝ ∂μ
      = ∫ x, (⟪∇ (Φ : E → ℝ) x, u x⟫_ℝ - (φ : E → ℝ) x * ⟪∇ ψ x, u x⟫_ℝ) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        change ⟪∇ (φ : E → ℝ) x, ψ x • u x⟫_ℝ =
          ⟪∇ (Φ : E → ℝ) x, u x⟫_ℝ - (φ : E → ℝ) x * ⟪∇ ψ x, u x⟫_ℝ
        rw [hgradΦ x, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_right]
        ring
    _ = (∫ x, ⟪∇ (Φ : E → ℝ) x, u x⟫_ℝ ∂μ) - ∫ x, (φ : E → ℝ) x * ⟪∇ ψ x, u x⟫_ℝ ∂μ :=
        integral_sub hint1 hint2
    _ = -∫ x, (Φ : E → ℝ) x * d x ∂μ - ∫ x, (φ : E → ℝ) x * ⟪∇ ψ x, u x⟫_ℝ ∂μ := by
        rw [h.integral_inner_gradient_eq_neg_integral_mul Φ]
    _ = -∫ x, (φ : E → ℝ) x * (ψ x * d x + ⟪∇ ψ x, u x⟫_ℝ) ∂μ := by rw [hsplit]; ring

/-- **Product rule for weak divergence of a weakly differentiable vector field with a $C^1$ scalar
factor.** For an additive Haar measure `μ`, if `u` has weak Fréchet derivative `U` on `Ω` and `ψ`
is $C^1$ on `Ω`, then `ψ • u` has weak divergence
`fun x ↦ ψ x * LinearMap.trace ℝ E (U x) + ⟪∇ ψ x, u x⟫_ℝ` on `Ω`. -/
theorem hasWeakDivOn_contDiffOn_smul_of_hasWeakFDerivOn [μ.IsAddHaarMeasure]
    {u : E → E} {U : E → E →L[ℝ] E} {ψ : E → ℝ}
    (h : HasWeakFDerivOn μ Ω u U) (hψ : ContDiffOn ℝ 1 ψ Ω) :
    HasWeakDivOn μ Ω (fun x ↦ ψ x • u x)
      (fun x ↦ ψ x * LinearMap.trace ℝ E (U x : E →ₗ[ℝ] E) + ⟪∇ ψ x, u x⟫_ℝ) := by
  refine (hasWeakDivOn_of_hasWeakFDerivOn
    (h.contDiffOn_smul_of_ne_zero hψ one_ne_zero)).congr_ae_div (ae_of_all _ fun x ↦ ?_)
  change LinearMap.trace ℝ E
      (((ψ x • U x + (fderiv ℝ ψ x).smulRight (u x)) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
    ψ x * LinearMap.trace ℝ E (U x : E →ₗ[ℝ] E) + ⟪∇ ψ x, u x⟫_ℝ
  have hcoe : (((ψ x • U x + (fderiv ℝ ψ x).smulRight (u x)) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      ψ x • (U x : E →ₗ[ℝ] E) + (fderiv ℝ ψ x : E →ₗ[ℝ] ℝ).smulRight (u x) := by ext v; simp
  rw [hcoe, map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul,
    ContinuousLinearMap.coe_coe, ← inner_gradient_left]

end WeakDivBorel

section SobolevDivBridge

noncomputable section

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- Embed an $L^2$ vector field `u` and $L^2$ scalar field `d` satisfying `HasWeakDivOn μ Ω u d`
into the canonical Hilbert space `SobolevDiv.HDiv μ Ω`. -/
def HDiv.ofHasWeakDivOn (u : Lp E 2 (μ.restrict (Ω : Set E)))
    (d : Lp ℝ 2 (μ.restrict (Ω : Set E))) (h : HasWeakDivOn μ Ω u d) :
    SobolevDiv.HDiv μ Ω :=
  SobolevDiv.HDiv.mkOfTest u d fun φ ↦ by
    have h1 : (∫ x in (Ω : Set E), ⟪u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ) =
        ∫ x, ⟪∇ (φ : E → ℝ) x, u x⟫_ℝ ∂μ := by
      have heq := TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient (μ := μ)
        φ (u : E → E) φ.tsupport_subset
      simpa only [real_inner_comm] using heq
    have h2 : (∫ x in (Ω : Set E), d x * (φ : E → ℝ) x ∂μ) =
        ∫ x, (φ : E → ℝ) x * d x ∂μ := by
      have heq := setIntegral_smul_eq_integral_smul (μ := μ) (w := (d : E → ℝ)) φ
      simpa only [smul_eq_mul, mul_comm] using heq
    rw [h1, h2, h.integral_inner_gradient_eq_neg_integral_mul φ, neg_add_cancel]

/-- The `L²` vector-field component of `HDiv.ofHasWeakDivOn u d h` is `u`. -/
@[simp, grind =]
theorem HDiv.field_ofHasWeakDivOn (u : Lp E 2 (μ.restrict (Ω : Set E)))
    (d : Lp ℝ 2 (μ.restrict (Ω : Set E))) (h : HasWeakDivOn μ Ω u d) :
    SobolevDiv.HDiv.field (HDiv.ofHasWeakDivOn u d h) = u :=
  SobolevDiv.HDiv.field_mkOfTest u d _

/-- The `L²` weak-divergence component of `HDiv.ofHasWeakDivOn u d h` is `d`. -/
@[simp, grind =]
theorem HDiv.div_ofHasWeakDivOn (u : Lp E 2 (μ.restrict (Ω : Set E)))
    (d : Lp ℝ 2 (μ.restrict (Ω : Set E))) (h : HasWeakDivOn μ Ω u d) :
    SobolevDiv.HDiv.div (HDiv.ofHasWeakDivOn u d h) = d :=
  SobolevDiv.HDiv.div_mkOfTest u d _

/-- Every element `J : SobolevDiv.HDiv μ Ω` satisfies `HasWeakDivOn` with its field and divergence
projections. -/
theorem hasWeakDivOn_of_hdiv (J : SobolevDiv.HDiv μ Ω) :
    HasWeakDivOn μ Ω (SobolevDiv.HDiv.field J) (SobolevDiv.HDiv.div J) := by
  have hu : LocallyIntegrableOn (SobolevDiv.HDiv.field J) Ω μ :=
    Lp.locallyIntegrableOn (SobolevDiv.HDiv.field J) (by norm_num)
  have hd : LocallyIntegrableOn (SobolevDiv.HDiv.div J) Ω μ :=
    Lp.locallyIntegrableOn (SobolevDiv.HDiv.div J) (by norm_num)
  refine ⟨hu, hd, fun φ ↦ ?_⟩
  have hmem := (SobolevDiv.mem_hDivSubmodule_iff.mp J.2) φ
  rw [SobolevDiv.HDiv.coe_fst, SobolevDiv.HDiv.coe_snd,
    L2.inner_def, L2.inner_def, TauCeti.W1p.gradient_ofTestFunctionₗ,
    TauCeti.W1p.value_ofTestFunctionₗ] at hmem
  have h1 : (∫ x in (Ω : Set E), ⟪SobolevDiv.HDiv.field J x,
      TauCeti.gradientTestFunctionLp (mu := μ) 2 φ x⟫_ℝ ∂μ) =
      ∫ x, ⟪∇ (φ : E → ℝ) x, SobolevDiv.HDiv.field J x⟫_ℝ ∂μ := by
    have hae : (fun x ↦ ⟪SobolevDiv.HDiv.field J x,
        TauCeti.gradientTestFunctionLp (mu := μ) 2 φ x⟫_ℝ) =ᵐ[μ.restrict (Ω : Set E)]
        fun x ↦ ⟪SobolevDiv.HDiv.field J x, ∇ (φ : E → ℝ) x⟫_ℝ :=
      (TauCeti.gradientTestFunctionLp_apply_ae (mu := μ) 2 φ).mono fun x hx ↦ by
        dsimp only; rw [hx]
    rw [integral_congr_ae hae]
    simpa only [real_inner_comm] using
      TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient (μ := μ)
        φ (SobolevDiv.HDiv.field J : E → E) φ.tsupport_subset
  have h2 : (∫ x in (Ω : Set E), ⟪SobolevDiv.HDiv.div J x,
      TauCeti.testFunctionLp (mu := μ) 2 φ x⟫_ℝ ∂μ) =
      ∫ x, (φ : E → ℝ) x * SobolevDiv.HDiv.div J x ∂μ := by
    have hae : (fun x ↦ ⟪SobolevDiv.HDiv.div J x,
        TauCeti.testFunctionLp (mu := μ) 2 φ x⟫_ℝ) =ᵐ[μ.restrict (Ω : Set E)]
        fun x ↦ (φ : E → ℝ) x * SobolevDiv.HDiv.div J x :=
      (TauCeti.testFunctionLp_apply_ae (mu := μ) 2 φ).mono fun x hx ↦ by
        simp only [hx, RCLike.inner_apply, conj_trivial]
    rw [integral_congr_ae hae]
    simpa only [smul_eq_mul] using
      setIntegral_smul_eq_integral_smul (μ := μ) (w := (SobolevDiv.HDiv.div J : E → ℝ)) φ
  rw [h1, h2] at hmem
  exact add_eq_zero_iff_eq_neg.mp hmem

end

end SobolevDivBridge

end VectorSobolev
