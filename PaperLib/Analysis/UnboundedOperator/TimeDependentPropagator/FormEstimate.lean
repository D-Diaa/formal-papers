/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.TimeDependentPropagator.Bounded
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Form-Bounded Self-Adjoint Families and Single-Step Stone Estimates

This module introduces `LinearPMap.shiftedSqrt`, `LinearPMap.formQuadForm`,
`LinearPMap.IsFormLipschitzFamily`, and the single frozen-time unitary step
`LinearPMap.stoneStep`, together with form-domain invariance, form-norm estimates, spectral
truncation approximation on `Q = dom(A^{1/2})`, Stone differentiation, and the one-step Duhamel
inner-product identity.

## Main declarations

* **Form-bounded families:** `LinearPMap.shiftedSqrt`, `LinearPMap.shiftedSqrt_def`,
  `LinearPMap.formQuadForm`, `LinearPMap.formQuadForm_apply`, `LinearPMap.IsFormLipschitzFamily`,
  `LinearPMap.isFormLipschitzFamily_iff`.
* **Single Stone step:** `LinearPMap.stoneStep`, `LinearPMap.stoneStep_def`,
  `LinearPMap.stoneStep_eq`, `LinearPMap.stoneStep_zero`, `LinearPMap.stoneStep_comp`,
  `LinearPMap.stoneStep_adjoint`, `LinearPMap.norm_stoneStep_apply`, `LinearPMap.diag_stoneStep`,
  `LinearPMap.stoneStep_mem_form`, `LinearPMap.stoneStep_rpow_bound`,
  `LinearPMap.continuous_stoneStep_apply`.
* **Form estimates & one-step Duhamel:** `LinearPMap.norm_formQuadForm_le`,
  `LinearPMap.formQuadForm_sub_le`, `LinearPMap.tendsto_rpow_half_spectralProj_Icc`,
  `LinearPMap.formQuadForm_eq_inner_of_mem_domain`, `LinearPMap.formQuadForm_symm`,
  `LinearPMap.hasDerivAt_stoneStep_of_mem_domain`, `LinearPMap.stoneStep_duhamel_inner`,
  `LinearPMap.norm_refInvSqrt_le_of_inner`, `LinearPMap.stoneStep_sub_one_inner`,
  `LinearPMap.hasDerivAt_inner_stoneStep_zero`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal NNReal Interval

namespace LinearPMap

section FormEstimate

open intervalIntegral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The shifted half-power `(H(t) + μ)^{1/2}` of a self-adjoint operator `H_fam t` whose shift
`H_fam t + μ` is nonnegative. -/
def shiftedSqrt (H_fam : ℝ → H →ₗ.[ℂ] H) (μ t : ℝ) (hsa : IsSelfAdjoint (H_fam t))
    (hnn : ((H_fam t).addBounded ((μ : ℂ) • 1)).IsNonnegative) : H →ₗ.[ℂ] H :=
  ((H_fam t).addBounded ((μ : ℂ) • 1)).rpow
    (isSelfAdjoint_addBounded hsa (isSelfAdjoint_real_smul_one μ)) hnn (1 / 2)

theorem shiftedSqrt_def (H_fam : ℝ → H →ₗ.[ℂ] H) (μ t : ℝ) (hsa : IsSelfAdjoint (H_fam t))
    (hnn : ((H_fam t).addBounded ((μ : ℂ) • 1)).IsNonnegative) :
    shiftedSqrt H_fam μ t hsa hnn =
      ((H_fam t).addBounded ((μ : ℂ) • 1)).rpow
        (isSelfAdjoint_addBounded hsa (isSelfAdjoint_real_smul_one μ)) hnn (1 / 2) := rfl

/-- The closed sesquilinear form `q_t(u, v) = ⟪(H(t) + μ)^{1/2} u, (H(t) + μ)^{1/2} v⟫ - μ ⟪u, v⟫`
associated with `H_fam t` on `Q = dom(A^{1/2})`. -/
def formQuadForm {T₀ : H →ₗ.[ℂ] H} (hT₀ : IsSelfAdjoint T₀) (hT₀_nn : T₀.IsNonnegative)
    (H_fam : ℝ → H →ₗ.[ℂ] H) (μ t : ℝ) (hsa : IsSelfAdjoint (H_fam t))
    (hnn : ((H_fam t).addBounded ((μ : ℂ) • 1)).IsNonnegative)
    (hdom : (shiftedSqrt H_fam μ t hsa hnn).domain = (refFormHalf T₀ hT₀ hT₀_nn).domain)
    (u v : (refFormHalf T₀ hT₀ hT₀_nn).domain) : ℂ :=
  ⟪shiftedSqrt H_fam μ t hsa hnn ⟨(u : H), hdom.symm ▸ u.2⟩,
    shiftedSqrt H_fam μ t hsa hnn ⟨(v : H), hdom.symm ▸ v.2⟩⟫_ℂ - (μ : ℂ) * ⟪(u : H), (v : H)⟫_ℂ

@[simp] theorem formQuadForm_apply {T₀ : H →ₗ.[ℂ] H} (hT₀ : IsSelfAdjoint T₀)
    (hT₀_nn : T₀.IsNonnegative) (H_fam : ℝ → H →ₗ.[ℂ] H) (μ t : ℝ) (hsa : IsSelfAdjoint (H_fam t))
    (hnn : ((H_fam t).addBounded ((μ : ℂ) • 1)).IsNonnegative)
    (hdom : (shiftedSqrt H_fam μ t hsa hnn).domain = (refFormHalf T₀ hT₀ hT₀_nn).domain)
    (u v : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    formQuadForm hT₀ hT₀_nn H_fam μ t hsa hnn hdom u v =
      ⟪shiftedSqrt H_fam μ t hsa hnn ⟨(u : H), hdom.symm ▸ u.2⟩,
        shiftedSqrt H_fam μ t hsa hnn ⟨(v : H), hdom.symm ▸ v.2⟩⟫_ℂ -
        (μ : ℂ) * ⟪(u : H), (v : H)⟫_ℂ := rfl

/-- Predicate stating that `H_fam` is a **form-bounded Lipschitz self-adjoint family** on `[-T, T]`
relative to `A = T₀ + 1` with shift `μ ≥ 0`, energy comparison constants `c₁, c₂ > 0`, and
form-Lipschitz constant `L ≥ 0` (Simon Theorem II.27 / Lewin–Nam–Schlein Appendix A). -/
structure IsFormLipschitzFamily (T₀ : H →ₗ.[ℂ] H) (hT₀ : IsSelfAdjoint T₀)
    (hT₀_nn : T₀.IsNonnegative) (H_fam : ℝ → H →ₗ.[ℂ] H) (T μ c₁ c₂ L : ℝ) : Prop where
  T_pos : 0 < T
  μ_nonneg : 0 ≤ μ
  c₁_pos : 0 < c₁
  c₂_pos : 0 < c₂
  L_nonneg : 0 ≤ L
  hsa : ∀ t ∈ Icc (-T) T, IsSelfAdjoint (H_fam t)
  hnn : ∀ t ∈ Icc (-T) T, ((H_fam t).addBounded ((μ : ℂ) • 1)).IsNonnegative
  hdom : ∀ t (ht : t ∈ Icc (-T) T),
    (shiftedSqrt H_fam μ t (hsa t ht) (hnn t ht)).domain = (refFormHalf T₀ hT₀ hT₀_nn).domain
  hequiv : ∀ t (ht : t ∈ Icc (-T) T) (u : (refFormHalf T₀ hT₀ hT₀_nn).domain),
    c₁ * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ^ 2 ≤
        ‖shiftedSqrt H_fam μ t (hsa t ht) (hnn t ht) ⟨(u : H), (hdom t ht).symm ▸ u.2⟩‖ ^ 2 ∧
      ‖shiftedSqrt H_fam μ t (hsa t ht) (hnn t ht) ⟨(u : H), (hdom t ht).symm ▸ u.2⟩‖ ^ 2 ≤
        c₂ * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ^ 2
  hlip : ∀ t₁ (ht₁ : t₁ ∈ Icc (-T) T) t₂ (ht₂ : t₂ ∈ Icc (-T) T)
    (u v : (refFormHalf T₀ hT₀ hT₀_nn).domain),
    ‖formQuadForm hT₀ hT₀_nn H_fam μ t₁ (hsa t₁ ht₁) (hnn t₁ ht₁) (hdom t₁ ht₁) u v -
        formQuadForm hT₀ hT₀_nn H_fam μ t₂ (hsa t₂ ht₂) (hnn t₂ ht₂) (hdom t₂ ht₂) u v‖ ≤
      L * |t₁ - t₂| * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ * ‖refFormHalf T₀ hT₀ hT₀_nn v‖

theorem isFormLipschitzFamily_iff (T₀ : H →ₗ.[ℂ] H) (hT₀ : IsSelfAdjoint T₀)
    (hT₀_nn : T₀.IsNonnegative) (H_fam : ℝ → H →ₗ.[ℂ] H) (T μ c₁ c₂ L : ℝ) :
    IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L ↔
      0 < T ∧ 0 ≤ μ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 ≤ L ∧
      ∃ (hsa : ∀ t ∈ Icc (-T) T, IsSelfAdjoint (H_fam t))
        (hnn : ∀ t ∈ Icc (-T) T, ((H_fam t).addBounded ((μ : ℂ) • 1)).IsNonnegative)
        (hdom : ∀ t (ht : t ∈ Icc (-T) T),
          (shiftedSqrt H_fam μ t (hsa t ht) (hnn t ht)).domain =
            (refFormHalf T₀ hT₀ hT₀_nn).domain),
        (∀ t (ht : t ∈ Icc (-T) T) (u : (refFormHalf T₀ hT₀ hT₀_nn).domain),
          c₁ * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ^ 2 ≤
              ‖shiftedSqrt H_fam μ t (hsa t ht) (hnn t ht) ⟨(u : H), (hdom t ht).symm ▸ u.2⟩‖ ^ 2 ∧
            ‖shiftedSqrt H_fam μ t (hsa t ht) (hnn t ht) ⟨(u : H), (hdom t ht).symm ▸ u.2⟩‖ ^ 2 ≤
              c₂ * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ^ 2) ∧
        (∀ t₁ (ht₁ : t₁ ∈ Icc (-T) T) t₂ (ht₂ : t₂ ∈ Icc (-T) T)
          (u v : (refFormHalf T₀ hT₀ hT₀_nn).domain),
          ‖formQuadForm hT₀ hT₀_nn H_fam μ t₁ (hsa t₁ ht₁) (hnn t₁ ht₁) (hdom t₁ ht₁) u v -
              formQuadForm hT₀ hT₀_nn H_fam μ t₂ (hsa t₂ ht₂) (hnn t₂ ht₂) (hdom t₂ ht₂) u v‖ ≤
            L * |t₁ - t₂| * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ * ‖refFormHalf T₀ hT₀ hT₀_nn v‖) :=
  ⟨fun h ↦ ⟨h.T_pos, h.μ_nonneg, h.c₁_pos, h.c₂_pos, h.L_nonneg, h.hsa, h.hnn, h.hdom,
    h.hequiv, h.hlip⟩,
   fun ⟨hT, hμ, hc₁, hc₂, hL, hsa, hnn, hdom, heq, hlip⟩ ↦
    ⟨hT, hμ, hc₁, hc₂, hL, hsa, hnn, hdom, heq, hlip⟩⟩

/-- Single unitary Stone step `exp(-i δ H(r))` at frozen time `r` for step length `δ`, totalized to
`1` outside `{r | IsSelfAdjoint (H_fam r)}`. -/
def stoneStep (H_fam : ℝ → H →ₗ.[ℂ] H) (r δ : ℝ) : H →L[ℂ] H :=
  @dite _ (IsSelfAdjoint (H_fam r)) (Classical.propDecidable _)
    (fun h ↦ ((H_fam r).realSpectralPVM h).integral (ProjValMeasure.expISymbol (-δ))) (fun _ ↦ 1)

theorem stoneStep_def (H_fam : ℝ → H →ₗ.[ℂ] H) (r δ : ℝ) :
    stoneStep H_fam r δ = @dite _ (IsSelfAdjoint (H_fam r)) (Classical.propDecidable _)
      (fun h ↦ ((H_fam r).realSpectralPVM h).integral (ProjValMeasure.expISymbol (-δ)))
      (fun _ ↦ 1) := rfl

/-- Spectral representation of `stoneStep H_fam r δ` when `H_fam r` is self-adjoint. -/
theorem stoneStep_eq {H_fam : ℝ → H →ₗ.[ℂ] H} {r : ℝ} (h : IsSelfAdjoint (H_fam r)) (δ : ℝ) :
    stoneStep H_fam r δ =
      ((H_fam r).spectralPVM h).integral (ProjValMeasure.expISymbol (-δ)) := by
  rw [stoneStep, dite_eq_left h, spectralPVM_eq_realSpectralPVM h]

@[simp] theorem stoneStep_zero (H_fam : ℝ → H →ₗ.[ℂ] H) (r : ℝ) : stoneStep H_fam r 0 = 1 := by
  by_cases h : IsSelfAdjoint (H_fam r)
  · rw [stoneStep_eq h 0, neg_zero, ProjValMeasure.expISymbol_zero, map_one]
  · rw [stoneStep, dite_eq_right h]

/-- Group law for `stoneStep` at fixed time `r`:
`stoneStep H_fam r δ₁ ∘L stoneStep H_fam r δ₂ = stoneStep H_fam r (δ₁ + δ₂)`. -/
theorem stoneStep_comp {H_fam : ℝ → H →ₗ.[ℂ] H} (r δ₁ δ₂ : ℝ) :
    stoneStep H_fam r δ₁ ∘L stoneStep H_fam r δ₂ = stoneStep H_fam r (δ₁ + δ₂) := by
  by_cases h : IsSelfAdjoint (H_fam r)
  · rw [stoneStep_eq h, stoneStep_eq h, stoneStep_eq h, ← ContinuousLinearMap.mul_def, ← map_mul,
      ← ProjValMeasure.expISymbol_add, neg_add]
  · rw [stoneStep, stoneStep, stoneStep, dite_eq_right h, dite_eq_right h, dite_eq_right h]
    exact ContinuousLinearMap.comp_id 1

/-- Adjoint of `stoneStep`: `(stoneStep H_fam r δ).adjoint = stoneStep H_fam r (-δ)`. -/
theorem stoneStep_adjoint {H_fam : ℝ → H →ₗ.[ℂ] H} (r δ : ℝ) :
    (stoneStep H_fam r δ).adjoint = stoneStep H_fam r (-δ) := by
  by_cases h : IsSelfAdjoint (H_fam r)
  · rw [stoneStep_eq h, stoneStep_eq h, ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
      ProjValMeasure.star_expISymbol]
  · rw [stoneStep, stoneStep, dite_eq_right h, dite_eq_right h,
      ← ContinuousLinearMap.star_eq_adjoint, star_one]

/-- Isometricity of `stoneStep`: `‖stoneStep H_fam r δ x‖ = ‖x‖`. -/
@[simp] theorem norm_stoneStep_apply {H_fam : ℝ → H →ₗ.[ℂ] H} (r δ : ℝ) (x : H) :
    ‖stoneStep H_fam r δ x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have hin : ⟪stoneStep H_fam r δ x, stoneStep H_fam r δ x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, stoneStep_adjoint,
      ← ContinuousLinearMap.comp_apply, stoneStep_comp, neg_add_cancel, stoneStep_zero,
      one_apply_eq_self]
  have hre := congrArg Complex.re hin
  rwa [← RCLike.re_to_complex, inner_self_eq_norm_sq, ← RCLike.re_to_complex,
    inner_self_eq_norm_sq] at hre

/-- Preservation of diagonal spectral measures under `stoneStep`. -/
theorem diag_stoneStep {H_fam : ℝ → H →ₗ.[ℂ] H} {r : ℝ} (h : IsSelfAdjoint (H_fam r))
    (δ : ℝ) (x : H) : ((H_fam r).spectralPVM h).diag (stoneStep H_fam r δ x) =
      ((H_fam r).spectralPVM h).diag x := by
  rw [stoneStep_eq h, ProjValMeasure.diag_integral_apply]
  have h1 : (fun lam : ℝ ↦ ENNReal.ofReal (‖ProjValMeasure.expISymbol (-δ) lam‖ ^ 2)) = 1 := by
    ext lam; rw [ProjValMeasure.expISymbol_apply, Complex.norm_exp,
      show (Complex.I * ((-δ : ℝ) : ℂ) * (lam : ℂ)).re = 0 by simp, Real.exp_zero]; simp
  rw [h1, withDensity_one]

section FormHelpers

variable {T₀ : H →ₗ.[ℂ] H} {hT₀ : IsSelfAdjoint T₀} {hT₀_nn : T₀.IsNonnegative}
  {H_fam : ℝ → H →ₗ.[ℂ] H} {T μ c₁ c₂ L : ℝ}

/-- Each single Stone step `stoneStep H_fam r δ` preserves `Q = dom(A^{1/2})` and conserves the
shifted instantaneous energy `‖(H(r) + μ)^{1/2} ·‖²`. -/
theorem stoneStep_mem_form (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {r : ℝ} (hr : r ∈ Icc (-T) T) (δ : ℝ) {x : H} (hx : x ∈ (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ∃ hmem : stoneStep H_fam r δ x ∈ (refFormHalf T₀ hT₀ hT₀_nn).domain,
      ‖shiftedSqrt H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr)
          ⟨stoneStep H_fam r δ x, (hfam.hdom r hr).symm ▸ hmem⟩‖ ^ 2 =
        ‖shiftedSqrt H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr)
          ⟨x, (hfam.hdom r hr).symm ▸ hx⟩‖ ^ 2 := by
  have hS := isSelfAdjoint_addBounded (hfam.hsa r hr) (isSelfAdjoint_real_smul_one μ)
  have hdiag : (((H_fam r).addBounded ((μ : ℂ) • 1)).spectralPVM hS).diag (stoneStep H_fam r δ x) =
      (((H_fam r).addBounded ((μ : ℂ) • 1)).spectralPVM hS).diag x := by
    rw [spectralPVM_addBounded_real_one (hfam.hsa r hr) μ hS, ProjValMeasure.map_diag,
      ProjValMeasure.map_diag, diag_stoneStep]
  have hmem_S : stoneStep H_fam r δ x ∈
      (shiftedSqrt H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr)).domain := by
    have hxS : x ∈ (shiftedSqrt H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr)).domain :=
      (hfam.hdom r hr).symm ▸ hx
    rw [shiftedSqrt_def, mem_rpow_domain_iff] at hxS ⊢; rwa [hdiag]
  refine ⟨(hfam.hdom r hr) ▸ hmem_S, ?_⟩
  have hL : ‖shiftedSqrt H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr)
      ⟨stoneStep H_fam r δ x, hmem_S⟩‖ ^ 2 = _ :=
    norm_sq_rpow_apply hS (hfam.hnn r hr) (1 / 2) ⟨stoneStep H_fam r δ x, hmem_S⟩
  have hR : ‖shiftedSqrt H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr)
      ⟨x, (hfam.hdom r hr).symm ▸ hx⟩‖ ^ 2 = _ :=
    norm_sq_rpow_apply hS (hfam.hnn r hr) (1 / 2) ⟨x, (hfam.hdom r hr).symm ▸ hx⟩
  exact hL.trans (by rw [hdiag, ← hR])

/-- Single-step `A^{1/2}`-norm bound for `stoneStep`:
`‖A^{1/2} (stoneStep H_fam r δ u)‖ ≤ √(c₂ / c₁) * ‖A^{1/2} u‖`. -/
theorem stoneStep_rpow_bound (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {r : ℝ} (hr : r ∈ Icc (-T) T) (δ : ℝ) (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ‖refFormHalf T₀ hT₀ hT₀_nn ⟨stoneStep H_fam r δ (u : H),
        (stoneStep_mem_form hfam hr δ u.2).1⟩‖ ≤
      Real.sqrt (c₂ / c₁) * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by
  have hc₁ := hfam.c₁_pos; have hc₂ := hfam.c₂_pos
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ hc₁, mul_comm _ c₁]
  exact ((hfam.hequiv r hr _).1.trans_eq (stoneStep_mem_form hfam hr δ u.2).2).trans
    (hfam.hequiv r hr u).2

/-- Strong continuity of `θ ↦ stoneStep H_fam r θ x`. -/
theorem continuous_stoneStep_apply (r : ℝ) (x : H) :
    Continuous (fun θ : ℝ ↦ stoneStep H_fam r θ x) := by
  by_cases h : IsSelfAdjoint (H_fam r)
  · simp_rw [stoneStep_eq h]; refine continuous_iff_continuousAt.2 fun θ₀ ↦ ?_
    exact ((H_fam r).spectralPVM h).tendsto_integral_apply_filter_of_dominated_convergence (M := 1)
      (Eventually.of_forall fun θ ↦ Eventually.of_forall fun lam ↦ by
        simp [ProjValMeasure.expISymbol_apply, Complex.norm_exp])
      (Eventually.of_forall fun lam ↦ by
        simpa [ProjValMeasure.expISymbol_apply] using (show Continuous fun θ : ℝ ↦
          Complex.exp (Complex.I * ((-θ : ℝ) : ℂ) * (lam : ℂ)) by fun_prop).tendsto θ₀) x
  · simp_rw [stoneStep_def, dite_eq_right h]; exact continuous_const

/-- Upper bound `‖q_r(u, v)‖ ≤ (c₂ + μ) * ‖A^{1/2} u‖ * ‖A^{1/2} v‖`. -/
theorem norm_formQuadForm_le (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {r : ℝ} (hr : r ∈ Icc (-T) T) (u v : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ‖formQuadForm hT₀ hT₀_nn H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr) (hfam.hdom r hr) u v‖ ≤
      (c₂ + μ) * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ * ‖refFormHalf T₀ hT₀ hT₀_nn v‖ := by
  have hS_le (z : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
      ‖shiftedSqrt H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr)
        ⟨(z : H), (hfam.hdom r hr).symm ▸ z.2⟩‖ ≤
        Real.sqrt c₂ * ‖refFormHalf T₀ hT₀ hT₀_nn z‖ :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 <| by
      rw [mul_pow, Real.sq_sqrt hfam.c₂_pos.le]; exact (hfam.hequiv r hr z).2
  have hμ := hfam.μ_nonneg; have hc₂ := hfam.c₂_pos.le
  rw [formQuadForm_apply]
  refine ((norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _)
    (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hμ]
        exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hμ))).trans <|
    (add_le_add (mul_le_mul (hS_le u) (hS_le v) (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left (mul_le_mul (norm_le_norm_rpow_half hT₀ hT₀_nn u)
        (norm_le_norm_rpow_half hT₀ hT₀_nn v) (norm_nonneg _) (norm_nonneg _)) hμ)).trans_eq <| by
      linear_combination (‖refFormHalf T₀ hT₀ hT₀_nn u‖ * ‖refFormHalf T₀ hT₀ hT₀_nn v‖) *
        Real.mul_self_sqrt hc₂

/-- Bilinear difference bound for `formQuadForm` at fixed time `r`. -/
theorem formQuadForm_sub_le (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {r : ℝ} (hr : r ∈ Icc (-T) T) (u₁ u₂ w₁ w₂ : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ‖formQuadForm hT₀ hT₀_nn H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr) (hfam.hdom r hr) u₁ w₁ -
      formQuadForm hT₀ hT₀_nn H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr) (hfam.hdom r hr) u₂ w₂‖ ≤
      (c₂ + μ) * (‖refFormHalf T₀ hT₀ hT₀_nn (u₁ - u₂)‖ * ‖refFormHalf T₀ hT₀ hT₀_nn w₁‖ +
        ‖refFormHalf T₀ hT₀ hT₀_nn u₂‖ * ‖refFormHalf T₀ hT₀ hT₀_nn (w₁ - w₂)‖) := by
  set Sq := shiftedSqrt H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr)
  have hbilin :
      formQuadForm hT₀ hT₀_nn H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr) (hfam.hdom r hr) u₁ w₁ -
        formQuadForm hT₀ hT₀_nn H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr) (hfam.hdom r hr) u₂ w₂ =
      formQuadForm hT₀ hT₀_nn H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr) (hfam.hdom r hr)
          (u₁ - u₂) w₁ +
        formQuadForm hT₀ hT₀_nn H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr) (hfam.hdom r hr)
          u₂ (w₁ - w₂) := by
    set u₁S : Sq.domain := ⟨(u₁ : H), (hfam.hdom r hr).symm ▸ u₁.2⟩
    set u₂S : Sq.domain := ⟨(u₂ : H), (hfam.hdom r hr).symm ▸ u₂.2⟩
    set w₁S : Sq.domain := ⟨(w₁ : H), (hfam.hdom r hr).symm ▸ w₁.2⟩
    set w₂S : Sq.domain := ⟨(w₂ : H), (hfam.hdom r hr).symm ▸ w₂.2⟩
    have hm1 : Sq ⟨((u₁ - u₂ : _) : H), (hfam.hdom r hr).symm ▸ (u₁ - u₂).2⟩ = Sq u₁S - Sq u₂S :=
      Sq.map_sub u₁S u₂S
    have hm2 : Sq ⟨((w₁ - w₂ : _) : H), (hfam.hdom r hr).symm ▸ (w₁ - w₂).2⟩ = Sq w₁S - Sq w₂S :=
      Sq.map_sub w₁S w₂S
    simp only [formQuadForm_apply]
    change (⟪Sq u₁S, Sq w₁S⟫_ℂ - (μ : ℂ) * ⟪(u₁ : H), (w₁ : H)⟫_ℂ) -
        (⟪Sq u₂S, Sq w₂S⟫_ℂ - (μ : ℂ) * ⟪(u₂ : H), (w₂ : H)⟫_ℂ) =
      (⟪Sq ⟨((u₁ - u₂ : _) : H), (hfam.hdom r hr).symm ▸ (u₁ - u₂).2⟩, Sq w₁S⟫_ℂ -
        (μ : ℂ) * ⟪(u₁ : H) - (u₂ : H), (w₁ : H)⟫_ℂ) +
      (⟪Sq u₂S, Sq ⟨((w₁ - w₂ : _) : H), (hfam.hdom r hr).symm ▸ (w₁ - w₂).2⟩⟫_ℂ -
        (μ : ℂ) * ⟪(u₂ : H), (w₁ : H) - (w₂ : H)⟫_ℂ)
    rw [hm1, hm2, inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right]; ring
  rw [hbilin]; refine (norm_add_le _ _).trans ?_
  linarith [norm_formQuadForm_le hfam hr (u₁ - u₂) w₁, norm_formQuadForm_le hfam hr u₂ (w₁ - w₂)]

/-- Spectral-projection approximation of any `u ∈ Q` by vectors in `D(H_fam r)` converging in both
`H` and `A^{1/2}`-norm. -/
theorem tendsto_rpow_half_spectralProj_Icc
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L) {r : ℝ} (hr : r ∈ Icc (-T) T)
    (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ∃ (u_seq : ℕ → (refFormHalf T₀ hT₀ hT₀_nn).domain),
      (∀ n, ((u_seq n : (refFormHalf T₀ hT₀ hT₀_nn).domain) : H) ∈ (H_fam r).domain) ∧
      Tendsto (fun n ↦ ((u_seq n : (refFormHalf T₀ hT₀ hT₀_nn).domain) : H)) atTop (𝓝 (u : H)) ∧
      Tendsto (fun n ↦ ‖refFormHalf T₀ hT₀ hT₀_nn (u_seq n - u)‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ shiftedSqrt H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr)
        ⟨((u_seq n : _) : H), (hfam.hdom r hr).symm ▸ (u_seq n).2⟩) atTop
        (𝓝 (shiftedSqrt H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr)
          ⟨(u : H), (hfam.hdom r hr).symm ▸ u.2⟩)) := by
  set S := (H_fam r).addBounded ((μ : ℂ) • 1)
  have hS : IsSelfAdjoint S := isSelfAdjoint_addBounded (hfam.hsa r hr)
    (isSelfAdjoint_real_smul_one μ)
  have hnn : S.IsNonnegative := hfam.hnn r hr
  set P := S.spectralPVM hS; set Sq := shiftedSqrt H_fam μ r (hfam.hsa r hr) hnn
  let u_seq : ℕ → (refFormHalf T₀ hT₀ hT₀_nn).domain := fun n ↦
    ⟨P.proj (Icc (-(n : ℝ)) n) measurableSet_Icc (u : H),
      (SetLike.ext_iff.1 (hfam.hdom r hr) _).1 <| rpow_domain_le_of_le hS hnn (p := 1) (q := 1 / 2)
        (by norm_num) (by norm_num)
        (by rw [rpow_one hS hnn]; exact spectralProj_Icc_mem_domain hS (n : ℝ) (u : H))⟩
  have hSq_lim : Tendsto (fun n ↦
      ‖Sq ⟨((u_seq n - u : _) : H), (hfam.hdom r hr).symm ▸ (u_seq n - u).2⟩‖ ^ 2) atTop (𝓝 0) := by
    have hnorm_n (n : ℕ) :
        ‖Sq ⟨((u_seq n - u : _) : H), (hfam.hdom r hr).symm ▸ (u_seq n - u).2⟩‖ ^ 2 =
          ∫ lam : ℝ, (Icc (-(n : ℝ)) n)ᶜ.indicator
            (fun lam : ℝ ↦ ((max lam 0) ^ (1 / 2 : ℝ)) ^ 2) lam ∂(P.diag (u : H)) := by
      set diffS : Sq.domain := ⟨((u - u_seq n : _) : H), (hfam.hdom r hr).symm ▸ (u - u_seq n).2⟩
      have hneg_eq : Sq ⟨((u_seq n - u : _) : H), (hfam.hdom r hr).symm ▸ (u_seq n - u).2⟩ =
          -Sq diffS := by rw [← Sq.map_neg]; congr 1; ext; simp [diffS]
      have hrp : ‖Sq diffS‖ ^ 2 =
          ∫ lam : ℝ, ((max lam 0) ^ (1 / 2 : ℝ)) ^ 2 ∂(P.diag (diffS : H)) :=
        norm_sq_rpow_apply hS hnn (1 / 2) diffS
      rw [hneg_eq, norm_neg, hrp]
      have hdiff_val : (diffS : H) =
          P.proj (Icc (-(n : ℝ)) n)ᶜ measurableSet_Icc.compl (u : H) := by
        have hc := congrArg (fun T : H →L[ℂ] H ↦ T (u : H))
          (P.proj_compl (Icc (-(n : ℝ)) n) measurableSet_Icc).symm
        rwa [_root_.sub_apply, ContinuousLinearMap.id_apply] at hc
      have hdiag_c : P.diag (diffS : H) = (P.diag (u : H)).restrict (Icc (-(n : ℝ)) n)ᶜ := by
        rw [hdiff_val]; refine Measure.ext fun C hC ↦ ?_
        rw [← P.enorm_sq_proj_apply C hC, ← mul_apply_eq_comp,
          P.proj_inter C _ hC measurableSet_Icc.compl, P.enorm_sq_proj_apply,
          Measure.restrict_apply hC]
      rw [hdiag_c, ← MeasureTheory.integral_indicator measurableSet_Icc.compl]
    simp_rw [hnorm_n]
    have hint_u : Integrable (fun lam : ℝ ↦ ((max lam 0) ^ (1 / 2 : ℝ)) ^ 2) (P.diag (u : H)) :=
      (mem_rpow_domain_iff hS hnn (1 / 2) (u : H)).1 ((hfam.hdom r hr).symm ▸ u.2)
    simpa using tendsto_integral_of_dominated_convergence (f := fun _ : ℝ ↦ (0 : ℝ))
      (bound := fun lam : ℝ ↦ ((max lam 0) ^ (1 / 2 : ℝ)) ^ 2)
      (fun n ↦ hint_u.aestronglyMeasurable.indicator measurableSet_Icc.compl) hint_u
      (fun n ↦ Eventually.of_forall fun lam ↦ by
        by_cases hlam : lam ∈ (Icc (-(n : ℝ)) n)ᶜ <;> simp [hlam, sq_nonneg])
      (Eventually.of_forall fun lam ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge |lam|
        exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
          simp [abs_le.1 (hN.trans (Nat.cast_le.2 hn))])
  refine ⟨u_seq, fun n ↦ ?_, tendsto_spectralProj_Icc hS (u : H), ?_, ?_⟩
  · have hm := spectralProj_Icc_mem_domain hS (n : ℝ) (u : H); rwa [addBounded_domain] at hm
  · have h0 : Tendsto (fun n ↦ c₁⁻¹ *
        ‖Sq ⟨((u_seq n - u : _) : H), (hfam.hdom r hr).symm ▸ (u_seq n - u).2⟩‖ ^ 2)
        atTop (𝓝 0) := by simpa using hSq_lim.const_mul c₁⁻¹
    have hsq_ref := squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ by
      rw [inv_mul_eq_div, le_div_iff₀ hfam.c₁_pos, mul_comm]
      exact (hfam.hequiv r hr (u_seq n - u)).1) h0
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_ref.sqrt
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt := hSq_lim.sqrt; rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ (Real.sqrt_sq (norm_nonneg _)).trans <|
      congrArg norm (Sq.map_sub ⟨((u_seq n : _) : H), _⟩ ⟨(u : H), _⟩)

/-- Representation of `formQuadForm` as `⟪u, H_fam r v⟫_ℂ` when `v ∈ dom(H_fam r)`. -/
theorem formQuadForm_eq_inner_of_mem_domain
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L) {r : ℝ} (hr : r ∈ Icc (-T) T)
    (u v : (refFormHalf T₀ hT₀ hT₀_nn).domain) (hv_dom : (v : H) ∈ (H_fam r).domain) :
    formQuadForm hT₀ hT₀_nn H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr) (hfam.hdom r hr) u v =
      ⟪(u : H), H_fam r ⟨(v : H), hv_dom⟩⟫_ℂ := by
  set S := (H_fam r).addBounded ((μ : ℂ) • 1)
  have hS : IsSelfAdjoint S := isSelfAdjoint_addBounded (hfam.hsa r hr)
    (isSelfAdjoint_real_smul_one μ)
  have hnn : S.IsNonnegative := hfam.hnn r hr
  have hv_S : (v : H) ∈ S.domain := (addBounded_domain (H_fam r) _) ▸ hv_dom
  set Sq := shiftedSqrt H_fam μ r (hfam.hsa r hr) hnn
  have hpol (w : S.domain) :
      ‖Sq ⟨(w : H), rpow_domain_le_of_le hS hnn (p := 1) (q := 1 / 2) (by norm_num) (by norm_num)
        (by rw [rpow_one hS hnn]; exact w.2)⟩‖ ^ 2 = (⟪(w : H), S w⟫_ℂ).re := by
    have hw1 : (w : H) ∈ (S.rpow hS hnn 1).domain := by rw [rpow_one hS hnn]; exact w.2
    have hval : S.rpow hS hnn 1 ⟨(w : H), hw1⟩ = S w :=
      (LinearPMap.ext_iff.1 (rpow_one hS hnn)).2 (hf := hw1) (hg := w.2)
    have hnh : ‖Sq ⟨(w : H), rpow_domain_le_of_le hS hnn (p := 1) (q := 1 / 2)
        (by norm_num) (by norm_num) hw1⟩‖ ^ 2 = (⟪(w : H), S.rpow hS hnn 1 ⟨(w : H), hw1⟩⟫_ℂ).re :=
      norm_sq_rpow_half_eq_re_inner hS hnn (p := 1) zero_lt_one ⟨(w : H), hw1⟩
    rwa [hval] at hnh
  have hid_core (z : S.domain) :
      ⟪Sq ⟨(z : H), rpow_domain_le_of_le hS hnn (p := 1) (q := 1 / 2)
          (by norm_num) (by norm_num) (by rw [rpow_one hS hnn]; exact z.2)⟩,
        Sq ⟨(v : H), (hfam.hdom r hr).symm ▸ v.2⟩⟫_ℂ = ⟪(z : H), S ⟨(v : H), hv_S⟩⟫_ℂ := by
    set zQ : Sq.domain := ⟨(z : H), rpow_domain_le_of_le hS hnn (p := 1) (q := 1 / 2)
      (by norm_num) (by norm_num) (by rw [rpow_one hS hnn]; exact z.2)⟩
    set vQ : Sq.domain := ⟨(v : H), (hfam.hdom r hr).symm ▸ v.2⟩
    have hpol' (c : ℂ) : (⟪Sq (c • zQ + vQ), Sq (c • zQ + vQ)⟫_ℂ).re =
        (⟪c • (z : H) + (v : H), S (c • z + ⟨(v : H), hv_S⟩)⟫_ℂ).re := by
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]; exact hpol (c • z + ⟨(v : H), hv_S⟩)
    have hsymS : ⟪(v : H), S z⟫_ℂ = ⟪S ⟨(v : H), hv_S⟩, (z : H)⟫_ℂ :=
      (hS.isFormalAdjoint ⟨(v : H), hv_S⟩ z).symm
    have h1 := hpol' 1; have hm1 := hpol' (-1)
    have hI := hpol' Complex.I; have hmI := hpol' (-Complex.I)
    simp only [one_smul, neg_smul, LinearPMap.map_add, LinearPMap.map_neg, LinearPMap.map_smul,
      inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, inner_smul_left,
      inner_smul_right, hsymS, Complex.conj_I, neg_mul, Complex.add_re, Complex.neg_re,
      Complex.I_mul_re, Complex.add_im, Complex.neg_im, Complex.I_mul_im] at h1 hm1 hI hmI
    have hsym1 := inner_conj_symm (𝕜 := ℂ) (Sq vQ) (Sq zQ)
    have hsym2 := inner_conj_symm (𝕜 := ℂ) (S ⟨(v : H), hv_S⟩) (z : H)
    apply Complex.ext
    · have hr1 := congrArg Complex.re hsym1; have hr2 := congrArg Complex.re hsym2
      simp only [Complex.conj_re] at hr1 hr2; linarith
    · have hi1 := congrArg Complex.im hsym1; have hi2 := congrArg Complex.im hsym2
      simp only [Complex.conj_im] at hi1 hi2; linarith
  obtain ⟨u_seq, hu_dom, hu_H, _, hu_Sq⟩ := tendsto_rpow_half_spectralProj_Icc hfam hr u
  have hinner_eq : ⟪Sq ⟨(u : H), (hfam.hdom r hr).symm ▸ u.2⟩,
      Sq ⟨(v : H), (hfam.hdom r hr).symm ▸ v.2⟩⟫_ℂ = ⟪(u : H), S ⟨(v : H), hv_S⟩⟫_ℂ :=
    tendsto_nhds_unique (Tendsto.inner hu_Sq tendsto_const_nhds)
      ((Tendsto.inner hu_H tendsto_const_nhds).congr fun n ↦
        (hid_core ⟨((u_seq n : _) : H), (addBounded_domain (H_fam r) _) ▸ hu_dom n⟩).symm)
  have hS_app : S ⟨(v : H), hv_S⟩ = H_fam r ⟨(v : H), hv_dom⟩ + (μ : ℂ) • (v : H) := by
    simp [S, addBounded_apply]
  rw [formQuadForm_apply, hinner_eq, hS_app, inner_add_right, inner_smul_right,
    add_sub_cancel_right]

/-- Hermitian symmetry of `formQuadForm`: `star (q_r(u, v)) = q_r(v, u)`. -/
theorem formQuadForm_symm (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {r : ℝ} (hr : r ∈ Icc (-T) T) (u v : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    star (formQuadForm hT₀ hT₀_nn H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr) (hfam.hdom r hr) u v) =
      formQuadForm hT₀ hT₀_nn H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr) (hfam.hdom r hr) v u := by
  simp only [formQuadForm_apply, star_sub, star_mul', RCLike.star_def, Complex.conj_ofReal,
    inner_conj_symm]

/-- Strong Stone differentiation of `τ ↦ stoneStep H_fam r τ w` for `w ∈ dom(H_fam r)`. -/
theorem hasDerivAt_stoneStep_of_mem_domain {r : ℝ} (h : IsSelfAdjoint (H_fam r))
    {w : H} (hw : w ∈ (H_fam r).domain) (θ : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ stoneStep H_fam r τ w)
      ((-Complex.I) • stoneStep H_fam r θ (H_fam r ⟨w, hw⟩)) θ ∧
      ∃ hwθ : stoneStep H_fam r θ w ∈ (H_fam r).domain,
        H_fam r ⟨stoneStep H_fam r θ w, hwθ⟩ = stoneStep H_fam r θ (H_fam r ⟨w, hw⟩) := by
  set U := ProjValMeasure.pvmUnitaryGroup ((H_fam r).realSpectralPVM h)
  have hU : U.IsUnitary := ProjValMeasure.isUnitary_pvmUnitaryGroup _
  have hs := stoneGenerator_pvmUnitaryGroup_realSpectralPVM h
  have hval_gen (z : H) (hz : z ∈ (H_fam r).domain) :
      ∃ hzU : z ∈ U.domain,
        U.generator ⟨z, by rw [U.generator_domain]; exact hzU⟩ = Complex.I • H_fam r ⟨z, hz⟩ := by
    have hzS : z ∈ (U.stoneGenerator hU).domain := by rw [hs]; exact hz
    refine ⟨(U.mem_complexDomain_iff hU z).1 (U.stoneGenerator_domain hU ▸ hzS), ?_⟩
    have h1 := (LinearPMap.ext_iff.1 hs).2 (hf := hzS) (hg := hz)
    rw [U.stoneGenerator_apply hU ⟨z, hzS⟩, U.complexGenerator_apply hU] at h1
    have h2 := congrArg (Complex.I • ·) h1
    rwa [smul_smul, show Complex.I * (-Complex.I) = (1 : ℂ) by simp, one_smul] at h2
  obtain ⟨hwU, hgw⟩ := hval_gen w hw
  have hdU := U.hasDerivAt ⟨w, hwU⟩ (-θ); rw [hgw, hU.map_smul] at hdU
  have heqU (τ : ℝ) (y : H) : U (-τ) y = stoneStep H_fam r τ y := by
    rw [stoneStep_def, dite_eq_left h, ProjValMeasure.pvmUnitaryGroup_apply]
  have hd_step : HasDerivAt (fun τ : ℝ ↦ stoneStep H_fam r τ w)
      ((-Complex.I) • stoneStep H_fam r θ (H_fam r ⟨w, hw⟩)) θ := by
    simp_rw [← heqU]
    exact (HasDerivAt.scomp (𝕜 := ℝ) θ hdU (hasDerivAt_neg θ)).congr_deriv (by simp)
  have hmemU := U.map_mem_domain ⟨w, hwU⟩ (-θ)
  have hwθ : stoneStep H_fam r θ w ∈ (H_fam r).domain := by
    rw [← heqU, ← hs, U.stoneGenerator_domain hU]; exact (U.mem_complexDomain_iff hU _).2 hmemU
  obtain ⟨hθU, hgwθ⟩ := hval_gen (stoneStep H_fam r θ w) hwθ
  refine ⟨hd_step, hwθ, ?_⟩
  have hgm := U.generator_map ⟨w, hwU⟩ (-θ); rw [hgw, hU.map_smul] at hgm
  have hsub_eq : (⟨U (-θ) w, U.generator_domain ▸ hmemU⟩ : U.generator.domain) =
      ⟨stoneStep H_fam r θ w, by rw [U.generator_domain]; exact hθU⟩ := Subtype.ext (heqU θ w)
  have hcomb : Complex.I • H_fam r ⟨stoneStep H_fam r θ w, hwθ⟩ =
      Complex.I • stoneStep H_fam r θ (H_fam r ⟨w, hw⟩) := by
    rw [← hgwθ, ← hsub_eq, hgm, heqU θ]
  exact smul_right_injective H Complex.I_ne_zero hcomb

/-- **Master one-step Duhamel identity** comparing two single Stone steps `stoneStep H₂ r₂ δ` and
`stoneStep H₁ r₁ δ` on the shared form domain `Q = dom(A^{1/2})`. -/
theorem stoneStep_duhamel_inner {H₁ H₂ : ℝ → H →ₗ.[ℂ] H} {μ₁ c₁₁ c₂₁ L₁ μ₂ c₁₂ c₂₂ L₂ : ℝ}
    (hf₁ : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H₁ T μ₁ c₁₁ c₂₁ L₁)
    (hf₂ : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H₂ T μ₂ c₁₂ c₂₂ L₂)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Icc (-T) T) (hr₂ : r₂ ∈ Icc (-T) T) (δ : ℝ)
    (v w : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ⟪(v : H), (stoneStep H₂ r₂ δ - stoneStep H₁ r₁ δ) (w : H)⟫_ℂ =
      -Complex.I * ∫ θ in (0 : ℝ)..δ,
        (formQuadForm hT₀ hT₀_nn H₂ μ₂ r₂ (hf₂.hsa r₂ hr₂) (hf₂.hnn r₂ hr₂) (hf₂.hdom r₂ hr₂)
            ⟨stoneStep H₁ r₁ (-(δ - θ)) (v : H), (stoneStep_mem_form hf₁ hr₁ (-(δ - θ)) v.2).1⟩
            ⟨stoneStep H₂ r₂ θ (w : H), (stoneStep_mem_form hf₂ hr₂ θ w.2).1⟩ -
          formQuadForm hT₀ hT₀_nn H₁ μ₁ r₁ (hf₁.hsa r₁ hr₁) (hf₁.hnn r₁ hr₁) (hf₁.hdom r₁ hr₁)
            ⟨stoneStep H₁ r₁ (-(δ - θ)) (v : H), (stoneStep_mem_form hf₁ hr₁ (-(δ - θ)) v.2).1⟩
            ⟨stoneStep H₂ r₂ θ (w : H), (stoneStep_mem_form hf₂ hr₂ θ w.2).1⟩) := by
  let diffQ : (refFormHalf T₀ hT₀ hT₀_nn).domain → (refFormHalf T₀ hT₀ hT₀_nn).domain → ℝ → ℂ :=
    fun v₀ w₀ θ ↦
      formQuadForm hT₀ hT₀_nn H₂ μ₂ r₂ (hf₂.hsa r₂ hr₂) (hf₂.hnn r₂ hr₂) (hf₂.hdom r₂ hr₂)
          ⟨stoneStep H₁ r₁ (-(δ - θ)) (v₀ : H), (stoneStep_mem_form hf₁ hr₁ _ v₀.2).1⟩
          ⟨stoneStep H₂ r₂ θ (w₀ : H), (stoneStep_mem_form hf₂ hr₂ θ w₀.2).1⟩ -
        formQuadForm hT₀ hT₀_nn H₁ μ₁ r₁ (hf₁.hsa r₁ hr₁) (hf₁.hnn r₁ hr₁) (hf₁.hdom r₁ hr₁)
          ⟨stoneStep H₁ r₁ (-(δ - θ)) (v₀ : H), (stoneStep_mem_form hf₁ hr₁ _ v₀.2).1⟩
          ⟨stoneStep H₂ r₂ θ (w₀ : H), (stoneStep_mem_form hf₂ hr₂ θ w₀.2).1⟩
  have hcore_eq (v₀ w₀ : (refFormHalf T₀ hT₀ hT₀_nn).domain)
      (hv₀ : (v₀ : H) ∈ (H₁ r₁).domain) (hw₀ : (w₀ : H) ∈ (H₂ r₂).domain) (θ : ℝ) :
      diffQ v₀ w₀ θ =
        ⟪stoneStep H₁ r₁ (-(δ - θ)) (v₀ : H), stoneStep H₂ r₂ θ (H₂ r₂ ⟨(w₀ : H), hw₀⟩)⟫_ℂ -
          ⟪stoneStep H₁ r₁ (-(δ - θ)) (H₁ r₁ ⟨(v₀ : H), hv₀⟩), stoneStep H₂ r₂ θ (w₀ : H)⟫_ℂ := by
    obtain ⟨_, hvθ, hvθ_eq⟩ := hasDerivAt_stoneStep_of_mem_domain (hf₁.hsa r₁ hr₁) hv₀ (-(δ - θ))
    obtain ⟨_, hwθ, hwθ_eq⟩ := hasDerivAt_stoneStep_of_mem_domain (hf₂.hsa r₂ hr₂) hw₀ θ
    dsimp only [diffQ]
    rw [formQuadForm_eq_inner_of_mem_domain hf₂ hr₂ _ _ hwθ, ← formQuadForm_symm hf₁ hr₁,
      formQuadForm_eq_inner_of_mem_domain hf₁ hr₁ _ _ hvθ, RCLike.star_def, inner_conj_symm,
      hwθ_eq, hvθ_eq]
  have hcore_cont (v₀ w₀ : (refFormHalf T₀ hT₀ hT₀_nn).domain)
      (hv₀ : (v₀ : H) ∈ (H₁ r₁).domain) (hw₀ : (w₀ : H) ∈ (H₂ r₂).domain) :
      Continuous (diffQ v₀ w₀) :=
    ((((continuous_stoneStep_apply r₁ _).comp (by fun_prop)).inner
      (continuous_stoneStep_apply r₂ _)).sub
      (((continuous_stoneStep_apply r₁ _).comp (by fun_prop)).inner
        (continuous_stoneStep_apply r₂ _))).congr fun θ ↦ (hcore_eq v₀ w₀ hv₀ hw₀ θ).symm
  have hcore (v₀ w₀ : (refFormHalf T₀ hT₀ hT₀_nn).domain)
      (hv₀ : (v₀ : H) ∈ (H₁ r₁).domain) (hw₀ : (w₀ : H) ∈ (H₂ r₂).domain) :
      ⟪(v₀ : H), (stoneStep H₂ r₂ δ - stoneStep H₁ r₁ δ) (w₀ : H)⟫_ℂ =
        -Complex.I * ∫ θ in (0 : ℝ)..δ, diffQ v₀ w₀ θ := by
    let g : ℝ → ℂ := fun θ ↦ ⟪stoneStep H₁ r₁ (-(δ - θ)) (v₀ : H), stoneStep H₂ r₂ θ (w₀ : H)⟫_ℂ
    have hderiv (θ : ℝ) : HasDerivAt g ((-Complex.I) * diffQ v₀ w₀ θ) θ := by
      obtain ⟨hd1, _⟩ := hasDerivAt_stoneStep_of_mem_domain (hf₁.hsa r₁ hr₁) hv₀ (-(δ - θ))
      obtain ⟨hd2, _⟩ := hasDerivAt_stoneStep_of_mem_domain (hf₂.hsa r₂ hr₂) hw₀ θ
      have hlin : HasDerivAt (fun τ : ℝ ↦ -(δ - τ)) 1 θ :=
        (((hasDerivAt_const θ δ).sub (hasDerivAt_id θ)).neg).congr_deriv (by norm_num)
      have hd1' : HasDerivAt (fun τ ↦ stoneStep H₁ r₁ (-(δ - τ)) (v₀ : H))
          ((-Complex.I) • stoneStep H₁ r₁ (-(δ - θ)) (H₁ r₁ ⟨(v₀ : H), hv₀⟩)) θ := by
        simpa only [Function.comp_def, one_smul] using HasDerivAt.scomp (𝕜 := ℝ) θ hd1 hlin
      refine (hd1'.inner ℂ hd2).congr_deriv ?_
      rw [hcore_eq v₀ w₀ hv₀ hw₀ θ, inner_smul_left, inner_smul_right,
        show (starRingEnd ℂ) (-Complex.I) = Complex.I by simp]; ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
      ((continuous_const.mul (hcore_cont v₀ w₀ hv₀ hw₀)).intervalIntegrable 0 δ)
    have hg0 : g 0 = ⟪(v₀ : H), stoneStep H₁ r₁ δ (w₀ : H)⟫_ℂ := by
      change ⟪stoneStep H₁ r₁ (-(δ - 0)) (v₀ : H), stoneStep H₂ r₂ 0 (w₀ : H)⟫_ℂ = _
      rw [sub_zero, stoneStep_zero, one_apply_eq_self, ← stoneStep_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
    rw [_root_.sub_apply, inner_sub_right,
      show ⟪(v₀ : H), stoneStep H₂ r₂ δ (w₀ : H)⟫_ℂ = g δ by simp [g, stoneStep_zero],
      ← hg0, ← hint, intervalIntegral.integral_const_mul]
  obtain ⟨v_seq, hv_dom, hv_H, hv_Q, _⟩ := tendsto_rpow_half_spectralProj_Icc hf₁ hr₁ v
  obtain ⟨w_seq, hw_dom, hw_H, hw_Q, _⟩ := tendsto_rpow_half_spectralProj_Icc hf₂ hr₂ w
  have hLHS : Tendsto (fun n : ℕ ↦
      ⟪((v_seq n : _) : H), (stoneStep H₂ r₂ δ - stoneStep H₁ r₁ δ) ((w_seq n : _) : H)⟫_ℂ)
      atTop (𝓝 ⟪(v : H), (stoneStep H₂ r₂ δ - stoneStep H₁ r₁ δ) (w : H)⟫_ℂ) :=
    hv_H.inner (((stoneStep H₂ r₂ δ - stoneStep H₁ r₁ δ).continuous.tendsto _).comp hw_H)
  set K₀ : ℝ := (c₂₂ + μ₂ + (c₂₁ + μ₁)) * Real.sqrt (c₂₁ / c₁₁) * Real.sqrt (c₂₂ / c₁₂)
  have hdiff_unif (n : ℕ) (θ : ℝ) : ‖diffQ (v_seq n) (w_seq n) θ - diffQ v w θ‖ ≤
      K₀ * (‖refFormHalf T₀ hT₀ hT₀_nn (v_seq n - v)‖ * ‖refFormHalf T₀ hT₀ hT₀_nn (w_seq n)‖ +
        ‖refFormHalf T₀ hT₀ hT₀_nn v‖ * ‖refFormHalf T₀ hT₀ hT₀_nn (w_seq n - w)‖) := by
    set vnθ : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
      ⟨stoneStep H₁ r₁ (-(δ - θ)) ((v_seq n : _) : H), (stoneStep_mem_form hf₁ hr₁ _ (v_seq n).2).1⟩
    set vθ : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
      ⟨stoneStep H₁ r₁ (-(δ - θ)) (v : H), (stoneStep_mem_form hf₁ hr₁ _ v.2).1⟩
    set wnθ : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
      ⟨stoneStep H₂ r₂ θ ((w_seq n : _) : H), (stoneStep_mem_form hf₂ hr₂ θ (w_seq n).2).1⟩
    set wθ : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
      ⟨stoneStep H₂ r₂ θ (w : H), (stoneStep_mem_form hf₂ hr₂ θ w.2).1⟩
    have hv_sub_eq : vnθ - vθ = ⟨stoneStep H₁ r₁ (-(δ - θ)) ((v_seq n - v : _) : H),
        (stoneStep_mem_form hf₁ hr₁ _ (v_seq n - v).2).1⟩ := by ext; simp [vnθ, vθ]
    have hw_sub_eq : wnθ - wθ = ⟨stoneStep H₂ r₂ θ ((w_seq n - w : _) : H),
        (stoneStep_mem_form hf₂ hr₂ θ (w_seq n - w).2).1⟩ := by ext; simp [wnθ, wθ]
    have hb_v1 := stoneStep_rpow_bound hf₁ hr₁ (-(δ - θ)) (v_seq n - v)
    have hb_v2 := stoneStep_rpow_bound hf₁ hr₁ (-(δ - θ)) v
    have hb_w1 := stoneStep_rpow_bound hf₂ hr₂ θ (w_seq n)
    have hb_w2 := stoneStep_rpow_bound hf₂ hr₂ θ (w_seq n - w)
    rw [← hv_sub_eq] at hb_v1; rw [← hw_sub_eq] at hb_w2
    have hc₁₁ := hf₁.c₁_pos; have hc₂₁ := hf₁.c₂_pos; have hμ₁ := hf₁.μ_nonneg
    have hc₁₂ := hf₂.c₁_pos; have hc₂₂ := hf₂.c₂_pos; have hμ₂ := hf₂.μ_nonneg
    have htri : ‖diffQ (v_seq n) (w_seq n) θ - diffQ v w θ‖ ≤ (c₂₂ + μ₂ + (c₂₁ + μ₁)) *
        (‖refFormHalf T₀ hT₀ hT₀_nn (vnθ - vθ)‖ * ‖refFormHalf T₀ hT₀ hT₀_nn wnθ‖ +
          ‖refFormHalf T₀ hT₀ hT₀_nn vθ‖ * ‖refFormHalf T₀ hT₀ hT₀_nn (wnθ - wθ)‖) := by
      let Q₂ := formQuadForm hT₀ hT₀_nn H₂ μ₂ r₂ (hf₂.hsa r₂ hr₂) (hf₂.hnn r₂ hr₂) (hf₂.hdom r₂ hr₂)
      let Q₁ := formQuadForm hT₀ hT₀_nn H₁ μ₁ r₁ (hf₁.hsa r₁ hr₁) (hf₁.hnn r₁ hr₁) (hf₁.hdom r₁ hr₁)
      change ‖(Q₂ vnθ wnθ - Q₁ vnθ wnθ) - (Q₂ vθ wθ - Q₁ vθ wθ)‖ ≤ _
      rw [show (Q₂ vnθ wnθ - Q₁ vnθ wnθ) - (Q₂ vθ wθ - Q₁ vθ wθ) =
          (Q₂ vnθ wnθ - Q₂ vθ wθ) - (Q₁ vnθ wnθ - Q₁ vθ wθ) by ring]
      linarith [norm_sub_le (Q₂ vnθ wnθ - Q₂ vθ wθ) (Q₁ vnθ wnθ - Q₁ vθ wθ),
        formQuadForm_sub_le hf₂ hr₂ vnθ vθ wnθ wθ, formQuadForm_sub_le hf₁ hr₁ vnθ vθ wnθ wθ]
    have hp1 : ‖refFormHalf T₀ hT₀ hT₀_nn (vnθ - vθ)‖ * ‖refFormHalf T₀ hT₀ hT₀_nn wnθ‖ ≤
        Real.sqrt (c₂₁ / c₁₁) * Real.sqrt (c₂₂ / c₁₂) *
          (‖refFormHalf T₀ hT₀ hT₀_nn (v_seq n - v)‖ * ‖refFormHalf T₀ hT₀ hT₀_nn (w_seq n)‖) :=
      (mul_le_mul hb_v1 hb_w1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hp2 : ‖refFormHalf T₀ hT₀ hT₀_nn vθ‖ * ‖refFormHalf T₀ hT₀ hT₀_nn (wnθ - wθ)‖ ≤
        Real.sqrt (c₂₁ / c₁₁) * Real.sqrt (c₂₂ / c₁₂) *
          (‖refFormHalf T₀ hT₀ hT₀_nn v‖ * ‖refFormHalf T₀ hT₀ hT₀_nn (w_seq n - w)‖) :=
      (mul_le_mul hb_v2 hb_w2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact htri.trans ((mul_le_mul_of_nonneg_left (add_le_add hp1 hp2)
      (by positivity)).trans_eq (by simp only [K₀]; ring))
  have hw_norm_lim : Tendsto (fun n ↦ ‖refFormHalf T₀ hT₀ hT₀_nn (w_seq n)‖) atTop
      (𝓝 ‖refFormHalf T₀ hT₀ hT₀_nn w‖) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [Real.norm_eq_abs]; exact (abs_norm_sub_norm_le _ _).trans_eq
        (congrArg norm ((refFormHalf T₀ hT₀ hT₀_nn).map_sub (w_seq n) w).symm)) hw_Q
  have herr_lim : Tendsto (fun n ↦ K₀ *
      (‖refFormHalf T₀ hT₀ hT₀_nn (v_seq n - v)‖ * ‖refFormHalf T₀ hT₀ hT₀_nn (w_seq n)‖ +
        ‖refFormHalf T₀ hT₀ hT₀_nn v‖ * ‖refFormHalf T₀ hT₀ hT₀_nn (w_seq n - w)‖))
      atTop (𝓝 0) := by
    simpa using ((hv_Q.mul hw_norm_lim).add (hw_Q.const_mul _)).const_mul K₀
  have hunif : TendstoUniformly (fun n ↦ diffQ (v_seq n) (w_seq n)) (diffQ v w) atTop :=
    Metric.tendstoUniformly_iff.2 fun ε hε ↦ by
      filter_upwards [(tendsto_order.1 herr_lim).2 ε hε] with n hn θ
      rw [dist_eq_norm, norm_sub_rev]; exact (hdiff_unif n θ).trans_lt hn
  have hF_lim_cont : Continuous (diffQ v w) :=
    hunif.continuous (Eventually.of_forall fun n ↦ hcore_cont _ _ (hv_dom n) (hw_dom n)).frequently
  have hRHS : Tendsto (fun n ↦ -Complex.I * ∫ θ in (0 : ℝ)..δ, diffQ (v_seq n) (w_seq n) θ) atTop
      (𝓝 (-Complex.I * ∫ θ in (0 : ℝ)..δ, diffQ v w θ)) := by
    refine Tendsto.const_mul (-Complex.I) (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using herr_lim.mul_const |δ|)
    rw [← intervalIntegral.integral_sub
      ((hcore_cont _ _ (hv_dom n) (hw_dom n)).intervalIntegrable 0 δ)
      (hF_lim_cont.intervalIntegrable 0 δ)]
    exact (norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := δ)
      fun θ _ ↦ hdiff_unif n θ).trans_eq (by rw [sub_zero, mul_comm])
  exact tendsto_nhds_unique hLHS (hRHS.congr fun n ↦
    (hcore (v_seq n) (w_seq n) (hv_dom n) (hw_dom n)).symm)

/-- Riesz bound for `‖R_A y‖` from dual inner-product bounds `‖⟪R_A z, y⟫_ℂ‖ ≤ C * ‖z‖`. -/
theorem norm_refInvSqrt_le_of_inner (hT₀ : IsSelfAdjoint T₀) {y : H} {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ z : H, ‖⟪refInvSqrt T₀ hT₀ z, y⟫_ℂ‖ ≤ C * ‖z‖) : ‖refInvSqrt T₀ hT₀ y‖ ≤ C := by
  set w := refInvSqrt T₀ hT₀ y
  by_cases hw : w = 0
  · rw [hw, norm_zero]; exact hC
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hsym := (isSelfAdjoint_refInvSqrt hT₀).isSymmetric w y
    change ⟪refInvSqrt T₀ hT₀ w, y⟫_ℂ = ⟪w, w⟫_ℂ at hsym
    have hww : ‖w‖ ^ 2 ≤ C * ‖w‖ := by
      have h1 := hbd w; rw [hsym, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at h1; exact h1
    exact le_of_mul_le_mul_right (by simpa [sq] using hww) hw_pos

/-- Integrated form identity for `⟪v, (stoneStep H_fam r δ - 1) w⟫_ℂ` on `Q`. -/
theorem stoneStep_sub_one_inner (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {r : ℝ} (hr : r ∈ Icc (-T) T) (δ : ℝ) (v w : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    (⟪(v : H), (stoneStep H_fam r δ - 1) (w : H)⟫_ℂ =
      -Complex.I * ∫ θ in (0 : ℝ)..δ,
        formQuadForm hT₀ hT₀_nn H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr) (hfam.hdom r hr)
          v ⟨stoneStep H_fam r θ (w : H), (stoneStep_mem_form hfam hr θ w.2).1⟩) ∧
    Continuous (fun θ : ℝ ↦
      formQuadForm hT₀ hT₀_nn H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr) (hfam.hdom r hr)
        v ⟨stoneStep H_fam r θ (w : H), (stoneStep_mem_form hfam hr θ w.2).1⟩) := by
  let F : (refFormHalf T₀ hT₀ hT₀_nn).domain → ℝ → ℂ := fun w₀ θ ↦
    formQuadForm hT₀ hT₀_nn H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr) (hfam.hdom r hr)
      v ⟨stoneStep H_fam r θ (w₀ : H), (stoneStep_mem_form hfam hr θ w₀.2).1⟩
  have hcore_eq (w₀ : (refFormHalf T₀ hT₀ hT₀_nn).domain) (hw₀ : (w₀ : H) ∈ (H_fam r).domain)
      (θ : ℝ) : F w₀ θ = ⟪(v : H), stoneStep H_fam r θ (H_fam r ⟨(w₀ : H), hw₀⟩)⟫_ℂ := by
    obtain ⟨_, hwθ, hwθ_eq⟩ := hasDerivAt_stoneStep_of_mem_domain (hfam.hsa r hr) hw₀ θ
    exact (formQuadForm_eq_inner_of_mem_domain hfam hr v _ hwθ).trans (by rw [hwθ_eq])
  have hcore_cont (w₀ : (refFormHalf T₀ hT₀ hT₀_nn).domain) (hw₀ : (w₀ : H) ∈ (H_fam r).domain) :
      Continuous (F w₀) :=
    (continuous_const.inner (continuous_stoneStep_apply r _)).congr fun θ ↦ (hcore_eq w₀ hw₀ θ).symm
  have hcore (w₀ : (refFormHalf T₀ hT₀ hT₀_nn).domain) (hw₀ : (w₀ : H) ∈ (H_fam r).domain) :
      ⟪(v : H), (stoneStep H_fam r δ - 1) (w₀ : H)⟫_ℂ = -Complex.I * ∫ θ in (0 : ℝ)..δ, F w₀ θ := by
    have hd (θ : ℝ) : HasDerivAt (fun τ ↦ ⟪(v : H), stoneStep H_fam r τ (w₀ : H)⟫_ℂ)
        (-Complex.I * F w₀ θ) θ :=
      ((hasDerivAt_const θ (v : H)).inner ℂ
        (hasDerivAt_stoneStep_of_mem_domain (hfam.hsa r hr) hw₀ θ).1).congr_deriv
          (by rw [hcore_eq w₀ hw₀ θ, inner_zero_left, add_zero, inner_smul_right])
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ)
      ((continuous_const.mul (hcore_cont w₀ hw₀)).intervalIntegrable 0 δ)
    rw [_root_.sub_apply, one_apply_eq_self, inner_sub_right,
      show ⟪(v : H), (w₀ : H)⟫_ℂ = ⟪(v : H), stoneStep H_fam r 0 (w₀ : H)⟫_ℂ by simp,
      ← hint, intervalIntegral.integral_const_mul]
  obtain ⟨w_seq, hw_dom, hw_H, hw_Q, _⟩ := tendsto_rpow_half_spectralProj_Icc hfam hr w
  have hdiff (n : ℕ) (θ : ℝ) : ‖F (w_seq n) θ - F w θ‖ ≤ (c₂ + μ) * Real.sqrt (c₂ / c₁) *
      ‖refFormHalf T₀ hT₀ hT₀_nn v‖ * ‖refFormHalf T₀ hT₀ hT₀_nn (w_seq n - w)‖ := by
    set wnθ : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
      ⟨stoneStep H_fam r θ ((w_seq n : _) : H), (stoneStep_mem_form hfam hr θ (w_seq n).2).1⟩
    set wθ : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
      ⟨stoneStep H_fam r θ (w : H), (stoneStep_mem_form hfam hr θ w.2).1⟩
    have hb := formQuadForm_sub_le hfam hr v v wnθ wθ
    have hw_sub := stoneStep_rpow_bound hfam hr θ (w_seq n - w)
    have hsub_eq : wnθ - wθ = ⟨stoneStep H_fam r θ ((w_seq n - w : _) : H),
        (stoneStep_mem_form hfam hr θ (w_seq n - w).2).1⟩ := by ext; simp [wnθ, wθ]
    rw [← hsub_eq] at hw_sub
    have hc₂ := hfam.c₂_pos; have hμ := hfam.μ_nonneg
    rw [sub_self, LinearPMap.map_zero, norm_zero, zero_mul, zero_add] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_sub (norm_nonneg _))
      (by positivity)).trans_eq (by ring))
  have herr : Tendsto (fun n ↦ (c₂ + μ) * Real.sqrt (c₂ / c₁) *
      ‖refFormHalf T₀ hT₀ hT₀_nn v‖ * ‖refFormHalf T₀ hT₀ hT₀_nn (w_seq n - w)‖) atTop (𝓝 0) := by
    simpa using hw_Q.const_mul _
  have hunif : TendstoUniformly (fun n ↦ F (w_seq n)) (F w) atTop :=
    Metric.tendstoUniformly_iff.2 fun ε hε ↦ by
      filter_upwards [(tendsto_order.1 herr).2 ε hε] with n hn θ
      rw [dist_eq_norm, norm_sub_rev]; exact (hdiff n θ).trans_lt hn
  have hFw_cont : Continuous (F w) :=
    hunif.continuous (Eventually.of_forall fun n ↦ hcore_cont _ (hw_dom n)).frequently
  refine ⟨tendsto_nhds_unique
    (tendsto_const_nhds.inner (((stoneStep H_fam r δ - 1).continuous.tendsto _).comp hw_H))
    ((Tendsto.const_mul (-Complex.I) (tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using herr.mul_const |δ|))).congr fun n ↦ (hcore (w_seq n) (hw_dom n)).symm),
    hFw_cont⟩
  rw [← intervalIntegral.integral_sub ((hcore_cont _ (hw_dom n)).intervalIntegrable 0 δ)
    (hFw_cont.intervalIntegrable 0 δ)]
  exact (norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := δ)
    fun θ _ ↦ hdiff n θ).trans_eq (by rw [sub_zero, mul_comm])

/-- Derivative at `0` of `h ↦ ⟪v, stoneStep H_fam r h w⟫_ℂ` on `Q`. -/
theorem hasDerivAt_inner_stoneStep_zero
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L) {r : ℝ} (hr : r ∈ Icc (-T) T)
    (v w : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    HasDerivAt (fun h : ℝ ↦ ⟪(v : H), stoneStep H_fam r h (w : H)⟫_ℂ)
      (-Complex.I * formQuadForm hT₀ hT₀_nn H_fam μ r (hfam.hsa r hr) (hfam.hnn r hr)
        (hfam.hdom r hr) v w) 0 := by
  let g : ℝ → ℂ := fun θ ↦ -Complex.I * formQuadForm hT₀ hT₀_nn H_fam μ r
    (hfam.hsa r hr) (hfam.hnn r hr) (hfam.hdom r hr) v
    ⟨stoneStep H_fam r θ (w : H), (stoneStep_mem_form hfam hr θ w.2).1⟩
  have hg_cont : Continuous g := continuous_const.mul (stoneStep_sub_one_inner hfam hr 0 v w).2
  have hg0 : g 0 = -Complex.I * formQuadForm hT₀ hT₀_nn H_fam μ r
      (hfam.hsa r hr) (hfam.hnn r hr) (hfam.hdom r hr) v w := by
    dsimp only [g]; congr 2; ext; simp
  have hd := (intervalIntegral.integral_hasStrictDerivAt_right
    (hg_cont.intervalIntegrable 0 0) (hg_cont.stronglyMeasurableAtFilter _ _)
    hg_cont.continuousAt).hasDerivAt
  rw [hg0] at hd
  have heq : (fun h : ℝ ↦ ⟪(v : H), stoneStep H_fam r h (w : H)⟫_ℂ) =
      fun h : ℝ ↦ ⟪(v : H), (w : H)⟫_ℂ + ∫ θ in (0 : ℝ)..h, g θ := by
    ext h; have hs := (stoneStep_sub_one_inner hfam hr h v w).1
    rwa [_root_.sub_apply, one_apply_eq_self, inner_sub_right, sub_eq_iff_eq_add',
      ← intervalIntegral.integral_const_mul] at hs
  rw [heq]; exact ((hasDerivAt_const 0 ⟪(v : H), (w : H)⟫_ℂ).add hd).congr_deriv (zero_add _)

end FormHelpers

end FormEstimate

end LinearPMap

end
