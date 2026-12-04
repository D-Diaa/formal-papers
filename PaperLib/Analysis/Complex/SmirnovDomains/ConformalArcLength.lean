/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SmirnovDomains.Class

import PaperLib.Analysis.Complex.SmirnovDomains.ConformalBoundaryAC
import PaperLib.Analysis.Complex.SmirnovDomains.HardyOneBoundary
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
import TauCeti.Topology.MetricSpace.Arclength.Basic

/-!
# Arc-Length Reparametrization and Luzin Property (N) for Conformal Maps

This module establishes (under standard Lean axioms) the arc-length measure pushforward,
Luzin Property (N) and $(N^{-1})$, Bochner integral change-of-variables, contour integral
reparametrization, and $L^\infty$ invariance for Carathéodory–Riemann conformal Jordan
parametrizations $\varphi : \overline{\mathbb{D}} \to \overline{\Omega}$ of rectifiable Jordan
domains $\Omega$:

- `PaperLib.SmirnovDomains.conformalBoundary_image_eq` and
  `PaperLib.SmirnovDomains.isRectifiableJordanCurve_conformalBoundary`: $\theta \mapsto
  \varphi(e^{i\theta})$
  is a rectifiable Jordan curve on $[0, 2\pi]$ with trace $\gamma([a, b])$.
- `PaperLib.SmirnovDomains.arcLengthMeasure_eq_map_conformalBoundary`: `arcLengthMeasure γ a b` is
  the
  pushforward under $\theta \mapsto \varphi(e^{i\theta})$ of Lebesgue measure on $[0, 2\pi]$
  weighted by $\|(\varphi')^*(e^{i\theta})\|$.
- `PaperLib.SmirnovDomains.ae_arcLengthMeasure_iff_ae_circle`: Luzin Property (N) and $(N^{-1})$
  a.e. equivalence.
- `PaperLib.SmirnovDomains.aestronglyMeasurable_arcLengthMeasure_iff_circle`: boundary a.e. strong
  measurability.
- `PaperLib.SmirnovDomains.integrable_arcLengthMeasure_iff_circle` and
  `PaperLib.SmirnovDomains.integral_arcLengthMeasure_eq_circle`: Bochner integrability and integral
  pushforward
  formula.
- `PaperLib.SmirnovDomains.contourIntegrable_iff_and_contourIntegral_eq_conformalBoundary`: contour
  integral
  reparametrization along $\theta \mapsto \varphi(e^{i\theta})$.
- `PaperLib.SmirnovDomains.eLpNorm_top_arcLengthMeasure_eq_circle` and
  `PaperLib.SmirnovDomains.memLp_top_arcLengthMeasure_iff_circle`: $L^\infty$ essential supremum and
  membership
  equivalence.

## Main results

* `PaperLib.SmirnovDomains.conformalBoundary_image_eq`,
  `PaperLib.SmirnovDomains.isRectifiableJordanCurve_conformalBoundary`,
  `PaperLib.SmirnovDomains.arcLengthMeasure_eq_map_conformalBoundary`: boundary image identity,
  rectifiability, and arc-length measure pushforward.
* `PaperLib.SmirnovDomains.ae_arcLengthMeasure_iff_ae_circle`,
  `PaperLib.SmirnovDomains.integral_arcLengthMeasure_eq_circle`,
  `PaperLib.SmirnovDomains.contourIntegrable_iff_and_contourIntegral_eq_conformalBoundary`,
  `PaperLib.SmirnovDomains.eLpNorm_top_arcLengthMeasure_eq_circle`: Luzin Property (N),
  arc-length and contour integral pushforward, and $L^\infty$ invariance.

## References

* P. L. Duren, *Theory of $H^p$ Spaces*, Academic Press (1970), Ch. 3 & 10.
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer (1992), Ch. 6.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.SmirnovDomains

open _root_.Complex

/-- The boundary trace $\theta \mapsto \varphi(e^{i\theta})$ maps $[0, 2\pi]$ onto
$\gamma([a, b])$. -/
theorem conformalBoundary_image_eq
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) :
    (fun θ ↦ φ (unitCircleCurve θ)) '' Icc 0 (2 * Real.pi) = γ '' Icc a b := by
  change (φ ∘ unitCircleCurve) '' Icc 0 (2 * Real.pi) = γ '' Icc a b
  rw [Set.image_comp, image_unitCircleCurve_Icc]
  obtain ⟨_, _, _, _, _, _, _, τ, hτ_cont, hτ_mono, hτa, hτb, hτ_eq⟩ :=
    (isConformalJordanParametrization_iff Ω γ a b φ).mp hφ
  have himg_τ : τ '' Icc a b = Icc 0 (2 * Real.pi) := by
    rw [hτ_cont.image_Icc_of_monotoneOn hφ.isRectifiableJordanCurve.le hτ_mono.monotoneOn,
      hτa, hτb]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact hφ.mapsTo_sphere hw
  · rintro _ ⟨t, ht, rfl⟩
    have hτt : τ t ∈ Icc 0 (2 * Real.pi) := himg_τ ▸ ⟨t, ht, rfl⟩
    exact ⟨unitCircleCurve (τ t),
      (image_unitCircleCurve_Icc ▸ ⟨τ t, hτt, rfl⟩), hτ_eq t ht⟩

/-- The boundary trace $\theta \mapsto \varphi(e^{i\theta})$ on $[0, 2\pi]$ is a rectifiable
Jordan curve parametrization of $\partial\Omega = \gamma([a, b])$. -/
theorem isRectifiableJordanCurve_conformalBoundary
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) :
    IsRectifiableJordanCurve (fun θ ↦ φ (unitCircleCurve θ)) 0 (2 * Real.pi) := by
  have hcont : ContinuousOn (fun θ ↦ φ (unitCircleCurve θ)) (Icc 0 (2 * Real.pi)) :=
    hφ.continuousOn_closedBall.comp
      (LipschitzWith.continuous lipschitzWith_unitCircleCurve).continuousOn
      fun θ _ ↦ mem_closedBall_zero_iff.mpr (norm_unitCircleCurve θ).le
  refine ⟨⟨Real.two_pi_pos, hcont, ?_, ?_⟩,
    ⟨Real.two_pi_pos, hcont, ?_⟩⟩
  · dsimp only; rw [unitCircleCurve_zero, unitCircleCurve_two_pi]
  · intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hm₁ : unitCircleCurve θ₁ ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.mpr (norm_unitCircleCurve θ₁).le
    have hm₂ : unitCircleCurve θ₂ ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.mpr (norm_unitCircleCurve θ₂).le
    exact isRectifiableJordanCurve_unitCircleCurve.isJordanCurveParam.injOn hθ₁ hθ₂
      (hφ.injOn_closedBall hm₁ hm₂ heq)
  · simpa only [uIcc_of_le Real.two_pi_pos.le] using
      (isConformalBoundary_absolutelyContinuousOnInterval hφ 0 (2 * Real.pi)).boundedVariationOn

private lemma ae_norm_deriv_conformalBoundary_eq
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) :
    (fun θ ↦ ‖deriv (fun t ↦ φ (unitCircleCurve t)) θ‖) =ᵐ[volume]
      (fun θ ↦ ‖unitDiscRadialLimit (deriv φ) θ‖) := by
  filter_upwards [ae_hasDerivAt_conformalBoundary hφ] with θ hθ
  rw [hθ.deriv, norm_mul, norm_mul, Complex.norm_I, norm_unitCircleCurve, one_mul, one_mul]

/-- **Arc-length measure pushforward**: for any Carathéodory–Riemann conformal Jordan
parametrization $\varphi$ of $\gamma$ on $[a, b]$, `arcLengthMeasure γ a b` is the pushforward
under $\theta \mapsto \varphi(e^{i\theta})$ of Lebesgue measure on $[0, 2\pi]$ weighted by
$\|(\varphi')^*(e^{i\theta})\|$. -/
theorem arcLengthMeasure_eq_map_conformalBoundary
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) :
    arcLengthMeasure γ a b =
      Measure.map (fun θ ↦ φ (unitCircleCurve θ))
        ((volume.restrict (Icc 0 (2 * Real.pi))).withDensity
          (fun θ ↦ ENNReal.ofReal ‖unitDiscRadialLimit (deriv φ) θ‖)) := by
  let ψ : ℝ → ℂ := fun θ ↦ φ (unitCircleCurve θ)
  have hψ_rj := isRectifiableJordanCurve_conformalBoundary hφ
  rw [arcLengthMeasure_eq_curveArcLengthMeasure hφ.isRectifiableJordanCurve,
    ← conformalBoundary_image_eq hφ, ← arcLengthMeasure_eq_curveArcLengthMeasure hψ_rj,
    arcLengthMeasure_eq_of_absolutelyContinuousOnInterval Real.two_pi_pos.le
      (isConformalBoundary_absolutelyContinuousOnInterval hφ 0 (2 * Real.pi))]
  congr 1
  exact withDensity_congr_ae (ae_restrict_of_ae
    ((ae_norm_deriv_conformalBoundary_eq hφ).mono fun θ hθ ↦ by simp only [hθ]))

private lemma conformalDensity_eq_nnnorm_deriv
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) :
    (volume.restrict (Icc 0 (2 * Real.pi))).withDensity
        (fun θ ↦ ENNReal.ofReal ‖unitDiscRadialLimit (deriv φ) θ‖) =
      (volume.restrict (Icc 0 (2 * Real.pi))).withDensity
        (fun θ ↦ (‖deriv (fun t ↦ φ (unitCircleCurve t)) θ‖₊ : ℝ≥0∞)) :=
  withDensity_congr_ae (ae_restrict_of_ae
    ((ae_norm_deriv_conformalBoundary_eq hφ).symm.mono fun θ hθ ↦ by
      dsimp only at hθ ⊢
      rw [hθ, ofReal_norm]; rfl))

private lemma conformalBoundary_aemeasurable_density
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) :
    AEMeasurable (fun θ ↦ φ (unitCircleCurve θ))
      ((volume.restrict (Icc 0 (2 * Real.pi))).withDensity
        (fun θ ↦ ENNReal.ofReal ‖unitDiscRadialLimit (deriv φ) θ‖)) :=
  ((isRectifiableJordanCurve_conformalBoundary hφ).continuousOn.aemeasurable
    measurableSet_Icc).mono_ac (withDensity_absolutelyContinuous _ _)

private lemma volume_Icc_ac_conformalDensity
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) :
    volume.restrict (Icc 0 (2 * Real.pi)) ≪
      (volume.restrict (Icc 0 (2 * Real.pi))).withDensity
        (fun θ ↦ ENNReal.ofReal ‖unitDiscRadialLimit (deriv φ) θ‖) := by
  let ψ : ℝ → ℂ := fun θ ↦ φ (unitCircleCurve θ)
  rw [conformalDensity_eq_nnnorm_deriv hφ]
  refine Measure.AbsolutelyContinuous.mk fun S hS hνS ↦ ?_
  rw [withDensity_apply _ hS] at hνS
  have hm : AEMeasurable (fun a ↦ (‖deriv ψ a‖₊ : ℝ≥0∞))
      ((volume.restrict (Icc 0 (2 * Real.pi))).restrict S) :=
    (measurable_deriv ψ).nnNorm.coe_nnreal_ennreal.aemeasurable
  have hνS' := (lintegral_eq_zero_iff' hm).mp hνS
  have h_ae_zero : ∀ᵐ θ ∂volume.restrict (Icc 0 (2 * Real.pi)),
      θ ∈ S → (‖deriv ψ θ‖₊ : ℝ≥0∞) = 0 :=
    (ae_restrict_iff' hS).mp hνS'
  have h_ae_pos : ∀ᵐ θ ∂volume.restrict (Icc 0 (2 * Real.pi)),
      (‖deriv ψ θ‖₊ : ℝ≥0∞) ≠ 0 := by
    filter_upwards [ae_restrict_of_ae (ae_norm_deriv_conformalBoundary_eq hφ),
      ae_restrict_of_ae (ae_unitDiscRadialLimit_deriv_ne_zero hφ)] with θ hθ hne
    have hne_nn : ‖deriv ψ θ‖₊ ≠ 0 := by
      rw [← NNReal.coe_ne_zero, coe_nnNorm, hθ]
      exact norm_ne_zero_iff.mpr hne
    exact ENNReal.coe_ne_zero.mpr hne_nn
  have h_not_mem : ∀ᵐ θ ∂volume.restrict (Icc 0 (2 * Real.pi)), θ ∉ S := by
    filter_upwards [h_ae_zero, h_ae_pos] with θ hz hp hθ
    exact hp (hz hθ)
  exact measure_mono_null (fun _ h ↦ not_not.mpr h) (ae_iff.mp h_not_mem)

private lemma isFiniteMeasure_conformalDensity
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) :
    IsFiniteMeasure
      ((volume.restrict (Icc 0 (2 * Real.pi))).withDensity
        (fun θ ↦ ENNReal.ofReal ‖unitDiscRadialLimit (deriv φ) θ‖)) := by
  refine ⟨?_⟩
  have hlt := (isFiniteMeasure_arcLengthMeasure
    hφ.isRectifiableJordanCurve.isRectifiablePath).measure_univ_lt_top
  rw [arcLengthMeasure_eq_map_conformalBoundary hφ,
    Measure.map_apply_of_aemeasurable (conformalBoundary_aemeasurable_density hφ)
      MeasurableSet.univ, preimage_univ] at hlt
  exact hlt

/-- **Luzin Property (N) and $(N^{-1})$ equivalence**: a predicate
$p \colon \mathbb{C} \to \mathrm{Prop}$ holds almost everywhere for `arcLengthMeasure γ a b` if and
only if $p(\varphi(e^{i\theta}))$ holds Lebesgue-almost everywhere on $[0, 2\pi]$. -/
theorem ae_arcLengthMeasure_iff_ae_circle
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) (p : ℂ → Prop) :
    (∀ᵐ ζ ∂(arcLengthMeasure γ a b), p ζ) ↔
      ∀ᵐ θ ∂(volume.restrict (Icc 0 (2 * Real.pi))), p (φ (unitCircleCurve θ)) := by
  let ψ : ℝ → ℂ := fun θ ↦ φ (unitCircleCurve θ)
  let μ₀ : Measure ℝ := volume.restrict (Icc 0 (2 * Real.pi))
  let ν : Measure ℝ := μ₀.withDensity (fun θ ↦ ENNReal.ofReal ‖unitDiscRadialLimit (deriv φ) θ‖)
  have hψ_aem : AEMeasurable ψ ν := conformalBoundary_aemeasurable_density hφ
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_conformalDensity hφ
  have hμ₀_ac : μ₀ ≪ ν := volume_Icc_ac_conformalDensity hφ
  have hν_ac : ν ≪ μ₀ := withDensity_absolutelyContinuous _ _
  rw [arcLengthMeasure_eq_map_conformalBoundary hφ]
  constructor
  · intro hp
    rw [ae_iff] at hp ⊢
    obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hp
    rw [Measure.map_apply_of_aemeasurable hψ_aem hN_meas] at hN_null
    exact measure_mono_null (fun θ hθ ↦ hN_sub hθ) (hμ₀_ac hN_null)
  · intro hp
    have hp_ν : ∀ᵐ θ ∂ν, p (ψ θ) := hν_ac.ae_le hp
    let E : Set ℝ := {θ : ℝ | ¬ p (ψ θ)} ∪ {(0 : ℝ), 2 * Real.pi}
    have hE_null : ν E = 0 := by
      have h0 : ν {θ : ℝ | ¬ p (ψ θ)} = 0 := ae_iff.mp hp_ν
      have h1 : μ₀ {(0 : ℝ), 2 * Real.pi} = 0 :=
        le_antisymm ((Measure.restrict_le_self _).trans
          (Set.Finite.measure_zero (by simp) volume).le) bot_le
      exact measure_mono_null Subset.rfl (by simpa [E] using measure_union_null h0 (hν_ac h1))
    have h_open : ∀ n : ℕ, ∃ U ⊇ E, IsOpen U ∧ ν U < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦
      Set.exists_isOpen_lt_of_lt E _ (by
        rw [hE_null, ENNReal.inv_pos]; exact ENNReal.natCast_ne_top _)
    choose U hU_sup hU_open hU_lt using h_open
    let C : ℕ → Set ℝ := fun n ↦ Icc 0 (2 * Real.pi) \ U n
    have hC_cpt : ∀ n : ℕ, IsCompact (C n) := fun n ↦ isCompact_Icc.diff (hU_open n)
    have himg_closed : ∀ n : ℕ, IsClosed (ψ '' C n) := fun n ↦
      (hC_cpt n).image_of_continuousOn
        ((isRectifiableJordanCurve_conformalBoundary hφ).continuousOn.mono sdiff_subset) |>.isClosed
    have hγ_closed : IsClosed (γ '' Icc a b) :=
      hφ.isRectifiableJordanCurve.isCompact_image.isClosed
    let B : ℕ → Set ℂ := fun n ↦ (γ '' Icc a b) \ (ψ '' C n)
    have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦
      hγ_closed.measurableSet.diff (himg_closed n).measurableSet
    let B_inf : Set ℂ := ⋂ n : ℕ, B n
    have hB_inf_null : Measure.map ψ ν B_inf = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.mpr hε.ne')
      have hn' : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) < (ε : ℝ≥0∞) := by
        calc (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ (n : ℝ≥0∞)⁻¹ := by
              by_cases hn0 : n = 0
              · subst hn0; simp
              · exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)
          _ < (ε : ℝ≥0∞) := hn
      refine (measure_mono (iInter_subset B n)).trans ?_
      rw [Measure.map_apply_of_aemeasurable hψ_aem (hB_meas n)]
      have hν_supp : ν (Icc 0 (2 * Real.pi))ᶜ = 0 :=
        hν_ac (by rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self,
          measure_empty])
      have hsub_pre : ψ ⁻¹' B n ∩ Icc 0 (2 * Real.pi) ⊆ U n := fun θ hθ ↦ by
        by_contra hnU; exact hθ.1.2 ⟨θ, ⟨hθ.2, hnU⟩, rfl⟩
      calc ν (ψ ⁻¹' B n)
          ≤ ν (ψ ⁻¹' B n ∩ Icc 0 (2 * Real.pi)) + ν (Icc 0 (2 * Real.pi))ᶜ := by
            refine (measure_mono (fun θ hθ ↦ ?_)).trans (measure_union_le _ _)
            by_cases hI : θ ∈ Icc 0 (2 * Real.pi)
            · exact Or.inl ⟨hθ, hI⟩
            · exact Or.inr hI
        _ = ν (ψ ⁻¹' B n ∩ Icc 0 (2 * Real.pi)) := by rw [hν_supp, add_zero]
        _ ≤ ν (U n) := measure_mono hsub_pre
        _ ≤ (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) := (hU_lt n).le
        _ ≤ (ε : ℝ≥0∞) := hn'.le
        _ = 0 + (ε : ℝ≥0∞) := (zero_add (ε : ℝ≥0∞)).symm
    have h_img_ae : ∀ᵐ ζ ∂Measure.map ψ ν, ζ ∈ γ '' Icc a b := by
      rw [← arcLengthMeasure_eq_map_conformalBoundary hφ]
      exact ae_mem_image_arcLengthMeasure hφ.isRectifiableJordanCurve.isRectifiablePath
    have h_not_Binf : ∀ᵐ ζ ∂Measure.map ψ ν, ζ ∉ B_inf := ae_iff.mpr (by simpa using hB_inf_null)
    filter_upwards [h_img_ae, h_not_Binf] with ζ hζ_img hζ_notB
    rw [mem_iInter, not_forall] at hζ_notB
    obtain ⟨n, hn⟩ := hζ_notB
    have hζ_C : ζ ∈ ψ '' C n := by by_contra hnc; exact hn ⟨hζ_img, hnc⟩
    obtain ⟨θ, hθ_C, rfl⟩ := hζ_C
    by_contra hnp
    exact hθ_C.2 (hU_sup n (Or.inl hnp))

/-- **Boundary a.e. strong measurability equivalence**: $f : \mathbb{C} \to E$ is strongly
measurable a.e. for `arcLengthMeasure γ a b` if and only if
$\theta \mapsto f(\varphi(e^{i\theta}))$ is strongly measurable a.e. on $[0, 2\pi]$. -/
theorem aestronglyMeasurable_arcLengthMeasure_iff_circle
    {E : Type*} [NormedAddCommGroup E]
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) (f : ℂ → E) :
    AEStronglyMeasurable f (arcLengthMeasure γ a b) ↔
      AEStronglyMeasurable (fun θ ↦ f (φ (unitCircleCurve θ)))
        (volume.restrict (Icc 0 (2 * Real.pi))) := by
  let ψ : ℝ → ℂ := fun θ ↦ φ (unitCircleCurve θ)
  let μ₀ : Measure ℝ := volume.restrict (Icc 0 (2 * Real.pi))
  let ν : Measure ℝ := μ₀.withDensity (fun θ ↦ ENNReal.ofReal ‖unitDiscRadialLimit (deriv φ) θ‖)
  have hψ_aem : AEMeasurable ψ ν := conformalBoundary_aemeasurable_density hφ
  have hμ₀_ac : μ₀ ≪ ν := volume_Icc_ac_conformalDensity hφ
  have hν_ac : ν ≪ μ₀ := withDensity_absolutelyContinuous _ _
  constructor
  · intro hf
    rw [arcLengthMeasure_eq_map_conformalBoundary hφ] at hf
    exact (hf.comp_aemeasurable hψ_aem).mono_ac hμ₀_ac
  · intro hf
    classical
    have hf_ν : AEStronglyMeasurable (f ∘ ψ) ν := hf.mono_ac hν_ac
    have hbdd_disc : Bornology.IsBounded unitDisc := unitDisc_eq_ball ▸ isBounded_ball
    let e := TauCeti.closureHomeomorph hbdd_disc
      (closure_unitDisc.symm ▸ hφ.continuousOn_closedBall)
      (Set.eqOn_refl φ unitDisc) (closure_unitDisc.symm ▸ hφ.injOn_closedBall)
    let Φinv : ℂ → ℂ := fun ζ ↦
      if hζ : ζ ∈ closure (φ '' unitDisc) then (e.symm ⟨ζ, hζ⟩ : ℂ) else 0
    have h_cl_eq : closure (φ '' unitDisc) = closure Ω := by rw [hφ.image_eq]
    have hΦinv_cont : ContinuousOn Φinv (closure (φ '' unitDisc)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h_eq : (closure (φ '' unitDisc)).domRestrict Φinv = fun y ↦ (e.symm y : ℂ) := by
        ext y
        dsimp only [Set.domRestrict, Φinv]
        rw [dite_eq_left y.2]
      rw [h_eq]
      exact continuous_subtype_val.comp e.symm.continuous
    have hΦinv_aem : AEMeasurable Φinv (arcLengthMeasure γ a b) := by
      have h_ae : ∀ᵐ ζ ∂(arcLengthMeasure γ a b), ζ ∈ closure (φ '' unitDisc) := by
        filter_upwards [ae_mem_image_arcLengthMeasure
          hφ.isRectifiableJordanCurve.isRectifiablePath] with ζ hζ
        rw [h_cl_eq]
        exact frontier_subset_closure (hφ.frontier_eq.symm ▸ hζ)
      have h_res : (arcLengthMeasure γ a b).restrict (closure (φ '' unitDisc)) =
          arcLengthMeasure γ a b := by
        refine Measure.ext fun s hs ↦ ?_
        rw [Measure.restrict_apply hs]
        have hdiff : arcLengthMeasure γ a b (s \ closure (φ '' unitDisc)) = 0 :=
          measure_mono_null (fun _ h ↦ h.2) (ae_iff.mp h_ae)
        have hadd := measure_inter_add_sdiff s (isClosed_closure (s := φ '' unitDisc)).measurableSet
          (μ := arcLengthMeasure γ a b)
        rw [hdiff, add_zero] at hadd
        exact hadd
      exact h_res ▸ (hΦinv_cont.aestronglyMeasurable isClosed_closure.measurableSet).aemeasurable
    let ang : ℂ → ℝ := fun z ↦ if z.arg ≤ 0 then z.arg + 2 * Real.pi else z.arg
    have hang_meas : Measurable ang :=
      Measurable.ite (measurableSet_le Complex.measurable_arg measurable_const)
        (Complex.measurable_arg.add measurable_const) Complex.measurable_arg
    let invAngle : ℂ → ℝ := ang ∘ Φinv
    have hinv_aem : AEMeasurable invAngle (arcLengthMeasure γ a b) :=
      hang_meas.comp_aemeasurable hΦinv_aem
    have h_ang : ∀ θ ∈ Ioo 0 (2 * Real.pi), ang (unitCircleCurve θ) = θ := by
      intro θ hθ
      dsimp only [ang]
      rw [unitCircleCurve_apply, Complex.arg_exp_mul_I]
      rcases le_or_gt θ Real.pi with hpi | hpi
      · have hmod : toIocMod Real.two_pi_pos (-Real.pi) θ = θ :=
          (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith⟩
        rw [hmod, ite_eq_right (not_le_of_gt hθ.1)]
      · have hmod_sub : toIocMod Real.two_pi_pos (-Real.pi) (θ - 2 * Real.pi) =
            θ - 2 * Real.pi :=
          (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith, by linarith [hθ.2, Real.pi_pos]⟩
        have hmod : toIocMod Real.two_pi_pos (-Real.pi) θ = θ - 2 * Real.pi := by
          calc toIocMod Real.two_pi_pos (-Real.pi) θ
              = toIocMod Real.two_pi_pos (-Real.pi) ((θ - 2 * Real.pi) + 2 * Real.pi) := by
                congr 1; ring
            _ = toIocMod Real.two_pi_pos (-Real.pi) (θ - 2 * Real.pi) :=
                toIocMod_add_right _ _ _
            _ = θ - 2 * Real.pi := hmod_sub
        rw [hmod, ite_eq_left (by linarith [hθ.2] : θ - 2 * Real.pi ≤ 0)]
        ring
    have h_inv_eq : ∀ θ ∈ Ioo 0 (2 * Real.pi), invAngle (ψ θ) = θ := by
      intro θ hθ
      have hw_cl : unitCircleCurve θ ∈ closure unitDisc := by
        rw [closure_unitDisc]; exact mem_closedBall_zero_iff.mpr (norm_unitCircleCurve θ).le
      have hψ_cl : ψ θ ∈ closure (φ '' unitDisc) :=
        TauCeti.image_closure_eq_closure_image hbdd_disc
          (closure_unitDisc.symm ▸ hφ.continuousOn_closedBall) (Set.eqOn_refl φ unitDisc) ▸
          ⟨unitCircleCurve θ, hw_cl, rfl⟩
      have he_eq : e ⟨unitCircleCurve θ, hw_cl⟩ = ⟨ψ θ, hψ_cl⟩ := by
        ext
        exact TauCeti.coe_closureHomeomorph_apply hbdd_disc
          (closure_unitDisc.symm ▸ hφ.continuousOn_closedBall) (Set.eqOn_refl φ unitDisc)
          (closure_unitDisc.symm ▸ hφ.injOn_closedBall) ⟨unitCircleCurve θ, hw_cl⟩
      have hsymm_eq : (e.symm ⟨ψ θ, hψ_cl⟩ : ℂ) = unitCircleCurve θ := by
        have h1 := congrArg (fun x : closure unitDisc ↦ (x : ℂ))
          (e.symm_apply_apply ⟨unitCircleCurve θ, hw_cl⟩)
        rwa [he_eq] at h1
      have hΦ_eq : Φinv (ψ θ) = unitCircleCurve θ := by
        dsimp only [Φinv]
        rw [dite_eq_left hψ_cl]
        exact hsymm_eq
      dsimp only [invAngle, Function.comp_apply]
      rw [hΦ_eq]
      exact h_ang θ hθ
    have hae_Ioo_μ₀ : ∀ᵐ θ ∂μ₀, θ ∈ Ioo 0 (2 * Real.pi) := by
      dsimp only [μ₀]
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    have hae_inv_ν : (invAngle ∘ ψ) =ᵐ[ν] id :=
      (hae_Ioo_μ₀.filter_mono hν_ac.ae_le).mono fun θ hθ ↦ h_inv_eq θ hθ
    have hinv_aem' : AEMeasurable invAngle (Measure.map ψ ν) :=
      arcLengthMeasure_eq_map_conformalBoundary hφ ▸ hinv_aem
    have hmap_inv : Measure.map invAngle (arcLengthMeasure γ a b) = ν := by
      rw [arcLengthMeasure_eq_map_conformalBoundary hφ,
        hinv_aem'.map_map_of_aemeasurable hψ_aem, Measure.map_congr hae_inv_ν, Measure.map_id]
    have h_comp : AEStronglyMeasurable ((f ∘ ψ) ∘ invAngle) (arcLengthMeasure γ a b) :=
      (hmap_inv ▸ hf_ν).comp_aemeasurable hinv_aem
    refine h_comp.congr ?_
    exact (ae_arcLengthMeasure_iff_ae_circle hφ
      (fun ζ ↦ ((f ∘ ψ) ∘ invAngle) ζ = f ζ)).mpr
      (hae_Ioo_μ₀.mono fun θ hθ ↦ by
        simp only [Function.comp_apply]
        rw [show φ (unitCircleCurve θ) = ψ θ from rfl, h_inv_eq θ hθ])

/-- **Arc-length integrability equivalence**: $f : \mathbb{C} \to E$ is Bochner integrable for
`arcLengthMeasure γ a b` if and only if
$\theta \mapsto \|(\varphi')^*(e^{i\theta})\| \cdot f(\varphi(e^{i\theta}))$ is Bochner
integrable on $[0, 2\pi]$. -/
theorem integrable_arcLengthMeasure_iff_circle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) (f : ℂ → E) :
    Integrable f (arcLengthMeasure γ a b) ↔
      Integrable (fun θ ↦ ‖unitDiscRadialLimit (deriv φ) θ‖ • f (φ (unitCircleCurve θ)))
        (volume.restrict (Icc 0 (2 * Real.pi))) := by
  let ψ : ℝ → ℂ := fun θ ↦ φ (unitCircleCurve θ)
  let μ₀ : Measure ℝ := volume.restrict (Icc 0 (2 * Real.pi))
  let w : ℝ → ℝ≥0 := fun θ ↦ ‖deriv ψ θ‖₊
  have hw_meas : Measurable w := (measurable_deriv ψ).nnNorm
  have hν_eq := conformalDensity_eq_nnnorm_deriv hφ
  have h_ae_nrm :
      (fun θ ↦ w θ • f (ψ θ)) =ᵐ[μ₀]
        fun θ ↦ ‖unitDiscRadialLimit (deriv φ) θ‖ • f (ψ θ) :=
    (ae_restrict_of_ae (ae_norm_deriv_conformalBoundary_eq hφ)).mono fun θ hθ ↦ by
      dsimp only at hθ ⊢
      rw [NNReal.smul_def, coe_nnNorm, hθ]
  have hψ_aem : AEMeasurable ψ (μ₀.withDensity (fun θ ↦ (w θ : ℝ≥0∞))) := by
    rw [← hν_eq]; exact conformalBoundary_aemeasurable_density hφ
  constructor
  · intro hf
    have hf_aem : AEStronglyMeasurable f (arcLengthMeasure γ a b) := hf.aestronglyMeasurable
    rw [arcLengthMeasure_eq_map_conformalBoundary hφ, hν_eq] at hf hf_aem
    have hf_comp : Integrable (f ∘ ψ) (μ₀.withDensity (fun θ ↦ (w θ : ℝ≥0∞))) :=
      (integrable_map_measure hf_aem hψ_aem).mp hf
    rw [integrable_withDensity_iff_integrable_smul hw_meas] at hf_comp
    exact hf_comp.congr h_ae_nrm
  · intro hf
    have hf_aem0 : AEStronglyMeasurable (fun θ ↦ ‖unitDiscRadialLimit (deriv φ) θ‖ • f (ψ θ))
        μ₀ := hf.aestronglyMeasurable
    have hf_aem_ψ : AEStronglyMeasurable (fun θ ↦ f (ψ θ)) μ₀ := by
      have h_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv φ (scaledCircleCurve r θ)‖ ≤ C :=
        ⟨2 * pathLength γ a b, fun r hr ↦ integral_norm_deriv_scaledCircleCurve_le hφ hr⟩
      have hlim_aem : AEStronglyMeasurable (unitDiscRadialLimit (deriv φ)) μ₀ := by
        dsimp only [μ₀]
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
          (intervalIntegrable_unitDiscRadialLimit_of_hardyOne
            (hφ.differentiableOn.deriv isOpen_unitDisc) h_bd)).aestronglyMeasurable
      have h_inv_aem : AEStronglyMeasurable
          (fun θ ↦ (‖unitDiscRadialLimit (deriv φ) θ‖)⁻¹ •
            (‖unitDiscRadialLimit (deriv φ) θ‖ • f (ψ θ))) μ₀ :=
        (measurable_inv.comp_aemeasurable hlim_aem.norm.aemeasurable).aestronglyMeasurable.smul
          hf_aem0
      refine h_inv_aem.congr ?_
      filter_upwards [ae_restrict_of_ae (ae_unitDiscRadialLimit_deriv_ne_zero hφ)] with θ hθ
      rw [inv_smul_smul₀ (norm_ne_zero_iff.mpr hθ)]
    have hf_aem : AEStronglyMeasurable f (arcLengthMeasure γ a b) :=
      (aestronglyMeasurable_arcLengthMeasure_iff_circle hφ f).mpr hf_aem_ψ
    rw [arcLengthMeasure_eq_map_conformalBoundary hφ, hν_eq] at hf_aem ⊢
    refine (integrable_map_measure hf_aem hψ_aem).mpr ?_
    rw [integrable_withDensity_iff_integrable_smul hw_meas]
    exact hf.congr h_ae_nrm.symm

/-- **Arc-length Bochner integral formula**: for any Carathéodory–Riemann conformal Jordan
parametrization $\varphi$ of $\gamma$ on $[a, b]$ and any `f : ℂ → E`,
$\int_{\partial\Omega} f(\zeta)\,|d\zeta| =
\int_0^{2\pi} \|(\varphi')^*(e^{i\theta})\|\,f(\varphi(e^{i\theta}))\,d\theta$. -/
theorem integral_arcLengthMeasure_eq_circle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) (f : ℂ → E) :
    ∫ ζ, f ζ ∂(arcLengthMeasure γ a b) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖unitDiscRadialLimit (deriv φ) θ‖ • f (φ (unitCircleCurve θ)) := by
  by_cases hf : Integrable f (arcLengthMeasure γ a b)
  · let ψ : ℝ → ℂ := fun θ ↦ φ (unitCircleCurve θ)
    let μ₀ : Measure ℝ := volume.restrict (Icc 0 (2 * Real.pi))
    let w : ℝ → ℝ≥0 := fun θ ↦ ‖deriv ψ θ‖₊
    have hw_meas : Measurable w := (measurable_deriv ψ).nnNorm
    have hν_eq := conformalDensity_eq_nnnorm_deriv hφ
    have hf_aem : AEStronglyMeasurable f (arcLengthMeasure γ a b) := hf.aestronglyMeasurable
    have hψ_aem : AEMeasurable ψ (μ₀.withDensity (fun θ ↦ (w θ : ℝ≥0∞))) := by
      rw [← hν_eq]; exact conformalBoundary_aemeasurable_density hφ
    rw [arcLengthMeasure_eq_map_conformalBoundary hφ, hν_eq] at hf_aem ⊢
    rw [integral_map hψ_aem hf_aem, integral_withDensity_eq_integral_smul hw_meas]
    have h_ae : (fun θ ↦ w θ • f (ψ θ)) =ᵐ[μ₀]
        fun θ ↦ ‖unitDiscRadialLimit (deriv φ) θ‖ • f (ψ θ) :=
      (ae_restrict_of_ae (ae_norm_deriv_conformalBoundary_eq hφ)).mono fun θ hθ ↦ by
        dsimp only at hθ ⊢
        rw [NNReal.smul_def, coe_nnNorm, hθ]
    rw [integral_congr_ae h_ae, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ← integral_Icc_eq_integral_Ioc]
  · have hni : ¬ IntervalIntegrable
        (fun θ ↦ ‖unitDiscRadialLimit (deriv φ) θ‖ • f (φ (unitCircleCurve θ)))
        volume 0 (2 * Real.pi) := by
      intro hi; apply hf
      rw [integrable_arcLengthMeasure_iff_circle hφ, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hi
    rw [integral_undef hf, intervalIntegral.integral_undef hni]

/-- **Conformal contour integral parametrization**: for any Carathéodory–Riemann conformal
Jordan parametrization $\varphi$ of $\gamma$ on $[a, b]$, `ContourIntegrable γ a b f` is
equivalent to interval integrability of
$i e^{i\theta} (\varphi')^*(e^{i\theta}) \cdot f(\varphi(e^{i\theta}))$ on $[0, 2\pi]$,
and `contourIntegral γ a b f` equals its integral. -/
theorem contourIntegrable_iff_and_contourIntegral_eq_conformalBoundary
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) (f : ℂ → E) :
    (ContourIntegrable γ a b f ↔
      IntervalIntegrable
        (fun θ ↦ (Complex.I * unitCircleCurve θ * unitDiscRadialLimit (deriv φ) θ) •
          f (φ (unitCircleCurve θ))) volume 0 (2 * Real.pi)) ∧
    contourIntegral γ a b f =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.I * unitCircleCurve θ * unitDiscRadialLimit (deriv φ) θ) •
          f (φ (unitCircleCurve θ)) := by
  let ψ : ℝ → ℂ := fun θ ↦ φ (unitCircleCurve θ)
  have hψ_rj := isRectifiableJordanCurve_conformalBoundary hφ
  obtain ⟨_, _, _, _, _, _, _, τ, hτ_cont, hτ_mono, hτa, hτb, hτ_eq⟩ :=
    (isConformalJordanParametrization_iff Ω γ a b φ).mp hφ
  have hvar_eq : eVariationOn ψ (Icc 0 (2 * Real.pi)) = eVariationOn γ (Icc a b) := by
    have himg : τ '' Icc a b = Icc 0 (2 * Real.pi) := by
      rw [hτ_cont.image_Icc_of_monotoneOn hφ.isRectifiableJordanCurve.le hτ_mono.monotoneOn,
        hτa, hτb]
    rw [← himg, ← eVariationOn.comp_eq_of_monotoneOn ψ τ hτ_mono.monotoneOn]
    exact eVariationOn.eq_of_eqOn fun t ht ↦ hτ_eq t ht
  have hL_eq : pathLength ψ 0 (2 * Real.pi) = pathLength γ a b := by
    simp only [pathLength_def, hvar_eq]
  have h_nat : EqOn (naturalParameterization ψ (Icc 0 (2 * Real.pi)) 0)
      (naturalParameterization γ (Icc a b) a) (Icc 0 (pathLength γ a b)) := by
    have h1 := hψ_rj.boundedVariationOn.eqOn_naturalParameterization_comp_of_monotoneOn
      hψ_rj.continuousOn hφ.isRectifiableJordanCurve.le hτ_cont hτ_mono.monotoneOn hτa hτb
    have hbv' : BoundedVariationOn (ψ ∘ τ) (Icc a b) :=
      hφ.isRectifiableJordanCurve.boundedVariationOn.congr (fun s hs ↦ (hτ_eq s hs).symm)
    have h_eq : EqOn (naturalParameterization (ψ ∘ τ) (Icc a b) a ∘
        variationOnFromTo γ (Icc a b) a) γ (Icc a b) := fun t ht ↦ by
      have hvar_from : variationOnFromTo γ (Icc a b) a t =
          variationOnFromTo (ψ ∘ τ) (Icc a b) a t := by
        rw [variationOnFromTo.eq_of_le _ _ ht.1, variationOnFromTo.eq_of_le _ _ ht.1]
        congr 1
        exact eVariationOn.eq_of_eqOn fun s hs ↦ (hτ_eq s hs.1).symm
      rw [Function.comp_apply, hvar_from,
        hbv'.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
          (left_mem_Icc.mpr hφ.isRectifiableJordanCurve.le) ht]
      exact hτ_eq t ht
    have h2 := hφ.isRectifiableJordanCurve.boundedVariationOn.eqOn_naturalParameterization
      hφ.isRectifiableJordanCurve.continuousOn hφ.isRectifiableJordanCurve.le h_eq
    intro u hu
    have huψ : u ∈ Icc 0 (eVariationOn ψ (Icc 0 (2 * Real.pi))).toReal := by
      rwa [← pathLength_def, hL_eq]
    exact (h1 huψ).symm.trans (h2 hu)
  have hae_nat : ∀ᵐ u ∂volume, u ∈ uIoc 0 (pathLength γ a b) →
      deriv (naturalParameterization γ (Icc a b) a) u •
        f (naturalParameterization γ (Icc a b) a u) =
      deriv (naturalParameterization ψ (Icc 0 (2 * Real.pi)) 0) u •
        f (naturalParameterization ψ (Icc 0 (2 * Real.pi)) 0 u) := by
    filter_upwards [volume.ae_ne 0, volume.ae_ne (pathLength γ a b)] with u hu0 huL hu
    rw [uIoc_of_le (pathLength_nonneg γ a b)] at hu
    have huo : u ∈ Ioo 0 (pathLength γ a b) := ⟨hu.1, lt_of_le_of_ne hu.2 huL⟩
    have hloc : naturalParameterization ψ (Icc 0 (2 * Real.pi)) 0 =ᶠ[𝓝 u]
        naturalParameterization γ (Icc a b) a := by
      filter_upwards [Icc_mem_nhds huo.1 huo.2] with v hv
      exact h_nat hv
    rw [hloc.deriv_eq, h_nat (Ioo_subset_Icc_self huo)]
  have hci_eq : ContourIntegrable γ a b f ↔ ContourIntegrable ψ 0 (2 * Real.pi) f := by
    rw [contourIntegrable_iff, contourIntegrable_iff, hL_eq]
    exact intervalIntegrable_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae_nat)
  have hci_int : contourIntegral γ a b f = contourIntegral ψ 0 (2 * Real.pi) f := by
    rw [contourIntegral_def, contourIntegral_def, hL_eq]
    exact intervalIntegral.integral_congr_ae hae_nat
  obtain ⟨hAC_iff, hAC_eq⟩ :=
    contourIntegrable_iff_and_contourIntegral_eq_of_absolutelyContinuousOnInterval (E := E)
      (γ := ψ) Real.two_pi_pos.le
      (isConformalBoundary_absolutelyContinuousOnInterval hφ 0 (2 * Real.pi)) (f := f)
  have hae_deriv : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 (2 * Real.pi) →
      deriv ψ θ • f (ψ θ) =
        (Complex.I * unitCircleCurve θ * unitDiscRadialLimit (deriv φ) θ) • f (ψ θ) := by
    filter_upwards [ae_hasDerivAt_conformalBoundary hφ] with θ hθ _
    rw [hθ.deriv]
  refine ⟨hci_eq.trans (hAC_iff.trans (intervalIntegrable_congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr hae_deriv))), ?_⟩
  rw [hci_int, hAC_eq]
  exact intervalIntegral.integral_congr_ae hae_deriv

/-- **$L^\infty$ norm invariance**: for any Carathéodory–Riemann conformal Jordan parametrization
$\varphi$ of $\gamma$ on $[a, b]$,
$\|f\|_{L^\infty(\partial\Omega,\,|d\zeta|)} =
  \|f \circ \varphi(e^{i\cdot})\|_{L^\infty([0, 2\pi])}$. -/
theorem eLpNorm_top_arcLengthMeasure_eq_circle
    {E : Type*} [NormedAddCommGroup E]
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) (f : ℂ → E) :
    eLpNorm f ⊤ (arcLengthMeasure γ a b) =
      eLpNorm (fun θ ↦ f (φ (unitCircleCurve θ))) ⊤ (volume.restrict (Icc 0 (2 * Real.pi))) := by
  let ψ : ℝ → ℂ := fun θ ↦ φ (unitCircleCurve θ)
  let μ₀ : Measure ℝ := volume.restrict (Icc 0 (2 * Real.pi))
  by_cases hf : AEStronglyMeasurable f (arcLengthMeasure γ a b)
  · have hf₀ : AEStronglyMeasurable (fun θ ↦ f (φ (unitCircleCurve θ))) μ₀ :=
      (aestronglyMeasurable_arcLengthMeasure_iff_circle hφ f).mp hf
    rw [eLpNorm_exponent_top hf, eLpNorm_exponent_top hf₀,
      eLpNormEssSup_eq_essSup_eNorm, eLpNormEssSup_eq_essSup_eNorm]
    refine le_antisymm ?_ ?_
    · refine essSup_le_of_ae_le _ ?_
      change ∀ᵐ ζ ∂(arcLengthMeasure γ a b),
        ‖f ζ‖ₑ ≤ essSup (fun θ ↦ ‖f (φ (unitCircleCurve θ))‖ₑ) μ₀
      rw [ae_arcLengthMeasure_iff_ae_circle hφ]
      exact ae_le_essSup
    · refine essSup_le_of_ae_le _ ?_
      change ∀ᵐ θ ∂μ₀,
        ‖f (φ (unitCircleCurve θ))‖ₑ ≤ essSup (fun ζ ↦ ‖f ζ‖ₑ) (arcLengthMeasure γ a b)
      rw [← ae_arcLengthMeasure_iff_ae_circle hφ (fun ζ ↦ ‖f ζ‖ₑ ≤ essSup (fun ζ ↦ ‖f ζ‖ₑ)
        (arcLengthMeasure γ a b))]
      exact ae_le_essSup
  · have hf₀ : ¬ AEStronglyMeasurable (fun θ ↦ f (φ (unitCircleCurve θ)))
        (volume.restrict (Icc 0 (2 * Real.pi))) := by
      intro h; exact hf ((aestronglyMeasurable_arcLengthMeasure_iff_circle hφ f).mpr h)
    dsimp only [eLpNorm]
    rw [ite_eq_right hf, ite_eq_right hf₀]

/-- **Essential boundedness equivalence**: $f \in L^\infty(\partial\Omega, |d\zeta|)$ if and
only if $f(\varphi(e^{i\theta})) \in L^\infty([0, 2\pi])$. -/
theorem memLp_top_arcLengthMeasure_iff_circle
    {E : Type*} [NormedAddCommGroup E]
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) (f : ℂ → E) :
    MemLp f ⊤ (arcLengthMeasure γ a b) ↔
      MemLp (fun θ ↦ f (φ (unitCircleCurve θ))) ⊤ (volume.restrict (Icc 0 (2 * Real.pi))) := by
  simp only [MemLp, eLpNorm_top_arcLengthMeasure_eq_circle hφ f]

end PaperLib.SmirnovDomains
