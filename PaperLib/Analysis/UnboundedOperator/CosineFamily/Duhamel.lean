/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.CosineFamily.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Inhomogeneous Duhamel Wave Integrals and Dirac-Delta Approximation

This module develops the inhomogeneous Duhamel wave integral `LinearPMap.duhamelWaveSol` for an
upper-semibounded self-adjoint operator `A : H →ₗ.[ℂ] H` and establishes its approximation of the
sine propagator under Dirac-delta approximate identities:

1. **Duhamel wave integral (`LinearPMap.duhamelWaveSol`)**:
   `u_χ(t) := ∫₀ᵗ Sin_A(t - s) (χ(s) g) ds`, initial value `u_χ(0) = 0`, continuity on `[0, ∞)`
   for `χ ∈ L¹(0, ∞)` (`LinearPMap.continuousOn_duhamelWaveSol`), and the inhomogeneous mild wave
   equation `u_χ(t) = ∫₀ᵗ (t - s) (χ(s) g) ds + A ∫₀ᵗ (t - s) u_χ(s) ds`
   (`LinearPMap.duhamelWaveSol_mild_eq`).
2. **Dirac-delta approximation**:
   strong convergence `‖Sin_A(t) g - duhamelWaveSol A hA hμ (χ τ) g t‖ → 0` as `τ → 0⁺` for any
   nonnegative `L¹(0, ∞)` unit-mass family with vanishing first moment
   (`LinearPMap.tendsto_duhamelWaveSol_of_approxIdentity`), instantiated on both the rectangular
   box kernel (`LinearPMap.rectApproxKernel`) and the exponential kernel
   (`LinearPMap.expApproxKernel`).

## Main declarations

* `LinearPMap.duhamelWaveSol`, `LinearPMap.duhamelWaveSol_def`, `LinearPMap.duhamelWaveSol_zero`,
  `LinearPMap.continuousOn_duhamelWaveSol`, `LinearPMap.duhamelWaveSol_mild_eq`,
  `LinearPMap.tendsto_duhamelWaveSol_of_approxIdentity`, `LinearPMap.rectApproxKernel`,
  `LinearPMap.expApproxKernel`, `LinearPMap.tendsto_duhamelWaveSol_rectApproxKernel`,
  `LinearPMap.tendsto_duhamelWaveSol_expApproxKernel`.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal Interval

namespace LinearPMap

section DuhamelWave

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The **inhomogeneous Duhamel wave integral**
`u_χ(t) := ∫ s in (0 : ℝ)..t, Sin_A(t - s) (χ(s) • g)` associated with a self-adjoint operator
`A` bounded above by `μ`, scalar forcing profile `χ : ℝ → ℝ`, and vector `g : H`. -/
@[expose] def duhamelWaveSol [CompleteSpace H] (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) {μ : ℝ}
    (hμ : A.HasUpperBound μ) (χ : ℝ → ℝ) (g : H) (t : ℝ) : H :=
  ∫ s in (0 : ℝ)..t, sinPropagator A hA hμ (t - s) (χ s • g)

variable [CompleteSpace H]

theorem duhamelWaveSol_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) {μ : ℝ}
    (hμ : A.HasUpperBound μ) (χ : ℝ → ℝ) (g : H) (t : ℝ) :
    duhamelWaveSol A hA hμ χ g t =
      ∫ s in (0 : ℝ)..t, sinPropagator A hA hμ (t - s) (χ s • g) :=
  rfl

@[simp]
theorem duhamelWaveSol_zero (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) {μ : ℝ}
    (hμ : A.HasUpperBound μ) (χ : ℝ → ℝ) (g : H) :
    duhamelWaveSol A hA hμ χ g 0 = 0 := by
  simp [duhamelWaveSol_def]

private lemma norm_sinPropagator_le_of_nonneg_le {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ T r : ℝ} (hμ : A.HasUpperBound μ) (hr0 : 0 ≤ r) (hrT : r ≤ T) :
    ‖sinPropagator A hA hμ r‖ ≤ T * Real.cosh (T * Real.sqrt (max μ 0)) := by
  refine (norm_sinPropagator_le hμ r).trans ?_
  have hT : 0 ≤ T := hr0.trans hrT
  rw [abs_of_nonneg hr0]
  refine mul_le_mul hrT (Real.cosh_le_cosh.mpr ?_) (Real.cosh_pos _).le hT
  rw [abs_of_nonneg (mul_nonneg hr0 (Real.sqrt_nonneg _)),
    abs_of_nonneg (mul_nonneg hT (Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_right hrT (Real.sqrt_nonneg _)

private lemma integrableOn_duhamel_integrand {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ : ℝ} (hμ : A.HasUpperBound μ) {χ : ℝ → ℝ} (hχ : IntegrableOn χ (Set.Ioi 0))
    (g : H) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ sinPropagator A hA hμ (t - s) (χ s • g)) (Set.Ioc 0 t) := by
  let M : ℝ := t * Real.cosh (t * Real.sqrt (max μ 0))
  have hM : 0 ≤ M := mul_nonneg ht (Real.cosh_pos _).le
  have hχ_Ioc : IntegrableOn χ (Set.Ioc 0 t) := hχ.mono_set Ioc_subset_Ioi_self
  have heq : EqOn (fun s ↦ sinPropagator A hA hμ (t - s) (χ s • g))
      (fun s ↦ χ s • sinPropagator A hA hμ (t - s) g) (Set.Ioc 0 t) := fun s _ ↦
    ContinuousLinearMap.map_smul_of_tower _ (χ s) g
  have hi : IntegrableOn (fun s ↦ χ s • sinPropagator A hA hμ (t - s) g) (Set.Ioc 0 t) := by
    refine (hχ_Ioc.norm.const_mul (M * ‖g‖)).mono' ?_ ?_
    · exact hχ_Ioc.aestronglyMeasurable.smul
        ((continuous_sinPropagator_apply (hA := hA) hμ g).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_smul, Real.norm_eq_abs]
      have hsin : ‖sinPropagator A hA hμ (t - s) g‖ ≤ M * ‖g‖ :=
        ((sinPropagator A hA hμ (t - s)).le_opNorm g).trans (mul_le_mul_of_nonneg_right
          (norm_sinPropagator_le_of_nonneg_le hμ (sub_nonneg.mpr hs.2) (sub_le_self t hs.1.le))
          (norm_nonneg g))
      calc |χ s| * ‖sinPropagator A hA hμ (t - s) g‖
          ≤ |χ s| * (M * ‖g‖) := mul_le_mul_of_nonneg_left hsin (abs_nonneg _)
        _ = M * ‖g‖ * ‖χ s‖ := by rw [Real.norm_eq_abs]; ring
  exact hi.congr_fun heq.symm measurableSet_Ioc

/-- Continuity on `[0, ∞)` of the inhomogeneous Duhamel wave integral `duhamelWaveSol` when
`χ ∈ L¹(0, ∞)`. -/
theorem continuousOn_duhamelWaveSol {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {μ : ℝ}
    (hμ : A.HasUpperBound μ) {χ : ℝ → ℝ} (hχ : IntegrableOn χ (Set.Ioi 0)) (g : H) :
    ContinuousOn (duhamelWaveSol A hA hμ χ g) (Set.Ici 0) := by
  intro t₀ ht₀
  let T : ℝ := t₀ + 1
  have hT : 0 ≤ T := by linarith [Set.mem_Ici.mp ht₀]
  let M : ℝ := T * Real.cosh (T * Real.sqrt (max μ 0))
  have hM : 0 ≤ M := mul_nonneg hT (Real.cosh_pos _).le
  let F : ℝ → ℝ → H := fun t s ↦
    (Set.Ioc 0 t).indicator (fun s ↦ sinPropagator A hA hμ (t - s) (χ s • g)) s
  have hF_eq : ∀ t ≥ (0 : ℝ), duhamelWaveSol A hA hμ χ g t = ∫ s in Set.Ioi 0, F t s := by
    intro t ht
    rw [duhamelWaveSol_def, intervalIntegral.integral_of_le ht]
    dsimp only [F]
    rw [setIntegral_indicator measurableSet_Ioc,
      show Set.Ioi (0 : ℝ) ∩ Set.Ioc 0 t = Set.Ioc 0 t from
        Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]
  have hev : ∀ᶠ t in 𝓝[Set.Ici 0] t₀, t ∈ Set.Icc 0 T :=
    eventually_nhdsWithin_iff.mpr <| Filter.Eventually.mono (Iio_mem_nhds (by linarith))
      fun t ht ht0 ↦ ⟨ht0, ht.le⟩
  have hlim : Tendsto (fun t ↦ ∫ s in Set.Ioi 0, F t s) (𝓝[Set.Ici 0] t₀)
      (𝓝 (∫ s in Set.Ioi 0, F t₀ s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun s ↦ M * ‖g‖ * |χ s|)
      (Eventually.mono hev fun t ht ↦ ?_) ?_ (hχ.norm.const_mul (M * ‖g‖)) ?_
    · exact ((hχ.aestronglyMeasurable.smul
          ((continuous_sinPropagator_apply (hA := hA) hμ g).comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable).congr
          (Eventually.of_forall fun s ↦
            (ContinuousLinearMap.map_smul_of_tower _ (χ s) g).symm)).indicator measurableSet_Ioc
    · refine Eventually.mono hev fun t ht ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      dsimp only [F]
      by_cases hs : s ∈ Set.Ioc 0 t
      · rw [Set.indicator_of_mem hs, ContinuousLinearMap.map_smul_of_tower, norm_smul,
          Real.norm_eq_abs]
        have hsin : ‖sinPropagator A hA hμ (t - s) g‖ ≤ M * ‖g‖ :=
          ((sinPropagator A hA hμ (t - s)).le_opNorm g).trans (mul_le_mul_of_nonneg_right
            (norm_sinPropagator_le_of_nonneg_le hμ (sub_nonneg.mpr hs.2)
              ((sub_le_self t hs.1.le).trans ht.2)) (norm_nonneg g))
        calc |χ s| * ‖sinPropagator A hA hμ (t - s) g‖
            ≤ |χ s| * (M * ‖g‖) := mul_le_mul_of_nonneg_left hsin (abs_nonneg _)
          _ = M * ‖g‖ * |χ s| := by ring
      · rw [Set.indicator_of_notMem hs, norm_zero]
        exact mul_nonneg (mul_nonneg hM (norm_nonneg g)) (abs_nonneg _)
    · have hne : ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), s ≠ t₀ := by
        rw [ae_iff]
        have hsub : {s : ℝ | ¬s ≠ t₀} ⊆ {t₀} := fun s hs ↦ by simpa using hs
        have h0_vol : (volume.restrict (Set.Ioi 0)) {t₀} = 0 :=
          le_antisymm ((Measure.restrict_apply_le _ {t₀}).trans (by simp)) (by simp)
        exact measure_mono_null hsub h0_vol
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with s (hs0 : 0 < s) hsne
      rcases lt_or_gt_of_ne hsne with hlt | hgt
      · have hmem : ∀ᶠ t in 𝓝[Set.Ici 0] t₀, s ∈ Set.Ioc 0 t :=
          eventually_nhdsWithin_of_eventually_nhds <|
            Filter.Eventually.mono (Ioi_mem_nhds hlt) fun t ht ↦ ⟨hs0, ht.le⟩
        have htend : Tendsto (fun t ↦ sinPropagator A hA hμ (t - s) (χ s • g))
            (𝓝[Set.Ici 0] t₀) (𝓝 (sinPropagator A hA hμ (t₀ - s) (χ s • g))) :=
          ((continuous_sinPropagator_apply (hA := hA) hμ (χ s • g)).comp
            (continuous_id.sub continuous_const)).continuousWithinAt
        have hFt0 : F t₀ s = sinPropagator A hA hμ (t₀ - s) (χ s • g) :=
          Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hs0, hlt.le⟩) _
        rw [hFt0]
        exact htend.congr' (Eventually.mono hmem fun t ht ↦ (Set.indicator_of_mem ht _).symm)
      · have hnot : ∀ᶠ t in 𝓝[Set.Ici 0] t₀, s ∉ Set.Ioc 0 t :=
          eventually_nhdsWithin_of_eventually_nhds <|
            Filter.Eventually.mono (Iio_mem_nhds hgt) fun t ht h ↦ not_lt_of_ge h.2 ht
        have hFt0 : F t₀ s = 0 :=
          Set.indicator_of_notMem (fun (h : s ∈ Set.Ioc 0 t₀) ↦ not_lt_of_ge h.2 hgt) _
        rw [hFt0]
        exact tendsto_const_nhds.congr'
          (Eventually.mono hnot fun t ht ↦ (Set.indicator_of_notMem ht _).symm)
  change Tendsto (duhamelWaveSol A hA hμ χ g) (𝓝[Set.Ici 0] t₀)
    (𝓝 (duhamelWaveSol A hA hμ χ g t₀))
  rw [hF_eq t₀ ht₀]
  exact hlim.congr' (Eventually.mono self_mem_nhdsWithin fun t ht ↦ (hF_eq t ht).symm)

/-- **Inhomogeneous mild wave identity**: for `χ ∈ L¹(0, ∞)` and `t ≥ 0`,
`∫₀ᵗ (t - s) u_χ(s) ds ∈ A.domain` and
`u_χ(t) = ∫₀ᵗ (t - s) (χ(s) g) ds + A ∫₀ᵗ (t - s) u_χ(s) ds`. -/
theorem duhamelWaveSol_mild_eq {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {μ : ℝ}
    (hμ : A.HasUpperBound μ) {χ : ℝ → ℝ} (hχ : IntegrableOn χ (Set.Ioi 0)) (g : H)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ hdom : (∫ s in (0 : ℝ)..t, (t - s) • duhamelWaveSol A hA hμ χ g s) ∈ A.domain,
      duhamelWaveSol A hA hμ χ g t =
        (∫ s in (0 : ℝ)..t, (t - s) • (χ s • g)) +
          A ⟨∫ s in (0 : ℝ)..t, (t - s) • duhamelWaveSol A hA hμ χ g s, hdom⟩ := by
  let u := duhamelWaveSol A hA hμ χ g
  let J : H := ∫ s in (0 : ℝ)..t, (t - s) • u s
  let F_rhs : H := ∫ s in (0 : ℝ)..t, (t - s) • (χ s • g)
  let S (h : ℝ) : H := ∫ σ in (0 : ℝ)..h, (h - σ) • sinPropagator A hA hμ σ g
  have hS_res (h : ℝ) (hh : 0 ≤ h) :
      A.resolvent (-Complex.I) ((-Complex.I) • S h - (sinPropagator A hA hμ h g - h • g)) =
        S h := by
    obtain ⟨hdom_h, heq_h⟩ := ((isMildWaveSol_iff A 0 g _).mp
      (isMildWaveSol_cos_add_sin hA hμ 0 g)).2 h hh
    have heq_sin : S h = ∫ σ in (0 : ℝ)..h,
        (h - σ) • (cosPropagator A hA hμ σ 0 + sinPropagator A hA hμ σ g) := by
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_; simp
    have hdom' : S h ∈ A.domain := by rwa [heq_sin]
    have hA_h : A ⟨S h, hdom'⟩ = sinPropagator A hA hμ h g - h • g := by
      have hsub : (⟨∫ σ in (0 : ℝ)..h,
          (h - σ) • (cosPropagator A hA hμ σ 0 + sinPropagator A hA hμ σ g), hdom_h⟩ :
          A.domain) = ⟨S h, hdom'⟩ := Subtype.ext heq_sin.symm
      rw [hsub] at heq_h
      have h0 : cosPropagator A hA hμ h 0 = 0 := by simp
      rw [h0, zero_add, zero_add] at heq_h
      exact eq_sub_of_add_eq' heq_h.symm
    rw [← hA_h]
    exact A.resolvent_smul_sub_apply hA.neg_I_mem_resolventSet ⟨S h, hdom'⟩
  let μ_t : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  let G : ℝ → ℝ → H := fun s τ ↦
    if τ < s then (t - s) • (χ τ • sinPropagator A hA hμ (s - τ) g) else 0
  have hG_int : Integrable (Function.uncurry G) (μ_t.prod μ_t) := by
    have hχ_t : IntegrableOn χ (Set.Ioc 0 t) := hχ.mono_set Ioc_subset_Ioi_self
    have hbd_prod : Integrable (fun p : ℝ × ℝ ↦ (t * (t * Real.cosh (t * Real.sqrt (max μ 0))) *
        ‖g‖) * |χ p.2|) (μ_t.prod μ_t) := by
      refine ((integrableOn_const (C := t * (t * Real.cosh (t * Real.sqrt (max μ 0))) * ‖g‖)
        (s := Set.Ioc 0 t) (hs := measure_Ioc_lt_top.ne)).mul_prod hχ_t.norm).congr ?_
      exact Eventually.of_forall fun p ↦ by simp [Real.norm_eq_abs]
    have hmeas_G : AEStronglyMeasurable (Function.uncurry G) (μ_t.prod μ_t) := by
      have hsin_cont : Continuous (fun p : ℝ × ℝ ↦ sinPropagator A hA hμ (p.1 - p.2) g) :=
        (continuous_sinPropagator_apply hμ g).comp (continuous_fst.sub continuous_snd)
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
          (t - p.1) • (χ p.2 • sinPropagator A hA hμ (p.1 - p.2) g)) (μ_t.prod μ_t) :=
        ((continuous_const.sub continuous_fst).aestronglyMeasurable).smul
          ((hχ_t.aestronglyMeasurable.comp_snd).smul hsin_cont.aestronglyMeasurable)
      exact h1.indicator (isOpen_lt continuous_snd continuous_fst).measurableSet |>.congr
        (Eventually.of_forall fun ⟨s, τ⟩ ↦ by
          by_cases hlt : τ < s <;> simp [G, hlt])
    refine hbd_prod.mono' hmeas_G ?_
    have hprod_eq : μ_t.prod μ_t = (volume.prod volume).restrict (Set.Ioc 0 t ×ˢ Set.Ioc 0 t) := by
      rw [← Measure.prod_restrict]
    rw [hprod_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with ⟨s, τ⟩ hp
    dsimp only [Function.uncurry_apply_pair, G]
    split_ifs with hlt
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hp.1.2), Real.norm_eq_abs]
      have hsin : ‖sinPropagator A hA hμ (s - τ) g‖ ≤
          t * Real.cosh (t * Real.sqrt (max μ 0)) * ‖g‖ :=
        ((sinPropagator A hA hμ (s - τ)).le_opNorm g).trans (mul_le_mul_of_nonneg_right
          (norm_sinPropagator_le_of_nonneg_le hμ (sub_nonneg.mpr hlt.le)
            (by linarith [hp.1.2, hp.2.1])) (norm_nonneg g))
      calc (t - s) * (|χ τ| * ‖sinPropagator A hA hμ (s - τ) g‖)
          ≤ t * (|χ τ| * (t * Real.cosh (t * Real.sqrt (max μ 0)) * ‖g‖)) :=
            mul_le_mul (sub_le_self t hp.1.1.le)
              (mul_le_mul_of_nonneg_left hsin (abs_nonneg _)) (by positivity) ht
        _ = (t * (t * Real.cosh (t * Real.sqrt (max μ 0))) * ‖g‖) * |χ τ| := by ring
    · rw [norm_zero]; exact mul_nonneg (by positivity) (abs_nonneg _)
  have hJ_swap : J = ∫ τ in Set.Ioc 0 t, χ τ • S (t - τ) := by
    have hJ1 : J = ∫ s in Set.Ioc 0 t, ∫ τ in Set.Ioc 0 t, G s τ := by
      change ∫ s in (0 : ℝ)..t, (t - s) • duhamelWaveSol A hA hμ χ g s = _
      rw [intervalIntegral.integral_of_le ht]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [duhamelWaveSol_def, ← intervalIntegral.integral_smul,
        intervalIntegral.integral_of_le hs.1.le]
      have h_eq_ind : EqOn (fun τ ↦ G s τ)
          ((Set.Ioc 0 s).indicator (fun τ ↦ (t - s) • (χ τ • sinPropagator A hA hμ (s - τ) g)))
          (Set.Ioc 0 t) := fun τ hτ ↦ by
        by_cases hlt : τ < s
        · have hm : τ ∈ Set.Ioc 0 s := ⟨hτ.1, hlt.le⟩
          simp [G, hlt, hm]
        · by_cases heq : τ = s
          · subst heq
            dsimp only
            have hG0 : G τ τ = 0 := by simp [G]
            rw [hG0]
            by_cases hmem : τ ∈ Set.Ioc 0 τ
            · rw [Set.indicator_of_mem hmem, sub_self, sinPropagator_zero,
                _root_.zero_apply, smul_zero, smul_zero]
            · rw [Set.indicator_of_notMem hmem]
          · have hnot : τ ∉ Set.Ioc 0 s := fun h ↦ hlt (lt_of_le_of_ne h.2 heq)
            simp [G, hlt, hnot]
      rw [setIntegral_congr_fun measurableSet_Ioc h_eq_ind,
        setIntegral_indicator measurableSet_Ioc,
        Set.Ioc_inter_Ioc, max_self, min_eq_right hs.2]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
      rw [ContinuousLinearMap.map_smul_of_tower]
    rw [hJ1, integral_integral_swap hG_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    have h_eq_ind : EqOn (fun s ↦ G s τ)
        ((Set.Ioc τ t).indicator (fun s ↦ χ τ • ((t - s) • sinPropagator A hA hμ (s - τ) g)))
        (Set.Ioc 0 t) := fun s hs ↦ by
      by_cases hlt : τ < s
      · have hm : s ∈ Set.Ioc τ t := ⟨hlt, hs.2⟩
        simp [G, hlt, hm, smul_comm (t - s) (χ τ)]
      · have hnot : s ∉ Set.Ioc τ t := fun h ↦ hlt h.1
        simp [G, hlt, hnot]
    rw [setIntegral_congr_fun measurableSet_Ioc h_eq_ind,
      setIntegral_indicator measurableSet_Ioc,
      Set.Ioc_inter_Ioc, max_eq_right hτ.1.le, min_self,
      ← intervalIntegral.integral_of_le hτ.2, intervalIntegral.integral_smul]
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_right
      (fun σ ↦ ((t - τ) - σ) • sinPropagator A hA hμ σ g) τ (a := τ) (b := t)
    simp only [sub_self] at hsub
    refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans hsub
    simp only [sub_sub_sub_cancel_right]
  have hint_S : IntegrableOn (fun τ ↦ χ τ • S (t - τ)) (Set.Ioc 0 t) := by
    have hχ_t : IntegrableOn χ (Set.Ioc 0 t) := hχ.mono_set Ioc_subset_Ioi_self
    have hS_cont : Continuous (fun τ ↦ S (t - τ)) := by
      have hc : Continuous (fun h ↦ ∫ σ in (0 : ℝ)..h, (h - σ) • sinPropagator A hA hμ σ g) := by
        have hid (h : ℝ) : (∫ σ in (0 : ℝ)..h, (h - σ) • sinPropagator A hA hμ σ g) =
            h • (∫ σ in (0 : ℝ)..h, sinPropagator A hA hμ σ g) -
              ∫ σ in (0 : ℝ)..h, σ • sinPropagator A hA hμ σ g := by
          have hi1 : IntervalIntegrable (fun σ ↦ h • sinPropagator A hA hμ σ g) volume 0 h :=
            ((continuous_sinPropagator_apply hμ g).const_smul h).intervalIntegrable 0 h
          have hi2 : IntervalIntegrable (fun σ ↦ σ • sinPropagator A hA hμ σ g) volume 0 h :=
            (continuous_id.smul (continuous_sinPropagator_apply hμ g)).intervalIntegrable 0 h
          simp_rw [sub_smul, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_smul]
        simp_rw [hid]
        exact (continuous_id.smul
          (intervalIntegral.continuous_primitive (fun a b ↦
            (continuous_sinPropagator_apply hμ g).intervalIntegrable a b) 0)).sub
          (intervalIntegral.continuous_primitive (fun a b ↦
            (continuous_id.smul (continuous_sinPropagator_apply hμ g)).intervalIntegrable a b) 0)
      exact hc.comp (continuous_const.sub continuous_id)
    let K_S : ℝ := t * (t * (t * Real.cosh (t * Real.sqrt (max μ 0)) * ‖g‖))
    have hM_S : ∀ τ ∈ Set.Ioc 0 t, ‖S (t - τ)‖ ≤ K_S := by
      intro τ hτ
      have hτ0 : 0 ≤ t - τ := sub_nonneg.mpr hτ.2
      dsimp only [S]
      rw [intervalIntegral.integral_of_le hτ0]
      calc ‖∫ σ in Set.Ioc 0 (t - τ), ((t - τ) - σ) • sinPropagator A hA hμ σ g‖
          ≤ ∫ σ in Set.Ioc 0 (t - τ), ‖((t - τ) - σ) • sinPropagator A hA hμ σ g‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Set.Ioc 0 (t - τ), (t * (t * Real.cosh (t * Real.sqrt (max μ 0)) * ‖g‖)) := by
            refine setIntegral_mono_on ?_
              (integrableOn_const (C := t * (t * Real.cosh (t * Real.sqrt (max μ 0)) * ‖g‖))
                (s := Set.Ioc 0 (t - τ)) (μ := volume) (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun σ hσ ↦ ?_
            · exact (((continuous_const.sub continuous_id).smul
                (continuous_sinPropagator_apply hμ g)).continuousOn.integrableOn_Icc.mono_set
                Ioc_subset_Icc_self).norm
            · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hσ.2)]
              have hsin : ‖sinPropagator A hA hμ σ g‖ ≤
                  t * Real.cosh (t * Real.sqrt (max μ 0)) * ‖g‖ :=
                ((sinPropagator A hA hμ σ).le_opNorm g).trans
                  (mul_le_mul_of_nonneg_right (norm_sinPropagator_le_of_nonneg_le hμ hσ.1.le
                    (by linarith [hσ.2, hτ.1])) (norm_nonneg g))
              exact mul_le_mul (by linarith [hσ.1, hτ.1]) hsin (norm_nonneg _) ht
        _ ≤ K_S := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal hτ0]
            exact mul_le_mul_of_nonneg_right (sub_le_self t hτ.1.le) (by positivity)
    refine (hχ_t.norm.const_mul K_S).mono'
      (hχ_t.aestronglyMeasurable.smul hS_cont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    rw [norm_smul, Real.norm_eq_abs]
    calc |χ τ| * ‖S (t - τ)‖ ≤ |χ τ| * K_S :=
          mul_le_mul_of_nonneg_left (hM_S τ hτ) (abs_nonneg _)
      _ = K_S * ‖χ τ‖ := by rw [Real.norm_eq_abs]; ring
  have hint_sin : IntegrableOn (fun τ ↦ χ τ • sinPropagator A hA hμ (t - τ) g) (Set.Ioc 0 t) := by
    refine (integrableOn_duhamel_integrand (hA := hA) hμ hχ g ht).congr_fun
      (fun τ _ ↦ ContinuousLinearMap.map_smul_of_tower _ (χ τ) g) measurableSet_Ioc
  have hint_lin : IntegrableOn (fun τ ↦ χ τ • ((t - τ) • g)) (Set.Ioc 0 t) := by
    have hχ_t : IntegrableOn χ (Set.Ioc 0 t) := hχ.mono_set Ioc_subset_Ioi_self
    refine (hχ_t.norm.const_mul (t * ‖g‖)).mono'
      (hχ_t.aestronglyMeasurable.smul ((continuous_const.sub continuous_id).smul
        continuous_const).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.mpr hτ.2)]
    calc |χ τ| * ((t - τ) * ‖g‖) ≤ |χ τ| * (t * ‖g‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sub_le_self t hτ.1.le)
            (norm_nonneg g)) (abs_nonneg _)
      _ = t * ‖g‖ * ‖χ τ‖ := by rw [Real.norm_eq_abs]; ring
  have hF_rhs_eq : F_rhs = ∫ τ in Set.Ioc 0 t, χ τ • ((t - τ) • g) := by
    dsimp only [F_rhs]; rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ smul_comm _ _ _
  have hu_eq : u t = ∫ τ in Set.Ioc 0 t, χ τ • sinPropagator A hA hμ (t - τ) g := by
    dsimp only [u]; rw [duhamelWaveSol_def, intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦
      ContinuousLinearMap.map_smul_of_tower _ (χ τ) g
  have hres_J : A.resolvent (-Complex.I) ((-Complex.I) • J - (u t - F_rhs)) = J := by
    have hint_negIS : IntegrableOn (fun τ ↦ (-Complex.I) • (χ τ • S (t - τ))) (Set.Ioc 0 t) :=
      hint_S.smul (-Complex.I)
    have hint_diff0 : IntegrableOn (fun τ ↦
        χ τ • sinPropagator A hA hμ (t - τ) g - χ τ • ((t - τ) • g)) (Set.Ioc 0 t) :=
      hint_sin.sub hint_lin
    have hint_all : IntegrableOn (fun τ ↦
        χ τ • ((-Complex.I) • S (t - τ) - (sinPropagator A hA hμ (t - τ) g - (t - τ) • g)))
        (Set.Ioc 0 t) := by
      refine (hint_negIS.sub hint_diff0).congr_fun (fun τ _ ↦ ?_) measurableSet_Ioc
      dsimp only [Pi.sub_apply]
      rw [smul_sub, smul_sub, smul_comm (χ τ) (-Complex.I)]
    have h1 : (-Complex.I) • J - (u t - F_rhs) = ∫ τ in Set.Ioc 0 t,
        χ τ • ((-Complex.I) • S (t - τ) - (sinPropagator A hA hμ (t - τ) g - (t - τ) • g)) := by
      rw [hJ_swap, hu_eq, hF_rhs_eq, ← integral_smul, ← integral_sub hint_sin hint_lin,
        ← integral_sub hint_negIS hint_diff0]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
      rw [smul_sub, smul_sub, smul_comm (χ τ) (-Complex.I)]
    have h_comm := (A.resolvent (-Complex.I)).integral_comp_comm hint_all
    rw [h1, ← h_comm, hJ_swap]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    rw [ContinuousLinearMap.map_smul_of_tower, hS_res (t - τ) (sub_nonneg.mpr hτ.2)]
  have hdom : J ∈ A.domain := by
    rw [← hres_J]; exact resolvent_mem_domain hA.neg_I_mem_resolventSet _
  refine ⟨hdom, ?_⟩
  have hA_J := apply_resolvent hA.neg_I_mem_resolventSet ((-Complex.I) • J - (u t - F_rhs))
  have hsub : (⟨A.resolvent (-Complex.I) ((-Complex.I) • J - (u t - F_rhs)),
      resolvent_mem_domain hA.neg_I_mem_resolventSet _⟩ : A.domain) = ⟨J, hdom⟩ :=
    Subtype.ext hres_J
  rw [hsub, hres_J] at hA_J
  change u t = F_rhs + A ⟨J, hdom⟩
  have hA_J' : A ⟨J, hdom⟩ = u t - F_rhs := by
    rw [hA_J]; module
  rw [hA_J']; abel

/-- **Dirac-delta approximation of the sine propagator**: for any approximate identity
`χ : ℝ → ℝ → ℝ` on `(0, ∞)` with vanishing first moment `∫₀^∞ s χ_τ(s) ds → 0`, the Duhamel wave
integrals `duhamelWaveSol A hA hμ (χ τ) g t` converge strongly to `Sin_A(t) g` as `τ → 0⁺`. -/
theorem tendsto_duhamelWaveSol_of_approxIdentity {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ : ℝ} (hμ : A.HasUpperBound μ) {χ : ℝ → ℝ → ℝ}
    (hχ_nn : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ s ≥ 0, 0 ≤ χ τ s)
    (hχ_int : ∀ᶠ τ in 𝓝[>] (0 : ℝ), IntegrableOn (χ τ) (Set.Ioi 0))
    (hχ_one : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∫ s in Set.Ioi 0, χ τ s = 1)
    (hχ_mom : ∀ᶠ τ in 𝓝[>] (0 : ℝ), IntegrableOn (fun s ↦ s * χ τ s) (Set.Ioi 0))
    (hχ_lim : Tendsto (fun τ ↦ ∫ s in Set.Ioi 0, s * χ τ s) (𝓝[>] 0) (𝓝 0))
    (g : H) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun τ ↦ ‖sinPropagator A hA hμ t g - duhamelWaveSol A hA hμ (χ τ) g t‖)
      (𝓝[>] 0) (𝓝 0) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp
    (continuous_sinPropagator_apply (hA := hA) hμ g).continuousAt (ε / 2) (half_pos hε)
  set δ : ℝ := min (t / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos ht_pos) (half_pos hδ₀_pos)
  have hδ_lt : δ < t := (min_le_left _ _).trans_lt (half_lt_self ht_pos)
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)
  let M : ℝ := 2 * (t * Real.cosh (t * Real.sqrt (max μ 0))) * ‖g‖
  have hM : 0 ≤ M := by positivity
  let C : ℝ := ‖sinPropagator A hA hμ t g‖ * t⁻¹ + M * δ⁻¹
  have hC : 0 ≤ C := by positivity
  have hmom_small : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      C * ∫ s in Set.Ioi 0, s * χ τ s < ε / 2 := by
    have hlim' := hχ_lim.const_mul C
    rw [mul_zero] at hlim'
    exact hlim' (Iio_mem_nhds (half_pos hε))
  filter_upwards [hχ_nn, hχ_int, hχ_one, hχ_mom, hmom_small] with τ hnn hint hone hmom hmom_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hint_t : IntegrableOn (χ τ) (Set.Ioc 0 t) := hint.mono_set Ioc_subset_Ioi_self
  have hsplit_1 : (1 : ℝ) - ∫ s in Set.Ioc 0 t, χ τ s = ∫ s in Set.Ioi t, χ τ s := by
    have h_disj : Disjoint (Set.Ioc 0 t) (Set.Ioi t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    rw [← hone, ← Set.Ioc_union_Ioi_eq_Ioi ht_pos.le,
      setIntegral_union h_disj measurableSet_Ioi hint_t
        (hint.mono_set (Set.Ioi_subset_Ioi ht_pos.le))]
    ring
  have hint1 : IntegrableOn (fun s ↦ χ τ s • sinPropagator A hA hμ t g) (Set.Ioc 0 t) :=
    hint_t.smul_const _
  have hint2 : IntegrableOn (fun s ↦ χ τ s • sinPropagator A hA hμ (t - s) g) (Set.Ioc 0 t) :=
    (integrableOn_duhamel_integrand hμ hint g ht_pos.le).congr_fun
      (fun s _ ↦ ContinuousLinearMap.map_smul_of_tower _ (χ τ s) g) measurableSet_Ioc
  have hint_diff : IntegrableOn (fun s ↦ χ τ s • (sinPropagator A hA hμ t g -
      sinPropagator A hA hμ (t - s) g)) (Set.Ioc 0 t) :=
    (hint1.sub hint2).congr_fun (fun s _ ↦ (smul_sub (χ τ s) _ _).symm) measurableSet_Ioc
  have hsplit_main : sinPropagator A hA hμ t g - duhamelWaveSol A hA hμ (χ τ) g t =
      (1 - ∫ s in Set.Ioc 0 t, χ τ s) • sinPropagator A hA hμ t g +
        ∫ s in Set.Ioc 0 t, χ τ s • (sinPropagator A hA hμ t g -
          sinPropagator A hA hμ (t - s) g) := by
    rw [sub_smul, one_smul, duhamelWaveSol_def, intervalIntegral.integral_of_le ht_pos.le]
    have h_duhamel : ∫ s in Set.Ioc 0 t, sinPropagator A hA hμ (t - s) (χ τ s • g) =
        ∫ s in Set.Ioc 0 t, χ τ s • sinPropagator A hA hμ (t - s) g :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
        ContinuousLinearMap.map_smul_of_tower _ (χ τ s) g
    have h_diff_eq : ∫ s in Set.Ioc 0 t, χ τ s • (sinPropagator A hA hμ t g -
          sinPropagator A hA hμ (t - s) g) =
        (∫ s in Set.Ioc 0 t, χ τ s • sinPropagator A hA hμ t g) -
          ∫ s in Set.Ioc 0 t, χ τ s • sinPropagator A hA hμ (t - s) g := by
      rw [← integral_sub hint1 hint2]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ smul_sub (χ τ s) _ _
    rw [h_duhamel, h_diff_eq, ← integral_smul_const]
    abel
  have h_markov {a : ℝ} (ha : 0 < a) :
      ∫ s in Set.Ioi a, χ τ s ≤ a⁻¹ * ∫ s in Set.Ioi 0, s * χ τ s := by
    have h1 : IntegrableOn (fun s ↦ a⁻¹ * (s * χ τ s)) (Set.Ioi a) :=
      (hmom.mono_set (Set.Ioi_subset_Ioi ha.le)).const_mul a⁻¹
    calc ∫ s in Set.Ioi a, χ τ s
        ≤ ∫ s in Set.Ioi a, a⁻¹ * (s * χ τ s) := by
          refine setIntegral_mono_on (hint.mono_set (Set.Ioi_subset_Ioi ha.le)) h1
            measurableSet_Ioi fun s (hs : a < s) ↦ ?_
          rw [← mul_assoc]
          have h1s : 1 ≤ a⁻¹ * s := by
            rw [inv_mul_eq_div, one_le_div ha]; exact hs.le
          exact le_mul_of_one_le_left (hnn s (ha.trans hs).le) h1s
      _ = a⁻¹ * ∫ s in Set.Ioi a, s * χ τ s := integral_const_mul _ _
      _ ≤ a⁻¹ * ∫ s in Set.Ioi 0, s * χ τ s := by
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hmom ?_
            (Eventually.of_forall (Set.Ioi_subset_Ioi ha.le))) (inv_nonneg.mpr ha.le)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
          exact mul_nonneg hs.le (hnn s hs.le)
  have htail1 : ‖(1 - ∫ s in Set.Ioc 0 t, χ τ s) • sinPropagator A hA hμ t g‖ ≤
      (‖sinPropagator A hA hμ t g‖ * t⁻¹) * ∫ s in Set.Ioi 0, s * χ τ s := by
    rw [norm_smul, hsplit_1, Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi
      fun s (hs : t < s) ↦ hnn s (ht_pos.trans hs).le)]
    calc (∫ s in Set.Ioi t, χ τ s) * ‖sinPropagator A hA hμ t g‖
        ≤ (t⁻¹ * ∫ s in Set.Ioi 0, s * χ τ s) * ‖sinPropagator A hA hμ t g‖ :=
          mul_le_mul_of_nonneg_right (h_markov ht_pos) (norm_nonneg _)
      _ = (‖sinPropagator A hA hμ t g‖ * t⁻¹) * ∫ s in Set.Ioi 0, s * χ τ s := by ring
  have hsplit_Ioc : ∫ s in Set.Ioc 0 t, χ τ s • (sinPropagator A hA hμ t g -
        sinPropagator A hA hμ (t - s) g) =
      (∫ s in Set.Ioc 0 δ, χ τ s • (sinPropagator A hA hμ t g -
        sinPropagator A hA hμ (t - s) g)) +
      (∫ s in Set.Ioc δ t, χ τ s • (sinPropagator A hA hμ t g -
        sinPropagator A hA hμ (t - s) g)) := by
    have h_disj_δ : Disjoint (Set.Ioc 0 δ) (Set.Ioc δ t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    rw [← Set.Ioc_union_Ioc_eq_Ioc hδ_pos.le hδ_lt.le,
      setIntegral_union h_disj_δ measurableSet_Ioc
        (hint_diff.mono_set (Set.Ioc_subset_Ioc_right hδ_lt.le))
        (hint_diff.mono_set (Set.Ioc_subset_Ioc_left hδ_pos.le))]
  have hleft_bd : ‖∫ s in Set.Ioc 0 δ, χ τ s • (sinPropagator A hA hμ t g -
      sinPropagator A hA hμ (t - s) g)‖ ≤ ε / 2 := by
    calc ‖∫ s in Set.Ioc 0 δ, χ τ s • (sinPropagator A hA hμ t g -
            sinPropagator A hA hμ (t - s) g)‖
        ≤ ∫ s in Set.Ioc 0 δ, ‖χ τ s • (sinPropagator A hA hμ t g -
            sinPropagator A hA hμ (t - s) g)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Set.Ioc 0 δ, (ε / 2) * χ τ s := by
          refine setIntegral_mono_on (hint_diff.mono_set (Set.Ioc_subset_Ioc_right hδ_lt.le)).norm
            ((hint.mono_set Set.Ioc_subset_Ioi_self).const_mul (ε / 2))
            measurableSet_Ioc fun s hs ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hnn s hs.1.le)]
          have hdist : dist (t - s) t < δ₀ := by
            rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hs.1]
            exact lt_of_le_of_lt hs.2 hδ_lt_δ₀
          have hnorm := (hδ₀ hdist).le
          rw [dist_eq_norm, norm_sub_rev] at hnorm
          exact (mul_le_mul_of_nonneg_left hnorm (hnn s hs.1.le)).trans_eq (mul_comm _ _)
      _ = (ε / 2) * ∫ s in Set.Ioc 0 δ, χ τ s := integral_const_mul _ _
      _ ≤ (ε / 2) * ∫ s in Set.Ioi 0, χ τ s := by
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hint ?_
            Ioc_subset_Ioi_self.eventuallySubset) (half_pos hε).le
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact hnn s hs.le
      _ = ε / 2 := by rw [hone, mul_one]
  have hright_bd : ‖∫ s in Set.Ioc δ t, χ τ s • (sinPropagator A hA hμ t g -
      sinPropagator A hA hμ (t - s) g)‖ ≤ (M * δ⁻¹) * ∫ s in Set.Ioi 0, s * χ τ s := by
    have hint_M : IntegrableOn (fun s ↦ M * χ τ s) (Set.Ioc δ t) :=
      (hint.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hδ_pos.le))).const_mul M
    have h1 : ‖∫ s in Set.Ioc δ t, χ τ s • (sinPropagator A hA hμ t g -
        sinPropagator A hA hμ (t - s) g)‖ ≤ ∫ s in Set.Ioc δ t, M * χ τ s := by
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        (hint_diff.mono_set (Set.Ioc_subset_Ioc_left hδ_pos.le)).norm hint_M
        measurableSet_Ioc fun s hs ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (hnn s (hδ_pos.trans hs.1).le)]
      have hbd1 : ‖sinPropagator A hA hμ t g‖ ≤ (t * Real.cosh (t * Real.sqrt (max μ 0))) * ‖g‖ :=
        ((sinPropagator A hA hμ t).le_opNorm g).trans (mul_le_mul_of_nonneg_right
          (norm_sinPropagator_le_of_nonneg_le hμ ht_pos.le le_rfl) (norm_nonneg g))
      have hbd2 : ‖sinPropagator A hA hμ (t - s) g‖ ≤
          (t * Real.cosh (t * Real.sqrt (max μ 0))) * ‖g‖ :=
        ((sinPropagator A hA hμ (t - s)).le_opNorm g).trans (mul_le_mul_of_nonneg_right
          (norm_sinPropagator_le_of_nonneg_le hμ (sub_nonneg.mpr hs.2)
            (sub_le_self t (hδ_pos.trans hs.1).le)) (norm_nonneg g))
      have hdiff_bd : ‖sinPropagator A hA hμ t g - sinPropagator A hA hμ (t - s) g‖ ≤ M := by
        dsimp only [M]; exact (norm_sub_le _ _).trans (by linarith)
      exact (mul_le_mul_of_nonneg_left hdiff_bd (hnn s (hδ_pos.trans hs.1).le)).trans_eq
        (mul_comm _ _)
    have h2 : ∫ s in Set.Ioc δ t, χ τ s ≤ ∫ s in Set.Ioi δ, χ τ s :=
      setIntegral_mono_set (hint.mono_set (Set.Ioi_subset_Ioi hδ_pos.le))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
            exact hnn s (hδ_pos.trans hs).le)
        Set.Ioc_subset_Ioi_self.eventuallySubset
    calc ‖∫ s in Set.Ioc δ t, χ τ s • (sinPropagator A hA hμ t g -
            sinPropagator A hA hμ (t - s) g)‖
        ≤ M * ∫ s in Set.Ioc δ t, χ τ s := by rwa [integral_const_mul] at h1
      _ ≤ M * ∫ s in Set.Ioi δ, χ τ s := mul_le_mul_of_nonneg_left h2 hM
      _ ≤ M * (δ⁻¹ * ∫ s in Set.Ioi 0, s * χ τ s) :=
          mul_le_mul_of_nonneg_left (h_markov hδ_pos) hM
      _ = (M * δ⁻¹) * ∫ s in Set.Ioi 0, s * χ τ s := by ring
  have htri_main : ‖sinPropagator A hA hμ t g - duhamelWaveSol A hA hμ (χ τ) g t‖ ≤
      ‖(1 - ∫ s in Set.Ioc 0 t, χ τ s) • sinPropagator A hA hμ t g‖ +
        (‖∫ s in Set.Ioc 0 δ, χ τ s • (sinPropagator A hA hμ t g -
          sinPropagator A hA hμ (t - s) g)‖ +
        ‖∫ s in Set.Ioc δ t, χ τ s • (sinPropagator A hA hμ t g -
          sinPropagator A hA hμ (t - s) g)‖) := by
    rw [hsplit_main, hsplit_Ioc]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  calc ‖sinPropagator A hA hμ t g - duhamelWaveSol A hA hμ (χ τ) g t‖
      ≤ ε / 2 + C * ∫ s in Set.Ioi 0, s * χ τ s := by
          refine htri_main.trans ?_; dsimp only [C]; linarith
    _ < ε / 2 + ε / 2 := add_lt_add_right hmom_lt (ε / 2)
    _ = ε := add_halves ε

/-- Canonical rectangular approximate identity `τ⁻¹ • 1_{[0, τ]}` on `(0, ∞)`. -/
def rectApproxKernel (τ s : ℝ) : ℝ :=
  τ⁻¹ * Set.indicator (Set.Icc 0 τ) (fun _ ↦ 1) s

/-- Canonical exponential approximate identity `τ⁻¹ exp(-s / τ)` on `(0, ∞)`. -/
def expApproxKernel (τ s : ℝ) : ℝ :=
  τ⁻¹ * Real.exp (-s / τ)

/-- Dirac-delta approximation of `Sin_A(t) g` by the rectangular approximate identity
`rectApproxKernel`. -/
theorem tendsto_duhamelWaveSol_rectApproxKernel {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ : ℝ} (hμ : A.HasUpperBound μ) (g : H) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun τ ↦ ‖sinPropagator A hA hμ t g -
        duhamelWaveSol A hA hμ (rectApproxKernel τ) g t‖)
      (𝓝[>] 0) (𝓝 0) := by
  have hnn : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ s ≥ 0, 0 ≤ rectApproxKernel τ s :=
    eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun τ hτ s _ ↦ by
      dsimp only [rectApproxKernel]
      exact mul_nonneg (inv_nonneg.mpr (Set.mem_Ioi.mp hτ).le)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s)
  have hint : ∀ᶠ τ in 𝓝[>] (0 : ℝ), IntegrableOn (rectApproxKernel τ) (Set.Ioi 0) :=
    eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun τ _ ↦ by
      unfold rectApproxKernel
      have h1 : IntegrableOn (Set.indicator (Set.Icc 0 τ) (fun _ ↦ (1 : ℝ))) (Set.Ioi 0) :=
        ((integrableOn_const (C := (1 : ℝ)) (s := Set.Icc 0 τ)
          (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).integrableOn
      exact h1.const_mul τ⁻¹
  have hone : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∫ s in Set.Ioi 0, rectApproxKernel τ s = 1 :=
    eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun τ (hτ : 0 < τ) ↦ by
      dsimp only [rectApproxKernel]
      have h_inter : Set.Ioi (0 : ℝ) ∩ Set.Icc 0 τ = Set.Ioc 0 τ := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.le, h2⟩⟩
      rw [integral_const_mul, setIntegral_indicator measurableSet_Icc,
        h_inter, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hτ.le,
        inv_mul_cancel₀ hτ.ne']
  have hmom : ∀ᶠ τ in 𝓝[>] (0 : ℝ), IntegrableOn (fun s ↦ s * rectApproxKernel τ s) (Set.Ioi 0) :=
    eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun τ _ ↦ by
      dsimp only [rectApproxKernel]
      have h1 : IntegrableOn (fun s ↦ s * τ⁻¹) (Set.Icc 0 τ) :=
        (continuous_id.mul continuous_const).integrableOn_Icc
      have heq : EqOn (fun s ↦ s * (τ⁻¹ * Set.indicator (Set.Icc 0 τ) (fun _ ↦ (1 : ℝ)) s))
          (Set.indicator (Set.Icc 0 τ) (fun s ↦ s * τ⁻¹)) (Set.Ioi 0) := fun s _ ↦ by
        by_cases hs : s ∈ Set.Icc 0 τ <;> simp [hs]
      exact (((h1.integrable_indicator measurableSet_Icc).integrableOn).congr_fun heq.symm
        measurableSet_Ioi)
  have hlim : Tendsto (fun τ ↦ ∫ s in Set.Ioi 0, s * rectApproxKernel τ s) (𝓝[>] 0) (𝓝 0) := by
    have hval : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∫ s in Set.Ioi 0, s * rectApproxKernel τ s = τ / 2 :=
      eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun τ (hτ : 0 < τ) ↦ by
        dsimp only [rectApproxKernel]
        have h_inter : Set.Ioi (0 : ℝ) ∩ Set.Icc 0 τ = Set.Ioc 0 τ := by
          ext s; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
          exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.le, h2⟩⟩
        have heq : EqOn (fun s ↦ s * (τ⁻¹ * Set.indicator (Set.Icc 0 τ) (fun _ ↦ (1 : ℝ)) s))
            (Set.indicator (Set.Icc 0 τ) (fun s ↦ τ⁻¹ * s)) (Set.Ioi 0) := fun s _ ↦ by
          by_cases hs : s ∈ Set.Icc 0 τ <;> simp [hs, mul_comm]
        rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Icc,
          h_inter, ← intervalIntegral.integral_of_le hτ.le,
          intervalIntegral.integral_const_mul, integral_id, zero_pow two_ne_zero, sub_zero]
        field_simp [hτ.ne']
    have h0_cont : Continuous (fun τ : ℝ ↦ τ / 2) := continuous_id.div_const 2
    have h0_lim : Tendsto (fun τ : ℝ ↦ τ / 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (h0_cont.continuousAt (x := (0 : ℝ)))
    exact h0_lim.congr' (Eventually.mono hval fun _ h ↦ h.symm)
  exact tendsto_duhamelWaveSol_of_approxIdentity hμ hnn hint hone hmom hlim g ht

/-- Dirac-delta approximation of `Sin_A(t) g` by the exponential approximate identity
`expApproxKernel`. -/
theorem tendsto_duhamelWaveSol_expApproxKernel {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ : ℝ} (hμ : A.HasUpperBound μ) (g : H) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun τ ↦ ‖sinPropagator A hA hμ t g -
        duhamelWaveSol A hA hμ (expApproxKernel τ) g t‖)
      (𝓝[>] 0) (𝓝 0) := by
  have hnn : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ s ≥ 0, 0 ≤ expApproxKernel τ s :=
    eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun τ (hτ : 0 < τ) s _ ↦
      mul_nonneg (inv_nonneg.mpr hτ.le) (Real.exp_pos _).le
  have hint : ∀ᶠ τ in 𝓝[>] (0 : ℝ), IntegrableOn (expApproxKernel τ) (Set.Ioi 0) :=
    eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun τ (hτ : 0 < τ) ↦ by
      have heq : expApproxKernel τ = fun s ↦ τ⁻¹ * Real.exp (-τ⁻¹ * s) := by
        ext s; simp [expApproxKernel, div_eq_mul_inv, mul_comm s τ⁻¹]
      rw [heq]; exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hτ)) 0).const_mul τ⁻¹
  have hone : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∫ s in Set.Ioi 0, expApproxKernel τ s = 1 :=
    eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun τ (hτ : 0 < τ) ↦ by
      have heq : (fun s ↦ expApproxKernel τ s) = fun s ↦ τ⁻¹ * Real.exp (-τ⁻¹ * s) := by
        ext s; simp [expApproxKernel, div_eq_mul_inv, mul_comm s τ⁻¹]
      rw [heq, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hτ)) 0]
      simp [hτ.ne']
  have hmom : ∀ᶠ τ in 𝓝[>] (0 : ℝ), IntegrableOn (fun s ↦ s * expApproxKernel τ s) (Set.Ioi 0) :=
    eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun τ (hτ : 0 < τ) ↦ by
      have heq : (fun s ↦ s * expApproxKernel τ s) =
          fun s ↦ τ⁻¹ * (s * Real.exp (-τ⁻¹ * s)) := by
        ext s; simp [expApproxKernel, div_eq_mul_inv, mul_comm s τ⁻¹, mul_left_comm]
      rw [heq]; exact (integrableOn_mul_exp_neg_mul_Ioi (inv_pos.mpr hτ)).const_mul τ⁻¹
  have hlim : Tendsto (fun τ ↦ ∫ s in Set.Ioi 0, s * expApproxKernel τ s) (𝓝[>] 0) (𝓝 0) := by
    have hval : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∫ s in Set.Ioi 0, s * expApproxKernel τ s = τ :=
      eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun τ (hτ : 0 < τ) ↦ by
        have heq : (fun s ↦ s * expApproxKernel τ s) =
            fun s ↦ τ⁻¹ * (s * Real.exp (-τ⁻¹ * s)) := by
          ext s; simp [expApproxKernel, div_eq_mul_inv, mul_comm s τ⁻¹, mul_left_comm]
        rw [heq, integral_const_mul, integral_mul_exp_neg_mul_Ioi (inv_pos.mpr hτ), inv_pow,
          inv_inv]
        field_simp [hτ.ne']
    exact (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt).congr'
      (Eventually.mono hval fun _ h ↦ h.symm)
  exact tendsto_duhamelWaveSol_of_approxIdentity hμ hnn hint hone hmom hlim g ht

end DuhamelWave

end LinearPMap

end
