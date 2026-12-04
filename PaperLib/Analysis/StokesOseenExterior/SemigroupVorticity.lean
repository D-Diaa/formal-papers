/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.ExteriorCutoff

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rotating Semigroup Momentum Identity and Vorticity Representation

This module builds on the whole-space exterior cutoff solution of `ExteriorCutoff` and the
rotating heat semigroup of `RotSemigroup` to establish:
1. Extension of the whole-space distributional rotating Oseen momentum identity to the
   divergence-free test field `V_t = rotHeatReal om t (curlReal φ)` (`t > 0`).
2. The rotating-semigroup vorticity field `vorticityField om s F`, its local integrability
   on every ball `ball 0 M`, its far-field $O(\|y\|^{-2})$ decay, and the curl-vorticity
   duality identity $\int u \cdot (\nabla \times \varphi) = \int \tilde{\zeta} \cdot \varphi$.
-/

@[expose] public section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open PaperLib.Analysis.StokesOseenExterior
open scoped ContDiff ENNReal

private lemma contDiff_and_hasCompactSupport_toLp {φ : Euclid3 → Fin 3 → ℝ}
    (hφ : ∀ j : Fin 3, IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) (fun y ↦ φ y j)) :
    ContDiff ℝ ∞ (fun y ↦ WithLp.toLp 2 (φ y)) ∧
      HasCompactSupport (fun y ↦ WithLp.toLp 2 (φ y)) := by
  refine ⟨(contDiff_piLp 2).2 fun j ↦ (hφ j).2.1, ?_⟩
  have hsub : tsupport (fun y ↦ WithLp.toLp 2 (φ y)) ⊆ ⋃ j : Fin 3, tsupport (fun y ↦ φ y j) := by
    refine closure_minimal (fun y hy ↦ ?_) (isClosed_iUnion_of_finite fun j ↦ isClosed_tsupport _)
    by_contra hmem; simp only [mem_iUnion, not_exists] at hmem; apply hy
    ext j; exact image_eq_zero_of_notMem_tsupport (f := fun y ↦ φ y j) (hmem j)
  exact (isCompact_iUnion fun j ↦ (hφ j).1).of_isClosed_subset (isClosed_tsupport _) hsub

private lemma continuous_rotE1_mul_snd (om : ℝ) :
    Continuous (fun p : ℝ × Euclid3 ↦ rotE1 (om * p.1) p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  fin_cases j
  · change Continuous (fun p : ℝ × Euclid3 ↦ rotE1 (om * p.1) p.2 0)
    simp only [rotE1_zero]
    exact (EuclideanSpace.proj (𝕜 := ℝ) 0 : Euclid3 →L[ℝ] ℝ).continuous.comp continuous_snd
  · change Continuous (fun p : ℝ × Euclid3 ↦ rotE1 (om * p.1) p.2 1)
    simp only [rotE1_one]
    exact ((Real.continuous_cos.comp (continuous_const.mul continuous_fst)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) 1 : Euclid3 →L[ℝ] ℝ).continuous.comp continuous_snd)).sub
      ((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) 2 : Euclid3 →L[ℝ] ℝ).continuous.comp continuous_snd))
  · change Continuous (fun p : ℝ × Euclid3 ↦ rotE1 (om * p.1) p.2 2)
    simp only [rotE1_two]
    exact ((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) 1 : Euclid3 →L[ℝ] ℝ).continuous.comp continuous_snd)).add
      ((Real.continuous_cos.comp (continuous_const.mul continuous_fst)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) 2 : Euclid3 →L[ℝ] ℝ).continuous.comp continuous_snd))

private lemma continuousOn_gradHeatKernel3_pair :
    ContinuousOn (fun p : ℝ × Euclid3 ↦ gradHeatKernel3 p.1 p.2) (Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have ht_c : ContinuousOn (fun p : ℝ × Euclid3 ↦ p.1) (Ioi (0 : ℝ) ×ˢ Set.univ) :=
    continuous_fst.continuousOn
  have harg : ContinuousOn (fun p : ℝ × Euclid3 ↦ p.2) (Ioi (0 : ℝ) ×ˢ Set.univ) :=
    continuous_snd.continuousOn
  have h4pi : ContinuousOn (fun p : ℝ × Euclid3 ↦ 4 * Real.pi * p.1) (Ioi (0 : ℝ) ×ˢ Set.univ) :=
    continuousOn_const.mul ht_c
  have h4t : ContinuousOn (fun p : ℝ × Euclid3 ↦ 4 * p.1) (Ioi (0 : ℝ) ×ˢ Set.univ) :=
    continuousOn_const.mul ht_c
  have h2t : ContinuousOn (fun p : ℝ × Euclid3 ↦ 2 * p.1) (Ioi (0 : ℝ) ×ˢ Set.univ) :=
    continuousOn_const.mul ht_c
  have hK : ContinuousOn (fun p : ℝ × Euclid3 ↦ heatKernel3 p.1 p.2) (Ioi (0 : ℝ) ×ˢ Set.univ) :=
    ((h4pi.mul (Real.continuous_sqrt.comp_continuousOn h4pi)).inv₀
      fun p hp ↦ by
        have ht0 : 0 < p.1 := hp.1
        have h4 : 0 < 4 * Real.pi * p.1 := by positivity
        exact (mul_pos h4 (Real.sqrt_pos.2 h4)).ne').mul
      (Real.continuous_exp.comp_continuousOn
        (((harg.norm.pow 2).neg).div h4t
          fun p hp ↦ ne_of_gt (by have ht0 : 0 < p.1 := hp.1; positivity)))
  have hinv : ContinuousOn (fun p : ℝ × Euclid3 ↦ -(1 / (2 * p.1))) (Ioi (0 : ℝ) ×ˢ Set.univ) :=
    (continuousOn_const.div h2t
      fun p hp ↦ ne_of_gt (by have ht0 : 0 < p.1 := hp.1; positivity)).neg
  exact (hinv.mul hK).smul harg

private lemma aestronglyMeasurable_gradHeatKernel3_comp {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] {μ : Measure α}
    {ft : α → ℝ} {fz : α → Euclid3} (hft : Continuous ft) (hfz : Continuous fz)
    (hpos : ∀ᵐ a ∂μ, ft a ∈ Ioi (0 : ℝ)) :
    AEStronglyMeasurable (fun a ↦ gradHeatKernel3 (ft a) (fz a)) μ := by
  let S : Set α := ft ⁻¹' Ioi (0 : ℝ)
  have hS : MeasurableSet S := measurableSet_Ioi.preimage hft.measurable
  have hcont : ContinuousOn (fun a ↦ gradHeatKernel3 (ft a) (fz a)) S :=
    continuousOn_gradHeatKernel3_pair.comp (hft.prodMk hfz).continuousOn
      fun a ha ↦ ⟨ha, trivial⟩
  have h2 : AEStronglyMeasurable (S.indicator (fun a ↦ gradHeatKernel3 (ft a) (fz a))) μ :=
    (aestronglyMeasurable_indicator_iff hS).2 (hcont.aestronglyMeasurable hS)
  exact h2.congr (hpos.mono fun a ha ↦ Set.indicator_of_mem (s := S) ha _)

/-! ### Section 1: Extending Whole-Space Momentum Identity to `rotHeatReal om t (curlReal φ)` -/

section SemigroupMomentum

/-- For `u ∈ L^r(ℝ³)` (`1 ≤ r`), `fun x ↦ ‖u x‖ * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹` is integrable on `ℝ³`. -/
lemma integrable_norm_mul_inv_one_add_sq_cube {r : ℝ} (hr1 : 1 ≤ r)
    {u : Euclid3 → Vec3C} (hu : MemLp u (ENNReal.ofReal r) volume) :
    Integrable (fun x : Euclid3 ↦ ‖u x‖ * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) volume := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hr_dom : Integrable (fun x : Euclid3 ↦ ‖u x‖ ^ r + ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) volume := by
    have h1 : Integrable (fun x : Euclid3 ↦ ‖u x‖ ^ r) volume := by
      have hne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
      simpa [ENNReal.toReal_ofReal hr0.le] using hu.integrable_norm_rpow hne0 ENNReal.ofReal_ne_top
    exact h1.add integrable_inv_one_add_norm_sq_cube
  have hmeas : AEStronglyMeasurable (fun x : Euclid3 ↦ ‖u x‖ * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) volume :=
    hu.aestronglyMeasurable.norm.mul
      (((continuous_const.add (continuous_norm.pow 2)).pow 3).inv₀
        fun x ↦ (by positivity : 0 < (1 + ‖x‖ ^ 2) ^ 3).ne').aestronglyMeasurable
  refine hr_dom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hb1 : ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ ≤ (1 : ℝ) :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg ‖x‖]))
  exact mul_le_rpow_add_of_le_one hr1 (norm_nonneg _) (by positivity) hb1

/-- Extension of the whole-space distributional rotating Oseen momentum identity to the
divergence-free rotating-heat test field `V_t = rotHeatReal om t (curlReal φ)` (`t > 0`). -/
theorem wholeSpace_momentum_rotHeatReal_curlReal {r om s t : ℝ} (hr1 : 1 ≤ r) (ht : 0 < t)
    {u F : Euclid3 → Vec3C} {π : Euclid3 → ℂ} {M_π : ℝ}
    (hu : MemLp u (ENNReal.ofReal r) volume)
    (hπ_bdd : ∀ x : Euclid3, ‖π x‖ ≤ M_π)
    (hπ_meas : AEStronglyMeasurable π volume)
    (hF : Integrable F volume)
    (hmom : ∀ Φ : Euclid3 → Fin 3 → ℝ,
      (∀ j : Fin 3, IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) (fun x ↦ Φ x j)) →
      ∫ x : Euclid3, ((∑ j : Fin 3, u x j *
        ((Complex.I * (s : ℂ)) * (Φ x j : ℂ) -
          (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) +
          (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
            (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) -
          (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Φ y j)) x : ℂ)))) -
        π x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) =
        ∫ x : Euclid3, ∑ j : Fin 3, F x j * (Φ x j : ℂ))
    {φ : Euclid3 → Fin 3 → ℝ}
    (hφ : ∀ j : Fin 3, IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) (fun y ↦ φ y j)) :
    let V : Euclid3 → Euclid3 := rotHeatReal om t (curlReal (fun y ↦ WithLp.toLp 2 (φ y)))
    ∫ x : Euclid3, ∑ j : Fin 3, u x j *
      ((Complex.I * (s : ℂ)) * (V x j : ℂ) -
        (om : ℂ) * ((crossE1Euclid3 (V x) j : ℝ) : ℂ) +
        (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
          (partialDerivReal k (fun y ↦ V y j) x : ℂ)) -
        (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ V y j)) x : ℂ))) =
      ∫ x : Euclid3, ∑ j : Fin 3, F x j * (V x j : ℂ) := by
  intro V
  obtain ⟨hφ_cd, hφ_cs⟩ := contDiff_and_hasCompactSupport_toLp hφ
  obtain ⟨hcd_curl, hcs_curl⟩ := contDiff_and_hasCompactSupport_curlReal hφ_cd hφ_cs
  have hV_cd : ContDiff ℝ ∞ V := contDiff_rotHeatReal om t hcd_curl hcs_curl
  have hVc_cd : ∀ j : Fin 3, ContDiff ℝ ∞ (fun y ↦ V y j) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hV_cd
  obtain ⟨C, hC0, hC_bd⟩ := exists_uniform_bounds_rotHeatReal om hcd_curl hcs_curl ht
  have hV_bd := hC_bd t ⟨ht, le_rfl⟩
  obtain ⟨C₁, C₂, hC₁, hC₂, hrad_bd⟩ := exists_deriv_bounds_radialCutoff
  have hMπ0 : 0 ≤ M_π := (norm_nonneg (π 0)).trans (hπ_bdd 0)
  let θ : ℕ → Euclid3 → ℝ := fun n x ↦ radialCutoff (n + 1 : ℝ) x
  let Φ : ℕ → Euclid3 → Fin 3 → ℝ := fun n x j ↦ θ n x * V x j
  have hθ_cd : ∀ n : ℕ, ContDiff ℝ ∞ (θ n) := fun n ↦ contDiff_radialCutoff _
  have hΦ_scs : ∀ n : ℕ, ∀ j : Fin 3,
      IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) (fun x ↦ Φ n x j) := fun n j ↦
    ⟨(hasCompactSupport_radialCutoff (by positivity : (0 : ℝ) < n + 1)).mul_right,
      (hθ_cd n).mul (hVc_cd j), subset_univ _⟩
  let lhsSeq : ℕ → Euclid3 → ℂ := fun n x ↦
    (∑ j : Fin 3, u x j *
      ((Complex.I * (s : ℂ)) * (Φ n x j : ℂ) -
        (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ n x)) j : ℝ) : ℂ) +
        (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
          (partialDerivReal k (fun y ↦ Φ n y j) x : ℂ)) -
        (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Φ n y j)) x : ℂ)))) -
      π x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ n y k) x : ℂ)
  let lhsLim : Euclid3 → ℂ := fun x ↦
    ∑ j : Fin 3, u x j *
      ((Complex.I * (s : ℂ)) * (V x j : ℂ) -
        (om : ℂ) * ((crossE1Euclid3 (V x) j : ℝ) : ℂ) +
        (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
          (partialDerivReal k (fun y ↦ V y j) x : ℂ)) -
        (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ V y j)) x : ℂ)))
  let rhsSeq : ℕ → Euclid3 → ℂ := fun n x ↦ ∑ j : Fin 3, F x j * (Φ n x j : ℂ)
  let rhsLim : Euclid3 → ℂ := fun x ↦ ∑ j : Fin 3, F x j * (V x j : ℂ)
  have heq_n : ∀ n : ℕ, ∫ x : Euclid3, lhsSeq n x = ∫ x : Euclid3, rhsSeq n x :=
    fun n ↦ hmom (Φ n) (hΦ_scs n)
  have hlhs_tendsto : ∀ x : Euclid3, Tendsto (fun n : ℕ ↦ lhsSeq n x) atTop (𝓝 (lhsLim x)) := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hxlt : ‖x‖ < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hθ1 : θ n x = 1 := radialCutoff_eq_one_of_le hR hxlt.le
    have hθd1 : ∀ k : Fin 3, partialDerivReal k (θ n) x = 0 :=
      fun k ↦ partialDerivReal_radialCutoff_eq_zero_of_lt hR k hxlt
    have hθd2 : ∀ m : Fin 3, partialDerivReal m (partialDerivReal m (θ n)) x = 0 :=
      fun m ↦ partialDerivReal_twice_radialCutoff_eq_zero_of_lt hR m hxlt
    have hpd1 : ∀ j k : Fin 3, partialDerivReal k (fun y ↦ Φ n y j) x =
        partialDerivReal k (fun y ↦ V y j) x := fun j k ↦ by
      rw [show (fun y ↦ Φ n y j) = fun y ↦ θ n y * V y j from rfl,
        partialDerivReal_mul_eq (hθ_cd n) (hVc_cd j) k x, hθd1 k, hθ1]
      ring
    have hpd2 : ∀ j m : Fin 3, partialDerivReal m (partialDerivReal m (fun y ↦ Φ n y j)) x =
        partialDerivReal m (partialDerivReal m (fun y ↦ V y j)) x := fun j m ↦ by
      rw [show (fun y ↦ Φ n y j) = fun y ↦ θ n y * V y j from rfl,
        partialDerivReal_twice_mul_eq (hθ_cd n) (hVc_cd j) m x, hθd2 m, hθd1 m, hθ1]
      ring
    have hcr : ∀ j : Fin 3, crossE1Euclid3 (WithLp.toLp 2 (Φ n x)) j = crossE1Euclid3 (V x) j := by
      intro j; fin_cases j <;> simp [Φ, hθ1]
    have hdiv0 : ∑ k : Fin 3, (partialDerivReal k (fun y ↦ V y k) x : ℂ) = 0 := by
      have hd0 := div_rotHeatReal_curlReal om t hφ_cd hφ_cs x
      have hC := congrArg ((↑) : ℝ → ℂ) hd0
      simpa [V, Complex.ofReal_sum] using hC
    dsimp only [lhsSeq, lhsLim]
    simp_rw [hpd1, hpd2, hcr, hdiv0]
    simp [Φ, hθ1]
  have hrhs_tendsto : ∀ x : Euclid3, Tendsto (fun n : ℕ ↦ rhsSeq n x) atTop (𝓝 (rhsLim x)) := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hxle : ‖x‖ ≤ (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    simp [rhsSeq, rhsLim, Φ, θ, radialCutoff_eq_one_of_le (by positivity : (0 : ℝ) < n + 1) hxle]
  have hpow4_le3 : ∀ x : Euclid3, ((1 + ‖x‖ ^ 2) ^ 4)⁻¹ ≤ ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := fun x ↦ by
    have h1 : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
    have h34 : (1 + ‖x‖ ^ 2) ^ 3 ≤ (1 + ‖x‖ ^ 2) ^ 4 := by
      rw [pow_succ]; nlinarith [pow_pos (by linarith : 0 < 1 + ‖x‖ ^ 2) 3]
    exact inv_anti₀ (by positivity) h34
  let A_dom : ℝ := 3 * ((|s| + |om| + 3 * |om| + 3 + 6 * C₁ + 3 * C₂) * C)
  let domL : Euclid3 → ℝ := fun x ↦
    A_dom * (‖u x‖ * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) + 3 * M_π * C₁ * C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹
  have hdomL_int : Integrable domL volume :=
    ((integrable_norm_mul_inv_one_add_sq_cube hr1 hu).const_mul A_dom).add
      (integrable_inv_one_add_norm_sq_cube.const_mul (3 * M_π * C₁ * C))
  have hlhs_bound : ∀ n : ℕ, ∀ x : Euclid3, ‖lhsSeq n x‖ ≤ domL x := by
    intro n x
    have hR1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hR0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hθ_b : |θ n x| ≤ 1 := by
      rw [abs_of_nonneg (radialCutoff_nonneg _ _)]; exact radialCutoff_le_one _ _
    have hθd1_b : ∀ k : Fin 3, |partialDerivReal k (θ n) x| ≤ C₁ := fun k ↦
      ((hrad_bd hR0 x).1 k).trans (div_le_self hC₁.le hR1)
    have hθd2_b : ∀ m : Fin 3, |partialDerivReal m (partialDerivReal m (θ n)) x| ≤ C₂ := fun m ↦
      ((hrad_bd hR0 x).2 m).trans (div_le_self hC₂.le (one_le_pow₀ hR1))
    have hVj : ∀ j : Fin 3, |V x j| ≤ C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := fun j ↦
      (norm_proj_le_euclid3 (V x) j).trans (hV_bd x).1
    have hV1 : ∀ j k : Fin 3, |partialDerivReal k (fun y ↦ V y j) x| ≤
        C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := fun j k ↦
      ((hV_bd x).2.1 j k).1.trans (mul_le_mul_of_nonneg_left (hpow4_le3 x) hC0)
    have hVx1 : ∀ j k : Fin 3, ‖x‖ * |partialDerivReal k (fun y ↦ V y j) x| ≤
        C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := fun j k ↦ ((hV_bd x).2.1 j k).2
    have hV2 : ∀ j m : Fin 3, |partialDerivReal m (partialDerivReal m (fun y ↦ V y j)) x| ≤
        C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := fun j m ↦ (hV_bd x).2.2 j m
    have hrot_term : ∀ j : Fin 3,
        ‖∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
          (partialDerivReal k (fun y ↦ Φ n y j) x : ℂ)‖ ≤
          3 * C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := fun j ↦ by
      have hEq : ∑ k : Fin 3, crossE1Euclid3 x k * partialDerivReal k (fun y ↦ Φ n y j) x =
          θ n x * ∑ k : Fin 3, crossE1Euclid3 x k * partialDerivReal k (fun y ↦ V y j) x := by
        have hmul : ∀ k : Fin 3, partialDerivReal k (fun y ↦ Φ n y j) x =
            partialDerivReal k (θ n) x * V x j + θ n x * partialDerivReal k (fun y ↦ V y j) x :=
          fun k ↦ partialDerivReal_mul_eq (hθ_cd n) (hVc_cd j) k x
        simp_rw [hmul, mul_add]
        rw [Finset.sum_add_distrib]
        have hz : ∑ k : Fin 3, crossE1Euclid3 x k * (partialDerivReal k (θ n) x * V x j) = 0 := by
          have h1 : (∑ k : Fin 3, crossE1Euclid3 x k * (partialDerivReal k (θ n) x * V x j)) =
              (∑ k : Fin 3, crossE1Euclid3 x k * partialDerivReal k (θ n) x) * V x j := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          rw [h1, sum_crossE1Euclid3_mul_partialDerivReal_radialCutoff, zero_mul]
        rw [hz, zero_add, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hC := congrArg ((↑) : ℝ → ℂ) hEq
      simp only [Complex.ofReal_sum, Complex.ofReal_mul] at hC
      rw [hC, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |θ n x| * ‖∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
              (partialDerivReal k (fun y ↦ V y j) x : ℂ)‖
          ≤ 1 * ∑ k : Fin 3, ‖((crossE1Euclid3 x k : ℝ) : ℂ) *
              (partialDerivReal k (fun y ↦ V y j) x : ℂ)‖ :=
            mul_le_mul hθ_b (norm_sum_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ ∑ _k : Fin 3, C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by
            rw [one_mul]; refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
            have hck : |crossE1Euclid3 x k| ≤ ‖x‖ := by
              fin_cases k
              · simp [crossE1Euclid3_zero]
              · simpa [crossE1Euclid3_one] using norm_proj_le_euclid3 x 2
              · simpa [crossE1Euclid3_two] using norm_proj_le_euclid3 x 1
            exact (mul_le_mul_of_nonneg_right hck (abs_nonneg _)).trans (hVx1 j k)
        _ = 3 * C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by simp [Finset.sum_const]; ring
    have hlap_term : ∀ j : Fin 3,
        ‖∑ m : Fin 3, (partialDerivReal m (partialDerivReal m (fun y ↦ Φ n y j)) x : ℂ)‖ ≤
          (3 + 6 * C₁ + 3 * C₂) * C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := fun j ↦ by
      calc _ ≤ ∑ m : Fin 3, |partialDerivReal m (partialDerivReal m (fun y ↦ Φ n y j)) x| := by
              simpa [Complex.norm_real, Real.norm_eq_abs] using norm_sum_le Finset.univ fun m ↦
                (partialDerivReal m (partialDerivReal m (fun y ↦ Φ n y j)) x : ℂ)
        _ ≤ ∑ _m : Fin 3, (C₂ + 2 * C₁ + 1) * (C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              rw [show (fun y ↦ Φ n y j) = fun y ↦ θ n y * V y j from rfl,
                partialDerivReal_twice_mul_eq (hθ_cd n) (hVc_cd j) m x]
              calc |partialDerivReal m (partialDerivReal m (θ n)) x * V x j +
                      2 * partialDerivReal m (θ n) x * partialDerivReal m (fun y ↦ V y j) x +
                      θ n x * partialDerivReal m (partialDerivReal m (fun y ↦ V y j)) x|
                  ≤ |partialDerivReal m (partialDerivReal m (θ n)) x| * |V x j| +
                      2 * |partialDerivReal m (θ n) x| * |partialDerivReal m (fun y ↦ V y j) x| +
                      |θ n x| * |partialDerivReal m (partialDerivReal m (fun y ↦ V y j)) x| := by
                    have h1 := abs_add_le
                      (partialDerivReal m (partialDerivReal m (θ n)) x * V x j +
                        2 * partialDerivReal m (θ n) x * partialDerivReal m (fun y ↦ V y j) x)
                      (θ n x * partialDerivReal m (partialDerivReal m (fun y ↦ V y j)) x)
                    have h2 := abs_add_le
                      (partialDerivReal m (partialDerivReal m (θ n)) x * V x j)
                      (2 * partialDerivReal m (θ n) x * partialDerivReal m (fun y ↦ V y j) x)
                    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1 h2
                    linarith
                _ ≤ C₂ * (C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) +
                      2 * C₁ * (C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) +
                      1 * (C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) := by
                    gcongr
                    · exact hθd2_b m
                    · exact hVj j
                    · exact hθd1_b m
                    · exact hV1 j m
                    · exact hV2 j m
                _ = (C₂ + 2 * C₁ + 1) * (C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) := by ring
        _ = (3 + 6 * C₁ + 3 * C₂) * C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by
              simp [Finset.sum_const]; ring
    have hdiv_term : ‖π x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ n y k) x : ℂ)‖ ≤
        3 * M_π * C₁ * C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by
      have hdiv_eq : ∑ k : Fin 3, partialDerivReal k (fun y ↦ Φ n y k) x =
          ∑ k : Fin 3, partialDerivReal k (θ n) x * V x k := by
        have hmul : ∀ k : Fin 3, partialDerivReal k (fun y ↦ Φ n y k) x =
            partialDerivReal k (θ n) x * V x k + θ n x * partialDerivReal k (fun y ↦ V y k) x :=
          fun k ↦ partialDerivReal_mul_eq (hθ_cd n) (hVc_cd k) k x
        simp_rw [hmul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, div_rotHeatReal_curlReal om t hφ_cd hφ_cs x,
          mul_zero, add_zero]
      have hC := congrArg ((↑) : ℝ → ℂ) hdiv_eq
      simp only [Complex.ofReal_sum, Complex.ofReal_mul] at hC
      rw [hC, norm_mul]
      have hsum_b : ‖∑ k : Fin 3, (partialDerivReal k (θ n) x : ℂ) * (V x k : ℂ)‖ ≤
          3 * C₁ * C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by
        calc _ ≤ ∑ k : Fin 3, |partialDerivReal k (θ n) x| * |V x k| := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
                rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                  Real.norm_eq_abs]
          _ ≤ ∑ _k : Fin 3, C₁ * (C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) :=
                Finset.sum_le_sum fun k _ ↦
                  mul_le_mul (hθd1_b k) (hVj k) (abs_nonneg _) hC₁.le
          _ = 3 * C₁ * C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by simp [Finset.sum_const]; ring
      calc ‖π x‖ * ‖∑ k : Fin 3, (partialDerivReal k (θ n) x : ℂ) * (V x k : ℂ)‖
          ≤ M_π * (3 * C₁ * C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) :=
            mul_le_mul (hπ_bdd x) hsum_b (norm_nonneg _) hMπ0
        _ = 3 * M_π * C₁ * C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by ring
    have hu_term : ‖∑ j : Fin 3, u x j *
        ((Complex.I * (s : ℂ)) * (Φ n x j : ℂ) -
          (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ n x)) j : ℝ) : ℂ) +
          (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
            (partialDerivReal k (fun y ↦ Φ n y j) x : ℂ)) -
          (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Φ n y j)) x : ℂ)))‖ ≤
        A_dom * (‖u x‖ * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) := by
      calc _ ≤ ∑ j : Fin 3, ‖u x j‖ *
            (‖(Complex.I * (s : ℂ)) * (Φ n x j : ℂ)‖ +
              ‖(om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ n x)) j : ℝ) : ℂ)‖ +
              ‖(om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
                (partialDerivReal k (fun y ↦ Φ n y j) x : ℂ))‖ +
              ‖∑ k : Fin 3,
                (partialDerivReal k (partialDerivReal k (fun y ↦ Φ n y j)) x : ℂ)‖) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [norm_mul]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have h1 := norm_sub_le
              ((Complex.I * (s : ℂ)) * (Φ n x j : ℂ) -
                (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ n x)) j : ℝ) : ℂ) +
                (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
                  (partialDerivReal k (fun y ↦ Φ n y j) x : ℂ)))
              (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Φ n y j)) x : ℂ))
            have h2 := norm_add_le
              ((Complex.I * (s : ℂ)) * (Φ n x j : ℂ) -
                (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ n x)) j : ℝ) : ℂ))
              ((om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
                (partialDerivReal k (fun y ↦ Φ n y j) x : ℂ)))
            have h3 := norm_sub_le ((Complex.I * (s : ℂ)) * (Φ n x j : ℂ))
              ((om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ n x)) j : ℝ) : ℂ))
            linarith
        _ ≤ ∑ _j : Fin 3, ‖u x‖ *
              ((|s| + |om| + 3 * |om| + 3 + 6 * C₁ + 3 * C₂) * C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul (norm_proj_le_vec3C (u x) j) ?_
              (by positivity) (norm_nonneg _)
            have hb1 : ‖(Complex.I * (s : ℂ)) * (Φ n x j : ℂ)‖ ≤
                |s| * (C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) := by
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_left
                ((mul_le_mul hθ_b (hVj j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
                (abs_nonneg _)
            have hb2 : ‖(om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ n x)) j : ℝ) : ℂ)‖ ≤
                |om| * (C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) := by
              rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              fin_cases j
              · change |crossE1Euclid3 (WithLp.toLp 2 (Φ n x)) 0| ≤ _
                simp only [Fin.isValue, crossE1Euclid3_zero, abs_zero]; positivity
              · change |crossE1Euclid3 (WithLp.toLp 2 (Φ n x)) 1| ≤ _
                rw [crossE1Euclid3_one, abs_neg]
                simp only [Φ, abs_mul]
                exact (mul_le_mul hθ_b (hVj 2) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
              · change |crossE1Euclid3 (WithLp.toLp 2 (Φ n x)) 2| ≤ _
                rw [crossE1Euclid3_two]
                simp only [Φ, abs_mul]
                exact (mul_le_mul hθ_b (hVj 1) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
            have hb3 : ‖(om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
                (partialDerivReal k (fun y ↦ Φ n y j) x : ℂ))‖ ≤
                3 * |om| * (C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              calc |om| * ‖∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
                    (partialDerivReal k (fun y ↦ Φ n y j) x : ℂ)‖
                  ≤ |om| * (3 * C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) :=
                    mul_le_mul_of_nonneg_left (hrot_term j) (abs_nonneg _)
                _ = 3 * |om| * (C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) := by ring
            have hb4 := hlap_term j
            linarith
        _ = A_dom * (‖u x‖ * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) := by
            simp [Finset.sum_const, A_dom]; ring
    exact (norm_sub_le _ _).trans (add_le_add hu_term hdiv_term)
  have hrhs_bound : ∀ n : ℕ, ∀ x : Euclid3, ‖rhsSeq n x‖ ≤ 3 * C * ‖F x‖ := fun n x ↦ by
    have hθ_b : |θ n x| ≤ 1 := by
      rw [abs_of_nonneg (radialCutoff_nonneg _ _)]; exact radialCutoff_le_one _ _
    calc ‖rhsSeq n x‖ ≤ ∑ j : Fin 3, ‖F x j‖ * (|θ n x| * |V x j|) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      _ ≤ ∑ _j : Fin 3, ‖F x‖ * C := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul (norm_proj_le_vec3C (F x) j) ?_
              (by positivity) (norm_nonneg _)
            have h1 : ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg ‖x‖]))
            have hVj : |V x j| ≤ C :=
              ((norm_proj_le_euclid3 (V x) j).trans (hV_bd x).1).trans
                ((mul_le_mul_of_nonneg_left h1 hC0).trans_eq (mul_one _))
            exact (mul_le_mul hθ_b hVj (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = 3 * C * ‖F x‖ := by simp [Finset.sum_const]; ring
  have hlhs_meas : ∀ n : ℕ, AEStronglyMeasurable (lhsSeq n) volume := fun n ↦ by
    have h1 : AEStronglyMeasurable (fun x ↦ ∑ j : Fin 3, u x j *
        ((Complex.I * (s : ℂ)) * (Φ n x j : ℂ) -
          (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ n x)) j : ℝ) : ℂ) +
          (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
            (partialDerivReal k (fun y ↦ Φ n y j) x : ℂ)) -
          (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Φ n y j)) x : ℂ))))
        volume := by
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        ((EuclideanSpace.proj (𝕜 := ℂ) j : Vec3C →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
          hu.aestronglyMeasurable).mul (Continuous.aestronglyMeasurable ?_)
      have hc1 : Continuous (fun x : Euclid3 ↦ (Φ n x j : ℂ)) :=
        Complex.continuous_ofReal.comp (hΦ_scs n j).2.1.continuous
      have hc2 : Continuous (fun x : Euclid3 ↦
          ((crossE1Euclid3 (WithLp.toLp 2 (Φ n x)) j : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (by
          fin_cases j
          · exact continuous_const
          · exact (hΦ_scs n 2).2.1.continuous.neg
          · exact (hΦ_scs n 1).2.1.continuous)
      have hc3 : Continuous (fun x : Euclid3 ↦ ∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
          (partialDerivReal k (fun y ↦ Φ n y j) x : ℂ)) :=
        continuous_finsetSum Finset.univ fun k _ ↦
          (Complex.continuous_ofReal.comp (contDiff_crossE1Euclid3_apply k).continuous).mul
            (Complex.continuous_ofReal.comp ((hΦ_scs n j).partialDerivReal k).2.1.continuous)
      have hc4 : Continuous (fun x : Euclid3 ↦ ∑ k : Fin 3,
          (partialDerivReal k (partialDerivReal k (fun y ↦ Φ n y j)) x : ℂ)) :=
        continuous_finsetSum Finset.univ fun k _ ↦
          Complex.continuous_ofReal.comp
            (((hΦ_scs n j).partialDerivReal k).partialDerivReal k).2.1.continuous
      exact (((continuous_const.mul hc1).sub (continuous_const.mul hc2)).add
        (continuous_const.mul hc3)).sub hc4
    have h2 : AEStronglyMeasurable (fun x ↦
        π x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ n y k) x : ℂ)) volume :=
      hπ_meas.mul (continuous_finsetSum Finset.univ fun k _ ↦
        Complex.continuous_ofReal.comp
          ((hΦ_scs n k).partialDerivReal k).2.1.continuous).aestronglyMeasurable
    exact h1.sub h2
  have hrhs_meas : ∀ n : ℕ, AEStronglyMeasurable (rhsSeq n) volume := fun n ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      ((EuclideanSpace.proj (𝕜 := ℂ) j : Vec3C →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
        hF.aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp (hΦ_scs n j).2.1.continuous).aestronglyMeasurable
  have hT_lhs : Tendsto (fun n : ℕ ↦ ∫ x : Euclid3, lhsSeq n x) atTop
      (𝓝 (∫ x : Euclid3, lhsLim x)) :=
    tendsto_integral_of_dominated_convergence domL hlhs_meas hdomL_int
      (fun n ↦ ae_of_all _ (hlhs_bound n)) (ae_of_all _ hlhs_tendsto)
  have hT_rhs : Tendsto (fun n : ℕ ↦ ∫ x : Euclid3, rhsSeq n x) atTop
      (𝓝 (∫ x : Euclid3, rhsLim x)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ 3 * C * ‖F x‖) hrhs_meas
      (hF.norm.const_mul (3 * C)) (fun n ↦ ae_of_all _ (hrhs_bound n)) (ae_of_all _ hrhs_tendsto)
  simp_rw [heq_n] at hT_lhs
  exact tendsto_nhds_unique hT_lhs hT_rhs

end SemigroupMomentum

/-! ### Section 2: Rotating-Semigroup Vorticity Field and Curl-Vorticity Duality -/

section VorticityField

/-- Integrand kernel for the rotating-semigroup vorticity field:
`e^{-i s t} R(-ω t) (∇K_t(R(ω t) y - x) × F(x))`. -/
noncomputable def vorticityKernel (om s : ℝ) (F : Euclid3 → Vec3C)
    (t : ℝ) (x y : Euclid3) : Vec3C :=
  Complex.exp (-(Complex.I * (s : ℂ) * (t : ℂ))) •
    rotE1C (-om * t) (crossVec3C (ofRealVec3 (gradHeatKernel3 t (rotE1 (om * t) y - x))) (F x))

/-- Vanishing of `vorticityKernel` when `F = 0`. -/
@[simp] lemma vorticityKernel_zero_F (om s t : ℝ) (x y : Euclid3) :
    vorticityKernel om s 0 t x y = 0 := by
  ext j; fin_cases j <;> simp [vorticityKernel]

/-- The rotating-semigroup vorticity field
$\tilde{\zeta}(y) = \int_0^\infty \int_{\mathbb{R}^3} e^{-i s t} R(-\omega t)
(\nabla K_t(R(\omega t) y - x) \times F(x))\,dx\,dt$. -/
noncomputable def vorticityField (om s : ℝ) (F : Euclid3 → Vec3C) (y : Euclid3) : Vec3C :=
  ∫ t in Ioi (0 : ℝ), ∫ x : Euclid3, vorticityKernel om s F t x y

/-- Pointwise norm bound `‖vorticityKernel om s F t x y‖ ≤ 2 * ‖∇K_t(R(ω t) y - x)‖ * ‖F x‖`. -/
lemma norm_vorticityKernel_le (om s : ℝ) (F : Euclid3 → Vec3C) (t : ℝ) (x y : Euclid3) :
    ‖vorticityKernel om s F t x y‖ ≤
      2 * ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖ * ‖F x‖ := by
  dsimp only [vorticityKernel]
  rw [norm_smul, show -(Complex.I * (s : ℂ) * (t : ℂ)) = ((-s * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, (rotE1C (-om * t)).norm_map]
  exact (norm_crossVec3C_le _ _).trans_eq (by rw [norm_ofRealVec3])

private lemma ofRealVec3_rotHeatReal_curlReal_eq {t : ℝ} (ht : 0 < t) (om : ℝ)
    {φ : Euclid3 → Fin 3 → ℝ}
    (hφ : ∀ j : Fin 3, IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) (fun y ↦ φ y j))
    (x : Euclid3) :
    ofRealVec3 (rotHeatReal om t (curlReal (fun y ↦ WithLp.toLp 2 (φ y))) x) =
      rotE1C (om * t) (∫ y : Euclid3,
        crossVec3C (ofRealVec3 (gradHeatKernel3 t (rotE1 (-om * t) x - y)))
          (ofRealVec3 (WithLp.toLp 2 (φ y)))) := by
  obtain ⟨hφ_cd, hφ_cs⟩ := contDiff_and_hasCompactSupport_toLp hφ
  rw [rotHeatReal_curlReal_eq ht om hφ_cd hφ_cs x, ofRealVec3_rotE1]
  congr 1
  let z : Euclid3 := rotE1 (-om * t) x
  have hK : Continuous (fun y : Euclid3 ↦ heatKernel3 t (z - y)) :=
    (contDiff_heatKernel3 t).continuous.comp (continuous_const.sub continuous_id)
  have hG : Continuous (fun y : Euclid3 ↦ gradHeatKernel3 t (z - y)) :=
    (continuous_const.mul hK).smul (continuous_const.sub continuous_id)
  have hcs_r : HasCompactSupport (fun y : Euclid3 ↦
      crossVec3Real (gradHeatKernel3 t (z - y)) (WithLp.toLp 2 (φ y))) := by
    refine hφ_cs.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun y hy ↦ ?_)
      (isClosed_tsupport _))
    by_contra hmem; apply hy; dsimp only
    rw [image_eq_zero_of_notMem_tsupport hmem, crossVec3Real_zero_right]
  have hint_r : Integrable (fun y : Euclid3 ↦
      crossVec3Real (gradHeatKernel3 t (z - y)) (WithLp.toLp 2 (φ y))) volume :=
    (continuous_crossVec3Real.comp (hG.prodMk hφ_cd.continuous)).integrable_of_hasCompactSupport
      hcs_r
  let ofRealCLM : Euclid3 →L[ℝ] Vec3C :=
    LinearMap.mkContinuous
      { toFun := ofRealVec3
        map_add' := fun u v ↦ by ext j; simp [ofRealVec3_apply]
        map_smul' := fun r u ↦ by ext j; simp [ofRealVec3_apply] }
      1 (fun u ↦ by simp [norm_ofRealVec3])
  change ofRealCLM _ = _
  rw [(ofRealCLM.integral_comp_comm hint_r).symm]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  ext j; fin_cases j <;> simp [ofRealCLM, ofRealVec3_apply, z, neg_mul]

private lemma sum_mul_ofRealVec3_rotHeatReal_curlReal {t : ℝ} (ht : 0 < t) (om s : ℝ)
    (F : Euclid3 → Vec3C) {φ : Euclid3 → Fin 3 → ℝ}
    (hφ : ∀ j : Fin 3, IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) (fun y ↦ φ y j))
    (x : Euclid3) :
    Complex.exp (-(Complex.I * (s : ℂ) * (t : ℂ))) *
      (∑ j : Fin 3, F x j * (rotHeatReal om t (curlReal (fun y ↦ WithLp.toLp 2 (φ y))) x j : ℂ)) =
      ∫ y : Euclid3, ∑ j : Fin 3, vorticityKernel om s F t x y j * (φ y j : ℂ) := by
  have hrep := ofRealVec3_rotHeatReal_curlReal_eq ht om hφ x
  have hsum_eq : ∑ j : Fin 3,
        F x j * (rotHeatReal om t (curlReal (fun y ↦ WithLp.toLp 2 (φ y))) x j : ℂ) =
      ∑ j : Fin 3, F x j *
        ofRealVec3 (rotHeatReal om t (curlReal (fun y ↦ WithLp.toLp 2 (φ y))) x) j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [ofRealVec3_apply]
  rw [hsum_eq, hrep, sum_mul_rotE1C]
  let z : Euclid3 := rotE1 (-om * t) x
  have hint_c : Integrable (fun y : Euclid3 ↦
      crossVec3C (ofRealVec3 (gradHeatKernel3 t (z - y)))
        (ofRealVec3 (WithLp.toLp 2 (φ y)))) volume := by
    have hK : Continuous (fun y : Euclid3 ↦ heatKernel3 t (z - y)) :=
      (contDiff_heatKernel3 t).continuous.comp (continuous_const.sub continuous_id)
    have hG : Continuous (fun y : Euclid3 ↦ gradHeatKernel3 t (z - y)) :=
      (continuous_const.mul hK).smul (continuous_const.sub continuous_id)
    have hPhi : Continuous (fun y : Euclid3 ↦ WithLp.toLp 2 (φ y)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ (hφ j).2.1.continuous)
    have hcont : Continuous (fun y : Euclid3 ↦
        crossVec3C (ofRealVec3 (gradHeatKernel3 t (z - y)))
          (ofRealVec3 (WithLp.toLp 2 (φ y)))) :=
      continuous_crossVec3C.comp
        ((continuous_ofRealVec3.comp hG).prodMk (continuous_ofRealVec3.comp hPhi))
    have hcs : HasCompactSupport (fun y : Euclid3 ↦
        crossVec3C (ofRealVec3 (gradHeatKernel3 t (z - y)))
          (ofRealVec3 (WithLp.toLp 2 (φ y)))) := by
      have hsub : tsupport (fun y : Euclid3 ↦
          crossVec3C (ofRealVec3 (gradHeatKernel3 t (z - y)))
            (ofRealVec3 (WithLp.toLp 2 (φ y)))) ⊆ ⋃ j : Fin 3, tsupport (fun y ↦ φ y j) := by
        refine closure_minimal (fun y hy ↦ ?_)
          (isClosed_iUnion_of_finite fun j ↦ isClosed_tsupport _)
        by_contra hmem
        simp only [mem_iUnion, not_exists] at hmem
        apply hy
        have h0 : ∀ j : Fin 3, φ y j = 0 :=
          fun j ↦ image_eq_zero_of_notMem_tsupport (f := fun y ↦ φ y j) (hmem j)
        ext j; fin_cases j <;> simp [h0]
      exact (isCompact_iUnion fun j ↦ (hφ j).1).of_isClosed_subset (isClosed_tsupport _) hsub
    exact hcont.integrable_of_hasCompactSupport hcs
  have hproj : ∀ j : Fin 3,
      (∫ y : Euclid3, crossVec3C (ofRealVec3 (gradHeatKernel3 t (z - y)))
        (ofRealVec3 (WithLp.toLp 2 (φ y)))) j =
      ∫ y : Euclid3, (crossVec3C (ofRealVec3 (gradHeatKernel3 t (z - y)))
        (ofRealVec3 (WithLp.toLp 2 (φ y)))) j := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℂ) j : Vec3C →L[ℂ] ℂ).integral_comp_comm hint_c).symm
  have hproj_int : ∀ j : Fin 3, Integrable (fun y : Euclid3 ↦
      (rotE1C (-(om * t)) (F x)) j *
        (crossVec3C (ofRealVec3 (gradHeatKernel3 t (z - y)))
          (ofRealVec3 (WithLp.toLp 2 (φ y)))) j) volume := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℂ) j : Vec3C →L[ℂ] ℂ).integrable_comp hint_c).const_mul _
  simp_rw [show rotE1 (-om * t) x = z from rfl, hproj, ← integral_const_mul]
  rw [← integral_finsetSum Finset.univ fun j _ ↦ hproj_int j, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [sum_mul_crossVec3C]
  have hrot_grad : gradHeatKernel3 t (z - y) =
      -rotE1 (-om * t) (gradHeatKernel3 t (rotE1 (om * t) y - x)) := by
    rw [← gradHeatKernel3_rotE1, map_sub, rotE1_comp_apply, show -om * t + om * t = 0 by ring,
      rotE1_zero_angle, show y - z = -(z - y) by abel, gradHeatKernel3_neg, neg_neg]
  have hcross_eq : crossVec3C (rotE1C (-(om * t)) (F x))
      (ofRealVec3 (gradHeatKernel3 t (z - y))) =
      rotE1C (-om * t) (crossVec3C (ofRealVec3 (gradHeatKernel3 t (rotE1 (om * t) y - x)))
        (F x)) := by
    rw [hrot_grad, show -om * t = -(om * t) by ring, ofRealVec3_neg, ofRealVec3_rotE1]
    have hneg : ∀ a b : Vec3C, crossVec3C a (-b) = crossVec3C b a := fun a b ↦ by
      ext j; fin_cases j <;> simp <;> ring
    rw [hneg, ← rotE1C_crossVec3C]
  rw [hcross_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [vorticityKernel, PiLp.smul_apply, smul_eq_mul, ofRealVec3_apply]; ring

private lemma biotSavartConst_nonneg : 0 ≤ biotSavartConst := by
  let z₀ : Euclid3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hz0 : z₀ ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [z₀] using congrArg (fun v : Euclid3 ↦ v (0 : Fin 3)) h)
  have hpos : 0 < ‖z₀‖ ^ (-2 : ℤ) := zpow_pos (norm_pos_iff.2 hz0) (-2)
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (norm_biotSavartKernel_le z₀)) hpos

private lemma aestronglyMeasurable_vorticityKernel_comp {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] {μ : Measure α} (om s : ℝ)
    {F : Euclid3 → Vec3C} {ft : α → ℝ} {fx fy : α → Euclid3}
    (hft : Continuous ft) (hfx : Continuous fx) (hfy : Continuous fy)
    (hF_m : AEStronglyMeasurable (fun a ↦ F (fx a)) μ)
    (hpos : ∀ᵐ a ∂μ, ft a ∈ Ioi (0 : ℝ)) :
    AEStronglyMeasurable (fun a ↦ vorticityKernel om s F (ft a) (fx a) (fy a)) μ := by
  have hg : AEStronglyMeasurable
      (fun a ↦ gradHeatKernel3 (ft a) (rotE1 (om * ft a) (fy a) - fx a)) μ :=
    aestronglyMeasurable_gradHeatKernel3_comp hft
      (((continuous_rotE1_mul_snd om).comp (hft.prodMk hfy)).sub hfx) hpos
  have hgk : ∀ k : Fin 3, AEStronglyMeasurable
      (fun a ↦ (gradHeatKernel3 (ft a) (rotE1 (om * ft a) (fy a) - fx a) k : ℂ)) μ := fun k ↦
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((EuclideanSpace.proj (𝕜 := ℝ) k : Euclid3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hg)
  have hFk : ∀ k : Fin 3, AEStronglyMeasurable (fun a ↦ F (fx a) k) μ := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℂ) k : Vec3C →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable hF_m
  have hc : ∀ k : Fin 3, AEStronglyMeasurable
      (fun a ↦ crossVec3C (ofRealVec3 (gradHeatKernel3 (ft a)
        (rotE1 (om * ft a) (fy a) - fx a))) (F (fx a)) k) μ := fun k ↦ by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl
    · convert ((hgk 1).mul (hFk 2)).sub ((hgk 2).mul (hFk 1)) using 1
      ext a; simp only [Pi.sub_apply, Pi.mul_apply, crossVec3C_zero, ofRealVec3_apply]
    · convert ((hgk 2).mul (hFk 0)).sub ((hgk 0).mul (hFk 2)) using 1
      ext a; simp only [Pi.sub_apply, Pi.mul_apply, crossVec3C_one, ofRealVec3_apply]
    · convert ((hgk 0).mul (hFk 1)).sub ((hgk 1).mul (hFk 0)) using 1
      ext a; simp only [Pi.sub_apply, Pi.mul_apply, crossVec3C_two, ofRealVec3_apply]
  have hcos : AEStronglyMeasurable
      (fun a ↦ (Real.cos (-om * ft a) : ℂ)) μ :=
    (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
      (continuous_const.mul hft))).aestronglyMeasurable
  have hsin : AEStronglyMeasurable
      (fun a ↦ (Real.sin (-om * ft a) : ℂ)) μ :=
    (Complex.continuous_ofReal.comp (Real.continuous_sin.comp
      (continuous_const.mul hft))).aestronglyMeasurable
  have he : AEStronglyMeasurable
      (fun a ↦ Complex.exp (-(Complex.I * (s : ℂ) * (ft a : ℂ)))) μ :=
    (Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp hft)).neg)).aestronglyMeasurable
  have hcomp : ∀ j : Fin 3, AEStronglyMeasurable
      (fun a ↦ vorticityKernel om s F (ft a) (fx a) (fy a) j) μ := fun j ↦ by
    have hrj : AEStronglyMeasurable
        (fun a ↦ rotE1C (-om * ft a) (crossVec3C (ofRealVec3 (gradHeatKernel3 (ft a)
          (rotE1 (om * ft a) (fy a) - fx a))) (F (fx a))) j) μ := by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with rfl | rfl | rfl
      · simpa only [rotE1C_zero] using hc 0
      · convert (hcos.mul (hc 1)).sub (hsin.mul (hc 2)) using 1
        ext a; simp only [Pi.sub_apply, Pi.mul_apply, rotE1C_one]
      · convert (hsin.mul (hc 1)).add (hcos.mul (hc 2)) using 1
        ext a; simp only [Pi.add_apply, Pi.mul_apply, rotE1C_two]
    have hEq : (fun a ↦ vorticityKernel om s F (ft a) (fx a) (fy a) j) =
        fun a ↦ Complex.exp (-(Complex.I * (s : ℂ) * (ft a : ℂ))) *
          rotE1C (-om * ft a) (crossVec3C (ofRealVec3 (gradHeatKernel3 (ft a)
            (rotE1 (om * ft a) (fy a) - fx a))) (F (fx a))) j := by
      funext a; rfl
    rw [hEq]
    exact he.mul hrj
  have htoLp : (fun a ↦ vorticityKernel om s F (ft a) (fx a) (fy a)) =
      fun a ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ vorticityKernel om s F (ft a) (fx a) (fy a) j) := by
    funext a; ext j; rfl
  rw [htoLp]
  exact (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
    (aestronglyMeasurable_iff_aemeasurable.2
      (AEMeasurable.of_eval fun j ↦ (hcomp j).aemeasurable))

private lemma lintegral_gradHeatKernel3_rot_ball_le {om R_F M : ℝ} (hRF : 0 < R_F) (hM : 0 < M)
    {x : Euclid3} (hx : ‖x‖ ≤ R_F) :
    ∫⁻ t, (∫⁻ y, ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖ₑ
        ∂(volume.restrict (ball (0 : Euclid3) M))) ∂(volume.restrict (Ioi (0 : ℝ))) ≤
      ENNReal.ofReal (biotSavartConst *
        (8 * volume.real (ball (0 : Euclid3) 1) * (M + R_F))) := by
  let μt : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μy : Measure Euclid3 := volume.restrict (ball (0 : Euclid3) M)
  have hC_nn : 0 ≤ biotSavartConst := biotSavartConst_nonneg
  have hstep_t : ∀ t : ℝ,
      ∫⁻ y, ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖ₑ ∂μy ≤
        ∫⁻ z in ball (0 : Euclid3) (M + R_F), ‖gradHeatKernel3 t z‖ₑ := fun t ↦ by
    let T : Euclid3 ≃ₜ Euclid3 :=
      (rotE1 (om * t)).toHomeomorph.trans (Homeomorph.subRight x)
    have hT_mp : MeasurePreserving T volume volume :=
      (measurePreserving_sub_right volume x).comp
        (measurePreserving_rotE1 (om * t))
    have hT_sub : T '' ball (0 : Euclid3) M ⊆ ball (0 : Euclid3) (M + R_F) := by
      rintro z ⟨y, hy, rfl⟩
      rw [mem_ball_zero_iff] at hy ⊢
      change ‖rotE1 (om * t) y - x‖ < M + R_F
      calc ‖rotE1 (om * t) y - x‖ ≤ ‖rotE1 (om * t) y‖ + ‖x‖ := norm_sub_le _ _
        _ = ‖y‖ + ‖x‖ := by rw [(rotE1 (om * t)).norm_map]
        _ < M + R_F := by linarith
    calc ∫⁻ y in ball (0 : Euclid3) M, ‖gradHeatKernel3 t (T y)‖ₑ
        = ∫⁻ z in T '' ball (0 : Euclid3) M, ‖gradHeatKernel3 t z‖ₑ := by
          rw [← hT_mp.setLIntegral_comp_preimage_emb T.measurableEmbedding
            (fun z ↦ ‖gradHeatKernel3 t z‖ₑ) (T '' ball (0 : Euclid3) M),
            T.preimage_image]
      _ ≤ ∫⁻ z in ball (0 : Euclid3) (M + R_F), ‖gradHeatKernel3 t z‖ₑ :=
          lintegral_mono_set hT_sub
  have hmeas_tz : AEMeasurable (fun q : ℝ × Euclid3 ↦ ‖gradHeatKernel3 q.1 q.2‖ₑ)
      (μt.prod (volume.restrict (ball (0 : Euclid3) (M + R_F)))) :=
    (aestronglyMeasurable_gradHeatKernel3_comp continuous_fst continuous_snd
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))).eNorm
  obtain ⟨hball_int, hball_le⟩ :=
    integrableOn_inv_norm_sq_ball (by positivity : 0 < M + R_F)
  have hne0 : ∀ᵐ z ∂(volume.restrict (ball (0 : Euclid3) (M + R_F))), z ≠ 0 := by
    rw [ae_iff]; simp only [not_not]
    exact measure_mono_null (fun _ hz ↦ hz)
      (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton 0)) zero_le)
  calc ∫⁻ t, (∫⁻ y, ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖ₑ ∂μy) ∂μt
      ≤ ∫⁻ t, (∫⁻ z in ball (0 : Euclid3) (M + R_F), ‖gradHeatKernel3 t z‖ₑ) ∂μt :=
        lintegral_mono hstep_t
    _ = ∫⁻ z in ball (0 : Euclid3) (M + R_F), (∫⁻ t, ‖gradHeatKernel3 t z‖ₑ ∂μt) :=
        lintegral_lintegral_swap hmeas_tz
    _ ≤ ∫⁻ z in ball (0 : Euclid3) (M + R_F),
          ENNReal.ofReal biotSavartConst * ENNReal.ofReal (‖z‖ ^ (-2 : ℤ)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hne0] with z hz
        obtain ⟨hg_int, hg_le⟩ := integrableOn_and_integral_norm_gradHeatKernel3 hz
        rw [← ENNReal.ofReal_mul hC_nn,
          ← ofReal_integral_norm_eq_lintegral_eNorm hg_int]
        exact ENNReal.ofReal_le_ofReal hg_le
    _ = ENNReal.ofReal biotSavartConst *
          ∫⁻ z in ball (0 : Euclid3) (M + R_F), ENNReal.ofReal (‖z‖ ^ (-2 : ℤ)) :=
        lintegral_const_mul'' _ (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          hball_int.aestronglyMeasurable.aemeasurable)
    _ ≤ ENNReal.ofReal biotSavartConst *
          ENNReal.ofReal (8 * volume.real (ball (0 : Euclid3) 1) * (M + R_F)) := by
        gcongr
        rw [← ofReal_integral_eq_lintegral_ofReal hball_int (ae_of_all _ fun z ↦ by positivity)]
        exact ENNReal.ofReal_le_ofReal hball_le
    _ = ENNReal.ofReal (biotSavartConst *
          (8 * volume.real (ball (0 : Euclid3) 1) * (M + R_F))) := by
        rw [← ENNReal.ofReal_mul hC_nn]

/-- Joint integrability of `vorticityKernel om s F` on `((Ioi 0) × ℝ³) × B(0, M)` for any `M > 0`,
provided `F ∈ L¹(ℝ³)` vanishes outside `closedBall 0 R_F`. -/
theorem integrable_vorticityKernel_ball {om s R_F M : ℝ} (hRF : 0 < R_F) (hM : 0 < M)
    {F : Euclid3 → Vec3C} (hF : Integrable F volume)
    (hF_supp : ∀ x : Euclid3, R_F < ‖x‖ → F x = 0) :
    Integrable (fun q : (ℝ × Euclid3) × Euclid3 ↦ vorticityKernel om s F q.1.1 q.1.2 q.2)
      (((volume.restrict (Ioi (0 : ℝ))).prod volume).prod
        (volume.restrict (ball (0 : Euclid3) M))) := by
  let μt : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μy : Measure Euclid3 := volume.restrict (ball (0 : Euclid3) M)
  have ht_pos : ∀ᵐ q : (ℝ × Euclid3) × Euclid3 ∂((μt.prod volume).prod μy),
      q.1.1 ∈ Ioi (0 : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))
  have hmeas_g : AEStronglyMeasurable
      (fun q : (ℝ × Euclid3) × Euclid3 ↦ gradHeatKernel3 q.1.1 (rotE1 (om * q.1.1) q.2 - q.1.2))
      ((μt.prod volume).prod μy) :=
    aestronglyMeasurable_gradHeatKernel3_comp (continuous_fst.comp continuous_fst)
      (((continuous_rotE1_mul_snd om).comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).sub
        (continuous_snd.comp continuous_fst)) ht_pos
  have hmeas_F : AEStronglyMeasurable (fun q : (ℝ × Euclid3) × Euclid3 ↦ F q.1.2)
      ((μt.prod volume).prod μy) :=
    (hF.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have hmeas_vk : AEStronglyMeasurable
      (fun q : (ℝ × Euclid3) × Euclid3 ↦ vorticityKernel om s F q.1.1 q.1.2 q.2)
      ((μt.prod volume).prod μy) :=
    aestronglyMeasurable_vorticityKernel_comp om s (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst) continuous_snd hmeas_F ht_pos
  refine ⟨hmeas_vk, ?_⟩
  have hgrad_ae : AEMeasurable
      (fun q : (ℝ × Euclid3) × Euclid3 ↦
        ‖gradHeatKernel3 q.1.1 (rotE1 (om * q.1.1) q.2 - q.1.2)‖ₑ * ‖F q.1.2‖ₑ)
      ((μt.prod volume).prod μy) :=
    hmeas_g.eNorm.mul hmeas_F.eNorm
  have hpt_le : ∀ q : (ℝ × Euclid3) × Euclid3,
      ‖vorticityKernel om s F q.1.1 q.1.2 q.2‖ₑ ≤
        ENNReal.ofReal 2 *
          (‖gradHeatKernel3 q.1.1 (rotE1 (om * q.1.1) q.2 - q.1.2)‖ₑ * ‖F q.1.2‖ₑ) := fun q ↦ by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (norm_vorticityKernel_le om s F q.1.1 q.1.2 q.2)
  have hlint_le :
      ∫⁻ q, ‖vorticityKernel om s F q.1.1 q.1.2 q.2‖ₑ ∂((μt.prod volume).prod μy) ≤
        ENNReal.ofReal
          (2 * biotSavartConst * (8 * volume.real (ball (0 : Euclid3) 1) * (M + R_F))) *
          ∫⁻ x : Euclid3, ‖F x‖ₑ := by
    calc ∫⁻ q, ‖vorticityKernel om s F q.1.1 q.1.2 q.2‖ₑ ∂((μt.prod volume).prod μy)
        ≤ ∫⁻ q, ENNReal.ofReal 2 *
              (‖gradHeatKernel3 q.1.1 (rotE1 (om * q.1.1) q.2 - q.1.2)‖ₑ * ‖F q.1.2‖ₑ)
            ∂((μt.prod volume).prod μy) :=
          lintegral_mono hpt_le
      _ = ENNReal.ofReal 2 * ∫⁻ p,
            (∫⁻ y, ‖gradHeatKernel3 p.1 (rotE1 (om * p.1) y - p.2)‖ₑ * ‖F p.2‖ₑ ∂μy)
            ∂(μt.prod volume) := by
          rw [lintegral_const_mul'' _ hgrad_ae, lintegral_prod _ hgrad_ae]
      _ = ENNReal.ofReal 2 * ∫⁻ x : Euclid3, ‖F x‖ₑ *
            (∫⁻ t, (∫⁻ y, ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖ₑ ∂μy) ∂μt) := by
          congr 1
          rw [lintegral_prod_symm _ hgrad_ae.lintegral_prod_right']
          refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
          have h1 : AEMeasurable (fun q : ℝ × Euclid3 ↦
              ‖gradHeatKernel3 q.1 (rotE1 (om * q.1) q.2 - x)‖ₑ) (μt.prod μy) :=
            (aestronglyMeasurable_gradHeatKernel3_comp continuous_fst
              ((continuous_rotE1_mul_snd om).sub continuous_const)
              (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))).eNorm
          have hinner : ∀ t : ℝ,
              ∫⁻ y, ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖ₑ * ‖F x‖ₑ ∂μy =
                ‖F x‖ₑ * ∫⁻ y, ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖ₑ ∂μy := fun t ↦ by
            have hc : Continuous (fun y : Euclid3 ↦
                ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖ₑ) :=
              continuous_eNorm.comp ((continuous_const.mul ((contDiff_heatKernel3 t).continuous.comp
                (((rotE1 (om * t)).continuous).sub continuous_const))).smul
                (((rotE1 (om * t)).continuous).sub continuous_const))
            rw [lintegral_mul_const'' _ hc.aemeasurable, mul_comm]
          simp_rw [hinner]
          exact lintegral_const_mul'' _ h1.lintegral_prod_right'
      _ ≤ ENNReal.ofReal 2 * ∫⁻ x : Euclid3, ‖F x‖ₑ *
            ENNReal.ofReal (biotSavartConst *
              (8 * volume.real (ball (0 : Euclid3) 1) * (M + R_F))) := by
          refine mul_le_mul' le_rfl (lintegral_mono fun x ↦ ?_)
          by_cases hx : R_F < ‖x‖
          · simp [hF_supp x hx]
          · push Not at hx
            exact mul_le_mul' le_rfl (lintegral_gradHeatKernel3_rot_ball_le hRF hM hx)
      _ = ENNReal.ofReal (2 * biotSavartConst *
            (8 * volume.real (ball (0 : Euclid3) 1) * (M + R_F))) * ∫⁻ x : Euclid3, ‖F x‖ₑ := by
          rw [lintegral_mul_const'' _ hF.aestronglyMeasurable.eNorm, mul_comm (∫⁻ x, ‖F x‖ₑ),
            ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
          congr 2; ring
  exact hlint_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.2)

private lemma vorticityField_far_decay {om s R_F : ℝ} (hRF : 0 < R_F)
    {F : Euclid3 → Vec3C} (hF : Integrable F volume)
    (hF_supp : ∀ x : Euclid3, R_F < ‖x‖ → F x = 0) :
    ∃ C_ζ : ℝ, 0 ≤ C_ζ ∧ ∀ y : Euclid3, 2 * R_F ≤ ‖y‖ →
      ‖vorticityField om s F y‖ ≤ C_ζ * ‖y‖ ^ (-2 : ℤ) := by
  refine ⟨80000 * ∫ x : Euclid3, ‖F x‖,
    mul_nonneg (by norm_num) (integral_nonneg fun x ↦ norm_nonneg _), fun y hy ↦ ?_⟩
  have hy0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
  let μt : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have ht_pos : ∀ᵐ p : ℝ × Euclid3 ∂(μt.prod volume), p.1 ∈ Ioi (0 : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have hmeas_g : AEStronglyMeasurable
      (fun p : ℝ × Euclid3 ↦ gradHeatKernel3 p.1 (rotE1 (om * p.1) y - p.2)) (μt.prod volume) :=
    aestronglyMeasurable_gradHeatKernel3_comp continuous_fst
      (((continuous_rotE1_mul_snd om).comp (continuous_fst.prodMk continuous_const)).sub
        continuous_snd) ht_pos
  have hmeas_F : AEStronglyMeasurable (fun p : ℝ × Euclid3 ↦ F p.2) (μt.prod volume) :=
    hF.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hdom_prod : Integrable (fun p : ℝ × Euclid3 ↦
      2 * ‖gradHeatKernel3 p.1 (rotE1 (om * p.1) y - p.2)‖ * ‖F p.2‖) (μt.prod volume) := by
    have hmeas_d : AEStronglyMeasurable (fun p : ℝ × Euclid3 ↦
        2 * ‖gradHeatKernel3 p.1 (rotE1 (om * p.1) y - p.2)‖ * ‖F p.2‖) (μt.prod volume) :=
      (aestronglyMeasurable_const.mul hmeas_g.norm).mul hmeas_F.norm
    refine ⟨hmeas_d, ?_⟩
    have hlin : ∫⁻ p, ‖2 * ‖gradHeatKernel3 p.1 (rotE1 (om * p.1) y - p.2)‖ * ‖F p.2‖‖ₑ
          ∂(μt.prod volume) ≤
        ENNReal.ofReal (80000 * ‖y‖ ^ (-2 : ℤ)) * ∫⁻ x : Euclid3, ‖F x‖ₑ := by
      rw [lintegral_prod_symm _ hmeas_d.eNorm]
      calc ∫⁻ x : Euclid3,
            (∫⁻ t, ‖2 * ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖ * ‖F x‖‖ₑ ∂μt)
          ≤ ∫⁻ x : Euclid3, ENNReal.ofReal (80000 * ‖y‖ ^ (-2 : ℤ)) * ‖F x‖ₑ := by
            refine lintegral_mono fun x ↦ ?_
            by_cases hx : R_F < ‖x‖
            · simp [hF_supp x hx]
            · push Not at hx
              obtain ⟨hg_int, hg_le⟩ :=
                integral_norm_gradHeatKernel3_rot_far (x := x) hy0 (by linarith) om
              have hg_ae : AEMeasurable
                  (fun t : ℝ ↦ ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖ₑ) μt := by
                simpa [eNorm_norm] using hg_int.aestronglyMeasurable.eNorm
              have hEq : (fun t : ℝ ↦
                  ‖2 * ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖ * ‖F x‖‖ₑ) =
                  fun t ↦ (ENNReal.ofReal 2 * ‖F x‖ₑ) *
                    ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖ₑ := by
                funext t
                rw [Real.eNorm_eq_ofReal (by positivity), ← ofReal_norm, ← ofReal_norm,
                  ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                congr 1; ring
              rw [hEq, lintegral_const_mul'' _ hg_ae]
              have hle_t : ∫⁻ t, ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖ₑ ∂μt ≤
                  ENNReal.ofReal (40000 * ‖y‖ ^ (-2 : ℤ)) := by
                have h1 : ∫⁻ t, ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖ₑ ∂μt =
                    ENNReal.ofReal
                      (∫ t in Ioi (0 : ℝ), ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖) := by
                  rw [ofReal_integral_eq_lintegral_ofReal hg_int
                    (ae_of_all _ fun _ ↦ norm_nonneg _)]
                  exact lintegral_congr fun t ↦ (ofReal_norm _).symm
                rw [h1]
                exact ENNReal.ofReal_le_ofReal hg_le
              calc (ENNReal.ofReal 2 * ‖F x‖ₑ) *
                    (∫⁻ t, ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖ₑ ∂μt)
                  ≤ (ENNReal.ofReal 2 * ‖F x‖ₑ) * ENNReal.ofReal (40000 * ‖y‖ ^ (-2 : ℤ)) :=
                    mul_le_mul' le_rfl hle_t
                _ = ENNReal.ofReal (80000 * ‖y‖ ^ (-2 : ℤ)) * ‖F x‖ₑ := by
                    rw [mul_assoc, mul_comm ‖F x‖ₑ, ← mul_assoc,
                      ← ENNReal.ofReal_mul (by norm_num)]
                    congr 2; ring
        _ = ENNReal.ofReal (80000 * ‖y‖ ^ (-2 : ℤ)) * ∫⁻ x : Euclid3, ‖F x‖ₑ :=
            lintegral_const_mul'' _ hF.aestronglyMeasurable.eNorm
    exact hlin.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.2)
  have hvk_prod : Integrable (fun p : ℝ × Euclid3 ↦ vorticityKernel om s F p.1 p.2 y)
      (μt.prod volume) :=
    hdom_prod.mono' (aestronglyMeasurable_vorticityKernel_comp om s continuous_fst continuous_snd
      continuous_const hmeas_F ht_pos)
      (ae_of_all _ fun p ↦ norm_vorticityKernel_le om s F p.1 p.2 y)
  calc ‖vorticityField om s F y‖
      ≤ ∫ t in Ioi (0 : ℝ), ‖∫ x : Euclid3, vorticityKernel om s F t x y‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), ∫ x : Euclid3,
          2 * ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖ * ‖F x‖ := by
        refine integral_mono_ae hvk_prod.integral_prod_left.norm hdom_prod.integral_prod_left ?_
        filter_upwards [hvk_prod.prod_right_ae, hdom_prod.prod_right_ae] with t hvt hdt
        exact (norm_integral_le_integral_norm _).trans
          (integral_mono hvt.norm hdt fun x ↦ norm_vorticityKernel_le om s F t x y)
    _ = ∫ x : Euclid3, ∫ t in Ioi (0 : ℝ),
          2 * ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖ * ‖F x‖ :=
        integral_integral_swap hdom_prod
    _ ≤ ∫ x : Euclid3, 80000 * ‖y‖ ^ (-2 : ℤ) * ‖F x‖ := by
        refine integral_mono hdom_prod.integral_prod_right
          (hF.norm.const_mul (80000 * ‖y‖ ^ (-2 : ℤ))) fun x ↦ ?_
        by_cases hx : R_F < ‖x‖
        · simp [hF_supp x hx]
        · push Not at hx
          obtain ⟨_, hg_le⟩ :=
            integral_norm_gradHeatKernel3_rot_far (x := x) hy0 (by linarith) om
          have hEq : (fun t : ℝ ↦ 2 * ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖ * ‖F x‖) =
              fun t ↦ (2 * ‖F x‖) * ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖ :=
            funext fun t ↦ by ring
          rw [hEq, integral_const_mul]
          calc (2 * ‖F x‖) * ∫ t in Ioi (0 : ℝ), ‖gradHeatKernel3 t (rotE1 (om * t) y - x)‖
              ≤ (2 * ‖F x‖) * (40000 * ‖y‖ ^ (-2 : ℤ)) :=
                mul_le_mul_of_nonneg_left hg_le (by positivity)
            _ = 80000 * ‖y‖ ^ (-2 : ℤ) * ‖F x‖ := by ring
    _ = 80000 * (∫ x : Euclid3, ‖F x‖) * ‖y‖ ^ (-2 : ℤ) := by
        rw [integral_const_mul]; ring

private lemma vorticityField_curl_identity {r om s R_F : ℝ}
    (hr1 : 1 ≤ r) (hRF : 0 < R_F)
    {u F : Euclid3 → Vec3C} {π : Euclid3 → ℂ} {M_π : ℝ}
    (hu : MemLp u (ENNReal.ofReal r) volume)
    (hπ_bdd : ∀ x : Euclid3, ‖π x‖ ≤ M_π)
    (hπ_meas : AEStronglyMeasurable π volume)
    (hF : Integrable F volume)
    (hF_supp : ∀ x : Euclid3, R_F < ‖x‖ → F x = 0)
    (hmom : ∀ Φ : Euclid3 → Fin 3 → ℝ,
      (∀ j : Fin 3, IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) (fun x ↦ Φ x j)) →
      ∫ x : Euclid3, ((∑ j : Fin 3, u x j *
        ((Complex.I * (s : ℂ)) * (Φ x j : ℂ) -
          (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) +
          (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
            (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) -
          (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Φ y j)) x : ℂ)))) -
        π x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) =
        ∫ x : Euclid3, ∑ j : Fin 3, F x j * (Φ x j : ℂ)) :
    ∀ φ : Euclid3 → Fin 3 → ℝ,
      (∀ j : Fin 3, IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) (fun y ↦ φ y j)) →
      ∫ x : Euclid3, ∑ j : Fin 3, u x j * (curlReal (fun y ↦ WithLp.toLp 2 (φ y)) x j : ℂ) =
        ∫ y : Euclid3, ∑ j : Fin 3, vorticityField om s F y j * (φ y j : ℂ) := by
    intro φ hφ
    obtain ⟨hφ_cd, hφ_cs⟩ := contDiff_and_hasCompactSupport_toLp hφ
    obtain ⟨hcd_curl, hcs_curl⟩ := contDiff_and_hasCompactSupport_curlReal hφ_cd hφ_cs
    let V : ℝ → Euclid3 → Euclid3 :=
      fun t x ↦ rotHeatReal om t (curlReal (fun y ↦ WithLp.toLp 2 (φ y))) x
    let h : ℝ → ℂ := fun t ↦
      Complex.exp (-(Complex.I * (s : ℂ) * (t : ℂ))) *
        ∫ x : Euclid3, ∑ j : Fin 3, u x j * (V t x j : ℂ)
    let g : ℝ → ℂ := fun t ↦
      Complex.exp (-(Complex.I * (s : ℂ) * (t : ℂ))) *
        ∫ x : Euclid3, ∑ j : Fin 3, F x j * (V t x j : ℂ)
    -- Step 4a: Derivative `HasDerivAt h (-g t) t` for all `t > 0`.
    have hh_deriv : ∀ t : ℝ, 0 < t → HasDerivAt h (-g t) t := by
      intro t ht
      let T : ℝ := t + 1
      obtain ⟨C, hC0, hC_bd⟩ :=
        exists_uniform_bounds_rotHeatReal om hcd_curl hcs_curl (by positivity : 0 < T)
      let Fint : ℝ → Euclid3 → ℂ := fun τ x ↦ ∑ j : Fin 3, u x j * (V τ x j : ℂ)
      let Fint' : ℝ → Euclid3 → ℂ := fun τ x ↦ ∑ j : Fin 3, u x j *
        ((om * crossE1Euclid3 (V τ x) j -
          om * ∑ k : Fin 3, crossE1Euclid3 x k * partialDerivReal k (fun y ↦ V τ y j) x +
          ∑ m : Fin 3, partialDerivReal m (partialDerivReal m (fun y ↦ V τ y j)) x : ℝ) : ℂ)
      let B : Euclid3 → ℝ := fun x ↦ 3 * ((|om| + 3 * |om| + 3) * C) *
        (‖u x‖ * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹)
      have hB_int : Integrable B volume :=
        (integrable_norm_mul_inv_one_add_sq_cube hr1 hu).const_mul _
      have hI : Ioo (t / 2) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
      have hF_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (Fint τ) volume := by
        filter_upwards [hI] with τ _
        have hV_c : Continuous (V τ) := (contDiff_rotHeatReal om τ hcd_curl hcs_curl).continuous
        refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          ((EuclideanSpace.proj (𝕜 := ℂ) j : Vec3C →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
            hu.aestronglyMeasurable).mul
            (Complex.continuous_ofReal.comp
              ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hV_c)).aestronglyMeasurable
      have hF_int : Integrable (Fint t) volume := by
        refine ((integrable_norm_mul_inv_one_add_sq_cube hr1 hu).const_mul (3 * C)).mono'
          hF_meas.self_of_nhds (ae_of_all _ fun x ↦ ?_)
        calc ‖Fint t x‖ ≤ 3 * ‖u x‖ * ‖V t x‖ := norm_sum_mul_vec3C_real_le (u x) (V t x)
          _ ≤ 3 * ‖u x‖ * (C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) :=
            mul_le_mul_of_nonneg_left (hC_bd t ⟨ht, by dsimp [T]; linarith⟩ x).1 (by positivity)
          _ = 3 * C * (‖u x‖ * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) := by ring
      have hF'_meas : AEStronglyMeasurable (Fint' t) volume := by
        have hV_cd : ContDiff ℝ ∞ (V t) := contDiff_rotHeatReal om t hcd_curl hcs_curl
        have hVc_cd : ∀ j : Fin 3, ContDiff ℝ ∞ (fun y ↦ V t y j) :=
          fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hV_cd
        refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          ((EuclideanSpace.proj (𝕜 := ℂ) j : Vec3C →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
            hu.aestronglyMeasurable).mul (Complex.continuous_ofReal.comp ?_).aestronglyMeasurable
        have hc1 : Continuous (fun x ↦ om * crossE1Euclid3 (V t x) j) := by
          refine continuous_const.mul ?_
          fin_cases j
          · exact continuous_const
          · exact (hVc_cd 2).continuous.neg
          · exact (hVc_cd 1).continuous
        have hc2 : Continuous (fun x ↦ om * ∑ k : Fin 3, crossE1Euclid3 x k *
            partialDerivReal k (fun y ↦ V t y j) x) :=
          continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
            (contDiff_crossE1Euclid3_apply k).continuous.mul
              (contDiff_partialDerivReal k (hVc_cd j)).continuous)
        have hc3 : Continuous (fun x ↦ ∑ m : Fin 3,
            partialDerivReal m (partialDerivReal m (fun y ↦ V t y j)) x) :=
          continuous_finsetSum Finset.univ fun m _ ↦
            (contDiff_partialDerivReal m (contDiff_partialDerivReal m (hVc_cd j))).continuous
        exact (hc1.sub hc2).add hc3
      have hbound_pt : ∀ x : Euclid3, ∀ τ ∈ Ioo (t / 2) (t + 1), ‖Fint' τ x‖ ≤ B x := by
        intro x τ hτ
        have hbd := hC_bd τ ⟨by linarith [hτ.1], hτ.2.le⟩ x
        calc ‖Fint' τ x‖
            ≤ ∑ j : Fin 3, ‖u x j‖ * (|om| * |crossE1Euclid3 (V τ x) j| +
                |om| * ∑ k : Fin 3, |crossE1Euclid3 x k| *
                  |partialDerivReal k (fun y ↦ V τ y j) x| +
                ∑ m : Fin 3, |partialDerivReal m (partialDerivReal m (fun y ↦ V τ y j)) x|) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              have h1 := abs_add_le (om * crossE1Euclid3 (V τ x) j -
                om * ∑ k : Fin 3, crossE1Euclid3 x k * partialDerivReal k (fun y ↦ V τ y j) x)
                (∑ m : Fin 3, partialDerivReal m (partialDerivReal m (fun y ↦ V τ y j)) x)
              have h2 := abs_sub (om * crossE1Euclid3 (V τ x) j)
                (om * ∑ k : Fin 3, crossE1Euclid3 x k * partialDerivReal k (fun y ↦ V τ y j) x)
              have h3 : |∑ k : Fin 3, crossE1Euclid3 x k *
                  partialDerivReal k (fun y ↦ V τ y j) x| ≤
                  ∑ k : Fin 3, |crossE1Euclid3 x k| * |partialDerivReal k (fun y ↦ V τ y j) x| :=
                (Finset.abs_sum_le_sum_abs _ _).trans_eq
                  (Finset.sum_congr rfl fun k _ ↦ abs_mul _ _)
              have h4 : |∑ m : Fin 3,
                  partialDerivReal m (partialDerivReal m (fun y ↦ V τ y j)) x| ≤
                  ∑ m : Fin 3, |partialDerivReal m (partialDerivReal m (fun y ↦ V τ y j)) x| :=
                Finset.abs_sum_le_sum_abs _ _
              rw [abs_mul, abs_mul] at h2
              have h5 := mul_le_mul_of_nonneg_left h3 (abs_nonneg om)
              linarith
          _ ≤ ∑ _j : Fin 3, ‖u x‖ * ((|om| + 3 * |om| + 3) * C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) := by
              refine Finset.sum_le_sum fun j _ ↦ mul_le_mul (norm_proj_le_vec3C (u x) j) ?_
                (by positivity) (norm_nonneg _)
              have hc1 : |crossE1Euclid3 (V τ x) j| ≤ C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by
                fin_cases j
                · simp only [Fin.zero_eta, Fin.isValue, crossE1Euclid3_zero, abs_zero]; positivity
                · simpa [crossE1Euclid3_one] using (norm_proj_le_euclid3 (V τ x) 2).trans hbd.1
                · simpa [crossE1Euclid3_two] using (norm_proj_le_euclid3 (V τ x) 1).trans hbd.1
              have hc2 : ∑ k : Fin 3, |crossE1Euclid3 x k| *
                  |partialDerivReal k (fun y ↦ V τ y j) x| ≤ 3 * C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by
                calc _ ≤ ∑ _k : Fin 3, C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by
                        refine Finset.sum_le_sum fun k _ ↦ ?_
                        have hck : |crossE1Euclid3 x k| ≤ ‖x‖ := by
                          fin_cases k
                          · simp [crossE1Euclid3_zero]
                          · simpa [crossE1Euclid3_one] using norm_proj_le_euclid3 x 2
                          · simpa [crossE1Euclid3_two] using norm_proj_le_euclid3 x 1
                        exact (mul_le_mul_of_nonneg_right hck (abs_nonneg _)).trans (hbd.2.1 j k).2
                  _ = 3 * C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by simp [Finset.sum_const]; ring
              have hc3 : ∑ m : Fin 3,
                  |partialDerivReal m (partialDerivReal m (fun y ↦ V τ y j)) x| ≤
                  3 * C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by
                calc _ ≤ ∑ _m : Fin 3, C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ :=
                        Finset.sum_le_sum fun m _ ↦ hbd.2.2 j m
                  _ = 3 * C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by simp [Finset.sum_const]; ring
              have h1 := mul_le_mul_of_nonneg_left hc1 (abs_nonneg om)
              have h2 := mul_le_mul_of_nonneg_left hc2 (abs_nonneg om)
              linarith
          _ = B x := by simp [Finset.sum_const, B]; ring
      have hderiv_pt : ∀ᵐ x ∂volume, ∀ τ ∈ Ioo (t / 2) (t + 1),
          HasDerivAt (fun r ↦ Fint r x) (Fint' τ x) τ :=
        ae_of_all _ fun x τ hτ ↦ HasDerivAt.fun_sum fun j _ ↦
          ((hasDerivAt_rotHeatReal (by linarith [hτ.1]) om hcd_curl hcs_curl j
            x).ofReal_comp).const_mul (u x j)
      have hint_deriv : HasDerivAt (fun τ ↦ ∫ x : Euclid3, Fint τ x)
          (∫ x : Euclid3, Fint' t x) t :=
        (hasDerivAt_integral_of_dominated_loc_of_deriv_le hI hF_meas hF_int hF'_meas
          (ae_of_all _ hbound_pt) hB_int hderiv_pt).2
      have hexp_deriv : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-(Complex.I * (s : ℂ) * (τ : ℂ))))
          (-(Complex.I * (s : ℂ)) * Complex.exp (-(Complex.I * (s : ℂ) * (t : ℂ)))) t := by
        have hlin : HasDerivAt (fun τ : ℝ ↦ -(Complex.I * (s : ℂ) * (τ : ℂ)))
            (-(Complex.I * (s : ℂ))) t := by
          have h1 : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
          simpa using h1.const_mul (-(Complex.I * (s : ℂ)))
        simpa [mul_comm] using hlin.cexp
      refine (hexp_deriv.mul hint_deriv).congr_deriv ?_
      have hF'_int : Integrable (Fint' t) volume :=
        hB_int.mono' hF'_meas (ae_of_all _ fun x ↦ hbound_pt x t ⟨by linarith, by linarith⟩)
      have hmom_t := wholeSpace_momentum_rotHeatReal_curlReal hr1 ht hu hπ_bdd hπ_meas hF hmom hφ
      have hcomb_int : -(Complex.I * (s : ℂ)) * (∫ x : Euclid3, Fint t x) +
          ∫ x : Euclid3, Fint' t x = -(∫ x : Euclid3, ∑ j : Fin 3, F x j * (V t x j : ℂ)) := by
        rw [← integral_const_mul, ← integral_add (hF_int.const_mul _) hF'_int, ← hmom_t,
          ← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [Fint, Fint']
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum]
        ring
      dsimp only [g]
      calc (-(Complex.I * (s : ℂ)) * Complex.exp (-(Complex.I * (s : ℂ) * (t : ℂ)))) *
              (∫ x : Euclid3, Fint t x) +
            Complex.exp (-(Complex.I * (s : ℂ) * (t : ℂ))) * (∫ x : Euclid3, Fint' t x)
          = Complex.exp (-(Complex.I * (s : ℂ) * (t : ℂ))) *
              (-(Complex.I * (s : ℂ)) * (∫ x : Euclid3, Fint t x) + ∫ x : Euclid3, Fint' t x) := by
            ring
        _ = -(Complex.exp (-(Complex.I * (s : ℂ) * (t : ℂ))) *
              ∫ x : Euclid3, ∑ j : Fin 3, F x j * (V t x j : ℂ)) := by
            rw [hcomb_int]; ring
    -- Step 4b: Limit as `t → 0⁺`: `h t → ∫ x, ∑ j, u x j * (curlReal φv x j : ℂ)`.
    have hh_zero : Tendsto h (𝓝[>] (0 : ℝ))
        (𝓝 (∫ x : Euclid3, ∑ j : Fin 3, u x j *
          (curlReal (fun y ↦ WithLp.toLp 2 (φ y)) x j : ℂ))) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ Complex.exp (-(Complex.I * (s : ℂ) * (t : ℂ))))
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hc : Continuous (fun t : ℝ ↦ Complex.exp (-(Complex.I * (s : ℂ) * (t : ℂ)))) :=
          Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      obtain ⟨C, _, hC_bd⟩ := exists_uniform_bounds_rotHeatReal om hcd_curl hcs_curl zero_lt_one
      have hint0 : Tendsto (fun t : ℝ ↦ ∫ x : Euclid3, ∑ j : Fin 3, u x j * (V t x j : ℂ))
          (𝓝[>] (0 : ℝ)) (𝓝 (∫ x : Euclid3, ∑ j : Fin 3, u x j *
            (curlReal (fun y ↦ WithLp.toLp 2 (φ y)) x j : ℂ))) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun x ↦ 3 * C * (‖u x‖ * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹)) ?_ ?_
          ((integrable_norm_mul_inv_one_add_sq_cube hr1 hu).const_mul (3 * C)) ?_
        · refine Eventually.of_forall fun t ↦
            Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
              ((EuclideanSpace.proj (𝕜 := ℂ) j : Vec3C →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
                hu.aestronglyMeasurable).mul
                (Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
                  (contDiff_rotHeatReal om t hcd_curl hcs_curl).continuous)).aestronglyMeasurable
        · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
          refine ae_of_all _ fun x ↦ ?_
          calc ‖∑ j : Fin 3, u x j * (V t x j : ℂ)‖
              ≤ 3 * ‖u x‖ * ‖V t x‖ := norm_sum_mul_vec3C_real_le (u x) (V t x)
            _ ≤ 3 * ‖u x‖ * (C * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) :=
              mul_le_mul_of_nonneg_left (hC_bd t ht x).1 (by positivity)
            _ = 3 * C * (‖u x‖ * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹) := by ring
        · refine ae_of_all _ fun x ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
          have hVt := tendsto_rotHeatReal_zero om hcd_curl.continuous hcs_curl x
          have hcomp := ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto _).comp hVt
          exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hcomp)
      simpa using hexp0.mul hint0
    -- Step 4c: Limit as `t → ∞`: `h t → 0`.
    have hh_inf : Tendsto h atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let K₁ : ℝ := ∑ i : Fin 3, ∫ y : Euclid3, |curlReal (fun z ↦ WithLp.toLp 2 (φ z)) y i|
      have hK₁ : 0 ≤ K₁ := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun y ↦ abs_nonneg _
      have hr0 : 0 < r := zero_lt_one.trans_le hr1
      have hu_rp : Integrable (fun x : Euclid3 ↦ ‖u x‖ ^ r) volume := by
        have hne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
        simpa [ENNReal.toReal_ofReal hr0.le] using
          hu.integrable_norm_rpow hne0 ENNReal.ofReal_ne_top
      let Iu : ℝ := ∫ x : Euclid3, ‖u x‖ ^ r
      have hIu : 0 ≤ Iu := integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) r
      let δ : ℝ := ε / (6 * (K₁ + 1))
      have hδ : 0 < δ := by positivity
      let M_tail : ℝ := 3 * δ ^ (1 - r) * Iu * K₁
      have hMtail : 0 ≤ M_tail := by
        dsimp [M_tail]; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (Real.rpow_nonneg hδ.le _)) hIu) hK₁
      have hinv_t : Tendsto (fun t : ℝ ↦ ((4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))⁻¹)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ 4 * Real.pi * t) atTop atTop :=
          tendsto_id.const_mul_atTop (by positivity)
        have h2 : Tendsto (fun t : ℝ ↦ (4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))
            atTop atTop := h1.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp h1)
        exact tendsto_inv_atTop_zero.comp h2
      have htail_lim : Tendsto
          (fun t : ℝ ↦ M_tail * ((4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))⁻¹)
          atTop (𝓝 0) := by
        simpa using hinv_t.const_mul M_tail
      obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.1 htail_lim) (ε / 2) (half_pos hε)
      refine ⟨max T₀ 1, fun t ht ↦ ?_⟩
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right T₀ 1).trans ht)
      obtain ⟨hV_linf, hV_int, hV_l1⟩ := norm_and_l1_rotHeatReal ht0 om hcd_curl.continuous hcs_curl
      let Bt : ℝ := ((4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))⁻¹ * K₁
      have hBt_nn : 0 ≤ Bt := by dsimp [Bt]; positivity
      have hdom_t : Integrable (fun x : Euclid3 ↦
          3 * (δ * ‖V t x‖ + δ ^ (1 - r) * ‖u x‖ ^ r * Bt)) volume :=
        ((hV_int.norm.const_mul δ).add ((hu_rp.const_mul (δ ^ (1 - r))).mul_const Bt)).const_mul 3
      have hpt_t : ∀ x : Euclid3, ‖∑ j : Fin 3, u x j * (V t x j : ℂ)‖ ≤
          3 * (δ * ‖V t x‖ + δ ^ (1 - r) * ‖u x‖ ^ r * Bt) := fun x ↦ by
        calc ‖∑ j : Fin 3, u x j * (V t x j : ℂ)‖
            ≤ 3 * (‖u x‖ * ‖V t x‖) := by
              simpa [mul_assoc] using norm_sum_mul_vec3C_real_le (u x) (V t x)
          _ ≤ 3 * (δ * ‖V t x‖ + δ ^ (1 - r) * ‖u x‖ ^ r * Bt) :=
              mul_le_mul_of_nonneg_left
                (mul_le_split_rpow hr1 hδ (norm_nonneg _) (norm_nonneg _) (hV_linf x))
                (by norm_num)
      have hint_uV : Integrable (fun x : Euclid3 ↦ ∑ j : Fin 3, u x j * (V t x j : ℂ)) volume := by
        have hm : AEStronglyMeasurable (fun x ↦ ∑ j : Fin 3, u x j * (V t x j : ℂ)) volume :=
          Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
            ((EuclideanSpace.proj (𝕜 := ℂ) j : Vec3C →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
              hu.aestronglyMeasurable).mul
              (Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
                (contDiff_rotHeatReal om t hcd_curl hcs_curl).continuous)).aestronglyMeasurable
        exact hdom_t.mono' hm (ae_of_all _ hpt_t)
      rw [dist_zero_right]
      have hnorm_h : ‖h t‖ = ‖∫ x : Euclid3, ∑ j : Fin 3, u x j * (V t x j : ℂ)‖ := by
        dsimp only [h]
        rw [norm_mul, show -(Complex.I * (s : ℂ) * (t : ℂ)) = ((-s * t : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [hnorm_h]
      have hterm1 : 3 * δ * K₁ < ε / 2 := by
        dsimp only [δ]
        have hpos : 0 < 6 * (K₁ + 1) := by positivity
        have h1 : 3 * (ε / (6 * (K₁ + 1))) * K₁ = (ε / 2) * (K₁ / (K₁ + 1)) := by
          field_simp [hpos.ne']; ring
        rw [h1]
        have hlt1 : K₁ / (K₁ + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
        nlinarith
      have hterm2 : M_tail * ((4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))⁻¹ < ε / 2 := by
        have hdt := hT₀ t ((le_max_left T₀ 1).trans ht)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdt
        exact hdt
      calc ‖∫ x : Euclid3, ∑ j : Fin 3, u x j * (V t x j : ℂ)‖
          ≤ ∫ x : Euclid3, ‖∑ j : Fin 3, u x j * (V t x j : ℂ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x : Euclid3, 3 * (δ * ‖V t x‖ + δ ^ (1 - r) * ‖u x‖ ^ r * Bt) :=
            integral_mono hint_uV.norm hdom_t hpt_t
        _ = 3 * (δ * (∫ x : Euclid3, ‖V t x‖) + δ ^ (1 - r) * Iu * Bt) := by
            rw [integral_const_mul, integral_add (hV_int.norm.const_mul δ)
              ((hu_rp.const_mul _).mul_const _), integral_const_mul, integral_mul_const,
              integral_const_mul]
        _ ≤ 3 * (δ * K₁ + δ ^ (1 - r) * Iu * Bt) := by
            gcongr
        _ = 3 * δ * K₁ + M_tail * ((4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t))⁻¹ := by
            dsimp [M_tail, Bt]; ring
        _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
        _ = ε := add_halves ε
    -- Step 4d: Fubini for `∫ t in Ioi 0, g t = ∫ y, ∑ j, vorticityField om s F y j * (φ y j : ℂ)`.
    have hphi_cont : Continuous (fun y : Euclid3 ↦ WithLp.toLp 2 (φ y)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ (hφ j).2.1.continuous)
    have hphi_cs : HasCompactSupport (fun y : Euclid3 ↦ WithLp.toLp 2 (φ y)) := by
      have hsub : tsupport (fun y : Euclid3 ↦ WithLp.toLp 2 (φ y)) ⊆
          ⋃ j : Fin 3, tsupport (fun y ↦ φ y j) := by
        refine closure_minimal (fun y hy ↦ ?_)
          (isClosed_iUnion_of_finite fun j ↦ isClosed_tsupport _)
        by_contra hmem; simp only [mem_iUnion, not_exists] at hmem
        apply hy; ext j
        exact image_eq_zero_of_notMem_tsupport (f := fun y ↦ φ y j) (hmem j)
      exact (isCompact_iUnion fun j ↦ (hφ j).1).of_isClosed_subset (isClosed_tsupport _) hsub
    obtain ⟨M, Bφ, hM1, hBφ0, hphi_supp, hphi_bdd⟩ :=
      exists_support_radius_and_bound hphi_cont hphi_cs
    let M₁ : ℝ := M + 1
    have hM0 : 0 < M₁ := by dsimp [M₁]; linarith
    have hphi_zero_out : ∀ y : Euclid3, M₁ ≤ ‖y‖ → ∀ j : Fin 3, φ y j = 0 := fun y hy j ↦ by
      have hgt : M < ‖y‖ := by dsimp [M₁] at hy; linarith
      exact congrArg (fun v : Euclid3 ↦ v j) (hphi_supp y hgt)
    let μt : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
    let μy : Measure Euclid3 := volume.restrict (ball (0 : Euclid3) M₁)
    let H : (ℝ × Euclid3) × Euclid3 → ℂ := fun q ↦
      ∑ j : Fin 3, vorticityKernel om s F q.1.1 q.1.2 q.2 j * (φ q.2 j : ℂ)
    have htrip := integrable_vorticityKernel_ball (om := om) (s := s) hRF hM0 hF hF_supp
    have hH_int : Integrable H ((μt.prod volume).prod μy) := by
      have hH_meas : AEStronglyMeasurable H ((μt.prod volume).prod μy) :=
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          ((EuclideanSpace.proj (𝕜 := ℂ) j : Vec3C →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
            htrip.aestronglyMeasurable).mul
            (Complex.continuous_ofReal.comp
              ((hφ j).2.1.continuous.comp continuous_snd)).aestronglyMeasurable
      refine (htrip.norm.const_mul (3 * Bφ)).mono' hH_meas (ae_of_all _ fun q ↦ ?_)
      calc ‖H q‖ ≤ 3 * ‖vorticityKernel om s F q.1.1 q.1.2 q.2‖ * ‖WithLp.toLp 2 (φ q.2)‖ :=
            norm_sum_mul_vec3C_real_le _ (WithLp.toLp 2 (φ q.2))
        _ ≤ 3 * ‖vorticityKernel om s F q.1.1 q.1.2 q.2‖ * Bφ :=
            mul_le_mul_of_nonneg_left (hphi_bdd q.2) (by positivity)
        _ = 3 * Bφ * ‖vorticityKernel om s F q.1.1 q.1.2 q.2‖ := by ring
    have hg_eq_iter : ∀ t ∈ Ioi (0 : ℝ),
        g t = ∫ x : Euclid3, (∫ y, H ((t, x), y) ∂μy) := fun t ht ↦ by
      dsimp only [g]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [V]
      rw [sum_mul_ofRealVec3_rotHeatReal_curlReal ht om s F hφ x]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        have hge : M₁ ≤ ‖y‖ := by simpa [mem_ball_zero_iff] using hy
        simp [hphi_zero_out y hge]).symm
    have hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume :=
      hH_int.integral_prod_left.integral_prod_left.congr
        ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht ↦ (hg_eq_iter t ht).symm))
    have hg_fubini : ∫ t in Ioi (0 : ℝ), g t =
        ∫ y : Euclid3, ∑ j : Fin 3, vorticityField om s F y j * (φ y j : ℂ) := by
      have h1 : ∫ t in Ioi (0 : ℝ), g t =
          ∫ p, (∫ y, H (p, y) ∂μy) ∂(μt.prod volume) := by
        rw [integral_prod _ hH_int.integral_prod_left]
        exact setIntegral_congr_fun measurableSet_Ioi hg_eq_iter
      rw [h1, integral_integral_swap hH_int]
      have h2 : ∫ y, (∫ p, H (p, y) ∂(μt.prod volume)) ∂μy =
          ∫ y, (∑ j : Fin 3, vorticityField om s F y j * (φ y j : ℂ)) ∂μy := by
        refine integral_congr_ae ?_
        filter_upwards [htrip.prod_left_ae] with y hy
        have hproj_int : ∀ j : Fin 3, Integrable
            (fun p : ℝ × Euclid3 ↦ vorticityKernel om s F p.1 p.2 y j * (φ y j : ℂ))
            (μt.prod volume) := fun j ↦
          ((EuclideanSpace.proj (𝕜 := ℂ) j : Vec3C →L[ℂ] ℂ).integrable_comp hy).mul_const _
        have hsum_eq : (fun p : ℝ × Euclid3 ↦ H (p, y)) =
            fun p ↦ ∑ j : Fin 3, vorticityKernel om s F p.1 p.2 y j * (φ y j : ℂ) := rfl
        rw [hsum_eq, integral_finsetSum Finset.univ fun j _ ↦ hproj_int j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_mul_const]
        congr 1
        have hproj := (EuclideanSpace.proj (𝕜 := ℂ) j : Vec3C →L[ℂ] ℂ).integral_comp_comm hy
        change (∫ p, (EuclideanSpace.proj (𝕜 := ℂ) j) (vorticityKernel om s F p.1 p.2 y)
            ∂(μt.prod volume)) =
          (EuclideanSpace.proj (𝕜 := ℂ) j) (vorticityField om s F y)
        rw [hproj]
        congr 1
        exact integral_prod _ hy
      rw [h2]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        have hge : M₁ ≤ ‖y‖ := by simpa [mem_ball_zero_iff] using hy
        simp [hphi_zero_out y hge]
    -- Step 4e: FTC on `[ε, T]`, send `T → ∞` then `ε → 0⁺`.
    have h_eq_Ioi : ∀ ε : ℝ, 0 < ε → h ε = ∫ t in Ioi ε, g t := by
      intro ε hε
      have h_ftc : ∀ T : ℝ, ε ≤ T → h ε - h T = ∫ t in ε..T, g t := fun T hεT ↦ by
        have hg_iv : IntervalIntegrable g volume ε T := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hεT]
          exact hg_int.mono_set fun t ht ↦ lt_of_lt_of_le hε ht.1.le
        have hd_iv : ∀ t ∈ uIcc ε T, HasDerivAt h (-g t) t := fun t ht ↦ by
          rw [uIcc_of_le hεT] at ht
          exact hh_deriv t (lt_of_lt_of_le hε ht.1)
        have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_iv hg_iv.neg
        rw [intervalIntegral.integral_neg] at hsub
        calc h ε - h T = -(h T - h ε) := by ring
          _ = -(-∫ t in ε..T, g t) := by rw [← hsub]
          _ = ∫ t in ε..T, g t := neg_neg _
      have hT_lhs : Tendsto (fun T : ℝ ↦ h ε - h T) atTop (𝓝 (h ε)) := by
        simpa using tendsto_const_nhds.sub hh_inf
      have hT_rhs : Tendsto (fun T : ℝ ↦ ∫ t in ε..T, g t) atTop (𝓝 (∫ t in Ioi ε, g t)) :=
        intervalIntegral_tendsto_integral_Ioi ε (hg_int.mono_set (Ioi_subset_Ioi hε.le)) tendsto_id
      have hT_rhs' : Tendsto (fun T : ℝ ↦ h ε - h T) atTop (𝓝 (∫ t in Ioi ε, g t)) :=
        hT_rhs.congr' (eventually_atTop.2 ⟨ε, fun T hT ↦ (h_ftc T hT).symm⟩)
      exact tendsto_nhds_unique hT_lhs hT_rhs'
    have hIoi_lim : Tendsto (fun ε : ℝ ↦ ∫ t in Ioi ε, g t) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ t in Ioi (0 : ℝ), g t)) := by
      have hEq : ∀ ε : ℝ, 0 < ε → ∫ t in Ioi ε, g t =
          ∫ t in Ioi (0 : ℝ), (Ioi ε).indicator g t := fun ε hε ↦ by
        rw [setIntegral_indicator measurableSet_Ioi,
          inter_eq_self_of_subset_right (Ioi_subset_Ioi hε.le)]
      have hdom : Tendsto (fun ε : ℝ ↦ ∫ t in Ioi (0 : ℝ), (Ioi ε).indicator g t)
          (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Ioi (0 : ℝ), g t)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
          (Eventually.of_forall fun ε ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioi)
          (Eventually.of_forall fun ε ↦ ae_of_all _ fun t ↦ norm_indicator_le_norm_self g t)
          hg_int.norm ?_
        refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht ↦ ?_)
        have hmem : Ioo (0 : ℝ) t ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT ht
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hmem] with ε hε
        exact (indicator_of_mem hε.2 g).symm
      exact hdom.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hEq ε hε).symm)
    have hh_lim2 : Tendsto h (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Ioi (0 : ℝ), g t)) :=
      hIoi_lim.congr' (by
        filter_upwards [self_mem_nhdsWithin] with ε hε; exact (h_eq_Ioi ε hε).symm)
    rw [tendsto_nhds_unique hh_zero hh_lim2, hg_fubini]

/-- Local integrability, measurability, far-field $O(\|y\|^{-2})$ decay, and curl-vorticity
duality identity for `vorticityField om s F`. -/
theorem vorticityField_properties_and_curl_identity {r om s R_F : ℝ}
    (hr1 : 1 ≤ r) (hRF : 0 < R_F)
    {u F : Euclid3 → Vec3C} {π : Euclid3 → ℂ} {M_π : ℝ}
    (hu : MemLp u (ENNReal.ofReal r) volume)
    (hπ_bdd : ∀ x : Euclid3, ‖π x‖ ≤ M_π)
    (hπ_meas : AEStronglyMeasurable π volume)
    (hF : Integrable F volume)
    (hF_supp : ∀ x : Euclid3, R_F < ‖x‖ → F x = 0)
    (hmom : ∀ Φ : Euclid3 → Fin 3 → ℝ,
      (∀ j : Fin 3, IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) (fun x ↦ Φ x j)) →
      ∫ x : Euclid3, ((∑ j : Fin 3, u x j *
        ((Complex.I * (s : ℂ)) * (Φ x j : ℂ) -
          (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) +
          (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
            (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) -
          (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Φ y j)) x : ℂ)))) -
        π x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) =
        ∫ x : Euclid3, ∑ j : Fin 3, F x j * (Φ x j : ℂ)) :
    (∀ M : ℝ, 0 < M → IntegrableOn (vorticityField om s F) (ball (0 : Euclid3) M) volume) ∧
    AEStronglyMeasurable (vorticityField om s F) volume ∧
    (∃ C_ζ : ℝ, 0 ≤ C_ζ ∧ ∀ y : Euclid3, 2 * R_F ≤ ‖y‖ →
      ‖vorticityField om s F y‖ ≤ C_ζ * ‖y‖ ^ (-2 : ℤ)) ∧
    (∀ φ : Euclid3 → Fin 3 → ℝ,
      (∀ j : Fin 3, IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) (fun y ↦ φ y j)) →
      ∫ x : Euclid3, ∑ j : Fin 3, u x j * (curlReal (fun y ↦ WithLp.toLp 2 (φ y)) x j : ℂ) =
        ∫ y : Euclid3, ∑ j : Fin 3, vorticityField om s F y j * (φ y j : ℂ)) := by
  have hloc_ball : ∀ M : ℝ, 0 < M →
      IntegrableOn (vorticityField om s F) (ball (0 : Euclid3) M) volume := fun M hM ↦ by
    have htrip := integrable_vorticityKernel_ball (om := om) (s := s) hRF hM hF hF_supp
    have h1 := htrip.integral_prod_right
    have h2 : (fun y : Euclid3 ↦ ∫ p : ℝ × Euclid3,
        vorticityKernel om s F p.1 p.2 y ∂((volume.restrict (Ioi (0 : ℝ))).prod volume)) =ᵐ[
          volume.restrict (ball (0 : Euclid3) M)] vorticityField om s F := by
      filter_upwards [htrip.prod_left_ae] with y hy
      exact integral_prod _ hy
    exact h1.congr h2
  have hmeas_all : AEStronglyMeasurable (vorticityField om s F) volume := by
    have hcov : (⋃ n : ℕ, ball (0 : Euclid3) (n + 1 : ℝ)) = Set.univ := by
      ext y; simp only [mem_iUnion, mem_ball_zero_iff, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
      exact ⟨n, by linarith⟩
    rw [← Measure.restrict_univ (μ := volume), ← hcov]
    exact aestronglyMeasurable_iUnion_iff.2 fun n ↦
      (hloc_ball (n + 1 : ℝ) (by positivity)).aestronglyMeasurable
  exact ⟨hloc_ball, hmeas_all, vorticityField_far_decay hRF hF hF_supp,
    vorticityField_curl_identity hr1 hRF hu hπ_bdd hπ_meas hF hF_supp hmom⟩

end VorticityField

end TauCeti.PDE
