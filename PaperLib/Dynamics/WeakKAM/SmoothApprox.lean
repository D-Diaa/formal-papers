/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.WeakKAM.Viscosity
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

import PaperLib.Dynamics.WeakKAM.CurveVelocity
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Convex.Integral
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Smooth Approximation of Viscosity Subsolutions

Local Euclidean mollification of Lipschitz functions with Fréchet-derivative integral
representations, pointwise differentiability inequalities for Crandall–Lions viscosity
subsolutions, and global smooth approximation of stationary viscosity subsolutions on compact
Riemannian manifolds without boundary via partition-of-unity gluing and Jensen's inequality.

## Main declarations

- `Dynamics.le_zero_of_isManifoldHJViscositySubsolution_of_hasMFDerivAt`,
  `Dynamics.le_of_isStationaryHJSubsolution_of_hasMFDerivAt`: viscosity subsolution differential
  inequality at any point of manifold Fréchet differentiability.
- `Dynamics.fderiv_normed_convolution_eq_integral`: Fréchet derivative of the convolution of a
  globally Lipschitz function with a normalized smooth bump as a Bochner integral.
- `Dynamics.exists_contMDiff_approx_of_isStationaryHJSubsolution`: global $C^\infty$ uniform
  approximation of continuous stationary viscosity subsolutions with $\varepsilon$-approximate
  subsolution inequality on compact smooth Riemannian manifolds without boundary.
-/

@[expose] public section

namespace Dynamics

open Bundle ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff Convolution ENNReal Manifold NNReal Topology

/-! ### Viscosity subsolution inequality at differentiability points -/

section DifferentiabilityPoint

private lemma exists_contDiff_one_isLocalMax_zero_of_hasFDerivAt
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : F → ℝ} (hf0 : f 0 = 0) (hf : HasFDerivAt f (0 : F →L[ℝ] ℝ) 0) :
    ∃ ψ : F → ℝ, ContDiff ℝ 1 ψ ∧ HasFDerivAt ψ (0 : F →L[ℝ] ℝ) 0 ∧
      IsLocalMax (fun z ↦ f z - ψ z) 0 := by
  classical
  have hbound :
      ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ z : F, ‖z‖ ≤ r → f z ≤ ε * ‖z‖ := by
    intro ε hε
    have hlo := hf.isLittleO
    rw [Asymptotics.isLittleO_iff] at hlo
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hlo hε)
    refine ⟨r / 2, half_pos hr, fun z hz ↦ ?_⟩
    have hz_ball : z ∈ ball (0 : F) r := mem_ball_zero_iff.2 (hz.trans_lt (half_lt_self hr))
    have h1 := hball hz_ball
    simp only [hf0, sub_zero, zero_apply, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  choose r hr_pos hr_le using fun n : ℕ ↦ hbound ((1 / 2 : ℝ) ^ (n + 2)) (by positivity)
  let δ : ℕ → ℝ := Nat.rec (r 0) fun n prev ↦ min (prev / 2) (r (n + 1))
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by
    induction n with
    | zero => exact hr_pos 0
    | succ n ih => exact lt_min (half_pos ih) (hr_pos (n + 1))
  have hδ_le_r : ∀ n, δ n ≤ r n := fun n ↦ by
    cases n with
    | zero => exact le_rfl
    | succ n => exact min_le_right _ _
  have hδ_half : ∀ n, δ (n + 1) ≤ δ n / 2 := fun _ ↦ min_le_left _ _
  have hδ_pow : ∀ n, δ n ≤ δ 0 / (2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      calc δ (n + 1) ≤ δ n / 2 := hδ_half n
        _ ≤ (δ 0 / (2 : ℝ) ^ n) / 2 := by gcongr
        _ = δ 0 / (2 : ℝ) ^ (n + 1) := by ring
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ δ 0 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [div_eq_mul_inv, inv_pow] using (tendsto_const_nhds (x := δ 0)).mul hpow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n ↦ (hδ_pos n).le) hδ_pow
  let term : ℕ → ℝ → ℝ := fun n t ↦
    (1 / 2 : ℝ) ^ (n + 1) * Real.smoothTransition (t / δ (n + 1))
  let w : ℝ → ℝ := fun t ↦ ∑' n : ℕ, term n t
  have hsum_half : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
  have hterm_norm : ∀ n t, ‖term n t‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n t ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.smoothTransition.nonneg _))]
    exact mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)
  have hw_cont : Continuous w :=
    continuous_tsum (fun n ↦ continuous_const.mul
      ((Real.smoothTransition.contDiff (n := 0)).continuous.comp (continuous_id.div_const _)))
      hsum_half hterm_norm
  have hw_zero : w 0 = 0 := by
    simp [w, term, Real.smoothTransition.zero_of_nonpos le_rfl]
  have hw_nonneg : ∀ t, 0 ≤ w t := fun t ↦
    tsum_nonneg fun n ↦ mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
  have hw_mono : Monotone w := fun s t hst ↦ by
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (hsum_half.of_norm_bounded fun n ↦ hterm_norm n s)
      (hsum_half.of_norm_bounded fun n ↦ hterm_norm n t)
    exact mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right hst (hδ_pos (n + 1)).le)) (by positivity)
  let G : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, w t
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (w s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 s)
      (hw_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hw_cont.continuousAt
  let ψ : F → ℝ := fun z ↦ G (2 * ‖z‖)
  have hψ0 : ψ 0 = 0 := by simp [ψ, G]
  have hψ_at0 : HasFDerivAt ψ (0 : F →L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_tendsto]
    have hlim : Tendsto (fun z : F ↦ 2 * w (2 * ‖z‖)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun z : F ↦ (2 : ℝ) * w ((2 : ℝ) * ‖z‖)) :=
        continuous_const.mul (hw_cont.comp (continuous_const.mul continuous_norm))
      simpa [hw_zero] using hc.tendsto 0
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with z hz
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg two_pos.le (hw_nonneg _))] at hz
    have hG_le : G (2 * ‖z‖) ≤ 2 * ‖z‖ * w (2 * ‖z‖) := by
      have h1 : ∫ t in (0 : ℝ)..(2 * ‖z‖), w t ≤
          ∫ _ in (0 : ℝ)..(2 * ‖z‖), w (2 * ‖z‖) :=
        intervalIntegral.integral_mono_on (by positivity)
          (hw_cont.intervalIntegrable 0 (2 * ‖z‖)) intervalIntegrable_const
          fun t ht ↦ hw_mono ht.2
      simpa [G] using h1
    have hG_nn : 0 ≤ G (2 * ‖z‖) :=
      intervalIntegral.integral_nonneg (by positivity) fun t _ ↦ hw_nonneg t
    have hG0 : G 0 = 0 := by simp [G]
    dsimp only [ψ]
    simp only [sub_zero, zero_apply, norm_zero, mul_zero, hG0, Real.dist_eq, Real.norm_eq_abs,
      abs_of_nonneg hG_nn]
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 (norm_nonneg z)) hG_nn)]
    rcases eq_or_ne ‖z‖ 0 with h0 | hne
    · simp [h0, hε]
    · calc ‖z‖⁻¹ * G (2 * ‖z‖)
          ≤ ‖z‖⁻¹ * (2 * ‖z‖ * w (2 * ‖z‖)) := by gcongr
        _ = 2 * w (2 * ‖z‖) := by field_simp
        _ < ε := hz
  let ψ' : F → (F →L[ℝ] ℝ) := fun z ↦
    if z = 0 then 0 else ((2 : ℝ) * w ((2 : ℝ) * ‖z‖)) • fderiv ℝ (norm : F → ℝ) z
  have hψ_deriv : ∀ z : F, HasFDerivAt ψ (ψ' z) z := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; simpa [ψ'] using hψ_at0
    · have hnorm : HasFDerivAt (fun x : F ↦ (2 : ℝ) * ‖x‖)
          ((2 : ℝ) • fderiv ℝ (norm : F → ℝ) z) z :=
        ((contDiffAt_norm ℝ hz).differentiableAt one_ne_zero).hasFDerivAt.const_mul (2 : ℝ)
      refine ((hG_deriv (2 * ‖z‖)).comp_hasFDerivAt z hnorm).congr_fderiv ?_
      dsimp only [ψ']; split_ifs; ext v; simp [mul_comm]; ring
  have hψ'_cont : Continuous ψ' := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hlim :
          Tendsto (fun x : F ↦ (2 : ℝ) * w ((2 : ℝ) * ‖x‖)) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun x : F ↦ (2 : ℝ) * w ((2 : ℝ) * ‖x‖)) :=
          continuous_const.mul (hw_cont.comp (continuous_const.mul continuous_norm))
        simpa [hw_zero] using hc.tendsto 0
      filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with x hx
      simp only [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg two_pos.le (hw_nonneg _))] at hx
      simp only [ψ', ↓reduceIte, dist_zero_right]
      split_ifs with hxz
      · simpa using hε
      · have hlip : LipschitzWith 1 (norm : F → ℝ) := lipschitzWith_one_norm
        have hfn : ‖fderiv ℝ (norm : F → ℝ) x‖ ≤ 1 := by
          simpa using norm_fderiv_le_of_lipschitz ℝ hlip
        calc ‖((2 : ℝ) * w ((2 : ℝ) * ‖x‖)) • fderiv ℝ (norm : F → ℝ) x‖
            = 2 * w (2 * ‖x‖) * ‖fderiv ℝ (norm : F → ℝ) x‖ := by
              rw [norm_smul, Real.norm_of_nonneg (mul_nonneg two_pos.le (hw_nonneg _))]
          _ ≤ 2 * w (2 * ‖x‖) * 1 :=
              mul_le_mul_of_nonneg_left hfn (mul_nonneg two_pos.le (hw_nonneg _))
          _ < ε := by simpa using hx
    · have hcont_nz : ContinuousAt (fun x : F ↦
          ((2 : ℝ) * w ((2 : ℝ) * ‖x‖)) • fderiv ℝ (norm : F → ℝ) x) z :=
        ((continuous_const (y := (2 : ℝ))).mul
          (hw_cont.comp
            ((continuous_const (y := (2 : ℝ))).mul continuous_norm))).continuousAt.smul
          ((contDiffAt_norm ℝ hz).continuousAt_fderiv one_ne_zero)
      refine hcont_nz.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with x hx
      simp [ψ', hx]
  refine ⟨ψ, contDiff_one_iff_hasFDerivAt.2 ⟨ψ', hψ'_cont, hψ_deriv⟩, hψ_at0, ?_⟩
  rw [IsLocalMax, IsMaxFilter]
  filter_upwards [ball_mem_nhds (0 : F) (hδ_pos 0)] with z hz
  classical
  simp only [hf0, hψ0, sub_zero]
  rcases eq_or_ne z 0 with rfl | hnz
  · simp [hf0, hψ0]
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.2 hnz
    have hnorm_le : ‖z‖ ≤ δ 0 := (mem_ball_zero_iff.1 hz).le
    have hex : ∃ k : ℕ, δ k < ‖z‖ :=
      ((tendsto_order.1 hδ_tendsto).2 ‖z‖ hnorm_pos).exists
    let k := @Nat.find (fun n ↦ δ n < ‖z‖) (Classical.decPred _) hex
    have hk_lt : δ k < ‖z‖ :=
      @Nat.find_spec (fun n ↦ δ n < ‖z‖) (Classical.decPred _) hex
    have hk_ne : k ≠ 0 := by
      intro h0
      rw [h0] at hk_lt
      linarith
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    have hn_le : ‖z‖ ≤ δ n :=
      not_lt.1 (@Nat.find_min (fun n ↦ δ n < ‖z‖) (Classical.decPred _) hex n (by omega))
    have hn_lt : δ (n + 1) < ‖z‖ := by simpa [hn] using hk_lt
    have hfz : f z ≤ (1 / 2 : ℝ) ^ (n + 2) * ‖z‖ := hr_le n z (hn_le.trans (hδ_le_r n))
    have hwz : (1 / 2 : ℝ) ^ (n + 1) ≤ w ‖z‖ := by
      have hterm_n : term n ‖z‖ = (1 / 2 : ℝ) ^ (n + 1) := by
        have hdiv : 1 ≤ ‖z‖ / δ (n + 1) := (one_le_div (hδ_pos (n + 1))).2 hn_lt.le
        simp [term, Real.smoothTransition.one_of_one_le hdiv]
      rw [← hterm_n]
      exact (hsum_half.of_norm_bounded fun m ↦ hterm_norm m ‖z‖).le_tsum n
        fun m _ ↦ mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
    have hG_lb : w ‖z‖ * ‖z‖ ≤ G (2 * ‖z‖) := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hw_cont.intervalIntegrable 0 ‖z‖) (hw_cont.intervalIntegrable ‖z‖ (2 * ‖z‖))
      have h01 : 0 ≤ ∫ t in (0 : ℝ)..‖z‖, w t :=
        intervalIntegral.integral_nonneg (norm_nonneg z) fun t _ ↦ hw_nonneg t
      have h12 : w ‖z‖ * ‖z‖ ≤ ∫ t in ‖z‖..(2 * ‖z‖), w t := by
        have hconst : ∫ _ in ‖z‖..(2 * ‖z‖), w ‖z‖ = w ‖z‖ * ‖z‖ := by
          simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [← hconst]
        exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hw_cont.intervalIntegrable ‖z‖ (2 * ‖z‖)) fun t ht ↦ hw_mono ht.1
      dsimp only [G]
      linarith
    have hle : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)]
    have hle_w : f z ≤ ψ z := by
      calc f z ≤ (1 / 2 : ℝ) ^ (n + 2) * ‖z‖ := hfz
        _ ≤ (1 / 2 : ℝ) ^ (n + 1) * ‖z‖ := by gcongr
        _ ≤ w ‖z‖ * ‖z‖ := by gcongr
        _ ≤ ψ z := hG_lb
    linarith

private lemma exists_contDiff_one_isLocalMax_sub_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} {y₀ : E} {L : E →L[ℝ] ℝ} (hg : HasFDerivAt g L y₀) :
    ∃ φ : E → ℝ,
      ContDiff ℝ 1 φ ∧ HasFDerivAt φ L y₀ ∧ IsLocalMax (fun y ↦ g y - φ y) y₀ := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFunL.trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm
  let f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun z ↦ g (y₀ + e.symm z) - g y₀ - L (e.symm z)
  have hf0 : f 0 = 0 := by simp [f]
  have hf_deriv :
      HasFDerivAt f (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ) 0 := by
    have hadd : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦ y₀ + e.symm z)
        e.symm.toContinuousLinearMap 0 :=
      e.symm.hasFDerivAt.const_add y₀
    have hg' : HasFDerivAt g L (y₀ + e.symm 0) := by simpa using hg
    have hg1 :
        HasFDerivAt (fun z ↦ g (y₀ + e.symm z)) (L ∘L e.symm.toContinuousLinearMap) 0 :=
      hg'.comp 0 hadd
    have hL1 : HasFDerivAt (fun z ↦ g y₀ + L (e.symm z))
        (L ∘L e.symm.toContinuousLinearMap) 0 :=
      (L.hasFDerivAt.comp 0 e.symm.hasFDerivAt).const_add (g y₀)
    have hsub : HasFDerivAt (fun z ↦ g (y₀ + e.symm z) - (g y₀ + L (e.symm z)))
        ((L ∘L e.symm.toContinuousLinearMap) - (L ∘L e.symm.toContinuousLinearMap)) 0 :=
      hg1.sub hL1
    simpa only [f, sub_sub, sub_self] using hsub
  obtain ⟨ψ, hψ_cd, hψ_deriv, hψ_max⟩ :=
    exists_contDiff_one_isLocalMax_zero_of_hasFDerivAt hf0 hf_deriv
  let φ : E → ℝ := fun y ↦ g y₀ + L (y - y₀) + ψ (e (y - y₀))
  refine ⟨φ, ?_, ?_, ?_⟩
  · exact (contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))).add
      (hψ_cd.comp (e.contDiff.comp (contDiff_id.sub contDiff_const)))
  · have hlin : HasFDerivAt (fun y : E ↦ g y₀ + L (y - y₀)) L y₀ := by
      have h1 := (L.hasFDerivAt.comp y₀ ((hasFDerivAt_id y₀).sub_const y₀)).const_add (g y₀)
      simpa using h1
    have hpsi : HasFDerivAt (fun y : E ↦ ψ (e (y - y₀))) (0 : E →L[ℝ] ℝ) y₀ := by
      have he : HasFDerivAt (fun y : E ↦ e (y - y₀)) e.toContinuousLinearMap y₀ :=
        (e.hasFDerivAt.comp y₀ ((hasFDerivAt_id y₀).sub_const y₀)).congr_fderiv (comp_id _)
      have hψ0 : HasFDerivAt ψ (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ)
          (e (y₀ - y₀)) := by simpa using hψ_deriv
      exact (hψ0.comp y₀ he).congr_fderiv (zero_comp _)
    exact (hlin.add hpsi).congr_fderiv (add_zero L)
  · have hev : Tendsto (fun y : E ↦ e (y - y₀)) (𝓝 y₀) (𝓝 0) := by
      have hc : Continuous (fun y : E ↦ e (y - y₀)) :=
        e.continuous.comp (continuous_id.sub continuous_const)
      simpa using hc.tendsto y₀
    filter_upwards [hev.eventually hψ_max] with y hy
    simpa [f, φ, sub_sub] using hy

/-- **Viscosity subsolution inequality at a differentiability point.** If `u` is a viscosity
subsolution of `G (x, d_x u, u x) = 0` on a smooth boundaryless finite-dimensional manifold and
`HasMFDerivAt I 𝓘(ℝ) u x₀ L`, then `G ((x₀, L), u x₀) ≤ 0`. -/
theorem le_zero_of_isManifoldHJViscositySubsolution_of_hasMFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]
    {G : CotangentBundle I M × ℝ → ℝ} {u : M → ℝ}
    (hu : IsManifoldHJViscositySubsolution I G u)
    {x₀ : M} {L : TangentSpace I x₀ →L[ℝ] ℝ}
    (hL : HasMFDerivAt I 𝓘(ℝ) u x₀ L) :
    G (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ L, u x₀) ≤ 0 := by
  let y₀ := extChartAt I x₀ x₀
  have hdiff_chart : DifferentiableAt ℝ (u ∘ (extChartAt I x₀).symm) y₀ :=
    hL.mdifferentiableAt.differentiableAt_comp_extChartAt_symm
  obtain ⟨φ₀, hφ₀_cd, hφ₀_deriv, hφ₀_max⟩ :=
    exists_contDiff_one_isLocalMax_sub_hasFDerivAt hdiff_chart.hasFDerivAt
  let φ : M → ℝ := φ₀ ∘ extChartAt I x₀
  have hφ_c1 : ContMDiffAt I 𝓘(ℝ) 1 φ x₀ :=
    (hφ₀_cd.contMDiff.contMDiffAt).comp x₀ (contMDiffAt_extChartAt (I := I))
  have hcomp : φ ∘ (extChartAt I x₀).symm =ᶠ[𝓝 y₀] φ₀ := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀)]
      with y hy
    dsimp only [φ, Function.comp_apply]
    rw [(extChartAt I x₀).right_inv hy]
  have hmf_eq : mfderiv I 𝓘(ℝ) φ x₀ = L := by
    have hmf_u : mfderiv I 𝓘(ℝ) u x₀ = L := hL.mfderiv
    rw [← hmf_u]
    have hφ_eq := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := I) (x := x₀)
      (mem_extChartAt_source x₀)
      ((hφ₀_cd.differentiable one_ne_zero y₀).congr_of_eventuallyEq hcomp)
    have hu_eq := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := I) (x := x₀)
      (mem_extChartAt_source x₀) hdiff_chart
    rw [hφ_eq, hu_eq]
    congr 1
    rw [hcomp.fderiv_eq, hφ₀_deriv.fderiv, hdiff_chart.hasFDerivAt.fderiv]
  have hmax : IsLocalMax (fun x ↦ u x - φ x) x₀ := by
    have ht : Tendsto (extChartAt I x₀) (𝓝 x₀) (𝓝 y₀) :=
      (continuousAt_extChartAt x₀).tendsto
    filter_upwards [ht.eventually hφ₀_max, extChartAt_source_mem_nhds (I := I) x₀] with
      x hx hsrc
    dsimp only [Function.comp_apply, φ] at hx ⊢
    rwa [(extChartAt I x₀).left_inv hsrc,
      (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)] at hx
  have hle := hu.le_zero hφ_c1 hmax
  rwa [hmf_eq] at hle

/-- **Stationary viscosity subsolution inequality at a differentiability point.** If `u` is a
stationary viscosity subsolution of `H (x, d_x u) = c` on a smooth boundaryless finite-dimensional
manifold and `HasMFDerivAt I 𝓘(ℝ) u x₀ L`, then `H (x₀, L) ≤ c`. -/
theorem le_of_isStationaryHJSubsolution_of_hasMFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]
    {H : CotangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ}
    (hu : IsStationaryHJSubsolution I H c u)
    {x₀ : M} {L : TangentSpace I x₀ →L[ℝ] ℝ}
    (hL : HasMFDerivAt I 𝓘(ℝ) u x₀ L) :
    H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ L) ≤ c :=
  sub_nonpos.1 (le_zero_of_isManifoldHJViscositySubsolution_of_hasMFDerivAt hu hL)

end DifferentiabilityPoint

/-! ### Local Euclidean mollification and Jensen's inequality -/

section Mollification

/-- The Fréchet derivative of the convolution of a globally Lipschitz function `u : E → ℝ` with
a normalized smooth bump `ρ` equals the Bochner integral of
`ρ.normed μ z • fderiv ℝ u (y - z)`. -/
theorem fderiv_normed_convolution_eq_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {K : ℝ≥0} {u : E → ℝ} (hu : LipschitzWith K u) (ρ : ContDiffBump (0 : E)) (y : E) :
    fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] u) y =
      ∫ z, ρ.normed μ z • fderiv ℝ u (y - z) ∂μ := by
  have hweak : HasWeakFDerivOn μ ⊤ u (fderiv ℝ u) :=
    hu.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
  have hU : LocallyIntegrable (fderiv ℝ u) μ := by
    simpa [locallyIntegrableOn_univ] using hweak.locallyIntegrableOn_deriv
  have hfd := hweak.fderiv_convolution_right hu.continuous.locallyIntegrable hU
    (ρ.normed μ) ρ.contDiff_normed ρ.hasCompactSupport_normed y (fun _ _ ↦ trivial)
  rw [convolution_flip (L := lsmul ℝ ℝ), convolution_flip (L := lsmul ℝ ℝ)] at hfd
  simpa [convolution_def] using hfd

private lemma convexOn_integral_normed_bump_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : F → ℝ} (hg_conv : ConvexOn ℝ Set.univ g) (hg_cont : Continuous g)
    (ρ : ContDiffBump (0 : E)) {A : E → F} (hA_meas : AEStronglyMeasurable A μ)
    {R : ℝ} (hA_bound : ∀ z, ‖A z‖ ≤ R) {M : ℝ}
    (hM : ∀ᵐ z ∂μ, z ∈ closedBall (0 : E) ρ.rOut → g (A z) ≤ M) :
    g (∫ z, ρ.normed μ z • A z ∂μ) ≤ M := by
  let ν : Measure E := μ.withDensity (fun z ↦ ENNReal.ofReal (ρ.normed μ z))
  have hρ_int : Integrable (ρ.normed μ) μ := ρ.integrable_normed
  have hρ_m : AEMeasurable (fun z ↦ ENNReal.ofReal (ρ.normed μ z)) μ :=
    hρ_int.aemeasurable.ennreal_ofReal
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int (.of_forall ρ.nonneg_normed),
      ρ.integral_normed, ENNReal.ofReal_one]⟩
  have h_eq : ∫ z, ρ.normed μ z • A z ∂μ = ∫ z, A z ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hρ_m
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp [ENNReal.toReal_ofReal (ρ.nonneg_normed z)]
  have hA_int : Integrable A ν :=
    Integrable.of_bound (hA_meas.mono_ac (withDensity_absolutelyContinuous _ _)) R
      (.of_forall hA_bound)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : F) (max R 0)).bddAbove_image
    hg_cont.norm.continuousOn
  have hgA_int : Integrable (g ∘ A) ν := by
    refine Integrable.of_bound
      (hg_cont.comp_aestronglyMeasurable
        (hA_meas.mono_ac (withDensity_absolutelyContinuous _ _)))
      B (.of_forall fun z ↦ ?_)
    exact hB ⟨A z, mem_closedBall_zero_iff.2 ((hA_bound z).trans (le_max_left R 0)), rfl⟩
  have hjensen := hg_conv.map_integral_le hg_cont.continuousOn isClosed_univ
    (.of_forall fun _ ↦ mem_univ _) hA_int hgA_int
  have hsupp_ae : ∀ᵐ z ∂ν, z ∈ closedBall (0 : E) ρ.rOut := by
    rw [ae_iff]
    change ν (closedBall (0 : E) ρ.rOut)ᶜ = 0
    rw [withDensity_apply _ measurableSet_closedBall.compl]
    rw [setLIntegral_congr_fun measurableSet_closedBall.compl (g := fun _ ↦ (0 : ℝ≥0∞))
      fun z hz ↦ ?_]
    · simp
    · have hnot : z ∉ Function.support (ρ.normed μ) := by
        rw [ρ.support_normed_eq]
        exact fun hzb ↦ hz (ball_subset_closedBall hzb)
      rw [Function.notMem_support.1 hnot, ENNReal.ofReal_zero]
  have hM_ν : ∀ᵐ z ∂ν, g (A z) ≤ M := by
    filter_upwards [hsupp_ae, withDensity_absolutelyContinuous _ _ hM] with z hz hMz
    exact hMz hz
  have hint_le : ∫ z, g (A z) ∂ν ≤ M := by
    have h1 := integral_mono_ae hgA_int (integrable_const M) hM_ν
    simpa using h1
  rw [h_eq]
  exact hjensen.trans hint_le

end Mollification

/-! ### Global smooth approximation of stationary viscosity subsolutions -/

section SmoothApprox

private lemma continuous_mk_mfderiv_of_contMDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) :
    Continuous (fun y : M ↦
      (TotalSpace.mk' (E →L[ℝ] ℝ) y (mfderiv I 𝓘(ℝ) φ y) : CotangentBundle I M)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let T := trivializationAt E (TangentSpace I) x₀
  have hφ_cd := (hφ x₀).contDiffAt_comp_extChartAt_symm
  refine (FiberBundle.continuousAt_totalSpace _ _).2 ⟨continuousAt_id,
    ((hφ_cd.continuousAt_fderiv one_ne_zero).comp (continuousAt_extChartAt x₀)).congr ?_⟩
  filter_upwards [chart_source_mem_nhds H_mod x₀, (continuousAt_extChartAt x₀).eventually
    ((hφ_cd.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt one_ne_zero)]
    with y hy hdy
  have hmf : mfderiv I 𝓘(ℝ) φ y = fderiv ℝ (φ ∘ (extChartAt I x₀).symm)
      (extChartAt I x₀ y) ∘L T.continuousLinearMapAt ℝ y := by
    have h1 := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := I) (x := x₀)
      (by rwa [extChartAt_source]) hdy
    rwa [← TangentBundle.continuousLinearMapAt_trivializationAt hy] at h1
  rw [hmf]
  ext v
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
  change _ = ((Trivial.trivialization M ℝ).continuousLinearMapAt ℝ y ∘L (fderiv ℝ
    (φ ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y) ∘L T.continuousLinearMapAt ℝ y) ∘L
      T.symmL ℝ y) v
  simp [T.continuousLinearMapAt_symmL (by simpa [T] using hy)]

private lemma cotangent_trivialization_symm_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]
    (a x : M) (hx : x ∈ (chartAt H_mod a).source) (α : E →L[ℝ] ℝ) :
    TotalSpace.mk' (E →L[ℝ] ℝ) x
        ((trivializationAt (E →L[ℝ] ℝ)
          (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) a).symm x α) =
      (TotalSpace.mk' (E →L[ℝ] ℝ) x
        (α ∘L (trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ x) :
          CotangentBundle I M) := by
  let ec := trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) a
  let T := trivializationAt E (TangentSpace I) a
  have hxb : x ∈ ec.baseSet := by simpa [ec, hom_trivializationAt_baseSet] using hx
  have hxT : x ∈ T.baseSet := by simpa [T] using hx
  have hmem_tgt : (x, α) ∈ ec.target := by
    rw [ec.target_eq]; exact ⟨hxb, mem_univ _⟩
  have hmk : ec ⟨x, ec.symm x α⟩ = (x, α) :=
    calc ec ⟨x, ec.symm x α⟩
        = ec (ec.toOpenPartialHomeomorph.symm (x, α)) := by rw [ec.mk_symm hxb α]
      _ = (x, α) := ec.apply_symm_apply hmem_tgt
  have happ : ContinuousLinearMap.inCoordinates E (TangentSpace I) ℝ (Bundle.Trivial M ℝ)
      a x a x (ec.symm x α) = α := by
    have h := congrArg Prod.snd hmk
    simpa [ec, hom_trivializationAt_apply] using h
  refine CotangentBundle.ext rfl fun v ↦ ?_
  dsimp only
  nth_rw 1 [← T.symmL_continuousLinearMapAt (R := ℝ) hxT v]
  have happ_v := congrArg (fun L : E →L[ℝ] ℝ ↦ L (T.continuousLinearMapAt ℝ x v)) happ
  simpa [ContinuousLinearMap.inCoordinates, T, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization] using happ_v

private lemma contMDiff_of_subsingleton
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] (u : M → ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ u := by
  intro x₀
  rw [TauCeti.contMDiffAt_iff_contDiffAt_comp_extChartAt_symm]
  have hconst : u ∘ (extChartAt I x₀).symm =
      fun _ ↦ u ((extChartAt I x₀).symm (extChartAt I x₀ x₀)) := by
    ext y
    dsimp only [Function.comp_apply]
    rw [Subsingleton.elim y (extChartAt I x₀ x₀)]
  rw [hconst]
  exact contDiffAt_const

private lemma exists_chart_ball_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] (x₀ : M) :
    ∃ r > (0 : ℝ), ∃ C : ℝ≥0, ∃ D S : ℝ, 0 < D ∧ 0 < S ∧
      closedBall (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target ∧
      LipschitzOnWith C (extChartAt I x₀).symm (closedBall (extChartAt I x₀ x₀) r) ∧
      (∀ w ∈ closedBall (extChartAt I x₀ x₀) r,
        ‖(trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ
          ((extChartAt I x₀).symm w)‖ ≤ D) ∧
      (∀ w ∈ closedBall (extChartAt I x₀ x₀) r,
        ‖(trivializationAt E (TangentSpace I) x₀).symmL ℝ
          ((extChartAt I x₀).symm w)‖ ≤ S) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨r₁, hr₁, C, htgt₁, hLip₁⟩ :=
    exists_lipschitzOnWith_extChartAt_symm (I := I) x₀
  obtain ⟨D, hD_pos, hD⟩ :=
    eventually_norm_trivializationAt_lt E (fun x : M ↦ TangentSpace I x) x₀
  obtain ⟨S, hS_pos, hS⟩ :=
    eventually_norm_symmL_trivializationAt_lt E (fun x : M ↦ TangentSpace I x) x₀
  have hsymm_tend :
      Tendsto (extChartAt I x₀).symm (𝓝 (extChartAt I x₀ x₀)) (𝓝 x₀) := by
    simpa [(extChartAt I x₀).left_inv (mem_extChartAt_source x₀)] using
      (continuousAt_extChartAt_symm (I := I) x₀).tendsto
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.1 (hsymm_tend.eventually (hD.and hS))
  let r := min r₁ (r₂ / 2)
  have hr : 0 < r := lt_min hr₁ (half_pos hr₂)
  have hsub : closedBall (extChartAt I x₀ x₀) r ⊆ closedBall (extChartAt I x₀ x₀) r₁ :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hsub2 : closedBall (extChartAt I x₀ x₀) r ⊆ ball (extChartAt I x₀ x₀) r₂ :=
    closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr₂))
  refine ⟨r, hr, C, D, S, hD_pos, hS_pos, hsub.trans htgt₁, hLip₁.mono hsub,
    fun w hw ↦ (hr₂_sub (hsub2 hw)).1.le, fun w hw ↦ (hr₂_sub (hsub2 hw)).2.le⟩

private lemma local_mollification_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H)
    {c : ℝ} {u : M → ℝ} (hu : IsStationaryHJSubsolution I H c u)
    {x₀ : M} {r : ℝ} (hr : 0 < r) {D : ℝ} (hD_pos : 0 < D)
    (htgt : closedBall (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target)
    (hD_le : ∀ w ∈ closedBall (extChartAt I x₀ x₀) r,
      ‖(trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ
        ((extChartAt I x₀).symm w)‖ ≤ D)
    {K : ℝ≥0} {u_ext : E → ℝ} (hu_ext_lip : LipschitzWith K u_ext)
    (hu_ext_eq : ∀ w ∈ closedBall (extChartAt I x₀ x₀) r,
      u_ext w = u ((extChartAt I x₀).symm w))
    {ρ : ContDiffBump (0 : E)} (hρ_r : ρ.rOut < r / 4)
    {δ ε : ℝ} (hρ_δ : ρ.rOut < δ)
    (hδ_unif : ∀ w₁ w₂ : E, ∀ α₁ α₂ : E →L[ℝ] ℝ,
      w₁ ∈ closedBall (extChartAt I x₀ x₀) (3 * r / 4) →
      w₂ ∈ closedBall (extChartAt I x₀ x₀) (3 * r / 4) →
      ‖α₁‖ ≤ (K : ℝ) → ‖α₂‖ ≤ (K : ℝ) →
      dist w₁ w₂ < δ → dist α₁ α₂ < δ →
      |H (TotalSpace.mk' (E →L[ℝ] ℝ) ((extChartAt I x₀).symm w₁)
          (α₁ ∘L (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ
            ((extChartAt I x₀).symm w₁))) -
        H (TotalSpace.mk' (E →L[ℝ] ℝ) ((extChartAt I x₀).symm w₂)
          (α₂ ∘L (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ
            ((extChartAt I x₀).symm w₂)))| < ε / 2)
    {w₀ : E} (hw₀ : w₀ ∈ ball (extChartAt I x₀ x₀) (r / 2)) :
    let x' := (extChartAt I x₀).symm w₀
    let v_loc := fun y : M ↦ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] u_ext) (extChartAt I x₀ y)
    ‖mvfderiv I v_loc x'‖ ≤ (K : ℝ) * D ∧
      H (TotalSpace.mk' (E →L[ℝ] ℝ) x' (mvfderiv I v_loc x')) ≤ c + ε / 2 := by
  intro x' v_loc
  have hw₀_cb : w₀ ∈ closedBall (extChartAt I x₀ x₀) r :=
    ball_subset_closedBall (ball_subset_ball (half_le_self hr.le) hw₀)
  have hw₀_tgt : w₀ ∈ (extChartAt I x₀).target := htgt hw₀_cb
  have hx'_src : x' ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hw₀_tgt
  have hx'_ch : x' ∈ (chartAt H_mod x₀).source := by simpa [extChartAt_source] using hx'_src
  have hext_x' : extChartAt I x₀ x' = w₀ := (extChartAt I x₀).right_inv hw₀_tgt
  let T := trivializationAt E (TangentSpace I) x₀
  let Φ : TangentSpace I x' →L[ℝ] E := T.continuousLinearMapAt ℝ x'
  have hΦ_norm : ‖Φ‖ ≤ D := by simpa [Φ, T, x'] using hD_le w₀ hw₀_cb
  have hconv_cd : ContDiff ℝ ∞ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] u_ext) :=
    ρ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) ρ.contDiff_normed
      hu_ext_lip.continuous.locallyIntegrable
  have hv_eq_g : (v_loc ∘ (extChartAt I x₀).symm) =ᶠ[𝓝 w₀]
      (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] u_ext) := by
    have hw₀_ball : w₀ ∈ ball (extChartAt I x₀ x₀) r :=
      ball_subset_ball (half_le_self hr.le) hw₀
    filter_upwards [isOpen_ball.mem_nhds hw₀_ball] with y hy
    dsimp only [Function.comp_apply, v_loc]
    rw [(extChartAt I x₀).right_inv (htgt (ball_subset_closedBall hy))]
  have hmf_vloc : (mfderiv I 𝓘(ℝ) v_loc x' : TangentSpace I x' →L[ℝ] ℝ) =
      (fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] u_ext) w₀) ∘L Φ := by
    have hfd_g : HasFDerivAt (v_loc ∘ (extChartAt I x₀).symm)
        (fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] u_ext) w₀) w₀ :=
      (hconv_cd.differentiable (by simp) w₀).hasFDerivAt.congr_of_eventuallyEq hv_eq_g
    have h1 := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := I) (x := x₀) hx'_src
      (by rw [hext_x']; exact hfd_g.differentiableAt)
    rw [hext_x', hfd_g.fderiv,
      ← TangentBundle.continuousLinearMapAt_trivializationAt hx'_ch] at h1
    exact h1
  have hfd_int : fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] u_ext) w₀ =
      ∫ z, ρ.normed μ z • fderiv ℝ u_ext (w₀ - z) ∂μ :=
    fderiv_normed_convolution_eq_integral hu_ext_lip ρ w₀
  let A : E → (TangentSpace I x' →L[ℝ] ℝ) := fun z ↦ fderiv ℝ u_ext (w₀ - z) ∘L Φ
  have hU_loc : LocallyIntegrable (fderiv ℝ u_ext) μ := by
    have hw : HasWeakFDerivOn μ ⊤ u_ext (fderiv ℝ u_ext) :=
      hu_ext_lip.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
    simpa [locallyIntegrableOn_univ] using hw.locallyIntegrableOn_deriv
  have hsub_meas : AEStronglyMeasurable (fun z ↦ fderiv ℝ u_ext (w₀ - z)) μ :=
    hU_loc.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_left μ w₀)
  have hA_meas : AEStronglyMeasurable A μ :=
    ((ContinuousLinearMap.compL ℝ (TangentSpace I x') E ℝ).flip Φ).continuous
      |>.comp_aestronglyMeasurable hsub_meas
  have hA_int : Integrable (fun z ↦ ρ.normed μ z • fderiv ℝ u_ext (w₀ - z)) μ := by
    refine (ρ.integrable_normed.norm.mul_const (K : ℝ)).mono'
      (ρ.continuous_normed.aestronglyMeasurable.smul hsub_meas) (.of_forall fun z ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hu_ext_lip) (norm_nonneg _)
  have hmv_int : mvfderiv I v_loc x' = ∫ z, ρ.normed μ z • A z ∂μ := by
    have hmv_vloc : mvfderiv I v_loc x' =
        (fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] u_ext) w₀) ∘L Φ := by
      ext v; rw [mvfderiv_apply_eq_mfderiv_apply, hmf_vloc]; rfl
    rw [hmv_vloc, hfd_int]
    let compΦ : (E →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x' →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (TangentSpace I x') E ℝ).flip Φ
    change compΦ (∫ z, ρ.normed μ z • fderiv ℝ u_ext (w₀ - z) ∂μ) =
      ∫ z, ρ.normed μ z • A z ∂μ
    rw [← compΦ.integral_comp_comm hA_int]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp [compΦ, A, map_smul]
  have hA_bound : ∀ z : E, ‖A z‖ ≤ (K : ℝ) * D := fun z ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hu_ext_lip) hΦ_norm
        (norm_nonneg _) (NNReal.coe_nonneg _))
  have hρA_int : Integrable (fun z ↦ ρ.normed μ z • A z) μ := by
    refine (ρ.integrable_normed.norm.mul_const ((K : ℝ) * D)).mono'
      (ρ.continuous_normed.aestronglyMeasurable.smul hA_meas) (.of_forall fun z ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hA_bound z) (norm_nonneg _)
  have hnorm_le : ‖mvfderiv I v_loc x'‖ ≤ (K : ℝ) * D := by
    rw [hmv_int]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (NNReal.coe_nonneg _) hD_pos.le) fun v ↦ ?_
    let eval_v : (TangentSpace I x' →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ v
    change ‖eval_v (∫ z, ρ.normed μ z • A z ∂μ)‖ ≤ (K : ℝ) * D * ‖v‖
    rw [← eval_v.integral_comp_comm hρA_int]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ z, ‖eval_v (ρ.normed μ z • A z)‖ ∂μ
        = ∫ z, ρ.normed μ z * |A z v| ∂μ := by
            refine integral_congr_ae (.of_forall fun z ↦ ?_)
            simp [eval_v, smul_eq_mul, abs_of_nonneg (ρ.nonneg_normed z)]
      _ ≤ ∫ z, ρ.normed μ z * ((K : ℝ) * D * ‖v‖) ∂μ := by
            refine integral_mono ?_ (ρ.integrable_normed.mul_const _) fun z ↦ ?_
            · exact (ρ.integrable_normed.mul_const ((K : ℝ) * D * ‖v‖)).mono'
                (ρ.continuous_normed.aestronglyMeasurable.mul
                  (eval_v.continuous.comp_aestronglyMeasurable hA_meas).norm)
                (.of_forall fun z ↦ by
                  have hAv : |A z v| ≤ (K : ℝ) * D * ‖v‖ :=
                    (A z).le_of_opNorm_le (hA_bound z) v
                  rw [Real.norm_of_nonneg (mul_nonneg (ρ.nonneg_normed z) (abs_nonneg _))]
                  exact mul_le_mul_of_nonneg_left hAv (ρ.nonneg_normed z))
            · exact mul_le_mul_of_nonneg_left ((A z).le_of_opNorm_le (hA_bound z) v)
                (ρ.nonneg_normed z)
      _ = (K : ℝ) * D * ‖v‖ := by rw [integral_mul_const, ρ.integral_normed, one_mul]
  refine ⟨hnorm_le, ?_⟩
  let g_x : (TangentSpace I x' →L[ℝ] ℝ) → ℝ :=
    fun p ↦ H (TotalSpace.mk' (E →L[ℝ] ℝ) x' p)
  have hg_cont : Continuous g_x :=
    hH_cont.comp (FiberBundle.totalSpaceMk_isEmbedding (E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x').continuous
  have hz_ae : ∀ᵐ z ∂μ, DifferentiableAt ℝ u_ext (w₀ - z) :=
    (quasiMeasurePreserving_sub_left μ w₀).ae hu_ext_lip.ae_differentiableAt
  have hM_ae : ∀ᵐ z ∂μ, z ∈ closedBall (0 : E) ρ.rOut → g_x (A z) ≤ c + ε / 2 := by
    filter_upwards [hz_ae] with z hdz hz_ball
    have hwz_mem3 : w₀ - z ∈ closedBall (extChartAt I x₀ x₀) (3 * r / 4) := by
      rw [mem_closedBall]
      calc dist (w₀ - z) (extChartAt I x₀ x₀)
          ≤ dist (w₀ - z) w₀ + dist w₀ (extChartAt I x₀ x₀) := dist_triangle _ _ _
        _ = ‖z‖ + dist w₀ (extChartAt I x₀ x₀) := by simp [dist_eq_norm]
        _ ≤ ρ.rOut + r / 2 :=
            add_le_add (mem_closedBall_zero_iff.1 hz_ball) (mem_ball.1 hw₀).le
        _ ≤ 3 * r / 4 := by linarith [hρ_r]
    have hwz_ball_r : w₀ - z ∈ ball (extChartAt I x₀ x₀) r :=
      closedBall_subset_ball (by linarith [hr]) hwz_mem3
    have hev_u : u_ext =ᶠ[𝓝 (w₀ - z)] (u ∘ (extChartAt I x₀).symm) := by
      filter_upwards [isOpen_ball.mem_nhds hwz_ball_r] with y hy
      exact hu_ext_eq y (ball_subset_closedBall hy)
    have hfd_u :
        HasFDerivAt (u ∘ (extChartAt I x₀).symm) (fderiv ℝ u_ext (w₀ - z)) (w₀ - z) :=
      hdz.hasFDerivAt.congr_of_eventuallyEq hev_u.symm
    let x_z := (extChartAt I x₀).symm (w₀ - z)
    have hwz_tgt : w₀ - z ∈ (extChartAt I x₀).target :=
      htgt (ball_subset_closedBall hwz_ball_r)
    have hx_z_src : x_z ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hwz_tgt
    have hx_z_ch : x_z ∈ (chartAt H_mod x₀).source := by
      simpa [extChartAt_source] using hx_z_src
    have hext_xz : extChartAt I x₀ x_z = w₀ - z := (extChartAt I x₀).right_inv hwz_tgt
    have hmf_u : mfderiv I 𝓘(ℝ) u x_z =
        fderiv ℝ u_ext (w₀ - z) ∘L T.continuousLinearMapAt ℝ x_z := by
      have h1 := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := I) (x := x₀) hx_z_src
        (by rw [hext_xz]; exact hfd_u.differentiableAt)
      rw [hext_xz, hfd_u.fderiv,
        ← TangentBundle.continuousLinearMapAt_trivializationAt hx_z_ch] at h1
      exact h1
    have hu_diff : MDifferentiableAt I 𝓘(ℝ) u x_z := by
      have hev : u =ᶠ[𝓝 x_z] (u ∘ (extChartAt I x₀).symm) ∘ extChartAt I x₀ := by
        filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx_z_src] with y hy
        dsimp only [Function.comp_apply]
        rw [(extChartAt I x₀).left_inv hy]
      have hfd_u' := hfd_u
      rw [← hext_xz] at hfd_u'
      exact ((hfd_u'.differentiableAt.hasFDerivAt.hasMFDerivAt.comp x_z
        (mdifferentiableAt_extChartAt hx_z_ch).hasMFDerivAt).congr_of_eventuallyEq_abuse
          hev).mdifferentiableAt
    have hH_xz : H (TotalSpace.mk' (E →L[ℝ] ℝ) x_z
        (fderiv ℝ u_ext (w₀ - z) ∘L T.continuousLinearMapAt ℝ x_z)) ≤ c := by
      rw [← hmf_u]
      exact le_of_isStationaryHJSubsolution_of_hasMFDerivAt hu hu_diff.hasMFDerivAt
    have hdist_w : dist w₀ (w₀ - z) < δ := by
      have : dist w₀ (w₀ - z) = ‖z‖ := by simp
      rw [this]
      exact (mem_closedBall_zero_iff.1 hz_ball).trans_lt hρ_δ
    have hclose :=
      hδ_unif w₀ (w₀ - z) (fderiv ℝ u_ext (w₀ - z)) (fderiv ℝ u_ext (w₀ - z))
      (ball_subset_closedBall (ball_subset_ball (by linarith [hr]) hw₀)) hwz_mem3
      (norm_fderiv_le_of_lipschitz ℝ hu_ext_lip) (norm_fderiv_le_of_lipschitz ℝ hu_ext_lip)
      hdist_w (by simpa using ρ.rOut_pos.trans hρ_δ)
    dsimp only [g_x, A, Φ, T, x', x_z] at hH_xz ⊢
    linarith [(abs_sub_lt_iff.1 hclose).1]
  rw [hmv_int]
  exact convexOn_integral_normed_bump_le (hH_conv x') hg_cont ρ hA_meas hA_bound hM_ae

private lemma exists_delta_unif_cotangent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H) (a : M)
    {r B ε : ℝ} (hr : 0 < r) (htgt : closedBall (extChartAt I a a) r ⊆ (extChartAt I a).target)
    (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ w₁ w₂ : E, ∀ α₁ α₂ : E →L[ℝ] ℝ,
      w₁ ∈ closedBall (extChartAt I a a) (3 * r / 4) →
      w₂ ∈ closedBall (extChartAt I a a) (3 * r / 4) →
      ‖α₁‖ ≤ B → ‖α₂‖ ≤ B → dist w₁ w₂ < δ → dist α₁ α₂ < δ →
      |H (TotalSpace.mk' (E →L[ℝ] ℝ) ((extChartAt I a).symm w₁)
          (α₁ ∘L (trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ
            ((extChartAt I a).symm w₁))) -
        H (TotalSpace.mk' (E →L[ℝ] ℝ) ((extChartAt I a).symm w₂)
          (α₂ ∘L (trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ
            ((extChartAt I a).symm w₂)))| < ε / 2 := by
  let ec := trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) a
  let K_w := closedBall (extChartAt I a a) (3 * r / 4)
  let K_α := closedBall (0 : E →L[ℝ] ℝ) B
  let K_prod : Set (E × (E →L[ℝ] ℝ)) := K_w ×ˢ K_α
  have hK_cpt : IsCompact K_prod := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hK_sub : K_w ⊆ (extChartAt I a).target :=
    (closedBall_subset_closedBall (by linarith)).trans htgt
  let F_a : E × (E →L[ℝ] ℝ) → ℝ := fun q ↦
    H (TotalSpace.mk' (E →L[ℝ] ℝ) ((extChartAt I a).symm q.1)
      (ec.symm ((extChartAt I a).symm q.1) q.2))
  have hF_cont : ContinuousOn F_a K_prod := by
    have hsymm_ch : ContinuousOn (fun q : E × (E →L[ℝ] ℝ) ↦
        ((extChartAt I a).symm q.1, q.2)) K_prod :=
      ((continuousOn_extChartAt_symm a).mono hK_sub).comp continuousOn_fst
        (fun _ hq ↦ (mem_prod.1 hq).1) |>.prodMk continuousOn_snd
    have hsub_tgt :
        ∀ q ∈ K_prod, ((extChartAt I a).symm q.1, q.2) ∈ ec.baseSet ×ˢ univ := by
      intro q hq
      refine mem_prod.2 ⟨?_, mem_univ _⟩
      have hmem : (extChartAt I a).symm q.1 ∈ (extChartAt I a).source :=
        (extChartAt I a).map_target (hK_sub (mem_prod.1 hq).1)
      simpa [ec, hom_trivializationAt_baseSet, extChartAt_source] using hmem
    exact hH_cont.comp_continuousOn (ec.continuousOn_symm.comp hsymm_ch hsub_tgt)
  obtain ⟨δ, hδ_pos, hδ_unif⟩ := Metric.uniformContinuousOn_iff.1
    (IsCompact.uniformContinuousOn_of_continuous hK_cpt hF_cont) (ε / 2) (by positivity)
  refine ⟨δ, hδ_pos, fun w₁ w₂ α₁ α₂ hw₁ hw₂ hα₁ hα₂ hdw hdα ↦ ?_⟩
  have hsrc₁ : (extChartAt I a).symm w₁ ∈ (chartAt H_mod a).source := by
    simpa [extChartAt_source] using (extChartAt I a).map_target (hK_sub hw₁)
  have hsrc₂ : (extChartAt I a).symm w₂ ∈ (chartAt H_mod a).source := by
    simpa [extChartAt_source] using (extChartAt I a).map_target (hK_sub hw₂)
  rw [← cotangent_trivialization_symm_eq a _ hsrc₁ α₁,
    ← cotangent_trivialization_symm_eq a _ hsrc₂ α₂]
  simpa [F_a, Real.dist_eq] using hδ_unif
    (w₁, α₁) (mem_prod.2 ⟨hw₁, mem_closedBall_zero_iff.2 hα₁⟩)
    (w₂, α₂) (mem_prod.2 ⟨hw₂, mem_closedBall_zero_iff.2 hα₂⟩)
    (Prod.dist_eq.trans_lt (max_lt hdw hdα))

/-- **Smooth approximation of viscosity subsolutions.**
On a compact finite-dimensional smooth Riemannian manifold without boundary, if `H` is continuous,
fiberwise convex, and fiberwise superlinear, then every continuous stationary viscosity subsolution
`u` of `H (x, d_x u) = c` can be uniformly approximated within `ε > 0` by a `C^∞` function
`v : M → ℝ` satisfying `H (x, d_x v) ≤ c + ε` everywhere on `M`. -/
theorem exists_contMDiff_approx_of_isStationaryHJSubsolution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H)
    (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {u : M → ℝ} (hu : IsStationaryHJSubsolution I H c u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ v ∧ (∀ x : M, |v x - u x| ≤ ε) ∧
      (∀ x : M, H (TotalSpace.mk' (E →L[ℝ] ℝ) x (mfderiv I 𝓘(ℝ) v x)) ≤ c + ε) := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨u, fun x ↦ (hM.false x).elim, fun x ↦ (hM.false x).elim,
      fun x ↦ (hM.false x).elim⟩
  by_cases hE : Subsingleton E
  · have hu_sm : ContMDiff I 𝓘(ℝ) ∞ u := contMDiff_of_subsingleton u
    refine ⟨u, hu_sm, fun x ↦ by simp [hε.le], fun x ↦ ?_⟩
    exact ((isStationaryHJSubsolution_iff_of_contMDiff (hu_sm.of_le (by simp))).1 hu x).trans
      (by linarith)
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := (Module.finBasis ℝ E).addHaar
  have hu_lip := lipschitzWith_coercivityBound_of_isStationaryHJSubsolution hH_sup hu
  set K_u : ℝ≥0 := (coercivityBound I H c).toNNReal
  choose r hr_pos C D S hD_pos hS_pos htgt hLip_symm hD_le hS_le using
    fun x₀ : M ↦ exists_chart_ball_bounds (I := I) x₀
  let W : M → Set M :=
    fun x₀ ↦ (extChartAt I x₀).symm '' ball (extChartAt I x₀ x₀) (r x₀ / 2)
  have hW_open : ∀ x₀ : M, IsOpen (W x₀) := fun x₀ ↦ by
    have heq : W x₀ = (extChartAt I x₀).source ∩
        (extChartAt I x₀) ⁻¹' ball (extChartAt I x₀ x₀) (r x₀ / 2) := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hw_tgt : w ∈ (extChartAt I x₀).target :=
          htgt x₀ (ball_subset_closedBall (ball_subset_ball (half_le_self (hr_pos x₀).le) hw))
        refine ⟨(extChartAt I x₀).map_target hw_tgt, ?_⟩
        rw [mem_preimage, (extChartAt I x₀).right_inv hw_tgt]
        exact hw
      · rintro ⟨hys, hyb⟩
        exact ⟨extChartAt I x₀ y, hyb, (extChartAt I x₀).left_inv hys⟩
    rw [heq]
    exact (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
      isOpen_ball
  have hW_mem : ∀ x₀ : M, x₀ ∈ W x₀ := fun x₀ ↦
    ⟨extChartAt I x₀ x₀, mem_ball_self (half_pos (hr_pos x₀)),
      (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)⟩
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover W hW_open
    fun x _ ↦ mem_iUnion.2 ⟨x, hW_mem x⟩
  have hcov_s : (Set.univ : Set M) ⊆ ⋃ i : s, W i.1 := fun x hx ↦ by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hs_cov hx)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨χ, hχ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i : s ↦ W i.1) (fun i ↦ hW_open i.1) hcov_s
  have hχ_sum : ∀ x : M, ∑ i : s, χ i x = 1 := fun x ↦ by
    rw [← finsum_eq_sum_of_fintype]
    exact χ.sum_eq_one (mem_univ x)
  have hχ_mfderiv_sum : ∀ x : M,
      ∑ i : s, (mfderiv I 𝓘(ℝ) (χ i) x : TangentSpace I x →L[ℝ] ℝ) =
        (0 : TangentSpace I x →L[ℝ] ℝ) := fun x ↦ by
    have hsum := TauCeti.mvfderiv_fun_sum (I := I) (u := Finset.univ)
      (f := fun i : s ↦ (χ i : M → ℝ)) (x := x) fun i _ ↦
        ((χ i).contMDiff.mdifferentiable (by simp)) x
    have hconst : (fun y : M ↦ ∑ i : s, χ i y) = fun _ ↦ (1 : ℝ) := funext hχ_sum
    rw [hconst] at hsum
    have h0 : mvfderiv I (fun _ : M ↦ (1 : ℝ)) x = 0 := by
      ext v
      rw [mvfderiv_apply_eq_mfderiv_apply, (hasMFDerivAt_const (I := I) (1 : ℝ) x).mfderiv]
      rfl
    rw [h0] at hsum
    have h_eq : ∀ i : s, (mfderiv I 𝓘(ℝ) (χ i) x : TangentSpace I x →L[ℝ] ℝ) =
        mvfderiv I (χ i) x := fun i ↦ by
      ext v; exact (mvfderiv_apply_eq_mfderiv_apply (χ i) x v).symm
    simp_rw [h_eq]
    exact hsum.symm
  have hχ_bnd : ∃ M_χ : ℝ, 0 ≤ M_χ ∧
      ∀ x : M, ∑ i : s, ‖(TotalSpace.mk' (E →L[ℝ] ℝ) x
        (mfderiv I 𝓘(ℝ) (χ i) x) : CotangentBundle I M).2‖ ≤ M_χ := by
    have hcont_sum : Continuous (fun x : M ↦ ∑ i : s,
        ‖(TotalSpace.mk' (E →L[ℝ] ℝ) x
          (mfderiv I 𝓘(ℝ) (χ i) x) : CotangentBundle I M).2‖) := by
      induction (Finset.univ : Finset s) using Finset.induction with
      | empty => simpa using continuous_const
      | insert i t hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact ((TauCeti.CotangentBundle.continuous_norm_snd (I := I) (M := M)).comp
          (continuous_mk_mfderiv_of_contMDiff ((χ i).contMDiff.of_le (by simp)))).add ih
    obtain ⟨M_χ, hM_χ⟩ := isCompact_univ.bddAbove_image hcont_sum.continuousOn
    refine ⟨max M_χ 0, le_max_right _ _, fun x ↦ ?_⟩
    exact (hM_χ ⟨x, mem_univ x, rfl⟩).trans (le_max_left _ _)
  obtain ⟨M_χ, hM_χ_nn, hM_χ⟩ := hχ_bnd
  have hLip_ext : ∀ i : s, ∃ u_ext : E → ℝ, LipschitzWith (K_u * C i.1) u_ext ∧
      ∀ w ∈ closedBall (extChartAt I i.1 i.1) (r i.1),
        u_ext w = u ((extChartAt I i.1).symm w) := fun i ↦ by
    obtain ⟨g, hlip, heq⟩ := (hu_lip.comp_lipschitzOnWith (hLip_symm i.1)).extend_real
    exact ⟨g, hlip, fun w hw ↦ (heq hw).symm⟩
  choose u_ext hu_ext_lip hu_ext_eq using hLip_ext
  let L_max : ℝ := (∑ i : s, ((K_u * C i.1 : ℝ≥0) : ℝ)) + 1
  have hL_max_pos : 0 < L_max := by
    have : 0 ≤ ∑ i : s, ((K_u * C i.1 : ℝ≥0) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
    linarith
  have hL_le : ∀ i : s, ((K_u * C i.1 : ℝ≥0) : ℝ) ≤ L_max := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ NNReal.coe_nonneg (K_u * C j.1)) (Finset.mem_univ i)).trans
      (by linarith)
  let R₀ : ℝ := (∑ i : s, ((K_u * C i.1 : ℝ≥0) : ℝ) * D i.1) + 1
  have hR₀_pos : 0 < R₀ := by
    have : 0 ≤ ∑ i : s, ((K_u * C i.1 : ℝ≥0) : ℝ) * D i.1 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (NNReal.coe_nonneg _) (hD_pos j.1).le
    linarith
  have hR₀_le : ∀ i : s, ((K_u * C i.1 : ℝ≥0) : ℝ) * D i.1 ≤ R₀ := fun i ↦
    (Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (NNReal.coe_nonneg (K_u * C j.1)) (hD_pos j.1).le)
      (Finset.mem_univ i)).trans (by linarith)
  choose δ hδ_pos hδ_unif using fun i : s ↦
    exists_delta_unif_cotangent (I := I) hH_cont i.1
      (B := max ((K_u * C i.1 : ℝ≥0) : ℝ) ((R₀ + 1) * S i.1)) (hr_pos i.1) (htgt i.1) hε
  let cand : s → ℝ := fun i ↦
    min (min (r i.1 / 4) (δ i))
      (min (ε / L_max) (min (δ i) (S i.1) / (L_max * (M_χ + 1) * S i.1)))
  have hcand_pos : ∀ i : s, 0 < cand i := fun i ↦ by
    have h1 := hr_pos i.1; have h2 := hδ_pos i; have h3 := hS_pos i.1; positivity
  obtain ⟨i₀⟩ : Nonempty s := by
    obtain ⟨x₀⟩ := hM
    obtain ⟨i₀, hi₀, _⟩ := mem_iUnion₂.1 (hs_cov (mem_univ x₀))
    exact ⟨⟨i₀, hi₀⟩⟩
  let η : ℝ := (s.attach.inf' ⟨i₀, Finset.mem_attach _ _⟩ cand) / 2
  have hη_pos : 0 < η := half_pos ((Finset.lt_inf'_iff _).2 fun i _ ↦ hcand_pos i)
  have hη_le_cand : ∀ i : s, η < cand i := fun i ↦
    (half_lt_self ((Finset.lt_inf'_iff ⟨i₀, Finset.mem_attach _ _⟩).2 fun j _ ↦
      hcand_pos j)).trans_le (Finset.inf'_le cand (Finset.mem_attach _ _))
  have hη_r : ∀ i : s, η < r i.1 / 4 := fun i ↦
    (hη_le_cand i).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hη_δ : ∀ i : s, η < δ i := fun i ↦
    (hη_le_cand i).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hη_eps : L_max * η ≤ ε := by
    have hle : η ≤ ε / L_max :=
      (hη_le_cand i₀).le.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (le_div_iff₀' hL_max_pos).1 hle
  have hη_pert : ∀ i : s, L_max * η * M_χ * S i.1 < min (δ i) (S i.1) := fun i ↦ by
    have hlt : η < min (δ i) (S i.1) / (L_max * (M_χ + 1) * S i.1) :=
      (hη_le_cand i).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hdenom : 0 < L_max * (M_χ + 1) * S i.1 := by have := hS_pos i.1; positivity
    have hmul := (lt_div_iff₀ hdenom).1 hlt
    have h1 : L_max * η * M_χ * S i.1 ≤ η * (L_max * (M_χ + 1) * S i.1) := by
      have := hS_pos i.1
      nlinarith [mul_nonneg hL_max_pos.le hη_pos.le]
    exact h1.trans_lt hmul
  let ρ : ContDiffBump (0 : E) := ⟨η / 2, η, half_pos hη_pos, half_lt_self hη_pos⟩
  let v_loc : s → M → ℝ :=
    fun i x ↦ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] u_ext i) (extChartAt I i.1 x)
  let v : M → ℝ := fun x ↦ ∑ i : s, χ i x * v_loc i x
  have hv_loc_cd :
      ∀ i : s, ∀ x ∈ tsupport (χ i), ContMDiffAt I 𝓘(ℝ) ∞ (v_loc i) x := by
    intro i x hx
    have hx_src : x ∈ (extChartAt I i.1).source := by
      obtain ⟨w, hw, hwx⟩ := hχ_sub i hx
      rw [← hwx]
      exact (extChartAt I i.1).map_target
        (htgt i.1 (ball_subset_closedBall (ball_subset_ball (half_le_self (hr_pos i.1).le) hw)))
    have hconv_cd : ContDiff ℝ ∞ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] u_ext i) :=
      ρ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) ρ.contDiff_normed
        (hu_ext_lip i).continuous.locallyIntegrable
    exact hconv_cd.contMDiff.contMDiffAt.comp x
      ((contMDiffOn_extChartAt (I := I) (x := i.1) (n := ∞)).contMDiffAt
        ((chartAt H_mod i.1).open_source.mem_nhds (by simpa [extChartAt_source] using hx_src)))
  have hv_smooth : ContMDiff I 𝓘(ℝ) ∞ v := by
    have hv_eq : v = fun x ↦ ∑ᶠ i : s, χ i x • v_loc i x := by
      ext x; exact (finsum_eq_sum_of_fintype _).symm
    rw [hv_eq]
    exact χ.contMDiff_finsum_smul hv_loc_cd
  have hv_loc_close : ∀ i : s, ∀ x ∈ W i.1, |v_loc i x - u x| ≤ L_max * η := by
    intro i x hx
    obtain ⟨w, hw, rfl⟩ := hx
    have hw_cb := ball_subset_closedBall (ball_subset_ball (half_le_self (hr_pos i.1).le) hw)
    have hext_w : extChartAt I i.1 ((extChartAt I i.1).symm w) = w :=
      (extChartAt I i.1).right_inv (htgt i.1 hw_cb)
    have hdist : dist ((ρ.normed μ ⋆[lsmul ℝ ℝ, μ] u_ext i) w) (u_ext i w) ≤
        ((K_u * C i.1 : ℝ≥0) : ℝ) * η := by
      refine ContDiffBump.dist_normed_convolution_le
        (hu_ext_lip i).continuous.aestronglyMeasurable fun z hz ↦ ?_
      rw [show ρ.rOut = η from rfl] at hz
      exact ((hu_ext_lip i).dist_le_mul z w).trans
        (mul_le_mul_of_nonneg_left (mem_ball.1 hz).le (NNReal.coe_nonneg _))
    dsimp only [v_loc]
    rw [hext_w, ← hu_ext_eq i w hw_cb, ← Real.dist_eq]
    exact hdist.trans (mul_le_mul_of_nonneg_right (hL_le i) hη_pos.le)
  have hv_close : ∀ x : M, |v x - u x| ≤ ε := fun x ↦ by
    have hdiff : v x - u x = ∑ i : s, χ i x * (v_loc i x - u x) := by
      calc v x - u x = (∑ i : s, χ i x * v_loc i x) - (∑ i : s, χ i x) * u x := by
            rw [hχ_sum x, one_mul]
        _ = ∑ i : s, χ i x * (v_loc i x - u x) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiff]
    calc |∑ i : s, χ i x * (v_loc i x - u x)|
        ≤ ∑ i : s, |χ i x * (v_loc i x - u x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : s, χ i x * (L_max * η) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (χ.nonneg i x)]
          by_cases hχ0 : χ i x = 0
          · simp [hχ0]
          · exact mul_le_mul_of_nonneg_left
              (hv_loc_close i x (hχ_sub i (subset_tsupport _ (Function.mem_support.2 hχ0))))
              (χ.nonneg i x)
      _ = L_max * η := by rw [← Finset.sum_mul, hχ_sum x, one_mul]
      _ ≤ ε := hη_eps
  refine ⟨v, hv_smooth, hv_close, fun x ↦ ?_⟩
  let dv : s → (TangentSpace I x →L[ℝ] ℝ) := fun i ↦ mvfderiv I (v_loc i) x
  let dχ : s → (TangentSpace I x →L[ℝ] ℝ) := fun i ↦ mfderiv I 𝓘(ℝ) (χ i) x
  let term_v : s → M → ℝ := fun i y ↦ χ i y * v_loc i y
  have hterm_deriv : ∀ i : s,
      HasMFDerivAt I 𝓘(ℝ) (term_v i) x (χ i x • dv i + v_loc i x • dχ i) := fun i ↦ by
    by_cases hx : x ∈ tsupport (χ i)
    · have hχ_d : HasMFDerivAt I 𝓘(ℝ) (χ i) x (dχ i) :=
        (((χ i).contMDiff.mdifferentiable (by simp)) x).hasMFDerivAt
      have hv_d : HasMFDerivAt I 𝓘(ℝ) (v_loc i) x (dv i) := by
        have h := ((hv_loc_cd i x hx).mdifferentiableAt (by simp)).hasMFDerivAt
        have hdv : mfderiv I 𝓘(ℝ) (v_loc i) x = dv i := by
          ext v; exact (mvfderiv_apply_eq_mfderiv_apply (v_loc i) x v).symm
        rwa [hdv] at h
      exact hχ_d.mul hv_d
    · have hev0 : term_v i =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
        simp [term_v, image_eq_zero_of_notMem_tsupport hy]
      have hχev0 : χ i =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hχ0 : χ i x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hmf0 : dχ i = 0 := (hχev0.mfderiv_eq).trans (hasMFDerivAt_const (0 : ℝ) x).mfderiv
      rw [hχ0, hmf0, zero_smul, smul_zero, add_zero]
      exact (hasMFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev0
  have hv_eq_sum : v = ∑ i : s, term_v i := by ext y; simp [v, term_v]
  have hv_has : HasMFDerivAt I 𝓘(ℝ) v x
      (∑ i : s, (χ i x • dv i + v_loc i x • dχ i)) := by
    rw [hv_eq_sum]
    exact HasMFDerivAt.sum fun i _ ↦ hterm_deriv i
  let p_avg : TangentSpace I x →L[ℝ] ℝ := ∑ i : s, χ i x • dv i
  let q_err : TangentSpace I x →L[ℝ] ℝ := ∑ i : s, (v_loc i x - u x) • dχ i
  have hmf_decomp : (mfderiv I 𝓘(ℝ) v x : TangentSpace I x →L[ℝ] ℝ) = p_avg + q_err := by
    rw [hv_has.mfderiv]
    have h0 : ∑ i : s, u x • dχ i = 0 := by
      rw [← Finset.smul_sum, show ∑ i : s, dχ i = 0 from hχ_mfderiv_sum x, smul_zero]
    calc ∑ i : s, (χ i x • dv i + v_loc i x • dχ i)
        = p_avg + ∑ i : s, v_loc i x • dχ i := Finset.sum_add_distrib
      _ = p_avg + ((∑ i : s, v_loc i x • dχ i) - ∑ i : s, u x • dχ i) := by
          rw [h0, sub_zero]
      _ = p_avg + q_err := by
          congr 1; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
  have hv_loc_bound : ∀ i : s, x ∈ W i.1 →
      ‖dv i‖ ≤ R₀ ∧ H (TotalSpace.mk' (E →L[ℝ] ℝ) x (dv i)) ≤ c + ε / 2 := by
    intro i hxWi
    obtain ⟨w₀, hw₀, hwx⟩ := hxWi
    subst hwx
    have hloc := local_mollification_bound (μ := μ) (ρ := ρ) hH_cont hH_conv hu (hr_pos i.1)
      (hD_pos i.1) (htgt i.1) (hD_le i.1) (hu_ext_lip i) (hu_ext_eq i)
      (show ρ.rOut < r i.1 / 4 from hη_r i) (show ρ.rOut < δ i from hη_δ i)
      (fun w₁ w₂ α₁ α₂ hw₁ hw₂ hα₁ hα₂ ↦
        hδ_unif i w₁ w₂ α₁ α₂ hw₁ hw₂
          (hα₁.trans (le_max_left _ _)) (hα₂.trans (le_max_left _ _)))
      hw₀
    exact ⟨hloc.1.trans (hR₀_le i), hloc.2⟩
  have hp_norm : ‖p_avg‖ ≤ R₀ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : s, ‖χ i x • dv i‖
        ≤ ∑ i : s, χ i x * R₀ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (χ.nonneg i x)]
          by_cases hχ0 : χ i x = 0
          · simp [hχ0]
          · exact mul_le_mul_of_nonneg_left
              (hv_loc_bound i (hχ_sub i (subset_tsupport _ (Function.mem_support.2 hχ0)))).1
              (χ.nonneg i x)
      _ = R₀ := by rw [← Finset.sum_mul, hχ_sum x, one_mul]
  have hp_H : H (TotalSpace.mk' (E →L[ℝ] ℝ) x p_avg) ≤ c + ε / 2 := by
    have hj := (hH_conv x).map_sum_le (p := dv) (fun i _ ↦ χ.nonneg i x) (hχ_sum x)
      (fun i _ ↦ mem_univ _)
    simp only [smul_eq_mul] at hj
    refine hj.trans ?_
    calc ∑ i : s, χ i x * H (TotalSpace.mk' (E →L[ℝ] ℝ) x (dv i))
        ≤ ∑ i : s, χ i x * (c + ε / 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hχ0 : χ i x = 0
          · simp [hχ0]
          · exact mul_le_mul_of_nonneg_left
              (hv_loc_bound i (hχ_sub i (subset_tsupport _ (Function.mem_support.2 hχ0)))).2
              (χ.nonneg i x)
      _ = c + ε / 2 := by rw [← Finset.sum_mul, hχ_sum x, one_mul]
  have hq_norm : ‖q_err‖ ≤ L_max * η * M_χ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : s, ‖(v_loc i x - u x) • dχ i‖
        ≤ ∑ i : s, (L_max * η) * ‖dχ i‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          by_cases hx : x ∈ tsupport (χ i)
          · exact mul_le_mul_of_nonneg_right (hv_loc_close i x (hχ_sub i hx)) (norm_nonneg _)
          · have hχev0 : χ i =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
              filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
              exact image_eq_zero_of_notMem_tsupport hy
            have hmf0 : dχ i = 0 :=
              (hχev0.mfderiv_eq).trans (hasMFDerivAt_const (0 : ℝ) x).mfderiv
            simp [hmf0]
      _ = (L_max * η) * ∑ i : s, ‖dχ i‖ := by rw [← Finset.mul_sum]
      _ ≤ L_max * η * M_χ :=
          mul_le_mul_of_nonneg_left (hM_χ x) (mul_nonneg hL_max_pos.le hη_pos.le)
  obtain ⟨i₁, hi₁_mem, hxW₁⟩ := mem_iUnion₂.1 (hs_cov (mem_univ x))
  obtain ⟨w_star, hw_star, hwx_star⟩ := hxW₁
  let i_star : s := ⟨i₁, hi₁_mem⟩
  have hw_cb : w_star ∈ closedBall (extChartAt I i_star.1 i_star.1) (r i_star.1) :=
    ball_subset_closedBall (ball_subset_ball (half_le_self (hr_pos i_star.1).le) hw_star)
  have hw_cb3 : w_star ∈ closedBall (extChartAt I i_star.1 i_star.1) (3 * r i_star.1 / 4) :=
    ball_subset_closedBall (ball_subset_ball (by linarith [hr_pos i_star.1]) hw_star)
  have hx_src_star : x ∈ (extChartAt I i_star.1).source := by
    rw [← hwx_star]; exact (extChartAt I i_star.1).map_target (htgt i_star.1 hw_cb)
  let T_star := trivializationAt E (TangentSpace I) i_star.1
  have hS_star : ‖T_star.symmL ℝ x‖ ≤ S i_star.1 := by
    rw [← hwx_star]; exact hS_le i_star.1 w_star hw_cb
  let α_p : E →L[ℝ] ℝ := p_avg ∘L T_star.symmL ℝ x
  let α_q : E →L[ℝ] ℝ := q_err ∘L T_star.symmL ℝ x
  have hαp_norm : ‖α_p‖ ≤ R₀ * S i_star.1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hp_norm hS_star (norm_nonneg _) hR₀_pos.le)
  have hαq_norm : ‖α_q‖ ≤ L_max * η * M_χ * S i_star.1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hq_norm hS_star (norm_nonneg _) (by positivity))
  have hαq_lt : ‖α_q‖ < min (δ i_star) (S i_star.1) := hαq_norm.trans_lt (hη_pert i_star)
  have hαp_bd : ‖α_p‖ ≤ (R₀ + 1) * S i_star.1 :=
    hαp_norm.trans (mul_le_mul_of_nonneg_right (by linarith) (hS_pos i_star.1).le)
  have hαpq_bd : ‖α_p + α_q‖ ≤ (R₀ + 1) * S i_star.1 := by
    have h1 := (norm_add_le α_p α_q).trans
      (add_le_add hαp_norm (hαq_lt.le.trans (min_le_right _ _)))
    linarith
  have hclose := hδ_unif i_star w_star w_star (α_p + α_q) α_p hw_cb3 hw_cb3
    (hαpq_bd.trans (le_max_right _ _)) (hαp_bd.trans (le_max_right _ _))
    (by simpa using hδ_pos i_star)
    (by simpa [dist_eq_norm, add_sub_cancel_left] using hαq_lt.trans_le (min_le_left _ _))
  have hx_base : x ∈ T_star.baseSet := by simpa [T_star, extChartAt_source] using hx_src_star
  have hcomp_p : α_p ∘L T_star.continuousLinearMapAt ℝ x = p_avg := by
    ext v_tan
    change p_avg (T_star.symmL ℝ x (T_star.continuousLinearMapAt ℝ x v_tan)) = p_avg v_tan
    rw [T_star.symmL_continuousLinearMapAt hx_base]
  have hcomp_pq : (α_p + α_q) ∘L T_star.continuousLinearMapAt ℝ x = p_avg + q_err := by
    ext v_tan
    change p_avg (T_star.symmL ℝ x (T_star.continuousLinearMapAt ℝ x v_tan)) +
        q_err (T_star.symmL ℝ x (T_star.continuousLinearMapAt ℝ x v_tan)) =
      p_avg v_tan + q_err v_tan
    rw [T_star.symmL_continuousLinearMapAt hx_base]
  rw [hwx_star, hcomp_pq, hcomp_p, ← hmf_decomp] at hclose
  linarith [(abs_sub_lt_iff.1 hclose).1]

end SmoothApprox

end Dynamics

