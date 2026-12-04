/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.VariationalValueFunction

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.DuBoisReymond

/-!
# Nonautonomous Tonelli Existence Theory and Legendre Momentum Continuity

Establishes continuity of the nonautonomous Legendre inverse momentum map and direct-method
existence of absolutely continuous action minimizers on finite-dimensional real inner product
spaces `E` for `Variational.IsNonautonomousTonelliOn L a b`, under standard Lean axioms:

1. **Continuity of the Nonautonomous Legendre Momentum**:
   - `Variational.continuousOn_nonautonomousLegendreMomentum`: continuity of
     `(t, x, p) ↦ Variational.nonautonomousLegendreMomentum L t x p` on `Icc a b ×ˢ Set.univ`.
2. **Direct Method Existence**:
   - `Variational.IsNonautonomousTonelliOn.exists_minimizer`: existence of an absolutely
     continuous minimizer `γ : ℝ → E` of `∫ s in a..b, L (s, γ s, deriv γ s)` connecting `x` to
     `y` on `[a, b]` (`a < b`).

## Main declarations

- `Variational.continuousOn_nonautonomousLegendreMomentum`
- `Variational.IsNonautonomousTonelliOn.exists_minimizer`
-/

@[expose] public section

namespace Variational

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal RealInnerProductSpace

section NonautonomousHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma eq_zero_of_tendsto_inv_mul_nonneg {f : ℝ → ℝ} {δ L₀ : ℝ} (hδ : 0 < δ)
    (hnonneg : ∀ ε, |ε| ≤ δ → 0 ≤ f ε)
    (htend : ∀ seq : ℕ → ℝ, (∀ n, |seq n| ≤ δ) → (∀ n, seq n ≠ 0) →
      Tendsto seq atTop (𝓝 0) → Tendsto (fun n ↦ (seq n)⁻¹ * f (seq n)) atTop (𝓝 L₀)) :
    L₀ = 0 := by
  let a : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 1)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by dsimp only [a]; positivity
  have ha_le : ∀ n, |a n| ≤ δ := fun n ↦ by
    rw [abs_of_pos (ha_pos n)]; exact div_le_self hδ.le (by linarith)
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    simpa only [a, mul_zero, div_eq_mul_inv, one_div, one_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  have hge : 0 ≤ L₀ := ge_of_tendsto (htend a ha_le (fun n ↦ (ha_pos n).ne') ha_lim)
    (Eventually.of_forall fun n ↦ mul_nonneg (inv_nonneg.mpr (ha_pos n).le) (hnonneg _ (ha_le n)))
  have hle : L₀ ≤ 0 := le_of_tendsto (htend (fun n ↦ -a n) (fun n ↦ by rw [abs_neg]; exact ha_le n)
      (fun n ↦ neg_ne_zero.mpr (ha_pos n).ne') (by simpa only [neg_zero] using ha_lim.neg))
    (Eventually.of_forall fun n ↦ mul_nonpos_of_nonpos_of_nonneg
      (inv_nonpos.mpr (neg_nonpos.mpr (ha_pos n).le)) (hnonneg _ (by rw [abs_neg]; exact ha_le n)))
  exact le_antisymm hle hge

private lemma inner_deriv_intervalIntegrable_and_integral
    {γ : ℝ → E} {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b) (c : E) :
    IntervalIntegrable (fun t ↦ ⟪c, deriv γ t⟫_ℝ) volume a b ∧
      (∫ t in a..b, ⟪c, deriv γ t⟫_ℝ) = ⟪c, γ b - γ a⟫_ℝ := by
  have hdi := hγ.intervalIntegrable_deriv_of_finiteDimensional
  set φ := toDual ℝ E c
  have hc := φ.intervalIntegral_comp_comm hdi
  rw [hγ.integral_deriv_eq_sub_of_finiteDimensional] at hc
  exact ⟨⟨φ.integrable_comp hdi.1, φ.integrable_comp hdi.2⟩, by simpa [φ] using hc⟩

private lemma norm_nonautonomousLegendreMomentum_le {L : ℝ × E × E → ℝ} {a b : ℝ}
    (hL : IsNonautonomousTonelliOn L a b) {Rx Rp : ℝ} :
    ∃ R : ℝ, 0 < R ∧ ∀ s ∈ Icc a b, ∀ x p : E, ‖x‖ ≤ Rx → ‖p‖ ≤ Rp →
      ‖nonautonomousLegendreMomentum L s x p‖ ≤ R := by
  obtain ⟨B₀, _, hB₀⟩ := hL.exists_c2_bounds_on_closedBall (max Rx 0) 0
  obtain ⟨C, hC⟩ := hL.exists_linear_lower_bound (max Rp 0 + 1)
  refine ⟨max (C + B₀ + 1) 1, by positivity, fun s hs x p hx hp ↦ ?_⟩
  set v : E := nonautonomousLegendreMomentum L s x p
  have hL0 := (hB₀ s hs x 0 (hx.trans (le_max_left _ _)) (by simp)).1
  have h1 : ⟪v, p⟫_ℝ - L (s, x, v) = nonautonomousHamiltonian L s x p :=
    (Dynamics.fenchelDual_eq_inner_sub (hL.isLocallyUniformlyConvex_fiber hs x)
      (hL.isSuperlinear_fiber hs x) p).symm
  have h2 : -L (s, x, 0) ≤ nonautonomousHamiltonian L s x p := by
    have hle := Dynamics.inner_le_add_fenchelDual (hL.isLocallyUniformlyConvex_fiber hs x)
      (hL.isSuperlinear_fiber hs x) (0 : E) p
    change ⟪(0 : E), p⟫_ℝ ≤ L (s, x, 0) + nonautonomousHamiltonian L s x p at hle
    rw [inner_zero_left] at hle
    linarith
  have hin : ⟪v, p⟫_ℝ ≤ max Rp 0 * ‖v‖ :=
    (real_inner_le_norm v p).trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hp.trans (le_max_left _ _)) (norm_nonneg v))
  have hlow := hC s hs x v
  have hL0_le : L (s, x, 0) ≤ B₀ := (abs_le.mp hL0).2
  have hv_le : ‖v‖ ≤ C + B₀ := by linarith
  exact hv_le.trans ((by linarith : C + B₀ ≤ C + B₀ + 1).trans (le_max_left _ _))

private lemma continuousOn_nonautonomousHamiltonian {L : ℝ × E × E → ℝ} {a b : ℝ}
    (hL : IsNonautonomousTonelliOn L a b) :
    ContinuousOn (fun z : ℝ × E × E ↦ nonautonomousHamiltonian L z.1 z.2.1 z.2.2)
      (Icc a b ×ˢ Set.univ) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  rintro ⟨⟨t₀, x₀, p₀⟩, ht₀_mem⟩
  have ht₀ : t₀ ∈ Icc a b := ht₀_mem.1
  obtain ⟨R, hR, hR_bd⟩ := norm_nonautonomousLegendreMomentum_le hL
    (Rx := ‖x₀‖ + 1) (Rp := ‖p₀‖ + 1)
  rw [Metric.continuousAt_iff]
  intro ε hε
  set K : Set (ℝ × E × E × E) :=
    Icc a b ×ˢ (Metric.closedBall x₀ 1 ×ˢ (Metric.closedBall p₀ 1 ×ˢ Metric.closedBall (0 : E) R))
  have hK : IsCompact K := isCompact_Icc.prod ((isCompact_closedBall x₀ 1).prod
    ((isCompact_closedBall p₀ 1).prod (isCompact_closedBall (0 : E) R)))
  let Φ : ℝ × E × E × E → ℝ := fun q ↦ ⟪q.2.2.2, q.2.2.1⟫_ℝ - L (q.1, q.2.1, q.2.2.2)
  have hΦ_cont : Continuous Φ :=
    (continuous_inner.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))).sub
      (hL.contDiff.continuous.comp (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
  obtain ⟨δ₀, hδ₀, hΦ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hΦ_cont.continuousOn) ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, ?_⟩
  rintro ⟨⟨t, x, p⟩, ht_mem⟩ hdist
  have ht : t ∈ Icc a b := ht_mem.1
  have hdist_val : dist (t, x, p) (t₀, x₀, p₀) < min δ₀ 1 := hdist
  have hx1 : x ∈ Metric.closedBall x₀ 1 :=
    (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans
      (hdist_val.le.trans (min_le_right _ _)))
  have hp1 : p ∈ Metric.closedBall p₀ 1 :=
    (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans
      (hdist_val.le.trans (min_le_right _ _)))
  have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
    have h1 : ‖x - x₀‖ ≤ 1 := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hx1
    calc ‖x‖ = ‖x₀ + (x - x₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + 1 := by linarith
  have hp_norm : ‖p‖ ≤ ‖p₀‖ + 1 := by
    have h1 : ‖p - p₀‖ ≤ 1 := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hp1
    calc ‖p‖ = ‖p₀ + (p - p₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖p₀‖ + ‖p - p₀‖ := norm_add_le _ _
      _ ≤ ‖p₀‖ + 1 := by linarith
  let v₀ : E := nonautonomousLegendreMomentum L t₀ x₀ p₀
  let v : E := nonautonomousLegendreMomentum L t x p
  have hv₀_mem : v₀ ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hR_bd t₀ ht₀ x₀ p₀ (by linarith [norm_nonneg x₀]) (by linarith [norm_nonneg p₀])
  have hv_mem : v ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hR_bd t ht x p hx_norm hp_norm
  have hx₀1 : x₀ ∈ Metric.closedBall x₀ 1 := Metric.mem_closedBall_self zero_le_one
  have hp₀1 : p₀ ∈ Metric.closedBall p₀ 1 := Metric.mem_closedBall_self zero_le_one
  have hq_dist : ∀ u : E, dist (t, x, p, u) (t₀, x₀, p₀, u) < δ₀ := fun u ↦ by
    have h1 : dist (t, x, p, u) (t₀, x₀, p₀, u) = dist (t, x, p) (t₀, x₀, p₀) := by
      simp [Prod.dist_eq]
    rw [h1]; exact hdist_val.trans_le (min_le_left _ _)
  have hΦ_v₀ : |Φ (t, x, p, v₀) - Φ (t₀, x₀, p₀, v₀)| < ε :=
    hΦ_unif (t, x, p, v₀) ⟨ht, hx1, hp1, hv₀_mem⟩ (t₀, x₀, p₀, v₀) ⟨ht₀, hx₀1, hp₀1, hv₀_mem⟩
      (hq_dist v₀)
  have hΦ_v : |Φ (t, x, p, v) - Φ (t₀, x₀, p₀, v)| < ε :=
    hΦ_unif (t, x, p, v) ⟨ht, hx1, hp1, hv_mem⟩ (t₀, x₀, p₀, v) ⟨ht₀, hx₀1, hp₀1, hv_mem⟩
      (hq_dist v)
  have heq₀ : nonautonomousHamiltonian L t₀ x₀ p₀ = Φ (t₀, x₀, p₀, v₀) :=
    Dynamics.fenchelDual_eq_inner_sub (hL.isLocallyUniformlyConvex_fiber ht₀ x₀)
      (hL.isSuperlinear_fiber ht₀ x₀) p₀
  have heq : nonautonomousHamiltonian L t x p = Φ (t, x, p, v) :=
    Dynamics.fenchelDual_eq_inner_sub (hL.isLocallyUniformlyConvex_fiber ht x)
      (hL.isSuperlinear_fiber ht x) p
  have hle_v₀ : Φ (t, x, p, v₀) ≤ nonautonomousHamiltonian L t x p := by
    have hle := Dynamics.inner_le_add_fenchelDual (hL.isLocallyUniformlyConvex_fiber ht x)
      (hL.isSuperlinear_fiber ht x) v₀ p
    change ⟪v₀, p⟫_ℝ ≤ L (t, x, v₀) + nonautonomousHamiltonian L t x p at hle
    change ⟪v₀, p⟫_ℝ - L (t, x, v₀) ≤ nonautonomousHamiltonian L t x p
    linarith
  have hle_v : Φ (t₀, x₀, p₀, v) ≤ nonautonomousHamiltonian L t₀ x₀ p₀ := by
    have hle := Dynamics.inner_le_add_fenchelDual (hL.isLocallyUniformlyConvex_fiber ht₀ x₀)
      (hL.isSuperlinear_fiber ht₀ x₀) v p₀
    change ⟪v, p₀⟫_ℝ ≤ L (t₀, x₀, v) + nonautonomousHamiltonian L t₀ x₀ p₀ at hle
    change ⟪v, p₀⟫_ℝ - L (t₀, x₀, v) ≤ nonautonomousHamiltonian L t₀ x₀ p₀
    linarith
  change |nonautonomousHamiltonian L t x p - nonautonomousHamiltonian L t₀ x₀ p₀| < ε
  rw [abs_lt]
  constructor
  · have := (abs_lt.mp hΦ_v₀).1; linarith
  · have := (abs_lt.mp hΦ_v).2; linarith

/-- Continuity of `nonautonomousLegendreMomentum` on `Icc a b ×ˢ Set.univ`. -/
theorem continuousOn_nonautonomousLegendreMomentum {L : ℝ × E × E → ℝ} {a b : ℝ}
    (hL : IsNonautonomousTonelliOn L a b) :
    ContinuousOn (fun z : ℝ × E × E ↦ nonautonomousLegendreMomentum L z.1 z.2.1 z.2.2)
      (Icc a b ×ˢ Set.univ) := by
  have hH_cont := continuousOn_nonautonomousHamiltonian hL
  rw [continuousOn_iff_continuous_domRestrict, Metric.continuous_iff]
  rintro ⟨⟨t₀, x₀, p₀⟩, ht₀_mem⟩ ε hε
  have ht₀ : t₀ ∈ Icc a b := ht₀_mem.1
  obtain ⟨R, hR, hR_bd⟩ := norm_nonautonomousLegendreMomentum_le hL
    (Rx := ‖x₀‖ + 1) (Rp := ‖p₀‖ + 1)
  obtain ⟨α, hα, hquad⟩ :=
    (hL.isLocallyUniformlyConvex_fiber ht₀ x₀).exists_taylor_and_gradient_mono_on_ball
    (R := R) hR
  let v₀ : E := nonautonomousLegendreMomentum L t₀ x₀ p₀
  have hv₀_norm : ‖v₀‖ ≤ R :=
    hR_bd t₀ ht₀ x₀ p₀ (by linarith [norm_nonneg x₀]) (by linarith [norm_nonneg p₀])
  have hv₀_grad : gradient (fun v ↦ L (t₀, x₀, v)) v₀ = p₀ :=
    Dynamics.gradient_legendreInv (hL.isLocallyUniformlyConvex_fiber ht₀ x₀)
      (hL.isSuperlinear_fiber ht₀ x₀) p₀
  set η : ℝ := (α / 2) * (min (ε / 2) 1) ^ 2
  have hη : 0 < η := by positivity
  set K : Set (ℝ × E × E × E) :=
    Icc a b ×ˢ (Metric.closedBall x₀ 1 ×ˢ (Metric.closedBall p₀ 1 ×ˢ Metric.closedBall (0 : E) R))
  have hK : IsCompact K := isCompact_Icc.prod ((isCompact_closedBall x₀ 1).prod
    ((isCompact_closedBall p₀ 1).prod (isCompact_closedBall (0 : E) R)))
  let Φ : ℝ × E × E × E → ℝ := fun q ↦ ⟪q.2.2.2, q.2.2.1⟫_ℝ - L (q.1, q.2.1, q.2.2.2)
  have hΦ_cont : Continuous Φ :=
    (continuous_inner.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))).sub
      (hL.contDiff.continuous.comp (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
  obtain ⟨δ₁, hδ₁, hΦ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hΦ_cont.continuousOn) (η / 2) (half_pos hη)
  obtain ⟨δ₂, hδ₂, hH_cont_at⟩ := Metric.continuous_iff.mp hH_cont.domRestrict
    ⟨(t₀, x₀, p₀), ht₀_mem⟩ (η / 2) (half_pos hη)
  refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁ hδ₂) one_pos, ?_⟩
  rintro ⟨⟨t, x, p⟩, ht_mem⟩ hdist
  have ht : t ∈ Icc a b := ht_mem.1
  have hdist_val : dist (t, x, p) (t₀, x₀, p₀) < min (min δ₁ δ₂) 1 := hdist
  have hx1 : x ∈ Metric.closedBall x₀ 1 :=
    (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans
      (hdist_val.le.trans (min_le_right _ _)))
  have hp1 : p ∈ Metric.closedBall p₀ 1 :=
    (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans
      (hdist_val.le.trans (min_le_right _ _)))
  have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
    have h1 : ‖x - x₀‖ ≤ 1 := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hx1
    calc ‖x‖ = ‖x₀ + (x - x₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + 1 := by linarith
  have hp_norm : ‖p‖ ≤ ‖p₀‖ + 1 := by
    have h1 : ‖p - p₀‖ ≤ 1 := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hp1
    calc ‖p‖ = ‖p₀ + (p - p₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖p₀‖ + ‖p - p₀‖ := norm_add_le _ _
      _ ≤ ‖p₀‖ + 1 := by linarith
  let v : E := nonautonomousLegendreMomentum L t x p
  have hv_norm : ‖v‖ ≤ R := hR_bd t ht x p hx_norm hp_norm
  have hv_mem : v ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hv_norm
  have hq_dist : dist (t, x, p, v) (t₀, x₀, p₀, v) < δ₁ := by
    have h1 : dist (t, x, p, v) (t₀, x₀, p₀, v) = dist (t, x, p) (t₀, x₀, p₀) := by
      simp [Prod.dist_eq]
    rw [h1]; exact hdist_val.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hΦ_v : |Φ (t, x, p, v) - Φ (t₀, x₀, p₀, v)| < η / 2 :=
    hΦ_unif (t, x, p, v) ⟨ht, hx1, hp1, hv_mem⟩ (t₀, x₀, p₀, v)
      ⟨ht₀, Metric.mem_closedBall_self zero_le_one, Metric.mem_closedBall_self zero_le_one, hv_mem⟩
      hq_dist
  have hH_d : |nonautonomousHamiltonian L t x p - nonautonomousHamiltonian L t₀ x₀ p₀| < η / 2 := by
    simpa [Real.dist_eq] using
      hH_cont_at ⟨(t, x, p),
        ht_mem⟩ (hdist_val.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have h1 := (hquad v₀ v hv₀_norm hv_norm).1
  rw [hv₀_grad] at h1
  have heq₀ : nonautonomousHamiltonian L t₀ x₀ p₀ = ⟪v₀, p₀⟫_ℝ - L (t₀, x₀, v₀) :=
    Dynamics.fenchelDual_eq_inner_sub (hL.isLocallyUniformlyConvex_fiber ht₀ x₀)
      (hL.isSuperlinear_fiber ht₀ x₀) p₀
  have heq : nonautonomousHamiltonian L t x p = Φ (t, x, p, v) :=
    Dynamics.fenchelDual_eq_inner_sub (hL.isLocallyUniformlyConvex_fiber ht x)
      (hL.isSuperlinear_fiber ht x) p
  have hgap : (α / 2) * ‖v - v₀‖ ^ 2 < η := by
    have hinner : ⟪p₀, v - v₀⟫_ℝ = ⟪v, p₀⟫_ℝ - ⟪v₀, p₀⟫_ℝ := by
      rw [inner_sub_right, real_inner_comm p₀ v, real_inner_comm p₀ v₀]
    have hgap1 : (α / 2) * ‖v - v₀‖ ^ 2 ≤
      nonautonomousHamiltonian L t₀ x₀ p₀ - Φ (t₀, x₀, p₀, v) := by
      dsimp only [Φ]; linarith
    have h_a := (abs_lt.mp hΦ_v).2
    have h_b := (abs_lt.mp hH_d).1
    linarith
  have hsq : ‖v - v₀‖ ^ 2 < (min (ε / 2) 1) ^ 2 :=
    lt_of_mul_lt_mul_left hgap (half_pos hα).le
  have hdist_v : ‖v - v₀‖ < min (ε / 2) 1 := by
    by_contra hge
    push Not at hge
    have hpow : (min (ε / 2) 1) ^ 2 ≤ ‖v - v₀‖ ^ 2 :=
      pow_le_pow_left₀ (le_min (half_pos hε).le zero_le_one) hge 2
    linarith
  change dist v v₀ < ε
  rw [dist_eq_norm]
  exact hdist_v.trans_le ((min_le_left _ _).trans (by linarith))

private lemma exists_nonaut_fenchel_bound_on_closedBall {L : ℝ × E × E → ℝ} {a b : ℝ}
    (hL : IsNonautonomousTonelliOn L a b) (x₀ : E) (Rx Rp : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc a b, ∀ q p : E, q ∈ Metric.closedBall x₀ Rx → ‖p‖ ≤ Rp →
      |nonautonomousHamiltonian L s q p| ≤ B := by
  obtain ⟨B₀, hB₀_nn, hB₀⟩ := hL.exists_c2_bounds_on_closedBall (‖x₀‖ + max Rx 0) 0
  obtain ⟨C, hC⟩ := hL.exists_linear_lower_bound (max Rp 0 + 1)
  refine ⟨max B₀ C, le_trans hB₀_nn (le_max_left _ _), fun s hs q p hq hp ↦ ?_⟩
  have hq_norm : ‖q‖ ≤ ‖x₀‖ + max Rx 0 := by
    have h1 : ‖q - x₀‖ ≤ max Rx 0 := by
      rw [← dist_eq_norm]; exact (Metric.mem_closedBall.mp hq).trans (le_max_left _ _)
    calc ‖q‖ = ‖x₀ + (q - x₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖x₀‖ + ‖q - x₀‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + max Rx 0 := by linarith
  have hL0 := (hB₀ s hs q 0 hq_norm (by simp)).1
  have hH_ge : -B₀ ≤ nonautonomousHamiltonian L s q p := by
    rw [nonautonomousHamiltonian_apply, Dynamics.fenchelDual_apply]
    have hbdd : BddAbove (Set.range fun v : E ↦ ⟪v, p⟫_ℝ - L (s, q, v)) :=
      Dynamics.bddAbove_fenchelDual_range
        (hL.contDiff.continuous.comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
        (hL.isSuperlinear_fiber hs q) p
    have h0 := le_csSup hbdd ⟨0, rfl⟩
    change ⟪(0 : E), p⟫_ℝ - L (s, q, 0) ≤ _ at h0
    rw [inner_zero_left, zero_sub] at h0
    linarith [(abs_le.mp hL0).2]
  have hH_le : nonautonomousHamiltonian L s q p ≤ C := by
    rw [nonautonomousHamiltonian_apply, Dynamics.fenchelDual_apply]
    refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨v, rfl⟩
    have hin : ⟪v, p⟫_ℝ ≤ max Rp 0 * ‖v‖ :=
      (real_inner_le_norm v p).trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hp.trans (le_max_left _ _))
          (norm_nonneg v))
    have hv_nn : 0 ≤ ‖v‖ := norm_nonneg v
    linarith [hC s hs q v]
  exact abs_le.mpr ⟨by linarith [le_max_left B₀ C], by linarith [le_max_right B₀ C]⟩

private lemma mul_norm_sub_le_nonautAction_subinterval {L : ℝ × E × E → ℝ} {a b : ℝ}
    (hab : a < b) {x y : E} {η : ℝ → E} (hη : IsNonautonomousActionCurve L a b x y η)
    {M C : ℝ} (m₀ : ℝ) (hM : 0 < M)
    (hC : ∀ s ∈ Icc a b, ∀ q v : E, M * ‖v‖ - C ≤ L (s, q, v))
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc a b) (hs₂ : s₂ ∈ Icc a b) (hs12 : s₁ ≤ s₂) :
    M * ‖η s₂ - η s₁‖ ≤
      (∫ t in Ioc s₁ s₂, (L (t, η t, deriv η t) - m₀)) + (max (C + m₀) 0 + 1) * (s₂ - s₁) := by
  have hηs := hη.1.mono (by
    rw [uIcc_of_le hs12, uIcc_of_le hab.le]; exact Icc_subset_Icc hs₁.1 hs₂.2)
  have hLi : IntegrableOn (fun t ↦ L (t, η t, deriv η t) - m₀) (Ioc s₁ s₂) volume :=
    (hη.2.2.2.sub intervalIntegrable_const).1.mono_set (Ioc_subset_Ioc hs₁.1 hs₂.2)
  have hKi : IntegrableOn (fun _ : ℝ ↦ max (C + m₀) 0 + 1) (Ioc s₁ s₂) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hmono : (∫ t in Ioc s₁ s₂, M * ‖deriv η t‖) ≤
      ∫ t in Ioc s₁ s₂, ((L (t, η t, deriv η t) - m₀) + (max (C + m₀) 0 + 1)) := by
    refine integral_mono_ae (hηs.integrableOn_deriv_Ioc.norm.const_mul M) (hLi.add hKi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htab : t ∈ Icc a b := ⟨hs₁.1.trans ht.1.le, ht.2.trans hs₂.2⟩
    linarith [hC t htab (η t) (deriv η t), le_max_left (C + m₀) 0]
  rw [integral_const_mul, integral_add hLi hKi, setIntegral_const, Measure.real_def,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hs12), smul_eq_mul,
    mul_comm (s₂ - s₁)] at hmono
  exact (mul_le_mul_of_nonneg_left (by
    rw [← hηs.integral_deriv_eq_sub_of_finiteDimensional, ← intervalIntegral.integral_of_le hs12]
    exact intervalIntegral.norm_integral_le_integral_norm hs12) hM.le).trans hmono

private lemma exists_equi_ac_and_ball_of_nonautAction_le {L : ℝ × E × E → ℝ} {a b : ℝ}
    (hL : IsNonautonomousTonelliOn L a b) (hab : a < b) {x y : E} (A : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ η, IsNonautonomousActionCurve L a b x y η →
      (∫ s in a..b, L (s, η s, deriv η s)) ≤ A →
      ∀ P ∈ AbsolutelyContinuousOnInterval.disjWithin a b,
        (∑ i ∈ Finset.range P.1, dist (P.2 i).1 (P.2 i).2) < δ →
        (∑ i ∈ Finset.range P.1, dist (η (P.2 i).1) (η (P.2 i).2)) ≤ ε / 2) ∧
    (∃ R : ℝ, 0 ≤ R ∧ ∀ η, IsNonautonomousActionCurve L a b x y η →
      (∫ s in a..b, L (s, η s, deriv η s)) ≤ A →
      ∀ s ∈ Icc a b, η s ∈ Metric.closedBall x R) := by
  obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
  set D := max (A - (b - a) * m₀) 0 + 1
  have hD : 0 < D := by linarith [le_max_right (A - (b - a) * m₀) 0]
  have htot : ∀ η, IsNonautonomousActionCurve L a b x y η →
      (∫ s in a..b, L (s, η s, deriv η s)) ≤ A →
      (∫ s in Ioc a b, (L (s, η s, deriv η s) - m₀)) ≤ D := fun η hη hηA ↦ by
    have heq : (∫ s in Ioc a b, (L (s, η s, deriv η s) - m₀)) =
        (∫ s in a..b, L (s, η s, deriv η s)) - (b - a) * m₀ := by
      rw [← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_sub hη.2.2.2 intervalIntegrable_const]
      simp [smul_eq_mul]
    linarith [le_max_left (A - (b - a) * m₀) 0]
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · set M := 4 * D / ε; have hM : 0 < M := by positivity
    obtain ⟨C, hC⟩ := hL.exists_linear_lower_bound M
    set K := max (C + m₀) 0 + 1; have hK : 0 < K := by linarith [le_max_right (C + m₀) 0]
    refine ⟨D / K, div_pos hD hK, fun η hη hηA P hP hlen ↦ ?_⟩
    have hLi := (hη.2.2.2.sub (intervalIntegrable_const (c := m₀))).1
    have hsum := Finset.sum_le_sum (s := Finset.range P.1) fun i hi ↦
        show M * dist (η (P.2 i).1) (η (P.2 i).2) ≤
          (∫ t in uIoc (P.2 i).1 (P.2 i).2, (L (t, η t, deriv η t) - m₀)) +
            K * dist (P.2 i).1 (P.2 i).2 by
      have h1 : (P.2 i).1 ∈ Icc a b := uIcc_of_le hab.le ▸ (hP.1 i hi).1
      have h2 : (P.2 i).2 ∈ Icc a b := uIcc_of_le hab.le ▸ (hP.1 i hi).2
      rw [show dist (η (P.2 i).1) (η (P.2 i).2) =
          ‖η (max (P.2 i).1 (P.2 i).2) - η (min (P.2 i).1 (P.2 i).2)‖ by
        rcases le_total (P.2 i).1 (P.2 i).2 with h | h <;> simp [h, dist_eq_norm, norm_sub_rev],
        Real.dist_eq, ← max_sub_min_eq_abs', uIoc]
      exact mul_norm_sub_le_nonautAction_subinterval hab hη m₀ hM hC
        ⟨le_min h1.1 h2.1, min_le_of_left_le h1.2⟩
        ⟨le_max_of_le_left h1.1, max_le h1.2 h2.2⟩ min_le_max
    have hunion := (integral_biUnion_finset (Finset.range P.1) (fun _ _ ↦ measurableSet_uIoc) hP.2
      fun i hi ↦ hLi.mono_set (by
        have h := AbsolutelyContinuousOnInterval.uIoc_subset_of_mem_disjWithin hP
          (Finset.mem_range.mp hi); rwa [uIoc_of_le hab.le] at h)).symm
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hunion] at hsum
    have hU_sub : (⋃ i ∈ Finset.range P.1, uIoc (P.2 i).1 (P.2 i).2) ⊆ Ioc a b := by
      simpa only [uIoc_of_le hab.le] using
        AbsolutelyContinuousOnInterval.biUnion_uIoc_subset_of_mem_disjWithin hP
    have hleD := (setIntegral_mono_set hLi
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦
        sub_nonneg.mpr (hm₀ t (Ioc_subset_Icc_self ht) (η t) (deriv η t))))
      hU_sub.eventuallySubset).trans (htot η hη hηA)
    have hKle : K * ∑ i ∈ Finset.range P.1, dist (P.2 i).1 (P.2 i).2 ≤ D := by
      have := mul_le_mul_of_nonneg_left hlen.le hK.le; rwa [mul_div_cancel₀ D hK.ne'] at this
    rw [← show 2 * D / M = ε / 2 by dsimp only [M]; field_simp [hD.ne', hε.ne']; ring,
      le_div_iff₀ hM, mul_comm]; linarith
  · obtain ⟨C, hC⟩ := hL.exists_linear_lower_bound 1
    set K := max (C + m₀) 0 + 1; have hK : 0 < K := by linarith [le_max_right (C + m₀) 0]
    refine ⟨D + K * (b - a), by positivity, fun η hη hηA s hs ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← hη.2.1]
    have h1 := mul_norm_sub_le_nonautAction_subinterval hab hη m₀ one_pos hC
      (left_mem_Icc.mpr hab.le) hs hs.1
    have h2 := (setIntegral_mono_set (hη.2.2.2.sub (intervalIntegrable_const (c := m₀))).1
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦
        sub_nonneg.mpr (hm₀ t (Ioc_subset_Icc_self ht) (η t) (deriv η t))))
      (Ioc_subset_Ioc_right hs.2).eventuallySubset).trans (htot η hη hηA)
    have hsab : s - a ≤ b - a := sub_le_sub_right hs.2 a
    linarith [mul_le_mul_of_nonneg_left hsab hK.le]

private lemma exists_ac_subseq_of_nonautAction_le {L : ℝ × E × E → ℝ} {a b : ℝ}
    (hL : IsNonautonomousTonelliOn L a b) (hab : a < b) {x y : E} {A : ℝ}
    {γ_seq : ℕ → ℝ → E}
    (hγ_seq : ∀ n, IsNonautonomousActionCurve L a b x y (γ_seq n))
    (hγ_leA : ∀ n, (∫ s in a..b, L (s, γ_seq n s, deriv (γ_seq n) s)) ≤ A) :
    ∃ (φ : ℕ → ℕ) (γ : ℝ → E) (R : ℝ), 0 ≤ R ∧ StrictMono φ ∧
      AbsolutelyContinuousOnInterval γ a b ∧ γ a = x ∧ γ b = y ∧
      (∀ s : ℝ, γ s ∈ Metric.closedBall x R) ∧
      (∀ n (s : ℝ), s ∈ Icc a b → γ_seq n s ∈ Metric.closedBall x R) ∧
      TendstoUniformlyOn (fun n ↦ γ_seq (φ n)) γ atTop (Icc a b) := by
  obtain ⟨hequi, R, hR, hball⟩ := exists_equi_ac_and_ball_of_nonautAction_le hL hab A
  let I : Type := Icc a b
  let F : ℕ → (I →ᵇ E) := fun n ↦ BoundedContinuousFunction.mkOfBound
    ⟨fun t : I ↦ γ_seq n t.1, (hγ_seq n).1.continuousOn.comp_continuous continuous_subtype_val
      fun t ↦ by rw [uIcc_of_le hab.le]; exact t.2⟩
    (2 * R) fun s t ↦ (dist_triangle_right (γ_seq n s.1) (γ_seq n t.1) x).trans (by
      linarith [Metric.mem_closedBall.mp (hball _ (hγ_seq n) (hγ_leA n) s.1 s.2),
        Metric.mem_closedBall.mp (hball _ (hγ_seq n) (hγ_leA n) t.1 t.2)])
  have hF_eq : Equicontinuous ((↑) : range F → I → E) := fun t₀ ↦ by
    rw [Metric.equicontinuousAt_iff_right]; intro ε hε; obtain ⟨δ, hδ, hδ_ac⟩ := hequi ε hε
    rw [Metric.eventually_nhds_iff]; refine ⟨δ, hδ, fun t ht ⟨u, hu⟩ ↦ ?_⟩; obtain ⟨n, rfl⟩ := hu
    let P : ℕ × (ℕ → ℝ × ℝ) := (1, fun _ ↦ (t₀.1, t.1))
    have hP : P ∈ AbsolutelyContinuousOnInterval.disjWithin a b :=
      ⟨fun i hi ↦ by simp only [P, Finset.mem_range, Nat.lt_one_iff] at hi ⊢; subst hi
                     rw [uIcc_of_le hab.le]; exact ⟨t₀.2, t.2⟩,
       fun i hi j hj hij ↦ by simp only [P, Finset.coe_range, mem_Iio, Nat.lt_one_iff] at hi hj
                              exact (hij (hi.trans hj.symm)).elim⟩
    have hle := hδ_ac _ (hγ_seq n) (hγ_leA n) P hP (by
      simpa only [P, Finset.range_one, Finset.sum_singleton, dist_comm,
        ← Subtype.dist_eq] using ht)
    simp only [P, Finset.range_one, Finset.sum_singleton] at hle
    exact lt_of_le_of_lt hle (by linarith)
  obtain ⟨G, -, φ, hφ_mono, hφ_lim⟩ := (BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall x R) (isCompact_closedBall x R) (range F)
    (fun _ t ⟨n, hn⟩ ↦ hn ▸ hball _ (hγ_seq n) (hγ_leA n) t.1 t.2) hF_eq).isSeqCompact
    (fun n ↦ subset_closure (mem_range_self n))
  let γ : ℝ → E := fun t ↦ G ⟨max a (min b t), le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hγ_unif : TendstoUniformlyOn (fun n ↦ γ_seq (φ n)) γ atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hφ_lim) ε hε)
    exact eventually_atTop.mpr ⟨N, fun n hn t ht ↦ by
      rw [show γ t = G ⟨t, ht⟩ by dsimp only [γ]; congr 1; ext; simp [ht.1, ht.2]]
      exact hN n hn _⟩
  have hpt : ∀ t ∈ Icc a b, ∀ c, (∀ n, γ_seq (φ n) t = c) → γ t = c := fun t ht c hc ↦
    tendsto_nhds_unique (by simpa only [show (fun n ↦ γ_seq (φ n) t) = fun _ ↦ c from funext hc]
      using hγ_unif.tendsto_at ht) tendsto_const_nhds
  have hγ_ball : ∀ t : ℝ, γ t ∈ Metric.closedBall x R := fun t ↦ by
    set s := max a (min b t)
    have hs : s ∈ Icc a b := ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
    have hlim := hγ_unif.tendsto_at hs
    have hmem := Metric.isClosed_closedBall.mem_of_tendsto hlim
      (Eventually.of_forall fun n ↦ hball _ (hγ_seq (φ n)) (hγ_leA (φ n)) s hs)
    have hγeq : γ t = γ s := by
      dsimp only [γ]; congr 2; rw [min_eq_right hs.2, max_eq_right hs.1]
    exact hγeq ▸ hmem
  refine ⟨φ, γ, R, hR, hφ_mono, ?_, hpt a (left_mem_Icc.mpr hab.le) x fun n ↦ (hγ_seq (φ n)).2.1,
    hpt b (right_mem_Icc.mpr hab.le) y fun n ↦ (hγ_seq (φ n)).2.2.1, hγ_ball,
    fun n t ht ↦ hball _ (hγ_seq n) (hγ_leA n) t ht, hγ_unif⟩
  rw [absolutelyContinuousOnInterval_iff]; intro ε hε; obtain ⟨δ, hδ, hδ_ac⟩ := hequi ε hε
  refine ⟨δ, hδ, fun P hP hlen ↦ ?_⟩
  linarith [le_of_tendsto (tendsto_finsetSum (Finset.range P.1) fun i hi ↦
    (hγ_unif.tendsto_at (uIcc_of_le hab.le ▸ (hP.1 i hi).1)).dist
      (hγ_unif.tendsto_at (uIcc_of_le hab.le ▸ (hP.1 i hi).2)))
    (Eventually.of_forall fun n ↦ hδ_ac _ (hγ_seq (φ n)) (hγ_leA (φ n)) P hP hlen)]

private lemma integral_supporting_le_of_continuous_nonaut
    {L : ℝ × E × E → ℝ} {a b : ℝ} (hL : IsNonautonomousTonelliOn L a b) (hab : a < b)
    {x y : E} {R : ℝ} {γ_seq : ℕ → ℝ → E} {γ : ℝ → E}
    (hγ_seq : ∀ n, IsNonautonomousActionCurve L a b x y (γ_seq n))
    (hγ_ball : ∀ n (t : ℝ), t ∈ Icc a b → γ_seq n t ∈ Metric.closedBall x R)
    (hγ_ac : AbsolutelyContinuousOnInterval γ a b)
    (hγ_unif : TendstoUniformlyOn γ_seq γ atTop (Icc a b))
    (hact_lim : Tendsto (fun n ↦ ∫ s in a..b, L (s, γ_seq n s, deriv (γ_seq n) s))
      atTop (𝓝 (nonautonomousMinimalAction L a b x y))) {q : ℝ → E} (hq : Continuous q) :
    ∫ s in a..b, (⟪q s, deriv γ s⟫_ℝ - nonautonomousHamiltonian L s (γ s) (q s)) ≤
      nonautonomousMinimalAction L a b x y := by
  have hH_cont := continuousOn_nonautonomousHamiltonian hL
  obtain ⟨s₀, _, hs₀⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ hq.norm.continuousOn
  obtain ⟨B, _, hB⟩ := exists_nonaut_fenchel_bound_on_closedBall hL x R ‖q s₀‖
  have hγ_di := hγ_ac.intervalIntegrable_deriv_of_finiteDimensional
  have hγ_c : ContinuousOn γ (Icc a b) := uIcc_of_le hab.le ▸ hγ_ac.continuousOn
  have hint_in : IntervalIntegrable (fun s ↦ ⟪q s, deriv γ s⟫_ℝ) volume a b :=
    ⟨(hγ_ac.integrableOn_deriv_Ioc.norm.const_mul ‖q s₀‖).mono'
      (continuous_inner.comp_aestronglyMeasurable
        (hq.aestronglyMeasurable.prodMk hγ_ac.integrableOn_deriv_Ioc.aestronglyMeasurable))
      (by rw [ae_restrict_iff' measurableSet_Ioc]; exact Eventually.of_forall fun s hs ↦
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          (hs₀ (Ioc_subset_Icc_self hs)) (norm_nonneg _))), by simp [Ioc_eq_empty_of_le hab.le]⟩
  have hint_H : IntervalIntegrable (fun s ↦ nonautonomousHamiltonian L s (γ s) (q s)) volume a b :=
    (ContinuousOn.comp hH_cont
      (continuousOn_id.prodMk (hγ_c.prodMk hq.continuousOn))
      fun s hs ↦ ⟨hs, trivial⟩).intervalIntegrable_of_Icc hab.le
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set S_n := (∫ s in a..b, ‖deriv γ s‖) + (b - a) + 1
  have hS : 0 < S_n := by
    have : 0 ≤ ∫ s in a..b, ‖deriv γ s‖ :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ norm_nonneg _
    linarith
  set η := ε / S_n; have hη : 0 < η := div_pos hε hS
  obtain ⟨δ₁, hδ₁, hq_δ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hq.continuousOn) η hη
  have hH_two : ContinuousOn (fun p : ℝ × ℝ ↦ nonautonomousHamiltonian L p.1 (γ p.1) (q p.2))
      (Icc a b ×ˢ Icc a b) :=
    ContinuousOn.comp (g := fun z : ℝ × E × E ↦ nonautonomousHamiltonian L z.1 z.2.1 z.2.2)
      hH_cont (continuousOn_fst.prodMk
        ((hγ_c.comp continuousOn_fst mapsTo_fst_prod).prodMk
          (hq.continuousOn.comp continuousOn_snd mapsTo_snd_prod)))
      (fun p hp ↦ ⟨hp.1, trivial⟩)
  obtain ⟨δ₂, hδ₂, hH_δ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH_two) η hη
  set δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
  have hm_r : (0 : ℝ) < m := (div_pos (sub_pos.mpr hab) hδ).trans hm
  have hstep : (b - a) / m < δ :=
    (div_lt_iff₀ hm_r).mpr (by rwa [div_lt_iff₀ hδ, mul_comm] at hm)
  set t : ℕ → ℝ := fun k ↦ a + (k : ℝ) * (b - a) / m
  have ht0 : t 0 = a := by simp [t]
  have htm : t m = b := by simp [t, mul_div_cancel_left₀ (b - a) hm_r.ne']
  have ht_mono : ∀ k < m, t k ≤ t (k + 1) := fun k _ ↦ by dsimp only [t]; gcongr; simp
  have ht_mem : ∀ k ≤ m, t k ∈ Icc a b := fun k hk ↦ ⟨by
    dsimp only [t]; linarith [show 0 ≤ (k : ℝ) * (b - a) / m by positivity], by
    dsimp only [t]
    have hmul : (k : ℝ) * (b - a) / m ≤ b - a := by
      rw [div_le_iff₀ hm_r]
      nlinarith [show (k : ℝ) ≤ m from Nat.cast_le.mpr hk, sub_pos.mpr hab]
    linarith⟩
  have hsub_k : ∀ k < m, uIcc (t k) (t (k + 1)) ⊆ uIcc a b := fun k hkm ↦ by
    rw [uIcc_of_le (ht_mono k hkm), uIcc_of_le hab.le]
    exact Icc_subset_Icc (ht_mem k hkm.le).1 (ht_mem (k + 1) hkm).2
  let G_step : (ℝ → E) → ℕ → ℝ := fun η k ↦
    ⟪q (t k), η (t (k + 1)) - η (t k)⟫_ℝ -
      ∫ s in (t k)..(t (k + 1)), nonautonomousHamiltonian L s (η s) (q (t k))
  have hG_eq : ∀ {η : ℝ → E} {k}, k < m → AbsolutelyContinuousOnInterval η a b →
      IntervalIntegrable
        (fun s ↦ ⟪q (t k), deriv η s⟫_ℝ - nonautonomousHamiltonian L s (η s) (q (t k)))
        volume (t k) (t (k + 1)) ∧
      G_step η k = ∫ s in (t k)..(t (k + 1)),
        (⟪q (t k), deriv η s⟫_ℝ - nonautonomousHamiltonian L s (η s) (q (t k))) := by
    intro η k hkm hη_ac; have hac := hη_ac.mono (hsub_k k hkm)
    obtain ⟨hin, heq⟩ := inner_deriv_intervalIntegrable_and_integral hac (q (t k))
    have hHi : IntervalIntegrable
        (fun s ↦ nonautonomousHamiltonian L s (η s) (q (t k))) volume (t k) (t (k + 1)) := by
      have hsub_Icc : uIcc (t k) (t (k + 1)) ⊆ Icc a b :=
        uIcc_of_le hab.le ▸ hsub_k k hkm
      have hco : ContinuousOn (fun s ↦ nonautonomousHamiltonian L s (η s) (q (t k)))
          (uIcc (t k) (t (k + 1))) :=
        ContinuousOn.comp (g := fun z : ℝ × E × E ↦ nonautonomousHamiltonian L z.1 z.2.1 z.2.2)
          hH_cont (continuousOn_id.prodMk (hac.continuousOn.prodMk continuousOn_const))
          fun s hs ↦ ⟨hsub_Icc hs, trivial⟩
      exact hco.intervalIntegrable
    exact ⟨hin.sub hHi, by dsimp only [G_step]; rw [← heq, intervalIntegral.integral_sub hin hHi]⟩
  have hgrid : (∑ k ∈ Finset.range m, G_step γ k) ≤ nonautonomousMinimalAction L a b x y := by
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum (f := fun k n ↦ G_step (γ_seq n) k)
      (Finset.range m) fun k hk ↦ ?_) hact_lim (Eventually.of_forall fun n ↦ ?_)
    · have hkm := Finset.mem_range.mp hk
      have hsub_Icc : uIcc (t k) (t (k + 1)) ⊆ Icc a b :=
        uIcc_of_le hab.le ▸ hsub_k k hkm
      refine (tendsto_const_nhds.inner ((hγ_unif.tendsto_at (ht_mem (k + 1) hkm)).sub
        (hγ_unif.tendsto_at (ht_mem k hkm.le)))).sub
        (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
          (Eventually.of_forall fun n ↦ by
            have hco : ContinuousOn (fun s ↦ nonautonomousHamiltonian L s (γ_seq n s) (q (t k)))
                (uIcc (t k) (t (k + 1))) :=
              ContinuousOn.comp
                (g := fun z : ℝ × E × E ↦ nonautonomousHamiltonian L z.1 z.2.1 z.2.2) hH_cont
                (continuousOn_id.prodMk
                  (((hγ_seq n).1.mono (hsub_k k hkm)).continuousOn.prodMk continuousOn_const))
                fun s hs ↦ ⟨hsub_Icc hs, trivial⟩
            exact (hco.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
          (Eventually.of_forall fun n ↦ Eventually.of_forall fun s hs ↦ by
            have hsu : s ∈ Icc a b := by
              rw [uIoc_of_le (ht_mono k hkm)] at hs
              exact ⟨le_trans (ht_mem k hkm.le).1 hs.1.le, le_trans hs.2 (ht_mem (k + 1) hkm).2⟩
            simpa only [Real.norm_eq_abs] using
              hB s hsu (γ_seq n s) (q (t k)) (hγ_ball n s hsu) (hs₀ (ht_mem k hkm.le)))
          intervalIntegrable_const (Eventually.of_forall fun s hs ↦ by
            have hsu : s ∈ Icc a b := by
              rw [uIoc_of_le (ht_mono k hkm)] at hs
              exact ⟨le_trans (ht_mem k hkm.le).1 hs.1.le, le_trans hs.2 (ht_mem (k + 1) hkm).2⟩
            have hca : ContinuousWithinAt
                (fun z : ℝ × E × E ↦ nonautonomousHamiltonian L z.1 z.2.1 z.2.2)
                (Icc a b ×ˢ Set.univ) (s, γ s, q (t k)) :=
              hH_cont (s, γ s, q (t k)) ⟨hsu, trivial⟩
            have htend : Tendsto (fun n ↦ (s, γ_seq n s, q (t k))) atTop
                (𝓝[Icc a b ×ˢ Set.univ] (s, γ s, q (t k))) := by
              refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun _ ↦ ⟨hsu, trivial⟩⟩
              rw [nhds_prod_eq, nhds_prod_eq]
              exact (tendsto_const_nhds (x := s)).prodMk
                ((hγ_unif.tendsto_at hsu).prodMk (tendsto_const_nhds (x := q (t k))))
            exact hca.tendsto.comp htend))
    · have hsum := Finset.sum_le_sum (s := Finset.range m) fun k hk ↦
          show G_step (γ_seq n) k ≤
            ∫ s in (t k)..(t (k + 1)), L (s, γ_seq n s, deriv (γ_seq n) s) by
        have hkm := Finset.mem_range.mp hk; obtain ⟨hGi, hGe⟩ := hG_eq hkm (hγ_seq n).1; rw [hGe]
        refine intervalIntegral.integral_mono_on (ht_mono k hkm) hGi
          ((hγ_seq n).2.2.2.mono_set (hsub_k k hkm)) fun s hs ↦ ?_
        have hsu : s ∈ Icc a b :=
          ⟨le_trans (ht_mem k hkm.le).1 hs.1, le_trans hs.2 (ht_mem (k + 1) hkm).2⟩
        have h := Dynamics.inner_le_add_fenchelDual
          (hL.isLocallyUniformlyConvex_fiber hsu (γ_seq n s))
          (hL.isSuperlinear_fiber hsu (γ_seq n s)) (deriv (γ_seq n) s) (q (t k))
        change ⟪deriv (γ_seq n) s, q (t k)⟫_ℝ ≤
          L (s, γ_seq n s, deriv (γ_seq n) s) + nonautonomousHamiltonian L s (γ_seq n s) (q (t k))
          at h
        rw [real_inner_comm] at h; linarith
      rwa [intervalIntegral.sum_integral_adjacent_intervals
        (fun k hkm ↦ (hγ_seq n).2.2.2.mono_set (hsub_k k hkm)), ht0, htm] at hsum
  have hsum := Finset.sum_le_sum (s := Finset.range m) fun k hk ↦
      show (∫ s in (t k)..(t (k + 1)),
          (⟪q s, deriv γ s⟫_ℝ - nonautonomousHamiltonian L s (γ s) (q s))) ≤
        G_step γ k + ∫ s in (t k)..(t (k + 1)), (η * ‖deriv γ s‖ + η) by
    have hkm := Finset.mem_range.mp hk; obtain ⟨hGi, hGe⟩ := hG_eq hkm hγ_ac
    have hdi := ((hγ_di.norm.const_mul η).add
      (intervalIntegrable_const (c := η))).mono_set (hsub_k k hkm)
    rw [hGe, ← intervalIntegral.integral_add hGi hdi]
    refine intervalIntegral.integral_mono_on (ht_mono k hkm)
      ((hint_in.sub hint_H).mono_set (hsub_k k hkm)) (hGi.add hdi) fun s hs ↦ ?_
    have hsm : s ∈ Icc a b :=
      ⟨le_trans (ht_mem k hkm.le).1 hs.1, le_trans hs.2 (ht_mem (k + 1) hkm).2⟩
    have hdst : dist s (t k) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have : t (k + 1) - t k = (b - a) / m := by dsimp only [t]; push_cast; ring
      linarith [hs.2]
    have hqc : ‖q s - q (t k)‖ ≤ η := by simpa only [dist_eq_norm] using
      (hq_δ s hsm (t k) (ht_mem k hkm.le) (lt_of_lt_of_le hdst (min_le_left _ _))).le
    have hHc : |nonautonomousHamiltonian L s (γ s) (q (t k)) -
        nonautonomousHamiltonian L s (γ s) (q s)| ≤ η := by
      simpa only [Real.dist_eq, Function.comp_apply] using
        (hH_δ (s, t k) ⟨hsm, ht_mem k hkm.le⟩ (s, s) ⟨hsm, hsm⟩
          (by rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
              exact lt_of_lt_of_le hdst (min_le_right _ _))).le
    have hind : ⟪q s, deriv γ s⟫_ℝ - ⟪q (t k), deriv γ s⟫_ℝ ≤ η * ‖deriv γ s‖ := by
      rw [← inner_sub_left]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hqc (norm_nonneg _))
    linarith [le_abs_self (nonautonomousHamiltonian L s (γ s) (q (t k)) -
      nonautonomousHamiltonian L s (γ s) (q s))]
  rw [Finset.sum_add_distrib,
    intervalIntegral.sum_integral_adjacent_intervals
      (fun k hkm ↦ (hint_in.sub hint_H).mono_set (hsub_k k hkm)),
    intervalIntegral.sum_integral_adjacent_intervals
      (fun k hkm ↦
        ((hγ_di.norm.const_mul η).add intervalIntegrable_const).mono_set (hsub_k k hkm)),
    ht0, htm, intervalIntegral.integral_add (hγ_di.norm.const_mul η) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul] at hsum
  have h1 := mul_le_mul_of_nonneg_left
    (show (∫ s in a..b, ‖deriv γ s‖) + (b - a) ≤ S_n by dsimp only [S_n]; linarith) hη.le
  rw [div_mul_cancel₀ ε hS.ne'] at h1; linarith

private lemma integral_truncated_gradient_le_nonaut
    {L : ℝ × E × E → ℝ} {a b : ℝ} (hL : IsNonautonomousTonelliOn L a b) (hab : a < b)
    {x y : E} {R_x : ℝ} {γ : ℝ → E} (hγ_ac : AbsolutelyContinuousOnInterval γ a b)
    (hγ_ball : ∀ s : ℝ, γ s ∈ Metric.closedBall x R_x)
    (hcont_bound : ∀ q : ℝ → E, Continuous q →
      ∫ s in a..b, (⟪q s, deriv γ s⟫_ℝ - nonautonomousHamiltonian L s (γ s) (q s)) ≤
        nonautonomousMinimalAction L a b x y) (R : ℝ) :
    let pR := fun s ↦ if ‖deriv γ s‖ ≤ R then gradient (fun v ↦ L (s, γ s, v)) (deriv γ s) else 0
    IntegrableOn (fun s ↦ ⟪pR s, deriv γ s⟫_ℝ - nonautonomousHamiltonian L s (γ s) (pR s))
        (Ioc a b) volume ∧
      (∫ s in Ioc a b, (⟪pR s, deriv γ s⟫_ℝ - nonautonomousHamiltonian L s (γ s) (pR s))) ≤
        nonautonomousMinimalAction L a b x y := by
  intro pR
  have hH_cont := continuousOn_nonautonomousHamiltonian hL
  set μ : Measure ℝ := volume.restrict (Ioc a b)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let in3 : E →L[ℝ] ℝ × E × E := (ContinuousLinearMap.inr ℝ ℝ (E × E)).comp
    (ContinuousLinearMap.inr ℝ E E)
  set G : ℝ × E × E → E := fun z ↦ gradient (fun v ↦ L (z.1, z.2.1, v)) z.2.2
  have hG_c : Continuous G := by
    have heq : G = fun z ↦ (toDual ℝ E).symm (((compL ℝ E (ℝ × E × E) ℝ).flip in3)
        (fderiv ℝ L z)) := by
      ext ⟨t, q, v⟩
      change (toDual ℝ E).symm (fderiv ℝ (fun v' ↦ L (t, q, v')) v) = _
      have hL_diff := (hL.contDiff.differentiable (by norm_num)) (t, q, v)
      have harg : HasFDerivAt (fun v' : E ↦ (t, q, v')) in3 v :=
        ((hasFDerivAt_const (𝕜 := ℝ) t v).prodMk
          ((hasFDerivAt_const (𝕜 := ℝ) q v).prodMk (hasFDerivAt_id v))).congr_fderiv
            (ContinuousLinearMap.ext fun δ ↦ by simp [in3])
      have hcomp : HasFDerivAt (fun v' : E ↦ L (t, q, v')) ((fderiv ℝ L (t, q, v)).comp in3) v :=
        hL_diff.hasFDerivAt.comp v harg
      rw [hcomp.fderiv]; rfl
    rw [heq]
    exact ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap).continuous.comp
      (((compL ℝ E (ℝ × E × E) ℝ).flip in3).continuous.comp
        (hL.contDiff.continuous_fderiv (by norm_num)))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod ((isCompact_closedBall x R_x).prod
    (isCompact_closedBall (0 : E) R))).exists_bound_of_continuousOn hG_c.continuousOn
  set MR := max M₀ 1; have hMR : 0 < MR := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hpR_bdd : ∀ s ∈ Ioc a b, ‖pR s‖ ≤ MR := fun s hs ↦ by
    dsimp only [pR]; split_ifs with hvs
    · exact (hM₀ (s, γ s, deriv γ s) ⟨Ioc_subset_Icc_self hs, hγ_ball s,
        by simpa only [Metric.mem_closedBall, dist_zero_right] using hvs⟩).trans (le_max_left _ _)
    · rw [norm_zero]; exact hMR.le
  have hγ_c : ContinuousOn γ (Ioc a b) :=
    hγ_ac.continuousOn.mono (Ioc_subset_Icc_self.trans (uIcc_of_le hab.le).symm.subset)
  have hv_m : AEStronglyMeasurable (deriv γ) μ :=
    hγ_ac.integrableOn_deriv_Ioc.aestronglyMeasurable
  let v₀ : ℝ → E := hv_m.mk (deriv γ)
  have hS_m : MeasurableSet {s : ℝ | ‖v₀ s‖ ≤ R} :=
    measurableSet_le hv_m.stronglyMeasurable_mk.norm.measurable measurable_const
  have hpR_m : AEStronglyMeasurable pR μ := by
    refine (((hG_c.comp_aestronglyMeasurable
      (continuous_id.aestronglyMeasurable.prodMk
        ((hγ_c.aestronglyMeasurable measurableSet_Ioc).prodMk
          hv_m.stronglyMeasurable_mk.aestronglyMeasurable))).indicator hS_m)).congr ?_
    filter_upwards [hv_m.ae_eq_mk] with s hs
    change Set.indicator {s : ℝ | ‖v₀ s‖ ≤ R} (fun s ↦ G (s, γ s, v₀ s)) s = pR s
    dsimp only [pR]; rw [Set.indicator_apply]
    split_ifs with h1 h2
    · exact congrArg (fun u ↦ G (s, γ s, u)) hs.symm
    · exact (h2 (by change ‖v₀ s‖ ≤ R at h1; dsimp only [v₀] at h1; rwa [hs])).elim
    · exact (h1 (by change ‖v₀ s‖ ≤ R; dsimp only [v₀]; rwa [← hs])).elim
    · rfl
  have hpR_int : Integrable pR μ := Integrable.of_bound hpR_m MR
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hpR_bdd))
  have hg_raw : ∀ k : ℕ, ∃ g : ℝ →ᵇ E,
      ∫⁻ s, ‖pR s - g s‖ₑ ∂μ ≤ ((k : ℝ≥0∞) + 1)⁻¹ ∧ Integrable g μ := fun k ↦
    hpR_int.exists_boundedContinuous_lintegral_sub_le (ε := ((k : ℝ≥0∞) + 1)⁻¹)
      (ENNReal.inv_ne_zero.mpr (by simp))
  choose g hg_err hg_int using hg_raw
  have hg_eLp : Tendsto (fun k ↦ eLpNorm (fun s ↦ g k s - pR s) 1 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Nat.cast_add, Nat.cast_one] using
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
      (fun _ ↦ zero_le) fun k ↦ by
        rw [eLpNorm_one_eq_lintegral_eNorm
          (show AEStronglyMeasurable (fun s ↦ g k s - pR s) μ from
            ((hg_int k).sub hpR_int).aestronglyMeasurable)]
        simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one,
          show (fun s ↦ ‖g k s - pR s‖ₑ) = fun s ↦ ‖pR s - g k s‖ₑ from
            funext fun s ↦ by rw [← eNorm_neg, neg_sub]] using hg_err k
  obtain ⟨ψ, _, hψ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hg_eLp).exists_seq_tendsto_ae
  let cl : E → E := fun v ↦ (MR / max MR ‖v‖) • v
  have hcl_c : Continuous cl := (continuous_const.div (continuous_const.max continuous_norm)
    fun v ↦ (lt_of_lt_of_le hMR (le_max_left MR ‖v‖)).ne').smul continuous_id
  have hcl_n : ∀ v, ‖cl v‖ ≤ MR := fun v ↦ by
    have hd : 0 < max MR ‖v‖ := lt_of_lt_of_le hMR (le_max_left MR ‖v‖)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hMR.le hd.le),
      div_mul_eq_mul_div, div_le_iff₀ hd]
    exact mul_le_mul_of_nonneg_left (le_max_right MR ‖v‖) hMR.le
  let q : ℕ → ℝ → E := fun k s ↦ cl (g (ψ k) s)
  have hq_c : ∀ k, Continuous (q k) := fun k ↦ hcl_c.comp (g (ψ k)).continuous
  let Φ : (ℝ → E) → ℝ → ℝ := fun v s ↦
    ⟪v s, deriv γ s⟫_ℝ - nonautonomousHamiltonian L s (γ s) (v s)
  obtain ⟨BH, _, hBH⟩ := exists_nonaut_fenchel_bound_on_closedBall hL x R_x MR
  let bnd := fun s ↦ MR * ‖deriv γ s‖ + BH
  have hbnd_i : Integrable bnd μ := (hγ_ac.integrableOn_deriv_Ioc.norm.const_mul MR).add
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  have hnb : ∀ v : ℝ → E, (∀ s ∈ Ioc a b, ‖v s‖ ≤ MR) →
      ∀ᵐ s ∂μ, ‖Φ v s‖ ≤ bnd s := fun v hv ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (norm_sub_le _ _).trans (add_le_add
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hv s hs) (norm_nonneg _)))
      (hBH s (Ioc_subset_Icc_self hs) (γ s) (v s) (hγ_ball s) (hv s hs)))
  have hH_clamped_c : Continuous
      (fun z : ℝ × E × E ↦ nonautonomousHamiltonian L (max a (min b z.1)) z.2.1 z.2.2) :=
    hH_cont.comp_continuous
      ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd)
      fun z ↦ ⟨⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩, trivial⟩
  have hγ_m : AEStronglyMeasurable γ μ := hγ_c.aestronglyMeasurable measurableSet_Ioc
  have hdv_m : AEStronglyMeasurable (deriv γ) μ := hγ_ac.integrableOn_deriv_Ioc.aestronglyMeasurable
  have hpm : ∀ v : ℝ → E, AEStronglyMeasurable v μ → AEStronglyMeasurable (Φ v) μ := fun v hv ↦ by
    have hH_ae : AEStronglyMeasurable
        (fun s ↦ nonautonomousHamiltonian L s (γ s) (v s)) μ := by
      refine (hH_clamped_c.comp_aestronglyMeasurable
        (continuous_id.aestronglyMeasurable.prodMk (hγ_m.prodMk hv))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs_mem : s ∈ Icc a b := Ioc_subset_Icc_self hs
      have hcs : max a (min b s) = s := by rw [min_eq_right hs_mem.2, max_eq_right hs_mem.1]
      exact congrArg (fun τ ↦ nonautonomousHamiltonian L τ (γ s) (v s)) hcs
    exact (continuous_inner.comp_aestronglyMeasurable (hv.prodMk hdv_m)).sub hH_ae
  have hlim := tendsto_integral_of_dominated_convergence bnd
    (fun k ↦ hpm (q k) (hq_c k).aestronglyMeasurable) hbnd_i
    (fun k ↦ hnb (q k) fun s _ ↦ hcl_n (g (ψ k) s))
    (by filter_upwards [hψ_ae, ae_restrict_mem measurableSet_Ioc] with s hs hs_mem
        have hs_Icc : s ∈ Icc a b := Ioc_subset_Icc_self hs_mem
        have hcs : max a (min b s) = s := by rw [min_eq_right hs_Icc.2, max_eq_right hs_Icc.1]
        have hq_s : Tendsto (fun k ↦ q k s) atTop (𝓝 (pR s)) :=
          (show cl (pR s) = pR s by
            simp only [cl, max_eq_left (hpR_bdd s hs_mem), div_self hMR.ne', one_smul]) ▸
            (hcl_c.tendsto (pR s)).comp hs
        have hprod : Tendsto (fun k ↦ (s, γ s, q k s)) atTop (𝓝 (s, γ s, pR s)) := by
          rw [nhds_prod_eq, nhds_prod_eq]
          exact (tendsto_const_nhds (x := s)).prodMk ((tendsto_const_nhds (x := γ s)).prodMk hq_s)
        have hH_t : Tendsto (fun k ↦ nonautonomousHamiltonian L s (γ s) (q k s)) atTop
            (𝓝 (nonautonomousHamiltonian L s (γ s) (pR s))) := by
          simpa only [Function.comp_def, hcs] using
            (hH_clamped_c.tendsto (s, γ s, pR s)).comp hprod
        exact (hq_s.inner tendsto_const_nhds).sub hH_t)
  exact ⟨hbnd_i.mono' (hpm pR hpR_m) (hnb pR hpR_bdd),
    le_of_tendsto hlim (Eventually.of_forall fun k ↦ by
      simpa only [μ, ← intervalIntegral.integral_of_le hab.le] using hcont_bound (q k) (hq_c k))⟩

end NonautonomousHelpers

section NonautonomousExistence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Nonautonomous Tonelli existence theorem**: for any `L` satisfying
`IsNonautonomousTonelliOn L a b` with `a < b` and endpoints `x, y : E`, there exists an admissible
absolutely continuous curve `γ` connecting `x` to `y` on `[a, b]` attaining
`nonautonomousMinimalAction L a b x y`. -/
theorem IsNonautonomousTonelliOn.exists_minimizer
    {L : ℝ × E × E → ℝ} {a b : ℝ} (hL : IsNonautonomousTonelliOn L a b) (hab : a < b) (x y : E) :
    ∃ γ : ℝ → E, IsNonautonomousActionCurve L a b x y γ ∧
      (∫ s in a..b, L (s, γ s, deriv γ s)) = nonautonomousMinimalAction L a b x y := by
  have hseg : IsNonautonomousActionCurve L a b x y
      (fun s ↦ x + ((s - a) / (b - a)) • (y - x)) := by
    set v : E := (b - a)⁻¹ • (y - x)
    have hlip : LipschitzWith ‖v‖₊ (fun s : ℝ ↦ x + (s - a) • v) :=
      LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul,
          show (s₁ - a) - (s₂ - a) = s₁ - s₂ by ring, norm_smul,
          Real.norm_eq_abs, ← Real.dist_eq, mul_comm]; rfl
    have heq_seg : (fun s : ℝ ↦ x + ((s - a) / (b - a)) • (y - x)) =
        fun s ↦ x + (s - a) • v := funext fun s ↦ by
      simp only [v, div_eq_mul_inv, mul_smul]
    have hdv : ∀ s : ℝ, deriv (fun r : ℝ ↦ x + ((r - a) / (b - a)) • (y - x)) s = v := fun s ↦ by
      rw [heq_seg]
      simpa only [one_smul] using
        ((((hasDerivAt_id' s).sub_const a).smul_const v).const_add x).deriv
    refine ⟨heq_seg ▸ hlip.lipschitzOnWith.absolutelyContinuousOnInterval,
      by simp [sub_self, zero_div], by simp [div_self (sub_ne_zero.mpr hab.ne')], ?_⟩
    simp_rw [hdv]
    exact (hL.contDiff.continuous.comp
      (continuous_id.prodMk ((continuous_const.add (((continuous_id.sub continuous_const).div_const
        (b - a)).smul continuous_const)).prodMk continuous_const))).intervalIntegrable a b
  have hne : (nonautonomousActionValueSet L a b x y).Nonempty := ⟨_, ⟨_, hseg, rfl⟩⟩
  have hex : ∀ n : ℕ, ∃ η, IsNonautonomousActionCurve L a b x y η ∧
      (∫ s in a..b, L (s, η s, deriv η s)) <
        nonautonomousMinimalAction L a b x y + 1 / ((n : ℝ) + 1) :=
    fun n ↦
      let ⟨_, ⟨η, hη, rfl⟩, ha⟩ :=
        exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ (by positivity))
      ⟨η, hη, ha⟩
  choose γ_seq hγ_seq hγ_lt using hex
  have hact_lim : Tendsto (fun n ↦ ∫ s in a..b, L (s, γ_seq n s, deriv (γ_seq n) s))
      atTop (𝓝 (nonautonomousMinimalAction L a b x y)) := by
    obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
    have hbdd : BddBelow (nonautonomousActionValueSet L a b x y) := by
      refine ⟨(b - a) * m₀, ?_⟩
      rintro _ ⟨η, hη, rfl⟩
      rw [← show (∫ _ in a..b, m₀) = (b - a) * m₀ by simp]
      exact intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hη.2.2.2
        fun s hs ↦ hm₀ s hs (η s) (deriv η s)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun n ↦ csInf_le hbdd ⟨γ_seq n, hγ_seq n, rfl⟩)
      (fun n ↦ (hγ_lt n).le)
  obtain ⟨φ, γ, R_x, _, hφ_mono, hγ_ac, hγa, hγb, hγ_ball, hseq_ball, hγ_unif⟩ :=
    exists_ac_subseq_of_nonautAction_le hL hab hγ_seq
      (A := nonautonomousMinimalAction L a b x y + 1) fun n ↦ by
        linarith [hγ_lt n,
          show (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 from div_le_one_of_le₀ (by linarith) (by positivity)]
  have hcont_bound : ∀ q : ℝ → E, Continuous q →
      ∫ s in a..b, (⟪q s, deriv γ s⟫_ℝ - nonautonomousHamiltonian L s (γ s) (q s)) ≤
        nonautonomousMinimalAction L a b x y :=
    fun q hq ↦ integral_supporting_le_of_continuous_nonaut hL hab (fun n ↦ hγ_seq (φ n))
      (fun n t ht ↦ hseq_ball (φ n) t ht) hγ_ac hγ_unif (hact_lim.comp hφ_mono.tendsto_atTop) hq
  obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
  obtain ⟨B₀, _, hB₀⟩ := exists_nonaut_fenchel_bound_on_closedBall hL x R_x 0
  set c₀ := min m₀ (-B₀); set μ : Measure ℝ := volume.restrict (Ioc a b)
  have hc₀_i : Integrable (fun _ : ℝ ↦ c₀) μ := integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hsub_eq : ∀ f : ℝ → ℝ, Integrable f μ →
      (∫ s, (f s - c₀) ∂μ) = (∫ s, f s ∂μ) - (b - a) * c₀ := fun f hf ↦ by
    rw [integral_sub hf hc₀_i, setIntegral_const, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul]
  let pN : ℕ → ℝ → E := fun n s ↦
    if ‖deriv γ s‖ ≤ (n : ℝ) then gradient (fun v ↦ L (s, γ s, v)) (deriv γ s) else 0
  let gN : ℕ → ℝ → ℝ := fun n s ↦
    ⟪pN n s, deriv γ s⟫_ℝ - nonautonomousHamiltonian L s (γ s) (pN n s) - c₀
  have hopt : ∀ s ∈ Ioc a b, ⟪gradient (fun v ↦ L (s, γ s, v)) (deriv γ s), deriv γ s⟫_ℝ -
      nonautonomousHamiltonian L s (γ s) (gradient (fun v ↦ L (s, γ s, v)) (deriv γ s)) =
      L (s, γ s, deriv γ s) := fun s hs ↦ by
    have heq := (Dynamics.inner_eq_add_fenchelDual_iff
      (hL.isLocallyUniformlyConvex_fiber (Ioc_subset_Icc_self hs) (γ s))
      (hL.isSuperlinear_fiber (Ioc_subset_Icc_self hs) (γ s))
      (deriv γ s) (gradient (fun v ↦ L (s, γ s, v)) (deriv γ s))).mpr rfl
    change ⟪deriv γ s, gradient (fun v ↦ L (s, γ s, v)) (deriv γ s)⟫_ℝ =
      L (s, γ s, deriv γ s) +
        nonautonomousHamiltonian L s (γ s) (gradient (fun v ↦ L (s, γ s, v)) (deriv γ s)) at heq
    rw [real_inner_comm] at heq; linarith
  have hgN_nn : ∀ n, ∀ s ∈ Ioc a b, 0 ≤ gN n s := fun n s hs ↦ by
    dsimp only [gN, pN]; split_ifs with hvs
    · rw [hopt s hs]; linarith [hm₀ s (Ioc_subset_Icc_self hs) (γ s) (deriv γ s),
      min_le_left m₀ (-B₀)]
    · rw [inner_zero_left, zero_sub]
      linarith [le_abs_self (nonautonomousHamiltonian L s (γ s) 0),
        hB₀ s (Ioc_subset_Icc_self hs) (γ s) 0 (hγ_ball s) (by simp),
        min_le_right m₀ (-B₀)]
  have hgN_lim : ∀ s ∈ Ioc a b, Tendsto (fun n ↦ ENNReal.ofReal (gN n s)) atTop
      (𝓝 (ENNReal.ofReal (L (s, γ s, deriv γ s) - c₀))) :=
        fun s hs ↦ tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ge_atTop ⌈‖deriv γ s‖⌉₊] with n hn
    simp only [gN, pN, (Nat.le_ceil _).trans (Nat.cast_le.mpr hn), ↓reduceIte, hopt s hs]
  have hgN_le : ∀ n : ℕ, Integrable (gN n) μ ∧
      (∫⁻ s, ENNReal.ofReal (gN n s) ∂μ) ≤
        ENNReal.ofReal (nonautonomousMinimalAction L a b x y - (b - a) * c₀) := fun n ↦ by
    obtain ⟨hint, hle⟩ :=
      integral_truncated_gradient_le_nonaut hL hab hγ_ac hγ_ball hcont_bound n
    have hint' : Integrable (gN n) μ := hint.sub hc₀_i
    refine ⟨hint', ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint'
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall (hgN_nn n)))]
    exact ENNReal.ofReal_le_ofReal (by rw [hsub_eq _ hint]; linarith)
  have hfatou : ∫⁻ s, ENNReal.ofReal (L (s, γ s, deriv γ s) - c₀) ∂μ ≤
      ENNReal.ofReal (nonautonomousMinimalAction L a b x y - (b - a) * c₀) := by
    have hae_lim : ∀ᵐ s ∂μ, Tendsto (fun n ↦ ENNReal.ofReal (gN n s)) atTop
        (𝓝 (ENNReal.ofReal (L (s, γ s, deriv γ s) - c₀))) :=
      (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hgN_lim)
    calc ∫⁻ s, ENNReal.ofReal (L (s, γ s, deriv γ s) - c₀) ∂μ
        = ∫⁻ s, liminf (fun n ↦ ENNReal.ofReal (gN n s)) atTop ∂μ :=
            lintegral_congr_ae (by filter_upwards [hae_lim] with s hs; exact hs.liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ s, ENNReal.ofReal (gN n s) ∂μ) atTop :=
          lintegral_liminf_le' fun n ↦ (hgN_le n).1.aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal (nonautonomousMinimalAction L a b x y - (b - a) * c₀) :=
          liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ (hgN_le n).2).frequently
  have hL_nn : ∀ᵐ s ∂μ, 0 ≤ L (s, γ s, deriv γ s) - c₀ :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ by
      linarith [hm₀ s (Ioc_subset_Icc_self hs) (γ s) (deriv γ s), min_le_left m₀ (-B₀)])
  have hL_sub_i : Integrable (fun s ↦ L (s, γ s, deriv γ s) - c₀) μ :=
    ⟨(hL.contDiff.continuous.comp_aestronglyMeasurable
      (continuous_id.aestronglyMeasurable.prodMk
        (((hγ_ac.continuousOn.mono (Ioc_subset_Icc_self.trans
          (uIcc_of_le hab.le).symm.subset)).aestronglyMeasurable measurableSet_Ioc).prodMk
          hγ_ac.integrableOn_deriv_Ioc.aestronglyMeasurable))).sub aestronglyMeasurable_const, by
      rw [hasFiniteIntegral_iff_ofReal hL_nn]
      exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top⟩
  have hL_i : IntegrableOn (fun s ↦ L (s, γ s, deriv γ s)) (Ioc a b) volume :=
    (hL_sub_i.add hc₀_i).congr (Eventually.of_forall fun s ↦ sub_add_cancel _ _)
  have hγ_adm : IsNonautonomousActionCurve L a b x y γ :=
    ⟨hγ_ac, hγa, hγb, ⟨hL_i, by simp [Ioc_eq_empty_of_le hab.le]⟩⟩
  have hbdd : BddBelow (nonautonomousActionValueSet L a b x y) := by
    refine ⟨(b - a) * m₀, ?_⟩
    rintro _ ⟨η, hη, rfl⟩
    rw [← show (∫ _ in a..b, m₀) = (b - a) * m₀ by simp]
    exact intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hη.2.2.2
      fun s hs ↦ hm₀ s hs (η s) (deriv η s)
  have hmin_ge : 0 ≤ nonautonomousMinimalAction L a b x y - (b - a) * c₀ :=
    sub_nonneg.mpr <| le_csInf hne (by
      rintro _ ⟨η, hη, rfl⟩
      rw [← show (∫ _ in a..b, c₀) = (b - a) * c₀ by simp]
      exact intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hη.2.2.2
        fun s hs ↦ (min_le_left m₀ (-B₀)).trans (hm₀ s hs (η s) (deriv η s)))
  have hact_le : (∫ s in a..b, L (s, γ s, deriv γ s)) ≤ nonautonomousMinimalAction L a b x y := by
    rw [← ofReal_integral_eq_lintegral_ofReal hL_sub_i hL_nn,
      ENNReal.ofReal_le_ofReal_iff hmin_ge, hsub_eq _ hL_i,
      ← intervalIntegral.integral_of_le hab.le] at hfatou
    linarith
  exact ⟨γ, hγ_adm, le_antisymm hact_le (csInf_le hbdd ⟨γ, hγ_adm, rfl⟩)⟩

end NonautonomousExistence

end Variational
