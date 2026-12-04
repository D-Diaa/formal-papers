/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PrimitiveEquations.HydroPeriodicAlgebra

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Periodic Spectral Galerkin, Radial Cutoff, and Integral Energy Identities

This module provides textbook-general infrastructure for integral energy identities, weak temporal
derivatives on periodic domains, global Lipschitz radial cutoffs, linear ODE invariance, and
countable spectral Galerkin approximations:

* **Integral product and power rules**: Fubini-based product rule
  (`integral_prod_rule_of_eq_integral`), power rules (`pow_sub_eq_mul_integral_of_eq_integral`,
  `sum_sq_pow_sub_eq_integral`), real inner-product norm identities
  (`norm_sq_sub_eq_two_integral_inner`, `norm_sq_pow_sub_eq_integral`), complex norm-squared
  identity (`norm_sq_sub_eq_two_integral_complex`), and weighted countable $\ell^2$ spectral energy
  identities (`weighted_tsum_norm_sq_sub_eq`, `weighted_tsum_norm_sq_sub_eq_inner`).
* **Weak temporal derivatives and Fourier modes**: extraction of modewise integral equations from
  `HasScalarWeakTimeDerivOn` / `HasHorizWeakTimeDerivOn`, reconstruction from modal integrals via
  Parseval and dominated convergence, and fixed-step chaining to global weak temporal derivatives.
* **Global radial ball cutoff and ODE invariance**: `ballRetract R` (`LipschitzWith 2` for
  `R ≥ 0`), subspace and norm-preserving commutation, bilinear composition Lipschitz bounds, and
  linear symmetry / kernel invariance (`ode_comm_invariant`, `ode_ker_invariant`) for globally
  Lipschitz ODE trajectories.
* **Finite mode-box truncation and Fatou bounds**: `ModeBoxSub N`, `embedBox`, `truncBox`,
  high-frequency lower bounds outside `modeBox N`, pointwise and time-integrated Fatou bounds for
  countable $\ell^2$ sums (`summable_and_tsum_le_of_tendsto_modes`,
  `integrableOn_tsum_le_of_tendsto_modes`), and finite-cutoff tail-splitting estimates.

## Main definitions

* `PaperLib.Analysis.PDE.PrimitiveEquations.ballRetract`: radial projection onto the closed ball
  of radius `R`.
* `PaperLib.Analysis.PDE.PrimitiveEquations.ModeBoxSub`: subtype of modes in `modeBox N`.
* `PaperLib.Analysis.PDE.PrimitiveEquations.embedBox`: zero-padded extension from `ModeBoxSub N`.
* `PaperLib.Analysis.PDE.PrimitiveEquations.truncBox`: restriction to `ModeBoxSub N`.

## Main results

* `PaperLib.Analysis.PDE.PrimitiveEquations.integral_prod_rule_of_eq_integral`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.pow_sub_eq_mul_integral_of_eq_integral`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.sum_sq_pow_sub_eq_integral`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.norm_sq_pow_sub_eq_integral`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.weighted_tsum_norm_sq_sub_eq`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.weighted_tsum_norm_sq_sub_eq_inner`.
* `PaperLib.Analysis.PDE.PrimitiveEquations.lipschitzWith_ballRetract`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.ode_comm_invariant`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.ode_ker_invariant`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.lipschitzWith_bilinear_comp_ballRetract`.
* `PaperLib.Analysis.PDE.PrimitiveEquations.summable_and_tsum_le_of_tendsto_modes`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.integrableOn_tsum_le_of_tendsto_modes`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.tsum_modeWeight_le_finite_add_tail`.

## References

* F. Boyer and P. Fabrie, *Mathematical Tools for the Study of the Incompressible Navier–Stokes
  Equations and Related Models*, Springer, 2013.
* P. Constantin and C. Foias, *Navier–Stokes Equations*, University of Chicago Press, 1988.
* A. Majda, *Introduction to PDEs and Waves for the Atmosphere and Ocean*, AMS, 2003.
* R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.PrimitiveEquations

open Filter MeasureTheory Set Topology TauCeti.PDE
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Integral product rule, norm-power identities, and countable spectral energy identities -/

section IntegralProductRule

/-- Exhaustion of a countable index type `ι` by finite sets `countableBox N`. -/
private def countableBox {ι : Type*} [Countable ι] [DecidableEq ι] (N : ℕ) : Finset ι :=
  (Finset.range N).biUnion fun n ↦
    (@Encodable.decode₂ ι (Encodable.ofCountable ι) n).toFinset

private lemma mem_countableBox_self {ι : Type*} [Countable ι] [DecidableEq ι] (k : ι) :
    k ∈ countableBox (@Encodable.encode ι (Encodable.ofCountable ι) k + 1) := by
  unfold countableBox
  refine Finset.mem_biUnion.mpr
    ⟨@Encodable.encode ι (Encodable.ofCountable ι) k, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
  simp [Encodable.decode₂_encode]

private lemma countableBox_mono {ι : Type*} [Countable ι] [DecidableEq ι] {N₁ N₂ : ℕ}
    (h : N₁ ≤ N₂) : countableBox (ι := ι) N₁ ⊆ countableBox N₂ := by
  unfold countableBox
  exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono h)

private lemma exists_mem_countableBox {ι : Type*} [Countable ι] [DecidableEq ι] (k : ι) :
    ∃ N : ℕ, k ∈ countableBox N :=
  ⟨_, mem_countableBox_self k⟩

private lemma tendsto_sum_countableBox {ι : Type*} [Countable ι] [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] {f : ι → E} (hf : Summable f) :
    Tendsto (fun N ↦ ∑ k ∈ countableBox N, f k) atTop (𝓝 (∑' k, f k)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s₀, hs₀⟩ :=
    Filter.eventually_atTop.mp (hf.hasSum.eventually (Metric.ball_mem_nhds _ hε))
  refine ⟨s₀.sup (fun k ↦ @Encodable.encode ι (Encodable.ofCountable ι) k + 1),
    fun N hN ↦ hs₀ (countableBox N) fun k hk ↦ ?_⟩
  have hle : @Encodable.encode ι (Encodable.ofCountable ι) k + 1 ≤ N :=
    (Finset.le_sup (f := fun j ↦ @Encodable.encode ι (Encodable.ofCountable ι) j + 1) hk).trans hN
  exact countableBox_mono hle (mem_countableBox_self k)

private lemma integrableOn_continuousOn_mul {T : ℝ} {φ ψ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 T)) (hψ : IntegrableOn ψ (Icc 0 T) volume) :
    IntegrableOn (fun s ↦ φ s * ψ s) (Icc 0 T) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  refine Integrable.mono' (hψ.norm.const_mul M)
    ((hφ.aestronglyMeasurable measurableSet_Icc).mul hψ.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM s hs) (norm_nonneg _)

/-- Continuity on `[0, T]` of a function given by an indefinite Bochner integral of an integrable
function on `[0, T]`. -/
theorem continuousOn_of_eq_add_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {f f' : ℝ → E} (hf' : IntegrableOn f' (Icc 0 T) volume)
    (hf : ∀ t ∈ Icc 0 T, f t = f 0 + ∫ s in Ioo 0 t, f' s) :
    ContinuousOn f (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · simp [Icc_eq_empty_of_lt hT]
  · have hint : IntegrableOn f' (uIcc 0 T) volume := by rwa [uIcc_of_le hT]
    have hcont_int : ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, f' s) (Icc 0 T) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T) hint
      rwa [uIcc_of_le hT] at h1
    have hcont : ContinuousOn (fun t ↦ f 0 + ∫ s in (0 : ℝ)..t, f' s) (Icc 0 T) :=
      continuousOn_const.add hcont_int
    refine hcont.congr fun t ht ↦ ?_
    dsimp only
    rw [hf t ht, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]

/-- Real inner-product norm-squared integral rule: if `u(t) = u(0) + ∫₀ᵗ b(s) ds` in a Hilbert
space `H`, then `‖u(t)‖² - ‖u(0)‖² = 2 ∫₀ᵗ ⟪u(s), b(s)⟫ ds`. -/
theorem norm_sq_sub_eq_two_integral_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ} {u b : ℝ → H}
    (hb : IntegrableOn b (Icc 0 T) volume)
    (hu : ∀ t ∈ Icc 0 T, u t = u 0 + ∫ s in Ioo 0 t, b s) :
    ∀ t ∈ Icc 0 T,
      ‖u t‖ ^ 2 - ‖u 0‖ ^ 2 = 2 * ∫ s in Ioo 0 t, ⟪u s, b s⟫ := by
  have hu_cont : ContinuousOn u (Icc 0 T) := continuousOn_of_eq_add_integral hb hu
  intro t ht
  have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hb_t : IntegrableOn b (Ioo 0 t) volume := hb.mono_set hsub
  let F : ℝ → H := fun s ↦ ∫ v in Ioo 0 s, b v
  have hF_bdd : ∀ s ∈ Ioo 0 t, ‖F s‖ ≤ ∫ v in Ioo 0 t, ‖b v‖ := fun s hs ↦ by
    calc ‖F s‖ ≤ ∫ v in Ioo 0 s, ‖b v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v in Ioo 0 t, ‖b v‖ :=
          setIntegral_mono_set hb_t.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
            (Ioo_subset_Ioo_right hs.2.le).eventuallySubset
  let μ := volume.restrict (Ioo 0 t)
  let K : ℝ × ℝ → ℝ := fun p ↦ ⟪b p.1, b p.2⟫
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) :=
    (hb_t.aestronglyMeasurable.comp_fst).inner (hb_t.aestronglyMeasurable.comp_snd)
  have hK_int : Integrable K (μ.prod μ) := by
    refine (hb_t.norm.mul_prod hb_t.norm).mono' hK_meas ?_
    filter_upwards with p
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hS_meas : MeasurableSet S := (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hKS_int : Integrable (S.indicator K) (μ.prod μ) := hK_int.indicator hS_meas
  have hKSc_int : Integrable (Sᶜ.indicator K) (μ.prod μ) := hK_int.indicator hS_meas.compl
  have hsum_ind : ∫ p, K p ∂(μ.prod μ) =
      (∫ p, S.indicator K p ∂(μ.prod μ)) + ∫ p, Sᶜ.indicator K p ∂(μ.prod μ) := by
    rw [← integral_add hKS_int hKSc_int]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p ∈ S <;> simp [hp]
  have hprod_eq : ∫ p, K p ∂(μ.prod μ) = ⟪F t, F t⟫ := by
    rw [integral_prod _ hK_int]
    have hinner_y : ∀ x : ℝ, ∫ y, K (x, y) ∂μ = ⟪b x, F t⟫ := fun x ↦ by
      have hcomm := (innerSL ℝ (b x)).integral_comp_comm hb_t
      simpa only [innerSL_apply_apply] using hcomm
    simp_rw [hinner_y]
    have hcomm := ((innerSL ℝ).flip (F t)).integral_comp_comm hb_t
    simpa only [ContinuousLinearMap.flip_apply, innerSL_apply_apply] using hcomm
  have hpart1 : ∫ p, S.indicator K p ∂(μ.prod μ) = ∫ y in Ioo 0 t, ⟪F y, b y⟫ := by
    rw [integral_prod_symm _ hKS_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hrew : (fun x ↦ S.indicator K (x, y)) = (Iio y).indicator (fun x ↦ ⟪b x, b y⟫) := by
      ext x; by_cases hx : x < y <;> simp [S, K, hx]
    have hsub_y : Ioo 0 y ⊆ Ioo 0 t := Ioo_subset_Ioo_right hy.2.le
    have hcomm := ((innerSL ℝ).flip (b y)).integral_comp_comm (hb_t.mono_set hsub_y)
    rw [hrew, setIntegral_indicator measurableSet_Iio,
      show Ioo 0 t ∩ Iio y = Ioo 0 y from by
        ext x; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hy.2⟩, h.2⟩⟩]
    simpa only [ContinuousLinearMap.flip_apply, innerSL_apply_apply] using hcomm
  have hpart2 : ∫ p, Sᶜ.indicator K p ∂(μ.prod μ) = ∫ x in Ioo 0 t, ⟪F x, b x⟫ := by
    rw [integral_prod _ hKSc_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hrew : (fun y ↦ Sᶜ.indicator K (x, y)) = (Iic x).indicator (fun y ↦ ⟪b x, b y⟫) := by
      ext y; by_cases hy : y ≤ x <;> simp [S, K, hy]
    have hsub_x : Ioo 0 x ⊆ Ioo 0 t := Ioo_subset_Ioo_right hx.2.le
    have hcomm := (innerSL ℝ (b x)).integral_comp_comm (hb_t.mono_set hsub_x)
    rw [hrew, setIntegral_indicator measurableSet_Iic,
      show Ioo 0 t ∩ Iic x = Ioc 0 x from by
        ext y; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans_lt hx.2⟩, h.2⟩⟩,
      integral_Ioc_eq_integral_Ioo]
    simpa only [innerSL_apply_apply, real_inner_comm (b x) (F x)] using hcomm
  have hF_cont : ContinuousOn F (Icc 0 T) :=
    continuousOn_of_eq_add_integral (f := F) hb fun r _ ↦ by simp [F]
  have hFb_int : IntegrableOn (fun s ↦ ⟪F s, b s⟫) (Ioo 0 t) volume := by
    refine Integrable.mono' (hb_t.norm.const_mul (∫ v in Ioo 0 t, ‖b v‖))
      (((hF_cont.mono hsub).aestronglyMeasurable measurableSet_Ioo).inner
        hb_t.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hF_bdd s hs)
      (norm_nonneg _))
  have hu0b_int : IntegrableOn (fun s ↦ ⟪u 0, b s⟫) (Ioo 0 t) volume :=
    (innerSL ℝ (u 0)).integrable_comp hb_t
  have hrew_rhs : ∫ s in Ioo 0 t, ⟪u s, b s⟫ =
      (∫ s in Ioo 0 t, ⟪u 0, b s⟫) + ∫ s in Ioo 0 t, ⟪F s, b s⟫ := by
    have hcongr : ∫ s in Ioo 0 t, ⟪u s, b s⟫ =
        ∫ s in Ioo 0 t, (⟪u 0, b s⟫ + ⟪F s, b s⟫) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      rw [hu s hsT, inner_add_left]
    rw [hcongr, integral_add hu0b_int hFb_int]
  have h0_eq : ∫ s in Ioo 0 t, ⟪u 0, b s⟫ = ⟪u 0, F t⟫ := by
    have hcomm := (innerSL ℝ (u 0)).integral_comp_comm hb_t
    simpa only [innerSL_apply_apply] using hcomm
  have hpart1' : ∫ p, S.indicator K p ∂(μ.prod μ) = ∫ s in Ioo 0 t, ⟪F s, b s⟫ := hpart1
  have hpart2' : ∫ p, Sᶜ.indicator K p ∂(μ.prod μ) = ∫ s in Ioo 0 t, ⟪F s, b s⟫ := hpart2
  have hcomm0 : ⟪F t, u 0⟫ = ⟪u 0, F t⟫ := real_inner_comm _ _
  have huFt : u t = u 0 + F t := hu t ht
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, huFt,
    inner_add_left, inner_add_right, inner_add_right, hrew_rhs, h0_eq]
  linarith [hsum_ind, hprod_eq, hpart1', hpart2', hcomm0]

/-- Fubini-based integral product rule for functions on `[0, T]` given by indefinite integrals of
`L¹` derivatives: `(f g)(t) - (f g)(0) = ∫₀ᵗ (f' g + f g')`. -/
theorem integral_prod_rule_of_eq_integral {T : ℝ} {f f' g g' : ℝ → ℝ}
    (hf' : IntegrableOn f' (Icc 0 T) volume) (hg' : IntegrableOn g' (Icc 0 T) volume)
    (hf : ∀ t ∈ Icc 0 T, f t = f 0 + ∫ s in Ioo 0 t, f' s)
    (hg : ∀ t ∈ Icc 0 T, g t = g 0 + ∫ s in Ioo 0 t, g' s) :
    ∀ t ∈ Icc 0 T,
      f t * g t - f 0 * g 0 = ∫ s in Ioo 0 t, (f' s * g s + f s * g' s) := by
  have hc_f : ContinuousOn f (Icc 0 T) := continuousOn_of_eq_add_integral hf' hf
  have hc_g : ContinuousOn g (Icc 0 T) := continuousOn_of_eq_add_integral hg' hg
  have hpm : ∀ c : ℝ, (∀ t ∈ Icc 0 T, f t + c * g t = (f 0 + c * g 0) +
      ∫ s in Ioo 0 t, (f' s + c * g' s)) := fun c t ht ↦ by
    have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hcg : IntegrableOn (fun s ↦ c * g' s) (Ioo 0 t) volume :=
      (hg'.mono_set hsub).const_mul c
    rw [integral_add (hf'.mono_set hsub) hcg, integral_const_mul, hf t ht, hg t ht]
    ring
  intro t ht
  have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hplus := norm_sq_sub_eq_two_integral_inner (u := fun s ↦ f s + 1 * g s)
    (b := fun s ↦ f' s + 1 * g' s) (hf'.add (hg'.const_mul 1)) (hpm 1) t ht
  have hminus := norm_sq_sub_eq_two_integral_inner (u := fun s ↦ f s + (-1) * g s)
    (b := fun s ↦ f' s + (-1) * g' s) (hf'.add (hg'.const_mul (-1))) (hpm (-1)) t ht
  simp only [one_mul, neg_mul, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, starRingEnd_apply,
    star_trivial] at hplus hminus
  have hi1 : IntegrableOn (fun s ↦ (f' s + g' s) * (f s + g s)) (Ioo 0 t) volume :=
    ((integrableOn_continuousOn_mul (hc_f.add hc_g) (hf'.add hg')).mono_set hsub).congr_fun
      (fun s _ ↦ mul_comm _ _) measurableSet_Ioo
  have hi2 : IntegrableOn (fun s ↦ (f' s + -g' s) * (f s + -g s)) (Ioo 0 t) volume :=
    ((integrableOn_continuousOn_mul (hc_f.sub hc_g) (hf'.sub hg')).mono_set hsub).congr_fun
      (fun s _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioo
  have hcomb : (∫ s in Ioo 0 t, (f' s + g' s) * (f s + g s)) -
      ∫ s in Ioo 0 t, (f' s + -g' s) * (f s + -g s) =
      2 * ∫ s in Ioo 0 t, (f' s * g s + f s * g' s) := by
    rw [← integral_sub hi1 hi2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    ring
  linarith

/-- Square integral rule: `f t ^ 2 - f 0 ^ 2 = 2 ∫₀ᵗ f' f`. -/
theorem sq_sub_eq_two_integral_of_eq_integral {T : ℝ} {f f' : ℝ → ℝ}
    (hf' : IntegrableOn f' (Icc 0 T) volume)
    (hf : ∀ t ∈ Icc 0 T, f t = f 0 + ∫ s in Ioo 0 t, f' s) :
    ∀ t ∈ Icc 0 T, f t ^ 2 - f 0 ^ 2 = 2 * ∫ s in Ioo 0 t, f' s * f s := by
  intro t ht
  have h := norm_sq_sub_eq_two_integral_inner hf' hf t ht
  simpa only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, starRingEnd_apply,
    star_trivial] using h

/-- Power integral rule for functions given by indefinite integrals of `L¹` derivatives:
`r(t)^(n + 1) - r(0)^(n + 1) = (n + 1) ∫₀ᵗ r(s)^n r'(s) ds`. -/
theorem pow_sub_eq_mul_integral_of_eq_integral {T : ℝ} {r r' : ℝ → ℝ}
    (hr' : IntegrableOn r' (Icc 0 T) volume)
    (hr : ∀ t ∈ Icc 0 T, r t = r 0 + ∫ s in Ioo 0 t, r' s) (n : ℕ) :
    ∀ t ∈ Icc 0 T,
      r t ^ (n + 1) - r 0 ^ (n + 1) = ((n : ℝ) + 1) * ∫ s in Ioo 0 t, r s ^ n * r' s := by
  have hrc : ContinuousOn r (Icc 0 T) := continuousOn_of_eq_add_integral hr' hr
  induction n with
  | zero =>
    intro t ht
    simp only [Nat.cast_zero, zero_add, pow_one, pow_zero, one_mul]
    linarith [hr t ht]
  | succ m ihm =>
    let f : ℝ → ℝ := fun s ↦ r s ^ (m + 1)
    let f' : ℝ → ℝ := fun s ↦ ((m : ℝ) + 1) * (r s ^ m * r' s)
    have hf'_int : IntegrableOn f' (Icc 0 T) volume := by
      have hcont : ContinuousOn (fun s ↦ ((m : ℝ) + 1) * r s ^ m) (Icc 0 T) :=
        continuousOn_const.mul (hrc.pow m)
      have heq : f' = fun s ↦ (((m : ℝ) + 1) * r s ^ m) * r' s := by
        ext s; dsimp [f']; ring
      rw [heq]
      exact integrableOn_continuousOn_mul hcont hr'
    have hf_eq : ∀ t ∈ Icc 0 T, f t = f 0 + ∫ s in Ioo 0 t, f' s := fun t ht ↦ by
      have h := ihm t ht
      have heq : f' = fun s ↦ ((m : ℝ) + 1) * (r s ^ m * r' s) := rfl
      rw [heq, integral_const_mul]
      dsimp only [f]
      linarith
    intro t ht
    have hp := integral_prod_rule_of_eq_integral hf'_int hr' hf_eq hr t ht
    have hrew : (fun s ↦ f' s * r s + f s * r' s) =
        fun s ↦ (((m + 1 : ℕ) : ℝ) + 1) * (r s ^ (m + 1) * r' s) := by
      ext s; dsimp only [f, f']; push_cast; ring
    rw [hrew, integral_const_mul] at hp
    have hlhs : f t * r t - f 0 * r 0 = r t ^ (m + 1 + 1) - r 0 ^ (m + 1 + 1) := by
      dsimp only [f]; ring
    linarith

/-- Arbitrary-power finite sum-of-squares integral rule:
`(∑ i, u i t ^ 2)^(p + 1) - (∑ i, u i 0 ^ 2)^(p + 1) =`
`2 * (p + 1) ∫₀ᵗ (∑ i, u i s ^ 2)^p (∑ i, u i s * b i s) ds`. -/
theorem sum_sq_pow_sub_eq_integral {ι : Type*} [Fintype ι] {T : ℝ} {u b : ι → ℝ → ℝ}
    (hb : ∀ i, IntegrableOn (b i) (Icc 0 T) volume)
    (hu : ∀ i, ∀ t ∈ Icc 0 T, u i t = u i 0 + ∫ s in Ioo 0 t, b i s) (p : ℕ) :
    ∀ t ∈ Icc 0 T,
      (∑ i : ι, u i t ^ 2) ^ (p + 1) - (∑ i : ι, u i 0 ^ 2) ^ (p + 1) =
        2 * ((p : ℝ) + 1) *
          ∫ s in Ioo 0 t, (∑ i : ι, u i s ^ 2) ^ p * ∑ i : ι, u i s * b i s := by
  have hc : ∀ i, ContinuousOn (u i) (Icc 0 T) := fun i ↦
    continuousOn_of_eq_add_integral (hb i) (hu i)
  let r : ℝ → ℝ := fun s ↦ ∑ i : ι, u i s ^ 2
  let r' : ℝ → ℝ := fun s ↦ 2 * ∑ i : ι, u i s * b i s
  have hmul_int : ∀ i, IntegrableOn (fun s ↦ u i s * b i s) (Icc 0 T) volume := fun i ↦
    integrableOn_continuousOn_mul (hc i) (hb i)
  have hr'_int : IntegrableOn r' (Icc 0 T) volume :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hmul_int i).const_mul 2
  have hr_eq : ∀ t ∈ Icc 0 T, r t = r 0 + ∫ s in Ioo 0 t, r' s := fun t ht ↦ by
    have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hsq : ∀ i : ι, u i t ^ 2 - u i 0 ^ 2 = 2 * ∫ s in Ioo 0 t, b i s * u i s := fun i ↦
      sq_sub_eq_two_integral_of_eq_integral (hb i) (hu i) t ht
    have hr'_split : ∫ s in Ioo 0 t, r' s =
        2 * ∑ i : ι, ∫ s in Ioo 0 t, b i s * u i s := by
      have hcomm : r' = fun s ↦ 2 * ∑ i : ι, b i s * u i s := by
        ext s; dsimp [r']; simp_rw [mul_comm (u _ s) (b _ s)]
      rw [hcomm, integral_const_mul, integral_finsetSum]
      intro i _
      exact ((hmul_int i).mono_set hsub).congr_fun (fun s _ ↦ mul_comm _ _) measurableSet_Ioo
    have hsum_sq : r t - r 0 = 2 * ∑ i : ι, ∫ s in Ioo 0 t, b i s * u i s := by
      dsimp only [r]
      rw [← Finset.sum_sub_distrib]
      calc ∑ i : ι, (u i t ^ 2 - u i 0 ^ 2)
          = ∑ i : ι, 2 * ∫ s in Ioo 0 t, b i s * u i s :=
            Finset.sum_congr rfl fun i _ ↦ hsq i
        _ = 2 * ∑ i : ι, ∫ s in Ioo 0 t, b i s * u i s := by rw [← Finset.mul_sum]
    linarith
  intro t ht
  have hp := pow_sub_eq_mul_integral_of_eq_integral hr'_int hr_eq p t ht
  have hrew : (fun s ↦ r s ^ p * r' s) =
      fun s ↦ 2 * ((∑ i : ι, u i s ^ 2) ^ p * ∑ i : ι, u i s * b i s) := by
    ext s; dsimp only [r, r']; ring
  rw [hrew, integral_const_mul] at hp
  dsimp only [r] at hp
  linarith

/-- Arbitrary even-power norm identity in a real inner product space `H`:
`‖u(t)‖^(2(p + 1)) - ‖u(0)‖^(2(p + 1)) = 2(p + 1) ∫₀ᵗ ‖u(s)‖^(2p) ⟪u(s), b(s)⟫ ds`. -/
theorem norm_sq_pow_sub_eq_integral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ} {u b : ℝ → H}
    (hb : IntegrableOn b (Icc 0 T) volume)
    (hu : ∀ t ∈ Icc 0 T, u t = u 0 + ∫ s in Ioo 0 t, b s) (p : ℕ) :
    ∀ t ∈ Icc 0 T,
      ‖u t‖ ^ (2 * (p + 1)) - ‖u 0‖ ^ (2 * (p + 1)) =
        2 * ((p : ℝ) + 1) * ∫ s in Ioo 0 t, ‖u s‖ ^ (2 * p) * ⟪u s, b s⟫ := by
  have huc : ContinuousOn u (Icc 0 T) := continuousOn_of_eq_add_integral hb hu
  let r : ℝ → ℝ := fun s ↦ ‖u s‖ ^ 2
  let r' : ℝ → ℝ := fun s ↦ 2 * ⟪u s, b s⟫
  have hr'_int : IntegrableOn r' (Icc 0 T) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn huc
    have hint : IntegrableOn (fun s ↦ ⟪u s, b s⟫) (Icc 0 T) volume := by
      refine Integrable.mono' (hb.norm.const_mul M)
        ((huc.aestronglyMeasurable measurableSet_Icc).inner hb.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM s hs)
        (norm_nonneg _))
    exact hint.const_mul 2
  have hr_eq : ∀ t ∈ Icc 0 T, r t = r 0 + ∫ s in Ioo 0 t, r' s := fun t ht ↦ by
    have h2 := norm_sq_sub_eq_two_integral_inner hb hu t ht
    have heq : r' = fun s ↦ 2 * ⟪u s, b s⟫ := rfl
    rw [heq, integral_const_mul]
    dsimp only [r]
    linarith
  intro t ht
  have hp := pow_sub_eq_mul_integral_of_eq_integral hr'_int hr_eq p t ht
  have hpow : ∀ (k : ℕ) (s : ℝ), (‖u s‖ ^ 2) ^ k = ‖u s‖ ^ (2 * k) := fun k s ↦ by
    rw [← pow_mul]
  have hrew : (fun s ↦ r s ^ p * r' s) =
      fun s ↦ 2 * (‖u s‖ ^ (2 * p) * ⟪u s, b s⟫) := by
    ext s; dsimp only [r, r']; rw [hpow p s]; ring
  rw [hrew, integral_const_mul] at hp
  dsimp only [r] at hp
  rw [hpow (p + 1) t, hpow (p + 1) 0] at hp
  linarith

/-- Complex norm-squared integral rule: if `a(t) = a(0) + ∫₀ᵗ b(s) ds` in `ℂ`, then
`‖a(t)‖² - ‖a(0)‖² = 2 ∫₀ᵗ Re(b(s) * conj(a(s))) ds`. -/
theorem norm_sq_sub_eq_two_integral_complex {T : ℝ} {a b : ℝ → ℂ}
    (hb : IntegrableOn b (Icc 0 T) volume)
    (ha : ∀ t ∈ Icc 0 T, a t = a 0 + ∫ s in Ioo 0 t, b s) :
    ∀ t ∈ Icc 0 T,
      ‖a t‖ ^ 2 - ‖a 0‖ ^ 2 = 2 * ∫ s in Ioo 0 t, (b s * starRingEnd ℂ (a s)).re := by
  intro t ht
  have h := norm_sq_sub_eq_two_integral_inner hb ha t ht
  simp only [Complex.inner] at h
  exact h

/-- Weighted countable $\ell^2$ spectral energy identity and continuity on `[0, T]`: if every
mode `k : ι` in a real inner product space `H` obeys `a t k = a 0 k + ∫₀ᵗ b s k ds` with
`∑' k, W k * ‖b s k‖ * ‖a s k‖` integrable on `[0, T]`, then `t ↦ ∑' k, W k * ‖a t k‖²` is
continuous on `[0, T]` and equals its initial value plus
`2 ∫₀ᵗ ∑' k, W k * ⟪a s k, b s k⟫ ds`. -/
theorem weighted_tsum_norm_sq_sub_eq_inner {ι : Type*} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ} {W : ι → ℝ} (hW : ∀ k, 0 ≤ W k)
    {a b : ℝ → ι → H}
    (ha_sum : ∀ t ∈ Icc 0 T, Summable fun k ↦ W k * ‖a t k‖ ^ 2)
    (hb_int : ∀ k, IntegrableOn (fun s ↦ b s k) (Icc 0 T) volume)
    (ha_eq : ∀ k, ∀ t ∈ Icc 0 T, a t k = a 0 k + ∫ s in Ioo 0 t, b s k)
    (hdom_sum : ∀ᵐ s ∂volume.restrict (Icc 0 T), Summable fun k ↦ W k * ‖b s k‖ * ‖a s k‖)
    (hdom_int : IntegrableOn (fun s ↦ ∑' k, W k * ‖b s k‖ * ‖a s k‖) (Icc 0 T) volume)
    [Countable ι] :
    ContinuousOn (fun t ↦ ∑' k, W k * ‖a t k‖ ^ 2) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T,
      (∑' k, W k * ‖a t k‖ ^ 2) - (∑' k, W k * ‖a 0 k‖ ^ 2) =
        2 * ∫ s in Ioo 0 t, ∑' k, W k * ⟪a s k, b s k⟫ := by
  classical
  have hterm_le : ∀ s k, |W k * ⟪a s k, b s k⟫| ≤ W k * ‖b s k‖ * ‖a s k‖ := by
    intro s k
    rw [abs_mul, abs_of_nonneg (hW k), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hW k)
    calc |⟪a s k, b s k⟫|
        ≤ ‖a s k‖ * ‖b s k‖ := abs_real_inner_le_norm _ _
      _ = ‖b s k‖ * ‖a s k‖ := mul_comm _ _
  have hmode : ∀ k, ∀ t ∈ Icc 0 T,
      W k * ‖a t k‖ ^ 2 - W k * ‖a 0 k‖ ^ 2 =
        2 * ∫ s in Ioo 0 t, W k * ⟪a s k, b s k⟫ := fun k t ht ↦ by
    have h := norm_sq_sub_eq_two_integral_inner (hb_int k) (ha_eq k) t ht
    rw [integral_const_mul]
    linarith [congrArg (W k * ·) h]
  have hF_meas : ∀ N : ℕ, AEStronglyMeasurable
      (fun s ↦ ∑ k ∈ countableBox N, W k * ⟪a s k, b s k⟫)
      (volume.restrict (Icc 0 T)) := fun N ↦ by
    refine Finset.aestronglyMeasurable_fun_sum (countableBox N) fun k _ ↦ ?_
    have ha_cont : ContinuousOn (fun s ↦ a s k) (Icc 0 T) :=
      continuousOn_of_eq_add_integral (hb_int k) (ha_eq k)
    exact ((ha_cont.aestronglyMeasurable measurableSet_Icc).inner
      (hb_int k).aestronglyMeasurable).const_mul (W k)
  have htsum_int : IntegrableOn
      (fun s ↦ ∑' k, W k * ⟪a s k, b s k⟫) (Icc 0 T) volume := by
    have hlim : ∀ᵐ s ∂volume.restrict (Icc 0 T),
        Tendsto (fun N : ℕ ↦ ∑ k ∈ countableBox N, W k * ⟪a s k, b s k⟫)
          atTop (𝓝 (∑' k, W k * ⟪a s k, b s k⟫)) := by
      filter_upwards [hdom_sum] with s hs
      have hsumm : Summable fun k ↦ W k * ⟪a s k, b s k⟫ :=
        Summable.of_norm_bounded hs fun k ↦ by simpa [Real.norm_eq_abs] using hterm_le s k
      exact tendsto_sum_countableBox hsumm
    have hmeas : AEStronglyMeasurable (fun s ↦ ∑' k, W k * ⟪a s k, b s k⟫)
        (volume.restrict (Icc 0 T)) :=
      aestronglyMeasurable_of_tendsto_ae atTop hF_meas hlim
    refine Integrable.mono' hdom_int hmeas ?_
    filter_upwards [hdom_sum] with s hs
    have hsumm : Summable fun k ↦ W k * ⟪a s k, b s k⟫ :=
      Summable.of_norm_bounded hs fun k ↦ by simpa [Real.norm_eq_abs] using hterm_le s k
    calc ‖∑' k, W k * ⟪a s k, b s k⟫‖
        ≤ ∑' k, ‖W k * ⟪a s k, b s k⟫‖ := norm_tsum_le_tsum_norm hsumm.norm
      _ ≤ ∑' k, W k * ‖b s k‖ * ‖a s k‖ :=
          Summable.tsum_le_tsum (fun k ↦ by simpa [Real.norm_eq_abs] using hterm_le s k)
            hsumm.norm hs
  have heq : ∀ t ∈ Icc 0 T,
      (∑' k, W k * ‖a t k‖ ^ 2) - (∑' k, W k * ‖a 0 k‖ ^ 2) =
        2 * ∫ s in Ioo 0 t, ∑' k, W k * ⟪a s k, b s k⟫ := by
    intro t ht
    have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hlim_lhs : Tendsto (fun N : ℕ ↦
        (∑ k ∈ countableBox N, W k * ‖a t k‖ ^ 2) - ∑ k ∈ countableBox N, W k * ‖a 0 k‖ ^ 2)
        atTop (𝓝 ((∑' k, W k * ‖a t k‖ ^ 2) - ∑' k, W k * ‖a 0 k‖ ^ 2)) :=
      (tendsto_sum_countableBox (ha_sum t ht)).sub
        (tendsto_sum_countableBox (ha_sum 0 ⟨le_rfl, ht.1.trans ht.2⟩))
    have hlim_rhs : Tendsto (fun N : ℕ ↦
        2 * ∫ s in Ioo 0 t, ∑ k ∈ countableBox N, W k * ⟪a s k, b s k⟫)
        atTop (𝓝 (2 * ∫ s in Ioo 0 t, ∑' k, W k * ⟪a s k, b s k⟫)) := by
      refine Tendsto.const_mul 2 ?_
      refine tendsto_integral_of_dominated_convergence
        (fun s ↦ ∑' k, W k * ‖b s k‖ * ‖a s k‖)
        (fun N ↦ (hF_meas N).mono_measure (Measure.restrict_mono hsub le_rfl))
        (hdom_int.mono_set hsub) ?_ ?_
      · intro N
        filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hdom_sum] with s hs
        calc ‖∑ k ∈ countableBox N, W k * ⟪a s k, b s k⟫‖
            ≤ ∑ k ∈ countableBox N, ‖W k * ⟪a s k, b s k⟫‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ countableBox N, W k * ‖b s k‖ * ‖a s k‖ :=
              Finset.sum_le_sum fun k _ ↦ by simpa [Real.norm_eq_abs] using hterm_le s k
          _ ≤ ∑' k, W k * ‖b s k‖ * ‖a s k‖ :=
              hs.sum_le_tsum _ fun k _ ↦
                mul_nonneg (mul_nonneg (hW k) (norm_nonneg _)) (norm_nonneg _)
      · filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hdom_sum] with s hs
        have hsumm : Summable fun k ↦ W k * ⟪a s k, b s k⟫ :=
          Summable.of_norm_bounded hs fun k ↦ by simpa [Real.norm_eq_abs] using hterm_le s k
        exact tendsto_sum_countableBox hsumm
    have hmatch : ∀ N : ℕ,
        (∑ k ∈ countableBox N, W k * ‖a t k‖ ^ 2) - (∑ k ∈ countableBox N, W k * ‖a 0 k‖ ^ 2) =
          2 * ∫ s in Ioo 0 t, ∑ k ∈ countableBox N, W k * ⟪a s k, b s k⟫ := by
      intro N
      rw [← Finset.sum_sub_distrib, integral_finsetSum]
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ hmode k t ht
      · intro k _
        have ha_cont : ContinuousOn (fun s ↦ a s k) (Icc 0 T) :=
          continuousOn_of_eq_add_integral (hb_int k) (ha_eq k)
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ha_cont
        refine Integrable.mono' (((hb_int k).mono_set hsub).norm.const_mul (W k * M)) ?_ ?_
        · exact (((ha_cont.mono hsub).aestronglyMeasurable measurableSet_Ioo).inner
            ((hb_int k).mono_set hsub).aestronglyMeasurable).const_mul (W k)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [Real.norm_eq_abs]
          calc |W k * ⟪a s k, b s k⟫|
              ≤ W k * ‖b s k‖ * ‖a s k‖ := hterm_le s k
            _ ≤ W k * M * ‖b s k‖ := by
                have h1 := mul_nonneg (hW k) (norm_nonneg (b s k))
                have h2 := mul_le_mul_of_nonneg_left (hM s (hsub hs)) h1
                linarith
    exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun N ↦ (hmatch N).symm)
  refine ⟨continuousOn_of_eq_add_integral (htsum_int.const_mul 2) fun t ht ↦ ?_, heq⟩
  rw [integral_const_mul]; linarith [heq t ht]

/-- Weighted countable $\ell^2$ spectral energy identity and continuity on `[0, T]` for complex
modes: if every mode `k : ι` obeys `a t k = a 0 k + ∫₀ᵗ b s k ds` with
`∑' k, W k * ‖b s k‖ * ‖a s k‖` integrable on `[0, T]`, then `t ↦ ∑' k, W k * ‖a t k‖²` is
continuous on `[0, T]` and equals its initial value plus
`2 ∫₀ᵗ ∑' k, W k * Re(b s k * conj(a s k)) ds`. -/
theorem weighted_tsum_norm_sq_sub_eq {ι : Type*} {T : ℝ} {W : ι → ℝ}
    (hW : ∀ k, 0 ≤ W k) {a b : ℝ → ι → ℂ}
    (ha_sum : ∀ t ∈ Icc 0 T, Summable fun k ↦ W k * ‖a t k‖ ^ 2)
    (hb_int : ∀ k, IntegrableOn (fun s ↦ b s k) (Icc 0 T) volume)
    (ha_eq : ∀ k, ∀ t ∈ Icc 0 T, a t k = a 0 k + ∫ s in Ioo 0 t, b s k)
    (hdom_sum : ∀ᵐ s ∂volume.restrict (Icc 0 T), Summable fun k ↦ W k * ‖b s k‖ * ‖a s k‖)
    (hdom_int : IntegrableOn (fun s ↦ ∑' k, W k * ‖b s k‖ * ‖a s k‖) (Icc 0 T) volume)
    [Countable ι] :
    ContinuousOn (fun t ↦ ∑' k, W k * ‖a t k‖ ^ 2) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T,
      (∑' k, W k * ‖a t k‖ ^ 2) - (∑' k, W k * ‖a 0 k‖ ^ 2) =
        2 * ∫ s in Ioo 0 t, ∑' k, W k * (b s k * starRingEnd ℂ (a s k)).re := by
  have h := weighted_tsum_norm_sq_sub_eq_inner hW ha_sum hb_int ha_eq hdom_sum hdom_int
  simp only [Complex.inner] at h
  exact h

/-- Extracting the modewise integral equation for `perFourierCoeff` from
`HasScalarWeakTimeDerivOn`. -/
theorem perFourierCoeff_sub_eq_integral_of_hasScalarWeakTimeDerivOn {L₁ L₂ h T : ℝ}
    (hT : 0 ≤ T)
    {u dtU : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hwt : HasScalarWeakTimeDerivOn (periodicBox L₁ L₂ h) T u dtU)
    (hu_lp : ∀ t ∈ Icc 0 T, MemLp (u t) 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hdt_lp : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      MemLp (dtU s) 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (k : Mode3) :
    IntegrableOn (fun s ↦ perFourierCoeff L₁ L₂ h (dtU s) k) (Icc 0 T) volume ∧
    ∀ t ∈ Icc 0 T,
      perFourierCoeff L₁ L₂ h (u t) k =
        perFourierCoeff L₁ L₂ h (u 0) k +
          ∫ s in Ioo 0 t, perFourierCoeff L₁ L₂ h (dtU s) k := by
  have hfin : IsFiniteMeasure (volume.restrict (periodicBox L₁ L₂ h)) :=
    ⟨by simpa using volume_periodicBox_lt_top L₁ L₂ h⟩
  let V : ℝ := boxVolume L₁ L₂ h
  let φRe : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (perMode L₁ L₂ h (-k) x).re
  let φIm : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (perMode L₁ L₂ h (-k) x).im
  have hφRe_lp : MemLp φRe 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    MemLp.of_bound
      ((Complex.continuous_re.comp (contDiff_perMode (-k)).continuous).aestronglyMeasurable) 1
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (norm_perMode (-k) x).le)
  have hφIm_lp : MemLp φIm 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    MemLp.of_bound
      ((Complex.continuous_im.comp (contDiff_perMode (-k)).continuous).aestronglyMeasurable) 1
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_im_le_norm _).trans (norm_perMode (-k) x).le)
  have hcoeff_re : ∀ {f : EuclideanSpace ℝ (Fin 3) → ℝ},
      MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h)) →
      (perFourierCoeff L₁ L₂ h f k).re =
        V⁻¹ * ∫ x in periodicBox L₁ L₂ h, f x * φRe x := fun hf ↦ by
    rw [perFourierCoeff_def, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    have hcomm := ContinuousLinearMap.integral_comp_comm Complex.reCLM
      (integrableOn_ofReal_mul_perMode hf (-k))
    simp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [φRe, Complex.mul_re]
  have hcoeff_im : ∀ {f : EuclideanSpace ℝ (Fin 3) → ℝ},
      MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h)) →
      (perFourierCoeff L₁ L₂ h f k).im =
        V⁻¹ * ∫ x in periodicBox L₁ L₂ h, f x * φIm x := fun hf ↦ by
    rw [perFourierCoeff_def, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
    have hcomm := ContinuousLinearMap.integral_comp_comm Complex.imCLM
      (integrableOn_ofReal_mul_perMode hf (-k))
    simp only [Complex.imCLM_apply] at hcomm
    rw [← hcomm]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [φIm, Complex.mul_im]
  have hTmem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hre_int : IntegrableOn (fun s ↦ ∫ x in periodicBox L₁ L₂ h, dtU s x * φRe x)
      (Icc 0 T) volume := (hwt T hTmem φRe hφRe_lp).1
  have him_int : IntegrableOn (fun s ↦ ∫ x in periodicBox L₁ L₂ h, dtU s x * φIm x)
      (Icc 0 T) volume := (hwt T hTmem φIm hφIm_lp).1
  have hdt_int : IntegrableOn (fun s ↦ perFourierCoeff L₁ L₂ h (dtU s) k) (Icc 0 T) volume := by
    have hcomb : IntegrableOn (fun s ↦
        ((V⁻¹ * ∫ x in periodicBox L₁ L₂ h, dtU s x * φRe x : ℝ) : ℂ) +
        Complex.I * ((V⁻¹ * ∫ x in periodicBox L₁ L₂ h, dtU s x * φIm x : ℝ) : ℂ))
        (Icc 0 T) volume :=
      (Complex.ofRealCLM.integrable_comp (hre_int.const_mul V⁻¹)).add
        ((Complex.ofRealCLM.integrable_comp (him_int.const_mul V⁻¹)).const_mul Complex.I)
    refine hcomb.congr ?_
    filter_upwards [hdt_lp] with s hs
    apply Complex.ext
    · simp [hcoeff_re hs]
    · simp [hcoeff_im hs]
  refine ⟨hdt_int, fun t ht ↦ ?_⟩
  have hsub_t : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hdt_t : IntegrableOn (fun s ↦ perFourierCoeff L₁ L₂ h (dtU s) k) (Ioo 0 t) volume :=
    hdt_int.mono_set hsub_t
  have h0mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hdiff_lp : MemLp (u t - u 0) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (hu_lp t ht).sub (hu_lp 0 h0mem)
  have hdiff_coeff : perFourierCoeff L₁ L₂ h (u t - u 0) k =
      perFourierCoeff L₁ L₂ h (u t) k - perFourierCoeff L₁ L₂ h (u 0) k :=
    perFourierCoeff_sub (hu_lp t ht) (hu_lp 0 h0mem) k
  have hre_eq : (perFourierCoeff L₁ L₂ h (u t) k).re =
      (perFourierCoeff L₁ L₂ h (u 0) k).re +
        (∫ s in Ioo 0 t, perFourierCoeff L₁ L₂ h (dtU s) k).re := by
    have hcomm := ContinuousLinearMap.integral_comp_comm Complex.reCLM hdt_t
    simp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm]
    have hae : (fun s ↦ (perFourierCoeff L₁ L₂ h (dtU s) k).re) =ᵐ[volume.restrict (Ioo 0 t)]
        fun s ↦ V⁻¹ * ∫ x in periodicBox L₁ L₂ h, dtU s x * φRe x := by
      filter_upwards [ae_mono (Measure.restrict_mono hsub_t le_rfl) hdt_lp] with s hs
      exact hcoeff_re hs
    rw [integral_congr_ae hae, integral_const_mul, ← integral_Icc_eq_integral_Ioo,
      ← (hwt t ht φRe hφRe_lp).2]
    have hsub_re := congrArg Complex.re hdiff_coeff
    rw [Complex.sub_re, hcoeff_re hdiff_lp] at hsub_re
    simp only [Pi.sub_apply] at hsub_re
    linarith
  have him_eq : (perFourierCoeff L₁ L₂ h (u t) k).im =
      (perFourierCoeff L₁ L₂ h (u 0) k).im +
        (∫ s in Ioo 0 t, perFourierCoeff L₁ L₂ h (dtU s) k).im := by
    have hcomm := ContinuousLinearMap.integral_comp_comm Complex.imCLM hdt_t
    simp only [Complex.imCLM_apply] at hcomm
    rw [← hcomm]
    have hae : (fun s ↦ (perFourierCoeff L₁ L₂ h (dtU s) k).im) =ᵐ[volume.restrict (Ioo 0 t)]
        fun s ↦ V⁻¹ * ∫ x in periodicBox L₁ L₂ h, dtU s x * φIm x := by
      filter_upwards [ae_mono (Measure.restrict_mono hsub_t le_rfl) hdt_lp] with s hs
      exact hcoeff_im hs
    rw [integral_congr_ae hae, integral_const_mul, ← integral_Icc_eq_integral_Ioo,
      ← (hwt t ht φIm hφIm_lp).2]
    have hsub_im := congrArg Complex.im hdiff_coeff
    rw [Complex.sub_im, hcoeff_im hdiff_lp] at hsub_im
    simp only [Pi.sub_apply] at hsub_im
    linarith
  exact Complex.ext (by simpa [Complex.add_re] using hre_eq)
    (by simpa [Complex.add_im] using him_eq)

/-- Each scalar component of a horizontal weak time derivative satisfies
`HasScalarWeakTimeDerivOn`. -/
theorem hasScalarWeakTimeDerivOn_comp_of_hasHorizWeakTimeDerivOn
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {T : ℝ}
    {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hwt : HasHorizWeakTimeDerivOn Ω T uh dtUh) (i : Fin 2) :
    HasScalarWeakTimeDerivOn Ω T (fun t x ↦ uh t x i) (fun t x ↦ dtUh t x i) := by
  intro t ht φ hφ
  let ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 (Pi.single i (φ x))
  have hψ_lp : ∀ j : Fin 2, MemLp (fun x ↦ ψ x j) 2 (volume.restrict Ω) := fun j ↦ by
    by_cases hji : j = i
    · subst hji
      simpa [ψ, Pi.single_apply] using hφ
    · have hzero : (fun x ↦ ψ x j) = 0 := by
        ext x; simp [ψ, hji]
      rw [hzero]
      exact MemLp.zero
  have hinner : ∀ (v : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 3)),
      ⟪v, ψ x⟫ = v i * φ x := fun v x ↦ by
    rw [PiLp.inner_apply]
    simp [ψ, Pi.single_apply, mul_comm]
  obtain ⟨hint, heq⟩ := hwt t ht ψ hψ_lp
  have h1 : (fun s ↦ ∫ x in Ω, dtUh s x i * φ x) = fun s ↦ ∫ x in Ω, ⟪dtUh s x, ψ x⟫ := by
    ext s; exact integral_congr_ae (ae_of_all _ fun x ↦ (hinner (dtUh s x) x).symm)
  have h2 : (∫ x in Ω, (uh t x i - uh 0 x i) * φ x) = ∫ x in Ω, ⟪uh t x - uh 0 x, ψ x⟫ :=
    integral_congr_ae (ae_of_all _ fun x ↦ by simpa using (hinner (uh t x - uh 0 x) x).symm)
  rw [h1, h2]
  exact ⟨hint, heq⟩

/-- Extracting the modewise integral equation for each component of `uh` from
`HasHorizWeakTimeDerivOn`. -/
theorem perFourierCoeff_sub_eq_integral_of_hasHorizWeakTimeDerivOn {L₁ L₂ h T : ℝ}
    (hT : 0 ≤ T)
    {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hwt : HasHorizWeakTimeDerivOn (periodicBox L₁ L₂ h) T uh dtUh)
    (hu_lp : ∀ t ∈ Icc 0 T, ∀ i : Fin 2,
      MemLp (fun x ↦ uh t x i) 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hdt_lp : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ i : Fin 2,
      MemLp (fun x ↦ dtUh s x i) 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (i : Fin 2) (k : Mode3) :
    IntegrableOn (fun s ↦ perFourierCoeff L₁ L₂ h (fun x ↦ dtUh s x i) k) (Icc 0 T) volume ∧
    ∀ t ∈ Icc 0 T,
      perFourierCoeff L₁ L₂ h (fun x ↦ uh t x i) k =
        perFourierCoeff L₁ L₂ h (fun x ↦ uh 0 x i) k +
          ∫ s in Ioo 0 t, perFourierCoeff L₁ L₂ h (fun x ↦ dtUh s x i) k :=
  perFourierCoeff_sub_eq_integral_of_hasScalarWeakTimeDerivOn hT
    (hasScalarWeakTimeDerivOn_comp_of_hasHorizWeakTimeDerivOn hwt i)
    (fun t ht ↦ hu_lp t ht i)
    (hdt_lp.mono fun _ hs ↦ hs i) k

/-- Constructing `HasHorizWeakTimeDerivOn` from componentwise `HasScalarWeakTimeDerivOn`. -/
theorem hasHorizWeakTimeDerivOn_of_components {Ω : Set (EuclideanSpace ℝ (Fin 3))} {T : ℝ}
    {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hu_lp : ∀ t ∈ Icc 0 T, ∀ i : Fin 2, MemLp (fun x ↦ uh t x i) 2 (volume.restrict Ω))
    (hdt_lp : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ i : Fin 2,
      MemLp (fun x ↦ dtUh s x i) 2 (volume.restrict Ω))
    (hcomp : ∀ i : Fin 2,
      HasScalarWeakTimeDerivOn Ω T (fun t x ↦ uh t x i) (fun t x ↦ dtUh t x i)) :
    HasHorizWeakTimeDerivOn Ω T uh dtUh := by
  intro t ht φ hφ
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have h0mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  obtain ⟨hint0, heq0⟩ := hcomp 0 t ht (fun x ↦ φ x 0) (hφ 0)
  obtain ⟨hint1, heq1⟩ := hcomp 1 t ht (fun x ↦ φ x 1) (hφ 1)
  have hinner_split : ∀ (v w : EuclideanSpace ℝ (Fin 2)), ⟪v, w⟫ = v 0 * w 0 + v 1 * w 1 := by
    intro v w
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  have hdt_split : (fun s ↦ ∫ x in Ω, ⟪dtUh s x, φ x⟫) =ᵐ[volume.restrict (Icc 0 t)]
      fun s ↦ (∫ x in Ω, dtUh s x 0 * φ x 0) + (∫ x in Ω, dtUh s x 1 * φ x 1) := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hdt_lp] with s hs
    simp_rw [hinner_split]
    exact integral_add ((hs 0).integrable_mul (hφ 0)) ((hs 1).integrable_mul (hφ 1))
  have hint : IntegrableOn (fun s ↦ ∫ x in Ω, ⟪dtUh s x, φ x⟫) (Icc 0 t) volume :=
    (hint0.add hint1).congr hdt_split.symm
  refine ⟨hint, ?_⟩
  have hlhs : ∫ x in Ω, ⟪uh t x - uh 0 x, φ x⟫ =
      (∫ x in Ω, (uh t x 0 - uh 0 x 0) * φ x 0) +
        (∫ x in Ω, (uh t x 1 - uh 0 x 1) * φ x 1) := by
    have hpt : (fun x ↦ ⟪uh t x - uh 0 x, φ x⟫) =
        fun x ↦ (uh t x 0 - uh 0 x 0) * φ x 0 + (uh t x 1 - uh 0 x 1) * φ x 1 := by
      ext x; simpa using hinner_split (uh t x - uh 0 x) (φ x)
    rw [hpt]
    exact integral_add (((hu_lp t ht 0).sub (hu_lp 0 h0mem 0)).integrable_mul (hφ 0))
      (((hu_lp t ht 1).sub (hu_lp 0 h0mem 1)).integrable_mul (hφ 1))
  rw [hlhs, heq0, heq1, ← integral_add hint0 hint1, integral_congr_ae hdt_split.symm]

/-- Constructing `HasScalarWeakTimeDerivOn` from modewise integral equations and `L²(0, T; L²)`
integrability of `dtU` via Parseval and dominated convergence. -/
theorem hasScalarWeakTimeDerivOn_of_modal_integral {L₁ L₂ h T : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hT : 0 ≤ T)
    {u dtU : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu_lp : ∀ t ∈ Icc 0 T, MemLp (u t) 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hdt_lp : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      MemLp (dtU s) 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hdt_l2_int : IntegrableOn
      (fun s ↦ ∑' k : Mode3, ‖perFourierCoeff L₁ L₂ h (dtU s) k‖ ^ 2) (Icc 0 T) volume)
    (hdt_mode_int : ∀ k : Mode3,
      IntegrableOn (fun s ↦ perFourierCoeff L₁ L₂ h (dtU s) k) (Icc 0 T) volume)
    (hmodal : ∀ k : Mode3, ∀ t ∈ Icc 0 T,
      perFourierCoeff L₁ L₂ h (u t) k =
        perFourierCoeff L₁ L₂ h (u 0) k +
          ∫ s in Ioo 0 t, perFourierCoeff L₁ L₂ h (dtU s) k) :
    HasScalarWeakTimeDerivOn (periodicBox L₁ L₂ h) T u dtU := by
  intro t ht φ hφ
  let V : ℝ := boxVolume L₁ L₂ h
  have hV_pos : 0 < V := boxVolume_pos hL₁ hL₂ hh
  let c : Mode3 → ℂ := perFourierCoeff L₁ L₂ h φ
  let b : ℝ → Mode3 → ℂ := fun s k ↦ perFourierCoeff L₁ L₂ h (dtU s) k
  have hc_sum : Summable fun k ↦ ‖c k‖ ^ 2 := (hasSum_sq_perFourierCoeff hL₁ hL₂ hh hφ).summable
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hsub_oo : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans hsub
  have h0mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hterm_le : ∀ s k, |(starRingEnd ℂ (b s k) * c k).re| ≤ (‖b s k‖ ^ 2 + ‖c k‖ ^ 2) / 2 := by
    intro s k
    have h1 : |(starRingEnd ℂ (b s k) * c k).re| ≤ ‖b s k‖ * ‖c k‖ := by
      calc |(starRingEnd ℂ (b s k) * c k).re|
          ≤ ‖starRingEnd ℂ (b s k) * c k‖ := Complex.abs_re_le_norm _
        _ = ‖b s k‖ * ‖c k‖ := by rw [norm_mul, RCLike.norm_conj]
    have h2 : 0 ≤ (‖b s k‖ - ‖c k‖) ^ 2 := sq_nonneg _
    nlinarith
  let F : ℕ → ℝ → ℝ := fun N s ↦ V * ∑ k ∈ modeBox N, (starRingEnd ℂ (b s k) * c k).re
  let bound : ℝ → ℝ := fun s ↦ V * (((∑' k, ‖b s k‖ ^ 2) + ∑' k, ‖c k‖ ^ 2) / 2)
  have hF_meas : ∀ N : ℕ, AEStronglyMeasurable (F N) (volume.restrict (Icc 0 t)) := fun N ↦ by
    refine (Finset.aestronglyMeasurable_fun_sum (modeBox N) fun k _ ↦ ?_).const_mul V
    have hbk := ((hdt_mode_int k).mono_set hsub).aestronglyMeasurable
    exact Complex.reCLM.continuous.comp_aestronglyMeasurable
      ((Complex.conjCLE.continuous.comp_aestronglyMeasurable hbk).mul_const (c k))
  have hbound_int : IntegrableOn bound (Icc 0 t) volume :=
    (((hdt_l2_int.mono_set hsub).add (integrableOn_const (hs := measure_Icc_lt_top.ne))).div_const
      2).const_mul V
  have hF_le : ∀ N, ∀ᵐ s ∂volume.restrict (Icc 0 t), ‖F N s‖ ≤ bound s := fun N ↦ by
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hdt_lp] with s hs
    have hbs : Summable fun k ↦ ‖b s k‖ ^ 2 := (hasSum_sq_perFourierCoeff hL₁ hL₂ hh hs).summable
    have hsum_add : Summable fun k ↦ (‖b s k‖ ^ 2 + ‖c k‖ ^ 2) / 2 :=
      (hbs.add hc_sum).div_const 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hV_pos]
    refine mul_le_mul_of_nonneg_left ?_ hV_pos.le
    calc |∑ k ∈ modeBox N, (starRingEnd ℂ (b s k) * c k).re|
        ≤ ∑ k ∈ modeBox N, |(starRingEnd ℂ (b s k) * c k).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ modeBox N, (‖b s k‖ ^ 2 + ‖c k‖ ^ 2) / 2 :=
          Finset.sum_le_sum fun k _ ↦ hterm_le s k
      _ ≤ ∑' k, (‖b s k‖ ^ 2 + ‖c k‖ ^ 2) / 2 :=
          hsum_add.sum_le_tsum (modeBox N) fun k _ ↦ by positivity
      _ = ((∑' k, ‖b s k‖ ^ 2) + ∑' k, ‖c k‖ ^ 2) / 2 := by
          rw [tsum_div_const, hbs.tsum_add hc_sum]
  have hF_lim : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      Tendsto (fun N ↦ F N s) atTop (𝓝 (∫ x in periodicBox L₁ L₂ h, dtU s x * φ x)) := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hdt_lp] with s hs
    rw [setIntegral_mul_eq_tsum_perFourierCoeff hL₁ hL₂ hh hs hφ]
    have hsumm : Summable fun k ↦ (starRingEnd ℂ (b s k) * c k).re :=
      (hasSum_re_prod_perFourierCoeff hL₁ hL₂ hh hs hφ).summable
    exact (tendsto_sum_modeBox hsumm).const_mul V
  have hlim_meas : AEStronglyMeasurable (fun s ↦ ∫ x in periodicBox L₁ L₂ h, dtU s x * φ x)
      (volume.restrict (Icc 0 t)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hF_meas hF_lim
  have hint_g : IntegrableOn (fun s ↦ ∫ x in periodicBox L₁ L₂ h, dtU s x * φ x)
      (Icc 0 t) volume := by
    refine hbound_int.mono' hlim_meas ?_
    filter_upwards [hF_lim, ae_all_iff.mpr hF_le] with s hs_lim hs_le
    exact le_of_tendsto hs_lim.norm (Eventually.of_forall hs_le)
  have hdom := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_le hF_lim
  have hF_int_eq : ∀ N : ℕ,
      ∫ s in Icc 0 t, F N s =
        V * ∑ k ∈ modeBox N,
          (starRingEnd ℂ (perFourierCoeff L₁ L₂ h (u t - u 0) k) * c k).re := fun N ↦ by
    dsimp only [F]
    rw [integral_const_mul, integral_Icc_eq_integral_Ioo, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
        ((ContinuousLinearMap.mul ℝ ℂ).flip (c k) |>.comp Complex.conjCLE.toContinuousLinearMap)
      have hcomm := ContinuousLinearMap.integral_comp_comm L ((hdt_mode_int k).mono_set hsub_oo)
      have hL_apply : ∀ z : ℂ, L z = (starRingEnd ℂ z * c k).re := fun z ↦ rfl
      simp_rw [hL_apply] at hcomm
      rw [hcomm]
      have hdiff : perFourierCoeff L₁ L₂ h (u t - u 0) k = ∫ s in Ioo 0 t, b s k := by
        rw [perFourierCoeff_sub (hu_lp t ht) (hu_lp 0 h0mem) k, hmodal k t ht]
        ring
      rw [hdiff]
    · intro k _
      let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
        ((ContinuousLinearMap.mul ℝ ℂ).flip (c k) |>.comp Complex.conjCLE.toContinuousLinearMap)
      exact L.integrable_comp ((hdt_mode_int k).mono_set hsub_oo)
  have hlhs_lim : Tendsto (fun N ↦ ∫ s in Icc 0 t, F N s) atTop
      (𝓝 (∫ x in periodicBox L₁ L₂ h, (u t x - u 0 x) * φ x)) := by
    have hdiff_lp : MemLp (u t - u 0) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
      (hu_lp t ht).sub (hu_lp 0 h0mem)
    rw [show (fun x ↦ (u t x - u 0 x) * φ x) = fun x ↦ (u t - u 0) x * φ x from rfl,
      setIntegral_mul_eq_tsum_perFourierCoeff hL₁ hL₂ hh hdiff_lp hφ]
    simp_rw [hF_int_eq]
    exact (tendsto_sum_modeBox
      (hasSum_re_prod_perFourierCoeff hL₁ hL₂ hh hdiff_lp hφ).summable).const_mul V
  exact ⟨hint_g, tendsto_nhds_unique hlhs_lim hdom⟩

/-- Constructing `HasHorizWeakTimeDerivOn` from componentwise modal integral equations. -/
theorem hasHorizWeakTimeDerivOn_of_modal_integral {L₁ L₂ h T : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hT : 0 ≤ T)
    {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hu_lp : ∀ t ∈ Icc 0 T, ∀ i : Fin 2,
      MemLp (fun x ↦ uh t x i) 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hdt_lp : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ i : Fin 2,
      MemLp (fun x ↦ dtUh s x i) 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hdt_l2_int : ∀ i : Fin 2, IntegrableOn
      (fun s ↦ ∑' k : Mode3, ‖perFourierCoeff L₁ L₂ h (fun x ↦ dtUh s x i) k‖ ^ 2)
      (Icc 0 T) volume)
    (hdt_mode_int : ∀ (i : Fin 2) (k : Mode3),
      IntegrableOn (fun s ↦ perFourierCoeff L₁ L₂ h (fun x ↦ dtUh s x i) k) (Icc 0 T) volume)
    (hmodal : ∀ (i : Fin 2) (k : Mode3), ∀ t ∈ Icc 0 T,
      perFourierCoeff L₁ L₂ h (fun x ↦ uh t x i) k =
        perFourierCoeff L₁ L₂ h (fun x ↦ uh 0 x i) k +
          ∫ s in Ioo 0 t, perFourierCoeff L₁ L₂ h (fun x ↦ dtUh s x i) k) :
    HasHorizWeakTimeDerivOn (periodicBox L₁ L₂ h) T uh dtUh :=
  hasHorizWeakTimeDerivOn_of_components hu_lp hdt_lp fun i ↦
    hasScalarWeakTimeDerivOn_of_modal_integral hL₁ hL₂ hh hT
      (fun t ht ↦ hu_lp t ht i) (hdt_lp.mono fun _ hs ↦ hs i)
      (hdt_l2_int i) (hdt_mode_int i) (hmodal i)

/-- Chaining a scalar weak time derivative across fixed-step intervals `[n δ, (n + 1) δ]` yields
`HasScalarWeakTimeDerivGlobal`. -/
theorem hasScalarWeakTimeDerivGlobal_of_step {Ω : Set (EuclideanSpace ℝ (Fin 3))} {δ : ℝ}
    (hδ : 0 < δ) {u dtU : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu_lp : ∀ t, 0 ≤ t → MemLp (u t) 2 (volume.restrict Ω))
    (hstep : ∀ (n : ℕ) (t : ℝ), t ∈ Icc ((n : ℝ) * δ) (((n : ℝ) + 1) * δ) →
      ∀ φ : EuclideanSpace ℝ (Fin 3) → ℝ, MemLp φ 2 (volume.restrict Ω) →
        IntegrableOn (fun s ↦ ∫ x in Ω, dtU s x * φ x) (Icc ((n : ℝ) * δ) t) volume ∧
        (∫ x in Ω, (u t x - u ((n : ℝ) * δ) x) * φ x) =
          ∫ s in Icc ((n : ℝ) * δ) t, ∫ x in Ω, dtU s x * φ x) :
    HasScalarWeakTimeDerivGlobal Ω u dtU := by
  intro t ht φ hφ
  have hgrid : ∀ n : ℕ,
      IntegrableOn (fun s ↦ ∫ x in Ω, dtU s x * φ x) (Icc 0 ((n : ℝ) * δ)) volume ∧
      (∫ x in Ω, (u ((n : ℝ) * δ) x - u 0 x) * φ x) =
        ∫ s in Icc 0 ((n : ℝ) * δ), ∫ x in Ω, dtU s x * φ x := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, Icc_self, sub_self, zero_mul, integral_zero]
      exact ⟨integrableOn_singleton (hx := by simp), by simp⟩
    | succ m ih =>
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) * δ := by positivity
      have hm_le : (m : ℝ) * δ ≤ ((m : ℝ) + 1) * δ := by linarith
      obtain ⟨hint_s, heq_s⟩ := hstep m (((m : ℝ) + 1) * δ) ⟨hm_le, le_rfl⟩ φ hφ
      have hunion : Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * δ) =
          Icc 0 ((m : ℝ) * δ) ∪ Icc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ) := by
        push_cast; exact (Icc_union_Icc_eq_Icc hm_nn hm_le).symm
      have hint_next : IntegrableOn (fun s ↦ ∫ x in Ω, dtU s x * φ x)
          (Icc 0 (((m + 1 : ℕ) : ℝ) * δ)) volume := by
        rw [hunion]; exact ih.1.union hint_s
      refine ⟨hint_next, ?_⟩
      have hsplit : (∫ x in Ω, (u (((m + 1 : ℕ) : ℝ) * δ) x - u 0 x) * φ x) =
          (∫ x in Ω, (u ((m : ℝ) * δ) x - u 0 x) * φ x) +
            (∫ x in Ω, (u (((m + 1 : ℕ) : ℝ) * δ) x - u ((m : ℝ) * δ) x) * φ x) := by
        have hi1 : Integrable (fun x ↦ (u ((m : ℝ) * δ) x - u 0 x) * φ x) (volume.restrict Ω) :=
          ((hu_lp _ hm_nn).sub (hu_lp 0 le_rfl)).integrable_mul hφ
        have hi2 : Integrable (fun x ↦ (u (((m + 1 : ℕ) : ℝ) * δ) x - u ((m : ℝ) * δ) x) * φ x)
            (volume.restrict Ω) :=
          ((hu_lp _ (by positivity)).sub (hu_lp _ hm_nn)).integrable_mul hφ
        rw [← integral_add hi1 hi2]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        ring
      have hrhs_split :
          ∫ s in Icc 0 (((m + 1 : ℕ) : ℝ) * δ), ∫ x in Ω, dtU s x * φ x =
            (∫ s in Icc 0 ((m : ℝ) * δ), ∫ x in Ω, dtU s x * φ x) +
              (∫ s in Icc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ), ∫ x in Ω, dtU s x * φ x) := by
        have hIoc : Ioc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * δ) =
            Ioc 0 ((m : ℝ) * δ) ∪ Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ) := by
          push_cast; exact (Ioc_union_Ioc_eq_Ioc hm_nn hm_le).symm
        rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
          integral_Icc_eq_integral_Ioc, hIoc]
        exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (ih.1.mono_set Ioc_subset_Icc_self) (hint_s.mono_set Ioc_subset_Icc_self)
      have hm_cast : (((m + 1 : ℕ) : ℝ) * δ) = ((m : ℝ) + 1) * δ := by push_cast; rfl
      rw [hsplit, hrhs_split, ih.2, hm_cast, heq_s]
  let n : ℕ := Nat.floor (t / δ)
  have hn_le : (n : ℝ) * δ ≤ t := by
    have := Nat.floor_le (div_nonneg ht hδ.le)
    exact (le_div_iff₀ hδ).mp this
  have ht_lt : t ≤ ((n : ℝ) + 1) * δ := by
    have := (Nat.lt_floor_add_one (t / δ)).le
    exact (div_le_iff₀ hδ).mp this
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) * δ := by positivity
  obtain ⟨hint_n, heq_n⟩ := hgrid n
  obtain ⟨hint_s, heq_s⟩ := hstep n t ⟨hn_le, ht_lt⟩ φ hφ
  have hunion : Icc (0 : ℝ) t = Icc 0 ((n : ℝ) * δ) ∪ Icc ((n : ℝ) * δ) t :=
    (Icc_union_Icc_eq_Icc hn_nn hn_le).symm
  refine ⟨by rw [hunion]; exact hint_n.union hint_s, ?_⟩
  have hsplit : (∫ x in Ω, (u t x - u 0 x) * φ x) =
      (∫ x in Ω, (u ((n : ℝ) * δ) x - u 0 x) * φ x) +
        (∫ x in Ω, (u t x - u ((n : ℝ) * δ) x) * φ x) := by
    have hi1 : Integrable (fun x ↦ (u ((n : ℝ) * δ) x - u 0 x) * φ x) (volume.restrict Ω) :=
      ((hu_lp _ hn_nn).sub (hu_lp 0 le_rfl)).integrable_mul hφ
    have hi2 : Integrable (fun x ↦ (u t x - u ((n : ℝ) * δ) x) * φ x) (volume.restrict Ω) :=
      ((hu_lp t ht).sub (hu_lp _ hn_nn)).integrable_mul hφ
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    ring
  have hrhs_split :
      ∫ s in Icc 0 t, ∫ x in Ω, dtU s x * φ x =
        (∫ s in Icc 0 ((n : ℝ) * δ), ∫ x in Ω, dtU s x * φ x) +
          (∫ s in Icc ((n : ℝ) * δ) t, ∫ x in Ω, dtU s x * φ x) := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      integral_Icc_eq_integral_Ioc, ← Ioc_union_Ioc_eq_Ioc hn_nn hn_le]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_n.mono_set Ioc_subset_Icc_self) (hint_s.mono_set Ioc_subset_Icc_self)
  rw [hsplit, hrhs_split, heq_n, heq_s]

/-- Chaining a horizontal weak time derivative across fixed-step intervals `[n δ, (n + 1) δ]`
yields `HasHorizWeakTimeDerivGlobal`. -/
theorem hasHorizWeakTimeDerivGlobal_of_step {Ω : Set (EuclideanSpace ℝ (Fin 3))} {δ : ℝ}
    (hδ : 0 < δ) {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hu_lp : ∀ t, 0 ≤ t → ∀ i : Fin 2, MemLp (fun x ↦ uh t x i) 2 (volume.restrict Ω))
    (hdt_lp : ∀ᵐ s ∂volume.restrict (Ici 0), ∀ i : Fin 2,
      MemLp (fun x ↦ dtUh s x i) 2 (volume.restrict Ω))
    (hstep : ∀ (n : ℕ) (t : ℝ), t ∈ Icc ((n : ℝ) * δ) (((n : ℝ) + 1) * δ) →
      ∀ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
        (∀ i : Fin 2, MemLp (fun x ↦ φ x i) 2 (volume.restrict Ω)) →
        IntegrableOn (fun s ↦ ∫ x in Ω, ⟪dtUh s x, φ x⟫) (Icc ((n : ℝ) * δ) t) volume ∧
        (∫ x in Ω, ⟪uh t x - uh ((n : ℝ) * δ) x, φ x⟫) =
          ∫ s in Icc ((n : ℝ) * δ) t, ∫ x in Ω, ⟪dtUh s x, φ x⟫) :
    HasHorizWeakTimeDerivGlobal Ω uh dtUh := by
  rw [hasHorizWeakTimeDerivGlobal_iff_forall_on]
  intro T _
  refine hasHorizWeakTimeDerivOn_of_components (fun t ht ↦ hu_lp t ht.1)
    (ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl) hdt_lp) fun i ↦ ?_
  have hglob : HasScalarWeakTimeDerivGlobal Ω (fun t x ↦ uh t x i) (fun t x ↦ dtUh t x i) := by
    refine hasScalarWeakTimeDerivGlobal_of_step hδ (fun t ht ↦ hu_lp t ht i) fun n t ht φ hφ ↦ ?_
    let ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 (Pi.single i (φ x))
    have hψ_lp : ∀ j : Fin 2, MemLp (fun x ↦ ψ x j) 2 (volume.restrict Ω) := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [ψ, Pi.single_apply] using hφ
      · have hz : (fun x ↦ ψ x j) = 0 := by ext x; simp [ψ, hji]
        rw [hz]; exact MemLp.zero
    have hinner : ∀ (v : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 3)),
        ⟪v, ψ x⟫ = v i * φ x := fun v x ↦ by
      rw [PiLp.inner_apply]
      simp [ψ, Pi.single_apply, mul_comm]
    obtain ⟨hint, heq⟩ := hstep n t ht ψ hψ_lp
    have h1 : (fun s ↦ ∫ x in Ω, dtUh s x i * φ x) = fun s ↦ ∫ x in Ω, ⟪dtUh s x, ψ x⟫ := by
      ext s; exact integral_congr_ae (ae_of_all _ fun x ↦ (hinner (dtUh s x) x).symm)
    have h2 : (∫ x in Ω, (uh t x i - uh ((n : ℝ) * δ) x i) * φ x) =
        ∫ x in Ω, ⟪uh t x - uh ((n : ℝ) * δ) x, ψ x⟫ :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        simpa using (hinner (uh t x - uh ((n : ℝ) * δ) x) x).symm)
    rw [h1, h2]
    exact ⟨hint, heq⟩
  exact hglob.on T

end IntegralProductRule

/-! ### 2. Global radial ball cutoff and ODE invariance helpers -/

section BallRetractAndODE

/-- Global radial projection onto the closed ball of radius `R ≥ 0` in a real normed space. -/
@[expose] def ballRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

theorem norm_ballRetract_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖ballRetract R x‖ ≤ R := by
  unfold ballRetract
  split_ifs with hx
  · exact hx
  · have hpos : 0 < ‖x‖ := lt_of_le_of_lt hR (not_le.mp hx)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ _ hpos.ne']

theorem ballRetract_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) : ballRetract R x = x := by
  unfold ballRetract; simp [hx]

theorem ballRetract_comm_norm_preserving {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →ₗ[ℝ] E) (hT : ∀ x, ‖T x‖ = ‖x‖) (R : ℝ) (x : E) :
    T (ballRetract R x) = ballRetract R (T x) := by
  unfold ballRetract
  rw [hT x]
  split_ifs
  · rfl
  · rw [map_smul]

theorem ballRetract_ker_mem {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (R : ℝ) {x : E} (hx : L x = 0) :
    L (ballRetract R x) = 0 := by
  unfold ballRetract
  split_ifs
  · exact hx
  · rw [map_smul, hx, smul_zero]

/-- In any real normed space, `ballRetract R` is globally `2`-Lipschitz for `R ≥ 0`. -/
theorem lipschitzWith_ballRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) : LipschitzWith 2 (ballRetract (E := E) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  have hcase : ∀ a b : E, ‖b‖ ≤ ‖a‖ → ‖ballRetract R a - ballRetract R b‖ ≤ 2 * ‖a - b‖ := by
    intro a b hba
    by_cases ha : ‖a‖ ≤ R
    · rw [ballRetract_eq_self ha, ballRetract_eq_self (hba.trans ha)]
      linarith [norm_nonneg (a - b)]
    · have ha_pos : 0 < ‖a‖ := lt_of_le_of_lt hR (not_le.mp ha)
      have ha_eq : ballRetract R a = (R / ‖a‖) • a := by unfold ballRetract; simp [ha]
      by_cases hb : ‖b‖ ≤ R
      · rw [ha_eq, ballRetract_eq_self hb]
        have hrew : (R / ‖a‖) • a - b = (R / ‖a‖) • (a - b) - ((1 - R / ‖a‖) • b) := by
          rw [smul_sub, sub_smul, one_smul]; abel
        have h1 : 0 ≤ 1 - R / ‖a‖ := by
          have : R / ‖a‖ ≤ 1 := (div_le_one ha_pos).mpr (not_le.mp ha).le
          linarith
        have hdiff : ‖a‖ - R ≤ ‖a - b‖ := by
          have := norm_sub_norm_le a b; linarith
        calc ‖(R / ‖a‖) • a - b‖
            ≤ ‖(R / ‖a‖) • (a - b)‖ + ‖(1 - R / ‖a‖) • b‖ := by
              rw [hrew]; exact norm_sub_le _ _
          _ = (R / ‖a‖) * ‖a - b‖ + (1 - R / ‖a‖) * ‖b‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hR ha_pos.le),
                Real.norm_of_nonneg h1]
          _ ≤ 1 * ‖a - b‖ + (1 - R / ‖a‖) * ‖a‖ := by
              have hle1 : R / ‖a‖ ≤ 1 := (div_le_one ha_pos).mpr (not_le.mp ha).le
              exact add_le_add (mul_le_mul_of_nonneg_right hle1 (norm_nonneg _))
                (mul_le_mul_of_nonneg_left hba h1)
          _ = ‖a - b‖ + (‖a‖ - R) := by
              have : (1 - R / ‖a‖) * ‖a‖ = ‖a‖ - R := by
                rw [sub_mul, one_mul, div_mul_cancel₀ _ ha_pos.ne']
              linarith
          _ ≤ 2 * ‖a - b‖ := by linarith
      · have hb_pos : 0 < ‖b‖ := lt_of_le_of_lt hR (not_le.mp hb)
        have hb_eq : ballRetract R b = (R / ‖b‖) • b := by unfold ballRetract; simp [hb]
        rw [ha_eq, hb_eq]
        have hrew : (R / ‖a‖) • a - (R / ‖b‖) • b =
            (R / ‖a‖) • (a - b) + (R / ‖a‖ - R / ‖b‖) • b := by
          rw [smul_sub, sub_smul]; abel
        have hfrac : |R / ‖a‖ - R / ‖b‖| * ‖b‖ = (R / ‖a‖) * (‖a‖ - ‖b‖) := by
          have hsub : R / ‖b‖ - R / ‖a‖ = (R / ‖a‖) * (‖a‖ - ‖b‖) / ‖b‖ := by
            field_simp [ha_pos.ne', hb_pos.ne']
          have hnn : 0 ≤ R / ‖b‖ - R / ‖a‖ := by
            rw [hsub]
            exact div_nonneg (mul_nonneg (div_nonneg hR ha_pos.le) (sub_nonneg.mpr hba)) hb_pos.le
          rw [abs_sub_comm, abs_of_nonneg hnn, hsub, div_mul_cancel₀ _ hb_pos.ne']
        calc ‖(R / ‖a‖) • a - (R / ‖b‖) • b‖
            ≤ ‖(R / ‖a‖) • (a - b)‖ + ‖(R / ‖a‖ - R / ‖b‖) • b‖ := by
              rw [hrew]; exact norm_add_le _ _
          _ = (R / ‖a‖) * ‖a - b‖ + |R / ‖a‖ - R / ‖b‖| * ‖b‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hR ha_pos.le),
                Real.norm_eq_abs]
          _ = (R / ‖a‖) * (‖a - b‖ + (‖a‖ - ‖b‖)) := by rw [hfrac]; ring
          _ ≤ 1 * (2 * ‖a - b‖) := by
              have hle1 : R / ‖a‖ ≤ 1 := (div_le_one ha_pos).mpr (not_le.mp ha).le
              have htri : ‖a‖ - ‖b‖ ≤ ‖a - b‖ := norm_sub_norm_le a b
              have hnn : 0 ≤ ‖a - b‖ + (‖a‖ - ‖b‖) :=
                add_nonneg (norm_nonneg _) (sub_nonneg.mpr hba)
              exact mul_le_mul hle1 (by linarith) hnn zero_le_one
          _ = 2 * ‖a - b‖ := one_mul _
  rcases le_total ‖y‖ ‖x‖ with hyx | hxy
  · exact hcase x y hyx
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact hcase y x hxy

/-- Symmetry invariance for globally Lipschitz ODE trajectories: if a continuous linear map `T`
commutes with `v` and fixes `γ 0`, then `T` fixes `γ t` for all `t : ℝ`. -/
theorem ode_comm_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (T : E →L[ℝ] E)
    (hcomm : ∀ x, T (v x) = v (T x)) {γ : ℝ → E}
    (hγ : ∀ s, HasDerivAt γ (v (γ s)) s) (hx₀ : T (γ 0) = γ 0) (t : ℝ) :
    T (γ t) = γ t := by
  have hTγ : ∀ s, HasDerivAt (fun r ↦ T (γ r)) (v (T (γ s))) s := fun s ↦ by
    have hd := T.hasFDerivAt.comp_hasDerivAt s (hγ s)
    simpa only [Function.comp_def, hcomm] using hd
  have heq : (fun r ↦ T (γ r)) = γ :=
    ODE_solution_unique_univ (v := fun _ ↦ v) (s := fun _ ↦ Set.univ)
      (fun _ ↦ hv.lipschitzOnWith) (fun s ↦ ⟨hTγ s, trivial⟩)
      (fun s ↦ ⟨hγ s, trivial⟩) hx₀
  exact congrFun heq t

/-- Linear-constraint invariance for ODE trajectories: if a continuous linear map `L` vanishes on
the range of `v` and at `γ 0`, then `L` vanishes along `γ`. -/
theorem ode_ker_invariant {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : E → E} (L : E →L[ℝ] F) (hLv : ∀ x, L (v x) = 0) {γ : ℝ → E}
    (hγ : ∀ s, HasDerivAt γ (v (γ s)) s) (hx₀ : L (γ 0) = 0) (t : ℝ) :
    L (γ t) = 0 := by
  have hd : ∀ s, HasDerivAt (fun r ↦ L (γ r)) 0 s := fun s ↦ by
    have h := L.hasFDerivAt.comp_hasDerivAt s (hγ s)
    simpa only [Function.comp_def, hLv] using h
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  simpa [hx₀] using hconst

/-- Lipschitz bound for a quadratic map `x ↦ B (ballRetract R x) (ballRetract R x)` built from a
bounded bilinear map `B` on a real normed space. -/
theorem lipschitzWith_bilinear_comp_ballRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E → E → E} {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hadd_l : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (hadd_r : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hneg_l : ∀ x y, B (-x) y = -B x y)
    (hneg_r : ∀ x y, B x (-y) = -B x y)
    (hB : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖) :
    LipschitzWith ⟨4 * C * R, by positivity⟩ (fun x ↦ B (ballRetract R x) (ballRetract R x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  set cx := ballRetract R x
  set cy := ballRetract R y
  have hsub : B cx cx - B cy cy = B (cx - cy) cx + B cy (cx - cy) := by
    have h1 : B (cx - cy) cx = B cx cx - B cy cx := by
      rw [sub_eq_add_neg, hadd_l, hneg_l, sub_eq_add_neg]
    have h2 : B cy (cx - cy) = B cy cx - B cy cy := by
      rw [sub_eq_add_neg, hadd_r, hneg_r, sub_eq_add_neg]
    rw [h1, h2]; abel
  have hlip := (lipschitzWith_ballRetract (E := E) hR).dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat] at hlip
  have hcx : ‖cx‖ ≤ R := norm_ballRetract_le hR x
  have hcy : ‖cy‖ ≤ R := norm_ballRetract_le hR y
  calc ‖B cx cx - B cy cy‖
      ≤ ‖B (cx - cy) cx‖ + ‖B cy (cx - cy)‖ := by rw [hsub]; exact norm_add_le _ _
    _ ≤ C * ‖cx - cy‖ * ‖cx‖ + C * ‖cy‖ * ‖cx - cy‖ := add_le_add (hB _ _) (hB _ _)
    _ ≤ C * (2 * ‖x - y‖) * R + C * R * (2 * ‖x - y‖) := by gcongr
    _ = (4 * C * R) * ‖x - y‖ := by ring

end BallRetractAndODE

/-! ### 3. Finite mode-box truncation, high-frequency lower bounds, and Fatou/tail convergence -/

section ModeBoxAndLimits

/-- Subtype of Fourier modes inside the finite Galerkin box `modeBox N`. -/
abbrev ModeBoxSub (N : ℕ) := {k : Mode3 // k ∈ modeBox N}

/-- Zero-padded extension of a finite mode-box vector to `Mode3 → ℂ`. -/
@[expose] def embedBox (N : ℕ) (a : ModeBoxSub N → ℂ) (k : Mode3) : ℂ :=
  if hk : k ∈ modeBox N then a ⟨k, hk⟩ else 0

/-- Restriction of a `Mode3 → ℂ` Fourier sequence to `ModeBoxSub N`. -/
@[expose] def truncBox (N : ℕ) (a : Mode3 → ℂ) (k : ModeBoxSub N) : ℂ := a k.1

@[simp] theorem truncBox_apply {N : ℕ} (a : Mode3 → ℂ) (k : ModeBoxSub N) :
    truncBox N a k = a k.1 := rfl

@[simp] theorem embedBox_apply_of_mem {N : ℕ} (a : ModeBoxSub N → ℂ) {k : Mode3}
    (hk : k ∈ modeBox N) : embedBox N a k = a ⟨k, hk⟩ := by unfold embedBox; simp [hk]

@[simp] theorem embedBox_apply_of_not_mem {N : ℕ} (a : ModeBoxSub N → ℂ) {k : Mode3}
    (hk : k ∉ modeBox N) : embedBox N a k = 0 := by unfold embedBox; simp [hk]

@[simp] theorem truncBox_embedBox {N : ℕ} (a : ModeBoxSub N → ℂ) :
    truncBox N (embedBox N a) = a := by ext ⟨k, hk⟩; exact embedBox_apply_of_mem a hk

theorem embedBox_truncBox_apply {N : ℕ} (a : Mode3 → ℂ) (k : Mode3) :
    embedBox N (truncBox N a) k = if k ∈ modeBox N then a k else 0 := by
  unfold embedBox truncBox; split_ifs <;> rfl

theorem embedBox_add {N : ℕ} (a b : ModeBoxSub N → ℂ) (k : Mode3) :
    embedBox N (a + b) k = embedBox N a k + embedBox N b k := by unfold embedBox; split_ifs <;> simp

theorem embedBox_sub {N : ℕ} (a b : ModeBoxSub N → ℂ) (k : Mode3) :
    embedBox N (a - b) k = embedBox N a k - embedBox N b k := by unfold embedBox; split_ifs <;> simp

theorem embedBox_smul {N : ℕ} (c : ℂ) (a : ModeBoxSub N → ℂ) (k : Mode3) :
    embedBox N (c • a) k = c * embedBox N a k := by unfold embedBox; split_ifs <;> simp

/-- Every function supported in `modeBox N` has a finite-sum `tsum`. -/
theorem tsum_eq_sum_modeBox {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {N : ℕ} {f : Mode3 → E} (hf : ∀ k, k ∉ modeBox N → f k = 0) :
    ∑' k, f k = ∑ k ∈ modeBox N, f k :=
  tsum_eq_sum hf

/-- Every mode outside `modeBox N` has `modeFreqSq ≥ poincareFreqSq * (N + 1)²`. -/
theorem poincareFreqSq_mul_succ_sq_le_modeFreqSq {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {N : ℕ} {k : Mode3} (hk : k ∉ modeBox N) :
    poincareFreqSq L₁ L₂ h * ((N : ℝ) + 1) ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
  rw [mem_modeBox_iff] at hk
  push Not at hk
  obtain ⟨j, hj⟩ := hk
  have hj_ge : (N : ℝ) + 1 ≤ |(k j : ℝ)| := by
    have hnat : (N : ℤ) + 1 ≤ |k j| := by
      rcases abs_cases (k j) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    exact_mod_cast hnat
  have hsq : ((N : ℝ) + 1) ^ 2 ≤ (k j : ℝ) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hj_ge 2
    rwa [sq_abs] at h1
  have hfreq_j : poincareFreqSq L₁ L₂ h * (k j : ℝ) ^ 2 ≤ modeFreq L₁ L₂ h k j ^ 2 := by
    let e : Mode3 := Pi.single j (1 : ℤ)
    have he_ne : e ≠ 0 := by
      intro h0
      have := congrFun h0 j
      simp [e] at this
    have hpe : poincareFreqSq L₁ L₂ h ≤ modeFreqSq L₁ L₂ h e :=
      poincareFreqSq_le_modeFreqSq hL₁ hL₂ hh he_ne
    have hsq_e : modeFreqSq L₁ L₂ h e = modeFreq L₁ L₂ h e j ^ 2 := by
      rw [modeFreqSq_def, Finset.sum_eq_single j]
      · intro i _ hij
        rw [modeFreq_def]
        have : e i = 0 := by simp [e, hij]
        simp [this]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    have hscale : modeFreq L₁ L₂ h k j = (k j : ℝ) * modeFreq L₁ L₂ h e j := by
      rw [modeFreq_def, modeFreq_def]
      have : e j = 1 := by simp [e]
      rw [this]; push_cast; ring
    calc poincareFreqSq L₁ L₂ h * (k j : ℝ) ^ 2
        ≤ modeFreq L₁ L₂ h e j ^ 2 * (k j : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (hsq_e ▸ hpe) (sq_nonneg _)
      _ = modeFreq L₁ L₂ h k j ^ 2 := by rw [hscale]; ring
  have hle_sum : modeFreq L₁ L₂ h k j ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
    rw [modeFreqSq_def]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (modeFreq L₁ L₂ h k i)) (Finset.mem_univ j)
  calc poincareFreqSq L₁ L₂ h * ((N : ℝ) + 1) ^ 2
      ≤ poincareFreqSq L₁ L₂ h * (k j : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (poincareFreqSq_pos hL₁ hL₂ hh).le
    _ ≤ modeFreq L₁ L₂ h k j ^ 2 := hfreq_j
    _ ≤ modeFreqSq L₁ L₂ h k := hle_sum

/-- Fatou lemma for weighted `ℓ²` sums on an arbitrary index type `ι`: if `a_N k → a k` for
every `k : ι` and `∑' k, W k * ‖a_N k‖² ≤ M` uniformly in `N`, then `∑' k, W k * ‖a k‖²` is
summable and `≤ M`. -/
theorem summable_and_tsum_le_of_tendsto_modes {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    {W : ι → ℝ} (hW : ∀ k, 0 ≤ W k) {a_seq : ℕ → ι → E} {a : ι → E} {M : ℝ}
    (hlim : ∀ k, Tendsto (fun N ↦ a_seq N k) atTop (𝓝 (a k)))
    (hsum : ∀ N, Summable fun k ↦ W k * ‖a_seq N k‖ ^ 2)
    (hbdd : ∀ N, ∑' k, W k * ‖a_seq N k‖ ^ 2 ≤ M) :
    Summable (fun k ↦ W k * ‖a k‖ ^ 2) ∧ ∑' k, W k * ‖a k‖ ^ 2 ≤ M := by
  have hfin : ∀ s : Finset ι, ∑ k ∈ s, W k * ‖a k‖ ^ 2 ≤ M := fun s ↦ by
    have ht : Tendsto (fun N ↦ ∑ k ∈ s, W k * ‖a_seq N k‖ ^ 2) atTop
        (𝓝 (∑ k ∈ s, W k * ‖a k‖ ^ 2)) :=
      tendsto_finsetSum s fun k _ ↦
        ((hlim k).norm.pow 2).const_mul (W k)
    refine le_of_tendsto ht (Eventually.of_forall fun N ↦ ?_)
    exact ((hsum N).sum_le_tsum s fun k _ ↦ mul_nonneg (hW k) (sq_nonneg _)).trans (hbdd N)
  have hsumm : Summable fun k ↦ W k * ‖a k‖ ^ 2 :=
    summable_of_sum_le (fun k ↦ mul_nonneg (hW k) (sq_nonneg _)) hfin
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin⟩

/-- Time-integrated Fatou lemma for weighted `ℓ²` sums on a countable index type `ι`: if
`a_N t k → a t k` for every `t ∈ Icc 0 T` and `k : ι`, each `t ↦ a t k` is measurable on
`Icc 0 T`, and `∫ t in Icc 0 T, ∑' k, W k * ‖a_N t k‖² ≤ M` uniformly, then
`t ↦ ∑' k, W k * ‖a t k‖²` is integrable on `Icc 0 T`, a.e. summable on `Icc 0 T`, and has
integral `≤ M`. -/
theorem integrableOn_tsum_le_of_tendsto_modes {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    {T M : ℝ} {W : ι → ℝ} (hW : ∀ k, 0 ≤ W k) {a_seq : ℕ → ℝ → ι → E} {a : ℝ → ι → E}
    (ha_meas : ∀ k, AEStronglyMeasurable (fun t ↦ a t k) (volume.restrict (Icc 0 T)))
    (ha_seq_meas : ∀ N k, AEStronglyMeasurable (fun t ↦ a_seq N t k) (volume.restrict (Icc 0 T)))
    (hlim : ∀ t ∈ Icc 0 T, ∀ k, Tendsto (fun N ↦ a_seq N t k) atTop (𝓝 (a t k)))
    (hsum_seq : ∀ N, ∀ t ∈ Icc 0 T, Summable fun k ↦ W k * ‖a_seq N t k‖ ^ 2)
    (hint_seq : ∀ N, IntegrableOn (fun t ↦ ∑' k, W k * ‖a_seq N t k‖ ^ 2) (Icc 0 T) volume)
    (hbdd : ∀ N, ∫ t in Icc 0 T, (∑' k, W k * ‖a_seq N t k‖ ^ 2) ≤ M) [Countable ι] :
    (∀ᵐ t ∂volume.restrict (Icc 0 T), Summable fun k ↦ W k * ‖a t k‖ ^ 2) ∧
    IntegrableOn (fun t ↦ ∑' k, W k * ‖a t k‖ ^ 2) (Icc 0 T) volume ∧
    ∫ t in Icc 0 T, (∑' k, W k * ‖a t k‖ ^ 2) ≤ M := by
  classical
  let μ := volume.restrict (Icc 0 T)
  let S : ℕ → ℝ → ℝ≥0∞ := fun K t ↦
    ENNReal.ofReal (∑ k ∈ countableBox K, W k * ‖a t k‖ ^ 2)
  have hS_meas : ∀ K, AEMeasurable (S K) μ := fun K ↦
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((Finset.aestronglyMeasurable_fun_sum (countableBox K) fun k _ ↦
        (((ha_meas k).norm.pow 2).const_mul (W k))).aemeasurable)
  have hS_mono : Monotone S := fun K₁ K₂ hK t ↦ ENNReal.ofReal_le_ofReal <|
    Finset.sum_le_sum_of_subset_of_nonneg (countableBox_mono hK) fun k _ _ ↦
      mul_nonneg (hW k) (sq_nonneg _)
  have hS_lint_le : ∀ K, ∫⁻ t, S K t ∂μ ≤ ENNReal.ofReal M := fun K ↦ by
    let F : ℕ → ℝ → ℝ≥0∞ := fun N t ↦
      ENNReal.ofReal (∑ k ∈ countableBox K, W k * ‖a_seq N t k‖ ^ 2)
    have hF_meas : ∀ N, AEMeasurable (F N) μ := fun N ↦
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        ((Finset.aestronglyMeasurable_fun_sum (countableBox K) fun k _ ↦
          (((ha_seq_meas N k).norm.pow 2).const_mul (W k))).aemeasurable)
    have hlim_pt : ∀ᵐ t ∂μ, S K t ≤ liminf (fun N ↦ F N t) atTop := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hconv : Tendsto (fun N ↦ F N t) atTop (𝓝 (S K t)) :=
        (ENNReal.continuous_ofReal.tendsto _).comp <|
          tendsto_finsetSum (countableBox K) fun k _ ↦
            ((hlim t ht k).norm.pow 2).const_mul (W k)
      exact hconv.liminf_eq.ge
    calc ∫⁻ t, S K t ∂μ
        ≤ ∫⁻ t, liminf (fun N ↦ F N t) atTop ∂μ := lintegral_mono_ae hlim_pt
      _ ≤ liminf (fun N ↦ ∫⁻ t, F N t ∂μ) atTop := lintegral_liminf_le' hF_meas
      _ ≤ ENNReal.ofReal M := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun N ↦ ?_)
          have hle_ae : ∀ᵐ t ∂μ, F N t ≤ ENNReal.ofReal (∑' k, W k * ‖a_seq N t k‖ ^ 2) := by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            exact ENNReal.ofReal_le_ofReal <|
              (hsum_seq N t ht).sum_le_tsum (countableBox K) fun k _ ↦
                mul_nonneg (hW k) (sq_nonneg _)
          calc ∫⁻ t, F N t ∂μ
              ≤ ∫⁻ t, ENNReal.ofReal (∑' k, W k * ‖a_seq N t k‖ ^ 2) ∂μ := lintegral_mono_ae hle_ae
            _ = ENNReal.ofReal (∫ t, (∑' k, W k * ‖a_seq N t k‖ ^ 2) ∂μ) :=
                (ofReal_integral_eq_lintegral_ofReal (hint_seq N)
                  (ae_of_all _ fun t ↦ tsum_nonneg fun k ↦ mul_nonneg (hW k) (sq_nonneg _))).symm
            _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (hbdd N)
  let Φ : ℝ → ℝ≥0∞ := fun t ↦ ⨆ K : ℕ, S K t
  have hΦ_lint : ∫⁻ t, Φ t ∂μ ≤ ENNReal.ofReal M := by
    have hmon := lintegral_iSup' (μ := μ) (f := S) hS_meas (ae_of_all _ fun _ _ _ h ↦ hS_mono h _)
    simpa only [Φ, hmon] using iSup_le hS_lint_le
  have hΦ_fin : ∀ᵐ t ∂μ, Φ t ≠ ⊤ := ae_lt_top' (AEMeasurable.iSup hS_meas)
    (lt_of_le_of_lt hΦ_lint ENNReal.ofReal_lt_top).ne |>.mono fun _ h ↦ h.ne
  have hae_summ : ∀ᵐ t ∂μ, Summable fun k ↦ W k * ‖a t k‖ ^ 2 := by
    filter_upwards [hΦ_fin] with t ht
    refine summable_of_sum_le (c := (Φ t).toReal)
      (fun k ↦ mul_nonneg (hW k) (sq_nonneg _)) fun s ↦ ?_
    obtain ⟨K, hK⟩ : ∃ K : ℕ, s ⊆ countableBox K := by
      have : ∀ k ∈ s, ∃ N : ℕ, k ∈ countableBox N := fun k _ ↦ exists_mem_countableBox k
      choose f hf using this
      refine ⟨s.sup (fun k ↦ if hk : k ∈ s then f k hk else 0), fun k hk ↦ ?_⟩
      have hle : f k hk ≤ s.sup (fun j ↦ if hj : j ∈ s then f j hj else 0) := by
        have := Finset.le_sup (f := fun j ↦ if hj : j ∈ s then f j hj else 0) hk
        simpa [hk] using this
      exact countableBox_mono hle (hf k hk)
    have hle1 : ∑ k ∈ s, W k * ‖a t k‖ ^ 2 ≤ ∑ k ∈ countableBox K, W k * ‖a t k‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hK fun k _ _ ↦ mul_nonneg (hW k) (sq_nonneg _)
    have hle2 : ENNReal.ofReal (∑ k ∈ countableBox K, W k * ‖a t k‖ ^ 2) ≤ Φ t :=
      le_iSup (fun n ↦ S n t) K
    exact hle1.trans (ENNReal.ofReal_le_iff_le_toReal ht |>.mp hle2)
  have hΦ_eq_tsum : ∀ᵐ t ∂μ, ENNReal.ofReal (∑' k, W k * ‖a t k‖ ^ 2) = Φ t := by
    filter_upwards [hae_summ] with t ht
    have htend : Tendsto (fun K ↦ S K t) atTop (𝓝 (ENNReal.ofReal (∑' k, W k * ‖a t k‖ ^ 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_sum_countableBox ht)
    exact tendsto_nhds_unique htend (tendsto_atTop_iSup fun _ _ h ↦ hS_mono h t)
  have hmeas_tsum : AEStronglyMeasurable (fun t ↦ ∑' k, W k * ‖a t k‖ ^ 2) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun K ↦ Finset.aestronglyMeasurable_fun_sum (countableBox K) fun k _ ↦
        ((ha_meas k).norm.pow 2).const_mul (W k)) ?_
    filter_upwards [hae_summ] with t ht using tendsto_sum_countableBox ht
  have hint_tsum : IntegrableOn (fun t ↦ ∑' k, W k * ‖a t k‖ ^ 2) (Icc 0 T) volume := by
    refine ⟨hmeas_tsum, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∀ᵐ t ∂μ, (‖∑' k, W k * ‖a t k‖ ^ 2‖ₑ) = Φ t := by
      filter_upwards [hΦ_eq_tsum] with t ht
      rw [Real.eNorm_eq_ofReal (tsum_nonneg fun k ↦ mul_nonneg (hW k) (sq_nonneg _)), ht]
    rw [lintegral_congr_ae hnorm]
    exact lt_of_le_of_lt hΦ_lint ENNReal.ofReal_lt_top
  refine ⟨hae_summ, hint_tsum, ?_⟩
  have hM_nn : 0 ≤ M := le_trans (integral_nonneg fun t ↦
    tsum_nonneg fun k ↦ mul_nonneg (hW k) (sq_nonneg _)) (hbdd 0)
  rw [← ENNReal.ofReal_le_ofReal_iff hM_nn,
    ofReal_integral_eq_lintegral_ofReal hint_tsum
      (ae_of_all _ fun t ↦ tsum_nonneg fun k ↦ mul_nonneg (hW k) (sq_nonneg _)),
    lintegral_congr_ae hΦ_eq_tsum]
  exact hΦ_lint

/-- Tail-splitting bound: if `d : Mode3 → ℂ` has finite `H^{s+1}` norm `≤ M`, then its `H^s`
norm squared is bounded by the finite `modeBox K` sum plus `M / (1 + poincareFreqSq * (K + 1)²)`.
-/
theorem tsum_modeWeight_le_finite_add_tail {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (s K : ℕ) {d : Mode3 → ℂ}
    (hd : Summable fun k ↦ modeWeight L₁ L₂ h (s + 1) k * ‖d k‖ ^ 2) :
    ∑' k, modeWeight L₁ L₂ h s k * ‖d k‖ ^ 2 ≤
      (∑ k ∈ modeBox K, modeWeight L₁ L₂ h s k * ‖d k‖ ^ 2) +
        (1 + poincareFreqSq L₁ L₂ h * ((K : ℝ) + 1) ^ 2)⁻¹ *
          ∑' k, modeWeight L₁ L₂ h (s + 1) k * ‖d k‖ ^ 2 := by
  have hd_s : Summable fun k ↦ modeWeight L₁ L₂ h s k * ‖d k‖ ^ 2 :=
    summable_modeWeight_mono (Nat.le_succ s) hd
  let c : ℝ := 1 + poincareFreqSq L₁ L₂ h * ((K : ℝ) + 1) ^ 2
  have hc_pos : 0 < c := by
    have := poincareFreqSq_pos hL₁ hL₂ hh
    positivity
  have hmw_nn : ∀ (r : ℕ) (k : Mode3), 0 ≤ modeWeight L₁ L₂ h r k * ‖d k‖ ^ 2 := fun r k ↦
    mul_nonneg (modeWeight_pos r k).le (sq_nonneg _)
  have hsum2 : Summable fun k ↦ if k ∈ modeBox K then 0 else modeWeight L₁ L₂ h s k * ‖d k‖ ^ 2 :=
    Summable.of_nonneg_of_le
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact hmw_nn s k])
      (fun k ↦ by split_ifs <;> [exact hmw_nn s k; exact le_rfl])
      hd_s
  have hsplit : ∑' k, modeWeight L₁ L₂ h s k * ‖d k‖ ^ 2 =
      (∑ k ∈ modeBox K, modeWeight L₁ L₂ h s k * ‖d k‖ ^ 2) +
        ∑' k, if k ∈ modeBox K then 0 else modeWeight L₁ L₂ h s k * ‖d k‖ ^ 2 := by
    have hsum1 : Summable fun k ↦ if k ∈ modeBox K then modeWeight L₁ L₂ h s k * ‖d k‖ ^ 2 else 0 :=
      summable_of_ne_finset_zero (s := modeBox K) fun k hk ↦ by simp [hk]
    have hfin_eq : (∑ k ∈ modeBox K, modeWeight L₁ L₂ h s k * ‖d k‖ ^ 2) =
        ∑' k, if k ∈ modeBox K then modeWeight L₁ L₂ h s k * ‖d k‖ ^ 2 else 0 := by
      rw [tsum_eq_sum_modeBox (N := K) (fun k hk ↦ by simp [hk])]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    rw [hfin_eq, ← hsum1.tsum_add hsum2]
    congr 1; ext k; split_ifs <;> ring
  rw [hsplit]
  gcongr
  have htail_le : ∀ k, (if k ∈ modeBox K then 0 else modeWeight L₁ L₂ h s k * ‖d k‖ ^ 2) ≤
      c⁻¹ * (modeWeight L₁ L₂ h (s + 1) k * ‖d k‖ ^ 2) := fun k ↦ by
    split_ifs with hk
    · exact mul_nonneg (inv_nonneg.mpr hc_pos.le) (hmw_nn (s + 1) k)
    · have hfreq := poincareFreqSq_mul_succ_sq_le_modeFreqSq hL₁ hL₂ hh hk
      have hmul : modeWeight L₁ L₂ h (s + 1) k =
          (1 + modeFreqSq L₁ L₂ h k) * modeWeight L₁ L₂ h s k := by
        simp only [modeWeight_def, pow_succ']
      have hge1 : 1 ≤ c⁻¹ * (1 + modeFreqSq L₁ L₂ h k) := by
        rw [inv_mul_eq_div, one_le_div hc_pos]
        dsimp only [c]; linarith
      calc modeWeight L₁ L₂ h s k * ‖d k‖ ^ 2
          = 1 * (modeWeight L₁ L₂ h s k * ‖d k‖ ^ 2) := (one_mul _).symm
        _ ≤ (c⁻¹ * (1 + modeFreqSq L₁ L₂ h k)) * (modeWeight L₁ L₂ h s k * ‖d k‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hge1 (hmw_nn s k)
        _ = c⁻¹ * (modeWeight L₁ L₂ h (s + 1) k * ‖d k‖ ^ 2) := by rw [hmul]; ring
  calc ∑' k, (if k ∈ modeBox K then 0 else modeWeight L₁ L₂ h s k * ‖d k‖ ^ 2)
      ≤ ∑' k, c⁻¹ * (modeWeight L₁ L₂ h (s + 1) k * ‖d k‖ ^ 2) :=
        Summable.tsum_le_tsum htail_le hsum2 (hd.mul_left c⁻¹)
    _ = c⁻¹ * ∑' k, modeWeight L₁ L₂ h (s + 1) k * ‖d k‖ ^ 2 := tsum_mul_left

end ModeBoxAndLimits

end PaperLib.Analysis.PDE.PrimitiveEquations
