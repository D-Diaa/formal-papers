/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Holder.Bilinear
public import TauCeti.Analysis.PDE.Parabolic.Holder.Interpolation
public import TauCeti.Analysis.PDE.Parabolic.Holder.Two

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear

/-!
# Scale-Invariant Parabolic Hölder Interpolation and Quadratic Product Bounds

Provides reusable standard-Lean-axioms estimates in TauCeti's parabolic Hölder space
`ParabolicC2HolderSpace (1/2) (EuclideanSpace ℝ (Fin d)) ℝ hτ`:

1. **Scale-invariant interpolation inequalities**: sharp `δ`-dependent bounds on `[g]_{1/2, par}`,
   `‖D g‖_∞`, `‖D² g‖_∞`, and `[D g]_{1/2, par}` in terms of `‖g‖_∞` and `‖g‖_{2+1/2, par}`.
2. **Quadratic nonlinear product bounds**: `‖g · Δ g‖_{1/2, par} ≤ C(d, τ) η (‖g‖ + η)` and
   `‖(∂ᵢ g)²‖_{1/2, par} ≤ C(τ) η (‖g‖ + η)` when `‖g‖_∞ ≤ η`.

## References

- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, Graduate Studies
  in Mathematics 12, AMS, 1996, Chapter 8.
- A. Friedman, *Partial Differential Equations of Parabolic Type*, Prentice-Hall, 1964, Chapter 3.
-/

public section
noncomputable section

namespace PaperLib.PorousMedium

open Metric Set Filter Topology TauCeti
open TauCeti.ParabolicC2HolderSpace TauCeti.ParabolicSpaceTime
open scoped NNReal BoundedContinuousFunction

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Exponent `1/2` and Scale-Invariant Parabolic Interpolation -/

/-- The parabolic Hölder exponent `1/2 : ℝ≥0` used in local Schauder absorption. -/
@[expose] def halfNN : ℝ≥0 := ⟨1 / 2, by norm_num⟩

lemma halfNN_coe : (halfNN : ℝ) = 1 / 2 := rfl

lemma halfNN_pos : (0 : ℝ≥0) < halfNN := by
  rw [← NNReal.coe_lt_coe, halfNN_coe]; norm_num

lemma halfNN_lt_one : halfNN < 1 := by
  rw [← NNReal.coe_lt_coe, halfNN_coe]; norm_num

lemma halfNN_le_one : halfNN ≤ 1 := halfNN_lt_one.le

private lemma holderWith_of_dist_le_aux {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y}
    (h : ∀ x y, dist (f x) (f y) ≤ (C : ℝ) * (dist x y) ^ (r : ℝ)) :
    HolderWith C r f := by
  intro x y
  rw [edist_dist, edist_dist]
  have h1 : ENNReal.ofReal (dist (f x) (f y)) ≤
      ENNReal.ofReal ((C : ℝ) * (dist x y) ^ (r : ℝ)) := ENNReal.ofReal_le_ofReal (h x y)
  refine h1.trans_eq ?_
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_rpow_of_nonneg (dist_nonneg (x := x) (y := y)) (NNReal.coe_nonneg r)]

/-- Scale-invariant bound on `‖D² g‖_∞` in `ParabolicC2HolderSpace halfNN`. -/
lemma norm_spatialSecondFDeriv_scale_le {d : ℕ} {τ : ℝ} {hτ : 0 < τ}
    (g : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hτ) {δ : ℝ} (hδ : 0 < δ) :
    ‖(spatialSecondFDerivL g).toBoundedContinuousFunction‖ ≤
      32 * ‖valueL g‖ / δ ^ 2 + 2 * δ ^ (1 / 2 : ℝ) * ‖g‖ := by
  have h2 := g.norm_toBoundedContinuousFunction_spatialSecondFDerivL_le hδ
  rw [halfNN_coe] at h2
  have hH2 : (nnHolderNorm halfNN ((spatialSecondFDerivL g).toBoundedContinuousFunction : _ → _) :
      ℝ) ≤ ‖g‖ := by
    rw [ParabolicC2HolderSpace.norm_def]
    linarith only [norm_nonneg (valueL g), norm_nonneg (spatialFDerivL g),
      norm_nonneg (spatialSecondFDerivL g).toBoundedContinuousFunction,
      norm_nonneg (timeDerivL g).toBoundedContinuousFunction,
      NNReal.coe_nonneg (nnHolderNorm halfNN ((timeDerivL g).toBoundedContinuousFunction : _ → _))]
  have h2' : ‖(spatialSecondFDerivL g).toBoundedContinuousFunction‖ ≤
      32 * ‖valueL g‖ / δ ^ 2 + 2 * ‖g‖ * δ ^ (1 / 2 : ℝ) :=
    h2.trans (add_le_add le_rfl (by gcongr))
  linarith only [h2']

/-- Scale-invariant bound on `‖D g‖_∞` in `ParabolicC2HolderSpace halfNN`. -/
lemma norm_spatialFDeriv_scale_le {d : ℕ} {τ : ℝ} {hτ : 0 < τ}
    (g : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hτ) {δ : ℝ} (hδ : 0 < δ) :
    ‖spatialFDerivL g‖ ≤ 34 * ‖valueL g‖ / δ + 2 * δ ^ (3 / 2 : ℝ) * ‖g‖ := by
  have h1 := g.norm_spatialFDerivL_le hδ
  have h2 := norm_spatialSecondFDeriv_scale_le g hδ
  have hpow : δ ^ (1 / 2 : ℝ) * δ = δ ^ (3 / 2 : ℝ) := by
    conv_lhs => arg 2; rw [← Real.rpow_one δ]
    rw [← Real.rpow_add hδ]
    norm_num
  have h2' : ‖(spatialSecondFDerivL g).toBoundedContinuousFunction‖ * δ ≤
      32 * ‖valueL g‖ / δ + 2 * δ ^ (3 / 2 : ℝ) * ‖g‖ := by
    calc ‖(spatialSecondFDerivL g).toBoundedContinuousFunction‖ * δ
        ≤ (32 * ‖valueL g‖ / δ ^ 2 + 2 * δ ^ (1 / 2 : ℝ) * ‖g‖) * δ :=
          mul_le_mul_of_nonneg_right h2 hδ.le
      _ = 32 * ‖valueL g‖ / δ + 2 * (δ ^ (1 / 2 : ℝ) * δ) * ‖g‖ := by
          field_simp [hδ.ne']
      _ = 32 * ‖valueL g‖ / δ + 2 * δ ^ (3 / 2 : ℝ) * ‖g‖ := by rw [hpow]
  have hsum : 2 * ‖valueL g‖ / δ + 32 * ‖valueL g‖ / δ = 34 * ‖valueL g‖ / δ := by ring
  linarith only [h1, h2', hsum]

private lemma spatialFDeriv_dist_space_le {d : ℕ} {τ : ℝ} {hτ : 0 < τ}
    (g : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hτ)
    {δ : ℝ} (hδ : 0 < δ) (x y : E d) (t : Set.Icc (0 : ℝ) τ) :
    dist (spatialFDerivL g (slabMk x t)) (spatialFDerivL g (slabMk y t)) ≤
      (100 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 6 * δ * ‖g‖) * (dist x y) ^ (1 / 2 : ℝ) := by
  have hM1 := norm_spatialFDeriv_scale_le g hδ
  have hM2 := norm_spatialSecondFDeriv_scale_le g hδ
  by_cases hxy : dist x y ≤ δ
  · have hlip : dist (spatialFDerivL g (slabMk x t)) (spatialFDerivL g (slabMk y t)) ≤
        ‖(spatialSecondFDerivL g).toBoundedContinuousFunction‖ * dist x y := by
      have hl : LipschitzWith ‖(spatialSecondFDerivL g).toBoundedContinuousFunction‖₊
          (fun z ↦ spatialFDerivL g (slabMk z t)) :=
        lipschitzWith_of_nnNorm_fderiv_le
          (fun z ↦ (g.hasSpatialSecondFDerivAt t z).differentiableAt) fun z ↦ by
            rw [g.fderiv_spatialFDeriv_eq, ← HolderSpace.toBoundedContinuousFunction_apply]
            exact BoundedContinuousFunction.nnNorm_coe_le_nnNorm _ _
      exact hl.dist_le_mul x y
    have hsqrt_le : dist x y ≤ δ ^ (1 / 2 : ℝ) * (dist x y) ^ (1 / 2 : ℝ) := by
      rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by norm_num), mul_zero]
      · calc dist x y = (dist x y) ^ (1 / 2 : ℝ) * (dist x y) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add hpos]; norm_num
          _ ≤ δ ^ (1 / 2 : ℝ) * (dist x y) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow dist_nonneg hxy (by norm_num))
                (Real.rpow_nonneg dist_nonneg _)
    have hcoeff : ‖(spatialSecondFDerivL g).toBoundedContinuousFunction‖ * δ ^ (1 / 2 : ℝ) ≤
        100 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 6 * δ * ‖g‖ := by
      have h1 : δ ^ (1 / 2 : ℝ) / δ ^ 2 = δ ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast δ 2, ← Real.rpow_sub hδ]; norm_num
      have h2 : δ ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) = δ := by
        rw [← Real.rpow_add hδ]; norm_num
      calc ‖(spatialSecondFDerivL g).toBoundedContinuousFunction‖ * δ ^ (1 / 2 : ℝ)
          ≤ (32 * ‖valueL g‖ / δ ^ 2 + 2 * δ ^ (1 / 2 : ℝ) * ‖g‖) * δ ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hM2 (Real.rpow_nonneg hδ.le _)
        _ = 32 * ‖valueL g‖ * (δ ^ (1 / 2 : ℝ) / δ ^ 2) +
              2 * (δ ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) * ‖g‖ := by ring
        _ = 32 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 2 * δ * ‖g‖ := by rw [h1, h2]
        _ ≤ 100 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 6 * δ * ‖g‖ := by
            have hp1 : 0 ≤ ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) := by positivity
            have hp2 : 0 ≤ δ * ‖g‖ := by positivity
            linarith only [hp1, hp2]
    calc dist (spatialFDerivL g (slabMk x t)) (spatialFDerivL g (slabMk y t))
        ≤ ‖(spatialSecondFDerivL g).toBoundedContinuousFunction‖ *
            (δ ^ (1 / 2 : ℝ) * (dist x y) ^ (1 / 2 : ℝ)) :=
          hlip.trans (mul_le_mul_of_nonneg_left hsqrt_le (norm_nonneg _))
      _ = (‖(spatialSecondFDerivL g).toBoundedContinuousFunction‖ * δ ^ (1 / 2 : ℝ)) *
            (dist x y) ^ (1 / 2 : ℝ) := by ring
      _ ≤ (100 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 6 * δ * ‖g‖) * (dist x y) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg dist_nonneg _)
  · have hgt : δ < dist x y := not_le.mp hxy
    have hosc : dist (spatialFDerivL g (slabMk x t)) (spatialFDerivL g (slabMk y t)) ≤
        2 * ‖spatialFDerivL g‖ := (spatialFDerivL g).dist_le_two_norm _ _
    have h1 : 1 ≤ δ ^ (-(1 / 2 : ℝ)) * (dist x y) ^ (1 / 2 : ℝ) := by
      have hle := Real.rpow_le_rpow hδ.le hgt.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      calc (1 : ℝ) = δ ^ (-(1 / 2 : ℝ)) * δ ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero]
        _ ≤ δ ^ (-(1 / 2 : ℝ)) * (dist x y) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hδ.le _)
    have hcoeff : 2 * ‖spatialFDerivL g‖ * δ ^ (-(1 / 2 : ℝ)) ≤
        100 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 6 * δ * ‖g‖ := by
      have ha : δ ^ (-(1 / 2 : ℝ)) / δ = δ ^ (-(3 / 2 : ℝ)) := by
        conv_lhs => arg 2; rw [← Real.rpow_one δ]
        rw [← Real.rpow_sub hδ]; norm_num
      have hb : δ ^ (3 / 2 : ℝ) * δ ^ (-(1 / 2 : ℝ)) = δ := by
        rw [← Real.rpow_add hδ]; norm_num
      calc 2 * ‖spatialFDerivL g‖ * δ ^ (-(1 / 2 : ℝ))
          ≤ 2 * (34 * ‖valueL g‖ / δ + 2 * δ ^ (3 / 2 : ℝ) * ‖g‖) * δ ^ (-(1 / 2 : ℝ)) := by
            gcongr
        _ = 68 * ‖valueL g‖ * (δ ^ (-(1 / 2 : ℝ)) / δ) +
              4 * (δ ^ (3 / 2 : ℝ) * δ ^ (-(1 / 2 : ℝ))) * ‖g‖ := by ring
        _ = 68 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 4 * δ * ‖g‖ := by rw [ha, hb]
        _ ≤ 100 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 6 * δ * ‖g‖ := by
            have hp1 : 0 ≤ ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) := by positivity
            have hp2 : 0 ≤ δ * ‖g‖ := by positivity
            linarith only [hp1, hp2]
    calc dist (spatialFDerivL g (slabMk x t)) (spatialFDerivL g (slabMk y t))
        ≤ (2 * ‖spatialFDerivL g‖) * (δ ^ (-(1 / 2 : ℝ)) * (dist x y) ^ (1 / 2 : ℝ)) :=
          hosc.trans (le_mul_of_one_le_right (by positivity) h1)
      _ = (2 * ‖spatialFDerivL g‖ * δ ^ (-(1 / 2 : ℝ))) * (dist x y) ^ (1 / 2 : ℝ) := by ring
      _ ≤ (100 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 6 * δ * ‖g‖) * (dist x y) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg dist_nonneg _)

private lemma spatialFDeriv_dist_time_small {d : ℕ} {τ : ℝ} {hτ : 0 < τ}
    (g : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hτ)
    {δ : ℝ} (hδ : 0 < δ) (y : E d) (t s : Set.Icc (0 : ℝ) τ)
    (hh_pos : 0 < Real.sqrt |(t : ℝ) - (s : ℝ)|)
    (hle : Real.sqrt |(t : ℝ) - (s : ℝ)| ≤ δ)
    (hMt : ‖(timeDerivL g).toBoundedContinuousFunction‖ ≤
      2 * ‖valueL g‖ / δ ^ 2 + δ ^ (1 / 2 : ℝ) * ‖g‖)
    (hH2 : (nnHolderNorm halfNN ((spatialSecondFDerivL g).toBoundedContinuousFunction : _ → _) :
      ℝ) ≤ ‖g‖) :
    dist (spatialFDerivL g (slabMk y t)) (spatialFDerivL g (slabMk y s)) ≤
      (72 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 4 * δ * ‖g‖) *
        (Real.sqrt |(t : ℝ) - (s : ℝ)|) ^ (1 / 2 : ℝ) := by
  let h : ℝ := Real.sqrt |(t : ℝ) - (s : ℝ)|
  have hh0 : 0 ≤ h := hh_pos.le
  have hh_sq : h ^ 2 = |(t : ℝ) - (s : ℝ)| := Real.sq_sqrt (abs_nonneg _)
  let diff : E d → ℝ := fun z ↦ g (slabMk z t) - g (slabMk z s)
  have hdiff_fd : ∀ z, HasFDerivAt diff
      (spatialFDerivL g (slabMk z t) - spatialFDerivL g (slabMk z s)) z := fun z ↦
    (g.hasSpatialFDerivAt t z).sub (g.hasSpatialFDerivAt s z)
  have hdiff_bound : ∀ z, ‖diff z‖ ≤
      ‖(timeDerivL g).toBoundedContinuousFunction‖ * h ^ 2 := fun z ↦ by
    have hconv : Convex ℝ (Set.Icc (0 : ℝ) τ) := convex_Icc 0 τ
    have hmv := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := timeExtension hτ.le g z)
      (f' := fun r ↦ timeExtension hτ.le (timeDerivL g) z r)
      (fun r hr ↦ by
        simpa [timeExtension_def, projIcc_of_mem hτ.le hr] using
          g.hasTimeDerivWithinAt z ⟨r, hr⟩)
      (fun r _ ↦ by
        simpa only [timeExtension_def, HolderSpace.toBoundedContinuousFunction_apply] using
          (timeDerivL g).toBoundedContinuousFunction.norm_coe_le_norm _)
      s.2 t.2
    simpa [diff, timeExtension_of_mem, Real.norm_eq_abs, hh_sq] using hmv
  have hD2_holder := (spatialSecondFDerivL g).holderWith
  let h12 : ℝ≥0 := ⟨h ^ (1 / 2 : ℝ), Real.rpow_nonneg hh0 _⟩
  let K : ℝ≥0 := nnHolderNorm halfNN
    ((spatialSecondFDerivL g).toBoundedContinuousFunction : _ → _) * h12
  have hK_coe : (K : ℝ) = (nnHolderNorm halfNN
      ((spatialSecondFDerivL g).toBoundedContinuousFunction : _ → _) : ℝ) * h ^ (1 / 2 : ℝ) :=
    NNReal.coe_mul _ _
  have hdiff_H2 : HolderWith K 1
      (fun z ↦ spatialFDerivL g (slabMk z t) - spatialFDerivL g (slabMk z s)) := by
    rw [holderWith_one]
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    have hbound : ∀ z, ‖spatialSecondFDerivL g (slabMk z t) -
        spatialSecondFDerivL g (slabMk z s)‖ ≤ (K : ℝ) := fun z ↦ by
      rw [hK_coe]
      have hh2 := hD2_holder.dist_le (slabMk z t) (slabMk z s)
      have hdist_eq : dist (slabMk z t) (slabMk z s) = h := by
        rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq]
        simp [h]
      rw [dist_eq_norm, hdist_eq, halfNN_coe] at hh2
      simpa only [HolderSpace.coe_toBoundedContinuousFunction] using hh2
    have hmv := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z ↦ spatialFDerivL g (slabMk z t) - spatialFDerivL g (slabMk z s))
      (f' := fun z ↦ spatialSecondFDerivL g (slabMk z t) -
        spatialSecondFDerivL g (slabMk z s))
      (fun z _ ↦ ((g.hasSpatialSecondFDerivAt t z).sub
        (g.hasSpatialSecondFDerivAt s z)).hasFDerivWithinAt)
      (fun z _ ↦ hbound z) (Set.mem_univ z₂) (Set.mem_univ z₁)
    simpa [dist_eq_norm] using hmv
  have hh_pos' : 0 < h := hh_pos
  have hinterp := hdiff_H2.norm_le_of_hasFDerivAt hdiff_fd hdiff_bound hh_pos' y
  rw [← dist_eq_norm, hK_coe, NNReal.coe_one, Real.rpow_one] at hinterp
  have hsq_eq : 2 * (‖(timeDerivL g).toBoundedContinuousFunction‖ * h ^ 2) / h =
      2 * ‖(timeDerivL g).toBoundedContinuousFunction‖ *
        h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) := by
    have hhh : h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) = h := by
      rw [← Real.rpow_add hh_pos']; norm_num
    calc 2 * (‖(timeDerivL g).toBoundedContinuousFunction‖ * h ^ 2) / h
        = 2 * ‖(timeDerivL g).toBoundedContinuousFunction‖ * h := by
          field_simp [hh_pos'.ne']
      _ = 2 * ‖(timeDerivL g).toBoundedContinuousFunction‖ *
            (h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ)) := by rw [hhh]
      _ = 2 * ‖(timeDerivL g).toBoundedContinuousFunction‖ *
            h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) := by ring
  have hle1 : h ^ (1 / 2 : ℝ) ≤ δ ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hh0 hle (by norm_num)
  have hterm1 : 2 * (‖(timeDerivL g).toBoundedContinuousFunction‖ * h ^ 2) / h ≤
      2 * ‖(timeDerivL g).toBoundedContinuousFunction‖ *
        δ ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) := by
    rw [hsq_eq]; gcongr
  have hterm2 : (nnHolderNorm halfNN
        ((spatialSecondFDerivL g).toBoundedContinuousFunction : _ → _) : ℝ) *
        h ^ (1 / 2 : ℝ) * h ≤ (‖g‖ * δ) * h ^ (1 / 2 : ℝ) := by
    calc (nnHolderNorm halfNN
          ((spatialSecondFDerivL g).toBoundedContinuousFunction : _ → _) : ℝ) *
          h ^ (1 / 2 : ℝ) * h
        = ((nnHolderNorm halfNN
          ((spatialSecondFDerivL g).toBoundedContinuousFunction : _ → _) : ℝ) * h) *
          h ^ (1 / 2 : ℝ) := by ring
      _ ≤ (‖g‖ * δ) * h ^ (1 / 2 : ℝ) := by gcongr
  have hcoeff : 2 * ‖(timeDerivL g).toBoundedContinuousFunction‖ * δ ^ (1 / 2 : ℝ) +
      ‖g‖ * δ ≤ 72 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 4 * δ * ‖g‖ := by
    have ha : δ ^ (1 / 2 : ℝ) / δ ^ 2 = δ ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast δ 2, ← Real.rpow_sub hδ]; norm_num
    have hb : δ ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) = δ := by
      rw [← Real.rpow_add hδ]; norm_num
    calc 2 * ‖(timeDerivL g).toBoundedContinuousFunction‖ * δ ^ (1 / 2 : ℝ) + ‖g‖ * δ
        ≤ 2 * (2 * ‖valueL g‖ / δ ^ 2 + δ ^ (1 / 2 : ℝ) * ‖g‖) * δ ^ (1 / 2 : ℝ) +
            ‖g‖ * δ := by gcongr
      _ = 4 * ‖valueL g‖ * (δ ^ (1 / 2 : ℝ) / δ ^ 2) +
            2 * (δ ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) * ‖g‖ + δ * ‖g‖ := by ring
      _ = 4 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 3 * δ * ‖g‖ := by rw [ha, hb]; ring
      _ ≤ 72 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 4 * δ * ‖g‖ := by
          have hp1 : 0 ≤ ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) := by positivity
          have hp2 : 0 ≤ δ * ‖g‖ := by positivity
          linarith only [hp1, hp2]
  have hsum1 : 2 * (‖(timeDerivL g).toBoundedContinuousFunction‖ * h ^ 2) / h +
      (nnHolderNorm halfNN
        ((spatialSecondFDerivL g).toBoundedContinuousFunction : _ → _) : ℝ) *
        h ^ (1 / 2 : ℝ) * h ≤
      (2 * ‖(timeDerivL g).toBoundedContinuousFunction‖ * δ ^ (1 / 2 : ℝ) + ‖g‖ * δ) *
        h ^ (1 / 2 : ℝ) := by
    linarith only [hterm1, hterm2]
  calc dist (spatialFDerivL g (slabMk y t)) (spatialFDerivL g (slabMk y s))
      ≤ 2 * (‖(timeDerivL g).toBoundedContinuousFunction‖ * h ^ 2) / h +
          (nnHolderNorm halfNN
            ((spatialSecondFDerivL g).toBoundedContinuousFunction : _ → _) : ℝ) *
            h ^ (1 / 2 : ℝ) * h := hinterp
    _ ≤ (2 * ‖(timeDerivL g).toBoundedContinuousFunction‖ * δ ^ (1 / 2 : ℝ) + ‖g‖ * δ) *
          h ^ (1 / 2 : ℝ) := hsum1
    _ ≤ (72 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 4 * δ * ‖g‖) * h ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hh0 _)

private lemma spatialFDeriv_dist_time_le {d : ℕ} {τ : ℝ} {hτ : 0 < τ}
    (g : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hτ)
    {δ : ℝ} (hδ : 0 < δ) (hδτ : 2 * δ ^ 2 ≤ τ) (y : E d) (t s : Set.Icc (0 : ℝ) τ) :
    dist (spatialFDerivL g (slabMk y t)) (spatialFDerivL g (slabMk y s)) ≤
      (72 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 4 * δ * ‖g‖) *
        (Real.sqrt |(t : ℝ) - (s : ℝ)|) ^ (1 / 2 : ℝ) := by
  have hM1 := norm_spatialFDeriv_scale_le g hδ
  have hH2 : (nnHolderNorm halfNN ((spatialSecondFDerivL g).toBoundedContinuousFunction : _ → _) :
      ℝ) ≤ ‖g‖ := by
    rw [ParabolicC2HolderSpace.norm_def]
    linarith only [norm_nonneg (valueL g), norm_nonneg (spatialFDerivL g),
      norm_nonneg (spatialSecondFDerivL g).toBoundedContinuousFunction,
      norm_nonneg (timeDerivL g).toBoundedContinuousFunction,
      NNReal.coe_nonneg (nnHolderNorm halfNN ((timeDerivL g).toBoundedContinuousFunction : _ → _))]
  have hMt : ‖(timeDerivL g).toBoundedContinuousFunction‖ ≤
      2 * ‖valueL g‖ / δ ^ 2 + δ ^ (1 / 2 : ℝ) * ‖g‖ := by
    have ht := g.norm_toBoundedContinuousFunction_timeDerivL_le hδ (by linarith only [hδτ])
    rw [halfNN_coe] at ht
    have hHt : (nnHolderNorm halfNN ((timeDerivL g).toBoundedContinuousFunction : _ → _) : ℝ) ≤
        ‖g‖ := by
      rw [ParabolicC2HolderSpace.norm_def]
      linarith only [norm_nonneg (valueL g), norm_nonneg (spatialFDerivL g),
        norm_nonneg (spatialSecondFDerivL g).toBoundedContinuousFunction,
        norm_nonneg (timeDerivL g).toBoundedContinuousFunction,
        NNReal.coe_nonneg (nnHolderNorm halfNN
          ((spatialSecondFDerivL g).toBoundedContinuousFunction : _ → _))]
    calc ‖(timeDerivL g).toBoundedContinuousFunction‖
        ≤ 2 * ‖valueL g‖ / δ ^ 2 + ‖g‖ * δ ^ (1 / 2 : ℝ) :=
          ht.trans (add_le_add le_rfl (by gcongr))
      _ = 2 * ‖valueL g‖ / δ ^ 2 + δ ^ (1 / 2 : ℝ) * ‖g‖ := by ring
  let h : ℝ := Real.sqrt |(t : ℝ) - (s : ℝ)|
  have hh0 : 0 ≤ h := Real.sqrt_nonneg _
  have hh_sq : h ^ 2 = |(t : ℝ) - (s : ℝ)| := Real.sq_sqrt (abs_nonneg _)
  rcases hh0.eq_or_lt with h0 | hh_pos
  · have hts : t = s := by
      have habs : |(t : ℝ) - (s : ℝ)| = 0 := by rw [← hh_sq, ← h0]; norm_num
      exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp habs))
    subst hts; rw [dist_self]; positivity
  · by_cases hle : h ≤ δ
    · exact spatialFDeriv_dist_time_small g hδ y t s hh_pos hle hMt hH2
    · have hgt : δ < h := not_le.mp hle
      have hosc : dist (spatialFDerivL g (slabMk y t)) (spatialFDerivL g (slabMk y s)) ≤
          2 * ‖spatialFDerivL g‖ := (spatialFDerivL g).dist_le_two_norm _ _
      have h1 : 1 ≤ δ ^ (-(1 / 2 : ℝ)) * h ^ (1 / 2 : ℝ) := by
        have hle' := Real.rpow_le_rpow hδ.le hgt.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        calc (1 : ℝ) = δ ^ (-(1 / 2 : ℝ)) * δ ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero]
          _ ≤ δ ^ (-(1 / 2 : ℝ)) * h ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hle' (Real.rpow_nonneg hδ.le _)
      have hcoeff : 2 * ‖spatialFDerivL g‖ * δ ^ (-(1 / 2 : ℝ)) ≤
          72 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 4 * δ * ‖g‖ := by
        have ha : δ ^ (-(1 / 2 : ℝ)) / δ = δ ^ (-(3 / 2 : ℝ)) := by
          conv_lhs => arg 2; rw [← Real.rpow_one δ]
          rw [← Real.rpow_sub hδ]; norm_num
        have hb : δ ^ (3 / 2 : ℝ) * δ ^ (-(1 / 2 : ℝ)) = δ := by
          rw [← Real.rpow_add hδ]; norm_num
        calc 2 * ‖spatialFDerivL g‖ * δ ^ (-(1 / 2 : ℝ))
            ≤ 2 * (34 * ‖valueL g‖ / δ + 2 * δ ^ (3 / 2 : ℝ) * ‖g‖) * δ ^ (-(1 / 2 : ℝ)) := by
              gcongr
          _ = 68 * ‖valueL g‖ * (δ ^ (-(1 / 2 : ℝ)) / δ) +
                4 * (δ ^ (3 / 2 : ℝ) * δ ^ (-(1 / 2 : ℝ))) * ‖g‖ := by ring
          _ = 68 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 4 * δ * ‖g‖ := by rw [ha, hb]
          _ ≤ 72 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 4 * δ * ‖g‖ := by
              have hp1 : 0 ≤ ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) := by positivity
              linarith only [hp1]
      calc dist (spatialFDerivL g (slabMk y t)) (spatialFDerivL g (slabMk y s))
          ≤ (2 * ‖spatialFDerivL g‖) * (δ ^ (-(1 / 2 : ℝ)) * h ^ (1 / 2 : ℝ)) :=
            hosc.trans (le_mul_of_one_le_right (by positivity) h1)
        _ = (2 * ‖spatialFDerivL g‖ * δ ^ (-(1 / 2 : ℝ))) * h ^ (1 / 2 : ℝ) := by ring
        _ ≤ (72 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 4 * δ * ‖g‖) * h ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hh0 _)

/-- Scale-invariant bound on `[D g]_{1/2, par}` in `ParabolicC2HolderSpace halfNN`. -/
lemma nnHolderNorm_spatialFDeriv_scale_le {d : ℕ} {τ : ℝ} {hτ : 0 < τ}
    (g : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hτ)
    {δ : ℝ} (hδ : 0 < δ) (hδτ : 2 * δ ^ 2 ≤ τ) :
    (nnHolderNorm halfNN (spatialFDerivL g :
        slab (E := EuclideanSpace ℝ (Fin d)) 0 τ → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : ℝ) ≤
      172 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 10 * δ * ‖g‖ := by
  let C : ℝ := 172 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 10 * δ * ‖g‖
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hholder : HolderWith ⟨C, hC0⟩ halfNN
      (spatialFDerivL g : slab (E := E d) 0 τ → E d →L[ℝ] ℝ) := by
    refine holderWith_of_dist_le_aux fun p q ↦ ?_
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    obtain ⟨y, s, rfl⟩ : ∃ y s, slabMk y s = q := ⟨_, _, slabMk_space_slabTime q⟩
    have hsp_dist : dist x y ≤ dist (slabMk x t) (slabMk y s) := by
      simpa [Subtype.dist_eq] using
        dist_space_le (slabMk x t : ParabolicSpaceTime (E d)) (slabMk y s)
    have htm_dist : Real.sqrt |(t : ℝ) - (s : ℝ)| ≤ dist (slabMk x t) (slabMk y s) := by
      simpa [Subtype.dist_eq] using
        sqrt_abs_time_sub_le_dist (slabMk x t : ParabolicSpaceTime (E d)) (slabMk y s)
    have hstep_sp := (spatialFDeriv_dist_space_le g hδ x y t).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hsp_dist (by norm_num)) (by positivity))
    have hstep_tm := (spatialFDeriv_dist_time_le g hδ hδτ y t s).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Real.sqrt_nonneg _) htm_dist (by norm_num)) (by positivity))
    have htri := dist_triangle (spatialFDerivL g (slabMk x t))
      (spatialFDerivL g (slabMk y t)) (spatialFDerivL g (slabMk y s))
    have hsum : (100 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 6 * δ * ‖g‖) *
          (dist (slabMk x t) (slabMk y s)) ^ (1 / 2 : ℝ) +
        (72 * ‖valueL g‖ * δ ^ (-(3 / 2 : ℝ)) + 4 * δ * ‖g‖) *
          (dist (slabMk x t) (slabMk y s)) ^ (1 / 2 : ℝ) =
        C * (dist (slabMk x t) (slabMk y s)) ^ (1 / 2 : ℝ) := by
      dsimp [C]; ring
    rw [halfNN_coe]
    exact htri.trans ((add_le_add hstep_sp hstep_tm).trans_eq hsum)
  exact_mod_cast hholder.nnholderNorm_le

/-! ### 2. Bilinear Product Splitting and Nonlinear `g Δ g`, `|∇ g|²` Bounds -/

/-- Sharp product inequality `‖f h‖_{1/2} ≤ ‖f‖_∞ ‖h‖_{1/2} + [f]_{1/2} ‖h‖_∞`. -/
lemma norm_holder_mul_le_split {X : Type*} [MetricSpace X]
    (f h : HolderSpace halfNN X ℝ) :
    ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ f h‖ ≤
      ‖f.toBoundedContinuousFunction‖ * ‖h‖ +
        (nnHolderNorm halfNN (f : X → ℝ) : ℝ) * ‖h.toBoundedContinuousFunction‖ := by
  have hbound := (ContinuousLinearMap.mul ℝ ℝ).norm_compHolder₂_apply_le_of_eq_zero f h
    (s := Set.univ) (δ := ‖f.toBoundedContinuousFunction‖₊)
    (fun x _ ↦ by
      simpa only [HolderSpace.toBoundedContinuousFunction_apply, coe_nnNorm] using
        f.toBoundedContinuousFunction.norm_coe_le_norm x)
    (fun x hx ↦ absurd (Set.mem_univ x) hx)
  have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  calc ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ f h‖
      ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ *
          (‖f.toBoundedContinuousFunction‖ * ‖h‖ +
            (nnHolderNorm halfNN (f : X → ℝ) : ℝ) * ‖h.toBoundedContinuousFunction‖) := by
        simpa [coe_nnNorm] using hbound
    _ ≤ 1 * (‖f.toBoundedContinuousFunction‖ * ‖h‖ +
          (nnHolderNorm halfNN (f : X → ℝ) : ℝ) * ‖h.toBoundedContinuousFunction‖) :=
        mul_le_mul_of_nonneg_right hmul (by positivity)
    _ = _ := one_mul _

private lemma young_one_fifth_four_fifths {η N : ℝ} (hη : 0 < η) (hN : 0 < N) :
    η ^ (1 / 5 : ℝ) * N ^ (4 / 5 : ℝ) ≤ η + N := by
  have hy := Real.young_inequality_of_nonneg (a := η ^ (1 / 5 : ℝ))
    (b := N ^ (4 / 5 : ℝ)) (p := 5) (q := 5 / 4) (by positivity) (by positivity)
    (by rw [Real.holderConjugate_iff]; norm_num)
  rw [← Real.rpow_mul hη.le, ← Real.rpow_mul hN.le] at hy
  norm_num at hy
  linarith only [hy, hη, hN]

private lemma norm_le_of_rpow_gt_tau {τ η N : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hN : 0 < N)
    (hgt : τ < 2 * ((η / N) ^ (2 / 5 : ℝ)) ^ 2) :
    N ≤ (2 / τ) ^ (5 / 4 : ℝ) * η := by
  have h1 : τ / 2 ≤ (η / N) ^ (4 / 5 : ℝ) := by
    have heq : ((η / N) ^ (2 / 5 : ℝ)) ^ 2 = (η / N) ^ (4 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hη hN).le]
      congr 1; norm_num
    linarith only [hgt, heq]
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 5 / 4)
  rw [← Real.rpow_mul (div_pos hη hN).le] at h2
  norm_num at h2
  have hinv : ((τ / 2) ^ (5 / 4 : ℝ))⁻¹ = (2 / τ) ^ (5 / 4 : ℝ) := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  have h3 : N * (τ / 2) ^ (5 / 4 : ℝ) ≤ η := by
    rwa [le_div_iff₀ hN, mul_comm] at h2
  calc N = (N * (τ / 2) ^ (5 / 4 : ℝ)) * ((τ / 2) ^ (5 / 4 : ℝ))⁻¹ := by
        field_simp [(Real.rpow_pos_of_pos (by positivity : 0 < τ / 2) _).ne']
    _ ≤ η * (2 / τ) ^ (5 / 4 : ℝ) := by
        rw [hinv]
        exact mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = (2 / τ) ^ (5 / 4 : ℝ) * η := mul_comm _ _

private lemma valueHolder_mul_d2_small {τ η N V D2 : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hN : 0 < N)
    (hD20 : 0 ≤ D2)
    (hV : V ≤ 2 * ((η / N) ^ (2 / 5 : ℝ)) ^ 2 * N +
      (1 + 40 * ((η / N) ^ (2 / 5 : ℝ)) ^ (-(1 / 2 : ℝ))) * η)
    (hD2 : D2 ≤ 32 * η / ((η / N) ^ (2 / 5 : ℝ)) ^ 2 +
      2 * ((η / N) ^ (2 / 5 : ℝ)) ^ (1 / 2 : ℝ) * N) :
    V * D2 ≤ (1499 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * η * (N + η) := by
  let δ₀ : ℝ := (η / N) ^ (2 / 5 : ℝ)
  have hδ2_eq : δ₀ ^ 2 * N = η ^ (4 / 5 : ℝ) * N ^ (1 / 5 : ℝ) := by
    dsimp [δ₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hη hN).le,
      Real.div_rpow hη.le hN.le, div_eq_mul_inv, ← Real.rpow_neg hN.le,
      mul_assoc, ← Real.rpow_add_one hN.ne']
    norm_num
  have hδm12_eq : δ₀ ^ (-(1 / 2 : ℝ)) * η = η ^ (4 / 5 : ℝ) * N ^ (1 / 5 : ℝ) := by
    dsimp [δ₀]
    rw [← Real.rpow_mul (div_pos hη hN).le,
      Real.div_rpow hη.le hN.le, div_eq_mul_inv, ← Real.rpow_neg hN.le,
      mul_comm (η ^ _) _, mul_assoc, ← Real.rpow_add_one hη.ne', mul_comm]
    norm_num
  have hδm2_eq : η / δ₀ ^ 2 = η ^ (1 / 5 : ℝ) * N ^ (4 / 5 : ℝ) := by
    dsimp [δ₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hη hN).le,
      Real.div_rpow hη.le hN.le, div_div_eq_mul_div, div_eq_mul_inv,
      ← Real.rpow_neg hη.le, mul_comm (η * _) _, ← mul_assoc, mul_comm _ η,
      ← Real.rpow_one_add' hη.le (by norm_num)]
    norm_num
  have hδ12_eq : δ₀ ^ (1 / 2 : ℝ) * N = η ^ (1 / 5 : ℝ) * N ^ (4 / 5 : ℝ) := by
    dsimp [δ₀]
    rw [← Real.rpow_mul (div_pos hη hN).le,
      Real.div_rpow hη.le hN.le, div_eq_mul_inv, ← Real.rpow_neg hN.le,
      mul_assoc, ← Real.rpow_add_one hN.ne']
    norm_num
  have hprod1 : (η ^ (4 / 5 : ℝ) * N ^ (1 / 5 : ℝ)) *
      (η ^ (1 / 5 : ℝ) * N ^ (4 / 5 : ℝ)) = η * N := by
    calc (η ^ (4 / 5 : ℝ) * N ^ (1 / 5 : ℝ)) * (η ^ (1 / 5 : ℝ) * N ^ (4 / 5 : ℝ))
        = (η ^ (4 / 5 : ℝ) * η ^ (1 / 5 : ℝ)) * (N ^ (1 / 5 : ℝ) * N ^ (4 / 5 : ℝ)) := by ring
      _ = η ^ ((4 / 5 : ℝ) + 1 / 5) * N ^ ((1 / 5 : ℝ) + 4 / 5) := by
          rw [Real.rpow_add hη, Real.rpow_add hN]
      _ = η * N := by norm_num
  have hprod2 := young_one_fifth_four_fifths hη hN
  have hV' : V ≤ 42 * (η ^ (4 / 5 : ℝ) * N ^ (1 / 5 : ℝ)) + η := by
    have hV1 : 2 * δ₀ ^ 2 * N + (1 + 40 * δ₀ ^ (-(1 / 2 : ℝ))) * η =
        2 * (δ₀ ^ 2 * N) + 40 * (δ₀ ^ (-(1 / 2 : ℝ)) * η) + η := by ring
    linarith only [hV, hV1, hδ2_eq, hδm12_eq]
  have hD2' : D2 ≤ 34 * (η ^ (1 / 5 : ℝ) * N ^ (4 / 5 : ℝ)) := by
    have h32 : 32 * η / δ₀ ^ 2 = 32 * (η / δ₀ ^ 2) := by ring
    linarith only [hD2, h32, hδm2_eq, hδ12_eq]
  have hmul : V * D2 ≤ (42 * (η ^ (4 / 5 : ℝ) * N ^ (1 / 5 : ℝ)) + η) *
      (34 * (η ^ (1 / 5 : ℝ) * N ^ (4 / 5 : ℝ))) :=
    mul_le_mul hV' hD2' hD20 (by positivity)
  have hterm1 : (42 * (η ^ (4 / 5 : ℝ) * N ^ (1 / 5 : ℝ))) *
      (34 * (η ^ (1 / 5 : ℝ) * N ^ (4 / 5 : ℝ))) = 1428 * (η * N) := by
    rw [← hprod1]; ring
  have hterm2 : η * (34 * (η ^ (1 / 5 : ℝ) * N ^ (4 / 5 : ℝ))) ≤ 34 * η * (η + N) := by
    calc η * (34 * (η ^ (1 / 5 : ℝ) * N ^ (4 / 5 : ℝ)))
        = 34 * η * (η ^ (1 / 5 : ℝ) * N ^ (4 / 5 : ℝ)) := by ring
      _ ≤ 34 * η * (η + N) := mul_le_mul_of_nonneg_left hprod2 (by positivity)
  have hexp : (42 * (η ^ (4 / 5 : ℝ) * N ^ (1 / 5 : ℝ)) + η) *
        (34 * (η ^ (1 / 5 : ℝ) * N ^ (4 / 5 : ℝ))) =
      (42 * (η ^ (4 / 5 : ℝ) * N ^ (1 / 5 : ℝ))) *
        (34 * (η ^ (1 / 5 : ℝ) * N ^ (4 / 5 : ℝ))) +
      η * (34 * (η ^ (1 / 5 : ℝ) * N ^ (4 / 5 : ℝ))) := by ring
  have hnn1 : 0 ≤ η * η := by positivity
  have hnn2 : 0 ≤ (37 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * η * (N + η) := by positivity
  have h1462 : 1462 * η * (N + η) + (37 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * η * (N + η) =
      (1499 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * η * (N + η) := by ring
  linarith only [hmul, hexp, hterm1, hterm2, hnn1, hnn2, h1462]

/-- Quadratic bound on `g · Δ g` in `HolderSpace halfNN`. -/
lemma norm_value_mul_laplacian_le {d : ℕ} {τ : ℝ} {hτ : 0 < τ}
    (g : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hτ)
    {η : ℝ} (hη0 : 0 ≤ η) (hg_val : ‖valueL g‖ ≤ η)
    (lapG : HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin d)) 0 τ) ℝ)
    (hlap_sup : ‖lapG.toBoundedContinuousFunction‖ ≤
      (d : ℝ) * ‖(spatialSecondFDerivL g).toBoundedContinuousFunction‖)
    (hlap_norm : ‖lapG‖ ≤ (d : ℝ) * ‖g‖) :
    ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (valueHolderL halfNN_le_one g) lapG‖ ≤
      ((d : ℝ) * (1500 + 48 * (2 / τ) ^ (5 / 4 : ℝ))) * η * (‖g‖ + η) := by
  have hsplit := norm_holder_mul_le_split (valueHolderL halfNN_le_one g) lapG
  rw [toBoundedContinuousFunction_valueHolderL] at hsplit
  have h1 : ‖valueL g‖ * ‖lapG‖ ≤ (d : ℝ) * η * ‖g‖ := by
    calc ‖valueL g‖ * ‖lapG‖ ≤ η * ((d : ℝ) * ‖g‖) :=
          mul_le_mul hg_val hlap_norm (norm_nonneg _) hη0
      _ = (d : ℝ) * η * ‖g‖ := by ring
  have hsemi_le : (nnHolderNorm halfNN ((valueHolderL halfNN_le_one g) : _ → _) : ℝ) ≤
      ‖valueHolderL halfNN_le_one g‖ := by
    rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]
    linarith only [norm_nonneg (valueHolderL halfNN_le_one g).toBoundedContinuousFunction]
  have hd2_le_g : ‖(spatialSecondFDerivL g).toBoundedContinuousFunction‖ ≤ ‖g‖ := by
    rw [ParabolicC2HolderSpace.norm_def]
    linarith only [norm_nonneg (valueL g), norm_nonneg (spatialFDerivL g),
      norm_nonneg (timeDerivL g).toBoundedContinuousFunction,
      NNReal.coe_nonneg (nnHolderNorm halfNN
        ((spatialSecondFDerivL g).toBoundedContinuousFunction : _ → _)),
      NNReal.coe_nonneg (nnHolderNorm halfNN
        ((timeDerivL g).toBoundedContinuousFunction : _ → _))]
  have h2 : (nnHolderNorm halfNN ((valueHolderL halfNN_le_one g) : _ → _) : ℝ) *
      ‖lapG.toBoundedContinuousFunction‖ ≤
      (d : ℝ) * (1499 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * η * (‖g‖ + η) := by
    rcases (norm_nonneg g).eq_or_lt with hg0 | hg_pos
    · have h0 : ‖lapG.toBoundedContinuousFunction‖ = 0 := by
        have hle : ‖lapG.toBoundedContinuousFunction‖ ≤ (d : ℝ) * ‖g‖ :=
          hlap_sup.trans (mul_le_mul_of_nonneg_left hd2_le_g (Nat.cast_nonneg d))
        rw [← hg0, mul_zero] at hle
        exact le_antisymm hle (norm_nonneg _)
      rw [h0, mul_zero]; positivity
    · rcases hη0.eq_or_lt with rfl | hη_pos
      · have hv0 : ‖valueL g‖ = 0 := le_antisymm hg_val (norm_nonneg _)
        have hgv0 : g = 0 := by
          ext p
          have := (valueL g).norm_coe_le_norm p
          rw [hv0] at this
          simpa [valueL_apply] using norm_le_zero_iff.mp this
        subst hgv0
        simp at hg_pos
      · have hprod_step : ‖valueHolderL halfNN_le_one g‖ *
            ‖(spatialSecondFDerivL g).toBoundedContinuousFunction‖ ≤
            (1499 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * η * (‖g‖ + η) := by
          let δ₀ : ℝ := (η / ‖g‖) ^ (2 / 5 : ℝ)
          have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos (div_pos hη_pos hg_pos) _
          by_cases hsmall : 2 * δ₀ ^ 2 ≤ τ
          · have hval_b := norm_valueHolderL_le halfNN_le_one g (τ := δ₀ ^ 2)
              (sq_pos_of_pos hδ₀_pos) (by linarith only [hsmall])
            have hpow1 : (δ₀ ^ 2) ^ (-(1 / 4 : ℝ)) = δ₀ ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_natCast δ₀ 2, ← Real.rpow_mul hδ₀_pos.le]
              congr 1; norm_num
            have hval_b' : ‖valueHolderL halfNN_le_one g‖ ≤
                2 * δ₀ ^ 2 * ‖g‖ + (1 + 40 * δ₀ ^ (-(1 / 2 : ℝ))) * η := by
              have h1' : (halfNN : ℝ) / 2 = 1 / 4 := by rw [halfNN_coe]; norm_num
              rw [h1', hpow1] at hval_b
              exact hval_b.trans
                (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg_val (by positivity)))
            have hd2_b' : ‖(spatialSecondFDerivL g).toBoundedContinuousFunction‖ ≤
                32 * η / δ₀ ^ 2 + 2 * δ₀ ^ (1 / 2 : ℝ) * ‖g‖ :=
              (norm_spatialSecondFDeriv_scale_le g hδ₀_pos).trans (add_le_add
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg_val (by norm_num))
                  (sq_nonneg δ₀)) le_rfl)
            exact valueHolder_mul_d2_small hτ hη_pos hg_pos (norm_nonneg _)
              hval_b' hd2_b'
          · have hpow_g := norm_le_of_rpow_gt_tau hτ hη_pos hg_pos (not_le.mp hsmall)
            let τ₁ : ℝ := min (τ / 2) 1
            have hτ₁_pos : 0 < τ₁ := lt_min (half_pos hτ) one_pos
            have hτ₁_le1 : τ₁ ≤ 1 := min_le_right _ _
            have hval_b := norm_valueHolderL_le halfNN_le_one g (τ := τ₁)
              hτ₁_pos (by dsimp [τ₁]; linarith only [min_le_left (τ / 2) 1])
            have h1' : (halfNN : ℝ) / 2 = 1 / 4 := by rw [halfNN_coe]; norm_num
            rw [h1'] at hval_b
            have hτ₁_neg : τ₁ ^ (-(1 / 4 : ℝ)) ≤ 1 + (2 / τ) ^ (5 / 4 : ℝ) := by
              have hinv : τ₁ ^ (-(1 / 4 : ℝ)) = (τ₁⁻¹) ^ (1 / 4 : ℝ) := by
                rw [Real.rpow_neg hτ₁_pos.le, Real.inv_rpow hτ₁_pos.le]
              rw [hinv]
              by_cases hcase : τ / 2 ≤ 1
              · dsimp [τ₁]; rw [min_eq_left hcase, inv_div]
                have hge1 : 1 ≤ 2 / τ := by rw [one_le_div hτ]; linarith only [hcase]
                have hrp : (2 / τ) ^ (1 / 4 : ℝ) ≤ (2 / τ) ^ (5 / 4 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
                linarith only [hrp]
              · dsimp [τ₁]; rw [min_eq_right (le_of_not_ge hcase), inv_one, Real.one_rpow]
                linarith only [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 / τ) (5 / 4 : ℝ)]
            have hval_sim : ‖valueHolderL halfNN_le_one g‖ ≤
                2 * ‖g‖ + (41 + 40 * (2 / τ) ^ (5 / 4 : ℝ)) * η := by
              have h2t : 2 * τ₁ * ‖g‖ ≤ 2 * ‖g‖ := by nlinarith only [hτ₁_le1, hg_pos]
              have h40 : (1 + 40 * τ₁ ^ (-(1 / 4 : ℝ))) * ‖valueL g‖ ≤
                  (41 + 40 * (2 / τ) ^ (5 / 4 : ℝ)) * η := by
                calc (1 + 40 * τ₁ ^ (-(1 / 4 : ℝ))) * ‖valueL g‖
                    ≤ (1 + 40 * (1 + (2 / τ) ^ (5 / 4 : ℝ))) * η :=
                      mul_le_mul (by linarith only [hτ₁_neg]) hg_val (norm_nonneg _) (by positivity)
                  _ = (41 + 40 * (2 / τ) ^ (5 / 4 : ℝ)) * η := by ring
              linarith only [hval_b, h2t, h40]
            calc ‖valueHolderL halfNN_le_one g‖ *
                  ‖(spatialSecondFDerivL g).toBoundedContinuousFunction‖
                ≤ (2 * ‖g‖ + (41 + 40 * (2 / τ) ^ (5 / 4 : ℝ)) * η) * ‖g‖ :=
                  mul_le_mul hval_sim hd2_le_g (norm_nonneg _) (by positivity)
              _ = 2 * ‖g‖ * ‖g‖ + (41 + 40 * (2 / τ) ^ (5 / 4 : ℝ)) * η * ‖g‖ := by ring
              _ ≤ 2 * ((2 / τ) ^ (5 / 4 : ℝ) * η) * ‖g‖ +
                    (41 + 40 * (2 / τ) ^ (5 / 4 : ℝ)) * η * ‖g‖ := by gcongr
              _ = (41 + 42 * (2 / τ) ^ (5 / 4 : ℝ)) * η * ‖g‖ := by ring
              _ ≤ (1499 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * η * (‖g‖ + η) := by
                  have hp1 : 0 ≤ (2 / τ) ^ (5 / 4 : ℝ) * η * ‖g‖ := by positivity
                  have hp2 : 0 ≤ η * ‖g‖ := by positivity
                  have hp3 : 0 ≤ (1499 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * η * η := by positivity
                  have hdiff : (1499 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * η * (‖g‖ + η) -
                      (41 + 42 * (2 / τ) ^ (5 / 4 : ℝ)) * η * ‖g‖ =
                      1458 * (η * ‖g‖) + 6 * ((2 / τ) ^ (5 / 4 : ℝ) * η * ‖g‖) +
                      (1499 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * η * η := by ring
                  linarith only [hp1, hp2, hp3, hdiff]
        calc (nnHolderNorm halfNN ((valueHolderL halfNN_le_one g) : _ → _) : ℝ) *
              ‖lapG.toBoundedContinuousFunction‖
            ≤ ‖valueHolderL halfNN_le_one g‖ *
                ((d : ℝ) * ‖(spatialSecondFDerivL g).toBoundedContinuousFunction‖) :=
              mul_le_mul hsemi_le hlap_sup (norm_nonneg _) (norm_nonneg _)
          _ = (d : ℝ) * (‖valueHolderL halfNN_le_one g‖ *
                ‖(spatialSecondFDerivL g).toBoundedContinuousFunction‖) := by ring
          _ ≤ (d : ℝ) * ((1499 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * η * (‖g‖ + η)) :=
              mul_le_mul_of_nonneg_left hprod_step (Nat.cast_nonneg d)
          _ = (d : ℝ) * (1499 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * η * (‖g‖ + η) := by ring
  have h1' : ‖valueL g‖ * ‖lapG‖ ≤ (d : ℝ) * η * (‖g‖ + η) := by
    have hnn : 0 ≤ (d : ℝ) * η * η := by positivity
    linarith only [h1, hnn]
  calc ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (valueHolderL halfNN_le_one g) lapG‖
      ≤ ‖valueL g‖ * ‖lapG‖ +
          (nnHolderNorm halfNN ((valueHolderL halfNN_le_one g) : _ → _) : ℝ) *
            ‖lapG.toBoundedContinuousFunction‖ := hsplit
    _ ≤ (d : ℝ) * η * (‖g‖ + η) +
          (d : ℝ) * (1499 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * η * (‖g‖ + η) := add_le_add h1' h2
    _ = ((d : ℝ) * (1500 + 48 * (2 / τ) ^ (5 / 4 : ℝ))) * η * (‖g‖ + η) := by ring

private lemma grad_prod_small {τ η N D1 H1 : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hN : 0 < N)
    (hD10 : 0 ≤ D1) (hH10 : 0 ≤ H1)
    (hD1 : D1 ≤ 34 * η / (η / N) ^ (2 / 5 : ℝ) +
      2 * ((η / N) ^ (2 / 5 : ℝ)) ^ (3 / 2 : ℝ) * N)
    (hH1 : H1 ≤ 172 * η * ((η / N) ^ (2 / 5 : ℝ)) ^ (-(3 / 2 : ℝ)) +
      10 * (η / N) ^ (2 / 5 : ℝ) * N) :
    D1 * (D1 + 2 * H1) ≤ (14400 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * η * (N + η) := by
  let δ₀ : ℝ := (η / N) ^ (2 / 5 : ℝ)
  have ha : η / δ₀ = η ^ (3 / 5 : ℝ) * N ^ (2 / 5 : ℝ) := by
    dsimp [δ₀]
    rw [Real.div_rpow hη.le hN.le, div_div_eq_mul_div, div_eq_mul_inv,
      ← Real.rpow_neg hη.le, mul_comm (η * _) _, ← mul_assoc, mul_comm _ η,
      ← Real.rpow_one_add' hη.le (by norm_num)]
    norm_num
  have hb : δ₀ ^ (3 / 2 : ℝ) * N = η ^ (3 / 5 : ℝ) * N ^ (2 / 5 : ℝ) := by
    dsimp [δ₀]
    rw [← Real.rpow_mul (div_pos hη hN).le,
      Real.div_rpow hη.le hN.le, div_eq_mul_inv, ← Real.rpow_neg hN.le,
      mul_assoc, ← Real.rpow_add_one hN.ne']
    norm_num
  have hc : η * δ₀ ^ (-(3 / 2 : ℝ)) = η ^ (2 / 5 : ℝ) * N ^ (3 / 5 : ℝ) := by
    dsimp [δ₀]
    rw [← Real.rpow_mul (div_pos hη hN).le,
      Real.div_rpow hη.le hN.le, div_eq_mul_inv, ← Real.rpow_neg hN.le,
      ← mul_assoc, ← Real.rpow_one_add' hη.le (by norm_num)]
    norm_num
  have hd : δ₀ * N = η ^ (2 / 5 : ℝ) * N ^ (3 / 5 : ℝ) := by
    dsimp [δ₀]
    rw [Real.div_rpow hη.le hN.le, div_eq_mul_inv, ← Real.rpow_neg hN.le,
      mul_assoc, ← Real.rpow_add_one hN.ne']
    norm_num
  have hd1' : D1 ≤ 36 * (η ^ (3 / 5 : ℝ) * N ^ (2 / 5 : ℝ)) := by
    have h34 : 34 * η / δ₀ = 34 * (η / δ₀) := by ring
    linarith only [hD1, h34, ha, hb]
  have hh1' : H1 ≤ 182 * (η ^ (2 / 5 : ℝ) * N ^ (3 / 5 : ℝ)) := by
    have h172 : 172 * η * δ₀ ^ (-(3 / 2 : ℝ)) = 172 * (η * δ₀ ^ (-(3 / 2 : ℝ))) := by ring
    have h10 : 10 * δ₀ * N = 10 * (δ₀ * N) := by ring
    linarith only [hH1, h172, h10, hc, hd]
  have hprod1 : (η ^ (3 / 5 : ℝ) * N ^ (2 / 5 : ℝ)) *
      (η ^ (2 / 5 : ℝ) * N ^ (3 / 5 : ℝ)) = η * N := by
    calc (η ^ (3 / 5 : ℝ) * N ^ (2 / 5 : ℝ)) * (η ^ (2 / 5 : ℝ) * N ^ (3 / 5 : ℝ))
        = (η ^ (3 / 5 : ℝ) * η ^ (2 / 5 : ℝ)) * (N ^ (2 / 5 : ℝ) * N ^ (3 / 5 : ℝ)) := by ring
      _ = η ^ ((3 / 5 : ℝ) + 2 / 5) * N ^ ((2 / 5 : ℝ) + 3 / 5) := by
          rw [Real.rpow_add hη, Real.rpow_add hN]
      _ = η * N := by norm_num
  have hsq1 : (η ^ (3 / 5 : ℝ) * N ^ (2 / 5 : ℝ)) ^ 2 ≤ η * (N + η) := by
    have hy := young_one_fifth_four_fifths hη hN
    have heq : (η ^ (3 / 5 : ℝ) * N ^ (2 / 5 : ℝ)) ^ 2 =
        η * (η ^ (1 / 5 : ℝ) * N ^ (4 / 5 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (η ^ _), ← Real.rpow_mul hη.le,
        ← Real.rpow_natCast (N ^ _), ← Real.rpow_mul hN.le,
        ← mul_assoc, ← Real.rpow_one_add' hη.le (by norm_num)]
      norm_num
    rw [heq]
    nlinarith only [hy, hη]
  have hstep : D1 * (D1 + 2 * H1) ≤ 14400 * η * (N + η) := by
    calc D1 * (D1 + 2 * H1)
        ≤ (36 * (η ^ (3 / 5 : ℝ) * N ^ (2 / 5 : ℝ))) *
            (36 * (η ^ (3 / 5 : ℝ) * N ^ (2 / 5 : ℝ)) +
              2 * (182 * (η ^ (2 / 5 : ℝ) * N ^ (3 / 5 : ℝ)))) :=
          mul_le_mul hd1' (add_le_add hd1' (mul_le_mul_of_nonneg_left hh1' (by norm_num)))
            (by positivity) (by positivity)
      _ = 1296 * (η ^ (3 / 5 : ℝ) * N ^ (2 / 5 : ℝ)) ^ 2 +
            13104 * ((η ^ (3 / 5 : ℝ) * N ^ (2 / 5 : ℝ)) *
              (η ^ (2 / 5 : ℝ) * N ^ (3 / 5 : ℝ))) := by ring
      _ ≤ 1296 * (η * (N + η)) + 13104 * (η * N) := by
          rw [hprod1]; linarith only [hsq1]
      _ ≤ 14400 * η * (N + η) := by
          have hnn : 0 ≤ η * η := by positivity
          linarith only [hnn]
  have hextra : 0 ≤ 365 * (2 / τ) ^ (5 / 4 : ℝ) * η * (N + η) := by positivity
  have hsum : 14400 * η * (N + η) + 365 * (2 / τ) ^ (5 / 4 : ℝ) * η * (N + η) =
      (14400 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * η * (N + η) := by ring
  linarith only [hstep, hextra, hsum]

/-- Quadratic bound on `(∂ᵢ g)²` in `HolderSpace halfNN`. -/
lemma norm_gradSq_le {d : ℕ} {τ : ℝ} {hτ : 0 < τ}
    (g : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hτ)
    {η : ℝ} (hη0 : 0 ≤ η) (hg_val : ‖valueL g‖ ≤ η)
    (gi : HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin d)) 0 τ) ℝ)
    (hgi_sup : ‖gi.toBoundedContinuousFunction‖ ≤ ‖spatialFDerivL g‖)
    (hgi_semi : (nnHolderNorm halfNN
        (gi : slab (E := EuclideanSpace ℝ (Fin d)) 0 τ → ℝ) : ℝ) ≤
      (nnHolderNorm halfNN (spatialFDerivL g :
        slab (E := EuclideanSpace ℝ (Fin d)) 0 τ → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : ℝ)) :
    ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ gi gi‖ ≤
      (14400 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * η * (‖g‖ + η) := by
  have hsplit := norm_holder_mul_le_split gi gi
  have hgi_norm : ‖gi‖ = ‖gi.toBoundedContinuousFunction‖ +
      (nnHolderNorm halfNN (gi : slab (E := E d) 0 τ → ℝ) : ℝ) := by
    rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]
  have hmain_le : ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ gi gi‖ ≤
      ‖spatialFDerivL g‖ * (‖spatialFDerivL g‖ +
        2 * (nnHolderNorm halfNN (spatialFDerivL g : slab (E := E d) 0 τ → E d →L[ℝ] ℝ) : ℝ)) := by
    rw [hgi_norm] at hsplit
    have h1 : ‖gi.toBoundedContinuousFunction‖ *
          (‖gi.toBoundedContinuousFunction‖ +
            (nnHolderNorm halfNN (gi : slab (E := E d) 0 τ → ℝ) : ℝ)) +
        (nnHolderNorm halfNN (gi : slab (E := E d) 0 τ → ℝ) : ℝ) *
          ‖gi.toBoundedContinuousFunction‖ =
        ‖gi.toBoundedContinuousFunction‖ *
          (‖gi.toBoundedContinuousFunction‖ +
            2 * (nnHolderNorm halfNN (gi : slab (E := E d) 0 τ → ℝ) : ℝ)) := by ring
    rw [h1] at hsplit
    exact hsplit.trans (mul_le_mul hgi_sup (add_le_add hgi_sup
      (mul_le_mul_of_nonneg_left hgi_semi (by norm_num))) (by positivity) (norm_nonneg _))
  have hd1_le_g : ‖spatialFDerivL g‖ ≤ ‖g‖ := by
    rw [ParabolicC2HolderSpace.norm_def]
    linarith only [norm_nonneg (valueL g),
      norm_nonneg (spatialSecondFDerivL g).toBoundedContinuousFunction,
      norm_nonneg (timeDerivL g).toBoundedContinuousFunction,
      NNReal.coe_nonneg (nnHolderNorm halfNN
        ((spatialSecondFDerivL g).toBoundedContinuousFunction : _ → _)),
      NNReal.coe_nonneg (nnHolderNorm halfNN
        ((timeDerivL g).toBoundedContinuousFunction : _ → _))]
  rcases (norm_nonneg g).eq_or_lt with hg0 | hg_pos
  · have h0 : ‖spatialFDerivL g‖ = 0 := le_antisymm (hd1_le_g.trans_eq hg0.symm) (norm_nonneg _)
    rw [h0, zero_mul] at hmain_le
    exact hmain_le.trans (by positivity)
  · rcases hη0.eq_or_lt with rfl | hη_pos
    · have hv0 : ‖valueL g‖ = 0 := le_antisymm hg_val (norm_nonneg _)
      have hgv0 : g = 0 := by
        ext p
        have := (valueL g).norm_coe_le_norm p
        rw [hv0] at this
        simpa [valueL_apply] using norm_le_zero_iff.mp this
      subst hgv0
      simp at hg_pos
    · let δ₀ : ℝ := (η / ‖g‖) ^ (2 / 5 : ℝ)
      have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos (div_pos hη_pos hg_pos) _
      by_cases hsmall : 2 * δ₀ ^ 2 ≤ τ
      · have hd1 : ‖spatialFDerivL g‖ ≤ 34 * η / δ₀ + 2 * δ₀ ^ (3 / 2 : ℝ) * ‖g‖ :=
          (norm_spatialFDeriv_scale_le g hδ₀_pos).trans
            (add_le_add (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hg_val (by norm_num)) hδ₀_pos.le) le_rfl)
        have hh1 : (nnHolderNorm halfNN
              (spatialFDerivL g : slab (E := E d) 0 τ → E d →L[ℝ] ℝ) : ℝ) ≤
            172 * η * δ₀ ^ (-(3 / 2 : ℝ)) + 10 * δ₀ * ‖g‖ :=
          (nnHolderNorm_spatialFDeriv_scale_le g hδ₀_pos hsmall).trans
            (add_le_add (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hg_val (by norm_num)) (by positivity)) le_rfl)
        exact hmain_le.trans (grad_prod_small hτ hη_pos hg_pos (norm_nonneg _)
          (NNReal.coe_nonneg _) hd1 hh1)
      · have hpow_g := norm_le_of_rpow_gt_tau hτ hη_pos hg_pos (not_le.mp hsmall)
        let δ₁ : ℝ := min (Real.sqrt (τ / 2)) 1
        have hδ₁_pos : 0 < δ₁ := lt_min (Real.sqrt_pos.mpr (half_pos hτ)) one_pos
        have hδ₁_le1 : δ₁ ≤ 1 := min_le_right _ _
        have hδ₁_sq : 2 * δ₁ ^ 2 ≤ τ := by
          have hle : δ₁ ≤ Real.sqrt (τ / 2) := min_le_left _ _
          have hsq : δ₁ ^ 2 ≤ τ / 2 := by
            calc δ₁ ^ 2 ≤ (Real.sqrt (τ / 2)) ^ 2 := by nlinarith only [hδ₁_pos, hle]
              _ = τ / 2 := Real.sq_sqrt (half_pos hτ).le
          linarith only [hsq]
        have hh1 := nnHolderNorm_spatialFDeriv_scale_le g hδ₁_pos hδ₁_sq
        have hδ₁_neg : δ₁ ^ (-(3 / 2 : ℝ)) ≤ 1 + (2 / τ) ^ (5 / 4 : ℝ) := by
          have hinv : δ₁ ^ (-(3 / 2 : ℝ)) = (δ₁⁻¹) ^ (3 / 2 : ℝ) := by
            rw [Real.rpow_neg hδ₁_pos.le, Real.inv_rpow hδ₁_pos.le]
          rw [hinv]
          by_cases hcase : Real.sqrt (τ / 2) ≤ 1
          · dsimp [δ₁]; rw [min_eq_left hcase]
            have hsq_eq : (Real.sqrt (τ / 2))⁻¹ ^ (3 / 2 : ℝ) = (2 / τ) ^ (3 / 4 : ℝ) := by
              rw [Real.sqrt_eq_rpow, ← Real.inv_rpow (by positivity), inv_div,
                ← Real.rpow_mul (by positivity)]
              congr 1; norm_num
            rw [hsq_eq]
            have hge1 : 1 ≤ 2 / τ := by
              have hle1 : τ / 2 ≤ 1 := by
                have := mul_self_le_mul_self (Real.sqrt_nonneg _) hcase
                rwa [Real.mul_self_sqrt (half_pos hτ).le, mul_one] at this
              rw [one_le_div hτ]; linarith only [hle1]
            have hrp : (2 / τ) ^ (3 / 4 : ℝ) ≤ (2 / τ) ^ (5 / 4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
            linarith only [hrp]
          · dsimp [δ₁]; rw [min_eq_right (le_of_not_ge hcase), inv_one, Real.one_rpow]
            linarith only [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 / τ) (5 / 4 : ℝ)]
        have hh1' : (nnHolderNorm halfNN
              (spatialFDerivL g : slab (E := E d) 0 τ → E d →L[ℝ] ℝ) : ℝ) ≤
            172 * (1 + (2 / τ) ^ (5 / 4 : ℝ)) * η + 10 * ‖g‖ := by
          have ht1 : 172 * ‖valueL g‖ * δ₁ ^ (-(3 / 2 : ℝ)) ≤
              172 * (1 + (2 / τ) ^ (5 / 4 : ℝ)) * η := by
            calc 172 * ‖valueL g‖ * δ₁ ^ (-(3 / 2 : ℝ))
                ≤ 172 * η * (1 + (2 / τ) ^ (5 / 4 : ℝ)) := by gcongr
              _ = 172 * (1 + (2 / τ) ^ (5 / 4 : ℝ)) * η := by ring
          have ht2 : 10 * δ₁ * ‖g‖ ≤ 10 * ‖g‖ := by nlinarith only [hδ₁_le1, hg_pos]
          linarith only [hh1, ht1, ht2]
        calc ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ gi gi‖
            ≤ ‖spatialFDerivL g‖ * (‖spatialFDerivL g‖ +
                2 * (nnHolderNorm halfNN
                  (spatialFDerivL g : slab (E := E d) 0 τ → E d →L[ℝ] ℝ) : ℝ)) := hmain_le
          _ ≤ ‖g‖ * (‖g‖ + 2 * (172 * (1 + (2 / τ) ^ (5 / 4 : ℝ)) * η + 10 * ‖g‖)) :=
              mul_le_mul hd1_le_g
                (add_le_add hd1_le_g (mul_le_mul_of_nonneg_left hh1' (by norm_num)))
                (by positivity) hg_pos.le
          _ = 21 * ‖g‖ * ‖g‖ + 344 * (1 + (2 / τ) ^ (5 / 4 : ℝ)) * η * ‖g‖ := by ring
          _ ≤ 21 * ((2 / τ) ^ (5 / 4 : ℝ) * η) * ‖g‖ +
                344 * (1 + (2 / τ) ^ (5 / 4 : ℝ)) * η * ‖g‖ := by gcongr
          _ = (344 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * η * ‖g‖ := by ring
          _ ≤ (14400 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * η * (‖g‖ + η) := by
              have hp1 : 0 ≤ η * ‖g‖ := by positivity
              have hp2 : 0 ≤ (14400 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * η * η := by positivity
              have hdiff : (14400 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * η * (‖g‖ + η) -
                  (344 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * η * ‖g‖ =
                  14056 * (η * ‖g‖) + (14400 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * η * η := by ring
              linarith only [hp1, hp2, hdiff]


/-- Scale-invariant bound on `[g]_{1/2, par}` in `ParabolicC2HolderSpace halfNN`. -/
lemma nnHolderNorm_value_scale_le {d : ℕ} {τ : ℝ} {hτ : 0 < τ}
    (g : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hτ)
    {δ : ℝ} (hδ : 0 < δ) (hδτ : 2 * δ ^ 2 ≤ τ) :
    (nnHolderNorm halfNN (valueHolderL halfNN_le_one g :
        slab (E := EuclideanSpace ℝ (Fin d)) 0 τ → ℝ) : ℝ) ≤
      38 * ‖valueL g‖ * δ ^ (-(1 / 2 : ℝ)) + 3 * δ ^ 2 * ‖g‖ := by
  have hM0 : 0 ≤ ‖valueL g‖ := norm_nonneg _
  have hN : 0 ≤ ‖g‖ := norm_nonneg _
  have hM1 := norm_spatialFDeriv_scale_le g hδ
  have hMt : ‖(timeDerivL g).toBoundedContinuousFunction‖ ≤
      2 * ‖valueL g‖ / δ ^ 2 + δ ^ (1 / 2 : ℝ) * ‖g‖ := by
    have ht := g.norm_toBoundedContinuousFunction_timeDerivL_le hδ (by linarith)
    rw [halfNN_coe] at ht
    have hHt : (nnHolderNorm halfNN ((timeDerivL g).toBoundedContinuousFunction : _ → _) : ℝ) ≤
        ‖g‖ := by
      rw [ParabolicC2HolderSpace.norm_def]
      linarith [norm_nonneg (valueL g), norm_nonneg (spatialFDerivL g),
        norm_nonneg (spatialSecondFDerivL g).toBoundedContinuousFunction,
        norm_nonneg (timeDerivL g).toBoundedContinuousFunction,
        NNReal.coe_nonneg (nnHolderNorm halfNN
          ((spatialSecondFDerivL g).toBoundedContinuousFunction : _ → _))]
    calc ‖(timeDerivL g).toBoundedContinuousFunction‖
        ≤ 2 * ‖valueL g‖ / δ ^ 2 +
            (nnHolderNorm halfNN ((timeDerivL g).toBoundedContinuousFunction : _ → _) : ℝ) *
              δ ^ (1 / 2 : ℝ) := ht
      _ ≤ 2 * ‖valueL g‖ / δ ^ 2 + ‖g‖ * δ ^ (1 / 2 : ℝ) := by gcongr
      _ = 2 * ‖valueL g‖ / δ ^ 2 + δ ^ (1 / 2 : ℝ) * ‖g‖ := by ring
  have hK_nn : 0 ≤ 38 * ‖valueL g‖ * δ ^ (-(1 / 2 : ℝ)) + 3 * δ ^ 2 * ‖g‖ := by positivity
  have hH : HolderWith ⟨38 * ‖valueL g‖ * δ ^ (-(1 / 2 : ℝ)) + 3 * δ ^ 2 * ‖g‖, hK_nn⟩
      halfNN (valueHolderL halfNN_le_one g : slab (E := E d) 0 τ → ℝ) := by
    refine holderWith_of_dist_le_aux fun p q ↦ ?_
    rw [valueHolderL_apply, valueHolderL_apply, halfNN_coe, Real.dist_eq]
    by_cases hpq : dist p q ≤ δ
    · have hsp : dist (p : ParabolicSpaceTime (E d)).space (q : ParabolicSpaceTime (E d)).space ≤
          dist p q := by
        simpa [Subtype.dist_eq] using
          dist_space_le (p : ParabolicSpaceTime (E d)) (q : ParabolicSpaceTime (E d))
      have htm : |(p : ParabolicSpaceTime (E d)).time - (q : ParabolicSpaceTime (E d)).time| ≤
          (dist p q) ^ 2 := by
        have hs := sqrt_abs_time_sub_le_dist (p : ParabolicSpaceTime (E d))
          (q : ParabolicSpaceTime (E d))
        rw [← Subtype.dist_eq] at hs
        have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hs
        rwa [Real.mul_self_sqrt (abs_nonneg _), ← sq] at hsq
      set xp := (p : ParabolicSpaceTime (E d)).space
      set xq := (q : ParabolicSpaceTime (E d)).space
      set tp := slabTime p
      set tq := slabTime q
      have hsp_mv : |g (slabMk xp tp) - g (slabMk xq tp)| ≤ ‖spatialFDerivL g‖ * dist xp xq := by
        have hmv := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f := fun y ↦ g (slabMk y tp))
          (f' := fun y ↦ spatialFDerivL g (slabMk y tp))
          (fun y _ ↦ (g.hasSpatialFDerivAt tp y).hasFDerivWithinAt)
          (fun y _ ↦ (spatialFDerivL g).norm_coe_le_norm _)
          (Set.mem_univ xq) (Set.mem_univ xp)
        simpa [Real.norm_eq_abs, dist_eq_norm] using hmv
      have htm_mv : |g (slabMk xq tp) - g (slabMk xq tq)| ≤
          ‖(timeDerivL g).toBoundedContinuousFunction‖ * |(tp : ℝ) - (tq : ℝ)| := by
        have hmv := (convex_Icc (0 : ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := timeExtension hτ.le g xq)
          (f' := fun s ↦ timeDerivL g (slabMk xq (projIcc 0 τ hτ.le s)))
          (fun s hs ↦ by
            simpa only [projIcc_of_mem hτ.le hs] using g.hasTimeDerivWithinAt xq ⟨s, hs⟩)
          (fun s _ ↦ by
            simpa only [HolderSpace.toBoundedContinuousFunction_apply] using
              (timeDerivL g).toBoundedContinuousFunction.norm_coe_le_norm _)
          tq.2 tp.2
        simpa [timeExtension_of_mem, Real.norm_eq_abs] using hmv
      have htri : |g p - g q| ≤ ‖spatialFDerivL g‖ * dist p q +
          ‖(timeDerivL g).toBoundedContinuousFunction‖ * (dist p q) ^ 2 := by
        have h1 : g p - g q =
            (g (slabMk xp tp) - g (slabMk xq tp)) + (g (slabMk xq tp) - g (slabMk xq tq)) := by
          simp only [xp, xq, tp, tq, slabMk_space_slabTime]; ring
        rw [h1]
        have habs := abs_add_le (g (slabMk xp tp) - g (slabMk xq tp))
          (g (slabMk xq tp) - g (slabMk xq tq))
        have h1' : ‖spatialFDerivL g‖ * dist xp xq ≤ ‖spatialFDerivL g‖ * dist p q :=
          mul_le_mul_of_nonneg_left hsp (norm_nonneg _)
        have htm' : |(tp : ℝ) - (tq : ℝ)| ≤ (dist p q) ^ 2 := by
          simpa [tp, tq] using htm
        have h2' : ‖(timeDerivL g).toBoundedContinuousFunction‖ * |(tp : ℝ) - (tq : ℝ)| ≤
            ‖(timeDerivL g).toBoundedContinuousFunction‖ * (dist p q) ^ 2 :=
          mul_le_mul_of_nonneg_left htm' (norm_nonneg _)
        linarith
      by_cases hd0 : dist p q = 0
      · have hpq_eq : p = q := dist_eq_zero.mp hd0
        simp [hpq_eq]
      · have hd_pos : 0 < dist p q := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
        have hd_half : (dist p q) ^ (1 / 2 : ℝ) ≤ δ ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hd_pos.le hpq (by positivity)
        have hd_three_half : (dist p q) ^ (3 / 2 : ℝ) ≤ δ ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hd_pos.le hpq (by positivity)
        have hd_split1 : dist p q = (dist p q) ^ (1 / 2 : ℝ) * (dist p q) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hd_pos]; norm_num
        have hd_split2 : (dist p q) ^ 2 = (dist p q) ^ (3 / 2 : ℝ) * (dist p q) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast (dist p q) 2, ← Real.rpow_add hd_pos]; norm_num
        have hpow1 : δ⁻¹ * δ ^ (1 / 2 : ℝ) = δ ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_neg_one δ, ← Real.rpow_add hδ]; norm_num
        have hpow2 : δ ^ (3 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) = δ ^ 2 := by
          rw [← Real.rpow_add hδ]; norm_num
        have hpow3 : (δ ^ 2)⁻¹ * δ ^ (3 / 2 : ℝ) = δ ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast δ 2, ← Real.rpow_neg hδ.le, ← Real.rpow_add hδ]; norm_num
        have hpow4 : δ ^ (1 / 2 : ℝ) * δ ^ (3 / 2 : ℝ) = δ ^ 2 := by
          rw [← Real.rpow_add hδ]; norm_num
        have hcoef1 : ‖spatialFDerivL g‖ * δ ^ (1 / 2 : ℝ) ≤
            34 * ‖valueL g‖ * δ ^ (-(1 / 2 : ℝ)) + 2 * δ ^ 2 * ‖g‖ := by
          calc ‖spatialFDerivL g‖ * δ ^ (1 / 2 : ℝ)
              ≤ (34 * ‖valueL g‖ / δ + 2 * δ ^ (3 / 2 : ℝ) * ‖g‖) * δ ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right hM1 (by positivity)
            _ = 34 * ‖valueL g‖ * (δ⁻¹ * δ ^ (1 / 2 : ℝ)) +
                  2 * (δ ^ (3 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) * ‖g‖ := by
                rw [div_eq_mul_inv]; ring
            _ = 34 * ‖valueL g‖ * δ ^ (-(1 / 2 : ℝ)) + 2 * δ ^ 2 * ‖g‖ := by rw [hpow1, hpow2]
        have hcoef2 : ‖(timeDerivL g).toBoundedContinuousFunction‖ * δ ^ (3 / 2 : ℝ) ≤
            2 * ‖valueL g‖ * δ ^ (-(1 / 2 : ℝ)) + δ ^ 2 * ‖g‖ := by
          calc ‖(timeDerivL g).toBoundedContinuousFunction‖ * δ ^ (3 / 2 : ℝ)
              ≤ (2 * ‖valueL g‖ / δ ^ 2 + δ ^ (1 / 2 : ℝ) * ‖g‖) * δ ^ (3 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right hMt (by positivity)
            _ = 2 * ‖valueL g‖ * ((δ ^ 2)⁻¹ * δ ^ (3 / 2 : ℝ)) +
                  (δ ^ (1 / 2 : ℝ) * δ ^ (3 / 2 : ℝ)) * ‖g‖ := by
                rw [div_eq_mul_inv]; ring
            _ = 2 * ‖valueL g‖ * δ ^ (-(1 / 2 : ℝ)) + δ ^ 2 * ‖g‖ := by rw [hpow3, hpow4]
        calc |g p - g q|
            ≤ ‖spatialFDerivL g‖ * dist p q +
                ‖(timeDerivL g).toBoundedContinuousFunction‖ * (dist p q) ^ 2 := htri
          _ = (‖spatialFDerivL g‖ * (dist p q) ^ (1 / 2 : ℝ) +
                ‖(timeDerivL g).toBoundedContinuousFunction‖ * (dist p q) ^ (3 / 2 : ℝ)) *
                (dist p q) ^ (1 / 2 : ℝ) := by
              rw [add_mul, mul_assoc, mul_assoc, ← hd_split1, ← hd_split2]
          _ ≤ (‖spatialFDerivL g‖ * δ ^ (1 / 2 : ℝ) +
                ‖(timeDerivL g).toBoundedContinuousFunction‖ * δ ^ (3 / 2 : ℝ)) *
                (dist p q) ^ (1 / 2 : ℝ) := by
              gcongr
          _ ≤ (38 * ‖valueL g‖ * δ ^ (-(1 / 2 : ℝ)) + 3 * δ ^ 2 * ‖g‖) *
                (dist p q) ^ (1 / 2 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hnonneg : 0 ≤ 2 * ‖valueL g‖ * δ ^ (-(1 / 2 : ℝ)) := by positivity
              linarith
    · have hgt : δ < dist p q := not_le.mp hpq
      have hpow_le : δ ^ (1 / 2 : ℝ) ≤ (dist p q) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hδ.le hgt.le (by positivity)
      have h1 : |g p - g q| ≤ 2 * ‖valueL g‖ := by
        have hp : |g p| ≤ ‖valueL g‖ := by
          simpa [Real.norm_eq_abs] using (valueL g).norm_coe_le_norm p
        have hq : |g q| ≤ ‖valueL g‖ := by
          simpa [Real.norm_eq_abs] using (valueL g).norm_coe_le_norm q
        linarith [abs_sub (g p) (g q)]
      have hinv : δ ^ (-(1 / 2 : ℝ)) * δ ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hδ]; norm_num
      have hnonneg1 : 0 ≤ 36 * ‖valueL g‖ * δ ^ (-(1 / 2 : ℝ)) := by positivity
      have hnonneg2 : 0 ≤ 3 * δ ^ 2 * ‖g‖ := by positivity
      calc |g p - g q| ≤ 2 * ‖valueL g‖ := h1
        _ = (2 * ‖valueL g‖ * δ ^ (-(1 / 2 : ℝ))) * δ ^ (1 / 2 : ℝ) := by
            rw [mul_assoc, hinv, mul_one]
        _ ≤ (2 * ‖valueL g‖ * δ ^ (-(1 / 2 : ℝ))) * (dist p q) ^ (1 / 2 : ℝ) := by
            gcongr
        _ ≤ (38 * ‖valueL g‖ * δ ^ (-(1 / 2 : ℝ)) + 3 * δ ^ 2 * ‖g‖) *
              (dist p q) ^ (1 / 2 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith
  exact_mod_cast hH.nnholderNorm_le


end PaperLib.PorousMedium
