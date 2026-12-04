/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.DispersiveStrichartz.WaveEnergy
public import PaperLib.Analysis.Wave.MovingConeCutoff

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Backward Light-Cone Energy Monotonicity and Finite Speed of Propagation for Classical Waves

This module formalizes backward light-cone energy dissipation and finite speed of propagation for
classical `C³` solutions of the linear wave equation on finite-dimensional real inner product
spaces:

* `PDE.DispersiveStrichartz.waveConeCutoffEnergy`: smooth moving-cone localized wave energy
  `∫ x, χ(t, x) * waveEnergyDensity u t x ∂μ`.
* `PDE.DispersiveStrichartz.hasDerivAt_waveConeCutoffEnergy_le_zero`: differential energy
  dissipation along shrinking cones (`d/dt E_cone(t) ≤ 0`) without global spatial support
  assumptions.
* `PDE.DispersiveStrichartz.wave_lightCone_energy_antitone`: backward light-cone energy
  monotonicity `waveBallEnergy μ u x₀ (R - t) t ≤ waveBallEnergy μ u x₀ R 0`.
* `PDE.DispersiveStrichartz.wave_finiteSpeed_lightCone_vanishing` and
  `PDE.DispersiveStrichartz.wave_finiteSpeed_closedBall_vanishing`: finite speed of propagation
  vanishing on open and closed backward light cones up to the cone tip.
* `PDE.DispersiveStrichartz.wave_finiteSpeed_uniqueness`: local uniqueness in backward light cones.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace PDE.DispersiveStrichartz

section ConeEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Smooth moving-cone localized wave energy `∫ x, χ(t, x) * waveEnergyDensity u t x ∂μ`. -/
def waveConeCutoffEnergy [MeasurableSpace E] (μ : Measure E) (u : ℝ → E → ℝ)
    (x₀ : E) (R δ t : ℝ) : ℝ :=
  ∫ x, HyperbolicWave.movingConeCutoff x₀ R δ t x * waveEnergyDensity u t x ∂μ

/-- Definitional unfolding of `PDE.DispersiveStrichartz.waveConeCutoffEnergy`. -/
theorem waveConeCutoffEnergy_def [MeasurableSpace E] (μ : Measure E) (u : ℝ → E → ℝ)
    (x₀ : E) (R δ t : ℝ) :
    waveConeCutoffEnergy μ u x₀ R δ t =
      ∫ x, HyperbolicWave.movingConeCutoff x₀ R δ t x * waveEnergyDensity u t x ∂μ := by
  rfl

/-- Pointwise nonnegativity of the smooth moving-cone localized wave energy `0 ≤ E_cone(t)`. -/
theorem waveConeCutoffEnergy_nonneg [MeasurableSpace E] (μ : Measure E) (u : ℝ → E → ℝ)
    (x₀ : E) (R δ t : ℝ) :
    0 ≤ waveConeCutoffEnergy μ u x₀ R δ t :=
  integral_nonneg fun x ↦ mul_nonneg (HyperbolicWave.movingConeCutoff_nonneg x₀ R δ t x)
    (waveEnergyDensity_nonneg u t x)

/-- Smooth moving-cone localized wave energy of the zero field vanishes identically. -/
@[simp]
theorem waveConeCutoffEnergy_zero [MeasurableSpace E] (μ : Measure E)
    (x₀ : E) (R δ t : ℝ) :
    waveConeCutoffEnergy μ (0 : ℝ → E → ℝ) x₀ R δ t = 0 := by
  simp [waveConeCutoffEnergy_def]

/-- Quadratic scaling of the smooth moving-cone localized wave energy
`E_cone(c • u; t) = c^2 * E_cone(u; t)`. -/
@[simp]
theorem waveConeCutoffEnergy_const_smul [MeasurableSpace E] (μ : Measure E) (c : ℝ)
    (u : ℝ → E → ℝ) (x₀ : E) (R δ t : ℝ) :
    waveConeCutoffEnergy μ (c • u) x₀ R δ t = c ^ 2 * waveConeCutoffEnergy μ u x₀ R δ t := by
  simp only [waveConeCutoffEnergy_def, waveEnergyDensity_const_smul]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

/-- Negation invariance of the smooth moving-cone localized wave energy
`E_cone(-u; t) = E_cone(u; t)`. -/
@[simp]
theorem waveConeCutoffEnergy_neg [MeasurableSpace E] (μ : Measure E) (u : ℝ → E → ℝ)
    (x₀ : E) (R δ t : ℝ) :
    waveConeCutoffEnergy μ (-u) x₀ R δ t = waveConeCutoffEnergy μ u x₀ R δ t := by
  simp only [waveConeCutoffEnergy_def, waveEnergyDensity_neg]

end ConeEnergy

section FiniteSpeed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def restrictSpatialCLMCone (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (ℝ × F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ F (ℝ × F) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ F)

@[simp]
private lemma restrictSpatialCLMCone_apply (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ × F →L[ℝ] ℝ) :
    restrictSpatialCLMCone F L = L.comp (ContinuousLinearMap.inr ℝ ℝ F) := rfl

omit [FiniteDimensional ℝ E] in
private lemma hasDerivAt_pair_left_cone (t : ℝ) (x : E) :
    HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t x)

omit [FiniteDimensional ℝ E] in
private lemma hasFDerivAt_pair_right_cone (t : ℝ) (x : E) :
    HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
  (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)

omit [FiniteDimensional ℝ E] in
private lemma hasDerivAt_timeDeriv_cone {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ u s x) (timeDeriv u t x) t := by
  have hd : HasDerivAt (Function.uncurry u ∘ fun s : ℝ ↦ (s, x))
      (fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) t :=
    (hu.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pair_left_cone t x)
  have hd' : HasDerivAt (fun s ↦ u s x)
      (fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) t := hd
  rw [timeDeriv_def, hd'.deriv]
  exact hd'

omit [FiniteDimensional ℝ E] in
private lemma timeDeriv_eq_fderiv_uncurry_cone {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (t : ℝ) (x : E) :
    timeDeriv u t x = fderiv ℝ (Function.uncurry u) (t, x) (1, 0) := by
  have hd : HasDerivAt (Function.uncurry u ∘ fun s : ℝ ↦ (s, x))
      (fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) t :=
    (hu.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pair_left_cone t x)
  exact (hasDerivAt_timeDeriv_cone hu t x).unique hd

omit [FiniteDimensional ℝ E] in
private lemma contDiff_timeDeriv_cone {n : ℕ∞} {m : WithTop ℕ∞} {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ m (Function.uncurry u)) (hn : (n : WithTop ℕ∞) + 1 ≤ m) :
    ContDiff ℝ n (Function.uncurry (timeDeriv u)) := by
  have hm1 : (1 : WithTop ℕ∞) ≤ m := le_trans (by simp) hn
  have heq : Function.uncurry (timeDeriv u) =
      fun p : ℝ × E ↦ fderiv ℝ (Function.uncurry u) p (1, 0) := by
    ext ⟨t, x⟩
    exact timeDeriv_eq_fderiv_uncurry_cone (hu.of_le hm1) t x
  rw [heq]
  exact (hu.fderiv_right hn).clm_apply contDiff_const

omit [FiniteDimensional ℝ E] in
private lemma hasDerivAt_timeSecondDeriv_cone {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ timeDeriv u s x) (timeSecondDeriv u t x) t :=
  hasDerivAt_timeDeriv_cone (contDiff_timeDeriv_cone (n := 1) hu (by norm_num)) t x

omit [FiniteDimensional ℝ E] in
private lemma contDiff_timeSecondDeriv_cone {n : ℕ∞} {m : WithTop ℕ∞} {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ m (Function.uncurry u)) (hn : (n : WithTop ℕ∞) + 2 ≤ m) :
    ContDiff ℝ n (Function.uncurry (timeSecondDeriv u)) :=
  contDiff_timeDeriv_cone (contDiff_timeDeriv_cone (n := n + 1) hu
    (by convert hn using 1; norm_num [add_assoc])) (by simp)

omit [FiniteDimensional ℝ E] in
private lemma contDiff_spatial_slice_cone {n : WithTop ℕ∞} {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (t : ℝ) :
    ContDiff ℝ n (u t) :=
  hu.comp (contDiff_const.prodMk contDiff_id)

omit [FiniteDimensional ℝ E] in
private lemma fderiv_spatial_slice_cone {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (t : ℝ) (x : E) :
    fderiv ℝ (u t) x = restrictSpatialCLMCone E (fderiv ℝ (Function.uncurry u) (t, x)) := by
  rw [restrictSpatialCLMCone_apply]
  exact ((hu.differentiable one_ne_zero (t, x)).hasFDerivAt.comp x
    (hasFDerivAt_pair_right_cone t x)).fderiv

private lemma contDiff_spatialGradient_cone {n : ℕ∞} {m : WithTop ℕ∞} {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ m (Function.uncurry u)) (hn : (n : WithTop ℕ∞) + 1 ≤ m) :
    ContDiff ℝ n (fun p : ℝ × E ↦ ∇ (u p.1) p.2) := by
  have hm1 : (1 : WithTop ℕ∞) ≤ m := le_trans (by simp) hn
  have heq : (fun p : ℝ × E ↦ ∇ (u p.1) p.2) =
      fun p : ℝ × E ↦ (InnerProductSpace.toDual ℝ E).symm
        (restrictSpatialCLMCone E (fderiv ℝ (Function.uncurry u) p)) := by
    ext ⟨t, x⟩
    rw [gradient, fderiv_spatial_slice_cone (hu.of_le hm1) t x]
  rw [heq]
  simpa only [Function.comp_def] using
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp
      ((restrictSpatialCLMCone E).contDiff.comp (hu.fderiv_right hn))

private lemma hasDerivAt_spatialGradient_cone {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ ∇ (u s) x) (∇ (timeDeriv u t) x) t := by
  let U := Function.uncurry u
  have hu1 : ContDiff ℝ 1 (fderiv ℝ U) := hu.fderiv_right (m := 1) (by norm_num)
  have hDf : HasDerivAt (fderiv ℝ U ∘ fun s : ℝ ↦ (s, x))
      (fderiv ℝ (fderiv ℝ U) (t, x) (1, 0)) t :=
    (hu1.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pair_left_cone t x)
  let Φ : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  let L : (ℝ × E →L[ℝ] ℝ) →L[ℝ] E := Φ.comp (restrictSpatialCLMCone E)
  have hG : HasDerivAt (fun s ↦ ∇ (u s) x) (L (fderiv ℝ (fderiv ℝ U) (t, x) (1, 0))) t := by
    have heq : (fun s ↦ ∇ (u s) x) = fun s ↦ L (fderiv ℝ U (s, x)) := by
      ext s
      have hs := fderiv_spatial_slice_cone (hu.of_le (m := 1) (by norm_num)) s x
      dsimp only [L, Φ, U]
      rw [gradient, ContinuousLinearMap.coe_comp, Function.comp_apply, hs]; rfl
    rw [heq]
    exact L.hasFDerivAt.comp_hasDerivAt t hDf (l := L) (f := fun s ↦ fderiv ℝ U (s, x))
  have hcomm : restrictSpatialCLMCone E (fderiv ℝ (fderiv ℝ U) (t, x) (1, 0)) =
      fderiv ℝ (timeDeriv u t) x := by
    ext v
    have hdt : ContDiff ℝ 1 (Function.uncurry (timeDeriv u)) :=
      contDiff_timeDeriv_cone (n := 1) hu (by norm_num)
    have heq_dt : Function.uncurry (timeDeriv u) = fun q : ℝ × E ↦ fderiv ℝ U q (1, 0) := by
      ext ⟨s, y⟩
      exact timeDeriv_eq_fderiv_uncurry_cone (hu.of_le (m := 1) (by norm_num)) s y
    rw [fderiv_spatial_slice_cone hdt t x, restrictSpatialCLMCone_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, heq_dt]
    change (fderiv ℝ (fderiv ℝ U) (t, x) (1, 0)) (0, v) =
      (fderiv ℝ (fun q : ℝ × E ↦ fderiv ℝ U q (1, 0)) (t, x)) (0, v)
    rw [TauCeti.fderiv_clm_apply_const_apply (hu1.differentiable one_ne_zero (t, x)) (1, 0) (0, v)]
    exact (hu.contDiffAt (x := (t, x)).isSymmSndFDerivAt (by simp)).eq (1, 0) (0, v)
  have hLeq : L (fderiv ℝ (fderiv ℝ U) (t, x) (1, 0)) = ∇ (timeDeriv u t) x := by
    simp [L, Φ, hcomm, gradient]
  rwa [hLeq] at hG

private lemma continuous_waveEnergyDensity_cone {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    Continuous (fun p : ℝ × E ↦ waveEnergyDensity u p.1 p.2) := by
  simp only [waveEnergyDensity_def]
  exact continuous_const.mul
    (((contDiff_timeDeriv_cone (n := 1) hu (by norm_num)).continuous.pow 2).add
      ((contDiff_spatialGradient_cone (n := 1) hu (by norm_num)).continuous.norm.pow 2))

private lemma hasDerivAt_waveEnergyDensity_cone {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ waveEnergyDensity u s x)
      (timeDeriv u t x * timeSecondDeriv u t x +
        ⟪∇ (u t) x, ∇ (timeDeriv u t) x⟫_ℝ) t := by
  have h1 := (hasDerivAt_timeSecondDeriv_cone hu t x).pow 2
  have h2 := (hasDerivAt_spatialGradient_cone hu t x).inner ℝ
    (hasDerivAt_spatialGradient_cone hu t x)
  refine ((h1.add h2).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · simp only [waveEnergyDensity_def, Pi.add_apply, Pi.pow_apply, real_inner_self_eq_norm_sq]
  · rw [real_inner_comm (∇ (timeDeriv u t) x) (∇ (u t) x)]; ring

private lemma exists_bound_on_compact_prod_cone {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {K : Set Y} (hS : IsCompact S) (hS_ne : S.Nonempty) (hK : IsCompact K)
    {f : X → Y → ℝ} (hf : ContinuousOn (fun p : X × Y ↦ f p.1 p.2) (S ×ˢ K)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ S, ∀ x ∈ K, ‖f s x‖ ≤ B := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, le_rfl, fun _ _ _ hx ↦ hx.elim⟩
  · obtain ⟨p, _, hp⟩ :=
      (hS.prod hK).exists_isMaxOn ⟨(hS_ne.some, hK_ne.some), hS_ne.some_mem, hK_ne.some_mem⟩ hf.norm
    exact ⟨max 0 ‖f p.1 p.2‖, le_max_left _ _, fun s hs x hx ↦
      (hp (⟨hs, hx⟩ : (s, x) ∈ S ×ˢ K)).trans (le_max_right _ _)⟩

/-- Smooth moving-cone localized wave energy is bounded above by the sharp open-ball wave energy
`E_cone(t) ≤ E(B(x₀, R - t); t)`. -/
theorem waveConeCutoffEnergy_le_waveBallEnergy [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x₀ : E) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    waveConeCutoffEnergy μ u x₀ R δ t ≤ waveBallEnergy μ u x₀ (R - t) t := by
  rw [waveConeCutoffEnergy_def, waveBallEnergy_def, ← integral_indicator measurableSet_ball]
  have hcont : Continuous (waveEnergyDensity u t) :=
    (continuous_waveEnergyDensity_cone hu).comp (continuous_const.prodMk continuous_id)
  have hint_ball : Integrable ((Metric.ball x₀ (R - t)).indicator (waveEnergyDensity u t)) μ :=
    ((hcont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ (R - t))).mono_set
      ball_subset_closedBall).integrable_indicator measurableSet_ball
  have hint_cut : Integrable
      (fun x ↦ HyperbolicWave.movingConeCutoff x₀ R δ t x * waveEnergyDensity u t x) μ :=
    ((HyperbolicWave.continuous_movingConeCutoff x₀ R δ t).mul
      hcont).integrable_of_hasCompactSupport
      (HyperbolicWave.hasCompactSupport_movingConeCutoff x₀ R hδ t).mul_right
  refine integral_mono hint_cut hint_ball fun x ↦ ?_
  by_cases hx : x ∈ Metric.ball x₀ (R - t)
  · simp only [indicator_of_mem hx]
    exact mul_le_of_le_one_left (waveEnergyDensity_nonneg u t x)
      (HyperbolicWave.movingConeCutoff_le_one x₀ R δ t x)
  · simp only [indicator_of_notMem hx]
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
    rw [HyperbolicWave.movingConeCutoff_eq_zero_of_le x₀ R hδ hx, zero_mul]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma hasDerivAt_movingConeCutoff_pt (x₀ : E) (R δ : ℝ) (x : E) (t : ℝ) :
    HasDerivAt (fun s ↦ HyperbolicWave.movingConeCutoff x₀ R δ s x)
      (HyperbolicWave.movingConeCutoffTimeDeriv x₀ R δ t x) t := by
  have hlin : HasDerivAt (fun τ ↦ (R - τ - ‖x - x₀‖) / δ) (-(δ⁻¹)) t := by
    have h1 : HasDerivAt (fun τ ↦ R - τ - ‖x - x₀‖) (-1) t := by
      have hsub := ((hasDerivAt_const t R).sub (hasDerivAt_id t)).sub_const ‖x - x₀‖
      simpa only [Pi.sub_apply, id_eq, zero_sub] using hsub
    simpa only [neg_div, one_div] using h1.div_const δ
  have hcomp : HasDerivAt (Real.smoothTransition ∘ fun s ↦ (R - s - ‖x - x₀‖) / δ)
      (deriv Real.smoothTransition ((R - t - ‖x - x₀‖) / δ) * (-(δ⁻¹))) t :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      ((R - t - ‖x - x₀‖) / δ)).hasDerivAt.comp t hlin
  simpa only [Function.comp_def, mul_comm, HyperbolicWave.movingConeCutoff_def,
    HyperbolicWave.movingConeCutoffTimeDeriv_def] using hcomp

private lemma gradient_mul_eq {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x : E) :
    ∇ (fun y ↦ f y * g y) x = f x • ∇ g x + g x • ∇ f x := by
  rw [gradient]
  have hfd : fderiv ℝ (fun y ↦ f y * g y) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    ((hf x).hasFDerivAt.mul (hg x).hasFDerivAt).fderiv
  rw [hfd, map_add, map_smul, map_smul, gradient, gradient]

/-- **Backward light-cone energy dissipation**: for any `C³` function `u` (with NO global spatial
support assumption) satisfying `□ u(t, ·) = 0` on `Metric.ball x₀ (R - t)` and `0 < δ < R - t`,
the smooth cone-localized energy `waveConeCutoffEnergy μ u x₀ R δ` has nonpositive derivative
at `t`. -/
theorem hasDerivAt_waveConeCutoffEnergy_le_zero [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) {x₀ : E} {R δ t : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < R - t)
    (hwave : ∀ x ∈ Metric.ball x₀ (R - t), waveOperator u t x = 0) :
    ∃ d : ℝ, HasDerivAt (waveConeCutoffEnergy μ u x₀ R δ) d t ∧ d ≤ 0 := by
  let η : ℝ := (R - t - δ) / 4
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  let K : Set E := Metric.closedBall x₀ (R - t + η)
  have hK : IsCompact K := isCompact_closedBall x₀ (R - t + η)
  let F : ℝ → E → ℝ := fun s x ↦
    HyperbolicWave.movingConeCutoff x₀ R δ s x * waveEnergyDensity u s x
  let F' : ℝ → E → ℝ := fun s x ↦
    HyperbolicWave.movingConeCutoffTimeDeriv x₀ R δ s x * waveEnergyDensity u s x +
      HyperbolicWave.movingConeCutoff x₀ R δ s x *
        (timeDeriv u s x * timeSecondDeriv u s x + ⟪∇ (u s) x, ∇ (timeDeriv u s) x⟫_ℝ)
  have harg_cont : Continuous (fun p : ℝ × E ↦ (R - p.1 - ‖p.2 - x₀‖) / δ) :=
    (((continuous_const (y := R)).sub continuous_fst).sub
      (continuous_snd.sub (continuous_const (y := x₀))).norm).div_const δ
  have hχ_cont : Continuous (fun p : ℝ × E ↦ HyperbolicWave.movingConeCutoff x₀ R δ p.1 p.2) := by
    have heq : (fun p : ℝ × E ↦ HyperbolicWave.movingConeCutoff x₀ R δ p.1 p.2) =
        fun p : ℝ × E ↦ Real.smoothTransition ((R - p.1 - ‖p.2 - x₀‖) / δ) :=
      funext fun p ↦ HyperbolicWave.movingConeCutoff_def x₀ R δ p.1 p.2
    rw [heq]
    exact Real.smoothTransition.continuous.comp harg_cont
  have hχ'_cont :
      Continuous (fun p : ℝ × E ↦ HyperbolicWave.movingConeCutoffTimeDeriv x₀ R δ p.1 p.2) := by
    have heq : (fun p : ℝ × E ↦ HyperbolicWave.movingConeCutoffTimeDeriv x₀ R δ p.1 p.2) =
        fun p : ℝ × E ↦ -(δ⁻¹) * deriv Real.smoothTransition ((R - p.1 - ‖p.2 - x₀‖) / δ) :=
      funext fun p ↦ HyperbolicWave.movingConeCutoffTimeDeriv_def x₀ R δ p.1 p.2
    rw [heq]
    exact continuous_const.mul
      ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl |>.comp harg_cont)
  have hE_cont : Continuous (fun p : ℝ × E ↦ waveEnergyDensity u p.1 p.2) :=
    continuous_waveEnergyDensity_cone (hu.of_le (m := 2) (by norm_num))
  have hdt2 := contDiff_timeDeriv_cone (n := 2) hu (by norm_num)
  have hE'_cont : Continuous (fun p : ℝ × E ↦
      timeDeriv u p.1 p.2 * timeSecondDeriv u p.1 p.2 +
        ⟪∇ (u p.1) p.2, ∇ (timeDeriv u p.1) p.2⟫_ℝ) :=
    (hdt2.continuous.mul (contDiff_timeSecondDeriv_cone (n := 1) hu (by norm_num)).continuous).add
      ((contDiff_spatialGradient_cone (n := 2) hu (by norm_num)).continuous.inner
        (contDiff_spatialGradient_cone (n := 1) hdt2 (by norm_num)).continuous)
  have hF_cont : Continuous (fun p : ℝ × E ↦ F p.1 p.2) := hχ_cont.mul hE_cont
  have hF'_cont : Continuous (fun p : ℝ × E ↦ F' p.1 p.2) :=
    (hχ'_cont.mul hE_cont).add (hχ_cont.mul hE'_cont)
  have hvanish : ∀ s ∈ Metric.closedBall t η, ∀ x ∉ K, F s x = 0 ∧ F' s x = 0 := by
    intro s hs x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff] at hs
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
    simp [F, F',
      HyperbolicWave.movingConeCutoff_eq_zero_of_le x₀ R hδ_pos (by linarith : R - s ≤ ‖x - x₀‖),
      HyperbolicWave.movingConeCutoffTimeDeriv_eq_zero_of_lt x₀ R hδ_pos
        (by linarith : R - s < ‖x - x₀‖)]
  obtain ⟨B, _, hB⟩ := exists_bound_on_compact_prod_cone (isCompact_closedBall t η)
    ⟨t, Metric.mem_closedBall_self hη_pos.le⟩ hK hF'_cont.continuousOn
  let bound : E → ℝ := K.indicator fun _ ↦ B
  have hbound_int : Integrable bound μ :=
    (integrableOn_const hK.measure_ne_top).integrable_indicator hK.measurableSet
  have hF_supp : HasCompactSupport (F t) :=
    HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
      by_contra fun hxn ↦ hx (hvanish t (Metric.mem_closedBall_self hη_pos.le) x hxn).1
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.closedBall_mem_nhds t hη_pos)
    (Eventually.of_forall fun s ↦
      (hF_cont.comp (continuous_const (y := s) |>.prodMk continuous_id)).aestronglyMeasurable)
    ((hF_cont.comp (continuous_const (y :=
      t) |>.prodMk continuous_id)).integrable_of_hasCompactSupport
      hF_supp)
    (hF'_cont.comp (continuous_const (y := t) |>.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun x s hs ↦ by
      by_cases hx : x ∈ K
      · simp only [bound, indicator_of_mem hx]; exact hB s hs x hx
      · simp only [bound, indicator_of_notMem hx, (hvanish s hs x hx).2, norm_zero, le_refl])
    hbound_int
    (Eventually.of_forall fun x s _ ↦
      (hasDerivAt_movingConeCutoff_pt x₀ R δ x s).mul
        (hasDerivAt_waveEnergyDensity_cone (hu.of_le (m := 2) (by norm_num)) s x))).2
  refine ⟨∫ x, F' t x ∂μ,
    hparam.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ waveConeCutoffEnergy_def μ u x₀ R δ s),
    ?_⟩
  let χ : E → ℝ := HyperbolicWave.movingConeCutoff x₀ R δ t
  have hχ_cd : ContDiff ℝ 1 χ := HyperbolicWave.contDiff_movingConeCutoff x₀ R hδ_pos hδ_lt
  have hχ_supp : HasCompactSupport χ :=
    HyperbolicWave.hasCompactSupport_movingConeCutoff x₀ R hδ_pos t
  have hdt_cd : ContDiff ℝ 1 (timeDeriv u t) := contDiff_spatial_slice_cone (hdt2.of_le (m :=
    1) (by norm_num)) t
  have hut_cd : ContDiff ℝ 2 (u t) :=
    contDiff_spatial_slice_cone (hu.of_le (m := 2) (by norm_num)) t
  let v : E → ℝ := fun x ↦ χ x * timeDeriv u t x
  have hv_cd : ContDiff ℝ 1 v := hχ_cd.mul hdt_cd
  have hv_supp : HasCompactSupport v := hχ_supp.mul_right
  have hibp := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := μ)
    hut_cd hv_cd hv_supp
  have hint_gv : Integrable (fun x ↦ ⟪∇ (u t) x, ∇ v x⟫_ℝ) μ :=
    (Continuous.inner (hut_cd.continuous_gradient (by norm_num))
      (hv_cd.continuous_gradient one_ne_zero)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hv_supp.gradient fun x hx ↦
        by_contra fun hxn ↦ hx (by
          simp only [image_eq_zero_of_notMem_tsupport hxn, inner_zero_right]))
  have hint_gχ : Integrable (fun x ↦ timeDeriv u t x * ⟪∇ (u t) x, ∇ χ x⟫_ℝ) μ :=
    (hdt_cd.continuous.mul (Continuous.inner (hut_cd.continuous_gradient (by norm_num))
      (hχ_cd.continuous_gradient one_ne_zero))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hχ_supp.gradient fun x hx ↦
        by_contra fun hxn ↦ hx (by
          simp only [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hxn, inner_zero_right,
            mul_zero]))
  have hint_χg : Integrable (fun x ↦ χ x * ⟪∇ (u t) x, ∇ (timeDeriv u t) x⟫_ℝ) μ :=
    (hχ_cd.continuous.mul (Continuous.inner (hut_cd.continuous_gradient (by norm_num))
      (hdt_cd.continuous_gradient one_ne_zero))).integrable_of_hasCompactSupport
      hχ_supp.mul_right
  have hχg_eq : ∫ x, χ x * ⟪∇ (u t) x, ∇ (timeDeriv u t) x⟫_ℝ ∂μ =
      -∫ x, χ x * timeDeriv u t x * Δ (u t) x ∂μ -
        ∫ x, timeDeriv u t x * ⟪∇ (u t) x, ∇ χ x⟫_ℝ ∂μ := by
    have h1 : (fun x ↦ χ x * ⟪∇ (u t) x, ∇ (timeDeriv u t) x⟫_ℝ) =
        fun x ↦ ⟪∇ (u t) x, ∇ v x⟫_ℝ - timeDeriv u t x * ⟪∇ (u t) x, ∇ χ x⟫_ℝ := by
      ext x
      rw [gradient_mul_eq (hχ_cd.differentiable one_ne_zero) (hdt_cd.differentiable one_ne_zero) x,
        inner_add_right, inner_smul_right, inner_smul_right]
      ring
    rw [h1, integral_sub hint_gv hint_gχ, hibp]
  have hint1 : Integrable
      (fun x ↦ HyperbolicWave.movingConeCutoffTimeDeriv x₀ R δ t x * waveEnergyDensity u t x) μ :=
    ((HyperbolicWave.continuous_movingConeCutoffTimeDeriv x₀ R δ t).mul
      (hE_cont.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      (HyperbolicWave.hasCompactSupport_movingConeCutoffTimeDeriv x₀ R hδ_pos t).mul_right
  have hint2 : Integrable (fun x ↦ χ x * timeDeriv u t x * timeSecondDeriv u t x) μ :=
    ((hχ_cd.continuous.mul hdt_cd.continuous).mul
      ((contDiff_timeSecondDeriv_cone (n := 1) hu (by norm_num)).continuous.comp
        (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      (hχ_supp.mul_right).mul_right
  have hint3 : Integrable (fun x ↦ χ x * timeDeriv u t x * Δ (u t) x) μ :=
    ((hχ_cd.continuous.mul hdt_cd.continuous).mul
      hut_cd.continuous_laplacian).integrable_of_hasCompactSupport (hχ_supp.mul_right).mul_right
  have hwave_zero : (∫ x, χ x * timeDeriv u t x * timeSecondDeriv u t x ∂μ) -
      (∫ x, χ x * timeDeriv u t x * Δ (u t) x ∂μ) = 0 := by
    rw [← integral_sub hint2 hint3]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Metric.ball x₀ (R - t)
    · have hw := hwave x hx
      rw [waveOperator_def] at hw
      calc χ x * timeDeriv u t x * timeSecondDeriv u t x - χ x * timeDeriv u t x * Δ (u t) x
          = χ x * timeDeriv u t x * (timeSecondDeriv u t x - Δ (u t) x) := by ring
        _ = 0 := by rw [hw, mul_zero]
    · rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
      simp [χ, HyperbolicWave.movingConeCutoff_eq_zero_of_le x₀ R hδ_pos hx]
  have hF'_eq : ∫ x, F' t x ∂μ =
      ∫ x, (HyperbolicWave.movingConeCutoffTimeDeriv x₀ R δ t x * waveEnergyDensity u t x -
        timeDeriv u t x * ⟪∇ (u t) x, ∇ χ x⟫_ℝ) ∂μ := by
    have heq_f' : F' t = fun x ↦
        (HyperbolicWave.movingConeCutoffTimeDeriv x₀ R δ t x * waveEnergyDensity u t x +
          χ x * timeDeriv u t x * timeSecondDeriv u t x) +
          χ x * ⟪∇ (u t) x, ∇ (timeDeriv u t) x⟫_ℝ := by
      ext x; dsimp only [F', χ]; ring
    rw [heq_f']
    dsimp only
    rw [integral_add
      (f := fun x ↦ HyperbolicWave.movingConeCutoffTimeDeriv x₀ R δ t x * waveEnergyDensity u t x +
        χ x * timeDeriv u t x * timeSecondDeriv u t x)
      (hint1.add hint2) hint_χg, integral_add hint1 hint2, hχg_eq, integral_sub hint1 hint_gχ]
    linarith
  rw [hF'_eq]
  refine integral_nonpos fun x ↦ ?_
  dsimp only [Pi.zero_apply]
  have hdtχ_nonpos := HyperbolicWave.movingConeCutoffTimeDeriv_nonpos x₀ R hδ_pos t x
  have hnorm_χ := HyperbolicWave.norm_gradient_movingConeCutoff_eq x₀ R hδ_pos hδ_lt x
  have hcs : -timeDeriv u t x * ⟪∇ (u t) x, ∇ χ x⟫_ℝ ≤
      (-HyperbolicWave.movingConeCutoffTimeDeriv x₀ R δ t x) *
        (|timeDeriv u t x| * ‖∇ (u t) x‖) := by
    calc -timeDeriv u t x * ⟪∇ (u t) x, ∇ χ x⟫_ℝ
        ≤ |-(timeDeriv u t x * ⟪∇ (u t) x, ∇ χ x⟫_ℝ)| := by
          simpa only [neg_mul] using le_abs_self _
      _ = |timeDeriv u t x| * |⟪∇ (u t) x, ∇ χ x⟫_ℝ| := by rw [abs_neg, abs_mul]
      _ ≤ |timeDeriv u t x| * (‖∇ (u t) x‖ * ‖∇ χ x‖) := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ = (-HyperbolicWave.movingConeCutoffTimeDeriv x₀ R δ t x) *
            (|timeDeriv u t x| * ‖∇ (u t) x‖) := by rw [hnorm_χ]; ring
  have hamgm : |timeDeriv u t x| * ‖∇ (u t) x‖ ≤ waveEnergyDensity u t x := by
    have h2 := two_mul_le_add_sq |timeDeriv u t x| ‖∇ (u t) x‖
    rw [sq_abs] at h2
    rw [waveEnergyDensity_def]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hamgm (neg_nonneg.mpr hdtχ_nonpos)
  linarith

/-- **Backward light-cone energy monotonicity**: for `0 ≤ t < R` and `□ u = 0` on the backward
light cone `{(s, x) | s ∈ [0, t] ∧ x ∈ ball x₀ (R - s)}`,
`waveBallEnergy μ u x₀ (R - t) t ≤ waveBallEnergy μ u x₀ R 0`. -/
theorem wave_lightCone_energy_antitone [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) {x₀ : E} {R t : ℝ}
    (ht_nonneg : 0 ≤ t) (ht_lt : t < R)
    (hwave : ∀ s ∈ Set.Icc 0 t, ∀ x ∈ Metric.ball x₀ (R - s), waveOperator u s x = 0) :
    waveBallEnergy μ u x₀ (R - t) t ≤ waveBallEnergy μ u x₀ R 0 := by
  rcases eq_or_lt_of_le ht_nonneg with rfl | ht_pos
  · simp
  have hδ_bound : ∀ δ : ℝ, 0 < δ → δ < R - t →
      waveConeCutoffEnergy μ u x₀ R δ t ≤ waveBallEnergy μ u x₀ R 0 := by
    intro δ hδ_pos hδ_lt
    have hderiv_all : ∀ s ∈ Set.Icc 0 t,
        ∃ d : ℝ, HasDerivAt (waveConeCutoffEnergy μ u x₀ R δ) d s ∧ d ≤ 0 := fun s hs ↦
      hasDerivAt_waveConeCutoffEnergy_le_zero hu hδ_pos (lt_of_lt_of_le hδ_lt (by linarith [hs.2]))
        (hwave s hs)
    have hcont : ContinuousOn (waveConeCutoffEnergy μ u x₀ R δ) (Set.Icc 0 t) :=
      fun s hs ↦ (hderiv_all s hs).choose_spec.1.continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (waveConeCutoffEnergy μ u x₀ R δ)
      (fun s ↦ deriv (waveConeCutoffEnergy μ u x₀ R δ) s) ht_pos hcont fun s hs ↦ by
        obtain ⟨d, hd, _⟩ := hderiv_all s (Ioo_subset_Icc_self hs)
        exact hd.deriv ▸ hd
    obtain ⟨d, hd, hd_nonpos⟩ := hderiv_all c (Ioo_subset_Icc_self hc)
    rw [hd.deriv] at hslope
    have hle_zero : waveConeCutoffEnergy μ u x₀ R δ t ≤ waveConeCutoffEnergy μ u x₀ R δ 0 := by
      have hdiv : (waveConeCutoffEnergy μ u x₀ R δ t - waveConeCutoffEnergy μ u x₀ R δ 0) / (t -
        0) ≤ 0 :=
        hslope.symm.trans_le hd_nonpos
      rw [sub_zero, div_nonpos_iff] at hdiv
      rcases hdiv with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
    exact hle_zero.trans (by simpa only [sub_zero] using
      waveConeCutoffEnergy_le_waveBallEnergy μ (hu.of_le (m := 2) (by norm_num)) x₀ R hδ_pos 0)
  let δ : ℕ → ℝ := fun n ↦ (R - t) / (n + 2 : ℝ)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by positivity
  have hδ_lt : ∀ n : ℕ, δ n < R - t := fun n ↦ by
    dsimp only [δ]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have h_tend : Tendsto (fun n ↦ waveConeCutoffEnergy μ u x₀ R (δ n) t)
      atTop (𝓝 (waveBallEnergy μ u x₀ (R - t) t)) := by
    rw [waveBallEnergy_def, ← integral_indicator measurableSet_ball]
    have hE_cont : Continuous (waveEnergyDensity u t) :=
      (continuous_waveEnergyDensity_cone (hu.of_le (m := 2) (by norm_num))).comp
        (continuous_const.prodMk continuous_id)
    let bound : E → ℝ := (Metric.ball x₀ R).indicator (waveEnergyDensity u t)
    have hbound_int : Integrable bound μ :=
      ((hE_cont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set
        ball_subset_closedBall).integrable_indicator measurableSet_ball
    refine tendsto_integral_of_dominated_convergence bound
      (fun n ↦ ((HyperbolicWave.continuous_movingConeCutoff x₀ R (δ n) t).mul
        hE_cont).aestronglyMeasurable)
      hbound_int (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (HyperbolicWave.movingConeCutoff_nonneg x₀ R (δ n) t x) (waveEnergyDensity_nonneg u t x))]
      by_cases hx : x ∈ Metric.ball x₀ (R - t)
      · simp only [bound, indicator_of_mem (Metric.ball_subset_ball (by linarith) hx)]
        exact mul_le_of_le_one_left (waveEnergyDensity_nonneg u t x)
          (HyperbolicWave.movingConeCutoff_le_one x₀ R (δ n) t x)
      · rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
        rw [HyperbolicWave.movingConeCutoff_eq_zero_of_le x₀ R (hδ_pos n) hx, zero_mul]
        exact indicator_nonneg (fun y _ ↦ waveEnergyDensity_nonneg u t y) x
    · by_cases hx : x ∈ Metric.ball x₀ (R - t)
      · simp only [indicator_of_mem hx]
        rw [Metric.mem_ball, dist_eq_norm] at hx
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hx) (sub_pos.mpr ht_lt))
        refine tendsto_const_nhds.congr' ?_
        rw [Filter.EventuallyEq, eventually_atTop]
        refine ⟨N, fun n hn ↦ ?_⟩
        have hle_δ : δ n ≤ R - t - ‖x - x₀‖ := by
          have h1 : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 / (N + 1 : ℝ) := by
            have hnat : (N + 1 : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ n + 2)
            gcongr
          have h2 : (1 : ℝ) / (n + 2 : ℝ) < (R - t - ‖x - x₀‖) / (R - t) := h1.trans_lt hN
          rw [lt_div_iff₀ (sub_pos.mpr ht_lt)] at h2
          rw [one_div, inv_mul_eq_div] at h2
          dsimp only [δ]; linarith
        rw [HyperbolicWave.movingConeCutoff_eq_one_of_le x₀ R (hδ_pos n) (by linarith), one_mul]
      · simp only [indicator_of_notMem hx]
        rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
        refine tendsto_const_nhds.congr (fun n ↦ ?_)
        rw [HyperbolicWave.movingConeCutoff_eq_zero_of_le x₀ R (hδ_pos n) hx, zero_mul]
  exact le_of_tendsto h_tend (Eventually.of_forall fun n ↦ hδ_bound (δ n) (hδ_pos n) (hδ_lt n))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma eq_zero_on_open_of_setIntegral_eq_zero [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf_cont : Continuous f) (hf_nonneg : ∀ x : E, 0 ≤ f x)
    (hf_int_on : IntegrableOn f U μ) (hf_zero : ∫ x in U, f x ∂μ = 0) :
    ∀ x ∈ U, f x = 0 := by
  have hae : f =ᵐ[μ.restrict U] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf_nonneg) hf_int_on).mp hf_zero
  intro x hx
  by_contra hfx
  let V : Set E := U ∩ {y : E | 0 < f y}
  have hV_open : IsOpen V := hU.inter (isOpen_lt continuous_const hf_cont)
  have hV_pos : 0 < μ V := hV_open.measure_pos μ ⟨x, hx, lt_of_le_of_ne (hf_nonneg x) (Ne.symm hfx)⟩
  have hV_le : μ V ≤ (μ.restrict U) {y : E | f y ≠ 0} := by
    calc μ V = μ (V ∩ U) := by rw [Set.inter_eq_left.mpr Set.inter_subset_left]
      _ = (μ.restrict U) V := (Measure.restrict_apply hV_open.measurableSet).symm
      _ ≤ (μ.restrict U) {y : E | f y ≠ 0} := measure_mono fun y hy ↦ ne_of_gt hy.2
  exact hV_pos.ne' (le_antisymm (hV_le.trans_eq (ae_iff.mp hae)) bot_le)

private lemma wave_finiteSpeed_lightCone_vanishing_of_measure [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) {x₀ : E} {R t : ℝ}
    (ht_nonneg : 0 ≤ t) (ht_lt : t < R)
    (hu0 : ∀ x ∈ Metric.ball x₀ R, u 0 x = 0)
    (hdt0 : ∀ x ∈ Metric.ball x₀ R, timeDeriv u 0 x = 0)
    (hwave : ∀ s ∈ Set.Icc 0 t, ∀ x ∈ Metric.ball x₀ (R - s), waveOperator u s x = 0) :
    ∀ x ∈ Metric.ball x₀ (R - t),
      u t x = 0 ∧ timeDeriv u t x = 0 ∧ ∇ (u t) x = 0 := by
  have hE0_zero : waveBallEnergy μ u x₀ R 0 = 0 := by
    rw [waveBallEnergy_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hev : u 0 =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) hu0
    have hgrad : ∇ (u 0) x = 0 := by simp [gradient, hev.fderiv_eq]
    simp [waveEnergyDensity_def, hdt0 x hx, hgrad]
  have hcone_vanish : ∀ s ∈ Set.Icc 0 t, ∀ x ∈ Metric.ball x₀ (R - s),
      timeDeriv u s x = 0 ∧ ∇ (u s) x = 0 := by
    intro s hs x hx
    have hEs_eq : waveBallEnergy μ u x₀ (R - s) s = 0 :=
      le_antisymm ((wave_lightCone_energy_antitone hu hs.1 (lt_of_le_of_lt hs.2 ht_lt)
        (fun r hr y hy ↦ hwave r ⟨hr.1, hr.2.trans hs.2⟩ y hy)).trans_eq hE0_zero)
        (waveBallEnergy_nonneg μ u x₀ (R - s) s)
    rw [waveBallEnergy_def] at hEs_eq
    have hcont : Continuous (waveEnergyDensity u s) :=
      (continuous_waveEnergyDensity_cone (hu.of_le (m := 2) (by norm_num))).comp
        (continuous_const.prodMk continuous_id)
    have hint : IntegrableOn (waveEnergyDensity u s) (Metric.ball x₀ (R - s)) μ :=
      (hcont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ (R - s))).mono_set
        ball_subset_closedBall
    have hdens := eq_zero_on_open_of_setIntegral_eq_zero Metric.isOpen_ball hcont
      (waveEnergyDensity_nonneg u s) hint hEs_eq x hx
    rw [waveEnergyDensity_def] at hdens
    have hdt_sq : (timeDeriv u s x) ^ 2 = 0 := by
      nlinarith [sq_nonneg (timeDeriv u s x), sq_nonneg ‖∇ (u s) x‖]
    have hgr_sq : ‖∇ (u s) x‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg (timeDeriv u s x), sq_nonneg ‖∇ (u s) x‖]
    exact ⟨sq_eq_zero_iff.mp hdt_sq, norm_eq_zero.mp (sq_eq_zero_iff.mp hgr_sq)⟩
  intro x hx
  have hpair := hcone_vanish t ⟨ht_nonneg, le_rfl⟩ x hx
  refine ⟨?_, hpair.1, hpair.2⟩
  rcases eq_or_lt_of_le ht_nonneg with rfl | ht_pos
  · exact hu0 x (by simpa only [sub_zero] using hx)
  · have hx_all : ∀ s ∈ Set.Icc 0 t, x ∈ Metric.ball x₀ (R - s) := fun s hs ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hx ⊢; linarith [hs.2]
    have hderiv_t : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun r ↦ u r x) 0 s := fun s hs ↦ by
      have hds := hasDerivAt_timeDeriv_cone (hu.of_le (m := 1) (by norm_num)) s x
      have hzero := (hcone_vanish s (Ioo_subset_Icc_self hs) x
        (hx_all s (Ioo_subset_Icc_self hs))).1
      rwa [hzero] at hds
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le
      ((hu.continuous).comp (continuous_id.prodMk continuous_const)).continuousOn hderiv_t
      (intervalIntegrable_const (c := (0 : ℝ)))
    rw [intervalIntegral.integral_zero] at hftc
    simp only [Function.comp_apply, Function.uncurry_apply_pair, id_eq] at hftc
    have hu0x := hu0 x (by simpa only [sub_zero] using hx_all 0 ⟨le_rfl, ht_pos.le⟩)
    linarith

/-- **Finite speed of propagation (open backward light cone)**: if `u` is `C³`, `u(0, ·) = 0` and
`∂_t u(0, ·) = 0` on `Metric.ball x₀ R`, and `□ u(s, ·) = 0` on `Metric.ball x₀ (R - s)` for all
`s ∈ [0, t]` (`0 ≤ t < R`), then `u(t, ·) = 0`, `∂_t u(t, ·) = 0`, and `∇_x u(t, ·) = 0` throughout
`Metric.ball x₀ (R - t)`. -/
theorem wave_finiteSpeed_lightCone_vanishing
    {u : ℝ → E → ℝ} (hu : ContDiff ℝ 3 (Function.uncurry u)) {x₀ : E} {R t : ℝ}
    (ht_nonneg : 0 ≤ t) (ht_lt : t < R)
    (hu0 : ∀ x ∈ Metric.ball x₀ R, u 0 x = 0)
    (hdt0 : ∀ x ∈ Metric.ball x₀ R, timeDeriv u 0 x = 0)
    (hwave : ∀ s ∈ Set.Icc 0 t, ∀ x ∈ Metric.ball x₀ (R - s), waveOperator u s x = 0) :
    ∀ x ∈ Metric.ball x₀ (R - t),
      u t x = 0 ∧ timeDeriv u t x = 0 ∧ ∇ (u t) x = 0 := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  exact wave_finiteSpeed_lightCone_vanishing_of_measure (stdOrthonormalBasis ℝ E).toBasis.addHaar
    hu ht_nonneg ht_lt hu0 hdt0 hwave

/-- **Finite speed of propagation (closed backward light cone up to tip)**: by continuity,
`u(t, x) = 0` on `Metric.closedBall x₀ (R - t)` for all `0 ≤ t ≤ R` (with `0 < R`). -/
theorem wave_finiteSpeed_closedBall_vanishing
    {u : ℝ → E → ℝ} (hu : ContDiff ℝ 3 (Function.uncurry u)) {x₀ : E} {R t : ℝ}
    (ht_nonneg : 0 ≤ t) (ht_le : t ≤ R) (hR_pos : 0 < R)
    (hu0 : ∀ x ∈ Metric.ball x₀ R, u 0 x = 0)
    (hdt0 : ∀ x ∈ Metric.ball x₀ R, timeDeriv u 0 x = 0)
    (hwave : ∀ s ∈ Set.Icc 0 t, ∀ x ∈ Metric.ball x₀ (R - s), waveOperator u s x = 0) :
    ∀ x ∈ Metric.closedBall x₀ (R - t), u t x = 0 := by
  by_cases htr : t = R
  · subst htr
    intro x hx
    rw [sub_self, Metric.closedBall_zero, Set.mem_singleton_iff] at hx
    rw [hx]
    have hcont : Continuous (fun s ↦ u s x₀) :=
      hu.continuous.comp (continuous_id.prodMk continuous_const)
    have hIco : ∀ s ∈ Set.Ico 0 t, u s x₀ = 0 := fun s hs ↦
      (wave_finiteSpeed_lightCone_vanishing hu hs.1 hs.2 hu0 hdt0
        (fun r hr y hy ↦ hwave r ⟨hr.1, hr.2.trans hs.2.le⟩ y hy) x₀
        (Metric.mem_ball_self (sub_pos.mpr hs.2))).1
    have hmem : t ∈ closure (Set.Ico (0 : ℝ) t) := by
      rw [closure_Ico hR_pos.ne]
      exact ⟨ht_nonneg, le_rfl⟩
    exact closure_minimal (show Set.Ico 0 t ⊆ {s | u s x₀ = 0} from hIco)
      (isClosed_eq hcont continuous_const) hmem
  · have ht_lt : t < R := lt_of_le_of_ne ht_le htr
    have hvan := wave_finiteSpeed_lightCone_vanishing hu ht_nonneg ht_lt hu0 hdt0 hwave
    have hcont : Continuous (u t) := (contDiff_spatial_slice_cone (hu.of_le (m :=
      2) (by norm_num)) t).continuous
    rw [← closure_ball x₀ (sub_ne_zero.mpr ht_lt.ne')]
    exact closure_minimal (fun x hx ↦ (hvan x hx).1) (isClosed_eq hcont continuous_const)

/-- **Local uniqueness in backward light cones**: two `C³` solutions `u₁, u₂` with matching Cauchy
data `(u, ∂_t u)` on `Metric.ball x₀ R` and identical forcing on
`{(s, x) | s ∈ [0, t] ∧ x ∈ ball x₀ (R - s)}` agree everywhere on the backward light cone. -/
theorem wave_finiteSpeed_uniqueness
    {u₁ u₂ : ℝ → E → ℝ}
    (hu₁ : ContDiff ℝ 3 (Function.uncurry u₁))
    (hu₂ : ContDiff ℝ 3 (Function.uncurry u₂))
    {x₀ : E} {R t : ℝ} (ht_lt : t < R)
    (hdata0 : ∀ x ∈ Metric.ball x₀ R, u₁ 0 x = u₂ 0 x ∧ timeDeriv u₁ 0 x = timeDeriv u₂ 0 x)
    (hwave : ∀ s ∈ Set.Icc 0 t, ∀ x ∈ Metric.ball x₀ (R - s),
      waveOperator u₁ s x = waveOperator u₂ s x) :
    ∀ s ∈ Set.Icc 0 t, ∀ x ∈ Metric.ball x₀ (R - s),
      u₁ s x = u₂ s x ∧ timeDeriv u₁ s x = timeDeriv u₂ s x ∧ ∇ (u₁ s) x = ∇ (u₂ s) x := by
  let w : ℝ → E → ℝ := fun s x ↦ u₁ s x - u₂ s x
  have hw : ContDiff ℝ 3 (Function.uncurry w) := hu₁.sub hu₂
  have hdt_sub : ∀ s x, timeDeriv w s x = timeDeriv u₁ s x - timeDeriv u₂ s x := fun s x ↦ by
    rw [timeDeriv_def, timeDeriv_def, timeDeriv_def]
    exact deriv_sub
      (hasDerivAt_timeDeriv_cone (hu₁.of_le (m := 1) (by norm_num)) s x).differentiableAt
      (hasDerivAt_timeDeriv_cone (hu₂.of_le (m := 1) (by norm_num)) s x).differentiableAt
  have hdtt_sub : ∀ s x, timeSecondDeriv w s x =
    timeSecondDeriv u₁ s x - timeSecondDeriv u₂ s x := by
    intro s x
    rw [timeSecondDeriv_def, timeSecondDeriv_def, timeSecondDeriv_def]
    have heq : (fun r ↦ timeDeriv w r x) =
      (fun r ↦ timeDeriv u₁ r x) - (fun r ↦ timeDeriv u₂ r x) :=
      funext fun r ↦ hdt_sub r x
    rw [heq]
    exact deriv_sub
      (hasDerivAt_timeSecondDeriv_cone (hu₁.of_le (m := 2) (by norm_num)) s x).differentiableAt
      (hasDerivAt_timeSecondDeriv_cone (hu₂.of_le (m := 2) (by norm_num)) s x).differentiableAt
  have hΔ_sub : ∀ s x, Δ (w s) x = Δ (u₁ s) x - Δ (u₂ s) x := fun s x ↦ by
    have h1 : ContDiffAt ℝ 2 (u₁ s) x :=
      (contDiff_spatial_slice_cone (hu₁.of_le (m := 2) (by norm_num)) s).contDiffAt
    have h2 : ContDiffAt ℝ 2 (u₂ s) x :=
      (contDiff_spatial_slice_cone (hu₂.of_le (m := 2) (by norm_num)) s).contDiffAt
    exact h1.laplacian_sub h2
  have hgrad_sub : ∀ s x, ∇ (w s) x = ∇ (u₁ s) x - ∇ (u₂ s) x := fun s x ↦
    TauCeti.gradient_sub
      ((contDiff_spatial_slice_cone (hu₁.of_le (m := 2) (by norm_num)) s).differentiable
        (by norm_num) x)
      ((contDiff_spatial_slice_cone (hu₂.of_le (m := 2) (by norm_num)) s).differentiable
        (by norm_num) x)
  have hw0 : ∀ x ∈ Metric.ball x₀ R, w 0 x = 0 := fun x hx ↦ sub_eq_zero.mpr (hdata0 x hx).1
  have hwdt0 : ∀ x ∈ Metric.ball x₀ R, timeDeriv w 0 x = 0 := fun x hx ↦ by
    rw [hdt_sub]; exact sub_eq_zero.mpr (hdata0 x hx).2
  have hwwave : ∀ s ∈ Set.Icc 0 t, ∀ x ∈ Metric.ball x₀ (R - s), waveOperator w s x = 0 := by
    intro s hs x hx
    rw [waveOperator_def, hdtt_sub, hΔ_sub]
    have hw_eq := hwave s hs x hx
    rw [waveOperator_def, waveOperator_def] at hw_eq
    linarith
  intro s hs x hx
  have hvan := wave_finiteSpeed_lightCone_vanishing hw hs.1 (lt_of_le_of_lt hs.2 ht_lt) hw0 hwdt0
    (fun r hr y hy ↦ hwwave r ⟨hr.1, hr.2.trans hs.2⟩ y hy) x hx
  refine ⟨sub_eq_zero.mp hvan.1, sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
  · rw [← hdt_sub]; exact hvan.2.1
  · rw [← hgrad_sub]; exact hvan.2.2

end FiniteSpeed

end PDE.DispersiveStrichartz

end
