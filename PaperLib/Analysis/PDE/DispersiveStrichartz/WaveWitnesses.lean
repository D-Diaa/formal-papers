/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.DispersiveStrichartz.WaveFiniteSpeed
public import PaperLib.Analysis.PDE.DispersiveStrichartz.WaveMorawetz
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Concrete Non-Degenerate Travelling Plane-Wave and Outgoing Spherical-Wave Witnesses

This module constructs explicit non-degenerate `C^∞` solutions of the linear and inhomogeneous wave
equations verifying all conservation, finite-speed, and radial Morawetz dispersion theorems:

1. **Travelling Plane Waves (`planeWave`)**:
   Exact null-hyperplane waves `u(t, x) = φ(⟪e, x⟫ - t)` with `‖e‖ = 1` solving `□ u = 0`,
   with energy density `(φ'(⟪e, x⟫ - t))²`, 1D compactly supported conservation and backward
   light-cone vanishing witness (`planeWave_conservation_and_cone_witness`), 3D inhomogeneous
   forcing witness (`inhomogeneous_wave_energy_witness`), and 3D transverse angular-gradient
   Morawetz dispersion witness (`planeWave_morawetz_angular_witness`).
2. **3D Outgoing Spherical Waves (`outgoingSphericalWave3D`)**:
   Smooth radial spherical waves `u(t, x) = χ₀(2‖x‖ - 1) φ(‖x‖ - t) / ‖x‖` solving `□ u = 0` on
   `{1 < ‖x‖}` and furnishing an off-origin compactly supported 3D witness with strictly negative
   initial radial Morawetz boundary flux (`outgoingSphericalWave3D_morawetz_and_cone_witness`).

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace PDE.DispersiveStrichartz

private lemma hasDerivAt_pair_left_wit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (x : E) :
    HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t x)

private lemma hasFDerivAt_pair_right_wit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (x : E) :
    HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
  (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)

private lemma timeDeriv_eq_fderiv_uncurry_wit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (t : ℝ) (x : E) :
    timeDeriv u t x = fderiv ℝ (Function.uncurry u) (t, x) (1, 0) := by
  have hd := (hu.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pair_left_wit t x)
  rw [timeDeriv_def]
  exact hd.deriv

private lemma contDiff_timeDeriv_wit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ∞} {m : WithTop ℕ∞} {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ m (Function.uncurry u)) (hn : (n : WithTop ℕ∞) + 1 ≤ m) :
    ContDiff ℝ n (Function.uncurry (timeDeriv u)) := by
  have hm1 : (1 : WithTop ℕ∞) ≤ m := le_trans (by simp) hn
  have heq : Function.uncurry (timeDeriv u) =
      fun p : ℝ × E ↦ fderiv ℝ (Function.uncurry u) p (1, 0) := by
    ext ⟨t, x⟩
    exact timeDeriv_eq_fderiv_uncurry_wit (hu.of_le hm1) t x
  rw [heq]
  exact (hu.fderiv_right hn).clm_apply contDiff_const

private lemma contDiff_timeSecondDeriv_wit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ∞} {m : WithTop ℕ∞} {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ m (Function.uncurry u)) (hn : (n : WithTop ℕ∞) + 2 ≤ m) :
    ContDiff ℝ n (Function.uncurry (timeSecondDeriv u)) :=
  contDiff_timeDeriv_wit (contDiff_timeDeriv_wit (n := n + 1) hu
    (by convert hn using 1; norm_num [add_assoc])) (by simp)

private lemma contDiff_spatial_slice_wit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : WithTop ℕ∞} {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (t : ℝ) :
    ContDiff ℝ n (u t) :=
  hu.comp (contDiff_const.prodMk contDiff_id)

private lemma fderiv_spatial_slice_wit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (t : ℝ) (x : E) :
    fderiv ℝ (u t) x = (fderiv ℝ (Function.uncurry u) (t, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ E) :=
  ((hu.differentiable one_ne_zero (t, x)).hasFDerivAt.comp x
    (hasFDerivAt_pair_right_wit t x)).fderiv

private lemma contDiff_spatialGradient_wit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ∞} {m : WithTop ℕ∞} {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ m (Function.uncurry u)) (hn : (n : WithTop ℕ∞) + 1 ≤ m) :
    ContDiff ℝ n (fun p : ℝ × E ↦ ∇ (u p.1) p.2) := by
  have hm1 : (1 : WithTop ℕ∞) ≤ m := le_trans (by simp) hn
  let R : (ℝ × E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ E)
  have heq : (fun p : ℝ × E ↦ ∇ (u p.1) p.2) =
      fun p : ℝ × E ↦ (InnerProductSpace.toDual ℝ E).symm
        (R (fderiv ℝ (Function.uncurry u) p)) := by
    ext ⟨t, x⟩
    rw [gradient, fderiv_spatial_slice_wit (hu.of_le hm1) t x]
    rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (R.contDiff.comp (hu.fderiv_right hn))

private lemma continuous_waveEnergyDensity_wit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    Continuous (fun p : ℝ × E ↦ waveEnergyDensity u p.1 p.2) := by
  simp only [waveEnergyDensity_def]
  exact continuous_const.mul
    (((contDiff_timeDeriv_wit (n := 1) hu (by norm_num)).continuous.pow 2).add
      ((contDiff_spatialGradient_wit (n := 1) hu (by norm_num)).continuous.norm.pow 2))

private lemma continuous_waveEnergyDensity_slice_wit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) :
    Continuous (waveEnergyDensity u t) :=
  (continuous_waveEnergyDensity_wit hu).comp
    ((continuous_const (y := t)).prodMk continuous_id)

private lemma continuous_waveOperator_wit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) :
    Continuous (fun p : ℝ × E ↦ waveOperator u p.1 p.2) := by
  have hdtt := (contDiff_timeSecondDeriv_wit (n := 1) hu (by norm_num)).continuous
  let R : (ℝ × E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ E)
  have hgrad1 : ContDiff ℝ 1 (fun p : ℝ × E ↦ fderiv ℝ (u p.1) p.2) := by
    have heq : (fun p : ℝ × E ↦ fderiv ℝ (u p.1) p.2) =
        fun p : ℝ × E ↦ R (fderiv ℝ (Function.uncurry u) p) := by
      funext ⟨t, x⟩
      exact fderiv_spatial_slice_wit (hu.of_le (m := 1) (by norm_num)) t x
    rw [heq]; exact R.contDiff.comp (hu.fderiv_right (m := 1) (by norm_num))
  let b := stdOrthonormalBasis ℝ E
  have hΔ : Continuous (fun p : ℝ × E ↦ Δ (u p.1) p.2) := by
    have heq : (fun p : ℝ × E ↦ Δ (u p.1) p.2) =
        fun p : ℝ × E ↦ ∑ i, fderiv ℝ (fun q : ℝ × E ↦ fderiv ℝ (u q.1) q.2 (b i)) p (0, b i) := by
      ext ⟨t, x⟩
      have hut := contDiff_spatial_slice_wit (hu.of_le (m := 2) (by norm_num)) t
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
        ((hut.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 := hgrad1.clm_apply (contDiff_const (c := b i))
      have hd := (h1.differentiable one_ne_zero (t,
        x)).hasFDerivAt.comp x (hasFDerivAt_pair_right_wit t x)
      have hfd := hd.fderiv
      have h2 : fderiv ℝ (fun y : E ↦ fderiv ℝ (u t) y (b i)) x =
          fderiv ℝ ((fun q : ℝ × E ↦ fderiv ℝ (u q.1) q.2 (b i)) ∘ fun y : E ↦ (t, y)) x := rfl
      rw [h2, hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [heq]
    exact continuous_finsetSum _ fun i _ ↦
      ((hgrad1.clm_apply contDiff_const).continuous_fderiv one_ne_zero).clm_apply continuous_const
  simp only [waveOperator_def]; exact hdtt.sub hΔ

private lemma exists_bound_on_compact_prod_wit {X Y : Type*}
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

private lemma continuous_slice_of_continuousOn_prod_wit
    {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {S : Set X} {K U : Set Y} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {H : X → Y → ℝ} (hH_cont : ContinuousOn (fun p : X × Y ↦ H p.1 p.2) (S ×ˢ U))
    {s : X} (hs : s ∈ S) (hH_van : ∀ x ∉ K, H s x = 0) :
    Continuous (H s) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ K
  · have hc1 : ContinuousWithinAt (fun p : X × Y ↦ H p.1 p.2) (S ×ˢ U) (s, x) :=
      hH_cont (s, x) ⟨hs, hKU hx⟩
    have hc2 : ContinuousWithinAt (fun y : Y ↦ (s, y)) U x :=
      continuousWithinAt_const.prodMk continuousWithinAt_id
    have hc3 := hc1.comp (f := fun y : Y ↦ (s, y)) hc2 fun y hy ↦ ⟨hs, hy⟩
    exact hc3.continuousAt (hU.mem_nhds (hKU hx))
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy ↦
        (hH_van y hy).symm)

private lemma continuousOn_integral_of_continuousOn_of_support_subset_wit
    {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {a b : ℝ} {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {G : ℝ → E → ℝ} (hG_cont : ContinuousOn (fun p : ℝ × E ↦ G p.1 p.2) ((Set.Icc a b) ×ˢ U))
    (hG_supp : ∀ s ∈ Set.Icc a b, ∀ x ∉ K, G s x = 0) :
    ContinuousOn (fun s ↦ ∫ x, G s x ∂μ) (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · obtain ⟨B, _, hB⟩ := exists_bound_on_compact_prod_wit isCompact_Icc ⟨a, left_mem_Icc.mpr hab⟩ hK
      (hG_cont.mono (prod_mono_right hKU))
    let bound : E → ℝ := K.indicator fun _ ↦ B
    have hbound_int : Integrable bound μ :=
      (integrableOn_const hK.measure_ne_top).integrable_indicator hK.measurableSet
    refine continuousOn_of_dominated (bound := bound)
      (fun s hs ↦ (continuous_slice_of_continuousOn_prod_wit hK hU hKU hG_cont hs
        (hG_supp s hs)).aestronglyMeasurable)
      (fun s hs ↦ Eventually.of_forall fun x ↦ ?_) hbound_int (Eventually.of_forall fun x s hs ↦ ?_)
    · by_cases hx : x ∈ K
      · simp only [bound, indicator_of_mem hx]; exact hB s hs x hx
      · simp only [bound, indicator_of_notMem hx, hG_supp s hs x hx, norm_zero, le_refl]
    · by_cases hx : x ∈ K
      · have hc1 : ContinuousWithinAt (fun p : ℝ × E ↦ G p.1 p.2) ((Set.Icc a b) ×ˢ U) (s, x) :=
          hG_cont (s, x) ⟨hs, hKU hx⟩
        have hc2 : ContinuousWithinAt (fun r : ℝ ↦ (r, x)) (Set.Icc a b) s :=
          continuousWithinAt_id.prodMk continuousWithinAt_const
        have hc3 := hc1.comp (f := fun r : ℝ ↦ (r, x)) hc2 fun r hr ↦ ⟨hr, hKU hx⟩
        exact hc3
      · exact continuousWithinAt_const.congr (fun r hr ↦ hG_supp r hr x hx) (hG_supp s hs x hx)
  · rw [Set.Icc_eq_empty hab]; exact continuousOn_empty _

private lemma eq_zero_on_open_of_setIntegral_eq_zero_wit {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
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
    have hV_eq : (μ.restrict U) V = μ V := by
      rw [Measure.restrict_apply hV_open.measurableSet, Set.inter_eq_left.mpr Set.inter_subset_left]
    rw [← hV_eq]
    exact measure_mono fun y hy ↦ ne_of_gt hy.2
  exact hV_pos.ne' (le_antisymm (hV_le.trans_eq (ae_iff.mp hae)) bot_le)

/-- Travelling plane wave `u(t, x) = φ (⟪e, x⟫_ℝ - t)` in direction `e` with profile `φ : ℝ → ℝ`. -/
def planeWave {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E) (φ : ℝ → ℝ) (t : ℝ) (x : E) : ℝ :=
  φ (⟪e, x⟫_ℝ - t)

/-- Definitional unfolding of `PDE.DispersiveStrichartz.planeWave`. -/
theorem planeWave_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E) (φ : ℝ → ℝ) (t : ℝ) (x : E) :
    planeWave e φ t x = φ (⟪e, x⟫_ℝ - t) := by
  rfl

/-- Spacetime regularity `C^n` of the travelling plane wave `planeWave e φ` whenever `φ` is
`C^n`. -/
theorem contDiff_planeWave {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ∞} (e : E) {φ : ℝ → ℝ} (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (Function.uncurry (planeWave e φ)) :=
  hφ.comp (((innerSL ℝ e).contDiff.comp contDiff_snd).sub contDiff_fst)

private lemma hasDerivAt_sub_time (c t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ c - r) (-1) t :=
  ((hasDerivAt_const t c).sub (hasDerivAt_id' t)).congr_deriv (by norm_num)

private lemma hasDerivAt_comp_sub_left {f : ℝ → ℝ} {f' c t : ℝ}
    (hf : HasDerivAt f f' (c - t)) :
    HasDerivAt (fun r : ℝ ↦ f (c - r)) (-f') t := by
  have h := hf.comp t (hasDerivAt_sub_time c t)
  simpa only [Function.comp_def, mul_neg_one] using h

private lemma hasDerivAt_comp_sub_right {f : ℝ → ℝ} {f' c t : ℝ}
    (hf : HasDerivAt f f' (t - c)) :
    HasDerivAt (fun r : ℝ ↦ f (r - c)) f' t := by
  have hsub : HasDerivAt (fun r : ℝ ↦ r - c) 1 t := by
    simpa only [sub_zero] using (hasDerivAt_id' t).sub_const c
  have h := hf.comp t hsub
  simpa only [Function.comp_def, mul_one] using h

private lemma differentiable_deriv_of_contDiff_two {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Differentiable ℝ (deriv φ) :=
  ((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp
    (by convert hφ using 1; norm_num)).2.2.differentiable one_ne_zero

private lemma hasFDerivAt_inner_sub_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : E) (t : ℝ) (x : E) :
    HasFDerivAt (fun y : E ↦ ⟪e, y⟫_ℝ - t) (innerSL ℝ e) x := by
  have h := (innerSL ℝ e).hasFDerivAt.sub (hasFDerivAt_const t x)
  exact h.congr_fderiv (by ext v; simp)

private lemma gradient_planeWave {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (e : E) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (t : ℝ) (x : E) :
    ∇ (planeWave e φ t) x = deriv φ (⟪e, x⟫_ℝ - t) • e := by
  have h1 := hasFDerivAt_inner_sub_const e t x
  have h2 := (hφ.differentiable one_ne_zero (⟪e, x⟫_ℝ - t)).hasDerivAt.comp_hasFDerivAt x h1
  have h3 : HasGradientAt (planeWave e φ t) (deriv φ (⟪e, x⟫_ℝ - t) • e) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine h2.congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
  exact h3.gradient

/-- Every `C²` travelling plane wave `planeWave e φ` with unit propagation direction `‖e‖ = 1`
solves the homogeneous linear wave equation `□ u = 0` everywhere on spacetime. -/
theorem waveOperator_planeWave_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {e : E} (he : ‖e‖ = 1) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (t : ℝ) (x : E) :
    waveOperator (planeWave e φ) t x = 0 := by
  have hdt : ∀ s, timeDeriv (planeWave e φ) s x = -deriv φ (⟪e, x⟫_ℝ - s) := fun s ↦ by
    have h2 := hasDerivAt_comp_sub_left (c := ⟪e, x⟫_ℝ) (t := s)
      (hφ.differentiable (by norm_num) (⟪e, x⟫_ℝ - s)).hasDerivAt
    rw [timeDeriv_def]
    exact h2.deriv
  have hdtt : timeSecondDeriv (planeWave e φ) t x = deriv (deriv φ) (⟪e, x⟫_ℝ - t) := by
    have hd1 : Differentiable ℝ (deriv φ) := differentiable_deriv_of_contDiff_two hφ
    have h2 : HasDerivAt (fun s : ℝ ↦ -deriv φ (⟪e, x⟫_ℝ - s))
        (-(-deriv (deriv φ) (⟪e, x⟫_ℝ - t))) t :=
      (hasDerivAt_comp_sub_left (c := ⟪e, x⟫_ℝ) (t := t) (hd1 (⟪e, x⟫_ℝ - t)).hasDerivAt).neg
    have hfun : (fun s ↦ timeDeriv (planeWave e φ) s x) =
        fun s ↦ -deriv φ (⟪e, x⟫_ℝ - s) := funext hdt
    rw [timeSecondDeriv_def, hfun, h2.deriv, neg_neg]
  have hΔ : Δ (planeWave e φ t) x = deriv (deriv φ) (⟪e, x⟫_ℝ - t) := by
    have hq : ContDiffAt ℝ 2 (fun y : E ↦ ⟪e, y⟫_ℝ - t) x :=
      ((innerSL ℝ e).contDiff.sub contDiff_const).contDiffAt
    have hcomp : (planeWave e φ t) = φ ∘ (fun y : E ↦ ⟪e, y⟫_ℝ - t) := rfl
    have hgrad_q : ∇ (fun y : E ↦ ⟪e, y⟫_ℝ - t) x = e := by
      have hf : HasFDerivAt (fun y : E ↦ ⟪e, y⟫_ℝ - t) (InnerProductSpace.toDual ℝ E e) x :=
        hasFDerivAt_inner_sub_const e t x
      simpa using hf.hasGradientAt.gradient
    have hΔ_q : Δ (fun y : E ↦ ⟪e, y⟫_ℝ - t) x = 0 := by
      have hf : fderiv ℝ (fun z : E ↦ ⟪e, z⟫_ℝ - t) = fun _ ↦ innerSL ℝ e :=
        funext fun y ↦ (hasFDerivAt_inner_sub_const e t y).fderiv
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (stdOrthonormalBasis ℝ E)
        (by rw [hf]; exact differentiableAt_const _)]
      simp [hf]
    rw [hcomp, ContDiffAt.laplacian_comp (hφ.contDiffAt) hq, hgrad_q, he, one_pow, mul_one,
      hΔ_q, mul_zero, add_zero]
  rw [waveOperator_def, hdtt, hΔ, sub_self]

/-- Exact local energy density `(φ'(⟪e, x⟫ - t))²` of a `C¹` travelling plane wave with
`‖e‖ = 1`. -/
theorem waveEnergyDensity_planeWave {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {e : E} (he : ‖e‖ = 1) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (t : ℝ) (x : E) :
    waveEnergyDensity (planeWave e φ) t x = (deriv φ (⟪e, x⟫_ℝ - t)) ^ 2 := by
  have hdt : timeDeriv (planeWave e φ) t x = -deriv φ (⟪e, x⟫_ℝ - t) := by
    have h2 := hasDerivAt_comp_sub_left (c := ⟪e, x⟫_ℝ) (t := t)
      (hφ.differentiable one_ne_zero (⟪e, x⟫_ℝ - t)).hasDerivAt
    rw [timeDeriv_def]
    exact h2.deriv
  rw [waveEnergyDensity_def, hdt, gradient_planeWave e hφ t x, norm_smul, he, mul_one,
    Real.norm_eq_abs, neg_sq, sq_abs]
  ring

private lemma exists_point_deriv_ne_zero_of_bump (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (h0 : φ 2 = 0) (hpos : 0 < φ (5 / 2)) :
    ∃ r ∈ Set.Ioo (2 : ℝ) (5 / 2), deriv φ r ≠ 0 := by
  obtain ⟨r, hr, hderiv⟩ := exists_deriv_eq_slope φ (by norm_num : (2 : ℝ) < 5 / 2)
    hφ.continuous.continuousOn
    (fun s _ ↦ (hφ.differentiable one_ne_zero s).differentiableWithinAt)
  refine ⟨r, hr, ?_⟩
  rw [hderiv, h0, sub_zero]
  exact div_ne_zero hpos.ne' (by norm_num)

private lemma positive_integral_of_continuous_nonneg_of_pos {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ) {x₀ : E} (hx₀ : 0 < f x₀) :
    0 < ∫ x, f x ∂μ := by
  by_contra hle
  have heq : ∫ x, f x ∂μ = 0 := le_antisymm (not_lt.mp hle) (integral_nonneg hf_nonneg)
  have hzero := eq_zero_on_open_of_setIntegral_eq_zero_wit isOpen_univ hf_cont hf_nonneg
    hf_int.integrableOn (by simpa only [Measure.restrict_univ] using heq) x₀ trivial
  linarith

private lemma laplacian_congr_nhds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f g : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] g) :
    Δ f x = Δ g x := by
  have h1 : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g :=
    h.eventually_nhds.mono fun _ hy ↦ Filter.EventuallyEq.fderiv_eq hy
  have h2 : fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ g) x := h1.fderiv_eq
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, h2]

private def bump23 (s : ℝ) : ℝ :=
  Real.smoothTransition (s - 2) * Real.smoothTransition (3 - s)

private lemma contDiff_bump23 : ContDiff ℝ ∞ bump23 :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

private lemma bump23_eq_zero_of_notMem {s : ℝ} (hs : s ∉ Set.Icc (2 : ℝ) 3) :
    bump23 s = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
  rcases hs with h1 | h2
  · simp [bump23, Real.smoothTransition.zero_of_nonpos (by linarith : s - 2 ≤ 0)]
  · simp [bump23, Real.smoothTransition.zero_of_nonpos (by linarith : 3 - s ≤ 0)]

private lemma bump23_pos_five_halves : 0 < bump23 (5 / 2) :=
  mul_pos (Real.smoothTransition.pos_of_pos (by norm_num))
    (Real.smoothTransition.pos_of_pos (by norm_num))

private lemma exists_deriv_bump23_ne_zero :
    ∃ r ∈ Set.Ioo (2 : ℝ) (5 / 2), deriv bump23 r ≠ 0 :=
  exists_point_deriv_ne_zero_of_bump bump23 (contDiff_bump23.of_le (by norm_num))
    (by simp [bump23, Real.smoothTransition.zero_of_nonpos (le_refl (0 : ℝ))])
    bump23_pos_five_halves

private lemma norm_eq_abs_inner_fin1 (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ = |⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), x⟫_ℝ| := by
  have hsq : ‖x‖ ^ 2 = |⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), x⟫_ℝ| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, sq_abs]
    simp [EuclideanSpace.inner_single_left]
  exact (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg _)).mp hsq

/-- **1D compactly supported plane-wave witness**: constructs an explicit nonzero `C^∞` travelling
wave on `EuclideanSpace ℝ (Fin 1)` witnessing `□ u = 0`, strictly positive energy, exact energy
conservation on `[0, 1]`, and finite-speed vanishing on `closedBall 0 (3 / 2 - t)`. -/
theorem planeWave_conservation_and_cone_witness :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ,
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t x, waveOperator u t x = 0) ∧
      0 < waveEnergy volume u 0 ∧
      waveEnergy volume u 1 = waveEnergy volume u 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (3 / 2 - t),
        u t x = 0) := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  let u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := planeWave e bump23
  have hu_cd : ContDiff ℝ ∞ (Function.uncurry u) := contDiff_planeWave e contDiff_bump23
  have hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin 1)), IsCompact K ∧
      ∀ s ∈ Set.uIcc (0 : ℝ) 1, tsupport (u s) ⊆ K := by
    refine ⟨Metric.closedBall 0 4, isCompact_closedBall 0 4, fun s hs ↦ ?_⟩
    rw [Set.uIcc_of_le zero_le_one] at hs
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    rw [not_le] at hgt
    have hnorm : ‖x‖ = |⟪e, x⟫_ℝ| := norm_eq_abs_inner_fin1 x
    exact hx (bump23_eq_zero_of_notMem fun hmem ↦ by
      have habs : |⟪e, x⟫_ℝ| ≤ 4 :=
        abs_le.mpr ⟨by linarith [hs.1, hmem.1], by linarith [hs.2, hmem.2]⟩
      linarith)
  have hwave : ∀ t x, waveOperator u t x = 0 :=
    waveOperator_planeWave_eq_zero he (contDiff_bump23.of_le (by norm_num))
  obtain ⟨r, _, hr⟩ := exists_deriv_bump23_ne_zero
  have hE_pos : 0 < waveEnergy volume u 0 := by
    have hcont : Continuous (waveEnergyDensity u 0) :=
      continuous_waveEnergyDensity_slice_wit (hu_cd.of_le (by norm_num)) 0
    have hcs : HasCompactSupport (waveEnergyDensity u 0) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 4) fun x hx ↦
        by_contra fun hxn ↦ hx ?_
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxn
      have hnorm : ‖x‖ = |⟪e, x⟫_ℝ| := norm_eq_abs_inner_fin1 x
      have hout : ⟪e, x⟫_ℝ ∉ Set.Icc (2 : ℝ) 3 := fun hcc ↦ by
        have : |⟪e, x⟫_ℝ| ≤ 3 := abs_le.mpr ⟨by linarith [hcc.1], hcc.2⟩
        linarith
      have hev : bump23 =ᶠ[𝓝 (⟪e, x⟫_ℝ - 0)] 0 := by
        filter_upwards [(isClosed_Icc (a := (2 : ℝ)) (b := 3)).isOpen_compl.mem_nhds
          (by simpa using hout)] with s hs
        exact bump23_eq_zero_of_notMem hs
      rw [waveEnergyDensity_planeWave he (contDiff_bump23.of_le (by norm_num)) 0 x, hev.deriv_eq]
      simp
    refine positive_integral_of_continuous_nonneg_of_pos hcont (waveEnergyDensity_nonneg u 0)
      (hcont.integrable_of_hasCompactSupport hcs) (x₀ := r • e) ?_
    rw [waveEnergyDensity_planeWave he (contDiff_bump23.of_le (by norm_num)) 0 (r • e)]
    have hinner : ⟪e, r • e⟫_ℝ - 0 = r := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one, sub_zero]
    rw [hinner]
    exact sq_pos_of_ne_zero hr
  refine ⟨u, hu_cd, hwave, hE_pos,
    waveEnergy_conservation_identity (hu_cd.of_le (by norm_num)) hsupp
      (fun s _ x ↦ hwave s x), fun t ht x hx ↦ ?_⟩
  refine wave_finiteSpeed_closedBall_vanishing (hu_cd.of_le (by norm_num))
    ht.1 (ht.2.trans (by norm_num)) (by norm_num) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    (fun s _ y _ ↦ hwave s y) x hx
  · rw [Metric.mem_ball, dist_zero_right] at hy
    have habs : |⟪e, y⟫_ℝ| ≤ ‖y‖ := by simpa only [he, one_mul] using abs_real_inner_le_norm e y
    exact bump23_eq_zero_of_notMem fun hcc ↦ by linarith [(abs_le.mp habs).2, hcc.1]
  · rw [Metric.mem_ball, dist_zero_right] at hy
    have habs : |⟪e, y⟫_ℝ| ≤ ‖y‖ := by simpa only [he, one_mul] using abs_real_inner_le_norm e y
    have hev : bump23 =ᶠ[𝓝 (⟪e, y⟫_ℝ - 0)] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds (by linarith [(abs_le.mp habs).2] : ⟪e, y⟫_ℝ - 0 < 2)]
        with s hs
      exact bump23_eq_zero_of_notMem fun hcc ↦ by linarith [Set.mem_Iio.mp hs, hcc.1]
    have hdt : timeDeriv u 0 y = -deriv bump23 (⟪e, y⟫_ℝ - 0) := by
      have h2 := hasDerivAt_comp_sub_left (c := ⟪e, y⟫_ℝ) (t := 0)
        ((contDiff_bump23.of_le (by norm_num)).differentiable one_ne_zero _).hasDerivAt
      rw [timeDeriv_def]
      exact h2.deriv
    rw [hdt, hev.deriv_eq]
    simp

private def ballBump3D (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.smoothTransition (1 - ‖x‖ ^ 2)

private lemma contDiff_ballBump3D : ContDiff ℝ ∞ ballBump3D :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

private def forcedWave3D (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  t ^ 2 * ballBump3D x

private lemma contDiff_forcedWave3D : ContDiff ℝ ∞ (Function.uncurry forcedWave3D) :=
  (contDiff_fst.pow 2).mul (contDiff_ballBump3D.comp contDiff_snd)

private lemma forcedWave3D_vanish_outside (s : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    forcedWave3D s x = 0 ∧ waveOperator forcedWave3D s x = 0 ∧
      waveEnergyDensity forcedWave3D s x = 0 := by
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hev : ∀ r, forcedWave3D r =ᶠ[𝓝 x] 0 := fun r ↦ by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    simp [forcedWave3D, ballBump3D,
      Real.smoothTransition.zero_of_nonpos (by nlinarith : 1 - ‖y‖ ^ 2 ≤ 0)]
  have h0 : (fun r ↦ forcedWave3D r x) = 0 := funext fun r ↦ (hev r).eq_of_nhds
  have hdt : timeDeriv forcedWave3D s x = 0 := by simp [timeDeriv_def, h0]
  have hdtt : timeSecondDeriv forcedWave3D s x = 0 := by
    simp [timeSecondDeriv_def, timeDeriv_def, h0]
  have hgrad : ∇ (forcedWave3D s) x = 0 := by simp [gradient, (hev s).fderiv_eq]
  have hΔ : Δ (forcedWave3D s) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦
      (notMem_tsupport_iff_eventuallyEq.mpr (hev s)) (TauCeti.tsupport_laplacian_subset _ h)
  exact ⟨(hev s).eq_of_nhds, by simp [waveOperator_def, hdtt, hΔ],
    by simp [waveEnergyDensity_def, hdt, hgrad]⟩

private lemma timeDeriv_forcedWave3D_zero (s : ℝ) :
    timeDeriv forcedWave3D s 0 = 2 * s := by
  have hχ0 : ballBump3D 0 = 1 := by
    simp [ballBump3D, Real.smoothTransition.one_of_one_le (le_refl (1 : ℝ))]
  have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 * ballBump3D 0) (2 * s ^ 1 * ballBump3D 0) s :=
    (hasDerivAt_pow 2 s).mul_const (ballBump3D 0)
  simpa only [timeDeriv_def, forcedWave3D, hχ0, pow_one, mul_one] using h1.deriv

/-- **3D inhomogeneous forcing witness**: constructs a nonzero `C^∞` compactly supported wave
on `EuclideanSpace ℝ (Fin 3)` with nonzero forcing `F = □ u` witnessing
`waveEnergy_inhomogeneous_inequality` with strictly positive energy and forcing. -/
theorem inhomogeneous_wave_energy_witness :
    ∃ (u F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t x, waveOperator u t x = F t x) ∧
      0 < waveEnergy volume u 1 ∧
      0 < ∫ s in (0 : ℝ)..1, Real.sqrt (∫ x, (F s x) ^ 2 ∂volume) ∧
      Real.sqrt (waveEnergy volume u 1) ≤
        Real.sqrt (waveEnergy volume u 0) +
          (1 / Real.sqrt 2) * ∫ s in (0 : ℝ)..1, Real.sqrt (∫ x, (F s x) ^ 2 ∂volume) := by
  have hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin 3)), IsCompact K ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, tsupport (forcedWave3D s) ⊆ K :=
    ⟨Metric.closedBall 0 1, isCompact_closedBall 0 1, fun s _ ↦
      closure_minimal (fun x hx ↦ by_contra fun hxn ↦
        hx (forcedWave3D_vanish_outside s hxn).1) isClosed_closedBall⟩
  have hE1_pos : 0 < waveEnergy volume forcedWave3D 1 := by
    have hcont : Continuous (waveEnergyDensity forcedWave3D 1) :=
      continuous_waveEnergyDensity_slice_wit (contDiff_forcedWave3D.of_le (by norm_num)) 1
    have hcs : HasCompactSupport (waveEnergyDensity forcedWave3D 1) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx ↦
        by_contra fun hxn ↦ hx (forcedWave3D_vanish_outside 1 hxn).2.2
    refine positive_integral_of_continuous_nonneg_of_pos hcont (waveEnergyDensity_nonneg _ 1)
      (hcont.integrable_of_hasCompactSupport hcs) (x₀ := 0) ?_
    rw [waveEnergyDensity_def, timeDeriv_forcedWave3D_zero]
    positivity
  have hF_pos : 0 < ∫ s in (0 : ℝ)..1,
      Real.sqrt (∫ x, (waveOperator forcedWave3D s x) ^ 2 ∂volume) := by
    have hW_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        waveOperator forcedWave3D p.1 p.2) :=
      continuous_waveOperator_wit (contDiff_forcedWave3D.of_le (by norm_num))
    have hFsq_cont : ContinuousOn
        (fun s ↦ ∫ x, (waveOperator forcedWave3D s x) ^ 2 ∂volume) (Set.Icc 0 1) :=
      continuousOn_integral_of_continuousOn_of_support_subset_wit (isCompact_closedBall 0 1)
        isOpen_univ (subset_univ _) (hW_cont.pow 2).continuousOn fun s _ x hx ↦ by
          simp [(forcedWave3D_vanish_outside s hx).2.1]
    have h0_pos : 0 < ∫ x, (waveOperator forcedWave3D 0 x) ^ 2 ∂volume := by
      have hc0 : Continuous (fun x ↦ (waveOperator forcedWave3D 0 x) ^ 2) :=
        (hW_cont.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)).pow 2
      have hcs0 : HasCompactSupport (fun x ↦ (waveOperator forcedWave3D 0 x) ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx ↦
          by_contra fun hxn ↦ hx (by simp [(forcedWave3D_vanish_outside 0 hxn).2.1])
      refine positive_integral_of_continuous_nonneg_of_pos hc0 (fun _ ↦ sq_nonneg _)
        (hc0.integrable_of_hasCompactSupport hcs0) (x₀ := 0) ?_
      have hdtt0 : timeSecondDeriv forcedWave3D 0 0 = 2 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 0 := by
          simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)
        have hdt_eq : (fun s ↦ timeDeriv forcedWave3D s 0) = fun s ↦ 2 * s :=
          funext timeDeriv_forcedWave3D_zero
        rw [timeSecondDeriv_def, hdt_eq, h1.deriv]
      have hΔ0 : Δ (forcedWave3D 0) 0 = 0 := by
        have hu0 : forcedWave3D 0 = 0 := by ext y; simp [forcedWave3D]
        rw [hu0, TauCeti.laplacian_eq_traceL]
        simp
      rw [waveOperator_def, hdtt0, hΔ0]
      norm_num
    exact intervalIntegral.integral_pos zero_lt_one hFsq_cont.sqrt
      (fun _ _ ↦ Real.sqrt_nonneg _) ⟨0, ⟨le_rfl, zero_le_one⟩, Real.sqrt_pos.mpr h0_pos⟩
  exact ⟨forcedWave3D, waveOperator forcedWave3D, contDiff_forcedWave3D, fun _ _ ↦ rfl, hE1_pos,
    hF_pos, waveEnergy_inhomogeneous_inequality (contDiff_forcedWave3D.of_le (by norm_num))
      zero_le_one hsupp fun _ _ _ ↦ rfl⟩

/-- **3D plane-wave Morawetz angular-gradient witness**: constructs an explicit `C^∞` free wave
on `EuclideanSpace ℝ (Fin 3)` witnessing `□ u = 0`, `wave_morawetz_radial_multiplier_identity`,
and strictly positive angular gradient dispersion density `0 < ‖x‖⁻¹ * |̸∇ u|²`. -/
theorem planeWave_morawetz_angular_witness :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      x₀ ≠ 0 ∧
      (∀ t x, waveOperator u t x = 0) ∧
      0 < ‖x₀‖⁻¹ * angularGradSq (u 0) x₀ := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let x₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := planeWave e₀ Real.sin
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
  have hx₀ : x₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hinner : ⟪e₀, x₀⟫_ℝ = 0 := by
    simp [e₀, x₀, EuclideanSpace.inner_single_left]
  refine ⟨u, x₀, contDiff_planeWave e₀ Real.contDiff_sin, hx₀,
    waveOperator_planeWave_eq_zero he₀ Real.contDiff_sin, ?_⟩
  have hgrad : ∇ (u 0) x₀ = e₀ := by
    rw [gradient_planeWave e₀ Real.contDiff_sin 0 x₀, hinner, sub_zero,
      Real.deriv_sin, Real.cos_zero, one_smul]
  have hrad : radialDeriv (u 0) x₀ = 0 := by
    rw [radialDeriv_def, radialUnit_def, hgrad, hx₀_norm, inv_one, one_smul, hinner]
  rw [angularGradSq_def, hgrad, he₀, hrad, hx₀_norm]
  norm_num

/-- Outgoing spherical wave `u(t, x) = χ₀(2 ‖x‖ - 1) · φ(‖x‖ - t) / ‖x‖` in 3D. -/
def outgoingSphericalWave3D (φ : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if x = 0 then 0 else Real.smoothTransition (2 * ‖x‖ - 1) * φ (‖x‖ - t) / ‖x‖

/-- Definitional unfolding of `PDE.DispersiveStrichartz.outgoingSphericalWave3D`. -/
theorem outgoingSphericalWave3D_def (φ : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    outgoingSphericalWave3D φ t x =
      if x = 0 then 0 else Real.smoothTransition (2 * ‖x‖ - 1) * φ (‖x‖ - t) / ‖x‖ := by
  rfl

/-- Spacetime regularity `C^n` across all of `ℝ × ℝ³` (including `x = 0`) of the cut-off outgoing
spherical wave `outgoingSphericalWave3D φ` whenever `φ` is `C^n`. -/
theorem contDiff_outgoingSphericalWave3D {n : ℕ∞} {φ : ℝ → ℝ} (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (Function.uncurry (outgoingSphericalWave3D φ)) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t, x⟩
  rcases eq_or_ne x 0 with rfl | hx
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)) :=
      isOpen_univ.prod Metric.isOpen_ball
    filter_upwards [hopen.mem_nhds ⟨trivial, Metric.mem_ball_self (by norm_num)⟩] with ⟨s, y⟩
      ⟨_, hy⟩
    rw [Metric.mem_ball, dist_zero_right] at hy
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [outgoingSphericalWave3D_def]
    · simp [outgoingSphericalWave3D_def, hy0,
        Real.smoothTransition.zero_of_nonpos (by linarith : 2 * ‖y‖ - 1 ≤ 0)]
  · have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))) :=
      isOpen_univ.prod isOpen_ne
    have hnorm : ContDiffAt ℝ n (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ ‖p.2‖) (t, x) :=
      (contDiffAt_norm ℝ hx).comp (t, x) contDiffAt_snd
    have hcd : ContDiffAt ℝ n
        (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          Real.smoothTransition (2 * ‖p.2‖ - 1) * φ (‖p.2‖ - p.1) / ‖p.2‖) (t, x) :=
      (((Real.smoothTransition.contDiff (n := n)).contDiffAt.comp (t, x)
        ((contDiffAt_const.mul hnorm).sub contDiffAt_const)).mul
        (hφ.contDiffAt.comp (t, x) (hnorm.sub contDiffAt_fst))).div
        hnorm (norm_ne_zero_iff.mpr hx)
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨trivial, hx⟩] with ⟨s, y⟩ ⟨_, hy⟩
    simp [outgoingSphericalWave3D_def, Set.mem_compl_singleton_iff.mp hy]

/-- Every `C²` cut-off outgoing spherical wave `outgoingSphericalWave3D φ` solves the 3D
homogeneous wave equation `□ u = 0` on the exterior region `{1 < ‖x‖}`. -/
theorem waveOperator_outgoingSphericalWave3D_eq_zero {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (t : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : 1 < ‖x‖) :
    waveOperator (outgoingSphericalWave3D φ) t x = 0 := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  let U : Set (EuclideanSpace ℝ (Fin 3)) := {y | 1 < ‖y‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hU_eq : ∀ s : ℝ, ∀ y ∈ U, outgoingSphericalWave3D φ s y = φ (‖y‖ - s) * ‖y‖⁻¹ := by
    intro s y hy
    have hy0 : y ≠ 0 := norm_pos_iff.mp (by linarith [show (1 : ℝ) < ‖y‖ from hy])
    rw [outgoingSphericalWave3D_def, ite_eq_right hy0,
      Real.smoothTransition.one_of_one_le (by linarith [show (1 : ℝ) < ‖y‖ from hy]),
      one_mul, div_eq_mul_inv]
  have hdt : ∀ s : ℝ, timeDeriv (outgoingSphericalWave3D φ) s x =
      -(‖x‖⁻¹) * deriv φ (‖x‖ - s) := fun s ↦ by
    have h2 : HasDerivAt (fun r : ℝ ↦ ‖x‖⁻¹ * φ (‖x‖ - r))
        (‖x‖⁻¹ * -deriv φ (‖x‖ - s)) s :=
      (hasDerivAt_comp_sub_left (c := ‖x‖) (t := s)
        (hφ.differentiable (by norm_num) (‖x‖ - s)).hasDerivAt).const_mul ‖x‖⁻¹
    have heq : (fun r ↦ outgoingSphericalWave3D φ r x) = fun r ↦ ‖x‖⁻¹ * φ (‖x‖ - r) :=
      funext fun r ↦ by rw [hU_eq r x hx, mul_comm]
    rw [timeDeriv_def, heq, h2.deriv]
    ring
  have hdtt : timeSecondDeriv (outgoingSphericalWave3D φ) t x =
      ‖x‖⁻¹ * deriv (deriv φ) (‖x‖ - t) := by
    have hd1 : Differentiable ℝ (deriv φ) := differentiable_deriv_of_contDiff_two hφ
    have h2 : HasDerivAt (fun s : ℝ ↦ -(‖x‖⁻¹) * deriv φ (‖x‖ - s))
        (-(‖x‖⁻¹) * -deriv (deriv φ) (‖x‖ - t)) t :=
      (hasDerivAt_comp_sub_left (c := ‖x‖) (t := t) (hd1 (‖x‖ - t)).hasDerivAt).const_mul
        (-(‖x‖⁻¹))
    have heq : (fun s ↦ timeDeriv (outgoingSphericalWave3D φ) s x) =
        fun s ↦ -(‖x‖⁻¹) * deriv φ (‖x‖ - s) := funext hdt
    rw [timeSecondDeriv_def, heq, h2.deriv]
    ring
  let F : ℝ → ℝ := fun r ↦ φ (r - t) * r⁻¹
  have hF_cd : ContDiffAt ℝ 2 F ‖x‖ :=
    (hφ.contDiffAt.comp ‖x‖ (contDiffAt_id.sub contDiffAt_const)).mul (contDiffAt_inv ℝ hx_norm)
  have hΔ_eq : Δ (outgoingSphericalWave3D φ t) x =
      Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ F ‖y‖) x :=
    laplacian_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) (hU_eq t))
  have hdF_pt : ∀ r : ℝ, 0 < r →
      HasDerivAt F (deriv φ (r - t) * r⁻¹ - φ (r - t) * (r ^ 2)⁻¹) r := fun r hr ↦ by
    have h1 : HasDerivAt (fun q : ℝ ↦ φ (q - t)) (deriv φ (r - t)) r :=
      hasDerivAt_comp_sub_right (c := t) (t := r)
        (hφ.differentiable (by norm_num) (r - t)).hasDerivAt
    exact (h1.mul (hasDerivAt_inv hr.ne')).congr_deriv (by ring)
  have hdF_val : deriv F ‖x‖ = deriv φ (‖x‖ - t) * ‖x‖⁻¹ - φ (‖x‖ - t) * (‖x‖ ^ 2)⁻¹ :=
    (hdF_pt ‖x‖ (by linarith)).deriv
  have hdF_ev : deriv F =ᶠ[𝓝 ‖x‖]
      fun r : ℝ ↦ deriv φ (r - t) * r⁻¹ - φ (r - t) * (r ^ 2)⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds (by linarith : (0 : ℝ) < ‖x‖)] with r hr
    exact (hdF_pt r hr).deriv
  have hdFF_val : deriv (deriv F) ‖x‖ =
      deriv (deriv φ) (‖x‖ - t) * ‖x‖⁻¹ - 2 * deriv φ (‖x‖ - t) * (‖x‖ ^ 2)⁻¹ +
        2 * φ (‖x‖ - t) * (‖x‖ ^ 3)⁻¹ := by
    have hd1 : Differentiable ℝ (deriv φ) := differentiable_deriv_of_contDiff_two hφ
    have hA1 : HasDerivAt (fun q : ℝ ↦ deriv φ (q - t)) (deriv (deriv φ) (‖x‖ - t)) ‖x‖ :=
      hasDerivAt_comp_sub_right (c := t) (t := ‖x‖) (hd1 (‖x‖ - t)).hasDerivAt
    have hA2 : HasDerivAt (fun q : ℝ ↦ q⁻¹) (-(‖x‖ ^ 2)⁻¹) ‖x‖ := hasDerivAt_inv hx_norm
    have hB1 : HasDerivAt (fun q : ℝ ↦ φ (q - t)) (deriv φ (‖x‖ - t)) ‖x‖ :=
      hasDerivAt_comp_sub_right (c := t) (t := ‖x‖)
        (hφ.differentiable (by norm_num) (‖x‖ - t)).hasDerivAt
    have hB2 : HasDerivAt (fun q : ℝ ↦ (q ^ 2)⁻¹) (-2 * (‖x‖ ^ 3)⁻¹) ‖x‖ := by
      refine ((hasDerivAt_pow 2 ‖x‖).inv (pow_ne_zero 2 hx_norm)).congr_deriv ?_
      field_simp [hx_norm]
      ring
    have hAB : HasDerivAt (fun r : ℝ ↦ deriv φ (r - t) * r⁻¹ - φ (r - t) * (r ^ 2)⁻¹)
        ((deriv (deriv φ) (‖x‖ - t) * ‖x‖⁻¹ + deriv φ (‖x‖ - t) * -(‖x‖ ^ 2)⁻¹) -
          (deriv φ (‖x‖ - t) * (‖x‖ ^ 2)⁻¹ + φ (‖x‖ - t) * (-2 * (‖x‖ ^ 3)⁻¹))) ‖x‖ :=
      (hA1.mul hA2).sub (hB1.mul hB2)
    rw [hdF_ev.deriv_eq, hAB.deriv]
    ring
  rw [waveOperator_def, hdtt, hΔ_eq, ContDiffAt.laplacian_comp_norm hF_cd hx0,
    finrank_euclideanSpace_fin, hdF_val, hdFF_val]
  field_simp [hx_norm]
  ring

private lemma outgoingBump3D_eq_zero_of_lt {s : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ - s < 2) :
    outgoingSphericalWave3D bump23 s x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [outgoingSphericalWave3D_def]
  · rw [outgoingSphericalWave3D_def, ite_eq_right hx0,
      bump23_eq_zero_of_notMem fun hcc ↦ by linarith [hcc.1], mul_zero, zero_div]

private lemma outgoingBump3D_eq_zero_of_gt {s : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : 3 < ‖x‖ - s) (hx0 : x ≠ 0) :
    outgoingSphericalWave3D bump23 s x = 0 := by
  rw [outgoingSphericalWave3D_def, ite_eq_right hx0,
    bump23_eq_zero_of_notMem fun hcc ↦ by linarith [hcc.2], mul_zero, zero_div]

private lemma outgoingBump3D_timeDeriv_eq_zero_of_lt {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < 3 / 2) :
    timeDeriv (outgoingSphericalWave3D bump23) t x = 0 := by
  have hev : (fun s ↦ outgoingSphericalWave3D bump23 s x) =ᶠ[𝓝 t] 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hs
    exact outgoingBump3D_eq_zero_of_lt (by linarith [ht.1, hs.2])
  simp [timeDeriv_def, hev.deriv_eq]

private lemma waveOperator_outgoingBump3D_eq_zero {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 3)) :
    waveOperator (outgoingSphericalWave3D bump23) t x = 0 := by
  by_cases hx : 1 < ‖x‖
  · exact waveOperator_outgoingSphericalWave3D_eq_zero (contDiff_bump23.of_le (by norm_num)) t hx
  · have hx_lt : ‖x‖ < 5 / 4 := by linarith
    have hev_s : ∀ s ∈ Metric.ball t (1 / 4), outgoingSphericalWave3D bump23 s =ᶠ[𝓝 x] 0 := by
      intro s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hs
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx_lt] with y hy
      exact outgoingBump3D_eq_zero_of_lt (by linarith [ht.1, hs.2])
    have hdtt : timeSecondDeriv (outgoingSphericalWave3D bump23) t x = 0 := by
      have hdt_ev : (fun s ↦ timeDeriv (outgoingSphericalWave3D bump23) s x) =ᶠ[𝓝 t] 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with s hs
        have hev_t : (fun r ↦ outgoingSphericalWave3D bump23 r x) =ᶠ[𝓝 s] 0 := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hs] with r hr
          exact (hev_s r hr).eq_of_nhds
        simp [timeDeriv_def, hev_t.deriv_eq]
      simp [timeSecondDeriv_def, hdt_ev.deriv_eq]
    have hΔ : Δ (outgoingSphericalWave3D bump23 t) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦
        (notMem_tsupport_iff_eventuallyEq.mpr
          (hev_s t (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))))
          (TauCeti.tsupport_laplacian_subset _ h)
    simp [waveOperator_def, hdtt, hΔ]

private lemma annulus3D_isCompact :
    IsCompact ({x : EuclideanSpace ℝ (Fin 3) | 3 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 9 / 2}) :=
  isCompact_iff_isClosed_bounded.mpr
    ⟨(isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const),
      isBounded_iff_forall_norm_le.mpr ⟨9 / 2, fun _ hx ↦ hx.2⟩⟩

private lemma waveEnergy_outgoingBump3D_pos :
    0 < waveEnergy volume (outgoingSphericalWave3D bump23) 0 := by
  let u := outgoingSphericalWave3D bump23
  have hu : ContDiff ℝ ∞ (Function.uncurry u) := contDiff_outgoingSphericalWave3D contDiff_bump23
  have hcont : Continuous (waveEnergyDensity u 0) :=
    continuous_waveEnergyDensity_slice_wit (hu.of_le (by norm_num)) 0
  have hcs : HasCompactSupport (waveEnergyDensity u 0) := by
    refine HasCompactSupport.of_support_subset_isCompact annulus3D_isCompact fun x hx ↦
      by_contra fun hxn ↦ hx ?_
    have hlt_or : ‖x‖ < 3 / 2 ∨ 9 / 2 < ‖x‖ := by
      by_contra h
      push Not at h
      exact hxn h
    have hev : ∀ s ∈ Metric.ball (0 : ℝ) (1 / 4), u s =ᶠ[𝓝 x] 0 := fun s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hs
      rcases hlt_or with hlt | hgt
      · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with y hy
        exact outgoingBump3D_eq_zero_of_lt (by linarith [hs.2])
      · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
        exact outgoingBump3D_eq_zero_of_gt (by linarith [hs.1]) (norm_pos_iff.mp (by linarith))
    have hgrad : ∇ (u 0) x = 0 := by
      simp [gradient, (hev 0 (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))).fderiv_eq]
    have hdt : timeDeriv u 0 x = 0 := by
      have hev0 : (fun s ↦ u s x) =ᶠ[𝓝 0] 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with s hs
        exact (hev s hs).eq_of_nhds
      simp [timeDeriv_def, hev0.deriv_eq]
    simp [waveEnergyDensity_def, hdt, hgrad]
  by_contra hle
  have heq : waveEnergy volume u 0 = 0 :=
    le_antisymm (not_lt.mp hle) (waveEnergy_nonneg volume u 0)
  have hdens := eq_zero_on_open_of_setIntegral_eq_zero_wit isOpen_univ hcont
    (waveEnergyDensity_nonneg u 0) (hcont.integrable_of_hasCompactSupport hcs).integrableOn
    (by simpa only [waveEnergy_def, Measure.restrict_univ] using heq)
  have hgrad0 : ∀ x, fderiv ℝ (u 0) x = 0 := fun x ↦ by
    have hd := hdens x trivial
    rw [waveEnergyDensity_def] at hd
    have hgn : ‖∇ (u 0) x‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg (timeDeriv u 0 x), sq_nonneg ‖∇ (u 0) x‖]
    have hg0 : ∇ (u 0) x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hgn)
    rw [← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).apply_symm_apply
      (fderiv ℝ (u 0) x)]
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))) (∇ (u 0) x) = 0
    rw [hg0, map_zero]
  let x₀ : EuclideanSpace ℝ (Fin 3) := (5 / 2 : ℝ) • EuclideanSpace.single 0 1
  have hdiff : Differentiable ℝ (u 0) :=
    ((hu.of_le (by norm_num)).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)).differentiable one_ne_zero
  have hconst : u 0 x₀ = u 0 0 := is_const_of_fderiv_eq_zero hdiff hgrad0 x₀ 0
  have hx₀_norm : ‖x₀‖ = 5 / 2 := by
    simp [x₀, norm_smul]
  have hx₀_ne : x₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hu0_pos : 0 < u 0 x₀ := by
    dsimp only [u]
    rw [outgoingSphericalWave3D_def, ite_eq_right hx₀_ne, hx₀_norm, sub_zero]
    have hst : 0 < Real.smoothTransition (2 * (5 / 2 : ℝ) - 1) :=
      Real.smoothTransition.pos_of_pos (by norm_num)
    have hψ_pos : 0 < bump23 (5 / 2) := bump23_pos_five_halves
    positivity
  have hu0_zero : u 0 0 = 0 := by simp [u, outgoingSphericalWave3D_def]
  linarith

private lemma morawetzFlux_outgoingBump3D_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : 1 < ‖x‖) :
    -(timeDeriv (outgoingSphericalWave3D bump23) 0 x *
      morawetzMultiplier (outgoingSphericalWave3D bump23 0) x) =
      (deriv bump23 ‖x‖ * ‖x‖⁻¹) ^ 2 := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  have hU : IsOpen {y : EuclideanSpace ℝ (Fin 3) | 1 < ‖y‖} :=
    isOpen_lt continuous_const continuous_norm
  have hdt : timeDeriv (outgoingSphericalWave3D bump23) 0 x = -(‖x‖⁻¹) * deriv bump23 ‖x‖ := by
    have h2 : HasDerivAt (fun r : ℝ ↦ ‖x‖⁻¹ * bump23 (‖x‖ - r))
        (‖x‖⁻¹ * -deriv bump23 (‖x‖ - 0)) 0 :=
      (hasDerivAt_comp_sub_left (c := ‖x‖) (t := 0)
        ((contDiff_bump23.of_le (by norm_num)).differentiable one_ne_zero (‖x‖ - 0)).hasDerivAt
      ).const_mul ‖x‖⁻¹
    have heq : (fun r ↦ outgoingSphericalWave3D bump23 r x) =
        fun r ↦ ‖x‖⁻¹ * bump23 (‖x‖ - r) := funext fun r ↦ by
      rw [outgoingSphericalWave3D_def, ite_eq_right hx0,
        Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 2 * ‖x‖ - 1),
        one_mul, div_eq_mul_inv, mul_comm]
    rw [timeDeriv_def, heq, h2.deriv, sub_zero]
    ring
  have hgrad : ∇ (outgoingSphericalWave3D bump23 0) x =
      (deriv bump23 ‖x‖ * ‖x‖⁻¹ - bump23 ‖x‖ * (‖x‖ ^ 2)⁻¹) • radialUnit x := by
    let F : ℝ → ℝ := fun r ↦ bump23 r * r⁻¹
    have hev : outgoingSphericalWave3D bump23 0 =ᶠ[𝓝 x] fun y ↦ F ‖y‖ := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hy0 : y ≠ 0 := norm_pos_iff.mp (by linarith [show (1 : ℝ) < ‖y‖ from hy])
      rw [outgoingSphericalWave3D_def, ite_eq_right hy0,
        Real.smoothTransition.one_of_one_le
          (by linarith [show (1 : ℝ) < ‖y‖ from hy] : (1 : ℝ) ≤ 2 * ‖y‖ - 1),
        one_mul, div_eq_mul_inv, sub_zero]
    have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (radialUnit x)) x :=
      (TauCeti.hasFDerivAt_norm_of_ne hx0).congr_fderiv
        (by ext v; simp [radialUnit_def])
    have hdF : HasDerivAt F (deriv bump23 ‖x‖ * ‖x‖⁻¹ - bump23 ‖x‖ * (‖x‖ ^ 2)⁻¹) ‖x‖ :=
      (((contDiff_bump23.of_le (by norm_num)).differentiable one_ne_zero ‖x‖).hasDerivAt.mul
        (hasDerivAt_inv hx_norm)).congr_deriv (by ring)
    have hcomp : HasGradientAt (fun y ↦ F ‖y‖)
        ((deriv bump23 ‖x‖ * ‖x‖⁻¹ - bump23 ‖x‖ * (‖x‖ ^ 2)⁻¹) • radialUnit x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (hdF.comp_hasFDerivAt x hnorm).congr_fderiv ?_
      ext v
      simp [smul_eq_mul]
    rw [hev.gradient_eq, hcomp.gradient]
  have hmult : morawetzMultiplier (outgoingSphericalWave3D bump23 0) x =
      deriv bump23 ‖x‖ * ‖x‖⁻¹ := by
    rw [morawetzMultiplier_def, radialDeriv_def, hgrad, real_inner_smul_left,
      inner_self_radialUnit_of_ne hx0, finrank_euclideanSpace_fin,
      outgoingSphericalWave3D_def, ite_eq_right hx0,
      Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 2 * ‖x‖ - 1),
      one_mul, sub_zero]
    field_simp [hx_norm]
    ring
  rw [hdt, hmult]
  ring

private lemma morawetzFlux_outgoingBump3D_neg :
    ∫ x, timeDeriv (outgoingSphericalWave3D bump23) 0 x *
      morawetzMultiplier (outgoingSphericalWave3D bump23 0) x ∂volume < 0 := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    -(timeDeriv (outgoingSphericalWave3D bump23) 0 x *
      morawetzMultiplier (outgoingSphericalWave3D bump23 0) x)
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ by
    by_cases hx : 1 < ‖x‖
    · dsimp only [g]; rw [morawetzFlux_outgoingBump3D_eq hx]; exact sq_nonneg _
    · have hdt := outgoingBump3D_timeDeriv_eq_zero_of_lt ⟨le_rfl, zero_le_one⟩
        (by linarith : ‖x‖ < 3 / 2)
      simp [g, hdt]
  have hg_cont : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    by_cases hx : 1 < ‖x‖
    · have hU : IsOpen {y : EuclideanSpace ℝ (Fin 3) | 1 < ‖y‖} :=
        isOpen_lt continuous_const continuous_norm
      refine ContinuousAt.congr ?_
        (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦
          (morawetzFlux_outgoingBump3D_eq hy).symm)
      have hnorm : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x :=
        continuous_norm.continuousAt
      have hcont_d : Continuous (deriv bump23) :=
        contDiff_bump23.continuous_deriv (by norm_num)
      exact ((hcont_d.continuousAt.comp hnorm).mul (hnorm.inv₀ (by linarith))).pow 2
    · have hev : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
          (by linarith : ‖x‖ < 3 / 2)] with y hy
        have hdt := outgoingBump3D_timeDeriv_eq_zero_of_lt ⟨le_rfl, zero_le_one⟩ hy
        simp [g, hdt]
      exact continuousAt_const.congr hev.symm
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact annulus3D_isCompact fun x hx ↦
      by_contra fun hxn ↦ hx ?_
    have hlt_or : ‖x‖ < 3 / 2 ∨ 9 / 2 < ‖x‖ := by
      by_contra h
      push Not at h
      exact hxn h
    rcases hlt_or with hlt | hgt
    · have hdt := outgoingBump3D_timeDeriv_eq_zero_of_lt ⟨le_rfl, zero_le_one⟩ hlt
      simp [g, hdt]
    · dsimp only [g]
      rw [morawetzFlux_outgoingBump3D_eq (by linarith)]
      have hev : bump23 =ᶠ[𝓝 ‖x‖] 0 := by
        filter_upwards [isOpen_Ioi.mem_nhds (by linarith : (3 : ℝ) < ‖x‖)] with r hr
        exact bump23_eq_zero_of_notMem fun hcc ↦ by linarith [Set.mem_Ioi.mp hr, hcc.2]
      simp [hev.deriv_eq]
  obtain ⟨r, hr_mem, hr_ne⟩ := exists_deriv_bump23_ne_zero
  let x₀ : EuclideanSpace ℝ (Fin 3) := r • EuclideanSpace.single 0 1
  have hx₀_norm : ‖x₀‖ = r := by
    simp [x₀, norm_smul, abs_of_pos (by linarith [hr_mem.1] : 0 < r)]
  have hg_pos : 0 < ∫ x, g x ∂volume :=
    positive_integral_of_continuous_nonneg_of_pos hg_cont hg_nonneg
      (hg_cont.integrable_of_hasCompactSupport hg_supp) (x₀ := x₀) (by
        dsimp only [g]
        rw [morawetzFlux_outgoingBump3D_eq (by linarith [hr_mem.1]), hx₀_norm]
        exact sq_pos_of_ne_zero (mul_ne_zero hr_ne (inv_ne_zero (by linarith [hr_mem.1]))))
  simpa only [g, integral_neg, neg_pos] using hg_pos

/-- **3D compactly supported off-origin spherical-wave witness**: constructs an explicit nonzero
`C^∞` outgoing spherical wave on `EuclideanSpace ℝ (Fin 3)` supported in `{3 / 2 ≤ ‖x‖ ≤ 9 / 2}`
for `t ∈ [0, 1]`, witnessing `□ u = 0`, positive energy, finite-speed vanishing on
`closedBall 0 (3 / 2 - t)`, `wave_morawetz_integrated_identity`, and
`wave_morawetz_integrated_dispersion_le` with strictly negative initial Morawetz boundary flux. -/
theorem outgoingSphericalWave3D_morawetz_and_cone_witness :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, waveOperator u t x = 0) ∧
      0 < waveEnergy volume u 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 2 - t), u t x = 0) ∧
      (∫ x, timeDeriv u 0 x * morawetzMultiplier (u 0) x ∂volume < 0) ∧
      (∫ t in (0 : ℝ)..1, ∫ x, ‖x‖⁻¹ * angularGradSq (u t) x ∂volume ≤
        ∫ x, timeDeriv u 0 x * morawetzMultiplier (u 0) x ∂volume -
          ∫ x, timeDeriv u 1 x * morawetzMultiplier (u 1) x ∂volume) := by
  let u := outgoingSphericalWave3D bump23
  have hu : ContDiff ℝ ∞ (Function.uncurry u) := contDiff_outgoingSphericalWave3D contDiff_bump23
  let K : Set (EuclideanSpace ℝ (Fin 3)) := {x | 3 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 9 / 2}
  have hK0 : (0 : EuclideanSpace ℝ (Fin 3)) ∉ K := fun h ↦ by
    have : (3 / 2 : ℝ) ≤ ‖(0 : EuclideanSpace ℝ (Fin 3))‖ := h.1
    norm_num at this
  have hsupp : ∀ s ∈ Set.Icc (0 : ℝ) 1, tsupport (u s) ⊆ K := fun s hs ↦
    closure_minimal (fun x hx ↦ ⟨not_lt.mp fun h ↦
      hx (outgoingBump3D_eq_zero_of_lt (by linarith [hs.1])),
      not_lt.mp fun h ↦
        hx (outgoingBump3D_eq_zero_of_gt (by linarith [hs.2]) (norm_pos_iff.mp (by linarith)))⟩)
      annulus3D_isCompact.isClosed
  have hcone : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 2 - t), u t x = 0 :=
    fun t ht x hx ↦ wave_finiteSpeed_closedBall_vanishing (hu.of_le (by norm_num))
      ht.1 (ht.2.trans (by norm_num)) (by norm_num)
      (fun y hy ↦ outgoingBump3D_eq_zero_of_lt
        (by rw [Metric.mem_ball, dist_zero_right] at hy; linarith))
      (fun y hy ↦ outgoingBump3D_timeDeriv_eq_zero_of_lt ⟨le_rfl, zero_le_one⟩
        (by rwa [Metric.mem_ball, dist_zero_right] at hy))
      (fun s hs y _ ↦ waveOperator_outgoingBump3D_eq_zero ⟨hs.1, hs.2.trans ht.2⟩ y) x hx
  exact ⟨u, hu, fun _ ht x ↦ waveOperator_outgoingBump3D_eq_zero ht x,
    waveEnergy_outgoingBump3D_pos, hcone, morawetzFlux_outgoingBump3D_neg,
    wave_morawetz_integrated_dispersion_le (by rw [finrank_euclideanSpace_fin])
      (hu.of_le (by norm_num)) zero_le_one ⟨K, annulus3D_isCompact, hK0, hsupp⟩
      fun _ ht x ↦ waveOperator_outgoingBump3D_eq_zero ht x⟩

end PDE.DispersiveStrichartz

end
