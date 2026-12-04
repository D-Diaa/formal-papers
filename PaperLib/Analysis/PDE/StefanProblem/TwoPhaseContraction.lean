/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.StefanProblem.Defs
public import PaperLib.Analysis.PDE.StefanProblem.PhaseLayerPotentials

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import PaperLib.Analysis.PDE.OnePhaseStefan.SingleLayerPotential
import PaperLib.Analysis.PDE.OnePhaseStefan.VolterraContraction

/-!
# Coupled Two-Phase Stefan Volterra Operator, Continuity, and Contraction Estimates

Coupled two-phase Stefan Volterra integral formulation for bounded continuous interface gradient
densities on `(0, T]`, trajectory regularity and differentiation, causal horizon invariance of
time-scaled single-phase layer potentials, on-curve continuity, uniform `L∞` bounds, and the
uniform `O(√(t - t₀))` Lipschitz contraction estimate (valid up to `t₀ = 0` for merely continuous
linearly bounded initial profiles) under standard Lean axioms.

## Main definitions

* `PaperLib.StefanProblem.twoPhaseCurve`: interface trajectory reconstructed from bounded
  continuous interface gradient densities `(vl, vs)`.
* `PaperLib.StefanProblem.twoPhaseVolterraStepOp`: coupled two-phase Volterra fixed-point operator
  `(ℱ_l, ℱ_s)` evaluated along `s` and `L - s`.
* `PaperLib.StefanProblem.IsTwoPhaseVolterraPair`: finite-horizon `[0, T]` two-phase Volterra pair
  predicate.

## Main results

* `PaperLib.StefanProblem.twoPhaseCurve_lip`,
  `PaperLib.StefanProblem.twoPhaseCurve_hasDerivWithinAt`,
  `PaperLib.StefanProblem.twoPhaseCurve_eq_on_past`: Lipschitz regularity, relative
  differentiability on `(0, T]`, and causal past dependence of `twoPhaseCurve`.
* `PaperLib.StefanProblem.phaseLayerTempX_congr_horizon`: causal horizon invariance of
  `phaseLayerTempX` for bounded `Ioc`-continuous densities.
* `PaperLib.StefanProblem.continuousOn_twoPhaseVolterraStepOp`: continuity on `(0, t₁]` and causal
  past agreement on `(0, t₀]` of `twoPhaseVolterraStepOp`.
* `PaperLib.StefanProblem.abs_twoPhaseVolterraStepOp_le`: horizon-uniform `L∞` bound on
  `twoPhaseVolterraStepOp` for bounded density pairs.
* `PaperLib.StefanProblem.abs_twoPhaseVolterraStepOp_sub_le`: uniform `O(√(t - t₀))` contraction
  estimate for `twoPhaseVolterraStepOp` independent of `t₀`, `t₁`, and `D`.

## References

* J. R. Cannon and M. Primicerio, *A two phase Stefan problem with flux boundary conditions*,
  Ann. Mat. Pura Appl. (4) **88** (1971), 193–205.
* J. R. Cannon, *The One-Dimensional Heat Equation*, Addison-Wesley, 1984.
* A. Fasano and M. Primicerio, *General free-boundary problems for the heat equation, I*,
  J. Math. Anal. Appl. **57** (1977), 694–723.
-/

public section

open Filter MeasureTheory Set Topology
open PaperLib.PDE

namespace PaperLib.StefanProblem

/-! ### 1. Definitions, Curve Regularity, and Causal Horizon Congruence -/

section DefsAndCurve

/-- Associated interface trajectory
`s(t) = s₀ + γ⁻¹ * ∫ τ in 0..t, (-k_l * vl τ + k_s * vs τ)` for a two-phase Volterra density pair
`(vl, vs)`. -/
@[expose] noncomputable def twoPhaseCurve (M : _root_.StefanProblem.TwoPhaseMaterial) (s₀ : ℝ)
    (vl vs : ℝ → ℝ) (t : ℝ) : ℝ :=
  s₀ + (∫ τ in (0 : ℝ)..t, (-M.liquidConductivity * vl τ + M.solidConductivity * vs τ)) /
    M.latentHeatVol

/-- Initial interface position `twoPhaseCurve M s₀ vl vs 0 = s₀`. -/
@[simp] theorem twoPhaseCurve_zero (M : _root_.StefanProblem.TwoPhaseMaterial) (s₀ : ℝ)
    (vl vs : ℝ → ℝ) : twoPhaseCurve M s₀ vl vs 0 = s₀ := by
  simp [twoPhaseCurve]

/-- Explicit integral characterization of `twoPhaseCurve`. -/
theorem twoPhaseCurve_eq_add_div (M : _root_.StefanProblem.TwoPhaseMaterial) (s₀ : ℝ)
    (vl vs : ℝ → ℝ) (t : ℝ) :
    twoPhaseCurve M s₀ vl vs t =
      s₀ + (∫ τ in (0 : ℝ)..t, (-M.liquidConductivity * vl τ + M.solidConductivity * vs τ)) /
        M.latentHeatVol := rfl

/-- Coupled two-phase Volterra step operator `ℱ(vl, vs) = (ℱ_l(vl, vs), ℱ_s(vl, vs))` returning the
liquid and solid interface gradient layer integrals along `s = twoPhaseCurve M s₀ vl vs` and
`r = L - s`. -/
@[expose] noncomputable def twoPhaseVolterraStepOp (T : ℝ)
    (M : _root_.StefanProblem.TwoPhaseMaterial) (s₀ : ℝ) (Tl₀ Ts₀ q_c q_f : ℝ → ℝ)
    (vl vs : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  let s := twoPhaseCurve M s₀ vl vs
  (fun t ↦ 2 * phaseLayerTempX M.liquidDiffusivity T s₀
      (fun x ↦ Tl₀ x - M.meltingTemp) (fun τ ↦ q_c τ / M.liquidConductivity) s vl (s t) t,
   fun t ↦ 2 * phaseLayerTempX M.solidDiffusivity T (M.domainLength - s₀)
      (fun y ↦ M.meltingTemp - Ts₀ (M.domainLength - y))
      (fun τ ↦ q_f τ / M.solidConductivity) (fun τ ↦ M.domainLength - s τ) vs
      (M.domainLength - s t) t)

/-- Liquid component of `twoPhaseVolterraStepOp`. -/
theorem twoPhaseVolterraStepOp_fst (T : ℝ) (M : _root_.StefanProblem.TwoPhaseMaterial) (s₀ : ℝ)
    (Tl₀ Ts₀ q_c q_f vl vs : ℝ → ℝ) (t : ℝ) :
    (twoPhaseVolterraStepOp T M s₀ Tl₀ Ts₀ q_c q_f vl vs).1 t =
      2 * phaseLayerTempX M.liquidDiffusivity T s₀
        (fun x ↦ Tl₀ x - M.meltingTemp) (fun τ ↦ q_c τ / M.liquidConductivity)
        (twoPhaseCurve M s₀ vl vs) vl (twoPhaseCurve M s₀ vl vs t) t := rfl

/-- Solid component of `twoPhaseVolterraStepOp`. -/
theorem twoPhaseVolterraStepOp_snd (T : ℝ) (M : _root_.StefanProblem.TwoPhaseMaterial) (s₀ : ℝ)
    (Tl₀ Ts₀ q_c q_f vl vs : ℝ → ℝ) (t : ℝ) :
    (twoPhaseVolterraStepOp T M s₀ Tl₀ Ts₀ q_c q_f vl vs).2 t =
      2 * phaseLayerTempX M.solidDiffusivity T (M.domainLength - s₀)
        (fun y ↦ M.meltingTemp - Ts₀ (M.domainLength - y))
        (fun τ ↦ q_f τ / M.solidConductivity)
        (fun τ ↦ M.domainLength - twoPhaseCurve M s₀ vl vs τ) vs
        (M.domainLength - twoPhaseCurve M s₀ vl vs t) t := rfl

/-- Finite-horizon two-phase Volterra pair `(vl, vs, s)` on `[0, T]`: `vl` and `vs` are continuous
and uniformly bounded on `(0, T]`, `s` is the associated trajectory in `(0, L)` on `[0, T]`, and
`(vl, vs)` solves the coupled Volterra fixed-point system on `(0, T]`. -/
structure IsTwoPhaseVolterraPair (T : ℝ) (M : _root_.StefanProblem.TwoPhaseMaterial)
    (s₀ : ℝ) (Tl₀ Ts₀ q_c q_f : ℝ → ℝ) (vl vs s : ℝ → ℝ) : Prop where
  /-- Positivity of horizon `T`. -/ T_pos : 0 < T
  /-- Continuity of `vl` on `(0, T]`. -/ vl_continuousOn : ContinuousOn vl (Set.Ioc 0 T)
  /-- Continuity of `vs` on `(0, T]`. -/ vs_continuousOn : ContinuousOn vs (Set.Ioc 0 T)
  /-- Uniform bound on `(vl, vs)` on `(0, T]`. -/
  densities_bdd : ∃ Mv : ℝ, 0 ≤ Mv ∧ ∀ τ ∈ Set.Ioc 0 T, |vl τ| ≤ Mv ∧ |vs τ| ≤ Mv
  /-- Interface trajectory identity on `[0, T]`. -/
  curve_eq : ∀ t ∈ Set.Icc 0 T, s t = twoPhaseCurve M s₀ vl vs t
  /-- Interface containment in `(0, L)` on `[0, T]`. -/
  interface_mem_Ioo : ∀ t ∈ Set.Icc 0 T, s t ∈ Set.Ioo 0 M.domainLength
  /-- Liquid Volterra equation on `(0, T]`. -/
  vl_volterra : ∀ t ∈ Set.Ioc 0 T,
    vl t = 2 * phaseLayerTempX M.liquidDiffusivity T s₀
      (fun x ↦ Tl₀ x - M.meltingTemp) (fun τ ↦ q_c τ / M.liquidConductivity) s vl (s t) t
  /-- Solid Volterra equation on `(0, T]`. -/
  vs_volterra : ∀ t ∈ Set.Ioc 0 T,
    vs t = 2 * phaseLayerTempX M.solidDiffusivity T (M.domainLength - s₀)
      (fun y ↦ M.meltingTemp - Ts₀ (M.domainLength - y))
      (fun τ ↦ q_f τ / M.solidConductivity) (fun τ ↦ M.domainLength - s τ) vs
      (M.domainLength - s t) t

private noncomputable def zeroAtZero (f : ℝ → ℝ) (τ : ℝ) : ℝ := if τ = 0 then 0 else f τ

private theorem zeroAtZero_eqOn_Ioc (f : ℝ → ℝ) (T : ℝ) :
    Set.EqOn (zeroAtZero f) f (Set.Ioc 0 T) := fun τ hτ ↦ by
  simp only [zeroAtZero, hτ.1.ne', ↓reduceIte]

private theorem abs_zeroAtZero_le {T M : ℝ} {f : ℝ → ℝ} (hM : 0 ≤ M)
    (hf : ∀ τ ∈ Set.Ioc 0 T, |f τ| ≤ M) : ∀ τ ∈ Set.Icc 0 T, |zeroAtZero f τ| ≤ M := by
  intro τ hτ
  rcases eq_or_lt_of_le hτ.1 with rfl | hpos
  · simp [zeroAtZero, hM]
  · simp only [zeroAtZero, hpos.ne', ↓reduceIte]; exact hf τ ⟨hpos, hτ.2⟩

private theorem curvePotentialX_zeroAtZero {T : ℝ} (hT : 0 ≤ T) (γ μ : ℝ → ℝ) (x t : ℝ) :
    curvePotentialX T γ (zeroAtZero μ) x t = curvePotentialX T γ μ x t := by
  rw [curvePotentialX_def, curvePotentialX_def, intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_of_le hT]
  exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by
    simp only [zeroAtZero, hτ.1.ne', ↓reduceIte]

private theorem zeroAtZero_comp_div {α : ℝ} (hα : 0 < α) (f : ℝ → ℝ) :
    (fun σ ↦ zeroAtZero f (σ / α)) = zeroAtZero (fun σ ↦ f (σ / α)) := funext fun σ ↦ by
  simp only [zeroAtZero, div_eq_zero_iff, hα.ne', or_false]

private theorem phaseLayerTempX_zeroAtZero {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (r₀ : ℝ)
    (u₀ q r v : ℝ → ℝ) (x t : ℝ) :
    phaseLayerTempX α T r₀ u₀ q r (zeroAtZero v) x t = phaseLayerTempX α T r₀ u₀ q r v x t := by
  rw [phaseLayerTempX_eq_stefanLayerTempX, phaseLayerTempX_eq_stefanLayerTempX,
    stefanLayerTempX_def, stefanLayerTempX_def,
    zeroAtZero_comp_div hα, curvePotentialX_zeroAtZero (mul_nonneg hα.le hT),
    curvePotentialX_zeroAtZero (mul_nonneg hα.le hT)]

private theorem intervalIntegrable_of_continuousOn_Ioc_bdd {T M a b : ℝ} {f : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hf_c : ContinuousOn f (Set.Ioc 0 T)) (hf_b : ∀ τ ∈ Set.Ioc 0 T, |f τ| ≤ M) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M)).mono'
    ((hf_c.mono (Set.Ioc_subset_Ioc ha hb)).aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hf_b τ ⟨ha.trans_lt hτ.1, hτ.2.trans hb⟩

/-- Global Lipschitz bound on `[0, T]` for `twoPhaseCurve M s₀ vl vs` when `(vl, vs)` is continuous
and uniformly bounded by `Mb` on `(0, T]`. -/
theorem twoPhaseCurve_lip {T Mb : ℝ} {M : _root_.StefanProblem.TwoPhaseMaterial} {s₀ : ℝ}
    {vl vs : ℝ → ℝ}
    (hvl_c : ContinuousOn vl (Set.Ioc 0 T)) (hvs_c : ContinuousOn vs (Set.Ioc 0 T))
    (hvb : ∀ τ ∈ Set.Ioc 0 T, |vl τ| ≤ Mb ∧ |vs τ| ≤ Mb) :
    ∀ a ∈ Set.Icc 0 T, ∀ b ∈ Set.Icc 0 T,
      |twoPhaseCurve M s₀ vl vs a - twoPhaseCurve M s₀ vl vs b| ≤
        ((M.liquidConductivity + M.solidConductivity) / M.latentHeatVol * Mb) * |a - b| := by
  let g : ℝ → ℝ := fun τ ↦ -M.liquidConductivity * vl τ + M.solidConductivity * vs τ
  have hg_c : ContinuousOn g (Set.Ioc 0 T) :=
    (continuousOn_const.mul hvl_c).add (continuousOn_const.mul hvs_c)
  have hg_b : ∀ τ ∈ Set.Ioc 0 T, |g τ| ≤ (M.liquidConductivity + M.solidConductivity) * Mb := by
    intro τ hτ
    have htri := abs_add_le (-M.liquidConductivity * vl τ) (M.solidConductivity * vs τ)
    rw [abs_mul, abs_neg, abs_of_pos M.liquidConductivity_pos, abs_mul,
      abs_of_pos M.solidConductivity_pos] at htri
    nlinarith [(hvb τ hτ).1, (hvb τ hτ).2, M.liquidConductivity_pos, M.solidConductivity_pos]
  intro a ha b hb
  have hi_a : IntervalIntegrable g volume 0 a :=
    intervalIntegrable_of_continuousOn_Ioc_bdd le_rfl ha.1 ha.2 hg_c hg_b
  have hi_ab : IntervalIntegrable g volume a b := by
    rcases le_total a b with hle | hge
    · exact intervalIntegrable_of_continuousOn_Ioc_bdd ha.1 hle hb.2 hg_c hg_b
    · exact (intervalIntegrable_of_continuousOn_Ioc_bdd hb.1 hge ha.2 hg_c hg_b).symm
  have hdiff : twoPhaseCurve M s₀ vl vs a - twoPhaseCurve M s₀ vl vs b =
      -(∫ τ in a..b, g τ) / M.latentHeatVol := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals hi_a hi_ab
    simp only [twoPhaseCurve, g]
    rw [← hadj]; ring
  rw [hdiff, abs_div, abs_neg, abs_of_pos M.latentHeatVol_pos, ← Real.norm_eq_abs]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := (M.liquidConductivity + M.solidConductivity) * Mb) (f := g) fun τ hτ ↦ by
      rw [Real.norm_eq_abs]
      have hmem : τ ∈ Set.Ioc 0 T := by
        rcases le_total a b with hle | hge
        · rw [Set.uIoc_of_le hle] at hτ; exact ⟨ha.1.trans_lt hτ.1, hτ.2.trans hb.2⟩
        · rw [Set.uIoc_of_ge hge] at hτ; exact ⟨hb.1.trans_lt hτ.1, hτ.2.trans ha.2⟩
      exact hg_b τ hmem
  rw [abs_sub_comm b a] at hnorm
  calc ‖∫ τ in a..b, g τ‖ / M.latentHeatVol
      ≤ ((M.liquidConductivity + M.solidConductivity) * Mb * |a - b|) / M.latentHeatVol :=
        div_le_div_of_nonneg_right hnorm M.latentHeatVol_pos.le
    _ = ((M.liquidConductivity + M.solidConductivity) / M.latentHeatVol * Mb) * |a - b| := by ring

/-- Relative differentiability of `twoPhaseCurve M s₀ vl vs` within `[0, T]` at every
`t ∈ (0, T]` when `(vl, vs)` is continuous and uniformly bounded on `(0, T]`. -/
theorem twoPhaseCurve_hasDerivWithinAt {T Mb : ℝ}
    {M : _root_.StefanProblem.TwoPhaseMaterial} {s₀ : ℝ} {vl vs : ℝ → ℝ}
    (hvl_c : ContinuousOn vl (Set.Ioc 0 T)) (hvs_c : ContinuousOn vs (Set.Ioc 0 T))
    (hvb : ∀ τ ∈ Set.Ioc 0 T, |vl τ| ≤ Mb ∧ |vs τ| ≤ Mb) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    HasDerivWithinAt (twoPhaseCurve M s₀ vl vs)
      ((-M.liquidConductivity * vl t + M.solidConductivity * vs t) / M.latentHeatVol)
      (Set.Icc 0 T) t := by
  let g : ℝ → ℝ := fun τ ↦ -M.liquidConductivity * vl τ + M.solidConductivity * vs τ
  have hg_c : ContinuousOn g (Set.Ioc 0 T) :=
    (continuousOn_const.mul hvl_c).add (continuousOn_const.mul hvs_c)
  have hg_b : ∀ τ ∈ Set.Ioc 0 T, |g τ| ≤ (M.liquidConductivity + M.solidConductivity) * Mb := by
    intro τ hτ
    have htri := abs_add_le (-M.liquidConductivity * vl τ) (M.solidConductivity * vs τ)
    rw [abs_mul, abs_neg, abs_of_pos M.liquidConductivity_pos, abs_mul,
      abs_of_pos M.solidConductivity_pos] at htri
    nlinarith [(hvb τ hτ).1, (hvb τ hτ).2, M.liquidConductivity_pos, M.solidConductivity_pos]
  set a : ℝ := t / 2
  have ha_pos : 0 < a := half_pos ht.1
  have ha_lt : a < t := half_lt_self ht.1
  have ha_le_T : a ≤ T := ha_lt.le.trans ht.2
  let clamp : ℝ → ℝ := fun τ ↦ max a (min T τ)
  have hclamp_c : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_m : ∀ τ : ℝ, clamp τ ∈ Set.Ioc 0 T := fun τ ↦
    ⟨ha_pos.trans_le (le_max_left _ _), max_le ha_le_T (min_le_left _ _)⟩
  have hclamp_id : ∀ τ ∈ Set.Icc a T, clamp τ = τ := fun τ hτ ↦ by
    simp only [clamp, min_eq_right hτ.2, max_eq_right hτ.1]
  let g_ext : ℝ → ℝ := fun τ ↦ g (clamp τ)
  have hge_c : Continuous g_ext := hg_c.comp_continuous hclamp_c hclamp_m
  have hd_int : HasDerivAt (fun u : ℝ ↦ s₀ + ((∫ τ in (0 : ℝ)..a, g τ) +
      ∫ τ in a..u, g_ext τ) / M.latentHeatVol) (g t / M.latentHeatVol) t := by
    have hd := (intervalIntegral.integral_hasStrictDerivAt_right (hge_c.intervalIntegrable a t)
      (hge_c.stronglyMeasurableAtFilter volume (𝓝 t)) hge_c.continuousAt).hasDerivAt
    have hd2 := ((hd.const_add (∫ τ in (0 : ℝ)..a, g τ)).div_const M.latentHeatVol).const_add s₀
    simpa only [g_ext, hclamp_id t ⟨ha_lt.le, ht.2⟩] using hd2
  have heq : ∀ u ∈ Set.Icc a T, twoPhaseCurve M s₀ vl vs u =
      s₀ + ((∫ τ in (0 : ℝ)..a, g τ) + ∫ τ in a..u, g_ext τ) / M.latentHeatVol := by
    intro u hu
    have hi1 := intervalIntegrable_of_continuousOn_Ioc_bdd le_rfl ha_pos.le ha_le_T hg_c hg_b
    have hi2 := intervalIntegrable_of_continuousOn_Ioc_bdd ha_pos.le hu.1 hu.2 hg_c hg_b
    rw [twoPhaseCurve, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    congr 3; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hu.1] at hτ
    simp only [g_ext, hclamp_id τ ⟨hτ.1, hτ.2.trans hu.2⟩]
  refine (hd_int.hasDerivWithinAt (s := Set.Icc 0 T)).congr_of_eventuallyEq ?_
    (heq t ⟨ha_lt.le, ht.2⟩)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds ha_lt)] with u hu hua
  exact heq u ⟨hua.le, hu.2⟩

/-- Causal past agreement of `twoPhaseCurve` on `[0, t₀]` when two density pairs agree on
`(0, t₀]`. -/
theorem twoPhaseCurve_eq_on_past {t₀ : ℝ} {M : _root_.StefanProblem.TwoPhaseMaterial}
    {s₀ : ℝ} {vl₁ vs₁ vl₂ vs₂ : ℝ → ℝ}
    (hpast : ∀ τ ∈ Set.Ioc 0 t₀, vl₁ τ = vl₂ τ ∧ vs₁ τ = vs₂ τ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 t₀) :
    twoPhaseCurve M s₀ vl₁ vs₁ t = twoPhaseCurve M s₀ vl₂ vs₂ t := by
  simp only [twoPhaseCurve, intervalIntegral.integral_of_le ht.1]
  congr 2; refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
  have h := hpast τ ⟨hτ.1, hτ.2.trans ht.2⟩
  rw [h.1, h.2]

private theorem twoPhaseCurve_diff_tail {t₀ t₁ Mb D : ℝ}
    {M : _root_.StefanProblem.TwoPhaseMaterial} {s₀ : ℝ} {vl₁ vs₁ vl₂ vs₂ : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀)
    (hvl₁_c : ContinuousOn vl₁ (Set.Ioc 0 t₁)) (hvs₁_c : ContinuousOn vs₁ (Set.Ioc 0 t₁))
    (hvl₂_c : ContinuousOn vl₂ (Set.Ioc 0 t₁)) (hvs₂_c : ContinuousOn vs₂ (Set.Ioc 0 t₁))
    (hvb₁ : ∀ τ ∈ Set.Ioc 0 t₁, |vl₁ τ| ≤ Mb ∧ |vs₁ τ| ≤ Mb)
    (hvb₂ : ∀ τ ∈ Set.Ioc 0 t₁, |vl₂ τ| ≤ Mb ∧ |vs₂ τ| ≤ Mb)
    (htail : ∀ τ ∈ Set.Ioc t₀ t₁, |vl₁ τ - vl₂ τ| ≤ D ∧ |vs₁ τ - vs₂ τ| ≤ D)
    {a b : ℝ} (ha : a ∈ Set.Icc t₀ t₁) (hb : b ∈ Set.Icc a t₁) :
    |(twoPhaseCurve M s₀ vl₁ vs₁ b - twoPhaseCurve M s₀ vl₁ vs₁ a) -
      (twoPhaseCurve M s₀ vl₂ vs₂ b - twoPhaseCurve M s₀ vl₂ vs₂ a)| ≤
      ((M.liquidConductivity + M.solidConductivity) / M.latentHeatVol) * D * (b - a) := by
  let g₁ : ℝ → ℝ := fun τ ↦ -M.liquidConductivity * vl₁ τ + M.solidConductivity * vs₁ τ
  let g₂ : ℝ → ℝ := fun τ ↦ -M.liquidConductivity * vl₂ τ + M.solidConductivity * vs₂ τ
  have hg₁_c : ContinuousOn g₁ (Set.Ioc 0 t₁) :=
    (continuousOn_const.mul hvl₁_c).add (continuousOn_const.mul hvs₁_c)
  have hg₂_c : ContinuousOn g₂ (Set.Ioc 0 t₁) :=
    (continuousOn_const.mul hvl₂_c).add (continuousOn_const.mul hvs₂_c)
  have hg₁_b : ∀ τ ∈ Set.Ioc 0 t₁, |g₁ τ| ≤ (M.liquidConductivity + M.solidConductivity) * Mb := by
    intro τ hτ
    have htri := abs_add_le (-M.liquidConductivity * vl₁ τ) (M.solidConductivity * vs₁ τ)
    rw [abs_mul, abs_neg, abs_of_pos M.liquidConductivity_pos, abs_mul,
      abs_of_pos M.solidConductivity_pos] at htri
    nlinarith [(hvb₁ τ hτ).1, (hvb₁ τ hτ).2, M.liquidConductivity_pos, M.solidConductivity_pos]
  have hg₂_b : ∀ τ ∈ Set.Ioc 0 t₁, |g₂ τ| ≤ (M.liquidConductivity + M.solidConductivity) * Mb := by
    intro τ hτ
    have htri := abs_add_le (-M.liquidConductivity * vl₂ τ) (M.solidConductivity * vs₂ τ)
    rw [abs_mul, abs_neg, abs_of_pos M.liquidConductivity_pos, abs_mul,
      abs_of_pos M.solidConductivity_pos] at htri
    nlinarith [(hvb₂ τ hτ).1, (hvb₂ τ hτ).2, M.liquidConductivity_pos, M.solidConductivity_pos]
  have ha0 : 0 ≤ a := ht₀.trans ha.1
  have hi1_0a := intervalIntegrable_of_continuousOn_Ioc_bdd le_rfl ha0 ha.2 hg₁_c hg₁_b
  have hi1_ab := intervalIntegrable_of_continuousOn_Ioc_bdd ha0 hb.1 hb.2 hg₁_c hg₁_b
  have hi2_0a := intervalIntegrable_of_continuousOn_Ioc_bdd le_rfl ha0 ha.2 hg₂_c hg₂_b
  have hi2_ab := intervalIntegrable_of_continuousOn_Ioc_bdd ha0 hb.1 hb.2 hg₂_c hg₂_b
  have heq : (twoPhaseCurve M s₀ vl₁ vs₁ b - twoPhaseCurve M s₀ vl₁ vs₁ a) -
      (twoPhaseCurve M s₀ vl₂ vs₂ b - twoPhaseCurve M s₀ vl₂ vs₂ a) =
      (∫ τ in a..b, (g₁ τ - g₂ τ)) / M.latentHeatVol := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals hi1_0a hi1_ab
    have h2 := intervalIntegral.integral_add_adjacent_intervals hi2_0a hi2_ab
    simp only [twoPhaseCurve, g₁, g₂]
    rw [← h1, ← h2, intervalIntegral.integral_sub hi1_ab hi2_ab]; ring
  rw [heq, abs_div, abs_of_pos M.latentHeatVol_pos, ← Real.norm_eq_abs]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := (M.liquidConductivity + M.solidConductivity) * D) (f := fun τ ↦ g₁ τ - g₂ τ)
    fun τ hτ ↦ by
      rw [Set.uIoc_of_le hb.1] at hτ
      have hτ_tail : τ ∈ Set.Ioc t₀ t₁ := ⟨ha.1.trans_lt hτ.1, hτ.2.trans hb.2⟩
      rw [Real.norm_eq_abs, show g₁ τ - g₂ τ =
        -M.liquidConductivity * (vl₁ τ - vl₂ τ) + M.solidConductivity * (vs₁ τ - vs₂ τ) by
        dsimp [g₁, g₂]; ring]
      have htri := abs_add_le (-M.liquidConductivity * (vl₁ τ - vl₂ τ))
        (M.solidConductivity * (vs₁ τ - vs₂ τ))
      rw [abs_mul, abs_neg, abs_of_pos M.liquidConductivity_pos, abs_mul,
        abs_of_pos M.solidConductivity_pos] at htri
      nlinarith [(htail τ hτ_tail).1, (htail τ hτ_tail).2,
        M.liquidConductivity_pos, M.solidConductivity_pos]
  rw [abs_of_nonneg (sub_nonneg.mpr hb.1)] at hnorm
  calc ‖∫ τ in a..b, (g₁ τ - g₂ τ)‖ / M.latentHeatVol
      ≤ ((M.liquidConductivity + M.solidConductivity) * D * (b - a)) / M.latentHeatVol :=
        div_le_div_of_nonneg_right hnorm M.latentHeatVol_pos.le
    _ = ((M.liquidConductivity + M.solidConductivity) / M.latentHeatVol) * D * (b - a) := by ring

private theorem rescale_congr_data {α T₁ T₂ Mv : ℝ} {q v₁ v₂ : ℝ → ℝ}
    (hα : 0 < α) (hT₁ : 0 < T₁) (hT₁₂ : T₁ ≤ T₂) (hMv : 0 ≤ Mv)
    (hq : ContinuousOn q (Set.Icc 0 T₂))
    (hv₁_c : ContinuousOn v₁ (Set.Ioc 0 T₁)) (hv₂_c : ContinuousOn v₂ (Set.Ioc 0 T₂))
    (hv₁_b : ∀ τ ∈ Set.Ioc 0 T₁, |v₁ τ| ≤ Mv) (hv₂_b : ∀ τ ∈ Set.Ioc 0 T₂, |v₂ τ| ≤ Mv)
    (hv_eq : Set.EqOn v₁ v₂ (Set.Ioc 0 T₁)) :
    (∃ Mq : ℝ, ∀ σ ∈ Set.Icc 0 (α * T₂), |q (σ / α)| ≤ Mq) ∧
    AEStronglyMeasurable (fun σ ↦ q (σ / α)) (volume.restrict (Set.Ioc 0 (α * T₁))) ∧
    AEStronglyMeasurable (fun σ ↦ q (σ / α)) (volume.restrict (Set.Ioc 0 (α * T₂))) ∧
    AEStronglyMeasurable (fun σ ↦ zeroAtZero v₁ (σ / α)) (volume.restrict (Set.Ioc 0 (α * T₁))) ∧
    AEStronglyMeasurable (fun σ ↦ zeroAtZero v₂ (σ / α)) (volume.restrict (Set.Ioc 0 (α * T₂))) ∧
    (∀ σ ∈ Set.Icc 0 (α * T₁), |zeroAtZero v₁ (σ / α)| ≤ Mv) ∧
    (∀ σ ∈ Set.Icc 0 (α * T₂), |zeroAtZero v₂ (σ / α)| ≤ Mv) ∧
    Set.EqOn (fun σ ↦ zeroAtZero v₁ (σ / α)) (fun σ ↦ zeroAtZero v₂ (σ / α))
      (Set.Icc 0 (α * T₁)) := by
  have hT₂ : 0 < T₂ := hT₁.trans_le hT₁₂
  have hIcc₁ : MapsTo (fun σ : ℝ ↦ σ / α) (Set.Icc 0 (α * T₁)) (Set.Icc 0 T₁) := fun σ hσ ↦
    ⟨div_nonneg hσ.1 hα.le, (div_le_iff₀ hα).mpr (by linarith [hσ.2])⟩
  have hIcc₂ : MapsTo (fun σ : ℝ ↦ σ / α) (Set.Icc 0 (α * T₂)) (Set.Icc 0 T₂) := fun σ hσ ↦
    ⟨div_nonneg hσ.1 hα.le, (div_le_iff₀ hα).mpr (by linarith [hσ.2])⟩
  have hIoc₁ : MapsTo (fun σ : ℝ ↦ σ / α) (Set.Ioc 0 (α * T₁)) (Set.Ioc 0 T₁) := fun σ hσ ↦
    ⟨div_pos hσ.1 hα, (div_le_iff₀ hα).mpr (by linarith [hσ.2])⟩
  have hIoc₂ : MapsTo (fun σ : ℝ ↦ σ / α) (Set.Ioc 0 (α * T₂)) (Set.Ioc 0 T₂) := fun σ hσ ↦
    ⟨div_pos hσ.1 hα, (div_le_iff₀ hα).mpr (by linarith [hσ.2])⟩
  obtain ⟨τq, _, hmax_q⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT₂.le⟩
    (continuous_abs.comp_continuousOn hq)
  have hq_m₂ : AEStronglyMeasurable (fun σ ↦ q (σ / α)) (volume.restrict (Set.Ioc 0 (α * T₂))) :=
    ((hq.comp (continuous_id.div_const α).continuousOn hIcc₂).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine ⟨⟨|q τq|, fun σ hσ ↦ isMaxOn_iff.mp hmax_q (σ / α) (hIcc₂ hσ)⟩,
    hq_m₂.mono_set (Set.Ioc_subset_Ioc_right (mul_le_mul_of_nonneg_left hT₁₂ hα.le)), hq_m₂,
    ((hv₁_c.congr (zeroAtZero_eqOn_Ioc v₁ T₁)).comp
      (continuous_id.div_const α).continuousOn hIoc₁).aestronglyMeasurable measurableSet_Ioc,
    ((hv₂_c.congr (zeroAtZero_eqOn_Ioc v₂ T₂)).comp
      (continuous_id.div_const α).continuousOn hIoc₂).aestronglyMeasurable measurableSet_Ioc,
    fun σ hσ ↦ abs_zeroAtZero_le hMv hv₁_b (σ / α) (hIcc₁ hσ),
    fun σ hσ ↦ abs_zeroAtZero_le hMv hv₂_b (σ / α) (hIcc₂ hσ), fun σ hσ ↦ ?_⟩
  rcases eq_or_lt_of_le hσ.1 with rfl | hpos
  · simp [zeroAtZero]
  · simp only [zeroAtZero, (div_pos hpos hα).ne', ↓reduceIte]
    exact hv_eq (hIoc₁ ⟨hpos, hσ.2⟩)

/-- Causal horizon invariance of `phaseLayerTempX` for Lipschitz trajectories and bounded
`Ioc`-continuous densities (`0 < T₁ ≤ T₂`, `t ∈ [0, T₁]`). -/
theorem phaseLayerTempX_congr_horizon {α T₁ T₂ r₀ Lr Mv : ℝ} {u₀ q r₁ r₂ v₁ v₂ : ℝ → ℝ}
    (hα : 0 < α) (hT₁ : 0 < T₁) (hT₁₂ : T₁ ≤ T₂) (hMv : 0 ≤ Mv)
    (hq : ContinuousOn q (Set.Icc 0 T₂))
    (hr₁ : ∀ a ∈ Set.Icc 0 T₁, ∀ b ∈ Set.Icc 0 T₁, |r₁ a - r₁ b| ≤ Lr * |a - b|)
    (hr₂ : ∀ a ∈ Set.Icc 0 T₂, ∀ b ∈ Set.Icc 0 T₂, |r₂ a - r₂ b| ≤ Lr * |a - b|)
    (hv₁_c : ContinuousOn v₁ (Set.Ioc 0 T₁)) (hv₂_c : ContinuousOn v₂ (Set.Ioc 0 T₂))
    (hv₁_b : ∀ τ ∈ Set.Ioc 0 T₁, |v₁ τ| ≤ Mv) (hv₂_b : ∀ τ ∈ Set.Ioc 0 T₂, |v₂ τ| ≤ Mv)
    (hr_eq : Set.EqOn r₁ r₂ (Set.Icc 0 T₁)) (hv_eq : Set.EqOn v₁ v₂ (Set.Ioc 0 T₁))
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T₁) :
    phaseLayerTempX α T₁ r₀ u₀ q r₁ v₁ x t = phaseLayerTempX α T₂ r₀ u₀ q r₂ v₂ x t := by
  have hT₂ : 0 < T₂ := hT₁.trans_le hT₁₂
  rw [← phaseLayerTempX_zeroAtZero hα hT₁.le, ← phaseLayerTempX_zeroAtZero hα hT₂.le]
  obtain ⟨⟨Mq, hq_b⟩, hq_m₁, hq_m₂, hv₁_m, hv₂_m, hv₁_b', hv₂_b', hzv_eq⟩ :=
    rescale_congr_data hα hT₁ hT₁₂ hMv hq hv₁_c hv₂_c hv₁_b hv₂_b hv_eq
  have hIcc₁ : MapsTo (fun σ : ℝ ↦ σ / α) (Set.Icc 0 (α * T₁)) (Set.Icc 0 T₁) := fun σ hσ ↦
    ⟨div_nonneg hσ.1 hα.le, (div_le_iff₀ hα).mpr (by linarith [hσ.2])⟩
  have hIcc₂ : MapsTo (fun σ : ℝ ↦ σ / α) (Set.Icc 0 (α * T₂)) (Set.Icc 0 T₂) := fun σ hσ ↦
    ⟨div_nonneg hσ.1 hα.le, (div_le_iff₀ hα).mpr (by linarith [hσ.2])⟩
  have hr₁_lip : ∀ σ₁ ∈ Set.Icc 0 (α * T₁), ∀ σ₂ ∈ Set.Icc 0 (α * T₁),
      |r₁ (σ₁ / α) - r₁ (σ₂ / α)| ≤ (Lr / α) * |σ₁ - σ₂| := fun σ₁ hσ₁ σ₂ hσ₂ ↦ by
    have h := hr₁ (σ₁ / α) (hIcc₁ hσ₁) (σ₂ / α) (hIcc₁ hσ₂)
    rw [← sub_div, abs_div, abs_of_pos hα] at h; exact h.trans_eq (by ring)
  have hr₂_lip : ∀ σ₁ ∈ Set.Icc 0 (α * T₂), ∀ σ₂ ∈ Set.Icc 0 (α * T₂),
      |r₂ (σ₁ / α) - r₂ (σ₂ / α)| ≤ (Lr / α) * |σ₁ - σ₂| := fun σ₁ hσ₁ σ₂ hσ₂ ↦ by
    have h := hr₂ (σ₁ / α) (hIcc₂ hσ₁) (σ₂ / α) (hIcc₂ hσ₂)
    rw [← sub_div, abs_div, abs_of_pos hα] at h; exact h.trans_eq (by ring)
  have hr_eq' : Set.EqOn (fun σ ↦ r₁ (σ / α)) (fun σ ↦ r₂ (σ / α)) (Set.Icc 0 (α * T₁)) :=
    fun σ hσ ↦ hr_eq (hIcc₁ hσ)
  have hαt : α * t ∈ Set.Icc 0 (α * T₁) :=
    ⟨mul_nonneg hα.le ht.1, mul_le_mul_of_nonneg_left ht.2 hα.le⟩
  have hαT₁₂ : α * T₁ ≤ α * T₂ := mul_le_mul_of_nonneg_left hT₁₂ hα.le
  rw [phaseLayerTempX_eq_stefanLayerTempX, phaseLayerTempX_eq_stefanLayerTempX,
    stefanLayerTempX_def, stefanLayerTempX_def]
  rw [curvePotentialX_congr_horizon (L := 0) (γ₁ := fun _ ↦ 0) (γ₂ := fun _ ↦ 0) hαT₁₂
      (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) hq_m₁ hq_m₂
      (fun σ hσ ↦ hq_b σ ⟨hσ.1, hσ.2.trans hαT₁₂⟩) hq_b (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) x hαt,
    curvePotentialX_congr_horizon hαT₁₂ hr₁_lip hr₂_lip hv₁_m hv₂_m hv₁_b' hv₂_b' hr_eq'
      hzv_eq x hαt,
    curvePotentialX_congr_horizon (γ₁ := fun σ ↦ -r₁ (σ / α)) (γ₂ := fun σ ↦ -r₂ (σ / α))
      hαT₁₂
      (fun a ha b hb ↦ by
        rw [show -r₁ (a / α) - -r₁ (b / α) = -(r₁ (a / α) - r₁ (b / α)) by ring, abs_neg]
        exact hr₁_lip a ha b hb)
      (fun a ha b hb ↦ by
        rw [show -r₂ (a / α) - -r₂ (b / α) = -(r₂ (a / α) - r₂ (b / α)) by ring, abs_neg]
        exact hr₂_lip a ha b hb)
      hv₁_m hv₂_m hv₁_b' hv₂_b' (fun σ hσ ↦ congrArg Neg.neg (hr_eq' hσ)) hzv_eq x hαt]

end DefsAndCurve

/-! ### 2. Continuity, Uniform Bounds, and `O(√(t - t₀))` Contraction -/

section Contraction

private theorem integral_inv_mul_sqrt_sub_le {a b t : ℝ} (hab : a ≤ b) (hbt : b < t) :
    ∫ τ in a..b, ((t - τ) * Real.sqrt (t - τ))⁻¹ ≤ 2 / Real.sqrt (t - b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [intervalIntegral.integral_same]; positivity
  · let Φ : ℝ → ℝ := fun τ ↦ 2 * (Real.sqrt (t - τ))⁻¹
    have hΦ_d : ∀ τ ∈ Set.Icc a b, HasDerivAt Φ (((t - τ) * Real.sqrt (t - τ))⁻¹) τ := by
      intro τ hτ
      have hpos : 0 < t - τ := sub_pos.mpr (hτ.2.trans_lt hbt)
      have hsub : HasDerivAt (fun s : ℝ ↦ t - s) (-1) τ := by
        simpa using (hasDerivAt_id' τ).const_sub t
      have hsq : HasDerivAt (fun s : ℝ ↦ Real.sqrt (t - s)) (-1 / (2 * Real.sqrt (t - τ))) τ := by
        simpa [div_eq_mul_inv, mul_comm] using hsub.sqrt hpos.ne'
      refine ((hsq.inv (Real.sqrt_pos.mpr hpos).ne').const_mul 2).congr_deriv ?_
      rw [Real.sq_sqrt hpos.le]; field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
    have hf_c : ContinuousOn (fun τ : ℝ ↦ ((t - τ) * Real.sqrt (t - τ))⁻¹) (Set.Icc a b) :=
      ContinuousOn.inv₀ ((continuousOn_const.sub continuousOn_id).mul
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub continuousOn_id)))
        fun τ hτ ↦ mul_ne_zero (sub_pos.mpr (hτ.2.trans_lt hbt)).ne'
          (Real.sqrt_pos.mpr (sub_pos.mpr (hτ.2.trans_lt hbt))).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le
      (fun τ hτ ↦ (hΦ_d τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ hΦ_d τ ⟨hτ.1.le, hτ.2.le⟩) (hf_c.intervalIntegrable_of_Icc hlt.le)
    rw [hftc]; dsimp only [Φ]; rw [div_eq_mul_inv]
    linarith [show 0 ≤ 2 * (Real.sqrt (t - a))⁻¹ by positivity]

private theorem abs_causalHeatKernelX_sub_of_ge {σ₀ W B_sep : ℝ}
    (hσ₀ : 0 < σ₀) (hB_nn : 0 ≤ B_sep)
    (hB : ∀ ⦃z : ℝ⦄, σ₀ ≤ |z| → ∀ σ : ℝ,
      causalHeatKernel z σ ≤ B_sep ∧ |causalHeatKernelX z σ| ≤ B_sep * |z| ∧
        |causalHeatKernelXX z σ| ≤ B_sep * (1 + z ^ 2))
    {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Set.Icc σ₀ W) (hz₂ : z₂ ∈ Set.Icc σ₀ W) (σ : ℝ) :
    |causalHeatKernelX z₁ σ - causalHeatKernelX z₂ σ| ≤ (B_sep * (1 + W ^ 2)) * |z₁ - z₂| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z ↦ causalHeatKernelX z σ) (f' := fun z ↦ causalHeatKernelXX z σ)
    (s := Set.Icc σ₀ W) (x := z₂) (y := z₁) (C := B_sep * (1 + W ^ 2))
    (fun z _ ↦ (hasDerivAt_causalHeatKernelX_x z σ).hasDerivWithinAt)
    (fun z hz ↦ by
      rw [Real.norm_eq_abs]
      have hz_pos : 0 < z := hσ₀.trans_le hz.1
      have hsep : σ₀ ≤ |z| := by rw [abs_of_pos hz_pos]; exact hz.1
      exact (hB hsep σ).2.2.trans (mul_le_mul_of_nonneg_left
        (by linarith [pow_le_pow_left₀ hz_pos.le hz.2 2]) hB_nn))
    (convex_Icc σ₀ W) hz₂ hz₁
  simpa only [Real.norm_eq_abs] using hmvt

private theorem continuousOn_phaseLayerTempX_onCurve {α T r₀ Lr Mw : ℝ} {u₀ q r w : ℝ → ℝ}
    (hα : 0 < α) (hT : 0 < T) (hr₀ : 0 < r₀) (hMw : 0 ≤ Mw)
    (hu₀ : ContinuousOn u₀ (Set.Icc 0 r₀)) (hbc : u₀ r₀ = 0)
    (hq : ContinuousOn q (Set.Icc 0 T))
    (hr_lip : ∀ a ∈ Set.Icc 0 T, ∀ b ∈ Set.Icc 0 T, |r a - r b| ≤ Lr * |a - b|)
    (hr_pos : ∀ t ∈ Set.Icc 0 T, 0 < r t)
    (hw_c : ContinuousOn w (Set.Ioc 0 T)) (hw_b : ∀ τ ∈ Set.Ioc 0 T, |w τ| ≤ Mw) :
    ContinuousOn (fun t ↦ 2 * phaseLayerTempX α T r₀ u₀ q r w (r t) t) (Set.Ioc 0 T) := by
  set T' := α * T
  have hT' : 0 < T' := mul_pos hα hT
  have hIcc : MapsTo (fun σ : ℝ ↦ σ / α) (Set.Icc 0 T') (Set.Icc 0 T) := fun σ hσ ↦
    ⟨div_nonneg hσ.1 hα.le, (div_le_iff₀ hα).mpr (by linarith [hσ.2])⟩
  have hIoc : MapsTo (fun σ : ℝ ↦ σ / α) (Set.Ioc 0 T') (Set.Ioc 0 T) := fun σ hσ ↦
    ⟨div_pos hσ.1 hα, (div_le_iff₀ hα).mpr (by linarith [hσ.2])⟩
  set q' : ℝ → ℝ := fun σ ↦ q (σ / α)
  set r' : ℝ → ℝ := fun σ ↦ r (σ / α)
  set w' : ℝ → ℝ := fun σ ↦ zeroAtZero w (σ / α)
  obtain ⟨τq, _, hmax_q⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT.le⟩
    (continuous_abs.comp_continuousOn hq)
  have hq'_b : ∀ σ ∈ Set.Icc 0 T', |q' σ| ≤ |q τq| :=
    fun σ hσ ↦ isMaxOn_iff.mp hmax_q (σ / α) (hIcc hσ)
  have hq'_m : AEStronglyMeasurable q' (volume.restrict (Set.Ioc 0 T')) :=
    ((hq.comp (continuous_id.div_const α).continuousOn hIcc).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hr'_lip : ∀ a ∈ Set.Icc 0 T', ∀ b ∈ Set.Icc 0 T', |r' a - r' b| ≤ (Lr / α) * |a - b| :=
    fun a ha b hb ↦ by
      have h := hr_lip (a / α) (hIcc ha) (b / α) (hIcc hb)
      rw [← sub_div, abs_div, abs_of_pos hα] at h; exact h.trans_eq (by ring)
  have hr'_c : ContinuousOn r' (Set.Icc 0 T') := continuousOn_of_lipschitz_Icc hr'_lip
  have hw'_m : AEStronglyMeasurable w' (volume.restrict (Set.Ioc 0 T')) :=
    ((hw_c.congr (zeroAtZero_eqOn_Ioc w T)).comp
      (continuous_id.div_const α).continuousOn hIoc).aestronglyMeasurable measurableSet_Ioc
  have hw'_b : ∀ σ ∈ Set.Icc 0 T', |w' σ| ≤ Mw :=
    fun σ hσ ↦ abs_zeroAtZero_le hMw hw_b (σ / α) (hIcc hσ)
  have hc_init : ContinuousOn (fun σ ↦ initPotentialX r₀ u₀ (r' σ) σ) (Set.Ioc 0 T') := by
    intro σ hσ
    have hmap : ContinuousWithinAt (fun u : ℝ ↦ (r' u, u)) (Set.Ioc 0 T') σ :=
      ((hr'_c σ ⟨hσ.1.le, hσ.2⟩).mono Set.Ioc_subset_Icc_self).prodMk continuousWithinAt_id
    exact (continuousAt_initPotential_derivs_pos hr₀.le hu₀ hbc (r' σ)
      hσ.1).1.comp_continuousWithinAt_of_eq hmap rfl
  have hc_0 : ContinuousOn (fun σ ↦ curvePotentialX T' (fun _ ↦ 0) q' (r' σ) σ) (Set.Icc 0 T') := by
    intro σ hσ
    have hmap : ContinuousWithinAt (fun u : ℝ ↦ (r' u, u)) (Set.Icc 0 T') σ :=
      (hr'_c σ hσ).prodMk continuousWithinAt_id
    exact (offCurve_c21_curvePotential (γ := fun _ ↦ 0) continuousOn_const hq'_m hq'_b hσ
      (hr_pos (σ / α) (hIcc hσ)).ne').1.1.comp_continuousWithinAt_of_eq hmap rfl
  have hc_r : ContinuousOn (fun σ ↦ curvePotentialX T' r' w' (r' σ) σ) (Set.Icc 0 T') :=
    continuousOn_onCurve_curvePotentialX hT'.le hr'_lip hw'_m hw'_b
  have hc_nr : ContinuousOn (fun σ ↦ curvePotentialX T' (fun τ ↦ -r' τ) w' (r' σ) σ)
      (Set.Icc 0 T') := by
    intro σ hσ
    have hmap : ContinuousWithinAt (fun u : ℝ ↦ (r' u, u)) (Set.Icc 0 T') σ :=
      (hr'_c σ hσ).prodMk continuousWithinAt_id
    have hpos := hr_pos (σ / α) (hIcc hσ)
    exact (offCurve_c21_curvePotential (γ := fun τ ↦ -r' τ) hr'_c.neg hw'_m hw'_b hσ
      (by linarith : r' σ ≠ -r' σ)).1.1.comp_continuousWithinAt_of_eq hmap rfl
  have hcomp : ContinuousOn (fun σ ↦ 2 * stefanLayerTempX T' r₀ u₀ q' r' w' (r' σ) σ)
      (Set.Ioc 0 T') :=
    continuousOn_const.mul ((((hc_init.add (continuousOn_const.mul
      (hc_0.mono Set.Ioc_subset_Icc_self))).add (hc_r.mono Set.Ioc_subset_Icc_self)).add
        (hc_nr.mono Set.Ioc_subset_Icc_self)).congr fun _ _ ↦ stefanLayerTempX_def ..)
  refine (hcomp.comp (by fun_prop : ContinuousOn (fun t : ℝ ↦ α * t) (Set.Ioc 0 T))
    (fun t (ht : t ∈ Set.Ioc 0 T) ↦ ⟨mul_pos hα ht.1, mul_le_mul_of_nonneg_left ht.2 hα.le⟩)).congr
    fun t _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← phaseLayerTempX_zeroAtZero hα hT.le, phaseLayerTempX_eq_stefanLayerTempX]
  simp only [r', q', w', T', mul_div_cancel_left₀ t hα.ne']

/-- Continuity on `(0, t₁]` and causal past agreement on `(0, t₀]` of `twoPhaseVolterraStepOp`. -/
theorem continuousOn_twoPhaseVolterraStepOp {T t₀ t₁ Mb : ℝ}
    {M : _root_.StefanProblem.TwoPhaseMaterial} {s₀ : ℝ} {Tl₀ Ts₀ q_c q_f wl₁ vs₁ wl₂ vs₂ : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (ht₁ : t₁ ≤ T) (hMb : 0 ≤ Mb)
    (hs₀ : s₀ ∈ Set.Ioo 0 M.domainLength)
    (hTl₀_cont : ContinuousOn Tl₀ (Set.Icc 0 s₀)) (hTl₀_s₀ : Tl₀ s₀ = M.meltingTemp)
    (hTs₀_cont : ContinuousOn Ts₀ (Set.Icc s₀ M.domainLength)) (hTs₀_s₀ : Ts₀ s₀ = M.meltingTemp)
    (hqc_cont : ContinuousOn q_c (Set.Icc 0 T)) (hqf_cont : ContinuousOn q_f (Set.Icc 0 T))
    (hwl₁_c : ContinuousOn wl₁ (Set.Ioc 0 t₁)) (hvs₁_c : ContinuousOn vs₁ (Set.Ioc 0 t₁))
    (hwl₂_c : ContinuousOn wl₂ (Set.Ioc 0 t₁)) (hvs₂_c : ContinuousOn vs₂ (Set.Ioc 0 t₁))
    (hvb₁ : ∀ τ ∈ Set.Ioc 0 t₁, |wl₁ τ| ≤ Mb ∧ |vs₁ τ| ≤ Mb)
    (hvb₂ : ∀ τ ∈ Set.Ioc 0 t₁, |wl₂ τ| ≤ Mb ∧ |vs₂ τ| ≤ Mb)
    (hpast : ∀ τ ∈ Set.Ioc 0 t₀, wl₁ τ = wl₂ τ ∧ vs₁ τ = vs₂ τ)
    (hs₁_Ioo : ∀ t ∈ Set.Icc 0 t₁, twoPhaseCurve M s₀ wl₁ vs₁ t ∈ Set.Ioo 0 M.domainLength) :
    let F₁ := twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f wl₁ vs₁
    let F₂ := twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f wl₂ vs₂
    ContinuousOn F₁.1 (Set.Ioc 0 t₁) ∧ ContinuousOn F₁.2 (Set.Ioc 0 t₁) ∧
      ∀ t ∈ Set.Ioc 0 t₀, F₁.1 t = F₂.1 t ∧ F₁.2 t = F₂.2 t := by
  dsimp only
  have ht₁_pos : 0 < t₁ := ht₀.trans_lt hlt
  set s₁ := twoPhaseCurve M s₀ wl₁ vs₁
  set s₂ := twoPhaseCurve M s₀ wl₂ vs₂
  set Ls := (M.liquidConductivity + M.solidConductivity) / M.latentHeatVol * Mb
  have hs₁_lip := twoPhaseCurve_lip (M := M) (s₀ := s₀) hwl₁_c hvs₁_c hvb₁
  have hs₂_lip := twoPhaseCurve_lip (M := M) (s₀ := s₀) hwl₂_c hvs₂_c hvb₂
  have hr₁_lip : ∀ a ∈ Set.Icc 0 t₁, ∀ b ∈ Set.Icc 0 t₁,
      |(M.domainLength - s₁ a) - (M.domainLength - s₁ b)| ≤ Ls * |a - b| := fun a ha b hb ↦ by
    rw [show M.domainLength - s₁ a - (M.domainLength - s₁ b) = -(s₁ a - s₁ b) by ring, abs_neg]
    exact hs₁_lip a ha b hb
  have hr₂_lip : ∀ a ∈ Set.Icc 0 t₁, ∀ b ∈ Set.Icc 0 t₁,
      |(M.domainLength - s₂ a) - (M.domainLength - s₂ b)| ≤ Ls * |a - b| := fun a ha b hb ↦ by
    rw [show M.domainLength - s₂ a - (M.domainLength - s₂ b) = -(s₂ a - s₂ b) by ring, abs_neg]
    exact hs₂_lip a ha b hb
  have hqc₁ : ContinuousOn (fun τ ↦ q_c τ / M.liquidConductivity) (Set.Icc 0 t₁) :=
    (hqc_cont.mono (Set.Icc_subset_Icc_right ht₁)).div_const _
  have hqf₁ : ContinuousOn (fun τ ↦ q_f τ / M.solidConductivity) (Set.Icc 0 t₁) :=
    (hqf_cont.mono (Set.Icc_subset_Icc_right ht₁)).div_const _
  refine ⟨continuousOn_phaseLayerTempX_onCurve M.liquidDiffusivity_pos ht₁_pos hs₀.1 hMb
      (hTl₀_cont.sub continuousOn_const) (by simp [hTl₀_s₀]) hqc₁ hs₁_lip
      (fun t ht ↦ (hs₁_Ioo t ht).1) hwl₁_c (fun τ hτ ↦ (hvb₁ τ hτ).1),
    continuousOn_phaseLayerTempX_onCurve M.solidDiffusivity_pos ht₁_pos (sub_pos.mpr hs₀.2) hMb
      (continuousOn_const.sub (hTs₀_cont.comp (continuous_const.sub continuous_id).continuousOn
        fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩))
      (by simp [hTs₀_s₀]) hqf₁ hr₁_lip (fun t ht ↦ sub_pos.mpr (hs₁_Ioo t ht).2)
      hvs₁_c (fun τ hτ ↦ (hvb₁ τ hτ).2),
    fun t ht ↦ ?_⟩
  have ht₀_pos : 0 < t₀ := ht.1.trans_le ht.2
  have hs_eq : Set.EqOn s₁ s₂ (Set.Icc 0 t₀) := fun τ hτ ↦ twoPhaseCurve_eq_on_past hpast hτ
  have hsub_cc : Set.Icc 0 t₀ ⊆ Set.Icc 0 t₁ := Set.Icc_subset_Icc_right hlt.le
  have hsub_oc : Set.Ioc 0 t₀ ⊆ Set.Ioc 0 t₁ := Set.Ioc_subset_Ioc_right hlt.le
  constructor
  · change 2 * phaseLayerTempX M.liquidDiffusivity t₁ s₀ (fun x ↦ Tl₀ x - M.meltingTemp)
      (fun τ ↦ q_c τ / M.liquidConductivity) s₁ wl₁ (s₁ t) t =
      2 * phaseLayerTempX M.liquidDiffusivity t₁ s₀ (fun x ↦ Tl₀ x - M.meltingTemp)
      (fun τ ↦ q_c τ / M.liquidConductivity) s₂ wl₂ (s₂ t) t
    rw [hs_eq ⟨ht.1.le, ht.2⟩]; congr 1
    have h1 := phaseLayerTempX_congr_horizon (r₀ := s₀) (u₀ := fun x ↦ Tl₀ x - M.meltingTemp)
      M.liquidDiffusivity_pos ht₀_pos hlt.le hMb hqc₁
      (fun a ha b hb ↦ hs₁_lip a (hsub_cc ha) b (hsub_cc hb)) hs₁_lip
      (hwl₁_c.mono hsub_oc) hwl₁_c (fun τ hτ ↦ (hvb₁ τ (hsub_oc hτ)).1) (fun τ hτ ↦ (hvb₁ τ hτ).1)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (s₂ t) ⟨ht.1.le, ht.2⟩
    have h2 := phaseLayerTempX_congr_horizon (r₀ := s₀) (u₀ := fun x ↦ Tl₀ x - M.meltingTemp)
      M.liquidDiffusivity_pos ht₀_pos hlt.le hMb hqc₁
      (fun a ha b hb ↦ hs₁_lip a (hsub_cc ha) b (hsub_cc hb)) hs₂_lip
      (hwl₁_c.mono hsub_oc) hwl₂_c (fun τ hτ ↦ (hvb₁ τ (hsub_oc hτ)).1) (fun τ hτ ↦ (hvb₂ τ hτ).1)
      hs_eq (fun τ hτ ↦ (hpast τ hτ).1) (s₂ t) ⟨ht.1.le, ht.2⟩
    exact h1.symm.trans h2
  · change 2 * phaseLayerTempX M.solidDiffusivity t₁ (M.domainLength - s₀)
      (fun y ↦ M.meltingTemp - Ts₀ (M.domainLength - y)) (fun τ ↦ q_f τ / M.solidConductivity)
      (fun τ ↦ M.domainLength - s₁ τ) vs₁ (M.domainLength - s₁ t) t =
      2 * phaseLayerTempX M.solidDiffusivity t₁ (M.domainLength - s₀)
      (fun y ↦ M.meltingTemp - Ts₀ (M.domainLength - y)) (fun τ ↦ q_f τ / M.solidConductivity)
      (fun τ ↦ M.domainLength - s₂ τ) vs₂ (M.domainLength - s₂ t) t
    rw [hs_eq ⟨ht.1.le, ht.2⟩]; congr 1
    have h1 := phaseLayerTempX_congr_horizon (r₀ := M.domainLength - s₀)
      (u₀ := fun y ↦ M.meltingTemp - Ts₀ (M.domainLength - y))
      M.solidDiffusivity_pos ht₀_pos hlt.le hMb hqf₁
      (fun a ha b hb ↦ hr₁_lip a (hsub_cc ha) b (hsub_cc hb)) hr₁_lip
      (hvs₁_c.mono hsub_oc) hvs₁_c (fun τ hτ ↦ (hvb₁ τ (hsub_oc hτ)).2) (fun τ hτ ↦ (hvb₁ τ hτ).2)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (M.domainLength - s₂ t) ⟨ht.1.le, ht.2⟩
    have h2 := phaseLayerTempX_congr_horizon (r₀ := M.domainLength - s₀)
      (u₀ := fun y ↦ M.meltingTemp - Ts₀ (M.domainLength - y))
      M.solidDiffusivity_pos ht₀_pos hlt.le hMb hqf₁
      (fun a ha b hb ↦ hr₁_lip a (hsub_cc ha) b (hsub_cc hb)) hr₂_lip
      (hvs₁_c.mono hsub_oc) hvs₂_c (fun τ hτ ↦ (hvb₁ τ (hsub_oc hτ)).2) (fun τ hτ ↦ (hvb₂ τ hτ).2)
      (fun τ hτ ↦ by dsimp only; rw [hs_eq hτ]) (fun τ hτ ↦ (hpast τ hτ).2)
      (M.domainLength - s₂ t) ⟨ht.1.le, ht.2⟩
    exact h1.symm.trans h2

private theorem abs_two_mul_phaseLayerTempX_le {α T t₁ r₀ L σ₀ B_sep M₀ C₀ Mq M₁ Λ₁ : ℝ}
    {u₀ q r w : ℝ → ℝ}
    (hα : 0 < α) (ht₁ : 0 < t₁) (ht₁T : t₁ ≤ T) (hr₀ : 0 < r₀) (hr₀L : r₀ ≤ L)
    (hσ₀ : 0 < σ₀) (hB_pos : 0 < B_sep) (hM₀ : 0 ≤ M₀) (hC₀ : 0 ≤ C₀) (hMq : 0 ≤ Mq)
    (hM₁ : 0 ≤ M₁) (hΛ₁ : 0 ≤ Λ₁)
    (hB : ∀ ⦃z : ℝ⦄, σ₀ ≤ |z| → ∀ σ : ℝ,
      causalHeatKernel z σ ≤ B_sep ∧ |causalHeatKernelX z σ| ≤ B_sep * |z| ∧
        |causalHeatKernelXX z σ| ≤ B_sep * (1 + z ^ 2))
    (hu₀_c : ContinuousOn u₀ (Set.Icc 0 r₀))
    (hu₀_b : ∀ y ∈ Set.Icc 0 r₀, 0 ≤ u₀ y ∧ u₀ y ≤ M₀ ∧ u₀ y ≤ C₀ * (r₀ - y))
    (hq_c : ContinuousOn q (Set.Icc 0 T)) (hq_b : ∀ τ ∈ Set.Icc 0 T, |q τ| ≤ Mq)
    (hr0 : r 0 = r₀)
    (hr_lip : ∀ a ∈ Set.Icc 0 t₁, ∀ b ∈ Set.Icc 0 t₁, |r a - r b| ≤ Λ₁ * |a - b|)
    (hr_rng : ∀ τ ∈ Set.Icc 0 t₁, r τ ∈ Set.Icc σ₀ L)
    (hw_c : ContinuousOn w (Set.Ioc 0 t₁)) (hw_b : ∀ τ ∈ Set.Ioc 0 t₁, |w τ| ≤ M₁)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 t₁) :
    |2 * phaseLayerTempX α t₁ r₀ u₀ q r w (r t) t| ≤
      2 * (B_sep * (2 * L) * M₀ * L + C₀ * (1 + (Λ₁ / α) * Real.sqrt (α * T) / Real.sqrt Real.pi)) +
      4 * (α * T) * B_sep * L * Mq +
      ((Λ₁ / α) * M₁ / Real.sqrt Real.pi) * Real.sqrt (α * T) +
      2 * (α * T) * B_sep * (2 * L) * M₁ := by
  have hL : 0 < L := hr₀.trans_le hr₀L
  have : 0 < T := ht₁.trans_le ht₁T
  set T' := α * t₁; set σ := α * t
  have : 0 < T' := mul_pos hα ht₁
  have hσ_pos : 0 < σ := mul_pos hα ht.1
  have hσ_le : σ ≤ T' := mul_le_mul_of_nonneg_left ht.2 hα.le
  have hT'_le : T' ≤ α * T := mul_le_mul_of_nonneg_left ht₁T hα.le
  have hIcc : MapsTo (fun u : ℝ ↦ u / α) (Set.Icc 0 T') (Set.Icc 0 t₁) := fun u hu ↦
    ⟨div_nonneg hu.1 hα.le, (div_le_iff₀ hα).mpr (by linarith [hu.2])⟩
  have hIoc : MapsTo (fun u : ℝ ↦ u / α) (Set.Ioc 0 T') (Set.Ioc 0 t₁) := fun u hu ↦
    ⟨div_pos hu.1 hα, (div_le_iff₀ hα).mpr (by linarith [hu.2])⟩
  set q' : ℝ → ℝ := fun u ↦ q (u / α)
  set r' : ℝ → ℝ := fun u ↦ r (u / α)
  set w' : ℝ → ℝ := fun u ↦ zeroAtZero w (u / α)
  have hq'_b : ∀ u ∈ Set.Icc 0 T', |q' u| ≤ Mq := fun u hu ↦
    hq_b (u / α) ⟨(hIcc hu).1, (hIcc hu).2.trans ht₁T⟩
  have hq'_m : AEStronglyMeasurable q' (volume.restrict (Set.Ioc 0 T')) :=
    (((hq_c.mono (Set.Icc_subset_Icc_right ht₁T)).comp (continuous_id.div_const α).continuousOn
      hIcc).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hr'_lip : ∀ a ∈ Set.Icc 0 T', ∀ b ∈ Set.Icc 0 T', |r' a - r' b| ≤ (Λ₁ / α) * |a - b| :=
    fun a ha b hb ↦ by
      have h := hr_lip (a / α) (hIcc ha) (b / α) (hIcc hb)
      rw [← sub_div, abs_div, abs_of_pos hα] at h; exact h.trans_eq (by ring)
  have hr'_rng : ∀ u ∈ Set.Icc 0 T', r' u ∈ Set.Icc σ₀ L := fun u hu ↦ hr_rng (u / α) (hIcc hu)
  have hw'_m : AEStronglyMeasurable w' (volume.restrict (Set.Ioc 0 T')) :=
    ((hw_c.congr (zeroAtZero_eqOn_Ioc w t₁)).comp
      (continuous_id.div_const α).continuousOn hIoc).aestronglyMeasurable measurableSet_Ioc
  have hw'_b : ∀ u ∈ Set.Icc 0 T', |w' u| ≤ M₁ :=
    fun u hu ↦ abs_zeroAtZero_le hM₁ hw_b (u / α) (hIcc hu)
  have hr'σ : r' σ = r t := by simp only [r', σ, mul_div_cancel_left₀ t hα.ne']
  have hlip0 : |r t - r₀| ≤ (Λ₁ / α) * σ := by
    have h := hr_lip t ⟨ht.1.le, ht.2⟩ 0 ⟨le_rfl, ht₁.le⟩
    rw [hr0, sub_zero, abs_of_pos ht.1] at h
    exact h.trans_eq (by dsimp [σ]; field_simp [hα.ne'])
  have hb1 : |initPotentialX r₀ u₀ (r t) σ| ≤
      B_sep * (2 * L) * M₀ * L + C₀ * (1 + (Λ₁ / α) * Real.sqrt (α * T) / Real.sqrt Real.pi) := by
    have h1 := abs_initPotentialX_le_of_linear_bound hr₀ hσ₀ hB_pos hC₀ (div_nonneg hΛ₁ hα.le)
      hσ_pos (hr_rng t ⟨ht.1.le, ht.2⟩).1 hlip0 hB hu₀_c hu₀_b
    have h2 : B_sep * (r t + r₀) * M₀ * r₀ ≤ B_sep * (2 * L) * M₀ * L := by
      have hrtL := (hr_rng t ⟨ht.1.le, ht.2⟩).2
      have : 0 ≤ r t := hσ₀.le.trans (hr_rng t ⟨ht.1.le, ht.2⟩).1
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
        hB_pos.le) hM₀) hr₀L hr₀.le (by positivity)
    have h3 : (Λ₁ / α) * Real.sqrt σ / Real.sqrt Real.pi ≤
        (Λ₁ / α) * Real.sqrt (α * T) / Real.sqrt Real.pi :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (hσ_le.trans hT'_le)) (div_nonneg hΛ₁ hα.le)) (Real.sqrt_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 + (Λ₁ / α) * Real.sqrt σ /
      Real.sqrt Real.pi ≤ 1 + (Λ₁ / α) * Real.sqrt (α * T) / Real.sqrt Real.pi) hC₀]
  have hb2 : |curvePotentialX T' (fun _ ↦ 0) q' (r t) σ| ≤ (α * T) * B_sep * L * Mq := by
    rw [curvePotentialX_eq_integral_t (L := 0) (fun _ _ _ _ ↦ by simp) hq'_m hq'_b (r t)
      ⟨hσ_pos.le, hσ_le⟩, ← Real.norm_eq_abs]
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := σ)
      (C := B_sep * L * Mq) (f := fun u ↦ causalHeatKernelX (r t - 0) (σ - u) * q' u)
      fun u hu ↦ by
        rw [Set.uIoc_of_le hσ_pos.le] at hu
        rw [sub_zero, Real.norm_eq_abs, abs_mul]
        have hrt := hr_rng t ⟨ht.1.le, ht.2⟩
        have hrt_pos := hσ₀.trans_le hrt.1
        have hk := (hB (by rw [abs_of_pos hrt_pos]; exact hrt.1) (σ - u)).2.1
        rw [abs_of_pos hrt_pos] at hk
        exact mul_le_mul (hk.trans (mul_le_mul_of_nonneg_left hrt.2 hB_pos.le))
          (hq'_b u ⟨hu.1.le, hu.2.trans hσ_le⟩) (abs_nonneg _) (by positivity)
    simp only [sub_zero] at hn ⊢; rw [abs_of_pos hσ_pos] at hn
    exact hn.trans (by
      rw [show (α * T) * B_sep * L * Mq = B_sep * L * Mq * (α * T) by ring]
      exact mul_le_mul_of_nonneg_left (hσ_le.trans hT'_le) (by positivity))
  have hb3 : |curvePotentialX T' r' w' (r t) σ| ≤
      ((Λ₁ / α) * M₁ / (2 * Real.sqrt Real.pi)) * Real.sqrt (α * T) := by
    rw [curvePotentialX_eq_integral_t hr'_lip hw'_m hw'_b (r t) ⟨hσ_pos.le, hσ_le⟩, ← hr'σ]
    have h1 := abs_integral_onCurveKernelX_le_sqrt le_rfl hσ_pos.le hσ_le hr'_lip hw'_b
    rw [sub_zero, max_eq_left (div_nonneg hΛ₁ hα.le)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hσ_le.trans hT'_le))
      (by positivity))
  have hb4 : |curvePotentialX T' (fun u ↦ -r' u) w' (r t) σ| ≤ (α * T) * B_sep * (2 * L) * M₁ := by
    have hnr_lip : ∀ a ∈ Set.Icc 0 T', ∀ b ∈ Set.Icc 0 T', |-r' a - -r' b| ≤ (Λ₁ / α) * |a - b| :=
      fun a ha b hb ↦ by
        rw [show -r' a - -r' b = -(r' a - r' b) by ring, abs_neg]; exact hr'_lip a ha b hb
    rw [curvePotentialX_eq_integral_t hnr_lip hw'_m hw'_b (r t) ⟨hσ_pos.le, hσ_le⟩,
      ← Real.norm_eq_abs]
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := σ)
      (C := B_sep * (2 * L) * M₁)
      (f := fun u ↦ causalHeatKernelX (r t - -r' u) (σ - u) * w' u) fun u hu ↦ by
        rw [Set.uIoc_of_le hσ_pos.le] at hu
        rw [sub_neg_eq_add, Real.norm_eq_abs, abs_mul]
        have hrt := hr_rng t ⟨ht.1.le, ht.2⟩
        have hru := hr'_rng u ⟨hu.1.le, hu.2.trans hσ_le⟩
        have hsum_pos : 0 < r t + r' u := by linarith [hrt.1, hru.1]
        have hk := (hB (by rw [abs_of_pos hsum_pos]; linarith [hrt.1, hru.1]) (σ - u)).2.1
        rw [abs_of_pos hsum_pos] at hk
        exact mul_le_mul (hk.trans (mul_le_mul_of_nonneg_left (by linarith [hrt.2, hru.2])
          hB_pos.le)) (hw'_b u ⟨hu.1.le, hu.2.trans hσ_le⟩) (abs_nonneg _) (by positivity)
    rw [sub_zero, abs_of_pos hσ_pos] at hn
    exact hn.trans (by
      rw [show (α * T) * B_sep * (2 * L) * M₁ = B_sep * (2 * L) * M₁ * (α * T) by ring]
      exact mul_le_mul_of_nonneg_left (hσ_le.trans hT'_le) (by positivity))
  rw [← phaseLayerTempX_zeroAtZero hα ht₁.le, phaseLayerTempX_eq_stefanLayerTempX,
    stefanLayerTempX_def, abs_mul,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have h1 := abs_add_le (initPotentialX r₀ u₀ (r t) σ +
    2 * curvePotentialX T' (fun _ ↦ 0) q' (r t) σ +
    curvePotentialX T' r' w' (r t) σ) (curvePotentialX T' (fun u ↦ -r' u) w' (r t) σ)
  have h2 := abs_add_le (initPotentialX r₀ u₀ (r t) σ +
    2 * curvePotentialX T' (fun _ ↦ 0) q' (r t) σ) (curvePotentialX T' r' w' (r t) σ)
  have h3 := abs_add_le (initPotentialX r₀ u₀ (r t) σ)
    (2 * curvePotentialX T' (fun _ ↦ 0) q' (r t) σ)
  rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h3
  have halg : 2 * (((Λ₁ / α) * M₁ / (2 * Real.sqrt Real.pi)) * Real.sqrt (α * T)) =
      ((Λ₁ / α) * M₁ / Real.sqrt Real.pi) * Real.sqrt (α * T) := by ring
  linarith

/-- Horizon-uniform `L∞` bound on `twoPhaseVolterraStepOp` for bounded density pairs whose
associated trajectory stays in `[σ₀, L - σ₀]`. -/
theorem abs_twoPhaseVolterraStepOp_le {T M₀ C₀ Mq M₁ σ₀ : ℝ}
    {M : _root_.StefanProblem.TwoPhaseMaterial} {s₀ : ℝ} {Tl₀ Ts₀ q_c q_f : ℝ → ℝ}
    (hT : 0 < T) (hs₀ : s₀ ∈ Set.Ioo 0 M.domainLength)
    (hM₀ : 0 ≤ M₀) (hC₀ : 0 ≤ C₀) (hMq : 0 ≤ Mq) (hM₁ : 0 ≤ M₁) (hσ₀ : 0 < σ₀)
    (hTl₀_cont : ContinuousOn Tl₀ (Set.Icc 0 s₀))
    (hTl₀_bdd : ∀ x ∈ Set.Icc 0 s₀,
      0 ≤ Tl₀ x - M.meltingTemp ∧ Tl₀ x - M.meltingTemp ≤ M₀ ∧
        Tl₀ x - M.meltingTemp ≤ C₀ * (s₀ - x))
    (hTs₀_cont : ContinuousOn Ts₀ (Set.Icc s₀ M.domainLength))
    (hTs₀_bdd : ∀ y ∈ Set.Icc 0 (M.domainLength - s₀),
      0 ≤ M.meltingTemp - Ts₀ (M.domainLength - y) ∧
        M.meltingTemp - Ts₀ (M.domainLength - y) ≤ M₀ ∧
        M.meltingTemp - Ts₀ (M.domainLength - y) ≤ C₀ * (M.domainLength - s₀ - y))
    (hqc_cont : ContinuousOn q_c (Set.Icc 0 T)) (hqf_cont : ContinuousOn q_f (Set.Icc 0 T))
    (hqc_bdd : ∀ τ ∈ Set.Icc 0 T, |q_c τ| ≤ Mq) (hqf_bdd : ∀ τ ∈ Set.Icc 0 T, |q_f τ| ≤ Mq) :
    ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ ⦃t₁ : ℝ⦄ ⦃wl vs : ℝ → ℝ⦄, 0 < t₁ → t₁ ≤ T →
        ContinuousOn wl (Set.Ioc 0 t₁) → ContinuousOn vs (Set.Ioc 0 t₁) →
        (∀ τ ∈ Set.Ioc 0 t₁, |wl τ| ≤ M₁ ∧ |vs τ| ≤ M₁) →
        (∀ τ ∈ Set.Icc 0 t₁,
          twoPhaseCurve M s₀ wl vs τ ∈ Set.Icc σ₀ (M.domainLength - σ₀)) →
        ∀ t ∈ Set.Ioc 0 t₁,
          |(twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f wl vs).1 t| ≤ R₀ ∧
          |(twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f wl vs).2 t| ≤ R₀ := by
  obtain ⟨B_sep, hB_pos, hB⟩ := exists_causalHeatKernel_offDiag_bounds hσ₀
  have hkl := M.liquidConductivity_pos; have hαl := M.liquidDiffusivity_pos
  have hks := M.solidConductivity_pos; have hαs := M.solidDiffusivity_pos
  have hγ := M.latentHeatVol_pos; have hL := M.domainLength_pos
  set Λ₁ := (M.liquidConductivity + M.solidConductivity) / M.latentHeatVol * M₁
  have hΛ₁ : 0 ≤ Λ₁ := by positivity
  let Rphase : ℝ → ℝ → ℝ := fun α Mqp ↦
    2 * (B_sep * (2 * M.domainLength) * M₀ * M.domainLength +
      C₀ * (1 + (Λ₁ / α) * Real.sqrt (α * T) / Real.sqrt Real.pi)) +
    4 * (α * T) * B_sep * M.domainLength * Mqp +
    ((Λ₁ / α) * M₁ / Real.sqrt Real.pi) * Real.sqrt (α * T) +
    2 * (α * T) * B_sep * (2 * M.domainLength) * M₁
  set R₀ := max (Rphase M.liquidDiffusivity (Mq / M.liquidConductivity))
    (Rphase M.solidDiffusivity (Mq / M.solidConductivity)) + 1
  have hR₀ : 0 < R₀ := by
    have h1 : 0 ≤ Rphase M.liquidDiffusivity (Mq / M.liquidConductivity) := by
      dsimp [Rphase]; positivity
    exact add_pos_of_nonneg_of_pos (h1.trans (le_max_left _ _)) one_pos
  refine ⟨R₀, hR₀, fun t₁ wl vs ht₁ ht₁T hwl_c hvs_c hvb hs_rng t ht ↦ ?_⟩
  have hlip := twoPhaseCurve_lip (M := M) (s₀ := s₀) hwl_c hvs_c hvb
  have hliq := abs_two_mul_phaseLayerTempX_le (L := M.domainLength) hαl ht₁ ht₁T hs₀.1 hs₀.2.le
    hσ₀ hB_pos hM₀ hC₀ (div_nonneg hMq hkl.le) hM₁ hΛ₁ hB (hTl₀_cont.sub continuousOn_const)
    hTl₀_bdd (hqc_cont.div_const _)
    (fun τ hτ ↦ by
      rw [abs_div, abs_of_pos hkl]; exact div_le_div_of_nonneg_right (hqc_bdd τ hτ) hkl.le)
    (twoPhaseCurve_zero M s₀ wl vs) hlip
    (fun τ hτ ↦ ⟨(hs_rng τ hτ).1, by linarith only [(hs_rng τ hτ).2, hσ₀]⟩)
    hwl_c (fun τ hτ ↦ (hvb τ hτ).1) ht
  have hsol := abs_two_mul_phaseLayerTempX_le (L := M.domainLength)
    (r := fun τ ↦ M.domainLength - twoPhaseCurve M s₀ wl vs τ) hαs ht₁ ht₁T
    (sub_pos.mpr hs₀.2) (by linarith only [hs₀.1]) hσ₀ hB_pos hM₀ hC₀ (div_nonneg hMq hks.le)
    hM₁ hΛ₁ hB (continuousOn_const.sub (hTs₀_cont.comp
      (by fun_prop : ContinuousOn (fun y : ℝ ↦ M.domainLength - y) _)
      fun y hy ↦ ⟨by linarith only [hy.2], by linarith only [hy.1]⟩))
    hTs₀_bdd (hqf_cont.div_const _)
    (fun τ hτ ↦ by
      rw [abs_div, abs_of_pos hks]; exact div_le_div_of_nonneg_right (hqf_bdd τ hτ) hks.le)
    (by simp [twoPhaseCurve_zero])
    (fun a ha b hb ↦ by
      rw [show M.domainLength - twoPhaseCurve M s₀ wl vs a -
        (M.domainLength - twoPhaseCurve M s₀ wl vs b) =
        -(twoPhaseCurve M s₀ wl vs a - twoPhaseCurve M s₀ wl vs b) by ring, abs_neg]
      exact hlip a ha b hb)
    (fun τ hτ ↦ ⟨by linarith only [(hs_rng τ hτ).2], by linarith only [(hs_rng τ hτ).1, hσ₀]⟩)
    hvs_c (fun τ hτ ↦ (hvb τ hτ).2) ht
  exact ⟨hliq.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)),
    hsol.trans ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))⟩

private theorem abs_two_mul_direct_curvePotentialX_sub_le
    {α T' s₀' σ δt Mb Λb cγ D : ℝ} {r₁' r₂' w₁' w₂' : ℝ → ℝ}
    (hα : 0 < α) (hs₀'_nn : 0 ≤ s₀') (hs₀'_lt : s₀' < σ) (hσ_le : σ ≤ T')
    (hδt_pos : 0 < δt) (hδσ_eq : σ - s₀' = α * δt)
    (hMb : 0 ≤ Mb) (hΛb : 0 ≤ Λb) (hcγ : 0 ≤ cγ) (hD : 0 ≤ D)
    (hr₁'_lip : ∀ a ∈ Set.Icc 0 T', ∀ b ∈ Set.Icc 0 T', |r₁' a - r₁' b| ≤ (Λb / α) * |a - b|)
    (hr₂'_lip : ∀ a ∈ Set.Icc 0 T', ∀ b ∈ Set.Icc 0 T', |r₂' a - r₂' b| ≤ (Λb / α) * |a - b|)
    (hw₁'_m : AEStronglyMeasurable w₁' (volume.restrict (Set.Ioc 0 T')))
    (hw₂'_m : AEStronglyMeasurable w₂' (volume.restrict (Set.Ioc 0 T')))
    (hw₁'_b : ∀ u ∈ Set.Icc 0 T', |w₁' u| ≤ Mb) (hw₂'_b : ∀ u ∈ Set.Icc 0 T', |w₂' u| ≤ Mb)
    (hr'_past : Set.EqOn r₁' r₂' (Set.Icc 0 s₀')) (hw'_past : Set.EqOn w₁' w₂' (Set.Icc 0 s₀'))
    (hw'_tail : ∀ u ∈ Set.Ioc s₀' σ, |w₁' u - w₂' u| ≤ D)
    (hr'_tail : ∀ a ∈ Set.Icc s₀' σ, ∀ b ∈ Set.Icc a σ,
      |(r₁' b - r₁' a) - (r₂' b - r₂' a)| ≤ (cγ / α) * D * (b - a))
    (hr_diff_t : |r₁' σ - r₂' σ| ≤ cγ * D * δt) :
    |2 * curvePotentialX T' r₁' w₁' (r₁' σ) σ - 2 * curvePotentialX T' r₂' w₂' (r₂' σ) σ| ≤
      ((4 * cγ * Mb + Λb) / Real.sqrt (Real.pi * α)) * Real.sqrt δt * D := by
  have hσ_pos : 0 < σ := hs₀'_nn.trans_lt hs₀'_lt
  have hs₀'_le : s₀' ≤ T' := hs₀'_lt.le.trans hσ_le
  have hi1a := intervalIntegrable_curveKernelX_mul le_rfl hs₀'_nn hs₀'_le hr₁'_lip hw₁'_m hw₁'_b
    (r₁' σ) ⟨hσ_pos.le, hσ_le⟩
  have hi1b := intervalIntegrable_curveKernelX_mul hs₀'_nn hs₀'_lt.le hσ_le hr₁'_lip hw₁'_m hw₁'_b
    (r₁' σ) ⟨hσ_pos.le, hσ_le⟩
  have hi2a := intervalIntegrable_curveKernelX_mul le_rfl hs₀'_nn hs₀'_le hr₂'_lip hw₂'_m hw₂'_b
    (r₂' σ) ⟨hσ_pos.le, hσ_le⟩
  have hi2b := intervalIntegrable_curveKernelX_mul hs₀'_nn hs₀'_lt.le hσ_le hr₂'_lip hw₂'_m hw₂'_b
    (r₂' σ) ⟨hσ_pos.le, hσ_le⟩
  rw [← mul_sub, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
    curvePotentialX_eq_integral_t hr₁'_lip hw₁'_m hw₁'_b (r₁' σ) ⟨hσ_pos.le, hσ_le⟩,
    curvePotentialX_eq_integral_t hr₂'_lip hw₂'_m hw₂'_b (r₂' σ) ⟨hσ_pos.le, hσ_le⟩,
    ← intervalIntegral.integral_add_adjacent_intervals hi1a hi1b,
    ← intervalIntegral.integral_add_adjacent_intervals hi2a hi2b]
  set J_p := (∫ u in (0 : ℝ)..s₀', causalHeatKernelX (r₁' σ - r₁' u) (σ - u) * w₁' u) -
    ∫ u in (0 : ℝ)..s₀', causalHeatKernelX (r₂' σ - r₂' u) (σ - u) * w₂' u
  set J_t := (∫ u in s₀'..σ, causalHeatKernelX (r₁' σ - r₁' u) (σ - u) * w₁' u) -
    ∫ u in s₀'..σ, causalHeatKernelX (r₂' σ - r₂' u) (σ - u) * w₂' u
  have hJp : |J_p| ≤ (cγ * Mb / Real.sqrt (Real.pi * α)) * Real.sqrt δt * D := by
    dsimp only [J_p]; rw [← intervalIntegral.integral_sub hi1a hi2a, ← Real.norm_eq_abs]
    have hf_c : ContinuousOn (fun u : ℝ ↦ ((σ - u) * Real.sqrt (σ - u))⁻¹) (Set.Icc 0 s₀') :=
      ContinuousOn.inv₀ ((continuousOn_const.sub continuousOn_id).mul
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub continuousOn_id)))
        fun u hu ↦ mul_ne_zero (sub_pos.mpr (hu.2.trans_lt hs₀'_lt)).ne'
          (Real.sqrt_pos.mpr (sub_pos.mpr (hu.2.trans_lt hs₀'_lt))).ne'
    have hdom := (hf_c.intervalIntegrable_of_Icc (μ := volume) hs₀'_nn).const_mul
      ((cγ * D * δt * Mb) / (2 * Real.sqrt Real.pi))
    have hn := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun u ↦ causalHeatKernelX (r₁' σ - r₁' u) (σ - u) * w₁' u -
        causalHeatKernelX (r₂' σ - r₂' u) (σ - u) * w₂' u) hs₀'_nn (ae_of_all _ fun u hu ↦ by
      have hu_p : u ∈ Set.Icc 0 s₀' := ⟨hu.1.le, hu.2⟩
      have hu_T : u ∈ Set.Icc 0 T' := ⟨hu.1.le, hu.2.trans hs₀'_le⟩
      have hpos : 0 < σ - u := sub_pos.mpr (hu.2.trans_lt hs₀'_lt)
      rw [hw'_past hu_p, hr'_past hu_p, ← sub_mul, Real.norm_eq_abs, abs_mul]
      have hmvt := abs_causalHeatKernelX_sub_le (r₁' σ - r₂' u) (r₂' σ - r₂' u) hpos
      rw [show r₁' σ - r₂' u - (r₂' σ - r₂' u) = r₁' σ - r₂' σ by ring] at hmvt
      calc |causalHeatKernelX (r₁' σ - r₂' u) (σ - u) -
            causalHeatKernelX (r₂' σ - r₂' u) (σ - u)| * |w₂' u|
          ≤ ((cγ * D * δt) / (2 * Real.sqrt Real.pi * (σ - u) * Real.sqrt (σ - u))) * Mb :=
            mul_le_mul (hmvt.trans (div_le_div_of_nonneg_right hr_diff_t (by positivity)))
              (hw₂'_b u hu_T) (abs_nonneg _) (by positivity)
        _ = ((cγ * D * δt * Mb) / (2 * Real.sqrt Real.pi)) *
            ((σ - u) * Real.sqrt (σ - u))⁻¹ := by
            field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hpos.ne',
              (Real.sqrt_pos.mpr hpos).ne']) hdom
    have hint_le := integral_inv_mul_sqrt_sub_le hs₀'_nn hs₀'_lt
    calc ‖∫ u in (0 : ℝ)..s₀', (causalHeatKernelX (r₁' σ - r₁' u) (σ - u) * w₁' u -
            causalHeatKernelX (r₂' σ - r₂' u) (σ - u) * w₂' u)‖
        ≤ ((cγ * D * δt * Mb) / (2 * Real.sqrt Real.pi)) *
            ∫ u in (0 : ℝ)..s₀', ((σ - u) * Real.sqrt (σ - u))⁻¹ := by
          rwa [intervalIntegral.integral_const_mul] at hn
      _ ≤ ((cγ * D * δt * Mb) / (2 * Real.sqrt Real.pi)) * (2 / Real.sqrt (σ - s₀')) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (cγ * Mb / Real.sqrt (Real.pi * α)) * Real.sqrt δt * D := by
          rw [hδσ_eq, Real.sqrt_mul hα.le, Real.sqrt_mul Real.pi_pos.le]
          have hsq := Real.sq_sqrt hδt_pos.le
          field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hα).ne',
            (Real.sqrt_pos.mpr hδt_pos).ne']
          ring_nf; rw [hsq]; ring
  have hJt : |J_t| ≤ ((2 * cγ * Mb + Λb) / (2 * Real.sqrt (Real.pi * α))) * Real.sqrt δt * D := by
    dsimp only [J_t]; rw [← intervalIntegral.integral_sub hi1b hi2b, ← Real.norm_eq_abs]
    set C_jt := ((2 * cγ * Mb + Λb) * D) / (4 * α * Real.sqrt Real.pi)
    have hdom := (intervalIntegrable_inv_sqrt_sub hs₀'_lt.le).const_mul C_jt
    have hae : ∀ᵐ u : ℝ ∂volume, u ≠ σ := compl_mem_ae_iff.mpr (measure_singleton σ)
    have hn := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun u ↦ causalHeatKernelX (r₁' σ - r₁' u) (σ - u) * w₁' u -
        causalHeatKernelX (r₂' σ - r₂' u) (σ - u) * w₂' u) hs₀'_lt.le (hae.mono fun u hne hu ↦ by
      have hpos : 0 < σ - u := sub_pos.mpr (lt_of_le_of_ne hu.2 hne)
      have hu_T : u ∈ Set.Icc 0 T' := ⟨hs₀'_nn.trans hu.1.le, hu.2.trans hσ_le⟩
      rw [Real.norm_eq_abs, show causalHeatKernelX (r₁' σ - r₁' u) (σ - u) * w₁' u -
        causalHeatKernelX (r₂' σ - r₂' u) (σ - u) * w₂' u =
        (causalHeatKernelX (r₁' σ - r₁' u) (σ - u) -
          causalHeatKernelX (r₂' σ - r₂' u) (σ - u)) * w₁' u +
        causalHeatKernelX (r₂' σ - r₂' u) (σ - u) * (w₁' u - w₂' u) by ring]
      have hmvt := abs_causalHeatKernelX_sub_le (r₁' σ - r₁' u) (r₂' σ - r₂' u) hpos
      have hch := hr'_tail u ⟨hu.1.le, hu.2⟩ σ ⟨hu.2, le_rfl⟩
      have ht1 : |(causalHeatKernelX (r₁' σ - r₁' u) (σ - u) -
          causalHeatKernelX (r₂' σ - r₂' u) (σ - u)) * w₁' u| ≤
          ((cγ * Mb * D) / (2 * α * Real.sqrt Real.pi)) * (Real.sqrt (σ - u))⁻¹ := by
        rw [abs_mul]
        have hk : |causalHeatKernelX (r₁' σ - r₁' u) (σ - u) -
            causalHeatKernelX (r₂' σ - r₂' u) (σ - u)| ≤
            (cγ * D) / (2 * α * Real.sqrt Real.pi * Real.sqrt (σ - u)) := by
          calc _ ≤ ((cγ / α) * D * (σ - u)) /
                (2 * Real.sqrt Real.pi * (σ - u) * Real.sqrt (σ - u)) :=
              hmvt.trans (div_le_div_of_nonneg_right hch (by positivity))
            _ = (cγ * D) / (2 * α * Real.sqrt Real.pi * Real.sqrt (σ - u)) := by
              field_simp [hα.ne', hpos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
                (Real.sqrt_pos.mpr hpos).ne']
        exact (mul_le_mul hk (hw₁'_b u hu_T) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hch2 : |r₂' σ - r₂' u| ≤ (Λb / α) * (σ - u) := by
        have h := hr₂'_lip σ ⟨hσ_pos.le, hσ_le⟩ u hu_T; rwa [abs_of_pos hpos] at h
      have ht2 : |causalHeatKernelX (r₂' σ - r₂' u) (σ - u) * (w₁' u - w₂' u)| ≤
          ((Λb * D) / (4 * α * Real.sqrt Real.pi)) * (Real.sqrt (σ - u))⁻¹ := by
        rw [abs_mul]
        exact (mul_le_mul (abs_causalHeatKernelX_le_of_abs_le hpos hch2) (hw'_tail u hu)
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
      refine (abs_add_le _ _).trans ?_
      have hcomb : ((cγ * Mb * D) / (2 * α * Real.sqrt Real.pi)) * (Real.sqrt (σ - u))⁻¹ +
          ((Λb * D) / (4 * α * Real.sqrt Real.pi)) * (Real.sqrt (σ - u))⁻¹ =
          C_jt * (Real.sqrt (σ - u))⁻¹ := by dsimp [C_jt]; ring
      linarith) hdom
    calc ‖∫ u in s₀'..σ, (causalHeatKernelX (r₁' σ - r₁' u) (σ - u) * w₁' u -
            causalHeatKernelX (r₂' σ - r₂' u) (σ - u) * w₂' u)‖
        ≤ C_jt * (2 * Real.sqrt (σ - s₀')) := by
          rwa [intervalIntegral.integral_const_mul, integral_inv_sqrt_sub hs₀'_lt.le] at hn
      _ = ((2 * cγ * Mb + Λb) / (2 * Real.sqrt (Real.pi * α))) * Real.sqrt δt * D := by
          dsimp [C_jt]; rw [hδσ_eq, Real.sqrt_mul hα.le, Real.sqrt_mul Real.pi_pos.le]
          have hsq := Real.sq_sqrt hα.le
          field_simp [hα.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hα).ne']
          ring_nf; rw [hsq]
  rw [show (∫ u in (0 : ℝ)..s₀', causalHeatKernelX (r₁' σ - r₁' u) (σ - u) * w₁' u) +
      (∫ u in s₀'..σ, causalHeatKernelX (r₁' σ - r₁' u) (σ - u) * w₁' u) -
      ((∫ u in (0 : ℝ)..s₀', causalHeatKernelX (r₂' σ - r₂' u) (σ - u) * w₂' u) +
        ∫ u in s₀'..σ, causalHeatKernelX (r₂' σ - r₂' u) (σ - u) * w₂' u) = J_p + J_t by
      dsimp [J_p, J_t]; ring]
  have htri := abs_add_le J_p J_t
  have hsum : 2 * ((cγ * Mb / Real.sqrt (Real.pi * α)) * Real.sqrt δt * D +
      ((2 * cγ * Mb + Λb) / (2 * Real.sqrt (Real.pi * α))) * Real.sqrt δt * D) =
      ((4 * cγ * Mb + Λb) / Real.sqrt (Real.pi * α)) * Real.sqrt δt * D := by ring
  linarith

private theorem abs_two_mul_phaseLayerTempX_sub_le
    {α T t₀ t t₁ r₀ L σ₀ B_sep M₀ C₀ Mq Mb Λb cγ D : ℝ}
    {u₀ q r₁ r₂ w₁ w₂ : ℝ → ℝ}
    (hα : 0 < α) (ht₀ : 0 ≤ t₀) (hlt : t₀ < t) (htt₁ : t ≤ t₁) (ht₁T : t₁ ≤ T)
    (hδ1 : t₁ - t₀ ≤ 1) (hr₀ : 0 < r₀) (hr₀L : r₀ ≤ L) (hσ₀ : 0 < σ₀) (hB_pos : 0 < B_sep)
    (hM₀ : 0 ≤ M₀) (hC₀ : 0 ≤ C₀) (hMq : 0 ≤ Mq) (hMb : 0 ≤ Mb) (hΛb : 0 ≤ Λb)
    (hcγ : 0 ≤ cγ) (hD : 0 ≤ D)
    (hB : ∀ ⦃z : ℝ⦄, σ₀ ≤ |z| → ∀ σ : ℝ,
      causalHeatKernel z σ ≤ B_sep ∧ |causalHeatKernelX z σ| ≤ B_sep * |z| ∧
        |causalHeatKernelXX z σ| ≤ B_sep * (1 + z ^ 2))
    (hu₀_c : ContinuousOn u₀ (Set.Icc 0 r₀))
    (hu₀_b : ∀ y ∈ Set.Icc 0 r₀, 0 ≤ u₀ y ∧ u₀ y ≤ M₀ ∧ u₀ y ≤ C₀ * (r₀ - y))
    (hq_c : ContinuousOn q (Set.Icc 0 T)) (hq_b : ∀ τ ∈ Set.Icc 0 T, |q τ| ≤ Mq)
    (hr₁_0 : r₁ 0 = r₀) (hr₂_0 : r₂ 0 = r₀)
    (hr₁_lip : ∀ a ∈ Set.Icc 0 t₁, ∀ b ∈ Set.Icc 0 t₁, |r₁ a - r₁ b| ≤ Λb * |a - b|)
    (hr₂_lip : ∀ a ∈ Set.Icc 0 t₁, ∀ b ∈ Set.Icc 0 t₁, |r₂ a - r₂ b| ≤ Λb * |a - b|)
    (hr₁_rng : ∀ τ ∈ Set.Icc 0 t₁, r₁ τ ∈ Set.Icc σ₀ L)
    (hr₂_rng : ∀ τ ∈ Set.Icc 0 t₁, r₂ τ ∈ Set.Icc σ₀ L)
    (hw₁_c : ContinuousOn w₁ (Set.Ioc 0 t₁)) (hw₂_c : ContinuousOn w₂ (Set.Ioc 0 t₁))
    (hw₁_b : ∀ τ ∈ Set.Ioc 0 t₁, |w₁ τ| ≤ Mb) (hw₂_b : ∀ τ ∈ Set.Ioc 0 t₁, |w₂ τ| ≤ Mb)
    (hr_past : Set.EqOn r₁ r₂ (Set.Icc 0 t₀)) (hw_past : Set.EqOn w₁ w₂ (Set.Ioc 0 t₀))
    (hw_tail : ∀ τ ∈ Set.Ioc t₀ t₁, |w₁ τ - w₂ τ| ≤ D)
    (hr_tail : ∀ a ∈ Set.Icc t₀ t₁, ∀ b ∈ Set.Icc a t₁,
      |(r₁ b - r₁ a) - (r₂ b - r₂ a)| ≤ cγ * D * (b - a)) :
    |2 * phaseLayerTempX α t₁ r₀ u₀ q r₁ w₁ (r₁ t) t -
      2 * phaseLayerTempX α t₁ r₀ u₀ q r₂ w₂ (r₂ t) t| ≤
      (2 * cγ * (B_sep * (1 + (2 * L) ^ 2) * M₀ * L + C₀ * (Λb / α) +
          3 * C₀ / Real.sqrt (Real.pi * α)) +
        4 * (α * T) * (B_sep * (1 + (2 * L) ^ 2)) * Mq * cγ +
        2 * ((α * T) * (B_sep * (1 + (2 * L) ^ 2)) * Mb * cγ +
          α * (2 * cγ * (B_sep * (1 + (2 * L) ^ 2)) * Mb + B_sep * (2 * L))) +
        (4 * cγ * Mb + Λb) / Real.sqrt (Real.pi * α)) * Real.sqrt (t - t₀) * D := by
  have ht_pos : 0 < t := ht₀.trans_lt hlt
  have ht₁_pos : 0 < t₁ := ht_pos.trans_le htt₁
  have hL : 0 < L := hr₀.trans_le hr₀L
  have : 0 < T := ht₁_pos.trans_le ht₁T
  set δt := t - t₀
  have hδt_pos : 0 < δt := sub_pos.mpr hlt
  have hδt_le1 : δt ≤ 1 := by linarith
  have hδt_sq : δt ≤ Real.sqrt δt :=
    (Real.le_sqrt hδt_pos.le hδt_pos.le).mpr (by nlinarith)
  have hδt_div_sq : δt / Real.sqrt t ≤ Real.sqrt δt := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr ht_pos)]
    calc δt = Real.sqrt δt * Real.sqrt δt := (Real.mul_self_sqrt hδt_pos.le).symm
      _ ≤ Real.sqrt δt * Real.sqrt t :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
  set T' := α * t₁; set s₀' := α * t₀; set σ := α * t; set δσ := σ - s₀'
  have : 0 < T' := mul_pos hα ht₁_pos
  have hs₀'_nn : 0 ≤ s₀' := mul_nonneg hα.le ht₀
  have hσ_pos : 0 < σ := mul_pos hα ht_pos
  have hs₀'_lt : s₀' < σ := mul_lt_mul_of_pos_left hlt hα
  have hσ_le : σ ≤ T' := mul_le_mul_of_nonneg_left htt₁ hα.le
  have hs₀'_le : s₀' ≤ T' := hs₀'_lt.le.trans hσ_le
  have hT'_le : T' ≤ α * T := mul_le_mul_of_nonneg_left ht₁T hα.le
  have hδσ_eq : δσ = α * δt := by dsimp [δσ, σ, s₀', δt]; ring
  have hδσ_pos : 0 < δσ := sub_pos.mpr hs₀'_lt
  set W := 2 * L; set L_off := B_sep * (1 + W ^ 2)
  have hL_off_nn : 0 ≤ L_off := by positivity
  have hIcc : MapsTo (fun u : ℝ ↦ u / α) (Set.Icc 0 T') (Set.Icc 0 t₁) := fun u hu ↦
    ⟨div_nonneg hu.1 hα.le, (div_le_iff₀ hα).mpr (by linarith [hu.2])⟩
  have hIoc : MapsTo (fun u : ℝ ↦ u / α) (Set.Ioc 0 T') (Set.Ioc 0 t₁) := fun u hu ↦
    ⟨div_pos hu.1 hα, (div_le_iff₀ hα).mpr (by linarith [hu.2])⟩
  set q' : ℝ → ℝ := fun u ↦ q (u / α)
  set r₁' : ℝ → ℝ := fun u ↦ r₁ (u / α)
  set r₂' : ℝ → ℝ := fun u ↦ r₂ (u / α)
  set w₁' : ℝ → ℝ := fun u ↦ zeroAtZero w₁ (u / α)
  set w₂' : ℝ → ℝ := fun u ↦ zeroAtZero w₂ (u / α)
  have hq'_b : ∀ u ∈ Set.Icc 0 T', |q' u| ≤ Mq := fun u hu ↦
    hq_b (u / α) ⟨(hIcc hu).1, (hIcc hu).2.trans ht₁T⟩
  have hq'_m : AEStronglyMeasurable q' (volume.restrict (Set.Ioc 0 T')) :=
    (((hq_c.mono (Set.Icc_subset_Icc_right ht₁T)).comp (continuous_id.div_const α).continuousOn
      hIcc).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hr₁'_lip : ∀ a ∈ Set.Icc 0 T', ∀ b ∈ Set.Icc 0 T', |r₁' a - r₁' b| ≤ (Λb / α) * |a - b| :=
    fun a ha b hb ↦ by
      have h := hr₁_lip (a / α) (hIcc ha) (b / α) (hIcc hb)
      rw [← sub_div, abs_div, abs_of_pos hα] at h; exact h.trans_eq (by ring)
  have hr₂'_lip : ∀ a ∈ Set.Icc 0 T', ∀ b ∈ Set.Icc 0 T', |r₂' a - r₂' b| ≤ (Λb / α) * |a - b| :=
    fun a ha b hb ↦ by
      have h := hr₂_lip (a / α) (hIcc ha) (b / α) (hIcc hb)
      rw [← sub_div, abs_div, abs_of_pos hα] at h; exact h.trans_eq (by ring)
  have hw₁'_m : AEStronglyMeasurable w₁' (volume.restrict (Set.Ioc 0 T')) :=
    ((hw₁_c.congr (zeroAtZero_eqOn_Ioc w₁ t₁)).comp
      (continuous_id.div_const α).continuousOn hIoc).aestronglyMeasurable measurableSet_Ioc
  have hw₂'_m : AEStronglyMeasurable w₂' (volume.restrict (Set.Ioc 0 T')) :=
    ((hw₂_c.congr (zeroAtZero_eqOn_Ioc w₂ t₁)).comp
      (continuous_id.div_const α).continuousOn hIoc).aestronglyMeasurable measurableSet_Ioc
  have hw₁'_b : ∀ u ∈ Set.Icc 0 T', |w₁' u| ≤ Mb :=
    fun u hu ↦ abs_zeroAtZero_le hMb hw₁_b (u / α) (hIcc hu)
  have hw₂'_b : ∀ u ∈ Set.Icc 0 T', |w₂' u| ≤ Mb :=
    fun u hu ↦ abs_zeroAtZero_le hMb hw₂_b (u / α) (hIcc hu)
  have hr'_past : Set.EqOn r₁' r₂' (Set.Icc 0 s₀') := fun u hu ↦
    hr_past ⟨div_nonneg hu.1 hα.le, (div_le_iff₀ hα).mpr (by linarith [hu.2])⟩
  have hw'_past : Set.EqOn w₁' w₂' (Set.Icc 0 s₀') := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | hpos
    · simp [w₁', w₂', zeroAtZero]
    · simp only [w₁', w₂', zeroAtZero, (div_pos hpos hα).ne', ↓reduceIte]
      exact hw_past ⟨div_pos hpos hα, (div_le_iff₀ hα).mpr (by linarith [hu.2])⟩
  have hw'_tail : ∀ u ∈ Set.Ioc s₀' σ, |w₁' u - w₂' u| ≤ D := fun u hu ↦ by
    have hu_pos : 0 < u := hs₀'_nn.trans_lt hu.1
    simp only [w₁', w₂', zeroAtZero, (div_pos hu_pos hα).ne', ↓reduceIte]
    exact hw_tail (u / α) ⟨(lt_div_iff₀ hα).mpr (by linarith [hu.1]),
      (div_le_iff₀ hα).mpr (by linarith [hu.2.trans hσ_le])⟩
  have hr'_tail : ∀ a ∈ Set.Icc s₀' σ, ∀ b ∈ Set.Icc a σ,
      |(r₁' b - r₁' a) - (r₂' b - r₂' a)| ≤ (cγ / α) * D * (b - a) := fun a ha b hb ↦ by
    have ha' : a / α ∈ Set.Icc t₀ t₁ :=
      ⟨(le_div_iff₀ hα).mpr (by linarith [ha.1]),
        (div_le_iff₀ hα).mpr (by linarith [ha.2.trans hσ_le])⟩
    have hb' : b / α ∈ Set.Icc (a / α) t₁ :=
      ⟨div_le_div_of_nonneg_right hb.1 hα.le, (div_le_iff₀ hα).mpr (by linarith [hb.2.trans hσ_le])⟩
    exact (hr_tail (a / α) ha' (b / α) hb').trans_eq (by ring)
  have hr'_diff_u : ∀ u ∈ Set.Icc s₀' σ, |r₁' u - r₂' u| ≤ cγ * D * δt := fun u hu ↦ by
    have h := hr'_tail s₀' ⟨le_rfl, hs₀'_lt.le⟩ u hu
    rw [hr'_past ⟨hs₀'_nn, le_rfl⟩, show (r₁' u - r₂' s₀') - (r₂' u - r₂' s₀') = r₁' u - r₂' u by
      ring] at h
    calc |r₁' u - r₂' u| ≤ (cγ / α) * D * (u - s₀') := h
      _ ≤ (cγ / α) * D * δσ := mul_le_mul_of_nonneg_left (by linarith [hu.2]) (by positivity)
      _ = cγ * D * δt := by rw [hδσ_eq]; field_simp [hα.ne']
  have hr₁'σ : r₁' σ = r₁ t := by simp only [r₁', σ, mul_div_cancel_left₀ t hα.ne']
  have hr₂'σ : r₂' σ = r₂ t := by simp only [r₂', σ, mul_div_cancel_left₀ t hα.ne']
  have hr_diff_t : |r₁ t - r₂ t| ≤ cγ * D * δt := by
    rw [← hr₁'σ, ← hr₂'σ]; exact hr'_diff_u σ ⟨hs₀'_lt.le, le_rfl⟩
  have hmem_W : ∀ u ∈ Set.Icc 0 T', r₁' u ∈ Set.Icc σ₀ W ∧ r₂' u ∈ Set.Icc σ₀ W := fun u hu ↦
    ⟨⟨(hr₁_rng (u / α) (hIcc hu)).1, by linarith [(hr₁_rng (u / α) (hIcc hu)).2]⟩,
     ⟨(hr₂_rng (u / α) (hIcc hu)).1, by linarith [(hr₂_rng (u / α) (hIcc hu)).2]⟩⟩
  have hsum_W : ∀ a ∈ Set.Icc 0 T', ∀ b ∈ Set.Icc 0 T',
      r₁' a + r₁' b ∈ Set.Icc σ₀ W ∧ r₂' a + r₂' b ∈ Set.Icc σ₀ W := fun a ha b hb ↦
    ⟨⟨by linarith [(hr₁_rng (a / α) (hIcc ha)).1, (hr₁_rng (b / α) (hIcc hb)).1],
      by linarith [(hr₁_rng (a / α) (hIcc ha)).2, (hr₁_rng (b / α) (hIcc hb)).2]⟩,
     ⟨by linarith [(hr₂_rng (a / α) (hIcc ha)).1, (hr₂_rng (b / α) (hIcc hb)).1],
      by linarith [(hr₂_rng (a / α) (hIcc ha)).2, (hr₂_rng (b / α) (hIcc hb)).2]⟩⟩
  have hbc : u₀ r₀ = 0 := by have h := hu₀_b r₀ ⟨hr₀.le, le_rfl⟩; linarith
  have hp1 : |2 * initPotentialX r₀ u₀ (r₁ t) σ - 2 * initPotentialX r₀ u₀ (r₂ t) σ| ≤
      2 * cγ * (L_off * M₀ * L + C₀ * (Λb / α) + 3 * C₀ / Real.sqrt (Real.pi * α)) *
        Real.sqrt δt * D := by
    let K_init := L_off * M₀ * L + C₀ * (Λb / α + 3 / Real.sqrt (Real.pi * σ))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x ↦ initPotentialX r₀ u₀ x σ) (f' := fun x ↦ initPotentialXX r₀ u₀ x σ)
      (s := Set.uIcc (r₁ t) (r₂ t)) (x := r₂ t) (y := r₁ t) (C := K_init)
      (fun x _ ↦ (hasDerivAt_initPotential_pos hr₀.le hu₀_c hbc x hσ_pos).2.1.hasDerivWithinAt)
      (fun x hx ↦ by
        rw [Real.norm_eq_abs]
        have hx_lo : σ₀ ≤ x := (le_min (hr₁_rng t ⟨ht_pos.le, htt₁⟩).1
          (hr₂_rng t ⟨ht_pos.le, htt₁⟩).1).trans hx.1
        have hx_hi : x ≤ L := hx.2.trans (max_le (hr₁_rng t ⟨ht_pos.le, htt₁⟩).2
          (hr₂_rng t ⟨ht_pos.le, htt₁⟩).2)
        have h1_lip : |r₁ t - r₀| ≤ (Λb / α) * σ := by
          have h := hr₁_lip t ⟨ht_pos.le, htt₁⟩ 0 ⟨le_rfl, ht₁_pos.le⟩
          rw [hr₁_0, sub_zero, abs_of_pos ht_pos] at h
          exact h.trans_eq (by dsimp [σ]; field_simp [hα.ne'])
        have h2_lip : |r₂ t - r₀| ≤ (Λb / α) * σ := by
          have h := hr₂_lip t ⟨ht_pos.le, htt₁⟩ 0 ⟨le_rfl, ht₁_pos.le⟩
          rw [hr₂_0, sub_zero, abs_of_pos ht_pos] at h
          exact h.trans_eq (by dsimp [σ]; field_simp [hα.ne'])
        have hx_lip : |x - r₀| ≤ (Λb / α) * σ := abs_le.mpr
          ⟨by rcases min_le_iff.mp hx.1 with h | h <;>
                linarith [(abs_le.mp h1_lip).1, (abs_le.mp h2_lip).1],
           by rcases le_max_iff.mp hx.2 with h | h <;>
                linarith [(abs_le.mp h1_lip).2, (abs_le.mp h2_lip).2]⟩
        have hb := abs_initPotentialXX_le_inv_sqrt_of_linear_bound hr₀ hσ₀ hB_pos hC₀
          (div_nonneg hΛb hα.le) hσ_pos hx_lo hx_lip hB hu₀_c hu₀_b
        have hsq : (x + r₀) ^ 2 ≤ W ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by dsimp [W]; linarith) 2
        have htm1 : B_sep * (1 + (x + r₀) ^ 2) * M₀ * r₀ ≤ L_off * M₀ * L :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
            hB_pos.le) hM₀) hr₀L hr₀.le (by positivity)
        dsimp only [K_init]; linarith)
      (convex_uIcc _ _) Set.right_mem_uIcc Set.left_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    rw [← mul_sub, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have hmul := hmvt.trans (mul_le_mul_of_nonneg_left hr_diff_t (by dsimp [K_init]; positivity))
    have hsq_eq : Real.sqrt (Real.pi * σ) = Real.sqrt (Real.pi * α) * Real.sqrt t := by
      dsimp [σ]; rw [← mul_assoc, Real.sqrt_mul (mul_nonneg Real.pi_pos.le hα.le)]
    have hp1a : (L_off * M₀ * L + C₀ * (Λb / α)) * (cγ * D * δt) ≤
        (L_off * M₀ * L + C₀ * (Λb / α)) * (cγ * D * Real.sqrt δt) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδt_sq (by positivity)) (by positivity)
    have hp1b : (C₀ * (3 / Real.sqrt (Real.pi * σ))) * (cγ * D * δt) ≤
        (3 * C₀ / Real.sqrt (Real.pi * α)) * (cγ * D * Real.sqrt δt) := by
      rw [hsq_eq, show C₀ * (3 / (Real.sqrt (Real.pi * α) * Real.sqrt t)) * (cγ * D * δt) =
        (3 * C₀ / Real.sqrt (Real.pi * α)) * (cγ * D * (δt / Real.sqrt t)) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδt_div_sq (by positivity))
        (by positivity)
    dsimp only [K_init] at hmul; linarith
  have hp2 : |4 * curvePotentialX T' (fun _ ↦ 0) q' (r₁ t) σ -
      4 * curvePotentialX T' (fun _ ↦ 0) q' (r₂ t) σ| ≤
      4 * (α * T) * L_off * Mq * cγ * Real.sqrt δt * D := by
    have hi1 := intervalIntegrable_curveKernelX_mul le_rfl hσ_pos.le hσ_le (L := 0)
      (γ := fun _ ↦ 0) (fun _ _ _ _ ↦ by simp) hq'_m hq'_b (r₁ t) ⟨hσ_pos.le, hσ_le⟩
    have hi2 := intervalIntegrable_curveKernelX_mul le_rfl hσ_pos.le hσ_le (L := 0)
      (γ := fun _ ↦ 0) (fun _ _ _ _ ↦ by simp) hq'_m hq'_b (r₂ t) ⟨hσ_pos.le, hσ_le⟩
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      curvePotentialX_eq_integral_t (L := 0) (fun _ _ _ _ ↦ by simp) hq'_m hq'_b (r₁ t)
        ⟨hσ_pos.le, hσ_le⟩,
      curvePotentialX_eq_integral_t (L := 0) (fun _ _ _ _ ↦ by simp) hq'_m hq'_b (r₂ t)
        ⟨hσ_pos.le, hσ_le⟩,
      ← intervalIntegral.integral_sub hi1 hi2, ← Real.norm_eq_abs]
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := σ)
      (C := L_off * |r₁ t - r₂ t| * Mq)
      (f := fun u ↦ causalHeatKernelX (r₁ t - 0) (σ - u) * q' u -
        causalHeatKernelX (r₂ t - 0) (σ - u) * q' u) fun u hu ↦ by
        rw [Set.uIoc_of_le hσ_pos.le] at hu
        rw [sub_zero, sub_zero, ← sub_mul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_causalHeatKernelX_sub_of_ge hσ₀ hB_pos.le hB
            (hr₁'σ ▸ (hmem_W σ ⟨hσ_pos.le, hσ_le⟩).1)
            (hr₂'σ ▸ (hmem_W σ ⟨hσ_pos.le, hσ_le⟩).2) (σ - u))
          (hq'_b u ⟨hu.1.le, hu.2.trans hσ_le⟩) (abs_nonneg _) (by positivity)
    simp only [sub_zero] at hn ⊢; rw [abs_of_pos hσ_pos] at hn
    have hstep : L_off * |r₁ t - r₂ t| * Mq * σ ≤ (α * T) * L_off * Mq * cγ * Real.sqrt δt * D := by
      have ha : |r₁ t - r₂ t| ≤ cγ * D * Real.sqrt δt :=
        hr_diff_t.trans (mul_le_mul_of_nonneg_left hδt_sq (by positivity))
      have hb := mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hL_off_nn) hMq)
        (hσ_le.trans hT'_le) hσ_pos.le (by positivity)
      linarith
    linarith
  have hnr₁_lip : ∀ a ∈ Set.Icc 0 T', ∀ b ∈ Set.Icc 0 T', |-r₁' a - -r₁' b| ≤ (Λb / α) * |a - b| :=
    fun a ha b hb ↦ by
      rw [show -r₁' a - -r₁' b = -(r₁' a - r₁' b) by ring, abs_neg]; exact hr₁'_lip a ha b hb
  have hnr₂_lip : ∀ a ∈ Set.Icc 0 T', ∀ b ∈ Set.Icc 0 T', |-r₂' a - -r₂' b| ≤ (Λb / α) * |a - b| :=
    fun a ha b hb ↦ by
      rw [show -r₂' a - -r₂' b = -(r₂' a - r₂' b) by ring, abs_neg]; exact hr₂'_lip a ha b hb
  have hp4 : |2 * curvePotentialX T' (fun u ↦ -r₁' u) w₁' (r₁ t) σ -
      2 * curvePotentialX T' (fun u ↦ -r₂' u) w₂' (r₂ t) σ| ≤
      2 * ((α * T) * L_off * Mb * cγ + α * (2 * cγ * L_off * Mb + B_sep * W)) *
        Real.sqrt δt * D := by
    have hi1a := intervalIntegrable_curveKernelX_mul le_rfl hs₀'_nn hs₀'_le hnr₁_lip hw₁'_m hw₁'_b
      (r₁ t) ⟨hσ_pos.le, hσ_le⟩
    have hi1b := intervalIntegrable_curveKernelX_mul hs₀'_nn hs₀'_lt.le hσ_le hnr₁_lip hw₁'_m hw₁'_b
      (r₁ t) ⟨hσ_pos.le, hσ_le⟩
    have hi2a := intervalIntegrable_curveKernelX_mul le_rfl hs₀'_nn hs₀'_le hnr₂_lip hw₂'_m hw₂'_b
      (r₂ t) ⟨hσ_pos.le, hσ_le⟩
    have hi2b := intervalIntegrable_curveKernelX_mul hs₀'_nn hs₀'_lt.le hσ_le hnr₂_lip hw₂'_m hw₂'_b
      (r₂ t) ⟨hσ_pos.le, hσ_le⟩
    rw [← mul_sub, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
      curvePotentialX_eq_integral_t hnr₁_lip hw₁'_m hw₁'_b (r₁ t) ⟨hσ_pos.le, hσ_le⟩,
      curvePotentialX_eq_integral_t hnr₂_lip hw₂'_m hw₂'_b (r₂ t) ⟨hσ_pos.le, hσ_le⟩,
      ← intervalIntegral.integral_add_adjacent_intervals hi1a hi1b,
      ← intervalIntegral.integral_add_adjacent_intervals hi2a hi2b]
    set I_p := (∫ u in (0 : ℝ)..s₀', causalHeatKernelX (r₁ t - -r₁' u) (σ - u) * w₁' u) -
      ∫ u in (0 : ℝ)..s₀', causalHeatKernelX (r₂ t - -r₂' u) (σ - u) * w₂' u
    set I_t := (∫ u in s₀'..σ, causalHeatKernelX (r₁ t - -r₁' u) (σ - u) * w₁' u) -
      ∫ u in s₀'..σ, causalHeatKernelX (r₂ t - -r₂' u) (σ - u) * w₂' u
    have hIp : |I_p| ≤ (α * T) * L_off * Mb * cγ * Real.sqrt δt * D := by
      dsimp only [I_p]; rw [← intervalIntegral.integral_sub hi1a hi2a, ← Real.norm_eq_abs]
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s₀')
        (C := L_off * |r₁ t - r₂ t| * Mb)
        (f := fun u ↦ causalHeatKernelX (r₁ t - -r₁' u) (σ - u) * w₁' u -
          causalHeatKernelX (r₂ t - -r₂' u) (σ - u) * w₂' u) fun u hu ↦ by
          rw [Set.uIoc_of_le hs₀'_nn] at hu
          have hu_p : u ∈ Set.Icc 0 s₀' := ⟨hu.1.le, hu.2⟩
          have hu_T : u ∈ Set.Icc 0 T' := ⟨hu.1.le, hu.2.trans hs₀'_le⟩
          rw [hw'_past hu_p, hr'_past hu_p, sub_neg_eq_add, sub_neg_eq_add, ← sub_mul,
            Real.norm_eq_abs, abs_mul]
          have hm1 : r₁ t + r₂' u ∈ Set.Icc σ₀ W := by
            rw [← hr₁'σ, ← hr'_past hu_p]; exact (hsum_W σ ⟨hσ_pos.le, hσ_le⟩ u hu_T).1
          have hm2 : r₂ t + r₂' u ∈ Set.Icc σ₀ W := by
            rw [← hr₂'σ]; exact (hsum_W σ ⟨hσ_pos.le, hσ_le⟩ u hu_T).2
          have hmvt := abs_causalHeatKernelX_sub_of_ge hσ₀ hB_pos.le hB hm1 hm2 (σ - u)
          rw [show r₁ t + r₂' u - (r₂ t + r₂' u) = r₁ t - r₂ t by ring] at hmvt
          exact mul_le_mul hmvt (hw₂'_b u hu_T) (abs_nonneg _) (by positivity)
      rw [sub_zero, abs_of_nonneg hs₀'_nn] at hn
      have ha : |r₁ t - r₂ t| ≤ cγ * D * Real.sqrt δt :=
        hr_diff_t.trans (mul_le_mul_of_nonneg_left hδt_sq (by positivity))
      have hb := mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hL_off_nn) hMb)
        (hs₀'_le.trans hT'_le) hs₀'_nn (by positivity)
      linarith
    have hIt : |I_t| ≤ α * (2 * cγ * L_off * Mb + B_sep * W) * Real.sqrt δt * D := by
      dsimp only [I_t]; rw [← intervalIntegral.integral_sub hi1b hi2b, ← Real.norm_eq_abs]
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := s₀') (b := σ)
        (C := (2 * cγ * L_off * Mb + B_sep * W) * D)
        (f := fun u ↦ causalHeatKernelX (r₁ t - -r₁' u) (σ - u) * w₁' u -
          causalHeatKernelX (r₂ t - -r₂' u) (σ - u) * w₂' u) fun u hu ↦ by
          rw [Set.uIoc_of_le hs₀'_lt.le] at hu
          have hu_T : u ∈ Set.Icc 0 T' := ⟨hs₀'_nn.trans hu.1.le, hu.2.trans hσ_le⟩
          rw [sub_neg_eq_add, sub_neg_eq_add, Real.norm_eq_abs,
            show causalHeatKernelX (r₁ t + r₁' u) (σ - u) * w₁' u -
              causalHeatKernelX (r₂ t + r₂' u) (σ - u) * w₂' u =
              (causalHeatKernelX (r₁ t + r₁' u) (σ - u) -
                causalHeatKernelX (r₂ t + r₂' u) (σ - u)) * w₁' u +
              causalHeatKernelX (r₂ t + r₂' u) (σ - u) * (w₁' u - w₂' u) by ring]
          have hm1 : r₁ t + r₁' u ∈ Set.Icc σ₀ W := hr₁'σ ▸ (hsum_W σ ⟨hσ_pos.le, hσ_le⟩ u hu_T).1
          have hm2 : r₂ t + r₂' u ∈ Set.Icc σ₀ W := hr₂'σ ▸ (hsum_W σ ⟨hσ_pos.le, hσ_le⟩ u hu_T).2
          have hmvt := abs_causalHeatKernelX_sub_of_ge hσ₀ hB_pos.le hB hm1 hm2 (σ - u)
          have hsd : |(r₁ t + r₁' u) - (r₂ t + r₂' u)| ≤ 2 * cγ * D := by
            have htri := abs_add_le (r₁ t - r₂ t) (r₁' u - r₂' u)
            rw [show (r₁ t - r₂ t) + (r₁' u - r₂' u) = (r₁ t + r₁' u) - (r₂ t + r₂' u) by ring]
              at htri
            have hu_d := hr'_diff_u u ⟨hu.1.le, hu.2⟩
            nlinarith [hr_diff_t, hδt_le1, mul_nonneg hcγ hD]
          have ht1 : |(causalHeatKernelX (r₁ t + r₁' u) (σ - u) -
              causalHeatKernelX (r₂ t + r₂' u) (σ - u)) * w₁' u| ≤ 2 * cγ * L_off * Mb * D := by
            rw [abs_mul]
            exact (mul_le_mul (hmvt.trans (mul_le_mul_of_nonneg_left hsd hL_off_nn))
              (hw₁'_b u hu_T) (abs_nonneg _) (by positivity)).trans_eq (by ring)
          have ht2 : |causalHeatKernelX (r₂ t + r₂' u) (σ - u) * (w₁' u - w₂' u)| ≤
              B_sep * W * D := by
            rw [abs_mul]
            have hpos := hσ₀.trans_le hm2.1
            have hk := (hB (by rw [abs_of_pos hpos]; exact hm2.1) (σ - u)).2.1
            rw [abs_of_pos hpos] at hk
            exact mul_le_mul (hk.trans (mul_le_mul_of_nonneg_left hm2.2 hB_pos.le))
              (hw'_tail u hu) (abs_nonneg _) (by positivity)
          exact (abs_add_le _ _).trans (by linarith)
      rw [show σ - s₀' = δσ from rfl, abs_of_pos hδσ_pos, hδσ_eq] at hn
      have hmul : (2 * cγ * L_off * Mb + B_sep * W) * D * (α * δt) ≤
          α * (2 * cγ * L_off * Mb + B_sep * W) * Real.sqrt δt * D := by
        rw [show α * (2 * cγ * L_off * Mb + B_sep * W) * Real.sqrt δt * D =
          (2 * cγ * L_off * Mb + B_sep * W) * D * (α * Real.sqrt δt) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδt_sq hα.le) (by positivity)
      exact hn.trans hmul
    rw [show (∫ u in (0 : ℝ)..s₀', causalHeatKernelX (r₁ t - -r₁' u) (σ - u) * w₁' u) +
        (∫ u in s₀'..σ, causalHeatKernelX (r₁ t - -r₁' u) (σ - u) * w₁' u) -
        ((∫ u in (0 : ℝ)..s₀', causalHeatKernelX (r₂ t - -r₂' u) (σ - u) * w₂' u) +
          ∫ u in s₀'..σ, causalHeatKernelX (r₂ t - -r₂' u) (σ - u) * w₂' u) = I_p + I_t by
        dsimp [I_p, I_t]; ring]
    linarith [abs_add_le I_p I_t]
  have hp3 : |2 * curvePotentialX T' r₁' w₁' (r₁ t) σ - 2 * curvePotentialX T' r₂' w₂' (r₂ t) σ| ≤
      ((4 * cγ * Mb + Λb) / Real.sqrt (Real.pi * α)) * Real.sqrt δt * D := by
    rw [← hr₁'σ, ← hr₂'σ]
    exact abs_two_mul_direct_curvePotentialX_sub_le hα hs₀'_nn hs₀'_lt hσ_le hδt_pos hδσ_eq
      hMb hΛb hcγ hD hr₁'_lip hr₂'_lip hw₁'_m hw₂'_m hw₁'_b hw₂'_b hr'_past hw'_past hw'_tail
      hr'_tail (by rwa [hr₁'σ, hr₂'σ])
  rw [← phaseLayerTempX_zeroAtZero hα ht₁_pos.le r₀ u₀ q r₁ w₁ (r₁ t) t,
    ← phaseLayerTempX_zeroAtZero hα ht₁_pos.le r₀ u₀ q r₂ w₂ (r₂ t) t]
  set A₁ := 2 * initPotentialX r₀ u₀ (r₁ t) σ - 2 * initPotentialX r₀ u₀ (r₂ t) σ
  set A₂ := 4 * curvePotentialX T' (fun _ ↦ 0) q' (r₁ t) σ -
    4 * curvePotentialX T' (fun _ ↦ 0) q' (r₂ t) σ
  set A₃ := 2 * curvePotentialX T' r₁' w₁' (r₁ t) σ - 2 * curvePotentialX T' r₂' w₂' (r₂ t) σ
  set A₄ := 2 * curvePotentialX T' (fun u ↦ -r₁' u) w₁' (r₁ t) σ -
    2 * curvePotentialX T' (fun u ↦ -r₂' u) w₂' (r₂ t) σ
  have htot : 2 * phaseLayerTempX α t₁ r₀ u₀ q r₁ (zeroAtZero w₁) (r₁ t) t -
      2 * phaseLayerTempX α t₁ r₀ u₀ q r₂ (zeroAtZero w₂) (r₂ t) t = A₁ + A₂ + A₃ + A₄ := by
    rw [phaseLayerTempX_eq_stefanLayerTempX, phaseLayerTempX_eq_stefanLayerTempX,
      stefanLayerTempX_def, stefanLayerTempX_def]
    dsimp only [A₁, A₂, A₃, A₄, T', σ, q', r₁', r₂', w₁', w₂']; ring
  rw [htot]
  have ht1 := abs_add_le (A₁ + A₂ + A₃) A₄
  have ht2 := abs_add_le (A₁ + A₂) A₃
  have ht3 := abs_add_le A₁ A₂
  linarith

/-- Uniform `O(√(t - t₀))` Lipschitz contraction estimate for the coupled two-phase Volterra step
operator `twoPhaseVolterraStepOp`, valid for all `0 ≤ t₀ < t ≤ t₁ ≤ T` with `t₁ - t₀ ≤ 1`
(including `t₀ = 0`) with a constant `C_lip > 0` independent of `t₀, t₁, D`. -/
theorem abs_twoPhaseVolterraStepOp_sub_le {T M₀ C₀ Mq Mb σ₀ : ℝ}
    {M : _root_.StefanProblem.TwoPhaseMaterial} {s₀ : ℝ} {Tl₀ Ts₀ q_c q_f : ℝ → ℝ}
    (hT : 0 < T) (hs₀ : s₀ ∈ Set.Ioo 0 M.domainLength)
    (hM₀ : 0 ≤ M₀) (hC₀ : 0 ≤ C₀) (hMq : 0 ≤ Mq) (hMb : 0 ≤ Mb) (hσ₀ : 0 < σ₀)
    (hTl₀_cont : ContinuousOn Tl₀ (Set.Icc 0 s₀))
    (hTl₀_bdd : ∀ x ∈ Set.Icc 0 s₀,
      0 ≤ Tl₀ x - M.meltingTemp ∧ Tl₀ x - M.meltingTemp ≤ M₀ ∧
        Tl₀ x - M.meltingTemp ≤ C₀ * (s₀ - x))
    (hTs₀_cont : ContinuousOn Ts₀ (Set.Icc s₀ M.domainLength))
    (hTs₀_bdd : ∀ y ∈ Set.Icc 0 (M.domainLength - s₀),
      0 ≤ M.meltingTemp - Ts₀ (M.domainLength - y) ∧
        M.meltingTemp - Ts₀ (M.domainLength - y) ≤ M₀ ∧
        M.meltingTemp - Ts₀ (M.domainLength - y) ≤ C₀ * (M.domainLength - s₀ - y))
    (hqc_cont : ContinuousOn q_c (Set.Icc 0 T)) (hqf_cont : ContinuousOn q_f (Set.Icc 0 T))
    (hqc_bdd : ∀ τ ∈ Set.Icc 0 T, |q_c τ| ≤ Mq) (hqf_bdd : ∀ τ ∈ Set.Icc 0 T, |q_f τ| ≤ Mq) :
    ∃ C_lip : ℝ, 0 < C_lip ∧
      ∀ ⦃t₀ t₁ D : ℝ⦄ ⦃wl₁ vs₁ wl₂ vs₂ : ℝ → ℝ⦄,
        0 ≤ t₀ → t₀ < t₁ → t₁ ≤ T → t₁ - t₀ ≤ 1 → 0 ≤ D →
        ContinuousOn wl₁ (Set.Ioc 0 t₁) → ContinuousOn vs₁ (Set.Ioc 0 t₁) →
        ContinuousOn wl₂ (Set.Ioc 0 t₁) → ContinuousOn vs₂ (Set.Ioc 0 t₁) →
        (∀ τ ∈ Set.Ioc 0 t₁, |wl₁ τ| ≤ Mb ∧ |vs₁ τ| ≤ Mb) →
        (∀ τ ∈ Set.Ioc 0 t₁, |wl₂ τ| ≤ Mb ∧ |vs₂ τ| ≤ Mb) →
        (∀ τ ∈ Set.Ioc 0 t₀, wl₁ τ = wl₂ τ ∧ vs₁ τ = vs₂ τ) →
        (∀ τ ∈ Set.Ioc t₀ t₁, |wl₁ τ - wl₂ τ| ≤ D ∧ |vs₁ τ - vs₂ τ| ≤ D) →
        (∀ τ ∈ Set.Icc 0 t₁,
          twoPhaseCurve M s₀ wl₁ vs₁ τ ∈ Set.Icc σ₀ (M.domainLength - σ₀)) →
        (∀ τ ∈ Set.Icc 0 t₁,
          twoPhaseCurve M s₀ wl₂ vs₂ τ ∈ Set.Icc σ₀ (M.domainLength - σ₀)) →
        ∀ t ∈ Set.Ioc t₀ t₁,
          let F₁ := twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f wl₁ vs₁
          let F₂ := twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f wl₂ vs₂
          max |F₁.1 t - F₂.1 t| |F₁.2 t - F₂.2 t| ≤ C_lip * Real.sqrt (t - t₀) * D := by
  obtain ⟨B_sep, hB_pos, hB⟩ := exists_causalHeatKernel_offDiag_bounds hσ₀
  set cγ := (M.liquidConductivity + M.solidConductivity) / M.latentHeatVol
  set Λb := cγ * Mb
  have hcγ_nn : 0 ≤ cγ := by
    have := M.liquidConductivity_pos; have := M.solidConductivity_pos
    have := M.latentHeatVol_pos; positivity
  have hΛb_nn : 0 ≤ Λb := mul_nonneg hcγ_nn hMb
  set L := M.domainLength
  have hL : 0 < L := M.domainLength_pos
  set Mql := Mq / M.liquidConductivity; set Mqs := Mq / M.solidConductivity
  let phaseC : ℝ → ℝ → ℝ := fun α Mqp ↦
    2 * cγ * (B_sep * (1 + (2 * L) ^ 2) * M₀ * L + C₀ * (Λb / α) +
        3 * C₀ / Real.sqrt (Real.pi * α)) +
      4 * (α * T) * (B_sep * (1 + (2 * L) ^ 2)) * Mqp * cγ +
      2 * ((α * T) * (B_sep * (1 + (2 * L) ^ 2)) * Mb * cγ +
        α * (2 * cγ * (B_sep * (1 + (2 * L) ^ 2)) * Mb + B_sep * (2 * L))) +
      (4 * cγ * Mb + Λb) / Real.sqrt (Real.pi * α)
  set C_lip := max (phaseC M.liquidDiffusivity Mql) (phaseC M.solidDiffusivity Mqs) + 1
  have hC_pos : 0 < C_lip := by
    have hαl := M.liquidDiffusivity_pos; have hkl := M.liquidConductivity_pos
    have hpl : 0 ≤ phaseC M.liquidDiffusivity Mql := by dsimp [phaseC, Mql]; positivity
    exact add_pos_of_nonneg_of_pos (hpl.trans (le_max_left _ _)) one_pos
  refine ⟨C_lip, hC_pos, fun t₀ t₁ D wl₁ vs₁ wl₂ vs₂ ht₀ _ ht₁T hδ1 hD
      hwl₁_c hvs₁_c hwl₂_c hvs₂_c hvb₁ hvb₂ hpast htail hs₁_m hs₂_m t ht ↦ ?_⟩
  dsimp only
  set s₁ := twoPhaseCurve M s₀ wl₁ vs₁; set s₂ := twoPhaseCurve M s₀ wl₂ vs₂
  have hs₁_lip := twoPhaseCurve_lip (M := M) (s₀ := s₀) hwl₁_c hvs₁_c hvb₁
  have hs₂_lip := twoPhaseCurve_lip (M := M) (s₀ := s₀) hwl₂_c hvs₂_c hvb₂
  have hs_past : Set.EqOn s₁ s₂ (Set.Icc 0 t₀) := fun τ hτ ↦ twoPhaseCurve_eq_on_past hpast hτ
  have hs_tail : ∀ a ∈ Set.Icc t₀ t₁, ∀ b ∈ Set.Icc a t₁,
      |(s₁ b - s₁ a) - (s₂ b - s₂ a)| ≤ cγ * D * (b - a) := fun a ha b hb ↦
    twoPhaseCurve_diff_tail ht₀ hwl₁_c hvs₁_c hwl₂_c hvs₂_c hvb₁ hvb₂ htail ha hb
  have hliq := abs_two_mul_phaseLayerTempX_sub_le (L := L) M.liquidDiffusivity_pos ht₀ ht.1 ht.2
    ht₁T hδ1 hs₀.1 hs₀.2.le hσ₀ hB_pos hM₀ hC₀ (div_nonneg hMq M.liquidConductivity_pos.le) hMb
    hΛb_nn hcγ_nn hD hB (hTl₀_cont.sub continuousOn_const) hTl₀_bdd (hqc_cont.div_const _)
    (fun τ hτ ↦ by
      rw [abs_div, abs_of_pos M.liquidConductivity_pos]
      exact div_le_div_of_nonneg_right (hqc_bdd τ hτ) M.liquidConductivity_pos.le)
    (twoPhaseCurve_zero M s₀ wl₁ vs₁) (twoPhaseCurve_zero M s₀ wl₂ vs₂) hs₁_lip hs₂_lip
    (fun τ hτ ↦ ⟨(hs₁_m τ hτ).1, by linarith only [(hs₁_m τ hτ).2, hσ₀]⟩)
    (fun τ hτ ↦ ⟨(hs₂_m τ hτ).1, by linarith only [(hs₂_m τ hτ).2, hσ₀]⟩)
    hwl₁_c hwl₂_c (fun τ hτ ↦ (hvb₁ τ hτ).1) (fun τ hτ ↦ (hvb₂ τ hτ).1)
    hs_past (fun τ hτ ↦ (hpast τ hτ).1) (fun τ hτ ↦ (htail τ hτ).1) hs_tail
  have hsol := abs_two_mul_phaseLayerTempX_sub_le (L := L)
    (r₁ := fun τ ↦ L - s₁ τ) (r₂ := fun τ ↦ L - s₂ τ) M.solidDiffusivity_pos ht₀ ht.1 ht.2 ht₁T hδ1
    (sub_pos.mpr hs₀.2) (by linarith only [hs₀.1]) hσ₀ hB_pos hM₀ hC₀
    (div_nonneg hMq M.solidConductivity_pos.le) hMb hΛb_nn hcγ_nn hD hB
    (continuousOn_const.sub (hTs₀_cont.comp
      (by fun_prop : ContinuousOn (fun y : ℝ ↦ M.domainLength - y) _)
      fun y hy ↦ ⟨by linarith only [hy.2], by linarith only [hy.1]⟩))
    hTs₀_bdd (hqf_cont.div_const _)
    (fun τ hτ ↦ by
      rw [abs_div, abs_of_pos M.solidConductivity_pos]
      exact div_le_div_of_nonneg_right (hqf_bdd τ hτ) M.solidConductivity_pos.le)
    (by simp [s₁, twoPhaseCurve_zero]) (by simp [s₂, twoPhaseCurve_zero])
    (fun a ha b hb ↦ by
      rw [show L - s₁ a - (L - s₁ b) = -(s₁ a - s₁ b) by ring, abs_neg]; exact hs₁_lip a ha b hb)
    (fun a ha b hb ↦ by
      rw [show L - s₂ a - (L - s₂ b) = -(s₂ a - s₂ b) by ring, abs_neg]; exact hs₂_lip a ha b hb)
    (fun τ hτ ↦ ⟨by linarith only [(hs₁_m τ hτ).2], by linarith only [(hs₁_m τ hτ).1, hσ₀]⟩)
    (fun τ hτ ↦ ⟨by linarith only [(hs₂_m τ hτ).2], by linarith only [(hs₂_m τ hτ).1, hσ₀]⟩)
    hvs₁_c hvs₂_c (fun τ hτ ↦ (hvb₁ τ hτ).2) (fun τ hτ ↦ (hvb₂ τ hτ).2)
    (fun τ hτ ↦ by change L - s₁ τ = L - s₂ τ; rw [hs_past hτ]) (fun τ hτ ↦ (hpast τ hτ).2)
    (fun τ hτ ↦ (htail τ hτ).2)
    (fun a ha b hb ↦ by
      rw [show (L - s₁ b - (L - s₁ a)) - (L - s₂ b - (L - s₂ a)) =
        -((s₁ b - s₁ a) - (s₂ b - s₂ a)) by ring, abs_neg]; exact hs_tail a ha b hb)
  refine max_le (hliq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (Real.sqrt_nonneg _)) hD))
    (hsol.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (Real.sqrt_nonneg _)) hD))
  · exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  · exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)

end Contraction

end PaperLib.StefanProblem
