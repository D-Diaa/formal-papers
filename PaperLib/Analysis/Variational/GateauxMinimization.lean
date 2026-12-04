/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Calculus.Gateaux
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Gâteaux-Differentiable Strict Convex Minimization on Reflexive Spaces

Building on `HasGateauxDerivAt` (`PaperLib.Analysis.Calculus.Gateaux`), this module develops
supporting tangent inequalities under convexity and strict convexity, critical-point
global-minimizer equivalences and uniqueness, weak lower semicontinuity from convexity and
everywhere Gâteaux differentiability (without prior norm-continuity), and the Jaffe–Taubes
minimization theorem on open balls of reflexive real normed spaces.

## Main declarations

* `HasGateauxDerivAt.le_sub_of_convexOn`,
  `HasGateauxDerivAt.lt_sub_of_strictConvex`,
  `HasGateauxDerivAt.eq_zero_iff_isMinOn_univ_of_convexOn`,
  `HasGateauxDerivAt.eq_of_eq_zero_of_strictConvex`: supporting tangent inequalities and
  convex critical-point characterizations.
* `HasGateauxDerivAt.lowerSemicontinuous_comp_toWeakSpace_symm_of_convexOn`,
  `HasGateauxDerivAt.lowerSemicontinuous_of_convexOn`:
  weak and norm lower semicontinuity of globally convex Gâteaux-differentiable functionals via
  intersections of closed affine half-spaces in `WeakSpace ℝ E`.
* `existsUnique_isMinOn_ball_of_strictConvex_hasGateauxDerivAt`,
  `existsUnique_isMinOn_ball_of_strictConvex_hasGateauxDerivAt'`,
  `existsUnique_critical_of_strictConvex_hasGateauxDerivAt`:
  Jaffe–Taubes unique interior-ball minimizer and critical-point theorem on reflexive normed spaces.
* `exists_gateauxMinimization_lpTwo_witness`,
  `exists_gateauxMin_delta_zero_counterexample`,
  `exists_gateauxMin_nonStrictConvex_counterexample`,
  `exists_gateauxMin_zero_critical_counterexample`:
  infinite-dimensional `ℓ²(ℕ)` witness and sharpness counterexamples.
-/

public section

open Filter Function Metric Set Topology
open scoped ENNReal InnerProductSpace

/-! ### Convex supporting tangent inequalities, Fermat's rule, and weak lower semicontinuity -/

section ConvexTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma add_smul_convex_comb (u v : E) {a b p q : ℝ} (hpq : p + q = 1) :
    u + (p • a + q • b) • (v - u) = p • (u + a • (v - u)) + q • (u + b • (v - u)) := by
  calc u + (p • a + q • b) • (v - u)
    _ = (p + q) • u + (p * a + q * b) • (v - u) := by rw [hpq, one_smul]; rfl
    _ = p • (u + a • (v - u)) + q • (u + b • (v - u)) := by module

/-- **Supporting tangent inequality for convex Gâteaux-differentiable functionals.** If
`S : E → ℝ` is convex on `Set.univ` and has Gâteaux derivative `dS` at `u`, then
`dS (v - u) ≤ S v - S u` for every `v : E`. -/
theorem HasGateauxDerivAt.le_sub_of_convexOn {S : E → ℝ} {dS : StrongDual ℝ E} {u : E}
    (hS : HasGateauxDerivAt S dS u) (hConv : ConvexOn ℝ Set.univ S) (v : E) :
    dS (v - u) ≤ S v - S u := by
  let g : ℝ → ℝ := fun t ↦ S (u + t • (v - u))
  have hg_conv : ConvexOn ℝ Set.univ g := ⟨convex_univ, fun a _ b _ p q hp hq hpq ↦ by
    dsimp only [g]
    rw [add_smul_convex_comb u v hpq]
    exact hConv.2 (mem_univ _) (mem_univ _) hp hq hpq⟩
  have hslope := hg_conv.le_slope_of_hasDerivAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    zero_lt_one (hS (v - u))
  rw [slope_def_field] at hslope
  simpa [g] using hslope

/-- **Strict supporting tangent inequality for strictly convex Gâteaux-differentiable
functionals.** If `S : E → ℝ` is strictly convex on `Set.univ` and has Gâteaux derivative `dS` at
`u`, then `dS (v - u) < S v - S u` for every `v ≠ u`. -/
theorem HasGateauxDerivAt.lt_sub_of_strictConvex {S : E → ℝ} {dS : StrongDual ℝ E} {u v : E}
    (hS : HasGateauxDerivAt S dS u) (hStrict : StrictConvexOn ℝ Set.univ S) (hvu : v ≠ u) :
    dS (v - u) < S v - S u := by
  let g : ℝ → ℝ := fun t ↦ S (u + t • (v - u))
  have hg_strict : StrictConvexOn ℝ Set.univ g := ⟨convex_univ, fun a _ b _ hab p q hp hq hpq ↦ by
    have hne : u + a • (v - u) ≠ u + b • (v - u) := by
      intro heq
      have h0 : (a - b) • (v - u) = 0 := by
        rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel heq)
      rcases smul_eq_zero.mp h0 with h1 | h2
      · exact hab (sub_eq_zero.mp h1)
      · exact hvu (sub_eq_zero.mp h2)
    dsimp only [g]
    rw [add_smul_convex_comb u v hpq]
    exact hStrict.2 (mem_univ _) (mem_univ _) hne hp hq hpq⟩
  have hslope := hg_strict.lt_slope_of_hasDerivAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    zero_lt_one (hS (v - u))
  rw [slope_def_field] at hslope
  simpa [g] using hslope

/-- **Critical-point global-minimizer equivalence under convexity.** For a globally convex
functional `S : E → ℝ` with Gâteaux derivative `dS` at `u`, `dS = 0` if and only if `u` is a
global minimizer of `S` on `Set.univ`. -/
theorem HasGateauxDerivAt.eq_zero_iff_isMinOn_univ_of_convexOn
    {S : E → ℝ} {dS : StrongDual ℝ E} {u : E}
    (hS : HasGateauxDerivAt S dS u) (hConv : ConvexOn ℝ Set.univ S) :
    dS = 0 ↔ IsMinOn S Set.univ u := by
  refine ⟨fun hd ↦ isMinOn_univ_iff.mpr fun v ↦ ?_,
    fun hmin ↦ IsLocalMin.hasGateauxDerivAt_eq_zero ?_ hS⟩
  · have hle := hS.le_sub_of_convexOn hConv v
    rw [hd, zero_apply] at hle
    linarith
  · exact Filter.Eventually.of_forall fun v ↦ hmin (mem_univ v)

/-- **Uniqueness of critical points under strict convexity.** If `S : E → ℝ` is strictly convex on
`Set.univ` and has zero Gâteaux derivative at both `u₁` and `u₂`, then `u₁ = u₂`. -/
theorem HasGateauxDerivAt.eq_of_eq_zero_of_strictConvex
    {S : E → ℝ} {dS₁ dS₂ : StrongDual ℝ E} {u₁ u₂ : E}
    (hS₁ : HasGateauxDerivAt S dS₁ u₁) (hS₂ : HasGateauxDerivAt S dS₂ u₂)
    (hStrict : StrictConvexOn ℝ Set.univ S) (hd₁ : dS₁ = 0) (hd₂ : dS₂ = 0) :
    u₁ = u₂ := by
  by_contra hne
  have h1 : 0 < S u₂ - S u₁ := by
    simpa [hd₁] using hS₁.lt_sub_of_strictConvex hStrict (Ne.symm hne)
  have h2 : 0 < S u₁ - S u₂ := by
    simpa [hd₂] using hS₂.lt_sub_of_strictConvex hStrict hne
  linarith

/-- **Weak lower semicontinuity from convexity and Gâteaux differentiability.** Every globally
convex functional `S : E → ℝ` admitting continuous linear Gâteaux derivatives at all points is
lower semicontinuous on `WeakSpace ℝ E` (without assuming norm continuity). -/
theorem HasGateauxDerivAt.lowerSemicontinuous_comp_toWeakSpace_symm_of_convexOn
    {S : E → ℝ} {dS : E → StrongDual ℝ E}
    (hGat : ∀ u : E, HasGateauxDerivAt S (dS u) u) (hConv : ConvexOn ℝ Set.univ S) :
    LowerSemicontinuous (fun w : WeakSpace ℝ E ↦ S ((toWeakSpace ℝ E).symm w)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  have hsub :
      (fun w : WeakSpace ℝ E ↦ S ((toWeakSpace ℝ E).symm w)) ⁻¹' Iic c =
        ⋂ u : E, {w : WeakSpace ℝ E | S u + dS u ((toWeakSpace ℝ E).symm w - u) ≤ c} := by
    ext w
    simp only [mem_preimage, mem_Iic, mem_iInter, mem_ofPred_eq]
    refine ⟨fun hw u ↦ ?_, fun h ↦ ?_⟩
    · linarith [(hGat u).le_sub_of_convexOn hConv ((toWeakSpace ℝ E).symm w)]
    · simpa only [sub_self, map_zero, add_zero] using h ((toWeakSpace ℝ E).symm w)
  rw [hsub]
  refine isClosed_iInter fun u ↦ ?_
  have heval : Continuous (fun w : WeakSpace ℝ E ↦ dS u ((toWeakSpace ℝ E).symm w)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ E).flip (dS u)
  have hcont : Continuous (fun w : WeakSpace ℝ E ↦ S u + dS u ((toWeakSpace ℝ E).symm w - u)) := by
    have hfun : (fun w : WeakSpace ℝ E ↦ S u + dS u ((toWeakSpace ℝ E).symm w - u)) =
        fun w : WeakSpace ℝ E ↦ S u + (dS u ((toWeakSpace ℝ E).symm w) - dS u u) := by
      ext w; rw [map_sub]
    rw [hfun]
    exact continuous_const.add (heval.sub continuous_const)
  exact isClosed_Iic.preimage hcont

/-- Norm lower semicontinuity follows from convexity and everywhere Gâteaux differentiability. -/
theorem HasGateauxDerivAt.lowerSemicontinuous_of_convexOn
    {S : E → ℝ} {dS : E → StrongDual ℝ E}
    (hGat : ∀ u : E, HasGateauxDerivAt S (dS u) u) (hConv : ConvexOn ℝ Set.univ S) :
    LowerSemicontinuous S := by
  simpa only [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace, LinearEquiv.symm_apply_apply] using
    (HasGateauxDerivAt.lowerSemicontinuous_comp_toWeakSpace_symm_of_convexOn hGat hConv).comp
      (toWeakSpaceCLM ℝ E).continuous

end ConvexTangent

/-! ### Jaffe–Taubes Gâteaux-differentiable strict convex minimization -/

section MinimizationTheorem

/-- **Jaffe–Taubes Gâteaux-differentiable strict convex minimization on reflexive spaces.** Let
`E` be a reflexive real normed space, let `S : E → ℝ` be strictly convex on `Set.univ` with
Gâteaux derivative `dS u : StrongDual ℝ E` at every `u : E`, and suppose `R > 0` and `δ > 0`
satisfy `δ ≤ dS u u` whenever `‖u‖ = R`. Then there exists a unique `u₀ : E` such that
`‖u₀‖ < R`, `IsMinOn S Set.univ u₀`, and `dS u₀ = 0`. -/
theorem existsUnique_isMinOn_ball_of_strictConvex_hasGateauxDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {S : E → ℝ} {dS : E → StrongDual ℝ E}
    (hStrict : StrictConvexOn ℝ Set.univ S) (hGat : ∀ u : E, HasGateauxDerivAt S (dS u) u)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hSphere : ∀ u : E, ‖u‖ = R → δ ≤ dS u u) :
    ∃! u₀ : E, ‖u₀‖ < R ∧ IsMinOn S Set.univ u₀ ∧ dS u₀ = 0 := by
  let K : Set (WeakSpace ℝ E) := toWeakSpace ℝ E '' closedBall (0 : E) R
  have hK_ne : K.Nonempty := ⟨toWeakSpace ℝ E 0, 0, mem_closedBall_self hR.le, rfl⟩
  have hK_comp : IsCompact K := TauCeti.isCompact_toWeakSpace_closedBall hRefl 0 R
  have hlsc := HasGateauxDerivAt.lowerSemicontinuous_comp_toWeakSpace_symm_of_convexOn
    hGat hStrict.convexOn
  obtain ⟨w₀, hw₀K, hw₀_min⟩ :=
    LowerSemicontinuousOn.exists_isMinOn hK_ne hK_comp (hlsc.lowerSemicontinuousOn K)
  obtain ⟨u₀, hu₀B, rfl⟩ := hw₀K
  have hu₀_le : ‖u₀‖ ≤ R := mem_closedBall_zero_iff.mp hu₀B
  have hu₀_ball_min : IsMinOn S (closedBall (0 : E) R) u₀ := isMinOn_iff.mpr fun v hv ↦ by
    simpa only [LinearEquiv.symm_apply_apply] using isMinOn_iff.mp hw₀_min _ ⟨v, hv, rfl⟩
  have hu₀_lt : ‖u₀‖ < R := by
    by_contra hnot
    have hu₀_eq : ‖u₀‖ = R := le_antisymm hu₀_le (not_lt.mp hnot)
    have hrad_neg : dS u₀ (-u₀) < 0 := by
      rw [map_neg]; linarith [hSphere u₀ hu₀_eq]
    have hslope : Tendsto (fun t : ℝ ↦ (S (u₀ + t • (-u₀)) - S u₀) / t) (𝓝[>] 0)
        (𝓝 (dS u₀ (-u₀))) := by
      simpa only [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul] using
        HasDerivAt.tendsto_slope_zero_right (hGat u₀ (-u₀))
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 ∧ (S (u₀ + t • (-u₀)) - S u₀) / t < 0 :=
      Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one) (hslope.eventually (Iio_mem_nhds hrad_neg))
    obtain ⟨t, ht_Ioo, ht_slope⟩ := hev.exists
    have hS_lt : S (u₀ + t • (-u₀)) < S u₀ := by
      by_contra! hge
      exact not_le_of_gt ht_slope (div_nonneg (sub_nonneg.mpr hge) ht_Ioo.1.le)
    have hmem : u₀ + t • (-u₀) ∈ closedBall (0 : E) R := by
      have heq : u₀ + t • (-u₀) = (1 - t) • u₀ := by rw [sub_smul, one_smul, smul_neg]; abel
      rw [mem_closedBall_zero_iff, heq, norm_smul, Real.norm_of_nonneg (by linarith [ht_Ioo.2]),
        hu₀_eq]
      nlinarith [ht_Ioo.1]
    exact not_lt_of_ge (hu₀_ball_min hmem) hS_lt
  have hloc : IsLocalMin S u₀ := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu₀_lt)] with v hv
    exact hu₀_ball_min (ball_subset_closedBall hv)
  have hd₀ : dS u₀ = 0 := hloc.hasGateauxDerivAt_eq_zero (hGat u₀)
  have hmin : IsMinOn S Set.univ u₀ :=
    ((hGat u₀).eq_zero_iff_isMinOn_univ_of_convexOn hStrict.convexOn).mp hd₀
  refine ⟨u₀, ⟨hu₀_lt, hmin, hd₀⟩, fun y ⟨_, hy_min, _⟩ ↦ ?_⟩
  exact hStrict.eq_of_isMinOn hy_min hmin (mem_univ y) (mem_univ u₀)

/-- Ball-minimizer formulation of
`existsUnique_isMinOn_ball_of_strictConvex_hasGateauxDerivAt`: `S` admits a unique global
minimizer `u₀` inside `{u : E | ‖u‖ < R}`. -/
theorem existsUnique_isMinOn_ball_of_strictConvex_hasGateauxDerivAt'
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {S : E → ℝ} {dS : E → StrongDual ℝ E}
    (hStrict : StrictConvexOn ℝ Set.univ S) (hGat : ∀ u : E, HasGateauxDerivAt S (dS u) u)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hSphere : ∀ u : E, ‖u‖ = R → δ ≤ dS u u) :
    ∃! u₀ : E, ‖u₀‖ < R ∧ IsMinOn S Set.univ u₀ := by
  obtain ⟨u₀, ⟨hu₀_lt, hu₀_min, _⟩, huniq⟩ :=
    existsUnique_isMinOn_ball_of_strictConvex_hasGateauxDerivAt hRefl hStrict hGat hR hδ hSphere
  refine ⟨u₀, ⟨hu₀_lt, hu₀_min⟩, fun y ⟨hy_lt, hy_min⟩ ↦ huniq y ⟨hy_lt, hy_min, ?_⟩⟩
  exact ((hGat y).eq_zero_iff_isMinOn_univ_of_convexOn hStrict.convexOn).mpr hy_min

/-- Critical-point formulation of
`existsUnique_isMinOn_ball_of_strictConvex_hasGateauxDerivAt`: `S` admits a unique
critical point `u₀` with `dS u₀ = 0`. -/
theorem existsUnique_critical_of_strictConvex_hasGateauxDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {S : E → ℝ} {dS : E → StrongDual ℝ E}
    (hStrict : StrictConvexOn ℝ Set.univ S) (hGat : ∀ u : E, HasGateauxDerivAt S (dS u) u)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hSphere : ∀ u : E, ‖u‖ = R → δ ≤ dS u u) :
    ∃! u₀ : E, dS u₀ = 0 := by
  obtain ⟨u₀, ⟨_, _, hd₀⟩, _⟩ :=
    existsUnique_isMinOn_ball_of_strictConvex_hasGateauxDerivAt hRefl hStrict hGat hR hδ hSphere
  exact ⟨u₀, hd₀, fun y hy ↦
    (hGat y).eq_of_eq_zero_of_strictConvex (hGat u₀) hStrict hy hd₀⟩

end MinimizationTheorem

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma strictConvexOn_univ_norm_sq_sub {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e₀ : E) :
    StrictConvexOn ℝ Set.univ (fun u : E ↦ ‖u - e₀‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  let x' : E := x - e₀
  let y' : E := y - e₀
  have hne : x' ≠ y' := fun heq ↦ hxy (sub_left_inj.mp heq)
  have hdecomp : a • x + b • y - e₀ = a • x' + b • y' := by
    calc a • x + b • y - e₀ = a • x + b • y - (a + b) • e₀ := by rw [hab, one_smul]
      _ = a • (x - e₀) + b • (y - e₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  have h1 : ‖a • x' + b • y'‖ ^ 2 =
      a ^ 2 * ‖x'‖ ^ 2 + 2 * a * b * ⟪x', y'⟫_ℝ + b ^ 2 * ‖y'‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right]
    ring
  have h2 : ‖x' - y'‖ ^ 2 = ‖x'‖ ^ 2 - 2 * ⟪x', y'⟫_ℝ + ‖y'‖ ^ 2 := norm_sub_sq_real x' y'
  have hdiff : a * ‖x'‖ ^ 2 + b * ‖y'‖ ^ 2 - ‖a • x' + b • y'‖ ^ 2 =
      a * b * ‖x' - y'‖ ^ 2 := by
    calc a * ‖x'‖ ^ 2 + b * ‖y'‖ ^ 2 - ‖a • x' + b • y'‖ ^ 2
      _ = a * (a + b) * ‖x'‖ ^ 2 + b * (a + b) * ‖y'‖ ^ 2 -
            (a ^ 2 * ‖x'‖ ^ 2 + 2 * a * b * ⟪x', y'⟫_ℝ + b ^ 2 * ‖y'‖ ^ 2) := by
          rw [hab, mul_one, mul_one, h1]
      _ = a * b * (‖x'‖ ^ 2 - 2 * ⟪x', y'⟫_ℝ + ‖y'‖ ^ 2) := by ring
      _ = a * b * ‖x' - y'‖ ^ 2 := by rw [h2]
  have hpos : 0 < a * b * ‖x' - y'‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))
  dsimp only
  rw [hdecomp]
  simp only [smul_eq_mul]
  linarith

private lemma hasGateauxDerivAt_norm_sq_sub {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (e₀ u : E) :
    HasGateauxDerivAt (fun x : E ↦ ‖x - e₀‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ E (u - e₀)) u := fun h ↦ by
  rw [HasLineDerivAt]
  have heq : (fun t : ℝ ↦ ‖u + t • h - e₀‖ ^ 2) =
      fun t : ℝ ↦ ‖u - e₀‖ ^ 2 + (2 * ⟪u - e₀, h⟫_ℝ) * t + ‖h‖ ^ 2 * t ^ 2 := by
    ext t
    rw [show u + t • h - e₀ = (u - e₀) + t • h by abel, norm_add_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hd : HasDerivAt
      (fun t : ℝ ↦ ‖u - e₀‖ ^ 2 + (2 * ⟪u - e₀, h⟫_ℝ) * t + ‖h‖ ^ 2 * t ^ 2)
      (2 * ⟪u - e₀, h⟫_ℝ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ ‖u - e₀‖ ^ 2 + (2 * ⟪u - e₀, h⟫_ℝ) * t)
        (2 * ⟪u - e₀, h⟫_ℝ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪u - e₀, h⟫_ℝ)).const_add (‖u - e₀‖ ^ 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ ‖h‖ ^ 2 * t ^ 2) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖h‖ ^ 2))
    convert h1.add h2 using 1
    ring
  rw [heq]
  simpa only [smul_apply, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul] using hd

/-- **Infinite-dimensional Hilbert witness on `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2`.** With
`e₀ = lp.single 2 0 1`, the functional `S u = ‖u - e₀‖ ^ 2` satisfies all hypotheses of
`existsUnique_isMinOn_ball_of_strictConvex_hasGateauxDerivAt` with `R = 2` and `δ = 2`,
and uniquely attains its global minimum at `e₀ ≠ 0`. -/
theorem exists_gateauxMinimization_lpTwo_witness :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      ∃ (S : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ)
        (dS : lp (fun _ : ℕ ↦ ℝ) 2 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
        (e₀ : lp (fun _ : ℕ ↦ ℝ) 2),
        e₀ ≠ 0 ∧ StrictConvexOn ℝ Set.univ S ∧
        (∀ u, HasGateauxDerivAt S (dS u) u) ∧
        (∀ u, ‖u‖ = 2 → (2 : ℝ) ≤ dS u u) ∧
        (‖e₀‖ < 2 ∧ IsMinOn S Set.univ e₀ ∧ dS e₀ = 0) ∧
        (∃! u₀, ‖u₀‖ < 2 ∧ IsMinOn S Set.univ u₀ ∧ dS u₀ = 0) := by
  have hRefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1
    rw [lp.norm_single two_pos, norm_one]
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀_norm]; norm_num)
  let S : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := fun u ↦ ‖u - e₀‖ ^ 2
  let dS : lp (fun _ : ℕ ↦ ℝ) 2 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    fun u ↦ (2 : ℝ) • InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (u - e₀)
  have hStrict : StrictConvexOn ℝ Set.univ S := strictConvexOn_univ_norm_sq_sub e₀
  have hGat : ∀ u : lp (fun _ : ℕ ↦ ℝ) 2, HasGateauxDerivAt S (dS u) u :=
    fun u ↦ hasGateauxDerivAt_norm_sq_sub e₀ u
  have hSphere : ∀ u : lp (fun _ : ℕ ↦ ℝ) 2, ‖u‖ = 2 → (2 : ℝ) ≤ dS u u := fun u hu ↦ by
    have hcs : ⟪e₀, u⟫_ℝ ≤ ‖e₀‖ * ‖u‖ := real_inner_le_norm e₀ u
    rw [he₀_norm, hu, one_mul] at hcs
    have hd : dS u u = 2 * (‖u‖ ^ 2 - ⟪e₀, u⟫_ℝ) := by
      simp only [dS, smul_apply, InnerProductSpace.toDual_apply_apply,
        smul_eq_mul, inner_sub_left, real_inner_self_eq_norm_sq]
    rw [hd, hu]
    linarith
  have he₀_lt : ‖e₀‖ < 2 := by rw [he₀_norm]; norm_num
  have he₀_min : IsMinOn S Set.univ e₀ := fun u _ ↦ by simp [S]
  have he₀_crit : dS e₀ = 0 := by simp [dS]
  have huniq := existsUnique_isMinOn_ball_of_strictConvex_hasGateauxDerivAt hRefl hStrict hGat
    (R := 2) (δ := 2) zero_lt_two zero_lt_two hSphere
  exact ⟨hRefl, S, dS, e₀, he₀_ne, hStrict, hGat, hSphere, ⟨he₀_lt, he₀_min, he₀_crit⟩, huniq⟩

/-- **Sharpness of `δ > 0` for strict open-ball localization.** On `ℝ`, `S x = (x - 1) ^ 2` is
strictly convex and Gâteaux differentiable everywhere with `0 ≤ dS x x` on the sphere `‖x‖ = 1`
(`δ = 0`), and attains its unique global minimum at `x₀ = 1`, which lies on the boundary `‖x₀‖ = 1`
rather than inside `‖x‖ < 1`. -/
theorem exists_gateauxMin_delta_zero_counterexample :
    ∃ (S : ℝ → ℝ) (dS : ℝ → StrongDual ℝ ℝ),
      StrictConvexOn ℝ Set.univ S ∧ (∀ x, HasGateauxDerivAt S (dS x) x) ∧
      (∀ x : ℝ, ‖x‖ = 1 → (0 : ℝ) ≤ dS x x) ∧
      (∃! x₀ : ℝ, IsMinOn S Set.univ x₀ ∧ dS x₀ = 0) ∧
      ¬ ∃ x₀ : ℝ, ‖x₀‖ < 1 ∧ IsMinOn S Set.univ x₀ := by
  let S : ℝ → ℝ := fun x ↦ ‖x - (1 : ℝ)‖ ^ 2
  let dS : ℝ → StrongDual ℝ ℝ := fun x ↦ (2 * (x - 1)) • ContinuousLinearMap.id ℝ ℝ
  have hStrict : StrictConvexOn ℝ Set.univ S := strictConvexOn_univ_norm_sq_sub (1 : ℝ)
  have hGat : ∀ x : ℝ, HasGateauxDerivAt S (dS x) x := fun x ↦ by
    have h0 := hasGateauxDerivAt_norm_sq_sub (1 : ℝ) x
    have hd_eq : (2 : ℝ) • InnerProductSpace.toDual ℝ ℝ (x - 1) = dS x := by
      ext
      simp [dS, InnerProductSpace.toDual_apply_apply]
    exact hd_eq ▸ h0
  have hSphere : ∀ x : ℝ, ‖x‖ = 1 → (0 : ℝ) ≤ dS x x := fun x hx ↦ by
    have hd : dS x x = 2 * (x - 1) * x := by
      simp only [dS, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [Real.norm_eq_abs] at hx
    rcases abs_eq zero_le_one |>.mp hx with rfl | rfl <;> rw [hd] <;> norm_num
  have hmin1 : IsMinOn S Set.univ (1 : ℝ) := isMinOn_univ_iff.mpr fun y ↦ by
    have h1 : S 1 = 0 := by simp [S]
    rw [h1]; exact sq_nonneg _
  have hcrit1 : dS 1 = 0 := by simp [dS]
  have huniq : ∃! x₀ : ℝ, IsMinOn S Set.univ x₀ ∧ dS x₀ = 0 :=
    ⟨1, ⟨hmin1, hcrit1⟩, fun y ⟨hy_min, _⟩ ↦ hStrict.eq_of_isMinOn hy_min hmin1 (mem_univ y)
      (mem_univ 1)⟩
  have hno_ball : ¬ ∃ x₀ : ℝ, ‖x₀‖ < 1 ∧ IsMinOn S Set.univ x₀ := fun ⟨x₀, hx₀_lt, hx₀_min⟩ ↦ by
    have heq : x₀ = 1 := hStrict.eq_of_isMinOn hx₀_min hmin1 (mem_univ x₀) (mem_univ 1)
    rw [heq, norm_one] at hx₀_lt
    exact lt_irrefl 1 hx₀_lt
  exact ⟨S, dS, hStrict, hGat, hSphere, huniq, hno_ball⟩

private lemma convexOn_posPart_abs_sub_one_sq :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ (max 0 (|x| - 1)) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : |a • x + b • y| - 1 ≤ a * (|x| - 1) + b * (|y| - 1) := by
    calc |a • x + b • y| - 1
      _ ≤ |a • x| + |b • y| - 1 := sub_le_sub_right (abs_add_le _ _) 1
      _ = a * |x| + b * |y| - (a + b) := by
          rw [smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, hab]
      _ = a * (|x| - 1) + b * (|y| - 1) := by ring
  have h2 : max 0 (|a • x + b • y| - 1) ≤ a * max 0 (|x| - 1) + b * max 0 (|y| - 1) := by
    refine max_le (by positivity) ?_
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
  have hsq : (max 0 (|a • x + b • y| - 1)) ^ 2 ≤
      (a * max 0 (|x| - 1) + b * max 0 (|y| - 1)) ^ 2 :=
    pow_le_pow_left₀ (le_max_left _ _) h2 2
  have hlin : (a * max 0 (|x| - 1) + b * max 0 (|y| - 1)) ^ 2 ≤
      a * (max 0 (|x| - 1)) ^ 2 + b * (max 0 (|y| - 1)) ^ 2 := by
    have hdiff : 0 ≤ a * b * (max 0 (|x| - 1) - max 0 (|y| - 1)) ^ 2 := by positivity
    calc (a * max 0 (|x| - 1) + b * max 0 (|y| - 1)) ^ 2
      _ = (a + b) * (a * (max 0 (|x| - 1)) ^ 2 + b * (max 0 (|y| - 1)) ^ 2) -
            a * b * (max 0 (|x| - 1) - max 0 (|y| - 1)) ^ 2 := by ring
      _ ≤ 1 * (a * (max 0 (|x| - 1)) ^ 2 + b * (max 0 (|y| - 1)) ^ 2) - 0 := by
          rw [hab]; exact sub_le_sub_left hdiff _
      _ = a * (max 0 (|x| - 1)) ^ 2 + b * (max 0 (|y| - 1)) ^ 2 := by ring
  simpa only [smul_eq_mul] using hsq.trans hlin

private lemma hasDerivAt_posPart_abs_sub_one_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (max 0 (|y| - 1)) ^ 2)
      (if x < -1 then 2 * (x + 1) else if x ≤ 1 then 0 else 2 * (x - 1)) x := by
  let f : ℝ → ℝ := fun y ↦ (max 0 (|y| - 1)) ^ 2
  rcases lt_trichotomy x (-1) with hx_lt | rfl | hx_gt
  · have hd_val : (if x < -1 then 2 * (x + 1) else if x ≤ 1 then 0 else 2 * (x - 1)) =
        2 * (x + 1) := by split_ifs <;> linarith
    rw [hd_val]
    have hev : f =ᶠ[𝓝 x] fun y : ℝ ↦ (y + 1) ^ 2 := by
      filter_upwards [Iio_mem_nhds hx_lt] with y (hy : y < -1)
      have hy0 : y ≤ 0 := by linarith
      dsimp only [f]
      rw [abs_of_nonpos hy0, max_eq_right (by linarith : 0 ≤ -y - 1)]
      ring
    exact (((hasDerivAt_id' x).add_const 1).fun_pow 2).congr_of_eventuallyEq hev |>.congr_deriv
      (by ring)
  · simp only [lt_self_iff_false, ↓reduceIte, show (-1 : ℝ) ≤ 1 by norm_num]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hbound : (fun h : ℝ ↦ f (-1 + h) - f (-1) - h • (0 : ℝ)) =ᶠ[𝓝 0] fun h : ℝ ↦
        if h < 0 then h ^ 2 else 0 := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one] with h hh
      have hf1 : f (-1) = 0 := by simp [f]
      rw [hf1, smul_zero, sub_zero, sub_zero]
      have hneg : -1 + h ≤ 0 := by linarith [hh.2]
      dsimp only [f]
      rw [abs_of_nonpos hneg]
      split_ifs with hh0
      · rw [max_eq_right (by linarith)]; ring
      · rw [max_eq_left (by linarith)]; ring
    have hlit : (fun h : ℝ ↦ if h < 0 then h ^ 2 else 0) =o[𝓝 0] (fun h : ℝ ↦ h) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
      split_ifs with hh0
      · rw [Real.norm_eq_abs, abs_pow, sq, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
      · simpa only [Real.norm_eq_abs, abs_zero] using mul_nonneg hc.le (abs_nonneg h)
    exact hlit.congr' hbound.symm EventuallyEq.rfl
  · rcases lt_trichotomy x 1 with hx_lt1 | rfl | hx_gt1
    · have hd_val : (if x < -1 then 2 * (x + 1) else if x ≤ 1 then 0 else 2 * (x - 1)) = 0 := by
        split_ifs <;> linarith
      rw [hd_val]
      have hev : f =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hx_gt hx_lt1] with y hy
        simp [f, abs_le.mpr ⟨hy.1.le, hy.2.le⟩]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    · simp only [show ¬((1 : ℝ) < -1) by norm_num, ↓reduceIte, le_refl]
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have hbound : (fun h : ℝ ↦ f (1 + h) - f 1 - h • (0 : ℝ)) =ᶠ[𝓝 0] fun h : ℝ ↦
          if 0 < h then h ^ 2 else 0 := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one] with h hh
        have hf1 : f 1 = 0 := by simp [f]
        rw [hf1, smul_zero, sub_zero, sub_zero]
        have hpos : 0 ≤ 1 + h := by linarith [hh.1]
        dsimp only [f]
        rw [abs_of_nonneg hpos]
        split_ifs with hh0
        · rw [max_eq_right (by linarith)]; ring
        · rw [max_eq_left (by linarith)]; ring
      have hlit : (fun h : ℝ ↦ if 0 < h then h ^ 2 else 0) =o[𝓝 0] (fun h : ℝ ↦ h) := by
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
        split_ifs with hh0
        · rw [Real.norm_eq_abs, abs_pow, sq, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
        · simpa only [Real.norm_eq_abs, abs_zero] using mul_nonneg hc.le (abs_nonneg h)
      exact hlit.congr' hbound.symm EventuallyEq.rfl
    · have hd_val : (if x < -1 then 2 * (x + 1) else if x ≤ 1 then 0 else 2 * (x - 1)) =
          2 * (x - 1) := by split_ifs <;> linarith
      rw [hd_val]
      have hev : f =ᶠ[𝓝 x] fun y : ℝ ↦ (y - 1) ^ 2 := by
        filter_upwards [Ioi_mem_nhds hx_gt1] with y (hy : 1 < y)
        dsimp only [f]
        rw [abs_of_nonneg (by linarith), max_eq_right (by linarith : 0 ≤ y - 1)]
      exact (((hasDerivAt_id' x).sub_const 1).fun_pow 2).congr_of_eventuallyEq hev |>.congr_deriv
        (by ring)

/-- **Sharpness of strict convexity for uniqueness under radial sphere coercivity.** On `ℝ`,
`S x = (max 0 (|x| - 1)) ^ 2` is convex and Gâteaux differentiable everywhere and satisfies
`2 ≤ dS x x` on `‖x‖ = 2` (`R = 2`, `δ = 2`), yet fails strict convexity and admits distinct
global minimizers and critical points `0 ≠ 1 / 2` inside `‖x‖ < 2`. -/
theorem exists_gateauxMin_nonStrictConvex_counterexample :
    ∃ (S : ℝ → ℝ) (dS : ℝ → StrongDual ℝ ℝ),
      ConvexOn ℝ Set.univ S ∧ (∀ x, HasGateauxDerivAt S (dS x) x) ∧
      (∀ x : ℝ, ‖x‖ = 2 → (2 : ℝ) ≤ dS x x) ∧
      ¬ StrictConvexOn ℝ Set.univ S ∧
      ∃ x₁ x₂ : ℝ, x₁ ≠ x₂ ∧
        (‖x₁‖ < 2 ∧ IsMinOn S Set.univ x₁ ∧ dS x₁ = 0) ∧
        (‖x₂‖ < 2 ∧ IsMinOn S Set.univ x₂ ∧ dS x₂ = 0) := by
  let S : ℝ → ℝ := fun x ↦ (max 0 (|x| - 1)) ^ 2
  let derivVal : ℝ → ℝ := fun x ↦
    if x < -1 then 2 * (x + 1) else if x ≤ 1 then 0 else 2 * (x - 1)
  let dS : ℝ → StrongDual ℝ ℝ := fun x ↦ derivVal x • ContinuousLinearMap.id ℝ ℝ
  have hConv : ConvexOn ℝ Set.univ S := convexOn_posPart_abs_sub_one_sq
  have hGat : ∀ x : ℝ, HasGateauxDerivAt S (dS x) x := fun x h ↦ by
    rw [HasLineDerivAt]
    dsimp only [S, dS, derivVal]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    have hshift : HasDerivAt (fun t : ℝ ↦ x + t * h) h 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const h).const_add x
    have hc := (hasDerivAt_posPart_abs_sub_one_sq (x + (0 : ℝ) * h)).comp 0 hshift
    simpa only [Function.comp_def, zero_mul, add_zero] using hc
  have hSphere : ∀ x : ℝ, ‖x‖ = 2 → (2 : ℝ) ≤ dS x x := fun x hx ↦ by
    have hd : dS x x = derivVal x * x := by
      simp only [dS, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [Real.norm_eq_abs] at hx
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.mp hx with rfl | rfl
    · rw [hd]; norm_num [derivVal]
    · rw [hd]; norm_num [derivVal]
  have hmin0 : IsMinOn S Set.univ (0 : ℝ) := isMinOn_univ_iff.mpr fun y ↦ by
    have h0 : S 0 = 0 := by simp [S]
    rw [h0]; exact sq_nonneg _
  have hminHalf : IsMinOn S Set.univ (1 / 2 : ℝ) := isMinOn_univ_iff.mpr fun y ↦ by
    have hhalf : S (1 / 2) = 0 := by simp [S]; norm_num
    rw [hhalf]; exact sq_nonneg _
  have hd0 : dS 0 = 0 := by ext; simp [dS, derivVal]; norm_num
  have hdHalf : dS (1 / 2) = 0 := by
    ext
    simp only [dS, derivVal, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, zero_apply]
    split_ifs <;> linarith
  have hnotStrict : ¬ StrictConvexOn ℝ Set.univ S := fun hsc ↦ by
    have heq := hsc.eq_of_isMinOn hmin0 hminHalf (mem_univ (0 : ℝ)) (mem_univ (1 / 2 : ℝ))
    norm_num at heq
  exact ⟨S, dS, hConv, hGat, hSphere, hnotStrict, 0, 1 / 2, by norm_num,
    ⟨by norm_num, hmin0, hd0⟩, ⟨by norm_num, hminHalf, hdHalf⟩⟩

/-- **Zero-functional sharpness witness for critical-point uniqueness.** The constant zero
functional `0 : E → ℝ` on any nontrivial normed space `E` is convex and Gâteaux differentiable with
zero derivative everywhere, yet fails strict convexity and has distinct critical points and global
minimizers. -/
theorem exists_gateauxMin_zero_critical_counterexample {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (S : E → ℝ) (dS : E → StrongDual ℝ E),
      ConvexOn ℝ Set.univ S ∧ (∀ u, HasGateauxDerivAt S (dS u) u) ∧
      ¬ StrictConvexOn ℝ Set.univ S ∧
      ∃ u₁ u₂ : E, u₁ ≠ u₂ ∧ IsMinOn S Set.univ u₁ ∧ IsMinOn S Set.univ u₂ ∧
        dS u₁ = 0 ∧ dS u₂ = 0 := by
  obtain ⟨u₁, u₂, hne⟩ := exists_pair_ne E
  have hmin1 : IsMinOn (0 : E → ℝ) Set.univ u₁ := fun _ _ ↦ le_rfl
  have hmin2 : IsMinOn (0 : E → ℝ) Set.univ u₂ := fun _ _ ↦ le_rfl
  refine ⟨0, 0, convexOn_const 0 convex_univ, fun u ↦ hasGateauxDerivAt_const (0 : ℝ) u, ?_,
    u₁, u₂, hne, hmin1, hmin2, rfl, rfl⟩
  intro hsc
  exact hne (hsc.eq_of_isMinOn hmin1 hmin2 (mem_univ u₁) (mem_univ u₂))

end Witnesses
