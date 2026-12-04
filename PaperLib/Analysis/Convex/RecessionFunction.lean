/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.AlgebraicInterior
public import PaperLib.Analysis.Convex.PerspectiveRecession
public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Recession Function Calculus, Coercive Minimizers, and Real-Valued Bridges

This module extends the canonical extended-real convex analysis carriers `ConvexAnalysis.effDom`,
`TauCeti.IsProper`, `LowerSemicontinuous`, `TauCeti.IsNormCoercive`, and `TauCeti.recessionFun`
with real-valued coercion bridges, sublevel compactness and global minimizer existence on proper
normed spaces, and calculus rules for recession functions:

1. **Real-valued coercion bridges**:
   - Epigraph convexity (`Convex.convex_setOf_coe_le_iff`, `Convex.convex_epigraph_coe`), lower
     semicontinuity (`Convex.lowerSemicontinuous_coe_iff`, `Convex.lowerSemicontinuous_coe`), and
     norm coercivity (`Convex.isNormCoercive_iff_norm_atTop`,
     `Convex.isNormCoercive_coe_iff_norm_atTop`,
     `Convex.isNormCoercive_coe_iff_tendsto_cocompact`,
     `Convex.isNormCoercive_coe_of_tendsto_cocompact`).

2. **Sublevel compactness and global minimizers on proper normed spaces**:
   - Compactness of sublevel sets
     (`Convex.isCompact_sublevel_of_lowerSemicontinuous_isNormCoercive`,
     `Convex.isCompact_sublevel_real_of_lowerSemicontinuous_isNormCoercive`) and existence plus
     compactness of the global minimizer set
     (`Convex.exists_isMinOn_of_lowerSemicontinuous_isNormCoercive`,
     `Convex.isCompact_setOf_isMinOn_of_lowerSemicontinuous_isNormCoercive`,
     `Convex.exists_isMinOn_real_of_lowerSemicontinuous_isNormCoercive`).

3. **Recession function calculus and ray formulas**:
   - Origin-anchored ray supremum and limit formulas for globally convex real functions
     (`Convex.recessionFun_coe_eq_iSup_Ioi`, `Convex.tendsto_recessionQuotient_coe_atTop`).
   - Nonnegativity under lower bounds (`Convex.recessionFun_nonneg_of_bddBelow`,
     `Convex.recessionFun_coe_nonneg_of_bddBelow`), positive scalar multiplication
     (`Convex.recessionFun_smul_fun_pos`, `Convex.recessionFun_coe_smul_pos`), finite additivity
     (`Convex.recessionFun_add`, `Convex.recessionFun_coe_add`,
     `Convex.recessionFun_coe_add_of_convexOn`), finite sums (`Convex.recessionFun_finset_sum`,
     `Convex.recessionFun_coe_finset_sum`, `Convex.recessionFun_coe_finset_sum_smul`), and
     composition with linear and continuous linear maps
     (`Convex.recessionFun_comp_linearMap`, `Convex.recessionFun_comp_continuousLinearMap`,
     `Convex.recessionFun_coe_comp_linearMap`).

4. **Non-degenerate sharpness witnesses**:
   - Squared Euclidean norm (`Convex.isNormCoercive_coe_norm_sq`,
     `Convex.witness_norm_sq_coercive_minimizer`) and the real exponential function
     (`Convex.recessionFun_coe_exp_of_nonpos`, `Convex.recessionFun_coe_exp_of_pos`,
     `Convex.witness_exp_recession_and_noncoercive`).
-/

open Bornology Filter Set Topology
open scoped BigOperators

namespace Convex

public section

/-! ### Real-valued coercion bridges -/

/-- The real epigraph of the `EReal`-coercion of `f : E → ℝ` is convex if and only if `f` is
convex on `Set.univ`. -/
theorem convex_setOf_coe_le_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ} :
    Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} ↔ ConvexOn ℝ Set.univ f := by
  have heq : {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} =
      {p : E × ℝ | p.1 ∈ Set.univ ∧ f p.1 ≤ p.2} := by
    ext p
    simp [EReal.coe_le_coe_iff]
  rw [heq, convexOn_iff_convex_epigraph]

/-- If `f : E → ℝ` is convex on `Set.univ`, then the epigraph of its `EReal`-coercion is
convex. -/
theorem convex_epigraph_coe {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} :=
  convex_setOf_coe_le_iff.mpr hf

/-- Lower semicontinuity of the `EReal`-coercion of `f : E → ℝ` is equivalent to lower
semicontinuity of `f`. -/
theorem lowerSemicontinuous_coe_iff {E : Type*} [TopologicalSpace E] {f : E → ℝ} :
    LowerSemicontinuous (fun x ↦ (f x : EReal)) ↔ LowerSemicontinuous f := by
  rw [lowerSemicontinuous_iff_isClosed_preimage, lowerSemicontinuous_iff_isClosed_preimage]
  have hpre (c : ℝ) :
      (fun x ↦ (f x : EReal)) ⁻¹' Set.Iic (c : EReal) = f ⁻¹' Set.Iic c := by
    ext x
    simp [EReal.coe_le_coe_iff]
  constructor
  · intro h c
    rw [← hpre c]
    exact h (c : EReal)
  · intro h a
    cases a using EReal.rec with
    | bot =>
      have hemp : (fun x ↦ (f x : EReal)) ⁻¹' Set.Iic ⊥ = ∅ := by ext x; simp
      rw [hemp]
      exact isClosed_empty
    | top =>
      have huniv : (fun x ↦ (f x : EReal)) ⁻¹' Set.Iic ⊤ = Set.univ := by ext x; simp
      rw [huniv]
      exact isClosed_univ
    | coe c =>
      rw [hpre c]
      exact h c

/-- The `EReal`-coercion of a lower semicontinuous real-valued function is lower
semicontinuous. -/
theorem lowerSemicontinuous_coe {E : Type*} [TopologicalSpace E] {f : E → ℝ}
    (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun x ↦ (f x : EReal)) :=
  lowerSemicontinuous_coe_iff.mpr hf

/-- On a normed space, norm coercivity of `φ : E → EReal` is equivalent to divergence to `+∞` as
`‖x‖ → ∞`. -/
theorem isNormCoercive_iff_norm_atTop {E : Type*} [NormedAddCommGroup E]
    {φ : E → EReal} :
    TauCeti.IsNormCoercive φ ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → (M : EReal) ≤ φ x := by
  rw [TauCeti.isNormCoercive_iff]
  constructor
  · intro h M
    obtain ⟨r, hr⟩ := (h M).subset_closedBall (0 : E)
    refine ⟨r + 1, fun x hx ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hxr : ‖x‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hr hlt.le
    linarith
  · intro h M
    obtain ⟨R, hR⟩ := h (M + 1)
    refine (Metric.isBounded_iff_subset_closedBall (0 : E)).mpr ⟨R, fun x hx ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hreal : M + 1 ≤ M := EReal.coe_le_coe_iff.mp ((hR x hgt.le).trans hx)
    linarith

/-- On a normed space, norm coercivity of the `EReal`-coercion of `f : E → ℝ` is equivalent to
`f(x) → +∞` as `‖x‖ → ∞`. -/
theorem isNormCoercive_coe_iff_norm_atTop {E : Type*} [NormedAddCommGroup E]
    {f : E → ℝ} :
    TauCeti.IsNormCoercive (fun x ↦ (f x : EReal)) ↔
      ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ f x := by
  simp only [isNormCoercive_iff_norm_atTop, EReal.coe_le_coe_iff]

/-- On a proper normed space, norm coercivity of the `EReal`-coercion of `f : E → ℝ` is
equivalent to `Tendsto f (cocompact E) atTop`. -/
theorem isNormCoercive_coe_iff_tendsto_cocompact {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {f : E → ℝ} :
    TauCeti.IsNormCoercive (fun x ↦ (f x : EReal)) ↔
      Filter.Tendsto f (Filter.cocompact E) Filter.atTop := by
  rw [TauCeti.isNormCoercive_iff_tendsto_cobounded, Metric.cobounded_eq_cocompact,
    Filter.tendsto_atTop]
  constructor
  · intro h M
    filter_upwards [h (Ioi_mem_nhds (EReal.coe_lt_top M))] with x hx
    exact EReal.coe_le_coe_iff.mp (le_of_lt hx)
  · intro h
    rw [tendsto_def]
    intro s hs
    obtain ⟨M, hM⟩ := EReal.mem_nhds_top_iff.mp hs
    filter_upwards [h (M + 1)] with x hx
    apply hM
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) (EReal.coe_le_coe_iff.mpr hx)

/-- On a proper normed space, `Tendsto f (cocompact E) atTop` implies norm coercivity of the
`EReal`-coercion of `f`. -/
theorem isNormCoercive_coe_of_tendsto_cocompact {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → ℝ} (hf : Filter.Tendsto f (Filter.cocompact E) Filter.atTop) :
    TauCeti.IsNormCoercive (fun x ↦ (f x : EReal)) :=
  isNormCoercive_coe_iff_tendsto_cocompact.mpr hf

/-! ### Sublevel compactness and global minimizers on proper normed spaces -/

/-- Every real sublevel set `{x : E | φ x ≤ (α : EReal)}` of a lower semicontinuous,
norm-coercive functional on a proper normed space is compact. -/
theorem isCompact_sublevel_of_lowerSemicontinuous_isNormCoercive {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] {φ : E → EReal}
    (hlsc : LowerSemicontinuous φ) (hcoerc : TauCeti.IsNormCoercive φ) (α : ℝ) :
    IsCompact {x : E | φ x ≤ (α : EReal)} := by
  have hclosed : IsClosed {x : E | φ x ≤ (α : EReal)} :=
    lowerSemicontinuous_iff_isClosed_preimage.mp hlsc (α : EReal)
  exact Metric.isCompact_of_isClosed_isBounded hclosed (TauCeti.isNormCoercive_iff.mp hcoerc α)

/-- Every sublevel set `{x : E | f x ≤ α}` of a lower semicontinuous real-valued function whose
`EReal`-coercion is norm-coercive on a proper normed space is compact. -/
theorem isCompact_sublevel_real_of_lowerSemicontinuous_isNormCoercive {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] {f : E → ℝ}
    (hlsc : LowerSemicontinuous f) (hcoerc : TauCeti.IsNormCoercive (fun x ↦ (f x : EReal)))
    (α : ℝ) :
    IsCompact {x : E | f x ≤ α} := by
  have heq : {x : E | f x ≤ α} = {x : E | (f x : EReal) ≤ (α : EReal)} := by
    ext x
    simp [EReal.coe_le_coe_iff]
  rw [heq]
  exact isCompact_sublevel_of_lowerSemicontinuous_isNormCoercive
    (lowerSemicontinuous_coe hlsc) hcoerc α

/-- A proper, lower semicontinuous, norm-coercive functional on a proper normed space attains its
global minimum on `Set.univ`. -/
theorem exists_isMinOn_of_lowerSemicontinuous_isNormCoercive {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] {φ : E → EReal}
    (hprop : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hcoerc : TauCeti.IsNormCoercive φ) :
    ∃ x₀ : E, IsMinOn φ Set.univ x₀ := by
  obtain ⟨x₁, r, hr⟩ := hprop.exists_eq_coe
  let S : Set E := {x : E | φ x ≤ (r : EReal)}
  have hS_ne : S.Nonempty := ⟨x₁, by simp [S, hr]⟩
  have hS_cpt : IsCompact S :=
    isCompact_sublevel_of_lowerSemicontinuous_isNormCoercive hlsc hcoerc r
  obtain ⟨x₀, hx₀S, hx₀_min⟩ := (hlsc.lowerSemicontinuousOn S).exists_isMinOn hS_ne hS_cpt
  refine ⟨x₀, fun y _ ↦ ?_⟩
  by_cases hy : φ y ≤ (r : EReal)
  · exact hx₀_min hy
  · exact le_trans hx₀S (le_of_not_ge hy)

/-- For a proper, lower semicontinuous, norm-coercive functional on a proper normed space, the
set of global minimizers is nonempty and compact. -/
theorem isCompact_setOf_isMinOn_of_lowerSemicontinuous_isNormCoercive {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] {φ : E → EReal}
    (hprop : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hcoerc : TauCeti.IsNormCoercive φ) :
    {x : E | IsMinOn φ Set.univ x}.Nonempty ∧ IsCompact {x : E | IsMinOn φ Set.univ x} := by
  obtain ⟨x₀, hx₀⟩ := exists_isMinOn_of_lowerSemicontinuous_isNormCoercive hprop hlsc hcoerc
  obtain ⟨x₁, r, hr⟩ := hprop.exists_eq_coe
  have hx₀_top : φ x₀ ≠ ⊤ := by
    have hle : φ x₀ ≤ (r : EReal) := hr ▸ hx₀ (Set.mem_univ x₁)
    exact ne_top_of_le_ne_top (EReal.coe_ne_top r) hle
  have hx₀_bot : φ x₀ ≠ ⊥ := hprop.ne_bot x₀
  have hM_eq :
      {x : E | IsMinOn φ Set.univ x} = {x : E | φ x ≤ (((φ x₀).toReal : ℝ) : EReal)} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [EReal.coe_toReal hx₀_top hx₀_bot]
    exact ⟨fun hx ↦ hx (Set.mem_univ x₀), fun hx y _ ↦ le_trans hx (hx₀ (Set.mem_univ y))⟩
  refine ⟨⟨x₀, hx₀⟩, ?_⟩
  rw [hM_eq]
  exact isCompact_sublevel_of_lowerSemicontinuous_isNormCoercive hlsc hcoerc (φ x₀).toReal

/-- A lower semicontinuous real-valued function on a nonempty proper normed space whose
`EReal`-coercion is norm-coercive attains its global minimum on `Set.univ` and has a nonempty
compact set of global minimizers. -/
theorem exists_isMinOn_real_of_lowerSemicontinuous_isNormCoercive {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [Nonempty E] {f : E → ℝ}
    (hlsc : LowerSemicontinuous f) (hcoerc : TauCeti.IsNormCoercive (fun x ↦ (f x : EReal))) :
    (∃ x₀ : E, IsMinOn f Set.univ x₀) ∧
      {x : E | IsMinOn f Set.univ x}.Nonempty ∧
      IsCompact {x : E | IsMinOn f Set.univ x} := by
  have hprop : TauCeti.IsProper (fun x ↦ (f x : EReal)) := TauCeti.isProper_coe f
  have hlsc' : LowerSemicontinuous (fun x ↦ (f x : EReal)) := lowerSemicontinuous_coe hlsc
  have hmin := exists_isMinOn_of_lowerSemicontinuous_isNormCoercive hprop hlsc' hcoerc
  obtain ⟨hne, hcpt⟩ :=
    isCompact_setOf_isMinOn_of_lowerSemicontinuous_isNormCoercive hprop hlsc' hcoerc
  have hmin_iff : ∀ x : E, IsMinOn (fun z ↦ (f z : EReal)) Set.univ x ↔ IsMinOn f Set.univ x := by
    intro x
    simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
      EReal.coe_le_coe_iff]
  have hset_eq :
      {x : E | IsMinOn f Set.univ x} = {x : E | IsMinOn (fun z ↦ (f z : EReal)) Set.univ x} := by
    ext x
    exact (hmin_iff x).symm
  obtain ⟨x₀, hx₀⟩ := hmin
  refine ⟨⟨x₀, (hmin_iff x₀).mp hx₀⟩, ?_, ?_⟩
  · rw [hset_eq]
    exact hne
  · rw [hset_eq]
    exact hcpt

/-! ### Calculus of `TauCeti.recessionFun` and real-valued ray formulas -/

private lemma diffQuot_real_mono_of_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (d : E) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (f (s • d) - f 0) / s ≤ (f (t • d) - f 0) / t := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hb : 0 ≤ s / t := div_nonneg hs.le ht.le
  have ha : 0 ≤ 1 - s / t := sub_nonneg.mpr ((div_le_one ht).mpr hst)
  have hab : (1 - s / t) + s / t = 1 := sub_add_cancel 1 (s / t)
  have hcomb : (1 - s / t) • (0 : E) + (s / t) • (t • d) = s • d := by
    rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ s ht.ne']
  have hconv := hf.2 (Set.mem_univ (0 : E)) (Set.mem_univ (t • d)) ha hb hab
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
  have hsub : f (s • d) - f 0 ≤ (s / t) * (f (t • d) - f 0) := by linarith
  rw [div_le_iff₀ hs]
  have hrhs : (f (t • d) - f 0) / t * s = (s / t) * (f (t • d) - f 0) := by ring
  linarith

private lemma line_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x : E) :
    ConvexOn ℝ Set.univ (fun s : ℝ ↦ f (s • x)) := by
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hcomb : (a • s + b • t) • x = a • (s • x) + b • (t • x) := by
    rw [smul_eq_mul, smul_eq_mul, add_smul, mul_smul, mul_smul]
  rw [hcomb]
  exact hf.2 (Set.mem_univ (s • x)) (Set.mem_univ (t • x)) ha hb hab

/-- For a globally convex real-valued function `f : E → ℝ` on a real vector space, the recession
function of `x ↦ (f x : EReal)` equals the supremum of difference quotients anchored at `0`. -/
theorem recessionFun_coe_eq_iSup_Ioi {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (d : E) :
    TauCeti.recessionFun (fun x ↦ (f x : EReal)) d =
      ⨆ t : Set.Ioi (0 : ℝ), (((f (t.1 • d) - f 0) / t.1 : ℝ) : EReal) := by
  apply le_antisymm
  · rw [TauCeti.recessionFun_le_iff]
    intro x _ _ t ht
    rw [EReal.toReal_coe, ← EReal.coe_sub, ← EReal.coe_mul, inv_mul_eq_div]
    set S : EReal := ⨆ s : Set.Ioi (0 : ℝ), (((f (s.1 • d) - f 0) / s.1 : ℝ) : EReal)
    cases hS : S using EReal.rec with
    | top => exact le_top
    | bot =>
      have h1 : (((f ((1 : ℝ) • d) - f 0) / 1 : ℝ) : EReal) ≤ S :=
        le_iSup (fun s : Set.Ioi (0 : ℝ) ↦ (((f (s.1 • d) - f 0) / s.1 : ℝ) : EReal))
          ⟨1, zero_lt_one⟩
      rw [hS] at h1
      exact absurd h1 (not_le_of_gt (EReal.bot_lt_coe _))
    | coe R =>
      rw [EReal.coe_le_coe_iff]
      have hline_cont : Continuous (fun s : ℝ ↦ f (s • x)) :=
        continuousOn_univ.mp ((line_convexOn hf x).continuousOn isOpen_univ)
      have htheta_tendsto : Filter.Tendsto
          (fun θ : ℝ ↦ ((1 - θ) * f ((1 - θ)⁻¹ • x) - f x + θ * f 0) / t + R)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds R) := by
        have hc1 : Continuous (fun θ : ℝ ↦ (1 : ℝ) - θ) := continuous_const.sub continuous_id
        have hsub : Filter.Tendsto (fun θ : ℝ ↦ 1 - θ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 0)) :=
          hc1.continuousWithinAt
        rw [sub_zero] at hsub
        have hinv : Filter.Tendsto (fun θ : ℝ ↦ (1 - θ)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
          simpa using hsub.inv₀ one_ne_zero
        have hf_lim : Filter.Tendsto (fun θ : ℝ ↦ f ((1 - θ)⁻¹ • x))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (f x)) := by
          have hcomp := (hline_cont.tendsto 1).comp hinv
          simpa [Function.comp_def, one_smul] using hcomp
        have hc2 : Continuous (fun θ : ℝ ↦ θ * f 0) := continuous_id.mul continuous_const
        have h2 : Filter.Tendsto (fun θ : ℝ ↦ θ * f 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * f 0))
          :=
          hc2.continuousWithinAt
        rw [zero_mul] at h2
        have hnum : Filter.Tendsto
            (fun θ : ℝ ↦ (1 - θ) * f ((1 - θ)⁻¹ • x) - f x + θ * f 0)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 * f x - f x + 0)) :=
          ((hsub.mul hf_lim).sub tendsto_const_nhds).add h2
        rw [one_mul, sub_self, zero_add] at hnum
        simpa using (hnum.div_const t).add_const R
      refine ge_of_tendsto htheta_tendsto ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
        with θ hθ_pos hθ_lt
      have h1θ : 0 < 1 - θ := sub_pos.mpr hθ_lt
      have hab : (1 - θ) + θ = 1 := sub_add_cancel 1 θ
      have hcomb : (1 - θ) • ((1 - θ)⁻¹ • x) + θ • ((t / θ) • d) = x + t • d := by
        rw [smul_smul, mul_inv_cancel₀ h1θ.ne', one_smul, smul_smul,
          mul_div_cancel₀ t hθ_pos.ne']
      have hconv := hf.2 (Set.mem_univ ((1 - θ)⁻¹ • x)) (Set.mem_univ ((t / θ) • d))
        h1θ.le hθ_pos.le hab
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
      have hs_pos : 0 < t / θ := div_pos ht hθ_pos
      have hR_bound : (f ((t / θ) • d) - f 0) / (t / θ) ≤ R := by
        have hle : (((f ((t / θ) • d) - f 0) / (t / θ) : ℝ) : EReal) ≤ (R : EReal) := by
          rw [← hS]
          exact le_iSup (fun s : Set.Ioi (0 : ℝ) ↦ (((f (s.1 • d) - f 0) / s.1 : ℝ) : EReal))
            ⟨t / θ, hs_pos⟩
        exact EReal.coe_le_coe_iff.mp hle
      have hθ_mul : θ * (f ((t / θ) • d) - f 0) ≤ t * R := by
        have h1 : (f ((t / θ) • d) - f 0) ≤ R * (t / θ) := (div_le_iff₀ hs_pos).mp hR_bound
        have h2 := mul_le_mul_of_nonneg_left h1 hθ_pos.le
        have h3 : θ * (R * (t / θ)) = t * R := by
          rw [← mul_assoc, mul_comm θ R, mul_assoc, mul_div_cancel₀ t hθ_pos.ne', mul_comm]
        linarith
      have hnum_le :
          f (x + t • d) - f x ≤ (1 - θ) * f ((1 - θ)⁻¹ • x) - f x + θ * f 0 + t * R := by
        linarith
      calc (f (x + t • d) - f x) / t
          ≤ ((1 - θ) * f ((1 - θ)⁻¹ • x) - f x + θ * f 0 + t * R) / t :=
            div_le_div_of_nonneg_right hnum_le ht.le
        _ = ((1 - θ) * f ((1 - θ)⁻¹ • x) - f x + θ * f 0) / t + R := by
            rw [add_div, mul_div_cancel_left₀ R ht.ne']
  · refine iSup_le fun ⟨t, ht⟩ ↦ ?_
    have hmem := TauCeti.mul_sub_toReal_le_recessionFun (f := fun x ↦ (f x : EReal))
      (x := 0) (d := d) (EReal.coe_ne_top _) (EReal.coe_ne_bot _) ht
    simpa [EReal.toReal_coe, ← EReal.coe_sub, ← EReal.coe_mul, inv_mul_eq_div] using hmem

/-- For a globally convex real-valued function `f : E → ℝ`, the origin-anchored difference
quotients converge in `EReal` as `t → +∞` to `TauCeti.recessionFun (fun x ↦ (f x : EReal)) d`. -/
theorem tendsto_recessionQuotient_coe_atTop {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (d : E) :
    Filter.Tendsto (fun t : ℝ ↦ (((f (t • d) - f 0) / t : ℝ) : EReal))
      Filter.atTop (nhds (TauCeti.recessionFun (fun x ↦ (f x : EReal)) d)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [recessionFun_coe_eq_iSup_Ioi hf d, lt_iSup_iff] at ha
    obtain ⟨⟨s, hs⟩, hsa⟩ := ha
    filter_upwards [Filter.eventually_ge_atTop s] with t hst
    exact lt_of_lt_of_le hsa
      (EReal.coe_le_coe_iff.mpr (diffQuot_real_mono_of_convexOn hf d hs hst))
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hle : (((f (t • d) - f 0) / t : ℝ) : EReal) ≤
        TauCeti.recessionFun (fun x ↦ (f x : EReal)) d := by
      rw [recessionFun_coe_eq_iSup_Ioi hf d]
      exact le_iSup (fun s : Set.Ioi (0 : ℝ) ↦ (((f (s.1 • d) - f 0) / s.1 : ℝ) : EReal))
        ⟨t, ht⟩
    exact lt_of_le_of_lt hle hb

/-- If a proper functional `φ : E → EReal` is bounded below by a real constant `m`, then its
recession function is everywhere nonnegative. -/
theorem recessionFun_nonneg_of_bddBelow {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {φ : E → EReal} (hprop : TauCeti.IsProper φ) {m : ℝ} (hm : ∀ x : E, (m : EReal) ≤ φ x)
    (d : E) :
    0 ≤ TauCeti.recessionFun φ d := by
  obtain ⟨x₀, r₀, hr₀⟩ := hprop.exists_eq_coe
  have hx₀_top : φ x₀ ≠ ⊤ := by simp [hr₀]
  have hx₀_bot : φ x₀ ≠ ⊥ := hprop.ne_bot x₀
  cases hval : TauCeti.recessionFun φ d using EReal.rec with
  | bot => exact absurd hval (hprop.recessionFun_ne_bot d)
  | top => exact le_top
  | coe r =>
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    by_contra hr
    push Not at hr
    have hpos : 0 < -r := neg_pos.mpr hr
    let t : ℝ := max 1 ((r₀ - m) / (-r) + 1)
    have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hle : ((t⁻¹ : ℝ) : EReal) * (φ (x₀ + t • d) - (φ x₀).toReal) ≤ (r : EReal) := by
      rw [← hval]
      exact TauCeti.mul_sub_toReal_le_recessionFun hx₀_top hx₀_bot ht
    have hsub_ge : ((m - r₀ : ℝ) : EReal) ≤ φ (x₀ + t • d) - (φ x₀).toReal := by
      rw [hr₀, EReal.toReal_coe, EReal.coe_sub]
      exact EReal.sub_le_sub (hm (x₀ + t • d)) le_rfl
    have hmul_ge : ((t⁻¹ * (m - r₀) : ℝ) : EReal) ≤
        ((t⁻¹ : ℝ) : EReal) * (φ (x₀ + t • d) - (φ x₀).toReal) := by
      rw [EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left hsub_ge (EReal.coe_nonneg.mpr (inv_pos.mpr ht).le)
    have h1 : t⁻¹ * (m - r₀) ≤ r := EReal.coe_le_coe_iff.mp (hmul_ge.trans hle)
    have h2 : m - r₀ ≤ r * t := by
      have hmul := mul_le_mul_of_nonneg_left h1 ht.le
      rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, mul_comm] at hmul
    have h3 : (r₀ - m) / (-r) + 1 ≤ t := le_max_right _ _
    have h4 : r₀ - m + (-r) ≤ (-r) * t := by
      have := mul_le_mul_of_nonneg_left h3 hpos.le
      rw [mul_add, mul_div_cancel₀ _ hpos.ne', mul_one] at this
      exact this
    linarith

/-- If a real-valued function `f : E → ℝ` is bounded below, then the recession function of its
`EReal`-coercion is everywhere nonnegative. -/
theorem recessionFun_coe_nonneg_of_bddBelow {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ} (hbd : BddBelow (Set.range f)) (d : E) :
    0 ≤ TauCeti.recessionFun (fun x ↦ (f x : EReal)) d := by
  have : Nonempty E := ⟨d⟩
  obtain ⟨m, hm⟩ := hbd
  exact recessionFun_nonneg_of_bddBelow (TauCeti.isProper_coe f)
    (fun x ↦ EReal.coe_le_coe_iff.mpr (hm ⟨x, rfl⟩)) d

private lemma ereal_coe_mul_sub_coe {c r : ℝ} (hc : 0 < c) (y : EReal) :
    (c : EReal) * (y - (r : EReal)) = (c : EReal) * y - ((c * r : ℝ) : EReal) := by
  have hcpos : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc
  cases y using EReal.rec with
  | bot => rw [EReal.bot_sub, EReal.mul_bot_of_pos hcpos, EReal.bot_sub]
  | top => rw [EReal.top_sub_coe, EReal.mul_top_of_pos hcpos, EReal.top_sub_coe]
  | coe s =>
    rw [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_sub]
    congr 1
    ring

private lemma ereal_coe_mul_assoc_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : EReal) :
    (a : EReal) * ((b : EReal) * z) = ((a * b : ℝ) : EReal) * z := by
  have hapos : (0 : EReal) < (a : EReal) := EReal.coe_pos.mpr ha
  have hbpos : (0 : EReal) < (b : EReal) := EReal.coe_pos.mpr hb
  have habpos : (0 : EReal) < ((a * b : ℝ) : EReal) := EReal.coe_pos.mpr (mul_pos ha hb)
  cases z using EReal.rec with
  | bot => rw [EReal.mul_bot_of_pos hbpos, EReal.mul_bot_of_pos hapos, EReal.mul_bot_of_pos habpos]
  | top => rw [EReal.mul_top_of_pos hbpos, EReal.mul_top_of_pos hapos, EReal.mul_top_of_pos habpos]
  | coe r => simp [← EReal.coe_mul, mul_assoc]

/-- Positive scalar multiplication of `φ : E → EReal` scales `TauCeti.recessionFun φ` by the
same positive factor. -/
theorem recessionFun_smul_fun_pos {E : Type*} [AddCommMonoid E] [Module ℝ E] (φ : E → EReal)
    {c : ℝ} (hc : 0 < c) (d : E) :
    TauCeti.recessionFun (fun x ↦ (c : EReal) * φ x) d =
      (c : EReal) * TauCeti.recessionFun φ d := by
  have hcpos : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc
  have hcinv_pos : 0 < c⁻¹ := inv_pos.mpr hc
  apply le_antisymm
  · rw [TauCeti.recessionFun_le_iff]
    intro x hx_top hx_bot t ht
    have hx'_top : φ x ≠ ⊤ := fun h ↦ hx_top (by rw [h, EReal.mul_top_of_pos hcpos])
    have hx'_bot : φ x ≠ ⊥ := fun h ↦ hx_bot (by rw [h, EReal.mul_bot_of_pos hcpos])
    have hfin : φ x = ((φ x).toReal : EReal) := (EReal.coe_toReal hx'_top hx'_bot).symm
    have htoReal : ((c : EReal) * φ x).toReal = c * (φ x).toReal := by
      conv_lhs => rw [hfin, ← EReal.coe_mul, EReal.toReal_coe]
    have hmul := mul_le_mul_of_nonneg_left
      (TauCeti.mul_sub_toReal_le_recessionFun (d := d) hx'_top hx'_bot ht)
      (EReal.coe_nonneg.mpr hc.le)
    rw [← mul_assoc, ← EReal.coe_mul, mul_comm c t⁻¹, EReal.coe_mul, mul_assoc,
      ereal_coe_mul_sub_coe hc, ← htoReal] at hmul
    exact hmul
  · have hinv : TauCeti.recessionFun φ d ≤
        ((c⁻¹ : ℝ) : EReal) * TauCeti.recessionFun (fun x ↦ (c : EReal) * φ x) d := by
      rw [TauCeti.recessionFun_le_iff]
      intro x hx_top hx_bot t ht
      have hfin : φ x = ((φ x).toReal : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
      have hx'_top : (c : EReal) * φ x ≠ ⊤ := by
        rw [hfin, ← EReal.coe_mul]; exact EReal.coe_ne_top _
      have hx'_bot : (c : EReal) * φ x ≠ ⊥ := by
        rw [hfin, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
      have htoReal : ((c : EReal) * φ x).toReal = c * (φ x).toReal := by
        conv_lhs => rw [hfin, ← EReal.coe_mul, EReal.toReal_coe]
      have hmul := mul_le_mul_of_nonneg_left
        (TauCeti.mul_sub_toReal_le_recessionFun
          (f := fun y ↦ (c : EReal) * φ y) (d := d) hx'_top hx'_bot ht)
        (EReal.coe_nonneg.mpr hcinv_pos.le)
      rw [← mul_assoc, ← EReal.coe_mul, mul_comm c⁻¹ t⁻¹, EReal.coe_mul, mul_assoc, htoReal,
        ereal_coe_mul_sub_coe hcinv_pos, ereal_coe_mul_assoc_of_pos hcinv_pos hc,
        inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul, ← mul_assoc,
        inv_mul_cancel₀ hc.ne', one_mul] at hmul
      exact hmul
    have hmul := mul_le_mul_of_nonneg_left hinv (EReal.coe_nonneg.mpr hc.le)
    rwa [ereal_coe_mul_assoc_of_pos hc hcinv_pos, mul_inv_cancel₀ hc.ne', EReal.coe_one,
      one_mul] at hmul

/-- Positive scalar multiplication of a real-valued function scales the recession function of its
`EReal`-coercion by the same positive factor. -/
theorem recessionFun_coe_smul_pos {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : E → ℝ)
    {c : ℝ} (hc : 0 < c) (d : E) :
    TauCeti.recessionFun (fun x ↦ ((c * f x : ℝ) : EReal)) d =
      (c : EReal) * TauCeti.recessionFun (fun x ↦ (f x : EReal)) d := by
  simp only [EReal.coe_mul]
  exact recessionFun_smul_fun_pos (fun x ↦ (f x : EReal)) hc d

private lemma ereal_add_ne_top {x y : EReal} (hx : x ≠ ⊤) (hy : y ≠ ⊤) : x + y ≠ ⊤ := by
  cases x using EReal.rec <;> cases y using EReal.rec <;> simp_all [← EReal.coe_add]

private lemma isProper_add_of_mem_inter {E : Type*} {φ ψ : E → EReal}
    (hφ : TauCeti.IsProper φ) (hψ : TauCeti.IsProper ψ) {x₀ : E}
    (hx₀ : x₀ ∈ ConvexAnalysis.effDom φ ∩ ConvexAnalysis.effDom ψ) :
    TauCeti.IsProper (fun x ↦ φ x + ψ x) := by
  rcases hx₀ with ⟨hx₀φ, hx₀ψ⟩
  rw [ConvexAnalysis.mem_effDom_iff] at hx₀φ hx₀ψ
  rw [TauCeti.isProper_iff]
  exact ⟨fun x ↦ EReal.add_ne_bot_iff.mpr ⟨hφ.ne_bot x, hψ.ne_bot x⟩, x₀,
    ereal_add_ne_top hx₀φ hx₀ψ⟩

private lemma convex_epigraph_add {E : Type*} [AddCommMonoid E] [Module ℝ E] {φ ψ : E → EReal}
    (hφ_bot : ∀ x, φ x ≠ ⊥) (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hψ_conv : Convex ℝ {p : E × ℝ | ψ p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : E × ℝ | φ p.1 + ψ p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hp hq ⊢
  have hfp_top : φ p.1 ≠ ⊤ := fun htop ↦
    EReal.coe_ne_top p.2 (top_le_iff.mp (by rwa [htop, EReal.top_add_of_ne_bot (hψ_bot p.1)] at hp))
  have hgp_top : ψ p.1 ≠ ⊤ := fun htop ↦
    EReal.coe_ne_top p.2 (top_le_iff.mp (by rwa [htop, EReal.add_top_of_ne_bot (hφ_bot p.1)] at hp))
  have hfq_top : φ q.1 ≠ ⊤ := fun htop ↦
    EReal.coe_ne_top q.2 (top_le_iff.mp (by rwa [htop, EReal.top_add_of_ne_bot (hψ_bot q.1)] at hq))
  have hgq_top : ψ q.1 ≠ ⊤ := fun htop ↦
    EReal.coe_ne_top q.2 (top_le_iff.mp (by rwa [htop, EReal.add_top_of_ne_bot (hφ_bot q.1)] at hq))
  have hfp_mem : (p.1, (φ p.1).toReal) ∈ {r : E × ℝ | φ r.1 ≤ (r.2 : EReal)} := by
    simp [EReal.le_coe_toReal hfp_top]
  have hfq_mem : (q.1, (φ q.1).toReal) ∈ {r : E × ℝ | φ r.1 ≤ (r.2 : EReal)} := by
    simp [EReal.le_coe_toReal hfq_top]
  have hgp_mem : (p.1, (ψ p.1).toReal) ∈ {r : E × ℝ | ψ r.1 ≤ (r.2 : EReal)} := by
    simp [EReal.le_coe_toReal hgp_top]
  have hgq_mem : (q.1, (ψ q.1).toReal) ∈ {r : E × ℝ | ψ r.1 ≤ (r.2 : EReal)} := by
    simp [EReal.le_coe_toReal hgq_top]
  have hf_comb := hφ_conv hfp_mem hfq_mem ha hb hab
  have hg_comb := hψ_conv hgp_mem hgq_mem ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hf_comb hg_comb
  have hp_real : (φ p.1).toReal + (ψ p.1).toReal ≤ p.2 := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hfp_top (hφ_bot p.1),
      EReal.coe_toReal hgp_top (hψ_bot p.1)]
    exact hp
  have hq_real : (φ q.1).toReal + (ψ q.1).toReal ≤ q.2 := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hfq_top (hφ_bot q.1),
      EReal.coe_toReal hgq_top (hψ_bot q.1)]
    exact hq
  calc
    φ (a • p.1 + b • q.1) + ψ (a • p.1 + b • q.1)
        ≤ ((a * (φ p.1).toReal + b * (φ q.1).toReal : ℝ) : EReal) +
            ((a * (ψ p.1).toReal + b * (ψ q.1).toReal : ℝ) : EReal) :=
          add_le_add hf_comb hg_comb
    _ = (((a * (φ p.1).toReal + b * (φ q.1).toReal) +
          (a * (ψ p.1).toReal + b * (ψ q.1).toReal) : ℝ) : EReal) := by
          rw [← EReal.coe_add]
    _ ≤ ((a * p.2 + b * q.2 : ℝ) : EReal) := by
          rw [EReal.coe_le_coe_iff]
          nlinarith

private lemma lowerSemicontinuous_add_ereal {E : Type*} [TopologicalSpace E] {φ ψ : E → EReal}
    (hφ_bot : ∀ x, φ x ≠ ⊥) (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (hφ_lsc : LowerSemicontinuous φ) (hψ_lsc : LowerSemicontinuous ψ) :
    LowerSemicontinuous (fun x ↦ φ x + ψ x) :=
  hφ_lsc.add' hψ_lsc fun x ↦ EReal.continuousAt_add (Or.inr (hψ_bot x)) (Or.inl (hφ_bot x))

private lemma rayQuotient_add_eq {t : ℝ} (ht : 0 < t) {y₁ y₂ : EReal}
    (hy₁ : y₁ ≠ ⊥) (hy₂ : y₂ ≠ ⊥) (r₁ r₂ : ℝ) :
    ((t⁻¹ : ℝ) : EReal) * ((y₁ + y₂) - ((r₁ + r₂ : ℝ) : EReal)) =
      ((t⁻¹ : ℝ) : EReal) * (y₁ - (r₁ : EReal)) + ((t⁻¹ : ℝ) : EReal) * (y₂ - (r₂ : EReal)) := by
  have htpos : (0 : EReal) < ((t⁻¹ : ℝ) : EReal) := EReal.coe_pos.mpr (inv_pos.mpr ht)
  cases y₁ using EReal.rec with
  | bot => exact absurd rfl hy₁
  | top =>
    rw [EReal.top_add_of_ne_bot hy₂, EReal.top_sub_coe, EReal.mul_top_of_pos htpos,
      EReal.top_sub_coe, EReal.mul_top_of_pos htpos]
    have hne : ((t⁻¹ : ℝ) : EReal) * (y₂ - (r₂ : EReal)) ≠ ⊥ := by
      cases y₂ using EReal.rec with
      | bot => exact absurd rfl hy₂
      | top => rw [EReal.top_sub_coe, EReal.mul_top_of_pos htpos]; exact top_ne_bot
      | coe s₂ => rw [← EReal.coe_sub, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
    rw [EReal.top_add_of_ne_bot hne]
  | coe s₁ =>
    cases y₂ using EReal.rec with
    | bot => exact absurd rfl hy₂
    | top =>
      rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot s₁), EReal.top_sub_coe,
        EReal.mul_top_of_pos htpos, EReal.top_sub_coe, EReal.mul_top_of_pos htpos,
        ← EReal.coe_sub, ← EReal.coe_mul, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    | coe s₂ =>
      rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_mul,
        ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add]
      congr 1
      ring

/-- Additivity of `TauCeti.recessionFun` for two proper, lower semicontinuous, convex-epigraph
extended-real functions sharing a common finite domain point `x₀`. -/
theorem recessionFun_add {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {φ ψ : E → EReal}
    (hφ_prop : TauCeti.IsProper φ) (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous φ)
    (hψ_prop : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {p : E × ℝ | ψ p.1 ≤ (p.2 : EReal)})
    (hψ_lsc : LowerSemicontinuous ψ)
    {x₀ : E} (hx₀ : x₀ ∈ ConvexAnalysis.effDom φ ∩ ConvexAnalysis.effDom ψ) (d : E) :
    TauCeti.recessionFun (fun x ↦ φ x + ψ x) d =
      TauCeti.recessionFun φ d + TauCeti.recessionFun ψ d := by
  have hx₀_top : φ x₀ ≠ ⊤ ∧ ψ x₀ ≠ ⊤ := by
    simpa [ConvexAnalysis.mem_effDom_iff] using hx₀
  have hsum_prop : TauCeti.IsProper (fun x ↦ φ x + ψ x) :=
    isProper_add_of_mem_inter hφ_prop hψ_prop hx₀
  have hsum_conv : Convex ℝ {p : E × ℝ | φ p.1 + ψ p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_add hφ_prop.ne_bot hψ_prop.ne_bot hφ_conv hψ_conv
  have hsum_lsc : LowerSemicontinuous (fun x ↦ φ x + ψ x) :=
    lowerSemicontinuous_add_ereal hφ_prop.ne_bot hψ_prop.ne_bot hφ_lsc hψ_lsc
  have hx₀_sum : φ x₀ + ψ x₀ ≠ ⊤ := ereal_add_ne_top hx₀_top.1 hx₀_top.2
  have htφ :=
    TauCeti.tendsto_recessionQuotient_atTop_recessionFun hφ_prop hφ_conv hφ_lsc hx₀_top.1 d
  have htψ :=
    TauCeti.tendsto_recessionQuotient_atTop_recessionFun hψ_prop hψ_conv hψ_lsc hx₀_top.2 d
  have htsum :=
    TauCeti.tendsto_recessionQuotient_atTop_recessionFun hsum_prop hsum_conv hsum_lsc hx₀_sum d
  have hcont : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
      (TauCeti.recessionFun φ d, TauCeti.recessionFun ψ d) :=
    EReal.continuousAt_add (Or.inr (hψ_prop.recessionFun_ne_bot d))
      (Or.inl (hφ_prop.recessionFun_ne_bot d))
  have hlim_rhs : Filter.Tendsto
      (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (φ (x₀ + t • d) - (φ x₀).toReal) +
        ((t⁻¹ : ℝ) : EReal) * (ψ (x₀ + t • d) - (ψ x₀).toReal))
      Filter.atTop (nhds (TauCeti.recessionFun φ d + TauCeti.recessionFun ψ d)) :=
    hcont.tendsto.comp (htφ.prodMk_nhds htψ)
  have htoReal_sum : (φ x₀ + ψ x₀).toReal = (φ x₀).toReal + (ψ x₀).toReal := by
    have h1 : φ x₀ = ((φ x₀).toReal : EReal) :=
      (EReal.coe_toReal hx₀_top.1 (hφ_prop.ne_bot x₀)).symm
    have h2 : ψ x₀ = ((ψ x₀).toReal : EReal) :=
      (EReal.coe_toReal hx₀_top.2 (hψ_prop.ne_bot x₀)).symm
    conv_lhs => rw [h1, h2, ← EReal.coe_add, EReal.toReal_coe]
  have hcongr : Filter.Tendsto
      (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (φ (x₀ + t • d) - (φ x₀).toReal) +
        ((t⁻¹ : ℝ) : EReal) * (ψ (x₀ + t • d) - (ψ x₀).toReal))
      Filter.atTop (nhds (TauCeti.recessionFun (fun x ↦ φ x + ψ x) d)) := by
    refine htsum.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    rw [htoReal_sum, rayQuotient_add_eq ht (hφ_prop.ne_bot _) (hψ_prop.ne_bot _)]
  exact tendsto_nhds_unique hcongr hlim_rhs

/-- Additivity of the recession function for two globally convex real-valued functions on any
real vector space. -/
theorem recessionFun_coe_add_of_convexOn {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) (d : E) :
    TauCeti.recessionFun (fun x ↦ ((f x + g x : ℝ) : EReal)) d =
      TauCeti.recessionFun (fun x ↦ (f x : EReal)) d +
        TauCeti.recessionFun (fun x ↦ (g x : EReal)) d := by
  have : Nonempty E := ⟨d⟩
  have hfg : ConvexOn ℝ Set.univ (fun x ↦ f x + g x) := hf.add hg
  have htf := tendsto_recessionQuotient_coe_atTop hf d
  have htg := tendsto_recessionQuotient_coe_atTop hg d
  have htfg := tendsto_recessionQuotient_coe_atTop hfg d
  have hcont : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
      (TauCeti.recessionFun (fun x ↦ (f x : EReal)) d,
        TauCeti.recessionFun (fun x ↦ (g x : EReal)) d) :=
    EReal.continuousAt_add (Or.inr ((TauCeti.isProper_coe g).recessionFun_ne_bot d))
      (Or.inl ((TauCeti.isProper_coe f).recessionFun_ne_bot d))
  have hsum : Filter.Tendsto
      (fun t : ℝ ↦ (((f (t • d) - f 0) / t : ℝ) : EReal) +
        (((g (t • d) - g 0) / t : ℝ) : EReal))
      Filter.atTop
      (nhds (TauCeti.recessionFun (fun x ↦ (f x : EReal)) d +
        TauCeti.recessionFun (fun x ↦ (g x : EReal)) d)) :=
    hcont.tendsto.comp (htf.prodMk_nhds htg)
  have heq :
      (fun t : ℝ ↦ ((((f (t • d) + g (t • d)) - (f 0 + g 0)) / t : ℝ) : EReal)) =
      (fun t : ℝ ↦ (((f (t • d) - f 0) / t : ℝ) : EReal) +
        (((g (t • d) - g 0) / t : ℝ) : EReal)) := by
    ext t
    rw [← EReal.coe_add]
    congr 1
    ring
  rw [heq] at htfg
  exact tendsto_nhds_unique htfg hsum

/-- Additivity of the recession function for two globally convex, lower semicontinuous
real-valued functions on a topological vector space. -/
theorem recessionFun_coe_add {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {f g : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (_hf_lsc : LowerSemicontinuous f)
    (hg_conv : ConvexOn ℝ Set.univ g) (_hg_lsc : LowerSemicontinuous g) (d : E) :
    TauCeti.recessionFun (fun x ↦ ((f x + g x : ℝ) : EReal)) d =
      TauCeti.recessionFun (fun x ↦ (f x : EReal)) d +
        TauCeti.recessionFun (fun x ↦ (g x : EReal)) d :=
  recessionFun_coe_add_of_convexOn hf_conv hg_conv d

private lemma recessionFun_zero_fun {E : Type*} [AddCommGroup E] [Module ℝ E] (d : E) :
    TauCeti.recessionFun (fun _ : E ↦ (0 : EReal)) d = 0 := by
  have hconv : ConvexOn ℝ Set.univ (fun _ : E ↦ (0 : ℝ)) := convexOn_const 0 convex_univ
  have heq := recessionFun_coe_eq_iSup_Ioi hconv d
  change TauCeti.recessionFun (fun _ : E ↦ ((0 : ℝ) : EReal)) d = 0
  rw [heq]
  apply le_antisymm
  · exact iSup_le fun _ ↦ by simp
  · exact le_trans (by simp)
      (le_iSup (fun _ : Set.Ioi (0 : ℝ) ↦ (((0 - 0 : ℝ) / _ : ℝ) : EReal)) ⟨1, zero_lt_one⟩)

private lemma finset_sum_ereal_ne_bot {E : Type*} {ι : Type*} (s : Finset ι) {φ : ι → E → EReal}
    (hbot : ∀ i ∈ s, ∀ x, φ i x ≠ ⊥) (x : E) :
    (∑ i ∈ s, φ i x) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hbot i (Finset.mem_insert_self i s) x,
       ih fun j hj ↦ hbot j (Finset.mem_insert_of_mem hj)⟩

private lemma finset_sum_ereal_ne_top {E : Type*} {ι : Type*} (s : Finset ι) {φ : ι → E → EReal}
    {x₀ : E} (hx₀ : ∀ i ∈ s, x₀ ∈ ConvexAnalysis.effDom (φ i)) :
    (∑ i ∈ s, φ i x₀) ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ereal_add_ne_top
      (ConvexAnalysis.mem_effDom_iff.mp (hx₀ i (Finset.mem_insert_self i s)))
      (ih fun j hj ↦ hx₀ j (Finset.mem_insert_of_mem hj))

private lemma isProper_finset_sum {E : Type*} {ι : Type*} (s : Finset ι) {φ : ι → E → EReal}
    (hprop : ∀ i ∈ s, TauCeti.IsProper (φ i)) {x₀ : E}
    (hx₀ : ∀ i ∈ s, x₀ ∈ ConvexAnalysis.effDom (φ i)) :
    TauCeti.IsProper (fun x ↦ ∑ i ∈ s, φ i x) :=
  TauCeti.isProper_iff.mpr
    ⟨finset_sum_ereal_ne_bot s (fun i hi ↦ (hprop i hi).ne_bot), x₀,
     finset_sum_ereal_ne_top s hx₀⟩

private lemma convex_epigraph_finset_sum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ι : Type*} (s : Finset ι) {φ : ι → E → EReal}
    (hbot : ∀ i ∈ s, ∀ x, φ i x ≠ ⊥)
    (hconv : ∀ i ∈ s, Convex ℝ {p : E × ℝ | φ i p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : E × ℝ | (∑ i ∈ s, φ i p.1) ≤ (p.2 : EReal)} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using convex_epigraph_coe (convexOn_const (0 : ℝ) convex_univ :
      ConvexOn ℝ Set.univ (fun _ : E ↦ (0 : ℝ)))
  | @insert i s hi ih =>
    have hbi : ∀ x, φ i x ≠ ⊥ := hbot i (Finset.mem_insert_self i s)
    have hbs : ∀ x, (∑ j ∈ s, φ j x) ≠ ⊥ :=
      finset_sum_ereal_ne_bot s (fun j hj ↦ hbot j (Finset.mem_insert_of_mem hj))
    have hci : Convex ℝ {p : E × ℝ | φ i p.1 ≤ (p.2 : EReal)} :=
      hconv i (Finset.mem_insert_self i s)
    have hcs : Convex ℝ {p : E × ℝ | (∑ j ∈ s, φ j p.1) ≤ (p.2 : EReal)} :=
      ih (fun j hj ↦ hbot j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hconv j (Finset.mem_insert_of_mem hj))
    have heq : {p : E × ℝ | (∑ j ∈ insert i s, φ j p.1) ≤ (p.2 : EReal)} =
        {p : E × ℝ | φ i p.1 + (∑ j ∈ s, φ j p.1) ≤ (p.2 : EReal)} := by
      ext p
      simp [Finset.sum_insert hi]
    rw [heq]
    exact convex_epigraph_add hbi hbs hci hcs

private lemma lowerSemicontinuous_finset_sum_ereal {E : Type*} [TopologicalSpace E]
    {ι : Type*} (s : Finset ι) {φ : ι → E → EReal}
    (hbot : ∀ i ∈ s, ∀ x, φ i x ≠ ⊥)
    (hlsc : ∀ i ∈ s, LowerSemicontinuous (φ i)) :
    LowerSemicontinuous (fun x ↦ ∑ i ∈ s, φ i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using lowerSemicontinuous_const
  | @insert i s hi ih =>
    have hbi : ∀ x, φ i x ≠ ⊥ := hbot i (Finset.mem_insert_self i s)
    have hbs : ∀ x, (∑ j ∈ s, φ j x) ≠ ⊥ :=
      finset_sum_ereal_ne_bot s (fun j hj ↦ hbot j (Finset.mem_insert_of_mem hj))
    have hli : LowerSemicontinuous (φ i) := hlsc i (Finset.mem_insert_self i s)
    have hls : LowerSemicontinuous (fun x ↦ ∑ j ∈ s, φ j x) :=
      ih (fun j hj ↦ hbot j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hlsc j (Finset.mem_insert_of_mem hj))
    have heq : (fun x ↦ ∑ j ∈ insert i s, φ j x) = fun x ↦ φ i x + ∑ j ∈ s, φ j x := by
      ext x
      exact Finset.sum_insert hi
    rw [heq]
    exact lowerSemicontinuous_add_ereal hbi hbs hli hls

/-- Finite additivity of `TauCeti.recessionFun` for a finite family of proper, lower
semicontinuous, convex-epigraph extended-real functions sharing a common finite domain
point `x₀`. -/
theorem recessionFun_finset_sum {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {ι : Type*} (s : Finset ι) {φ : ι → E → EReal}
    (hprop : ∀ i ∈ s, TauCeti.IsProper (φ i))
    (hconv : ∀ i ∈ s, Convex ℝ {p : E × ℝ | φ i p.1 ≤ (p.2 : EReal)})
    (hlsc : ∀ i ∈ s, LowerSemicontinuous (φ i))
    {x₀ : E} (hx₀ : ∀ i ∈ s, x₀ ∈ ConvexAnalysis.effDom (φ i)) (d : E) :
    TauCeti.recessionFun (fun x ↦ ∑ i ∈ s, φ i x) d = ∑ i ∈ s, TauCeti.recessionFun (φ i) d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using recessionFun_zero_fun d
  | @insert i s hi ih =>
    have hpi : TauCeti.IsProper (φ i) := hprop i (Finset.mem_insert_self i s)
    have hps : TauCeti.IsProper (fun x ↦ ∑ j ∈ s, φ j x) :=
      isProper_finset_sum s (fun j hj ↦ hprop j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hx₀ j (Finset.mem_insert_of_mem hj))
    have hci : Convex ℝ {p : E × ℝ | φ i p.1 ≤ (p.2 : EReal)} :=
      hconv i (Finset.mem_insert_self i s)
    have hcs : Convex ℝ {p : E × ℝ | (∑ j ∈ s, φ j p.1) ≤ (p.2 : EReal)} :=
      convex_epigraph_finset_sum s (fun j hj ↦ (hprop j (Finset.mem_insert_of_mem hj)).ne_bot)
        (fun j hj ↦ hconv j (Finset.mem_insert_of_mem hj))
    have hli : LowerSemicontinuous (φ i) := hlsc i (Finset.mem_insert_self i s)
    have hls : LowerSemicontinuous (fun x ↦ ∑ j ∈ s, φ j x) :=
      lowerSemicontinuous_finset_sum_ereal s
        (fun j hj ↦ (hprop j (Finset.mem_insert_of_mem hj)).ne_bot)
        (fun j hj ↦ hlsc j (Finset.mem_insert_of_mem hj))
    have hx₀i : x₀ ∈ ConvexAnalysis.effDom (φ i) := hx₀ i (Finset.mem_insert_self i s)
    have hx₀s : x₀ ∈ ConvexAnalysis.effDom (fun x ↦ ∑ j ∈ s, φ j x) :=
      ConvexAnalysis.mem_effDom_iff.mpr
        (finset_sum_ereal_ne_top s fun j hj ↦ hx₀ j (Finset.mem_insert_of_mem hj))
    have heq : (fun x ↦ ∑ j ∈ insert i s, φ j x) = fun x ↦ φ i x + ∑ j ∈ s, φ j x := by
      ext x
      exact Finset.sum_insert hi
    rw [heq, recessionFun_add hpi hci hli hps hcs hls ⟨hx₀i, hx₀s⟩ d,
      ih (fun j hj ↦ hprop j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hconv j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hlsc j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hx₀ j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi]

private lemma convexOn_finset_sum_smul {E : Type*} [AddCommMonoid E] [Module ℝ E] {ι : Type*}
    (s : Finset ι) {a : ι → ℝ} {f : ι → E → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, a i * f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (convexOn_const (0 : ℝ) convex_univ : ConvexOn ℝ Set.univ (fun _ : E ↦ (0 : ℝ)))
  | @insert i s hi ih =>
    have hfi : ConvexOn ℝ Set.univ (fun x ↦ a i * f i x) :=
      (hf i (Finset.mem_insert_self i s)).smul (ha i (Finset.mem_insert_self i s))
    have hfs : ConvexOn ℝ Set.univ (fun x ↦ ∑ j ∈ s, a j * f j x) :=
      ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    have heq : (fun x ↦ ∑ j ∈ insert i s, a j * f j x) =
        fun x ↦ a i * f i x + ∑ j ∈ s, a j * f j x := by
      ext x
      exact Finset.sum_insert hi
    rw [heq]
    exact hfi.add hfs

/-- Finite additivity of the recession function for globally convex real-valued functions. -/
theorem recessionFun_coe_finset_sum {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) (d : E) :
    TauCeti.recessionFun (fun x ↦ ((∑ i ∈ s, f i x : ℝ) : EReal)) d =
      ∑ i ∈ s, TauCeti.recessionFun (fun x ↦ (f i x : EReal)) d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using recessionFun_zero_fun d
  | @insert i s hi ih =>
    have hfi : ConvexOn ℝ Set.univ (f i) := hf i (Finset.mem_insert_self i s)
    have hfs : ConvexOn ℝ Set.univ (fun x ↦ ∑ j ∈ s, f j x) := by
      simpa using convexOn_finset_sum_smul s (a := fun _ ↦ (1 : ℝ))
        (fun _ _ ↦ zero_le_one) (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    have heq : (fun x ↦ ((∑ j ∈ insert i s, f j x : ℝ) : EReal)) =
        fun x ↦ ((f i x + ∑ j ∈ s, f j x : ℝ) : EReal) := by
      ext x
      rw [Finset.sum_insert hi]
    rw [heq, recessionFun_coe_add_of_convexOn hfi hfs d,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

/-- Positive linear combination rule for the recession function of globally convex real-valued
functions. -/
theorem recessionFun_coe_finset_sum_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    (s : Finset ι) {a : ι → ℝ} {f : ι → E → ℝ} (ha : ∀ i ∈ s, 0 < a i)
    (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) (d : E) :
    TauCeti.recessionFun (fun x ↦ ((∑ i ∈ s, a i * f i x : ℝ) : EReal)) d =
      ∑ i ∈ s, (a i : EReal) * TauCeti.recessionFun (fun x ↦ (f i x : EReal)) d := by
  have hconv : ∀ i ∈ s, ConvexOn ℝ Set.univ (fun x ↦ a i * f i x) := fun i hi ↦
    (hf i hi).smul (ha i hi).le
  rw [recessionFun_coe_finset_sum s hconv d]
  exact Finset.sum_congr rfl fun i hi ↦ recessionFun_coe_smul_pos (f i) (ha i hi) d

/-- Composition of `TauCeti.recessionFun` with a linear map `A : E →ₗ[ℝ] F` when `φ : F → EReal`
is proper, lower semicontinuous, has convex epigraph, and `ConvexAnalysis.effDom (φ ∘ A)` is
nonempty. -/
theorem recessionFun_comp_linearMap {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    {φ : F → EReal} (hφ_prop : TauCeti.IsProper φ)
    (hφ_conv : Convex ℝ {p : F × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous φ)
    (A : E →ₗ[ℝ] F) {x₀ : E} (hx₀ : x₀ ∈ ConvexAnalysis.effDom (φ ∘ A)) (d : E) :
    TauCeti.recessionFun (φ ∘ A) d = TauCeti.recessionFun φ (A d) := by
  apply le_antisymm
  · rw [TauCeti.recessionFun_le_iff]
    intro x hx_top hx_bot t ht
    simp only [Function.comp_apply, map_add, map_smul] at hx_top hx_bot ⊢
    exact TauCeti.mul_sub_toReal_le_recessionFun hx_top hx_bot ht
  · have hx₀_top : φ (A x₀) ≠ ⊤ := by
      simpa [ConvexAnalysis.mem_effDom_iff] using hx₀
    rw [TauCeti.recessionFun_eq_sSup_Ioi hφ_prop hφ_conv hφ_lsc hx₀_top (A d)]
    refine sSup_le fun _ ⟨t, (ht : 0 < t), hq⟩ ↦ ?_
    dsimp only at hq
    rw [← hq, ← map_smul, ← map_add]
    exact TauCeti.mul_sub_toReal_le_recessionFun (f := φ ∘ A) (x := x₀) (d := d)
      hx₀_top (hφ_prop.ne_bot (A x₀)) ht

/-- Composition of `TauCeti.recessionFun` with a continuous linear map `A : E →L[ℝ] F` when
`φ : F → EReal` is proper, lower semicontinuous, has convex epigraph, and
`ConvexAnalysis.effDom (φ ∘ A)` is nonempty. -/
theorem recessionFun_comp_continuousLinearMap {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    {φ : F → EReal} (hφ_prop : TauCeti.IsProper φ)
    (hφ_conv : Convex ℝ {p : F × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous φ)
    (A : E →L[ℝ] F) {x₀ : E} (hx₀ : x₀ ∈ ConvexAnalysis.effDom (φ ∘ A)) (d : E) :
    TauCeti.recessionFun (φ ∘ A) d = TauCeti.recessionFun φ (A d) :=
  recessionFun_comp_linearMap hφ_prop hφ_conv hφ_lsc A.toLinearMap hx₀ d

/-- Composition of the recession function of a globally convex real-valued function with a
linear map `A : E →ₗ[ℝ] F`. -/
theorem recessionFun_coe_comp_linearMap {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {f : F → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (A : E →ₗ[ℝ] F) (d : E) :
    TauCeti.recessionFun (fun x ↦ (f (A x) : EReal)) d =
      TauCeti.recessionFun (fun y ↦ (f y : EReal)) (A d) := by
  have hcomp : ConvexOn ℝ Set.univ (f ∘ A) := hf.comp_linearMap A
  change TauCeti.recessionFun (fun x ↦ ((f ∘ A) x : EReal)) d = _
  rw [recessionFun_coe_eq_iSup_Ioi hcomp d, recessionFun_coe_eq_iSup_Ioi hf (A d)]
  simp only [Function.comp_apply, map_smul, map_zero]

/-! ### Non-degenerate sharpness witnesses -/

/-- The `EReal`-coercion of the squared norm on a normed space is norm-coercive. -/
theorem isNormCoercive_coe_norm_sq {E : Type*} [NormedAddCommGroup E] :
    TauCeti.IsNormCoercive (fun x : E ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) := by
  rw [isNormCoercive_coe_iff_norm_atTop]
  intro M
  refine ⟨max 1 M, fun x hx ↦ ?_⟩
  have h1 : 1 ≤ ‖x‖ := le_trans (le_max_left _ _) hx
  have hM : M ≤ ‖x‖ := le_trans (le_max_right _ _) hx
  nlinarith

private lemma convexOn_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖
        ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hquad : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hnonneg : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      have : a + b = 1 := hab
      nlinarith
    linarith
  simpa [smul_eq_mul] using le_trans hsq hquad

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: the squared Euclidean norm is proper, lower
semicontinuous, norm-coercive, has convex epigraph, attains its global minimum at `0`, and has
recession function `+∞` in every nonzero direction. -/
theorem witness_norm_sq_coercive_minimizer :
    TauCeti.IsProper (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) ∧
      LowerSemicontinuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) ∧
      TauCeti.IsNormCoercive (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | ((‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} ∧
      IsMinOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) Set.univ 0 ∧
      ∀ d : EuclideanSpace ℝ (Fin 2), d ≠ 0 →
        TauCeti.recessionFun (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) d = ⊤ :=
  ⟨TauCeti.isProper_coe (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2),
    lowerSemicontinuous_coe (continuous_norm.pow 2).lowerSemicontinuous,
    isNormCoercive_coe_norm_sq,
    convex_epigraph_coe convexOn_norm_sq,
    fun y _ ↦ by simp,
    fun _ hd ↦ TauCeti.recessionFun_norm_sq_of_ne_zero hd⟩

/-- The recession function of `x ↦ (Real.exp x : EReal)` vanishes in every nonpositive
direction `d ≤ 0`. -/
theorem recessionFun_coe_exp_of_nonpos {d : ℝ} (hd : d ≤ 0) :
    TauCeti.recessionFun (fun x : ℝ ↦ (Real.exp x : EReal)) d = 0 := by
  apply le_antisymm
  · rw [TauCeti.recessionFun_le_iff]
    intro x _ _ t ht
    rw [EReal.toReal_coe, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_zero,
      EReal.coe_le_coe_iff]
    have hle : Real.exp (x + t • d) ≤ Real.exp x :=
      Real.exp_le_exp.mpr (by nlinarith [smul_eq_mul t d])
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht).le (sub_nonpos.mpr hle)
  · exact recessionFun_coe_nonneg_of_bddBelow
      ⟨0, by rintro _ ⟨y, rfl⟩; exact (Real.exp_pos y).le⟩ d

/-- The recession function of `x ↦ (Real.exp x : EReal)` equals `+∞` in every strictly positive
direction `0 < d`. -/
theorem recessionFun_coe_exp_of_pos {d : ℝ} (hd : 0 < d) :
    TauCeti.recessionFun (fun x : ℝ ↦ (Real.exp x : EReal)) d = ⊤ := by
  rw [eq_top_iff]
  by_contra hlt
  have hne : TauCeti.recessionFun (fun x : ℝ ↦ (Real.exp x : EReal)) d ≠ ⊤ :=
    fun h ↦ hlt (by rw [h])
  cases hval : TauCeti.recessionFun (fun x : ℝ ↦ (Real.exp x : EReal)) d using EReal.rec with
  | bot => exact (TauCeti.isProper_coe Real.exp).recessionFun_ne_bot d hval
  | top => exact hne hval
  | coe r =>
    let t : ℝ := max 1 ((2 * r + 2) / d ^ 2)
    have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have htd_nonneg : 0 ≤ t * d := mul_nonneg ht.le hd.le
    have hle : ((t⁻¹ : ℝ) : EReal) *
        ((Real.exp (0 + t • d) : EReal) - ((Real.exp 0 : EReal)).toReal) ≤ (r : EReal) := by
      rw [← hval]
      exact TauCeti.mul_sub_toReal_le_recessionFun (f := fun x : ℝ ↦ (Real.exp x : EReal))
        (x := 0) (d := d) (EReal.coe_ne_top _) (EReal.coe_ne_bot _) ht
    have hle_real : (Real.exp (t * d) - 1) / t ≤ r := by
      have h1 := EReal.coe_le_coe_iff.mp hle
      simpa [zero_add, smul_eq_mul, Real.exp_zero, EReal.toReal_coe, ← EReal.coe_sub,
        ← EReal.coe_mul, inv_mul_eq_div, sub_eq_add_neg] using h1
    have hquad : 1 + t * d + (t * d) ^ 2 / 2 ≤ Real.exp (t * d) := by
      have h := Real.sum_le_exp_of_nonneg htd_nonneg 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hd_sq_pos : 0 < d ^ 2 := sq_pos_of_pos hd
    have hdiv : d + t * d ^ 2 / 2 ≤ (Real.exp (t * d) - 1) / t := by
      rw [le_div_iff₀ ht]
      nlinarith
    have ht2 : (2 * r + 2) / d ^ 2 ≤ t := le_max_right _ _
    have hmul : 2 * r + 2 ≤ t * d ^ 2 := by
      have := mul_le_mul_of_nonneg_right ht2 hd_sq_pos.le
      rwa [div_mul_cancel₀ _ hd_sq_pos.ne'] at this
    linarith [show 0 ≤ d from hd.le]

/-- Negative/sharpness witness on `ℝ`: `x ↦ (Real.exp x : EReal)` is proper, lower
semicontinuous, bounded below by `0`, has convex epigraph, has recession function `0` on `(-∞, 0]`
and `+∞` on `(0, +∞)`, is not norm-coercive, and attains no global minimum. -/
theorem witness_exp_recession_and_noncoercive :
    TauCeti.IsProper (fun x : ℝ ↦ (Real.exp x : EReal)) ∧
      LowerSemicontinuous (fun x : ℝ ↦ (Real.exp x : EReal)) ∧
      Convex ℝ {p : ℝ × ℝ | (Real.exp p.1 : EReal) ≤ (p.2 : EReal)} ∧
      BddBelow (Set.range Real.exp) ∧
      (∀ d : ℝ, d ≤ 0 → TauCeti.recessionFun (fun x : ℝ ↦ (Real.exp x : EReal)) d = 0) ∧
      (∀ d : ℝ, 0 < d → TauCeti.recessionFun (fun x : ℝ ↦ (Real.exp x : EReal)) d = ⊤) ∧
      ¬ TauCeti.IsNormCoercive (fun x : ℝ ↦ (Real.exp x : EReal)) ∧
      ¬ ∃ x₀ : ℝ, IsMinOn Real.exp Set.univ x₀ := by
  refine ⟨TauCeti.isProper_coe Real.exp,
    lowerSemicontinuous_coe Real.continuous_exp.lowerSemicontinuous,
    convex_epigraph_coe convexOn_exp,
    ⟨0, by rintro _ ⟨y, rfl⟩; exact (Real.exp_pos y).le⟩,
    fun _ hd ↦ recessionFun_coe_exp_of_nonpos hd,
    fun _ hd ↦ recessionFun_coe_exp_of_pos hd,
    ?_, ?_⟩
  · intro hcoerc
    obtain ⟨R, hR⟩ := isNormCoercive_coe_iff_norm_atTop.mp hcoerc 2
    let x : ℝ := -max 1 R
    have hx_norm : R ≤ ‖x‖ := by
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
      exact le_max_right _ _
    have hx_le : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 1 ≤ max 1 R := le_max_left _ _
      linarith)
    have h2 : 2 ≤ Real.exp x := hR x hx_norm
    linarith
  · rintro ⟨x₀, hx₀⟩
    have hle : Real.exp x₀ ≤ Real.exp (x₀ - 1) := hx₀ (Set.mem_univ (x₀ - 1))
    have hlt : Real.exp (x₀ - 1) < Real.exp x₀ := Real.exp_lt_exp.mpr (by linarith)
    linarith

end

end Convex
