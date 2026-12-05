/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.Compact

/-!
# Conical Functions, Linear-Growth Banach Spaces, Concave Recession, and Orbit Envelopes

This module develops Banach-space and convex-analytic foundations for positively homogeneous
(conical) functions, continuous functions of linear growth, concave recession asymptotics,
local-to-global concavity extrema, Baire closed-cover interiors, and compact-group orbit maxima.

## Main declarations

* `TauCeti.ConicalFun`: continuous positively homogeneous functions `f : V → ℝ` bounded linearly
  by `‖x‖`, equipped with `FunLike`, `NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`,
  `ConicalFun.ofFiniteDimensional`, `ConicalFun.inf`, `ConicalFun.sup`, `ConicalFun.compCLM`,
  and the closed convex concave subcone `ConicalFun.concaveSet`.
* `TauCeti.LinearGrowthFun`: continuous functions `g : V → ℝ` bounded linearly by `1 + ‖x‖`,
  equipped with `FunLike`, `NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`,
  `ConicalFun.toLinearGrowthCLM`, `LinearGrowthFun.ofLipschitzWith`, `LinearGrowthFun.inf`,
  `LinearGrowthFun.sup`, and `LinearGrowthFun.const`.
* `TauCeti.concaveRecession`: the concave recession function `x ↦ ⨅ t > 0, (f (t • x) - f 0) / t`,
  with `TauCeti.antitoneOn_concaveRecessionQuotient`, `TauCeti.tendsto_concaveRecessionQuotient`,
  `TauCeti.le_sub_concaveRecession`, `TauCeti.concaveRecession_add_const`,
  `TauCeti.concaveRecession_smul_of_nonneg`, `TauCeti.concaveOn_concaveRecession`,
  `TauCeti.concaveRecession_of_conical`, `TauCeti.concaveRecession_le_sub_of_concave`,
  `TauCeti.LinearGrowthFun.lipschitzWith_of_concave`, `TauCeti.LinearGrowthFun.recession`,
  `TauCeti.LinearGrowthFun.exists_abs_sub_concaveRecession_le` (Dini sublinearity), and
  `TauCeti.concaveOn_of_add_inv_mul` (asymptotic perturbation closure of concavity).
* `ConcaveOn.le_of_isLocalMax`, `ConcaveOn.nonpos_of_interior_zero_nonempty`, and
  `TauCeti.iUnion_closure_interior_eq_univ_of_baire`: local-to-global maxima of concave functions,
  nonpositivity from an open zero set, and finite closed covers in Baire spaces.
* `TauCeti.orbitMax`: compact-group orbit maximum `p ↦ sSup ((fun ω ↦ f (ω • p)) '' Set.univ)`,
  with `TauCeti.le_orbitMax`, `TauCeti.orbitMax_smul`, `TauCeti.continuous_orbitMax`, and
  `TauCeti.abs_orbitMax_sub_le`.
* `TauCeti.exists_conicalFun_and_linearGrowthFun_witnesses`: concrete `[Nontrivial]` witnesses on
  `ℝ` (`x ↦ min 0 x`, `x ↦ |x|`, and `x ↦ -Real.log (1 + Real.exp (-x))`).
-/

public section
noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace TauCeti

/-! ### Private weighted-norm and completeness infrastructure -/

section WeightedNormHelpers

variable {V : Type*}

private lemma sInf_weighted_nonneg (w f : V → ℝ) :
    0 ≤ sInf {C : ℝ | 0 ≤ C ∧ ∀ x : V, |f x| ≤ C * w x} :=
  Real.sInf_nonneg fun _ h ↦ h.1

private lemma abs_apply_le_sInf_weighted_mul {w f : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hbd : ∃ C : ℝ, ∀ x : V, |f x| ≤ C * w x) (x : V) :
    |f x| ≤ sInf {C : ℝ | 0 ≤ C ∧ ∀ y : V, |f y| ≤ C * w y} * w x := by
  obtain ⟨M, hM⟩ := hbd
  rcases eq_or_lt_of_le (hw x) with hwx0 | hwx_pos
  · rw [← hwx0, mul_zero]; simpa [← hwx0] using hM x
  · have hne : {C : ℝ | 0 ≤ C ∧ ∀ y : V, |f y| ≤ C * w y}.Nonempty :=
      ⟨max M 0, le_max_right M 0, fun y ↦
        (hM y).trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (hw y))⟩
    exact (div_le_iff₀ hwx_pos).1 <| le_csInf hne fun C hC ↦ (div_le_iff₀ hwx_pos).2 (hC.2 x)

private lemma sInf_weighted_le_iff {w f : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hbd : ∃ C : ℝ, ∀ x : V, |f x| ≤ C * w x) {C : ℝ} (hC : 0 ≤ C) :
    sInf {K : ℝ | 0 ≤ K ∧ ∀ x : V, |f x| ≤ K * w x} ≤ C ↔ ∀ x : V, |f x| ≤ C * w x :=
  ⟨fun hle x ↦ (abs_apply_le_sInf_weighted_mul hw hbd x).trans
      (mul_le_mul_of_nonneg_right hle (hw x)),
    fun h ↦ csInf_le ⟨0, fun _ hK ↦ hK.1⟩ ⟨hC, h⟩⟩

private lemma sInf_weighted_add_le {w f g : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hf : ∃ C : ℝ, ∀ x, |f x| ≤ C * w x) (hg : ∃ C : ℝ, ∀ x, |g x| ≤ C * w x) :
    sInf {C : ℝ | 0 ≤ C ∧ ∀ x : V, |f x + g x| ≤ C * w x} ≤
      sInf {C : ℝ | 0 ≤ C ∧ ∀ x : V, |f x| ≤ C * w x} +
      sInf {C : ℝ | 0 ≤ C ∧ ∀ x : V, |g x| ≤ C * w x} := by
  have hsum : ∀ x, |f x + g x| ≤ (sInf {C : ℝ | 0 ≤ C ∧ ∀ y : V, |f y| ≤ C * w y} +
      sInf {C : ℝ | 0 ≤ C ∧ ∀ y : V, |g y| ≤ C * w y}) * w x := fun x ↦ by
    linarith [abs_add_le (f x) (g x), abs_apply_le_sInf_weighted_mul hw hf x,
      abs_apply_le_sInf_weighted_mul hw hg x]
  exact (sInf_weighted_le_iff hw ⟨_, hsum⟩
    (add_nonneg (sInf_weighted_nonneg w f) (sInf_weighted_nonneg w g))).2 hsum

private lemma sInf_weighted_smul {w f : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hf : ∃ C : ℝ, ∀ x, |f x| ≤ C * w x) (c : ℝ) :
    sInf {C : ℝ | 0 ≤ C ∧ ∀ x : V, |c * f x| ≤ C * w x} =
      |c| * sInf {C : ℝ | 0 ≤ C ∧ ∀ x : V, |f x| ≤ C * w x} := by
  set nf := sInf {C : ℝ | 0 ≤ C ∧ ∀ x : V, |f x| ≤ C * w x}
  set ncf := sInf {C : ℝ | 0 ≤ C ∧ ∀ x : V, |c * f x| ≤ C * w x}
  have hle_bd : ∀ x, |c * f x| ≤ (|c| * nf) * w x := fun x ↦ by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_sInf_weighted_mul hw hf x) (abs_nonneg c)
  refine le_antisymm ((sInf_weighted_le_iff hw ⟨_, hle_bd⟩
    (mul_nonneg (abs_nonneg c) (sInf_weighted_nonneg w f))).2 hle_bd) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [abs_zero, zero_mul]; exact sInf_weighted_nonneg _ _
  · have hc_pos : 0 < |c| := abs_pos.2 hc
    have hinv : nf ≤ |c|⁻¹ * ncf := by
      refine (sInf_weighted_le_iff hw hf
        (mul_nonneg (inv_nonneg.2 hc_pos.le) (sInf_weighted_nonneg _ _))).2 fun x ↦ ?_
      have hx := abs_apply_le_sInf_weighted_mul hw ⟨_, hle_bd⟩ x
      rw [abs_mul] at hx
      calc |f x| = |c|⁻¹ * (|c| * |f x|) := by rw [inv_mul_cancel_left₀ hc_pos.ne']
        _ ≤ |c|⁻¹ * (ncf * w x) := mul_le_mul_of_nonneg_left hx (inv_nonneg.2 hc_pos.le)
        _ = (|c|⁻¹ * ncf) * w x := by ring
    exact (mul_le_mul_of_nonneg_left hinv hc_pos.le).trans_eq (mul_inv_cancel_left₀ hc_pos.ne' _)

private lemma sInf_weighted_eq_zero_iff {w f : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hf : ∃ C : ℝ, ∀ x, |f x| ≤ C * w x) :
    sInf {C : ℝ | 0 ≤ C ∧ ∀ x : V, |f x| ≤ C * w x} = 0 ↔ ∀ x : V, f x = 0 :=
  ⟨fun h0 x ↦ abs_nonpos_iff.1 <| by simpa [h0] using abs_apply_le_sInf_weighted_mul hw hf x,
    fun hf0 ↦ le_antisymm ((sInf_weighted_le_iff hw hf le_rfl).2 fun x ↦ by simp [hf0 x])
      (sInf_weighted_nonneg w f)⟩

private lemma abs_min_le_weighted {a b C₁ C₂ w : ℝ} (hw : 0 ≤ w)
    (ha : |a| ≤ C₁ * w) (hb : |b| ≤ C₂ * w) : |min a b| ≤ max C₁ C₂ * w := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact ha.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)
  · rw [min_eq_right h]; exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw)

private lemma abs_max_le_weighted {a b C₁ C₂ w : ℝ} (hw : 0 ≤ w)
    (ha : |a| ≤ C₁ * w) (hb : |b| ≤ C₂ * w) : |max a b| ≤ max C₁ C₂ * w := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw)
  · rw [max_eq_left h]; exact ha.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)

private lemma continuous_of_weighted_approx [PseudoMetricSpace V] {w : V → ℝ}
    (hw_cont : Continuous w) (hw_nonneg : ∀ x, 0 ≤ w x)
    {u : ℕ → V → ℝ} (hu_cont : ∀ n, Continuous (u n)) {g : V → ℝ}
    (hlim : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : V, |g x - u n x| ≤ ε * w x) : Continuous g := by
  rw [continuous_iff_continuousAt]; intro x₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.1 hw_cont.continuousAt 1 zero_lt_one
  set M : ℝ := w x₀ + 1
  have hM_pos : 0 < M := by linarith [hw_nonneg x₀]
  obtain ⟨N, hN⟩ := hlim (ε / (3 * M)) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.continuousAt_iff.1 (hu_cont N).continuousAt (ε / 3) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx ↦ ?_⟩
  have hwx : w x < M := by
    have h1 := hδ₁ (lt_of_lt_of_le hx (min_le_left _ _))
    rw [Real.dist_eq] at h1; linarith [(abs_lt.1 h1).2]
  have h1 : |g x - u N x| ≤ ε / (3 * M) * w x := hN N le_rfl x
  have h2 : |u N x - u N x₀| < ε / 3 := by
    simpa [Real.dist_eq] using hδ₂ (lt_of_lt_of_le hx (min_le_right _ _))
  have h3 : |g x₀ - u N x₀| ≤ ε / (3 * M) * w x₀ := hN N le_rfl x₀
  have hmul1 : ε / (3 * M) * w x < ε / 3 :=
    (mul_lt_mul_of_pos_left hwx (by positivity)).trans_eq (by field_simp [hM_pos.ne'])
  have hmul3 : ε / (3 * M) * w x₀ < ε / 3 :=
    (mul_lt_mul_of_pos_left (by linarith : w x₀ < M) (by positivity)).trans_eq
      (by field_simp [hM_pos.ne'])
  rw [Real.dist_eq]
  linarith [abs_sub_le (g x) (u N x) (g x₀), abs_sub_le (u N x) (u N x₀) (g x₀),
    abs_sub_comm (u N x₀) (g x₀)]

private lemma cauchy_weighted_limit {F : Type*} [NormedAddCommGroup F] [FunLike F V ℝ]
    (hsub : ∀ (f g : F) (x : V), (f - g) x = f x - g x) {w : V → ℝ} (hw_nonneg : ∀ x, 0 ≤ w x)
    (hle : ∀ (f : F) (x : V), |f x| ≤ ‖f‖ * w x) {u : ℕ → F} (hu : CauchySeq u) :
    ∃ g : V → ℝ, (∀ x : V, Tendsto (fun n ↦ u n x) atTop (𝓝 (g x))) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : V, |g x - u n x| ≤ ε * w x) := by
  have hpt : ∀ x : V, CauchySeq (fun n ↦ u n x) := fun x ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε
    rcases eq_or_lt_of_le (hw_nonneg x) with hwx0 | hwx_pos
    · refine ⟨0, fun m _ n _ ↦ ?_⟩
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (by simpa [hsub, ← hwx0] using hle (u m - u n) x) hε
    · obtain ⟨N, hN⟩ := hu (ε / w x) (div_pos hε hwx_pos)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [Real.dist_eq]
      calc |u m x - u n x| = |(u m - u n) x| := by rw [hsub]
        _ ≤ ‖u m - u n‖ * w x := hle (u m - u n) x
        _ = dist (u m) (u n) * w x := by rw [dist_eq_norm]
        _ < (ε / w x) * w x := mul_lt_mul_of_pos_right (hN m hm n hn) hwx_pos
        _ = ε := div_mul_cancel₀ ε hwx_pos.ne'
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hpt x)
  refine ⟨g, hg, fun ε hε ↦ ?_⟩
  rw [Metric.cauchySeq_iff] at hu; obtain ⟨N, hN⟩ := hu ε hε
  refine ⟨N, fun n hn x ↦ le_of_tendsto (((hg x).sub_const (u n x)).abs) ?_⟩
  filter_upwards [eventually_ge_atTop N] with m hm
  calc |u m x - u n x| = |(u m - u n) x| := by rw [hsub]
    _ ≤ ‖u m - u n‖ * w x := hle (u m - u n) x
    _ = dist (u m) (u n) * w x := by rw [dist_eq_norm]
    _ ≤ ε * w x := mul_le_mul_of_nonneg_right (hN m hm n hn).le (hw_nonneg x)

end WeightedNormHelpers

/-! ### Conical Banach space `ConicalFun V` -/

/-- A continuous positively homogeneous function `f : V → ℝ` bounded linearly by the norm `‖x‖`
on a real normed vector space `V`. -/
structure ConicalFun (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- The underlying real-valued function on `V`. -/
  toFun : V → ℝ
  /-- Continuity of `toFun`. -/
  continuous_toFun : Continuous toFun
  /-- Positive homogeneity of degree `1` under nonnegative scalar multiplication. -/
  map_smul_of_nonneg' : ∀ {c : ℝ}, 0 ≤ c → ∀ x : V, toFun (c • x) = c * toFun x
  /-- Existence of a linear norm bound `|toFun x| ≤ C * ‖x‖`. -/
  exists_bound' : ∃ C : ℝ, ∀ x : V, |toFun x| ≤ C * ‖x‖

namespace ConicalFun

section Basic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Function-like coercion for `ConicalFun V`. -/
instance instFunLike : FunLike (ConicalFun V) V ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `ConicalFun V`: two conical functions coincide iff they agree pointwise. -/
@[ext] theorem ext {f g : ConicalFun V} (h : ∀ x : V, f x = g x) : f = g := DFunLike.ext f g h

@[simp] theorem coe_mk (f : V → ℝ) (hc : Continuous f)
    (hh : ∀ {c : ℝ}, 0 ≤ c → ∀ x : V, f (c • x) = c * f x)
    (hb : ∃ C : ℝ, ∀ x : V, |f x| ≤ C * ‖x‖) :
    ((⟨f, hc, hh, hb⟩ : ConicalFun V) : V → ℝ) = f := (rfl)

/-- Every `f : ConicalFun V` is continuous on `V`. -/
theorem continuous (f : ConicalFun V) : Continuous f := f.continuous_toFun

/-- Positive homogeneity of `f : ConicalFun V` for nonnegative scalars. -/
theorem map_smul_of_nonneg (f : ConicalFun V) {c : ℝ} (hc : 0 ≤ c) (x : V) :
    f (c • x) = c * f x := f.map_smul_of_nonneg' hc x

@[simp] theorem map_zero (f : ConicalFun V) : f 0 = 0 := by
  simpa using f.map_smul_of_nonneg (le_refl (0 : ℝ)) 0

/-- In a finite-dimensional real normed space, every continuous positively homogeneous function
automatically satisfies a linear norm bound and defines a `ConicalFun V`. -/
def ofFiniteDimensional [FiniteDimensional ℝ V] (f : V → ℝ) (hc : Continuous f)
    (hh : ∀ {c : ℝ}, 0 ≤ c → ∀ x : V, f (c • x) = c * f x) : ConicalFun V where
  toFun := f
  continuous_toFun := hc
  map_smul_of_nonneg' := hh
  exists_bound' := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V) 1).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max C 0, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · have hf0 : f 0 = 0 := by simpa using hh (le_refl (0 : ℝ)) 0
      simp [hf0]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
      set u : V := ‖x‖⁻¹ • x
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnx.le), inv_mul_cancel₀ hnx.ne']
      have hfu : |f u| ≤ max C 0 :=
        (Real.norm_eq_abs _ ▸ hC u (by simp [Metric.mem_closedBall, hu_norm])).trans
          (le_max_left C 0)
      have hfx : f x = ‖x‖ * f u := by
        simpa [u, smul_smul, mul_inv_cancel₀ hnx.ne'] using hh hnx.le u
      rw [hfx, abs_mul, abs_of_nonneg hnx.le, mul_comm]
      exact mul_le_mul_of_nonneg_right hfu hnx.le

@[simp] theorem ofFiniteDimensional_apply [FiniteDimensional ℝ V] (f : V → ℝ) (hc : Continuous f)
    (hh : ∀ {c : ℝ}, 0 ≤ c → ∀ x : V, f (c • x) = c * f x) (x : V) :
    ofFiniteDimensional f hc hh x = f x := (rfl)

/-- Zero conical function. -/
instance instZero : Zero (ConicalFun V) :=
  ⟨⟨0, continuous_const, fun _ _ ↦ by simp, ⟨0, fun _ ↦ by simp⟩⟩⟩

/-- Pointwise sum of conical functions. -/
instance instAdd : Add (ConicalFun V) where
  add f g := ⟨fun x ↦ f.toFun x + g.toFun x, f.continuous.add g.continuous,
    fun hc x ↦ by rw [f.map_smul_of_nonneg' hc, g.map_smul_of_nonneg' hc, mul_add],
    let ⟨Cf, hCf⟩ := f.exists_bound'; let ⟨Cg, hCg⟩ := g.exists_bound'
    ⟨Cf + Cg, fun x ↦ (abs_add_le _ _).trans (by linarith [hCf x, hCg x])⟩⟩

/-- Pointwise negation of a conical function. -/
instance instNeg : Neg (ConicalFun V) where
  neg f := ⟨fun x ↦ -f.toFun x, f.continuous.neg,
    fun hc x ↦ by rw [f.map_smul_of_nonneg' hc, mul_neg],
    let ⟨Cf, hCf⟩ := f.exists_bound'; ⟨Cf, fun x ↦ by simpa [abs_neg] using hCf x⟩⟩

/-- Pointwise difference of conical functions. -/
instance instSub : Sub (ConicalFun V) where
  sub f g := ⟨fun x ↦ f.toFun x - g.toFun x, f.continuous.sub g.continuous,
    fun hc x ↦ by rw [f.map_smul_of_nonneg' hc, g.map_smul_of_nonneg' hc, mul_sub],
    let ⟨Cf, hCf⟩ := f.exists_bound'; let ⟨Cg, hCg⟩ := g.exists_bound'
    ⟨Cf + Cg, fun x ↦ (abs_sub _ _).trans (by linarith [hCf x, hCg x])⟩⟩

/-- Scalar multiplication on `ConicalFun V` by real numbers. -/
instance instSMulReal : SMul ℝ (ConicalFun V) where
  smul a f := ⟨fun x ↦ a * f.toFun x, continuous_const.mul f.continuous,
    fun hc x ↦ by rw [f.map_smul_of_nonneg' hc]; ring,
    let ⟨Cf, hCf⟩ := f.exists_bound'
    ⟨|a| * max Cf 0, fun x ↦ by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((hCf x).trans (mul_le_mul_of_nonneg_right (le_max_left Cf 0) (norm_nonneg x)))
        (abs_nonneg a)⟩⟩

@[simp] theorem zero_apply (x : V) : (0 : ConicalFun V) x = 0 := (rfl)

@[simp] theorem add_apply (f g : ConicalFun V) (x : V) : (f + g) x = f x + g x := (rfl)

@[simp] theorem neg_apply (f : ConicalFun V) (x : V) : (-f) x = -f x := (rfl)

@[simp] theorem sub_apply (f g : ConicalFun V) (x : V) : (f - g) x = f x - g x := (rfl)

@[simp] theorem smul_apply (a : ℝ) (f : ConicalFun V) (x : V) : (a • f) x = a * f x := (rfl)

/-- Additive commutative group structure on `ConicalFun V`. -/
instance instAddCommGroup : AddCommGroup (ConicalFun V) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Real vector space structure on `ConicalFun V`. -/
instance instModule : Module ℝ (ConicalFun V) where
  one_smul _ := ext fun _ ↦ one_mul _
  mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _
  smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _
  zero_smul _ := ext fun _ ↦ zero_mul _

/-- Normed additive commutative group structure on `ConicalFun V` with canonical norm
`‖f‖ = sInf {C ≥ 0 | ∀ x, |f x| ≤ C * ‖x‖}`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ConicalFun V) :=
  let _ : Norm (ConicalFun V) := ⟨fun f ↦ sInf {C : ℝ | 0 ≤ C ∧ ∀ x : V, |f.toFun x| ≤ C * ‖x‖}⟩
  NormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg := fun f ↦ by exact sInf_weighted_nonneg _ f.toFun
      norm_smul := fun c f ↦ by
        rw [Real.norm_eq_abs]; exact sInf_weighted_smul norm_nonneg f.exists_bound' c
      norm_triangle := fun f g ↦ by
        exact sInf_weighted_add_le norm_nonneg f.exists_bound' g.exists_bound'
      norm_eq_zero_iff := fun f ↦ by
        change sInf {C : ℝ | 0 ≤ C ∧ ∀ x : V, |f.toFun x| ≤ C * ‖x‖} = 0 ↔ f = 0
        rw [sInf_weighted_eq_zero_iff norm_nonneg f.exists_bound']
        exact ⟨fun h ↦ ext h, fun h x ↦ by rw [h]; rfl⟩ }

/-- Real normed space structure on `ConicalFun V`. -/
instance instNormedSpace : NormedSpace ℝ (ConicalFun V) :=
  { instModule with
    norm_smul_le := fun c f ↦ le_of_eq <| by
      rw [Real.norm_eq_abs]; exact sInf_weighted_smul norm_nonneg f.exists_bound' c }

/-- Defining infimum formula for the norm on `ConicalFun V`. -/
theorem norm_def (f : ConicalFun V) :
    ‖f‖ = sInf {C : ℝ | 0 ≤ C ∧ ∀ x : V, |f x| ≤ C * ‖x‖} := (rfl)

/-- Pointwise linear norm bound `|f x| ≤ ‖f‖ * ‖x‖` for every `f : ConicalFun V`. -/
theorem abs_apply_le_norm_mul (f : ConicalFun V) (x : V) : |f x| ≤ ‖f‖ * ‖x‖ :=
  abs_apply_le_sInf_weighted_mul norm_nonneg f.exists_bound' x

/-- Characterization of norm upper bounds `‖f‖ ≤ C` for `0 ≤ C` on `ConicalFun V`. -/
theorem norm_le_iff {f : ConicalFun V} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x : V, |f x| ≤ C * ‖x‖ :=
  sInf_weighted_le_iff norm_nonneg f.exists_bound' hC

/-- `ConicalFun V` is a Banach space. -/
instance instCompleteSpace : CompleteSpace (ConicalFun V) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨g, hpt, hunif⟩ := cauchy_weighted_limit sub_apply norm_nonneg abs_apply_le_norm_mul hu
  have hg_cont : Continuous g :=
    continuous_of_weighted_approx continuous_norm norm_nonneg (fun n ↦ (u n).continuous) hunif
  have hg_hom : ∀ {c : ℝ}, 0 ≤ c → ∀ x : V, g (c • x) = c * g x := fun {c} hc x ↦
    tendsto_nhds_unique (hpt (c • x)) <| by
      have hsm : (fun n ↦ u n (c • x)) = fun n ↦ c * u n x :=
        funext fun n ↦ (u n).map_smul_of_nonneg hc x
      rw [hsm]; exact (hpt x).const_mul c
  obtain ⟨N₀, hN₀⟩ := hunif 1 zero_lt_one
  have hg_bd : ∃ C : ℝ, ∀ x : V, |g x| ≤ C * ‖x‖ := ⟨‖u N₀‖ + 1, fun x ↦ by
    have htri : |g x| ≤ |g x - u N₀ x| + |u N₀ x| := by
      simpa [sub_add_cancel] using abs_add_le (g x - u N₀ x) (u N₀ x)
    linarith [hN₀ N₀ le_rfl x, (u N₀).abs_apply_le_norm_mul x]⟩
  let gFun : ConicalFun V := ⟨g, hg_cont, hg_hom, hg_bd⟩
  refine ⟨gFun, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖u n - gFun‖ ≤ ε / 2 := (norm_le_iff (half_pos hε).le).2 fun x ↦ by
    simpa [sub_apply, abs_sub_comm, gFun] using hN n hn x
  linarith

/-- Pointwise minimum of two conical functions. -/
def inf (f g : ConicalFun V) : ConicalFun V :=
  ⟨fun x ↦ min (f x) (g x), f.continuous.min g.continuous,
    fun hc x ↦ by rw [f.map_smul_of_nonneg hc, g.map_smul_of_nonneg hc, mul_min_of_nonneg _ _ hc],
    ⟨max ‖f‖ ‖g‖, fun x ↦
      abs_min_le_weighted (norm_nonneg x) (f.abs_apply_le_norm_mul x) (g.abs_apply_le_norm_mul x)⟩⟩

/-- Pointwise maximum of two conical functions. -/
def sup (f g : ConicalFun V) : ConicalFun V :=
  ⟨fun x ↦ max (f x) (g x), f.continuous.max g.continuous,
    fun hc x ↦ by rw [f.map_smul_of_nonneg hc, g.map_smul_of_nonneg hc, mul_max_of_nonneg _ _ hc],
    ⟨max ‖f‖ ‖g‖, fun x ↦
      abs_max_le_weighted (norm_nonneg x) (f.abs_apply_le_norm_mul x) (g.abs_apply_le_norm_mul x)⟩⟩

@[simp] theorem inf_apply (f g : ConicalFun V) (x : V) : f.inf g x = min (f x) (g x) := (rfl)

@[simp] theorem sup_apply (f g : ConicalFun V) (x : V) : f.sup g x = max (f x) (g x) := (rfl)

/-- Precomposition of a conical function with a continuous linear map. -/
def compCLM {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : ConicalFun V) (L : W →L[ℝ] V) : ConicalFun W :=
  ⟨fun x ↦ f (L x), f.continuous.comp L.continuous,
    fun hc x ↦ by rw [map_smul, f.map_smul_of_nonneg hc],
    ⟨‖f‖ * ‖L‖, fun x ↦ by
      calc |f (L x)| ≤ ‖f‖ * ‖L x‖ := f.abs_apply_le_norm_mul (L x)
        _ ≤ ‖f‖ * (‖L‖ * ‖x‖) := mul_le_mul_of_nonneg_left (L.le_opNorm x) (norm_nonneg f)
        _ = ‖f‖ * ‖L‖ * ‖x‖ := by ring⟩⟩

@[simp] theorem compCLM_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : ConicalFun V) (L : W →L[ℝ] V) (x : W) : f.compCLM L x = f (L x) := (rfl)

/-- Norm submultiplicativity for precomposition with a continuous linear map. -/
theorem norm_compCLM_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : ConicalFun V) (L : W →L[ℝ] V) : ‖f.compCLM L‖ ≤ ‖f‖ * ‖L‖ :=
  (norm_le_iff (mul_nonneg (norm_nonneg f) (norm_nonneg L))).2 fun x ↦ by
    calc |f.compCLM L x| ≤ ‖f‖ * ‖L x‖ := f.abs_apply_le_norm_mul (L x)
      _ ≤ ‖f‖ * (‖L‖ * ‖x‖) := mul_le_mul_of_nonneg_left (L.le_opNorm x) (norm_nonneg f)
      _ = ‖f‖ * ‖L‖ * ‖x‖ := by ring

end Basic

/-- The subcone of concave conical functions in `ConicalFun V`. -/
def concaveSet (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Set (ConicalFun V) :=
  {f : ConicalFun V | ConcaveOn ℝ Set.univ f}

section ConcaveSet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

@[simp] theorem mem_concaveSet_iff {f : ConicalFun V} :
    f ∈ concaveSet V ↔ ConcaveOn ℝ Set.univ f := Iff.rfl

/-- Evaluation at a fixed point `x : V` is continuous on `ConicalFun V`. -/
theorem continuous_eval (x : V) : Continuous (fun f : ConicalFun V ↦ f x) := by
  rw [Metric.continuous_iff]; intro f ε hε
  refine ⟨ε / (‖x‖ + 1), div_pos hε (by positivity), fun g hgf ↦ ?_⟩
  rw [Real.dist_eq]
  calc |g x - f x| = |(g - f) x| := rfl
    _ ≤ ‖g - f‖ * ‖x‖ := (g - f).abs_apply_le_norm_mul x
    _ = dist g f * ‖x‖ := by rw [dist_eq_norm]
    _ ≤ dist g f * (‖x‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
    _ < (ε / (‖x‖ + 1)) * (‖x‖ + 1) := mul_lt_mul_of_pos_right hgf (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- The concave conical subcone `ConicalFun.concaveSet V` is closed in `ConicalFun V`. -/
theorem isClosed_concaveSet : IsClosed (concaveSet V) := by
  have heq : concaveSet V =
      ⋂ (x : V) (y : V) (a : {a : ℝ // 0 ≤ a}) (b : {b : ℝ // 0 ≤ b}) (_ : a.1 + b.1 = 1),
        {f : ConicalFun V | a.1 * f x + b.1 * f y ≤ f (a.1 • x + b.1 • y)} := by
    ext f; simp only [mem_concaveSet_iff, mem_iInter, mem_ofPred_eq, Subtype.forall]
    exact ⟨fun hf x y a ha b hb hab ↦ by
        simpa [smul_eq_mul] using hf.2 (mem_univ x) (mem_univ y) ha hb hab,
      fun h ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
        simpa [smul_eq_mul] using h x y a ha b hb hab⟩⟩
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun a ↦
    isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦
      isClosed_le ((continuous_const.mul (continuous_eval x)).add
        (continuous_const.mul (continuous_eval y))) (continuous_eval (a.1 • x + b.1 • y))

/-- The zero conical function is concave. -/
theorem zero_mem_concaveSet : (0 : ConicalFun V) ∈ concaveSet V := concaveOn_const 0 convex_univ

/-- The concave conical subcone is closed under addition. -/
theorem add_mem_concaveSet {f g : ConicalFun V}
    (hf : f ∈ concaveSet V) (hg : g ∈ concaveSet V) : f + g ∈ concaveSet V := hf.add hg

/-- The concave conical subcone is closed under nonnegative scalar multiplication. -/
theorem smul_mem_concaveSet {c : ℝ} (hc : 0 ≤ c) {f : ConicalFun V} (hf : f ∈ concaveSet V) :
    c • f ∈ concaveSet V := hf.smul hc

/-- The concave conical subcone is convex. -/
theorem convex_concaveSet : Convex ℝ (concaveSet V) := fun _ hf _ hg _ _ ha hb _ ↦
  add_mem_concaveSet (smul_mem_concaveSet ha hf) (smul_mem_concaveSet hb hg)

/-- The concave conical subcone is closed under pointwise minimum. -/
theorem inf_mem_concaveSet {f g : ConicalFun V}
    (hf : f ∈ concaveSet V) (hg : g ∈ concaveSet V) : f.inf g ∈ concaveSet V := hf.inf hg

end ConcaveSet

end ConicalFun

/-! ### Linear-growth weighted Banach space `LinearGrowthFun V` -/

/-- A continuous function `g : V → ℝ` of linear growth, satisfying `|g x| ≤ C * (1 + ‖x‖)` for
some constant `C : ℝ`. -/
structure LinearGrowthFun (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- The underlying real-valued function on `V`. -/
  toFun : V → ℝ
  /-- Continuity of `toFun`. -/
  continuous_toFun : Continuous toFun
  /-- Existence of a linear-growth bound `|toFun x| ≤ C * (1 + ‖x‖)`. -/
  exists_bound' : ∃ C : ℝ, ∀ x : V, |toFun x| ≤ C * (1 + ‖x‖)

namespace LinearGrowthFun

section Basic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Function-like coercion for `LinearGrowthFun V`. -/
instance instFunLike : FunLike (LinearGrowthFun V) V ℝ where
  coe g := g.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `LinearGrowthFun V`. -/
@[ext] theorem ext {f g : LinearGrowthFun V} (h : ∀ x : V, f x = g x) : f = g := DFunLike.ext f g h

@[simp] theorem coe_mk (g : V → ℝ) (hc : Continuous g)
    (hb : ∃ C : ℝ, ∀ x : V, |g x| ≤ C * (1 + ‖x‖)) :
    ((⟨g, hc, hb⟩ : LinearGrowthFun V) : V → ℝ) = g := (rfl)

/-- Every `g : LinearGrowthFun V` is continuous on `V`. -/
theorem continuous (g : LinearGrowthFun V) : Continuous g := g.continuous_toFun

/-- Zero linear-growth function. -/
instance instZero : Zero (LinearGrowthFun V) := ⟨⟨0, continuous_const, ⟨0, fun _ ↦ by simp⟩⟩⟩

/-- Pointwise sum of linear-growth functions. -/
instance instAdd : Add (LinearGrowthFun V) where
  add f g := ⟨fun x ↦ f.toFun x + g.toFun x, f.continuous.add g.continuous,
    let ⟨Cf, hCf⟩ := f.exists_bound'; let ⟨Cg, hCg⟩ := g.exists_bound'
    ⟨Cf + Cg, fun x ↦ (abs_add_le _ _).trans (by linarith [hCf x, hCg x])⟩⟩

/-- Pointwise negation of a linear-growth function. -/
instance instNeg : Neg (LinearGrowthFun V) where
  neg f := ⟨fun x ↦ -f.toFun x, f.continuous.neg,
    let ⟨Cf, hCf⟩ := f.exists_bound'; ⟨Cf, fun x ↦ by simpa [abs_neg] using hCf x⟩⟩

/-- Pointwise difference of linear-growth functions. -/
instance instSub : Sub (LinearGrowthFun V) where
  sub f g := ⟨fun x ↦ f.toFun x - g.toFun x, f.continuous.sub g.continuous,
    let ⟨Cf, hCf⟩ := f.exists_bound'; let ⟨Cg, hCg⟩ := g.exists_bound'
    ⟨Cf + Cg, fun x ↦ (abs_sub _ _).trans (by linarith [hCf x, hCg x])⟩⟩

/-- Scalar multiplication on `LinearGrowthFun V` by real numbers. -/
instance instSMulReal : SMul ℝ (LinearGrowthFun V) where
  smul a f := ⟨fun x ↦ a * f.toFun x, continuous_const.mul f.continuous,
    let ⟨Cf, hCf⟩ := f.exists_bound'
    ⟨|a| * max Cf 0, fun x ↦ by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((hCf x).trans (mul_le_mul_of_nonneg_right (le_max_left Cf 0) (by positivity)))
        (abs_nonneg a)⟩⟩

@[simp] theorem zero_apply (x : V) : (0 : LinearGrowthFun V) x = 0 := (rfl)

@[simp] theorem add_apply (f g : LinearGrowthFun V) (x : V) : (f + g) x = f x + g x := (rfl)

@[simp] theorem neg_apply (f : LinearGrowthFun V) (x : V) : (-f) x = -f x := (rfl)

@[simp] theorem sub_apply (f g : LinearGrowthFun V) (x : V) : (f - g) x = f x - g x := (rfl)

@[simp] theorem smul_apply (a : ℝ) (f : LinearGrowthFun V) (x : V) : (a • f) x = a * f x := (rfl)

/-- Additive commutative group structure on `LinearGrowthFun V`. -/
instance instAddCommGroup : AddCommGroup (LinearGrowthFun V) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Real vector space structure on `LinearGrowthFun V`. -/
instance instModule : Module ℝ (LinearGrowthFun V) where
  one_smul _ := ext fun _ ↦ one_mul _
  mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _
  smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _
  zero_smul _ := ext fun _ ↦ zero_mul _

/-- Normed additive commutative group structure on `LinearGrowthFun V` with weighted norm
`‖g‖ = sInf {C ≥ 0 | ∀ x, |g x| ≤ C * (1 + ‖x‖)}`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (LinearGrowthFun V) :=
  let _ : Norm (LinearGrowthFun V) :=
    ⟨fun g ↦ sInf {C : ℝ | 0 ≤ C ∧ ∀ x : V, |g.toFun x| ≤ C * (1 + ‖x‖)}⟩
  NormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg := fun g ↦ by exact sInf_weighted_nonneg _ g.toFun
      norm_smul := fun c g ↦ by
        rw [Real.norm_eq_abs]
        exact sInf_weighted_smul (fun x : V ↦ by positivity) g.exists_bound' c
      norm_triangle := fun f g ↦ by
        exact sInf_weighted_add_le (fun x : V ↦ by positivity) f.exists_bound' g.exists_bound'
      norm_eq_zero_iff := fun g ↦ by
        change sInf {C : ℝ | 0 ≤ C ∧ ∀ x : V, |g.toFun x| ≤ C * (1 + ‖x‖)} = 0 ↔ g = 0
        rw [sInf_weighted_eq_zero_iff (fun x : V ↦ by positivity) g.exists_bound']
        exact ⟨fun h ↦ ext h, fun h x ↦ by rw [h]; rfl⟩ }

/-- Real normed space structure on `LinearGrowthFun V`. -/
instance instNormedSpace : NormedSpace ℝ (LinearGrowthFun V) :=
  { instModule with
    norm_smul_le := fun c g ↦ le_of_eq <| by
      rw [Real.norm_eq_abs]
      exact sInf_weighted_smul (fun x : V ↦ by positivity) g.exists_bound' c }

/-- Defining infimum formula for the weighted norm on `LinearGrowthFun V`. -/
theorem norm_def (g : LinearGrowthFun V) :
    ‖g‖ = sInf {C : ℝ | 0 ≤ C ∧ ∀ x : V, |g x| ≤ C * (1 + ‖x‖)} := (rfl)

/-- Pointwise weighted norm bound `|g x| ≤ ‖g‖ * (1 + ‖x‖)` for every `g : LinearGrowthFun V`. -/
theorem abs_apply_le_norm_mul (g : LinearGrowthFun V) (x : V) : |g x| ≤ ‖g‖ * (1 + ‖x‖) :=
  abs_apply_le_sInf_weighted_mul (fun y : V ↦ by positivity) g.exists_bound' x

/-- Characterization of norm upper bounds `‖g‖ ≤ C` for `0 ≤ C` on `LinearGrowthFun V`. -/
theorem norm_le_iff {g : LinearGrowthFun V} {C : ℝ} (hC : 0 ≤ C) :
    ‖g‖ ≤ C ↔ ∀ x : V, |g x| ≤ C * (1 + ‖x‖) :=
  sInf_weighted_le_iff (fun y : V ↦ by positivity) g.exists_bound' hC

/-- `LinearGrowthFun V` is a Banach space. -/
instance instCompleteSpace : CompleteSpace (LinearGrowthFun V) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨g, _, hunif⟩ := cauchy_weighted_limit sub_apply
    (fun x : V ↦ add_nonneg zero_le_one (norm_nonneg x)) abs_apply_le_norm_mul hu
  have hg_cont : Continuous g :=
    continuous_of_weighted_approx (continuous_const.add continuous_norm)
      (fun x : V ↦ add_nonneg zero_le_one (norm_nonneg x)) (fun n ↦ (u n).continuous) hunif
  obtain ⟨N₀, hN₀⟩ := hunif 1 zero_lt_one
  have hg_bd : ∃ C : ℝ, ∀ x : V, |g x| ≤ C * (1 + ‖x‖) := ⟨‖u N₀‖ + 1, fun x ↦ by
    have htri : |g x| ≤ |g x - u N₀ x| + |u N₀ x| := by
      simpa [sub_add_cancel] using abs_add_le (g x - u N₀ x) (u N₀ x)
    linarith [hN₀ N₀ le_rfl x, (u N₀).abs_apply_le_norm_mul x]⟩
  let gFun : LinearGrowthFun V := ⟨g, hg_cont, hg_bd⟩
  refine ⟨gFun, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖u n - gFun‖ ≤ ε / 2 := (norm_le_iff (half_pos hε).le).2 fun x ↦ by
    simpa [sub_apply, abs_sub_comm, gFun] using hN n hn x
  linarith

/-- Every globally Lipschitz function `g : V → ℝ` belongs to `LinearGrowthFun V`. -/
def ofLipschitzWith {K : NNReal} {g : V → ℝ} (hg : LipschitzWith K g) : LinearGrowthFun V :=
  ⟨g, hg.continuous, ⟨max |g 0| (K : ℝ), fun x ↦ by
    have hlip : |g x - g 0| ≤ (K : ℝ) * ‖x‖ := by
      simpa [Real.dist_eq, dist_zero_right] using hg.dist_le_mul x 0
    have h1 : |g x| ≤ |g 0| + |g x - g 0| := by
      simpa [sub_add_cancel] using (abs_add_le (g x - g 0) (g 0)).trans_eq (add_comm _ _)
    have hK := mul_le_mul_of_nonneg_right (le_max_right |g 0| (K : ℝ)) (norm_nonneg x)
    linarith [le_max_left |g 0| (K : ℝ)]⟩⟩

@[simp] theorem ofLipschitzWith_apply {K : NNReal} {g : V → ℝ} (hg : LipschitzWith K g) (x : V) :
    ofLipschitzWith hg x = g x := (rfl)

/-- Pointwise minimum of two linear-growth functions. -/
def inf (f g : LinearGrowthFun V) : LinearGrowthFun V :=
  ⟨fun x ↦ min (f x) (g x), f.continuous.min g.continuous, ⟨max ‖f‖ ‖g‖, fun x ↦
    abs_min_le_weighted (by positivity) (f.abs_apply_le_norm_mul x) (g.abs_apply_le_norm_mul x)⟩⟩

/-- Pointwise maximum of two linear-growth functions. -/
def sup (f g : LinearGrowthFun V) : LinearGrowthFun V :=
  ⟨fun x ↦ max (f x) (g x), f.continuous.max g.continuous, ⟨max ‖f‖ ‖g‖, fun x ↦
    abs_max_le_weighted (by positivity) (f.abs_apply_le_norm_mul x) (g.abs_apply_le_norm_mul x)⟩⟩

/-- Constant function in `LinearGrowthFun V`. -/
def const (c : ℝ) : LinearGrowthFun V :=
  ⟨fun _ ↦ c, continuous_const, ⟨|c|, fun x ↦ by
    simpa using mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + ‖x‖ by linarith [norm_nonneg x])
      (abs_nonneg c)⟩⟩

@[simp] theorem inf_apply (f g : LinearGrowthFun V) (x : V) : f.inf g x = min (f x) (g x) := (rfl)

@[simp] theorem sup_apply (f g : LinearGrowthFun V) (x : V) : f.sup g x = max (f x) (g x) := (rfl)

@[simp] theorem const_apply (c : ℝ) (x : V) : (const c : LinearGrowthFun V) x = c := (rfl)

/-- The norm of a constant function `LinearGrowthFun.const c` equals `|c|`. -/
@[simp] theorem norm_const (c : ℝ) : ‖(const c : LinearGrowthFun V)‖ = |c| := by
  refine le_antisymm ((norm_le_iff (abs_nonneg c)).2 fun x ↦ ?_) ?_
  · simpa using mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + ‖x‖ by linarith [norm_nonneg x])
      (abs_nonneg c)
  · simpa using (const c : LinearGrowthFun V).abs_apply_le_norm_mul 0

end Basic

end LinearGrowthFun

namespace ConicalFun

section Embedding

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Canonical coercion of a conical function into `LinearGrowthFun V`. -/
def toLinearGrowth (f : ConicalFun V) : LinearGrowthFun V :=
  ⟨f, f.continuous, ⟨‖f‖, fun x ↦
    (f.abs_apply_le_norm_mul x).trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg f))⟩⟩

@[simp] theorem toLinearGrowth_apply (f : ConicalFun V) (x : V) : f.toLinearGrowth x = f x := (rfl)

/-- The inclusion `ConicalFun V → LinearGrowthFun V` is contractive. -/
theorem norm_toLinearGrowth_le (f : ConicalFun V) : ‖f.toLinearGrowth‖ ≤ ‖f‖ :=
  (LinearGrowthFun.norm_le_iff (norm_nonneg f)).2 fun x ↦
    (f.abs_apply_le_norm_mul x).trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg f))

/-- The canonical continuous linear embedding `ConicalFun V →L[ℝ] LinearGrowthFun V`. -/
def toLinearGrowthCLM : ConicalFun V →L[ℝ] LinearGrowthFun V :=
  LinearMap.mkContinuous
    { toFun := toLinearGrowth
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by change ‖f.toLinearGrowth‖ ≤ 1 * ‖f‖; rw [one_mul]; exact norm_toLinearGrowth_le f)

@[simp] theorem toLinearGrowthCLM_apply (f : ConicalFun V) (x : V) :
    toLinearGrowthCLM f x = f x := (rfl)

/-- The canonical embedding `ConicalFun.toLinearGrowthCLM` has operator norm at most `1`. -/
theorem norm_toLinearGrowthCLM_le : ‖(toLinearGrowthCLM (V := V))‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end Embedding

end ConicalFun

/-! ### Concave recession function, global Lipschitzness, and Dini sublinearity -/

section ConcaveRecession

/-- The *concave recession function* of `f : V → ℝ` at `x : V`, defined as the infimum of forward
ray difference quotients `(f (t • x) - f 0) / t` over `t > 0`. -/
def concaveRecession {V : Type*} [Zero V] [SMul ℝ V] (f : V → ℝ) (x : V) : ℝ :=
  ⨅ t : Set.Ioi (0 : ℝ), (f (t.1 • x) - f 0) / t.1

/-- Defining infimum formula of `concaveRecession`. -/
theorem concaveRecession_def {V : Type*} [Zero V] [SMul ℝ V] (f : V → ℝ) (x : V) :
    concaveRecession f x = ⨅ t : Set.Ioi (0 : ℝ), (f (t.1 • x) - f 0) / t.1 := (rfl)

/-- Adding a constant does not change `concaveRecession`. -/
@[simp] theorem concaveRecession_add_const {V : Type*} [Zero V] [SMul ℝ V] (f : V → ℝ) (c : ℝ) :
    concaveRecession (fun x ↦ f x + c) = concaveRecession f := by
  ext x; simp only [concaveRecession_def, add_sub_add_right_eq_sub]

/-- At the origin, `concaveRecession f 0 = 0`. -/
@[simp] theorem concaveRecession_zero {V : Type*} [AddCommMonoid V] [Module ℝ V] (f : V → ℝ) :
    concaveRecession f 0 = 0 := by
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩; simp [concaveRecession_def]

/-- Positive homogeneity of `concaveRecession` for nonnegative scalars. -/
theorem concaveRecession_smul_of_nonneg {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (f : V → ℝ) {c : ℝ} (hc : 0 ≤ c) (x : V) :
    concaveRecession f (c • x) = c * concaveRecession f x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rw [concaveRecession_def, concaveRecession_def, Real.mul_iInf_of_nonneg hc]
    let e : Set.Ioi (0 : ℝ) ≃ Set.Ioi (0 : ℝ) :=
      { toFun := fun t ↦ ⟨t.1 / c, div_pos t.2 hc_pos⟩
        invFun := fun s ↦ ⟨s.1 * c, mul_pos s.2 hc_pos⟩
        left_inv := fun t ↦ Subtype.ext (div_mul_cancel₀ t.1 hc_pos.ne')
        right_inv := fun s ↦ Subtype.ext (mul_div_cancel_right₀ s.1 hc_pos.ne') }
    rw [← e.iInf_comp]; congr 1; ext t
    change (f ((t.1 / c) • (c • x)) - f 0) / (t.1 / c) = c * ((f (t.1 • x) - f 0) / t.1)
    rw [smul_smul, div_mul_cancel₀ t.1 hc_pos.ne']; field_simp [t.2.ne', hc_pos.ne']

/-- For a positively homogeneous function `f`, `concaveRecession f = f`. -/
theorem concaveRecession_of_conical {V : Type*} [AddCommMonoid V] [Module ℝ V] {f : V → ℝ}
    (hhom : ∀ {c : ℝ}, 0 ≤ c → ∀ x : V, f (c • x) = c * f x) : concaveRecession f = f := by
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  have hf0 : f 0 = 0 := by simpa using hhom (le_refl (0 : ℝ)) 0
  ext x; rw [concaveRecession_def]
  have hconst : (fun t : Set.Ioi (0 : ℝ) ↦ (f (t.1 • x) - f 0) / t.1) = fun _ ↦ f x := by
    ext t; rw [hhom t.2.le x, hf0, sub_zero, mul_div_cancel_left₀ _ t.2.ne']
  rw [hconst, ciInf_const]

/-- For a globally concave function `f`, the ray difference quotient `t ↦ (f (t • x) - f 0) / t`
is antitone on `(0, ∞)`. -/
theorem antitoneOn_concaveRecessionQuotient {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {f : V → ℝ} (hf : ConcaveOn ℝ Set.univ f) (x : V) :
    AntitoneOn (fun t : ℝ ↦ (f (t • x) - f 0) / t) (Set.Ioi 0) := by
  intro s hs t ht hst; dsimp only
  have hs_pos : 0 < s := hs; have ht_pos : 0 < t := ht
  have hcomb : s • x = (1 - s / t) • (0 : V) + (s / t) • (t • x) := by
    rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ s ht_pos.ne']
  have hle := hf.2 (mem_univ (0 : V)) (mem_univ (t • x))
    (sub_nonneg.2 ((div_le_one ht_pos).2 hst)) (div_nonneg hs_pos.le ht_pos.le)
    (sub_add_cancel 1 (s / t))
  rw [← hcomb] at hle; simp only [smul_eq_mul] at hle
  have hmul := div_le_div_of_nonneg_right (show (s / t) * (f (t • x) - f 0) ≤ f (s • x) - f 0 by
    linarith) hs_pos.le
  rwa [show (s / t) * (f (t • x) - f 0) / s = (f (t • x) - f 0) / t by
    field_simp [hs_pos.ne', ht_pos.ne']] at hmul

/-- Lower-boundedness of ray difference quotients for a concave function bounded below linearly. -/
theorem bddBelow_range_concaveRecessionQuotient {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ}
    (hf : ConcaveOn ℝ Set.univ f) (hbd : ∃ C : ℝ, ∀ y : V, -C * (1 + ‖y‖) ≤ f y) (x : V) :
    BddBelow (Set.range fun t : Set.Ioi (0 : ℝ) ↦ (f (t.1 • x) - f 0) / t.1) := by
  obtain ⟨C, hC⟩ := hbd; set C' : ℝ := max C 0
  have hC' : ∀ y : V, -C' * (1 + ‖y‖) ≤ f y := fun y ↦
    (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left C 0)) (by positivity)).trans (hC y)
  have hge_one : ∀ t : ℝ, 1 ≤ t → -(C' + |f 0|) - C' * ‖x‖ ≤ (f (t • x) - f 0) / t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hft := hC' (t • x); rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at hft
    rw [le_div_iff₀ ht_pos]; have : 0 ≤ C' + |f 0| := by positivity
    nlinarith [le_abs_self (f 0)]
  refine ⟨-(C' + |f 0|) - C' * ‖x‖, ?_⟩
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  rcases le_or_gt 1 t with h1t | ht1
  · exact hge_one t h1t
  · exact (hge_one 1 le_rfl).trans (antitoneOn_concaveRecessionQuotient hf x ht zero_lt_one ht1.le)

/-- For a globally concave function bounded below linearly, the forward ray difference quotient
`(f (t • x) - f 0) / t` converges to `concaveRecession f x` as `t → +∞`. -/
theorem tendsto_concaveRecessionQuotient {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hbd : ∃ C : ℝ, ∀ y : V, -C * (1 + ‖y‖) ≤ f y) (x : V) :
    Tendsto (fun t : ℝ ↦ (f (t • x) - f 0) / t) atTop (𝓝 (concaveRecession f x)) := by
  have hanti := antitoneOn_concaveRecessionQuotient hf x
  have hbdd := bddBelow_range_concaveRecessionQuotient hf hbd x
  rw [Metric.tendsto_atTop]; intro ε hε
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  obtain ⟨⟨T, hT_pos⟩, hT⟩ := exists_lt_of_ciInf_lt (show concaveRecession f x <
    concaveRecession f x + ε by linarith)
  refine ⟨T, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le hT_pos ht
  have hge : concaveRecession f x ≤ (f (t • x) - f 0) / t := ciInf_le hbdd ⟨t, ht_pos⟩
  have hle : (f (t • x) - f 0) / t ≤ (f (T • x) - f 0) / T := hanti hT_pos ht_pos ht
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hge)]; linarith

/-- Least-singularity lower bound: for any function `f` whose ray quotients at `x` are bounded
below, `f 0 ≤ f x - concaveRecession f x`. -/
theorem le_sub_concaveRecession {V : Type*} [AddCommMonoid V] [Module ℝ V] {f : V → ℝ} {x : V}
    (hbdd : BddBelow (Set.range fun t : Set.Ioi (0 : ℝ) ↦ (f (t.1 • x) - f 0) / t.1)) :
    f 0 ≤ f x - concaveRecession f x := by
  have hle : concaveRecession f x ≤ (f ((1 : ℝ) • x) - f 0) / 1 := ciInf_le hbdd ⟨1, zero_lt_one⟩
  rw [one_smul, div_one] at hle; linarith

/-- The concave recession function of a concave function bounded below linearly is globally
concave. -/
theorem concaveOn_concaveRecession {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hbd : ∃ C : ℝ, ∀ y : V, -C * (1 + ‖y‖) ≤ f y) :
    ConcaveOn ℝ Set.univ (concaveRecession f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hlim_l := ((tendsto_concaveRecessionQuotient hf hbd x).const_mul a).add
    ((tendsto_concaveRecessionQuotient hf hbd y).const_mul b)
  refine le_of_tendsto_of_tendsto hlim_l
    (tendsto_concaveRecessionQuotient hf hbd (a • x + b • y)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hconv := hf.2 (mem_univ (t • x)) (mem_univ (t • y)) ha hb hab
  simp only [smul_eq_mul] at hconv
  rw [show a • (t • x) + b • (t • y) = t • (a • x + b • y) by
    rw [smul_add, smul_comm, smul_comm b t y]] at hconv
  have hnum : a * (f (t • x) - f 0) + b * (f (t • y) - f 0) ≤ f (t • (a • x + b • y)) - f 0 := by
    have : a * f 0 + b * f 0 = f 0 := by rw [← add_mul, hab, one_mul]
    linarith
  have hdiv := div_le_div_of_nonneg_right hnum ht.le
  rwa [show (a * (f (t • x) - f 0) + b * (f (t • y) - f 0)) / t =
      a * ((f (t • x) - f 0) / t) + b * ((f (t • y) - f 0) / t) by ring] at hdiv

/-- Basepoint-independent incremental lower bound for continuous concave functions bounded below
linearly: `concaveRecession f u ≤ f (x + u) - f x` for all `x, u : V`. -/
theorem concaveRecession_le_sub_of_concave {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} (hf : ConcaveOn ℝ Set.univ f) (hcont : Continuous f)
    (hbd : ∃ C : ℝ, ∀ y : V, -C * (1 + ‖y‖) ≤ f y) (x u : V) :
    concaveRecession f u ≤ f (x + u) - f x := by
  have h1m : Tendsto (fun t : ℝ ↦ 1 - 1 / t) atTop (𝓝 (1 : ℝ)) := by
    have h0 : Tendsto (fun t : ℝ ↦ (1 : ℝ) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using tendsto_const_nhds.sub h0
  have hinv : Tendsto (fun t : ℝ ↦ (1 - 1 / t)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa using h1m.inv₀ one_ne_zero
  have hf_shift : Tendsto (fun t : ℝ ↦ f ((1 - 1 / t)⁻¹ • x)) atTop (𝓝 (f x)) := by
    have hsm : Tendsto (fun t : ℝ ↦ (1 - 1 / t)⁻¹ • x) atTop (𝓝 ((1 : ℝ) • x)) :=
      hinv.smul_const x
    rw [one_smul] at hsm; exact (hcont.tendsto x).comp hsm
  have hf_rec : Tendsto (fun t : ℝ ↦ f (t • u) / t) atTop (𝓝 (concaveRecession f u)) := by
    have hsum := (tendsto_concaveRecessionQuotient hf hbd u).add
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun t : ℝ ↦ f 0 / t) atTop (𝓝 0))
    rw [add_zero] at hsum; refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; field_simp [ht.ne']; ring
  have hlhs : Tendsto (fun t : ℝ ↦ (1 - 1 / t) * f ((1 - 1 / t)⁻¹ • x) + f (t • u) / t)
      atTop (𝓝 (f x + concaveRecession f u)) := by simpa using (h1m.mul hf_shift).add hf_rec
  have hle : f x + concaveRecession f u ≤ f (x + u) := by
    refine le_of_tendsto hlhs ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    have h1m_pos : 0 < 1 - 1 / t := sub_pos.2 ((div_lt_one ht_pos).2 ht)
    have hcomb : (1 - 1 / t) • ((1 - 1 / t)⁻¹ • x) + (1 / t) • (t • u) = x + u := by
      rw [smul_smul, mul_inv_cancel₀ h1m_pos.ne', one_smul, smul_smul,
        one_div_mul_cancel ht_pos.ne', one_smul]
    have hconv := hf.2 (mem_univ ((1 - 1 / t)⁻¹ • x)) (mem_univ (t • u))
      h1m_pos.le (div_nonneg zero_le_one ht_pos.le) (sub_add_cancel 1 (1 / t))
    rw [hcomb] at hconv; simpa only [smul_eq_mul, one_div_mul_eq_div] using hconv
  linarith

private lemma LinearGrowthFun.lower_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : LinearGrowthFun V) : ∃ C : ℝ, ∀ y : V, -C * (1 + ‖y‖) ≤ g y :=
  ⟨‖g‖, fun y ↦ by linarith [(abs_le.1 (g.abs_apply_le_norm_mul y)).1]⟩

/-- Lower and upper linear norm bounds for the concave recession function of a concave
`LinearGrowthFun V`. -/
theorem LinearGrowthFun.abs_concaveRecession_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (g : LinearGrowthFun V)
    (hg : ConcaveOn ℝ Set.univ g) (x : V) : |concaveRecession g x| ≤ ‖g‖ * ‖x‖ := by
  have hlim := tendsto_concaveRecessionQuotient hg g.lower_bound x
  have hlow : -(‖g‖ * ‖x‖) ≤ concaveRecession g x := by
    have hlim_l : Tendsto (fun t : ℝ ↦ (-‖g‖ - g 0) / t - ‖g‖ * ‖x‖)
        atTop (𝓝 (-(‖g‖ * ‖x‖))) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id).sub_const (‖g‖ * ‖x‖)
    refine le_of_tendsto_of_tendsto hlim_l hlim ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hgx := (abs_le.1 (g.abs_apply_le_norm_mul (t • x))).1
    rw [norm_smul, Real.norm_of_nonneg ht.le] at hgx
    rw [show (-‖g‖ - g 0) / t - ‖g‖ * ‖x‖ = (-‖g‖ * (1 + t * ‖x‖) - g 0) / t by
      field_simp [ht.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  have hhigh : concaveRecession g x ≤ ‖g‖ * ‖x‖ := by
    have hlim_r : Tendsto (fun t : ℝ ↦ (‖g‖ - g 0) / t + ‖g‖ * ‖x‖)
        atTop (𝓝 (‖g‖ * ‖x‖)) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id).add_const (‖g‖ * ‖x‖)
    refine le_of_tendsto_of_tendsto hlim hlim_r ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hgx := (abs_le.1 (g.abs_apply_le_norm_mul (t • x))).2
    rw [norm_smul, Real.norm_of_nonneg ht.le] at hgx
    rw [show (‖g‖ - g 0) / t + ‖g‖ * ‖x‖ = (‖g‖ * (1 + t * ‖x‖) - g 0) / t by
      field_simp [ht.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  exact abs_le.2 ⟨hlow, hhigh⟩

/-- Every concave `LinearGrowthFun V` is globally `‖g‖`-Lipschitz. -/
theorem LinearGrowthFun.lipschitzWith_of_concave {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (g : LinearGrowthFun V)
    (hg : ConcaveOn ℝ Set.univ g) : LipschitzWith ‖g‖₊ g := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, coe_nnNorm]
  have h1 : concaveRecession g (x - y) ≤ g x - g y := by
    simpa [add_sub_cancel] using
      concaveRecession_le_sub_of_concave hg g.continuous g.lower_bound y (x - y)
  have h2 : concaveRecession g (y - x) ≤ g y - g x := by
    simpa [add_sub_cancel] using
      concaveRecession_le_sub_of_concave hg g.continuous g.lower_bound x (y - x)
  have hb1 := (abs_le.1 (g.abs_concaveRecession_le hg (x - y))).1
  have hb2 := (abs_le.1 (g.abs_concaveRecession_le hg (y - x))).1
  rw [norm_sub_rev] at hb2; exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The concave recession function of a concave `LinearGrowthFun V` is globally `‖g‖`-Lipschitz
and hence defines a bundled `ConicalFun V`. -/
def LinearGrowthFun.recession {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : LinearGrowthFun V) (hg : ConcaveOn ℝ Set.univ g) : ConicalFun V where
  toFun := concaveRecession g
  continuous_toFun := by
    have hconc := concaveOn_concaveRecession hg g.lower_bound
    have hsuper : ∀ u v : V, concaveRecession g u + concaveRecession g v ≤
        concaveRecession g (u + v) := fun u v ↦ by
      have hmid := hconc.2 (mem_univ u) (mem_univ v) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
      simp only [smul_eq_mul] at hmid
      have h2 := concaveRecession_smul_of_nonneg g (by norm_num : (0 : ℝ) ≤ 2)
        ((2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v)
      rw [show (2 : ℝ) • ((2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v) = u + v by
        rw [smul_add, smul_smul, smul_smul]; norm_num] at h2
      linarith
    exact (LipschitzWith.of_dist_le_mul (K := ‖g‖₊) fun u v ↦ by
      rw [Real.dist_eq, dist_eq_norm, coe_nnNorm]
      have h1 : concaveRecession g v + concaveRecession g (u - v) ≤ concaveRecession g u := by
        simpa [add_sub_cancel] using hsuper v (u - v)
      have h2 : concaveRecession g u + concaveRecession g (v - u) ≤ concaveRecession g v := by
        simpa [add_sub_cancel] using hsuper u (v - u)
      have hb1 := (abs_le.1 (g.abs_concaveRecession_le hg (u - v))).1
      have hb2 := (abs_le.1 (g.abs_concaveRecession_le hg (v - u))).1
      rw [norm_sub_rev] at hb2; exact abs_le.2 ⟨by linarith, by linarith⟩).continuous
  map_smul_of_nonneg' hc x := concaveRecession_smul_of_nonneg g hc x
  exists_bound' := ⟨‖g‖, g.abs_concaveRecession_le hg⟩

@[simp] theorem LinearGrowthFun.recession_apply {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (g : LinearGrowthFun V)
    (hg : ConcaveOn ℝ Set.univ g) (x : V) : g.recession hg x = concaveRecession g x := (rfl)

/-- The recession conical function of a concave `LinearGrowthFun V` is contractive in norm. -/
theorem LinearGrowthFun.norm_recession_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : LinearGrowthFun V) (hg : ConcaveOn ℝ Set.univ g) : ‖g.recession hg‖ ≤ ‖g‖ :=
  (ConicalFun.norm_le_iff (norm_nonneg g)).2 (g.abs_concaveRecession_le hg)

/-- **Dini Sublinearity Theorem**: on a finite-dimensional real normed space `V`, every concave
`g : LinearGrowthFun V` is uniformly approximated up to relative error `ε * ‖x‖` by its concave
recession function outside a sufficiently large ball. -/
theorem LinearGrowthFun.exists_abs_sub_concaveRecession_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (g : LinearGrowthFun V) (hg : ConcaveOn ℝ Set.univ g) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ x : V, R ≤ ‖x‖ → |g x - concaveRecession g x| ≤ ε * ‖x‖ := by
  let h : Set.Ioi (0 : ℝ) → V → ℝ := fun t u ↦ (g (t.1 • u) - g 0) / t.1 - concaveRecession g u
  have hh_cont : ∀ t : Set.Ioi (0 : ℝ), Continuous (h t) := fun t ↦
    (((g.continuous.comp (continuous_id.const_smul t.1)).sub continuous_const).div_const t.1).sub
      (g.recession hg).continuous
  let U : Set.Ioi (0 : ℝ) → Set V := fun t ↦ {u : V | h t u < ε / 2}
  have hcover : Metric.sphere (0 : V) 1 ⊆ ⋃ t : Set.Ioi (0 : ℝ), U t := fun u _ ↦ by
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 (tendsto_concaveRecessionQuotient hg g.lower_bound u)
      (ε / 2) (half_pos hε)
    have hev : ∀ᶠ t : ℝ in atTop, (g (t • u) - g 0) / t - concaveRecession g u < ε / 2 := by
      filter_upwards [eventually_ge_atTop T] with t ht
      have := hT t ht; rw [Real.dist_eq] at this; linarith [(abs_lt.1 this).2]
    obtain ⟨t, ht, ht_pos⟩ := (hev.and (eventually_gt_atTop (0 : ℝ))).exists
    exact mem_iUnion.2 ⟨⟨t, ht_pos⟩, ht⟩
  obtain ⟨F, hF⟩ := (isCompact_sphere (0 : V) 1).elim_finite_subcover U
    (fun t ↦ isOpen_lt (hh_cont t) continuous_const) hcover
  set T₁ : ℝ := 1 + ∑ t ∈ F, t.1
  have hT₁_pos : 0 < T₁ := by
    have : 0 ≤ ∑ t ∈ F, t.1 := Finset.sum_nonneg fun t _ ↦ t.2.le
    linarith
  set R : ℝ := max T₁ (2 * |g 0| / ε + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le hT₁_pos (le_max_left _ _)
  refine ⟨R, hR_pos, fun x hx ↦ ?_⟩
  have hnx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR_pos hx
  set u : V := ‖x‖⁻¹ • x
  have hu_sphere : u ∈ Metric.sphere (0 : V) 1 := by
    simp only [Metric.mem_sphere, dist_zero_right, u, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hnx_pos.le), inv_mul_cancel₀ hnx_pos.ne']
  obtain ⟨t, htF, hut⟩ := mem_iUnion₂.1 (hF hu_sphere)
  have ht_le_nx : t.1 ≤ ‖x‖ :=
    (show t.1 ≤ T₁ by linarith [Finset.single_le_sum (fun s _ ↦ s.2.le) htF]).trans
      ((le_max_left _ _).trans hx)
  have hq_le := antitoneOn_concaveRecessionQuotient hg u t.2 hnx_pos ht_le_nx
  have hq_ge : concaveRecession g u ≤ (g (‖x‖ • u) - g 0) / ‖x‖ :=
    ciInf_le (bddBelow_range_concaveRecessionQuotient hg g.lower_bound u) ⟨‖x‖, hnx_pos⟩
  have hhu_nonneg : 0 ≤ (g (‖x‖ • u) - g 0) / ‖x‖ - concaveRecession g u := sub_nonneg.2 hq_ge
  have hhu_lt : (g (‖x‖ • u) - g 0) / ‖x‖ - concaveRecession g u < ε / 2 := by
    have : h t u < ε / 2 := hut; dsimp only [h] at this; linarith
  have hux : ‖x‖ • u = x := by simp only [u, smul_smul, mul_inv_cancel₀ hnx_pos.ne', one_smul]
  have hrec_x : concaveRecession g x = ‖x‖ * concaveRecession g u := by
    simpa [hux] using concaveRecession_smul_of_nonneg g hnx_pos.le u
  have hdiff : g x - concaveRecession g x =
      ‖x‖ * ((g (‖x‖ • u) - g 0) / ‖x‖ - concaveRecession g u) + g 0 := by
    rw [hux, hrec_x]; field_simp [hnx_pos.ne']; ring
  have hg0_le : |g 0| ≤ ε / 2 * ‖x‖ := by
    have h2 : 2 * |g 0| / ε ≤ ‖x‖ := by linarith [(le_max_right T₁ (2 * |g 0| / ε + 1)).trans hx]
    have hmul := mul_le_mul_of_nonneg_left h2 (half_pos hε).le
    have hEq : ε / 2 * (2 * |g 0| / ε) = |g 0| := by field_simp [hε.ne']
    linarith
  rw [hdiff]
  calc |‖x‖ * ((g (‖x‖ • u) - g 0) / ‖x‖ - concaveRecession g u) + g 0|
      ≤ |‖x‖ * ((g (‖x‖ • u) - g 0) / ‖x‖ - concaveRecession g u)| + |g 0| := abs_add_le _ _
    _ = ‖x‖ * ((g (‖x‖ • u) - g 0) / ‖x‖ - concaveRecession g u) + |g 0| := by
        rw [abs_mul, abs_of_nonneg hnx_pos.le, abs_of_nonneg hhu_nonneg]
    _ ≤ ‖x‖ * (ε / 2) + ε / 2 * ‖x‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hhu_lt.le hnx_pos.le) hg0_le
    _ = ε * ‖x‖ := by ring

/-- **Asymptotic perturbation closure of concavity**: if `f + (n + 1)⁻¹ • e` is concave on `V`
for every `n : ℕ`, then `f` is concave on `V`. -/
theorem concaveOn_of_add_inv_mul {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {f e : V → ℝ} (h : ∀ n : ℕ, ConcaveOn ℝ Set.univ (fun x ↦ f x + ((n + 1 : ℝ)⁻¹) * e x)) :
    ConcaveOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hinv0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hpt : ∀ z : V, Tendsto (fun n : ℕ ↦ f z + ((n + 1 : ℝ)⁻¹) * e z) atTop (𝓝 (f z)) :=
    fun z ↦ by simpa using tendsto_const_nhds.add (hinv0.mul_const (e z))
  exact le_of_tendsto_of_tendsto' (((hpt x).const_mul a).add ((hpt y).const_mul b))
    (hpt (a • x + b • y)) fun n ↦ by
      simpa [smul_eq_mul] using (h n).2 (mem_univ x) (mem_univ y) ha hb hab

end ConcaveRecession

/-! ### Local-to-global concavity extrema and Baire closed-cover interiors -/

section LocalMaxAndBaire

/-- A local maximum of a globally concave function is a global maximum. -/
theorem _root_.ConcaveOn.le_of_isLocalMax {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    {f : V → ℝ} {y : V} (hf : ConcaveOn ℝ Set.univ f) (hy : IsLocalMax f y) :
    ∀ x : V, f x ≤ f y :=
  IsMaxOn.of_isLocalMax_of_convex_univ hy hf

/-- If a globally concave function vanishes on a nonempty open set, then it is nonpositive
everywhere. -/
theorem _root_.ConcaveOn.nonpos_of_interior_zero_nonempty {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    {f : V → ℝ} (hf : ConcaveOn ℝ Set.univ f) (hU : (interior {x : V | f x = 0}).Nonempty) :
    ∀ x : V, f x ≤ 0 := by
  obtain ⟨y, hy⟩ := hU
  have hfy : f y = 0 := interior_subset hy
  have hloc : IsLocalMax f y := by
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards [isOpen_interior.mem_nhds hy] with x hx
    rw [show f x = 0 from interior_subset hx, hfy]
  intro x; simpa [hfy] using hf.le_of_isLocalMax hloc x

/-- In a Baire space, if a finite family of closed sets covers the whole space, then the union
of the closures of their interiors also covers the whole space. -/
theorem iUnion_closure_interior_eq_univ_of_baire {X ι : Type*} [TopologicalSpace X]
    [BaireSpace X] [Finite ι] {B : ι → Set X} (hB_closed : ∀ i, IsClosed (B i))
    (hB_cover : ⋃ i, B i = Set.univ) : ⋃ i, closure (interior (B i)) = Set.univ := by
  rw [← closure_iUnion_of_finite]
  exact (dense_iUnion_interior_of_closed hB_closed hB_cover).closure_eq

end LocalMaxAndBaire

/-! ### Compact group orbit-maximum envelope `orbitMax` -/

section OrbitMax

/-- The orbit-maximum envelope `p ↦ sup_{ω ∈ G} f (ω • p)` of a real-valued function under a
group action `G` on `Y`. -/
def orbitMax (G : Type*) {Y : Type*} [Group G] [MulAction G Y] (f : Y → ℝ) (p : Y) : ℝ :=
  sSup ((fun ω : G ↦ f (ω • p)) '' Set.univ)

/-- Defining supremum formula of `orbitMax`. -/
theorem orbitMax_def (G : Type*) {Y : Type*} [Group G] [MulAction G Y] (f : Y → ℝ) (p : Y) :
    orbitMax G f p = sSup ((fun ω : G ↦ f (ω • p)) '' Set.univ) := (rfl)

/-- `orbitMax G f` is `G`-invariant for any group action `G` on `Y`. -/
@[simp] theorem orbitMax_smul (G : Type*) {Y : Type*} [Group G] [MulAction G Y]
    (f : Y → ℝ) (g : G) (p : Y) : orbitMax G f (g • p) = orbitMax G f p := by
  rw [orbitMax_def, orbitMax_def]; congr 1; ext r
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨ω, h⟩ ↦ ⟨ω * g, by rwa [mul_smul]⟩,
    fun ⟨ω, h⟩ ↦ ⟨ω * g⁻¹, by rwa [mul_smul, inv_smul_smul]⟩⟩

/-- Upper bound for `orbitMax`: if `f (g • p) ≤ c` for all `g : G`, then `orbitMax G f p ≤ c`. -/
theorem orbitMax_le (G : Type*) {Y : Type*} [Group G] [MulAction G Y]
    {f : Y → ℝ} {p : Y} {c : ℝ} (h : ∀ g : G, f (g • p) ≤ c) : orbitMax G f p ≤ c := by
  rw [orbitMax_def]
  refine csSup_le ⟨f (1 • p), 1, mem_univ _, rfl⟩ ?_
  rintro _ ⟨g, _, rfl⟩; exact h g

section CompactOrbitMax

variable (G : Type*) {Y : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

private lemma bddAbove_orbit_image {f : Y → ℝ} (hf : Continuous f) (p : Y) :
    BddAbove ((fun ω : G ↦ f (ω • p)) '' Set.univ) :=
  (isCompact_univ.image (hf.comp (continuous_id.smul continuous_const))).bddAbove

/-- For a continuous function under a continuous compact-group action, every orbit value is
bounded above by `orbitMax`. -/
theorem apply_smul_le_orbitMax {f : Y → ℝ} (hf : Continuous f) (g : G) (p : Y) :
    f (g • p) ≤ orbitMax G f p :=
  le_csSup (bddAbove_orbit_image G hf p) ⟨g, mem_univ g, rfl⟩

/-- For a continuous function under a continuous compact-group action, `f p ≤ orbitMax G f p`. -/
theorem le_orbitMax {f : Y → ℝ} (hf : Continuous f) (p : Y) : f p ≤ orbitMax G f p := by
  simpa [one_smul] using apply_smul_le_orbitMax G hf (1 : G) p

/-- Continuity of the compact-group orbit maximum `orbitMax G f` for continuous `f`. -/
theorem continuous_orbitMax {f : Y → ℝ} (hf : Continuous f) : Continuous (orbitMax G f) :=
  isCompact_univ.continuous_sSup (f := fun (p : Y) (ω : G) ↦ f (ω • p))
    (hf.comp (continuous_snd.smul continuous_fst))

/-- Non-expansiveness of `orbitMax` under any `G`-invariant pointwise bound `|f₁ - f₂| ≤ b`. -/
theorem abs_orbitMax_sub_le {f₁ f₂ b : Y → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    {p : Y} (hb : ∀ g : G, b (g • p) = b p)
    (h : ∀ g : G, |f₁ (g • p) - f₂ (g • p)| ≤ b (g • p)) :
    |orbitMax G f₁ p - orbitMax G f₂ p| ≤ b p := by
  have h12 : orbitMax G f₁ p ≤ orbitMax G f₂ p + b p := orbitMax_le G fun g ↦ by
    have hfg := (abs_le.1 (h g)).2; rw [hb g] at hfg
    linarith [apply_smul_le_orbitMax G hf₂ g p]
  have h21 : orbitMax G f₂ p ≤ orbitMax G f₁ p + b p := orbitMax_le G fun g ↦ by
    have hfg := (abs_le.1 (h g)).1; rw [hb g] at hfg
    linarith [apply_smul_le_orbitMax G hf₁ g p]
  exact abs_le.2 ⟨by linarith, by linarith⟩

end CompactOrbitMax

end OrbitMax

/-! ### `[Nontrivial]` witnesses on `ℝ` -/

section Witnesses

/-- Concrete non-vacuity and separation witnesses on `ℝ`:
1. `x ↦ min 0 x` is a concave conical function;
2. `x ↦ |x|` is a conical function that is not concave;
3. `x ↦ -Real.log (1 + Real.exp (-x))` is a concave linear-growth function whose concave
   recession function is `x ↦ min 0 x`. -/
theorem exists_conicalFun_and_linearGrowthFun_witnesses :
    ∃ (f₁ f₂ : ConicalFun ℝ) (g : LinearGrowthFun ℝ),
      (∀ x : ℝ, f₁ x = min 0 x) ∧ f₁ ∈ ConicalFun.concaveSet ℝ ∧
      (∀ x : ℝ, f₂ x = |x|) ∧ f₂ ∉ ConicalFun.concaveSet ℝ ∧
      (∀ x : ℝ, g x = -Real.log (1 + Real.exp (-x))) ∧
      ConcaveOn ℝ Set.univ g ∧
      (∀ x : ℝ, concaveRecession g x = min 0 x) := by
  let f₁ : ConicalFun ℝ :=
    ⟨fun x ↦ min 0 x, continuous_const.min continuous_id,
      fun hc x ↦ by simp only [smul_eq_mul]; rw [mul_min_of_nonneg 0 x hc, mul_zero],
      ⟨1, fun x ↦ by
        simp only [one_mul, Real.norm_eq_abs]
        rcases le_total 0 x with h | h
        · rw [min_eq_left h, abs_zero]; exact abs_nonneg x
        · rw [min_eq_right h]⟩⟩
  have hf₁_conc : f₁ ∈ ConicalFun.concaveSet ℝ :=
    (concaveOn_const 0 convex_univ).inf (concaveOn_id convex_univ)
  let f₂ : ConicalFun ℝ :=
    ⟨fun x ↦ |x|, continuous_abs,
      fun hc x ↦ by simp only [smul_eq_mul, abs_mul, abs_of_nonneg hc],
      ⟨1, fun x ↦ by simp [Real.norm_eq_abs]⟩⟩
  have hf₂_not_conc : f₂ ∉ ConicalFun.concaveSet ℝ := fun hconc ↦ by
    have hmid := hconc.2 (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    simp only [smul_eq_mul, f₂, ConicalFun.coe_mk] at hmid; norm_num at hmid
  have hpos : ∀ x : ℝ, 0 < 1 + Real.exp (-x) := fun x ↦ by positivity
  have hlog2_le : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
  let g : LinearGrowthFun ℝ :=
    ⟨fun x ↦ -Real.log (1 + Real.exp (-x)),
      ((continuous_const.add (Real.continuous_exp.comp continuous_neg)).log
        (fun x ↦ (hpos x).ne')).neg,
      ⟨1, fun x ↦ by
        simp only [one_mul, Real.norm_eq_abs, abs_neg]
        rw [abs_of_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-x)]))]
        rcases le_total 0 x with hx | hx
        · have hle2 := Real.log_le_log (hpos x)
            (show 1 + Real.exp (-x) ≤ 2 by
              linarith [Real.exp_le_one_iff.2 (show -x ≤ 0 by linarith)])
          linarith [abs_nonneg x]
        · have hle2e := Real.log_le_log (hpos x)
            (show 1 + Real.exp (-x) ≤ 2 * Real.exp (-x) by
              linarith [Real.one_le_exp (show 0 ≤ -x by linarith)])
          rw [Real.log_mul (by norm_num) (Real.exp_pos (-x)).ne', Real.log_exp] at hle2e
          rw [abs_of_nonpos hx]; linarith⟩⟩
  have hg_conc : ConcaveOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, g, LinearGrowthFun.coe_mk]
    set A : ℝ := 1 + Real.exp (-x); set B : ℝ := 1 + Real.exp (-y)
    have hA : 0 < A := hpos x; have hB : 0 < B := hpos y
    have hy1 := Real.geom_mean_le_arith_mean2_weighted ha hb
      (div_nonneg zero_le_one hA.le) (div_nonneg zero_le_one hB.le) hab
    have hy2 := Real.geom_mean_le_arith_mean2_weighted ha hb
      (div_nonneg (Real.exp_pos (-x)).le hA.le) (div_nonneg (Real.exp_pos (-y)).le hB.le) hab
    have hsum : (1 / A) ^ a * (1 / B) ^ b + (Real.exp (-x) / A) ^ a * (Real.exp (-y) / B) ^ b ≤
        1 := by
      have hrhs : a * (1 / A) + b * (1 / B) + (a * (Real.exp (-x) / A) + b * (Real.exp (-y) / B)) =
          1 := by
        calc _ = a * ((1 + Real.exp (-x)) / A) + b * ((1 + Real.exp (-y)) / B) := by ring
          _ = a * 1 + b * 1 := by rw [div_self hA.ne', div_self hB.ne']
          _ = 1 := by linarith
      linarith
    have hAB : 0 < A ^ a * B ^ b := mul_pos (Real.rpow_pos_of_pos hA a) (Real.rpow_pos_of_pos hB b)
    have hterm1 : (1 / A) ^ a * (1 / B) ^ b * (A ^ a * B ^ b) = 1 := by
      rw [Real.div_rpow zero_le_one hA.le, Real.div_rpow zero_le_one hB.le,
        Real.one_rpow, Real.one_rpow]
      field_simp [(Real.rpow_pos_of_pos hA a).ne', (Real.rpow_pos_of_pos hB b).ne']
    have hterm2 : (Real.exp (-x) / A) ^ a * (Real.exp (-y) / B) ^ b * (A ^ a * B ^ b) =
        Real.exp (-(a * x + b * y)) := by
      rw [Real.div_rpow (Real.exp_pos (-x)).le hA.le,
        Real.div_rpow (Real.exp_pos (-y)).le hB.le, ← Real.exp_mul, ← Real.exp_mul]
      rw [show Real.exp (-x * a) / A ^ a * (Real.exp (-y * b) / B ^ b) * (A ^ a * B ^ b) =
          Real.exp (-x * a) * Real.exp (-y * b) by
        field_simp [(Real.rpow_pos_of_pos hA a).ne', (Real.rpow_pos_of_pos hB b).ne'],
        ← Real.exp_add]
      congr 1; ring
    have hineq : 1 + Real.exp (-(a * x + b * y)) ≤ A ^ a * B ^ b := by
      have hmul := mul_le_mul_of_nonneg_right hsum hAB.le
      rwa [add_mul, hterm1, hterm2, one_mul] at hmul
    have hlog := Real.log_le_log (hpos (a * x + b * y)) hineq
    rw [Real.log_mul (Real.rpow_pos_of_pos hA a).ne' (Real.rpow_pos_of_pos hB b).ne',
      Real.log_rpow hA, Real.log_rpow hB] at hlog
    linarith
  have hg_rec : ∀ x : ℝ, concaveRecession g x = min 0 x := fun x ↦ by
    have hlim_div : Tendsto (fun t : ℝ ↦ g (t * x) / t) atTop (𝓝 (concaveRecession g x)) := by
      have hsum := (tendsto_concaveRecessionQuotient hg_conc g.lower_bound x).add
        (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun t : ℝ ↦ g 0 / t) atTop (𝓝 0))
      rw [add_zero] at hsum; refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp only [smul_eq_mul]; field_simp [ht.ne']; ring
    have hlim_min : Tendsto (fun t : ℝ ↦ g (t * x) / t) atTop (𝓝 (min 0 x)) := by
      rcases le_total 0 x with hx | hx
      · rw [min_eq_left hx]
        have hlow : Tendsto (fun t : ℝ ↦ -Real.log 2 / t) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have hle2 := Real.log_le_log (hpos (t * x))
            (show 1 + Real.exp (-(t * x)) ≤ 2 by
              linarith [Real.exp_le_one_iff.2 (show -(t * x) ≤ 0 by nlinarith)])
          exact div_le_div_of_nonneg_right (by change -Real.log 2 ≤ -Real.log _; linarith) ht.le
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have hge0 := Real.log_nonneg (show 1 ≤ 1 + Real.exp (-(t * x)) by
            linarith [Real.exp_pos (-(t * x))])
          exact div_nonpos_of_nonpos_of_nonneg (by change -Real.log _ ≤ 0; linarith) ht.le
      · rw [min_eq_right hx]
        have hlow : Tendsto (fun t : ℝ ↦ x + -Real.log 2 / t) atTop (𝓝 x) := by
          have h0 : Tendsto (fun t : ℝ ↦ -Real.log 2 / t) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          simpa using (tendsto_const_nhds (x := x)).add h0
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have h2 := Real.log_le_log (hpos (t * x)) (show 1 + Real.exp (-(t * x)) ≤
            2 * Real.exp (-(t * x)) by linarith [Real.one_le_exp (show 0 ≤ -(t * x) by nlinarith)])
          rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h2
          have hdiv := div_le_div_of_nonneg_right
            (show t * x - Real.log 2 ≤ -Real.log (1 + Real.exp (-(t * x))) by linarith) ht.le
          rwa [show (t * x - Real.log 2) / t = x + -Real.log 2 / t by
            field_simp [ht.ne']; ring] at hdiv
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have h2 := Real.log_le_log (Real.exp_pos (-(t * x)))
            (show Real.exp (-(t * x)) ≤ 1 + Real.exp (-(t * x)) by linarith)
          rw [Real.log_exp] at h2
          have hdiv := div_le_div_of_nonneg_right
            (show -Real.log (1 + Real.exp (-(t * x))) ≤ t * x by linarith) ht.le
          rwa [mul_div_cancel_left₀ x ht.ne'] at hdiv
    exact tendsto_nhds_unique hlim_div hlim_min
  exact ⟨f₁, f₂, g, fun _ ↦ rfl, hf₁_conc, fun _ ↦ rfl, hf₂_not_conc, fun _ ↦ rfl, hg_conc, hg_rec⟩

end Witnesses

end TauCeti
end
end
