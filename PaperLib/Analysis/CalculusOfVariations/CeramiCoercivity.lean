/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.AbstractConvexity.Basic
public import PaperLib.Analysis.CalculusOfVariations.CeramiMountainPass
public import PaperLib.Optimization.BlockCoordinateDescent.Basic

/-!
# Cerami Metric Geometry, Coercivity, and Effective-Domain Penalties

This module develops the quantitative metric geometry, coercivity theory, and penalty
regularization for extended-real functionals with respect to the discrete-chain Cerami metric
(`ceramiSegCost`, `ceramiDist`, `WithCeramiDist`,
`equivWithCeramiDist`, and `IsCeramiSeqAt`), connecting them with extended-real
effective domains (`Convex.effectiveDomain`, `Convex.IsProper`) and bounded sublevel sets
(`Optimization.erealSublevelSet`, `Optimization.HasBoundedSublevels`) under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.CalculusOfVariations.IsCeramiCoercive`: Cerami coercivity of an extended-real
  functional `f : E → EReal`, requiring convergence of `f ∘ equivWithCeramiDist.symm` to
  `𝓝 (⊤ : EReal)` along `Bornology.cobounded (WithCeramiDist E)`.
* `PaperLib.Analysis.CalculusOfVariations.ceramiSegPenalty`,
  `PaperLib.Analysis.CalculusOfVariations.ceramiDistPenalty`: single-step Cerami segment-cost and
  discrete-chain Cerami distance penalties `f x + μ * c(x, x₀)` in `EReal`.

## Main results

* `PaperLib.Analysis.CalculusOfVariations.ceramiSegCost_radialGrowth_logLower_bound`,
  `PaperLib.Analysis.CalculusOfVariations.ceramiSegCost_radialGrowth_logLower_bound_zero`,
  `PaperLib.Analysis.CalculusOfVariations.ceramiDist_radialGrowth_logLower_bound`,
  `PaperLib.Analysis.CalculusOfVariations.ceramiDist_radialGrowth_logLower_bound_zero`,
  `PaperLib.Analysis.CalculusOfVariations.norm_add_one_le_exp_ceramiSegCost`,
  `PaperLib.Analysis.CalculusOfVariations.norm_add_one_le_exp_ceramiDist`: radial logarithmic and
  exponential norm growth bounds.
* `PaperLib.Analysis.CalculusOfVariations.ceramiSegCost_ball_normComparison`,
  `PaperLib.Analysis.CalculusOfVariations.ceramiSegCost_closedBall_zero_normComparison`,
  `PaperLib.Analysis.CalculusOfVariations.ceramiDist_closedBall_normComparison`,
  `PaperLib.Analysis.CalculusOfVariations.ceramiDist_closedBall_zero_normComparison`,
  `PaperLib.Analysis.CalculusOfVariations.withCeramiDist_closedBall_subset_norm`,
  `PaperLib.Analysis.CalculusOfVariations.norm_closedBall_subset_withCeramiDist`,
  `PaperLib.Analysis.CalculusOfVariations.isBounded_image_equivWithCeramiDist_iff`: local
  bi-Lipschitz norm comparisons on closed balls and bornological equivalence between `E` and
  `WithCeramiDist E`.
* `PaperLib.Analysis.CalculusOfVariations.erealSublevelSet_subset_convexEffectiveDomain`,
  `PaperLib.Analysis.CalculusOfVariations.erealSublevelSet_coe`,
  `PaperLib.Analysis.CalculusOfVariations.hasBoundedSublevels_iff_tendsto_cobounded`,
  `PaperLib.Analysis.CalculusOfVariations.hasBoundedSublevels_iff_forall_norm_le`: extended-real
  sublevel inclusion, cobounded convergence, and norm-threshold coercivity characterizations.
* `PaperLib.Analysis.CalculusOfVariations.isCeramiCoercive_def`,
  `PaperLib.Analysis.CalculusOfVariations.isCeramiCoercive_iff`,
  `PaperLib.Analysis.CalculusOfVariations.isCeramiCoercive_iff_at_zero`,
  `PaperLib.Analysis.CalculusOfVariations.isCeramiCoercive_iff_hasBoundedSublevels`,
  `PaperLib.Analysis.CalculusOfVariations.isCeramiCoercive_iff_tendsto_cobounded`,
  `PaperLib.Analysis.CalculusOfVariations.isCeramiCoercive_isBounded_erealSublevelSet`,
  `PaperLib.Analysis.CalculusOfVariations.isCeramiCoercive_isProper_of_neBot`,
  `PaperLib.Analysis.CalculusOfVariations.isCeramiCoercive_isProper`,
  `PaperLib.Analysis.CalculusOfVariations.isCeramiCoercive_mono`,
  `PaperLib.Analysis.CalculusOfVariations.isCeramiCoercive_isBounded_range_of_isCeramiSeqAt`:
  equivalence of Cerami coercivity with `Optimization.HasBoundedSublevels`, properness,
  monotonicity, and norm-boundedness of Cerami sequences.
* `PaperLib.Analysis.CalculusOfVariations.ceramiSegPenalty_def`,
  `PaperLib.Analysis.CalculusOfVariations.ceramiSegPenalty_apply`,
  `PaperLib.Analysis.CalculusOfVariations.effectiveDomain_ceramiSegPenalty`,
  `PaperLib.Analysis.CalculusOfVariations.isProper_ceramiSegPenalty_iff`,
  `PaperLib.Analysis.CalculusOfVariations.ceramiDistPenalty_def`,
  `PaperLib.Analysis.CalculusOfVariations.ceramiDistPenalty_apply`,
  `PaperLib.Analysis.CalculusOfVariations.effectiveDomain_ceramiDistPenalty`,
  `PaperLib.Analysis.CalculusOfVariations.isProper_ceramiDistPenalty_iff`,
  `PaperLib.Analysis.CalculusOfVariations.ceramiDistPenalty_le_ceramiSegPenalty`,
  `PaperLib.Analysis.CalculusOfVariations.erealSublevelSet_ceramiLogLower_bound`,
  `PaperLib.Analysis.CalculusOfVariations.erealSublevelSet_ceramiSegPenalty_cost_le`,
  `PaperLib.Analysis.CalculusOfVariations.erealSublevelSet_ceramiSegPenalty_log_bound`,
  `PaperLib.Analysis.CalculusOfVariations.erealSublevelSet_ceramiSegPenalty_norm_bound`,
  `PaperLib.Analysis.CalculusOfVariations.erealSublevelSet_ceramiDistPenalty_dist_le`,
  `PaperLib.Analysis.CalculusOfVariations.erealSublevelSet_ceramiDistPenalty_log_bound`,
  `PaperLib.Analysis.CalculusOfVariations.erealSublevelSet_ceramiDistPenalty_norm_bound`,
  `PaperLib.Analysis.CalculusOfVariations.isCeramiCoercive_of_ceramiLogLower`,
  `PaperLib.Analysis.CalculusOfVariations.effectiveDomain_ceramiCoercive_proper`,
  `PaperLib.Analysis.CalculusOfVariations.effectiveDomain_ceramiDistCoercive_proper`,
  `PaperLib.Analysis.CalculusOfVariations.effectiveDomain_comp_equivWithCeramiDist`,
  `PaperLib.Analysis.CalculusOfVariations.isProper_comp_equivWithCeramiDist_iff`,
  `PaperLib.Analysis.CalculusOfVariations.effectiveDomain_comp_equivWithCeramiDist_symm`,
  `PaperLib.Analysis.CalculusOfVariations.isProper_comp_equivWithCeramiDist_symm_iff`:
  effective-domain preservation, quantitative sublevel bounds, Cerami coercivity of penalized
  functionals, and transport under `equivWithCeramiDist`.

## References

* G. Cerami, *Un criterio di esistenza per i punti critici su varietà illimitate*,
  Istit. Lombardo Accad. Sci. Lett. Rend. A **112** (1978), 332–336.
* N. Ghoussoub, *Duality and Perturbation Methods in Critical Point Theory*, Cambridge Tracts
  in Mathematics **107**, Cambridge University Press, 1993, Chapters 1 and 3.
* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series **28**, Princeton University
  Press, Princeton, NJ, 1970, Sections 4 and 7, ISBN 0-691-08069-0.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften **317**, Springer-Verlag, Berlin, 1998, Chapters 1 and 3, ISBN 3-540-62772-3.

## Tags

Cerami metric, coercivity, effective domain, proper functional, sublevel set, variational analysis
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Analysis.CalculusOfVariations

noncomputable section

/-! ### 1. Radial Logarithmic Growth and Closed-Ball Norm Comparisons -/

section CeramiBounds

private lemma norm_add_one_le_exp_of_log_le {E : Type*} [SeminormedAddGroup E]
    {u v : E} {r : ℝ} (hlog : Real.log ((1 + ‖v‖) / (1 + ‖u‖)) ≤ r) :
    1 + ‖v‖ ≤ (1 + ‖u‖) * Real.exp r := by
  have hu : 0 < 1 + ‖u‖ := by linarith [norm_nonneg u]
  have hv : 0 < 1 + ‖v‖ := by linarith [norm_nonneg v]
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (div_pos hv hu)] at hexp
  exact ((div_le_iff₀ hu).mp hexp).trans_eq (mul_comm _ _)

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Radial logarithmic lower bound for the single-step Cerami segment cost:
`Real.log ((1 + ‖v‖) / (1 + ‖u‖)) ≤ ceramiSegCost u v`. -/
theorem ceramiSegCost_radialGrowth_logLower_bound (u v : E) :
    Real.log ((1 + ‖v‖) / (1 + ‖u‖)) ≤ ceramiSegCost u v := by
  have hu : 0 < 1 + ‖u‖ := by linarith [norm_nonneg u]
  have hv : 0 < 1 + ‖v‖ := by linarith [norm_nonneg v]
  rw [Real.log_div hv.ne' hu.ne']
  exact (le_abs_self _).trans <| by
    simpa only [abs_sub_comm] using abs_log_one_add_norm_sub_le_ceramiSegCost u v

/-- Origin specialization of `ceramiSegCost_radialGrowth_logLower_bound`:
`Real.log (1 + ‖v‖) ≤ ceramiSegCost 0 v`. -/
theorem ceramiSegCost_radialGrowth_logLower_bound_zero (v : E) :
    Real.log (1 + ‖v‖) ≤ ceramiSegCost (0 : E) v := by
  simpa only [norm_zero, add_zero, div_one] using
    ceramiSegCost_radialGrowth_logLower_bound (0 : E) v

/-- Radial logarithmic lower bound for the discrete-chain Cerami metric:
`Real.log ((1 + ‖v‖) / (1 + ‖u‖)) ≤ ceramiDist u v`. -/
theorem ceramiDist_radialGrowth_logLower_bound (u v : E) :
    Real.log ((1 + ‖v‖) / (1 + ‖u‖)) ≤ ceramiDist u v := by
  have hu : 0 < 1 + ‖u‖ := by linarith [norm_nonneg u]
  have hv : 0 < 1 + ‖v‖ := by linarith [norm_nonneg v]
  rw [Real.log_div hv.ne' hu.ne']
  exact (le_abs_self _).trans <| by
    simpa only [abs_sub_comm] using abs_log_one_add_norm_sub_le_ceramiDist u v

/-- Origin specialization of `ceramiDist_radialGrowth_logLower_bound`:
`Real.log (1 + ‖v‖) ≤ ceramiDist 0 v`. -/
theorem ceramiDist_radialGrowth_logLower_bound_zero (v : E) :
    Real.log (1 + ‖v‖) ≤ ceramiDist (0 : E) v := by
  simpa only [norm_zero, add_zero, div_one] using
    ceramiDist_radialGrowth_logLower_bound (0 : E) v

/-- Exponential norm growth control from `ceramiSegCost`:
`1 + ‖v‖ ≤ (1 + ‖u‖) * Real.exp (ceramiSegCost u v)`. -/
theorem norm_add_one_le_exp_ceramiSegCost (u v : E) :
    1 + ‖v‖ ≤ (1 + ‖u‖) * Real.exp (ceramiSegCost u v) :=
  norm_add_one_le_exp_of_log_le (ceramiSegCost_radialGrowth_logLower_bound u v)

/-- Exponential norm growth control from `ceramiDist`:
`1 + ‖v‖ ≤ (1 + ‖u‖) * Real.exp (ceramiDist u v)`. -/
theorem norm_add_one_le_exp_ceramiDist (u v : E) :
    1 + ‖v‖ ≤ (1 + ‖u‖) * Real.exp (ceramiDist u v) :=
  norm_add_one_le_exp_of_log_le (ceramiDist_radialGrowth_logLower_bound u v)

private lemma norm_le_add_of_mem_closedBall {x₀ u : E} {R : ℝ}
    (hu : u ∈ Metric.closedBall x₀ R) : ‖u‖ ≤ ‖x₀‖ + R := by
  have h := Metric.mem_closedBall.mp hu
  rw [dist_eq_norm] at h
  calc ‖u‖ = ‖(u - x₀) + x₀‖ := by rw [sub_add_cancel]
  _ ≤ ‖u - x₀‖ + ‖x₀‖ := norm_add_le _ _
  _ ≤ R + ‖x₀‖ := add_le_add h le_rfl
  _ = ‖x₀‖ + R := add_comm _ _

/-- Two-sided norm comparison for `ceramiSegCost` on any closed norm ball
`Metric.closedBall x₀ R`. -/
theorem ceramiSegCost_ball_normComparison {x₀ u v : E} {R : ℝ}
    (hu : u ∈ Metric.closedBall x₀ R) (hv : v ∈ Metric.closedBall x₀ R) :
    ‖u - v‖ / (1 + ‖x₀‖ + R) ≤ ceramiSegCost u v ∧
      ceramiSegCost u v ≤ ‖u - v‖ := by
  refine ⟨?_, ceramiSegCost_le_norm u v⟩
  have hu' := norm_le_add_of_mem_closedBall hu
  have hv' := norm_le_add_of_mem_closedBall hv
  have hmin : min ‖u‖ ‖v‖ ≤ ‖x₀‖ + R := (min_le_left _ _).trans hu'
  have hden : 0 < 1 + min ‖u‖ ‖v‖ := by
    linarith [le_min (norm_nonneg u) (norm_nonneg v), hv']
  rw [ceramiSegCost_def]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hden (by linarith)

/-- Origin-centered closed-ball norm comparison for `ceramiSegCost`. -/
theorem ceramiSegCost_closedBall_zero_normComparison {u v : E} {R : ℝ}
    (hu : u ∈ Metric.closedBall (0 : E) R) (hv : v ∈ Metric.closedBall (0 : E) R) :
    ‖u - v‖ / (1 + R) ≤ ceramiSegCost u v ∧
      ceramiSegCost u v ≤ ‖u - v‖ := by
  simpa only [norm_zero, add_zero] using ceramiSegCost_ball_normComparison hu hv

/-- Two-sided bi-Lipschitz norm comparison for `ceramiDist` on any closed norm ball
`Metric.closedBall x₀ R`. -/
theorem ceramiDist_closedBall_normComparison {x₀ u v : E} {R : ℝ}
    (hu : u ∈ Metric.closedBall x₀ R) (hv : v ∈ Metric.closedBall x₀ R) :
    Real.log 2 * ‖u - v‖ / (2 + 2 * (‖x₀‖ + R)) ≤ ceramiDist u v ∧
      ceramiDist u v ≤ ‖u - v‖ := by
  refine ⟨?_, ceramiDist_le_norm u v⟩
  have hu' := norm_le_add_of_mem_closedBall hu
  have hv' := norm_le_add_of_mem_closedBall hv
  have hB : 0 ≤ ‖x₀‖ + R := (norm_nonneg u).trans hu'
  have hdenB : 0 < 2 + 2 * (‖x₀‖ + R) := by linarith
  have huv_le : ‖u - v‖ ≤ 2 + 2 * (‖x₀‖ + R) := by
    have htri : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := by
      simpa only [sub_eq_add_neg, norm_neg] using norm_add_le u (-v)
    linarith
  have hratio_le : ‖u - v‖ / (2 + 2 * (‖x₀‖ + R)) ≤ 1 := (div_le_one hdenB).mpr huv_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  rw [mul_div_assoc]
  rcases min_le_iff.mp (min_log_two_norm_sub_div_le_ceramiDist u v) with hleft | hright
  · exact (mul_le_of_le_one_right hlog2_pos.le hratio_le).trans hleft
  · have hden_u : 0 < 2 + 2 * ‖u‖ := by linarith [norm_nonneg u]
    have hdiv_le : ‖u - v‖ / (2 + 2 * (‖x₀‖ + R)) ≤ ‖u - v‖ / (2 + 2 * ‖u‖) :=
      div_le_div_of_nonneg_left (norm_nonneg _) hden_u (by linarith)
    exact (mul_le_of_le_one_left (div_nonneg (norm_nonneg _) hdenB.le) hlog2_le).trans
      (hdiv_le.trans hright)

/-- Origin-centered closed-ball bi-Lipschitz norm comparison for `ceramiDist`. -/
theorem ceramiDist_closedBall_zero_normComparison {u v : E} {R : ℝ}
    (hu : u ∈ Metric.closedBall (0 : E) R) (hv : v ∈ Metric.closedBall (0 : E) R) :
    Real.log 2 * ‖u - v‖ / (2 + 2 * R) ≤ ceramiDist u v ∧
      ceramiDist u v ≤ ‖u - v‖ := by
  simpa only [norm_zero, zero_add] using ceramiDist_closedBall_normComparison hu hv

end CeramiBounds

section CeramiMetricBalls

variable {E : Type*} [NormedAddCommGroup E]

/-- Every closed `WithCeramiDist` ball maps under `equivWithCeramiDist.symm` into
an origin-centered closed norm ball of exponential radius. -/
theorem withCeramiDist_closedBall_subset_norm (x₀ : E) (r : ℝ) :
    equivWithCeramiDist.symm '' Metric.closedBall (equivWithCeramiDist x₀) r ⊆
      Metric.closedBall (0 : E) ((1 + ‖x₀‖) * Real.exp r - 1) := by
  rintro _ ⟨w, hw, rfl⟩
  rw [Metric.mem_closedBall, withCeramiDist_dist_eq,
    equivWithCeramiDist_apply, ceramiDist_comm] at hw
  have hgrow := norm_add_one_le_exp_ceramiDist x₀ w.toNormed
  have hexp : Real.exp (ceramiDist x₀ w.toNormed) ≤ Real.exp r := Real.exp_le_exp.mpr hw
  have h1 : 1 + ‖w.toNormed‖ ≤ (1 + ‖x₀‖) * Real.exp r :=
    hgrow.trans (mul_le_mul_of_nonneg_left hexp (by linarith [norm_nonneg x₀]))
  rw [equivWithCeramiDist_symm_apply, Metric.mem_closedBall, dist_zero_right]
  linarith

/-- Every closed norm ball maps under `equivWithCeramiDist` into the closed
`WithCeramiDist` ball of the same center and radius. -/
theorem norm_closedBall_subset_withCeramiDist (x₀ : E) (r : ℝ) :
    equivWithCeramiDist '' Metric.closedBall x₀ r ⊆
      Metric.closedBall (equivWithCeramiDist x₀) r := by
  rintro _ ⟨y, hy, rfl⟩
  rw [Metric.mem_closedBall, withCeramiDist_dist_eq,
    equivWithCeramiDist_apply, equivWithCeramiDist_apply]
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  exact (ceramiDist_le_norm y x₀).trans hy

/-- Bornological equivalence between `E` and `WithCeramiDist E`: a subset `S ⊆ E` has
bounded image under `equivWithCeramiDist` if and only if `S` is norm-bounded. -/
theorem isBounded_image_equivWithCeramiDist_iff {S : Set E} :
    Bornology.IsBounded (equivWithCeramiDist '' S) ↔ Bornology.IsBounded S := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := h.subset_closedBall (equivWithCeramiDist (0 : E))
    refine Metric.isBounded_iff_subset_closedBall (0 : E) |>.mpr
      ⟨(1 + ‖(0 : E)‖) * Real.exp r - 1, ?_⟩
    calc S = equivWithCeramiDist.symm '' (equivWithCeramiDist '' S) := by
          ext x
          simp
    _ ⊆ equivWithCeramiDist.symm ''
          Metric.closedBall (equivWithCeramiDist (0 : E)) r :=
        Set.image_mono hr
    _ ⊆ Metric.closedBall (0 : E) ((1 + ‖(0 : E)‖) * Real.exp r - 1) :=
        withCeramiDist_closedBall_subset_norm (0 : E) r
  · intro h
    obtain ⟨r, hr⟩ := h.subset_closedBall (0 : E)
    exact (Metric.isBounded_closedBall (x := equivWithCeramiDist (0 : E)) (r := r)).subset
      ((Set.image_mono hr).trans (norm_closedBall_subset_withCeramiDist (0 : E) r))

end CeramiMetricBalls

/-! ### 2. Extended-Real Sublevel Sets, Norm Coercivity, and Cerami Coercivity -/

section SublevelSets

variable {X : Type*}

/-- When `f : X → EReal` never takes the value `⊥`, every real sublevel set
`Optimization.erealSublevelSet f t` is contained in `Convex.effectiveDomain f`. -/
theorem erealSublevelSet_subset_convexEffectiveDomain (f : X → EReal) (hbot : ∀ x, f x ≠ ⊥)
    (t : ℝ) : Optimization.erealSublevelSet f t ⊆ Convex.effectiveDomain f := by
  intro x hx
  rw [Convex.mem_effectiveDomain_iff]
  exact ⟨hbot x, ((Optimization.mem_erealSublevelSet_iff.mp hx).trans_lt
    (EReal.coe_lt_top t)).ne⟩

/-- Real sublevel set of a real-valued function coerced to `EReal`. -/
@[simp]
theorem erealSublevelSet_coe (g : X → ℝ) (t : ℝ) :
    Optimization.erealSublevelSet (fun x ↦ (g x : EReal)) t = {x | g x ≤ t} := by
  ext x
  simp only [Optimization.mem_erealSublevelSet_iff, EReal.coe_le_coe_iff, Set.mem_ofPred_eq]

end SublevelSets

section Coercivity

section BornologyCoercivity

/-- Characterization of `Optimization.HasBoundedSublevels` by convergence to `𝓝 (⊤ : EReal)`
along `Bornology.cobounded α` on any bornology. -/
theorem hasBoundedSublevels_iff_tendsto_cobounded {α : Type*} [Bornology α] (g : α → EReal) :
    Optimization.HasBoundedSublevels g ↔
      Filter.Tendsto g (Bornology.cobounded α) (𝓝 (⊤ : EReal)) := by
  rw [Optimization.hasBoundedSublevels_iff, Filter.tendsto_def]
  refine ⟨fun hbd s hs ↦ ?_, fun hg t ↦ Bornology.isBounded_def.mpr ?_⟩
  · obtain ⟨t, ht⟩ := EReal.mem_nhds_top_iff.mp hs
    filter_upwards [Bornology.isBounded_def.mp (hbd t)] with y hy
    exact ht (mem_Ioi.mpr (by
      simpa only [Optimization.erealSublevelSet_def, mem_compl_iff, Set.mem_ofPred_eq, not_le]
        using hy))
  · filter_upwards [hg _ (Ioi_mem_nhds (EReal.coe_lt_top t))] with y hy
    simpa only [Optimization.erealSublevelSet_def, mem_compl_iff, Set.mem_ofPred_eq, not_le,
      mem_preimage, mem_Ioi] using hy

end BornologyCoercivity

section SeminormedCoercivity

variable {E : Type*} [SeminormedAddGroup E]

/-- Explicit threshold characterization of `Optimization.HasBoundedSublevels` on a seminormed
group: for every `C : ℝ`, there exists `R : ℝ` such that `R ≤ ‖x‖` implies `(C : EReal) ≤ f x`. -/
theorem hasBoundedSublevels_iff_forall_norm_le {f : E → EReal} :
    Optimization.HasBoundedSublevels f ↔
      ∀ C : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → (C : EReal) ≤ f x := by
  rw [Optimization.hasBoundedSublevels_iff]
  constructor
  · intro hf C
    obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp (hf C)
    refine ⟨R₀ + 1, fun x hx ↦ ?_⟩
    by_contra! hlt
    have hmem : x ∈ Optimization.erealSublevelSet f C :=
      Optimization.mem_erealSublevelSet_iff.mpr hlt.le
    linarith [hR₀ x hmem]
  · intro h t
    obtain ⟨R, hR⟩ := h (t + 1)
    refine isBounded_iff_forall_norm_le.mpr ⟨R, fun x hx ↦ ?_⟩
    by_contra! hgt
    have h1 : ((t + 1 : ℝ) : EReal) ≤ f x := hR x hgt.le
    have h2 : f x ≤ (t : EReal) := Optimization.mem_erealSublevelSet_iff.mp hx
    exact absurd (EReal.coe_le_coe_iff.mp (h1.trans h2)) (by linarith)

end SeminormedCoercivity

section CeramiCoercivity

variable {E : Type*} [NormedAddCommGroup E]

/-- An extended-real function `f : E → EReal` is *Cerami-coercive* if
`f ∘ equivWithCeramiDist.symm` tends to `𝓝 (⊤ : EReal)` along the cobounded filter of
`WithCeramiDist E`. -/
@[expose] def IsCeramiCoercive (f : E → EReal) : Prop :=
  Filter.Tendsto (f ∘ equivWithCeramiDist.symm)
    (Bornology.cobounded (WithCeramiDist E)) (𝓝 (⊤ : EReal))

/-- Definitional characterization of `IsCeramiCoercive`. -/
theorem isCeramiCoercive_def (f : E → EReal) :
    IsCeramiCoercive f ↔ Filter.Tendsto (f ∘ equivWithCeramiDist.symm)
      (Bornology.cobounded (WithCeramiDist E)) (𝓝 (⊤ : EReal)) := by rfl

/-- Characterization of `IsCeramiCoercive` by boundedness of sublevel-set images in
`WithCeramiDist E`. -/
theorem isCeramiCoercive_iff {f : E → EReal} :
    IsCeramiCoercive f ↔
      ∀ t : ℝ, Bornology.IsBounded
        (equivWithCeramiDist '' Optimization.erealSublevelSet f t) := by
  have heq (t : ℝ) : Optimization.erealSublevelSet (f ∘ equivWithCeramiDist.symm) t =
      equivWithCeramiDist '' Optimization.erealSublevelSet f t := by
    ext y
    refine ⟨fun hy ↦ ⟨y.toNormed, ?_, by ext; simp⟩, ?_⟩
    · simpa only [Optimization.mem_erealSublevelSet_iff, Function.comp_def,
        equivWithCeramiDist_symm_apply] using hy
    · rintro ⟨x, hx, rfl⟩
      simpa only [Optimization.mem_erealSublevelSet_iff, Function.comp_def,
        equivWithCeramiDist_symm_apply, equivWithCeramiDist_apply] using
        Optimization.mem_erealSublevelSet_iff.mp hx
  rw [isCeramiCoercive_def, ← hasBoundedSublevels_iff_tendsto_cobounded,
    Optimization.hasBoundedSublevels_iff]
  simp only [heq]

/-- Origin-centered `ceramiDist` threshold characterization of `IsCeramiCoercive`. -/
theorem isCeramiCoercive_iff_at_zero {f : E → EReal} :
    IsCeramiCoercive f ↔
      ∀ C : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ceramiDist x 0 → (C : EReal) ≤ f x := by
  rw [isCeramiCoercive_iff]
  constructor
  · intro hf C
    obtain ⟨R₀, hR₀⟩ := (hf C).subset_closedBall (equivWithCeramiDist (0 : E))
    refine ⟨R₀ + 1, fun x hx ↦ ?_⟩
    by_contra! hlt
    have hmem : equivWithCeramiDist x ∈
        Metric.closedBall (equivWithCeramiDist (0 : E)) R₀ :=
      hR₀ ⟨x, Optimization.mem_erealSublevelSet_iff.mpr hlt.le, rfl⟩
    rw [Metric.mem_closedBall, withCeramiDist_dist_eq,
      equivWithCeramiDist_apply, equivWithCeramiDist_apply] at hmem
    linarith
  · intro h t
    obtain ⟨R, hR⟩ := h (t + 1)
    refine Metric.isBounded_closedBall (x := equivWithCeramiDist (0 : E)) (r := R).subset
      ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, withCeramiDist_dist_eq,
      equivWithCeramiDist_apply, equivWithCeramiDist_apply]
    by_contra! hgt
    have h1 : ((t + 1 : ℝ) : EReal) ≤ f x := hR x hgt.le
    have h2 : f x ≤ (t : EReal) := Optimization.mem_erealSublevelSet_iff.mp hx
    exact absurd (EReal.coe_le_coe_iff.mp (h1.trans h2)) (by linarith)

/-- Equivalence of Cerami coercivity and boundedness of sublevel sets:
`IsCeramiCoercive f ↔ Optimization.HasBoundedSublevels f`. -/
theorem isCeramiCoercive_iff_hasBoundedSublevels {f : E → EReal} :
    IsCeramiCoercive f ↔ Optimization.HasBoundedSublevels f := by
  simp only [isCeramiCoercive_iff, Optimization.hasBoundedSublevels_iff,
    isBounded_image_equivWithCeramiDist_iff]

/-- Equivalence of Cerami coercivity with cobounded convergence to `𝓝 (⊤ : EReal)`. -/
theorem isCeramiCoercive_iff_tendsto_cobounded {f : E → EReal} :
    IsCeramiCoercive f ↔ Filter.Tendsto f (Bornology.cobounded E) (𝓝 (⊤ : EReal)) :=
  isCeramiCoercive_iff_hasBoundedSublevels.trans (hasBoundedSublevels_iff_tendsto_cobounded f)

/-- Every real sublevel set of a Cerami-coercive function is norm-bounded. -/
theorem isCeramiCoercive_isBounded_erealSublevelSet {f : E → EReal} (hf : IsCeramiCoercive f)
    (t : ℝ) : Bornology.IsBounded (Optimization.erealSublevelSet f t) :=
  (isCeramiCoercive_iff_hasBoundedSublevels.mp hf).isBounded_erealSublevelSet t

/-- Every Cerami-coercive function `f : E → EReal` that never attains `⊤` on an unbounded
bornology (`NeBot (Bornology.cobounded E)`) is proper in the sense of `Convex.IsProper`. -/
theorem isCeramiCoercive_isProper_of_neBot [Filter.NeBot (Bornology.cobounded E)]
    {f : E → EReal} (hf : IsCeramiCoercive f) (htop : ∀ x, f x ≠ ⊤) : Convex.IsProper f := by
  have hev : ∀ᶠ x in Bornology.cobounded E, (0 : EReal) < f x :=
    (isCeramiCoercive_iff_tendsto_cobounded.mp hf) (Ioi_mem_nhds (EReal.coe_lt_top (0 : ℝ)))
  obtain ⟨x, hx⟩ := hev.exists
  exact ⟨x, (EReal.bot_lt_coe 0 |>.trans hx).ne', htop x⟩

/-- Every Cerami-coercive function `f : E → EReal` that never attains `⊤` on a nontrivial real
normed space is proper in the sense of `Convex.IsProper`. -/
theorem isCeramiCoercive_isProper [NormedSpace ℝ E] [Nontrivial E] {f : E → EReal}
    (hf : IsCeramiCoercive f) (htop : ∀ x, f x ≠ ⊤) : Convex.IsProper f :=
  isCeramiCoercive_isProper_of_neBot hf htop

/-- Pointwise dominance preserves `IsCeramiCoercive`. -/
theorem isCeramiCoercive_mono {f g : E → EReal} (hf : IsCeramiCoercive f)
    (hle : ∀ x, f x ≤ g x) : IsCeramiCoercive g :=
  isCeramiCoercive_iff_hasBoundedSublevels.mpr
    ((isCeramiCoercive_iff_hasBoundedSublevels.mp hf).mono_le hle)

/-- Any Cerami sequence `u : ℕ → E` at level `c` for a functional `φ : E → ℝ` whose `EReal`
coercion is Cerami-coercive has norm-bounded range `Set.range u`. -/
theorem isCeramiCoercive_isBounded_range_of_isCeramiSeqAt [NormedSpace ℝ E]
    {φ : E → ℝ} {dφ : E → (E →L[ℝ] ℝ)} {c : ℝ} {u : ℕ → E}
    (hcoerc : IsCeramiCoercive (fun x ↦ (φ x : EReal)))
    (hu : IsCeramiSeqAt φ dφ c u) :
    Bornology.IsBounded (Set.range u) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hu.tendsto_apply (Iic_mem_nhds (lt_add_one c)))
  let t : ℝ := max (c + 1) (∑ k ∈ Finset.range N, |φ (u k)|)
  refine (isCeramiCoercive_isBounded_erealSublevelSet hcoerc t).subset ?_
  rintro _ ⟨n, rfl⟩
  rw [Optimization.mem_erealSublevelSet_iff, EReal.coe_le_coe_iff]
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (le_max_left _ _)
  · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (not_le.mp hn)
    have hle : φ (u n) ≤ |φ (u n)| := le_abs_self _
    have hsum : |φ (u n)| ≤ ∑ k ∈ Finset.range N, |φ (u k)| :=
      Finset.single_le_sum (f := fun k ↦ |φ (u k)|) (fun _ _ ↦ abs_nonneg _) hmem
    exact (hle.trans hsum).trans (le_max_right _ _)

end CeramiCoercivity

end Coercivity

/-! ### 3. Cerami Coercive Penalties, Sublevel Bounds, and Effective Domains -/

section CeramiPenalties

section LogLowerBounds

variable {E : Type*} [SeminormedAddGroup E]

/-- General norm bound on sublevel sets under a logarithmic Cerami lower bound: if
`m + μ * Real.log ((1 + ‖x‖) / (1 + ‖x₀‖)) ≤ g x` (`μ > 0`) and
`x ∈ Optimization.erealSublevelSet g t`, then `‖x‖ ≤ (1 + ‖x₀‖) * Real.exp ((t - m) / μ) - 1`. -/
theorem erealSublevelSet_ceramiLogLower_bound {g : E → EReal} {x₀ : E} {m μ t : ℝ} (hμ : 0 < μ)
    (hlb : ∀ x, ((m + μ * Real.log ((1 + ‖x‖) / (1 + ‖x₀‖)) : ℝ) : EReal) ≤ g x)
    {x : E} (hx : x ∈ Optimization.erealSublevelSet g t) :
    ‖x‖ ≤ (1 + ‖x₀‖) * Real.exp ((t - m) / μ) - 1 := by
  have hle : m + μ * Real.log ((1 + ‖x‖) / (1 + ‖x₀‖)) ≤ t :=
    EReal.coe_le_coe_iff.mp ((hlb x).trans (Optimization.mem_erealSublevelSet_iff.mp hx))
  have hlog : Real.log ((1 + ‖x‖) / (1 + ‖x₀‖)) ≤ (t - m) / μ :=
    (le_div_iff₀' hμ).mpr (by linarith)
  linarith [norm_add_one_le_exp_of_log_le hlog]

end LogLowerBounds

section SeminormedPenalties

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Single-step Cerami segment penalty `f x + μ * ceramiSegCost x x₀` in `EReal`. -/
@[expose] def ceramiSegPenalty (f : E → EReal) (x₀ : E) (μ : ℝ) : E → EReal :=
  fun x ↦ f x + ((μ * ceramiSegCost x x₀ : ℝ) : EReal)

/-- Definitional expansion of `ceramiSegPenalty`. -/
theorem ceramiSegPenalty_def (f : E → EReal) (x₀ : E) (μ : ℝ) :
    ceramiSegPenalty f x₀ μ =
      fun x ↦ f x + ((μ * ceramiSegCost x x₀ : ℝ) : EReal) := by rfl

/-- Pointwise evaluation of `ceramiSegPenalty`. -/
theorem ceramiSegPenalty_apply (f : E → EReal) (x₀ : E) (μ : ℝ) (x : E) :
    ceramiSegPenalty f x₀ μ x = f x + ((μ * ceramiSegCost x x₀ : ℝ) : EReal) := by rfl

/-- Adding a Cerami segment penalty preserves `Convex.effectiveDomain` unconditionally. -/
@[simp]
theorem effectiveDomain_ceramiSegPenalty (f : E → EReal) (x₀ : E) (μ : ℝ) :
    Convex.effectiveDomain (ceramiSegPenalty f x₀ μ) = Convex.effectiveDomain f := by
  have heq : ceramiSegPenalty f x₀ μ =
      f + fun x ↦ ((μ * ceramiSegCost x x₀ : ℝ) : EReal) := by
    ext x
    exact ceramiSegPenalty_apply f x₀ μ x
  rw [heq, Convex.effectiveDomain_add, Convex.effectiveDomain_coe, Set.inter_univ]

/-- Adding a Cerami segment penalty preserves `Convex.IsProper` unconditionally. -/
@[simp]
theorem isProper_ceramiSegPenalty_iff (f : E → EReal) (x₀ : E) (μ : ℝ) :
    Convex.IsProper (ceramiSegPenalty f x₀ μ) ↔ Convex.IsProper f := by
  rw [Convex.isProper_def, effectiveDomain_ceramiSegPenalty, Convex.isProper_def]

/-- Discrete-chain Cerami distance penalty `f x + μ * ceramiDist x x₀` in `EReal`. -/
@[expose] def ceramiDistPenalty (f : E → EReal) (x₀ : E) (μ : ℝ) : E → EReal :=
  fun x ↦ f x + ((μ * ceramiDist x x₀ : ℝ) : EReal)

/-- Definitional expansion of `ceramiDistPenalty`. -/
theorem ceramiDistPenalty_def (f : E → EReal) (x₀ : E) (μ : ℝ) :
    ceramiDistPenalty f x₀ μ =
      fun x ↦ f x + ((μ * ceramiDist x x₀ : ℝ) : EReal) := by rfl

/-- Pointwise evaluation of `ceramiDistPenalty`. -/
theorem ceramiDistPenalty_apply (f : E → EReal) (x₀ : E) (μ : ℝ) (x : E) :
    ceramiDistPenalty f x₀ μ x = f x + ((μ * ceramiDist x x₀ : ℝ) : EReal) := by rfl

/-- Adding a Cerami distance penalty preserves `Convex.effectiveDomain` unconditionally. -/
@[simp]
theorem effectiveDomain_ceramiDistPenalty (f : E → EReal) (x₀ : E) (μ : ℝ) :
    Convex.effectiveDomain (ceramiDistPenalty f x₀ μ) = Convex.effectiveDomain f := by
  have heq : ceramiDistPenalty f x₀ μ =
      f + fun x ↦ ((μ * ceramiDist x x₀ : ℝ) : EReal) := by
    ext x
    exact ceramiDistPenalty_apply f x₀ μ x
  rw [heq, Convex.effectiveDomain_add, Convex.effectiveDomain_coe, Set.inter_univ]

/-- Adding a Cerami distance penalty preserves `Convex.IsProper` unconditionally. -/
@[simp]
theorem isProper_ceramiDistPenalty_iff (f : E → EReal) (x₀ : E) (μ : ℝ) :
    Convex.IsProper (ceramiDistPenalty f x₀ μ) ↔ Convex.IsProper f := by
  rw [Convex.isProper_def, effectiveDomain_ceramiDistPenalty, Convex.isProper_def]

/-- Whenever `0 ≤ μ`, the Cerami distance penalty is pointwise bounded above by the Cerami segment
penalty. -/
theorem ceramiDistPenalty_le_ceramiSegPenalty {f : E → EReal} {x₀ : E} {μ : ℝ} (hμ : 0 ≤ μ) :
    ceramiDistPenalty f x₀ μ ≤ ceramiSegPenalty f x₀ μ := by
  intro x
  simp only [ceramiDistPenalty_apply, ceramiSegPenalty_apply]
  refine add_le_add_right (EReal.coe_le_coe_iff.mpr ?_) _
  exact mul_le_mul_of_nonneg_left (ceramiDist_le_ceramiSegCost x x₀) hμ

private lemma div_bound_of_add_mul_coe_le {a : EReal} {c m μ t : ℝ} (ha : (m : EReal) ≤ a)
    (hμ : 0 < μ) (hle : a + ((μ * c : ℝ) : EReal) ≤ (t : EReal)) :
    c ≤ (t - m) / μ := by
  have h1 : ((m + μ * c : ℝ) : EReal) ≤ (t : EReal) := by
    rw [EReal.coe_add]
    exact (add_le_add_left ha _).trans hle
  have h2 : m + μ * c ≤ t := EReal.coe_le_coe_iff.mp h1
  exact (le_div_iff₀' hμ).mpr (by linarith)

/-- Cerami segment-cost bound on sublevel sets of `ceramiSegPenalty f x₀ μ`. -/
theorem erealSublevelSet_ceramiSegPenalty_cost_le {f : E → EReal} {x₀ : E} {m μ t : ℝ}
    (hlb : ∀ x, (m : EReal) ≤ f x) (hμ : 0 < μ)
    {x : E} (hx : x ∈ Optimization.erealSublevelSet (ceramiSegPenalty f x₀ μ) t) :
    ceramiSegCost x x₀ ≤ (t - m) / μ :=
  div_bound_of_add_mul_coe_le (hlb x) hμ (by
    simpa only [ceramiSegPenalty_apply] using Optimization.mem_erealSublevelSet_iff.mp hx)

/-- Logarithmic radial bound on sublevel sets of `ceramiSegPenalty f x₀ μ`. -/
theorem erealSublevelSet_ceramiSegPenalty_log_bound {f : E → EReal} {x₀ : E} {m μ t : ℝ}
    (hlb : ∀ x, (m : EReal) ≤ f x) (hμ : 0 < μ)
    {x : E} (hx : x ∈ Optimization.erealSublevelSet (ceramiSegPenalty f x₀ μ) t) :
    Real.log ((1 + ‖x‖) / (1 + ‖x₀‖)) ≤ (t - m) / μ := by
  have hcost := erealSublevelSet_ceramiSegPenalty_cost_le hlb hμ hx
  rw [ceramiSegCost_comm] at hcost
  exact (ceramiSegCost_radialGrowth_logLower_bound x₀ x).trans hcost

/-- Explicit norm bound on sublevel sets of `ceramiSegPenalty f x₀ μ`. -/
theorem erealSublevelSet_ceramiSegPenalty_norm_bound {f : E → EReal} {x₀ : E} {m μ t : ℝ}
    (hlb : ∀ x, (m : EReal) ≤ f x) (hμ : 0 < μ)
    {x : E} (hx : x ∈ Optimization.erealSublevelSet (ceramiSegPenalty f x₀ μ) t) :
    ‖x‖ ≤ (1 + ‖x₀‖) * Real.exp ((t - m) / μ) - 1 := by
  refine erealSublevelSet_ceramiLogLower_bound hμ (fun y ↦ ?_) hx
  rw [EReal.coe_add, EReal.coe_mul, ceramiSegPenalty_apply]
  refine add_le_add (hlb y) (EReal.coe_le_coe_iff.mpr ?_)
  refine mul_le_mul_of_nonneg_left ?_ hμ.le
  rw [ceramiSegCost_comm]
  exact ceramiSegCost_radialGrowth_logLower_bound x₀ y

/-- Cerami distance bound on sublevel sets of `ceramiDistPenalty f x₀ μ`. -/
theorem erealSublevelSet_ceramiDistPenalty_dist_le {f : E → EReal} {x₀ : E} {m μ t : ℝ}
    (hlb : ∀ x, (m : EReal) ≤ f x) (hμ : 0 < μ)
    {x : E} (hx : x ∈ Optimization.erealSublevelSet (ceramiDistPenalty f x₀ μ) t) :
    ceramiDist x x₀ ≤ (t - m) / μ :=
  div_bound_of_add_mul_coe_le (hlb x) hμ (by
    simpa only [ceramiDistPenalty_apply] using Optimization.mem_erealSublevelSet_iff.mp hx)

/-- Logarithmic radial bound on sublevel sets of `ceramiDistPenalty f x₀ μ`. -/
theorem erealSublevelSet_ceramiDistPenalty_log_bound {f : E → EReal} {x₀ : E} {m μ t : ℝ}
    (hlb : ∀ x, (m : EReal) ≤ f x) (hμ : 0 < μ)
    {x : E} (hx : x ∈ Optimization.erealSublevelSet (ceramiDistPenalty f x₀ μ) t) :
    Real.log ((1 + ‖x‖) / (1 + ‖x₀‖)) ≤ (t - m) / μ := by
  have hdist := erealSublevelSet_ceramiDistPenalty_dist_le hlb hμ hx
  rw [ceramiDist_comm] at hdist
  exact (ceramiDist_radialGrowth_logLower_bound x₀ x).trans hdist

/-- Explicit norm bound on sublevel sets of `ceramiDistPenalty f x₀ μ`. -/
theorem erealSublevelSet_ceramiDistPenalty_norm_bound {f : E → EReal} {x₀ : E} {m μ t : ℝ}
    (hlb : ∀ x, (m : EReal) ≤ f x) (hμ : 0 < μ)
    {x : E} (hx : x ∈ Optimization.erealSublevelSet (ceramiDistPenalty f x₀ μ) t) :
    ‖x‖ ≤ (1 + ‖x₀‖) * Real.exp ((t - m) / μ) - 1 := by
  refine erealSublevelSet_ceramiLogLower_bound hμ (fun y ↦ ?_) hx
  rw [EReal.coe_add, EReal.coe_mul, ceramiDistPenalty_apply]
  refine add_le_add (hlb y) (EReal.coe_le_coe_iff.mpr ?_)
  refine mul_le_mul_of_nonneg_left ?_ hμ.le
  rw [ceramiDist_comm]
  exact ceramiDist_radialGrowth_logLower_bound x₀ y

end SeminormedPenalties

section NormedPenalties

variable {E : Type*} [NormedAddCommGroup E]

private lemma isCeramiCoercive_of_forall_erealSublevelSet_norm_le {g : E → EReal} (R : ℝ → ℝ)
    (hR : ∀ t : ℝ, ∀ x ∈ Optimization.erealSublevelSet g t, ‖x‖ ≤ R t) :
    IsCeramiCoercive g := by
  refine isCeramiCoercive_iff_hasBoundedSublevels.mpr
    (Optimization.hasBoundedSublevels_iff.mpr fun t ↦ ?_)
  refine Metric.isBounded_closedBall (x := (0 : E)) (r := R t).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hR t x hx

/-- Any function satisfying a logarithmic Cerami lower bound is Cerami-coercive. -/
theorem isCeramiCoercive_of_ceramiLogLower {g : E → EReal} {x₀ : E} {m μ : ℝ} (hμ : 0 < μ)
    (hlb : ∀ x, ((m + μ * Real.log ((1 + ‖x‖) / (1 + ‖x₀‖)) : ℝ) : EReal) ≤ g x) :
    IsCeramiCoercive g :=
  isCeramiCoercive_of_forall_erealSublevelSet_norm_le _ fun _ _ hx ↦
    erealSublevelSet_ceramiLogLower_bound hμ hlb hx

/-- Main coercivity-penalty theorem for `ceramiSegPenalty`: if `f : E → EReal` is proper and
bounded below by `(m : EReal)`, and `0 < μ`, then `ceramiSegPenalty f x₀ μ` preserves
`Convex.effectiveDomain`, preserves `Convex.IsProper`, and is `IsCeramiCoercive`. -/
theorem effectiveDomain_ceramiCoercive_proper {f : E → EReal} (hprop : Convex.IsProper f)
    {m μ : ℝ} (hlb : ∀ x, (m : EReal) ≤ f x) (hμ : 0 < μ) (x₀ : E) :
    Convex.effectiveDomain (ceramiSegPenalty f x₀ μ) = Convex.effectiveDomain f ∧
      Convex.IsProper (ceramiSegPenalty f x₀ μ) ∧
      IsCeramiCoercive (ceramiSegPenalty f x₀ μ) :=
  ⟨effectiveDomain_ceramiSegPenalty f x₀ μ,
    (isProper_ceramiSegPenalty_iff f x₀ μ).mpr hprop,
    isCeramiCoercive_of_forall_erealSublevelSet_norm_le _ fun _ _ hx ↦
      erealSublevelSet_ceramiSegPenalty_norm_bound hlb hμ hx⟩

/-- Main coercivity-penalty theorem for `ceramiDistPenalty`: if `f : E → EReal` is proper and
bounded below by `(m : EReal)`, and `0 < μ`, then `ceramiDistPenalty f x₀ μ` preserves
`Convex.effectiveDomain`, preserves `Convex.IsProper`, and is `IsCeramiCoercive`. -/
theorem effectiveDomain_ceramiDistCoercive_proper {f : E → EReal} (hprop : Convex.IsProper f)
    {m μ : ℝ} (hlb : ∀ x, (m : EReal) ≤ f x) (hμ : 0 < μ) (x₀ : E) :
    Convex.effectiveDomain (ceramiDistPenalty f x₀ μ) = Convex.effectiveDomain f ∧
      Convex.IsProper (ceramiDistPenalty f x₀ μ) ∧
      IsCeramiCoercive (ceramiDistPenalty f x₀ μ) :=
  ⟨effectiveDomain_ceramiDistPenalty f x₀ μ,
    (isProper_ceramiDistPenalty_iff f x₀ μ).mpr hprop,
    isCeramiCoercive_of_forall_erealSublevelSet_norm_le _ fun _ _ hx ↦
      erealSublevelSet_ceramiDistPenalty_norm_bound hlb hμ hx⟩

/-- Effective-domain invariance under composition with `equivWithCeramiDist`. -/
theorem effectiveDomain_comp_equivWithCeramiDist (g : WithCeramiDist E → EReal) :
    Convex.effectiveDomain (g ∘ equivWithCeramiDist) =
      equivWithCeramiDist ⁻¹' Convex.effectiveDomain g := rfl

/-- Properness invariance under composition with `equivWithCeramiDist`. -/
theorem isProper_comp_equivWithCeramiDist_iff (g : WithCeramiDist E → EReal) :
    Convex.IsProper (g ∘ equivWithCeramiDist) ↔ Convex.IsProper g := by
  rw [Convex.isProper_def, effectiveDomain_comp_equivWithCeramiDist, Convex.isProper_def]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨equivWithCeramiDist x, hx⟩
  · rintro ⟨y, hy⟩
    refine ⟨equivWithCeramiDist.symm y, ?_⟩
    simpa only [Set.mem_preimage, Homeomorph.apply_symm_apply] using hy

/-- Effective-domain invariance under composition with `equivWithCeramiDist.symm`. -/
theorem effectiveDomain_comp_equivWithCeramiDist_symm (f : E → EReal) :
    Convex.effectiveDomain (f ∘ equivWithCeramiDist.symm) =
      equivWithCeramiDist '' Convex.effectiveDomain f := by
  ext y
  refine ⟨fun hy ↦ ⟨equivWithCeramiDist.symm y, hy, equivWithCeramiDist.apply_symm_apply y⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  simpa only [Convex.mem_effectiveDomain_iff, Function.comp_def,
    equivWithCeramiDist_symm_apply, equivWithCeramiDist_apply] using hx

/-- Properness invariance under composition with `equivWithCeramiDist.symm`. -/
theorem isProper_comp_equivWithCeramiDist_symm_iff (f : E → EReal) :
    Convex.IsProper (f ∘ equivWithCeramiDist.symm) ↔ Convex.IsProper f := by
  rw [Convex.isProper_def, effectiveDomain_comp_equivWithCeramiDist_symm,
    Set.image_nonempty, Convex.isProper_def]

end NormedPenalties

end CeramiPenalties

/-! ### 4. Unconditional Non-Vacuity and Separation Witnesses -/

section Witnesses

-- Positive non-vacuity example on `ℝ`: `x ↦ (x ^ 2 : EReal)` has full effective domain,
-- is proper, has bounded sublevels, tends to `𝓝 (⊤ : EReal)`, is Cerami-coercive, and its
-- segment penalty preserves domain, properness, and Cerami coercivity.
example :
    let f : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
    Convex.effectiveDomain f = Set.univ ∧ Convex.IsProper f ∧
      Optimization.HasBoundedSublevels f ∧
      Filter.Tendsto f (Bornology.cobounded ℝ) (𝓝 (⊤ : EReal)) ∧
      IsCeramiCoercive f ∧
      Convex.effectiveDomain (ceramiSegPenalty f 0 1) = Set.univ ∧
      Convex.IsProper (ceramiSegPenalty f 0 1) ∧
      IsCeramiCoercive (ceramiSegPenalty f 0 1) := by
  intro f
  have hdom : Convex.effectiveDomain f = Set.univ := Convex.effectiveDomain_coe (fun x : ℝ ↦ x ^ 2)
  have hprop : Convex.IsProper f := Convex.isProper_coe (fun x : ℝ ↦ x ^ 2)
  have hlb : ∀ x : ℝ, ((0 : ℝ) : EReal) ≤ f x := fun x ↦
    EReal.coe_le_coe_iff.mpr (sq_nonneg x)
  have hbd : Optimization.HasBoundedSublevels f := by
    refine hasBoundedSublevels_iff_forall_norm_le.mpr fun C ↦ ⟨max 1 C, fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ |x| := (le_max_left 1 C).trans (by simpa only [Real.norm_eq_abs] using hx)
    have hCx : C ≤ |x| := (le_max_right 1 C).trans (by simpa only [Real.norm_eq_abs] using hx)
    have hsq : |x| ≤ x ^ 2 := by nlinarith [sq_abs x]
    exact EReal.coe_le_coe_iff.mpr (hCx.trans hsq)
  have htend : Filter.Tendsto f (Bornology.cobounded ℝ) (𝓝 (⊤ : EReal)) :=
    (hasBoundedSublevels_iff_tendsto_cobounded f).mp hbd
  have hcer : IsCeramiCoercive f := isCeramiCoercive_iff_hasBoundedSublevels.mpr hbd
  obtain ⟨hpen_dom, hpen_prop, hpen_cer⟩ :=
    effectiveDomain_ceramiCoercive_proper hprop hlb one_pos (0 : ℝ)
  exact ⟨hdom, hprop, hbd, htend, hcer, hpen_dom.trans hdom, hpen_prop, hpen_cer⟩

-- Nontrivial effective-domain example on `ℝ`: indicator-restricted quadratic on `Set.Ici 0`.
example :
    let f : ℝ → EReal := fun x ↦ if 0 ≤ x then ((x ^ 2 : ℝ) : EReal) else (⊤ : EReal)
    Convex.effectiveDomain f = Set.Ici (0 : ℝ) ∧ Convex.IsProper f ∧
      Convex.effectiveDomain (ceramiSegPenalty f 0 1) = Set.Ici (0 : ℝ) ∧
      Convex.IsProper (ceramiSegPenalty f 0 1) ∧
      IsCeramiCoercive (ceramiSegPenalty f 0 1) ∧
      Convex.effectiveDomain (ceramiDistPenalty f 0 1) = Set.Ici (0 : ℝ) ∧
      Convex.IsProper (ceramiDistPenalty f 0 1) ∧
      IsCeramiCoercive (ceramiDistPenalty f 0 1) := by
  intro f
  have hdom : Convex.effectiveDomain f = Set.Ici (0 : ℝ) := by
    ext x
    simp only [Convex.mem_effectiveDomain_iff, f, Set.mem_Ici]
    split_ifs with hx
    · exact ⟨fun _ ↦ hx, fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩⟩
    · simp [hx]
  have hprop : Convex.IsProper f := by
    rw [Convex.isProper_def, hdom]
    exact ⟨0, Set.mem_Ici.mpr le_rfl⟩
  have hlb : ∀ x : ℝ, ((0 : ℝ) : EReal) ≤ f x := by
    intro x
    dsimp only [f]
    split_ifs
    · exact EReal.coe_le_coe_iff.mpr (sq_nonneg x)
    · exact le_top
  obtain ⟨hseg_dom, hseg_prop, hseg_cer⟩ :=
    effectiveDomain_ceramiCoercive_proper hprop hlb one_pos (0 : ℝ)
  obtain ⟨hdist_dom, hdist_prop, hdist_cer⟩ :=
    effectiveDomain_ceramiDistCoercive_proper hprop hlb one_pos (0 : ℝ)
  exact ⟨hdom, hprop, hseg_dom.trans hdom, hseg_prop, hseg_cer,
    hdist_dom.trans hdom, hdist_prop, hdist_cer⟩

-- Separation example: `IsCeramiCoercive` does not imply `Convex.IsProper` (`fun _ ↦ ⊤`).
example :
    ¬ Convex.IsProper (fun _ : ℝ ↦ (⊤ : EReal)) ∧
      IsCeramiCoercive (fun _ : ℝ ↦ (⊤ : EReal)) := by
  constructor
  · rintro ⟨x, -, hne⟩
    exact hne rfl
  · exact tendsto_const_nhds

-- Separation example: `Convex.IsProper` does not imply `IsCeramiCoercive` (`fun _ ↦ 0`),
-- while `ceramiSegPenalty _ 0 1` restores Cerami coercivity.
example :
    Convex.IsProper (fun _ : ℝ ↦ (0 : EReal)) ∧
      ¬ IsCeramiCoercive (fun _ : ℝ ↦ (0 : EReal)) ∧
      IsCeramiCoercive (ceramiSegPenalty (fun _ : ℝ ↦ (0 : EReal)) 0 1) := by
  have hprop : Convex.IsProper (fun _ : ℝ ↦ (0 : EReal)) :=
    Convex.isProper_coe (fun _ : ℝ ↦ (0 : ℝ))
  have hnot : ¬ IsCeramiCoercive (fun _ : ℝ ↦ (0 : EReal)) := by
    intro hcer
    have hbd := isCeramiCoercive_isBounded_erealSublevelSet hcer (0 : ℝ)
    have huniv :
        Optimization.erealSublevelSet (fun _ : ℝ ↦ (0 : EReal)) (0 : ℝ) = Set.univ := by
      ext x
      simp [Optimization.mem_erealSublevelSet_iff]
    rw [huniv] at hbd
    exact NormedSpace.unbounded_univ ℝ ℝ hbd
  obtain ⟨-, -, hpen⟩ := effectiveDomain_ceramiCoercive_proper hprop
    (fun _ : ℝ ↦ (le_rfl : ((0 : ℝ) : EReal) ≤ (0 : EReal))) one_pos (0 : ℝ)
  exact ⟨hprop, hnot, hpen⟩

end Witnesses

end

end PaperLib.Analysis.CalculusOfVariations
