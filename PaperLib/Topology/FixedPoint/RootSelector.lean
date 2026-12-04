/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Contracting

import PaperLib.Topology.FixedPoint.AcuteAngleZero
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Closed-Ball Fixed-Point Selectors and Shifted Root Localization

This module develops canonical closed-ball fixed-point selectors
`PaperLib.Topology.FixedPoint.closedBallFixedPoint` and shifted root selectors
`PaperLib.Topology.FixedPoint.selectedRoot` around a base point $\beta_0 \in E$, unifying Banach
contraction existence and uniqueness with finite-dimensional Brouwer fixed-point selection, shifted
Temam acute-angle root localization via `PaperLib.Topology.FixedPoint.shiftedResidualStep`, and
concrete one- and two-dimensional evaluations (`PaperLib.Topology.FixedPoint.coupledSpiralOp`).

## Main definitions

* `PaperLib.Topology.FixedPoint.closedBallFixedPoint`: canonical selector returning a fixed point
  of $T : E \to E$ inside $\overline{B}(0, r)$ when one exists, and $0$ otherwise.
* `PaperLib.Topology.FixedPoint.selectedRoot`: shifted root selector
  $\beta_0 + \mathrm{closedBallFixedPoint}(r, T)$ around a base point $\beta_0 \in E$.
* `PaperLib.Topology.FixedPoint.shiftedResidualStep`: residual fixed-point step
  $d \mapsto d - P(\beta_0 + d)$ converting zeros of $P$ near $\beta_0$ into displacement fixed
  points.
* `PaperLib.Topology.FixedPoint.coupledSpiralOp`: two-dimensional coupled cubic rotational operator
  on `EuclideanSpace ℝ (Fin 2)` with skew-symmetric cubic cancellation.

## Main results

* `PaperLib.Topology.FixedPoint.closedBallFixedPoint_mem_closedBall_of_exists`,
  `PaperLib.Topology.FixedPoint.closedBallFixedPoint_eq_of_exists`,
  `PaperLib.Topology.FixedPoint.closedBallFixedPoint_of_not_exists`,
  `PaperLib.Topology.FixedPoint.closedBallFixedPoint_eq_of_unique`: existence, fixed-point,
  fallback, and uniqueness specifications for `closedBallFixedPoint`.
* `PaperLib.Topology.FixedPoint.exists_fixedPoint_closedBall_of_contractingWith`,
  `PaperLib.Topology.FixedPoint.closedBallFixedPoint_mem_closedBall_of_contractingWith`,
  `PaperLib.Topology.FixedPoint.closedBallFixedPoint_eq_of_contractingWith`,
  `PaperLib.Topology.FixedPoint.eq_closedBallFixedPoint_of_contractingWith`: Banach contraction
  existence, localization, and uniqueness on $\overline{B}(0, r)$.
* `PaperLib.Topology.FixedPoint.closedBallFixedPoint_mem_closedBall_of_continuousOn`,
  `PaperLib.Topology.FixedPoint.closedBallFixedPoint_eq_of_continuousOn`,
  `PaperLib.Topology.FixedPoint.selectedRoot_sub_mem_closedBall_of_continuousOn`,
  `PaperLib.Topology.FixedPoint.selectedRoot_sub_fixedPoint_of_continuousOn`: finite-dimensional
  Brouwer fixed-point selection on $\overline{B}(0, r)$.
* `PaperLib.Topology.FixedPoint.norm_selectedRoot_sub_le_of_inner_pos_on_sphere`,
  `PaperLib.Topology.FixedPoint.apply_selectedRoot_eq_zero_of_inner_pos_on_sphere`: shifted Temam
  acute-angle root localization and exact root selection via `selectedRoot` and
  `shiftedResidualStep`.
* `PaperLib.Topology.FixedPoint.closedBallFixedPoint_affine_half`,
  `PaperLib.Topology.FixedPoint.selectedRoot_affine_half`,
  `PaperLib.Topology.FixedPoint.closedBallFixedPoint_add_two_eq_zero`,
  `PaperLib.Topology.FixedPoint.selectedRoot_add_two_eq_self`,
  `PaperLib.Topology.FixedPoint.exists_selectedRoot_sub_ne_zero`,
  `PaperLib.Topology.FixedPoint.norm_selectedRoot_coupledSpiralOp_sub_le`,
  `PaperLib.Topology.FixedPoint.coupledSpiralOp_selectedRoot_sub_eq_zero`,
  `PaperLib.Topology.FixedPoint.selectedRoot_coupledSpiralOp_sub_ofLp_zero_ne_zero`,
  `PaperLib.Topology.FixedPoint.selectedRoot_coupledSpiralOp_sub_ofLp_one_ne_zero`,
  `PaperLib.Topology.FixedPoint.exists_selectedRoot_coupled_two_dim`: concrete one- and
  two-dimensional evaluations and non-vacuity theorems.

## References

* L. E. J. Brouwer, *Über Abbildung von Mannigfaltigkeiten* (1911), Mathematische Annalen 71,
  97-115, doi:10.1007/bf01456931.
* S. Banach, *Sur les opérations dans les ensembles abstraits et leur application aux équations
  intégrales* (1922), Fundamenta Mathematicae 3, 133-181, doi:10.4064/fm-3-1-133-181.
* R. Temam, *Navier-Stokes Equations: Theory and Numerical Analysis* (2001), AMS Chelsea Publishing,
  Providence, RI, Ch. II, §1, Lemma 1.4, ISBN 0-8218-2737-5.
* A. Granas and J. Dugundji, *Fixed Point Theory* (2003), Springer Monographs in Mathematics, Ch. I,
  §1 (Contractions) & Ch. II, §4 (Brouwer Fixed Point Theorem), doi:10.1007/978-0-387-21593-8, ISBN
  0-387-00173-5.

## Tags

fixed point, closed ball selector, Banach contraction, Brouwer fixed-point theorem,
Temam acute-angle theorem, root localization
-/

public section

namespace PaperLib.Topology.FixedPoint

section ClosedBallFixedPoint

variable {E : Type*} [PseudoMetricSpace E] [Zero E]

/-- The canonical closed-ball fixed-point selector $\mathrm{closedBallFixedPoint}(r, T) \in E$ for a
self-map $T : E \to E$ on a pseudometric space with zero: selects a fixed point
$d \in \overline{B}(0, r)$ with $T(d) = d$ whenever one exists, and returns $0$ otherwise. -/
noncomputable def closedBallFixedPoint (r : ℝ) (T : E → E) : E := by
  classical exact if h : ∃ d ∈ Metric.closedBall (0 : E) r, T d = d then h.choose else 0

/-- Whenever $T$ admits a fixed point in $\overline{B}(0, r)$, `closedBallFixedPoint` belongs to
$\overline{B}(0, r)$. -/
theorem closedBallFixedPoint_mem_closedBall_of_exists
    {r : ℝ} {T : E → E} (h : ∃ d ∈ Metric.closedBall (0 : E) r, T d = d) :
    closedBallFixedPoint r T ∈ Metric.closedBall (0 : E) r := by
  classical
  dsimp only [closedBallFixedPoint]
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec.1

/-- Whenever $T$ admits a fixed point in $\overline{B}(0, r)$, `closedBallFixedPoint` is fixed by
$T$. -/
theorem closedBallFixedPoint_eq_of_exists
    {r : ℝ} {T : E → E} (h : ∃ d ∈ Metric.closedBall (0 : E) r, T d = d) :
    T (closedBallFixedPoint r T) = closedBallFixedPoint r T := by
  classical
  dsimp only [closedBallFixedPoint]
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec.2

/-- Fallback specification for `closedBallFixedPoint`: if $T$ has no fixed point in
$\overline{B}(0, r)$, then `closedBallFixedPoint` evaluates to $0$. -/
theorem closedBallFixedPoint_of_not_exists
    {r : ℝ} {T : E → E} (h : ¬ ∃ d ∈ Metric.closedBall (0 : E) r, T d = d) :
    closedBallFixedPoint r T = 0 := by
  classical
  dsimp only [closedBallFixedPoint]
  rw [dite_eq_right_of_eq_false (eq_false h)]

/-- Uniqueness specification for `closedBallFixedPoint`: if $d \in \overline{B}(0, r)$ is the
unique fixed point of $T : E \to E$ in $\overline{B}(0, r)$, then `closedBallFixedPoint` selects
$d$. -/
theorem closedBallFixedPoint_eq_of_unique
    {r : ℝ} {T : E → E} {d : E} (hd_mem : d ∈ Metric.closedBall (0 : E) r) (hd_eq : T d = d)
    (h_uniq : ∀ x ∈ Metric.closedBall (0 : E) r, T x = x → x = d) :
    closedBallFixedPoint r T = d := by
  have hex : ∃ x ∈ Metric.closedBall (0 : E) r, T x = x := ⟨d, hd_mem, hd_eq⟩
  exact h_uniq _ (closedBallFixedPoint_mem_closedBall_of_exists hex)
    (closedBallFixedPoint_eq_of_exists hex)

end ClosedBallFixedPoint

section SelectedRoot

variable {E : Type*} [PseudoMetricSpace E] [AddCommGroup E]

/-- The canonical shifted root selector $\mathrm{selectedRoot}(r, \beta_0, T) =
\beta_0 + \mathrm{closedBallFixedPoint}(r, T)$ associated with a base point $\beta_0 \in E$ and a
fixed-point operator $T : E \to E$ on an additive commutative group $E$ equipped with a
pseudometric. -/
noncomputable def selectedRoot (r : ℝ) (β₀ : E) (T : E → E) : E :=
  β₀ + closedBallFixedPoint r T

/-- Pointwise evaluation formula for `selectedRoot`. -/
lemma selectedRoot_apply (r : ℝ) (β₀ : E) (T : E → E) :
    selectedRoot r β₀ T = β₀ + closedBallFixedPoint r T := by
  rfl

/-- Evaluating `selectedRoot` at the zero base point recovers `closedBallFixedPoint`. -/
@[simp, grind =]
lemma selectedRoot_zero (r : ℝ) (T : E → E) :
    selectedRoot r (0 : E) T = closedBallFixedPoint r T :=
  zero_add (closedBallFixedPoint r T)

/-- Subtracting the base point $\beta_0$ from `selectedRoot` recovers `closedBallFixedPoint`. -/
@[simp, grind =]
lemma selectedRoot_sub_eq_closedBallFixedPoint (r : ℝ) (β₀ : E) (T : E → E) :
    selectedRoot r β₀ T - β₀ = closedBallFixedPoint r T :=
  add_sub_cancel_left β₀ (closedBallFixedPoint r T)

/-- Fallback specification for `selectedRoot`: if $T$ has no fixed point in $\overline{B}(0, r)$,
then `selectedRoot` defaults to the base point $\beta_0$. -/
theorem selectedRoot_of_not_exists {r : ℝ} (β₀ : E) {T : E → E}
    (h : ¬ ∃ d ∈ Metric.closedBall (0 : E) r, T d = d) :
    selectedRoot r β₀ T = β₀ := by
  rw [selectedRoot_apply, closedBallFixedPoint_of_not_exists h, add_zero]

/-- Closed-ball localization for `selectedRoot`: whenever $T : E \to E$ admits a fixed point in
$\overline{B}(0, r)$, the displacement `selectedRoot` minus $\beta_0$ belongs to
$\overline{B}(0, r)$. -/
theorem selectedRoot_sub_mem_closedBall_of_exists {r : ℝ} (β₀ : E) {T : E → E}
    (h : ∃ d ∈ Metric.closedBall (0 : E) r, T d = d) :
    selectedRoot r β₀ T - β₀ ∈ Metric.closedBall (0 : E) r := by
  rw [selectedRoot_sub_eq_closedBallFixedPoint]
  exact closedBallFixedPoint_mem_closedBall_of_exists h

/-- Fixed-point equation for `selectedRoot`: whenever $T : E \to E$ admits a fixed point in
$\overline{B}(0, r)$, the displacement `selectedRoot` minus $\beta_0$ is fixed by $T$. -/
theorem selectedRoot_sub_fixedPoint_of_exists {r : ℝ} (β₀ : E) {T : E → E}
    (h : ∃ d ∈ Metric.closedBall (0 : E) r, T d = d) :
    T (selectedRoot r β₀ T - β₀) = selectedRoot r β₀ T - β₀ := by
  rw [selectedRoot_sub_eq_closedBallFixedPoint]
  exact closedBallFixedPoint_eq_of_exists h

/-- Uniqueness specification for `selectedRoot`: if $d \in \overline{B}(0, r)$ is the unique fixed
point of $T : E \to E$ in $\overline{B}(0, r)$, then `selectedRoot` evaluates to $\beta_0 + d$. -/
theorem selectedRoot_eq_of_unique {r : ℝ} (β₀ : E) {T : E → E} {d : E}
    (hd_mem : d ∈ Metric.closedBall (0 : E) r) (hd_eq : T d = d)
    (h_uniq : ∀ x ∈ Metric.closedBall (0 : E) r, T x = x → x = d) :
    selectedRoot r β₀ T = β₀ + d := by
  rw [selectedRoot_apply, closedBallFixedPoint_eq_of_unique hd_mem hd_eq h_uniq]

end SelectedRoot

section ShiftedResidualStep

/-- The shifted residual fixed-point step $d \mapsto d - P(\beta_0 + d)$ converting zeros of
$P : E \to E$ near a base point $\beta_0 \in E$ into fixed points of displacements $d \in E$. -/
def shiftedResidualStep {E : Type*} [Add E] [Sub E] (β₀ : E) (P : E → E) (d : E) : E :=
  d - P (β₀ + d)

/-- Pointwise evaluation formula for `shiftedResidualStep`. -/
lemma shiftedResidualStep_apply {E : Type*} [Add E] [Sub E] (β₀ : E) (P : E → E) (d : E) :
    shiftedResidualStep β₀ P d = d - P (β₀ + d) := by
  rfl

/-- Fixed points of `shiftedResidualStep β₀ P` correspond to zeros of $P$ shifted by $\beta_0$. -/
@[simp]
lemma shiftedResidualStep_eq_self_iff {E : Type*} [AddGroup E] (β₀ : E) (P : E → E) (d : E) :
    shiftedResidualStep β₀ P d = d ↔ P (β₀ + d) = 0 :=
  sub_eq_self

/-- Continuity of `shiftedResidualStep β₀ P` for a continuous operator $P$. -/
@[fun_prop]
lemma continuous_shiftedResidualStep {E : Type*} [TopologicalSpace E] [Add E] [Sub E]
    [ContinuousAdd E] [ContinuousSub E] {β₀ : E} {P : E → E} (hP : Continuous P) :
    Continuous (shiftedResidualStep β₀ P) := by
  change Continuous fun d ↦ d - P (β₀ + d)
  fun_prop

end ShiftedResidualStep

section ContractionSelector

open Set

/-- Uniqueness of the closed-ball fixed point under contraction: if the restriction of $T$ to
$\overline{B}(0, r)$ is `ContractingWith` $K$, then any fixed point $d \in \overline{B}(0, r)$ of
$T$ equals `closedBallFixedPoint`. -/
theorem eq_closedBallFixedPoint_of_contractingWith {E : Type*} [MetricSpace E] [Zero E]
    {r : ℝ} {T : E → E} {K : NNReal}
    (h_maps : MapsTo T (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r))
    (h_contr : ContractingWith K
      (h_maps.restrict T (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r)))
    {d : E} (hd_mem : d ∈ Metric.closedBall (0 : E) r) (hd_eq : T d = d) :
    d = closedBallFixedPoint r T := by
  refine (closedBallFixedPoint_eq_of_unique hd_mem hd_eq fun x hx_mem hx_eq ↦ ?_).symm
  have h_sub : (⟨x, hx_mem⟩ : Metric.closedBall (0 : E) r) = ⟨d, hd_mem⟩ :=
    h_contr.fixedPoint_unique' (Subtype.ext hx_eq) (Subtype.ext hd_eq)
  exact congrArg Subtype.val h_sub

/-- **Banach contraction fixed-point existence on a closed ball**: in any complete metric space $E$
with $0 \in E$, if $r \ge 0$, $T : E \to E$ maps $\overline{B}(0, r)$ into itself, and the
restriction of $T$ to $\overline{B}(0, r)$ is `ContractingWith` $K$, then there exists a fixed
point $d \in \overline{B}(0, r)$ with $T(d) = d$. -/
theorem exists_fixedPoint_closedBall_of_contractingWith
    {E : Type*} [MetricSpace E] [CompleteSpace E] [Zero E]
    {r : ℝ} (hr : 0 ≤ r) {T : E → E} {K : NNReal}
    (h_maps : MapsTo T (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r))
    (h_contr : ContractingWith K
      (h_maps.restrict T (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r))) :
    ∃ d ∈ Metric.closedBall (0 : E) r, T d = d := by
  obtain ⟨d, hd_mem, hd_fp, -, -⟩ := h_contr.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete h_maps (Metric.mem_closedBall_self hr) (edist_ne_top _ _)
  exact ⟨d, hd_mem, hd_fp.eq⟩

/-- Under Banach contraction hypotheses on $\overline{B}(0, r)$, `closedBallFixedPoint` lies in
$\overline{B}(0, r)$. -/
theorem closedBallFixedPoint_mem_closedBall_of_contractingWith
    {E : Type*} [MetricSpace E] [CompleteSpace E] [Zero E]
    {r : ℝ} (hr : 0 ≤ r) {T : E → E} {K : NNReal}
    (h_maps : MapsTo T (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r))
    (h_contr : ContractingWith K
      (h_maps.restrict T (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r))) :
    closedBallFixedPoint r T ∈ Metric.closedBall (0 : E) r :=
  closedBallFixedPoint_mem_closedBall_of_exists
    (exists_fixedPoint_closedBall_of_contractingWith hr h_maps h_contr)

/-- Under Banach contraction hypotheses on $\overline{B}(0, r)$, `closedBallFixedPoint` is fixed
by $T$. -/
theorem closedBallFixedPoint_eq_of_contractingWith
    {E : Type*} [MetricSpace E] [CompleteSpace E] [Zero E]
    {r : ℝ} (hr : 0 ≤ r) {T : E → E} {K : NNReal}
    (h_maps : MapsTo T (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r))
    (h_contr : ContractingWith K
      (h_maps.restrict T (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r))) :
    T (closedBallFixedPoint r T) = closedBallFixedPoint r T :=
  closedBallFixedPoint_eq_of_exists
    (exists_fixedPoint_closedBall_of_contractingWith hr h_maps h_contr)

/-- Uniqueness of `selectedRoot` under contraction: if the restriction of $T$ to
$\overline{B}(0, r)$ is `ContractingWith` $K$, then for any fixed point $d \in \overline{B}(0, r)$
of $T$, $\beta_0 + d = \mathrm{selectedRoot}(r, \beta_0, T)$. -/
theorem eq_selectedRoot_of_contractingWith {E : Type*} [MetricSpace E] [AddCommGroup E]
    {r : ℝ} (β₀ : E) {T : E → E} {K : NNReal}
    (h_maps : MapsTo T (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r))
    (h_contr : ContractingWith K
      (h_maps.restrict T (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r)))
    {d : E} (hd_mem : d ∈ Metric.closedBall (0 : E) r) (hd_eq : T d = d) :
    β₀ + d = selectedRoot r β₀ T := by
  rw [selectedRoot_apply, eq_closedBallFixedPoint_of_contractingWith h_maps h_contr hd_mem hd_eq]

/-- Under Banach contraction hypotheses on $\overline{B}(0, r)$, the displacement of `selectedRoot`
from $\beta_0$ belongs to $\overline{B}(0, r)$. -/
theorem selectedRoot_sub_mem_closedBall_of_contractingWith
    {E : Type*} [MetricSpace E] [CompleteSpace E] [AddCommGroup E]
    {r : ℝ} (hr : 0 ≤ r) (β₀ : E) {T : E → E} {K : NNReal}
    (h_maps : MapsTo T (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r))
    (h_contr : ContractingWith K
      (h_maps.restrict T (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r))) :
    selectedRoot r β₀ T - β₀ ∈ Metric.closedBall (0 : E) r :=
  selectedRoot_sub_mem_closedBall_of_exists β₀
    (exists_fixedPoint_closedBall_of_contractingWith hr h_maps h_contr)

/-- Under Banach contraction hypotheses on $\overline{B}(0, r)$, the displacement of `selectedRoot`
from $\beta_0$ is fixed by $T$. -/
theorem selectedRoot_sub_fixedPoint_of_contractingWith
    {E : Type*} [MetricSpace E] [CompleteSpace E] [AddCommGroup E]
    {r : ℝ} (hr : 0 ≤ r) (β₀ : E) {T : E → E} {K : NNReal}
    (h_maps : MapsTo T (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r))
    (h_contr : ContractingWith K
      (h_maps.restrict T (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r))) :
    T (selectedRoot r β₀ T - β₀) = selectedRoot r β₀ T - β₀ :=
  selectedRoot_sub_fixedPoint_of_exists β₀
    (exists_fixedPoint_closedBall_of_contractingWith hr h_maps h_contr)

end ContractionSelector

section BrouwerSelector

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_fixedPoint_closedBall_zero_of_continuousOn
    {r : ℝ} (hr : 0 ≤ r) {T : E → E}
    (h_cont : ContinuousOn T (Metric.closedBall (0 : E) r))
    (h_maps : MapsTo T (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r)) :
    ∃ d ∈ Metric.closedBall (0 : E) r, T d = d := by
  obtain ⟨d, hd_mem, hd_fp⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (isCompact_closedBall (0 : E) r) (convex_closedBall (0 : E) r)
    (Metric.nonempty_closedBall.mpr hr) h_cont h_maps
  exact ⟨d, hd_mem, hd_fp.eq⟩

/-- Under Brouwer fixed-point hypotheses on $\overline{B}(0, r)$ in any finite-dimensional real
normed space $E$, `closedBallFixedPoint` lies in $\overline{B}(0, r)$. -/
theorem closedBallFixedPoint_mem_closedBall_of_continuousOn
    {r : ℝ} (hr : 0 ≤ r) {T : E → E}
    (h_cont : ContinuousOn T (Metric.closedBall (0 : E) r))
    (h_maps : MapsTo T (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r)) :
    closedBallFixedPoint r T ∈ Metric.closedBall (0 : E) r :=
  closedBallFixedPoint_mem_closedBall_of_exists
    (exists_fixedPoint_closedBall_zero_of_continuousOn hr h_cont h_maps)

/-- Under Brouwer fixed-point hypotheses on $\overline{B}(0, r)$ in any finite-dimensional real
normed space $E$, `closedBallFixedPoint` is fixed by $T$. -/
theorem closedBallFixedPoint_eq_of_continuousOn
    {r : ℝ} (hr : 0 ≤ r) {T : E → E}
    (h_cont : ContinuousOn T (Metric.closedBall (0 : E) r))
    (h_maps : MapsTo T (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r)) :
    T (closedBallFixedPoint r T) = closedBallFixedPoint r T :=
  closedBallFixedPoint_eq_of_exists
    (exists_fixedPoint_closedBall_zero_of_continuousOn hr h_cont h_maps)

/-- Under Brouwer fixed-point hypotheses on $\overline{B}(0, r)$ in any finite-dimensional real
normed space $E$, the displacement of `selectedRoot` from $\beta_0$ belongs to
$\overline{B}(0, r)$. -/
theorem selectedRoot_sub_mem_closedBall_of_continuousOn
    {r : ℝ} (hr : 0 ≤ r) (β₀ : E) {T : E → E}
    (h_cont : ContinuousOn T (Metric.closedBall (0 : E) r))
    (h_maps : MapsTo T (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r)) :
    selectedRoot r β₀ T - β₀ ∈ Metric.closedBall (0 : E) r :=
  selectedRoot_sub_mem_closedBall_of_exists β₀
    (exists_fixedPoint_closedBall_zero_of_continuousOn hr h_cont h_maps)

/-- Under Brouwer fixed-point hypotheses on $\overline{B}(0, r)$ in any finite-dimensional real
normed space $E$, the displacement of `selectedRoot` from $\beta_0$ is fixed by $T$. -/
theorem selectedRoot_sub_fixedPoint_of_continuousOn
    {r : ℝ} (hr : 0 ≤ r) (β₀ : E) {T : E → E}
    (h_cont : ContinuousOn T (Metric.closedBall (0 : E) r))
    (h_maps : MapsTo T (Metric.closedBall (0 : E) r) (Metric.closedBall (0 : E) r)) :
    T (selectedRoot r β₀ T - β₀) = selectedRoot r β₀ T - β₀ :=
  selectedRoot_sub_fixedPoint_of_exists β₀
    (exists_fixedPoint_closedBall_zero_of_continuousOn hr h_cont h_maps)

end BrouwerSelector

section TemamSelector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_shiftedResidualStep_fixedPoint
    {r : ℝ} (hr : 0 < r) (β₀ : E) {P : E → E}
    (hP : ContinuousOn P (Metric.closedBall β₀ r))
    (hpos : ∀ d : E, ‖d‖ = r → 0 < inner ℝ (P (β₀ + d)) d) :
    ∃ d ∈ Metric.closedBall (0 : E) r, shiftedResidualStep β₀ P d = d := by
  have hQ_cont : ContinuousOn (fun d ↦ P (β₀ + d)) (Metric.closedBall (0 : E) r) := by
    refine hP.comp (continuous_const.add continuous_id).continuousOn fun d hd ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hd
    rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  obtain ⟨d₀, hd₀_norm, hd₀_zero⟩ :=
    exists_zero_of_inner_pos_on_sphere_of_continuousOn hr hQ_cont hpos
  exact ⟨d₀, by rwa [Metric.mem_closedBall, dist_zero_right],
    (shiftedResidualStep_eq_self_iff β₀ P d₀).mpr hd₀_zero⟩

/-- **Shifted Temam root-localization bound via `selectedRoot`**: in any finite-dimensional real
inner product space $E$, if $r > 0$, $P : E \to E$ is continuous on $\overline{B}(\beta_0, r)$, and
$\langle P(\beta_0 + d), d \rangle_{\mathbb{R}} > 0$ for all $d \in E$ with $\|d\| = r$, then
$\hat{\beta} := \mathrm{selectedRoot}(r, \beta_0, \mathrm{shiftedResidualStep}(\beta_0, P))$
satisfies $\|\hat{\beta} - \beta_0\| \le r$. -/
theorem norm_selectedRoot_sub_le_of_inner_pos_on_sphere
    {r : ℝ} (hr : 0 < r) (β₀ : E) {P : E → E}
    (hP : ContinuousOn P (Metric.closedBall β₀ r))
    (hpos : ∀ d : E, ‖d‖ = r → 0 < inner ℝ (P (β₀ + d)) d) :
    ‖selectedRoot r β₀ (shiftedResidualStep β₀ P) - β₀‖ ≤ r := by
  have hex := exists_shiftedResidualStep_fixedPoint hr β₀ hP hpos
  have hmem := selectedRoot_sub_mem_closedBall_of_exists β₀ hex
  rwa [Metric.mem_closedBall, dist_zero_right] at hmem

/-- **Shifted Temam exact-root selection via `selectedRoot`**: in any finite-dimensional real inner
product space $E$, if $r > 0$, $P : E \to E$ is continuous on $\overline{B}(\beta_0, r)$, and
$\langle P(\beta_0 + d), d \rangle_{\mathbb{R}} > 0$ for all $d \in E$ with $\|d\| = r$, then
$\hat{\beta} := \mathrm{selectedRoot}(r, \beta_0, \mathrm{shiftedResidualStep}(\beta_0, P))$
satisfies $P(\hat{\beta}) = 0$. -/
theorem apply_selectedRoot_eq_zero_of_inner_pos_on_sphere
    {r : ℝ} (hr : 0 < r) (β₀ : E) {P : E → E}
    (hP : ContinuousOn P (Metric.closedBall β₀ r))
    (hpos : ∀ d : E, ‖d‖ = r → 0 < inner ℝ (P (β₀ + d)) d) :
    P (selectedRoot r β₀ (shiftedResidualStep β₀ P)) = 0 := by
  have hex := exists_shiftedResidualStep_fixedPoint hr β₀ hP hpos
  have hfp := selectedRoot_sub_fixedPoint_of_exists β₀ hex
  have hzero := (shiftedResidualStep_eq_self_iff β₀ P _).mp hfp
  rwa [add_sub_cancel] at hzero

end TemamSelector

section ConcreteEvaluations

open Set

/-- Concrete evaluation of `closedBallFixedPoint` on the affine contraction
$T(x) = \frac{1}{2}x + \frac{1}{4}$ on $\overline{B}(0, 1) \subset \mathbb{R}$, selecting the
unique nonzero fixed point $\frac{1}{2}$. -/
theorem closedBallFixedPoint_affine_half :
    closedBallFixedPoint 1 (fun x : ℝ ↦ (1 / 2 : ℝ) * x + 1 / 4) = 1 / 2 := by
  refine closedBallFixedPoint_eq_of_unique ?_ (by norm_num) fun x _ hx ↦ by linarith
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  norm_num

/-- Concrete evaluation of `selectedRoot` on the affine contraction
$T(x) = \frac{1}{2}x + \frac{1}{4}$ on $\overline{B}(0, 1) \subset \mathbb{R}$, yielding
$\beta_0 + \frac{1}{2}$. -/
theorem selectedRoot_affine_half (β₀ : ℝ) :
    selectedRoot 1 β₀ (fun x : ℝ ↦ (1 / 2 : ℝ) * x + 1 / 4) = β₀ + 1 / 2 := by
  refine selectedRoot_eq_of_unique β₀ ?_ (by norm_num) fun x _ hx ↦ by linarith
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  norm_num

/-- Concrete fallback evaluation of `closedBallFixedPoint` on the fixed-point-free translation
$x \mapsto x + 2$ on $\overline{B}(0, 1) \subset \mathbb{R}$, returning $0$. -/
theorem closedBallFixedPoint_add_two_eq_zero :
    closedBallFixedPoint 1 (fun x : ℝ ↦ x + 2) = 0 := by
  refine closedBallFixedPoint_of_not_exists ?_
  rintro ⟨x, -, hx⟩
  linarith

/-- Concrete fallback evaluation of `selectedRoot` on the fixed-point-free translation
$x \mapsto x + 2$ on $\overline{B}(0, 1) \subset \mathbb{R}$, returning $\beta_0$. -/
theorem selectedRoot_add_two_eq_self (β₀ : ℝ) :
    selectedRoot 1 β₀ (fun x : ℝ ↦ x + 2) = β₀ := by
  refine selectedRoot_of_not_exists β₀ ?_
  rintro ⟨x, -, hx⟩
  linarith

/-- Non-vacuity witness for `selectedRoot` in dimension $1$: for every base point
$\beta_0 \in \mathbb{R}$, there exists a continuous self-map $T$ of
$\overline{B}(0, 1) \subset \mathbb{R}$ whose selected root satisfies the fixed-point equation with
a strictly nonzero displacement from $\beta_0$. -/
theorem exists_selectedRoot_sub_ne_zero (β₀ : ℝ) :
    ∃ T : ℝ → ℝ,
      MapsTo T (Metric.closedBall (0 : ℝ) 1) (Metric.closedBall (0 : ℝ) 1) ∧
      ContinuousOn T (Metric.closedBall (0 : ℝ) 1) ∧
      T (selectedRoot 1 β₀ T - β₀) = selectedRoot 1 β₀ T - β₀ ∧
      selectedRoot 1 β₀ T ≠ β₀ := by
  let T : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x + 1 / 4
  have h_maps : MapsTo T (Metric.closedBall (0 : ℝ) 1) (Metric.closedBall (0 : ℝ) 1) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hx ⊢
    exact ⟨by dsimp only [T]; linarith, by dsimp only [T]; linarith⟩
  have h_cont : ContinuousOn T (Metric.closedBall (0 : ℝ) 1) := by
    dsimp only [T]
    fun_prop
  refine ⟨T, h_maps, h_cont, ?_, ?_⟩
  · exact selectedRoot_sub_fixedPoint_of_continuousOn zero_le_one β₀ h_cont h_maps
  · rw [selectedRoot_affine_half β₀]
    linarith

/-- Non-separable cubic rotational perturbation operator on the two-dimensional Euclidean space
$\mathbb{R}^2 = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$:
$G(\xi)_0 = \xi_0 - \xi_1 \|\xi\|^2 - \frac{1}{2}$ and
$G(\xi)_1 = \xi_1 + \xi_0 \|\xi\|^2$. -/
noncomputable def coupledSpiralOp (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then ξ.ofLp 0 - ξ.ofLp 1 * ‖ξ‖ ^ 2 - 1 / 2
    else ξ.ofLp 1 + ξ.ofLp 0 * ‖ξ‖ ^ 2

/-- Zeroth coordinate formula for `coupledSpiralOp`. -/
@[simp, grind =]
lemma coupledSpiralOp_ofLp_zero (ξ : EuclideanSpace ℝ (Fin 2)) :
    (coupledSpiralOp ξ).ofLp 0 = ξ.ofLp 0 - ξ.ofLp 1 * ‖ξ‖ ^ 2 - 1 / 2 := by
  rfl

/-- First coordinate formula for `coupledSpiralOp`. -/
@[simp, grind =]
lemma coupledSpiralOp_ofLp_one (ξ : EuclideanSpace ℝ (Fin 2)) :
    (coupledSpiralOp ξ).ofLp 1 = ξ.ofLp 1 + ξ.ofLp 0 * ‖ξ‖ ^ 2 := by
  rfl

/-- Continuity of the coupled two-dimensional cubic operator `coupledSpiralOp`. -/
@[fun_prop]
lemma continuous_coupledSpiralOp : Continuous coupledSpiralOp := by
  change Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (fun i : Fin 2 ↦
    if i = 0 then ξ.ofLp 0 - ξ.ofLp 1 * ‖ξ‖ ^ 2 - 1 / 2
    else ξ.ofLp 1 + ξ.ofLp 0 * ‖ξ‖ ^ 2)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    fun_prop
  · simp only [hi, ↓reduceIte]
    fun_prop

/-- Inner-product identity for `coupledSpiralOp`: skew-symmetric cancellation of the cubic
rotational terms gives $\langle G(\xi), \xi \rangle_{\mathbb{R}} = \|\xi\|^2 - \frac{1}{2}\xi_0$. -/
lemma inner_coupledSpiralOp (ξ : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (coupledSpiralOp ξ) ξ = ‖ξ‖ ^ 2 - (1 / 2 : ℝ) * ξ.ofLp 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [coupledSpiralOp_ofLp_zero, coupledSpiralOp_ofLp_one, Fin.isValue, RCLike.inner_apply,
    conj_trivial, Real.norm_eq_abs, sq_abs]
  ring

private lemma inner_coupledSpiralOp_pos_on_unit_sphere
    (d : EuclideanSpace ℝ (Fin 2)) (hd : ‖d‖ = 1) :
    0 < inner ℝ (coupledSpiralOp d) d := by
  rw [inner_coupledSpiralOp, hd]
  have hd0 : |d.ofLp 0| ≤ 1 := by
    have hsq : d.ofLp 0 ^ 2 ≤ 1 := by
      have hsum : ‖d‖ ^ 2 = d.ofLp 0 ^ 2 + d.ofLp 1 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
      rw [hd] at hsum
      nlinarith [sq_nonneg (d.ofLp 1)]
    exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq)
  linarith [(abs_le.mp hd0).2]

/-- Norm localization for the root of the shifted operator $P(\beta) = G(\beta - \beta_0)$
selected via `selectedRoot` and `shiftedResidualStep`: for every $\beta_0 \in \mathbb{R}^2$,
the displacement from $\beta_0$ has norm at most $1$. -/
theorem norm_selectedRoot_coupledSpiralOp_sub_le (β₀ : EuclideanSpace ℝ (Fin 2)) :
    ‖selectedRoot 1 β₀ (shiftedResidualStep β₀ (fun β ↦ coupledSpiralOp (β - β₀))) - β₀‖ ≤ 1 := by
  have hP_cont : Continuous (fun β : EuclideanSpace ℝ (Fin 2) ↦ coupledSpiralOp (β - β₀)) := by
    fun_prop
  refine norm_selectedRoot_sub_le_of_inner_pos_on_sphere zero_lt_one β₀ hP_cont.continuousOn
    fun d hd ↦ ?_
  rw [add_sub_cancel_left]
  exact inner_coupledSpiralOp_pos_on_unit_sphere d hd

/-- Exact root equation for the shifted operator $P(\beta) = G(\beta - \beta_0)$ selected via
`selectedRoot` and `shiftedResidualStep`: for every $\beta_0 \in \mathbb{R}^2$,
$G(\hat{\beta} - \beta_0) = 0$. -/
theorem coupledSpiralOp_selectedRoot_sub_eq_zero (β₀ : EuclideanSpace ℝ (Fin 2)) :
    coupledSpiralOp
      (selectedRoot 1 β₀ (shiftedResidualStep β₀ (fun β ↦ coupledSpiralOp (β - β₀))) - β₀) = 0 := by
  have hP_cont : Continuous (fun β : EuclideanSpace ℝ (Fin 2) ↦ coupledSpiralOp (β - β₀)) := by
    fun_prop
  refine apply_selectedRoot_eq_zero_of_inner_pos_on_sphere zero_lt_one β₀ hP_cont.continuousOn
    fun d hd ↦ ?_
  rw [add_sub_cancel_left]
  exact inner_coupledSpiralOp_pos_on_unit_sphere d hd

/-- Nonvanishing of the zeroth displacement coordinate of the selected root of the shifted
operator $P(\beta) = G(\beta - \beta_0)$ on $\mathbb{R}^2$. -/
theorem selectedRoot_coupledSpiralOp_sub_ofLp_zero_ne_zero (β₀ : EuclideanSpace ℝ (Fin 2)) :
    (selectedRoot 1 β₀ (shiftedResidualStep β₀ (fun β ↦ coupledSpiralOp (β - β₀))) - β₀).ofLp 0 ≠
      0 := by
  let u := selectedRoot 1 β₀ (shiftedResidualStep β₀ (fun β ↦ coupledSpiralOp (β - β₀))) - β₀
  have hcu : coupledSpiralOp u = 0 := coupledSpiralOp_selectedRoot_sub_eq_zero β₀
  have hu0_eq : u.ofLp 0 - u.ofLp 1 * ‖u‖ ^ 2 - 1 / 2 = 0 := by
    simpa only [coupledSpiralOp_ofLp_zero, WithLp.ofLp_zero, Pi.zero_apply] using
      congrArg (fun v ↦ v.ofLp 0) hcu
  have hu1_eq : u.ofLp 1 + u.ofLp 0 * ‖u‖ ^ 2 = 0 := by
    simpa only [coupledSpiralOp_ofLp_one, WithLp.ofLp_zero, Pi.zero_apply] using
      congrArg (fun v ↦ v.ofLp 1) hcu
  intro h0
  rw [h0] at hu0_eq hu1_eq
  simp only [zero_mul, add_zero] at hu1_eq
  rw [hu1_eq] at hu0_eq
  norm_num at hu0_eq

/-- Nonvanishing of the first displacement coordinate of the selected root of the shifted
operator $P(\beta) = G(\beta - \beta_0)$ on $\mathbb{R}^2$. -/
theorem selectedRoot_coupledSpiralOp_sub_ofLp_one_ne_zero (β₀ : EuclideanSpace ℝ (Fin 2)) :
    (selectedRoot 1 β₀ (shiftedResidualStep β₀ (fun β ↦ coupledSpiralOp (β - β₀))) - β₀).ofLp 1 ≠
      0 := by
  let u := selectedRoot 1 β₀ (shiftedResidualStep β₀ (fun β ↦ coupledSpiralOp (β - β₀))) - β₀
  have hu0_ne : u.ofLp 0 ≠ 0 := selectedRoot_coupledSpiralOp_sub_ofLp_zero_ne_zero β₀
  have hcu : coupledSpiralOp u = 0 := coupledSpiralOp_selectedRoot_sub_eq_zero β₀
  have hu1_eq : u.ofLp 1 + u.ofLp 0 * ‖u‖ ^ 2 = 0 := by
    simpa only [coupledSpiralOp_ofLp_one, WithLp.ofLp_zero, Pi.zero_apply] using
      congrArg (fun v ↦ v.ofLp 1) hcu
  intro h1
  rw [h1, zero_add, mul_eq_zero] at hu1_eq
  rcases hu1_eq with h0 | hn
  · exact hu0_ne h0
  · have hunorm : ‖u‖ = 0 := sq_eq_zero_iff.mp hn
    have hu_zero : u = 0 := norm_eq_zero.mp hunorm
    exact hu0_ne (by simp [hu_zero])

/-- Genuine two-dimensional non-vacuity and root-selection theorem on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$: for every base point $\beta_0$, there
exists a continuous coupled nonlinear operator $P$ whose root selected via `selectedRoot` and
`shiftedResidualStep` lies in $\overline{B}(\beta_0, 1)$, satisfies $P(\hat{\beta}) = 0$, and has
displacement $\hat{\beta} - \beta_0$ with both coordinates strictly nonzero. -/
theorem exists_selectedRoot_coupled_two_dim (β₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Continuous P ∧
      ‖selectedRoot 1 β₀ (shiftedResidualStep β₀ P) - β₀‖ ≤ 1 ∧
      P (selectedRoot 1 β₀ (shiftedResidualStep β₀ P)) = 0 ∧
      (selectedRoot 1 β₀ (shiftedResidualStep β₀ P) - β₀).ofLp 0 ≠ 0 ∧
      (selectedRoot 1 β₀ (shiftedResidualStep β₀ P) - β₀).ofLp 1 ≠ 0 :=
  ⟨fun β ↦ coupledSpiralOp (β - β₀), by fun_prop,
    norm_selectedRoot_coupledSpiralOp_sub_le β₀,
    coupledSpiralOp_selectedRoot_sub_eq_zero β₀,
    selectedRoot_coupledSpiralOp_sub_ofLp_zero_ne_zero β₀,
    selectedRoot_coupledSpiralOp_sub_ofLp_one_ne_zero β₀⟩

end ConcreteEvaluations

end PaperLib.Topology.FixedPoint
