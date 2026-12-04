module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences

/-!
# Jleli–Samet Perturbed Metric Spaces, Exact-Metric Topology, and Regularity

This module develops the foundational theory of Jleli–Samet perturbed metric spaces $(X, D, P)$,
their exact metric $d_{D,P} = D - P$, algebraic closure constructions, sequential convergence,
Cauchy sequences, sequential completeness, perturbed continuity, and perturbation regularity under
standard Lean axioms:

1. **Perturbed metrics, exact metric, and constructions**: `PaperLib.PerturbedMetric.exactDist`,
   `PaperLib.PerturbedMetric.IsPerturbedMetric`, elementary diagonal and separation inequalities,
   the canonical induced `MetricSpace` (`PaperLib.PerturbedMetric.IsPerturbedMetric.toMetricSpace`),
   canonical lifts from ordinary metric spaces
   (`PaperLib.PerturbedMetric.isPerturbedMetric_dist_zero`,
   `PaperLib.PerturbedMetric.isPerturbedMetric_dist_add`), closure under injective pullbacks,
   subspace restrictions, positive scaling, and nonnegative additive shifts, and non-degeneracy on
   nontrivial carriers (`PaperLib.PerturbedMetric.not_isPerturbedMetric_zero`).
2. **Sequential topology and perturbation regularity**: `PaperLib.PerturbedMetric.ConvergesTo`,
   `PaperLib.PerturbedMetric.IsConvergent`, `PaperLib.PerturbedMetric.IsCauchySeq`,
   `PaperLib.PerturbedMetric.IsComplete`, `PaperLib.PerturbedMetric.IsPerturbedContinuous`,
   `PaperLib.PerturbedMetric.IsExactMetricContinuous`, and
   `PaperLib.PerturbedMetric.IsFirstArgExactMetricLSC`.
3. **Sequential properties, exact-metric equivalences, and bound transfer**: uniqueness of perturbed
   limits, invariance under shifts and strictly increasing subsequences, summable perturbed-step
   Cauchy and tail-bound criteria, exact equivalences with topological and metric notions on
   `(X, d_{D,P})` together with direct `[MetricSpace X]` bridge lemmas for `dist + P`, sequential
   and perturbed-metric continuity characterizations of exact-metric continuity, and asymptotic
   upper-bound transfer under first-argument lower semicontinuity.

## Main definitions

- `PaperLib.PerturbedMetric.exactDist`, `PaperLib.PerturbedMetric.IsPerturbedMetric`,
  `PaperLib.PerturbedMetric.IsPerturbedMetric.toMetricSpace`: exact difference metric, perturbed
  metric predicate, and canonical induced `MetricSpace` structure.
- `PaperLib.PerturbedMetric.ConvergesTo`, `PaperLib.PerturbedMetric.IsConvergent`,
  `PaperLib.PerturbedMetric.IsCauchySeq`, `PaperLib.PerturbedMetric.IsComplete`: sequential
  convergence, Cauchy sequences, and sequential completeness in $(X, D, P)$.
- `PaperLib.PerturbedMetric.IsPerturbedContinuous`,
  `PaperLib.PerturbedMetric.IsExactMetricContinuous`,
  `PaperLib.PerturbedMetric.IsFirstArgExactMetricLSC`: perturbed continuity, exact-metric
  continuity, and first-argument exact-metric lower semicontinuity.

## Main results

- `PaperLib.PerturbedMetric.IsPerturbedMetric.perturbed_triangle`,
  `PaperLib.PerturbedMetric.isPerturbedMetric_dist_zero`,
  `PaperLib.PerturbedMetric.isPerturbedMetric_dist_add`: perturbed triangle inequality and
  canonical metric lifts.
- `PaperLib.PerturbedMetric.IsPerturbedMetric.pullback`,
  `PaperLib.PerturbedMetric.IsPerturbedMetric.subtype`,
  `PaperLib.PerturbedMetric.IsPerturbedMetric.smul_pos`,
  `PaperLib.PerturbedMetric.IsPerturbedMetric.add_nonneg`,
  `PaperLib.PerturbedMetric.not_isPerturbedMetric_zero`: closure constructions and non-degeneracy.
- `PaperLib.PerturbedMetric.IsPerturbedMetric.convergesTo_unique`,
  `PaperLib.PerturbedMetric.IsPerturbedMetric.exactDist_le_sum_of_step_le`,
  `PaperLib.PerturbedMetric.IsPerturbedMetric.isCauchySeq_of_summable_step`,
  `PaperLib.PerturbedMetric.IsPerturbedMetric.exactDist_le_tsum_of_step_le`,
  `PaperLib.PerturbedMetric.IsPerturbedMetric.isComplete_iff_completeSpace`: sequential
  uniqueness, summable-step Cauchy and tail bounds, and completeness equivalence.
- `PaperLib.PerturbedMetric.IsPerturbedMetric.isExactMetricContinuous_iff_seq`,
  `PaperLib.PerturbedMetric.IsPerturbedMetric.isExactMetricContinuous_iff_continuous_perturbed`,
  `PaperLib.PerturbedMetric.IsPerturbedMetric.le_of_isFirstArgExactMetricLSC_of_convergesTo`:
  continuity equivalences and asymptotic upper-bound transfer under lower semicontinuity.

## References

- M. Jleli and B. Samet, *On Banach's fixed point theorem in perturbed metric spaces*,
  J. Appl. Anal. Comput. **15** (2025), no. 2, 993–1001, `doi:10.11948/20240242`.
- W. Kirk and N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer, Cham, 2014,
  `doi:10.1007/978-3-319-10927-5`, `ISBN 978-3-319-10926-8`.
- R. Engelking, *General Topology*, Sigma Series in Pure Mathematics **6**, Heldermann Verlag,
  Berlin, 1989, `ISBN 3-88538-006-4`.

## Tags

perturbed metric space, exact metric, Cauchy sequence, completeness, lower semicontinuity
-/

public section

open Filter

namespace PaperLib.PerturbedMetric

/-! ### Perturbed Metrics, Exact Metric, and Algebraic Closure -/

section Basic

variable {X : Type*}

/-- The *exact metric* (or associated difference function) $d_{D,P}(x, y) = D(x, y) - P(x, y)$
associated to a discrepancy functional $D : X \times X \to \mathbb{R}$ and a perturbation mapping
$P : X \times X \to \mathbb{R}$. -/
@[expose] def exactDist (D P : X → X → ℝ) (x y : X) : ℝ := D x y - P x y

/-- Pointwise evaluation of `PaperLib.PerturbedMetric.exactDist`. -/
@[grind =]
lemma exactDist_apply (D P : X → X → ℝ) (x y : X) :
    exactDist D P x y = D x y - P x y := rfl

/-- A pair of functions $D, P : X \times X \to \mathbb{R}$ defines a *perturbed metric space*
$(X, D, P)$ if $D$ and $P$ are pointwise nonnegative and their exact metric
$d_{D,P} = D - P$ satisfies nonnegativity, point separation, symmetry, and the triangle
inequality. -/
@[expose] def IsPerturbedMetric (D P : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ D x y) ∧ (∀ x y, 0 ≤ P x y) ∧ (∀ x y, 0 ≤ exactDist D P x y) ∧
    (∀ x y, exactDist D P x y = 0 ↔ x = y) ∧
    (∀ x y, exactDist D P x y = exactDist D P y x) ∧
    ∀ x y z, exactDist D P x y ≤ exactDist D P x z + exactDist D P z y

/-- Unfolding characterization of `PaperLib.PerturbedMetric.IsPerturbedMetric`. -/
@[grind =]
lemma isPerturbedMetric_iff {D P : X → X → ℝ} :
    IsPerturbedMetric D P ↔
      (∀ x y, 0 ≤ D x y) ∧ (∀ x y, 0 ≤ P x y) ∧ (∀ x y, 0 ≤ exactDist D P x y) ∧
        (∀ x y, exactDist D P x y = 0 ↔ x = y) ∧
        (∀ x y, exactDist D P x y = exactDist D P y x) ∧
        ∀ x y z, exactDist D P x y ≤ exactDist D P x z + exactDist D P z y := Iff.rfl

/-- Nonnegativity of the perturbed metric $D$. -/
lemma IsPerturbedMetric.nonneg {D P : X → X → ℝ} (h : IsPerturbedMetric D P) (x y : X) :
    0 ≤ D x y := h.1 x y

/-- Nonnegativity of the perturbation mapping $P$. -/
lemma IsPerturbedMetric.pert_nonneg {D P : X → X → ℝ} (h : IsPerturbedMetric D P) (x y : X) :
    0 ≤ P x y := h.2.1 x y

/-- Nonnegativity of the exact metric $d_{D,P} = D - P$. -/
lemma IsPerturbedMetric.exactDist_nonneg {D P : X → X → ℝ} (h : IsPerturbedMetric D P) (x y : X) :
    0 ≤ exactDist D P x y := h.2.2.1 x y

/-- Point separation of the exact metric: $d_{D,P}(x, y) = 0$ if and only if $x = y$. -/
lemma IsPerturbedMetric.exactDist_eq_zero_iff {D P : X → X → ℝ} (h : IsPerturbedMetric D P)
    {x y : X} : exactDist D P x y = 0 ↔ x = y := h.2.2.2.1 x y

/-- Diagonal vanishing of the exact metric: $d_{D,P}(x, x) = 0$. -/
lemma IsPerturbedMetric.exactDist_self {D P : X → X → ℝ} (h : IsPerturbedMetric D P) (x : X) :
    exactDist D P x x = 0 := h.exactDist_eq_zero_iff.mpr rfl

/-- Distinct points have strictly positive exact distance $d_{D,P}(x, y) > 0$. -/
lemma IsPerturbedMetric.exactDist_pos_of_ne {D P : X → X → ℝ} (h : IsPerturbedMetric D P)
    {x y : X} (hxy : x ≠ y) : 0 < exactDist D P x y :=
  lt_of_le_of_ne (h.exactDist_nonneg x y) (Ne.symm (mt h.exactDist_eq_zero_iff.mp hxy))

/-- Symmetry of the exact metric: $d_{D,P}(x, y) = d_{D,P}(y, x)$. -/
lemma IsPerturbedMetric.exactDist_symm {D P : X → X → ℝ} (h : IsPerturbedMetric D P) (x y : X) :
    exactDist D P x y = exactDist D P y x := h.2.2.2.2.1 x y

/-- Triangle inequality for the exact metric:
$d_{D,P}(x, y) \le d_{D,P}(x, z) + d_{D,P}(z, y)$. -/
lemma IsPerturbedMetric.exactDist_triangle {D P : X → X → ℝ} (h : IsPerturbedMetric D P)
    (x y z : X) : exactDist D P x y ≤ exactDist D P x z + exactDist D P z y :=
  h.2.2.2.2.2 x y z

/-- Absorbed asymmetry identity in a perturbed metric space:
$D(x, y) - D(y, x) = P(x, y) - P(y, x)$. -/
theorem IsPerturbedMetric.sub_symm {D P : X → X → ℝ} (h : IsPerturbedMetric D P) (x y : X) :
    D x y - D y x = P x y - P y x := by
  have hsymm := h.exactDist_symm x y
  simp only [exactDist_apply] at hsymm
  linarith

/-- Perturbed triangle inequality:
$D(x, y) \le D(x, z) + D(z, y) + P(x, y) - P(x, z) - P(z, y)$. -/
theorem IsPerturbedMetric.perturbed_triangle {D P : X → X → ℝ} (h : IsPerturbedMetric D P)
    (x y z : X) : D x y ≤ D x z + D z y + P x y - P x z - P z y := by
  have htri := h.exactDist_triangle x y z
  simp only [exactDist_apply] at htri
  linarith

/-- Additive decomposition $d_{D,P}(x, y) + P(x, y) = D(x, y)$. -/
@[grind =]
lemma exactDist_add_pert (D P : X → X → ℝ) (x y : X) :
    exactDist D P x y + P x y = D x y :=
  sub_add_cancel (D x y) (P x y)

/-- In a perturbed metric space, the exact metric is bounded above by the perturbed metric:
$d_{D,P}(x, y) \le D(x, y)$. -/
theorem IsPerturbedMetric.exactDist_le {D P : X → X → ℝ} (h : IsPerturbedMetric D P) (x y : X) :
    exactDist D P x y ≤ D x y :=
  sub_le_self (D x y) (h.pert_nonneg x y)

/-- In a perturbed metric space, the perturbation is bounded above by the perturbed metric:
$P(x, y) \le D(x, y)$. -/
theorem IsPerturbedMetric.pert_le {D P : X → X → ℝ} (h : IsPerturbedMetric D P) (x y : X) :
    P x y ≤ D x y := by
  have hnn := h.exactDist_nonneg x y
  simp only [exactDist_apply] at hnn
  linarith

/-- Along the diagonal of a perturbed metric space, $D$ and $P$ agree: $D(x, x) = P(x, x)$. -/
theorem IsPerturbedMetric.diag_eq {D P : X → X → ℝ} (h : IsPerturbedMetric D P) (x : X) :
    D x x = P x x :=
  sub_eq_zero.mp (h.exactDist_self x)

/-- If $D(x, y) \le 0$ in a perturbed metric space, then $D(x, y)$, $P(x, y)$, and
$d_{D,P}(x, y)$ all vanish. -/
theorem IsPerturbedMetric.eq_zero_of_le_zero {D P : X → X → ℝ} (h : IsPerturbedMetric D P)
    {x y : X} (hle : D x y ≤ 0) :
    D x y = 0 ∧ P x y = 0 ∧ exactDist D P x y = 0 := by
  have hD : D x y = 0 := le_antisymm hle (h.nonneg x y)
  have hP : P x y = 0 := le_antisymm ((h.pert_le x y).trans hle) (h.pert_nonneg x y)
  have hd : exactDist D P x y = 0 := le_antisymm ((h.exactDist_le x y).trans hle)
    (h.exactDist_nonneg x y)
  exact ⟨hD, hP, hd⟩

/-- Point separation via $D$: if $D(x, y) \le 0$ in a perturbed metric space, then $x = y$. -/
theorem IsPerturbedMetric.eq_of_le_zero {D P : X → X → ℝ} (h : IsPerturbedMetric D P)
    {x y : X} (hle : D x y ≤ 0) : x = y :=
  h.exactDist_eq_zero_iff.mp (h.eq_zero_of_le_zero hle).2.2

/-- Distinct points in a perturbed metric space have strictly positive perturbed distance
$D(x, y) > 0$. -/
theorem IsPerturbedMetric.pos_of_ne {D P : X → X → ℝ} (h : IsPerturbedMetric D P)
    {x y : X} (hxy : x ≠ y) : 0 < D x y :=
  (h.exactDist_pos_of_ne hxy).trans_le (h.exactDist_le x y)

/-- Canonical `MetricSpace` structure on $X$ induced by a perturbed metric space $(X, D, P)$ with
distance `exactDist D P`. -/
@[expose, instance_reducible]
noncomputable def IsPerturbedMetric.toMetricSpace {D P : X → X → ℝ}
    (h : IsPerturbedMetric D P) : MetricSpace X where
  dist := exactDist D P
  dist_self := h.exactDist_self
  dist_comm := h.exactDist_symm
  dist_triangle x y z := h.exactDist_triangle x z y
  eq_of_dist_eq_zero := h.exactDist_eq_zero_iff.mp

/-- The distance function of `h.toMetricSpace` is definitionally `exactDist D P`. -/
@[simp]
lemma dist_toMetricSpace {D P : X → X → ℝ} (h : IsPerturbedMetric D P) (x y : X) :
    @dist X h.toMetricSpace.toDist x y = exactDist D P x y := rfl

/-- The exact metric of $(\mathrm{dist}, 0)$ on a metric space is `dist`. -/
@[simp]
lemma exactDist_dist_zero [MetricSpace X] :
    exactDist (dist : X → X → ℝ) (fun _ _ ↦ 0) = dist := by
  ext x y
  simp [exactDist_apply]

/-- Every metric space $(X, \mathrm{dist})$ is a perturbed metric space with zero perturbation
$(x, y) \mapsto 0$. -/
theorem isPerturbedMetric_dist_zero [MetricSpace X] :
    IsPerturbedMetric (dist : X → X → ℝ) (fun _ _ ↦ 0) := by
  refine ⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ le_rfl, fun _ _ ↦ ?_, fun _ _ ↦ ?_,
    fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp [exactDist_apply, dist_nonneg]
  · simp [exactDist_apply]
  · simp [exactDist_apply, dist_comm]
  · simpa [exactDist_apply] using dist_triangle x z y

/-- Inducing a `MetricSpace` from `isPerturbedMetric_dist_zero` recovers the ambient
`MetricSpace` structure on $X$. -/
theorem toMetricSpace_dist_zero [MetricSpace X] :
    (isPerturbedMetric_dist_zero (X := X)).toMetricSpace = ‹MetricSpace X› := by
  ext x y
  exact congr_fun₂ (exactDist_dist_zero (X := X)) x y

/-- Adding and subtracting any perturbation $P$ to `dist` recovers `dist` as the exact metric. -/
@[simp]
lemma exactDist_dist_add [MetricSpace X] (P : X → X → ℝ) :
    exactDist (fun x y ↦ dist x y + P x y) P = dist := by
  ext x y
  simp [exactDist_apply]

/-- For every metric space $(X, \mathrm{dist})$ and every nonnegative function
$P : X \times X \to \mathbb{R}$, the triple $(X, \mathrm{dist} + P, P)$ is a perturbed metric
space. -/
theorem isPerturbedMetric_dist_add [MetricSpace X] {P : X → X → ℝ} (hP : ∀ x y, 0 ≤ P x y) :
    IsPerturbedMetric (fun x y ↦ dist x y + P x y) P := by
  refine ⟨fun x y ↦ add_nonneg dist_nonneg (hP x y), hP, fun _ _ ↦ ?_, fun _ _ ↦ ?_,
    fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp [exactDist_apply, dist_nonneg]
  · simp [exactDist_apply]
  · simp [exactDist_apply, dist_comm]
  · simpa [exactDist_apply] using dist_triangle x z y

/-- Inducing a `MetricSpace` from `isPerturbedMetric_dist_add hP` recovers the ambient
`MetricSpace` structure on $X$. -/
theorem toMetricSpace_dist_add [MetricSpace X] {P : X → X → ℝ} (hP : ∀ x y, 0 ≤ P x y) :
    (isPerturbedMetric_dist_add hP).toMetricSpace = ‹MetricSpace X› := by
  ext x y
  exact congr_fun₂ (exactDist_dist_add P) x y

/-- Pulling back $D$ and $P$ along $f : Y \to X$ pulls back their exact metric. -/
@[simp]
lemma exactDist_pullback {Y : Type*} (D P : X → X → ℝ) (f : Y → X) :
    exactDist (fun y₁ y₂ ↦ D (f y₁) (f y₂)) (fun y₁ y₂ ↦ P (f y₁) (f y₂)) =
      fun y₁ y₂ ↦ exactDist D P (f y₁) (f y₂) := rfl

/-- Pulling back a perturbed metric space $(X, D, P)$ along an injective map $f : Y \to X$ yields a
perturbed metric space on $Y$. -/
theorem IsPerturbedMetric.pullback {Y : Type*} {D P : X → X → ℝ} (h : IsPerturbedMetric D P)
    {f : Y → X} (hf : Function.Injective f) :
    IsPerturbedMetric (fun y₁ y₂ ↦ D (f y₁) (f y₂)) (fun y₁ y₂ ↦ P (f y₁) (f y₂)) := by
  refine ⟨fun y₁ y₂ ↦ h.nonneg (f y₁) (f y₂), fun y₁ y₂ ↦ h.pert_nonneg (f y₁) (f y₂),
    fun y₁ y₂ ↦ h.exactDist_nonneg (f y₁) (f y₂), fun y₁ y₂ ↦ ?_,
    fun y₁ y₂ ↦ h.exactDist_symm (f y₁) (f y₂),
    fun y₁ y₂ y₃ ↦ h.exactDist_triangle (f y₁) (f y₂) (f y₃)⟩
  change exactDist D P (f y₁) (f y₂) = 0 ↔ y₁ = y₂
  rw [h.exactDist_eq_zero_iff, hf.eq_iff]

/-- Restricting a perturbed metric space $(X, D, P)$ to a subset $S \subseteq X$ equips $S$ with a
perturbed metric space structure. -/
theorem IsPerturbedMetric.subtype {D P : X → X → ℝ} (h : IsPerturbedMetric D P) (S : Set X) :
    IsPerturbedMetric (fun x y : S ↦ D x y) (fun x y : S ↦ P x y) :=
  h.pullback Subtype.val_injective

/-- Scaling $D$ and $P$ by a real constant $c$ scales their exact metric by $c$. -/
@[simp]
lemma exactDist_smul (c : ℝ) (D P : X → X → ℝ) :
    exactDist (c • D) (c • P) = c • exactDist D P := by
  ext x y
  simp [exactDist_apply, mul_sub]

/-- Positive scaling closure: if $(X, D, P)$ is a perturbed metric space and $c > 0$, then
$(X, c D, c P)$ is a perturbed metric space. -/
theorem IsPerturbedMetric.smul_pos {D P : X → X → ℝ} (h : IsPerturbedMetric D P) {c : ℝ}
    (hc : 0 < c) : IsPerturbedMetric (c • D) (c • P) := by
  refine ⟨fun x y ↦ mul_nonneg hc.le (h.nonneg x y),
    fun x y ↦ mul_nonneg hc.le (h.pert_nonneg x y),
    fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [exactDist_smul]
    exact mul_nonneg hc.le (h.exactDist_nonneg x y)
  · rw [exactDist_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_eq_zero,
      or_iff_right hc.ne', h.exactDist_eq_zero_iff]
  · rw [exactDist_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      h.exactDist_symm x y]
  · rw [exactDist_smul]
    simpa [Pi.smul_apply, mul_add] using
      mul_le_mul_of_nonneg_left (h.exactDist_triangle x y z) hc.le

/-- Adding the same function $Q : X \times X \to \mathbb{R}$ to both $D$ and $P$ leaves the exact
metric unchanged. -/
@[simp]
lemma exactDist_add_right (D P Q : X → X → ℝ) :
    exactDist (D + Q) (P + Q) = exactDist D P := by
  ext x y
  simp [exactDist_apply, add_sub_add_right_eq_sub]

/-- Nonnegative additive shift closure: if $(X, D, P)$ is a perturbed metric space and
$Q(x, y) \ge 0$ for all $x, y \in X$, then $(X, D + Q, P + Q)$ is a perturbed metric space. -/
theorem IsPerturbedMetric.add_nonneg {D P : X → X → ℝ} (h : IsPerturbedMetric D P)
    {Q : X → X → ℝ} (hQ : ∀ x y, 0 ≤ Q x y) :
    IsPerturbedMetric (D + Q) (P + Q) := by
  refine ⟨fun x y ↦ Left.add_nonneg (h.nonneg x y) (hQ x y),
    fun x y ↦ Left.add_nonneg (h.pert_nonneg x y) (hQ x y),
    fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simpa [exactDist_add_right] using h.exactDist_nonneg x y
  · simpa [exactDist_add_right] using h.exactDist_eq_zero_iff
  · simpa [exactDist_add_right] using h.exactDist_symm x y
  · simpa [exactDist_add_right] using h.exactDist_triangle x y z

/-- On any carrier with at least two distinct elements, the identically zero pair $(0, 0)$ is not a
perturbed metric. -/
theorem not_isPerturbedMetric_zero [Nontrivial X] :
    ¬ IsPerturbedMetric (fun _ _ : X ↦ (0 : ℝ)) (fun _ _ : X ↦ (0 : ℝ)) := by
  intro h
  rcases exists_pair_ne X with ⟨x, y, hxy⟩
  exact hxy (h.eq_of_le_zero le_rfl)

end Basic

/-! ### Perturbed Convergence, Cauchy Sequences, Completeness, and Perturbation Regularity -/

section TopologyDefs

variable {X : Type*}

/-- A sequence $(u_n)_{n \in \mathbb{N}}$ in $(X, D, P)$ *perturbed converges* to $l \in X$ if
$\lim_{n \to \infty} d_{D,P}(u_n, l) = 0$. -/
@[expose] def ConvergesTo (D P : X → X → ℝ) (u : ℕ → X) (l : X) : Prop :=
  Tendsto (fun n ↦ exactDist D P (u n) l) atTop (nhds 0)

/-- Unfolding characterization of `PaperLib.PerturbedMetric.ConvergesTo`. -/
@[grind =]
lemma convergesTo_iff {D P : X → X → ℝ} {u : ℕ → X} {l : X} :
    ConvergesTo D P u l ↔ Tendsto (fun n ↦ exactDist D P (u n) l) atTop (nhds 0) := Iff.rfl

/-- $\varepsilon$-$N$ characterization of perturbed convergence in a perturbed metric space. -/
theorem IsPerturbedMetric.convergesTo_iff_eps {D P : X → X → ℝ} (h : IsPerturbedMetric D P)
    {u : ℕ → X} {l : X} :
    ConvergesTo D P u l ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, exactDist D P (u n) l < ε := by
  rw [convergesTo_iff, Metric.tendsto_atTop]
  refine ⟨fun hu ε hε ↦ ?_, fun hu ε hε ↦ ?_⟩
  · rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (h.exactDist_nonneg (u n) l)] at hdist
  · rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h.exactDist_nonneg (u n) l)]
    exact hN n hn

/-- Every constant sequence perturbed converges to its constant value in a perturbed metric
space. -/
theorem IsPerturbedMetric.convergesTo_const {D P : X → X → ℝ} (h : IsPerturbedMetric D P)
    (c : X) : ConvergesTo D P (fun _ ↦ c) c := by
  simp only [convergesTo_iff, h.exactDist_self c, tendsto_const_nhds]

/-- A sequence $(u_n)_{n \in \mathbb{N}}$ is *perturbed convergent* in $(X, D, P)$ if it perturbed
converges to some $l \in X$. -/
@[expose] def IsConvergent (D P : X → X → ℝ) (u : ℕ → X) : Prop :=
  ∃ l, ConvergesTo D P u l

/-- Unfolding characterization of `PaperLib.PerturbedMetric.IsConvergent`. -/
@[grind =]
lemma isConvergent_iff {D P : X → X → ℝ} {u : ℕ → X} :
    IsConvergent D P u ↔ ∃ l, ConvergesTo D P u l := Iff.rfl

/-- Any sequence that perturbed converges to a limit $l \in X$ is perturbed convergent. -/
lemma ConvergesTo.isConvergent {D P : X → X → ℝ} {u : ℕ → X} {l : X}
    (hu : ConvergesTo D P u l) : IsConvergent D P u :=
  ⟨l, hu⟩

/-- A sequence $(u_n)_{n \in \mathbb{N}}$ in $(X, D, P)$ is a *perturbed Cauchy sequence* if for
every $\varepsilon > 0$ there exists $N \in \mathbb{N}$ such that $d_{D,P}(u_m, u_n) < \varepsilon$
for all $m, n \ge N$. -/
@[expose] def IsCauchySeq (D P : X → X → ℝ) (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, exactDist D P (u m) (u n) < ε

/-- Unfolding characterization of `PaperLib.PerturbedMetric.IsCauchySeq`. -/
@[grind =]
lemma isCauchySeq_iff {D P : X → X → ℝ} {u : ℕ → X} :
    IsCauchySeq D P u ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, exactDist D P (u m) (u n) < ε :=
  Iff.rfl

/-- Every constant sequence in a perturbed metric space is perturbed Cauchy. -/
theorem IsPerturbedMetric.isCauchySeq_const {D P : X → X → ℝ} (h : IsPerturbedMetric D P)
    (c : X) : IsCauchySeq D P (fun _ ↦ c) := by
  intro ε hε
  refine ⟨0, fun _ _ _ _ ↦ ?_⟩
  simpa [h.exactDist_self c] using hε

/-- A perturbed metric space $(X, D, P)$ is *sequentially complete* if every perturbed Cauchy
sequence in $(X, D, P)$ is perturbed convergent. -/
@[expose] def IsComplete (D P : X → X → ℝ) : Prop :=
  ∀ u : ℕ → X, IsCauchySeq D P u → IsConvergent D P u

/-- Unfolding characterization of `PaperLib.PerturbedMetric.IsComplete`. -/
@[grind =]
lemma isComplete_iff {D P : X → X → ℝ} :
    IsComplete D P ↔ ∀ u : ℕ → X, IsCauchySeq D P u → IsConvergent D P u := Iff.rfl

/-- A self-mapping $T : X \to X$ is *perturbed continuous* on $(X, D, P)$ if for every $x \in X$
and $\varepsilon > 0$ there exists $\delta > 0$ such that $d_{D,P}(y, x) < \delta$ implies
$d_{D,P}(T y, T x) < \varepsilon$ for all $y \in X$. -/
@[expose] def IsPerturbedContinuous (D P : X → X → ℝ) (T : X → X) : Prop :=
  ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, exactDist D P y x < δ → exactDist D P (T y) (T x) < ε

/-- Unfolding characterization of `PaperLib.PerturbedMetric.IsPerturbedContinuous`. -/
@[grind =]
lemma isPerturbedContinuous_iff {D P : X → X → ℝ} {T : X → X} :
    IsPerturbedContinuous D P T ↔
      ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, exactDist D P y x < δ → exactDist D P (T y) (T x) < ε := Iff.rfl

/-- A perturbed continuous self-mapping on a perturbed metric space preserves perturbed
convergence of sequences. -/
theorem IsPerturbedContinuous.convergesTo {D P : X → X → ℝ} {T : X → X}
    (hT : IsPerturbedContinuous D P T) (h : IsPerturbedMetric D P)
    {u : ℕ → X} {x : X} (hu : ConvergesTo D P u x) :
    ConvergesTo D P (fun n ↦ T (u n)) (T x) := by
  rw [h.convergesTo_iff_eps] at hu ⊢
  intro ε hε
  rcases hT x ε hε with ⟨δ, hδ, hTδ⟩
  rcases hu δ hδ with ⟨N, hN⟩
  exact ⟨N, fun n hn ↦ hTδ (u n) (hN n hn)⟩

/-- The perturbation mapping $P : X \times X \to \mathbb{R}$ is *exact-metric continuous* on
$(X, D, P)$ if it is jointly $\varepsilon$-$\delta$ continuous with respect to $d_{D,P}$. -/
@[expose] def IsExactMetricContinuous (D P : X → X → ℝ) : Prop :=
  ∀ x y, ∀ ε > 0, ∃ δ > 0, ∀ x' y',
    exactDist D P x' x < δ → exactDist D P y' y < δ → |P x' y' - P x y| < ε

/-- Unfolding characterization of `PaperLib.PerturbedMetric.IsExactMetricContinuous`. -/
@[grind =]
lemma isExactMetricContinuous_iff {D P : X → X → ℝ} :
    IsExactMetricContinuous D P ↔
      ∀ x y, ∀ ε > 0, ∃ δ > 0, ∀ x' y',
        exactDist D P x' x < δ → exactDist D P y' y < δ → |P x' y' - P x y| < ε := Iff.rfl

/-- The perturbation mapping $P : X \times X \to \mathbb{R}$ is *first-argument exact-metric lower
semicontinuous* on $(X, D, P)$ if for every $z, x \in X$ and $b < P(x, z)$ there exists
$\delta > 0$ such that $d_{D,P}(x', x) < \delta$ implies $b < P(x', z)$ for all $x' \in X$. -/
@[expose] def IsFirstArgExactMetricLSC (D P : X → X → ℝ) : Prop :=
  ∀ z x b, b < P x z → ∃ δ > 0, ∀ x', exactDist D P x' x < δ → b < P x' z

/-- Unfolding characterization of `PaperLib.PerturbedMetric.IsFirstArgExactMetricLSC`. -/
@[grind =]
lemma isFirstArgExactMetricLSC_iff {D P : X → X → ℝ} :
    IsFirstArgExactMetricLSC D P ↔
      ∀ z x b, b < P x z → ∃ δ > 0, ∀ x', exactDist D P x' x < δ → b < P x' z := Iff.rfl

end TopologyDefs

/-! ### Sequential Properties, Exact-Metric Equivalences, and LSC Bound Transfer -/

section TopologyProps

variable {X : Type*}

/-- Perturbed limits in a perturbed metric space are unique. -/
theorem IsPerturbedMetric.convergesTo_unique {D P : X → X → ℝ} (h : IsPerturbedMetric D P)
    {u : ℕ → X} {l₁ l₂ : X} (hl₁ : ConvergesTo D P u l₁) (hl₂ : ConvergesTo D P u l₂) :
    l₁ = l₂ := by
  let _ : MetricSpace X := h.toMetricSpace
  rw [convergesTo_iff] at hl₁ hl₂
  exact tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.mpr hl₁)
    (tendsto_iff_dist_tendsto_zero.mpr hl₂)

/-- Shifting a sequence by $k$ steps preserves perturbed convergence. -/
theorem ConvergesTo.shift {D P : X → X → ℝ} {u : ℕ → X} {l : X}
    (hu : ConvergesTo D P u l) (k : ℕ) : ConvergesTo D P (fun n ↦ u (n + k)) l :=
  hu.comp (tendsto_add_atTop_nat k)

/-- Shifting a sequence by $k$ steps preserves the perturbed Cauchy property. -/
theorem IsCauchySeq.shift {D P : X → X → ℝ} {u : ℕ → X}
    (hu : IsCauchySeq D P u) (k : ℕ) : IsCauchySeq D P (fun n ↦ u (n + k)) := by
  intro ε hε
  rcases hu ε hε with ⟨N, hN⟩
  exact ⟨N, fun m hm n hn ↦ hN (m + k) (Nat.le_add_right_of_le hm)
    (n + k) (Nat.le_add_right_of_le hn)⟩

/-- Every subsequence along a strictly increasing index map $\varphi : \mathbb{N} \to \mathbb{N}$
of a perturbed convergent sequence perturbed converges to the same limit. -/
theorem ConvergesTo.subseq {D P : X → X → ℝ} {u : ℕ → X} {l : X}
    (hu : ConvergesTo D P u l) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ConvergesTo D P (fun n ↦ u (φ n)) l :=
  hu.comp hφ.tendsto_atTop

/-- Every subsequence along a strictly increasing index map $\varphi : \mathbb{N} \to \mathbb{N}$
of a perturbed Cauchy sequence is perturbed Cauchy. -/
theorem IsCauchySeq.subseq {D P : X → X → ℝ} {u : ℕ → X}
    (hu : IsCauchySeq D P u) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsCauchySeq D P (fun n ↦ u (φ n)) := by
  intro ε hε
  rcases hu ε hε with ⟨N, hN⟩
  exact ⟨N, fun m hm n hn ↦
    hN (φ m) (hm.trans (hφ.id_le m)) (φ n) (hn.trans (hφ.id_le n))⟩

/-- Every perturbed convergent sequence in a perturbed metric space is perturbed Cauchy. -/
theorem IsPerturbedMetric.isCauchySeq_of_convergesTo {D P : X → X → ℝ}
    (h : IsPerturbedMetric D P) {u : ℕ → X} {l : X} (hu : ConvergesTo D P u l) :
    IsCauchySeq D P u := by
  let _ : MetricSpace X := h.toMetricSpace
  rw [convergesTo_iff] at hu
  exact Metric.cauchySeq_iff.mp ((tendsto_iff_dist_tendsto_zero (f := u)).mpr hu).cauchySeq

/-- Finite-horizon polygonal bound: if $D(u_n, u_{n+1}) \le a_n$ for all $n \in \mathbb{N}$ in a
perturbed metric space, then $d_{D,P}(u_n, u_{n+k}) \le \sum_{j=0}^{k-1} a_{n+j}$ for all
$n, k \in \mathbb{N}$. -/
theorem IsPerturbedMetric.exactDist_le_sum_of_step_le {D P : X → X → ℝ}
    (h : IsPerturbedMetric D P) {u : ℕ → X} {a : ℕ → ℝ}
    (hstep : ∀ n, D (u n) (u (n + 1)) ≤ a n) (n k : ℕ) :
    exactDist D P (u n) (u (n + k)) ≤ ∑ j ∈ Finset.range k, a (n + j) := by
  induction k with
  | zero =>
    simpa using (h.exactDist_self (u n)).le
  | succ k ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc]
    calc
      exactDist D P (u n) (u (n + k + 1))
        ≤ exactDist D P (u n) (u (n + k)) + exactDist D P (u (n + k)) (u (n + k + 1)) :=
          h.exactDist_triangle (u n) (u (n + k + 1)) (u (n + k))
      _ ≤ (∑ j ∈ Finset.range k, a (n + j)) + a (n + k) :=
          add_le_add ih ((h.exactDist_le (u (n + k)) (u (n + k + 1))).trans (hstep (n + k)))

/-- Summable perturbed-step Cauchy criterion: if $D(u_n, u_{n+1}) \le a_n$ for all
$n \in \mathbb{N}$ and $\sum_{n=0}^\infty a_n$ is summable in $\mathbb{R}$, then $(u_n)$ is a
perturbed Cauchy sequence. -/
theorem IsPerturbedMetric.isCauchySeq_of_summable_step {D P : X → X → ℝ}
    (h : IsPerturbedMetric D P) {u : ℕ → X} {a : ℕ → ℝ}
    (hstep : ∀ n, D (u n) (u (n + 1)) ≤ a n) (ha : Summable a) :
    IsCauchySeq D P u := by
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦ (h.nonneg (u i) (u (i + 1))).trans (hstep i)
  have hcauchy : CauchySeq (fun M ↦ ∑ i ∈ Finset.range M, a i) :=
    ha.hasSum.tendsto_sum_nat.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  intro ε hε
  rcases hcauchy ε hε with ⟨N, hN⟩
  have htail : ∀ n ≥ N, ∀ k : ℕ, ∑ j ∈ Finset.range k, a (n + j) < ε := by
    intro n hn k
    have hdist := hN (n + k) (Nat.le_add_right_of_le hn) n hn
    rw [Finset.sum_range_add, Real.dist_eq, add_sub_cancel_left,
      abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ ha_nonneg (n + j))] at hdist
    exact hdist
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases le_total n m with hnm | hmn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [h.exactDist_symm]
    exact (h.exactDist_le_sum_of_step_le hstep n k).trans_lt (htail n hn k)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact (h.exactDist_le_sum_of_step_le hstep m k).trans_lt (htail m hm k)

/-- Infinite-horizon tail bound: if $D(u_n, u_{n+1}) \le a_n$ for all $n \in \mathbb{N}$ with
`Summable a` and $(u_n)$ perturbed converges to $l \in X$, then
$d_{D,P}(u_n, l) \le \sum_{j=0}^\infty a_{n+j}$ for every $n \in \mathbb{N}$. -/
theorem IsPerturbedMetric.exactDist_le_tsum_of_step_le {D P : X → X → ℝ}
    (h : IsPerturbedMetric D P) {u : ℕ → X} {a : ℕ → ℝ} {l : X}
    (hstep : ∀ n, D (u n) (u (n + 1)) ≤ a n) (ha : Summable a)
    (hu : ConvergesTo D P u l) (n : ℕ) :
    exactDist D P (u n) l ≤ ∑' j, a (n + j) := by
  have ha_shift : Summable (fun j ↦ a (n + j)) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff n).mpr ha
  have hsum : Tendsto (fun k ↦ ∑ j ∈ Finset.range k, a (n + j)) atTop
      (nhds (∑' j, a (n + j))) := ha_shift.hasSum.tendsto_sum_nat
  have hu_shift : Tendsto (fun k ↦ exactDist D P (u (n + k)) l) atTop (nhds 0) := by
    simpa only [Nat.add_comm] using convergesTo_iff.mp (hu.shift n)
  have hrhs : Tendsto (fun k ↦ (∑ j ∈ Finset.range k, a (n + j)) + exactDist D P (u (n + k)) l)
      atTop (nhds (∑' j, a (n + j))) := by
    simpa using hsum.add hu_shift
  refine ge_of_tendsto' hrhs fun k ↦ ?_
  calc
    exactDist D P (u n) l
      ≤ exactDist D P (u n) (u (n + k)) + exactDist D P (u (n + k)) l :=
        h.exactDist_triangle (u n) l (u (n + k))
    _ ≤ (∑ j ∈ Finset.range k, a (n + j)) + exactDist D P (u (n + k)) l :=
        add_le_add (h.exactDist_le_sum_of_step_le hstep n k) le_rfl

/-- Perturbed convergence to $l \in X$ agrees with topological convergence in `h.toMetricSpace`. -/
theorem IsPerturbedMetric.convergesTo_iff_tendsto {D P : X → X → ℝ} (h : IsPerturbedMetric D P)
    {u : ℕ → X} {l : X} :
    ConvergesTo D P u l ↔
      (let _ : MetricSpace X := h.toMetricSpace
      Tendsto u atTop (nhds l)) := by
  let _ : MetricSpace X := h.toMetricSpace
  dsimp only
  rw [convergesTo_iff]
  exact (tendsto_iff_dist_tendsto_zero (f := u)).symm

/-- Perturbed convergence of $(u_n)$ agrees with existence of a metric limit in
`h.toMetricSpace`. -/
theorem IsPerturbedMetric.isConvergent_iff_exists_tendsto {D P : X → X → ℝ}
    (h : IsPerturbedMetric D P) {u : ℕ → X} :
    IsConvergent D P u ↔
      (let _ : MetricSpace X := h.toMetricSpace
      ∃ l, Tendsto u atTop (nhds l)) := by
  let _ : MetricSpace X := h.toMetricSpace
  dsimp only
  exact exists_congr fun _ ↦ h.convergesTo_iff_tendsto

/-- Perturbed Cauchyness of $(u_n)$ agrees with `CauchySeq u` in `h.toMetricSpace`. -/
theorem IsPerturbedMetric.isCauchySeq_iff_cauchySeq {D P : X → X → ℝ}
    (h : IsPerturbedMetric D P) {u : ℕ → X} :
    IsCauchySeq D P u ↔
      (let _ : MetricSpace X := h.toMetricSpace
      CauchySeq u) := by
  let _ : MetricSpace X := h.toMetricSpace
  dsimp only
  rw [isCauchySeq_iff, Metric.cauchySeq_iff]
  rfl

/-- Sequential completeness of $(X, D, P)$ agrees with `CompleteSpace X` for `h.toMetricSpace`. -/
theorem IsPerturbedMetric.isComplete_iff_completeSpace {D P : X → X → ℝ}
    (h : IsPerturbedMetric D P) :
    IsComplete D P ↔
      (let _ : MetricSpace X := h.toMetricSpace
      CompleteSpace X) := by
  let _ : MetricSpace X := h.toMetricSpace
  dsimp only
  constructor
  · intro hcomp
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    rcases hcomp u (h.isCauchySeq_iff_cauchySeq.mpr hu) with ⟨l, hl⟩
    exact ⟨l, h.convergesTo_iff_tendsto.mp hl⟩
  · intro hcomp u hu
    rcases cauchySeq_tendsto_of_complete (h.isCauchySeq_iff_cauchySeq.mp hu) with ⟨l, hl⟩
    exact ⟨l, h.convergesTo_iff_tendsto.mpr hl⟩

/-- Perturbed continuity of $T : X \to X$ agrees with `Continuous T` on `h.toMetricSpace`. -/
theorem IsPerturbedMetric.isPerturbedContinuous_iff_continuous {D P : X → X → ℝ}
    (h : IsPerturbedMetric D P) {T : X → X} :
    IsPerturbedContinuous D P T ↔
      (let _ : MetricSpace X := h.toMetricSpace
      Continuous T) := by
  let _ : MetricSpace X := h.toMetricSpace
  dsimp only
  rw [isPerturbedContinuous_iff, Metric.continuous_iff]
  rfl

private lemma continuous_uncurry_iff_eps [MetricSpace X] (P : X → X → ℝ) :
    (∀ x y, ∀ ε > 0, ∃ δ > 0, ∀ x' y', dist x' x < δ → dist y' y < δ → |P x' y' - P x y| < ε) ↔
      Continuous (Function.uncurry P) := by
  rw [Metric.continuous_iff]
  constructor
  · intro hP ⟨x, y⟩ ε hε
    rcases hP x y ε hε with ⟨δ, hδ, hPδ⟩
    refine ⟨δ, hδ, fun ⟨x', y'⟩ hxy ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hxy
    simpa [Real.dist_eq] using hPδ x' y' hxy.1 hxy.2
  · intro hP x y ε hε
    rcases hP (x, y) ε hε with ⟨δ, hδ, hPδ⟩
    refine ⟨δ, hδ, fun x' y' hx hy ↦ ?_⟩
    have hxy : dist (x', y') (x, y) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hx, hy⟩
    simpa [Real.dist_eq] using hPδ (x', y') hxy

/-- Exact-metric continuity of $P : X \times X \to \mathbb{R}$ agrees with joint continuity of
`Function.uncurry P` on `X × X` equipped with `h.toMetricSpace`. -/
theorem IsPerturbedMetric.isExactMetricContinuous_iff_continuous {D P : X → X → ℝ}
    (h : IsPerturbedMetric D P) :
    IsExactMetricContinuous D P ↔
      (let _ : MetricSpace X := h.toMetricSpace
      Continuous (Function.uncurry P)) := by
  let _ : MetricSpace X := h.toMetricSpace
  dsimp only
  exact continuous_uncurry_iff_eps P

/-- On a metric space, perturbed convergence with respect to $(\mathrm{dist} + P, P)$ agrees with
metric convergence `Tendsto u atTop (nhds l)`. -/
theorem convergesTo_dist_add_iff [MetricSpace X] {P : X → X → ℝ} {u : ℕ → X} {l : X} :
    ConvergesTo (fun x y ↦ dist x y + P x y) P u l ↔ Tendsto u atTop (nhds l) := by
  rw [convergesTo_iff, exactDist_dist_add]
  exact tendsto_iff_dist_tendsto_zero.symm

/-- On a metric space, `IsConvergent (dist + P) P u` agrees with existence of a metric limit. -/
theorem isConvergent_dist_add_iff [MetricSpace X] {P : X → X → ℝ} {u : ℕ → X} :
    IsConvergent (fun x y ↦ dist x y + P x y) P u ↔ ∃ l, Tendsto u atTop (nhds l) :=
  exists_congr fun _ ↦ convergesTo_dist_add_iff

/-- On a metric space, `IsCauchySeq (dist + P) P u` agrees with `CauchySeq u`. -/
theorem isCauchySeq_dist_add_iff [MetricSpace X] {P : X → X → ℝ} {u : ℕ → X} :
    IsCauchySeq (fun x y ↦ dist x y + P x y) P u ↔ CauchySeq u := by
  rw [isCauchySeq_iff, exactDist_dist_add, Metric.cauchySeq_iff]

/-- On a metric space, sequential completeness of $(\mathrm{dist} + P, P)$ agrees with
`CompleteSpace X`. -/
theorem isComplete_dist_add_iff [MetricSpace X] {P : X → X → ℝ} :
    IsComplete (fun x y ↦ dist x y + P x y) P ↔ CompleteSpace X := by
  constructor
  · intro hcomp
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    rcases hcomp u (isCauchySeq_dist_add_iff.mpr hu) with ⟨l, hl⟩
    exact ⟨l, convergesTo_dist_add_iff.mp hl⟩
  · intro hcomp u hu
    rcases cauchySeq_tendsto_of_complete (isCauchySeq_dist_add_iff.mp hu) with ⟨l, hl⟩
    exact ⟨l, convergesTo_dist_add_iff.mpr hl⟩

/-- On a metric space, perturbed continuity of $T : X \to X$ with respect to
$(\mathrm{dist} + P, P)$ agrees with `Continuous T`. -/
theorem isPerturbedContinuous_dist_add_iff [MetricSpace X] {P : X → X → ℝ} {T : X → X} :
    IsPerturbedContinuous (fun x y ↦ dist x y + P x y) P T ↔ Continuous T := by
  rw [isPerturbedContinuous_iff, exactDist_dist_add, Metric.continuous_iff]

/-- On a metric space, exact-metric continuity of $P$ with respect to $(\mathrm{dist} + P, P)$
agrees with joint continuity of `Function.uncurry P`. -/
theorem isExactMetricContinuous_dist_add_iff [MetricSpace X] {P : X → X → ℝ} :
    IsExactMetricContinuous (fun x y ↦ dist x y + P x y) P ↔ Continuous (Function.uncurry P) := by
  rw [isExactMetricContinuous_iff, exactDist_dist_add]
  exact continuous_uncurry_iff_eps P

/-- Sequential characterization of exact-metric continuity: in a perturbed metric space, $P$ is
exact-metric continuous if and only if $P(u_n, v_n) \to P(x, y)$ whenever $(u_n)$ perturbed
converges to $x$ and $(v_n)$ perturbed converges to $y$. -/
theorem IsPerturbedMetric.isExactMetricContinuous_iff_seq {D P : X → X → ℝ}
    (h : IsPerturbedMetric D P) :
    IsExactMetricContinuous D P ↔
      ∀ (u v : ℕ → X) (x y : X),
        ConvergesTo D P u x → ConvergesTo D P v y →
          Tendsto (fun n ↦ P (u n) (v n)) atTop (nhds (P x y)) := by
  let _ : MetricSpace X := h.toMetricSpace
  have hcont : IsExactMetricContinuous D P ↔ Continuous (Function.uncurry P) :=
    h.isExactMetricContinuous_iff_continuous
  rw [hcont, continuous_iff_seqContinuous]
  constructor
  · intro hseq u v x y hu hv
    have huv : Tendsto (fun n ↦ (u n, v n)) atTop (nhds (x, y)) :=
      (h.convergesTo_iff_tendsto.mp hu).prodMk_nhds (h.convergesTo_iff_tendsto.mp hv)
    exact hseq huv
  · intro hseq uv ⟨x, y⟩ huv
    exact hseq (fun n ↦ (uv n).1) (fun n ↦ (uv n).2) x y
      (h.convergesTo_iff_tendsto.mpr ((continuous_fst.tendsto (x, y)).comp huv))
      (h.convergesTo_iff_tendsto.mpr ((continuous_snd.tendsto (x, y)).comp huv))

/-- In a perturbed metric space, exact-metric continuity of $P$ is equivalent to joint continuity
of `Function.uncurry D` on `X × X` equipped with `h.toMetricSpace`. -/
theorem IsPerturbedMetric.isExactMetricContinuous_iff_continuous_perturbed {D P : X → X → ℝ}
    (h : IsPerturbedMetric D P) :
    IsExactMetricContinuous D P ↔
      (let _ : MetricSpace X := h.toMetricSpace
      Continuous (Function.uncurry D)) := by
  let _ : MetricSpace X := h.toMetricSpace
  dsimp only
  have hcont : IsExactMetricContinuous D P ↔ Continuous (Function.uncurry P) :=
    h.isExactMetricContinuous_iff_continuous
  rw [hcont]
  constructor
  · intro hP
    have heq : Function.uncurry D = fun p : X × X ↦ dist p.1 p.2 + Function.uncurry P p := by
      ext ⟨x, y⟩
      exact (exactDist_add_pert D P x y).symm
    rw [heq]
    exact continuous_dist.add hP
  · intro hD
    have heq : Function.uncurry P = fun p : X × X ↦ Function.uncurry D p - dist p.1 p.2 := by
      ext ⟨x, y⟩
      change P x y = D x y - (D x y - P x y)
      ring
    rw [heq]
    exact hD.sub continuous_dist

/-- Exact-metric continuity of $P$ in a perturbed metric space implies first-argument exact-metric
lower semicontinuity of $P$. -/
theorem IsExactMetricContinuous.isFirstArgExactMetricLSC {D P : X → X → ℝ}
    (h : IsPerturbedMetric D P) (hP : IsExactMetricContinuous D P) :
    IsFirstArgExactMetricLSC D P := by
  intro z x b hb
  rcases hP x z (P x z - b) (sub_pos.mpr hb) with ⟨δ, hδ, hPδ⟩
  refine ⟨δ, hδ, fun x' hx' ↦ ?_⟩
  have hlt : |P x' z - P x z| < P x z - b := by
    refine hPδ x' z hx' ?_
    rw [h.exactDist_self z]
    exact hδ
  linarith [(abs_lt.mp hlt).1]

/-- First-argument exact-metric lower semicontinuity of $P$ agrees with slice-wise topological
lower semicontinuity `LowerSemicontinuous (fun x ↦ P x z)` on `h.toMetricSpace`. -/
theorem IsPerturbedMetric.isFirstArgExactMetricLSC_iff_lowerSemicontinuous {D P : X → X → ℝ}
    (h : IsPerturbedMetric D P) :
    IsFirstArgExactMetricLSC D P ↔
      (let _ : MetricSpace X := h.toMetricSpace
      ∀ z, LowerSemicontinuous (fun x ↦ P x z)) := by
  let _ : MetricSpace X := h.toMetricSpace
  dsimp only
  rw [isFirstArgExactMetricLSC_iff]
  refine forall_congr' fun z ↦ ?_
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  constructor
  · intro hlsc b
    rw [Metric.isOpen_iff]
    intro x hx
    rcases hlsc x b hx with ⟨δ, hδ, hδx⟩
    exact ⟨δ, hδ, fun x' hx' ↦ hδx x' hx'⟩
  · intro hopen x b hb
    rcases Metric.isOpen_iff.mp (hopen b) x hb with ⟨δ, hδ, hδx⟩
    exact ⟨δ, hδ, fun x' hx' ↦ hδx hx'⟩

/-- When $P$ is first-argument exact-metric lower semicontinuous, every slice $x \mapsto D(x, z)$
is lower semicontinuous on `h.toMetricSpace`. -/
theorem IsPerturbedMetric.lowerSemicontinuous_perturbed_of_isFirstArgExactMetricLSC
    {D P : X → X → ℝ} (h : IsPerturbedMetric D P) (hlsc : IsFirstArgExactMetricLSC D P) (z : X) :
    let _ : MetricSpace X := h.toMetricSpace
    LowerSemicontinuous (fun x ↦ D x z) := by
  let _ : MetricSpace X := h.toMetricSpace
  dsimp only
  have heq : (fun x ↦ D x z) = fun x ↦ dist x z + P x z := by
    ext x
    exact (exactDist_add_pert D P x z).symm
  rw [heq]
  exact (continuous_id.dist continuous_const).lowerSemicontinuous.add
    (h.isFirstArgExactMetricLSC_iff_lowerSemicontinuous.mp hlsc z)

/-- Asymptotic upper-bound transfer under first-argument exact-metric lower semicontinuity: if
$(u_n)$ perturbed converges to $x$, $D(u_n, z) \le b_n$ for all $n \in \mathbb{N}$, and
$b_n \to L$ in $\mathbb{R}$, then $D(x, z) \le L$. -/
theorem IsPerturbedMetric.le_of_isFirstArgExactMetricLSC_of_convergesTo {D P : X → X → ℝ}
    (h : IsPerturbedMetric D P) (hlsc : IsFirstArgExactMetricLSC D P)
    {u : ℕ → X} {x z : X} {b : ℕ → ℝ} {L : ℝ}
    (hu : ConvergesTo D P u x) (hb_le : ∀ n, D (u n) z ≤ b n)
    (hb : Tendsto b atTop (nhds L)) :
    D x z ≤ L := by
  by_contra! hgt
  set η : ℝ := (D x z - L) / 2 with hη_def
  have hη : 0 < η := half_pos (sub_pos.mpr hgt)
  rcases hlsc z x (P x z - η) (by linarith) with ⟨δ, hδ, hPδ⟩
  rcases (h.convergesTo_iff_eps.mp hu) (min δ (η / 2)) (lt_min hδ (half_pos hη)) with ⟨N₁, hN₁⟩
  rcases Metric.tendsto_atTop.mp hb (η / 2) (half_pos hη) with ⟨N₂, hN₂⟩
  let N := max N₁ N₂
  have huN : exactDist D P (u N) x < min δ (η / 2) := hN₁ N (le_max_left _ _)
  have hPN : P x z - η < P (u N) z := hPδ (u N) (huN.trans_le (min_le_left _ _))
  have hdN_x : exactDist D P (u N) x < η / 2 := huN.trans_le (min_le_right _ _)
  have htri : exactDist D P x z ≤ exactDist D P (u N) x + exactDist D P (u N) z := by
    rw [h.exactDist_symm (u N) x]
    exact h.exactDist_triangle x z (u N)
  have hbN : b N < L + η / 2 := by
    have hdist := hN₂ N (le_max_right _ _)
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).2]
  have hDN := hb_le N
  have hdecompN := exactDist_add_pert D P (u N) z
  have hdecompx := exactDist_add_pert D P x z
  linarith

end TopologyProps

end PaperLib.PerturbedMetric
