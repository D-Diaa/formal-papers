/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Universal Differentiability Sets, Affine-Linear Invariance, and Geometric Obstructions

This module develops the domain-agnostic standard Lean axioms of universal differentiability sets
(`PaperLib.NormedSpace.IsUniversalDiffSet`) and non-universal differentiability sets
(`PaperLib.NormedSpace.IsNonUniversalDiffSet`) in real normed vector spaces:

- **Definitions, logical duality, monotonicity, and differentiability decomposition**:
  characterizations via `Metric.IsLipschitz` and `LipschitzWith`, equivalence between
  `IsNonUniversalDiffSet` and `¬ IsUniversalDiffSet`, upward/downward monotonicity, nonemptiness,
  and decomposition (`sdiff_union_inter_differentiableAt`) of any set with respect to points of
  Fréchet differentiability of Lipschitz maps.
- **Affine, dilation, and topological linear invariance**: preservation and reflection of
  universal differentiability under translations, nonzero scalar dilations, homotheties, and
  continuous `ℝ`-linear equivalences (`E ≃L[ℝ] F`).
- **Rademacher positive-measure base cases**: in any finite-dimensional real normed space equipped
  with a Borel additive Haar measure `μ`, every subset `S` with `μ S ≠ 0` is a universal
  differentiability set; consequently `Set.univ`, every nonempty open set, and every open or
  compact closed ball of positive radius is a universal differentiability set.
- **Zero-dimensional characterization and geometric hyperplane obstructions**: characterization on
  `Subsingleton` spaces (`S.Nonempty`) refuting Lebesgue-null universal differentiability sets in
  `EuclideanSpace ℝ (Fin 0)`, together with non-universality of affine level hyperplanes
  `{x : E | φ x = c}` of nonzero continuous linear functionals `φ : E →L[ℝ] ℝ`, proper closed
  linear subspaces, and singletons in nontrivial real normed spaces.

## Main declarations

- `PaperLib.Metric.isLipschitz_infDist`, `PaperLib.Metric.isLipschitz_norm`,
  `PaperLib.Metric.IsLipschitz.comp_add_right`, `PaperLib.Metric.IsLipschitz.comp_sub_right`,
  `PaperLib.Metric.IsLipschitz.comp_add_left`: translation, norm, and distance-to-set closure
  lemmas for `Metric.IsLipschitz`.
- `PaperLib.NormedSpace.IsUniversalDiffSet`, `PaperLib.NormedSpace.IsNonUniversalDiffSet`,
  `PaperLib.NormedSpace.isNonUniversalDiffSet_iff_not_isUniversalDiffSet`,
  `PaperLib.NormedSpace.IsUniversalDiffSet.mono`,
  `PaperLib.NormedSpace.IsNonUniversalDiffSet.mono`,
  `PaperLib.NormedSpace.IsUniversalDiffSet.nonempty`,
  `PaperLib.NormedSpace.isNonUniversalDiffSet_empty`,
  `PaperLib.NormedSpace.not_isUniversalDiffSet_empty`,
  `PaperLib.NormedSpace.isNonUniversalDiffSet_sdiff_differentiableAt`,
  `PaperLib.NormedSpace.isNonUniversalDiffSet_inter_differentiableAt_of_disjoint`,
  `PaperLib.NormedSpace.sdiff_union_inter_differentiableAt`.
- `PaperLib.NormedSpace.IsUniversalDiffSet.preimage_add_right`,
  `PaperLib.NormedSpace.IsUniversalDiffSet.image_add_right`,
  `PaperLib.NormedSpace.IsUniversalDiffSet.vadd_set`,
  `PaperLib.NormedSpace.isUniversalDiffSet_vadd_set_iff`,
  `PaperLib.NormedSpace.isUniversalDiffSet_preimage_iff_cle`,
  `PaperLib.NormedSpace.isUniversalDiffSet_image_iff_cle`,
  `PaperLib.NormedSpace.IsUniversalDiffSet.smul_set`,
  `PaperLib.NormedSpace.isUniversalDiffSet_smul_set_iff`,
  `PaperLib.NormedSpace.IsUniversalDiffSet.vadd_smul_set`.
- `PaperLib.NormedSpace.isUniversalDiffSet_of_measure_ne_zero`,
  `PaperLib.NormedSpace.isUniversalDiffSet_of_isOpen`,
  `PaperLib.NormedSpace.isUniversalDiffSet_univ`,
  `PaperLib.NormedSpace.isUniversalDiffSet_ball`,
  `PaperLib.NormedSpace.isUniversalDiffSet_closedBall`,
  `PaperLib.NormedSpace.exists_isCompact_isUniversalDiffSet`.
- `PaperLib.NormedSpace.isUniversalDiffSet_iff_nonempty_of_subsingleton`,
  `PaperLib.NormedSpace.not_exists_volume_eq_zero_isUniversalDiffSet_fin_zero`,
  `PaperLib.NormedSpace.isNonUniversalDiffSet_levelSet_continuousLinearMap`,
  `PaperLib.NormedSpace.isNonUniversalDiffSet_of_subset_levelSet`,
  `PaperLib.NormedSpace.measure_levelSet_continuousLinearMap_eq_zero`,
  `PaperLib.NormedSpace.isNonUniversalDiffSet_of_subset_proper_closed_submodule`,
  `PaperLib.NormedSpace.isNonUniversalDiffSet_singleton`,
  `PaperLib.NormedSpace.not_isUniversalDiffSet_singleton`.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Pointwise Topology

namespace PaperLib.Metric

section LipschitzHelpers

variable {X Y E : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [SeminormedAddCommGroup E]

/-- For any subset `s` of a pseudometric space `X`, the infimal distance map
`x ↦ Metric.infDist x s` is globally `1`-Lipschitz, hence satisfies `Metric.IsLipschitz`. -/
theorem isLipschitz_infDist (s : Set X) :
    _root_.Metric.IsLipschitz (fun x : X ↦ _root_.Metric.infDist x s) :=
  (_root_.Metric.lipschitz_infDist_pt s).isLipschitz

/-- The norm `x ↦ ‖x‖` on a seminormed additive group is globally `1`-Lipschitz. -/
theorem isLipschitz_norm : _root_.Metric.IsLipschitz (fun x : E ↦ ‖x‖) :=
  lipschitzWith_one_norm.isLipschitz

/-- Precomposing a Lipschitz map with right translation `x ↦ x + v` preserves
`Metric.IsLipschitz`. -/
theorem IsLipschitz.comp_add_right {f : E → Y} (hf : _root_.Metric.IsLipschitz f) (v : E) :
    _root_.Metric.IsLipschitz (fun x ↦ f (x + v)) := by
  rcases hf with ⟨K, hK⟩
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simpa [dist_add_right] using hK.dist_le_mul (x + v) (y + v)

/-- Precomposing a Lipschitz map with subtraction of a constant `x ↦ x - v` preserves
`Metric.IsLipschitz`. -/
theorem IsLipschitz.comp_sub_right {f : E → Y} (hf : _root_.Metric.IsLipschitz f) (v : E) :
    _root_.Metric.IsLipschitz (fun x ↦ f (x - v)) := by
  simpa [sub_eq_add_neg] using IsLipschitz.comp_add_right hf (-v)

/-- Precomposing a Lipschitz map with left translation `x ↦ v + x` preserves
`Metric.IsLipschitz`. -/
theorem IsLipschitz.comp_add_left {f : E → Y} (hf : _root_.Metric.IsLipschitz f) (v : E) :
    _root_.Metric.IsLipschitz (fun x ↦ f (v + x)) := by
  simpa [add_comm] using IsLipschitz.comp_add_right hf v

end LipschitzHelpers

end PaperLib.Metric

namespace PaperLib.NormedSpace

/-! ### 1. Definitions, logical duality, monotonicity, and decomposition -/

section BasicProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `S` of a real normed vector space `E` is a *universal differentiability set* if every
globally Lipschitz function `f : E → ℝ` is Fréchet differentiable at some point `x ∈ S`. -/
@[expose]
def IsUniversalDiffSet (S : Set E) : Prop :=
  ∀ f : E → ℝ, _root_.Metric.IsLipschitz f → ∃ x ∈ S, DifferentiableAt ℝ f x

/-- A subset `S` of a real normed vector space `E` is a *non-universal differentiability set* if
there exists a globally Lipschitz function `f : E → ℝ` that is Fréchet differentiable at no point
of `S`. -/
@[expose]
def IsNonUniversalDiffSet (S : Set E) : Prop :=
  ∃ f : E → ℝ, _root_.Metric.IsLipschitz f ∧ ∀ x ∈ S, ¬ DifferentiableAt ℝ f x

lemma isUniversalDiffSet_def (S : Set E) :
    IsUniversalDiffSet S =
      ∀ f : E → ℝ, _root_.Metric.IsLipschitz f → ∃ x ∈ S, DifferentiableAt ℝ f x :=
  rfl

lemma isNonUniversalDiffSet_def (S : Set E) :
    IsNonUniversalDiffSet S =
      ∃ f : E → ℝ, _root_.Metric.IsLipschitz f ∧ ∀ x ∈ S, ¬ DifferentiableAt ℝ f x :=
  rfl

/-- Characterizes `PaperLib.NormedSpace.IsUniversalDiffSet` by existence of a Fréchet
differentiability point for every `Metric.IsLipschitz` map `f : E → ℝ`. -/
lemma isUniversalDiffSet_iff {S : Set E} :
    IsUniversalDiffSet S ↔
      ∀ f : E → ℝ, _root_.Metric.IsLipschitz f → ∃ x ∈ S, DifferentiableAt ℝ f x :=
  Iff.rfl

/-- Characterizes `PaperLib.NormedSpace.IsNonUniversalDiffSet` by existence of a
`Metric.IsLipschitz` map `f : E → ℝ` nowhere Fréchet differentiable on `S`. -/
lemma isNonUniversalDiffSet_iff {S : Set E} :
    IsNonUniversalDiffSet S ↔
      ∃ f : E → ℝ, _root_.Metric.IsLipschitz f ∧ ∀ x ∈ S, ¬ DifferentiableAt ℝ f x :=
  Iff.rfl

/-- Unfolding `PaperLib.NormedSpace.IsUniversalDiffSet` directly in terms of `LipschitzWith`. -/
theorem isUniversalDiffSet_iff_lipschitzWith {S : Set E} :
    IsUniversalDiffSet S ↔
      ∀ (K : ℝ≥0) (f : E → ℝ), LipschitzWith K f → ∃ x ∈ S, DifferentiableAt ℝ f x :=
  ⟨fun h _ f hf ↦ h f hf.isLipschitz, fun h f ⟨K, hf⟩ ↦ h K f hf⟩

/-- Logical duality: a subset `S ⊆ E` is a non-universal differentiability set if and only if it is
not a universal differentiability set. -/
theorem isNonUniversalDiffSet_iff_not_isUniversalDiffSet {S : Set E} :
    IsNonUniversalDiffSet S ↔ ¬ IsUniversalDiffSet S := by
  unfold IsNonUniversalDiffSet IsUniversalDiffSet
  push Not
  rfl

/-- Logical duality: a subset `S ⊆ E` fails to be a non-universal differentiability set if and only
if it is a universal differentiability set. -/
theorem not_isNonUniversalDiffSet_iff_isUniversalDiffSet {S : Set E} :
    ¬ IsNonUniversalDiffSet S ↔ IsUniversalDiffSet S := by
  rw [isNonUniversalDiffSet_iff_not_isUniversalDiffSet, not_not]

/-- A universal differentiability set is not a non-universal differentiability set. -/
lemma IsUniversalDiffSet.not_isNonUniversalDiffSet {S : Set E} (hS : IsUniversalDiffSet S) :
    ¬ IsNonUniversalDiffSet S :=
  not_isNonUniversalDiffSet_iff_isUniversalDiffSet.mpr hS

/-- A non-universal differentiability set is not a universal differentiability set. -/
lemma IsNonUniversalDiffSet.not_isUniversalDiffSet {S : Set E} (hS : IsNonUniversalDiffSet S) :
    ¬ IsUniversalDiffSet S :=
  isNonUniversalDiffSet_iff_not_isUniversalDiffSet.mp hS

/-- Upward monotonicity: any superset of a universal differentiability set is a universal
differentiability set. -/
theorem IsUniversalDiffSet.mono {S T : Set E} (hS : IsUniversalDiffSet S) (hST : S ⊆ T) :
    IsUniversalDiffSet T := by
  intro f hf
  obtain ⟨x, hxS, hfx⟩ := hS f hf
  exact ⟨x, hST hxS, hfx⟩

/-- Downward monotonicity: any subset of a non-universal differentiability set is a non-universal
differentiability set. -/
theorem IsNonUniversalDiffSet.mono {S T : Set E} (hT : IsNonUniversalDiffSet T) (hST : S ⊆ T) :
    IsNonUniversalDiffSet S := by
  rcases hT with ⟨f, hf, hnd⟩
  exact ⟨f, hf, fun x hxS ↦ hnd x (hST hxS)⟩

/-- Every universal differentiability set is nonempty. -/
theorem IsUniversalDiffSet.nonempty {S : Set E} (hS : IsUniversalDiffSet S) : S.Nonempty := by
  obtain ⟨x, hx, -⟩ := hS (fun _ ↦ 0) (Metric.isLipschitz_const 0)
  exact ⟨x, hx⟩

/-- The empty set in any real normed space is a non-universal differentiability set. -/
@[simp]
theorem isNonUniversalDiffSet_empty : IsNonUniversalDiffSet (∅ : Set E) :=
  ⟨fun _ ↦ 0, Metric.isLipschitz_const 0, fun _ hx ↦ False.elim hx⟩

/-- The empty set in any real normed space is not a universal differentiability set. -/
@[simp]
theorem not_isUniversalDiffSet_empty : ¬ IsUniversalDiffSet (∅ : Set E) :=
  isNonUniversalDiffSet_empty.not_isUniversalDiffSet

/-- For any subset `S ⊆ E` and any globally Lipschitz function `f : E → ℝ`, the set of points in
`S` where `f` fails to be Fréchet differentiable is a non-universal differentiability set. -/
theorem isNonUniversalDiffSet_sdiff_differentiableAt (S : Set E) {f : E → ℝ}
    (hf : Metric.IsLipschitz f) :
    IsNonUniversalDiffSet (S \ {x : E | DifferentiableAt ℝ f x}) :=
  ⟨f, hf, fun _ hx ↦ hx.2⟩

/-- If `g : E → ℝ` is globally Lipschitz and `f, g` share no Fréchet differentiability point inside
`S`, then `S ∩ {x | DifferentiableAt ℝ f x}` is a non-universal differentiability set. -/
theorem isNonUniversalDiffSet_inter_differentiableAt_of_disjoint {S : Set E} {f g : E → ℝ}
    (hg : Metric.IsLipschitz g)
    (hdisj : Disjoint (S ∩ {x : E | DifferentiableAt ℝ f x}) {x : E | DifferentiableAt ℝ g x}) :
    IsNonUniversalDiffSet (S ∩ {x : E | DifferentiableAt ℝ f x}) :=
  ⟨g, hg, fun _ hx ↦ Disjoint.notMem_of_mem_left hdisj hx⟩

/-- Decomposition of any subset `S ⊆ E` into non-differentiability and differentiability points of
a function `f : E → ℝ`. -/
lemma sdiff_union_inter_differentiableAt (S : Set E) (f : E → ℝ) :
    (S \ {x : E | DifferentiableAt ℝ f x}) ∪ (S ∩ {x : E | DifferentiableAt ℝ f x}) = S :=
  Set.sdiff_union_inter S _

end BasicProperties

/-! ### 2. Affine, dilation, and topological linear invariance -/

section AffineLinearInvariance

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Preimage under right translation `x ↦ x + v` preserves universal differentiability. -/
theorem IsUniversalDiffSet.preimage_add_right {S : Set E} (hS : IsUniversalDiffSet S) (v : E) :
    IsUniversalDiffSet ((fun x ↦ x + v) ⁻¹' S) := by
  intro f hf
  obtain ⟨y, hyS, hfy⟩ := hS (fun z ↦ f (z - v)) (PaperLib.Metric.IsLipschitz.comp_sub_right hf v)
  refine ⟨y - v, by simpa [sub_add_cancel] using hyS, ?_⟩
  have hfy' : DifferentiableAt ℝ (fun z ↦ f (z - v)) ((y - v) + v) := by
    simpa [sub_add_cancel] using hfy
  have hcomp : DifferentiableAt ℝ ((fun z ↦ f (z - v)) ∘ (fun z ↦ z + v)) (y - v) :=
    DifferentiableAt.comp (y - v) hfy' (differentiableAt_id.add_const v)
  simpa [Function.comp_def, add_sub_cancel_right] using hcomp

/-- Preimage under left translation `x ↦ v + x` preserves universal differentiability. -/
theorem IsUniversalDiffSet.preimage_add_left {S : Set E} (hS : IsUniversalDiffSet S) (v : E) :
    IsUniversalDiffSet ((fun x ↦ v + x) ⁻¹' S) := by
  simpa [add_comm] using hS.preimage_add_right v

/-- Image under right translation `x ↦ x + v` preserves universal differentiability. -/
theorem IsUniversalDiffSet.image_add_right {S : Set E} (hS : IsUniversalDiffSet S) (v : E) :
    IsUniversalDiffSet ((fun x ↦ x + v) '' S) := by
  convert hS.preimage_add_right (-v) using 1
  ext x
  simp [← sub_eq_add_neg]

/-- Image under left translation `x ↦ v + x` preserves universal differentiability. -/
theorem IsUniversalDiffSet.image_add_left {S : Set E} (hS : IsUniversalDiffSet S) (v : E) :
    IsUniversalDiffSet ((fun x ↦ v + x) '' S) := by
  simpa [add_comm] using hS.image_add_right v

/-- Image under subtraction of a constant `x ↦ x - v` preserves universal differentiability. -/
theorem IsUniversalDiffSet.image_sub_const {S : Set E} (hS : IsUniversalDiffSet S) (v : E) :
    IsUniversalDiffSet ((fun x ↦ x - v) '' S) := by
  simpa [sub_eq_add_neg] using hS.image_add_right (-v)

/-- Pointwise vector translation `v +ᵥ S` preserves universal differentiability. -/
theorem IsUniversalDiffSet.vadd_set {S : Set E} (hS : IsUniversalDiffSet S) (v : E) :
    IsUniversalDiffSet (v +ᵥ S) := by
  rw [← image_vadd]
  exact hS.image_add_left v

/-- Pointwise translation `v +ᵥ S` is a universal differentiability set if and only if `S` is. -/
@[simp]
theorem isUniversalDiffSet_vadd_set_iff {S : Set E} (v : E) :
    IsUniversalDiffSet (v +ᵥ S) ↔ IsUniversalDiffSet S :=
  ⟨fun h ↦ by simpa [neg_vadd_vadd] using h.vadd_set (-v), fun h ↦ h.vadd_set v⟩

/-- Pointwise translation `v +ᵥ S` is a non-universal differentiability set if and only if `S`
is. -/
@[simp]
theorem isNonUniversalDiffSet_vadd_set_iff {S : Set E} (v : E) :
    IsNonUniversalDiffSet (v +ᵥ S) ↔ IsNonUniversalDiffSet S := by
  rw [isNonUniversalDiffSet_iff_not_isUniversalDiffSet,
    isNonUniversalDiffSet_iff_not_isUniversalDiffSet, isUniversalDiffSet_vadd_set_iff]

private lemma isUniversalDiffSet_preimage_cle (e : E ≃L[ℝ] F) {S : Set F}
    (hS : IsUniversalDiffSet S) : IsUniversalDiffSet (e ⁻¹' S) := by
  intro f hf
  have hsymm : Metric.IsLipschitz (e.symm : F → E) :=
    e.symm.toContinuousLinearMap.lipschitzWith.isLipschitz
  obtain ⟨y, hyS, hfy⟩ := hS (f ∘ e.symm) (hf.comp hsymm)
  refine ⟨e.symm y, by simpa using hyS, ?_⟩
  have hfy' : DifferentiableAt ℝ (f ∘ e.symm) (e (e.symm y)) := by
    simpa using hfy
  have hcomp : DifferentiableAt ℝ ((f ∘ e.symm) ∘ e) (e.symm y) :=
    DifferentiableAt.comp (e.symm y) hfy' (e.differentiableAt (x := e.symm y))
  simpa [Function.comp_def] using hcomp

/-- Preimage under a continuous `ℝ`-linear equivalence preserves and reflects universal
differentiability. -/
theorem isUniversalDiffSet_preimage_iff_cle (e : E ≃L[ℝ] F) {S : Set F} :
    IsUniversalDiffSet (e ⁻¹' S) ↔ IsUniversalDiffSet S :=
  ⟨fun h ↦ by simpa using isUniversalDiffSet_preimage_cle e.symm h,
    isUniversalDiffSet_preimage_cle e⟩

/-- Image under a continuous `ℝ`-linear equivalence preserves and reflects universal
differentiability. -/
theorem isUniversalDiffSet_image_iff_cle (e : E ≃L[ℝ] F) {S : Set E} :
    IsUniversalDiffSet (e '' S) ↔ IsUniversalDiffSet S := by
  rw [e.image_eq_preimage_symm, isUniversalDiffSet_preimage_iff_cle e.symm]

/-- Preimage under a continuous `ℝ`-linear equivalence preserves and reflects non-universal
differentiability. -/
theorem isNonUniversalDiffSet_preimage_iff_cle (e : E ≃L[ℝ] F) {S : Set F} :
    IsNonUniversalDiffSet (e ⁻¹' S) ↔ IsNonUniversalDiffSet S := by
  rw [isNonUniversalDiffSet_iff_not_isUniversalDiffSet,
    isNonUniversalDiffSet_iff_not_isUniversalDiffSet, isUniversalDiffSet_preimage_iff_cle e]

/-- Image under a continuous `ℝ`-linear equivalence preserves and reflects non-universal
differentiability. -/
theorem isNonUniversalDiffSet_image_iff_cle (e : E ≃L[ℝ] F) {S : Set E} :
    IsNonUniversalDiffSet (e '' S) ↔ IsNonUniversalDiffSet S := by
  rw [isNonUniversalDiffSet_iff_not_isUniversalDiffSet,
    isNonUniversalDiffSet_iff_not_isUniversalDiffSet, isUniversalDiffSet_image_iff_cle e]

/-- Pointwise dilation `c • S` by a nonzero real scalar `c ≠ 0` preserves universal
differentiability. -/
theorem IsUniversalDiffSet.smul_set {S : Set E} (hS : IsUniversalDiffSet S) {c : ℝ}
    (hc : c ≠ 0) : IsUniversalDiffSet (c • S) := by
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  have he : e '' S = c • S := by
    ext x
    simp [e, Set.mem_smul_set]
  rw [← he]
  exact (isUniversalDiffSet_image_iff_cle e).mpr hS

/-- Pointwise dilation `c • S` by a nonzero real scalar `c ≠ 0` is a universal differentiability
set if and only if `S` is. -/
theorem isUniversalDiffSet_smul_set_iff {S : Set E} {c : ℝ} (hc : c ≠ 0) :
    IsUniversalDiffSet (c • S) ↔ IsUniversalDiffSet S :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using h.smul_set (inv_ne_zero hc),
    fun h ↦ h.smul_set hc⟩

/-- Homothetic copy `v +ᵥ (c • S)` by `c ≠ 0` and `v : E` of a universal differentiability set is
a universal differentiability set. -/
theorem IsUniversalDiffSet.vadd_smul_set {S : Set E} (hS : IsUniversalDiffSet S) {c : ℝ}
    (hc : c ≠ 0) (v : E) : IsUniversalDiffSet (v +ᵥ (c • S)) :=
  (hS.smul_set hc).vadd_set v

end AffineLinearInvariance

/-! ### 3. Rademacher positive-measure base cases -/

section RademacherBaseCases

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- By Rademacher's theorem, in a finite-dimensional real normed space equipped with an additive
Haar measure `μ`, every subset `S` satisfying `μ S ≠ 0` is a universal differentiability set. -/
theorem isUniversalDiffSet_of_measure_ne_zero [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure] {S : Set E} (hS : μ S ≠ 0) :
    IsUniversalDiffSet S := by
  intro f ⟨K, hK⟩
  by_contra! hnd
  have hae : ∀ᵐ x ∂μ, DifferentiableAt ℝ f x := hK.ae_differentiableAt
  exact hS (measure_mono_null (fun x hx ↦ hnd x hx) (ae_iff.mp hae))

/-- Every nonempty open subset of a finite-dimensional real normed space is a universal
differentiability set. -/
theorem isUniversalDiffSet_of_isOpen [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U)
    (hne : U.Nonempty) : IsUniversalDiffSet U := by
  let mE : MeasurableSpace E := borel E
  have hBorel : BorelSpace E := ⟨rfl⟩
  let b := Module.Basis.ofVectorSpace ℝ E
  exact isUniversalDiffSet_of_measure_ne_zero (μ := b.addHaar) (hU.measure_ne_zero b.addHaar hne)

/-- Every finite-dimensional real normed space is a universal differentiability set in itself. -/
theorem isUniversalDiffSet_univ [FiniteDimensional ℝ E] :
    IsUniversalDiffSet (Set.univ : Set E) :=
  isUniversalDiffSet_of_isOpen isOpen_univ univ_nonempty

/-- In a finite-dimensional real normed space, `Set.univ` is not a non-universal differentiability
set. -/
theorem not_isNonUniversalDiffSet_univ [FiniteDimensional ℝ E] :
    ¬ IsNonUniversalDiffSet (Set.univ : Set E) :=
  isUniversalDiffSet_univ.not_isNonUniversalDiffSet

/-- Every open ball `Metric.ball x₀ r` of positive radius `0 < r` in a finite-dimensional real
normed space is a universal differentiability set. -/
theorem isUniversalDiffSet_ball [FiniteDimensional ℝ E] (x₀ : E) {r : ℝ} (hr : 0 < r) :
    IsUniversalDiffSet (Metric.ball x₀ r) :=
  isUniversalDiffSet_of_isOpen Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)

/-- Every closed ball `Metric.closedBall x₀ r` of positive radius `0 < r` in a finite-dimensional
real normed space is a universal differentiability set. -/
theorem isUniversalDiffSet_closedBall [FiniteDimensional ℝ E] (x₀ : E) {r : ℝ} (hr : 0 < r) :
    IsUniversalDiffSet (Metric.closedBall x₀ r) :=
  (isUniversalDiffSet_ball x₀ hr).mono Metric.ball_subset_closedBall

/-- Standard Lean axioms positive base case: every finite-dimensional real normed space (of any
  dimension
`d ≥ 0`) contains a compact universal differentiability set, namely the closed unit ball
`Metric.closedBall 0 1`. -/
theorem exists_isCompact_isUniversalDiffSet [FiniteDimensional ℝ E] :
    ∃ C : Set E, IsCompact C ∧ IsUniversalDiffSet C :=
  ⟨Metric.closedBall 0 1, isCompact_closedBall 0 1, isUniversalDiffSet_closedBall 0 zero_lt_one⟩

end RademacherBaseCases

/-! ### 4. Zero-dimensional characterization and geometric hyperplane obstructions -/

section GeometricObstructions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Zero-dimensional characterization: in a `Subsingleton` real normed space `E`, a subset `S ⊆ E`
is a universal differentiability set if and only if `S` is nonempty. -/
theorem isUniversalDiffSet_iff_nonempty_of_subsingleton [Subsingleton E] {S : Set E} :
    IsUniversalDiffSet S ↔ S.Nonempty := by
  refine ⟨IsUniversalDiffSet.nonempty, ?_⟩
  rintro ⟨x₀, hx₀⟩ f -
  refine ⟨x₀, hx₀, ?_⟩
  have hconst : f = fun _ ↦ f x₀ := funext fun x ↦ congrArg f (Subsingleton.elim x x₀)
  rw [hconst]
  exact differentiableAt_const (f x₀)

/-- Sharpness of `2 ≤ d` at `d = 0`: in `EuclideanSpace ℝ (Fin 0)`, no subset of Lebesgue measure
zero is a universal differentiability set. -/
theorem not_exists_volume_eq_zero_isUniversalDiffSet_fin_zero :
    ¬ ∃ S : Set (EuclideanSpace ℝ (Fin 0)),
        MeasureTheory.volume S = 0 ∧ IsUniversalDiffSet S := by
  rintro ⟨S, hvol, huds⟩
  obtain ⟨x, hx⟩ := huds.nonempty
  have huniv : S = Set.univ := eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
  rw [huniv] at hvol
  exact (NeZero.ne (MeasureTheory.volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))))) hvol

private lemma not_differentiableAt_abs_zero :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
  intro hd
  have hmin : IsLocalMin (fun t : ℝ ↦ |t|) 0 :=
    Eventually.of_forall fun t ↦ by simp
  have hderiv0 : HasDerivAt (fun t : ℝ ↦ |t|) 0 0 := by
    have h0 := hmin.hasDerivAt_eq_zero hd.hasDerivAt
    simpa [h0] using hd.hasDerivAt
  have hslope := hderiv0.tendsto_slope_zero_right
  have heq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ • (|(0 : ℝ) + t| - |(0 : ℝ)|) = 1 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [abs_of_pos ht, inv_mul_cancel₀ ht.ne']
  have hlim : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hslope.congr' heq
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Affine hyperplane obstruction: for any nonzero continuous linear functional `φ : E →L[ℝ] ℝ`
and any scalar `c : ℝ`, the affine level hyperplane `{x : E | φ x = c}` is a non-universal
differentiability set, witnessed by `x ↦ |φ x - c|`. -/
theorem isNonUniversalDiffSet_levelSet_continuousLinearMap {φ : E →L[ℝ] ℝ} (hφ : φ ≠ 0)
    (c : ℝ) : IsNonUniversalDiffSet {x : E | φ x = c} := by
  have hex : ∃ v : E, φ v ≠ 0 := by
    by_contra! hall
    exact hφ (ContinuousLinearMap.ext hall)
  obtain ⟨v, hv⟩ := hex
  let w : E := (φ v)⁻¹ • v
  have hφw : φ w = 1 := by
    simp [w, inv_mul_cancel₀ hv]
  have hlip : Metric.IsLipschitz (fun x : E ↦ |φ x - c|) :=
    ((φ.lipschitzWith.isLipschitz.sub (Metric.isLipschitz_const c))).abs
  refine ⟨fun x ↦ |φ x - c|, hlip, fun x₀ hx₀ hd ↦ ?_⟩
  have hline : DifferentiableAt ℝ (fun t : ℝ ↦ x₀ + t • w) 0 :=
    (differentiableAt_id.smul_const w).const_add x₀
  have hcomp : DifferentiableAt ℝ ((fun x : E ↦ |φ x - c|) ∘ fun t : ℝ ↦ x₀ + t • w) 0 :=
    DifferentiableAt.comp (0 : ℝ) (by simpa using hd) hline
  have heq : ((fun x : E ↦ |φ x - c|) ∘ fun t : ℝ ↦ x₀ + t • w) = fun t : ℝ ↦ |t| := by
    ext t
    have hx₀' : φ x₀ = c := hx₀
    simp [map_add, map_smul, hx₀', hφw]
  rw [heq] at hcomp
  exact not_differentiableAt_abs_zero hcomp

/-- Every subset `S ⊆ E` contained in an affine level hyperplane `{x : E | φ x = c}` of a nonzero
continuous linear functional `φ : E →L[ℝ] ℝ` is a non-universal differentiability set. -/
theorem isNonUniversalDiffSet_of_subset_levelSet {φ : E →L[ℝ] ℝ} (hφ : φ ≠ 0) {c : ℝ} {S : Set E}
    (hS : ∀ x ∈ S, φ x = c) : IsNonUniversalDiffSet S :=
  (isNonUniversalDiffSet_levelSet_continuousLinearMap hφ c).mono hS

/-- In a finite-dimensional real normed space equipped with an additive Haar measure `μ`, every
affine level hyperplane `{x : E | φ x = c}` of a nonzero continuous linear functional
`φ : E →L[ℝ] ℝ` has `μ`-measure zero. -/
theorem measure_levelSet_continuousLinearMap_eq_zero [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] {φ : E →L[ℝ] ℝ} (hφ : φ ≠ 0)
    (c : ℝ) : μ {x : E | φ x = c} = 0 := by
  have hex : ∃ v : E, φ v ≠ 0 := by
    by_contra! hall
    exact hφ (ContinuousLinearMap.ext hall)
  obtain ⟨v, hv⟩ := hex
  let w : E := (c * (φ v)⁻¹) • v
  have hφw : φ w = c := by
    simp [w, mul_assoc, inv_mul_cancel₀ hv]
  have hker_ne : LinearMap.ker (φ : E →ₗ[ℝ] ℝ) ≠ ⊤ := by
    intro htop
    have hmem : v ∈ LinearMap.ker (φ : E →ₗ[ℝ] ℝ) := by
      rw [htop]
      trivial
    exact hv (LinearMap.mem_ker.mp hmem)
  have hker_null : μ (LinearMap.ker (φ : E →ₗ[ℝ] ℝ) : Set E) = 0 :=
    Measure.addHaar_submodule μ (LinearMap.ker (φ : E →ₗ[ℝ] ℝ)) hker_ne
  have htrans :
      {x : E | φ x = c} = (fun x ↦ x - w) ⁻¹' (LinearMap.ker (φ : E →ₗ[ℝ] ℝ) : Set E) := by
    ext x
    simp [LinearMap.mem_ker, sub_eq_zero, hφw]
  rw [htrans]
  simpa [sub_eq_add_neg] using (measure_preimage_add_right μ (-w) _).trans hker_null

/-- Proper closed subspace obstruction: if `M < ⊤` is a proper closed `ℝ`-linear subspace of `E`,
then every subset `S ⊆ M` is a non-universal differentiability set in `E`. -/
theorem isNonUniversalDiffSet_of_subset_proper_closed_submodule {M : Submodule ℝ E}
    (hM_cl : IsClosed (M : Set E)) (hM_ne : M ≠ ⊤) {S : Set E} (hS : S ⊆ M) :
    IsNonUniversalDiffSet S := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, x₀ ∉ (M : Set E) := by
    by_contra! hall
    exact hM_ne (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨φ, u, hφM, huφ⟩ := geometric_hahn_banach_closed_point M.convex hM_cl hx₀
  have hu_pos : 0 < u := by
    simpa using hφM 0 M.zero_mem
  have hφ_ne : φ ≠ 0 := by
    intro h0
    rw [h0, zero_apply] at huφ
    exact (lt_irrefl (0 : ℝ)) (hu_pos.trans huφ)
  refine isNonUniversalDiffSet_of_subset_levelSet hφ_ne (c := 0) fun x hx ↦ ?_
  have hxM : x ∈ M := hS hx
  by_contra hne
  have hsmul : (u * (φ x)⁻¹) • x ∈ M := M.smul_mem (u * (φ x)⁻¹) hxM
  have hlt := hφM ((u * (φ x)⁻¹) • x) hsmul
  rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one] at hlt
  exact (lt_irrefl u) hlt

/-- Singleton obstruction: in any nontrivial real normed space `E`, every singleton `{x₀}` is a
non-universal differentiability set. -/
theorem isNonUniversalDiffSet_singleton [Nontrivial E] (x₀ : E) :
    IsNonUniversalDiffSet ({x₀} : Set E) := by
  have hbot_cl : IsClosed ((⊥ : Submodule ℝ E) : Set E) := by simp
  have h0 : IsNonUniversalDiffSet ({(0 : E)} : Set E) :=
    isNonUniversalDiffSet_of_subset_proper_closed_submodule hbot_cl bot_ne_top (by simp)
  have hvadd : x₀ +ᵥ ({(0 : E)} : Set E) = {x₀} := by simp
  rw [← hvadd, isNonUniversalDiffSet_vadd_set_iff]
  exact h0

/-- In any nontrivial real normed space `E`, no singleton `{x₀}` is a universal differentiability
set. -/
theorem not_isUniversalDiffSet_singleton [Nontrivial E] (x₀ : E) :
    ¬ IsUniversalDiffSet ({x₀} : Set E) :=
  (isNonUniversalDiffSet_singleton x₀).not_isUniversalDiffSet

end GeometricObstructions

end PaperLib.NormedSpace
