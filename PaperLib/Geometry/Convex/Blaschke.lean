module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Topology.MetricSpace.Closeds
public import TauCeti.Analysis.Convex.Caratheodory

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Hyperspace Completeness, Hausdorff Continuity, and the Blaschke Selection Theorem

This module connects the metric space `ConvexBody V` of convex bodies in a real normed vector space
`V` to the Vietoris–Hausdorff hyperspace `TopologicalSpace.NonemptyCompacts V` of nonempty compact
subsets of `V`, establishes completeness of `ConvexBody V` and joint Hausdorff continuity of
Minkowski addition and scalar dilation, constructs the `1`-Lipschitz convex-hull operator in finite
dimensions, and proves both the general compact-envelope form and the classical finite-dimensional
forms of Blaschke's selection theorem:

- Inclusion `ConvexBody.toNonemptyCompacts : ConvexBody V → TopologicalSpace.NonemptyCompacts V`,
  its isometric and closed-embedding properties (`ConvexBody.isometry_toNonemptyCompacts`,
  `TopologicalSpace.NonemptyCompacts.isClosed_setOf_convex`,
  `ConvexBody.range_toNonemptyCompacts`, `ConvexBody.isClosedEmbedding_toNonemptyCompacts`),
  completeness (`CompleteSpace (ConvexBody V)` when `V` is complete), and explicit positive and
  negative convexity witnesses in `TopologicalSpace.NonemptyCompacts ℝ`
  (`TopologicalSpace.NonemptyCompacts.unitInterval`,
  `TopologicalSpace.NonemptyCompacts.twoPointZeroTwo`).
- Singleton convex bodies (`ConvexBody.singleton`), Hausdorff metric laws for scalar dilation,
  translation, and Minkowski addition (`ConvexBody.dist_smul`, `ConvexBody.dist_singleton_add`,
  `ConvexBody.dist_add_add_le`), joint continuity (`ContinuousAdd (ConvexBody V)`,
  `ContinuousSMul ℝ (ConvexBody V)`), and the `1`-Lipschitz convex-hull operator in finite
  dimensions (via `TauCeti.Analysis.Convex.Caratheodory`)
  (`TopologicalSpace.NonemptyCompacts.convexHullBody`,
  `TopologicalSpace.NonemptyCompacts.lipschitzWith_one_convexHullBody`,
  `TopologicalSpace.NonemptyCompacts.dist_convexHullBody_le`).
- Blaschke's selection theorem: compactness of `{K : ConvexBody V | (K : Set V) ⊆ C}` for any
  compact envelope `C` (`ConvexBody.isCompact_setOf_subset`), and in finite dimensions compactness
  for closed bounded envelopes (`ConvexBody.isCompact_setOf_subset_of_isClosed_of_isBounded`),
  properness of `ConvexBody V` (`ProperSpace (ConvexBody V)`,
  `ConvexBody.isCompact_metricClosedBall`), and sequential compactness of uniformly norm-bounded
  sequences of convex bodies (`ConvexBody.blaschke_selection`,
  `ConvexBody.blaschke_selection_of_exists_norm_le`).

## Main declarations

- `ConvexBody.toNonemptyCompacts`: the canonical inclusion of `ConvexBody V` into
  `TopologicalSpace.NonemptyCompacts V`.
- `ConvexBody.isometry_toNonemptyCompacts`,
  `TopologicalSpace.NonemptyCompacts.isClosed_setOf_convex`,
  `ConvexBody.range_toNonemptyCompacts`,
  `ConvexBody.isClosedEmbedding_toNonemptyCompacts`: isometric and closed topological embedding of
  convex bodies into the hyperspace of nonempty compact sets.
- `ConvexBody.singleton`: the singleton convex body `{v}` in a real topological module.
- `ConvexBody.dist_smul`, `ConvexBody.dist_singleton_add`, `ConvexBody.dist_add_add_le`:
  Hausdorff metric scaling, translation invariance, and subadditivity under Minkowski addition.
- `TopologicalSpace.NonemptyCompacts.convexHullBody`,
  `TopologicalSpace.NonemptyCompacts.lipschitzWith_one_convexHullBody`,
  `TopologicalSpace.NonemptyCompacts.dist_convexHullBody_le`: the `1`-Lipschitz convex-hull map on
  `NonemptyCompacts V` in finite dimensions.
- `ConvexBody.isCompact_setOf_subset`,
  `ConvexBody.isCompact_setOf_subset_of_isClosed_of_isBounded`,
  `ConvexBody.isCompact_metricClosedBall`,
  `ConvexBody.blaschke_selection`,
  `ConvexBody.blaschke_selection_of_exists_norm_le`: Blaschke's selection theorem in general and
  finite-dimensional real normed spaces.
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped Pointwise Topology NNReal

variable {V : Type*}

/-! ### Closed Isometric Embedding into the Hyperspace of Nonempty Compacts -/

namespace ConvexBody

section SMul

variable [TopologicalSpace V] [AddCommMonoid V] [SMul ℝ V]

/-- View a convex body `K : ConvexBody V` as an element of the hyperspace
`TopologicalSpace.NonemptyCompacts V` by forgetting convexity. -/
def toNonemptyCompacts (K : ConvexBody V) : NonemptyCompacts V :=
  ⟨⟨K.carrier, K.isCompact'⟩, K.nonempty'⟩

/-- Definitional unfolding of `ConvexBody.toNonemptyCompacts`. -/
theorem toNonemptyCompacts_def (K : ConvexBody V) :
    K.toNonemptyCompacts = ⟨⟨K.carrier, K.isCompact'⟩, K.nonempty'⟩ :=
  rfl

/-- `ConvexBody.toNonemptyCompacts` is injective. -/
theorem toNonemptyCompacts_injective :
    Function.Injective (toNonemptyCompacts (V := V)) := by
  intro K L h
  have hc : K.carrier = L.carrier := congrArg (fun A : NonemptyCompacts V ↦ (A : Set V)) h
  cases K
  cases L
  congr

end SMul

section TVS

variable [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]

/-- The underlying set of `K.toNonemptyCompacts` coincides with the underlying set of `K`. -/
@[simp, grind =]
theorem coe_toNonemptyCompacts (K : ConvexBody V) :
    (K.toNonemptyCompacts : Set V) = (K : Set V) := by
  rfl

/-- Membership in `K.toNonemptyCompacts` coincides with membership in `K`. -/
@[simp, grind =]
theorem mem_toNonemptyCompacts {K : ConvexBody V} {x : V} :
    x ∈ K.toNonemptyCompacts ↔ x ∈ K :=
  Iff.rfl

/-- The singleton `{v}` as a convex body in a real topological module `V`. -/
def singleton (v : V) : ConvexBody V :=
  ⟨{v}, convex_singleton v, isCompact_singleton, singleton_nonempty v⟩

/-- Definitional unfolding of `ConvexBody.singleton`. -/
theorem singleton_def (v : V) :
    singleton v = ⟨{v}, convex_singleton v, isCompact_singleton, singleton_nonempty v⟩ :=
  rfl

/-- The underlying set of `ConvexBody.singleton v` is `{v}`. -/
@[simp, grind =]
theorem coe_singleton (v : V) :
    (singleton v : Set V) = {v} := by
  rfl

/-- Membership in `ConvexBody.singleton v` holds if and only if `x = v`. -/
@[simp, grind =]
theorem mem_singleton {v x : V} :
    x ∈ singleton v ↔ x = v :=
  Iff.rfl

/-- The singleton convex body `{0}` equals the zero convex body `0 : ConvexBody V`. -/
@[simp, grind =]
theorem singleton_zero :
    singleton (0 : V) = 0 := by
  ext x
  rfl

end TVS

end ConvexBody

section HyperspaceEmbedding

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace ConvexBody

/-- The inclusion `ConvexBody.toNonemptyCompacts` of convex bodies into nonempty compact subsets is
an isometry with respect to the Hausdorff metric. -/
theorem isometry_toNonemptyCompacts :
    Isometry (toNonemptyCompacts (V := V)) :=
  fun K L ↦ by
    rw [edist_dist, edist_dist]
    rfl

/-- The Hausdorff distance between `K.toNonemptyCompacts` and `L.toNonemptyCompacts` equals
`dist K L`. -/
@[simp, grind =]
theorem dist_toNonemptyCompacts (K L : ConvexBody V) :
    dist K.toNonemptyCompacts L.toNonemptyCompacts = dist K L :=
  isometry_toNonemptyCompacts.dist_eq K L

end ConvexBody

namespace TopologicalSpace.NonemptyCompacts

/-- In a real normed vector space `V`, the set of convex nonempty compact subsets is closed in the
Hausdorff metric topology on `TopologicalSpace.NonemptyCompacts V`. -/
theorem isClosed_setOf_convex :
    IsClosed {A : NonemptyCompacts V | Convex ℝ (A : Set V)} := by
  rw [← isSeqClosed_iff_isClosed]
  intro Aseq A hAseq hlim x hx y hy a b ha hb hab
  rw [Metric.tendsto_nhds] at hlim
  rw [A.isCompact.isClosed.mem_iff_infDist_zero A.nonempty]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) infDist_nonneg
  rw [zero_add]
  obtain ⟨n, hn⟩ := (hlim (ε / 2) (half_pos hε)).exists
  have hd1 : dist A (Aseq n) < ε / 2 := by rwa [dist_comm]
  obtain ⟨xn, hxn, dxn⟩ := exists_dist_lt_of_hausdorffDist_lt hx hd1 (edist_ne_top A (Aseq n))
  obtain ⟨yn, hyn, dyn⟩ := exists_dist_lt_of_hausdorffDist_lt hy hd1 (edist_ne_top A (Aseq n))
  have hzn : a • xn + b • yn ∈ (Aseq n : Set V) := hAseq n hxn hyn ha hb hab
  obtain ⟨z, hz, dz⟩ := exists_dist_lt_of_hausdorffDist_lt hzn hn (edist_ne_top (Aseq n) A)
  refine (infDist_le_dist_of_mem hz).trans ?_
  calc
    dist (a • x + b • y) z
      ≤ dist (a • x + b • y) (a • xn + b • yn) + dist (a • xn + b • yn) z :=
        dist_triangle _ _ _
    _ = ‖a • (x - xn) + b • (y - yn)‖ + dist (a • xn + b • yn) z := by
        rw [dist_eq_norm, add_sub_add_comm, ← smul_sub, ← smul_sub]
    _ ≤ ‖a • (x - xn)‖ + ‖b • (y - yn)‖ + dist (a • xn + b • yn) z := by
        gcongr; exact norm_add_le _ _
    _ = a * dist x xn + b * dist y yn + dist (a • xn + b • yn) z := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
          ← dist_eq_norm, ← dist_eq_norm]
    _ ≤ a * (ε / 2) + b * (ε / 2) + ε / 2 := by gcongr
    _ = ε := by linear_combination (ε / 2) * hab

end TopologicalSpace.NonemptyCompacts

namespace ConvexBody

/-- The range of `ConvexBody.toNonemptyCompacts` consists precisely of those nonempty compact sets
that are convex over `ℝ`. -/
theorem range_toNonemptyCompacts :
    Set.range (toNonemptyCompacts (V := V)) =
      {A : NonemptyCompacts V | Convex ℝ (A : Set V)} := by
  ext A
  refine ⟨?_, fun hA ↦ ⟨⟨A, hA, A.isCompact, A.nonempty⟩, rfl⟩⟩
  rintro ⟨K, rfl⟩
  exact K.convex

/-- The inclusion `ConvexBody.toNonemptyCompacts` is a closed topological embedding into
`TopologicalSpace.NonemptyCompacts V`. -/
theorem isClosedEmbedding_toNonemptyCompacts :
    Topology.IsClosedEmbedding (toNonemptyCompacts (V := V)) where
  __ := isometry_toNonemptyCompacts.isEmbedding
  isClosed_range := range_toNonemptyCompacts (V := V) ▸
    TopologicalSpace.NonemptyCompacts.isClosed_setOf_convex

/-- If `V` is a complete real normed space, then `ConvexBody V` is a complete metric space under the
Hausdorff distance. -/
instance instCompleteSpace [CompleteSpace V] : CompleteSpace (ConvexBody V) :=
  isometry_toNonemptyCompacts.isUniformInducing.completeSpace
    isClosedEmbedding_toNonemptyCompacts.isClosed_range.isComplete

end ConvexBody

end HyperspaceEmbedding

/-! ### Non-Vacuity Witnesses for Convexity in `NonemptyCompacts ℝ` -/

namespace TopologicalSpace.NonemptyCompacts

/-- The closed unit interval `[0, 1]` as an element of `TopologicalSpace.NonemptyCompacts ℝ`. -/
def unitInterval : NonemptyCompacts ℝ :=
  ⟨⟨Icc (0 : ℝ) 1, isCompact_Icc⟩, nonempty_Icc.mpr zero_le_one⟩

/-- Definitional unfolding of `TopologicalSpace.NonemptyCompacts.unitInterval`. -/
theorem unitInterval_def :
    unitInterval = ⟨⟨Icc (0 : ℝ) 1, isCompact_Icc⟩, nonempty_Icc.mpr zero_le_one⟩ :=
  rfl

/-- The underlying set of `TopologicalSpace.NonemptyCompacts.unitInterval` is `[0, 1]`. -/
@[simp, grind =]
theorem coe_unitInterval :
    (unitInterval : Set ℝ) = Icc (0 : ℝ) 1 :=
  rfl

/-- The two-point set `{0, 2}` as an element of `TopologicalSpace.NonemptyCompacts ℝ`. -/
def twoPointZeroTwo : NonemptyCompacts ℝ :=
  ⟨⟨({0, 2} : Set ℝ), ((finite_singleton (2 : ℝ)).insert 0).isCompact⟩,
    insert_nonempty 0 {2}⟩

/-- Definitional unfolding of `TopologicalSpace.NonemptyCompacts.twoPointZeroTwo`. -/
theorem twoPointZeroTwo_def :
    twoPointZeroTwo =
      ⟨⟨({0, 2} : Set ℝ), ((finite_singleton (2 : ℝ)).insert 0).isCompact⟩,
        insert_nonempty 0 {2}⟩ :=
  rfl

/-- The underlying set of `TopologicalSpace.NonemptyCompacts.twoPointZeroTwo` is `{0, 2}`. -/
@[simp, grind =]
theorem coe_twoPointZeroTwo :
    (twoPointZeroTwo : Set ℝ) = ({0, 2} : Set ℝ) :=
  rfl

/-- Positive witness: `unitInterval = [0, 1]` belongs to `{A : NonemptyCompacts ℝ | Convex ℝ A}`. -/
theorem convex_unitInterval :
    Convex ℝ (unitInterval : Set ℝ) :=
  convex_Icc 0 1

/-- Negative witness: the two-point compact set `{0, 2}` is not convex in `ℝ`. -/
theorem not_convex_twoPointZeroTwo :
    ¬ Convex ℝ (twoPointZeroTwo : Set ℝ) := by
  intro h
  have h0 : (0 : ℝ) ∈ (twoPointZeroTwo : Set ℝ) := mem_insert 0 {2}
  have h2 : (2 : ℝ) ∈ (twoPointZeroTwo : Set ℝ) :=
    mem_insert_of_mem 0 (mem_singleton_iff.mpr rfl)
  have h1 : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ) ∈ (twoPointZeroTwo : Set ℝ) :=
    h h0 h2 (by positivity) (by positivity) (by norm_num)
  rw [coe_twoPointZeroTwo] at h1
  norm_num at h1

/-- Non-vacuity witness: there exists a nonempty compact subset of `ℝ` that is convex. -/
theorem exists_convex_nonemptyCompacts_real :
    ∃ A : NonemptyCompacts ℝ, Convex ℝ (A : Set ℝ) :=
  ⟨unitInterval, convex_unitInterval⟩

/-- Non-tautology witness: there exists a nonempty compact subset of `ℝ` that is not convex. -/
theorem exists_not_convex_nonemptyCompacts_real :
    ∃ A : NonemptyCompacts ℝ, ¬ Convex ℝ (A : Set ℝ) :=
  ⟨twoPointZeroTwo, not_convex_twoPointZeroTwo⟩

end TopologicalSpace.NonemptyCompacts

/-! ### Hausdorff Metric Laws and Joint Continuity of Minkowski Operations -/

namespace ConvexBody

section NormedOperations

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The singleton embedding `v ↦ ConvexBody.singleton v` is an isometry from `V` into
`ConvexBody V`. -/
theorem isometry_singleton :
    Isometry (singleton (V := V)) :=
  fun u v ↦ by
    rw [edist_dist, edist_dist, ← hausdorffDist_coe, coe_singleton, coe_singleton,
      hausdorffDist_singleton]

/-- Dilation homogeneity of Hausdorff distance on `ConvexBody V`:
`dist (c • K) (c • L) = |c| * dist K L`. -/
theorem dist_smul (c : ℝ) (K L : ConvexBody V) :
    dist (c • K) (c • L) = |c| * dist K L := by
  have hle : ∀ (a : ℝ) (A B : ConvexBody V), dist (a • A) (a • B) ≤ |a| * dist A B := by
    intro a A B
    refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
      refine ⟨a • y, smul_mem_smul_set hy, ?_⟩
      rw [dist_smul₀, Real.norm_eq_abs, ← hxy]
      exact mul_le_mul_of_nonneg_left
        (infDist_le_hausdorffDist_of_mem hx hausdorffEDist_ne_top) (abs_nonneg a)
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hyx⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty y
      refine ⟨a • x, smul_mem_smul_set hx, ?_⟩
      rw [dist_smul₀, Real.norm_eq_abs, ← hyx, ← hausdorffDist_coe, hausdorffDist_comm]
      exact mul_le_mul_of_nonneg_left
        (infDist_le_hausdorffDist_of_mem hy hausdorffEDist_ne_top) (abs_nonneg a)
  refine le_antisymm (hle c K L) ?_
  by_cases hc : c = 0
  · subst hc
    simp
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    have h1 := hle c⁻¹ (c • K) (c • L)
    rw [inv_smul_smul₀ hc, inv_smul_smul₀ hc, abs_inv, inv_mul_eq_div,
      le_div_iff₀' hc_pos] at h1
    exact h1

/-- Translation invariance of Hausdorff distance on `ConvexBody V` by a singleton convex body
`{v}`. -/
@[simp, grind =]
theorem dist_singleton_add (v : V) (K L : ConvexBody V) :
    dist (singleton v + K) (singleton v + L) = dist K L := by
  rw [← hausdorffDist_coe, coe_add, coe_add, coe_singleton]
  have h1 : ({v} : Set V) + (K : Set V) = (v + ·) '' (K : Set V) := Set.singleton_add
  have h2 : ({v} : Set V) + (L : Set V) = (v + ·) '' (L : Set V) := Set.singleton_add
  rw [h1, h2, hausdorffDist_image (isometry_add_left v), hausdorffDist_coe]

/-- Subadditivity of the Hausdorff distance under Minkowski addition of convex bodies:
`dist (K₁ + K₂) (L₁ + L₂) ≤ dist K₁ L₁ + dist K₂ L₂`. -/
theorem dist_add_add_le (K₁ K₂ L₁ L₂ : ConvexBody V) :
    dist (K₁ + K₂) (L₁ + L₂) ≤ dist K₁ L₁ + dist K₂ L₂ := by
  have hdir : ∀ (A₁ A₂ B₁ B₂ : ConvexBody V) (z : V),
      z ∈ (A₁ + A₂ : ConvexBody V) →
      ∃ w ∈ (B₁ + B₂ : ConvexBody V), dist z w ≤ dist A₁ B₁ + dist A₂ B₂ := by
    rintro A₁ A₂ B₁ B₂ _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    obtain ⟨y₁, hy₁, hxy₁⟩ := B₁.isCompact.exists_infDist_eq_dist B₁.nonempty x₁
    obtain ⟨y₂, hy₂, hxy₂⟩ := B₂.isCompact.exists_infDist_eq_dist B₂.nonempty x₂
    refine ⟨y₁ + y₂, add_mem_add hy₁ hy₂, ?_⟩
    calc
      dist (x₁ + x₂) (y₁ + y₂) ≤ dist x₁ y₁ + dist x₂ y₂ := _root_.dist_add_add_le x₁ x₂ y₁ y₂
      _ = infDist x₁ B₁ + infDist x₂ B₂ := by rw [← hxy₁, ← hxy₂]
      _ ≤ dist A₁ B₁ + dist A₂ B₂ :=
        add_le_add (infDist_le_hausdorffDist_of_mem hx₁ hausdorffEDist_ne_top)
          (infDist_le_hausdorffDist_of_mem hx₂ hausdorffEDist_ne_top)
  refine hausdorffDist_le_of_mem_dist (add_nonneg dist_nonneg dist_nonneg)
    (hdir K₁ K₂ L₁ L₂) (fun z hz ↦ ?_)
  rw [dist_comm K₁ L₁, dist_comm K₂ L₂]
  exact hdir L₁ L₂ K₁ K₂ z hz

/-- Minkowski addition is jointly continuous on `ConvexBody V`. -/
instance instContinuousAdd : ContinuousAdd (ConvexBody V) where
  continuous_add := by
    rw [Metric.continuous_iff]
    rintro ⟨K₁, K₂⟩ ε hε
    refine ⟨ε / 2, half_pos hε, ?_⟩
    rintro ⟨L₁, L₂⟩ hL
    rw [Prod.dist_eq, max_lt_iff] at hL
    calc
      dist (L₁ + L₂) (K₁ + K₂) ≤ dist L₁ K₁ + dist L₂ K₂ := dist_add_add_le L₁ L₂ K₁ K₂
      _ < ε / 2 + ε / 2 := add_lt_add hL.1 hL.2
      _ = ε := add_halves ε

private theorem dist_smul_self_le (c d : ℝ) (K : ConvexBody V) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ x ∈ K, ‖x‖ ≤ M) :
    dist (c • K) (d • K) ≤ |c - d| * M := by
  refine hausdorffDist_le_of_mem_dist (mul_nonneg (abs_nonneg _) hM_nonneg) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨d • x, smul_mem_smul_set hx, ?_⟩
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg _)
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨c • x, smul_mem_smul_set hx, ?_⟩
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg _)

/-- Real scalar dilation is jointly continuous on `ℝ × ConvexBody V`. -/
instance instContinuousSMul : ContinuousSMul ℝ (ConvexBody V) where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨c₀, K₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨M, hM_pos, hM⟩ := K₀.isBounded.exists_pos_norm_le
    let δ₁ := ε / (2 * (|c₀| + 1))
    have hδ₁_pos : 0 < δ₁ := div_pos hε (by positivity)
    let δ₂ := min 1 (ε / (2 * M))
    have hδ₂_pos : 0 < δ₂ := lt_min zero_lt_one (div_pos hε (by positivity))
    refine ⟨min δ₂ δ₁, lt_min hδ₂_pos hδ₁_pos, ?_⟩
    rintro ⟨c, K⟩ h
    rw [Prod.dist_eq, max_lt_iff] at h
    have hc_lt : |c - c₀| < δ₂ := by
      simpa [Real.dist_eq] using lt_of_lt_of_le h.1 (min_le_left _ _)
    have hK_lt : dist K K₀ < δ₁ := lt_of_lt_of_le h.2 (min_le_right _ _)
    have hc_le1 : |c - c₀| < 1 := lt_of_lt_of_le hc_lt (min_le_left _ _)
    have hc_le2 : |c - c₀| < ε / (2 * M) := lt_of_lt_of_le hc_lt (min_le_right _ _)
    have hc_abs : |c| ≤ |c₀| + 1 := by
      have := abs_sub_abs_le_abs_sub c c₀
      linarith
    calc
      dist (c • K) (c₀ • K₀)
        ≤ dist (c • K) (c • K₀) + dist (c • K₀) (c₀ • K₀) := dist_triangle _ _ _
      _ = |c| * dist K K₀ + dist (c • K₀) (c₀ • K₀) := by rw [dist_smul]
      _ ≤ (|c₀| + 1) * dist K K₀ + |c - c₀| * M := by
          gcongr
          exact dist_smul_self_le c c₀ K₀ hM_pos.le hM
      _ < (|c₀| + 1) * (ε / (2 * (|c₀| + 1))) + (ε / (2 * M)) * M := by
          refine add_lt_add_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hc_le2 hM_pos)
          exact mul_le_mul_of_nonneg_left hK_lt.le (by positivity)
      _ = ε / 2 + ε / 2 := by
          have h1 : |c₀| + 1 ≠ 0 := by positivity
          have h2 : M ≠ 0 := hM_pos.ne'
          congr 1 <;> field_simp
      _ = ε := add_halves ε

end NormedOperations

end ConvexBody

/-! ### Convex Hull Operator on `NonemptyCompacts V` in Finite Dimensions -/

section FiniteDimConvexHull

variable [TopologicalSpace V] [AddCommGroup V] [IsTopologicalAddGroup V]
  [Module ℝ V] [ContinuousSMul ℝ V] [FiniteDimensional ℝ V]

namespace TopologicalSpace.NonemptyCompacts

/-- The convex hull of a nonempty compact subset `A` of a finite-dimensional real topological
vector space `V` packaged as a `ConvexBody V`. -/
def convexHullBody (A : NonemptyCompacts V) : ConvexBody V :=
  ⟨convexHull ℝ (A : Set V), convex_convexHull ℝ (A : Set V), A.isCompact.convexHull,
    A.nonempty.convexHull⟩

/-- Definitional unfolding of `TopologicalSpace.NonemptyCompacts.convexHullBody`. -/
theorem convexHullBody_def (A : NonemptyCompacts V) :
    A.convexHullBody =
      ⟨convexHull ℝ (A : Set V), convex_convexHull ℝ (A : Set V), A.isCompact.convexHull,
        A.nonempty.convexHull⟩ :=
  rfl

/-- The underlying set of `A.convexHullBody` is `convexHull ℝ (A : Set V)`. -/
@[simp, grind =]
theorem coe_convexHullBody (A : NonemptyCompacts V) :
    (A.convexHullBody : Set V) = convexHull ℝ (A : Set V) := by
  rfl

/-- Membership in `A.convexHullBody` coincides with membership in `convexHull ℝ (A : Set V)`. -/
@[simp, grind =]
theorem mem_convexHullBody {A : NonemptyCompacts V} {x : V} :
    x ∈ A.convexHullBody ↔ x ∈ convexHull ℝ (A : Set V) :=
  Iff.rfl

end TopologicalSpace.NonemptyCompacts

namespace ConvexBody

/-- Taking the convex-hull body of `K.toNonemptyCompacts` recovers the convex body `K`. -/
@[simp, grind =]
theorem toNonemptyCompacts_convexHullBody (K : ConvexBody V) :
    K.toNonemptyCompacts.convexHullBody = K :=
  ConvexBody.ext K.convex.convexHull_eq

end ConvexBody

end FiniteDimConvexHull

namespace TopologicalSpace.NonemptyCompacts

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem infDist_convexHull_le_dist (A B : NonemptyCompacts V)
    {x : V} (hx : x ∈ convexHull ℝ (A : Set V)) :
    infDist x (convexHull ℝ (B : Set V)) ≤ dist A B := by
  have hB_comp : IsCompact (convexHull ℝ (B : Set V)) := B.isCompact.convexHull
  have hB_ne : (convexHull ℝ (B : Set V)).Nonempty := B.nonempty.convexHull
  let S : Set V := {z : V | infDist z (convexHull ℝ (B : Set V)) ≤ dist A B}
  have hS_conv : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    obtain ⟨u', hu', du⟩ := hB_comp.exists_infDist_eq_dist hB_ne u
    obtain ⟨v', hv', dv⟩ := hB_comp.exists_infDist_eq_dist hB_ne v
    have hw' : a • u' + b • v' ∈ convexHull ℝ (B : Set V) :=
      (convex_convexHull ℝ _) hu' hv' ha hb hab
    refine (infDist_le_dist_of_mem hw').trans ?_
    calc
      dist (a • u + b • v) (a • u' + b • v')
        = ‖a • (u - u') + b • (v - v')‖ := by
          rw [dist_eq_norm, add_sub_add_comm, ← smul_sub, ← smul_sub]
      _ ≤ ‖a • (u - u')‖ + ‖b • (v - v')‖ := norm_add_le _ _
      _ = a * infDist u (convexHull ℝ (B : Set V)) +
            b * infDist v (convexHull ℝ (B : Set V)) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
            ← dist_eq_norm, ← dist_eq_norm, ← du, ← dv]
      _ ≤ a * dist A B + b * dist A B := by gcongr; exacts [hu, hv]
      _ = dist A B := by linear_combination dist A B * hab
  have hA_sub : (A : Set V) ⊆ S := by
    intro z hz
    exact (infDist_le_infDist_of_subset (subset_convexHull ℝ (B : Set V)) B.nonempty).trans
      (infDist_le_hausdorffDist_of_mem hz (edist_ne_top A B))
  exact convexHull_min hA_sub hS_conv hx

/-- In a finite-dimensional real normed space `V`, taking the convex hull does not increase the
Hausdorff distance between nonempty compact sets:
`dist A.convexHullBody B.convexHullBody ≤ dist A B`. -/
theorem dist_convexHullBody_le (A B : NonemptyCompacts V) :
    dist A.convexHullBody B.convexHullBody ≤ dist A B := by
  refine hausdorffDist_le_of_infDist dist_nonneg
    (fun x hx ↦ infDist_convexHull_le_dist A B hx)
    (fun y hy ↦ by
      rw [dist_comm]
      exact infDist_convexHull_le_dist B A hy)

/-- In a finite-dimensional real normed space `V`, the convex-hull map
`TopologicalSpace.NonemptyCompacts.convexHullBody : NonemptyCompacts V → ConvexBody V` is
`1`-Lipschitz. -/
theorem lipschitzWith_one_convexHullBody :
    LipschitzWith 1 (convexHullBody (V := V)) :=
  LipschitzWith.of_dist_le_mul fun A B ↦ by
    simpa only [NNReal.coe_one, one_mul] using A.dist_convexHullBody_le B

end TopologicalSpace.NonemptyCompacts

/-! ### The Blaschke Selection Theorem -/

namespace ConvexBody

section CompactEnvelope

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Blaschke Selection Theorem (compact-envelope form)**: for every compact subset `C` of a real
normed space `V`, the set `{K : ConvexBody V | (K : Set V) ⊆ C}` of convex bodies contained in `C`
is compact in `ConvexBody V`. -/
theorem isCompact_setOf_subset {C : Set V} (hC : IsCompact C) :
    IsCompact {K : ConvexBody V | (K : Set V) ⊆ C} :=
  isClosedEmbedding_toNonemptyCompacts.isCompact_preimage
    (NonemptyCompacts.isCompact_subsets_of_isCompact hC)

end CompactEnvelope

section FiniteDimensional

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Blaschke Selection Theorem (closed-bounded-envelope form)**: in a finite-dimensional real
normed space `V`, for every closed bounded subset `B ⊆ V`, the set
`{K : ConvexBody V | (K : Set V) ⊆ B}` is compact in `ConvexBody V`. -/
theorem isCompact_setOf_subset_of_isClosed_of_isBounded {B : Set V}
    (hB_cl : IsClosed B) (hB_bdd : Bornology.IsBounded B) :
    IsCompact {K : ConvexBody V | (K : Set V) ⊆ B} :=
  isCompact_setOf_subset (Metric.isCompact_of_isClosed_isBounded hB_cl hB_bdd)

/-- Every closed Hausdorff metric ball `Metric.closedBall K₀ r` in `ConvexBody V` is compact when
`V` is finite-dimensional. -/
theorem isCompact_metricClosedBall (K₀ : ConvexBody V) (r : ℝ) :
    IsCompact (Metric.closedBall K₀ r) := by
  by_cases hr : r < 0
  · rw [Metric.closedBall_eq_empty.mpr hr]
    exact isCompact_empty
  · push Not at hr
    obtain ⟨M, hM_pos, hM⟩ := K₀.isBounded.exists_pos_norm_le
    refine (isCompact_setOf_subset_of_isClosed_of_isBounded
      (isClosed_closedBall (x := (0 : V)) (ε := M + r)) isBounded_closedBall).of_isClosed_subset
      isClosed_closedBall ?_
    intro K hK x hx
    rw [mem_closedBall] at hK
    obtain ⟨y, hy, hxy⟩ := K₀.isCompact.exists_infDist_eq_dist K₀.nonempty x
    have hxy_le : dist x y ≤ r := by
      rw [← hxy]
      exact (infDist_le_hausdorffDist_of_mem hx hausdorffEDist_ne_top).trans hK
    rw [mem_closedBall_zero_iff]
    calc
      ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      _ = dist x y + ‖y‖ := by rw [dist_eq_norm]
      _ ≤ r + M := add_le_add hxy_le (hM y hy)
      _ = M + r := add_comm r M

/-- When `V` is a finite-dimensional real normed space, `ConvexBody V` is a proper metric space. -/
instance instProperSpace : ProperSpace (ConvexBody V) where
  isCompact_closedBall := isCompact_metricClosedBall

/-- **Blaschke Selection Theorem**: every uniformly norm-bounded sequence `K : ℕ → ConvexBody V` in
a finite-dimensional real normed space `V` admits a subsequence converging in the Hausdorff metric
to a convex body `L : ConvexBody V`. -/
theorem blaschke_selection {K : ℕ → ConvexBody V} {R : ℝ} (hR : 0 ≤ R)
    (hbdd : ∀ (n : ℕ) (x : V), x ∈ K n → ‖x‖ ≤ R) :
    ∃ (L : ConvexBody V) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (K ∘ φ) atTop (nhds L) := by
  have hK_mem : ∀ n, K n ∈ {A : ConvexBody V | (A : Set V) ⊆ Metric.closedBall (0 : V) |R|} := by
    intro n x hx
    rw [mem_closedBall_zero_iff, abs_of_nonneg hR]
    exact hbdd n x hx
  obtain ⟨L, _, φ, hφ, hlim⟩ :=
    (isCompact_setOf_subset_of_isClosed_of_isBounded isClosed_closedBall
      isBounded_closedBall).tendsto_subseq hK_mem
  exact ⟨L, φ, hφ, hlim⟩

/-- Existential-bound convenience form of `ConvexBody.blaschke_selection` matching the statement
that `∃ R ≥ 0, ∀ n x, x ∈ K n → ‖x‖ ≤ R`. -/
theorem blaschke_selection_of_exists_norm_le {K : ℕ → ConvexBody V}
    (hbdd : ∃ R ≥ 0, ∀ (n : ℕ) (x : V), x ∈ K n → ‖x‖ ≤ R) :
    ∃ (L : ConvexBody V) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (K ∘ φ) atTop (nhds L) := by
  rcases hbdd with ⟨R, hR, hR_bdd⟩
  exact blaschke_selection hR hR_bdd

end FiniteDimensional

end ConvexBody

end
