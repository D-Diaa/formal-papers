/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Constructions.SubspaceCollapse
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Pointed Metric Collapse of a Closed Subspace

This module develops the pointed quotient metric on the subspace collapse `MetricCollapse A` of a
metric or pseudometric space `X` along a subset `A ⊆ X`, extending
`PaperLib.Topology.Constructions.SubspaceCollapse`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Diamond-free carrier (`MetricCollapse A`)**: a single-field structure wrapping
   `SubspaceCollapse A` so that `MetricCollapse A` receives its own `PseudoMetricSpace` and
   `MetricSpace` instances whose induced topology `PseudoMetricSpace.toTopologicalSpace` is
   completely free of `TopologicalSpace` instance diamonds against
   `SubspaceCollapse.instTopologicalSpace`. For nonempty `A`, `MetricCollapse.basepoint A hA`
   provides the distinguished collapsed point `[A]`.
2. **Quotient pseudometric and metric (`rawCollapseDist`, `instPseudoMetricSpace`,
   `instMetricSpace`)**: for any pseudometric space `X` and subset `A ⊆ X`, the shortcut distance
   `rawCollapseDist A x y = min (dist x y) (Metric.infDist x A + Metric.infDist y A)` descends to a
   pseudometric on `MetricCollapse A` making `MetricCollapse.mk A` a `1`-Lipschitz quotient
   projection (`lipschitzWith_mk`, `continuous_mk`), with `dist (mk A x) (basepoint A hA) =
   Metric.infDist x A` (`dist_mk_basepoint`). Every `K`-Lipschitz map constant on nonempty `A`
   descends to a `K`-Lipschitz map out of `MetricCollapse A` (`lipschitzWith_lift`), and every
   `K`-Lipschitz map of pairs `(X, A) → (Y, B)` induces a `K`-Lipschitz map
   `MetricCollapse.map A B f hf` (`lipschitzWith_map`). Whenever `X` is a `MetricSpace` and `A` is
   both closed (`[Fact (IsClosed A)]`) and nonempty (`[Fact A.Nonempty]`), `MetricCollapse A` is a
   genuine `MetricSpace` (`instMetricSpace`).
3. **Topological comparison, compactness, and polish properties**: the canonical map
   `ofSubspaceCollapse A : SubspaceCollapse A → MetricCollapse A` is a continuous bijection
   (`continuous_ofSubspaceCollapse`, `equivSubspaceCollapse`), upgrading to a homeomorphism
   `homeomorphSubspaceCollapse : MetricCollapse A ≃ₜ SubspaceCollapse A` when `X` is compact
   (`homeomorphSubspaceCollapse`). Compactness (`instCompactSpace`), separability
   (`instSeparableSpace`), second countability (`instSecondCountableTopology`,
   `instSecondCountableTopology_of_separable`), and completeness (`instCompleteSpace`) transfer to
   `MetricCollapse A`.
4. **Concrete witnesses on `ℝ`**: nontriviality and exact distance computations on compact
   `Set.Icc (0 : ℝ) 1` and unbounded closed `Set.Ici (0 : ℝ)` (exhibiting both direct and
   basepoint-shortcut geodesics), together with a sharpness counterexample showing that non-closed
   `Set.Ioo (0 : ℝ) 1` yields `rawCollapseDist A 0 (1 / 2) = 0` despite
   `mk A 0 ≠ mk A (1 / 2)`.

## Main definitions

- `MetricCollapse`: diamond-free single-field wrapper over `SubspaceCollapse A`.
- `MetricCollapse.mk`, `MetricCollapse.basepoint`, `MetricCollapse.lift`, `MetricCollapse.map`:
  quotient projection, collapsed basepoint for nonempty `A`, universal set-theoretic descent, and
  functorial pushforward on pairs.
- `MetricCollapse.rawCollapseDist`, `MetricCollapse.collapseDist`,
  `MetricCollapse.instPseudoMetricSpace`, `MetricCollapse.instMetricSpace`: shortcut distance,
  quotient distance, pseudometric structure, and metric space criterion for closed nonempty `A`.
- `MetricCollapse.ofSubspaceCollapse`, `MetricCollapse.equivSubspaceCollapse`,
  `MetricCollapse.homeomorphSubspaceCollapse`: canonical quotient-to-metric bijection and compact
  homeomorphism.

## Main results

- `MetricCollapse.mk_surjective`, `MetricCollapse.ind`, `MetricCollapse.mk_eq_mk_iff`,
  `MetricCollapse.mk_eq_basepoint_iff`, `MetricCollapse.lift_unique`: quotient characterization and
  uniqueness of universal descent.
- `MetricCollapse.dist_mk`, `MetricCollapse.dist_mk_basepoint`, `MetricCollapse.dist_mk_le`,
  `MetricCollapse.dist_mk_le_infDist_add`, `MetricCollapse.lipschitzWith_mk`,
  `MetricCollapse.continuous_mk`, `MetricCollapse.lipschitzWith_lift`,
  `MetricCollapse.continuous_lift`, `MetricCollapse.lipschitzWith_map`,
  `MetricCollapse.continuous_map`, `MetricCollapse.isometry_mk_singleton`,
  `MetricCollapse.dist_mk_eq_dist_of_mem_closedBall`,
  `MetricCollapse.dist_mk_eq_dist_of_mem_ball`: distance formulas, universal Lipschitz descent,
  local and singleton isometries.
- `MetricCollapse.continuous_ofSubspaceCollapse`, `MetricCollapse.instCompactSpace`,
  `MetricCollapse.continuous_lift_of_compactSpace`, `MetricCollapse.instSecondCountableTopology`,
  `MetricCollapse.instCompleteSpace`, `MetricCollapse.instSeparableSpace`,
  `MetricCollapse.instSecondCountableTopology_of_separable`: continuous quotient comparison and
  compactness, completeness, and separability inheritance.
- `MetricCollapse.instNontrivialIccZeroOne`, `MetricCollapse.dist_mk_two_basepoint_Icc_zero_one`,
  `MetricCollapse.dist_mk_two_mk_three_Icc_zero_one`, `MetricCollapse.instNontrivialIciZero`,
  `MetricCollapse.dist_mk_neg_two_mk_neg_five_Ici_zero`,
  `MetricCollapse.dist_mk_neg_two_mk_ten_Ici_zero`,
  `MetricCollapse.rawCollapseDist_Ioo_zero_one_zero_half`,
  `MetricCollapse.mk_zero_ne_mk_half_Ioo_zero_one`,
  `MetricCollapse.not_exists_metricSpace_Ioo_zero_one`: concrete real-line positive and sharpness
  witnesses.

## References

- D. Burago, Yu. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics **33**, American Mathematical Society, Providence, RI, 2001, `doi:10.1090/gsm/033`.
- R. Engelking, *General Topology*, Sigma Series in Pure Mathematics **6**, Heldermann Verlag,
  Berlin, 1989, `ISBN 3-88538-006-4`.

## Tags

metric collapse, quotient metric, pointed metric space, Lipschitz map, compact space
-/

public section

open Function Set
open PaperLib (SubspaceCollapse)

/-- Pointed metric collapse `X / A` of a space `X` along a subset `A ⊆ X`, wrapped as a
single-field structure over `SubspaceCollapse A` so that its metric topology
`PseudoMetricSpace.toTopologicalSpace` has zero instance diamonds with the quotient topology
`SubspaceCollapse.instTopologicalSpace`. -/
@[ext]
structure MetricCollapse {X : Type*} (A : Set X) where
  ofQuotient ::
  /-- Underlying element of the unpointed subspace collapse `SubspaceCollapse A`. -/
  toSubspaceCollapse : SubspaceCollapse A

namespace MetricCollapse

/-! ### Carrier, basepoint, and universal set-theoretic descent -/

section Basic

variable {X Y : Type*}

/-- Canonical quotient projection `X → MetricCollapse A` sending `x` to its equivalence class. -/
@[expose] def mk (A : Set X) (x : X) : MetricCollapse A :=
  ⟨SubspaceCollapse.mk A x⟩

/-- Definitional expansion of `MetricCollapse.mk`. -/
lemma mk_def (A : Set X) (x : X) :
    mk A x = ⟨SubspaceCollapse.mk A x⟩ :=
  rfl

/-- Projecting `MetricCollapse.mk A x` back to `SubspaceCollapse A` yields
`SubspaceCollapse.mk A x`. -/
@[simp]
lemma toSubspaceCollapse_mk (A : Set X) (x : X) :
    (mk A x).toSubspaceCollapse = SubspaceCollapse.mk A x :=
  rfl

/-- The canonical projection `MetricCollapse.mk A` is surjective. -/
theorem mk_surjective (A : Set X) : Surjective (mk A) := by
  rintro ⟨q⟩
  obtain ⟨x, rfl⟩ := SubspaceCollapse.mk_surjective A q
  exact ⟨x, rfl⟩

/-- Quotient induction principle for `MetricCollapse A`. -/
lemma ind {A : Set X} {motive : MetricCollapse A → Prop}
    (h : ∀ x, motive (mk A x)) (p : MetricCollapse A) : motive p := by
  rcases p with ⟨q⟩
  induction q using SubspaceCollapse.ind with
  | h x => exact h x

/-- Two points of `X` have equal images in `MetricCollapse A` if and only if they are equal or both
belong to `A`. -/
@[simp, grind =]
lemma mk_eq_mk_iff {A : Set X} {x y : X} :
    mk A x = mk A y ↔ x = y ∨ x ∈ A ∧ y ∈ A := by
  rw [MetricCollapse.ext_iff, toSubspaceCollapse_mk, toSubspaceCollapse_mk,
    SubspaceCollapse.mk_eq_mk_iff]

/-- Any two elements of `A` have the same image under `MetricCollapse.mk A`. -/
lemma mk_eq_mk_of_mem {A : Set X} {x y : X} (hx : x ∈ A) (hy : y ∈ A) :
    mk A x = mk A y :=
  mk_eq_mk_iff.mpr (.inr ⟨hx, hy⟩)

/-- Distinguished collapsed basepoint `[A] : MetricCollapse A` for a nonempty subset `A ⊆ X`. -/
@[expose] noncomputable def basepoint (A : Set X) (hA : A.Nonempty) : MetricCollapse A :=
  mk A hA.some

/-- Definitional expansion of `MetricCollapse.basepoint`. -/
lemma basepoint_def (A : Set X) (hA : A.Nonempty) :
    basepoint A hA = mk A hA.some :=
  rfl

/-- For any `a ∈ A`, the collapsed basepoint `MetricCollapse.basepoint A hA` equals `mk A a`. -/
lemma basepoint_eq_mk_of_mem (A : Set X) (hA : A.Nonempty) {a : X} (ha : a ∈ A) :
    basepoint A hA = mk A a :=
  mk_eq_mk_of_mem hA.some_mem ha

/-- A point `mk A x` equals the collapsed basepoint `basepoint A hA` if and only if `x ∈ A`. -/
@[simp, grind =]
lemma mk_eq_basepoint_iff {A : Set X} (hA : A.Nonempty) (x : X) :
    mk A x = basepoint A hA ↔ x ∈ A := by
  rw [basepoint_def, mk_eq_mk_iff]
  exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ hA.some_mem) And.left,
    fun hx ↦ .inr ⟨hx, hA.some_mem⟩⟩

/-- Symmetric form of `mk_eq_basepoint_iff`: `basepoint A hA = mk A x` if and only if `x ∈ A`. -/
@[simp, grind =]
lemma basepoint_eq_mk_iff {A : Set X} (hA : A.Nonempty) (x : X) :
    basepoint A hA = mk A x ↔ x ∈ A := by
  rw [eq_comm, mk_eq_basepoint_iff]

/-- Universal set-theoretic descent out of `MetricCollapse A`: any function `f : X → Y` constant on
`A` descends to `MetricCollapse A → Y`. -/
@[expose] def lift (A : Set X) (f : X → Y) (hf : ∀ x ∈ A, ∀ y ∈ A, f x = f y) :
    MetricCollapse A → Y :=
  fun p ↦ SubspaceCollapse.lift A f hf p.toSubspaceCollapse

/-- Definitional expansion of `MetricCollapse.lift`. -/
lemma lift_def (A : Set X) (f : X → Y) (hf : ∀ x ∈ A, ∀ y ∈ A, f x = f y) :
    lift A f hf = fun p ↦ SubspaceCollapse.lift A f hf p.toSubspaceCollapse :=
  rfl

/-- Evaluating `MetricCollapse.lift` on `MetricCollapse.mk A x` recovers `f x`. -/
@[simp, grind =]
lemma lift_mk (A : Set X) (f : X → Y) (hf : ∀ x ∈ A, ∀ y ∈ A, f x = f y) (x : X) :
    lift A f hf (mk A x) = f x :=
  rfl

/-- Evaluating `MetricCollapse.lift` at the collapsed basepoint `basepoint A hA` recovers
`f hA.some`. -/
lemma lift_basepoint {A : Set X} (hA : A.Nonempty) (f : X → Y)
    (hf : ∀ x ∈ A, ∀ y ∈ A, f x = f y) :
    lift A f hf (basepoint A hA) = f hA.some :=
  rfl

/-- Evaluating `MetricCollapse.lift` at `basepoint A hA` equals `f a` for any `a ∈ A`. -/
lemma lift_basepoint_eq {A : Set X} (hA : A.Nonempty) (f : X → Y)
    (hf : ∀ x ∈ A, ∀ y ∈ A, f x = f y) {a : X} (ha : a ∈ A) :
    lift A f hf (basepoint A hA) = f a :=
  hf hA.some hA.some_mem a ha

/-- Uniqueness in the universal property of `MetricCollapse A`: any map `g : MetricCollapse A → Y`
satisfying `g (mk A x) = f x` for all `x` equals `lift A f hf`. -/
theorem lift_unique {A : Set X} {f : X → Y} (hf : ∀ x ∈ A, ∀ y ∈ A, f x = f y)
    {g : MetricCollapse A → Y} (hg : ∀ x, g (mk A x) = f x) :
    g = lift A f hf := by
  ext p
  induction p using ind with
  | h x => exact hg x

/-- Functorial pushforward `MetricCollapse A → MetricCollapse B` induced by `f : X → Y` satisfying
`Set.MapsTo f A B`. -/
@[expose] def map (A : Set X) (B : Set Y) (f : X → Y) (hf : MapsTo f A B) :
    MetricCollapse A → MetricCollapse B :=
  lift A (mk B ∘ f) fun _ hx _ hy ↦ mk_eq_mk_of_mem (hf hx) (hf hy)

/-- Definitional expansion of `MetricCollapse.map`. -/
lemma map_def (A : Set X) (B : Set Y) (f : X → Y) (hf : MapsTo f A B) :
    map A B f hf = lift A (mk B ∘ f) fun _ hx _ hy ↦ mk_eq_mk_of_mem (hf hx) (hf hy) :=
  rfl

/-- Evaluating `MetricCollapse.map` on `MetricCollapse.mk A x` yields `mk B (f x)`. -/
@[simp, grind =]
lemma map_mk (A : Set X) (B : Set Y) (f : X → Y) (hf : MapsTo f A B) (x : X) :
    map A B f hf (mk A x) = mk B (f x) :=
  rfl

/-- Evaluating `MetricCollapse.map` at `basepoint A hA` yields `basepoint B hB` for any
`hB : B.Nonempty`. -/
lemma map_basepoint_eq {A : Set X} {B : Set Y} (hA : A.Nonempty) (hB : B.Nonempty) (f : X → Y)
    (hf : MapsTo f A B) :
    map A B f hf (basepoint A hA) = basepoint B hB :=
  mk_eq_mk_of_mem (hf hA.some_mem) hB.some_mem

/-- Evaluating `MetricCollapse.map` at the collapsed basepoint `basepoint A hA` yields
`basepoint B ⟨f hA.some, hf hA.some_mem⟩`. -/
lemma map_basepoint {A : Set X} {B : Set Y} (hA : A.Nonempty) (f : X → Y)
    (hf : MapsTo f A B) :
    map A B f hf (basepoint A hA) = basepoint B ⟨f hA.some, hf hA.some_mem⟩ :=
  map_basepoint_eq hA ⟨f hA.some, hf hA.some_mem⟩ f hf

/-- The metric collapse of a subsingleton type is a subsingleton. -/
instance instSubsingleton (A : Set X) [Subsingleton X] : Subsingleton (MetricCollapse A) :=
  ⟨fun p q ↦ by
    induction p using ind with
    | h x =>
      induction q using ind with
      | h y => rw [Subsingleton.elim x y]⟩

/-- The metric collapse of a nonempty type is nonempty. -/
instance instNonempty (A : Set X) [Nonempty X] : Nonempty (MetricCollapse A) :=
  Nonempty.map (mk A) inferInstance

/-- Canonical `Inhabited` instance on `MetricCollapse A` inherited from `Inhabited X`. -/
instance instInhabited (A : Set X) [Inhabited X] : Inhabited (MetricCollapse A) :=
  ⟨mk A default⟩

end Basic

/-! ### Quotient pseudometric and metric space structure -/

section PseudoMetric

variable {X Y : Type*} [PseudoMetricSpace X]

/-- Raw pointed collapse distance between `x, y : X` relative to `A : Set X`, given by
`min (dist x y) (Metric.infDist x A + Metric.infDist y A)`, allowing paths to shortcut through the
collapsed locus `A`. Note that this shortcut formula is intended for nonempty `A`, since
`Metric.infDist x ∅ = 0` in Mathlib. -/
@[expose] noncomputable def rawCollapseDist (A : Set X) (x y : X) : ℝ :=
  min (dist x y) (Metric.infDist x A + Metric.infDist y A)

/-- Definitional expansion of `MetricCollapse.rawCollapseDist`. -/
lemma rawCollapseDist_def (A : Set X) (x y : X) :
    rawCollapseDist A x y = min (dist x y) (Metric.infDist x A + Metric.infDist y A) :=
  rfl

private lemma rawCollapseDist_self (A : Set X) (x : X) :
    rawCollapseDist A x x = 0 := by
  rw [rawCollapseDist_def, dist_self]
  exact min_eq_left (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)

private lemma rawCollapseDist_comm (A : Set X) (x y : X) :
    rawCollapseDist A x y = rawCollapseDist A y x := by
  simp only [rawCollapseDist_def, dist_comm, add_comm]

private lemma rawCollapseDist_eq_infDist_right {A : Set X} {x : X} (hx : x ∈ A) (y : X) :
    rawCollapseDist A x y = Metric.infDist y A := by
  rw [rawCollapseDist_def, Metric.infDist_zero_of_mem hx, zero_add]
  exact min_eq_right (by rw [dist_comm]; exact Metric.infDist_le_dist_of_mem hx)

private lemma rawCollapseDist_eq_infDist_left (x : X) {A : Set X} {y : X} (hy : y ∈ A) :
    rawCollapseDist A x y = Metric.infDist x A := by
  rw [rawCollapseDist_comm, rawCollapseDist_eq_infDist_right hy]

private lemma rawCollapseDist_triangle (A : Set X) (x y z : X) :
    rawCollapseDist A x z ≤ rawCollapseDist A x y + rawCollapseDist A y z := by
  simp only [rawCollapseDist_def]
  rcases le_total (dist x y) (Metric.infDist x A + Metric.infDist y A) with hxy | hxy <;>
    rcases le_total (dist y z) (Metric.infDist y A + Metric.infDist z A) with hyz | hyz
  · rw [min_eq_left hxy, min_eq_left hyz]
    exact (min_le_left _ _).trans (dist_triangle x y z)
  · rw [min_eq_left hxy, min_eq_right hyz]
    refine (min_le_right _ _).trans ?_
    have htri : Metric.infDist x A ≤ Metric.infDist y A + dist x y :=
      Metric.infDist_le_infDist_add_dist
    linarith
  · rw [min_eq_right hxy, min_eq_left hyz]
    refine (min_le_right _ _).trans ?_
    have htri : Metric.infDist z A ≤ Metric.infDist y A + dist z y :=
      Metric.infDist_le_infDist_add_dist
    rw [dist_comm z y] at htri
    linarith
  · rw [min_eq_right hxy, min_eq_right hyz]
    refine (min_le_right _ _).trans ?_
    have hy : 0 ≤ Metric.infDist y A := Metric.infDist_nonneg
    linarith

/-- Quotient distance function on `MetricCollapse A` descended from
`MetricCollapse.rawCollapseDist A`. -/
@[expose] noncomputable def collapseDist (A : Set X) (p q : MetricCollapse A) : ℝ :=
  lift A
    (fun x ↦ lift A (rawCollapseDist A x)
      (fun y₁ hy₁ y₂ hy₂ ↦ by
        rw [rawCollapseDist_eq_infDist_left x hy₁, rawCollapseDist_eq_infDist_left x hy₂]) q)
    (fun x₁ hx₁ x₂ hx₂ ↦ by
      induction q using ind with
      | h y =>
        simp only [lift_mk]
        rw [rawCollapseDist_eq_infDist_right hx₁, rawCollapseDist_eq_infDist_right hx₂])
    p

/-- Definitional expansion of `MetricCollapse.collapseDist`. -/
lemma collapseDist_def (A : Set X) (p q : MetricCollapse A) :
    collapseDist A p q =
      lift A
        (fun x ↦ lift A (rawCollapseDist A x)
          (fun y₁ hy₁ y₂ hy₂ ↦ by
            rw [rawCollapseDist_eq_infDist_left x hy₁, rawCollapseDist_eq_infDist_left x hy₂]) q)
        (fun x₁ hx₁ x₂ hx₂ ↦ by
          induction q using ind with
          | h y =>
            simp only [lift_mk]
            rw [rawCollapseDist_eq_infDist_right hx₁, rawCollapseDist_eq_infDist_right hx₂])
        p :=
  rfl

/-- Evaluating `MetricCollapse.collapseDist` on `mk A x` and `mk A y` recovers
`rawCollapseDist A x y`. -/
@[simp, grind =]
lemma collapseDist_mk (A : Set X) (x y : X) :
    collapseDist A (mk A x) (mk A y) = rawCollapseDist A x y :=
  rfl

/-- Quotient pseudometric space structure on `MetricCollapse A` for any pseudometric space `X` and
subset `A ⊆ X`. -/
noncomputable instance instPseudoMetricSpace (A : Set X) :
    PseudoMetricSpace (MetricCollapse A) where
  dist := collapseDist A
  dist_self p := by
    induction p using ind with
    | h x => exact rawCollapseDist_self A x
  dist_comm p q := by
    induction p using ind with
    | h x =>
      induction q using ind with
      | h y => exact rawCollapseDist_comm A x y
  dist_triangle p q r := by
    induction p using ind with
    | h x =>
      induction q using ind with
      | h y =>
        induction r using ind with
        | h z => exact rawCollapseDist_triangle A x y z

/-- Definitional expansion of `dist` on `MetricCollapse A`. -/
lemma dist_def (A : Set X) (p q : MetricCollapse A) :
    dist p q = collapseDist A p q :=
  rfl

/-- Explicit formula for the quotient distance between `mk A x` and `mk A y`:
`min (dist x y) (Metric.infDist x A + Metric.infDist y A)`. -/
@[simp, grind =]
lemma dist_mk (A : Set X) (x y : X) :
    dist (mk A x) (mk A y) = min (dist x y) (Metric.infDist x A + Metric.infDist y A) :=
  rfl

/-- The distance from `mk A x` to the collapsed basepoint `basepoint A hA` equals
`Metric.infDist x A`. -/
@[simp, grind =]
lemma dist_mk_basepoint {A : Set X} (hA : A.Nonempty) (x : X) :
    dist (mk A x) (basepoint A hA) = Metric.infDist x A := by
  rw [basepoint_def, dist_mk]
  exact rawCollapseDist_eq_infDist_left x hA.some_mem

/-- The distance from the collapsed basepoint `basepoint A hA` to `mk A x` equals
`Metric.infDist x A`. -/
@[simp, grind =]
lemma dist_basepoint_mk {A : Set X} (hA : A.Nonempty) (x : X) :
    dist (basepoint A hA) (mk A x) = Metric.infDist x A := by
  rw [dist_comm, dist_mk_basepoint]

/-- The collapse projection `MetricCollapse.mk A` is distance-nonincreasing. -/
theorem dist_mk_le (A : Set X) (x y : X) :
    dist (mk A x) (mk A y) ≤ dist x y := by
  rw [dist_mk]
  exact min_le_left _ _

/-- The collapse distance between `mk A x` and `mk A y` is at most the triangle shortcut through
`A`, namely `Metric.infDist x A + Metric.infDist y A`. -/
theorem dist_mk_le_infDist_add (A : Set X) (x y : X) :
    dist (mk A x) (mk A y) ≤ Metric.infDist x A + Metric.infDist y A := by
  rw [dist_mk]
  exact min_le_right _ _

/-- The canonical projection `MetricCollapse.mk A : X → MetricCollapse A` is `1`-Lipschitz. -/
theorem lipschitzWith_mk (A : Set X) : LipschitzWith 1 (mk A) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul] using dist_mk_le A x y

/-- The canonical projection `MetricCollapse.mk A : X → MetricCollapse A` is continuous. -/
@[continuity, fun_prop]
theorem continuous_mk (A : Set X) : Continuous (mk A) :=
  (lipschitzWith_mk A).continuous

/-- Universal Lipschitz descent out of `MetricCollapse A`: any `K`-Lipschitz map `f : X → Y`
constant on a nonempty subset `A` descends to a `K`-Lipschitz map `lift A f hconst`. -/
theorem lipschitzWith_lift [PseudoMetricSpace Y] {A : Set X} (hA : A.Nonempty)
    {K : NNReal} {f : X → Y} (hf : LipschitzWith K f)
    (hconst : ∀ x ∈ A, ∀ y ∈ A, f x = f y) :
    LipschitzWith K (lift A f hconst) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  induction p using ind with
  | h x =>
    induction q using ind with
    | h y =>
      simp only [lift_mk, dist_mk]
      rcases le_total (dist x y) (Metric.infDist x A + Metric.infDist y A) with hxy | hxy
      · -- Step 1: direct distance realizes the minimum.
        rw [min_eq_left hxy]
        exact hf.dist_le_mul x y
      · -- Step 2: shortcut through `A` realizes the minimum; approximate infima via `a, b ∈ A`.
        rw [min_eq_right hxy]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have ⟨a₀, ha₀⟩ := hA
        have hK1 : (0 : ℝ) < (K : ℝ) + 1 := add_pos_of_nonneg_of_pos K.coe_nonneg one_pos
        set δ : ℝ := ε / (2 * ((K : ℝ) + 1)) with hδ_def
        have hδ : 0 < δ := div_pos hε (mul_pos two_pos hK1)
        obtain ⟨a, ha, hxa⟩ :=
          (Metric.infDist_lt_iff (x := x) hA).mp (lt_add_of_pos_right _ hδ)
        obtain ⟨b, hb, hyb⟩ :=
          (Metric.infDist_lt_iff (x := y) hA).mp (lt_add_of_pos_right _ hδ)
        have hfa : f a = f a₀ := hconst a ha a₀ ha₀
        have hfb : f b = f a₀ := hconst b hb a₀ ha₀
        have hdist_xy : dist (f x) (f y) ≤ dist (f x) (f a) + dist (f b) (f y) := by
          rw [hfa, hfb]
          exact dist_triangle (f x) (f a₀) (f y)
        have hKx : dist (f x) (f a) ≤ (K : ℝ) * (Metric.infDist x A + δ) :=
          (hf.dist_le_mul x a).trans
            (mul_le_mul_of_nonneg_left hxa.le K.coe_nonneg)
        have hKy : dist (f b) (f y) ≤ (K : ℝ) * (Metric.infDist y A + δ) := by
          rw [dist_comm y b] at hyb
          exact (hf.dist_le_mul b y).trans
            (mul_le_mul_of_nonneg_left hyb.le K.coe_nonneg)
        have h2Kδ : 2 * (K : ℝ) * δ ≤ ε := by
          rw [hδ_def]
          have hdiv : 2 * (K : ℝ) / (2 * ((K : ℝ) + 1)) ≤ 1 :=
            (div_le_one (mul_pos two_pos hK1)).mpr (by linarith [K.coe_nonneg])
          calc
            2 * (K : ℝ) * (ε / (2 * ((K : ℝ) + 1)))
              = ε * (2 * (K : ℝ) / (2 * ((K : ℝ) + 1))) := by ring
            _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hdiv hε.le
            _ = ε := mul_one ε
        linarith

/-- Any `K`-Lipschitz map `f : X → Y` constant on a nonempty subset `A` descends to a continuous
map `MetricCollapse.lift A f hconst : MetricCollapse A → Y`. -/
theorem continuous_lift [PseudoMetricSpace Y] {A : Set X} (hA : A.Nonempty)
    {K : NNReal} {f : X → Y} (hf : LipschitzWith K f)
    (hconst : ∀ x ∈ A, ∀ y ∈ A, f x = f y) :
    Continuous (lift A f hconst) :=
  (lipschitzWith_lift hA hf hconst).continuous

/-- Functorial Lipschitz preservation: if `f : X → Y` is `K`-Lipschitz and maps nonempty `A` into
`B`, then `MetricCollapse.map A B f hf` is `K`-Lipschitz. -/
theorem lipschitzWith_map [PseudoMetricSpace Y] {A : Set X} {B : Set Y} (hA : A.Nonempty)
    {K : NNReal} {f : X → Y} (hLip : LipschitzWith K f) (hf : MapsTo f A B) :
    LipschitzWith K (map A B f hf) := by
  rw [map_def]
  simpa only [one_mul] using
    lipschitzWith_lift hA ((lipschitzWith_mk B).comp hLip) fun _ hx _ hy ↦
      mk_eq_mk_of_mem (hf hx) (hf hy)

/-- Functorial continuity for Lipschitz maps of pairs: if `f : X → Y` is `K`-Lipschitz and maps
nonempty `A` into `B`, then `MetricCollapse.map A B f hf` is continuous. -/
theorem continuous_map [PseudoMetricSpace Y] {A : Set X} {B : Set Y} (hA : A.Nonempty)
    {K : NNReal} {f : X → Y} (hLip : LipschitzWith K f) (hf : MapsTo f A B) :
    Continuous (map A B f hf) :=
  (lipschitzWith_map hA hLip hf).continuous

/-- Collapsing a singleton `{a₀} ⊆ X` yields an isometric projection
`mk ({a₀} : Set X) : X → MetricCollapse ({a₀} : Set X)`. -/
theorem isometry_mk_singleton (a₀ : X) : Isometry (mk ({a₀} : Set X)) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_mk, Metric.infDist_singleton, Metric.infDist_singleton]
  exact min_eq_left (by rw [dist_comm y a₀]; exact dist_triangle x a₀ y)

/-- Local isometry on the complement of `A`: on any open ball
`Metric.ball x (Metric.infDist x A / 3)`, the collapse projection `mk A` preserves exact
distances. -/
theorem dist_mk_eq_dist_of_mem_ball {A : Set X} {x y z : X}
    (hy : y ∈ Metric.ball x (Metric.infDist x A / 3))
    (hz : z ∈ Metric.ball x (Metric.infDist x A / 3)) :
    dist (mk A y) (mk A z) = dist y z := by
  rw [dist_mk]
  refine min_eq_left ?_
  rw [Metric.mem_ball] at hy hz
  have h0 : 0 ≤ dist y x := dist_nonneg
  have h1 : Metric.infDist x A ≤ Metric.infDist y A + dist x y :=
    Metric.infDist_le_infDist_add_dist
  have h2 : Metric.infDist x A ≤ Metric.infDist z A + dist x z :=
    Metric.infDist_le_infDist_add_dist
  have h3 : dist y z ≤ dist y x + dist x z := dist_triangle y x z
  rw [dist_comm x y] at h1
  rw [dist_comm x z] at h2 h3
  linarith

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X]

/-- When `X` is a `MetricSpace` and `A ⊆ X` is closed (`[Fact (IsClosed A)]`) and nonempty
(`[Fact A.Nonempty]`), `MetricCollapse A` is a genuine `MetricSpace`. -/
noncomputable instance instMetricSpace (A : Set X) [Fact (IsClosed A)] [Fact A.Nonempty] :
    MetricSpace (MetricCollapse A) where
  __ := instPseudoMetricSpace A
  eq_of_dist_eq_zero {p q} h := by
    induction p using ind with
    | h x =>
      induction q using ind with
      | h y =>
        rw [dist_mk, min_eq_iff] at h
        rcases h with ⟨hd, _⟩ | ⟨hi, _⟩
        · exact mk_eq_mk_iff.mpr (.inl (eq_of_dist_eq_zero hd))
        · have hx0 : Metric.infDist x A = 0 :=
            le_antisymm (by linarith [Metric.infDist_nonneg (x := y) (s := A)])
              Metric.infDist_nonneg
          have hy0 : Metric.infDist y A = 0 :=
            le_antisymm (by linarith [Metric.infDist_nonneg (x := x) (s := A)])
              Metric.infDist_nonneg
          have hclosed : IsClosed A := Fact.out
          have hne : A.Nonempty := Fact.out
          exact mk_eq_mk_of_mem ((hclosed.mem_iff_infDist_zero hne).mpr hx0)
            ((hclosed.mem_iff_infDist_zero hne).mpr hy0)

end Metric

/-! ### Topological quotient comparison, compactness, completeness, and separability -/

section TopologyAndCompactness

variable {X : Type*}

/-- Canonical bijection from the quotient topological space `SubspaceCollapse A` to the metric
collapse `MetricCollapse A`. -/
@[expose] def ofSubspaceCollapse (A : Set X) : SubspaceCollapse A → MetricCollapse A :=
  SubspaceCollapse.lift A (mk A) fun _ hx _ hy ↦ mk_eq_mk_of_mem hx hy

/-- Definitional expansion of `MetricCollapse.ofSubspaceCollapse`. -/
lemma ofSubspaceCollapse_def (A : Set X) :
    ofSubspaceCollapse A =
      SubspaceCollapse.lift A (mk A) fun _ hx _ hy ↦ mk_eq_mk_of_mem hx hy :=
  rfl

/-- Evaluating `MetricCollapse.ofSubspaceCollapse` on `SubspaceCollapse.mk A x` yields
`MetricCollapse.mk A x`. -/
@[simp, grind =]
lemma ofSubspaceCollapse_mk (A : Set X) (x : X) :
    ofSubspaceCollapse A (SubspaceCollapse.mk A x) = mk A x :=
  rfl

/-- `MetricCollapse.ofSubspaceCollapse A` is surjective. -/
theorem ofSubspaceCollapse_surjective (A : Set X) : Surjective (ofSubspaceCollapse A) := by
  intro p
  induction p using ind with
  | h x => exact ⟨SubspaceCollapse.mk A x, rfl⟩

/-- `MetricCollapse.ofSubspaceCollapse A` is injective. -/
theorem ofSubspaceCollapse_injective (A : Set X) : Injective (ofSubspaceCollapse A) := by
  intro q₁ q₂ h
  induction q₁ using SubspaceCollapse.ind with
  | h x =>
    induction q₂ using SubspaceCollapse.ind with
    | h y =>
      simp only [ofSubspaceCollapse_mk, mk_eq_mk_iff] at h
      exact SubspaceCollapse.mk_eq_mk_iff.mpr h

/-- `MetricCollapse.ofSubspaceCollapse A` is bijective. -/
theorem ofSubspaceCollapse_bijective (A : Set X) : Bijective (ofSubspaceCollapse A) :=
  ⟨ofSubspaceCollapse_injective A, ofSubspaceCollapse_surjective A⟩

/-- Canonical set-theoretic equivalence `MetricCollapse A ≃ SubspaceCollapse A`. -/
@[expose] def equivSubspaceCollapse (A : Set X) : MetricCollapse A ≃ SubspaceCollapse A where
  toFun := MetricCollapse.toSubspaceCollapse
  invFun := ofSubspaceCollapse A
  left_inv p := by
    induction p using ind with
    | h x => rfl
  right_inv q := by
    induction q using SubspaceCollapse.ind with
    | h x => rfl

/-- Definitional expansion of `MetricCollapse.equivSubspaceCollapse`. -/
lemma equivSubspaceCollapse_def (A : Set X) :
    equivSubspaceCollapse A =
      { toFun := MetricCollapse.toSubspaceCollapse
        invFun := ofSubspaceCollapse A
        left_inv := fun p ↦ by
          induction p using ind with
          | h x => rfl
        right_inv := fun q ↦ by
          induction q using SubspaceCollapse.ind with
          | h x => rfl } :=
  rfl

/-- Forward evaluation of `MetricCollapse.equivSubspaceCollapse`. -/
@[simp, grind =]
lemma equivSubspaceCollapse_apply (A : Set X) (p : MetricCollapse A) :
    equivSubspaceCollapse A p = p.toSubspaceCollapse :=
  rfl

/-- Inverse evaluation of `MetricCollapse.equivSubspaceCollapse`. -/
@[simp, grind =]
lemma equivSubspaceCollapse_symm_apply (A : Set X) (q : SubspaceCollapse A) :
    (equivSubspaceCollapse A).symm q = ofSubspaceCollapse A q :=
  rfl

/-- The canonical comparison map `ofSubspaceCollapse A : SubspaceCollapse A → MetricCollapse A` is
continuous for every pseudometric space `X`. -/
@[continuity, fun_prop]
theorem continuous_ofSubspaceCollapse [PseudoMetricSpace X] (A : Set X) :
    Continuous (ofSubspaceCollapse A) :=
  SubspaceCollapse.continuous_lift _ (continuous_mk A)

/-- The metric collapse of a compact pseudometric space is compact. -/
instance instCompactSpace [PseudoMetricSpace X] (A : Set X) [CompactSpace X] :
    CompactSpace (MetricCollapse A) where
  isCompact_univ := by
    have huniv : (Set.univ : Set (MetricCollapse A)) = mk A '' Set.univ := by
      rw [Set.image_univ, (mk_surjective A).range_eq]
    rw [huniv]
    exact isCompact_univ.image (continuous_mk A)

/-- When `X` is a compact metric space and `A ⊆ X` is closed and nonempty, the metric topology on
`MetricCollapse A` coincides with the quotient topology on `SubspaceCollapse A` via a canonical
homeomorphism `MetricCollapse A ≃ₜ SubspaceCollapse A`. -/
@[expose] noncomputable def homeomorphSubspaceCollapse [MetricSpace X] [CompactSpace X] (A : Set X)
    [Fact (IsClosed A)] [Fact A.Nonempty] :
    MetricCollapse A ≃ₜ SubspaceCollapse A :=
  ((continuous_ofSubspaceCollapse A).homeoOfEquivCompactToT2
    (f := (equivSubspaceCollapse A).symm)).symm

/-- Definitional expansion of `MetricCollapse.homeomorphSubspaceCollapse`. -/
lemma homeomorphSubspaceCollapse_def [MetricSpace X] [CompactSpace X] (A : Set X)
    [Fact (IsClosed A)] [Fact A.Nonempty] :
    homeomorphSubspaceCollapse A =
      ((continuous_ofSubspaceCollapse A).homeoOfEquivCompactToT2
        (f := (equivSubspaceCollapse A).symm)).symm :=
  rfl

/-- Forward evaluation of `MetricCollapse.homeomorphSubspaceCollapse`. -/
@[simp, grind =]
lemma homeomorphSubspaceCollapse_apply [MetricSpace X] [CompactSpace X] (A : Set X)
    [Fact (IsClosed A)] [Fact A.Nonempty] (p : MetricCollapse A) :
    homeomorphSubspaceCollapse A p = p.toSubspaceCollapse :=
  rfl

/-- Inverse evaluation of `MetricCollapse.homeomorphSubspaceCollapse`. -/
@[simp, grind =]
lemma homeomorphSubspaceCollapse_symm_apply [MetricSpace X] [CompactSpace X] (A : Set X)
    [Fact (IsClosed A)] [Fact A.Nonempty] (q : SubspaceCollapse A) :
    (homeomorphSubspaceCollapse A).symm q = ofSubspaceCollapse A q :=
  rfl

/-- Over a compact metric space `X` with closed nonempty `A`, every continuous map `f : X → Y`
constant on `A` descends to a continuous map `MetricCollapse.lift A f hf`. -/
theorem continuous_lift_of_compactSpace [MetricSpace X] [CompactSpace X] {Y : Type*}
    [TopologicalSpace Y] (A : Set X) [Fact (IsClosed A)] [Fact A.Nonempty] {f : X → Y}
    (hf : ∀ x ∈ A, ∀ y ∈ A, f x = f y) (hcont : Continuous f) :
    Continuous (lift A f hf) := by
  have hcomp : lift A f hf = SubspaceCollapse.lift A f hf ∘ homeomorphSubspaceCollapse A := by
    ext p
    rfl
  rw [hcomp]
  exact (SubspaceCollapse.continuous_lift hf hcont).comp
    (homeomorphSubspaceCollapse A).continuous

/-- The metric collapse of a compact pseudometric space is second-countable. -/
instance instSecondCountableTopology [PseudoMetricSpace X] [CompactSpace X] (A : Set X) :
    SecondCountableTopology (MetricCollapse A) := by
  have hsep : TopologicalSpace.SeparableSpace (MetricCollapse A) :=
    TopologicalSpace.isSeparable_univ_iff.mp isCompact_univ.totallyBounded.isSeparable
  exact UniformSpace.secondCountable_of_separable (MetricCollapse A)

/-- The metric collapse of a compact pseudometric space is complete, via compactness. -/
instance instCompleteSpace [PseudoMetricSpace X] [CompactSpace X] (A : Set X) :
    CompleteSpace (MetricCollapse A) :=
  inferInstance

/-- The metric collapse of a separable pseudometric space is separable. -/
instance instSeparableSpace [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
    (A : Set X) : TopologicalSpace.SeparableSpace (MetricCollapse A) := by
  rw [← TopologicalSpace.isSeparable_univ_iff, ← (mk_surjective A).range_eq, ← Set.image_univ]
  exact (TopologicalSpace.isSeparable_univ_iff.mpr inferInstance).image (continuous_mk A)

/-- The metric collapse of a separable pseudometric space is second-countable. -/
instance instSecondCountableTopology_of_separable [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace X] (A : Set X) :
    SecondCountableTopology (MetricCollapse A) :=
  UniformSpace.secondCountable_of_separable (MetricCollapse A)

end TopologyAndCompactness

/-! ### Concrete positive and sharpness witnesses on `ℝ` -/

section RealWitnesses

/-- `MetricCollapse (Set.Icc (0 : ℝ) 1)` is nontrivial because `0` and `2` remain distinct. -/
instance instNontrivialIccZeroOne : Nontrivial (MetricCollapse (Set.Icc (0 : ℝ) 1)) :=
  ⟨mk (Set.Icc (0 : ℝ) 1) 0, mk (Set.Icc (0 : ℝ) 1) 2, fun h ↦ by
    rcases mk_eq_mk_iff.mp h with heq | ⟨_, h2⟩
    · norm_num at heq
    · norm_num [Set.mem_Icc] at h2⟩

private lemma infDist_Icc_zero_one_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    Metric.infDist x (Set.Icc (0 : ℝ) 1) = x - 1 := by
  refine le_antisymm ?_ ?_
  · have hmem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num [Set.mem_Icc]
    refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx)]
  · refine (Metric.le_infDist ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩).mpr fun y hy ↦ ?_
    rw [Set.mem_Icc] at hy
    rw [Real.dist_eq]
    linarith [le_abs_self (x - y)]

/-- The infimum distance from `2 : ℝ` to `[0, 1]` equals `1`. -/
theorem infDist_two_Icc_zero_one : Metric.infDist (2 : ℝ) (Set.Icc (0 : ℝ) 1) = 1 := by
  rw [infDist_Icc_zero_one_of_one_le (by norm_num)]
  norm_num

/-- The infimum distance from `3 : ℝ` to `[0, 1]` equals `2`. -/
theorem infDist_three_Icc_zero_one : Metric.infDist (3 : ℝ) (Set.Icc (0 : ℝ) 1) = 2 := by
  rw [infDist_Icc_zero_one_of_one_le (by norm_num)]
  norm_num

/-- In `MetricCollapse (Set.Icc (0 : ℝ) 1)`, `mk _ 2` lies at distance `1` from the collapsed
basepoint `[0, 1]`. -/
theorem dist_mk_two_basepoint_Icc_zero_one :
    dist (mk (Set.Icc (0 : ℝ) 1) 2)
      (basepoint (Set.Icc (0 : ℝ) 1) (Set.nonempty_Icc.mpr zero_le_one)) = 1 := by
  rw [dist_mk_basepoint, infDist_two_Icc_zero_one]

/-- In `MetricCollapse (Set.Icc (0 : ℝ) 1)`, `dist (mk _ 2) (mk _ 3) = min 1 (1 + 2) = 1`. -/
theorem dist_mk_two_mk_three_Icc_zero_one :
    dist (mk (Set.Icc (0 : ℝ) 1) 2) (mk (Set.Icc (0 : ℝ) 1) 3) = 1 := by
  rw [dist_mk, infDist_two_Icc_zero_one, infDist_three_Icc_zero_one]
  norm_num [Real.dist_eq]

/-- `MetricCollapse (Set.Ici (0 : ℝ))` is nontrivial because `0` and `-1` remain distinct. -/
instance instNontrivialIciZero : Nontrivial (MetricCollapse (Set.Ici (0 : ℝ))) :=
  ⟨mk (Set.Ici (0 : ℝ)) 0, mk (Set.Ici (0 : ℝ)) (-1), fun h ↦ by
    rcases mk_eq_mk_iff.mp h with heq | ⟨_, hm1⟩
    · norm_num at heq
    · norm_num [Set.mem_Ici] at hm1⟩

/-- For `x ≤ 0`, the infimum distance from `x : ℝ` to `[0, ∞)` equals `-x`. -/
theorem infDist_Ici_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    Metric.infDist x (Set.Ici (0 : ℝ)) = -x := by
  refine le_antisymm ?_ ?_
  · refine (Metric.infDist_le_dist_of_mem Set.self_mem_Ici).trans ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonpos hx]
  · refine (Metric.le_infDist ⟨0, Set.self_mem_Ici⟩).mpr fun y hy ↦ ?_
    rw [Set.mem_Ici] at hy
    rw [Real.dist_eq]
    linarith [neg_le_abs (x - y)]

/-- Direct Euclidean geodesic witness in `MetricCollapse (Set.Ici (0 : ℝ))`:
`dist (mk _ (-2)) (mk _ (-5)) = min 3 (2 + 5) = 3`. -/
theorem dist_mk_neg_two_mk_neg_five_Ici_zero :
    dist (mk (Set.Ici (0 : ℝ)) (-2)) (mk (Set.Ici (0 : ℝ)) (-5)) = 3 := by
  rw [dist_mk, infDist_Ici_zero_of_nonpos (by norm_num), infDist_Ici_zero_of_nonpos (by norm_num)]
  norm_num [Real.dist_eq]

/-- Basepoint-shortcut witness in `MetricCollapse (Set.Ici (0 : ℝ))`:
`dist (mk _ (-2)) (mk _ 10) = min 12 (2 + 0) = 2`. -/
theorem dist_mk_neg_two_mk_ten_Ici_zero :
    dist (mk (Set.Ici (0 : ℝ)) (-2)) (mk (Set.Ici (0 : ℝ)) 10) = 2 := by
  rw [dist_mk, infDist_Ici_zero_of_nonpos (by norm_num),
    Metric.infDist_zero_of_mem (by norm_num [Set.mem_Ici] : (10 : ℝ) ∈ Set.Ici (0 : ℝ))]
  norm_num [Real.dist_eq]

/-- For the non-closed open interval `(0, 1) ⊆ ℝ`, `0 ∉ (0, 1)` still satisfies
`Metric.infDist 0 (Set.Ioo (0 : ℝ) 1) = 0`. -/
theorem infDist_zero_Ioo_zero_one :
    Metric.infDist (0 : ℝ) (Set.Ioo (0 : ℝ) 1) = 0 := by
  refine Metric.infDist_zero_of_mem_closure ?_
  rw [closure_Ioo zero_ne_one]
  exact Set.left_mem_Icc.mpr zero_le_one

/-- Sharpness witness for closedness of `A`: for `A = Set.Ioo (0 : ℝ) 1`,
`rawCollapseDist A 0 (1 / 2) = 0` because `0 ∈ closure A` and `1 / 2 ∈ A`. -/
theorem rawCollapseDist_Ioo_zero_one_zero_half :
    rawCollapseDist (Set.Ioo (0 : ℝ) 1) 0 (1 / 2) = 0 := by
  rw [rawCollapseDist_def, infDist_zero_Ioo_zero_one,
    Metric.infDist_zero_of_mem (by norm_num [Set.mem_Ioo] : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1),
    zero_add]
  exact min_eq_right dist_nonneg

/-- In `MetricCollapse (Set.Ioo (0 : ℝ) 1)`, `mk _ 0` and `mk _ (1 / 2)` are distinct points of the
quotient because `0 ∉ Set.Ioo (0 : ℝ) 1`. -/
theorem mk_zero_ne_mk_half_Ioo_zero_one :
    mk (Set.Ioo (0 : ℝ) 1) 0 ≠ mk (Set.Ioo (0 : ℝ) 1) (1 / 2) := by
  intro h
  rcases mk_eq_mk_iff.mp h with heq | ⟨h0, _⟩
  · norm_num at heq
  · norm_num [Set.mem_Ioo] at h0

/-- The open interval `Set.Ioo (0 : ℝ) 1` is not closed in `ℝ`. -/
theorem not_isClosed_Ioo_zero_one : ¬ IsClosed (Set.Ioo (0 : ℝ) 1) := by
  intro hclosed
  have hmem : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    (hclosed.mem_iff_infDist_zero ⟨1 / 2, by norm_num [Set.mem_Ioo]⟩).mpr
      infDist_zero_Ioo_zero_one
  norm_num [Set.mem_Ioo] at hmem

/-- Sharpness of `IsClosed A` for `instMetricSpace`: `MetricCollapse (Set.Ioo (0 : ℝ) 1)` admits no
`MetricSpace` structure whose distance agrees with `rawCollapseDist (Set.Ioo (0 : ℝ) 1)`. -/
theorem not_exists_metricSpace_Ioo_zero_one :
    ¬ ∃ m : MetricSpace (MetricCollapse (Set.Ioo (0 : ℝ) 1)),
      ∀ x y : ℝ, @dist _ m.toDist (mk (Set.Ioo (0 : ℝ) 1) x) (mk (Set.Ioo (0 : ℝ) 1) y) =
        rawCollapseDist (Set.Ioo (0 : ℝ) 1) x y := by
  rintro ⟨m, hm⟩
  have hdist0 :
      @dist _ m.toDist (mk (Set.Ioo (0 : ℝ) 1) 0) (mk (Set.Ioo (0 : ℝ) 1) (1 / 2)) = 0 := by
    rw [hm 0 (1 / 2), rawCollapseDist_Ioo_zero_one_zero_half]
  exact mk_zero_ne_mk_half_Ioo_zero_one (@eq_of_dist_eq_zero _ m _ _ hdist0)

end RealWitnesses

end MetricCollapse
