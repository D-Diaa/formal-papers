module

public import PaperLib.Combinatorics.ConvexGeometry.JoinDimension
public import PaperLib.Geometry.Convex.JohnUniqueness

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Euclidean Shape Hulls, Containment Bridges, and Kincses's Ellipsoid Theorem

This module develops Euclidean shape-hull closure operators (`Convex.shapeHull`), sphere and
ellipsoid representations of closure operators (`ClosureOperator.IsRepresentedBySpheresIn`,
`ClosureOperator.IsRepresentedBySpheres`, `ClosureOperator.IsRepresentedByEllipsoidsIn`,
`ClosureOperator.IsRepresentedByEllipsoids`), the open six-element circle representation hypothesis
of Adaricheva, Agarwal, and Nevo (`ClosureOperator.SixElementCdimThreeCircleHypothesis`), the
join-irreducible containment bridge from geometric convex-geometry representations to sphere and
ellipsoid orders (`ClosureOperator.IsConvexGeometry.isSphereOrderIn_supIrred_of_spheres`,
`ClosureOperator.IsConvexGeometry.isEllipsoidOrderIn_supIrred_of_ellipsoids`), the one-dimensional
failure of anti-exchange for closed balls (`Convex.not_isConvexGeometry_oneDimBallHull`), and a
complete proof under standard Lean axioms of **Kincses's ellipsoid representation theorem** (2017)
and its consequence that **every finite partially ordered set is an ellipsoid order**.

## Main declarations

- **Euclidean shape hulls**: `Convex.shapeHull`, `Convex.shapeHull_apply`,
  `Convex.mem_shapeHull_iff`, `Convex.shapeHull_empty_of_nonempty`,
  `Convex.shapeHull_singleton_of_convex`, `Convex.shapeHull_singleton_subset_iff_of_convex`,
  `Convex.injective_of_isConvexGeometry_shapeHull`.
- **Geometric representations & open hypothesis**: `ClosureOperator.IsRepresentedBySpheresIn`,
  `ClosureOperator.IsRepresentedBySpheres`, `ClosureOperator.IsRepresentedByEllipsoidsIn`,
  `ClosureOperator.IsRepresentedByEllipsoids`,
  `ClosureOperator.SixElementCdimThreeCircleHypothesis`.
- **Containment bridges & `ℝ¹` ball counterexample**:
  `ClosureOperator.IsConvexGeometry.isSphereOrderIn_supIrred_of_spheres`,
  `ClosureOperator.IsConvexGeometry.isSphereOrder_supIrred_of_spheres`,
  `ClosureOperator.IsConvexGeometry.isEllipsoidOrderIn_supIrred_of_ellipsoids`,
  `ClosureOperator.IsConvexGeometry.isEllipsoidOrder_supIrred_of_ellipsoids`,
  `Convex.oneDimBallFamily`, `Convex.not_isConvexGeometry_oneDimBallHull`.
- **Kincses's ellipsoid theorem & universal ellipsoid orders**:
  `ClosureOperator.IsConvexGeometry.exists_ellipsoids_close_to_unitBall`,
  `ClosureOperator.IsConvexGeometry.isRepresentedByEllipsoidsIn_of_hasConvexDimAtMost`,
  `ClosureOperator.IsConvexGeometry.isRepresentedByEllipsoidsIn_convexDim`,
  `Order.isEllipsoidOrder_of_finite`.
-/

@[expose] public section

open Function Metric Set

namespace Convex

section ShapeHull

variable {E α : Type*} [AddCommGroup E] [Module ℝ E]

/-- The *Euclidean shape-hull closure operator* induced by an indexed family `F : α → Set E` of
subsets in a real vector space `E`, sending `Y : Set α` to
`{x : α | F x ⊆ convexHull ℝ (⋃ y ∈ Y, F y)}` (Czédli, 2014). -/
def shapeHull (F : α → Set E) : ClosureOperator (Set α) :=
  ClosureOperator.mk₂
    (fun Y ↦ {x : α | F x ⊆ convexHull ℝ (⋃ y ∈ Y, F y)})
    (fun _ _ hxY ↦ (subset_biUnion_of_mem hxY).trans (subset_convexHull ℝ _))
    (fun _ _ hYZ _ hx ↦
      Set.Subset.trans hx <|
        convexHull_min (iUnion₂_subset fun _ hyY ↦ hYZ hyY) (convex_convexHull ℝ _))

@[simp]
theorem shapeHull_apply (F : α → Set E) (Y : Set α) :
    shapeHull F Y = {x : α | F x ⊆ convexHull ℝ (⋃ y ∈ Y, F y)} :=
  rfl

@[simp, grind =]
theorem mem_shapeHull_iff {F : α → Set E} {Y : Set α} {x : α} :
    x ∈ shapeHull F Y ↔ F x ⊆ convexHull ℝ (⋃ y ∈ Y, F y) :=
  Iff.rfl

/-- If every shape `F x` is nonempty, then `shapeHull F ∅ = ∅`. -/
theorem shapeHull_empty_of_nonempty {F : α → Set E} (hne : ∀ x, (F x).Nonempty) :
    shapeHull F ∅ = ∅ := by
  ext x
  simp only [mem_shapeHull_iff, mem_empty_iff_false, iff_false]
  intro hsub
  obtain ⟨p, hp⟩ := hne x
  have hp_empty : p ∈ (convexHull ℝ (⋃ y ∈ (∅ : Set α), F y)) := hsub hp
  simp at hp_empty

/-- If `F v` is convex, then `shapeHull F {v} = {y : α | F y ⊆ F v}`. -/
theorem shapeHull_singleton_of_convex {F : α → Set E} {v : α} (hconv : Convex ℝ (F v)) :
    shapeHull F {v} = {y : α | F y ⊆ F v} := by
  ext y
  simp [hconv.convexHull_eq]

/-- If every shape `F x` is convex, singleton shape-hull inclusion coincides with set inclusion:
`shapeHull F {u} ⊆ shapeHull F {v} ↔ F u ⊆ F v`. -/
theorem shapeHull_singleton_subset_iff_of_convex {F : α → Set E} (hconv : ∀ x, Convex ℝ (F x))
    {u v : α} :
    shapeHull F {u} ⊆ shapeHull F {v} ↔ F u ⊆ F v := by
  rw [shapeHull_singleton_of_convex (hconv u), shapeHull_singleton_of_convex (hconv v)]
  exact ⟨fun h ↦ h Subset.rfl, fun huv y hy ↦ hy.trans huv⟩

/-- If `shapeHull F` is an anti-exchange convex geometry operator, then `F` is injective. -/
theorem injective_of_isConvexGeometry_shapeHull {F : α → Set E}
    (hc : (shapeHull F).IsConvexGeometry) : Injective F := by
  intro x y hEq
  have hsub1 : shapeHull F {x} ⊆ shapeHull F {y} := by
    intro z hz
    simpa [hEq] using hz
  have hsub2 : shapeHull F {y} ⊆ shapeHull F {x} := by
    intro z hz
    simpa [← hEq] using hz
  exact hc.toCloseds_singleton_injective (Subtype.ext (subset_antisymm hsub1 hsub2))

end ShapeHull

/-! ### Failure of Anti-Exchange for Closed Balls in `ℝ¹` -/

section OneDimBallCounterexample

/-- Three distinct closed balls `[0, 1]`, `[1, 2]`, and `[0, 2]` in `EuclideanSpace ℝ (Fin 1)`
demonstrating that Czédli's anti-exchange theorem for closed balls requires ambient dimension
`2 ≤ k`. -/
noncomputable def oneDimBallFamily : Fin 3 → Set (EuclideanSpace ℝ (Fin 1)) := fun i ↦
  if (i : ℕ) = 0 then closedBall ((WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ (1 / 2 : ℝ)) (1 / 2)
  else if (i : ℕ) = 1 then
    closedBall ((WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ (3 / 2 : ℝ)) (1 / 2)
  else closedBall ((WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ (1 : ℝ)) 1

/-- Every set in `Convex.oneDimBallFamily` is a closed Euclidean ball in `ℝ¹`. -/
theorem isClosedBall_oneDimBallFamily (i : Fin 3) :
    PaperLib.Metric.IsClosedBall (oneDimBallFamily i) := by
  fin_cases i <;>
    exact PaperLib.Metric.isClosedBall_closedBall _ (by norm_num)

private theorem oneDimBallFamily_zero_iff (p : EuclideanSpace ℝ (Fin 1)) :
    p ∈ oneDimBallFamily 0 ↔ 0 ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ 1 := by
  have hnorm : ‖p - (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ (1 / 2 : ℝ))‖ =
      |p.ofLp 0 - 1 / 2| := by
    rw [← dist_eq_norm, EuclideanSpace.dist_eq]
    simp [Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]
  change p ∈ closedBall ((WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ (1 / 2 : ℝ)) (1 / 2) ↔ _
  rw [mem_closedBall, dist_eq_norm, hnorm, abs_le]
  constructor <;> intro h <;> constructor <;> linarith

private theorem oneDimBallFamily_one_iff (p : EuclideanSpace ℝ (Fin 1)) :
    p ∈ oneDimBallFamily 1 ↔ 1 ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ 2 := by
  have hnorm : ‖p - (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ (3 / 2 : ℝ))‖ =
      |p.ofLp 0 - 3 / 2| := by
    rw [← dist_eq_norm, EuclideanSpace.dist_eq]
    simp [Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]
  change p ∈ closedBall ((WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ (3 / 2 : ℝ)) (1 / 2) ↔ _
  rw [mem_closedBall, dist_eq_norm, hnorm, abs_le]
  constructor <;> intro h <;> constructor <;> linarith

private theorem oneDimBallFamily_two_iff (p : EuclideanSpace ℝ (Fin 1)) :
    p ∈ oneDimBallFamily 2 ↔ 0 ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ 2 := by
  have hnorm : ‖p - (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ (1 : ℝ))‖ = |p.ofLp 0 - 1| := by
    rw [← dist_eq_norm, EuclideanSpace.dist_eq]
    simp [Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]
  change p ∈ closedBall ((WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ (1 : ℝ)) 1 ↔ _
  rw [mem_closedBall, dist_eq_norm, hnorm, abs_le]
  constructor <;> intro h <;> constructor <;> linarith

/-- `Convex.oneDimBallFamily` is injective (`3` distinct closed balls in `ℝ¹`). -/
theorem injective_oneDimBallFamily : Injective oneDimBallFamily := by
  let mkPt (t : ℝ) : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ t
  have h01 : oneDimBallFamily 0 ≠ oneDimBallFamily 1 := fun h ↦ by
    have hm := Set.ext_iff.mp h (mkPt 2)
    rw [oneDimBallFamily_zero_iff, oneDimBallFamily_one_iff] at hm
    simp [mkPt] at hm
  have h02 : oneDimBallFamily 0 ≠ oneDimBallFamily 2 := fun h ↦ by
    have hm := Set.ext_iff.mp h (mkPt 2)
    rw [oneDimBallFamily_zero_iff, oneDimBallFamily_two_iff] at hm
    simp [mkPt] at hm
  have h12 : oneDimBallFamily 1 ≠ oneDimBallFamily 2 := fun h ↦ by
    have hm := Set.ext_iff.mp h (mkPt 0)
    rw [oneDimBallFamily_one_iff, oneDimBallFamily_two_iff] at hm
    simp [mkPt] at hm
    linarith
  intro i j hEq
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (h01 hEq)
  · exact False.elim (h02 hEq)
  · exact False.elim (h01 hEq.symm)
  · rfl
  · exact False.elim (h12 hEq)
  · exact False.elim (h02 hEq.symm)
  · exact False.elim (h12 hEq.symm)
  · rfl

/-- In `ℝ¹`, the shape-hull operator of the three closed balls `{[0, 1], [1, 2], [0, 2]}` violates
the anti-exchange property (hence is not a convex geometry). -/
theorem not_isConvexGeometry_oneDimBallHull :
    ¬ (shapeHull oneDimBallFamily).IsConvexGeometry := by
  intro hc
  let mkPt (t : ℝ) : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ t
  have hcl0 : (shapeHull oneDimBallFamily).IsClosed ({0} : Set (Fin 3)) := by
    rw [ClosureOperator.isClosed_iff]
    change shapeHull oneDimBallFamily {0} = {0}
    rw [shapeHull_singleton_of_convex (isClosedBall_oneDimBallFamily 0).convex]
    ext i
    fin_cases i
    · simp
    · simp only [Fin.isValue, mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun hsub ↦ ?_, fun hEq ↦ False.elim ((by decide : (1 : Fin 3) ≠ 0) hEq)⟩
      have h2 := hsub ((oneDimBallFamily_one_iff (mkPt 2)).mpr (by simp [mkPt]))
      rw [oneDimBallFamily_zero_iff] at h2
      simp [mkPt] at h2
    · simp only [Fin.isValue, mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun hsub ↦ ?_, fun hEq ↦ False.elim ((by decide : (2 : Fin 3) ≠ 0) hEq)⟩
      have h2 := hsub ((oneDimBallFamily_two_iff (mkPt 2)).mpr (by simp [mkPt]))
      rw [oneDimBallFamily_zero_iff] at h2
      simp [mkPt] at h2
  have h2_in_01 : (2 : Fin 3) ∈ shapeHull oneDimBallFamily (insert 1 ({0} : Set (Fin 3))) := by
    rw [mem_shapeHull_iff]
    intro p hp
    rw [oneDimBallFamily_two_iff] at hp
    have h0_mem : mkPt 0 ∈ ⋃ y ∈ insert (1 : Fin 3) ({0} : Set (Fin 3)), oneDimBallFamily y :=
      mem_biUnion (mem_insert_of_mem _ (mem_singleton 0))
        ((oneDimBallFamily_zero_iff (mkPt 0)).mpr (by simp [mkPt]))
    have h2_mem : mkPt 2 ∈ ⋃ y ∈ insert (1 : Fin 3) ({0} : Set (Fin 3)), oneDimBallFamily y :=
      mem_biUnion (mem_insert 1 _)
        ((oneDimBallFamily_one_iff (mkPt 2)).mpr (by simp [mkPt]))
    have hp_eq : (1 - p.ofLp 0 / 2) • mkPt 0 + (p.ofLp 0 / 2) • mkPt 2 = p := by
      ext j
      fin_cases j
      simp [mkPt]
    rw [← hp_eq]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ h0_mem) (subset_convexHull ℝ _ h2_mem)
      (by linarith [hp.2]) (by linarith [hp.1]) (by ring)
  have h1_in_02 : (1 : Fin 3) ∈ shapeHull oneDimBallFamily (insert 2 ({0} : Set (Fin 3))) := by
    rw [mem_shapeHull_iff]
    intro p hp
    have hp2 : p ∈ oneDimBallFamily 2 := by
      rw [oneDimBallFamily_one_iff] at hp
      rw [oneDimBallFamily_two_iff]
      exact ⟨by linarith [hp.1], hp.2⟩
    exact subset_convexHull ℝ _ (mem_biUnion (mem_insert 2 _) hp2)
  exact hc.antiExchange hcl0 (by simp) (by simp) (by decide) h2_in_01 h1_in_02

end OneDimBallCounterexample

end Convex

namespace ClosureOperator

/-! ### Sphere and Ellipsoid Representations of Closure Systems and the Bridge Proposition -/

section GeometricRepresentations

variable {α : Type*}

/-- A closure operator `c : ClosureOperator (Set α)` is *represented by spheres in `ℝ^k`*
(Czédli, 2014) if there exists an injective family `F : α → Set (EuclideanSpace ℝ (Fin k))` of
closed Euclidean balls (`PaperLib.Metric.IsClosedBall`) such that `c = Convex.shapeHull F`. -/
def IsRepresentedBySpheresIn (k : ℕ) (c : ClosureOperator (Set α)) : Prop :=
  ∃ F : α → Set (EuclideanSpace ℝ (Fin k)),
    Injective F ∧ (∀ x, PaperLib.Metric.IsClosedBall (F x)) ∧ c = Convex.shapeHull F

/-- Definitional equality for `ClosureOperator.IsRepresentedBySpheresIn`. -/
theorem isRepresentedBySpheresIn_def (k : ℕ) (c : ClosureOperator (Set α)) :
    c.IsRepresentedBySpheresIn k =
      ∃ F : α → Set (EuclideanSpace ℝ (Fin k)),
        Injective F ∧ (∀ x, PaperLib.Metric.IsClosedBall (F x)) ∧ c = Convex.shapeHull F :=
  rfl

/-- Logical characterization of `ClosureOperator.IsRepresentedBySpheresIn`. -/
@[grind =]
theorem isRepresentedBySpheresIn_iff {k : ℕ} {c : ClosureOperator (Set α)} :
    c.IsRepresentedBySpheresIn k ↔
      ∃ F : α → Set (EuclideanSpace ℝ (Fin k)),
        Injective F ∧ (∀ x, PaperLib.Metric.IsClosedBall (F x)) ∧ c = Convex.shapeHull F :=
  Iff.rfl

/-- Note that when `c` is already a convex geometry, injectivity of `F` in `c = Convex.shapeHull F`
is automatic (`Convex.injective_of_isConvexGeometry_shapeHull`). -/
theorem IsConvexGeometry.isRepresentedBySpheresIn_iff {k : ℕ} {c : ClosureOperator (Set α)}
    (hc : c.IsConvexGeometry) :
    c.IsRepresentedBySpheresIn k ↔
      ∃ F : α → Set (EuclideanSpace ℝ (Fin k)),
        (∀ x, PaperLib.Metric.IsClosedBall (F x)) ∧ c = Convex.shapeHull F :=
  ⟨fun ⟨F, _, hball, hEq⟩ ↦ ⟨F, hball, hEq⟩,
    fun ⟨F, hball, hEq⟩ ↦ ⟨F, Convex.injective_of_isConvexGeometry_shapeHull (hEq ▸ hc),
      hball, hEq⟩⟩

/-- A closure operator `c : ClosureOperator (Set α)` is *represented by spheres* in some Euclidean
space `ℝ^k` (`k ≥ 1`) if `∃ k ≥ 1, c.IsRepresentedBySpheresIn k`. -/
def IsRepresentedBySpheres (c : ClosureOperator (Set α)) : Prop :=
  ∃ k ≥ 1, c.IsRepresentedBySpheresIn k

/-- Definitional equality for `ClosureOperator.IsRepresentedBySpheres`. -/
theorem isRepresentedBySpheres_def (c : ClosureOperator (Set α)) :
    c.IsRepresentedBySpheres = ∃ k ≥ 1, c.IsRepresentedBySpheresIn k :=
  rfl

/-- Logical characterization of `ClosureOperator.IsRepresentedBySpheres`. -/
@[grind =]
theorem isRepresentedBySpheres_iff {c : ClosureOperator (Set α)} :
    c.IsRepresentedBySpheres ↔ ∃ k ≥ 1, c.IsRepresentedBySpheresIn k :=
  Iff.rfl

/-- On a nontrivial ground type `[Nontrivial α]`, no closure operator can be represented by spheres
in `ℝ⁰`, because `EuclideanSpace ℝ (Fin 0)` is a subsingleton with a unique nonempty subset. -/
theorem not_isRepresentedBySpheresIn_zero [Nontrivial α] (c : ClosureOperator (Set α)) :
    ¬ c.IsRepresentedBySpheresIn 0 := by
  rintro ⟨F, hinj, hball, _⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  have hFx : F x = Set.univ := by
    obtain ⟨p, hp⟩ := (hball x).nonempty
    ext q
    simp [Subsingleton.elim q p, hp]
  have hFy : F y = Set.univ := by
    obtain ⟨p, hp⟩ := (hball y).nonempty
    ext q
    simp [Subsingleton.elim q p, hp]
  exact hxy (hinj (hFx.trans hFy.symm))

/-- A closure operator `c : ClosureOperator (Set α)` is *represented by ellipsoids in `ℝ^k`*
(Kincses, 2017) if there exists an injective family
`F : α → Set (EuclideanSpace ℝ (Fin k))` of affine ellipsoids (`Convex.IsEllipsoid`) such that
`c = Convex.shapeHull F`. -/
def IsRepresentedByEllipsoidsIn (k : ℕ) (c : ClosureOperator (Set α)) : Prop :=
  ∃ F : α → Set (EuclideanSpace ℝ (Fin k)),
    Injective F ∧ (∀ x, Convex.IsEllipsoid (F x)) ∧ c = Convex.shapeHull F

/-- Definitional equality for `ClosureOperator.IsRepresentedByEllipsoidsIn`. -/
theorem isRepresentedByEllipsoidsIn_def (k : ℕ) (c : ClosureOperator (Set α)) :
    c.IsRepresentedByEllipsoidsIn k =
      ∃ F : α → Set (EuclideanSpace ℝ (Fin k)),
        Injective F ∧ (∀ x, Convex.IsEllipsoid (F x)) ∧ c = Convex.shapeHull F :=
  rfl

/-- Logical characterization of `ClosureOperator.IsRepresentedByEllipsoidsIn`. -/
@[grind =]
theorem isRepresentedByEllipsoidsIn_iff {k : ℕ} {c : ClosureOperator (Set α)} :
    c.IsRepresentedByEllipsoidsIn k ↔
      ∃ F : α → Set (EuclideanSpace ℝ (Fin k)),
        Injective F ∧ (∀ x, Convex.IsEllipsoid (F x)) ∧ c = Convex.shapeHull F :=
  Iff.rfl

/-- A closure operator `c : ClosureOperator (Set α)` is *represented by ellipsoids* if there exists
`k ≥ 1` such that `c.IsRepresentedByEllipsoidsIn k`. -/
def IsRepresentedByEllipsoids (c : ClosureOperator (Set α)) : Prop :=
  ∃ k ≥ 1, c.IsRepresentedByEllipsoidsIn k

/-- Definitional equality for `ClosureOperator.IsRepresentedByEllipsoids`. -/
theorem isRepresentedByEllipsoids_def (c : ClosureOperator (Set α)) :
    c.IsRepresentedByEllipsoids = ∃ k ≥ 1, c.IsRepresentedByEllipsoidsIn k :=
  rfl

/-- Logical characterization of `ClosureOperator.IsRepresentedByEllipsoids`. -/
@[grind =]
theorem isRepresentedByEllipsoids_iff {c : ClosureOperator (Set α)} :
    c.IsRepresentedByEllipsoids ↔ ∃ k ≥ 1, c.IsRepresentedByEllipsoidsIn k :=
  Iff.rfl

/-- **Six-Element Circle Representation Hypothesis** (Adaricheva, Agarwal, and Nevo, 2023,
`arXiv:2308.07384`): every convex geometry of convex dimension `3` on a 6-element set (`Fin 6`) is
representable by circles in the plane (`ℝ²`). -/
def SixElementCdimThreeCircleHypothesis : Prop :=
  ∀ c : ClosureOperator (Set (Fin 6)),
    c.IsConvexGeometry → c.convexDim = 3 → c.IsRepresentedBySpheresIn 2

/-- Definitional equality for `ClosureOperator.SixElementCdimThreeCircleHypothesis`. -/
theorem sixElementCdimThreeCircleHypothesis_def :
    SixElementCdimThreeCircleHypothesis =
      ∀ c : ClosureOperator (Set (Fin 6)),
        c.IsConvexGeometry → c.convexDim = 3 → c.IsRepresentedBySpheresIn 2 :=
  rfl

/-- Logical characterization of `ClosureOperator.SixElementCdimThreeCircleHypothesis`. -/
@[grind =]
theorem sixElementCdimThreeCircleHypothesis_iff :
    SixElementCdimThreeCircleHypothesis ↔
      ∀ c : ClosureOperator (Set (Fin 6)),
        c.IsConvexGeometry → c.convexDim = 3 → c.IsRepresentedBySpheresIn 2 :=
  Iff.rfl

/-- **Join-irreducible sphere-order bridge**: if a finite convex geometry `c` on `α` is represented
by spheres in `ℝ^k`, then its poset `{S : c.Closeds // SupIrred S}` of join-irreducible closed sets
is a sphere order in `ℝ^k`. -/
theorem IsConvexGeometry.isSphereOrderIn_supIrred_of_spheres [Finite α]
    {c : ClosureOperator (Set α)} (hc : c.IsConvexGeometry) {k : ℕ}
    (hrep : c.IsRepresentedBySpheresIn k) :
    PaperLib.Order.IsSphereOrderIn k {S : c.Closeds // SupIrred S} := by
  rcases hrep with ⟨F, _, hball, hcF⟩
  let e := hc.equivSupIrredCloseds
  have hc_eval : ∀ Y : Set α, c Y = Convex.shapeHull F Y := fun Y ↦ congrArg (fun g ↦ g Y) hcF
  refine ⟨fun S ↦ F (e.symm S), fun S ↦ hball (e.symm S), fun S₁ S₂ ↦ ?_⟩
  let u := e.symm S₁
  let v := e.symm S₂
  have h1 : S₁ = e u := (e.apply_symm_apply S₁).symm
  have h2 : S₂ = e v := (e.apply_symm_apply S₂).symm
  calc
    S₁ ≤ S₂ ↔ (S₁ : c.Closeds) ≤ (S₂ : c.Closeds) := Iff.rfl
    _ ↔ c.toCloseds {u} ≤ c.toCloseds {v} := by
      conv_lhs => rw [h1, h2]
      rfl
    _ ↔ c {u} ⊆ c {v} := Iff.rfl
    _ ↔ Convex.shapeHull F {u} ⊆ Convex.shapeHull F {v} := by rw [hc_eval {u}, hc_eval {v}]
    _ ↔ F u ⊆ F v := Convex.shapeHull_singleton_subset_iff_of_convex fun x ↦ (hball x).convex

/-- Corollary of the bridge for `ClosureOperator.IsRepresentedBySpheres` (`k ≥ 1`). -/
theorem IsConvexGeometry.isSphereOrder_supIrred_of_spheres [Finite α]
    {c : ClosureOperator (Set α)} (hc : c.IsConvexGeometry) (hrep : c.IsRepresentedBySpheres) :
    PaperLib.Order.IsSphereOrder {S : c.Closeds // SupIrred S} := by
  rcases hrep with ⟨k, hk, hrepk⟩
  exact ⟨k, hk, hc.isSphereOrderIn_supIrred_of_spheres hrepk⟩

/-- **Join-irreducible ellipsoid-order bridge**: if a finite convex geometry `c` on `α` is
represented by ellipsoids in `ℝ^k`, then its poset `{S : c.Closeds // SupIrred S}` of
join-irreducible closed sets is an ellipsoid order in `ℝ^k`. -/
theorem IsConvexGeometry.isEllipsoidOrderIn_supIrred_of_ellipsoids [Finite α]
    {c : ClosureOperator (Set α)} (hc : c.IsConvexGeometry) {k : ℕ}
    (hrep : c.IsRepresentedByEllipsoidsIn k) :
    PaperLib.Order.IsEllipsoidOrderIn k {S : c.Closeds // SupIrred S} := by
  rcases hrep with ⟨F, _, hell, hcF⟩
  let e := hc.equivSupIrredCloseds
  have hc_eval : ∀ Y : Set α, c Y = Convex.shapeHull F Y := fun Y ↦ congrArg (fun g ↦ g Y) hcF
  refine ⟨fun S ↦ F (e.symm S), fun S ↦ hell (e.symm S), fun S₁ S₂ ↦ ?_⟩
  let u := e.symm S₁
  let v := e.symm S₂
  have h1 : S₁ = e u := (e.apply_symm_apply S₁).symm
  have h2 : S₂ = e v := (e.apply_symm_apply S₂).symm
  calc
    S₁ ≤ S₂ ↔ (S₁ : c.Closeds) ≤ (S₂ : c.Closeds) := Iff.rfl
    _ ↔ c.toCloseds {u} ≤ c.toCloseds {v} := by
      conv_lhs => rw [h1, h2]
      rfl
    _ ↔ c {u} ⊆ c {v} := Iff.rfl
    _ ↔ Convex.shapeHull F {u} ⊆ Convex.shapeHull F {v} := by rw [hc_eval {u}, hc_eval {v}]
    _ ↔ F u ⊆ F v := Convex.shapeHull_singleton_subset_iff_of_convex fun x ↦ (hell x).convex

/-- Corollary of the ellipsoid bridge for `ClosureOperator.IsRepresentedByEllipsoids` (`k ≥ 1`). -/
theorem IsConvexGeometry.isEllipsoidOrder_supIrred_of_ellipsoids [Finite α]
    {c : ClosureOperator (Set α)} (hc : c.IsConvexGeometry) (hrep : c.IsRepresentedByEllipsoids) :
    PaperLib.Order.IsEllipsoidOrder {S : c.Closeds // SupIrred S} := by
  rcases hrep with ⟨k, hk, hrepk⟩
  exact ⟨k, hk, hc.isEllipsoidOrderIn_supIrred_of_ellipsoids hrepk⟩

end GeometricRepresentations

/-! ### Kincses's Ellipsoid Representation Theorem (2017) -/

section KincsesTheorem

private noncomputable def diagScaleLinearEquiv {t : ℕ} (a : Fin t → ℝ) (ha : ∀ j, a j ≠ 0) :
    EuclideanSpace ℝ (Fin t) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin t) where
  toFun q := (WithLp.equiv 2 (Fin t → ℝ)).symm fun j ↦ a j * q.ofLp j
  map_add' p q := by
    ext j
    simp [mul_add]
  map_smul' r q := by
    ext j
    simp [mul_left_comm]
  invFun p := (WithLp.equiv 2 (Fin t → ℝ)).symm fun j ↦ (a j)⁻¹ * p.ofLp j
  left_inv q := by
    ext j
    simp [inv_mul_cancel_left₀ (ha j)]
  right_inv p := by
    ext j
    simp [mul_inv_cancel_left₀ (ha j)]

private theorem diagEllipsoid_eq_setOf {t : ℕ} (a : Fin t → ℝ) (ha : ∀ j, 0 < a j) :
    (fun q : EuclideanSpace ℝ (Fin t) ↦ diagScaleLinearEquiv a (fun j ↦ (ha j).ne') q + 0) ''
        closedBall (0 : EuclideanSpace ℝ (Fin t)) 1 =
      {p : EuclideanSpace ℝ (Fin t) | ∑ j : Fin t, (p.ofLp j / a j) ^ 2 ≤ 1} := by
  ext p
  simp only [add_zero, mem_image, mem_closedBall, dist_zero_right, mem_ofPred_eq]
  have hnorm_sq : ∀ q : EuclideanSpace ℝ (Fin t), ‖q‖ ≤ 1 ↔ ∑ j : Fin t, q.ofLp j ^ 2 ≤ 1 := by
    intro q
    rw [EuclideanSpace.norm_eq]
    have hsq : (∑ j : Fin t, ‖q.ofLp j‖ ^ 2) = ∑ j : Fin t, q.ofLp j ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [hsq]
    have hsum0 : 0 ≤ ∑ j : Fin t, q.ofLp j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact (Real.sqrt_le_iff).trans ⟨fun h ↦ h.2.trans_eq (one_pow 2),
      fun h ↦ ⟨zero_le_one, h.trans_eq (one_pow 2).symm⟩⟩
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [hnorm_sq] at hq
    have heq : (∑ j : Fin t, ((a j * q.ofLp j) / a j) ^ 2) = ∑ j : Fin t, q.ofLp j ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_div_cancel_left₀ _ (ha j).ne']
    simpa [diagScaleLinearEquiv, heq] using hq
  · intro hp
    let q : EuclideanSpace ℝ (Fin t) :=
      (WithLp.equiv 2 (Fin t → ℝ)).symm fun j ↦ p.ofLp j / a j
    refine ⟨q, (hnorm_sq q).mpr hp, ?_⟩
    ext j
    simp [diagScaleLinearEquiv, q, mul_div_cancel₀ _ (ha j).ne']

private theorem rankBijection_of_linearOrder {α : Type*} [Fintype α] (L : LinearOrder α) :
    ∃ r : α → Fin (Fintype.card α), Injective r ∧
      ∀ x y : α, @LE.le α L.toLE x y ↔ (r x : ℕ) ≤ (r y : ℕ) := by
  classical
  let low (x : α) : Finset α := Finset.univ.filter fun z ↦ @LT.lt α L.toLT z x
  have hcard_lt : ∀ x : α, (low x).card < Fintype.card α := by
    intro x
    have hss : low x ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      exact ⟨x, Finset.mem_univ x, by simp [low]⟩
    simpa using Finset.card_lt_card hss
  let r (x : α) : Fin (Fintype.card α) := ⟨(low x).card, hcard_lt x⟩
  have hlt_imp : ∀ x y : α, @LT.lt α L.toLT x y → (r x : ℕ) < (r y : ℕ) := by
    intro x y hxy
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨x, by simp [low, hxy], by simp [low]⟩
    · intro z hz
      simp only [low, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact @lt_trans α L.toPreorder z x y hz hxy
  refine ⟨r, fun x y hxy ↦ ?_, fun x y ↦ ⟨fun hxy ↦ ?_, fun hrxy ↦ ?_⟩⟩
  · have hval : (r x : ℕ) = (r y : ℕ) := congrArg Fin.val hxy
    rcases @lt_trichotomy α L x y with hlt | heq | hgt
    · exact False.elim ((hlt_imp x y hlt).ne hval)
    · exact heq
    · exact False.elim ((hlt_imp y x hgt).ne hval.symm)
  · rcases @eq_or_lt_of_le α L.toPartialOrder x y hxy with rfl | hlt
    · exact le_rfl
    · exact (hlt_imp x y hlt).le
  · by_contra hnot
    exact not_lt_of_ge hrxy (hlt_imp y x (@lt_of_not_ge α L y x hnot))

private theorem cauchy_schwarz_fin {t : ℕ} (f g : Fin t → ℝ) :
    (∑ j : Fin t, f j * g j) ^ 2 ≤ (∑ j : Fin t, f j ^ 2) * (∑ j : Fin t, g j ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g

/-- **Kincses's Ellipsoid Representation Theorem** (J. Kincses, *Acta Sci. Math. (Szeged)* 83
(2017), 301–312): every finite convex geometry `c` on `α` with convex dimension at most `t` admits,
for every radius bound `1 < s`, an injective representation `E : α → Set (EuclideanSpace ℝ (Fin t))`
by origin-centered affine ellipsoids satisfying `closedBall 0 1 ⊆ E x ⊆ closedBall 0 s` for all
`x : α` and `c = Convex.shapeHull E`. -/
theorem IsConvexGeometry.exists_ellipsoids_close_to_unitBall {α : Type*} [Finite α]
    {c : ClosureOperator (Set α)} (hc : c.IsConvexGeometry) {t : ℕ}
    (ht : c.HasConvexDimAtMost t) {s : ℝ} (hs : 1 < s) :
    ∃ E : α → Set (EuclideanSpace ℝ (Fin t)),
      Injective E ∧
      (∀ x, Convex.IsEllipsoid (E x)) ∧
      (∀ x, closedBall (0 : EuclideanSpace ℝ (Fin t)) 1 ⊆ E x ∧
            E x ⊆ closedBall (0 : EuclideanSpace ℝ (Fin t)) s) ∧
      c = Convex.shapeHull E := by
  classical
  cases nonempty_fintype α
  by_cases ht0 : t = 0
  · subst ht0
    have hFam : c.closedSetFamily = {Set.univ} := Set.hasConvexDimAtMost_zero_iff.mp ht
    have hemp_univ : (∅ : Set α) = Set.univ := by
      have h0 : ∅ ∈ c.closedSetFamily := hc.closure_empty
      rwa [hFam, mem_singleton_iff] at h0
    have hEmpty : IsEmpty α := ⟨fun x ↦ notMem_empty x (hemp_univ.symm ▸ mem_univ x)⟩
    refine ⟨fun x ↦ hEmpty.elim x, fun x ↦ hEmpty.elim x, fun x ↦ hEmpty.elim x,
      fun x ↦ hEmpty.elim x, ?_⟩
    ext Y x
    exact hEmpty.elim x
  · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
    obtain ⟨L, hL⟩ := (c.hasConvexDimAtMost_iff_exists_linearOrder).mp ht
    choose rk hrk_inj hrk_le using fun j : Fin t ↦ rankBijection_of_linearOrder (L j)
    let n : ℕ := Fintype.card α
    let B : ℝ := (t : ℝ) + 1
    have hB_pos : 0 < B := by dsimp [B]; positivity
    have hB_ge_one : 1 ≤ B := by
      dsimp [B]
      have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      linarith
    let δ : ℝ := (s ^ 2 - 1) / (2 * B ^ (n + 1))
    have hs2_gt : 0 < s ^ 2 - 1 := by nlinarith
    have hδ_pos : 0 < δ := div_pos hs2_gt (mul_pos (by norm_num) (pow_pos hB_pos _))
    let a (x : α) (j : Fin t) : ℝ := Real.sqrt (1 + δ * B ^ (rk j x : ℕ))
    have ha_sq : ∀ (x : α) (j : Fin t), a x j ^ 2 = 1 + δ * B ^ (rk j x : ℕ) := fun x j ↦
      Real.sq_sqrt (by positivity)
    have ha_gt_one : ∀ (x : α) (j : Fin t), 1 < a x j := by
      intro x j
      have h1 : 1 < a x j ^ 2 := by
        rw [ha_sq]
        have hpow : 0 < δ * B ^ (rk j x : ℕ) := mul_pos hδ_pos (pow_pos hB_pos _)
        linarith
      nlinarith [Real.sqrt_nonneg (1 + δ * B ^ (rk j x : ℕ))]
    have ha_pos : ∀ (x : α) (j : Fin t), 0 < a x j := fun x j ↦ zero_lt_one.trans (ha_gt_one x j)
    have ha_lt_s : ∀ (x : α) (j : Fin t), a x j < s := by
      intro x j
      have hrk_lt : (rk j x : ℕ) ≤ n + 1 := by
        have hlt : (rk j x : ℕ) < n := (rk j x).isLt
        omega
      have hpow_le : B ^ (rk j x : ℕ) ≤ B ^ (n + 1) := pow_le_pow_right₀ hB_ge_one hrk_lt
      have hsq_lt : a x j ^ 2 < s ^ 2 := by
        rw [ha_sq]
        have hmul_le : δ * B ^ (rk j x : ℕ) ≤ (s ^ 2 - 1) / 2 := by
          calc
            δ * B ^ (rk j x : ℕ) ≤ δ * B ^ (n + 1) :=
              mul_le_mul_of_nonneg_left hpow_le hδ_pos.le
            _ = (s ^ 2 - 1) / 2 := by
              dsimp [δ]
              have hne : B ^ (n + 1) ≠ 0 := (pow_pos hB_pos _).ne'
              field_simp [hne]
        linarith
      nlinarith [ha_pos x j]
    let E (x : α) : Set (EuclideanSpace ℝ (Fin t)) :=
      (fun q ↦ diagScaleLinearEquiv (a x) (fun j ↦ (ha_pos x j).ne') q + 0) ''
        closedBall (0 : EuclideanSpace ℝ (Fin t)) 1
    have hE_ell : ∀ x, Convex.IsEllipsoid (E x) := fun x ↦
      (Convex.isEllipsoid_iff_exists_linearEquiv_add).mpr
        ⟨diagScaleLinearEquiv (a x) (fun j ↦ (ha_pos x j).ne'), 0, rfl⟩
    have hE_eq : ∀ x, E x =
        {p : EuclideanSpace ℝ (Fin t) | ∑ j : Fin t, (p.ofLp j / a x j) ^ 2 ≤ 1} :=
      fun x ↦ diagEllipsoid_eq_setOf (a x) (ha_pos x)
    have hnorm_ball : ∀ (r : ℝ) (_ : 0 ≤ r) (p : EuclideanSpace ℝ (Fin t)),
        p ∈ closedBall (0 : EuclideanSpace ℝ (Fin t)) r ↔
          ∑ j : Fin t, p.ofLp j ^ 2 ≤ r ^ 2 := by
      intro r hr p
      rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      have hsq : (∑ j : Fin t, ‖p.ofLp j‖ ^ 2) = ∑ j : Fin t, p.ofLp j ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
      rw [hsq]
      exact (Real.sqrt_le_iff).trans ⟨fun h ↦ h.2, fun h ↦ ⟨hr, h⟩⟩
    have hE_sand : ∀ x,
        closedBall (0 : EuclideanSpace ℝ (Fin t)) 1 ⊆ E x ∧
        E x ⊆ closedBall (0 : EuclideanSpace ℝ (Fin t)) s := by
      intro x
      rw [hE_eq x]
      refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
      · rw [hnorm_ball 1 zero_le_one, one_pow] at hp
        refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) hp
        have ha1 : 1 ≤ a x j ^ 2 := by nlinarith [ha_gt_one x j]
        rw [div_pow]
        exact div_le_self (sq_nonneg _) ha1
      · rw [hnorm_ball s (zero_le_one.trans hs.le)]
        have hle : ∑ j : Fin t, p.ofLp j ^ 2 ≤ s ^ 2 * ∑ j : Fin t, (p.ofLp j / a x j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hpos_sq : 0 < a x j ^ 2 := sq_pos_of_pos (ha_pos x j)
          have has_sq : a x j ^ 2 ≤ s ^ 2 := by nlinarith [ha_lt_s x j, ha_pos x j]
          rw [div_pow, mul_div, le_div_iff₀ hpos_sq]
          nlinarith [sq_nonneg (p.ofLp j)]
        exact hle.trans (mul_le_of_le_one_right (by positivity) hp)
    have hEq_hull : c = Convex.shapeHull E := by
      ext Y x
      rcases Y.eq_empty_or_nonempty with rfl | hYne
      · rw [hc.closure_empty, Convex.shapeHull_empty_of_nonempty (fun z ↦ (hE_ell z).nonempty)]
      · rw [Convex.mem_shapeHull_iff]
        have hcx_iff : x ∈ c Y ↔ ∀ i : Fin t, ∃ y ∈ Y, (rk i x : ℕ) ≤ (rk i y : ℕ) := by
          rw [hL Y, mem_iInter]
          exact forall_congr' fun i ↦ exists_congr fun y ↦ and_congr_right fun _ ↦ hrk_le i x y
        rw [hcx_iff]
        constructor
        · intro hall
          by_cases hxY : x ∈ Y
          · exact (subset_biUnion_of_mem hxY).trans (subset_convexHull ℝ _)
          · -- Strict coordinate dominance `rk i x + 1 ≤ rk i (y_i)` for each `i : Fin t`.
            have hstrict : ∀ i : Fin t, ∃ y ∈ Y, (rk i x : ℕ) + 1 ≤ (rk i y : ℕ) := by
              intro i
              obtain ⟨y, hyY, hle⟩ := hall i
              have hyx : y ≠ x := fun hEq ↦ hxY (hEq ▸ hyY)
              have hne_rk : (rk i x : ℕ) ≠ (rk i y : ℕ) :=
                fun hEq ↦ hyx.symm (hrk_inj i (Fin.ext hEq))
              exact ⟨y, hyY, by omega⟩
            choose y hyY hrk_y using hstrict
            set U : Set (EuclideanSpace ℝ (Fin t)) := ⋃ z ∈ Y, E z
            set C : Set (EuclideanSpace ℝ (Fin t)) := convexHull ℝ U
            have hU_comp : IsCompact U :=
              Y.toFinite.isCompact_biUnion fun z _ ↦ (hE_ell z).isConvexBody.isCompact
            have hC_closed : _root_.IsClosed C := (hU_comp.convexHull (𝕜 := ℝ)).isClosed
            intro p hpEx
            by_contra hpC
            obtain ⟨f, α_sep, hfC, hfp⟩ :=
              geometric_hahn_banach_closed_point (convex_convexHull ℝ U) hC_closed hpC
            obtain ⟨y₀, hy₀Y⟩ := hYne
            have h0_mem : (0 : EuclideanSpace ℝ (Fin t)) ∈ C :=
              subset_convexHull ℝ U (mem_biUnion hy₀Y
                ((hE_sand y₀).1 (mem_closedBall_self zero_le_one)))
            have hfp_pos : 0 < f p := by
              have hf0 : f 0 < α_sep := hfC 0 h0_mem
              rw [map_zero] at hf0
              exact hf0.trans hfp
            let u (j : Fin t) : ℝ := f (EuclideanSpace.single j 1)
            have hf_apply : ∀ z : EuclideanSpace ℝ (Fin t),
                f z = ∑ j : Fin t, z.ofLp j * u j := by
              intro z
              have hz_sum : z = ∑ j : Fin t, z.ofLp j • EuclideanSpace.single j 1 := by
                ext j
                simp [Finset.sum_apply, Pi.single_apply]
              conv_lhs => rw [hz_sum]
              rw [map_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by simp [u]
            -- Upper bound `f(p)^2 ≤ ∑_j a_j(x)^2 u_j^2` via Cauchy–Schwarz on `p ∈ E x`.
            have hfp_sq_le : f p ^ 2 ≤ ∑ j : Fin t, a x j ^ 2 * u j ^ 2 := by
              have hp_set : ∑ j : Fin t, (p.ofLp j / a x j) ^ 2 ≤ 1 := by
                rwa [hE_eq x] at hpEx
              have hf_rw : f p = ∑ j : Fin t, (p.ofLp j / a x j) * (a x j * u j) := by
                rw [hf_apply p]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                field_simp [(ha_pos x j).ne']
              rw [hf_rw]
              have hcs := cauchy_schwarz_fin (fun j ↦ p.ofLp j / a x j) (fun j ↦ a x j * u j)
              have hnonneg : 0 ≤ ∑ j : Fin t, (a x j * u j) ^ 2 :=
                Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
              have hrhs_eq : (∑ j : Fin t, (a x j * u j) ^ 2) =
                  ∑ j : Fin t, a x j ^ 2 * u j ^ 2 :=
                Finset.sum_congr rfl fun j _ ↦ mul_pow _ _ 2
              calc
                (∑ j : Fin t, (p.ofLp j / a x j) * (a x j * u j)) ^ 2
                    ≤ (∑ j : Fin t, (p.ofLp j / a x j) ^ 2) *
                        ∑ j : Fin t, (a x j * u j) ^ 2 := hcs
                _ ≤ 1 * ∑ j : Fin t, (a x j * u j) ^ 2 :=
                    mul_le_mul_of_nonneg_right hp_set hnonneg
                _ = ∑ j : Fin t, a x j ^ 2 * u j ^ 2 := by rw [one_mul, hrhs_eq]
            have hsum_ax_pos : 0 < ∑ j : Fin t, a x j ^ 2 * u j ^ 2 :=
              lt_of_lt_of_le (sq_pos_of_pos hfp_pos) hfp_sq_le
            have hu_ne : ∃ j : Fin t, u j ^ 2 ≠ 0 := by
              by_contra! hall0
              have h0sum : (∑ j : Fin t, a x j ^ 2 * u j ^ 2) = 0 := by
                simp [hall0]
              linarith
            -- Support point in `E (y i)` yields `∑ B^(rk_j (y i)) u_j^2 < ∑ B^(rk_j x) u_j^2`.
            have hdom : ∀ i : Fin t,
                (∑ j : Fin t, B ^ (rk j (y i) : ℕ) * u j ^ 2) <
                  ∑ j : Fin t, B ^ (rk j x : ℕ) * u j ^ 2 := by
              intro i
              obtain ⟨j₀, hj₀⟩ := hu_ne
              have hSi_sq_pos : 0 < ∑ j : Fin t, a (y i) j ^ 2 * u j ^ 2 := by
                refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
                  ⟨j₀, Finset.mem_univ j₀, mul_pos (sq_pos_of_pos (ha_pos (y i) j₀)) ?_⟩
                exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm hj₀)
              set S_i : ℝ := Real.sqrt (∑ j : Fin t, a (y i) j ^ 2 * u j ^ 2)
              have hSi_pos : 0 < S_i := Real.sqrt_pos.mpr hSi_sq_pos
              let z : EuclideanSpace ℝ (Fin t) :=
                (WithLp.equiv 2 (Fin t → ℝ)).symm fun j ↦ a (y i) j ^ 2 * u j / S_i
              have hz_mem_E : z ∈ E (y i) := by
                rw [hE_eq (y i), mem_ofPred_eq]
                have hcalc : (∑ j : Fin t, (z.ofLp j / a (y i) j) ^ 2) =
                    (∑ j : Fin t, a (y i) j ^ 2 * u j ^ 2) / S_i ^ 2 := by
                  rw [Finset.sum_div]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  dsimp [z]
                  have hne_a : a (y i) j ≠ 0 := (ha_pos (y i) j).ne'
                  have hne_S : S_i ≠ 0 := hSi_pos.ne'
                  field_simp [hne_a, hne_S]
                rw [hcalc, Real.sq_sqrt hSi_sq_pos.le, div_self hSi_sq_pos.ne']
              have hz_mem_C : z ∈ C := subset_convexHull ℝ U (mem_biUnion (hyY i) hz_mem_E)
              have hfz_eq : f z = S_i := by
                rw [hf_apply z]
                have h1 : (∑ j : Fin t, z.ofLp j * u j) =
                    (∑ j : Fin t, a (y i) j ^ 2 * u j ^ 2) / S_i := by
                  rw [Finset.sum_div]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  dsimp [z]
                  ring
                rw [h1]
                have hsq_S : ∑ j : Fin t, a (y i) j ^ 2 * u j ^ 2 = S_i ^ 2 :=
                  (Real.sq_sqrt hSi_sq_pos.le).symm
                rw [hsq_S, sq, mul_div_cancel_right₀ _ hSi_pos.ne']
              have hSi_lt_fp : S_i < f p := hfz_eq ▸ (hfC z hz_mem_C).trans hfp
              have hSi_sq_lt : S_i ^ 2 < f p ^ 2 := by nlinarith
              have hsum_lt :
                  (∑ j : Fin t, a (y i) j ^ 2 * u j ^ 2) <
                    ∑ j : Fin t, a x j ^ 2 * u j ^ 2 := by
                rw [← Real.sq_sqrt hSi_sq_pos.le]
                exact hSi_sq_lt.trans_le hfp_sq_le
              have hexp : ∀ w : α,
                  (∑ j : Fin t, a w j ^ 2 * u j ^ 2) =
                    (∑ j : Fin t, u j ^ 2) + δ * ∑ j : Fin t, B ^ (rk j w : ℕ) * u j ^ 2 := by
                intro w
                calc
                  ∑ j : Fin t, a w j ^ 2 * u j ^ 2
                      = ∑ j : Fin t, (u j ^ 2 + δ * (B ^ (rk j w : ℕ) * u j ^ 2)) :=
                    Finset.sum_congr rfl fun j _ ↦ by rw [ha_sq w j]; ring
                  _ = (∑ j : Fin t, u j ^ 2) +
                        ∑ j : Fin t, δ * (B ^ (rk j w : ℕ) * u j ^ 2) := Finset.sum_add_distrib
                  _ = (∑ j : Fin t, u j ^ 2) +
                        δ * ∑ j : Fin t, B ^ (rk j w : ℕ) * u j ^ 2 := by rw [← Finset.mul_sum]
              rw [hexp (y i), hexp x] at hsum_lt
              have hmul_lt : δ * (∑ j : Fin t, B ^ (rk j (y i) : ℕ) * u j ^ 2) <
                  δ * (∑ j : Fin t, B ^ (rk j x : ℕ) * u j ^ 2) := by linarith
              exact lt_of_mul_lt_mul_left hmul_lt hδ_pos.le
            -- Pick `k* : Fin t` maximizing `B^(rk_{k*} x) * u_{k*}^2` for contradiction.
            have huniv_ne : (Finset.univ : Finset (Fin t)).Nonempty :=
              ⟨⟨0, ht1⟩, Finset.mem_univ _⟩
            obtain ⟨k_max, _, hk_max⟩ :=
              Finset.exists_max_image Finset.univ (fun j ↦ B ^ (rk j x : ℕ) * u j ^ 2) huniv_ne
            have hsum_le_t :
                (∑ j : Fin t, B ^ (rk j x : ℕ) * u j ^ 2) ≤
                  (t : ℝ) * (B ^ (rk k_max x : ℕ) * u k_max ^ 2) := by
              calc
                ∑ j : Fin t, B ^ (rk j x : ℕ) * u j ^ 2
                    ≤ ∑ _ : Fin t, (B ^ (rk k_max x : ℕ) * u k_max ^ 2) :=
                  Finset.sum_le_sum fun j _ ↦ hk_max j (Finset.mem_univ j)
                _ = (t : ℝ) * (B ^ (rk k_max x : ℕ) * u k_max ^ 2) := by simp
            have hterm_pos : 0 < B ^ (rk k_max x : ℕ) * u k_max ^ 2 := by
              obtain ⟨j₀, hj₀⟩ := hu_ne
              have hj₀_pos : 0 < B ^ (rk j₀ x : ℕ) * u j₀ ^ 2 :=
                mul_pos (pow_pos hB_pos _) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hj₀))
              exact lt_of_lt_of_le hj₀_pos (hk_max j₀ (Finset.mem_univ j₀))
            have huk_pos : 0 < u k_max ^ 2 := by
              by_contra hle0
              have h0 : u k_max ^ 2 = 0 := le_antisymm (not_lt.mp hle0) (sq_nonneg _)
              rw [h0, mul_zero] at hterm_pos
              exact lt_irrefl 0 hterm_pos
            have hstep_B :
                (t : ℝ) * (B ^ (rk k_max x : ℕ) * u k_max ^ 2) <
                  B ^ ((rk k_max x : ℕ) + 1) * u k_max ^ 2 := by
              have htB : (t : ℝ) < B := by dsimp [B]; linarith
              calc
                (t : ℝ) * (B ^ (rk k_max x : ℕ) * u k_max ^ 2)
                    < B * (B ^ (rk k_max x : ℕ) * u k_max ^ 2) :=
                      mul_lt_mul_of_pos_right htB hterm_pos
                _ = B ^ ((rk k_max x : ℕ) + 1) * u k_max ^ 2 := by ring
            have hrk_pow :
                B ^ ((rk k_max x : ℕ) + 1) * u k_max ^ 2 ≤
                  B ^ (rk k_max (y k_max) : ℕ) * u k_max ^ 2 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB_ge_one (hrk_y k_max)) huk_pos.le
            have hsingle_le_sum :
                B ^ (rk k_max (y k_max) : ℕ) * u k_max ^ 2 ≤
                  ∑ j : Fin t, B ^ (rk j (y k_max) : ℕ) * u j ^ 2 :=
              Finset.single_le_sum (f := fun j ↦ B ^ (rk j (y k_max) : ℕ) * u j ^ 2)
                (fun j _ ↦ mul_nonneg (pow_pos hB_pos _).le (sq_nonneg _))
                (Finset.mem_univ k_max)
            have hcontra := hdom k_max
            linarith
        · -- Direction `E x ⊆ convexHull ℝ (⋃ y ∈ Y, E y) → ∀ i, ∃ y ∈ Y, rk i x ≤ rk i y`
          intro hsub i
          by_contra! hlt_all
          obtain ⟨y₀, hy₀Y⟩ := hYne
          have hrkx_pos : 1 ≤ (rk i x : ℕ) := by
            have := hlt_all y₀ hy₀Y
            omega
          let m : ℕ := (rk i x : ℕ) - 1
          let c_star : ℝ := Real.sqrt (1 + δ * B ^ m)
          have hc_lt_ax : c_star < a x i := by
            dsimp [c_star, a]
            refine Real.sqrt_lt_sqrt (by positivity) ?_
            have hm_lt : m < (rk i x : ℕ) := by omega
            have hB_gt_one : 1 < B := by
              dsimp [B]
              have ht_ge_one : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht1
              linarith
            have hpow_lt : B ^ m < B ^ (rk i x : ℕ) := pow_lt_pow_right₀ hB_gt_one hm_lt
            nlinarith
          let H : Set (EuclideanSpace ℝ (Fin t)) := {z | z.ofLp i ≤ c_star}
          have hH_conv : Convex ℝ H := by
            intro z₁ hz₁ z₂ hz₂ u₁ u₂ hu₁ hu₂ hu12
            have hz₁' : z₁.ofLp i ≤ c_star := hz₁
            have hz₂' : z₂.ofLp i ≤ c_star := hz₂
            have h1 : u₁ * z₁.ofLp i ≤ u₁ * c_star := mul_le_mul_of_nonneg_left hz₁' hu₁
            have h2 : u₂ * z₂.ofLp i ≤ u₂ * c_star := mul_le_mul_of_nonneg_left hz₂' hu₂
            change (u₁ • z₁ + u₂ • z₂).ofLp i ≤ c_star
            simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul]
            calc
              u₁ * z₁.ofLp i + u₂ * z₂.ofLp i ≤ u₁ * c_star + u₂ * c_star := add_le_add h1 h2
              _ = (u₁ + u₂) * c_star := by ring
              _ = c_star := by rw [hu12, one_mul]
          have hU_sub_H : (⋃ y ∈ Y, E y) ⊆ H := by
            refine iUnion₂_subset fun y hyY z hz ↦ ?_
            rw [hE_eq y, mem_ofPred_eq] at hz
            have hterm : (z.ofLp i / a y i) ^ 2 ≤ 1 := by
              refine le_trans ?_ hz
              exact Finset.single_le_sum (f := fun j ↦ (z.ofLp j / a y j) ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
            have hzi_le_ay : z.ofLp i ≤ a y i := by
              have hdiv_le : z.ofLp i / a y i ≤ 1 := by
                nlinarith [sq_nonneg (z.ofLp i / a y i - 1)]
              exact (div_le_one (ha_pos y i)).mp hdiv_le
            have hay_le_c : a y i ≤ c_star := by
              dsimp [a, c_star]
              refine Real.sqrt_le_sqrt ?_
              have hrk_le_m : (rk i y : ℕ) ≤ m := by
                have := hlt_all y hyY
                omega
              have hpow_le : B ^ (rk i y : ℕ) ≤ B ^ m := pow_le_pow_right₀ hB_ge_one hrk_le_m
              nlinarith
            exact hzi_le_ay.trans hay_le_c
          have hC_sub_H : convexHull ℝ (⋃ y ∈ Y, E y) ⊆ H := convexHull_min hU_sub_H hH_conv
          let p_i : EuclideanSpace ℝ (Fin t) := a x i • EuclideanSpace.single i 1
          have hpi_Ex : p_i ∈ E x := by
            rw [hE_eq x, mem_ofPred_eq]
            have hsum_eq : (∑ j : Fin t, (p_i.ofLp j / a x j) ^ 2) = 1 := by
              rw [Finset.sum_eq_single i]
              · simp [p_i, div_self (ha_pos x i).ne']
              · intro j _ hji
                simp [p_i, hji]
              · intro hi
                exact False.elim (hi (Finset.mem_univ i))
            rw [hsum_eq]
          have hpi_H : p_i ∈ H := hC_sub_H (hsub hpi_Ex)
          have hpi_coord : p_i.ofLp i = a x i := by simp [p_i]
          change p_i.ofLp i ≤ c_star at hpi_H
          linarith
    have hinj : Injective E := Convex.injective_of_isConvexGeometry_shapeHull (hEq_hull ▸ hc)
    exact ⟨E, hinj, hE_ell, hE_sand, hEq_hull⟩

/-- Every finite convex geometry `c` of convex dimension at most `t` is represented by ellipsoids
in `ℝ^t` (Kincses, 2017). -/
theorem IsConvexGeometry.isRepresentedByEllipsoidsIn_of_hasConvexDimAtMost {α : Type*} [Finite α]
    {c : ClosureOperator (Set α)} (hc : c.IsConvexGeometry) {t : ℕ}
    (ht : c.HasConvexDimAtMost t) : c.IsRepresentedByEllipsoidsIn t := by
  obtain ⟨E, hinj, hell, _, hEq⟩ := hc.exists_ellipsoids_close_to_unitBall ht (s := 2) (by norm_num)
  exact ⟨E, hinj, hell, hEq⟩

/-- Every finite convex geometry `c` is represented by ellipsoids in `ℝ^(c.convexDim)`. -/
theorem IsConvexGeometry.isRepresentedByEllipsoidsIn_convexDim {α : Type*} [Finite α]
    {c : ClosureOperator (Set α)} (hc : c.IsConvexGeometry) :
    c.IsRepresentedByEllipsoidsIn c.convexDim :=
  hc.isRepresentedByEllipsoidsIn_of_hasConvexDimAtMost hc.hasConvexDimAtMost_convexDim

/-- Every finite convex geometry on a nonempty ground set is represented by ellipsoids in some
`ℝ^t` (`t ≥ 1`). -/
theorem IsConvexGeometry.isRepresentedByEllipsoids {α : Type*} [Finite α] [Nonempty α]
    {c : ClosureOperator (Set α)} (hc : c.IsConvexGeometry) :
    c.IsRepresentedByEllipsoids :=
  ⟨c.convexDim, hc.one_le_convexDim, hc.isRepresentedByEllipsoidsIn_convexDim⟩

end KincsesTheorem

end ClosureOperator

namespace Order

/-! ### Every Finite Poset Is an Ellipsoid Order -/

section FinitePosetEllipsoidOrder

/-- **Universal Ellipsoid-Order Theorem for Finite Posets** (Adaricheva, Agarwal, and Nevo, 2023):
every finite partially ordered set `(P, ≤)` is an ellipsoid order. -/
theorem isEllipsoidOrder_of_finite (P : Type*) [PartialOrder P] [Finite P] :
    PaperLib.Order.IsEllipsoidOrder P := by
  by_cases hne : Nonempty P
  · have hc : (downClosure P).IsConvexGeometry := isConvexGeometry_downClosure P
    have hrep : (downClosure P).IsRepresentedByEllipsoids := hc.isRepresentedByEllipsoids
    have hji : PaperLib.Order.IsEllipsoidOrder {S : (downClosure P).Closeds // SupIrred S} :=
      hc.isEllipsoidOrder_supIrred_of_ellipsoids hrep
    exact (PaperLib.OrderIso.isEllipsoidOrder_iff (downClosureSupIrredOrderIso P)).mpr hji
  · rw [not_nonempty_iff] at hne
    exact ⟨1, le_rfl, fun x ↦ hne.elim x, fun x ↦ hne.elim x, fun x ↦ hne.elim x⟩

end FinitePosetEllipsoidOrder

end Order
