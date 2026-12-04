/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import PaperLib.Optimization.Multiobjective.Simplicial

import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Compactness Existence and Extreme-Point Efficiency in Multiobjective Linear Optimization

This module establishes compactness-based existence of Geoffrion-proper and Pareto-efficient
solutions, the Bauer extreme-point principle on nonempty compact sets in Hausdorff locally convex
topological vector spaces, the Evans–Steuer extreme-point Pareto efficiency theorem for continuous
linear criteria and bounded matrix polyhedra, the characterization of the extreme points of the
standard probability simplex `stdSimplexSet n`, and sharpness witnesses:

- **Yu–Benson compactness existence**: nonemptiness of Geoffrion-proper and Pareto-efficient
  solution sets whenever `S.Nonempty` and `IsCompact (J '' S)` (or `IsCompact S` with coordinatewise
  continuous objectives), together with vector-maximization (`-J`) corollaries.
- **Bauer extreme-point principle in Hausdorff LCTVS**: every continuous linear functional
  `l : E →L[ℝ] ℝ` attains both its maximum and its minimum over any nonempty compact subset
  `S : Set E` at an extreme point in `S.extremePoints ℝ`, without convexity or finite-dimensionality
  assumptions on `S` or `E`.
- **Evans–Steuer extreme-point Pareto efficiency & simplex vertices**: existence of Geoffrion-proper
  and Pareto-efficient extreme points for finite families of continuous linear functionals on
  nonempty compact sets in Hausdorff LCTVS, specializations to nonempty bounded polyhedra
  `A.matrixPolyhedron b`, identification of `(stdSimplexSet n).extremePoints ℝ` with the canonical
  basis vectors `Pi.single j 1`, and existence of a Pareto-efficient canonical basis vector for any
  multiobjective linear program over `stdSimplexSet n` (`[NeZero n]`).
- **Sharpness counterexample & private benchmark witness**: an unbounded pointed matrix polyhedron
  on `Fin 2 → ℝ` with nonempty feasible and extreme-point sets whose Pareto set is empty, paired
  with a private non-degenerate bounded polyhedron witness on `Fin 2 → ℝ`.

## Main results

- `PaperLib.Multiobjective.exists_isGeoffrionProperlyEfficient_of_isCompact_image`,
  `PaperLib.Multiobjective.exists_isEfficient_of_isCompact_image`,
  `PaperLib.Multiobjective.paretoSet_nonempty_of_isCompact_image`,
  `PaperLib.Multiobjective.exists_isGeoffrionProperlyEfficient_of_isCompact`,
  `PaperLib.Multiobjective.exists_isEfficient_of_isCompact`,
  `PaperLib.Multiobjective.paretoSet_nonempty_of_isCompact`,
  `PaperLib.Multiobjective.exists_isEfficient_neg_of_isCompact_image`,
  `PaperLib.Multiobjective.exists_isEfficient_neg_of_isCompact`.
- `PaperLib.Multiobjective.exists_mem_extremePoints_isMaxOn_of_isCompact`,
  `PaperLib.Multiobjective.exists_mem_extremePoints_isMinOn_of_isCompact`.
- `PaperLib.Multiobjective.exists_mem_extremePoints_isGeoffrionProperlyEfficient_of_isCompact`,
  `PaperLib.Multiobjective.exists_mem_extremePoints_isEfficient_of_isCompact`,
  `PaperLib.Multiobjective.exists_mem_extremePoints_isEfficient_neg_of_isCompact`,
  `PaperLib.Multiobjective.isCompact_matrixPolyhedron_of_isBounded`,
  `PaperLib.Multiobjective.exists_mem_extremePoints_matrixPolyhedron_isGeoffrionProperlyEfficient`,
  `PaperLib.Multiobjective.exists_mem_extremePoints_matrixPolyhedron_isEfficient`,
  `PaperLib.Multiobjective.exists_mem_extremePoints_matrixPolyhedron_isEfficient_neg`,
  `PaperLib.Multiobjective.convexHull_range_single_eq_stdSimplexSet`,
  `PaperLib.Multiobjective.extremePoints_stdSimplexSet`,
  `PaperLib.Multiobjective.exists_single_isGeoffrionProperlyEfficient_stdSimplexSet`,
  `PaperLib.Multiobjective.exists_single_isEfficient_stdSimplexSet`,
  `PaperLib.Multiobjective.exists_single_isEfficient_neg_stdSimplexSet`,
  `PaperLib.Multiobjective.paretoSet_stdSimplexSet_nonempty`,
  `PaperLib.Multiobjective.paretoSet_neg_stdSimplexSet_nonempty`.
- `PaperLib.Multiobjective.exists_nonempty_matrixPolyhedron_paretoSet_eq_empty`.

## References

- A. M. Geoffrion, *Proper efficiency and the theory of vector maximization*, J. Math. Anal. Appl.
  **22** (1968), 618–630, DOI: `10.1016/0022-247x(68)90201-1`.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI: `10.1515/9781400873173`.
- J. P. Evans, R. E. Steuer, *A revised simplex method for linear multiple objective programs*,
  Math. Program. **5** (1973), 54–72, DOI: `10.1007/bf01580111`.
- P. L. Yu, *Cone convexity, cone extreme points, and nondominated solutions in decision problems
  with multiobjectives*, J. Optim. Theory Appl. **14** (1974), 319–377,
  DOI: `10.1007/bf00932614`.
- K. Miettinen, *Nonlinear Multiobjective Optimization*, Springer, 1998,
  DOI: `10.1007/978-1-4615-5563-6`.
-/

public section

open Multiobjective

namespace PaperLib.Multiobjective

open scoped Matrix

/-! ### 1. Yu–Benson compactness existence of Pareto-efficient solutions -/

section YuBensonExistence

section CompactImage

variable {U ι : Type*} [Finite ι] {S : Set U} {J : U → ι → ℝ}

/-- **Yu–Benson compactness existence (Geoffrion proper efficiency)**: if `S` is nonempty and the
criterion image `J '' S` is compact in `ι → ℝ` (`[Finite ι]`), then `S` admits a Geoffrion properly
efficient decision for `J`. -/
theorem exists_isGeoffrionProperlyEfficient_of_isCompact_image
    (hS : S.Nonempty) (hcomp : IsCompact (J '' S)) :
    ∃ uStar ∈ S, IsGeoffrionProperlyEfficient S J uStar := by
  let _ := Fintype.ofFinite ι
  have hcont : Continuous (fun y : ι → ℝ ↦ ∑ i, y i) := by fun_prop
  obtain ⟨_, ⟨uStar, huStar, rfl⟩, hmin⟩ :=
    hcomp.exists_isMinOn (hS.image J) hcont.continuousOn
  refine ⟨uStar, huStar, isGeoffrionProperlyEfficient_of_isMinOn_weightedObj
    (w := fun _ ↦ 1) huStar (fun _ ↦ zero_lt_one) (isMinOn_iff.mpr fun u hu ↦ ?_)⟩
  simpa only [weightedObj_apply, one_mul] using
    isMinOn_iff.mp hmin (J u) (Set.mem_image_of_mem J hu)

/-- **Yu–Benson compactness existence**: if `S` is nonempty and the criterion image `J '' S` is
compact in `ι → ℝ` (`[Finite ι]`), then `S` admits a Pareto-efficient decision for `J`. -/
theorem exists_isEfficient_of_isCompact_image
    (hS : S.Nonempty) (hcomp : IsCompact (J '' S)) :
    ∃ uStar ∈ S, IsEfficient S J uStar := by
  obtain ⟨uStar, huStar, hG⟩ := exists_isGeoffrionProperlyEfficient_of_isCompact_image hS hcomp
  exact ⟨uStar, huStar, hG.isEfficient⟩

/-- Under `S.Nonempty` and `IsCompact (J '' S)` (`[Finite ι]`), the Pareto set `paretoSet S J` is
nonempty. -/
theorem paretoSet_nonempty_of_isCompact_image
    (hS : S.Nonempty) (hcomp : IsCompact (J '' S)) :
    (paretoSet S J).Nonempty := by
  obtain ⟨uStar, _, heff⟩ := exists_isEfficient_of_isCompact_image hS hcomp
  exact ⟨uStar, mem_paretoSet_iff.mpr heff⟩

/-- **Yu–Benson compactness existence (vector maximization)**: if `S` is nonempty and `J '' S` is
compact (`[Finite ι]`), then `S` admits a Pareto-efficient decision for `-J`. -/
theorem exists_isEfficient_neg_of_isCompact_image
    (hS : S.Nonempty) (hcomp : IsCompact (J '' S)) :
    ∃ uStar ∈ S, IsEfficient S (-J) uStar := by
  have hneg : IsCompact ((-J) '' S) := by
    rw [show (-J) = (fun y : ι → ℝ ↦ -y) ∘ J from rfl, Set.image_comp]
    exact hcomp.image continuous_neg
  exact exists_isEfficient_of_isCompact_image hS hneg

/-- Under `S.Nonempty` and `IsCompact (J '' S)` (`[Finite ι]`), the vector-maximization Pareto set
`paretoSet S (-J)` is nonempty. -/
theorem paretoSet_neg_nonempty_of_isCompact_image
    (hS : S.Nonempty) (hcomp : IsCompact (J '' S)) :
    (paretoSet S (-J)).Nonempty := by
  obtain ⟨uStar, _, heff⟩ := exists_isEfficient_neg_of_isCompact_image hS hcomp
  exact ⟨uStar, mem_paretoSet_iff.mpr heff⟩

end CompactImage

section CompactDomain

variable {U ι : Type*} [TopologicalSpace U] [Finite ι] {S : Set U} {J : U → ι → ℝ}

/-- If `S` is nonempty and compact and each criterion `u ↦ J u i` (`[Finite ι]`) is continuous on
`S`, then `S` admits a Geoffrion properly efficient decision for `J`. -/
theorem exists_isGeoffrionProperlyEfficient_of_isCompact
    (hcomp : IsCompact S) (hS : S.Nonempty) (hcont : ∀ i, ContinuousOn (fun u ↦ J u i) S) :
    ∃ uStar ∈ S, IsGeoffrionProperlyEfficient S J uStar :=
  exists_isGeoffrionProperlyEfficient_of_isCompact_image hS
    (hcomp.image_of_continuousOn (continuousOn_pi.mpr hcont))

/-- If `S` is nonempty and compact and each criterion `u ↦ J u i` (`[Finite ι]`) is continuous on
`S`, then `S` admits a Pareto-efficient decision for `J`. -/
theorem exists_isEfficient_of_isCompact
    (hcomp : IsCompact S) (hS : S.Nonempty) (hcont : ∀ i, ContinuousOn (fun u ↦ J u i) S) :
    ∃ uStar ∈ S, IsEfficient S J uStar :=
  exists_isEfficient_of_isCompact_image hS
    (hcomp.image_of_continuousOn (continuousOn_pi.mpr hcont))

/-- If `S` is nonempty and compact and each criterion `u ↦ J u i` (`[Finite ι]`) is continuous on
`S`, then `paretoSet S J` is nonempty. -/
theorem paretoSet_nonempty_of_isCompact
    (hcomp : IsCompact S) (hS : S.Nonempty) (hcont : ∀ i, ContinuousOn (fun u ↦ J u i) S) :
    (paretoSet S J).Nonempty :=
  paretoSet_nonempty_of_isCompact_image hS
    (hcomp.image_of_continuousOn (continuousOn_pi.mpr hcont))

/-- Vector-maximization form of compactness existence: if `S` is nonempty and compact and each
`u ↦ J u i` (`[Finite ι]`) is continuous on `S`, then `S` admits a Pareto-efficient decision for
`-J`. -/
theorem exists_isEfficient_neg_of_isCompact
    (hcomp : IsCompact S) (hS : S.Nonempty) (hcont : ∀ i, ContinuousOn (fun u ↦ J u i) S) :
    ∃ uStar ∈ S, IsEfficient S (-J) uStar :=
  exists_isEfficient_neg_of_isCompact_image hS
    (hcomp.image_of_continuousOn (continuousOn_pi.mpr hcont))

/-- Vector-maximization Pareto-set nonemptiness on a nonempty compact domain `S` under
coordinatewise continuity of `J` (`[Finite ι]`). -/
theorem paretoSet_neg_nonempty_of_isCompact
    (hcomp : IsCompact S) (hS : S.Nonempty) (hcont : ∀ i, ContinuousOn (fun u ↦ J u i) S) :
    (paretoSet S (-J)).Nonempty :=
  paretoSet_neg_nonempty_of_isCompact_image hS
    (hcomp.image_of_continuousOn (continuousOn_pi.mpr hcont))

end CompactDomain

end YuBensonExistence

/-! ### 2. Bauer extreme-point principle in Hausdorff LCTVS -/

section BauerExtremePrinciple

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {S : Set E}

/-- **Bauer extreme-point maximization principle**: in any Hausdorff locally convex real
topological vector space, every continuous linear functional `l : E →L[ℝ] ℝ` attains its maximum
over a nonempty compact set `S` at an extreme point of `S`. -/
theorem exists_mem_extremePoints_isMaxOn_of_isCompact
    (hcomp : IsCompact S) (hne : S.Nonempty) (l : E →L[ℝ] ℝ) :
    ∃ x ∈ S.extremePoints ℝ, IsMaxOn l S x := by
  have hexp : IsExposed ℝ S {y ∈ S | ∀ z ∈ S, l z ≤ l y} := fun _ ↦ ⟨l, rfl⟩
  obtain ⟨z, hzS, hzmax⟩ := hcomp.exists_isMaxOn hne l.continuous.continuousOn
  obtain ⟨x, hx⟩ := (hexp.isCompact hcomp).extremePoints_nonempty ⟨z, hzS, hzmax⟩
  exact ⟨x, hexp.isExtreme.extremePoints_subset_extremePoints hx, hx.1.2⟩

/-- **Bauer extreme-point minimization principle**: in any Hausdorff locally convex real
topological vector space, every continuous linear functional `l : E →L[ℝ] ℝ` attains its minimum
over a nonempty compact set `S` at an extreme point of `S`. -/
theorem exists_mem_extremePoints_isMinOn_of_isCompact
    (hcomp : IsCompact S) (hne : S.Nonempty) (l : E →L[ℝ] ℝ) :
    ∃ x ∈ S.extremePoints ℝ, IsMinOn l S x := by
  obtain ⟨x, hx, hmax⟩ := exists_mem_extremePoints_isMaxOn_of_isCompact hcomp hne (-l)
  exact ⟨x, hx, isMinOn_iff.mpr fun y hy ↦ neg_le_neg_iff.mp (isMaxOn_iff.mp hmax y hy)⟩

end BauerExtremePrinciple

/-! ### 3. Evans–Steuer extreme-point Pareto efficiency & simplex extreme points -/

section EvansSteuerExtremePoint

section LocallyConvex

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [Finite ι] {S : Set E}

/-- **Evans–Steuer extreme-point theorem (Geoffrion proper efficiency in Hausdorff LCTVS)**: for
any finite family of continuous linear functionals `c : ι → E →L[ℝ] ℝ` (`[Finite ι]`) on a nonempty
compact set `S`, at least one extreme point of `S` is Geoffrion properly efficient for
`fun y i ↦ c i y`. -/
theorem exists_mem_extremePoints_isGeoffrionProperlyEfficient_of_isCompact
    (c : ι → E →L[ℝ] ℝ) (hcomp : IsCompact S) (hne : S.Nonempty) :
    ∃ x ∈ S.extremePoints ℝ, IsGeoffrionProperlyEfficient S (fun y i ↦ c i y) x := by
  let _ := Fintype.ofFinite ι
  obtain ⟨x, hx, hmin⟩ :=
    exists_mem_extremePoints_isMinOn_of_isCompact hcomp hne (∑ i : ι, c i)
  refine ⟨x, hx, isGeoffrionProperlyEfficient_of_isMinOn_weightedObj
    (w := fun _ ↦ 1) (extremePoints_subset hx) (fun _ ↦ zero_lt_one)
    (isMinOn_iff.mpr fun y hy ↦ ?_)⟩
  simpa only [weightedObj_apply, one_mul, sum_apply] using isMinOn_iff.mp hmin y hy

/-- **Evans–Steuer extreme-point theorem (minimization in Hausdorff LCTVS)**: for any finite family
of continuous linear functionals `c : ι → E →L[ℝ] ℝ` (`[Finite ι]`) on a nonempty compact set `S`,
at least one extreme point of `S` is Pareto efficient for `fun y i ↦ c i y`. -/
theorem exists_mem_extremePoints_isEfficient_of_isCompact
    (c : ι → E →L[ℝ] ℝ) (hcomp : IsCompact S) (hne : S.Nonempty) :
    ∃ x ∈ S.extremePoints ℝ, IsEfficient S (fun y i ↦ c i y) x := by
  obtain ⟨x, hx, hG⟩ :=
    exists_mem_extremePoints_isGeoffrionProperlyEfficient_of_isCompact c hcomp hne
  exact ⟨x, hx, hG.isEfficient⟩

/-- **Evans–Steuer extreme-point theorem (maximization in Hausdorff LCTVS)**: for any finite family
of continuous linear functionals `c : ι → E →L[ℝ] ℝ` (`[Finite ι]`) on a nonempty compact set `S`,
at least one extreme point of `S` is Pareto efficient for `fun y i ↦ -c i y`. -/
theorem exists_mem_extremePoints_isEfficient_neg_of_isCompact
    (c : ι → E →L[ℝ] ℝ) (hcomp : IsCompact S) (hne : S.Nonempty) :
    ∃ x ∈ S.extremePoints ℝ, IsEfficient S (fun y i ↦ -c i y) x :=
  exists_mem_extremePoints_isEfficient_of_isCompact (fun i ↦ -c i) hcomp hne

end LocallyConvex

section BoundedPolyhedron

/-- Every bounded matrix polyhedron `A.matrixPolyhedron b` in `n → ℝ` (`[Fintype n]`) is compact. -/
theorem isCompact_matrixPolyhedron_of_isBounded {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} (hbdd : Bornology.IsBounded (A.matrixPolyhedron b)) :
    IsCompact (A.matrixPolyhedron b) :=
  Metric.isCompact_of_isClosed_isBounded (Matrix.isClosed_matrixPolyhedron A b) hbdd

private noncomputable def rowFunctional {n ι : Type*} [Fintype n] (C : Matrix ι n ℝ) (i : ι) :
    (n → ℝ) →L[ℝ] ℝ :=
  ∑ j : n, C i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j

private lemma rowFunctional_apply {n ι : Type*} [Fintype n] (C : Matrix ι n ℝ) (i : ι)
    (y : n → ℝ) : rowFunctional C i y = (C *ᵥ y) i := by
  simp [rowFunctional, Matrix.mulVec, dotProduct]

/-- **Evans–Steuer extreme-point theorem for bounded polyhedra (Geoffrion proper efficiency)**:
if `A.matrixPolyhedron b` is nonempty and bounded in `n → ℝ` (`[Fintype n]`), then for any
criterion matrix `C : Matrix ι n ℝ` (`[Finite ι]`), at least one extreme point of
`A.matrixPolyhedron b` is Geoffrion properly efficient for `fun y ↦ C *ᵥ y`. -/
theorem exists_mem_extremePoints_matrixPolyhedron_isGeoffrionProperlyEfficient
    {m n ι : Type*} [Fintype n] [Finite ι] {A : Matrix m n ℝ} {b : m → ℝ}
    (C : Matrix ι n ℝ) (hne : (A.matrixPolyhedron b).Nonempty)
    (hbdd : Bornology.IsBounded (A.matrixPolyhedron b)) :
    ∃ x ∈ (A.matrixPolyhedron b).extremePoints ℝ,
      IsGeoffrionProperlyEfficient (A.matrixPolyhedron b) (fun y ↦ C *ᵥ y) x := by
  obtain ⟨x, hx, hG⟩ := exists_mem_extremePoints_isGeoffrionProperlyEfficient_of_isCompact
    (rowFunctional C) (isCompact_matrixPolyhedron_of_isBounded hbdd) hne
  have hobj : (fun y i ↦ rowFunctional C i y) = fun y ↦ C *ᵥ y := by
    ext y i; exact rowFunctional_apply C i y
  exact ⟨x, hx, hobj ▸ hG⟩

/-- **Evans–Steuer extreme-point theorem for bounded polyhedra (minimization)**: if
`A.matrixPolyhedron b` is nonempty and bounded in `n → ℝ` (`[Fintype n]`), then for any criterion
matrix `C : Matrix ι n ℝ` (`[Finite ι]`), at least one extreme point of `A.matrixPolyhedron b` is
Pareto efficient for `fun y ↦ C *ᵥ y`. -/
theorem exists_mem_extremePoints_matrixPolyhedron_isEfficient
    {m n ι : Type*} [Fintype n] [Finite ι] {A : Matrix m n ℝ} {b : m → ℝ}
    (C : Matrix ι n ℝ) (hne : (A.matrixPolyhedron b).Nonempty)
    (hbdd : Bornology.IsBounded (A.matrixPolyhedron b)) :
    ∃ x ∈ (A.matrixPolyhedron b).extremePoints ℝ,
      IsEfficient (A.matrixPolyhedron b) (fun y ↦ C *ᵥ y) x := by
  obtain ⟨x, hx, hG⟩ :=
    exists_mem_extremePoints_matrixPolyhedron_isGeoffrionProperlyEfficient C hne hbdd
  exact ⟨x, hx, hG.isEfficient⟩

/-- **Evans–Steuer extreme-point theorem for bounded polyhedra (maximization)**: if
`A.matrixPolyhedron b` is nonempty and bounded in `n → ℝ` (`[Fintype n]`), then for any criterion
matrix `C : Matrix ι n ℝ` (`[Finite ι]`), at least one extreme point of `A.matrixPolyhedron b` is
Pareto efficient for `fun y ↦ -(C *ᵥ y)`. -/
theorem exists_mem_extremePoints_matrixPolyhedron_isEfficient_neg
    {m n ι : Type*} [Fintype n] [Finite ι] {A : Matrix m n ℝ} {b : m → ℝ}
    (C : Matrix ι n ℝ) (hne : (A.matrixPolyhedron b).Nonempty)
    (hbdd : Bornology.IsBounded (A.matrixPolyhedron b)) :
    ∃ x ∈ (A.matrixPolyhedron b).extremePoints ℝ,
      IsEfficient (A.matrixPolyhedron b) (fun y ↦ -(C *ᵥ y)) x := by
  obtain ⟨x, hx, heff⟩ := exists_mem_extremePoints_matrixPolyhedron_isEfficient (-C) hne hbdd
  simp only [Matrix.neg_mulVec] at heff
  exact ⟨x, hx, heff⟩

end BoundedPolyhedron

section ProbabilitySimplex

/-- The standard probability simplex `stdSimplexSet n` is the convex hull of the canonical basis
vectors `Pi.single j (1 : ℝ)` (`j : Fin n`). -/
theorem convexHull_range_single_eq_stdSimplexSet (n : ℕ) :
    convexHull ℝ (Set.range fun j : Fin n ↦ Pi.single j (1 : ℝ)) = stdSimplexSet n := by
  ext x
  rw [← Set.image_univ, TauCeti.mem_convexHull_pi_single_iff, mem_stdSimplexSet_iff]
  simp

/-- The extreme points of `stdSimplexSet n` are precisely the canonical basis vectors
`Pi.single j (1 : ℝ)` (`j : Fin n`). -/
@[simp]
theorem extremePoints_stdSimplexSet (n : ℕ) :
    (stdSimplexSet n).extremePoints ℝ = Set.range fun j : Fin n ↦ Pi.single j (1 : ℝ) := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← convexHull_range_single_eq_stdSimplexSet n]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨j, rfl⟩
    rw [mem_extremePoints_iff_left]
    refine ⟨mem_stdSimplexSet_iff.mpr
      ⟨fun i ↦ by by_cases h : i = j <;> simp [h], by simp⟩,
      fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, _, hseg⟩ ↦ ?_⟩
    obtain ⟨hx₁_nn, hx₁_sum⟩ := mem_stdSimplexSet_iff.mp hx₁
    obtain ⟨hx₂_nn, _⟩ := mem_stdSimplexSet_iff.mp hx₂
    have hx₁_zero : ∀ i : Fin n, i ≠ j → x₁ i = 0 := fun i hij ↦ by
      have hi := congrFun hseg i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hij] at hi
      have ha_nn : 0 ≤ a * x₁ i := mul_nonneg ha.le (hx₁_nn i)
      have hb_nn : 0 ≤ b * x₂ i := mul_nonneg hb.le (hx₂_nn i)
      exact (mul_eq_zero.mp (by linarith : a * x₁ i = 0)).resolve_left ha.ne'
    have hx₁_one : x₁ j = 1 := by
      rw [← hx₁_sum]
      exact (Finset.sum_eq_single j (fun i _ hij ↦ hx₁_zero i hij)
        (fun h ↦ absurd (Finset.mem_univ j) h)).symm
    ext i
    rcases eq_or_ne i j with rfl | hij
    · simp [hx₁_one]
    · simp [hx₁_zero i hij, Pi.single_eq_of_ne hij]

/-- For `n > 0` (`[NeZero n]`) and any criterion matrix `C : Matrix ι (Fin n) ℝ` (`[Finite ι]`),
some canonical basis vector `Pi.single j 1` is Geoffrion properly efficient for `fun x ↦ C *ᵥ x`
on `stdSimplexSet n`. -/
theorem exists_single_isGeoffrionProperlyEfficient_stdSimplexSet
    {ι : Type*} [Finite ι] {n : ℕ} [NeZero n] (C : Matrix ι (Fin n) ℝ) :
    ∃ j : Fin n, IsGeoffrionProperlyEfficient (stdSimplexSet n) (fun x ↦ C *ᵥ x)
      (Pi.single j 1) := by
  have hne : (stdSimplexSet n).Nonempty := stdSimplexSet_nonempty_iff.mpr (NeZero.pos n)
  obtain ⟨x, hx, hG⟩ := exists_mem_extremePoints_isGeoffrionProperlyEfficient_of_isCompact
    (rowFunctional C) (isCompact_stdSimplexSet n) hne
  rw [extremePoints_stdSimplexSet] at hx
  obtain ⟨j, rfl⟩ := hx
  have hobj : (fun y i ↦ rowFunctional C i y) = fun y ↦ C *ᵥ y := by
    ext y i; exact rowFunctional_apply C i y
  exact ⟨j, hobj ▸ hG⟩

/-- For `n > 0` (`[NeZero n]`) and any criterion matrix `C : Matrix ι (Fin n) ℝ` (`[Finite ι]`),
some canonical basis vector `Pi.single j 1` is Pareto efficient for `fun x ↦ C *ᵥ x` on
`stdSimplexSet n`. -/
theorem exists_single_isEfficient_stdSimplexSet
    {ι : Type*} [Finite ι] {n : ℕ} [NeZero n] (C : Matrix ι (Fin n) ℝ) :
    ∃ j : Fin n, IsEfficient (stdSimplexSet n) (fun x ↦ C *ᵥ x) (Pi.single j 1) := by
  obtain ⟨j, hG⟩ := exists_single_isGeoffrionProperlyEfficient_stdSimplexSet C
  exact ⟨j, hG.isEfficient⟩

/-- **Extreme-point efficiency over the probability simplex (maximization)**: for `n > 0`
(`[NeZero n]`) and any criterion matrix `C : Matrix ι (Fin n) ℝ` (`[Finite ι]`), some canonical
basis vector `Pi.single j 1` is Pareto efficient for `fun x ↦ -(C *ᵥ x)` on `stdSimplexSet n`. -/
theorem exists_single_isEfficient_neg_stdSimplexSet
    {ι : Type*} [Finite ι] {n : ℕ} [NeZero n] (C : Matrix ι (Fin n) ℝ) :
    ∃ j : Fin n, IsEfficient (stdSimplexSet n) (fun x ↦ -(C *ᵥ x)) (Pi.single j 1) := by
  obtain ⟨j, heff⟩ := exists_single_isEfficient_stdSimplexSet (-C)
  simp only [Matrix.neg_mulVec] at heff
  exact ⟨j, heff⟩

/-- For `n > 0` (`[NeZero n]`), the minimization Pareto set of `fun x ↦ C *ᵥ x` (`[Finite ι]`) over
`stdSimplexSet n` is nonempty. -/
theorem paretoSet_stdSimplexSet_nonempty
    {ι : Type*} [Finite ι] {n : ℕ} [NeZero n] (C : Matrix ι (Fin n) ℝ) :
    (paretoSet (stdSimplexSet n) (fun x ↦ C *ᵥ x)).Nonempty := by
  obtain ⟨j, heff⟩ := exists_single_isEfficient_stdSimplexSet C
  exact ⟨Pi.single j 1, mem_paretoSet_iff.mpr heff⟩

/-- For `n > 0` (`[NeZero n]`), the maximization Pareto set of `fun x ↦ -(C *ᵥ x)` (`[Finite ι]`)
over `stdSimplexSet n` is nonempty. -/
theorem paretoSet_neg_stdSimplexSet_nonempty
    {ι : Type*} [Finite ι] {n : ℕ} [NeZero n] (C : Matrix ι (Fin n) ℝ) :
    (paretoSet (stdSimplexSet n) (fun x ↦ -(C *ᵥ x))).Nonempty := by
  obtain ⟨j, heff⟩ := exists_single_isEfficient_neg_stdSimplexSet C
  exact ⟨Pi.single j 1, mem_paretoSet_iff.mpr heff⟩

end ProbabilitySimplex

end EvansSteuerExtremePoint

/-! ### 4. Sharpness counterexample and non-degenerate bounded polyhedron witness -/

section SharpnessWitnesses

/-- **Sharpness of boundedness in Evans–Steuer extreme-point efficiency**: on `Fin 2 → ℝ`, the
unbounded nonpositive quadrant `{x | I₂ *ᵥ x ≤ 0}` is nonempty (and has `0` as an extreme point),
yet its Pareto set under `x ↦ I₂ *ᵥ x` is empty. -/
theorem exists_nonempty_matrixPolyhedron_paretoSet_eq_empty :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ),
      (A.matrixPolyhedron b).Nonempty ∧
      paretoSet (A.matrixPolyhedron b) (fun x ↦ C *ᵥ x) = ∅ := by
  refine ⟨1, 0, 1, ⟨0, ?_⟩, ?_⟩
  · rw [Matrix.mem_matrixPolyhedron_iff, Matrix.mulVec_zero]
  · ext x
    simp only [Set.mem_empty_iff_false, iff_false, mem_paretoSet_iff, isEfficient_iff, not_and]
    intro hx
    rw [Matrix.mem_matrixPolyhedron_iff, Matrix.one_mulVec] at hx
    push Not
    refine ⟨fun i ↦ x i - 1, ?_, ?_⟩
    · rw [Matrix.mem_matrixPolyhedron_iff, Matrix.one_mulVec]
      intro i
      linarith [hx i]
    · simp only [Matrix.one_mulVec]
      exact Pi.lt_def.mpr ⟨fun i ↦ by linarith, 0, by linarith⟩

/-- **Non-degenerate bounded polyhedron benchmark witness**: on `Fin 2 → ℝ`, the compact triangle
`{x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}` represented as `A.matrixPolyhedron b` (`A` of size
`Fin 3 × Fin 2`) is nonempty and bounded, and under conflicting linear criteria `C = -I₂` admits
both a Pareto-efficient extreme point `![1, 0]` and a strictly dominated extreme point `0`. -/
private theorem exists_bounded_matrixPolyhedron_extremePoint_efficient_witness :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (xStar xDom : Fin 2 → ℝ),
      (A.matrixPolyhedron b).Nonempty ∧
      Bornology.IsBounded (A.matrixPolyhedron b) ∧
      xStar ∈ (A.matrixPolyhedron b).extremePoints ℝ ∧
      IsEfficient (A.matrixPolyhedron b) (fun x ↦ C *ᵥ x) xStar ∧
      xDom ∈ (A.matrixPolyhedron b).extremePoints ℝ ∧
      ¬ IsEfficient (A.matrixPolyhedron b) (fun x ↦ C *ᵥ x) xDom := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1
    | 2, _ => 1
  let b : Fin 3 → ℝ := ![0, 0, 1]
  let C : Matrix (Fin 2) (Fin 2) ℝ := -1
  let xStar : Fin 2 → ℝ := ![1, 0]
  have hmem : ∀ x : Fin 2 → ℝ,
      x ∈ A.matrixPolyhedron b ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := fun x ↦ by
    rw [Matrix.mem_matrixPolyhedron_iff, Pi.le_def]
    constructor
    · intro hx
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2
      change -1 * x 0 + 0 * x 1 ≤ 0 at h0
      change 0 * x 0 + -1 * x 1 ≤ 0 at h1
      change 1 * x 0 + 1 * x 1 ≤ 1 at h2
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2⟩ i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      fin_cases i
      · change -1 * x 0 + 0 * x 1 ≤ 0; linarith
      · change 0 * x 0 + -1 * x 1 ≤ 0; linarith
      · change 1 * x 0 + 1 * x 1 ≤ 1; linarith
  have hxStar_mem : xStar ∈ A.matrixPolyhedron b := by
    rw [hmem]; simp [xStar]
  have h0_mem : (0 : Fin 2 → ℝ) ∈ A.matrixPolyhedron b := by
    rw [hmem]; simp
  refine ⟨A, b, C, xStar, 0, ⟨xStar, hxStar_mem⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1) |>.subset fun x hx ↦ ?_
    obtain ⟨h0, h1, hsum⟩ := (hmem x).mp hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one,
      Fin.forall_fin_two]
    exact ⟨by rw [Real.norm_eq_abs, abs_of_nonneg h0]; linarith,
      by rw [Real.norm_eq_abs, abs_of_nonneg h1]; linarith⟩
  · rw [mem_extremePoints_iff_left]
    refine ⟨hxStar_mem, fun x₁ hx₁ x₂ hx₂ ⟨u, v, hu, hv, huv, hseg⟩ ↦ ?_⟩
    obtain ⟨_, hx₁1, hx₁s⟩ := (hmem x₁).mp hx₁
    obtain ⟨_, hx₂1, hx₂s⟩ := (hmem x₂).mp hx₂
    have hs0 := congrFun hseg 0
    have hs1 := congrFun hseg 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, xStar, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hs0 hs1
    have hx₁1_eq : x₁ 1 = 0 := by nlinarith
    have hx₂1_eq : x₂ 1 = 0 := by nlinarith
    have hx₁0_eq : x₁ 0 = 1 := by nlinarith [hx₁1_eq, hx₂1_eq, hx₁s, hx₂s]
    ext j
    revert j
    rw [Fin.forall_fin_two]
    exact ⟨by simp [xStar, hx₁0_eq], by simp [xStar, hx₁1_eq]⟩
  · refine isEfficient_of_isMinOn_weightedObj (w := fun _ ↦ 1) hxStar_mem
      (fun _ ↦ zero_lt_one) (isMinOn_iff.mpr fun x hx ↦ ?_)
    obtain ⟨_, _, hsum⟩ := (hmem x).mp hx
    simp only [weightedObj_apply, Fin.sum_univ_two, one_mul, C, Matrix.neg_mulVec,
      Matrix.one_mulVec, Pi.neg_apply, xStar, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · rw [mem_extremePoints_iff_left]
    refine ⟨h0_mem, fun x₁ hx₁ x₂ hx₂ ⟨u, v, hu, hv, _, hseg⟩ ↦ ?_⟩
    obtain ⟨hx₁0, hx₁1, _⟩ := (hmem x₁).mp hx₁
    obtain ⟨hx₂0, hx₂1, _⟩ := (hmem x₂).mp hx₂
    have hs0 := congrFun hseg 0
    have hs1 := congrFun hseg 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs0 hs1
    ext j
    revert j
    rw [Fin.forall_fin_two]
    exact ⟨show x₁ 0 = 0 by nlinarith, show x₁ 1 = 0 by nlinarith⟩
  · rw [isEfficient_iff]
    rintro ⟨_, hndom⟩
    refine hndom xStar hxStar_mem ?_
    simp only [C, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero]
    refine Pi.lt_def.mpr ⟨Fin.forall_fin_two.mpr ?_, 0, ?_⟩
    · simp [xStar]
    · simp [xStar]

end SharpnessWitnesses

end PaperLib.Multiobjective
