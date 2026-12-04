/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.MeasureTheory.VectorMeasure.RegularSubmodule
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Compact

/-!
# Tuples of scalar measures of regular variation and the dual of vector-valued continuous functions

Let `X` be a compact topological space with its Borel σ-algebra, `𝕜` be `ℝ` or `ℂ` (any `RCLike`
field), and `ι` be a finite index type. Given a tuple `ν : ι → regularSubmodule X 𝕜` of scalar
measures of finite regular variation, pairing coordinatewise with a continuous vector-valued
function `f : C(X, ι → 𝕜)` defines a continuous linear functional

`f ↦ ∑ q : ι, ∫ x, f x q d(ν q)`

in `StrongDual 𝕜 C(X, ι → 𝕜)`. This module constructs the resulting continuous linear map
`PaperLib.MeasureTheory.VectorMeasure.tupleToDual` and establishes its norm bounds, injectivity on
compact Hausdorff spaces, exact preservation of linear relations, kernels, linear independence, and
subspace dimension, together with Dirac tuple evaluation and the bridge to
`C(X, EuclideanSpace 𝕜 ι)`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.MeasureTheory.VectorMeasure.coordProjContinuousMap`: coordinate projection
  `C(X, ι → 𝕜) →L[𝕜] C(X, 𝕜)`.
* `PaperLib.MeasureTheory.VectorMeasure.singleContinuousMap`: single-coordinate embedding
  `C(X, 𝕜) →L[𝕜] C(X, ι → 𝕜)`.
* `PaperLib.MeasureTheory.VectorMeasure.tupleToDual`: the coordinatewise integration map
  `(ι → regularSubmodule X 𝕜) →L[𝕜] StrongDual 𝕜 C(X, ι → 𝕜)`.
* `PaperLib.MeasureTheory.VectorMeasure.diracTuple`: coordinatewise Dirac measure tuples.
* `PaperLib.MeasureTheory.VectorMeasure.continuousMapEuclideanEquiv`: canonical continuous linear
  equivalence `C(X, EuclideanSpace 𝕜 ι) ≃L[𝕜] C(X, ι → 𝕜)`.
* `PaperLib.MeasureTheory.VectorMeasure.euclideanTupleToDual`: the canonical dual pairing
  `(ι → regularSubmodule X 𝕜) →L[𝕜] StrongDual 𝕜 C(X, EuclideanSpace 𝕜 ι)`.

## Main results

* `PaperLib.MeasureTheory.VectorMeasure.norm_tupleToDual_opNorm_le`: operator norm bound
  `‖tupleToDual X 𝕜 ι‖ ≤ Fintype.card ι`.
* `PaperLib.MeasureTheory.VectorMeasure.tupleToDual_injective`: injectivity of `tupleToDual` on
  compact Hausdorff spaces.
* `PaperLib.MeasureTheory.VectorMeasure.linearIndependent_tupleToDual_iff`,
  `PaperLib.MeasureTheory.VectorMeasure.ker_tupleToDual_linearCombination`, and
  `PaperLib.MeasureTheory.VectorMeasure.finrank_span_tupleToDual`: preservation of linear
  independence, linear-combination kernels, and span dimension.
* `PaperLib.MeasureTheory.VectorMeasure.linearIndependent_diracTuple`: linear independence of
  coordinatewise Dirac tuples on `T1` Borel spaces.
* `PaperLib.MeasureTheory.VectorMeasure.euclideanTupleToDual_injective`,
  `PaperLib.MeasureTheory.VectorMeasure.linearIndependent_euclideanTupleToDual_iff`,
  `PaperLib.MeasureTheory.VectorMeasure.ker_euclideanTupleToDual_linearCombination`, and
  `PaperLib.MeasureTheory.VectorMeasure.finrank_span_euclideanTupleToDual`: Euclidean counterparts.

## References

* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw–Hill (1987), §6.1 and Theorem 6.19.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, AMS (1977).
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.VectorMeasure ContinuousLinearMap Set

namespace PaperLib.MeasureTheory.VectorMeasure

/-! ### Coordinate projections and single-coordinate embeddings on `C(X, ι → 𝕜)` -/

section CoordinateMaps

variable {X 𝕜 ι : Type*} [TopologicalSpace X] [CompactSpace X] [NontriviallyNormedField 𝕜]
  [Fintype ι]

/-- Evaluation at coordinate `q` on vector-valued continuous functions
`C(X, ι → 𝕜) →L[𝕜] C(X, 𝕜)`. -/
def coordProjContinuousMap (q : ι) : C(X, ι → 𝕜) →L[𝕜] C(X, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ f x q, (continuous_apply q).comp f.continuous⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
      intro x
      exact (norm_le_pi_norm (f x) q).trans (ContinuousMap.norm_coe_le_norm f x)

/-- Pointwise evaluation of `coordProjContinuousMap`. -/
@[simp]
theorem coordProjContinuousMap_apply (q : ι) (f : C(X, ι → 𝕜)) (x : X) :
    coordProjContinuousMap q f x = f x q := by
  rfl

/-- Unapplied formula for `coordProjContinuousMap`. -/
theorem coordProjContinuousMap_def (q : ι) (f : C(X, ι → 𝕜)) :
    coordProjContinuousMap q f = ⟨fun x ↦ f x q, (continuous_apply q).comp f.continuous⟩ := by
  rfl

/-- Coordinate projection is non-expansive on each continuous function. -/
theorem norm_coordProjContinuousMap_apply_le (q : ι) (f : C(X, ι → 𝕜)) :
    ‖coordProjContinuousMap q f‖ ≤ ‖f‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg f)]
  intro x
  exact (norm_le_pi_norm (f x) q).trans (ContinuousMap.norm_coe_le_norm f x)

/-- The coordinate projection `coordProjContinuousMap q` has operator norm at most `1`. -/
theorem norm_coordProjContinuousMap_le (q : ι) :
    ‖(coordProjContinuousMap (X := X) (𝕜 := 𝕜) q)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Embedding a scalar continuous function into coordinate `q` of `C(X, ι → 𝕜)`. -/
def singleContinuousMap [DecidableEq ι] (q : ι) : C(X, 𝕜) →L[𝕜] C(X, ι → 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨fun x ↦ Pi.single q (g x), (continuous_single q).comp g.continuous⟩
      map_add' := fun g h ↦ by
        ext x r
        simp [Pi.single_add]
      map_smul' := fun c g ↦ by
        ext x r
        by_cases h : r = q <;> simp [h] }
    1 fun g ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg g)]
      intro x
      simpa [Pi.norm_single] using ContinuousMap.norm_coe_le_norm g x

/-- Pointwise evaluation of `singleContinuousMap`. -/
@[simp]
theorem singleContinuousMap_apply [DecidableEq ι] (q : ι) (g : C(X, 𝕜)) (x : X) :
    singleContinuousMap q g x = Pi.single q (g x) := by
  rfl

/-- Unapplied formula for `singleContinuousMap`. -/
theorem singleContinuousMap_def [DecidableEq ι] (q : ι) (g : C(X, 𝕜)) :
    singleContinuousMap q g =
      ⟨fun x ↦ Pi.single q (g x), (continuous_single q).comp g.continuous⟩ := by
  rfl

/-- Applying coordinate projection `q` to the `r`-th single-coordinate embedding yields the identity
when `q = r` and zero otherwise. -/
@[simp]
theorem coordProjContinuousMap_singleContinuousMap [DecidableEq ι] (q r : ι) (g : C(X, 𝕜)) :
    coordProjContinuousMap q (singleContinuousMap r g) = if q = r then g else 0 := by
  split_ifs with h
  · subst h
    ext x
    simp
  · ext x
    simp [Pi.single_eq_of_ne h]

/-- The single-coordinate embedding is isometric. -/
theorem norm_singleContinuousMap_apply [DecidableEq ι] (q : ι) (g : C(X, 𝕜)) :
    ‖singleContinuousMap q g‖ = ‖g‖ := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le _ (norm_nonneg g)]
    intro x
    simpa [Pi.norm_single] using ContinuousMap.norm_coe_le_norm g x
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro x
    have hx := ContinuousMap.norm_coe_le_norm (singleContinuousMap q g) x
    simpa [Pi.norm_single] using hx

/-- The single-coordinate embedding has operator norm at most `1`. -/
theorem norm_singleContinuousMap_le [DecidableEq ι] (q : ι) :
    ‖(singleContinuousMap (X := X) (𝕜 := 𝕜) q)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Decomposition of a vector-valued continuous function into its coordinate embeddings. -/
theorem sum_singleContinuousMap_coordProj [DecidableEq ι] (f : C(X, ι → 𝕜)) :
    ∑ q : ι, singleContinuousMap q (coordProjContinuousMap q f) = f := by
  ext x r
  simp [ContinuousMap.coe_sum, Finset.sum_apply, Pi.single_apply]

end CoordinateMaps

/-! ### Pairing tuples of regular variation measures with `C(X, ι → 𝕜)` -/

section TupleToDual

variable {X 𝕜 ι : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
  [BorelSpace X] [R1Space X] [RCLike 𝕜] [Fintype ι]

/-- Auxiliary functional pairing a fixed tuple `ν` of regular-variation scalar measures with
`C(X, ι → 𝕜)`. -/
private def tupleToDualFun (ν : ι → regularSubmodule X 𝕜) : StrongDual 𝕜 C(X, ι → 𝕜) :=
  ∑ q : ι, (regularSubmodule.toDual X 𝕜 (ν q)).comp (coordProjContinuousMap q)

private theorem norm_tupleToDualFun_apply_le (ν : ι → regularSubmodule X 𝕜) (f : C(X, ι → 𝕜)) :
    ‖tupleToDualFun ν f‖ ≤ (∑ q : ι, ‖ν q‖) * ‖f‖ := by
  rw [tupleToDualFun, FunLike.coe_sum, Finset.sum_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [ContinuousLinearMap.comp_apply]
  refine ((regularSubmodule.toDual X 𝕜 (ν q)).le_opNorm _).trans ?_
  exact mul_le_mul (regularSubmodule.norm_toDual_le (ν q))
    (norm_coordProjContinuousMap_apply_le q f) (norm_nonneg _) (norm_nonneg _)

private theorem norm_tupleToDualFun_le (ν : ι → regularSubmodule X 𝕜) :
    ‖tupleToDualFun ν‖ ≤ ∑ q : ι, ‖ν q‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (norm_tupleToDualFun_apply_le ν)

variable (X 𝕜 ι)

/-- The continuous linear map sending a finite tuple `ν : ι → regularSubmodule X 𝕜` of scalar
measures of regular variation to the dual functional `f ↦ ∑ q, ∫ x, f x q d(ν q)` on
`C(X, ι → 𝕜)`. -/
def tupleToDual : (ι → regularSubmodule X 𝕜) →L[𝕜] StrongDual 𝕜 C(X, ι → 𝕜) :=
  LinearMap.mkContinuous
    { toFun := tupleToDualFun
      map_add' := fun ν μ ↦ by
        ext f
        simp [tupleToDualFun, Finset.sum_add_distrib]
      map_smul' := fun c ν ↦ by
        ext f
        simp [tupleToDualFun, Finset.mul_sum] }
    (Fintype.card ι : ℝ) fun ν ↦ by
      refine (norm_tupleToDualFun_le ν).trans ?_
      have hle : ∑ q : ι, ‖ν q‖ ≤ ∑ _q : ι, ‖ν‖ :=
        Finset.sum_le_sum fun q _ ↦ norm_le_pi_norm ν q
      simpa [Finset.sum_const, nsmul_eq_mul] using hle

variable {X 𝕜 ι}

/-- Unapplied sum formula for `tupleToDual`. -/
theorem tupleToDual_def (ν : ι → regularSubmodule X 𝕜) :
    tupleToDual X 𝕜 ι ν =
      ∑ q : ι, (regularSubmodule.toDual X 𝕜 (ν q)).comp (coordProjContinuousMap q) := by
  rfl

/-- Evaluation of `tupleToDual X 𝕜 ι ν` on a continuous function `f : C(X, ι → 𝕜)`. -/
@[simp]
theorem tupleToDual_apply (ν : ι → regularSubmodule X 𝕜) (f : C(X, ι → 𝕜)) :
    tupleToDual X 𝕜 ι ν f =
      ∑ q : ι, regularSubmodule.toDual X 𝕜 (ν q) (coordProjContinuousMap q f) := by
  simp [tupleToDual_def]

/-- Evaluating `tupleToDual X 𝕜 ι ν` on a single-coordinate embedding extracts the `q`-th measure
functional. -/
theorem tupleToDual_apply_single [DecidableEq ι] (ν : ι → regularSubmodule X 𝕜) (q : ι)
    (g : C(X, 𝕜)) :
    tupleToDual X 𝕜 ι ν (singleContinuousMap q g) = regularSubmodule.toDual X 𝕜 (ν q) g := by
  rw [tupleToDual_apply]
  have hterm :
      ∀ r : ι, regularSubmodule.toDual X 𝕜 (ν r)
        (coordProjContinuousMap r (singleContinuousMap q g)) =
        if r = q then regularSubmodule.toDual X 𝕜 (ν r) g else 0 := by
    intro r
    rw [coordProjContinuousMap_singleContinuousMap]
    split_ifs <;> simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Pointwise norm bound for `tupleToDual X 𝕜 ι ν f`. -/
theorem norm_tupleToDual_apply_le (ν : ι → regularSubmodule X 𝕜) (f : C(X, ι → 𝕜)) :
    ‖tupleToDual X 𝕜 ι ν f‖ ≤ (∑ q : ι, ‖ν q‖) * ‖f‖ :=
  norm_tupleToDualFun_apply_le ν f

/-- Operator norm bound for the functional `tupleToDual X 𝕜 ι ν`. -/
theorem norm_tupleToDual_le (ν : ι → regularSubmodule X 𝕜) :
    ‖tupleToDual X 𝕜 ι ν‖ ≤ ∑ q : ι, ‖ν q‖ :=
  norm_tupleToDualFun_le ν

/-- Operator norm bound for the map `tupleToDual X 𝕜 ι`. -/
theorem norm_tupleToDual_opNorm_le :
    ‖tupleToDual X 𝕜 ι‖ ≤ (Fintype.card ι : ℝ) :=
  LinearMap.mkContinuous_norm_le _ (Nat.cast_nonneg _) _

end TupleToDual

/-! ### Injectivity, linear relations, and linear independence on compact Hausdorff spaces -/

section LinearRelations

variable {X 𝕜 ι : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
  [T2Space X] [BorelSpace X] [RCLike 𝕜] [Fintype ι]

/-- On a compact Hausdorff space, a tuple of scalar measures of regular variation is uniquely
determined by its dual functional on `C(X, ι → 𝕜)`. -/
theorem tupleToDual_injective : Function.Injective (tupleToDual X 𝕜 ι) := by
  classical
  intro ν μ h
  funext q
  apply regularSubmodule.toDual_injective (X := X) (𝕜 := 𝕜)
  ext g
  have hfg := DFunLike.congr_fun h (singleContinuousMap q g)
  rw [tupleToDual_apply_single, tupleToDual_apply_single] at hfg
  exact hfg

/-- Linear relations among measure tuples coincide with linear relations among their dual
functionals. -/
theorem tupleToDual_sum_eq_zero_iff {κ : Type*} [Fintype κ]
    (ν : κ → (ι → regularSubmodule X 𝕜)) (c : κ → 𝕜) :
    ∑ i, c i • tupleToDual X 𝕜 ι (ν i) = 0 ↔ ∑ i, c i • ν i = 0 := by
  have hsum : ∑ i, c i • tupleToDual X 𝕜 ι (ν i) = tupleToDual X 𝕜 ι (∑ i, c i • ν i) := by
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (_root_.map_smul (tupleToDual X 𝕜 ι) (c i) (ν i)).symm
  rw [hsum, ← _root_.map_zero (tupleToDual X 𝕜 ι)]
  exact (tupleToDual_injective (X := X) (𝕜 := 𝕜) (ι := ι)).eq_iff

/-- Linear independence of a family of measure tuples is equivalent to linear independence of
their dual functionals. -/
theorem linearIndependent_tupleToDual_iff {κ : Type*} (ν : κ → (ι → regularSubmodule X 𝕜)) :
    LinearIndependent 𝕜 (fun i ↦ tupleToDual X 𝕜 ι (ν i)) ↔ LinearIndependent 𝕜 ν :=
  LinearMap.linearIndependent_iff (tupleToDual X 𝕜 ι).toLinearMap
    (LinearMap.ker_eq_bot.mpr (tupleToDual_injective (X := X) (𝕜 := 𝕜) (ι := ι)))

/-- The kernel of the linear-combination map of dual functionals equals that of the underlying
measure tuples. -/
theorem ker_tupleToDual_linearCombination {κ : Type*} (ν : κ → (ι → regularSubmodule X 𝕜)) :
    LinearMap.ker (Finsupp.linearCombination 𝕜 (fun i ↦ tupleToDual X 𝕜 ι (ν i))) =
      LinearMap.ker (Finsupp.linearCombination 𝕜 ν) := by
  ext c
  simp only [LinearMap.mem_ker]
  have hcomp :
      Finsupp.linearCombination 𝕜 (fun i ↦ tupleToDual X 𝕜 ι (ν i)) c =
        tupleToDual X 𝕜 ι (Finsupp.linearCombination 𝕜 ν c) := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, _root_.map_finsuppSum]
    refine Finsupp.sum_congr fun i _ ↦ ?_
    exact (_root_.map_smul (tupleToDual X 𝕜 ι) (c i) (ν i)).symm
  rw [hcomp, ← _root_.map_zero (tupleToDual X 𝕜 ι)]
  exact (tupleToDual_injective (X := X) (𝕜 := 𝕜) (ι := ι)).eq_iff

/-- Applying `tupleToDual` preserves the dimension of the span of any family of measure tuples. -/
theorem finrank_span_tupleToDual {κ : Type*} (ν : κ → (ι → regularSubmodule X 𝕜)) :
    Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range (fun i ↦ tupleToDual X 𝕜 ι (ν i)))) =
      Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range ν)) := by
  have hrange :
      Set.range (fun i ↦ tupleToDual X 𝕜 ι (ν i)) =
        (tupleToDual X 𝕜 ι).toLinearMap '' Set.range ν := by
    ext y
    simp
  rw [hrange, ← Submodule.map_span]
  exact (Submodule.equivMapOfInjective (tupleToDual X 𝕜 ι).toLinearMap
    (tupleToDual_injective (X := X) (𝕜 := 𝕜) (ι := ι)) _).finrank_eq.symm

end LinearRelations

/-! ### Dirac tuples and their linear independence -/

section DiracTuple

variable {X 𝕜 ι : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [BorelSpace X] [R1Space X] [RCLike 𝕜]

/-- The tuple of regular-variation scalar measures having the unit Dirac measure `δₓ` in
coordinate `q` and zero in all other coordinates. -/
def diracTuple [DecidableEq ι] (x : X) (q : ι) : ι → regularSubmodule X 𝕜 :=
  Pi.single q (regularSubmodule.dirac x)

/-- Unapplied formula for `diracTuple`. -/
theorem diracTuple_def [DecidableEq ι] (x : X) (q : ι) :
    diracTuple (𝕜 := 𝕜) x q = Pi.single q (regularSubmodule.dirac x) := by
  rfl

/-- Coordinatewise evaluation of `diracTuple`. -/
@[simp]
theorem diracTuple_apply [DecidableEq ι] (x : X) (q r : ι) :
    diracTuple (𝕜 := 𝕜) x q r = if r = q then regularSubmodule.dirac x else 0 := by
  simp [diracTuple_def, Pi.single_apply]

/-- The `q`-th entry of `diracTuple x q` has norm `1`. -/
theorem norm_diracTuple_apply [DecidableEq ι] (x : X) (q : ι) :
    ‖diracTuple (𝕜 := 𝕜) x q q‖ = 1 := by
  simp

/-- A Dirac tuple has norm `1` in the product space `ι → regularSubmodule X 𝕜`. -/
theorem norm_diracTuple [Fintype ι] [DecidableEq ι] (x : X) (q : ι) :
    ‖diracTuple (𝕜 := 𝕜) x q‖ = 1 := by
  simp [diracTuple_def, Pi.norm_single]

/-- The dual functional of `diracTuple x q` is coordinate projection `q` followed by evaluation
at `x`. -/
@[simp]
theorem tupleToDual_diracTuple [CompactSpace X] [Fintype ι] [DecidableEq ι]
    (x : X) (q : ι) :
    tupleToDual X 𝕜 ι (diracTuple x q) =
      (ContinuousMap.evalCLM 𝕜 x).comp (coordProjContinuousMap q) := by
  ext f
  rw [tupleToDual_apply, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply,
    coordProjContinuousMap_apply]
  have hterm :
      ∀ r : ι, regularSubmodule.toDual X 𝕜 (diracTuple (𝕜 := 𝕜) x q r)
        (coordProjContinuousMap r f) = if r = q then f x r else 0 := by
    intro r
    rw [diracTuple_apply]
    split_ifs <;> simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Evaluating `tupleToDual` at a Dirac tuple `diracTuple x q` extracts `f x q`. -/
theorem tupleToDual_diracTuple_apply [CompactSpace X] [Fintype ι] [DecidableEq ι]
    (x : X) (q : ι) (f : C(X, ι → 𝕜)) :
    tupleToDual X 𝕜 ι (diracTuple x q) f = f x q := by
  simp

/-- The dual functional of a Dirac tuple has operator norm `1`. -/
theorem norm_tupleToDual_diracTuple [CompactSpace X] [Fintype ι] [DecidableEq ι]
    (x : X) (q : ι) :
    ‖tupleToDual X 𝕜 ι (diracTuple x q)‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine (norm_tupleToDual_le (diracTuple (𝕜 := 𝕜) x q)).trans_eq ?_
    have hterm : ∀ r : ι, ‖diracTuple (𝕜 := 𝕜) x q r‖ = if r = q then (1 : ℝ) else 0 := by
      intro r
      rw [diracTuple_apply]
      split_ifs <;> simp
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · have hle := (tupleToDual X 𝕜 ι (diracTuple x q)).le_opNorm
      (singleContinuousMap q (ContinuousMap.const X (1 : 𝕜)))
    have hnorm : ‖singleContinuousMap q (ContinuousMap.const X (1 : 𝕜))‖ ≤ 1 := by
      rw [norm_singleContinuousMap_apply, ContinuousMap.norm_le _ zero_le_one]
      intro y
      simp
    have hval : tupleToDual X 𝕜 ι (diracTuple x q)
        (singleContinuousMap q (ContinuousMap.const X (1 : 𝕜))) = (1 : 𝕜) := by
      rw [tupleToDual_diracTuple_apply]
      simp
    rw [hval, norm_one] at hle
    exact hle.trans (mul_le_of_le_one_right (norm_nonneg _) hnorm)

/-- On a `T1` space with Borel σ-algebra, the Dirac tuples `diracTuple x q` indexed by `X × ι`
are linearly independent over `𝕜`. -/
theorem linearIndependent_diracTuple [T1Space X] [DecidableEq ι] :
    LinearIndependent 𝕜 (fun p : X × ι ↦ diracTuple (𝕜 := 𝕜) p.1 p.2) := by
  classical
  rw [linearIndependent_iff]
  intro c hc
  ext ⟨x, q⟩
  have hq : ((Finsupp.linearCombination 𝕜
      (fun p : X × ι ↦ diracTuple (𝕜 := 𝕜) p.1 p.2) c q : regularSubmodule X 𝕜) :
      VectorMeasure X 𝕜) {x} = 0 := by
    rw [hc]
    simp
  have hsum :
      ((Finsupp.linearCombination 𝕜
        (fun p : X × ι ↦ diracTuple (𝕜 := 𝕜) p.1 p.2) c q : regularSubmodule X 𝕜) :
        VectorMeasure X 𝕜) {x} =
      ∑ p ∈ c.support, c p *
        ((diracTuple (𝕜 := 𝕜) p.1 p.2 q : regularSubmodule X 𝕜) : VectorMeasure X 𝕜) {x} := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
      Submodule.coe_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Pi.smul_apply, Submodule.coe_smul_of_tower, smul_apply, smul_eq_mul]
  rw [hsum] at hq
  have hterm :
      ∀ p : X × ι, c p *
        ((diracTuple (𝕜 := 𝕜) p.1 p.2 q : regularSubmodule X 𝕜) : VectorMeasure X 𝕜) {x} =
        if p = (x, q) then c p else 0 := by
    rintro ⟨y, r⟩
    rw [diracTuple_apply]
    by_cases hr : q = r
    · subst hr
      simp only [ite_true, regularSubmodule.coe_dirac]
      by_cases hy : y = x
      · subst hy
        rw [VectorMeasure.dirac_apply_of_mem (measurableSet_singleton y) (Set.mem_singleton y)]
        simp
      · have hnot : y ∉ ({x} : Set X) := by simpa using hy
        rw [VectorMeasure.dirac_apply_of_notMem hnot]
        have hne : (y, q) ≠ (x, q) := fun h ↦ hy (congrArg Prod.fst h)
        simp [hne]
    · have hne : (y, r) ≠ (x, q) := fun h ↦ hr (congrArg Prod.snd h).symm
      simp [hr, hne]
  have heval :
      ∑ p ∈ c.support, c p *
        ((diracTuple (𝕜 := 𝕜) p.1 p.2 q : regularSubmodule X 𝕜) : VectorMeasure X 𝕜) {x} =
      c (x, q) := by
    simp only [hterm, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hmem).symm
  rw [heval] at hq
  exact hq

/-- On a `T1` space with Borel σ-algebra, the map `(x, q) ↦ diracTuple x q` is injective. -/
theorem diracTuple_injective [T1Space X] [DecidableEq ι] :
    Function.Injective (fun p : X × ι ↦ diracTuple (𝕜 := 𝕜) p.1 p.2) :=
  (linearIndependent_diracTuple (X := X) (𝕜 := 𝕜) (ι := ι)).injective

end DiracTuple

section DiracTupleT2

variable {X 𝕜 ι : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [BorelSpace X] [CompactSpace X] [T2Space X] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- On a compact Hausdorff space, the dual functionals of all Dirac tuples are linearly
independent. -/
theorem linearIndependent_tupleToDual_diracTuple :
    LinearIndependent 𝕜
      (fun p : X × ι ↦ tupleToDual X 𝕜 ι (diracTuple p.1 p.2)) :=
  (linearIndependent_tupleToDual_iff (X := X) (𝕜 := 𝕜) (ι := ι) _).mpr
    (linearIndependent_diracTuple (X := X) (𝕜 := 𝕜) (ι := ι))

end DiracTupleT2

/-! ### Bridge to `C(X, EuclideanSpace 𝕜 ι)` -/

section EuclideanBridge

variable {X 𝕜 ι : Type*} [TopologicalSpace X] [CompactSpace X] [RCLike 𝕜] [Fintype ι]

/-- Auxiliary forward continuous linear map `C(X, EuclideanSpace 𝕜 ι) →L[𝕜] C(X, ι → 𝕜)`. -/
private def continuousMapOfLpCLM : C(X, EuclideanSpace 𝕜 ι) →L[𝕜] C(X, ι → 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ WithLp.ofLp (f x),
        (EuclideanSpace.equiv ι 𝕜).continuous.comp f.continuous⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖(EuclideanSpace.equiv ι 𝕜 : EuclideanSpace 𝕜 ι →L[𝕜] (ι → 𝕜))‖ fun f ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      intro x
      refine ((EuclideanSpace.equiv ι 𝕜 : EuclideanSpace 𝕜 ι →L[𝕜] (ι → 𝕜)).le_opNorm
        (f x)).trans ?_
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f x) (norm_nonneg _)

/-- Auxiliary inverse continuous linear map `C(X, ι → 𝕜) →L[𝕜] C(X, EuclideanSpace 𝕜 ι)`. -/
private def continuousMapToLpCLM : C(X, ι → 𝕜) →L[𝕜] C(X, EuclideanSpace 𝕜 ι) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨fun x ↦ WithLp.toLp 2 (g x),
        (EuclideanSpace.equiv ι 𝕜).symm.continuous.comp g.continuous⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖((EuclideanSpace.equiv ι 𝕜).symm : (ι → 𝕜) →L[𝕜] EuclideanSpace 𝕜 ι)‖ fun g ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      intro x
      refine (((EuclideanSpace.equiv ι 𝕜).symm : (ι → 𝕜) →L[𝕜] EuclideanSpace 𝕜 ι).le_opNorm
        (g x)).trans ?_
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm g x) (norm_nonneg _)

variable (X 𝕜 ι)

/-- The canonical continuous linear equivalence `C(X, EuclideanSpace 𝕜 ι) ≃L[𝕜] C(X, ι → 𝕜)`. -/
def continuousMapEuclideanEquiv : C(X, EuclideanSpace 𝕜 ι) ≃L[𝕜] C(X, ι → 𝕜) :=
  ContinuousLinearEquiv.equivOfInverse
    (continuousMapOfLpCLM (X := X) (𝕜 := 𝕜) (ι := ι))
    (continuousMapToLpCLM (X := X) (𝕜 := 𝕜) (ι := ι))
    (fun f ↦ by ext x q; rfl)
    (fun g ↦ by ext x q; rfl)

variable {X 𝕜 ι}

/-- Pointwise evaluation of `continuousMapEuclideanEquiv`. -/
@[simp]
theorem continuousMapEuclideanEquiv_apply (f : C(X, EuclideanSpace 𝕜 ι)) (x : X) (q : ι) :
    continuousMapEuclideanEquiv X 𝕜 ι f x q = f x q := by
  rfl

/-- Pointwise evaluation of `(continuousMapEuclideanEquiv X 𝕜 ι).symm`. -/
@[simp]
theorem continuousMapEuclideanEquiv_symm_apply (g : C(X, ι → 𝕜)) (x : X) (q : ι) :
    (continuousMapEuclideanEquiv X 𝕜 ι).symm g x q = g x q := by
  rfl

/-- Unapplied formula for `continuousMapEuclideanEquiv`. -/
theorem continuousMapEuclideanEquiv_def (f : C(X, EuclideanSpace 𝕜 ι)) :
    continuousMapEuclideanEquiv X 𝕜 ι f =
      ⟨fun x ↦ WithLp.ofLp (f x), (EuclideanSpace.equiv ι 𝕜).continuous.comp f.continuous⟩ := by
  rfl

section EuclideanDual

variable [MeasurableSpace X] [BorelSpace X] [R1Space X]

variable (X 𝕜 ι)

/-- The continuous linear map sending a tuple `ν : ι → regularSubmodule X 𝕜` to the dual
functional on `C(X, EuclideanSpace 𝕜 ι)` induced via `continuousMapEuclideanEquiv`. -/
def euclideanTupleToDual :
    (ι → regularSubmodule X 𝕜) →L[𝕜] StrongDual 𝕜 C(X, EuclideanSpace 𝕜 ι) :=
  (ContinuousLinearMap.precomp 𝕜
    (continuousMapEuclideanEquiv X 𝕜 ι).toContinuousLinearMap).comp (tupleToDual X 𝕜 ι)

variable {X 𝕜 ι}

/-- Unapplied formula for `euclideanTupleToDual`. -/
theorem euclideanTupleToDual_def (ν : ι → regularSubmodule X 𝕜) :
    euclideanTupleToDual X 𝕜 ι ν =
      (tupleToDual X 𝕜 ι ν).comp (continuousMapEuclideanEquiv X 𝕜 ι).toContinuousLinearMap := by
  rfl

/-- Evaluation of `euclideanTupleToDual X 𝕜 ι ν` on `f : C(X, EuclideanSpace 𝕜 ι)`. -/
@[simp]
theorem euclideanTupleToDual_apply (ν : ι → regularSubmodule X 𝕜)
    (f : C(X, EuclideanSpace 𝕜 ι)) :
    euclideanTupleToDual X 𝕜 ι ν f =
      tupleToDual X 𝕜 ι ν (continuousMapEuclideanEquiv X 𝕜 ι f) := by
  rfl

/-- The dual functional of `diracTuple x q` on `C(X, EuclideanSpace 𝕜 ι)` is evaluation of the
`q`-th coordinate at `x`. -/
@[simp]
theorem euclideanTupleToDual_diracTuple [DecidableEq ι] (x : X) (q : ι) :
    euclideanTupleToDual X 𝕜 ι (diracTuple x q) =
      ((ContinuousMap.evalCLM 𝕜 x).comp (coordProjContinuousMap q)).comp
        (continuousMapEuclideanEquiv X 𝕜 ι).toContinuousLinearMap := by
  ext f
  simp

/-- Evaluating `euclideanTupleToDual` at a Dirac tuple `diracTuple x q` extracts `f x q`. -/
theorem euclideanTupleToDual_diracTuple_apply [DecidableEq ι] (x : X) (q : ι)
    (f : C(X, EuclideanSpace 𝕜 ι)) :
    euclideanTupleToDual X 𝕜 ι (diracTuple x q) f = f x q := by
  simp

end EuclideanDual

section EuclideanInjective

variable [MeasurableSpace X] [T2Space X] [BorelSpace X]

/-- On a compact Hausdorff space, `euclideanTupleToDual` is injective. -/
theorem euclideanTupleToDual_injective : Function.Injective (euclideanTupleToDual X 𝕜 ι) := by
  intro ν μ h
  apply tupleToDual_injective (X := X) (𝕜 := 𝕜) (ι := ι)
  ext g
  have hg := DFunLike.congr_fun h ((continuousMapEuclideanEquiv X 𝕜 ι).symm g)
  simpa [euclideanTupleToDual_apply] using hg

/-- Linear independence of a family of measure tuples is equivalent to linear independence of
their dual functionals on `C(X, EuclideanSpace 𝕜 ι)`. -/
theorem linearIndependent_euclideanTupleToDual_iff {κ : Type*}
    (ν : κ → (ι → regularSubmodule X 𝕜)) :
    LinearIndependent 𝕜 (fun i ↦ euclideanTupleToDual X 𝕜 ι (ν i)) ↔
      LinearIndependent 𝕜 ν :=
  LinearMap.linearIndependent_iff (euclideanTupleToDual X 𝕜 ι).toLinearMap
    (LinearMap.ker_eq_bot.mpr (euclideanTupleToDual_injective (X := X) (𝕜 := 𝕜) (ι := ι)))

/-- The kernel of linear combinations under `euclideanTupleToDual` equals that of the measure
tuples. -/
theorem ker_euclideanTupleToDual_linearCombination {κ : Type*}
    (ν : κ → (ι → regularSubmodule X 𝕜)) :
    LinearMap.ker (Finsupp.linearCombination 𝕜 (fun i ↦ euclideanTupleToDual X 𝕜 ι (ν i))) =
      LinearMap.ker (Finsupp.linearCombination 𝕜 ν) := by
  ext c
  simp only [LinearMap.mem_ker]
  have hcomp :
      Finsupp.linearCombination 𝕜 (fun i ↦ euclideanTupleToDual X 𝕜 ι (ν i)) c =
        euclideanTupleToDual X 𝕜 ι (Finsupp.linearCombination 𝕜 ν c) := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, _root_.map_finsuppSum]
    refine Finsupp.sum_congr fun i _ ↦ ?_
    exact (_root_.map_smul (euclideanTupleToDual X 𝕜 ι) (c i) (ν i)).symm
  rw [hcomp, ← _root_.map_zero (euclideanTupleToDual X 𝕜 ι)]
  exact (euclideanTupleToDual_injective (X := X) (𝕜 := 𝕜) (ι := ι)).eq_iff

/-- Applying `euclideanTupleToDual` preserves the dimension of the span of any family of measure
tuples. -/
theorem finrank_span_euclideanTupleToDual {κ : Type*}
    (ν : κ → (ι → regularSubmodule X 𝕜)) :
    Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range (fun i ↦ euclideanTupleToDual X 𝕜 ι (ν i)))) =
      Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range ν)) := by
  have hrange :
      Set.range (fun i ↦ euclideanTupleToDual X 𝕜 ι (ν i)) =
        (euclideanTupleToDual X 𝕜 ι).toLinearMap '' Set.range ν := by
    ext y
    simp
  rw [hrange, ← Submodule.map_span]
  exact (Submodule.equivMapOfInjective (euclideanTupleToDual X 𝕜 ι).toLinearMap
    (euclideanTupleToDual_injective (X := X) (𝕜 := 𝕜) (ι := ι)) _).finrank_eq.symm

end EuclideanInjective

end EuclideanBridge

/-! ### Concrete base-case examples on `[-1, 1]` -/

section Examples

/-- Concrete evaluation of a Dirac tuple on the compact interval `[-1, 1]` paired with a
`Fin 2`-valued continuous function. -/
theorem tupleToDual_diracTuple_Icc_example (f : C(Set.Icc (-1 : ℝ) 1, Fin 2 → ℝ)) :
    tupleToDual (Set.Icc (-1 : ℝ) 1) ℝ (Fin 2)
        (diracTuple ⟨(0 : ℝ), by norm_num⟩ (0 : Fin 2)) f =
      f ⟨0, by norm_num⟩ 0 :=
  tupleToDual_diracTuple_apply _ _ f

/-- On `[-1, 1]`, two Dirac tuples supported at the same point in distinct coordinates are linearly
independent, both as measure tuples and as dual functionals. -/
theorem linearIndependent_diracTuple_Icc_samePoint :
    let x : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
    LinearIndependent ℝ (fun q : Fin 2 ↦ diracTuple (𝕜 := ℝ) x q) ∧
      LinearIndependent ℝ
        (fun q : Fin 2 ↦ tupleToDual (Set.Icc (-1 : ℝ) 1) ℝ (Fin 2) (diracTuple x q)) := by
  intro x
  have h1 : LinearIndependent ℝ (fun q : Fin 2 ↦ diracTuple (𝕜 := ℝ) x q) :=
    (linearIndependent_diracTuple (X := Set.Icc (-1 : ℝ) 1) (𝕜 := ℝ) (ι := Fin 2)).comp
      (fun q : Fin 2 ↦ (x, q)) (fun _ _ h ↦ congrArg Prod.snd h)
  exact ⟨h1, (linearIndependent_tupleToDual_iff _).mpr h1⟩

/-- On `[-1, 1]`, two Dirac tuples supported at distinct points in the same coordinate are linearly
independent, both as measure tuples and as dual functionals. -/
theorem linearIndependent_diracTuple_Icc_diffPoint :
    let pts : Fin 2 → Set.Icc (-1 : ℝ) 1 :=
      fun i ↦ if i = 0 then ⟨(-1 : ℝ), by norm_num⟩ else ⟨(1 : ℝ), by norm_num⟩
    LinearIndependent ℝ (fun i : Fin 2 ↦ diracTuple (𝕜 := ℝ) (pts i) (0 : Fin 2)) ∧
      LinearIndependent ℝ
        (fun i : Fin 2 ↦
          tupleToDual (Set.Icc (-1 : ℝ) 1) ℝ (Fin 2) (diracTuple (pts i) (0 : Fin 2))) := by
  intro pts
  have hinj : Function.Injective (fun i : Fin 2 ↦ (pts i, (0 : Fin 2))) := by
    intro i j hij
    have hval : (pts i : ℝ) = (pts j : ℝ) := congrArg (fun p ↦ (p.1 : ℝ)) hij
    fin_cases i <;> fin_cases j <;> dsimp [pts] at hval <;> first | rfl | norm_num at hval
  have h1 : LinearIndependent ℝ (fun i : Fin 2 ↦ diracTuple (𝕜 := ℝ) (pts i) (0 : Fin 2)) :=
    (linearIndependent_diracTuple (X := Set.Icc (-1 : ℝ) 1) (𝕜 := ℝ) (ι := Fin 2)).comp
      (fun i : Fin 2 ↦ (pts i, (0 : Fin 2))) hinj
  exact ⟨h1, (linearIndependent_tupleToDual_iff _).mpr h1⟩

end Examples

end PaperLib.MeasureTheory.VectorMeasure
